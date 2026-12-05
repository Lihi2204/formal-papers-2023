module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Counting Clean Words According to the Number of Their Clean Neighbors", arXiv:2304.11253,
   https://arxiv.org/abs/2304.11253. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11253.TransferSystem

import Mathlib.Tactic.NormNum

/-!
# Counterexamples to the Prefix Recurrences in `main.tex`

Provides compiling counterexamples on the paper's own primary running example—alphabet `Fin 2`,
forbidden set `M = {[1, 1]}` (uniform forbidden word length `m = 2`), prefix length `k = 2`, and
clean prefix `v = [0, 0]`—demonstrating each discrepancy in
`main.tex` (`arXiv:2304.11253`):

1. `main.tex:196`: the set decomposition `C(A, M)_v = ⋃_{a ∈ A} C(A, M)_{v a}` omits the base word
   `v` itself (`erratum_prefix_decomp_counterexample`).
2. `main.tex:209–213`: omitting the inhomogeneous base term `Weight(v)` causes the bivariate linear
   system to fail at degree `k = 2` (`erratum_bivariate_homogeneous_counterexample`), and in fact
   any homogeneous transfer-matrix system has `0` as its unique formal power series solution
   (`erratum_homogeneous_unique_zero`, `erratum_fib_prefixPS_ne_zero`).
3. `main.tex:209–213`: the literally printed truncated suffix `v₂ … v_{k-1} a` (length `k - 1`) in
   place of `v₂ … v_k a` (length `k`) also fails at degree `2`
   (`erratum_bivariate_truncated_suffix_counterexample`).
4. `main.tex:228–231`: the letter-weighted multivariate recurrence exhibits both the missing base
   term (`erratum_multivariate_homogeneous_counterexample`) and the truncated suffix
   (`erratum_multivariate_truncated_suffix_counterexample`).

All standing assumptions of the paper (`A` finite, `M` finite of equal length `2`, `k = 2 ≥ 1`,
`2 * maxForbiddenLen M ≤ k + 2`, and `v ∈ cleanWordsOfLength M 2`) hold for this witness
(`erratum_fib_standing_assumptions`).

## Source correspondence

* `main.tex` (`arXiv:2304.11253`):
  * Line 196: `erratum_prefix_decomp_counterexample`.
  * Lines 209–213: `erratum_bivariate_homogeneous_counterexample`,
    `erratum_homogeneous_unique_zero`, `erratum_bivariate_truncated_suffix_counterexample`.
  * Lines 228–231: `erratum_multivariate_homogeneous_counterexample`,
    `erratum_multivariate_truncated_suffix_counterexample`.
-/

public section

namespace Papers.arxiv_2304_11253

open scoped BigOperators

section CounterexampleComputations

private abbrev fibM : Finset (List (Fin 2)) := {[(1 : Fin 2), 1]}

private theorem isClean_fib_00 : IsClean fibM [(0 : Fin 2), 0] := by decide
private theorem isClean_fib_0 : IsClean fibM [(0 : Fin 2)] := by decide
private theorem isClean_fib_1 : IsClean fibM [(1 : Fin 2)] := by decide

private theorem cleanNeighborCount_fib_0 :
    cleanNeighborCount fibM [(0 : Fin 2)] = 1 := by
  rw [cleanNeighborCount_eq_sum]
  decide

private theorem cleanNeighborCount_fib_1 :
    cleanNeighborCount fibM [(1 : Fin 2)] = 1 := by
  rw [cleanNeighborCount_eq_sum]
  decide

private theorem cleanNeighborCount_fib_00 :
    cleanNeighborCount fibM [(0 : Fin 2), 0] = 2 := by
  rw [cleanNeighborCount_eq_sum]
  decide

private theorem cleanNeighborCount_fib_01 :
    cleanNeighborCount fibM [(0 : Fin 2), 1] = 1 := by
  rw [cleanNeighborCount_eq_sum]
  decide

private theorem cleanNeighborCount_fib_000 :
    cleanNeighborCount fibM [(0 : Fin 2), 0, 0] = 3 := by
  rw [cleanNeighborCount_eq_sum]
  decide

private theorem cleanNeighborCount_fib_001 :
    cleanNeighborCount fibM [(0 : Fin 2), 0, 1] = 2 := by
  rw [cleanNeighborCount_eq_sum]
  decide

private theorem alphaDiff_fib_00_0 :
    alphaDiff fibM [(0 : Fin 2), 0] 0 = 1 := by
  rw [alphaDiff_def]
  change (cleanNeighborCount fibM [(0 : Fin 2), 0, 0] : ℤ) -
    (cleanNeighborCount fibM [(0 : Fin 2), 0] : ℤ) = 1
  rw [cleanNeighborCount_fib_000, cleanNeighborCount_fib_00]
  norm_num

private theorem alphaDiff_fib_00_1 :
    alphaDiff fibM [(0 : Fin 2), 0] 1 = 1 := by
  rw [alphaDiff_def]
  change (cleanNeighborCount fibM [(0 : Fin 2), 0, 1] : ℤ) -
    (cleanNeighborCount fibM [(0 : Fin 2), 1] : ℤ) = 1
  rw [cleanNeighborCount_fib_001, cleanNeighborCount_fib_01]
  norm_num

private theorem fib_filter_00 :
    Finset.univ.filter (fun a : Fin 2 ↦ IsClean fibM ([(0 : Fin 2), 0] ++ [a])) = Finset.univ := by
  ext a
  fin_cases a <;> decide

private theorem fib_coeff2_lhs {R : Type*} [CommRing R] (wt : Fin 2 → R) :
    PowerSeries.coeff 2 (toLaurentPS R (weightedCleanWordPrefixPS fibM wt [(0 : Fin 2), 0])) =
      LaurentPolynomial.C (wt 0 * wt 0) * LaurentPolynomial.T 2 := by
  rw [coeff_toLaurentPS, coeff_weightedCleanWordPrefixPS]
  have hself : cleanWordsWithPrefix fibM [(0 : Fin 2), 0] 2 = {[(0 : Fin 2), 0]} :=
    cleanWordsWithPrefix_eq_self fibM isClean_fib_00
  rw [hself, Finset.sum_singleton, cleanNeighborCount_fib_00]
  simp [wordLetterWeight_cons, wordLetterWeight_nil]

private theorem fib_coeff2_hom_rhs {R : Type*} [CommRing R] (wt : Fin 2 → R)
    (c : Fin 2 → LaurentPolynomial R) :
    PowerSeries.coeff 2
      (∑ a ∈ Finset.univ.filter (fun a : Fin 2 ↦ IsClean fibM ([(0 : Fin 2), 0] ++ [a])),
        PowerSeries.X * PowerSeries.C (c a) *
          toLaurentPS R (weightedCleanWordPrefixPS fibM wt
            ([(0 : Fin 2), 0].tail ++ [a]))) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero (fun a _ ↦ ?_)
  rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_toLaurentPS,
    coeff_weightedCleanWordPrefixPS]
  have hlt : 1 < ([(0 : Fin 2), 0].tail ++ [a]).length := by simp
  rw [cleanWordsWithPrefix_eq_empty_of_lt fibM hlt]
  simp

end CounterexampleComputations

/-! ### Standing assumptions for the witness -/

/-- The running counterexample `A = Fin 2`, `M = {[1, 1]}`, `k = 2`, `v = [0, 0]` satisfies all
standing assumptions: uniform forbidden word length `2`, locality bound `2 * m ≤ k + 2`, and
`v ∈ cleanWordsOfLength M 2`. -/
theorem erratum_fib_standing_assumptions :
    (∀ p ∈ ({[(1 : Fin 2), 1]} : Finset (List (Fin 2))), p.length = 2) ∧
    maxForbiddenLen ({[(1 : Fin 2), 1]} : Finset (List (Fin 2))) = 2 ∧
    2 * maxForbiddenLen ({[(1 : Fin 2), 1]} : Finset (List (Fin 2))) ≤ 2 + 2 ∧
    [(0 : Fin 2), 0] ∈ cleanWordsOfLength ({[(1 : Fin 2), 1]} : Finset (List (Fin 2))) 2 := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [maxForbiddenLen_def]
    simp
  · rw [maxForbiddenLen_def]
    simp
  · rw [mem_cleanWordsOfLength]
    exact ⟨rfl, isClean_fib_00⟩

/-! ### Counterexample 1: Prefix set decomposition -/

/-- Counterexample showing that `C(A, M)_v` is not contained in `⋃_{a ∈ A} C(A, M)_{v a}`:
the base word `v = [0, 0]` of length `2` belongs to `cleanWordsWithPrefix {[1, 1]} [0, 0] 2`
but to none of the one-letter extension classes `cleanWordsWithPrefix {[1, 1]} ([0, 0] ++ [a]) 2`.
-/
theorem erratum_prefix_decomp_counterexample :
    [(0 : Fin 2), 0] ∈ cleanWordsWithPrefix {[(1 : Fin 2), 1]} [0, 0] 2 ∧
    ∀ a : Fin 2, [(0 : Fin 2), 0] ∉ cleanWordsWithPrefix {[(1 : Fin 2), 1]} ([0, 0] ++ [a]) 2 := by
  refine ⟨?_, ?_⟩
  · rw [mem_cleanWordsWithPrefix]
    exact ⟨rfl, isClean_fib_00, List.prefix_refl _⟩
  · intro a hmem
    have hpre := (mem_cleanWordsWithPrefix.mp hmem).2.2
    have hle := hpre.length_le
    simp at hle

/-! ### Counterexample 2: Homogeneous bivariate recurrence and uniqueness of zero -/

/-- Counterexample showing that omitting the inhomogeneous base term `prefixBaseTerm` from the
bivariate prefix recurrence fails even with the corrected length-`k` suffix `v.tail ++ [a]`. -/
theorem erratum_bivariate_homogeneous_counterexample :
    toLaurentPS ℤ (weightedCleanWordPrefixPS {[(1 : Fin 2), 1]} (fun _ ↦ (1 : ℤ)) [0, 0]) ≠
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 ↦ IsClean {[(1 : Fin 2), 1]} ([0, 0] ++ [a])),
        PowerSeries.X *
          PowerSeries.C (LaurentPolynomial.T (alphaDiff {[(1 : Fin 2), 1]} [0, 0] a)) *
          toLaurentPS ℤ
            (weightedCleanWordPrefixPS {[(1 : Fin 2), 1]} (fun _ ↦ (1 : ℤ))
              ([0, 0].tail ++ [a])) := by
  intro heq
  have h2 := congrArg (PowerSeries.coeff 2) heq
  rw [fib_coeff2_lhs, fib_coeff2_hom_rhs] at h2
  have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 2) h2
  simp at hc

/-- Any formal power series vector solving the homogeneous transfer-matrix system
`W u = ∑ w, X * C (T u w) * W w` is identically zero. -/
theorem erratum_homogeneous_unique_zero {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
    (M : Finset (List A)) (k : ℕ)
    (T : Matrix (CleanState M k) (CleanState M k) (LaurentPolynomial R))
    (W : CleanState M k → PowerSeries (LaurentPolynomial R))
    (hW : ∀ u, W u = ∑ w, PowerSeries.X * PowerSeries.C (T u w) * W w) :
    W = 0 := by
  refine transferSystem_unique T (fun _ ↦ 0) W 0 ?_ ?_
  · intro u
    simpa using hW u
  · intro u
    simp

/-- The prefix weight-enumerator for `v = [0, 0]` and `M = {[1, 1]}` is nonzero, so it cannot
satisfy any homogeneous transfer-matrix system. -/
theorem erratum_fib_prefixPS_ne_zero :
    weightedCleanWordPrefixPS {[(1 : Fin 2), 1]} (fun _ ↦ (1 : ℤ)) [0, 0] ≠ 0 := by
  intro h0
  have h2 := congrArg (fun f ↦ (PowerSeries.coeff 2 (toLaurentPS ℤ f)).coeff 2) h0
  rw [fib_coeff2_lhs] at h2
  simp at h2

/-! ### Counterexample 3: Truncated suffix in the bivariate recurrence -/

/-- Counterexample showing that using the truncated length-`(k - 1)` suffix
`v.tail.dropLast ++ [a]` in the bivariate recurrence fails at degree `2`: the coefficient of
`x^2 y^2` is `1` on the left-hand side and `2` on the right-hand side. -/
theorem erratum_bivariate_truncated_suffix_counterexample :
    toLaurentPS ℤ (weightedCleanWordPrefixPS {[(1 : Fin 2), 1]} (fun _ ↦ (1 : ℤ)) [0, 0]) ≠
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 ↦ IsClean {[(1 : Fin 2), 1]} ([0, 0] ++ [a])),
        PowerSeries.X *
          PowerSeries.C (LaurentPolynomial.T (alphaDiff {[(1 : Fin 2), 1]} [0, 0] a)) *
          toLaurentPS ℤ
            (weightedCleanWordPrefixPS {[(1 : Fin 2), 1]} (fun _ ↦ (1 : ℤ))
              ([0, 0].tail.dropLast ++ [a])) := by
  intro heq
  have h2 := congrArg (PowerSeries.coeff 2) heq
  rw [fib_coeff2_lhs, fib_filter_00, map_sum, Fin.sum_univ_two] at h2
  have hterm : ∀ a : Fin 2,
      PowerSeries.coeff 2
        (PowerSeries.X *
          PowerSeries.C (LaurentPolynomial.T (alphaDiff fibM [(0 : Fin 2), 0] a)) *
          toLaurentPS ℤ
            (weightedCleanWordPrefixPS fibM (fun _ ↦ (1 : ℤ))
              ([(0 : Fin 2), 0].tail.dropLast ++ [a]))) =
        LaurentPolynomial.T 2 := by
    intro a
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_toLaurentPS,
      coeff_weightedCleanWordPrefixPS]
    fin_cases a
    · have hself : cleanWordsWithPrefix fibM [(0 : Fin 2)] 1 = {[(0 : Fin 2)]} :=
        cleanWordsWithPrefix_eq_self fibM isClean_fib_0
      change LaurentPolynomial.T (alphaDiff fibM [(0 : Fin 2), 0] 0) *
          (∑ w ∈ cleanWordsWithPrefix fibM [(0 : Fin 2)] 1,
            Polynomial.C (wordLetterWeight (fun _ ↦ (1 : ℤ)) w) *
              (Polynomial.X : Polynomial ℤ) ^ cleanNeighborCount fibM w).toLaurent =
        LaurentPolynomial.T 2
      rw [alphaDiff_fib_00_0, hself, Finset.sum_singleton, cleanNeighborCount_fib_0]
      simp [← LaurentPolynomial.T_add]
    · have hself : cleanWordsWithPrefix fibM [(1 : Fin 2)] 1 = {[(1 : Fin 2)]} :=
        cleanWordsWithPrefix_eq_self fibM isClean_fib_1
      change LaurentPolynomial.T (alphaDiff fibM [(0 : Fin 2), 0] 1) *
          (∑ w ∈ cleanWordsWithPrefix fibM [(1 : Fin 2)] 1,
            Polynomial.C (wordLetterWeight (fun _ ↦ (1 : ℤ)) w) *
              (Polynomial.X : Polynomial ℤ) ^ cleanNeighborCount fibM w).toLaurent =
        LaurentPolynomial.T 2
      rw [alphaDiff_fib_00_1, hself, Finset.sum_singleton, cleanNeighborCount_fib_1]
      simp [← LaurentPolynomial.T_add]
  rw [hterm 0, hterm 1] at h2
  have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 2) h2
  simp at hc

/-! ### Counterexample 4: Letter-weighted multivariate recurrences -/

private theorem laurent_C_mul_T2_eq_zero_imp {R : Type*} [CommRing R] {r : R}
    (h : LaurentPolynomial.C r * LaurentPolynomial.T 2 = 0) : r = 0 := by
  have hmul := congrArg (fun p : LaurentPolynomial R ↦ p * LaurentPolynomial.T (-2)) h
  simp only [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    mul_one, zero_mul] at hmul
  have hC : (Polynomial.C r).toLaurent = (0 : Polynomial R).toLaurent := by
    simpa [Polynomial.toLaurent_C] using hmul
  have hP : Polynomial.C r = 0 := LaurentPolynomial.leftInverse_trunc_toLaurent.injective hC
  simpa using hP

/-- Counterexample showing that omitting `prefixBaseTerm` from the letter-weighted multivariate
recurrence fails at degree `2`: the left-hand side has nonzero `x_0^2 y^2` coefficient while the
right-hand side vanishes at degree `2`. -/
theorem erratum_multivariate_homogeneous_counterexample :
    toLaurentPS (MvPolynomial (Fin 2) ℤ)
        (weightedCleanWordPrefixPS {[(1 : Fin 2), 1]}
          (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) [0, 0]) ≠
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 ↦ IsClean {[(1 : Fin 2), 1]} ([0, 0] ++ [a])),
        PowerSeries.X *
          PowerSeries.C
            (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) *
              LaurentPolynomial.T (alphaDiff {[(1 : Fin 2), 1]} [0, 0] a)) *
          toLaurentPS (MvPolynomial (Fin 2) ℤ)
            (weightedCleanWordPrefixPS {[(1 : Fin 2), 1]}
              (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) ([0, 0].tail ++ [a])) := by
  intro heq
  have h2 := congrArg (PowerSeries.coeff 2) heq
  rw [fib_coeff2_lhs, fib_coeff2_hom_rhs] at h2
  have hr := laurent_C_mul_T2_eq_zero_imp h2
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) hr
  simp at hev

/-- Counterexample showing that using the truncated suffix `v.tail.dropLast ++ [a]` in the
letter-weighted multivariate recurrence fails at degree `2`: the left-hand side gives
`x_0^2 y^2` while the right-hand side produces `(x_0^2 + x_0 x_1) y^2`. -/
theorem erratum_multivariate_truncated_suffix_counterexample :
    toLaurentPS (MvPolynomial (Fin 2) ℤ)
        (weightedCleanWordPrefixPS {[(1 : Fin 2), 1]}
          (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) [0, 0]) ≠
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 ↦ IsClean {[(1 : Fin 2), 1]} ([0, 0] ++ [a])),
        PowerSeries.X *
          PowerSeries.C
            (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) *
              LaurentPolynomial.T (alphaDiff {[(1 : Fin 2), 1]} [0, 0] a)) *
          toLaurentPS (MvPolynomial (Fin 2) ℤ)
            (weightedCleanWordPrefixPS {[(1 : Fin 2), 1]}
              (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)
              ([0, 0].tail.dropLast ++ [a])) := by
  intro heq
  have h2 := congrArg (PowerSeries.coeff 2) heq
  rw [fib_coeff2_lhs, fib_filter_00, map_sum, Fin.sum_univ_two] at h2
  have hterm : ∀ a : Fin 2,
      PowerSeries.coeff 2
        (PowerSeries.X *
          PowerSeries.C
            (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) *
              LaurentPolynomial.T (alphaDiff fibM [(0 : Fin 2), 0] a)) *
          toLaurentPS (MvPolynomial (Fin 2) ℤ)
            (weightedCleanWordPrefixPS fibM
              (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)
              ([(0 : Fin 2), 0].tail.dropLast ++ [a]))) =
        LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X a) *
          LaurentPolynomial.T 2 := by
    intro a
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_toLaurentPS,
      coeff_weightedCleanWordPrefixPS]
    fin_cases a
    · have hself : cleanWordsWithPrefix fibM [(0 : Fin 2)] 1 = {[(0 : Fin 2)]} :=
        cleanWordsWithPrefix_eq_self fibM isClean_fib_0
      change (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) *
            LaurentPolynomial.T (alphaDiff fibM [(0 : Fin 2), 0] 0)) *
          (∑ w ∈ cleanWordsWithPrefix fibM [(0 : Fin 2)] 1,
            Polynomial.C
              (wordLetterWeight (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) w) *
              (Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℤ)) ^
                cleanNeighborCount fibM w).toLaurent =
        LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0) *
          LaurentPolynomial.T 2
      rw [alphaDiff_fib_00_0, hself, Finset.sum_singleton, cleanNeighborCount_fib_0,
        wordLetterWeight_cons, wordLetterWeight_nil, mul_one, pow_one, map_mul,
        Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      calc
        (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) * LaurentPolynomial.T 1) *
            (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) * LaurentPolynomial.T 1)
            = (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) *
                LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2))) *
              (LaurentPolynomial.T 1 * LaurentPolynomial.T 1) := by ring
        _ = LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0) *
              LaurentPolynomial.T 2 := by
            rw [← map_mul, ← LaurentPolynomial.T_add]
            rfl
    · have hself : cleanWordsWithPrefix fibM [(1 : Fin 2)] 1 = {[(1 : Fin 2)]} :=
        cleanWordsWithPrefix_eq_self fibM isClean_fib_1
      change (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) *
            LaurentPolynomial.T (alphaDiff fibM [(0 : Fin 2), 0] 1)) *
          (∑ w ∈ cleanWordsWithPrefix fibM [(1 : Fin 2)] 1,
            Polynomial.C
              (wordLetterWeight (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) w) *
              (Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℤ)) ^
                cleanNeighborCount fibM w).toLaurent =
        LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) *
          LaurentPolynomial.T 2
      rw [alphaDiff_fib_00_1, hself, Finset.sum_singleton, cleanNeighborCount_fib_1,
        wordLetterWeight_cons, wordLetterWeight_nil, mul_one, pow_one, map_mul,
        Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      calc
        (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) * LaurentPolynomial.T 1) *
            (LaurentPolynomial.C (MvPolynomial.X (1 : Fin 2)) * LaurentPolynomial.T 1)
            = (LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2)) *
                LaurentPolynomial.C (MvPolynomial.X (1 : Fin 2))) *
              (LaurentPolynomial.T 1 * LaurentPolynomial.T 1) := by ring
        _ = LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) *
              LaurentPolynomial.T 2 := by
            rw [← map_mul, ← LaurentPolynomial.T_add]
            rfl
  rw [hterm 0, hterm 1] at h2
  have hzero :
      LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) *
        LaurentPolynomial.T 2 = (0 : LaurentPolynomial (MvPolynomial (Fin 2) ℤ)) := by
    have h2' :
        LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0) *
            LaurentPolynomial.T 2 + (0 : LaurentPolynomial (MvPolynomial (Fin 2) ℤ)) =
          LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0) *
            LaurentPolynomial.T 2 +
          LaurentPolynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) *
            LaurentPolynomial.T 2 := by
      simpa using h2
    exact (add_left_cancel h2').symm
  have hr := laurent_C_mul_T2_eq_zero_imp hzero
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) hr
  simp at hev

end Papers.arxiv_2304_11253
