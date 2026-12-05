module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg,
"Hilbert coefficients of quadratic algebras", arXiv:2311.02860 (v1),
https://arxiv.org/abs/2311.02860. Original paper copyright (c) 2023
Ralf Fröberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_02860.MonomialIdeals

import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Veronese Square Ideals and Unconditional Resolution of Conjecture 3

Formalization of the Veronese square ideal `(x_1, ..., x_n)^2`, an unconditional proof for all
`n : ℕ` of Fröberg's Veronese Hilbert-coefficient conjecture (Conjecture 3), and Example 2 from
Section 3 (lines 224–250) of Ralf Fröberg, *Hilbert coefficients of quadratic algebras*
(`arXiv:2311.02860v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.02860».isQuadraticIdeal_idealOfVars_sq`,
  `Papers.«arxiv-2311.02860».isHomogeneous_idealOfVars_sq`,
  `Papers.«arxiv-2311.02860».isMonomialIdeal_idealOfVars_sq`,
  `Papers.«arxiv-2311.02860».isArtinianRing_quotient_idealOfVars_sq`,
  `Papers.«arxiv-2311.02860».finrank_quotient_idealOfVars_sq_pow`,
  `Papers.«arxiv-2311.02860».length_quotient_idealOfVars_sq_pow`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_idealOfVars_sq`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_idealOfVars_sq_pow`: algebraic structure, colengths,
  and Hilbert series of powers of `idealOfVars (Fin n) k ^ 2`.
* `Papers.«arxiv-2311.02860».idealHilbertCoeff_idealOfVars_sq_eq_choose_mul_two_pow`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_idealOfVars_sq_eq_zero_of_lt`,
  `Papers.«arxiv-2311.02860».idealMultiplicity_idealOfVars_sq`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_idealOfVars_sq_pos_iff`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_idealOfVars_sq_ne_zero_iff`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_idealOfVars_sq_nonneg`,
  `Papers.«arxiv-2311.02860».veronese_length_binomial_identity`,
  `Papers.«arxiv-2311.02860».not_veronese_length_binomial_paper_raw`: unconditional resolution of
  all parts of Conjecture 3, repaired binomial colength identity, and concrete refutation of the
  unshifted binomial index at `s = 5, n = 4`.
* `Papers.«arxiv-2311.02860».length_quotient_idealOfVars_four_ten`,
  `Papers.«arxiv-2311.02860».example_two_binomial_eval`: Example 2 (`s = 5, n = 4`).
* `Papers.«arxiv-2311.02860».choose_two_mul_sub_one_add_three`,
  `Papers.«arxiv-2311.02860».choose_two_mul_sub_one_add_four`,
  `Papers.«arxiv-2311.02860».choose_two_mul_sub_one_add_five`: small-variable specializations of
  `veronese_length_binomial_identity` for `n = 3, 4, 5`.

## Source correspondence

* `arXiv:2311.02860v1`, Section 3, lines 224–226: `isQuadraticIdeal_idealOfVars_sq`,
  `finrank_quotient_idealOfVars_sq_pow`, `length_quotient_idealOfVars_sq_pow`,
  `hilbertSeriesTail_idealOfVars_sq`, `hilbertSeriesPoly_idealOfVars_sq_pow`.
* `arXiv:2311.02860v1`, Section 3, Conjecture 3 (lines 229–244, proved unconditionally):
  * Line 234: `idealHilbertCoeff_idealOfVars_sq_ne_zero_iff`,
    `idealHilbertCoeff_idealOfVars_sq_pos_iff`.
  * Lines 237–238: `idealHilbertCoeff_idealOfVars_sq_eq_choose_mul_two_pow`,
    `idealHilbertCoeff_idealOfVars_sq_eq_zero_of_lt`, `idealHilbertCoeff_idealOfVars_sq_nonneg`.
  * Line 242: `veronese_length_binomial_identity`, `not_veronese_length_binomial_paper_raw`.
* `arXiv:2311.02860v1`, Section 3, Example 2 (lines 246–248):
  `length_quotient_idealOfVars_four_ten`, `example_two_binomial_eval`.

## Formalization notes

* **Conjecture 3, third bullet (`main.tex` line 242)**: Writes `C(s + n - j, n - j)` instead of
  the standard Hilbert–Samuel basis element `C(s + n - j - 1, n - j)` from line 53 (and used in
  Example 2 on line 247). At `s = 5, n = 4`, the literal formula evaluates to `1365 ≠ 715 =
  C(13, 4)` (`not_veronese_length_binomial_paper_raw`); the repaired identity holds for all `n`
  and `1 ≤ s` (`veronese_length_binomial_identity`).
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For every commutative semiring `k` and `n : ℕ`, the Veronese square `idealOfVars (Fin n) k ^ 2`
is a quadratic ideal. -/
theorem isQuadraticIdeal_idealOfVars_sq (k : Type*) [CommSemiring k] (n : ℕ) :
    IsQuadraticIdeal (idealOfVars (Fin n) k ^ 2) := by
  rw [← squarefreeQuadMonomialIdeal_all_pairs k n]
  refine isQuadraticIdeal_squarefreeQuadMonomialIdeal ?_
  rintro _ ⟨i, j, _, rfl⟩
  simpa using (isHomogeneous_X k i).mul (isHomogeneous_X k j)

/-- For every commutative semiring `k` and `n : ℕ`, `idealOfVars (Fin n) k ^ 2` is homogeneous
with respect to the standard grading. -/
theorem isHomogeneous_idealOfVars_sq (k : Type*) [CommSemiring k] (n : ℕ) :
    (idealOfVars (Fin n) k ^ 2).IsHomogeneous (homogeneousSubmodule (Fin n) k) :=
  (isQuadraticIdeal_idealOfVars_sq k n).isHomogeneous

/-- For every commutative semiring `k` and `n : ℕ`, `idealOfVars (Fin n) k ^ 2` is a monomial
ideal. -/
theorem isMonomialIdeal_idealOfVars_sq (k : Type*) [CommSemiring k] (n : ℕ) :
    IsMonomialIdeal (idealOfVars (Fin n) k ^ 2) := by
  rw [← squarefreeQuadMonomialIdeal_all_pairs k n]
  refine isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X ?_
  rintro _ ⟨i, j, _, rfl⟩
  exact ⟨i, j, rfl⟩

/-- Over any field `k` and for every `n : ℕ`, the quotient by `idealOfVars (Fin n) k ^ 2` is an
Artinian ring. -/
theorem isArtinianRing_quotient_idealOfVars_sq (k : Type*) [Field k] (n : ℕ) :
    IsArtinianRing (MvPolynomial (Fin n) k ⧸ idealOfVars (Fin n) k ^ 2) := by
  rw [← squarefreeQuadMonomialIdeal_all_pairs k n]
  exact isArtinianRing_quotient_squarefreeQuadMonomialIdeal k n _

/-- Over any field `k`, for every `n : ℕ` and `1 ≤ s`, the `k`-vector-space dimension of
`MvPolynomial (Fin n) k ⧸ (idealOfVars (Fin n) k ^ 2) ^ s` equals
`Nat.choose (n + 2 * s - 1) n`. -/
theorem finrank_quotient_idealOfVars_sq_pow (k : Type*) [Field k] (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k (MvPolynomial (Fin n) k ⧸ (idealOfVars (Fin n) k ^ 2) ^ s) =
      Nat.choose (n + 2 * s - 1) n := by
  rw [← pow_mul, finrank_quotient_idealOfVars_pow (by omega : 1 ≤ 2 * s),
    show 2 * s - 1 + n = n + 2 * s - 1 by omega]

/-- Over any field `k`, for every `n : ℕ` and `1 ≤ s`, the `MvPolynomial (Fin n) k`-module length
of `MvPolynomial (Fin n) k ⧸ (idealOfVars (Fin n) k ^ 2) ^ s` equals
`(Nat.choose (n + 2 * s - 1) n : ℕ∞)`. -/
theorem length_quotient_idealOfVars_sq_pow (k : Type*) [Field k] (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    Module.length (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⧸ (idealOfVars (Fin n) k ^ 2) ^ s) =
      (Nat.choose (n + 2 * s - 1) n : ℕ∞) := by
  have := isArtinianRing_quotient_idealOfVars_sq k n
  have := isArtinianRing_quotient_pow (isHomogeneous_idealOfVars_sq k n) s
  rw [length_quotient_eq_finrank
      (isHomogeneous_ideal_pow (isHomogeneous_idealOfVars_sq k n) s),
    finrank_quotient_idealOfVars_sq_pow k n hs]

/-- For every field `k` and `n s : ℕ`, the high-degree Hilbert series tail `H_s` of the Veronese
square `idealOfVars (Fin n) k ^ 2` vanishes identically. -/
@[simp]
theorem hilbertSeriesTail_idealOfVars_sq (k : Type*) [Field k] (n s : ℕ) :
    hilbertSeriesTail k n (idealOfVars (Fin n) k ^ 2) s = 0 := by
  have := isArtinianRing_quotient_idealOfVars_sq k n
  rw [hilbertSeriesTail_eq_iff (isHomogeneous_idealOfVars_sq k n) s 0]
  refine ⟨fun _ _ ↦ Polynomial.coeff_zero _, fun i hi ↦ ?_⟩
  rw [← pow_mul, quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl hi, Nat.cast_zero,
    Polynomial.coeff_zero]

/-- For every field `k` and `n s : ℕ`, the Hilbert series polynomial of
`MvPolynomial (Fin n) k ⧸ (idealOfVars (Fin n) k ^ 2) ^ s` is the truncation below degree `2 * s`
of the polynomial-ring Hilbert series `∑ i < 2 * s, multichoose n i * X ^ i`. -/
theorem hilbertSeriesPoly_idealOfVars_sq_pow (k : Type*) [Field k] (n s : ℕ) :
    hilbertSeriesPoly k n ((idealOfVars (Fin n) k ^ 2) ^ s) =
      ∑ i ∈ Finset.range (2 * s), Polynomial.monomial i (n.multichoose i : ℤ) := by
  rw [hilbertSeriesPoly_pow_eq_add_hilbertSeriesTail, hilbertSeriesTail_idealOfVars_sq, add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [quotientHilbertFun_pow_of_le_idealOfVars_sq le_rfl (Finset.mem_range.mp hi)]

/-- Closed-form evaluation of the `j`-th Hilbert coefficient of `idealOfVars (Fin n) k ^ 2` for
all `n j : ℕ` satisfying `2 * j ≤ n`:
`e_j((x_1, ..., x_n)^2) = Nat.choose (n - j) j * 2 ^ (n - 2 * j)`. -/
theorem idealHilbertCoeff_idealOfVars_sq_eq_choose_mul_two_pow (k : Type*) [Field k] {n j : ℕ}
    (hj : 2 * j ≤ n) :
    idealHilbertCoeff k n (idealOfVars (Fin n) k ^ 2) j =
      (Nat.choose (n - j) j : ℤ) * 2 ^ (n - 2 * j) := by
  rw [idealHilbertCoeff_idealOfVars_sq (by omega), Ideal.Filtration.veroneseHilbertCoeff_of_le hj]

/-- Vanishing of the `j`-th Hilbert coefficient of `idealOfVars (Fin n) k ^ 2` in the range
`n < 2 * j` and `j ≤ n`. -/
theorem idealHilbertCoeff_idealOfVars_sq_eq_zero_of_lt (k : Type*) [Field k] {n j : ℕ}
    (hlt : n < 2 * j) (hj : j ≤ n) :
    idealHilbertCoeff k n (idealOfVars (Fin n) k ^ 2) j = 0 := by
  rw [idealHilbertCoeff_idealOfVars_sq hj, Ideal.Filtration.veroneseHilbertCoeff_of_gt hlt]

/-- Over any field `k` and for every `n : ℕ`, the Hilbert–Samuel multiplicity of
`idealOfVars (Fin n) k ^ 2` equals `2 ^ n`. -/
@[simp]
theorem idealMultiplicity_idealOfVars_sq (k : Type*) [Field k] (n : ℕ) :
    idealMultiplicity k n (idealOfVars (Fin n) k ^ 2) = 2 ^ n := by
  rw [idealMultiplicity_def,
    idealHilbertCoeff_idealOfVars_sq_eq_choose_mul_two_pow k (Nat.zero_le n), Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul]

/-- For every field `k`, `n : ℕ`, and `i ≤ n`, the `i`-th Hilbert coefficient of
`idealOfVars (Fin n) k ^ 2` is strictly positive if and only if `i ≤ n / 2`. -/
theorem idealHilbertCoeff_idealOfVars_sq_pos_iff (k : Type*) [Field k] {n i : ℕ} (hi : i ≤ n) :
    0 < idealHilbertCoeff k n (idealOfVars (Fin n) k ^ 2) i ↔ i ≤ n / 2 := by
  by_cases h2 : 2 * i ≤ n
  · rw [idealHilbertCoeff_idealOfVars_sq_eq_choose_mul_two_pow k h2]
    have hch : (0 : ℤ) < (Nat.choose (n - i) i : ℤ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpow : (0 : ℤ) < 2 ^ (n - 2 * i) := pow_pos (by decide) _
    exact ⟨fun _ ↦ by omega, fun _ ↦ mul_pos hch hpow⟩
  · rw [idealHilbertCoeff_idealOfVars_sq_eq_zero_of_lt k (by omega) hi]
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by omega⟩

/-- For every field `k`, `n : ℕ`, and `i ≤ n`, the `i`-th Hilbert coefficient of
`idealOfVars (Fin n) k ^ 2` is nonzero if and only if `i ≤ n / 2`. -/
theorem idealHilbertCoeff_idealOfVars_sq_ne_zero_iff (k : Type*) [Field k] {n i : ℕ}
    (hi : i ≤ n) :
    idealHilbertCoeff k n (idealOfVars (Fin n) k ^ 2) i ≠ 0 ↔ i ≤ n / 2 := by
  by_cases h2 : 2 * i ≤ n
  · have hpos := (idealHilbertCoeff_idealOfVars_sq_pos_iff k hi).mpr (by omega)
    exact ⟨fun _ ↦ by omega, fun _ ↦ hpos.ne'⟩
  · rw [idealHilbertCoeff_idealOfVars_sq_eq_zero_of_lt k (by omega) hi]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ by omega⟩

/-- For every field `k`, `n : ℕ`, and `i ≤ n`, the `i`-th Hilbert coefficient of
`idealOfVars (Fin n) k ^ 2` is nonnegative. -/
theorem idealHilbertCoeff_idealOfVars_sq_nonneg (k : Type*) [Field k] {n i : ℕ} (hi : i ≤ n) :
    0 ≤ idealHilbertCoeff k n (idealOfVars (Fin n) k ^ 2) i := by
  by_cases h : i ≤ n / 2
  · exact ((idealHilbertCoeff_idealOfVars_sq_pos_iff k hi).mpr h).le
  · rw [idealHilbertCoeff_idealOfVars_sq_eq_zero_of_lt k (by omega) hi]

/-- Alternating binomial expansion of the Veronese-square colength `Nat.choose (2 * s - 1 + n) n`
for all `n : ℕ` and `1 ≤ s`, with the Hilbert–Samuel binomial factor
`Nat.choose (s + n - j - 1) (n - j)`. -/
theorem veronese_length_binomial_identity (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose (2 * s - 1 + n) n : ℤ) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ j * 2 ^ (n - 2 * j) * (Nat.choose (n - j) j : ℤ) *
          (Nat.choose (s + n - j - 1) (n - j) : ℤ) :=
  Ideal.Filtration.choose_two_mul_sub_one_add_eq_sum n hs

/-- Concrete counterexample at `s = 5, n = 4` showing that replacing
`Nat.choose (s + n - j - 1) (n - j)` by `Nat.choose (s + n - j) (n - j)` yields `1365` on the
right-hand side rather than `Nat.choose 13 4 = 715`. -/
theorem not_veronese_length_binomial_paper_raw :
    (Nat.choose 13 4 : ℤ) ≠
      ∑ j ∈ Finset.range 3,
        (-1 : ℤ) ^ j * 2 ^ (4 - 2 * j) * (Nat.choose (4 - j) j : ℤ) *
          (Nat.choose (5 + 4 - j) (4 - j) : ℤ) := by
  decide

/-- At `s = 5, n = 4`, the module length of `MvPolynomial (Fin 4) k ⧸ idealOfVars (Fin 4) k ^ 10`
equals `Nat.choose 13 4`. -/
theorem length_quotient_idealOfVars_four_ten (k : Type*) [Field k] :
    Module.length (MvPolynomial (Fin 4) k)
      (MvPolynomial (Fin 4) k ⧸ idealOfVars (Fin 4) k ^ (2 * 5)) =
      (Nat.choose 13 4 : ℕ∞) := by
  rw [pow_mul, length_quotient_idealOfVars_sq_pow k 4 (by decide : 1 ≤ 5)]

/-- Explicit evaluation of `Nat.choose 13 4` in the degree-`4` Hilbert–Samuel binomial basis at
`s = 5`: `715 = 16 * 70 - 12 * 35 + 15`. -/
theorem example_two_binomial_eval :
    (Nat.choose 13 4 : ℤ) =
      16 * (Nat.choose 8 4 : ℤ) - 4 * 3 * (Nat.choose 7 3 : ℤ) + (Nat.choose 6 2 : ℤ) := by
  decide

/-- Degree-`3` Hilbert–Samuel expansion `C(2s + 2, 3) = 8 C(s + 2, 3) - 4 C(s + 1, 2)` for
`1 ≤ s`. -/
theorem choose_two_mul_sub_one_add_three {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose (2 * s - 1 + 3) 3 : ℤ) =
      8 * (Nat.choose (s + 2) 3 : ℤ) - 4 * (Nat.choose (s + 1) 2 : ℤ) := by
  rw [Ideal.Filtration.choose_two_mul_sub_one_add_eq_sum 3 hs, show 3 / 2 + 1 = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : s + 3 - 0 - 1 = s + 2 := by omega
  have h1 : s + 3 - 1 - 1 = s + 1 := by omega
  rw [h0, h1]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right]
  ring

/-- Degree-`4` Hilbert–Samuel expansion
`C(2s + 3, 4) = 16 C(s + 3, 4) - 12 C(s + 2, 3) + C(s + 1, 2)` for `1 ≤ s`. -/
theorem choose_two_mul_sub_one_add_four {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose (2 * s - 1 + 4) 4 : ℤ) =
      16 * (Nat.choose (s + 3) 4 : ℤ) - 12 * (Nat.choose (s + 2) 3 : ℤ) +
        (Nat.choose (s + 1) 2 : ℤ) := by
  rw [Ideal.Filtration.choose_two_mul_sub_one_add_eq_sum 4 hs, show 4 / 2 + 1 = 3 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : s + 4 - 0 - 1 = s + 3 := by omega
  have h1 : s + 4 - 1 - 1 = s + 2 := by omega
  have h2 : s + 4 - 2 - 1 = s + 1 := by omega
  rw [h0, h1, h2]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  ring

/-- Degree-`5` Hilbert–Samuel expansion
`C(2s + 4, 5) = 32 C(s + 4, 5) - 32 C(s + 3, 4) + 6 C(s + 2, 3)` for `1 ≤ s`. -/
theorem choose_two_mul_sub_one_add_five {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose (2 * s - 1 + 5) 5 : ℤ) =
      32 * (Nat.choose (s + 4) 5 : ℤ) - 32 * (Nat.choose (s + 3) 4 : ℤ) +
        6 * (Nat.choose (s + 2) 3 : ℤ) := by
  rw [Ideal.Filtration.choose_two_mul_sub_one_add_eq_sum 5 hs, show 5 / 2 + 1 = 3 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : s + 5 - 0 - 1 = s + 4 := by omega
  have h1 : s + 5 - 1 - 1 = s + 3 := by omega
  have h2 : s + 5 - 2 - 1 = s + 2 := by omega
  rw [h0, h1, h2]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, (by decide : Nat.choose 3 2 = 3)]
  ring

end Papers.arxiv_2311_02860
