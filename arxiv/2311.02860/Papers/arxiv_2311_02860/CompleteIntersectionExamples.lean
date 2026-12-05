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

public import Papers.arxiv_2311_02860.CompleteIntersection

/-!
# Small-Variable Quadratic Complete-Intersection Hilbert Series and Binomial Identities

Closed-form Hilbert series polynomials and binomial colength identities in `n = 2, 3, 4, 5`
variables from Section 2 (Example 1 and Corollary 8, lines 139–160) of Ralf Fröberg, *Hilbert
coefficients of quadratic algebras* (`arXiv:2311.02860v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.02860».hilbertSeriesPoly_quadratic_ci_fin_two`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_quadratic_ci_fin_two_ne_paper_raw`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_quadratic_ci_fin_three`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_quadratic_ci_fin_four`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_quadratic_ci_fin_five`: closed-form Hilbert series
  polynomials for quadratic complete intersections in `n = 2, 3, 4, 5` variables and refutation of
  the `n = 2` low-degree misprint.
* `Papers.«arxiv-2311.02860».hilbertSeriesPoly_rat_X_sq_fin_two`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_rat_X_sq_fin_three`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_rat_X_sq_fin_four`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_rat_X_sq_fin_five`: concrete `ℚ` witnesses.
* `Papers.«arxiv-2311.02860».choose_two_mul_add_one_two`,
  `Papers.«arxiv-2311.02860».choose_two_mul_add_two_three`,
  `Papers.«arxiv-2311.02860».choose_two_mul_add_three_four`,
  `Papers.«arxiv-2311.02860».choose_two_mul_add_four_five`: four binomial colength identities in
  `n = 2, 3, 4, 5` variables.

## Source correspondence

* `arXiv:2311.02860v1`, Section 2, Example 1 (lines 139–147):
  `hilbertSeriesPoly_quadratic_ci_fin_two`, `hilbertSeriesPoly_quadratic_ci_fin_two_ne_paper_raw`,
  `hilbertSeriesPoly_quadratic_ci_fin_three`, `hilbertSeriesPoly_quadratic_ci_fin_four`,
  `hilbertSeriesPoly_quadratic_ci_fin_five`, `hilbertSeriesPoly_rat_X_sq_fin_two`,
  `hilbertSeriesPoly_rat_X_sq_fin_three`, `hilbertSeriesPoly_rat_X_sq_fin_four`,
  `hilbertSeriesPoly_rat_X_sq_fin_five`.
* `arXiv:2311.02860v1`, Section 2, Corollary 8 (lines 151–160):
  `choose_two_mul_add_one_two`, `choose_two_mul_add_two_three`,
  `choose_two_mul_add_three_four`, `choose_two_mul_add_four_five`.
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial RingTheory.Sequence

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma coeff_sum_range_C_mul_X_pow (M : ℕ) (c : ℕ → ℤ) (i : ℕ) :
    (∑ m ∈ Finset.range M, Polynomial.C (c m) * Polynomial.X ^ m).coeff i =
      if i < M then c i else 0 := by
  simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single i (fun m _ hmi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hmi)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hi))),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact Finset.sum_eq_zero fun m hm ↦
      ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hm; omega)

private lemma sum_range_quadratic_ci_coeff_of_le_five {n s r : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (hs : 1 ≤ s) :
    ∑ j ∈ Finset.range s, Nat.choose (n + j - 1) (n - 1) * Nat.choose n (2 * s + r - 2 * j) =
      Nat.choose (s + n - 3) (n - 1) * Nat.choose n (4 + r) +
        Nat.choose (s + n - 2) (n - 1) * Nat.choose n (2 + r) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · rw [Finset.range_one, Finset.sum_singleton,
      show n + 0 - 1 = n - 1 by omega, show 1 + n - 2 = n - 1 by omega,
      show 2 * 1 + r - 2 * 0 = 2 + r by omega]
    have hfirst0 : Nat.choose (1 + n - 3) (n - 1) * Nat.choose n (4 + r) = 0 := by
      by_cases hn3 : n ≤ 3
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < 4 + r), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : 1 + n - 3 < n - 1), zero_mul]
    rw [hfirst0, zero_add]
  · have hsplit : Finset.range s = insert (s - 1) (Finset.range (s - 1)) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega]
      exact Finset.range_add_one
    have hsplit2 : Finset.range (s - 1) = insert (s - 2) (Finset.range (s - 2)) := by
      conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega]
      exact Finset.range_add_one
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self, hsplit2,
      Finset.sum_insert Finset.notMem_range_self]
    have hrest : ∑ j ∈ Finset.range (s - 2),
        Nat.choose (n + j - 1) (n - 1) * Nat.choose n (2 * s + r - 2 * j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * s + r - 2 * j), mul_zero]
    rw [hrest, add_zero, show n + (s - 1) - 1 = s + n - 2 by omega,
      show 2 * s + r - 2 * (s - 1) = 2 + r by omega, show n + (s - 2) - 1 = s + n - 3 by omega,
      show 2 * s + r - 2 * (s - 2) = 4 + r by omega, add_comm]

private lemma C_sum_quadratic_ci_coeff_of_le_five {n s r : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (hs : 1 ≤ s) :
    Polynomial.C
        (∑ j ∈ Finset.range s,
          (Nat.choose (n + j - 1) (n - 1) * Nat.choose n (2 * s + r - 2 * j) : ℤ)) =
      Polynomial.C
        ((Nat.choose n (4 + r) : ℤ) * (Nat.choose (s + n - 3) (n - 1) : ℤ) +
          (Nat.choose n (2 + r) : ℤ) * (Nat.choose (s + n - 2) (n - 1) : ℤ)) := by
  congr 1
  have h := sum_range_quadratic_ci_coeff_of_le_five (r := r) hn2 hn5 hs
  rw [mul_comm (Nat.choose (s + n - 3) (n - 1)), mul_comm (Nat.choose (s + n - 2) (n - 1))] at h
  exact_mod_cast h

/-- **Repaired Hilbert series polynomial for `n = 2` variables**: for any quadratic regular
sequence `f : Fin 2 → MvPolynomial (Fin 2) k` and `1 ≤ s`,
`hilbertSeriesPoly k 2 (Q ^ s) = ∑_{i < 2s} (i + 1) X^i + s X^{2s}`. -/
theorem hilbertSeriesPoly_quadratic_ci_fin_two {k : Type*} [Field k]
    {f : Fin 2 → MvPolynomial (Fin 2) k}
    (hreg : IsRegular (MvPolynomial (Fin 2) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly k 2 (Ideal.ofList (List.ofFn f) ^ s) =
      (∑ i ∈ Finset.range (2 * s), Polynomial.C ((i + 1 : ℕ) : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (s : ℤ) * Polynomial.X ^ (2 * s) := by
  rw [hilbertSeriesPoly_quadratic_ci hreg hf (by decide) hs]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show i + 2 - 1 = i + 1 by omega, show 2 - 1 = 1 by decide, Nat.choose_one_right]
  · rw [show 2 * s + 2 - 2 = 2 * s by omega, Finset.Icc_self, Finset.sum_singleton,
      show (2 * s : ℕ) = 2 * s + 0 from rfl,
      C_sum_quadratic_ci_coeff_of_le_five (n := 2) (r := 0) (by decide) (by decide) hs]
    simp [show s + 2 - 2 = s by omega, (by decide : Nat.choose 2 4 = 0)]

/-- Concrete `ℚ` instantiation of `hilbertSeriesPoly_quadratic_ci_fin_two` for
`Q = (X_0^2, X_1^2) ⊆ ℚ[X_0, X_1]`. -/
theorem hilbertSeriesPoly_rat_X_sq_fin_two {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly ℚ 2
      (Ideal.ofList (List.ofFn fun j : Fin 2 ↦ (X j : MvPolynomial (Fin 2) ℚ) ^ 2) ^ s) =
      (∑ i ∈ Finset.range (2 * s), Polynomial.C ((i + 1 : ℕ) : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (s : ℤ) * Polynomial.X ^ (2 * s) :=
  hilbertSeriesPoly_quadratic_ci_fin_two
    (isRegular_ofFn_X_pow (R := ℚ) 2 (m := 2) (by decide)) (isHomogeneous_X_sq ℚ 2) hs

/-- Refutation of the literal `n = 2` formula `∑_{i < 2s} (s + 1) X^i + s X^{2s}` on the quadratic
complete intersection `![X 0 ^ 2, X 1 ^ 2]` over `ℚ` for every `1 ≤ s`: its constant coefficient
is `1`, whereas the literal formula has constant coefficient `s + 1 ≥ 2`. -/
theorem hilbertSeriesPoly_quadratic_ci_fin_two_ne_paper_raw {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly ℚ 2
      (Ideal.ofList (List.ofFn ![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 2]) ^ s) ≠
      (∑ i ∈ Finset.range (2 * s), Polynomial.C ((s + 1 : ℕ) : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (s : ℤ) * Polynomial.X ^ (2 * s) := by
  intro heq
  have hf : ∀ j : Fin 2,
      ((![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 2]) j).IsHomogeneous 2 := by
    intro j; fin_cases j <;> simpa using (isHomogeneous_X ℚ _).pow 2
  have h0 := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0)
    ((hilbertSeriesPoly_quadratic_ci_fin_two isRegular_rat_X_sq_fin_two hf hs).symm.trans heq)
  simp only [Polynomial.coeff_add, coeff_sum_range_C_mul_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, show 0 < 2 * s by omega, ↓reduceIte, show 0 ≠ 2 * s by omega,
    mul_zero, add_zero] at h0
  omega

/-- **Explicit Hilbert series polynomial for `n = 3` variables**: for any quadratic regular
sequence `f : Fin 3 → MvPolynomial (Fin 3) k` and `1 ≤ s`,
`hilbertSeriesPoly k 3 (Q ^ s) = ∑_{i < 2s} C(i + 2, 2) X^i + 3 C(s + 1, 2) X^{2s} + C(s + 1, 2)
X^{2s + 1}`. -/
theorem hilbertSeriesPoly_quadratic_ci_fin_three {k : Type*} [Field k]
    {f : Fin 3 → MvPolynomial (Fin 3) k}
    (hreg : IsRegular (MvPolynomial (Fin 3) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly k 3 (Ideal.ofList (List.ofFn f) ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 2) 2 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (3 * (Nat.choose (s + 1) 2 : ℤ)) * Polynomial.X ^ (2 * s) +
        Polynomial.C (Nat.choose (s + 1) 2 : ℤ) * Polynomial.X ^ (2 * s + 1) := by
  rw [hilbertSeriesPoly_quadratic_ci hreg hf (by decide) hs,
    show 2 * s + 3 - 2 = 2 * s + 1 by omega,
    Finset.sum_Icc_succ_top (Nat.le_succ (2 * s)), Finset.Icc_self, Finset.sum_singleton,
    C_sum_quadratic_ci_coeff_of_le_five (n := 3) (r := 1) (by decide) (by decide) hs,
    show (2 * s : ℕ) = 2 * s + 0 from rfl,
    C_sum_quadratic_ci_coeff_of_le_five (n := 3) (r := 0) (by decide) (by decide) hs]
  simp only [show 3 - 1 = 2 by decide, show ∀ i : ℕ, i + 3 - 1 = i + 2 from fun _ ↦ rfl,
    show s + 3 - 2 = s + 1 by omega, (by decide : Nat.choose 3 4 = 0),
    (by decide : Nat.choose 3 5 = 0), (by decide : Nat.choose 3 2 = 3), Nat.choose_self,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, add_assoc]

/-- Concrete `ℚ` instantiation of `hilbertSeriesPoly_quadratic_ci_fin_three` for
`Q = (X_0^2, X_1^2, X_2^2) ⊆ ℚ[X_0, X_1, X_2]`. -/
theorem hilbertSeriesPoly_rat_X_sq_fin_three {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly ℚ 3
      (Ideal.ofList (List.ofFn fun j : Fin 3 ↦ (X j : MvPolynomial (Fin 3) ℚ) ^ 2) ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 2) 2 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (3 * (Nat.choose (s + 1) 2 : ℤ)) * Polynomial.X ^ (2 * s) +
        Polynomial.C (Nat.choose (s + 1) 2 : ℤ) * Polynomial.X ^ (2 * s + 1) :=
  hilbertSeriesPoly_quadratic_ci_fin_three
    (isRegular_ofFn_X_pow (R := ℚ) 3 (m := 2) (by decide)) (isHomogeneous_X_sq ℚ 3) hs

/-- **Explicit Hilbert series polynomial for `n = 4` variables**: for any quadratic regular
sequence `f : Fin 4 → MvPolynomial (Fin 4) k` and `1 ≤ s`, `hilbertSeriesPoly k 4 (Q ^ s)` equals
the four-part binomial expansion of degree `2 * s + 2`. -/
theorem hilbertSeriesPoly_quadratic_ci_fin_four {k : Type*} [Field k]
    {f : Fin 4 → MvPolynomial (Fin 4) k}
    (hreg : IsRegular (MvPolynomial (Fin 4) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly k 4 (Ideal.ofList (List.ofFn f) ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C ((Nat.choose (s + 1) 3 : ℤ) + 6 * (Nat.choose (s + 2) 3 : ℤ)) *
          Polynomial.X ^ (2 * s) +
        Polynomial.C (4 * (Nat.choose (s + 2) 3 : ℤ)) * Polynomial.X ^ (2 * s + 1) +
        Polynomial.C (Nat.choose (s + 2) 3 : ℤ) * Polynomial.X ^ (2 * s + 2) := by
  rw [hilbertSeriesPoly_quadratic_ci hreg hf (by decide) hs,
    show 2 * s + 4 - 2 = 2 * s + 2 by omega,
    Finset.sum_Icc_succ_top (by omega : 2 * s ≤ 2 * s + 2),
    Finset.sum_Icc_succ_top (Nat.le_succ (2 * s)), Finset.Icc_self, Finset.sum_singleton,
    C_sum_quadratic_ci_coeff_of_le_five (n := 4) (r := 2) (by decide) (by decide) hs,
    C_sum_quadratic_ci_coeff_of_le_five (n := 4) (r := 1) (by decide) (by decide) hs,
    show (2 * s : ℕ) = 2 * s + 0 from rfl,
    C_sum_quadratic_ci_coeff_of_le_five (n := 4) (r := 0) (by decide) (by decide) hs]
  simp only [show 4 - 1 = 3 by decide, show ∀ i : ℕ, i + 4 - 1 = i + 3 from fun _ ↦ rfl,
    show s + 4 - 3 = s + 1 by omega, show s + 4 - 2 = s + 2 by omega,
    (by decide : Nat.choose 4 2 = 6), (by decide : Nat.choose 4 3 = 4),
    (by decide : Nat.choose 4 5 = 0), (by decide : Nat.choose 4 6 = 0), Nat.choose_self,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, add_assoc]

/-- Concrete `ℚ` instantiation of `hilbertSeriesPoly_quadratic_ci_fin_four` for
`Q = (X_0^2, ..., X_3^2) ⊆ ℚ[X_0, ..., X_3]`. -/
theorem hilbertSeriesPoly_rat_X_sq_fin_four {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly ℚ 4
      (Ideal.ofList (List.ofFn fun j : Fin 4 ↦ (X j : MvPolynomial (Fin 4) ℚ) ^ 2) ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C ((Nat.choose (s + 1) 3 : ℤ) + 6 * (Nat.choose (s + 2) 3 : ℤ)) *
          Polynomial.X ^ (2 * s) +
        Polynomial.C (4 * (Nat.choose (s + 2) 3 : ℤ)) * Polynomial.X ^ (2 * s + 1) +
        Polynomial.C (Nat.choose (s + 2) 3 : ℤ) * Polynomial.X ^ (2 * s + 2) :=
  hilbertSeriesPoly_quadratic_ci_fin_four
    (isRegular_ofFn_X_pow (R := ℚ) 4 (m := 2) (by decide)) (isHomogeneous_X_sq ℚ 4) hs

/-- **Explicit Hilbert series polynomial for `n = 5` variables**: for any quadratic regular
sequence `f : Fin 5 → MvPolynomial (Fin 5) k` and `1 ≤ s`, `hilbertSeriesPoly k 5 (Q ^ s)` equals
the five-part binomial expansion of degree `2 * s + 3`. -/
theorem hilbertSeriesPoly_quadratic_ci_fin_five {k : Type*} [Field k]
    {f : Fin 5 → MvPolynomial (Fin 5) k}
    (hreg : IsRegular (MvPolynomial (Fin 5) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly k 5 (Ideal.ofList (List.ofFn f) ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 4) 4 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (5 * (Nat.choose (s + 2) 4 : ℤ) + 10 * (Nat.choose (s + 3) 4 : ℤ)) *
          Polynomial.X ^ (2 * s) +
        Polynomial.C ((Nat.choose (s + 2) 4 : ℤ) + 10 * (Nat.choose (s + 3) 4 : ℤ)) *
          Polynomial.X ^ (2 * s + 1) +
        Polynomial.C (5 * (Nat.choose (s + 3) 4 : ℤ)) * Polynomial.X ^ (2 * s + 2) +
        Polynomial.C (Nat.choose (s + 3) 4 : ℤ) * Polynomial.X ^ (2 * s + 3) := by
  rw [hilbertSeriesPoly_quadratic_ci hreg hf (by decide) hs,
    show 2 * s + 5 - 2 = 2 * s + 3 by omega,
    Finset.sum_Icc_succ_top (by omega : 2 * s ≤ 2 * s + 3),
    Finset.sum_Icc_succ_top (by omega : 2 * s ≤ 2 * s + 2),
    Finset.sum_Icc_succ_top (Nat.le_succ (2 * s)), Finset.Icc_self, Finset.sum_singleton,
    C_sum_quadratic_ci_coeff_of_le_five (n := 5) (r := 3) (by decide) (by decide) hs,
    C_sum_quadratic_ci_coeff_of_le_five (n := 5) (r := 2) (by decide) (by decide) hs,
    C_sum_quadratic_ci_coeff_of_le_five (n := 5) (r := 1) (by decide) (by decide) hs,
    show (2 * s : ℕ) = 2 * s + 0 from rfl,
    C_sum_quadratic_ci_coeff_of_le_five (n := 5) (r := 0) (by decide) (by decide) hs]
  simp only [show 5 - 1 = 4 by decide, show ∀ i : ℕ, i + 5 - 1 = i + 4 from fun _ ↦ rfl,
    show s + 5 - 3 = s + 2 by omega, show s + 5 - 2 = s + 3 by omega,
    (by decide : Nat.choose 5 2 = 10), (by decide : Nat.choose 5 3 = 10),
    (by decide : Nat.choose 5 4 = 5), (by decide : Nat.choose 5 6 = 0),
    (by decide : Nat.choose 5 7 = 0), Nat.choose_self, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, add_assoc]

/-- Concrete `ℚ` instantiation of `hilbertSeriesPoly_quadratic_ci_fin_five` for
`Q = (X_0^2, ..., X_4^2) ⊆ ℚ[X_0, ..., X_4]`. -/
theorem hilbertSeriesPoly_rat_X_sq_fin_five {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly ℚ 5
      (Ideal.ofList (List.ofFn fun j : Fin 5 ↦ (X j : MvPolynomial (Fin 5) ℚ) ^ 2) ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 4) 4 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (5 * (Nat.choose (s + 2) 4 : ℤ) + 10 * (Nat.choose (s + 3) 4 : ℤ)) *
          Polynomial.X ^ (2 * s) +
        Polynomial.C ((Nat.choose (s + 2) 4 : ℤ) + 10 * (Nat.choose (s + 3) 4 : ℤ)) *
          Polynomial.X ^ (2 * s + 1) +
        Polynomial.C (5 * (Nat.choose (s + 3) 4 : ℤ)) * Polynomial.X ^ (2 * s + 2) +
        Polynomial.C (Nat.choose (s + 3) 4 : ℤ) * Polynomial.X ^ (2 * s + 3) :=
  hilbertSeriesPoly_quadratic_ci_fin_five
    (isRegular_ofFn_X_pow (R := ℚ) 5 (m := 2) (by decide)) (isHomogeneous_X_sq ℚ 5) hs

private lemma eval_one_sum_range_choose_low_deg {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (∑ i ∈ Finset.range (2 * s),
      Polynomial.C (Nat.choose (i + (n - 1)) (n - 1) : ℤ) * Polynomial.X ^ i).eval 1 =
      (Nat.choose (2 * s + (n - 1)) n : ℤ) := by
  rw [Polynomial.eval_finsetSum]
  have hcongr : ∑ i ∈ Finset.range (2 * s), Nat.choose (i + (n - 1)) (n - 1) =
      Nat.choose (2 * s + (n - 1)) n := by
    rw [show 2 * s + (n - 1) = n + 2 * s - 1 by omega, ← sum_range_choose_low_deg hn hs]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show i + (n - 1) = i + n - 1 by omega]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, ← Nat.cast_sum, hcongr]

/-- Binomial colength identity for `n = 2` variables:
`Nat.choose (2 * s + 1) 2 + s = 4 * Nat.choose (s + 1) 2` for every `s : ℕ`. -/
theorem choose_two_mul_add_one_two (s : ℕ) :
    Nat.choose (2 * s + 1) 2 + s = 4 * Nat.choose (s + 1) 2 := by
  cases s with
  | zero => rfl
  | succ s =>
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    have heval := eval_one_rat_X_sq_pow (n := 2) hs
    rw [hilbertSeriesPoly_rat_X_sq_fin_two hs, Polynomial.eval_add] at heval
    have hlow : (∑ i ∈ Finset.range (2 * (s + 1)),
        Polynomial.C ((i + 1 : ℕ) : ℤ) * Polynomial.X ^ i).eval 1 =
        (Nat.choose (2 * (s + 1) + 1) 2 : ℤ) := by
      simpa [Nat.choose_one_right] using
        eval_one_sum_range_choose_low_deg (n := 2) (by decide) hs
    rw [hlow] at heval
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, show s + 1 + 2 - 1 = s + 2 by omega] at heval
    exact_mod_cast heval

/-- Binomial colength identity for `n = 3` variables:
`Nat.choose (2 * s + 2) 3 + 4 * Nat.choose (s + 1) 2 = 8 * Nat.choose (s + 2) 3` for every `s`. -/
theorem choose_two_mul_add_two_three (s : ℕ) :
    Nat.choose (2 * s + 2) 3 + 4 * Nat.choose (s + 1) 2 = 8 * Nat.choose (s + 2) 3 := by
  cases s with
  | zero => rfl
  | succ s =>
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    have heval := eval_one_rat_X_sq_pow (n := 3) hs
    rw [hilbertSeriesPoly_rat_X_sq_fin_three hs, Polynomial.eval_add, Polynomial.eval_add,
      eval_one_sum_range_choose_low_deg (n := 3) (by decide) hs] at heval
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, show s + 1 + 3 - 1 = s + 3 by omega, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] at heval
    have hint : (Nat.choose (2 * (s + 1) + 2) 3 : ℤ) + 4 * (Nat.choose (s + 1 + 1) 2 : ℤ) =
        8 * (Nat.choose (s + 1 + 2) 3 : ℤ) := by
      rw [show s + 1 + 2 = s + 3 by omega]; linarith
    exact_mod_cast hint

/-- Binomial colength identity for `n = 4` variables:
`Nat.choose (2 * s + 3) 4 + Nat.choose (s + 1) 3 + 11 * Nat.choose (s + 2) 3 =
16 * Nat.choose (s + 3) 4` for every `s : ℕ`. -/
theorem choose_two_mul_add_three_four (s : ℕ) :
    Nat.choose (2 * s + 3) 4 + Nat.choose (s + 1) 3 + 11 * Nat.choose (s + 2) 3 =
      16 * Nat.choose (s + 3) 4 := by
  cases s with
  | zero => rfl
  | succ s =>
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    have heval := eval_one_rat_X_sq_pow (n := 4) hs
    rw [hilbertSeriesPoly_rat_X_sq_fin_four hs, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_add, eval_one_sum_range_choose_low_deg (n := 4) (by decide) hs] at heval
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, show s + 1 + 4 - 1 = s + 4 by omega, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] at heval
    have hint : (Nat.choose (2 * (s + 1) + 3) 4 : ℤ) + (Nat.choose (s + 1 + 1) 3 : ℤ) +
        11 * (Nat.choose (s + 1 + 2) 3 : ℤ) = 16 * (Nat.choose (s + 1 + 3) 4 : ℤ) := by
      rw [show s + 1 + 3 = s + 4 by omega]; linarith
    exact_mod_cast hint

/-- Binomial colength identity for `n = 5` variables:
`Nat.choose (2 * s + 4) 5 + 6 * Nat.choose (s + 2) 4 + 26 * Nat.choose (s + 3) 4 =
32 * Nat.choose (s + 4) 5` for every `s : ℕ`. -/
theorem choose_two_mul_add_four_five (s : ℕ) :
    Nat.choose (2 * s + 4) 5 + 6 * Nat.choose (s + 2) 4 + 26 * Nat.choose (s + 3) 4 =
      32 * Nat.choose (s + 4) 5 := by
  cases s with
  | zero => rfl
  | succ s =>
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    have heval := eval_one_rat_X_sq_pow (n := 5) hs
    rw [hilbertSeriesPoly_rat_X_sq_fin_five hs, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_add, Polynomial.eval_add,
      eval_one_sum_range_choose_low_deg (n := 5) (by decide) hs] at heval
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, show s + 1 + 5 - 1 = s + 5 by omega, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] at heval
    have hint : (Nat.choose (2 * (s + 1) + 4) 5 : ℤ) + 6 * (Nat.choose (s + 1 + 2) 4 : ℤ) +
        26 * (Nat.choose (s + 1 + 3) 4 : ℤ) = 32 * (Nat.choose (s + 1 + 4) 5 : ℤ) := by
      rw [show s + 1 + 4 = s + 5 by omega]; linarith
    exact_mod_cast hint

end Papers.arxiv_2311_02860
