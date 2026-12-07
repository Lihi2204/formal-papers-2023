module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Iterated commutators, binomial power expansions, and eigenspace preservation

This module develops the associative-algebra commutator calculus and operator-theoretic eigenspace
tools used in the construction of infinite-dimensional representations of polynomial symmetry
algebras.

## Main declarations

* `comm`, `anticomm`, `adIter`: ring commutator, anticommutator, and iterated adjoint action in an
  associative ring, together with `adIter_eq_ad_pow` linking `adIter` to `LieAlgebra.ad`.
* `comm_pow_left_eq_sum_telescoping` and `comm_pow_right_eq_sum_telescoping`: telescoping
  commutator identities for powers.
* `pow_mul_eq_sum_adIter`, `mul_pow_eq_sum_adIter`, `comm_pow_left_eq_sum_adIter_right`,
  `comm_pow_left_eq_sum_adIter_left`, and `comm_pow_left_eq_sum_range_left`: exact binomial
  power-commutator expansions.
* `lemma23PaperRHS` and `erratum_lemma23_counterexample`: explicit `2 × 2` integer matrix
  counterexample showing that the literal double-sum formula in eq. `\eqref{eq: comu}` does not
  match `[A^n, B]` at `n = 1` and `n = 2`.
* `apply_mem_eigenspace_of_commute` and `monomial_mem_eigenspace_of_commute`: preservation of
  `Module.End.eigenspace H E` under commuting operators and their monomials.
* `polyDerive`, `comm_pow_eq_derivative_aeval`, `comm_aeval_eq_polyDerive`,
  `adIter_aeval_eq_iterate_polyDerive`, and `adIter_eq_iterate_polyDerive`: polynomial derivation
  calculus for commutators and iterated commutators.
* `aeval_apply_of_eigenvector` and `apply_pow_of_comm_aeval`: evaluation of polynomials and powers
  of commuting-polynomial operators on eigenvectors.

## Source correspondence

* Section 2 (lines 130–228) of Marquette–Zhang–Zhang, `arXiv:2302.11945v2`:
  - Eigenspace preservation (`\label{eq:a1}`, lines 154–162):
    `apply_mem_eigenspace_of_commute`, `monomial_mem_eigenspace_of_commute`.
  - Binomial power-commutator expansion (`\label{2.3}`, lines 207–224):
    repaired identities `pow_mul_eq_sum_adIter`, `mul_pow_eq_sum_adIter`,
    `comm_pow_left_eq_sum_adIter_right`, `comm_pow_left_eq_sum_adIter_left`,
    `comm_pow_left_eq_sum_range_left`, and disproof `erratum_lemma23_counterexample`.
  - Telescoping power commutator (Remark 2.2, line 227):
    `comm_pow_left_eq_sum_telescoping`, `comm_pow_right_eq_sum_telescoping`.

## Formalization Notes

* In `arXiv:2302.11945v2`, Lemma 2.1 (`\label{2.3}`, eq. `\eqref{eq: comu}`, line 210), the stated
  double sum `∑_{ℓ=0}^{n-1} ∑_{j=0}^{n-ℓ} (-1)^j C(n,j) C(j,ℓ) A^ℓ ad_A^{n-j}(B)` disagrees with
  `[A^n, B]` already at `n = 1` (where the right-hand side evaluates to `[A, B] - B` instead of
  `[A, B]`) and at `n = 2`. See `erratum_lemma23_counterexample` and the repaired single-sum
  identities `comm_pow_left_eq_sum_adIter_left` and `comm_pow_left_eq_sum_range_left`.
-/

public section

namespace Papers.arxiv_2302_11945

open Finset

/-! ### Commutator, anticommutator, and iterated adjoint action -/

section Commutator

variable {A : Type*} [Ring A]

/-- The ring commutator `[a, b] = a * b - b * a` in an associative ring. -/
def comm (a b : A) : A := a * b - b * a

/-- The ring anticommutator `{a, b} = a * b + b * a` in an associative ring. -/
def anticomm (a b : A) : A := a * b + b * a

/-- Unfolding lemma for `comm`. -/
theorem comm_def (a b : A) : comm a b = a * b - b * a := by rfl

/-- Unfolding lemma for `anticomm`. -/
theorem anticomm_def (a b : A) : anticomm a b = a * b + b * a := by rfl

/-- The ring commutator agrees with the canonical associative Lie bracket `Ring.lie_def`. -/
theorem comm_eq_lie (a b : A) : comm a b = ⁅a, b⁆ := by rfl

@[simp]
theorem comm_self (a : A) : comm a a = 0 := sub_self (a * a)

@[simp]
theorem comm_zero_left (b : A) : comm (0 : A) b = 0 := by
  simp [comm_def]

@[simp]
theorem comm_zero_right (a : A) : comm a (0 : A) = 0 := by
  simp [comm_def]

@[simp]
theorem comm_one_left (b : A) : comm (1 : A) b = 0 := by
  simp [comm_def]

@[simp]
theorem comm_one_right (a : A) : comm a (1 : A) = 0 := by
  simp [comm_def]

theorem comm_antisymm (a b : A) : comm a b = -comm b a := by
  simp [comm_def]

theorem comm_neg_left (a b : A) : comm (-a) b = -comm a b := by
  simp only [comm_def, neg_mul, mul_neg]
  abel

theorem comm_neg_right (a b : A) : comm a (-b) = -comm a b := by
  simp only [comm_def, neg_mul, mul_neg]
  abel

theorem comm_add_left (a₁ a₂ b : A) : comm (a₁ + a₂) b = comm a₁ b + comm a₂ b := by
  simp only [comm_def, add_mul, mul_add]
  abel

theorem comm_add_right (a b₁ b₂ : A) : comm a (b₁ + b₂) = comm a b₁ + comm a b₂ := by
  simp only [comm_def, add_mul, mul_add]
  abel

theorem comm_sub_left (a₁ a₂ b : A) : comm (a₁ - a₂) b = comm a₁ b - comm a₂ b := by
  simp only [comm_def, sub_mul, mul_sub]
  abel

theorem comm_sub_right (a b₁ b₂ : A) : comm a (b₁ - b₂) = comm a b₁ - comm a b₂ := by
  simp only [comm_def, sub_mul, mul_sub]
  abel

theorem comm_mul_left (a₁ a₂ b : A) :
    comm (a₁ * a₂) b = a₁ * comm a₂ b + comm a₁ b * a₂ := by
  simp only [comm_def, mul_sub, sub_mul, mul_assoc]
  abel

theorem comm_mul_right (a b₁ b₂ : A) :
    comm a (b₁ * b₂) = comm a b₁ * b₂ + b₁ * comm a b₂ := by
  simp only [comm_def, mul_sub, sub_mul, mul_assoc]
  abel

theorem comm_eq_zero_iff_commute (a b : A) : comm a b = 0 ↔ Commute a b := by
  rw [comm_def, sub_eq_zero, Commute, SemiconjBy]

@[simp]
theorem anticomm_zero_left (b : A) : anticomm (0 : A) b = 0 := by
  simp [anticomm_def]

@[simp]
theorem anticomm_zero_right (a : A) : anticomm a (0 : A) = 0 := by
  simp [anticomm_def]

@[simp]
theorem anticomm_one_left (b : A) : anticomm (1 : A) b = b + b := by
  simp [anticomm_def]

@[simp]
theorem anticomm_one_right (a : A) : anticomm a (1 : A) = a + a := by
  simp [anticomm_def]

theorem anticomm_symm (a b : A) : anticomm a b = anticomm b a := by
  rw [anticomm_def, anticomm_def, add_comm]

theorem anticomm_add_left (a₁ a₂ b : A) :
    anticomm (a₁ + a₂) b = anticomm a₁ b + anticomm a₂ b := by
  simp only [anticomm_def, add_mul, mul_add]
  abel

theorem anticomm_add_right (a b₁ b₂ : A) :
    anticomm a (b₁ + b₂) = anticomm a b₁ + anticomm a b₂ := by
  simp only [anticomm_def, add_mul, mul_add]
  abel

theorem mul_eq_add_comm (a b : A) : a * b = b * a + comm a b := by
  rw [comm_def]
  abel

theorem mul_eq_sub_comm (a b : A) : b * a = a * b - comm a b := by
  rw [comm_def]
  abel

/-- The `k`-fold iterated commutator `ad_a^k(b) = [a, [a, ..., [a, b]...]]`. -/
def adIter (a : A) : ℕ → A → A
  | 0, b => b
  | k + 1, b => comm a (adIter a k b)

@[simp]
theorem adIter_zero (a b : A) : adIter a 0 b = b := by rfl

@[simp]
theorem adIter_succ (a b : A) (k : ℕ) : adIter a (k + 1) b = comm a (adIter a k b) := by rfl

theorem adIter_one (a b : A) : adIter a 1 b = comm a b := by rfl

@[simp]
theorem adIter_zero_right (a : A) (k : ℕ) : adIter a k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, comm_zero_right]

theorem adIter_add (a b₁ b₂ : A) (k : ℕ) :
    adIter a k (b₁ + b₂) = adIter a k b₁ + adIter a k b₂ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, comm_add_right, ← adIter_succ, ← adIter_succ]

theorem adIter_sub (a b₁ b₂ : A) (k : ℕ) :
    adIter a k (b₁ - b₂) = adIter a k b₁ - adIter a k b₂ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, comm_sub_right, ← adIter_succ, ← adIter_succ]

theorem adIter_neg (a b : A) (k : ℕ) :
    adIter a k (-b) = -adIter a k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, comm_neg_right, ← adIter_succ]

theorem adIter_nsmul (a b : A) (k n : ℕ) :
    adIter a k (n • b) = n • adIter a k b := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, adIter_add, ih, succ_nsmul]

theorem adIter_zsmul (a b : A) (k : ℕ) (z : ℤ) :
    adIter a k (z • b) = z • adIter a k b := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_zsmul, one_zsmul, adIter_add, ih, add_zsmul, one_zsmul]
  | pred n _ =>
    simp only [sub_eq_add_neg, add_zsmul, neg_zsmul, one_zsmul, adIter_add, adIter_neg,
      natCast_zsmul, adIter_nsmul]

theorem adIter_add_index (a b : A) (m n : ℕ) :
    adIter a (m + n) b = adIter a m (adIter a n b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, adIter_succ, ih, adIter_succ]

end Commutator

section AlgebraCommutator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The commutator agrees with the adjoint operator `LieAlgebra.ad R A`. -/
theorem comm_eq_ad (a b : A) : comm a b = LieAlgebra.ad R A a b := by rfl

theorem comm_smul_left (r : R) (a b : A) : comm (r • a) b = r • comm a b := by
  simp only [comm_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

theorem comm_smul_right (r : R) (a b : A) : comm a (r • b) = r • comm a b := by
  simp only [comm_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

theorem anticomm_smul_left (r : R) (a b : A) : anticomm (r • a) b = r • anticomm a b := by
  simp only [anticomm_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

theorem anticomm_smul_right (r : R) (a b : A) : anticomm a (r • b) = r • anticomm a b := by
  simp only [anticomm_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

theorem adIter_smul (r : R) (a b : A) (k : ℕ) :
    adIter a k (r • b) = r • adIter a k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adIter_succ, ih, comm_smul_right, ← adIter_succ]

/-- The `k`-fold iterated commutator `adIter a k b` coincides with `(LieAlgebra.ad R A a ^ k) b`. -/
theorem adIter_eq_ad_pow (a b : A) (k : ℕ) :
    adIter a k b = (LieAlgebra.ad R A a ^ k) b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [adIter_succ, ih, pow_succ', mul_apply_eq_comp, ← comm_eq_ad (R := R)]

end AlgebraCommutator

/-! ### Telescoping power-commutator identities (Remark 2.4) -/

section Telescoping

variable {A : Type*} [Ring A]

/-- Telescoping expansion of `[a ^ n, b]` in an associative ring. -/
theorem comm_pow_left_eq_sum_telescoping (a b : A) (n : ℕ) :
    comm (a ^ n) b = ∑ j ∈ Finset.range n, a ^ j * comm a b * a ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', comm_mul_left, ih, Finset.mul_sum, Finset.sum_range_succ']
    have hshift :
        ∑ j ∈ Finset.range n, a * (a ^ j * comm a b * a ^ (n - 1 - j)) =
          ∑ j ∈ Finset.range n, a ^ (j + 1) * comm a b * a ^ (n - (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [← mul_assoc]
      rw [← pow_succ', Nat.sub_sub, add_comm 1 j]
    simp only [Nat.add_sub_cancel, hshift, pow_zero, one_mul, Nat.sub_zero, add_comm]

/-- Telescoping expansion of `[a, b ^ n]` in an associative ring. -/
theorem comm_pow_right_eq_sum_telescoping (a b : A) (n : ℕ) :
    comm a (b ^ n) = ∑ j ∈ Finset.range n, b ^ j * comm a b * b ^ (n - 1 - j) := by
  rw [comm_antisymm a (b ^ n), comm_pow_left_eq_sum_telescoping, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [comm_antisymm b a, mul_neg, neg_mul, neg_neg]

end Telescoping

/-! ### Binomial power-commutator expansions (Repaired Lemma 2.3) -/

section BinomialExpansion

variable {A : Type*} [Ring A]

/-- Moving `a ^ n` to the right of `b` via iterated commutators:
`a ^ n * b = ∑ k ∈ range (n + 1), C(n, k) • (ad_a^k(b) * a ^ (n - k))`. -/
theorem pow_mul_eq_sum_adIter (a b : A) (n : ℕ) :
    a ^ n * b =
      ∑ k ∈ Finset.range (n + 1), n.choose k • (adIter a k b * a ^ (n - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hstep :
        ∑ k ∈ Finset.range (n + 1), a * (n.choose k • (adIter a k b * a ^ (n - k))) =
          ∑ k ∈ Finset.range (n + 1), n.choose k • (adIter a (k + 1) b * a ^ (n - k)) +
            ∑ k ∈ Finset.range (n + 1), n.choose k • (adIter a k b * a ^ (n + 1 - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_smul_comm, ← smul_add]
      congr 1
      have hcomm : a * adIter a k b = adIter a (k + 1) b + adIter a k b * a := by
        rw [adIter_succ, comm_def]
        abel
      calc
        a * (adIter a k b * a ^ (n - k))
            = (a * adIter a k b) * a ^ (n - k) := by rw [mul_assoc]
        _ = (adIter a (k + 1) b + adIter a k b * a) * a ^ (n - k) := by rw [hcomm]
        _ = adIter a (k + 1) b * a ^ (n - k) + adIter a k b * (a * a ^ (n - k)) := by
              rw [add_mul, mul_assoc]
        _ = adIter a (k + 1) b * a ^ (n - k) + adIter a k b * a ^ (n + 1 - k) := by
              rw [← pow_succ', Nat.sub_add_comm hkn]
    rw [hstep]
    rw [Finset.sum_range_succ (fun k ↦ n.choose k • (adIter a (k + 1) b * a ^ (n - k))) n]
    rw [Finset.sum_range_succ' (fun k ↦ n.choose k • (adIter a k b * a ^ (n + 1 - k))) n]
    have hcombine :
        ∑ k ∈ Finset.range n, n.choose k • (adIter a (k + 1) b * a ^ (n - k)) +
          ∑ k ∈ Finset.range n, n.choose (k + 1) • (adIter a (k + 1) b * a ^ (n + 1 - (k + 1))) =
            ∑ k ∈ Finset.range n,
              (n + 1).choose (k + 1) • (adIter a (k + 1) b * a ^ (n + 1 - (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, ← add_nsmul, Nat.choose_succ_succ]
    rw [Finset.sum_range_succ (fun k ↦ (n + 1).choose k • (adIter a k b * a ^ (n + 1 - k))) (n + 1),
      Finset.sum_range_succ' (fun k ↦ (n + 1).choose k • (adIter a k b * a ^ (n + 1 - k))) n]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, one_nsmul, Nat.choose_zero_right,
      Nat.sub_zero]
    rw [← hcombine]
    abel

/-- Moving `a ^ n` to the left of `b` via iterated commutators:
`b * a ^ n = ∑ k ∈ range (n + 1), ((-1) ^ k * C(n, k)) • (a ^ (n - k) * ad_a^k(b))`. -/
theorem mul_pow_eq_sum_adIter (a b : A) (n : ℕ) :
    b * a ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • (a ^ (n - k) * adIter a k b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
            (((-1 : ℤ) ^ k * (n.choose k : ℤ)) • (a ^ (n - k) * adIter a k b)) * a =
          ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • (a ^ (n + 1 - k) * adIter a k b) +
          ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℤ) ^ (k + 1) * (n.choose k : ℤ)) • (a ^ (n - k) * adIter a (k + 1) b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcomm : adIter a k b * a = a * adIter a k b - adIter a (k + 1) b := by
        rw [adIter_succ, comm_def]
        abel
      have hsign : (-1 : ℤ) ^ (k + 1) * (n.choose k : ℤ) = -((-1 : ℤ) ^ k * (n.choose k : ℤ)) := by
        rw [pow_succ]
        ring
      rw [smul_mul_assoc, hsign, neg_zsmul, ← sub_eq_add_neg, ← zsmul_sub]
      congr 1
      calc
        a ^ (n - k) * adIter a k b * a
            = a ^ (n - k) * (adIter a k b * a) := by rw [mul_assoc]
        _ = a ^ (n - k) * (a * adIter a k b - adIter a (k + 1) b) := by rw [hcomm]
        _ = (a ^ (n - k) * a) * adIter a k b - a ^ (n - k) * adIter a (k + 1) b := by
              rw [mul_sub, mul_assoc]
        _ = a ^ (n + 1 - k) * adIter a k b - a ^ (n - k) * adIter a (k + 1) b := by
              rw [← pow_succ, Nat.sub_add_comm hkn]
    rw [hstep]
    rw [Finset.sum_range_succ'
      (fun k ↦ ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • (a ^ (n + 1 - k) * adIter a k b)) n]
    rw [Finset.sum_range_succ
      (fun k ↦ ((-1 : ℤ) ^ (k + 1) * (n.choose k : ℤ)) • (a ^ (n - k) * adIter a (k + 1) b)) n]
    have hcombine :
        ∑ k ∈ Finset.range n,
            ((-1 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ)) •
              (a ^ (n + 1 - (k + 1)) * adIter a (k + 1) b) +
          ∑ k ∈ Finset.range n,
            ((-1 : ℤ) ^ (k + 1) * (n.choose k : ℤ)) • (a ^ (n - k) * adIter a (k + 1) b) =
        ∑ k ∈ Finset.range n,
            ((-1 : ℤ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ)) •
              (a ^ (n + 1 - (k + 1)) * adIter a (k + 1) b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, ← add_zsmul]
      congr 1
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [Finset.sum_range_succ
      (fun k ↦ ((-1 : ℤ) ^ k * ((n + 1).choose k : ℤ)) • (a ^ (n + 1 - k) * adIter a k b)) (n + 1),
      Finset.sum_range_succ'
      (fun k ↦ ((-1 : ℤ) ^ k * ((n + 1).choose k : ℤ)) • (a ^ (n + 1 - k) * adIter a k b)) n]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.sub_zero,
      Nat.cast_one, mul_one, one_zsmul]
    rw [← hcombine]
    abel

/-- Right-handed binomial expansion of `[a ^ n, b]`:
`[a ^ n, b] = ∑ k ∈ Icc 1 n, C(n, k) • (ad_a^k(b) * a ^ (n - k))`. -/
theorem comm_pow_left_eq_sum_adIter_right (a b : A) (n : ℕ) :
    comm (a ^ n) b =
      ∑ k ∈ Finset.Icc 1 n, n.choose k • (adIter a k b * a ^ (n - k)) := by
  have hmul := pow_mul_eq_sum_adIter a b n
  rw [Finset.sum_range_succ'] at hmul
  simp only [Nat.choose_zero_right, adIter_zero, Nat.sub_zero, one_nsmul] at hmul
  have hcomm :
      comm (a ^ n) b =
        ∑ k ∈ Finset.range n, n.choose (k + 1) • (adIter a (k + 1) b * a ^ (n - (k + 1))) := by
    rw [comm_def, hmul, add_sub_cancel_right]
  rw [hcomm]
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    dsimp only at h
    omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by
      dsimp only; omega⟩
  · intro k _
    rfl

/-- Left-handed binomial expansion of `[a ^ n, b]`:
`[a ^ n, b] = ∑ k ∈ Icc 1 n, ((-1) ^ (k - 1) * C(n, k)) • (a ^ (n - k) * ad_a^k(b))`. -/
theorem comm_pow_left_eq_sum_adIter_left (a b : A) (n : ℕ) :
    comm (a ^ n) b =
      ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℤ) ^ (k - 1) * (n.choose k : ℤ)) • (a ^ (n - k) * adIter a k b) := by
  have hmul := mul_pow_eq_sum_adIter a b n
  rw [Finset.sum_range_succ'] at hmul
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_zsmul, Nat.sub_zero,
    adIter_zero] at hmul
  have hcomm :
      comm (a ^ n) b =
        -∑ k ∈ Finset.range n,
          ((-1 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ)) •
            (a ^ (n - (k + 1)) * adIter a (k + 1) b) := by
    rw [comm_def, hmul]
    abel
  rw [hcomm, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    dsimp only at h
    omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by
      dsimp only; omega⟩
  · intro k _
    rw [← neg_zsmul]
    congr 1
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Left-handed binomial expansion of `[a ^ n, b]` indexed by the power `l ∈ range n` of `a`:
`[a ^ n, b] = ∑ l ∈ range n, ((-1) ^ (n - l - 1) * C(n, l)) • (a ^ l * ad_a^(n - l)(b))`. -/
theorem comm_pow_left_eq_sum_range_left (a b : A) (n : ℕ) :
    comm (a ^ n) b =
      ∑ l ∈ Finset.range n,
        ((-1 : ℤ) ^ (n - l - 1) * (n.choose l : ℤ)) • (a ^ l * adIter a (n - l) b) := by
  rw [comm_pow_left_eq_sum_adIter_left]
  refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at h
    omega
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_range] at hl
    exact ⟨n - l, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
      dsimp only; omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hsub : n - (n - k) = k := Nat.sub_sub_self hk.2
    rw [hsub, Nat.choose_symm hk.2]

/-- The literal double-sum right-hand side stated in Lemma 2.3 (eq. `\eqref{eq: comu}`) of
Marquette–Zhang–Zhang (arXiv:2302.11945v2). -/
def lemma23PaperRHS (a b : A) (n : ℕ) : A :=
  ∑ l ∈ Finset.range n,
    ∑ j ∈ Finset.range (n - l + 1),
      ((-1 : ℤ) ^ j * (n.choose j : ℤ) * (j.choose l : ℤ)) • (a ^ l * adIter a (n - j) b)

/-- Unfolding lemma for `lemma23PaperRHS`. -/
theorem lemma23PaperRHS_def (a b : A) (n : ℕ) :
    lemma23PaperRHS a b n =
      ∑ l ∈ Finset.range n,
        ∑ j ∈ Finset.range (n - l + 1),
          ((-1 : ℤ) ^ j * (n.choose j : ℤ) * (j.choose l : ℤ)) • (a ^ l * adIter a (n - j) b) := by
  rfl

/-- Concrete `2 × 2` integer matrix counterexample showing that the literal double-sum expression
`lemma23PaperRHS A B n` from arXiv:2302.11945v2 disagrees with `comm (A ^ n) B` at `n = 1` and
`n = 2`. -/
theorem erratum_lemma23_counterexample :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      comm (A ^ 1) B ≠ lemma23PaperRHS A B 1 ∧ comm (A ^ 2) B ≠ lemma23PaperRHS A B 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_, ?_⟩
  · intro h
    have h00 := congr_fun (congr_fun h 1) 0
    simp only [lemma23PaperRHS_def, comm_def, pow_one, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, adIter_succ, adIter_zero, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right,
      Nat.choose_self, pow_zero, Nat.cast_one, mul_one, one_zsmul, neg_zsmul, one_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, A, B] at h00
    norm_num at h00
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [lemma23PaperRHS_def, comm_def, pow_two, pow_one, pow_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, adIter_succ, adIter_zero, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, A, B] at h00
    norm_num at h00

end BinomialExpansion

/-! ### Eigenspace preservation under commuting operators (Section 2) -/

section Eigenspace

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- If `X` commutes with `H`, then `X` preserves every eigenspace `Module.End.eigenspace H E`. -/
theorem apply_mem_eigenspace_of_commute {H X : Module.End R V} {E : R} {v : V}
    (hHX : Commute H X) (hv : v ∈ Module.End.eigenspace H E) :
    X v ∈ Module.End.eigenspace H E := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hcomp : H (X v) = X (H v) := congr_fun (congr_arg DFunLike.coe hHX.eq) v
  rw [hcomp, hv, map_smul]

/-- If `X` commutes with `H`, then `X ^ n` preserves `Module.End.eigenspace H E`. -/
theorem pow_apply_mem_eigenspace_of_commute {H X : Module.End R V} {E : R} {v : V}
    (hHX : Commute H X) (hv : v ∈ Module.End.eigenspace H E) (n : ℕ) :
    (X ^ n) v ∈ Module.End.eigenspace H E :=
  apply_mem_eigenspace_of_commute (hHX.pow_right n) hv

/-- Multi-operator eigenspace preservation (`\eqref{eq:a1}`): for any finite list of operators
`(X_j, n_j)` each commuting with `H`, the product `(∏_j X_j^{n_j}) v` remains in
`Module.End.eigenspace H E` whenever `v` does. -/
theorem list_prod_pow_mem_eigenspace_of_commute {H : Module.End R V} {E : R} {v : V}
    (ops : List (Module.End R V × ℕ)) (hcomm : ∀ p ∈ ops, Commute H p.1)
    (hv : v ∈ Module.End.eigenspace H E) :
    (ops.map fun p ↦ p.1 ^ p.2).prod v ∈ Module.End.eigenspace H E := by
  induction ops with
  | nil => simpa using hv
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    refine apply_mem_eigenspace_of_commute ((hcomm p (by simp)).pow_right p.2) ?_
    exact ih (fun q hq ↦ hcomm q (by simp [hq]))

/-- If both `X₂` and `F` commute with `H`, then both `(X₂ ^ n * F ^ m) v` and
`(F ^ m * X₂ ^ n) v` remain in `Module.End.eigenspace H E` whenever `v` does. -/
theorem monomial_mem_eigenspace_of_commute {H X₂ F : Module.End R V} {E : R} {v : V}
    (hHX₂ : Commute H X₂) (hHF : Commute H F)
    (hv : v ∈ Module.End.eigenspace H E) (n m : ℕ) :
    (X₂ ^ n * F ^ m) v ∈ Module.End.eigenspace H E ∧
      (F ^ m * X₂ ^ n) v ∈ Module.End.eigenspace H E := by
  constructor
  · exact apply_mem_eigenspace_of_commute ((hHX₂.pow_right n).mul_right (hHF.pow_right m)) hv
  · exact apply_mem_eigenspace_of_commute ((hHF.pow_right m).mul_right (hHX₂.pow_right n)) hv

/-- Every monomial subspace spanned by `{(X₂ ^ n * F ^ m) v | n, m : ℕ}` (and the cyclic
subspace spanned by `{(F ^ j) v | j : ℕ}`) lies inside `Module.End.eigenspace H E` when `X₂` and
`F` commute with `H`. -/
theorem span_monomials_le_eigenspace {H X₂ F : Module.End R V} {E : R} {v : V}
    (hHX₂ : Commute H X₂) (hHF : Commute H F)
    (hv : v ∈ Module.End.eigenspace H E) :
    Submodule.span R {w | ∃ n m : ℕ, w = (X₂ ^ n * F ^ m) v} ≤ Module.End.eigenspace H E ∧
      Submodule.span R {w | ∃ j : ℕ, w = (F ^ j) v} ≤ Module.End.eigenspace H E := by
  refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
  · rintro w ⟨n, m, rfl⟩
    exact (monomial_mem_eigenspace_of_commute hHX₂ hHF hv n m).1
  · rintro w ⟨j, rfl⟩
    exact pow_apply_mem_eigenspace_of_commute hHF hv j

end Eigenspace

/-! ### Polynomial derivation calculus for commutators -/

section PolynomialDerivation

variable {R : Type*} [CommRing R]

/-- The `R`-linear derivation `q ↦ q' * p` on `Polynomial R` associated with a polynomial `p`. -/
noncomputable def polyDerive (p : Polynomial R) : Polynomial R →ₗ[R] Polynomial R :=
  LinearMap.mulRight R p ∘ₗ Polynomial.derivative

/-- Evaluation formula for `polyDerive`. -/
@[simp]
theorem polyDerive_apply (p q : Polynomial R) :
    polyDerive p q = Polynomial.derivative q * p := by rfl

variable {A : Type*} [Ring A] [Algebra R A]

/-- If `[f, x] = p(x)`, then `[f, x ^ n] = n • (x ^ (n - 1) * p(x))`. -/
theorem comm_pow_eq_derivative_aeval {f x : A} {p : Polynomial R}
    (h : comm f x = Polynomial.aeval x p) (n : ℕ) :
    comm f (x ^ n) = (n : R) • (x ^ (n - 1) * Polynomial.aeval x p) := by
  rw [comm_pow_right_eq_sum_telescoping, h]
  have hcomm : Commute x (Polynomial.aeval x p) := by
    have hX : Polynomial.aeval x (Polynomial.X : Polynomial R) = x := Polynomial.aeval_X x
    conv_lhs => rw [← hX]
    exact (Commute.all (Polynomial.X : Polynomial R) p).map (Polynomial.aeval x)
  have hterm : ∀ j ∈ Finset.range n,
      x ^ j * Polynomial.aeval x p * x ^ (n - 1 - j) =
        x ^ (n - 1) * Polynomial.aeval x p := by
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    rw [mul_assoc, ← (hcomm.pow_left (n - 1 - j)).eq, ← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul R]

/-- If `[f, x] = p(x)`, then `[f, q(x)] = (q' * p)(x)` for every polynomial `q`. -/
theorem comm_aeval_eq_polyDerive {f x : A} {p : Polynomial R}
    (h : comm f x = Polynomial.aeval x p) (q : Polynomial R) :
    comm f (Polynomial.aeval x q) = Polynomial.aeval x (polyDerive p q) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, comm_add_right, ih₁, ih₂, map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, comm_smul_right,
      comm_pow_eq_derivative_aeval h n, polyDerive_apply, Polynomial.derivative_monomial,
      map_mul, Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, smul_smul]

/-- Iterating `adIter f` on `q(x)` corresponds to iterating `polyDerive p` on `q`. -/
theorem adIter_aeval_eq_iterate_polyDerive {f x : A} {p : Polynomial R}
    (h : comm f x = Polynomial.aeval x p) (q : Polynomial R) (k : ℕ) :
    adIter f k (Polynomial.aeval x q) = Polynomial.aeval x ((polyDerive p)^[k] q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [adIter_succ, ih, comm_aeval_eq_polyDerive h, Function.iterate_succ_apply']

/-- Iterating `adIter f` on `x` corresponds to iterating `polyDerive p` on `Polynomial.X`. -/
theorem adIter_eq_iterate_polyDerive {f x : A} {p : Polynomial R}
    (h : comm f x = Polynomial.aeval x p) (k : ℕ) :
    adIter f k x = Polynomial.aeval x ((polyDerive p)^[k] Polynomial.X) := by
  simpa only [Polynomial.aeval_X] using adIter_aeval_eq_iterate_polyDerive h Polynomial.X k

end PolynomialDerivation

/-! ### Module action on an eigenvector -/

section EigenvectorAction

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- If `X Ψ = s • Ψ`, then `(q(X)) Ψ = q(s) • Ψ` for every polynomial `q : Polynomial R`. -/
theorem aeval_apply_of_eigenvector {X : Module.End R V} {Ψ : V} {s : R}
    (hX : X Ψ = s • Ψ) (q : Polynomial R) :
    (Polynomial.aeval X q) Ψ = (Polynomial.eval s q) • Ψ := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, ih₁, ih₂, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def,
      LinearMap.smul_apply]
    have hpow : ∀ k : ℕ, (X ^ k) Ψ = (s ^ k) • Ψ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hX, smul_smul, ← pow_succ]
    rw [hpow n, smul_smul]

/-- Action of `X` on `(F ^ m) Ψ` when `X Ψ = s • Ψ` and `[F, X] = p(X)`. -/
theorem apply_pow_of_comm_aeval {F X : Module.End R V} {Ψ : V} {s : R} {p : Polynomial R}
    (hX : X Ψ = s • Ψ) (hcomm : comm F X = Polynomial.aeval X p) (m : ℕ) :
    X ((F ^ m) Ψ) =
      s • ((F ^ m) Ψ) -
        ∑ l ∈ Finset.range m,
          (((-1 : ℤ) ^ (m - l - 1) * (m.choose l : ℤ)) : R) •
            (Polynomial.eval s ((polyDerive p)^[m - l] Polynomial.X) • (F ^ l) Ψ) := by
  have hmul : X * F ^ m = F ^ m * X - comm (F ^ m) X := mul_eq_sub_comm (F ^ m) X
  have hstep : X ((F ^ m) Ψ) = (F ^ m) (X Ψ) - (comm (F ^ m) X) Ψ := by
    have h1 := congr_fun (congr_arg DFunLike.coe hmul) Ψ
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply] using h1
  rw [hstep, hX, map_smul, comm_pow_left_eq_sum_range_left, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, adIter_eq_iterate_polyDerive hcomm,
    aeval_apply_of_eigenvector hX, map_smul, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

end EigenvectorAction

end Papers.arxiv_2302_11945
