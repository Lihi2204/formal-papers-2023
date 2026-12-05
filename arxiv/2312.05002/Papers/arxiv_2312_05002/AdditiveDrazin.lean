module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rounak Biswas, Falguni Roy, "Additive and
   multiplicative properties of Drazin inverse under new weakly commutativity condition",
   arXiv:2312.05002, https://arxiv.org/abs/2312.05002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05002.OperatorSplitting
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Additive Properties of the Drazin Inverse under Weak Commutativity

This module formalizes the additive theorems and counterexamples of Section 2 of Biswas and Roy
(2023) for bounded linear operators on a normed space over a normed field (specialized in the
paper to complex Banach spaces).

## Main declarations

* Sharpness counterexamples (`example25A`, `example25B`, `example28A`, `example28B` on
  $M_2(\mathbb{C})$ and `example25OpA`, `example25OpB`, `example28OpA`, `example28OpB` on
  `EuclideanSpace ℂ (Fin 2)`).
* Drazin-plus-nilpotent formula (`isDrazinInvertible_add_of_isNilpotent`,
  `isUnit_one_add_drazinInverse_mul`, `drazinInverse_add_of_isNilpotent`,
  `drazinInverse_add_of_pow_eq_zero`, and `drazinAddNil_printedBound_counterexample`).
* Four-way Drazin invertibility equivalence for sums (`isDrazinInvertible_add_tfae`).
* Additive representations (`isDrazinInvertible_add_of_isDrazinInvertible_core`,
  `drazinInverse_add_of_isDrazinInvertible_core`,
  `drazinInverse_add_of_isDrazinInvertible_core_sum`,
  `drazinAddCore_printedExponent_counterexample`,
  `drazinInverse_add_of_isDrazinInvertible_bicore`,
  `drazinInverse_add_of_isDrazinInvertible_leftCore`,
  `drazinInverse_add_of_isDrazinInvertible_rightCore`).
* Generalized additive results (`isDrazinInvertible_add_of_isNilpotent_of_coreCommSq`,
  `isDrazinInvertible_add_of_mul_core_eq_zero`).

## Source correspondence

* `FIL-template.tex` (Section 2):
  - Remark 2.4 & Example 2.5: `example25A`, `example25B`, `example25_properties`,
    `example25OpA`, `example25OpB`, `example25Op_properties`.
  - Remark 2.7 & Example 2.8: `example28A`, `example28B`, `example28_properties`,
    `example28OpA`, `example28OpB`, `example28Op_properties`.
  - Theorem 2.10: `isDrazinInvertible_add_tfae`.
  - Theorem 2.11: `isDrazinInvertible_add_of_isNilpotent`,
    `isUnit_one_add_drazinInverse_mul`, `drazinInverse_add_of_isNilpotent`,
    `drazinInverse_add_of_pow_eq_zero`, `drazinAddNil_printedBound_counterexample`.
  - Theorem 2.12: `isDrazinInvertible_add_of_isDrazinInvertible_core`,
    `drazinInverse_add_of_isDrazinInvertible_core`,
    `drazinInverse_add_of_isDrazinInvertible_core_sum`,
    `drazinAddCore_printedExponent_counterexample`.
  - Corollary 2.13(i)–(iii): `drazinInverse_add_of_isDrazinInvertible_bicore`,
    `drazinInverse_add_of_isDrazinInvertible_leftCore`,
    `drazinInverse_add_of_isDrazinInvertible_rightCore`.
  - Theorem 2.14: `isDrazinInvertible_add_of_isNilpotent_of_coreCommSq` (strictly generalized
    without the redundant `A^\pi (AB - CA) = 0` and `A^\pi (BA - AC) = 0` hypotheses).
  - Theorem 2.15: `isDrazinInvertible_add_of_mul_core_eq_zero`.

## Formalization Notes

* Theorem 2.11: the printed sum bound $i(A) - 1$ in
  $\left(\sum_{n=0}^{i(A)-1} (A^D)^{2n}(-AB)^n\right) A^D$ is false when $i(A) < \mathrm{nil}(B)$,
  including for singular $A$ with $i(A) = 1$; see `drazinAddNil_printedBound_counterexample` and
  `drazinInverse_add_of_pow_eq_zero` for the sharp bound $B^k = 0$.
* Theorem 2.12: the printed exponent $(-AB)^{n-1}$ in the second formula is a typo for $(-AB)^n$
  (matching Corollary 2.13(i)–(ii)); see `drazinAddCore_printedExponent_counterexample` and
  `drazinInverse_add_of_isDrazinInvertible_core_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2312_05002

/-! ### 1. Sharpness Counterexamples in Section 2 -/

section Section2Examples

/-- Matrix $A = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix} \in M_2(\mathbb{C})$. -/
def example25A : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 0], ![1, 0]]

/-- Matrix $B = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix} \in M_2(\mathbb{C})$. -/
def example25B : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Definitional unfolding of `example25A`. -/
theorem example25A_def : example25A = Matrix.of ![![0, 0], ![1, 0]] := rfl

/-- Definitional unfolding of `example25B`. -/
theorem example25B_def : example25B = Matrix.of ![![0, 1], ![0, 0]] := rfl

private lemma example25A_sq : example25A ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example25A, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma example25B_sq : example25B ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example25B, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma example25_sum_sq : (example25A + example25B) ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example25A, example25B, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- `example25A` and `example25B` are nilpotent with $A^2 B = B A^2$ and $A B^2 = B^2 A$, yet
$A + B$ is not nilpotent. -/
theorem example25_properties :
    IsNilpotent example25A ∧ IsNilpotent example25B ∧
      example25A ^ 2 * example25B = example25B * example25A ^ 2 ∧
      example25A * example25B ^ 2 = example25B ^ 2 * example25A ∧
      ¬ IsNilpotent (example25A + example25B) := by
  refine ⟨⟨2, example25A_sq⟩, ⟨2, example25B_sq⟩, by simp [example25A_sq],
    by simp [example25B_sq], ?_⟩
  rintro ⟨k, hk⟩
  have hpow : (example25A + example25B) ^ (2 * k) = 1 := by
    rw [pow_mul, example25_sum_sq, one_pow]
  have h0 : (example25A + example25B) ^ (2 * k) = 0 := by
    rw [mul_comm, pow_mul, hk, zero_pow (by decide)]
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hpow.symm.trans h0)
  simp at h10

/-- Bounded operator on `EuclideanSpace ℂ (Fin 2)` corresponding to `example25A`. -/
noncomputable def example25OpA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example25A

/-- Bounded operator on `EuclideanSpace ℂ (Fin 2)` corresponding to `example25B`. -/
noncomputable def example25OpB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example25B

/-- Definitional unfolding of `example25OpA`. -/
theorem example25OpA_def :
    example25OpA = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example25A := rfl

/-- Definitional unfolding of `example25OpB`. -/
theorem example25OpB_def :
    example25OpB = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example25B := rfl

/-- Bounded-operator form in $\mathcal{B}(\mathbb{C}^2)$ of nilpotent operators satisfying
$A^2 B = B A^2$ and $A B^2 = B^2 A$ whose sum is not nilpotent. -/
theorem example25Op_properties :
    IsNilpotent example25OpA ∧ IsNilpotent example25OpB ∧
      example25OpA ^ 2 * example25OpB = example25OpB * example25OpA ^ 2 ∧
      example25OpA * example25OpB ^ 2 = example25OpB ^ 2 * example25OpA ∧
      ¬ IsNilpotent (example25OpA + example25OpB) := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  rcases example25_properties with ⟨hA, hB, h1, h2, hnot⟩
  refine ⟨hA.map e, hB.map e, ?_, ?_, fun hnil ↦ hnot ?_⟩
  · simpa [example25OpA, example25OpB, ← map_pow, ← map_mul] using congrArg e h1
  · simpa [example25OpA, example25OpB, ← map_pow, ← map_mul] using congrArg e h2
  · rw [example25OpA, example25OpB, ← map_add e] at hnil
    simpa using hnil.map e.symm

/-- Matrix $A = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix} \in M_2(\mathbb{C})$. -/
abbrev example28A : Matrix (Fin 2) (Fin 2) ℂ := example17A

/-- Matrix $B = \begin{bmatrix} 0 & -1 \\ 0 & 0 \end{bmatrix} \in M_2(\mathbb{C})$. -/
abbrev example28B : Matrix (Fin 2) (Fin 2) ℂ := example17B

/-- `example28A` is invertible, `example28B` is nilpotent, $A^2 B = B A^2$, they are not
$B$-weakly commutative, and $A + B$ is not invertible. -/
theorem example28_properties :
    IsUnit example28A ∧ IsNilpotent example28B ∧
      ¬ IsRightWeaklyCommutative example28A example28B ∧
      example28A ^ 2 * example28B = example28B * example28A ^ 2 ∧
      ¬ IsUnit (example28A + example28B) := by
  have hA_sq : example28A * example28A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example17A_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_sq : example28B ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example17B_def, sq, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨⟨example28A, example28A, hA_sq, hA_sq⟩, rfl⟩, ⟨2, hB_sq⟩,
    not_isRightWeaklyCommutative_example17, example17_sq_mul_eq_and_ne.1, ?_⟩
  rintro ⟨u, hu⟩
  let v : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(0 : ℂ)], ![1]]
  have hcol : (example28A + example28B) * v = 0 := by
    change (example17A + example17B) * v = 0
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [v, example17A_def, example17B_def, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ M 1 0)
    (congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * M) hcol)
  rw [← Matrix.mul_assoc, ← hu, u.inv_mul, Matrix.one_mul, Matrix.mul_zero] at h10
  simp [v] at h10

/-- Bounded operator on `EuclideanSpace ℂ (Fin 2)` corresponding to `example28A`. -/
noncomputable abbrev example28OpA :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := example17OpA

/-- Bounded operator on `EuclideanSpace ℂ (Fin 2)` corresponding to `example28B`. -/
noncomputable abbrev example28OpB :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := example17OpB

/-- Bounded-operator form in $\mathcal{B}(\mathbb{C}^2)$ of an invertible operator and a
nilpotent operator with $A^2 B = B A^2$ that fail $B$-weak commutativity and have singular sum. -/
theorem example28Op_properties :
    IsUnit example28OpA ∧ IsNilpotent example28OpB ∧
      ¬ IsRightWeaklyCommutative example28OpA example28OpB ∧
      example28OpA ^ 2 * example28OpB = example28OpB * example28OpA ^ 2 ∧
      ¬ IsUnit (example28OpA + example28OpB) := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  rcases example28_properties with ⟨hA, hB, _, _, hnotU⟩
  refine ⟨hA.map e, hB.map e, not_isRightWeaklyCommutative_example17Op,
    example17Op_sq_mul_eq_and_ne.1, fun hU ↦ hnotU ?_⟩
  change IsUnit (example17OpA + example17OpB) at hU
  rw [example17OpA_def, example17OpB_def, ← map_add e] at hU
  simpa using hU.map e.symm

end Section2Examples

/-! ### 2. Shared Nilpotent-Unit and Operator-Splitting Proof Helpers -/

section PrivateHelpers

private lemma sq_mul_drazinInverse_mul_one_add {R : Type*} [Ring R] {a b : R} :
    a ^ 2 * drazinInverse a * (1 + drazinInverse a * b) = a * drazinInverse a * (a + b) := by
  have h1 : a ^ 2 * drazinInverse a = a * drazinInverse a * a := calc
    a ^ 2 * drazinInverse a = a * (a * drazinInverse a) := by rw [sq, mul_assoc]
    _ = a * (drazinInverse a * a) := by rw [(commute_drazinInverse a).eq]
    _ = a * drazinInverse a * a := (mul_assoc _ _ _).symm
  have h2 : a ^ 2 * drazinInverse a * (drazinInverse a * b) = a * drazinInverse a * b := by
    calc a ^ 2 * drazinInverse a * (drazinInverse a * b)
        = (a * (a * drazinInverse a)) * (drazinInverse a * b) := by rw [sq, mul_assoc a a]
      _ = (a * (drazinInverse a * a)) * (drazinInverse a * b) := by
          rw [(commute_drazinInverse a).eq]
      _ = a * ((drazinInverse a * a * drazinInverse a) * b) := by simp only [mul_assoc]
      _ = a * drazinInverse a * b := by rw [drazinInverse_mul_self, ← mul_assoc]
  rw [mul_add, mul_one, h2, h1, mul_add]

private lemma pow_mul_eq_zero_of_isRightWeaklyCommutative {R : Type*} [MonoidWithZero R]
    {a b : R} (h : IsRightWeaklyCommutative a b) {k : ℕ} (hk : b ^ k = 0) :
    (a * b) ^ k = 0 := by
  rcases h with ⟨c, h1, h2⟩
  let S : Submonoid R := Submonoid.closure {a, c}
  have haS : a ∈ S := Submonoid.subset_closure (by simp)
  have hS_comm : ∀ u ∈ S, ∃ u' ∈ S, u * b = b * u' := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨c, Submonoid.subset_closure (by simp), h1⟩
      · exact ⟨a, Submonoid.subset_closure (by simp), h2.symm⟩
    | one => exact ⟨1, S.one_mem, by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨x', hx', hxb⟩
      rcases ihy with ⟨y', hy', hyb⟩
      exact ⟨x' * y', S.mul_mem hx' hy', by rw [mul_assoc, hyb, ← mul_assoc, hxb, mul_assoc]⟩
  have hpow : ∀ m : ℕ, ∃ u ∈ S, (a * b) ^ m = b ^ m * u := by
    intro m
    induction m with
    | zero => exact ⟨1, S.one_mem, by simp⟩
    | succ m ih =>
      rcases ih with ⟨u, hu, hm⟩
      obtain ⟨u', hu', hu'b⟩ := hS_comm (u * a) (S.mul_mem hu haS)
      refine ⟨u', hu', ?_⟩
      calc (a * b) ^ (m + 1) = (a * b) ^ m * (a * b) := pow_succ _ _
        _ = (b ^ m * u) * (a * b) := by rw [hm]
        _ = b ^ m * ((u * a) * b) := by simp only [mul_assoc]
        _ = b ^ m * (b * u') := by rw [hu'b]
        _ = b ^ (m + 1) * u' := by rw [pow_succ, mul_assoc]
  rcases hpow k with ⟨u, _, hu⟩
  rw [hu, hk, zero_mul]

private lemma pow_mul_left_eq_zero_of_isRightWeaklyCommutative {R : Type*} [MonoidWithZero R]
    {a b : R} (h : IsRightWeaklyCommutative a b) {k : ℕ} (hk : b ^ k = 0) :
    (b * a) ^ k = 0 := by
  rcases h with ⟨c, h1, h2⟩
  let S : Submonoid R := Submonoid.closure {a, c}
  have haS : a ∈ S := Submonoid.subset_closure (by simp)
  have hS_comm : ∀ u ∈ S, ∃ u' ∈ S, b * u = u' * b := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨c, Submonoid.subset_closure (by simp), h2⟩
      · exact ⟨a, Submonoid.subset_closure (by simp), h1.symm⟩
    | one => exact ⟨1, S.one_mem, by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨x', hx', hxb⟩
      rcases ihy with ⟨y', hy', hyb⟩
      exact ⟨x' * y', S.mul_mem hx' hy', by rw [← mul_assoc, hxb, mul_assoc, hyb, ← mul_assoc]⟩
  have hpow : ∀ m : ℕ, ∃ u ∈ S, (b * a) ^ m = u * b ^ m := by
    intro m
    induction m with
    | zero => exact ⟨1, S.one_mem, by simp⟩
    | succ m ih =>
      rcases ih with ⟨u, hu, hm⟩
      obtain ⟨u', hu', hbu'⟩ := hS_comm (a * u) (S.mul_mem haS hu)
      refine ⟨u', hu', ?_⟩
      calc (b * a) ^ (m + 1) = (b * a) * (b * a) ^ m := pow_succ' _ _
        _ = (b * a) * (u * b ^ m) := by rw [hm]
        _ = (b * (a * u)) * b ^ m := by simp only [mul_assoc]
        _ = (u' * b) * b ^ m := by rw [hbu']
        _ = u' * b ^ (m + 1) := by rw [pow_succ', mul_assoc]
  rcases hpow k with ⟨u, _, hu⟩
  rw [hu, hk, mul_zero]

private lemma ring_inverse_one_add_mul_of_pow_eq_zero {R : Type*} [Ring R] {x : R} {k : ℕ}
    (hx : x ^ k = 0) :
    IsUnit (1 + x) ∧ Ring.inverse (1 + x) = ∑ n ∈ Finset.range k, (-x) ^ n := by
  let s : R := ∑ n ∈ Finset.range k, (-x) ^ n
  have hneg : (-x) ^ k = 0 := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left x).mul_pow, hx, mul_zero]
  have htele := Finset.sum_range_sub' (fun n : ℕ ↦ (-x) ^ n) k
  rw [Finset.sum_sub_distrib, pow_zero, hneg, sub_zero] at htele
  have hs_l : (1 + x) * s = 1 := by
    have hshift : (∑ n ∈ Finset.range k, (-x) ^ (n + 1)) = -(x * s) := by
      simp only [s, pow_succ', neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [add_mul, one_mul, ← sub_neg_eq_add, ← hshift]
    exact htele
  have hs_r : s * (1 + x) = 1 := by
    have hshift : (∑ n ∈ Finset.range k, (-x) ^ (n + 1)) = -(s * x) := by
      simp only [s, pow_succ, mul_neg, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [mul_add, mul_one, ← sub_neg_eq_add, ← hshift]
    exact htele
  exact ⟨⟨⟨1 + x, s, hs_l, hs_r⟩, rfl⟩, Ring.inverse_unit ⟨1 + x, s, hs_l, hs_r⟩⟩

private lemma ring_inverse_add_of_unit_of_pow_eq_zero {R : Type*} [Ring R] {a b : R}
    (ha : IsUnit a) {k : ℕ} (hb : b ^ k = 0) (hwc : IsWeaklyCommutativePair a b) :
    IsUnit (a + b) ∧
      IsUnit (1 + Ring.inverse a * b) ∧
      IsUnit (b * Ring.inverse a + 1) ∧
      Ring.inverse (a + b) = Ring.inverse (1 + Ring.inverse a * b) * Ring.inverse a ∧
      Ring.inverse (a + b) =
        (∑ n ∈ Finset.range k, Ring.inverse a ^ (2 * n) * (-(a * b)) ^ n) * Ring.inverse a ∧
      Ring.inverse (b + a) = Ring.inverse a * Ring.inverse (b * Ring.inverse a + 1) ∧
      Ring.inverse (b + a) =
        Ring.inverse a * (∑ n ∈ Finset.range k, (-(b * a)) ^ n * Ring.inverse a ^ (2 * n)) := by
  have ha_inv : Ring.inverse a = (↑ha.unit⁻¹ : R) := Ring.inverse_unit ha.unit
  have hab_pow : (a * b) ^ k = 0 := pow_mul_eq_zero_of_isRightWeaklyCommutative hwc.2 hb
  have hau_comm : Commute (Ring.inverse a ^ 2) (a * b) := by
    rw [ha_inv]
    have h1 : Commute (↑ha.unit⁻¹ : R) a := Commute.units_inv_left (Commute.refl a).symm
    have hsq : (↑(ha.unit ^ 2)⁻¹ : R) = (↑ha.unit⁻¹ : R) ^ 2 := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
    have h2 : Commute ((↑ha.unit⁻¹ : R) ^ 2) b := by
      rw [← hsq]
      refine Commute.units_inv_left ?_
      rw [Units.val_pow_eq_pow_val, ha.unit_spec]
      exact hwc.1.commute_sq_left
    exact (h1.pow_left 2).mul_right h2
  have hba_pow : (b * a) ^ k = 0 :=
    pow_mul_left_eq_zero_of_isRightWeaklyCommutative hwc.2 hb
  have hau_comm_ba : Commute (b * a) (Ring.inverse a ^ 2) := by
    rw [ha_inv]
    have h1 : Commute a (↑ha.unit⁻¹ : R) := (Commute.units_inv_left (Commute.refl a).symm).symm
    have hsq : (↑(ha.unit ^ 2)⁻¹ : R) = (↑ha.unit⁻¹ : R) ^ 2 := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
    have h2 : Commute b ((↑ha.unit⁻¹ : R) ^ 2) := by
      rw [← hsq]
      refine (Commute.units_inv_left ?_).symm
      rw [Units.val_pow_eq_pow_val, ha.unit_spec]
      exact hwc.1.commute_sq_left
    exact h2.mul_left (h1.pow_right 2)
  have hx_eq : Ring.inverse a ^ 2 * (a * b) = Ring.inverse a * b := by
    rw [ha_inv, sq, mul_assoc (↑ha.unit⁻¹ : R), ← mul_assoc (↑ha.unit⁻¹ : R) a b,
      ha.val_inv_mul, one_mul]
  have hy_eq : (b * a) * Ring.inverse a ^ 2 = b * Ring.inverse a := by
    rw [ha_inv, sq, ← mul_assoc, mul_assoc b a, ha.mul_val_inv, mul_one]
  have hx_pow : (Ring.inverse a * b) ^ k = 0 := by
    rw [← hx_eq, hau_comm.mul_pow, hab_pow, mul_zero]
  have hy_pow : (b * Ring.inverse a) ^ k = 0 := by
    rw [← hy_eq, hau_comm_ba.mul_pow, hba_pow, zero_mul]
  obtain ⟨h1x, hinv_1x⟩ := ring_inverse_one_add_mul_of_pow_eq_zero hx_pow
  obtain ⟨h1y, hinv_1y⟩ := ring_inverse_one_add_mul_of_pow_eq_zero hy_pow
  have h1y' : IsUnit (b * Ring.inverse a + 1) := by rwa [add_comm] at h1y
  have hfac_l : a * (1 + Ring.inverse a * b) = a + b := by
    rw [mul_add, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ ha, one_mul]
  have hfac_r : (b * Ring.inverse a + 1) * a = b + a := by
    rw [add_mul, one_mul, mul_assoc, Ring.inverse_mul_cancel _ ha, mul_one]
  have hab_unit : IsUnit (a + b) := hfac_l ▸ ha.mul h1x
  have hinv_l : Ring.inverse (a + b) = Ring.inverse (1 + Ring.inverse a * b) * Ring.inverse a := by
    refine Ring.inverse_unit ⟨a + b, Ring.inverse (1 + Ring.inverse a * b) * Ring.inverse a, ?_, ?_⟩
    · calc (a + b) * (Ring.inverse (1 + Ring.inverse a * b) * Ring.inverse a)
          = a * ((1 + Ring.inverse a * b) * Ring.inverse (1 + Ring.inverse a * b)) *
              Ring.inverse a := by rw [← hfac_l]; simp only [mul_assoc]
        _ = 1 := by rw [Ring.mul_inverse_cancel _ h1x, mul_one, Ring.mul_inverse_cancel _ ha]
    · calc (Ring.inverse (1 + Ring.inverse a * b) * Ring.inverse a) * (a + b)
          = Ring.inverse (1 + Ring.inverse a * b) * ((Ring.inverse a * a) *
              (1 + Ring.inverse a * b)) := by rw [← hfac_l]; simp only [mul_assoc]
        _ = 1 := by rw [Ring.inverse_mul_cancel _ ha, one_mul, Ring.inverse_mul_cancel _ h1x]
  have hinv_r : Ring.inverse (b + a) = Ring.inverse a * Ring.inverse (b * Ring.inverse a + 1) := by
    refine Ring.inverse_unit ⟨b + a, Ring.inverse a * Ring.inverse (b * Ring.inverse a + 1), ?_, ?_⟩
    · calc (b + a) * (Ring.inverse a * Ring.inverse (b * Ring.inverse a + 1))
          = (b * Ring.inverse a + 1) * (a * Ring.inverse a) *
              Ring.inverse (b * Ring.inverse a + 1) := by rw [← hfac_r]; simp only [mul_assoc]
        _ = 1 := by rw [Ring.mul_inverse_cancel _ ha, mul_one, Ring.mul_inverse_cancel _ h1y']
    · calc (Ring.inverse a * Ring.inverse (b * Ring.inverse a + 1)) * (b + a)
          = Ring.inverse a * ((Ring.inverse (b * Ring.inverse a + 1) *
              (b * Ring.inverse a + 1)) * a) := by rw [← hfac_r]; simp only [mul_assoc]
        _ = 1 := by rw [Ring.inverse_mul_cancel _ h1y', one_mul, Ring.inverse_mul_cancel _ ha]
  refine ⟨hab_unit, h1x, h1y', hinv_l, ?_, hinv_r, ?_⟩
  · rw [hinv_l, hinv_1x]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hx_eq, show -(Ring.inverse a ^ 2 * (a * b)) = Ring.inverse a ^ 2 * (-(a * b)) by
      rw [mul_neg], (hau_comm.neg_right).mul_pow, ← pow_mul]
  · rw [hinv_r, add_comm (b * Ring.inverse a) 1, hinv_1y]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hy_eq, show -((b * a) * Ring.inverse a ^ 2) = (-(b * a)) * Ring.inverse a ^ 2 by
      rw [neg_mul], (hau_comm_ba.neg_left).mul_pow, ← pow_mul]

section OperatorBlockHelpers

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isNilpotent_restrict_of_commute {A B : X →L[𝕜] X} (hB : IsNilpotent B)
    (hP : Commute (A * drazinInverse A) B) :
    IsNilpotent (B.restrict (invariant_drazinCore_of_commute hP)) ∧
      IsNilpotent (B.restrict (invariant_drazinNil_of_commute hP)) := by
  have h := (conjCLMRingEquiv_isNilpotent_iff (drazinCoreNilpotentEquiv A) B).mpr hB
  rwa [conj_drazinCoreNilpotent_of_commute hP, isNilpotent_prodMap_iff] at h

private lemma pow_restrict_core_eq_zero {A B : X →L[𝕜] X}
    (hP : Commute (A * drazinInverse A) B) {k : ℕ} (hk : B ^ k = 0) :
    (B.restrict (invariant_drazinCore_of_commute hP)) ^ k = 0 := by
  have hpow : conjCLMRingEquiv (drazinCoreNilpotentEquiv A) (B ^ k) = 0 := by
    rw [hk, map_zero]
  rw [map_pow, conj_drazinCoreNilpotent_of_commute hP, prodMap_pow] at hpow
  ext x
  simpa using congrArg (fun F : (_ × _) →L[𝕜] (_ × _) ↦ (F (x, 0)).1) hpow

private lemma isDrazinInvertible_add_of_prod_restrict {A B : X →L[𝕜] X}
    (hP : Commute (A * drazinInverse A) B)
    (h1 : IsDrazinInvertible (A.restrict (drazinCore_invariant A) +
      B.restrict (invariant_drazinCore_of_commute hP)))
    (h2 : IsDrazinInvertible (A.restrict (drazinNil_invariant A) +
      B.restrict (invariant_drazinNil_of_commute hP))) :
    IsDrazinInvertible (A + B) := by
  rw [← (conjCLMRingEquiv (drazinCoreNilpotentEquiv A)).isDrazinInvertible_iff, map_add,
    conj_drazinCoreNilpotent_self, conj_drazinCoreNilpotent_of_commute hP, prodMap_add,
    isDrazinInvertible_prodMap_iff]
  exact ⟨h1, h2⟩

private lemma isDrazinInvertible_add_iff_prod_restrict {A B : X →L[𝕜] X}
    (hP : Commute (A * drazinInverse A) B)
    (h2 : IsDrazinInvertible (A.restrict (drazinNil_invariant A) +
      B.restrict (invariant_drazinNil_of_commute hP))) :
    IsDrazinInvertible (A + B) ↔
      IsDrazinInvertible (A.restrict (drazinCore_invariant A) +
        B.restrict (invariant_drazinCore_of_commute hP)) := by
  rw [← (conjCLMRingEquiv (drazinCoreNilpotentEquiv A)).isDrazinInvertible_iff, map_add,
    conj_drazinCoreNilpotent_self, conj_drazinCoreNilpotent_of_commute hP, prodMap_add,
    isDrazinInvertible_prodMap_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h2⟩⟩

private lemma conj_drazinCoreNilpotent_add_drazinInverse {A B : X →L[𝕜] X}
    (hP : Commute (A * drazinInverse A) B)
    (h1 : IsDrazinInvertible (A.restrict (drazinCore_invariant A) +
      B.restrict (invariant_drazinCore_of_commute hP)))
    (h2 : IsDrazinInvertible (A.restrict (drazinNil_invariant A) +
      B.restrict (invariant_drazinNil_of_commute hP))) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A) (drazinInverse (A + B)) =
      (drazinInverse (A.restrict (drazinCore_invariant A) +
        B.restrict (invariant_drazinCore_of_commute hP))).prodMap
        (drazinInverse (A.restrict (drazinNil_invariant A) +
          B.restrict (invariant_drazinNil_of_commute hP))) := by
  rw [(conjCLMRingEquiv (drazinCoreNilpotentEquiv A)).map_drazinInverse, map_add,
    conj_drazinCoreNilpotent_self, conj_drazinCoreNilpotent_of_commute hP, prodMap_add,
    drazinInverse_prodMap h1 h2]

private lemma conj_drazinCoreNilpotent_drazinInverse_leftProj_add {A B : X →L[𝕜] X}
    (hP : Commute (A * drazinInverse A) B)
    (h1 : IsDrazinInvertible (A.restrict (drazinCore_invariant A) +
      B.restrict (invariant_drazinCore_of_commute hP))) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
        (drazinInverse (A * drazinInverse A * (A + B))) =
      (drazinInverse (A.restrict (drazinCore_invariant A) +
        B.restrict (invariant_drazinCore_of_commute hP))).prodMap 0 := by
  rw [(conjCLMRingEquiv (drazinCoreNilpotentEquiv A)).map_drazinInverse, map_mul, map_add,
    conj_projCore_projNil, conj_drazinCoreNilpotent_self, conj_drazinCoreNilpotent_of_commute hP,
    prodMap_add, prodMap_mul, one_mul, zero_mul,
    drazinInverse_prodMap h1 isDrazinInvertible_zero, drazinInverse_zero]

private lemma conj_drazinCoreNilpotent_sum_of_commute {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hP : Commute (B * drazinInverse B) A) (k : ℕ) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv B)
        (∑ n ∈ Finset.range k, drazinInverse A ^ (2 * n) * (-(A * B)) ^ n) =
      (∑ n ∈ Finset.range k,
          drazinInverse (A.restrict (invariant_drazinCore_of_commute hP)) ^ (2 * n) *
            (-(A.restrict (invariant_drazinCore_of_commute hP) *
              B.restrict (drazinCore_invariant B))) ^ n).prodMap
        (∑ n ∈ Finset.range k,
          drazinInverse (A.restrict (invariant_drazinNil_of_commute hP)) ^ (2 * n) *
            (-(A.restrict (invariant_drazinNil_of_commute hP) *
              B.restrict (drazinNil_invariant B))) ^ n) := by
  rw [map_sum, ← prodMap_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_pow, map_pow, map_neg, map_mul,
    conj_drazinCoreNilpotent_drazinInverse_of_commute hA hP,
    conj_drazinCoreNilpotent_of_commute hP, conj_drazinCoreNilpotent_self, prodMap_mul,
    prodMap_neg, prodMap_pow, prodMap_pow, prodMap_mul]

end OperatorBlockHelpers

end PrivateHelpers

/-! ### 3. Drazin-Plus-Nilpotent Additive Formula -/

section DrazinPlusNilpotent

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If $A$ is Drazin invertible, $B$ is nilpotent, and $A, B$ are $\{A, B\}$-weakly commutative,
then $A + B$ is Drazin invertible. -/
theorem isDrazinInvertible_add_of_isNilpotent {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsNilpotent B) (hwc : IsWeaklyCommutativePair A B) :
    IsDrazinInvertible (A + B) := by
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hwc.1
  have hB_nil := isNilpotent_restrict_of_commute hB hP
  have hwc_r := isWeaklyCommutativePair_restrict hA hP hwc
  exact isDrazinInvertible_add_of_prod_restrict hP
    (hwc_r.1.isUnit_add_of_isUnit_of_isNilpotent (isUnit_drazinCore_restrict A)
      hB_nil.1).isDrazinInvertible
    (hwc_r.2.isNilpotent_add (isNilpotent_drazinNil_restrict hA) hB_nil.2).isDrazinInvertible

/-- If $A$ is Drazin invertible, $B$ is nilpotent, and $A, B$ are $\{A, B\}$-weakly commutative,
then $I + A^D B$ is invertible in $\mathcal{B}(X)$. -/
theorem isUnit_one_add_drazinInverse_mul {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsNilpotent B) (hwc : IsWeaklyCommutativePair A B) :
    IsUnit (1 + drazinInverse A * B) := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hwc.1
  rcases (isNilpotent_restrict_of_commute hB hP).1 with ⟨k, hk⟩
  have hA1 := isUnit_drazinCore_restrict A
  have h1u : IsUnit (1 + drazinInverse (A.restrict (drazinCore_invariant A)) *
      B.restrict (invariant_drazinCore_of_commute hP)) := by
    rw [drazinInverse_of_isUnit hA1, ← Ring.inverse_unit hA1.unit]
    exact (ring_inverse_add_of_unit_of_pow_eq_zero hA1 hk
      (isWeaklyCommutativePair_restrict hA hP hwc).1).2.1
  rw [← conjCLMRingEquiv_isUnit_iff (drazinCoreNilpotentEquiv A), map_add, map_one, map_mul,
    conj_drazinCoreNilpotent_drazinInverse_self hA, conj_drazinCoreNilpotent_of_commute hP,
    prodMap_mul, zero_mul, ← prodMap_one, prodMap_add, add_zero, isUnit_prodMap_iff]
  exact ⟨h1u, isUnit_one⟩

/-- If $A$ is Drazin invertible, $B$ is nilpotent, and $A, B$ are $\{A, B\}$-weakly commutative,
then $(A + B)^D = (I + A^D B)^{-1} A^D$. -/
theorem drazinInverse_add_of_isNilpotent {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsNilpotent B) (hwc : IsWeaklyCommutativePair A B) :
    drazinInverse (A + B) = Ring.inverse (1 + drazinInverse A * B) * drazinInverse A := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hwc.1
  have hB_nil := isNilpotent_restrict_of_commute hB hP
  have hwc_r := isWeaklyCommutativePair_restrict hA hP hwc
  rcases hB_nil.1 with ⟨k, hk⟩
  have hA1 := isUnit_drazinCore_restrict A
  have hring := ring_inverse_add_of_unit_of_pow_eq_zero hA1 hk hwc_r.1
  have h2_nil : IsNilpotent (A.restrict (drazinNil_invariant A) +
      B.restrict (invariant_drazinNil_of_commute hP)) :=
    hwc_r.2.isNilpotent_add (isNilpotent_drazinNil_restrict hA) hB_nil.2
  have h1u : IsUnit (1 + drazinInverse (A.restrict (drazinCore_invariant A)) *
      B.restrict (invariant_drazinCore_of_commute hP)) := by
    rw [drazinInverse_of_isUnit hA1, ← Ring.inverse_unit hA1.unit]; exact hring.2.1
  apply ϕ.injective
  rw [conj_drazinCoreNilpotent_add_drazinInverse hP hring.1.isDrazinInvertible
      h2_nil.isDrazinInvertible,
    drazinInverse_of_isUnit hring.1, ← Ring.inverse_unit hring.1.unit,
    drazinInverse_of_isNilpotent h2_nil, map_mul, conjCLMRingEquiv_map_inverse, map_add, map_one,
    map_mul, conj_drazinCoreNilpotent_drazinInverse_self hA,
    conj_drazinCoreNilpotent_of_commute hP, prodMap_mul, zero_mul, ← prodMap_one, prodMap_add,
    add_zero, ring_inverse_prodMap h1u isUnit_one, Ring.inverse_one, prodMap_mul, mul_zero]
  congr 1
  rw [drazinInverse_of_isUnit hA1, ← Ring.inverse_unit hA1.unit]
  exact hring.2.2.2.1

/-- If $A$ is Drazin invertible, $B^k = 0$, and $A, B$ are $\{A, B\}$-weakly commutative, then
$(A + B)^D = \left(\sum_{n=0}^{k-1} (A^D)^{2n}(-AB)^n\right) A^D$. -/
theorem drazinInverse_add_of_pow_eq_zero {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) {k : ℕ} (hk : B ^ k = 0) (hwc : IsWeaklyCommutativePair A B) :
    drazinInverse (A + B) =
      (∑ n ∈ Finset.range k, drazinInverse A ^ (2 * n) * (-(A * B)) ^ n) * drazinInverse A := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hwc.1
  have hk_core := pow_restrict_core_eq_zero hP hk
  have hB_nil2 := (isNilpotent_restrict_of_commute ⟨k, hk⟩ hP).2
  have hwc_r := isWeaklyCommutativePair_restrict hA hP hwc
  have hA1 := isUnit_drazinCore_restrict A
  have hring := ring_inverse_add_of_unit_of_pow_eq_zero hA1 hk_core hwc_r.1
  have h2_nil : IsNilpotent (A.restrict (drazinNil_invariant A) +
      B.restrict (invariant_drazinNil_of_commute hP)) :=
    hwc_r.2.isNilpotent_add (isNilpotent_drazinNil_restrict hA) hB_nil2
  apply ϕ.injective
  rw [conj_drazinCoreNilpotent_add_drazinInverse hP hring.1.isDrazinInvertible
      h2_nil.isDrazinInvertible,
    drazinInverse_of_isUnit hring.1, ← Ring.inverse_unit hring.1.unit,
    drazinInverse_of_isNilpotent h2_nil, map_mul, conj_drazinCoreNilpotent_sum_left hA hP k,
    conj_drazinCoreNilpotent_drazinInverse_self hA, prodMap_mul, mul_zero]
  congr 1
  rw [drazinInverse_of_isUnit hA1, ← Ring.inverse_unit hA1.unit]
  exact hring.2.2.2.2.1

private lemma drazinInverse_add_of_pow_eq_zero_left {A B : X →L[𝕜] X}
    (hB : IsDrazinInvertible B) {k : ℕ} (hk : A ^ k = 0) (hwc : IsWeaklyCommutativePair A B) :
    IsUnit (A * drazinInverse B + 1) ∧
      drazinInverse (A + B) = drazinInverse B * Ring.inverse (A * drazinInverse B + 1) ∧
      drazinInverse (A + B) =
        drazinInverse B * (∑ n ∈ Finset.range k, (-(A * B)) ^ n * drazinInverse B ^ (2 * n)) := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv B)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hB hwc.symm.1
  have hk_core := pow_restrict_core_eq_zero hP hk
  have hA_nil2 := (isNilpotent_restrict_of_commute ⟨k, hk⟩ hP).2
  have hwc_r := isWeaklyCommutativePair_restrict hB hP hwc.symm
  have hB1 := isUnit_drazinCore_restrict B
  have hring := ring_inverse_add_of_unit_of_pow_eq_zero hB1 hk_core hwc_r.1
  have h2_nil : IsNilpotent (A.restrict (invariant_drazinNil_of_commute hP) +
      B.restrict (drazinNil_invariant B)) :=
    hwc_r.2.symm.isNilpotent_add hA_nil2 (isNilpotent_drazinNil_restrict hB)
  have h1u : IsUnit (A.restrict (invariant_drazinCore_of_commute hP) *
      drazinInverse (B.restrict (drazinCore_invariant B)) + 1) := by
    rw [drazinInverse_of_isUnit hB1, ← Ring.inverse_unit hB1.unit]; exact hring.2.2.1
  have hsum_u : IsUnit (A * drazinInverse B + 1) := by
    rw [← conjCLMRingEquiv_isUnit_iff (drazinCoreNilpotentEquiv B), map_add, map_one, map_mul,
      conj_drazinCoreNilpotent_of_commute hP, conj_drazinCoreNilpotent_drazinInverse_self hB,
      prodMap_mul, mul_zero, ← prodMap_one, prodMap_add, zero_add, isUnit_prodMap_iff]
    exact ⟨h1u, isUnit_one⟩
  have h1_unit : IsUnit (A.restrict (invariant_drazinCore_of_commute hP) +
      B.restrict (drazinCore_invariant B)) := by rw [add_comm]; exact hring.1
  refine ⟨hsum_u, ?_, ?_⟩
  · apply ϕ.injective
    rw [ϕ.map_drazinInverse, map_add, conj_drazinCoreNilpotent_of_commute hP,
      conj_drazinCoreNilpotent_self, prodMap_add,
      drazinInverse_prodMap h1_unit.isDrazinInvertible h2_nil.isDrazinInvertible,
      drazinInverse_of_isUnit h1_unit, ← Ring.inverse_unit h1_unit.unit,
      drazinInverse_of_isNilpotent h2_nil, map_mul, conj_drazinCoreNilpotent_drazinInverse_self hB,
      conjCLMRingEquiv_map_inverse, map_add, map_one, map_mul,
      conj_drazinCoreNilpotent_of_commute hP, conj_drazinCoreNilpotent_drazinInverse_self hB,
      prodMap_mul, mul_zero, ← prodMap_one, prodMap_add, zero_add,
      ring_inverse_prodMap h1u isUnit_one, Ring.inverse_one, prodMap_mul, zero_mul]
    congr 1
    rw [drazinInverse_of_isUnit hB1, ← Ring.inverse_unit hB1.unit]
    exact hring.2.2.2.2.2.1
  · apply ϕ.injective
    rw [ϕ.map_drazinInverse, map_add, conj_drazinCoreNilpotent_of_commute hP,
      conj_drazinCoreNilpotent_self, prodMap_add,
      drazinInverse_prodMap h1_unit.isDrazinInvertible h2_nil.isDrazinInvertible,
      drazinInverse_of_isUnit h1_unit, ← Ring.inverse_unit h1_unit.unit,
      drazinInverse_of_isNilpotent h2_nil, map_mul,
      conj_drazinCoreNilpotent_drazinInverse_self hB]
    have hsum : (∑ n ∈ Finset.range k, ϕ ((-(A * B)) ^ n * drazinInverse B ^ (2 * n))) =
        (∑ n ∈ Finset.range k,
          (-(A.restrict (invariant_drazinCore_of_commute hP) *
            B.restrict (drazinCore_invariant B))) ^ n *
            drazinInverse (B.restrict (drazinCore_invariant B)) ^ (2 * n)).prodMap
          (∑ n ∈ Finset.range k,
            (-(A.restrict (invariant_drazinNil_of_commute hP) *
              B.restrict (drazinNil_invariant B))) ^ n * 0 ^ (2 * n)) := by
      rw [← prodMap_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, map_pow, map_pow, map_neg, map_mul,
        conj_drazinCoreNilpotent_of_commute hP, conj_drazinCoreNilpotent_self,
        conj_drazinCoreNilpotent_drazinInverse_self hB, prodMap_mul, prodMap_neg, prodMap_pow,
        prodMap_pow, prodMap_mul]
    rw [map_sum, hsum, prodMap_mul, zero_mul]
    congr 1
    rw [drazinInverse_of_isUnit hB1, ← Ring.inverse_unit hB1.unit]
    exact hring.2.2.2.2.2.2

/-- Counterexample showing that truncating the sum at `drazinIndex A` ($i(A) - 1$) fails even for
singular $A$ with $i(A) = 1$: in $\mathcal{B}(\mathbb{C}^3)$, take $A = \mathrm{diag}(1, 1, 0)$
($i(A) = 1$) and $B = E_{0,1}$ ($B^2 = 0$). -/
theorem drazinAddNil_printedBound_counterexample :
    ∃ A B : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      IsDrazinInvertible A ∧ IsNilpotent B ∧ IsWeaklyCommutativePair A B ∧
      drazinIndex A = 1 ∧
      drazinInverse (A + B) ≠
        (∑ n ∈ Finset.range (drazinIndex A), drazinInverse A ^ (2 * n) * (-(A * B)) ^ n) *
          drazinInverse A := by
  let e := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
  let MA : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  let MB : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  let MDsum : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, -1, 0], ![0, 1, 0], ![0, 0, 0]]
  have hMA_idem : MA * MA = MA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MA, Matrix.mul_apply, Fin.sum_univ_three]
  have hMB_sq : MB ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MB, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hcomm : MA * MB = MB * MA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MA, MB, Matrix.mul_apply, Fin.sum_univ_three]
  have hMA_dr : IsDrazinInverseOf MA MA 1 :=
    ⟨Commute.refl MA, by rw [hMA_idem, hMA_idem], by rw [pow_one, hMA_idem, hMA_idem]⟩
  have hMA_notUnit : ¬ IsUnit MA := by
    rintro ⟨u, hu⟩
    let v : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![0], ![0], ![1]]
    have h0 : MA * v = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [v, MA, Matrix.mul_apply, Fin.sum_univ_three]
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 1) ℂ ↦ M 2 0)
      (congrArg (fun M : Matrix (Fin 3) (Fin 1) ℂ ↦ (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) * M) h0)
    rw [← Matrix.mul_assoc, ← hu, u.inv_mul, Matrix.one_mul, Matrix.mul_zero] at h1
    simp [v] at h1
  have hMDsum_dr : IsDrazinInverseOf (MA + MB) MDsum 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change (MA + MB) * MDsum = MDsum * (MA + MB)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [MA, MB, MDsum, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [MA, MB, MDsum, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [MA, MB, MDsum, Matrix.mul_apply, Fin.sum_univ_three]
  let A := e MA
  let B := e MB
  have hA : IsDrazinInvertible A := ⟨A, 1, hMA_dr.map e⟩
  have hB : IsNilpotent B := ⟨2, by simpa [B, ← map_pow] using congrArg e hMB_sq⟩
  have hwc : IsWeaklyCommutativePair A B :=
    Commute.isWeaklyCommutativePair
      (show Commute A B by rw [Commute, SemiconjBy, ← map_mul e, ← map_mul e, hcomm])
  have hidx : drazinIndex A = 1 := le_antisymm (hMA_dr.map e).drazinIndex_le
    (hA.one_le_drazinIndex_iff_not_isUnit.mpr (fun hu ↦ hMA_notUnit (by
      simpa [A] using hu.map e.symm)))
  have hDA : drazinInverse A = A := (hMA_dr.map e).eq_drazinInverse.symm
  have hDsum : drazinInverse (A + B) = e MDsum := by
    rw [← map_add e]; exact (hMDsum_dr.map e).eq_drazinInverse.symm
  refine ⟨A, B, hA, hB, hwc, hidx, fun h ↦ ?_⟩
  rw [hDsum, hidx, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, pow_zero,
    mul_one, one_mul, hDA] at h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) (e.injective h)
  simp [MDsum, MA] at h01

end DrazinPlusNilpotent

/-! ### 4. Four-Way Equivalence and Additive Representations -/

section AdditiveRepresentations

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma conj_bicore_mul {A B : X →L[𝕜] X} (hB : IsDrazinInvertible B)
    (hP : Commute (A * drazinInverse A) B) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
        (A * drazinInverse A * (A + B) * B * drazinInverse B) =
      ((A.restrict (drazinCore_invariant A) +
          B.restrict (invariant_drazinCore_of_commute hP)) *
        B.restrict (invariant_drazinCore_of_commute hP) *
        drazinInverse (B.restrict (invariant_drazinCore_of_commute hP))).prodMap 0 := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  change ϕ (A * drazinInverse A * (A + B) * B * drazinInverse B) = _
  rw [mul_assoc (A * drazinInverse A * (A + B)) B (drazinInverse B),
    map_mul ϕ (A * drazinInverse A * (A + B)) (B * drazinInverse B),
    map_mul ϕ (A * drazinInverse A) (A + B), map_mul ϕ B (drazinInverse B),
    conj_projCore_projNil, map_add, conj_drazinCoreNilpotent_self,
    conj_drazinCoreNilpotent_of_commute hP,
    conj_drazinCoreNilpotent_drazinInverse_of_commute hB hP, prodMap_add, prodMap_mul,
    one_mul, zero_mul, prodMap_mul, prodMap_mul, zero_mul, ← mul_assoc]

private lemma bicore_first_factor_split {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    {A₁ B₁ : X₁ →L[𝕜] X₁} (hA₁ : IsUnit A₁) (hB₁ : IsDrazinInvertible B₁)
    (hwc : IsWeaklyCommutativePair A₁ B₁) {k : ℕ}
    (hB₁_pow : B₁ ^ k * (1 - B₁ * drazinInverse B₁) = 0)
    (hsum : IsDrazinInvertible (A₁ + B₁)) :
    drazinInverse (A₁ + B₁) =
      drazinInverse ((A₁ + B₁) * B₁ * drazinInverse B₁) +
        (∑ n ∈ Finset.range k, drazinInverse A₁ ^ (2 * n) * (-(A₁ * B₁)) ^ n) *
          drazinInverse A₁ * (1 - B₁ * drazinInverse B₁) := by
  let ψ := conjCLMRingEquiv (drazinCoreNilpotentEquiv B₁)
  have hPB₁ := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hB₁ hwc.symm.1
  set A₁₁ := A₁.restrict (invariant_drazinCore_of_commute hPB₁)
  set A₁₂ := A₁.restrict (invariant_drazinNil_of_commute hPB₁)
  set B₁₁ := B₁.restrict (drazinCore_invariant B₁)
  set B₁₂ := B₁.restrict (drazinNil_invariant B₁)
  have hA₁_u : IsUnit A₁₁ ∧ IsUnit A₁₂ := by
    have h := hA₁
    rwa [← conjCLMRingEquiv_isUnit_iff (drazinCoreNilpotentEquiv B₁),
      conj_drazinCoreNilpotent_of_commute hPB₁, isUnit_prodMap_iff] at h
  have hwc_1 := isWeaklyCommutativePair_restrict hB₁ hPB₁ hwc.symm
  have hB₁₂_pow : B₁₂ ^ k = 0 := by
    have h2 := congrArg ψ hB₁_pow
    rw [map_zero, map_mul, map_pow, conj_drazinCoreNilpotent_self, conj_one_sub_proj,
      prodMap_pow, prodMap_mul, mul_zero, mul_one] at h2
    ext x
    simpa using congrArg (fun F : (_ × _) →L[𝕜] (_ × _) ↦ (F (0, x)).2) h2
  have h12_res := drazinInverse_add_of_pow_eq_zero hA₁_u.2.isDrazinInvertible hB₁₂_pow hwc_1.2.symm
  have h12_dr : IsDrazinInvertible (A₁₂ + B₁₂) :=
    (hwc_1.2.symm.isUnit_add_of_isUnit_of_isNilpotent hA₁_u.2 ⟨_, hB₁₂_pow⟩).isDrazinInvertible
  have h11_dr : IsDrazinInvertible (A₁₁ + B₁₁) := by
    have h := hsum
    rw [← ψ.isDrazinInvertible_iff, map_add, conj_drazinCoreNilpotent_of_commute hPB₁,
      conj_drazinCoreNilpotent_self, prodMap_add, isDrazinInvertible_prodMap_iff] at h
    exact h.1
  apply ψ.injective
  rw [ψ.map_drazinInverse, map_add, conj_drazinCoreNilpotent_of_commute hPB₁,
    conj_drazinCoreNilpotent_self, prodMap_add, drazinInverse_prodMap h11_dr h12_dr, map_add,
    ψ.map_drazinInverse, mul_assoc (A₁ + B₁) B₁, map_mul ψ (A₁ + B₁), map_add,
    conj_drazinCoreNilpotent_of_commute hPB₁, conj_drazinCoreNilpotent_self, conj_projCore_projNil,
    prodMap_add, prodMap_mul, mul_one, mul_zero,
    drazinInverse_prodMap h11_dr isDrazinInvertible_zero, drazinInverse_zero, map_mul, map_mul,
    conj_drazinCoreNilpotent_sum_of_commute hA₁.isDrazinInvertible hPB₁ k,
    conj_drazinCoreNilpotent_drazinInverse_of_commute hA₁.isDrazinInvertible hPB₁,
    conj_one_sub_proj, prodMap_mul, prodMap_mul, mul_zero, mul_one, prodMap_add, add_zero,
    zero_add, h12_res]

private lemma core_add_iff_bicore {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    {A₁ B₁ : X₁ →L[𝕜] X₁} (hA₁ : IsUnit A₁) (hB₁ : IsDrazinInvertible B₁)
    (hwc : IsWeaklyCommutativePair A₁ B₁) :
    IsDrazinInvertible (A₁ + B₁) ↔ IsDrazinInvertible ((A₁ + B₁) * B₁ * drazinInverse B₁) := by
  let ψ := conjCLMRingEquiv (drazinCoreNilpotentEquiv B₁)
  have hPB₁ := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hB₁ hwc.symm.1
  set A₁₁ := A₁.restrict (invariant_drazinCore_of_commute hPB₁)
  set A₁₂ := A₁.restrict (invariant_drazinNil_of_commute hPB₁)
  set B₁₁ := B₁.restrict (drazinCore_invariant B₁)
  set B₁₂ := B₁.restrict (drazinNil_invariant B₁)
  have hA1_u : IsUnit A₁₁ ∧ IsUnit A₁₂ := by
    have h := hA₁
    rwa [← conjCLMRingEquiv_isUnit_iff (drazinCoreNilpotentEquiv B₁),
      conj_drazinCoreNilpotent_of_commute hPB₁, isUnit_prodMap_iff] at h
  have hwc_1 := isWeaklyCommutativePair_restrict hB₁ hPB₁ hwc.symm
  have h12_u : IsUnit (A₁₂ + B₁₂) :=
    hwc_1.2.symm.isUnit_add_of_isUnit_of_isNilpotent hA1_u.2 (isNilpotent_drazinNil_restrict hB₁)
  have hA₁B₁_iff : IsDrazinInvertible (A₁ + B₁) ↔ IsDrazinInvertible (A₁₁ + B₁₁) := by
    rw [← ψ.isDrazinInvertible_iff, map_add, conj_drazinCoreNilpotent_of_commute hPB₁,
      conj_drazinCoreNilpotent_self, prodMap_add, isDrazinInvertible_prodMap_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h12_u.isDrazinInvertible⟩⟩
  have h21 : IsDrazinInvertible ((A₁ + B₁) * B₁ * drazinInverse B₁) ↔
      IsDrazinInvertible (A₁₁ + B₁₁) := by
    rw [mul_assoc (A₁ + B₁) B₁, ← ψ.isDrazinInvertible_iff, map_mul ψ (A₁ + B₁), map_add,
      conj_drazinCoreNilpotent_of_commute hPB₁, conj_drazinCoreNilpotent_self,
      conj_projCore_projNil, prodMap_add, prodMap_mul, mul_one, mul_zero,
      isDrazinInvertible_prodMap_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isDrazinInvertible_zero⟩⟩
  exact hA₁B₁_iff.trans h21.symm

/-- If $A, B \in \mathcal{B}(X)^D$ are $\{A, B\}$-weakly commutative, then Drazin invertibility
of $A + B$, $A A^D (A + B) B B^D$, $A A^D (A + B)$, and $(A + B) B B^D$ are mutually
equivalent. -/
theorem isDrazinInvertible_add_tfae {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) (hwc : IsWeaklyCommutativePair A B) :
    List.TFAE [IsDrazinInvertible (A + B),
      IsDrazinInvertible (A * drazinInverse A * (A + B) * B * drazinInverse B),
      IsDrazinInvertible (A * drazinInverse A * (A + B)),
      IsDrazinInvertible ((A + B) * B * drazinInverse B)] := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hwc.1
  set A₁ := A.restrict (drazinCore_invariant A)
  set A₂ := A.restrict (drazinNil_invariant A)
  set B₁ := B.restrict (invariant_drazinCore_of_commute hP)
  set B₂ := B.restrict (invariant_drazinNil_of_commute hP)
  have hB12 := isDrazinInvertible_restrict_of_commute hB hP
  have hwc_r := isWeaklyCommutativePair_restrict hA hP hwc
  have h2_dr : IsDrazinInvertible (A₂ + B₂) := by
    rw [add_comm]
    exact isDrazinInvertible_add_of_isNilpotent hB12.2 (isNilpotent_drazinNil_restrict hA)
      hwc_r.2.symm
  have h1_iff_3 : IsDrazinInvertible (A + B) ↔
      IsDrazinInvertible (A * drazinInverse A * (A + B)) :=
    (isDrazinInvertible_add_iff_prod_restrict hP h2_dr).trans
      (isDrazinInvertible_leftProj_mul_add_iff_core hP).symm
  have h1_iff_4 : IsDrazinInvertible (A + B) ↔
      IsDrazinInvertible ((A + B) * B * drazinInverse B) := by
    have hPB := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hB hwc.symm.1
    have hA12 := isDrazinInvertible_restrict_of_commute hA hPB
    have hwc_B := isWeaklyCommutativePair_restrict hB hPB hwc.symm
    have h2B_dr : IsDrazinInvertible (B.restrict (drazinNil_invariant B) +
        A.restrict (invariant_drazinNil_of_commute hPB)) := by
      rw [add_comm]
      exact isDrazinInvertible_add_of_isNilpotent hA12.2 (isNilpotent_drazinNil_restrict hB)
        hwc_B.2.symm
    have hcomm_PB_sum : B * drazinInverse B * (B + A) = (A + B) * B * drazinInverse B := by
      have hcommB : Commute (B * drazinInverse B) B :=
        ((Commute.refl B).mul_right (commute_drazinInverse B)).symm
      rw [add_comm B A, (hPB.add_right hcommB).eq, mul_assoc]
    have hswap := (isDrazinInvertible_add_iff_prod_restrict hPB h2B_dr).trans
      (isDrazinInvertible_leftProj_mul_add_iff_core hPB).symm
    rwa [hcomm_PB_sum, add_comm B A] at hswap
  have h3_iff_2 : IsDrazinInvertible (A * drazinInverse A * (A + B)) ↔
      IsDrazinInvertible (A * drazinInverse A * (A + B) * B * drazinInverse B) := by
    have h2_iff : IsDrazinInvertible (A * drazinInverse A * (A + B) * B * drazinInverse B) ↔
        IsDrazinInvertible ((A₁ + B₁) * B₁ * drazinInverse B₁) := by
      rw [← ϕ.isDrazinInvertible_iff, conj_bicore_mul hB hP, isDrazinInvertible_prodMap_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isDrazinInvertible_zero⟩⟩
    exact (isDrazinInvertible_leftProj_mul_add_iff_core hP).trans
      ((core_add_iff_bicore (isUnit_drazinCore_restrict A) hB12.1 hwc_r.1).trans h2_iff.symm)
  tfae_have 1 ↔ 3 := h1_iff_3
  tfae_have 3 ↔ 2 := h3_iff_2
  tfae_have 1 ↔ 4 := h1_iff_4
  tfae_finish

/-- If $A, B \in \mathcal{B}(X)^D$ are $\{A, B\}$-weakly commutative and $A^2 A^D (I + A^D B)$
is Drazin invertible, then $A + B$ is Drazin invertible. -/
theorem isDrazinInvertible_add_of_isDrazinInvertible_core {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) (hwc : IsWeaklyCommutativePair A B)
    (hmain : IsDrazinInvertible (A ^ 2 * drazinInverse A * (1 + drazinInverse A * B))) :
    IsDrazinInvertible (A + B) := by
  rw [sq_mul_drazinInverse_mul_one_add] at hmain
  exact ((isDrazinInvertible_add_tfae hA hB hwc).out 1 3).mpr hmain

/-- If $A, B \in \mathcal{B}(X)^D$ are $\{A, B\}$-weakly commutative and $A^2 A^D (I + A^D B)$
is Drazin invertible, then $A(I - AA^D)B^D + I$ is invertible and
$(A + B)^D = \left(A^2 A^D (I + A^D B)\right)^D +
(I - AA^D) B^D \left(A(I - AA^D)B^D + I\right)^{-1}$. -/
theorem drazinInverse_add_of_isDrazinInvertible_core {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) (hwc : IsWeaklyCommutativePair A B)
    (hmain : IsDrazinInvertible (A ^ 2 * drazinInverse A * (1 + drazinInverse A * B))) :
    IsUnit (A * (1 - A * drazinInverse A) * drazinInverse B + 1) ∧
      drazinInverse (A + B) =
        drazinInverse (A ^ 2 * drazinInverse A * (1 + drazinInverse A * B)) +
          (1 - A * drazinInverse A) * drazinInverse B *
            Ring.inverse (A * (1 - A * drazinInverse A) * drazinInverse B + 1) := by
  rw [sq_mul_drazinInverse_mul_one_add] at hmain ⊢
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hwc.1
  set A₂ := A.restrict (drazinNil_invariant A)
  set B₂ := B.restrict (invariant_drazinNil_of_commute hP)
  have hB12 := isDrazinInvertible_restrict_of_commute hB hP
  have hcore_dr := (isDrazinInvertible_leftProj_mul_add_iff_core hP).mp hmain
  have hwc_r := isWeaklyCommutativePair_restrict hA hP hwc
  have hnil_res := drazinInverse_add_of_pow_eq_zero_left hB12.2
    (pow_drazinIndex_drazinNil_restrict_eq_zero hA) hwc_r.2
  have h2_dr : IsDrazinInvertible (A₂ + B₂) := by
    rw [add_comm]
    exact isDrazinInvertible_add_of_isNilpotent hB12.2 (isNilpotent_drazinNil_restrict hA)
      hwc_r.2.symm
  have hU : IsUnit (A * (1 - A * drazinInverse A) * drazinInverse B + 1) := by
    rw [← conjCLMRingEquiv_isUnit_iff (drazinCoreNilpotentEquiv A), map_add, map_one, map_mul,
      map_mul, conj_drazinCoreNilpotent_self, conj_one_sub_proj,
      conj_drazinCoreNilpotent_drazinInverse_of_commute hB hP, prodMap_mul, mul_zero, mul_one,
      prodMap_mul, zero_mul, ← prodMap_one, prodMap_add, zero_add, isUnit_prodMap_iff]
    exact ⟨isUnit_one, hnil_res.1⟩
  refine ⟨hU, ?_⟩
  apply ϕ.injective
  rw [conj_drazinCoreNilpotent_add_drazinInverse hP hcore_dr h2_dr, map_add,
    conj_drazinCoreNilpotent_drazinInverse_leftProj_add hP hcore_dr, map_mul, map_mul,
    conj_one_sub_proj, conj_drazinCoreNilpotent_drazinInverse_of_commute hB hP, prodMap_mul,
    zero_mul, one_mul, conjCLMRingEquiv_map_inverse, map_add, map_one, map_mul, map_mul,
    conj_drazinCoreNilpotent_self, conj_one_sub_proj,
    conj_drazinCoreNilpotent_drazinInverse_of_commute hB hP, prodMap_mul, mul_zero, mul_one,
    prodMap_mul, zero_mul, ← prodMap_one, prodMap_add, zero_add,
    ring_inverse_prodMap isUnit_one hnil_res.1, Ring.inverse_one, prodMap_mul, zero_mul,
    prodMap_add, add_zero, zero_add, hnil_res.2.1]

/-- If $A, B \in \mathcal{B}(X)^D$ are $\{A, B\}$-weakly commutative and $A A^D (A + B)$ is
Drazin invertible, then $(A + B)^D = \left(AA^D(A + B)\right)^D +
(I - AA^D) B^D \left(\sum_{n=0}^{i(A)-1} (-AB)^n (B^D)^{2n}\right)$. -/
theorem drazinInverse_add_of_isDrazinInvertible_leftCore {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) (hwc : IsWeaklyCommutativePair A B)
    (hleft : IsDrazinInvertible (A * drazinInverse A * (A + B))) :
    drazinInverse (A + B) =
      drazinInverse (A * drazinInverse A * (A + B)) +
        (1 - A * drazinInverse A) * drazinInverse B *
          (∑ n ∈ Finset.range (drazinIndex A), (-(A * B)) ^ n * drazinInverse B ^ (2 * n)) := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hwc.1
  set A₂ := A.restrict (drazinNil_invariant A)
  set B₂ := B.restrict (invariant_drazinNil_of_commute hP)
  have hB12 := isDrazinInvertible_restrict_of_commute hB hP
  have hcore_dr := (isDrazinInvertible_leftProj_mul_add_iff_core hP).mp hleft
  have hwc_r := isWeaklyCommutativePair_restrict hA hP hwc
  have hnil_res := drazinInverse_add_of_pow_eq_zero_left hB12.2
    (pow_drazinIndex_drazinNil_restrict_eq_zero hA) hwc_r.2
  have h2_dr : IsDrazinInvertible (A₂ + B₂) := by
    rw [add_comm]
    exact isDrazinInvertible_add_of_isNilpotent hB12.2 (isNilpotent_drazinNil_restrict hA)
      hwc_r.2.symm
  apply ϕ.injective
  rw [conj_drazinCoreNilpotent_add_drazinInverse hP hcore_dr h2_dr, map_add,
    conj_drazinCoreNilpotent_drazinInverse_leftProj_add hP hcore_dr, map_mul, map_mul,
    conj_one_sub_proj, conj_drazinCoreNilpotent_drazinInverse_of_commute hB hP, prodMap_mul,
    zero_mul, one_mul, conj_drazinCoreNilpotent_sum_right hB hP (drazinIndex A), prodMap_mul,
    zero_mul, prodMap_add, add_zero, zero_add, hnil_res.2.2]

/-- If $A, B \in \mathcal{B}(X)^D$ are $\{A, B\}$-weakly commutative and $A^2 A^D (I + A^D B)$
is Drazin invertible, then $(A + B)^D = \left(A^2 A^D (I + A^D B)\right)^D +
(I - AA^D) B^D \left(\sum_{n=0}^{i(A)-1} (-AB)^n (B^D)^{2n}\right)$. -/
theorem drazinInverse_add_of_isDrazinInvertible_core_sum {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) (hwc : IsWeaklyCommutativePair A B)
    (hmain : IsDrazinInvertible (A ^ 2 * drazinInverse A * (1 + drazinInverse A * B))) :
    drazinInverse (A + B) =
      drazinInverse (A ^ 2 * drazinInverse A * (1 + drazinInverse A * B)) +
        (1 - A * drazinInverse A) * drazinInverse B *
          (∑ n ∈ Finset.range (drazinIndex A), (-(A * B)) ^ n * drazinInverse B ^ (2 * n)) := by
  rw [sq_mul_drazinInverse_mul_one_add] at hmain ⊢
  exact drazinInverse_add_of_isDrazinInvertible_leftCore hA hB hwc hmain

/-- Counterexample showing that replacing $(-AB)^n$ by $(-AB)^{n-1}$ fails even under truncated
natural subtraction $0 - 1 = 0$: for $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$
($i(A) = 2$) and $B = I_2$ in $\mathcal{B}(\mathbb{C}^2)$, $(A + B)^D = I_2 - A$, whereas the
$(-AB)^{n-1}$ sum evaluates to $2 I_2$. -/
theorem drazinAddCore_printedExponent_counterexample :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsDrazinInvertible A ∧ IsDrazinInvertible B ∧ IsWeaklyCommutativePair A B ∧
      IsDrazinInvertible (A ^ 2 * drazinInverse A * (1 + drazinInverse A * B)) ∧
      drazinInverse (A + B) ≠
        drazinInverse (A ^ 2 * drazinInverse A * (1 + drazinInverse A * B)) +
          (1 - A * drazinInverse A) * drazinInverse B *
            (∑ n ∈ Finset.range (drazinIndex A),
              (-(A * B)) ^ (n - 1) * drazinInverse B ^ (2 * n)) := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let MA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  have hMA_sq : MA ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MA, sq, Matrix.mul_apply, Fin.sum_univ_two]
  let A := e MA
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  have hA2 : A ^ 2 = 0 := by simpa [A, ← map_pow] using congrArg e hMA_sq
  have hA_nil : IsNilpotent A := ⟨2, hA2⟩
  have hA : IsDrazinInvertible A := hA_nil.isDrazinInvertible
  have hB : IsDrazinInvertible B := isUnit_one.isDrazinInvertible
  have hwc : IsWeaklyCommutativePair A B :=
    Commute.isWeaklyCommutativePair (Commute.one_right A)
  have hDA : drazinInverse A = 0 := drazinInverse_of_isNilpotent hA_nil
  have hDB : drazinInverse B = 1 := by simp [B]
  have hidx : drazinIndex A = 2 := by
    have hle : drazinIndex A ≤ 2 :=
      (show IsDrazinInverseOf A 0 2 from
        ⟨Commute.zero_right A, by simp, by simp [hA2]⟩).drazinIndex_le
    have hne0 : drazinIndex A ≠ 0 :=
      mt hA.drazinIndex_eq_zero_iff_isUnit.mp (fun hu ↦ by
        rcases hu.map e.symm with ⟨u, hu'⟩
        have hu'' : (u : Matrix (Fin 2) (Fin 2) ℂ) = MA := by simpa [A] using hu'
        have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
          (congrArg (fun M ↦ (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * M)
            (show MA * MA = 0 by simpa [sq] using hMA_sq))
        rw [← Matrix.mul_assoc] at h1
        nth_rw 1 [← hu''] at h1
        rw [u.inv_mul, Matrix.one_mul, Matrix.mul_zero] at h1
        simp [MA] at h1)
    have hne1 : drazinIndex A ≠ 1 := fun h1 ↦ by
      have h := hA.isDrazinInverseOf_drazinInverse.pow_mul_self
      rw [h1, hDA, mul_zero, zero_mul, pow_one, ← map_zero e] at h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (e.injective h.symm)
      simp [MA] at h01
    omega
  refine ⟨A, B, hA, hB, hwc, by simp [hDA, isDrazinInvertible_zero], fun h ↦ ?_⟩
  have hsum_inv : drazinInverse (A + B) = 1 - A := by
    have hmul1 : (A + B) * (1 - A) = 1 := by
      calc (A + B) * (1 - A) = 1 - A ^ 2 := by dsimp only [B]; noncomm_ring
        _ = 1 := by rw [hA2, sub_zero]
    have hmul2 : (1 - A) * (A + B) = 1 := by
      calc (1 - A) * (A + B) = 1 - A ^ 2 := by dsimp only [B]; noncomm_ring
        _ = 1 := by rw [hA2, sub_zero]
    have hu : IsUnit (A + B) := ⟨⟨A + B, 1 - A, hmul1, hmul2⟩, rfl⟩
    rw [drazinInverse_of_isUnit hu, ← Ring.inverse_unit hu.unit]
    exact Ring.inverse_unit ⟨A + B, 1 - A, hmul1, hmul2⟩
  simp only [hsum_inv, hDA, hDB, hidx, B, mul_zero, zero_mul, drazinInverse_zero, zero_add,
    sub_zero, mul_one, one_mul, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, Nat.zero_sub, Nat.sub_self, pow_zero, one_pow] at h
  have heq : e (1 - MA) = e (1 + 1) := by
    rw [map_sub, map_add, map_one]; exact h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (e.injective heq)
  simp [MA] at h00

/-- If $A, B \in \mathcal{B}(X)^D$ are $\{A, B\}$-weakly commutative and $(A + B) B B^D$ is
Drazin invertible, then $(A + B)^D = \left((A + B) B B^D\right)^D +
\left(\sum_{n=0}^{i(B)-1} (A^D)^{2n}(-AB)^n\right) A^D (I - BB^D)$. -/
theorem drazinInverse_add_of_isDrazinInvertible_rightCore {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) (hwc : IsWeaklyCommutativePair A B)
    (hright : IsDrazinInvertible ((A + B) * B * drazinInverse B)) :
    drazinInverse (A + B) =
      drazinInverse ((A + B) * B * drazinInverse B) +
        (∑ n ∈ Finset.range (drazinIndex B), drazinInverse A ^ (2 * n) * (-(A * B)) ^ n) *
          drazinInverse A * (1 - B * drazinInverse B) := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv B)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hB hwc.symm.1
  set A₁ := A.restrict (invariant_drazinCore_of_commute hP)
  set A₂ := A.restrict (invariant_drazinNil_of_commute hP)
  set B₁ := B.restrict (drazinCore_invariant B)
  set B₂ := B.restrict (drazinNil_invariant B)
  have hA12 := isDrazinInvertible_restrict_of_commute hA hP
  have hcomm_PB_sum : B * drazinInverse B * (B + A) = (A + B) * B * drazinInverse B := by
    have hcommB : Commute (B * drazinInverse B) B :=
      ((Commute.refl B).mul_right (commute_drazinInverse B)).symm
    rw [add_comm B A, (hP.add_right hcommB).eq, mul_assoc]
  have hcore_dr : IsDrazinInvertible (A₁ + B₁) := by
    rw [add_comm]
    exact (isDrazinInvertible_leftProj_mul_add_iff_core hP).mp (hcomm_PB_sum ▸ hright)
  have hwc_r := isWeaklyCommutativePair_restrict hB hP hwc.symm
  have h2_dr : IsDrazinInvertible (A₂ + B₂) :=
    isDrazinInvertible_add_of_isNilpotent hA12.2 (isNilpotent_drazinNil_restrict hB) hwc_r.2.symm
  have h2_inv := drazinInverse_add_of_pow_eq_zero hA12.2
    (pow_drazinIndex_drazinNil_restrict_eq_zero hB) hwc_r.2.symm
  apply ϕ.injective
  rw [ϕ.map_drazinInverse, map_add, conj_drazinCoreNilpotent_of_commute hP,
    conj_drazinCoreNilpotent_self, prodMap_add, drazinInverse_prodMap hcore_dr h2_dr, map_add,
    ← hcomm_PB_sum, conj_drazinCoreNilpotent_drazinInverse_leftProj_add hP
      (by rw [add_comm]; exact hcore_dr),
    map_mul, map_mul, conj_drazinCoreNilpotent_sum_of_commute hA hP (drazinIndex B),
    conj_drazinCoreNilpotent_drazinInverse_of_commute hA hP, conj_one_sub_proj, prodMap_mul,
    prodMap_mul, mul_zero, mul_one, prodMap_add, add_zero, zero_add, add_comm B₁ A₁, h2_inv]

/-- If $A, B \in \mathcal{B}(X)^D$ are $\{A, B\}$-weakly commutative and $A A^D (A + B) B B^D$
is Drazin invertible, then
$(A + B)^D = \left(AA^D(A + B)BB^D\right)^D +
(I - AA^D) B^D \left(\sum_{n=0}^{i(A)-1} (-AB)^n (B^D)^{2n}\right) +
\left(\sum_{n=0}^{i(B)-1} (A^D)^{2n}(-AB)^n\right) A^D (I - BB^D)$. -/
theorem drazinInverse_add_of_isDrazinInvertible_bicore {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) (hwc : IsWeaklyCommutativePair A B)
    (hbi : IsDrazinInvertible (A * drazinInverse A * (A + B) * B * drazinInverse B)) :
    drazinInverse (A + B) =
      drazinInverse (A * drazinInverse A * (A + B) * B * drazinInverse B) +
        (1 - A * drazinInverse A) * drazinInverse B *
          (∑ n ∈ Finset.range (drazinIndex A), (-(A * B)) ^ n * drazinInverse B ^ (2 * n)) +
        (∑ n ∈ Finset.range (drazinIndex B), drazinInverse A ^ (2 * n) * (-(A * B)) ^ n) *
          drazinInverse A * (1 - B * drazinInverse B) := by
  have hleft : IsDrazinInvertible (A * drazinInverse A * (A + B)) :=
    ((isDrazinInvertible_add_tfae hA hB hwc).out 3 2).mpr hbi
  rw [drazinInverse_add_of_isDrazinInvertible_leftCore hA hB hwc hleft, add_right_comm]
  congr 1
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hwc.1
  set A₁ := A.restrict (drazinCore_invariant A)
  set B₁ := B.restrict (invariant_drazinCore_of_commute hP)
  have hB12 := isDrazinInvertible_restrict_of_commute hB hP
  have hcore_dr := (isDrazinInvertible_leftProj_mul_add_iff_core hP).mp hleft
  have hwc_r := isWeaklyCommutativePair_restrict hA hP hwc
  have hB₁_pow : B₁ ^ drazinIndex B * (1 - B₁ * drazinInverse B₁) = 0 := by
    have hkB : B ^ drazinIndex B * (1 - B * drazinInverse B) = 0 := by
      have h := hB.isDrazinInverseOf_drazinInverse.pow_mul_self
      rw [mul_sub, mul_one, (commute_drazinInverse B).eq, ← mul_assoc, h, sub_self]
    have h1 := congrArg ϕ hkB
    rw [map_zero, map_mul, map_pow, map_sub, map_one, map_mul,
      conj_drazinCoreNilpotent_of_commute hP,
      conj_drazinCoreNilpotent_drazinInverse_of_commute hB hP, prodMap_pow, prodMap_mul,
      ← prodMap_one, prodMap_sub, prodMap_mul] at h1
    dsimp only [B₁]
    apply ContinuousLinearMap.ext; intro x
    simpa using congrArg (fun F : (_ × _) →L[𝕜] (_ × _) ↦ (F (x, 0)).1) h1
  have h11_dr : IsDrazinInvertible ((A₁ + B₁) * B₁ * drazinInverse B₁) := by
    have h := hbi
    rw [← ϕ.isDrazinInvertible_iff, conj_bicore_mul hB hP, isDrazinInvertible_prodMap_iff] at h
    exact h.1
  have hsplit := bicore_first_factor_split (isUnit_drazinCore_restrict A) hB12.1 hwc_r.1
    hB₁_pow hcore_dr
  apply ϕ.injective
  rw [map_add, conj_drazinCoreNilpotent_drazinInverse_leftProj_add hP hcore_dr,
    ϕ.map_drazinInverse, conj_bicore_mul hB hP,
    drazinInverse_prodMap h11_dr isDrazinInvertible_zero, drazinInverse_zero,
    map_mul, map_mul, conj_drazinCoreNilpotent_sum_left hA hP (drazinIndex B),
    conj_drazinCoreNilpotent_drazinInverse_self hA, map_sub, map_one, map_mul,
    conj_drazinCoreNilpotent_of_commute hP,
    conj_drazinCoreNilpotent_drazinInverse_of_commute hB hP, ← prodMap_one]
  simp only [prodMap_mul, prodMap_sub, mul_zero, zero_mul, prodMap_add, add_zero]
  exact congrArg (fun F ↦ F.prodMap (0 : drazinNilSubmodule A →L[𝕜] drazinNilSubmodule A)) hsplit

end AdditiveRepresentations

/-! ### 5. Generalized Additive Theorems -/

section GeneralizedAdditive

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma commute_proj_of_proj_comm_sq {R : Type*} [Ring R] {A B : R}
    (hA : IsDrazinInvertible A)
    (hcommL : A * drazinInverse A * (A ^ 2 * B - B * A ^ 2) = 0)
    (hcommR : (A ^ 2 * B - B * A ^ 2) * (A * drazinInverse A) = 0) :
    Commute (A * drazinInverse A) B := by
  set P := A * drazinInverse A
  set k := drazinIndex A
  let m := 2 * (k + 1)
  have hm_pos : 0 < m := by positivity
  have hm_ge : k ≤ m := by omega
  have hPA : Commute P A := by
    rw [Commute, SemiconjBy, mul_assoc, ← (commute_drazinInverse A).eq, ← mul_assoc]
  have hP_pow : P = drazinInverse A ^ m * A ^ m := by
    rw [← ((commute_drazinInverse A).pow_pow m m).eq,
      pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse A)
        (drazinInverse_mul_self A) hm_pos]
  have hP_pow' : P = A ^ m * drazinInverse A ^ m :=
    (pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse A)
      (drazinInverse_mul_self A) hm_pos).symm
  have hD := hA.isDrazinInverseOf_drazinInverse.mono hm_ge
  have hm_nil : A ^ m * (1 - P) = 0 := by
    change A ^ m * (1 - A * drazinInverse A) = 0
    rw [mul_sub, mul_one, (commute_drazinInverse A).eq, ← mul_assoc, hD.pow_mul_self, sub_self]
  have hnil_m : (1 - P) * A ^ m = 0 := by
    change (1 - A * drazinInverse A) * A ^ m = 0
    rw [← drazinSpectralIdempotent_def,
      ((commute_drazinSpectralIdempotent A).pow_left m).symm.eq,
      drazinSpectralIdempotent_def, hm_nil]
  have hL2 : P * A ^ 2 * B = P * B * A ^ 2 := by
    rw [mul_sub] at hcommL; simpa [P, sub_eq_zero, mul_assoc] using hcommL
  have hR2 : A ^ 2 * B * P = B * A ^ 2 * P := by
    rw [sub_mul] at hcommR; simpa [P, sub_eq_zero, mul_assoc] using hcommR
  have hL_even : ∀ n : ℕ, 1 ≤ n → P * A ^ (2 * n) * B = P * B * A ^ (2 * n) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hL2
      · have ih' := ih (Nat.pos_of_ne_zero hn0)
        rw [Nat.mul_succ, pow_add]
        calc P * (A ^ (2 * n) * A ^ 2) * B
            = (P * A ^ (2 * n)) * A ^ 2 * B := by simp only [mul_assoc]
          _ = (A ^ (2 * n) * P) * A ^ 2 * B := by rw [(hPA.pow_right (2 * n)).eq]
          _ = A ^ (2 * n) * (P * A ^ 2 * B) := by simp only [mul_assoc]
          _ = A ^ (2 * n) * (P * B * A ^ 2) := by rw [hL2]
          _ = (A ^ (2 * n) * P) * B * A ^ 2 := by simp only [mul_assoc]
          _ = (P * A ^ (2 * n)) * B * A ^ 2 := by rw [← (hPA.pow_right (2 * n)).eq]
          _ = P * B * (A ^ (2 * n) * A ^ 2) := by rw [ih']; simp only [mul_assoc]
  have hR_even : ∀ n : ℕ, 1 ≤ n → A ^ (2 * n) * B * P = B * A ^ (2 * n) * P := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hR2
      · have ih' := ih (Nat.pos_of_ne_zero hn0)
        rw [Nat.mul_succ, pow_add]
        calc (A ^ (2 * n) * A ^ 2) * B * P
            = A ^ (2 * n) * (A ^ 2 * B * P) := by simp only [mul_assoc]
          _ = A ^ (2 * n) * (B * A ^ 2 * P) := by rw [hR2]
          _ = A ^ (2 * n) * B * (A ^ 2 * P) := by simp only [mul_assoc]
          _ = A ^ (2 * n) * B * (P * A ^ 2) := by rw [(hPA.pow_right 2).symm.eq]
          _ = (A ^ (2 * n) * B * P) * A ^ 2 := by simp only [mul_assoc]
          _ = B * A ^ (2 * n) * P * A ^ 2 := by rw [ih']
          _ = B * A ^ (2 * n) * (P * A ^ 2) := by simp only [mul_assoc]
          _ = B * A ^ (2 * n) * (A ^ 2 * P) := by rw [(hPA.pow_right 2).eq]
          _ = B * (A ^ (2 * n) * A ^ 2) * P := by simp only [mul_assoc]
  have hPD : P * drazinInverse A ^ m = drazinInverse A ^ m := by
    dsimp only [P]
    rw [show m = 2 * k + 1 + 1 from by omega, pow_succ', ← mul_assoc,
      (commute_drazinInverse A).eq, drazinInverse_mul_self]
  have hDP : drazinInverse A ^ m * P = drazinInverse A ^ m := by
    dsimp only [P]
    rw [show m = 2 * k + 1 + 1 from by omega, pow_succ, mul_assoc,
      ← mul_assoc (drazinInverse A), drazinInverse_mul_self]
  have hP_l : P = drazinInverse A ^ m * P * A ^ m := by rw [hDP, hP_pow]
  have hP_r : P = A ^ m * P * drazinInverse A ^ m := by rw [mul_assoc, hPD, hP_pow']
  have hP1 : P * B * (1 - P) = 0 := by
    calc P * B * (1 - P) = drazinInverse A ^ m * (P * A ^ m * B) * (1 - P) := by
          nth_rw 1 [hP_l]; simp only [mul_assoc]
      _ = drazinInverse A ^ m * (P * B * A ^ m) * (1 - P) := by
          rw [hL_even (k + 1) (Nat.succ_pos k)]
      _ = drazinInverse A ^ m * P * B * (A ^ m * (1 - P)) := by simp only [mul_assoc]
      _ = 0 := by rw [hm_nil, mul_zero]
  have hP2 : (1 - P) * B * P = 0 := by
    calc (1 - P) * B * P = (1 - P) * (B * A ^ m * P) * drazinInverse A ^ m := by
          nth_rw 2 [hP_r]; simp only [mul_assoc]
      _ = (1 - P) * (A ^ m * B * P) * drazinInverse A ^ m := by
          rw [← hR_even (k + 1) (Nat.succ_pos k)]
      _ = ((1 - P) * A ^ m) * B * P * drazinInverse A ^ m := by simp only [mul_assoc]
      _ = 0 := by rw [hnil_m, zero_mul, zero_mul, zero_mul]
  have hl : P * B = P * B * P := by rw [mul_sub, mul_one, sub_eq_zero] at hP1; exact hP1
  have hr : B * P = P * B * P := by
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hP2; exact hP2
  exact hl.trans hr.symm

/-- If $A$ is Drazin invertible, $B$ is nilpotent, $A, B$ are $B$-weakly commutative,
$A A^D (A^2 B - B A^2) = 0$, and $(A^2 B - B A^2) A A^D = 0$, then $A + B$ is Drazin invertible
(strictly generalizing the corresponding source theorem, as $B$-weak commutativity alone suffices
for the nilpotent-block sum). -/
theorem isDrazinInvertible_add_of_isNilpotent_of_coreCommSq {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsNilpotent B) (hR : IsRightWeaklyCommutative A B)
    (hcommL : A * drazinInverse A * (A ^ 2 * B - B * A ^ 2) = 0)
    (hcommR : (A ^ 2 * B - B * A ^ 2) * (A * drazinInverse A) = 0) :
    IsDrazinInvertible (A + B) := by
  have hP_comm := commute_proj_of_proj_comm_sq hA hcommL hcommR
  set A₁ := A.restrict (drazinCore_invariant A)
  set B₁ := B.restrict (invariant_drazinCore_of_commute hP_comm)
  have hB_nil := isNilpotent_restrict_of_commute hB hP_comm
  have hR_res := isRightWeaklyCommutative_restrict hP_comm hR
  have hsq₁ : Commute (A₁ ^ 2) B₁ := by
    let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
    have h := congrArg ϕ hcommL
    rw [map_zero, map_mul ϕ (A * drazinInverse A), map_sub, map_mul ϕ (A ^ 2) B,
      map_mul ϕ B (A ^ 2), map_pow, conj_projCore_projNil, conj_drazinCoreNilpotent_self,
      conj_drazinCoreNilpotent_of_commute hP_comm] at h
    simp only [prodMap_pow, prodMap_mul, prodMap_sub, one_mul, zero_mul] at h
    have h1' : A₁ ^ 2 * B₁ - B₁ * A₁ ^ 2 = 0 := by
      apply ContinuousLinearMap.ext; intro x
      simpa using congrArg (fun F : (_ × _) →L[𝕜] (_ × _) ↦ (F (x, 0)).1) h
    exact sub_eq_zero.mp h1'
  have h1_u : IsUnit (A₁ + B₁) :=
    isUnit_add_of_isRightWeaklyCommutative_of_commute_sq (isUnit_drazinCore_restrict A)
      hB_nil.1 hR_res.1 hsq₁
  have h2_nil := hR_res.2.isNilpotent_add (isNilpotent_drazinNil_restrict hA) hB_nil.2
  exact isDrazinInvertible_add_of_prod_restrict hP_comm h1_u.isDrazinInvertible
    h2_nil.isDrazinInvertible

/-- If $A, B \in \mathcal{B}(X)^D$ are $A$-weakly commutative, $A^\pi A$ and $A^\pi B$ are
$A^\pi B$-weakly commutative, and $A A^D A B = 0$, then $A + B$ is Drazin invertible. -/
theorem isDrazinInvertible_add_of_mul_core_eq_zero {A B : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) (hB : IsDrazinInvertible B) (hL : IsLeftWeaklyCommutative A B)
    (hpi : IsRightWeaklyCommutative
      (drazinSpectralIdempotent A * A) (drazinSpectralIdempotent A * B))
    (hzero : A * drazinInverse A * (A * B) = 0) :
    IsDrazinInvertible (A + B) := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have hP := commute_mul_drazinInverse_of_isLeftWeaklyCommutative hA hL
  set A₁ := A.restrict (drazinCore_invariant A)
  set A₂ := A.restrict (drazinNil_invariant A)
  set B₁ := B.restrict (invariant_drazinCore_of_commute hP)
  set B₂ := B.restrict (invariant_drazinNil_of_commute hP)
  have hB12 := isDrazinInvertible_restrict_of_commute hB hP
  have hL_res := isLeftWeaklyCommutative_restrict hA hP hL
  have hR₂ : IsRightWeaklyCommutative A₂ B₂ := by
    rcases hpi with ⟨E, hE1, hE2⟩
    have hE1' := congrArg ϕ hE1
    have hE2' := congrArg ϕ hE2
    have hpiA : ϕ (drazinSpectralIdempotent A * A) = (0 : _ →L[𝕜] _).prodMap A₂ := by
      rw [drazinSpectralIdempotent_def, map_mul, conj_one_sub_proj,
        conj_drazinCoreNilpotent_self, prodMap_mul, zero_mul, one_mul]
    have hpiB : ϕ (drazinSpectralIdempotent A * B) = (0 : _ →L[𝕜] _).prodMap B₂ := by
      rw [drazinSpectralIdempotent_def, map_mul, conj_one_sub_proj,
        conj_drazinCoreNilpotent_of_commute hP, prodMap_mul, zero_mul, one_mul]
    rw [map_mul ϕ (drazinSpectralIdempotent A * A) (drazinSpectralIdempotent A * B),
      map_mul ϕ (drazinSpectralIdempotent A * B) E, hpiA, hpiB, prodMap_mul, zero_mul] at hE1'
    rw [map_mul ϕ (drazinSpectralIdempotent A * B) (drazinSpectralIdempotent A * A),
      map_mul ϕ E (drazinSpectralIdempotent A * B), hpiA, hpiB, prodMap_mul, zero_mul] at hE2'
    let E₂₂ : drazinNilSubmodule A →L[𝕜] drazinNilSubmodule A :=
      (ContinuousLinearMap.snd 𝕜 _ _).comp ((ϕ E).comp (ContinuousLinearMap.inr 𝕜 _ _))
    refine ⟨E₂₂, ?_, ?_⟩
    · apply ContinuousLinearMap.ext; intro x
      simpa [E₂₂, mul_apply_eq_comp] using
        congrArg (fun F : (_ × _) →L[𝕜] (_ × _) ↦ (F (0, x)).2) hE1'
    · apply ContinuousLinearMap.ext; intro x
      simpa [E₂₂, mul_apply_eq_comp] using
        congrArg (fun F : (_ × _) →L[𝕜] (_ × _) ↦ (F (0, x)).2) hE2'
  have h2_dr : IsDrazinInvertible (A₂ + B₂) := by
    rw [add_comm]
    exact isDrazinInvertible_add_of_isNilpotent hB12.2 (isNilpotent_drazinNil_restrict hA)
      (IsWeaklyCommutativePair.symm ⟨hL_res.2, hR₂⟩)
  have hB₁_zero : B₁ = 0 := by
    have h := congrArg ϕ hzero
    rw [map_zero, map_mul ϕ (A * drazinInverse A) (A * B), conj_projCore_projNil,
      map_mul ϕ A B, conj_drazinCoreNilpotent_self, conj_drazinCoreNilpotent_of_commute hP,
      prodMap_mul, prodMap_mul, one_mul, zero_mul] at h
    have hAB₁ : A₁ * B₁ = 0 := by
      apply ContinuousLinearMap.ext; intro x
      simpa using congrArg (fun F : (_ × _) →L[𝕜] (_ × _) ↦ (F (x, 0)).1) h
    have hA1 := isUnit_drazinCore_restrict A
    calc B₁ = (↑hA1.unit⁻¹ * A₁) * B₁ := by rw [hA1.val_inv_mul, one_mul]
      _ = ↑hA1.unit⁻¹ * (A₁ * B₁) := mul_assoc _ _ _
      _ = 0 := by rw [hAB₁, mul_zero]
  have h1_dr : IsDrazinInvertible (A₁ + B₁) := by
    rw [hB₁_zero, add_zero]; exact (isUnit_drazinCore_restrict A).isDrazinInvertible
  exact isDrazinInvertible_add_of_prod_restrict hP h1_dr h2_dr

end GeneralizedAdditive

end Papers.arxiv_2312_05002
