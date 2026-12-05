module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali K. Uncu, James H. Davenport, Matthew
   England, "SMT-Solving Induction Proofs of Inequalities", arXiv:2307.16761,
   https://arxiv.org/abs/2307.16761. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Main Inequality and Its Stronger Form

Formalizes Section 1.2 (`eq:example`, `main.tex:132-136`) and Section 2.2 (`eq:1`, `eq:2`,
`eq:3`, `eq:4`, telescoping sum at `main.tex:235`, `eq:example'`, and sharpness at
`main.tex:241`) of Uncu, Davenport, and England,
*"SMT-Solving Induction Proofs of Inequalities"* (`arXiv:2307.16761`).

## Main results

* `Papers.arxiv_2307_16761.prod_le_one_of_sum_eq_card`: Equation `(5)` (`eq:1`, `main.tex:178`):
  if `xᵢ ≥ 0` and `∑ xᵢ = n`, then `∏ xᵢ ≤ 1`.
* `Papers.arxiv_2307_16761.sum_rat_kernel_ge_card`: Equation `(7)` (`eq:2`, `main.tex:189`):
  if `∑ xᵢ = n`, then `∑ (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ n`.
* `Papers.arxiv_2307_16761.sum_sub_one_mul_rat_kernel_nonneg`: Equation `(8)` (`eq:3`,
  `main.tex:205`): if `xᵢ ≥ 0` and `∑ xᵢ = n`, then
  `∑ (xᵢ - 1) * (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ 0`.
* `Papers.arxiv_2307_16761.sum_pow_mul_sub_one_mul_rat_kernel_nonneg` and
  `Papers.arxiv_2307_16761.sum_pow_pred_mul_sub_one_mul_rat_kernel_nonneg`: Equation `(9)`
  (`eq:4`, `main.tex:216`), proved from `(8)` via the paper's index-partition argument
  (`main.tex:226-232`).
* `Papers.arxiv_2307_16761.sum_pow_sub_one_mul_rat_kernel_nonneg`: telescoping sum over
  `j = 1, ..., k` (`main.tex:235`).
* `Papers.arxiv_2307_16761.sum_pow_mul_rat_kernel_ge_card`: Equation `(10)` (`eq:example'`,
  `main.tex:238`), the sharper inequality `∑ xᵢᵏ (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ n`.
* `Papers.arxiv_2307_16761.main_inequality`: Equation `(2)` (`eq:example`, `main.tex:135`):
  `∑ xᵢᵏ (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ n ∏ xᵢ`.
* `Papers.arxiv_2307_16761.pow_pred_lt_self_at_one` and
  `Papers.arxiv_2307_16761.pow_pred_bounds_of_two_le`: formalization note for `main.tex:231`
  covering the `j = 1` boundary case and the sharp `j ≥ 2` bounds.
* `Papers.arxiv_2307_16761.witness_strict_sharpness_main_inequality`: concrete positive
  non-constant tuple witnessing strict sharpness of `(10)` over `(2)` (`main.tex:241`).
-/

public section

namespace Papers.arxiv_2307_16761

/-- The denominator `x² + x + 1` of the rational kernel is strictly positive for every `x ∈ ℝ`. -/
private theorem denom_quad_pos (x : ℝ) : 0 < x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x + 1 / 2)]

/-- Algebraic simplification of the rational kernel `(x⁴ + x² + 1) / (x² + x + 1) = x² - x + 1`
for all `x ∈ ℝ`. -/
theorem rat_kernel_eq_poly (x : ℝ) :
    (x ^ 4 + x ^ 2 + 1) / (x ^ 2 + x + 1) = x ^ 2 - x + 1 := by
  have hne : x ^ 2 + x + 1 ≠ 0 := (denom_quad_pos x).ne'
  rw [div_eq_iff hne]
  ring

/-- The rational kernel `(x⁴ + x² + 1) / (x² + x + 1)` is strictly positive for all `x ∈ ℝ`. -/
theorem rat_kernel_pos (x : ℝ) : 0 < (x ^ 4 + x ^ 2 + 1) / (x ^ 2 + x + 1) := by
  rw [rat_kernel_eq_poly]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- **Equation `(5)` (`eq:1`, `main.tex:176-179`)**: if `x₁, ..., xₙ ≥ 0` satisfy `∑ xᵢ = n`,
then `∏ xᵢ ≤ 1` (generalizing the paper's `xᵢ > 0`, `n ≥ 1` assumptions). -/
theorem prod_le_one_of_sum_eq_card {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n) :
    ∏ i, x i ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := fun _ _ ↦ by
      exact inv_nonneg.mpr hn_pos.le
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
      simp [w, hn_ne]
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w x hw hw_sum
      (fun i _ ↦ hx i)
    have hrhs : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i * x i = 1 := by
      rw [← Finset.mul_sum, hsum]
      exact inv_mul_cancel₀ hn_ne
    rw [hrhs] at hamgm
    have hnonneg : 0 ≤ ∏ i : Fin n, x i ^ (n : ℝ)⁻¹ :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
    have hpow : (∏ i : Fin n, x i ^ (n : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ hnonneg hamgm
    have hlhs : (∏ i : Fin n, x i ^ (n : ℝ)⁻¹) ^ n = ∏ i : Fin n, x i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), inv_mul_cancel₀ hn_ne, Real.rpow_one]
    rwa [hlhs] at hpow

/-- **Equation `(7)` (`eq:2`, `main.tex:188-190`)**: if `∑ xᵢ = n`, then
`∑ (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ n` (holds for all real `xᵢ`, generalizing `xᵢ > 0`). -/
theorem sum_rat_kernel_ge_card {n : ℕ} {x : Fin n → ℝ}
    (hsum : ∑ i, x i = n) :
    (n : ℝ) ≤ ∑ i, (x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1) := by
  have hrewrite :
      ∑ i, (x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1) =
        ∑ i, (x i - 1) ^ 2 + ∑ i, x i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rat_kernel_eq_poly]
    ring
  rw [hrewrite, hsum]
  have hsq : 0 ≤ ∑ i : Fin n, (x i - 1) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

/-- **Equation `(8)` (`eq:3`, `main.tex:203-206`)**: if `x₁, ..., xₙ ≥ 0` and `∑ xᵢ = n`, then
`∑ (xᵢ - 1) * (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ 0`. -/
theorem sum_sub_one_mul_rat_kernel_nonneg {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n) :
    0 ≤ ∑ i, (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
  have hrewrite :
      ∑ i, (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) =
        ∑ i, x i * (x i - 1) ^ 2 + ∑ i, (x i - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rat_kernel_eq_poly]
    ring
  have hzero : ∑ i : Fin n, (x i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  rw [hrewrite, hzero, add_zero]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (sq_nonneg _)

/-- **Equation `(9)` (`eq:4`, `main.tex:215-217`, exponent `m = j - 1 ≥ 0`)**:
proved directly from `(8)` following the paper's partition into `{i | xᵢ > 1}` and `{i | xᵢ < 1}`
(`main.tex:226-232`). -/
theorem sum_pow_mul_sub_one_mul_rat_kernel_nonneg {n : ℕ} (m : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n) :
    0 ≤ ∑ i, x i ^ m * (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
  have hbase := sum_sub_one_mul_rat_kernel_nonneg hx hsum
  have hterm :
      ∀ i : Fin n,
        (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) ≤
          x i ^ m * (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
    intro i
    have hk : 0 < (x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1) := rat_kernel_pos (x i)
    rcases lt_trichotomy (x i) 1 with hlt | heq | hgt
    · -- Case `i ∈ B`: `0 ≤ xᵢ < 1`, so `xᵢᵐ ≤ 1` shrinks the negative summand.
      have hpow : x i ^ m ≤ 1 := pow_le_one₀ (hx i) hlt.le
      have hprod : 0 ≤ (1 - x i ^ m) * (1 - x i) :=
        mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hlt.le)
      have hdiff :
          x i ^ m * (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) -
            (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) =
          ((1 - x i ^ m) * (1 - x i)) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
        ring
      linarith [mul_nonneg hprod hk.le]
    · -- Case `xᵢ = 1`: both summands vanish.
      rw [heq]
      simp
    · -- Case `i ∈ A`: `xᵢ > 1`, so `1 ≤ xᵢᵐ` increases the positive summand.
      have hpow : 1 ≤ x i ^ m := one_le_pow₀ hgt.le
      have hprod : 0 ≤ (x i ^ m - 1) * (x i - 1) :=
        mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hgt.le)
      have hdiff :
          x i ^ m * (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) -
            (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) =
          ((x i ^ m - 1) * (x i - 1)) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
        ring
      linarith [mul_nonneg hprod hk.le]
  exact le_trans hbase (Finset.sum_le_sum fun i _ ↦ hterm i)

/-- **Equation `(9)` (`eq:4`, `main.tex:215-217`)** stated directly for positive integer `j : ℕ+`
with exponent `j - 1`. -/
theorem sum_pow_pred_mul_sub_one_mul_rat_kernel_nonneg {n : ℕ} (j : ℕ+) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n) :
    0 ≤ ∑ i, x i ^ ((j : ℕ) - 1) * (x i - 1) *
      ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) :=
  sum_pow_mul_sub_one_mul_rat_kernel_nonneg ((j : ℕ) - 1) hx hsum

/-- Formalization note witness (`main.tex:231`): when `j = 1` and `x > 1`, we have
`x ^ (j - 1) = 1 < x`, so the prose inequality `xₐ ^ (j - 1) ≥ xₐ` at `main.tex:231` requires
`j ≥ 2` (while the sharp bound `xₐ ^ (j - 1) ≥ 1` holds for all `j ≥ 1`). -/
theorem pow_pred_lt_self_at_one {x : ℝ} (hx : 1 < x) :
    x ^ (1 - 1) < x := by
  simpa using hx

/-- Formalization note repair (`main.tex:231`): for `j ≥ 2` and `x > 1`, `x ^ (j - 1) ≥ x > 1`,
and for `j ≥ 2` and `0 < x < 1`, `0 < x ^ (j - 1) ≤ x`. -/
theorem pow_pred_bounds_of_two_le {j : ℕ} (hj : 2 ≤ j) {x : ℝ} :
    (1 < x → x ≤ x ^ (j - 1)) ∧ (0 < x → x < 1 → x ^ (j - 1) ≤ x) := by
  have h1 : 1 ≤ j - 1 := Nat.le_sub_of_add_le hj
  constructor
  · intro hx
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ (j - 1) := pow_le_pow_right₀ hx.le h1
  · intro hx0 hx1
    calc x ^ (j - 1) ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hx1.le h1
      _ = x := pow_one x

private theorem sum_range_pow_mul_sub_one (x : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range k, x ^ m * (x - 1) = x ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Telescoping sum (`main.tex:233-236`)**: summing `(9)` over `j = 1, ..., k` gives
`∑ (xᵢᵏ - 1) * (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ 0`. -/
theorem sum_pow_sub_one_mul_rat_kernel_nonneg {n : ℕ} (k : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n) :
    0 ≤ ∑ i, (x i ^ k - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
  have htele :
      ∑ i : Fin n, (x i ^ k - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) =
        ∑ m ∈ Finset.range k,
          ∑ i : Fin n,
            x i ^ m * (x i - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, sum_range_pow_mul_sub_one]
  rw [htele]
  exact Finset.sum_nonneg fun m _ ↦ sum_pow_mul_sub_one_mul_rat_kernel_nonneg m hx hsum

/-- **Equation `(10)` (`eq:example'`, `main.tex:237-240`, sharper inequality)**:
if `x₁, ..., xₙ ≥ 0` and `∑ xᵢ = n`, then for all `k : ℕ`,
`∑ xᵢᵏ * (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ n`. -/
theorem sum_pow_mul_rat_kernel_ge_card {n : ℕ} (k : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n) :
    (n : ℝ) ≤ ∑ i, x i ^ k * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
  have h1 := sum_pow_sub_one_mul_rat_kernel_nonneg k hx hsum
  have h2 := sum_rat_kernel_ge_card hsum
  have hsplit :
      ∑ i : Fin n, x i ^ k * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) =
        ∑ i : Fin n, (x i ^ k - 1) * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) +
          ∑ i : Fin n, (x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- **Equation `(2)` (`eq:example`, `main.tex:132-136, 241`, main inequality)**:
if `x₁, ..., xₙ ≥ 0` and `∑ xᵢ = n`, then for all `k : ℕ`,
`∑ xᵢᵏ * (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1) ≥ n * ∏ xᵢ`
(generalizing `k, n ∈ ℤ⁺` and `xᵢ > 0`). -/
theorem main_inequality {n : ℕ} (k : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n) :
    (n : ℝ) * ∏ i, x i ≤
      ∑ i, x i ^ k * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
  have hsharp := sum_pow_mul_rat_kernel_ge_card k hx hsum
  have hprod := prod_le_one_of_sum_eq_card hx hsum
  have hmul : (n : ℝ) * ∏ i, x i ≤ (n : ℝ) := by
    calc (n : ℝ) * ∏ i, x i ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n)
      _ = (n : ℝ) := mul_one _
  exact le_trans hmul hsharp

/-- Equality holds in Equation `(10)` (`eq:example'`) iff `xᵢ = 1` for every `i`. -/
theorem sum_pow_mul_rat_kernel_eq_card_iff {n : ℕ} (k : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = n) :
    (∑ i, x i ^ k * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) = (n : ℝ)) ↔
      ∀ i, x i = 1 := by
  constructor
  · intro heq i
    have htele := sum_pow_sub_one_mul_rat_kernel_nonneg k hx hsum
    have hsplit :
        ∑ j : Fin n, x j ^ k * ((x j ^ 4 + x j ^ 2 + 1) / (x j ^ 2 + x j + 1)) =
          ∑ j : Fin n, (x j ^ k - 1) * ((x j ^ 4 + x j ^ 2 + 1) / (x j ^ 2 + x j + 1)) +
            ∑ j : Fin n, (x j - 1) ^ 2 + ∑ j : Fin n, x j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rat_kernel_eq_poly]
      ring
    have hsq_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (x j - 1) ^ 2 :=
      fun _ _ ↦ sq_nonneg _
    have hsq_sum_zero : ∑ j : Fin n, (x j - 1) ^ 2 = 0 := by
      have hge : 0 ≤ ∑ j : Fin n, (x j - 1) ^ 2 := Finset.sum_nonneg hsq_nonneg
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hsq_nonneg).mp hsq_sum_zero i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  · intro hone
    have hterm :
        ∀ i : Fin n, x i ^ k * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) = 1 := by
      intro i
      rw [hone i]
      norm_num
    simp [hterm]

/-- Non-degenerate joint witness and strict sharpness (`main.tex:241`):
for `n = 2`, `k = 3`, and the positive non-constant tuple `x = (1/2, 3/2)` summing to `2`,
Equation `(10)` is strictly sharper than Equation `(2)`:
`n * ∏ xᵢ = 3/2 < 2 < ∑ xᵢ³ (xᵢ⁴ + xᵢ² + 1) / (xᵢ² + xᵢ + 1)`. -/
theorem witness_strict_sharpness_main_inequality :
    let x : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    (∀ i, 0 < x i) ∧ (∑ i, x i = (2 : ℕ)) ∧
      ((2 : ℕ) : ℝ) * ∏ i, x i < (2 : ℕ) ∧
      ((2 : ℕ) : ℝ) < ∑ i, x i ^ 3 * ((x i ^ 4 + x i ^ 2 + 1) / (x i ^ 2 + x i + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.prod_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num

end Papers.arxiv_2307_16761
