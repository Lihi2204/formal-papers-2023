module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geanina Zaharia, Diana-Rodica Munteanu, "A Method for Solving quadratic Equations in Real
Quaternion Algebra by using Scilab software", arXiv:2304.08930,
https://arxiv.org/abs/2304.08930. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Quaternion.QuadraticEquation

/-!
# Preliminaries on Generalized Quaternion Algebras

Formalization of Section 2 (`\section{PRELIMINARIES}`, lines 80–167 of
`main.tex`, `arXiv:2304.08930`) on the generalized quaternion
algebra `ℍ[K, α, β] = QuaternionAlgebra K α 0 β`:

1. **Basis and multiplication table `\eqref{eq1}`**: basis coordinate identities, basis
   linear-combination decomposition, generator product rules, and the full 16-entry table.
2. **Conjugate and reduced norm**: coordinate and basis-expansion formulas for `star q`,
   characterizations of `normForm α 0 β q` via `q * star q`, and its diagonal coordinate form.
3. **Division vs. split classification**: `IsDivisionQuat`, `IsSplitQuat`, unit/anisotropy
   equivalences, ordered-field and real division/split criteria by the signs of `α, β`.
4. **Algebraic properties**: component-wise addition, direct and reversed product coordinates,
   non-commutativity when `(2 : K) ≠ 0` (and commutativity sharpness in characteristic `2`),
   associativity, quaternion trace `quatTrace`, scalar multiplication, explicit inverse formula
   for `normInv α β q`, and symmetric dot product `quatDot`.
5. **Concrete witnesses**: real division (`(-2, -3)`, `(-1, -1)`), real split (`(-1, 1)`, `(1, 1)`),
   general nontrivial field, and rational division witnesses.

## Main declarations

* `Papers.arxiv_2304_08930.basis_self_coords`,
  `Papers.arxiv_2304_08930.eq_basis_lincomb`,
  `Papers.arxiv_2304_08930.basis_i_mul_i`, `Papers.arxiv_2304_08930.basis_j_mul_j`,
  `Papers.arxiv_2304_08930.basis_i_mul_j`, `Papers.arxiv_2304_08930.basis_j_mul_i`,
  `Papers.arxiv_2304_08930.basis_i_mul_k`, `Papers.arxiv_2304_08930.basis_k_mul_i`,
  `Papers.arxiv_2304_08930.basis_j_mul_k`, `Papers.arxiv_2304_08930.basis_k_mul_j`,
  `Papers.arxiv_2304_08930.basis_k_mul_k`, `Papers.arxiv_2304_08930.mul_table`
* `Papers.arxiv_2304_08930.star_coords`,
  `Papers.arxiv_2304_08930.star_eq_basis_lincomb`,
  `Papers.arxiv_2304_08930.normForm_eq_re_mul_star`,
  `Papers.arxiv_2304_08930.coe_normForm_eq_mul_star`,
  `Papers.arxiv_2304_08930.normForm_coords_eq`
* `Papers.arxiv_2304_08930.IsDivisionQuat`,
  `Papers.arxiv_2304_08930.isDivisionQuat_def`,
  `Papers.arxiv_2304_08930.isDivisionQuat_iff_anisotropic`,
  `Papers.arxiv_2304_08930.isDivisionQuat_iff_forall_isUnit`,
  `Papers.arxiv_2304_08930.IsSplitQuat`, `Papers.arxiv_2304_08930.isSplitQuat_iff`,
  `Papers.arxiv_2304_08930.isSplitQuat_iff_exists_ne_zero_normForm_eq_zero`,
  `Papers.arxiv_2304_08930.isSplitQuat_iff_exists_not_isUnit`,
  `Papers.arxiv_2304_08930.isDivisionQuat_of_neg_orderedField`,
  `Papers.arxiv_2304_08930.isDivisionQuat_of_neg`,
  `Papers.arxiv_2304_08930.isSplitQuat_of_pos_left`,
  `Papers.arxiv_2304_08930.isSplitQuat_of_pos_right`,
  `Papers.arxiv_2304_08930.isDivisionQuat_iff_neg_real`,
  `Papers.arxiv_2304_08930.isSplitQuat_iff_nonneg_real`
* `Papers.arxiv_2304_08930.add_coords_eq`, `Papers.arxiv_2304_08930.mul_coords_eq`,
  `Papers.arxiv_2304_08930.mul_rev_coords_eq`,
  `Papers.arxiv_2304_08930.exists_noncomm_of_neZero_two`,
  `Papers.arxiv_2304_08930.mul_comm_of_two_eq_zero`,
  `Papers.arxiv_2304_08930.mul_assoc_quat`, `Papers.arxiv_2304_08930.quatTrace`,
  `Papers.arxiv_2304_08930.quatTrace_def`,
  `Papers.arxiv_2304_08930.quatTrace_eq_two_re`,
  `Papers.arxiv_2304_08930.quatTrace_eq_reducedTrace`,
  `Papers.arxiv_2304_08930.smul_coords_eq`,
  `Papers.arxiv_2304_08930.smul_eq_basis_lincomb`,
  `Papers.arxiv_2304_08930.inv_formula_of_normForm_ne_zero`,
  `Papers.arxiv_2304_08930.normForm_ne_zero_of_ne_zero_of_neg`,
  `Papers.arxiv_2304_08930.quatDot`, `Papers.arxiv_2304_08930.quatDot_def`,
  `Papers.arxiv_2304_08930.quatDot_comm`, `Papers.arxiv_2304_08930.quatDot_coords`,
  `Papers.arxiv_2304_08930.quatDot_self`, `Papers.arxiv_2304_08930.quatDot_one`
* `Papers.arxiv_2304_08930.witness_real_division_neg2_neg3`,
  `Papers.arxiv_2304_08930.witness_real_split_examples`,
  `Papers.arxiv_2304_08930.witness_nontrivial_field`,
  `Papers.arxiv_2304_08930.witness_rational_division`

## Source correspondence

* `main.tex` (`\section{PRELIMINARIES}`, lines 80–167):
  - Lines 94–108 (`\eqref{eq1}`): `basis_self_coords`, `eq_basis_lincomb`, `mul_table`.
  - Lines 110–115: `star_coords`, `normForm_eq_re_mul_star`, `normForm_coords_eq`.
  - Lines 117–125: `IsDivisionQuat`, `IsSplitQuat`, `isDivisionQuat_of_neg`,
    `isSplitQuat_of_pos_left`, `isSplitQuat_of_pos_right`.
  - Lines 131–161: `add_coords_eq`, `mul_coords_eq`, `mul_rev_coords_eq`,
    `exists_noncomm_of_neZero_two`, `mul_assoc_quat`, `quatTrace`, `quatTrace_eq_two_re`,
    `smul_coords_eq`, `inv_formula_of_normForm_ne_zero`, `normForm_ne_zero_of_ne_zero_of_neg`,
    `quatDot`, `quatDot_def`, `quatDot_comm`, `quatDot_coords`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_08930

open QuaternionAlgebra
open scoped Quaternion

/-! ### 1. Basis and multiplication table -/

section BasisAndMulTable

variable {K : Type*} [CommRing K]

/-- Coordinate tuples of the canonical imaginary basis elements `e.i`, `e.j`, `e.k` of
`ℍ[K, α, β]`. -/
theorem basis_self_coords (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.i = ⟨0, 1, 0, 0⟩ ∧ e.j = ⟨0, 0, 1, 0⟩ ∧ e.k = ⟨0, 0, 0, 1⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- Expansion of `q : ℍ[K, α, β]` as a `K`-linear combination of `1`, `e.i`, `e.j`, `e.k`. -/
theorem eq_basis_lincomb {α β : K} (q : ℍ[K,α,β]) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    q = (q.re : ℍ[K,α,β]) + q.imI • e.i + q.imJ • e.j + q.imK • e.k := by
  intro e; ext <;> simp [e]

/-- Square of the first imaginary basis element: `e.i * e.i = (α : ℍ[K, α, β])`. -/
theorem basis_i_mul_i (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.i * e.i = (α : ℍ[K,α,β]) := by
  intro e; rw [e.i_mul_i, zero_smul, add_zero, ← coe_mul_eq_smul, mul_one]

/-- Square of the second imaginary basis element: `e.j * e.j = (β : ℍ[K, α, β])`. -/
theorem basis_j_mul_j (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.j * e.j = (β : ℍ[K,α,β]) := by
  intro e; rw [e.j_mul_j, ← coe_mul_eq_smul, mul_one]

/-- Product `e.i * e.j = e.k` of the first two imaginary basis elements. -/
theorem basis_i_mul_j (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.i * e.j = e.k :=
  (Basis.self K).i_mul_j

/-- Product `e.j * e.i = -e.k` showing anticommutativity of `e.i` and `e.j`. -/
theorem basis_j_mul_i (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.j * e.i = -e.k := by
  intro e; rw [e.j_mul_i, zero_smul, zero_sub]

/-- Product `e.i * e.k = α • e.j` in `ℍ[K, α, β]`. -/
theorem basis_i_mul_k (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.i * e.k = α • e.j := by
  intro e; rw [e.i_mul_k, zero_smul, add_zero]

/-- Product `e.k * e.i = -(α • e.j)` in `ℍ[K, α, β]`. -/
theorem basis_k_mul_i (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.k * e.i = -(α • e.j) := by
  intro e; rw [e.k_mul_i, neg_smul]

/-- Product `e.j * e.k = -(β • e.i)` in `ℍ[K, α, β]`. -/
theorem basis_j_mul_k (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.j * e.k = -(β • e.i) := by
  intro e; rw [e.j_mul_k, zero_mul, zero_smul, zero_sub]

/-- Product `e.k * e.j = β • e.i` in `ℍ[K, α, β]`. -/
theorem basis_k_mul_j (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.k * e.j = β • e.i :=
  (Basis.self K).k_mul_j

/-- Square of the third imaginary basis element: `e.k * e.k = -((α * β : K) : ℍ[K, α, β])`. -/
theorem basis_k_mul_k (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    e.k * e.k = -((α * β : K) : ℍ[K,α,β]) := by
  intro e; rw [e.k_mul_k, ← coe_mul_eq_smul, mul_one]

/-- Complete 16-entry multiplication table for the basis `{1, e.i, e.j, e.k}` of `ℍ[K, α, β]`. -/
theorem mul_table (α β : K) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    (1 : ℍ[K,α,β]) * 1 = 1 ∧ (1 : ℍ[K,α,β]) * e.i = e.i ∧
      (1 : ℍ[K,α,β]) * e.j = e.j ∧ (1 : ℍ[K,α,β]) * e.k = e.k ∧
      e.i * 1 = e.i ∧ e.i * e.i = (α : ℍ[K,α,β]) ∧
      e.i * e.j = e.k ∧ e.i * e.k = α • e.j ∧
      e.j * 1 = e.j ∧ e.j * e.i = -e.k ∧
      e.j * e.j = (β : ℍ[K,α,β]) ∧ e.j * e.k = -(β • e.i) ∧
      e.k * 1 = e.k ∧ e.k * e.i = -(α • e.j) ∧
      e.k * e.j = β • e.i ∧ e.k * e.k = -((α * β : K) : ℍ[K,α,β]) := by
  intro e
  refine ⟨one_mul 1, one_mul e.i, one_mul e.j, one_mul e.k,
    mul_one e.i, basis_i_mul_i α β, basis_i_mul_j α β, basis_i_mul_k α β,
    mul_one e.j, basis_j_mul_i α β, basis_j_mul_j α β, basis_j_mul_k α β,
    mul_one e.k, basis_k_mul_i α β, basis_k_mul_j α β, basis_k_mul_k α β⟩

end BasisAndMulTable

/-! ### 2. Conjugate and reduced norm -/

section ConjugateAndNorm

variable {K : Type*} [CommRing K] {α β : K}

/-- Coordinate formula for the quaternion conjugate `star q` in `ℍ[K, α, β]`. -/
theorem star_coords (q : ℍ[K,α,β]) : star q = ⟨q.re, -q.imI, -q.imJ, -q.imK⟩ := by
  ext <;> simp

/-- Basis linear-combination formula for the quaternion conjugate `star q` in `ℍ[K, α, β]`. -/
theorem star_eq_basis_lincomb (q : ℍ[K,α,β]) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    star q = (q.re : ℍ[K,α,β]) - q.imI • e.i - q.imJ • e.j - q.imK • e.k := by
  intro e; ext <;> simp [e]

/-- The reduced norm `normForm α 0 β q` equals the real part of `q * star q`. -/
theorem normForm_eq_re_mul_star (q : ℍ[K,α,β]) : normForm α 0 β q = (q * star q).re :=
  normForm_apply α 0 β q

/-- The scalar coercion of `normForm α 0 β q` into `ℍ[K, α, β]` equals `q * star q`. -/
theorem coe_normForm_eq_mul_star (q : ℍ[K,α,β]) : (normForm α 0 β q : ℍ[K,α,β]) = q * star q :=
  (self_mul_star α 0 β q).symm

/-- Explicit coordinate formula `q.re ^ 2 - α * q.imI ^ 2 - β * q.imJ ^ 2 + α * β * q.imK ^ 2`
for the reduced norm `normForm α 0 β q`. -/
theorem normForm_coords_eq (q : ℍ[K,α,β]) :
    normForm α 0 β q = q.re ^ 2 - α * q.imI ^ 2 - β * q.imJ ^ 2 + α * β * q.imK ^ 2 := by
  rw [normForm_apply_coordinates]; ring

end ConjugateAndNorm

/-! ### 3. Division vs. split quaternion algebra classification -/

section DivisionAndSplit

/-- A generalized quaternion algebra `ℍ[K, α, β]` over a field `K` is a *division quaternion
algebra* when `normForm α 0 β x = 0` implies `x = 0`. -/
def IsDivisionQuat (K : Type*) [Field K] (α β : K) : Prop :=
  ∀ x : ℍ[K,α,β], normForm α 0 β x = 0 → x = 0

/-- Definitional unfolding lemma for `Papers.arxiv_2304_08930.IsDivisionQuat`. -/
theorem isDivisionQuat_def (K : Type*) [Field K] (α β : K) :
    IsDivisionQuat K α β ↔ ∀ x : ℍ[K,α,β], normForm α 0 β x = 0 → x = 0 :=
  Iff.rfl

/-- Over a field `K`, `ℍ[K, α, β]` is a division quaternion algebra if and only if every nonzero
element of `ℍ[K, α, β]` is a unit. -/
theorem isDivisionQuat_iff_forall_isUnit (K : Type*) [Field K] (α β : K) :
    IsDivisionQuat K α β ↔ ∀ x : ℍ[K,α,β], x ≠ 0 → IsUnit x := by
  rw [isDivisionQuat_def]
  simp only [isUnit_iff_normForm_isUnit, isUnit_iff_ne_zero, ne_eq, not_imp_not]

/-- `IsDivisionQuat K α β` holds if and only if `normForm α 0 β` is anisotropic. -/
theorem isDivisionQuat_iff_anisotropic (K : Type*) [Field K] (α β : K) :
    IsDivisionQuat K α β ↔ (normForm α 0 β).Anisotropic := by
  rw [isDivisionQuat_iff_forall_isUnit, anisotropic_normForm_iff]

/-- A generalized quaternion algebra `ℍ[K, α, β]` over a field `K` is *split* when it is not a
division quaternion algebra. -/
def IsSplitQuat (K : Type*) [Field K] (α β : K) : Prop :=
  ¬ IsDivisionQuat K α β

/-- Definitional equivalence `IsSplitQuat K α β ↔ ¬ IsDivisionQuat K α β`. -/
@[simp, grind =]
theorem isSplitQuat_iff (K : Type*) [Field K] (α β : K) :
    IsSplitQuat K α β ↔ ¬ IsDivisionQuat K α β :=
  Iff.rfl

/-- `IsSplitQuat K α β` holds if and only if some nonzero quaternion has vanishing reduced norm. -/
theorem isSplitQuat_iff_exists_ne_zero_normForm_eq_zero (K : Type*) [Field K] (α β : K) :
    IsSplitQuat K α β ↔ ∃ x : ℍ[K,α,β], x ≠ 0 ∧ normForm α 0 β x = 0 := by
  rw [isSplitQuat_iff, isDivisionQuat_def]; push Not; exact exists_congr fun _ ↦ and_comm

/-- `IsSplitQuat K α β` holds if and only if some nonzero quaternion is not a unit. -/
theorem isSplitQuat_iff_exists_not_isUnit (K : Type*) [Field K] (α β : K) :
    IsSplitQuat K α β ↔ ∃ x : ℍ[K,α,β], x ≠ 0 ∧ ¬ IsUnit x := by
  rw [isSplitQuat_iff, isDivisionQuat_iff_forall_isUnit]; push Not; rfl

/-- Over any strict linearly ordered field `K`, negative parameters `α < 0` and `β < 0` yield a
division quaternion algebra `ℍ[K, α, β]`. -/
theorem isDivisionQuat_of_neg_orderedField {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α β : K} (hα : α < 0) (hβ : β < 0) : IsDivisionQuat K α β := by
  rw [isDivisionQuat_def]
  exact fun x hx ↦ (normForm_eq_zero_iff_of_neg hα hβ x).mp hx

/-- Over `ℝ`, negative parameters `α < 0` and `β < 0` make `ℍ[ℝ, α, β]` a division quaternion
algebra. -/
theorem isDivisionQuat_of_neg {α β : ℝ} (hα : α < 0) (hβ : β < 0) : IsDivisionQuat ℝ α β :=
  isDivisionQuat_of_neg_orderedField hα hβ

/-- Over `ℝ`, if `0 < α` then `ℍ[ℝ, α, β]` is a split quaternion algebra. -/
theorem isSplitQuat_of_pos_left {α : ℝ} (hα : 0 < α) (β : ℝ) : IsSplitQuat ℝ α β := by
  rw [isSplitQuat_iff_exists_ne_zero_normForm_eq_zero]
  exact exists_ne_zero_normForm_eq_zero_of_pos_left hα β

/-- Over `ℝ`, if `0 < β` then `ℍ[ℝ, α, β]` is a split quaternion algebra. -/
theorem isSplitQuat_of_pos_right (α : ℝ) {β : ℝ} (hβ : 0 < β) : IsSplitQuat ℝ α β := by
  rw [isSplitQuat_iff_exists_ne_zero_normForm_eq_zero]
  exact exists_ne_zero_normForm_eq_zero_of_pos_right α hβ

/-- Over `ℝ`, `ℍ[ℝ, α, β]` is a division quaternion algebra if and only if `α < 0` and `β < 0`. -/
theorem isDivisionQuat_iff_neg_real (α β : ℝ) : IsDivisionQuat ℝ α β ↔ α < 0 ∧ β < 0 := by
  refine ⟨fun hdiv ↦ ?_, fun ⟨hα, hβ⟩ ↦ isDivisionQuat_of_neg hα hβ⟩
  by_contra hneg
  rcases not_and_or.mp hneg with hα0 | hβ0
  · rcases eq_or_lt_of_le (le_of_not_gt hα0) with rfl | hpos
    · exact one_ne_zero (congrArg imI (hdiv ⟨0, 1, 0, 0⟩ (by rw [normForm_coords_eq]; simp)))
    · exact isSplitQuat_of_pos_left hpos β hdiv
  · rcases eq_or_lt_of_le (le_of_not_gt hβ0) with rfl | hpos
    · exact one_ne_zero (congrArg imJ (hdiv ⟨0, 0, 1, 0⟩ (by rw [normForm_coords_eq]; simp)))
    · exact isSplitQuat_of_pos_right α hpos hdiv

/-- Over `ℝ`, `ℍ[ℝ, α, β]` is a split quaternion algebra if and only if `0 ≤ α` or `0 ≤ β`. -/
theorem isSplitQuat_iff_nonneg_real (α β : ℝ) : IsSplitQuat ℝ α β ↔ 0 ≤ α ∨ 0 ≤ β := by
  rw [isSplitQuat_iff, isDivisionQuat_iff_neg_real, not_and_or, not_lt, not_lt]

end DivisionAndSplit

/-! ### 4. Algebraic properties -/

section AlgebraicProperties

section RingOps

variable {K : Type*} [CommRing K] {α β : K}

/-- Component-wise addition in `ℍ[K, α, β]`. -/
theorem add_coords_eq (a b : ℍ[K,α,β]) :
    a + b = ⟨a.re + b.re, a.imI + b.imI, a.imJ + b.imJ, a.imK + b.imK⟩ := by
  ext <;> simp

/-- Explicit coordinate expansion of `a * b` in `ℍ[K, α, β]`. -/
theorem mul_coords_eq (a b : ℍ[K,α,β]) :
    a * b =
      ⟨a.re * b.re + α * a.imI * b.imI + β * a.imJ * b.imJ - α * β * a.imK * b.imK,
        a.re * b.imI + a.imI * b.re - β * a.imJ * b.imK + β * a.imK * b.imJ,
        a.re * b.imJ + α * a.imI * b.imK + a.imJ * b.re - α * a.imK * b.imI,
        a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re⟩ := by
  ext <;> simp

/-- Explicit coordinate expansion of `b * a` in `ℍ[K, α, β]`, ordered in the `a`-before-`b`
convention for direct comparison with `mul_coords_eq`. -/
theorem mul_rev_coords_eq (a b : ℍ[K,α,β]) :
    b * a =
      ⟨a.re * b.re + α * a.imI * b.imI + β * a.imJ * b.imJ - α * β * a.imK * b.imK,
        a.imI * b.re + a.re * b.imI - β * a.imK * b.imJ + β * a.imJ * b.imK,
        a.imJ * b.re + α * a.imK * b.imI + a.re * b.imJ - α * a.imI * b.imK,
        a.imK * b.re + a.imJ * b.imI - a.imI * b.imJ + a.re * b.imK⟩ := by
  ext <;> simp [mul_comm] <;> ring

/-- Whenever `(2 : K) ≠ 0`, multiplication in `ℍ[K, α, β]` is non-commutative. -/
theorem exists_noncomm_of_neZero_two [NeZero (2 : K)] (α β : K) :
    ∃ a b : ℍ[K,α,β], a * b ≠ b * a :=
  exists_mul_ne_comm α β

/-- Sharpness of `[NeZero (2 : K)]`: when `(2 : K) = 0`, `ℍ[K, α, β]` is commutative. -/
theorem mul_comm_of_two_eq_zero (h2 : (2 : K) = 0) (a b : ℍ[K,α,β]) : a * b = b * a := by
  have hneg : ∀ x : K, -x = x := fun x ↦ by
    have hsum : x + x = 0 := by rw [← two_mul, h2, zero_mul]
    exact neg_eq_of_add_eq_zero_right hsum
  ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, sub_eq_add_neg, hneg] <;> ring

/-- Associativity of multiplication in `ℍ[K, α, β]`. -/
theorem mul_assoc_quat (a b c : ℍ[K,α,β]) : (a * b) * c = a * (b * c) :=
  mul_assoc a b c

/-- The quaternion trace `quatTrace q := q + star q` in `ℍ[K, α, β]`. -/
def quatTrace (q : ℍ[K,α,β]) : ℍ[K,α,β] := q + star q

/-- Definitional expansion of `Papers.arxiv_2304_08930.quatTrace`. -/
theorem quatTrace_def (q : ℍ[K,α,β]) : quatTrace q = q + star q := by rfl

/-- Real coordinate of `Papers.arxiv_2304_08930.quatTrace q`. -/
@[simp, grind =]
theorem re_quatTrace (q : ℍ[K,α,β]) : (quatTrace q).re = 2 * q.re := by
  rw [quatTrace_def]; simp; ring

/-- First imaginary coordinate of `Papers.arxiv_2304_08930.quatTrace q`. -/
@[simp, grind =]
theorem imI_quatTrace (q : ℍ[K,α,β]) : (quatTrace q).imI = 0 := by rw [quatTrace_def]; simp

/-- Second imaginary coordinate of `Papers.arxiv_2304_08930.quatTrace q`. -/
@[simp, grind =]
theorem imJ_quatTrace (q : ℍ[K,α,β]) : (quatTrace q).imJ = 0 := by rw [quatTrace_def]; simp

/-- Third imaginary coordinate of `Papers.arxiv_2304_08930.quatTrace q`. -/
@[simp, grind =]
theorem imK_quatTrace (q : ℍ[K,α,β]) : (quatTrace q).imK = 0 := by rw [quatTrace_def]; simp

/-- The quaternion trace `quatTrace q` equals `((2 * q.re : K) : ℍ[K, α, β])`. -/
theorem quatTrace_eq_two_re (q : ℍ[K,α,β]) : quatTrace q = ((2 * q.re : K) : ℍ[K,α,β]) := by
  rw [quatTrace_def, self_add_star_eq_reducedTrace, reducedTrace_zero_middle]

/-- Identification of `quatTrace q` with the scalar coercion of `reducedTrace α 0 β q`. -/
theorem quatTrace_eq_reducedTrace (q : ℍ[K,α,β]) :
    quatTrace q = (reducedTrace α 0 β q : ℍ[K,α,β]) := by
  rw [quatTrace_def, self_add_star_eq_reducedTrace]

/-- Coordinate formula for scalar multiplication `s • q` in `ℍ[K, α, β]`. -/
theorem smul_coords_eq (s : K) (q : ℍ[K,α,β]) :
    s • q = ⟨s * q.re, s * q.imI, s * q.imJ, s * q.imK⟩ := by
  ext <;> simp

/-- Basis linear-combination formula for scalar multiplication `s • q` in `ℍ[K, α, β]`. -/
theorem smul_eq_basis_lincomb (s : K) (q : ℍ[K,α,β]) :
    let e : Basis ℍ[K,α,β] α 0 β := Basis.self K
    s • q = ((s * q.re : K) : ℍ[K,α,β]) + (s * q.imI) • e.i +
      (s * q.imJ) • e.j + (s * q.imK) • e.k := by
  intro e; ext <;> simp [e]

end RingOps

section OrderedNormPos

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a strict linearly ordered commutative ring with `α < 0` and `β < 0`, every nonzero
quaternion `q : ℍ[K, α, β]` has nonzero reduced norm. -/
theorem normForm_ne_zero_of_ne_zero_of_neg {α β : K} (hα : α < 0) (hβ : β < 0)
    {q : ℍ[K,α,β]} (hq : q ≠ 0) : normForm α 0 β q ≠ 0 :=
  (normForm_pos_of_ne_zero_of_neg hα hβ hq).ne'

end OrderedNormPos

section FieldOps

variable {K : Type*} [Field K] {α β : K}

/-- Explicit two-sided inverse and coordinate formula for `normInv α β q` whenever
`normForm α 0 β q ≠ 0`. -/
theorem inv_formula_of_normForm_ne_zero {q : ℍ[K,α,β]} (hq : normForm α 0 β q ≠ 0) :
    let d : K := q.re ^ 2 - α * q.imI ^ 2 - β * q.imJ ^ 2 + α * β * q.imK ^ 2
    q * normInv α β q = 1 ∧ normInv α β q * q = 1 ∧
      normInv α β q = ⟨q.re / d, -q.imI / d, -q.imJ / d, -q.imK / d⟩ := by
  intro d
  have hd : normForm α 0 β q = d := normForm_coords_eq q
  refine ⟨mul_normInv_of_ne_zero hq, normInv_mul_of_ne_zero hq, ?_⟩
  ext <;> simp [hd, div_eq_inv_mul]

/-- The symmetric dot product `quatDot q r := (2 : K)⁻¹ • (q * r + r * q)` in `ℍ[K, α, β]`. -/
def quatDot (q r : ℍ[K,α,β]) : ℍ[K,α,β] := (2 : K)⁻¹ • (q * r + r * q)

/-- Definitional expansion of `Papers.arxiv_2304_08930.quatDot`. -/
theorem quatDot_def (q r : ℍ[K,α,β]) : quatDot q r = (2 : K)⁻¹ • (q * r + r * q) := by rfl

/-- Commutativity of the symmetric dot product `Papers.arxiv_2304_08930.quatDot`. -/
theorem quatDot_comm (q r : ℍ[K,α,β]) : quatDot q r = quatDot r q := by
  rw [quatDot_def, quatDot_def, add_comm]

section NeZeroTwo

variable [NeZero (2 : K)]

/-- Real coordinate of `quatDot q r` when `(2 : K) ≠ 0`. -/
@[simp, grind =]
theorem re_quatDot (q r : ℍ[K,α,β]) :
    (quatDot q r).re =
      q.re * r.re + α * q.imI * r.imI + β * q.imJ * r.imJ - α * β * q.imK * r.imK := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [quatDot_def]; simp; field_simp [h2]; ring

/-- First imaginary coordinate of `quatDot q r` when `(2 : K) ≠ 0`. -/
@[simp, grind =]
theorem imI_quatDot (q r : ℍ[K,α,β]) :
    (quatDot q r).imI = q.re * r.imI + q.imI * r.re := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [quatDot_def]; simp; field_simp [h2]; ring

/-- Second imaginary coordinate of `quatDot q r` when `(2 : K) ≠ 0`. -/
@[simp, grind =]
theorem imJ_quatDot (q r : ℍ[K,α,β]) :
    (quatDot q r).imJ = q.re * r.imJ + q.imJ * r.re := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [quatDot_def]; simp; field_simp [h2]; ring

/-- Third imaginary coordinate of `quatDot q r` when `(2 : K) ≠ 0`. -/
@[simp, grind =]
theorem imK_quatDot (q r : ℍ[K,α,β]) :
    (quatDot q r).imK = q.re * r.imK + q.imK * r.re := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [quatDot_def]; simp; field_simp [h2]; ring

/-- Explicit coordinate form of `quatDot q r` when `(2 : K) ≠ 0`. -/
theorem quatDot_coords (q r : ℍ[K,α,β]) :
    quatDot q r =
      ⟨q.re * r.re + α * q.imI * r.imI + β * q.imJ * r.imJ - α * β * q.imK * r.imK,
        q.re * r.imI + q.imI * r.re, q.re * r.imJ + q.imJ * r.re,
        q.re * r.imK + q.imK * r.re⟩ := by
  ext <;> simp

/-- When `(2 : K) ≠ 0`, `quatDot q q = q ^ 2`. -/
theorem quatDot_self (q : ℍ[K,α,β]) : quatDot q q = q ^ 2 := by
  rw [quatDot_coords, sq, mul_coords_eq]; ext <;> simp <;> ring

/-- When `(2 : K) ≠ 0`, `quatDot q 1 = q`. -/
theorem quatDot_one (q : ℍ[K,α,β]) : quatDot q 1 = q := by ext <;> simp

end NeZeroTwo

end FieldOps

end AlgebraicProperties

/-! ### 5. Concrete witnesses -/

section Witnesses

/-- Concrete real division quaternion witness in `ℍ[ℝ, -2, -3]` and `ℍ[ℝ, -1, -1]`, verifying
non-commutativity, trace, symmetric dot product, and explicit inversion. -/
theorem witness_real_division_neg2_neg3 :
    let q : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨1, 1, 1, 1⟩
    let e : Basis ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] (-2 : ℝ) 0 (-3 : ℝ) := Basis.self ℝ
    IsDivisionQuat ℝ (-2) (-3) ∧ IsDivisionQuat ℝ (-1) (-1) ∧
      e.i * e.j ≠ e.j * e.i ∧ normForm (-2 : ℝ) 0 (-3 : ℝ) q = 12 ∧
      q * normInv (-2) (-3) q = 1 ∧
      normInv (-2) (-3) q = ⟨1 / 12, -(1 / 12), -(1 / 12), -(1 / 12)⟩ ∧
      quatTrace (⟨3, 1, -2, 4⟩ : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)]) = 6 ∧
      quatDot e.i e.j = 0 ∧ quatDot e.i e.i = (-2 : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)]) := by
  intro q e
  have hnorm : normForm (-2 : ℝ) 0 (-3 : ℝ) q = 12 := by rw [normForm_coords_eq]; norm_num [q]
  have hinv := inv_formula_of_normForm_ne_zero (q := q) (by rw [hnorm]; norm_num)
  refine ⟨isDivisionQuat_of_neg (by norm_num) (by norm_num),
    isDivisionQuat_of_neg (by norm_num) (by norm_num), ?_, hnorm, hinv.1, ?_, ?_, ?_, ?_⟩
  · intro heq; have hk := congrArg imK heq; simp [e] at hk; norm_num at hk
  · rw [hinv.2.2]; ext <;> simp [q] <;> norm_num
  · rw [quatTrace_eq_two_re]; ext <;> simp; norm_num
  · rw [quatDot_coords]; ext <;> simp [e]
  · rw [quatDot_coords]; ext <;> simp [e]

/-- Concrete real split quaternion witnesses at `(-1, 1)` (Cockle split quaternions) and `(1, 1)`,
exhibiting nonzero non-invertible zero-norm elements and zero divisors. -/
theorem witness_real_split_examples :
    IsSplitQuat ℝ (-1) 1 ∧ IsSplitQuat ℝ 1 1 ∧
      (let z₁ : ℍ[ℝ,(-1 : ℝ),(1 : ℝ)] := ⟨0, 1, 1, 0⟩
       z₁ ≠ 0 ∧ normForm (-1 : ℝ) 0 (1 : ℝ) z₁ = 0 ∧ ¬ IsUnit z₁) ∧
      (let z₂ : ℍ[ℝ,(1 : ℝ),(1 : ℝ)] := ⟨1, 1, 0, 0⟩
       z₂ ≠ 0 ∧ normForm (1 : ℝ) 0 (1 : ℝ) z₂ = 0 ∧ ¬ IsUnit z₂ ∧
         z₂ * (⟨1, -1, 0, 0⟩ : ℍ[ℝ,(1 : ℝ),(1 : ℝ)]) = 0) := by
  refine ⟨isSplitQuat_of_pos_right (-1) (by norm_num),
    isSplitQuat_of_pos_left (by norm_num) 1, ?_, ?_⟩
  · intro z₁
    have hne : z₁ ≠ 0 := fun h ↦ one_ne_zero (congrArg imI h)
    have hnorm : normForm (-1 : ℝ) 0 (1 : ℝ) z₁ = 0 := by rw [normForm_coords_eq]; norm_num [z₁]
    refine ⟨hne, hnorm, ?_⟩
    rw [isUnit_iff_normForm_isUnit, hnorm]; exact not_isUnit_zero
  · intro z₂
    have hne : z₂ ≠ 0 := fun h ↦ one_ne_zero (congrArg re h)
    have hnorm : normForm (1 : ℝ) 0 (1 : ℝ) z₂ = 0 := by rw [normForm_coords_eq]; norm_num [z₂]
    refine ⟨hne, hnorm, ?_, ?_⟩
    · rw [isUnit_iff_normForm_isUnit, hnorm]; exact not_isUnit_zero
    · ext <;> simp [z₂]

/-- Arbitrary-field `[Nontrivial]` and non-commutativity witnesses over any field `K` with
`(2 : K) ≠ 0`, together with the split algebra witness `IsSplitQuat K 1 1`. -/
theorem witness_nontrivial_field (K : Type*) [Field K] [NeZero (2 : K)] (α β : K) :
    Nontrivial ℍ[K,α,β] ∧ (∃ a b : ℍ[K,α,β], a * b ≠ b * a) ∧ IsSplitQuat K 1 1 := by
  refine ⟨inferInstance, exists_noncomm_of_neZero_two α β, ?_⟩
  rw [isSplitQuat_iff_exists_ne_zero_normForm_eq_zero]
  refine ⟨⟨1, 1, 0, 0⟩, fun h ↦ one_ne_zero (congrArg re h), ?_⟩
  rw [normForm_coords_eq]; ring

/-- Concrete rational division quaternion witness `IsDivisionQuat ℚ (-1) (-1)`. -/
theorem witness_rational_division : IsDivisionQuat ℚ (-1) (-1) :=
  isDivisionQuat_of_neg_orderedField (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2304_08930
