module

/- Source paper attribution (adapted work):
   Adapted from: David J. Santana and Luis Rincón, "Ruin probabilities as recurrence sequences
   in a discrete-time risk process", arXiv:2302.05568 (v1), https://arxiv.org/abs/2302.05568v1.
   Copyright (c) 2023 David J. Santana and Luis Rincón, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Characteristic Polynomials, Root Bounds, and Confluent Vandermonde Systems

This module develops the algebraic and analytic theory of the characteristic polynomial `p(y)`,
reduced polynomial `q(y)`, root location properties (Section 3.1, Items 1–6), confluent and shifted
Vandermonde linear systems (Eqs. `\label{Solution-psi(u)}`, `\label{system2-for-b}`,
`\label{Solution-for-simple-roots}`, `\label{system-for-b-simple-case}`), and equivalence with the
order-`(m - 1)` reduced recurrence (Section 3.2) of `arXiv:2302.05568v1`:

1. **Characteristic and reduced polynomials**:
   `ruinCharPoly m α = X^m - ∑_{k=0}^{m-1} α_k X^{m - 1 - k}` and
   `ruinReducedPoly m β = X^{m-1} - ∑_{k=1}^{m-1} β_k X^{m - 1 - k}`, their identification with
   `LinearRecurrence.charPoly`, and the exact factorization `(X - 1) * q = p`.
2. **Descartes' rule of signs (Section 3.1, Item 2)**:
   `signVariations_ruinCharPoly_eq_two` and exact count of `2` positive roots (counted with
   multiplicity) for `p`.
3. **Cauchy's theorem on roots of `q` (Section 3.1, Item 3)**:
   `q` has a unique positive root `z₂`, `z₂` is simple (in `ℝ[X]` and `ℂ[X]`), every complex root
   `z` of `q` satisfies `‖z‖ ≤ z₂`, and `‖z‖ < z₂` for `z ≠ z₂`.
4. **Hirst–Macey bound and `|z| ≤ z₂ < z₁ = 1` (Section 3.1, Item 4)**:
   Every complex root `z` of `q` satisfies `‖z‖ ≤ max 1 (∑_{k=1}^{m-1} β_k)`; when
   `∑_{k=1}^{m-1} β_k < 1`, we obtain `0 < z₂ < 1`, simplicity of `z₁ = 1`, and `‖z‖ ≤ z₂ < 1` for
   every root `z ≠ 1` of `p`.
5. **Odd-degree negative root (Section 3.1, Item 6)**:
   When `m ≥ 2` is odd and all `β_k > 0`, `q` (and hence `p`) has a strictly negative real root.
6. **Confluent and shifted Vandermonde systems, `b₁ = 0`, and conjugate symmetry (Items 1 & 5)**:
   Bijectivity of `confluentVandermonde`, unique closed-form exponential-polynomial representation
   for any solution of a complex linear recurrence with nonzero constant term, specialization to
   simple roots via `shiftedVandermonde`, vanishing of the coefficient `b₁` for `z₁ = 1` when
   `w n → 0`, and complex-conjugate root multiplicity and coefficient symmetry for real recurrences.

## Main declarations

* `Papers.arxiv_2302_05568.ruinCharPoly`, `Papers.arxiv_2302_05568.ruinReducedPoly`,
  `Papers.arxiv_2302_05568.X_sub_one_mul_ruinReducedPoly`
* `Papers.arxiv_2302_05568.signVariations_ruinCharPoly_eq_two`,
  `Papers.arxiv_2302_05568.card_pos_roots_ruinCharPoly_eq_two`
* `Papers.arxiv_2302_05568.existsUnique_pos_root_ruinReducedPoly`,
  `Papers.arxiv_2302_05568.rootMultiplicity_pos_root_ruinReducedPoly_eq_one`,
  `Papers.arxiv_2302_05568.norm_le_pos_root_of_isRoot_ruinReducedPoly`,
  `Papers.arxiv_2302_05568.norm_lt_pos_root_of_isRoot_ruinReducedPoly_ne`
* `Papers.arxiv_2302_05568.norm_le_max_one_sum_of_isRoot_ruinReducedPoly`,
  `Papers.arxiv_2302_05568.pos_root_ruinReducedPoly_mem_Ioo`,
  `Papers.arxiv_2302_05568.norm_le_pos_root_and_lt_one_of_isRoot_ruinCharPoly`,
  `Papers.arxiv_2302_05568.exists_neg_root_ruinCharPoly_of_odd`
* `Papers.arxiv_2302_05568.RootMultIdx`, `Papers.arxiv_2302_05568.confluentVandermonde`,
  `Papers.arxiv_2302_05568.confluentExpPoly`,
  `Papers.arxiv_2302_05568.bijective_confluentVandermonde_mulVec`,
  `Papers.arxiv_2302_05568.existsUnique_confluentExpPoly_of_isSolution`
* `Papers.arxiv_2302_05568.shiftedVandermonde`, `Papers.arxiv_2302_05568.det_shiftedVandermonde`,
  `Papers.arxiv_2302_05568.existsUnique_simpleExpPoly_of_isSolution`
* `Papers.arxiv_2302_05568.confluentCoeff_one_eq_zero_of_tendsto_zero`,
  `Papers.arxiv_2302_05568.confluentCoeff_star_eq_star`,
  `Papers.arxiv_2302_05568.im_confluentExpPoly_eq_zero`

## Source correspondence

* `Articulo-6.tex` (`arXiv:2302.05568v1`):
  - Section 2 (`\label{Characteristic-polynomial}`, `\label{Solution-psi(u)}`,
    `\label{system2-for-b}`, `\label{Solution-for-simple-roots}`,
    `\label{system-for-b-simple-case}`): `ruinCharPoly`, `confluentVandermonde`,
    `confluentExpPoly`, `existsUnique_confluentExpPoly_of_isSolution`, `shiftedVandermonde`,
    `existsUnique_simpleExpPoly_of_isSolution`.
  - Section 3.1, Items 1–6 (`\label{Polynomial-q}`, `\label{Upper-bound-1-for roots}`):
    `confluentCoeff_one_eq_zero_of_tendsto_zero`, `signVariations_ruinCharPoly_eq_two`,
    `card_pos_roots_ruinCharPoly_eq_two`, `ruinReducedPoly`, `X_sub_one_mul_ruinReducedPoly`,
    `existsUnique_pos_root_ruinReducedPoly`, `norm_le_pos_root_of_isRoot_ruinReducedPoly`,
    `norm_le_max_one_sum_of_isRoot_ruinReducedPoly`,
    `norm_le_pos_root_and_lt_one_of_isRoot_ruinCharPoly`, `confluentCoeff_star_eq_star`,
    `im_confluentExpPoly_eq_zero`, `exists_neg_root_ruinCharPoly_of_odd`.
-/

@[expose] public section

open Filter Finset Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2302_05568

/-! ### 1. Characteristic Polynomial `p(y)` and Reduced Polynomial `q(y)` -/

section CharAndReducedPoly

/-- Characteristic polynomial (Eq. `\label{Characteristic-polynomial}`) of order `m`:
`p(y) = y^m - ∑_{k=0}^{m-1} α_k y^{m - 1 - k}`. -/
noncomputable def ruinCharPoly (m : ℕ) (α : ℕ → ℝ) : ℝ[X] :=
  X ^ m - ∑ k ∈ Finset.range m, C (α k) * X ^ (m - 1 - k)

/-- Definitional unfolding of `ruinCharPoly`. -/
theorem ruinCharPoly_def (m : ℕ) (α : ℕ → ℝ) :
    ruinCharPoly m α = X ^ m - ∑ k ∈ Finset.range m, C (α k) * X ^ (m - 1 - k) :=
  rfl

/-- Reduced characteristic polynomial (Eq. `\label{Polynomial-q}` with summation index `k`):
`q(y) = y^{m-1} - ∑_{k=1}^{m-1} β_k y^{m - 1 - k}`. -/
noncomputable def ruinReducedPoly (m : ℕ) (β : ℕ → ℝ) : ℝ[X] :=
  X ^ (m - 1) - ∑ k ∈ Finset.Icc 1 (m - 1), C (β k) * X ^ (m - 1 - k)

/-- Definitional unfolding of `ruinReducedPoly`. -/
theorem ruinReducedPoly_def (m : ℕ) (β : ℕ → ℝ) :
    ruinReducedPoly m β =
      X ^ (m - 1) - ∑ k ∈ Finset.Icc 1 (m - 1), C (β k) * X ^ (m - 1 - k) :=
  rfl

/-- `ruinCharPoly m α` matches Mathlib's `LinearRecurrence.charPoly`. -/
theorem ruinCharPoly_eq_linearRecurrence_charPoly (m : ℕ) (α : ℕ → ℝ) :
    ruinCharPoly m α = (⟨m, fun i : Fin m ↦ α (m - 1 - i.1)⟩ : LinearRecurrence ℝ).charPoly := by
  cases m with
  | zero => simp [ruinCharPoly_def, LinearRecurrence.charPoly]
  | succ m =>
    rw [ruinCharPoly_def, LinearRecurrence.charPoly]
    dsimp only
    rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
    congr 1
    refine Finset.sum_nbij' (fun k ↦ ⟨m - k, by omega⟩) (fun i ↦ m - i.1) ?_ ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro i _; exact Finset.mem_range.mpr (by omega)
    · intro k hk; rw [Finset.mem_range] at hk; dsimp only; omega
    · intro i _; exact Fin.ext (by simp only; omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [← C_mul_X_pow_eq_monomial]
      dsimp only
      rw [show m + 1 - 1 - k = m - k by omega, show m + 1 - 1 - (m - k) = k by omega]

/-- `ruinReducedPoly m β` matches Mathlib's `LinearRecurrence.charPoly` of order `m - 1`. -/
theorem ruinReducedPoly_eq_linearRecurrence_charPoly (m : ℕ) (β : ℕ → ℝ) :
    ruinReducedPoly m β =
      (⟨m - 1, fun i : Fin (m - 1) ↦ β (m - 1 - i.1)⟩ : LinearRecurrence ℝ).charPoly := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hm0 : m - 1 = 0 := by omega
    rw [ruinReducedPoly_def, LinearRecurrence.charPoly]
    simp [hm0]
  · rw [ruinReducedPoly_def, LinearRecurrence.charPoly]
    dsimp only
    rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
    congr 1
    refine Finset.sum_nbij' (fun k ↦ ⟨m - 1 - max k 1, by omega⟩) (fun i ↦ m - 1 - i.1)
      ?_ ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro i _; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; dsimp only; omega
    · intro i _; exact Fin.ext (by simp only; omega)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [← C_mul_X_pow_eq_monomial]
      dsimp only
      rw [show max k 1 = k by omega, show m - 1 - (m - 1 - k) = k by omega]

theorem ruinCharPoly_monic (m : ℕ) (α : ℕ → ℝ) : (ruinCharPoly m α).Monic := by
  rw [ruinCharPoly_eq_linearRecurrence_charPoly]
  exact LinearRecurrence.charPoly_monic _

theorem ruinCharPoly_ne_zero (m : ℕ) (α : ℕ → ℝ) : ruinCharPoly m α ≠ 0 :=
  (ruinCharPoly_monic m α).ne_zero

theorem ruinCharPoly_natDegree (m : ℕ) (α : ℕ → ℝ) : (ruinCharPoly m α).natDegree = m := by
  rw [ruinCharPoly_eq_linearRecurrence_charPoly]
  exact Polynomial.natDegree_eq_of_degree_eq_some (LinearRecurrence.charPoly_degree_eq_order _)

theorem ruinCharPoly_coeff (m : ℕ) (α : ℕ → ℝ) (j : ℕ) :
    (ruinCharPoly m α).coeff j =
      if j < m then -α (m - 1 - j) else if j = m then 1 else 0 := by
  rw [ruinCharPoly_def, coeff_sub, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hjm : j < m
  · rw [ite_eq_left hjm, ite_eq_right hjm.ne, zero_sub, Finset.sum_eq_single (m - 1 - j)]
    · rw [ite_eq_left (by omega)]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hjm]
    have hsum0 : ∑ k ∈ Finset.range m, (if j = m - 1 - k then α k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_range] at hk; rw [ite_eq_right (by omega)]
    rw [hsum0, sub_zero]

theorem ruinCharPoly_eval (m : ℕ) (α : ℕ → ℝ) (y : ℝ) :
    (ruinCharPoly m α).eval y = y ^ m - ∑ k ∈ Finset.range m, α k * y ^ (m - 1 - k) := by
  simp [ruinCharPoly_def, eval_finsetSum]

theorem ruinCharPoly_eval_zero {m : ℕ} (hm : 1 ≤ m) (α : ℕ → ℝ) :
    (ruinCharPoly m α).eval 0 = -α (m - 1) := by
  rw [← coeff_zero_eq_eval_zero, ruinCharPoly_coeff, ite_eq_left (by omega), Nat.sub_zero]

theorem ruinCharPoly_eval_one (m : ℕ) (α : ℕ → ℝ) :
    (ruinCharPoly m α).eval 1 = 1 - ∑ k ∈ Finset.range m, α k := by
  simp [ruinCharPoly_eval]

theorem isRoot_one_ruinCharPoly {m : ℕ} {α : ℕ → ℝ} (hsum : ∑ k ∈ Finset.range m, α k = 1) :
    (ruinCharPoly m α).IsRoot 1 := by
  rw [Polynomial.IsRoot.def, ruinCharPoly_eval_one, hsum, sub_self]

theorem ruinReducedPoly_monic (m : ℕ) (β : ℕ → ℝ) : (ruinReducedPoly m β).Monic := by
  rw [ruinReducedPoly_eq_linearRecurrence_charPoly]
  exact LinearRecurrence.charPoly_monic _

theorem ruinReducedPoly_ne_zero (m : ℕ) (β : ℕ → ℝ) : ruinReducedPoly m β ≠ 0 :=
  (ruinReducedPoly_monic m β).ne_zero

theorem ruinReducedPoly_natDegree (m : ℕ) (β : ℕ → ℝ) :
    (ruinReducedPoly m β).natDegree = m - 1 := by
  rw [ruinReducedPoly_eq_linearRecurrence_charPoly]
  exact Polynomial.natDegree_eq_of_degree_eq_some (LinearRecurrence.charPoly_degree_eq_order _)

theorem ruinReducedPoly_coeff (m : ℕ) (β : ℕ → ℝ) (j : ℕ) :
    (ruinReducedPoly m β).coeff j =
      if j < m - 1 then -β (m - 1 - j) else if j = m - 1 then 1 else 0 := by
  rw [ruinReducedPoly_def, coeff_sub, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hjm : j < m - 1
  · rw [ite_eq_left hjm, ite_eq_right hjm.ne, zero_sub, Finset.sum_eq_single (m - 1 - j)]
    · rw [ite_eq_left (by omega)]
    · intro k hk hne
      simp only [Finset.mem_Icc] at hk
      rw [ite_eq_right (by omega)]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  · rw [ite_eq_right hjm]
    have hsum0 : ∑ k ∈ Finset.Icc 1 (m - 1), (if j = m - 1 - k then β k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        rw [ite_eq_right (by omega)]
    rw [hsum0, sub_zero]

theorem ruinReducedPoly_eval (m : ℕ) (β : ℕ → ℝ) (y : ℝ) :
    (ruinReducedPoly m β).eval y =
      y ^ (m - 1) - ∑ k ∈ Finset.Icc 1 (m - 1), β k * y ^ (m - 1 - k) := by
  simp [ruinReducedPoly_def, eval_finsetSum]

theorem ruinReducedPoly_eval_zero {m : ℕ} (hm : 2 ≤ m) (β : ℕ → ℝ) :
    (ruinReducedPoly m β).eval 0 = -β (m - 1) := by
  rw [← coeff_zero_eq_eval_zero, ruinReducedPoly_coeff, ite_eq_left (by omega), Nat.sub_zero]

theorem ruinReducedPoly_eval_one (m : ℕ) (β : ℕ → ℝ) :
    (ruinReducedPoly m β).eval 1 = 1 - ∑ k ∈ Finset.Icc 1 (m - 1), β k := by
  simp [ruinReducedPoly_eval]

/-- Factorization `p(y) = (y - 1) q(y)` (Section 3.1, Item 3 and Section 3.2). -/
theorem X_sub_one_mul_ruinReducedPoly {m : ℕ} (hm : 2 ≤ m) {α β : ℕ → ℝ}
    (h0 : α 0 = 1 + β 1)
    (hmid : ∀ k, 1 ≤ k → k < m - 1 → α k = β (k + 1) - β k)
    (hlast : α (m - 1) = -β (m - 1)) :
    (X - 1) * ruinReducedPoly m β = ruinCharPoly m α := by
  ext j
  rw [sub_mul, one_mul, coeff_sub, ruinCharPoly_coeff]
  cases j with
  | zero =>
    rw [coeff_X_mul_zero, zero_sub, ruinReducedPoly_coeff,
      ite_eq_left (by omega : 0 < m - 1), Nat.sub_zero, ite_eq_left (by omega : 0 < m), hlast]
  | succ j =>
    rw [coeff_X_mul, ruinReducedPoly_coeff, ruinReducedPoly_coeff]
    by_cases hj1 : j + 1 < m - 1
    · have hj : j < m - 1 := by omega
      have hjm : j + 1 < m := by omega
      rw [ite_eq_left hj, ite_eq_left hj1, ite_eq_left hjm]
      have hk := hmid (m - 1 - (j + 1)) (by omega) (by omega)
      rw [show m - 1 - (j + 1) + 1 = m - 1 - j by omega] at hk
      linarith
    · by_cases hj2 : j + 1 = m - 1
      · have hj : j < m - 1 := by omega
        have hjm : j + 1 < m := by omega
        rw [ite_eq_left hj, ite_eq_right hj1, ite_eq_left hj2, ite_eq_left hjm]
        have heq1 : m - 1 - (j + 1) = 0 := by omega
        have heq2 : m - 1 - j = 1 := by omega
        rw [heq1, heq2, h0]
        ring
      · by_cases hj3 : j + 1 = m
        · have hj : j = m - 1 := by omega
          have hnot1 : ¬ j < m - 1 := by omega
          have hnot2 : ¬ j + 1 < m := by omega
          rw [ite_eq_right hnot1, ite_eq_left hj, ite_eq_right hj1, ite_eq_right hj2,
            ite_eq_right hnot2, ite_eq_left hj3]
          ring
        · have hnot1 : ¬ j < m - 1 := by omega
          have hnot1' : j ≠ m - 1 := by omega
          have hnot2 : ¬ j + 1 < m := by omega
          rw [ite_eq_right hnot1, ite_eq_right hnot1', ite_eq_right hj1, ite_eq_right hj2,
            ite_eq_right hnot2, ite_eq_right hj3]
          ring

end CharAndReducedPoly

/-! ### 2. Descartes' Rule of Signs, Cauchy's Root Theorem, Hirst–Macey Bound, Odd-Degree Root -/

section RootLocation

private lemma list_signVariations_pos_of_nonneg (l : List ℝ) {a : ℝ}
    (ha : 0 < a) (hl_nn : ∀ x ∈ l, 0 ≤ x) :
    (a :: l).signVariations = 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    have hx : 0 ≤ x := hl_nn x (by simp)
    have hl' : ∀ y ∈ l, 0 ≤ y := fun y hy ↦ hl_nn y (by simp [hy])
    rcases hx.eq_or_lt with rfl | hx_pos
    · simpa using (List.signVariations_cons_replicate_zero_append a 1 l).trans (ih ha hl')
    · rw [List.signVariations_cons_cons_of_ne_zero l ha.ne' hx_pos.ne', ih hx_pos hl',
        sign_pos ha, sign_pos hx_pos, ite_eq_left rfl]

private lemma list_signVariations_neg_of_nonpos (l : List ℝ) {b : ℝ}
    (hb : b < 0) (hl_np : ∀ x ∈ l, x ≤ 0) :
    (b :: l).signVariations = 0 := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    have hx : x ≤ 0 := hl_np x (by simp)
    have hl' : ∀ y ∈ l, y ≤ 0 := fun y hy ↦ hl_np y (by simp [hy])
    rcases hx.eq_or_lt with rfl | hx_neg
    · simpa using (List.signVariations_cons_replicate_zero_append b 1 l).trans (ih hb hl')
    · rw [List.signVariations_cons_cons_of_ne_zero l hb.ne hx_neg.ne, ih hx_neg hl',
        sign_neg hb, sign_neg hx_neg, ite_eq_left rfl]

private lemma list_signVariations_of_pos_nonpos (l : List ℝ) (a : ℝ)
    (ha : 0 < a) (hl_np : ∀ x ∈ l, x ≤ 0) (hl_neg : ∃ x ∈ l, x < 0) :
    (a :: l).signVariations = 1 := by
  induction l with
  | nil => rcases hl_neg with ⟨_, h, _⟩; simp at h
  | cons x l ih =>
    have hx : x ≤ 0 := hl_np x (by simp)
    have hl' : ∀ y ∈ l, y ≤ 0 := fun y hy ↦ hl_np y (by simp [hy])
    rcases hx.eq_or_lt with rfl | hx_neg
    · have hl_neg' : ∃ y ∈ l, y < 0 := by
        rcases hl_neg with ⟨y, hy, hyneg⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact absurd hyneg (lt_irrefl 0)
        · exact ⟨y, hy, hyneg⟩
      simpa using (List.signVariations_cons_replicate_zero_append a 1 l).trans (ih hl' hl_neg')
    · rw [List.signVariations_cons_cons_of_ne_zero l ha.ne' hx_neg.ne,
        list_signVariations_neg_of_nonpos l hx_neg hl', sign_pos ha, sign_neg hx_neg,
        ite_eq_right (by decide)]

private lemma list_signVariations_of_pos_neg_nonneg (l : List ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : b < 0) (hl_nn : ∀ x ∈ l, 0 ≤ x) (hl_pos : ∃ x ∈ l, 0 < x) :
    (a :: b :: l).signVariations = 2 := by
  have hb_l : (b :: l).signVariations = 1 := by
    induction l with
    | nil => rcases hl_pos with ⟨_, h, _⟩; simp at h
    | cons x l ih =>
      have hx : 0 ≤ x := hl_nn x (by simp)
      have hl' : ∀ y ∈ l, 0 ≤ y := fun y hy ↦ hl_nn y (by simp [hy])
      rcases hx.eq_or_lt with rfl | hx_pos
      · have hl_pos' : ∃ y ∈ l, 0 < y := by
          rcases hl_pos with ⟨y, hy, hypos⟩
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact absurd hypos (lt_irrefl 0)
          · exact ⟨y, hy, hypos⟩
        simpa using (List.signVariations_cons_replicate_zero_append b 1 l).trans (ih hl' hl_pos')
      · rw [List.signVariations_cons_cons_of_ne_zero l hb.ne hx_pos.ne',
          list_signVariations_pos_of_nonneg l hx_pos hl', sign_neg hb, sign_pos hx_pos,
          ite_eq_right (by decide)]
  rw [List.signVariations_cons_cons_of_ne_zero l ha.ne' hb.ne, hb_l,
    sign_pos ha, sign_neg hb, ite_eq_right (by decide)]

private lemma two_le_countP_pos_of_mem {m : Multiset ℝ} {a b : ℝ}
    (ha : a ∈ m) (hb : b ∈ m) (hab : a ≠ b) (hpa : 0 < a) (hpb : 0 < b) :
    2 ≤ m.countP (0 < ·) := by
  have hsub : (a ::ₘ ({b} : Multiset ℝ)) ≤ m := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_cons, Multiset.count_singleton]
    by_cases hxa : x = a
    · subst hxa
      rw [ite_eq_left rfl, ite_eq_right hab]
      exact Multiset.count_pos.mpr ha
    · by_cases hxb : x = b
      · subst hxb
        rw [ite_eq_right hxa, ite_eq_left rfl]
        exact Multiset.count_pos.mpr hb
      · rw [ite_eq_right hxa, ite_eq_right hxb]
        exact Nat.zero_le _
  have hcp := Multiset.countP_le_of_le (p := fun x : ℝ ↦ decide (0 < x)) hsub
  change Multiset.countP (fun x : ℝ ↦ decide (0 < x)) (a ::ₘ b ::ₘ 0) ≤ _ at hcp
  rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero,
    ite_eq_left (by simpa using hpb), ite_eq_left (by simpa using hpa)] at hcp
  exact hcp

private lemma rootMultiplicity_eq_one_of_isRoot_of_deriv_ne {K : Type*} [Field K]
    {p : K[X]} (hp : p ≠ 0) {x : K} (hx : p.IsRoot x) (hdx : p.derivative.eval x ≠ 0) :
    p.rootMultiplicity x = 1 := by
  have hpos : 0 < p.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hp).mpr hx
  have hle : p.rootMultiplicity x ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h2 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mp hgt
    exact hdx h2.2.eq_zero
  omega

/-- Section 3.1, Item 2: The coefficient sequence of `ruinCharPoly m α` has exactly `2` sign
changes when `m ≥ 2`, `α 0 > 0`, `α k ≤ 0` for `1 ≤ k < m`, and `α (m - 1) < 0`. -/
theorem signVariations_ruinCharPoly_eq_two {m : ℕ} (hm : 2 ≤ m) {α : ℕ → ℝ}
    (hα0 : 0 < α 0) (hα_le : ∀ k, 1 ≤ k → k < m → α k ≤ 0) (hα_last : α (m - 1) < 0) :
    (ruinCharPoly m α).signVariations = 2 := by
  let p := ruinCharPoly m α
  have hp_ne : p ≠ 0 := ruinCharPoly_ne_zero m α
  have hp_deg : p.natDegree = m := ruinCharPoly_natDegree m α
  have hcl : p.coeffList = (List.range (m + 1)).reverse.map p.coeff := by
    rw [Polynomial.coeffList_of_ne_zero hp_ne, hp_deg]
  have hrange : (List.range (m + 1)).reverse = m :: (m - 1) :: (List.range (m - 1)).reverse := by
    have h1 : m + 1 = (m - 1) + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.reverse_append, List.reverse_append]
    simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [Polynomial.signVariations, hcl, hrange, List.map_cons, List.map_cons]
  have hc_top : p.coeff m = 1 := by simp [p, ruinCharPoly_coeff]
  have hc_next : p.coeff (m - 1) = -α 0 := by
    simp [p, ruinCharPoly_coeff, (by omega : m - 1 < m)]
  rw [hc_top, hc_next]
  refine list_signVariations_of_pos_neg_nonneg _ 1 (-α 0) one_pos (neg_lt_zero.mpr hα0) ?_ ?_
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_reverse, List.mem_range] at hj
    rw [ruinCharPoly_coeff, ite_eq_left (by omega)]
    exact neg_nonneg.mpr (hα_le (m - 1 - j) (by omega) (by omega))
  · refine ⟨p.coeff 0, List.mem_map.mpr ⟨0, ?_, rfl⟩, ?_⟩
    · rw [List.mem_reverse, List.mem_range]; omega
    · rw [ruinCharPoly_coeff, ite_eq_left (by omega), Nat.sub_zero]
      exact neg_pos.mpr hα_last

/-- By Descartes' rule of signs (`Polynomial.roots_countP_pos_le_signVariations`), `ruinCharPoly`
has at most `2` positive real roots (counted with multiplicity). -/
theorem countP_pos_roots_ruinCharPoly_le_two {m : ℕ} (hm : 2 ≤ m) {α : ℕ → ℝ}
    (hα0 : 0 < α 0) (hα_le : ∀ k, 1 ≤ k → k < m → α k ≤ 0) (hα_last : α (m - 1) < 0) :
    (ruinCharPoly m α).roots.countP (0 < ·) ≤ 2 := by
  calc (ruinCharPoly m α).roots.countP (0 < ·)
      ≤ (ruinCharPoly m α).signVariations := Polynomial.roots_countP_pos_le_signVariations _
    _ = 2 := signVariations_ruinCharPoly_eq_two hm hα0 hα_le hα_last

/-- `ruinReducedPoly m β` has exactly `1` sign variation when `m ≥ 2`, `β k ≥ 0`, and some
`β k > 0`. -/
theorem signVariations_ruinReducedPoly_eq_one {m : ℕ} (hm : 2 ≤ m) {β : ℕ → ℝ}
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k) :
    (ruinReducedPoly m β).signVariations = 1 := by
  let q := ruinReducedPoly m β
  have hq_ne : q ≠ 0 := ruinReducedPoly_ne_zero m β
  have hq_deg : q.natDegree = m - 1 := ruinReducedPoly_natDegree m β
  have hcl : q.coeffList = (List.range ((m - 1) + 1)).reverse.map q.coeff := by
    rw [Polynomial.coeffList_of_ne_zero hq_ne, hq_deg]
  have hrange : (List.range ((m - 1) + 1)).reverse = (m - 1) :: (List.range (m - 1)).reverse := by
    rw [List.range_succ, List.reverse_append]; simp
  rw [Polynomial.signVariations, hcl, hrange, List.map_cons]
  have hc_top : q.coeff (m - 1) = 1 := by simp [q, ruinReducedPoly_coeff]
  rw [hc_top]
  refine list_signVariations_of_pos_nonpos _ 1 one_pos ?_ ?_
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_reverse, List.mem_range] at hj
    rw [ruinReducedPoly_coeff, ite_eq_left hj]
    exact neg_nonpos.mpr (hβ_nn (m - 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · rcases hβ_pos with ⟨k, hk, hkpos⟩
    simp only [Finset.mem_Icc] at hk
    refine ⟨q.coeff (m - 1 - k), List.mem_map.mpr ⟨m - 1 - k, ?_, rfl⟩, ?_⟩
    · rw [List.mem_reverse, List.mem_range]; omega
    · rw [ruinReducedPoly_coeff, ite_eq_left (by omega), show m - 1 - (m - 1 - k) = k by omega]
      exact neg_lt_zero.mpr hkpos

/-- Section 3.1, Item 3 (Cauchy's theorem, existence and uniqueness of positive root):
when `m ≥ 2`, `β k ≥ 0` on `1 ≤ k ≤ m - 1`, and some `β k > 0`, `ruinReducedPoly m β` has a unique
positive real root `z₂ > 0`. -/
theorem existsUnique_pos_root_ruinReducedPoly {m : ℕ} (hm : 2 ≤ m) {β : ℕ → ℝ}
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k) :
    ∃! z : ℝ, 0 < z ∧ (ruinReducedPoly m β).IsRoot z := by
  let q := ruinReducedPoly m β
  have hle1 : q.roots.countP (0 < ·) ≤ 1 := by
    calc q.roots.countP (0 < ·)
        ≤ q.signVariations := Polynomial.roots_countP_pos_le_signVariations q
      _ = 1 := signVariations_ruinReducedPoly_eq_one hm hβ_nn hβ_pos
  rcases hβ_pos with ⟨k₀, hk₀, hβk₀⟩
  simp only [Finset.mem_Icc] at hk₀
  let S : ℝ := ∑ k ∈ Finset.Icc 1 (m - 1), β k
  let x₀ : ℝ := min 1 (min (β k₀ / 2) (1 / 2))
  have hx₀_pos : 0 < x₀ := lt_min one_pos (lt_min (half_pos hβk₀) (by norm_num))
  have hx₀_le1 : x₀ ≤ 1 := min_le_left _ _
  have hx₀_lt : x₀ < β k₀ := by
    have : x₀ ≤ β k₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hq_neg : q.eval x₀ < 0 := by
    rw [ruinReducedPoly_eval]
    have hterm : β k₀ * x₀ ^ (m - 1 - k₀) ≤ ∑ k ∈ Finset.Icc 1 (m - 1), β k * x₀ ^ (m - 1 - k) :=
      Finset.single_le_sum (fun k hk ↦ mul_nonneg (hβ_nn k hk) (pow_nonneg hx₀_pos.le _))
        (Finset.mem_Icc.mpr hk₀)
    have hpow : x₀ ^ (m - 1) = x₀ ^ k₀ * x₀ ^ (m - 1 - k₀) := by
      rw [← pow_add, Nat.add_sub_cancel' hk₀.2]
    have hx₀_pow_le : x₀ ^ k₀ ≤ x₀ := by
      have h1 : x₀ ^ k₀ ≤ x₀ ^ 1 := pow_le_pow_of_le_one hx₀_pos.le hx₀_le1 hk₀.1
      simpa using h1
    have hlt_mul : x₀ ^ k₀ * x₀ ^ (m - 1 - k₀) < β k₀ * x₀ ^ (m - 1 - k₀) :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt hx₀_pow_le hx₀_lt) (pow_pos hx₀_pos _)
    linarith
  let R : ℝ := max 1 (S + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have hq_pos : 0 < q.eval R := by
    rw [ruinReducedPoly_eval]
    have hsum_le : ∑ k ∈ Finset.Icc 1 (m - 1), β k * R ^ (m - 1 - k) ≤ S * R ^ (m - 2) := by
      calc ∑ k ∈ Finset.Icc 1 (m - 1), β k * R ^ (m - 1 - k)
          ≤ ∑ k ∈ Finset.Icc 1 (m - 1), β k * R ^ (m - 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_Icc] at hk
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hR_ge1 (by omega : m - 1 - k ≤ m - 2))
              (hβ_nn k (Finset.mem_Icc.mpr hk))
        _ = S * R ^ (m - 2) := by rw [← Finset.sum_mul]
    have hR_pow : R ^ (m - 1) = R * R ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hSR : S < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlt : S * R ^ (m - 2) < R * R ^ (m - 2) :=
      mul_lt_mul_of_pos_right hSR (pow_pos hR_pos _)
    linarith
  have hxR : x₀ ≤ R := hx₀_le1.trans hR_ge1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (q.eval x₀) (q.eval R) := ⟨hq_neg.le, hq_pos.le⟩
  obtain ⟨z₂, hz₂_mem, hz₂_root⟩ :=
    intermediate_value_Icc hxR q.continuous.continuousOn h0_mem
  have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hx₀_pos hz₂_mem.1
  refine ⟨z₂, ⟨hz₂_pos, hz₂_root⟩, fun z ⟨hz_pos, hz_root⟩ ↦ ?_⟩
  by_contra hne
  have hmem1 : z ∈ q.roots := (Polynomial.mem_roots (ruinReducedPoly_ne_zero m β)).mpr hz_root
  have hmem2 : z₂ ∈ q.roots := (Polynomial.mem_roots (ruinReducedPoly_ne_zero m β)).mpr hz₂_root
  have hcard : 2 ≤ q.roots.countP (0 < ·) :=
    two_le_countP_pos_of_mem hmem1 hmem2 hne hz_pos hz₂_pos
  omega

/-- Derivative positivity `q'(z₂) > 0` at any positive root `z₂` of `ruinReducedPoly m β`. -/
theorem derivative_ruinReducedPoly_eval_pos {m : ℕ} (hm : 2 ≤ m) {β : ℕ → ℝ}
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂) (hz₂_root : (ruinReducedPoly m β).IsRoot z₂) :
    0 < (ruinReducedPoly m β).derivative.eval z₂ := by
  have hderiv :
      (ruinReducedPoly m β).derivative =
        C ((m - 1 : ℕ) : ℝ) * X ^ (m - 2) -
          ∑ k ∈ Finset.Icc 1 (m - 1),
            C (β k) * (C ((m - 1 - k : ℕ) : ℝ) * X ^ (m - 1 - k - 1)) := by
    rw [ruinReducedPoly_def, derivative_sub, derivative_X_pow, map_sum,
      show m - 1 - 1 = m - 2 by omega]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [derivative_C_mul, derivative_X_pow]
  have hmul : z₂ * (ruinReducedPoly m β).derivative.eval z₂ =
      ((m - 1 : ℕ) : ℝ) * (ruinReducedPoly m β).eval z₂ +
        ∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) * β k * z₂ ^ (m - 1 - k) := by
    rw [hderiv, ruinReducedPoly_eval]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
    have hlead : z₂ * (((m - 1 : ℕ) : ℝ) * z₂ ^ (m - 2)) = ((m - 1 : ℕ) : ℝ) * z₂ ^ (m - 1) := by
      calc z₂ * (((m - 1 : ℕ) : ℝ) * z₂ ^ (m - 2))
          = ((m - 1 : ℕ) : ℝ) * (z₂ * z₂ ^ (m - 2)) := by ring
        _ = ((m - 1 : ℕ) : ℝ) * z₂ ^ (m - 1) := by
            rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hsum :
        z₂ * ∑ k ∈ Finset.Icc 1 (m - 1), β k * (((m - 1 - k : ℕ) : ℝ) * z₂ ^ (m - 1 - k - 1)) =
          ∑ k ∈ Finset.Icc 1 (m - 1), (((m - 1 : ℕ) : ℝ) - (k : ℝ)) * β k * z₂ ^ (m - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      by_cases hkeq : k = m - 1
      · subst hkeq; simp
      · have hcast : ((m - 1 - k : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub hk.2]
        have hpow : z₂ * z₂ ^ (m - 1 - k - 1) = z₂ ^ (m - 1 - k) := by
          rw [← pow_succ', show m - 1 - k - 1 + 1 = m - 1 - k by omega]
        rw [hcast]
        calc z₂ * (β k * ((((m - 1 : ℕ) : ℝ) - (k : ℝ)) * z₂ ^ (m - 1 - k - 1)))
            = (((m - 1 : ℕ) : ℝ) - (k : ℝ)) * β k * (z₂ * z₂ ^ (m - 1 - k - 1)) := by ring
          _ = (((m - 1 : ℕ) : ℝ) - (k : ℝ)) * β k * z₂ ^ (m - 1 - k) := by rw [hpow]
    rw [mul_sub, hlead, hsum, mul_sub, Finset.mul_sum]
    have hcancel :
        ∑ k ∈ Finset.Icc 1 (m - 1), (((m - 1 : ℕ) : ℝ) - (k : ℝ)) * β k * z₂ ^ (m - 1 - k) =
          ∑ k ∈ Finset.Icc 1 (m - 1),
            (((m - 1 : ℕ) : ℝ) * (β k * z₂ ^ (m - 1 - k)) - (k : ℝ) * β k * z₂ ^ (m - 1 - k)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcancel, Finset.sum_sub_distrib]
    ring
  rw [hz₂_root.eq_zero, mul_zero, zero_add] at hmul
  rcases hβ_pos with ⟨k₀, hk₀, hβk₀⟩
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) * β k * z₂ ^ (m - 1 - k) := by
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hk₀).1; omega : 0 < k₀)
    have hterm : 0 < (k₀ : ℝ) * β k₀ * z₂ ^ (m - 1 - k₀) :=
      mul_pos (mul_pos hk₀_pos hβk₀) (pow_pos hz₂_pos _)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun k hk ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hβ_nn k hk))
        (pow_nonneg hz₂_pos.le _))
      hk₀)
  nlinarith

/-- Simplicity of the positive root `z₂` of `ruinReducedPoly m β` in `ℝ[X]`. -/
theorem rootMultiplicity_pos_root_ruinReducedPoly_eq_one {m : ℕ} (hm : 2 ≤ m) {β : ℕ → ℝ}
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂) (hz₂_root : (ruinReducedPoly m β).IsRoot z₂) :
    (ruinReducedPoly m β).rootMultiplicity z₂ = 1 :=
  rootMultiplicity_eq_one_of_isRoot_of_deriv_ne (ruinReducedPoly_ne_zero m β) hz₂_root
    (derivative_ruinReducedPoly_eval_pos hm hβ_nn hβ_pos hz₂_pos hz₂_root).ne'

private lemma ruinReducedPoly_map_ofReal_ne_zero (m : ℕ) (β : ℕ → ℝ) :
    (ruinReducedPoly m β).map Complex.ofRealHom ≠ 0 := by
  intro h0
  have := congrArg Polynomial.leadingCoeff h0
  rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective,
    (ruinReducedPoly_monic m β).leadingCoeff] at this
  simp at this

/-- Simplicity of `(z₂ : ℂ)` as a root of `(ruinReducedPoly m β).map Complex.ofRealHom`. -/
theorem rootMultiplicity_pos_root_map_ruinReducedPoly_eq_one {m : ℕ} (hm : 2 ≤ m) {β : ℕ → ℝ}
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂) (hz₂_root : (ruinReducedPoly m β).IsRoot z₂) :
    ((ruinReducedPoly m β).map Complex.ofRealHom).rootMultiplicity (z₂ : ℂ) = 1 := by
  refine rootMultiplicity_eq_one_of_isRoot_of_deriv_ne
    (ruinReducedPoly_map_ofReal_ne_zero m β) ?_ ?_
  · rw [Polynomial.IsRoot.def, show (z₂ : ℂ) = Complex.ofRealHom z₂ from rfl,
      Polynomial.eval_map_apply, hz₂_root.eq_zero, map_zero]
  · rw [Polynomial.derivative_map, show (z₂ : ℂ) = Complex.ofRealHom z₂ from rfl,
      Polynomial.eval_map_apply]
    exact Complex.ofReal_ne_zero.mpr
      (derivative_ruinReducedPoly_eval_pos hm hβ_nn hβ_pos hz₂_pos hz₂_root).ne'

/-- Evaluation of `(ruinReducedPoly m β).map Complex.ofRealHom` at `z : ℂ`. -/
theorem eval_map_ofReal_ruinReducedPoly (m : ℕ) (β : ℕ → ℝ) (z : ℂ) :
    ((ruinReducedPoly m β).map Complex.ofRealHom).eval z =
      z ^ (m - 1) - ∑ k ∈ Finset.Icc 1 (m - 1), (β k : ℂ) * z ^ (m - 1 - k) := by
  rw [ruinReducedPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, eval_sub, eval_pow, eval_X, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Section 3.1, Item 3 (Cauchy's theorem, modulus bound): every complex root `z` of
`ruinReducedPoly m β` satisfies `‖z‖ ≤ z₂`, where `z₂` is its unique positive root. -/
theorem norm_le_pos_root_of_isRoot_ruinReducedPoly {m : ℕ} {β : ℕ → ℝ}
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂) (hz₂_root : (ruinReducedPoly m β).IsRoot z₂)
    {z : ℂ} (hz : ((ruinReducedPoly m β).map Complex.ofRealHom).IsRoot z) :
    ‖z‖ ≤ z₂ := by
  by_contra hgt
  push Not at hgt
  have hznorm_pos : 0 < ‖z‖ := lt_trans hz₂_pos hgt
  have heq : z ^ (m - 1) = ∑ k ∈ Finset.Icc 1 (m - 1), (β k : ℂ) * z ^ (m - 1 - k) := by
    have h0 := hz.eq_zero
    rw [eval_map_ofReal_ruinReducedPoly] at h0
    exact sub_eq_zero.mp h0
  have htri : ‖z‖ ^ (m - 1) ≤ ∑ k ∈ Finset.Icc 1 (m - 1), β k * ‖z‖ ^ (m - 1 - k) := by
    calc ‖z‖ ^ (m - 1) = ‖z ^ (m - 1)‖ := (norm_pow z (m - 1)).symm
      _ = ‖∑ k ∈ Finset.Icc 1 (m - 1), (β k : ℂ) * z ^ (m - 1 - k)‖ := by rw [heq]
      _ ≤ ∑ k ∈ Finset.Icc 1 (m - 1), ‖(β k : ℂ) * z ^ (m - 1 - k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Icc 1 (m - 1), β k * ‖z‖ ^ (m - 1 - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ_nn k hk), norm_pow]
  have h1 : 1 ≤ ∑ k ∈ Finset.Icc 1 (m - 1), β k / ‖z‖ ^ k := by
    have hdiv := div_le_div_of_nonneg_right htri (pow_pos hznorm_pos (m - 1)).le
    rw [div_self (pow_pos hznorm_pos (m - 1)).ne', Finset.sum_div] at hdiv
    refine hdiv.trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    have hpow : ‖z‖ ^ (m - 1) = ‖z‖ ^ (m - 1 - k) * ‖z‖ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk.2]
    have hne1 : ‖z‖ ^ (m - 1 - k) ≠ 0 := (pow_pos hznorm_pos _).ne'
    have hne2 : ‖z‖ ^ k ≠ 0 := (pow_pos hznorm_pos _).ne'
    rw [hpow]
    field_simp
  have h2 : ∑ k ∈ Finset.Icc 1 (m - 1), β k / z₂ ^ k = 1 := by
    have hz₂_eq : z₂ ^ (m - 1) = ∑ k ∈ Finset.Icc 1 (m - 1), β k * z₂ ^ (m - 1 - k) := by
      have h0 := hz₂_root.eq_zero
      rw [ruinReducedPoly_eval] at h0
      exact sub_eq_zero.mp h0
    have hdiv := congrArg (· / z₂ ^ (m - 1)) hz₂_eq
    rw [div_self (pow_pos hz₂_pos (m - 1)).ne', Finset.sum_div] at hdiv
    rw [hdiv]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hpow : z₂ ^ (m - 1) = z₂ ^ (m - 1 - k) * z₂ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk.2]
    have hne1 : z₂ ^ (m - 1 - k) ≠ 0 := (pow_pos hz₂_pos _).ne'
    have hne2 : z₂ ^ k ≠ 0 := (pow_pos hz₂_pos _).ne'
    rw [hpow]
    field_simp
  rcases hβ_pos with ⟨k₀, hk₀, hβk₀⟩
  have hstrict : ∑ k ∈ Finset.Icc 1 (m - 1), β k / ‖z‖ ^ k <
      ∑ k ∈ Finset.Icc 1 (m - 1), β k / z₂ ^ k := by
    refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
    · simp only [Finset.mem_Icc] at hk
      exact div_le_div_of_nonneg_left (hβ_nn k (Finset.mem_Icc.mpr hk))
        (pow_pos hz₂_pos k) (pow_le_pow_left₀ hz₂_pos.le hgt.le k)
    · simp only [Finset.mem_Icc] at hk₀
      exact div_lt_div_of_pos_left hβk₀ (pow_pos hz₂_pos k₀)
        (pow_lt_pow_left₀ hgt hz₂_pos.le (by omega))
  linarith

/-- Strict Cauchy dominance when all `β_k > 0`: every complex root `z ≠ z₂` of `ruinReducedPoly m β`
satisfies `‖z‖ < z₂`. -/
theorem norm_lt_pos_root_of_isRoot_ruinReducedPoly_ne {m : ℕ} (hm : 2 ≤ m) {β : ℕ → ℝ}
    (hβ_pos : ∀ k ∈ Finset.Icc 1 (m - 1), 0 < β k)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂) (hz₂_root : (ruinReducedPoly m β).IsRoot z₂)
    {z : ℂ} (hz : ((ruinReducedPoly m β).map Complex.ofRealHom).IsRoot z) (hne : z ≠ (z₂ : ℂ)) :
    ‖z‖ < z₂ := by
  have hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k := fun k hk ↦ (hβ_pos k hk).le
  have hβ_ex : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩,
      hβ_pos 1 (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)⟩
  have hle := norm_le_pos_root_of_isRoot_ruinReducedPoly hβ_nn hβ_ex hz₂_pos hz₂_root hz
  refine lt_of_le_of_ne hle fun heq_norm ↦ ?_
  have hz_ne0 : z ≠ 0 := by
    intro h0; subst h0; simp at heq_norm; linarith
  have hz_eq : z ^ (m - 1) = ∑ k ∈ Finset.Icc 1 (m - 1), (β k : ℂ) * z ^ (m - 1 - k) := by
    have h0 := hz.eq_zero
    rw [eval_map_ofReal_ruinReducedPoly] at h0
    exact sub_eq_zero.mp h0
  have h1c : (1 : ℂ) = ∑ k ∈ Finset.Icc 1 (m - 1), (β k : ℂ) * (z⁻¹) ^ k := by
    have hdiv := congrArg (· / z ^ (m - 1)) hz_eq
    rw [div_self (pow_ne_zero (m - 1) hz_ne0), Finset.sum_div] at hdiv
    rw [hdiv]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hpow : z ^ (m - 1) = z ^ (m - 1 - k) * z ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk.2]
    have hz_k : z ^ k ≠ 0 := pow_ne_zero k hz_ne0
    have hz_mk : z ^ (m - 1 - k) ≠ 0 := pow_ne_zero _ hz_ne0
    rw [hpow, inv_pow]
    field_simp
  have hre : (1 : ℝ) = ∑ k ∈ Finset.Icc 1 (m - 1), β k * ((z⁻¹) ^ k).re := by
    simpa using congrArg Complex.re h1c
  have hnorm_sum : ∑ k ∈ Finset.Icc 1 (m - 1), β k * ‖(z⁻¹) ^ k‖ = 1 := by
    have hz₂_eq : z₂ ^ (m - 1) = ∑ k ∈ Finset.Icc 1 (m - 1), β k * z₂ ^ (m - 1 - k) := by
      have h0 := hz₂_root.eq_zero
      rw [ruinReducedPoly_eval] at h0
      exact sub_eq_zero.mp h0
    have hdiv := congrArg (· / z₂ ^ (m - 1)) hz₂_eq
    rw [div_self (pow_pos hz₂_pos (m - 1)).ne', Finset.sum_div] at hdiv
    rw [hdiv]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hpow : z₂ ^ (m - 1) = z₂ ^ (m - 1 - k) * z₂ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk.2]
    have h1 : z₂ ^ (m - 1 - k) ≠ 0 := (pow_pos hz₂_pos _).ne'
    have h2 : z₂ ^ k ≠ 0 := (pow_pos hz₂_pos _).ne'
    rw [hpow, norm_pow, norm_inv, heq_norm, inv_pow]
    field_simp
  have hre_le : ∀ k ∈ Finset.Icc 1 (m - 1), β k * ((z⁻¹) ^ k).re ≤ β k * ‖(z⁻¹) ^ k‖ := fun k hk ↦
    mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hβ_pos k hk).le
  have h1mem : 1 ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have heq1 : β 1 * ((z⁻¹) ^ 1).re = β 1 * ‖(z⁻¹) ^ 1‖ := by
    by_contra hne1
    have hlt1 : β 1 * ((z⁻¹) ^ 1).re < β 1 * ‖(z⁻¹) ^ 1‖ :=
      lt_of_le_of_ne (hre_le 1 h1mem) hne1
    have hsum_lt : ∑ k ∈ Finset.Icc 1 (m - 1), β k * ((z⁻¹) ^ k).re <
        ∑ k ∈ Finset.Icc 1 (m - 1), β k * ‖(z⁻¹) ^ k‖ :=
      Finset.sum_lt_sum hre_le ⟨1, h1mem, hlt1⟩
    linarith
  rw [pow_one] at heq1
  have hre_inv : (z⁻¹).re = ‖z⁻¹‖ := mul_left_cancel₀ (hβ_pos 1 h1mem).ne' heq1
  have him_inv : (z⁻¹).im = 0 := by
    have hsq : ‖z⁻¹‖ ^ 2 = (z⁻¹).re ^ 2 + (z⁻¹).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre_inv] at hsq
    nlinarith
  have hzinv_eq : z⁻¹ = (z₂⁻¹ : ℂ) := by
    apply Complex.ext
    · rw [hre_inv, norm_inv, heq_norm]; simp
    · rw [him_inv]; simp
  have hz_eq_z₂ : z = (z₂ : ℂ) := by
    have := congrArg Inv.inv hzinv_eq
    simpa using this
  exact hne hz_eq_z₂

/-- Section 3.1, Item 4 (Hirst–Macey bound, Eq. `\label{Upper-bound-1-for roots}`):
every complex root `z` of `ruinReducedPoly m β` (with `β k ≥ 0`) satisfies
`‖z‖ ≤ max 1 (∑_{k=1}^{m-1} β_k)`. -/
theorem norm_le_max_one_sum_of_isRoot_ruinReducedPoly {m : ℕ} (hm : 2 ≤ m) {β : ℕ → ℝ}
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    {z : ℂ} (hz : ((ruinReducedPoly m β).map Complex.ofRealHom).IsRoot z) :
    ‖z‖ ≤ max 1 (∑ k ∈ Finset.Icc 1 (m - 1), β k) := by
  by_cases h1 : ‖z‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    have hzn_pos : 0 < ‖z‖ := lt_trans zero_lt_one h1
    have hz_eq : z ^ (m - 1) = ∑ k ∈ Finset.Icc 1 (m - 1), (β k : ℂ) * z ^ (m - 1 - k) := by
      have h0 := hz.eq_zero
      rw [eval_map_ofReal_ruinReducedPoly] at h0
      exact sub_eq_zero.mp h0
    have hbound : ‖z‖ ^ (m - 1) ≤ (∑ k ∈ Finset.Icc 1 (m - 1), β k) * ‖z‖ ^ (m - 2) := by
      calc ‖z‖ ^ (m - 1) = ‖z ^ (m - 1)‖ := (norm_pow z (m - 1)).symm
        _ = ‖∑ k ∈ Finset.Icc 1 (m - 1), (β k : ℂ) * z ^ (m - 1 - k)‖ := by rw [hz_eq]
        _ ≤ ∑ k ∈ Finset.Icc 1 (m - 1), ‖(β k : ℂ) * z ^ (m - 1 - k)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc 1 (m - 1), β k * ‖z‖ ^ (m - 1 - k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ_nn k hk), norm_pow]
        _ ≤ ∑ k ∈ Finset.Icc 1 (m - 1), β k * ‖z‖ ^ (m - 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_Icc] at hk
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ h1.le (by omega : m - 1 - k ≤ m - 2))
              (hβ_nn k (Finset.mem_Icc.mpr hk))
        _ = (∑ k ∈ Finset.Icc 1 (m - 1), β k) * ‖z‖ ^ (m - 2) := by rw [← Finset.sum_mul]
    have hpow : ‖z‖ ^ (m - 1) = ‖z‖ * ‖z‖ ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    rw [hpow] at hbound
    have hle_sum : ‖z‖ ≤ ∑ k ∈ Finset.Icc 1 (m - 1), β k :=
      le_of_mul_le_mul_right hbound (pow_pos hzn_pos (m - 2))
    exact hle_sum.trans (le_max_right _ _)

/-- Section 3.1, Item 4: When `∑_{k=1}^{m-1} β_k < 1`, the unique positive root `z₂` of
`ruinReducedPoly m β` lies strictly in `(0, 1)`. -/
theorem pos_root_ruinReducedPoly_mem_Ioo {m : ℕ} (hm : 2 ≤ m) {β : ℕ → ℝ}
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hsum_lt : ∑ k ∈ Finset.Icc 1 (m - 1), β k < 1)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂) (hz₂_root : (ruinReducedPoly m β).IsRoot z₂) :
    0 < z₂ ∧ z₂ < 1 := by
  refine ⟨hz₂_pos, ?_⟩
  have hle1 : z₂ ≤ 1 := by
    have hzC : ((ruinReducedPoly m β).map Complex.ofRealHom).IsRoot (z₂ : ℂ) := by
      rw [Polynomial.IsRoot.def, show (z₂ : ℂ) = Complex.ofRealHom z₂ from rfl,
        Polynomial.eval_map_apply, hz₂_root.eq_zero, map_zero]
    have hb := norm_le_max_one_sum_of_isRoot_ruinReducedPoly hm hβ_nn hzC
    rw [Complex.norm_real, Real.norm_of_nonneg hz₂_pos.le, max_eq_left hsum_lt.le] at hb
    exact hb
  refine lt_of_le_of_ne hle1 fun heq ↦ ?_
  subst heq
  have h1 := hz₂_root.eq_zero
  rw [ruinReducedPoly_eval_one] at h1
  linarith

/-- Section 3.1, Item 4 (root localization for `p(y) = (y - 1) q(y)`):
every complex root `z ≠ 1` of `ruinCharPoly m α` satisfies `‖z‖ ≤ z₂ < 1`. -/
theorem norm_le_pos_root_and_lt_one_of_isRoot_ruinCharPoly {m : ℕ} (hm : 2 ≤ m) {α β : ℕ → ℝ}
    (hfac : (X - 1) * ruinReducedPoly m β = ruinCharPoly m α)
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k)
    (hsum_lt : ∑ k ∈ Finset.Icc 1 (m - 1), β k < 1)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂) (hz₂_root : (ruinReducedPoly m β).IsRoot z₂)
    {z : ℂ} (hz : ((ruinCharPoly m α).map Complex.ofRealHom).IsRoot z) (hne1 : z ≠ 1) :
    ‖z‖ ≤ z₂ ∧ z₂ < 1 := by
  have hz_q : ((ruinReducedPoly m β).map Complex.ofRealHom).IsRoot z := by
    have h0 := hz.eq_zero
    rw [← hfac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      eval_mul, eval_sub, eval_X, eval_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)
  exact ⟨norm_le_pos_root_of_isRoot_ruinReducedPoly hβ_nn hβ_pos hz₂_pos hz₂_root hz_q,
    (pos_root_ruinReducedPoly_mem_Ioo hm hβ_nn hsum_lt hz₂_pos hz₂_root).2⟩

/-- Simplicity of `z₁ = 1` as a root of `(ruinCharPoly m α).map Complex.ofRealHom`. -/
theorem rootMultiplicity_one_map_ruinCharPoly_eq_one {m : ℕ} {α β : ℕ → ℝ}
    (hfac : (X - 1) * ruinReducedPoly m β = ruinCharPoly m α)
    (hsum_lt : ∑ k ∈ Finset.Icc 1 (m - 1), β k < 1) :
    ((ruinCharPoly m α).map Complex.ofRealHom).rootMultiplicity (1 : ℂ) = 1 := by
  rw [← hfac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  have hprod_ne : (X - 1 : ℂ[X]) * (ruinReducedPoly m β).map Complex.ofRealHom ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero 1) (ruinReducedPoly_map_ofReal_ne_zero m β)
  rw [Polynomial.rootMultiplicity_mul hprod_ne, show (X - 1 : ℂ[X]) = X - C (1 : ℂ) by simp,
    Polynomial.rootMultiplicity_X_sub_C_self]
  have hnot : ¬ ((ruinReducedPoly m β).map Complex.ofRealHom).IsRoot (1 : ℂ) := by
    rw [Polynomial.IsRoot.def, show (1 : ℂ) = Complex.ofRealHom 1 by simp,
      Polynomial.eval_map_apply, ruinReducedPoly_eval_one]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  rw [Polynomial.rootMultiplicity_eq_zero hnot, add_zero]

/-- Simplicity of `z₂` as a root of `(ruinCharPoly m α).map Complex.ofRealHom`. -/
theorem rootMultiplicity_pos_root_map_ruinCharPoly_eq_one {m : ℕ} (hm : 2 ≤ m) {α β : ℕ → ℝ}
    (hfac : (X - 1) * ruinReducedPoly m β = ruinCharPoly m α)
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k)
    (hsum_lt : ∑ k ∈ Finset.Icc 1 (m - 1), β k < 1)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂) (hz₂_root : (ruinReducedPoly m β).IsRoot z₂) :
    ((ruinCharPoly m α).map Complex.ofRealHom).rootMultiplicity (z₂ : ℂ) = 1 := by
  have hz₂_lt1 : z₂ < 1 := (pos_root_ruinReducedPoly_mem_Ioo hm hβ_nn hsum_lt hz₂_pos hz₂_root).2
  rw [← hfac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  have hprod_ne : (X - 1 : ℂ[X]) * (ruinReducedPoly m β).map Complex.ofRealHom ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero 1) (ruinReducedPoly_map_ofReal_ne_zero m β)
  rw [Polynomial.rootMultiplicity_mul hprod_ne, show (X - 1 : ℂ[X]) = X - C (1 : ℂ) by simp,
    Polynomial.rootMultiplicity_X_sub_C]
  have hne : (z₂ : ℂ) ≠ 1 := by exact_mod_cast hz₂_lt1.ne
  rw [ite_eq_right hne, zero_add]
  exact rootMultiplicity_pos_root_map_ruinReducedPoly_eq_one hm hβ_nn hβ_pos hz₂_pos hz₂_root

/-- Section 3.1, Item 2 (exact count): `ruinCharPoly m α` has exactly `2` positive roots (counted
with multiplicity): `z₁ = 1` and `z₂ ∈ (0, 1)`. -/
theorem card_pos_roots_ruinCharPoly_eq_two {m : ℕ} (hm : 2 ≤ m) {α β : ℕ → ℝ}
    (hfac : (X - 1) * ruinReducedPoly m β = ruinCharPoly m α)
    (hα0 : 0 < α 0) (hα_le : ∀ k, 1 ≤ k → k < m → α k ≤ 0) (hα_last : α (m - 1) < 0)
    (hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k)
    (hβ_pos : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k)
    (hsum_lt : ∑ k ∈ Finset.Icc 1 (m - 1), β k < 1) :
    (ruinCharPoly m α).roots.countP (0 < ·) = 2 := by
  have hle := countP_pos_roots_ruinCharPoly_le_two hm hα0 hα_le hα_last
  obtain ⟨z₂, ⟨hz₂_pos, hz₂_root⟩, _⟩ := existsUnique_pos_root_ruinReducedPoly hm hβ_nn hβ_pos
  have hz₂_lt1 : z₂ < 1 := (pos_root_ruinReducedPoly_mem_Ioo hm hβ_nn hsum_lt hz₂_pos hz₂_root).2
  have h1_root : (ruinCharPoly m α).IsRoot 1 := by
    rw [Polynomial.IsRoot.def, ← hfac, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul]
  have hz₂_p : (ruinCharPoly m α).IsRoot z₂ := by
    rw [Polynomial.IsRoot.def, ← hfac, eval_mul, hz₂_root.eq_zero, mul_zero]
  have hmem1 : (1 : ℝ) ∈ (ruinCharPoly m α).roots :=
    (Polynomial.mem_roots (ruinCharPoly_ne_zero m α)).mpr h1_root
  have hmem2 : z₂ ∈ (ruinCharPoly m α).roots :=
    (Polynomial.mem_roots (ruinCharPoly_ne_zero m α)).mpr hz₂_p
  have hge : 2 ≤ (ruinCharPoly m α).roots.countP (0 < ·) :=
    two_le_countP_pos_of_mem hmem1 hmem2 hz₂_lt1.ne' one_pos hz₂_pos
  omega

/-- Section 3.1, Item 6: When `m ≥ 2` is odd and `β (m - 1) > 0`, `ruinReducedPoly m β` has a
strictly negative real root. -/
theorem exists_neg_root_ruinReducedPoly_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) {β : ℕ → ℝ}
    (hβ_last : 0 < β (m - 1)) :
    ∃ r : ℝ, r < 0 ∧ (ruinReducedPoly m β).IsRoot r := by
  let q := ruinReducedPoly m β
  have hq0 : q.eval 0 < 0 := by
    rw [ruinReducedPoly_eval_zero hm]
    linarith
  have heven : Even (m - 1) := by
    rcases hodd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  let S : ℝ := ∑ k ∈ Finset.Icc 1 (m - 1), |β k|
  let R : ℝ := max 1 (S + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have hq_negR : 0 < q.eval (-R) := by
    rw [ruinReducedPoly_eval, heven.neg_pow]
    have hsum_le : ∑ k ∈ Finset.Icc 1 (m - 1), β k * (-R) ^ (m - 1 - k) ≤ S * R ^ (m - 2) := by
      calc ∑ k ∈ Finset.Icc 1 (m - 1), β k * (-R) ^ (m - 1 - k)
          ≤ ∑ k ∈ Finset.Icc 1 (m - 1), |β k * (-R) ^ (m - 1 - k)| :=
            Finset.sum_le_sum fun k _ ↦ le_abs_self _
        _ = ∑ k ∈ Finset.Icc 1 (m - 1), |β k| * R ^ (m - 1 - k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_pow, abs_neg, abs_of_pos hR_pos]
        _ ≤ ∑ k ∈ Finset.Icc 1 (m - 1), |β k| * R ^ (m - 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_Icc] at hk
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hR_ge1 (by omega : m - 1 - k ≤ m - 2)) (abs_nonneg _)
        _ = S * R ^ (m - 2) := by rw [← Finset.sum_mul]
    have hR_pow : R ^ (m - 1) = R * R ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hSR : S < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlt : S * R ^ (m - 2) < R * R ^ (m - 2) :=
      mul_lt_mul_of_pos_right hSR (pow_pos hR_pos _)
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (q.eval 0) (q.eval (-R)) := ⟨hq0.le, hq_negR.le⟩
  obtain ⟨r, hr_mem, hr_root⟩ :=
    intermediate_value_Icc' (by linarith : -R ≤ 0) q.continuous.continuousOn h0_mem
  have hr_neg : r < 0 := lt_of_le_of_ne hr_mem.2 fun h0 ↦ by
    subst h0
    change q.eval 0 = 0 at hr_root
    rw [hr_root] at hq0
    exact lt_irrefl 0 hq0
  exact ⟨r, hr_neg, hr_root⟩

/-- Section 3.1, Item 6: When `m ≥ 2` is odd and `p = (X - 1) * q`, `ruinCharPoly m α` has a
strictly negative real root. -/
theorem exists_neg_root_ruinCharPoly_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) {α β : ℕ → ℝ}
    (hfac : (X - 1) * ruinReducedPoly m β = ruinCharPoly m α) (hβ_last : 0 < β (m - 1)) :
    ∃ r : ℝ, r < 0 ∧ (ruinCharPoly m α).IsRoot r := by
  obtain ⟨r, hr_neg, hr_q⟩ := exists_neg_root_ruinReducedPoly_of_odd hm hodd hβ_last
  refine ⟨r, hr_neg, ?_⟩
  rw [Polynomial.IsRoot.def, ← hfac, eval_mul, hr_q.eq_zero, mul_zero]

end RootLocation

/-! ### 3. Confluent Vandermonde Matrix `Z`, Simple Roots, `b₁ = 0`, and Conjugate Symmetry -/

section ConfluentVandermonde

/-- Canonical root-multiplicity index type `Σ z ∈ P.roots.toFinset, Fin (P.rootMultiplicity z)`
indexing the `m` coefficients `b_{k, j}` in Eqs. `\label{Solution-psi(u)}` and
`\label{system2-for-b}`. -/
abbrev RootMultIdx (P : ℂ[X]) : Type :=
  Σ z : P.roots.toFinset, Fin (P.rootMultiplicity z.1)

/-- The cardinality of `RootMultIdx P` equals `P.natDegree` for every complex polynomial. -/
theorem card_rootMultIdx (P : ℂ[X]) :
    Fintype.card (RootMultIdx P) = P.natDegree := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsplit : P.Splits := IsAlgClosed.splits P
  rw [hsplit.natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq,
    ← Finset.sum_coe_sort P.roots.toFinset]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  exact (Polynomial.count_roots P).symm

/-- Confluent Vandermonde matrix `Z` (Eq. `\label{system2-for-b}`): row `i : Fin m` corresponds to
`u = i + 1` and column `⟨z, j⟩` has entry `(i + 1)^j * z^{i + 1}`. -/
noncomputable def confluentVandermonde (P : ℂ[X]) (m : ℕ) : Matrix (Fin m) (RootMultIdx P) ℂ :=
  Matrix.of fun i kj ↦ ((i.1 + 1 : ℕ) : ℂ) ^ kj.2.1 * (kj.1.1 : ℂ) ^ (i.1 + 1)

/-- Definitional unfolding of `confluentVandermonde`. -/
theorem confluentVandermonde_def (P : ℂ[X]) (m : ℕ) (i : Fin m) (kj : RootMultIdx P) :
    confluentVandermonde P m i kj = ((i.1 + 1 : ℕ) : ℂ) ^ kj.2.1 * (kj.1.1 : ℂ) ^ (i.1 + 1) :=
  rfl

/-- Exponential-polynomial evaluation (Eq. `\label{Solution-psi(u)}`):
`u ↦ ∑_{k, j} b_{k, j} * u^j * z_k^u`. -/
noncomputable def confluentExpPoly (P : ℂ[X]) (b : RootMultIdx P → ℂ) (u : ℕ) : ℂ :=
  ∑ kj : RootMultIdx P, b kj * (u : ℂ) ^ kj.2.1 * (kj.1.1 : ℂ) ^ u

/-- Definitional unfolding of `confluentExpPoly`. -/
theorem confluentExpPoly_def (P : ℂ[X]) (b : RootMultIdx P → ℂ) (u : ℕ) :
    confluentExpPoly P b u = ∑ kj : RootMultIdx P, b kj * (u : ℂ) ^ kj.2.1 * (kj.1.1 : ℂ) ^ u :=
  rfl

/-- Multiplying `confluentVandermonde P m` by `b` evaluates `confluentExpPoly P b` at
`u = 1, ..., m`. -/
theorem confluentVandermonde_mulVec_apply (P : ℂ[X]) (m : ℕ) (b : RootMultIdx P → ℂ) (i : Fin m) :
    (confluentVandermonde P m).mulVec b i = confluentExpPoly P b (i.1 + 1) := by
  simp only [Matrix.mulVec, dotProduct, confluentVandermonde_def, confluentExpPoly_def]
  refine Finset.sum_congr rfl fun kj _ ↦ by ring

private noncomputable def coeffPolyOf (P : ℂ[X]) (b : RootMultIdx P → ℂ) (z : P.roots.toFinset) :
    ℂ[X] :=
  ∑ j : Fin (P.rootMultiplicity z.1), C (b ⟨z, j⟩) * X ^ j.1

private lemma coeffPolyOf_degree_lt (P : ℂ[X]) (b : RootMultIdx P → ℂ) (z : P.roots.toFinset) :
    (coeffPolyOf P b z).degree < P.rootMultiplicity z.1 := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j _
  calc (C (b ⟨z, j⟩) * X ^ j.1).degree
      ≤ (C (b ⟨z, j⟩)).degree + (X ^ j.1 : ℂ[X]).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + (j.1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
    _ = (j.1 : WithBot ℕ) := zero_add _
    _ < (P.rootMultiplicity z.1 : WithBot ℕ) := by exact_mod_cast j.2

private lemma confluentExpPoly_eq_sum_coeffPolyOf (P : ℂ[X]) (b : RootMultIdx P → ℂ) (u : ℕ) :
    confluentExpPoly P b u =
      ∑ z : P.roots.toFinset, (coeffPolyOf P b z).eval (u : ℂ) * (z.1 : ℂ) ^ u := by
  rw [confluentExpPoly_def, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [coeffPolyOf, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Every `u ↦ confluentExpPoly E.charPoly b (u + 1)` is a solution of `E`. -/
theorem isSolution_confluentExpPoly_succ (E : LinearRecurrence ℂ)
    (b : RootMultIdx E.charPoly → ℂ) :
    E.IsSolution (fun u ↦ confluentExpPoly E.charPoly b (u + 1)) := by
  have h0 : E.IsSolution (confluentExpPoly E.charPoly b) := by
    have hmem : confluentExpPoly E.charPoly b ∈ E.solSpace := by
      have heq : confluentExpPoly E.charPoly b =
          ∑ z : E.charPoly.roots.toFinset,
            fun u : ℕ ↦ (coeffPolyOf E.charPoly b z).eval (u : ℂ) * (z.1 : ℂ) ^ u := by
        ext u; simp [confluentExpPoly_eq_sum_coeffPolyOf, Finset.sum_apply]
      rw [heq]
      exact Submodule.sum_mem _ fun z _ ↦
        (E.is_sol_iff_mem_solSpace _).mp
          (E.isSolution_eval_mul_pow (coeffPolyOf_degree_lt E.charPoly b z))
    exact (E.is_sol_iff_mem_solSpace _).mpr hmem
  exact h0.shift 1

/-- Uniqueness of the coefficient vector `b` from the values `confluentExpPoly E.charPoly b (n + 1)`
when `E.charPoly.coeff 0 ≠ 0`. -/
theorem eq_of_confluentExpPoly_succ_eq {E : LinearRecurrence ℂ} (h0 : E.charPoly.coeff 0 ≠ 0)
    {b₁ b₂ : RootMultIdx E.charPoly → ℂ}
    (heq : ∀ n : ℕ, confluentExpPoly E.charPoly b₁ (n + 1) =
      confluentExpPoly E.charPoly b₂ (n + 1)) :
    b₁ = b₂ := by
  have hdiff : ∀ n : ℕ, confluentExpPoly E.charPoly (b₁ - b₂) (n + 1) = 0 := fun n ↦ by
    have hlin : confluentExpPoly E.charPoly (b₁ - b₂) (n + 1) =
        confluentExpPoly E.charPoly b₁ (n + 1) - confluentExpPoly E.charPoly b₂ (n + 1) := by
      simp only [confluentExpPoly_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hlin, heq n, sub_self]
  let s := E.charPoly.roots.toFinset
  have hs_ne0 : ∀ θ ∈ s, θ ≠ 0 := by
    intro θ hθ hθ0
    subst hθ0
    have hroot : E.charPoly.IsRoot 0 := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hθ)).2
    exact h0 (by rwa [coeff_zero_eq_eval_zero])
  let Q : ℂ → ℂ[X] := fun θ ↦
    if h : θ ∈ s then C θ * (coeffPolyOf E.charPoly (b₁ - b₂) ⟨θ, h⟩).comp (X + 1) else 0
  have hQ_zero : ∀ n : ℕ, ∑ θ ∈ s, (Q θ).eval (n : ℂ) * θ ^ n = 0 := fun n ↦ by
    have h1 := hdiff n
    rw [confluentExpPoly_eq_sum_coeffPolyOf] at h1
    change ∑ z : s, (coeffPolyOf E.charPoly (b₁ - b₂) z).eval ((n + 1 : ℕ) : ℂ) *
      (z.1 : ℂ) ^ (n + 1) = 0 at h1
    rw [← Finset.sum_coe_sort s, ← h1]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    simp only [Q, dite_eq_left θ.2, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one,
      Nat.cast_add, Nat.cast_one, pow_succ']
    ring
  have hvanish := TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hs_ne0 hQ_zero
  funext ⟨z, j⟩
  have hzQ := hvanish z.1 z.2
  dsimp only [Q] at hzQ
  rw [dite_eq_left z.2] at hzQ
  have hcomp0 : (coeffPolyOf E.charPoly (b₁ - b₂) z).comp (X + 1) = 0 := by
    rcases mul_eq_zero.mp hzQ with hC0 | hP0
    · exact absurd (C_eq_zero.mp hC0) (hs_ne0 z.1 z.2)
    · exact hP0
  have hP0 : coeffPolyOf E.charPoly (b₁ - b₂) z = 0 := by
    have hcomp_back := congrArg (fun q : ℂ[X] ↦ q.comp (X - 1)) hcomp0
    simp only [zero_comp, Polynomial.comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel,
      comp_X] at hcomp_back
    exact hcomp_back
  have hcj := congrArg (fun q : ℂ[X] ↦ q.coeff j.1) hP0
  simp only [coeffPolyOf, finsetSum_coeff, coeff_zero] at hcj
  rw [Finset.sum_eq_single j] at hcj
  · simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one, Pi.sub_apply] at hcj
    exact sub_eq_zero.mp hcj
  · intro j' _ hne
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Fin.val_injective.ne hne.symm), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- Bijectivity of the confluent Vandermonde matrix `Z` (Eq. `\label{system2-for-b}`) whenever
`E.charPoly.coeff 0 ≠ 0`. -/
theorem bijective_confluentVandermonde_mulVec {E : LinearRecurrence ℂ}
    (h0 : E.charPoly.coeff 0 ≠ 0) :
    Function.Bijective (confluentVandermonde E.charPoly E.order).mulVec := by
  let L : (RootMultIdx E.charPoly → ℂ) →ₗ[ℂ] (Fin E.order → ℂ) :=
    Matrix.mulVecLin (confluentVandermonde E.charPoly E.order)
  have hinj : Function.Injective L := by
    intro b₁ b₂ hEq
    have hinit : ∀ i : Fin E.order,
        confluentExpPoly E.charPoly b₁ (i.1 + 1) = confluentExpPoly E.charPoly b₂ (i.1 + 1) :=
      fun i ↦ by
        have hi := congrFun hEq i
        simpa only [L, Matrix.mulVecLin_apply, confluentVandermonde_mulVec_apply] using hi
    have hsol1 := isSolution_confluentExpPoly_succ E b₁
    have hsol2 := isSolution_confluentExpPoly_succ E b₂
    have hall : (fun n ↦ confluentExpPoly E.charPoly b₁ (n + 1)) =
        (fun n ↦ confluentExpPoly E.charPoly b₂ (n + 1)) :=
      (E.eq_iff_eqOn_range_order _ _ hsol1 hsol2).mpr fun n hn ↦
        hinit ⟨n, Finset.mem_range.mp hn⟩
    exact eq_of_confluentExpPoly_succ_eq h0 (congrFun hall)
  have hcard : Fintype.card (RootMultIdx E.charPoly) = Fintype.card (Fin E.order) := by
    rw [card_rootMultIdx E.charPoly,
      Polynomial.natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order, Fintype.card_fin]
  have hdim : Module.finrank ℂ (RootMultIdx E.charPoly → ℂ) =
      Module.finrank ℂ (Fin E.order → ℂ) := by
    simp [hcard]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- General closed-form theorem (Eqs. `\label{Solution-psi(u)}` and `\label{system2-for-b}`):
every solution `w : ℕ → ℂ` of a complex linear recurrence `E` with `E.charPoly.coeff 0 ≠ 0` has a
unique coefficient vector `b : RootMultIdx E.charPoly → ℂ` solving the confluent Vandermonde linear
system `Z b = (w 0, ..., w (m - 1))` and satisfying `w (u - 1) = confluentExpPoly E.charPoly b u`
for all `u ≥ 1`. -/
theorem existsUnique_confluentExpPoly_of_isSolution {E : LinearRecurrence ℂ}
    (h0 : E.charPoly.coeff 0 ≠ 0) {w : ℕ → ℂ} (hw : E.IsSolution w) :
    ∃! b : RootMultIdx E.charPoly → ℂ,
      (confluentVandermonde E.charPoly E.order).mulVec b = (fun i : Fin E.order ↦ w i.1) ∧
        ∀ u : ℕ, 1 ≤ u → w (u - 1) = confluentExpPoly E.charPoly b u := by
  have hbij := bijective_confluentVandermonde_mulVec h0
  obtain ⟨b₀, hb₀⟩ := hbij.surjective (fun i : Fin E.order ↦ w i.1)
  have hall : ∀ n : ℕ, w n = confluentExpPoly E.charPoly b₀ (n + 1) := by
    have hsol := isSolution_confluentExpPoly_succ E b₀
    have heq := (E.eq_iff_eqOn_range_order w (fun n ↦ confluentExpPoly E.charPoly b₀ (n + 1))
      hw hsol).mpr fun n hn ↦ by
        have hi := congrFun hb₀ ⟨n, Finset.mem_range.mp hn⟩
        rw [confluentVandermonde_mulVec_apply] at hi
        exact hi.symm
    exact congrFun heq
  refine ⟨b₀, ⟨hb₀, fun u hu ↦ ?_⟩, fun b ⟨hb, _⟩ ↦ hbij.injective (hb.trans hb₀.symm)⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  exact hall n

/-- Shifted Vandermonde matrix (Eq. `\label{system-for-b-simple-case}`) for `m` roots `z`:
row `i`, column `j` equals `z j ^ (i + 1)`. -/
def shiftedVandermonde {m : ℕ} (z : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ z j ^ (i.1 + 1)

/-- Definitional unfolding of `shiftedVandermonde`. -/
theorem shiftedVandermonde_def {m : ℕ} (z : Fin m → ℂ) (i j : Fin m) :
    shiftedVandermonde z i j = z j ^ (i.1 + 1) :=
  rfl

/-- Determinant of `shiftedVandermonde z`: `(∏ j, z j) * (Matrix.vandermonde z).det`. -/
theorem det_shiftedVandermonde {m : ℕ} (z : Fin m → ℂ) :
    (shiftedVandermonde z).det = (∏ j : Fin m, z j) * (Matrix.vandermonde z).det := by
  have hmul : shiftedVandermonde z = (Matrix.vandermonde z)ᵀ * Matrix.diagonal z := by
    ext i j
    simp [shiftedVandermonde_def, Matrix.mul_diagonal, Matrix.vandermonde_apply, pow_succ]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, mul_comm]

/-- `shiftedVandermonde z` is invertible if and only if the roots `z` are pairwise distinct and
nonzero. -/
theorem isUnit_det_shiftedVandermonde_iff {m : ℕ} (z : Fin m → ℂ) :
    IsUnit (shiftedVandermonde z).det ↔ Function.Injective z ∧ ∀ j : Fin m, z j ≠ 0 := by
  rw [isUnit_iff_ne_zero, det_shiftedVandermonde, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff, and_comm]
  simp only [Finset.mem_univ, forall_true_left]

/-- Simple-roots closed form (Eqs. `\label{Solution-for-simple-roots}` and
`\label{system-for-b-simple-case}`): when `E.charPoly = ∏ j, (X - C (z j))` with distinct nonzero
roots `z : Fin E.order → ℂ`, every solution `w` of `E` has a unique coefficient vector
`b : Fin E.order → ℂ` solving `(shiftedVandermonde z).mulVec b = (w 0, ..., w (m - 1))` and
satisfying `w (u - 1) = ∑ k, b k * z k ^ u` for all `u ≥ 1`. -/
theorem existsUnique_simpleExpPoly_of_isSolution {E : LinearRecurrence ℂ}
    {z : Fin E.order → ℂ} (hinj : Function.Injective z) (hz0 : ∀ j, z j ≠ 0)
    (hchar : E.charPoly = ∏ j : Fin E.order, (X - C (z j)))
    {w : ℕ → ℂ} (hw : E.IsSolution w) :
    ∃! b : Fin E.order → ℂ,
      (shiftedVandermonde z).mulVec b = (fun i : Fin E.order ↦ w i.1) ∧
        ∀ u : ℕ, 1 ≤ u → w (u - 1) = ∑ k : Fin E.order, b k * z k ^ u := by
  have hunit := (isUnit_det_shiftedVandermonde_iff z).mpr ⟨hinj, hz0⟩
  let b₀ : Fin E.order → ℂ := (shiftedVandermonde z)⁻¹.mulVec (fun i : Fin E.order ↦ w i.1)
  have hmul : (shiftedVandermonde z).mulVec b₀ = fun i : Fin E.order ↦ w i.1 := by
    dsimp [b₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hroots : ∀ j : Fin E.order, E.charPoly.IsRoot (z j) := fun j ↦ by
    rw [Polynomial.IsRoot.def, hchar, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hsol : E.IsSolution (fun n : ℕ ↦ ∑ k : Fin E.order, b₀ k * z k ^ (n + 1)) := by
    have hmem : (fun n : ℕ ↦ ∑ k : Fin E.order, b₀ k * z k ^ (n + 1)) ∈ E.solSpace := by
      have heq : (fun n : ℕ ↦ ∑ k : Fin E.order, b₀ k * z k ^ (n + 1)) =
          ∑ k : Fin E.order, (b₀ k * z k) • (fun n : ℕ ↦ z k ^ n) := by
        ext n; simp [Finset.sum_apply, pow_succ', mul_assoc]
      rw [heq]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ <|
        (E.is_sol_iff_mem_solSpace _).mp ((E.geom_sol_iff_root_charPoly (z k)).mpr (hroots k))
    exact (E.is_sol_iff_mem_solSpace _).mpr hmem
  have hall : ∀ n : ℕ, w n = ∑ k : Fin E.order, b₀ k * z k ^ (n + 1) := by
    have heq := (E.eq_iff_eqOn_range_order w _ hw hsol).mpr fun n hn ↦ by
      have hi := congrFun hmul ⟨n, Finset.mem_range.mp hn⟩
      simp only [Matrix.mulVec, dotProduct, shiftedVandermonde_def] at hi
      rw [← hi]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    exact congrFun heq
  refine ⟨b₀, ⟨hmul, fun u hu ↦ ?_⟩, fun b ⟨hb, _⟩ ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    exact hall n
  · have hEq : (shiftedVandermonde z).mulVec b = (shiftedVandermonde z).mulVec b₀ :=
      hb.trans hmul.symm
    have hinv := congrArg (shiftedVandermonde z)⁻¹.mulVec hEq
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hinv

private lemma tendsto_pow_mul_geom_zero {r : ℂ} (hr : ‖r‖ < 1) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) ^ j * r ^ n) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun n : ℕ ↦ ‖(n : ℂ) ^ j * r ^ n‖) = fun n : ℕ ↦ (n : ℝ) ^ j * ‖r‖ ^ n := by
    ext n; simp [norm_pow]
  rw [hnorm]
  exact tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg r) hr

/-- Section 3.1, Item 1: When `z₁ = 1` is a simple root of `E.charPoly`, every other root has
modulus `< 1`, and `w n → 0` as `n → ∞`, the coefficient `b₁` associated to `z₁ = 1` vanishes. -/
theorem confluentCoeff_one_eq_zero_of_tendsto_zero {E : LinearRecurrence ℂ}
    (h1_mult : E.charPoly.rootMultiplicity 1 = 1)
    (hothers : ∀ z ∈ E.charPoly.roots, z ≠ 1 → ‖z‖ < 1)
    {w : ℕ → ℂ} (hw_lim : Tendsto w atTop (nhds 0))
    {b : RootMultIdx E.charPoly → ℂ}
    (hb : ∀ u : ℕ, 1 ≤ u → w (u - 1) = confluentExpPoly E.charPoly b u) :
    b ⟨⟨1, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots E.charPoly_monic.ne_zero).mpr
        ((Polynomial.rootMultiplicity_pos E.charPoly_monic.ne_zero).mp
          (by rw [h1_mult]; exact Nat.zero_lt_one)))⟩,
      ⟨0, by rw [h1_mult]; exact Nat.zero_lt_one⟩⟩ = 0 := by
  let idx1 : RootMultIdx E.charPoly :=
    ⟨⟨1, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots E.charPoly_monic.ne_zero).mpr
        ((Polynomial.rootMultiplicity_pos E.charPoly_monic.ne_zero).mp
          (by rw [h1_mult]; exact Nat.zero_lt_one)))⟩,
      ⟨0, by rw [h1_mult]; exact Nat.zero_lt_one⟩⟩
  have hlim_b : Tendsto (fun n : ℕ ↦ confluentExpPoly E.charPoly b (n + 1)) atTop
      (nhds (b idx1)) := by
    have hsplit : ∀ n : ℕ, confluentExpPoly E.charPoly b (n + 1) =
        b idx1 + ∑ kj ∈ Finset.univ.erase idx1,
          b kj * ((n + 1 : ℕ) : ℂ) ^ kj.2.1 * (kj.1.1 : ℂ) ^ (n + 1) := fun n ↦ by
      rw [confluentExpPoly_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx1)]
      simp [idx1]
    simp_rw [hsplit]
    have hsum0 : Tendsto (fun n : ℕ ↦ ∑ kj ∈ Finset.univ.erase idx1,
        b kj * ((n + 1 : ℕ) : ℂ) ^ kj.2.1 * (kj.1.1 : ℂ) ^ (n + 1)) atTop (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ _kj ∈ Finset.univ.erase idx1, (0 : ℂ) := by simp
      rw [h0]
      refine tendsto_finsetSum (Finset.univ.erase idx1) fun kj hkj ↦ ?_
      have hne_idx : kj ≠ idx1 := (Finset.mem_erase.mp hkj).1
      have hne1 : kj.1.1 ≠ 1 := by
        intro h1
        apply hne_idx
        rcases kj with ⟨⟨z, hz⟩, ⟨j, hj⟩⟩
        dsimp only at h1
        subst h1
        have hj0 : j = 0 := by rw [h1_mult] at hj; omega
        subst hj0
        rfl
      have hlt1 : ‖kj.1.1‖ < 1 := hothers kj.1.1 (Multiset.mem_toFinset.mp kj.1.2) hne1
      have hterm := (tendsto_pow_mul_geom_zero hlt1 kj.2.1).comp (tendsto_add_atTop_nat 1)
      have hmul := (tendsto_const_nhds (x := b kj)).mul hterm
      simpa [Function.comp_def, mul_assoc] using hmul
    simpa using tendsto_const_nhds.add hsum0
  have hlim_w : Tendsto (fun n : ℕ ↦ confluentExpPoly E.charPoly b (n + 1)) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ confluentExpPoly E.charPoly b (n + 1)) = w :=
      funext fun n ↦ (hb (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).symm
    rw [heq]
    exact hw_lim
  exact tendsto_nhds_unique hlim_b hlim_w

/-- Section 3.1, Item 5 (conjugate root multiplicity): for any real polynomial `P : ℝ[X]` and
`z : ℂ`, `z` and `star z` have the same multiplicity as roots of `P.map Complex.ofRealHom`. -/
theorem rootMultiplicity_star_map_ofReal (P : ℝ[X]) (z : ℂ) :
    (P.map Complex.ofRealHom).rootMultiplicity (star z) =
      (P.map Complex.ofRealHom).rootMultiplicity z := by
  have hmap_star : (P.map Complex.ofRealHom).map (starRingEnd ℂ) = P.map Complex.ofRealHom := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp
  have hstar_aux : ∀ Q : ℂ[X], Q.map (starRingEnd ℂ) = Q → ∀ w : ℂ,
      Q.rootMultiplicity w ≤ Q.rootMultiplicity (star w) := by
    intro Q hQ w
    by_cases hQ0 : Q = 0
    · subst hQ0; simp
    · refine (Polynomial.le_rootMultiplicity_iff hQ0).mpr ?_
      obtain ⟨R, hR⟩ := Polynomial.pow_rootMultiplicity_dvd Q w
      refine ⟨R.map (starRingEnd ℂ), ?_⟩
      have h := congrArg (Polynomial.map (starRingEnd ℂ)) hR
      rw [hQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C] at h
      exact h
  exact le_antisymm
    (by simpa using hstar_aux _ hmap_star (star z))
    (hstar_aux _ hmap_star z)

/-- Section 3.1, Item 5 (conjugate coefficients): for a real linear recurrence `E_ℝ` with
`E = E_ℝ.map Complex.ofRealHom` (`E.charPoly.coeff 0 ≠ 0`) and a real sequence `w`, any
coefficients `b_{k, j}` representing `w` satisfy `b_{z̄, j} = conj(b_{z, j})`. -/
theorem confluentCoeff_star_eq_star {E : LinearRecurrence ℝ}
    (h0 : (E.map Complex.ofRealHom).charPoly.coeff 0 ≠ 0)
    {w : ℕ → ℝ}
    {b : RootMultIdx (E.map Complex.ofRealHom).charPoly → ℂ}
    (hb : ∀ u : ℕ, 1 ≤ u → (w (u - 1) : ℂ) =
      confluentExpPoly (E.map Complex.ofRealHom).charPoly b u)
    (z : (E.map Complex.ofRealHom).charPoly.roots.toFinset)
    (j : Fin ((E.map Complex.ofRealHom).charPoly.rootMultiplicity z.1)) :
    b ⟨⟨star z.1, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (E.map Complex.ofRealHom).charPoly_monic.ne_zero).mpr
          ((Polynomial.rootMultiplicity_pos (E.map Complex.ofRealHom).charPoly_monic.ne_zero).mp
            (by
              have hmult_star : ∀ v : ℂ,
                  (E.map Complex.ofRealHom).charPoly.rootMultiplicity (star v) =
                    (E.map Complex.ofRealHom).charPoly.rootMultiplicity v := fun v ↦ by
                rw [LinearRecurrence.charPoly_map]
                exact rootMultiplicity_star_map_ofReal E.charPoly v
              rw [hmult_star z.1]
              exact lt_of_le_of_lt (Nat.zero_le j.1) j.2)))⟩,
      ⟨j.1, by
        have hmult_star : ∀ v : ℂ,
            (E.map Complex.ofRealHom).charPoly.rootMultiplicity (star v) =
              (E.map Complex.ofRealHom).charPoly.rootMultiplicity v := fun v ↦ by
          rw [LinearRecurrence.charPoly_map]
          exact rootMultiplicity_star_map_ofReal E.charPoly v
        rw [hmult_star z.1]
        exact j.2⟩⟩ = star (b ⟨z, j⟩) := by
  let EC := E.map Complex.ofRealHom
  have hmult : ∀ v : ℂ, EC.charPoly.rootMultiplicity (star v) = EC.charPoly.rootMultiplicity v :=
    fun v ↦ by
      change (E.map Complex.ofRealHom).charPoly.rootMultiplicity (star v) = _
      rw [LinearRecurrence.charPoly_map]
      exact rootMultiplicity_star_map_ofReal E.charPoly v
  have hmem_star : ∀ v ∈ EC.charPoly.roots.toFinset, star v ∈ EC.charPoly.roots.toFinset := by
    intro v hv
    rw [Multiset.mem_toFinset, Polynomial.mem_roots EC.charPoly_monic.ne_zero] at hv ⊢
    rw [← Polynomial.rootMultiplicity_pos EC.charPoly_monic.ne_zero, hmult]
    exact (Polynomial.rootMultiplicity_pos EC.charPoly_monic.ne_zero).mpr hv
  let σ : RootMultIdx EC.charPoly ≃ RootMultIdx EC.charPoly :=
    { toFun := fun ⟨⟨v, hv⟩, ⟨k, hk⟩⟩ ↦ ⟨⟨star v, hmem_star v hv⟩, ⟨k, by rw [hmult]; exact hk⟩⟩
      invFun := fun ⟨⟨v, hv⟩, ⟨k, hk⟩⟩ ↦ ⟨⟨star v, hmem_star v hv⟩, ⟨k, by rw [hmult]; exact hk⟩⟩
      left_inv := fun ⟨⟨v, _⟩, ⟨k, _⟩⟩ ↦
        Sigma.ext (Subtype.ext (star_star v)) ((Fin.heq_ext_iff (by rw [hmult, hmult])).mpr rfl)
      right_inv := fun ⟨⟨v, _⟩, ⟨k, _⟩⟩ ↦
        Sigma.ext (Subtype.ext (star_star v)) ((Fin.heq_ext_iff (by rw [hmult, hmult])).mpr rfl) }
  let b' : RootMultIdx EC.charPoly → ℂ := fun kj ↦ star (b (σ kj))
  have hb'_eq : ∀ n : ℕ, confluentExpPoly EC.charPoly b' (n + 1) =
      confluentExpPoly EC.charPoly b (n + 1) := fun n ↦ by
    have hreal : star (confluentExpPoly EC.charPoly b (n + 1)) =
        confluentExpPoly EC.charPoly b (n + 1) := by
      rw [← hb (n + 1) (Nat.succ_le_succ (Nat.zero_le n))]
      simp
    rw [← hreal, confluentExpPoly_def, confluentExpPoly_def, star_sum]
    refine (Finset.sum_congr rfl fun kj _ ↦ ?_).trans
      (Equiv.sum_comp σ (fun kj ↦ star (b kj * ((n + 1 : ℕ) : ℂ) ^ kj.2.1 *
        (kj.1.1 : ℂ) ^ (n + 1))))
    rcases kj with ⟨⟨v, hv⟩, ⟨k, hk⟩⟩
    simp only [b', σ, Equiv.coe_fn_mk, star_mul, star_pow, star_natCast, star_star]
    ring
  have hb_eq : b' = b := eq_of_confluentExpPoly_succ_eq h0 hb'_eq
  have h1 := congrFun hb_eq (σ ⟨z, j⟩)
  dsimp only [b'] at h1
  have hσ_idem : σ (σ ⟨z, j⟩) = ⟨z, j⟩ := σ.left_inv ⟨z, j⟩
  rw [hσ_idem] at h1
  exact h1.symm

/-- Real-valuedness of `confluentExpPoly` when representing a real solution
(Section 3.1, Item 5). -/
theorem im_confluentExpPoly_eq_zero {E : LinearRecurrence ℝ}
    {w : ℕ → ℝ} {b : RootMultIdx (E.map Complex.ofRealHom).charPoly → ℂ}
    (hb : ∀ u : ℕ, 1 ≤ u → (w (u - 1) : ℂ) =
      confluentExpPoly (E.map Complex.ofRealHom).charPoly b u)
    {u : ℕ} (hu : 1 ≤ u) :
    (confluentExpPoly (E.map Complex.ofRealHom).charPoly b u).im = 0 := by
  rw [← hb u hu]
  exact Complex.ofReal_im (w (u - 1))

end ConfluentVandermonde

end Papers.arxiv_2302_05568
