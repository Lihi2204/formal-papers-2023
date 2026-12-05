module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2310_12368.BlockSystem
public import Papers.arxiv_2310_12368.BurnsideCounting
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Two-Dimensional Idempotent Evolution Algebras over Finite Fields (`n = 2`)

Complete enumeration of the partition contributions `B({1, 1})` and `B({2})`, the closed-form
normalized Burnside sum, and the isomorphism-class count `numIsoClasses 2 F` for `2`-dimensional
idempotent evolution algebras over any finite field in Yangjiang Wei and Yi Ming Zou,
*Isomorphism classes of idempotent evolution algebras* (`arXiv:2310.12368v1`, Linear Algebra Appl.,
2023), formalized under standard Lean axioms.

## Main declarations

- **Partition classification for `n = 2`**: `part11_ne_part2`, `eq_part11_or_eq_part2`,
  `univ_partition_two`
- **Identity-cycle partition `μ = {1, 1}`**: `shiftedTorusMatrix_part11`,
  `exists_nonzero_rows_part11_iff`, `part11_torus_eq_iff`, `fixedMatrixCount_part11_one`,
  `fixedMatrixCount_part11_of_cubeRoot`, `fixedMatrixCount_part11_eq_zero_of_not`,
  `natCard_primCubeRoots_units`, `exists_primCubeRoot_units_iff`, `partitionContribution_part11`
- **Transposition partition `μ = {2}`**: `shiftedTorusMatrix_part2`,
  `shiftedTorusMatrix_part2_sq`, `exists_nonzero_rows_part2_iff`,
  `fixedMatrixCount_part2_eq_zero_of_mul_ne_one`, `natCard_torus_mul_eq_one`,
  `fixedMatrixCount_part2_of_mul_eq_one`, `partitionContribution_part2`
- **Normalized Burnside count and isomorphism-class count across characteristic and divisibility
  cases**: `sum_partitionContribution_div_dim_two`,
  `sum_partitionContribution_div_dim_two_of_char_two_of_dvd`,
  `sum_partitionContribution_div_dim_two_of_char_two_of_not_dvd`,
  `sum_partitionContribution_div_dim_two_of_char_ne_two_of_dvd`,
  `sum_partitionContribution_div_dim_two_of_char_ne_two_of_not_dvd`,
  `numIsoClasses_dim_two`, `numIsoClasses_dim_two_of_char_two_of_dvd`,
  `numIsoClasses_dim_two_of_char_two_of_not_dvd`,
  `numIsoClasses_dim_two_of_char_ne_two_of_dvd`,
  `numIsoClasses_dim_two_of_char_ne_two_of_not_dvd`,
  `numIsoClasses_dim_two_zmod2`, `numIsoClasses_dim_two_galoisField_2_2`,
  `numIsoClasses_dim_two_zmod3`, `numIsoClasses_dim_two_zmod7`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`), Section 4:
  - Partition list for `n = 2` (line 378): `part11_ne_part2`, `eq_part11_or_eq_part2`,
    `univ_partition_two`.
  - Subsection 4.1 (`\label{e41}`, lines 380–407): `shiftedTorusMatrix_part11`,
    `exists_nonzero_rows_part11_iff`, `part11_torus_eq_iff`, `fixedMatrixCount_part11_one`,
    `fixedMatrixCount_part11_of_cubeRoot`, `natCard_primCubeRoots_units`,
    `partitionContribution_part11`.
  - Subsection 4.2 (`\label{e42}`–`\label{e46}`, lines 409–450): `shiftedTorusMatrix_part2`,
    `shiftedTorusMatrix_part2_sq`, `exists_nonzero_rows_part2_iff`,
    `fixedMatrixCount_part2_eq_zero_of_mul_ne_one`, `fixedMatrixCount_part2_of_mul_eq_one`,
    `partitionContribution_part2`.
  - Theorem 4.1 and Table 1 (`\label{t1}`, lines 452–484):
    `sum_partitionContribution_div_dim_two`, `numIsoClasses_dim_two`, their four specialized case
    theorems, and the four finite-field evaluations `numIsoClasses_dim_two_zmod2`,
    `numIsoClasses_dim_two_galoisField_2_2`, `numIsoClasses_dim_two_zmod3`, and
    `numIsoClasses_dim_two_zmod7`.

## Formalization Notes

None in Section 4.
-/

public section

universe u

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix

/-! ### 1. Exhaustive partition classification for `n = 2` -/

/-- The two partitions `{1, 1}` and `{2}` of `2` are distinct. -/
theorem part11_ne_part2 : part11 ≠ part2 := by
  intro h
  have hcard : part11.parts.card = part2.parts.card := congrArg (fun μ ↦ μ.parts.card) h
  rw [part11_parts, part2_parts] at hcard
  exact absurd hcard (by decide)

/-- Every partition of `2` is either `{1, 1}` or `{2}`. -/
theorem eq_part11_or_eq_part2 (μ : (2 : ℕ).Partition) : μ = part11 ∨ μ = part2 := by
  have hsum : (sortedParts μ).sum = 2 := sum_sortedParts μ
  have hpos : ∀ m ∈ sortedParts μ, 0 < m := fun _ hm ↦ pos_of_mem_sortedParts μ hm
  have hl : Multiset.ofList (sortedParts μ) = μ.parts := ofList_sortedParts μ
  match h : sortedParts μ with
  | [] =>
    rw [h] at hsum; simp at hsum
  | [a] =>
    rw [h] at hsum hl
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    subst hsum
    right
    ext
    rw [← hl, part2_parts]
    rfl
  | [a, b] =>
    have ha : 0 < a := hpos a (by simp [h])
    have hb : 0 < b := hpos b (by simp [h])
    rw [h] at hsum hl
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have hab : a = 1 ∧ b = 1 := ⟨by omega, by omega⟩
    rcases hab with ⟨rfl, rfl⟩
    left
    ext
    rw [← hl, part11_parts]
    rfl
  | a :: b :: c :: rest =>
    have ha : 0 < a := hpos a (by simp [h])
    have hb : 0 < b := hpos b (by simp [h])
    have hc : 0 < c := hpos c (by simp [h])
    rw [h] at hsum
    simp only [List.sum_cons] at hsum
    omega

/-- The finite set of all partitions of `2` equals `{part11, part2}`. -/
theorem univ_partition_two : (Finset.univ : Finset (2 : ℕ).Partition) = {part11, part2} := by
  ext μ
  simp [eq_part11_or_eq_part2 μ]

/-! ### 2. Subsection 4.1: Partition `μ = {1, 1}` -/

/-- For `μ = {1, 1}`, the shifted torus matrix is `diag(t_0^2, t_1^2)`. -/
theorem shiftedTorusMatrix_part11 {F : Type u} [CommRing F] (t : Fin 2 → Fˣ) :
    shiftedTorusMatrix part11 t = Matrix.diagonal fun j : Fin 2 ↦ (t j : F) ^ 2 := by
  ext j k
  simp only [shiftedTorusMatrix_apply, permOfPartition_part11, Equiv.Perm.one_apply,
    Matrix.diagonal_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [Ne.symm h, h]

/-- Row-solvability condition for `n = 2, μ = {1, 1}`: nonzero row solutions exist if and only if
`(t_0 - 1)(t_0 - t_1^2) = 0` and `(t_1 - 1)(t_1 - t_0^2) = 0`. -/
theorem exists_nonzero_rows_part11_iff {F : Type u} [Field F] (t : Fin 2 → Fˣ) :
    (∃ x : Fin 2 → Fin 2 → F,
        (∀ i : Fin 2, x i ≠ 0) ∧
        ∀ i : Fin 2,
          (t i : F) • x i -
            (shiftedTorusMatrix part11 t).mulVec (x (permOfPartition part11 i)) = 0) ↔
      ((t 0 : F) - 1) * ((t 0 : F) - (t 1 : F) ^ 2) = 0 ∧
        ((t 1 : F) - 1) * ((t 1 : F) - (t 0 : F) ^ 2) = 0 := by
  rw [exists_nonzero_rows_mulVec_eq_zero_iff]
  have heq_len : (sortedParts part11).length = 2 := by simp
  have hget_one : ∀ j : Fin (sortedParts part11).length, (sortedParts part11).get j = 1 := by
    intro j
    have hj : j.1 < 2 := lt_of_lt_of_eq j.2 heq_len
    rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with h | h <;>
      simp [List.get_eq_getElem, h, sortedParts_part11]
  have hfilter1 : Finset.univ.filter (fun j : Fin (sortedParts part11).length ↦
      (sortedParts part11).get j = 1) = Finset.univ :=
    Finset.filter_eq_self.mpr fun j _ ↦ hget_one j
  have hfilter2 : Finset.univ.filter (fun j : Fin (sortedParts part11).length ↦
      1 < (sortedParts part11).get j) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ by rw [hget_one j]; omega
  have hstart : ∀ j : Fin (sortedParts part11).length,
      cycleStartVertex part11 j = finCongr heq_len j := by
    intro j; ext; rw [cycleStartVertex_val]
    exact cycleOffset_eq_of_get_eq_one part11 j (hget_one j)
  have hraw :
      ((∀ idx : Fin (sortedParts part11).length, (sortedParts part11).get idx = 1 →
          (∏ j ∈ Finset.univ.filter (fun j : Fin (sortedParts part11).length ↦
              (sortedParts part11).get j = 1),
            ((t (cycleStartVertex part11 idx) : F) - (t (cycleStartVertex part11 j) : F) ^ 2)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin (sortedParts part11).length ↦
              1 < (sortedParts part11).get j),
            ((t (cycleStartVertex part11 idx) : F) ^ (sortedParts part11).get j -
              ∏ s : Fin ((sortedParts part11).get j),
                (t (cycleVertex part11 j s) : F) ^ 2)) = 0) ∧
        (∀ idx : Fin (sortedParts part11).length, 1 < (sortedParts part11).get idx →
          ((∏ s : Fin ((sortedParts part11).get idx), (t (cycleVertex part11 idx s) : F)) •
              (1 : Matrix (Fin 2) (Fin 2) F) -
            shiftedTorusMatrix part11 t ^ (sortedParts part11).get idx).det = 0)) ↔
        ((t 0 : F) - (t 0 : F) ^ 2) * ((t 0 : F) - (t 1 : F) ^ 2) = 0 ∧
          ((t 1 : F) - (t 0 : F) ^ 2) * ((t 1 : F) - (t 1 : F) ^ 2) = 0 := by
    constructor
    · rintro ⟨hc1, _⟩
      have h0 := hc1 ((finCongr heq_len).symm 0) (hget_one _)
      have h1 := hc1 ((finCongr heq_len).symm 1) (hget_one _)
      rw [hfilter1, hfilter2, Finset.prod_empty, mul_one,
        ← (finCongr heq_len).symm.prod_comp] at h0 h1
      exact ⟨by simpa [Fin.prod_univ_two, hstart] using h0,
        by simpa [Fin.prod_univ_two, hstart] using h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun idx _ ↦ ?_, fun idx hgt ↦ by rw [hget_one idx] at hgt; omega⟩
      rw [hfilter1, hfilter2, Finset.prod_empty, mul_one, ← (finCongr heq_len).symm.prod_comp]
      generalize hi' : finCongr heq_len idx = i'
      fin_cases i'
      · simpa [Fin.prod_univ_two, hstart, hi'] using h0
      · simpa [Fin.prod_univ_two, hstart, hi'] using h1
  rw [hraw]
  have ht0 : -(t 0 : F) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero (t 0))
  have ht1 : -(t 1 : F) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero (t 1))
  apply and_congr
  · rw [show (t 0 : F) - (t 0 : F) ^ 2 = -(t 0 : F) * ((t 0 : F) - 1) by ring,
      mul_assoc, mul_eq_zero]
    simp [ht0]
  · rw [mul_comm, show (t 1 : F) - (t 1 : F) ^ 2 = -(t 1 : F) * ((t 1 : F) - 1) by ring,
      mul_assoc, mul_eq_zero]
    simp [ht1]

/-- Algebraic classification of torus solutions for `μ = {1, 1}` over any field: either
`t = (1, 1)` or `t_0` is a nontrivial cube root of unity with `t_1 = t_0^2`. -/
theorem part11_torus_eq_iff {F : Type u} [Field F] (t : Fin 2 → Fˣ) :
    (((t 0 : F) - 1) * ((t 0 : F) - (t 1 : F) ^ 2) = 0 ∧
        ((t 1 : F) - 1) * ((t 1 : F) - (t 0 : F) ^ 2) = 0) ↔
      (t 0 = 1 ∧ t 1 = 1) ∨ (t 0 ≠ 1 ∧ t 0 ^ 3 = 1 ∧ t 1 = t 0 ^ 2) := by
  constructor
  · rintro ⟨heq0, heq1⟩
    by_cases ht0 : t 0 = 1
    · left
      refine ⟨ht0, ?_⟩
      rw [ht0, Units.val_one, one_pow] at heq1
      rcases mul_eq_zero.mp heq1 with h1 | h1
      · exact Units.ext (sub_eq_zero.mp h1)
      · exact Units.ext (sub_eq_zero.mp h1)
    · right
      have ht0_sub : (t 0 : F) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ht0 (Units.ext h)
      have h01 : t 0 = t 1 ^ 2 := by
        rcases mul_eq_zero.mp heq0 with h | h
        · exact (ht0_sub h).elim
        · exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp h)
      have ht1 : t 1 ≠ 1 := fun h1 ↦ ht0 (by rw [h01, h1, one_pow])
      have ht1_sub : (t 1 : F) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ht1 (Units.ext h)
      have h10 : t 1 = t 0 ^ 2 := by
        rcases mul_eq_zero.mp heq1 with h | h
        · exact (ht1_sub h).elim
        · exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp h)
      have hcube : t 0 ^ 3 = 1 := by
        have h4 : t 0 * t 0 ^ 3 = t 0 * 1 := by
          calc t 0 * t 0 ^ 3 = (t 0 ^ 2) ^ 2 := by group
            _ = t 1 ^ 2 := by rw [← h10]
            _ = t 0 * 1 := by rw [← h01, mul_one]
        exact mul_left_cancel h4
      exact ⟨ht0, hcube, h10⟩
  · rintro (⟨ht0, ht1⟩ | ⟨_, hcube, ht1⟩)
    · rw [ht0, ht1]; simp
    · have h01 : (t 1 : F) ^ 2 = (t 0 : F) := by
        have hu : t 1 ^ 2 = t 0 := by
          calc t 1 ^ 2 = t 0 ^ 3 * t 0 := by rw [ht1]; group
            _ = t 0 := by rw [hcube, one_mul]
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
      have h10 : (t 1 : F) = (t 0 : F) ^ 2 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ht1
      rw [h01, h10]; simp

/-- At `t = 1`, every invertible `2 × 2` matrix is fixed by `part11`, giving
`(q^2 - 1)(q^2 - q)` fixed points. -/
theorem fixedMatrixCount_part11_one (F : Type u) [Field F] [Fintype F] :
    fixedMatrixCount F part11 1 =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
  rw [fixedMatrixCount_def, permOfPartition_part11, monomialElem_one_one, MulOpposite.op_one]
  have hequiv : MulAction.fixedBy (GL (Fin 2) F) (1 : (MonomialSemidirect 2 F)ᵐᵒᵖ) ≃
      GL (Fin 2) F :=
    { toFun := Subtype.val
      invFun := fun A ↦ ⟨A, one_smul _ A⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hequiv, Matrix.card_GL_field, Fin.prod_univ_two]
  simp

/-- When `t_0 ≠ 1`, `t_0^3 = 1`, and `t_1 = t_0^2`, the fixed invertible matrices are precisely
anti-diagonal matrices with nonzero off-diagonal entries, giving `(q - 1)^2` solutions. -/
theorem fixedMatrixCount_part11_of_cubeRoot (F : Type u) [Field F] [Fintype F]
    {t : Fin 2 → Fˣ} (ht0 : t 0 ≠ 1) (hcube : t 0 ^ 3 = 1) (ht1 : t 1 = t 0 ^ 2) :
    fixedMatrixCount F part11 t = (Fintype.card F - 1) ^ 2 := by
  classical
  rw [fixedMatrixCount_eq_natCard_det_ne_zero]
  have ht1_ne_one : t 1 ≠ 1 := fun h1 ↦ ht0 <| by
    calc t 0 = t 0 ^ 3 * (t 0 ^ 2)⁻¹ := by group
      _ = 1 := by rw [hcube, ← ht1, h1]; simp
  have hd0 : (t 0 : F) - (t 0 : F) ^ 2 ≠ 0 := by
    rw [show (t 0 : F) - (t 0 : F) ^ 2 = -(t 0 : F) * ((t 0 : F) - 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero _))
      (sub_ne_zero.mpr fun h ↦ ht0 (Units.ext h))
  have hd1 : (t 1 : F) - (t 1 : F) ^ 2 ≠ 0 := by
    rw [show (t 1 : F) - (t 1 : F) ^ 2 = -(t 1 : F) * ((t 1 : F) - 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero _))
      (sub_ne_zero.mpr fun h ↦ ht1_ne_one (Units.ext h))
  have h01 : (t 0 : F) = (t 1 : F) ^ 2 := by
    have hu : t 0 = t 1 ^ 2 := by
      calc t 0 = t 0 ^ 3 * t 0 := by rw [hcube, one_mul]
        _ = t 1 ^ 2 := by rw [ht1]; group
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
  have h10 : (t 1 : F) = (t 0 : F) ^ 2 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ht1
  let e : {X : Matrix (Fin 2) (Fin 2) F //
      (∀ i j : Fin 2,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition part11 i) (permOfPartition part11 j) = 0) ∧
        X.det ≠ 0} ≃ Fˣ × Fˣ :=
    { toFun := fun ⟨X, hlin, hdet⟩ ↦
        have hX00 : X 0 0 = 0 := by
          have h := hlin 0 0
          simp only [permOfPartition_part11, Equiv.Perm.one_apply, ← sub_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hd0
        have hX11 : X 1 1 = 0 := by
          have h := hlin 1 1
          simp only [permOfPartition_part11, Equiv.Perm.one_apply, ← sub_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hd1
        have hprod : X 0 1 * X 1 0 ≠ 0 := by
          rw [Matrix.det_fin_two, hX00, hX11, zero_mul, zero_sub, neg_ne_zero] at hdet
          exact hdet
        (Units.mk0 (X 0 1) (left_ne_zero_of_mul hprod),
          Units.mk0 (X 1 0) (right_ne_zero_of_mul hprod))
      invFun := fun p ↦
        ⟨Matrix.of fun i j ↦
            if i = 0 ∧ j = 1 then (p.1 : F) else if i = 1 ∧ j = 0 then (p.2 : F) else 0,
          by
            refine ⟨fun i j ↦ ?_, ?_⟩
            · simp only [permOfPartition_part11, Equiv.Perm.one_apply, Matrix.of_apply]
              fin_cases i <;> fin_cases j
              · simp
              · simp [← h01]
              · simp [h10]
              · simp
            · rw [Matrix.det_fin_two]
              simp only [Matrix.of_apply, Fin.isValue, one_ne_zero, and_false, ↓reduceIte,
                and_self, zero_ne_one, false_and, zero_mul, zero_sub, neg_ne_zero]
              exact mul_ne_zero (Units.ne_zero p.1) (Units.ne_zero p.2),
        ⟩
      left_inv := fun ⟨X, hlin, _⟩ ↦ by
        have hX00 : X 0 0 = 0 := by
          have h := hlin 0 0
          simp only [permOfPartition_part11, Equiv.Perm.one_apply, ← sub_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hd0
        have hX11 : X 1 1 = 0 := by
          have h := hlin 1 1
          simp only [permOfPartition_part11, Equiv.Perm.one_apply, ← sub_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hd1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hX00, hX11]
      right_inv := fun p ↦ by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units, sq]

/-- Outside `t = (1, 1)` and primitive cube-root pairs `(t_0, t_0^2)`, no invertible matrix is
fixed under `part11`. -/
theorem fixedMatrixCount_part11_eq_zero_of_not (F : Type u) [Field F] {t : Fin 2 → Fˣ}
    (h : ¬ ((t 0 = 1 ∧ t 1 = 1) ∨ (t 0 ≠ 1 ∧ t 0 ^ 3 = 1 ∧ t 1 = t 0 ^ 2))) :
    fixedMatrixCount F part11 t = 0 := by
  apply fixedMatrixCount_eq_zero_of_not_exists_nonzero_rows
  rw [exists_nonzero_rows_part11_iff, part11_torus_eq_iff]
  exact h

private lemma orderOf_eq_three_iff_ne_one_and_cube {G : Type*} [Group G] (u : G) :
    orderOf u = 3 ↔ u ≠ 1 ∧ u ^ 3 = 1 := by
  constructor
  · intro h
    refine ⟨fun hu ↦ by rw [hu, orderOf_one] at h; omega, ?_⟩
    rw [← h, pow_orderOf_eq_one]
  · rintro ⟨hne, hcube⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hcube) with
      h1 | h3
    · exact (hne (orderOf_eq_one_iff.mp h1)).elim
    · exact h3

/-- In `Fˣ` for a finite field `F`, the number of nontrivial cube roots of unity is `2` when
`3 ∣ (Fintype.card F - 1)` and `0` otherwise. -/
theorem natCard_primCubeRoots_units (F : Type u) [Field F] [Fintype F] :
    Nat.card {u : Fˣ // u ≠ 1 ∧ u ^ 3 = 1} =
      if 3 ∣ Fintype.card F - 1 then 2 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun u : Fˣ ↦ u ≠ 1 ∧ u ^ 3 = 1) =
        Finset.univ.filter fun u : Fˣ ↦ orderOf u = 3 := by
    ext u
    simp [orderOf_eq_three_iff_ne_one_and_cube]
  rw [hfilter]
  by_cases hdvd : 3 ∣ Fintype.card F - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim]
    have hdvd' : 3 ∣ Fintype.card Fˣ := by rwa [Fintype.card_units]
    rw [IsCyclic.card_orderOf_eq_totient hdvd']
    decide
  · rw [ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro u _ hu
    apply hdvd
    rw [← Fintype.card_units, ← hu]
    exact orderOf_dvd_card

/-- Existence of a nontrivial cube root of unity in `Fˣ` is equivalent to
`3 ∣ (Fintype.card F - 1)`. -/
theorem exists_primCubeRoot_units_iff (F : Type u) [Field F] [Fintype F] :
    (∃ u : Fˣ, u ≠ 1 ∧ u ^ 3 = 1) ↔ 3 ∣ Fintype.card F - 1 := by
  have hcard := natCard_primCubeRoots_units F
  constructor
  · rintro ⟨u, hu⟩
    by_contra hndvd
    rw [ite_eq_right_iff.mpr fun h ↦ (hndvd h).elim] at hcard
    have hpos : 0 < Nat.card {v : Fˣ // v ≠ 1 ∧ v ^ 3 = 1} := by
      have : Nonempty {v : Fˣ // v ≠ 1 ∧ v ^ 3 = 1} := ⟨⟨u, hu⟩⟩
      exact Nat.card_pos
    omega
  · intro hdvd
    rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim] at hcard
    have hne : Nonempty {v : Fˣ // v ≠ 1 ∧ v ^ 3 = 1} :=
      (Nat.card_pos_iff.mp (by rw [hcard]; decide)).1
    rcases hne with ⟨⟨u, hu⟩⟩
    exact ⟨u, hu⟩

/-- Contribution `B({1, 1})` of the partition `{1, 1}` over a finite field `F` of size `q`. -/
theorem partitionContribution_part11 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part11 =
      if 3 ∣ Fintype.card F - 1 then
        (Fintype.card F - 1 : ℚ) ^ 2 / 2 * ((Fintype.card F : ℚ) ^ 2 + Fintype.card F + 2)
      else
        (Fintype.card F - 1 : ℚ) ^ 2 / 2 * ((Fintype.card F : ℚ) ^ 2 + Fintype.card F) := by
  classical
  rw [partitionContribution_eq_sum, partitionDenom_part11]
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let S : Finset (Fin 2 → Fˣ) :=
    Finset.univ.filter fun t : Fin 2 → Fˣ ↦ t 0 ≠ 1 ∧ t 0 ^ 3 = 1 ∧ t 1 = t 0 ^ 2
  have h1_not_mem : (1 : Fin 2 → Fˣ) ∉ S := by simp [S]
  have hcard_S : S.card = if 3 ∣ q - 1 then 2 else 0 := by
    have hequiv : {t : Fin 2 → Fˣ // t ∈ S} ≃ {u : Fˣ // u ≠ 1 ∧ u ^ 3 = 1} :=
      { toFun := fun ⟨t, ht⟩ ↦ ⟨t 0, (Finset.mem_filter.mp ht).2.1,
          (Finset.mem_filter.mp ht).2.2.1⟩
        invFun := fun ⟨u, hu1, hu3⟩ ↦
          ⟨fun i ↦ if i = 0 then u else u ^ 2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu1, hu3]⟩⟩
        left_inv := fun ⟨t, ht⟩ ↦ by
          have ht1 := (Finset.mem_filter.mp ht).2.2.2
          ext i; fin_cases i <;> simp [ht1]
        right_inv := fun ⟨u, _⟩ ↦ by ext; simp }
    have hcard := natCard_primCubeRoots_units F
    rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
    exact hcard
  have hsum :
      (∑ t : Fin 2 → Fˣ, (fixedMatrixCount F part11 t : ℚ)) =
        (fixedMatrixCount F part11 1 : ℚ) + ∑ t ∈ S, (fixedMatrixCount F part11 t : ℚ) := by
    have hins : (fixedMatrixCount F part11 1 : ℚ) +
        ∑ t ∈ S, (fixedMatrixCount F part11 t : ℚ) =
        ∑ t ∈ insert (1 : Fin 2 → Fˣ) S, (fixedMatrixCount F part11 t : ℚ) :=
      (Finset.sum_insert (f := fun t ↦ (fixedMatrixCount F part11 t : ℚ)) h1_not_mem).symm
    rw [hins]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
    simp only [Finset.mem_insert, S, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hnot
    have hnot_cond : ¬ ((t 0 = 1 ∧ t 1 = 1) ∨ (t 0 ≠ 1 ∧ t 0 ^ 3 = 1 ∧ t 1 = t 0 ^ 2)) := by
      rintro (⟨h0, h1⟩ | hcube)
      · apply hnot.1
        ext i; fin_cases i <;> simp [h0, h1]
      · exact hnot.2 hcube
    rw [fixedMatrixCount_part11_eq_zero_of_not F hnot_cond, Nat.cast_zero]
  have hsum_S :
      (∑ t ∈ S, (fixedMatrixCount F part11 t : ℚ)) = (S.card : ℚ) * ((q - 1 : ℚ) ^ 2) := by
    have hEach : ∀ t ∈ S, (fixedMatrixCount F part11 t : ℚ) = (q - 1 : ℚ) ^ 2 := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨ht0, hcube, ht1⟩
      rw [fixedMatrixCount_part11_of_cubeRoot F ht0 hcube ht1, Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul]
  have hone :
      (fixedMatrixCount F part11 1 : ℚ) = ((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 2 - q) := by
    rw [fixedMatrixCount_part11_one F, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ q ^ 2 by nlinarith),
      Nat.cast_sub (show q ≤ q ^ 2 by nlinarith), Nat.cast_pow, Nat.cast_one]
  rw [hsum, hsum_S, hone, hcard_S]
  by_cases hdvd : 3 ∣ q - 1
  · simp only [hdvd, ↓reduceIte, Nat.cast_ofNat]
    ring
  · simp only [hdvd, ↓reduceIte, Nat.cast_zero]
    ring

/-! ### 3. Subsection 4.2: Partition `μ = {2}` -/

/-- Explicit off-diagonal form of `shiftedTorusMatrix part2 t` for `n = 2, μ = {2}`. -/
theorem shiftedTorusMatrix_part2 {F : Type u} [CommRing F] (t : Fin 2 → Fˣ) (i j : Fin 2) :
    shiftedTorusMatrix part2 t i j =
      if i = 0 ∧ j = 1 then (t 0 : F) ^ 2
      else if i = 1 ∧ j = 0 then (t 1 : F) ^ 2
      else 0 := by
  fin_cases i <;> fin_cases j <;> simp [shiftedTorusMatrix_apply, permOfPartition_part2]

/-- Square of `shiftedTorusMatrix part2 t`, equal to `(t_0^2 t_1^2) • I_2`. -/
theorem shiftedTorusMatrix_part2_sq {F : Type u} [CommRing F] (t : Fin 2 → Fˣ) :
    shiftedTorusMatrix part2 t ^ 2 =
      ((t 0 : F) ^ 2 * (t 1 : F) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [sq]
  ext i j
  simp only [Matrix.mul_apply, shiftedTorusMatrix_part2, Fin.sum_univ_two, Fin.isValue,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
  · simp [mul_comm]

/-- Row-solvability criterion for `n = 2, μ = {2}`: nonzero row solutions exist if and only if
`t_0 * t_1 = 1`. -/
theorem exists_nonzero_rows_part2_iff {F : Type u} [Field F] (t : Fin 2 → Fˣ) :
    (∃ x : Fin 2 → Fin 2 → F,
        (∀ i : Fin 2, x i ≠ 0) ∧
        ∀ i : Fin 2,
          (t i : F) • x i -
            (shiftedTorusMatrix part2 t).mulVec (x (permOfPartition part2 i)) = 0) ↔
      t 0 * t 1 = 1 := by
  rw [exists_nonzero_rows_mulVec_eq_zero_iff]
  have heq_len : (sortedParts part2).length = 1 := by simp
  let idx0 : Fin (sortedParts part2).length := ⟨0, by simp⟩
  have hget0 : (sortedParts part2).get idx0 = 2 := by simp [idx0, sortedParts_part2]
  have huniq : ∀ idx : Fin (sortedParts part2).length, idx = idx0 := fun idx ↦ by
    have hj : idx.1 < 1 := lt_of_lt_of_eq idx.2 heq_len
    exact Fin.ext (by omega)
  have hprod_lin :
      (∏ s : Fin ((sortedParts part2).get idx0), (t (cycleVertex part2 idx0 s) : F)) =
        (t 0 : F) * (t 1 : F) := by
    rw [← (finCongr hget0).symm.prod_comp, Fin.prod_univ_two]
    have hv0 : cycleVertex part2 idx0 ((finCongr hget0).symm 0) = 0 := Fin.ext (by simp [idx0])
    have hv1 : cycleVertex part2 idx0 ((finCongr hget0).symm 1) = 1 := Fin.ext (by simp [idx0])
    rw [hv0, hv1]
  have hdet0 :
      (((t 0 : F) * (t 1 : F)) • (1 : Matrix (Fin 2) (Fin 2) F) -
          shiftedTorusMatrix part2 t ^ 2).det =
        ((t 0 : F) * (t 1 : F)) ^ 2 * (1 - (t 0 : F) * (t 1 : F)) ^ 2 := by
    rw [shiftedTorusMatrix_part2_sq, ← sub_smul, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one]
    ring
  have hdet_iff :
      (((t 0 : F) * (t 1 : F)) ^ 2 * (1 - (t 0 : F) * (t 1 : F)) ^ 2 = 0) ↔
        t 0 * t 1 = 1 := by
    have hprod_ne : ((t 0 : F) * (t 1 : F)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    rw [mul_eq_zero, or_iff_right hprod_ne, pow_eq_zero_iff (by norm_num : 2 ≠ 0), sub_eq_zero]
    exact ⟨fun h ↦ Units.ext (by simpa using h.symm),
      fun h ↦ by simpa using congrArg Units.val h.symm⟩
  constructor
  · rintro ⟨_, hcgt⟩
    have h := hcgt idx0 (by rw [hget0]; omega)
    rw [hprod_lin, hget0, hdet0] at h
    exact hdet_iff.mp h
  · intro hmul
    refine ⟨fun idx h1 ↦ by rw [huniq idx, hget0] at h1; omega, fun idx _ ↦ ?_⟩
    rw [huniq idx, hprod_lin, hget0, hdet0]
    exact hdet_iff.mpr hmul

/-- Whenever `t_0 * t_1 ≠ 1`, no invertible matrix is fixed by `part2` and `t`. -/
theorem fixedMatrixCount_part2_eq_zero_of_mul_ne_one (F : Type u) [Field F] {t : Fin 2 → Fˣ}
    (ht : t 0 * t 1 ≠ 1) : fixedMatrixCount F part2 t = 0 := by
  apply fixedMatrixCount_eq_zero_of_not_exists_nonzero_rows
  rwa [exists_nonzero_rows_part2_iff]

/-- Over a finite field `F` of size `q`, there are `q - 1` torus pairs `t` satisfying
`t_0 * t_1 = 1`. -/
theorem natCard_torus_mul_eq_one (F : Type u) [Field F] [Fintype F] :
    Nat.card {t : Fin 2 → Fˣ // t 0 * t 1 = 1} = Fintype.card F - 1 := by
  classical
  have hequiv : {t : Fin 2 → Fˣ // t 0 * t 1 = 1} ≃ Fˣ :=
    { toFun := fun ⟨t, _⟩ ↦ t 1
      invFun := fun u ↦ ⟨fun i ↦ if i = 0 then u⁻¹ else u, by simp⟩
      left_inv := fun ⟨t, ht⟩ ↦ by
        have ht0 : t 0 = (t 1)⁻¹ := mul_eq_one_iff_eq_inv.mp ht
        ext i; fin_cases i <;> simp [ht0]
      right_inv := fun u ↦ by simp }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_units]

private lemma two_eq_zero_of_ringChar_eq_two {F : Type u} [Field F] (hchar : ringChar F = 2) :
    (2 : F) = 0 := by
  have h := CharP.cast_eq_zero F (ringChar F)
  rw [hchar] at h
  exact_mod_cast h

private lemma two_ne_zero_of_ringChar_ne_two {F : Type u} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by exact_mod_cast h2)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp.ne_one h1
    · exact hchar h2'
  · rw [h0] at hdvd
    simp at hdvd

/-- For `t` satisfying `t_0 * t_1 = 1`, the fixed-matrix count `b({2}, t)` equals `q(q - 1)` in
characteristic `2` and `(q - 1)^2` in characteristic `≠ 2`. -/
theorem fixedMatrixCount_part2_of_mul_eq_one (F : Type u) [Field F] [Fintype F]
    {t : Fin 2 → Fˣ} (ht : t 0 * t 1 = 1) :
    fixedMatrixCount F part2 t =
      if ringChar F = 2 then Fintype.card F * (Fintype.card F - 1)
      else (Fintype.card F - 1) ^ 2 := by
  classical
  rw [fixedMatrixCount_eq_natCard_det_ne_zero]
  have ht0_eq : t 0 = (t 1)⁻¹ := mul_eq_one_iff_eq_inv.mp ht
  have ht01 : (t 0 : F) * (t 1 : F) = 1 := by simpa using congrArg Units.val ht
  set u : F := (t 1 : F)
  have hu : u ≠ 0 := Units.ne_zero (t 1)
  have ht0_val : (t 0 : F) = u⁻¹ := by
    rw [ht0_eq]; exact Units.val_inv_eq_inv_val (t 1)
  let P : F × F → Prop := fun p ↦ p.2 ≠ u ^ 2 * p.1 ∧ p.2 ≠ -(u ^ 2 * p.1)
  have hrow_equiv : {X : Matrix (Fin 2) (Fin 2) F //
      (∀ i j : Fin 2,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition part2 i) (permOfPartition part2 j) = 0) ∧
        X.det ≠ 0} ≃ {p : F × F // P p} :=
    { toFun := fun ⟨X, hlin, hdet⟩ ↦
        ⟨(X 1 0, X 1 1), by
          have h00 : X 0 0 = u⁻¹ * X 1 1 := by
            have h := sub_eq_zero.mp (hlin 0 0)
            simp only [permOfPartition_part2, Equiv.swap_apply_left, ht0_val] at h
            calc X 0 0 = u * (u⁻¹ * X 0 0) := by field_simp
              _ = u * (u⁻¹ ^ 2 * X 1 1) := by rw [h]
              _ = u⁻¹ * X 1 1 := by field_simp
          have h01 : X 0 1 = u ^ 3 * X 1 0 := by
            have h := sub_eq_zero.mp (hlin 0 1)
            simp only [permOfPartition_part2, Equiv.swap_apply_left, Equiv.swap_apply_right,
              ht0_val] at h
            calc X 0 1 = u * (u⁻¹ * X 0 1) := by field_simp
              _ = u * (u ^ 2 * X 1 0) := by rw [h]
              _ = u ^ 3 * X 1 0 := by ring
          have hdet_fac :
              X.det = u⁻¹ * (X 1 1 - u ^ 2 * X 1 0) * (X 1 1 + u ^ 2 * X 1 0) := by
            rw [Matrix.det_fin_two, h00, h01]
            field_simp
            ring
          rw [hdet_fac] at hdet
          have hsub_ne : X 1 1 - u ^ 2 * X 1 0 ≠ 0 :=
            right_ne_zero_of_mul (left_ne_zero_of_mul hdet)
          have hadd_ne : X 1 1 + u ^ 2 * X 1 0 ≠ 0 := right_ne_zero_of_mul hdet
          exact ⟨fun heq ↦ hsub_ne (sub_eq_zero.mpr heq),
            fun heq ↦ hadd_ne (by dsimp only at heq; rw [heq, neg_add_cancel])⟩⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨Matrix.of fun i j ↦
            if i = 0 then (if j = 0 then u⁻¹ * p.2 else u ^ 3 * p.1)
            else (if j = 0 then p.1 else p.2),
          by
            refine ⟨fun i j ↦ ?_, ?_⟩
            · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
                rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
              · rw [permOfPartition_part2, Equiv.swap_apply_left, ht0_val]
                dsimp; field_simp; ring
              · rw [permOfPartition_part2, Equiv.swap_apply_left, Equiv.swap_apply_right, ht0_val]
                dsimp; field_simp; ring
              · rw [permOfPartition_part2, Equiv.swap_apply_right, Equiv.swap_apply_left, ht0_val]
                dsimp; field_simp; ring
              · rw [permOfPartition_part2, Equiv.swap_apply_right]; dsimp; field_simp; ring
            · rw [Matrix.det_fin_two]; dsimp
              have hfac :
                  u⁻¹ * p.2 * p.2 - u ^ 3 * p.1 * p.1 =
                    u⁻¹ * (p.2 - u ^ 2 * p.1) * (p.2 + u ^ 2 * p.1) := by
                field_simp; ring
              rw [hfac]
              refine mul_ne_zero (mul_ne_zero (inv_ne_zero hu) ?_) ?_
              · exact sub_ne_zero.mpr hp.1
              · intro hadd
                exact hp.2 (eq_neg_of_add_eq_zero_left hadd)⟩
      left_inv := fun ⟨X, hlin, _⟩ ↦ by
        have h00 : X 0 0 = u⁻¹ * X 1 1 := by
          have h := sub_eq_zero.mp (hlin 0 0)
          simp only [permOfPartition_part2, Equiv.swap_apply_left, ht0_val] at h
          calc X 0 0 = u * (u⁻¹ * X 0 0) := by field_simp
            _ = u * (u⁻¹ ^ 2 * X 1 1) := by rw [h]
            _ = u⁻¹ * X 1 1 := by field_simp
        have h01 : X 0 1 = u ^ 3 * X 1 0 := by
          have h := sub_eq_zero.mp (hlin 0 1)
          simp only [permOfPartition_part2, Equiv.swap_apply_left, Equiv.swap_apply_right,
            ht0_val] at h
          calc X 0 1 = u * (u⁻¹ * X 0 1) := by field_simp
            _ = u * (u ^ 2 * X 1 0) := by rw [h]
            _ = u ^ 3 * X 1 0 := by ring
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01]
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp }
  rw [Nat.card_congr hrow_equiv]
  by_cases hchar : ringChar F = 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hchar).elim]
    have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
    have hneg : ∀ y : F, -y = y := fun y ↦
      neg_eq_iff_add_eq_zero.mpr (by linear_combination y * h2)
    let eChar2 : {p : F × F // P p} ≃ F × Fˣ :=
      { toFun := fun ⟨p, hp⟩ ↦ (p.1, Units.mk0 (p.2 - u ^ 2 * p.1) (sub_ne_zero.mpr hp.1))
        invFun := fun q ↦
          ⟨(q.1, (q.2 : F) + u ^ 2 * q.1),
            ⟨by simp [Units.ne_zero q.2], by rw [hneg]; simp [Units.ne_zero q.2]⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    rw [Nat.card_congr eChar2, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hchar h).elim]
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    have hc_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    let eCharOdd : {p : F × F // P p} ≃ Fˣ × Fˣ :=
      { toFun := fun ⟨p, hp⟩ ↦
          (Units.mk0 (p.2 - u ^ 2 * p.1) (sub_ne_zero.mpr hp.1),
            Units.mk0 (p.2 + u ^ 2 * p.1)
              (fun hadd ↦ hp.2 (eq_neg_of_add_eq_zero_left hadd)))
        invFun := fun q ↦
          ⟨((2 * u ^ 2)⁻¹ * ((q.2 : F) - (q.1 : F)), 2⁻¹ * ((q.1 : F) + (q.2 : F))),
            by
              have hsub :
                  2⁻¹ * ((q.1 : F) + (q.2 : F)) -
                    u ^ 2 * ((2 * u ^ 2)⁻¹ * ((q.2 : F) - (q.1 : F))) = (q.1 : F) := by
                field_simp; ring
              have hadd :
                  2⁻¹ * ((q.1 : F) + (q.2 : F)) +
                    u ^ 2 * ((2 * u ^ 2)⁻¹ * ((q.2 : F) - (q.1 : F))) = (q.2 : F) := by
                field_simp; ring
              exact ⟨fun heq ↦ Units.ne_zero q.1
                  (by dsimp only at heq; rw [← hsub, heq, sub_self]),
                fun heq ↦ Units.ne_zero q.2
                  (by dsimp only at heq; rw [← hadd, heq, neg_add_cancel])⟩⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by
          ext <;> simp only [Units.val_mk0] <;> (field_simp; ring)
        right_inv := fun ⟨q₁, q₂⟩ ↦ by
          ext <;> simp only [Units.val_mk0] <;> (field_simp; ring) }
    rw [Nat.card_congr eCharOdd, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units, sq]

/-- Contribution `B({2})` of the transposition partition `{2}` over a finite field `F`. -/
theorem partitionContribution_part2 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part2 =
      if ringChar F = 2 then
        (Fintype.card F : ℚ) * (Fintype.card F - 1 : ℚ) ^ 2 / 2
      else
        (Fintype.card F - 1 : ℚ) ^ 3 / 2 := by
  classical
  rw [partitionContribution_eq_sum, partitionDenom_part2]
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let S : Finset (Fin 2 → Fˣ) := Finset.univ.filter fun t : Fin 2 → Fˣ ↦ t 0 * t 1 = 1
  have hcard_S : S.card = q - 1 := by
    have hcard := natCard_torus_mul_eq_one F
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    exact hcard
  have hsum :
      (∑ t : Fin 2 → Fˣ, (fixedMatrixCount F part2 t : ℚ)) =
        ∑ t ∈ S, (fixedMatrixCount F part2 t : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun t _ hnot ↦ ?_
    have hne : t 0 * t 1 ≠ 1 := by simpa [S] using hnot
    rw [fixedMatrixCount_part2_eq_zero_of_mul_ne_one F hne, Nat.cast_zero]
  rw [hsum]
  by_cases hchar : ringChar F = 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hchar).elim]
    have hEach : ∀ t ∈ S, (fixedMatrixCount F part2 t : ℚ) = (q : ℚ) * (q - 1 : ℚ) := by
      intro t ht
      rw [fixedMatrixCount_part2_of_mul_eq_one F (Finset.mem_filter.mp ht).2,
        ite_eq_left_iff.mpr fun h ↦ (h hchar).elim, Nat.cast_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, hcard_S,
      Nat.cast_sub (by omega), Nat.cast_one]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hchar h).elim]
    have hEach : ∀ t ∈ S, (fixedMatrixCount F part2 t : ℚ) = (q - 1 : ℚ) ^ 2 := by
      intro t ht
      rw [fixedMatrixCount_part2_of_mul_eq_one F (Finset.mem_filter.mp ht).2,
        ite_eq_right_iff.mpr fun h ↦ (hchar h).elim, Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, hcard_S,
      Nat.cast_sub (by omega), Nat.cast_one]
    ring

/-! ### 4. Normalized Burnside sum across all four characteristic and divisibility cases -/

/-- Closed-form normalized Burnside sum `(B({1, 1}) + B({2})) / (q - 1)^2` for `n = 2` over any
finite field `F` across all four cases of `ringChar F = 2` and `3 ∣ (q - 1)`. -/
theorem sum_partitionContribution_div_dim_two (F : Type u) [Field F] [Fintype F] :
    (∑ μ : (2 : ℕ).Partition, partitionContribution F μ) /
        ((Fintype.card F - 1 : ℚ) ^ 2) =
      if ringChar F = 2 then
        if 3 ∣ Fintype.card F - 1 then
          (Fintype.card F + 1 : ℚ) ^ 2 / 2 + 1 / 2
        else
          (Fintype.card F + 1 : ℚ) ^ 2 / 2 - 1 / 2
      else
        if 3 ∣ Fintype.card F - 1 then
          (Fintype.card F + 1 : ℚ) ^ 2 / 2
        else
          (Fintype.card F + 1 : ℚ) ^ 2 / 2 - 1 := by
  have hsum_part :
      (∑ μ : (2 : ℕ).Partition, partitionContribution F μ) =
        partitionContribution F part11 + partitionContribution F part2 := by
    rw [univ_partition_two, Finset.sum_pair part11_ne_part2]
  rw [hsum_part, partitionContribution_part11 F, partitionContribution_part2 F]
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1_ne : (q - 1 : ℚ) ≠ 0 := by
    have hq_cast : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  by_cases hchar : ringChar F = 2 <;> by_cases hdvd : 3 ∣ q - 1 <;>
    simp only [hchar, hdvd, ↓reduceIte] <;>
    (field_simp [hq1_ne]; ring)

/-- Normalized Burnside sum for `n = 2` when `ringChar F = 2` and `3 ∣ (q - 1)`. -/
theorem sum_partitionContribution_div_dim_two_of_char_two_of_dvd
    (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 2) (hdvd : 3 ∣ Fintype.card F - 1) :
    (∑ μ : (2 : ℕ).Partition, partitionContribution F μ) /
        ((Fintype.card F - 1 : ℚ) ^ 2) =
      (Fintype.card F + 1 : ℚ) ^ 2 / 2 + 1 / 2 := by
  rw [sum_partitionContribution_div_dim_two F]
  simp [hchar, hdvd]

/-- Normalized Burnside sum for `n = 2` when `ringChar F = 2` and `¬ 3 ∣ (q - 1)`. -/
theorem sum_partitionContribution_div_dim_two_of_char_two_of_not_dvd
    (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 2) (hdvd : ¬ 3 ∣ Fintype.card F - 1) :
    (∑ μ : (2 : ℕ).Partition, partitionContribution F μ) /
        ((Fintype.card F - 1 : ℚ) ^ 2) =
      (Fintype.card F + 1 : ℚ) ^ 2 / 2 - 1 / 2 := by
  rw [sum_partitionContribution_div_dim_two F]
  simp [hchar, hdvd]

/-- Normalized Burnside sum for `n = 2` when `ringChar F ≠ 2` and `3 ∣ (q - 1)`. -/
theorem sum_partitionContribution_div_dim_two_of_char_ne_two_of_dvd
    (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hdvd : 3 ∣ Fintype.card F - 1) :
    (∑ μ : (2 : ℕ).Partition, partitionContribution F μ) /
        ((Fintype.card F - 1 : ℚ) ^ 2) =
      (Fintype.card F + 1 : ℚ) ^ 2 / 2 := by
  rw [sum_partitionContribution_div_dim_two F]
  simp [hchar, hdvd]

/-- Normalized Burnside sum for `n = 2` when `ringChar F ≠ 2` and `¬ 3 ∣ (q - 1)`. -/
theorem sum_partitionContribution_div_dim_two_of_char_ne_two_of_not_dvd
    (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hdvd : ¬ 3 ∣ Fintype.card F - 1) :
    (∑ μ : (2 : ℕ).Partition, partitionContribution F μ) /
        ((Fintype.card F - 1 : ℚ) ^ 2) =
      (Fintype.card F + 1 : ℚ) ^ 2 / 2 - 1 := by
  rw [sum_partitionContribution_div_dim_two F]
  simp [hchar, hdvd]

/-- Number of isomorphism classes of `2`-dimensional idempotent evolution algebras over any finite
field `F` across all four characteristic and divisibility regimes. -/
theorem numIsoClasses_dim_two (F : Type u) [Field F] [Fintype F] :
    (numIsoClasses 2 F : ℚ) =
      if ringChar F = 2 then
        if 3 ∣ Fintype.card F - 1 then
          (Fintype.card F + 1 : ℚ) ^ 2 / 2 + 1 / 2
        else
          (Fintype.card F + 1 : ℚ) ^ 2 / 2 - 1 / 2
      else
        if 3 ∣ Fintype.card F - 1 then
          (Fintype.card F + 1 : ℚ) ^ 2 / 2
        else
          (Fintype.card F + 1 : ℚ) ^ 2 / 2 - 1 := by
  rw [numIsoClasses_eq_sum_partitionContribution 2 F, sum_partitionContribution_div_dim_two F]

/-- Number of isomorphism classes of `2`-dimensional idempotent evolution algebras when
`ringChar F = 2` and `3 ∣ (Fintype.card F - 1)`. -/
theorem numIsoClasses_dim_two_of_char_two_of_dvd
    (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 2) (hdvd : 3 ∣ Fintype.card F - 1) :
    (numIsoClasses 2 F : ℚ) = (Fintype.card F + 1 : ℚ) ^ 2 / 2 + 1 / 2 := by
  rw [numIsoClasses_eq_sum_partitionContribution 2 F,
    sum_partitionContribution_div_dim_two_of_char_two_of_dvd F hchar hdvd]

/-- Number of isomorphism classes of `2`-dimensional idempotent evolution algebras when
`ringChar F = 2` and `¬ 3 ∣ (Fintype.card F - 1)`. -/
theorem numIsoClasses_dim_two_of_char_two_of_not_dvd
    (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 2) (hdvd : ¬ 3 ∣ Fintype.card F - 1) :
    (numIsoClasses 2 F : ℚ) = (Fintype.card F + 1 : ℚ) ^ 2 / 2 - 1 / 2 := by
  rw [numIsoClasses_eq_sum_partitionContribution 2 F,
    sum_partitionContribution_div_dim_two_of_char_two_of_not_dvd F hchar hdvd]

/-- Number of isomorphism classes of `2`-dimensional idempotent evolution algebras when
`ringChar F ≠ 2` and `3 ∣ (Fintype.card F - 1)`. -/
theorem numIsoClasses_dim_two_of_char_ne_two_of_dvd
    (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hdvd : 3 ∣ Fintype.card F - 1) :
    (numIsoClasses 2 F : ℚ) = (Fintype.card F + 1 : ℚ) ^ 2 / 2 := by
  rw [numIsoClasses_eq_sum_partitionContribution 2 F,
    sum_partitionContribution_div_dim_two_of_char_ne_two_of_dvd F hchar hdvd]

/-- Number of isomorphism classes of `2`-dimensional idempotent evolution algebras when
`ringChar F ≠ 2` and `¬ 3 ∣ (Fintype.card F - 1)`. -/
theorem numIsoClasses_dim_two_of_char_ne_two_of_not_dvd
    (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hdvd : ¬ 3 ∣ Fintype.card F - 1) :
    (numIsoClasses 2 F : ℚ) = (Fintype.card F + 1 : ℚ) ^ 2 / 2 - 1 := by
  rw [numIsoClasses_eq_sum_partitionContribution 2 F,
    sum_partitionContribution_div_dim_two_of_char_ne_two_of_not_dvd F hchar hdvd]

/-- Over `ZMod 2` (`p = 2, 3 ∤ 1`), there are `4` isomorphism classes of `2`-dimensional
idempotent evolution algebras. -/
theorem numIsoClasses_dim_two_zmod2 : numIsoClasses 2 (ZMod 2) = 4 := by
  have hchar : ringChar (ZMod 2) = 2 := ringChar.eq (ZMod 2) 2
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hdvd : ¬ 3 ∣ Fintype.card (ZMod 2) - 1 := by rw [hcard]; decide
  have hrat := numIsoClasses_dim_two_of_char_two_of_not_dvd (ZMod 2) hchar hdvd
  rw [hcard] at hrat
  have hrat' : (numIsoClasses 2 (ZMod 2) : ℚ) = 4 := by linear_combination hrat
  exact_mod_cast hrat'

/-- Over `GaloisField 2 2` (`p = 2, 3 ∣ 3`), there are `13` isomorphism classes of `2`-dimensional
idempotent evolution algebras. -/
theorem numIsoClasses_dim_two_galoisField_2_2 : numIsoClasses 2 (GaloisField 2 2) = 13 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hchar : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  have hdvd : 3 ∣ Fintype.card (GaloisField 2 2) - 1 := by rw [hcard]
  have hrat := numIsoClasses_dim_two_of_char_two_of_dvd (GaloisField 2 2) hchar hdvd
  rw [hcard] at hrat
  have hrat' : (numIsoClasses 2 (GaloisField 2 2) : ℚ) = 13 := by linear_combination hrat
  exact_mod_cast hrat'

/-- Over `ZMod 3` (`p = 3 ≠ 2, 3 ∤ 2`), there are `7` isomorphism classes of `2`-dimensional
idempotent evolution algebras. -/
theorem numIsoClasses_dim_two_zmod3 : numIsoClasses 2 (ZMod 3) = 7 := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ringChar.eq (ZMod 3) 3]; decide
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hdvd : ¬ 3 ∣ Fintype.card (ZMod 3) - 1 := by rw [hcard]; decide
  have hrat := numIsoClasses_dim_two_of_char_ne_two_of_not_dvd (ZMod 3) hchar hdvd
  rw [hcard] at hrat
  have hrat' : (numIsoClasses 2 (ZMod 3) : ℚ) = 7 := by linear_combination hrat
  exact_mod_cast hrat'

/-- Over `ZMod 7` (`p = 7 ≠ 2, 3 ∣ 6`), there are `32` isomorphism classes of `2`-dimensional
idempotent evolution algebras. -/
theorem numIsoClasses_dim_two_zmod7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    numIsoClasses 2 (ZMod 7) = 32 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : ringChar (ZMod 7) ≠ 2 := by rw [ringChar.eq (ZMod 7) 7]; decide
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hdvd : 3 ∣ Fintype.card (ZMod 7) - 1 := by rw [hcard]; decide
  have hrat := numIsoClasses_dim_two_of_char_ne_two_of_dvd (ZMod 7) hchar hdvd
  rw [hcard] at hrat
  have hrat' : (numIsoClasses 2 (ZMod 7) : ℚ) = 32 := by linear_combination hrat
  exact_mod_cast hrat'

end Papers.arxiv_2310_12368
