module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2312_09934.Defs

import Mathlib.Tactic

/-!
# Idempotents, Nilpotents, Unit Equivalence, and Graph `H` in `Z₂*(M₂(F))`

This module formalizes the first part of Section 2 of Masalkar–Khairnar–Lande–Kadam,
*"On spectrum of the zero-divisor graph of matrix ring"* (`arXiv:2312.09934v1`, lines 67–226):
the complete classification of nonzero idempotent and nilpotent matrices in `Z₂*(M₂(F))`, the
two-sided unit equivalence relation `A ~ B ↔ (∃ U ∈ GL₂(F), A = U B) ∧ (∃ V ∈ GL₂(F), A = B V)`,
the projective rank-one parametrization `(p, q) ∈ ℙ¹(F) × ℙ¹(F)`, the `(n + 2)²` equivalence
classes of cardinality `n = |F| - 1`, the two-way count `|Z₂*(M₂(F))| = n(n + 2)²`, the graph
isomorphisms between `projLineGraph F` and the two-sided unit-equivalence modular quotient graph
(and the induced idempotent/nilpotent subgraph when `|F| = 2`), and the exact vertex degrees
`2n + 3` (idempotent classes) and `2n + 2` (nilpotent classes) together with the repaired
fiber-`S_j` nilpotent `N_{-a_j}`.

## Main declarations

- **Idempotent and nilpotent classifications**: `IsStandardIdempotent`,
  `mem_twoSidedNonZeroZeroDivisors_and_sq_eq_self_iff`, `IsStandardNilpotent`,
  `mem_twoSidedNonZeroZeroDivisors_and_sq_eq_zero_iff`.
- **Rank-one parametrization and unit-equivalence classes**:
  `existsUnique_smul_rankOneMat_of_mem`, `twoSidedUnitRel_rankOneMat_iff`,
  `existsUnique_rankOneMat_twoSidedUnitRel`, `twoSidedUnitRel_class_representatives`.
- **Fiber cardinalities and two-way zero-divisor count**:
  `twoSidedUnitRel_fiber_eq_smul_set`, `card_twoSidedUnitRel_fiber`,
  `card_unitEquivQuotient`, `card_twoSidedNonZeroZeroDivisors_eq`,
  `card_twoSidedNonZeroZeroDivisors_eq_ambient_sub`, `card_generalLinearGroup_fin_two`.
- **Graph isomorphisms, degrees, and `S_j` nilpotent witness**:
  `projLineGraphIsoModularQuotient`, `projLineGraphIsoIdemNilpInducedOfCardTwo`,
  `card_idemNilpSubgraph_zmod_three_ne`, `degree_projLineGraph_of_ne`,
  `degree_projLineGraph_of_eq`, `degree_modularQuotient_of_not_sq_zero`,
  `degree_modularQuotient_of_sq_zero`, `matE_neg_one_mul_matNk_one_ne_zero`,
  `matE_neg_one_mul_matNk_neg_one_eq_zero`.

## Source correspondence

Corresponds to `Spectra_paper_cco.tex` (`arXiv:2312.09934v1`,
Section 2, lines 67–226):
- `\label{lemma2.1}`: `IsStandardIdempotent`,
  `mem_twoSidedNonZeroZeroDivisors_and_sq_eq_self_iff`.
- `\label{lemma2.3}`: `IsStandardNilpotent`,
  `mem_twoSidedNonZeroZeroDivisors_and_sq_eq_zero_iff`.
- `\label{lemma2.5}`: `existsUnique_smul_rankOneMat_of_mem`, `twoSidedUnitRel_rankOneMat_iff`,
  `existsUnique_rankOneMat_twoSidedUnitRel`, `twoSidedUnitRel_class_representatives`.
- `\label{2.6}` and two-way count (lines 181–186): `twoSidedUnitRel_fiber_eq_smul_set`,
  `card_twoSidedUnitRel_fiber`, `card_unitEquivQuotient`,
  `card_twoSidedNonZeroZeroDivisors_eq`, `card_twoSidedNonZeroZeroDivisors_eq_ambient_sub`,
  `card_generalLinearGroup_fin_two`.
- Graph `H` isomorphisms, adjacency relations, and regularity (lines 188–226):
  `projLineGraphIsoModularQuotient`, `projLineGraphIsoIdemNilpInducedOfCardTwo`,
  `card_idemNilpSubgraph_zmod_three_ne`, `degree_projLineGraph_of_ne`,
  `degree_projLineGraph_of_eq`, `degree_modularQuotient_of_not_sq_zero`,
  `degree_modularQuotient_of_sq_zero`, `matE_neg_one_mul_matNk_one_ne_zero`,
  `matE_neg_one_mul_matNk_neg_one_eq_zero`.

## Formalization Notes

- **Misprinted nilpotent in `S_j` (lines 193–202, 217–224, 230)**: The paper writes `N_{a_j}` in
  `S_j`, which does not annihilate `E_{-1/a_j}` (`matE_neg_one_mul_matNk_one_ne_zero` on `ZMod 3`);
  the required nilpotent is `N_{-a_j}` (`matNk (-a_j)` / `rankOneMat (some a_j⁻¹) (some a_j⁻¹)`).
- **Vertex set of `H` for `|F| > 2` (line 188)**: The induced subgraph on all nonzero idempotents
  and all nonzero nilpotents has `(n + 2)(2n + 1)` vertices (`20` for `ZMod 3`), agreeing with
  the `(n + 2)²`-vertex equivalence-class quotient graph (`16` for `ZMod 3`) if and only if
  `|F| = 2`.
- **Self-annihilation in nilpotent degrees (lines 208, 215–216, 223)**: In the loopless simple
  graphs `projLineGraph F` and `classQuotientGraph F`, idempotent classes have degree `2n + 3`
  while nilpotent classes have degree `2n + 2` (the paper counts `x` itself in `N(x)` when
  `x² = 0`).
-/

namespace Papers.arxiv_2312_09934

public section

open PaperLib

section IdempotentNilpotentClassification

variable {F : Type*} [Field F]

/-- Predicate asserting that `A : Matrix (Fin 2) (Fin 2) F` is one of the seven standard
idempotent normal forms of Lemma 2.1. -/
def IsStandardIdempotent (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A = matE0 ∨ A = matEUp0 ∨
  (∃ a : F, a ≠ 0 ∧ (A = matE a ∨ A = matEUp a ∨ A = matF a ∨ A = matFUp a)) ∨
  (∃ i j : F, i ≠ 0 ∧ i ≠ 1 ∧ j ≠ 0 ∧ A = matEij i j)

/-- Predicate asserting that `A : Matrix (Fin 2) (Fin 2) F` is one of the three standard
nilpotent normal forms of Lemma 2.3. -/
def IsStandardNilpotent (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  (∃ a : F, a ≠ 0 ∧ (A = a • matN ∨ A = a • matM)) ∨
  (∃ a k : F, a ≠ 0 ∧ k ≠ 0 ∧ A = a • matNk k)

omit [Field F] in
private lemma matrix_fin_two_eq_of_entries (A B : Matrix (Fin 2) (Fin 2) F)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [h00, h01, h10, h11]

private lemma isStandardIdempotent_mem_and_sq {A : Matrix (Fin 2) (Fin 2) F}
    (hA : IsStandardIdempotent A) :
    A ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ∧ A * A = A := by
  rcases hA with rfl | rfl | ⟨a, _, rfl | rfl | rfl | rfl⟩ | ⟨i, j, _, _, hj, rfl⟩
  · exact ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨matE0_ne_zero, by rw [Matrix.det_fin_two]; simp⟩, matE0_sq⟩
  · exact ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨matEUp0_ne_zero, by rw [Matrix.det_fin_two]; simp⟩, matEUp0_sq⟩
  · exact ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨matE_ne_zero a, by rw [Matrix.det_fin_two]; simp⟩, matE_sq a⟩
  · exact ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨matEUp_ne_zero a, by rw [Matrix.det_fin_two]; simp⟩, matEUp_sq a⟩
  · exact ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨matF_ne_zero a, by rw [Matrix.det_fin_two]; simp⟩, matF_sq a⟩
  · exact ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
      ⟨matFUp_ne_zero a, by rw [Matrix.det_fin_two]; simp⟩, matFUp_sq a⟩
  · refine ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨matEij_ne_zero i j, ?_⟩, matEij_sq hj⟩
    rw [Matrix.det_fin_two]
    simp only [matEij_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hj]
    ring

/-- **Lemma 2.1**: A matrix `A : Matrix (Fin 2) (Fin 2) F` is a nonzero
idempotent zero-divisor (`A ∈ Z₂*(M₂(F))` and `A * A = A`) if and only if it belongs to one of the
seven normal forms `E₀`, `E⁰`, `E_a`, `E^a`, `F_a`, `F^a` (`a ≠ 0`), or `E_{ij}` (`i ≠ 0, 1`,
`j ≠ 0`). -/
theorem mem_twoSidedNonZeroZeroDivisors_and_sq_eq_self_iff (A : Matrix (Fin 2) (Fin 2) F) :
    A ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ∧ A * A = A ↔
      IsStandardIdempotent A := by
  refine ⟨fun ⟨hmem, hsq⟩ ↦ ?_, isStandardIdempotent_mem_and_sq⟩
  obtain ⟨hne, hdet⟩ := Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mp hmem
  set a : F := A 0 0
  set b : F := A 0 1
  set c : F := A 1 0
  set d : F := A 1 1
  have h00 : a * a + b * c = a := by
    simpa [a, b, c, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 0) 0
  have h01 : a * b + b * d = b := by
    simpa [a, b, d, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 0) 1
  have h10 : c * a + d * c = c := by
    simpa [a, c, d, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 1) 0
  have h11 : c * b + d * d = d := by
    simpa [b, c, d, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 1) 1
  have hbc : b * c = a * d := by
    rw [Matrix.det_fin_two] at hdet
    exact (sub_eq_zero.mp hdet).symm
  have htr : a + d = 1 := by
    by_contra htr
    have htr' : a + d - 1 ≠ 0 := sub_ne_zero.mpr htr
    have ha0 : a = 0 := (mul_eq_zero.mp (by linear_combination h00 - hbc)).resolve_right htr'
    have hb0 : b = 0 := (mul_eq_zero.mp (by linear_combination h01)).resolve_right htr'
    have hc0 : c = 0 := (mul_eq_zero.mp (by linear_combination h10)).resolve_right htr'
    have hd0 : d = 0 := (mul_eq_zero.mp (by linear_combination h11 - hbc)).resolve_right htr'
    exact hne (matrix_fin_two_eq_of_entries A 0 ha0 hb0 hc0 hd0)
  have hd : d = 1 - a := eq_sub_of_add_eq' htr
  have hbc_a : b * c = a * (1 - a) := by rw [hbc, hd]
  by_cases ha0 : a = 0
  · rw [ha0, sub_zero] at hd
    rw [ha0, zero_mul] at hbc_a
    rcases mul_eq_zero.mp hbc_a with hb0 | hc0
    · by_cases hc0 : c = 0
      · exact Or.inl (matrix_fin_two_eq_of_entries A matE0
          (by simp [a, ha0]) (by simp [b, hb0]) (by simp [c, hc0]) (by simp [d, hd]))
      · exact Or.inr (Or.inr (Or.inl ⟨c, hc0, Or.inl
          (matrix_fin_two_eq_of_entries A (matE c)
            (by simp [a, ha0]) (by simp [b, hb0]) (by simp [c]) (by simp [d, hd]))⟩))
    · by_cases hb0 : b = 0
      · exact Or.inl (matrix_fin_two_eq_of_entries A matE0
          (by simp [a, ha0]) (by simp [b, hb0]) (by simp [c, hc0]) (by simp [d, hd]))
      · exact Or.inr (Or.inr (Or.inl ⟨b, hb0, Or.inr (Or.inr (Or.inr
          (matrix_fin_two_eq_of_entries A (matFUp b)
            (by simp [a, ha0]) (by simp [b]) (by simp [c, hc0]) (by simp [d, hd]))))⟩))
  · by_cases ha1 : a = 1
    · rw [ha1, sub_self] at hd
      rw [ha1, sub_self, mul_zero] at hbc_a
      rcases mul_eq_zero.mp hbc_a with hb0 | hc0
      · by_cases hc0 : c = 0
        · exact Or.inr (Or.inl (matrix_fin_two_eq_of_entries A matEUp0
            (by simp [a, ha1]) (by simp [b, hb0]) (by simp [c, hc0]) (by simp [d, hd])))
        · exact Or.inr (Or.inr (Or.inl ⟨c, hc0, Or.inr (Or.inr (Or.inl
            (matrix_fin_two_eq_of_entries A (matF c)
              (by simp [a, ha1]) (by simp [b, hb0]) (by simp [c]) (by simp [d, hd]))))⟩))
      · by_cases hb0 : b = 0
        · exact Or.inr (Or.inl (matrix_fin_two_eq_of_entries A matEUp0
            (by simp [a, ha1]) (by simp [b, hb0]) (by simp [c, hc0]) (by simp [d, hd])))
        · exact Or.inr (Or.inr (Or.inl ⟨b, hb0, Or.inr (Or.inl
            (matrix_fin_two_eq_of_entries A (matEUp b)
              (by simp [a, ha1]) (by simp [b]) (by simp [c, hc0]) (by simp [d, hd])))⟩))
    · have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
      have hbc_ne : b * c ≠ 0 := by rw [hbc_a]; exact mul_ne_zero ha0 h1a
      have hb0 : b ≠ 0 := left_ne_zero_of_mul hbc_ne
      have hc0 : c ≠ 0 := right_ne_zero_of_mul hbc_ne
      refine Or.inr (Or.inr (Or.inr ⟨a, a / c, ha0, ha1, div_ne_zero ha0 hc0, ?_⟩))
      refine matrix_fin_two_eq_of_entries A (matEij a (a / c))
        (by simp [a]) ?_ ?_ (by simp [d, hd])
      · simp only [matEij_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change b = a / c * (1 - a)
        rw [div_mul_eq_mul_div, ← hbc_a, mul_div_cancel_right₀ b hc0]
      · simp only [c, matEij_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, div_div_cancel₀ ha0]

private lemma isStandardNilpotent_mem_and_sq {A : Matrix (Fin 2) (Fin 2) F}
    (hA : IsStandardNilpotent A) :
    A ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ∧ A * A = 0 := by
  rcases hA with ⟨a, ha, rfl | rfl⟩ | ⟨a, k, ha, hk, rfl⟩
  · refine ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact smul_ne_zero ha matN_ne_zero
    · rw [Matrix.det_fin_two]; simp
    · rw [Matrix.smul_mul, Matrix.mul_smul, matN_sq, smul_zero, smul_zero]
  · refine ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact smul_ne_zero ha matM_ne_zero
    · rw [Matrix.det_fin_two]; simp
    · rw [Matrix.smul_mul, Matrix.mul_smul, matM_sq, smul_zero, smul_zero]
  · refine ⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact smul_ne_zero ha (matNk_ne_zero k)
    · rw [Matrix.det_fin_two]
      simp only [Matrix.smul_apply, matNk_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp [hk]
      ring
    · rw [Matrix.smul_mul, Matrix.mul_smul, matNk_sq hk, smul_zero, smul_zero]

/-- **Lemma 2.3**: A matrix `A : Matrix (Fin 2) (Fin 2) F` is a nonzero
nilpotent zero-divisor (`A ∈ Z₂*(M₂(F))` and `A * A = 0`) if and only if it has the form `a • N`,
`a • M`, or `a • N_k` for nonzero scalars `a, k ∈ F \ {0}`. -/
theorem mem_twoSidedNonZeroZeroDivisors_and_sq_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) F) :
    A ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ∧ A * A = 0 ↔
      IsStandardNilpotent A := by
  refine ⟨fun ⟨hmem, hsq⟩ ↦ ?_, isStandardNilpotent_mem_and_sq⟩
  obtain ⟨hne, _⟩ := Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mp hmem
  set a : F := A 0 0
  set b : F := A 0 1
  set c : F := A 1 0
  set d : F := A 1 1
  have h00 : a * a + b * c = 0 := by
    simpa [a, b, c, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 0) 0
  have h01 : a * b + b * d = 0 := by
    simpa [a, b, d, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 0) 1
  have h10 : c * a + d * c = 0 := by
    simpa [a, c, d, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 1) 0
  have h11 : c * b + d * d = 0 := by
    simpa [b, c, d, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 1) 1
  have htr : a + d = 0 := by
    by_contra htr
    have hb0 : b = 0 := (mul_eq_zero.mp (by linear_combination h01)).resolve_right htr
    have hc0 : c = 0 := (mul_eq_zero.mp (by linear_combination h10)).resolve_right htr
    have ha0 : a = 0 := mul_self_eq_zero.mp (by linear_combination h00 - c * hb0)
    have hd0 : d = 0 := mul_self_eq_zero.mp (by linear_combination h11 - b * hc0)
    exact hne (matrix_fin_two_eq_of_entries A 0 ha0 hb0 hc0 hd0)
  have hd : d = -a := eq_neg_of_add_eq_zero_right htr
  have hbc : b * c = -(a * a) := eq_neg_of_add_eq_zero_right h00
  by_cases ha0 : a = 0
  · rw [ha0, neg_zero] at hd
    rw [ha0, zero_mul, neg_zero] at hbc
    rcases mul_eq_zero.mp hbc with hb0 | hc0
    · have hc0 : c ≠ 0 := fun hc ↦ hne (matrix_fin_two_eq_of_entries A 0 ha0 hb0 hc hd)
      refine Or.inl ⟨c, hc0, Or.inr (matrix_fin_two_eq_of_entries A (c • matM)
        (by simp [a, ha0]) (by simp [b, hb0]) (by simp [c]) (by simp [d, hd]))⟩
    · have hb0 : b ≠ 0 := fun hb ↦ hne (matrix_fin_two_eq_of_entries A 0 ha0 hb hc0 hd)
      refine Or.inl ⟨b, hb0, Or.inl (matrix_fin_two_eq_of_entries A (b • matN)
        (by simp [a, ha0]) (by simp [b]) (by simp [c, hc0]) (by simp [d, hd]))⟩
  · have hbc_ne : b * c ≠ 0 := by rw [hbc]; exact neg_ne_zero.mpr (mul_ne_zero ha0 ha0)
    have hb0 : b ≠ 0 := left_ne_zero_of_mul hbc_ne
    have hk0 : b / a ≠ 0 := div_ne_zero hb0 ha0
    refine Or.inr ⟨a, b / a, ha0, hk0, matrix_fin_two_eq_of_entries A (a • matNk (b / a))
      ?_ ?_ ?_ ?_⟩
    · simp [a]
    · simp [b, mul_div_cancel₀ b ha0]
    · simp only [Matrix.smul_apply, matNk_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul, inv_div]
      apply mul_left_cancel₀ hb0
      calc
        b * c = -(a * a) := hbc
        _ = b * (a * -(a / b)) := by field_simp [hb0]
    · simp only [Matrix.smul_apply, matNk_apply, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_neg, mul_one]
      exact hd

private lemma field_pow_eq_zero {K : Type*} [Field K] : ∀ {x : K} {k : ℕ}, x ^ k = 0 → x = 0
  | _, 0, h => by simp at h
  | x, k + 1, h => by
    rw [pow_succ, mul_eq_zero] at h
    exact h.elim (@field_pow_eq_zero K _ x k) id

/-- Over a field `F`, a `2 × 2` matrix `A` is nilpotent (`IsNilpotent A`) if and only if
`A * A = 0`. -/
theorem isNilpotent_iff_sq_eq_zero (A : Matrix (Fin 2) (Fin 2) F) :
    IsNilpotent A ↔ A * A = 0 := by
  refine ⟨?_, fun h ↦ ⟨2, by simpa [sq] using h⟩⟩
  rintro ⟨m, hm⟩
  have hch : A * A - Matrix.trace A • A + A.det • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hdet0 : A.det = 0 := by
    have hpow : A.det ^ m = 0 := by
      rw [← Matrix.det_pow, hm, Matrix.det_zero]
    exact field_pow_eq_zero hpow
  rw [hdet0, zero_smul, add_zero, sub_eq_zero] at hch
  have hpow_tr : ∀ k : ℕ, 1 ≤ k → A ^ k = (Matrix.trace A) ^ (k - 1) • A := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have ih' := ih (by omega)
        have hexp : k - 1 + 1 = k := by omega
        calc
          A ^ (k + 1) = A ^ k * A := pow_succ A k
          _ = ((Matrix.trace A) ^ (k - 1) • A) * A := by rw [ih']
          _ = (Matrix.trace A) ^ (k - 1) • (A * A) := Matrix.smul_mul _ A A
          _ = (Matrix.trace A) ^ (k - 1) • (Matrix.trace A • A) := by rw [hch]
          _ = (Matrix.trace A) ^ k • A := by
            rw [smul_smul, ← pow_succ, hexp]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [pow_zero] at hm
    have h01 := congrFun (congrFun hm 0) 0
    simp at h01
  · have htrA : (Matrix.trace A) ^ (m - 1) • A = 0 := by
      rw [← hpow_tr m (by omega), hm]
    rcases eq_or_ne A 0 with rfl | hAne
    · simp
    · obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, A i j ≠ 0 := by
        by_contra h
        push Not at h
        exact hAne (Matrix.ext h)
      have hij0 := congrFun (congrFun htrA i) j
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, mul_eq_zero] at hij0
      have htr0 : Matrix.trace A = 0 := field_pow_eq_zero (hij0.resolve_right hij)
      rw [htr0, zero_smul] at hch
      exact hch

end IdempotentNilpotentClassification

section UnitEquivalenceAndRankOne

variable {F : Type*} [Field F]

/-- Every matrix `a • rankOneMat p q` with `a ≠ 0` belongs to `Z₂*(M₂(F))`. -/
theorem smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors {a : F} (ha : a ≠ 0) (p q : Option F) :
    a • rankOneMat p q ∈
      Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) := by
  refine Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
    ⟨smul_ne_zero ha (rankOneMat_ne_zero p q), ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, rankOneMat_det, mul_zero]

private lemma projColVec_ne_zero (p : Option F) : projColVec p ≠ 0 := by
  cases p <;> intro h
  · have h1 := congrFun h 1; simp at h1
  · have h0 := congrFun h 0; simp at h0

private lemma projRowVec_ne_zero (q : Option F) : projRowVec q ≠ 0 := by
  cases q <;> intro h
  · have h0 := congrFun h 0; simp at h0
  · have h1 := congrFun h 1; simp at h1

private lemma smul_projColVec_inj {a₁ a₂ : F} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) {p₁ p₂ : Option F}
    (h : a₁ • projColVec p₁ = a₂ • projColVec p₂) : p₁ = p₂ := by
  cases p₁ with
  | none =>
    cases p₂ with
    | none => rfl
    | some b =>
      have h0 := congrFun h 0
      simp only [Pi.smul_apply, projColVec_none, projColVec_some, Matrix.cons_val_zero,
        smul_eq_mul, mul_zero, mul_one] at h0
      exact absurd h0.symm ha₂
  | some a =>
    cases p₂ with
    | none =>
      have h0 := congrFun h 0
      simp only [Pi.smul_apply, projColVec_some, projColVec_none, Matrix.cons_val_zero,
        smul_eq_mul, mul_one, mul_zero] at h0
      exact absurd h0 ha₁
    | some b =>
      have h0 : a₁ = a₂ := by simpa using congrFun h 0
      have h1 : a₁ * a = a₂ * b := by simpa using congrFun h 1
      subst h0
      exact congrArg some (mul_left_cancel₀ ha₁ h1)

private lemma smul_projRowVec_inj {a₁ a₂ : F} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) {q₁ q₂ : Option F}
    (h : a₁ • projRowVec q₁ = a₂ • projRowVec q₂) : q₁ = q₂ := by
  cases q₁ with
  | none =>
    cases q₂ with
    | none => rfl
    | some b =>
      have h1 := congrFun h 1
      simp only [Pi.smul_apply, projRowVec_none, projRowVec_some, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, mul_one] at h1
      exact absurd h1.symm ha₂
  | some a =>
    cases q₂ with
    | none =>
      have h1 := congrFun h 1
      simp only [Pi.smul_apply, projRowVec_some, projRowVec_none, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero] at h1
      exact absurd h1 ha₁
    | some b =>
      have h1 : a₁ = a₂ := by simpa using congrFun h 1
      have h0 : a₁ * (-a) = a₂ * (-b) := by simpa using congrFun h 0
      subst h1
      exact congrArg some (neg_inj.mp (mul_left_cancel₀ ha₁ h0))

/-- Uniqueness of the projective rank-one decomposition `a • rankOneMat p q` (`a ≠ 0`). -/
theorem smul_rankOneMat_inj {a₁ a₂ : F} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    {p₁ q₁ p₂ q₂ : Option F} (h : a₁ • rankOneMat p₁ q₁ = a₂ • rankOneMat p₂ q₂) :
    a₁ = a₂ ∧ p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (projColVec_ne_zero p₁)
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (projRowVec_ne_zero q₁)
  have hrc₀ : a₁ * (projColVec p₁ r₀ * projRowVec q₁ c₀) =
      a₂ * (projColVec p₂ r₀ * projRowVec q₂ c₀) := by
    have h0 := congrFun (congrFun h r₀) c₀
    simpa only [Matrix.smul_apply, rankOneMat_apply, smul_eq_mul] using h0
  have h1_ne : a₁ * (projColVec p₁ r₀ * projRowVec q₁ c₀) ≠ 0 :=
    mul_ne_zero ha₁ (mul_ne_zero hr₀ hc₀)
  have hp2r₀ : projColVec p₂ r₀ ≠ 0 := by
    intro hz
    rw [hz, zero_mul, mul_zero] at hrc₀
    exact h1_ne hrc₀
  have hq2c₀ : projRowVec q₂ c₀ ≠ 0 := by
    intro hz
    rw [hz, mul_zero, mul_zero] at hrc₀
    exact h1_ne hrc₀
  have hp : p₁ = p₂ := by
    refine smul_projColVec_inj (mul_ne_zero ha₁ hc₀) (mul_ne_zero ha₂ hq2c₀) ?_
    ext r
    have hrc := congrFun (congrFun h r) c₀
    simp only [Matrix.smul_apply, rankOneMat_apply, smul_eq_mul, Pi.smul_apply] at hrc ⊢
    linear_combination hrc
  have hq : q₁ = q₂ := by
    refine smul_projRowVec_inj (mul_ne_zero ha₁ hr₀) (mul_ne_zero ha₂ hp2r₀) ?_
    ext c
    have hrc := congrFun (congrFun h r₀) c
    simp only [Matrix.smul_apply, rankOneMat_apply, smul_eq_mul, Pi.smul_apply] at hrc ⊢
    linear_combination hrc
  subst hp hq
  have ha : a₁ = a₂ := by
    apply mul_right_cancel₀ (mul_ne_zero hr₀ hc₀)
    exact hrc₀
  exact ⟨ha, rfl, rfl⟩

/-- Every nonzero two-sided zero-divisor `B ∈ Z₂*(M₂(F))` admits a unique representation
`B = a • rankOneMat p q` with `a ≠ 0` and `(p, q) ∈ ℙ¹(F) × ℙ¹(F)`. -/
theorem existsUnique_smul_rankOneMat_of_mem {B : Matrix (Fin 2) (Fin 2) F}
    (hB : B ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) :
    ∃! t : {a : F // a ≠ 0} × (Option F × Option F), B = t.1.1 • rankOneMat t.2.1 t.2.2 := by
  obtain ⟨hne, hdet⟩ := Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mp hB
  set x : F := B 0 0
  set y : F := B 0 1
  set z : F := B 1 0
  set w : F := B 1 1
  have hxw : x * w = y * z := by
    rw [Matrix.det_fin_two] at hdet
    exact sub_eq_zero.mp hdet
  have hex : ∃ a : F, ∃ ha : a ≠ 0, ∃ p q : Option F, B = a • rankOneMat p q := by
    by_cases hy0 : y = 0
    · by_cases hx0 : x = 0
      · by_cases hw0 : w = 0
        · have hz0 : z ≠ 0 := fun hz ↦ hne (matrix_fin_two_eq_of_entries B 0 hx0 hy0 hz hw0)
          refine ⟨z, hz0, none, none, matrix_fin_two_eq_of_entries B (z • rankOneMat none none)
            ?_ ?_ ?_ ?_⟩
          · exact hx0.trans (by simp)
          · exact hy0.trans (by simp)
          · simp [z]
          · exact hw0.trans (by simp)
        · refine ⟨w, hw0, none, some (-(z / w)),
            matrix_fin_two_eq_of_entries B (w • rankOneMat none (some (-(z / w))))
              ?_ ?_ ?_ ?_⟩
          · exact hx0.trans (by simp)
          · exact hy0.trans (by simp)
          · simp [z, mul_div_cancel₀ z hw0]
          · simp [w]
      · rw [hy0, zero_mul] at hxw
        have hw0 : w = 0 := (mul_eq_zero.mp hxw).resolve_left hx0
        refine ⟨x, hx0, some (z / x), none,
          matrix_fin_two_eq_of_entries B (x • rankOneMat (some (z / x)) none)
            ?_ ?_ ?_ ?_⟩
        · simp [x]
        · exact hy0.trans (by simp)
        · simp [z, mul_div_cancel₀ z hx0]
        · exact hw0.trans (by simp)
    · refine ⟨y, hy0, some (w / y), some (-(x / y)),
        matrix_fin_two_eq_of_entries B (y • rankOneMat (some (w / y)) (some (-(x / y))))
          ?_ ?_ ?_ ?_⟩
      · simp [x, mul_div_cancel₀ x hy0]
      · simp [y]
      · simp only [Matrix.smul_apply, rankOneMat_apply, projColVec_some, projRowVec_some,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul, neg_neg]
        apply mul_left_cancel₀ hy0
        calc
          y * z = x * w := hxw.symm
          _ = y * (y * (w / y * (x / y))) := by field_simp [hy0]
      · simp [w, mul_div_cancel₀ w hy0]
  obtain ⟨a, ha, p, q, hEq⟩ := hex
  refine ⟨⟨⟨a, ha⟩, (p, q)⟩, hEq, fun ⟨⟨a', ha'⟩, (p', q')⟩ hEq' ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := smul_rankOneMat_inj ha ha' (hEq.symm.trans hEq')
  rfl

/-- Characterization of two-sided unit equivalence to a projective rank-one matrix:
`A ~ rankOneMat p q` if and only if `A = a • rankOneMat p q` for some `a ≠ 0`. -/
theorem twoSidedUnitRel_rankOneMat_iff (A : Matrix (Fin 2) (Fin 2) F) (p q : Option F) :
    Ring.twoSidedUnitRel A (rankOneMat p q) ↔
      ∃ a : F, a ≠ 0 ∧ A = a • rankOneMat p q := by
  rw [Ring.twoSidedUnitRel_iff]
  constructor
  · rintro ⟨⟨U, hU⟩, ⟨V, hV⟩⟩
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (projColVec_ne_zero p)
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (projRowVec_ne_zero q)
    let uVec : Fin 2 → F := fun r ↦ ∑ k : Fin 2, U.val r k * projColVec p k
    let vVec : Fin 2 → F := fun c ↦ ∑ k : Fin 2, projRowVec q k * V.val k c
    have hUV : ∀ r c, uVec r * projRowVec q c = projColVec p r * vVec c := by
      intro r c
      have hrc := congrFun (congrFun (hU.symm.trans hV) r) c
      simp only [uVec, vVec, Matrix.mul_apply, rankOneMat_apply, Fin.sum_univ_two] at hrc ⊢
      linear_combination hrc
    have hv0 : vVec c₀ ≠ 0 := by
      intro hv0'
      have h0 : uVec r₀ * projRowVec q c₀ = 0 := by rw [hUV r₀ c₀, hv0', mul_zero]
      rcases mul_eq_zero.mp h0 with hu0 | hq0
      · have hUall : ∀ r, uVec r = 0 := fun r ↦ by
          have hrc₀ : uVec r * projRowVec q c₀ = 0 := by rw [hUV r c₀, hv0', mul_zero]
          exact (mul_eq_zero.mp hrc₀).resolve_right hc₀
        have hinv : (↑U⁻¹ : Matrix (Fin 2) (Fin 2) F) * (U : Matrix (Fin 2) (Fin 2) F) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hcol0 : projColVec p = 0 := by
          calc
            projColVec p = Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) F) (projColVec p) :=
              (Matrix.one_mulVec _).symm
            _ = Matrix.mulVec ((↑U⁻¹ : Matrix (Fin 2) (Fin 2) F) *
                  (U : Matrix (Fin 2) (Fin 2) F)) (projColVec p) := by rw [hinv]
            _ = Matrix.mulVec (↑U⁻¹ : Matrix (Fin 2) (Fin 2) F)
                  (Matrix.mulVec (U : Matrix (Fin 2) (Fin 2) F) (projColVec p)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
            _ = Matrix.mulVec (↑U⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 := by
              congr 1; ext r; exact hUall r
            _ = 0 := Matrix.mulVec_zero _
        exact hr₀ (congrFun hcol0 r₀)
      · exact hc₀ hq0
    have hu_ne : uVec r₀ ≠ 0 := by
      intro hu0
      have h0 : projColVec p r₀ * vVec c₀ = 0 := by rw [← hUV r₀ c₀, hu0, zero_mul]
      exact mul_ne_zero hr₀ hv0 h0
    let a : F := uVec r₀ / projColVec p r₀
    have ha : a ≠ 0 := div_ne_zero hu_ne hr₀
    refine ⟨a, ha, ?_⟩
    ext r c
    have hUr : A r c = uVec r * projRowVec q c := by
      rw [hU]
      simp only [uVec, Matrix.mul_apply, rankOneMat_apply, Fin.sum_univ_two]
      ring
    rw [hUr, Matrix.smul_apply, rankOneMat_apply, smul_eq_mul, ← mul_assoc]
    congr 1
    have h1 := hUV r c₀
    have h2 := hUV r₀ c₀
    dsimp [a]
    apply mul_right_cancel₀ hc₀
    calc
      uVec r * projRowVec q c₀ = projColVec p r * vVec c₀ := h1
      _ = projColVec p r * (uVec r₀ * projRowVec q c₀ / projColVec p r₀) := by
        rw [h2, mul_div_cancel_left₀ _ hr₀]
      _ = uVec r₀ / projColVec p r₀ * projColVec p r * projRowVec q c₀ := by
        ring
  · rintro ⟨a, ha, rfl⟩
    let u : (Matrix (Fin 2) (Fin 2) F)ˣ :=
      ⟨a • 1, a⁻¹ • 1,
        by ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha],
        by ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha]⟩
    refine ⟨⟨u, ?_⟩, ⟨u, ?_⟩⟩
    · ext r c; simp [u]
    · ext r c; simp [u]

/-- Two projective rank-one matrices `rankOneMat p₁ q₁` and `rankOneMat p₂ q₂` are two-sided
unit-equivalent if and only if `(p₁, q₁) = (p₂, q₂)`. -/
theorem twoSidedUnitRel_rankOneMat_eq_iff (p₁ q₁ p₂ q₂ : Option F) :
    Ring.twoSidedUnitRel (rankOneMat p₁ q₁) (rankOneMat p₂ q₂) ↔
      (p₁, q₁) = (p₂, q₂) := by
  rw [twoSidedUnitRel_rankOneMat_iff]
  refine ⟨fun ⟨a, ha, hEq⟩ ↦ ?_, fun h ↦ ⟨1, one_ne_zero, by cases h; simp⟩⟩
  have h1 : (1 : F) • rankOneMat p₁ q₁ = a • rankOneMat p₂ q₂ := by simpa using hEq
  obtain ⟨_, hp, hq⟩ := smul_rankOneMat_inj one_ne_zero ha h1
  exact Prod.ext hp hq

/-- Every element of `Z₂*(M₂(F))` is two-sided unit-equivalent to a unique `rankOneMat p q`. -/
theorem existsUnique_rankOneMat_twoSidedUnitRel {B : Matrix (Fin 2) (Fin 2) F}
    (hB : B ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) :
    ∃! pq : Option F × Option F, Ring.twoSidedUnitRel B (rankOneMat pq.1 pq.2) := by
  obtain ⟨⟨⟨a, ha⟩, pq⟩, ⟨hEq, _⟩⟩ := existsUnique_smul_rankOneMat_of_mem hB
  refine ⟨pq, (twoSidedUnitRel_rankOneMat_iff B pq.1 pq.2).mpr ⟨a, ha, hEq⟩, fun pq' hrel' ↦ ?_⟩
  have hrel : Ring.twoSidedUnitRel B (rankOneMat pq.1 pq.2) :=
    (twoSidedUnitRel_rankOneMat_iff B pq.1 pq.2).mpr ⟨a, ha, hEq⟩
  exact ((twoSidedUnitRel_rankOneMat_eq_iff pq.1 pq.2 pq'.1 pq'.2).mp
    (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hrel) hrel')).symm

private lemma existsUnique_projLineRep_in_unitFiber
    (c : Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))) :
    ∃! pq : Option F × Option F,
      (⟨rankOneMat pq.1 pq.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors pq.1 pq.2⟩ :
        Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) ∈
        SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F) c := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep c
  obtain ⟨pq, ⟨hpq, _⟩⟩ := existsUnique_rankOneMat_twoSidedUnitRel x.2
  have hmk : Quotient.mk (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))
      ⟨rankOneMat pq.1 pq.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors pq.1 pq.2⟩ = c := by
    have hq : Quotient.mk (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))
        ⟨rankOneMat pq.1 pq.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors pq.1 pq.2⟩ =
        Quotient.mk (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F)) x :=
      (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mpr
        (Ring.twoSidedUnitRel_symm hpq)
    exact hq.trans hx
  refine ⟨pq, (SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mpr hmk, fun pq' hpq' ↦ ?_⟩
  have hrel : Ring.twoSidedUnitRel (rankOneMat pq'.1 pq'.2) (rankOneMat pq.1 pq.2) :=
    (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mp
      (((SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mp hpq').trans hmk.symm)
  exact (twoSidedUnitRel_rankOneMat_eq_iff _ _ _ _).mp hrel

/-- Canonical bijection between `ℙ¹(F) × ℙ¹(F)` and the quotient of `Z₂*(M₂(F))` modulo
two-sided unit equivalence `~`. -/
noncomputable def projLineQuotientEquiv :
    (Option F × Option F) ≃
      Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F)) where
  toFun pq :=
    Quotient.mk _ ⟨rankOneMat pq.1 pq.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors _ _⟩
  invFun c := (existsUnique_projLineRep_in_unitFiber c).choose
  left_inv pq := by
    set c := Quotient.mk (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))
      ⟨rankOneMat pq.1 pq.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors _ _⟩
    exact ((existsUnique_projLineRep_in_unitFiber c).choose_spec.2 pq
      ((SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mpr rfl)).symm
  right_inv c :=
    (SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mp
      (existsUnique_projLineRep_in_unitFiber c).choose_spec.1

/-- **Lemma 2.5**: Every `B ∈ Z₂*(M₂(F))` is two-sided unit-equivalent to a
unique representative in `{E ∈ Z₂*(M₂(F)) | E * E = E} ∪ {N, M} ∪ {N_k | k ∈ F \ {0}}`. -/
theorem twoSidedUnitRel_class_representatives {B : Matrix (Fin 2) (Fin 2) F}
    (hB : B ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) :
    ∃! R : Matrix (Fin 2) (Fin 2) F,
      (R ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ∧
        (R * R = R ∨ R = matN ∨ R = matM ∨ ∃ k : F, k ≠ 0 ∧ R = matNk k)) ∧
      Ring.twoSidedUnitRel B R := by
  obtain ⟨⟨⟨a, ha⟩, ⟨p, q⟩⟩, ⟨hEq, _⟩⟩ := existsUnique_smul_rankOneMat_of_mem hB
  have hB_pq : Ring.twoSidedUnitRel B (rankOneMat p q) :=
    (twoSidedUnitRel_rankOneMat_iff B p q).mpr ⟨a, ha, hEq⟩
  have hrep_prop : ∀ {R : Matrix (Fin 2) (Fin 2) F},
      R ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ∧
        (R * R = R ∨ R = matN ∨ R = matM ∨ ∃ k : F, k ≠ 0 ∧ R = matNk k) →
      ∃ p' q' : Option F, Ring.twoSidedUnitRel R (rankOneMat p' q') ∧
        (R * R = R ↔ p' ≠ q') ∧
        (R = matN ↔ p' = some 0 ∧ q' = some 0) ∧
        (R = matM ↔ p' = none ∧ q' = none) ∧
        (∀ k : F, k ≠ 0 → (R = matNk k ↔ p' = some (-k⁻¹) ∧ q' = some (-k⁻¹))) := by
    intro R ⟨hRmem, hRform⟩
    obtain ⟨⟨p', q'⟩, hRrel, _⟩ := existsUnique_rankOneMat_twoSidedUnitRel hRmem
    obtain ⟨c, hc, hRc⟩ := (twoSidedUnitRel_rankOneMat_iff R p' q').mp hRrel
    refine ⟨p', q', hRrel, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hsq hpq
        subst hpq
        have h0 : R * R = 0 := by
          rw [hRc, Matrix.smul_mul, Matrix.mul_smul, (rankOneMat_sq_eq_zero_iff p' p').mpr rfl,
            smul_zero, smul_zero]
        rw [h0] at hsq
        exact (Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mp hRmem).1 hsq.symm
      · intro hpq
        rcases hRform with hsq | rfl | rfl | ⟨k, hk, rfl⟩
        · exact hsq
        · rw [← rankOneMat_some_zero_some_zero] at hRc
          obtain ⟨_, hp0, hq0⟩ := smul_rankOneMat_inj one_ne_zero hc (by simpa using hRc)
          exact absurd (hp0.symm.trans hq0) hpq
        · rw [← rankOneMat_none_none] at hRc
          obtain ⟨_, hp0, hq0⟩ := smul_rankOneMat_inj one_ne_zero hc (by simpa using hRc)
          exact absurd (hp0.symm.trans hq0) hpq
        · have hNk : (1 : F) • rankOneMat (some (-k⁻¹)) (some (-k⁻¹)) =
              (c * k⁻¹) • rankOneMat p' q' := by
            rw [one_smul, rankOneMat_some_self_of_ne_zero hk, hRc, smul_smul, mul_comm c k⁻¹]
          obtain ⟨_, hp0, hq0⟩ :=
            smul_rankOneMat_inj one_ne_zero (mul_ne_zero hc (inv_ne_zero hk)) hNk
          exact absurd (hp0.symm.trans hq0) hpq
    · constructor
      · rintro rfl
        rw [← rankOneMat_some_zero_some_zero] at hRc
        obtain ⟨_, hp0, hq0⟩ := smul_rankOneMat_inj one_ne_zero hc (by simpa using hRc)
        exact ⟨hp0.symm, hq0.symm⟩
      · rintro ⟨rfl, rfl⟩
        rw [rankOneMat_some_zero_some_zero] at hRc
        rcases hRform with hsq | rfl | rfl | ⟨k, hk, rfl⟩
        · exfalso
          rw [hRc, Matrix.smul_mul, Matrix.mul_smul, matN_sq, smul_zero, smul_zero] at hsq
          exact (Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mp hRmem).1 (hRc.trans hsq.symm)
        · rfl
        · exfalso; have h01 := congrFun (congrFun hRc 0) 1; simp at h01; exact hc h01.symm
        · exfalso; have h00 := congrFun (congrFun hRc 0) 0; simp at h00
    · constructor
      · rintro rfl
        rw [← rankOneMat_none_none] at hRc
        obtain ⟨_, hp0, hq0⟩ := smul_rankOneMat_inj one_ne_zero hc (by simpa using hRc)
        exact ⟨hp0.symm, hq0.symm⟩
      · rintro ⟨rfl, rfl⟩
        rw [rankOneMat_none_none] at hRc
        rcases hRform with hsq | rfl | rfl | ⟨k, hk, rfl⟩
        · exfalso
          rw [hRc, Matrix.smul_mul, Matrix.mul_smul, matM_sq, smul_zero, smul_zero] at hsq
          exact (Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mp hRmem).1 (hRc.trans hsq.symm)
        · exfalso; have h10 := congrFun (congrFun hRc 1) 0; simp at h10; exact hc h10.symm
        · rfl
        · exfalso; have h00 := congrFun (congrFun hRc 0) 0; simp at h00
    · intro k hk
      constructor
      · rintro rfl
        have hNk : (1 : F) • rankOneMat (some (-k⁻¹)) (some (-k⁻¹)) =
            (c * k⁻¹) • rankOneMat p' q' := by
          rw [one_smul, rankOneMat_some_self_of_ne_zero hk, hRc, smul_smul, mul_comm c k⁻¹]
        obtain ⟨_, hp0, hq0⟩ :=
          smul_rankOneMat_inj one_ne_zero (mul_ne_zero hc (inv_ne_zero hk)) hNk
        exact ⟨hp0.symm, hq0.symm⟩
      · rintro ⟨rfl, rfl⟩
        rcases hRform with hsq | rfl | rfl | ⟨k', hk', rfl⟩
        · exfalso
          rw [hRc, Matrix.smul_mul, Matrix.mul_smul,
            (rankOneMat_sq_eq_zero_iff (some (-k⁻¹)) (some (-k⁻¹))).mpr rfl, smul_zero,
            smul_zero] at hsq
          exact (Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mp hRmem).1 (hRc.trans hsq.symm)
        · exfalso
          have h11 := congrFun (congrFun hRc 1) 1
          simp only [matN_apply, Matrix.smul_apply, rankOneMat_apply, projColVec_some,
            projRowVec_some, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
            Matrix.cons_val_fin_one, smul_eq_mul, mul_one] at h11
          simp [hc, hk] at h11
        · exfalso
          have h00 := congrFun (congrFun hRc 0) 0
          simp only [matM_apply, Matrix.smul_apply, rankOneMat_apply, projColVec_some,
            projRowVec_some, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_fin_one, smul_eq_mul] at h00
          simp [hc, hk] at h00
        · have hNk : (1 : F) • rankOneMat (some (-k'⁻¹)) (some (-k'⁻¹)) =
              (c * k'⁻¹) • rankOneMat (some (-k⁻¹)) (some (-k⁻¹)) := by
            rw [one_smul, rankOneMat_some_self_of_ne_zero hk', hRc, smul_smul, mul_comm c k'⁻¹]
          obtain ⟨_, hp0, _⟩ := smul_rankOneMat_inj one_ne_zero
            (mul_ne_zero hc (inv_ne_zero hk')) hNk
          have hinv : k'⁻¹ = k⁻¹ := neg_inj.mp (Option.some.inj hp0)
          rw [inv_inj.mp hinv]
  by_cases hpq : p = q
  · subst hpq
    cases p with
    | none =>
      refine ⟨matM, ⟨⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
        ⟨matM_ne_zero, by rw [Matrix.det_fin_two]; simp⟩, Or.inr (Or.inr (Or.inl rfl))⟩,
        by rw [← rankOneMat_none_none]; exact hB_pq⟩, fun R' ⟨hR', hBR'⟩ ↦ ?_⟩
      obtain ⟨p', q', hR'rel, _, _, hM_iff, _⟩ := hrep_prop hR'
      have hpq' : (p', q') = (none, none) := (twoSidedUnitRel_rankOneMat_eq_iff _ _ _ _).mp
        (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hR'rel)
          (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hBR') hB_pq))
      exact hM_iff.mpr ⟨congrArg Prod.fst hpq', congrArg Prod.snd hpq'⟩
    | some x =>
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨matN, ⟨⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
          ⟨matN_ne_zero, by rw [Matrix.det_fin_two]; simp⟩, Or.inr (Or.inl rfl)⟩,
          by rw [← rankOneMat_some_zero_some_zero]; exact hB_pq⟩, fun R' ⟨hR', hBR'⟩ ↦ ?_⟩
        obtain ⟨p', q', hR'rel, _, hN_iff, _, _⟩ := hrep_prop hR'
        have hpq' : (p', q') = (some 0, some 0) := (twoSidedUnitRel_rankOneMat_eq_iff _ _ _ _).mp
          (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hR'rel)
            (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hBR')
              hB_pq))
        exact hN_iff.mpr ⟨congrArg Prod.fst hpq', congrArg Prod.snd hpq'⟩
      · let k : F := -x⁻¹
        have hk : k ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx0)
        have hxk : -k⁻¹ = x := by simp [k]
        have hNk_eq : k • rankOneMat (some x) (some x) = matNk k := by
          ext r c
          fin_cases r <;> fin_cases c <;>
            simp [k, hx0, Matrix.smul_apply, rankOneMat_apply, matNk_apply]
        have hNk_rel : Ring.twoSidedUnitRel (rankOneMat (some x) (some x)) (matNk k) :=
          Ring.twoSidedUnitRel_symm
            ((twoSidedUnitRel_rankOneMat_iff (matNk k) (some x) (some x)).mpr
              ⟨k, hk, hNk_eq.symm⟩)
        refine ⟨matNk k, ⟨⟨Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr
          ⟨matNk_ne_zero k, by
            rw [Matrix.det_fin_two]
            simp only [matNk_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hk]
            ring⟩,
          Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩))⟩,
          Ring.twoSidedUnitRel_trans hB_pq hNk_rel⟩, fun R' ⟨hR', hBR'⟩ ↦ ?_⟩
        obtain ⟨p', q', hR'rel, _, _, _, hNk_iff⟩ := hrep_prop hR'
        have hR'_x : Ring.twoSidedUnitRel (rankOneMat p' q')
            (rankOneMat (some x) (some x)) :=
          Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hR'rel)
            (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hBR') hB_pq)
        have hpq' : (p', q') = (some (-k⁻¹), some (-k⁻¹)) := by
          rw [hxk]
          exact (twoSidedUnitRel_rankOneMat_eq_iff _ _ _ _).mp hR'_x
        exact (hNk_iff k hk).mpr ⟨congrArg Prod.fst hpq', congrArg Prod.snd hpq'⟩
  · have hdot : projRowVec q ⬝ᵥ projColVec p ≠ 0 :=
      mt (projRowVec_dotProduct_projColVec_eq_zero_iff p q).mp hpq
    let E : Matrix (Fin 2) (Fin 2) F := (projRowVec q ⬝ᵥ projColVec p)⁻¹ • rankOneMat p q
    have hE_sq : E * E = E := by
      dsimp [E]
      rw [Matrix.smul_mul, Matrix.mul_smul, rankOneMat_mul_rankOneMat, smul_smul, smul_smul,
        mul_assoc, inv_mul_cancel₀ hdot, mul_one]
    have hE_rel : Ring.twoSidedUnitRel E (rankOneMat p q) :=
      (twoSidedUnitRel_rankOneMat_iff E p q).mpr ⟨_, inv_ne_zero hdot, rfl⟩
    refine ⟨E, ⟨⟨smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors (inv_ne_zero hdot) p q,
      Or.inl hE_sq⟩, Ring.twoSidedUnitRel_trans hB_pq
        (Ring.twoSidedUnitRel_symm hE_rel)⟩, fun R' ⟨hR', hBR'⟩ ↦ ?_⟩
    obtain ⟨p', q', hR'rel, hsq_iff, _, _, _⟩ := hrep_prop hR'
    have hpq' : (p', q') = (p, q) := (twoSidedUnitRel_rankOneMat_eq_iff _ _ _ _).mp
      (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hR'rel)
        (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hBR') hB_pq))
    have hp'q' : p' ≠ q' := by
      intro h
      exact hpq ((congrArg Prod.fst hpq').symm.trans (h.trans (congrArg Prod.snd hpq')))
    have hR'sq : R' * R' = R' := hsq_iff.mpr hp'q'
    obtain ⟨c', hc', hR'c⟩ := (twoSidedUnitRel_rankOneMat_iff R' p' q').mp hR'rel
    have hp' : p' = p := congrArg Prod.fst hpq'
    have hq' : q' = q := congrArg Prod.snd hpq'
    rw [hp', hq'] at hR'c
    have hsq_eq : (c' * c' * (projRowVec q ⬝ᵥ projColVec p)) • rankOneMat p q =
        c' • rankOneMat p q := by
      have h1 := hR'sq
      rw [hR'c, Matrix.smul_mul, Matrix.mul_smul, rankOneMat_mul_rankOneMat, smul_smul,
        smul_smul] at h1
      simpa [mul_assoc] using h1
    obtain ⟨hc'_eq, _, _⟩ := smul_rankOneMat_inj
      (mul_ne_zero (mul_ne_zero hc' hc') hdot) hc' hsq_eq
    have hc'_val : c' = (projRowVec q ⬝ᵥ projColVec p)⁻¹ := by
      apply mul_left_cancel₀ hc'
      apply mul_right_cancel₀ hdot
      calc
        c' * c' * (projRowVec q ⬝ᵥ projColVec p) = c' := hc'_eq
        _ = c' * ((projRowVec q ⬝ᵥ projColVec p)⁻¹ * (projRowVec q ⬝ᵥ projColVec p)) := by
          rw [inv_mul_cancel₀ hdot, mul_one]
        _ = c' * (projRowVec q ⬝ᵥ projColVec p)⁻¹ * (projRowVec q ⬝ᵥ projColVec p) := by ring
    rw [hR'c, hc'_val]

end UnitEquivalenceAndRankOne

section FiberSmulSet

variable {F : Type*} [Field F]

/-- **Lemma 2.6 (`\label{2.6}`, set form)**: For every `X ∈ Z₂*(M₂(F))`, its two-sided
unit-equivalence class equals `{a • X | a ∈ F \ {0}}`. -/
theorem twoSidedUnitRel_fiber_eq_smul_set
    (X : Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) :
    {A : Matrix (Fin 2) (Fin 2) F | Ring.twoSidedUnitRel A X.1} =
      {A : Matrix (Fin 2) (Fin 2) F | ∃ a : F, a ≠ 0 ∧ A = a • X.1} := by
  obtain ⟨⟨⟨c, hc⟩, ⟨p, q⟩⟩, ⟨hX, _⟩⟩ := existsUnique_smul_rankOneMat_of_mem X.2
  have hXrel : Ring.twoSidedUnitRel X.1 (rankOneMat p q) :=
    (twoSidedUnitRel_rankOneMat_iff X.1 p q).mpr ⟨c, hc, hX⟩
  ext A
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hAX
    obtain ⟨a, ha, hA⟩ := (twoSidedUnitRel_rankOneMat_iff A p q).mp
      (Ring.twoSidedUnitRel_trans hAX hXrel)
    refine ⟨a * c⁻¹, mul_ne_zero ha (inv_ne_zero hc), ?_⟩
    rw [hA, hX, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  · rintro ⟨a, ha, rfl⟩
    refine Ring.twoSidedUnitRel_trans ?_ (Ring.twoSidedUnitRel_symm hXrel)
    rw [hX]
    exact (twoSidedUnitRel_rankOneMat_iff (a • (c • rankOneMat p q)) p q).mpr
      ⟨a * c, mul_ne_zero ha hc, by rw [smul_smul]⟩

end FiberSmulSet

section CardinalitiesAndCounting

variable (F : Type*) [Field F] [Fintype F]

private lemma natCard_ne_zero_eq :
    Nat.card {a : F // a ≠ 0} = fieldOrderPred F := by
  classical
  have h1 : Fintype.card {x : F // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun y ↦ Subtype.ext y.2⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, h1, fieldOrderPred_def]

/-- **Lemma 2.6 (`\label{2.6}`, cardinality)**: Each two-sided unit-equivalence class in
`Z₂*(M₂(F))` has cardinality `n = fieldOrderPred F`. -/
theorem card_twoSidedUnitRel_fiber
    (c : Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F)))
    [Fintype (SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F) c)] :
    Fintype.card (SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F) c) =
      fieldOrderPred F := by
  let pq := (projLineQuotientEquiv (F := F)).symm c
  have hc : Quotient.mk (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))
      ⟨rankOneMat pq.1 pq.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors pq.1 pq.2⟩ = c :=
    (SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mp
      (existsUnique_projLineRep_in_unitFiber c).choose_spec.1
  let e : {a : F // a ≠ 0} ≃
      SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F) c :=
    { toFun := fun a ↦
        ⟨⟨a.1 • rankOneMat pq.1 pq.2, smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors a.2 _ _⟩, by
          rw [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff]
          have hq : Quotient.mk
              (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))
              ⟨a.1 • rankOneMat pq.1 pq.2,
                smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors a.2 _ _⟩ =
              Quotient.mk (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))
                ⟨rankOneMat pq.1 pq.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors _ _⟩ :=
            (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mpr
              ((twoSidedUnitRel_rankOneMat_iff _ _ _).mpr ⟨a.1, a.2, rfl⟩)
          exact hq.trans hc⟩
      invFun := fun x ↦
        have hxrel : Ring.twoSidedUnitRel x.1.1 (rankOneMat pq.1 pq.2) :=
          (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mp
            (((SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mp x.2).trans hc.symm)
        ⟨((twoSidedUnitRel_rankOneMat_iff x.1.1 pq.1 pq.2).mp hxrel).choose,
          ((twoSidedUnitRel_rankOneMat_iff x.1.1 pq.1 pq.2).mp hxrel).choose_spec.1⟩
      left_inv := fun a ↦ by
        apply Subtype.ext
        have hspec := ((twoSidedUnitRel_rankOneMat_iff (a.1 • rankOneMat pq.1 pq.2) pq.1 pq.2).mp
          ((twoSidedUnitRel_rankOneMat_iff _ _ _).mpr ⟨a.1, a.2, rfl⟩)).choose_spec
        exact (smul_rankOneMat_inj hspec.1 a.2 hspec.2.symm).1
      right_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hxrel : Ring.twoSidedUnitRel x.1.1 (rankOneMat pq.1 pq.2) :=
          (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mp
            (((SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mp x.2).trans hc.symm)
        exact ((twoSidedUnitRel_rankOneMat_iff x.1.1 pq.1 pq.2).mp hxrel).choose_spec.2.symm }
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e, natCard_ne_zero_eq]

/-- The number of two-sided unit-equivalence classes in `Z₂*(M₂(F))` is `(n + 2)²`. -/
theorem card_unitEquivQuotient
    [Fintype (Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F)))] :
    Fintype.card
        (Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))) =
      (fieldOrderPred F + 2) ^ 2 := by
  rw [← Fintype.card_congr (projLineQuotientEquiv (F := F)), Fintype.card_prod,
    Fintype.card_option, ← fieldOrderPred_add_one F]
  ring

/-- **Two-way count (`|Z₂*(M₂(F))| = n(n + 2)²`, lines 181–186)**: The number of nonzero
two-sided zero-divisors in `M₂(F)` is `n(n + 2)²`. -/
theorem card_twoSidedNonZeroZeroDivisors_eq
    [Fintype (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F))] :
    Fintype.card (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) =
      fieldOrderPred F * (fieldOrderPred F + 2) ^ 2 := by
  let e : {a : F // a ≠ 0} × (Option F × Option F) ≃
      Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) :=
    { toFun := fun t ↦
        ⟨t.1.1 • rankOneMat t.2.1 t.2.2, smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors t.1.2 _ _⟩
      invFun := fun B ↦ (existsUnique_smul_rankOneMat_of_mem B.2).choose
      left_inv := fun t ↦ by
        have hspec := (existsUnique_smul_rankOneMat_of_mem
          (smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors t.1.2 t.2.1 t.2.2)).choose_spec.1
        obtain ⟨ha, hp, hq⟩ := smul_rankOneMat_inj
          ((existsUnique_smul_rankOneMat_of_mem
            (smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors t.1.2 t.2.1 t.2.2)).choose.1.2)
          t.1.2 hspec.symm
        exact Prod.ext (Subtype.ext ha) (Prod.ext hp hq)
      right_inv := fun B ↦
        Subtype.ext (existsUnique_smul_rankOneMat_of_mem B.2).choose_spec.1.symm }
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e, Nat.card_prod, Nat.card_prod,
    natCard_ne_zero_eq, Nat.card_eq_fintype_card, Fintype.card_option, ← fieldOrderPred_add_one F]
  ring

/-- Order of `GL₂(F)`: `|GL₂(F)| = ((n + 1)² - 1)((n + 1)² - (n + 1))`. -/
theorem card_generalLinearGroup_fin_two [Fintype (Matrix.GeneralLinearGroup (Fin 2) F)] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 2) F) =
      ((fieldOrderPred F + 1) ^ 2 - 1) * ((fieldOrderPred F + 1) ^ 2 - (fieldOrderPred F + 1)) := by
  classical
  let e : Matrix (Fin 2) (Fin 2) F ≃
      Option (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ⊕
        Matrix.GeneralLinearGroup (Fin 2) F) :=
    { toFun := fun M ↦
        if h0 : M = 0 then none
        else if hdet : M.det = 0 then
          some (Sum.inl ⟨M, Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨h0, hdet⟩⟩)
        else
          some (Sum.inr (Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet))
      invFun := fun
        | none => 0
        | some (Sum.inl B) => B.1
        | some (Sum.inr U) => U.val
      left_inv := fun M ↦ by
        by_cases h0 : M = 0
        · simp [h0]
        · by_cases hdet : M.det = 0 <;> simp [h0, hdet]
      right_inv := fun
        | none => by simp
        | some (Sum.inl B) => by
          obtain ⟨h0, hdet⟩ := Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mp B.2
          simp [h0, hdet]
        | some (Sum.inr U) => by
          have hdet : U.val.det ≠ 0 := by
            intro h
            have hu : IsUnit U.val.det :=
              Matrix.isUnit_det_of_right_inverse (A := U.val)
                (B := (U⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F).val)
                (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
            exact IsUnit.ne_zero hu h
          have h0 : U.val ≠ 0 := fun h0 ↦ hdet (by simp [h0])
          simp only [h0, ↓reduceDIte, hdet, Option.some.injEq, Sum.inr.injEq]
          exact Units.ext rfl }
  have hcardM : Fintype.card (Matrix (Fin 2) (Fin 2) F) = (fieldOrderPred F + 1) ^ 4 := by
    change Fintype.card (Fin 2 → Fin 2 → F) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← fieldOrderPred_add_one F]
    ring
  have hsum : Nat.card (Matrix (Fin 2) (Fin 2) F) =
      Nat.card (Option (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ⊕
        Matrix.GeneralLinearGroup (Fin 2) F)) :=
    Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardM, Fintype.card_option,
    Fintype.card_sum, card_twoSidedNonZeroZeroDivisors_eq] at hsum
  set n : ℕ := fieldOrderPred F
  have hn : 1 ≤ n := one_le_fieldOrderPred F
  have h1 : 1 ≤ (n + 1) ^ 2 := by nlinarith
  have h2 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  zify [h1, h2] at hsum ⊢
  linarith

/-- **Ambient subtraction count (line 183)**:
`|M₂(F)| - |GL₂(F)| - 1 = n(n + 2)²`. -/
theorem card_twoSidedNonZeroZeroDivisors_eq_ambient_sub
    [Fintype (Matrix.GeneralLinearGroup (Fin 2) F)] :
    Fintype.card (Matrix (Fin 2) (Fin 2) F) -
        Fintype.card (Matrix.GeneralLinearGroup (Fin 2) F) - 1 =
      fieldOrderPred F * (fieldOrderPred F + 2) ^ 2 := by
  have hcardM : Fintype.card (Matrix (Fin 2) (Fin 2) F) = (fieldOrderPred F + 1) ^ 4 := by
    change Fintype.card (Fin 2 → Fin 2 → F) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← fieldOrderPred_add_one F]
    ring
  rw [card_generalLinearGroup_fin_two, hcardM]
  set n : ℕ := fieldOrderPred F
  have hn : 1 ≤ n := one_le_fieldOrderPred F
  have h1 : 1 ≤ (n + 1) ^ 2 := by nlinarith
  have h2 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have h3 : ((n + 1) ^ 2 - 1) * ((n + 1) ^ 2 - (n + 1)) + 1 ≤ (n + 1) ^ 4 := by
    zify [h1, h2]; nlinarith
  have h3' : ((n + 1) ^ 2 - 1) * ((n + 1) ^ 2 - (n + 1)) ≤ (n + 1) ^ 4 := by omega
  have h4 : 1 ≤ (n + 1) ^ 4 - ((n + 1) ^ 2 - 1) * ((n + 1) ^ 2 - (n + 1)) := by omega
  zify [h1, h2, h3', h4]
  ring

end CardinalitiesAndCounting

section GraphHAndRegularity

variable {F : Type*} [Field F]

/-- **Graph isomorphism between `projLineGraph F` and the two-sided unit-equivalence modular
quotient graph `classQuotientGraph F` of `Γ(M₂(F))`** (valid for every field `F`). -/
noncomputable def projLineGraphIsoModularQuotient :
    projLineGraph F ≃g classQuotientGraph F where
  toEquiv := projLineQuotientEquiv
  map_rel_iff' {x y} := by
    rw [classQuotientGraph_adj, projLineGraph_adj]
    constructor
    · rintro ⟨hne, u, hu, v, hv, hadj⟩
      have hne' : x ≠ y := fun h ↦ hne (congrArg projLineQuotientEquiv h)
      refine ⟨hne', ?_⟩
      rw [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff] at hu hv
      have hux : Ring.twoSidedUnitRel u.1 (rankOneMat x.1 x.2) :=
        (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mp hu
      have hvy : Ring.twoSidedUnitRel v.1 (rankOneMat y.1 y.2) :=
        (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mp hv
      rw [SimpleGraph.twoSidedZeroDivisorGraph_adj] at hadj
      rcases hadj.2 with huv | hvu
      · have h0 := (Ring.twoSidedUnitRel_mul_eq_zero_iff hux hvy).mp huv
        exact Or.inr ((rankOneMat_mul_eq_zero_iff x.1 x.2 y.1 y.2).mp h0).symm
      · have h0 := (Ring.twoSidedUnitRel_mul_eq_zero_iff hvy hux).mp hvu
        exact Or.inl ((rankOneMat_mul_eq_zero_iff y.1 y.2 x.1 x.2).mp h0)
    · rintro ⟨hne, hxy⟩
      refine ⟨fun h ↦ hne ((projLineQuotientEquiv (F := F)).injective h),
        ⟨rankOneMat x.1 x.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors _ _⟩,
        (SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mpr rfl,
        ⟨rankOneMat y.1 y.2, rankOneMat_mem_twoSidedNonZeroZeroDivisors _ _⟩,
        (SimpleGraph.mem_twoSidedZeroDivisorFiber_iff _).mpr rfl, ?_⟩
      rw [SimpleGraph.twoSidedZeroDivisorGraph_adj]
      refine ⟨fun h ↦ hne ((twoSidedUnitRel_rankOneMat_eq_iff _ _ _ _).mp
        (cast (congrArg (Ring.twoSidedUnitRel (rankOneMat x.1 x.2)) (congrArg Subtype.val h))
          (Ring.twoSidedUnitRel_refl _))), ?_⟩
      rcases hxy with h1 | h2
      · exact Or.inr ((rankOneMat_mul_eq_zero_iff y.1 y.2 x.1 x.2).mpr h1)
      · exact Or.inl ((rankOneMat_mul_eq_zero_iff x.1 x.2 y.1 y.2).mpr h2.symm)

/-- When `|F| = 2` (`n = 1`), every nonzero scalar is `1`, so `projLineGraph F` is canonically
isomorphic to `idemNilpGraph F`, the induced subgraph of `Γ(M₂(F))` on all nonzero idempotents
and nilpotents. -/
noncomputable def projLineGraphIsoIdemNilpInducedOfCardTwo [DecidableEq F] [Fintype F]
    (hcard : Fintype.card F = 2) :
    projLineGraph F ≃g idemNilpGraph F := by
  have hunique_nz : ∀ a : F, a ≠ 0 → a = 1 := by
    intro a ha
    have hcard0 : Nat.card {x : F // x ≠ 0} = 1 := by
      rw [natCard_ne_zero_eq, fieldOrderPred_def, hcard]
    have hsub : Subsingleton {x : F // x ≠ 0} := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (hsub.elim ⟨a, ha⟩ ⟨1, one_ne_zero⟩)
  let rep : Option F × Option F → Matrix (Fin 2) (Fin 2) F := fun pq ↦
    if pq.1 = pq.2 then rankOneMat pq.1 pq.2
    else (projRowVec pq.2 ⬝ᵥ projColVec pq.1)⁻¹ • rankOneMat pq.1 pq.2
  have hrep_idem_nilp : ∀ pq : Option F × Option F,
      rep pq ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ∧
        (rep pq * rep pq = rep pq ∨ rep pq * rep pq = 0) := by
    intro pq
    dsimp [rep]
    split_ifs with hpq
    · refine ⟨rankOneMat_mem_twoSidedNonZeroZeroDivisors pq.1 pq.2, Or.inr ?_⟩
      exact (rankOneMat_sq_eq_zero_iff pq.1 pq.2).mpr hpq
    · have hdot : projRowVec pq.2 ⬝ᵥ projColVec pq.1 ≠ 0 :=
        mt (projRowVec_dotProduct_projColVec_eq_zero_iff pq.1 pq.2).mp hpq
      refine ⟨smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors (inv_ne_zero hdot) pq.1 pq.2,
        Or.inl ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, rankOneMat_mul_rankOneMat, smul_smul, smul_smul,
        mul_assoc, inv_mul_cancel₀ hdot, mul_one]
  exact
    { toFun := fun pq ↦
        ⟨⟨rep pq, (hrep_idem_nilp pq).1⟩, (isIdemOrNilp_iff _).mpr (hrep_idem_nilp pq).2⟩
      invFun := fun A ↦ (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2
      left_inv := fun pq ↦ by
        have hrel : Ring.twoSidedUnitRel (rep pq) (rankOneMat pq.1 pq.2) := by
          dsimp [rep]
          split_ifs with hpq
          · exact Ring.twoSidedUnitRel_refl _
          · have hdot : projRowVec pq.2 ⬝ᵥ projColVec pq.1 ≠ 0 :=
              mt (projRowVec_dotProduct_projColVec_eq_zero_iff pq.1 pq.2).mp hpq
            exact (twoSidedUnitRel_rankOneMat_iff _ _ _).mpr ⟨_, inv_ne_zero hdot, rfl⟩
        have hspec := (existsUnique_smul_rankOneMat_of_mem (hrep_idem_nilp pq).1).choose_spec.1
        have hrel2 : Ring.twoSidedUnitRel (rep pq)
            (rankOneMat ((existsUnique_smul_rankOneMat_of_mem (hrep_idem_nilp pq).1).choose.2.1)
              ((existsUnique_smul_rankOneMat_of_mem (hrep_idem_nilp pq).1).choose.2.2)) :=
          (twoSidedUnitRel_rankOneMat_iff _ _ _).mpr ⟨_,
            (existsUnique_smul_rankOneMat_of_mem (hrep_idem_nilp pq).1).choose.1.2, hspec⟩
        exact (twoSidedUnitRel_rankOneMat_eq_iff _ _ _ _).mp
          (Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hrel2) hrel)
      right_inv := fun A ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hA : A.1.1 =
            (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.1 •
              rankOneMat (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.1
                (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.2 :=
          (existsUnique_smul_rankOneMat_of_mem A.1.2).choose_spec.1
        have ha1 : (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.1 = 1 :=
          hunique_nz _ (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.2
        dsimp [rep]
        split_ifs with hpq
        · refine Eq.trans ?_ hA.symm
          rw [ha1, one_smul]
        · have hdot : projRowVec (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.2 ⬝ᵥ
              projColVec (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.1 ≠ 0 :=
            mt (projRowVec_dotProduct_projColVec_eq_zero_iff _ _).mp hpq
          rcases (isIdemOrNilp_iff _).mp A.2 with hsq | hnilp
          · have hdot1 : projRowVec (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.2 ⬝ᵥ
                projColVec (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.1 = 1 :=
              hunique_nz _ hdot
            refine Eq.trans ?_ hA.symm
            rw [ha1, one_smul, hdot1, inv_one, one_smul]
          · exfalso
            have hnilp' := hnilp
            rw [hA, ha1, one_smul, rankOneMat_sq_eq_zero_iff] at hnilp'
            exact hpq hnilp'
      map_rel_iff' {x y} := by
        simp only [idemNilpGraph_adj, SimpleGraph.twoSidedZeroDivisorGraph_adj,
          projLineGraph_adj]
        have hx_rel : Ring.twoSidedUnitRel (rep x) (rankOneMat x.1 x.2) := by
          dsimp [rep]; split_ifs with h
          · exact Ring.twoSidedUnitRel_refl _
          · exact (twoSidedUnitRel_rankOneMat_iff _ _ _).mpr ⟨_, inv_ne_zero
              (mt (projRowVec_dotProduct_projColVec_eq_zero_iff x.1 x.2).mp h), rfl⟩
        have hy_rel : Ring.twoSidedUnitRel (rep y) (rankOneMat y.1 y.2) := by
          dsimp [rep]; split_ifs with h
          · exact Ring.twoSidedUnitRel_refl _
          · exact (twoSidedUnitRel_rankOneMat_iff _ _ _).mpr ⟨_, inv_ne_zero
              (mt (projRowVec_dotProduct_projColVec_eq_zero_iff y.1 y.2).mp h), rfl⟩
        constructor
        · rintro ⟨hne, hmul⟩
          refine ⟨fun h ↦ hne (by subst h; rfl), ?_⟩
          rcases hmul with hxy | hyx
          · have h0 := (Ring.twoSidedUnitRel_mul_eq_zero_iff hx_rel hy_rel).mp hxy
            exact Or.inr ((rankOneMat_mul_eq_zero_iff x.1 x.2 y.1 y.2).mp h0).symm
          · have h0 := (Ring.twoSidedUnitRel_mul_eq_zero_iff hy_rel hx_rel).mp hyx
            exact Or.inl ((rankOneMat_mul_eq_zero_iff y.1 y.2 x.1 x.2).mp h0)
        · rintro ⟨hne, hxy⟩
          refine ⟨fun h ↦ hne ((twoSidedUnitRel_rankOneMat_eq_iff _ _ _ _).mp ?_), ?_⟩
          · have hrep : rep x = rep y := congrArg Subtype.val h
            exact Ring.twoSidedUnitRel_trans (Ring.twoSidedUnitRel_symm hx_rel) (hrep ▸ hy_rel)
          rcases hxy with h1 | h2
          · exact Or.inr ((Ring.twoSidedUnitRel_mul_eq_zero_iff hy_rel hx_rel).mpr
              ((rankOneMat_mul_eq_zero_iff y.1 y.2 x.1 x.2).mpr h1))
          · exact Or.inl ((Ring.twoSidedUnitRel_mul_eq_zero_iff hx_rel hy_rel).mpr
              ((rankOneMat_mul_eq_zero_iff x.1 x.2 y.1 y.2).mpr h2.symm)) }

/-- Counterexample showing the induced subgraph on all nonzero idempotents and all nonzero
nilpotents over `ZMod 3` (`20` vertices) is not isomorphic to `projLineGraph (ZMod 3)` (`16`
vertices) when `|F| > 2`. -/
theorem card_idemNilpSubgraph_zmod_three_ne :
    ∃ (α : Type) (_ : Fintype α),
      Nonempty (α ≃ IdemNilpZeroDivisor (ZMod 3)) ∧
      Fintype.card α ≠ Fintype.card (Option (ZMod 3) × Option (ZMod 3)) := by
  classical
  let α := ({pq : Option (ZMod 3) × Option (ZMod 3) // pq.1 ≠ pq.2} ⊕
      ({a : ZMod 3 // a ≠ 0} × Option (ZMod 3)))
  let e : α ≃ IdemNilpZeroDivisor (ZMod 3) :=
    { toFun := fun
        | Sum.inl pq =>
          have hdot : projRowVec pq.1.2 ⬝ᵥ projColVec pq.1.1 ≠ 0 :=
            mt (projRowVec_dotProduct_projColVec_eq_zero_iff pq.1.1 pq.1.2).mp pq.2
          ⟨⟨(projRowVec pq.1.2 ⬝ᵥ projColVec pq.1.1)⁻¹ • rankOneMat pq.1.1 pq.1.2,
            smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors (inv_ne_zero hdot) pq.1.1 pq.1.2⟩,
            (isIdemOrNilp_iff _).mpr (Or.inl (by
              rw [Matrix.smul_mul, Matrix.mul_smul, rankOneMat_mul_rankOneMat, smul_smul,
                smul_smul, mul_assoc, inv_mul_cancel₀ hdot, mul_one]))⟩
        | Sum.inr ap =>
          ⟨⟨ap.1.1 • rankOneMat ap.2 ap.2,
            smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors ap.1.2 ap.2 ap.2⟩,
            (isIdemOrNilp_iff _).mpr (Or.inr (by
              rw [Matrix.smul_mul, Matrix.mul_smul,
                (rankOneMat_sq_eq_zero_iff ap.2 ap.2).mpr rfl, smul_zero, smul_zero]))⟩
      invFun := fun A ↦
        let t := (existsUnique_smul_rankOneMat_of_mem A.1.2).choose
        if hpq : t.2.1 = t.2.2 then Sum.inr ⟨t.1, t.2.1⟩
        else Sum.inl ⟨t.2, hpq⟩
      left_inv := fun
        | Sum.inl pq => by
          have hdot : projRowVec pq.1.2 ⬝ᵥ projColVec pq.1.1 ≠ 0 :=
            mt (projRowVec_dotProduct_projColVec_eq_zero_iff pq.1.1 pq.1.2).mp pq.2
          have hspec := (existsUnique_smul_rankOneMat_of_mem
            (smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors
              (inv_ne_zero hdot) pq.1.1 pq.1.2)).choose_spec.1
          obtain ⟨_, hp, hq⟩ := smul_rankOneMat_inj
            ((existsUnique_smul_rankOneMat_of_mem
              (smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors
                (inv_ne_zero hdot) pq.1.1 pq.1.2)).choose.1.2)
            (inv_ne_zero hdot) hspec.symm
          have hpq_eq : (existsUnique_smul_rankOneMat_of_mem
              (smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors
                (inv_ne_zero hdot) pq.1.1 pq.1.2)).choose.2 = pq.1 := Prod.ext hp hq
          dsimp only
          split_ifs with h
          · exact absurd ((congrArg Prod.fst hpq_eq).symm.trans
              (h.trans (congrArg Prod.snd hpq_eq))) pq.2
          · exact congrArg Sum.inl (Subtype.ext hpq_eq)
        | Sum.inr ap => by
          have hspec := (existsUnique_smul_rankOneMat_of_mem
            (smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors ap.1.2 ap.2 ap.2)).choose_spec.1
          obtain ⟨ha, hp, hq⟩ := smul_rankOneMat_inj
            ((existsUnique_smul_rankOneMat_of_mem
              (smul_rankOneMat_mem_twoSidedNonZeroZeroDivisors ap.1.2 ap.2 ap.2)).choose.1.2)
            ap.1.2 hspec.symm
          dsimp only
          split_ifs with h
          · exact congrArg Sum.inr (Prod.ext (Subtype.ext ha) hp)
          · exact absurd (hp.trans hq.symm) h
      right_inv := fun A ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hA : A.1.1 =
            (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.1 •
              rankOneMat (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.1
                (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.2 :=
          (existsUnique_smul_rankOneMat_of_mem A.1.2).choose_spec.1
        dsimp only
        split_ifs with hpq
        · refine Eq.trans ?_ hA.symm
          rw [hpq]
        · have hdot : projRowVec (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.2 ⬝ᵥ
              projColVec (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.1 ≠ 0 :=
            mt (projRowVec_dotProduct_projColVec_eq_zero_iff _ _).mp hpq
          rcases (isIdemOrNilp_iff _).mp A.2 with hsq | hnilp
          · have h1 := hsq
            rw [hA, Matrix.smul_mul, Matrix.mul_smul, rankOneMat_mul_rankOneMat, smul_smul,
              smul_smul] at h1
            obtain ⟨hc, _, _⟩ := smul_rankOneMat_inj
              (mul_ne_zero (mul_ne_zero
                (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.2
                (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.2) hdot)
              (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.2 h1
            have ht1 : (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.1 =
                (projRowVec (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.2 ⬝ᵥ
                  projColVec (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.2.1)⁻¹ := by
              set c := (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.1
              have hc0 := (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.2
              apply mul_left_cancel₀ hc0
              apply mul_right_cancel₀ hdot
              calc
                c * c * _ = c := hc
                _ = c * (_⁻¹ * _) := by rw [inv_mul_cancel₀ hdot, mul_one]
                _ = c * _⁻¹ * _ := by ring
            refine Eq.trans ?_ hA.symm
            rw [ht1]
          · exfalso
            have hnilp' := hnilp
            rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_eq_zero, smul_eq_zero,
              rankOneMat_sq_eq_zero_iff] at hnilp'
            rcases hnilp' with h0 | h0 | heq
            · exact (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.2 h0
            · exact (existsUnique_smul_rankOneMat_of_mem A.1.2).choose.1.2 h0
            · exact hpq heq }
  exact ⟨α, inferInstance, ⟨e⟩, by decide⟩

private lemma card_adj_set_projLineGraph [DecidableEq F] [Fintype F] (x : Option F × Option F) :
    (Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2 ∨ x.2 = y.1)).card =
      2 * fieldOrderPred F + 3 := by
  have h1 : (Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2)).card =
      fieldOrderPred F + 2 := by
    have heq : Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2) =
        Finset.univ.image (fun p : Option F ↦ (p, x.1)) := by
      ext ⟨p, q⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_option, ← fieldOrderPred_add_one F]
  have h2 : (Finset.univ.filter (fun y : Option F × Option F ↦ x.2 = y.1)).card =
      fieldOrderPred F + 2 := by
    have heq : Finset.univ.filter (fun y : Option F × Option F ↦ x.2 = y.1) =
        Finset.univ.image (fun q : Option F ↦ (x.2, q)) := by
      ext ⟨p, q⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_option, ← fieldOrderPred_add_one F]
  have hinter : (Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2) ∩
      Finset.univ.filter (fun y : Option F × Option F ↦ x.2 = y.1)).card = 1 := by
    have heq : Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2) ∩
        Finset.univ.filter (fun y : Option F × Option F ↦ x.2 = y.1) = {(x.2, x.1)} := by
      ext ⟨p, q⟩
      simp [eq_comm, and_comm]
    rw [heq, Finset.card_singleton]
  have hunion : Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2 ∨ x.2 = y.1) =
      Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2) ∪
        Finset.univ.filter (fun y : Option F × Option F ↦ x.2 = y.1) := by
    ext y; simp
  have hcard := Finset.card_union_add_card_inter
    (Finset.univ.filter fun y : Option F × Option F ↦ x.1 = y.2)
    (Finset.univ.filter fun y : Option F × Option F ↦ x.2 = y.1)
  rw [← hunion, h1, h2, hinter] at hcard
  omega

/-- **Regularity on idempotent classes (lines 207–225)**: Every idempotent vertex `x = (p, q)`
(`p ≠ q`) in `projLineGraph F` has degree `2n + 3`. -/
theorem degree_projLineGraph_of_ne [DecidableEq F] [Fintype F]
    {x : Option F × Option F} (hx : x.1 ≠ x.2) :
    (projLineGraph F).degree x = 2 * fieldOrderPred F + 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hfilter : (projLineGraph F).neighborFinset x =
      Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2 ∨ x.2 = y.1) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, projLineGraph_adj, Finset.mem_filter,
      Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro (h1 | h2) rfl
    · exact hx h1
    · exact hx h2.symm
  rw [hfilter, card_adj_set_projLineGraph]

/-- **Degree on nilpotent classes (lines 215–216, 223)**: Every nilpotent vertex `x = (p, p)` in
`projLineGraph F` has degree `2n + 2` (so `(projLineGraph F).degree x + 1 = 2n + 3` when
counting self-annihilation `x² = 0`). -/
theorem degree_projLineGraph_of_eq [DecidableEq F] [Fintype F]
    {x : Option F × Option F} (hx : x.1 = x.2) :
    (projLineGraph F).degree x = 2 * fieldOrderPred F + 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hfilter : Finset.univ.filter (fun y : Option F × Option F ↦ x.1 = y.2 ∨ x.2 = y.1) =
      insert x ((projLineGraph F).neighborFinset x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, projLineGraph_adj]
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simp [hyx, Ne.symm hyx]
  have hnotmem : x ∉ (projLineGraph F).neighborFinset x := by simp
  have hcard := card_adj_set_projLineGraph x
  rw [hfilter, Finset.card_insert_of_notMem hnotmem] at hcard
  omega

/-- Every non-nilpotent equivalence class in the modular quotient graph has degree `2n + 3`. -/
theorem degree_modularQuotient_of_not_sq_zero [Fintype F]
    (c : Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F)))
    [Fintype ((classQuotientGraph F).neighborSet c)]
    (hc : (Quotient.out c).1 * (Quotient.out c).1 ≠ 0) :
    (classQuotientGraph F).degree c = 2 * fieldOrderPred F + 3 := by
  classical
  let x := (projLineGraphIsoModularQuotient (F := F)).symm c
  have hcx : projLineGraphIsoModularQuotient x = c :=
    (projLineGraphIsoModularQuotient (F := F)).apply_symm_apply c
  have hdeg := (projLineGraphIsoModularQuotient (F := F)).degree_eq x
  rw [hcx] at hdeg
  have hdeg' : (classQuotientGraph F).degree c = (projLineGraph F).degree x := by
    convert hdeg
  refine hdeg'.trans (degree_projLineGraph_of_ne fun hxx ↦ hc ?_)
  have hrel : Ring.twoSidedUnitRel (Quotient.out c).1 (rankOneMat x.1 x.2) :=
    (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mp
      ((Quotient.out_eq c).trans hcx.symm)
  exact (Ring.twoSidedUnitRel_sq_eq_zero_iff hrel).mpr
    ((rankOneMat_sq_eq_zero_iff x.1 x.2).mpr hxx)

/-- Every nilpotent equivalence class in the modular quotient graph has degree `2n + 2`. -/
theorem degree_modularQuotient_of_sq_zero [Fintype F]
    (c : Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F)))
    [Fintype ((classQuotientGraph F).neighborSet c)]
    (hc : (Quotient.out c).1 * (Quotient.out c).1 = 0) :
    (classQuotientGraph F).degree c = 2 * fieldOrderPred F + 2 := by
  classical
  let x := (projLineGraphIsoModularQuotient (F := F)).symm c
  have hcx : projLineGraphIsoModularQuotient x = c :=
    (projLineGraphIsoModularQuotient (F := F)).apply_symm_apply c
  have hdeg := (projLineGraphIsoModularQuotient (F := F)).degree_eq x
  rw [hcx] at hdeg
  have hdeg' : (classQuotientGraph F).degree c = (projLineGraph F).degree x := by
    convert hdeg
  refine hdeg'.trans (degree_projLineGraph_of_eq ?_)
  have hrel : Ring.twoSidedUnitRel (Quotient.out c).1 (rankOneMat x.1 x.2) :=
    (Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff _ _).mp
      ((Quotient.out_eq c).trans hcx.symm)
  exact (rankOneMat_sq_eq_zero_iff x.1 x.2).mp
    ((Ring.twoSidedUnitRel_sq_eq_zero_iff hrel).mp hc)

/-- **Concrete erratum witness on `ZMod 3` (`a_j = 1`, lines 193, 217, 230)**: The paper's
misprinted `N_{a_j}` (`matNk 1`) fails to annihilate `E_{-1/a_j}` (`matE (-1)`) on either side. -/
theorem matE_neg_one_mul_matNk_one_ne_zero :
    matE (-1 : ZMod 3) * matNk (1 : ZMod 3) ≠ 0 ∧
      matNk (1 : ZMod 3) * matE (-1 : ZMod 3) ≠ 0 := by
  constructor
  · intro h
    have h10 : (matE (-1 : ZMod 3) * matNk (1 : ZMod 3)) 1 0 = 0 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, matE_apply, matNk_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      inv_one] at h10
    revert h10
    decide
  · intro h
    have h01 : (matNk (1 : ZMod 3) * matE (-1 : ZMod 3)) 0 1 = 0 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, matE_apply, matNk_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      inv_one] at h01
    revert h01
    decide

/-- **Repaired `S_j` nilpotent `N_{-a_j}` on `ZMod 3` (`a_j = 1`)**: `N_{-a_j}` (`matNk (-1)`)
annihilates `E_{-1/a_j}` (`matE (-1)`) on the left (`E_{-1} * N_{-1} = 0`). -/
theorem matE_neg_one_mul_matNk_neg_one_eq_zero :
    matE (-1 : ZMod 3) * matNk (-1 : ZMod 3) = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end GraphHAndRegularity

end

end Papers.arxiv_2312_09934
