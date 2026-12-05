module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "A binary invariant of matrix
   mutation", arXiv:2311.03601, https://arxiv.org/abs/2311.03601v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2311_03601.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Invariance Properties of the $\delta$-Invariant and Congruence Invariants

Formalization of Section 1 congruence invariants and Section 2 of Roger Casals, *A binary
invariant of matrix mutation* (`arXiv:2311.03601`):

1. **Section 1 congruence and mutation invariants**:
   - Invariance of determinant (`CongruentOverZ.det_eq`, `MutationEquiv.det_eq`), rational rank
     (`CongruentOverZ.ratRank_eq`, `MutationEquiv.ratRank_eq`), rectangular Smith normal form
     (`CongruentOverZ.smithNormalForm_eq`, `CongruentOverZ.invariantFactors_eq`),
     and column entrywise gcds (`colEntryGcd_unit_mul`, `colEntryGcd_matrixMutate`,
     `perm_colEntryGcd_multiset_eq`, `MutationEquiv.colEntryGcd_multiset_eq`).
2. **Matrix lemmas (Section 2.1)**:
   - Lemma 2.1: `isSymm_sub_of_sub_transpose_eq`.
   - Lemma 2.2 (`\label{lem:3}`, repaired): `quasiCartanCompanion_mutated_diag_diff`,
     `two_dvd_quasiCartanCompanion_mutated_diag_half`,
     `four_dvd_quasiCartanCompanion_mutated_diag_diff`, plus explicit $2 \times 2$ counterexamples
     `not_lem3_paper_formula_lt` and `not_lem3_paper_formula_gt` refuting the printed closed forms
     in lines 617 and 619 of `main.tex`.
   - Lemma 2.3 and L. Shen's remark: `trace_mul_zmod_two_eq_zero`,
     `det_add_two_mul_zmod_four`, `det_add_two_elementary_symm_zmod_four`.
3. **Permutation and mutation invariance (Sections 2.2–2.3)**:
   - Lemma 2.5: `simpleSwapPermMatrix_quasiCartanCompanion_sub`.
   - Lemma 1.3: `deltaInvariant_permCongr`.
   - Theorem 1.4: `deltaInvariant_matrixMutate`,
     `deltaInvariant_eq_of_mutationEquiv`.
   - Section 2.3 Remark: `isMutationInvariant_of_symmetric_perturbation`,
     `deltaInvariant_of_tr_mod_two_eq_zero`, `not_snf_mod_four_perturbation_invariant`.

## Main declarations

- `Papers.arxiv_2311_03601.CongruentOverZ.det_eq`,
  `Papers.arxiv_2311_03601.CongruentOverZ.ratRank_eq`,
  `Papers.arxiv_2311_03601.CongruentOverZ.smithNormalForm_eq`,
  `Papers.arxiv_2311_03601.colEntryGcd`, `Papers.arxiv_2311_03601.colEntryGcd_matrixMutate`,
  `Papers.arxiv_2311_03601.MutationEquiv.colEntryGcd_multiset_eq`:
  Section 1 congruence and mutation invariants.
- `Papers.arxiv_2311_03601.isSymm_sub_of_sub_transpose_eq`: Lemma 2.1 (`lem:1`).
- `Papers.arxiv_2311_03601.quasiCartanCompanion_mutated_diag_diff`,
  `Papers.arxiv_2311_03601.two_dvd_quasiCartanCompanion_mutated_diag_half`,
  `Papers.arxiv_2311_03601.four_dvd_quasiCartanCompanion_mutated_diag_diff`,
  `Papers.arxiv_2311_03601.not_lem3_paper_formula_lt`,
  `Papers.arxiv_2311_03601.not_lem3_paper_formula_gt`: repaired `lem:3` and counterexamples.
- `Papers.arxiv_2311_03601.trace_mul_zmod_two_eq_zero`,
  `Papers.arxiv_2311_03601.det_add_two_mul_zmod_four`,
  `Papers.arxiv_2311_03601.det_add_two_elementary_symm_zmod_four`: Lemma 2.3 (`lem:2`) and
  Shen's remark.
- `Papers.arxiv_2311_03601.simpleSwapPermMatrix`,
  `Papers.arxiv_2311_03601.simpleSwapPermMatrix_quasiCartanCompanion_sub`,
  `Papers.arxiv_2311_03601.deltaInvariant_permCongr`: `lem:perm1` and `lem:perm_invariance`.
- `Papers.arxiv_2311_03601.deltaInvariant_matrixMutate`,
  `Papers.arxiv_2311_03601.deltaInvariant_eq_of_mutationEquiv`: Theorem `thm:main`.
- `Papers.arxiv_2311_03601.isMutationInvariant_of_symmetric_perturbation`,
  `Papers.arxiv_2311_03601.deltaInvariant_of_tr_mod_two_eq_zero`,
  `Papers.arxiv_2311_03601.not_snf_mod_four_perturbation_invariant`: Section 2.3 Remark.

## Source correspondence

- Section 1 (`sec:intro`, paragraph after `def:congruent`): `CongruentOverZ.det_eq`,
  `CongruentOverZ.ratRank_eq`, `CongruentOverZ.smithNormalForm_eq`,
  `CongruentOverZ.invariantFactors_eq`, `colEntryGcd_unit_mul`,
  `colEntryGcd_matrixMutate`, `perm_colEntryGcd_multiset_eq`, and `MutationEquiv.*` corollaries.
- Section 2.1 (`lem:1`, `lem:3`, `lem:2`, Remark): `isSymm_sub_of_sub_transpose_eq`,
  `quasiCartanCompanion_mutated_diag_diff`, `two_dvd_quasiCartanCompanion_mutated_diag_half`,
  `four_dvd_quasiCartanCompanion_mutated_diag_diff`, `not_lem3_paper_formula_lt`,
  `not_lem3_paper_formula_gt`, `trace_mul_zmod_two_eq_zero`, `det_add_two_mul_zmod_four`,
  `det_add_two_elementary_symm_zmod_four`.
- Section 2.2 (`lem:perm1`, `lem:perm_invariance`):
  `simpleSwapPermMatrix_quasiCartanCompanion_sub`, `deltaInvariant_permCongr`.
- Section 2.3 (`thm:main`, Remark): `deltaInvariant_matrixMutate`,
  `deltaInvariant_eq_of_mutationEquiv`, `isMutationInvariant_of_symmetric_perturbation`,
  `deltaInvariant_of_tr_mod_two_eq_zero`, `not_snf_mod_four_perturbation_invariant`.

## Formalization Notes

- Lemma 2.2 (`\label{lem:3}`, `main.tex:612–657`): the closed forms printed for `t_{ii}` in the
  `i < k` and `i > k` cases fail on general skew-symmetric matrices (e.g. `B = !![0, 1; -1, 0]`,
  see `not_lem3_paper_formula_lt` and `not_lem3_paper_formula_gt`), whereas the parity conclusions
  `2 ∣ t_{ii}` and `4 ∣ τ_{ii}` hold via the exact formula in
  `quasiCartanCompanion_mutated_diag_diff`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix
open scoped Polynomial

namespace Papers.arxiv_2311_03601

/-! ### 1. Section 1 Congruence and Mutation Invariants (det, rank, SNF, column gcd) -/

section CongruenceInvariants

variable {n : ℕ}

/-- Unimodular congruence over `ℤ` preserves the determinant. -/
theorem CongruentOverZ.det_eq {B B' : Matrix (Fin n) (Fin n) ℤ} (h : CongruentOverZ B B') :
    B'.det = B.det := by
  obtain ⟨X, hX, rfl⟩ := h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases Int.isUnit_eq_one_or hX with hx | hx <;> rw [hx] <;> ring

/-- Mutation equivalence preserves the determinant of skew-symmetric matrices. -/
theorem MutationEquiv.det_eq {B B' : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (h : MutationEquiv B B') : B'.det = B.det :=
  (h.congruentOverZ hB).det_eq

/-- Unimodular congruence over `ℤ` preserves the rational rank
`(B.map (Int.castRingHom ℚ)).rank`. -/
theorem CongruentOverZ.ratRank_eq {B B' : Matrix (Fin n) (Fin n) ℤ} (h : CongruentOverZ B B') :
    (B'.map (Int.castRingHom ℚ)).rank = (B.map (Int.castRingHom ℚ)).rank := by
  obtain ⟨X, hX, rfl⟩ := h
  have hXQ : IsUnit (X.map (Int.castRingHom ℚ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hX.map (Int.castRingHom ℚ)
  have hXTQ : IsUnit ((Xᵀ).map (Int.castRingHom ℚ)).det := by
    rw [Matrix.transpose_map, Matrix.det_transpose]
    exact hXQ
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hXTQ,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hXQ]

/-- Mutation equivalence preserves rational rank for skew-symmetric matrices. -/
theorem MutationEquiv.ratRank_eq {B B' : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (h : MutationEquiv B B') :
    (B'.map (Int.castRingHom ℚ)).rank = (B.map (Int.castRingHom ℚ)).rank :=
  (h.congruentOverZ hB).ratRank_eq

/-- Two congruent integer matrices admit identical rectangular Smith normal form invariant factors
and rank. -/
theorem CongruentOverZ.smithNormalForm_eq {B B' : Matrix (Fin n) (Fin n) ℤ}
    (h : CongruentOverZ B B') :
    ∃ (r : ℕ) (_ : r ≤ n) (d : Fin r → ℤ),
      (∀ i : Fin r, 0 < d i) ∧ (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      (∃ (U₁ V₁ U₂ V₂ : GL (Fin n) ℤ),
        (U₁ : Matrix (Fin n) (Fin n) ℤ) * B * (V₁ : Matrix (Fin n) (Fin n) ℤ) =
          Matrix.rectDiagonal n n d ∧
        (U₂ : Matrix (Fin n) (Fin n) ℤ) * B' * (V₂ : Matrix (Fin n) (Fin n) ℤ) =
          Matrix.rectDiagonal n n d) := by
  obtain ⟨X, hX, rfl⟩ := h
  obtain ⟨r, hr, _, U₁, V₁, d, hd_pos, hd_div, hSNF⟩ := Matrix.exists_rect_smith_normal_form B
  let XGL : GL (Fin n) ℤ := Matrix.nonsingInvUnit X hX
  let XTGL : GL (Fin n) ℤ := Matrix.nonsingInvUnit Xᵀ (by rwa [Matrix.det_transpose])
  refine ⟨r, hr, d, hd_pos, hd_div, U₁, V₁, U₁ * XGL⁻¹, XTGL⁻¹ * V₁, hSNF, ?_⟩
  have hXinv : ((XGL⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * X = 1 := by
    change X⁻¹ * X = 1
    exact Matrix.nonsing_inv_mul X hX
  have hXTinv : Xᵀ * ((XTGL⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = 1 := by
    change Xᵀ * (Xᵀ)⁻¹ = 1
    exact Matrix.mul_nonsing_inv Xᵀ (by rwa [Matrix.det_transpose])
  simp only [Units.val_mul]
  calc (U₁ : Matrix (Fin n) (Fin n) ℤ) * ((XGL⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
        (X * B * Xᵀ) * (((XTGL⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * V₁)
      = (U₁ : Matrix (Fin n) (Fin n) ℤ) *
          ((((XGL⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * X) * B *
            (Xᵀ * ((XTGL⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ))) * V₁ := by
          simp only [Matrix.mul_assoc]
    _ = (U₁ : Matrix (Fin n) (Fin n) ℤ) * B * V₁ := by
          rw [hXinv, hXTinv, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.rectDiagonal n n d := hSNF

/-- Mutation equivalence preserves the rectangular Smith normal form invariant factors of
skew-symmetric matrices. -/
theorem MutationEquiv.smithNormalForm_eq {B B' : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (h : MutationEquiv B B') :
    ∃ (r : ℕ) (_ : r ≤ n) (d : Fin r → ℤ),
      (∀ i : Fin r, 0 < d i) ∧ (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      (∃ (U₁ V₁ U₂ V₂ : GL (Fin n) ℤ),
        (U₁ : Matrix (Fin n) (Fin n) ℤ) * B * (V₁ : Matrix (Fin n) (Fin n) ℤ) =
          Matrix.rectDiagonal n n d ∧
        (U₂ : Matrix (Fin n) (Fin n) ℤ) * B' * (V₂ : Matrix (Fin n) (Fin n) ℤ) =
          Matrix.rectDiagonal n n d) :=
  (h.congruentOverZ hB).smithNormalForm_eq

/-- For congruent square integer matrices, their invariant-factor chains are literally equal by
uniqueness of the integer Smith normal form. -/
theorem CongruentOverZ.invariantFactors_eq {B B' : Matrix (Fin n) (Fin n) ℤ}
    (h : CongruentOverZ B B')
    {d d' : Fin n → ℤ} (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, 0 ≤ d' i)
    (hdiv : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j)
    (hdiv' : ∀ ⦃i j : Fin n⦄, i ≤ j → d' i ∣ d' j)
    {L R L' R' : GL (Fin n) ℤ}
    (hSNF : (L : Matrix (Fin n) (Fin n) ℤ) * B * (R : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.diagonal d)
    (hSNF' : (L' : Matrix (Fin n) (Fin n) ℤ) * B' * (R' : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.diagonal d') :
    d = d' := by
  obtain ⟨X, hX, rfl⟩ := h
  let XGL : GL (Fin n) ℤ := Matrix.nonsingInvUnit X hX
  let XTGL : GL (Fin n) ℤ := Matrix.nonsingInvUnit Xᵀ (by rwa [Matrix.det_transpose])
  have hL_inv : ((L⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * L = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hR_inv : (R : Matrix (Fin n) (Fin n) ℤ) *
      ((R⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hB : B = ((L⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d *
      ((R⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) := by
    calc B = (((L⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * L) * B *
          ((R : Matrix (Fin n) (Fin n) ℤ) * ((R⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)) := by
          rw [hL_inv, hR_inv, Matrix.one_mul, Matrix.mul_one]
      _ = ((L⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
            ((L : Matrix (Fin n) (Fin n) ℤ) * B * R) *
            ((R⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSNF]
  have hXval : (XGL : Matrix (Fin n) (Fin n) ℤ) = X := rfl
  have hXTval : (XTGL : Matrix (Fin n) (Fin n) ℤ) = Xᵀ := rfl
  have hcombined :
      ((L' * XGL * L⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d *
        ((R⁻¹ * XTGL * R' : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.diagonal d' := by
    simp only [Units.val_mul, hXval, hXTval]
    calc (L' : Matrix (Fin n) (Fin n) ℤ) * X *
          ((L⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d *
          (((R⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * Xᵀ * R')
        = (L' : Matrix (Fin n) (Fin n) ℤ) *
            (X * (((L⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d *
              ((R⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)) * Xᵀ) * R' := by
            simp only [Matrix.mul_assoc]
      _ = (L' : Matrix (Fin n) (Fin n) ℤ) * (X * B * Xᵀ) * R' := by rw [← hB]
      _ = Matrix.diagonal d' := hSNF'
  exact Matrix.smith_normal_form_unique hd hd' hdiv hdiv' _ _ hcombined

/-- The entrywise gcd of column `j` of a matrix over `ℤ`. -/
def colEntryGcd (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : ℤ :=
  Finset.univ.gcd fun i : Fin n ↦ B i j

theorem colEntryGcd_def (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    colEntryGcd B j = Finset.univ.gcd fun i : Fin n ↦ B i j := rfl

private lemma colEntryGcd_nonneg (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    0 ≤ colEntryGcd B j :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)

/-- Left multiplication by a unimodular matrix preserves the entry gcd of each column. -/
theorem colEntryGcd_unit_mul (U : GL (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    colEntryGcd ((U : Matrix (Fin n) (Fin n) ℤ) * B) j = colEntryGcd B j := by
  have hdvd1 : colEntryGcd B j ∣ colEntryGcd ((U : Matrix (Fin n) (Fin n) ℤ) * B) j := by
    refine Finset.dvd_gcd fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ ↦ Dvd.dvd.mul_left (Finset.gcd_dvd (Finset.mem_univ k)) _
  have hdvd2 : colEntryGcd ((U : Matrix (Fin n) (Fin n) ℤ) * B) j ∣ colEntryGcd B j := by
    refine Finset.dvd_gcd fun i _ ↦ ?_
    have hB : B = (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) * ((U : Matrix (Fin n) (Fin n) ℤ) * B) := by
      simp [← Matrix.mul_assoc]
    conv_rhs => rw [hB, Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ ↦ Dvd.dvd.mul_left (Finset.gcd_dvd (Finset.mem_univ k)) _
  exact Int.dvd_antisymm (colEntryGcd_nonneg _ j) (colEntryGcd_nonneg B j) hdvd2 hdvd1

/-- Footnote 2: matrix mutation of a skew-symmetric matrix preserves the entry gcd of each
column. -/
theorem colEntryGcd_matrixMutate {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (k j : Fin n) : colEntryGcd (matrixMutate B k) j = colEntryGcd B j := by
  have hk_gcd : colEntryGcd (matrixMutate B k) k = colEntryGcd B k := by
    have hdvd1 : colEntryGcd B k ∣ colEntryGcd (matrixMutate B k) k := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      rw [matrixMutate_eq_matrixMutation hB k, TauCeti.matrixMutation_apply_col, dvd_neg]
      exact Finset.gcd_dvd (Finset.mem_univ i)
    have hdvd2 : colEntryGcd (matrixMutate B k) k ∣ colEntryGcd B k := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      have hdiv : colEntryGcd (matrixMutate B k) k ∣ matrixMutate B k i k :=
        Finset.gcd_dvd (Finset.mem_univ i)
      conv at hdiv => rhs; rw [matrixMutate_eq_matrixMutation hB k, TauCeti.matrixMutation_apply]
      have hcond : i = (Function.Embedding.refl (Fin n)) k ∨ k = k := Or.inr rfl
      rw [ite_eq_left hcond, dvd_neg] at hdiv
      exact hdiv
    exact Int.dvd_antisymm (colEntryGcd_nonneg _ k) (colEntryGcd_nonneg B k) hdvd2 hdvd1
  by_cases hjk : j = k
  · subst hjk; exact hk_gcd
  · have step_dvd : ∀ {A : Matrix (Fin n) (Fin n) ℤ}, Aᵀ = -A →
        colEntryGcd A j ∣ colEntryGcd (matrixMutate A k) j := by
      intro A hA
      refine Finset.dvd_gcd fun i _ ↦ ?_
      rw [matrixMutate_eq_matrixMutation hA k]
      by_cases hik : i = k
      · subst hik
        rw [TauCeti.matrixMutation_apply]
        have hcond : i = (Function.Embedding.refl (Fin n)) i ∨ j = i := Or.inl rfl
        rw [ite_eq_left hcond, dvd_neg]
        exact Finset.gcd_dvd (Finset.mem_univ i)
      · rw [TauCeti.matrixMutation_apply_of_ne hik hjk]
        have hAij : colEntryGcd A j ∣ A i j := Finset.gcd_dvd (Finset.mem_univ i)
        have hAkj : colEntryGcd A j ∣ A k j := Finset.gcd_dvd (Finset.mem_univ k)
        have hpos : colEntryGcd A j ∣ (A k j)⁺ := by
          rw [posPart_def]
          rcases le_total 0 (A k j) with hle | hle
          · rwa [max_eq_left hle]
          · rw [max_eq_right hle]; exact dvd_zero _
        have hneg : colEntryGcd A j ∣ (A k j)⁻ := by
          rw [negPart_def]
          rcases le_total 0 (-A k j) with hle | hle
          · rw [max_eq_left hle, dvd_neg]; exact hAkj
          · rw [max_eq_right hle]; exact dvd_zero _
        exact dvd_sub (dvd_add hAij (hpos.mul_left _)) (hneg.mul_left _)
    have hdvd1 := step_dvd hB
    have hdvd2 := step_dvd (matrixMutate_transpose_eq_neg hB k)
    rw [matrixMutate_matrixMutate hB k] at hdvd2
    exact Int.dvd_antisymm (colEntryGcd_nonneg _ j) (colEntryGcd_nonneg B j) hdvd2 hdvd1

/-- Footnote 2: simultaneous permutation congruence preserves the multiset of column entry gcds. -/
theorem perm_colEntryGcd_multiset_eq {B P : Matrix (Fin n) (Fin n) ℤ} (hP : IsPermMatrix P) :
    (Finset.univ.val.map fun j ↦ colEntryGcd (P * B * Pᵀ) j) =
      (Finset.univ.val.map fun j ↦ colEntryGcd B j) := by
  obtain ⟨σ, rfl⟩ := hP
  let PGL : GL (Fin n) ℤ := Matrix.nonsingInvUnit (Equiv.Perm.permMatrix ℤ σ)
    (IsPermMatrix.isUnit_det ⟨σ, rfl⟩)
  have hL : ∀ j : Fin n, colEntryGcd (Equiv.Perm.permMatrix ℤ σ * B *
      (Equiv.Perm.permMatrix ℤ σ)ᵀ) j = colEntryGcd (B * (Equiv.Perm.permMatrix ℤ σ)ᵀ) j := by
    intro j
    rw [Matrix.mul_assoc]
    exact colEntryGcd_unit_mul PGL (B * (Equiv.Perm.permMatrix ℤ σ)ᵀ) j
  have hcol : ∀ j : Fin n,
      colEntryGcd (B * (Equiv.Perm.permMatrix ℤ σ)ᵀ) j = colEntryGcd B (σ j) := by
    intro j
    simp only [colEntryGcd_def, Matrix.transpose_permMatrix]
    refine congrArg (Finset.univ.gcd) (funext fun i ↦ ?_)
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · simp [PEquiv.toMatrix_apply]
    · intro l _ hl
      simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      have hlj : σ⁻¹ l ≠ j := fun h ↦ hl (by simpa using congrArg σ h)
      rw [ite_eq_right hlj, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hmap : (Finset.univ.val.map fun j ↦ colEntryGcd (Equiv.Perm.permMatrix ℤ σ * B *
      (Equiv.Perm.permMatrix ℤ σ)ᵀ) j) = Finset.univ.val.map (fun j ↦ colEntryGcd B (σ j)) := by
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    rw [hL j, hcol j]
  have hperm : Multiset.map σ Finset.univ.val = Finset.univ.val := by
    have hs := congrArg Finset.val (Finset.univ_map_equiv_to_embedding σ)
    simp only [Finset.map_val] at hs
    exact hs
  have hcomp : (fun j ↦ colEntryGcd B (σ j)) = (fun j ↦ colEntryGcd B j) ∘ σ := rfl
  rw [hmap, hcomp, ← Multiset.map_map (fun j ↦ colEntryGcd B j) σ Finset.univ.val, hperm]

/-- Footnote 2: mutation equivalence of skew-symmetric matrices preserves the multiset of column
entry gcds. -/
theorem MutationEquiv.colEntryGcd_multiset_eq {B B' : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (hmut : MutationEquiv B B') :
    (Finset.univ.val.map fun j ↦ colEntryGcd B' j) =
      (Finset.univ.val.map fun j ↦ colEntryGcd B j) := by
  obtain ⟨B₀, hsteps, P, hP, rfl⟩ := hmut
  have hchain : ∀ {A : Matrix (Fin n) (Fin n) ℤ},
      Relation.ReflTransGen MutationEquivStep B A →
      Aᵀ = -A ∧ ∀ j : Fin n, colEntryGcd A j = colEntryGcd B j := by
    intro A hrt
    induction hrt with
    | refl => exact ⟨hB, fun _ ↦ rfl⟩
    | @tail A C _ hstep ih =>
      obtain ⟨hA_skew, hgcd⟩ := ih
      cases hstep with
      | mutate k =>
        exact ⟨matrixMutate_transpose_eq_neg hA_skew k,
          fun j ↦ (colEntryGcd_matrixMutate hA_skew k j).trans (hgcd j)⟩
  obtain ⟨_, hgcd⟩ := hchain hsteps
  rw [perm_colEntryGcd_multiset_eq hP]
  exact Multiset.map_congr rfl fun j _ ↦ hgcd j

end CongruenceInvariants

/-! ### 2. Matrix Lemmas (Section 2.1: `lem:1`, `lem:2`, `lem:3`) -/

section MatrixLemmas

variable {n : ℕ}

/-- If `Z = V - Vᵀ` and `Z = W - Wᵀ` (in particular for skew-symmetric `Z`), then `V - W` is
symmetric. -/
theorem isSymm_sub_of_sub_transpose_eq {Z V W : Matrix (Fin n) (Fin n) ℤ}
    (hV : V - Vᵀ = Z) (hW : W - Wᵀ = Z) :
    (V - W)ᵀ = V - W := by
  have hVt : Vᵀ = V - Z := by rw [← hV]; abel
  have hWt : Wᵀ = W - Z := by rw [← hW]; abel
  rw [Matrix.transpose_sub, hVt, hWt]
  abel

private lemma trace_eq_zero_mod_two_of_symm_diag_zero {Y X : Matrix (Fin n) (Fin n) ℤ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (hdiag : ∀ i, Y i i = 0) :
    ((X * Y).trace : ZMod 2) = 0 := by
  let V := unipotentCompanion Y
  have hmapY : Y.map (Int.castRingHom (ZMod 2)) =
      (V - Vᵀ).map (Int.castRingHom (ZMod 2)) := by
    ext i j
    exact (sub_transpose_unipotentCompanion_mod_two hY hdiag i j).symm
  have hXmap : (X.map (Int.castRingHom (ZMod 2)))ᵀ = X.map (Int.castRingHom (ZMod 2)) := by
    ext i j
    simpa [Matrix.map_apply, Matrix.transpose_apply] using congrArg (Int.castRingHom (ZMod 2))
      (congrFun (congrFun hX i) j)
  have hcast : ((X * Y).trace : ZMod 2) =
      (X.map (Int.castRingHom (ZMod 2)) * (V - Vᵀ).map (Int.castRingHom (ZMod 2))).trace := by
    change Int.castRingHom (ZMod 2) (X * Y).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, Int.coe_castRingHom]
    have hm : ∀ i, (↑((X * Y) i i) : ZMod 2) =
        (X.map (Int.castRingHom (ZMod 2)) * (V - Vᵀ).map (Int.castRingHom (ZMod 2))) i i := by
      intro i
      change (Int.castRingHom (ZMod 2)) ((X * Y) i i) = _
      have hmul : (X * Y).map (Int.castRingHom (ZMod 2)) =
          X.map (Int.castRingHom (ZMod 2)) * (V - Vᵀ).map (Int.castRingHom (ZMod 2)) := by
        rw [Matrix.map_mul (f := Int.castRingHom (ZMod 2)), hmapY]
      exact congrFun (congrFun hmul i) i
    exact Finset.sum_congr rfl fun i _ ↦ hm i
  rw [hcast]
  have hsub : (V - Vᵀ).map (Int.castRingHom (ZMod 2)) =
      V.map (Int.castRingHom (ZMod 2)) - (V.map (Int.castRingHom (ZMod 2)))ᵀ := by
    ext i j; simp
  rw [hsub, Matrix.mul_sub, Matrix.trace_sub]
  have hT : (X.map (Int.castRingHom (ZMod 2)) * (V.map (Int.castRingHom (ZMod 2)))ᵀ) =
      (V.map (Int.castRingHom (ZMod 2)) * X.map (Int.castRingHom (ZMod 2)))ᵀ := by
    rw [Matrix.transpose_mul, hXmap]
  rw [hT, Matrix.trace_transpose, Matrix.trace_mul_comm, sub_self]

private lemma four_dvd_det_add_two_mul_of_symm_diag_zero {R Y : Matrix (Fin n) (Fin n) ℤ}
    (hR : Rᵀ = R) (hY : Yᵀ = Y) (hdiag : ∀ i, Y i i = 0) :
    (4 : ℤ) ∣ (R + (2 : ℤ) • Y).det - R.det := by
  let P : Matrix (Fin n) (Fin n) ℤ[X] :=
    R.map Polynomial.C + (Polynomial.X : ℤ[X]) • Y.map Polynomial.C
  let f : ℤ[X] := P.det
  have h0 : f.coeff 0 = R.det := by
    have hev : f.eval 0 = R.det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hev
  have h2 : f.eval 2 = (R + (2 : ℤ) • Y).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [Polynomial.coe_evalRingHom, RingHom.mapMatrix_apply, Matrix.map_apply, P,
      Matrix.add_apply, Matrix.smul_apply, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, smul_eq_mul]
  have hcoeff1 : f.coeff 1 = (R.adjugate * Y).trace := by
    have hderiv : f.derivative.eval 0 = f.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    have hprod_deriv : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n,
            (Polynomial.C (R i (σ i)) +
              Polynomial.X * Polynomial.C (Y i (σ i)))).derivative.eval 0 =
          ∑ k : Fin n, Y k (σ k) * ∏ i ∈ Finset.univ.erase k, R i (σ i) := by
      intro σ
      have hd := Polynomial.derivative_prod (s := Finset.univ.val)
        (f := fun i : Fin n ↦
          Polynomial.C (R i (σ i)) + Polynomial.X * Polynomial.C (Y i (σ i)))
      change Polynomial.derivative
        (∏ i : Fin n, (Polynomial.C (R i (σ i)) + Polynomial.X * Polynomial.C (Y i (σ i)))) =
          ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k,
            (Polynomial.C (R i (σ i)) + Polynomial.X * Polynomial.C (Y i (σ i)))) *
              Polynomial.derivative
                (Polynomial.C (R k (σ k)) + Polynomial.X * Polynomial.C (Y k (σ k))) at hd
      have hev := congrArg (Polynomial.eval 0) hd
      rw [hev, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change Polynomial.eval 0 _ = _
      rw [Polynomial.eval_mul, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_C,
        mul_zero, add_zero, Polynomial.eval_C, Polynomial.eval_prod]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    have hf_eq : f = ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n,
          (Polynomial.C (R i (σ i)) + Polynomial.X * Polynomial.C (Y i (σ i))) := by
      rw [show f = P.det from rfl, ← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def]
      simp only [P, Matrix.transpose_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul]
    have hfderiv : f.derivative.eval 0 =
        ∑ k : Fin n, (R.updateRow k (Y k)).det := by
      rw [hf_eq, Polynomial.derivative_sum, ← Polynomial.coe_evalRingHom, map_sum]
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          Polynomial.evalRingHom 0 (Polynomial.derivative
            ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n,
              (Polynomial.C (R i (σ i)) + Polynomial.X * Polynomial.C (Y i (σ i))))) =
            (Equiv.Perm.sign σ : ℤ) •
              ∑ k : Fin n, Y k (σ k) * ∏ i ∈ Finset.univ.erase k, R i (σ i) := by
        intro σ
        rw [Polynomial.derivative_smul, Polynomial.coe_evalRingHom,
          Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hprod_deriv σ,
          smul_eq_mul]
      simp_rw [hterm, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Matrix.det_transpose, Matrix.det_apply]
      have hRT_update : ∀ σ : Equiv.Perm (Fin n),
          (∏ i : Fin n, (R.updateRow k (Y k))ᵀ (σ i) i) =
            Y k (σ k) * ∏ i ∈ Finset.univ.erase k, R i (σ i) := by
        intro σ
        simp only [Matrix.transpose_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Matrix.updateRow_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Matrix.updateRow_ne (Finset.mem_erase.mp hi).1]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [zsmul_eq_mul, Units.smul_def, zsmul_eq_mul, hRT_update σ]
    rw [← hderiv, hfderiv, Matrix.sum_det_updateRow_eq_trace_adjugate_mul]
  have hadj_symm : R.adjugateᵀ = R.adjugate := by
    rw [Matrix.adjugate_transpose, hR]
  have htr_even : (2 : ℤ) ∣ (R.adjugate * Y).trace :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      (trace_eq_zero_mod_two_of_symm_diag_zero hadj_symm hY hdiag)
  obtain ⟨m, hm⟩ := htr_even
  have heval : f.eval 2 = f.coeff 0 + 2 * f.coeff 1 +
      4 * ∑ i ∈ Finset.Ico 2 (f.natDegree + 1), f.coeff i * 2 ^ (i - 2) := by
    rw [Polynomial.eval_eq_sum_range]
    rcases Nat.lt_or_ge (f.natDegree + 1) 2 with hlt | hle
    · have h0' : f.natDegree = 0 := by omega
      have hc1 : f.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hIco : Finset.Ico 2 (0 + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [h0', hIco, Finset.sum_empty, hc1]
      simp
    · have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ f.coeff i * (2 : ℤ) ^ i) hle
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
      rw [← hsplit]
      have hico : ∑ i ∈ Finset.Ico 2 (f.natDegree + 1), f.coeff i * (2 : ℤ) ^ i =
          4 * ∑ i ∈ Finset.Ico 2 (f.natDegree + 1), f.coeff i * 2 ^ (i - 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
        rw [show (2 : ℤ) ^ i = 4 * (2 : ℤ) ^ (i - 2) by
          calc (2 : ℤ) ^ i = 2 ^ (2 + (i - 2)) := by congr 1; omega
            _ = 2 ^ 2 * 2 ^ (i - 2) := pow_add _ _ _
            _ = 4 * 2 ^ (i - 2) := by norm_num]
        ring
      rw [hico]
      ring
  rw [h2, h0, hcoeff1, hm] at heval
  exact ⟨m + ∑ i ∈ Finset.Ico 2 (f.natDegree + 1), f.coeff i * 2 ^ (i - 2), by linarith⟩

/-- Lemma 2.3(1): if `Y` is symmetric with zero diagonal and `X` is symmetric,
then `tr(X * Y) ≡ 0 (mod 2)`. -/
theorem trace_mul_zmod_two_eq_zero {X Y : Matrix (Fin n) (Fin n) ℤ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (hdiag : ∀ i, Y i i = 0) :
    ((X * Y).trace : ZMod 2) = 0 :=
  trace_eq_zero_mod_two_of_symm_diag_zero hX hY hdiag

/-- Lemma 2.3(2): if `Y` is symmetric with zero diagonal and `R` is symmetric,
then `det(R + 2 • Y) ≡ det(R) (mod 4)`. -/
theorem det_add_two_mul_zmod_four {R Y : Matrix (Fin n) (Fin n) ℤ}
    (hR : Rᵀ = R) (hY : Yᵀ = Y) (hdiag : ∀ i, Y i i = 0) :
    ((R + (2 : ℤ) • Y).det : ZMod 4) = (R.det : ZMod 4) := by
  have hdvd := four_dvd_det_add_two_mul_of_symm_diag_zero hR hY hdiag
  exact sub_eq_zero.mp (by
    simpa [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hdvd)

/-- Remark following Lemma 2.3 (attributed to L. Shen): for any symmetric integer matrix `R` and
indices `i j : Fin n`, adding `2 (ε_{ij} + ε_{ji})` preserves `det R (mod 4)`. -/
theorem det_add_two_elementary_symm_zmod_four {R : Matrix (Fin n) (Fin n) ℤ}
    (hR : Rᵀ = R) {i j : Fin n} :
    ((R + (2 : ℤ) •
        (Matrix.single i j (1 : ℤ) + Matrix.single j i (1 : ℤ))).det : ZMod 4) =
      (R.det : ZMod 4) := by
  by_cases hij : i = j
  · subst hij
    change Int.castRingHom (ZMod 4) _ = Int.castRingHom (ZMod 4) _
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    have hmap : (R + (2 : ℤ) • (Matrix.single i i (1 : ℤ) + Matrix.single i i (1 : ℤ))).map
        (Int.castRingHom (ZMod 4)) = R.map (Int.castRingHom (ZMod 4)) := by
      ext a b
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      split_ifs
      · have h4 : (4 : ZMod 4) = 0 := by decide
        calc (R a b : ZMod 4) + 2 * (1 + 1) = (R a b : ZMod 4) + 4 := by ring
          _ = (R a b : ZMod 4) := by rw [h4, add_zero]
      · simp
    rw [hmap]
  · refine det_add_two_mul_zmod_four hR ?_ ?_
    · rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]
    · intro a
      simp only [Matrix.add_apply, Matrix.single_apply]
      by_cases hai : a = i
      · subst hai; simp [Ne.symm hij]
      · by_cases haj : a = j
        · subst haj; simp [hij]
        · simp [Ne.symm hai, Ne.symm haj]

/-- **Repaired Lemma 2.2**: for a skew-symmetric matrix `B`, the `i`-th diagonal
entry of `M_k(B) * 𝔖(B) * M_k(B)ᵀ - 𝔖(μ_k(B))` is `2 * t_{ii}` where `t_{ii} = 0` for `i ≤ k`
and `t_{ii} = 2 * max 0 (-B i k) ^ 2` for `i > k`. -/
theorem quasiCartanCompanion_mutated_diag_diff {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k i : Fin n) :
    (replicatingMatrix B k * quasiCartanCompanion B * (replicatingMatrix B k)ᵀ -
        quasiCartanCompanion (matrixMutate B k)) i i =
      2 * (if i ≤ k then 0 else 2 * (max 0 (-B i k)) ^ 2) := by
  have hdiag : ∀ a : Fin n, B a a = 0 := fun a ↦ by
    have h := congrFun (congrFun hB a) a
    simp only [transpose_apply, Matrix.neg_apply] at h; omega
  have hskew (a b : Fin n) : B b a = -B a b := by simpa using congrFun (congrFun hB a) b
  have hkk := hdiag k
  let M := replicatingMatrix B k
  let V := unipotentCompanion B
  have hMVM_ii : (M * V * Mᵀ) i i = 1 + if i ≤ k then 0 else 2 * (max 0 (-B i k)) ^ 2 := by
    rw [Matrix.mul_assoc]
    by_cases hik : i = k
    · subst hik
      have hrow_k : ∀ l : Fin n, M i l = if l = i then -1 else 0 := fun l ↦ by
        dsimp only [M]
        by_cases hli : l = i
        · subst hli; rw [ite_eq_left rfl, replicatingMatrix_apply_of_diag_zero hkk]; simp
        · rw [ite_eq_right hli, replicatingMatrix_apply_of_diag_zero hkk, ite_eq_right hli,
            ite_eq_right (Ne.symm hli)]
      have hVM_kk : (V * Mᵀ) i i = -1 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · dsimp only [M, V]
          rw [transpose_apply, replicatingMatrix_apply_of_diag_zero hkk, ite_eq_left rfl,
            ite_eq_left rfl, unipotentCompanion_apply_self]; ring
        · intro l _ hli
          have hz : Mᵀ l i = 0 := by
            rw [transpose_apply, hrow_k l, ite_eq_right hli]
          rw [hz, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hrow_k i, ite_eq_left rfl, hVM_kk, ite_eq_left (le_refl i)]; ring
      · intro l _ hli
        rw [hrow_k l, ite_eq_right hli, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have hAii : (V * Mᵀ) i i = 1 + V i k * max 0 (-B i k) := by
        rw [Matrix.mul_apply]
        have hsum : (∑ l : Fin n, V i l * Mᵀ l i) = V i i * Mᵀ i i + V i k * Mᵀ k i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single k]
          · intro l hl hlk
            have hli : l ≠ i := (Finset.mem_erase.mp hl).1
            have hz : Mᵀ l i = 0 := by
              dsimp only [M]
              rw [transpose_apply, replicatingMatrix_apply_of_diag_zero hkk, ite_eq_right hlk,
                ite_eq_right (Ne.symm hli)]
            rw [hz, mul_zero]
          · intro hkmem
            exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩) hkmem
        dsimp only [M, V] at hsum ⊢
        rw [hsum, transpose_apply, replicatingMatrix_apply_of_diag_zero hkk i i, ite_eq_right hik,
          ite_eq_left rfl, unipotentCompanion_apply_self, transpose_apply,
          replicatingMatrix_apply_of_diag_zero hkk i k, ite_eq_left rfl, ite_eq_right hik]
        ring
      have hAki : (V * Mᵀ) k i = V k i + max 0 (-B i k) := by
        rw [Matrix.mul_apply]
        have hsum : (∑ l : Fin n, V k l * Mᵀ l i) = V k i * Mᵀ i i + V k k * Mᵀ k i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single k]
          · intro l hl hlk
            have hli : l ≠ i := (Finset.mem_erase.mp hl).1
            have hz : Mᵀ l i = 0 := by
              dsimp only [M]
              rw [transpose_apply, replicatingMatrix_apply_of_diag_zero hkk, ite_eq_right hlk,
                ite_eq_right (Ne.symm hli)]
            rw [hz, mul_zero]
          · intro hkmem
            exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩) hkmem
        dsimp only [M, V] at hsum ⊢
        rw [hsum, transpose_apply, replicatingMatrix_apply_of_diag_zero hkk i i, ite_eq_right hik,
          ite_eq_left rfl, unipotentCompanion_apply_self, transpose_apply,
          replicatingMatrix_apply_of_diag_zero hkk i k, ite_eq_left rfl, ite_eq_right hik]
        ring
      rw [Matrix.mul_apply]
      have hsum : (∑ l : Fin n, M i l * (V * Mᵀ) l i) =
          M i i * (V * Mᵀ) i i + M i k * (V * Mᵀ) k i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single k]
        · intro l hl hlk
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          have hz : M i l = 0 := by
            dsimp only [M]
            rw [replicatingMatrix_apply_of_diag_zero hkk, ite_eq_right hlk, ite_eq_right hli.symm]
          rw [hz, zero_mul]
        · intro hkmem
          exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩) hkmem
      dsimp only [M] at hsum ⊢
      rw [hsum, replicatingMatrix_apply_of_diag_zero hkk i i, ite_eq_right hik, ite_eq_left rfl,
        replicatingMatrix_apply_of_diag_zero hkk i k, ite_eq_left rfl, ite_eq_right hik,
        hAii, hAki]
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · have hle : i ≤ k := hlt.le
        rw [ite_eq_left hle, add_zero]
        have hVik : V i k = B i k := by simp [V, hlt]
        have hVki : V k i = 0 := by simp [V, hlt.not_gt, Ne.symm hik]
        rw [hVik, hVki]
        rcases le_total (-B i k) 0 with hneg | hpos
        · rw [max_eq_left hneg]; ring
        · rw [max_eq_right hpos]; ring
      · have hnle : ¬ i ≤ k := fun h ↦ lt_irrefl k (lt_of_lt_of_le hgt h)
        rw [ite_eq_right hnle]
        have hVik : V i k = 0 := by simp [V, not_lt_of_gt hgt, hik]
        have hVki : V k i = B k i := by simp [V, hgt]
        rw [hVik, hVki, hskew i k]
        rcases le_total (-B i k) 0 with hneg | hpos
        · rw [max_eq_left hneg]; ring
        · rw [max_eq_right hpos]; ring
  have hMVTM_ii : (M * Vᵀ * Mᵀ) i i = (M * V * Mᵀ) i i := by
    have hT : (M * V * Mᵀ)ᵀ = M * Vᵀ * Mᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← hT, Matrix.transpose_apply]
  have hS : quasiCartanCompanion B = V + Vᵀ := quasiCartanCompanion_def B
  rw [Matrix.sub_apply, hS, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hMVTM_ii, hMVM_ii,
    quasiCartanCompanion_apply_self]
  ring

/-- The diagonal half-differences `t_{ii} = (M_k V(B) M_kᵀ - V(μ_k(B)))_{ii}` are always even. -/
theorem two_dvd_quasiCartanCompanion_mutated_diag_half (B : Matrix (Fin n) (Fin n) ℤ)
    (k i : Fin n) :
    (2 : ℤ) ∣ (if i ≤ k then 0 else 2 * (max 0 (-B i k)) ^ 2) := by
  split_ifs
  · exact dvd_zero 2
  · exact dvd_mul_right 2 _

/-- Every diagonal entry of `M_k(B) * 𝔖(B) * M_k(B)ᵀ - 𝔖(μ_k(B))` is divisible by `4`. -/
theorem four_dvd_quasiCartanCompanion_mutated_diag_diff {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (k i : Fin n) :
    (4 : ℤ) ∣ (replicatingMatrix B k * quasiCartanCompanion B * (replicatingMatrix B k)ᵀ -
      quasiCartanCompanion (matrixMutate B k)) i i := by
  rw [quasiCartanCompanion_mutated_diag_diff hB k i]
  obtain ⟨m, hm⟩ := two_dvd_quasiCartanCompanion_mutated_diag_half B k i
  rw [hm]
  exact ⟨m, by ring⟩

/-- Counterexample to the printed `i < k` closed form in `\label{lem:3}` (`main.tex:617`) on the
skew-symmetric `2 × 2` matrix `B = !![0, 1; -1, 0]` at `k = 1`, `i = 0`. -/
theorem not_lem3_paper_formula_lt :
    let B : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    Bᵀ = -B ∧
      (replicatingMatrix B 1 * quasiCartanCompanion B * (replicatingMatrix B 1)ᵀ -
        quasiCartanCompanion (matrixMutate B 1)) 0 0 ≠
      2 * ((B 0 1 + max 0 (B 0 1)) * max 0 (B 0 1)) := by
  intro B
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
  decide

/-- Counterexample to the printed `i > k` closed form in `\label{lem:3}` (`main.tex:619`) on the
skew-symmetric `2 × 2` matrix `B = !![0, 1; -1, 0]` at `k = 0`, `i = 1`. -/
theorem not_lem3_paper_formula_gt :
    let B : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    Bᵀ = -B ∧
      (replicatingMatrix B 0 * quasiCartanCompanion B * (replicatingMatrix B 0)ᵀ -
        quasiCartanCompanion (matrixMutate B 0)) 1 1 ≠
      2 * ((B 1 0 + max 0 (-B 1 0)) * max 0 (-B 1 0)) := by
  intro B
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
  decide

end MatrixLemmas

/-! ### 3. Permutation Invariance and Main Mutation Theorem (Sections 2.2–2.3) -/

section InvarianceProofs

variable {n : ℕ}

/-- Permutation matrix `P_{s_k}` associated with the simple transposition `swap k.castSucc k.succ`
in `Equiv.Perm (Fin (m + 1))`. -/
def simpleSwapPermMatrix {m : ℕ} (k : Fin m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Equiv.Perm.permMatrix ℤ (Equiv.swap k.castSucc k.succ)

theorem simpleSwapPermMatrix_def {m : ℕ} (k : Fin m) :
    simpleSwapPermMatrix k = Equiv.Perm.permMatrix ℤ (Equiv.swap k.castSucc k.succ) := rfl

/-- `simpleSwapPermMatrix k` is a permutation matrix (`IsPermMatrix`). -/
theorem isPermMatrix_simpleSwapPermMatrix {m : ℕ} (k : Fin m) :
    IsPermMatrix (simpleSwapPermMatrix k) :=
  ⟨Equiv.swap k.castSucc k.succ, rfl⟩

/-- Entrywise evaluation of `P_{s_k} * A * P_{s_k}ᵀ` via conjugation by `swap k.castSucc k.succ`. -/
private lemma simpleSwapPermMatrix_conj_apply {m : ℕ} (k : Fin m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (i j : Fin (m + 1)) :
    (simpleSwapPermMatrix k * A * (simpleSwapPermMatrix k)ᵀ) i j =
      A (Equiv.swap k.castSucc k.succ i) (Equiv.swap k.castSucc k.succ j) := by
  let s : Equiv.Perm (Fin (m + 1)) := Equiv.swap k.castSucc k.succ
  have hT : (simpleSwapPermMatrix k)ᵀ = Equiv.Perm.permMatrix ℤ s := by
    rw [simpleSwapPermMatrix_def, Matrix.transpose_permMatrix, Equiv.swap_inv]
  rw [Matrix.mul_apply, Finset.sum_eq_single (s j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (s i)]
    · simp [simpleSwapPermMatrix_def, s, PEquiv.toMatrix_apply]
    · intro l _ hli
      simp only [simpleSwapPermMatrix_def, s, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      have hsil : s i ≠ l := Ne.symm hli
      rw [ite_eq_right hsil, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · intro l _ hlj
    have hz : (simpleSwapPermMatrix k)ᵀ l j = 0 := by
      rw [hT]
      simp only [s, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
        Option.some.injEq]
      have hslj : s l ≠ j := fun h ↦ hlj (by simpa [s] using congrArg s h)
      rw [ite_eq_right hslj]
    rw [hz, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ _) hj

/-- For `P = simpleSwapPermMatrix k` and skew-symmetric `B`,
`P * 𝔖(B) * Pᵀ - 𝔖(P * B * Pᵀ) = 2 * B k.castSucc k.succ * (ε_{k, k+1} + ε_{k+1, k})`. -/
theorem simpleSwapPermMatrix_quasiCartanCompanion_sub {m : ℕ} (k : Fin m)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hB : Bᵀ = -B) :
    simpleSwapPermMatrix k * quasiCartanCompanion B * (simpleSwapPermMatrix k)ᵀ -
        quasiCartanCompanion (simpleSwapPermMatrix k * B * (simpleSwapPermMatrix k)ᵀ) =
      (2 * B k.castSucc k.succ) •
        (Matrix.single k.castSucc k.succ (1 : ℤ) + Matrix.single k.succ k.castSucc (1 : ℤ)) := by
  let s : Equiv.Perm (Fin (m + 1)) := Equiv.swap k.castSucc k.succ
  have hskew (a b : Fin (m + 1)) : B b a = -B a b := by simpa using congrFun (congrFun hB a) b
  have hk_ne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  have hk_lt : k.castSucc < k.succ := Fin.castSucc_lt_succ
  ext i j
  rw [Matrix.sub_apply, simpleSwapPermMatrix_conj_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single_apply, Matrix.single_apply, quasiCartanCompanion_apply,
    quasiCartanCompanion_apply, simpleSwapPermMatrix_conj_apply,
    simpleSwapPermMatrix_conj_apply]
  have hs_lt : ∀ {x y : Fin (m + 1)},
      ¬ ((x = k.castSucc ∧ y = k.succ) ∨ (x = k.succ ∧ y = k.castSucc)) →
      (x < y ↔ s x < s y) := by
    intro x y hxy
    have hs0 : ∀ {a b : Fin (m + 1)}, a < b → ¬ (a = k.castSucc ∧ b = k.succ) → s a < s b := by
      intro a b hab hnot
      by_cases ha0 : a = k.castSucc
      · subst ha0
        have hb1 : b ≠ k.succ := fun hb ↦ hnot ⟨rfl, hb⟩
        have hb_gt : k.succ < b := by
          rcases lt_or_gt_of_ne hb1 with hlt | hgt
          · exfalso; exact absurd (Nat.le_of_lt_succ (by simpa [Fin.lt_def] using hlt))
              (not_le_of_gt (by simpa [Fin.lt_def] using hab))
          · exact hgt
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hab.ne') hb1]
        exact hb_gt
      · by_cases ha1 : a = k.succ
        · subst ha1
          have hb_ne0 : b ≠ k.castSucc := (lt_trans hk_lt hab).ne'
          have hb_ne1 : b ≠ k.succ := hab.ne'
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_ne0 hb_ne1]
          exact lt_trans hk_lt hab
        · by_cases hb0 : b = k.castSucc
          · subst hb0
            have ha_lt : a < k.succ := lt_trans hab hk_lt
            rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_left]
            exact ha_lt
          · by_cases hb1 : b = k.succ
            · subst hb1
              have ha_lt : a < k.castSucc := by
                rcases lt_or_gt_of_ne ha0 with hlt | hgt
                · exact hlt
                · exfalso; exact ha1 (Fin.ext (by
                    have h1 : (k : ℕ) < (a : ℕ) := by simpa [Fin.lt_def] using hgt
                    have h2 : (a : ℕ) < (k : ℕ) + 1 := by simpa [Fin.lt_def] using hab
                    omega))
              rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_right]
              exact ha_lt
            · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
              exact hab
    constructor
    · intro hlt
      exact hs0 hlt fun hp ↦ hxy (Or.inl hp)
    · intro hslt
      have hnot_s : ¬ (s x = k.castSucc ∧ s y = k.succ) := by
        rintro ⟨hx, hy⟩
        apply hxy
        right
        exact ⟨by simpa [s] using congrArg s hx, by simpa [s] using congrArg s hy⟩
      have hss := hs0 hslt hnot_s
      simpa [s] using hss
  by_cases h1 : i = k.castSucc ∧ j = k.succ
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hk_ne, hk_ne.symm, hk_lt, hk_lt.not_gt, hskew k.succ k.castSucc]; ring
  · by_cases h2 : i = k.succ ∧ j = k.castSucc
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hk_ne, hk_ne.symm, hk_lt, hk_lt.not_gt, hskew k.succ k.castSucc]; ring
    · have hnot : ¬ ((i = k.castSucc ∧ j = k.succ) ∨ (i = k.succ ∧ j = k.castSucc)) :=
        not_or.mpr ⟨h1, h2⟩
      have hsmul : (2 * B k.castSucc k.succ) •
          ((if k.castSucc = i ∧ k.succ = j then (1 : ℤ) else 0) +
            if k.succ = i ∧ k.castSucc = j then 1 else 0) = 0 := by
        have h1' : ¬ (k.castSucc = i ∧ k.succ = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
        have h2' : ¬ (k.succ = i ∧ k.castSucc = j) := fun ⟨a, b⟩ ↦ h2 ⟨a.symm, b.symm⟩
        simp [h1', h2']
      rw [hsmul]
      by_cases hij : i = j
      · subst hij; simp
      · have hsij : s i ≠ s j := fun h ↦ hij (s.injective h)
        rw [ite_eq_right hsij, ite_eq_right hij]
        by_cases hlt : i < j
        · have hslt : s i < s j := (hs_lt hnot).mp hlt
          rw [ite_eq_left hslt, ite_eq_left hlt, sub_self]
        · have hslt : ¬ s i < s j := fun h ↦ hlt ((hs_lt hnot).mpr h)
          rw [ite_eq_right hslt, ite_eq_right hlt]
          simp

private lemma f_eq_of_permCongr_of_congr_pert {C : Type*}
    (f : Matrix (Fin n) (Fin n) ℤ → C)
    (hcongr : ∀ {S U : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → IsUnit U.det → f (U * S * Uᵀ) = f S)
    (hpert : ∀ {S Y : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → Yᵀ = Y → (∀ i, Y i i = 0) → f (S + (2 : ℤ) • Y) = f S)
    {B P : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) (hP : IsPermMatrix P) :
    f (quasiCartanCompanion (P * B * Pᵀ)) = f (quasiCartanCompanion B) := by
  obtain ⟨σ, rfl⟩ := hP
  suffices hstep : ∀ τ : Equiv.Perm (Fin n), ∀ A : Matrix (Fin n) (Fin n) ℤ,
      Aᵀ = -A → f (quasiCartanCompanion (Equiv.Perm.permMatrix ℤ τ * A *
        (Equiv.Perm.permMatrix ℤ τ)ᵀ)) = f (quasiCartanCompanion A) from hstep σ B hB
  intro τ
  rcases n with _ | m
  · intro A _
    have : τ = 1 := Subsingleton.elim _ _
    subst this; simp
  · have hmem : τ ∈ Submonoid.closure (Set.range fun k : Fin m ↦ Equiv.swap k.castSucc k.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]
      trivial
    induction hmem using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      intro A hA
      change f (quasiCartanCompanion (simpleSwapPermMatrix k * A * (simpleSwapPermMatrix k)ᵀ)) =
        f (quasiCartanCompanion A)
      let P := simpleSwapPermMatrix k
      let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        -(A k.castSucc k.succ) •
          (Matrix.single k.castSucc k.succ (1 : ℤ) + Matrix.single k.succ k.castSucc (1 : ℤ))
      have hPT : quasiCartanCompanion (P * A * Pᵀ) =
          P * quasiCartanCompanion A * Pᵀ + (2 : ℤ) • T := by
        have hsub := simpleSwapPermMatrix_quasiCartanCompanion_sub k hA
        change P * quasiCartanCompanion A * Pᵀ - quasiCartanCompanion (P * A * Pᵀ) = _ at hsub
        rw [show (2 : ℤ) • T = -((2 * A k.castSucc k.succ) •
            (Matrix.single k.castSucc k.succ (1 : ℤ) + Matrix.single k.succ k.castSucc (1 : ℤ)))
          by ext i j
             simp only [T, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
               Matrix.single_apply, smul_eq_mul]
             ring, ← hsub]
        abel
      have hR_symm : (P * quasiCartanCompanion A * Pᵀ)ᵀ = P * quasiCartanCompanion A * Pᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          quasiCartanCompanion_transpose, Matrix.mul_assoc]
      have hT_symm : Tᵀ = T := by
        ext i j
        simp only [T, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.single_apply, smul_eq_mul]
        ring_nf
        by_cases h1 : k.castSucc = i ∧ k.succ = j
        · obtain ⟨rfl, rfl⟩ := h1
          simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
        · by_cases h2 : k.succ = i ∧ k.castSucc = j
          · obtain ⟨rfl, rfl⟩ := h2
            simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
          · have h1' : ¬ (k.castSucc = i ∧ k.succ = j) := h1
            have h2' : ¬ (k.succ = i ∧ k.castSucc = j) := h2
            have h3' : ¬ (k.castSucc = j ∧ k.succ = i) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
            have h4' : ¬ (k.succ = j ∧ k.castSucc = i) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
            simp [h1', h2', h3', h4']
      have hT_diag : ∀ i, T i i = 0 := fun i ↦ by
        simp only [T, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
        have h1 : ¬ (k.castSucc = i ∧ k.succ = i) := fun ⟨a, b⟩ ↦
          Fin.castSucc_lt_succ.ne (a.trans b.symm)
        have h2 : ¬ (k.succ = i ∧ k.castSucc = i) := fun ⟨a, b⟩ ↦
          Fin.castSucc_lt_succ.ne (b.trans a.symm)
        simp [h1, h2]
      rw [hPT, hpert hR_symm hT_symm hT_diag,
        hcongr (quasiCartanCompanion_transpose A) (isPermMatrix_simpleSwapPermMatrix k).isUnit_det]
    | one =>
      intro A _
      simp
    | mul x y _ _ ihx ihy =>
      intro A hA
      rw [Matrix.permMatrix_mul, Matrix.transpose_mul]
      have hmul : Equiv.Perm.permMatrix ℤ y * Equiv.Perm.permMatrix ℤ x * A *
          ((Equiv.Perm.permMatrix ℤ x)ᵀ * (Equiv.Perm.permMatrix ℤ y)ᵀ) =
          Equiv.Perm.permMatrix ℤ y *
            (Equiv.Perm.permMatrix ℤ x * A * (Equiv.Perm.permMatrix ℤ x)ᵀ) *
            (Equiv.Perm.permMatrix ℤ y)ᵀ := by
        simp only [Matrix.mul_assoc]
      have hA_x : (Equiv.Perm.permMatrix ℤ x * A * (Equiv.Perm.permMatrix ℤ x)ᵀ)ᵀ =
          -(Equiv.Perm.permMatrix ℤ x * A * (Equiv.Perm.permMatrix ℤ x)ᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [hmul, ihy _ hA_x, ihx _ hA]

/-- Lemma 1.3: for any skew-symmetric `B` and permutation matrix
`P`, `deltaInvariant (P * B * Pᵀ) = deltaInvariant B`. -/
theorem deltaInvariant_permCongr {B P : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (hP : IsPermMatrix P) :
    deltaInvariant (P * B * Pᵀ) = deltaInvariant B :=
  f_eq_of_permCongr_of_congr_pert (fun S ↦ (S.det : ZMod 4))
    (fun {S U} _ hU ↦ by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rcases Int.isUnit_eq_one_or hU with hx | hx <;> rw [hx] <;> simp)
    (fun {S Y} hS hY hdiag ↦ det_add_two_mul_zmod_four hS hY hdiag)
    hB hP

private lemma add_four_single_step_of_congr_pert {C : Type*}
    (f : Matrix (Fin n) (Fin n) ℤ → C)
    (hcongr : ∀ {S U : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → IsUnit U.det → f (U * S * Uᵀ) = f S)
    (hpert : ∀ {S Y : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → Yᵀ = Y → (∀ i, Y i i = 0) → f (S + (2 : ℤ) • Y) = f S)
    {i k : Fin n} (hik : i ≠ k) {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) :
    f (S + (4 : ℤ) • Matrix.single i i (1 : ℤ)) = f S := by
  let Up : Matrix (Fin n) (Fin n) ℤ := 1 + Matrix.single i k 1
  let Um : Matrix (Fin n) (Fin n) ℤ := 1 - Matrix.single i k 1
  let E : Matrix (Fin n) (Fin n) ℤ := Matrix.single i k 1 + Matrix.single k i 1
  have hsq : Matrix.single i k (1 : ℤ) * Matrix.single i k (1 : ℤ) = 0 :=
    Matrix.single_mul_single_of_ne 1 i k i hik.symm 1
  have hUmUp : Um * Up = 1 := by
    change (1 - Matrix.single i k (1 : ℤ)) * (1 + Matrix.single i k (1 : ℤ)) = 1
    rw [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
      Matrix.one_mul, hsq, sub_zero]
    abel
  have hUm_unit : IsUnit Um.det := by
    have hdet := congrArg Matrix.det hUmUp
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨Up.det, hdet⟩
  have hUp_unit : IsUnit Up.det := by
    have hdet := congrArg Matrix.det hUmUp
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨Um.det, hdet⟩
  have hE_symm : Eᵀ = E := by
    dsimp only [E]
    rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]
  have hE_diag : ∀ a, E a a = 0 := fun a ↦ by
    simp only [E, Matrix.add_apply, Matrix.single_apply]
    by_cases hai : a = i <;> by_cases hak : a = k
    · exact absurd (hai.symm.trans hak) hik
    · simp [hai, Ne.symm hik]
    · simp [hak, hik]
    · simp [Ne.symm hai, Ne.symm hak]
  have hUmE : Um * E * Umᵀ = E - (2 : ℤ) • Matrix.single i i 1 := by
    have h1 : Um * Matrix.single i k (1 : ℤ) = Matrix.single i k 1 := by
      change (1 - Matrix.single i k (1 : ℤ)) * Matrix.single i k (1 : ℤ) = Matrix.single i k 1
      rw [Matrix.sub_mul, Matrix.one_mul, hsq, sub_zero]
    have h2 : Um * Matrix.single k i (1 : ℤ) = Matrix.single k i 1 - Matrix.single i i 1 := by
      change (1 - Matrix.single i k (1 : ℤ)) * Matrix.single k i (1 : ℤ) =
        Matrix.single k i 1 - Matrix.single i i 1
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.single_mul_single_same, mul_one]
    have h3 : Matrix.single i k (1 : ℤ) * Umᵀ = Matrix.single i k 1 - Matrix.single i i 1 := by
      have h2t := congrArg Matrix.transpose h2
      rw [Matrix.transpose_mul, Matrix.transpose_single] at h2t
      have h2rhs : (Matrix.single k i (1 : ℤ) - Matrix.single i i 1)ᵀ =
          Matrix.single i k 1 - Matrix.single i i 1 := by
        rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
      exact h2t.trans h2rhs
    have h4 : (Matrix.single k i (1 : ℤ) - Matrix.single i i 1) * Umᵀ =
        Matrix.single k i 1 - Matrix.single i i 1 := by
      rw [Matrix.sub_mul]
      have ha : Matrix.single k i (1 : ℤ) * Umᵀ = Matrix.single k i 1 := by
        have h1t := congrArg Matrix.transpose h1
        rw [Matrix.transpose_mul, Matrix.transpose_single] at h1t
        exact h1t
      have hb : Matrix.single i i (1 : ℤ) * Umᵀ = Matrix.single i i 1 := by
        have hUmT : Umᵀ = 1 - Matrix.single k i (1 : ℤ) := by
          dsimp only [Um]
          rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_single]
        rw [hUmT, Matrix.mul_sub, Matrix.mul_one,
          Matrix.single_mul_single_of_ne 1 i i k hik 1, sub_zero]
      rw [ha, hb]
    calc Um * E * Umᵀ
        = (Um * Matrix.single i k 1 + Um * Matrix.single k i 1) * Umᵀ := by
          simp only [E, Matrix.mul_add]
      _ = Matrix.single i k 1 * Umᵀ + (Matrix.single k i 1 - Matrix.single i i 1) * Umᵀ := by
          rw [h1, h2, Matrix.add_mul]
      _ = (Matrix.single i k 1 - Matrix.single i i 1) +
            (Matrix.single k i 1 - Matrix.single i i 1) := by rw [h3, h4]
      _ = E - (2 : ℤ) • Matrix.single i i 1 := by
          ext a b; simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.single_apply, smul_eq_mul]; ring
  let S1 := Up * S * Upᵀ + (2 : ℤ) • (-E)
  have hUpS_symm : (Up * S * Upᵀ)ᵀ = Up * S * Upᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
      Matrix.mul_assoc]
  have hS1_symm : S1ᵀ = S1 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_neg, hUpS_symm, hE_symm]
  have hS2_symm : (Um * S1 * Umᵀ)ᵀ = Um * S1 * Umᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS1_symm,
      Matrix.mul_assoc]
  have hS2_eq : Um * S1 * Umᵀ + (2 : ℤ) • E = S + (4 : ℤ) • Matrix.single i i 1 := by
    calc Um * (Up * S * Upᵀ + (2 : ℤ) • (-E)) * Umᵀ + (2 : ℤ) • E
        = (Um * Up) * S * (Um * Up)ᵀ - (2 : ℤ) • (Um * E * Umᵀ) + (2 : ℤ) • E := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]
          abel
      _ = S - (2 : ℤ) • (E - (2 : ℤ) • Matrix.single i i 1) + (2 : ℤ) • E := by
          rw [hUmUp, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hUmE]
      _ = S + (4 : ℤ) • Matrix.single i i 1 := by
          ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
  rw [← hS2_eq, hpert hS2_symm hE_symm hE_diag, hcongr hS1_symm hUm_unit,
    hpert hUpS_symm (by simp [hE_symm]) (fun a ↦ by simp [hE_diag a]), hcongr hS hUp_unit]

private lemma add_four_mul_single_of_congr_pert {C : Type*}
    (f : Matrix (Fin n) (Fin n) ℤ → C)
    (hcongr : ∀ {S U : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → IsUnit U.det → f (U * S * Uᵀ) = f S)
    (hpert : ∀ {S Y : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → Yᵀ = Y → (∀ i, Y i i = 0) → f (S + (2 : ℤ) • Y) = f S)
    {i k : Fin n} (hik : i ≠ k) :
    ∀ (m : ℤ) (S : Matrix (Fin n) (Fin n) ℤ), Sᵀ = S →
      f (S + (4 * m) • Matrix.single i i (1 : ℤ)) = f S := by
  have hsingle_symm : (Matrix.single i i (1 : ℤ))ᵀ = Matrix.single i i 1 :=
    Matrix.transpose_single i i 1
  have hnat : ∀ (c : ℕ) (S : Matrix (Fin n) (Fin n) ℤ), Sᵀ = S →
      f (S + (4 * (c : ℤ)) • Matrix.single i i (1 : ℤ)) = f S := by
    intro c
    induction c with
    | zero => intro S _; simp
    | succ c ih =>
      intro S hS
      have hS' : (S + (4 * (c : ℤ)) • Matrix.single i i (1 : ℤ))ᵀ =
          S + (4 * (c : ℤ)) • Matrix.single i i 1 := by
        rw [Matrix.transpose_add, Matrix.transpose_smul, hS, hsingle_symm]
      rw [show S + (4 * ((c + 1 : ℕ) : ℤ)) • Matrix.single i i (1 : ℤ) =
          (S + (4 * (c : ℤ)) • Matrix.single i i 1) + (4 : ℤ) • Matrix.single i i 1 by
        ext a b; push_cast
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        split_ifs <;> ring]
      rw [add_four_single_step_of_congr_pert f hcongr hpert hik hS', ih S hS]
  intro m S hS
  rcases Int.eq_nat_or_neg m with ⟨c, rfl | rfl⟩
  · exact hnat c S hS
  · have hS' : (S + (4 * -(c : ℤ)) • Matrix.single i i (1 : ℤ))ᵀ =
        S + (4 * -(c : ℤ)) • Matrix.single i i 1 := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, hS, hsingle_symm]
    have hback := hnat c (S + (4 * -(c : ℤ)) • Matrix.single i i 1) hS'
    have hid : (S + (4 * -(c : ℤ)) • Matrix.single i i (1 : ℤ)) +
        (4 * (c : ℤ)) • Matrix.single i i 1 = S := by
      ext a b; simp
    rw [hid] at hback
    exact hback.symm

private lemma add_two_even_diag_of_congr_pert {C : Type*}
    (f : Matrix (Fin n) (Fin n) ℤ → C)
    (hcongr : ∀ {S U : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → IsUnit U.det → f (U * S * Uᵀ) = f S)
    (hpert : ∀ {S Y : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → Yᵀ = Y → (∀ i, Y i i = 0) → f (S + (2 : ℤ) • Y) = f S)
    (hn : 2 ≤ n) {S T : Matrix (Fin n) (Fin n) ℤ}
    (hS : Sᵀ = S) (hT : Tᵀ = T) (hTdiag : ∀ i, (2 : ℤ) ∣ T i i) :
    f (S + (2 : ℤ) • T) = f S := by
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun i ↦ T i i / 2
  let Y : Matrix (Fin n) (Fin n) ℤ := T - (2 : ℤ) • D
  have hD_symm : Dᵀ = D := Matrix.diagonal_transpose _
  have hY_symm : Yᵀ = Y := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hT, hD_symm]
  have hY_diag : ∀ i, Y i i = 0 := fun i ↦ by
    obtain ⟨m, hm⟩ := hTdiag i
    simp only [Y, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, ite_true,
      smul_eq_mul, hm]
    rw [Int.mul_ediv_cancel_left m (by decide)]
    ring
  have hsplit : S + (2 : ℤ) • T =
      (S + ∑ i : Fin n, (4 * (T i i / 2)) • Matrix.single i i (1 : ℤ)) + (2 : ℤ) • Y := by
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.single_apply,
      Y, D, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro l _ hla
        simp [hla]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · have hzero : ∑ i : Fin n, (4 * (T i i / 2)) * (if i = a ∧ i = b then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
        simp [hnot]
      rw [hzero, ite_eq_right hab, mul_zero, sub_zero]
      ring
  have hSD_symm : (S + ∑ i : Fin n, (4 * (T i i / 2)) • Matrix.single i i (1 : ℤ))ᵀ =
      S + ∑ i : Fin n, (4 * (T i i / 2)) • Matrix.single i i 1 := by
    ext a b
    have hSab : S b a = S a b := congrFun (congrFun hS a) b
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, hSab]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [hca, hcb]
  rw [hsplit, hpert hSD_symm hY_symm hY_diag]
  have hdiag_step : ∀ (s : Finset (Fin n)) (R : Matrix (Fin n) (Fin n) ℤ), Rᵀ = R →
      f (R + ∑ i ∈ s, (4 * (T i i / 2)) • Matrix.single i i (1 : ℤ)) = f R := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro R _; simp
    | @insert a s has ih =>
      intro R hR
      rw [Finset.sum_insert has]
      have hik : ∃ k : Fin n, a ≠ k := by
        rcases eq_or_ne a ⟨0, by omega⟩ with rfl | hne
        · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, hne⟩
      obtain ⟨k, hik⟩ := hik
      have hRa_symm : (R + (4 * (T a a / 2)) • Matrix.single a a (1 : ℤ))ᵀ =
          R + (4 * (T a a / 2)) • Matrix.single a a 1 := by
        rw [Matrix.transpose_add, Matrix.transpose_smul, hR, Matrix.transpose_single]
      rw [show R + ((4 * (T a a / 2)) • Matrix.single a a (1 : ℤ) +
          ∑ i ∈ s, (4 * (T i i / 2)) • Matrix.single i i 1) =
          (R + (4 * (T a a / 2)) • Matrix.single a a 1) +
            ∑ i ∈ s, (4 * (T i i / 2)) • Matrix.single i i 1 by abel]
      rw [ih _ hRa_symm, add_four_mul_single_of_congr_pert f hcongr hpert hik (T a a / 2) R hR]
  exact hdiag_step Finset.univ S hS

/-- Section 2.3 Remark: any congruence-invariant function `f` on symmetric integer matrices that is
invariant under `R ↦ R + 2 • Y` (for symmetric zero-diagonal `Y`) yields a mutation invariant
`δ_f(B) := f (𝔖(B))` on skew-symmetric matrices. -/
theorem isMutationInvariant_of_symmetric_perturbation {C : Type*}
    (f : Matrix (Fin n) (Fin n) ℤ → C)
    (hcongr : ∀ {S U : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → IsUnit U.det → f (U * S * Uᵀ) = f S)
    (hpert : ∀ {S Y : Matrix (Fin n) (Fin n) ℤ},
      Sᵀ = S → Yᵀ = Y → (∀ i, Y i i = 0) → f (S + (2 : ℤ) • Y) = f S) :
    (∀ {B B' : Matrix (Fin n) (Fin n) ℤ}, Bᵀ = -B → MutationEquiv B B' →
      f (quasiCartanCompanion B') = f (quasiCartanCompanion B)) := by
  have hmut_step : ∀ {A : Matrix (Fin n) (Fin n) ℤ}, Aᵀ = -A → ∀ k : Fin n,
      f (quasiCartanCompanion (matrixMutate A k)) = f (quasiCartanCompanion A) := by
    intro A hA k
    by_cases hn : n ≤ 1
    · have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      have hAk : matrixMutate A k = A := by
        ext i j
        have hi : i = j := Subsingleton.elim i j
        subst hi
        have h1 : matrixMutate A k i i = 0 := by
          have := congrFun (congrFun (matrixMutate_transpose_eq_neg hA k) i) i
          simp only [transpose_apply, Matrix.neg_apply] at this; omega
        have h2 : A i i = 0 := by
          have := congrFun (congrFun hA i) i
          simp only [transpose_apply, Matrix.neg_apply] at this; omega
        rw [h1, h2]
      rw [hAk]
    · have hn2 : 2 ≤ n := by omega
      let M := replicatingMatrix A k
      let T := -(M * unipotentCompanion A * Mᵀ - unipotentCompanion (matrixMutate A k))
      have hskew' := matrixMutate_transpose_eq_neg hA k
      have hZ1 : (M * unipotentCompanion A * Mᵀ) - (M * unipotentCompanion A * Mᵀ)ᵀ =
          matrixMutate A k := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          ← Matrix.mul_assoc]
        calc M * unipotentCompanion A * Mᵀ - M * (unipotentCompanion A)ᵀ * Mᵀ
            = M * (unipotentCompanion A - (unipotentCompanion A)ᵀ) * Mᵀ := by
              simp only [Matrix.mul_sub, Matrix.sub_mul]
          _ = M * A * Mᵀ := by rw [sub_transpose_unipotentCompanion hA]
          _ = matrixMutate A k := rfl
      have hZ2 : unipotentCompanion (matrixMutate A k) -
          (unipotentCompanion (matrixMutate A k))ᵀ = matrixMutate A k :=
        sub_transpose_unipotentCompanion hskew'
      have hT_symm : Tᵀ = T := by
        rw [Matrix.transpose_neg, isSymm_sub_of_sub_transpose_eq hZ1 hZ2]
      have h2T : quasiCartanCompanion (matrixMutate A k) =
          M * quasiCartanCompanion A * Mᵀ + (2 : ℤ) • T := by
        ext i j
        simp only [T, quasiCartanCompanion_def, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          smul_eq_mul]
        have hMVT : (M * (unipotentCompanion A)ᵀ * Mᵀ) i j =
            (M * unipotentCompanion A * Mᵀ) j i := by
          have h := congrFun (congrFun (by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] :
            (M * unipotentCompanion A * Mᵀ)ᵀ = M * (unipotentCompanion A)ᵀ * Mᵀ) i) j
          exact h.symm
        have hV : (M * unipotentCompanion A * Mᵀ + M * (unipotentCompanion A)ᵀ * Mᵀ) i j =
            (M * (unipotentCompanion A + (unipotentCompanion A)ᵀ) * Mᵀ) i j := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        have hTsymm_ij := congrFun (congrFun hT_symm i) j
        simp only [Matrix.transpose_apply, T, Matrix.neg_apply, Matrix.sub_apply] at hTsymm_ij
        have hsymm_aux : (M * unipotentCompanion A * Mᵀ) j i -
            (unipotentCompanion (matrixMutate A k)) j i =
            (M * unipotentCompanion A * Mᵀ) i j -
              (unipotentCompanion (matrixMutate A k)) i j := by linarith
        calc (unipotentCompanion (matrixMutate A k) +
              (unipotentCompanion (matrixMutate A k))ᵀ) i j
            = (unipotentCompanion (matrixMutate A k)) i j +
                (unipotentCompanion (matrixMutate A k)) j i := by
              simp [Matrix.add_apply, Matrix.transpose_apply]
          _ = (M * unipotentCompanion A * Mᵀ) i j +
                (M * unipotentCompanion A * Mᵀ) j i -
                2 * ((M * unipotentCompanion A * Mᵀ) i j -
                  (unipotentCompanion (matrixMutate A k)) i j) := by linarith
          _ = (M * (unipotentCompanion A + (unipotentCompanion A)ᵀ) * Mᵀ) i j +
                2 * -((M * unipotentCompanion A * Mᵀ) i j -
                  (unipotentCompanion (matrixMutate A k)) i j) := by
              rw [← hV, Matrix.add_apply, hMVT]; ring
      have hTdiag : ∀ i : Fin n, (2 : ℤ) ∣ T i i := fun i ↦ by
        have hdiff := quasiCartanCompanion_mutated_diag_diff hA k i
        have h2Ti : (M * quasiCartanCompanion A * Mᵀ -
            quasiCartanCompanion (matrixMutate A k)) i i = -(2 * T i i) := by
          have := congrFun (congrFun h2T i) i
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
          simp only [Matrix.sub_apply]
          linarith
        rw [h2Ti] at hdiff
        obtain ⟨m, hm⟩ := two_dvd_quasiCartanCompanion_mutated_diag_half A k i
        rw [hm] at hdiff
        exact ⟨-m, by linarith⟩
      have hM_symm : (M * quasiCartanCompanion A * Mᵀ)ᵀ = M * quasiCartanCompanion A * Mᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          quasiCartanCompanion_transpose, Matrix.mul_assoc]
      have hAkk : A k k = 0 := by
        have h := congrFun (congrFun hA k) k
        simp only [transpose_apply, Matrix.neg_apply] at h; omega
      rw [h2T, add_two_even_diag_of_congr_pert f hcongr hpert hn2 hM_symm hT_symm hTdiag,
        hcongr (quasiCartanCompanion_transpose A) (isUnit_det_replicatingMatrix hAkk)]
  intro B B' hB hmut
  obtain ⟨B₀, hsteps, P, hP, rfl⟩ := hmut
  have hchain : ∀ {A : Matrix (Fin n) (Fin n) ℤ},
      Relation.ReflTransGen MutationEquivStep B A →
      Aᵀ = -A ∧ f (quasiCartanCompanion A) = f (quasiCartanCompanion B) := by
    intro A hrt
    induction hrt with
    | refl => exact ⟨hB, rfl⟩
    | @tail A C _ hstep ih =>
      obtain ⟨hA_skew, hf⟩ := ih
      cases hstep with
      | mutate k =>
        exact ⟨matrixMutate_transpose_eq_neg hA_skew k, (hmut_step hA_skew k).trans hf⟩
  obtain ⟨hB0_skew, hf0⟩ := hchain hsteps
  rw [f_eq_of_permCongr_of_congr_pert f hcongr hpert hB0_skew hP, hf0]

/-- One-step mutation invariance of `deltaInvariant` on skew-symmetric matrices. -/
theorem deltaInvariant_matrixMutate {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) (k : Fin n) :
    deltaInvariant (matrixMutate B k) = deltaInvariant B :=
  isMutationInvariant_of_symmetric_perturbation (fun S ↦ (S.det : ZMod 4))
    (fun {S U} _ hU ↦ by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rcases Int.isUnit_eq_one_or hU with hx | hx <;> rw [hx] <;> simp)
    (fun {S Y} hS hY hdiag ↦ det_add_two_mul_zmod_four hS hY hdiag)
    hB (MutationEquiv.mutate B k)

/-- The $\delta$-invariant is invariant under matrix mutation equivalence (`MutationEquiv`). -/
theorem deltaInvariant_eq_of_mutationEquiv {B B' : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (hmut : MutationEquiv B B') :
    deltaInvariant B' = deltaInvariant B :=
  isMutationInvariant_of_symmetric_perturbation (fun S ↦ (S.det : ZMod 4))
    (fun {S U} _ hU ↦ by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rcases Int.isUnit_eq_one_or hU with hx | hx <;> rw [hx] <;> simp)
    (fun {S Y} hS hY hdiag ↦ det_add_two_mul_zmod_four hS hY hdiag)
    hB hmut

/-- For `f(A) = tr(A) mod 2`, the resulting invariant `δ_f(B)` vanishes identically because
`𝔖(B)` has diagonal entries equal to `2`. -/
theorem deltaInvariant_of_tr_mod_two_eq_zero (B : Matrix (Fin n) (Fin n) ℤ) :
    ((quasiCartanCompanion B).trace : ZMod 2) = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, quasiCartanCompanion_apply_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat]
  change _ * (0 : ZMod 2) = 0
  rw [mul_zero]

/-- The multiset of invariant factors of the Smith normal form modulo `4` is not invariant under
adding `2 • Y` for zero-diagonal symmetric `Y`, even when restricted to symmetric matrices with
diagonal entries equal to `2`: `R = !![2, 2; 2, 2]` has invariant factors `{2, 0}` whereas
`R + 2 • !![0, 1; 1, 0] = !![2, 4; 4, 2]` has invariant factors `{2, 6} ≡ {2, 2} (mod 4)`. -/
theorem not_snf_mod_four_perturbation_invariant :
    ∃ (R Y : Matrix (Fin 2) (Fin 2) ℤ),
      Rᵀ = R ∧ (∀ i, R i i = 2) ∧ Yᵀ = Y ∧ (∀ i, Y i i = 0) ∧
      ∃ (d₁ d₂ : Fin 2 → ℤ),
        (∀ i, 0 ≤ d₁ i) ∧ (∀ i, 0 ≤ d₂ i) ∧
        (∀ ⦃i j : Fin 2⦄, i ≤ j → d₁ i ∣ d₁ j) ∧
        (∀ ⦃i j : Fin 2⦄, i ≤ j → d₂ i ∣ d₂ j) ∧
        (∃ L₁ Q₁ : GL (Fin 2) ℤ,
          (L₁ : Matrix (Fin 2) (Fin 2) ℤ) * R * Q₁ = Matrix.diagonal d₁) ∧
        (∃ L₂ Q₂ : GL (Fin 2) ℤ,
          (L₂ : Matrix (Fin 2) (Fin 2) ℤ) * (R + (2 : ℤ) • Y) * Q₂ = Matrix.diagonal d₂) ∧
        (Finset.univ.val.map fun i : Fin 2 ↦ (d₁ i : ZMod 4)) ≠
          (Finset.univ.val.map fun i : Fin 2 ↦ (d₂ i : ZMod 4)) := by
  let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 2
  let Y : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let d₁ : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 0
  let d₂ : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 6
  let L₁M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else if i = j then 1 else 0
  let Q₁M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
  let L₂M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then -1 else 0
  let Q₂M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -2 else if i = 1 ∧ j = 1 then 1 else 0
  have hL₁_unit : IsUnit L₁M.det := by
    have h : L₁M.det = 1 := by decide
    rw [h]; exact isUnit_one
  have hQ₁_unit : IsUnit Q₁M.det := by
    have h : Q₁M.det = 1 := by decide
    rw [h]; exact isUnit_one
  have hL₂_unit : IsUnit L₂M.det := by
    have h : L₂M.det = -1 := by decide
    rw [h]; exact isUnit_neg_one
  have hQ₂_unit : IsUnit Q₂M.det := by
    have h : Q₂M.det = 1 := by decide
    rw [h]; exact isUnit_one
  refine ⟨R, Y, by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i ↦ by fin_cases i <;> rfl,
    by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i ↦ by fin_cases i <;> rfl,
    d₁, d₂,
    fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact dvd_refl _
      · dsimp only [d₁]; decide
      · exact absurd hij (by decide)
      · exact dvd_refl _,
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact dvd_refl _
      · dsimp only [d₂]; decide
      · exact absurd hij (by decide)
      · exact dvd_refl _,
    ⟨Matrix.nonsingInvUnit L₁M hL₁_unit, Matrix.nonsingInvUnit Q₁M hQ₁_unit, by
      change L₁M * R * Q₁M = Matrix.diagonal d₁
      ext i j; dsimp only [L₁M, R, Q₁M, d₁]; fin_cases i <;> fin_cases j <;> decide⟩,
    ⟨Matrix.nonsingInvUnit L₂M hL₂_unit, Matrix.nonsingInvUnit Q₂M hQ₂_unit, by
      change L₂M * (R + (2 : ℤ) • Y) * Q₂M = Matrix.diagonal d₂
      ext i j; dsimp only [L₂M, R, Y, Q₂M, d₂]; fin_cases i <;> fin_cases j <;> decide⟩,
    ?_⟩
  intro h
  have hmem : (0 : ZMod 4) ∈ Finset.univ.val.map (fun i : Fin 2 ↦ (d₁ i : ZMod 4)) :=
    Multiset.mem_map.mpr ⟨(1 : Fin 2), Finset.mem_univ (1 : Fin 2), by dsimp only [d₁]; decide⟩
  rw [h, Multiset.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  fin_cases i
  · exact absurd hi (by dsimp only [d₂]; decide)
  · exact absurd hi (by dsimp only [d₂]; decide)

end InvarianceProofs

end Papers.arxiv_2311_03601
