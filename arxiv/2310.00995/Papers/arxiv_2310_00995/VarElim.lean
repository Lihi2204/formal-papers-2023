module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Valentin Promies, Erika
   Ábrahám, Paul Kobialka, "FMplex: A Novel Method for Solving Linear Real Arithmetic Problems",
   arXiv:2310.00995, https://arxiv.org/abs/2310.00995, DOI: https://doi.org/10.4204/EPTCS.390.2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00995.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# FMplex as a Variable Elimination Procedure

Formalizes Section 3 of *FMplex: A Novel Method for Solving Linear Real Arithmetic Problems*
(`arXiv:2310.00995`):

## Main results

- `restrictedProj_satisfies_iff`: an assignment `α` satisfies `P_{j,i}(A x ≤ b)` iff `α` can be
  updated at coordinate `j` to satisfy `A x ≤ b` with row `i` tight.
- `restricted_projection_union_lower`, `restricted_projection_union_upper`,
  `restricted_projection_unbounded`: **Lemma 2** (`lma:restricted-projection`, `main.tex:464-482`).
- `fmplex_elim_correct`: **Theorem 3** (`thm:correctness-elim`, `main.tex:497-501`).
- `fmpNegNewRows_le_fmpRowBound`, `fmpRowBound_le`, `fmplex_complexity_new_rows`,
  `fmplex_complexity_total_rows`: **Theorem 4** (`main.tex:522-531`).
- `projMatrix_rowsLinearIndependent`, `fmplex_projection_product_linearIndependent`,
  `fmplex_no_redundancy_by_construction`: **Theorem 5** (`main.tex:539-549`).
- `example1_case_c1_iff`, `example1_case_c2_iff`, `example1_satisfiable`: **Examples 1–2**
  (`main.tex:380-442,506-518`).
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-! ### Restricted Projection Semantics and Lemma 2 -/

/-- Exact characterization of satisfaction of `P_{j,i}(A x ≤ b)` (`main.tex`, Definition 3):
`α` satisfies `P_{j,i}(A x ≤ b)` iff there exists `r ∈ ℝ` such that `α[x_j ↦ r]` satisfies
`A x ≤ b` with row `i` tight (`a_i x = b_i`). -/
theorem restrictedProj_satisfies_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hi : A i j ≠ 0) (α : Fin n → ℝ) :
    SatisfiesReal (projMatrix A j i * A) (projMatrix A j i *ᵥ b) α ↔
      ∃ r : ℝ, SatisfiesReal A b (Function.update α j r) ∧
        evalMat A (Function.update α j r) i = evalRhs b i := by
  simp_rw [satisfiesReal_iff]
  constructor
  · intro h
    refine ⟨boundVal A b j i α, fun t => ?_, evalMat_update_boundVal hi α⟩
    by_cases hti : t = i
    · subst hti
      exact (evalMat_update_boundVal hi α).le
    · let k : Fin (m - 1) := projRowOfNe i t hti
      have hk : projParentRow i k = t := projParentRow_projRowOfNe i t hti
      have hrow := h k
      rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
      · have hlt' : A (projParentRow i k) j < 0 := hk.symm ▸ hlt
        have hb := (restrictedProj_row_le_iff_of_neg hi hlt' α).mp hrow
        rw [hk] at hb
        rw [evalMat_le_iff_boundVal_le hlt, boundVal_update_self, Function.update_self]
        exact hb
      · have heq' : A (projParentRow i k) j = 0 := hk.symm ▸ heq
        have hb := (restrictedProj_row_le_iff_of_zero heq' α).mp hrow
        rw [hk] at hb
        rwa [evalMat_update_of_eq_zero α heq]
      · have hgt' : 0 < A (projParentRow i k) j := hk.symm ▸ hgt
        have hb := (restrictedProj_row_le_iff_of_pos hi hgt' α).mp hrow
        rw [hk] at hb
        rw [evalMat_le_iff_le_boundVal hgt, boundVal_update_self, Function.update_self]
        exact hb
  · rintro ⟨r, hsat, htight⟩ k
    have hr : r = boundVal A b j i α := by
      have := (evalMat_eq_iff_eq_boundVal hi (Function.update α j r)).mp htight
      simpa using this
    subst hr
    set t := projParentRow i k
    have ht := hsat t
    rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
    · rw [restrictedProj_row_le_iff_of_neg hi hlt]
      rw [evalMat_le_iff_boundVal_le hlt, boundVal_update_self, Function.update_self] at ht
      exact ht
    · rw [restrictedProj_row_le_iff_of_zero heq]
      rwa [evalMat_update_of_eq_zero α heq] at ht
    · rw [restrictedProj_row_le_iff_of_pos hi hgt]
      rw [evalMat_le_iff_le_boundVal hgt, boundVal_update_self, Function.update_self] at ht
      exact ht

/-- Exact characterization of satisfaction of the unbounded projection `P_{j,⊥}(A x ≤ b)`:
when `I_j^-(A) = ∅` or `I_j^+(A) = ∅`, `α` satisfies `P_{j,⊥}(A x ≤ b)` iff `α` extends to a
solution of `A x ≤ b`. -/
theorem restrictedProjUnbounded_satisfies_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ} {j : Fin n}
    (hunb : ¬ ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty)) (α : Fin n → ℝ) :
    SatisfiesReal (projMatrixUnbounded A j * A) (projMatrixUnbounded A j *ᵥ b) α ↔
      ∃ r : ℝ, SatisfiesReal A b (Function.update α j r) := by
  simp_rw [satisfiesReal_iff]
  constructor
  · intro h
    have hzero : ∀ t : Fin m, A t j = 0 → evalMat A α t ≤ evalRhs b t := by
      intro t ht
      obtain ⟨k, hk⟩ := exists_unboundedParentRow_eq ht
      have := (restrictedProjUnbounded_row_le_iff k α).mp (h k)
      rwa [hk] at this
    by_cases hL : (lowerBounds A j).Nonempty
    · have hU : ¬ (upperBounds A j).Nonempty := fun hU => hunb ⟨hL, hU⟩
      obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image (lowerBounds A j)
        (fun l => boundVal A b j l α) hL
      refine ⟨boundVal A b j l₀ α, fun t => ?_⟩
      rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
      · rw [evalMat_le_iff_boundVal_le hlt, boundVal_update_self, Function.update_self]
        exact hmax t (mem_lowerBounds.mpr hlt)
      · rw [evalMat_update_of_eq_zero α heq]
        exact hzero t heq
      · exact (hU ⟨t, mem_upperBounds.mpr hgt⟩).elim
    · by_cases hU : (upperBounds A j).Nonempty
      · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image (upperBounds A j)
          (fun u => boundVal A b j u α) hU
        refine ⟨boundVal A b j u₀ α, fun t => ?_⟩
        rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
        · exact (hL ⟨t, mem_lowerBounds.mpr hlt⟩).elim
        · rw [evalMat_update_of_eq_zero α heq]
          exact hzero t heq
        · rw [evalMat_le_iff_le_boundVal hgt, boundVal_update_self, Function.update_self]
          exact hmin t (mem_upperBounds.mpr hgt)
      · refine ⟨0, fun t => ?_⟩
        rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
        · exact (hL ⟨t, mem_lowerBounds.mpr hlt⟩).elim
        · rw [evalMat_update_of_eq_zero α heq]
          exact hzero t heq
        · exact (hU ⟨t, mem_upperBounds.mpr hgt⟩).elim
  · rintro ⟨r, hsat⟩ k
    rw [restrictedProjUnbounded_row_le_iff]
    have h0 := unboundedParentRow_coeff_zero A j k
    have := hsat (unboundedParentRow A j k)
    rwa [evalMat_update_of_eq_zero α h0] at this

/-- Lower-bound existential equivalence for Lemma 2: when both `I_j^-(A)` and `I_j^+(A)` are
nonempty, `∃ r, α[x_j ↦ r] ⊨ A x ≤ b` iff `∃ i ∈ I_j^-(A), α ⊨ P_{j,i}(A x ≤ b)`. -/
theorem exists_update_satisfies_iff_lower {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} (hL : (lowerBounds A j).Nonempty) (α : Fin n → ℝ) :
    (∃ r : ℝ, SatisfiesReal A b (Function.update α j r)) ↔
      ∃ i ∈ lowerBounds A j,
        SatisfiesReal (projMatrix A j i * A) (projMatrix A j i *ᵥ b) α := by
  constructor
  · rintro ⟨r, hsat⟩
    have hsat' := satisfiesReal_iff.mp hsat
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (lowerBounds A j)
      (fun l => boundVal A b j l α) hL
    have hi₀_neg : A i₀ j < 0 := mem_lowerBounds.mp hi₀
    refine ⟨i₀, hi₀, (restrictedProj_satisfies_iff (ne_of_lt hi₀_neg) α).mpr ?_⟩
    refine ⟨boundVal A b j i₀ α, satisfiesReal_iff.mpr fun t => ?_,
      evalMat_update_boundVal (ne_of_lt hi₀_neg) α⟩
    have hi₀_le_r : boundVal A b j i₀ α ≤ r := by
      have := hsat' i₀
      rwa [evalMat_le_iff_boundVal_le hi₀_neg, boundVal_update_self, Function.update_self] at this
    rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
    · rw [evalMat_le_iff_boundVal_le hlt, boundVal_update_self, Function.update_self]
      exact hmax t (mem_lowerBounds.mpr hlt)
    · have := hsat' t
      rw [evalMat_update_of_eq_zero α heq] at this ⊢
      exact this
    · have ht_le : r ≤ boundVal A b j t α := by
        have := hsat' t
        rwa [evalMat_le_iff_le_boundVal hgt, boundVal_update_self, Function.update_self] at this
      rw [evalMat_le_iff_le_boundVal hgt, boundVal_update_self, Function.update_self]
      exact hi₀_le_r.trans ht_le
  · rintro ⟨i, hi, hproj⟩
    have hi_neg : A i j < 0 := mem_lowerBounds.mp hi
    obtain ⟨r, hsat, _⟩ := (restrictedProj_satisfies_iff (ne_of_lt hi_neg) α).mp hproj
    exact ⟨r, hsat⟩

/-- Upper-bound existential equivalence for Lemma 2: when `I_j^+(A)` is nonempty,
`∃ r, α[x_j ↦ r] ⊨ A x ≤ b` iff `∃ i ∈ I_j^+(A), α ⊨ P_{j,i}(A x ≤ b)`. -/
theorem exists_update_satisfies_iff_upper {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} (hU : (upperBounds A j).Nonempty) (α : Fin n → ℝ) :
    (∃ r : ℝ, SatisfiesReal A b (Function.update α j r)) ↔
      ∃ i ∈ upperBounds A j,
        SatisfiesReal (projMatrix A j i * A) (projMatrix A j i *ᵥ b) α := by
  constructor
  · rintro ⟨r, hsat⟩
    have hsat' := satisfiesReal_iff.mp hsat
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (upperBounds A j)
      (fun u => boundVal A b j u α) hU
    have hi₀_pos : 0 < A i₀ j := mem_upperBounds.mp hi₀
    refine ⟨i₀, hi₀, (restrictedProj_satisfies_iff (ne_of_gt hi₀_pos) α).mpr ?_⟩
    refine ⟨boundVal A b j i₀ α, satisfiesReal_iff.mpr fun t => ?_,
      evalMat_update_boundVal (ne_of_gt hi₀_pos) α⟩
    have hr_le_i₀ : r ≤ boundVal A b j i₀ α := by
      have := hsat' i₀
      rwa [evalMat_le_iff_le_boundVal hi₀_pos, boundVal_update_self, Function.update_self] at this
    rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
    · have ht_le : boundVal A b j t α ≤ r := by
        have := hsat' t
        rwa [evalMat_le_iff_boundVal_le hlt, boundVal_update_self, Function.update_self] at this
      rw [evalMat_le_iff_boundVal_le hlt, boundVal_update_self, Function.update_self]
      exact ht_le.trans hr_le_i₀
    · have := hsat' t
      rw [evalMat_update_of_eq_zero α heq] at this ⊢
      exact this
    · rw [evalMat_le_iff_le_boundVal hgt, boundVal_update_self, Function.update_self]
      exact hmin t (mem_upperBounds.mpr hgt)
  · rintro ⟨i, hi, hproj⟩
    have hi_pos : 0 < A i j := mem_upperBounds.mp hi
    obtain ⟨r, hsat, _⟩ := (restrictedProj_satisfies_iff (ne_of_gt hi_pos) α).mp hproj
    exact ⟨r, hsat⟩

/-- Helper relating `restrictAssign {k | k ≠ j} '' solSet` to existential updates on `x_j`. -/
private theorem mem_restrictAssign_solSet_iff {ι : Type*} {n : ℕ}
    (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) (j : Fin n) (β : { k : Fin n // k ≠ j } → ℝ) :
    β ∈ restrictAssign { k : Fin n | k ≠ j } '' solSet A b ↔
      ∃ r : ℝ, SatisfiesReal A b
        (Function.update (fun k => if h : k ≠ j then β ⟨k, h⟩ else 0) j r) := by
  let extβ : Fin n → ℝ := fun k => if h : k ≠ j then β ⟨k, h⟩ else 0
  constructor
  · rintro ⟨α, hα, hres⟩
    refine ⟨α j, ?_⟩
    have heq : Function.update extβ j (α j) = α := by
      funext k
      by_cases hkj : k = j
      · subst hkj
        simp
      · simp only [Function.update_of_ne hkj, extβ, dite_eq_left hkj]
        simpa [restrictAssign_apply] using (congr_fun hres ⟨k, hkj⟩).symm
    rw [heq]
    exact mem_solSet_iff.mp hα
  · rintro ⟨r, hsat⟩
    refine ⟨Function.update extβ j r, mem_solSet_iff.mpr hsat, ?_⟩
    funext ⟨k, hkj⟩
    have hkj' : k ≠ j := hkj
    simp only [restrictAssign_apply, Function.update_of_ne hkj', extβ, dite_eq_left hkj']

/-- Helper: if column `j` of `M` is zero, then `β ∈ restrictAssign '' solSet M c` iff the
zero-padded extension of `β` satisfies `M x ≤ c`. -/
private theorem mem_restrictAssign_solSet_of_col_zero {ι : Type*} {n : ℕ}
    {M : Matrix ι (Fin n) ℚ} {c : ι → ℚ} {j : Fin n} (hcol : ∀ r, M r j = 0)
    (β : { k : Fin n // k ≠ j } → ℝ) :
    β ∈ restrictAssign { k : Fin n | k ≠ j } '' solSet M c ↔
      SatisfiesReal M c (fun k => if h : k ≠ j then β ⟨k, h⟩ else 0) := by
  rw [mem_restrictAssign_solSet_iff]
  simp_rw [satisfiesReal_iff]
  constructor
  · rintro ⟨r, hsat⟩ row
    have := hsat row
    rwa [evalMat_update_of_eq_zero _ (hcol row)] at this
  · intro hsat
    refine ⟨0, fun row => ?_⟩
    rw [evalMat_update_of_eq_zero _ (hcol row)]
    exact hsat row

/-- **Lemma 2 (lower-bound case)** (`lma:restricted-projection`, `main.tex:464-470`):
When `I_j^-(A) ≠ ∅` (in particular when both `I_j^-(A)` and `I_j^+(A)` are nonempty), projecting
`sol(A x ≤ b)` onto `X \ {x_j}` equals the union of the restricted projections over
`i ∈ I_j^-(A)`. -/
theorem restricted_projection_union_lower {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Fin n)
    (hL : (lowerBounds A j).Nonempty) :
    restrictAssign { k : Fin n | k ≠ j } '' solSet A b =
      ⋃ i ∈ lowerBounds A j,
        restrictAssign { k : Fin n | k ≠ j } ''
          solSet (restrictedProj A b j i).mat (restrictedProj A b j i).rhs := by
  ext β
  rw [mem_restrictAssign_solSet_iff, Set.mem_iUnion₂]
  simp_rw [exists_prop]
  rw [exists_update_satisfies_iff_lower hL]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have hne : A i j ≠ 0 := ne_of_lt (mem_lowerBounds.mp hi)
  rw [solSet_restrictedProj]
  exact (mem_restrictAssign_solSet_of_col_zero (projMatrix_mul_col_self hne) β).symm

/-- **Lemma 2 (upper-bound case)** (`lma:restricted-projection`, `main.tex:464-470`):
When `I_j^+(A) ≠ ∅` (in particular when both `I_j^-(A)` and `I_j^+(A)` are nonempty), projecting
`sol(A x ≤ b)` onto `X \ {x_j}` equals the union of the restricted projections over
`i ∈ I_j^+(A)`. -/
theorem restricted_projection_union_upper {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Fin n)
    (hU : (upperBounds A j).Nonempty) :
    restrictAssign { k : Fin n | k ≠ j } '' solSet A b =
      ⋃ i ∈ upperBounds A j,
        restrictAssign { k : Fin n | k ≠ j } ''
          solSet (restrictedProj A b j i).mat (restrictedProj A b j i).rhs := by
  ext β
  rw [mem_restrictAssign_solSet_iff, Set.mem_iUnion₂]
  simp_rw [exists_prop]
  rw [exists_update_satisfies_iff_upper hU]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have hne : A i j ≠ 0 := ne_of_gt (mem_upperBounds.mp hi)
  rw [solSet_restrictedProj]
  exact (mem_restrictAssign_solSet_of_col_zero (projMatrix_mul_col_self hne) β).symm

/-- **Lemma 2 (unbounded case)** (`lma:restricted-projection`, `main.tex:470`):
When `I_j^-(A) = ∅` or `I_j^+(A) = ∅`, projecting `sol(A x ≤ b)` onto `X \ {x_j}` equals the
solution set of `P_{j,⊥}(A x ≤ b)`. -/
theorem restricted_projection_unbounded {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (j : Fin n)
    (hunb : ¬ ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty)) :
    restrictAssign { k : Fin n | k ≠ j } '' solSet A b =
      restrictAssign { k : Fin n | k ≠ j } ''
        solSet (restrictedProjUnbounded A b j).mat (restrictedProjUnbounded A b j).rhs := by
  ext β
  rw [mem_restrictAssign_solSet_iff, solSet_restrictedProjUnbounded]
  rw [mem_restrictAssign_solSet_of_col_zero (projMatrixUnbounded_mul_col_self A j) β]
  exact (restrictedProjUnbounded_satisfies_iff hunb _).symm

/-- **Theorem 3 (Correctness of FMplex Variable Elimination)** (`thm:correctness-elim`,
`main.tex:497-501`):
`∃ x_j, A x ≤ b` is logically equivalent to both `⋁_{S ∈ FMP⁺_j(A x ≤ b)} S` and
`⋁_{S ∈ FMP⁻_j(A x ≤ b)} S`. -/
theorem fmplex_elim_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (α : Fin n → ℝ) :
    ((∃ r : ℝ, SatisfiesReal A b (Function.update α j r)) ↔
      ∃ S ∈ fmpElimPos A b j, SatisfiesReal S.mat S.rhs α) ∧
    ((∃ r : ℝ, SatisfiesReal A b (Function.update α j r)) ↔
      ∃ S ∈ fmpElimNeg A b j, SatisfiesReal S.mat S.rhs α) := by
  by_cases hLU : (lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty
  · constructor
    · rw [exists_update_satisfies_iff_upper hLU.2 α]
      simp_rw [mem_fmpElimPos_of_bounded hLU]
      constructor
      · rintro ⟨i, hi, hsat⟩
        exact ⟨restrictedProj A b j i, ⟨i, hi, rfl⟩, hsat⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hsat⟩
        exact ⟨i, hi, hsat⟩
    · rw [exists_update_satisfies_iff_lower hLU.1 α]
      simp_rw [mem_fmpElimNeg_of_bounded hLU]
      constructor
      · rintro ⟨i, hi, hsat⟩
        exact ⟨restrictedProj A b j i, ⟨i, hi, rfl⟩, hsat⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hsat⟩
        exact ⟨i, hi, hsat⟩
  · constructor
    · rw [← restrictedProjUnbounded_satisfies_iff hLU α]
      simp_rw [mem_fmpElimPos_of_unbounded hLU]
      constructor
      · intro hsat
        exact ⟨restrictedProjUnbounded A b j, rfl, hsat⟩
      · rintro ⟨_, rfl, hsat⟩
        exact hsat
    · rw [← restrictedProjUnbounded_satisfies_iff hLU α]
      simp_rw [mem_fmpElimNeg_of_unbounded hLU]
      constructor
      · intro hsat
        exact ⟨restrictedProjUnbounded A b j, rfl, hsat⟩
      · rintro ⟨_, rfl, hsat⟩
        exact hsat

/-! ### Theorem 4: Complexity of `FMP⁻` (`main.tex:522-531`) -/

/-- Exact number of newly constructed rows when iteratively eliminating the variable list `vars`
from `S` using `FMP⁻` (`main.tex:520-531`). In the unbounded case `P_{j,⊥}` retains existing
rows and constructs `0` new rows. -/
def fmpNegNewRows {n : ℕ} (S : LinSys n) : List (Fin n) → ℕ
  | [] => 0
  | j :: rest =>
    if (lowerBounds S.mat j).Nonempty ∧ (upperBounds S.mat j).Nonempty then
      ∑ i ∈ lowerBounds S.mat j,
        ((S.rows - 1) + fmpNegNewRows (restrictedProj S.mat S.rhs j i) rest)
    else
      fmpNegNewRows (restrictedProjUnbounded S.mat S.rhs j) rest

/-- Total number of rows (including retained rows in unbounded steps) across all sub-problems
constructed when iteratively eliminating `vars` from `S` using `FMP⁻`. -/
def fmpNegTotalRows {n : ℕ} (S : LinSys n) : List (Fin n) → ℕ
  | [] => 0
  | j :: rest =>
    if (lowerBounds S.mat j).Nonempty ∧ (upperBounds S.mat j).Nonempty then
      ∑ i ∈ lowerBounds S.mat j,
        ((S.rows - 1) + fmpNegTotalRows (restrictedProj S.mat S.rhs j i) rest)
    else
      (noBounds S.mat j).card + fmpNegTotalRows (restrictedProjUnbounded S.mat S.rhs j) rest

/-- The closed-form upper bound `∑_{i=1}^{min(k,m)} (m - i) · ∏_{j=1}^i (m - j)` appearing in the
proof of Theorem 4 (`main.tex:530`). -/
def fmpRowBound (m k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (min k m), (m - i) * ∏ j ∈ Finset.Icc 1 i, (m - j)

/-- `fmpRowBound` is monotone in `k`. -/
private theorem fmpRowBound_mono_right (m : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    fmpRowBound m k₁ ≤ fmpRowBound m k₂ := by
  unfold fmpRowBound
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (min_le_min_right m h))

/-- `fmpRowBound` is monotone in `m`. -/
private theorem fmpRowBound_mono_left {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : ℕ) :
    fmpRowBound m₁ k ≤ fmpRowBound m₂ k := by
  unfold fmpRowBound
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (min_le_min_left k h)))
  exact Nat.mul_le_mul (Nat.sub_le_sub_right h i)
    (Finset.prod_le_prod fun j _ => Nat.sub_le_sub_right h j)

/-- Recurrence identity for `fmpRowBound` (`main.tex:528-530`):
`fmpRowBound (m + 1) (k + 1) = m * (m + fmpRowBound m k)`. -/
theorem fmpRowBound_succ_succ (m k : ℕ) :
    fmpRowBound (m + 1) (k + 1) = m * (m + fmpRowBound m k) := by
  unfold fmpRowBound
  have hmin : min (k + 1) (m + 1) = min k m + 1 := by omega
  rw [hmin]
  have hsplit : Finset.Icc 1 (min k m + 1) =
      insert 1 ((Finset.Icc 1 (min k m)).map ⟨(· + 1), Nat.succ_injective⟩) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx : x = 1
      · exact Or.inl hx
      · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hnotmem : (1 : ℕ) ∉ (Finset.Icc 1 (min k m)).map ⟨(· + 1), Nat.succ_injective⟩ := by
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro y hy
    omega
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.Icc_self, Finset.prod_singleton,
    Nat.add_sub_cancel, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprod : ∏ j ∈ Finset.Icc 1 (i + 1), (m + 1 - j) =
      m * ∏ j ∈ Finset.Icc 1 i, (m - j) := by
    have hpsplit : Finset.Icc 1 (i + 1) =
        insert 1 ((Finset.Icc 1 i).map ⟨(· + 1), Nat.succ_injective⟩) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hx : x = 1
        · exact Or.inl hx
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hpnotmem : (1 : ℕ) ∉ (Finset.Icc 1 i).map ⟨(· + 1), Nat.succ_injective⟩ := by
      simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro y hy
      omega
    rw [hpsplit, Finset.prod_insert hpnotmem, Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    omega
  have hsub : m + 1 - (i + 1) = m - i := by omega
  rw [hsub, hprod]
  ring

/-- Exact combinatorial upper bound in Theorem 4 (`main.tex:528-530`):
the number of newly constructed rows is bounded by `fmpRowBound S.rows vars.length`. -/
theorem fmpNegNewRows_le_fmpRowBound {n : ℕ} (vars : List (Fin n)) (S : LinSys n) :
    fmpNegNewRows S vars ≤ fmpRowBound S.rows vars.length := by
  induction vars generalizing S with
  | nil => simp [fmpNegNewRows]
  | cons j rest ih =>
    simp only [fmpNegNewRows, List.length_cons]
    split_ifs with hLU
    · have hcard : (lowerBounds S.mat j).card ≤ S.rows - 1 := by
        obtain ⟨u, hu⟩ := hLU.2
        have hdisj : Disjoint (lowerBounds S.mat j) {u} := by
          rw [Finset.disjoint_singleton_right, mem_lowerBounds]
          exact not_lt.mpr (mem_upperBounds.mp hu).le
        have hle := Finset.card_le_univ (lowerBounds S.mat j ∪ {u})
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Fintype.card_fin] at hle
        omega
      have hm_pos : 1 ≤ S.rows := by
        obtain ⟨l, _⟩ := hLU.1
        exact Nat.pos_of_ne_zero fun h0 => (h0 ▸ l).elim0
      have hterm : ∀ i ∈ lowerBounds S.mat j,
          (S.rows - 1) + fmpNegNewRows (restrictedProj S.mat S.rhs j i) rest ≤
            (S.rows - 1) + fmpRowBound (S.rows - 1) rest.length := fun i _ =>
        Nat.add_le_add_left (ih (restrictedProj S.mat S.rhs j i)) _
      calc ∑ i ∈ lowerBounds S.mat j,
              ((S.rows - 1) + fmpNegNewRows (restrictedProj S.mat S.rhs j i) rest)
          ≤ ∑ _i ∈ lowerBounds S.mat j,
              ((S.rows - 1) + fmpRowBound (S.rows - 1) rest.length) :=
            Finset.sum_le_sum hterm
        _ = (lowerBounds S.mat j).card * ((S.rows - 1) + fmpRowBound (S.rows - 1) rest.length) :=
            Finset.sum_const_nat fun _ _ => rfl
        _ ≤ (S.rows - 1) * ((S.rows - 1) + fmpRowBound (S.rows - 1) rest.length) :=
            Nat.mul_le_mul_right _ hcard
        _ = fmpRowBound ((S.rows - 1) + 1) (rest.length + 1) :=
            (fmpRowBound_succ_succ (S.rows - 1) rest.length).symm
        _ = fmpRowBound S.rows (rest.length + 1) := by
            rw [Nat.sub_add_cancel hm_pos]
    · have hle_rows : (restrictedProjUnbounded S.mat S.rhs j).rows ≤ S.rows := by
        simpa using (Finset.card_le_univ (noBounds S.mat j))
      calc fmpNegNewRows (restrictedProjUnbounded S.mat S.rhs j) rest
          ≤ fmpRowBound (restrictedProjUnbounded S.mat S.rhs j).rows rest.length := ih _
        _ ≤ fmpRowBound S.rows rest.length := fmpRowBound_mono_left hle_rows _
        _ ≤ fmpRowBound S.rows (rest.length + 1) := fmpRowBound_mono_right _ (Nat.le_succ _)

/-- Elementary bound `fmpRowBound m k ≤ k * m ^ (k + 1)` (`main.tex:530`). -/
theorem fmpRowBound_le (m k : ℕ) :
    fmpRowBound m k ≤ k * m ^ (k + 1) := by
  unfold fmpRowBound
  have hterm : ∀ i ∈ Finset.Icc 1 (min k m),
      (m - i) * ∏ j ∈ Finset.Icc 1 i, (m - j) ≤ m ^ (k + 1) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2.trans (min_le_left k m)
    have hprod : ∏ j ∈ Finset.Icc 1 i, (m - j) ≤ m ^ i := by
      calc ∏ j ∈ Finset.Icc 1 i, (m - j)
          ≤ ∏ _j ∈ Finset.Icc 1 i, m :=
            Finset.prod_le_prod fun j _ => Nat.sub_le m j
        _ = m ^ (Finset.Icc 1 i).card := Finset.prod_const m
        _ = m ^ i := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hm1 : 1 ≤ m := by
      have him : i ≤ m := (Finset.mem_Icc.mp hi).2.trans (min_le_right k m)
      omega
    calc (m - i) * ∏ j ∈ Finset.Icc 1 i, (m - j)
        ≤ m * m ^ i := Nat.mul_le_mul (Nat.sub_le m i) hprod
      _ = m ^ (i + 1) := by rw [pow_succ']
      _ ≤ m ^ (k + 1) := Nat.pow_le_pow_right hm1 (Nat.add_le_add_right hik 1)
  calc ∑ i ∈ Finset.Icc 1 (min k m), (m - i) * ∏ j ∈ Finset.Icc 1 i, (m - j)
      ≤ ∑ _i ∈ Finset.Icc 1 (min k m), m ^ (k + 1) := Finset.sum_le_sum hterm
    _ = (Finset.Icc 1 (min k m)).card * m ^ (k + 1) := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ k * m ^ (k + 1) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.card_Icc]
        omega

/-- **Theorem 4 (Complexity of `FMP⁻`, new rows)** (`main.tex:522-531`):
Eliminating any list of `k` variables from `S` constructs at most `k · m^{k+1}` new rows
(in particular `≤ n · m^{n+1}` when eliminating all `n` variables). -/
theorem fmplex_complexity_new_rows {n : ℕ} (S : LinSys n) (vars : List (Fin n)) :
    fmpNegNewRows S vars ≤ vars.length * S.rows ^ (vars.length + 1) :=
  (fmpNegNewRows_le_fmpRowBound vars S).trans (fmpRowBound_le S.rows vars.length)

/-- **Theorem 4 (Complexity of `FMP⁻`, total rows including retained rows)**:
Even counting retained rows in unbounded steps, the total number of rows constructed across all
sub-problems when eliminating `k` variables is at most `k · m^{k+1}`. -/
theorem fmplex_complexity_total_rows {n : ℕ} (vars : List (Fin n)) (S : LinSys n) :
    fmpNegTotalRows S vars ≤ vars.length * S.rows ^ (vars.length + 1) := by
  induction vars generalizing S with
  | nil => simp [fmpNegTotalRows]
  | cons j rest ih =>
    simp only [fmpNegTotalRows, List.length_cons]
    split_ifs with hLU
    · have hcard : (lowerBounds S.mat j).card ≤ S.rows - 1 := by
        obtain ⟨u, hu⟩ := hLU.2
        have hdisj : Disjoint (lowerBounds S.mat j) {u} := by
          rw [Finset.disjoint_singleton_right, mem_lowerBounds]
          exact not_lt.mpr (mem_upperBounds.mp hu).le
        have hle := Finset.card_le_univ (lowerBounds S.mat j ∪ {u})
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Fintype.card_fin] at hle
        omega
      have hm_pos : 1 ≤ S.rows := by
        obtain ⟨l, _⟩ := hLU.1
        exact Nat.pos_of_ne_zero fun h0 => (h0 ▸ l).elim0
      have hterm : ∀ i ∈ lowerBounds S.mat j,
          (S.rows - 1) + fmpNegTotalRows (restrictedProj S.mat S.rhs j i) rest ≤
            (S.rows - 1) + rest.length * (S.rows - 1) ^ (rest.length + 1) := fun i _ =>
        Nat.add_le_add_left (ih (restrictedProj S.mat S.rhs j i)) _
      have hsub_le : S.rows - 1 ≤ S.rows := Nat.sub_le S.rows 1
      have hpow1 : (S.rows - 1) * (S.rows - 1) ≤ S.rows ^ (rest.length + 2) := by
        calc (S.rows - 1) * (S.rows - 1)
            ≤ S.rows * S.rows := Nat.mul_le_mul hsub_le hsub_le
          _ = S.rows ^ 2 := (sq S.rows).symm
          _ ≤ S.rows ^ (rest.length + 2) := Nat.pow_le_pow_right hm_pos (by omega)
      have hpow2 : (S.rows - 1) * (rest.length * (S.rows - 1) ^ (rest.length + 1)) ≤
          rest.length * S.rows ^ (rest.length + 2) := by
        calc (S.rows - 1) * (rest.length * (S.rows - 1) ^ (rest.length + 1))
            = rest.length * ((S.rows - 1) * (S.rows - 1) ^ (rest.length + 1)) := by ring
          _ = rest.length * (S.rows - 1) ^ (rest.length + 2) := by rw [← pow_succ']
          _ ≤ rest.length * S.rows ^ (rest.length + 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsub_le _)
      calc ∑ i ∈ lowerBounds S.mat j,
              ((S.rows - 1) + fmpNegTotalRows (restrictedProj S.mat S.rhs j i) rest)
          ≤ ∑ _i ∈ lowerBounds S.mat j,
              ((S.rows - 1) + rest.length * (S.rows - 1) ^ (rest.length + 1)) :=
            Finset.sum_le_sum hterm
        _ = (lowerBounds S.mat j).card *
              ((S.rows - 1) + rest.length * (S.rows - 1) ^ (rest.length + 1)) :=
            Finset.sum_const_nat fun _ _ => rfl
        _ ≤ (S.rows - 1) *
              ((S.rows - 1) + rest.length * (S.rows - 1) ^ (rest.length + 1)) :=
            Nat.mul_le_mul_right _ hcard
        _ = (S.rows - 1) * (S.rows - 1) +
              (S.rows - 1) * (rest.length * (S.rows - 1) ^ (rest.length + 1)) := mul_add _ _ _
        _ ≤ S.rows ^ (rest.length + 2) + rest.length * S.rows ^ (rest.length + 2) :=
            Nat.add_le_add hpow1 hpow2
        _ = (rest.length + 1) * S.rows ^ (rest.length + 2) := by ring
    · have hle_rows : (noBounds S.mat j).card ≤ S.rows := by
        simpa using (Finset.card_le_univ (noBounds S.mat j))
      by_cases hm0 : S.rows = 0
      · have hc0 : (noBounds S.mat j).card = 0 := by omega
        have hrec := ih (restrictedProjUnbounded S.mat S.rhs j)
        simp only [restrictedProjUnbounded_rows, hc0, zero_pow (Nat.succ_ne_zero _), mul_zero,
          Nat.le_zero] at hrec
        simp [hc0, hrec]
      · have hm_pos : 1 ≤ S.rows := Nat.pos_of_ne_zero hm0
        have hrec : fmpNegTotalRows (restrictedProjUnbounded S.mat S.rhs j) rest ≤
            rest.length * S.rows ^ (rest.length + 1) :=
          (ih (restrictedProjUnbounded S.mat S.rhs j)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle_rows _))
        have h1 : (noBounds S.mat j).card ≤ S.rows ^ (rest.length + 2) :=
          hle_rows.trans (by
            calc S.rows = S.rows ^ 1 := (pow_one S.rows).symm
              _ ≤ S.rows ^ (rest.length + 2) := Nat.pow_le_pow_right hm_pos (by omega))
        have h2 : rest.length * S.rows ^ (rest.length + 1) ≤
            rest.length * S.rows ^ (rest.length + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm_pos (by omega))
        calc (noBounds S.mat j).card +
              fmpNegTotalRows (restrictedProjUnbounded S.mat S.rhs j) rest
            ≤ S.rows ^ (rest.length + 2) + rest.length * S.rows ^ (rest.length + 2) :=
              Nat.add_le_add h1 (hrec.trans h2)
          _ = (rest.length + 1) * S.rows ^ (rest.length + 2) := by ring

/-! ### Theorem 5: Linear Independence of Projection Matrices (`main.tex:539-549`) -/

/-- Every bounded restricted projection matrix `projMatrix A j i` has linearly independent rows. -/
theorem projMatrix_rowsLinearIndependent {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (i : Fin m) :
    RowsLinearIndependent (projMatrix A j i) := by
  rw [rowsLinearIndependent_iff_vecMul]
  intro v hv
  funext k
  have hk := congr_fun hv (projParentRow i k)
  simp only [vecMul, dotProduct, Pi.zero_apply] at hk
  have hzero : ∀ k' ∈ Finset.univ.erase k,
      v k' * projMatrix A j i k' (projParentRow i k) = 0 := by
    intro k' hk'
    have hne_k : k' ≠ k := Finset.ne_of_mem_erase hk'
    have hne_r : projParentRow i k ≠ projParentRow i k' :=
      fun h => hne_k (projParentRow_injective i h).symm
    rw [projMatrix_eq_zero_of_ne A j i k' (projParentRow_ne i k) hne_r, mul_zero]
  have hsplit := Finset.add_sum_erase (s := Finset.univ)
    (f := fun k' => v k' * projMatrix A j i k' (projParentRow i k)) (a := k) (Finset.mem_univ k)
  rw [Finset.sum_eq_zero hzero, add_zero] at hsplit
  have hprod : v k * projMatrix A j i k (projParentRow i k) = 0 := hsplit.trans hk
  exact (mul_eq_zero.mp hprod).resolve_right (projMatrix_self_pos A j i k).ne'

/-- Every unbounded restricted projection matrix `projMatrixUnbounded A j` has linearly
independent rows. -/
theorem projMatrixUnbounded_rowsLinearIndependent {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    RowsLinearIndependent (projMatrixUnbounded A j) := by
  rw [rowsLinearIndependent_iff_vecMul]
  intro v hv
  funext k
  have hk := congr_fun hv (unboundedParentRow A j k)
  simp only [vecMul, dotProduct, Pi.zero_apply] at hk
  have hzero : ∀ k' ∈ Finset.univ.erase k,
      v k' * projMatrixUnbounded A j k' (unboundedParentRow A j k) = 0 := by
    intro k' hk'
    have hne_k : k' ≠ k := Finset.ne_of_mem_erase hk'
    have hne_r : unboundedParentRow A j k ≠ unboundedParentRow A j k' :=
      fun h => hne_k (unboundedParentRow_injective A j h).symm
    rw [projMatrixUnbounded_row, Pi.single_eq_of_ne hne_r, mul_zero]
  have hsplit := Finset.add_sum_erase (s := Finset.univ)
    (f := fun k' => v k' * projMatrixUnbounded A j k' (unboundedParentRow A j k))
    (a := k) (Finset.mem_univ k)
  rw [Finset.sum_eq_zero hzero, add_zero] at hsplit
  have hprod : v k * projMatrixUnbounded A j k (unboundedParentRow A j k) = 0 := hsplit.trans hk
  rw [projMatrixUnbounded_row, Pi.single_eq_same, mul_one] at hprod
  exact hprod

/-- The product of two matrices with linearly independent rows has linearly independent rows. -/
theorem rowsLinearIndependent_mul {m₀ m₁ m₂ : ℕ}
    {F₂ : Matrix (Fin m₂) (Fin m₁) ℚ} {F₁ : Matrix (Fin m₁) (Fin m₀) ℚ}
    (h₂ : RowsLinearIndependent F₂) (h₁ : RowsLinearIndependent F₁) :
    RowsLinearIndependent (F₂ * F₁) := by
  rw [rowsLinearIndependent_iff_vecMul] at h₁ h₂ ⊢
  intro v hv
  rw [← Matrix.vecMul_vecMul] at hv
  exact h₂ v (h₁ (v ᵥ* F₂) hv)

/-- Inductive relation capturing a multi-step FMplex elimination chain
`(S^(0), ..., S^(k))` along variables `vars` with cumulative projection matrix
`F = F^(k) · ... · F^(1)` (`main.tex:541-546`). -/
inductive FmpStepChain {n : ℕ} (S₀ : LinSys n) :
    List (Fin n) → (S : LinSys n) → Matrix (Fin S.rows) (Fin S₀.rows) ℚ → Prop
  | nil : FmpStepChain S₀ [] S₀ 1
  | cons_bounded {vars : List (Fin n)} {S : LinSys n}
      {F : Matrix (Fin S.rows) (Fin S₀.rows) ℚ} (j : Fin n) (i : Fin S.rows)
      (hchain : FmpStepChain S₀ vars S F)
      (hL : (lowerBounds S.mat j).Nonempty) (hU : (upperBounds S.mat j).Nonempty)
      (hi : i ∈ lowerBounds S.mat j ∨ i ∈ upperBounds S.mat j) :
      FmpStepChain S₀ (j :: vars) (restrictedProj S.mat S.rhs j i)
        (projMatrix S.mat j i * F)
  | cons_unbounded {vars : List (Fin n)} {S : LinSys n}
      {F : Matrix (Fin S.rows) (Fin S₀.rows) ℚ} (j : Fin n)
      (hchain : FmpStepChain S₀ vars S F)
      (hunb : ¬ ((lowerBounds S.mat j).Nonempty ∧ (upperBounds S.mat j).Nonempty)) :
      FmpStepChain S₀ (j :: vars) (restrictedProjUnbounded S.mat S.rhs j)
        (projMatrixUnbounded S.mat j * F)

/-- **Theorem 5** (`main.tex:541-549`): For any sequence of `FMP⁻ ∪ FMP⁺` variable eliminations
with respective projection matrices `F^(1), ..., F^(k)`, the product `F = F^(k) · ... · F^(1)`
has linearly independent rows (and transforms `S₀` to `S`). -/
theorem fmplex_projection_product_linearIndependent {n : ℕ} {S₀ S : LinSys n}
    {vars : List (Fin n)} {F : Matrix (Fin S.rows) (Fin S₀.rows) ℚ}
    (hchain : FmpStepChain S₀ vars S F) :
    RowsLinearIndependent F ∧ S.mat = F * S₀.mat ∧ S.rhs = F *ᵥ S₀.rhs := by
  induction hchain with
  | nil =>
    refine ⟨?_, by simp, by simp⟩
    rw [rowsLinearIndependent_iff_vecMul]
    intro v hv
    simpa using hv
  | cons_bounded j i _ _ _ _ ih =>
    rcases ih with ⟨hli, hmat, hrhs⟩
    refine ⟨rowsLinearIndependent_mul (projMatrix_rowsLinearIndependent _ j i) hli, ?_, ?_⟩
    · simp only [restrictedProj_mat, hmat]
      exact (Matrix.mul_assoc _ _ _).symm
    · simp only [restrictedProj_rhs, hrhs]
      exact mulVec_mulVec S₀.rhs (projMatrix _ j i) _
  | cons_unbounded j _ _ ih =>
    rcases ih with ⟨hli, hmat, hrhs⟩
    refine ⟨rowsLinearIndependent_mul (projMatrixUnbounded_rowsLinearIndependent _ j) hli, ?_, ?_⟩
    · simp only [restrictedProjUnbounded_mat, hmat]
      exact (Matrix.mul_assoc _ _ _).symm
    · simp only [restrictedProjUnbounded_rhs, hrhs]
      exact mulVec_mulVec S₀.rhs (projMatrixUnbounded _ j) _

/-- Corollary of Theorem 5 (`main.tex:539`): FMplex never introduces redundancies by construction
in the sense of Lemma 1 (`def:redundancyconstruction`). -/
theorem fmplex_no_redundancy_by_construction {m m' : ℕ} {F : Matrix (Fin m') (Fin m) ℚ}
    (hli : RowsLinearIndependent F) (i : Fin m') (r : Fin m' → ℚ) (hri : r i = 0) :
    r ᵥ* F ≠ F i := by
  intro heq
  rw [rowsLinearIndependent_iff_vecMul] at hli
  have hdiff : (r - Pi.single i 1) ᵥ* F = 0 := by
    rw [sub_vecMul, heq]
    funext t
    simp
  have hzero := hli (r - Pi.single i 1) hdiff
  have hi := congr_fun hzero i
  simp [hri] at hi

/-! ### Examples 1 and 2 (`main.tex:380-442,506-518`) -/

/-- Coefficient matrix `A ∈ ℚ^{4 × 2}` from Example 1 (`main.tex:388-395`). -/
def example1Mat : Matrix (Fin 4) (Fin 2) ℚ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => -1 | 0, 1 => -1
    | 1, 0 => 0  | 1, 1 => -2
    | 2, 0 => -2 | 2, 1 => 1
    | 3, 0 => 0  | 3, 1 => 1
    | _, _ => 0

/-- Right-hand side vector `b = (-4, -2, 1, 5)^T` from Example 1 (`main.tex:401-403`). -/
def example1Rhs : Fin 4 → ℚ :=
  fun i => match i.1 with
    | 0 => -4
    | 1 => -2
    | 2 => 1
    | 3 => 5
    | _ => 0

/-- Verification of Example 1 (`c_1`-branch, `main.tex:440`): eliminating `x_2` with `c_1` as
greatest lower bound yields the solution set `1 ≤ x_1 ≤ 3`. -/
theorem example1_case_c1_iff (α : Fin 2 → ℝ) :
    SatisfiesReal (restrictedProj example1Mat example1Rhs 1 0).mat
      (restrictedProj example1Mat example1Rhs 1 0).rhs α ↔ 1 ≤ α 0 ∧ α 0 ≤ 3 := by
  have hi : example1Mat 0 1 ≠ 0 := by decide
  rw [satisfiesReal_restrictedProj, restrictedProj_satisfies_iff hi α]
  have h0 : ∀ r : ℝ, evalMat example1Mat (Function.update α 1 r) 0 = -α 0 - r := by
    intro r
    simp [evalMat_apply, Fin.sum_univ_two, example1Mat]
    ring
  have h1 : ∀ r : ℝ, evalMat example1Mat (Function.update α 1 r) 1 = -2 * r := by
    intro r
    simp [evalMat_apply, Fin.sum_univ_two, example1Mat]
  have h2 : ∀ r : ℝ, evalMat example1Mat (Function.update α 1 r) 2 = -2 * α 0 + r := by
    intro r
    simp [evalMat_apply, Fin.sum_univ_two, example1Mat]
  have h3 : ∀ r : ℝ, evalMat example1Mat (Function.update α 1 r) 3 = r := by
    intro r
    simp [evalMat_apply, Fin.sum_univ_two, example1Mat]
  constructor
  · rintro ⟨r, hsat, htight⟩
    have hsat' := satisfiesReal_iff.mp hsat
    have ht0 : -α 0 - r = -4 := by simpa [h0, example1Rhs] using htight
    have hs1 : -2 * r ≤ -2 := by simpa [h1, example1Rhs] using hsat' 1
    have hs2 : -2 * α 0 + r ≤ 1 := by simpa [h2, example1Rhs] using hsat' 2
    constructor <;> linarith
  · rintro ⟨hle1, hle3⟩
    refine ⟨4 - α 0, satisfiesReal_iff.mpr fun i => ?_, ?_⟩
    · fin_cases i
      · change evalMat example1Mat (Function.update α 1 (4 - α 0)) 0 ≤ evalRhs example1Rhs 0
        rw [h0]; norm_num [example1Rhs]
      · change evalMat example1Mat (Function.update α 1 (4 - α 0)) 1 ≤ evalRhs example1Rhs 1
        rw [h1]; norm_num [example1Rhs]; linarith
      · change evalMat example1Mat (Function.update α 1 (4 - α 0)) 2 ≤ evalRhs example1Rhs 2
        rw [h2]; norm_num [example1Rhs]; linarith
      · change evalMat example1Mat (Function.update α 1 (4 - α 0)) 3 ≤ evalRhs example1Rhs 3
        rw [h3]; norm_num [example1Rhs]; linarith
    · rw [h0]; norm_num [example1Rhs]; ring

/-- Verification of Example 1 (`c_2`-branch, `main.tex:441`): eliminating `x_2` with `c_2` as
greatest lower bound yields the solution set `3 ≤ x_1`. -/
theorem example1_case_c2_iff (α : Fin 2 → ℝ) :
    SatisfiesReal (restrictedProj example1Mat example1Rhs 1 1).mat
      (restrictedProj example1Mat example1Rhs 1 1).rhs α ↔ 3 ≤ α 0 := by
  have hi : example1Mat 1 1 ≠ 0 := by decide
  rw [satisfiesReal_restrictedProj, restrictedProj_satisfies_iff hi α]
  have h0 : ∀ r : ℝ, evalMat example1Mat (Function.update α 1 r) 0 = -α 0 - r := by
    intro r
    simp [evalMat_apply, Fin.sum_univ_two, example1Mat]
    ring
  have h1 : ∀ r : ℝ, evalMat example1Mat (Function.update α 1 r) 1 = -2 * r := by
    intro r
    simp [evalMat_apply, Fin.sum_univ_two, example1Mat]
  have h2 : ∀ r : ℝ, evalMat example1Mat (Function.update α 1 r) 2 = -2 * α 0 + r := by
    intro r
    simp [evalMat_apply, Fin.sum_univ_two, example1Mat]
  have h3 : ∀ r : ℝ, evalMat example1Mat (Function.update α 1 r) 3 = r := by
    intro r
    simp [evalMat_apply, Fin.sum_univ_two, example1Mat]
  constructor
  · rintro ⟨r, hsat, htight⟩
    have hsat' := satisfiesReal_iff.mp hsat
    have ht1 : -2 * r = -2 := by simpa [h1, example1Rhs] using htight
    have hs0 : -α 0 - r ≤ -4 := by simpa [h0, example1Rhs] using hsat' 0
    linarith
  · intro hge3
    refine ⟨1, satisfiesReal_iff.mpr fun i => ?_, ?_⟩
    · fin_cases i
      · change evalMat example1Mat (Function.update α 1 1) 0 ≤ evalRhs example1Rhs 0
        rw [h0]; norm_num [example1Rhs]; linarith
      · change evalMat example1Mat (Function.update α 1 1) 1 ≤ evalRhs example1Rhs 1
        rw [h1]; norm_num [example1Rhs]
      · change evalMat example1Mat (Function.update α 1 1) 2 ≤ evalRhs example1Rhs 2
        rw [h2]; norm_num [example1Rhs]; linarith
      · change evalMat example1Mat (Function.update α 1 1) 3 ≤ evalRhs example1Rhs 3
        rw [h3]; norm_num [example1Rhs]
    · rw [h1]; norm_num [example1Rhs]

/-- Verification of Example 2 (`main.tex:506-518`): the system of Examples 1–2 is satisfiable
(witnessed by `(x_1, x_2) = (2, 2)` in the `c_1`-branch). -/
theorem example1_satisfiable : IsSatisfiable example1Mat example1Rhs := by
  have hc1 := (example1_case_c1_iff (fun _ => 2)).mpr ⟨by norm_num, by norm_num⟩
  have hi : example1Mat 0 1 ≠ 0 := by decide
  rw [satisfiesReal_restrictedProj] at hc1
  obtain ⟨r, hsat, _⟩ := (restrictedProj_satisfies_iff hi _).mp hc1
  exact isSatisfiable_iff.mpr ⟨_, hsat⟩

end Papers.arxiv_2310_00995
