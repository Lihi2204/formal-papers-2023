module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Generalized
   inverses, ideals, and projectors in rings", arXiv:2304.06149,
   https://arxiv.org/abs/2304.06149v4, DOI: https://doi.org/10.2298/FIL2419715M. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06149.EquationsAndAnnihilators
public import Papers.arxiv_2304_06149.Projectors
public import Papers.arxiv_2304_06149.OuterPrescribedIdeals
public import Papers.arxiv_2304_06149.ReflexivePrescribedExpressions
public import PaperLib.RingTheory.GeneralizedInverse.WeightedInverse
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.Rat

import Papers.arxiv_2304_06149.InnerPrescribedIdeals
import Papers.arxiv_2304_06149.BCInverses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $2 \times 2$ Field Matrix Example

Section 7.5 (*An example*, `main.tex:2824–2950`) of Morillas (*Generalized inverses, ideals, and
projectors in rings*, `arXiv:2304.06149v4`), formalized under standard Lean axioms over an
arbitrary field `F` (with `(2 : F) ≠ 0` explicitly used for the counterexample to the printed
sign in `main.tex:2862`).

## Main declarations & source correspondence (`main.tex:2824–2950`)

- **Matrix units & $A = E_{1,2}$ (`2826–2840`)**: `matUnit`, `exA`, `exA_sq`,
  `mem_span_right_exA_iff`, `mem_elemRightAnnihilator_exA_iff`,
  `span_right_exA_eq_elemRightAnnihilator`, `mem_span_left_exA_iff`,
  `mem_elemLeftAnnihilator_exA_iff`, `span_left_exA_eq_elemLeftAnnihilator`,
  `isInnerInverse_exA_iff`, `isOuterInverse_exA_iff`, `isSemigroupInverse_exA_iff`.
- **Complementary ideals & projectors (`2842–2852`)**: `exRightIdealS`, `exLeftIdealS'`,
  `isCompl_span_right_exA_exRightIdealS`, `isCompl_exRightIdealS_elemRightAnnihilator_exA`,
  `isCompl_span_left_exA_exLeftIdealS'`, `isCompl_exLeftIdealS'_elemLeftAnnihilator_exA`,
  and the four projector evaluations at `1`.
- **Formulas for $Z \in A\{1\}$ & perturbation sign note (`2854–2862`)**:
  `matUnit_11_mul_of_isInnerInverse_exA`, `mul_matUnit_00_of_isInnerInverse_exA`,
  `matUnit_11_mul_mul_matUnit_00_of_isInnerInverse_exA`, projector forms,
  `one_sub_mul_exA_mul_mul_one_sub_exA_mul`, `exists_isInnerInverse_exA_printed_perturbation_ne`,
  and `exists_isInnerInverse_exA_printed_perturbation_ne_rat`.
- **Prescribed `{1}`-inverse sets (`2864–2887`)**: `exA_innerInverse_double_prescribed_sets_eq`,
  `exA_innerInverse_rprin_lann_sets_eq`, `exA_innerInverse_rann_lprin_sets_eq`.
- **$\mathcal{Z}_r, \mathcal{Z}_l$ & prescribed `{2}`- and `{1,2}`-inverses (`2887–2926`)**: `exZr`,
  `exZl`, `exZr_inter_exZl_subset_innerInverse`, `leftMulRightIdeal_exA_exRightIdealS`,
  `rightMulLeftIdeal_exLeftIdealS'_exA`, `rightAnnihilator_exLeftIdealS'`,
  `leftAnnihilator_exRightIdealS`, all four `IsOuter*Inverse`/`IsReflexive*Inverse`
  characterizations and chosen-witness equalities to `matUnit 1 0`, and both single-prescribed
  `{1,2}`-inverse set equalities.
- **Generator sets & Drazin's Example 2.5 family (`2928–2950`)**: `exRightIdealS_gen_sets_eq`,
  `exLeftIdealS'_gen_sets_eq`, `drazinExB`, `drazinExC`, `drazinExX`,
  `isOuterRprinLprinInverse_exA_drazin`, `isReflexiveRprinLprinInverse_exA_drazin`, and
  `isWeightedBCInverse_exA_drazin`.

## Formalization notes

- In `main.tex:2862`, $(I - ZA)Y(I - AZ)$ is printed with $- z_{1,1} z_{2,2} y_{2,1}$ in place of
  $+ z_{1,1} z_{2,2} y_{2,1}$. The repaired formula is `one_sub_mul_exA_mul_mul_one_sub_exA_mul`,
  refuted as printed for every field with $\mathrm{char}(F) \neq 2$
  (`exists_isInnerInverse_exA_printed_perturbation_ne`) and over $\mathbb{Q}$
  (`exists_isInnerInverse_exA_printed_perturbation_ne_rat`).
-/

public section

namespace Papers.arxiv_2304_06149

/-! ### Matrix units and $A = E_{1,2}$ (`main.tex:2826–2840`) -/

section MatrixUnitsAndExA

variable {F : Type*} [Field F]

/-- Standard matrix unit $E_{i,j} = e_i e_j^t \in F^{2 \times 2}$ (0-indexed: $E_{1,2}$ is
`matUnit 0 1`). -/
def matUnit (i j : Fin 2) : Matrix (Fin 2) (Fin 2) F := Matrix.single i j (1 : F)

/-- Definitional unfolding of `matUnit`. -/
theorem matUnit_def (i j : Fin 2) :
    (matUnit i j : Matrix (Fin 2) (Fin 2) F) = Matrix.single i j (1 : F) := (rfl)

/-- Entrywise evaluation of `matUnit`. -/
@[simp, grind =]
theorem matUnit_apply (i j k l : Fin 2) :
    (matUnit (F := F) i j) k l = if i = k ∧ j = l then 1 else 0 := by
  rw [matUnit_def, Matrix.single_apply]

/-- Standard basis outer-product form $E_{i,j} = e_i e_j^t$ (`main.tex:2827–2828`). -/
theorem matUnit_eq_vecMulVec (i j : Fin 2) :
    (matUnit (F := F) i j) = Matrix.vecMulVec (Pi.single i (1 : F)) (Pi.single j (1 : F)) := by
  ext k l; rw [matUnit_apply, Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

/-- Explicit $2 \times 2$ block forms of `matUnit` and $I = E_{1,1} + E_{2,2}$. -/
theorem matUnit_00_eq : (matUnit (F := F) 0 0) = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem matUnit_01_eq : (matUnit (F := F) 0 1) = !![0, 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem matUnit_10_eq : (matUnit (F := F) 1 0) = !![0, 0; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem matUnit_11_eq : (matUnit (F := F) 1 1) = !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem matUnit_00_add_matUnit_11 : (matUnit (F := F) 0 0) + matUnit 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Decomposition of any $2 \times 2$ matrix in the matrix-unit basis. -/
theorem matrix_eq_sum_matUnit (X : Matrix (Fin 2) (Fin 2) F) :
    X = X 0 0 • matUnit 0 0 + X 0 1 • matUnit 0 1 +
      X 1 0 • matUnit 1 0 + X 1 1 • matUnit 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The Section 7.5 example matrix $A = E_{1,2} \in F^{2 \times 2}$ (`main.tex:2829`). -/
def exA : Matrix (Fin 2) (Fin 2) F := matUnit 0 1

/-- Definitional unfolding of `exA`. -/
theorem exA_def : (exA : Matrix (Fin 2) (Fin 2) F) = matUnit 0 1 := (rfl)

/-- Entrywise evaluation of `exA`. -/
@[simp, grind =]
theorem exA_apply (i j : Fin 2) :
    (exA (F := F)) i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [exA_def, matUnit_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Explicit $2 \times 2$ block form of `exA`. -/
theorem exA_eq_of : (exA (F := F)) = !![0, 1; 0, 0] := by rw [exA_def, matUnit_01_eq]

private lemma exA_mul_apply (X : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    ((exA (F := F)) * X) i j = if i = 0 then X 1 j else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

private lemma mul_exA_apply (X : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    (X * (exA (F := F))) i j = if j = 1 then X i 0 else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

private lemma exA_mul_exA_mul_apply (X : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    ((exA (F := F)) * X * (exA (F := F))) i j = if i = 0 ∧ j = 1 then X 1 0 else 0 := by
  rw [mul_exA_apply, exA_mul_apply]; fin_cases i <;> fin_cases j <;> simp

private lemma mul_exA_mul_apply (X : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    (X * (exA (F := F)) * X) i j = X i 0 * X 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, mul_exA_apply, mul_exA_apply]; simp

/-- Section 7.5 (`main.tex:2829`): $A^2 = 0$. -/
theorem exA_sq : (exA (F := F)) * exA = 0 := by
  ext i j; rw [exA_mul_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Power form of `exA_sq`: `exA ^ 2 = 0`. -/
theorem exA_pow_two : (exA (F := F)) ^ 2 = 0 := by rw [sq, exA_sq]

/-- Section 7.5 (`main.tex:2830–2831`): explicit membership in $A F^{2 \times 2}$. -/
theorem mem_span_right_exA_iff (X : Matrix (Fin 2) (Fin 2) F) :
    X ∈ Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _) ↔
      X 1 0 = 0 ∧ X 1 1 = 0 := by
  rw [mem_span_singleton_right_iff]
  refine ⟨fun ⟨Y, hY⟩ ↦ ?_, fun ⟨h10, h11⟩ ↦ ⟨!![0, 0; X 0 0, X 0 1], ?_⟩⟩
  · subst hY; simp [exA_mul_apply]
  · ext i j; rw [exA_mul_apply]; fin_cases i <;> fin_cases j <;> simp [h10, h11]

/-- Section 7.5 (`main.tex:2829`): explicit membership in $\mathrm{rann}(A)$. -/
theorem mem_elemRightAnnihilator_exA_iff (X : Matrix (Fin 2) (Fin 2) F) :
    X ∈ Ring.elemRightAnnihilator (exA (F := F)) ↔ X 1 0 = 0 ∧ X 1 1 = 0 := by
  rw [Ring.mem_rightAnnihilator_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h10, h11⟩ ↦ ?_⟩
  · exact ⟨by simpa [exA_mul_apply] using congrFun (congrFun h 0) 0,
      by simpa [exA_mul_apply] using congrFun (congrFun h 0) 1⟩
  · ext i j; rw [exA_mul_apply]; fin_cases i <;> fin_cases j <;> simp [h10, h11]

/-- Section 7.5 (`main.tex:2829`): $A F^{2 \times 2} = \mathrm{rann}(A)$. -/
theorem span_right_exA_eq_elemRightAnnihilator :
    Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA (F := F)} : Set _) =
      Ring.elemRightAnnihilator (exA (F := F)) := by
  ext X; rw [mem_span_right_exA_iff, mem_elemRightAnnihilator_exA_iff]

/-- Section 7.5 (`main.tex:2831–2832`): explicit membership in $F^{2 \times 2} A$. -/
theorem mem_span_left_exA_iff (X : Matrix (Fin 2) (Fin 2) F) :
    X ∈ Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _) ↔
      X 0 0 = 0 ∧ X 1 0 = 0 := by
  rw [mem_span_singleton_left_iff]
  refine ⟨fun ⟨Y, hY⟩ ↦ ?_, fun ⟨h00, h10⟩ ↦ ⟨!![X 0 1, 0; X 1 1, 0], ?_⟩⟩
  · subst hY; simp [mul_exA_apply]
  · ext i j; rw [mul_exA_apply]; fin_cases i <;> fin_cases j <;> simp [h00, h10]

/-- Section 7.5 (`main.tex:2830`): explicit membership in $\mathrm{lann}(A)$. -/
theorem mem_elemLeftAnnihilator_exA_iff (X : Matrix (Fin 2) (Fin 2) F) :
    X ∈ Ring.elemLeftAnnihilator (exA (F := F)) ↔ X 0 0 = 0 ∧ X 1 0 = 0 := by
  rw [Ring.mem_leftAnnihilator_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h10⟩ ↦ ?_⟩
  · exact ⟨by simpa [mul_exA_apply] using congrFun (congrFun h 0) 1,
      by simpa [mul_exA_apply] using congrFun (congrFun h 1) 1⟩
  · ext i j; rw [mul_exA_apply]; fin_cases i <;> fin_cases j <;> simp [h00, h10]

/-- Section 7.5 (`main.tex:2830`): $F^{2 \times 2} A = \mathrm{lann}(A)$. -/
theorem span_left_exA_eq_elemLeftAnnihilator :
    Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA (F := F)} : Set _) =
      Ring.elemLeftAnnihilator (exA (F := F)) := by
  ext X; rw [mem_span_left_exA_iff, mem_elemLeftAnnihilator_exA_iff]

/-- Section 7.5 (`main.tex:2834–2835`): $A\{1\} = \{(x_{i,j}) \mid x_{2,1} = 1\}$. -/
theorem isInnerInverse_exA_iff {X : Matrix (Fin 2) (Fin 2) F} :
    IsInnerInverse exA X ↔ X 1 0 = 1 := by
  rw [isInnerInverse_iff]
  refine ⟨fun h ↦ by simpa [exA_mul_exA_mul_apply] using congrFun (congrFun h 0) 1, fun h ↦ ?_⟩
  ext i j; rw [exA_mul_exA_mul_apply]; fin_cases i <;> fin_cases j <;> simp [h]

/-- Section 7.5 (`main.tex:2835–2838`): entrywise characterization of $A\{2\}$. -/
theorem isOuterInverse_exA_iff {X : Matrix (Fin 2) (Fin 2) F} :
    IsOuterInverse exA X ↔
      X 0 0 = X 0 0 * X 1 0 ∧ X 0 1 = X 0 0 * X 1 1 ∧
        X 1 0 = X 1 0 * X 1 0 ∧ X 1 1 = X 1 0 * X 1 1 := by
  rw [isOuterInverse_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h00, h01, h10, h11⟩ ↦ ?_⟩
  · simpa [mul_exA_mul_apply] using (congrFun (congrFun h 0) 0).symm
  · simpa [mul_exA_mul_apply] using (congrFun (congrFun h 0) 1).symm
  · simpa [mul_exA_mul_apply] using (congrFun (congrFun h 1) 0).symm
  · simpa [mul_exA_mul_apply] using (congrFun (congrFun h 1) 1).symm
  · ext i j; rw [mul_exA_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [← h00, ← h01, ← h10, ← h11]

/-- Section 7.5 (`main.tex:2838–2840`):
$A\{1,2\} = \{(x_{i,j}) \mid x_{2,1} = 1 \text{ and } x_{1,2} = x_{1,1} x_{2,2}\}$. -/
theorem isSemigroupInverse_exA_iff {X : Matrix (Fin 2) (Fin 2) F} :
    IsSemigroupInverse exA X ↔ X 1 0 = 1 ∧ X 0 1 = X 0 0 * X 1 1 := by
  rw [isSemigroupInverse_iff_inner_outer, isInnerInverse_exA_iff, isOuterInverse_exA_iff]
  exact ⟨fun ⟨h10, _, h01, _, _⟩ ↦ ⟨h10, h01⟩, fun ⟨h10, h01⟩ ↦ by simp [h10, h01]⟩

end MatrixUnitsAndExA

/-! ### Complementary ideals and projectors (`main.tex:2842–2852`) -/

section ComplementaryIdealsAndProjectors

variable {F : Type*} [Field F]

/-- The right ideal $\mathcal{S} = \mathcal{T} = \{(x_{i,j}) \mid x_{1,1} = x_{1,2} = 0\}$
(`main.tex:2846–2849`). -/
def exRightIdealS : Submodule (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) F) where
  carrier := {X | X 0 0 = 0 ∧ X 0 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by simp [h1, h3], by simp [h2, h4]⟩
  smul_mem' := by
    rintro c X ⟨h0, h1⟩
    rw [Set.mem_ofPred_eq, MulOpposite.smul_eq_mul_unop]
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

/-- Definitional unfolding of `exRightIdealS`. -/
theorem exRightIdealS_def :
    (exRightIdealS : Submodule (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) F)) =
      { carrier := {X | X 0 0 = 0 ∧ X 0 1 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by simp [h1, h3], by simp [h2, h4]⟩
        smul_mem' := by
          rintro c X ⟨h0, h1⟩
          rw [Set.mem_ofPred_eq, MulOpposite.smul_eq_mul_unop]
          constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] } := (rfl)

/-- Membership criterion for `exRightIdealS`. -/
@[simp, grind =]
theorem mem_exRightIdealS_iff {X : Matrix (Fin 2) (Fin 2) F} :
    X ∈ (exRightIdealS (F := F)) ↔ X 0 0 = 0 ∧ X 0 1 = 0 := Iff.rfl

/-- The left ideal $\mathcal{S}' = \mathcal{T}' = \{(x_{i,j}) \mid x_{1,2} = x_{2,2} = 0\}$
(`main.tex:2847–2849`). -/
def exLeftIdealS' : Submodule (Matrix (Fin 2) (Fin 2) F) (Matrix (Fin 2) (Fin 2) F) where
  carrier := {X | X 0 1 = 0 ∧ X 1 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by simp [h1, h3], by simp [h2, h4]⟩
  smul_mem' := by
    rintro c X ⟨h0, h1⟩
    rw [Set.mem_ofPred_eq, smul_eq_mul]
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

/-- Definitional unfolding of `exLeftIdealS'`. -/
theorem exLeftIdealS'_def :
    (exLeftIdealS' : Submodule (Matrix (Fin 2) (Fin 2) F) (Matrix (Fin 2) (Fin 2) F)) =
      { carrier := {X | X 0 1 = 0 ∧ X 1 1 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by simp [h1, h3], by simp [h2, h4]⟩
        smul_mem' := by
          rintro c X ⟨h0, h1⟩
          rw [Set.mem_ofPred_eq, smul_eq_mul]
          constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] } := (rfl)

/-- Membership criterion for `exLeftIdealS'`. -/
@[simp, grind =]
theorem mem_exLeftIdealS'_iff {X : Matrix (Fin 2) (Fin 2) F} :
    X ∈ (exLeftIdealS' (F := F)) ↔ X 0 1 = 0 ∧ X 1 1 = 0 := Iff.rfl

/-- Section 7.5 (`main.tex:2844`): $F^{2 \times 2} = A F^{2 \times 2} \oplus \mathcal{S}$. -/
theorem isCompl_span_right_exA_exRightIdealS :
    IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA (F := F)} : Set _))
      (exRightIdealS (F := F)) := by
  refine ⟨Submodule.disjoint_def.mpr fun X h1 h2 ↦ ?_, codisjoint_iff_le_sup.mpr fun X _ ↦ ?_⟩
  · rw [mem_span_right_exA_iff] at h1; rw [mem_exRightIdealS_iff] at h2
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1.1, h1.2, h2.1, h2.2]
  · refine Submodule.mem_sup.mpr ⟨!![X 0 0, X 0 1; 0, 0], ?_, !![0, 0; X 1 0, X 1 1], ?_, ?_⟩
    · rw [mem_span_right_exA_iff]; simp
    · rw [mem_exRightIdealS_iff]; simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Direct sum $F^{2 \times 2} = \mathcal{S} \oplus \mathrm{rann}(A)$ (`main.tex:2851–2852`). -/
theorem isCompl_exRightIdealS_elemRightAnnihilator_exA :
    IsCompl (exRightIdealS (F := F)) (Ring.elemRightAnnihilator (exA (F := F))) := by
  rw [← span_right_exA_eq_elemRightAnnihilator]
  exact isCompl_span_right_exA_exRightIdealS.symm

/-- Section 7.5 (`main.tex:2845`): $F^{2 \times 2} = F^{2 \times 2} A \oplus \mathcal{S}'$. -/
theorem isCompl_span_left_exA_exLeftIdealS' :
    IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA (F := F)} : Set _))
      (exLeftIdealS' (F := F)) := by
  refine ⟨Submodule.disjoint_def.mpr fun X h1 h2 ↦ ?_, codisjoint_iff_le_sup.mpr fun X _ ↦ ?_⟩
  · rw [mem_span_left_exA_iff] at h1; rw [mem_exLeftIdealS'_iff] at h2
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1.1, h1.2, h2.1, h2.2]
  · refine Submodule.mem_sup.mpr ⟨!![0, X 0 1; 0, X 1 1], ?_, !![X 0 0, 0; X 1 0, 0], ?_, ?_⟩
    · rw [mem_span_left_exA_iff]; simp
    · rw [mem_exLeftIdealS'_iff]; simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Direct sum $F^{2 \times 2} = \mathcal{S}' \oplus \mathrm{lann}(A)$ (`main.tex:2850–2851`). -/
theorem isCompl_exLeftIdealS'_elemLeftAnnihilator_exA :
    IsCompl (exLeftIdealS' (F := F)) (Ring.elemLeftAnnihilator (exA (F := F))) := by
  rw [← span_left_exA_eq_elemLeftAnnihilator]
  exact isCompl_span_left_exA_exLeftIdealS'.symm

/-- Section 7.5 (`main.tex:2850`): $\rho_{A F^{2 \times 2}, \mathcal{T}}(I) = E_{1,1}$. -/
theorem projector_span_right_exA_exRightIdealS_one
    (h : IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup
      (exRightIdealS (F := F)).toAddSubgroup) :
    projector (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup
      (exRightIdealS (F := F)).toAddSubgroup h 1 = matUnit 0 0 := by
  have h1 : (matUnit (F := F) 0 0) ∈
      (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, mem_span_right_exA_iff]; simp
  have h2 : (matUnit (F := F) 1 1) ∈ (exRightIdealS (F := F)).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, mem_exRightIdealS_iff]; simp
  rw [← matUnit_00_add_matUnit_11, map_add, projector_apply_of_mem_left h h1,
    projector_apply_of_mem_right h h2, add_zero]

/-- Section 7.5 (`main.tex:2850–2851`): $\rho_{\mathcal{S}', \mathrm{lann}(A)}(I) = E_{1,1}$. -/
theorem projector_exLeftIdealS'_elemLeftAnnihilator_exA_one
    (h : IsCompl (exLeftIdealS' (F := F)).toAddSubgroup
      (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup) :
    projector (exLeftIdealS' (F := F)).toAddSubgroup
      (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup h 1 = matUnit 0 0 := by
  have h1 : (matUnit (F := F) 0 0) ∈ (exLeftIdealS' (F := F)).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, mem_exLeftIdealS'_iff]; simp
  have h2 : (matUnit (F := F) 1 1) ∈ (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, mem_elemLeftAnnihilator_exA_iff]; simp
  rw [← matUnit_00_add_matUnit_11, map_add, projector_apply_of_mem_left h h1,
    projector_apply_of_mem_right h h2, add_zero]

/-- Section 7.5 (`main.tex:2851–2852`): $\rho_{\mathcal{S}, \mathrm{rann}(A)}(I) = E_{2,2}$. -/
theorem projector_exRightIdealS_elemRightAnnihilator_exA_one
    (h : IsCompl (exRightIdealS (F := F)).toAddSubgroup
      (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup) :
    projector (exRightIdealS (F := F)).toAddSubgroup
      (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup h 1 = matUnit 1 1 := by
  have h1 : (matUnit (F := F) 1 1) ∈ (exRightIdealS (F := F)).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, mem_exRightIdealS_iff]; simp
  have h2 : (matUnit (F := F) 0 0) ∈ (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, mem_elemRightAnnihilator_exA_iff]; simp
  rw [← matUnit_00_add_matUnit_11, map_add, projector_apply_of_mem_right h h2,
    projector_apply_of_mem_left h h1, zero_add]

/-- Section 7.5 (`main.tex:2852`): $\rho_{F^{2 \times 2} A, \mathcal{T}'}(I) = E_{2,2}$. -/
theorem projector_span_left_exA_exLeftIdealS'_one
    (h : IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup
      (exLeftIdealS' (F := F)).toAddSubgroup) :
    projector (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup
      (exLeftIdealS' (F := F)).toAddSubgroup h 1 = matUnit 1 1 := by
  have h1 : (matUnit (F := F) 1 1) ∈
      (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, mem_span_left_exA_iff]; simp
  have h2 : (matUnit (F := F) 0 0) ∈ (exLeftIdealS' (F := F)).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, mem_exLeftIdealS'_iff]; simp
  rw [← matUnit_00_add_matUnit_11, map_add, projector_apply_of_mem_right h h2,
    projector_apply_of_mem_left h h1, zero_add]

end ComplementaryIdealsAndProjectors

/-! ### Explicit formulas for $Z \in A\{1\}$ and $Y$, and sign note (`main.tex:2854–2862`) -/

section InnerInverseFormulasAndNotes

variable {F : Type*} [Field F]

/-- Left multiplication of $Z \in A\{1\}$ by $E_{2,2}$ (`main.tex:2855–2856`). -/
theorem matUnit_11_mul_of_isInnerInverse_exA {Z : Matrix (Fin 2) (Fin 2) F}
    (hZ : IsInnerInverse exA Z) :
    matUnit 1 1 * Z = matUnit 1 0 + Z 1 1 • matUnit 1 1 := by
  have h10 : Z 1 0 = 1 := isInnerInverse_exA_iff.mp hZ
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [h10]

/-- Projector form $\rho_{\mathcal{S}, \mathrm{rann}(A)}(I) Z = E_{2,1} + z_{2,2} E_{2,2}$. -/
theorem projector_exRightIdealS_one_mul_of_isInnerInverse_exA {Z : Matrix (Fin 2) (Fin 2) F}
    (h : IsCompl (exRightIdealS (F := F)).toAddSubgroup
      (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup)
    (hZ : IsInnerInverse exA Z) :
    projector (exRightIdealS (F := F)).toAddSubgroup
      (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup h 1 * Z =
      matUnit 1 0 + Z 1 1 • matUnit 1 1 := by
  rw [projector_exRightIdealS_elemRightAnnihilator_exA_one h,
    matUnit_11_mul_of_isInnerInverse_exA hZ]

/-- Projector form $\rho_{F^{2 \times 2} A, \mathcal{T}'}(I) Z = E_{2,1} + z_{2,2} E_{2,2}$. -/
theorem projector_span_left_exA_one_mul_of_isInnerInverse_exA {Z : Matrix (Fin 2) (Fin 2) F}
    (h : IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup
      (exLeftIdealS' (F := F)).toAddSubgroup)
    (hZ : IsInnerInverse exA Z) :
    projector (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup
      (exLeftIdealS' (F := F)).toAddSubgroup h 1 * Z =
      matUnit 1 0 + Z 1 1 • matUnit 1 1 := by
  rw [projector_span_left_exA_exLeftIdealS'_one h, matUnit_11_mul_of_isInnerInverse_exA hZ]

/-- Right multiplication of $Z \in A\{1\}$ by $E_{1,1}$ (`main.tex:2857–2858`). -/
theorem mul_matUnit_00_of_isInnerInverse_exA {Z : Matrix (Fin 2) (Fin 2) F}
    (hZ : IsInnerInverse exA Z) :
    Z * matUnit 0 0 = Z 0 0 • matUnit 0 0 + matUnit 1 0 := by
  have h10 : Z 1 0 = 1 := isInnerInverse_exA_iff.mp hZ
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [h10]

/-- Projector form $Z \rho_{A F^{2 \times 2}, \mathcal{T}}(I) = z_{1,1} E_{1,1} + E_{2,1}$. -/
theorem mul_projector_span_right_exA_one_of_isInnerInverse_exA {Z : Matrix (Fin 2) (Fin 2) F}
    (h : IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup
      (exRightIdealS (F := F)).toAddSubgroup)
    (hZ : IsInnerInverse exA Z) :
    Z * projector (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup
      (exRightIdealS (F := F)).toAddSubgroup h 1 = Z 0 0 • matUnit 0 0 + matUnit 1 0 := by
  rw [projector_span_right_exA_exRightIdealS_one h, mul_matUnit_00_of_isInnerInverse_exA hZ]

/-- Projector form $Z \rho_{\mathcal{S}', \mathrm{lann}(A)}(I) = z_{1,1} E_{1,1} + E_{2,1}$. -/
theorem mul_projector_exLeftIdealS'_one_of_isInnerInverse_exA {Z : Matrix (Fin 2) (Fin 2) F}
    (h : IsCompl (exLeftIdealS' (F := F)).toAddSubgroup
      (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup)
    (hZ : IsInnerInverse exA Z) :
    Z * projector (exLeftIdealS' (F := F)).toAddSubgroup
      (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup h 1 =
      Z 0 0 • matUnit 0 0 + matUnit 1 0 := by
  rw [projector_exLeftIdealS'_elemLeftAnnihilator_exA_one h,
    mul_matUnit_00_of_isInnerInverse_exA hZ]

/-- Two-sided projection $E_{2,2} Z E_{1,1} = E_{2,1}$ for $Z \in A\{1\}$ (`main.tex:2858–2861`). -/
theorem matUnit_11_mul_mul_matUnit_00_of_isInnerInverse_exA {Z : Matrix (Fin 2) (Fin 2) F}
    (hZ : IsInnerInverse exA Z) :
    matUnit 1 1 * Z * matUnit 0 0 = matUnit 1 0 := by
  have h10 : Z 1 0 = 1 := isInnerInverse_exA_iff.mp hZ
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [h10]

/-- First two-sided projector product (`main.tex:2858–2859`). -/
theorem projector_exRightIdealS_one_mul_mul_projector_span_right_exA_one
    {Z : Matrix (Fin 2) (Fin 2) F}
    (h1 : IsCompl (exRightIdealS (F := F)).toAddSubgroup
      (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup)
    (h2 : IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup
      (exRightIdealS (F := F)).toAddSubgroup)
    (hZ : IsInnerInverse exA Z) :
    projector (exRightIdealS (F := F)).toAddSubgroup
        (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup h1 1 * Z *
      projector (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup
        (exRightIdealS (F := F)).toAddSubgroup h2 1 = matUnit 1 0 := by
  rw [projector_exRightIdealS_elemRightAnnihilator_exA_one h1,
    projector_span_right_exA_exRightIdealS_one h2,
    matUnit_11_mul_mul_matUnit_00_of_isInnerInverse_exA hZ]

/-- Second two-sided projector product (`main.tex:2859–2860`). -/
theorem projector_span_left_exA_one_mul_mul_projector_exLeftIdealS'_one
    {Z : Matrix (Fin 2) (Fin 2) F}
    (h1 : IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup
      (exLeftIdealS' (F := F)).toAddSubgroup)
    (h2 : IsCompl (exLeftIdealS' (F := F)).toAddSubgroup
      (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup)
    (hZ : IsInnerInverse exA Z) :
    projector (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup
        (exLeftIdealS' (F := F)).toAddSubgroup h1 1 * Z *
      projector (exLeftIdealS' (F := F)).toAddSubgroup
        (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup h2 1 = matUnit 1 0 := by
  rw [projector_span_left_exA_exLeftIdealS'_one h1,
    projector_exLeftIdealS'_elemLeftAnnihilator_exA_one h2,
    matUnit_11_mul_mul_matUnit_00_of_isInnerInverse_exA hZ]

/-- Third two-sided projector product (`main.tex:2860–2861`). -/
theorem projector_exRightIdealS_one_mul_mul_projector_exLeftIdealS'_one
    {Z : Matrix (Fin 2) (Fin 2) F}
    (h1 : IsCompl (exRightIdealS (F := F)).toAddSubgroup
      (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup)
    (h2 : IsCompl (exLeftIdealS' (F := F)).toAddSubgroup
      (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup)
    (hZ : IsInnerInverse exA Z) :
    projector (exRightIdealS (F := F)).toAddSubgroup
        (Ring.elemRightAnnihilator (exA (F := F))).toAddSubgroup h1 1 * Z *
      projector (exLeftIdealS' (F := F)).toAddSubgroup
        (Ring.elemLeftAnnihilator (exA (F := F))).toAddSubgroup h2 1 = matUnit 1 0 := by
  rw [projector_exRightIdealS_elemRightAnnihilator_exA_one h1,
    projector_exLeftIdealS'_elemLeftAnnihilator_exA_one h2,
    matUnit_11_mul_mul_matUnit_00_of_isInnerInverse_exA hZ]

/-- Repaired Section 7.5 perturbation formula (`main.tex:2862`): for $Z \in A\{1\}$ and any $Y$,
$(I - Z A) Y (I - A Z) = (y_{1,2} - z_{1,1} y_{2,2} - z_{2,2} y_{1,1} + z_{1,1} z_{2,2} y_{2,1})
E_{1,2}$ (with a plus sign on the last term). -/
theorem one_sub_mul_exA_mul_mul_one_sub_exA_mul {Z : Matrix (Fin 2) (Fin 2) F}
    (hZ : IsInnerInverse exA Z) (Y : Matrix (Fin 2) (Fin 2) F) :
    (1 - Z * exA) * Y * (1 - exA * Z) =
      (Y 0 1 - Z 0 0 * Y 1 1 - Z 1 1 * Y 0 0 + Z 0 0 * Z 1 1 * Y 1 0) • matUnit 0 1 := by
  have h10 : Z 1 0 = 1 := isInnerInverse_exA_iff.mp hZ
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, exA_apply, matUnit_apply]
  fin_cases i <;> fin_cases j <;> simp [h10]; ring

/-- Sign-discrepancy counterexample (`main.tex:2862`): over any field with
$\mathrm{char}(F) \neq 2$, the printed minus sign $- z_{1,1} z_{2,2} y_{2,1}$ fails for
$Z = I + E_{2,1} \in A\{1\}$ and $Y = E_{2,1}$. -/
theorem exists_isInnerInverse_exA_printed_perturbation_ne (hchar : (2 : F) ≠ 0) :
    ∃ Z Y : Matrix (Fin 2) (Fin 2) F, IsInnerInverse exA Z ∧
      (1 - Z * exA) * Y * (1 - exA * Z) ≠
        (Y 0 1 - Z 0 0 * Y 1 1 - Z 1 1 * Y 0 0 - Z 0 0 * Z 1 1 * Y 1 0) • matUnit 0 1 := by
  refine ⟨!![1, 0; 1, 1], matUnit 1 0, by rw [isInnerInverse_exA_iff]; simp, fun h ↦ ?_⟩
  have hZ : IsInnerInverse (exA (F := F)) !![1, 0; 1, 1] := by
    rw [isInnerInverse_exA_iff]; simp
  rw [one_sub_mul_exA_mul_mul_one_sub_exA_mul hZ] at h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.smul_apply, matUnit_apply, smul_eq_mul, and_self, ↓reduceIte, mul_one,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue] at h01
  norm_num at h01
  exact hchar (by rw [← one_add_one_eq_two, add_eq_zero_iff_eq_neg]; exact h01)

/-- Concrete rational specialization of `exists_isInnerInverse_exA_printed_perturbation_ne`. -/
theorem exists_isInnerInverse_exA_printed_perturbation_ne_rat :
    ∃ Z Y : Matrix (Fin 2) (Fin 2) ℚ, IsInnerInverse exA Z ∧
      (1 - Z * exA) * Y * (1 - exA * Z) ≠
        (Y 0 1 - Z 0 0 * Y 1 1 - Z 1 1 * Y 0 0 - Z 0 0 * Z 1 1 * Y 1 0) • matUnit 0 1 :=
  exists_isInnerInverse_exA_printed_perturbation_ne (by norm_num)

end InnerInverseFormulasAndNotes

/-! ### Prescribed `{1}`-inverse sets (`main.tex:2864–2887`) -/

section PrescribedInnerSets

variable {F : Type*} [Field F]

private lemma exA_isInnerInverse_matUnit_10 : IsInnerInverse (exA (F := F)) (matUnit 1 0) := by
  rw [isInnerInverse_exA_iff]; simp

private lemma isInnerInverse_exA_and_span_right_mul_eq_iff {X : Matrix (Fin 2) (Fin 2) F} :
    (IsInnerInverse exA X ∧
      Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({X * exA} : Set _) = exRightIdealS) ↔
      X 1 0 = 1 ∧ X 0 0 = 0 := by
  rw [(isInnerInverse_rprin_tfae exA X exRightIdealS).out 1 3 rfl rfl]
  refine ⟨fun ⟨_, hS, a1, y, ha1, hX⟩ ↦ ?_, fun ⟨h10, h00⟩ ↦ ?_⟩
  · subst hX
    rw [projector_exRightIdealS_one_mul_of_isInnerInverse_exA hS ha1,
      one_sub_mul_exA_mul_mul_one_sub_exA_mul ha1 y]
    simp
  · have ha1 : IsInnerInverse (exA (F := F)) (matUnit 1 0 + X 1 1 • matUnit 1 1) := by
      rw [isInnerInverse_exA_iff]; simp
    refine ⟨⟨matUnit 1 0, exA_isInnerInverse_matUnit_10⟩,
      isCompl_rightIdeal_toAddSubgroup_iff.mp isCompl_exRightIdealS_elemRightAnnihilator_exA,
      matUnit 1 0 + X 1 1 • matUnit 1 1, X 0 1 • matUnit 0 1, ha1, ?_⟩
    rw [projector_exRightIdealS_one_mul_of_isInnerInverse_exA _ ha1,
      one_sub_mul_exA_mul_mul_one_sub_exA_mul ha1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h00]

private lemma isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff {X : Matrix (Fin 2) (Fin 2) F} :
    (IsInnerInverse exA X ∧ Ring.elemLeftAnnihilator (X * exA) = exLeftIdealS') ↔
      X 1 0 = 1 ∧ X 0 0 = 0 := by
  rw [(isInnerInverse_lann_tfae exA X exLeftIdealS').out 1 3 rfl rfl]
  refine ⟨fun ⟨hT', a1, y, ha1, hX⟩ ↦ ?_, fun ⟨h10, h00⟩ ↦ ?_⟩
  · subst hX
    rw [projector_span_left_exA_one_mul_of_isInnerInverse_exA hT' ha1,
      one_sub_mul_exA_mul_mul_one_sub_exA_mul ha1 y]
    simp
  · have ha1 : IsInnerInverse (exA (F := F)) (matUnit 1 0 + X 1 1 • matUnit 1 1) := by
      rw [isInnerInverse_exA_iff]; simp
    refine ⟨isCompl_leftIdeal_toAddSubgroup_iff.mp isCompl_span_left_exA_exLeftIdealS',
      matUnit 1 0 + X 1 1 • matUnit 1 1, X 0 1 • matUnit 0 1, ha1, ?_⟩
    rw [projector_span_left_exA_one_mul_of_isInnerInverse_exA _ ha1,
      one_sub_mul_exA_mul_mul_one_sub_exA_mul ha1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h00]

private lemma isInnerInverse_exA_and_rightAnnihilator_mul_eq_iff {X : Matrix (Fin 2) (Fin 2) F} :
    (IsInnerInverse exA X ∧ Ring.elemRightAnnihilator (exA * X) = exRightIdealS) ↔
      X 1 0 = 1 ∧ X 1 1 = 0 := by
  rw [(isInnerInverse_rann_tfae exA X exRightIdealS).out 1 3 rfl rfl]
  refine ⟨fun ⟨hT, a1, y, ha1, hX⟩ ↦ ?_, fun ⟨h10, h11⟩ ↦ ?_⟩
  · subst hX
    rw [mul_projector_span_right_exA_one_of_isInnerInverse_exA hT ha1,
      one_sub_mul_exA_mul_mul_one_sub_exA_mul ha1 y]
    simp
  · have ha1 : IsInnerInverse (exA (F := F)) (X 0 0 • matUnit 0 0 + matUnit 1 0) := by
      rw [isInnerInverse_exA_iff]; simp
    refine ⟨isCompl_rightIdeal_toAddSubgroup_iff.mp isCompl_span_right_exA_exRightIdealS,
      X 0 0 • matUnit 0 0 + matUnit 1 0, X 0 1 • matUnit 0 1, ha1, ?_⟩
    rw [mul_projector_span_right_exA_one_of_isInnerInverse_exA _ ha1,
      one_sub_mul_exA_mul_mul_one_sub_exA_mul ha1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]

private lemma isInnerInverse_exA_and_span_left_mul_eq_iff {X : Matrix (Fin 2) (Fin 2) F} :
    (IsInnerInverse exA X ∧
      Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA * X} : Set _) = exLeftIdealS') ↔
      X 1 0 = 1 ∧ X 1 1 = 0 := by
  rw [(isInnerInverse_lprin_tfae exA X exLeftIdealS').out 1 3 rfl rfl]
  refine ⟨fun ⟨_, hS', a1, y, ha1, hX⟩ ↦ ?_, fun ⟨h10, h11⟩ ↦ ?_⟩
  · subst hX
    rw [mul_projector_exLeftIdealS'_one_of_isInnerInverse_exA hS' ha1,
      one_sub_mul_exA_mul_mul_one_sub_exA_mul ha1 y]
    simp
  · have ha1 : IsInnerInverse (exA (F := F)) (X 0 0 • matUnit 0 0 + matUnit 1 0) := by
      rw [isInnerInverse_exA_iff]; simp
    refine ⟨⟨matUnit 1 0, exA_isInnerInverse_matUnit_10⟩,
      isCompl_leftIdeal_toAddSubgroup_iff.mp isCompl_exLeftIdealS'_elemLeftAnnihilator_exA,
      X 0 0 • matUnit 0 0 + matUnit 1 0, X 0 1 • matUnit 0 1, ha1, ?_⟩
    rw [mul_projector_exLeftIdealS'_one_of_isInnerInverse_exA _ ha1,
      one_sub_mul_exA_mul_mul_one_sub_exA_mul ha1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]

/-- Section 7.5 (`main.tex:2864–2878`): four-way equality of doubly prescribed `{1}`-inverse sets
with $\{a E_{1,2} + E_{2,1} \mid a \in F\}$. -/
theorem exA_innerInverse_double_prescribed_sets_eq :
    let P : Set (Matrix (Fin 2) (Fin 2) F) := {X | ∃ a : F, X = a • matUnit 0 1 + matUnit 1 0}
    P = {X | IsInnerInverse exA X ∧
          Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({X * exA} : Set _) = exRightIdealS ∧
          Ring.elemRightAnnihilator (exA * X) = exRightIdealS} ∧
      P = {X | IsInnerInverse exA X ∧
          Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA * X} : Set _) = exLeftIdealS' ∧
          Ring.elemLeftAnnihilator (X * exA) = exLeftIdealS'} ∧
      P = {X | IsInnerInverse exA X ∧
          Ring.elemLeftAnnihilator (X * exA) = exLeftIdealS' ∧
          Ring.elemRightAnnihilator (exA * X) = exRightIdealS} ∧
      P = {X | IsInnerInverse exA X ∧
          Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({X * exA} : Set _) = exRightIdealS ∧
          Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA * X} : Set _) = exLeftIdealS'} := by
  have hP : ∀ X : Matrix (Fin 2) (Fin 2) F,
      (∃ a : F, X = a • matUnit 0 1 + matUnit 1 0) ↔ X 1 0 = 1 ∧ X 0 0 = 0 ∧ X 1 1 = 0 := by
    intro X
    refine ⟨by rintro ⟨a, rfl⟩; simp, fun ⟨h10, h00, h11⟩ ↦ ⟨X 0 1, ?_⟩⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h00, h11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext X <;> simp only [Set.mem_ofPred_eq, hP]
  · refine ⟨fun ⟨h10, h00, h11⟩ ↦ ?_, fun ⟨hX, h1, h2⟩ ↦ ?_⟩
    · exact ⟨(isInnerInverse_exA_and_span_right_mul_eq_iff.mpr ⟨h10, h00⟩).1,
        (isInnerInverse_exA_and_span_right_mul_eq_iff.mpr ⟨h10, h00⟩).2,
        (isInnerInverse_exA_and_rightAnnihilator_mul_eq_iff.mpr ⟨h10, h11⟩).2⟩
    · exact ⟨(isInnerInverse_exA_and_span_right_mul_eq_iff.mp ⟨hX, h1⟩).1,
        (isInnerInverse_exA_and_span_right_mul_eq_iff.mp ⟨hX, h1⟩).2,
        (isInnerInverse_exA_and_rightAnnihilator_mul_eq_iff.mp ⟨hX, h2⟩).2⟩
  · refine ⟨fun ⟨h10, h00, h11⟩ ↦ ?_, fun ⟨hX, h1, h2⟩ ↦ ?_⟩
    · exact ⟨(isInnerInverse_exA_and_span_left_mul_eq_iff.mpr ⟨h10, h11⟩).1,
        (isInnerInverse_exA_and_span_left_mul_eq_iff.mpr ⟨h10, h11⟩).2,
        (isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.mpr ⟨h10, h00⟩).2⟩
    · exact ⟨(isInnerInverse_exA_and_span_left_mul_eq_iff.mp ⟨hX, h1⟩).1,
        (isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.mp ⟨hX, h2⟩).2,
        (isInnerInverse_exA_and_span_left_mul_eq_iff.mp ⟨hX, h1⟩).2⟩
  · refine ⟨fun ⟨h10, h00, h11⟩ ↦ ?_, fun ⟨hX, h1, h2⟩ ↦ ?_⟩
    · exact ⟨(isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.mpr ⟨h10, h00⟩).1,
        (isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.mpr ⟨h10, h00⟩).2,
        (isInnerInverse_exA_and_rightAnnihilator_mul_eq_iff.mpr ⟨h10, h11⟩).2⟩
    · exact ⟨(isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.mp ⟨hX, h1⟩).1,
        (isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.mp ⟨hX, h1⟩).2,
        (isInnerInverse_exA_and_rightAnnihilator_mul_eq_iff.mp ⟨hX, h2⟩).2⟩
  · refine ⟨fun ⟨h10, h00, h11⟩ ↦ ?_, fun ⟨hX, h1, h2⟩ ↦ ?_⟩
    · exact ⟨(isInnerInverse_exA_and_span_right_mul_eq_iff.mpr ⟨h10, h00⟩).1,
        (isInnerInverse_exA_and_span_right_mul_eq_iff.mpr ⟨h10, h00⟩).2,
        (isInnerInverse_exA_and_span_left_mul_eq_iff.mpr ⟨h10, h11⟩).2⟩
    · exact ⟨(isInnerInverse_exA_and_span_right_mul_eq_iff.mp ⟨hX, h1⟩).1,
        (isInnerInverse_exA_and_span_right_mul_eq_iff.mp ⟨hX, h1⟩).2,
        (isInnerInverse_exA_and_span_left_mul_eq_iff.mp ⟨hX, h2⟩).2⟩

/-- Section 7.5 (`main.tex:2879–2883`): two-way equality for $X A F^{2 \times 2} = \mathcal{S}$
and $\mathrm{lann}(X A) = \mathcal{T}'$. -/
theorem exA_innerInverse_rprin_lann_sets_eq :
    let P : Set (Matrix (Fin 2) (Fin 2) F) :=
      {X | ∃ a b : F, X = a • matUnit 1 1 + matUnit 1 0 + b • matUnit 0 1}
    P = {X | IsInnerInverse exA X ∧
          Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({X * exA} : Set _) = exRightIdealS} ∧
      P = {X | IsInnerInverse exA X ∧ Ring.elemLeftAnnihilator (X * exA) = exLeftIdealS'} := by
  have hP : ∀ X : Matrix (Fin 2) (Fin 2) F,
      (∃ a b : F, X = a • matUnit 1 1 + matUnit 1 0 + b • matUnit 0 1) ↔
        X 1 0 = 1 ∧ X 0 0 = 0 := fun X ↦
    ⟨by rintro ⟨a, b, rfl⟩; simp, fun ⟨h10, h00⟩ ↦
      ⟨X 1 1, X 0 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h00]⟩⟩
  refine ⟨?_, ?_⟩ <;> ext X <;> simp only [Set.mem_ofPred_eq, hP]
  · exact isInnerInverse_exA_and_span_right_mul_eq_iff.symm
  · exact isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.symm

/-- Section 7.5 (`main.tex:2883–2887`): two-way equality for $\mathrm{rann}(A X) = \mathcal{T}$
and $F^{2 \times 2} A X = \mathcal{S}'$. -/
theorem exA_innerInverse_rann_lprin_sets_eq :
    let P : Set (Matrix (Fin 2) (Fin 2) F) :=
      {X | ∃ a b : F, X = a • matUnit 0 1 + matUnit 1 0 + b • matUnit 0 0}
    P = {X | IsInnerInverse exA X ∧ Ring.elemRightAnnihilator (exA * X) = exRightIdealS} ∧
      P = {X | IsInnerInverse exA X ∧
          Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA * X} : Set _) = exLeftIdealS'} := by
  have hP : ∀ X : Matrix (Fin 2) (Fin 2) F,
      (∃ a b : F, X = a • matUnit 0 1 + matUnit 1 0 + b • matUnit 0 0) ↔
        X 1 0 = 1 ∧ X 1 1 = 0 := fun X ↦
    ⟨by rintro ⟨a, b, rfl⟩; simp, fun ⟨h10, h11⟩ ↦
      ⟨X 0 1, X 0 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]⟩⟩
  refine ⟨?_, ?_⟩ <;> ext X <;> simp only [Set.mem_ofPred_eq, hP]
  · exact isInnerInverse_exA_and_rightAnnihilator_mul_eq_iff.symm
  · exact isInnerInverse_exA_and_span_left_mul_eq_iff.symm

end PrescribedInnerSets

/-! ### $\mathcal{Z}_r, \mathcal{Z}_l$ and prescribed `{2}`- and `{1,2}`-inverses (`2887–2926`) -/

section OuterAndReflexiveInverses

variable {F : Type*} [Field F]

/-- The set $\mathcal{Z}_r = \{Z \in F^{2 \times 2} \mid A Z = E_{1,1}\}$ (`main.tex:2888`). -/
def exZr : Set (Matrix (Fin 2) (Fin 2) F) := {Z | exA * Z = matUnit 0 0}

/-- Definitional unfolding of `exZr`. -/
theorem exZr_def :
    (exZr (F := F)) = {Z : Matrix (Fin 2) (Fin 2) F | exA * Z = matUnit 0 0} := (rfl)

/-- Projector characterization of `exZr` matching `main.tex:2888`. -/
theorem exZr_eq_projector
    (h : IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup
      (exRightIdealS (F := F)).toAddSubgroup) :
    (exZr (F := F)) = {Z | exA * Z =
      projector (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _)).toAddSubgroup
        (exRightIdealS (F := F)).toAddSubgroup h 1} := by
  rw [exZr_def, projector_span_right_exA_exRightIdealS_one h]

/-- Entrywise characterization of $\mathcal{Z}_r$ (`main.tex:2892–2893`). -/
@[simp, grind =]
theorem mem_exZr_iff {Z : Matrix (Fin 2) (Fin 2) F} :
    Z ∈ (exZr (F := F)) ↔ Z 1 0 = 1 ∧ Z 1 1 = 0 := by
  rw [exZr_def, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨h10, h11⟩ ↦ ?_⟩
  · exact ⟨by simpa [exA_mul_apply] using congrFun (congrFun h 0) 0,
      by simpa [exA_mul_apply] using congrFun (congrFun h 0) 1⟩
  · ext i j; rw [exA_mul_apply]; fin_cases i <;> fin_cases j <;> simp [h10, h11]

/-- The set $\mathcal{Z}_l = \{Z \in F^{2 \times 2} \mid Z A = E_{2,2}\}$ (`main.tex:2890`). -/
def exZl : Set (Matrix (Fin 2) (Fin 2) F) := {Z | Z * exA = matUnit 1 1}

/-- Definitional unfolding of `exZl`. -/
theorem exZl_def :
    (exZl (F := F)) = {Z : Matrix (Fin 2) (Fin 2) F | Z * exA = matUnit 1 1} := (rfl)

/-- Projector characterization of `exZl` matching `main.tex:2890`. -/
theorem exZl_eq_projector
    (h : IsCompl (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup
      (exLeftIdealS' (F := F)).toAddSubgroup) :
    (exZl (F := F)) = {Z | Z * exA =
      projector (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _)).toAddSubgroup
        (exLeftIdealS' (F := F)).toAddSubgroup h 1} := by
  rw [exZl_def, projector_span_left_exA_exLeftIdealS'_one h]

/-- Entrywise characterization of $\mathcal{Z}_l$ (`main.tex:2893–2894`). -/
@[simp, grind =]
theorem mem_exZl_iff {Z : Matrix (Fin 2) (Fin 2) F} :
    Z ∈ (exZl (F := F)) ↔ Z 0 0 = 0 ∧ Z 1 0 = 1 := by
  rw [exZl_def, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h10⟩ ↦ ?_⟩
  · exact ⟨by simpa [mul_exA_apply] using congrFun (congrFun h 0) 1,
      by simpa [mul_exA_apply] using congrFun (congrFun h 1) 1⟩
  · ext i j; rw [mul_exA_apply]; fin_cases i <;> fin_cases j <;> simp [h00, h10]

/-- Section 7.5 (`main.tex:2891`): $\mathcal{Z}_r \cap \mathcal{Z}_l \subseteq A\{1\}$. -/
theorem exZr_inter_exZl_subset_innerInverse :
    (exZr (F := F)) ∩ exZl ⊆ {Z | IsInnerInverse exA Z} := by
  intro Z ⟨hZr, _⟩
  rw [Set.mem_ofPred_eq, isInnerInverse_exA_iff]
  exact (mem_exZr_iff.mp hZr).1

/-- Section 7.5 (`main.tex:2895–2896`): $A \mathcal{S} = A F^{2 \times 2}$. -/
theorem leftMulRightIdeal_exA_exRightIdealS :
    leftMulRightIdeal (exA (F := F)) exRightIdealS =
      Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({exA} : Set _) := by
  ext X; rw [mem_leftMulRightIdeal_iff, mem_span_right_exA_iff]
  refine ⟨fun ⟨S, _, hS⟩ ↦ by subst hS; rw [exA_mul_apply, exA_mul_apply]; simp,
    fun ⟨h10, h11⟩ ↦ ?_⟩
  refine ⟨!![0, 0; X 0 0, X 0 1], by simp, ?_⟩
  ext i j; rw [exA_mul_apply]; fin_cases i <;> fin_cases j <;> simp [h10, h11]

/-- Section 7.5 (`main.tex:2897`): $\mathcal{S}' A = F^{2 \times 2} A$. -/
theorem rightMulLeftIdeal_exLeftIdealS'_exA :
    rightMulLeftIdeal (exLeftIdealS' (F := F)) exA =
      Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA} : Set _) := by
  ext X; rw [mem_rightMulLeftIdeal_iff, mem_span_left_exA_iff]
  refine ⟨fun ⟨S, _, hS⟩ ↦ by subst hS; rw [mul_exA_apply, mul_exA_apply]; simp,
    fun ⟨h00, h10⟩ ↦ ?_⟩
  refine ⟨!![X 0 1, 0; X 1 1, 0], by simp, ?_⟩
  ext i j; rw [mul_exA_apply]; fin_cases i <;> fin_cases j <;> simp [h00, h10]

/-- Section 7.5 (`main.tex:2897–2898`): $\mathrm{rann}(\mathcal{S}') = \mathcal{T}$. -/
theorem rightAnnihilator_exLeftIdealS' :
    Ring.rightAnnihilator (R := Matrix (Fin 2) (Fin 2) F) (exLeftIdealS' (F := F) : Set _) =
      (exRightIdealS (F := F)) := by
  ext X; rw [Ring.mem_rightAnnihilator, mem_exRightIdealS_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h01⟩ S hS ↦ ?_⟩
  · have hE : (matUnit (F := F) 0 0) ∈ (exLeftIdealS' (F := F) : Set _) := by simp
    exact ⟨by simpa [Matrix.mul_apply] using congrFun (congrFun (h _ hE) 0) 0,
      by simpa [Matrix.mul_apply] using congrFun (congrFun (h _ hE) 0) 1⟩
  · rw [SetLike.mem_coe, mem_exLeftIdealS'_iff] at hS
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h00, h01, hS.1, hS.2]

/-- Section 7.5 (`main.tex:2898–2899`): $\mathrm{lann}(\mathcal{S}) = \mathcal{T}'$. -/
theorem leftAnnihilator_exRightIdealS :
    Ring.leftAnnihilator (R := Matrix (Fin 2) (Fin 2) F) (exRightIdealS (F := F) : Set _) =
      (exLeftIdealS' (F := F)) := by
  ext X; rw [Ring.mem_leftAnnihilator, mem_exLeftIdealS'_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h11⟩ S hS ↦ ?_⟩
  · have hE : (matUnit (F := F) 1 1) ∈ (exRightIdealS (F := F) : Set _) := by simp
    exact ⟨by simpa [Matrix.mul_apply] using congrFun (congrFun (h _ hE) 0) 1,
      by simpa [Matrix.mul_apply] using congrFun (congrFun (h _ hE) 1) 1⟩
  · rw [SetLike.mem_coe, mem_exRightIdealS_iff] at hS
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h01, h11, hS.1, hS.2]

private lemma span_right_matUnit_10 :
    Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({matUnit 1 0} : Set _) = exRightIdealS := by
  ext X; rw [mem_span_singleton_right_iff, mem_exRightIdealS_iff]
  refine ⟨fun ⟨Y, hY⟩ ↦ by subst hY; constructor <;> simp [Matrix.mul_apply], fun ⟨h00, h01⟩ ↦ ?_⟩
  refine ⟨!![X 1 0, X 1 1; 0, 0], ?_⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [h00, h01]

private lemma span_left_matUnit_10 :
    Submodule.span (Matrix (Fin 2) (Fin 2) F) ({matUnit 1 0} : Set _) = exLeftIdealS' := by
  ext X; rw [mem_span_singleton_left_iff, mem_exLeftIdealS'_iff]
  refine ⟨fun ⟨Y, hY⟩ ↦ by subst hY; constructor <;> simp [Matrix.mul_apply], fun ⟨h01, h11⟩ ↦ ?_⟩
  refine ⟨!![0, X 0 0; 0, X 1 0], ?_⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [h01, h11]

private lemma elemRightAnnihilator_matUnit_10 :
    Ring.elemRightAnnihilator (matUnit (F := F) 1 0) = exRightIdealS := by
  rw [← rightAnnihilator_span_singleton_left, span_left_matUnit_10, rightAnnihilator_exLeftIdealS']

private lemma elemLeftAnnihilator_matUnit_10 :
    Ring.elemLeftAnnihilator (matUnit (F := F) 1 0) = exLeftIdealS' := by
  rw [← leftAnnihilator_span_singleton_right, span_right_matUnit_10, leftAnnihilator_exRightIdealS]

private lemma isOuterInverse_exA_matUnit_10 : IsOuterInverse (exA (F := F)) (matUnit 1 0) := by
  rw [isOuterInverse_exA_iff]; simp

/-- Section 7.5 (`main.tex:2899–2912`): $E_{2,1}$ is the unique prescribed
`IsOuterRprinRannInverse` of $A$ for $(\mathcal{S}, \mathcal{T})$. -/
theorem isOuterRprinRannInverse_exA_matUnit_10 :
    IsOuterRprinRannInverse (exA (F := F)) exRightIdealS exRightIdealS (matUnit 1 0) := by
  rw [isOuterRprinRannInverse_def]
  exact ⟨isOuterInverse_exA_matUnit_10, span_right_matUnit_10, elemRightAnnihilator_matUnit_10⟩

/-- Chosen-witness equality $A^{(2)}_{\mathrm{rprin}=\mathcal{S}, \mathrm{rann}=\mathcal{T}} =
E_{2,1}$ (`main.tex:2907–2910`). -/
theorem outerRprinRannInverse_exA_eq :
    outerRprinRannInverse (exA (F := F)) exRightIdealS exRightIdealS = matUnit 1 0 :=
  isOuterRprinRannInverse_exA_matUnit_10.eq_outerRprinRannInverse.symm

/-- Intersection membership $A^{(2)}_{\mathrm{rprin}=\mathcal{S}, \mathrm{rann}=\mathcal{T}} \in
\mathcal{S} \cap \mathcal{Z}_r$ (`main.tex:2900–2901`). -/
theorem outerRprinRannInverse_exA_mem :
    outerRprinRannInverse (exA (F := F)) exRightIdealS exRightIdealS ∈
      (exRightIdealS (F := F) : Set _) ∩ exZr := by
  rw [outerRprinRannInverse_exA_eq]; simp

/-- Section 7.5 (`main.tex:2902–2910`): $E_{2,1}$ is the unique prescribed
`IsOuterLprinLannInverse` of $A$ for $(\mathcal{S}', \mathcal{T}')$. -/
theorem isOuterLprinLannInverse_exA_matUnit_10 :
    IsOuterLprinLannInverse (exA (F := F)) exLeftIdealS' exLeftIdealS' (matUnit 1 0) := by
  rw [isOuterLprinLannInverse_def]
  exact ⟨isOuterInverse_exA_matUnit_10, span_left_matUnit_10, elemLeftAnnihilator_matUnit_10⟩

/-- Chosen-witness equality $A^{(2)}_{\mathrm{lprin}=\mathcal{S}', \mathrm{lann}=\mathcal{T}'} =
E_{2,1}$ (`main.tex:2907–2910`). -/
theorem outerLprinLannInverse_exA_eq :
    outerLprinLannInverse (exA (F := F)) exLeftIdealS' exLeftIdealS' = matUnit 1 0 :=
  isOuterLprinLannInverse_exA_matUnit_10.eq_outerLprinLannInverse.symm

/-- Intersection membership $A^{(2)}_{\mathrm{lprin}=\mathcal{S}', \mathrm{lann}=\mathcal{T}'} \in
\mathcal{S}' \cap \mathcal{Z}_l$ (`main.tex:2902–2904`). -/
theorem outerLprinLannInverse_exA_mem :
    outerLprinLannInverse (exA (F := F)) exLeftIdealS' exLeftIdealS' ∈
      (exLeftIdealS' (F := F) : Set _) ∩ exZl := by
  rw [outerLprinLannInverse_exA_eq]; simp

/-- Section 7.5 (`main.tex:2904–2910`): $E_{2,1}$ is the unique prescribed
`IsOuterRprinLprinInverse` of $A$ for $(\mathcal{S}, \mathcal{S}')$. -/
theorem isOuterRprinLprinInverse_exA_matUnit_10 :
    IsOuterRprinLprinInverse (exA (F := F)) exRightIdealS exLeftIdealS' (matUnit 1 0) := by
  rw [isOuterRprinLprinInverse_def]
  exact ⟨isOuterInverse_exA_matUnit_10, span_right_matUnit_10, span_left_matUnit_10⟩

/-- Chosen-witness equality $A^{(2)}_{\mathrm{rprin}=\mathcal{S}, \mathrm{lprin}=\mathcal{S}'} =
E_{2,1}$ (`main.tex:2907–2910`). -/
theorem outerRprinLprinInverse_exA_eq :
    outerRprinLprinInverse (exA (F := F)) exRightIdealS exLeftIdealS' = matUnit 1 0 :=
  isOuterRprinLprinInverse_exA_matUnit_10.eq_outerRprinLprinInverse.symm

/-- Intersection membership $A^{(2)}_{\mathrm{rprin}=\mathcal{S}, \mathrm{lprin}=\mathcal{S}'} \in
\mathcal{S} \cap \mathcal{S}' \cap \mathcal{Z}_r \cap \mathcal{Z}_l$ (`main.tex:2905–2907`). -/
theorem outerRprinLprinInverse_exA_mem :
    outerRprinLprinInverse (exA (F := F)) exRightIdealS exLeftIdealS' ∈
      (exRightIdealS (F := F) : Set _) ∩ (exLeftIdealS' (F := F) : Set _) ∩ exZr ∩ exZl := by
  rw [outerRprinLprinInverse_exA_eq]; simp

/-- Section 7.5 (`main.tex:2910–2912`): $E_{2,1}$ is the unique prescribed
`IsOuterRannLannInverse` of $A$ for $(\mathcal{T}, \mathcal{T}')$. -/
theorem isOuterRannLannInverse_exA_matUnit_10 :
    IsOuterRannLannInverse (exA (F := F)) exRightIdealS exLeftIdealS' (matUnit 1 0) := by
  rw [isOuterRannLannInverse_def]
  exact ⟨isOuterInverse_exA_matUnit_10, elemRightAnnihilator_matUnit_10,
    elemLeftAnnihilator_matUnit_10⟩

/-- Chosen-witness equality $A^{(2)}_{\mathrm{lann}=\mathcal{T}', \mathrm{rann}=\mathcal{T}} =
E_{2,1}$ (`main.tex:2911–2912`). -/
theorem outerRannLannInverse_exA_eq :
    outerRannLannInverse (exA (F := F)) exRightIdealS exLeftIdealS' = matUnit 1 0 :=
  isOuterRannLannInverse_exA_matUnit_10.eq_outerRannLannInverse.symm

/-- Section 7.5 (`main.tex:2914–2919`): $E_{2,1}$ is the unique prescribed
`IsReflexiveRprinRannInverse` of $A$ for $(\mathcal{S}, \mathcal{T})$. -/
theorem isReflexiveRprinRannInverse_exA_matUnit_10 :
    IsReflexiveRprinRannInverse (exA (F := F)) exRightIdealS exRightIdealS (matUnit 1 0) := by
  rw [isReflexiveRprinRannInverse_def]
  exact ⟨isOuterRprinRannInverse_exA_matUnit_10, exA_isInnerInverse_matUnit_10⟩

/-- Chosen-witness equality $A^{(1,2)}_{\mathrm{rprin}=\mathcal{S}, \mathrm{rann}=\mathcal{T}} =
E_{2,1}$ (`main.tex:2915–2916`). -/
theorem reflexiveRprinRannInverse_exA_eq :
    reflexiveRprinRannInverse (exA (F := F)) exRightIdealS exRightIdealS = matUnit 1 0 :=
  isReflexiveRprinRannInverse_exA_matUnit_10.eq_reflexiveRprinRannInverse.symm

/-- Section 7.5 (`main.tex:2914–2919`): $E_{2,1}$ is the unique prescribed
`IsReflexiveLprinLannInverse` of $A$ for $(\mathcal{S}', \mathcal{T}')$. -/
theorem isReflexiveLprinLannInverse_exA_matUnit_10 :
    IsReflexiveLprinLannInverse (exA (F := F)) exLeftIdealS' exLeftIdealS' (matUnit 1 0) := by
  rw [isReflexiveLprinLannInverse_def]
  exact ⟨isOuterLprinLannInverse_exA_matUnit_10, exA_isInnerInverse_matUnit_10⟩

/-- Chosen-witness equality $A^{(1,2)}_{\mathrm{lprin}=\mathcal{S}', \mathrm{lann}=\mathcal{T}'} =
E_{2,1}$ (`main.tex:2916–2917`). -/
theorem reflexiveLprinLannInverse_exA_eq :
    reflexiveLprinLannInverse (exA (F := F)) exLeftIdealS' exLeftIdealS' = matUnit 1 0 :=
  isReflexiveLprinLannInverse_exA_matUnit_10.eq_reflexiveLprinLannInverse.symm

/-- Section 7.5 (`main.tex:2914–2919`): $E_{2,1}$ is the unique prescribed
`IsReflexiveRprinLprinInverse` of $A$ for $(\mathcal{S}, \mathcal{S}')$. -/
theorem isReflexiveRprinLprinInverse_exA_matUnit_10 :
    IsReflexiveRprinLprinInverse (exA (F := F)) exRightIdealS exLeftIdealS' (matUnit 1 0) := by
  rw [isReflexiveRprinLprinInverse_def]
  exact ⟨isOuterRprinLprinInverse_exA_matUnit_10, exA_isInnerInverse_matUnit_10⟩

/-- Chosen-witness equality $A^{(1,2)}_{\mathrm{rprin}=\mathcal{S}, \mathrm{lprin}=\mathcal{S}'} =
E_{2,1}$ (`main.tex:2917–2918`). -/
theorem reflexiveRprinLprinInverse_exA_eq :
    reflexiveRprinLprinInverse (exA (F := F)) exRightIdealS exLeftIdealS' = matUnit 1 0 :=
  isReflexiveRprinLprinInverse_exA_matUnit_10.eq_reflexiveRprinLprinInverse.symm

/-- Section 7.5 (`main.tex:2914–2919`): $E_{2,1}$ is the unique prescribed
`IsReflexiveRannLannInverse` of $A$ for $(\mathcal{T}, \mathcal{T}')$. -/
theorem isReflexiveRannLannInverse_exA_matUnit_10 :
    IsReflexiveRannLannInverse (exA (F := F)) exRightIdealS exLeftIdealS' (matUnit 1 0) := by
  rw [isReflexiveRannLannInverse_def]
  exact ⟨isOuterRannLannInverse_exA_matUnit_10, exA_isInnerInverse_matUnit_10⟩

/-- Chosen-witness equality $A^{(1,2)}_{\mathrm{lann}=\mathcal{T}', \mathrm{rann}=\mathcal{T}} =
E_{2,1}$ (`main.tex:2918–2919`). -/
theorem reflexiveRannLannInverse_exA_eq :
    reflexiveRannLannInverse (exA (F := F)) exRightIdealS exLeftIdealS' = matUnit 1 0 :=
  isReflexiveRannLannInverse_exA_matUnit_10.eq_reflexiveRannLannInverse.symm

/-- Section 7.5 (`main.tex:2919–2922`): single-prescribed `{1,2}`-inverse sets
$\{E_{2,1} + a E_{2,2} \mid a \in F\}$. -/
theorem exA_semigroupInverse_rprin_lann_sets_eq :
    let P : Set (Matrix (Fin 2) (Fin 2) F) := {X | ∃ a : F, X = matUnit 1 0 + a • matUnit 1 1}
    P = {X | IsSemigroupInverse exA X ∧
          Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({X * exA} : Set _) = exRightIdealS} ∧
      P = {X | IsSemigroupInverse exA X ∧ Ring.elemLeftAnnihilator (X * exA) = exLeftIdealS'} := by
  have hP : ∀ X : Matrix (Fin 2) (Fin 2) F,
      (∃ a : F, X = matUnit 1 0 + a • matUnit 1 1) ↔ X 1 0 = 1 ∧ X 0 0 = 0 ∧ X 0 1 = 0 := fun X ↦
    ⟨by rintro ⟨a, rfl⟩; simp, fun ⟨h10, h00, h01⟩ ↦
      ⟨X 1 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h00, h01]⟩⟩
  refine ⟨?_, ?_⟩ <;> ext X <;> simp only [Set.mem_ofPred_eq, hP]
  · refine ⟨fun ⟨h10, h00, h01⟩ ↦ ⟨isSemigroupInverse_exA_iff.mpr ⟨h10, by simp [h00, h01]⟩,
      (isInnerInverse_exA_and_span_right_mul_eq_iff.mpr ⟨h10, h00⟩).2⟩, fun ⟨hX, hS⟩ ↦ ?_⟩
    have h1 := isSemigroupInverse_exA_iff.mp hX
    have h2 := isInnerInverse_exA_and_span_right_mul_eq_iff.mp
      ⟨(isSemigroupInverse_iff_inner_outer.mp hX).1, hS⟩
    exact ⟨h1.1, h2.2, by simpa [h2.2] using h1.2⟩
  · refine ⟨fun ⟨h10, h00, h01⟩ ↦ ⟨isSemigroupInverse_exA_iff.mpr ⟨h10, by simp [h00, h01]⟩,
      (isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.mpr ⟨h10, h00⟩).2⟩, fun ⟨hX, hT⟩ ↦ ?_⟩
    have h1 := isSemigroupInverse_exA_iff.mp hX
    have h2 := isInnerInverse_exA_and_leftAnnihilator_mul_eq_iff.mp
      ⟨(isSemigroupInverse_iff_inner_outer.mp hX).1, hT⟩
    exact ⟨h1.1, h2.2, by simpa [h2.2] using h1.2⟩

/-- Section 7.5 (`main.tex:2922–2926`): single-prescribed `{1,2}`-inverse sets
$\{a E_{1,1} + E_{2,1} \mid a \in F\}$. -/
theorem exA_semigroupInverse_rann_lprin_sets_eq :
    let P : Set (Matrix (Fin 2) (Fin 2) F) := {X | ∃ a : F, X = a • matUnit 0 0 + matUnit 1 0}
    P = {X | IsSemigroupInverse exA X ∧ Ring.elemRightAnnihilator (exA * X) = exRightIdealS} ∧
      P = {X | IsSemigroupInverse exA X ∧
          Submodule.span (Matrix (Fin 2) (Fin 2) F) ({exA * X} : Set _) = exLeftIdealS'} := by
  have hP : ∀ X : Matrix (Fin 2) (Fin 2) F,
      (∃ a : F, X = a • matUnit 0 0 + matUnit 1 0) ↔ X 1 0 = 1 ∧ X 1 1 = 0 ∧ X 0 1 = 0 := fun X ↦
    ⟨by rintro ⟨a, rfl⟩; simp, fun ⟨h10, h11, h01⟩ ↦
      ⟨X 0 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11, h01]⟩⟩
  refine ⟨?_, ?_⟩ <;> ext X <;> simp only [Set.mem_ofPred_eq, hP]
  · refine ⟨fun ⟨h10, h11, h01⟩ ↦ ⟨isSemigroupInverse_exA_iff.mpr ⟨h10, by simp [h11, h01]⟩,
      (isInnerInverse_exA_and_rightAnnihilator_mul_eq_iff.mpr ⟨h10, h11⟩).2⟩, fun ⟨hX, hT⟩ ↦ ?_⟩
    have h1 := isSemigroupInverse_exA_iff.mp hX
    have h2 := isInnerInverse_exA_and_rightAnnihilator_mul_eq_iff.mp
      ⟨(isSemigroupInverse_iff_inner_outer.mp hX).1, hT⟩
    exact ⟨h1.1, h2.2, by simpa [h2.2] using h1.2⟩
  · refine ⟨fun ⟨h10, h11, h01⟩ ↦ ⟨isSemigroupInverse_exA_iff.mpr ⟨h10, by simp [h11, h01]⟩,
      (isInnerInverse_exA_and_span_left_mul_eq_iff.mpr ⟨h10, h11⟩).2⟩, fun ⟨hX, hS⟩ ↦ ?_⟩
    have h1 := isSemigroupInverse_exA_iff.mp hX
    have h2 := isInnerInverse_exA_and_span_left_mul_eq_iff.mp
      ⟨(isSemigroupInverse_iff_inner_outer.mp hX).1, hS⟩
    exact ⟨h1.1, h2.2, by simpa [h2.2] using h1.2⟩

end OuterAndReflexiveInverses

/-! ### Generator sets for $B, C$ and Drazin's Example 2.5 family (`main.tex:2928–2950`) -/

section GeneratorSetsAndDrazinFamily

variable {F : Type*} [Field F]

/-- Section 7.5 (`main.tex:2928–2931`): matrices $B$ generating $\mathcal{S} = B F^{2 \times 2}$
or $\mathcal{T}' = \mathrm{lann}(B)$. -/
theorem exRightIdealS_gen_sets_eq :
    {B : Matrix (Fin 2) (Fin 2) F |
        exRightIdealS = Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({B} : Set _)} =
      {B : Matrix (Fin 2) (Fin 2) F | exLeftIdealS' = Ring.elemLeftAnnihilator B} ∧
    {B : Matrix (Fin 2) (Fin 2) F |
        exRightIdealS = Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({B} : Set _)} =
      {B : Matrix (Fin 2) (Fin 2) F | B 0 0 = 0 ∧ B 0 1 = 0 ∧ (B 1 0 ≠ 0 ∨ B 1 1 ≠ 0)} := by
  have h1 : ∀ B : Matrix (Fin 2) (Fin 2) F,
      (exRightIdealS = Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({B} : Set _)) ↔
        B 0 0 = 0 ∧ B 0 1 = 0 ∧ (B 1 0 ≠ 0 ∨ B 1 1 ≠ 0) := by
    intro B; refine ⟨fun h ↦ ?_, fun ⟨h00, h01, hne⟩ ↦ ?_⟩
    · have hB : B ∈ (exRightIdealS (F := F)) := h ▸ Submodule.subset_span rfl
      rw [mem_exRightIdealS_iff] at hB; refine ⟨hB.1, hB.2, ?_⟩
      by_contra h0; push Not at h0
      have hB0 : B = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hB.1, hB.2, h0.1, h0.2]
      have h10 : (matUnit (F := F) 1 0) ∈
          Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({B} : Set _) := by
        rw [← h, mem_exRightIdealS_iff]; simp
      obtain ⟨Y, hY⟩ := mem_span_singleton_right_iff.mp h10
      rw [hB0, zero_mul] at hY; simpa using congrFun (congrFun hY 1) 0
    · ext X; rw [mem_exRightIdealS_iff, mem_span_singleton_right_iff]
      refine ⟨fun ⟨hX00, hX01⟩ ↦ ?_, fun ⟨Y, hY⟩ ↦ by
        subst hY; constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]⟩
      rcases hne with h10 | h11
      · refine ⟨!![(B 1 0)⁻¹ * X 1 0, (B 1 0)⁻¹ * X 1 1; 0, 0], ?_⟩
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [h00, h01, hX00, hX01, mul_inv_cancel_left₀ h10]
      · refine ⟨!![0, 0; (B 1 1)⁻¹ * X 1 0, (B 1 1)⁻¹ * X 1 1], ?_⟩
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [h00, h01, hX00, hX01, mul_inv_cancel_left₀ h11]
  have h2 : ∀ B : Matrix (Fin 2) (Fin 2) F,
      (exLeftIdealS' = Ring.elemLeftAnnihilator B) ↔
        B 0 0 = 0 ∧ B 0 1 = 0 ∧ (B 1 0 ≠ 0 ∨ B 1 1 ≠ 0) := by
    intro B; refine ⟨fun h ↦ ?_, fun ⟨h00, h01, hne⟩ ↦ ?_⟩
    · have hE00 : (matUnit (F := F) 0 0) ∈ Ring.elemLeftAnnihilator B := by
        rw [← h, mem_exLeftIdealS'_iff]; simp
      rw [Ring.mem_leftAnnihilator_iff] at hE00
      have hB00 : B 0 0 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hE00 0) 0
      have hB01 : B 0 1 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hE00 0) 1
      refine ⟨hB00, hB01, ?_⟩; by_contra h0; push Not at h0
      have hB0 : B = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hB00, hB01, h0.1, h0.2]
      have hE01 : (matUnit (F := F) 0 1) ∈ (exLeftIdealS' (F := F)) := by
        rw [h, Ring.mem_leftAnnihilator_iff, hB0, mul_zero]
      rw [mem_exLeftIdealS'_iff] at hE01; simp at hE01
    · ext M; rw [mem_exLeftIdealS'_iff, Ring.mem_leftAnnihilator_iff]
      refine ⟨fun ⟨hM01, hM11⟩ ↦ ?_, fun hMB ↦ ?_⟩
      · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [h00, h01, hM01, hM11]
      · rcases hne with h10 | h11
        · exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two, h00, h10] using
              congrFun (congrFun hMB 0) 0,
            by simpa [Matrix.mul_apply, Fin.sum_univ_two, h00, h10] using
              congrFun (congrFun hMB 1) 0⟩
        · exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] using
              congrFun (congrFun hMB 0) 1,
            by simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] using
              congrFun (congrFun hMB 1) 1⟩
  refine ⟨?_, ?_⟩ <;> ext B <;> simp only [Set.mem_ofPred_eq, h1, h2]

/-- Section 7.5 (`main.tex:2931–2934`): matrices $C$ generating $\mathcal{T} = \mathrm{rann}(C)$
or $\mathcal{S}' = F^{2 \times 2} C$. -/
theorem exLeftIdealS'_gen_sets_eq :
    {C : Matrix (Fin 2) (Fin 2) F | exRightIdealS = Ring.elemRightAnnihilator C} =
      {C : Matrix (Fin 2) (Fin 2) F |
        exLeftIdealS' = Submodule.span (Matrix (Fin 2) (Fin 2) F) ({C} : Set _)} ∧
    {C : Matrix (Fin 2) (Fin 2) F | exRightIdealS = Ring.elemRightAnnihilator C} =
      {C : Matrix (Fin 2) (Fin 2) F | C 0 1 = 0 ∧ C 1 1 = 0 ∧ (C 0 0 ≠ 0 ∨ C 1 0 ≠ 0)} := by
  have h1 : ∀ C : Matrix (Fin 2) (Fin 2) F,
      (exRightIdealS = Ring.elemRightAnnihilator C) ↔
        C 0 1 = 0 ∧ C 1 1 = 0 ∧ (C 0 0 ≠ 0 ∨ C 1 0 ≠ 0) := by
    intro C; refine ⟨fun h ↦ ?_, fun ⟨h01, h11, hne⟩ ↦ ?_⟩
    · have hE11 : (matUnit (F := F) 1 1) ∈ Ring.elemRightAnnihilator C := by
        rw [← h, mem_exRightIdealS_iff]; simp
      rw [Ring.mem_rightAnnihilator_iff] at hE11
      have hC01 : C 0 1 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hE11 0) 1
      have hC11 : C 1 1 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hE11 1) 1
      refine ⟨hC01, hC11, ?_⟩; by_contra h0; push Not at h0
      have hC0 : C = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hC01, hC11, h0.1, h0.2]
      have hE00 : (matUnit (F := F) 0 0) ∈ (exRightIdealS (F := F)) := by
        rw [h, Ring.mem_rightAnnihilator_iff, hC0, zero_mul]
      rw [mem_exRightIdealS_iff] at hE00; simp at hE00
    · ext M; rw [mem_exRightIdealS_iff, Ring.mem_rightAnnihilator_iff]
      refine ⟨fun ⟨hM00, hM01⟩ ↦ ?_, fun hCM ↦ ?_⟩
      · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [h01, h11, hM00, hM01]
      · rcases hne with h00 | h10
        · exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h00] using
              congrFun (congrFun hCM 0) 0,
            by simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h00] using
              congrFun (congrFun hCM 0) 1⟩
        · exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two, h11, h10] using
              congrFun (congrFun hCM 1) 0,
            by simpa [Matrix.mul_apply, Fin.sum_univ_two, h11, h10] using
              congrFun (congrFun hCM 1) 1⟩
  have h2 : ∀ C : Matrix (Fin 2) (Fin 2) F,
      (exLeftIdealS' = Submodule.span (Matrix (Fin 2) (Fin 2) F) ({C} : Set _)) ↔
        C 0 1 = 0 ∧ C 1 1 = 0 ∧ (C 0 0 ≠ 0 ∨ C 1 0 ≠ 0) := by
    intro C; refine ⟨fun h ↦ ?_, fun ⟨h01, h11, hne⟩ ↦ ?_⟩
    · have hC : C ∈ (exLeftIdealS' (F := F)) := h ▸ Submodule.subset_span rfl
      rw [mem_exLeftIdealS'_iff] at hC; refine ⟨hC.1, hC.2, ?_⟩
      by_contra h0; push Not at h0
      have hC0 : C = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hC.1, hC.2, h0.1, h0.2]
      have h00 : (matUnit (F := F) 0 0) ∈
          Submodule.span (Matrix (Fin 2) (Fin 2) F) ({C} : Set _) := by
        rw [← h, mem_exLeftIdealS'_iff]; simp
      obtain ⟨Y, hY⟩ := mem_span_singleton_left_iff.mp h00
      rw [hC0, mul_zero] at hY; simpa using congrFun (congrFun hY 0) 0
    · ext X; rw [mem_exLeftIdealS'_iff, mem_span_singleton_left_iff]
      refine ⟨fun ⟨hX01, hX11⟩ ↦ ?_, fun ⟨Y, hY⟩ ↦ by
        subst hY; constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11]⟩
      rcases hne with h00 | h10
      · refine ⟨!![X 0 0 * (C 0 0)⁻¹, 0; X 1 0 * (C 0 0)⁻¹, 0], ?_⟩
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [h01, h11, hX01, hX11, inv_mul_cancel_right₀ h00]
      · refine ⟨!![0, X 0 0 * (C 1 0)⁻¹; 0, X 1 0 * (C 1 0)⁻¹], ?_⟩
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [h01, h11, hX01, hX11, inv_mul_cancel_right₀ h10]
  refine ⟨?_, ?_⟩ <;> ext C <;> simp only [Set.mem_ofPred_eq, h1, h2]

/-- Drazin's Example 2.5 matrix $B = (\lambda, 1)^t (\alpha, \beta)$ (`main.tex:2946`). -/
def drazinExB (lam alpha beta : F) : Matrix (Fin 2) (Fin 2) F :=
  !![lam * alpha, lam * beta; alpha, beta]

/-- Definitional unfolding of `drazinExB`. -/
theorem drazinExB_def (lam alpha beta : F) :
    drazinExB lam alpha beta = !![lam * alpha, lam * beta; alpha, beta] := (rfl)

/-- Rank-one outer-product form of `drazinExB` (`main.tex:2946`). -/
theorem drazinExB_eq_vecMulVec (lam alpha beta : F) :
    drazinExB lam alpha beta = Matrix.vecMulVec ![lam, 1] ![alpha, beta] := by
  ext i j; rw [drazinExB_def, Matrix.vecMulVec_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Drazin's Example 2.5 matrix $C = (\gamma, \delta)^t (1, \mu)$ (`main.tex:2946`). -/
def drazinExC (gamma delta mu : F) : Matrix (Fin 2) (Fin 2) F :=
  !![gamma, gamma * mu; delta, delta * mu]

/-- Definitional unfolding of `drazinExC`. -/
theorem drazinExC_def (gamma delta mu : F) :
    drazinExC gamma delta mu = !![gamma, gamma * mu; delta, delta * mu] := (rfl)

/-- Rank-one outer-product form of `drazinExC` (`main.tex:2946`). -/
theorem drazinExC_eq_vecMulVec (gamma delta mu : F) :
    drazinExC gamma delta mu = Matrix.vecMulVec ![gamma, delta] ![1, mu] := by
  ext i j; rw [drazinExC_def, Matrix.vecMulVec_apply]; fin_cases i <;> fin_cases j <;> simp

/-- The corresponding $(B, C)$-inverse $X = \begin{pmatrix} \lambda & \lambda \mu \\ 1 & \mu
\end{pmatrix}$ of $A = E_{1,2}$ in Drazin's Example 2.5 family. -/
def drazinExX (lam mu : F) : Matrix (Fin 2) (Fin 2) F := !![lam, lam * mu; 1, mu]

/-- Definitional unfolding of `drazinExX`. -/
theorem drazinExX_def (lam mu : F) : drazinExX lam mu = !![lam, lam * mu; 1, mu] := (rfl)

private lemma span_right_drazinExX_eq {lam alpha beta mu : F} (hB : alpha ≠ 0 ∨ beta ≠ 0) :
    Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({drazinExX lam mu} : Set _) =
      Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({drazinExB lam alpha beta} : Set _) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_right_iff]
    rcases hB with ha | hb
    · refine ⟨!![alpha⁻¹, alpha⁻¹ * mu; 0, 0], ?_⟩
      ext i j; rw [drazinExB_def, drazinExX_def, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [mul_assoc, mul_inv_cancel₀ ha, mul_inv_cancel_left₀ ha]
    · refine ⟨!![0, 0; beta⁻¹, beta⁻¹ * mu], ?_⟩
      ext i j; rw [drazinExB_def, drazinExX_def, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [mul_assoc, mul_inv_cancel₀ hb, mul_inv_cancel_left₀ hb]
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_right_iff]
    refine ⟨!![alpha, beta; 0, 0], ?_⟩
    ext i j; rw [drazinExB_def, drazinExX_def, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

private lemma span_left_drazinExX_eq {lam gamma delta mu : F} (hC : gamma ≠ 0 ∨ delta ≠ 0) :
    Submodule.span (Matrix (Fin 2) (Fin 2) F) ({drazinExX lam mu} : Set _) =
      Submodule.span (Matrix (Fin 2) (Fin 2) F) ({drazinExC gamma delta mu} : Set _) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_left_iff]
    rcases hC with hg | hd
    · refine ⟨!![lam * gamma⁻¹, 0; gamma⁻¹, 0], ?_⟩
      ext i j; rw [drazinExC_def, drazinExX_def, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [mul_assoc, inv_mul_cancel₀ hg, inv_mul_cancel_left₀ hg]
    · refine ⟨!![0, lam * delta⁻¹; 0, delta⁻¹], ?_⟩
      ext i j; rw [drazinExC_def, drazinExX_def, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [mul_assoc, inv_mul_cancel₀ hd, inv_mul_cancel_left₀ hd]
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_left_iff]
    refine ⟨!![0, gamma; 0, delta], ?_⟩
    ext i j; rw [drazinExC_def, drazinExX_def, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

/-- Section 7.5 (`main.tex:2944–2950`): in Drazin's Example 2.5 family, `drazinExX lam mu` is the
unique prescribed `{2}`-inverse with `rprin = B R` and `lprin = R C`. -/
theorem isOuterRprinLprinInverse_exA_drazin {lam alpha beta gamma delta mu : F}
    (hB : alpha ≠ 0 ∨ beta ≠ 0) (hC : gamma ≠ 0 ∨ delta ≠ 0) :
    IsOuterRprinLprinInverse (exA (F := F))
      (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({drazinExB lam alpha beta} : Set _))
      (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({drazinExC gamma delta mu} : Set _))
      (drazinExX lam mu) := by
  rw [isOuterRprinLprinInverse_def]
  exact ⟨by rw [isOuterInverse_exA_iff, drazinExX_def]; simp,
    span_right_drazinExX_eq hB, span_left_drazinExX_eq hC⟩

/-- Chosen-witness equality for `outerRprinLprinInverse` in Drazin's Example 2.5 family. -/
theorem outerRprinLprinInverse_exA_drazin_eq {lam alpha beta gamma delta mu : F}
    (hB : alpha ≠ 0 ∨ beta ≠ 0) (hC : gamma ≠ 0 ∨ delta ≠ 0) :
    outerRprinLprinInverse (exA (F := F))
      (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({drazinExB lam alpha beta} : Set _))
      (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({drazinExC gamma delta mu} : Set _)) =
      drazinExX lam mu :=
  (isOuterRprinLprinInverse_exA_drazin hB hC).eq_outerRprinLprinInverse.symm

/-- Moreover, `drazinExX lam mu` is a prescribed `{1,2}`-inverse of `exA`. -/
theorem isReflexiveRprinLprinInverse_exA_drazin {lam alpha beta gamma delta mu : F}
    (hB : alpha ≠ 0 ∨ beta ≠ 0) (hC : gamma ≠ 0 ∨ delta ≠ 0) :
    IsReflexiveRprinLprinInverse (exA (F := F))
      (Submodule.span (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ ({drazinExB lam alpha beta} : Set _))
      (Submodule.span (Matrix (Fin 2) (Fin 2) F) ({drazinExC gamma delta mu} : Set _))
      (drazinExX lam mu) := by
  rw [isReflexiveRprinLprinInverse_def]
  exact ⟨isOuterRprinLprinInverse_exA_drazin hB hC,
    by rw [isInnerInverse_exA_iff, drazinExX_def]; simp⟩

/-- Section 7.5 (`main.tex:2944–2950`): `drazinExX lam mu` is the $(B, C)$-inverse of $A = E_{1,2}$
(`IsWeightedBCInverse exA 1 1 B C`). -/
theorem isWeightedBCInverse_exA_drazin {lam alpha beta gamma delta mu : F}
    (hB : alpha ≠ 0 ∨ beta ≠ 0) (hC : gamma ≠ 0 ∨ delta ≠ 0) :
    IsWeightedBCInverse (exA (F := F)) 1 1
      (drazinExB lam alpha beta) (drazinExC gamma delta mu) (drazinExX lam mu) :=
  isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse.mpr
    (isOuterRprinLprinInverse_exA_drazin hB hC)

/-- Chosen-witness equality for `weightedBCInverse` in Drazin's Example 2.5 family. -/
theorem weightedBCInverse_exA_drazin_eq {lam alpha beta gamma delta mu : F}
    (hB : alpha ≠ 0 ∨ beta ≠ 0) (hC : gamma ≠ 0 ∨ delta ≠ 0) :
    weightedBCInverse (exA (F := F)) 1 1
      (drazinExB lam alpha beta) (drazinExC gamma delta mu) = drazinExX lam mu :=
  (isWeightedBCInverse_exA_drazin hB hC).eq_weightedBCInverse.symm

end GeneratorSetsAndDrazinFamily

end Papers.arxiv_2304_06149
