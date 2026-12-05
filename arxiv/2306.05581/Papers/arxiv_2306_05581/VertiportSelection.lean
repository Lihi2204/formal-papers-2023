module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v1), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2306_05581.NetworkModel

import Mathlib.Tactic.Linarith

/-!
# Backup Vertiport Capacity-and-Location Selection

Formalization of the backup vertiport option validity, binary capacity-selecting design matrices,
induced backup node capacities, and construction budget constraints from Section 4 and Section 4.1
of Wei, Gao, Clarke, and Topcu (`arXiv:2306.05581v1`).

## Main declarations

- **Backup vertiport options**:
  `Papers.arxiv_2306_05581.IsValidVertiportOptions`,
  `Papers.arxiv_2306_05581.isValidVertiportOptions_def`,
  `Papers.arxiv_2306_05581.isValidVertiportOptions_iff`,
  `Papers.arxiv_2306_05581.IsValidVertiportOptions.one_lt_options`,
  `Papers.arxiv_2306_05581.IsValidVertiportOptions.zero_eq`,
  `Papers.arxiv_2306_05581.IsValidVertiportOptions.pos_of_pos`,
  `Papers.arxiv_2306_05581.IsValidVertiportOptions.strictMono`,
  `Papers.arxiv_2306_05581.IsValidVertiportOptions.cap_nonneg`,
  `Papers.arxiv_2306_05581.IsValidVertiportOptions.cost_nonneg`.
- **Capacity-selecting design matrices**:
  `Papers.arxiv_2306_05581.IsValidDesignMatrix`,
  `Papers.arxiv_2306_05581.isValidDesignMatrix_def`,
  `Papers.arxiv_2306_05581.isValidDesignMatrix_iff`,
  `Papers.arxiv_2306_05581.IsValidDesignMatrix.isBinary`,
  `Papers.arxiv_2306_05581.IsValidDesignMatrix.row_sum_one`,
  `Papers.arxiv_2306_05581.IsValidDesignMatrix.nonneg`,
  `Papers.arxiv_2306_05581.IsValidDesignMatrix.le_one`,
  `Papers.arxiv_2306_05581.finite_isValidDesignMatrix`,
  `Papers.arxiv_2306_05581.zeroOptionDesign`,
  `Papers.arxiv_2306_05581.zeroOptionDesign_def`,
  `Papers.arxiv_2306_05581.zeroOptionDesign_apply`,
  `Papers.arxiv_2306_05581.zeroOptionDesign_isValidDesignMatrix`.
- **Induced backup capacities**:
  `Papers.arxiv_2306_05581.selectedBackupCapV`,
  `Papers.arxiv_2306_05581.selectedBackupCapV_def`,
  `Papers.arxiv_2306_05581.selectedBackupCapV_apply`,
  `Papers.arxiv_2306_05581.selectedBackupCapV_eq_mulVec`,
  `Papers.arxiv_2306_05581.selectedBackupCapV_nonneg`,
  `Papers.arxiv_2306_05581.selectedBackupCapV_nonneg_of_valid`,
  `Papers.arxiv_2306_05581.selectedBackupCapV_zeroOptionDesign`.
- **Construction cost and budget constraint**:
  `Papers.arxiv_2306_05581.designConstructionCost`,
  `Papers.arxiv_2306_05581.designConstructionCost_def`,
  `Papers.arxiv_2306_05581.designConstructionCost_nonneg`,
  `Papers.arxiv_2306_05581.designConstructionCost_zeroOptionDesign`,
  `Papers.arxiv_2306_05581.IsBudgetFeasible`,
  `Papers.arxiv_2306_05581.isBudgetFeasible_def`,
  `Papers.arxiv_2306_05581.isBudgetFeasible_iff`,
  `Papers.arxiv_2306_05581.isBudgetFeasible_zeroOptionDesign`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 4 and Section 4.1):

- Section 4, `\label{eq:z_constr}`–`\label{eq:c_V_b}`:
  `IsValidVertiportOptions`, `IsValidDesignMatrix`, `finite_isValidDesignMatrix`,
  `zeroOptionDesign`, `selectedBackupCapV`.
- Section 4.1, `\label{eq:budget}`:
  `designConstructionCost`, `IsBudgetFeasible`. Note that `\eqref{eq:budget}` writes
  `\mathbf{1}_{N_S}^T (Z \odot F) \mathbf{1}_{K_Z}` where dimension compatibility with
  `Z \odot F \in \mathbb{R}^{N_{\mathcal{V}^b} \times K_Z}` requires
  `\mathbf{1}_{N_{\mathcal{V}^b}}^T (Z \odot F) \mathbf{1}_{K_Z}` (`designConstructionCost`).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Backup vertiport options, capacity-selecting design matrices, and budget -/

section VertiportSelection

/-- Validity predicate for candidate backup vertiport capacity matrix `C^{b,all}` and
construction cost matrix `F`: `1 < K_Z`, column `0` represents building nothing (`C = 0, F = 0`),
positive-index columns have strictly positive capacities and costs, and each row of `C^{b,all}`
is strictly increasing. -/
def IsValidVertiportOptions {N_Vb K_Z : ℕ}
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) : Prop :=
  1 < K_Z ∧
    (∀ b : Fin N_Vb, ∀ m : Fin K_Z, m.val = 0 → C_all b m = 0 ∧ F b m = 0) ∧
    (∀ b : Fin N_Vb, ∀ m : Fin K_Z, 0 < m.val → 0 < C_all b m ∧ 0 < F b m) ∧
    (∀ b : Fin N_Vb, StrictMono (C_all b))

lemma isValidVertiportOptions_def {N_Vb K_Z : ℕ}
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsValidVertiportOptions C_all F =
      (1 < K_Z ∧
        (∀ b : Fin N_Vb, ∀ m : Fin K_Z, m.val = 0 → C_all b m = 0 ∧ F b m = 0) ∧
        (∀ b : Fin N_Vb, ∀ m : Fin K_Z, 0 < m.val → 0 < C_all b m ∧ 0 < F b m) ∧
        (∀ b : Fin N_Vb, StrictMono (C_all b))) := rfl

lemma isValidVertiportOptions_iff {N_Vb K_Z : ℕ}
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsValidVertiportOptions C_all F ↔
      1 < K_Z ∧
        (∀ b : Fin N_Vb, ∀ m : Fin K_Z, m.val = 0 → C_all b m = 0 ∧ F b m = 0) ∧
        (∀ b : Fin N_Vb, ∀ m : Fin K_Z, 0 < m.val → 0 < C_all b m ∧ 0 < F b m) ∧
        (∀ b : Fin N_Vb, StrictMono (C_all b)) := Iff.rfl

section OptionProjections
variable {N_Vb K_Z : ℕ} {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ}

lemma IsValidVertiportOptions.one_lt_options (h : IsValidVertiportOptions C_all F) :
    1 < K_Z := h.1

lemma IsValidVertiportOptions.zero_eq (h : IsValidVertiportOptions C_all F)
    (b : Fin N_Vb) (m : Fin K_Z) (hm : m.val = 0) :
    C_all b m = 0 ∧ F b m = 0 := h.2.1 b m hm

lemma IsValidVertiportOptions.pos_of_pos (h : IsValidVertiportOptions C_all F)
    (b : Fin N_Vb) (m : Fin K_Z) (hm : 0 < m.val) :
    0 < C_all b m ∧ 0 < F b m := h.2.2.1 b m hm

lemma IsValidVertiportOptions.strictMono (h : IsValidVertiportOptions C_all F) (b : Fin N_Vb) :
    StrictMono (C_all b) := h.2.2.2 b

lemma IsValidVertiportOptions.cap_nonneg (h : IsValidVertiportOptions C_all F)
    (b : Fin N_Vb) (m : Fin K_Z) : 0 ≤ C_all b m := by
  rcases Nat.eq_zero_or_pos m.val with hm | hm
  · exact (h.zero_eq b m hm).1.ge
  · exact (h.pos_of_pos b m hm).1.le

lemma IsValidVertiportOptions.cost_nonneg (h : IsValidVertiportOptions C_all F)
    (b : Fin N_Vb) (m : Fin K_Z) : 0 ≤ F b m := by
  rcases Nat.eq_zero_or_pos m.val with hm | hm
  · exact (h.zero_eq b m hm).2.ge
  · exact (h.pos_of_pos b m hm).2.le

end OptionProjections

/-- Feasibility predicate for a binary capacity-selecting matrix
`Z \in \{0, 1\}^{N_{\mathcal{V}^b} \times K_Z}` choosing exactly one capacity option per backup
location. -/
def IsValidDesignMatrix {N_Vb K_Z : ℕ} (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) : Prop :=
  UnitCommitment.IsBinaryMatrix Z ∧ Z *ᵥ onesVec K_Z = onesVec N_Vb

lemma isValidDesignMatrix_def {N_Vb K_Z : ℕ} (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsValidDesignMatrix Z =
      (UnitCommitment.IsBinaryMatrix Z ∧ Z *ᵥ onesVec K_Z = onesVec N_Vb) := rfl

lemma isValidDesignMatrix_iff {N_Vb K_Z : ℕ} (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsValidDesignMatrix Z ↔
      UnitCommitment.IsBinaryMatrix Z ∧ Z *ᵥ onesVec K_Z = onesVec N_Vb := Iff.rfl

section DesignProjections
variable {N_Vb K_Z : ℕ} {Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ}

lemma IsValidDesignMatrix.isBinary (hZ : IsValidDesignMatrix Z) :
    UnitCommitment.IsBinaryMatrix Z := hZ.1

lemma IsValidDesignMatrix.row_sum_one (hZ : IsValidDesignMatrix Z) :
    Z *ᵥ onesVec K_Z = onesVec N_Vb := hZ.2

lemma IsValidDesignMatrix.nonneg (hZ : IsValidDesignMatrix Z) (b : Fin N_Vb) (m : Fin K_Z) :
    0 ≤ Z b m := (hZ.1.isUnitBoxMatrix b m).1

lemma IsValidDesignMatrix.le_one (hZ : IsValidDesignMatrix Z) (b : Fin N_Vb) (m : Fin K_Z) :
    Z b m ≤ 1 := (hZ.1.isUnitBoxMatrix b m).2

end DesignProjections

/-- The set of valid capacity-selecting design matrices is finite. -/
theorem finite_isValidDesignMatrix (N_Vb K_Z : ℕ) :
    {Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ | IsValidDesignMatrix Z}.Finite :=
  UnitCommitment.finite_isBinaryMatrix.subset fun _ h ↦ h.1

/-- The null-construction design matrix selecting option `0` (zero capacity, zero cost) at
every candidate backup vertiport. -/
def zeroOptionDesign (N_Vb K_Z : ℕ) : Matrix (Fin N_Vb) (Fin K_Z) ℝ :=
  Matrix.of fun _ m ↦ if m.val = 0 then 1 else 0

lemma zeroOptionDesign_def (N_Vb K_Z : ℕ) :
    zeroOptionDesign N_Vb K_Z = Matrix.of (fun _ m ↦ if m.val = 0 then (1 : ℝ) else 0) := rfl

@[simp, grind =]
lemma zeroOptionDesign_apply (N_Vb K_Z : ℕ) (b : Fin N_Vb) (m : Fin K_Z) :
    zeroOptionDesign N_Vb K_Z b m = if m.val = 0 then 1 else 0 := rfl

/-- Whenever `0 < K_Z`, `zeroOptionDesign N_Vb K_Z` is a valid design matrix. -/
theorem zeroOptionDesign_isValidDesignMatrix (N_Vb : ℕ) {K_Z : ℕ} (hK : 0 < K_Z) :
    IsValidDesignMatrix (zeroOptionDesign N_Vb K_Z) := by
  refine ⟨fun b m ↦ ?_, ?_⟩
  · rw [zeroOptionDesign_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · ext b
    rw [Matrix.mulVec, dotProduct, onesVec_apply]
    refine (Finset.sum_eq_single ⟨0, hK⟩ ?_
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans ?_
    · intro m _ hne
      have hm0 : m.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      simp [zeroOptionDesign_apply, hm0]
    · simp [zeroOptionDesign_apply]

/-- Backup node capacity vector `C^{\mathcal{V}^b} = (C^{b,all} \odot Z)\mathbf{1}_{K_Z}`
induced by option matrix `C_all` and selection matrix `Z`. -/
def selectedBackupCapV {N_Vb K_Z : ℕ}
    (C_all Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) : Fin N_Vb → ℝ :=
  UnitCommitment.rowSum (C_all ⊙ Z)

lemma selectedBackupCapV_def {N_Vb K_Z : ℕ}
    (C_all Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    selectedBackupCapV C_all Z = UnitCommitment.rowSum (C_all ⊙ Z) := rfl

@[simp, grind =]
lemma selectedBackupCapV_apply {N_Vb K_Z : ℕ}
    (C_all Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (b : Fin N_Vb) :
    selectedBackupCapV C_all Z b = ∑ m : Fin K_Z, C_all b m * Z b m := by
  simp [selectedBackupCapV_def, UnitCommitment.rowSum_apply, Matrix.hadamard_apply]

/-- Matrix-vector form `C^{\mathcal{V}^b} = (C^{b,all} \odot Z) \mathbf{1}_{K_Z}`. -/
theorem selectedBackupCapV_eq_mulVec {N_Vb K_Z : ℕ}
    (C_all Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    selectedBackupCapV C_all Z = (C_all ⊙ Z) *ᵥ onesVec K_Z :=
  rowSum_eq_mulVec_onesVec (C_all ⊙ Z)

/-- Selected backup node capacities are nonnegative whenever `C_all` and `Z` are nonnegative. -/
theorem selectedBackupCapV_nonneg {N_Vb K_Z : ℕ}
    {C_all Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ}
    (hC : ∀ b m, 0 ≤ C_all b m) (hZ : ∀ b m, 0 ≤ Z b m) (b : Fin N_Vb) :
    0 ≤ selectedBackupCapV C_all Z b := by
  rw [selectedBackupCapV_apply]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hC b m) (hZ b m)

/-- Under valid options and a valid binary design matrix, `selectedBackupCapV C_all Z` is
nonnegative. -/
theorem selectedBackupCapV_nonneg_of_valid {N_Vb K_Z : ℕ}
    {C_all F Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ}
    (hOpt : IsValidVertiportOptions C_all F) (hZ : IsValidDesignMatrix Z) (b : Fin N_Vb) :
    0 ≤ selectedBackupCapV C_all Z b :=
  selectedBackupCapV_nonneg hOpt.cap_nonneg hZ.nonneg b

/-- Selecting `zeroOptionDesign` yields zero backup capacity at every candidate node. -/
theorem selectedBackupCapV_zeroOptionDesign {N_Vb K_Z : ℕ}
    {C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ}
    (hC0 : ∀ b : Fin N_Vb, ∀ m : Fin K_Z, m.val = 0 → C_all b m = 0) :
    selectedBackupCapV C_all (zeroOptionDesign N_Vb K_Z) = 0 := by
  ext b
  rw [selectedBackupCapV_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [zeroOptionDesign_apply]
  split_ifs with hm
  · rw [hC0 b m hm, zero_mul]
  · rw [mul_zero]

/-- Total construction cost `\mathbf{1}_{N_{\mathcal{V}^b}}^T (Z \odot F) \mathbf{1}_{K_Z}`
of backup vertiports under design `Z` and cost matrix `F`. -/
def designConstructionCost {N_Vb K_Z : ℕ}
    (Z F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) : ℝ :=
  UnitCommitment.grandSum (Z ⊙ F)

lemma designConstructionCost_def {N_Vb K_Z : ℕ}
    (Z F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    designConstructionCost Z F = UnitCommitment.grandSum (Z ⊙ F) := rfl

/-- Total construction cost is nonnegative whenever `Z` and `F` are entrywise nonnegative. -/
theorem designConstructionCost_nonneg {N_Vb K_Z : ℕ}
    {Z F : Matrix (Fin N_Vb) (Fin K_Z) ℝ}
    (hZ : ∀ b m, 0 ≤ Z b m) (hF : ∀ b m, 0 ≤ F b m) :
    0 ≤ designConstructionCost Z F := by
  rw [designConstructionCost_def]
  exact UnitCommitment.grandSum_nonneg fun b m ↦ mul_nonneg (hZ b m) (hF b m)

/-- Selecting `zeroOptionDesign` incurs zero construction cost. -/
theorem designConstructionCost_zeroOptionDesign {N_Vb K_Z : ℕ}
    {F : Matrix (Fin N_Vb) (Fin K_Z) ℝ}
    (hF0 : ∀ b : Fin N_Vb, ∀ m : Fin K_Z, m.val = 0 → F b m = 0) :
    designConstructionCost (zeroOptionDesign N_Vb K_Z) F = 0 := by
  rw [designConstructionCost_def, UnitCommitment.grandSum_def]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Matrix.hadamard_apply, zeroOptionDesign_apply]
  split_ifs with hm
  · rw [hF0 b m hm, mul_zero]
  · rw [zero_mul]

/-- Budget feasibility predicate
`\mathbf{1}_{N_{\mathcal{V}^b}}^T (Z \odot F) \mathbf{1}_{K_Z} \le \overline{F}`. -/
def IsBudgetFeasible {N_Vb K_Z : ℕ}
    (Z F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget : ℝ) : Prop :=
  designConstructionCost Z F ≤ budget

lemma isBudgetFeasible_def {N_Vb K_Z : ℕ}
    (Z F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget : ℝ) :
    IsBudgetFeasible Z F budget = (designConstructionCost Z F ≤ budget) := rfl

lemma isBudgetFeasible_iff {N_Vb K_Z : ℕ}
    (Z F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget : ℝ) :
    IsBudgetFeasible Z F budget ↔ designConstructionCost Z F ≤ budget := Iff.rfl

/-- `zeroOptionDesign` is budget-feasible for any nonnegative budget `0 ≤ budget`. -/
theorem isBudgetFeasible_zeroOptionDesign {N_Vb K_Z : ℕ}
    {F : Matrix (Fin N_Vb) (Fin K_Z) ℝ}
    (hF0 : ∀ b : Fin N_Vb, ∀ m : Fin K_Z, m.val = 0 → F b m = 0)
    {budget : ℝ} (hbudget : 0 ≤ budget) :
    IsBudgetFeasible (zeroOptionDesign N_Vb K_Z) F budget := by
  rw [isBudgetFeasible_iff, designConstructionCost_zeroOptionDesign hF0]
  exact hbudget

end VertiportSelection

end Papers.arxiv_2306_05581
