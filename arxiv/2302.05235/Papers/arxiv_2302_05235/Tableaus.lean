module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Biswas, David I. Ketcheson,
   "Multiple-Relaxation Runge Kutta Methods for Conservative Dynamical Systems",
   arXiv:2302.05235, https://arxiv.org/abs/2302.05235, DOI:
   https://doi.org/10.1007/s10915-023-02312-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05235.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.Relaxation.OrderFour
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

/-!
# Embedded Runge–Kutta Tableaus and IMEX–MRRK Linear Invariant Preservation

Formalization of the explicit embedded Runge–Kutta Butcher tableaus in Appendix A and the
additive IMEX linear-invariant preservation in Sections 5–6 of Biswas and Ketcheson
(`arXiv:2302.05235`).

## Main declarations

- `ssprk22Embedded`, `ssprk33Embedded`, `ssprk33Embedded_weights_one_sum`,
  `ssprk33Embedded_weights_two_sum`, `heun33Embedded`, `heun33PrintedWeights0`,
  `heun33PrintedTableau0`, `rk44Embedded`, `fehlberg64Embedded`, `dp75Embedded`.
- `imexMRRKDirection`, `imexMRRKUpdate`, `imexMRRKUpdate_eq_add_smul_effWeights`,
  `imexOdeStageOut_preserves_linear`, `imexMRRKStepUpdate_preserves_linear`,
  `imexMRRKUpdate_preserves_affine`, `imexMRRKUpdate_preserves_linear`,
  `ars111Tableau_imexMRRKUpdate_preserves_linear`,
  `ars443Tableau_imexMRRKUpdate_preserves_linear`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`): Appendix A (`body.tex:771-902`,
  `\ref{tab:BT_ssprk22}`–`\ref{tab:BT_dp54}`) and Sections 5–6 (`body.tex:329-338, 617`; IMEX–MRRK
  linear invariance and `ars111Tableau`/`ars443Tableau` vs. unprinted `ARK3(2)4L[2]SA` and
  `ARK4(3)6L[2]SA`).

## Formalization Notes

- `body.tex:804, 806` (`\ref{tab:BT_ssprk33}`): 15-digit weights `b^1`, `b^2` sum to `1 ∓ 10⁻¹⁵`.
- `body.tex:823` (`\ref{tab:BT_heun33}`): printed `(1/4, 0, 1/4)` sums to `1/2 ≠ 1` (corrected to
  `(1/4, 0, 3/4)` in `heun33Embedded`).
- `body.tex:335, 896, 900` (`\ref{tab:BT_dp54}`): printed 15-digit `b^2` satisfies order-3 sums
  within `10⁻¹⁴` (`10⁻¹⁵`) yet violates the order-4 condition `∑ b_i c_i^3 = 1/4` by `> 0.02`.
-/

public section

namespace Papers.arxiv_2302_05235

open NumericalAnalysis (EmbeddedButcherSet)
open ButcherTableau (heunTableau_hasOrder_two shuOsherRK3Tableau_hasOrder_three rk4Tableau
  rk4Tableau_def rk4Tableau_hasOrder_four)

section Helpers
private lemma sum_fin_six {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_five]; rfl
private lemma sum_fin_seven {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Fin.sum_univ_castSucc, sum_fin_six]; rfl
private lemma sum_mul_ac {s : ℕ} (b c : Fin s → ℝ) (A : Matrix (Fin s) (Fin s) ℝ) :
    (∑ i : Fin s, ∑ j : Fin s, b i * A i j * c j) =
      ∑ i : Fin s, b i * ∑ j : Fin s, A i j * c j := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
private lemma sum_mul_cac {s : ℕ} (b c : Fin s → ℝ) (A : Matrix (Fin s) (Fin s) ℝ) :
    (∑ i : Fin s, ∑ j : Fin s, b i * c i * A i j * c j) =
      ∑ i : Fin s, b i * c i * ∑ j : Fin s, A i j * c j := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
private lemma sum_mul_ac2 {s : ℕ} (b c : Fin s → ℝ) (A : Matrix (Fin s) (Fin s) ℝ) :
    (∑ i : Fin s, ∑ j : Fin s, b i * A i j * c j ^ 2) =
      ∑ i : Fin s, b i * ∑ j : Fin s, A i j * c j ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
private lemma sum_mul_aac {s : ℕ} (b c : Fin s → ℝ) (A : Matrix (Fin s) (Fin s) ℝ) :
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, b i * A i j * A j k * c k) =
      ∑ i : Fin s, b i * ∑ j : Fin s, A i j * ∑ k : Fin s, A j k * c k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
private lemma isClassicalOrderFour_of_stage_sums {s : ℕ} (T : ButcherTableau s)
    (h1 : (∑ i : Fin s, T.weights i) = 1)
    (h2 : (∑ i : Fin s, T.weights i * T.nodes i) = 1 / 2)
    (h3a : (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3)
    (h3b : (∑ i : Fin s, T.weights i * ∑ j : Fin s, T.matrix i j * T.nodes j) = 1 / 6)
    (h4a : (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4)
    (h4b : (∑ i : Fin s, T.weights i * T.nodes i *
      ∑ j : Fin s, T.matrix i j * T.nodes j) = 1 / 8)
    (h4c : (∑ i : Fin s, T.weights i * ∑ j : Fin s, T.matrix i j * T.nodes j ^ 2) = 1 / 12)
    (h4d : (∑ i : Fin s, T.weights i *
      ∑ j : Fin s, T.matrix i j * ∑ k : Fin s, T.matrix j k * T.nodes k) = 1 / 24) :
    T.IsClassicalOrderFour := by
  rw [ButcherTableau.isClassicalOrderFour_iff, ButcherTableau.isOrderThree_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨⟨h1, h2⟩, h3a, ?_⟩, h4a, ?_, ?_, ?_⟩
  · simpa only [sum_mul_ac] using h3b
  · simpa only [sum_mul_cac] using h4b
  · simpa only [sum_mul_ac2] using h4c
  · simpa only [sum_mul_aac] using h4d
end Helpers

/-! ### 1. `SSPRK(2,2)` Embedded Tableau (`tab:BT_ssprk22`) -/
section SSPRK22
/-- Embedded `SSPRK(2,2)` Butcher tableau (`body.tex:775-791`): 2nd-order baseline
`b^0 = (1/2, 1/2)` and 1st-order embedded weights `b^1 = (1/3, 2/3)`. -/
noncomputable def ssprk22Embedded : EmbeddedButcherSet 2 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 | _, _ => 0
  weights := fun k i ↦
    match k.1, i.1 with | 0, 0 => 1 / 2 | 0, _ => 1 / 2 | _, 0 => 1 / 3 | _, _ => 2 / 3
  nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1
/-- `ssprk22Embedded` is explicit. -/
theorem ssprk22Embedded_isExplicit : ssprk22Embedded.IsExplicit := by
  rw [EmbeddedButcherSet.isExplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ssprk22Embedded]
/-- `ssprk22Embedded` is node-consistent. -/
theorem ssprk22Embedded_isNodeConsistent : ssprk22Embedded.IsNodeConsistent := by
  rw [EmbeddedButcherSet.isNodeConsistent_iff]
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, ssprk22Embedded]
/-- `ssprk22Embedded` is weight-consistent. -/
theorem ssprk22Embedded_isWeightConsistent : ssprk22Embedded.IsWeightConsistent := by
  rw [EmbeddedButcherSet.isWeightConsistent_iff]
  intro k; fin_cases k <;> norm_num [Fin.sum_univ_two, ssprk22Embedded]
/-- The baseline component of `ssprk22Embedded` equals `heunTableau`. -/
theorem ssprk22Embedded_toButcherTableau_zero_eq :
    ssprk22Embedded.toButcherTableau 0 = heunTableau := by
  rw [heunTableau_def]; ext i j
  · fin_cases i <;> fin_cases j <;> simp [ssprk22Embedded]
  · fin_cases i <;> simp [ssprk22Embedded]
  · fin_cases i <;> simp [ssprk22Embedded]
/-- The baseline component `b^0` of `ssprk22Embedded` satisfies `IsOrderTwo`. -/
theorem ssprk22Embedded_toButcherTableau_zero_isOrderTwo :
    (ssprk22Embedded.toButcherTableau 0).IsOrderTwo := by
  rw [ssprk22Embedded_toButcherTableau_zero_eq]; exact heunTableau_isOrderTwo
/-- The baseline component `b^0` of `ssprk22Embedded` has analytic order 2 (`HasOrder 2`). -/
theorem ssprk22Embedded_toButcherTableau_zero_hasOrder_two.{u} :
    (ssprk22Embedded.toButcherTableau 0).HasOrder.{u} 2 := by
  rw [ssprk22Embedded_toButcherTableau_zero_eq]; exact heunTableau_hasOrder_two
/-- The embedded component `b^1` of `ssprk22Embedded` satisfies `IsOrderOne`. -/
theorem ssprk22Embedded_toButcherTableau_one_isOrderOne :
    (ssprk22Embedded.toButcherTableau 1).IsOrderOne :=
  ssprk22Embedded_isWeightConsistent.isOrderOne_toButcherTableau 1
/-- The embedded component `b^1` of `ssprk22Embedded` has analytic order 1 (`HasOrder 1`). -/
theorem ssprk22Embedded_toButcherTableau_one_hasOrder_one.{u} :
    (ssprk22Embedded.toButcherTableau 1).HasOrder.{u} 1 :=
  ssprk22Embedded_toButcherTableau_one_isOrderOne.hasOrder_one
/-- The embedded component `b^1` of `ssprk22Embedded` violates `IsOrderTwo`. -/
theorem not_ssprk22Embedded_toButcherTableau_one_isOrderTwo :
    ¬ (ssprk22Embedded.toButcherTableau 1).IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff]; intro h; have h2 := h.2
  simp only [Fin.sum_univ_two, EmbeddedButcherSet.toButcherTableau_weights,
    EmbeddedButcherSet.toButcherTableau_nodes, ssprk22Embedded] at h2
  norm_num at h2
/-- Order profile `(2, 1)` for `ssprk22Embedded`. -/
theorem ssprk22Embedded_hasOrderProfile.{u} :
    ssprk22Embedded.HasOrderProfile.{u} (fun i ↦ match i.1 with | 0 => 2 | _ => 1) := by
  intro i; fin_cases i
  · exact ssprk22Embedded_toButcherTableau_zero_hasOrder_two
  · exact ssprk22Embedded_toButcherTableau_one_hasOrder_one
end SSPRK22

/-! ### 2. `SSPRK(3,3)` Embedded Tableau (`tab:BT_ssprk33`) -/
section SSPRK33
/-- Embedded `SSPRK(3,3)` Butcher tableau (`body.tex:793-812`): 3rd-order baseline `b^0`
(`shuOsherRK3Tableau`) with two 15-digit rounded 2nd-order embedded weight vectors `b^1, b^2`. -/
noncomputable def ssprk33Embedded : EmbeddedButcherSet 3 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 | 2, 0 => 1 / 4 | 2, 1 => 1 / 4 | _, _ => 0
  weights := fun k i ↦
    match k.1, i.1 with
    | 0, 0 => 1 / 6 | 0, 1 => 1 / 6 | 0, _ => 2 / 3
    | 1, 0 => 291485418878409 / 10 ^ 15 | 1, 1 => 291485418878409 / 10 ^ 15
    | 1, _ => 417029162243181 / 10 ^ 15
    | _, 0 => 395011932394815 / 10 ^ 15 | _, 1 => 395011932394815 / 10 ^ 15
    | _, _ => 209976135210371 / 10 ^ 15
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 | _ => 1 / 2
/-- `ssprk33Embedded` is explicit. -/
theorem ssprk33Embedded_isExplicit : ssprk33Embedded.IsExplicit := by
  rw [EmbeddedButcherSet.isExplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ssprk33Embedded]
/-- `ssprk33Embedded` is node-consistent. -/
theorem ssprk33Embedded_isNodeConsistent : ssprk33Embedded.IsNodeConsistent := by
  rw [EmbeddedButcherSet.isNodeConsistent_iff]
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_three, ssprk33Embedded]
/-- The baseline component of `ssprk33Embedded` equals `shuOsherRK3Tableau`. -/
theorem ssprk33Embedded_toButcherTableau_zero_eq :
    ssprk33Embedded.toButcherTableau 0 = shuOsherRK3Tableau := by
  rw [shuOsherRK3Tableau_def]; ext i j
  · fin_cases i <;> fin_cases j <;> simp [ssprk33Embedded]
  · fin_cases i <;> simp [ssprk33Embedded]
  · fin_cases i <;> simp [ssprk33Embedded]
/-- The baseline component `b^0` of `ssprk33Embedded` satisfies `IsOrderThree`. -/
theorem ssprk33Embedded_toButcherTableau_zero_isOrderThree :
    (ssprk33Embedded.toButcherTableau 0).IsOrderThree := by
  rw [ssprk33Embedded_toButcherTableau_zero_eq]; exact shuOsherRK3Tableau_isOrderThree
/-- The baseline component `b^0` of `ssprk33Embedded` has analytic order 3 (`HasOrder 3`). -/
theorem ssprk33Embedded_toButcherTableau_zero_hasOrder_three.{u} :
    (ssprk33Embedded.toButcherTableau 0).HasOrder.{u} 3 := by
  rw [ssprk33Embedded_toButcherTableau_zero_eq]; exact shuOsherRK3Tableau_hasOrder_three
/-- The literal 15-digit printed weights `b^1` of `ssprk33Embedded` sum to
`999999999999999 / 1000000000000000 ≠ 1`. -/
theorem ssprk33Embedded_weights_one_sum :
    (∑ j : Fin 3, ssprk33Embedded.weights 1 j) = 999999999999999 / 1000000000000000 := by
  norm_num [Fin.sum_univ_three, ssprk33Embedded]
/-- The literal 15-digit printed weights `b^1` of `ssprk33Embedded` do not sum to `1`. -/
theorem ssprk33Embedded_weights_one_sum_ne_one :
    (∑ j : Fin 3, ssprk33Embedded.weights 1 j) ≠ 1 := by
  rw [ssprk33Embedded_weights_one_sum]; norm_num
/-- The literal 15-digit printed weights `b^2` of `ssprk33Embedded` sum to
`1000000000000001 / 1000000000000000 ≠ 1`. -/
theorem ssprk33Embedded_weights_two_sum :
    (∑ j : Fin 3, ssprk33Embedded.weights 2 j) = 1000000000000001 / 1000000000000000 := by
  norm_num [Fin.sum_univ_three, ssprk33Embedded]
/-- The literal 15-digit printed weights `b^2` of `ssprk33Embedded` do not sum to `1`. -/
theorem ssprk33Embedded_weights_two_sum_ne_one :
    (∑ j : Fin 3, ssprk33Embedded.weights 2 j) ≠ 1 := by
  rw [ssprk33Embedded_weights_two_sum]; norm_num
/-- Every weight vector of `ssprk33Embedded` satisfies `|∑ b^i_j - 1| ≤ 10⁻¹⁵`. -/
theorem ssprk33Embedded_weights_sum_sub_one_le (i : Fin 3) :
    |(∑ j : Fin 3, ssprk33Embedded.weights i j) - 1| ≤ 1 / 10 ^ 15 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three, ssprk33Embedded]
/-- Every weight vector of `ssprk33Embedded` satisfies `|∑ b^i_j c_j - 1/2| ≤ 10⁻¹⁵`. -/
theorem ssprk33Embedded_weights_nodes_sum_sub_half_le (i : Fin 3) :
    |(∑ j : Fin 3, ssprk33Embedded.weights i j * ssprk33Embedded.nodes j) - 1 / 2| ≤
      1 / 10 ^ 15 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three, ssprk33Embedded]
end SSPRK33

/-! ### 3. `Heun(3,3)` Embedded Tableau and Printing Erratum (`tab:BT_heun33`) -/
section Heun33
/-- Corrected `Heun(3,3)` embedded Butcher tableau (`body.tex:814-831`): 3rd-order baseline
`b^0 = (1/4, 0, 3/4)` and 2nd-order embedded weights `b^1`. -/
noncomputable def heun33Embedded : EmbeddedButcherSet 3 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 3 | 2, 1 => 2 / 3 | _, _ => 0
  weights := fun k i ↦
    match k.1, i.1 with
    | 0, 0 => 1 / 4 | 0, 1 => 0 | 0, _ => 3 / 4
    | _, 0 => 6419303047187 / 10 ^ 15 | _, 1 => 487161393905626 / 10 ^ 15
    | _, _ => 506419303047187 / 10 ^ 15
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 3 | _ => 2 / 3
/-- Literal printed primary weights `(1/4, 0, 1/4)` from `body.tex:823`. -/
noncomputable def heun33PrintedWeights0 : Fin 3 → ℝ := ![1 / 4, 0, 1 / 4]
/-- Butcher tableau with the literal printed weights `heun33PrintedWeights0` (`body.tex:823`). -/
noncomputable def heun33PrintedTableau0 : ButcherTableau 3 :=
  ⟨heun33Embedded.matrix, heun33PrintedWeights0, heun33Embedded.nodes⟩
/-- The literal printed `Heun(3,3)` primary tableau (`body.tex:823`) fails `IsOrderOne`. -/
theorem not_heun33PrintedTableau0_isOrderOne : ¬ heun33PrintedTableau0.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff]
  norm_num [Fin.sum_univ_three, heun33PrintedTableau0, heun33PrintedWeights0]
/-- `heun33Embedded` is explicit. -/
theorem heun33Embedded_isExplicit : heun33Embedded.IsExplicit := by
  rw [EmbeddedButcherSet.isExplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [heun33Embedded]
/-- `heun33Embedded` is node-consistent. -/
theorem heun33Embedded_isNodeConsistent : heun33Embedded.IsNodeConsistent := by
  rw [EmbeddedButcherSet.isNodeConsistent_iff]
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_three, heun33Embedded]
/-- `heun33Embedded` is weight-consistent. -/
theorem heun33Embedded_isWeightConsistent : heun33Embedded.IsWeightConsistent := by
  rw [EmbeddedButcherSet.isWeightConsistent_iff]
  intro k; fin_cases k <;> norm_num [Fin.sum_univ_three, heun33Embedded]
/-- The corrected baseline `b^0` of `heun33Embedded` satisfies `IsOrderThree`. -/
theorem heun33Embedded_toButcherTableau_zero_isOrderThree :
    (heun33Embedded.toButcherTableau 0).IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  norm_num [Fin.sum_univ_three, heun33Embedded]
/-- The corrected baseline `b^0` of `heun33Embedded` has analytic order 3 (`HasOrder 3`). -/
theorem heun33Embedded_toButcherTableau_zero_hasOrder_three.{u} :
    (heun33Embedded.toButcherTableau 0).HasOrder.{u} 3 :=
  heun33Embedded_toButcherTableau_zero_isOrderThree.hasOrder_three
    (heun33Embedded_isNodeConsistent.toButcherTableau 0)
/-- The corrected baseline `b^0` of `heun33Embedded` violates `IsClassicalOrderFour`. -/
theorem not_heun33Embedded_toButcherTableau_zero_isClassicalOrderFour :
    ¬ (heun33Embedded.toButcherTableau 0).IsClassicalOrderFour := by
  rw [ButcherTableau.isClassicalOrderFour_iff]; intro h; have h4 := h.2.1
  simp only [Fin.sum_univ_three, EmbeddedButcherSet.toButcherTableau_weights,
    EmbeddedButcherSet.toButcherTableau_nodes, heun33Embedded] at h4
  norm_num at h4
/-- The embedded weights `b^1` of `heun33Embedded` satisfy exact `IsOrderTwo`. -/
theorem heun33Embedded_toButcherTableau_one_isOrderTwo :
    (heun33Embedded.toButcherTableau 1).IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  norm_num [Fin.sum_univ_three, heun33Embedded]
/-- The embedded component `b^1` of `heun33Embedded` has analytic order 2 (`HasOrder 2`). -/
theorem heun33Embedded_toButcherTableau_one_hasOrder_two.{u} :
    (heun33Embedded.toButcherTableau 1).HasOrder.{u} 2 :=
  heun33Embedded_toButcherTableau_one_isOrderTwo.hasOrder_two
    (heun33Embedded_isNodeConsistent.toButcherTableau 1)
/-- Explicit `10⁻¹⁴` bound on the order-2 residuals of `heun33Embedded.weights 1`. -/
theorem heun33Embedded_weights_one_orderTwo_residual :
    |(∑ j : Fin 3, heun33Embedded.weights 1 j) - 1| ≤ 1 / 10 ^ 14 ∧
      |(∑ j : Fin 3, heun33Embedded.weights 1 j * heun33Embedded.nodes j) - 1 / 2| ≤
        1 / 10 ^ 14 := by
  have h2 := heun33Embedded_toButcherTableau_one_isOrderTwo
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff] at h2
  simp only [EmbeddedButcherSet.toButcherTableau_weights,
    EmbeddedButcherSet.toButcherTableau_nodes] at h2
  rw [h2.1, h2.2]; norm_num
end Heun33

/-! ### 4. `RK(4,4)` Embedded Tableau (`tab:BT_rk44`) -/
section RK44
/-- Embedded `RK(4,4)` Butcher tableau (`body.tex:833-851`): classical 4th-order `rk4Tableau`
paired with the 2nd-order uniform embedded weight vector `(1/4, 1/4, 1/4, 1/4)`. -/
noncomputable def rk44Embedded : EmbeddedButcherSet 4 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun k i ↦
    match k.1, i.1 with
    | 0, 0 => 1 / 6 | 0, 1 => 1 / 3 | 0, 2 => 1 / 3 | 0, _ => 1 / 6 | _, _ => 1 / 4
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1
/-- `rk44Embedded` is explicit. -/
theorem rk44Embedded_isExplicit : rk44Embedded.IsExplicit := by
  rw [EmbeddedButcherSet.isExplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [rk44Embedded]
/-- `rk44Embedded` is node-consistent. -/
theorem rk44Embedded_isNodeConsistent : rk44Embedded.IsNodeConsistent := by
  rw [EmbeddedButcherSet.isNodeConsistent_iff]
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, rk44Embedded]
/-- `rk44Embedded` is weight-consistent. -/
theorem rk44Embedded_isWeightConsistent : rk44Embedded.IsWeightConsistent := by
  rw [EmbeddedButcherSet.isWeightConsistent_iff]
  intro k; fin_cases k <;> norm_num [Fin.sum_univ_four, rk44Embedded]
/-- The baseline component of `rk44Embedded` equals `rk4Tableau`. -/
theorem rk44Embedded_toButcherTableau_zero_eq :
    rk44Embedded.toButcherTableau 0 = rk4Tableau := by
  rw [rk4Tableau_def]; ext i j
  · fin_cases i <;> fin_cases j <;> simp [rk44Embedded]
  · fin_cases i <;> simp [rk44Embedded]
  · fin_cases i <;> simp [rk44Embedded]
/-- The baseline component `b^0` of `rk44Embedded` has analytic order 4 (`HasOrder 4`). -/
theorem rk44Embedded_toButcherTableau_zero_hasOrder_four.{u} :
    (rk44Embedded.toButcherTableau 0).HasOrder.{u} 4 := by
  rw [rk44Embedded_toButcherTableau_zero_eq]; exact rk4Tableau_hasOrder_four
/-- The embedded component `b^1 = (1/4, 1/4, 1/4, 1/4)` satisfies `IsOrderTwo`. -/
theorem rk44Embedded_toButcherTableau_one_isOrderTwo :
    (rk44Embedded.toButcherTableau 1).IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  norm_num [Fin.sum_univ_four, rk44Embedded]
/-- The embedded component `b^1` of `rk44Embedded` has analytic order 2 (`HasOrder 2`). -/
theorem rk44Embedded_toButcherTableau_one_hasOrder_two.{u} :
    (rk44Embedded.toButcherTableau 1).HasOrder.{u} 2 :=
  rk44Embedded_toButcherTableau_one_isOrderTwo.hasOrder_two
    (rk44Embedded_isNodeConsistent.toButcherTableau 1)
/-- The embedded component `b^1` of `rk44Embedded` violates `IsOrderThree`. -/
theorem not_rk44Embedded_toButcherTableau_one_isOrderThree :
    ¬ (rk44Embedded.toButcherTableau 1).IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]; intro h; have h3 := h.2.1
  simp only [Fin.sum_univ_four, EmbeddedButcherSet.toButcherTableau_weights,
    EmbeddedButcherSet.toButcherTableau_nodes, rk44Embedded] at h3
  norm_num at h3
/-- Order profile `(4, 2)` for `rk44Embedded`. -/
theorem rk44Embedded_hasOrderProfile.{u} :
    rk44Embedded.HasOrderProfile.{u} (fun i ↦ match i.1 with | 0 => 4 | _ => 2) := by
  intro i; fin_cases i
  · exact rk44Embedded_toButcherTableau_zero_hasOrder_four
  · exact rk44Embedded_toButcherTableau_one_hasOrder_two
end RK44

/-! ### 5. `Fehlberg(6,4)` Embedded Tableau (`tab:BT_fehlberg54`) -/
section Fehlberg64
/-- Embedded `Fehlberg(6,4)` Butcher tableau (`body.tex:853-877`): 5th-order weights `b^0`,
4th-order weights `b^1`, and two 15-digit 3rd-order embedded weight vectors `b^2, b^3`. -/
noncomputable def fehlberg64Embedded : EmbeddedButcherSet 6 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 4
    | 2, 0 => 3 / 32 | 2, 1 => 9 / 32
    | 3, 0 => 1932 / 2197 | 3, 1 => -7200 / 2197 | 3, 2 => 7296 / 2197
    | 4, 0 => 439 / 216 | 4, 1 => -8 | 4, 2 => 3680 / 513 | 4, 3 => -845 / 4104
    | 5, 0 => -8 / 27 | 5, 1 => 2 | 5, 2 => -3544 / 2565 | 5, 3 => 1859 / 4104
    | 5, 4 => -11 / 40
    | _, _ => 0
  weights := fun k i ↦
    match k.1, i.1 with
    | 0, 0 => 16 / 135 | 0, 1 => 0 | 0, 2 => 6656 / 12825 | 0, 3 => 28561 / 56430
    | 0, 4 => -9 / 50 | 0, _ => 2 / 55
    | 1, 0 => 25 / 216 | 1, 1 => 0 | 1, 2 => 1408 / 2565 | 1, 3 => 2197 / 4104
    | 1, 4 => -1 / 5 | 1, _ => 0
    | 2, 0 => 122702088570621 / 10 ^ 15 | 2, 1 => 3 / 10 ^ 15
    | 2, 2 => 251243531398616 / 10 ^ 15 | 2, 3 => -72328563385151 / 10 ^ 15
    | 2, 4 => 246714063515406 / 10 ^ 15 | 2, _ => 451668879900505 / 10 ^ 15
    | _, 0 => 150593325320835 / 10 ^ 15 | _, 1 => 3 / 10 ^ 15
    | _, 2 => 275657325006399 / 10 ^ 15 | _, 3 => 414789231909538 / 10 ^ 15
    | _, 4 => -131467847351019 / 10 ^ 15 | _, _ => 290427965114243 / 10 ^ 15
  nodes := fun i ↦
    match i.1 with | 0 => 0 | 1 => 1 / 4 | 2 => 3 / 8 | 3 => 12 / 13 | 4 => 1 | _ => 1 / 2
/-- `fehlberg64Embedded` is explicit. -/
theorem fehlberg64Embedded_isExplicit : fehlberg64Embedded.IsExplicit := by
  rw [EmbeddedButcherSet.isExplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;>
    (dsimp only [fehlberg64Embedded, Matrix.of_apply]; simp_all)
/-- `fehlberg64Embedded` is node-consistent. -/
theorem fehlberg64Embedded_isNodeConsistent : fehlberg64Embedded.IsNodeConsistent := by
  rw [EmbeddedButcherSet.isNodeConsistent_iff]
  intro i; rw [sum_fin_six]
  fin_cases i <;> (dsimp only [fehlberg64Embedded, Matrix.of_apply]; norm_num)
private lemma fehlberg_ac (i : Fin 6) :
    (∑ j : Fin 6, fehlberg64Embedded.matrix i j * fehlberg64Embedded.nodes j) =
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 9 / 128 | 3 => 72 / 169 | 4 => 1 / 2 | _ => 1 / 8 := by
  rw [sum_fin_six]; fin_cases i <;> (dsimp only [fehlberg64Embedded, Matrix.of_apply]; norm_num)
private lemma fehlberg_ac2 (i : Fin 6) :
    (∑ j : Fin 6, fehlberg64Embedded.matrix i j * fehlberg64Embedded.nodes j ^ 2) =
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 9 / 512 | 3 => 576 / 2197 | 4 => 1 / 3 | _ => 1 / 24 := by
  rw [sum_fin_six]; fin_cases i <;> (dsimp only [fehlberg64Embedded, Matrix.of_apply]; norm_num)
private lemma fehlberg_aac (i : Fin 6) :
    (∑ j : Fin 6, fehlberg64Embedded.matrix i j *
        ∑ k : Fin 6, fehlberg64Embedded.matrix j k * fehlberg64Embedded.nodes k) =
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 513 / 2197 | 4 => 5 / 12 | _ => -1 / 24 := by
  simp_rw [fehlberg_ac]; rw [sum_fin_six]
  fin_cases i <;> (dsimp only [fehlberg64Embedded, Matrix.of_apply]; norm_num)
/-- Exact rational readouts `b^0, b^1` of `fehlberg64Embedded` satisfy `IsClassicalOrderFour`. -/
theorem fehlberg64Embedded_toButcherTableau_isClassicalOrderFour (k : Fin 4) (hk : k.1 ≤ 1) :
    (fehlberg64Embedded.toButcherTableau k).IsClassicalOrderFour := by
  fin_cases k
  · refine isClassicalOrderFour_of_stage_sums _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [EmbeddedButcherSet.toButcherTableau_weights,
        EmbeddedButcherSet.toButcherTableau_nodes,
        EmbeddedButcherSet.toButcherTableau_matrix];
        (try simp_rw [fehlberg_aac]); (try simp_rw [fehlberg_ac2]); (try simp_rw [fehlberg_ac]);
        rw [sum_fin_six]; dsimp only [fehlberg64Embedded]; norm_num)
  · refine isClassicalOrderFour_of_stage_sums _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [EmbeddedButcherSet.toButcherTableau_weights,
        EmbeddedButcherSet.toButcherTableau_nodes,
        EmbeddedButcherSet.toButcherTableau_matrix];
        (try simp_rw [fehlberg_aac]); (try simp_rw [fehlberg_ac2]); (try simp_rw [fehlberg_ac]);
        rw [sum_fin_six]; dsimp only [fehlberg64Embedded]; norm_num)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
/-- Exact rational readouts `b^0, b^1` of `fehlberg64Embedded` have analytic order 4. -/
theorem fehlberg64Embedded_toButcherTableau_hasOrder_four.{u} (k : Fin 4) (hk : k.1 ≤ 1) :
    (fehlberg64Embedded.toButcherTableau k).HasOrder.{u} 4 :=
  (fehlberg64Embedded_toButcherTableau_isClassicalOrderFour k hk).hasOrder_four
    (fehlberg64Embedded_isNodeConsistent.toButcherTableau k)
/-- The 5th-order component `b^0` satisfies the 5th-order node moment `∑ b^0_i c_i^4 = 1/5`. -/
theorem fehlberg64Embedded_weights_zero_orderFive_node :
    (∑ i : Fin 6, fehlberg64Embedded.weights 0 i * fehlberg64Embedded.nodes i ^ 4) = 1 / 5 := by
  rw [sum_fin_six]; dsimp only [fehlberg64Embedded]; norm_num
/-- The 4th-order component `b^1` fails the 5th-order node moment `∑ b^1_i c_i^4 = 1/5`. -/
theorem fehlberg64Embedded_weights_one_orderFive_node_ne :
    (∑ i : Fin 6, fehlberg64Embedded.weights 1 i * fehlberg64Embedded.nodes i ^ 4) ≠ 1 / 5 := by
  rw [sum_fin_six]; dsimp only [fehlberg64Embedded]; norm_num
/-- The 15-digit embedded weights `b^2, b^3` of `fehlberg64Embedded` satisfy consistency and
all order-3 Butcher conditions within `10⁻¹⁴`. -/
theorem fehlberg64Embedded_weights_orderThree_residual (k : Fin 4) (hk : 2 ≤ k.1) :
    |(∑ i : Fin 6, fehlberg64Embedded.weights k i) - 1| ≤ 1 / 10 ^ 14 ∧
      |(∑ i : Fin 6, fehlberg64Embedded.weights k i * fehlberg64Embedded.nodes i) - 1 / 2| ≤
        1 / 10 ^ 14 ∧
      |(∑ i : Fin 6, fehlberg64Embedded.weights k i * fehlberg64Embedded.nodes i ^ 2) - 1 / 3| ≤
        1 / 10 ^ 14 ∧
      |(∑ i : Fin 6, ∑ j : Fin 6,
        fehlberg64Embedded.weights k i * fehlberg64Embedded.matrix i j *
          fehlberg64Embedded.nodes j) - 1 / 6| ≤ 1 / 10 ^ 14 := by
  rw [sum_mul_ac]; simp_rw [fehlberg_ac]
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [sum_fin_six]; dsimp only [fehlberg64Embedded]; norm_num)
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [sum_fin_six]; dsimp only [fehlberg64Embedded]; norm_num)
end Fehlberg64

/-! ### 6. `DP(7,5)` Embedded Tableau (`tab:BT_dp54`) -/
section DP75
/-- Embedded `DP(7,5)` Dormand–Prince Butcher tableau (`body.tex:879-902`): 5th-order weights
`b^0`, exact 4th-order weights `b^1`, and printed 15-digit weights `b^2`. -/
noncomputable def dp75Embedded : EmbeddedButcherSet 7 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 5
    | 2, 0 => 3 / 40 | 2, 1 => 9 / 40
    | 3, 0 => 44 / 45 | 3, 1 => -56 / 15 | 3, 2 => 32 / 9
    | 4, 0 => 19372 / 6561 | 4, 1 => -25360 / 2187 | 4, 2 => 64448 / 6561
    | 4, 3 => -212 / 729
    | 5, 0 => 9017 / 3168 | 5, 1 => -355 / 33 | 5, 2 => 46732 / 5247 | 5, 3 => 49 / 176
    | 5, 4 => -5103 / 18656
    | 6, 0 => 35 / 384 | 6, 2 => 500 / 1113 | 6, 3 => 125 / 192 | 6, 4 => -2187 / 6784
    | 6, 5 => 11 / 84
    | _, _ => 0
  weights := fun k i ↦
    match k.1, i.1 with
    | 0, 0 => 35 / 384 | 0, 1 => 0 | 0, 2 => 500 / 1113 | 0, 3 => 125 / 192
    | 0, 4 => -2187 / 6784 | 0, 5 => 11 / 84 | 0, _ => 0
    | 1, 0 => 5179 / 57600 | 1, 1 => 0 | 1, 2 => 7571 / 16695 | 1, 3 => 393 / 640
    | 1, 4 => -92097 / 339200 | 1, 5 => 187 / 2100 | 1, _ => 1 / 40
    | _, 0 => 159422044716717 / 10 ^ 15 | _, 1 => 9 / 10 ^ 15
    | _, 2 => 310936711045800 / 10 ^ 15 | _, 3 => 444052776789396 / 10 ^ 15
    | _, 4 => 307005319740028 / 10 ^ 15 | _, 5 => -230738637667449 / 10 ^ 15
    | _, _ => 9321785375499 / 10 ^ 15
  nodes := fun i ↦
    match i.1 with | 0 => 0 | 1 => 1 / 5 | 2 => 3 / 10 | 3 => 4 / 5 | 4 => 8 / 9 | _ => 1
/-- `dp75Embedded` is explicit. -/
theorem dp75Embedded_isExplicit : dp75Embedded.IsExplicit := by
  rw [EmbeddedButcherSet.isExplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;>
    (dsimp only [dp75Embedded, Matrix.of_apply]; simp_all)
/-- `dp75Embedded` is node-consistent. -/
theorem dp75Embedded_isNodeConsistent : dp75Embedded.IsNodeConsistent := by
  rw [EmbeddedButcherSet.isNodeConsistent_iff]
  intro i; rw [sum_fin_seven]
  fin_cases i <;> (dsimp only [dp75Embedded, Matrix.of_apply]; norm_num)
private lemma dp75_ac (i : Fin 7) :
    (∑ j : Fin 7, dp75Embedded.matrix i j * dp75Embedded.nodes j) =
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 9 / 200 | 3 => 8 / 25 | 4 => 32 / 81 | _ => 1 / 2 := by
  rw [sum_fin_seven]; fin_cases i <;> (dsimp only [dp75Embedded, Matrix.of_apply]; norm_num)
private lemma dp75_ac2 (i : Fin 7) :
    (∑ j : Fin 7, dp75Embedded.matrix i j * dp75Embedded.nodes j ^ 2) =
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 9 / 1000 | 3 => 64 / 375 | 4 => 512 / 2187
      | 5 => 1 / 3 | _ => 1 / 3 := by
  rw [sum_fin_seven]; fin_cases i <;> (dsimp only [dp75Embedded, Matrix.of_apply]; norm_num)
private lemma dp75_aac (i : Fin 7) :
    (∑ j : Fin 7, dp75Embedded.matrix i j *
        ∑ k : Fin 7, dp75Embedded.matrix j k * dp75Embedded.nodes k) =
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 / 25 | 4 => 424 / 1215
      | 5 => 21 / 55 | _ => 1 / 6 := by
  simp_rw [dp75_ac]; rw [sum_fin_seven]
  fin_cases i <;> (dsimp only [dp75Embedded, Matrix.of_apply]; norm_num)
/-- Exact rational readouts `b^0, b^1` of `dp75Embedded` satisfy `IsClassicalOrderFour`. -/
theorem dp75Embedded_toButcherTableau_isClassicalOrderFour (k : Fin 3) (hk : k.1 ≤ 1) :
    (dp75Embedded.toButcherTableau k).IsClassicalOrderFour := by
  fin_cases k
  · refine isClassicalOrderFour_of_stage_sums _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [EmbeddedButcherSet.toButcherTableau_weights,
        EmbeddedButcherSet.toButcherTableau_nodes,
        EmbeddedButcherSet.toButcherTableau_matrix];
        (try simp_rw [dp75_aac]); (try simp_rw [dp75_ac2]); (try simp_rw [dp75_ac]);
        rw [sum_fin_seven]; dsimp only [dp75Embedded]; norm_num)
  · refine isClassicalOrderFour_of_stage_sums _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [EmbeddedButcherSet.toButcherTableau_weights,
        EmbeddedButcherSet.toButcherTableau_nodes,
        EmbeddedButcherSet.toButcherTableau_matrix];
        (try simp_rw [dp75_aac]); (try simp_rw [dp75_ac2]); (try simp_rw [dp75_ac]);
        rw [sum_fin_seven]; dsimp only [dp75Embedded]; norm_num)
  · exact absurd hk (by decide)
/-- Exact rational readouts `b^0, b^1` of `dp75Embedded` have analytic order 4. -/
theorem dp75Embedded_toButcherTableau_hasOrder_four.{u} (k : Fin 3) (hk : k.1 ≤ 1) :
    (dp75Embedded.toButcherTableau k).HasOrder.{u} 4 :=
  (dp75Embedded_toButcherTableau_isClassicalOrderFour k hk).hasOrder_four
    (dp75Embedded_isNodeConsistent.toButcherTableau k)
/-- The 5th-order component `b^0` satisfies the 5th-order node moment `∑ b^0_i c_i^4 = 1/5`. -/
theorem dp75Embedded_weights_zero_orderFive_node :
    (∑ i : Fin 7, dp75Embedded.weights 0 i * dp75Embedded.nodes i ^ 4) = 1 / 5 := by
  rw [sum_fin_seven]; dsimp only [dp75Embedded]; norm_num
/-- The 4th-order component `b^1` fails the 5th-order node moment `∑ b^1_i c_i^4 = 1/5`. -/
theorem dp75Embedded_weights_one_orderFive_node_ne :
    (∑ i : Fin 7, dp75Embedded.weights 1 i * dp75Embedded.nodes i ^ 4) ≠ 1 / 5 := by
  rw [sum_fin_seven]; dsimp only [dp75Embedded]; norm_num
/-- The 15-digit printed weights `b^2` of `dp75Embedded` (`body.tex:896`) satisfy `IsOrderOne`.
-/
theorem dp75Embedded_toButcherTableau_two_isOrderOne :
    (dp75Embedded.toButcherTableau 2).IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, sum_fin_seven]; dsimp only [dp75Embedded]; norm_num
/-- The 15-digit printed weights `b^2` of `dp75Embedded` (`body.tex:896`) satisfy consistency
and all order-3 Butcher conditions within `10⁻¹⁴`. -/
theorem dp75Embedded_weights_two_orderThree_residual :
    |(∑ i : Fin 7, dp75Embedded.weights 2 i) - 1| ≤ 1 / 10 ^ 14 ∧
      |(∑ i : Fin 7, dp75Embedded.weights 2 i * dp75Embedded.nodes i) - 1 / 2| ≤
        1 / 10 ^ 14 ∧
      |(∑ i : Fin 7, dp75Embedded.weights 2 i * dp75Embedded.nodes i ^ 2) - 1 / 3| ≤
        1 / 10 ^ 14 ∧
      |(∑ i : Fin 7, ∑ j : Fin 7,
        dp75Embedded.weights 2 i * dp75Embedded.matrix i j * dp75Embedded.nodes j) - 1 / 6| ≤
        1 / 10 ^ 14 := by
  rw [sum_mul_ac]; simp_rw [dp75_ac]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [sum_fin_seven]; dsimp only [dp75Embedded]; norm_num)
/-- Erratum witness (`body.tex:335, 896, 900`): despite the caption claiming `(A, b^3)` is
fourth-order, the printed 15-digit vector `b^2` deviates from `∑ b_i c_i^3 = 1/4` by `> 1/100`. -/
theorem dp75Embedded_weights_two_orderFour_defect :
    (1 / 100 : ℝ) <
      |(∑ i : Fin 7, dp75Embedded.weights 2 i * dp75Embedded.nodes i ^ 3) - 1 / 4| := by
  rw [sum_fin_seven]; dsimp only [dp75Embedded]; norm_num
/-- The printed 15-digit vector `b^2` of `dp75Embedded` (`body.tex:896`) is not order 4. -/
theorem not_dp75Embedded_toButcherTableau_two_isClassicalOrderFour :
    ¬ (dp75Embedded.toButcherTableau 2).IsClassicalOrderFour := by
  rw [ButcherTableau.isClassicalOrderFour_iff]; intro h
  have hdef := dp75Embedded_weights_two_orderFour_defect; have h4 := h.2.1
  simp only [EmbeddedButcherSet.toButcherTableau_weights,
    EmbeddedButcherSet.toButcherTableau_nodes] at h4
  rw [h4, sub_self, abs_zero] at hdef; norm_num at hdef
end DP75

/-! ### 7. IMEX–MRRK Linear Invariant Preservation -/
section IMEXMRRK
variable {s ℓ : ℕ} {E W : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid W] [Module ℝ W]
/-- The `i`-th embedded IMEX–MRRK increment direction
`d^n_i = ∑_j b^I_{ij} L(X_j) + ∑_j b^E_{ij} N(X_j)` for a split system `u_t = L u + N(u)`. -/
def imexMRRKDirection (bI bE : Fin ℓ → Fin s → ℝ) (L : E →ₗ[ℝ] E) (N : E → E)
    (X : Fin s → E) (i : Fin ℓ) : E :=
  ∑ j : Fin s, bI i j • L (X j) + ∑ j : Fin s, bE i j • N (X j)
/-- Definitional unfolding of `imexMRRKDirection`. -/
lemma imexMRRKDirection_def (bI bE : Fin ℓ → Fin s → ℝ) (L : E →ₗ[ℝ] E) (N : E → E)
    (X : Fin s → E) :
    imexMRRKDirection bI bE L N X =
      fun i ↦ ∑ j : Fin s, bI i j • L (X j) + ∑ j : Fin s, bE i j • N (X j) := by rfl
/-- Component evaluation of `imexMRRKDirection`. -/
@[simp, grind =] lemma imexMRRKDirection_apply (bI bE : Fin ℓ → Fin s → ℝ) (L : E →ₗ[ℝ] E)
    (N : E → E) (X : Fin s → E) (i : Fin ℓ) :
    imexMRRKDirection bI bE L N X i =
      ∑ j : Fin s, bI i j • L (X j) + ∑ j : Fin s, bE i j • N (X j) := by rfl
/-- Generalized IMEX–MRRK update combining `T.odeStageOut L N dt u₀ X` with embedded IMEX
relaxation directions `imexMRRKDirection bI bE L N X`. -/
def imexMRRKUpdate (T : IMEXButcherTableau s) (bI bE : Fin ℓ → Fin s → ℝ) (L : E →ₗ[ℝ] E)
    (N : E → E) (dt : ℝ) (u₀ : E) (X : Fin s → E) (γ : Fin ℓ → ℝ) : E :=
  EmbeddedButcherSet.mrrkStepUpdate (T.odeStageOut L N dt u₀ X) dt
    (imexMRRKDirection bI bE L N X) γ
/-- Definitional unfolding of `imexMRRKUpdate`. -/
lemma imexMRRKUpdate_def (T : IMEXButcherTableau s) (bI bE : Fin ℓ → Fin s → ℝ) (L : E →ₗ[ℝ] E)
    (N : E → E) (dt : ℝ) (u₀ : E) (X : Fin s → E) :
    imexMRRKUpdate T bI bE L N dt u₀ X = fun γ ↦ EmbeddedButcherSet.mrrkStepUpdate
      (T.odeStageOut L N dt u₀ X) dt (imexMRRKDirection bI bE L N X) γ := by rfl
/-- Evaluation formula for `imexMRRKUpdate`. -/
@[simp, grind =] lemma imexMRRKUpdate_apply (T : IMEXButcherTableau s) (bI bE : Fin ℓ → Fin s → ℝ)
    (L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ) (u₀ : E) (X : Fin s → E) (γ : Fin ℓ → ℝ) :
    imexMRRKUpdate T bI bE L N dt u₀ X γ = EmbeddedButcherSet.mrrkStepUpdate
      (T.odeStageOut L N dt u₀ X) dt (imexMRRKDirection bI bE L N X) γ := by rfl
/-- At `γ = 0`, `imexMRRKUpdate` reduces to the baseline IMEX step `T.odeStageOut`. -/
@[grind =] lemma imexMRRKUpdate_zero (T : IMEXButcherTableau s) (bI bE : Fin ℓ → Fin s → ℝ)
    (L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ) (u₀ : E) (X : Fin s → E) :
    imexMRRKUpdate T bI bE L N dt u₀ X 0 = T.odeStageOut L N dt u₀ X := by simp
/-- Rewriting `imexMRRKUpdate` in terms of effective implicit and explicit weight vectors. -/
theorem imexMRRKUpdate_eq_add_smul_effWeights (T : IMEXButcherTableau s)
    (bI bE : Fin ℓ → Fin s → ℝ) (L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ) (u₀ : E)
    (X : Fin s → E) (γ : Fin ℓ → ℝ) :
    imexMRRKUpdate T bI bE L N dt u₀ X γ =
      u₀ + dt • ∑ j : Fin s, (T.implicit.weights j + ∑ i : Fin ℓ, γ i * bI i j) • L (X j) +
        dt • ∑ j : Fin s, (T.explicit.weights j + ∑ i : Fin ℓ, γ i * bE i j) • N (X j) := by
  rw [imexMRRKUpdate_apply, EmbeddedButcherSet.mrrkStepUpdate_apply,
    IMEXButcherTableau.odeStageOut_apply]
  have hswap (b : Fin ℓ → Fin s → ℝ) (V : Fin s → E) :
      (∑ i : Fin ℓ, ∑ j : Fin s, γ i • (b i j • V j)) =
        ∑ j : Fin s, (∑ i : Fin ℓ, γ i * b i j) • V j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul ..
  have hdir : (∑ i : Fin ℓ, γ i • imexMRRKDirection bI bE L N X i) =
      (∑ j : Fin s, (∑ i : Fin ℓ, γ i * bI i j) • L (X j)) +
        ∑ j : Fin s, (∑ i : Fin ℓ, γ i * bE i j) • N (X j) := by
    simp_rw [imexMRRKDirection_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    rw [hswap bI (fun j ↦ L (X j)), hswap bE (fun j ↦ N (X j))]
  have hcomb (w : Fin s → ℝ) (b : Fin ℓ → Fin s → ℝ) (V : Fin s → E) :
      (∑ j : Fin s, (w j + ∑ i : Fin ℓ, γ i * b i j) • V j) =
        (∑ j : Fin s, w j • V j) + ∑ j : Fin s, (∑ i : Fin ℓ, γ i * b i j) • V j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ add_smul ..
  rw [hdir, hcomb T.implicit.weights bI (fun j ↦ L (X j)),
    hcomb T.explicit.weights bE (fun j ↦ N (X j)), smul_add, smul_add, smul_add]; abel
/-- Any baseline IMEX step `T.odeStageOut` preserves every linear functional `Λ` annihilating
both `L` and `N`. -/
theorem imexOdeStageOut_preserves_linear (T : IMEXButcherTableau s) (Λ : E →ₗ[ℝ] W)
    (L : E →ₗ[ℝ] E) (N : E → E) (hL : ∀ u, Λ (L u) = 0) (hN : ∀ u, Λ (N u) = 0)
    (dt : ℝ) (u₀ : E) (X : Fin s → E) :
    Λ (T.odeStageOut L N dt u₀ X) = Λ u₀ := by
  rw [IMEXButcherTableau.odeStageOut_apply, map_add, map_add, map_smul, map_smul, map_sum,
    map_sum]; simp [hL, hN]
/-- Any MRRK step built on `T.odeStageOut` with arbitrary embedded directions `d` annihilating `Λ`
preserves every linear invariant `Λ` annihilating `L` and `N`. -/
theorem imexMRRKStepUpdate_preserves_linear (T : IMEXButcherTableau s) (Λ : E →ₗ[ℝ] W)
    (L : E →ₗ[ℝ] E) (N : E → E) (hL : ∀ u, Λ (L u) = 0) (hN : ∀ u, Λ (N u) = 0) (dt : ℝ)
    (u₀ : E) (X : Fin s → E) {d : Fin ℓ → E} (hd : ∀ i : Fin ℓ, Λ (d i) = 0) (γ : Fin ℓ → ℝ) :
    Λ (EmbeddedButcherSet.mrrkStepUpdate (T.odeStageOut L N dt u₀ X) dt d γ) = Λ u₀ := by
  simpa using EmbeddedButcherSet.mrrkStepUpdate_preserves_affine Λ 0
    (imexOdeStageOut_preserves_linear T Λ L N hL hN dt u₀ X) dt hd γ
/-- Every `imexMRRKUpdate` preserves every autonomous affine invariant `u ↦ Λ u + w₀`
whenever `Λ(L u) = 0` and `Λ(N u) = 0`. -/
theorem imexMRRKUpdate_preserves_affine (T : IMEXButcherTableau s) (bI bE : Fin ℓ → Fin s → ℝ)
    (Λ : E →ₗ[ℝ] W) (w₀ : W) (L : E →ₗ[ℝ] E) (N : E → E) (hL : ∀ u, Λ (L u) = 0)
    (hN : ∀ u, Λ (N u) = 0) (dt : ℝ) (u₀ : E) (X : Fin s → E) (γ : Fin ℓ → ℝ) :
    Λ (imexMRRKUpdate T bI bE L N dt u₀ X γ) + w₀ = Λ u₀ + w₀ := by
  refine EmbeddedButcherSet.mrrkStepUpdate_preserves_affine Λ w₀
    (imexOdeStageOut_preserves_linear T Λ L N hL hN dt u₀ X) dt (fun i ↦ ?_) γ
  rw [imexMRRKDirection_apply, map_add, map_sum, map_sum]; simp [hL, hN]
/-- Every `imexMRRKUpdate` preserves every linear invariant `Λ : E →ₗ[ℝ] W` whenever
`Λ(L u) = 0` and `Λ(N u) = 0`. -/
theorem imexMRRKUpdate_preserves_linear (T : IMEXButcherTableau s) (bI bE : Fin ℓ → Fin s → ℝ)
    (Λ : E →ₗ[ℝ] W) (L : E →ₗ[ℝ] E) (N : E → E) (hL : ∀ u, Λ (L u) = 0)
    (hN : ∀ u, Λ (N u) = 0) (dt : ℝ) (u₀ : E) (X : Fin s → E) (γ : Fin ℓ → ℝ) :
    Λ (imexMRRKUpdate T bI bE L N dt u₀ X γ) = Λ u₀ := by
  simpa using imexMRRKUpdate_preserves_affine T bI bE Λ 0 L N hL hN dt u₀ X γ
/-- Instantiation of `imexMRRKUpdate_preserves_linear` for `ars111Tableau` (`ARS(1,1,1)`).
Sections 5–6 of `arXiv:2302.05235` use `ARK3(2)4L[2]SA` and `ARK4(3)6L[2]SA` from
Kennedy–Carpenter (2003, Appendix C), whose entries are omitted from `body.tex`. -/
theorem ars111Tableau_imexMRRKUpdate_preserves_linear (bI bE : Fin ℓ → Fin 2 → ℝ)
    (Λ : E →ₗ[ℝ] W) (L : E →ₗ[ℝ] E) (N : E → E) (hL : ∀ u, Λ (L u) = 0)
    (hN : ∀ u, Λ (N u) = 0) (dt : ℝ) (u₀ : E) (X : Fin 2 → E) (γ : Fin ℓ → ℝ) :
    Λ (imexMRRKUpdate ars111Tableau bI bE L N dt u₀ X γ) = Λ u₀ :=
  imexMRRKUpdate_preserves_linear ars111Tableau bI bE Λ L N hL hN dt u₀ X γ
/-- Instantiation of `imexMRRKUpdate_preserves_linear` for `ars443Tableau` (`ARS(4,4,3)`).
Sections 5–6 of `arXiv:2302.05235` use `ARK3(2)4L[2]SA` and `ARK4(3)6L[2]SA` from
Kennedy–Carpenter (2003, Appendix C), whose entries are omitted from `body.tex`. -/
theorem ars443Tableau_imexMRRKUpdate_preserves_linear (bI bE : Fin ℓ → Fin 5 → ℝ)
    (Λ : E →ₗ[ℝ] W) (L : E →ₗ[ℝ] E) (N : E → E) (hL : ∀ u, Λ (L u) = 0)
    (hN : ∀ u, Λ (N u) = 0) (dt : ℝ) (u₀ : E) (X : Fin 5 → E) (γ : Fin ℓ → ℝ) :
    Λ (imexMRRKUpdate ars443Tableau bI bE L N dt u₀ X γ) = Λ u₀ :=
  imexMRRKUpdate_preserves_linear ars443Tableau bI bE Λ L N hL hN dt u₀ X γ
end IMEXMRRK

end Papers.arxiv_2302_05235
