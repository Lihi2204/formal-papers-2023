module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v1), https://arxiv.org/abs/2305.05860v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.Multiplex
public import Papers.arxiv_2305_05860.CrossLaplacianMatrix
public import Papers.arxiv_2305_05860.SpectralHubs
public import Papers.arxiv_2305_05860.Fig3CrossBetti

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cross-Laplacian Matrices and Exact Spectra for Figure 3

Complete formal verification of the `9 × 9` cross-Laplacian matrices and exact spectra of
`fig3Bicomplex` (`hodge.tex:165, 237, 266, 311`). Harmonic cross-hubs, Table
`SI_harmonic-xcycles`, principal cross-hubs, and spectral persistence bars are formalized in
`Papers.arxiv_2305_05860.Fig3Hubs`.

## Main declarations

- `Papers.arxiv_2305_05860.fig3TopLaplacianMat`,
  `Papers.arxiv_2305_05860.fig3BotLaplacianMat`,
  `Papers.arxiv_2305_05860.topCrossLaplacianMatrix_fig3Bicomplex_eq`,
  `Papers.arxiv_2305_05860.botCrossLaplacianMatrix_fig3Bicomplex_eq`.
- `Papers.arxiv_2305_05860.fig3FormVecEquiv`,
  `Papers.arxiv_2305_05860.fig3TopEigVec`,
  `Papers.arxiv_2305_05860.fig3TopEigVal`,
  `Papers.arxiv_2305_05860.fig3BotEigVec`,
  `Papers.arxiv_2305_05860.fig3BotEigVal`,
  `Papers.arxiv_2305_05860.hasEigenvalue_topCrossLaplacian_fig3_iff`,
  `Papers.arxiv_2305_05860.hasEigenvalue_botCrossLaplacian_fig3_iff`,
  `Papers.arxiv_2305_05860.fig3TopCrossLaplacian_not_posDef`,
  `Papers.arxiv_2305_05860.topMaxEigenvalue_fig3Bicomplex`,
  `Papers.arxiv_2305_05860.botMaxEigenvalue_fig3Bicomplex`.

## Source correspondence

- `hodge.tex:165, 237, 266, 311`: `9 × 9` matrices `L^T_{0,0}` and `L^B_{0,0}`, exact spectra
  `{0, 1, 2, 3, 5}` and `{0, 1, 2, 4}`, and largest eigenvalues `\lambda^T_{\max} = 5` and
  `\lambda^B_{\max} = 4`.

## Formalization Notes

- `hodge.tex:77` claims `L^T_{k,l}` is positive definite; `fig3TopCrossLaplacian_not_posDef`
  exhibits a nonzero kernel form with zero quadratic form (`fig3Bicomplex`, `(0, 0)`).
-/

public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_05860

/-! ### 1. Exact `9 × 9` cross-Laplacian matrices of `fig3Bicomplex` (`hodge.tex:266`) -/

section Fig3CrossLaplacianMatrices

/-- Sum over `Fin 9` expanded as nine explicit terms. -/
theorem sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ i : Fin 9, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have huniv : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ac_rfl

/-- Exact `9 × 9` top `(0, 0)`-cross-Laplacian matrix rows for `fig3Bicomplex`. -/
@[expose] def fig3TopLaplacianRows : Fin 9 → Fin 9 → ℝ :=
  ![ ![2, 0, 1, 1, 0, 1, 0, 0, 0],
     ![0, 3, 0, 1, 0, 1, 0, 0, 0],
     ![1, 0, 2, 1, 0, 1, 0, 0, 0],
     ![1, 1, 1, 1, 0, 1, 0, 0, 0],
     ![0, 0, 0, 0, 1, 0, 0, 1, 0],
     ![1, 1, 1, 1, 0, 1, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 1, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 1] ]

/-- Exact `9 × 9` bottom `(0, 0)`-cross-Laplacian matrix rows for `fig3Bicomplex`. -/
def fig3BotLaplacianRows : Fin 9 → Fin 9 → ℝ :=
  ![ ![1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 1, 0, 0, 0, 0],
     ![0, 0, 0, 1, 1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 2, 0, 1, 1],
     ![0, 0, 0, 0, 0, 0, 2, 1, 1],
     ![0, 0, 0, 0, 0, 1, 1, 2, 0],
     ![0, 0, 0, 0, 0, 1, 1, 0, 2] ]

/-- Exact `9 × 9` unit-weight top `(0, 0)`-cross-Laplacian matrix `L^T_{0,0}` of `fig3Bicomplex`
indexed by `fig3CrossEdges` (`hodge.tex:266`). -/
@[expose] def fig3TopLaplacianMat : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fig3TopLaplacianRows

/-- Exact `9 × 9` unit-weight bottom `(0, 0)`-cross-Laplacian matrix `L^B_{0,0}` of `fig3Bicomplex`
indexed by `fig3CrossEdges` (`hodge.tex:266`). -/
def fig3BotLaplacianMat : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fig3BotLaplacianRows

/-- Definitional entry lemma for `fig3TopLaplacianMat`. -/
theorem fig3TopLaplacianMat_apply (i j : Fin 9) :
    fig3TopLaplacianMat i j = fig3TopLaplacianRows i j := rfl

/-- Explicit row table definition for `fig3TopLaplacianRows`. -/
theorem fig3TopLaplacianRows_def :
    fig3TopLaplacianRows =
      ![ ![2, 0, 1, 1, 0, 1, 0, 0, 0],
         ![0, 3, 0, 1, 0, 1, 0, 0, 0],
         ![1, 0, 2, 1, 0, 1, 0, 0, 0],
         ![1, 1, 1, 1, 0, 1, 0, 0, 0],
         ![0, 0, 0, 0, 1, 0, 0, 1, 0],
         ![1, 1, 1, 1, 0, 1, 0, 0, 0],
         ![0, 0, 0, 0, 0, 0, 1, 0, 0],
         ![0, 0, 0, 0, 1, 0, 0, 1, 0],
         ![0, 0, 0, 0, 0, 0, 0, 0, 1] ] := rfl

private theorem degTO_fig3Bicomplex_symm (i : Fin 9) :
    fig3Bicomplex.degTO fig3Bicomplex.unitWeight (fig3CellZeroZeroEquiv.symm i) =
      if i = 0 ∨ i = 2 then 1 else if i = 1 then 2 else 0 := by
  classical
  let c01 : fig3Bicomplex.Cell (0 + 1 : ℤ) 0 :=
    ⟨({0, 1}, {1}), (mem_fig3Bicomplex_cell_one_zero_iff.mpr (Or.inl rfl)).1,
      by decide, by decide⟩
  let c12 : fig3Bicomplex.Cell (0 + 1 : ℤ) 0 :=
    ⟨({1, 2}, {1}), (mem_fig3Bicomplex_cell_one_zero_iff.mpr (Or.inr rfl)).1,
      by decide, by decide⟩
  have hne01 : c01 ≠ c12 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h
    have hdec : ({0, 1} : Finset (Fin 8)) ≠ {1, 2} := by decide
    exact hdec hv
  let eqv : fig3Bicomplex.Cell (0 + 1 : ℤ) 0 ≃ Fin 2 :=
    { toFun := fun c ↦ if c = c01 then 0 else 1
      invFun := fun k ↦ if k = 0 then c01 else c12
      left_inv := fun c ↦ by
        rcases mem_fig3Bicomplex_cell_one_zero_iff.mp c.2 with h | h
        · have hc : c = c01 := CrossBicomplex.Cell.ext h
          simp [hc]
        · have hc : c = c12 := CrossBicomplex.Cell.ext h
          simp [hc, hne01.symm]
      right_inv := fun k ↦ by fin_cases k <;> simp [hne01.symm] }
  rw [CrossBicomplex.degTO_eq_sum, ← Equiv.sum_comp eqv.symm, Fin.sum_univ_two]
  dsimp only [eqv, Equiv.coe_fn_symm_mk, Function.comp_def]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    CrossBicomplex.unitWeight_apply, fig3CellZeroZeroEquiv_symm_val]
  fin_cases i <;> simp [c01, c12, fig3CrossEdges_def]
  norm_num

private theorem degBO_fig3Bicomplex_symm (i : Fin 9) :
    fig3Bicomplex.degBO fig3Bicomplex.unitWeight (fig3CellZeroZeroEquiv.symm i) =
      if i.1 ≤ 4 then 0 else 1 := by
  classical
  let c12 : fig3Bicomplex.Cell 0 (0 + 1 : ℤ) :=
    ⟨({6}, {1, 2}), (mem_fig3Bicomplex_cell_zero_one_iff.mpr (Or.inl rfl)).1,
      by decide, by decide⟩
  let c45 : fig3Bicomplex.Cell 0 (0 + 1 : ℤ) :=
    ⟨({6}, {4, 5}), (mem_fig3Bicomplex_cell_zero_one_iff.mpr (Or.inr rfl)).1,
      by decide, by decide⟩
  have hne12 : c12 ≠ c45 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.2) h
    have hdec : ({1, 2} : Finset (Fin 6)) ≠ {4, 5} := by decide
    exact hdec hv
  let eqv : fig3Bicomplex.Cell 0 (0 + 1 : ℤ) ≃ Fin 2 :=
    { toFun := fun c ↦ if c = c12 then 0 else 1
      invFun := fun k ↦ if k = 0 then c12 else c45
      left_inv := fun c ↦ by
        rcases mem_fig3Bicomplex_cell_zero_one_iff.mp c.2 with h | h
        · have hc : c = c12 := CrossBicomplex.Cell.ext h
          simp [hc]
        · have hc : c = c45 := CrossBicomplex.Cell.ext h
          simp [hc, hne12.symm]
      right_inv := fun k ↦ by fin_cases k <;> simp [hne12.symm] }
  rw [CrossBicomplex.degBO_eq_sum, ← Equiv.sum_comp eqv.symm, Fin.sum_univ_two]
  dsimp only [eqv, Equiv.coe_fn_symm_mk, Function.comp_def]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    CrossBicomplex.unitWeight_apply, fig3CellZeroZeroEquiv_symm_val]
  fin_cases i <;> simp [c12, c45, fig3CrossEdges_def]

private theorem fig3_topPair_mem_iff (u u' : Fin 8) (v : Fin 6) :
    ((({u, u'} : Finset (Fin 8)), ({v} : Finset (Fin 6))) ∈ fig3Bicomplex) ↔
      (u = u' ∧ (u, v) ∈ fig3CrossEdges) ∨
      (u ≠ u' ∧ v = 1 ∧
        ((u = 0 ∧ u' = 1) ∨ (u = 1 ∧ u' = 0) ∨ (u = 1 ∧ u' = 2) ∨ (u = 2 ∧ u' = 1))) := by
  by_cases huu' : u = u'
  · subst huu'
    simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
    exact mem_fig3Bicomplex_zero_zero_iff u v
  · simp only [huu', false_and, ne_eq, not_false_eq_true, true_and, false_or]
    have hcard : ({u, u'} : Finset (Fin 8)).card = 2 := Finset.card_pair huu'
    rw [show ((({u, u'} : Finset (Fin 8)), ({v} : Finset (Fin 6))) ∈ fig3Bicomplex) ↔
        ((({u, u'} : Finset (Fin 8)), ({v} : Finset (Fin 6))) = ({0, 1}, {1}) ∨
          (({u, u'} : Finset (Fin 8)), ({v} : Finset (Fin 6))) = ({1, 2}, {1})) from
      ⟨fun hm ↦ mem_fig3Bicomplex_cell_one_zero_iff.mp ⟨hm, by simp [hcard], by simp⟩,
        fun h ↦ (mem_fig3Bicomplex_cell_one_zero_iff.mpr h).1⟩]
    fin_cases u <;> fin_cases u' <;> fin_cases v <;> decide

private theorem fig3_botPair_mem_iff (u : Fin 8) (v v' : Fin 6) :
    ((({u} : Finset (Fin 8)), ({v, v'} : Finset (Fin 6))) ∈ fig3Bicomplex) ↔
      (v = v' ∧ (u, v) ∈ fig3CrossEdges) ∨
      (v ≠ v' ∧ u = 6 ∧
        ((v = 1 ∧ v' = 2) ∨ (v = 2 ∧ v' = 1) ∨ (v = 4 ∧ v' = 5) ∨ (v = 5 ∧ v' = 4))) := by
  by_cases hvv' : v = v'
  · subst hvv'
    simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
    exact mem_fig3Bicomplex_zero_zero_iff u v
  · simp only [hvv', false_and, ne_eq, not_false_eq_true, true_and, false_or]
    have hcard : ({v, v'} : Finset (Fin 6)).card = 2 := Finset.card_pair hvv'
    rw [show ((({u} : Finset (Fin 8)), ({v, v'} : Finset (Fin 6))) ∈ fig3Bicomplex) ↔
        ((({u} : Finset (Fin 8)), ({v, v'} : Finset (Fin 6))) = ({6}, {1, 2}) ∨
          (({u} : Finset (Fin 8)), ({v, v'} : Finset (Fin 6))) = ({6}, {4, 5})) from
      ⟨fun hm ↦ mem_fig3Bicomplex_cell_zero_one_iff.mp ⟨hm, by simp, by simp [hcard]⟩,
        fun h ↦ (mem_fig3Bicomplex_cell_zero_one_iff.mpr h).1⟩]
    fin_cases u <;> fin_cases v <;> fin_cases v' <;> decide

private theorem fig3_topPair_iff (i j : Fin 9) (hij : i ≠ j) :
      ((fig3CrossEdges[i].2 = fig3CrossEdges[j].2 ∧
          ¬ ((fig3CrossEdges[i].1 = fig3CrossEdges[j].1 ∧
                (fig3CrossEdges[i].1, fig3CrossEdges[i].2) ∈ fig3CrossEdges) ∨
            (fig3CrossEdges[i].1 ≠ fig3CrossEdges[j].1 ∧ fig3CrossEdges[i].2 = 1 ∧
              ((fig3CrossEdges[i].1 = 0 ∧ fig3CrossEdges[j].1 = 1) ∨
               (fig3CrossEdges[i].1 = 1 ∧ fig3CrossEdges[j].1 = 0) ∨
               (fig3CrossEdges[i].1 = 1 ∧ fig3CrossEdges[j].1 = 2) ∨
               (fig3CrossEdges[i].1 = 2 ∧ fig3CrossEdges[j].1 = 1))))) ↔
        (i = 0 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨
        (i = 1 ∧ (j = 3 ∨ j = 5)) ∨
        (i = 2 ∧ (j = 0 ∨ j = 3 ∨ j = 5)) ∨
        (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 5)) ∨
        (i = 4 ∧ j = 7) ∨
        (i = 5 ∧ (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3)) ∨
        (i = 7 ∧ j = 4)) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem fig3_botPair_iff (i j : Fin 9) (hij : i ≠ j) :
      ((fig3CrossEdges[i].1 = fig3CrossEdges[j].1 ∧
          ¬ ((fig3CrossEdges[i].2 = fig3CrossEdges[j].2 ∧
                (fig3CrossEdges[i].1, fig3CrossEdges[i].2) ∈ fig3CrossEdges) ∨
            (fig3CrossEdges[i].2 ≠ fig3CrossEdges[j].2 ∧ fig3CrossEdges[i].1 = 6 ∧
              ((fig3CrossEdges[i].2 = 1 ∧ fig3CrossEdges[j].2 = 2) ∨
               (fig3CrossEdges[i].2 = 2 ∧ fig3CrossEdges[j].2 = 1) ∨
               (fig3CrossEdges[i].2 = 4 ∧ fig3CrossEdges[j].2 = 5) ∨
               (fig3CrossEdges[i].2 = 5 ∧ fig3CrossEdges[j].2 = 4))))) ↔
        ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
        ((i = 5 ∨ i = 6) ∧ (j = 7 ∨ j = 8)) ∨
        ((i = 7 ∨ i = 8) ∧ (j = 5 ∨ j = 6)))) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Under `fig3CellZeroZeroEquiv`, `topCrossLaplacianMatrix` at unit weight equals
`fig3TopLaplacianMat`. -/
theorem topCrossLaplacianMatrix_fig3Bicomplex_eq (i j : Fin 9) :
    topCrossLaplacianMatrix fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0
        (fig3CellZeroZeroEquiv.symm i) (fig3CellZeroZeroEquiv.symm j) =
      fig3TopLaplacianMat i j := by
  classical
  rw [topCrossLaplacianMatrix_unitWeight_zero_zero_eq]
  have h1 : (fig3Bicomplex.cellZeroZeroEquiv (fig3CellZeroZeroEquiv.symm i)).1 =
      fig3CrossEdges[i] := by
    rw [CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff]; rfl
  have h2 : (fig3Bicomplex.cellZeroZeroEquiv (fig3CellZeroZeroEquiv.symm j)).1 =
      fig3CrossEdges[j] := by
    rw [CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff]; rfl
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, degTO_fig3Bicomplex_symm]
    fin_cases i <;> simp [fig3TopLaplacianMat, fig3TopLaplacianRows] <;> norm_num
  · have hns : fig3CellZeroZeroEquiv.symm i ≠ fig3CellZeroZeroEquiv.symm j :=
      fun h ↦ hij (fig3CellZeroZeroEquiv.symm.injective h)
    rw [ite_eq_right hns, h1, h2, fig3_topPair_mem_iff]
    simp only [fig3_topPair_iff i j hij]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [fig3TopLaplacianMat, fig3TopLaplacianRows]

/-- Under `fig3CellZeroZeroEquiv`, `botCrossLaplacianMatrix` at unit weight equals
`fig3BotLaplacianMat`. -/
theorem botCrossLaplacianMatrix_fig3Bicomplex_eq (i j : Fin 9) :
    botCrossLaplacianMatrix fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0
        (fig3CellZeroZeroEquiv.symm i) (fig3CellZeroZeroEquiv.symm j) =
      fig3BotLaplacianMat i j := by
  classical
  rw [botCrossLaplacianMatrix_unitWeight_zero_zero_eq]
  have h1 : (fig3Bicomplex.cellZeroZeroEquiv (fig3CellZeroZeroEquiv.symm i)).1 =
      fig3CrossEdges[i] := by
    rw [CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff]; rfl
  have h2 : (fig3Bicomplex.cellZeroZeroEquiv (fig3CellZeroZeroEquiv.symm j)).1 =
      fig3CrossEdges[j] := by
    rw [CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff]; rfl
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, degBO_fig3Bicomplex_symm]
    fin_cases i <;> simp [fig3BotLaplacianMat, fig3BotLaplacianRows] <;> norm_num
  · have hns : fig3CellZeroZeroEquiv.symm i ≠ fig3CellZeroZeroEquiv.symm j :=
      fun h ↦ hij (fig3CellZeroZeroEquiv.symm.injective h)
    rw [ite_eq_right hns, h1, h2, fig3_botPair_mem_iff]
    simp only [fig3_botPair_iff i j hij]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [fig3BotLaplacianMat, fig3BotLaplacianRows]

end Fig3CrossLaplacianMatrices

/-! ### 2. Exact orthogonal eigenbases and spectra of `L^T_{0,0}` and `L^B_{0,0}` -/

section Fig3Spectra

/-- Orthogonal eigenvectors of `fig3TopLaplacianMat`. -/
@[expose] def fig3TopEigVec : Fin 9 → (Fin 9 → ℝ)
  | 0 => ![0, 0, 0, 0, 1, 0, 0, -1, 0]
  | 1 => ![1, 1, 1, -3, 0, 0, 0, 0, 0]
  | 2 => ![1, 1, 1, 1, 0, -4, 0, 0, 0]
  | 3 => ![0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 4 => ![0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 5 => ![1, 0, -1, 0, 0, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 1, 0, 0, 1, 0]
  | 7 => ![1, -2, 1, 0, 0, 0, 0, 0, 0]
  | 8 => ![1, 1, 1, 1, 0, 1, 0, 0, 0]

/-- Eigenvalues corresponding to `fig3TopEigVec`. -/
@[expose] def fig3TopEigVal : Fin 9 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 5

/-- Entrywise values of `fig3TopEigVec`. -/
theorem fig3TopEigVec_eq (i : Fin 9) :
    fig3TopEigVec i = match i with
      | 0 => ![0, 0, 0, 0, 1, 0, 0, -1, 0]
      | 1 => ![1, 1, 1, -3, 0, 0, 0, 0, 0]
      | 2 => ![1, 1, 1, 1, 0, -4, 0, 0, 0]
      | 3 => ![0, 0, 0, 0, 0, 0, 1, 0, 0]
      | 4 => ![0, 0, 0, 0, 0, 0, 0, 0, 1]
      | 5 => ![1, 0, -1, 0, 0, 0, 0, 0, 0]
      | 6 => ![0, 0, 0, 0, 1, 0, 0, 1, 0]
      | 7 => ![1, -2, 1, 0, 0, 0, 0, 0, 0]
      | 8 => ![1, 1, 1, 1, 0, 1, 0, 0, 0] := by
  fin_cases i <;> rfl

/-- Entrywise values of `fig3TopEigVal`. -/
theorem fig3TopEigVal_eq (i : Fin 9) :
    fig3TopEigVal i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => 1
      | 4 => 1
      | 5 => 1
      | 6 => 2
      | 7 => 3
      | 8 => 5 := by
  fin_cases i <;> rfl

/-- Coordinates of `v : Fin 9 → ℝ` in the orthogonal basis `fig3TopEigVec`. -/
def fig3TopCoord (v : Fin 9 → ℝ) : Fin 9 → ℝ
  | 0 => (v 4 - v 7) / 2
  | 1 => (v 0 + v 1 + v 2 - 3 * v 3) / 12
  | 2 => (v 0 + v 1 + v 2 + v 3 - 4 * v 5) / 20
  | 3 => v 6
  | 4 => v 8
  | 5 => (v 0 - v 2) / 2
  | 6 => (v 4 + v 7) / 2
  | 7 => (v 0 - 2 * v 1 + v 2) / 6
  | 8 => (v 0 + v 1 + v 2 + v 3 + v 5) / 5

private theorem fig3TopLaplacianMat_mulVec_eigVec (i : Fin 9) :
    fig3TopLaplacianMat *ᵥ fig3TopEigVec i = fig3TopEigVal i • fig3TopEigVec i := by
  ext k
  simp only [Matrix.mulVec, dotProduct, sum_univ_nine, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases k <;>
    simp [fig3TopLaplacianMat, fig3TopLaplacianRows, fig3TopEigVec, fig3TopEigVal] <;> norm_num

/-- Orthogonal expansion of `v : Fin 9 → ℝ` along `fig3TopEigVec`. -/
theorem fig3TopEigVec_decomp (v : Fin 9 → ℝ) :
    v = ∑ i : Fin 9, fig3TopCoord v i • fig3TopEigVec i := by
  ext k
  simp only [Finset.sum_apply, sum_univ_nine, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [fig3TopCoord, fig3TopEigVec] <;> ring

private theorem fig3TopCoord_eigVec (i j : Fin 9) :
    fig3TopCoord (fig3TopEigVec i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [fig3TopCoord, fig3TopEigVec] <;> norm_num

private theorem fig3TopCoord_linear_comb (c : Fin 9 → ℝ) (j : Fin 9) :
    fig3TopCoord (∑ i : Fin 9, c i • fig3TopEigVec i) j = c j := by
  have hlin_add : ∀ u w : Fin 9 → ℝ,
      fig3TopCoord (u + w) j = fig3TopCoord u j + fig3TopCoord w j := by
    intro u w; fin_cases j <;> simp [fig3TopCoord] <;> ring
  have hlin_smul : ∀ (r : ℝ) (u : Fin 9 → ℝ),
      fig3TopCoord (r • u) j = r * fig3TopCoord u j := by
    intro r u; fin_cases j <;> simp [fig3TopCoord] <;> ring
  have hsum : ∀ s : Finset (Fin 9),
      fig3TopCoord (∑ i ∈ s, c i • fig3TopEigVec i) j =
        ∑ i ∈ s, c i * fig3TopCoord (fig3TopEigVec i) j := by
    intro s
    induction s using Finset.induction_on with
    | empty => fin_cases j <;> simp [fig3TopCoord]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin_add, hlin_smul, ih]
  rw [hsum]
  simp [fig3TopCoord_eigVec]

/-- Linear equivalence identifying unit-weight `(0, 0)`-cross-forms on `fig3Bicomplex` with
`Fin 9 → ℝ` via `fig3CellZeroZeroEquiv`. -/
@[expose] def fig3FormVecEquiv :
    WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 ≃ₗ[ℝ] (Fin 9 → ℝ) where
  toFun φ i := φ (fig3CellZeroZeroEquiv.symm i)
  invFun v := WeightedCrossForm.mk (fun a ↦ v (fig3CellZeroZeroEquiv a))
  left_inv φ := by
    ext a
    change φ (fig3CellZeroZeroEquiv.symm (fig3CellZeroZeroEquiv a)) = φ a
    rw [fig3CellZeroZeroEquiv.symm_apply_apply]
  right_inv v := by
    ext i
    change v (fig3CellZeroZeroEquiv (fig3CellZeroZeroEquiv.symm i)) = v i
    rw [fig3CellZeroZeroEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `fig3FormVecEquiv φ` at index `i`. -/
@[simp] theorem fig3FormVecEquiv_apply
    (φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0) (i : Fin 9) :
    fig3FormVecEquiv φ i = φ (fig3CellZeroZeroEquiv.symm i) := rfl

/-- Evaluation of `fig3FormVecEquiv.symm v` at the `i`-th cross-edge. -/
theorem fig3FormVecEquiv_symm_apply (v : Fin 9 → ℝ) (i : Fin 9) :
    fig3FormVecEquiv.symm v (fig3CellZeroZeroEquiv.symm i) = v i := by
  change v (fig3CellZeroZeroEquiv (fig3CellZeroZeroEquiv.symm i)) = v i
  rw [fig3CellZeroZeroEquiv.apply_symm_apply]

/-- Matrix compatibility of `topCrossLaplacian` under `fig3FormVecEquiv`. -/
theorem fig3FormVecEquiv_topCrossLaplacian
    (φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0) :
    fig3FormVecEquiv (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 φ) =
      fig3TopLaplacianMat *ᵥ fig3FormVecEquiv φ := by
  classical
  ext i
  change (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
    (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 φ)
    (fig3CellZeroZeroEquiv.symm i) = _
  rw [topCrossLaplacian_apply_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp fig3CellZeroZeroEquiv.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [topCrossLaplacianMatrix_fig3Bicomplex_eq]
  rfl

private theorem fig3Top_eigenspace_coord_eq {μ : ℝ}
    {φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0}
    (hφ : φ ∈ Module.End.eigenspace (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap μ)
    (j : Fin 9) :
    fig3TopCoord (fig3FormVecEquiv φ) j * (μ - fig3TopEigVal j) = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hφ
  have hvec : fig3TopLaplacianMat *ᵥ fig3FormVecEquiv φ = μ • fig3FormVecEquiv φ := by
    rw [← fig3FormVecEquiv_topCrossLaplacian]
    exact (congrArg fig3FormVecEquiv hφ).trans (map_smul fig3FormVecEquiv μ φ)
  have hdec := fig3TopEigVec_decomp (fig3FormVecEquiv φ)
  have hmul : fig3TopLaplacianMat *ᵥ fig3FormVecEquiv φ =
      ∑ i : Fin 9, (fig3TopCoord (fig3FormVecEquiv φ) i * fig3TopEigVal i) • fig3TopEigVec i := by
    conv_lhs => rw [hdec]
    ext k
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrArg (fun u ↦ u k) (fig3TopLaplacianMat_mulVec_eigVec i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc ∑ l : Fin 9, fig3TopLaplacianMat k l * (fig3TopCoord (fig3FormVecEquiv φ) i *
          fig3TopEigVec i l)
        = fig3TopCoord (fig3FormVecEquiv φ) i *
            ∑ l : Fin 9, fig3TopLaplacianMat k l * fig3TopEigVec i l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = fig3TopCoord (fig3FormVecEquiv φ) i * (fig3TopEigVal i * fig3TopEigVec i k) := by rw [hi]
      _ = fig3TopCoord (fig3FormVecEquiv φ) i * fig3TopEigVal i * fig3TopEigVec i k := by ring
  have hsmul : μ • fig3FormVecEquiv φ =
      ∑ i : Fin 9, (fig3TopCoord (fig3FormVecEquiv φ) i * μ) • fig3TopEigVec i := by
    conv_lhs => rw [hdec]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
  rw [hmul, hsmul] at hvec
  have hc1 := fig3TopCoord_linear_comb
    (fun i ↦ fig3TopCoord (fig3FormVecEquiv φ) i * fig3TopEigVal i) j
  have hc2 := fig3TopCoord_linear_comb
    (fun i ↦ fig3TopCoord (fig3FormVecEquiv φ) i * μ) j
  rw [hvec, hc2] at hc1
  linarith

/-- Vanishing of off-eigenvalue coordinates in `fig3TopEigVec` for any `μ`-eigenvector. -/
theorem fig3TopCoord_eq_zero_of_ne {μ : ℝ}
    {φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0}
    (hφ : φ ∈ Module.End.eigenspace (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap μ)
    (i : Fin 9) (hne : μ ≠ fig3TopEigVal i) :
    fig3TopCoord (fig3FormVecEquiv φ) i = 0 :=
  (mul_eq_zero.mp (fig3Top_eigenspace_coord_eq hφ i)).resolve_right (sub_ne_zero.mpr hne)

/-- Each `fig3TopEigVec i` defines an eigenvector in the `fig3TopEigVal i`-eigenspace of
`L^T_{0,0}`. -/
theorem fig3TopEigVec_mem_eigenspace (i : Fin 9) :
    fig3FormVecEquiv.symm (fig3TopEigVec i) ∈
      Module.End.eigenspace (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap
        (fig3TopEigVal i) := by
  rw [Module.End.mem_eigenspace_iff]
  apply fig3FormVecEquiv.injective
  change fig3FormVecEquiv (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
    (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0
    (fig3FormVecEquiv.symm (fig3TopEigVec i))) = _
  rw [fig3FormVecEquiv_topCrossLaplacian, map_smul, fig3FormVecEquiv.apply_symm_apply,
    fig3TopLaplacianMat_mulVec_eigVec]

/-- Exact eigenvalues of `L^T_{0,0}` on `fig3Bicomplex`: `{0, 1, 2, 3, 5}` (`hodge.tex:165, 311`).
-/
theorem hasEigenvalue_topCrossLaplacian_fig3_iff (μ : ℝ) :
    Module.End.HasEigenvalue (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap μ ↔
      μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 ∨ μ = 5 := by
  constructor
  · intro hμ
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := hμ.exists_hasEigenvector
    have hvec_ne : fig3FormVecEquiv φ ≠ 0 :=
      fun h0 ↦ hφ_ne (fig3FormVecEquiv.injective (by simpa using h0))
    have hex : ∃ j : Fin 9, fig3TopCoord (fig3FormVecEquiv φ) j ≠ 0 := by
      by_contra hno; push Not at hno
      apply hvec_ne
      rw [fig3TopEigVec_decomp (fig3FormVecEquiv φ)]
      simp [hno]
    obtain ⟨j, hj⟩ := hex
    have hmul := fig3Top_eigenspace_coord_eq hφ_mem j
    have heq : μ = fig3TopEigVal j := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hj)
    fin_cases j <;> simp [fig3TopEigVal] at heq <;> simp [heq]
  · intro hcases
    have hex_i : ∃ i : Fin 9, fig3TopEigVal i = μ := by
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
    obtain ⟨i, rfl⟩ := hex_i
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := fig3FormVecEquiv.symm (fig3TopEigVec i)) ⟨fig3TopEigVec_mem_eigenspace i, ?_⟩
    intro h0
    have hcoord := congrArg (fun v ↦ fig3TopCoord v i) (congrArg fig3FormVecEquiv h0)
    rw [fig3FormVecEquiv.apply_symm_apply, map_zero, fig3TopCoord_eigVec, ite_eq_left rfl]
      at hcoord
    have h0' : fig3TopCoord (0 : Fin 9 → ℝ) i = 0 := by fin_cases i <;> simp [fig3TopCoord]
    linarith

/-- Nonemptiness of the `(0, 0)`-cells of `fig3Bicomplex`. -/
instance instNonemptyFig3CellZeroZero : Nonempty (fig3Bicomplex.Cell 0 0) :=
  ⟨fig3CellZeroZeroEquiv.symm 0⟩

/-- Concrete counterexample to positive definiteness (`hodge.tex:77`): `fig3Bicomplex` at `(0, 0)`
has a nonzero cross-form `φ` satisfying `⟪L^T_{0,0} φ, φ⟫ = 0`. -/
theorem fig3TopCrossLaplacian_not_posDef :
    ∃ φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0,
      φ ≠ 0 ∧
        ⟪topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
          (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 φ, φ⟫_ℝ = 0 := by
  refine ⟨fig3FormVecEquiv.symm (fig3TopEigVec 0), ?_, ?_⟩
  · intro h0
    have hcoord := congrArg (fun v ↦ v 4) (congrArg fig3FormVecEquiv h0)
    rw [fig3FormVecEquiv.apply_symm_apply, map_zero] at hcoord
    simp [fig3TopEigVec] at hcoord
  · have heig := fig3TopEigVec_mem_eigenspace 0
    rw [Module.End.mem_eigenspace_iff] at heig
    have hker : topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0
        (fig3FormVecEquiv.symm (fig3TopEigVec 0)) = 0 := by
      simpa [fig3TopEigVal] using heig
    rw [hker, inner_zero_left]

/-- The largest eigenvalue of `L^T_{0,0}` on `fig3Bicomplex` is `\lambda^T_{\max} = 5`
(`hodge.tex:311`). -/
theorem topMaxEigenvalue_fig3Bicomplex :
    topMaxEigenvalue fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 = 5 := by
  classical
  apply le_antisymm
  · apply csSup_le (nonempty_hasEigenvalue_topCrossLaplacian _ _ _ 0 0)
    intro μ hμ
    rcases (hasEigenvalue_topCrossLaplacian_fig3_iff μ).mp hμ with rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · exact le_topMaxEigenvalue _ _ _ ((hasEigenvalue_topCrossLaplacian_fig3_iff 5).mpr (by simp))

/-- Orthogonal eigenvectors of `fig3BotLaplacianMat`. -/
def fig3BotEigVec : Fin 9 → (Fin 9 → ℝ)
  | 0 => ![0, 0, 0, 1, -1, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 0, 0, 1, 1, -1, -1]
  | 2 => ![1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => ![0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, 1, 1, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 1, -1, 0, 0]
  | 7 => ![0, 0, 0, 0, 0, 0, 0, 1, -1]
  | 8 => ![0, 0, 0, 0, 0, 1, 1, 1, 1]

/-- Eigenvalues corresponding to `fig3BotEigVec`. -/
@[expose] def fig3BotEigVal : Fin 9 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 4

/-- Entrywise values of `fig3BotEigVec`. -/
theorem fig3BotEigVec_eq (i : Fin 9) :
    fig3BotEigVec i = match i with
      | 0 => ![0, 0, 0, 1, -1, 0, 0, 0, 0]
      | 1 => ![0, 0, 0, 0, 0, 1, 1, -1, -1]
      | 2 => ![1, 0, 0, 0, 0, 0, 0, 0, 0]
      | 3 => ![0, 1, 0, 0, 0, 0, 0, 0, 0]
      | 4 => ![0, 0, 1, 0, 0, 0, 0, 0, 0]
      | 5 => ![0, 0, 0, 1, 1, 0, 0, 0, 0]
      | 6 => ![0, 0, 0, 0, 0, 1, -1, 0, 0]
      | 7 => ![0, 0, 0, 0, 0, 0, 0, 1, -1]
      | 8 => ![0, 0, 0, 0, 0, 1, 1, 1, 1] := by
  fin_cases i <;> rfl

/-- Entrywise values of `fig3BotEigVal`. -/
theorem fig3BotEigVal_eq (i : Fin 9) :
    fig3BotEigVal i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => 1
      | 3 => 1
      | 4 => 1
      | 5 => 2
      | 6 => 2
      | 7 => 2
      | 8 => 4 := by
  fin_cases i <;> rfl

/-- Coordinates of `v : Fin 9 → ℝ` in the orthogonal basis `fig3BotEigVec`. -/
def fig3BotCoord (v : Fin 9 → ℝ) : Fin 9 → ℝ
  | 0 => (v 3 - v 4) / 2
  | 1 => (v 5 + v 6 - v 7 - v 8) / 4
  | 2 => v 0
  | 3 => v 1
  | 4 => v 2
  | 5 => (v 3 + v 4) / 2
  | 6 => (v 5 - v 6) / 2
  | 7 => (v 7 - v 8) / 2
  | 8 => (v 5 + v 6 + v 7 + v 8) / 4

private theorem fig3BotLaplacianMat_mulVec_eigVec (i : Fin 9) :
    fig3BotLaplacianMat *ᵥ fig3BotEigVec i = fig3BotEigVal i • fig3BotEigVec i := by
  ext k
  simp only [Matrix.mulVec, dotProduct, sum_univ_nine, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases k <;>
    simp [fig3BotLaplacianMat, fig3BotLaplacianRows, fig3BotEigVec, fig3BotEigVal] <;> norm_num

/-- Orthogonal expansion of `v : Fin 9 → ℝ` along `fig3BotEigVec`. -/
theorem fig3BotEigVec_decomp (v : Fin 9 → ℝ) :
    v = ∑ i : Fin 9, fig3BotCoord v i • fig3BotEigVec i := by
  ext k
  simp only [Finset.sum_apply, sum_univ_nine, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [fig3BotCoord, fig3BotEigVec] <;> ring

private theorem fig3BotCoord_eigVec (i j : Fin 9) :
    fig3BotCoord (fig3BotEigVec i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [fig3BotCoord, fig3BotEigVec] <;> norm_num

private theorem fig3BotCoord_linear_comb (c : Fin 9 → ℝ) (j : Fin 9) :
    fig3BotCoord (∑ i : Fin 9, c i • fig3BotEigVec i) j = c j := by
  have hlin_add : ∀ u w : Fin 9 → ℝ,
      fig3BotCoord (u + w) j = fig3BotCoord u j + fig3BotCoord w j := by
    intro u w; fin_cases j <;> simp [fig3BotCoord] <;> ring
  have hlin_smul : ∀ (r : ℝ) (u : Fin 9 → ℝ),
      fig3BotCoord (r • u) j = r * fig3BotCoord u j := by
    intro r u; fin_cases j <;> simp [fig3BotCoord] <;> ring
  have hsum : ∀ s : Finset (Fin 9),
      fig3BotCoord (∑ i ∈ s, c i • fig3BotEigVec i) j =
        ∑ i ∈ s, c i * fig3BotCoord (fig3BotEigVec i) j := by
    intro s
    induction s using Finset.induction_on with
    | empty => fin_cases j <;> simp [fig3BotCoord]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin_add, hlin_smul, ih]
  rw [hsum]
  simp [fig3BotCoord_eigVec]

/-- Matrix compatibility of `botCrossLaplacian` under `fig3FormVecEquiv`. -/
theorem fig3FormVecEquiv_botCrossLaplacian
    (φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0) :
    fig3FormVecEquiv (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 φ) =
      fig3BotLaplacianMat *ᵥ fig3FormVecEquiv φ := by
  classical
  ext i
  change (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
    (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 φ)
    (fig3CellZeroZeroEquiv.symm i) = _
  rw [botCrossLaplacian_apply_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp fig3CellZeroZeroEquiv.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [botCrossLaplacianMatrix_fig3Bicomplex_eq]
  rfl

private theorem fig3Bot_eigenspace_coord_eq {μ : ℝ}
    {φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0}
    (hφ : φ ∈ Module.End.eigenspace (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap μ)
    (j : Fin 9) :
    fig3BotCoord (fig3FormVecEquiv φ) j * (μ - fig3BotEigVal j) = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hφ
  have hvec : fig3BotLaplacianMat *ᵥ fig3FormVecEquiv φ = μ • fig3FormVecEquiv φ := by
    rw [← fig3FormVecEquiv_botCrossLaplacian]
    exact (congrArg fig3FormVecEquiv hφ).trans (map_smul fig3FormVecEquiv μ φ)
  have hdec := fig3BotEigVec_decomp (fig3FormVecEquiv φ)
  have hmul : fig3BotLaplacianMat *ᵥ fig3FormVecEquiv φ =
      ∑ i : Fin 9, (fig3BotCoord (fig3FormVecEquiv φ) i * fig3BotEigVal i) • fig3BotEigVec i := by
    conv_lhs => rw [hdec]
    ext k
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrArg (fun u ↦ u k) (fig3BotLaplacianMat_mulVec_eigVec i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc ∑ l : Fin 9, fig3BotLaplacianMat k l * (fig3BotCoord (fig3FormVecEquiv φ) i *
          fig3BotEigVec i l)
        = fig3BotCoord (fig3FormVecEquiv φ) i *
            ∑ l : Fin 9, fig3BotLaplacianMat k l * fig3BotEigVec i l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = fig3BotCoord (fig3FormVecEquiv φ) i * (fig3BotEigVal i * fig3BotEigVec i k) := by rw [hi]
      _ = fig3BotCoord (fig3FormVecEquiv φ) i * fig3BotEigVal i * fig3BotEigVec i k := by ring
  have hsmul : μ • fig3FormVecEquiv φ =
      ∑ i : Fin 9, (fig3BotCoord (fig3FormVecEquiv φ) i * μ) • fig3BotEigVec i := by
    conv_lhs => rw [hdec]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
  rw [hmul, hsmul] at hvec
  have hc1 := fig3BotCoord_linear_comb
    (fun i ↦ fig3BotCoord (fig3FormVecEquiv φ) i * fig3BotEigVal i) j
  have hc2 := fig3BotCoord_linear_comb
    (fun i ↦ fig3BotCoord (fig3FormVecEquiv φ) i * μ) j
  rw [hvec, hc2] at hc1
  linarith

/-- Vanishing of off-eigenvalue coordinates in `fig3BotEigVec` for any `μ`-eigenvector. -/
theorem fig3BotCoord_eq_zero_of_ne {μ : ℝ}
    {φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0}
    (hφ : φ ∈ Module.End.eigenspace (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap μ)
    (i : Fin 9) (hne : μ ≠ fig3BotEigVal i) :
    fig3BotCoord (fig3FormVecEquiv φ) i = 0 :=
  (mul_eq_zero.mp (fig3Bot_eigenspace_coord_eq hφ i)).resolve_right (sub_ne_zero.mpr hne)

/-- Each `fig3BotEigVec i` defines an eigenvector in the `fig3BotEigVal i`-eigenspace of
`L^B_{0,0}`. -/
theorem fig3BotEigVec_mem_eigenspace (i : Fin 9) :
    fig3FormVecEquiv.symm (fig3BotEigVec i) ∈
      Module.End.eigenspace (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap
        (fig3BotEigVal i) := by
  rw [Module.End.mem_eigenspace_iff]
  apply fig3FormVecEquiv.injective
  change fig3FormVecEquiv (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
    (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0
    (fig3FormVecEquiv.symm (fig3BotEigVec i))) = _
  rw [fig3FormVecEquiv_botCrossLaplacian, map_smul, fig3FormVecEquiv.apply_symm_apply,
    fig3BotLaplacianMat_mulVec_eigVec]

/-- Exact eigenvalues of `L^B_{0,0}` on `fig3Bicomplex`: `{0, 1, 2, 4}` (`hodge.tex:237`). -/
theorem hasEigenvalue_botCrossLaplacian_fig3_iff (μ : ℝ) :
    Module.End.HasEigenvalue (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap μ ↔
      μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 4 := by
  constructor
  · intro hμ
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := hμ.exists_hasEigenvector
    have hvec_ne : fig3FormVecEquiv φ ≠ 0 :=
      fun h0 ↦ hφ_ne (fig3FormVecEquiv.injective (by simpa using h0))
    have hex : ∃ j : Fin 9, fig3BotCoord (fig3FormVecEquiv φ) j ≠ 0 := by
      by_contra hno; push Not at hno
      apply hvec_ne
      rw [fig3BotEigVec_decomp (fig3FormVecEquiv φ)]
      simp [hno]
    obtain ⟨j, hj⟩ := hex
    have hmul := fig3Bot_eigenspace_coord_eq hφ_mem j
    have heq : μ = fig3BotEigVal j := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hj)
    fin_cases j <;> simp [fig3BotEigVal] at heq <;> simp [heq]
  · intro hcases
    have hex_i : ∃ i : Fin 9, fig3BotEigVal i = μ := by
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨8, rfl⟩
    obtain ⟨i, rfl⟩ := hex_i
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := fig3FormVecEquiv.symm (fig3BotEigVec i)) ⟨fig3BotEigVec_mem_eigenspace i, ?_⟩
    intro h0
    have hcoord := congrArg (fun v ↦ fig3BotCoord v i) (congrArg fig3FormVecEquiv h0)
    rw [fig3FormVecEquiv.apply_symm_apply, map_zero, fig3BotCoord_eigVec, ite_eq_left rfl]
      at hcoord
    have h0' : fig3BotCoord (0 : Fin 9 → ℝ) i = 0 := by fin_cases i <;> simp [fig3BotCoord]
    linarith

/-- The largest eigenvalue of `L^B_{0,0}` on `fig3Bicomplex` is `\lambda^B_{\max} = 4`
(`hodge.tex:237`). -/
theorem botMaxEigenvalue_fig3Bicomplex :
    botMaxEigenvalue fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 = 4 := by
  classical
  apply le_antisymm
  · apply csSup_le (nonempty_hasEigenvalue_botCrossLaplacian _ _ _ 0 0)
    intro μ hμ
    rcases (hasEigenvalue_botCrossLaplacian_fig3_iff μ).mp hμ with rfl | rfl | rfl | rfl <;>
      norm_num
  · exact le_botMaxEigenvalue _ _ _ ((hasEigenvalue_botCrossLaplacian_fig3_iff 4).mpr (by simp))

end Fig3Spectra

end Papers.arxiv_2305_05860

end

end
