module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Dukes, Kate Nimegeers,
   "The linear system for Sudoku and a fractional completion threshold",
   arXiv:2310.15279 (arXiv:2310.15279v3), https://arxiv.org/abs/2310.15279,
   DOI: https://doi.org/10.5802/alco.375. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15279.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank, Kernel Basis, Orthogonal Projection, and Shift Lemma for the Sudoku Linear System

Section 2.2 and Subsection 2.3 of Dukes and
Nimegeers (`arXiv:2310.15279v3`, `linear-sudoku-arxiv3.tex`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_15279.rank_tileIncidenceMatrix`,
  `Papers.arxiv_2310_15279.rank_normalMatrix`,
  `Papers.arxiv_2310_15279.rank_normalMatrix_eq_rank_tileIncidenceMatrix`,
  `Papers.arxiv_2310_15279.finrank_ker_normalMatrix`
- `Papers.arxiv_2310_15279.kerVecRow`, `Papers.arxiv_2310_15279.kerVecCol`,
  `Papers.arxiv_2310_15279.kerVecSym`, `Papers.arxiv_2310_15279.kerVecBox`,
  `Papers.arxiv_2310_15279.kerVecRowBundle`, `Papers.arxiv_2310_15279.kerVecColBundle`,
  `Papers.arxiv_2310_15279.kernelGenerators`,
  `Papers.arxiv_2310_15279.span_kernelGenerators_eq_ker`
- `Papers.arxiv_2310_15279.permuteEdgeSymbol`,
  `Papers.arxiv_2310_15279.IsSymbolPermInvariant`,
  `Papers.arxiv_2310_15279.kernelRowColBoxSubspace`,
  `Papers.arxiv_2310_15279.kernelBundleSubspace`,
  `Papers.arxiv_2310_15279.finrank_kernelRowColBoxSubspace`,
  `Papers.arxiv_2310_15279.finrank_kernelBundleSubspace`,
  `Papers.arxiv_2310_15279.finrank_kernelRowColBoxSubspace_inf_kernelBundleSubspace_le`,
  `Papers.arxiv_2310_15279.finrank_kernelRowColBoxSubspace_inf_kernelBundleSubspace`,
  `Papers.arxiv_2310_15279.kernelRowColBoxSubspace_sup_kernelBundleSubspace_eq_ker`
- `Papers.arxiv_2310_15279.KernelBasisIdx`, `Papers.arxiv_2310_15279.kernelBasisVec`,
  `Papers.arxiv_2310_15279.linearIndependent_kernelBasisVec`,
  `Papers.arxiv_2310_15279.span_kernelBasisVec_eq_ker`,
  `Papers.arxiv_2310_15279.kernelBasis`
- `Papers.arxiv_2310_15279.kernelProj`, `Papers.arxiv_2310_15279.kernelProjSub`,
  `Papers.arxiv_2310_15279.kernelProjSub_mulVec_ones`,
  `Papers.arxiv_2310_15279.kernelProjSub_mul_residualNormalMatrix`,
  `Papers.arxiv_2310_15279.mul_add_inv_mulVec_eq`

## Source correspondence

- `\label{sec:linear-system}` / Proposition 2.3 (`\label{prop:rank}`,
  `linear-sudoku-arxiv3.tex`, lines 481--530): `rank_tileIncidenceMatrix`,
  `rank_normalMatrix`, `rank_normalMatrix_eq_rank_tileIncidenceMatrix`,
  `tileIncidenceMatrix_mulVec_ones`.
- Subsection 2.3 (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, lines 541--609):
  - `\label{eq:nullity}` (lines 548--550): `finrank_ker_normalMatrix`.
  - Lines 554--568: type (A) (`kerVecRow`, `kerVecCol`, `kerVecSym`), type (B) (`kerVecBox`),
    and type (C) (`kerVecRowBundle`, `kerVecColBundle`) kernel generators; `kernelGenerators`,
    `span_kernelGenerators_eq_ker`.
  - Lines 558--571: symbol-permutation-invariant subspace `U` (`kernelRowColBoxSubspace`,
    `IsSymbolPermInvariant`), bundle subspace `V` (`kernelBundleSubspace`), dimension bounds
    (`finrank_kernelRowColBoxSubspace`, `finrank_kernelBundleSubspace`,
    `finrank_kernelRowColBoxSubspace_inf_kernelBundleSubspace_le`,
    `kernelRowColBoxSubspace_sup_kernelBundleSubspace_eq_ker`), and explicit kernel basis
    avoiding a chosen symbol `s₀` (`KernelBasisIdx`, `kernelBasisVec`,
    `linearIndependent_kernelBasisVec`, `span_kernelBasisVec_eq_ker`, `kernelBasis`).
  - Proposition 2.4 (`\label{prop:Kres-MG}`, lines 574--600): `kernelProj`, `kernelProjSub`,
    `kernelProjSub_mulVec_ones`, `kernelProjSub_mul_residualNormalMatrix`,
    `residualNormalMatrix_mul_kernelProjSub`.
  - Lemma 2.5 (`\label{lem:shift}`, lines 604--608): `mul_add_inv_mulVec_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix InnerProductSpace

/-- Entry `t` of `Wᵀ *ᵥ v` equals the sum of `v` over the four edges of `t`. -/
theorem transpose_tileIncidenceMatrix_mulVec_apply {h w : ℕ}
    (v : SudokuEdge h w → ℝ) (t : SudokuTile h w) :
    ((tileIncidenceMatrix h w)ᵀ *ᵥ v) t = v (.rc t.1 t.2.1) + v (.rs t.1 t.2.2) +
      v (.cs t.2.1 t.2.2) + v (.bs (sudokuBox t.1 t.2.1) t.2.2) := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : (∑ e ∈ tileEdges t, v e) = ∑ e ∈ tileEdges t, (tileIncidenceMatrix h w)ᵀ t e * v e :=
    Finset.sum_congr rfl fun e h ↦ by simp [Matrix.transpose_apply, tileIncidenceMatrix_apply, h]
  have h2 : (∑ e ∈ tileEdges t, (tileIncidenceMatrix h w)ᵀ t e * v e) =
      ∑ e : SudokuEdge h w, (tileIncidenceMatrix h w)ᵀ t e * v e :=
    Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ by
      simp [Matrix.transpose_apply, tileIncidenceMatrix_apply, he]
  rw [← h2, ← h1, tileEdges_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]; ring
/-- Over `ℝ`, `M = W Wᵀ` and `W` have identical rank. -/
theorem rank_normalMatrix_eq_rank_tileIncidenceMatrix (h w : ℕ) :
    (normalMatrix h w).rank = (tileIncidenceMatrix h w).rank := by
  rw [normalMatrix_def, Matrix.rank_self_mul_transpose]
/-- Over `ℝ`, `M *ᵥ v = 0` holds if and only if `Wᵀ *ᵥ v = 0`. -/
theorem normalMatrix_mulVec_eq_zero_iff {h w : ℕ} {v : SudokuEdge h w → ℝ} :
    normalMatrix h w *ᵥ v = 0 ↔ (tileIncidenceMatrix h w)ᵀ *ᵥ v = 0 := by
  have hker := SetLike.ext_iff.mp
    (Matrix.ker_mulVecLin_transpose_mul_self (tileIncidenceMatrix h w)ᵀ) v
  rw [Matrix.transpose_transpose, ← normalMatrix_def] at hker
  simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker
/-- Kernel equality `ker M = ker Wᵀ` as submodules of `SudokuEdge h w → ℝ`. -/
theorem ker_toLin'_normalMatrix_eq (h w : ℕ) :
    LinearMap.ker (Matrix.toLin' (normalMatrix h w)) =
      LinearMap.ker (Matrix.toLin' (tileIncidenceMatrix h w)ᵀ) := by
  ext v; simp [normalMatrix_mulVec_eq_zero_iff]
private lemma sum_tileEdges_bs {h w : ℕ} (ℓ k : Fin (h * w)) (f : SudokuTile h w → ℝ) :
    (∑ t, if SudokuEdge.bs ℓ k ∈ tileEdges t then f t else 0) =
      ∑ p ∈ boxCells ℓ, f (p.1, p.2, k) := by
  have h1 : (∑ t, if SudokuEdge.bs ℓ k ∈ tileEdges t then f t else 0) =
      ∑ r, ∑ c, if sudokuBox r c = ℓ then f (r, c, k) else 0 := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hs : (∑ s, if SudokuEdge.bs ℓ k ∈ tileEdges (r, c, s) then f (r, c, s) else 0) =
        ∑ s, if k = s then (if sudokuBox r c = ℓ then f (r, c, s) else 0) else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        simp only [mem_tileEdges_iff, SudokuEdge.bs.injEq, reduceCtorEq, false_or]
        by_cases b : sudokuBox r c = ℓ <;> by_cases h : k = s <;> simp [b, h, eq_comm (a := ℓ)]
    rw [hs, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hm ↦ (hm (Finset.mem_univ k)).elim]
  rw [h1, ← Fintype.sum_prod_type (f := fun p : Fin (h * w) × Fin (h * w) ↦
    if sudokuBox p.1 p.2 = ℓ then f (p.1, p.2, k) else 0), ← Finset.sum_filter, ← boxCells_def]
/-- Every edge of $G_{hw}$ lies in `h * w` tiles, so `W *ᵥ 1 = (h * w) • 1`. -/
theorem tileIncidenceMatrix_mulVec_ones (h w : ℕ) :
    tileIncidenceMatrix h w *ᵥ 1 = ((h * w : ℕ) : ℝ) • 1 := by
  ext e; rw [Matrix.mulVec, dotProduct]
  simp only [Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul, tileIncidenceMatrix_apply]
  rcases e with ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩ | ⟨ℓ, k⟩
  · simp_rw [Fintype.sum_prod_type]; simp [ite_and]
  · simp_rw [Fintype.sum_prod_type]; simp [ite_and]
  · simp_rw [Fintype.sum_prod_type]; simp [ite_and]
  · rw [sum_tileEdges_bs (f := fun _ ↦ 1), Finset.sum_const, card_boxCells, nsmul_one]

section KernelGenerators
variable {h w : ℕ} (p : Fin w) (q : Fin h) (i j k ℓ a b : Fin (h * w))

/-- Type (A) row kernel vector for row `i`: `+1` on `.rc i j`, `-1` on `.rs i k`, `0` elsewhere
(`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 554). -/
def kerVecRow (i : Fin (h * w)) : SudokuEdge h w → ℝ
  | .rc i' _ => if i' = i then 1 else 0 | .rs i' _ => if i' = i then -1 else 0 | _ => 0
@[simp, grind =] lemma kerVecRow_rc : kerVecRow i (.rc a b) = if a = i then 1 else 0 := by rfl
@[simp, grind =] lemma kerVecRow_rs : kerVecRow i (.rs a b) = if a = i then -1 else 0 := by rfl
@[simp, grind =] lemma kerVecRow_cs : kerVecRow i (.cs a b) = 0 := by rfl
@[simp, grind =] lemma kerVecRow_bs : kerVecRow i (.bs a b) = 0 := by rfl
/-- Type (A) column kernel vector for column `j`: `+1` on `.rc i j`, `-1` on `.cs j k`, `0`
elsewhere (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 554). -/
def kerVecCol (j : Fin (h * w)) : SudokuEdge h w → ℝ
  | .rc _ j' => if j' = j then 1 else 0 | .cs j' _ => if j' = j then -1 else 0 | _ => 0
@[simp, grind =] lemma kerVecCol_rc : kerVecCol j (.rc a b) = if b = j then 1 else 0 := by rfl
@[simp, grind =] lemma kerVecCol_rs : kerVecCol j (.rs a b) = 0 := by rfl
@[simp, grind =] lemma kerVecCol_cs : kerVecCol j (.cs a b) = if a = j then -1 else 0 := by rfl
@[simp, grind =] lemma kerVecCol_bs : kerVecCol j (.bs a b) = 0 := by rfl
/-- Type (A) symbol kernel vector for symbol `k`: `+1` on `.rs i k`, `-1` on `.cs j k`, `0`
elsewhere (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 554). -/
def kerVecSym (k : Fin (h * w)) : SudokuEdge h w → ℝ
  | .rs _ k' => if k' = k then 1 else 0 | .cs _ k' => if k' = k then -1 else 0 | _ => 0
@[simp, grind =] lemma kerVecSym_rc : kerVecSym k (.rc a b) = 0 := by rfl
@[simp, grind =] lemma kerVecSym_rs : kerVecSym k (.rs a b) = if b = k then 1 else 0 := by rfl
@[simp, grind =] lemma kerVecSym_cs : kerVecSym k (.cs a b) = if b = k then -1 else 0 := by rfl
@[simp, grind =] lemma kerVecSym_bs : kerVecSym k (.bs a b) = 0 := by rfl
/-- Type (B) box kernel vector for box `ℓ`: `+1` on `.rc i j` in box `ℓ`, `-1` on `.bs ℓ k`,
`0` elsewhere (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 559). -/
def kerVecBox (ℓ : Fin (h * w)) : SudokuEdge h w → ℝ
  | .rc i j => if sudokuBox i j = ℓ then 1 else 0 | .bs ℓ' _ => if ℓ' = ℓ then -1 else 0 | _ => 0
@[simp, grind =] lemma kerVecBox_rc :
    kerVecBox ℓ (.rc a b) = if sudokuBox a b = ℓ then 1 else 0 := by rfl
@[simp, grind =] lemma kerVecBox_rs : kerVecBox ℓ (.rs a b) = 0 := by rfl
@[simp, grind =] lemma kerVecBox_cs : kerVecBox ℓ (.cs a b) = 0 := by rfl
@[simp, grind =] lemma kerVecBox_bs : kerVecBox ℓ (.bs a b) = if a = ℓ then -1 else 0 := by rfl
/-- Type (C) row-bundle kernel vector for bundle `p : Fin w` and symbol `k`
(`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, lines 563--565). -/
def kerVecRowBundle (p : Fin w) (k : Fin (h * w)) : SudokuEdge h w → ℝ
  | .rs i k' => if rowBundle i = p ∧ k' = k then 1 else 0
  | .bs ℓ k' => if boxRowBundle ℓ = p ∧ k' = k then -1 else 0 | _ => 0
@[simp, grind =] lemma kerVecRowBundle_rc : kerVecRowBundle p k (.rc a b) = 0 := by rfl
@[simp, grind =] lemma kerVecRowBundle_rs :
    kerVecRowBundle p k (.rs a b) = if rowBundle a = p ∧ b = k then 1 else 0 := by rfl
@[simp, grind =] lemma kerVecRowBundle_cs : kerVecRowBundle p k (.cs a b) = 0 := by rfl
@[simp, grind =] lemma kerVecRowBundle_bs :
    kerVecRowBundle p k (.bs a b) = if boxRowBundle a = p ∧ b = k then -1 else 0 := by rfl
/-- Type (C) column-bundle kernel vector for bundle `q : Fin h` and symbol `k`
(`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, lines 563--565). -/
def kerVecColBundle (q : Fin h) (k : Fin (h * w)) : SudokuEdge h w → ℝ
  | .cs j k' => if colBundle j = q ∧ k' = k then 1 else 0
  | .bs ℓ k' => if boxColBundle ℓ = q ∧ k' = k then -1 else 0 | _ => 0
@[simp, grind =] lemma kerVecColBundle_rc : kerVecColBundle q k (.rc a b) = 0 := by rfl
@[simp, grind =] lemma kerVecColBundle_rs : kerVecColBundle q k (.rs a b) = 0 := by rfl
@[simp, grind =] lemma kerVecColBundle_cs :
    kerVecColBundle q k (.cs a b) = if colBundle a = q ∧ b = k then 1 else 0 := by rfl
@[simp, grind =] lemma kerVecColBundle_bs :
    kerVecColBundle q k (.bs a b) = if boxColBundle a = q ∧ b = k then -1 else 0 := by rfl

/-- Every row kernel vector `kerVecRow i` lies in the kernel of `Wᵀ`. -/
@[simp] theorem transpose_tileIncidenceMatrix_mulVec_kerVecRow :
    (tileIncidenceMatrix h w)ᵀ *ᵥ kerVecRow i = 0 := by
  ext t; simp [transpose_tileIncidenceMatrix_mulVec_apply]; split_ifs <;> ring
/-- Every row kernel vector `kerVecRow i` is annihilated by `normalMatrix h w`. -/
@[simp] theorem normalMatrix_mulVec_kerVecRow : normalMatrix h w *ᵥ kerVecRow i = 0 := by
  simp [normalMatrix_mulVec_eq_zero_iff]
/-- Membership of `kerVecRow i` in `LinearMap.ker (Matrix.toLin' (normalMatrix h w))`. -/
theorem kerVecRow_mem_ker_normalMatrix :
    kerVecRow i ∈ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by simp
/-- Every column kernel vector `kerVecCol j` lies in the kernel of `Wᵀ`. -/
@[simp] theorem transpose_tileIncidenceMatrix_mulVec_kerVecCol :
    (tileIncidenceMatrix h w)ᵀ *ᵥ kerVecCol j = 0 := by
  ext t; simp [transpose_tileIncidenceMatrix_mulVec_apply]; split_ifs <;> ring
/-- Every column kernel vector `kerVecCol j` is annihilated by `normalMatrix h w`. -/
@[simp] theorem normalMatrix_mulVec_kerVecCol : normalMatrix h w *ᵥ kerVecCol j = 0 := by
  simp [normalMatrix_mulVec_eq_zero_iff]
/-- Membership of `kerVecCol j` in `LinearMap.ker (Matrix.toLin' (normalMatrix h w))`. -/
theorem kerVecCol_mem_ker_normalMatrix :
    kerVecCol j ∈ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by simp
/-- Every symbol kernel vector `kerVecSym k` lies in the kernel of `Wᵀ`. -/
@[simp] theorem transpose_tileIncidenceMatrix_mulVec_kerVecSym :
    (tileIncidenceMatrix h w)ᵀ *ᵥ kerVecSym k = 0 := by
  ext t; simp [transpose_tileIncidenceMatrix_mulVec_apply]; split_ifs <;> ring
/-- Every symbol kernel vector `kerVecSym k` is annihilated by `normalMatrix h w`. -/
@[simp] theorem normalMatrix_mulVec_kerVecSym : normalMatrix h w *ᵥ kerVecSym k = 0 := by
  simp [normalMatrix_mulVec_eq_zero_iff]
/-- Membership of `kerVecSym k` in `LinearMap.ker (Matrix.toLin' (normalMatrix h w))`. -/
theorem kerVecSym_mem_ker_normalMatrix :
    kerVecSym k ∈ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by simp
/-- Every box kernel vector `kerVecBox ℓ` lies in the kernel of `Wᵀ`. -/
@[simp] theorem transpose_tileIncidenceMatrix_mulVec_kerVecBox :
    (tileIncidenceMatrix h w)ᵀ *ᵥ kerVecBox ℓ = 0 := by
  ext t; simp [transpose_tileIncidenceMatrix_mulVec_apply]; split_ifs <;> ring
/-- Every box kernel vector `kerVecBox ℓ` is annihilated by `normalMatrix h w`. -/
@[simp] theorem normalMatrix_mulVec_kerVecBox : normalMatrix h w *ᵥ kerVecBox ℓ = 0 := by
  simp [normalMatrix_mulVec_eq_zero_iff]
/-- Membership of `kerVecBox ℓ` in `LinearMap.ker (Matrix.toLin' (normalMatrix h w))`. -/
theorem kerVecBox_mem_ker_normalMatrix :
    kerVecBox ℓ ∈ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by simp
/-- Every row-bundle kernel vector `kerVecRowBundle p k` lies in the kernel of `Wᵀ`. -/
@[simp] theorem transpose_tileIncidenceMatrix_mulVec_kerVecRowBundle :
    (tileIncidenceMatrix h w)ᵀ *ᵥ kerVecRowBundle p k = 0 := by
  ext t; simp [transpose_tileIncidenceMatrix_mulVec_apply]; split_ifs <;> ring
/-- Every row-bundle kernel vector `kerVecRowBundle p k` is annihilated by `normalMatrix h w`. -/
@[simp] theorem normalMatrix_mulVec_kerVecRowBundle :
    normalMatrix h w *ᵥ kerVecRowBundle p k = 0 := by simp [normalMatrix_mulVec_eq_zero_iff]
/-- Membership of `kerVecRowBundle p k` in `LinearMap.ker (Matrix.toLin' (normalMatrix h w))`. -/
theorem kerVecRowBundle_mem_ker_normalMatrix :
    kerVecRowBundle p k ∈ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by simp
/-- Every column-bundle kernel vector `kerVecColBundle q k` lies in the kernel of `Wᵀ`. -/
@[simp] theorem transpose_tileIncidenceMatrix_mulVec_kerVecColBundle :
    (tileIncidenceMatrix h w)ᵀ *ᵥ kerVecColBundle q k = 0 := by
  ext t; simp [transpose_tileIncidenceMatrix_mulVec_apply]; split_ifs <;> ring
/-- Every column-bundle kernel vector `kerVecColBundle q k` is annihilated by
`normalMatrix h w`. -/
@[simp] theorem normalMatrix_mulVec_kerVecColBundle :
    normalMatrix h w *ᵥ kerVecColBundle q k = 0 := by simp [normalMatrix_mulVec_eq_zero_iff]
/-- Membership of `kerVecColBundle q k` in
`LinearMap.ker (Matrix.toLin' (normalMatrix h w))`. -/
theorem kerVecColBundle_mem_ker_normalMatrix :
    kerVecColBundle q k ∈ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by simp
end KernelGenerators

/-- Full set of `{0, ±1}` row, column, symbol, box, row-bundle, and column-bundle kernel
generators of `normalMatrix h w`. -/
def kernelGenerators (h w : ℕ) : Set (SudokuEdge h w → ℝ) :=
  Set.range (kerVecRow (h := h) (w := w)) ∪ Set.range (kerVecCol (h := h) (w := w)) ∪
    Set.range (kerVecSym (h := h) (w := w)) ∪ Set.range (kerVecBox (h := h) (w := w)) ∪
    (⋃ p : Fin w, Set.range (kerVecRowBundle (h := h) p)) ∪
    (⋃ q : Fin h, Set.range (kerVecColBundle (w := w) q))
lemma kernelGenerators_def (h w : ℕ) :
    kernelGenerators h w =
      Set.range (kerVecRow (h := h) (w := w)) ∪ Set.range (kerVecCol (h := h) (w := w)) ∪
        Set.range (kerVecSym (h := h) (w := w)) ∪ Set.range (kerVecBox (h := h) (w := w)) ∪
        (⋃ p : Fin w, Set.range (kerVecRowBundle (h := h) p)) ∪
        (⋃ q : Fin h, Set.range (kerVecColBundle (w := w) q)) := by rfl
/-- Every generator in `kernelGenerators h w` lies in `ker(M)`. -/
theorem kernelGenerators_subset_ker (h w : ℕ) :
    kernelGenerators h w ⊆ (LinearMap.ker (Matrix.toLin' (normalMatrix h w)) : Set _) := by
  rintro v (((((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨ℓ, rfl⟩) | hv) | hv)
  · exact kerVecRow_mem_ker_normalMatrix i
  · exact kerVecCol_mem_ker_normalMatrix j
  · exact kerVecSym_mem_ker_normalMatrix k
  · exact kerVecBox_mem_ker_normalMatrix ℓ
  · rcases Set.mem_iUnion.mp hv with ⟨p, k, rfl⟩; exact kerVecRowBundle_mem_ker_normalMatrix p k
  · rcases Set.mem_iUnion.mp hv with ⟨q, k, rfl⟩; exact kerVecColBundle_mem_ker_normalMatrix q k

private def nzFinset (m : ℕ) : Finset (Fin m) := Finset.univ.filter fun x ↦ x.1 ≠ 0
private lemma card_nzFinset {m : ℕ} (hm : 0 < m) : (nzFinset m).card = m - 1 := by
  have heq : nzFinset m = Finset.univ.erase ⟨0, hm⟩ := by ext x; simp [nzFinset, Fin.ext_iff]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
private def basisTilesT1 (h w : ℕ) : Finset (SudokuTile h w) :=
  Finset.univ.filter fun t ↦ t.1.1 = 0 ∨ t.2.1.1 = 0 ∨ t.2.2.1 = 0
private lemma card_basisTilesT1 {h w : ℕ} (hn : 0 < h * w) :
    (basisTilesT1 h w).card = (h * w) ^ 3 - (h * w - 1) ^ 3 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset _))
    (p := fun t : SudokuTile h w ↦ t.1.1 = 0 ∨ t.2.1.1 = 0 ∨ t.2.2.1 = 0)
  change (basisTilesT1 h w).card + _ = _ at hpart
  have hcompl : (Finset.univ.filter fun t : SudokuTile h w ↦
      ¬(t.1.1 = 0 ∨ t.2.1.1 = 0 ∨ t.2.2.1 = 0)) =
      nzFinset (h * w) ×ˢ (nzFinset (h * w) ×ˢ nzFinset (h * w)) := by
    ext ⟨i, j, k⟩; simp [nzFinset]
  have huniv : (Finset.univ : Finset (SudokuTile h w)).card = (h * w) ^ 3 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hcompl, Finset.card_product, Finset.card_product, card_nzFinset hn, huniv] at hpart
  have hpow : (h * w - 1) * ((h * w - 1) * (h * w - 1)) = (h * w - 1) ^ 3 := by ring
  omega
private def rowRep {h w : ℕ} (hh : 0 < h) (p : Fin w) : Fin (h * w) :=
  ⟨h * p.1, Nat.mul_lt_mul_of_pos_left p.2 hh⟩
private def colRep {h w : ℕ} (hw : 0 < w) (q : Fin h) : Fin (h * w) :=
  ⟨w * q.1, Nat.mul_comm w h ▸ Nat.mul_lt_mul_of_pos_left q.2 hw⟩
private lemma rowBundle_rowRep {h w : ℕ} (hh : 0 < h) (p : Fin w) :
    rowBundle (rowRep hh p) = p := by ext; simp [rowRep, Nat.mul_div_right _ hh]
private lemma colBundle_colRep {h w : ℕ} (hw : 0 < w) (q : Fin h) :
    colBundle (colRep hw q) = q := by ext; simp [colRep, Nat.mul_div_right _ hw]
private def basisTilesT2 {h w : ℕ} (hh : 0 < h) (hw : 0 < w) : Finset (SudokuTile h w) :=
  (nzFinset w ×ˢ (nzFinset h ×ˢ nzFinset (h * w))).map ⟨fun pqk ↦
    (rowRep hh pqk.1, colRep hw pqk.2.1, pqk.2.2), by
      rintro ⟨p₁, q₁, k₁⟩ ⟨p₂, q₂, k₂⟩ heq; injection heq with hr hck; injection hck with hc hk
      have hp : p₁ = p₂ := by rw [← rowBundle_rowRep hh p₁, ← rowBundle_rowRep hh p₂, hr]
      have hq : q₁ = q₂ := by rw [← colBundle_colRep hw q₁, ← colBundle_colRep hw q₂, hc]
      subst hp hq hk; rfl⟩
private def basisTiles {h w : ℕ} (hh : 0 < h) (hw : 0 < w) : Finset (SudokuTile h w) :=
  basisTilesT1 h w ∪ basisTilesT2 hh hw
private lemma card_basisTiles {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    (basisTiles hh hw).card =
      (h * w) ^ 3 - (h * w - 1) ^ 3 + (h * w - 1) * (h - 1) * (w - 1) := by
  have hn : 0 < h * w := Nat.mul_pos hh hw
  have hdisj : Disjoint (basisTilesT1 h w) (basisTilesT2 hh hw) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [basisTilesT2, Finset.mem_map, Finset.mem_product, nzFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht2
    rcases ht2 with ⟨⟨p, q, k⟩, ⟨hp, hq, hk⟩, rfl⟩
    simp only [basisTilesT1, Finset.mem_filter, Finset.mem_univ, true_and, rowRep, colRep] at ht1
    rcases ht1 with h1 | h2 | h3
    · rcases Nat.mul_eq_zero.mp h1 with hh0 | hp0 <;> omega
    · rcases Nat.mul_eq_zero.mp h2 with hw0 | hq0 <;> omega
    · exact hk h3
  rw [basisTiles, Finset.card_union_of_disjoint hdisj, card_basisTilesT1 hn, basisTilesT2,
    Finset.card_map, Finset.card_product, Finset.card_product, card_nzFinset hw, card_nzFinset hh,
    card_nzFinset hn]; ring
private lemma linearIndependent_basisTiles {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    LinearIndependent ℝ (fun t : ↥(basisTiles hh hw) ↦ (tileIncidenceMatrix h w).col t.1) := by
  let z : Fin (h * w) := ⟨0, Nat.mul_pos hh hw⟩
  rw [Fintype.linearIndependent_iff]; intro d hd
  let x : SudokuTile h w → ℝ := fun t ↦ if ht : t ∈ basisTiles hh hw then d ⟨t, ht⟩ else 0
  have hx_out : ∀ t, t ∉ basisTiles hh hw → x t = 0 := fun t ht ↦ by simp [x, ht]
  have hx_edge : ∀ e : SudokuEdge h w, ∑ t, (if e ∈ tileEdges t then x t else 0) = 0 := fun e ↦ by
    have h0 := congr_fun hd e
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
      tileIncidenceMatrix_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h0
    have hsub : (∑ s : ↥(basisTiles hh hw), if e ∈ tileEdges s.1 then d s else 0) =
        ∑ s : ↥(basisTiles hh hw), if e ∈ tileEdges s.1 then x s.1 else 0 :=
      Finset.sum_congr rfl fun ⟨t, ht⟩ _ ↦ by simp [x, ht]
    rw [hsub, Finset.sum_coe_sort (basisTiles hh hw)
      (fun t ↦ if e ∈ tileEdges t then x t else 0)] at h0
    rwa [← Finset.sum_subset (Finset.subset_univ (basisTiles hh hw))
      (fun t _ ht ↦ by simp [hx_out t ht])]
  have hrc (i j) : ∑ k, x (i, j, k) = 0 := by
    have h0 := hx_edge (.rc i j); simp_rw [Fintype.sum_prod_type] at h0; simpa [ite_and] using h0
  have hrs (i k) : ∑ j, x (i, j, k) = 0 := by
    have h := hx_edge (.rs i k); simp_rw [Fintype.sum_prod_type] at h; rw [Finset.sum_comm] at h
    simpa [mem_tileEdges_iff, SudokuEdge.rs.injEq, ite_and] using h
  have hcs (j k) : ∑ i, x (i, j, k) = 0 := by
    have h0 := hx_edge (.cs j k); simp_rw [Fintype.sum_prod_type] at h0
    simpa [mem_tileEdges_iff, SudokuEdge.cs.injEq, ite_and] using h0
  have hbs (ℓ k) : ∑ p ∈ boxCells ℓ, x (p.1, p.2, k) = 0 := by
    rw [← sum_tileEdges_bs]; exact hx_edge (.bs ℓ k)
  have h_no_z (i j k) (hi : i ≠ z) (hj : j ≠ z) (hk : k ≠ z) : x (i, j, k) = 0 := by
    by_cases ht : (i, j, k) ∈ basisTiles hh hw
    · have hnotT1 : (i, j, k) ∉ basisTilesT1 h w := by
        simp only [basisTilesT1, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        exact ⟨fun h0 ↦ hi (Fin.ext h0), fun h0 ↦ hj (Fin.ext h0), fun h0 ↦ hk (Fin.ext h0)⟩
      have ht2 := (Finset.mem_union.mp ht).resolve_left hnotT1
      simp only [basisTilesT2, Finset.mem_map, Finset.mem_product, nzFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at ht2
      rcases ht2 with ⟨⟨p₀, q₀, k₀⟩, ⟨hp₀, hq₀, hk₀⟩, heq⟩
      injection heq with hi_eq hjk_eq; injection hjk_eq with hj_eq hk_eq; subst hi_eq hj_eq hk_eq
      let ℓ := sudokuBox (rowRep hh p₀) (colRep hw q₀)
      have hsum0 := hbs ℓ k₀
      have hsingle : (∑ p ∈ boxCells ℓ, x (p.1, p.2, k₀)) =
          x (rowRep hh p₀, colRep hw q₀, k₀) :=
        Finset.sum_eq_single (rowRep hh p₀, colRep hw q₀) (fun ⟨r, c⟩ hrc_m hne ↦ hx_out _
          fun hmem ↦ by
            rw [mem_boxCells_iff, sudokuBox_eq_iff] at hrc_m
            have hr_b : rowBundle r = p₀ := by simpa [ℓ, rowBundle_rowRep hh] using hrc_m.1
            have hc_b : colBundle c = q₀ := by simpa [ℓ, colBundle_colRep hw] using hrc_m.2
            rcases Finset.mem_union.mp hmem with hm1 | hm2
            · simp only [basisTilesT1, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
              rcases hm1 with hr0 | hc0 | hk0'
              · exact hp₀ (by rw [← hr_b, val_rowBundle, hr0, Nat.zero_div])
              · exact hq₀ (by rw [← hc_b, val_colBundle, hc0, Nat.zero_div])
              · exact hk₀ hk0'
            · simp only [basisTilesT2, Finset.mem_map, Finset.mem_product, nzFinset,
                Finset.mem_filter, Finset.mem_univ, true_and] at hm2
              rcases hm2 with ⟨⟨p₁, q₁, k₁⟩, _, heq1⟩
              injection heq1 with hr1 hck1; injection hck1 with hc1 _
              have hp1 : p₁ = p₀ := by rw [← rowBundle_rowRep hh p₁, hr1, hr_b]
              have hq1 : q₁ = q₀ := by rw [← colBundle_colRep hw q₁, hc1, hc_b]
              exact hne (Prod.ext (hr1.symm.trans (congrArg _ hp1))
                (hc1.symm.trans (congrArg _ hq1))))
          (fun hnot ↦ (hnot (mem_boxCells_iff.mpr rfl)).elim)
      linarith
    · exact hx_out _ ht
  have hsing (g : Fin (h * w) → ℝ) (h0 : ∑ u, g u = 0)
      (hne : ∀ u, u ≠ z → g u = 0) : g z = 0 := by
    rwa [← Finset.sum_eq_single z (fun u _ hu ↦ hne u hu) fun hz ↦ (hz (Finset.mem_univ z)).elim]
  have hij0 (i j) (hi : i ≠ z) (hj : j ≠ z) := hsing _ (hrc i j) fun k ↦ h_no_z i j k hi hj
  have hik0 (i k) (hi : i ≠ z) (hk : k ≠ z) := hsing _ (hrs i k) fun j hj ↦ h_no_z i j k hi hj hk
  have hjk0 (j k) (hj : j ≠ z) (hk : k ≠ z) := hsing _ (hcs j k) fun i hi ↦ h_no_z i j k hi hj hk
  have hi00 (i) (hi : i ≠ z) := hsing _ (hrc i z) (hik0 i · hi)
  have hj00 (j) (hj : j ≠ z) := hsing _ (hrc z j) (hjk0 j · hj)
  have hk00 (k) (hk : k ≠ z) := hsing _ (hrs z k) fun j hj ↦ hjk0 j k hj hk
  have h000 := hsing _ (hrc z z) hk00
  rintro ⟨⟨i, j, k⟩, ht⟩; have hd_eq : d ⟨(i, j, k), ht⟩ = x (i, j, k) := by simp [x, ht]
  rw [hd_eq]; by_cases hi : i = z <;> by_cases hj : j = z <;> by_cases hk : k = z <;> subst_vars
  exacts [h000, hk00 k hk, hj00 j hj, hjk0 j k hj hk, hi00 i hi, hik0 i k hi hk, hij0 i j hi hj,
    h_no_z i j k hi hj hk]
private lemma pos_h_of_fin {h w : ℕ} (x : Fin (h * w)) : 0 < h :=
  Nat.pos_of_ne_zero fun hh ↦ by subst hh; rw [Nat.zero_mul] at x; exact x.elim0

private lemma pos_w_of_fin {h w : ℕ} (x : Fin (h * w)) : 0 < w :=
  Nat.pos_of_ne_zero fun hw ↦ by subst hw; rw [Nat.mul_zero] at x; exact x.elim0

/-- Index type for the explicit basis of `ker(M)` avoiding symbol `s₀` (`\label{sec:kernel}`,
`linear-sudoku-arxiv3.tex`, line 570): row and column varieties of type (A) (`Fin (h * w)` each),
all type (B) vectors (`Fin (h * w)`), and row/column-bundle type (C) vectors avoiding `s₀`. -/
abbrev KernelBasisIdx (h w : ℕ) (s₀ : Fin (h * w)) : Type :=
  Fin (h * w) ⊕ Fin (h * w) ⊕ Fin (h * w) ⊕
    (Fin w × {k : Fin (h * w) // k ≠ s₀}) ⊕ (Fin h × {k : Fin (h * w) // k ≠ s₀})

/-- Explicit basis family for `ker(M)` avoiding `s₀` (`\label{sec:kernel}`,
`linear-sudoku-arxiv3.tex`, line 570). -/
def kernelBasisVec (h w : ℕ) (s₀ : Fin (h * w)) :
    KernelBasisIdx h w s₀ → SudokuEdge h w → ℝ
  | .inl i => kerVecRow i
  | .inr (.inl j) => kerVecCol j
  | .inr (.inr (.inl ℓ)) => kerVecBox ℓ
  | .inr (.inr (.inr (.inl pk))) => kerVecRowBundle pk.1 pk.2.1
  | .inr (.inr (.inr (.inr qk))) => kerVecColBundle qk.1 qk.2.1

@[simp, grind =]
lemma kernelBasisVec_row (h w : ℕ) (s₀ : Fin (h * w)) (i : Fin (h * w)) :
    kernelBasisVec h w s₀ (.inl i) = kerVecRow i := by rfl

@[simp, grind =]
lemma kernelBasisVec_col (h w : ℕ) (s₀ : Fin (h * w)) (j : Fin (h * w)) :
    kernelBasisVec h w s₀ (.inr (.inl j)) = kerVecCol j := by rfl

@[simp, grind =]
lemma kernelBasisVec_box (h w : ℕ) (s₀ : Fin (h * w)) (ℓ : Fin (h * w)) :
    kernelBasisVec h w s₀ (.inr (.inr (.inl ℓ))) = kerVecBox ℓ := by rfl

@[simp, grind =]
lemma kernelBasisVec_rowBundle (h w : ℕ) (s₀ : Fin (h * w))
    (pk : Fin w × {k : Fin (h * w) // k ≠ s₀}) :
    kernelBasisVec h w s₀ (.inr (.inr (.inr (.inl pk)))) = kerVecRowBundle pk.1 pk.2.1 := by rfl

@[simp, grind =]
lemma kernelBasisVec_colBundle (h w : ℕ) (s₀ : Fin (h * w))
    (qk : Fin h × {k : Fin (h * w) // k ≠ s₀}) :
    kernelBasisVec h w s₀ (.inr (.inr (.inr (.inr qk)))) = kerVecColBundle qk.1 qk.2.1 := by rfl

/-- Every basis vector `kernelBasisVec h w s₀ idx` belongs to `kernelGenerators h w`. -/
theorem kernelBasisVec_mem_kernelGenerators {h w : ℕ} (s₀ : Fin (h * w))
    (idx : KernelBasisIdx h w s₀) :
    kernelBasisVec h w s₀ idx ∈ kernelGenerators h w := by
  rcases idx with i | j | ℓ | ⟨p, k⟩ | ⟨q, k⟩
  exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))),
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))),
    Or.inl (Or.inl (Or.inr ⟨ℓ, rfl⟩)),
    Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, k.1, rfl⟩)),
    Or.inr (Set.mem_iUnion.mpr ⟨q, k.1, rfl⟩)]

/-- Every basis vector `kernelBasisVec h w s₀ idx` belongs to `ker(M)`. -/
theorem kernelBasisVec_mem_ker_normalMatrix {h w : ℕ} (s₀ : Fin (h * w))
    (idx : KernelBasisIdx h w s₀) :
    kernelBasisVec h w s₀ idx ∈ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) :=
  kernelGenerators_subset_ker h w (kernelBasisVec_mem_kernelGenerators s₀ idx)

/-- Cardinality of `KernelBasisIdx h w s₀`, equal to `3 * (h * w) + (h + w) * (h * w - 1)`. -/
theorem card_kernelBasisIdx {h w : ℕ} (s₀ : Fin (h * w)) :
    Fintype.card (KernelBasisIdx h w s₀) = 3 * (h * w) + (h + w) * (h * w - 1) := by
  have hcompl : Fintype.card {k : Fin (h * w) // k ≠ s₀} = h * w - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase s₀) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp only [KernelBasisIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcompl]
  ring

/-- The explicit kernel basis family avoiding symbol `s₀` is linearly independent over `ℝ`
(`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 570). -/
theorem linearIndependent_kernelBasisVec {h w : ℕ} (s₀ : Fin (h * w)) :
    LinearIndependent ℝ (kernelBasisVec h w s₀) := by
  have hh : 0 < h := pos_h_of_fin s₀
  have hw : 0 < w := pos_w_of_fin s₀
  rw [Fintype.linearIndependent_iff]; intro c hc
  let c₁ (i) := c (.inl i)
  let c₂ (j) := c (.inr (.inl j))
  let c₃ (ℓ) := c (.inr (.inr (.inl ℓ)))
  let c₄ (pk) := c (.inr (.inr (.inr (.inl pk))))
  let c₅ (qk) := c (.inr (.inr (.inr (.inr qk))))
  have heval : ∀ e : SudokuEdge h w,
      (∑ i, c₁ i * kerVecRow i e) + (∑ j, c₂ j * kerVecCol j e) + (∑ ℓ, c₃ ℓ * kerVecBox ℓ e) +
        (∑ pk, c₄ pk * kerVecRowBundle pk.1 pk.2.1 e) +
        (∑ qk, c₅ qk * kerVecColBundle qk.1 qk.2.1 e) = 0 := fun e ↦ by
    have h0 := congr_fun hc e
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at h0
    simpa only [kernelBasisVec, c₁, c₂, c₃, c₄, c₅, add_assoc] using h0
  have hne : ∀ k : {k : Fin (h * w) // k ≠ s₀}, s₀ ≠ k.1 := fun k h ↦ k.2 h.symm
  have hrow0 : ∀ i, c₁ i = 0 := fun i ↦ by
    have hev := heval (.rs i s₀)
    simp only [kerVecRow_rs, kerVecCol_rs, kerVecBox_rs, kerVecRowBundle_rs, kerVecColBundle_rs,
      hne, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_neg,
      mul_one, Finset.sum_ite_eq, Finset.mem_univ] at hev
    linarith
  have hcol0 : ∀ j, c₂ j = 0 := fun j ↦ by
    have hev := heval (.cs j s₀)
    simp only [kerVecRow_cs, kerVecCol_cs, kerVecBox_cs, kerVecRowBundle_cs, kerVecColBundle_cs,
      hne, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite,
      mul_neg, mul_one, Finset.sum_ite_eq, Finset.mem_univ] at hev
    linarith
  have hbox0 : ∀ ℓ, c₃ ℓ = 0 := fun ℓ ↦ by
    have hev := heval (.bs ℓ s₀)
    simp only [kerVecRow_bs, kerVecCol_bs, kerVecBox_bs, kerVecRowBundle_bs, kerVecColBundle_bs,
      hne, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite,
      mul_neg, mul_one, Finset.sum_ite_eq, Finset.mem_univ] at hev
    linarith
  have hrb0 : ∀ p k, c₄ (p, k) = 0 := fun p k ↦ by
    have hev := heval (.rs (rowRep hh p) k.1)
    simp only [kerVecCol_rs, kerVecBox_rs, kerVecColBundle_rs, hrow0, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, kerVecRowBundle_rs, rowBundle_rowRep,
      Fintype.sum_prod_type] at hev
    have hsum : (∑ p', ∑ k', c₄ (p', k') * (if p = p' ∧ k.1 = k'.1 then (1 : ℝ) else 0)) =
        c₄ (p, k) := by
      simp [mul_ite, ite_and, Subtype.val_inj]
    linarith
  have hcb0 : ∀ q k, c₅ (q, k) = 0 := fun q k ↦ by
    have hev := heval (.cs (colRep hw q) k.1)
    simp only [kerVecRow_cs, kerVecBox_cs, kerVecRowBundle_cs, hcol0, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, kerVecColBundle_cs, colBundle_colRep,
      Fintype.sum_prod_type] at hev
    have hsum : (∑ q', ∑ k', c₅ (q', k') * (if q = q' ∧ k.1 = k'.1 then (1 : ℝ) else 0)) =
        c₅ (q, k) := by
      simp [mul_ite, ite_and, Subtype.val_inj]
    linarith
  rintro (i | j | ℓ | ⟨p, k⟩ | ⟨q, k⟩)
  exacts [hrow0 i, hcol0 j, hbox0 ℓ, hrb0 p k, hcb0 q k]

private lemma rank_plus_nullity_formula {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    ((h * w) ^ 3 - (h * w - 1) ^ 3 + (h * w - 1) * (h - 1) * (w - 1)) +
      (3 * (h * w) + (h + w) * (h * w - 1)) = 4 * (h * w) ^ 2 := by
  have hn : 0 < h * w := Nat.mul_pos hh hw
  have hpow : (h * w - 1) ^ 3 ≤ (h * w) ^ 3 := Nat.pow_le_pow_left (Nat.sub_le _ _) 3
  zify [hh, hw, hn, hpow]; ring

private lemma nat_pinch {r s k R N M : ℕ} (hr : R ≤ r) (hk1 : N ≤ s) (hk2 : s ≤ k)
    (hrn : r + k = M) (hsum : R + N = M) : r = R ∧ k = N ∧ s = k := by omega

private lemma rank_and_ker_pinch {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    (tileIncidenceMatrix h w).rank =
        (h * w) ^ 3 - (h * w - 1) ^ 3 + (h * w - 1) * (h - 1) * (w - 1) ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (normalMatrix h w))) =
        3 * (h * w) + (h + w) * (h * w - 1) ∧
      Module.finrank ℝ (Submodule.span ℝ (kernelGenerators h w)) =
        Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (normalMatrix h w))) := by
  let s₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh hw⟩
  have hr_ge : (h * w) ^ 3 - (h * w - 1) ^ 3 + (h * w - 1) * (h - 1) * (w - 1) ≤
      (tileIncidenceMatrix h w).rank := by
    rw [← card_basisTiles hh hw, ← Fintype.card_coe, Matrix.rank_eq_finrank_span_cols,
      ← finrank_span_eq_card (linearIndependent_basisTiles hh hw)]
    exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨t.1, rfl⟩))
  have hk_le1 : 3 * (h * w) + (h + w) * (h * w - 1) ≤
      Module.finrank ℝ (Submodule.span ℝ (kernelGenerators h w)) := by
    rw [← card_kernelBasisIdx s₀, ← finrank_span_eq_card (linearIndependent_kernelBasisVec s₀)]
    exact Submodule.finrank_mono (Submodule.span_mono
      (by rintro _ ⟨idx, rfl⟩; exact kernelBasisVec_mem_kernelGenerators s₀ idx))
  have hk_le2 : Module.finrank ℝ (Submodule.span ℝ (kernelGenerators h w)) ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (normalMatrix h w))) :=
    Submodule.finrank_mono (Submodule.span_le.mpr (kernelGenerators_subset_ker h w))
  have hrn : (tileIncidenceMatrix h w).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (normalMatrix h w))) = 4 * (h * w) ^ 2 := by
    let M := normalMatrix h w
    have hr : LinearMap.range (Matrix.toLin' M) = Submodule.span ℝ (Set.range M.col) := by
      rw [← Matrix.range_mulVecLin]; rfl
    rw [← rank_normalMatrix_eq_rank_tileIncidenceMatrix, Matrix.rank_eq_finrank_span_cols, ← hr]
    have hrn0 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
    rwa [Module.finrank_pi, card_sudokuEdge] at hrn0
  exact nat_pinch hr_ge hk_le1 hk_le2 hrn (rank_plus_nullity_formula hh hw)

/-- Proposition 2.3: the real rank of `tileIncidenceMatrix h w` equals
`(h * w)^3 - (h * w - 1)^3 + (h * w - 1) * (h - 1) * (w - 1)`. -/
theorem rank_tileIncidenceMatrix {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    (tileIncidenceMatrix h w).rank =
      (h * w) ^ 3 - (h * w - 1) ^ 3 + (h * w - 1) * (h - 1) * (w - 1) := by
  exact (rank_and_ker_pinch (by omega) (by omega)).1

/-- Proposition 2.3: the real rank of `normalMatrix h w` equals
`(h * w)^3 - (h * w - 1)^3 + (h * w - 1) * (h - 1) * (w - 1)`. -/
theorem rank_normalMatrix {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    (normalMatrix h w).rank =
      (h * w) ^ 3 - (h * w - 1) ^ 3 + (h * w - 1) * (h - 1) * (w - 1) := by
  rw [rank_normalMatrix_eq_rank_tileIncidenceMatrix, rank_tileIncidenceMatrix hh hw]

/-- Exact nullity `\eqref{eq:nullity}` (`\label{eq:nullity}`, `linear-sudoku-arxiv3.tex`,
lines 548--550) of `normalMatrix h w`: `3 * (h * w) + (h + w) * (h * w - 1)`. -/
theorem finrank_ker_normalMatrix {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (normalMatrix h w))) =
      3 * (h * w) + (h + w) * (h * w - 1) := by
  exact (rank_and_ker_pinch (by omega) (by omega)).2.1

/-- The explicit `{0, ±1}` row, column, symbol, box, row-bundle, and column-bundle vectors span
`ker(M)` (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, lines 552--570). -/
theorem span_kernelGenerators_eq_ker (h w : ℕ) :
    Submodule.span ℝ (kernelGenerators h w) =
      LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by
  by_cases hhw : h * w = 0
  · have : IsEmpty (SudokuEdge h w) := ⟨fun e ↦ by cases e <;> exact Fin.elim0 (hhw ▸ ‹_›)⟩
    exact Subsingleton.elim _ _
  · rcases Nat.mul_ne_zero_iff.mp hhw with ⟨h0, w0⟩
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (kernelGenerators_subset_ker h w))
      (rank_and_ker_pinch (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero w0)).2.2

/-- Explicit kernel-basis spanning theorem (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`,
line 570): the row and column type (A) vectors, all type (B) vectors, and the row-bundle and
column-bundle type (C) vectors avoiding symbol `s₀` span `ker(M)`. -/
theorem span_kernelBasisVec_eq_ker {h w : ℕ} (s₀ : Fin (h * w)) :
    Submodule.span ℝ (Set.range (kernelBasisVec h w s₀)) =
      LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr (kernelBasisVec_mem_ker_normalMatrix s₀))) ?_
  rw [finrank_span_eq_card (linearIndependent_kernelBasisVec s₀), card_kernelBasisIdx s₀,
    (rank_and_ker_pinch (pos_h_of_fin s₀) (pos_w_of_fin s₀)).2.1]

/-- Packaged `ℝ`-basis of `ker(M)` avoiding symbol `s₀` (`\label{sec:kernel}`,
`linear-sudoku-arxiv3.tex`, line 570). -/
noncomputable def kernelBasis {h w : ℕ} (s₀ : Fin (h * w)) :
    Module.Basis (KernelBasisIdx h w s₀) ℝ (LinearMap.ker (Matrix.toLin' (normalMatrix h w))) :=
  Module.Basis.mk
    ((linearIndependent_kernelBasisVec s₀).codRestrict _
      (kernelBasisVec_mem_ker_normalMatrix s₀))
    (fun ⟨v, hv⟩ _ ↦ by
      have hv' : v ∈ Submodule.span ℝ (Set.range (kernelBasisVec h w s₀)) := by
        rwa [span_kernelBasisVec_eq_ker s₀]
      rw [Submodule.mem_span_range_iff_exists_fun] at hv'
      rcases hv' with ⟨c, hc⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, Subtype.ext (by simpa using hc)⟩)

lemma kernelBasis_apply {h w : ℕ} (s₀ : Fin (h * w)) (idx : KernelBasisIdx h w s₀) :
    (kernelBasis s₀ idx : SudokuEdge h w → ℝ) = kernelBasisVec h w s₀ idx := by
  simp [kernelBasis]

section KernelSubspaces

/-- Symbol-permutation action of `σ : Equiv.Perm (Fin (h * w))` on `SudokuEdge h w`, fixing
row-column edges and permuting the symbol coordinate of `.rs`, `.cs`, `.bs` edges. -/
def permuteEdgeSymbol {h w : ℕ} (σ : Equiv.Perm (Fin (h * w))) :
    SudokuEdge h w → SudokuEdge h w
  | .rc i j => .rc i j
  | .rs i k => .rs i (σ k)
  | .cs j k => .cs j (σ k)
  | .bs ℓ k => .bs ℓ (σ k)

@[simp, grind =]
lemma permuteEdgeSymbol_rc {h w : ℕ} (σ : Equiv.Perm (Fin (h * w))) (i j : Fin (h * w)) :
    permuteEdgeSymbol σ (.rc i j) = .rc i j := by rfl

@[simp, grind =]
lemma permuteEdgeSymbol_rs {h w : ℕ} (σ : Equiv.Perm (Fin (h * w))) (i k : Fin (h * w)) :
    permuteEdgeSymbol σ (.rs i k) = .rs i (σ k) := by rfl

@[simp, grind =]
lemma permuteEdgeSymbol_cs {h w : ℕ} (σ : Equiv.Perm (Fin (h * w))) (j k : Fin (h * w)) :
    permuteEdgeSymbol σ (.cs j k) = .cs j (σ k) := by rfl

@[simp, grind =]
lemma permuteEdgeSymbol_bs {h w : ℕ} (σ : Equiv.Perm (Fin (h * w))) (ℓ k : Fin (h * w)) :
    permuteEdgeSymbol σ (.bs ℓ k) = .bs ℓ (σ k) := by rfl

/-- Invariance of `v : SudokuEdge h w → ℝ` under every permutation of the symbol set
`Fin (h * w)` (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 569). -/
def IsSymbolPermInvariant {h w : ℕ} (v : SudokuEdge h w → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin (h * w)), ∀ e : SudokuEdge h w, v (permuteEdgeSymbol σ e) = v e

@[grind =]
lemma isSymbolPermInvariant_iff {h w : ℕ} {v : SudokuEdge h w → ℝ} :
    IsSymbolPermInvariant v ↔
      ∀ σ : Equiv.Perm (Fin (h * w)), ∀ e : SudokuEdge h w, v (permuteEdgeSymbol σ e) = v e := by
  rfl

/-- A symbol-permutation-invariant vector is constant across symbols on each row `.rs i _`. -/
theorem IsSymbolPermInvariant.rs_eq {h w : ℕ} {v : SudokuEdge h w → ℝ}
    (hv : IsSymbolPermInvariant v) (i k₁ k₂ : Fin (h * w)) :
    v (.rs i k₁) = v (.rs i k₂) := by
  simpa using (hv (Equiv.swap k₁ k₂) (.rs i k₁)).symm

/-- A symbol-permutation-invariant vector is constant over symbols on each column `.cs j _`. -/
theorem IsSymbolPermInvariant.cs_eq {h w : ℕ} {v : SudokuEdge h w → ℝ}
    (hv : IsSymbolPermInvariant v) (j k₁ k₂ : Fin (h * w)) :
    v (.cs j k₁) = v (.cs j k₂) := by
  simpa using (hv (Equiv.swap k₁ k₂) (.cs j k₁)).symm

/-- A symbol-permutation-invariant vector is constant over symbols on each box `.bs ℓ _`. -/
theorem IsSymbolPermInvariant.bs_eq {h w : ℕ} {v : SudokuEdge h w → ℝ}
    (hv : IsSymbolPermInvariant v) (ℓ k₁ k₂ : Fin (h * w)) :
    v (.bs ℓ k₁) = v (.bs ℓ k₂) := by
  simpa using (hv (Equiv.swap k₁ k₂) (.bs ℓ k₁)).symm

/-- Subspace `U` of `ker(M)` (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 569) spanned
by the row and column varieties of type (A) together with all type (B) vectors. -/
def kernelRowColBoxSubspace (h w : ℕ) : Submodule ℝ (SudokuEdge h w → ℝ) :=
  Submodule.span ℝ
    (Set.range (kerVecRow (h := h) (w := w)) ∪ Set.range (kerVecCol (h := h) (w := w)) ∪
      Set.range (kerVecBox (h := h) (w := w)))

lemma kernelRowColBoxSubspace_def (h w : ℕ) :
    kernelRowColBoxSubspace h w =
      Submodule.span ℝ
        (Set.range (kerVecRow (h := h) (w := w)) ∪ Set.range (kerVecCol (h := h) (w := w)) ∪
          Set.range (kerVecBox (h := h) (w := w))) := by rfl

/-- The subspace `kernelRowColBoxSubspace h w` is contained in `ker(M)`. -/
theorem kernelRowColBoxSubspace_le_ker (h w : ℕ) :
    kernelRowColBoxSubspace h w ≤ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by
  rw [kernelRowColBoxSubspace_def, Submodule.span_le]
  rintro v ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨ℓ, rfl⟩)
  · exact kerVecRow_mem_ker_normalMatrix i
  · exact kerVecCol_mem_ker_normalMatrix j
  · exact kerVecBox_mem_ker_normalMatrix ℓ

/-- Every vector in `U = kernelRowColBoxSubspace h w` is invariant under symbol permutation
(`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 569). -/
theorem isSymbolPermInvariant_of_mem_kernelRowColBoxSubspace {h w : ℕ} {v : SudokuEdge h w → ℝ}
    (hv : v ∈ kernelRowColBoxSubspace h w) : IsSymbolPermInvariant v := by
  rw [kernelRowColBoxSubspace_def] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro x ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨ℓ, rfl⟩) σ e <;> cases e <;> simp
  · intro σ e; rfl
  · intro x y _ _ hx hy σ e; simp [hx σ e, hy σ e]
  · intro a x _ hx σ e; simp [hx σ e]

private abbrev RowColBoxIdx (h w : ℕ) : Type := Fin (h * w) ⊕ Fin (h * w) ⊕ Fin (h * w)

private def rowColBoxVec {h w : ℕ} : RowColBoxIdx h w → SudokuEdge h w → ℝ
  | .inl i => kerVecRow i
  | .inr (.inl j) => kerVecCol j
  | .inr (.inr ℓ) => kerVecBox ℓ

private lemma range_rowColBoxVec (h w : ℕ) :
    Set.range (rowColBoxVec (h := h) (w := w)) =
      Set.range (kerVecRow (h := h) (w := w)) ∪ Set.range (kerVecCol (h := h) (w := w)) ∪
        Set.range (kerVecBox (h := h) (w := w)) := by
  ext v; constructor
  · rintro ⟨i | j | ℓ, rfl⟩
    exacts [Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr ⟨j, rfl⟩), Or.inr ⟨ℓ, rfl⟩]
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨ℓ, rfl⟩)
    exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl j), rfl⟩, ⟨.inr (.inr ℓ), rfl⟩]

private def rowColBoxToKernelIdx {h w : ℕ} (s₀ : Fin (h * w)) :
    RowColBoxIdx h w → KernelBasisIdx h w s₀
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr ℓ) => .inr (.inr (.inl ℓ))

private lemma linearIndependent_rowColBoxVec {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    LinearIndependent ℝ (rowColBoxVec (h := h) (w := w)) := by
  let s₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh hw⟩
  have hinj : Function.Injective (rowColBoxToKernelIdx s₀) := by
    rintro (i₁ | j₁ | ℓ₁) (i₂ | j₂ | ℓ₂) heq <;>
      dsimp only [rowColBoxToKernelIdx] at heq <;> cases heq <;> rfl
  have hcomp : rowColBoxVec (h := h) (w :=
    w) = kernelBasisVec h w s₀ ∘ rowColBoxToKernelIdx s₀ := by
    ext (i | j | ℓ) e <;> rfl
  rw [hcomp]
  exact (linearIndependent_kernelBasisVec s₀).comp (rowColBoxToKernelIdx s₀) hinj

/-- Dimension formula `dim U = 3 * (h * w)` (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`,
line 569). -/
theorem finrank_kernelRowColBoxSubspace (h w : ℕ) :
    Module.finrank ℝ (kernelRowColBoxSubspace h w) = 3 * (h * w) := by
  by_cases hhw : h * w = 0
  · have : IsEmpty (SudokuEdge h w) := ⟨fun e ↦ by cases e <;> exact Fin.elim0 (hhw ▸ ‹_›)⟩
    simp [Submodule.eq_bot_of_subsingleton, hhw]
  · rcases Nat.mul_ne_zero_iff.mp hhw with ⟨h0, w0⟩
    rw [kernelRowColBoxSubspace_def, ← range_rowColBoxVec,
      finrank_span_eq_card (linearIndependent_rowColBoxVec (Nat.pos_of_ne_zero h0)
        (Nat.pos_of_ne_zero w0))]
    simp only [RowColBoxIdx, Fintype.card_sum, Fintype.card_fin]; ring

/-- Subspace `V` of `ker(M)` (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`, line 569) spanned
by the row-bundle and column-bundle vectors of type (C). -/
def kernelBundleSubspace (h w : ℕ) : Submodule ℝ (SudokuEdge h w → ℝ) :=
  Submodule.span ℝ
    ((⋃ p : Fin w, Set.range (kerVecRowBundle (h := h) p)) ∪
      (⋃ q : Fin h, Set.range (kerVecColBundle (w := w) q)))

lemma kernelBundleSubspace_def (h w : ℕ) :
    kernelBundleSubspace h w =
      Submodule.span ℝ
        ((⋃ p : Fin w, Set.range (kerVecRowBundle (h := h) p)) ∪
          (⋃ q : Fin h, Set.range (kerVecColBundle (w := w) q))) := by rfl

/-- The subspace `kernelBundleSubspace h w` is contained in `ker(M)`. -/
theorem kernelBundleSubspace_le_ker (h w : ℕ) :
    kernelBundleSubspace h w ≤ LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by
  rw [kernelBundleSubspace_def, Submodule.span_le]
  rintro v (hv | hv)
  · rcases Set.mem_iUnion.mp hv with ⟨p, k, rfl⟩; exact kerVecRowBundle_mem_ker_normalMatrix p k
  · rcases Set.mem_iUnion.mp hv with ⟨q, k, rfl⟩; exact kerVecColBundle_mem_ker_normalMatrix q k

/-- Each symbol kernel vector `kerVecSym k` lies in `kernelBundleSubspace h w`. -/
theorem kerVecSym_mem_kernelBundleSubspace {h w : ℕ} (k : Fin (h * w)) :
    kerVecSym k ∈ kernelBundleSubspace h w := by
  have heq : kerVecSym k =
      (∑ p : Fin w, kerVecRowBundle (h := h) p k) -
        ∑ q : Fin h, kerVecColBundle (w := w) q k := by
    ext e; simp only [Pi.sub_apply, Finset.sum_apply]
    cases e with
    | rc i j => simp
    | rs i b =>
      simp only [kerVecSym_rs, kerVecRowBundle_rs, kerVecColBundle_rs, Finset.sum_const_zero,
        sub_zero]
      by_cases hk : b = k
      · subst hk; simp
      · simp [hk]
    | cs j b =>
      simp only [kerVecSym_cs, kerVecRowBundle_cs, kerVecColBundle_cs, Finset.sum_const_zero,
        zero_sub]
      by_cases hk : b = k
      · subst hk; simp
      · simp [hk]
    | bs ℓ b =>
      simp only [kerVecSym_bs, kerVecRowBundle_bs, kerVecColBundle_bs]
      by_cases hk : b = k
      · subst hk; simp
      · simp [hk]
  rw [heq]; refine Submodule.sub_mem _ (Submodule.sum_mem _ fun p _ ↦ ?_)
    (Submodule.sum_mem _ fun q _ ↦ ?_)
  · exact Submodule.subset_span (Or.inl (Set.mem_iUnion.mpr ⟨p, k, rfl⟩))
  · exact Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨q, k, rfl⟩))

private abbrev BundleVecIdx (h w : ℕ) : Type := (Fin w × Fin (h * w)) ⊕ (Fin h × Fin (h * w))

private def bundleVec {h w : ℕ} : BundleVecIdx h w → SudokuEdge h w → ℝ
  | .inl (p, k) => kerVecRowBundle p k
  | .inr (q, k) => kerVecColBundle q k

private lemma range_bundleVec (h w : ℕ) :
    Set.range (bundleVec (h := h) (w := w)) =
      (⋃ p : Fin w, Set.range (kerVecRowBundle (h := h) p)) ∪
        (⋃ q : Fin h, Set.range (kerVecColBundle (w := w) q)) := by
  ext v; constructor
  · rintro ⟨⟨p, k⟩ | ⟨q, k⟩, rfl⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨p, k, rfl⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨q, k, rfl⟩)
  · rintro (hv | hv)
    · rcases Set.mem_iUnion.mp hv with ⟨p, k, rfl⟩; exact ⟨.inl (p, k), rfl⟩
    · rcases Set.mem_iUnion.mp hv with ⟨q, k, rfl⟩; exact ⟨.inr (q, k), rfl⟩

private lemma linearIndependent_bundleVec {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    LinearIndependent ℝ (bundleVec (h := h) (w := w)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let c₁ (pk) := c (.inl pk)
  let c₂ (qk) := c (.inr qk)
  have heval : ∀ e : SudokuEdge h w,
      (∑ pk, c₁ pk * kerVecRowBundle pk.1 pk.2 e) +
        (∑ qk, c₂ qk * kerVecColBundle qk.1 qk.2 e) = 0 := fun e ↦ by
    have h0 := congr_fun hc e
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [Fintype.sum_sum_type] at h0
    simpa only [bundleVec, c₁, c₂] using h0
  have hrb0 : ∀ p k, c₁ (p, k) = 0 := fun p k ↦ by
    have hev := heval (.rs (rowRep hh p) k)
    simp only [kerVecRowBundle_rs, kerVecColBundle_rs, rowBundle_rowRep, mul_zero,
      Finset.sum_const_zero, add_zero, Fintype.sum_prod_type] at hev
    have hsum : (∑ p', ∑ k', c₁ (p', k') * (if p = p' ∧ k = k' then (1 : ℝ) else 0)) =
        c₁ (p, k) := by
      simp [mul_ite, ite_and]
    linarith
  have hcb0 : ∀ q k, c₂ (q, k) = 0 := fun q k ↦ by
    have hev := heval (.cs (colRep hw q) k)
    simp only [kerVecRowBundle_cs, kerVecColBundle_cs, colBundle_colRep, mul_zero,
      Finset.sum_const_zero, zero_add, Fintype.sum_prod_type] at hev
    have hsum : (∑ q', ∑ k', c₂ (q', k') * (if q = q' ∧ k = k' then (1 : ℝ) else 0)) =
        c₂ (q, k) := by
      simp [mul_ite, ite_and]
    linarith
  rintro (⟨p, k⟩ | ⟨q, k⟩)
  exacts [hrb0 p k, hcb0 q k]

/-- Dimension formula `dim V = (h + w) * (h * w)` (`\label{sec:kernel}`,
`linear-sudoku-arxiv3.tex`, line 569). -/
theorem finrank_kernelBundleSubspace (h w : ℕ) :
    Module.finrank ℝ (kernelBundleSubspace h w) = (h + w) * (h * w) := by
  by_cases hhw : h * w = 0
  · have : IsEmpty (SudokuEdge h w) := ⟨fun e ↦ by cases e <;> exact Fin.elim0 (hhw ▸ ‹_›)⟩
    simp [Submodule.eq_bot_of_subsingleton, hhw]
  · rcases Nat.mul_ne_zero_iff.mp hhw with ⟨h0, w0⟩
    rw [kernelBundleSubspace_def, ← range_bundleVec,
      finrank_span_eq_card (linearIndependent_bundleVec (Nat.pos_of_ne_zero h0)
        (Nat.pos_of_ne_zero w0))]
    simp only [BundleVecIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private def bundleSumVec {h w : ℕ} : Fin w ⊕ Fin h → SudokuEdge h w → ℝ
  | .inl p => ∑ k : Fin (h * w), kerVecRowBundle p k
  | .inr q => ∑ k : Fin (h * w), kerVecColBundle q k

/-- Dimension bound `dim (U ⊓ V) ≤ h + w` (`\label{sec:kernel}`, `linear-sudoku-arxiv3.tex`,
line 569), proved from symbol-permutation invariance of vectors in `U`. -/
theorem finrank_kernelRowColBoxSubspace_inf_kernelBundleSubspace_le (h w : ℕ) :
    Module.finrank ℝ ↥(kernelRowColBoxSubspace h w ⊓ kernelBundleSubspace h w) ≤ h + w := by
  by_cases hhw : h * w = 0
  · have : IsEmpty (SudokuEdge h w) := ⟨fun e ↦ by cases e <;> exact Fin.elim0 (hhw ▸ ‹_›)⟩
    have hbot : kernelRowColBoxSubspace h w ⊓ kernelBundleSubspace h w = ⊥ :=
      Submodule.eq_bot_of_subsingleton
    rw [hbot]
    simp
  · rcases Nat.mul_ne_zero_iff.mp hhw with ⟨h0, w0⟩
    have hh : 0 < h := Nat.pos_of_ne_zero h0
    have hw : 0 < w := Nat.pos_of_ne_zero w0
    let s₀ : Fin (h * w) := ⟨0, Nat.mul_pos hh hw⟩
    let W := Submodule.span ℝ (Set.range (bundleSumVec (h := h) (w := w)))
    have hle : kernelRowColBoxSubspace h w ⊓ kernelBundleSubspace h w ≤ W := by
      rintro v ⟨hvU, hvV⟩
      have hinv := isSymbolPermInvariant_of_mem_kernelRowColBoxSubspace hvU
      rw [kernelBundleSubspace_def, ← range_bundleVec, SetLike.mem_coe,
        Submodule.mem_span_range_iff_exists_fun] at hvV
      rcases hvV with ⟨c, hc⟩
      let a (p : Fin w) (k : Fin (h * w)) := c (.inl (p, k))
      let b (q : Fin h) (k : Fin (h * w)) := c (.inr (q, k))
      have hval : ∀ e : SudokuEdge h w,
          (∑ p, ∑ k, a p k * kerVecRowBundle p k e) +
            (∑ q, ∑ k, b q k * kerVecColBundle q k e) = v e := fun e ↦ by
        have h0 := congr_fun hc e
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h0
        simpa only [bundleVec, a, b] using h0
      have ha_eq : ∀ p k, a p k = v (.rs (rowRep hh p) s₀) := fun p k ↦ by
        have hv1 := hval (.rs (rowRep hh p) k)
        simp only [kerVecRowBundle_rs, kerVecColBundle_rs, rowBundle_rowRep, mul_zero,
          Finset.sum_const_zero, add_zero] at hv1
        have hsum : (∑ p', ∑ k', a p' k' * (if p = p' ∧ k = k' then (1 : ℝ) else 0)) = a p k := by
          simp [mul_ite, ite_and]
        rw [hsum] at hv1
        exact hv1.trans (hinv.rs_eq (rowRep hh p) k s₀)
      have hb_eq : ∀ q k, b q k = v (.cs (colRep hw q) s₀) := fun q k ↦ by
        have hv1 := hval (.cs (colRep hw q) k)
        simp only [kerVecRowBundle_cs, kerVecColBundle_cs, colBundle_colRep, mul_zero,
          Finset.sum_const_zero, zero_add] at hv1
        have hsum : (∑ q', ∑ k', b q' k' * (if q = q' ∧ k = k' then (1 : ℝ) else 0)) = b q k := by
          simp [mul_ite, ite_and]
        rw [hsum] at hv1
        exact hv1.trans (hinv.cs_eq (colRep hw q) k s₀)
      change v ∈ Submodule.span ℝ (Set.range (bundleSumVec (h := h) (w := w)))
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨Sum.elim (fun p ↦ v (.rs (rowRep hh p) s₀)) (fun q ↦ v (.cs (colRep hw q) s₀)), ?_⟩
      ext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, bundleSumVec, Finset.mul_sum]
      rw [← hval e]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      · rw [ha_eq]
      · rw [hb_eq]
    have hcard : Module.finrank ℝ W ≤ Fintype.card (Fin w ⊕ Fin h) :=
      finrank_range_le_card (R := ℝ) (bundleSumVec (h := h) (w := w))
    calc Module.finrank ℝ ↥(kernelRowColBoxSubspace h w ⊓ kernelBundleSubspace h w)
        ≤ Module.finrank ℝ W := Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin w ⊕ Fin h) := hcard
      _ = h + w := by simp [Fintype.card_sum]; omega

/-- Subspace sum decomposition `U ⊔ V = ker(M)` (`\label{sec:kernel}`,
`linear-sudoku-arxiv3.tex`, line 569). -/
theorem kernelRowColBoxSubspace_sup_kernelBundleSubspace_eq_ker (h w : ℕ) :
    kernelRowColBoxSubspace h w ⊔ kernelBundleSubspace h w =
      LinearMap.ker (Matrix.toLin' (normalMatrix h w)) := by
  by_cases hhw : h * w = 0
  · have : IsEmpty (SudokuEdge h w) := ⟨fun e ↦ by cases e <;> exact Fin.elim0 (hhw ▸ ‹_›)⟩
    exact Subsingleton.elim _ _
  · rcases Nat.mul_ne_zero_iff.mp hhw with ⟨h0, w0⟩
    have hh : 0 < h := Nat.pos_of_ne_zero h0
    have hw : 0 < w := Nat.pos_of_ne_zero w0
    have hle : kernelRowColBoxSubspace h w ⊔ kernelBundleSubspace h w ≤
        LinearMap.ker (Matrix.toLin' (normalMatrix h w)) :=
      sup_le (kernelRowColBoxSubspace_le_ker h w) (kernelBundleSubspace_le_ker h w)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (kernelRowColBoxSubspace h w) (kernelBundleSubspace h w)
    have hU := finrank_kernelRowColBoxSubspace h w
    have hV := finrank_kernelBundleSubspace h w
    have hUV := finrank_kernelRowColBoxSubspace_inf_kernelBundleSubspace_le h w
    have hker := (rank_and_ker_pinch hh hw).2.1
    have hmul : (h + w) * (h * w - 1) + (h + w) = (h + w) * (h * w) := by
      zify [Nat.pos_of_ne_zero hhw]; ring
    have hfin_ge : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (normalMatrix h w))) ≤
        Module.finrank ℝ ↥(kernelRowColBoxSubspace h w ⊔ kernelBundleSubspace h w) := by omega
    have hfin_le : Module.finrank ℝ ↥(kernelRowColBoxSubspace h w ⊔ kernelBundleSubspace h w) ≤
        Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (normalMatrix h w))) :=
      Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hfin_le hfin_ge)

/-- Exact intersection dimension `dim (U ⊓ V) = h + w` when `0 < h` and `0 < w`. -/
theorem finrank_kernelRowColBoxSubspace_inf_kernelBundleSubspace {h w : ℕ}
    (hh : 0 < h) (hw : 0 < w) :
    Module.finrank ℝ ↥(kernelRowColBoxSubspace h w ⊓ kernelBundleSubspace h w) = h + w := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (kernelRowColBoxSubspace h w) (kernelBundleSubspace h w)
  have hU := finrank_kernelRowColBoxSubspace h w
  have hV := finrank_kernelBundleSubspace h w
  have hsup := kernelRowColBoxSubspace_sup_kernelBundleSubspace_eq_ker h w
  have hker := (rank_and_ker_pinch hh hw).2.1
  have hmul : (h + w) * (h * w - 1) + (h + w) = (h + w) * (h * w) := by
    zify [Nat.mul_pos hh hw]; ring
  rw [hsup, hker, hU, hV] at hdim
  omega

end KernelSubspaces

/-- Orthogonal projection matrix `K` onto `ker(M)` with respect to the standard Euclidean inner
product on `SudokuEdge h w → ℝ`. -/
noncomputable def kernelProj (h w : ℕ) : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.toEuclideanLin.symm
    (LinearMap.ker (normalMatrix h w).toEuclideanLin).starProjection.toLinearMap
private lemma toEuclideanLin_kernelProj (h w : ℕ) :
    (kernelProj h w).toEuclideanLin =
      (LinearMap.ker (normalMatrix h w).toEuclideanLin).starProjection.toLinearMap := by
  exact Matrix.toEuclideanLin.apply_symm_apply _
private lemma kernelProj_mulVec_toLp {h w : ℕ} (v : SudokuEdge h w → ℝ) :
    WithLp.toLp 2 (kernelProj h w *ᵥ v) =
      (LinearMap.ker (normalMatrix h w).toEuclideanLin).starProjection (WithLp.toLp 2 v) := by
  simpa [Matrix.toLpLin_apply] using congrArg
    (fun f : EuclideanSpace ℝ (SudokuEdge h w) →ₗ[ℝ] _ ↦ f (WithLp.toLp 2 v))
    (toEuclideanLin_kernelProj h w)
/-- The orthogonal kernel projector `kernelProj h w` is symmetric. -/
@[simp] theorem transpose_kernelProj (h w : ℕ) : (kernelProj h w)ᵀ = kernelProj h w := by
  apply Matrix.toEuclideanLin.injective
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_kernelProj]
  refine LinearMap.ext fun x ↦ ?_
  have hsa := isSelfAdjoint_starProjection (LinearMap.ker (normalMatrix h w).toEuclideanLin)
  have hadj : LinearMap.adjoint
      (LinearMap.ker (normalMatrix h w).toEuclideanLin).starProjection.toLinearMap =
      ((star (LinearMap.ker (normalMatrix h w).toEuclideanLin).starProjection :
        EuclideanSpace ℝ (SudokuEdge h w) →L[ℝ] _).toLinearMap) := rfl
  rw [hadj, hsa.star_eq]
/-- The orthogonal kernel projector `kernelProj h w` is idempotent. -/
@[simp] theorem kernelProj_mul_self (h w : ℕ) :
    kernelProj h w * kernelProj h w = kernelProj h w := by
  apply Matrix.toEuclideanLin.injective; rw [Matrix.toLpLin_mul_same, toEuclideanLin_kernelProj]
  exact LinearMap.ext fun x ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)
/-- A vector is fixed by `kernelProj h w` if and only if it lies in `ker(M)`. -/
theorem kernelProj_mulVec_eq_self_iff {h w : ℕ} {v : SudokuEdge h w → ℝ} :
    kernelProj h w *ᵥ v = v ↔ normalMatrix h w *ᵥ v = 0 := by
  have h1 : kernelProj h w *ᵥ v = v ↔
      (LinearMap.ker (normalMatrix h w).toEuclideanLin).starProjection (WithLp.toLp 2 v) =
        WithLp.toLp 2 v := by
    rw [← kernelProj_mulVec_toLp]; exact ⟨congrArg (WithLp.toLp 2), congrArg WithLp.ofLp⟩
  rw [h1, Submodule.starProjection_eq_self_iff, LinearMap.mem_ker]
  exact ⟨fun h0 ↦ by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h0,
    fun h0 ↦ by rw [Matrix.toLpLin_apply]; simp [h0]⟩
/-- Left multiplication of `kernelProj h w` by `normalMatrix h w` vanishes. -/
@[simp] theorem normalMatrix_mul_kernelProj (h w : ℕ) :
    normalMatrix h w * kernelProj h w = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_kernelProj, map_zero]
  exact LinearMap.ext fun x ↦ LinearMap.mem_ker.mp
    (Submodule.starProjection_apply_mem (LinearMap.ker (normalMatrix h w).toEuclideanLin) x)
/-- Right multiplication of `kernelProj h w` by `normalMatrix h w` vanishes. -/
@[simp] theorem kernelProj_mul_normalMatrix (h w : ℕ) :
    kernelProj h w * normalMatrix h w = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, transpose_normalMatrix, transpose_kernelProj,
    normalMatrix_mul_kernelProj, Matrix.transpose_zero]
/-- Right multiplication of `kernelProj h w` by `tileIncidenceMatrix h w` vanishes. -/
@[simp] theorem kernelProj_mul_tileIncidenceMatrix (h w : ℕ) :
    kernelProj h w * tileIncidenceMatrix h w = 0 := by
  let A := kernelProj h w * tileIncidenceMatrix h w
  have hAA : A * Aᵀ = 0 := by
    calc A * Aᵀ = kernelProj h w * (tileIncidenceMatrix h w * (tileIncidenceMatrix h w)ᵀ) *
          (kernelProj h w)ᵀ := by simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (kernelProj h w * normalMatrix h w) * kernelProj h w := by
          rw [← normalMatrix_def, transpose_kernelProj]
      _ = 0 := by rw [kernelProj_mul_normalMatrix, Matrix.zero_mul]
  ext e t; have hdiag : (A * Aᵀ) e e = 0 := by rw [hAA, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hdiag
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
    rw [Matrix.transpose_apply]; exact mul_self_nonneg (A e s)).mp hdiag t (Finset.mem_univ t)
  rwa [Matrix.transpose_apply, mul_self_eq_zero] at hzero
/-- The all-ones vector lies in the kernel of `kernelProj h w`. -/
@[simp] theorem kernelProj_mulVec_ones (h w : ℕ) : kernelProj h w *ᵥ 1 = 0 := by
  by_cases hn : h * w = 0
  · ext e; cases e <;> exact Fin.elim0 (hn ▸ ‹_›)
  · have hsmul : ((h * w : ℕ) : ℝ) • (kernelProj h w *ᵥ 1) = 0 := by
      rw [← Matrix.mulVec_smul, ← tileIncidenceMatrix_mulVec_ones, Matrix.mulVec_mulVec,
        kernelProj_mul_tileIncidenceMatrix, Matrix.zero_mulVec]
    exact (smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr hn)
/-- Uniqueness characterization of `kernelProj h w`: any matrix `P` satisfying `P * W = 0` that
fixes every vector in `ker(M)` equals `kernelProj h w`. -/
theorem eq_kernelProj_of_mul_tileIncidence_zero_and_fixes_ker {h w : ℕ}
    (P : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) (hW : P * tileIncidenceMatrix h w = 0)
    (hker : ∀ v, normalMatrix h w *ᵥ v = 0 → P *ᵥ v = v) : P = kernelProj h w := by
  let U := LinearMap.ker (normalMatrix h w).toEuclideanLin
  let R := LinearMap.range (normalMatrix h w).toEuclideanLin
  have hadj : (normalMatrix h w).toEuclideanLin.adjoint = (normalMatrix h w).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_normalMatrix]
  have hR_orth : Rᗮ = U := by
    ext x; rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    refine ⟨fun hx ↦ ?_, fun hx u hu ↦ ?_⟩
    · have hy : ⟪(normalMatrix h w).toEuclideanLin ((normalMatrix h w).toEuclideanLin x), x⟫_ℝ =
          0 := hx _ ⟨(normalMatrix h w).toEuclideanLin x, rfl⟩
      rwa [← LinearMap.adjoint_inner_right, hadj, inner_self_eq_zero] at hy
    · rcases hu with ⟨y, rfl⟩; rw [← LinearMap.adjoint_inner_right, hadj, hx, inner_zero_right]
  have hU_orth : Uᗮ = R := by rw [← hR_orth, Submodule.orthogonal_orthogonal]
  have hmulVec : ∀ u : SudokuEdge h w → ℝ, P *ᵥ u = kernelProj h w *ᵥ u := fun u ↦ by
    let xu : EuclideanSpace ℝ (SudokuEdge h w) := WithLp.toLp 2 u
    have horth_mem : xu - U.starProjection xu ∈ R := by
      rw [← hU_orth, ← Submodule.starProjection_orthogonal_val]
      exact Submodule.starProjection_apply_mem _ _
    rcases horth_mem with ⟨z, hz⟩
    have hdiff : u - kernelProj h w *ᵥ u =
        tileIncidenceMatrix h w *ᵥ ((tileIncidenceMatrix h w)ᵀ *ᵥ z.ofLp) := by
      have h1 : (xu - U.starProjection xu).ofLp = u - kernelProj h w *ᵥ u := by
        change xu.ofLp - (U.starProjection xu).ofLp = _; rw [← kernelProj_mulVec_toLp]
      have h2 : ((normalMatrix h w).toEuclideanLin z).ofLp =
          tileIncidenceMatrix h w *ᵥ ((tileIncidenceMatrix h w)ᵀ *ᵥ z.ofLp) := by
        simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, normalMatrix_def, Matrix.mulVec_mulVec]
      exact h1.symm.trans ((congrArg WithLp.ofLp hz.symm).trans h2)
    have hPu_sub : P *ᵥ (u - kernelProj h w *ᵥ u) = 0 := by
      rw [hdiff, Matrix.mulVec_mulVec, hW, Matrix.zero_mulVec]
    have hPu_ker : P *ᵥ (kernelProj h w *ᵥ u) = kernelProj h w *ᵥ u :=
      hker _ (by rw [Matrix.mulVec_mulVec, normalMatrix_mul_kernelProj, Matrix.zero_mulVec])
    calc P *ᵥ u = P *ᵥ (kernelProj h w *ᵥ u + (u - kernelProj h w *ᵥ u)) := by rw [add_sub_cancel]
      _ = kernelProj h w *ᵥ u := by rw [Matrix.mulVec_add, hPu_ker, hPu_sub, add_zero]
  ext e f; simpa [Matrix.mulVec_single, mul_one, Matrix.col_apply] using
    congr_fun (hmulVec (Pi.single f 1)) e
/-- Principal submatrix `K[S]` of `kernelProj h w` restricted to `residualEdgeFinset S`. -/
noncomputable def kernelProjSub {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (residualEdgeFinset S) (residualEdgeFinset S) ℝ :=
  (kernelProj h w).submatrix Subtype.val Subtype.val
lemma kernelProjSub_def {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    kernelProjSub S = (kernelProj h w).submatrix Subtype.val Subtype.val := by rfl
@[grind =] lemma kernelProjSub_apply {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : residualEdgeFinset S) :
    kernelProjSub S e f = kernelProj h w e.1 f.1 := by rfl
/-- The residual principal submatrix `kernelProjSub S` is symmetric. -/
@[simp] theorem transpose_kernelProjSub {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    (kernelProjSub S)ᵀ = kernelProjSub S := by
  ext e f; rw [Matrix.transpose_apply, kernelProjSub_apply, kernelProjSub_apply,
    ← Matrix.transpose_apply (kernelProj h w), transpose_kernelProj]
/-- Proposition 2.4(a) (`\label{prop:Kres-MG}`, `linear-sudoku-arxiv3.tex`, lines 574--578):
for any partial Sudoku `S`, `K[S] *ᵥ 1 = 0`. -/
theorem kernelProjSub_mulVec_ones {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S) :
    kernelProjSub S *ᵥ 1 = 0 := by
  rcases isPartialSudoku_iff.mp hS with ⟨hPLS, hBoxInj⟩
  rcases isPartialLatinSquare_iff.mp hPLS with ⟨hRowInj, hColInj⟩
  let indS : SudokuEdge h w → ℝ := fun f ↦ if f ∈ residualEdgeFinset S then 1 else 0
  let xFilled : SudokuTile h w → ℝ := fun t ↦ if S t.1 t.2.1 = some t.2.2 then 1 else 0
  have hfilled : tileIncidenceMatrix h w *ᵥ xFilled = 1 - indS := by
    ext f; rw [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.one_apply]
    simp only [tileIncidenceMatrix_apply, xFilled, indS, mem_residualEdgeFinset_iff]
    let F := Finset.univ.filter fun t : SudokuTile h w ↦
      f ∈ tileEdges t ∧ S t.1 t.2.1 = some t.2.2
    have hcard : (∑ t : SudokuTile h w, (if f ∈ tileEdges t then (1 : ℝ) else 0) *
          (if S t.1 t.2.1 = some t.2.2 then 1 else 0)) = (F.card : ℝ) := by
      rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h1 : f ∈ tileEdges t <;> by_cases h2 : S t.1 t.2.1 = some t.2.2 <;> simp [h1, h2]
    rw [hcard]
    have hnot : ∀ t ∈ F, ¬ isResidualEdge S f := by
      rintro ⟨r, c, s⟩ hm hres
      rcases mem_tileEdges_iff.mp (Finset.mem_filter.mp hm).2.1 with rfl | rfl | rfl | rfl
      · exact Option.some_ne_none s ((Finset.mem_filter.mp hm).2.2.symm.trans hres)
      · exact hres c (Finset.mem_filter.mp hm).2.2
      · exact hres r (Finset.mem_filter.mp hm).2.2
      · exact hres (r, c) (mem_boxCells_iff.mpr rfl) (Finset.mem_filter.mp hm).2.2
    by_cases hres : isResidualEdge S f
    · rw [Finset.eq_empty_of_forall_notMem fun t ht ↦ hnot t ht hres]; simp [hres]
    · have hne : F.Nonempty := by
        rcases f with ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩ | ⟨ℓ, k⟩
        · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hres; exact ⟨(i, j, s), by simp [F, hs]⟩
        · simp only [isResidualEdge_rs, not_forall, Decidable.not_not] at hres
          rcases hres with ⟨j, hj⟩; exact ⟨(i, j, k), by simp [F, hj]⟩
        · simp only [isResidualEdge_cs, not_forall, Decidable.not_not] at hres
          rcases hres with ⟨i, hi⟩; exact ⟨(i, j, k), by simp [F, hi]⟩
        · simp only [isResidualEdge_bs, not_forall, Decidable.not_not] at hres
          rcases hres with ⟨⟨i, j⟩, hp, hij⟩
          exact ⟨(i, j, k), by simp [F, mem_boxCells_iff.mp hp, hij]⟩
      have hle1 : F.card ≤ 1 := Finset.card_le_one.mpr fun ⟨r₁, c₁, s₁⟩ hm₁ ⟨r₂, c₂, s₂⟩ hm₂ ↦ by
        rcases (Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2 with
          ⟨⟨he₁, hs₁⟩, he₂, hs₂⟩
        rcases f with ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩ | ⟨ℓ, k⟩
        · simp only [mem_tileEdges_iff, SudokuEdge.rc.injEq, reduceCtorEq, or_false] at he₁ he₂
          rcases he₁, he₂ with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          exact Prod.ext rfl (Prod.ext rfl (Option.some.inj (hs₁.symm.trans hs₂)))
        · simp only [mem_tileEdges_iff, SudokuEdge.rs.injEq, reduceCtorEq, false_or,
            or_false] at he₁ he₂; rcases he₁, he₂ with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          exact Prod.ext rfl (Prod.ext (hRowInj i c₁ c₂ k hs₁ hs₂) rfl)
        · simp only [mem_tileEdges_iff, SudokuEdge.cs.injEq, reduceCtorEq, false_or,
            or_false] at he₁ he₂; rcases he₁, he₂ with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          exact Prod.ext (hColInj j r₁ r₂ k hs₁ hs₂) rfl
        · simp only [mem_tileEdges_iff, SudokuEdge.bs.injEq, reduceCtorEq, false_or] at he₁ he₂
          rcases he₁, he₂ with ⟨⟨hb₁, rfl⟩, hb₂, rfl⟩
          have heq := hBoxInj r₁ c₁ r₂ c₂ k (hb₁.symm.trans hb₂) hs₁ hs₂
          exact Prod.ext heq.1 (Prod.ext heq.2 rfl)
      rw [Nat.le_antisymm hle1 hne.card_pos]; simp [hres]
  have hKindS : kernelProj h w *ᵥ indS = 0 := by
    have h1 : indS = 1 - tileIncidenceMatrix h w *ᵥ xFilled := by rw [hfilled, sub_sub_cancel]
    rw [h1, Matrix.mulVec_sub, kernelProj_mulVec_ones, Matrix.mulVec_mulVec,
      kernelProj_mul_tileIncidenceMatrix, Matrix.zero_mulVec, sub_zero]
  ext e
  have he : (kernelProjSub S *ᵥ 1) e = (kernelProj h w *ᵥ indS) e.1 := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    simp only [kernelProjSub_apply, Pi.one_apply, mul_one, indS, mul_ite, mul_zero]
    rw [Finset.sum_coe_sort (residualEdgeFinset S) (fun f ↦ kernelProj h w e.1 f),
      ← Finset.sum_filter]; congr 1; ext f; simp
  rw [he, hKindS, Pi.zero_apply, Pi.zero_apply]
/-- Proposition 2.4(b) (`\label{prop:Kres-MG}`, `linear-sudoku-arxiv3.tex`, lines 574--580):
orthogonality of `kernelProjSub S` and `residualNormalMatrix S`, `K[S] * M_S = 0`. -/
@[simp] theorem kernelProjSub_mul_residualNormalMatrix {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    kernelProjSub S * residualNormalMatrix S = 0 := by
  have hKW : kernelProjSub S * residualIncidenceMatrix S = 0 := by
    ext e s; rw [Matrix.zero_apply, Matrix.mul_apply]
    have hs : (∑ f : residualEdgeFinset S, kernelProjSub S e f * residualIncidenceMatrix S f s) =
        ∑ f : SudokuEdge h w, kernelProj h w e.1 f * tileIncidenceMatrix h w f s.1 := by
      simp only [kernelProjSub_apply, residualIncidenceMatrix_apply, tileIncidenceMatrix_apply]
      rw [Finset.sum_coe_sort (residualEdgeFinset S)
        (fun f ↦ kernelProj h w e.1 f * if f ∈ tileEdges s.1 then (1 : ℝ) else 0)]
      refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_
      simp [show f ∉ tileEdges s.1 from fun hm ↦ hf ((mem_availTiles_iff.mp s.2) hm)]
    rw [hs, ← Matrix.mul_apply, kernelProj_mul_tileIncidenceMatrix, Matrix.zero_apply]
  rw [residualNormalMatrix_def, ← Matrix.mul_assoc, hKW, Matrix.zero_mul]
/-- Orthogonality `M_S * K[S] = 0` between `residualNormalMatrix S` and `kernelProjSub S`. -/
@[simp] theorem residualNormalMatrix_mul_kernelProjSub {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    residualNormalMatrix S * kernelProjSub S = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, transpose_kernelProjSub,
    transpose_residualNormalMatrix, kernelProjSub_mul_residualNormalMatrix, Matrix.transpose_zero]
/-- Lemma 2.5 (`\label{lem:shift}`, `linear-sudoku-arxiv3.tex`, lines 604--608): if `A` and `B`
are symmetric `ι × ι` real matrices with `A * B = 0`, `A + B` nonsingular, and `B *ᵥ b = 0`, then
`A *ᵥ ((A + B)⁻¹ *ᵥ b) = b`. -/
theorem mul_add_inv_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) (hAB : A * B = 0) (hUnit : IsUnit (A + B)) {b : ι → ℝ}
    (hBb : B *ᵥ b = 0) : A *ᵥ ((A + B)⁻¹ *ᵥ b) = b := by
  let x := (A + B)⁻¹ *ᵥ b
  have hx : (A + B) *ᵥ x = b := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (A + B) ((Matrix.isUnit_iff_isUnit_det (A + B)).mp hUnit),
      Matrix.one_mulVec]
  have hBA : B * A = 0 := by rw [← hA, ← hB, ← Matrix.transpose_mul, hAB, Matrix.transpose_zero]
  have hBBx : B *ᵥ (B *ᵥ x) = 0 := by
    have h1 := congrArg (B *ᵥ ·) hx
    rwa [hBb, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBA,
      Matrix.zero_mulVec, zero_add] at h1
  have hBx : B *ᵥ x = 0 := by
    have hdot : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by
      calc (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = (x ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ x) := by rw [Matrix.vecMul_transpose]
        _ = (x ᵥ* B) ⬝ᵥ (B *ᵥ x) := by rw [hB]
        _ = x ⬝ᵥ (B *ᵥ (B *ᵥ x)) := (Matrix.dotProduct_mulVec x B (B *ᵥ x)).symm
        _ = 0 := by rw [hBBx, dotProduct_zero]
    rw [dotProduct] at hdot; ext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_self_nonneg ((B *ᵥ x) j)).mp hdot i (Finset.mem_univ i))
  have hadd : A *ᵥ x + B *ᵥ x = b := by rwa [Matrix.add_mulVec] at hx
  simpa [x, hBx] using hadd

end Papers.arxiv_2310_15279
