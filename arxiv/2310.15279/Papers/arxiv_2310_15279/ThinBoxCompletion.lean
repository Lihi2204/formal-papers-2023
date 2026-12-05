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

public import Papers.arxiv_2310_15279.KPrimeSparse

import Papers.arxiv_2310_15279.ThinBoxBarriers
import Papers.arxiv_2310_15279.InverseNormBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Completion of Thin-Box Partial Sudokus (Proposition 6.3)

Formalization of Proposition 6.3 of Dukes and Nimegeers (`arXiv:2310.15279v3`), proving under
standard Lean axioms that for every fixed box width `w ≥ 2`, there exists `ε = ε(w) > 0` such that
every sufficiently large `(h, w)` partial Sudoku (`h ≥ 2`) in which every row, column, symbol, and
box is used at most `ε * (h * w)` times admits a fractional Sudoku completion.

## Proof outline

1. Given `S` of type `(h, w)` (`h, w ≥ 2`) with density `ε = 1 / (1500 * w^2)`, for each column
   bundle `q : Fin h` and symbol `k`, the number of row bundles in which `k` already occurs in
   column bundle `q` equals the number of columns in bundle `q` already containing `k`. A bijection
   between the unused row bundles and unused columns in bundle `q` assigns target symbols
   `targetSyms p j` to each row bundle `p : Fin w` and column `j`.
2. Applying `exists_extension_partialLatinRect_support` independently to each row-bundle slice
   yields a partial Sudoku `S'` refining `S`, sparse with parameter `ε₁ = 3 * (δ_rect + ε_rect)`,
   and column-bundle closed: every symbol occurring in column bundle `q` of `S'` occurs in every
   column and every box of column bundle `q`.
3. Column-bundle closure implies `HasAvailability (1 - 3 * ε₁) S'` and eliminates all four
   `scb`-constrained relations in `sum_abs_kernelProjRestrict_row_le_of_scb_zero`, yielding
   `‖kDoublePrime S'‖ ≤ (11 / 2) * ε₁`.
4. With `η = 2 * n / 3` and `ΔA = ΔM + η • K''`, `‖A⁻¹ * ΔA‖ ≤ 1 / 2`, so
   `hasFractionalSudokuCompletion_of_shiftedNormalMatrix_perturb` gives a fractional completion of
   `S'`, which restricts to a fractional completion of `S`.

## Source correspondence

- Proposition 6.3 (`linear-sudoku-arxiv3.tex`, lines 1675--1693):
  `kDoublePrime`, `hasFractionalSudokuCompletion_of_partialRefines`,
  `exists_eps_thinBox_fractionalCompletion`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix Matrix.Norms.Operator

/-! ### Section 1: Refinement monotonicity and doubly-restricted kernel perturbation `K''` -/

/-- Any fractional Sudoku completion of a refinement `S'` of `S` is also a fractional Sudoku
completion of `S`. -/
theorem hasFractionalSudokuCompletion_of_partialRefines {h w : ℕ}
    {S S' : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hRef : PartialRefines S S') (hComp : HasFractionalSudokuCompletion S') :
    HasFractionalSudokuCompletion S := by
  obtain ⟨f, hf⟩ := hasFractionalSudokuCompletion_iff.mp hComp
  rcases isFractionalSudokuCompletion_iff.mp hf with ⟨h01, hpre, hcol, hrow, hcell, hbox⟩
  exact hasFractionalSudokuCompletion_iff.mpr
    ⟨f, isFractionalSudokuCompletion_iff.mpr
      ⟨h01, fun i j k hs ↦ hpre i j k (partialRefines_iff.mp hRef i j k hs),
        hcol, hrow, hcell, hbox⟩⟩

/-- Doubly-restricted kernel perturbation `K''` for thin-box completion, agreeing with `kPrime S`
on residual rows `e ∈ residualEdgeFinset S` and vanishing on non-residual rows. -/
noncomputable def kDoublePrime {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.of fun e f ↦ if e ∈ residualEdgeFinset S then kPrime S e f else 0

lemma kDoublePrime_def {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    kDoublePrime S =
      Matrix.of fun e f ↦ if e ∈ residualEdgeFinset S then kPrime S e f else 0 := by rfl

@[grind =]
lemma kDoublePrime_apply {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e f : SudokuEdge h w) :
    kDoublePrime S e f = if e ∈ residualEdgeFinset S then kPrime S e f else 0 := by rfl

/-! ### Section 2: Column-bundle closure, availability, and perturbation completion -/

private def IsColBundleClosed {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  ∀ (q : Fin h) (k : Fin (h * w)),
    (symCellsInColBundle S q k).Nonempty →
      (∀ j, colBundle j = q → ∃ i, S i j = some k) ∧
      (∀ ℓ, boxColBundle ℓ = q → ∃ p ∈ boxCells ℓ, S p.1 p.2 = some k)

private lemma symCellsInColBundle_eq_empty_of_cs {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hclosed : IsColBundleClosed S)
    {j k : Fin (h * w)} (he : SudokuEdge.cs j k ∈ residualEdgeFinset S) :
    symCellsInColBundle S (colBundle j) k = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := (hclosed (colBundle j) k (Finset.nonempty_iff_ne_empty.mpr hne)).1 j rfl
  exact (isResidualEdge_cs j k).mp (mem_residualEdgeFinset_iff.mp he) i hi

private lemma symCellsInColBundle_eq_empty_of_bs {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hclosed : IsColBundleClosed S)
    {ℓ k : Fin (h * w)} (he : SudokuEdge.bs ℓ k ∈ residualEdgeFinset S) :
    symCellsInColBundle S (boxColBundle ℓ) k = ∅ := by
  by_contra hne
  obtain ⟨p, hp, hpk⟩ := (hclosed (boxColBundle ℓ) k (Finset.nonempty_iff_ne_empty.mpr hne)).2 ℓ rfl
  exact (isResidualEdge_bs ℓ k).mp (mem_residualEdgeFinset_iff.mp he) p hp hpk

private lemma cs_mem_residual_of_scb_empty {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {q : Fin h} {j k : Fin (h * w)}
    (hempty : symCellsInColBundle S q k = ∅) (hq : colBundle j = q) :
    SudokuEdge.cs j k ∈ residualEdgeFinset S := by
  rw [mem_residualEdgeFinset_iff, isResidualEdge_cs]
  intro i hi
  have hmem : (i, j) ∈ symCellsInColBundle S q k := mem_symCellsInColBundle_iff.mpr ⟨hq, hi⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

private lemma bs_mem_residual_of_scb_empty {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {q : Fin h} {ℓ k : Fin (h * w)}
    (hempty : symCellsInColBundle S q k = ∅) (hq : boxColBundle ℓ = q) :
    SudokuEdge.bs ℓ k ∈ residualEdgeFinset S := by
  rw [mem_residualEdgeFinset_iff, isResidualEdge_bs]
  intro p hp hpk
  have hc : colBundle p.2 = q := (sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hp)).2.trans hq
  have hmem : p ∈ symCellsInColBundle S q k := mem_symCellsInColBundle_iff.mpr ⟨hc, hpk⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

private lemma mem_availTiles_iff_edges' {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {i j k : Fin (h * w)} :
    (i, j, k) ∈ availTiles S ↔ S i j = none ∧ (∀ j', S i j' ≠ some k) ∧
      (∀ i', S i' j ≠ some k) ∧ ∀ p ∈ boxCells (sudokuBox i j), S p.1 p.2 ≠ some k := by
  simp only [mem_availTiles_iff, tileEdges_def, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, mem_residualEdgeFinset_iff, isResidualEdge_rc,
    isResidualEdge_rs, isResidualEdge_cs, isResidualEdge_bs]

private lemma card_biUnion_toFinset_le' {α β : Type*} [DecidableEq β] (F : Finset α)
    (g : α → Option β) : (F.biUnion (fun x ↦ (g x).toFinset)).card ≤ F.card :=
  Finset.card_biUnion_le.trans
    ((Finset.sum_le_card_nsmul F _ 1 fun x _ ↦ by cases g x <;> simp).trans (by simp))

private lemma avail_ge_of_three_bad' {h w : ℕ} {ε : ℝ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {e : SudokuEdge h w} {α : Type*}
    (U B₁ B₂ B₃ : Finset α) (emb : α → SudokuTile h w) (hU : U.card = h * w)
    (hinj : Function.Injective emb)
    (hcov : ∀ a ∈ U, ¬ (emb a ∈ availTiles S ∧ e ∈ tileEdges (emb a)) →
      a ∈ B₁ ∨ a ∈ B₂ ∨ a ∈ B₃)
    (hb₁ : (B₁.card : ℝ) ≤ ε * (h * w : ℕ)) (hb₂ : (B₂.card : ℝ) ≤ ε * (h * w : ℕ))
    (hb₃ : (B₃.card : ℝ) ≤ ε * (h * w : ℕ)) :
    (1 - 3 * ε) * (h * w : ℕ) ≤ (((availTiles S).filter (fun t ↦ e ∈ tileEdges t)).card : ℝ) := by
  classical
  let G := U.filter (fun a ↦ emb a ∈ availTiles S ∧ e ∈ tileEdges (emb a))
  have hsub : U ⊆ G ∪ B₁ ∪ B₂ ∪ B₃ := fun a ha ↦ by
    by_cases hg : emb a ∈ availTiles S ∧ e ∈ tileEdges (emb a)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hg⟩)))
    · rcases hcov a ha hg with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · exact Finset.mem_union_right _ h3
  have hnat : h * w ≤ G.card + B₁.card + B₂.card + B₃.card := hU.symm.trans_le
    ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)))
  have hG : (G.card : ℝ) ≤ (((availTiles S).filter (fun t ↦ e ∈ tileEdges t)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card_of_injOn emb
      (fun a ha ↦ Finset.mem_filter.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2)
      (fun _ _ _ _ h ↦ hinj h))
  have hr : ((h * w : ℕ) : ℝ) ≤ G.card + B₁.card + B₂.card + B₃.card := by exact_mod_cast hnat
  linarith

private lemma hasAvailability_of_colBundleClosed {h w : ℕ} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hrow : ∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hbox : ∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hsym : ∀ k, (symFilledCount S k : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hsrb : ∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ ε₁ * (h : ℕ))
    (hclosed : IsColBundleClosed S) : HasAvailability (1 - 3 * ε₁) S := by
  have hsym' : ∀ k, ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
      S p.1 p.2 = some k)).card : ℝ) ≤ ε₁ * (h * w : ℕ) := fun k ↦ by
    simpa only [symFilledCount_def] using hsym k
  have hzero_le : (0 : ℝ) ≤ ε₁ * (h * w : ℕ) := by positivity
  rw [hasAvailability_iff]
  intro e he
  have he_res := mem_residualEdgeFinset_iff.mp he
  cases e with
  | rc i j =>
    refine avail_ge_of_three_bad' Finset.univ
      ((filledColsInRow S i).biUnion (fun j' ↦ (S i j').toFinset))
      ((filledRowsInCol S j).biUnion (fun i' ↦ (S i' j).toFinset))
      ((filledCellsInBox S (sudokuBox i j)).biUnion (fun p ↦ (S p.1 p.2).toFinset))
      (fun k ↦ (i, j, k)) (by simp) (fun _ _ heq ↦ (Prod.mk.inj (Prod.mk.inj heq).2).2)
      (fun k _ hnot ↦ ?_)
      ((Nat.cast_le.mpr (card_biUnion_toFinset_le' _ _)).trans (hrow i))
      ((Nat.cast_le.mpr (card_biUnion_toFinset_le' _ _)).trans (hcol j))
      ((Nat.cast_le.mpr (card_biUnion_toFinset_le' _ _)).trans (hbox (sudokuBox i j)))
    by_contra! h
    exact hnot ⟨mem_availTiles_iff_edges'.mpr ⟨he_res,
      fun j' hj' ↦ h.1 (Finset.mem_biUnion.mpr
        ⟨j', mem_filledColsInRow_iff.mpr (by simp [hj']), by simp [hj']⟩),
      fun i' hi' ↦ h.2.1 (Finset.mem_biUnion.mpr
        ⟨i', mem_filledRowsInCol_iff.mpr (by simp [hi']), by simp [hi']⟩),
      fun p hp hpS ↦ h.2.2 (Finset.mem_biUnion.mpr
        ⟨p, mem_filledCellsInBox_iff.mpr ⟨mem_boxCells_iff.mp hp, by simp [hpS]⟩,
          by simp [hpS]⟩)⟩, by simp⟩
  | rs i k =>
    let allSym := Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦ S p.1 p.2 = some k)
    let B₂ := allSym.image Prod.snd
    let B₃ := ((symCellsInRowBundle S (rowBundle i) k).image (fun p ↦ colBundle p.2)).biUnion
      (colsInBundle w)
    have hb2 : (B₂.card : ℝ) ≤ ε₁ * (h * w : ℕ) :=
      (Nat.cast_le.mpr (Finset.card_image_le (s := allSym) (f := Prod.snd))).trans (hsym' k)
    have hb3 : (B₃.card : ℝ) ≤ ε₁ * (h * w : ℕ) := by
      have hnat : B₃.card ≤ (symCellsInRowBundle S (rowBundle i) k).card * w :=
        Finset.card_biUnion_le.trans (by
          simp only [card_colsInBundle, Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right w Finset.card_image_le)
      calc (B₃.card : ℝ)
          ≤ ((symCellsInRowBundle S (rowBundle i) k).card : ℝ) * (w : ℕ) := by exact_mod_cast hnat
        _ ≤ (ε₁ * (h : ℕ)) * (w : ℕ) :=
            mul_le_mul_of_nonneg_right (hsrb (rowBundle i) k) (Nat.cast_nonneg w)
        _ = ε₁ * (h * w : ℕ) := by push_cast; ring
    refine avail_ge_of_three_bad' Finset.univ (filledColsInRow S i) B₂ B₃
      (fun j ↦ (i, j, k)) (by simp) (fun _ _ heq ↦ (Prod.mk.inj (Prod.mk.inj heq).2).1)
      (fun j _ hnot ↦ ?_) (hrow i) hb2 hb3
    by_contra! h
    exact hnot ⟨mem_availTiles_iff_edges'.mpr
      ⟨by simpa [mem_filledColsInRow_iff] using h.1, he_res,
       fun i' hi' ↦ h.2.1 (Finset.mem_image.mpr
         ⟨(i', j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩, rfl⟩),
       fun p hp hpS ↦ by
         rcases sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hp) with ⟨hr, hc⟩
         rw [boxRowBundle_sudokuBox] at hr; rw [boxColBundle_sudokuBox] at hc
         exact h.2.2 (Finset.mem_biUnion.mpr ⟨colBundle j, Finset.mem_image.mpr
           ⟨p, mem_symCellsInRowBundle_iff.mpr ⟨hr, hpS⟩, hc⟩, mem_colsInBundle_iff.mpr rfl⟩)⟩,
      by simp⟩
  | cs j k =>
    have hempty := symCellsInColBundle_eq_empty_of_cs hclosed he
    let allSym := Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦ S p.1 p.2 = some k)
    have hb2 : ((allSym.image Prod.fst).card : ℝ) ≤ ε₁ * (h * w : ℕ) :=
      (Nat.cast_le.mpr (Finset.card_image_le (s := allSym) (f := Prod.fst))).trans (hsym' k)
    refine avail_ge_of_three_bad' Finset.univ (filledRowsInCol S j) (allSym.image Prod.fst)
      ∅ (fun i ↦ (i, j, k)) (by simp) (fun _ _ heq ↦ (Prod.mk.inj heq).1)
      (fun i _ hnot ↦ ?_) (hcol j) hb2 (by simpa using hzero_le)
    by_contra! h
    exact hnot ⟨mem_availTiles_iff_edges'.mpr
      ⟨by simpa [mem_filledRowsInCol_iff] using h.1,
       fun j' hj' ↦ h.2.1 (Finset.mem_image.mpr
         ⟨(i, j'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩),
       he_res,
       fun p hp hpS ↦ by
         have hc : colBundle p.2 = colBundle j := by
           simpa [boxColBundle_sudokuBox] using (sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hp)).2
         have hmem : p ∈ symCellsInColBundle S (colBundle j) k :=
           mem_symCellsInColBundle_iff.mpr ⟨hc, hpS⟩
         rw [hempty] at hmem
         exact Finset.notMem_empty _ hmem⟩, by simp⟩
  | bs ℓ k =>
    have hempty := symCellsInColBundle_eq_empty_of_bs hclosed he
    have hb2 : (((symCellsInRowBundle S (boxRowBundle ℓ) k).image Prod.fst ×ˢ
        colsInBundle w (boxColBundle ℓ)).card : ℝ) ≤ ε₁ * (h * w : ℕ) := by
      have hnat : ((symCellsInRowBundle S (boxRowBundle ℓ) k).image Prod.fst ×ˢ
          colsInBundle w (boxColBundle ℓ)).card ≤
          (symCellsInRowBundle S (boxRowBundle ℓ) k).card * w := by
        rw [Finset.card_product, card_colsInBundle]
        exact Nat.mul_le_mul_right w Finset.card_image_le
      calc (((symCellsInRowBundle S (boxRowBundle ℓ) k).image Prod.fst ×ˢ
              colsInBundle w (boxColBundle ℓ)).card : ℝ)
          ≤ ((symCellsInRowBundle S (boxRowBundle ℓ) k).card : ℝ) * (w : ℕ) := by
            exact_mod_cast hnat
        _ ≤ (ε₁ * (h : ℕ)) * (w : ℕ) :=
            mul_le_mul_of_nonneg_right (hsrb (boxRowBundle ℓ) k) (Nat.cast_nonneg w)
        _ = ε₁ * (h * w : ℕ) := by push_cast; ring
    refine avail_ge_of_three_bad' (boxCells ℓ) (filledCellsInBox S ℓ)
      ((symCellsInRowBundle S (boxRowBundle ℓ) k).image Prod.fst ×ˢ
        colsInBundle w (boxColBundle ℓ))
      ∅ (fun p ↦ (p.1, p.2, k)) (card_boxCells ℓ)
      (fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
      (fun ⟨i, j⟩ hp hnot ↦ ?_) (hbox ℓ) hb2 (by simpa using hzero_le)
    have hb : sudokuBox i j = ℓ := mem_boxCells_iff.mp hp
    rcases sudokuBox_eq_iff.mp hb with ⟨hr, hc⟩
    by_contra! h
    exact hnot ⟨mem_availTiles_iff_edges'.mpr
      ⟨by simpa [mem_filledCellsInBox_iff, hb] using h.1,
       fun j' hj' ↦ h.2.1 (Finset.mem_product.mpr ⟨Finset.mem_image.mpr
         ⟨(i, j'), mem_symCellsInRowBundle_iff.mpr ⟨hr, hj'⟩, rfl⟩,
         mem_colsInBundle_iff.mpr hc⟩),
       fun i' hi' ↦ by
         have hmem : (i', j) ∈ symCellsInColBundle S (boxColBundle ℓ) k :=
           mem_symCellsInColBundle_iff.mpr ⟨hc, hi'⟩
         rw [hempty] at hmem
         exact Finset.notMem_empty _ hmem,
       hb ▸ he_res⟩, by simp [hb]⟩

private lemma linfty_opNorm_kDoublePrime_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) {ε₁ : ℝ}
    (hε₁ : 0 ≤ ε₁) {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialSudoku S)
    (hrow : ∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hbox : ∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hsym : ∀ k, (symFilledCount S k : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hsrb : ∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ ε₁ * (h : ℕ))
    (hclosed : IsColBundleClosed S) :
    ‖kDoublePrime S‖ ≤ (11 / 2) * ε₁ := by
  have hscb_one : ∀ q k, ((symCellsInColBundle S q k).card : ℝ) ≤ (1 : ℝ) * (w : ℕ) := by
    intro q k
    have hnat : (symCellsInColBundle S q k).card ≤ w := by
      refine (Finset.card_le_card_of_injOn Prod.snd
        (fun p hp ↦ Finset.mem_coe.mpr (mem_colsInBundle_iff.mpr
          (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp)).1))
        fun p₁ hp₁ p₂ hp₂ heq ↦ ?_).trans_eq (card_colsInBundle w q)
      have h1 := (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp₁)).2
      have h2 := (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp₂)).2
      exact Prod.ext
        ((isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1).2 p₁.2 p₁.1 p₂.1 k
          h1 (heq ▸ h2)) heq
    simpa only [one_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hs_edge : EdgeSubsetSparsity (Finset.univ \ residualEdgeFinset S) ε₁ ε₁ 1 :=
    edgeSubsetSparsity_compl_residual_general hε₁ hε₁ zero_le_one hrow hcol hbox
      (fun k ↦ by simpa only [symFilledCount_def] using hsym k) hsrb hscb_one
  refine (linfty_opNorm_le_iff _ (by positivity)).mpr fun e ↦ ?_
  by_cases he : e ∈ residualEdgeFinset S
  · have hrow_eq : ∑ f : SudokuEdge h w, |kDoublePrime S e f| =
        ∑ f : SudokuEdge h w, |kernelProjRestrict (Finset.univ \ residualEdgeFinset S) e f| := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [kDoublePrime_apply, he, ↓reduceIte, kPrime_def]
    rw [hrow_eq]
    have heB : e ∉ Finset.univ \ residualEdgeFinset S := fun h ↦ (Finset.mem_sdiff.mp h).2 he
    have hbound := sum_abs_kernelProjRestrict_row_le_of_scb_zero hh hw hs_edge heB
      (fun j₁ k₁ hEq j₂ hq hmem ↦ (Finset.mem_sdiff.mp hmem).2 <|
        cs_mem_residual_of_scb_empty
          (symCellsInColBundle_eq_empty_of_cs hclosed (hEq ▸ he)) hq.symm)
      (fun j₁ k₁ hEq ℓ₂ hq hmem ↦ (Finset.mem_sdiff.mp hmem).2 <|
        bs_mem_residual_of_scb_empty
          (symCellsInColBundle_eq_empty_of_cs hclosed (hEq ▸ he)) hq)
      (fun ℓ₁ k₁ hEq j₂ hq hmem ↦ (Finset.mem_sdiff.mp hmem).2 <|
        cs_mem_residual_of_scb_empty
          (symCellsInColBundle_eq_empty_of_bs hclosed (hEq ▸ he)) hq)
      (fun ℓ₁ k₁ hEq ℓ₂ hq hmem ↦ (Finset.mem_sdiff.mp hmem).2 <|
        bs_mem_residual_of_scb_empty
          (symCellsInColBundle_eq_empty_of_bs hclosed (hEq ▸ he)) hq)
    simpa only [max_self] using hbound
  · have hzero : ∑ f : SudokuEdge h w, |kDoublePrime S e f| = 0 :=
      Finset.sum_eq_zero fun f _ ↦ by simp [kDoublePrime_apply, he]
    rw [hzero]
    positivity

private lemma hasFractionalSudokuCompletion_of_colBundleClosed_sparse {h w : ℕ}
    (hh : 2 ≤ h) (hw : 2 ≤ w) {ε₁ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 3 / 500)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialSudoku S)
    (hrow : ∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hbox : ∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hsym : ∀ k, (symFilledCount S k : ℝ) ≤ ε₁ * (h * w : ℕ))
    (hsrb : ∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ ε₁ * (h : ℕ))
    (hclosed : IsColBundleClosed S) : HasFractionalSudokuCompletion S := by
  let n : ℝ := (h * w : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; positivity
  let η : ℝ := 2 * n / 3
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let ΔA : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
    normalMatrixDelta S + η • kDoublePrime S
  have havail : HasAvailability (1 - 3 * ε₁) S :=
    hasAvailability_of_colBundleClosed hε₁0 hrow hcol hbox hsym hsrb hclosed
  have hΔM : ‖normalMatrixDelta S‖ ≤ 12 * ε₁ * n := by
    have h1 := linfty_opNorm_normalMatrixDelta_le_of_hasAvailability (δ := 3 * ε₁) (by linarith)
      havail
    have hcast : ((h * w : ℕ) : ℝ) = n := by dsimp [n]; push_cast; rfl
    rw [hcast] at h1
    linarith
  have hK'' : ‖kDoublePrime S‖ ≤ (11 / 2) * ε₁ :=
    linfty_opNorm_kDoublePrime_le hh hw hε₁0 hS hrow hcol hbox hsym hsrb hclosed
  have hAinv : ‖(shiftedNormalMatrix h w η)⁻¹‖ ≤ 15 / (4 * n) :=
    (linfty_opNorm_shiftedNormalMatrix_inv_lt hh hw).le
  have hΔA : ‖ΔA‖ ≤ (47 / 3) * ε₁ * n := by
    calc ‖ΔA‖ ≤ ‖normalMatrixDelta S‖ + ‖η • kDoublePrime S‖ := norm_add_le _ _
      _ = ‖normalMatrixDelta S‖ + |η| * ‖kDoublePrime S‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ = ‖normalMatrixDelta S‖ + η * ‖kDoublePrime S‖ := by rw [abs_of_pos hη_pos]
      _ ≤ 12 * ε₁ * n + η * ((11 / 2) * ε₁) := by
          nlinarith [hΔM, hK'', hη_pos]
      _ = (47 / 3) * ε₁ * n := by dsimp [η]; ring
  have hnorm : ‖(shiftedNormalMatrix h w η)⁻¹ * ΔA‖ ≤ 1 / 2 := by
    calc ‖(shiftedNormalMatrix h w η)⁻¹ * ΔA‖
        ≤ ‖(shiftedNormalMatrix h w η)⁻¹‖ * ‖ΔA‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (15 / (4 * n)) * ((47 / 3) * ε₁ * n) :=
          mul_le_mul hAinv hΔA (norm_nonneg _) (by positivity)
      _ = (235 / 4) * ε₁ := by field_simp [hn_pos.ne']; ring
      _ ≤ 1 / 2 := by linarith
  refine hasFractionalSudokuCompletion_of_shiftedNormalMatrix_perturb hh hw hη_pos.ne' hS ΔA
    hnorm ?_ ?_
  · intro e f
    simp only [ΔA, Matrix.sub_apply, shiftedNormalMatrix_def, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, normalMatrixDelta_apply,
      borderedNormalMatrix_apply_res_res e.2 f.2, kDoublePrime_apply, e.2, kPrime_apply, f.2,
      ↓reduceIte, kernelProjSub_apply]
    ring
  · intro e f hf
    simp only [ΔA, Matrix.sub_apply, shiftedNormalMatrix_def, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, normalMatrixDelta_apply,
      borderedNormalMatrix_apply_res_notRes e.2 hf, kDoublePrime_apply, e.2, kPrime_apply, hf,
      ↓reduceIte]
    ring

/-! ### Section 3: Column-bundle-closed extension via Lemma 6.2 (`lem:extension`) -/

private def occBoxes {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (q : Fin h) (k : Fin (h * w)) : Finset (Fin w) :=
  (symCellsInColBundle S q k).image (fun ij ↦ rowBundle ij.1)

private def usedCols {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (q : Fin h) (k : Fin (h * w)) : Finset (Fin (h * w)) :=
  (symCellsInColBundle S q k).image Prod.snd

private lemma usedCols_subset {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (q : Fin h) (k : Fin (h * w)) : usedCols S q k ⊆ colsInBundle w q := by
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨ij, hij, rfl⟩
  exact mem_colsInBundle_iff.mpr (mem_symCellsInColBundle_iff.mp hij).1

private lemma card_occBoxes_eq_card_usedCols {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S)
    (q : Fin h) (k : Fin (h * w)) :
    (occBoxes S q k).card = (usedCols S q k).card := by
  have h1 : (occBoxes S q k).card = (symCellsInColBundle S q k).card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    rcases mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp₁) with ⟨hc₁, hk₁⟩
    rcases mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp₂) with ⟨hc₂, hk₂⟩
    have hbox : sudokuBox p₁.1 p₁.2 = sudokuBox p₂.1 p₂.2 :=
      sudokuBox_eq_iff.mpr ⟨by simpa [boxRowBundle_sudokuBox] using heq,
        by simpa [boxColBundle_sudokuBox] using hc₁.trans hc₂.symm⟩
    obtain ⟨hi, hj⟩ := (isPartialSudoku_iff.mp hS).2 p₁.1 p₁.2 p₂.1 p₂.2 k hbox hk₁ hk₂
    exact Prod.ext hi hj
  have h2 : (usedCols S q k).card = (symCellsInColBundle S q k).card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    have hk₁ := (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp₁)).2
    have hk₂ := (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp₂)).2
    exact Prod.ext
      ((isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1).2 p₁.2 p₁.1 p₂.1 k
        hk₁ (heq ▸ hk₂)) heq
  exact h1.trans h2.symm

private lemma card_compl_occBoxes_eq {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S)
    (q : Fin h) (k : Fin (h * w)) :
    (Finset.univ \ occBoxes S q k).card = (colsInBundle w q \ usedCols S q k).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset (usedCols_subset S q k),
    Finset.card_univ, Fintype.card_fin, card_colsInBundle,
    card_occBoxes_eq_card_usedCols hS q k]

private noncomputable def unusedBundleColEquiv {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S)
    (q : Fin h) (k : Fin (h * w)) :
    ↥(Finset.univ \ occBoxes S q k) ≃ ↥(colsInBundle w q \ usedCols S q k) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact card_compl_occBoxes_eq hS q k)

private noncomputable def targetSyms {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S)
    (p : Fin w) (j : Fin (h * w)) : Finset (Fin (h * w)) := by
  classical
  exact Finset.univ.filter fun k ↦
    (occBoxes S (colBundle j) k).Nonempty ∧
      ∃ hp : p ∈ Finset.univ \ occBoxes S (colBundle j) k,
        (unusedBundleColEquiv hS (colBundle j) k ⟨p, hp⟩).1 = j

private lemma mem_targetSyms_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S)
    {p : Fin w} {j k : Fin (h * w)} :
    k ∈ targetSyms hS p j ↔
      (occBoxes S (colBundle j) k).Nonempty ∧
        ∃ hp : p ∈ Finset.univ \ occBoxes S (colBundle j) k,
          (unusedBundleColEquiv hS (colBundle j) k ⟨p, hp⟩).1 = j := by
  classical
  simp [targetSyms]

private lemma card_targetSyms_le {h w : ℕ} {ε : ℝ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S)
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ))
    (p : Fin w) (j : Fin (h * w)) :
    ((targetSyms hS p j).card : ℝ) ≤ (w : ℝ) * (ε * (h * w : ℕ)) := by
  classical
  let q := colBundle j
  let F := Finset.univ.filter (fun ij : Fin (h * w) × Fin (h * w) ↦
    colBundle ij.2 = q ∧ S ij.1 ij.2 ≠ none)
  have hsub : targetSyms hS p j ⊆ F.biUnion (fun ij ↦ (S ij.1 ij.2).toFinset) := by
    intro k hk
    obtain ⟨hne, _⟩ := (mem_targetSyms_iff hS).mp hk
    obtain ⟨p₀, hp₀⟩ := hne
    rcases Finset.mem_image.mp hp₀ with ⟨ij, hij, _⟩
    rcases mem_symCellsInColBundle_iff.mp hij with ⟨hjq, hSijk⟩
    exact Finset.mem_biUnion.mpr
      ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjq, by simp [hSijk]⟩, by simp [hSijk]⟩
  have hFcard : F.card = ∑ j' ∈ colsInBundle w q, (filledRowsInCol S j').card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (t := colsInBundle w q) (g := Prod.snd)
      (fun ij hij ↦ mem_colsInBundle_iff.mpr (Finset.mem_filter.mp hij).2.1)]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun ij _ ↦ ij.1)
      (fun ij hij ↦ mem_filledRowsInCol_iff.mpr <| by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2.2
        rwa [(Finset.mem_filter.mp hij).2] at h1)
      (fun ij₁ h₁ ij₂ h₂ heq ↦ Prod.ext heq
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
      (fun i hi ↦ ⟨(i, j'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_colsInBundle_iff.mp hj', mem_filledRowsInCol_iff.mp hi⟩, rfl⟩,
        rfl⟩)
  have hcard_le : (targetSyms hS p j).card ≤ ∑ j' ∈ colsInBundle w q, (filledRowsInCol S j').card :=
    (Finset.card_le_card hsub).trans ((card_biUnion_toFinset_le' F (fun ij ↦ S ij.1 ij.2)).trans
      (le_of_eq hFcard))
  calc ((targetSyms hS p j).card : ℝ)
      ≤ ∑ j' ∈ colsInBundle w q, ((filledRowsInCol S j').card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ _j' ∈ colsInBundle w q, (ε * (h * w : ℕ)) := Finset.sum_le_sum fun j' _ ↦ hcol j'
    _ = (w : ℝ) * (ε * (h * w : ℕ)) := by
        rw [Finset.sum_const, card_colsInBundle, nsmul_eq_mul]

private lemma card_filter_mem_targetSyms_le {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S)
    (p : Fin w) (k : Fin (h * w)) :
    ((Finset.univ : Finset (Fin (h * w))).filter (fun j ↦ k ∈ targetSyms hS p j)).card ≤
      symFilledCount S k := by
  classical
  let A := Finset.univ.filter (fun ij : Fin (h * w) × Fin (h * w) ↦ S ij.1 ij.2 = some k)
  let Q := A.image (fun ij ↦ colBundle ij.2)
  have hle : ((Finset.univ : Finset (Fin (h * w))).filter (fun j ↦ k ∈ targetSyms hS p j)).card ≤
      Q.card := by
    refine Finset.card_le_card_of_injOn colBundle (fun j hj ↦ ?_) fun j₁ hj₁ j₂ hj₂ hq ↦ ?_
    · obtain ⟨⟨p₀, hp₀⟩, _⟩ :=
        (mem_targetSyms_iff hS).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      rcases Finset.mem_image.mp hp₀ with ⟨ij, hij, _⟩
      rcases mem_symCellsInColBundle_iff.mp hij with ⟨hjq, hSijk⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSijk⟩, hjq⟩)
    · obtain ⟨_, hp₁, hφ₁⟩ :=
        (mem_targetSyms_iff hS).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
      obtain ⟨_, hp₂, hφ₂⟩ :=
        (mem_targetSyms_iff hS).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
      rw [← hφ₁, ← hφ₂]
      have htr : ∀ (q' : Fin h) (hq' : colBundle j₁ = q')
          (hm₁ : p ∈ Finset.univ \ occBoxes S (colBundle j₁) k)
          (hm₂ : p ∈ Finset.univ \ occBoxes S q' k),
          (unusedBundleColEquiv hS (colBundle j₁) k ⟨p, hm₁⟩).1 =
            (unusedBundleColEquiv hS q' k ⟨p, hm₂⟩).1 := by
        rintro _ rfl _ _; rfl
      exact htr (colBundle j₂) hq hp₁ hp₂
  exact hle.trans (Finset.card_image_le.trans (le_of_eq (symFilledCount_def S k).symm))

private def rowBundleSlice {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (p : Fin w) :
    Fin h → Fin (h * w) → Option (Fin (h * w)) :=
  fun u j ↦ S (rowsInBundleEquiv h p u).1 j

private lemma rowBundleSlice_isPartialLatinSquare {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S) (p : Fin w) :
    IsPartialLatinSquare (rowBundleSlice S p) := by
  rcases isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1 with ⟨hrow, hcol⟩
  refine isPartialLatinSquare_iff.mpr ⟨fun u j₁ j₂ k h₁ h₂ ↦ hrow _ j₁ j₂ k h₁ h₂,
    fun j u₁ u₂ k h₁ h₂ ↦ ?_⟩
  exact (rowsInBundleEquiv h p).injective (Subtype.ext (hcol j _ _ k h₁ h₂))

private lemma rowBundleSlice_isEpsDense {h w : ℕ} (hw : 2 ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hrow : ∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε * (h * w : ℕ))
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ))
    (hsym : ∀ k, (symFilledCount S k : ℝ) ≤ ε * (h * w : ℕ))
    (p : Fin w) : IsEpsDenseLatinRect ((w : ℝ) * ε) (rowBundleSlice S p) := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  refine isEpsDenseLatinRect_iff.mpr ⟨fun u ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · have heq : filledColsInRow (rowBundleSlice S p) u =
        filledColsInRow S (rowsInBundleEquiv h p u).1 := by
      ext j; simp [mem_filledColsInRow_iff, rowBundleSlice]
    rw [heq]
    exact (hrow _).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
  · have hle : (filledRowsInCol (rowBundleSlice S p) j).card ≤ (filledRowsInCol S j).card :=
      Finset.card_le_card_of_injOn (fun u ↦ (rowsInBundleEquiv h p u).1)
        (fun u hu ↦ by
          have h1 : rowBundleSlice S p u j ≠ none :=
            mem_filledRowsInCol_iff.mp (Finset.mem_coe.mp hu)
          exact Finset.mem_coe.mpr (mem_filledRowsInCol_iff.mpr h1))
        (fun _ _ _ _ heq ↦ (rowsInBundleEquiv h p).injective (Subtype.ext heq))
    have hcast : ((filledRowsInCol (rowBundleSlice S p) j).card : ℝ) ≤ ε * (h * w : ℕ) :=
      (Nat.cast_le.mpr hle).trans (hcol j)
    calc ((filledRowsInCol (rowBundleSlice S p) j).card : ℝ)
        ≤ ε * (h * w : ℕ) := hcast
      _ = (w : ℝ) * ε * (h : ℕ) := by push_cast; ring
  · have hle : (Finset.univ.filter (fun uj : Fin h × Fin (h * w) ↦
        rowBundleSlice S p uj.1 uj.2 = some k)).card ≤ symFilledCount S k := by
      rw [symFilledCount_def]
      refine Finset.card_le_card_of_injOn (fun uj ↦ ((rowsInBundleEquiv h p uj.1).1, uj.2))
        (fun uj huj ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp huj)).2⟩))
        fun uj₁ _ uj₂ _ heq ↦ ?_
      rcases Prod.mk.inj heq with ⟨hu, hj⟩
      exact Prod.ext ((rowsInBundleEquiv h p).injective (Subtype.ext hu)) hj
    calc ((Finset.univ.filter (fun uj : Fin h × Fin (h * w) ↦
            rowBundleSlice S p uj.1 uj.2 = some k)).card : ℝ)
        ≤ (symFilledCount S k : ℝ) := Nat.cast_le.mpr hle
      _ ≤ ε * (h * w : ℕ) := hsym k
      _ = (w : ℝ) * ε * (h : ℕ) := by push_cast; ring

private lemma exists_colBundleClosed_extension {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : 2 * (w : ℝ) ^ 2 * ε < 1 / 6)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialSudoku S)
    (hrow : ∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε * (h * w : ℕ))
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ))
    (hsym : ∀ k, (symFilledCount S k : ℝ) ≤ ε * (h * w : ℕ)) :
    let ε₁ : ℝ := 3 * (2 * (w : ℝ) ^ 2 * ε + (w : ℝ) * ε)
    ∃ S' : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)),
      PartialRefines S S' ∧ IsPartialSudoku S' ∧
      (∀ i, ((filledColsInRow S' i).card : ℝ) ≤ ε₁ * (h * w : ℕ)) ∧
      (∀ j, ((filledRowsInCol S' j).card : ℝ) ≤ ε₁ * (h * w : ℕ)) ∧
      (∀ ℓ, ((filledCellsInBox S' ℓ).card : ℝ) ≤ ε₁ * (h * w : ℕ)) ∧
      (∀ k, (symFilledCount S' k : ℝ) ≤ ε₁ * (h * w : ℕ)) ∧
      (∀ p k, ((symCellsInRowBundle S' p k).card : ℝ) ≤ ε₁ * (h : ℕ)) ∧
      IsColBundleClosed S' := by
  classical
  dsimp only
  let ε_rect : ℝ := (w : ℝ) * ε
  let δ_rect : ℝ := 2 * (w : ℝ) ^ 2 * ε
  let ε₁ : ℝ := 3 * (δ_rect + ε_rect)
  have hwr : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hhr : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hεr0 : 0 < ε_rect := by dsimp [ε_rect]; positivity
  have hδr0 : 0 < δ_rect := by dsimp [δ_rect]; positivity
  have hεr_lt : ε_rect < 1 / 6 := by
    have : ε_rect < δ_rect := by dsimp [ε_rect, δ_rect]; nlinarith
    linarith
  have hmn : h ≤ h * w := Nat.le_mul_of_pos_right h (by omega)
  have hexP : ∀ p : Fin w,
      ∃ P' : Fin h → Fin (h * w) → Option (Fin (h * w)),
        IsPartialLatinSquare P' ∧ PartialRefines (rowBundleSlice S p) P' ∧
        IsEpsDenseLatinRect ε₁ P' ∧
        (∀ j, ∀ k ∈ targetSyms hS p j, ∃ u, P' u j = some k) ∧
        (∀ u j k, rowBundleSlice S p u j = none → P' u j = some k → k ∈ targetSyms hS p j) := by
    intro p
    refine exists_extension_partialLatinRect_support hεr0 hεr_lt hδr0 hε_hi hmn
      (rowBundleSlice_isPartialLatinSquare hS p)
      (rowBundleSlice_isEpsDense hw hε0.le hrow hcol hsym p) (targetSyms hS p)
      (fun j ↦ ?_) (fun k ↦ ?_)
    · calc ((targetSyms hS p j).card : ℝ)
          ≤ (w : ℝ) * (ε * (h * w : ℕ)) := card_targetSyms_le hS hcol p j
        _ < δ_rect * (h : ℕ) := by
            dsimp [δ_rect]; push_cast; nlinarith [mul_pos hε0 (by positivity : (0 : ℝ) < (h : ℝ))]
    · calc (((Finset.univ : Finset (Fin (h * w))).filter
              (fun j ↦ k ∈ targetSyms hS p j)).card : ℝ)
          ≤ (symFilledCount S k : ℝ) := Nat.cast_le.mpr (card_filter_mem_targetSyms_le hS p k)
        _ ≤ ε * (h * w : ℕ) := hsym k
        _ < δ_rect * (h : ℕ) := by
            have hwh : (0 : ℝ) < ε * (h : ℝ) * (w : ℝ) := by positivity
            dsimp [δ_rect]; push_cast; nlinarith
  let P' : Fin w → Fin h → Fin (h * w) → Option (Fin (h * w)) := fun p ↦ (hexP p).choose
  have hP'_pl : ∀ p, IsPartialLatinSquare (P' p) := fun p ↦ (hexP p).choose_spec.1
  have hP'_ref : ∀ p, PartialRefines (rowBundleSlice S p) (P' p) :=
    fun p ↦ (hexP p).choose_spec.2.1
  have hP'_dense : ∀ p, IsEpsDenseLatinRect ε₁ (P' p) := fun p ↦ (hexP p).choose_spec.2.2.1
  have hP'_cov : ∀ p j, ∀ k ∈ targetSyms hS p j, ∃ u, P' p u j = some k :=
    fun p ↦ (hexP p).choose_spec.2.2.2.1
  have hP'_add : ∀ p u j k, rowBundleSlice S p u j = none → P' p u j = some k →
      k ∈ targetSyms hS p j := fun p ↦ (hexP p).choose_spec.2.2.2.2
  let idxOf : Fin (h * w) → Fin h :=
    fun i ↦ (rowsInBundleEquiv h (rowBundle i)).symm ⟨i, mem_rowsInBundle_iff.mpr rfl⟩
  have hidx_val : ∀ i : Fin (h * w), (rowsInBundleEquiv h (rowBundle i) (idxOf i)).1 = i :=
    fun i ↦ congrArg Subtype.val
      ((rowsInBundleEquiv h (rowBundle i)).apply_symm_apply ⟨i, mem_rowsInBundle_iff.mpr rfl⟩)
  let S' : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)) :=
    fun i j ↦ P' (rowBundle i) (idxOf i) j
  have hS'_slice : ∀ p u j, S' (rowsInBundleEquiv h p u).1 j = P' p u j := by
    intro p u j
    let i := (rowsInBundleEquiv h p u).1
    have hp : rowBundle i = p := mem_rowsInBundle_iff.mp (rowsInBundleEquiv h p u).2
    have hpair : ∀ (p' : Fin w) (hEq : rowBundle i = p'),
        P' (rowBundle i) (idxOf i) j =
          P' p' ((rowsInBundleEquiv h p').symm ⟨i, mem_rowsInBundle_iff.mpr hEq⟩) j := by
      rintro _ rfl; rfl
    rw [show S' i j = P' (rowBundle i) (idxOf i) j from rfl, hpair p hp]
    congr 1
    exact (rowsInBundleEquiv h p).symm_apply_apply u
  have hRef : PartialRefines S S' := partialRefines_iff.mpr fun i j k hk ↦ by
    have hslice : rowBundleSlice S (rowBundle i) (idxOf i) j = some k := by
      dsimp only [rowBundleSlice]; rw [hidx_val i]; exact hk
    exact partialRefines_iff.mp (hP'_ref (rowBundle i)) (idxOf i) j k hslice
  have hAdded : ∀ i j k, S i j = none → S' i j = some k → k ∈ targetSyms hS (rowBundle i) j := by
    intro i j k hn hs
    have hslice : rowBundleSlice S (rowBundle i) (idxOf i) j = none := by
      dsimp only [rowBundleSlice]; rw [hidx_val i]; exact hn
    exact hP'_add (rowBundle i) (idxOf i) j k hslice hs
  have hS_none_or_eq : ∀ {i j k}, S' i j = some k → S i j = none ∨ S i j = some k := by
    intro i j k hs'
    cases hSij : S i j with
    | none => exact Or.inl rfl
    | some s =>
      have := (partialRefines_iff.mp hRef i j s hSij).symm.trans hs'
      exact Or.inr (congrArg some (Option.some.inj this))
  have hS'_col : ∀ j i₁ i₂ k, S' i₁ j = some k → S' i₂ j = some k → i₁ = i₂ := by
    intro j i₁ i₂ k h₁ h₂
    by_cases hp : rowBundle i₁ = rowBundle i₂
    · have hu₁ : P' (rowBundle i₁) (idxOf i₁) j = some k := h₁
      have hu₂ : P' (rowBundle i₁) ((rowsInBundleEquiv h (rowBundle i₁)).symm
          ⟨i₂, mem_rowsInBundle_iff.mpr hp.symm⟩) j = some k := by
        have := hS'_slice (rowBundle i₁)
          ((rowsInBundleEquiv h (rowBundle i₁)).symm ⟨i₂, mem_rowsInBundle_iff.mpr hp.symm⟩) j
        have hv : (rowsInBundleEquiv h (rowBundle i₁)
            ((rowsInBundleEquiv h (rowBundle i₁)).symm
              ⟨i₂, mem_rowsInBundle_iff.mpr hp.symm⟩)).1 = i₂ :=
          congrArg Subtype.val ((rowsInBundleEquiv h (rowBundle i₁)).apply_symm_apply _)
        rw [hv] at this
        exact this.symm.trans h₂
      have hueq := (isPartialLatinSquare_iff.mp (hP'_pl (rowBundle i₁))).2 j _ _ k hu₁ hu₂
      have hv1 := hidx_val i₁
      have hv2 : (rowsInBundleEquiv h (rowBundle i₁)
          ((rowsInBundleEquiv h (rowBundle i₁)).symm
            ⟨i₂, mem_rowsInBundle_iff.mpr hp.symm⟩)).1 = i₂ :=
        congrArg Subtype.val ((rowsInBundleEquiv h (rowBundle i₁)).apply_symm_apply _)
      rw [← hv1, hueq, hv2]
    · exfalso
      rcases hS_none_or_eq h₁ with hn₁ | hs₁ <;> rcases hS_none_or_eq h₂ with hn₂ | hs₂
      · obtain ⟨_, hp₁, hφ₁⟩ := (mem_targetSyms_iff hS).mp (hAdded i₁ j k hn₁ h₁)
        obtain ⟨_, hp₂, hφ₂⟩ := (mem_targetSyms_iff hS).mp (hAdded i₂ j k hn₂ h₂)
        have hsub : unusedBundleColEquiv hS (colBundle j) k ⟨rowBundle i₁, hp₁⟩ =
            unusedBundleColEquiv hS (colBundle j) k ⟨rowBundle i₂, hp₂⟩ :=
          Subtype.ext (hφ₁.trans hφ₂.symm)
        exact hp (congrArg Subtype.val ((unusedBundleColEquiv hS (colBundle j) k).injective hsub))
      · obtain ⟨_, hp₁, hφ₁⟩ := (mem_targetSyms_iff hS).mp (hAdded i₁ j k hn₁ h₁)
        have hnot : j ∉ usedCols S (colBundle j) k :=
          (Finset.mem_sdiff.mp (hφ₁ ▸ (unusedBundleColEquiv hS (colBundle j) k ⟨_, hp₁⟩).2)).2
        exact hnot (Finset.mem_image.mpr
          ⟨(i₂, j), mem_symCellsInColBundle_iff.mpr ⟨rfl, hs₂⟩, rfl⟩)
      · obtain ⟨_, hp₂, hφ₂⟩ := (mem_targetSyms_iff hS).mp (hAdded i₂ j k hn₂ h₂)
        have hnot : j ∉ usedCols S (colBundle j) k :=
          (Finset.mem_sdiff.mp (hφ₂ ▸ (unusedBundleColEquiv hS (colBundle j) k ⟨_, hp₂⟩).2)).2
        exact hnot (Finset.mem_image.mpr
          ⟨(i₁, j), mem_symCellsInColBundle_iff.mpr ⟨rfl, hs₁⟩, rfl⟩)
      · exact hp (congrArg rowBundle
          ((isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1).2 j i₁ i₂ k hs₁ hs₂))
  have hS'_sud : IsPartialSudoku S' := by
    refine isPartialSudoku_iff.mpr ⟨isPartialLatinSquare_iff.mpr
      ⟨fun i j₁ j₂ k h₁ h₂ ↦ (isPartialLatinSquare_iff.mp (hP'_pl (rowBundle i))).1
        (idxOf i) j₁ j₂ k h₁ h₂, hS'_col⟩,
      fun i₁ j₁ i₂ j₂ k hbox h₁ h₂ ↦ ?_⟩
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      have hp : rowBundle i₁ = rowBundle i₂ := by
        have := congrArg boxRowBundle hbox; simpa [boxRowBundle_sudokuBox] using this
      have hq : colBundle j₁ = colBundle j₂ := by
        have := congrArg boxColBundle hbox; simpa [boxColBundle_sudokuBox] using this
      rcases hS_none_or_eq h₁ with hn₁ | hs₁ <;> rcases hS_none_or_eq h₂ with hn₂ | hs₂
      · obtain ⟨_, hp₁, hφ₁⟩ := (mem_targetSyms_iff hS).mp (hAdded i₁ j₁ k hn₁ h₁)
        obtain ⟨_, hp₂, hφ₂⟩ := (mem_targetSyms_iff hS).mp (hAdded i₂ j₂ k hn₂ h₂)
        apply hne
        rw [← hφ₁, ← hφ₂]
        have : ∀ (q' : Fin h) (hq' : colBundle j₁ = q') (p' : Fin w) (hp' : rowBundle i₁ = p')
            (hm₁ : rowBundle i₁ ∈ Finset.univ \ occBoxes S (colBundle j₁) k)
            (hm₂ : p' ∈ Finset.univ \ occBoxes S q' k),
            (unusedBundleColEquiv hS (colBundle j₁) k ⟨rowBundle i₁, hm₁⟩).1 =
              (unusedBundleColEquiv hS q' k ⟨p', hm₂⟩).1 := by
          rintro _ rfl _ rfl _ _; rfl
        exact this (colBundle j₂) hq (rowBundle i₂) hp hp₁ hp₂
      · obtain ⟨_, hp₁, _⟩ := (mem_targetSyms_iff hS).mp (hAdded i₁ j₁ k hn₁ h₁)
        have hnot : rowBundle i₁ ∉ occBoxes S (colBundle j₁) k := (Finset.mem_sdiff.mp hp₁).2
        exact hnot (Finset.mem_image.mpr
          ⟨(i₂, j₂), mem_symCellsInColBundle_iff.mpr ⟨hq.symm, hs₂⟩, hp.symm⟩)
      · obtain ⟨_, hp₂, _⟩ := (mem_targetSyms_iff hS).mp (hAdded i₂ j₂ k hn₂ h₂)
        have hnot : rowBundle i₂ ∉ occBoxes S (colBundle j₂) k := (Finset.mem_sdiff.mp hp₂).2
        exact hnot (Finset.mem_image.mpr
          ⟨(i₁, j₁), mem_symCellsInColBundle_iff.mpr ⟨hq, hs₁⟩, hp⟩)
      · exact hne ((isPartialSudoku_iff.mp hS).2 i₁ j₁ i₂ j₂ k hbox hs₁ hs₂).2
    exact ⟨hS'_col j₁ i₁ i₂ k h₁ (hj_eq ▸ h₂), hj_eq⟩
  have hS'_row : ∀ i, ((filledColsInRow S' i).card : ℝ) ≤ ε₁ * (h * w : ℕ) := fun i ↦ by
    have heq : filledColsInRow S' i = filledColsInRow (P' (rowBundle i)) (idxOf i) := by
      ext j; simp [mem_filledColsInRow_iff, S']
    rw [heq]
    exact (isEpsDenseLatinRect_iff.mp (hP'_dense (rowBundle i))).1 (idxOf i)
  have hS'_col_card : ∀ p j, ((filledRowsInCol S' j).filter (fun i ↦ rowBundle i = p)).card =
      (filledRowsInCol (P' p) j).card := fun p j ↦ by
    refine Finset.card_bij (fun i hi ↦ (rowsInBundleEquiv h p).symm
        ⟨i, mem_rowsInBundle_iff.mpr (Finset.mem_filter.mp hi).2⟩)
      (fun i hi ↦ mem_filledRowsInCol_iff.mpr <| by
        have hne := mem_filledRowsInCol_iff.mp (Finset.mem_filter.mp hi).1
        rw [← hS'_slice p _ j]
        have hv : (rowsInBundleEquiv h p ((rowsInBundleEquiv h p).symm
            ⟨i, mem_rowsInBundle_iff.mpr (Finset.mem_filter.mp hi).2⟩)).1 = i :=
          congrArg Subtype.val ((rowsInBundleEquiv h p).apply_symm_apply _)
        rwa [hv])
      (fun i₁ h₁ i₂ h₂ heq ↦ by
        have hsub := (rowsInBundleEquiv h p).symm.injective heq
        exact congrArg Subtype.val hsub)
      (fun u hu ↦ ⟨(rowsInBundleEquiv h p u).1,
        Finset.mem_filter.mpr ⟨mem_filledRowsInCol_iff.mpr <| by
          rw [hS'_slice]; exact mem_filledRowsInCol_iff.mp hu,
          mem_rowsInBundle_iff.mp (rowsInBundleEquiv h p u).2⟩,
        (rowsInBundleEquiv h p).symm_apply_apply u⟩)
  have hS'_col_b : ∀ j, ((filledRowsInCol S' j).card : ℝ) ≤ ε₁ * (h * w : ℕ) := fun j ↦ by
    have hcard : (filledRowsInCol S' j).card =
        ∑ p : Fin w, (filledRowsInCol (P' p) j).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (t := (Finset.univ : Finset (Fin w))) (g := rowBundle) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.card_eq_sum_ones, hS'_col_card p j]
    rw [hcard, Nat.cast_sum]
    calc ∑ p : Fin w, ((filledRowsInCol (P' p) j).card : ℝ)
        ≤ ∑ _p : Fin w, ε₁ * (h : ℕ) :=
          Finset.sum_le_sum fun p _ ↦ (isEpsDenseLatinRect_iff.mp (hP'_dense p)).2.1 j
      _ = ε₁ * (h * w : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hS'_box_b : ∀ ℓ, ((filledCellsInBox S' ℓ).card : ℝ) ≤ ε₁ * (h * w : ℕ) := fun ℓ ↦ by
    have hcard : (filledCellsInBox S' ℓ).card =
        ∑ j ∈ colsInBundle w (boxColBundle ℓ), (filledRowsInCol (P' (boxRowBundle ℓ)) j).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (t := colsInBundle w (boxColBundle ℓ)) (g := Prod.snd)
        (fun ij hij ↦ mem_colsInBundle_iff.mpr
          (sudokuBox_eq_iff.mp (mem_filledCellsInBox_iff.mp hij).1).2)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.card_eq_sum_ones, ← hS'_col_card (boxRowBundle ℓ) j]
      refine Finset.card_bij (fun ij _ ↦ ij.1)
        (fun ij hij ↦ by
          have h1 := mem_filledCellsInBox_iff.mp (Finset.mem_filter.mp hij).1
          have h2 : ij.2 = j := (Finset.mem_filter.mp hij).2
          exact Finset.mem_filter.mpr
            ⟨mem_filledRowsInCol_iff.mpr (h2 ▸ h1.2), (sudokuBox_eq_iff.mp h1.1).1⟩)
        (fun ij₁ h₁ ij₂ h₂ heq ↦ Prod.ext heq
          ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
        (fun i hi ↦ ⟨(i, j), Finset.mem_filter.mpr
          ⟨mem_filledCellsInBox_iff.mpr ⟨sudokuBox_eq_iff.mpr
            ⟨(Finset.mem_filter.mp hi).2, mem_colsInBundle_iff.mp hj⟩,
            mem_filledRowsInCol_iff.mp (Finset.mem_filter.mp hi).1⟩, rfl⟩, rfl⟩)
    rw [hcard, Nat.cast_sum]
    calc ∑ j ∈ colsInBundle w (boxColBundle ℓ),
            ((filledRowsInCol (P' (boxRowBundle ℓ)) j).card : ℝ)
        ≤ ∑ _j ∈ colsInBundle w (boxColBundle ℓ), ε₁ * (h : ℕ) :=
          Finset.sum_le_sum fun j _ ↦
            (isEpsDenseLatinRect_iff.mp (hP'_dense (boxRowBundle ℓ))).2.1 j
      _ = ε₁ * (h * w : ℕ) := by
          rw [Finset.sum_const, card_colsInBundle, nsmul_eq_mul]; push_cast; ring
  have hS'_srb : ∀ p k, ((symCellsInRowBundle S' p k).card : ℝ) ≤ ε₁ * (h : ℕ) := fun p k ↦ by
    have hcard : (symCellsInRowBundle S' p k).card =
        (Finset.univ.filter (fun uj : Fin h × Fin (h * w) ↦ P' p uj.1 uj.2 = some k)).card := by
      refine Finset.card_bij (fun ij hij ↦
          ((rowsInBundleEquiv h p).symm
            ⟨ij.1, mem_rowsInBundle_iff.mpr (mem_symCellsInRowBundle_iff.mp hij).1⟩, ij.2))
        (fun ij hij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hS'_slice p _ ij.2]
          have hv : (rowsInBundleEquiv h p ((rowsInBundleEquiv h p).symm
              ⟨ij.1, mem_rowsInBundle_iff.mpr (mem_symCellsInRowBundle_iff.mp hij).1⟩)).1 =
              ij.1 := congrArg Subtype.val ((rowsInBundleEquiv h p).apply_symm_apply _)
          rw [hv]; exact (mem_symCellsInRowBundle_iff.mp hij).2⟩)
        (fun ij₁ h₁ ij₂ h₂ heq ↦ by
          rcases Prod.mk.inj heq with ⟨hu, hj⟩
          exact Prod.ext (congrArg Subtype.val ((rowsInBundleEquiv h p).symm.injective hu)) hj)
        (fun uj huj ↦ ⟨((rowsInBundleEquiv h p uj.1).1, uj.2),
          mem_symCellsInRowBundle_iff.mpr
            ⟨mem_rowsInBundle_iff.mp (rowsInBundleEquiv h p uj.1).2,
              by rw [hS'_slice]; exact (Finset.mem_filter.mp huj).2⟩,
          Prod.ext ((rowsInBundleEquiv h p).symm_apply_apply uj.1) rfl⟩)
    rw [hcard]
    exact (isEpsDenseLatinRect_iff.mp (hP'_dense p)).2.2 k
  have hS'_sym : ∀ k, (symFilledCount S' k : ℝ) ≤ ε₁ * (h * w : ℕ) := fun k ↦ by
    have hcard : symFilledCount S' k = ∑ p : Fin w, (symCellsInRowBundle S' p k).card := by
      rw [symFilledCount_def, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (t := (Finset.univ : Finset (Fin w))) (g := fun ij ↦ rowBundle ij.1)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.card_eq_sum_ones]
      congr 1; ext ij; simp [mem_symCellsInRowBundle_iff, and_comm]
    rw [hcard, Nat.cast_sum]
    calc ∑ p : Fin w, ((symCellsInRowBundle S' p k).card : ℝ)
        ≤ ∑ _p : Fin w, ε₁ * (h : ℕ) := Finset.sum_le_sum fun p _ ↦ hS'_srb p k
      _ = ε₁ * (h * w : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hS'_closed : IsColBundleClosed S' := by
    intro q k hne
    obtain ⟨⟨i₀, j₀⟩, h₀⟩ := hne
    rcases mem_symCellsInColBundle_iff.mp h₀ with ⟨hq₀, hk₀⟩
    have hocc_ne : (occBoxes S q k).Nonempty := by
      rcases hS_none_or_eq hk₀ with hn₀ | hs₀
      · have hmem := hAdded i₀ j₀ k hn₀ hk₀
        rw [mem_targetSyms_iff, hq₀] at hmem
        exact hmem.1
      · exact ⟨rowBundle i₀, Finset.mem_image.mpr
          ⟨(i₀, j₀), mem_symCellsInColBundle_iff.mpr ⟨hq₀, hs₀⟩, rfl⟩⟩
    have hbox_all : ∀ p : Fin w,
        ∃ ij ∈ symCellsInColBundle S' q k, rowBundle ij.1 = p := by
      intro p
      by_cases hp : p ∈ occBoxes S q k
      · rcases Finset.mem_image.mp hp with ⟨ij, hij, hijp⟩
        rcases mem_symCellsInColBundle_iff.mp hij with ⟨hijq, hSijk⟩
        exact ⟨ij, mem_symCellsInColBundle_iff.mpr
          ⟨hijq, partialRefines_iff.mp hRef ij.1 ij.2 k hSijk⟩, hijp⟩
      · have hp' : p ∈ Finset.univ \ occBoxes S q k :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
        let j : Fin (h * w) := (unusedBundleColEquiv hS q k ⟨p, hp'⟩).1
        have hjq : colBundle j = q := mem_colsInBundle_iff.mp
          (Finset.mem_sdiff.mp (unusedBundleColEquiv hS q k ⟨p, hp'⟩).2).1
        have hkt : k ∈ targetSyms hS p j := by
          rw [mem_targetSyms_iff, hjq]
          exact ⟨hocc_ne, hp', rfl⟩
        obtain ⟨u, hu⟩ := hP'_cov p j k hkt
        exact ⟨((rowsInBundleEquiv h p u).1, j),
          mem_symCellsInColBundle_iff.mpr ⟨hjq, by rw [hS'_slice]; exact hu⟩,
          mem_rowsInBundle_iff.mp (rowsInBundleEquiv h p u).2⟩
    refine ⟨fun j hjq ↦ ?_, fun ℓ hℓq ↦ ?_⟩
    · let C' := (symCellsInColBundle S' q k).image Prod.snd
      have hC'sub : C' ⊆ colsInBundle w q := by
        intro j' hj'
        rcases Finset.mem_image.mp hj' with ⟨ij, hij, rfl⟩
        exact mem_colsInBundle_iff.mpr (mem_symCellsInColBundle_iff.mp hij).1
      have hC'card_eq : C'.card = (symCellsInColBundle S' q k).card :=
        Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
          (hS'_col p₁.2 p₁.1 p₂.1 k
            (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp₁)).2
            (heq ▸ (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp hp₂)).2)) heq
      have hw_le : (colsInBundle w q).card ≤ C'.card := by
        calc (colsInBundle w q).card
            = (Finset.univ : Finset (Fin w)).card := by simp
          _ ≤ (symCellsInColBundle S' q k).card := by
              refine Finset.card_le_card_of_injOn (fun p ↦ (hbox_all p).choose)
                (fun p _ ↦ Finset.mem_coe.mpr (hbox_all p).choose_spec.1)
                fun p₁ _ p₂ _ heq ↦ ?_
              have h1 := (hbox_all p₁).choose_spec.2
              have h2 := (hbox_all p₂).choose_spec.2
              dsimp only at heq
              rw [← h1, heq, h2]
          _ = C'.card := hC'card_eq.symm
      have hC'eq : C' = colsInBundle w q := Finset.eq_of_subset_of_card_le hC'sub hw_le
      have hjC' : j ∈ C' := hC'eq ▸ mem_colsInBundle_iff.mpr hjq
      rcases Finset.mem_image.mp hjC' with ⟨⟨i, j'⟩, hij', hjj'⟩
      exact ⟨i, hjj' ▸ (mem_symCellsInColBundle_iff.mp hij').2⟩
    · obtain ⟨ij, hij, hijp⟩ := hbox_all (boxRowBundle ℓ)
      rcases mem_symCellsInColBundle_iff.mp hij with ⟨hijq, hSijk⟩
      exact ⟨ij, mem_boxCells_iff.mpr (sudokuBox_eq_iff.mpr ⟨hijp, hijq.trans hℓq.symm⟩), hSijk⟩
  exact ⟨S', hRef, hS'_sud, hS'_row, hS'_col_b, hS'_box_b, hS'_sym, hS'_srb, hS'_closed⟩

/-! ### Section 4: Proposition 6.3 (`exists_eps_thinBox_fractionalCompletion`) -/

/-- Thin-box fractional Sudoku completion threshold: for every fixed box width `w ≥ 2`, there
exists `ε > 0` and a threshold `H` (in fact `H = 2` with `ε = 1 / (1500 * w^2)`) such that every
partial Sudoku of type `(h, w)` with `h ≥ H` in which every row, column, symbol, and box is used
at most `ε * (h * w)` times admits a fractional Sudoku completion. -/
theorem exists_eps_thinBox_fractionalCompletion {w : ℕ} (hw : 2 ≤ w) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∀ S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)),
        IsPartialSudoku S →
        (∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε * (h * w : ℕ)) →
        (∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ)) →
        (∀ k, (symFilledCount S k : ℝ) ≤ ε * (h * w : ℕ)) →
        (∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ ε * (h * w : ℕ)) →
        HasFractionalSudokuCompletion S := by
  have hwr : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (w : ℝ) ≠ 0 := by linarith
  let ε : ℝ := 1 / (1500 * (w : ℝ) ^ 2)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε0, 2, fun h hh S hS hrow hcol hsym _hbox ↦ ?_⟩
  have hε_hi : 2 * (w : ℝ) ^ 2 * ε < 1 / 6 := by
    have hval : 2 * (w : ℝ) ^ 2 * ε = 1 / 750 := by dsimp [ε]; field_simp [hw0]; ring
    linarith
  obtain ⟨S', hRef, hS'_sud, hS'_row, hS'_col, hS'_box, hS'_sym, hS'_srb, hS'_closed⟩ :=
    exists_colBundleClosed_extension hh hw hε0 hε_hi hS hrow hcol hsym
  let ε₁ : ℝ := 3 * (2 * (w : ℝ) ^ 2 * ε + (w : ℝ) * ε)
  have hε₁0 : 0 ≤ ε₁ := by dsimp [ε₁]; positivity
  have hε₁_le : ε₁ ≤ 3 / 500 := by
    have h2 : 2 * (w : ℝ) ^ 2 * ε = 1 / 750 := by dsimp [ε]; field_simp [hw0]; ring
    have h1 : (w : ℝ) * ε ≤ (w : ℝ) ^ 2 * ε := by nlinarith
    have h1' : (w : ℝ) ^ 2 * ε = 1 / 1500 := by dsimp [ε]; field_simp [hw0]
    dsimp [ε₁]
    linarith
  exact hasFractionalSudokuCompletion_of_partialRefines hRef
    (hasFractionalSudokuCompletion_of_colBundleClosed_sparse hh hw hε₁0 hε₁_le hS'_sud
      hS'_row hS'_col hS'_box hS'_sym hS'_srb hS'_closed)

end Papers.arxiv_2310_15279
