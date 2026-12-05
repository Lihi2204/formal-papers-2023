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
public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Polyomino Cages and Pentadoku Nullities (Section 7)

Formalizes the generalized polyomino / cage Sudoku carriers and the Section 7 examples of Dukes
and Nimegeers (`arXiv:2310.15279v3`) under standard Lean axioms:

1. **Generalized polyomino / cage Sudoku definitions** (`boxCells'`, `IsValidBoxPartition`,
   `IsFourConnected`, `IsAlphaApproxBoxes`, `IsPolyominoSudoku`,
   `IsPartialPolyominoSudoku`, `IsFractionalPolyominoSudokuCompletion`,
   `HasFractionalPolyominoSudokuCompletion`, `IsAdaptedEpsDensePolyominoSudoku`,
   `polyominoTileEdges`, `polyominoTileIncidenceMatrix`, `polyominoNormalMatrix`,
   `polyominoResidualEdgeFinset`, `polyominoAvailTiles`, `polyominoResidualNormalMatrix`, and
   `polyominoBorderedNormalMatrix`).
2. **Figures 8a and 8b (`fig:pentadoku`, `fig:overlayed-cages`)**:
   - `pentadokuBox8a` and `pentadokuGrid8a`: valid 4-connected pentomino partition, completed
     Pentadoku puzzle, and `finrank_ker_pentadokuNormalMatrix_8a` (`nullity = 23`).
   - `pentadokuBoxITile`: distinct-pentomino tiling containing an `I`-pentomino, with
     `finrank_ker_pentadokuNormalMatrix_ITile` (`nullity = 27`).
   - `overlayedCagesGrid6`: simultaneous `2 × 3` and `3 × 2` Sudoku
     (`isSudoku_2x3_overlayedCagesGrid6`, `isSudoku_3x2_overlayedCagesGrid6`).

## Source correspondence

- `\label{sec:vars}` (`linear-sudoku-arxiv3.tex`,
  lines 1700--1722): generalized polyomino cages, `α`-approximate partitions, `M'`, and
  bordered system `\label{eq:M-wiggle}` (`linear-sudoku-arxiv3.tex`, lines 1434--1450).
- `\label{fig:pentadoku}` (`linear-sudoku-arxiv3.tex`, lines 1743--1792, 1860--1861):
  `pentadokuBox8a`, `pentadokuGrid8a`, `finrank_ker_pentadokuNormalMatrix_8a`,
  `pentadokuBoxITile`, `finrank_ker_pentadokuNormalMatrix_ITile`.
- `\label{fig:overlayed-cages}` (`linear-sudoku-arxiv3.tex`, lines 1794--1858, 1862):
  `overlayedCagesGrid6`, `isSudoku_2x3_overlayedCagesGrid6`, `isSudoku_3x2_overlayedCagesGrid6`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Section 1: Generalized polyomino / cage Sudoku definitions -/

section PolyominoDefs

/-- Finite set of cells `(i, j)` assigned to cage `ℓ` by `box'`. -/
def boxCells' {n : ℕ} (box' : Fin n → Fin n → Fin n) (ℓ : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ box' p.1 p.2 = ℓ)
lemma boxCells'_def {n : ℕ} (box' : Fin n → Fin n → Fin n) (ℓ : Fin n) :
    boxCells' box' ℓ = Finset.univ.filter (fun p ↦ box' p.1 p.2 = ℓ) := by rfl
@[simp, grind =] lemma mem_boxCells'_iff {n : ℕ} {box' : Fin n → Fin n → Fin n} {ℓ : Fin n}
    {p : Fin n × Fin n} : p ∈ boxCells' box' ℓ ↔ box' p.1 p.2 = ℓ := by simp [boxCells'_def]
@[simp] lemma boxCells'_sudokuBox {h w : ℕ} (ℓ : Fin (h * w)) :
    boxCells' (sudokuBox (h := h) (w := w)) ℓ = boxCells ℓ := by ext p; simp

/-- `box'` is a valid `n`-to-`1` cage partition when every cage contains exactly `n` cells. -/
def IsValidBoxPartition {n : ℕ} (box' : Fin n → Fin n → Fin n) : Prop :=
  ∀ ℓ, (boxCells' box' ℓ).card = n
@[grind =] lemma isValidBoxPartition_iff {n : ℕ} {box' : Fin n → Fin n → Fin n} :
    IsValidBoxPartition box' ↔ ∀ ℓ, (boxCells' box' ℓ).card = n := by rfl

/-- Standard rectangular boxes `sudokuBox` form a valid `(h * w)`-to-`1` cage partition. -/
theorem isValidBoxPartition_sudokuBox (h w : ℕ) :
    IsValidBoxPartition (sudokuBox (h := h) (w := w)) := fun ℓ ↦ by
  rw [boxCells'_sudokuBox, card_boxCells]

/-- A set of cells `C` is 4-connected when its induced subgraph in
`Combinatorics.Grid.rectGridGraph n n` is connected. -/
def IsFourConnected {n : ℕ} (C : Finset (Fin n × Fin n)) : Prop :=
  ((Combinatorics.Grid.rectGridGraph n n).induce (C : Set (Fin n × Fin n))).Connected
@[grind =] lemma isFourConnected_iff {n : ℕ} {C : Finset (Fin n × Fin n)} :
    IsFourConnected C ↔
      ((Combinatorics.Grid.rectGridGraph n n).induce (C : Set (Fin n × Fin n))).Connected := by
  rfl

/-- A cell set `C` is 4-connected if every cell in `C` reaches a fixed root `r ∈ C`. -/
theorem isFourConnected_of_reachable {n : ℕ} {C : Finset (Fin n × Fin n)}
    (r : Fin n × Fin n) (hr : r ∈ C)
    (hreach : ∀ p, (hp : p ∈ C) →
      ((Combinatorics.Grid.rectGridGraph n n).induce
        (C : Set (Fin n × Fin n))).Reachable ⟨p, hp⟩ ⟨r, hr⟩) :
    IsFourConnected C := by
  have : Nonempty (C : Set (Fin n × Fin n)) := ⟨⟨r, hr⟩⟩
  exact ⟨fun u v ↦ (hreach u.1 u.2).trans (hreach v.1 v.2).symm⟩

/-- `box'` has `α`-approximate type `(h, w)` when for each box `ℓ`, the symmetric difference
between `box⁻¹(ℓ)` and `(box')⁻¹(ℓ)` is covered by at most `α h` rows and `α w` columns. -/
def IsAlphaApproxBoxes {h w : ℕ} (α : ℝ)
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) : Prop :=
  IsValidBoxPartition box' ∧
    ∀ ℓ, ∃ R C : Finset (Fin (h * w)),
      (R.card : ℝ) ≤ α * h ∧ (C.card : ℝ) ≤ α * w ∧
        ∀ i j, (sudokuBox i j = ℓ ↔ box' i j = ℓ) ∨ i ∈ R ∨ j ∈ C
@[grind =] lemma isAlphaApproxBoxes_iff {h w : ℕ} {α : ℝ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} :
    IsAlphaApproxBoxes α box' ↔
      IsValidBoxPartition box' ∧
        ∀ ℓ, ∃ R C : Finset (Fin (h * w)),
          (R.card : ℝ) ≤ α * h ∧ (C.card : ℝ) ≤ α * w ∧
            ∀ i j, (sudokuBox i j = ℓ ↔ box' i j = ℓ) ∨ i ∈ R ∨ j ∈ C := by rfl

/-- A completed polyomino Sudoku with cage partition `box'`. -/
def IsPolyominoSudoku {n : ℕ} (box' : Fin n → Fin n → Fin n)
    (L : Fin n → Fin n → Fin n) : Prop :=
  IsLatinSquare L ∧ ∀ ℓ s : Fin n, ∃ p ∈ boxCells' box' ℓ, L p.1 p.2 = s
@[grind =] lemma isPolyominoSudoku_iff {n : ℕ} {box' : Fin n → Fin n → Fin n}
    {L : Fin n → Fin n → Fin n} :
    IsPolyominoSudoku box' L ↔
      IsLatinSquare L ∧ ∀ ℓ s : Fin n, ∃ p ∈ boxCells' box' ℓ, L p.1 p.2 = s := by rfl

/-- A partial polyomino Sudoku with cage partition `box'`. -/
def IsPartialPolyominoSudoku {n : ℕ} (box' : Fin n → Fin n → Fin n)
    (S : Fin n → Fin n → Option (Fin n)) : Prop :=
  IsPartialLatinSquare S ∧
    ∀ i₁ j₁ i₂ j₂ s : Fin n,
      box' i₁ j₁ = box' i₂ j₂ → S i₁ j₁ = some s → S i₂ j₂ = some s → i₁ = i₂ ∧ j₁ = j₂
@[grind =] lemma isPartialPolyominoSudoku_iff {n : ℕ} {box' : Fin n → Fin n → Fin n}
    {S : Fin n → Fin n → Option (Fin n)} :
    IsPartialPolyominoSudoku box' S ↔
      IsPartialLatinSquare S ∧
        ∀ i₁ j₁ i₂ j₂ s : Fin n,
          box' i₁ j₁ = box' i₂ j₂ →
          S i₁ j₁ = some s → S i₂ j₂ = some s → i₁ = i₂ ∧ j₁ = j₂ := by rfl

/-- A fractional completion of a partial polyomino Sudoku `S` with cage partition `box'`. -/
def IsFractionalPolyominoSudokuCompletion {n : ℕ} (box' : Fin n → Fin n → Fin n)
    (S : Fin n → Fin n → Option (Fin n)) (f : Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j k, 0 ≤ f i j k ∧ f i j k ≤ 1) ∧ (∀ i j k, S i j = some k → f i j k = 1) ∧
  (∀ j k, ∑ i, f i j k = 1) ∧ (∀ i k, ∑ j, f i j k = 1) ∧ (∀ i j, ∑ k, f i j k = 1) ∧
  (∀ ℓ k, ∑ p ∈ boxCells' box' ℓ, f p.1 p.2 k = 1)
@[grind =] lemma isFractionalPolyominoSudokuCompletion_iff {n : ℕ}
    {box' : Fin n → Fin n → Fin n} {S : Fin n → Fin n → Option (Fin n)}
    {f : Fin n → Fin n → Fin n → ℝ} :
    IsFractionalPolyominoSudokuCompletion box' S f ↔
      (∀ i j k, 0 ≤ f i j k ∧ f i j k ≤ 1) ∧ (∀ i j k, S i j = some k → f i j k = 1) ∧
      (∀ j k, ∑ i, f i j k = 1) ∧ (∀ i k, ∑ j, f i j k = 1) ∧ (∀ i j, ∑ k, f i j k = 1) ∧
      (∀ ℓ k, ∑ p ∈ boxCells' box' ℓ, f p.1 p.2 k = 1) := by rfl

/-- Existence of a fractional completion for a partial polyomino Sudoku `S`. -/
def HasFractionalPolyominoSudokuCompletion {n : ℕ} (box' : Fin n → Fin n → Fin n)
    (S : Fin n → Fin n → Option (Fin n)) : Prop :=
  ∃ f, IsFractionalPolyominoSudokuCompletion box' S f
@[grind =] lemma hasFractionalPolyominoSudokuCompletion_iff {n : ℕ}
    {box' : Fin n → Fin n → Fin n} {S : Fin n → Fin n → Option (Fin n)} :
    HasFractionalPolyominoSudokuCompletion box' S ↔
      ∃ f, IsFractionalPolyominoSudokuCompletion box' S f := by rfl

/-- Filled cells of `S` belonging to cage `ℓ` of `box'`. -/
def filledCellsInBox' {n : ℕ} (box' : Fin n → Fin n → Fin n)
    (S : Fin n → Fin n → Option (Fin n)) (ℓ : Fin n) : Finset (Fin n × Fin n) :=
  (boxCells' box' ℓ).filter (fun p ↦ (S p.1 p.2).isSome)
lemma filledCellsInBox'_def {n : ℕ} (box' : Fin n → Fin n → Fin n)
    (S : Fin n → Fin n → Option (Fin n)) (ℓ : Fin n) :
    filledCellsInBox' box' S ℓ = (boxCells' box' ℓ).filter (fun p ↦ (S p.1 p.2).isSome) := by rfl
@[grind =] lemma mem_filledCellsInBox'_iff {n : ℕ} {box' : Fin n → Fin n → Fin n}
    {S : Fin n → Fin n → Option (Fin n)} {ℓ : Fin n} {p : Fin n × Fin n} :
    p ∈ filledCellsInBox' box' S ℓ ↔ box' p.1 p.2 = ℓ ∧ S p.1 p.2 ≠ none := by
  simp [filledCellsInBox'_def, Option.isSome_iff_ne_none]

/-- Cells in the union of cages whose box-row-bundle is `p` where symbol `k` occurs in `S`. -/
def symCellsInCageRowBundle {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (p : Fin w) (k : Fin (h * w)) :
    Finset (Fin (h * w) × Fin (h * w)) :=
  Finset.univ.filter (fun ij ↦ boxRowBundle (box' ij.1 ij.2) = p ∧ S ij.1 ij.2 = some k)
lemma symCellsInCageRowBundle_def {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (p : Fin w) (k : Fin (h * w)) :
    symCellsInCageRowBundle box' S p k =
      Finset.univ.filter
        (fun ij ↦ boxRowBundle (box' ij.1 ij.2) = p ∧ S ij.1 ij.2 = some k) := by rfl
@[grind =] lemma mem_symCellsInCageRowBundle_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {p : Fin w} {k : Fin (h * w)} {ij : Fin (h * w) × Fin (h * w)} :
    ij ∈ symCellsInCageRowBundle box' S p k ↔
      boxRowBundle (box' ij.1 ij.2) = p ∧ S ij.1 ij.2 = some k := by
  simp [symCellsInCageRowBundle_def]

/-- Cells in the union of cages whose box-column-bundle is `q` where symbol `k` occurs in `S`. -/
def symCellsInCageColBundle {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (q : Fin h) (k : Fin (h * w)) :
    Finset (Fin (h * w) × Fin (h * w)) :=
  Finset.univ.filter (fun ij ↦ boxColBundle (box' ij.1 ij.2) = q ∧ S ij.1 ij.2 = some k)
lemma symCellsInCageColBundle_def {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (q : Fin h) (k : Fin (h * w)) :
    symCellsInCageColBundle box' S q k =
      Finset.univ.filter
        (fun ij ↦ boxColBundle (box' ij.1 ij.2) = q ∧ S ij.1 ij.2 = some k) := by rfl
@[grind =] lemma mem_symCellsInCageColBundle_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {q : Fin h} {k : Fin (h * w)} {ij : Fin (h * w) × Fin (h * w)} :
    ij ∈ symCellsInCageColBundle box' S q k ↔
      boxColBundle (box' ij.1 ij.2) = q ∧ S ij.1 ij.2 = some k := by
  simp [symCellsInCageColBundle_def]

/-- Adapted `ε`-density for a partial polyomino Sudoku `S`, enforcing the `ε`-density bounds on
every row, column, cage, rectangular row/column bundle, and cage row/column bundle union. -/
def IsAdaptedEpsDensePolyominoSudoku {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (ε : ℝ)
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  (∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
  (∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
  (∀ ℓ, ((filledCellsInBox' box' S ℓ).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
  (∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ ε * (h : ℕ)) ∧
  (∀ q k, ((symCellsInColBundle S q k).card : ℝ) ≤ ε * (w : ℕ)) ∧
  (∀ p k, ((symCellsInCageRowBundle box' S p k).card : ℝ) ≤ ε * (h : ℕ)) ∧
  (∀ q k, ((symCellsInCageColBundle box' S q k).card : ℝ) ≤ ε * (w : ℕ))
@[grind =] lemma isAdaptedEpsDensePolyominoSudoku_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} {ε : ℝ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    IsAdaptedEpsDensePolyominoSudoku box' ε S ↔
      (∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ ℓ, ((filledCellsInBox' box' S ℓ).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ ε * (h : ℕ)) ∧
      (∀ q k, ((symCellsInColBundle S q k).card : ℝ) ≤ ε * (w : ℕ)) ∧
      (∀ p k, ((symCellsInCageRowBundle box' S p k).card : ℝ) ≤ ε * (h : ℕ)) ∧
      (∀ q k, ((symCellsInCageColBundle box' S q k).card : ℝ) ≤ ε * (w : ℕ)) := by rfl

/-- The four edges of a tile `t = (i, j, k)` under cage partition `box'`. -/
def polyominoTileEdges {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (t : SudokuTile h w) : Finset (SudokuEdge h w) :=
  {.rc t.1 t.2.1, .rs t.1 t.2.2, .cs t.2.1 t.2.2, .bs (box' t.1 t.2.1) t.2.2}
lemma polyominoTileEdges_def {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (t : SudokuTile h w) :
    polyominoTileEdges box' t =
      {.rc t.1 t.2.1, .rs t.1 t.2.2, .cs t.2.1 t.2.2, .bs (box' t.1 t.2.1) t.2.2} := by rfl
@[simp, grind =] lemma mem_polyominoTileEdges_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} {t : SudokuTile h w} {e : SudokuEdge h w} :
    e ∈ polyominoTileEdges box' t ↔
      e = .rc t.1 t.2.1 ∨ e = .rs t.1 t.2.2 ∨ e = .cs t.2.1 t.2.2 ∨
        e = .bs (box' t.1 t.2.1) t.2.2 := by simp [polyominoTileEdges_def]
@[simp] lemma polyominoTileEdges_sudokuBox {h w : ℕ} (t : SudokuTile h w) :
    polyominoTileEdges (sudokuBox (h := h) (w := w)) t = tileEdges t := by ext e; simp

/-- Edge-versus-tile `{0, 1}` incidence matrix `W'` for cage partition `box'`. -/
def polyominoTileIncidenceMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    Matrix (SudokuEdge h w) (SudokuTile h w) ℝ :=
  Matrix.of fun e t ↦ if e ∈ polyominoTileEdges box' t then 1 else 0
lemma polyominoTileIncidenceMatrix_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    polyominoTileIncidenceMatrix box' =
      Matrix.of fun e t ↦ if e ∈ polyominoTileEdges box' t then 1 else 0 := by rfl
@[grind =] lemma polyominoTileIncidenceMatrix_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (e : SudokuEdge h w) (t : SudokuTile h w) :
    polyominoTileIncidenceMatrix box' e t =
      if e ∈ polyominoTileEdges box' t then 1 else 0 := by rfl

/-- Normal coefficient matrix `M' = W' W'ᵀ` for cage partition `box'`. -/
def polyominoNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  polyominoTileIncidenceMatrix box' * (polyominoTileIncidenceMatrix box')ᵀ
lemma polyominoNormalMatrix_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    polyominoNormalMatrix box' =
      polyominoTileIncidenceMatrix box' * (polyominoTileIncidenceMatrix box')ᵀ := by rfl

/-- Symmetry of the polyomino normal matrix `M'ᵀ = M'`. -/
@[simp] theorem transpose_polyominoNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    (polyominoNormalMatrix box')ᵀ = polyominoNormalMatrix box' := by
  rw [polyominoNormalMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Entry `(e, f)` of `polyominoNormalMatrix box'` counts tiles containing both `e` and `f`. -/
theorem polyominoNormalMatrix_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (e f : SudokuEdge h w) :
    polyominoNormalMatrix box' e f =
      (((Finset.univ : Finset (SudokuTile h w)).filter
        (fun t ↦ e ∈ polyominoTileEdges box' t ∧ f ∈ polyominoTileEdges box' t)).card : ℝ) := by
  rw [polyominoNormalMatrix_def, Matrix.mul_apply, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases he : e ∈ polyominoTileEdges box' t <;> by_cases hf : f ∈ polyominoTileEdges box' t <;>
    simp [polyominoTileIncidenceMatrix_apply, he, hf]

/-- On `sudokuBox`, `polyominoNormalMatrix` agrees with `normalMatrix h w`. -/
@[simp] theorem polyominoNormalMatrix_sudokuBox (h w : ℕ) :
    polyominoNormalMatrix (sudokuBox (h := h) (w := w)) = normalMatrix h w := by
  ext e f; simp [polyominoNormalMatrix_apply, normalMatrix_apply]

/-- Coordinate formula for `(W'ᵀ *ᵥ v) t` as the sum of `v` over the four edges of `t`. -/
theorem transpose_polyominoTileIncidenceMatrix_mulVec_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (v : SudokuEdge h w → ℝ) (t : SudokuTile h w) :
    ((polyominoTileIncidenceMatrix box')ᵀ *ᵥ v) t =
      v (.rc t.1 t.2.1) + v (.rs t.1 t.2.2) + v (.cs t.2.1 t.2.2) +
        v (.bs (box' t.1 t.2.1) t.2.2) := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : (∑ e ∈ polyominoTileEdges box' t, v e) =
      ∑ e ∈ polyominoTileEdges box' t, (polyominoTileIncidenceMatrix box')ᵀ t e * v e :=
    Finset.sum_congr rfl fun e he ↦ by
      simp [Matrix.transpose_apply, polyominoTileIncidenceMatrix_apply, he]
  have h2 : (∑ e ∈ polyominoTileEdges box' t, (polyominoTileIncidenceMatrix box')ᵀ t e * v e) =
      ∑ e : SudokuEdge h w, (polyominoTileIncidenceMatrix box')ᵀ t e * v e :=
    Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ by
      simp [Matrix.transpose_apply, polyominoTileIncidenceMatrix_apply, he]
  rw [← h2, ← h1, polyominoTileEdges_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]; ring

/-- Kernel equality `ker(M') = ker(W'ᵀ)`. -/
theorem polyominoNormalMatrix_mulVec_eq_zero_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} {v : SudokuEdge h w → ℝ} :
    polyominoNormalMatrix box' *ᵥ v = 0 ↔ (polyominoTileIncidenceMatrix box')ᵀ *ᵥ v = 0 := by
  have hker := SetLike.ext_iff.mp
    (Matrix.ker_mulVecLin_transpose_mul_self (polyominoTileIncidenceMatrix box')ᵀ) v
  rw [Matrix.transpose_transpose, ← polyominoNormalMatrix_def] at hker
  simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker

/-- Residual edge predicate for a partial polyomino Sudoku `S` under cage partition `box'`. -/
@[expose]
def polyominoIsResidualEdge {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : SudokuEdge h w → Prop
  | .rc i j => S i j = none
  | .rs i k => ∀ j, S i j ≠ some k
  | .cs j k => ∀ i, S i j ≠ some k
  | .bs ℓ k => ∀ p ∈ boxCells' box' ℓ, S p.1 p.2 ≠ some k

/-- Decidability of `polyominoIsResidualEdge box' S`. -/
instance instDecidablePredPolyominoIsResidualEdge {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    DecidablePred (polyominoIsResidualEdge box' S) := fun e ↦ by
  cases e <;> unfold polyominoIsResidualEdge <;> infer_instance

@[simp, grind =] lemma polyominoIsResidualEdge_rc {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (i j : Fin (h * w)) :
    polyominoIsResidualEdge box' S (.rc i j) ↔ S i j = none := by rfl
@[grind =] lemma polyominoIsResidualEdge_rs {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (i k : Fin (h * w)) :
    polyominoIsResidualEdge box' S (.rs i k) ↔ ∀ j, S i j ≠ some k := by rfl
@[grind =] lemma polyominoIsResidualEdge_cs {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (j k : Fin (h * w)) :
    polyominoIsResidualEdge box' S (.cs j k) ↔ ∀ i, S i j ≠ some k := by rfl
@[grind =] lemma polyominoIsResidualEdge_bs {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (ℓ k : Fin (h * w)) :
    polyominoIsResidualEdge box' S (.bs ℓ k) ↔
      ∀ p ∈ boxCells' box' ℓ, S p.1 p.2 ≠ some k := by rfl

/-- Finite set of residual edges for a partial polyomino Sudoku `S`. -/
def polyominoResidualEdgeFinset {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Finset (SudokuEdge h w) :=
  Finset.univ.filter (polyominoIsResidualEdge box' S)
lemma polyominoResidualEdgeFinset_def {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoResidualEdgeFinset box' S =
      Finset.univ.filter (polyominoIsResidualEdge box' S) := by rfl
@[simp, grind =] lemma mem_polyominoResidualEdgeFinset_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {e : SudokuEdge h w} :
    e ∈ polyominoResidualEdgeFinset box' S ↔ polyominoIsResidualEdge box' S e := by
  simp [polyominoResidualEdgeFinset_def]

/-- Available tiles for a partial polyomino Sudoku `S` under cage partition `box'`. -/
def polyominoAvailTiles {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Finset (SudokuTile h w) :=
  Finset.univ.filter (fun t ↦ polyominoTileEdges box' t ⊆ polyominoResidualEdgeFinset box' S)
lemma polyominoAvailTiles_def {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoAvailTiles box' S =
      Finset.univ.filter
        (fun t ↦ polyominoTileEdges box' t ⊆ polyominoResidualEdgeFinset box' S) := by rfl
@[simp, grind =] lemma mem_polyominoAvailTiles_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {t : SudokuTile h w} :
    t ∈ polyominoAvailTiles box' S ↔
      polyominoTileEdges box' t ⊆ polyominoResidualEdgeFinset box' S := by
  simp [polyominoAvailTiles_def]

/-- Residual incidence matrix `W_S` for a partial polyomino Sudoku `S`. -/
def polyominoResidualIncidenceMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (polyominoResidualEdgeFinset box' S) (polyominoAvailTiles box' S) ℝ :=
  Matrix.of fun e t ↦ if e.1 ∈ polyominoTileEdges box' t.1 then 1 else 0
lemma polyominoResidualIncidenceMatrix_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoResidualIncidenceMatrix box' S =
      Matrix.of fun e t ↦ if e.1 ∈ polyominoTileEdges box' t.1 then 1 else 0 := by rfl
@[grind =] lemma polyominoResidualIncidenceMatrix_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e : polyominoResidualEdgeFinset box' S) (t : polyominoAvailTiles box' S) :
    polyominoResidualIncidenceMatrix box' S e t =
      if e.1 ∈ polyominoTileEdges box' t.1 then 1 else 0 := by rfl

/-- Residual normal matrix `M_S = W_S W_Sᵀ` for a partial polyomino Sudoku `S`. -/
def polyominoResidualNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (polyominoResidualEdgeFinset box' S) (polyominoResidualEdgeFinset box' S) ℝ :=
  polyominoResidualIncidenceMatrix box' S * (polyominoResidualIncidenceMatrix box' S)ᵀ
lemma polyominoResidualNormalMatrix_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoResidualNormalMatrix box' S =
      polyominoResidualIncidenceMatrix box' S *
        (polyominoResidualIncidenceMatrix box' S)ᵀ := by rfl

/-- Entry `(e, f)` of `polyominoResidualNormalMatrix box' S` counts the available tiles containing
both `e.1` and `f.1`. -/
theorem polyominoResidualNormalMatrix_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e f : polyominoResidualEdgeFinset box' S) :
    polyominoResidualNormalMatrix box' S e f =
      (((polyominoAvailTiles box' S).filter
        (fun t ↦ e.1 ∈ polyominoTileEdges box' t ∧ f.1 ∈ polyominoTileEdges box' t)).card :
        ℝ) := by
  rw [polyominoResidualNormalMatrix_def, Matrix.mul_apply, Finset.card_filter]; push_cast
  rw [← Finset.sum_coe_sort (polyominoAvailTiles box' S)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases he : e.1 ∈ polyominoTileEdges box' t <;>
    by_cases hf : f.1 ∈ polyominoTileEdges box' t <;>
    simp [polyominoResidualIncidenceMatrix_apply, he, hf]

/-- Bordered normal matrix `M̃` constructed from `M_S` and `M` as in `\eqref{eq:M-wiggle}`. -/
def polyominoBorderedNormalMatrix {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.of fun e f ↦
    if he : e ∈ polyominoResidualEdgeFinset box' S then
      if hf : f ∈ polyominoResidualEdgeFinset box' S then
        polyominoResidualNormalMatrix box' S ⟨e, he⟩ ⟨f, hf⟩
      else 0
    else normalMatrix h w e f
lemma polyominoBorderedNormalMatrix_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoBorderedNormalMatrix box' S =
      Matrix.of fun e f ↦
        if he : e ∈ polyominoResidualEdgeFinset box' S then
          if hf : f ∈ polyominoResidualEdgeFinset box' S then
            polyominoResidualNormalMatrix box' S ⟨e, he⟩ ⟨f, hf⟩
          else 0
        else normalMatrix h w e f := by rfl

/-- On the empty partial puzzle, `polyominoBorderedNormalMatrix` equals `polyominoNormalMatrix`. -/
@[simp] theorem polyominoBorderedNormalMatrix_empty {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    polyominoBorderedNormalMatrix box' (fun _ _ ↦ none) = polyominoNormalMatrix box' := by
  have hres : ∀ e : SudokuEdge h w, e ∈ polyominoResidualEdgeFinset box' (fun _ _ ↦ none) := by
    intro e
    cases e
    · simp
    · simp [polyominoIsResidualEdge_rs]
    · simp [polyominoIsResidualEdge_cs]
    · simp [polyominoIsResidualEdge_bs]
  have havail : polyominoAvailTiles box' (fun _ _ ↦ none) = Finset.univ := by
    ext t; simp [Finset.subset_iff, hres]
  ext e f
  simp [polyominoBorderedNormalMatrix_def, hres, polyominoResidualNormalMatrix_apply,
    polyominoNormalMatrix_apply, havail]

end PolyominoDefs

/-! ### Section 2: Figures 8a & 8b — Pentadoku nullities and simultaneous box conditions -/

section PentadokuAndOverlay

private lemma isFourConnected_of_step {n : ℕ} {C : Finset (Fin n × Fin n)}
    (r : Fin n × Fin n) (hr : r ∈ C) (step : Fin n × Fin n → Fin n × Fin n)
    (hfix : step r = r)
    (hstep : ∀ p ∈ C, p = r ∨ (step p ∈ C ∧
      (Combinatorics.Grid.rectGridGraph n n).Adj p (step p)))
    (hconv : ∀ p ∈ C, step^[4] p = r) :
    IsFourConnected C := by
  have hwalk : ∀ m p, (hp : p ∈ C) →
      ∃ hpm : step^[m] p ∈ C,
        ((Combinatorics.Grid.rectGridGraph n n).induce
          (C : Set (Fin n × Fin n))).Reachable ⟨p, hp⟩ ⟨step^[m] p, hpm⟩ := by
    intro m
    induction m with
    | zero => intro p hp; exact ⟨hp, SimpleGraph.Reachable.refl _⟩
    | succ m ih =>
      intro p hp
      rcases hstep p hp with rfl | ⟨hs, hadj⟩
      · have hiter : step^[m + 1] p = p := by
          rw [Function.iterate_succ_apply, hfix]; exact Function.iterate_fixed hfix m
        refine ⟨hiter.symm ▸ hp, ?_⟩
        have heq : (⟨step^[m + 1] p, hiter.symm ▸ hp⟩ : {x // x ∈ (C : Set (Fin n × Fin n))}) =
            ⟨p, hp⟩ := Subtype.ext hiter
        rw [heq]
      · obtain ⟨hpm, hreach⟩ := ih (step p) hs
        have hadj' : ((Combinatorics.Grid.rectGridGraph n n).induce
            (C : Set (Fin n × Fin n))).Adj ⟨p, hp⟩ ⟨step p, hs⟩ :=
          hadj
        rw [Function.iterate_succ_apply]
        exact ⟨hpm, hadj'.reachable.trans hreach⟩
  refine isFourConnected_of_reachable r hr fun p hp ↦ ?_
  obtain ⟨hpm, hreach⟩ := hwalk 4 p hp
  have heq : (⟨step^[4] p, hpm⟩ : {x // x ∈ (C : Set (Fin n × Fin n))}) = ⟨r, hr⟩ :=
    Subtype.ext (hconv p hp)
  exact heq ▸ hreach

/-- Cage partition of the completed Pentadoku puzzle in Figure 8a (`fig:pentadoku`). -/
def pentadokuBox8a (i j : Fin 5) : Fin 5 :=
  ![![0, 1, 1, 1, 1],
    ![0, 0, 1, 2, 2],
    ![3, 0, 0, 2, 2],
    ![3, 3, 4, 2, 4],
    ![3, 3, 4, 4, 4]] i j

/-- Completed Pentadoku grid in Figure 8a (`fig:pentadoku`), entries shifted to `Fin 5`. -/
def pentadokuGrid8a (i j : Fin 5) : Fin 5 :=
  ![![0, 1, 2, 3, 4],
    ![3, 4, 0, 1, 2],
    ![4, 2, 1, 0, 3],
    ![2, 0, 3, 4, 1],
    ![1, 3, 4, 2, 0]] i j

/-- Every cage of `pentadokuBox8a` has exact cardinality `5`. -/
theorem isValidBoxPartition_pentadokuBox8a : IsValidBoxPartition pentadokuBox8a := by
  intro ℓ; revert ℓ; decide

private def pentadoku8aStep (p : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  match p.1.1, p.2.1 with
  | 1, 0 => (0, 0) | 1, 1 => (1, 0) | 2, 1 => (1, 1) | 2, 2 => (2, 1)
  | 0, 2 => (0, 1) | 0, 3 => (0, 2) | 0, 4 => (0, 3) | 1, 2 => (0, 2)
  | 1, 4 => (1, 3) | 2, 3 => (1, 3) | 2, 4 => (2, 3) | 3, 3 => (2, 3)
  | 3, 0 => (2, 0) | 3, 1 => (3, 0) | 4, 0 => (3, 0) | 4, 1 => (4, 0)
  | 3, 2 => (4, 2) | 4, 3 => (4, 2) | 4, 4 => (4, 3) | 3, 4 => (4, 4)
  | _, _ => p

private def pentadoku8aRoot : Fin 5 → Fin 5 × Fin 5
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 3) | 3 => (2, 0) | 4 => (4, 2)

/-- Every cage of `pentadokuBox8a` is 4-connected. -/
theorem isFourConnected_pentadokuBox8a (ℓ : Fin 5) :
    IsFourConnected (boxCells' pentadokuBox8a ℓ) :=
  isFourConnected_of_step (pentadoku8aRoot ℓ)
    (by revert ℓ; decide) pentadoku8aStep (by revert ℓ; decide)
    (by revert ℓ; decide) (by revert ℓ; decide)

/-- `pentadokuGrid8a` is a valid polyomino Sudoku under the cage partition `pentadokuBox8a`. -/
theorem isPolyominoSudoku_pentadokuGrid8a :
    IsPolyominoSudoku pentadokuBox8a pentadokuGrid8a := by
  rw [isPolyominoSudoku_iff, isLatinSquare_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> decide

private lemma pentadokuBox8a_diff_const {a b c : Fin 5 → ℝ}
    (h : ∀ i j : Fin 5, a i + b j + c (pentadokuBox8a i j) = 0) :
    (∀ i, a i = a 0) ∧ (∀ j, b j = b 0) ∧ (∀ ℓ, c ℓ = -(a 0 + b 0)) := by
  have heq_row : ∀ i j₁ j₂ : Fin 5, pentadokuBox8a i j₁ = pentadokuBox8a i j₂ → b j₁ = b j₂ :=
    fun i j₁ j₂ hbox ↦ by have h1 := h i j₁; have h2 := h i j₂; rw [hbox] at h1; linarith
  have heq_col : ∀ i₁ i₂ j : Fin 5, pentadokuBox8a i₁ j = pentadokuBox8a i₂ j → a i₁ = a i₂ :=
    fun i₁ i₂ j hbox ↦ by have h1 := h i₁ j; have h2 := h i₂ j; rw [hbox] at h1; linarith
  have hb01 := heq_row 1 0 1 (by decide); have hb12 := heq_row 0 1 2 (by decide)
  have hb23 := heq_row 0 2 3 (by decide); have hb34 := heq_row 0 3 4 (by decide)
  have ha01 := heq_col 0 1 0 (by decide); have ha12 := heq_col 1 2 1 (by decide)
  have ha23 := heq_col 2 3 0 (by decide); have ha34 := heq_col 3 4 0 (by decide)
  have ha : ∀ i, a i = a 0 := fun i ↦ by fin_cases i <;> dsimp <;> linarith
  have hb : ∀ j, b j = b 0 := fun j ↦ by fin_cases j <;> dsimp <;> linarith
  refine ⟨ha, hb, fun ℓ ↦ ?_⟩
  fin_cases ℓ
  · have h0 := h 0 0; rw [show pentadokuBox8a 0 0 = 0 by decide] at h0; dsimp; linarith
  · have h0 := h 0 1; rw [show pentadokuBox8a 0 1 = 1 by decide] at h0; dsimp; linarith [hb 1]
  · have h0 := h 1 3; rw [show pentadokuBox8a 1 3 = 2 by decide] at h0; dsimp
    linarith [ha 1, hb 3]
  · have h0 := h 2 0; rw [show pentadokuBox8a 2 0 = 3 by decide] at h0; dsimp; linarith [ha 2]
  · have h0 := h 3 2; rw [show pentadokuBox8a 3 2 = 4 by decide] at h0; dsimp
    linarith [ha 3, hb 2]

private lemma mem_ker_polyominoNormalMatrix_iff {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (v : SudokuEdge h w → ℝ) :
    v ∈ LinearMap.ker (Matrix.toLin' (polyominoNormalMatrix box')) ↔
      ∀ i j k : Fin (h * w),
        v (.rc i j) + v (.rs i k) + v (.cs j k) + v (.bs (box' i j) k) = 0 := by
  change polyominoNormalMatrix box' *ᵥ v = 0 ↔ _
  rw [polyominoNormalMatrix_mulVec_eq_zero_iff]
  constructor
  · intro h i j k
    simpa [transpose_polyominoTileIncidenceMatrix_mulVec_apply] using congr_fun h (i, j, k)
  · intro h; ext ⟨i, j, k⟩
    simpa [transpose_polyominoTileIncidenceMatrix_mulVec_apply] using h i j k

private def pentadoku8aInvVec
    (p : (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 4 → ℝ × ℝ)) : SudokuEdge 1 5 → ℝ
  | .rc i j => -(p.1 i + p.2.1 j + p.2.2.1 (pentadokuBox8a i j))
  | .rs i k => if hk : k = 0 then p.1 i else p.1 i + (p.2.2.2 (k.pred hk)).1
  | .cs j k => if hk : k = 0 then p.2.1 j else p.2.1 j + (p.2.2.2 (k.pred hk)).2
  | .bs ℓ k =>
      if hk : k = 0 then p.2.2.1 ℓ
      else p.2.2.1 ℓ - (p.2.2.2 (k.pred hk)).1 - (p.2.2.2 (k.pred hk)).2

private lemma pentadoku8aInvVec_mem_ker
    (p : (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 4 → ℝ × ℝ)) :
    pentadoku8aInvVec p ∈
      LinearMap.ker (Matrix.toLin' (polyominoNormalMatrix (h := 1) (w := 5) pentadokuBox8a)) := by
  rw [mem_ker_polyominoNormalMatrix_iff]
  intro i j k
  dsimp only [pentadoku8aInvVec]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceDIte]; ring
  · simp only [hk, ↓reduceDIte]; ring

private lemma pentadoku8a_left_inv
    (v : LinearMap.ker (Matrix.toLin' (polyominoNormalMatrix (h := 1) (w := 5) pentadokuBox8a))) :
    pentadoku8aInvVec
        (fun i ↦ v.1 (.rs i 0), fun j ↦ v.1 (.cs j 0), fun ℓ ↦ v.1 (.bs ℓ 0),
         fun k : Fin 4 ↦ (v.1 (.rs 0 k.succ) - v.1 (.rs 0 0),
           v.1 (.cs 0 k.succ) - v.1 (.cs 0 0))) = v.1 := by
  have hv' := (mem_ker_polyominoNormalMatrix_iff (h := 1) (w := 5) pentadokuBox8a v.1).mp v.2
  have hd : ∀ k : Fin 5,
      (∀ i : Fin 5, v.1 (.rs i k) - v.1 (.rs i 0) = v.1 (.rs 0 k) - v.1 (.rs 0 0)) ∧
      (∀ j : Fin 5, v.1 (.cs j k) - v.1 (.cs j 0) = v.1 (.cs 0 k) - v.1 (.cs 0 0)) ∧
      (∀ ℓ : Fin 5, v.1 (.bs ℓ k) - v.1 (.bs ℓ 0) =
        -((v.1 (.rs 0 k) - v.1 (.rs 0 0)) + (v.1 (.cs 0 k) - v.1 (.cs 0 0)))) := by
    intro k
    exact pentadokuBox8a_diff_const
      (a := fun i ↦ v.1 (.rs i k) - v.1 (.rs i 0))
      (b := fun j ↦ v.1 (.cs j k) - v.1 (.cs j 0))
      (c := fun ℓ ↦ v.1 (.bs ℓ k) - v.1 (.bs ℓ 0))
      fun i' j' ↦ by
        have h1 := hv' i' j' k
        have h0 := hv' i' j' 0
        linarith
  ext e
  rcases e with ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩ | ⟨ℓ, k⟩
  · dsimp [pentadoku8aInvVec]; linarith [hv' i j 0]
  · dsimp [pentadoku8aInvVec]; split_ifs with hk
    · subst hk; rfl
    · rw [Fin.succ_pred k hk]; linarith [(hd k).1 i]
  · dsimp [pentadoku8aInvVec]; split_ifs with hk
    · subst hk; rfl
    · rw [Fin.succ_pred k hk]; linarith [(hd k).2.1 j]
  · dsimp [pentadoku8aInvVec]; split_ifs with hk
    · subst hk; rfl
    · rw [Fin.succ_pred k hk]; linarith [(hd k).2.2 ℓ]

/-- The normal matrix `M'` of the Figure 8a Pentadoku arrangement has nullity `23` (rank `77`). -/
theorem finrank_ker_pentadokuNormalMatrix_8a :
    Module.finrank ℝ
      (LinearMap.ker (Matrix.toLin' (polyominoNormalMatrix (h := 1) (w := 5) pentadokuBox8a))) =
      23 := by
  let e :
      LinearMap.ker (Matrix.toLin' (polyominoNormalMatrix (h := 1) (w := 5) pentadokuBox8a)) ≃ₗ[ℝ]
        (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 4 → ℝ × ℝ) :=
    { toFun := fun v ↦
        (fun i ↦ v.1 (.rs i 0), fun j ↦ v.1 (.cs j 0), fun ℓ ↦ v.1 (.bs ℓ 0),
         fun k : Fin 4 ↦ (v.1 (.rs 0 k.succ) - v.1 (.rs 0 0), v.1 (.cs 0 k.succ) - v.1 (.cs 0 0)))
      map_add' := fun u v ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k ↦ by
        change (u.1 (.rs 0 k.succ) + v.1 (.rs 0 k.succ) - (u.1 (.rs 0 0) + v.1 (.rs 0 0)),
          u.1 (.cs 0 k.succ) + v.1 (.cs 0 k.succ) - (u.1 (.cs 0 0) + v.1 (.cs 0 0))) =
          ((u.1 (.rs 0 k.succ) - u.1 (.rs 0 0)) + (v.1 (.rs 0 k.succ) - v.1 (.rs 0 0)),
           (u.1 (.cs 0 k.succ) - u.1 (.cs 0 0)) + (v.1 (.cs 0 k.succ) - v.1 (.cs 0 0)))
        exact Prod.ext (by ring) (by ring))))
      map_smul' := fun r v ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k ↦ by
        change (r * v.1 (.rs 0 k.succ) - r * v.1 (.rs 0 0),
          r * v.1 (.cs 0 k.succ) - r * v.1 (.cs 0 0)) =
          (r * (v.1 (.rs 0 k.succ) - v.1 (.rs 0 0)), r * (v.1 (.cs 0 k.succ) - v.1 (.cs 0 0)))
        exact Prod.ext (by ring) (by ring))))
      invFun := fun p ↦ ⟨pentadoku8aInvVec p, pentadoku8aInvVec_mem_ker p⟩
      left_inv := fun v ↦ Subtype.ext (pentadoku8a_left_inv v)
      right_inv := fun ⟨r₀, c₀, b₀, d⟩ ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k ↦ Prod.ext ?_ ?_)))
        · dsimp only [pentadoku8aInvVec]; simp [Fin.succ_ne_zero]
        · dsimp only [pentadoku8aInvVec]; simp [Fin.succ_ne_zero] }
  rw [e.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_pi_fintype]

/-- Distinct-pentomino `5 × 5` tiling containing an `I`-pentomino (row `0`) alongside `Y, L, V, P`
pentominoes. -/
def pentadokuBoxITile (i j : Fin 5) : Fin 5 :=
  ![![0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 2],
    ![3, 1, 4, 4, 2],
    ![3, 4, 4, 4, 2],
    ![3, 3, 3, 2, 2]] i j

/-- Every cage of `pentadokuBoxITile` has exact cardinality `5`. -/
theorem isValidBoxPartition_pentadokuBoxITile : IsValidBoxPartition pentadokuBoxITile := by
  intro ℓ; revert ℓ; decide

private def pentadokuITileStep (p : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  match p.1.1, p.2.1 with
  | 0, 1 => (0, 0) | 0, 2 => (0, 1) | 0, 3 => (0, 2) | 0, 4 => (0, 3)
  | 1, 1 => (1, 0) | 1, 2 => (1, 1) | 1, 3 => (1, 2) | 2, 1 => (1, 1)
  | 2, 4 => (1, 4) | 3, 4 => (2, 4) | 4, 4 => (3, 4) | 4, 3 => (4, 4)
  | 3, 0 => (2, 0) | 4, 0 => (3, 0) | 4, 1 => (4, 0) | 4, 2 => (4, 1)
  | 2, 3 => (2, 2) | 3, 2 => (2, 2) | 3, 1 => (3, 2) | 3, 3 => (3, 2)
  | _, _ => p

private def pentadokuITileRoot : Fin 5 → Fin 5 × Fin 5
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 4) | 3 => (2, 0) | 4 => (2, 2)

/-- Every cage of `pentadokuBoxITile` is 4-connected. -/
theorem isFourConnected_pentadokuBoxITile (ℓ : Fin 5) :
    IsFourConnected (boxCells' pentadokuBoxITile ℓ) :=
  isFourConnected_of_step (pentadokuITileRoot ℓ)
    (by revert ℓ; decide) pentadokuITileStep (by revert ℓ; decide)
    (by revert ℓ; decide) (by revert ℓ; decide)

private lemma pentadokuBoxITile_eq_zero_iff (i j : Fin 5) :
    pentadokuBoxITile i j = 0 ↔ i = 0 := by revert i j; decide

private lemma pentadokuBoxITile_diff_eq {a b c : Fin 5 → ℝ}
    (h : ∀ i j : Fin 5, a i + b j + c (pentadokuBoxITile i j) = 0) :
    (∀ j, b j = b 0) ∧ (∀ i, i ≠ 0 → a i = a 1) ∧
      c 0 = -(a 0 + b 0) ∧ (∀ ℓ, ℓ ≠ 0 → c ℓ = -(a 1 + b 0)) := by
  have heq_row : ∀ i j₁ j₂ : Fin 5, pentadokuBoxITile i j₁ = pentadokuBoxITile i j₂ →
      b j₁ = b j₂ :=
    fun i j₁ j₂ hbox ↦ by have h1 := h i j₁; have h2 := h i j₂; rw [hbox] at h1; linarith
  have heq_col : ∀ i₁ i₂ j : Fin 5, pentadokuBoxITile i₁ j = pentadokuBoxITile i₂ j →
      a i₁ = a i₂ :=
    fun i₁ i₂ j hbox ↦ by have h1 := h i₁ j; have h2 := h i₂ j; rw [hbox] at h1; linarith
  have hb01 := heq_row 0 0 1 (by decide); have hb12 := heq_row 0 1 2 (by decide)
  have hb23 := heq_row 0 2 3 (by decide); have hb34 := heq_row 0 3 4 (by decide)
  have ha12 := heq_col 1 2 1 (by decide); have ha23 := heq_col 2 3 0 (by decide)
  have ha34 := heq_col 3 4 0 (by decide)
  have hb : ∀ j, b j = b 0 := fun j ↦ by fin_cases j <;> dsimp <;> linarith
  have ha : ∀ i, i ≠ 0 → a i = a 1 := fun i hi ↦ by
    fin_cases i
    · exact (hi rfl).elim
    · rfl
    · dsimp; linarith
    · dsimp; linarith
    · dsimp; linarith
  refine ⟨hb, ha, ?_, fun ℓ hℓ ↦ ?_⟩
  · have h0 := h 0 0; rw [show pentadokuBoxITile 0 0 = 0 by decide] at h0; linarith
  · fin_cases ℓ
    · exact (hℓ rfl).elim
    · have h0 := h 1 0; rw [show pentadokuBoxITile 1 0 = 1 by decide] at h0; dsimp; linarith
    · have h0 := h 1 4; rw [show pentadokuBoxITile 1 4 = 2 by decide] at h0; dsimp
      linarith [hb 4]
    · have h0 := h 2 0; rw [show pentadokuBoxITile 2 0 = 3 by decide] at h0; dsimp
      linarith [ha12]
    · have h0 := h 2 2; rw [show pentadokuBoxITile 2 2 = 4 by decide] at h0; dsimp
      linarith [ha12, hb 2]

private def pentadokuITileInvVec
    (p : (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 4 → ℝ × ℝ × ℝ)) : SudokuEdge 1 5 → ℝ
  | .rc i j => -(p.1 i + p.2.1 j + p.2.2.1 (pentadokuBoxITile i j))
  | .rs i k =>
      if hk : k = 0 then p.1 i
      else p.1 i + if i = 0 then (p.2.2.2 (k.pred hk)).1 else (p.2.2.2 (k.pred hk)).2.1
  | .cs j k => if hk : k = 0 then p.2.1 j else p.2.1 j + (p.2.2.2 (k.pred hk)).2.2
  | .bs ℓ k =>
      if hk : k = 0 then p.2.2.1 ℓ
      else p.2.2.1 ℓ -
        (if ℓ = 0 then (p.2.2.2 (k.pred hk)).1 else (p.2.2.2 (k.pred hk)).2.1) -
        (p.2.2.2 (k.pred hk)).2.2

private lemma pentadokuITileInvVec_mem_ker
    (p : (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 4 → ℝ × ℝ × ℝ)) :
    pentadokuITileInvVec p ∈
      LinearMap.ker (Matrix.toLin' (polyominoNormalMatrix (h := 1) (w := 5) pentadokuBoxITile)) :=
  by
  rw [mem_ker_polyominoNormalMatrix_iff]
  intro i j k
  dsimp only [pentadokuITileInvVec]
  have h0 := pentadokuBoxITile_eq_zero_iff i j
  by_cases hk : k = 0
  · simp only [hk, ↓reduceDIte]; ring
  · by_cases hi : i = 0
    · subst hi; have hb0 : pentadokuBoxITile 0 j = 0 := h0.mpr rfl
      simp only [hk, ↓reduceDIte, hb0, ↓reduceIte]; ring
    · have hb0 : pentadokuBoxITile i j ≠ 0 := fun h ↦ hi (h0.mp h)
      simp only [hk, ↓reduceDIte, hi, hb0, ↓reduceIte]; ring

private lemma pentadokuITile_left_inv
    (v : LinearMap.ker
      (Matrix.toLin' (polyominoNormalMatrix (h := 1) (w := 5) pentadokuBoxITile))) :
    pentadokuITileInvVec
        (fun i ↦ v.1 (.rs i 0), fun j ↦ v.1 (.cs j 0), fun ℓ ↦ v.1 (.bs ℓ 0),
         fun k : Fin 4 ↦
           (v.1 (.rs 0 k.succ) - v.1 (.rs 0 0), v.1 (.rs 1 k.succ) - v.1 (.rs 1 0),
            v.1 (.cs 0 k.succ) - v.1 (.cs 0 0))) = v.1 := by
  have hv' := (mem_ker_polyominoNormalMatrix_iff (h := 1) (w := 5) pentadokuBoxITile v.1).mp v.2
  have hd : ∀ k : Fin 5,
      (∀ j : Fin 5, v.1 (.cs j k) - v.1 (.cs j 0) = v.1 (.cs 0 k) - v.1 (.cs 0 0)) ∧
      (∀ i : Fin 5, i ≠ 0 → v.1 (.rs i k) - v.1 (.rs i 0) = v.1 (.rs 1 k) - v.1 (.rs 1 0)) ∧
      v.1 (.bs 0 k) - v.1 (.bs 0 0) =
        -((v.1 (.rs 0 k) - v.1 (.rs 0 0)) + (v.1 (.cs 0 k) - v.1 (.cs 0 0))) ∧
      (∀ ℓ : Fin 5, ℓ ≠ 0 → v.1 (.bs ℓ k) - v.1 (.bs ℓ 0) =
        -((v.1 (.rs 1 k) - v.1 (.rs 1 0)) + (v.1 (.cs 0 k) - v.1 (.cs 0 0)))) := by
    intro k
    exact pentadokuBoxITile_diff_eq
      (a := fun i ↦ v.1 (.rs i k) - v.1 (.rs i 0))
      (b := fun j ↦ v.1 (.cs j k) - v.1 (.cs j 0))
      (c := fun ℓ ↦ v.1 (.bs ℓ k) - v.1 (.bs ℓ 0))
      fun i' j' ↦ by
        have h1 := hv' i' j' k
        have h0 := hv' i' j' 0
        linarith
  ext e
  rcases e with ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩ | ⟨ℓ, k⟩
  · dsimp [pentadokuITileInvVec]; linarith [hv' i j 0]
  · dsimp [pentadokuITileInvVec]; by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceDIte]
      by_cases hi : i = 0
      · subst hi; simp [Fin.succ_pred k hk]
      · simp only [hi, ↓reduceIte, Fin.succ_pred k hk]; linarith [(hd k).2.1 i hi]
  · dsimp [pentadokuITileInvVec]; by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceDIte, Fin.succ_pred k hk]; linarith [(hd k).1 j]
  · dsimp [pentadokuITileInvVec]; by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceDIte]
      by_cases hℓ : ℓ = 0
      · subst hℓ; simp only [↓reduceIte, Fin.succ_pred k hk]; linarith [(hd k).2.2.1]
      · simp only [hℓ, ↓reduceIte, Fin.succ_pred k hk]; linarith [(hd k).2.2.2 ℓ hℓ]

/-- The normal matrix `M'` of the `I`-tile Pentadoku arrangement has nullity `27` (rank `73`). -/
theorem finrank_ker_pentadokuNormalMatrix_ITile :
    Module.finrank ℝ
      (LinearMap.ker
        (Matrix.toLin' (polyominoNormalMatrix (h := 1) (w := 5) pentadokuBoxITile))) = 27 := by
  let e :
      LinearMap.ker
          (Matrix.toLin' (polyominoNormalMatrix (h := 1) (w := 5) pentadokuBoxITile)) ≃ₗ[ℝ]
        (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 4 → ℝ × ℝ × ℝ) :=
    { toFun := fun v ↦
        (fun i ↦ v.1 (.rs i 0), fun j ↦ v.1 (.cs j 0), fun ℓ ↦ v.1 (.bs ℓ 0),
         fun k : Fin 4 ↦
           (v.1 (.rs 0 k.succ) - v.1 (.rs 0 0), v.1 (.rs 1 k.succ) - v.1 (.rs 1 0),
            v.1 (.cs 0 k.succ) - v.1 (.cs 0 0)))
      map_add' := fun u v ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k ↦ by
        change (u.1 (.rs 0 k.succ) + v.1 (.rs 0 k.succ) - (u.1 (.rs 0 0) + v.1 (.rs 0 0)),
          u.1 (.rs 1 k.succ) + v.1 (.rs 1 k.succ) - (u.1 (.rs 1 0) + v.1 (.rs 1 0)),
          u.1 (.cs 0 k.succ) + v.1 (.cs 0 k.succ) - (u.1 (.cs 0 0) + v.1 (.cs 0 0))) =
          ((u.1 (.rs 0 k.succ) - u.1 (.rs 0 0)) + (v.1 (.rs 0 k.succ) - v.1 (.rs 0 0)),
           (u.1 (.rs 1 k.succ) - u.1 (.rs 1 0)) + (v.1 (.rs 1 k.succ) - v.1 (.rs 1 0)),
           (u.1 (.cs 0 k.succ) - u.1 (.cs 0 0)) + (v.1 (.cs 0 k.succ) - v.1 (.cs 0 0)))
        exact Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      map_smul' := fun r v ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k ↦ by
        change (r * v.1 (.rs 0 k.succ) - r * v.1 (.rs 0 0),
          r * v.1 (.rs 1 k.succ) - r * v.1 (.rs 1 0),
          r * v.1 (.cs 0 k.succ) - r * v.1 (.cs 0 0)) =
          (r * (v.1 (.rs 0 k.succ) - v.1 (.rs 0 0)),
           r * (v.1 (.rs 1 k.succ) - v.1 (.rs 1 0)),
           r * (v.1 (.cs 0 k.succ) - v.1 (.cs 0 0)))
        exact Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      invFun := fun p ↦ ⟨pentadokuITileInvVec p, pentadokuITileInvVec_mem_ker p⟩
      left_inv := fun v ↦ Subtype.ext (pentadokuITile_left_inv v)
      right_inv := fun ⟨r₀, c₀, b₀, d⟩ ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k ↦
          Prod.ext ?_ (Prod.ext ?_ ?_))))
        · dsimp only [pentadokuITileInvVec]; simp [Fin.succ_ne_zero]
        · dsimp only [pentadokuITileInvVec]; simp [Fin.succ_ne_zero]
        · dsimp only [pentadokuITileInvVec]; simp [Fin.succ_ne_zero] }
  rw [e.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_pi_fintype]

/-- The `6 × 6` grid of Figure 8b (`fig:overlayed-cages`), shifted to `Fin 6`, simultaneously
satisfying both `2 × 3` and `3 × 2` Sudoku box conditions. -/
def overlayedCagesGrid6 (i j : Fin 6) : Fin 6 :=
  ![![0, 1, 2, 3, 4, 5],
    ![3, 4, 5, 0, 1, 2],
    ![2, 5, 1, 4, 0, 3],
    ![4, 0, 3, 2, 5, 1],
    ![1, 2, 0, 5, 3, 4],
    ![5, 3, 4, 1, 2, 0]] i j

/-- `overlayedCagesGrid6` satisfies the `2 × 3` rectangular Sudoku box condition. -/
theorem isSudoku_2x3_overlayedCagesGrid6 :
    IsSudoku (h := 2) (w := 3) overlayedCagesGrid6 := by
  rw [isSudoku_iff, isLatinSquare_iff]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  simp only [mem_boxCells_iff, Fin.ext_iff, val_sudokuBox]
  decide

/-- `overlayedCagesGrid6` satisfies the `3 × 2` rectangular Sudoku box condition. -/
theorem isSudoku_3x2_overlayedCagesGrid6 :
    IsSudoku (h := 3) (w := 2) overlayedCagesGrid6 := by
  rw [isSudoku_iff, isLatinSquare_iff]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  simp only [mem_boxCells_iff, Fin.ext_iff, val_sudokuBox]
  decide

end PentadokuAndOverlay

end Papers.arxiv_2310_15279
