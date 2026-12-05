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

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.CompletionGraph
public import PaperLib.Combinatorics.Design.Sudoku.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundational Carriers and Linear-System Definitions for Rectangular-Box Sudoku

Core combinatorial, graph-theoretic, and matrix-algebraic carriers for Sudoku Latin squares of
type `(h, w)` (`arXiv:2310.15279v3`), stated under standard Lean axioms and built on canonical
`PaperLib.Combinatorics.LatinSquare`, `PaperLib.Combinatorics.Sudoku`, and `Mathlib`
carriers:

1. **Bundles and rectangular boxes**: `rowBundle`, `colBundle`, `sudokuBox`, `boxRowBundle`,
   `boxColBundle`, `boxCells`, and `boxCellsEquiv` (showing each box has size `h * w`).
2. **Sudoku, partial Sudoku, completions, and density**: `IsSudoku`, `IsPartialSudoku`,
   `IsSudokuCompletion`, `HasSudokuCompletion`, `IsFractionalSudokuCompletion`,
   `HasFractionalSudokuCompletion`, and `IsEpsDenseSudoku`.
3. **Host/residual graphs, multigraphs, tiles, and availability**: `SudokuVertex`,
   `sudokuHostGraph`, `sudokuResidualGraph`, `SudokuEdge`, `sudokuEdgeEquiv`, `SudokuTile`,
   `tileEdges`, `availTiles`, `IsTileDecomposition`, `HasTileDecomposition`, `sudokuStarMult`,
   `IsK4MultigraphDecomp`, `HasK4MultigraphDecomp`, and `HasAvailability`.
4. **Incidence and normal matrices**: `tileIncidenceMatrix` ($W$), `residualIncidenceMatrix`
   ($W_S$), `normalMatrix` ($M = W W^\top$), and `residualNormalMatrix` ($M_S = W_S W_S^\top$).

## Main declarations

- `Papers.arxiv_2310_15279.sudokuBox`, `Papers.arxiv_2310_15279.rowBundle`,
  `Papers.arxiv_2310_15279.colBundle`, `Papers.arxiv_2310_15279.boxRowBundle`,
  `Papers.arxiv_2310_15279.boxColBundle`, `Papers.arxiv_2310_15279.boxCellsEquiv`
- `Papers.arxiv_2310_15279.IsSudoku`, `Papers.arxiv_2310_15279.IsPartialSudoku`,
  `Papers.arxiv_2310_15279.IsSudokuCompletion`, `Papers.arxiv_2310_15279.HasSudokuCompletion`,
  `Papers.arxiv_2310_15279.IsFractionalSudokuCompletion`,
  `Papers.arxiv_2310_15279.HasFractionalSudokuCompletion`,
  `Papers.arxiv_2310_15279.IsEpsDenseSudoku`
- `Papers.arxiv_2310_15279.SudokuVertex`, `Papers.arxiv_2310_15279.sudokuHostGraph`,
  `Papers.arxiv_2310_15279.sudokuResidualGraph`, `Papers.arxiv_2310_15279.SudokuEdge`,
  `Papers.arxiv_2310_15279.SudokuTile`, `Papers.arxiv_2310_15279.HasTileDecomposition`,
  `Papers.arxiv_2310_15279.HasK4MultigraphDecomp`, `Papers.arxiv_2310_15279.HasAvailability`
- `Papers.arxiv_2310_15279.tileIncidenceMatrix`,
  `Papers.arxiv_2310_15279.residualIncidenceMatrix`,
  `Papers.arxiv_2310_15279.normalMatrix`, `Papers.arxiv_2310_15279.residualNormalMatrix`

## Source correspondence

- `\label{sec:intro}` (`linear-sudoku-arxiv3.tex`,
  lines 277--307): `IsSudoku`, `IsPartialSudoku`, `IsSudokuCompletion`, `HasSudokuCompletion`,
  `IsFractionalSudokuCompletion`, `HasFractionalSudokuCompletion`, `IsEpsDenseSudoku`.
- `\label{sec:decomp}` (`linear-sudoku-arxiv3.tex`, lines 374--414, 453--460), `\label{eq:EGhw}`:
  `sudokuBox`, `SudokuVertex`, `sudokuHostGraph`, `sudokuResidualGraph`, `SudokuEdge`,
  `SudokuTile`, `tileEdges`, `availTiles`, `IsTileDecomposition`, `HasTileDecomposition`,
  `sudokuStarMult`, `IsK4MultigraphDecomp`, `HasK4MultigraphDecomp`, `HasAvailability`.
- `\label{sec:linear-system}` (`linear-sudoku-arxiv3.tex`, lines 464--477, 532--540),
  `\label{eq:WSsys}`: `tileIncidenceMatrix`, `residualIncidenceMatrix`,
  `normalMatrix`, `residualNormalMatrix`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Row bundles, column bundles, and rectangular boxes -/

section BundlesAndBoxes

/-- Row-bundle index $\lfloor i / h \rfloor \in \mathrm{Fin}\,w$ of a row `i : Fin (h * w)` in a
Sudoku of type `(h, w)` (partitioning the `h * w` rows into `w` horizontal bands of `h` rows). -/
def rowBundle {h w : ℕ} (i : Fin (h * w)) : Fin w :=
  ⟨i.1 / h, Nat.div_lt_of_lt_mul i.2⟩

@[simp, grind =]
lemma val_rowBundle {h w : ℕ} (i : Fin (h * w)) : (rowBundle i).1 = i.1 / h := by rfl

/-- Column-bundle index $\lfloor j / w \rfloor \in \mathrm{Fin}\,h$ of a column `j : Fin (h * w)`
in a Sudoku of type `(h, w)` (partitioning the `h * w` columns into `h` vertical bands of `w`
columns). -/
def colBundle {h w : ℕ} (j : Fin (h * w)) : Fin h :=
  ⟨j.1 / w, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩

@[simp, grind =]
lemma val_colBundle {h w : ℕ} (j : Fin (h * w)) : (colBundle j).1 = j.1 / w := by rfl

private lemma box_val_lt {h w : ℕ} (p : Fin w) (q : Fin h) : h * p.1 + q.1 < h * w := by
  have hp : p.1 + 1 ≤ w := p.2
  calc h * p.1 + q.1 < h * p.1 + h := Nat.add_lt_add_left q.2 _
    _ = h * (p.1 + 1) := by ring
    _ ≤ h * w := Nat.mul_le_mul_left h hp

/-- Box index $h \lfloor i / h \rfloor + \lfloor j / w \rfloor \in \mathrm{Fin}(h w)$ containing
cell `(i, j)` in a Sudoku of type `(h, w)`, numbered left-to-right then top-to-bottom. -/
def sudokuBox {h w : ℕ} (i j : Fin (h * w)) : Fin (h * w) :=
  ⟨h * (rowBundle i).1 + (colBundle j).1, box_val_lt (rowBundle i) (colBundle j)⟩

@[simp, grind =]
lemma val_sudokuBox {h w : ℕ} (i j : Fin (h * w)) :
    (sudokuBox i j).1 = h * (i.1 / h) + j.1 / w := by rfl

/-- Row-bundle coordinate $\lfloor \ell / h \rfloor \in \mathrm{Fin}\,w$ of a box `ℓ`. -/
def boxRowBundle {h w : ℕ} (ℓ : Fin (h * w)) : Fin w :=
  ⟨ℓ.1 / h, Nat.div_lt_of_lt_mul ℓ.2⟩

@[simp, grind =]
lemma val_boxRowBundle {h w : ℕ} (ℓ : Fin (h * w)) : (boxRowBundle ℓ).1 = ℓ.1 / h := by rfl

private lemma pos_h_of_fin {h w : ℕ} (ℓ : Fin (h * w)) : 0 < h :=
  Nat.pos_of_ne_zero fun hh ↦ by subst hh; rw [Nat.zero_mul] at ℓ; exact ℓ.elim0

private lemma pos_w_of_fin {h w : ℕ} (ℓ : Fin (h * w)) : 0 < w :=
  Nat.pos_of_ne_zero fun hw0 ↦ by subst hw0; rw [Nat.mul_zero] at ℓ; exact ℓ.elim0

/-- Column-bundle coordinate $(\ell \bmod h) \in \mathrm{Fin}\,h$ of a box `ℓ`. -/
def boxColBundle {h w : ℕ} (ℓ : Fin (h * w)) : Fin h :=
  ⟨ℓ.1 % h, Nat.mod_lt _ (pos_h_of_fin ℓ)⟩

@[simp, grind =]
lemma val_boxColBundle {h w : ℕ} (ℓ : Fin (h * w)) : (boxColBundle ℓ).1 = ℓ.1 % h := by rfl

private lemma mul_add_div_eq {m a b : ℕ} (hb : b < m) : (m * a + b) / m = a := by
  have hm : 0 < m := Nat.zero_le b |>.trans_lt hb
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hb, Nat.zero_add]

private lemma mul_add_mod_eq {m a b : ℕ} (hb : b < m) : (m * a + b) % m = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Equivalence between box indices `Fin (h * w)` and bundle pairs `Fin w × Fin h`. -/
def boxBundleEquiv (h w : ℕ) : Fin (h * w) ≃ Fin w × Fin h where
  toFun ℓ := (boxRowBundle ℓ, boxColBundle ℓ)
  invFun pq := ⟨h * pq.1.1 + pq.2.1, box_val_lt pq.1 pq.2⟩
  left_inv ℓ := Fin.ext (Nat.div_add_mod ℓ.1 h)
  right_inv pq := by
    ext
    · exact mul_add_div_eq pq.2.2
    · exact mul_add_mod_eq pq.2.2

@[simp, grind =]
lemma boxRowBundle_sudokuBox {h w : ℕ} (i j : Fin (h * w)) :
    boxRowBundle (sudokuBox i j) = rowBundle i := by
  ext
  simp only [val_boxRowBundle, val_sudokuBox, val_rowBundle]
  exact mul_add_div_eq (colBundle j).2

@[simp, grind =]
lemma boxColBundle_sudokuBox {h w : ℕ} (i j : Fin (h * w)) :
    boxColBundle (sudokuBox i j) = colBundle j := by
  ext
  simp only [val_boxColBundle, val_sudokuBox, val_colBundle]
  exact mul_add_mod_eq (colBundle j).2

/-- Cell `(i, j)` lies in box `ℓ` if and only if `rowBundle i = boxRowBundle ℓ` and
`colBundle j = boxColBundle ℓ`. -/
theorem sudokuBox_eq_iff {h w : ℕ} {i j ℓ : Fin (h * w)} :
    sudokuBox i j = ℓ ↔ rowBundle i = boxRowBundle ℓ ∧ colBundle j = boxColBundle ℓ := by
  constructor
  · rintro rfl
    exact ⟨(boxRowBundle_sudokuBox i j).symm, (boxColBundle_sudokuBox i j).symm⟩
  · rintro ⟨hr, hc⟩
    apply (boxBundleEquiv h w).injective
    ext <;> simp [boxBundleEquiv, hr, hc]

/-- Finite set of cells `(i, j)` belonging to box `ℓ`. -/
def boxCells {h w : ℕ} (ℓ : Fin (h * w)) : Finset (Fin (h * w) × Fin (h * w)) :=
  Finset.univ.filter (fun p ↦ sudokuBox p.1 p.2 = ℓ)

lemma boxCells_def {h w : ℕ} (ℓ : Fin (h * w)) :
    boxCells ℓ = Finset.univ.filter (fun p ↦ sudokuBox p.1 p.2 = ℓ) := by rfl

@[simp, grind =]
lemma mem_boxCells_iff {h w : ℕ} {ℓ : Fin (h * w)} {p : Fin (h * w) × Fin (h * w)} :
    p ∈ boxCells ℓ ↔ sudokuBox p.1 p.2 = ℓ := by
  simp [boxCells_def]

/-- Bijection between local coordinates `Fin h × Fin w` and the cells in box `ℓ`. -/
def boxCellsEquiv {h w : ℕ} (ℓ : Fin (h * w)) :
    Fin h × Fin w ≃ {p : Fin (h * w) × Fin (h * w) // p ∈ boxCells ℓ} where
  toFun uv :=
    let i : Fin (h * w) := ⟨h * (boxRowBundle ℓ).1 + uv.1.1, box_val_lt (boxRowBundle ℓ) uv.1⟩
    let j : Fin (h * w) :=
      ⟨w * (boxColBundle ℓ).1 + uv.2.1, by linarith [box_val_lt (boxColBundle ℓ) uv.2]⟩
    ⟨(i, j), by
      rw [mem_boxCells_iff, sudokuBox_eq_iff]
      constructor
      · ext; exact mul_add_div_eq uv.1.2
      · ext; exact mul_add_div_eq uv.2.2⟩
  invFun p :=
    (⟨p.1.1.1 % h, Nat.mod_lt _ (pos_h_of_fin ℓ)⟩,
     ⟨p.1.2.1 % w, Nat.mod_lt _ (pos_w_of_fin ℓ)⟩)
  left_inv uv := by
    ext
    · exact mul_add_mod_eq uv.1.2
    · exact mul_add_mod_eq uv.2.2
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hp⟩
    rw [mem_boxCells_iff, sudokuBox_eq_iff] at hp
    have hi : h * (boxRowBundle ℓ).1 = h * (i.1 / h) := congrArg (h * Fin.val ·) hp.1.symm
    have hj : w * (boxColBundle ℓ).1 = w * (j.1 / w) := congrArg (w * Fin.val ·) hp.2.symm
    ext
    · dsimp only; rw [hi]; exact Nat.div_add_mod i.1 h
    · dsimp only; rw [hj]; exact Nat.div_add_mod j.1 w

/-- Every box in a Sudoku of type `(h, w)` contains exactly `h * w` cells. -/
@[simp]
theorem card_boxCells {h w : ℕ} (ℓ : Fin (h * w)) : (boxCells ℓ).card = h * w := by
  rw [← Fintype.card_coe]
  simpa [Fintype.card_prod] using (Fintype.card_congr (boxCellsEquiv ℓ)).symm

/-- Finite set of rows belonging to row bundle `p : Fin w`. -/
def rowsInBundle (h : ℕ) {w : ℕ} (p : Fin w) : Finset (Fin (h * w)) :=
  Finset.univ.filter (fun i ↦ rowBundle i = p)

lemma rowsInBundle_def (h : ℕ) {w : ℕ} (p : Fin w) :
    rowsInBundle h p = Finset.univ.filter (fun i ↦ rowBundle i = p) := by rfl

@[simp, grind =]
lemma mem_rowsInBundle_iff {h w : ℕ} {p : Fin w} {i : Fin (h * w)} :
    i ∈ rowsInBundle h p ↔ rowBundle i = p := by
  simp [rowsInBundle_def]

/-- Bijection between `Fin h` and `rowsInBundle h p`. -/
def rowsInBundleEquiv (h : ℕ) {w : ℕ} (p : Fin w) :
    Fin h ≃ {i : Fin (h * w) // i ∈ rowsInBundle h p} where
  toFun u := ⟨⟨h * p.1 + u.1, box_val_lt p u⟩, by
    rw [mem_rowsInBundle_iff]; ext; exact mul_add_div_eq u.2⟩
  invFun i := ⟨i.1.1 % h, Nat.mod_lt _ (pos_h_of_fin i.1)⟩
  left_inv u := by ext; exact mul_add_mod_eq u.2
  right_inv i := by
    rcases i with ⟨i, hi⟩
    rw [mem_rowsInBundle_iff] at hi
    have hmul : h * p.1 = h * (i.1 / h) := congrArg (h * Fin.val ·) hi.symm
    ext; dsimp only; rw [hmul]; exact Nat.div_add_mod i.1 h

/-- Each row bundle in a Sudoku of type `(h, w)` contains exactly `h` rows. -/
@[simp]
theorem card_rowsInBundle (h : ℕ) {w : ℕ} (p : Fin w) : (rowsInBundle h p).card = h := by
  rw [← Fintype.card_coe]
  simpa using (Fintype.card_congr (rowsInBundleEquiv h p)).symm

/-- Finite set of columns belonging to column bundle `q : Fin h`. -/
def colsInBundle {h : ℕ} (w : ℕ) (q : Fin h) : Finset (Fin (h * w)) :=
  Finset.univ.filter (fun j ↦ colBundle j = q)

lemma colsInBundle_def {h : ℕ} (w : ℕ) (q : Fin h) :
    colsInBundle w q = Finset.univ.filter (fun j ↦ colBundle j = q) := by rfl

@[simp, grind =]
lemma mem_colsInBundle_iff {h w : ℕ} {q : Fin h} {j : Fin (h * w)} :
    j ∈ colsInBundle w q ↔ colBundle j = q := by
  simp [colsInBundle_def]

/-- Bijection between `Fin w` and `colsInBundle w q`. -/
def colsInBundleEquiv {h : ℕ} (w : ℕ) (q : Fin h) :
    Fin w ≃ {j : Fin (h * w) // j ∈ colsInBundle w q} where
  toFun v := ⟨⟨w * q.1 + v.1, by linarith [box_val_lt q v]⟩, by
    rw [mem_colsInBundle_iff]; ext; exact mul_add_div_eq v.2⟩
  invFun j := ⟨j.1.1 % w, Nat.mod_lt _ (pos_w_of_fin j.1)⟩
  left_inv v := by ext; exact mul_add_mod_eq v.2
  right_inv j := by
    rcases j with ⟨j, hj⟩
    rw [mem_colsInBundle_iff] at hj
    have hmul : w * q.1 = w * (j.1 / w) := congrArg (w * Fin.val ·) hj.symm
    ext; dsimp only; rw [hmul]; exact Nat.div_add_mod j.1 w

/-- Each column bundle in a Sudoku of type `(h, w)` contains exactly `w` columns. -/
@[simp]
theorem card_colsInBundle {h : ℕ} (w : ℕ) (q : Fin h) : (colsInBundle w q).card = w := by
  rw [← Fintype.card_coe]
  simpa using (Fintype.card_congr (colsInBundleEquiv w q)).symm

end BundlesAndBoxes

/-! ### Sudoku, partial Sudoku, completions, fractional completions, and density -/

section SudokuPredicates

private lemma sudokuBlockCell_eq_boxCellsEquiv {h w : ℕ} (ℓ : Fin (h * w)) (p : Fin h × Fin w) :
    PaperLib.sudokuBlockCell h w ℓ p = (boxCellsEquiv ℓ p).1 := by
  ext <;> simp [PaperLib.sudokuBlockCell_def, boxCellsEquiv, val_boxRowBundle, val_boxColBundle,
    Nat.mul_comm]

/-- An array `L : Fin (h * w) → Fin (h * w) → Fin (h * w)` is a Sudoku Latin square of type
`(h, w)` when it satisfies the canonical `PaperLib.Combinatorics.Sudoku.Basic` `IsSudoku h w`
predicate. -/
abbrev IsSudoku {h w : ℕ} (L : Fin (h * w) → Fin (h * w) → Fin (h * w)) : Prop :=
  PaperLib.IsSudoku h w L

@[grind =]
lemma isSudoku_iff {h w : ℕ} {L : Fin (h * w) → Fin (h * w) → Fin (h * w)} :
    IsSudoku L ↔ IsLatinSquare L ∧ ∀ ℓ s : Fin (h * w), ∃ p ∈ boxCells ℓ, L p.1 p.2 = s := by
  rw [IsSudoku, PaperLib.isSudoku_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun ℓ ↦ ?_
  have hcard : Fintype.card (Fin h × Fin w) = Fintype.card (Fin (h * w)) := by
    simp [Fintype.card_prod]
  rw [Fintype.bijective_iff_surjective_and_card _ |>.trans (and_iff_left hcard)]
  constructor
  · intro hsurj s
    obtain ⟨p, hp⟩ := hsurj s
    refine ⟨(boxCellsEquiv ℓ p).1, (boxCellsEquiv ℓ p).2, ?_⟩
    simpa [sudokuBlockCell_eq_boxCellsEquiv] using hp
  · intro hex s
    obtain ⟨p, hp, hps⟩ := hex s
    refine ⟨(boxCellsEquiv ℓ).symm ⟨p, hp⟩, ?_⟩
    dsimp only
    rw [sudokuBlockCell_eq_boxCellsEquiv, Equiv.apply_symm_apply]
    exact hps

/-- An `Option`-valued array `S` on `Fin (h * w)` is a partial Sudoku of type `(h, w)` when it
satisfies the canonical `PaperLib.Combinatorics.Sudoku.Basic` `IsPartialSudoku h w`
predicate. -/
abbrev IsPartialSudoku {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  PaperLib.IsPartialSudoku h w S

@[grind =]
lemma isPartialSudoku_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    IsPartialSudoku S ↔
      IsPartialLatinSquare S ∧
        ∀ i₁ j₁ i₂ j₂ s : Fin (h * w),
          sudokuBox i₁ j₁ = sudokuBox i₂ j₂ →
          S i₁ j₁ = some s → S i₂ j₂ = some s → i₁ = i₂ ∧ j₁ = j₂ := by
  rw [IsPartialSudoku, PaperLib.isPartialSudoku_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hblk i₁ j₁ i₂ j₂ s hbox h₁ h₂
    let ℓ := sudokuBox i₁ j₁
    let p₁ := (boxCellsEquiv ℓ).symm ⟨(i₁, j₁), mem_boxCells_iff.mpr rfl⟩
    let p₂ := (boxCellsEquiv ℓ).symm ⟨(i₂, j₂), mem_boxCells_iff.mpr hbox.symm⟩
    have hp₁ : PaperLib.sudokuBlockCell h w ℓ p₁ = (i₁, j₁) := by
      rw [sudokuBlockCell_eq_boxCellsEquiv]
      exact congrArg Subtype.val ((boxCellsEquiv ℓ).apply_symm_apply _)
    have hp₂ : PaperLib.sudokuBlockCell h w ℓ p₂ = (i₂, j₂) := by
      rw [sudokuBlockCell_eq_boxCellsEquiv]
      exact congrArg Subtype.val ((boxCellsEquiv ℓ).apply_symm_apply _)
    have heq := hblk ℓ p₁ p₂ s (by rw [hp₁]; exact h₁) (by rw [hp₂]; exact h₂)
    exact Prod.ext_iff.mp
      (hp₁.symm.trans ((congrArg (PaperLib.sudokuBlockCell h w ℓ) heq).trans hp₂))
  · intro hbox k p₁ p₂ s h₁ h₂
    have hm₁ := (boxCellsEquiv k p₁).2
    have hm₂ := (boxCellsEquiv k p₂).2
    rw [mem_boxCells_iff, ← sudokuBlockCell_eq_boxCellsEquiv] at hm₁ hm₂
    have hij := hbox _ _ _ _ s (hm₁.trans hm₂.symm) h₁ h₂
    have hcell : (boxCellsEquiv k p₁).1 = (boxCellsEquiv k p₂).1 := by
      rw [← sudokuBlockCell_eq_boxCellsEquiv, ← sudokuBlockCell_eq_boxCellsEquiv]
      exact Prod.ext hij.1 hij.2
    exact (boxCellsEquiv k).injective (Subtype.ext hcell)

/-- `L` is an exact Sudoku completion of `S` when `IsSudoku L` and `PartialExtends S L`. -/
def IsSudokuCompletion {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (L : Fin (h * w) → Fin (h * w) → Fin (h * w)) : Prop :=
  IsSudoku L ∧ PartialExtends S L

@[grind =]
lemma isSudokuCompletion_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {L : Fin (h * w) → Fin (h * w) → Fin (h * w)} :
    IsSudokuCompletion S L ↔ IsSudoku L ∧ PartialExtends S L := by rfl

/-- A partial Sudoku `S` has a completion when there exists `L` satisfying
`IsSudokuCompletion S L`. -/
def HasSudokuCompletion {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  ∃ L, IsSudokuCompletion S L

@[grind =]
lemma hasSudokuCompletion_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    HasSudokuCompletion S ↔ ∃ L, IsSudokuCompletion S L := by rfl

/-- A function `f : Fin (h * w) → Fin (h * w) → Fin (h * w) → ℝ` is a fractional completion of a
partial Sudoku `S` when it takes values in `[0, 1]`, assigns `1` to every pre-filled entry of `S`,
and has total weight `1` along every column-symbol, row-symbol, row-column, and box-symbol line. -/
def IsFractionalSudokuCompletion {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (f : Fin (h * w) → Fin (h * w) → Fin (h * w) → ℝ) : Prop :=
  (∀ i j k, 0 ≤ f i j k ∧ f i j k ≤ 1) ∧
  (∀ i j k, S i j = some k → f i j k = 1) ∧
  (∀ j k, ∑ i, f i j k = 1) ∧
  (∀ i k, ∑ j, f i j k = 1) ∧
  (∀ i j, ∑ k, f i j k = 1) ∧
  (∀ ℓ k, ∑ p ∈ boxCells ℓ, f p.1 p.2 k = 1)

@[grind =]
lemma isFractionalSudokuCompletion_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {f : Fin (h * w) → Fin (h * w) → Fin (h * w) → ℝ} :
    IsFractionalSudokuCompletion S f ↔
      (∀ i j k, 0 ≤ f i j k ∧ f i j k ≤ 1) ∧
      (∀ i j k, S i j = some k → f i j k = 1) ∧
      (∀ j k, ∑ i, f i j k = 1) ∧
      (∀ i k, ∑ j, f i j k = 1) ∧
      (∀ i j, ∑ k, f i j k = 1) ∧
      (∀ ℓ k, ∑ p ∈ boxCells ℓ, f p.1 p.2 k = 1) := by rfl

/-- `S` admits a fractional completion when there exists `f` satisfying
`IsFractionalSudokuCompletion S f`. -/
def HasFractionalSudokuCompletion {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  ∃ f, IsFractionalSudokuCompletion S f

@[grind =]
lemma hasFractionalSudokuCompletion_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    HasFractionalSudokuCompletion S ↔ ∃ f, IsFractionalSudokuCompletion S f := by rfl

/-- Filled cells `(i, j)` in box `ℓ` of `S`. -/
def filledCellsInBox {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (ℓ : Fin (h * w)) :
    Finset (Fin (h * w) × Fin (h * w)) :=
  (boxCells ℓ).filter (fun p ↦ (S p.1 p.2).isSome)

lemma filledCellsInBox_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (ℓ : Fin (h * w)) :
    filledCellsInBox S ℓ = (boxCells ℓ).filter (fun p ↦ (S p.1 p.2).isSome) := by rfl

@[grind =]
lemma mem_filledCellsInBox_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {ℓ : Fin (h * w)} {p : Fin (h * w) × Fin (h * w)} :
    p ∈ filledCellsInBox S ℓ ↔ sudokuBox p.1 p.2 = ℓ ∧ S p.1 p.2 ≠ none := by
  simp [filledCellsInBox_def, Option.isSome_iff_ne_none]

/-- Cells `(i, j)` in row bundle `p : Fin w` where symbol `k` occurs in `S`. -/
def symCellsInRowBundle {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (p : Fin w) (k : Fin (h * w)) : Finset (Fin (h * w) × Fin (h * w)) :=
  Finset.univ.filter (fun ij ↦ rowBundle ij.1 = p ∧ S ij.1 ij.2 = some k)

lemma symCellsInRowBundle_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (p : Fin w) (k : Fin (h * w)) :
    symCellsInRowBundle S p k =
      Finset.univ.filter (fun ij ↦ rowBundle ij.1 = p ∧ S ij.1 ij.2 = some k) := by rfl

@[grind =]
lemma mem_symCellsInRowBundle_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {p : Fin w} {k : Fin (h * w)} {ij : Fin (h * w) × Fin (h * w)} :
    ij ∈ symCellsInRowBundle S p k ↔ rowBundle ij.1 = p ∧ S ij.1 ij.2 = some k := by
  simp [symCellsInRowBundle_def]

/-- Cells `(i, j)` in column bundle `q : Fin h` where symbol `k` occurs in `S`. -/
def symCellsInColBundle {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (q : Fin h) (k : Fin (h * w)) : Finset (Fin (h * w) × Fin (h * w)) :=
  Finset.univ.filter (fun ij ↦ colBundle ij.2 = q ∧ S ij.1 ij.2 = some k)

lemma symCellsInColBundle_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (q : Fin h) (k : Fin (h * w)) :
    symCellsInColBundle S q k =
      Finset.univ.filter (fun ij ↦ colBundle ij.2 = q ∧ S ij.1 ij.2 = some k) := by rfl

@[grind =]
lemma mem_symCellsInColBundle_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {q : Fin h} {k : Fin (h * w)} {ij : Fin (h * w) × Fin (h * w)} :
    ij ∈ symCellsInColBundle S q k ↔ colBundle ij.2 = q ∧ S ij.1 ij.2 = some k := by
  simp [symCellsInColBundle_def]

/-- Strengthened $\epsilon$-density for a partial Sudoku `S` of type `(h, w)`: every row, column,
and box has at most $\epsilon h w$ filled cells, every symbol occurs at most $\epsilon h$ times in
any row bundle, and every symbol occurs at most $\epsilon w$ times in any column bundle. -/
def IsEpsDenseSudoku {h w : ℕ} (ε : ℝ)
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  (∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
  (∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
  (∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
  (∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ ε * (h : ℕ)) ∧
  (∀ q k, ((symCellsInColBundle S q k).card : ℝ) ≤ ε * (w : ℕ))

@[grind =]
lemma isEpsDenseSudoku_iff {h w : ℕ} {ε : ℝ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    IsEpsDenseSudoku ε S ↔
      (∀ i, ((filledColsInRow S i).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ j, ((filledRowsInCol S j).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ ε * (h * w : ℕ)) ∧
      (∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ ε * (h : ℕ)) ∧
      (∀ q k, ((symCellsInColBundle S q k).card : ℝ) ≤ ε * (w : ℕ)) := by rfl

end SudokuPredicates

/-! ### Host graph $G_{hw}$, residual graph $G_S$, multigraph $G^*_S$, tiles, and availability -/

section GraphAndTiles

/-- Vertex carrier $V(G_{hw}) = R \sqcup C \sqcup B \sqcup \Sigma$ of the Sudoku host graph. -/
inductive SudokuVertex (h w : ℕ) : Type
  | row (i : Fin (h * w))
  | col (j : Fin (h * w))
  | box (ℓ : Fin (h * w))
  | sym (k : Fin (h * w))
  deriving DecidableEq

/-- Explicit equivalence `SudokuVertex h w ≃ Fin 4 × Fin (h * w)`. -/
def sudokuVertexEquiv (h w : ℕ) : SudokuVertex h w ≃ Fin 4 × Fin (h * w) where
  toFun
    | .row i => (0, i)
    | .col j => (1, j)
    | .box ℓ => (2, ℓ)
    | .sym k => (3, k)
  invFun
    | (0, i) => .row i
    | (1, j) => .col j
    | (2, ℓ) => .box ℓ
    | (3, k) => .sym k
  left_inv v := by cases v <;> rfl
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, a⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => omega

instance instFintypeSudokuVertex (h w : ℕ) : Fintype (SudokuVertex h w) :=
  Fintype.ofEquiv _ (sudokuVertexEquiv h w).symm

/-- Adjacency predicate of the Sudoku host graph $G_{hw}$. -/
@[expose]
def sudokuHostAdj {h w : ℕ} : SudokuVertex h w → SudokuVertex h w → Prop
  | .row _, .col _ | .col _, .row _ => True
  | .row _, .sym _ | .sym _, .row _ => True
  | .col _, .sym _ | .sym _, .col _ => True
  | .box _, .sym _ | .sym _, .box _ => True
  | _, _ => False

instance instDecidableRelSudokuHostAdj (h w : ℕ) : DecidableRel (@sudokuHostAdj h w) :=
  fun u v ↦ by cases u <;> cases v <;> unfold sudokuHostAdj <;> infer_instance

/-- The Sudoku host graph $G_{hw}$ on `4 * (h * w)` vertices with `4 * (h * w)^2` edges. -/
@[expose]
def sudokuHostGraph (h w : ℕ) : SimpleGraph (SudokuVertex h w) where
  Adj := sudokuHostAdj
  symm := ⟨fun u v hadj ↦ by cases u <;> cases v <;> exact hadj⟩
  loopless := ⟨fun u hadj ↦ by cases u <;> exact hadj⟩

instance instDecidableRelSudokuHostGraph (h w : ℕ) : DecidableRel (sudokuHostGraph h w).Adj :=
  instDecidableRelSudokuHostAdj h w

@[simp, grind =]
lemma sudokuHostGraph_adj {h w : ℕ} (u v : SudokuVertex h w) :
    (sudokuHostGraph h w).Adj u v ↔ sudokuHostAdj u v := by rfl

/-- Canonical `4 * (h * w)^2` edge carrier `SudokuEdge h w` indexing the four edge classes
row-column (`rc`), row-symbol (`rs`), column-symbol (`cs`), and box-symbol (`bs`) of $G_{hw}$. -/
inductive SudokuEdge (h w : ℕ) : Type
  | rc (i j : Fin (h * w))
  | rs (i k : Fin (h * w))
  | cs (j k : Fin (h * w))
  | bs (ℓ k : Fin (h * w))
  deriving DecidableEq

/-- Explicit equivalence `SudokuEdge h w ≃ Fin 4 × Fin (h * w) × Fin (h * w)`. -/
def sudokuEdgeProdEquiv (h w : ℕ) :
    SudokuEdge h w ≃ Fin 4 × Fin (h * w) × Fin (h * w) where
  toFun
    | .rc i j => (0, i, j)
    | .rs i k => (1, i, k)
    | .cs j k => (2, j, k)
    | .bs ℓ k => (3, ℓ, k)
  invFun
    | (0, i, j) => .rc i j
    | (1, i, k) => .rs i k
    | (2, j, k) => .cs j k
    | (3, ℓ, k) => .bs ℓ k
  left_inv e := by cases e <;> rfl
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, a, b⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => omega

instance instFintypeSudokuEdge (h w : ℕ) : Fintype (SudokuEdge h w) :=
  Fintype.ofEquiv _ (sudokuEdgeProdEquiv h w).symm

/-- The host graph $G_{hw}$ has exactly $4(hw)^2$ edges. -/
@[simp]
theorem card_sudokuEdge (h w : ℕ) : Fintype.card (SudokuEdge h w) = 4 * (h * w) ^ 2 := by
  rw [Fintype.card_congr (sudokuEdgeProdEquiv h w), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, sq]

/-- Unordered vertex pair in `Sym2 (SudokuVertex h w)` corresponding to `e : SudokuEdge h w`. -/
@[expose]
def SudokuEdge.toSym2 {h w : ℕ} : SudokuEdge h w → Sym2 (SudokuVertex h w)
  | .rc i j => s(.row i, .col j)
  | .rs i k => s(.row i, .sym k)
  | .cs j k => s(.col j, .sym k)
  | .bs ℓ k => s(.box ℓ, .sym k)

@[simp] lemma SudokuEdge.toSym2_rc {h w : ℕ} (i j : Fin (h * w)) :
    (SudokuEdge.rc i j).toSym2 = s(.row i, .col j) := rfl

@[simp] lemma SudokuEdge.toSym2_rs {h w : ℕ} (i k : Fin (h * w)) :
    (SudokuEdge.rs i k).toSym2 = s(.row i, .sym k) := rfl

@[simp] lemma SudokuEdge.toSym2_cs {h w : ℕ} (j k : Fin (h * w)) :
    (SudokuEdge.cs j k).toSym2 = s(.col j, .sym k) := rfl

@[simp] lemma SudokuEdge.toSym2_bs {h w : ℕ} (ℓ k : Fin (h * w)) :
    (SudokuEdge.bs ℓ k).toSym2 = s(.box ℓ, .sym k) := rfl

/-- Distinct edge constructors in `SudokuEdge h w` map to distinct unordered vertex pairs. -/
theorem SudokuEdge.toSym2_injective {h w : ℕ} :
    Function.Injective (@SudokuEdge.toSym2 h w) := by
  intro e₁ e₂ h
  cases e₁ <;> cases e₂ <;> dsimp only [SudokuEdge.toSym2] at h <;>
    rw [Sym2.eq, Sym2.rel_iff'] at h <;> rcases h with h | h
  all_goals
    first
    | (injection h with h₁ h₂; cases h₁; cases h₂; rfl)
    | nomatch h

@[simp, grind =]
lemma SudokuEdge.toSym2_inj {h w : ℕ} {e₁ e₂ : SudokuEdge h w} :
    e₁.toSym2 = e₂.toSym2 ↔ e₁ = e₂ := by
  exact SudokuEdge.toSym2_injective.eq_iff

@[simp]
lemma SudokuEdge.toSym2_mem_edgeSet {h w : ℕ} (e : SudokuEdge h w) :
    e.toSym2 ∈ (sudokuHostGraph h w).edgeSet := by
  cases e <;> simp [SudokuEdge.toSym2, sudokuHostAdj]

/-- Bijection between `SudokuEdge h w` and `(sudokuHostGraph h w).edgeSet`. -/
noncomputable def sudokuEdgeEquiv (h w : ℕ) : SudokuEdge h w ≃ (sudokuHostGraph h w).edgeSet :=
  Equiv.ofBijective (fun e ↦ ⟨e.toSym2, e.toSym2_mem_edgeSet⟩) ⟨by
    intro e₁ e₂ h
    exact SudokuEdge.toSym2_injective (congrArg Subtype.val h), by
    rintro ⟨e, he⟩
    refine Sym2.ind (fun u v he ↦ ?_) e he
    simp only [SimpleGraph.mem_edgeSet, sudokuHostGraph_adj] at he
    rcases u with i | j | ℓ | k <;> rcases v with i' | j' | ℓ' | k'
    · contradiction
    · exact ⟨.rc i j', rfl⟩
    · contradiction
    · exact ⟨.rs i k', rfl⟩
    · exact ⟨.rc i' j, Subtype.ext Sym2.eq_swap⟩
    · contradiction
    · contradiction
    · exact ⟨.cs j k', rfl⟩
    · contradiction
    · contradiction
    · contradiction
    · exact ⟨.bs ℓ k', rfl⟩
    · exact ⟨.rs i' k, Subtype.ext Sym2.eq_swap⟩
    · exact ⟨.cs j' k, Subtype.ext Sym2.eq_swap⟩
    · exact ⟨.bs ℓ' k, Subtype.ext Sym2.eq_swap⟩
    · contradiction⟩

@[simp]
lemma val_sudokuEdgeEquiv {h w : ℕ} (e : SudokuEdge h w) :
    ((sudokuEdgeEquiv h w e : (sudokuHostGraph h w).edgeSet) : Sym2 (SudokuVertex h w)) =
      e.toSym2 := by
  rfl

/-- Whether an edge `e : SudokuEdge h w` remains present in the residual graph $G_S$ of a partial
Sudoku `S`. -/
@[expose]
def isResidualEdge {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : SudokuEdge h w → Prop
  | .rc i j => S i j = none
  | .rs i k => ∀ j, S i j ≠ some k
  | .cs j k => ∀ i, S i j ≠ some k
  | .bs ℓ k => ∀ p ∈ boxCells ℓ, S p.1 p.2 ≠ some k

instance instDecidablePredIsResidualEdge {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    DecidablePred (isResidualEdge S) := fun e ↦ by
  cases e <;> unfold isResidualEdge <;> infer_instance

@[simp, grind =]
lemma isResidualEdge_rc {h w : ℕ} {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (i j : Fin (h * w)) : isResidualEdge S (.rc i j) ↔ S i j = none := by rfl

@[grind =]
lemma isResidualEdge_rs {h w : ℕ} {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (i k : Fin (h * w)) : isResidualEdge S (.rs i k) ↔ ∀ j, S i j ≠ some k := by rfl

@[grind =]
lemma isResidualEdge_cs {h w : ℕ} {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (j k : Fin (h * w)) : isResidualEdge S (.cs j k) ↔ ∀ i, S i j ≠ some k := by rfl

@[grind =]
lemma isResidualEdge_bs {h w : ℕ} {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (ℓ k : Fin (h * w)) :
    isResidualEdge S (.bs ℓ k) ↔ ∀ p ∈ boxCells ℓ, S p.1 p.2 ≠ some k := by rfl

/-- Finite set of residual edges $E(G_S) \subseteq E(G_{hw})$ as elements of `SudokuEdge h w`. -/
def residualEdgeFinset {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Finset (SudokuEdge h w) :=
  Finset.univ.filter (isResidualEdge S)

lemma residualEdgeFinset_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    residualEdgeFinset S = Finset.univ.filter (isResidualEdge S) := by rfl

@[simp, grind =]
lemma mem_residualEdgeFinset_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {e : SudokuEdge h w} :
    e ∈ residualEdgeFinset S ↔ isResidualEdge S e := by
  simp [residualEdgeFinset_def]

/-- Residual graph $G_S \le G_{hw}$ obtained by deleting the edges of tiles of filled entries in
`S`. -/
@[expose]
def sudokuResidualGraph {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : SimpleGraph (SudokuVertex h w) where
  Adj u v := ∃ e ∈ residualEdgeFinset S, e.toSym2 = s(u, v)
  symm := ⟨fun _ _ ⟨e, he, hsym⟩ ↦ ⟨e, he, hsym.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨e, _, hsym⟩ ↦ (sudokuHostGraph h w).loopless.irrefl u
    (by simpa [hsym] using e.toSym2_mem_edgeSet)⟩

instance instDecidableRelSudokuResidualGraph {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    DecidableRel (sudokuResidualGraph S).Adj := fun u v ↦ by
  unfold sudokuResidualGraph; infer_instance

@[grind =]
lemma sudokuResidualGraph_adj_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {u v : SudokuVertex h w} :
    (sudokuResidualGraph S).Adj u v ↔ ∃ e ∈ residualEdgeFinset S, e.toSym2 = s(u, v) := by rfl

/-- A tile `(i, j, k)` in $T(G_{hw})$ representing symbol `k` placed in cell `(i, j)` (and box
`sudokuBox i j`). -/
abbrev SudokuTile (h w : ℕ) : Type := Fin (h * w) × Fin (h * w) × Fin (h * w)

/-- The four edges `{r_i c_j, r_i s_k, c_j s_k, b_{box(i,j)} s_k}` of a tile `t = (i, j, k)`. -/
def tileEdges {h w : ℕ} (t : SudokuTile h w) : Finset (SudokuEdge h w) :=
  {.rc t.1 t.2.1, .rs t.1 t.2.2, .cs t.2.1 t.2.2, .bs (sudokuBox t.1 t.2.1) t.2.2}

lemma tileEdges_def {h w : ℕ} (t : SudokuTile h w) :
    tileEdges t =
      {.rc t.1 t.2.1, .rs t.1 t.2.2, .cs t.2.1 t.2.2, .bs (sudokuBox t.1 t.2.1) t.2.2} := by rfl

@[simp, grind =]
lemma mem_tileEdges_iff {h w : ℕ} {t : SudokuTile h w} {e : SudokuEdge h w} :
    e ∈ tileEdges t ↔
      e = .rc t.1 t.2.1 ∨ e = .rs t.1 t.2.2 ∨ e = .cs t.2.1 t.2.2 ∨
        e = .bs (sudokuBox t.1 t.2.1) t.2.2 := by
  simp [tileEdges_def]

/-- Every tile `t : SudokuTile h w` has exactly `4` distinct host-graph edges. -/
@[simp]
theorem card_tileEdges {h w : ℕ} (t : SudokuTile h w) : (tileEdges t).card = 4 := by
  rw [tileEdges_def]
  simp

/-- Available tiles $T(G_S) \subseteq T(G_{hw})$ whose four edges all belong to $G_S$. -/
def availTiles {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Finset (SudokuTile h w) :=
  Finset.univ.filter (fun t ↦ tileEdges t ⊆ residualEdgeFinset S)

lemma availTiles_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    availTiles S = Finset.univ.filter (fun t ↦ tileEdges t ⊆ residualEdgeFinset S) := by rfl

@[simp, grind =]
lemma mem_availTiles_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {t : SudokuTile h w} :
    t ∈ availTiles S ↔ tileEdges t ⊆ residualEdgeFinset S := by
  simp [availTiles_def]

/-- A set `𝓣 : Finset (SudokuTile h w)` is an edge-decomposition of $G_S$ into tiles when every
`t ∈ 𝓣` belongs to $T(G_S)$ and every residual edge `e ∈ E(G_S)` lies in a unique tile of `𝓣`. -/
def IsTileDecomposition {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (𝓣 : Finset (SudokuTile h w)) : Prop :=
  𝓣 ⊆ availTiles S ∧ ∀ e ∈ residualEdgeFinset S, ∃! t, t ∈ 𝓣 ∧ e ∈ tileEdges t

@[grind =]
lemma isTileDecomposition_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {𝓣 : Finset (SudokuTile h w)} :
    IsTileDecomposition S 𝓣 ↔
      𝓣 ⊆ availTiles S ∧ ∀ e ∈ residualEdgeFinset S, ∃! t, t ∈ 𝓣 ∧ e ∈ tileEdges t := by rfl

/-- $G_S$ admits an edge-decomposition into tiles. -/
def HasTileDecomposition {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  ∃ 𝓣, IsTileDecomposition S 𝓣

@[grind =]
lemma hasTileDecomposition_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    HasTileDecomposition S ↔ ∃ 𝓣, IsTileDecomposition S 𝓣 := by rfl

/-- Edge multiplicity of unordered vertex pair `e : Sym2 (SudokuVertex h w)` in the multigraph
$G^*_S$ obtained from $G^*_{hw}$ by removing the $4$-cliques of filled cells in `S`. -/
def sudokuStarMult {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Sym2 (SudokuVertex h w) → ℕ :=
  Sym2.lift
    ⟨fun u v ↦ match u, v with
      | .row i, .col j | .col j, .row i => if S i j = none then 1 else 0
      | .row i, .sym k | .sym k, .row i => if ∀ j, S i j ≠ some k then 1 else 0
      | .col j, .sym k | .sym k, .col j => if ∀ i, S i j ≠ some k then 1 else 0
      | .box ℓ, .sym k | .sym k, .box ℓ => if ∀ p ∈ boxCells ℓ, S p.1 p.2 ≠ some k then 1 else 0
      | .row i, .box ℓ | .box ℓ, .row i =>
          ((boxCells ℓ).filter (fun p ↦ p.1 = i ∧ S p.1 p.2 = none)).card
      | .col j, .box ℓ | .box ℓ, .col j =>
          ((boxCells ℓ).filter (fun p ↦ p.2 = j ∧ S p.1 p.2 = none)).card
      | _, _ => 0,
     fun u v ↦ by cases u <;> cases v <;> rfl⟩

@[simp]
lemma sudokuStarMult_row_col {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (i j : Fin (h * w)) :
    sudokuStarMult S s(.row i, .col j) = if S i j = none then 1 else 0 := by rfl

@[simp]
lemma sudokuStarMult_row_sym {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (i k : Fin (h * w)) :
    sudokuStarMult S s(.row i, .sym k) = if ∀ j, S i j ≠ some k then 1 else 0 := by rfl

@[simp]
lemma sudokuStarMult_col_sym {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (j k : Fin (h * w)) :
    sudokuStarMult S s(.col j, .sym k) = if ∀ i, S i j ≠ some k then 1 else 0 := by rfl

@[simp]
lemma sudokuStarMult_box_sym {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (ℓ k : Fin (h * w)) :
    sudokuStarMult S s(.box ℓ, .sym k) =
      if ∀ p ∈ boxCells ℓ, S p.1 p.2 ≠ some k then 1 else 0 := by rfl

@[simp]
lemma sudokuStarMult_row_box {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (i ℓ : Fin (h * w)) :
    sudokuStarMult S s(.row i, .box ℓ) =
      ((boxCells ℓ).filter (fun p ↦ p.1 = i ∧ S p.1 p.2 = none)).card := by rfl

@[simp]
lemma sudokuStarMult_col_box {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (j ℓ : Fin (h * w)) :
    sudokuStarMult S s(.col j, .box ℓ) =
      ((boxCells ℓ).filter (fun p ↦ p.2 = j ∧ S p.1 p.2 = none)).card := by rfl

@[simp]
lemma sudokuStarMult_row_row {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (i₁ i₂ : Fin (h * w)) :
    sudokuStarMult S s(.row i₁, .row i₂) = 0 := by rfl

@[simp]
lemma sudokuStarMult_col_col {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (j₁ j₂ : Fin (h * w)) :
    sudokuStarMult S s(.col j₁, .col j₂) = 0 := by rfl

@[simp]
lemma sudokuStarMult_box_box {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (ℓ₁ ℓ₂ : Fin (h * w)) :
    sudokuStarMult S s(.box ℓ₁, .box ℓ₂) = 0 := by rfl

@[simp]
lemma sudokuStarMult_sym_sym {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (k₁ k₂ : Fin (h * w)) :
    sudokuStarMult S s(.sym k₁, .sym k₂) = 0 := by rfl

/-- A collection `𝓚 : Finset (Finset (SudokuVertex h w))` of $4$-vertex subsets is a
$K_4$-decomposition of the multigraph $G^*_S$ when every `Q ∈ 𝓚` has size `4` and for every pair
of distinct vertices `u ≠ v`, the number of `Q ∈ 𝓚` containing `{u, v}` equals
`sudokuStarMult S s(u, v)`. -/
def IsK4MultigraphDecomp {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (𝓚 : Finset (Finset (SudokuVertex h w))) : Prop :=
  (∀ Q ∈ 𝓚, Q.card = 4) ∧
    ∀ u v : SudokuVertex h w, u ≠ v →
      (𝓚.filter (fun Q ↦ u ∈ Q ∧ v ∈ Q)).card = sudokuStarMult S s(u, v)

@[grind =]
lemma isK4MultigraphDecomp_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {𝓚 : Finset (Finset (SudokuVertex h w))} :
    IsK4MultigraphDecomp S 𝓚 ↔
      (∀ Q ∈ 𝓚, Q.card = 4) ∧
        ∀ u v : SudokuVertex h w, u ≠ v →
          (𝓚.filter (fun Q ↦ u ∈ Q ∧ v ∈ Q)).card = sudokuStarMult S s(u, v) := by rfl

/-- The multigraph $G^*_S$ admits a $K_4$-decomposition. -/
def HasK4MultigraphDecomp {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  ∃ 𝓚, IsK4MultigraphDecomp S 𝓚

@[grind =]
lemma hasK4MultigraphDecomp_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    HasK4MultigraphDecomp S ↔ ∃ 𝓚, IsK4MultigraphDecomp S 𝓚 := by rfl

/-- Availability property with threshold `α` (`1 - δ` in the source): every residual edge
`e ∈ E(G_S)` lies in at least `α * (h * w)` available tiles in `T(G_S)`. -/
def HasAvailability {h w : ℕ} (α : ℝ)
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  ∀ e ∈ residualEdgeFinset S,
    α * (h * w : ℕ) ≤ (((availTiles S).filter (fun t ↦ e ∈ tileEdges t)).card : ℝ)

@[grind =]
lemma hasAvailability_iff {h w : ℕ} {α : ℝ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    HasAvailability α S ↔
      ∀ e ∈ residualEdgeFinset S,
        α * (h * w : ℕ) ≤ (((availTiles S).filter (fun t ↦ e ∈ tileEdges t)).card : ℝ) := by rfl

end GraphAndTiles

/-! ### Incidence matrices $W$, $W_S$ and normal matrices $M$, $M_S$ -/

section LinearSystemMatrices

/-- The `4n^2 × n^3` `{0, 1}` edge-versus-tile incidence matrix $W$ of the empty Sudoku of type
`(h, w)`. -/
def tileIncidenceMatrix (h w : ℕ) : Matrix (SudokuEdge h w) (SudokuTile h w) ℝ :=
  Matrix.of fun e t ↦ if e ∈ tileEdges t then 1 else 0

lemma tileIncidenceMatrix_def (h w : ℕ) :
    tileIncidenceMatrix h w = Matrix.of fun e t ↦ if e ∈ tileEdges t then 1 else 0 := by rfl

@[grind =]
lemma tileIncidenceMatrix_apply {h w : ℕ} (e : SudokuEdge h w) (t : SudokuTile h w) :
    tileIncidenceMatrix h w e t = if e ∈ tileEdges t then 1 else 0 := by rfl

/-- Square `4n^2 × 4n^2` normal coefficient matrix $M = W W^\top$ of the empty Sudoku. -/
def normalMatrix (h w : ℕ) : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  tileIncidenceMatrix h w * (tileIncidenceMatrix h w)ᵀ

lemma normalMatrix_def (h w : ℕ) :
    normalMatrix h w = tileIncidenceMatrix h w * (tileIncidenceMatrix h w)ᵀ := by rfl

/-- The normal matrix $M = W W^\top$ is symmetric. -/
@[simp]
theorem transpose_normalMatrix (h w : ℕ) : (normalMatrix h w)ᵀ = normalMatrix h w := by
  rw [normalMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Entry $M(e, f)$ equals the number of tiles in $T(G_{hw})$ containing both `e` and `f`. -/
theorem normalMatrix_apply {h w : ℕ} (e f : SudokuEdge h w) :
    normalMatrix h w e f =
      (((Finset.univ : Finset (SudokuTile h w)).filter
        (fun t ↦ e ∈ tileEdges t ∧ f ∈ tileEdges t)).card : ℝ) := by
  rw [normalMatrix_def, Matrix.mul_apply, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases he : e ∈ tileEdges t <;> by_cases hf : f ∈ tileEdges t <;>
    simp [tileIncidenceMatrix_apply, he, hf]

/-- Residual `{0, 1}` incidence matrix $W_S$ of residual edges `residualEdgeFinset S` versus
available tiles `availTiles S`. -/
def residualIncidenceMatrix {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (residualEdgeFinset S) (availTiles S) ℝ :=
  Matrix.of fun e t ↦ if e.1 ∈ tileEdges t.1 then 1 else 0

lemma residualIncidenceMatrix_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    residualIncidenceMatrix S = Matrix.of fun e t ↦ if e.1 ∈ tileEdges t.1 then 1 else 0 := by rfl

@[grind =]
lemma residualIncidenceMatrix_apply {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e : residualEdgeFinset S) (t : availTiles S) :
    residualIncidenceMatrix S e t = if e.1 ∈ tileEdges t.1 then 1 else 0 := by rfl

/-- Residual normal matrix $M_S = W_S W_S^\top$ indexed by `residualEdgeFinset S`. -/
def residualNormalMatrix {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (residualEdgeFinset S) (residualEdgeFinset S) ℝ :=
  residualIncidenceMatrix S * (residualIncidenceMatrix S)ᵀ

lemma residualNormalMatrix_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    residualNormalMatrix S = residualIncidenceMatrix S * (residualIncidenceMatrix S)ᵀ := by rfl

/-- The residual normal matrix $M_S = W_S W_S^\top$ is symmetric. -/
@[simp]
theorem transpose_residualNormalMatrix {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    (residualNormalMatrix S)ᵀ = residualNormalMatrix S := by
  rw [residualNormalMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Entry $M_S(e, f)$ equals the number of available tiles in $T(G_S)$ containing both `e` and
`f`. -/
theorem residualNormalMatrix_apply {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e f : residualEdgeFinset S) :
    residualNormalMatrix S e f =
      (((availTiles S).filter (fun t ↦ e.1 ∈ tileEdges t ∧ f.1 ∈ tileEdges t)).card : ℝ) := by
  rw [residualNormalMatrix_def, Matrix.mul_apply, Finset.card_filter]
  push_cast
  rw [← Finset.sum_coe_sort (availTiles S)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases he : e.1 ∈ tileEdges t.1 <;> by_cases hf : f.1 ∈ tileEdges t.1 <;>
    simp [residualIncidenceMatrix_apply, he, hf]

end LinearSystemMatrices

end Papers.arxiv_2310_15279
