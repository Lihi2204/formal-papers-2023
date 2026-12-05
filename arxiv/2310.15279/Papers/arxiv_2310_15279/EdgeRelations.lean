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
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Relations and Table 2 Degrees for Rectangular-Box Sudoku

Foundational definitions for the 69-relation coherent configuration on Sudoku host-graph edges
(`arXiv:2310.15279v3`, Figure 3, Table 2), under standard Lean axioms:
- `SudokuEdge.edgeType`, `eqBit`, `rowRel`, `colRel`, `boxRel`, and 0-indexed `edgeRelIdx`
  (`r : Fin 69` = $R_{r.1 + 1}$ in Figure 3).
- `edgeRel`, `edgeRel_nonempty`, `edgeRelAdj`, `sudokuAdjacencyAlgebra`, and
  `edgeRelAdj_mem_sudokuAdjacencyAlgebra`.
- Coordinate equivalences `boxProdEquiv`, `colProdEquiv`, `EdgeCoord`, `edgeCoordEquiv`,
  structured code `RelCode`, `coordRelCode`, and shared filter-counting helpers
  `card_filter_congr`, `card_filter_equiv`, `card_filter_prod`.
- Table 2 degrees `edgeRelSourceType`, `edgeRelDegree`, `edgeRelDegree_pos`,
  `card_edgeRel_row_eq`, and `sum_edgeRelAdj_row`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### The 69 Sudoku edge relations -/

/-- Edge class index in `Fin 4` of a Sudoku host-graph edge (`0` for `rc`, `1` for `rs`,
`2` for `cs`, `3` for `bs`). -/
@[expose]
def SudokuEdge.edgeType {h w : ℕ} : SudokuEdge h w → Fin 4
  | .rc _ _ => 0 | .rs _ _ => 1 | .cs _ _ => 2 | .bs _ _ => 3
@[simp, grind =] lemma SudokuEdge.edgeType_rc {h w : ℕ} (i j : Fin (h * w)) :
    (SudokuEdge.rc i j).edgeType = 0 := by rfl
@[simp, grind =] lemma SudokuEdge.edgeType_rs {h w : ℕ} (i k : Fin (h * w)) :
    (SudokuEdge.rs i k).edgeType = 1 := by rfl
@[simp, grind =] lemma SudokuEdge.edgeType_cs {h w : ℕ} (j k : Fin (h * w)) :
    (SudokuEdge.cs j k).edgeType = 2 := by rfl
@[simp, grind =] lemma SudokuEdge.edgeType_bs {h w : ℕ} (ℓ k : Fin (h * w)) :
    (SudokuEdge.bs ℓ k).edgeType = 3 := by rfl
/-- Indicator in `Fin 2` equal to `0` when `x = y` and `1` when `x ≠ y`. -/
@[expose]
def eqBit {α : Type*} [DecidableEq α] (x y : α) : Fin 2 := if x = y then 0 else 1
lemma eqBit_def {α : Type*} [DecidableEq α] (x y : α) :
    eqBit x y = if x = y then 0 else 1 := by rfl
/-- Symmetry of `eqBit`. -/
lemma eqBit_symm {α : Type*} [DecidableEq α] (x y : α) : eqBit x y = eqBit y x := by
  simp [eqBit, eq_comm]
/-- Invariance of `eqBit` under permutations. -/
lemma eqBit_perm {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (x y : α) :
    eqBit (π x) (π y) = eqBit x y := by simp [eqBit]
/-- Row-index relation code (`0`: equal, `1`: distinct in same row bundle, `2`: distinct). -/
@[expose]
def rowRel {h w : ℕ} (i₁ i₂ : Fin (h * w)) : Fin 3 :=
  if i₁ = i₂ then 0 else if rowBundle i₁ = rowBundle i₂ then 1 else 2
lemma rowRel_def {h w : ℕ} (i₁ i₂ : Fin (h * w)) :
    rowRel i₁ i₂ = if i₁ = i₂ then 0 else if rowBundle i₁ = rowBundle i₂ then 1 else 2 := rfl
/-- Column-index relation code (`0`: equal, `1`: distinct in same col bundle, `2`: distinct). -/
@[expose]
def colRel {h w : ℕ} (j₁ j₂ : Fin (h * w)) : Fin 3 :=
  if j₁ = j₂ then 0 else if colBundle j₁ = colBundle j₂ then 1 else 2
lemma colRel_def {h w : ℕ} (j₁ j₂ : Fin (h * w)) :
    colRel j₁ j₂ = if j₁ = j₂ then 0 else if colBundle j₁ = colBundle j₂ then 1 else 2 := rfl
/-- Box-index relation code (`0`: `≍`, `1`: `⌣`, `2`: `⌢`, `3`: `≭`). -/
@[expose]
def boxRel {h w : ℕ} (ℓ₁ ℓ₂ : Fin (h * w)) : Fin 4 :=
  if ℓ₁ = ℓ₂ then 0 else if boxRowBundle ℓ₁ = boxRowBundle ℓ₂ then 1
  else if boxColBundle ℓ₁ = boxColBundle ℓ₂ then 2 else 3
lemma boxRel_def {h w : ℕ} (ℓ₁ ℓ₂ : Fin (h * w)) :
    boxRel ℓ₁ ℓ₂ = if ℓ₁ = ℓ₂ then 0 else if boxRowBundle ℓ₁ = boxRowBundle ℓ₂ then 1
      else if boxColBundle ℓ₁ = boxColBundle ℓ₂ then 2 else 3 := by rfl
/-- Classifier assigning each ordered pair `(e₁, e₂)` of edges of $G_{hw}$ its 0-indexed relation
`r : Fin 69` (corresponding to $R_{r.1 + 1}$ in Figure 3). -/
@[expose]
def edgeRelIdx {h w : ℕ} (e₁ e₂ : SudokuEdge h w) : Fin 69 :=
  match e₁, e₂ with
  | .rc i₁ j₁, .rc i₂ j₂ => ⟨3 * (rowRel i₁ i₂).1 + (colRel j₁ j₂).1, by omega⟩
  | .rc i₁ _, .rs i₂ _ => ⟨9 + (rowRel i₁ i₂).1, by omega⟩
  | .rs i₁ _, .rc i₂ _ => ⟨12 + (rowRel i₁ i₂).1, by omega⟩
  | .rs i₁ k₁, .rs i₂ k₂ => ⟨15 + 2 * (rowRel i₁ i₂).1 + (eqBit k₁ k₂).1, by omega⟩
  | .rc _ j₁, .cs j₂ _ => ⟨21 + (colRel j₁ j₂).1, by omega⟩
  | .cs j₁ _, .rc _ j₂ => ⟨24 + (colRel j₁ j₂).1, by omega⟩
  | .rs _ k₁, .cs _ k₂ => ⟨27 + (eqBit k₁ k₂).1, by omega⟩
  | .cs _ k₁, .rs _ k₂ => ⟨29 + (eqBit k₁ k₂).1, by omega⟩
  | .cs j₁ k₁, .cs j₂ k₂ => ⟨31 + 2 * (colRel j₁ j₂).1 + (eqBit k₁ k₂).1, by omega⟩
  | .rc i₁ j₁, .bs ℓ₂ _ => ⟨37 + (boxRel (sudokuBox i₁ j₁) ℓ₂).1, by omega⟩
  | .bs ℓ₁ _, .rc i₂ j₂ => ⟨41 + (boxRel ℓ₁ (sudokuBox i₂ j₂)).1, by omega⟩
  | .rs i₁ k₁, .bs ℓ₂ k₂ =>
      ⟨45 + 2 * (eqBit (rowBundle i₁) (boxRowBundle ℓ₂)).1 + (eqBit k₁ k₂).1, by omega⟩
  | .bs ℓ₁ k₁, .rs i₂ k₂ =>
      ⟨49 + 2 * (eqBit (boxRowBundle ℓ₁) (rowBundle i₂)).1 + (eqBit k₁ k₂).1, by omega⟩
  | .cs j₁ k₁, .bs ℓ₂ k₂ =>
      ⟨53 + 2 * (eqBit (colBundle j₁) (boxColBundle ℓ₂)).1 + (eqBit k₁ k₂).1, by omega⟩
  | .bs ℓ₁ k₁, .cs j₂ k₂ =>
      ⟨57 + 2 * (eqBit (boxColBundle ℓ₁) (colBundle j₂)).1 + (eqBit k₁ k₂).1, by omega⟩
  | .bs ℓ₁ k₁, .bs ℓ₂ k₂ => ⟨61 + 2 * (boxRel ℓ₁ ℓ₂).1 + (eqBit k₁ k₂).1, by omega⟩
@[simp] lemma edgeRelIdx_rc_rc {h w : ℕ} (i₁ j₁ i₂ j₂ : Fin (h * w)) :
    edgeRelIdx (.rc i₁ j₁) (.rc i₂ j₂) =
      ⟨3 * (rowRel i₁ i₂).1 + (colRel j₁ j₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_rc_rs {h w : ℕ} (i₁ j₁ i₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.rc i₁ j₁) (.rs i₂ k₂) = ⟨9 + (rowRel i₁ i₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_rs_rc {h w : ℕ} (i₁ k₁ i₂ j₂ : Fin (h * w)) :
    edgeRelIdx (.rs i₁ k₁) (.rc i₂ j₂) = ⟨12 + (rowRel i₁ i₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_rs_rs {h w : ℕ} (i₁ k₁ i₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.rs i₁ k₁) (.rs i₂ k₂) =
      ⟨15 + 2 * (rowRel i₁ i₂).1 + (eqBit k₁ k₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_rc_cs {h w : ℕ} (i₁ j₁ j₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.rc i₁ j₁) (.cs j₂ k₂) = ⟨21 + (colRel j₁ j₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_cs_rc {h w : ℕ} (j₁ k₁ i₂ j₂ : Fin (h * w)) :
    edgeRelIdx (.cs j₁ k₁) (.rc i₂ j₂) = ⟨24 + (colRel j₁ j₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_rs_cs {h w : ℕ} (i₁ k₁ j₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.rs i₁ k₁) (.cs j₂ k₂) = ⟨27 + (eqBit k₁ k₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_cs_rs {h w : ℕ} (j₁ k₁ i₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.cs j₁ k₁) (.rs i₂ k₂) = ⟨29 + (eqBit k₁ k₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_cs_cs {h w : ℕ} (j₁ k₁ j₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.cs j₁ k₁) (.cs j₂ k₂) =
      ⟨31 + 2 * (colRel j₁ j₂).1 + (eqBit k₁ k₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_rc_bs {h w : ℕ} (i₁ j₁ ℓ₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.rc i₁ j₁) (.bs ℓ₂ k₂) = ⟨37 + (boxRel (sudokuBox i₁ j₁) ℓ₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_bs_rc {h w : ℕ} (ℓ₁ k₁ i₂ j₂ : Fin (h * w)) :
    edgeRelIdx (.bs ℓ₁ k₁) (.rc i₂ j₂) = ⟨41 + (boxRel ℓ₁ (sudokuBox i₂ j₂)).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_rs_bs {h w : ℕ} (i₁ k₁ ℓ₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.rs i₁ k₁) (.bs ℓ₂ k₂) =
      ⟨45 + 2 * (eqBit (rowBundle i₁) (boxRowBundle ℓ₂)).1 + (eqBit k₁ k₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_bs_rs {h w : ℕ} (ℓ₁ k₁ i₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.bs ℓ₁ k₁) (.rs i₂ k₂) =
      ⟨49 + 2 * (eqBit (boxRowBundle ℓ₁) (rowBundle i₂)).1 + (eqBit k₁ k₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_cs_bs {h w : ℕ} (j₁ k₁ ℓ₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.cs j₁ k₁) (.bs ℓ₂ k₂) =
      ⟨53 + 2 * (eqBit (colBundle j₁) (boxColBundle ℓ₂)).1 + (eqBit k₁ k₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_bs_cs {h w : ℕ} (ℓ₁ k₁ j₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.bs ℓ₁ k₁) (.cs j₂ k₂) =
      ⟨57 + 2 * (eqBit (boxColBundle ℓ₁) (colBundle j₂)).1 + (eqBit k₁ k₂).1, by omega⟩ := rfl
@[simp] lemma edgeRelIdx_bs_bs {h w : ℕ} (ℓ₁ k₁ ℓ₂ k₂ : Fin (h * w)) :
    edgeRelIdx (.bs ℓ₁ k₁) (.bs ℓ₂ k₂) =
      ⟨61 + 2 * (boxRel ℓ₁ ℓ₂).1 + (eqBit k₁ k₂).1, by omega⟩ := rfl
/-- The `r`-th relation $R_{r.1 + 1} \subseteq E(G_{hw}) \times E(G_{hw})$ on Sudoku edges. -/
def edgeRel (h w : ℕ) (r : Fin 69) : Set (SudokuEdge h w × SudokuEdge h w) :=
  {p | edgeRelIdx p.1 p.2 = r}
lemma edgeRel_def (h w : ℕ) (r : Fin 69) : edgeRel h w r = {p | edgeRelIdx p.1 p.2 = r} := by rfl
@[simp, grind =] lemma mem_edgeRel_iff {h w : ℕ} {r : Fin 69}
    {p : SudokuEdge h w × SudokuEdge h w} : p ∈ edgeRel h w r ↔ edgeRelIdx p.1 p.2 = r := by rfl
/-- The `{0, 1}` adjacency matrix $A_{r.1 + 1}$ of relation `edgeRel h w r`. -/
def edgeRelAdj (h w : ℕ) (r : Fin 69) : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.of fun e₁ e₂ ↦ if edgeRelIdx e₁ e₂ = r then 1 else 0
lemma edgeRelAdj_def (h w : ℕ) (r : Fin 69) :
    edgeRelAdj h w r = Matrix.of fun e₁ e₂ ↦ if edgeRelIdx e₁ e₂ = r then 1 else 0 := by rfl
@[simp, grind =] lemma edgeRelAdj_apply {h w : ℕ} (r : Fin 69) (e₁ e₂ : SudokuEdge h w) :
    edgeRelAdj h w r e₁ e₂ = if edgeRelIdx e₁ e₂ = r then 1 else 0 := by rfl
/-- The real Sudoku adjacency algebra $\mathfrak{A} = \mathrm{span}_{\mathbb{R}}\{A_1, \dots,
A_{69}\}$. -/
def sudokuAdjacencyAlgebra (h w : ℕ) :
    Submodule ℝ (Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) :=
  Submodule.span ℝ (Set.range (edgeRelAdj h w))
lemma sudokuAdjacencyAlgebra_def (h w : ℕ) :
    sudokuAdjacencyAlgebra h w = Submodule.span ℝ (Set.range (edgeRelAdj h w)) := by rfl
lemma edgeRelAdj_mem_sudokuAdjacencyAlgebra (h w : ℕ) (r : Fin 69) :
    edgeRelAdj h w r ∈ sudokuAdjacencyAlgebra h w := by exact Submodule.subset_span ⟨r, rfl⟩

/-! ### Coordinate equivalences, structured relation codes, and Table 2 degrees -/

private lemma mul_add_div_lt {m a b : ℕ} (hb : b < m) : (m * a + b) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.zero_le b |>.trans_lt hb),
    Nat.div_eq_of_lt hb, Nat.zero_add]

/-- Box-product coordinate equivalence `Fin (h * w) ≃ Fin w × Fin h` splitting by box row and
column bundle. -/
@[expose]
def boxProdEquiv (h w : ℕ) : Fin (h * w) ≃ Fin w × Fin h where
  toFun ℓ := (boxRowBundle ℓ, boxColBundle ℓ)
  invFun pq := ⟨h * pq.1.1 + pq.2.1, by nlinarith [pq.1.2, pq.2.2]⟩
  left_inv ℓ := by ext; simp [val_boxRowBundle, val_boxColBundle, Nat.div_add_mod]
  right_inv pq := by
    ext <;> simp [val_boxRowBundle, val_boxColBundle, mul_add_div_lt pq.2.2,
      Nat.mod_eq_of_lt pq.2.2]
lemma boxProdEquiv_apply (h w : ℕ) (ℓ : Fin (h * w)) :
    boxProdEquiv h w ℓ = (boxRowBundle ℓ, boxColBundle ℓ) := rfl
/-- Column-product coordinate equivalence `Fin (h * w) ≃ Fin w × Fin h` splitting by offset
within column bundle and column bundle. -/
@[expose]
def colProdEquiv (h w : ℕ) : Fin (h * w) ≃ Fin w × Fin h where
  toFun j := (⟨j.1 % w, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hw0 ↦ by
    subst hw0; rw [Nat.mul_zero] at j; exact j.elim0)⟩, colBundle j)
  invFun pq := ⟨w * pq.2.1 + pq.1.1, by nlinarith [pq.1.2, pq.2.2]⟩
  left_inv j := by ext; simp [val_colBundle, Nat.div_add_mod]
  right_inv pq := by ext <;> simp [val_colBundle, mul_add_div_lt pq.1.2, Nat.mod_eq_of_lt pq.1.2]
lemma colProdEquiv_snd {h w : ℕ} (j : Fin (h * w)) : (colProdEquiv h w j).2 = colBundle j := rfl
/-- Coordinate representation `Fin 4 × (α × β) × (α × β)` for a Sudoku host-graph edge. -/
abbrev EdgeCoord (α β : Type*) := Fin 4 × (α × β) × (α × β)
/-- Equivalence identifying `SudokuEdge h w` with `EdgeCoord (Fin w) (Fin h)`. -/
@[expose]
def edgeCoordEquiv (h w : ℕ) : SudokuEdge h w ≃ EdgeCoord (Fin w) (Fin h) where
  toFun
    | .rc i j => (0, boxProdEquiv h w i, colProdEquiv h w j)
    | .rs i k => (1, boxProdEquiv h w i, boxProdEquiv h w k)
    | .cs j k => (2, colProdEquiv h w j, boxProdEquiv h w k)
    | .bs ℓ k => (3, boxProdEquiv h w ℓ, boxProdEquiv h w k)
  invFun x := match x.1.1 with
    | 0 => .rc ((boxProdEquiv h w).symm x.2.1) ((colProdEquiv h w).symm x.2.2)
    | 1 => .rs ((boxProdEquiv h w).symm x.2.1) ((boxProdEquiv h w).symm x.2.2)
    | 2 => .cs ((colProdEquiv h w).symm x.2.1) ((boxProdEquiv h w).symm x.2.2)
    | _ => .bs ((boxProdEquiv h w).symm x.2.1) ((boxProdEquiv h w).symm x.2.2)
  left_inv e := by cases e <;> simp
  right_inv x := by rcases x with ⟨t, _, _⟩; fin_cases t <;> simp
@[simp] lemma edgeCoordEquiv_rc {h w : ℕ} (i j : Fin (h * w)) :
    edgeCoordEquiv h w (.rc i j) = (0, boxProdEquiv h w i, colProdEquiv h w j) := rfl
@[simp] lemma edgeCoordEquiv_rs {h w : ℕ} (i k : Fin (h * w)) :
    edgeCoordEquiv h w (.rs i k) = (1, boxProdEquiv h w i, boxProdEquiv h w k) := rfl
@[simp] lemma edgeCoordEquiv_cs {h w : ℕ} (j k : Fin (h * w)) :
    edgeCoordEquiv h w (.cs j k) = (2, colProdEquiv h w j, boxProdEquiv h w k) := rfl
@[simp] lemma edgeCoordEquiv_bs {h w : ℕ} (ℓ k : Fin (h * w)) :
    edgeCoordEquiv h w (.bs ℓ k) = (3, boxProdEquiv h w ℓ, boxProdEquiv h w k) := rfl
/-- Structured inductive enumeration of the 69 edge-pair relation codes. -/
inductive RelCode : Type
  | rc_rc (a b : Fin 3) | rc_rs (a : Fin 3) | rs_rc (a : Fin 3) | rs_rs (a : Fin 3) (s : Fin 2)
  | rc_cs (b : Fin 3) | cs_rc (b : Fin 3) | rs_cs (s : Fin 2) | cs_rs (s : Fin 2)
  | cs_cs (b : Fin 3) (s : Fin 2) | rc_bs (b : Fin 4) | bs_rc (b : Fin 4)
  | rs_bs (u s : Fin 2) | bs_rs (u s : Fin 2) | cs_bs (v s : Fin 2) | bs_cs (v s : Fin 2)
  | bs_bs (b : Fin 4) (s : Fin 2)
  deriving DecidableEq
/-- Encode a structured `RelCode` into `Fin 69`. -/
@[expose]
def RelCode.toFin : RelCode → Fin 69
  | .rc_rc a b => ⟨3 * a.1 + b.1, by omega⟩ | .rc_rs a => ⟨9 + a.1, by omega⟩
  | .rs_rc a => ⟨12 + a.1, by omega⟩ | .rs_rs a s => ⟨15 + 2 * a.1 + s.1, by omega⟩
  | .rc_cs b => ⟨21 + b.1, by omega⟩ | .cs_rc b => ⟨24 + b.1, by omega⟩
  | .rs_cs s => ⟨27 + s.1, by omega⟩ | .cs_rs s => ⟨29 + s.1, by omega⟩
  | .cs_cs b s => ⟨31 + 2 * b.1 + s.1, by omega⟩ | .rc_bs b => ⟨37 + b.1, by omega⟩
  | .bs_rc b => ⟨41 + b.1, by omega⟩ | .rs_bs u s => ⟨45 + 2 * u.1 + s.1, by omega⟩
  | .bs_rs u s => ⟨49 + 2 * u.1 + s.1, by omega⟩ | .cs_bs v s => ⟨53 + 2 * v.1 + s.1, by omega⟩
  | .bs_cs v s => ⟨57 + 2 * v.1 + s.1, by omega⟩ | .bs_bs b s => ⟨61 + 2 * b.1 + s.1, by omega⟩
/-- Decode a 0-indexed relation `r : Fin 69` into its structured `RelCode`. -/
@[expose]
def RelCode.ofFin (r : Fin 69) : RelCode :=
  if h1 : r.1 < 9 then .rc_rc ⟨r.1 / 3, by omega⟩ ⟨r.1 % 3, by omega⟩
  else if h2 : r.1 < 12 then .rc_rs ⟨r.1 - 9, by omega⟩
  else if h3 : r.1 < 15 then .rs_rc ⟨r.1 - 12, by omega⟩
  else if h4 : r.1 < 21 then .rs_rs ⟨(r.1 - 15) / 2, by omega⟩ ⟨(r.1 - 15) % 2, by omega⟩
  else if h5 : r.1 < 24 then .rc_cs ⟨r.1 - 21, by omega⟩
  else if h6 : r.1 < 27 then .cs_rc ⟨r.1 - 24, by omega⟩
  else if h7 : r.1 < 29 then .rs_cs ⟨r.1 - 27, by omega⟩
  else if h8 : r.1 < 31 then .cs_rs ⟨r.1 - 29, by omega⟩
  else if h9 : r.1 < 37 then .cs_cs ⟨(r.1 - 31) / 2, by omega⟩ ⟨(r.1 - 31) % 2, by omega⟩
  else if h10 : r.1 < 41 then .rc_bs ⟨r.1 - 37, by omega⟩
  else if h11 : r.1 < 45 then .bs_rc ⟨r.1 - 41, by omega⟩
  else if h12 : r.1 < 49 then .rs_bs ⟨(r.1 - 45) / 2, by omega⟩ ⟨(r.1 - 45) % 2, by omega⟩
  else if h13 : r.1 < 53 then .bs_rs ⟨(r.1 - 49) / 2, by omega⟩ ⟨(r.1 - 49) % 2, by omega⟩
  else if h14 : r.1 < 57 then .cs_bs ⟨(r.1 - 53) / 2, by omega⟩ ⟨(r.1 - 53) % 2, by omega⟩
  else if h15 : r.1 < 61 then .bs_cs ⟨(r.1 - 57) / 2, by omega⟩ ⟨(r.1 - 57) % 2, by omega⟩
  else .bs_bs ⟨(r.1 - 61) / 2, by omega⟩ ⟨(r.1 - 61) % 2, by omega⟩
/-- Right inverse of `RelCode.toFin` and `RelCode.ofFin`. -/
lemma RelCode.toFin_ofFin : ∀ r : Fin 69, (RelCode.ofFin r).toFin = r := by decide
/-- Left inverse of `RelCode.ofFin` and `RelCode.toFin`. -/
lemma RelCode.ofFin_toFin (c : RelCode) : RelCode.ofFin c.toFin = c := by cases c <;> decide +revert
/-- Coordinate-level row relation code on `α × β`. -/
@[expose]
def rowCoordRel {α β : Type*} [DecidableEq α] [DecidableEq β] (u v : α × β) : Fin 3 :=
  if eqBit u.1 v.1 = 0 then (if eqBit u.2 v.2 = 0 then 0 else 1) else 2
lemma rowCoordRel_def {α β : Type*} [DecidableEq α] [DecidableEq β] (u v : α × β) :
    rowCoordRel u v = if eqBit u.1 v.1 = 0 then (if eqBit u.2 v.2 = 0 then 0 else 1) else 2 := rfl
/-- Coordinate-level column relation code on `α × β`. -/
@[expose]
def colCoordRel {α β : Type*} [DecidableEq α] [DecidableEq β] (u v : α × β) : Fin 3 :=
  if eqBit u.2 v.2 = 0 then (if eqBit u.1 v.1 = 0 then 0 else 1) else 2
lemma colCoordRel_def {α β : Type*} [DecidableEq α] [DecidableEq β] (u v : α × β) :
    colCoordRel u v = if eqBit u.2 v.2 = 0 then (if eqBit u.1 v.1 = 0 then 0 else 1) else 2 := rfl
/-- Coordinate-level box relation code on `α × β`. -/
@[expose]
def boxCoordRel {α β : Type*} [DecidableEq α] [DecidableEq β] (u v : α × β) : Fin 4 :=
  ⟨2 * (eqBit u.1 v.1).1 + (eqBit u.2 v.2).1, by omega⟩
lemma boxCoordRel_def {α β : Type*} [DecidableEq α] [DecidableEq β] (u v : α × β) :
    boxCoordRel u v = ⟨2 * (eqBit u.1 v.1).1 + (eqBit u.2 v.2).1, by omega⟩ := rfl
/-- Coordinate-level relation classifier between two `EdgeCoord α β` elements. -/
@[expose]
def coordRelCode {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x y : EdgeCoord α β) : RelCode :=
  match x.1.1, y.1.1 with
  | 0, 0 => .rc_rc (rowCoordRel x.2.1 y.2.1) (colCoordRel x.2.2 y.2.2)
  | 0, 1 => .rc_rs (rowCoordRel x.2.1 y.2.1) | 0, 2 => .rc_cs (colCoordRel x.2.2 y.2.1)
  | 0, _ => .rc_bs (boxCoordRel (x.2.1.1, x.2.2.2) y.2.1)
  | 1, 0 => .rs_rc (rowCoordRel x.2.1 y.2.1)
  | 1, 1 => .rs_rs (rowCoordRel x.2.1 y.2.1) (eqBit x.2.2 y.2.2)
  | 1, 2 => .rs_cs (eqBit x.2.2 y.2.2) | 1, _ => .rs_bs (eqBit x.2.1.1 y.2.1.1) (eqBit x.2.2 y.2.2)
  | 2, 0 => .cs_rc (colCoordRel x.2.1 y.2.2) | 2, 1 => .cs_rs (eqBit x.2.2 y.2.2)
  | 2, 2 => .cs_cs (colCoordRel x.2.1 y.2.1) (eqBit x.2.2 y.2.2)
  | 2, _ => .cs_bs (eqBit x.2.1.2 y.2.1.2) (eqBit x.2.2 y.2.2)
  | _, 0 => .bs_rc (boxCoordRel x.2.1 (y.2.1.1, y.2.2.2))
  | _, 1 => .bs_rs (eqBit x.2.1.1 y.2.1.1) (eqBit x.2.2 y.2.2)
  | _, 2 => .bs_cs (eqBit x.2.1.2 y.2.1.2) (eqBit x.2.2 y.2.2)
  | _, _ => .bs_bs (boxCoordRel x.2.1 y.2.1) (eqBit x.2.2 y.2.2)
lemma coordRelCode_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x y : EdgeCoord α β) : coordRelCode x y = match x.1.1, y.1.1 with
  | 0, 0 => .rc_rc (rowCoordRel x.2.1 y.2.1) (colCoordRel x.2.2 y.2.2)
  | 0, 1 => .rc_rs (rowCoordRel x.2.1 y.2.1) | 0, 2 => .rc_cs (colCoordRel x.2.2 y.2.1)
  | 0, _ => .rc_bs (boxCoordRel (x.2.1.1, x.2.2.2) y.2.1)
  | 1, 0 => .rs_rc (rowCoordRel x.2.1 y.2.1)
  | 1, 1 => .rs_rs (rowCoordRel x.2.1 y.2.1) (eqBit x.2.2 y.2.2)
  | 1, 2 => .rs_cs (eqBit x.2.2 y.2.2) | 1, _ => .rs_bs (eqBit x.2.1.1 y.2.1.1) (eqBit x.2.2 y.2.2)
  | 2, 0 => .cs_rc (colCoordRel x.2.1 y.2.2) | 2, 1 => .cs_rs (eqBit x.2.2 y.2.2)
  | 2, 2 => .cs_cs (colCoordRel x.2.1 y.2.1) (eqBit x.2.2 y.2.2)
  | 2, _ => .cs_bs (eqBit x.2.1.2 y.2.1.2) (eqBit x.2.2 y.2.2)
  | _, 0 => .bs_rc (boxCoordRel x.2.1 (y.2.1.1, y.2.2.2))
  | _, 1 => .bs_rs (eqBit x.2.1.1 y.2.1.1) (eqBit x.2.2 y.2.2)
  | _, 2 => .bs_cs (eqBit x.2.1.2 y.2.1.2) (eqBit x.2.2 y.2.2)
  | _, _ => .bs_bs (boxCoordRel x.2.1 y.2.1) (eqBit x.2.2 y.2.2) := rfl
/-- Characterization of `edgeRelIdx e₁ e₂` via `coordRelCode` on `edgeCoordEquiv`. -/
lemma edgeRelIdx_eq_coord {h w : ℕ} (e₁ e₂ : SudokuEdge h w) :
    edgeRelIdx e₁ e₂ = (coordRelCode (edgeCoordEquiv h w e₁) (edgeCoordEquiv h w e₂)).toFin := by
  have hrb : ∀ i : Fin (h * w), rowBundle i = boxRowBundle i := fun _ ↦ by
    ext; simp [val_boxRowBundle, val_rowBundle]
  have hbinj (ℓ₁ ℓ₂ : Fin (h * w)) :
      ℓ₁ = ℓ₂ ↔ boxRowBundle ℓ₁ = boxRowBundle ℓ₂ ∧ boxColBundle ℓ₁ = boxColBundle ℓ₂ := by
    rw [← (boxProdEquiv h w).injective.eq_iff, Prod.ext_iff]; rfl
  have hbox (ℓ₁ ℓ₂ : Fin (h * w)) :
      boxRel ℓ₁ ℓ₂ = boxCoordRel (boxProdEquiv h w ℓ₁) (boxProdEquiv h w ℓ₂) := by
    ext; simp only [boxRel, boxCoordRel, boxProdEquiv, eqBit]
    by_cases h1 : boxRowBundle ℓ₁ = boxRowBundle ℓ₂ <;>
      by_cases h2 : boxColBundle ℓ₁ = boxColBundle ℓ₂ <;> simp [hbinj, h1, h2]
  have hsym (k₁ k₂ : Fin (h * w)) :
      eqBit k₁ k₂ = eqBit (boxProdEquiv h w k₁) (boxProdEquiv h w k₂) := by
    simp [eqBit, (boxProdEquiv h w).injective.eq_iff]
  have hrow (i₁ i₂ : Fin (h * w)) :
      rowRel i₁ i₂ = rowCoordRel (boxProdEquiv h w i₁) (boxProdEquiv h w i₂) := by
    simp only [rowRel, rowCoordRel, hbinj, hrb, boxProdEquiv, eqBit]
    by_cases h1 : boxRowBundle i₁ = boxRowBundle i₂ <;>
      by_cases h2 : boxColBundle i₁ = boxColBundle i₂ <;> simp [h1, h2]
  have hcol (j₁ j₂ : Fin (h * w)) :
      colRel j₁ j₂ = colCoordRel (colProdEquiv h w j₁) (colProdEquiv h w j₂) := by
    have hinj : j₁ = j₂ ↔ (colProdEquiv h w j₁).1 = (colProdEquiv h w j₂).1 ∧
        (colProdEquiv h w j₁).2 = (colProdEquiv h w j₂).2 := by
      rw [← (colProdEquiv h w).injective.eq_iff, Prod.ext_iff]
    simp only [colRel, colCoordRel, hinj,
      show ∀ j : Fin (h * w), colBundle j = (colProdEquiv h w j).2 from fun _ ↦ rfl, eqBit]
    by_cases h1 : (colProdEquiv h w j₁).1 = (colProdEquiv h w j₂).1 <;>
      by_cases h2 : (colProdEquiv h w j₁).2 = (colProdEquiv h w j₂).2 <;> simp [h1, h2]
  cases e₁ <;> cases e₂ <;> simp [edgeRelIdx, edgeCoordEquiv, coordRelCode, RelCode.toFin,
    hsym, hrow, hcol, hbox, boxCoordRel, boxRowBundle_sudokuBox, boxColBundle_sudokuBox,
    boxProdEquiv, colProdEquiv, hrb]
/-- Equivalence between `edgeRelIdx e₁ e₂ = r` and `coordRelCode` matching `RelCode.ofFin r`. -/
lemma edgeRelIdx_eq_iff_coord {h w : ℕ} (e₁ e₂ : SudokuEdge h w) (r : Fin 69) :
    edgeRelIdx e₁ e₂ = r ↔
      coordRelCode (edgeCoordEquiv h w e₁) (edgeCoordEquiv h w e₂) = RelCode.ofFin r := by
  rw [edgeRelIdx_eq_coord]
  exact ⟨fun h ↦ by rw [← h, RelCode.ofFin_toFin], fun h ↦ by rw [h, RelCode.toFin_ofFin]⟩
/-- Source edge-class index in `Fin 4` of relation `r : Fin 69` (`0` for `rc`, `1` for `rs`,
`2` for `cs`, `3` for `bs`). -/
@[expose]
def edgeRelSourceType (r : Fin 69) : Fin 4 :=
  if r.1 < 12 then 0 else if r.1 < 21 then 1 else if r.1 < 24 then 0 else if r.1 < 27 then 2
  else if r.1 < 29 then 1 else if r.1 < 37 then 2 else if r.1 < 41 then 0 else if r.1 < 45 then 3
  else if r.1 < 49 then 1 else if r.1 < 53 then 3 else if r.1 < 57 then 2 else 3
/-- Nonzero row-sum degree $d_{r.1 + 1}$ of relation `r : Fin 69` from Table 2. -/
@[expose]
def edgeRelDegree (h w : ℕ) (r : Fin 69) : ℕ :=
  let n := h * w; let k := r.1
  cond (Nat.blt k 31)
    (cond (Nat.blt k 15)
      (cond (Nat.blt k 9)
        (cond (Nat.blt k 4)
          (cond (Nat.blt k 2) (cond (Nat.blt k 1) 1 (w - 1))
            (cond (Nat.blt k 3) ((h - 1) * w) (h - 1)))
          (cond (Nat.blt k 6) (cond (Nat.blt k 5) ((h - 1) * (w - 1)) ((h - 1) ^ 2 * w))
            (cond (Nat.blt k 7) (h * (w - 1))
              (cond (Nat.blt k 8) (h * (w - 1) ^ 2) (n * (h - 1) * (w - 1))))))
        (cond (Nat.blt k 12) (cond (Nat.blt k 10) n (cond (Nat.blt k 11) (n * (h - 1))
            (n * h * (w - 1))))
          (cond (Nat.blt k 13) n (cond (Nat.blt k 14) (n * (h - 1)) (n * h * (w - 1))))))
      (cond (Nat.blt k 24)
        (cond (Nat.blt k 21)
          (cond (Nat.blt k 18) (cond (Nat.blt k 16) 1 (cond (Nat.blt k 17) (n - 1) (h - 1)))
            (cond (Nat.blt k 19) ((n - 1) * (h - 1))
              (cond (Nat.blt k 20) (h * (w - 1)) ((n - 1) * h * (w - 1)))))
          (cond (Nat.blt k 22) n (cond (Nat.blt k 23) (n * (w - 1)) (n * (h - 1) * w))))
        (cond (Nat.blt k 27) (cond (Nat.blt k 25) n (cond (Nat.blt k 26) (n * (w - 1))
            (n * (h - 1) * w)))
          (cond (Nat.blt k 29) (cond (Nat.blt k 28) n (n * (n - 1)))
            (cond (Nat.blt k 30) n (n * (n - 1)))))))
    (cond (Nat.blt k 49)
      (cond (Nat.blt k 41)
        (cond (Nat.blt k 37)
          (cond (Nat.blt k 34) (cond (Nat.blt k 32) 1 (cond (Nat.blt k 33) (n - 1) (w - 1)))
            (cond (Nat.blt k 35) ((n - 1) * (w - 1))
              (cond (Nat.blt k 36) ((h - 1) * w) ((n - 1) * (h - 1) * w))))
          (cond (Nat.blt k 39) (cond (Nat.blt k 38) n (n * (h - 1)))
            (cond (Nat.blt k 40) (n * (w - 1)) (n * (h - 1) * (w - 1)))))
        (cond (Nat.blt k 45)
          (cond (Nat.blt k 43) (cond (Nat.blt k 42) n (n * (h - 1)))
            (cond (Nat.blt k 44) (n * (w - 1)) (n * (h - 1) * (w - 1))))
          (cond (Nat.blt k 47) (cond (Nat.blt k 46) h ((n - 1) * h))
            (cond (Nat.blt k 48) (h * (w - 1)) ((n - 1) * h * (w - 1))))))
      (cond (Nat.blt k 61)
        (cond (Nat.blt k 53)
          (cond (Nat.blt k 51) (cond (Nat.blt k 50) h ((n - 1) * h))
            (cond (Nat.blt k 52) (h * (w - 1)) ((n - 1) * h * (w - 1))))
          (cond (Nat.blt k 57)
            (cond (Nat.blt k 55) (cond (Nat.blt k 54) w ((n - 1) * w))
              (cond (Nat.blt k 56) ((h - 1) * w) ((n - 1) * (h - 1) * w)))
            (cond (Nat.blt k 59) (cond (Nat.blt k 58) w ((n - 1) * w))
              (cond (Nat.blt k 60) ((h - 1) * w) ((n - 1) * (h - 1) * w)))))
        (cond (Nat.blt k 65)
          (cond (Nat.blt k 63) (cond (Nat.blt k 62) 1 (n - 1))
            (cond (Nat.blt k 64) (h - 1) ((n - 1) * (h - 1))))
          (cond (Nat.blt k 67) (cond (Nat.blt k 66) (w - 1) ((n - 1) * (w - 1)))
            (cond (Nat.blt k 68) ((h - 1) * (w - 1)) ((n - 1) * (h - 1) * (w - 1)))))))

private def bitDeg (m : ℕ) (u : Fin 2) : ℕ := match u.1 with | 0 => 1 | _ => m - 1
@[simp] private lemma bitDeg_zero (m : ℕ) : bitDeg m 0 = 1 := rfl
@[simp] private lemma bitDeg_one (m : ℕ) : bitDeg m 1 = m - 1 := rfl
private lemma fin2_cases : ∀ s : Fin 2, s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ := by decide
private lemma fin3_cases :
    ∀ a : Fin 3, a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩ ∨ a = ⟨2, by omega⟩ := by decide
private lemma fin4_cases : ∀ b : Fin 4,
    b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩ ∨ b = ⟨2, by omega⟩ ∨ b = ⟨3, by omega⟩ := by decide
private lemma bitDeg_pos {m : ℕ} (hm : 2 ≤ m) (u : Fin 2) : 0 < bitDeg m u := by
  rcases fin2_cases u with rfl | rfl <;> dsimp [bitDeg] <;> omega
private def rowRelDeg (h w : ℕ) (a : Fin 3) : ℕ :=
  cond (Nat.blt a.1 1) 1 (cond (Nat.blt a.1 2) (h - 1) ((w - 1) * h))
private def colRelDeg (h w : ℕ) (b : Fin 3) : ℕ :=
  cond (Nat.blt b.1 1) 1 (cond (Nat.blt b.1 2) (w - 1) (w * (h - 1)))
private lemma rowRelDeg_pos {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (a : Fin 3) :
    0 < rowRelDeg h w a := by
  rcases fin3_cases a with rfl | rfl | rfl <;> dsimp [rowRelDeg, cond, Nat.blt, Nat.ble] <;>
    first | omega | exact Nat.mul_pos (by omega) (by omega)
private lemma colRelDeg_pos {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (b : Fin 3) :
    0 < colRelDeg h w b := by
  rcases fin3_cases b with rfl | rfl | rfl <;> dsimp [colRelDeg, cond, Nat.blt, Nat.ble] <;>
    first | omega | exact Nat.mul_pos (by omega) (by omega)
private def RelCode.srcType : RelCode → Fin 4
  | .rc_rc _ _ | .rc_rs _ | .rc_cs _ | .rc_bs _ => 0
  | .rs_rc _ | .rs_rs _ _ | .rs_cs _ | .rs_bs _ _ => 1
  | .cs_rc _ | .cs_rs _ | .cs_cs _ _ | .cs_bs _ _ => 2
  | .bs_rc _ | .bs_rs _ _ | .bs_cs _ _ | .bs_bs _ _ => 3
private lemma edgeRelSourceType_toFin (c : RelCode) :
    edgeRelSourceType c.toFin = c.srcType := by cases c <;> decide +revert
private def RelCode.deg (h w : ℕ) : RelCode → ℕ
  | .rc_rc a b => rowRelDeg h w a * colRelDeg h w b
  | .rc_rs a | .rs_rc a => rowRelDeg h w a * (w * h)
  | .rs_rs a s => rowRelDeg h w a * bitDeg (w * h) s
  | .rc_cs b => colRelDeg h w b * (w * h) | .cs_rc b => (w * h) * colRelDeg h w b
  | .rs_cs s | .cs_rs s => (w * h) * bitDeg (w * h) s
  | .cs_cs b s => colRelDeg h w b * bitDeg (w * h) s
  | .rc_bs b => (bitDeg w ⟨b.1 / 2, by omega⟩ * bitDeg h ⟨b.1 % 2, by omega⟩) * (w * h)
  | .bs_rc b => (bitDeg w ⟨b.1 / 2, by omega⟩ * h) * (w * bitDeg h ⟨b.1 % 2, by omega⟩)
  | .rs_bs u s | .bs_rs u s => (bitDeg w u * h) * bitDeg (w * h) s
  | .cs_bs v s | .bs_cs v s => (w * bitDeg h v) * bitDeg (w * h) s
  | .bs_bs b s =>
      (bitDeg w ⟨b.1 / 2, by omega⟩ * bitDeg h ⟨b.1 % 2, by omega⟩) * bitDeg (w * h) s
private lemma edgeRelDegree_toFin (h w : ℕ) (c : RelCode) :
    edgeRelDegree h w c.toFin = c.deg h w := by
  have hwh : w * h = h * w := Nat.mul_comm w h
  rcases c with ⟨a, b⟩ | a | a | ⟨a, s⟩ | b | b | s | s | ⟨b, s⟩ |
    b | b | ⟨u, s⟩ | ⟨u, s⟩ | ⟨v, s⟩ | ⟨v, s⟩ | ⟨b, s⟩
  all_goals first
    | (rcases fin3_cases ‹Fin 3› with rfl | rfl | rfl <;>
       rcases fin3_cases ‹Fin 3› with rfl | rfl | rfl)
    | (rcases fin3_cases ‹Fin 3› with rfl | rfl | rfl <;> rcases fin2_cases ‹Fin 2› with rfl | rfl)
    | (rcases fin4_cases ‹Fin 4› with rfl | rfl | rfl | rfl <;>
       rcases fin2_cases ‹Fin 2› with rfl | rfl)
    | (rcases fin2_cases ‹Fin 2› with rfl | rfl <;> rcases fin2_cases ‹Fin 2› with rfl | rfl)
    | (rcases fin4_cases ‹Fin 4› with rfl | rfl | rfl | rfl)
    | (rcases fin3_cases ‹Fin 3› with rfl | rfl | rfl)
    | (rcases fin2_cases ‹Fin 2› with rfl | rfl)
  all_goals dsimp [RelCode.toFin, edgeRelDegree, cond, Nat.blt, Nat.ble, RelCode.deg, rowRelDeg,
    colRelDeg, bitDeg]
  all_goals (try simp only [hwh])
  all_goals ring

/-- Every relation degree $d_i$ in Table 2 is strictly positive for $h, w \ge 2$. -/
theorem edgeRelDegree_pos {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (r : Fin 69) :
    0 < edgeRelDegree h w r := by
  rw [← RelCode.toFin_ofFin r, edgeRelDegree_toFin]
  have hwh : 2 ≤ w * h := le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hw hh)
  have hw0 : 0 < w := (by omega); have hh0 : 0 < h := by omega
  cases RelCode.ofFin r <;> dsimp [RelCode.deg] <;> repeat' first
    | apply Nat.mul_pos | exact rowRelDeg_pos hh hw _ | exact colRelDeg_pos hh hw _
    | exact bitDeg_pos hw _ | exact bitDeg_pos hh _ | exact bitDeg_pos hwh _
    | exact hw0 | exact hh0

/-- Cardinality invariance of `Finset.univ.filter` under pointwise predicate equivalence. -/
lemma card_filter_congr {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by congr 1; ext x; simp [h x]
/-- Cardinality invariance of `Finset.univ.filter` under an equivalence `α ≃ β`. -/
lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) [DecidablePred P] [DecidablePred fun b ↦ P (e.symm b)] :
    (Finset.univ.filter P).card = (Finset.univ.filter (fun b ↦ P (e.symm b))).card :=
  Finset.card_bij (fun a _ ↦ e a) (fun _ ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ e.injective h) (fun b hb ↦ ⟨e.symm b, by simpa using hb, by simp⟩)
/-- Cardinality of a product filter `fun p : α × β ↦ P p.1 ∧ Q p.2`. -/
lemma card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred fun p : α × β ↦ P p.1 ∧ Q p.2] :
    (Finset.univ.filter (fun p : α × β ↦ P p.1 ∧ Q p.2)).card =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  rw [← Finset.card_product]; congr 1; ext ⟨a, b⟩; simp
private lemma card_filter_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] [DecidablePred fun p : α × β ↦ P p.1] :
    (Finset.univ.filter (fun p : α × β ↦ P p.1)).card =
      (Finset.univ.filter P).card * Fintype.card β := by
  rw [card_filter_congr (Q := fun p : α × β ↦ P p.1 ∧ True) (fun _ ↦ by simp),
    card_filter_prod P (fun _ : β ↦ True)]; simp
private lemma card_filter_snd {α β : Type*} [Fintype α] [Fintype β]
    (Q : β → Prop) [DecidablePred Q] [DecidablePred fun p : α × β ↦ Q p.2] :
    (Finset.univ.filter (fun p : α × β ↦ Q p.2)).card =
      Fintype.card α * (Finset.univ.filter Q).card := by
  rw [card_filter_congr (Q := fun p : α × β ↦ True ∧ Q p.2) (fun _ ↦ by simp),
    card_filter_prod (fun _ : α ↦ True) Q]; simp
@[simp] private lemma card_filter_eqBit {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (s : Fin 2) :
    (Finset.univ.filter (fun x : α ↦ eqBit a x = s)).card = bitDeg (Fintype.card α) s := by
  fin_cases s <;> dsimp only [bitDeg]
  · rw [show (Finset.univ.filter fun x : α ↦ eqBit a x = ⟨0, _⟩) = {a} by
      ext x; simp [eqBit, eq_comm]]; simp
  · rw [show (Finset.univ.filter fun x : α ↦ eqBit a x = ⟨1, _⟩) = Finset.univ.erase a by
      ext x; simp [eqBit, eq_comm]]; simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
@[simp] private lemma card_filter_rowCoordRel {w h : ℕ} (u₁ : Fin w × Fin h) (a : Fin 3) :
    (Finset.univ.filter (fun u₂ : Fin w × Fin h ↦ rowCoordRel u₁ u₂ = a)).card =
      rowRelDeg h w a := by
  rcases fin3_cases a with rfl | rfl | rfl <;> dsimp only [rowRelDeg, cond, Nat.blt, Nat.ble]
  · rw [card_filter_congr (Q := fun u₂ : Fin w × Fin h ↦ eqBit u₁.1 u₂.1 = 0 ∧ eqBit u₁.2 u₂.2 = 0)
      (fun u₂ ↦ by by_cases h1 : u₁.1 = u₂.1 <;> by_cases h2 : u₁.2 = u₂.2 <;>
        simp [rowCoordRel, eqBit, h1, h2]),
      card_filter_prod (fun p ↦ eqBit u₁.1 p = 0) (fun q ↦ eqBit u₁.2 q = 0)]; simp
  · rw [card_filter_congr (Q := fun u₂ : Fin w × Fin h ↦ eqBit u₁.1 u₂.1 = 0 ∧ eqBit u₁.2 u₂.2 = 1)
      (fun u₂ ↦ by by_cases h1 : u₁.1 = u₂.1 <;> by_cases h2 : u₁.2 = u₂.2 <;>
        simp [rowCoordRel, eqBit, h1, h2]),
      card_filter_prod (fun p ↦ eqBit u₁.1 p = 0) (fun q ↦ eqBit u₁.2 q = 1)]; simp
  · rw [card_filter_congr (Q := fun u₂ : Fin w × Fin h ↦ eqBit u₁.1 u₂.1 = 1)
      (fun u₂ ↦ by by_cases h1 : u₁.1 = u₂.1 <;> by_cases h2 : u₁.2 = u₂.2 <;>
        simp [rowCoordRel, eqBit, h1, h2]), card_filter_fst (fun p ↦ eqBit u₁.1 p = 1)]; simp
@[simp] private lemma card_filter_colCoordRel {w h : ℕ} (u₁ : Fin w × Fin h) (b : Fin 3) :
    (Finset.univ.filter (fun u₂ : Fin w × Fin h ↦ colCoordRel u₁ u₂ = b)).card =
      colRelDeg h w b := by
  rw [card_filter_equiv (Equiv.prodComm (Fin w) (Fin h)),
    card_filter_congr (P := fun pq : Fin h × Fin w ↦
        colCoordRel u₁ ((Equiv.prodComm (Fin w) (Fin h)).symm pq) = b)
      (Q := fun pq : Fin h × Fin w ↦ rowCoordRel (u₁.2, u₁.1) pq = b) fun _ ↦ Iff.rfl,
    card_filter_rowCoordRel]
  rcases fin3_cases b with rfl | rfl | rfl <;> try rfl
  dsimp only [rowRelDeg, colRelDeg, cond, Nat.blt, Nat.ble]; ac_rfl
private lemma boxCoordRel_eq_mk_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u₁ u₂ : α × β) (b : Fin 4) : boxCoordRel u₁ u₂ = b ↔
      eqBit u₁.1 u₂.1 = ⟨b.1 / 2, by omega⟩ ∧ eqBit u₁.2 u₂.2 = ⟨b.1 % 2, by omega⟩ := by
  have := (eqBit u₁.1 u₂.1).2; have := (eqBit u₁.2 u₂.2).2; have := b.2
  simp only [boxCoordRel, Fin.ext_iff]; omega
@[simp] private lemma card_filter_boxCoordRel {w h : ℕ} (u₁ : Fin w × Fin h) (b : Fin 4) :
    (Finset.univ.filter (fun u₂ : Fin w × Fin h ↦ boxCoordRel u₁ u₂ = b)).card =
      bitDeg w ⟨b.1 / 2, by omega⟩ * bitDeg h ⟨b.1 % 2, by omega⟩ := by
  rw [card_filter_congr (fun u₂ ↦ boxCoordRel_eq_mk_iff u₁ u₂ b),
    card_filter_prod (fun p ↦ eqBit u₁.1 p = ⟨b.1 / 2, by omega⟩)
      (fun q ↦ eqBit u₁.2 q = ⟨b.1 % 2, by omega⟩)]; simp
private lemma card_filter_fst_eqBit {w h : ℕ} (a : Fin w) (s : Fin 2) :
    (Finset.univ.filter (fun u : Fin w × Fin h ↦ eqBit a u.1 = s)).card = bitDeg w s * h := by
  rw [card_filter_fst (fun p ↦ eqBit a p = s), card_filter_eqBit]; simp only [Fintype.card_fin]
private lemma card_filter_snd_eqBit {w h : ℕ} (b : Fin h) (s : Fin 2) :
    (Finset.univ.filter (fun u : Fin w × Fin h ↦ eqBit b u.2 = s)).card = w * bitDeg h s := by
  rw [card_filter_snd (fun q ↦ eqBit b q = s), card_filter_eqBit]; simp only [Fintype.card_fin]
private lemma card_filter_box_pair {w h : ℕ} (u₁ : Fin w × Fin h) (b : Fin 4) :
    (Finset.univ.filter (fun uv : (Fin w × Fin h) × (Fin w × Fin h) ↦
        boxCoordRel u₁ (uv.1.1, uv.2.2) = b)).card =
      (bitDeg w ⟨b.1 / 2, by omega⟩ * h) * (w * bitDeg h ⟨b.1 % 2, by omega⟩) := by
  rw [card_filter_congr (Q := fun uv : (Fin w × Fin h) × (Fin w × Fin h) ↦
      eqBit u₁.1 uv.1.1 = ⟨b.1 / 2, by omega⟩ ∧ eqBit u₁.2 uv.2.2 = ⟨b.1 % 2, by omega⟩)
      (fun uv ↦ boxCoordRel_eq_mk_iff u₁ (uv.1.1, uv.2.2) b),
    card_filter_prod (fun u : Fin w × Fin h ↦ eqBit u₁.1 u.1 = ⟨b.1 / 2, by omega⟩)
      (fun v : Fin w × Fin h ↦ eqBit u₁.2 v.2 = ⟨b.1 % 2, by omega⟩),
    card_filter_fst_eqBit, card_filter_snd_eqBit]

/-- Row-regularity of each relation $R_{r.1 + 1}$: for any edge `e₁`, the number of `e₂` with
`edgeRelIdx e₁ e₂ = r` equals `edgeRelDegree h w r` when `e₁.edgeType = edgeRelSourceType r`
and `0` otherwise (Table 2). -/
theorem card_edgeRel_row_eq {h w : ℕ} (r : Fin 69) (e₁ : SudokuEdge h w) :
    ((Finset.univ : Finset (SudokuEdge h w)).filter (fun e₂ ↦ edgeRelIdx e₁ e₂ = r)).card =
      if e₁.edgeType = edgeRelSourceType r then edgeRelDegree h w r else 0 := by
  rw [← RelCode.toFin_ofFin r]; set c := RelCode.ofFin r
  rw [edgeRelSourceType_toFin, edgeRelDegree_toFin, card_filter_equiv (edgeCoordEquiv h w),
    card_filter_congr (Q := fun y ↦ coordRelCode (edgeCoordEquiv h w e₁) y = c) (fun y ↦ by
      rw [edgeRelIdx_eq_iff_coord, Equiv.apply_symm_apply, RelCode.ofFin_toFin])]
  have hsplit (P : EdgeCoord (Fin w) (Fin h) → Prop) [DecidablePred P] :
      (Finset.univ.filter P).card = ∑ t : Fin 4, (Finset.univ.filter
        (fun uv : (Fin w × Fin h) × (Fin w × Fin h) ↦ P (t, uv.1, uv.2))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp only [Finset.card_filter]
  have het : (edgeCoordEquiv h w e₁).1 = e₁.edgeType := by cases e₁ <;> rfl
  rw [hsplit, Fin.sum_univ_four, ← het]
  rcases edgeCoordEquiv h w e₁ with ⟨t₁, u₁, v₁⟩
  fin_cases t₁ <;> rcases c with ⟨a, b⟩ | ⟨a⟩ | ⟨a⟩ | ⟨a, s⟩ | ⟨b⟩ | ⟨b⟩ | ⟨s⟩ | ⟨s⟩ | ⟨b, s⟩ |
      ⟨b⟩ | ⟨b⟩ | ⟨u, s⟩ | ⟨u, s⟩ | ⟨v, s⟩ | ⟨v, s⟩ | ⟨b, s⟩ <;>
    dsimp [coordRelCode, RelCode.srcType, RelCode.deg] <;>
    simp only [reduceCtorEq, RelCode.rc_rc.injEq, RelCode.rc_rs.injEq, RelCode.rs_rc.injEq,
      RelCode.rs_rs.injEq, RelCode.rc_cs.injEq, RelCode.cs_rc.injEq, RelCode.rs_cs.injEq,
      RelCode.cs_rs.injEq, RelCode.cs_cs.injEq, RelCode.rc_bs.injEq, RelCode.bs_rc.injEq,
      RelCode.rs_bs.injEq, RelCode.bs_rs.injEq, RelCode.cs_bs.injEq, RelCode.bs_cs.injEq,
      RelCode.bs_bs.injEq, Finset.filter_false, Finset.card_empty, add_zero, zero_add]
  all_goals first
    | rw [card_filter_prod (fun x ↦ rowCoordRel u₁ x = _) (fun y ↦ colCoordRel v₁ y = _)]
    | rw [card_filter_prod (fun x ↦ rowCoordRel u₁ x = _) (fun y ↦ eqBit v₁ y = _)]
    | rw [card_filter_prod (fun x ↦ colCoordRel u₁ x = _) (fun y ↦ eqBit v₁ y = _)]
    | rw [card_filter_prod (fun x ↦ boxCoordRel u₁ x = _) (fun y ↦ eqBit v₁ y = _)]
    | rw [card_filter_prod (fun x : Fin w × Fin h ↦ eqBit u₁.1 x.1 = _) (fun y ↦ eqBit v₁ y = _)]
    | rw [card_filter_prod (fun x : Fin w × Fin h ↦ eqBit u₁.2 x.2 = _) (fun y ↦ eqBit v₁ y = _)]
    | rw [card_filter_fst (fun x ↦ rowCoordRel u₁ x = _)]
    | rw [card_filter_fst (fun x ↦ colCoordRel v₁ x = _)]
    | rw [card_filter_fst (fun x ↦ boxCoordRel (u₁.1, v₁.2) x = _)]
    | rw [card_filter_snd (fun y ↦ colCoordRel u₁ y = _)]
    | rw [card_filter_snd (fun y ↦ eqBit v₁ y = _)]
    | rw [card_filter_box_pair]
  all_goals ((try simp_rw [card_filter_rowCoordRel]); (try simp_rw [card_filter_colCoordRel]))
  all_goals
    ((try simp_rw [card_filter_boxCoordRel]); (try simp_rw [card_filter_fst_eqBit])
     (try simp_rw [card_filter_snd_eqBit]); (try simp_rw [card_filter_eqBit]))
  all_goals simp_rw [Fintype.card_prod, Fintype.card_fin]

/-- Row sum of adjacency matrix $A_{r.1 + 1}$ at `e₁` equals `edgeRelDegree h w r` on its source
edge class and `0` elsewhere. -/
theorem sum_edgeRelAdj_row {h w : ℕ} (r : Fin 69) (e₁ : SudokuEdge h w) :
    ∑ e₂ : SudokuEdge h w, edgeRelAdj h w r e₁ e₂ =
      if e₁.edgeType = edgeRelSourceType r then (edgeRelDegree h w r : ℝ) else 0 := by
  have hcard := congrArg (Nat.cast (R := ℝ)) (card_edgeRel_row_eq r e₁)
  rw [Finset.card_filter, Nat.cast_sum] at hcard
  simpa [edgeRelAdj_apply, apply_ite (Nat.cast (R := ℝ))] using hcard

/-- Every edge relation `edgeRel h w r` (`r : Fin 69`) is nonempty when `h, w ≥ 2`. -/
lemma edgeRel_nonempty {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (r : Fin 69) :
    (edgeRel h w r).Nonempty := by
  let e₁ := (edgeCoordEquiv h w).symm (edgeRelSourceType r, ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩,
    ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩)
  have ht : e₁.edgeType = edgeRelSourceType r := by
    dsimp only [e₁]; generalize edgeRelSourceType r = t; fin_cases t <;> rfl
  have hpos : 0 < ((Finset.univ : Finset (SudokuEdge h w)).filter
      (fun e₂ ↦ edgeRelIdx e₁ e₂ = r)).card := by
    rw [card_edgeRel_row_eq r e₁, ht]; simp only [↓reduceIte]; exact edgeRelDegree_pos hh hw r
  obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp hpos
  exact ⟨(e₁, e₂), (Finset.mem_filter.mp he₂).2⟩

end Papers.arxiv_2310_15279
