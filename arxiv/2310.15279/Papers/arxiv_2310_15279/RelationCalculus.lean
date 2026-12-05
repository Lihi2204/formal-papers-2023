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

public import Papers.arxiv_2310_15279.EdgeRelations

import Papers.arxiv_2310_15279.RankAndKernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coherent-Configuration Relation Matrix and Summation Calculus

Reusable summation identities over the 69 coherent-configuration relations (`edgeRelIdx`,
`edgeRelAdj`) on `SudokuEdge h w` (`arXiv:2310.15279v3`), proved under standard Lean axioms:

- `relMat`: matrix in `sudokuAdjacencyAlgebra h w` built from a 69-relation coefficient vector.
- `transpose_relMat_of_swap`: transposition criterion via relation swaps.
- `sum_eqBit`, `sum_rowRel`, `sum_colRel`, `sum_boxRel_inRowBundle`, `sum_boxRel_inColBundle`,
  `sum_boxRel_sudokuBox_right`, `sum_boxRel_sudokuBox_left`, `sum_sudokuEdge`: row/fiber summation
  identities across the Sudoku bundles and boxes.
- `mul_normalMatrix_rc`, `mul_normalMatrix_rs`, `mul_normalMatrix_cs`, `mul_normalMatrix_bs`:
  right-multiplication formulas for `P * normalMatrix h w`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Relation matrices in the 69-relation basis -/

/-- Matrix on `SudokuEdge h w` whose `(e, f)` entry is `c (edgeRelIdx e f)`. -/
def relMat {h w : ℕ} (c : Fin 69 → ℝ) : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.of fun e f ↦ c (edgeRelIdx e f)

/-- Definitional expansion of `relMat`. -/
lemma relMat_def {h w : ℕ} (c : Fin 69 → ℝ) :
    relMat (h := h) (w := w) c = Matrix.of fun e f ↦ c (edgeRelIdx e f) := by rfl

/-- Entrywise evaluation of `relMat`. -/
@[simp, grind =]
lemma relMat_apply {h w : ℕ} (c : Fin 69 → ℝ) (e f : SudokuEdge h w) :
    relMat (h := h) (w := w) c e f = c (edgeRelIdx e f) := by rfl

/-- Expansion of `relMat c` as a linear combination of the 69 relation adjacency matrices. -/
theorem relMat_eq_sum_edgeRelAdj {h w : ℕ} (c : Fin 69 → ℝ) :
    relMat (h := h) (w := w) c = ∑ r : Fin 69, c r • edgeRelAdj h w r := by
  ext e f
  rw [relMat_apply, Matrix.sum_apply, Finset.sum_eq_single (edgeRelIdx e f)]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · exact fun habs ↦ (habs (Finset.mem_univ _)).elim

/-! ### Relation-coordinate identities and symmetry -/

/-- Evaluation of `eqBit` at equal arguments. -/
@[simp, grind =]
lemma eqBit_self {α : Type*} [DecidableEq α] (x : α) : eqBit x x = 0 := by
  rw [eqBit_def, ite_eq_left rfl]

/-- Evaluation of `eqBit` when `x = y`. -/
lemma eqBit_eq_zero {α : Type*} [DecidableEq α] {x y : α} (h : x = y) : eqBit x y = 0 := by
  rw [eqBit_def, ite_eq_left h]

/-- Evaluation of `eqBit` when `x ≠ y`. -/
lemma eqBit_eq_one {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) : eqBit x y = 1 := by
  rw [eqBit_def, ite_eq_right h]

/-- Symmetry of `eqBit`. -/
lemma eqBit_comm {α : Type*} [DecidableEq α] (x y : α) : eqBit x y = eqBit y x := by
  rw [eqBit_def, eqBit_def]
  by_cases h : x = y
  · subst h; rfl
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Evaluation of `rowRel` at equal rows. -/
@[simp, grind =]
lemma rowRel_self {h w : ℕ} (i : Fin (h * w)) : rowRel i i = 0 := by
  rw [rowRel_def, ite_eq_left rfl]

/-- Evaluation of `rowRel` when `i₁ = i₂`. -/
lemma rowRel_eq_zero {h w : ℕ} {i₁ i₂ : Fin (h * w)} (h1 : i₁ = i₂) : rowRel i₁ i₂ = 0 := by
  rw [rowRel_def, ite_eq_left h1]

/-- Evaluation of `rowRel` for distinct rows in the same row bundle. -/
lemma rowRel_eq_one {h w : ℕ} {i₁ i₂ : Fin (h * w)} (h1 : i₁ ≠ i₂)
    (h2 : rowBundle i₁ = rowBundle i₂) : rowRel i₁ i₂ = 1 := by
  rw [rowRel_def, ite_eq_right h1, ite_eq_left h2]

/-- Evaluation of `rowRel` for rows in different row bundles. -/
lemma rowRel_eq_two {h w : ℕ} {i₁ i₂ : Fin (h * w)} (h2 : rowBundle i₁ ≠ rowBundle i₂) :
    rowRel i₁ i₂ = 2 := by
  have h1 : i₁ ≠ i₂ := fun he ↦ h2 (congrArg rowBundle he)
  rw [rowRel_def, ite_eq_right h1, ite_eq_right h2]

/-- Trichotomy on `rowRel i₁ i₂` carrying both equality and bundle hypotheses. -/
lemma rowRel_cases {h w : ℕ} (i₁ i₂ : Fin (h * w)) :
    (i₁ = i₂ ∧ rowBundle i₁ = rowBundle i₂ ∧ rowRel i₁ i₂ = 0) ∨
    (i₁ ≠ i₂ ∧ rowBundle i₁ = rowBundle i₂ ∧ rowRel i₁ i₂ = 1) ∨
    (i₁ ≠ i₂ ∧ rowBundle i₁ ≠ rowBundle i₂ ∧ rowRel i₁ i₂ = 2) := by
  by_cases h1 : i₁ = i₂
  · exact Or.inl ⟨h1, congrArg rowBundle h1, rowRel_eq_zero h1⟩
  · by_cases h2 : rowBundle i₁ = rowBundle i₂
    · exact Or.inr (Or.inl ⟨h1, h2, rowRel_eq_one h1 h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, rowRel_eq_two h2⟩)

/-- Symmetry of `rowRel`. -/
lemma rowRel_comm {h w : ℕ} (i₁ i₂ : Fin (h * w)) : rowRel i₁ i₂ = rowRel i₂ i₁ := by
  rw [rowRel_def, rowRel_def]
  by_cases h1 : i₁ = i₂
  · subst h1; rfl
  · by_cases h2 : rowBundle i₁ = rowBundle i₂
    · simp only [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_left h2,
        ite_eq_left h2.symm]
    · simp only [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_right h2,
        ite_eq_right (Ne.symm h2)]

/-- Evaluation of `colRel` at equal columns. -/
@[simp, grind =]
lemma colRel_self {h w : ℕ} (j : Fin (h * w)) : colRel j j = 0 := by
  rw [colRel_def, ite_eq_left rfl]

/-- Evaluation of `colRel` when `j₁ = j₂`. -/
lemma colRel_eq_zero {h w : ℕ} {j₁ j₂ : Fin (h * w)} (h1 : j₁ = j₂) : colRel j₁ j₂ = 0 := by
  rw [colRel_def, ite_eq_left h1]

/-- Evaluation of `colRel` for distinct columns in the same column bundle. -/
lemma colRel_eq_one {h w : ℕ} {j₁ j₂ : Fin (h * w)} (h1 : j₁ ≠ j₂)
    (h2 : colBundle j₁ = colBundle j₂) : colRel j₁ j₂ = 1 := by
  rw [colRel_def, ite_eq_right h1, ite_eq_left h2]

/-- Evaluation of `colRel` for columns in different column bundles. -/
lemma colRel_eq_two {h w : ℕ} {j₁ j₂ : Fin (h * w)} (h2 : colBundle j₁ ≠ colBundle j₂) :
    colRel j₁ j₂ = 2 := by
  have h1 : j₁ ≠ j₂ := fun he ↦ h2 (congrArg colBundle he)
  rw [colRel_def, ite_eq_right h1, ite_eq_right h2]

/-- Trichotomy on `colRel j₁ j₂` carrying both equality and bundle hypotheses. -/
lemma colRel_cases {h w : ℕ} (j₁ j₂ : Fin (h * w)) :
    (j₁ = j₂ ∧ colBundle j₁ = colBundle j₂ ∧ colRel j₁ j₂ = 0) ∨
    (j₁ ≠ j₂ ∧ colBundle j₁ = colBundle j₂ ∧ colRel j₁ j₂ = 1) ∨
    (j₁ ≠ j₂ ∧ colBundle j₁ ≠ colBundle j₂ ∧ colRel j₁ j₂ = 2) := by
  by_cases h1 : j₁ = j₂
  · exact Or.inl ⟨h1, congrArg colBundle h1, colRel_eq_zero h1⟩
  · by_cases h2 : colBundle j₁ = colBundle j₂
    · exact Or.inr (Or.inl ⟨h1, h2, colRel_eq_one h1 h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, colRel_eq_two h2⟩)

/-- Symmetry of `colRel`. -/
lemma colRel_comm {h w : ℕ} (j₁ j₂ : Fin (h * w)) : colRel j₁ j₂ = colRel j₂ j₁ := by
  rw [colRel_def, colRel_def]
  by_cases h1 : j₁ = j₂
  · subst h1; rfl
  · by_cases h2 : colBundle j₁ = colBundle j₂
    · simp only [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_left h2,
        ite_eq_left h2.symm]
    · simp only [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_right h2,
        ite_eq_right (Ne.symm h2)]

/-- Evaluation of `boxRel` at equal boxes. -/
@[simp, grind =]
lemma boxRel_self {h w : ℕ} (ℓ : Fin (h * w)) : boxRel ℓ ℓ = 0 := by
  rw [boxRel_def, ite_eq_left rfl]

/-- Symmetry of `boxRel`. -/
lemma boxRel_comm {h w : ℕ} (ℓ₁ ℓ₂ : Fin (h * w)) : boxRel ℓ₁ ℓ₂ = boxRel ℓ₂ ℓ₁ := by
  rw [boxRel_def, boxRel_def]
  by_cases h1 : ℓ₁ = ℓ₂
  · subst h1; rfl
  · by_cases h2 : boxRowBundle ℓ₁ = boxRowBundle ℓ₂ <;>
      by_cases h3 : boxColBundle ℓ₁ = boxColBundle ℓ₂
    · simp only [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_left h2, ite_eq_left h2.symm]
    · simp only [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_left h2, ite_eq_left h2.symm]
    · simp only [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_right h2,
        ite_eq_right (Ne.symm h2), ite_eq_left h3, ite_eq_left h3.symm]
    · simp only [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_right h2,
        ite_eq_right (Ne.symm h2), ite_eq_right h3, ite_eq_right (Ne.symm h3)]

private def boxPt {h w : ℕ} (p : Fin w) (q : Fin h) : Fin (h * w) :=
  ⟨h * p.1 + q.1, by nlinarith [p.2, q.2]⟩

private lemma boxRowBundle_boxPt {h w : ℕ} (p : Fin w) (q : Fin h) :
    boxRowBundle (boxPt p q) = p := by
  ext; rw [val_boxRowBundle]; dsimp only [boxPt]
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt q.2),
    Nat.div_eq_of_lt q.2, Nat.zero_add]

private lemma boxColBundle_boxPt {h w : ℕ} (p : Fin w) (q : Fin h) :
    boxColBundle (boxPt p q) = q := by
  ext; rw [val_boxColBundle]; dsimp only [boxPt]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.2]

private lemma box_eq_iff {h w : ℕ} {ℓ₁ ℓ₂ : Fin (h * w)} :
    ℓ₁ = ℓ₂ ↔ boxRowBundle ℓ₁ = boxRowBundle ℓ₂ ∧ boxColBundle ℓ₁ = boxColBundle ℓ₂ := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ Fin.ext ?_⟩
  have h1' : ℓ₁.1 / h = ℓ₂.1 / h := by simpa [val_boxRowBundle] using congrArg Fin.val h1
  have h2' : ℓ₁.1 % h = ℓ₂.1 % h := by simpa [val_boxColBundle] using congrArg Fin.val h2
  rw [← Nat.div_add_mod ℓ₁.1 h, ← Nat.div_add_mod ℓ₂.1 h, h1', h2']

private lemma boxPt_bundles {h w : ℕ} (ℓ : Fin (h * w)) :
    boxPt (boxRowBundle ℓ) (boxColBundle ℓ) = ℓ :=
  box_eq_iff.mpr ⟨boxRowBundle_boxPt _ _, boxColBundle_boxPt _ _⟩

/-- Bundle characterization of `boxRel ℓ₁ ℓ₂` via `boxRowBundle` and `boxColBundle`. -/
lemma boxRel_eq_ite {h w : ℕ} (ℓ₁ ℓ₂ : Fin (h * w)) :
    boxRel ℓ₁ ℓ₂ = if boxRowBundle ℓ₁ = boxRowBundle ℓ₂ then
      (if boxColBundle ℓ₁ = boxColBundle ℓ₂ then 0 else 1)
    else if boxColBundle ℓ₁ = boxColBundle ℓ₂ then 2 else 3 := by
  rw [boxRel_def]
  by_cases h1 : boxRowBundle ℓ₁ = boxRowBundle ℓ₂ <;>
    by_cases h2 : boxColBundle ℓ₁ = boxColBundle ℓ₂ <;> simp [box_eq_iff, h1, h2]

private lemma c_congr_pair (c : Fin 69 → ℝ) {base : ℕ}
    {u₁ u₂ s₁ s₂ : Fin 2} (hu : u₁ = u₂) (hs : s₁ = s₂)
    (h₁ : base + 2 * u₁.1 + s₁.1 < 69) (h₂ : base + 2 * u₂.1 + s₂.1 < 69) :
    c ⟨base + 2 * u₁.1 + s₁.1, h₁⟩ = c ⟨base + 2 * u₂.1 + s₂.1, h₂⟩ := by
  subst hu hs; rfl

/-- Transposition criterion for `relMat c` via symmetry across off-diagonal relation pairs. -/
theorem transpose_relMat_of_swap {h w : ℕ} {c : Fin 69 → ℝ}
    (h1 : ∀ a : Fin 3, c ⟨12 + a.1, by omega⟩ = c ⟨9 + a.1, by omega⟩)
    (h2 : ∀ b : Fin 3, c ⟨24 + b.1, by omega⟩ = c ⟨21 + b.1, by omega⟩)
    (h3 : ∀ s : Fin 2, c ⟨29 + s.1, by omega⟩ = c ⟨27 + s.1, by omega⟩)
    (h4 : ∀ b : Fin 4, c ⟨41 + b.1, by omega⟩ = c ⟨37 + b.1, by omega⟩)
    (h5 : ∀ u s : Fin 2, c ⟨49 + 2 * u.1 + s.1, by omega⟩ = c ⟨45 + 2 * u.1 + s.1, by omega⟩)
    (h6 : ∀ v s : Fin 2, c ⟨57 + 2 * v.1 + s.1, by omega⟩ = c ⟨53 + 2 * v.1 + s.1, by omega⟩) :
    (relMat (h := h) (w := w) c)ᵀ = relMat c := by
  ext e f
  simp only [Matrix.transpose_apply, relMat_apply]
  rcases e with ⟨i₁, j₁⟩ | ⟨i₁, k₁⟩ | ⟨j₁, k₁⟩ | ⟨ℓ₁, k₁⟩ <;>
    rcases f with ⟨i₂, j₂⟩ | ⟨i₂, k₂⟩ | ⟨j₂, k₂⟩ | ⟨ℓ₂, k₂⟩ <;>
    simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rs_rc, edgeRelIdx_rs_rs,
      edgeRelIdx_rc_cs, edgeRelIdx_cs_rc, edgeRelIdx_rs_cs, edgeRelIdx_cs_rs, edgeRelIdx_cs_cs,
      edgeRelIdx_rc_bs, edgeRelIdx_bs_rc, edgeRelIdx_rs_bs, edgeRelIdx_bs_rs, edgeRelIdx_cs_bs,
      edgeRelIdx_bs_cs, edgeRelIdx_bs_bs]
  · simp only [rowRel_comm, colRel_comm]
  · simp only [rowRel_comm]; exact h1 _
  · simp only [colRel_comm]; exact h2 _
  · simp only [boxRel_comm]; exact h4 _
  · simp only [rowRel_comm]; exact (h1 _).symm
  · simp only [rowRel_comm, eqBit_comm]
  · simp only [eqBit_comm]; exact h3 _
  · rw [c_congr_pair c (eqBit_comm _ _) (eqBit_comm _ _) _ (by omega)]; exact h5 _ _
  · simp only [colRel_comm]; exact (h2 _).symm
  · simp only [eqBit_comm]; exact (h3 _).symm
  · simp only [colRel_comm, eqBit_comm]
  · rw [c_congr_pair c (eqBit_comm _ _) (eqBit_comm _ _) _ (by omega)]; exact h6 _ _
  · simp only [boxRel_comm]; exact (h4 _).symm
  · rw [c_congr_pair c (eqBit_comm _ _) (eqBit_comm _ _) _ (by omega)]; exact (h5 _ _).symm
  · rw [c_congr_pair c (eqBit_comm _ _) (eqBit_comm _ _) _ (by omega)]; exact (h6 _ _).symm
  · simp only [boxRel_comm, eqBit_comm]

/-! ### Summation identities over bundles, boxes, and edges -/

/-- Sum over `Fin m` of a function of `eqBit a x`. -/
lemma sum_eqBit {m : ℕ} (hm : 1 ≤ m) (a : Fin m) (F : Fin 2 → ℝ) :
    ∑ x : Fin m, F (eqBit a x) = F 0 + ((m : ℝ) - 1) * F 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hrest : ∑ x ∈ Finset.univ.erase a, F (eqBit a x) = ∑ _x ∈ Finset.univ.erase a, F 1 :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [eqBit_def, ite_eq_right (Finset.mem_erase.mp hx).1.symm]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one, eqBit_def, ite_eq_left rfl]

/-- Sum of `F (rowRel i₀ i)` over `rowsInBundle h p`. -/
lemma sum_rowRel_inBundle {h w : ℕ} (hh : 1 ≤ h) (i₀ : Fin (h * w)) (p : Fin w)
    (F : Fin 3 → ℝ) :
    ∑ i ∈ rowsInBundle h p, F (rowRel i₀ i) =
      if rowBundle i₀ = p then F 0 + ((h : ℝ) - 1) * F 1 else (h : ℝ) * F 2 := by
  by_cases hp : rowBundle i₀ = p
  · simp only [hp, ↓reduceIte]
    have hmem : i₀ ∈ rowsInBundle h p := mem_rowsInBundle_iff.mpr hp
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ i ∈ (rowsInBundle h p).erase i₀, F (rowRel i₀ i) =
        ∑ _i ∈ (rowsInBundle h p).erase i₀, F 1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne : i₀ ≠ i := (Finset.mem_erase.mp hi).1.symm
        have hb : rowBundle i₀ = rowBundle i :=
          hp.trans (mem_rowsInBundle_iff.mp (Finset.mem_erase.mp hi).2).symm
        rw [rowRel_def, ite_eq_right hne, ite_eq_left hb]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hmem, card_rowsInBundle, nsmul_eq_mul,
      Nat.cast_sub hh, Nat.cast_one, rowRel_def, ite_eq_left rfl]
  · simp only [hp, ↓reduceIte]
    have hall : ∑ i ∈ rowsInBundle h p, F (rowRel i₀ i) = ∑ _i ∈ rowsInBundle h p, F 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hb : rowBundle i₀ ≠ rowBundle i := by rwa [mem_rowsInBundle_iff.mp hi]
        have hne : i₀ ≠ i := fun h0 ↦ hb (congrArg rowBundle h0)
        rw [rowRel_def, ite_eq_right hne, ite_eq_right hb]
    rw [hall, Finset.sum_const, card_rowsInBundle, nsmul_eq_mul]

/-- Sum of `F (colRel j₀ j)` over `colsInBundle w q`. -/
lemma sum_colRel_inBundle {h w : ℕ} (hw : 1 ≤ w) (j₀ : Fin (h * w)) (q : Fin h)
    (F : Fin 3 → ℝ) :
    ∑ j ∈ colsInBundle w q, F (colRel j₀ j) =
      if colBundle j₀ = q then F 0 + ((w : ℝ) - 1) * F 1 else (w : ℝ) * F 2 := by
  by_cases hq : colBundle j₀ = q
  · simp only [hq, ↓reduceIte]
    have hmem : j₀ ∈ colsInBundle w q := mem_colsInBundle_iff.mpr hq
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ j ∈ (colsInBundle w q).erase j₀, F (colRel j₀ j) =
        ∑ _j ∈ (colsInBundle w q).erase j₀, F 1 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : j₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hb : colBundle j₀ = colBundle j :=
          hq.trans (mem_colsInBundle_iff.mp (Finset.mem_erase.mp hj).2).symm
        rw [colRel_def, ite_eq_right hne, ite_eq_left hb]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hmem, card_colsInBundle, nsmul_eq_mul,
      Nat.cast_sub hw, Nat.cast_one, colRel_def, ite_eq_left rfl]
  · simp only [hq, ↓reduceIte]
    have hall : ∑ j ∈ colsInBundle w q, F (colRel j₀ j) = ∑ _j ∈ colsInBundle w q, F 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hb : colBundle j₀ ≠ colBundle j := by rwa [mem_colsInBundle_iff.mp hj]
        have hne : j₀ ≠ j := fun h0 ↦ hb (congrArg colBundle h0)
        rw [colRel_def, ite_eq_right hne, ite_eq_right hb]
    rw [hall, Finset.sum_const, card_colsInBundle, nsmul_eq_mul]

private lemma sum_rows_fiberwise {h w : ℕ} (f : Fin (h * w) → ℝ) :
    ∑ i : Fin (h * w), f i = ∑ p : Fin w, ∑ i ∈ rowsInBundle h p, f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := rowBundle) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [rowsInBundle_def]

private lemma sum_cols_fiberwise {h w : ℕ} (f : Fin (h * w) → ℝ) :
    ∑ j : Fin (h * w), f j = ∑ q : Fin h, ∑ j ∈ colsInBundle w q, f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := colBundle) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [colsInBundle_def]

/-- Sum of `F (rowRel i₀ i)` over all rows `i : Fin (h * w)`. -/
lemma sum_rowRel {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (i₀ : Fin (h * w)) (F : Fin 3 → ℝ) :
    ∑ i : Fin (h * w), F (rowRel i₀ i) =
      F 0 + ((h : ℝ) - 1) * F 1 + (h : ℝ) * ((w : ℝ) - 1) * F 2 := by
  rw [sum_rows_fiberwise]; simp_rw [sum_rowRel_inBundle hh i₀ _ F]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (rowBundle i₀))]
  have hrest : ∑ p ∈ Finset.univ.erase (rowBundle i₀),
      (if rowBundle i₀ = p then F 0 + ((h : ℝ) - 1) * F 1 else (h : ℝ) * F 2) =
      ∑ _p ∈ Finset.univ.erase (rowBundle i₀), (h : ℝ) * F 2 :=
    Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_erase.mp hp).1.symm]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hw, Nat.cast_one]; simp; ring

/-- Sum of `F (colRel j₀ j)` over all columns `j : Fin (h * w)`. -/
lemma sum_colRel {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (j₀ : Fin (h * w)) (F : Fin 3 → ℝ) :
    ∑ j : Fin (h * w), F (colRel j₀ j) =
      F 0 + ((w : ℝ) - 1) * F 1 + (w : ℝ) * ((h : ℝ) - 1) * F 2 := by
  rw [sum_cols_fiberwise]; simp_rw [sum_colRel_inBundle hw j₀ _ F]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (colBundle j₀))]
  have hrest : ∑ q ∈ Finset.univ.erase (colBundle j₀),
      (if colBundle j₀ = q then F 0 + ((w : ℝ) - 1) * F 1 else (w : ℝ) * F 2) =
      ∑ _q ∈ Finset.univ.erase (colBundle j₀), (w : ℝ) * F 2 :=
    Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_erase.mp hq).1.symm]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hh, Nat.cast_one]; simp; ring

/-- Sum of `F (eqBit p₀ (rowBundle i))` over all rows `i : Fin (h * w)`. -/
lemma sum_eqBit_rowBundle {h w : ℕ} (hw : 1 ≤ w) (p₀ : Fin w) (F : Fin 2 → ℝ) :
    ∑ i : Fin (h * w), F (eqBit p₀ (rowBundle i)) =
      (h : ℝ) * F 0 + (h : ℝ) * ((w : ℝ) - 1) * F 1 := by
  rw [sum_rows_fiberwise]
  have h1 (p : Fin w) : ∑ i ∈ rowsInBundle h p, F (eqBit p₀ (rowBundle i)) =
      (h : ℝ) * F (eqBit p₀ p) := by
    rw [show ∑ i ∈ rowsInBundle h p, F (eqBit p₀ (rowBundle i)) =
      ∑ _i ∈ rowsInBundle h p, F (eqBit p₀ p) from
        Finset.sum_congr rfl fun i hi ↦ by rw [mem_rowsInBundle_iff.mp hi],
      Finset.sum_const, card_rowsInBundle, nsmul_eq_mul]
  simp_rw [h1, ← Finset.mul_sum, sum_eqBit hw p₀ F]; ring

/-- Sum of `F (eqBit q₀ (colBundle j))` over all columns `j : Fin (h * w)`. -/
lemma sum_eqBit_colBundle {h w : ℕ} (hh : 1 ≤ h) (q₀ : Fin h) (F : Fin 2 → ℝ) :
    ∑ j : Fin (h * w), F (eqBit q₀ (colBundle j)) =
      (w : ℝ) * F 0 + (w : ℝ) * ((h : ℝ) - 1) * F 1 := by
  rw [sum_cols_fiberwise]
  have h1 (q : Fin h) : ∑ j ∈ colsInBundle w q, F (eqBit q₀ (colBundle j)) =
      (w : ℝ) * F (eqBit q₀ q) := by
    rw [show ∑ j ∈ colsInBundle w q, F (eqBit q₀ (colBundle j)) =
      ∑ _j ∈ colsInBundle w q, F (eqBit q₀ q) from
        Finset.sum_congr rfl fun j hj ↦ by rw [mem_colsInBundle_iff.mp hj],
      Finset.sum_const, card_colsInBundle, nsmul_eq_mul]
  simp_rw [h1, ← Finset.mul_sum, sum_eqBit hh q₀ F]; ring

/-- Sum over boxes in row bundle `p` rewritten over column-bundle indices `Fin h`. -/
lemma sum_boxes_inRowBundle {h w : ℕ} (p : Fin w) (f : Fin h → ℝ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p), f (boxColBundle ℓ) =
      ∑ q : Fin h, f q :=
  Finset.sum_nbij boxColBundle (fun _ _ ↦ Finset.mem_univ _)
    (fun _ h₁ _ h₂ heq ↦ box_eq_iff.mpr
      ⟨(Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm, heq⟩)
    (fun q _ ↦ ⟨boxPt p q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, boxRowBundle_boxPt p q⟩,
      boxColBundle_boxPt p q⟩)
    (fun _ _ ↦ rfl)

/-- Sum over boxes in column bundle `q` rewritten over row-bundle indices `Fin w`. -/
lemma sum_boxes_inColBundle {h w : ℕ} (q : Fin h) (f : Fin w → ℝ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q), f (boxRowBundle ℓ) =
      ∑ p : Fin w, f p :=
  Finset.sum_nbij boxRowBundle (fun _ _ ↦ Finset.mem_univ _)
    (fun _ h₁ _ h₂ heq ↦ box_eq_iff.mpr
      ⟨heq, (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm⟩)
    (fun p _ ↦ ⟨boxPt p q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, boxColBundle_boxPt p q⟩,
      boxRowBundle_boxPt p q⟩)
    (fun _ _ ↦ rfl)

private lemma sum_boxes_inRowBundle_all {h w : ℕ} (p : Fin w) (f : Fin (h * w) → ℝ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p), f ℓ =
      ∑ q : Fin h, f (boxPt p q) :=
  Finset.sum_nbij boxColBundle (fun _ _ ↦ Finset.mem_univ _)
    (fun _ h₁ _ h₂ heq ↦ box_eq_iff.mpr
      ⟨(Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm, heq⟩)
    (fun q _ ↦ ⟨boxPt p q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, boxRowBundle_boxPt p q⟩,
      boxColBundle_boxPt p q⟩)
    (fun ℓ hℓ ↦ by rw [← (Finset.mem_filter.mp hℓ).2, boxPt_bundles])

private lemma sum_boxes_inColBundle_all {h w : ℕ} (q : Fin h) (f : Fin (h * w) → ℝ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q), f ℓ =
      ∑ p : Fin w, f (boxPt p q) :=
  Finset.sum_nbij boxRowBundle (fun _ _ ↦ Finset.mem_univ _)
    (fun _ h₁ _ h₂ heq ↦ box_eq_iff.mpr
      ⟨heq, (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm⟩)
    (fun p _ ↦ ⟨boxPt p q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, boxColBundle_boxPt p q⟩,
      boxRowBundle_boxPt p q⟩)
    (fun ℓ hℓ ↦ by rw [← (Finset.mem_filter.mp hℓ).2, boxPt_bundles])

/-- Number of boxes in row bundle `p` is `h`. -/
lemma card_filter_boxRowBundle {h w : ℕ} (p : Fin w) :
    (Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p)).card = h := by
  have h1 := sum_boxes_inRowBundle (h := h) p (fun _ : Fin h ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  exact Nat.cast_injective (R := ℝ) h1

/-- Number of boxes in column bundle `q` is `w`. -/
lemma card_filter_boxColBundle {h w : ℕ} (q : Fin h) :
    (Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q)).card = w := by
  have h1 := sum_boxes_inColBundle (w := w) q (fun _ : Fin w ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  exact Nat.cast_injective (R := ℝ) h1

/-- Sum of `F (boxRel ℓ₀ ℓ)` over boxes `ℓ` in row bundle `p`. -/
lemma sum_boxRel_inRowBundle {h w : ℕ} (hh : 1 ≤ h) (ℓ₀ : Fin (h * w)) (p : Fin w)
    (F : Fin 4 → ℝ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p), F (boxRel ℓ₀ ℓ) =
      if boxRowBundle ℓ₀ = p then F 0 + ((h : ℝ) - 1) * F 1 else F 2 + ((h : ℝ) - 1) * F 3 := by
  rw [sum_boxes_inRowBundle_all]
  have hval (q : Fin h) : boxRel ℓ₀ (boxPt p q) =
      if boxRowBundle ℓ₀ = p then (if eqBit (boxColBundle ℓ₀) q = 0 then 0 else 1)
      else if eqBit (boxColBundle ℓ₀) q = 0 then 2 else 3 := by
    rw [boxRel_eq_ite, boxRowBundle_boxPt, boxColBundle_boxPt]
    by_cases hp : boxRowBundle ℓ₀ = p <;> by_cases hq : boxColBundle ℓ₀ = q <;>
      simp [eqBit_def, hp, hq]
  simp_rw [hval]; split_ifs
  · simpa using sum_eqBit hh (boxColBundle ℓ₀) (fun s ↦ F (if s = 0 then 0 else 1))
  · simpa using sum_eqBit hh (boxColBundle ℓ₀) (fun s ↦ F (if s = 0 then 2 else 3))

/-- Sum of `F (boxRel ℓ₀ ℓ)` over boxes `ℓ` in column bundle `q`. -/
lemma sum_boxRel_inColBundle {h w : ℕ} (hw : 1 ≤ w) (ℓ₀ : Fin (h * w)) (q : Fin h)
    (F : Fin 4 → ℝ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q), F (boxRel ℓ₀ ℓ) =
      if boxColBundle ℓ₀ = q then F 0 + ((w : ℝ) - 1) * F 2 else F 1 + ((w : ℝ) - 1) * F 3 := by
  rw [sum_boxes_inColBundle_all]
  have hval (p : Fin w) : boxRel ℓ₀ (boxPt p q) =
      if boxColBundle ℓ₀ = q then (if eqBit (boxRowBundle ℓ₀) p = 0 then 0 else 2)
      else if eqBit (boxRowBundle ℓ₀) p = 0 then 1 else 3 := by
    rw [boxRel_eq_ite, boxRowBundle_boxPt, boxColBundle_boxPt]
    by_cases hp : boxRowBundle ℓ₀ = p <;> by_cases hq : boxColBundle ℓ₀ = q <;>
      simp [eqBit_def, hp, hq]
  simp_rw [hval]; split_ifs
  · simpa using sum_eqBit hw (boxRowBundle ℓ₀) (fun s ↦ F (if s = 0 then 0 else 2))
  · simpa using sum_eqBit hw (boxRowBundle ℓ₀) (fun s ↦ F (if s = 0 then 1 else 3))

/-- Sum of `F (boxRel ℓ₀ (sudokuBox i j))` over all columns `j : Fin (h * w)`. -/
lemma sum_boxRel_sudokuBox_right {h w : ℕ} (hh : 1 ≤ h) (ℓ₀ i : Fin (h * w)) (F : Fin 4 → ℝ) :
    ∑ j : Fin (h * w), F (boxRel ℓ₀ (sudokuBox i j)) =
      (w : ℝ) * (if boxRowBundle ℓ₀ = rowBundle i then F 0 + ((h : ℝ) - 1) * F 1
        else F 2 + ((h : ℝ) - 1) * F 3) := by
  rw [sum_cols_fiberwise]
  have hfib (q : Fin h) : ∑ j ∈ colsInBundle w q, F (boxRel ℓ₀ (sudokuBox i j)) =
      (w : ℝ) * F (boxRel ℓ₀ (boxPt (rowBundle i) q)) := by
    have h1 : ∑ j ∈ colsInBundle w q, F (boxRel ℓ₀ (sudokuBox i j)) =
        ∑ _j ∈ colsInBundle w q, F (boxRel ℓ₀ (boxPt (rowBundle i) q)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [show sudokuBox i j = boxPt (rowBundle i) q from box_eq_iff.mpr
          ⟨by rw [boxRowBundle_sudokuBox, boxRowBundle_boxPt],
           by rw [boxColBundle_sudokuBox, boxColBundle_boxPt, mem_colsInBundle_iff.mp hj]⟩]
    rw [h1, Finset.sum_const, card_colsInBundle, nsmul_eq_mul]
  simp_rw [hfib]
  rw [← Finset.mul_sum, ← sum_boxes_inRowBundle_all (rowBundle i) (fun ℓ ↦ F (boxRel ℓ₀ ℓ)),
    sum_boxRel_inRowBundle hh]

/-- Sum of `F (boxRel ℓ₀ (sudokuBox i j))` over all rows `i : Fin (h * w)`. -/
lemma sum_boxRel_sudokuBox_left {h w : ℕ} (hw : 1 ≤ w) (ℓ₀ j : Fin (h * w)) (F : Fin 4 → ℝ) :
    ∑ i : Fin (h * w), F (boxRel ℓ₀ (sudokuBox i j)) =
      (h : ℝ) * (if boxColBundle ℓ₀ = colBundle j then F 0 + ((w : ℝ) - 1) * F 2
        else F 1 + ((w : ℝ) - 1) * F 3) := by
  rw [sum_rows_fiberwise]
  have hfib (p : Fin w) : ∑ i ∈ rowsInBundle h p, F (boxRel ℓ₀ (sudokuBox i j)) =
      (h : ℝ) * F (boxRel ℓ₀ (boxPt p (colBundle j))) := by
    have h1 : ∑ i ∈ rowsInBundle h p, F (boxRel ℓ₀ (sudokuBox i j)) =
        ∑ _i ∈ rowsInBundle h p, F (boxRel ℓ₀ (boxPt p (colBundle j))) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [show sudokuBox i j = boxPt p (colBundle j) from box_eq_iff.mpr
          ⟨by rw [boxRowBundle_sudokuBox, boxRowBundle_boxPt, mem_rowsInBundle_iff.mp hi],
           by rw [boxColBundle_sudokuBox, boxColBundle_boxPt]⟩]
    rw [h1, Finset.sum_const, card_rowsInBundle, nsmul_eq_mul]
  simp_rw [hfib]
  rw [← Finset.mul_sum, ← sum_boxes_inColBundle_all (colBundle j) (fun ℓ ↦ F (boxRel ℓ₀ ℓ)),
    sum_boxRel_inColBundle hw]

/-- Sum over `boxCells ℓ` written as an iterated sum over `rowsInBundle` and `colsInBundle`. -/
lemma sum_boxCells_prod {h w : ℕ} (ℓ : Fin (h * w)) (F : Fin (h * w) × Fin (h * w) → ℝ) :
    ∑ p ∈ boxCells ℓ, F p =
      ∑ i ∈ rowsInBundle h (boxRowBundle ℓ),
        ∑ j ∈ colsInBundle w (boxColBundle ℓ), F (i, j) := by
  rw [show boxCells ℓ = rowsInBundle h (boxRowBundle ℓ) ×ˢ colsInBundle w (boxColBundle ℓ) by
    ext ⟨i, j⟩; simp [sudokuBox_eq_iff], Finset.sum_product]

private def edgeEquiv (h w : ℕ) : Fin 4 × Fin (h * w) × Fin (h * w) ≃ SudokuEdge h w where
  toFun p := match p.1 with
    | 0 => .rc p.2.1 p.2.2 | 1 => .rs p.2.1 p.2.2 | 2 => .cs p.2.1 p.2.2 | 3 => .bs p.2.1 p.2.2
  invFun | .rc i j => (0, i, j) | .rs i k => (1, i, k) | .cs j k => (2, j, k) | .bs ℓ k => (3, ℓ, k)
  left_inv p := by rcases p with ⟨t, a, b⟩; fin_cases t <;> rfl
  right_inv e := by cases e <;> rfl

private lemma edgeEquiv_0 {h w : ℕ} (i j : Fin (h * w)) :
    edgeEquiv h w (0, i, j) = .rc i j := rfl
private lemma edgeEquiv_1 {h w : ℕ} (i k : Fin (h * w)) :
    edgeEquiv h w (1, i, k) = .rs i k := rfl
private lemma edgeEquiv_2 {h w : ℕ} (j k : Fin (h * w)) :
    edgeEquiv h w (2, j, k) = .cs j k := rfl
private lemma edgeEquiv_3 {h w : ℕ} (ℓ k : Fin (h * w)) :
    edgeEquiv h w (3, ℓ, k) = .bs ℓ k := rfl

/-- Decomposition of a sum over all `SudokuEdge h w` into the four edge-type blocks. -/
lemma sum_sudokuEdge {h w : ℕ} (f : SudokuEdge h w → ℝ) :
    ∑ e : SudokuEdge h w, f e =
      (∑ i, ∑ j, f (.rc i j)) + (∑ i, ∑ k, f (.rs i k)) +
        (∑ j, ∑ k, f (.cs j k)) + (∑ ℓ, ∑ k, f (.bs ℓ k)) := by
  rw [← Equiv.sum_comp (edgeEquiv h w) f, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [Fintype.sum_prod_type, edgeEquiv_0, edgeEquiv_1, edgeEquiv_2, edgeEquiv_3]

/-! ### Right-multiplication formulas for `P * normalMatrix h w` -/

private lemma mul_normalMatrix_apply {h w : ℕ}
    (P : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) (e f : SudokuEdge h w) :
    (P * normalMatrix h w) e f =
      ∑ t : SudokuTile h w, if f ∈ tileEdges t then
        P e (.rc t.1 t.2.1) + P e (.rs t.1 t.2.2) + P e (.cs t.2.1 t.2.2) +
          P e (.bs (sudokuBox t.1 t.2.1) t.2.2) else 0 := by
  have h1 : (P * normalMatrix h w) e f = ((normalMatrix h w) *ᵥ fun g ↦ P e g) f := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [← Matrix.transpose_apply (normalMatrix h w), transpose_normalMatrix, mul_comm]
  rw [h1, normalMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [tileIncidenceMatrix_apply, transpose_tileIncidenceMatrix_mulVec_apply]; split_ifs <;> simp

private lemma sum_ite_const {α : Type*} [Fintype α] (Q : Prop) [Decidable Q] (g : α → ℝ) :
    (∑ x : α, if Q then g x else 0) = if Q then ∑ x : α, g x else 0 := by split_ifs <;> simp

/-- Entry `(e, .rc i j)` of `P * normalMatrix h w`. -/
lemma mul_normalMatrix_rc {h w : ℕ} (P : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ)
    (e : SudokuEdge h w) (i j : Fin (h * w)) :
    (P * normalMatrix h w) e (.rc i j) =
      (h * w : ℝ) * P e (.rc i j) + (∑ k, P e (.rs i k)) + (∑ k, P e (.cs j k)) +
        ∑ k, P e (.bs (sudokuBox i j) k) := by
  rw [mul_normalMatrix_apply]
  simp_rw [Fintype.sum_prod_type, mem_tileEdges_iff, SudokuEdge.rc.injEq, reduceCtorEq, or_false,
    ite_and, sum_ite_const]
  simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_assoc]

/-- Entry `(e, .rs i k)` of `P * normalMatrix h w`. -/
lemma mul_normalMatrix_rs {h w : ℕ} (P : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ)
    (e : SudokuEdge h w) (i k : Fin (h * w)) :
    (P * normalMatrix h w) e (.rs i k) =
      (∑ j, P e (.rc i j)) + (h * w : ℝ) * P e (.rs i k) + (∑ j, P e (.cs j k)) +
        ∑ j, P e (.bs (sudokuBox i j) k) := by
  rw [mul_normalMatrix_apply]
  simp_rw [Fintype.sum_prod_type, mem_tileEdges_iff, SudokuEdge.rs.injEq, reduceCtorEq, false_or,
    or_false, ite_and, sum_ite_const]
  simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_assoc]

/-- Entry `(e, .cs j k)` of `P * normalMatrix h w`. -/
lemma mul_normalMatrix_cs {h w : ℕ} (P : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ)
    (e : SudokuEdge h w) (j k : Fin (h * w)) :
    (P * normalMatrix h w) e (.cs j k) =
      (∑ i, P e (.rc i j)) + (∑ i, P e (.rs i k)) + (h * w : ℝ) * P e (.cs j k) +
        ∑ i, P e (.bs (sudokuBox i j) k) := by
  rw [mul_normalMatrix_apply]
  simp_rw [Fintype.sum_prod_type, mem_tileEdges_iff, SudokuEdge.cs.injEq, reduceCtorEq, false_or,
    or_false, ite_and, sum_ite_const]
  simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_assoc]

/-- Entry `(e, .bs ℓ k)` of `P * normalMatrix h w`. -/
lemma mul_normalMatrix_bs {h w : ℕ} (P : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ)
    (e : SudokuEdge h w) (ℓ k : Fin (h * w)) :
    (P * normalMatrix h w) e (.bs ℓ k) =
      (∑ p ∈ boxCells ℓ, P e (.rc p.1 p.2)) + (∑ p ∈ boxCells ℓ, P e (.rs p.1 k)) +
        (∑ p ∈ boxCells ℓ, P e (.cs p.2 k)) + (h * w : ℝ) * P e (.bs ℓ k) := by
  rw [mul_normalMatrix_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, mem_tileEdges_iff, SudokuEdge.bs.injEq, reduceCtorEq, false_or,
    ite_and, eq_comm (a := ℓ)]
  simp only [sum_ite_const, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Fintype.sum_prod_type (f := fun p : Fin (h * w) × Fin (h * w) ↦ if sudokuBox p.1 p.2 = ℓ
    then P e (.rc p.1 p.2) + P e (.rs p.1 k) + P e (.cs p.2 k) +
      P e (.bs (sudokuBox p.1 p.2) k) else 0),
    ← Finset.sum_filter, ← boxCells_def]
  simp only [Finset.sum_add_distrib]
  rw [show ∑ p ∈ boxCells ℓ, P e (.bs (sudokuBox p.1 p.2) k) = ∑ _p ∈ boxCells ℓ, P e (.bs ℓ k)
    from Finset.sum_congr rfl fun p hp ↦ by rw [mem_boxCells_iff.mp hp],
    Finset.sum_const, card_boxCells, nsmul_eq_mul, Nat.cast_mul]

end Papers.arxiv_2310_15279
