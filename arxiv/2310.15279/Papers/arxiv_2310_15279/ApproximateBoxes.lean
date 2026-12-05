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

public import Papers.arxiv_2310_15279.PentadokuAndCages
public import Mathlib.Analysis.Matrix.Normed

import Papers.arxiv_2310_15279.InverseNormBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Rectangular Polyomino Boxes and Section 7 Analysis

Formalizes Section 7 of Dukes and Nimegeers (`arXiv:2310.15279v3`) under
standard Lean axioms: entry formulas for `polyominoNormalMatrix` (`M'`), explicit refutations of
`\eqref{eq:alpha}` and `\eqref{eq:triangle-ineq}`
(`two_mul_n_le_linfty_opNorm_normalMatrix_sub_polyomino`,
`not_linfty_opNorm_normalMatrix_sub_polyomino_le`, `not_eq_alpha_norm_bound`,
`not_eq_triangle_ineq_norm_bound`), sharp `12 α n` `.bs`-row bound, `‖M' - M̃'‖ ≤ 4 δ n` under
`(1 - δ)`-availability, and a genuine 4-connected two-cell counterexample disproving unmodified
Proposition 7.1 (`not_prop_alpha_approx_fractionalCompletion`) for all `α, ε > 0` and large
`h, w`.

## Source correspondence

- `\label{sec:vars}` (`linear-sudoku-arxiv3.tex`,
  lines 1700--1722): entry formulas for `polyominoNormalMatrix`.
- `\eqref{eq:alpha}` and `\eqref{eq:triangle-ineq}` (`linear-sudoku-arxiv3.tex`,
  lines 1721--1732): `two_mul_n_le_linfty_opNorm_normalMatrix_sub_polyomino`,
  `not_linfty_opNorm_normalMatrix_sub_polyomino_le`, `not_eq_alpha_norm_bound`,
  `not_eq_triangle_ineq_norm_bound`, `sum_abs_normalMatrix_sub_polyomino_bs_le`,
  `linfty_opNorm_polyominoNormalMatrixDelta_le`, `sum_abs_normalMatrix_sub_bordered_bs_le`.
- Proposition 7.1 (`linear-sudoku-arxiv3.tex`, lines 1737--1739):
  `not_prop_alpha_approx_fractionalCompletion`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix Matrix.Norms.Operator

/-! ### Part 1: Entry formulas for `polyominoNormalMatrix` (`M'`) -/

/-- Every tile has four distinct edges under any cage partition `box'`. -/
@[simp] theorem card_polyominoTileEdges {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (t : SudokuTile h w) :
    (polyominoTileEdges box' t).card = 4 := by rw [polyominoTileEdges_def]; simp

private lemma polyominoNormalMatrix_symm {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (e f : SudokuEdge h w) :
    polyominoNormalMatrix box' e f = polyominoNormalMatrix box' f e := by
  simpa [Matrix.transpose_apply] using
    congrFun (congrFun (transpose_polyominoNormalMatrix box') f) e

private lemma mem_polyomino_rc {h w : ℕ} {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {i j : Fin (h * w)} {t : SudokuTile h w} :
    .rc i j ∈ polyominoTileEdges box' t ↔ t.1 = i ∧ t.2.1 = j := by
  simp [mem_polyominoTileEdges_iff, eq_comm]

private lemma mem_polyomino_rs {h w : ℕ} {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {i k : Fin (h * w)} {t : SudokuTile h w} :
    .rs i k ∈ polyominoTileEdges box' t ↔ t.1 = i ∧ t.2.2 = k := by
  simp [mem_polyominoTileEdges_iff, eq_comm]

private lemma mem_polyomino_cs {h w : ℕ} {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {j k : Fin (h * w)} {t : SudokuTile h w} :
    .cs j k ∈ polyominoTileEdges box' t ↔ t.2.1 = j ∧ t.2.2 = k := by
  simp [mem_polyominoTileEdges_iff, eq_comm]

private lemma mem_polyomino_bs {h w : ℕ} {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    {ℓ k : Fin (h * w)} {t : SudokuTile h w} :
    .bs ℓ k ∈ polyominoTileEdges box' t ↔ box' t.1 t.2.1 = ℓ ∧ t.2.2 = k := by
  simp [mem_polyominoTileEdges_iff, eq_comm]

private lemma card_filter_mem_polyominoTileEdges {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    (e : SudokuEdge h w) :
    (Finset.univ.filter (fun t : SudokuTile h w ↦ e ∈ polyominoTileEdges box' t)).card = h * w := by
  cases e with
  | rc i j =>
    have hs : Finset.univ.filter (fun t : SudokuTile h w ↦ .rc i j ∈ polyominoTileEdges box' t) =
        Finset.univ.image (fun k ↦ (i, j, k)) := by ext ⟨_, _, _⟩; simp [eq_comm]
    rw [hs, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), Finset.card_univ,
      Fintype.card_fin]
  | rs i k =>
    have hs : Finset.univ.filter (fun t : SudokuTile h w ↦ .rs i k ∈ polyominoTileEdges box' t) =
        Finset.univ.image (fun j ↦ (i, j, k)) := by ext ⟨_, _, _⟩; simp [eq_comm]
    rw [hs, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), Finset.card_univ,
      Fintype.card_fin]
  | cs j k =>
    have hs : Finset.univ.filter (fun t : SudokuTile h w ↦ .cs j k ∈ polyominoTileEdges box' t) =
        Finset.univ.image (fun i ↦ (i, j, k)) := by ext ⟨_, _, _⟩; simp [eq_comm]
    rw [hs, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), Finset.card_univ,
      Fintype.card_fin]
  | bs ℓ k =>
    have hs : Finset.univ.filter (fun t : SudokuTile h w ↦ .bs ℓ k ∈ polyominoTileEdges box' t) =
        (boxCells' box' ℓ).image (fun p ↦ (p.1, p.2, k)) := by ext ⟨_, _, _⟩; simp [eq_comm]
    rw [hs, Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h),
      isValidBoxPartition_iff.mp hvalid ℓ]

/-- Every diagonal entry of `polyominoNormalMatrix box'` equals `h * w` for valid `box'`. -/
theorem polyominoNormalMatrix_diag {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    (e : SudokuEdge h w) : polyominoNormalMatrix box' e e = (h * w : ℝ) := by
  rw [polyominoNormalMatrix_apply]; simp only [and_self]
  rw [card_filter_mem_polyominoTileEdges hvalid e]; push_cast; rfl

/-- `polyominoNormalMatrix box'` agrees with `normalMatrix h w` on non-box-symbol edge pairs. -/
theorem polyominoNormalMatrix_eq_normalMatrix_non_bs {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) {e f : SudokuEdge h w}
    (he : ∀ ℓ k, e ≠ .bs ℓ k) (hf : ∀ ℓ k, f ≠ .bs ℓ k) :
    polyominoNormalMatrix box' e f = normalMatrix h w e f := by
  rw [polyominoNormalMatrix_apply, normalMatrix_apply]; congr 2; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_polyominoTileEdges_iff,
    mem_tileEdges_iff, he, hf, or_false]

/-- Row-symbol / box-symbol entry of `polyominoNormalMatrix box'`. -/
theorem polyominoNormalMatrix_rs_bs {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (i k₁ ℓ k₂ : Fin (h * w)) :
    polyominoNormalMatrix box' (.rs i k₁) (.bs ℓ k₂) =
      if k₁ = k₂ then ((Finset.univ.filter fun j ↦ box' i j = ℓ).card : ℝ) else 0 := by
  rw [polyominoNormalMatrix_apply]; by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte]; congr 1
    have hs : Finset.univ.filter (fun t : SudokuTile h w ↦
        .rs i k₁ ∈ polyominoTileEdges box' t ∧ .bs ℓ k₁ ∈ polyominoTileEdges box' t) =
        (Finset.univ.filter fun j ↦ box' i j = ℓ).image (fun j ↦ (i, j, k₁)) := by
      ext ⟨_, _, _⟩; simp; grind
    rw [hs, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
  · simp only [hk, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ h; exact hk ((mem_polyomino_rs.mp h.1).2.symm.trans (mem_polyomino_bs.mp h.2).2)

/-- Box-symbol / row-symbol entry of `polyominoNormalMatrix box'`. -/
theorem polyominoNormalMatrix_bs_rs {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (ℓ k₁ i k₂ : Fin (h * w)) :
    polyominoNormalMatrix box' (.bs ℓ k₁) (.rs i k₂) =
      if k₁ = k₂ then ((Finset.univ.filter fun j ↦ box' i j = ℓ).card : ℝ) else 0 := by
  rw [polyominoNormalMatrix_symm, polyominoNormalMatrix_rs_bs]; split_ifs <;> simp_all

/-- Column-symbol / box-symbol entry of `polyominoNormalMatrix box'`. -/
theorem polyominoNormalMatrix_cs_bs {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (j k₁ ℓ k₂ : Fin (h * w)) :
    polyominoNormalMatrix box' (.cs j k₁) (.bs ℓ k₂) =
      if k₁ = k₂ then ((Finset.univ.filter fun i ↦ box' i j = ℓ).card : ℝ) else 0 := by
  rw [polyominoNormalMatrix_apply]; by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte]; congr 1
    have hs : Finset.univ.filter (fun t : SudokuTile h w ↦
        .cs j k₁ ∈ polyominoTileEdges box' t ∧ .bs ℓ k₁ ∈ polyominoTileEdges box' t) =
        (Finset.univ.filter fun i ↦ box' i j = ℓ).image (fun i ↦ (i, j, k₁)) := by
      ext ⟨_, _, _⟩; simp; grind
    rw [hs, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
  · simp only [hk, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ h; exact hk ((mem_polyomino_cs.mp h.1).2.symm.trans (mem_polyomino_bs.mp h.2).2)

/-- Box-symbol / column-symbol entry of `polyominoNormalMatrix box'`. -/
theorem polyominoNormalMatrix_bs_cs {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (ℓ k₁ j k₂ : Fin (h * w)) :
    polyominoNormalMatrix box' (.bs ℓ k₁) (.cs j k₂) =
      if k₁ = k₂ then ((Finset.univ.filter fun i ↦ box' i j = ℓ).card : ℝ) else 0 := by
  rw [polyominoNormalMatrix_symm, polyominoNormalMatrix_cs_bs]; split_ifs <;> simp_all

/-- Row-column / box-symbol entry of `polyominoNormalMatrix box'`. -/
theorem polyominoNormalMatrix_rc_bs {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (i j ℓ k : Fin (h * w)) :
    polyominoNormalMatrix box' (.rc i j) (.bs ℓ k) = if box' i j = ℓ then 1 else 0 := by
  rw [polyominoNormalMatrix_apply]; by_cases hb : box' i j = ℓ
  · simp only [hb, ↓reduceIte]
    have hset : (Finset.univ : Finset (SudokuTile h w)).filter
        (fun t ↦ .rc i j ∈ polyominoTileEdges box' t ∧ .bs ℓ k ∈ polyominoTileEdges box' t) =
        {(i, j, k)} := by
      ext ⟨_, _, _⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        mem_polyomino_rc, mem_polyomino_bs, Prod.mk.injEq]; grind
    rw [hset, Finset.card_singleton, Nat.cast_one]
  · simp only [hb, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨_, _, _⟩ _ h; rw [mem_polyomino_rc, mem_polyomino_bs] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨heq, _⟩⟩; exact hb heq

/-- Box-symbol / row-column entry of `polyominoNormalMatrix box'`. -/
theorem polyominoNormalMatrix_bs_rc {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (ℓ k i j : Fin (h * w)) :
    polyominoNormalMatrix box' (.bs ℓ k) (.rc i j) = if box' i j = ℓ then 1 else 0 := by
  rw [polyominoNormalMatrix_symm, polyominoNormalMatrix_rc_bs]

/-- Box-symbol / box-symbol entry of `polyominoNormalMatrix box'`. -/
theorem polyominoNormalMatrix_bs_bs {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (ℓ₁ k₁ ℓ₂ k₂ : Fin (h * w)) :
    polyominoNormalMatrix box' (.bs ℓ₁ k₁) (.bs ℓ₂ k₂) =
      if ℓ₁ = ℓ₂ ∧ k₁ = k₂ then ((boxCells' box' ℓ₁).card : ℝ) else 0 := by
  rw [polyominoNormalMatrix_apply]; by_cases h : ℓ₁ = ℓ₂ ∧ k₁ = k₂
  · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; congr 1
    have hs : Finset.univ.filter (fun t : SudokuTile h w ↦ .bs ℓ₁ k₁ ∈ polyominoTileEdges box' t) =
        (boxCells' box' ℓ₁).image (fun p ↦ (p.1, p.2, k₁)) := by ext ⟨_, _, _⟩; simp [eq_comm]
    rw [hs, Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h)]
  · simp only [h, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ hm; rw [mem_polyomino_bs, mem_polyomino_bs] at hm
    exact h ⟨hm.1.1.symm.trans hm.2.1, hm.1.2.symm.trans hm.2.2⟩

/-! ### Part 2: Analysis of `\eqref{eq:alpha}` and `\eqref{eq:triangle-ineq}` -/

/-- For every non-rectangular cage partition `box' ≠ sudokuBox`, `2 * (h * w) ≤ ‖M - M'‖`. In
particular, `‖M - M'‖ ≤ 4 α n` fails for every `0 < α < 1 / 2` whenever `box' ≠ sudokuBox`. -/
theorem two_mul_n_le_linfty_opNorm_normalMatrix_sub_polyomino {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hne : box' ≠ sudokuBox) :
    2 * (h * w : ℝ) ≤ ‖normalMatrix h w - polyominoNormalMatrix box'‖ := by
  have hex : ∃ i j : Fin (h * w), box' i j ≠ sudokuBox i j := by
    by_contra hall; push Not at hall; exact hne (funext fun i ↦ funext fun j ↦ hall i j)
  obtain ⟨i, j, hij⟩ := hex
  let S₁ : Finset (SudokuEdge h w) := Finset.univ.image (SudokuEdge.bs (sudokuBox i j))
  let S₂ : Finset (SudokuEdge h w) := Finset.univ.image (SudokuEdge.bs (box' i j))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h2⟩; injection h2 with hb _; exact hij hb
  have hcard : ∀ ℓ : Fin (h * w), (Finset.univ.image (SudokuEdge.bs ℓ)).card = h * w := fun _ ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ hk ↦ by injection hk), Finset.card_univ,
      Fintype.card_fin]
  have hterm : ∀ f ∈ S₁ ∪ S₂,
      |(normalMatrix h w - polyominoNormalMatrix box') (.rc i j) f| = 1 := fun f hf ↦ by
    rw [Matrix.sub_apply, ← polyominoNormalMatrix_sudokuBox]
    rcases Finset.mem_union.mp hf with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rw [polyominoNormalMatrix_rc_bs, polyominoNormalMatrix_rc_bs]; simp [hij]
    · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rw [polyominoNormalMatrix_rc_bs, polyominoNormalMatrix_rc_bs]; simp [Ne.symm hij]
  calc 2 * (h * w : ℝ) = ((S₁ ∪ S₂).card : ℝ) := by
        rw [Finset.card_union_of_disjoint hdisj, hcard, hcard]; push_cast; ring
    _ = ∑ f ∈ S₁ ∪ S₂, |(normalMatrix h w - polyominoNormalMatrix box') (.rc i j) f| := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ f : SudokuEdge h w, |(normalMatrix h w - polyominoNormalMatrix box') (.rc i j) f| :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ abs_nonneg _)
    _ ≤ ‖normalMatrix h w - polyominoNormalMatrix box'‖ :=
        row_sum_abs_le_linfty_opNorm (normalMatrix h w - polyominoNormalMatrix box') (.rc i j)

/-- Explicit refutation of `\eqref{eq:alpha}` for every non-rectangular cage partition
`box' ≠ sudokuBox` and every `α < 1 / 2`: `‖M - M'‖ ≤ 4 α n` fails whenever `h, w ≥ 1`. -/
theorem not_linfty_opNorm_normalMatrix_sub_polyomino_le
    {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) {α : ℝ} (hα : α < 1 / 2)
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hne : box' ≠ sudokuBox) :
    ¬ ‖normalMatrix h w - polyominoNormalMatrix box'‖ ≤ 4 * α * (h * w : ℝ) := by
  intro hle
  have h2n := two_mul_n_le_linfty_opNorm_normalMatrix_sub_polyomino hne
  have hpos : (0 : ℝ) < (h * w : ℝ) :=
    mul_pos (by exact_mod_cast hh) (by exact_mod_cast hw)
  have hlt : 4 * α * (h * w : ℝ) < 2 * (h * w : ℝ) := by nlinarith
  linarith

private lemma abs_filter_card_sub_le {ι : Type*} [Fintype ι]
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q] :
    |((Finset.univ.filter p).card : ℝ) - ((Finset.univ.filter q).card : ℝ)| ≤
      ∑ x : ι, if (p x ∧ ¬ q x) ∨ (q x ∧ ¬ p x) then (1 : ℝ) else 0 := by
  classical
  let A := Finset.univ.filter p; let B := Finset.univ.filter q
  have hA : (A.card : ℝ) = ((A \ B).card : ℝ) + ((A ∩ B).card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_inter A B).symm
  have hB : (B.card : ℝ) = ((B \ A).card : ℝ) + ((A ∩ B).card : ℝ) := by
    rw [Finset.inter_comm]; exact_mod_cast (Finset.card_sdiff_add_card_inter B A).symm
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have hu : ((A \ B).card : ℝ) + ((B \ A).card : ℝ) =
      ∑ x : ι, if (p x ∧ ¬ q x) ∨ (q x ∧ ¬ p x) then (1 : ℝ) else 0 := by
    have h2 : (A \ B) ∪ (B \ A) = Finset.univ.filter fun x ↦ (p x ∧ ¬ q x) ∨ (q x ∧ ¬ p x) := by
      ext x; simp [A, B]
    have h1 : (((A \ B) ∪ (B \ A)).card : ℝ) = ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
      exact_mod_cast Finset.card_union_of_disjoint hdisj
    rw [← h1, h2, Finset.card_filter]; push_cast; rfl
  have h1 : (0 : ℝ) ≤ ((A \ B).card : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ((B \ A).card : ℝ) := Nat.cast_nonneg _
  change |(A.card : ℝ) - (B.card : ℝ)| ≤ _; rw [hA, hB, ← hu]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sharp positive row-sum bound on box-symbol rows under `IsAlphaApproxBoxes α box'`: for every
box `ℓ` and symbol `k`, the `ℓ_1` row sum of `M - M'` on row `.bs ℓ k` is at most
`12 * α * (h * w)`. -/
theorem sum_abs_normalMatrix_sub_polyomino_bs_le {h w : ℕ} {α : ℝ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    (hα : IsAlphaApproxBoxes α box') (ℓ k : Fin (h * w)) :
    ∑ f : SudokuEdge h w,
      |normalMatrix h w (.bs ℓ k) f - polyominoNormalMatrix box' (.bs ℓ k) f| ≤
        12 * α * (h * w : ℝ) := by
  have hvalid : IsValidBoxPartition box' := (isAlphaApproxBoxes_iff.mp hα).1
  let D₁ := boxCells ℓ \ boxCells' box' ℓ; let D₂ := boxCells' box' ℓ \ boxCells ℓ
  let D := D₁ ∪ D₂
  have hdisjD : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have hD1_eq_D2 : D₁.card = D₂.card := by
    have h1 := Finset.card_sdiff_add_card_inter (boxCells ℓ) (boxCells' box' ℓ)
    have h2 := Finset.card_sdiff_add_card_inter (boxCells' box' ℓ) (boxCells ℓ)
    rw [card_boxCells] at h1; rw [isValidBoxPartition_iff.mp hvalid ℓ, Finset.inter_comm] at h2
    change D₁.card + _ = h * w at h1; change D₂.card + _ = h * w at h2; omega
  obtain ⟨R, C, hR, hC, hcov⟩ := (isAlphaApproxBoxes_iff.mp hα).2 ℓ
  have hD1_sub : D₁ ⊆ R ×ˢ colsInBundle w (boxColBundle ℓ) ∪
      rowsInBundle h (boxRowBundle ℓ) ×ˢ C := fun p hp ↦ by
    rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
    have hbox : sudokuBox p.1 p.2 = ℓ := mem_boxCells_iff.mp hp1
    rcases sudokuBox_eq_iff.mp hbox with ⟨hr, hc⟩
    rcases hcov p.1 p.2 with hiff | hiR | hjC
    · exact absurd (mem_boxCells'_iff.mpr (hiff.mp hbox)) hp2
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hiR, mem_colsInBundle_iff.mpr hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨mem_rowsInBundle_iff.mpr hr, hjC⟩)
  have hD_le : (D.card : ℝ) ≤ 4 * α * (h * w : ℝ) := by
    have hD1_real : (D₁.card : ℝ) ≤ (R.card : ℝ) * w + h * (C.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hD1_sub).trans <| (Finset.card_union_le _ _).trans_eq
        (by rw [Finset.card_product, Finset.card_product, card_colsInBundle, card_rowsInBundle])
    have h1 := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg w)
    have h2 := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg h)
    have hDcard : (D.card : ℝ) = 2 * (D₁.card : ℝ) := by
      have : D.card = D₁.card + D₁.card := by rw [Finset.card_union_of_disjoint hdisjD, hD1_eq_D2]
      exact_mod_cast (by omega : D.card = 2 * D₁.card)
    linarith
  have hmemD : ∀ i j, (i, j) ∈ D ↔
      (sudokuBox i j = ℓ ∧ box' i j ≠ ℓ) ∨ (box' i j = ℓ ∧ sudokuBox i j ≠ ℓ) :=
    fun _ _ ↦ by simp [D, D₁, D₂]
  have hD_sum : ∑ i, ∑ j, (if (i, j) ∈ D then (1 : ℝ) else 0) = (D.card : ℝ) := by
    rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hrc : ∑ i, ∑ j,
      |normalMatrix h w (.bs ℓ k) (.rc i j) - polyominoNormalMatrix box' (.bs ℓ k) (.rc i j)| =
        (D.card : ℝ) := by
    rw [← hD_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← polyominoNormalMatrix_sudokuBox, polyominoNormalMatrix_bs_rc, polyominoNormalMatrix_bs_rc]
    by_cases h1 : sudokuBox i j = ℓ <;> by_cases h2 : box' i j = ℓ <;> simp [hmemD, h1, h2]
  have hrs : ∑ i, ∑ k',
      |normalMatrix h w (.bs ℓ k) (.rs i k') - polyominoNormalMatrix box' (.bs ℓ k) (.rs i k')| ≤
        (D.card : ℝ) := by
    rw [← hD_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_eq_single k (fun _ _ hk' ↦ by
      rw [← polyominoNormalMatrix_sudokuBox, polyominoNormalMatrix_bs_rs,
        polyominoNormalMatrix_bs_rs]; simp [Ne.symm hk']) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    rw [← polyominoNormalMatrix_sudokuBox, polyominoNormalMatrix_bs_rs, polyominoNormalMatrix_bs_rs]
    simp only [↓reduceIte]; simpa only [hmemD] using
      abs_filter_card_sub_le (fun j ↦ sudokuBox i j = ℓ) (fun j ↦ box' i j = ℓ)
  have hcs : ∑ j, ∑ k',
      |normalMatrix h w (.bs ℓ k) (.cs j k') - polyominoNormalMatrix box' (.bs ℓ k) (.cs j k')| ≤
        (D.card : ℝ) := by
    rw [← (Finset.sum_comm.trans hD_sum)]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_eq_single k (fun _ _ hk' ↦ by
      rw [← polyominoNormalMatrix_sudokuBox, polyominoNormalMatrix_bs_cs,
        polyominoNormalMatrix_bs_cs]; simp [Ne.symm hk']) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    rw [← polyominoNormalMatrix_sudokuBox, polyominoNormalMatrix_bs_cs, polyominoNormalMatrix_bs_cs]
    simp only [↓reduceIte]; simpa only [hmemD] using
      abs_filter_card_sub_le (fun i ↦ sudokuBox i j = ℓ) (fun i ↦ box' i j = ℓ)
  have hbs : ∑ ℓ', ∑ k',
      |normalMatrix h w (.bs ℓ k) (.bs ℓ' k') - polyominoNormalMatrix box' (.bs ℓ k) (.bs ℓ' k')| =
        0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [← polyominoNormalMatrix_sudokuBox, polyominoNormalMatrix_bs_bs, polyominoNormalMatrix_bs_bs,
      boxCells'_sudokuBox, card_boxCells, isValidBoxPartition_iff.mp hvalid ℓ]; simp
  rw [sum_sudokuEdge]; linarith

/-- Polyomino availability property with threshold `γ`: every residual edge belongs to at least
`γ * (h * w)` available tiles under cage partition `box'`. -/
def HasPolyominoAvailability {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) (γ : ℝ)
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) : Prop :=
  ∀ e ∈ polyominoResidualEdgeFinset box' S, γ * (h * w : ℕ) ≤
    (((polyominoAvailTiles box' S).filter (fun t ↦ e ∈ polyominoTileEdges box' t)).card : ℝ)

@[grind =] lemma hasPolyominoAvailability_iff {h w : ℕ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} {γ : ℝ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} :
    HasPolyominoAvailability box' γ S ↔ ∀ e ∈ polyominoResidualEdgeFinset box' S,
      γ * (h * w : ℕ) ≤ (((polyominoAvailTiles box' S).filter
        (fun t ↦ e ∈ polyominoTileEdges box' t)).card : ℝ) := by rfl

/-- Bordered normal matrix `M̃'` agreeing with `polyominoResidualNormalMatrix box' S` on residual
edges, `0` on residual-vs-nonresidual pairs, and `polyominoNormalMatrix box'` on non-residual
rows. -/
def polyominoSelfBorderedNormalMatrix {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.of fun e f ↦ if he : e ∈ polyominoResidualEdgeFinset box' S then
    if hf : f ∈ polyominoResidualEdgeFinset box' S then
      polyominoResidualNormalMatrix box' S ⟨e, he⟩ ⟨f, hf⟩ else 0
  else polyominoNormalMatrix box' e f

lemma polyominoSelfBorderedNormalMatrix_def {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoSelfBorderedNormalMatrix box' S = Matrix.of fun e f ↦
      if he : e ∈ polyominoResidualEdgeFinset box' S then
        if hf : f ∈ polyominoResidualEdgeFinset box' S then
          polyominoResidualNormalMatrix box' S ⟨e, he⟩ ⟨f, hf⟩ else 0
      else polyominoNormalMatrix box' e f := by rfl

@[grind =] lemma polyominoSelfBorderedNormalMatrix_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : SudokuEdge h w) :
    polyominoSelfBorderedNormalMatrix box' S e f =
      if he : e ∈ polyominoResidualEdgeFinset box' S then
        if hf : f ∈ polyominoResidualEdgeFinset box' S then
          polyominoResidualNormalMatrix box' S ⟨e, he⟩ ⟨f, hf⟩ else 0
      else polyominoNormalMatrix box' e f := by rfl

/-- Polyomino normal-matrix perturbation `ΔM' = M' - M̃'`. -/
def polyominoNormalMatrixDelta {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  polyominoNormalMatrix box' - polyominoSelfBorderedNormalMatrix box' S

lemma polyominoNormalMatrixDelta_def {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    polyominoNormalMatrixDelta box' S =
      polyominoNormalMatrix box' - polyominoSelfBorderedNormalMatrix box' S := by rfl

@[grind =] lemma polyominoNormalMatrixDelta_apply {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : SudokuEdge h w) :
    polyominoNormalMatrixDelta box' S e f =
      polyominoNormalMatrix box' e f - polyominoSelfBorderedNormalMatrix box' S e f := by rfl

private def polyominoUnavail {h w : ℕ} (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e : SudokuEdge h w) :
    Finset (SudokuTile h w) :=
  Finset.univ.filter (fun t ↦ e ∈ polyominoTileEdges box' t ∧ t ∉ polyominoAvailTiles box' S)

private lemma sum_abs_polyominoNormalMatrixDelta_row {h w : ℕ}
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e : SudokuEdge h w) :
    ∑ f : SudokuEdge h w, |polyominoNormalMatrixDelta box' S e f| =
      if e ∈ polyominoResidualEdgeFinset box' S then
        4 * ((polyominoUnavail box' S e).card : ℝ) else 0 := by
  by_cases he : e ∈ polyominoResidualEdgeFinset box' S
  · simp only [he, ↓reduceIte]
    have hentry : ∀ f, polyominoNormalMatrixDelta box' S e f =
        (((polyominoUnavail box' S e).filter (fun t ↦ f ∈ polyominoTileEdges box' t)).card : ℝ) :=
      fun f ↦ by
        simp only [polyominoNormalMatrixDelta_apply, polyominoSelfBorderedNormalMatrix_apply, he,
          ↓reduceDIte]
        by_cases hf : f ∈ polyominoResidualEdgeFinset box' S
        · simp only [hf, ↓reduceDIte, polyominoNormalMatrix_apply,
            polyominoResidualNormalMatrix_apply]
          let A := Finset.univ.filter
            (fun t : SudokuTile h w ↦ e ∈ polyominoTileEdges box' t ∧ f ∈ polyominoTileEdges box' t)
          let B := (polyominoAvailTiles box' S).filter
            (fun t : SudokuTile h w ↦ e ∈ polyominoTileEdges box' t ∧ f ∈ polyominoTileEdges box' t)
          let C := (polyominoUnavail box' S e).filter (fun t ↦ f ∈ polyominoTileEdges box' t)
          have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun _ hB hC ↦
            (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2 (Finset.mem_filter.mp hB).1
          have hunion : A = B ∪ C := by
            ext t; simp only [A, B, C, polyominoUnavail, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]; tauto
          have hcast : (A.card : ℝ) = (B.card : ℝ) + (C.card : ℝ) := by
            exact_mod_cast (by rw [hunion, Finset.card_union_of_disjoint hdisj])
          change (A.card : ℝ) - (B.card : ℝ) = (C.card : ℝ); linarith
        · simp only [hf, ↓reduceDIte, sub_zero, polyominoNormalMatrix_apply]; congr 2; ext t
          simp only [polyominoUnavail, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_polyominoAvailTiles_iff, Finset.not_subset]
          exact ⟨fun ⟨het, hft⟩ ↦ ⟨⟨het, ⟨f, hft, hf⟩⟩, hft⟩, fun ⟨⟨het, _⟩, hft⟩ ↦ ⟨het, hft⟩⟩
    calc ∑ f, |polyominoNormalMatrixDelta box' S e f|
        = ∑ f, ∑ t ∈ polyominoUnavail box' S e,
            (if f ∈ polyominoTileEdges box' t then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun f _ ↦ by
            rw [hentry f, abs_of_nonneg (Nat.cast_nonneg _), Finset.card_filter]; push_cast; rfl
      _ = ∑ t ∈ polyominoUnavail box' S e, ∑ f : SudokuEdge h w,
            (if f ∈ polyominoTileEdges box' t then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ _ ∈ polyominoUnavail box' S e, (4 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_polyominoTileEdges]
          norm_num
      _ = 4 * ((polyominoUnavail box' S e).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp only [he, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      simp [polyominoNormalMatrixDelta_apply, polyominoSelfBorderedNormalMatrix_apply, he]

private lemma card_polyominoUnavail_le {h w : ℕ} {δ : ℝ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (havail : HasPolyominoAvailability box' (1 - δ) S)
    {e : SudokuEdge h w} (he : e ∈ polyominoResidualEdgeFinset box' S) :
    ((polyominoUnavail box' S e).card : ℝ) ≤ δ * (h * w : ℝ) := by
  have hdisj : Disjoint (polyominoUnavail box' S e)
      ((polyominoAvailTiles box' S).filter (fun t ↦ e ∈ polyominoTileEdges box' t)) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).1
  have hunion : polyominoUnavail box' S e ∪
      (polyominoAvailTiles box' S).filter (fun t ↦ e ∈ polyominoTileEdges box' t) =
      Finset.univ.filter (fun t : SudokuTile h w ↦ e ∈ polyominoTileEdges box' t) := by
    ext t; simp only [polyominoUnavail, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; tauto
  have hcast : ((polyominoUnavail box' S e).card : ℝ) +
      (((polyominoAvailTiles box' S).filter (fun t ↦ e ∈ polyominoTileEdges box' t)).card : ℝ) =
      (h * w : ℕ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion,
      card_filter_mem_polyominoTileEdges hvalid e])
  have hav := hasPolyominoAvailability_iff.mp havail e he
  rw [Nat.cast_mul] at hcast hav; linarith

/-- Polyomino availability bound: `‖M' - M̃'‖ ≤ 4 * δ * (h * w)` under `(1 - δ)`-availability. -/
theorem linfty_opNorm_polyominoNormalMatrixDelta_le {h w : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (havail : HasPolyominoAvailability box' (1 - δ) S) :
    ‖polyominoNormalMatrixDelta box' S‖ ≤ 4 * δ * (h * w : ℝ) := by
  refine (linfty_opNorm_le_iff _ (by positivity)).mpr fun e ↦ ?_
  rw [sum_abs_polyominoNormalMatrixDelta_row]; split_ifs with he
  · have hu := card_polyominoUnavail_le hvalid havail he; linarith
  · positivity

/-- On every residual edge `e`, the `ℓ_1` row sum of `M' - M̃` is at most `4 * δ * (h * w)`. -/
theorem sum_abs_polyominoNormalMatrix_sub_bordered_residual_le {h w : ℕ} {δ : ℝ}
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hvalid : IsValidBoxPartition box')
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (havail : HasPolyominoAvailability box' (1 - δ) S)
    {e : SudokuEdge h w} (he : e ∈ polyominoResidualEdgeFinset box' S) :
    ∑ f : SudokuEdge h w,
      |polyominoNormalMatrix box' e f - polyominoBorderedNormalMatrix box' S e f| ≤
        4 * δ * (h * w : ℝ) := by
  have heq : ∀ f, polyominoNormalMatrix box' e f - polyominoBorderedNormalMatrix box' S e f =
      polyominoNormalMatrixDelta box' S e f := fun f ↦ by
    rw [polyominoNormalMatrixDelta_apply, polyominoSelfBorderedNormalMatrix_apply,
      polyominoBorderedNormalMatrix_def, Matrix.of_apply]; simp only [he, ↓reduceDIte]
  simp_rw [heq]; rw [sum_abs_polyominoNormalMatrixDelta_row]; simp only [he, ↓reduceIte]
  have hu := card_polyominoUnavail_le hvalid havail he; linarith

/-- Combined box-symbol row bound for `M - M̃`: every `.bs` row has `ℓ_1` norm at most
`(12 * α + 4 * δ) * (h * w)`. -/
theorem sum_abs_normalMatrix_sub_bordered_bs_le {h w : ℕ} {α δ : ℝ} (hδ : 0 ≤ δ)
    {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hα : IsAlphaApproxBoxes α box')
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (havail : HasPolyominoAvailability box' (1 - δ) S) (ℓ k : Fin (h * w)) :
    ∑ f : SudokuEdge h w,
      |normalMatrix h w (.bs ℓ k) f - polyominoBorderedNormalMatrix box' S (.bs ℓ k) f| ≤
        (12 * α + 4 * δ) * (h * w : ℝ) := by
  have h1 := sum_abs_normalMatrix_sub_polyomino_bs_le hα ℓ k
  by_cases he : (.bs ℓ k : SudokuEdge h w) ∈ polyominoResidualEdgeFinset box' S
  · have htri := (Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦
      abs_sub_le (normalMatrix h w (.bs ℓ k) f) (polyominoNormalMatrix box' (.bs ℓ k) f)
        (polyominoBorderedNormalMatrix box' S (.bs ℓ k) f)).trans_eq Finset.sum_add_distrib
    have h2 := sum_abs_polyominoNormalMatrix_sub_bordered_residual_le
      (isAlphaApproxBoxes_iff.mp hα).1 havail he
    linarith
  · have hzero : ∑ f, |normalMatrix h w (.bs ℓ k) f -
        polyominoBorderedNormalMatrix box' S (.bs ℓ k) f| = 0 := Finset.sum_eq_zero fun _ _ ↦ by
      rw [polyominoBorderedNormalMatrix_def, Matrix.of_apply]
      simp only [he, ↓reduceDIte, sub_self, abs_zero]
    have hnn : 0 ≤ ∑ f, |normalMatrix h w (.bs ℓ k) f -
        polyominoNormalMatrix box' (.bs ℓ k) f| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hδn : 0 ≤ δ * (h * w : ℝ) := mul_nonneg hδ (by positivity)
    rw [hzero]; linarith

/-! ### Part 3: Genuine-carrier counterexample to unmodified Proposition 7.1 -/

/-- A cage partition is `0`-approximate if and only if it coincides with `sudokuBox`. -/
theorem isAlphaApproxBoxes_zero_iff {h w : ℕ} {box' : Fin (h * w) → Fin (h * w) → Fin (h * w)} :
    IsAlphaApproxBoxes 0 box' ↔ box' = sudokuBox := by
  rw [isAlphaApproxBoxes_iff]
  refine ⟨fun ⟨_, hcov⟩ ↦ funext fun i ↦ funext fun j ↦ ?_, fun hb ↦ hb.symm ▸
    ⟨isValidBoxPartition_sudokuBox h w, fun _ ↦ ⟨∅, ∅, by simp, by simp, fun _ _ ↦ .inl .rfl⟩⟩⟩
  obtain ⟨R, C, hR, hC, h⟩ := hcov (sudokuBox i j)
  have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by
    exact_mod_cast (show (R.card : ℝ) ≤ 0 by simpa using hR)))
  have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by
    exact_mod_cast (show (C.card : ℝ) ≤ 0 by simpa using hC)))
  rcases h i j with hiff | hiR | hjC
  · exact hiff.mp rfl
  · simp [hR0] at hiR
  · simp [hC0] at hjC

/-- First swapped cell `(h - 1, 0)`, lying in rectangular box `0`. -/
def cellA (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) : Fin (h * w) × Fin (h * w) :=
  (⟨h - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos)
      (Nat.le_mul_of_pos_right h (by omega))⟩, ⟨0, by nlinarith⟩)

/-- Second swapped cell `(h, 1)`, lying in rectangular box `h`. -/
def cellB (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) : Fin (h * w) × Fin (h * w) :=
  (⟨h, by nlinarith⟩, ⟨1, by nlinarith⟩)

private lemma cellA_ne_cellB (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    cellA h w hh hw ≠ cellB h w hh hw := fun heq ↦ by
  have h1 := congrArg (fun p ↦ p.1.1) heq; dsimp only [cellA, cellB] at h1; omega

private lemma rowBundle_cellA (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    (rowBundle (cellA h w hh hw).1).1 = 0 :=
  (val_rowBundle _).trans (Nat.div_eq_of_lt (by dsimp [cellA]; omega))

private lemma colBundle_cellA (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    (colBundle (cellA h w hh hw).2).1 = 0 := (val_colBundle _).trans (Nat.zero_div w)

private lemma rowBundle_cellB (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    (rowBundle (cellB h w hh hw).1).1 = 1 := by
  rw [val_rowBundle]; dsimp only [cellB]; exact Nat.div_self (by omega)

private lemma colBundle_cellB (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    (colBundle (cellB h w hh hw).2).1 = 0 :=
  (val_colBundle _).trans (Nat.div_eq_of_lt (by dsimp [cellB]; omega))

private lemma sudokuBox_cellA_ne_cellB (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    sudokuBox (cellA h w hh hw).1 (cellA h w hh hw).2 ≠
      sudokuBox (cellB h w hh hw).1 (cellB h w hh hw).2 := fun heq ↦ by
  have hv := congrArg Fin.val heq
  rw [val_sudokuBox, val_sudokuBox, ← val_rowBundle, ← val_colBundle, ← val_rowBundle,
    ← val_colBundle, rowBundle_cellA, colBundle_cellA, rowBundle_cellB, colBundle_cellB] at hv
  omega

/-- Polyomino cage partition obtained from `sudokuBox` by swapping `cellA` and `cellB`. -/
def swappedCellBox (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) (i j : Fin (h * w)) : Fin (h * w) :=
  if (i, j) = cellA h w hh hw then sudokuBox (cellB h w hh hw).1 (cellB h w hh hw).2
  else if (i, j) = cellB h w hh hw then sudokuBox (cellA h w hh hw).1 (cellA h w hh hw).2
  else sudokuBox i j

lemma swappedCellBox_def (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    swappedCellBox h w hh hw = fun i j ↦
      if (i, j) = cellA h w hh hw then sudokuBox (cellB h w hh hw).1 (cellB h w hh hw).2
      else if (i, j) = cellB h w hh hw then sudokuBox (cellA h w hh hw).1 (cellA h w hh hw).2
      else sudokuBox i j := by rfl

@[grind =] lemma swappedCellBox_apply (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) (i j : Fin (h * w)) :
    swappedCellBox h w hh hw i j =
      if (i, j) = cellA h w hh hw then sudokuBox (cellB h w hh hw).1 (cellB h w hh hw).2
      else if (i, j) = cellB h w hh hw then sudokuBox (cellA h w hh hw).1 (cellA h w hh hw).2
      else sudokuBox i j := by rfl

private lemma swappedCellBox_eq_sudokuBox_swap (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w)
    (p : Fin (h * w) × Fin (h * w)) :
    swappedCellBox h w hh hw p.1 p.2 =
      sudokuBox (Equiv.swap (cellA h w hh hw) (cellB h w hh hw) p).1
        (Equiv.swap (cellA h w hh hw) (cellB h w hh hw) p).2 := by
  rw [swappedCellBox_apply]
  by_cases hA : p = cellA h w hh hw
  · subst hA; simp
  · by_cases hB : p = cellB h w hh hw
    · subst hB; simp [hA]
    · simp [hA, hB, Equiv.swap_apply_of_ne_of_ne hA hB]

/-- Every cage of `swappedCellBox` has exact cardinality `h * w`. -/
theorem isValidBoxPartition_swappedCellBox (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    IsValidBoxPartition (swappedCellBox h w hh hw) := by
  rw [isValidBoxPartition_iff]; intro ℓ
  let σ := Equiv.swap (cellA h w hh hw) (cellB h w hh hw)
  refine Finset.card_bij (fun p _ ↦ σ p) (fun p hp ↦ ?_) (fun _ _ _ _ hσ ↦ σ.injective hσ)
    (fun q hq ↦ ⟨σ q, ?_, by simp [σ]⟩) |>.trans (card_boxCells ℓ)
  · rw [mem_boxCells_iff]; rw [mem_boxCells'_iff, swappedCellBox_eq_sudokuBox_swap] at hp; exact hp
  · rw [mem_boxCells'_iff, swappedCellBox_eq_sudokuBox_swap]
    simpa [σ] using mem_boxCells_iff.mp hq

private lemma reachable_line_le {n : ℕ} {C : Finset (Fin n × Fin n)} (f : Fin n → Fin n × Fin n)
    (hstep : ∀ x y : Fin n, y.1 = x.1 + 1 →
      (Combinatorics.Grid.rectGridGraph n n).Adj (f x) (f y)) {a b : Fin n}
    (hle : a.1 ≤ b.1) (hseg : ∀ x : Fin n, a.1 ≤ x.1 → x.1 ≤ b.1 → f x ∈ C) :
    ((Combinatorics.Grid.rectGridGraph n n).induce (C : Set (Fin n × Fin n))).Reachable
      ⟨f a, hseg a le_rfl hle⟩ ⟨f b, hseg b hle le_rfl⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing a with
  | zero => have : a = b := Fin.ext (by omega); subst this; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    let a' : Fin n := ⟨a.1 + 1, by omega⟩
    have hadj : ((Combinatorics.Grid.rectGridGraph n n).induce
        (C : Set (Fin n × Fin n))).Adj ⟨f a, hseg a le_rfl hle⟩
        ⟨f a', hseg a' (by dsimp [a']; omega) (by dsimp [a']; omega)⟩ := hstep a a' rfl
    exact hadj.reachable.trans (ih (by dsimp [a']; omega)
      (fun x h1 h2 ↦ hseg x (by dsimp [a'] at h1; omega) h2) (by dsimp [a']; omega))

private lemma reachable_vert_le {n : ℕ} {C : Finset (Fin n × Fin n)} {r₁ r₂ c : Fin n}
    (hle : r₁.1 ≤ r₂.1) (hseg : ∀ x : Fin n, r₁.1 ≤ x.1 → x.1 ≤ r₂.1 → (x, c) ∈ C) :
    ((Combinatorics.Grid.rectGridGraph n n).induce (C : Set (Fin n × Fin n))).Reachable
      ⟨(r₁, c), hseg r₁ le_rfl hle⟩ ⟨(r₂, c), hseg r₂ hle le_rfl⟩ :=
  reachable_line_le (·, c)
    (fun _ _ h ↦ by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp [h]) hle hseg

private lemma reachable_horiz_le {n : ℕ} {C : Finset (Fin n × Fin n)} {r c₁ c₂ : Fin n}
    (hle : c₁.1 ≤ c₂.1) (hseg : ∀ y : Fin n, c₁.1 ≤ y.1 → y.1 ≤ c₂.1 → (r, y) ∈ C) :
    ((Combinatorics.Grid.rectGridGraph n n).induce (C : Set (Fin n × Fin n))).Reachable
      ⟨(r, c₁), hseg c₁ le_rfl hle⟩ ⟨(r, c₂), hseg c₂ hle le_rfl⟩ :=
  reachable_line_le (r, ·)
    (fun _ _ h ↦ by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp [h]) hle hseg

private lemma mem_boxCells_iff_bounds {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (ℓ i j : Fin (h * w)) :
    (i, j) ∈ boxCells ℓ ↔
      h * (boxRowBundle ℓ).1 ≤ i.1 ∧ i.1 < h * (boxRowBundle ℓ).1 + h ∧
      w * (boxColBundle ℓ).1 ≤ j.1 ∧ j.1 < w * (boxColBundle ℓ).1 + w := by
  rw [mem_boxCells_iff, sudokuBox_eq_iff, Fin.ext_iff, Fin.ext_iff]
  simp only [val_rowBundle, val_colBundle]
  exact ⟨fun ⟨hr, hc⟩ ↦ ⟨hr ▸ Nat.mul_div_le i.1 h, hr ▸ Nat.lt_mul_div_succ i.1 hh,
      hc ▸ Nat.mul_div_le j.1 w, hc ▸ Nat.lt_mul_div_succ j.1 hw⟩,
    fun ⟨hr1, hr2, hc1, hc2⟩ ↦ ⟨Nat.div_eq_of_lt_le (by linarith) (by linarith),
      Nat.div_eq_of_lt_le (by linarith) (by linarith)⟩⟩

/-- Every cage of `swappedCellBox` is 4-connected (a genuine polyomino). -/
theorem isFourConnected_swappedCellBox (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) (ℓ : Fin (h * w)) :
    IsFourConnected (boxCells' (swappedCellBox h w hh hw) ℓ) := by
  let A := cellA h w hh hw; let B := cellB h w hh hw
  let boxA := sudokuBox A.1 A.2; let boxB := sudokuBox B.1 B.2
  have hAB : A ≠ B := cellA_ne_cellB h w hh hw
  have hboxAB : boxA ≠ boxB := sudokuBox_cellA_ne_cellB h w hh hw
  have hh0 : 0 < h := by omega
  have hw0 : 0 < w := by omega
  have hA1 : A.1.1 = h - 1 := rfl
  have hB1 : B.1.1 = h := rfl
  have hmem_swap : ∀ (ℓ' i j : Fin (h * w)),
      (i, j) ∈ boxCells' (swappedCellBox h w hh hw) ℓ' ↔ Equiv.swap A B (i, j) ∈ boxCells ℓ' :=
    fun _ _ _ ↦ by rw [mem_boxCells'_iff, mem_boxCells_iff, swappedCellBox_eq_sudokuBox_swap]
  have hneA_c : ∀ i j : Fin (h * w), j.1 ≠ 0 → (i, j) ≠ A := fun _ _ hj heq ↦
    hj (by simpa [A, cellA] using congrArg (fun p ↦ p.2.1) heq)
  have hneB_r : ∀ i j : Fin (h * w), i.1 ≠ h → (i, j) ≠ B := fun _ _ hi heq ↦
    hi (by simpa [B, cellB] using congrArg (fun p ↦ p.1.1) heq)
  have hneB_c : ∀ i j : Fin (h * w), j.1 ≠ 1 → (i, j) ≠ B := fun _ _ hj heq ↦
    hj (by simpa [B, cellB] using congrArg (fun p ↦ p.2.1) heq)
  have hmem_boxA : ∀ i j : Fin (h * w), (i, j) ∈ boxCells boxA ↔ i.1 < h ∧ j.1 < w := fun _ _ ↦ by
    rw [mem_boxCells_iff_bounds hh0 hw0, boxRowBundle_sudokuBox, boxColBundle_sudokuBox,
      rowBundle_cellA, colBundle_cellA]; omega
  have hmem_boxB : ∀ i j : Fin (h * w),
      (i, j) ∈ boxCells boxB ↔ h ≤ i.1 ∧ i.1 < 2 * h ∧ j.1 < w := fun _ _ ↦ by
    rw [mem_boxCells_iff_bounds hh0 hw0, boxRowBundle_sudokuBox, boxColBundle_sudokuBox,
      rowBundle_cellB, colBundle_cellB]; omega
  by_cases hℓA : ℓ = boxA
  · subst hℓA
    have hmem : ∀ i j : Fin (h * w), (i, j) ∈ boxCells' (swappedCellBox h w hh hw) boxA ↔
        (i, j) = B ∨ (i.1 < h ∧ j.1 < w ∧ (i, j) ≠ A) := fun i j ↦ by
      rw [hmem_swap]; by_cases hpA : (i, j) = A
      · rw [hpA, Equiv.swap_apply_left, mem_boxCells_iff]
        exact ⟨fun h ↦ absurd h hboxAB.symm, fun h ↦ h.elim (absurd · hAB) (absurd rfl ·.2.2)⟩
      · by_cases hpB : (i, j) = B
        · rw [hpB, Equiv.swap_apply_right, mem_boxCells_iff]
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hpA hpB, hmem_boxA]; simp [hpA, hpB]
    let r₀ : Fin (h * w) := ⟨0, by nlinarith⟩; let c₁ : Fin (h * w) := ⟨1, by nlinarith⟩
    have hr₀ : r₀.1 = 0 := rfl; have hc₁ : c₁.1 = 1 := rfl
    refine isFourConnected_of_reachable (r₀, c₁)
      ((hmem r₀ c₁).mpr (Or.inr ⟨by omega, by omega, hneA_c r₀ c₁ (by omega)⟩)) fun ⟨i, j⟩ hp ↦ ?_
    rcases (hmem i j).mp hp with hB | ⟨hi, hj, hneA⟩
    · have hseg : ∀ x : Fin (h * w), r₀.1 ≤ x.1 → x.1 ≤ B.1.1 →
          (x, c₁) ∈ boxCells' (swappedCellBox h w hh hw) boxA := fun x _ hx2 ↦ (hmem x c₁).mpr
        (if hxh : x.1 = h then Or.inl (Prod.ext (Fin.ext hxh) (Fin.ext rfl))
         else Or.inr ⟨by omega, by omega, hneA_c x c₁ (by omega)⟩)
      have hsub : (⟨(i, j), hp⟩ : {p // p ∈ (boxCells' (swappedCellBox h w hh hw) boxA : Set _)}) =
          ⟨(B.1, c₁), hseg B.1 (Nat.zero_le _) le_rfl⟩ :=
        Subtype.ext (hB.trans (Prod.ext rfl (Fin.ext rfl)))
      exact hsub ▸ (reachable_vert_le (r₁ := r₀) (r₂ := B.1) (c := c₁) (Nat.zero_le _) hseg).symm
    · by_cases hj0 : j.1 = 0
      · have hi' : i.1 < h - 1 := by
          by_contra hge; exact hneA (by ext <;> dsimp [A, cellA] <;> omega)
        exact (reachable_horiz_le (r := i) (c₁ := j) (c₂ := c₁) (by omega)
          fun y _ hy2 ↦ (hmem i y).mpr (Or.inr ⟨hi, by omega, fun heq ↦ by
            have h1 := congrArg (fun p ↦ p.1.1) heq; dsimp only at h1; omega⟩)).trans
          (reachable_vert_le (r₁ := r₀) (r₂ := i) (c := c₁) (Nat.zero_le _) fun x _ hx2 ↦
            (hmem x c₁).mpr (Or.inr ⟨by omega, by omega, hneA_c x c₁ (by omega)⟩)).symm
      · exact (reachable_vert_le (r₁ := r₀) (r₂ := i) (c := j) (Nat.zero_le _) fun x _ hx2 ↦
          (hmem x j).mpr (Or.inr ⟨by omega, hj, hneA_c x j hj0⟩)).symm.trans
          (reachable_horiz_le (r := r₀) (c₁ := c₁) (c₂ := j) (by omega) fun y hy1 hy2 ↦
            (hmem r₀ y).mpr (Or.inr ⟨by omega, by omega, hneA_c r₀ y (by omega)⟩)).symm
  · by_cases hℓB : ℓ = boxB
    · subst hℓB
      have hmem : ∀ i j : Fin (h * w), (i, j) ∈ boxCells' (swappedCellBox h w hh hw) boxB ↔
          (i, j) = A ∨ (h ≤ i.1 ∧ i.1 < 2 * h ∧ j.1 < w ∧ (i, j) ≠ B) := fun i j ↦ by
        rw [hmem_swap]; by_cases hpA : (i, j) = A
        · rw [hpA, Equiv.swap_apply_left, mem_boxCells_iff]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
        · by_cases hpB : (i, j) = B
          · rw [hpB, Equiv.swap_apply_right, mem_boxCells_iff]
            exact ⟨fun h ↦ absurd h hboxAB, fun h ↦ h.elim (absurd · hAB.symm) (absurd rfl ·.2.2.2)⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hpA hpB, hmem_boxB]; simp [hpA, hpB]
      let r₁ : Fin (h * w) := ⟨h + 1, by nlinarith⟩; let c₀ : Fin (h * w) := ⟨0, by nlinarith⟩
      have hr₁ : r₁.1 = h + 1 := rfl; have hc₀ : c₀.1 = 0 := rfl
      refine isFourConnected_of_reachable (r₁, c₀)
        ((hmem r₁ c₀).mpr (Or.inr ⟨by omega, by omega, by omega, hneB_r r₁ c₀ (by omega)⟩))
        fun ⟨i, j⟩ hp ↦ ?_
      rcases (hmem i j).mp hp with hA | ⟨hi1, hi2, hj, hneB⟩
      · have hseg : ∀ x : Fin (h * w), A.1.1 ≤ x.1 → x.1 ≤ r₁.1 →
            (x, c₀) ∈ boxCells' (swappedCellBox h w hh hw) boxB := fun x hx1 hx2 ↦ (hmem x c₀).mpr
          (if hxa : x.1 = h - 1 then Or.inl (Prod.ext (Fin.ext hxa) (Fin.ext rfl))
           else Or.inr ⟨by omega, by omega, by omega, hneB_c x c₀ (by omega)⟩)
        have hsub : (⟨(i, j), hp⟩ :
            {p // p ∈ (boxCells' (swappedCellBox h w hh hw) boxB : Set _)}) =
            ⟨(A.1, c₀), hseg A.1 le_rfl (by omega)⟩ :=
          Subtype.ext (hA.trans (Prod.ext rfl (Fin.ext rfl)))
        exact hsub ▸ reachable_vert_le (r₁ := A.1) (r₂ := r₁) (c := c₀) (by omega) hseg
      · by_cases hih : i.1 = h
        · have hj1 : j.1 ≠ 1 := fun hj1 ↦ hneB (by ext <;> dsimp [B, cellB] <;> omega)
          exact (reachable_vert_le (r₁ := i) (r₂ := r₁) (c := j) (by omega) fun x hx1 hx2 ↦
            (hmem x j).mpr (Or.inr ⟨by omega, by omega, hj, hneB_c x j hj1⟩)).trans
            (reachable_horiz_le (r := r₁) (c₁ := c₀) (c₂ := j) (Nat.zero_le _) fun y _ hy2 ↦
              (hmem r₁ y).mpr (Or.inr ⟨by omega, by omega, by omega,
                hneB_r r₁ y (by omega)⟩)).symm
        · exact (reachable_horiz_le (r := i) (c₁ := c₀) (c₂ := j) (Nat.zero_le _) fun y _ hy2 ↦
            (hmem i y).mpr (Or.inr ⟨hi1, hi2, by omega, hneB_r i y hih⟩)).symm.trans
            (reachable_vert_le (r₁ := r₁) (r₂ := i) (c := c₀) (by omega) fun x hx1 hx2 ↦
              (hmem x c₀).mpr (Or.inr ⟨by omega, by omega, by omega,
                hneB_c x c₀ (by omega)⟩)).symm
    · have hsame : boxCells' (swappedCellBox h w hh hw) ℓ = boxCells ℓ := by
        ext ⟨i, j⟩; rw [hmem_swap]; by_cases hpA : (i, j) = A
        · rw [hpA, Equiv.swap_apply_left, mem_boxCells_iff, mem_boxCells_iff]
          exact ⟨fun h ↦ absurd h.symm hℓB, fun h ↦ absurd h.symm hℓA⟩
        · by_cases hpB : (i, j) = B
          · rw [hpB, Equiv.swap_apply_right, mem_boxCells_iff, mem_boxCells_iff]
            exact ⟨fun h ↦ absurd h.symm hℓA, fun h ↦ absurd h.symm hℓB⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hpA hpB]
      rw [hsame]
      let r₀ : Fin (h * w) :=
        ⟨h * (boxRowBundle ℓ).1, Nat.mul_lt_mul_of_pos_left (boxRowBundle ℓ).2 hh0⟩
      let c₀ : Fin (h * w) := ⟨w * (boxColBundle ℓ).1,
        by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right (boxColBundle ℓ).2 hw0⟩
      refine isFourConnected_of_reachable (r₀, c₀) ((mem_boxCells_iff_bounds hh0 hw0 ℓ r₀ c₀).mpr
        ⟨le_rfl, by dsimp [r₀]; omega, le_rfl, by dsimp [c₀]; omega⟩) fun ⟨i, j⟩ hp ↦ ?_
      rcases (mem_boxCells_iff_bounds hh0 hw0 ℓ i j).mp hp with ⟨hi1, hi2, hj1, hj2⟩
      exact (reachable_vert_le (C := boxCells ℓ) (r₁ := r₀) (r₂ := i) (c := j) hi1 fun x hx1 hx2 ↦
        (mem_boxCells_iff_bounds hh0 hw0 ℓ x j).mpr ⟨hx1, by omega, hj1, hj2⟩).symm.trans
        (reachable_horiz_le (C := boxCells ℓ) (r := r₀) (c₁ := c₀) (c₂ := j) hj1 fun y hy1 hy2 ↦
          (mem_boxCells_iff_bounds hh0 hw0 ℓ r₀ y).mpr
            ⟨le_rfl, by dsimp [r₀]; omega, hy1, by omega⟩).symm

/-- `swappedCellBox` is `α`-approximate whenever `1 ≤ α * h` and `1 ≤ α * w`. -/
theorem isAlphaApproxBoxes_swappedCellBox {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w) {α : ℝ}
    (hαh : (1 : ℝ) ≤ α * h) (hαw : (1 : ℝ) ≤ α * w) :
    IsAlphaApproxBoxes α (swappedCellBox h w hh hw) := by
  rw [isAlphaApproxBoxes_iff]
  refine ⟨isValidBoxPartition_swappedCellBox h w hh hw, fun _ ↦
    ⟨{(cellA h w hh hw).1}, {(cellB h w hh hw).2}, by simpa using hαh, by simpa using hαw,
      fun i j ↦ ?_⟩⟩
  by_cases hA : (i, j) = cellA h w hh hw
  · exact Or.inr (Or.inl (Finset.mem_singleton.mpr (congrArg Prod.fst hA)))
  · by_cases hB : (i, j) = cellB h w hh hw
    · exact Or.inr (Or.inr (Finset.mem_singleton.mpr (congrArg Prod.snd hB)))
    · exact Or.inl (by simp [swappedCellBox_apply, hA, hB])

/-- Two-cell partial polyomino Sudoku placing symbol `0` at `cellA` and symbol `1` at `cellB`. -/
def twoCellCounterexampleS (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w)
    (i j : Fin (h * w)) : Option (Fin (h * w)) :=
  if (i, j) = cellA h w hh hw then some ⟨0, by nlinarith⟩
  else if (i, j) = cellB h w hh hw then some ⟨1, by nlinarith⟩
  else none

lemma twoCellCounterexampleS_def (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    twoCellCounterexampleS h w hh hw = fun i j ↦
      if (i, j) = cellA h w hh hw then some ⟨0, by nlinarith⟩
      else if (i, j) = cellB h w hh hw then some ⟨1, by nlinarith⟩
      else none := by rfl

@[grind =] lemma twoCellCounterexampleS_apply (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w)
    (i j : Fin (h * w)) : twoCellCounterexampleS h w hh hw i j =
      if (i, j) = cellA h w hh hw then some ⟨0, by nlinarith⟩
      else if (i, j) = cellB h w hh hw then some ⟨1, by nlinarith⟩
      else none := by rfl

private lemma twoCellCounterexampleS_ne_none {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w)
    {i j : Fin (h * w)} (hne : twoCellCounterexampleS h w hh hw i j ≠ none) :
    (i, j) = cellA h w hh hw ∨ (i, j) = cellB h w hh hw := by
  rw [twoCellCounterexampleS_apply] at hne; by_cases hA : (i, j) = cellA h w hh hw
  · exact Or.inl hA
  · by_cases hB : (i, j) = cellB h w hh hw
    · exact Or.inr hB
    · simp [hA, hB] at hne

private lemma twoCellCounterexampleS_eq_some_unique {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w)
    {i₁ j₁ i₂ j₂ s : Fin (h * w)}
    (h1 : twoCellCounterexampleS h w hh hw i₁ j₁ = some s)
    (h2 : twoCellCounterexampleS h w hh hw i₂ j₂ = some s) : i₁ = i₂ ∧ j₁ = j₂ := by
  rcases twoCellCounterexampleS_ne_none hh hw (h1 ▸ Option.some_ne_none s) with hA1 | hB1 <;>
  rcases twoCellCounterexampleS_ne_none hh hw (h2 ▸ Option.some_ne_none s) with hA2 | hB2
  · exact Prod.mk.inj (hA1.trans hA2.symm)
  · rw [twoCellCounterexampleS_apply, hA1] at h1; rw [twoCellCounterexampleS_apply, hB2] at h2
    simp only [↓reduceIte, (cellA_ne_cellB h w hh hw).symm, Option.some.injEq] at h1 h2
    have h01 := congrArg Fin.val (h1.trans h2.symm); dsimp at h01; omega
  · rw [twoCellCounterexampleS_apply, hB1] at h1; rw [twoCellCounterexampleS_apply, hA2] at h2
    simp only [↓reduceIte, (cellA_ne_cellB h w hh hw).symm, Option.some.injEq] at h1 h2
    have h10 := congrArg Fin.val (h1.trans h2.symm); dsimp at h10; omega
  · exact Prod.mk.inj (hB1.trans hB2.symm)

/-- `twoCellCounterexampleS` is a valid partial polyomino Sudoku under `swappedCellBox`. -/
theorem isPartialPolyominoSudoku_twoCellCounterexampleS (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    IsPartialPolyominoSudoku (swappedCellBox h w hh hw) (twoCellCounterexampleS h w hh hw) := by
  rw [isPartialPolyominoSudoku_iff, isPartialLatinSquare_iff]
  exact ⟨⟨fun _ _ _ _ h1 h2 ↦ (twoCellCounterexampleS_eq_some_unique hh hw h1 h2).2,
      fun _ _ _ _ h1 h2 ↦ (twoCellCounterexampleS_eq_some_unique hh hw h1 h2).1⟩,
    fun _ _ _ _ _ _ h1 h2 ↦ twoCellCounterexampleS_eq_some_unique hh hw h1 h2⟩

/-- `twoCellCounterexampleS` is adapted `ε`-dense whenever `1 ≤ ε * h` and `1 ≤ ε * w`. -/
theorem isAdaptedEpsDensePolyominoSudoku_twoCellCounterexampleS {h w : ℕ}
    (hh : 3 ≤ h) (hw : 3 ≤ w) {ε : ℝ} (hεh : (1 : ℝ) ≤ ε * h) (hεw : (1 : ℝ) ≤ ε * w) :
    IsAdaptedEpsDensePolyominoSudoku (swappedCellBox h w hh hw) ε
      (twoCellCounterexampleS h w hh hw) := by
  rw [isAdaptedEpsDensePolyominoSudoku_iff]
  have hεhw : (1 : ℝ) ≤ ε * (h * w : ℕ) := by
    rw [Nat.cast_mul]; have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
    nlinarith
  have huniq : ∀ {α : Type} (g : Fin (h * w) × Fin (h * w) → α)
      (_ : g (cellA h w hh hw) ≠ g (cellB h w hh hw)) (p₁ p₂ : Fin (h * w) × Fin (h * w)),
      g p₁ = g p₂ → twoCellCounterexampleS h w hh hw p₁.1 p₁.2 ≠ none →
      twoCellCounterexampleS h w hh hw p₂.1 p₂.2 ≠ none → p₁ = p₂ :=
    fun g hsep p₁ p₂ hgp hs1 hs2 ↦ by
      rcases twoCellCounterexampleS_ne_none hh hw hs1 with h1 | h1 <;>
      rcases twoCellCounterexampleS_ne_none hh hw hs2 with h2 | h2
      · exact h1.trans h2.symm
      · exact absurd ((congrArg g h1.symm).trans (hgp.trans (congrArg g h2))) hsep
      · exact absurd ((congrArg g h2.symm).trans (hgp.symm.trans (congrArg g h1))) hsep
      · exact h1.trans h2.symm
  have hcard_sym : ∀ P : Fin (h * w) × Fin (h * w) → Prop, [DecidablePred P] → ∀ k : Fin (h * w),
      ((Finset.univ.filter fun ij ↦
        P ij ∧ twoCellCounterexampleS h w hh hw ij.1 ij.2 = some k).card : ℝ) ≤ 1 := fun P _ k ↦
    Nat.cast_le_one.mpr <| Finset.card_le_one.mpr fun _ hp _ hq ↦ Prod.ext_iff.mpr
      (twoCellCounterexampleS_eq_some_unique hh hw (Finset.mem_filter.mp hp).2.2
        (Finset.mem_filter.mp hq).2.2)
  refine ⟨fun i ↦ le_trans (by exact_mod_cast (Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
      congrArg Prod.snd <| huniq Prod.fst (fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [cellA, cellB] at this; omega)
        (i, j₁) (i, j₂) rfl (mem_filledColsInRow_iff.mp hj₁) (mem_filledColsInRow_iff.mp hj₂)))
      hεhw,
    fun j ↦ le_trans (by exact_mod_cast (Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦
      congrArg Prod.fst <| huniq Prod.snd (fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [cellA, cellB] at this; omega)
        (i₁, j) (i₂, j) rfl (mem_filledRowsInCol_iff.mp hi₁) (mem_filledRowsInCol_iff.mp hi₂)))
      hεhw,
    fun ℓ ↦ le_trans (by exact_mod_cast (Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
      rcases mem_filledCellsInBox'_iff.mp hp₁ with ⟨hb1, hs1⟩
      rcases mem_filledCellsInBox'_iff.mp hp₂ with ⟨hb2, hs2⟩
      exact huniq (fun p ↦ swappedCellBox h w hh hw p.1 p.2) (fun heq ↦ by
        simp only [swappedCellBox_apply, ↓reduceIte, (cellA_ne_cellB h w hh hw).symm] at heq
        exact sudokuBox_cellA_ne_cellB h w hh hw heq.symm)
        p₁ p₂ (hb1.trans hb2.symm) hs1 hs2)) hεhw,
    fun p k ↦ by rw [symCellsInRowBundle_def]; exact (hcard_sym _ k).trans hεh,
    fun q k ↦ by rw [symCellsInColBundle_def]; exact (hcard_sym _ k).trans hεw,
    fun p k ↦ by rw [symCellsInCageRowBundle_def]; exact (hcard_sym _ k).trans hεh,
    fun q k ↦ by rw [symCellsInCageColBundle_def]; exact (hcard_sym _ k).trans hεw⟩

/-- Double-counting obstruction: `twoCellCounterexampleS` admits no fractional completion under
`swappedCellBox` for any `h ≥ 3`, `w ≥ 3`. -/
theorem not_hasFractionalPolyominoSudokuCompletion_twoCellCounterexampleS
    (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    ¬ HasFractionalPolyominoSudokuCompletion (swappedCellBox h w hh hw)
        (twoCellCounterexampleS h w hh hw) := by
  rw [hasFractionalPolyominoSudokuCompletion_iff]; rintro ⟨f, hf⟩
  rcases isFractionalPolyominoSudokuCompletion_iff.mp hf with ⟨hbound, hfill, _, hrow, hcell, hbox⟩
  let A := cellA h w hh hw; let B := cellB h w hh hw
  let k₀ : Fin (h * w) := ⟨0, by nlinarith⟩; let k₁ : Fin (h * w) := ⟨1, by nlinarith⟩
  let p₀ : Fin w := ⟨0, by omega⟩
  let U := (Finset.univ : Finset (Fin (h * w) × Fin (h * w))).filter fun p ↦ rowBundle p.1 = p₀
  let V := (Finset.univ : Finset (Fin (h * w) × Fin (h * w))).filter
    fun p ↦ boxRowBundle (swappedCellBox h w hh hw p.1 p.2) = p₀
  have hU_sum : ∑ p ∈ U, f p.1 p.2 k₀ = (h : ℝ) := by
    have hprod : U = rowsInBundle h p₀ ×ˢ (Finset.univ : Finset (Fin (h * w))) := by
      ext ⟨i, j⟩; simp [U]
    rw [hprod, Finset.sum_product]; simp_rw [hrow _ k₀]
    rw [Finset.sum_const, card_rowsInBundle, nsmul_eq_mul, mul_one]
  let L₀ : Finset (Fin (h * w)) := Finset.univ.filter fun ℓ ↦ boxRowBundle ℓ = p₀
  have hL₀_eq : L₀ = rowsInBundle h p₀ := by
    ext ℓ; simp [L₀, mem_rowsInBundle_iff, Fin.ext_iff, val_boxRowBundle, val_rowBundle]
  have hV_sum : ∑ p ∈ V, f p.1 p.2 k₀ = (h : ℝ) := by
    have hV_eq : V = L₀.biUnion (boxCells' (swappedCellBox h w hh hw)) := by
      ext ⟨i, j⟩; simp only [V, L₀, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, mem_boxCells'_iff]
      exact ⟨fun hmem ↦ ⟨swappedCellBox h w hh hw i j, hmem, rfl⟩, fun ⟨_, hℓ, heq⟩ ↦ heq ▸ hℓ⟩
    have hdisj : Set.PairwiseDisjoint (L₀ : Set (Fin (h * w)))
        (boxCells' (swappedCellBox h w hh hw)) := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
      fun _ h₁ h₂ ↦ hne ((mem_boxCells'_iff.mp h₁).symm.trans (mem_boxCells'_iff.mp h₂))
    rw [hV_eq, Finset.sum_biUnion hdisj]; simp_rw [hbox _ k₀]
    rw [Finset.sum_const, hL₀_eq, card_rowsInBundle, nsmul_eq_mul, mul_one]
  have hAU : A ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (rowBundle_cellA h w hh hw)⟩
  have hBV : B ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [swappedCellBox_eq_sudokuBox_swap, Equiv.swap_apply_right, boxRowBundle_sudokuBox]
    exact Fin.ext (rowBundle_cellA h w hh hw)⟩
  have hUV_erase : U.erase A = V.erase B := by
    ext p; simp only [Finset.mem_erase, U, V, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hpA, hpU⟩ ↦ ?_, fun ⟨hpB, hpV⟩ ↦ ?_⟩
    · have hpB : p ≠ B := fun hB ↦ by
        subst hB; have h1 := congrArg Fin.val hpU; rw [rowBundle_cellB] at h1; dsimp [p₀] at h1
        omega
      refine ⟨hpB, ?_⟩
      rw [swappedCellBox_eq_sudokuBox_swap, Equiv.swap_apply_of_ne_of_ne hpA hpB,
        boxRowBundle_sudokuBox]; exact hpU
    · have hpA : p ≠ A := fun hA ↦ by
        subst hA
        rw [swappedCellBox_eq_sudokuBox_swap, Equiv.swap_apply_left, boxRowBundle_sudokuBox] at hpV
        have h1 := congrArg Fin.val hpV; rw [rowBundle_cellB] at h1; dsimp [p₀] at h1; omega
      refine ⟨hpA, ?_⟩
      rw [swappedCellBox_eq_sudokuBox_swap, Equiv.swap_apply_of_ne_of_ne hpA hpB,
        boxRowBundle_sudokuBox] at hpV; exact hpV
  have hfAB : f A.1 A.2 k₀ = f B.1 B.2 k₀ := by
    have h1 := Finset.add_sum_erase U (fun p ↦ f p.1 p.2 k₀) hAU
    have h2 := Finset.add_sum_erase V (fun p ↦ f p.1 p.2 k₀) hBV
    rw [hU_sum] at h1; rw [hV_sum, ← hUV_erase] at h2; linarith
  have hfA1 : f A.1 A.2 k₀ = 1 :=
    hfill A.1 A.2 k₀ (by simp [twoCellCounterexampleS_apply, A, k₀])
  have hfB1 : f B.1 B.2 k₁ = 1 := hfill B.1 B.2 k₁
    (by simp [twoCellCounterexampleS_apply, B, k₁, (cellA_ne_cellB h w hh hw).symm])
  have hk01 : k₀ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
  have hsumB : f B.1 B.2 k₀ + f B.1 B.2 k₁ ≤ ∑ k : Fin (h * w), f B.1 B.2 k := by
    rw [← Finset.sum_pair hk01]; exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ (hbound B.1 B.2 k).1
  rw [hcell B.1 B.2, hfB1] at hsumB; linarith

/-- Disproof of unmodified Proposition 7.1: for every `α > 0`, `ε > 0`, and `H, W : ℕ`, there
exist `h ≥ H`, `w ≥ W`, a valid 4-connected `α`-approximate cage partition `box'`, and an adapted
`ε`-dense partial polyomino Sudoku `S` admitting no fractional completion. -/
theorem not_prop_alpha_approx_fractionalCompletion :
    ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∀ H W : ℕ, ∃ h w : ℕ, H ≤ h ∧ W ≤ w ∧
      ∃ (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
        (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))),
        IsValidBoxPartition box' ∧ (∀ ℓ, IsFourConnected (boxCells' box' ℓ)) ∧
        IsAlphaApproxBoxes α box' ∧ IsPartialPolyominoSudoku box' S ∧
        IsAdaptedEpsDensePolyominoSudoku box' ε S ∧
        ¬ HasFractionalPolyominoSudokuCompletion box' S := by
  intro α hα ε hε H W
  let N := max (Nat.ceil (1 / α)) (Nat.ceil (1 / ε))
  let h := max 3 (max H N); let w := max 3 (max W N)
  have hh : 3 ≤ h := le_max_left _ _; have hw : 3 ≤ w := le_max_left _ _
  have hNh : N ≤ h := (le_max_right _ _).trans (le_max_right _ _)
  have hNw : N ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hαN : (1 : ℝ) ≤ α * N := (by field_simp : (1 : ℝ) = α * (1 / α)).trans_le <|
    mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)) hα.le
  have hεN : (1 : ℝ) ≤ ε * N := (by field_simp : (1 : ℝ) = ε * (1 / ε)).trans_le <|
    mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)) hε.le
  exact ⟨h, w, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    swappedCellBox h w hh hw, twoCellCounterexampleS h w hh hw,
    isValidBoxPartition_swappedCellBox h w hh hw, isFourConnected_swappedCellBox h w hh hw,
    isAlphaApproxBoxes_swappedCellBox hh hw
      (hαN.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNh) hα.le))
      (hαN.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNw) hα.le)),
    isPartialPolyominoSudoku_twoCellCounterexampleS h w hh hw,
    isAdaptedEpsDensePolyominoSudoku_twoCellCounterexampleS hh hw
      (hεN.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNh) hε.le))
      (hεN.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNw) hε.le)),
    not_hasFractionalPolyominoSudokuCompletion_twoCellCounterexampleS h w hh hw⟩

/-! ### Part 4: Explicit disproofs of `\eqref{eq:alpha}` and `\eqref{eq:triangle-ineq}` -/

private lemma swappedCellBox_ne_sudokuBox (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w) :
    swappedCellBox h w hh hw ≠ sudokuBox := by
  intro heq
  have h1 := congrFun (congrFun heq (cellA h w hh hw).1) (cellA h w hh hw).2
  simp only [swappedCellBox_apply, ↓reduceIte] at h1
  exact sudokuBox_cellA_ne_cellB h w hh hw h1.symm

/-- Explicit disproof of `\eqref{eq:alpha}` on valid 4-connected `α`-approximate polyomino
partitions: for every `0 < α < 1 / 2` and `H, W : ℕ`, there exist `h ≥ H`, `w ≥ W`, and a valid
4-connected `α`-approximate cage partition `box'` violating `‖M - M'‖ ≤ 4 α n`. -/
theorem not_eq_alpha_norm_bound :
    ∀ α : ℝ, 0 < α → α < 1 / 2 → ∀ H W : ℕ, ∃ h w : ℕ, H ≤ h ∧ W ≤ w ∧
      ∃ box' : Fin (h * w) → Fin (h * w) → Fin (h * w),
        IsValidBoxPartition box' ∧ (∀ ℓ, IsFourConnected (boxCells' box' ℓ)) ∧
        IsAlphaApproxBoxes α box' ∧
        ¬ ‖normalMatrix h w - polyominoNormalMatrix box'‖ ≤ 4 * α * (h * w : ℝ) := by
  intro α hα0 hα_half H W
  let N := Nat.ceil (1 / α)
  let h := max 3 (max H N)
  let w := max 3 (max W N)
  have hh : 3 ≤ h := le_max_left _ _
  have hw : 3 ≤ w := le_max_left _ _
  have hNh : N ≤ h := (le_max_right _ _).trans (le_max_right _ _)
  have hNw : N ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hαN : (1 : ℝ) ≤ α * N := (by field_simp : (1 : ℝ) = α * (1 / α)).trans_le <|
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) hα0.le
  exact ⟨h, w, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _), swappedCellBox h w hh hw,
    isValidBoxPartition_swappedCellBox h w hh hw, isFourConnected_swappedCellBox h w hh hw,
    isAlphaApproxBoxes_swappedCellBox hh hw
      (hαN.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNh) hα0.le))
      (hαN.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNw) hα0.le)),
    not_linfty_opNorm_normalMatrix_sub_polyomino_le (by omega) (by omega) hα_half
      (swappedCellBox_ne_sudokuBox h w hh hw)⟩

private def oneCellS (h w : ℕ) (hh : 3 ≤ h) (hw : 3 ≤ w)
    (i j : Fin (h * w)) : Option (Fin (h * w)) :=
  if i.1 = 0 ∧ j.1 = 0 then some ⟨0, by nlinarith⟩ else none

private lemma isPartialPolyominoSudoku_oneCellS {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w)
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    IsPartialPolyominoSudoku box' (oneCellS h w hh hw) := by
  have huniq : ∀ {i₁ j₁ i₂ j₂ s : Fin (h * w)},
      oneCellS h w hh hw i₁ j₁ = some s → oneCellS h w hh hw i₂ j₂ = some s →
        i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ s h1 h2
    dsimp only [oneCellS] at h1 h2
    by_cases hc1 : i₁.1 = 0 ∧ j₁.1 = 0 <;> by_cases hc2 : i₂.1 = 0 ∧ j₂.1 = 0 <;>
      simp_all [Fin.ext_iff]
  rw [isPartialPolyominoSudoku_iff, isPartialLatinSquare_iff]
  exact ⟨⟨fun _ _ _ _ h1 h2 ↦ (huniq h1 h2).2, fun _ _ _ _ h1 h2 ↦ (huniq h1 h2).1⟩,
    fun _ _ _ _ _ _ h1 h2 ↦ huniq h1 h2⟩

private lemma swappedCellBox_zero_zero {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w) :
    swappedCellBox h w hh hw ⟨0, by nlinarith⟩ ⟨0, by nlinarith⟩ = ⟨0, by nlinarith⟩ := by
  have hneA : (⟨0, by nlinarith⟩, (⟨0, by nlinarith⟩ : Fin (h * w))) ≠ cellA h w hh hw := by
    intro heq; have h1 := congrArg (fun p ↦ p.1.1) heq; dsimp [cellA] at h1; omega
  have hneB : (⟨0, by nlinarith⟩, (⟨0, by nlinarith⟩ : Fin (h * w))) ≠ cellB h w hh hw := by
    intro heq; have h1 := congrArg (fun p ↦ p.1.1) heq; dsimp [cellB] at h1; omega
  simp only [swappedCellBox_apply, hneA, hneB, ↓reduceIte]
  ext; simp [val_sudokuBox]

private lemma mem_polyominoResidualEdgeFinset_oneCellS {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w)
    (e : SudokuEdge h w) :
    e ∈ polyominoResidualEdgeFinset (swappedCellBox h w hh hw) (oneCellS h w hh hw) ↔
      e ≠ .rc ⟨0, by nlinarith⟩ ⟨0, by nlinarith⟩ ∧
      e ≠ .rs ⟨0, by nlinarith⟩ ⟨0, by nlinarith⟩ ∧
      e ≠ .cs ⟨0, by nlinarith⟩ ⟨0, by nlinarith⟩ ∧
      e ≠ .bs ⟨0, by nlinarith⟩ ⟨0, by nlinarith⟩ := by
  have hbox0 := swappedCellBox_zero_zero hh hw
  let z : Fin (h * w) := ⟨0, by nlinarith⟩
  rw [mem_polyominoResidualEdgeFinset_iff]
  cases e with
  | rc i j =>
    simp only [polyominoIsResidualEdge_rc, oneCellS, ne_eq, SudokuEdge.rc.injEq, reduceCtorEq,
      not_false_eq_true, and_true, Fin.ext_iff]
    by_cases h : i.1 = 0 ∧ j.1 = 0 <;> simp [h]
  | rs i k =>
    simp only [polyominoIsResidualEdge_rs, oneCellS, ne_eq, SudokuEdge.rs.injEq, reduceCtorEq,
      not_false_eq_true, true_and, and_true, Fin.ext_iff]
    refine ⟨fun hall ⟨hi, hk⟩ ↦ hall z (by simp [z, hi, show z = k from Fin.ext hk.symm]),
      fun hne j hj ↦ ?_⟩
    by_cases hc : i.1 = 0 ∧ j.1 = 0
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hj
      exact hne ⟨hc.1, (congrArg Fin.val hj).symm⟩
    · simp [hc] at hj
  | cs j k =>
    simp only [polyominoIsResidualEdge_cs, oneCellS, ne_eq, SudokuEdge.cs.injEq, reduceCtorEq,
      not_false_eq_true, true_and, and_true, Fin.ext_iff]
    refine ⟨fun hall ⟨hj, hk⟩ ↦ hall z (by simp [z, hj, show z = k from Fin.ext hk.symm]),
      fun hne i hi ↦ ?_⟩
    by_cases hc : i.1 = 0 ∧ j.1 = 0
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hi
      exact hne ⟨hc.2, (congrArg Fin.val hi).symm⟩
    · simp [hc] at hi
  | bs ℓ k =>
    simp only [polyominoIsResidualEdge_bs, oneCellS, ne_eq, SudokuEdge.bs.injEq, reduceCtorEq,
      not_false_eq_true, true_and, Fin.ext_iff]
    refine ⟨fun hall ⟨hℓ, hk⟩ ↦ hall (z, z)
        (mem_boxCells'_iff.mpr (hbox0.trans (Fin.ext hℓ.symm)))
        (by simp [z, show z = k from Fin.ext hk.symm]),
      fun hne ⟨i, j⟩ hp hij ↦ ?_⟩
    by_cases hc : i.1 = 0 ∧ j.1 = 0
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hij
      have hℓ0 : ℓ = z := by
        rw [← mem_boxCells'_iff.mp hp, show i = z from Fin.ext hc.1,
          show j = z from Fin.ext hc.2, hbox0]
      exact hne ⟨congrArg Fin.val hℓ0, (congrArg Fin.val hij).symm⟩
    · simp [hc] at hij

private lemma swappedCellBox_eq_zero_bounds {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w)
    {i j : Fin (h * w)} (hb : (swappedCellBox h w hh hw i j).1 = 0) :
    i.1 ≤ h ∧ j.1 < w := by
  have hcellB : (sudokuBox (cellB h w hh hw).1 (cellB h w hh hw).2).1 = h := by
    rw [val_sudokuBox, ← val_rowBundle, ← val_colBundle, rowBundle_cellB, colBundle_cellB]; ring
  rw [swappedCellBox_apply] at hb
  by_cases hA : (i, j) = cellA h w hh hw
  · simp only [hA, ↓reduceIte] at hb; omega
  · by_cases hB : (i, j) = cellB h w hh hw
    · have hi : i.1 = h := by simpa [cellB] using congrArg (fun p ↦ p.1.1) hB
      have hj : j.1 = 1 := by simpa [cellB] using congrArg (fun p ↦ p.2.1) hB
      omega
    · simp only [hA, hB, ↓reduceIte, val_sudokuBox] at hb
      obtain ⟨h0_left, h0_right⟩ := Nat.add_eq_zero_iff.mp hb
      have hi0 : i.1 < h := by
        by_contra hge; push Not at hge
        exact absurd h0_left (Nat.mul_pos (by omega) (Nat.div_pos hge (by omega))).ne'
      have hj0 : j.1 < w := by
        by_contra hge; push Not at hge
        exact absurd h0_right (Nat.div_pos hge (by omega)).ne'
      exact ⟨hi0.le, hj0⟩

private lemma hasPolyominoAvailability_oneCellS {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w)
    {δ : ℝ} (hδh : (3 : ℝ) ≤ δ * h) (hδw : (3 : ℝ) ≤ δ * w) :
    HasPolyominoAvailability (swappedCellBox h w hh hw) (1 - δ) (oneCellS h w hh hw) := by
  classical
  have hvalid := isValidBoxPartition_swappedCellBox h w hh hw
  let box' := swappedCellBox h w hh hw
  let S := oneCellS h w hh hw
  let z : Fin (h * w) := ⟨0, by nlinarith⟩
  rw [hasPolyominoAvailability_iff]; intro e he
  let T := Finset.univ.filter (fun t : SudokuTile h w ↦ e ∈ polyominoTileEdges box' t)
  let A := (polyominoAvailTiles box' S).filter (fun t ↦ e ∈ polyominoTileEdges box' t)
  let U := T.filter (fun t ↦ t ∉ polyominoAvailTiles box' S)
  have hdisj : Disjoint A U :=
    Finset.disjoint_left.mpr fun _ hA hU ↦ (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hA).1
  have hunion : A ∪ U = T := by
    ext t; simp only [A, U, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hTcard : T.card = h * w := by
    have hdiag := polyominoNormalMatrix_diag hvalid e; rw [polyominoNormalMatrix_apply] at hdiag
    exact_mod_cast (by simpa [T, box', and_self, Nat.cast_mul] using hdiag :
      (T.card : ℝ) = (h * w : ℕ))
  have hmemU : ∀ t ∈ U, e ∈ polyominoTileEdges box' t ∧
      ((t.1.1 = 0 ∧ t.2.1.1 = 0) ∨ (t.1.1 = 0 ∧ t.2.2.1 = 0) ∨
       (t.2.1.1 = 0 ∧ t.2.2.1 = 0) ∨ ((box' t.1 t.2.1).1 = 0 ∧ t.2.2.1 = 0)) := by
    intro t ht; rcases Finset.mem_filter.mp ht with ⟨htT, hnot⟩
    refine ⟨(Finset.mem_filter.mp htT).2, ?_⟩
    rw [mem_polyominoAvailTiles_iff, Finset.not_subset] at hnot
    rcases hnot with ⟨f, hft, hfnot⟩
    rw [mem_polyominoResidualEdgeFinset_oneCellS] at hfnot
    rcases mem_polyominoTileEdges_iff.mp hft with rfl | rfl | rfl | rfl
    · left; by_contra h'; exact hfnot ⟨by simp [Fin.ext_iff, h'], by simp, by simp, by simp⟩
    · right; left; by_contra h'; exact hfnot ⟨by simp, by simp [Fin.ext_iff, h'], by simp, by simp⟩
    · right; right; left
      by_contra h'; exact hfnot ⟨by simp, by simp, by simp [Fin.ext_iff, h'], by simp⟩
    · right; right; right
      by_contra h'; exact hfnot ⟨by simp, by simp, by simp, by simp [Fin.ext_iff, h']⟩
  have hcard_one : ∀ (i₀ j₀ k₀ : Fin (h * w)),
      (∀ t ∈ U, t = (i₀, j₀, k₀)) → U.card ≤ h + w + 1 := fun _ _ _ h ↦
    (Finset.card_le_one.mpr fun a ha b hb ↦ (h a ha).trans (h b hb).symm).trans (by omega)
  have hU_le : U.card ≤ h + w + 1 := by
    rw [mem_polyominoResidualEdgeFinset_oneCellS] at he
    cases e with
    | rc i j =>
      have hij : ¬ (i.1 = 0 ∧ j.1 = 0) := fun h' ↦ he.1 (by simp [Fin.ext_iff, h'.1, h'.2])
      refine hcard_one i j z fun ⟨i', j', k'⟩ ht ↦ ?_
      rcases hmemU _ ht with ⟨het, hbad⟩
      have ⟨hi', hj'⟩ : i' = i ∧ j' = j := by simpa [eq_comm] using het
      subst hi' hj'
      have hk0 : k'.1 = 0 := by
        rcases hbad with h' | h' | h' | h' <;> first | exact absurd h' hij | exact h'.2
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext hk0))
    | rs i k =>
      have hik : ¬ (i.1 = 0 ∧ k.1 = 0) := fun h' ↦ he.2.1 (by simp [Fin.ext_iff, h'.1, h'.2])
      by_cases hk0 : k.1 = 0
      · have hi0 : i.1 ≠ 0 := fun h' ↦ hik ⟨h', hk0⟩
        have hsub : U ⊆ (colsInBundle w ⟨0, by omega⟩).image (fun j' ↦ (i, j', k)) := by
          intro ⟨i', j', k'⟩ ht; rcases hmemU _ ht with ⟨het, hbad⟩
          have ⟨hi', hk'⟩ : i' = i ∧ k' = k := by simpa [eq_comm] using het
          subst hi' hk'
          have hjw : j'.1 < w := by
            rcases hbad with h' | h' | h' | h'
            · exact absurd h'.1 hi0
            · exact absurd h'.1 hi0
            · rw [h'.1]; omega
            · exact (swappedCellBox_eq_zero_bounds hh hw h'.1).2
          exact Finset.mem_image.mpr ⟨j', mem_colsInBundle_iff.mpr
            (Fin.ext ((val_colBundle j').trans (Nat.div_eq_of_lt hjw))), rfl⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
          ((card_colsInBundle w ⟨0, by omega⟩).le.trans (by omega)))
      · refine hcard_one i z k fun ⟨i', j', k'⟩ ht ↦ ?_
        rcases hmemU _ ht with ⟨het, hbad⟩
        have ⟨hi', hk'⟩ : i' = i ∧ k' = k := by simpa [eq_comm] using het
        subst hi' hk'
        have hj0 : j'.1 = 0 := by
          rcases hbad with h' | h' | h' | h' <;> first | exact h'.2 | exact absurd h'.2 hk0
        exact Prod.ext rfl (Prod.ext (Fin.ext hj0) rfl)
    | cs j k =>
      have hjk : ¬ (j.1 = 0 ∧ k.1 = 0) := fun h' ↦ he.2.2.1 (by simp [Fin.ext_iff, h'.1, h'.2])
      by_cases hk0 : k.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h' ↦ hjk ⟨h', hk0⟩
        have hsub : U ⊆ (insert (cellB h w hh hw).1 (rowsInBundle h ⟨0, by omega⟩)).image
            (fun i' ↦ (i', j, k)) := by
          intro ⟨i', j', k'⟩ ht; rcases hmemU _ ht with ⟨het, hbad⟩
          have ⟨hj', hk'⟩ : j' = j ∧ k' = k := by simpa [eq_comm] using het
          subst hj' hk'
          have hil : i'.1 ≤ h := by
            rcases hbad with h' | h' | h' | h'
            · exact absurd h'.2 hj0
            · rw [h'.1]; omega
            · exact absurd h'.1 hj0
            · exact (swappedCellBox_eq_zero_bounds hh hw h'.1).1
          refine Finset.mem_image.mpr ⟨i', ?_, rfl⟩
          rcases Nat.lt_or_eq_of_le hil with hlt | heqh
          · exact Finset.mem_insert_of_mem (mem_rowsInBundle_iff.mpr
              (Fin.ext ((val_rowBundle i').trans (Nat.div_eq_of_lt hlt))))
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heqh))
        have hle := (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (Finset.card_insert_le _ _))
        rw [card_rowsInBundle] at hle; omega
      · refine hcard_one z j k fun ⟨i', j', k'⟩ ht ↦ ?_
        rcases hmemU _ ht with ⟨het, hbad⟩
        have ⟨hj', hk'⟩ : j' = j ∧ k' = k := by simpa [eq_comm] using het
        subst hj' hk'
        have hi0 : i'.1 = 0 := by
          rcases hbad with h' | h' | h' | h' <;> first | exact h'.1 | exact absurd h'.2 hk0
        exact Prod.ext (Fin.ext hi0) (Prod.ext rfl rfl)
    | bs ℓ k =>
      have hℓk : ¬ (ℓ.1 = 0 ∧ k.1 = 0) := fun h' ↦ he.2.2.2 (by simp [Fin.ext_iff, h'.1, h'.2])
      by_cases hk0 : k.1 = 0
      · have hℓ0 : ℓ.1 ≠ 0 := fun h' ↦ hℓk ⟨h', hk0⟩
        have hsub : U ⊆
            (colsInBundle w (boxColBundle ℓ)).image (fun j' ↦ (z, j', k)) ∪
            (insert (cellA h w hh hw).1 (rowsInBundle h (boxRowBundle ℓ))).image
              (fun i' ↦ (i', z, k)) := by
          intro ⟨i', j', k'⟩ ht; rcases hmemU _ ht with ⟨het, hbad⟩
          have ⟨hb, hk'⟩ : box' i' j' = ℓ ∧ k' = k := by simpa [eq_comm] using het
          subst hk'
          have h0 : i'.1 = 0 ∨ j'.1 = 0 := by
            rcases hbad with h' | h' | h' | h'
            · exact Or.inl h'.1
            · exact Or.inl h'.1
            · exact Or.inr h'.1
            · exact absurd (by rw [hb] at h'; exact h'.1) hℓ0
          rcases h0 with hi0 | hj0
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j', ?_, ?_⟩)
            · have hneA : (i', j') ≠ cellA h w hh hw := fun heq ↦ by
                have h1 := congrArg (fun p ↦ p.1.1) heq; dsimp [cellA] at h1; omega
              have hneB : (i', j') ≠ cellB h w hh hw := fun heq ↦ by
                have h1 := congrArg (fun p ↦ p.1.1) heq; dsimp [cellB] at h1; omega
              simp only [box', swappedCellBox_apply, hneA, hneB, ↓reduceIte] at hb
              rw [mem_colsInBundle_iff, ← boxColBundle_sudokuBox i' j', hb]
            · exact Prod.ext (Fin.ext hi0.symm) rfl
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i', ?_, ?_⟩)
            · by_cases hA : (i', j') = cellA h w hh hw
              · exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst hA))
              · have hneB : (i', j') ≠ cellB h w hh hw := fun heq ↦ by
                  have h1 := congrArg (fun p ↦ p.2.1) heq; dsimp [cellB] at h1; omega
                simp only [box', swappedCellBox_apply, hA, hneB, ↓reduceIte] at hb
                exact Finset.mem_insert_of_mem
                  (mem_rowsInBundle_iff.mpr ((boxRowBundle_sudokuBox i' j').symm.trans
                    (congrArg boxRowBundle hb)))
            · exact Prod.ext rfl (Prod.ext (Fin.ext hj0.symm) rfl)
        have hle1 : ((colsInBundle w (boxColBundle ℓ)).image (fun j' ↦ (z, j', k))).card ≤ w :=
          Finset.card_image_le.trans (card_colsInBundle w (boxColBundle ℓ)).le
        have hle2 : ((insert (cellA h w hh hw).1 (rowsInBundle h (boxRowBundle ℓ))).image
            (fun i' ↦ (i', z, k))).card ≤ 1 + h := by
          have h0 :
              (insert (cellA h w hh hw).1 (rowsInBundle h (boxRowBundle ℓ))).card ≤ 1 + h := by
            refine (Finset.card_insert_le _ _).trans ?_
            rw [card_rowsInBundle]; omega
          exact Finset.card_image_le.trans h0
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      · refine hcard_one z z k fun ⟨i', j', k'⟩ ht ↦ ?_
        rcases hmemU _ ht with ⟨het, hbad⟩
        have ⟨_, hk'⟩ : box' i' j' = ℓ ∧ k' = k := by simpa [eq_comm] using het
        subst hk'
        have hij0 : i'.1 = 0 ∧ j'.1 = 0 := by
          rcases hbad with h' | h' | h' | h' <;> first | exact h' | exact absurd h'.2 hk0
        exact Prod.ext (Fin.ext hij0.1) (Prod.ext (Fin.ext hij0.2) rfl)
  have hsum_real : (A.card : ℝ) + (U.card : ℝ) = (h * w : ℕ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, hTcard])
  have hU_real : (U.card : ℝ) ≤ (h : ℝ) + (w : ℝ) + 1 := by exact_mod_cast hU_le
  have hh3 : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hmul1 : 3 * (w : ℝ) ≤ δ * (h * w : ℕ) := by
    rw [Nat.cast_mul]; nlinarith [mul_le_mul_of_nonneg_right hδh (Nat.cast_nonneg w)]
  have hmul2 : 3 * (h : ℝ) ≤ δ * (h * w : ℕ) := by
    rw [Nat.cast_mul]; nlinarith [mul_le_mul_of_nonneg_right hδw (Nat.cast_nonneg h)]
  have hU_delta : (U.card : ℝ) ≤ δ * (h * w : ℕ) := by linarith
  change (1 - δ) * (h * w : ℕ) ≤ (A.card : ℝ)
  linarith

private lemma isAdaptedEpsDensePolyominoSudoku_oneCellS {h w : ℕ} (hh : 3 ≤ h) (hw : 3 ≤ w)
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
    {δ : ℝ} (hδh : (1 : ℝ) ≤ δ * h) (hδw : (1 : ℝ) ≤ δ * w) :
    IsAdaptedEpsDensePolyominoSudoku box' δ (oneCellS h w hh hw) := by
  rw [isAdaptedEpsDensePolyominoSudoku_iff]
  have hδhw : (1 : ℝ) ≤ δ * (h * w : ℕ) := by
    rw [Nat.cast_mul]; have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
    nlinarith
  have hpt : ∀ p₁ p₂ : Fin (h * w) × Fin (h * w),
      oneCellS h w hh hw p₁.1 p₁.2 ≠ none → oneCellS h w hh hw p₂.1 p₂.2 ≠ none → p₁ = p₂ :=
    fun p₁ p₂ h1 h2 ↦ by
      dsimp only [oneCellS] at h1 h2
      by_cases c1 : p₁.1.1 = 0 ∧ p₁.2.1 = 0 <;> by_cases c2 : p₂.1.1 = 0 ∧ p₂.2.1 = 0 <;>
        simp_all [Prod.ext_iff, Fin.ext_iff]
  have hcard_sym : ∀ P : Fin (h * w) × Fin (h * w) → Prop, [DecidablePred P] → ∀ k : Fin (h * w),
      ((Finset.univ.filter fun ij ↦
        P ij ∧ oneCellS h w hh hw ij.1 ij.2 = some k).card : ℝ) ≤ 1 := fun P _ k ↦
    Nat.cast_le_one.mpr <| Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
      hpt p₁ p₂ (by rw [(Finset.mem_filter.mp hp₁).2.2]; exact Option.some_ne_none k)
        (by rw [(Finset.mem_filter.mp hp₂).2.2]; exact Option.some_ne_none k)
  refine ⟨fun i ↦ le_trans (by exact_mod_cast (Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
      congrArg Prod.snd (hpt (i, j₁) (i, j₂)
        (mem_filledColsInRow_iff.mp hj₁) (mem_filledColsInRow_iff.mp hj₂)))) hδhw,
    fun j ↦ le_trans (by exact_mod_cast (Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦
      congrArg Prod.fst (hpt (i₁, j) (i₂, j)
        (mem_filledRowsInCol_iff.mp hi₁) (mem_filledRowsInCol_iff.mp hi₂)))) hδhw,
    fun ℓ ↦ le_trans (by exact_mod_cast (Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
      hpt p₁ p₂ (mem_filledCellsInBox'_iff.mp hp₁).2 (mem_filledCellsInBox'_iff.mp hp₂).2)) hδhw,
    fun p k ↦ by rw [symCellsInRowBundle_def]; exact (hcard_sym _ k).trans hδh,
    fun q k ↦ by rw [symCellsInColBundle_def]; exact (hcard_sym _ k).trans hδw,
    fun p k ↦ by rw [symCellsInCageRowBundle_def]; exact (hcard_sym _ k).trans hδh,
    fun q k ↦ by rw [symCellsInCageColBundle_def]; exact (hcard_sym _ k).trans hδw⟩

/-- Explicit disproof of `\eqref{eq:triangle-ineq}` on valid 4-connected `α`-approximate cages
and non-empty `(1 - δ)`-available adapted `δ`-dense partial polyomino Sudokus: for all
`α, δ > 0` with `α + δ < 1 / 2` and `H, W : ℕ`, there exist `h ≥ H`, `w ≥ W`, `box'`, and `S`
violating `‖M - M̃‖ < 4 * (α + δ) * (h * w)`. -/
theorem not_eq_triangle_ineq_norm_bound :
    ∀ α δ : ℝ, 0 < α → 0 < δ → α + δ < 1 / 2 → ∀ H W : ℕ, ∃ h w : ℕ, H ≤ h ∧ W ≤ w ∧
      ∃ (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
        (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))),
        IsValidBoxPartition box' ∧ (∀ ℓ, IsFourConnected (boxCells' box' ℓ)) ∧
        IsAlphaApproxBoxes α box' ∧ IsPartialPolyominoSudoku box' S ∧
        HasPolyominoAvailability box' (1 - δ) S ∧ IsAdaptedEpsDensePolyominoSudoku box' δ S ∧
        (∃ i j, S i j ≠ none) ∧
        ¬ ‖normalMatrix h w - polyominoBorderedNormalMatrix box' S‖ <
          4 * (α + δ) * (h * w : ℝ) := by
  intro α δ hα0 hδ0 hsum H W
  have h1m : 0 < 1 - 2 * (α + δ) := by linarith
  let N := max (Nat.ceil (1 / α)) (max (Nat.ceil (3 / δ)) (Nat.ceil (1 / (1 - 2 * (α + δ)))))
  let h := max 3 (max H N); let w := max 3 (max W N)
  have hh : 3 ≤ h := le_max_left _ _; have hw : 3 ≤ w := le_max_left _ _
  have hNh : N ≤ h := (le_max_right _ _).trans (le_max_right _ _)
  have hNw : N ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hceil : ∀ {c x : ℝ} {M : ℕ}, 0 < x → Nat.ceil (c / x) ≤ M → c ≤ x * M :=
    fun {c x M} hx hM ↦ (by field_simp : c = x * (c / x)).trans_le <|
      mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (by exact_mod_cast hM)) hx.le
  have hαh : (1 : ℝ) ≤ α * h := hceil hα0 ((le_max_left _ _).trans hNh)
  have hαw : (1 : ℝ) ≤ α * w := hceil hα0 ((le_max_left _ _).trans hNw)
  have hδh : (3 : ℝ) ≤ δ * h := hceil hδ0 (((le_max_left _ _).trans (le_max_right _ _)).trans hNh)
  have hδw : (3 : ℝ) ≤ δ * w := hceil hδ0 (((le_max_left _ _).trans (le_max_right _ _)).trans hNw)
  have hhwN : N ≤ h * w := hNh.trans (Nat.le_mul_of_pos_right h (by omega))
  have h1hw : (1 : ℝ) ≤ (1 - 2 * (α + δ)) * (h * w : ℝ) := by
    rw [← Nat.cast_mul]
    exact hceil h1m (((le_max_right _ _).trans (le_max_right _ _)).trans hhwN)
  let box' := swappedCellBox h w hh hw; let S := oneCellS h w hh hw
  refine ⟨h, w, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _), box', S,
    isValidBoxPartition_swappedCellBox h w hh hw, isFourConnected_swappedCellBox h w hh hw,
    isAlphaApproxBoxes_swappedCellBox hh hw hαh hαw, isPartialPolyominoSudoku_oneCellS hh hw box',
    hasPolyominoAvailability_oneCellS hh hw hδh hδw,
    isAdaptedEpsDensePolyominoSudoku_oneCellS hh hw box' (by linarith) (by linarith),
    ⟨⟨0, by nlinarith⟩, ⟨0, by nlinarith⟩, by simp [S, oneCellS]⟩, ?_⟩
  intro hlt
  let A := cellA h w hh hw; let z : Fin (h * w) := ⟨0, by nlinarith⟩
  let ℓ₁ := sudokuBox A.1 A.2; let ℓ₂ := box' A.1 A.2
  have hℓ₂ : ℓ₂ = sudokuBox (cellB h w hh hw).1 (cellB h w hh hw).2 := by
    simp only [ℓ₂, box', swappedCellBox_apply, A, Prod.mk.eta, ↓reduceIte]
  have hℓ : ℓ₁ ≠ ℓ₂ := hℓ₂ ▸ sudokuBox_cellA_ne_cellB h w hh hw
  have hℓ1 : sudokuBox A.1 A.2 = ℓ₁ := rfl
  have hℓ' : sudokuBox A.1 A.2 ≠ ℓ₂ := hℓ
  have hA0 : A.1.1 ≠ 0 := by dsimp [A, cellA]; omega
  have hrcA : SudokuEdge.rc A.1 A.2 ∈ polyominoResidualEdgeFinset box' S := by
    rw [mem_polyominoResidualEdgeFinset_oneCellS]
    refine ⟨fun h' ↦ hA0 ?_, by simp, by simp, by simp⟩
    exact congrArg Fin.val (SudokuEdge.rc.inj h').1
  have hbs : ∀ ℓ (k : Fin (h * w)), k ≠ z →
      SudokuEdge.bs ℓ k ∈ polyominoResidualEdgeFinset box' S := fun ℓ k hk ↦ by
    rw [mem_polyominoResidualEdgeFinset_oneCellS]
    exact ⟨by simp, by simp, by simp, fun h' ↦ hk (SudokuEdge.bs.inj h').2⟩
  have havA : ∀ k : Fin (h * w), k ≠ z → (A.1, A.2, k) ∈ polyominoAvailTiles box' S :=
    fun k hk ↦ by
      rw [mem_polyominoAvailTiles_iff, polyominoTileEdges_def]; intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact hrcA
      · rw [mem_polyominoResidualEdgeFinset_oneCellS]
        exact ⟨by simp, fun h' ↦ hk (SudokuEdge.rs.inj h').2, by simp, by simp⟩
      · rw [mem_polyominoResidualEdgeFinset_oneCellS]
        exact ⟨by simp, by simp, fun h' ↦ hk (SudokuEdge.cs.inj h').2, by simp⟩
      · exact hbs ℓ₂ k hk
  let K₀ : Finset (Fin (h * w)) := Finset.univ.erase z
  let S₁ : Finset (SudokuEdge h w) := K₀.image (SudokuEdge.bs ℓ₁)
  let S₂ : Finset (SudokuEdge h w) := K₀.image (SudokuEdge.bs ℓ₂)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩; injection h2' with hb _; exact hℓ hb.symm
  have hcardS : ∀ ℓ, (K₀.image (SudokuEdge.bs ℓ)).card = h * w - 1 := fun _ ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ hk ↦ by injection hk),
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ f ∈ S₁ ∪ S₂,
      |(normalMatrix h w - polyominoBorderedNormalMatrix box' S) (.rc A.1 A.2) f| = 1 := by
    intro f hf
    rw [Matrix.sub_apply, ← polyominoNormalMatrix_sudokuBox, polyominoBorderedNormalMatrix_def,
      Matrix.of_apply]
    simp only [hrcA, ↓reduceDIte]
    rcases Finset.mem_union.mp hf with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
      have hkz : k ≠ z := (Finset.mem_erase.mp hk).1
      simp only [hbs ℓ₁ k hkz, ↓reduceDIte, polyominoNormalMatrix_rc_bs, hℓ1, ↓reduceIte,
        polyominoResidualNormalMatrix_apply]
      have hfilt : (polyominoAvailTiles box' S).filter (fun t ↦
          .rc A.1 A.2 ∈ polyominoTileEdges box' t ∧
            .bs ℓ₁ k ∈ polyominoTileEdges box' t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; rintro ⟨i, j, k'⟩ _ ht
        rw [mem_polyomino_rc, mem_polyomino_bs] at ht; dsimp only at ht
        rcases ht with ⟨⟨rfl, rfl⟩, ⟨hb, _⟩⟩; exact hℓ hb.symm
      rw [hfilt, Finset.card_empty, Nat.cast_zero, sub_zero, abs_one]
    · rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩
      have hkz : k ≠ z := (Finset.mem_erase.mp hk).1
      simp only [hbs ℓ₂ k hkz, ↓reduceDIte, polyominoNormalMatrix_rc_bs, hℓ', ↓reduceIte,
        polyominoResidualNormalMatrix_apply]
      have hfilt : (polyominoAvailTiles box' S).filter (fun t ↦
          .rc A.1 A.2 ∈ polyominoTileEdges box' t ∧
            .bs ℓ₂ k ∈ polyominoTileEdges box' t) = {(A.1, A.2, k)} := by
        ext ⟨i, j, k'⟩; simp only [Finset.mem_filter, Finset.mem_singleton, mem_polyomino_rc,
          mem_polyomino_bs]
        refine ⟨fun ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ ↦ rfl, fun ht ↦ ?_⟩
        rcases Prod.mk.inj ht with ⟨rfl, hjk⟩; rcases Prod.mk.inj hjk with ⟨rfl, rfl⟩
        exact ⟨havA _ hkz, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one, zero_sub, abs_neg, abs_one]
  have h1le : 1 ≤ h * w := by nlinarith
  have h2n_le : 2 * ((h * w : ℝ) - 1) ≤
      ‖normalMatrix h w - polyominoBorderedNormalMatrix box' S‖ :=
    calc 2 * ((h * w : ℝ) - 1)
        = ((S₁ ∪ S₂).card : ℝ) := by
          rw [Finset.card_union_of_disjoint hdisj, hcardS, hcardS]
          have hcast : ((h * w - 1 : ℕ) : ℝ) = (h * w : ℝ) - 1 := by
            rw [Nat.cast_sub h1le, Nat.cast_mul, Nat.cast_one]
          rw [Nat.cast_add, hcast]; ring
      _ = ∑ f ∈ S₁ ∪ S₂,
            |(normalMatrix h w - polyominoBorderedNormalMatrix box' S) (.rc A.1 A.2) f| := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ f : SudokuEdge h w,
            |(normalMatrix h w - polyominoBorderedNormalMatrix box' S) (.rc A.1 A.2) f| :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ abs_nonneg _)
      _ ≤ ‖normalMatrix h w - polyominoBorderedNormalMatrix box' S‖ :=
          row_sum_abs_le_linfty_opNorm _ (SudokuEdge.rc A.1 A.2)
  have hexp : (1 - 2 * (α + δ)) * (h * w : ℝ) =
      (h * w : ℝ) - (4 * (α + δ) * (h * w : ℝ)) / 2 := by ring
  linarith

end Papers.arxiv_2310_15279
