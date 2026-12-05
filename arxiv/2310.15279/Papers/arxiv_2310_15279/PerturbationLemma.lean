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
public import Papers.arxiv_2310_15279.SpectralEigenvalues
public import Mathlib.Analysis.Matrix.Normed

import Papers.arxiv_2310_15279.GraphDecomp
import Papers.arxiv_2310_15279.InverseNormBounds
import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation Lemmas for Residual Sudoku Normal Systems (Section 5.1–5.2)

Formalizes the bordered normal matrix perturbation estimates and the Banach nonnegativity lemma of
Sections 5.1–5.2 of Dukes and Nimegeers (`arXiv:2310.15279v3`), under standard Lean axioms:

- `borderedNormalMatrix` (`\widetilde{M}`, `\eqref{eq:M-wiggle}`) and `normalMatrixDelta` (`ΔM`).
- `unavailableTiles` (`U(e)`) and `uVec` (`\mathbf{u}`).
- `normalMatrixDelta_mulVec_ones` and `linfty_opNorm_normalMatrixDelta_le_four_uVec` (Lemma
  5.1): `0 ≤ ΔM *ᵥ 1 ≤ 4 u` and `‖ΔM‖ ≤ 4 ‖u‖`.
- `linfty_opNorm_normalMatrixDelta_le_of_hasAvailability` and
  `linfty_opNorm_normalMatrixDelta_le_of_epsDense` (Lemma 5.2):
  `‖ΔM‖ ≤ 4 δ n` under `(1 - δ)`-availability and `‖ΔM‖ ≤ 12 ε n` under `ε`-density.
- `isUnit_sub_of_linfty_opNorm_inv_mul_lt_one` and `sub_inv_mulVec_mulVec_ones_nonneg`
  (Lemma 5.3): invertibility for `‖A⁻¹ * ΔA‖ < 1` and entrywise
  nonnegativity of `(A - ΔA)⁻¹ *ᵥ (A *ᵥ 1)` for `‖A⁻¹ * ΔA‖ ≤ 1 / 2`.
- `hasFractionalSudokuCompletion_of_shiftedNormalMatrix_perturb`: general reduction from a shifted
  perturbation bound `‖(M + η K)⁻¹ * ΔA‖ ≤ 1 / 2` to `HasFractionalSudokuCompletion S`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix Matrix.Norms.Operator

/-! ### Bordered normal matrix `\widetilde{M}`, `ΔM`, and unavailable tiles `U(e)` -/

/-- Bordered normal matrix `\widetilde{M}` (equation `\eqref{eq:M-wiggle}`), agreeing with
`residualNormalMatrix S` on `E(G_S) × E(G_S)`, `0` on `E(G_S) × (E(G_hw) \ E(G_S))`, and
`normalMatrix h w` on `(E(G_hw) \ E(G_S)) × E(G_hw)`. -/
def borderedNormalMatrix {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.of fun e f ↦
    if he : e ∈ residualEdgeFinset S then
      if hf : f ∈ residualEdgeFinset S then residualNormalMatrix S ⟨e, he⟩ ⟨f, hf⟩ else 0
    else normalMatrix h w e f

lemma borderedNormalMatrix_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    borderedNormalMatrix S = Matrix.of fun e f ↦
      if he : e ∈ residualEdgeFinset S then
        if hf : f ∈ residualEdgeFinset S then residualNormalMatrix S ⟨e, he⟩ ⟨f, hf⟩ else 0
      else normalMatrix h w e f := by rfl

@[grind =]
lemma borderedNormalMatrix_apply {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : SudokuEdge h w) :
    borderedNormalMatrix S e f =
      if he : e ∈ residualEdgeFinset S then
        if hf : f ∈ residualEdgeFinset S then residualNormalMatrix S ⟨e, he⟩ ⟨f, hf⟩ else 0
      else normalMatrix h w e f := by rfl

lemma borderedNormalMatrix_apply_res_res {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {e f : SudokuEdge h w}
    (he : e ∈ residualEdgeFinset S) (hf : f ∈ residualEdgeFinset S) :
    borderedNormalMatrix S e f = residualNormalMatrix S ⟨e, he⟩ ⟨f, hf⟩ := by
  simp [borderedNormalMatrix_apply, he, hf]

lemma borderedNormalMatrix_apply_res_notRes {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {e f : SudokuEdge h w}
    (he : e ∈ residualEdgeFinset S) (hf : f ∉ residualEdgeFinset S) :
    borderedNormalMatrix S e f = 0 := by
  simp [borderedNormalMatrix_apply, he, hf]

lemma borderedNormalMatrix_apply_notRes {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} {e f : SudokuEdge h w}
    (he : e ∉ residualEdgeFinset S) :
    borderedNormalMatrix S e f = normalMatrix h w e f := by
  simp [borderedNormalMatrix_apply, he]

/-- Normal-matrix perturbation `ΔM = M - \widetilde{M}`. -/
def normalMatrixDelta {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  normalMatrix h w - borderedNormalMatrix S

lemma normalMatrixDelta_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    normalMatrixDelta S = normalMatrix h w - borderedNormalMatrix S := by rfl

@[grind =]
lemma normalMatrixDelta_apply {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : SudokuEdge h w) :
    normalMatrixDelta S e f = normalMatrix h w e f - borderedNormalMatrix S e f := by rfl

/-- Unavailable tiles `U(e)` containing edge `e` and at least one non-residual edge
`f ∈ E(G_hw) \ E(G_S)`. -/
def unavailableTiles {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e : SudokuEdge h w) :
    Finset (SudokuTile h w) :=
  Finset.univ.filter
    (fun t ↦ e ∈ tileEdges t ∧ ∃ f ∈ tileEdges t, f ∉ residualEdgeFinset S)

lemma unavailableTiles_def {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e : SudokuEdge h w) :
    unavailableTiles S e = Finset.univ.filter
      (fun t ↦ e ∈ tileEdges t ∧ ∃ f ∈ tileEdges t, f ∉ residualEdgeFinset S) := by rfl

@[grind =]
lemma mem_unavailableTiles_iff {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    {e : SudokuEdge h w} {t : SudokuTile h w} :
    t ∈ unavailableTiles S e ↔ e ∈ tileEdges t ∧ t ∉ availTiles S := by
  simp only [unavailableTiles_def, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_availTiles_iff, Finset.not_subset]

/-- Residual-edge vector `u(e) = |U(e)|` indexed by `e : residualEdgeFinset S`. -/
def uVec {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e : residualEdgeFinset S) : ℝ :=
  ((unavailableTiles S e.1).card : ℝ)

lemma uVec_def {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    uVec S = fun e ↦ ((unavailableTiles S e.1).card : ℝ) := by rfl

lemma uVec_apply {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e : residualEdgeFinset S) : uVec S e = ((unavailableTiles S e.1).card : ℝ) := by rfl

/-- Entrywise formula for `normalMatrixDelta S e f` counting unavailable tiles containing both `e`
and `f` when `e` is residual, and `0` otherwise. -/
theorem normalMatrixDelta_apply_eq_ite {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : SudokuEdge h w) :
    normalMatrixDelta S e f =
      if e ∈ residualEdgeFinset S then
        (((unavailableTiles S e).filter (fun t ↦ f ∈ tileEdges t)).card : ℝ)
      else 0 := by
  by_cases he : e ∈ residualEdgeFinset S
  · simp only [he, ↓reduceIte, normalMatrixDelta_apply]
    by_cases hf : f ∈ residualEdgeFinset S
    · rw [borderedNormalMatrix_apply_res_res he hf, normalMatrix_apply, residualNormalMatrix_apply]
      let A := Finset.univ.filter (fun t : SudokuTile h w ↦ e ∈ tileEdges t ∧ f ∈ tileEdges t)
      let B := (availTiles S).filter (fun t : SudokuTile h w ↦ e ∈ tileEdges t ∧ f ∈ tileEdges t)
      let C := (unavailableTiles S e).filter (fun t : SudokuTile h w ↦ f ∈ tileEdges t)
      have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun t htB htC ↦
        (mem_unavailableTiles_iff.mp (Finset.mem_filter.mp htC).1).2
          (Finset.mem_filter.mp htB).1
      have hunion : A = B ∪ C := by
        ext t
        simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_unavailableTiles_iff]
        tauto
      have hcard : A.card = B.card + C.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hcast : (A.card : ℝ) = (B.card : ℝ) + (C.card : ℝ) := by exact_mod_cast hcard
      change (A.card : ℝ) - (B.card : ℝ) = (C.card : ℝ)
      linarith
    · rw [borderedNormalMatrix_apply_res_notRes he hf, sub_zero, normalMatrix_apply]
      congr 2
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_unavailableTiles_iff,
        mem_availTiles_iff, Finset.not_subset]
      exact ⟨fun ⟨het, hft⟩ ↦ ⟨⟨het, ⟨f, hft, hf⟩⟩, hft⟩, fun ⟨⟨het, _⟩, hft⟩ ↦ ⟨het, hft⟩⟩
  · simp only [he, ↓reduceIte, normalMatrixDelta_apply, borderedNormalMatrix_apply_notRes he,
      sub_self]

/-- Every entry of `normalMatrixDelta S` is nonnegative. -/
theorem normalMatrixDelta_nonneg {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : SudokuEdge h w) :
    0 ≤ normalMatrixDelta S e f := by
  rw [normalMatrixDelta_apply_eq_ite]
  split_ifs <;> positivity

/-! ### Lemma 5.1 and Lemma 5.2 -/

/-- Exact formula for `(ΔM *ᵥ 1) e` (Lemma 5.1). -/
theorem normalMatrixDelta_mulVec_ones {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e : SudokuEdge h w) :
    (normalMatrixDelta S *ᵥ 1) e =
      if he : e ∈ residualEdgeFinset S then 4 * uVec S ⟨e, he⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Pi.one_apply, mul_one, normalMatrixDelta_apply_eq_ite]
  by_cases he : e ∈ residualEdgeFinset S
  · simp only [he, ↓reduceDIte, ↓reduceIte, uVec_apply]
    calc (∑ f : SudokuEdge h w,
          (((unavailableTiles S e).filter (fun t ↦ f ∈ tileEdges t)).card : ℝ))
        = ∑ f : SudokuEdge h w, ∑ t ∈ unavailableTiles S e,
            (if f ∈ tileEdges t then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.card_filter]; push_cast; rfl
      _ = ∑ t ∈ unavailableTiles S e, ∑ f : SudokuEdge h w,
            (if f ∈ tileEdges t then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ t ∈ unavailableTiles S e, (4 : ℝ) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_tileEdges]
          norm_num
      _ = 4 * ((unavailableTiles S e).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp [he]

/-- Every entry of `normalMatrixDelta S *ᵥ 1` is nonnegative. -/
theorem normalMatrixDelta_mulVec_ones_nonneg {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e : SudokuEdge h w) :
    0 ≤ (normalMatrixDelta S *ᵥ 1) e := by
  rw [normalMatrixDelta_mulVec_ones]
  split_ifs
  · dsimp only [uVec]; positivity
  · exact le_rfl

/-- On residual edges `e`, `(normalMatrixDelta S *ᵥ 1) e.1 ≤ 4 * uVec S e`. -/
theorem normalMatrixDelta_mulVec_ones_le_four_uVec {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e : residualEdgeFinset S) :
    (normalMatrixDelta S *ᵥ 1) e.1 ≤ 4 * uVec S e := by
  rw [normalMatrixDelta_mulVec_ones]; simp [e.2]

/-- Norm bound `‖ΔM‖ ≤ 4 ‖u‖` (Lemma 5.1). -/
theorem linfty_opNorm_normalMatrixDelta_le_four_uVec {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    ‖normalMatrixDelta S‖ ≤ 4 * ‖uVec S‖ := by
  refine (linfty_opNorm_le_iff _ (by positivity)).mpr fun e ↦ ?_
  have hsum : ∑ f : SudokuEdge h w, |normalMatrixDelta S e f| =
      (normalMatrixDelta S *ᵥ 1) e := by
    calc ∑ f : SudokuEdge h w, |normalMatrixDelta S e f|
        = ∑ f : SudokuEdge h w, normalMatrixDelta S e f :=
          Finset.sum_congr rfl fun f _ ↦ abs_of_nonneg (normalMatrixDelta_nonneg S e f)
      _ = (normalMatrixDelta S *ᵥ 1) e := by simp [Matrix.mulVec, dotProduct]
  rw [hsum, normalMatrixDelta_mulVec_ones]
  split_ifs with he
  · have hle : |uVec S ⟨e, he⟩| ≤ ‖uVec S‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (uVec S) ⟨e, he⟩
    have hnonneg : 0 ≤ uVec S ⟨e, he⟩ := by dsimp only [uVec]; positivity
    rw [abs_of_nonneg hnonneg] at hle
    linarith
  · positivity

private lemma card_filter_mem_tileEdges {h w : ℕ} (e : SudokuEdge h w) :
    (Finset.univ.filter (fun t : SudokuTile h w ↦ e ∈ tileEdges t)).card = h * w := by
  cases e with
  | rc i j =>
    refine Finset.card_bij (fun t _ ↦ t.2.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans
      (Fintype.card_fin (h * w))
    · intro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hk
      dsimp only at hk; subst k₂
      have h1' : i₁ = i ∧ j₁ = j := by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp h₁).2
      have h2' : i₂ = i ∧ j₂ = j := by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp h₂).2
      rcases h1' with ⟨rfl, rfl⟩; rcases h2' with ⟨rfl, rfl⟩; rfl
    · intro k _
      exact ⟨(i, j, k), by simp, rfl⟩
  | rs i k =>
    refine Finset.card_bij (fun t _ ↦ t.2.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans
      (Fintype.card_fin (h * w))
    · intro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hj
      dsimp only at hj; subst j₂
      have h1' : i₁ = i ∧ k₁ = k := by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp h₁).2
      have h2' : i₂ = i ∧ k₂ = k := by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp h₂).2
      rcases h1' with ⟨rfl, rfl⟩; rcases h2' with ⟨rfl, rfl⟩; rfl
    · intro j _
      exact ⟨(i, j, k), by simp, rfl⟩
  | cs j k =>
    refine Finset.card_bij (fun t _ ↦ t.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans
      (Fintype.card_fin (h * w))
    · intro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hi
      dsimp only at hi; subst i₂
      have h1' : j₁ = j ∧ k₁ = k := by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp h₁).2
      have h2' : j₂ = j ∧ k₂ = k := by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp h₂).2
      rcases h1' with ⟨rfl, rfl⟩; rcases h2' with ⟨rfl, rfl⟩; rfl
    · intro i _
      exact ⟨(i, j, k), by simp, rfl⟩
  | bs ℓ k =>
    refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1))
      (fun t ht ↦ mem_boxCells_iff.mpr (show sudokuBox t.1 t.2.1 = ℓ ∧ t.2.2 = k by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp ht).2).1) ?_ ?_ |>.trans
      (card_boxCells ℓ)
    · intro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have h1' : sudokuBox i₁ j₁ = ℓ ∧ k₁ = k := by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp h₁).2
      have h2' : sudokuBox i₁ j₁ = ℓ ∧ k₂ = k := by
        simpa [mem_tileEdges_iff, eq_comm] using (Finset.mem_filter.mp h₂).2
      rcases h1' with ⟨_, rfl⟩; rcases h2' with ⟨_, rfl⟩; rfl
    · intro ⟨i, j⟩ hp
      exact ⟨(i, j, k), by simp [mem_boxCells_iff.mp hp], rfl⟩

/-- For every edge `e`, the unavailable and available tiles containing `e` partition the `h * w`
tiles incident to `e`. -/
theorem card_unavailableTiles_add_avail {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e : SudokuEdge h w) :
    (unavailableTiles S e).card +
        ((availTiles S).filter (fun t ↦ e ∈ tileEdges t)).card = h * w := by
  have hdisj : Disjoint (unavailableTiles S e) ((availTiles S).filter (fun t ↦ e ∈ tileEdges t)) :=
    Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦
      (mem_unavailableTiles_iff.mp ht₁).2 (Finset.mem_filter.mp ht₂).1
  have hunion : unavailableTiles S e ∪ (availTiles S).filter (fun t ↦ e ∈ tileEdges t) =
      Finset.univ.filter (fun t : SudokuTile h w ↦ e ∈ tileEdges t) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_unavailableTiles_iff]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_filter_mem_tileEdges]

/-- Under `(1 - δ)`-availability, `uVec S e ≤ δ * (h * w)` on every residual edge `e`. -/
theorem uVec_le_of_hasAvailability {h w : ℕ} {δ : ℝ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (havail : HasAvailability (1 - δ) S) (e : residualEdgeFinset S) :
    uVec S e ≤ δ * (h * w : ℕ) := by
  have hsum : uVec S e + (((availTiles S).filter (fun t ↦ e.1 ∈ tileEdges t)).card : ℝ) =
      (h * w : ℕ) := by
    rw [uVec_apply]
    exact_mod_cast card_unavailableTiles_add_avail S e.1
  have hav := hasAvailability_iff.mp havail e.1 e.2
  linarith

/-- Norm bound `‖ΔM‖ ≤ 4 δ n` under `(1 - δ)`-availability (Lemma 5.2, part 1). -/
theorem linfty_opNorm_normalMatrixDelta_le_of_hasAvailability {h w : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (havail : HasAvailability (1 - δ) S) :
    ‖normalMatrixDelta S‖ ≤ 4 * δ * (h * w : ℕ) := by
  have hu : ‖uVec S‖ ≤ δ * (h * w : ℕ) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e ↦ ?_
    have hnonneg : 0 ≤ uVec S e := by dsimp only [uVec]; positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using uVec_le_of_hasAvailability havail e
  calc ‖normalMatrixDelta S‖ ≤ 4 * ‖uVec S‖ := linfty_opNorm_normalMatrixDelta_le_four_uVec S
    _ ≤ 4 * (δ * (h * w : ℕ)) := by linarith
    _ = 4 * δ * (h * w : ℕ) := by ring

/-- Norm bound `‖ΔM‖ ≤ 12 ε n` under `ε`-density (Lemma 5.2, part 2). -/
theorem linfty_opNorm_normalMatrixDelta_le_of_epsDense {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    {ε : ℝ} {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hdense : IsEpsDenseSudoku ε S) :
    ‖normalMatrixDelta S‖ ≤ 12 * ε * (h * w : ℕ) := by
  have hn : 0 < h * w := Nat.mul_pos hh hw
  have hrow0 : ((filledColsInRow S ⟨0, hn⟩).card : ℝ) ≤ ε * (h * w : ℕ) :=
    (isEpsDenseSudoku_iff.mp hdense).1 ⟨0, hn⟩
  have hn_pos : (0 : ℝ) < (h * w : ℕ) := by exact_mod_cast hn
  have hε : 0 ≤ ε := by
    have h0 : (0 : ℝ) ≤ ε * (h * w : ℕ) := le_trans (Nat.cast_nonneg _) hrow0
    exact nonneg_of_mul_nonneg_left h0 hn_pos
  have hle := linfty_opNorm_normalMatrixDelta_le_of_hasAvailability (δ := 3 * ε) (by linarith)
    hdense.hasAvailability
  linarith

/-! ### Lemma 5.3 and perturbation reduction -/

private lemma linfty_opNorm_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  refine (linfty_opNorm_le_iff (1 : Matrix ι ι ℝ) zero_le_one).mpr fun i ↦ ?_
  have hrow : ∑ j : ι, |(1 : Matrix ι ι ℝ) i j| = 1 := by
    simp [Matrix.one_apply, apply_ite abs]
  linarith

private lemma linfty_pi_norm_ones_le (ι : Type*) [Fintype ι] :
    ‖(1 : ι → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  simp

private lemma isUnit_one_sub_and_inv_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : ‖R‖ < 1) :
    IsUnit (1 - R) ∧ ‖(1 - R)⁻¹‖ ≤ 1 / (1 - ‖R‖) := by
  have h1_unit : IsUnit (1 : Matrix ι ι ℝ) := isUnit_one
  have h1_inv : (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (one_mul 1)
  have h1_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := linfty_opNorm_one_le ι
  have h1R : ‖(1 : Matrix ι ι ℝ)⁻¹‖ * ‖-R‖ < 1 := by
    rw [h1_inv, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg R) h1_le).trans_lt hR
  obtain ⟨hu, hnorm⟩ := Matrix.isUnit_add_and_linfty_opNorm_inv_le h1_unit h1R
  rw [sub_eq_add_neg]
  refine ⟨hu, ?_⟩
  rw [h1_inv, norm_neg] at hnorm
  have hden1 : 0 < 1 - ‖R‖ := sub_pos.mpr hR
  have hden2 : 1 - ‖R‖ ≤ 1 - ‖(1 : Matrix ι ι ℝ)‖ * ‖R‖ := by
    have : ‖(1 : Matrix ι ι ℝ)‖ * ‖R‖ ≤ ‖R‖ := mul_le_of_le_one_left (norm_nonneg R) h1_le
    linarith
  exact hnorm.trans (div_le_div₀ zero_le_one h1_le hden1 hden2)

/-- Invertibility under `ℓ_∞` perturbation (Lemma 5.3, part 1): if `A` is
invertible and `‖A⁻¹ * ΔA‖ < 1`, then `A - ΔA` is invertible. -/
theorem isUnit_sub_of_linfty_opNorm_inv_mul_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A ΔA : Matrix ι ι ℝ} (hA : IsUnit A) (hnorm : ‖A⁻¹ * ΔA‖ < 1) :
    IsUnit (A - ΔA) := by
  have hmul : A * (1 - A⁻¹ * ΔA) = A - ΔA := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]
  rw [← hmul]
  exact hA.mul (isUnit_one_sub_and_inv_bound hnorm).1

/-- Entrywise nonnegativity under `ℓ_∞` perturbation (Lemma 5.3, part 2):
if `A` is invertible and `‖A⁻¹ * ΔA‖ ≤ 1 / 2`, then `(A - ΔA)⁻¹ *ᵥ (A *ᵥ 1)` is entrywise
nonnegative. -/
theorem sub_inv_mulVec_mulVec_ones_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A ΔA : Matrix ι ι ℝ} (hA : IsUnit A) (hnorm : ‖A⁻¹ * ΔA‖ ≤ 1 / 2) (i : ι) :
    0 ≤ ((A - ΔA)⁻¹ *ᵥ (A *ᵥ 1)) i := by
  let R := A⁻¹ * ΔA
  have hR_lt : ‖R‖ < 1 := lt_of_le_of_lt hnorm (by norm_num)
  obtain ⟨h1R, hinv_le⟩ := isUnit_one_sub_and_inv_bound hR_lt
  have h1R_det : IsUnit (1 - R).det := (Matrix.isUnit_iff_isUnit_det (1 - R)).mp h1R
  have hsub_unit : IsUnit (A - ΔA) := isUnit_sub_of_linfty_opNorm_inv_mul_lt_one hA hR_lt
  have hsub_det : IsUnit (A - ΔA).det := (Matrix.isUnit_iff_isUnit_det (A - ΔA)).mp hsub_unit
  have hmul : A * (1 - R) = A - ΔA := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]
  have hx_eq : (A - ΔA)⁻¹ *ᵥ (A *ᵥ 1) = (1 - R)⁻¹ *ᵥ 1 := by
    have hinv : (A - ΔA)⁻¹ * A = (1 - R)⁻¹ := by
      calc (A - ΔA)⁻¹ * A
          = (A - ΔA)⁻¹ * (A * (1 - R) * (1 - R)⁻¹) := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (1 - R) h1R_det, Matrix.mul_one]
        _ = ((A - ΔA)⁻¹ * (A - ΔA)) * (1 - R)⁻¹ := by rw [hmul, Matrix.mul_assoc]
        _ = (1 - R)⁻¹ := by rw [Matrix.nonsing_inv_mul (A - ΔA) hsub_det, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hinv]
  rw [hx_eq]
  have hdiff : (1 - R)⁻¹ - 1 = (1 - R)⁻¹ * R := by
    calc (1 - R)⁻¹ - 1
        = (1 - R)⁻¹ * (1 - R + R) - (1 - R)⁻¹ * (1 - R) := by
          rw [sub_add_cancel, mul_one, Matrix.nonsing_inv_mul (1 - R) h1R_det]
      _ = (1 - R)⁻¹ * R := by rw [mul_add, add_sub_cancel_left]
  have hv : ((1 - R)⁻¹ *ᵥ 1) i - 1 = (((1 - R)⁻¹ * R) *ᵥ 1) i := by
    have h1 : (((1 - R)⁻¹ - 1) *ᵥ (1 : ι → ℝ)) i = (((1 - R)⁻¹ * R) *ᵥ 1) i := by
      rw [hdiff]
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h1
  have habs_i : |(((1 - R)⁻¹ * R) *ᵥ (1 : ι → ℝ)) i| ≤ ‖((1 - R)⁻¹ * R) *ᵥ (1 : ι → ℝ)‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (((1 - R)⁻¹ * R) *ᵥ (1 : ι → ℝ)) i
  have hnorm_v : ‖((1 - R)⁻¹ * R) *ᵥ (1 : ι → ℝ)‖ ≤ 1 := by
    calc ‖((1 - R)⁻¹ * R) *ᵥ (1 : ι → ℝ)‖
        ≤ ‖(1 - R)⁻¹ * R‖ * ‖(1 : ι → ℝ)‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖(1 - R)⁻¹ * R‖ * 1 :=
          mul_le_mul_of_nonneg_left (linfty_pi_norm_ones_le ι) (norm_nonneg _)
      _ = ‖(1 - R)⁻¹ * R‖ := mul_one _
      _ ≤ ‖(1 - R)⁻¹‖ * ‖R‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (1 / (1 - ‖R‖)) * ‖R‖ :=
          mul_le_mul_of_nonneg_right hinv_le (norm_nonneg R)
      _ ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one (sub_pos.mpr hR_lt)]
          linarith
  have hle1 : |((1 - R)⁻¹ *ᵥ 1) i - 1| ≤ 1 := hv ▸ habs_i.trans hnorm_v
  linarith [(abs_le.mp hle1).1]

/-- If `A` and `B` are symmetric with `A * B = 0` and `(A + B) *ᵥ x = b` with `B *ᵥ b = 0`, then
`A *ᵥ x = b`. -/
theorem mulVec_eq_of_symm_mul_zero_of_add_mulVec_eq {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hAB : A * B = 0) {b x : ι → ℝ}
    (hBb : B *ᵥ b = 0) (hx : (A + B) *ᵥ x = b) : A *ᵥ x = b := by
  have hBA : B * A = 0 := by
    rw [← hA, ← hB, ← Matrix.transpose_mul, hAB, Matrix.transpose_zero]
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
    rw [dotProduct] at hdot
    ext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_self_nonneg ((B *ᵥ x) j)).mp hdot i (Finset.mem_univ i))
  have hadd : A *ᵥ x + B *ᵥ x = b := by rwa [Matrix.add_mulVec] at hx
  simpa [hBx] using hadd

/-- Perturbation-to-completion bridge: for `h, w ≥ 2`, `η ≠ 0`, and partial Sudoku `S`, if a
perturbation `ΔA` of `A = M + η K` satisfies `‖A⁻¹ * ΔA‖ ≤ 1 / 2` and makes `A - ΔA` agree on
residual rows with `M_S + η K[S]` (padded by `0` on non-residual columns), then `S` admits a
fractional Sudoku completion. -/
theorem hasFractionalSudokuCompletion_of_shiftedNormalMatrix_perturb {h w : ℕ}
    (hh : 2 ≤ h) (hw : 2 ≤ w) {η : ℝ} (hη : η ≠ 0)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hS : IsPartialSudoku S)
    (ΔA : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ)
    (hnorm : ‖(shiftedNormalMatrix h w η)⁻¹ * ΔA‖ ≤ 1 / 2)
    (hres_res : ∀ (e : residualEdgeFinset S) (f : residualEdgeFinset S),
      (shiftedNormalMatrix h w η - ΔA) e.1 f.1 =
        residualNormalMatrix S e f + η * kernelProjSub S e f)
    (hres_non : ∀ (e : residualEdgeFinset S) (f : SudokuEdge h w),
      f ∉ residualEdgeFinset S → (shiftedNormalMatrix h w η - ΔA) e.1 f = 0) :
    HasFractionalSudokuCompletion S := by
  let A := shiftedNormalMatrix h w η
  have hA_unit : IsUnit A := isUnit_shiftedNormalMatrix hh hw hη
  have hsub_unit : IsUnit (A - ΔA) :=
    isUnit_sub_of_linfty_opNorm_inv_mul_lt_one hA_unit (lt_of_le_of_lt hnorm (by norm_num))
  let x : SudokuEdge h w → ℝ := (A - ΔA)⁻¹ *ᵥ (A *ᵥ 1)
  have hx_nonneg : ∀ e, 0 ≤ x e := sub_inv_mulVec_mulVec_ones_nonneg hA_unit hnorm
  have hx_eq : (A - ΔA) *ᵥ x = (4 * (h * w : ℝ)) • 1 := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (A - ΔA) ((Matrix.isUnit_iff_isUnit_det _).mp hsub_unit),
      Matrix.one_mulVec, shiftedNormalMatrix_mulVec_ones]
  have hn_pos : (0 : ℝ) < 4 * (h * w : ℝ) := by
    have hhw : 0 < h * w := Nat.mul_pos (by omega) (by omega)
    positivity
  have hn_ne : (4 * (h * w : ℝ)) ≠ 0 := hn_pos.ne'
  let y : residualEdgeFinset S → ℝ := fun e ↦ (4 * (h * w : ℝ))⁻¹ * x e.1
  have hy_nonneg : ∀ e, 0 ≤ y e := fun e ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (hx_nonneg e.1)
  have hy_add : (residualNormalMatrix S + η • kernelProjSub S) *ᵥ y = 1 := by
    ext e
    have hrow := congrFun hx_eq e.1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Matrix.add_apply, Matrix.smul_apply] at hrow ⊢
    have hsplit : (∑ f : SudokuEdge h w, (A - ΔA) e.1 f * x f) =
        ∑ f : residualEdgeFinset S, (A - ΔA) e.1 f.1 * x f.1 := by
      rw [Finset.sum_coe_sort (residualEdgeFinset S) (fun f ↦ (A - ΔA) e.1 f * x f)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_).symm
      rw [hres_non e f hf, zero_mul]
    rw [hsplit] at hrow
    calc ∑ f : residualEdgeFinset S,
          (residualNormalMatrix S e f + η * kernelProjSub S e f) * ((4 * (h * w : ℝ))⁻¹ * x f.1)
        = (4 * (h * w : ℝ))⁻¹ *
            ∑ f : residualEdgeFinset S, (A - ΔA) e.1 f.1 * x f.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← hres_res e f]; ring
      _ = (4 * (h * w : ℝ))⁻¹ * (4 * (h * w : ℝ)) := by rw [hrow]
      _ = 1 := inv_mul_cancel₀ hn_ne
  have hy_eq : residualNormalMatrix S *ᵥ y = 1 :=
    mulVec_eq_of_symm_mul_zero_of_add_mulVec_eq
      (transpose_residualNormalMatrix S)
      (by rw [Matrix.transpose_smul, transpose_kernelProjSub])
      (by rw [Matrix.mul_smul, residualNormalMatrix_mul_kernelProjSub, smul_zero])
      (by rw [Matrix.smul_mulVec, kernelProjSub_mulVec_ones hS, smul_zero])
      hy_add
  exact hasFractionalSudokuCompletion_of_residualNormal_sol hS hy_nonneg hy_eq

end Papers.arxiv_2310_15279
