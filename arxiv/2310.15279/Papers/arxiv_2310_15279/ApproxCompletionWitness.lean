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

public import Papers.arxiv_2310_15279.ApproxCompletion

import Papers.arxiv_2310_15279.InverseNormBounds
import Papers.arxiv_2310_15279.KernelProjFormula
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witness for Repaired Section 7 Polyomino Completion

Constructs a genuine joint non-vacuity witness for
`hasFractionalPolyominoSudokuCompletion_of_spectralStable` on 4-connected cages distinct from
`sudokuBox`, under standard Lean axioms:

- `transposedBox`, `transposedBox_ne_sudokuBox`, `isValidBoxPartition_transposedBox`,
  `isFourConnected_transposedBox`: transposed `w × h` cage partition on the `(h * w) × (h * w)`
  grid, distinct from `sudokuBox` whenever `h ≠ w`.
- `edgeCastEquiv`, `linfty_opNorm_shiftedPolyominoNormalMatrix_inv_transposedBox_lt`: exact
  operator `ℓ_∞` norm transfer `< 15 / (4 n)` for `transposedBox h w` (`h, w ≥ 2`).
- `singleCellPuzzle`, `isPartialPolyominoSudoku_singleCellPuzzle`,
  `hasPolyominoAvailability_singleCellPuzzle`: non-empty partial puzzle with `(1 - 1 / h)`
  availability for `transposedBox h w` (`1 ≤ h ≤ w`).
- `exists_nonvacuous_spectralStable_polyomino`: unconditional joint non-vacuity witness on
  `h = 40, w = 41` with valid 4-connected cages `box' = transposedBox 40 41 ≠ sudokuBox` and
  non-empty `singleCellPuzzle 40 41 _`.

## Source correspondence

- Repaired Section 7 (`\label{sec:vars}`, Proposition 7.1,
  `linear-sudoku-arxiv3.tex`, lines 1733--1739) joint non-vacuity
  witness accompanying `hasFractionalPolyominoSudokuCompletion_of_spectralStable` in
  `ApproxCompletion`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix Matrix.Norms.Operator

/-! ### Joint non-vacuity on genuine 4-connected cages (`box' ≠ sudokuBox`) -/

/-- Transposed cage partition of the `(h * w) × (h * w)` grid into `w × h` cages (as opposed to
the standard `h × w` cages of `sudokuBox`). -/
def transposedBox (h w : ℕ) (i j : Fin (h * w)) : Fin (h * w) :=
  Fin.cast (Nat.mul_comm w h)
    (sudokuBox (h := w) (w := h) (Fin.cast (Nat.mul_comm h w) i) (Fin.cast (Nat.mul_comm h w) j))

/-- Definitional expansion of `transposedBox`. -/
lemma transposedBox_def (h w : ℕ) :
    transposedBox h w = fun i j ↦ Fin.cast (Nat.mul_comm w h)
      (sudokuBox (h := w) (w := h)
        (Fin.cast (Nat.mul_comm h w) i) (Fin.cast (Nat.mul_comm h w) j)) := by rfl

/-- Coordinate index formula for `transposedBox h w i j`. -/
@[simp, grind =] lemma val_transposedBox {h w : ℕ} (i j : Fin (h * w)) :
    (transposedBox h w i j).1 = w * (i.1 / w) + j.1 / h := by
  simp only [transposedBox_def, Fin.val_cast, val_sudokuBox]

/-- Whenever `1 ≤ h`, `1 ≤ w`, and `h ≠ w`, `transposedBox h w` differs from `sudokuBox`. -/
theorem transposedBox_ne_sudokuBox {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (hne : h ≠ w) :
    transposedBox h w ≠ sudokuBox (h := h) (w := w) := by
  intro heq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · let i : Fin (h * w) := ⟨h, by nlinarith⟩; let j : Fin (h * w) := ⟨0, by nlinarith⟩
    have hv := congrArg Fin.val (congrFun (congrFun heq i) j)
    rw [val_transposedBox, val_sudokuBox] at hv; dsimp [i, j] at hv
    rw [Nat.div_eq_of_lt hlt, Nat.div_self hh, Nat.zero_div, Nat.zero_div] at hv; omega
  · let i : Fin (h * w) := ⟨w, by nlinarith⟩; let j : Fin (h * w) := ⟨0, by nlinarith⟩
    have hv := congrArg Fin.val (congrFun (congrFun heq i) j)
    rw [val_transposedBox, val_sudokuBox] at hv; dsimp [i, j] at hv
    rw [Nat.div_eq_of_lt hgt, Nat.div_self hw, Nat.zero_div, Nat.zero_div] at hv; omega

/-- Every cage of `transposedBox h w` has cardinality `h * w`. -/
theorem isValidBoxPartition_transposedBox (h w : ℕ) :
    IsValidBoxPartition (transposedBox h w) := by
  rw [isValidBoxPartition_iff]; intro ℓ
  let eFin : Fin (h * w) ≃ Fin (w * h) := finCongr (Nat.mul_comm h w)
  refine (Finset.card_bij (fun p _ ↦ (eFin p.1, eFin p.2)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ heq ↦ Prod.ext (eFin.injective (Prod.mk.inj heq).1)
      (eFin.injective (Prod.mk.inj heq).2))
    (fun q hq ↦ ⟨(eFin.symm q.1, eFin.symm q.2), ?_, by simp⟩)).trans
    ((card_boxCells (eFin ℓ)).trans (Nat.mul_comm w h))
  · rw [mem_boxCells_iff]; rw [mem_boxCells'_iff] at hp
    exact Fin.ext (by simpa [eFin, val_sudokuBox, val_transposedBox] using congrArg Fin.val hp)
  · rw [mem_boxCells'_iff]; rw [mem_boxCells_iff] at hq
    exact Fin.ext (by simpa [eFin, val_sudokuBox, val_transposedBox] using congrArg Fin.val hq)

private lemma reachable_line_transposed {n : ℕ} {C : Finset (Fin n × Fin n)}
    (f : Fin n → Fin n × Fin n)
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

/-- Every cage of `transposedBox h w` is 4-connected whenever `0 < h` and `0 < w`. -/
theorem isFourConnected_transposedBox (h w : ℕ) (hh : 0 < h) (hw : 0 < w) (ℓ : Fin (h * w)) :
    IsFourConnected (boxCells' (transposedBox h w) ℓ) := by
  let ℓ' : Fin (w * h) := Fin.cast (Nat.mul_comm h w) ℓ
  have hp_lt : (boxRowBundle (h := w) (w := h) ℓ').1 < h := (boxRowBundle (h := w) (w := h) ℓ').2
  have hq_lt : (boxColBundle (h := w) (w := h) ℓ').1 < w := (boxColBundle (h := w) (w := h) ℓ').2
  have hmem : ∀ i j : Fin (h * w), (i, j) ∈ boxCells' (transposedBox h w) ℓ ↔
      w * (boxRowBundle (h := w) (w := h) ℓ').1 ≤ i.1 ∧
      i.1 < w * (boxRowBundle (h := w) (w := h) ℓ').1 + w ∧
      h * (boxColBundle (h := w) (w := h) ℓ').1 ≤ j.1 ∧
      j.1 < h * (boxColBundle (h := w) (w := h) ℓ').1 + h := fun i j ↦ by
    have hiff := sudokuBox_eq_iff (h := w) (w := h) (i := Fin.cast (Nat.mul_comm h w) i)
      (j := Fin.cast (Nat.mul_comm h w) j) (ℓ := ℓ')
    rw [mem_boxCells'_iff]
    have hcast : transposedBox h w i j = ℓ ↔
        sudokuBox (h := w) (w := h) (Fin.cast (Nat.mul_comm h w) i)
          (Fin.cast (Nat.mul_comm h w) j) = ℓ' := by
      simp only [Fin.ext_iff, val_transposedBox, val_sudokuBox, ℓ', Fin.val_cast]
    rw [hcast, hiff, Fin.ext_iff, Fin.ext_iff]
    simp only [val_rowBundle, val_colBundle, Fin.val_cast]
    exact ⟨fun ⟨hr, hc⟩ ↦ ⟨hr ▸ Nat.mul_div_le i.1 w, hr ▸ Nat.lt_mul_div_succ i.1 hw,
        hc ▸ Nat.mul_div_le j.1 h, hc ▸ Nat.lt_mul_div_succ j.1 hh⟩,
      fun ⟨hr1, hr2, hc1, hc2⟩ ↦ ⟨Nat.div_eq_of_lt_le (by linarith) (by linarith),
        Nat.div_eq_of_lt_le (by linarith) (by linarith)⟩⟩
  let r₀ : Fin (h * w) := ⟨w * (boxRowBundle (h := w) (w := h) ℓ').1,
    Nat.mul_comm w h ▸ Nat.mul_lt_mul_of_pos_left hp_lt hw⟩
  let c₀ : Fin (h * w) :=
    ⟨h * (boxColBundle (h := w) (w := h) ℓ').1, Nat.mul_lt_mul_of_pos_left hq_lt hh⟩
  refine isFourConnected_of_reachable (r₀, c₀)
    ((hmem r₀ c₀).mpr ⟨le_rfl, by dsimp [r₀]; omega, le_rfl, by dsimp [c₀]; omega⟩)
    fun ⟨i, j⟩ hpij ↦ ?_
  rcases (hmem i j).mp hpij with ⟨hi1, hi2, hj1, hj2⟩
  have hv := reachable_line_transposed (C := boxCells' (transposedBox h w) ℓ) (·, j)
    (fun _ _ h ↦ by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp [h])
    (a := r₀) (b := i) hi1
    fun x hx1 hx2 ↦ (hmem x j).mpr ⟨hx1, by omega, hj1, hj2⟩
  have hh' := reachable_line_transposed (C := boxCells' (transposedBox h w) ℓ) (r₀, ·)
    (fun _ _ h ↦ by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp [h])
    (a := c₀) (b := j) hj1
    fun y hy1 hy2 ↦ (hmem r₀ y).mpr ⟨le_rfl, by dsimp [r₀]; omega, hy1, by omega⟩
  exact hv.symm.trans hh'.symm

/-- Canonical edge bijection `SudokuEdge h w ≃ SudokuEdge w h` casting index coordinates along
`Nat.mul_comm h w`. -/
def edgeCastEquiv (h w : ℕ) : SudokuEdge h w ≃ SudokuEdge w h where
  toFun
    | .rc i j => .rc (Fin.cast (Nat.mul_comm h w) i) (Fin.cast (Nat.mul_comm h w) j)
    | .rs i k => .rs (Fin.cast (Nat.mul_comm h w) i) (Fin.cast (Nat.mul_comm h w) k)
    | .cs j k => .cs (Fin.cast (Nat.mul_comm h w) j) (Fin.cast (Nat.mul_comm h w) k)
    | .bs ℓ k => .bs (Fin.cast (Nat.mul_comm h w) ℓ) (Fin.cast (Nat.mul_comm h w) k)
  invFun
    | .rc i j => .rc (Fin.cast (Nat.mul_comm w h) i) (Fin.cast (Nat.mul_comm w h) j)
    | .rs i k => .rs (Fin.cast (Nat.mul_comm w h) i) (Fin.cast (Nat.mul_comm w h) k)
    | .cs j k => .cs (Fin.cast (Nat.mul_comm w h) j) (Fin.cast (Nat.mul_comm w h) k)
    | .bs ℓ k => .bs (Fin.cast (Nat.mul_comm w h) ℓ) (Fin.cast (Nat.mul_comm w h) k)
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

private lemma linfty_opNorm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℝ) : ‖A.submatrix e e‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine (linfty_opNorm_le_iff _ (norm_nonneg A)).mpr fun i ↦ ?_
    calc ∑ j : α, |A.submatrix e e i j|
        = ∑ j' : β, |A (e i) j'| := Equiv.sum_comp e (fun j' ↦ |A (e i) j'|)
      _ ≤ ‖A‖ := row_sum_abs_le_linfty_opNorm A (e i)
  · refine (linfty_opNorm_le_iff _ (norm_nonneg _)).mpr fun i' ↦ ?_
    calc ∑ j' : β, |A i' j'|
        = ∑ j : α, |A (e (e.symm i')) (e j)| := by
          rw [Equiv.apply_symm_apply]; exact (Equiv.sum_comp e (fun j' ↦ |A i' j'|)).symm
      _ ≤ ‖A.submatrix e e‖ := row_sum_abs_le_linfty_opNorm (A.submatrix e e) (e.symm i')

private lemma submatrix_mul_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℝ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun k ↦ A (e i) k * B k (e j))

private lemma polyominoNormalMatrix_transposedBox_eq (h w : ℕ) :
    polyominoNormalMatrix (transposedBox h w) =
      (normalMatrix w h).submatrix (edgeCastEquiv h w) (edgeCastEquiv h w) := by
  let tEq : SudokuTile h w ≃ SudokuTile w h :=
    (finCongr (Nat.mul_comm h w)).prodCongr
      ((finCongr (Nat.mul_comm h w)).prodCongr (finCongr (Nat.mul_comm h w)))
  have hmem : ∀ (e : SudokuEdge h w) (t : SudokuTile h w),
      e ∈ polyominoTileEdges (transposedBox h w) t ↔
        edgeCastEquiv h w e ∈ tileEdges (tEq t) := fun e ⟨i, j, k⟩ ↦ by
    cases e with
    | rc i' j' => simp [edgeCastEquiv, tEq, Fin.ext_iff]
    | rs i' k' => simp [edgeCastEquiv, tEq, Fin.ext_iff]
    | cs j' k' => simp [edgeCastEquiv, tEq, Fin.ext_iff]
    | bs ℓ k' => simp [edgeCastEquiv, tEq, Fin.ext_iff, val_transposedBox, val_sudokuBox]
  ext e f
  rw [Matrix.submatrix_apply, polyominoNormalMatrix_apply, normalMatrix_apply]; congr 1
  refine Finset.card_bij (fun t _ ↦ tEq t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ tEq.injective h)
    (fun t' ht' ↦ ⟨tEq.symm t', ?_, tEq.apply_symm_apply t'⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨(hmem e t).mp ht.1, (hmem f t).mp ht.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
    exact ⟨(hmem e _).mpr (by simpa using ht'.1), (hmem f _).mpr (by simpa using ht'.2)⟩

private lemma kernelProjPolyomino_transposedBox_eq (h w : ℕ) :
    kernelProjPolyomino (transposedBox h w) =
      (kernelProj w h).submatrix (edgeCastEquiv h w) (edgeCastEquiv h w) := by
  let e := edgeCastEquiv h w
  let P := (kernelProj w h).submatrix e e
  let Q := kernelProjPolyomino (transposedBox h w)
  have hM : polyominoNormalMatrix (transposedBox h w) = (normalMatrix w h).submatrix e e :=
    polyominoNormalMatrix_transposedBox_eq h w
  have hPt : Pᵀ = P := by
    ext u v; dsimp only [P]
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      ← Matrix.transpose_apply (kernelProj w h), transpose_kernelProj]
  have hMP : polyominoNormalMatrix (transposedBox h w) * P = 0 := by
    rw [hM, show P = (kernelProj w h).submatrix e e from rfl, submatrix_mul_submatrix_equiv,
      normalMatrix_mul_kernelProj]; rfl
  have hQP : Q * P = P := by
    ext u v
    have hcol : polyominoNormalMatrix (transposedBox h w) *ᵥ (fun r ↦ P r v) = 0 := by
      ext r; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hMP r) v
    have hfix := congrFun (kernelProjPolyomino_mulVec_eq_self_iff.mpr hcol) u
    simpa [Q, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hfix
  have hPQ : P * Q = Q := by
    ext u v
    have hMQ : polyominoNormalMatrix (transposedBox h w) * Q = 0 :=
      polyominoNormalMatrix_mul_kernelProjPolyomino (transposedBox h w)
    let c : SudokuEdge w h → ℝ := fun r' ↦ Q (e.symm r') v
    have hMc : normalMatrix w h *ᵥ c = 0 := by
      ext r'
      have hrow := congrFun (congrFun hMQ (e.symm r')) v
      rw [hM, Matrix.mul_apply, Matrix.zero_apply] at hrow
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hrow]
      refine (Equiv.sum_comp e (fun g' ↦ normalMatrix w h r' g' * c g')).symm.trans ?_
      refine Finset.sum_congr rfl fun g _ ↦ by simp [c]
    have hKc := congrFun (kernelProj_mulVec_eq_self_iff.mpr hMc) (e u)
    rw [Matrix.mulVec, dotProduct] at hKc; rw [Matrix.mul_apply]
    calc ∑ g : SudokuEdge h w, P u g * Q g v
        = ∑ g : SudokuEdge h w, kernelProj w h (e u) (e g) * c (e g) :=
          Finset.sum_congr rfl fun g _ ↦ by simp [P, c]
      _ = ∑ g' : SudokuEdge w h, kernelProj w h (e u) g' * c g' :=
          Equiv.sum_comp e (fun g' ↦ kernelProj w h (e u) g' * c g')
      _ = c (e u) := hKc
      _ = Q u v := by simp [c]
  calc Q = (P * Q)ᵀᵀ := by rw [hPQ, Matrix.transpose_transpose]
    _ = (Qᵀ * Pᵀ)ᵀ := by rw [Matrix.transpose_mul]
    _ = (Q * P)ᵀ := by rw [transpose_kernelProjPolyomino, hPt]
    _ = Pᵀ := by rw [hQP]
    _ = P := hPt

/-- Exact norm transfer for `transposedBox h w`: for `h, w ≥ 2`,
`‖(M' + (2 n / 3) K_{box'})⁻¹‖ < 15 / (4 n)`. -/
theorem linfty_opNorm_shiftedPolyominoNormalMatrix_inv_transposedBox_lt {h w : ℕ}
    (hh : 2 ≤ h) (hw : 2 ≤ w) :
    ‖(shiftedPolyominoNormalMatrix (transposedBox h w) (2 * (h * w : ℝ) / 3))⁻¹‖ <
      (15 / 4) / (h * w : ℝ) := by
  let e := edgeCastEquiv h w
  let η : ℝ := 2 * (h * w : ℝ) / 3
  have hη_eq : η = 2 * (w * h : ℝ) / 3 := by dsimp [η]; ring
  have hA : shiftedPolyominoNormalMatrix (transposedBox h w) η =
      (shiftedNormalMatrix w h η).submatrix e e := by
    rw [shiftedPolyominoNormalMatrix_def, polyominoNormalMatrix_transposedBox_eq,
      kernelProjPolyomino_transposedBox_eq, shiftedNormalMatrix_def]; rfl
  have hη0 : η ≠ 0 := by
    have hhw : (0 : ℝ) < (h : ℝ) * w := by positivity
    dsimp only [η]; positivity
  have hdet : IsUnit (shiftedNormalMatrix w h η).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shiftedNormalMatrix hw hh hη0)
  have hinv_eq : (shiftedPolyominoNormalMatrix (transposedBox h w) η)⁻¹ =
      (shiftedNormalMatrix w h η)⁻¹.submatrix e e := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA, submatrix_mul_submatrix_equiv, Matrix.mul_nonsing_inv _ hdet,
      Matrix.submatrix_one_equiv]
  rw [hinv_eq, linfty_opNorm_submatrix_equiv, hη_eq]
  have hlt := linfty_opNorm_shiftedNormalMatrix_inv_lt hw hh
  have hrhs : 15 / (4 * (w * h : ℝ)) = (15 / 4) / (h * w : ℝ) := by ring
  linarith

/-- Single-cell partial puzzle placing symbol `0` in cell `(0, 0)`. -/
def singleCellPuzzle (h w : ℕ) (hn : 0 < h * w)
    (i j : Fin (h * w)) : Option (Fin (h * w)) :=
  if i.1 = 0 ∧ j.1 = 0 then some ⟨0, hn⟩ else none

/-- Definitional expansion of `singleCellPuzzle`. -/
lemma singleCellPuzzle_def (h w : ℕ) (hn : 0 < h * w) :
    singleCellPuzzle h w hn = fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then some ⟨0, hn⟩ else none := by rfl

/-- Entrywise evaluation of `singleCellPuzzle`. -/
@[grind =] lemma singleCellPuzzle_apply (h w : ℕ) (hn : 0 < h * w) (i j : Fin (h * w)) :
    singleCellPuzzle h w hn i j =
      if i.1 = 0 ∧ j.1 = 0 then some ⟨0, hn⟩ else none := by rfl

/-- `singleCellPuzzle` is a valid partial polyomino Sudoku for every cage partition `box'`. -/
theorem isPartialPolyominoSudoku_singleCellPuzzle {h w : ℕ} (hn : 0 < h * w)
    (box' : Fin (h * w) → Fin (h * w) → Fin (h * w)) :
    IsPartialPolyominoSudoku box' (singleCellPuzzle h w hn) := by
  have huniq : ∀ {i₁ j₁ i₂ j₂ s : Fin (h * w)},
      singleCellPuzzle h w hn i₁ j₁ = some s → singleCellPuzzle h w hn i₂ j₂ = some s →
        i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ s h1 h2
    rw [singleCellPuzzle_apply] at h1 h2
    by_cases hc1 : i₁.1 = 0 ∧ j₁.1 = 0 <;> by_cases hc2 : i₂.1 = 0 ∧ j₂.1 = 0 <;>
      simp_all [Fin.ext_iff]
  rw [isPartialPolyominoSudoku_iff, isPartialLatinSquare_iff]
  exact ⟨⟨fun _ _ _ _ h1 h2 ↦ (huniq h1 h2).2, fun _ _ _ _ h1 h2 ↦ (huniq h1 h2).1⟩,
    fun _ _ _ _ _ _ h1 h2 ↦ huniq h1 h2⟩

private lemma mem_polyominoResidualEdgeFinset_singleCellPuzzle {h w : ℕ} (hn : 0 < h * w)
    (e : SudokuEdge h w) :
    e ∈ polyominoResidualEdgeFinset (transposedBox h w) (singleCellPuzzle h w hn) ↔
      e ≠ .rc ⟨0, hn⟩ ⟨0, hn⟩ ∧ e ≠ .rs ⟨0, hn⟩ ⟨0, hn⟩ ∧
      e ≠ .cs ⟨0, hn⟩ ⟨0, hn⟩ ∧ e ≠ .bs ⟨0, hn⟩ ⟨0, hn⟩ := by
  have hbox0 : transposedBox h w ⟨0, hn⟩ ⟨0, hn⟩ = ⟨0, hn⟩ :=
    Fin.ext (by simp [val_transposedBox])
  rw [mem_polyominoResidualEdgeFinset_iff]
  cases e with
  | rc i j =>
    simp only [polyominoIsResidualEdge_rc, singleCellPuzzle_apply, ne_eq, SudokuEdge.rc.injEq,
      reduceCtorEq, not_false_eq_true, and_true, Fin.ext_iff]
    by_cases h : i.1 = 0 ∧ j.1 = 0 <;> simp [h]
  | rs i k =>
    simp only [polyominoIsResidualEdge_rs, singleCellPuzzle_apply, ne_eq, SudokuEdge.rs.injEq,
      reduceCtorEq, not_false_eq_true, true_and, and_true, Fin.ext_iff]
    refine ⟨fun hall ⟨hi, hk⟩ ↦
        hall ⟨0, hn⟩ (by simp [hi, show (⟨0, hn⟩ : Fin (h * w)) = k from Fin.ext hk.symm]),
      fun hne j hj ↦ ?_⟩
    by_cases hc : i.1 = 0 ∧ j.1 = 0
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hj
      exact hne ⟨hc.1, (congrArg Fin.val hj).symm⟩
    · simp [hc] at hj
  | cs j k =>
    simp only [polyominoIsResidualEdge_cs, singleCellPuzzle_apply, ne_eq, SudokuEdge.cs.injEq,
      reduceCtorEq, not_false_eq_true, true_and, and_true, Fin.ext_iff]
    refine ⟨fun hall ⟨hj, hk⟩ ↦
        hall ⟨0, hn⟩ (by simp [hj, show (⟨0, hn⟩ : Fin (h * w)) = k from Fin.ext hk.symm]),
      fun hne i hi ↦ ?_⟩
    by_cases hc : i.1 = 0 ∧ j.1 = 0
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hi
      exact hne ⟨hc.2, (congrArg Fin.val hi).symm⟩
    · simp [hc] at hi
  | bs ℓ k =>
    simp only [polyominoIsResidualEdge_bs, singleCellPuzzle_apply, ne_eq, SudokuEdge.bs.injEq,
      reduceCtorEq, not_false_eq_true, true_and, Fin.ext_iff]
    refine ⟨fun hall ⟨hℓ, hk⟩ ↦ hall (⟨0, hn⟩, ⟨0, hn⟩)
        (mem_boxCells'_iff.mpr (hbox0.trans (Fin.ext hℓ.symm)))
        (by simp [show (⟨0, hn⟩ : Fin (h * w)) = k from Fin.ext hk.symm]),
      fun hne ⟨i, j⟩ hp hij ↦ ?_⟩
    by_cases hc : i.1 = 0 ∧ j.1 = 0
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hij
      have hℓ0 : ℓ = ⟨0, hn⟩ := by
        rw [← mem_boxCells'_iff.mp hp, show i = ⟨0, hn⟩ from Fin.ext hc.1,
          show j = ⟨0, hn⟩ from Fin.ext hc.2, hbox0]
      exact hne ⟨congrArg Fin.val hℓ0, (congrArg Fin.val hij).symm⟩
    · simp [hc] at hij

private lemma card_filter_lt_fin {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun x : Fin n ↦ x.1 < m)).card = m := by
  refine Finset.card_bij (fun x hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun y _ ↦ ⟨⟨y.1, lt_of_lt_of_le y.2 hm⟩, by simp [y.2], by simp⟩) |>.trans
    (Fintype.card_fin m)

private lemma card_filter_div_eq_fin {a b : ℕ} (q : Fin a) :
    (Finset.univ.filter (fun x : Fin (a * b) ↦ x.1 / b = q.1)).card = b := by
  refine (Finset.card_bij (fun x _ ↦ Fin.cast (Nat.mul_comm a b) x)
    (fun x hx ↦ mem_rowsInBundle_iff.mpr (Fin.ext (by
      simpa [val_rowBundle] using (Finset.mem_filter.mp hx).2)))
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun y hy ↦ ⟨Fin.cast (Nat.mul_comm b a) y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [val_rowBundle] using congrArg Fin.val (mem_rowsInBundle_iff.mp hy)⟩,
      by simp⟩)).trans (card_rowsInBundle b q)

/-- Under `1 ≤ h ≤ w`, `singleCellPuzzle h w hn` satisfies `(1 - 1 / h)`-availability for
`transposedBox h w`. -/
theorem hasPolyominoAvailability_singleCellPuzzle {h w : ℕ} (hh : 1 ≤ h) (hle : h ≤ w)
    (hn : 0 < h * w) :
    HasPolyominoAvailability (transposedBox h w) (1 - 1 / (h : ℝ))
      (singleCellPuzzle h w hn) := by
  have hw : 1 ≤ w := le_trans hh hle
  have hvalid := isValidBoxPartition_transposedBox h w
  let box' := transposedBox h w
  let S := singleCellPuzzle h w hn
  let z : Fin (h * w) := ⟨0, hn⟩
  rw [hasPolyominoAvailability_iff]; intro e he
  let T := Finset.univ.filter (fun t : SudokuTile h w ↦ e ∈ polyominoTileEdges box' t)
  let A := (polyominoAvailTiles box' S).filter (fun t ↦ e ∈ polyominoTileEdges box' t)
  let U := T.filter (fun t ↦ t ∉ polyominoAvailTiles box' S)
  have hdisj : Disjoint A U :=
    Finset.disjoint_left.mpr fun _ hA hU ↦ (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hA).1
  have hunion : A ∪ U = T := by
    ext t
    simp only [A, U, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hTcard : T.card = h * w := by
    have hdiag := polyominoNormalMatrix_diag hvalid e; rw [polyominoNormalMatrix_apply] at hdiag
    exact_mod_cast (by simpa [T, and_self, Nat.cast_mul] using hdiag : (T.card : ℝ) = (h * w : ℕ))
  have hmemU : ∀ t ∈ U, e ∈ polyominoTileEdges box' t ∧
      ((t.1.1 = 0 ∧ t.2.1.1 = 0) ∨ (t.1.1 = 0 ∧ t.2.2.1 = 0) ∨
       (t.2.1.1 = 0 ∧ t.2.2.1 = 0) ∨ ((box' t.1 t.2.1).1 = 0 ∧ t.2.2.1 = 0)) := by
    intro t ht; rcases Finset.mem_filter.mp ht with ⟨htT, hnot⟩
    refine ⟨(Finset.mem_filter.mp htT).2, ?_⟩
    rw [mem_polyominoAvailTiles_iff, Finset.not_subset] at hnot
    rcases hnot with ⟨f, hft, hfnot⟩
    rw [mem_polyominoResidualEdgeFinset_singleCellPuzzle] at hfnot
    rcases mem_polyominoTileEdges_iff.mp hft with rfl | rfl | rfl | rfl
    · left; by_contra h'; exact hfnot ⟨by simp [Fin.ext_iff, h'], by simp, by simp, by simp⟩
    · right; left
      by_contra h'; exact hfnot ⟨by simp, by simp [Fin.ext_iff, h'], by simp, by simp⟩
    · right; right; left
      by_contra h'; exact hfnot ⟨by simp, by simp, by simp [Fin.ext_iff, h'], by simp⟩
    · right; right; right
      by_contra h'; exact hfnot ⟨by simp, by simp, by simp, by simp [Fin.ext_iff, h']⟩
  have hU_le : U.card ≤ w := by
    rw [mem_polyominoResidualEdgeFinset_singleCellPuzzle] at he
    cases e with
    | rc i j =>
      have hij : ¬ (i.1 = 0 ∧ j.1 = 0) := fun h ↦ he.1 (by simp [Fin.ext_iff, h.1, h.2])
      have hsub : U ⊆ {(i, j, z)} := fun ⟨i', j', k'⟩ ht ↦ by
        rcases hmemU _ ht with ⟨het, hbad⟩
        have ⟨hi', hj'⟩ : i' = i ∧ j' = j := by simpa [eq_comm] using het
        subst hi' hj'
        have hk0 : k'.1 = 0 := by rcases hbad with h | h | h | h
                                  · exact absurd h hij
                                  · exact h.2
                                  · exact h.2
                                  · exact h.2
        exact Finset.mem_singleton.mpr (Prod.ext rfl (Prod.ext rfl (Fin.ext hk0)))
      exact (Finset.card_le_card hsub).trans (by simpa using hw)
    | rs i k =>
      have hik : ¬ (i.1 = 0 ∧ k.1 = 0) := fun h ↦ he.2.1 (by simp [Fin.ext_iff, h.1, h.2])
      by_cases hk0 : k.1 = 0
      · have hi0 : i.1 ≠ 0 := fun h ↦ hik ⟨h, hk0⟩
        have hinj : Set.InjOn (fun t : SudokuTile h w ↦ t.2.1) U := by
          rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hj; dsimp only at hj; subst j₂
          have e1 : i₁ = i ∧ k₁ = k := by simpa [eq_comm] using (hmemU _ h₁).1
          have e2 : i₂ = i ∧ k₂ = k := by simpa [eq_comm] using (hmemU _ h₂).1
          rcases e1, e2 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
        have himg : U.image (fun t ↦ t.2.1) ⊆
            Finset.univ.filter (fun j : Fin (h * w) ↦ j.1 < h) := by
          intro j hj; rcases Finset.mem_image.mp hj with ⟨⟨i', j', k'⟩, ht, rfl⟩
          rcases hmemU _ ht with ⟨het, hbad⟩
          have ⟨hi', _⟩ : i' = i ∧ k' = k := by simpa [eq_comm] using het
          subst hi'; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases hbad with h | h | h | h
          · exact absurd h.1 hi0
          · exact absurd h.1 hi0
          · omega
          · have hb := h.1; rw [val_transposedBox] at hb; dsimp only at hb ⊢
            by_contra hge; push Not at hge; have := Nat.div_pos hge hh; omega
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card himg).trans
          ((card_filter_lt_fin (Nat.le_mul_of_pos_right h hw)).trans_le hle)
      · have hsub : U ⊆ {(i, z, k)} := fun ⟨i', j', k'⟩ ht ↦ by
          rcases hmemU _ ht with ⟨het, hbad⟩
          have ⟨hi', hk'⟩ : i' = i ∧ k' = k := by simpa [eq_comm] using het
          subst hi' hk'
          have hj0 : j'.1 = 0 := by rcases hbad with h | h | h | h
                                    · exact h.2
                                    · exact absurd h.2 hk0
                                    · exact absurd h.2 hk0
                                    · exact absurd h.2 hk0
          exact Finset.mem_singleton.mpr (Prod.ext rfl (Prod.ext (Fin.ext hj0) rfl))
        exact (Finset.card_le_card hsub).trans (by simpa using hw)
    | cs j k =>
      have hjk : ¬ (j.1 = 0 ∧ k.1 = 0) := fun h ↦ he.2.2.1 (by simp [Fin.ext_iff, h.1, h.2])
      by_cases hk0 : k.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h ↦ hjk ⟨h, hk0⟩
        have hinj : Set.InjOn (fun t : SudokuTile h w ↦ t.1) U := by
          rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hi; dsimp only at hi; subst i₂
          have e1 : j₁ = j ∧ k₁ = k := by simpa [eq_comm] using (hmemU _ h₁).1
          have e2 : j₂ = j ∧ k₂ = k := by simpa [eq_comm] using (hmemU _ h₂).1
          rcases e1, e2 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
        have himg : U.image (fun t ↦ t.1) ⊆
            Finset.univ.filter (fun i : Fin (h * w) ↦ i.1 < w) := by
          intro i hi; rcases Finset.mem_image.mp hi with ⟨⟨i', j', k'⟩, ht, rfl⟩
          rcases hmemU _ ht with ⟨het, hbad⟩
          have ⟨hj', _⟩ : j' = j ∧ k' = k := by simpa [eq_comm] using het
          subst hj'; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases hbad with h | h | h | h
          · exact absurd h.2 hj0
          · omega
          · exact absurd h.1 hj0
          · have hb := h.1; rw [val_transposedBox] at hb; dsimp only at hb ⊢
            by_contra hge; push Not at hge
            have h1 : 1 ≤ i'.1 / w := Nat.div_pos hge hw
            have h2 : w ≤ w * (i'.1 / w) := Nat.le_mul_of_pos_right w h1
            have h0 : w * (i'.1 / w) = 0 := Nat.eq_zero_of_add_eq_zero_right hb
            omega
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card himg).trans
          (le_of_eq (card_filter_lt_fin (Nat.le_mul_of_pos_left w hh)))
      · have hsub : U ⊆ {(z, j, k)} := fun ⟨i', j', k'⟩ ht ↦ by
          rcases hmemU _ ht with ⟨het, hbad⟩
          have ⟨hj', hk'⟩ : j' = j ∧ k' = k := by simpa [eq_comm] using het
          subst hj' hk'
          have hi0 : i'.1 = 0 := by rcases hbad with h | h | h | h
                                    · exact h.1
                                    · exact absurd h.2 hk0
                                    · exact absurd h.2 hk0
                                    · exact absurd h.2 hk0
          exact Finset.mem_singleton.mpr (Prod.ext (Fin.ext hi0) (Prod.ext rfl rfl))
        exact (Finset.card_le_card hsub).trans (by simpa using hw)
    | bs ℓ k =>
      have hℓk : ¬ (ℓ.1 = 0 ∧ k.1 = 0) := fun h ↦ he.2.2.2 (by simp [Fin.ext_iff, h.1, h.2])
      by_cases hk0 : k.1 = 0
      · have hℓ0 : ℓ.1 ≠ 0 := fun h ↦ hℓk ⟨h, hk0⟩
        by_cases hmod : ℓ.1 % w = 0
        · have hdiv_ne : ℓ.1 / w ≠ 0 := fun hd ↦ hℓ0 (by
            have hdm := Nat.div_add_mod ℓ.1 w; rw [hd, hmod] at hdm; omega)
          have hq_lt : ℓ.1 / w < h := Nat.div_lt_of_lt_mul (Nat.mul_comm h w ▸ ℓ.2)
          have hbad_j : ∀ t ∈ U, t.2.1.1 = 0 ∧ t.1.1 / w = ℓ.1 / w := fun ⟨i', j', k'⟩ ht ↦ by
            rcases hmemU _ ht with ⟨het, hbad⟩
            have ⟨hb, _⟩ : box' i' j' = ℓ ∧ k' = k := by simpa [eq_comm] using het
            have hbv : w * (i'.1 / w) + j'.1 / h = ℓ.1 := by
              simpa [box', val_transposedBox] using congrArg Fin.val hb
            have hj_lt : j'.1 / h < w := Nat.div_lt_of_lt_mul j'.2
            have hi_div : i'.1 / w = ℓ.1 / w := by
              have h1 := congrArg (· / w) hbv
              rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj_lt, add_zero] at h1; exact h1
            have hi_ne : i'.1 ≠ 0 := fun hi0 ↦ by
              rw [hi0, Nat.zero_div] at hi_div; exact hdiv_ne hi_div.symm
            rcases hbad with h | h | h | h
            · exact absurd h.1 hi_ne
            · exact absurd h.1 hi_ne
            · exact ⟨h.1, hi_div⟩
            · exact absurd (by rw [hb] at h; exact h.1) hℓ0
          have hinj : Set.InjOn (fun t : SudokuTile h w ↦ t.1) U := by
            rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hi; dsimp only at hi; subst i₂
            have e1 : box' i₁ j₁ = ℓ ∧ k₁ = k := by simpa [eq_comm] using (hmemU _ h₁).1
            have e2 : box' i₁ j₂ = ℓ ∧ k₂ = k := by simpa [eq_comm] using (hmemU _ h₂).1
            exact Prod.ext rfl (Prod.ext (Fin.ext ((hbad_j _ h₁).1.trans (hbad_j _ h₂).1.symm))
              (e1.2.trans e2.2.symm))
          have himg : U.image (fun t ↦ t.1) ⊆
              Finset.univ.filter (fun i : Fin (h * w) ↦ i.1 / w = ℓ.1 / w) := by
            intro i hi; rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbad_j t ht).2⟩
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg).trans
            (le_of_eq (card_filter_div_eq_fin (a := h) (b := w) ⟨ℓ.1 / w, hq_lt⟩))
        · have hbad_i : ∀ t ∈ U, t.1.1 = 0 ∧ t.2.1.1 / h = ℓ.1 % w := fun ⟨i', j', k'⟩ ht ↦ by
            rcases hmemU _ ht with ⟨het, hbad⟩
            have ⟨hb, _⟩ : box' i' j' = ℓ ∧ k' = k := by simpa [eq_comm] using het
            have hbv : w * (i'.1 / w) + j'.1 / h = ℓ.1 := by
              simpa [box', val_transposedBox] using congrArg Fin.val hb
            have hj_lt : j'.1 / h < w := Nat.div_lt_of_lt_mul j'.2
            have hj_div : j'.1 / h = ℓ.1 % w := by
              have h1 := congrArg (· % w) hbv
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt] at h1; exact h1
            have hj_ne : j'.1 ≠ 0 := fun hj0 ↦ by
              rw [hj0, Nat.zero_div] at hj_div; exact hmod hj_div.symm
            rcases hbad with h | h | h | h
            · exact absurd h.2 hj_ne
            · exact ⟨h.1, hj_div⟩
            · exact absurd h.1 hj_ne
            · exact absurd (by rw [hb] at h; exact h.1) hℓ0
          have hinj : Set.InjOn (fun t : SudokuTile h w ↦ t.2.1) U := by
            rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hj; dsimp only at hj; subst j₂
            have e1 : box' i₁ j₁ = ℓ ∧ k₁ = k := by simpa [eq_comm] using (hmemU _ h₁).1
            have e2 : box' i₂ j₁ = ℓ ∧ k₂ = k := by simpa [eq_comm] using (hmemU _ h₂).1
            exact Prod.ext (Fin.ext ((hbad_i _ h₁).1.trans (hbad_i _ h₂).1.symm))
              (Prod.ext rfl (e1.2.trans e2.2.symm))
          have himg : U.image (fun t ↦ t.2.1) ⊆
              Finset.univ.filter (fun j : Fin (h * w) ↦ j.1 / h = ℓ.1 % w) := by
            intro j hj; rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbad_i t ht).2⟩
          have hcard_j :
              (Finset.univ.filter (fun j : Fin (h * w) ↦ j.1 / h = ℓ.1 % w)).card = h := by
            refine (Finset.card_bij (fun j _ ↦ Fin.cast (Nat.mul_comm h w) j)
              (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h' ↦ Fin.ext (by simpa using congrArg Fin.val h'))
              (fun y hy ↦ ⟨Fin.cast (Nat.mul_comm w h) y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hy).2⟩, by simp⟩)).trans
              (card_filter_div_eq_fin (a := w) (b := h) ⟨ℓ.1 % w, Nat.mod_lt _ hw⟩)
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg).trans (hcard_j.trans_le hle)
      · have hsub : U ⊆ {(z, z, k)} := fun ⟨i', j', k'⟩ ht ↦ by
          rcases hmemU _ ht with ⟨het, hbad⟩
          have ⟨_, hk'⟩ : box' i' j' = ℓ ∧ k' = k := by simpa [eq_comm] using het
          subst hk'
          have hij0 : i'.1 = 0 ∧ j'.1 = 0 := by rcases hbad with h | h | h | h
                                                · exact h
                                                · exact absurd h.2 hk0
                                                · exact absurd h.2 hk0
                                                · exact absurd h.2 hk0
          exact Finset.mem_singleton.mpr
            (Prod.ext (Fin.ext hij0.1) (Prod.ext (Fin.ext hij0.2) rfl))
        exact (Finset.card_le_card hsub).trans (by simpa using hw)
  have hsum_real : (A.card : ℝ) + (U.card : ℝ) = (h * w : ℕ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, hTcard])
  have hU_real : (U.card : ℝ) ≤ (w : ℝ) := by exact_mod_cast hU_le
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hmul : (1 - 1 / (h : ℝ)) * (h * w : ℕ) = (h * w : ℕ) - (w : ℝ) := by
    rw [Nat.cast_mul]; field_simp [hh0]
  change (1 - 1 / (h : ℝ)) * (h * w : ℕ) ≤ (A.card : ℝ)
  linarith

private lemma abs_kCoeff_41_40_le (r : Fin 69) : |kCoeff 41 40 r| ≤ 800000 := by
  rw [kCoeff_def]; dsimp only; split <;> norm_num

private lemma linfty_opNorm_polyominoKPrime_transposedBox_40_41_le :
    ‖polyominoKPrime (transposedBox 40 41) (singleCellPuzzle 40 41 (by decide))‖ ≤ 1 / 8 := by
  let box' := transposedBox 40 41
  let S₁ := singleCellPuzzle 40 41 (by decide)
  let z : Fin (40 * 41) := ⟨0, by decide⟩
  let B : Finset (SudokuEdge 40 41) := {.rc z z, .rs z z, .cs z z, .bs z z}
  have hBcard : B.card ≤ 4 := by simp [B]
  refine (linfty_opNorm_le_iff _ (by norm_num)).mpr fun e ↦ ?_
  have hsub : ∑ f : SudokuEdge 40 41, |polyominoKPrime box' S₁ e f| =
      ∑ f ∈ B, |kernelProjPolyomino box' e f| := by
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hnot : f ∉ polyominoResidualEdgeFinset box' S₁ := by
        rw [mem_polyominoResidualEdgeFinset_singleCellPuzzle]
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> simp [z]
      simp [polyominoKPrime_apply, hnot]
    · intro f _ hf
      have hres : f ∈ polyominoResidualEdgeFinset box' S₁ := by
        rw [mem_polyominoResidualEdgeFinset_singleCellPuzzle]
        simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
      simp [polyominoKPrime_apply, hres]
  have hentry : ∀ f : SudokuEdge 40 41,
      |kernelProjPolyomino box' e f| ≤ 800000 / (12 * ((41 : ℝ) * 40) ^ 2) := fun f ↦ by
    rw [kernelProjPolyomino_transposedBox_eq, Matrix.submatrix_apply,
      kernelProj_apply (by omega) (by omega), abs_div]
    simp only [Nat.cast_ofNat]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 12 * ((41 : ℝ) * 40) ^ 2)]
    exact div_le_div_of_nonneg_right (abs_kCoeff_41_40_le _) (by positivity)
  rw [hsub]
  calc ∑ f ∈ B, |kernelProjPolyomino box' e f|
      ≤ ∑ _f ∈ B, (800000 / (12 * ((41 : ℝ) * 40) ^ 2)) :=
        Finset.sum_le_sum fun f _ ↦ hentry f
    _ = (B.card : ℝ) * (800000 / (12 * ((41 : ℝ) * 40) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (800000 / (12 * ((41 : ℝ) * 40) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hBcard) (by positivity)
    _ ≤ 1 / 8 := by norm_num

/-- Joint non-vacuity witness for `hasFractionalPolyominoSudokuCompletion_of_spectralStable`:
on `h = 40, w = 41`, the valid 4-connected cage partition `box' = transposedBox 40 41 ≠ sudokuBox`
and non-empty partial puzzle `S₁ = singleCellPuzzle 40 41 _` jointly satisfy every hypothesis of
`hasFractionalPolyominoSudokuCompletion_of_spectralStable` (with `η = 2 * 1640 / 3`, `C = 15 / 4`,
`δ = 1 / 40`) and therefore admit a fractional polyomino Sudoku completion. -/
theorem exists_nonvacuous_spectralStable_polyomino :
    ∃ (h w : ℕ)
      (box' : Fin (h * w) → Fin (h * w) → Fin (h * w))
      (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
      (η C δ : ℝ),
      0 < h * w ∧
      box' ≠ sudokuBox (h := h) (w := w) ∧
      IsValidBoxPartition box' ∧
      (∀ ℓ, IsFourConnected (boxCells' box' ℓ)) ∧
      (∃ i j, S i j ≠ none) ∧
      η ≠ 0 ∧ 0 ≤ C ∧ 0 ≤ δ ∧
      IsPartialPolyominoSudoku box' S ∧
      HasPolyominoAvailability box' (1 - δ) S ∧
      ‖(shiftedPolyominoNormalMatrix box' η)⁻¹‖ ≤ C / (h * w : ℝ) ∧
      4 * C * δ + ‖polyominoKPrime box' S‖ ≤ 1 / 2 ∧
      HasFractionalPolyominoSudokuCompletion box' S := by
  let hn : 0 < 40 * 41 := by decide
  let box' := transposedBox 40 41
  let S₁ := singleCellPuzzle 40 41 hn
  let η : ℝ := 2 * (40 * 41 : ℝ) / 3
  let C : ℝ := 15 / 4
  let δ : ℝ := 1 / 40
  have hvalid : IsValidBoxPartition box' := isValidBoxPartition_transposedBox 40 41
  have hS : IsPartialPolyominoSudoku box' S₁ := isPartialPolyominoSudoku_singleCellPuzzle hn box'
  have havail : HasPolyominoAvailability box' (1 - δ) S₁ := by
    simpa [δ] using hasPolyominoAvailability_singleCellPuzzle (h := 40) (w := 41)
      (by omega) (by omega) hn
  have hinv : ‖(shiftedPolyominoNormalMatrix box' η)⁻¹‖ ≤ C / (40 * 41 : ℝ) :=
    (linfty_opNorm_shiftedPolyominoNormalMatrix_inv_transposedBox_lt (h := 40) (w := 41)
      (by omega) (by omega)).le
  have hbound : 4 * C * δ + ‖polyominoKPrime box' S₁‖ ≤ 1 / 2 := by
    have hk := linfty_opNorm_polyominoKPrime_transposedBox_40_41_le
    dsimp only [C, δ, box', S₁]; linarith
  have hcomp : HasFractionalPolyominoSudokuCompletion box' S₁ :=
    hasFractionalPolyominoSudokuCompletion_of_spectralStable hn hvalid
      (by dsimp [η]; norm_num) (by dsimp [C]; norm_num) (by dsimp [δ]; norm_num)
      hS havail hinv hbound
  exact ⟨40, 41, box', S₁, η, C, δ, hn,
    transposedBox_ne_sudokuBox (by omega) (by omega) (by omega),
    hvalid, isFourConnected_transposedBox 40 41 (by omega) (by omega),
    ⟨⟨0, hn⟩, ⟨0, hn⟩, by simp [S₁, singleCellPuzzle_apply]⟩,
    by dsimp [η]; norm_num, by dsimp [C]; norm_num, by dsimp [δ]; norm_num,
    hS, havail, hinv, hbound, hcomp⟩

end Papers.arxiv_2310_15279
