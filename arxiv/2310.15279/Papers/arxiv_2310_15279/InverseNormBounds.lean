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

public import Papers.arxiv_2310_15279.KernelProjFormula
public import Papers.arxiv_2310_15279.SpectralEigenvalues
public import Mathlib.Analysis.Matrix.Normed

import Papers.arxiv_2310_15279.InverseFormula
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator `ℓ_∞` Norm Bounds for `A⁻¹` and `K` (Section 4.3)

Formalizes the exact operator `ℓ_∞` norm calculations and upper bounds of Section 4.3 of Dukes
and Nimegeers (`arXiv:2310.15279v3`), under standard Lean
axioms:

- `normPiece1`, `normPiece2`, `normPiece3`: piecewise linear functions `f₁, f₂, f₃` of `x = n / η`,
  with global minimax `15 / 4` attained at `x = 3 / 2` (`η = 2 n / 3`).
- `linfty_opNorm_le_iff`, `row_sum_abs_le_linfty_opNorm`, `linfty_opNorm_eq_of_forall_le_of_exists`,
  `sum_abs_relMat_row`, `linfty_opNorm_relMat_eq`: reusable `ℓ_∞` row-sum API for real matrices
  and coherent-configuration matrices.
- `linfty_opNorm_shiftedNormalMatrix_inv_eq`, `linfty_opNorm_shiftedNormalMatrix_inv_lt` (Lemma
  4.2): exact `‖(M + (2n / 3) K)⁻¹‖` and strict bound `< 15 / (4 n)`.
- `linfty_opNorm_kernelProj_eq`, `linfty_opNorm_kernelProj_le`, `linfty_opNorm_kernelProj_lt`
  (Lemma 4.3): exact `‖K‖` and explicit upper bounds.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix Matrix.Norms.Operator

/-! ### Piecewise-linear norm functions `f₁, f₂, f₃` (Section 4.3, Figure 7) -/

/-- Piecewise-linear norm factor `f₁(x)` for the `rc` section of `(M + (n / x) K)⁻¹`. -/
noncomputable def normPiece1 (x : ℝ) : ℝ :=
  3 * |x / 2 - 3 / 4| + 4 * |x / 6 - 5 / 36| + 2 * |x / 12 - 7 / 144| +
    2 * |x / 12 - 13 / 144| + 2 * |x / 3 - 11 / 18| + 3 * |x / 2 - 1 / 4| + 1

lemma normPiece1_def (x : ℝ) :
    normPiece1 x = 3 * |x / 2 - 3 / 4| + 4 * |x / 6 - 5 / 36| + 2 * |x / 12 - 7 / 144| +
      2 * |x / 12 - 13 / 144| + 2 * |x / 3 - 11 / 18| + 3 * |x / 2 - 1 / 4| + 1 := by rfl

/-- Piecewise-linear norm factor `f₂(x)` for the `rs` and `cs` sections of
`(M + (n / x) K)⁻¹`. -/
noncomputable def normPiece2 (x : ℝ) : ℝ :=
  2 * |x / 2 - 3 / 4| + 4 * |x / 6 - 5 / 36| + 2 * |x / 12 - 7 / 144| +
    2 * |x / 12 - 13 / 144| + |x / 3 - 11 / 18| + |x / 3 - 1 / 9| + 2 * |x / 2 - 1 / 4| + 1

lemma normPiece2_def (x : ℝ) :
    normPiece2 x = 2 * |x / 2 - 3 / 4| + 4 * |x / 6 - 5 / 36| + 2 * |x / 12 - 7 / 144| +
      2 * |x / 12 - 13 / 144| + |x / 3 - 11 / 18| + |x / 3 - 1 / 9| +
      2 * |x / 2 - 1 / 4| + 1 := by rfl

/-- Piecewise-linear norm factor `f₃(x)` for the `bs` section of `(M + (n / x) K)⁻¹`. -/
noncomputable def normPiece3 (x : ℝ) : ℝ :=
  3 * |x / 2 - 3 / 4| + |x / 4 - 25 / 48| + 6 * |x / 6 - 5 / 36| +
    3 * |x / 12 - 13 / 144| + 3 * |x / 3 - 11 / 18| + 3 * |x / 2 - 1 / 4| + 1

lemma normPiece3_def (x : ℝ) :
    normPiece3 x = 3 * |x / 2 - 3 / 4| + |x / 4 - 25 / 48| + 6 * |x / 6 - 5 / 36| +
      3 * |x / 12 - 13 / 144| + 3 * |x / 3 - 11 / 18| + 3 * |x / 2 - 1 / 4| + 1 := by rfl

/-- Evaluation of `normPiece1` at `x = 3 / 2`, equal to `61 / 18`. -/
theorem normPiece1_three_halves : normPiece1 (3 / 2) = 61 / 18 := by
  rw [normPiece1_def]; norm_num

/-- Evaluation of `normPiece2` at `x = 3 / 2`, equal to `19 / 6`. -/
theorem normPiece2_three_halves : normPiece2 (3 / 2) = 19 / 6 := by
  rw [normPiece2_def]; norm_num

/-- Evaluation of `normPiece3` at `x = 3 / 2`, equal to `15 / 4`. -/
theorem normPiece3_three_halves : normPiece3 (3 / 2) = 15 / 4 := by
  rw [normPiece3_def]; norm_num

/-- Global lower bound `15 / 4 ≤ normPiece3 x` for all `x : ℝ`. -/
theorem normPiece3_ge (x : ℝ) : 15 / 4 ≤ normPiece3 x := by
  rw [normPiece3_def]
  have h1 : 3 / 4 - x / 2 ≤ |x / 2 - 3 / 4| := by rw [abs_sub_comm]; exact le_abs_self _
  have h2 : 25 / 48 - x / 4 ≤ |x / 4 - 25 / 48| := by rw [abs_sub_comm]; exact le_abs_self _
  have h3 : x / 6 - 5 / 36 ≤ |x / 6 - 5 / 36| := le_abs_self _
  have h4 : x / 12 - 13 / 144 ≤ |x / 12 - 13 / 144| := le_abs_self _
  have h5 : 11 / 18 - x / 3 ≤ |x / 3 - 11 / 18| := by rw [abs_sub_comm]; exact le_abs_self _
  have h6 : x / 2 - 1 / 4 ≤ |x / 2 - 1 / 4| := le_abs_self _
  linarith

/-- At `x = 3 / 2`, `max (normPiece1 x) (max (normPiece2 x) (normPiece3 x))` equals `15 / 4`. -/
theorem max_normPiece_three_halves :
    max (normPiece1 (3 / 2)) (max (normPiece2 (3 / 2)) (normPiece3 (3 / 2))) = 15 / 4 := by
  rw [normPiece1_three_halves, normPiece2_three_halves, normPiece3_three_halves]; norm_num

/-- Global minimax lower bound `15 / 4 ≤ max f₁ (max f₂ f₃)` for all `x : ℝ`. -/
theorem max_normPiece_ge (x : ℝ) :
    15 / 4 ≤ max (normPiece1 x) (max (normPiece2 x) (normPiece3 x)) :=
  (normPiece3_ge x).trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### Reusable `ℓ_∞` matrix operator-norm row-sum API -/

/-- A real matrix `A` has `‖A‖ ≤ b` (for `b ≥ 0`) if and only if every absolute row sum is at
most `b`. -/
theorem linfty_opNorm_le_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    {b : ℝ} (hb : 0 ≤ b) : ‖A‖ ≤ b ↔ ∀ i, ∑ j, |A i j| ≤ b := by
  rw [Matrix.linfty_opNorm_def]
  let bNN : NNReal := ⟨b, hb⟩
  have hsup : ((Finset.univ.sup fun i ↦ ∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ b ↔
      ∀ i, ∑ j, |A i j| ≤ b := by
    rw [show (b : ℝ) = (bNN : ℝ) from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
    refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
    · have hi : ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ (bNN : ℝ) :=
        NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
      simpa [bNN, NNReal.coe_sum, Real.norm_eq_abs] using hi
    · rw [← NNReal.coe_le_coe]
      simpa [bNN, NNReal.coe_sum, Real.norm_eq_abs] using h i
  exact hsup

/-- Every absolute row sum of a real matrix `A` is bounded by `‖A‖`. -/
theorem row_sum_abs_le_linfty_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (i : ι) : ∑ j, |A i j| ≤ ‖A‖ :=
  (linfty_opNorm_le_iff A (norm_nonneg A)).mp (le_refl ‖A‖) i

/-- Exact `‖A‖ = b` when every row sum of `|A|` is `≤ b` and some row attains `b`. -/
theorem linfty_opNorm_eq_of_forall_le_of_exists {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {b : ℝ} (hb : 0 ≤ b) (hle : ∀ i, ∑ j, |A i j| ≤ b)
    (hex : ∃ i, ∑ j, |A i j| = b) : ‖A‖ = b := by
  refine le_antisymm ((linfty_opNorm_le_iff A hb).mpr hle) ?_
  obtain ⟨i, hi⟩ := hex
  exact hi ▸ row_sum_abs_le_linfty_opNorm A i

/-- Section-indexed absolute row sum of `relMat c` at edge source class `t : Fin 4`. -/
noncomputable def rowSumRelAbs (h w : ℕ) (c : Fin 69 → ℝ) (t : Fin 4) : ℝ :=
  ∑ r : Fin 69, if edgeRelSourceType r = t then (edgeRelDegree h w r : ℝ) * |c r| else 0

lemma rowSumRelAbs_def (h w : ℕ) (c : Fin 69 → ℝ) (t : Fin 4) :
    rowSumRelAbs h w c t =
      ∑ r : Fin 69, if edgeRelSourceType r = t then (edgeRelDegree h w r : ℝ) * |c r| else 0 :=
  by rfl

lemma rowSumRelAbs_nonneg (h w : ℕ) (c : Fin 69 → ℝ) (t : Fin 4) :
    0 ≤ rowSumRelAbs h w c t :=
  Finset.sum_nonneg fun r _ ↦ by split_ifs <;> positivity

/-- Every row `e` of `|relMat c|` has sum `rowSumRelAbs h w c e.edgeType`. -/
theorem sum_abs_relMat_row {h w : ℕ} (c : Fin 69 → ℝ) (e : SudokuEdge h w) :
    ∑ f : SudokuEdge h w, |relMat (h := h) (w := w) c e f| = rowSumRelAbs h w c e.edgeType := by
  have hfib : (∑ f : SudokuEdge h w, |relMat (h := h) (w := w) c e f|) =
      ∑ r : Fin 69, ∑ _f ∈ (Finset.univ : Finset (SudokuEdge h w)).filter
        (fun f ↦ edgeRelIdx e f = r), |c r| := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Fin 69)))
      (g := fun f ↦ edgeRelIdx e f) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun f hf ↦ ?_
    rw [relMat_apply, (Finset.mem_filter.mp hf).2]
  rw [hfib, rowSumRelAbs_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_const, card_edgeRel_row_eq, nsmul_eq_mul]
  by_cases hst : e.edgeType = edgeRelSourceType r
  · simp only [eq_true hst, eq_true hst.symm, ↓reduceIte]
  · simp only [hst, show ¬ edgeRelSourceType r = e.edgeType from fun h ↦ hst h.symm,
      ↓reduceIte, Nat.cast_zero, zero_mul]

/-- Exact `ℓ_∞` operator norm of any coherent-configuration matrix `relMat c` (`h, w ≥ 1`). -/
theorem linfty_opNorm_relMat_eq {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (c : Fin 69 → ℝ) :
    ‖relMat (h := h) (w := w) c‖ =
      max (rowSumRelAbs h w c 0)
        (max (rowSumRelAbs h w c 1) (max (rowSumRelAbs h w c 2) (rowSumRelAbs h w c 3))) := by
  have hn : 0 < h * w := Nat.mul_pos hh hw
  let z : Fin (h * w) := ⟨0, hn⟩
  set M0 := rowSumRelAbs h w c 0
  set M1 := rowSumRelAbs h w c 1
  set M2 := rowSumRelAbs h w c 2
  set M3 := rowSumRelAbs h w c 3
  set M := max M0 (max M1 (max M2 M3))
  have hM0 : 0 ≤ M := le_trans (rowSumRelAbs_nonneg h w c 0) (le_max_left _ _)
  refine linfty_opNorm_eq_of_forall_le_of_exists (relMat c) hM0 (fun e ↦ ?_) ?_
  · rw [sum_abs_relMat_row]
    cases he : e.edgeType using Fin.cases with
    | zero => exact le_max_left _ _
    | succ k => cases k using Fin.cases with
      | zero => exact le_trans (le_max_left _ _) (le_max_right _ _)
      | succ k => cases k using Fin.cases with
        | zero => exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        | succ k =>
          have hk : k = 0 := Fin.ext (by omega)
          subst hk
          exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · rcases le_total M0 (max M1 (max M2 M3)) with h0 | h0
    · rcases le_total M1 (max M2 M3) with h1 | h1
      · rcases le_total M2 M3 with h2 | h2
        · refine ⟨.bs z z, ?_⟩
          rw [sum_abs_relMat_row]
          have : (.bs z z : SudokuEdge h w).edgeType = 3 := rfl
          rw [this]; dsimp [M]; rw [max_eq_right h0, max_eq_right h1, max_eq_right h2]
        · refine ⟨.cs z z, ?_⟩
          rw [sum_abs_relMat_row]
          have : (.cs z z : SudokuEdge h w).edgeType = 2 := rfl
          rw [this]; dsimp [M]; rw [max_eq_right h0, max_eq_right h1, max_eq_left h2]
      · refine ⟨.rs z z, ?_⟩
        rw [sum_abs_relMat_row]
        have : (.rs z z : SudokuEdge h w).edgeType = 1 := rfl
        rw [this]; dsimp [M]; rw [max_eq_right h0, max_eq_left h1]
    · refine ⟨.rc z z, ?_⟩
      rw [sum_abs_relMat_row]
      have : (.rc z z : SudokuEdge h w).edgeType = 0 := rfl
      rw [this]; dsimp [M]; rw [max_eq_left h0]

/-! ### Exact degree, coefficient, and absolute-value lookups for `h, w ≥ 2` -/

/-- Splitting any sum over `Fin 69` into explicit `⟨k, _⟩` terms. -/
theorem fin69_sum_eq (f : Fin 69 → ℝ) :
    ∑ r : Fin 69, f r =
      (f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
       f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
       f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
       f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
       f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩ +
       f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ + f ⟨23, by decide⟩) +
      (f ⟨24, by decide⟩ + f ⟨25, by decide⟩ + f ⟨26, by decide⟩ + f ⟨27, by decide⟩ +
       f ⟨28, by decide⟩ + f ⟨29, by decide⟩ + f ⟨30, by decide⟩ + f ⟨31, by decide⟩ +
       f ⟨32, by decide⟩ + f ⟨33, by decide⟩ + f ⟨34, by decide⟩ + f ⟨35, by decide⟩ +
       f ⟨36, by decide⟩ + f ⟨37, by decide⟩ + f ⟨38, by decide⟩ + f ⟨39, by decide⟩ +
       f ⟨40, by decide⟩ + f ⟨41, by decide⟩ + f ⟨42, by decide⟩ + f ⟨43, by decide⟩ +
       f ⟨44, by decide⟩ + f ⟨45, by decide⟩ + f ⟨46, by decide⟩) +
      (f ⟨47, by decide⟩ + f ⟨48, by decide⟩ + f ⟨49, by decide⟩ + f ⟨50, by decide⟩ +
       f ⟨51, by decide⟩ + f ⟨52, by decide⟩ + f ⟨53, by decide⟩ + f ⟨54, by decide⟩ +
       f ⟨55, by decide⟩ + f ⟨56, by decide⟩ + f ⟨57, by decide⟩ + f ⟨58, by decide⟩ +
       f ⟨59, by decide⟩ + f ⟨60, by decide⟩ + f ⟨61, by decide⟩ + f ⟨62, by decide⟩ +
       f ⟨63, by decide⟩ + f ⟨64, by decide⟩ + f ⟨65, by decide⟩ + f ⟨66, by decide⟩ +
       f ⟨67, by decide⟩ + f ⟨68, by decide⟩) := by
  rw [show (∑ r : Fin 69, f r) =
      ∑ i : Fin 69, (fun k : ℕ ↦ f ⟨k % 69, Nat.mod_lt k (by decide)⟩) i.1 from
      Finset.sum_congr rfl fun i _ ↦ congrArg f (Fin.ext (Nat.mod_eq_of_lt i.2).symm),
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f ⟨k % 69, Nat.mod_lt k (by decide)⟩) 69]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num only
  ring

private lemma edgeRelDegree_nat_each (h w : ℕ) :
    (∀ hp : 0 < 69, edgeRelDegree h w ⟨0, hp⟩ = 1) ∧
    (∀ hp : 1 < 69, edgeRelDegree h w ⟨1, hp⟩ = w - 1) ∧
    (∀ hp : 2 < 69, edgeRelDegree h w ⟨2, hp⟩ = (h - 1) * w) ∧
    (∀ hp : 3 < 69, edgeRelDegree h w ⟨3, hp⟩ = h - 1) ∧
    (∀ hp : 4 < 69, edgeRelDegree h w ⟨4, hp⟩ = (h - 1) * (w - 1)) ∧
    (∀ hp : 5 < 69, edgeRelDegree h w ⟨5, hp⟩ = (h - 1) ^ 2 * w) ∧
    (∀ hp : 6 < 69, edgeRelDegree h w ⟨6, hp⟩ = h * (w - 1)) ∧
    (∀ hp : 7 < 69, edgeRelDegree h w ⟨7, hp⟩ = h * (w - 1) ^ 2) ∧
    (∀ hp : 8 < 69, edgeRelDegree h w ⟨8, hp⟩ = (h * w) * (h - 1) * (w - 1)) ∧
    (∀ hp : 9 < 69, edgeRelDegree h w ⟨9, hp⟩ = h * w) ∧
    (∀ hp : 10 < 69, edgeRelDegree h w ⟨10, hp⟩ = (h * w) * (h - 1)) ∧
    (∀ hp : 11 < 69, edgeRelDegree h w ⟨11, hp⟩ = (h * w) * h * (w - 1)) ∧
    (∀ hp : 12 < 69, edgeRelDegree h w ⟨12, hp⟩ = h * w) ∧
    (∀ hp : 13 < 69, edgeRelDegree h w ⟨13, hp⟩ = (h * w) * (h - 1)) ∧
    (∀ hp : 14 < 69, edgeRelDegree h w ⟨14, hp⟩ = (h * w) * h * (w - 1)) ∧
    (∀ hp : 15 < 69, edgeRelDegree h w ⟨15, hp⟩ = 1) ∧
    (∀ hp : 16 < 69, edgeRelDegree h w ⟨16, hp⟩ = h * w - 1) ∧
    (∀ hp : 17 < 69, edgeRelDegree h w ⟨17, hp⟩ = h - 1) ∧
    (∀ hp : 18 < 69, edgeRelDegree h w ⟨18, hp⟩ = (h * w - 1) * (h - 1)) ∧
    (∀ hp : 19 < 69, edgeRelDegree h w ⟨19, hp⟩ = h * (w - 1)) ∧
    (∀ hp : 20 < 69, edgeRelDegree h w ⟨20, hp⟩ = (h * w - 1) * h * (w - 1)) ∧
    (∀ hp : 21 < 69, edgeRelDegree h w ⟨21, hp⟩ = h * w) ∧
    (∀ hp : 22 < 69, edgeRelDegree h w ⟨22, hp⟩ = (h * w) * (w - 1)) ∧
    (∀ hp : 23 < 69, edgeRelDegree h w ⟨23, hp⟩ = (h * w) * (h - 1) * w) ∧
    (∀ hp : 24 < 69, edgeRelDegree h w ⟨24, hp⟩ = h * w) ∧
    (∀ hp : 25 < 69, edgeRelDegree h w ⟨25, hp⟩ = (h * w) * (w - 1)) ∧
    (∀ hp : 26 < 69, edgeRelDegree h w ⟨26, hp⟩ = (h * w) * (h - 1) * w) ∧
    (∀ hp : 27 < 69, edgeRelDegree h w ⟨27, hp⟩ = h * w) ∧
    (∀ hp : 28 < 69, edgeRelDegree h w ⟨28, hp⟩ = (h * w) * (h * w - 1)) ∧
    (∀ hp : 29 < 69, edgeRelDegree h w ⟨29, hp⟩ = h * w) ∧
    (∀ hp : 30 < 69, edgeRelDegree h w ⟨30, hp⟩ = (h * w) * (h * w - 1)) ∧
    (∀ hp : 31 < 69, edgeRelDegree h w ⟨31, hp⟩ = 1) ∧
    (∀ hp : 32 < 69, edgeRelDegree h w ⟨32, hp⟩ = h * w - 1) ∧
    (∀ hp : 33 < 69, edgeRelDegree h w ⟨33, hp⟩ = w - 1) ∧
    (∀ hp : 34 < 69, edgeRelDegree h w ⟨34, hp⟩ = (h * w - 1) * (w - 1)) ∧
    (∀ hp : 35 < 69, edgeRelDegree h w ⟨35, hp⟩ = (h - 1) * w) ∧
    (∀ hp : 36 < 69, edgeRelDegree h w ⟨36, hp⟩ = (h * w - 1) * (h - 1) * w) ∧
    (∀ hp : 37 < 69, edgeRelDegree h w ⟨37, hp⟩ = h * w) ∧
    (∀ hp : 38 < 69, edgeRelDegree h w ⟨38, hp⟩ = (h * w) * (h - 1)) ∧
    (∀ hp : 39 < 69, edgeRelDegree h w ⟨39, hp⟩ = (h * w) * (w - 1)) ∧
    (∀ hp : 40 < 69, edgeRelDegree h w ⟨40, hp⟩ = (h * w) * (h - 1) * (w - 1)) ∧
    (∀ hp : 41 < 69, edgeRelDegree h w ⟨41, hp⟩ = h * w) ∧
    (∀ hp : 42 < 69, edgeRelDegree h w ⟨42, hp⟩ = (h * w) * (h - 1)) ∧
    (∀ hp : 43 < 69, edgeRelDegree h w ⟨43, hp⟩ = (h * w) * (w - 1)) ∧
    (∀ hp : 44 < 69, edgeRelDegree h w ⟨44, hp⟩ = (h * w) * (h - 1) * (w - 1)) ∧
    (∀ hp : 45 < 69, edgeRelDegree h w ⟨45, hp⟩ = h) ∧
    (∀ hp : 46 < 69, edgeRelDegree h w ⟨46, hp⟩ = (h * w - 1) * h) ∧
    (∀ hp : 47 < 69, edgeRelDegree h w ⟨47, hp⟩ = h * (w - 1)) ∧
    (∀ hp : 48 < 69, edgeRelDegree h w ⟨48, hp⟩ = (h * w - 1) * h * (w - 1)) ∧
    (∀ hp : 49 < 69, edgeRelDegree h w ⟨49, hp⟩ = h) ∧
    (∀ hp : 50 < 69, edgeRelDegree h w ⟨50, hp⟩ = (h * w - 1) * h) ∧
    (∀ hp : 51 < 69, edgeRelDegree h w ⟨51, hp⟩ = h * (w - 1)) ∧
    (∀ hp : 52 < 69, edgeRelDegree h w ⟨52, hp⟩ = (h * w - 1) * h * (w - 1)) ∧
    (∀ hp : 53 < 69, edgeRelDegree h w ⟨53, hp⟩ = w) ∧
    (∀ hp : 54 < 69, edgeRelDegree h w ⟨54, hp⟩ = (h * w - 1) * w) ∧
    (∀ hp : 55 < 69, edgeRelDegree h w ⟨55, hp⟩ = (h - 1) * w) ∧
    (∀ hp : 56 < 69, edgeRelDegree h w ⟨56, hp⟩ = (h * w - 1) * (h - 1) * w) ∧
    (∀ hp : 57 < 69, edgeRelDegree h w ⟨57, hp⟩ = w) ∧
    (∀ hp : 58 < 69, edgeRelDegree h w ⟨58, hp⟩ = (h * w - 1) * w) ∧
    (∀ hp : 59 < 69, edgeRelDegree h w ⟨59, hp⟩ = (h - 1) * w) ∧
    (∀ hp : 60 < 69, edgeRelDegree h w ⟨60, hp⟩ = (h * w - 1) * (h - 1) * w) ∧
    (∀ hp : 61 < 69, edgeRelDegree h w ⟨61, hp⟩ = 1) ∧
    (∀ hp : 62 < 69, edgeRelDegree h w ⟨62, hp⟩ = h * w - 1) ∧
    (∀ hp : 63 < 69, edgeRelDegree h w ⟨63, hp⟩ = h - 1) ∧
    (∀ hp : 64 < 69, edgeRelDegree h w ⟨64, hp⟩ = (h * w - 1) * (h - 1)) ∧
    (∀ hp : 65 < 69, edgeRelDegree h w ⟨65, hp⟩ = w - 1) ∧
    (∀ hp : 66 < 69, edgeRelDegree h w ⟨66, hp⟩ = (h * w - 1) * (w - 1)) ∧
    (∀ hp : 67 < 69, edgeRelDegree h w ⟨67, hp⟩ = (h - 1) * (w - 1)) ∧
    (∀ hp : 68 < 69, edgeRelDegree h w ⟨68, hp⟩ = (h * w - 1) * (h - 1) * (w - 1)) := by
  repeat' apply And.intro
  all_goals (intro _; rfl)

/-- Cast of `edgeRelDegree h w ⟨k, hp⟩` for `h, w ≥ 1` on all `69` relations. -/
theorem edgeRelDegree_cast_each {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    (∀ hp : 0 < 69, (edgeRelDegree h w ⟨0, hp⟩ : ℝ) = 1) ∧
    (∀ hp : 1 < 69, (edgeRelDegree h w ⟨1, hp⟩ : ℝ) = (w : ℝ) - 1) ∧
    (∀ hp : 2 < 69, (edgeRelDegree h w ⟨2, hp⟩ : ℝ) = ((h : ℝ) - 1) * w) ∧
    (∀ hp : 3 < 69, (edgeRelDegree h w ⟨3, hp⟩ : ℝ) = (h : ℝ) - 1) ∧
    (∀ hp : 4 < 69, (edgeRelDegree h w ⟨4, hp⟩ : ℝ) = ((h : ℝ) - 1) * ((w : ℝ) - 1)) ∧
    (∀ hp : 5 < 69, (edgeRelDegree h w ⟨5, hp⟩ : ℝ) = ((h : ℝ) - 1) ^ 2 * w) ∧
    (∀ hp : 6 < 69, (edgeRelDegree h w ⟨6, hp⟩ : ℝ) = (h : ℝ) * ((w : ℝ) - 1)) ∧
    (∀ hp : 7 < 69, (edgeRelDegree h w ⟨7, hp⟩ : ℝ) = (h : ℝ) * ((w : ℝ) - 1) ^ 2) ∧
    (∀ hp : 8 < 69, (edgeRelDegree h w ⟨8, hp⟩ : ℝ) =
      ((h : ℝ) * w) * ((h : ℝ) - 1) * ((w : ℝ) - 1)) ∧
    (∀ hp : 9 < 69, (edgeRelDegree h w ⟨9, hp⟩ : ℝ) = (h : ℝ) * w) ∧
    (∀ hp : 10 < 69, (edgeRelDegree h w ⟨10, hp⟩ : ℝ) = ((h : ℝ) * w) * ((h : ℝ) - 1)) ∧
    (∀ hp : 11 < 69, (edgeRelDegree h w ⟨11, hp⟩ : ℝ) = ((h : ℝ) * w) * h * ((w : ℝ) - 1)) ∧
    (∀ hp : 12 < 69, (edgeRelDegree h w ⟨12, hp⟩ : ℝ) = (h : ℝ) * w) ∧
    (∀ hp : 13 < 69, (edgeRelDegree h w ⟨13, hp⟩ : ℝ) = ((h : ℝ) * w) * ((h : ℝ) - 1)) ∧
    (∀ hp : 14 < 69, (edgeRelDegree h w ⟨14, hp⟩ : ℝ) = ((h : ℝ) * w) * h * ((w : ℝ) - 1)) ∧
    (∀ hp : 15 < 69, (edgeRelDegree h w ⟨15, hp⟩ : ℝ) = 1) ∧
    (∀ hp : 16 < 69, (edgeRelDegree h w ⟨16, hp⟩ : ℝ) = (h : ℝ) * w - 1) ∧
    (∀ hp : 17 < 69, (edgeRelDegree h w ⟨17, hp⟩ : ℝ) = (h : ℝ) - 1) ∧
    (∀ hp : 18 < 69, (edgeRelDegree h w ⟨18, hp⟩ : ℝ) = ((h : ℝ) * w - 1) * ((h : ℝ) - 1)) ∧
    (∀ hp : 19 < 69, (edgeRelDegree h w ⟨19, hp⟩ : ℝ) = (h : ℝ) * ((w : ℝ) - 1)) ∧
    (∀ hp : 20 < 69, (edgeRelDegree h w ⟨20, hp⟩ : ℝ) =
      ((h : ℝ) * w - 1) * h * ((w : ℝ) - 1)) ∧
    (∀ hp : 21 < 69, (edgeRelDegree h w ⟨21, hp⟩ : ℝ) = (h : ℝ) * w) ∧
    (∀ hp : 22 < 69, (edgeRelDegree h w ⟨22, hp⟩ : ℝ) = ((h : ℝ) * w) * ((w : ℝ) - 1)) ∧
    (∀ hp : 23 < 69, (edgeRelDegree h w ⟨23, hp⟩ : ℝ) = ((h : ℝ) * w) * ((h : ℝ) - 1) * w) ∧
    (∀ hp : 24 < 69, (edgeRelDegree h w ⟨24, hp⟩ : ℝ) = (h : ℝ) * w) ∧
    (∀ hp : 25 < 69, (edgeRelDegree h w ⟨25, hp⟩ : ℝ) = ((h : ℝ) * w) * ((w : ℝ) - 1)) ∧
    (∀ hp : 26 < 69, (edgeRelDegree h w ⟨26, hp⟩ : ℝ) = ((h : ℝ) * w) * ((h : ℝ) - 1) * w) ∧
    (∀ hp : 27 < 69, (edgeRelDegree h w ⟨27, hp⟩ : ℝ) = (h : ℝ) * w) ∧
    (∀ hp : 28 < 69, (edgeRelDegree h w ⟨28, hp⟩ : ℝ) = ((h : ℝ) * w) * ((h : ℝ) * w - 1)) ∧
    (∀ hp : 29 < 69, (edgeRelDegree h w ⟨29, hp⟩ : ℝ) = (h : ℝ) * w) ∧
    (∀ hp : 30 < 69, (edgeRelDegree h w ⟨30, hp⟩ : ℝ) = ((h : ℝ) * w) * ((h : ℝ) * w - 1)) ∧
    (∀ hp : 31 < 69, (edgeRelDegree h w ⟨31, hp⟩ : ℝ) = 1) ∧
    (∀ hp : 32 < 69, (edgeRelDegree h w ⟨32, hp⟩ : ℝ) = (h : ℝ) * w - 1) ∧
    (∀ hp : 33 < 69, (edgeRelDegree h w ⟨33, hp⟩ : ℝ) = (w : ℝ) - 1) ∧
    (∀ hp : 34 < 69, (edgeRelDegree h w ⟨34, hp⟩ : ℝ) = ((h : ℝ) * w - 1) * ((w : ℝ) - 1)) ∧
    (∀ hp : 35 < 69, (edgeRelDegree h w ⟨35, hp⟩ : ℝ) = ((h : ℝ) - 1) * w) ∧
    (∀ hp : 36 < 69, (edgeRelDegree h w ⟨36, hp⟩ : ℝ) =
      ((h : ℝ) * w - 1) * ((h : ℝ) - 1) * w) ∧
    (∀ hp : 37 < 69, (edgeRelDegree h w ⟨37, hp⟩ : ℝ) = (h : ℝ) * w) ∧
    (∀ hp : 38 < 69, (edgeRelDegree h w ⟨38, hp⟩ : ℝ) = ((h : ℝ) * w) * ((h : ℝ) - 1)) ∧
    (∀ hp : 39 < 69, (edgeRelDegree h w ⟨39, hp⟩ : ℝ) = ((h : ℝ) * w) * ((w : ℝ) - 1)) ∧
    (∀ hp : 40 < 69, (edgeRelDegree h w ⟨40, hp⟩ : ℝ) =
      ((h : ℝ) * w) * ((h : ℝ) - 1) * ((w : ℝ) - 1)) ∧
    (∀ hp : 41 < 69, (edgeRelDegree h w ⟨41, hp⟩ : ℝ) = (h : ℝ) * w) ∧
    (∀ hp : 42 < 69, (edgeRelDegree h w ⟨42, hp⟩ : ℝ) = ((h : ℝ) * w) * ((h : ℝ) - 1)) ∧
    (∀ hp : 43 < 69, (edgeRelDegree h w ⟨43, hp⟩ : ℝ) = ((h : ℝ) * w) * ((w : ℝ) - 1)) ∧
    (∀ hp : 44 < 69, (edgeRelDegree h w ⟨44, hp⟩ : ℝ) =
      ((h : ℝ) * w) * ((h : ℝ) - 1) * ((w : ℝ) - 1)) ∧
    (∀ hp : 45 < 69, (edgeRelDegree h w ⟨45, hp⟩ : ℝ) = (h : ℝ)) ∧
    (∀ hp : 46 < 69, (edgeRelDegree h w ⟨46, hp⟩ : ℝ) = ((h : ℝ) * w - 1) * h) ∧
    (∀ hp : 47 < 69, (edgeRelDegree h w ⟨47, hp⟩ : ℝ) = (h : ℝ) * ((w : ℝ) - 1)) ∧
    (∀ hp : 48 < 69, (edgeRelDegree h w ⟨48, hp⟩ : ℝ) =
      ((h : ℝ) * w - 1) * h * ((w : ℝ) - 1)) ∧
    (∀ hp : 49 < 69, (edgeRelDegree h w ⟨49, hp⟩ : ℝ) = (h : ℝ)) ∧
    (∀ hp : 50 < 69, (edgeRelDegree h w ⟨50, hp⟩ : ℝ) = ((h : ℝ) * w - 1) * h) ∧
    (∀ hp : 51 < 69, (edgeRelDegree h w ⟨51, hp⟩ : ℝ) = (h : ℝ) * ((w : ℝ) - 1)) ∧
    (∀ hp : 52 < 69, (edgeRelDegree h w ⟨52, hp⟩ : ℝ) =
      ((h : ℝ) * w - 1) * h * ((w : ℝ) - 1)) ∧
    (∀ hp : 53 < 69, (edgeRelDegree h w ⟨53, hp⟩ : ℝ) = (w : ℝ)) ∧
    (∀ hp : 54 < 69, (edgeRelDegree h w ⟨54, hp⟩ : ℝ) = ((h : ℝ) * w - 1) * w) ∧
    (∀ hp : 55 < 69, (edgeRelDegree h w ⟨55, hp⟩ : ℝ) = ((h : ℝ) - 1) * w) ∧
    (∀ hp : 56 < 69, (edgeRelDegree h w ⟨56, hp⟩ : ℝ) =
      ((h : ℝ) * w - 1) * ((h : ℝ) - 1) * w) ∧
    (∀ hp : 57 < 69, (edgeRelDegree h w ⟨57, hp⟩ : ℝ) = (w : ℝ)) ∧
    (∀ hp : 58 < 69, (edgeRelDegree h w ⟨58, hp⟩ : ℝ) = ((h : ℝ) * w - 1) * w) ∧
    (∀ hp : 59 < 69, (edgeRelDegree h w ⟨59, hp⟩ : ℝ) = ((h : ℝ) - 1) * w) ∧
    (∀ hp : 60 < 69, (edgeRelDegree h w ⟨60, hp⟩ : ℝ) =
      ((h : ℝ) * w - 1) * ((h : ℝ) - 1) * w) ∧
    (∀ hp : 61 < 69, (edgeRelDegree h w ⟨61, hp⟩ : ℝ) = 1) ∧
    (∀ hp : 62 < 69, (edgeRelDegree h w ⟨62, hp⟩ : ℝ) = (h : ℝ) * w - 1) ∧
    (∀ hp : 63 < 69, (edgeRelDegree h w ⟨63, hp⟩ : ℝ) = (h : ℝ) - 1) ∧
    (∀ hp : 64 < 69, (edgeRelDegree h w ⟨64, hp⟩ : ℝ) = ((h : ℝ) * w - 1) * ((h : ℝ) - 1)) ∧
    (∀ hp : 65 < 69, (edgeRelDegree h w ⟨65, hp⟩ : ℝ) = (w : ℝ) - 1) ∧
    (∀ hp : 66 < 69, (edgeRelDegree h w ⟨66, hp⟩ : ℝ) = ((h : ℝ) * w - 1) * ((w : ℝ) - 1)) ∧
    (∀ hp : 67 < 69, (edgeRelDegree h w ⟨67, hp⟩ : ℝ) = ((h : ℝ) - 1) * ((w : ℝ) - 1)) ∧
    (∀ hp : 68 < 69, (edgeRelDegree h w ⟨68, hp⟩ : ℝ) =
      ((h : ℝ) * w - 1) * ((h : ℝ) - 1) * ((w : ℝ) - 1)) := by
  have hn1 : 1 ≤ h * w := Nat.mul_pos hh hw
  repeat' apply And.intro
  all_goals
    intro _
    simp only [edgeRelDegree_nat_each h w]
    first
    | done
    | exact Nat.cast_one
    | (push_cast [hh, hw, hn1]; done)
    | (push_cast [hh, hw, hn1]; ring)

private lemma edgeRelSourceType_each :
    (∀ hp : 0 < 69, edgeRelSourceType ⟨0, hp⟩ = 0) ∧
    (∀ hp : 1 < 69, edgeRelSourceType ⟨1, hp⟩ = 0) ∧
    (∀ hp : 2 < 69, edgeRelSourceType ⟨2, hp⟩ = 0) ∧
    (∀ hp : 3 < 69, edgeRelSourceType ⟨3, hp⟩ = 0) ∧
    (∀ hp : 4 < 69, edgeRelSourceType ⟨4, hp⟩ = 0) ∧
    (∀ hp : 5 < 69, edgeRelSourceType ⟨5, hp⟩ = 0) ∧
    (∀ hp : 6 < 69, edgeRelSourceType ⟨6, hp⟩ = 0) ∧
    (∀ hp : 7 < 69, edgeRelSourceType ⟨7, hp⟩ = 0) ∧
    (∀ hp : 8 < 69, edgeRelSourceType ⟨8, hp⟩ = 0) ∧
    (∀ hp : 9 < 69, edgeRelSourceType ⟨9, hp⟩ = 0) ∧
    (∀ hp : 10 < 69, edgeRelSourceType ⟨10, hp⟩ = 0) ∧
    (∀ hp : 11 < 69, edgeRelSourceType ⟨11, hp⟩ = 0) ∧
    (∀ hp : 12 < 69, edgeRelSourceType ⟨12, hp⟩ = 1) ∧
    (∀ hp : 13 < 69, edgeRelSourceType ⟨13, hp⟩ = 1) ∧
    (∀ hp : 14 < 69, edgeRelSourceType ⟨14, hp⟩ = 1) ∧
    (∀ hp : 15 < 69, edgeRelSourceType ⟨15, hp⟩ = 1) ∧
    (∀ hp : 16 < 69, edgeRelSourceType ⟨16, hp⟩ = 1) ∧
    (∀ hp : 17 < 69, edgeRelSourceType ⟨17, hp⟩ = 1) ∧
    (∀ hp : 18 < 69, edgeRelSourceType ⟨18, hp⟩ = 1) ∧
    (∀ hp : 19 < 69, edgeRelSourceType ⟨19, hp⟩ = 1) ∧
    (∀ hp : 20 < 69, edgeRelSourceType ⟨20, hp⟩ = 1) ∧
    (∀ hp : 21 < 69, edgeRelSourceType ⟨21, hp⟩ = 0) ∧
    (∀ hp : 22 < 69, edgeRelSourceType ⟨22, hp⟩ = 0) ∧
    (∀ hp : 23 < 69, edgeRelSourceType ⟨23, hp⟩ = 0) ∧
    (∀ hp : 24 < 69, edgeRelSourceType ⟨24, hp⟩ = 2) ∧
    (∀ hp : 25 < 69, edgeRelSourceType ⟨25, hp⟩ = 2) ∧
    (∀ hp : 26 < 69, edgeRelSourceType ⟨26, hp⟩ = 2) ∧
    (∀ hp : 27 < 69, edgeRelSourceType ⟨27, hp⟩ = 1) ∧
    (∀ hp : 28 < 69, edgeRelSourceType ⟨28, hp⟩ = 1) ∧
    (∀ hp : 29 < 69, edgeRelSourceType ⟨29, hp⟩ = 2) ∧
    (∀ hp : 30 < 69, edgeRelSourceType ⟨30, hp⟩ = 2) ∧
    (∀ hp : 31 < 69, edgeRelSourceType ⟨31, hp⟩ = 2) ∧
    (∀ hp : 32 < 69, edgeRelSourceType ⟨32, hp⟩ = 2) ∧
    (∀ hp : 33 < 69, edgeRelSourceType ⟨33, hp⟩ = 2) ∧
    (∀ hp : 34 < 69, edgeRelSourceType ⟨34, hp⟩ = 2) ∧
    (∀ hp : 35 < 69, edgeRelSourceType ⟨35, hp⟩ = 2) ∧
    (∀ hp : 36 < 69, edgeRelSourceType ⟨36, hp⟩ = 2) ∧
    (∀ hp : 37 < 69, edgeRelSourceType ⟨37, hp⟩ = 0) ∧
    (∀ hp : 38 < 69, edgeRelSourceType ⟨38, hp⟩ = 0) ∧
    (∀ hp : 39 < 69, edgeRelSourceType ⟨39, hp⟩ = 0) ∧
    (∀ hp : 40 < 69, edgeRelSourceType ⟨40, hp⟩ = 0) ∧
    (∀ hp : 41 < 69, edgeRelSourceType ⟨41, hp⟩ = 3) ∧
    (∀ hp : 42 < 69, edgeRelSourceType ⟨42, hp⟩ = 3) ∧
    (∀ hp : 43 < 69, edgeRelSourceType ⟨43, hp⟩ = 3) ∧
    (∀ hp : 44 < 69, edgeRelSourceType ⟨44, hp⟩ = 3) ∧
    (∀ hp : 45 < 69, edgeRelSourceType ⟨45, hp⟩ = 1) ∧
    (∀ hp : 46 < 69, edgeRelSourceType ⟨46, hp⟩ = 1) ∧
    (∀ hp : 47 < 69, edgeRelSourceType ⟨47, hp⟩ = 1) ∧
    (∀ hp : 48 < 69, edgeRelSourceType ⟨48, hp⟩ = 1) ∧
    (∀ hp : 49 < 69, edgeRelSourceType ⟨49, hp⟩ = 3) ∧
    (∀ hp : 50 < 69, edgeRelSourceType ⟨50, hp⟩ = 3) ∧
    (∀ hp : 51 < 69, edgeRelSourceType ⟨51, hp⟩ = 3) ∧
    (∀ hp : 52 < 69, edgeRelSourceType ⟨52, hp⟩ = 3) ∧
    (∀ hp : 53 < 69, edgeRelSourceType ⟨53, hp⟩ = 2) ∧
    (∀ hp : 54 < 69, edgeRelSourceType ⟨54, hp⟩ = 2) ∧
    (∀ hp : 55 < 69, edgeRelSourceType ⟨55, hp⟩ = 2) ∧
    (∀ hp : 56 < 69, edgeRelSourceType ⟨56, hp⟩ = 2) ∧
    (∀ hp : 57 < 69, edgeRelSourceType ⟨57, hp⟩ = 3) ∧
    (∀ hp : 58 < 69, edgeRelSourceType ⟨58, hp⟩ = 3) ∧
    (∀ hp : 59 < 69, edgeRelSourceType ⟨59, hp⟩ = 3) ∧
    (∀ hp : 60 < 69, edgeRelSourceType ⟨60, hp⟩ = 3) ∧
    (∀ hp : 61 < 69, edgeRelSourceType ⟨61, hp⟩ = 3) ∧
    (∀ hp : 62 < 69, edgeRelSourceType ⟨62, hp⟩ = 3) ∧
    (∀ hp : 63 < 69, edgeRelSourceType ⟨63, hp⟩ = 3) ∧
    (∀ hp : 64 < 69, edgeRelSourceType ⟨64, hp⟩ = 3) ∧
    (∀ hp : 65 < 69, edgeRelSourceType ⟨65, hp⟩ = 3) ∧
    (∀ hp : 66 < 69, edgeRelSourceType ⟨66, hp⟩ = 3) ∧
    (∀ hp : 67 < 69, edgeRelSourceType ⟨67, hp⟩ = 3) ∧
    (∀ hp : 68 < 69, edgeRelSourceType ⟨68, hp⟩ = 3) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma fin4_ne_false :
    (((0 : Fin 4) = 1) = False) ∧ (((0 : Fin 4) = 2) = False) ∧ (((0 : Fin 4) = 3) = False) ∧
    (((1 : Fin 4) = 0) = False) ∧ (((1 : Fin 4) = 2) = False) ∧ (((1 : Fin 4) = 3) = False) ∧
    (((2 : Fin 4) = 0) = False) ∧ (((2 : Fin 4) = 1) = False) ∧ (((2 : Fin 4) = 3) = False) ∧
    (((3 : Fin 4) = 0) = False) ∧ (((3 : Fin 4) = 1) = False) ∧ (((3 : Fin 4) = 2) = False) := by
  decide

private lemma aInvCoeff_val_0_23 (h w : ℕ) :
    (∀ hp : 0 < 69, aInvCoeff h w ⟨0, hp⟩ = 16 * (9 * ((h : ℝ) * w) ^ 2 + h + w) - 5) ∧
    (∀ hp : 1 < 69, aInvCoeff h w ⟨1, hp⟩ = 16 * ((h : ℝ) + w) - 5) ∧
    (∀ hp : 2 < 69, aInvCoeff h w ⟨2, hp⟩ = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 3 < 69, aInvCoeff h w ⟨3, hp⟩ = 16 * ((h : ℝ) + w) - 5) ∧
    (∀ hp : 4 < 69, aInvCoeff h w ⟨4, hp⟩ = 16 * ((h : ℝ) + w) - 5) ∧
    (∀ hp : 5 < 69, aInvCoeff h w ⟨5, hp⟩ = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 6 < 69, aInvCoeff h w ⟨6, hp⟩ = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 7 < 69, aInvCoeff h w ⟨7, hp⟩ = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 8 < 69, aInvCoeff h w ⟨8, hp⟩ = -5) ∧
    (∀ hp : 9 < 69, aInvCoeff h w ⟨9, hp⟩ = 16 * (-9 * ((h : ℝ) * w) / 2 + w + 1) - 5) ∧
    (∀ hp : 10 < 69, aInvCoeff h w ⟨10, hp⟩ = 16 * ((w : ℝ) + 1) - 5) ∧
    (∀ hp : 11 < 69, aInvCoeff h w ⟨11, hp⟩ = 11) ∧
    (∀ hp : 12 < 69, aInvCoeff h w ⟨12, hp⟩ = 16 * (-9 * ((h : ℝ) * w) / 2 + w + 1) - 5) ∧
    (∀ hp : 13 < 69, aInvCoeff h w ⟨13, hp⟩ = 16 * ((w : ℝ) + 1) - 5) ∧
    (∀ hp : 14 < 69, aInvCoeff h w ⟨14, hp⟩ = 11) ∧
    (∀ hp : 15 < 69, aInvCoeff h w ⟨15, hp⟩ = 16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + w) - 5) ∧
    (∀ hp : 16 < 69, aInvCoeff h w ⟨16, hp⟩ = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 17 < 69, aInvCoeff h w ⟨17, hp⟩ = 16 * ((h : ℝ) * w + w) - 5) ∧
    (∀ hp : 18 < 69, aInvCoeff h w ⟨18, hp⟩ = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 19 < 69, aInvCoeff h w ⟨19, hp⟩ = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 20 < 69, aInvCoeff h w ⟨20, hp⟩ = -5) ∧
    (∀ hp : 21 < 69, aInvCoeff h w ⟨21, hp⟩ = 16 * (-9 * ((h : ℝ) * w) / 2 + h + 1) - 5) ∧
    (∀ hp : 22 < 69, aInvCoeff h w ⟨22, hp⟩ = 16 * ((h : ℝ) + 1) - 5) ∧
    (∀ hp : 23 < 69, aInvCoeff h w ⟨23, hp⟩ = 11) := by
  repeat' apply And.intro
  all_goals (intro _; rw [aInvCoeff_def, aInvTable3Coeff_def]; first | rfl | norm_num)

private lemma aInvCoeff_val_24_46 (h w : ℕ) :
    (∀ hp : 24 < 69, aInvCoeff h w ⟨24, hp⟩ = 16 * (-9 * ((h : ℝ) * w) / 2 + h + 1) - 5) ∧
    (∀ hp : 25 < 69, aInvCoeff h w ⟨25, hp⟩ = 16 * ((h : ℝ) + 1) - 5) ∧
    (∀ hp : 26 < 69, aInvCoeff h w ⟨26, hp⟩ = 11) ∧
    (∀ hp : 27 < 69, aInvCoeff h w ⟨27, hp⟩ = 16 * (-7 * ((h : ℝ) * w) / 2 + 1) - 5) ∧
    (∀ hp : 28 < 69, aInvCoeff h w ⟨28, hp⟩ = 11) ∧
    (∀ hp : 29 < 69, aInvCoeff h w ⟨29, hp⟩ = 16 * (-7 * ((h : ℝ) * w) / 2 + 1) - 5) ∧
    (∀ hp : 30 < 69, aInvCoeff h w ⟨30, hp⟩ = 11) ∧
    (∀ hp : 31 < 69, aInvCoeff h w ⟨31, hp⟩ = 16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + h) - 5) ∧
    (∀ hp : 32 < 69, aInvCoeff h w ⟨32, hp⟩ = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 33 < 69, aInvCoeff h w ⟨33, hp⟩ = 16 * ((h : ℝ) * w + h) - 5) ∧
    (∀ hp : 34 < 69, aInvCoeff h w ⟨34, hp⟩ = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 35 < 69, aInvCoeff h w ⟨35, hp⟩ = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 36 < 69, aInvCoeff h w ⟨36, hp⟩ = -5) ∧
    (∀ hp : 37 < 69, aInvCoeff h w ⟨37, hp⟩ = 16 * (-9 * ((h : ℝ) * w) / 2 + h + w) - 5) ∧
    (∀ hp : 38 < 69, aInvCoeff h w ⟨38, hp⟩ = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 39 < 69, aInvCoeff h w ⟨39, hp⟩ = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 40 < 69, aInvCoeff h w ⟨40, hp⟩ = -5) ∧
    (∀ hp : 41 < 69, aInvCoeff h w ⟨41, hp⟩ = 16 * (-9 * ((h : ℝ) * w) / 2 + h + w) - 5) ∧
    (∀ hp : 42 < 69, aInvCoeff h w ⟨42, hp⟩ = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 43 < 69, aInvCoeff h w ⟨43, hp⟩ = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 44 < 69, aInvCoeff h w ⟨44, hp⟩ = -5) ∧
    (∀ hp : 45 < 69, aInvCoeff h w ⟨45, hp⟩ = 16 * (-9 * ((h : ℝ) * w) * w / 2 + h * w + w) - 5) ∧
    (∀ hp : 46 < 69, aInvCoeff h w ⟨46, hp⟩ = 16 * (w : ℝ) - 5) := by
  repeat' apply And.intro
  all_goals (intro _; rw [aInvCoeff_def, aInvTable3Coeff_def]; first | rfl | norm_num)

private lemma aInvCoeff_val_47_68 (h w : ℕ) :
    (∀ hp : 47 < 69, aInvCoeff h w ⟨47, hp⟩ = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 48 < 69, aInvCoeff h w ⟨48, hp⟩ = -5) ∧
    (∀ hp : 49 < 69, aInvCoeff h w ⟨49, hp⟩ = 16 * (-9 * ((h : ℝ) * w) * w / 2 + h * w + w) - 5) ∧
    (∀ hp : 50 < 69, aInvCoeff h w ⟨50, hp⟩ = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 51 < 69, aInvCoeff h w ⟨51, hp⟩ = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 52 < 69, aInvCoeff h w ⟨52, hp⟩ = -5) ∧
    (∀ hp : 53 < 69, aInvCoeff h w ⟨53, hp⟩ = 16 * (-9 * ((h : ℝ) * w) * h / 2 + h * w + h) - 5) ∧
    (∀ hp : 54 < 69, aInvCoeff h w ⟨54, hp⟩ = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 55 < 69, aInvCoeff h w ⟨55, hp⟩ = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 56 < 69, aInvCoeff h w ⟨56, hp⟩ = -5) ∧
    (∀ hp : 57 < 69, aInvCoeff h w ⟨57, hp⟩ = 16 * (-9 * ((h : ℝ) * w) * h / 2 + h * w + h) - 5) ∧
    (∀ hp : 58 < 69, aInvCoeff h w ⟨58, hp⟩ = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 59 < 69, aInvCoeff h w ⟨59, hp⟩ = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 60 < 69, aInvCoeff h w ⟨60, hp⟩ = -5) ∧
    (∀ hp : 61 < 69, aInvCoeff h w ⟨61, hp⟩ =
      16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + h + w - 1) - 5) ∧
    (∀ hp : 62 < 69, aInvCoeff h w ⟨62, hp⟩ = 16 * ((h : ℝ) + w - 1) - 5) ∧
    (∀ hp : 63 < 69, aInvCoeff h w ⟨63, hp⟩ = 16 * ((h : ℝ) * w + w - 1) - 5) ∧
    (∀ hp : 64 < 69, aInvCoeff h w ⟨64, hp⟩ = 16 * ((w : ℝ) - 1) - 5) ∧
    (∀ hp : 65 < 69, aInvCoeff h w ⟨65, hp⟩ = 16 * ((h : ℝ) * w + h - 1) - 5) ∧
    (∀ hp : 66 < 69, aInvCoeff h w ⟨66, hp⟩ = 16 * ((h : ℝ) - 1) - 5) ∧
    (∀ hp : 67 < 69, aInvCoeff h w ⟨67, hp⟩ = 16 * ((h : ℝ) * w - 1) - 5) ∧
    (∀ hp : 68 < 69, aInvCoeff h w ⟨68, hp⟩ = -21) := by
  repeat' apply And.intro
  all_goals (intro _; rw [aInvCoeff_def, aInvTable3Coeff_def]; first | rfl | norm_num)

private lemma exists_nonneg_shift_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℝ, 0 ≤ a ∧ (n : ℝ) = a + 2 :=
  ⟨(n : ℝ) - 2, by exact_mod_cast (show 0 ≤ (n : ℤ) - 2 by omega), by ring⟩

/-- Sign-resolved `|aInvCoeff h w ⟨k, hp⟩|` across all `69` relations (`h, w ≥ 2`). -/
private lemma abs_aInvCoeff_val_eq {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    (∀ hp : 0 < 69, |aInvCoeff h w ⟨0, hp⟩| = 16 * (9 * ((h : ℝ) * w) ^ 2 + h + w) - 5) ∧
    (∀ hp : 1 < 69, |aInvCoeff h w ⟨1, hp⟩| = 16 * ((h : ℝ) + w) - 5) ∧
    (∀ hp : 2 < 69, |aInvCoeff h w ⟨2, hp⟩| = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 3 < 69, |aInvCoeff h w ⟨3, hp⟩| = 16 * ((h : ℝ) + w) - 5) ∧
    (∀ hp : 4 < 69, |aInvCoeff h w ⟨4, hp⟩| = 16 * ((h : ℝ) + w) - 5) ∧
    (∀ hp : 5 < 69, |aInvCoeff h w ⟨5, hp⟩| = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 6 < 69, |aInvCoeff h w ⟨6, hp⟩| = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 7 < 69, |aInvCoeff h w ⟨7, hp⟩| = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 8 < 69, |aInvCoeff h w ⟨8, hp⟩| = 5) ∧
    (∀ hp : 9 < 69, |aInvCoeff h w ⟨9, hp⟩| = 72 * ((h : ℝ) * w) - 16 * w - 11) ∧
    (∀ hp : 10 < 69, |aInvCoeff h w ⟨10, hp⟩| = 16 * ((w : ℝ) + 1) - 5) ∧
    (∀ hp : 11 < 69, |aInvCoeff h w ⟨11, hp⟩| = 11) ∧
    (∀ hp : 12 < 69, |aInvCoeff h w ⟨12, hp⟩| = 72 * ((h : ℝ) * w) - 16 * w - 11) ∧
    (∀ hp : 13 < 69, |aInvCoeff h w ⟨13, hp⟩| = 16 * ((w : ℝ) + 1) - 5) ∧
    (∀ hp : 14 < 69, |aInvCoeff h w ⟨14, hp⟩| = 11) ∧
    (∀ hp : 15 < 69, |aInvCoeff h w ⟨15, hp⟩| = 16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + w) - 5) ∧
    (∀ hp : 16 < 69, |aInvCoeff h w ⟨16, hp⟩| = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 17 < 69, |aInvCoeff h w ⟨17, hp⟩| = 16 * ((h : ℝ) * w + w) - 5) ∧
    (∀ hp : 18 < 69, |aInvCoeff h w ⟨18, hp⟩| = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 19 < 69, |aInvCoeff h w ⟨19, hp⟩| = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 20 < 69, |aInvCoeff h w ⟨20, hp⟩| = 5) ∧
    (∀ hp : 21 < 69, |aInvCoeff h w ⟨21, hp⟩| = 72 * ((h : ℝ) * w) - 16 * h - 11) ∧
    (∀ hp : 22 < 69, |aInvCoeff h w ⟨22, hp⟩| = 16 * ((h : ℝ) + 1) - 5) ∧
    (∀ hp : 23 < 69, |aInvCoeff h w ⟨23, hp⟩| = 11) ∧
    (∀ hp : 24 < 69, |aInvCoeff h w ⟨24, hp⟩| = 72 * ((h : ℝ) * w) - 16 * h - 11) ∧
    (∀ hp : 25 < 69, |aInvCoeff h w ⟨25, hp⟩| = 16 * ((h : ℝ) + 1) - 5) ∧
    (∀ hp : 26 < 69, |aInvCoeff h w ⟨26, hp⟩| = 11) ∧
    (∀ hp : 27 < 69, |aInvCoeff h w ⟨27, hp⟩| = 56 * ((h : ℝ) * w) - 11) ∧
    (∀ hp : 28 < 69, |aInvCoeff h w ⟨28, hp⟩| = 11) ∧
    (∀ hp : 29 < 69, |aInvCoeff h w ⟨29, hp⟩| = 56 * ((h : ℝ) * w) - 11) ∧
    (∀ hp : 30 < 69, |aInvCoeff h w ⟨30, hp⟩| = 11) ∧
    (∀ hp : 31 < 69, |aInvCoeff h w ⟨31, hp⟩| = 16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + h) - 5) ∧
    (∀ hp : 32 < 69, |aInvCoeff h w ⟨32, hp⟩| = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 33 < 69, |aInvCoeff h w ⟨33, hp⟩| = 16 * ((h : ℝ) * w + h) - 5) ∧
    (∀ hp : 34 < 69, |aInvCoeff h w ⟨34, hp⟩| = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 35 < 69, |aInvCoeff h w ⟨35, hp⟩| = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 36 < 69, |aInvCoeff h w ⟨36, hp⟩| = 5) ∧
    (∀ hp : 37 < 69, |aInvCoeff h w ⟨37, hp⟩| = 72 * ((h : ℝ) * w) - 16 * h - 16 * w + 5) ∧
    (∀ hp : 38 < 69, |aInvCoeff h w ⟨38, hp⟩| = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 39 < 69, |aInvCoeff h w ⟨39, hp⟩| = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 40 < 69, |aInvCoeff h w ⟨40, hp⟩| = 5) ∧
    (∀ hp : 41 < 69, |aInvCoeff h w ⟨41, hp⟩| = 72 * ((h : ℝ) * w) - 16 * h - 16 * w + 5) ∧
    (∀ hp : 42 < 69, |aInvCoeff h w ⟨42, hp⟩| = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 43 < 69, |aInvCoeff h w ⟨43, hp⟩| = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 44 < 69, |aInvCoeff h w ⟨44, hp⟩| = 5) ∧
    (∀ hp : 45 < 69, |aInvCoeff h w ⟨45, hp⟩| = 72 * ((h : ℝ) * w) * w - 16 * h * w - 16 * w + 5) ∧
    (∀ hp : 46 < 69, |aInvCoeff h w ⟨46, hp⟩| = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 47 < 69, |aInvCoeff h w ⟨47, hp⟩| = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 48 < 69, |aInvCoeff h w ⟨48, hp⟩| = 5) ∧
    (∀ hp : 49 < 69, |aInvCoeff h w ⟨49, hp⟩| = 72 * ((h : ℝ) * w) * w - 16 * h * w - 16 * w + 5) ∧
    (∀ hp : 50 < 69, |aInvCoeff h w ⟨50, hp⟩| = 16 * (w : ℝ) - 5) ∧
    (∀ hp : 51 < 69, |aInvCoeff h w ⟨51, hp⟩| = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 52 < 69, |aInvCoeff h w ⟨52, hp⟩| = 5) ∧
    (∀ hp : 53 < 69, |aInvCoeff h w ⟨53, hp⟩| = 72 * ((h : ℝ) * w) * h - 16 * h * w - 16 * h + 5) ∧
    (∀ hp : 54 < 69, |aInvCoeff h w ⟨54, hp⟩| = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 55 < 69, |aInvCoeff h w ⟨55, hp⟩| = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 56 < 69, |aInvCoeff h w ⟨56, hp⟩| = 5) ∧
    (∀ hp : 57 < 69, |aInvCoeff h w ⟨57, hp⟩| = 72 * ((h : ℝ) * w) * h - 16 * h * w - 16 * h + 5) ∧
    (∀ hp : 58 < 69, |aInvCoeff h w ⟨58, hp⟩| = 16 * (h : ℝ) - 5) ∧
    (∀ hp : 59 < 69, |aInvCoeff h w ⟨59, hp⟩| = 16 * ((h : ℝ) * w) - 5) ∧
    (∀ hp : 60 < 69, |aInvCoeff h w ⟨60, hp⟩| = 5) ∧
    (∀ hp : 61 < 69, |aInvCoeff h w ⟨61, hp⟩| =
      16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + h + w - 1) - 5) ∧
    (∀ hp : 62 < 69, |aInvCoeff h w ⟨62, hp⟩| = 16 * ((h : ℝ) + w - 1) - 5) ∧
    (∀ hp : 63 < 69, |aInvCoeff h w ⟨63, hp⟩| = 16 * ((h : ℝ) * w + w - 1) - 5) ∧
    (∀ hp : 64 < 69, |aInvCoeff h w ⟨64, hp⟩| = 16 * ((w : ℝ) - 1) - 5) ∧
    (∀ hp : 65 < 69, |aInvCoeff h w ⟨65, hp⟩| = 16 * ((h : ℝ) * w + h - 1) - 5) ∧
    (∀ hp : 66 < 69, |aInvCoeff h w ⟨66, hp⟩| = 16 * ((h : ℝ) - 1) - 5) ∧
    (∀ hp : 67 < 69, |aInvCoeff h w ⟨67, hp⟩| = 16 * ((h : ℝ) * w - 1) - 5) ∧
    (∀ hp : 68 < 69, |aInvCoeff h w ⟨68, hp⟩| = 21) := by
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  simp only [aInvCoeff_val_0_23, aInvCoeff_val_24_46, aInvCoeff_val_47_68]
  repeat' apply And.intro
  all_goals
    intro _
    first
    | (norm_num; done)
    | (apply abs_of_nonneg; simp only [hh_eq, hw_eq]; ring_nf; positivity)
    | (refine Eq.trans (abs_of_nonpos ?_) ?_
       · rw [← neg_nonneg]; simp only [hh_eq, hw_eq]; ring_nf; positivity
       · ring)

private lemma rowSumRelAbs_aInvCoeff_each {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    rowSumRelAbs h w (aInvCoeff h w) 0 =
        488 * (h : ℝ) ^ 2 * w ^ 2 - 84 * (h : ℝ) ^ 2 * w -
          84 * (h : ℝ) * w ^ 2 - 14 * (h : ℝ) * w ∧
      rowSumRelAbs h w (aInvCoeff h w) 1 =
        456 * (h : ℝ) ^ 2 * w ^ 2 - 52 * (h : ℝ) ^ 2 * w -
          32 * (h : ℝ) * w ^ 2 - 96 * (h : ℝ) * w + 30 * (h : ℝ) ∧
      rowSumRelAbs h w (aInvCoeff h w) 2 =
        456 * (h : ℝ) ^ 2 * w ^ 2 - 32 * (h : ℝ) ^ 2 * w -
          52 * (h : ℝ) * w ^ 2 - 96 * (h : ℝ) * w + 30 * (w : ℝ) ∧
      rowSumRelAbs h w (aInvCoeff h w) 3 =
        540 * (h : ℝ) ^ 2 * w ^ 2 - 126 * (h : ℝ) ^ 2 * w - 126 * (h : ℝ) * w ^ 2 -
          64 * (h : ℝ) * w + 62 * (h : ℝ) + 62 * (w : ℝ) - 42 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [rowSumRelAbs_def, fin69_sum_eq]
    simp only [edgeRelSourceType_each, fin4_ne_false, ↓reduceIte, add_zero, zero_add,
      edgeRelDegree_cast_each (Nat.one_le_of_lt hh) (Nat.one_le_of_lt hw),
      abs_aInvCoeff_val_eq hh hw]
    ring

/-- Sign-resolved `|kCoeff h w ⟨k, hp⟩|` across all `69` relations (`h, w ≥ 2`),
matching Table 5. -/
theorem abs_kCoeff_val_eq {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    (∀ hp : 0 < 69, |kCoeff h w ⟨0, hp⟩| = 18 * (h : ℝ) * w - 4 * h - 4 * w - 1) ∧
    (∀ hp : 1 < 69, |kCoeff h w ⟨1, hp⟩| = 12 * (h : ℝ) * w - 4 * h - 4 * w - 1) ∧
    (∀ hp : 2 < 69, |kCoeff h w ⟨2, hp⟩| = 6 * (h : ℝ) * w - 4 * w - 1) ∧
    (∀ hp : 3 < 69, |kCoeff h w ⟨3, hp⟩| = 12 * (h : ℝ) * w - 4 * h - 4 * w - 1) ∧
    (∀ hp : 4 < 69, |kCoeff h w ⟨4, hp⟩| = 6 * (h : ℝ) * w - 4 * h - 4 * w - 1) ∧
    (∀ hp : 5 < 69, |kCoeff h w ⟨5, hp⟩| = 4 * (w : ℝ) + 1) ∧
    (∀ hp : 6 < 69, |kCoeff h w ⟨6, hp⟩| = 6 * (h : ℝ) * w - 4 * h - 1) ∧
    (∀ hp : 7 < 69, |kCoeff h w ⟨7, hp⟩| = 4 * (h : ℝ) + 1) ∧
    (∀ hp : 8 < 69, |kCoeff h w ⟨8, hp⟩| = 1) ∧
    (∀ hp : 9 < 69, |kCoeff h w ⟨9, hp⟩| = 6 * (h : ℝ) * w - 2 * w - 1) ∧
    (∀ hp : 10 < 69, |kCoeff h w ⟨10, hp⟩| = 2 * (w : ℝ) + 1) ∧
    (∀ hp : 11 < 69, |kCoeff h w ⟨11, hp⟩| = 1) ∧
    (∀ hp : 12 < 69, |kCoeff h w ⟨12, hp⟩| = 6 * (h : ℝ) * w - 2 * w - 1) ∧
    (∀ hp : 13 < 69, |kCoeff h w ⟨13, hp⟩| = 2 * (w : ℝ) + 1) ∧
    (∀ hp : 14 < 69, |kCoeff h w ⟨14, hp⟩| = 1) ∧
    (∀ hp : 15 < 69, |kCoeff h w ⟨15, hp⟩| =
      6 * (h : ℝ) * (w : ℝ) ^ 2 + 8 * h * w - 4 * w - 1) ∧
    (∀ hp : 16 < 69, |kCoeff h w ⟨16, hp⟩| = 6 * (h : ℝ) * w - 4 * w - 1) ∧
    (∀ hp : 17 < 69, |kCoeff h w ⟨17, hp⟩| =
      6 * (h : ℝ) * (w : ℝ) ^ 2 + 2 * h * w - 4 * w - 1) ∧
    (∀ hp : 18 < 69, |kCoeff h w ⟨18, hp⟩| = 4 * (w : ℝ) + 1) ∧
    (∀ hp : 19 < 69, |kCoeff h w ⟨19, hp⟩| = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 20 < 69, |kCoeff h w ⟨20, hp⟩| = 1) ∧
    (∀ hp : 21 < 69, |kCoeff h w ⟨21, hp⟩| = 6 * (h : ℝ) * w - 2 * h - 1) ∧
    (∀ hp : 22 < 69, |kCoeff h w ⟨22, hp⟩| = 2 * (h : ℝ) + 1) ∧
    (∀ hp : 23 < 69, |kCoeff h w ⟨23, hp⟩| = 1) ∧
    (∀ hp : 24 < 69, |kCoeff h w ⟨24, hp⟩| = 6 * (h : ℝ) * w - 2 * h - 1) ∧
    (∀ hp : 25 < 69, |kCoeff h w ⟨25, hp⟩| = 2 * (h : ℝ) + 1) ∧
    (∀ hp : 26 < 69, |kCoeff h w ⟨26, hp⟩| = 1) ∧
    (∀ hp : 27 < 69, |kCoeff h w ⟨27, hp⟩| = 4 * (h : ℝ) * w - 1) ∧
    (∀ hp : 28 < 69, |kCoeff h w ⟨28, hp⟩| = 1) ∧
    (∀ hp : 29 < 69, |kCoeff h w ⟨29, hp⟩| = 4 * (h : ℝ) * w - 1) ∧
    (∀ hp : 30 < 69, |kCoeff h w ⟨30, hp⟩| = 1) ∧
    (∀ hp : 31 < 69, |kCoeff h w ⟨31, hp⟩| =
      6 * (h : ℝ) ^ 2 * w + 8 * h * w - 4 * h - 1) ∧
    (∀ hp : 32 < 69, |kCoeff h w ⟨32, hp⟩| = 6 * (h : ℝ) * w - 4 * h - 1) ∧
    (∀ hp : 33 < 69, |kCoeff h w ⟨33, hp⟩| =
      6 * (h : ℝ) ^ 2 * w + 2 * h * w - 4 * h - 1) ∧
    (∀ hp : 34 < 69, |kCoeff h w ⟨34, hp⟩| = 4 * (h : ℝ) + 1) ∧
    (∀ hp : 35 < 69, |kCoeff h w ⟨35, hp⟩| = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 36 < 69, |kCoeff h w ⟨36, hp⟩| = 1) ∧
    (∀ hp : 37 < 69, |kCoeff h w ⟨37, hp⟩| = 6 * (h : ℝ) * w - 2 * h - 2 * w + 1) ∧
    (∀ hp : 38 < 69, |kCoeff h w ⟨38, hp⟩| = 2 * (w : ℝ) - 1) ∧
    (∀ hp : 39 < 69, |kCoeff h w ⟨39, hp⟩| = 2 * (h : ℝ) - 1) ∧
    (∀ hp : 40 < 69, |kCoeff h w ⟨40, hp⟩| = 1) ∧
    (∀ hp : 41 < 69, |kCoeff h w ⟨41, hp⟩| = 6 * (h : ℝ) * w - 2 * h - 2 * w + 1) ∧
    (∀ hp : 42 < 69, |kCoeff h w ⟨42, hp⟩| = 2 * (w : ℝ) - 1) ∧
    (∀ hp : 43 < 69, |kCoeff h w ⟨43, hp⟩| = 2 * (h : ℝ) - 1) ∧
    (∀ hp : 44 < 69, |kCoeff h w ⟨44, hp⟩| = 1) ∧
    (∀ hp : 45 < 69, |kCoeff h w ⟨45, hp⟩| =
      6 * (h : ℝ) * (w : ℝ) ^ 2 - 2 * h * w - 2 * w + 1) ∧
    (∀ hp : 46 < 69, |kCoeff h w ⟨46, hp⟩| = 2 * (w : ℝ) - 1) ∧
    (∀ hp : 47 < 69, |kCoeff h w ⟨47, hp⟩| = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 48 < 69, |kCoeff h w ⟨48, hp⟩| = 1) ∧
    (∀ hp : 49 < 69, |kCoeff h w ⟨49, hp⟩| =
      6 * (h : ℝ) * (w : ℝ) ^ 2 - 2 * h * w - 2 * w + 1) ∧
    (∀ hp : 50 < 69, |kCoeff h w ⟨50, hp⟩| = 2 * (w : ℝ) - 1) ∧
    (∀ hp : 51 < 69, |kCoeff h w ⟨51, hp⟩| = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 52 < 69, |kCoeff h w ⟨52, hp⟩| = 1) ∧
    (∀ hp : 53 < 69, |kCoeff h w ⟨53, hp⟩| =
      6 * (h : ℝ) ^ 2 * w - 2 * h * w - 2 * h + 1) ∧
    (∀ hp : 54 < 69, |kCoeff h w ⟨54, hp⟩| = 2 * (h : ℝ) - 1) ∧
    (∀ hp : 55 < 69, |kCoeff h w ⟨55, hp⟩| = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 56 < 69, |kCoeff h w ⟨56, hp⟩| = 1) ∧
    (∀ hp : 57 < 69, |kCoeff h w ⟨57, hp⟩| =
      6 * (h : ℝ) ^ 2 * w - 2 * h * w - 2 * h + 1) ∧
    (∀ hp : 58 < 69, |kCoeff h w ⟨58, hp⟩| = 2 * (h : ℝ) - 1) ∧
    (∀ hp : 59 < 69, |kCoeff h w ⟨59, hp⟩| = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 60 < 69, |kCoeff h w ⟨60, hp⟩| = 1) ∧
    (∀ hp : 61 < 69, |kCoeff h w ⟨61, hp⟩| =
      6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w - 4 * h - 4 * w + 3) ∧
    (∀ hp : 62 < 69, |kCoeff h w ⟨62, hp⟩| = 6 * (h : ℝ) * w - 4 * h - 4 * w + 3) ∧
    (∀ hp : 63 < 69, |kCoeff h w ⟨63, hp⟩| =
      6 * (h : ℝ) * (w : ℝ) ^ 2 - 4 * h * w - 4 * w + 3) ∧
    (∀ hp : 64 < 69, |kCoeff h w ⟨64, hp⟩| = 4 * (w : ℝ) - 3) ∧
    (∀ hp : 65 < 69, |kCoeff h w ⟨65, hp⟩| =
      6 * (h : ℝ) ^ 2 * w - 4 * h * w - 4 * h + 3) ∧
    (∀ hp : 66 < 69, |kCoeff h w ⟨66, hp⟩| = 4 * (h : ℝ) - 3) ∧
    (∀ hp : 67 < 69, |kCoeff h w ⟨67, hp⟩| = 4 * (h : ℝ) * w - 3) ∧
    (∀ hp : 68 < 69, |kCoeff h w ⟨68, hp⟩| = 3) := by
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  simp only [kCoeff_val_eq]
  repeat' apply And.intro
  all_goals
    intro _
    first
    | (norm_num; done)
    | (apply abs_of_nonneg; simp only [hh_eq, hw_eq]; ring_nf; positivity)
    | (refine Eq.trans (abs_of_nonpos ?_) ?_
       · rw [← neg_nonneg]; simp only [hh_eq, hw_eq]; ring_nf; positivity
       · ring)

private lemma rowSumRelAbs_kCoeff_each {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    rowSumRelAbs h w (kCoeff h w) 0 =
        56 * (h : ℝ) ^ 2 * w ^ 2 - 26 * (h : ℝ) ^ 2 * w + 8 * (h : ℝ) ^ 2 -
          26 * (h : ℝ) * w ^ 2 - 6 * (h : ℝ) * w + 2 * (h : ℝ) + 8 * (w : ℝ) ^ 2 + 2 * (w : ℝ) ∧
      rowSumRelAbs h w (kCoeff h w) 1 =
        44 * (h : ℝ) ^ 2 * w ^ 2 - 6 * (h : ℝ) ^ 2 * w - 12 * (h : ℝ) * w ^ 2 -
          22 * (h : ℝ) * w + 4 * (h : ℝ) + 8 * (w : ℝ) + 2 ∧
      rowSumRelAbs h w (kCoeff h w) 2 =
        44 * (h : ℝ) ^ 2 * w ^ 2 - 12 * (h : ℝ) ^ 2 * w - 6 * (h : ℝ) * w ^ 2 -
          22 * (h : ℝ) * w + 8 * (h : ℝ) + 4 * (w : ℝ) + 2 ∧
      rowSumRelAbs h w (kCoeff h w) 3 =
        66 * (h : ℝ) ^ 2 * w ^ 2 - 34 * (h : ℝ) ^ 2 * w - 34 * (h : ℝ) * w ^ 2 -
          10 * (h : ℝ) * w + 24 * (h : ℝ) + 24 * (w : ℝ) - 18 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [rowSumRelAbs_def, fin69_sum_eq]
    simp only [edgeRelSourceType_each, fin4_ne_false, ↓reduceIte, add_zero, zero_add,
      edgeRelDegree_cast_each (Nat.one_le_of_lt hh) (Nat.one_le_of_lt hw),
      abs_kCoeff_val_eq hh hw]
    ring


/-! ### Lemma 4.2 and Lemma 4.3 -/

/-- Exact norm of `A⁻¹ = (M + (2n / 3) K)⁻¹` (Lemma 4.2): for all
`h, w ≥ 2` (`n = h * w`),
`‖A⁻¹‖ = 15 / (4 n) - 7 (h + w) / (8 n^2) - 4 / (9 n^2) + (31 (h + w) - 21) / (72 n^3)`. -/
theorem linfty_opNorm_shiftedNormalMatrix_inv_eq {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    let n : ℝ := (h * w : ℝ)
    ‖(shiftedNormalMatrix h w (2 * n / 3))⁻¹‖ =
      15 / (4 * n) - 7 * ((h : ℝ) + w) / (8 * n ^ 2) - 4 / (9 * n ^ 2) +
        (31 * ((h : ℝ) + w) - 21) / (72 * n ^ 3) := by
  dsimp only
  have hc0 : (0 : ℝ) < 144 * (h * w : ℝ) ^ 3 := by positivity
  have hn0 : (h * w : ℝ) ≠ 0 := by positivity
  have hnorm : ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹‖ =
      (1 / (144 * (h * w : ℝ) ^ 3)) * ‖relMat (h := h) (w := w) (aInvCoeff h w)‖ := by
    rw [shiftedNormalMatrix_inv_eq_sum_edgeRelAdj hh hw, ← relMat_eq_sum_edgeRelAdj, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hc0.le)]
  rw [hnorm, linfty_opNorm_relMat_eq (by omega) (by omega),
    (rowSumRelAbs_aInvCoeff_each hh hw).1, (rowSumRelAbs_aInvCoeff_each hh hw).2.1,
    (rowSumRelAbs_aInvCoeff_each hh hw).2.2.1, (rowSumRelAbs_aInvCoeff_each hh hw).2.2.2]
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  have h03 :
      488 * (h : ℝ) ^ 2 * w ^ 2 - 84 * (h : ℝ) ^ 2 * w -
          84 * (h : ℝ) * w ^ 2 - 14 * (h : ℝ) * w ≤
        540 * (h : ℝ) ^ 2 * w ^ 2 - 126 * (h : ℝ) ^ 2 * w - 126 * (h : ℝ) * w ^ 2 -
          64 * (h : ℝ) * w + 62 * (h : ℝ) + 62 * (w : ℝ) - 42 := by
    rw [hh_eq, hw_eq]; nlinarith [mul_nonneg ha hb]
  have h13 :
      456 * (h : ℝ) ^ 2 * w ^ 2 - 52 * (h : ℝ) ^ 2 * w -
          32 * (h : ℝ) * w ^ 2 - 96 * (h : ℝ) * w + 30 * (h : ℝ) ≤
        540 * (h : ℝ) ^ 2 * w ^ 2 - 126 * (h : ℝ) ^ 2 * w - 126 * (h : ℝ) * w ^ 2 -
          64 * (h : ℝ) * w + 62 * (h : ℝ) + 62 * (w : ℝ) - 42 := by
    rw [hh_eq, hw_eq]; nlinarith [mul_nonneg ha hb]
  have h23 :
      456 * (h : ℝ) ^ 2 * w ^ 2 - 32 * (h : ℝ) ^ 2 * w -
          52 * (h : ℝ) * w ^ 2 - 96 * (h : ℝ) * w + 30 * (w : ℝ) ≤
        540 * (h : ℝ) ^ 2 * w ^ 2 - 126 * (h : ℝ) ^ 2 * w - 126 * (h : ℝ) * w ^ 2 -
          64 * (h : ℝ) * w + 62 * (h : ℝ) + 62 * (w : ℝ) - 42 := by
    rw [hh_eq, hw_eq]; nlinarith [mul_nonneg ha hb]
  rw [max_eq_right h23, max_eq_right h13, max_eq_right h03]
  field_simp [hn0]; ring

/-- Strict upper bound `‖(M + (2n / 3) K)⁻¹‖ < 15 / (4 n)` for all `h, w ≥ 2` (Lemma 4.2). -/
theorem linfty_opNorm_shiftedNormalMatrix_inv_lt {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹‖ < 15 / (4 * (h * w : ℝ)) := by
  rw [linfty_opNorm_shiftedNormalMatrix_inv_eq hh hw]
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  have hden : (0 : ℝ) < 72 * ((h : ℝ) * w) ^ 3 := by positivity
  have hnum : 0 < 63 * (h : ℝ) ^ 2 * w + 63 * (h : ℝ) * w ^ 2 +
      32 * (h : ℝ) * w - 31 * (h : ℝ) - 31 * (w : ℝ) + 21 := by
    rw [hh_eq, hw_eq]; nlinarith [mul_nonneg ha hb]
  have hdiff :
      15 / (4 * ((h : ℝ) * w)) -
        (15 / (4 * ((h : ℝ) * w)) - 7 * ((h : ℝ) + w) / (8 * ((h : ℝ) * w) ^ 2) -
          4 / (9 * ((h : ℝ) * w) ^ 2) + (31 * ((h : ℝ) + w) - 21) / (72 * ((h : ℝ) * w) ^ 3)) =
        (63 * (h : ℝ) ^ 2 * w + 63 * (h : ℝ) * w ^ 2 + 32 * (h : ℝ) * w -
          31 * (h : ℝ) - 31 * (w : ℝ) + 21) / (72 * ((h : ℝ) * w) ^ 3) := by
    have hn0 : (h : ℝ) * w ≠ 0 := by positivity
    field_simp [hn0]; ring
  linarith [div_pos hnum hden]

/-- Exact operator `ℓ_∞` norm of `K = kernelProj h w` for all `h, w ≥ 2`. -/
theorem linfty_opNorm_kernelProj_eq {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    let n : ℝ := (h * w : ℝ)
    ‖kernelProj h w‖ =
      11 / 2 - 17 * ((h : ℝ) + w) / (6 * n) +
        (-5 * n + 12 * ((h : ℝ) + w) - 9) / (6 * n ^ 2) := by
  dsimp only
  have hc0 : (0 : ℝ) < 12 * (h * w : ℝ) ^ 2 := by positivity
  have hn0 : (h * w : ℝ) ≠ 0 := by positivity
  have hnorm : ‖kernelProj h w‖ =
      (1 / (12 * (h * w : ℝ) ^ 2)) * ‖relMat (h := h) (w := w) (kCoeff h w)‖ := by
    rw [kernelProj_eq_sum_edgeRelAdj hh hw, ← relMat_eq_sum_edgeRelAdj, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hc0.le)]
  rw [hnorm, linfty_opNorm_relMat_eq (by omega) (by omega),
    (rowSumRelAbs_kCoeff_each hh hw).1, (rowSumRelAbs_kCoeff_each hh hw).2.1,
    (rowSumRelAbs_kCoeff_each hh hw).2.2.1, (rowSumRelAbs_kCoeff_each hh hw).2.2.2]
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  have h03 :
      56 * (h : ℝ) ^ 2 * w ^ 2 - 26 * (h : ℝ) ^ 2 * w + 8 * (h : ℝ) ^ 2 -
          26 * (h : ℝ) * w ^ 2 - 6 * (h : ℝ) * w + 2 * (h : ℝ) + 8 * (w : ℝ) ^ 2 + 2 * (w : ℝ) ≤
        66 * (h : ℝ) ^ 2 * w ^ 2 - 34 * (h : ℝ) ^ 2 * w - 34 * (h : ℝ) * w ^ 2 -
          10 * (h : ℝ) * w + 24 * (h : ℝ) + 24 * (w : ℝ) - 18 := by
    rw [hh_eq, hw_eq]; nlinarith [mul_nonneg ha hb]
  have h13 :
      44 * (h : ℝ) ^ 2 * w ^ 2 - 6 * (h : ℝ) ^ 2 * w - 12 * (h : ℝ) * w ^ 2 -
          22 * (h : ℝ) * w + 4 * (h : ℝ) + 8 * (w : ℝ) + 2 ≤
        66 * (h : ℝ) ^ 2 * w ^ 2 - 34 * (h : ℝ) ^ 2 * w - 34 * (h : ℝ) * w ^ 2 -
          10 * (h : ℝ) * w + 24 * (h : ℝ) + 24 * (w : ℝ) - 18 := by
    rw [hh_eq, hw_eq]; nlinarith [mul_nonneg ha hb]
  have h23 :
      44 * (h : ℝ) ^ 2 * w ^ 2 - 12 * (h : ℝ) ^ 2 * w - 6 * (h : ℝ) * w ^ 2 -
          22 * (h : ℝ) * w + 8 * (h : ℝ) + 4 * (w : ℝ) + 2 ≤
        66 * (h : ℝ) ^ 2 * w ^ 2 - 34 * (h : ℝ) ^ 2 * w - 34 * (h : ℝ) * w ^ 2 -
          10 * (h : ℝ) * w + 24 * (h : ℝ) + 24 * (w : ℝ) - 18 := by
    rw [hh_eq, hw_eq]; nlinarith [mul_nonneg ha hb]
  rw [max_eq_right h23, max_eq_right h13, max_eq_right h03]
  field_simp [hn0]; ring

/-- Explicit bound for Lemma 4.3: for all `h, w ≥ 2`,
`‖K‖ ≤ 11 / 2 - 17 (h + w) / (6 n) + 1 / n`. -/
theorem linfty_opNorm_kernelProj_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    ‖kernelProj h w‖ ≤ 11 / 2 - 17 * ((h : ℝ) + w) / (6 * (h * w : ℝ)) + 1 / (h * w : ℝ) := by
  rw [linfty_opNorm_kernelProj_eq hh hw]
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  have hden : (0 : ℝ) < 6 * ((h : ℝ) * w) ^ 2 := by positivity
  have hnum : -5 * ((h : ℝ) * w) + 12 * ((h : ℝ) + w) - 9 ≤ 6 * ((h : ℝ) * w) := by
    rw [hh_eq, hw_eq]; nlinarith [mul_nonneg ha hb]
  have hle : (-5 * ((h : ℝ) * w) + 12 * ((h : ℝ) + w) - 9) / (6 * ((h : ℝ) * w) ^ 2) ≤
      (6 * ((h : ℝ) * w)) / (6 * ((h : ℝ) * w) ^ 2) := div_le_div_of_nonneg_right hnum hden.le
  have heq : (6 * ((h : ℝ) * w)) / (6 * ((h : ℝ) * w) ^ 2) = 1 / ((h : ℝ) * w) := by
    have hn0 : (h : ℝ) * w ≠ 0 := by positivity
    field_simp [hn0]
  linarith

/-- Strict leading-term bound `‖kernelProj h w‖ < 11 / 2` for all `h, w ≥ 2`. -/
theorem linfty_opNorm_kernelProj_lt {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    ‖kernelProj h w‖ < 11 / 2 := by
  have hle := linfty_opNorm_kernelProj_le hh hw
  have hnum : (0 : ℝ) < 17 * ((h : ℝ) + w) - 6 := by
    have hr : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have wr : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hden : (0 : ℝ) < 6 * (h * w : ℝ) := by positivity
  have hneg : 1 / (h * w : ℝ) - 17 * ((h : ℝ) + w) / (6 * (h * w : ℝ)) =
      -(17 * ((h : ℝ) + w) - 6) / (6 * (h * w : ℝ)) := by ring
  have hlt : -(17 * ((h : ℝ) + w) - 6) / (6 * (h * w : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden
  linarith

end Papers.arxiv_2310_15279
