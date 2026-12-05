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

public import Papers.arxiv_2310_15279.SpectralEigenvalues

import Papers.arxiv_2310_15279.KernelProjFormula
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 69-Relation Formula for the Shifted Normal Inverse (Table 3)

Explicit coherent-configuration expansion for `A⁻¹ = (M + (2n / 3) K)⁻¹` (Table 3, of Dukes and
Nimegeers, `arXiv:2310.15279v3`), proved under standard
Lean axioms:

- `aInvTable3Coeff`, `aInvCoeff`, `aInvTable3Coeff_val_eq`, `aInvCoeff_val_eq`: the 69 exact
  polynomial coefficients (`0`-indexed matching `edgeRelIdx`).
- `shiftedNormalMatrix_inv_eq_sum_edgeRelAdj`: expansion of `(M + (2n / 3) K)⁻¹` in the
  69-relation basis of `sudokuAdjacencyAlgebra h w`.
- `shiftedNormalMatrix_inv_apply`: entrywise formula `aInvCoeff h w (edgeRelIdx e f) / (144 n^3)`.
- `shiftedNormalMatrix_inv_eq_table3`: Table 3 identity
  `9 n^3 A⁻¹ + (5 / 16) J = ∑ r, aInvTable3Coeff h w r • edgeRelAdj h w r`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Exact 69-relation polynomial coefficients for `A⁻¹` (Table 3) -/

/-- Exact Table 3 coefficient of `9 * n^3 * A⁻¹ + (5 / 16) * J` on
relation `r : Fin 69` (`n = h * w`). -/
noncomputable def aInvTable3Coeff (h w : ℕ) (r : Fin 69) : ℝ :=
  let hr : ℝ := h; let wr : ℝ := w; let n : ℝ := hr * wr
  match r.1 with
  | 0 => 9 * n ^ 2 + hr + wr | 1 | 3 | 4 => hr + wr
  | 2 | 5 | 16 | 18 | 38 | 42 | 46 | 50 => wr
  | 6 | 7 | 32 | 34 | 39 | 43 | 54 | 58 => hr
  | 8 | 20 | 36 | 40 | 44 | 48 | 52 | 56 | 60 => 0
  | 9 | 12 => -9 * n / 2 + wr + 1 | 10 | 13 => wr + 1
  | 11 | 14 | 23 | 26 | 28 | 30 => 1 | 15 => 9 * n ^ 2 + n + wr
  | 17 => n + wr | 19 | 35 | 47 | 51 | 55 | 59 => n
  | 21 | 24 => -9 * n / 2 + hr + 1 | 22 | 25 => hr + 1 | 27 | 29 => -7 * n / 2 + 1
  | 31 => 9 * n ^ 2 + n + hr | 33 => n + hr | 37 | 41 => -9 * n / 2 + hr + wr
  | 45 | 49 => -9 * n * wr / 2 + n + wr | 53 | 57 => -9 * n * hr / 2 + n + hr
  | 61 => 9 * n ^ 2 + n + hr + wr - 1 | 62 => hr + wr - 1 | 63 => n + wr - 1
  | 64 => wr - 1 | 65 => n + hr - 1 | 66 => hr - 1 | 67 => n - 1 | _ => -1

/-- Definitional expansion of `aInvTable3Coeff`. -/
lemma aInvTable3Coeff_def (h w : ℕ) (r : Fin 69) :
    aInvTable3Coeff h w r =
      let hr : ℝ := h; let wr : ℝ := w; let n : ℝ := hr * wr
      match r.1 with
      | 0 => 9 * n ^ 2 + hr + wr | 1 | 3 | 4 => hr + wr
      | 2 | 5 | 16 | 18 | 38 | 42 | 46 | 50 => wr
      | 6 | 7 | 32 | 34 | 39 | 43 | 54 | 58 => hr
      | 8 | 20 | 36 | 40 | 44 | 48 | 52 | 56 | 60 => 0
      | 9 | 12 => -9 * n / 2 + wr + 1 | 10 | 13 => wr + 1
      | 11 | 14 | 23 | 26 | 28 | 30 => 1 | 15 => 9 * n ^ 2 + n + wr
      | 17 => n + wr | 19 | 35 | 47 | 51 | 55 | 59 => n
      | 21 | 24 => -9 * n / 2 + hr + 1 | 22 | 25 => hr + 1 | 27 | 29 => -7 * n / 2 + 1
      | 31 => 9 * n ^ 2 + n + hr | 33 => n + hr | 37 | 41 => -9 * n / 2 + hr + wr
      | 45 | 49 => -9 * n * wr / 2 + n + wr | 53 | 57 => -9 * n * hr / 2 + n + hr
      | 61 => 9 * n ^ 2 + n + hr + wr - 1 | 62 => hr + wr - 1 | 63 => n + wr - 1
      | 64 => wr - 1 | 65 => n + hr - 1 | 66 => hr - 1 | 67 => n - 1 | _ => -1 := by rfl

/-- Cleared-denominator coefficient `144 * (h * w)^3 * A⁻¹(e, f)` on relation `r : Fin 69`. -/
noncomputable def aInvCoeff (h w : ℕ) (r : Fin 69) : ℝ :=
  16 * aInvTable3Coeff h w r - 5

/-- Definitional expansion of `aInvCoeff`. -/
lemma aInvCoeff_def (h w : ℕ) (r : Fin 69) :
    aInvCoeff h w r = 16 * aInvTable3Coeff h w r - 5 := by rfl

private noncomputable def aInvTable3At (h w n : ℕ) : ℝ :=
  let hr : ℝ := h; let wr : ℝ := w; let n' : ℝ := hr * wr
  match n with
  | 0 => 9 * n' ^ 2 + hr + wr | 1 | 3 | 4 => hr + wr
  | 2 | 5 | 16 | 18 | 38 | 42 | 46 | 50 => wr
  | 6 | 7 | 32 | 34 | 39 | 43 | 54 | 58 => hr
  | 8 | 20 | 36 | 40 | 44 | 48 | 52 | 56 | 60 => 0
  | 9 | 12 => -9 * n' / 2 + wr + 1 | 10 | 13 => wr + 1
  | 11 | 14 | 23 | 26 | 28 | 30 => 1 | 15 => 9 * n' ^ 2 + n' + wr
  | 17 => n' + wr | 19 | 35 | 47 | 51 | 55 | 59 => n'
  | 21 | 24 => -9 * n' / 2 + hr + 1 | 22 | 25 => hr + 1 | 27 | 29 => -7 * n' / 2 + 1
  | 31 => 9 * n' ^ 2 + n' + hr | 33 => n' + hr | 37 | 41 => -9 * n' / 2 + hr + wr
  | 45 | 49 => -9 * n' * wr / 2 + n' + wr | 53 | 57 => -9 * n' * hr / 2 + n' + hr
  | 61 => 9 * n' ^ 2 + n' + hr + wr - 1 | 62 => hr + wr - 1 | 63 => n' + wr - 1
  | 64 => wr - 1 | 65 => n' + hr - 1 | 66 => hr - 1 | 67 => n' - 1 | _ => -1

private lemma aInvTable3Coeff_eq_at (h w : ℕ) (r : Fin 69) :
    aInvTable3Coeff h w r = aInvTable3At h w r.1 := rfl

private lemma aInvCoeff_eq_at (h w : ℕ) (r : Fin 69) :
    aInvCoeff h w r = 16 * aInvTable3At h w r.1 - 5 := rfl

private lemma aInvTable3At_val_eq (h w : ℕ) :
    aInvTable3At h w 0 = 9 * ((h : ℝ) * w) ^ 2 + h + w ∧
    aInvTable3At h w 1 = (h : ℝ) + w ∧
    aInvTable3At h w 2 = (w : ℝ) ∧
    aInvTable3At h w 3 = (h : ℝ) + w ∧
    aInvTable3At h w 4 = (h : ℝ) + w ∧
    aInvTable3At h w 5 = (w : ℝ) ∧
    aInvTable3At h w 6 = (h : ℝ) ∧
    aInvTable3At h w 7 = (h : ℝ) ∧
    aInvTable3At h w 8 = 0 ∧
    aInvTable3At h w 9 = -9 * ((h : ℝ) * w) / 2 + w + 1 ∧
    aInvTable3At h w 10 = (w : ℝ) + 1 ∧
    aInvTable3At h w 11 = 1 ∧
    aInvTable3At h w 12 = -9 * ((h : ℝ) * w) / 2 + w + 1 ∧
    aInvTable3At h w 13 = (w : ℝ) + 1 ∧
    aInvTable3At h w 14 = 1 ∧
    aInvTable3At h w 15 = 9 * ((h : ℝ) * w) ^ 2 + h * w + w ∧
    aInvTable3At h w 16 = (w : ℝ) ∧
    aInvTable3At h w 17 = (h : ℝ) * w + w ∧
    aInvTable3At h w 18 = (w : ℝ) ∧
    aInvTable3At h w 19 = (h : ℝ) * w ∧
    aInvTable3At h w 20 = 0 ∧
    aInvTable3At h w 21 = -9 * ((h : ℝ) * w) / 2 + h + 1 ∧
    aInvTable3At h w 22 = (h : ℝ) + 1 ∧
    aInvTable3At h w 23 = 1 ∧
    aInvTable3At h w 24 = -9 * ((h : ℝ) * w) / 2 + h + 1 ∧
    aInvTable3At h w 25 = (h : ℝ) + 1 ∧
    aInvTable3At h w 26 = 1 ∧
    aInvTable3At h w 27 = -7 * ((h : ℝ) * w) / 2 + 1 ∧
    aInvTable3At h w 28 = 1 ∧
    aInvTable3At h w 29 = -7 * ((h : ℝ) * w) / 2 + 1 ∧
    aInvTable3At h w 30 = 1 ∧
    aInvTable3At h w 31 = 9 * ((h : ℝ) * w) ^ 2 + h * w + h ∧
    aInvTable3At h w 32 = (h : ℝ) ∧
    aInvTable3At h w 33 = (h : ℝ) * w + h ∧
    aInvTable3At h w 34 = (h : ℝ) ∧
    aInvTable3At h w 35 = (h : ℝ) * w ∧
    aInvTable3At h w 36 = 0 ∧
    aInvTable3At h w 37 = -9 * ((h : ℝ) * w) / 2 + h + w ∧
    aInvTable3At h w 38 = (w : ℝ) ∧
    aInvTable3At h w 39 = (h : ℝ) ∧
    aInvTable3At h w 40 = 0 ∧
    aInvTable3At h w 41 = -9 * ((h : ℝ) * w) / 2 + h + w ∧
    aInvTable3At h w 42 = (w : ℝ) ∧
    aInvTable3At h w 43 = (h : ℝ) ∧
    aInvTable3At h w 44 = 0 ∧
    aInvTable3At h w 45 = -9 * ((h : ℝ) * w) * w / 2 + h * w + w ∧
    aInvTable3At h w 46 = (w : ℝ) ∧
    aInvTable3At h w 47 = (h : ℝ) * w ∧
    aInvTable3At h w 48 = 0 ∧
    aInvTable3At h w 49 = -9 * ((h : ℝ) * w) * w / 2 + h * w + w ∧
    aInvTable3At h w 50 = (w : ℝ) ∧
    aInvTable3At h w 51 = (h : ℝ) * w ∧
    aInvTable3At h w 52 = 0 ∧
    aInvTable3At h w 53 = -9 * ((h : ℝ) * w) * h / 2 + h * w + h ∧
    aInvTable3At h w 54 = (h : ℝ) ∧
    aInvTable3At h w 55 = (h : ℝ) * w ∧
    aInvTable3At h w 56 = 0 ∧
    aInvTable3At h w 57 = -9 * ((h : ℝ) * w) * h / 2 + h * w + h ∧
    aInvTable3At h w 58 = (h : ℝ) ∧
    aInvTable3At h w 59 = (h : ℝ) * w ∧
    aInvTable3At h w 60 = 0 ∧
    aInvTable3At h w 61 = 9 * ((h : ℝ) * w) ^ 2 + h * w + h + w - 1 ∧
    aInvTable3At h w 62 = (h : ℝ) + w - 1 ∧
    aInvTable3At h w 63 = (h : ℝ) * w + w - 1 ∧
    aInvTable3At h w 64 = (w : ℝ) - 1 ∧
    aInvTable3At h w 65 = (h : ℝ) * w + h - 1 ∧
    aInvTable3At h w 66 = (h : ℝ) - 1 ∧
    aInvTable3At h w 67 = (h : ℝ) * w - 1 ∧
    aInvTable3At h w 68 = -1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lookup lemma evaluating `aInvTable3Coeff h w r` for any `r : Fin 69` by matching on `r.1`. -/
lemma aInvTable3Coeff_val_eq (h w : ℕ) (r : Fin 69) :
    aInvTable3Coeff h w r = aInvTable3Coeff h w ⟨r.1, r.2⟩ := rfl

private lemma fin2_val_zero : (0 : Fin 2).1 = 0 := by rfl
private lemma fin2_val_one : (1 : Fin 2).1 = 1 := by rfl
private lemma fin3_val_zero : (0 : Fin 3).1 = 0 := by rfl
private lemma fin3_val_one : (1 : Fin 3).1 = 1 := by rfl
private lemma fin3_val_two : (2 : Fin 3).1 = 2 := by rfl
private lemma fin4_val_zero : (0 : Fin 4).1 = 0 := by rfl
private lemma fin4_val_one : (1 : Fin 4).1 = 1 := by rfl
private lemma fin4_val_two : (2 : Fin 4).1 = 2 := by rfl
private lemma fin4_val_three : (3 : Fin 4).1 = 3 := by rfl

private lemma fin2_one_ne : ((1 : Fin 2) = 0) = False := eq_false (by decide)
private lemma fin3_one_ne : ((1 : Fin 3) = 0) = False := eq_false (by decide)
private lemma fin3_two_ne : ((2 : Fin 3) = 0) = False := eq_false (by decide)
private lemma fin4_one_ne : ((1 : Fin 4) = 0) = False := eq_false (by decide)
private lemma fin4_two_ne : ((2 : Fin 4) = 0) = False := eq_false (by decide)
private lemma fin4_three_ne : ((3 : Fin 4) = 0) = False := eq_false (by decide)

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  Fin.forall_fin_two.mpr ⟨h0, h1⟩
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> [exact h0; exact h1; exact h2]
private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

private lemma c_eq_congr (c : Fin 69 → ℝ) {m n : ℕ} (hm : m < 69) (hn : n < 69) (h : m = n) :
    c ⟨m, hm⟩ = c ⟨n, hn⟩ :=
  congrArg c (Fin.ext h)

/-! ### Action of `relMat (aInvCoeff h w)` on `ker(M)`, transposition, and `M` -/

private lemma aInvMat_mulVec_on_ker {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    ∀ v, normalMatrix h w *ᵥ v = 0 →
      relMat (h := h) (w := w) (aInvCoeff h w) *ᵥ v = (216 * (h * w : ℝ) ^ 2) • v := by
  refine relMat_mulVec_of_gen (aInvCoeff h w) (216 * (h * w : ℝ) ^ 2)
    (relMat_mulVec_kerVecRow hh hw _ _ ?_ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecCol hh hw _ _ ?_ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecSym hh hw _ _ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecBox hh hw _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecRowBundle hh _ _ ?_ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecColBundle hw _ _ ?_ ?_ ?_ ?_ ?_)
  all_goals try refine forall_fin2 ?_ ?_
  all_goals try refine forall_fin2 ?_ ?_
  all_goals try refine forall_fin3 ?_ ?_ ?_
  all_goals try refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals (
    repeat (first
      | simp_rw [eq_self_iff_true] | simp_rw [fin2_one_ne]
      | simp_rw [fin3_one_ne] | simp_rw [fin3_two_ne]
      | simp_rw [fin4_one_ne] | simp_rw [fin4_two_ne] | simp_rw [fin4_three_ne]
      | simp_rw [and_true] | simp_rw [true_and] | simp_rw [and_false] | simp_rw [false_and]
      | simp_rw [ite_true] | simp_rw [ite_false]
      | simp_rw [fin2_val_zero] | simp_rw [fin2_val_one]
      | simp_rw [fin3_val_zero] | simp_rw [fin3_val_one] | simp_rw [fin3_val_two]
      | simp_rw [fin4_val_zero] | simp_rw [fin4_val_one]
      | simp_rw [fin4_val_two] | simp_rw [fin4_val_three])
    simp only [aInvCoeff_eq_at, Fin.coe_ofNat_eq_mod]; norm_num only
    simp only [aInvTable3At_val_eq]; ring)

private lemma transpose_aInvMat (h w : ℕ) :
    (relMat (h := h) (w := w) (aInvCoeff h w))ᵀ = relMat (aInvCoeff h w) := by
  refine transpose_relMat_of_swap ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try refine forall_fin2 ?_ ?_
  all_goals try refine forall_fin2 ?_ ?_
  all_goals try refine forall_fin3 ?_ ?_ ?_
  all_goals try refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals (
    repeat (first
      | simp_rw [fin2_val_zero] | simp_rw [fin2_val_one]
      | simp_rw [fin3_val_zero] | simp_rw [fin3_val_one] | simp_rw [fin3_val_two]
      | simp_rw [fin4_val_zero] | simp_rw [fin4_val_one]
      | simp_rw [fin4_val_two] | simp_rw [fin4_val_three])
    simp only [aInvCoeff_eq_at]; norm_num only; simp only [aInvTable3At_val_eq])

private lemma sum_boxCells_fst {h w : ℕ} (ℓ : Fin (h * w)) (g : Fin (h * w) → ℝ) :
    ∑ p ∈ boxCells ℓ, g p.1 = (w : ℝ) * ∑ i ∈ rowsInBundle h (boxRowBundle ℓ), g i := by
  rw [sum_boxCells_prod]
  have h1 : ∀ i, (∑ _j ∈ colsInBundle w (boxColBundle ℓ), g i) = (w : ℝ) * g i := fun i ↦ by
    rw [Finset.sum_const, card_colsInBundle, nsmul_eq_mul]
  simp_rw [h1, ← Finset.mul_sum]

private lemma sum_boxCells_snd {h w : ℕ} (ℓ : Fin (h * w)) (g : Fin (h * w) → ℝ) :
    ∑ p ∈ boxCells ℓ, g p.2 = (h : ℝ) * ∑ j ∈ colsInBundle w (boxColBundle ℓ), g j := by
  rw [sum_boxCells_prod, Finset.sum_comm]
  have h1 : ∀ j, (∑ _i ∈ rowsInBundle h (boxRowBundle ℓ), g j) = (h : ℝ) * g j := fun j ↦ by
    rw [Finset.sum_const, card_rowsInBundle, nsmul_eq_mul]
  simp_rw [h1, ← Finset.mul_sum]

private lemma aInvMat_mul_normalMatrix_rc {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (e : SudokuEdge h w) (i₂ j₂ : Fin (h * w)) :
    (relMat (h := h) (w := w) (aInvCoeff h w) * normalMatrix h w) e (.rc i₂ j₂) =
      ((144 * (h * w : ℝ) ^ 3) • (1 : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) -
        (12 * (h * w : ℝ)) • relMat (h := h) (w := w) (kCoeff h w)) e (.rc i₂ j₂) := by
  have hn : 1 ≤ h * w := Nat.mul_pos hh hw
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, relMat_apply]
  rw [mul_normalMatrix_rc]
  rcases e with ⟨i₁, j₁⟩ | ⟨i₁, k₁⟩ | ⟨j₁, k₁⟩ | ⟨ℓ₁, k₁⟩
  · simp only [relMat_apply, edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rc_cs,
      edgeRelIdx_rc_bs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, SudokuEdge.rc.injEq, boxRel_eq_ite, boxRowBundle_sudokuBox,
      boxColBundle_sudokuBox]
    rcases rowRel_cases i₁ i₂ with ⟨hi, hrb, hr⟩ | ⟨hi, hrb, hr⟩ | ⟨hi, hrb, hr⟩ <;>
      rcases colRel_cases j₁ j₂ with ⟨hj, hcb, hc⟩ | ⟨hj, hcb, hc⟩ | ⟨hj, hcb, hc⟩ <;>
      (simp only [hr, hc]; simp only [hi, hj, hrb, hcb, ite_true, ite_false, and_self, and_false,
        false_and, fin3_val_zero, fin3_val_one, fin3_val_two, fin4_val_zero, fin4_val_one,
        fin4_val_two, fin4_val_three, aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_rs_rc, edgeRelIdx_rs_rs, edgeRelIdx_rs_cs,
      edgeRelIdx_rs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_eqBit hn k₁ (fun s ↦ aInvCoeff h w ⟨15 + 2 * (rowRel i₁ i₂).1 + s.1, by omega⟩),
      sum_eqBit hn k₁ (fun s ↦ aInvCoeff h w ⟨27 + s.1, by omega⟩),
      sum_eqBit hn k₁ (fun s ↦ aInvCoeff h w
        ⟨45 + 2 * (eqBit (rowBundle i₁) (boxRowBundle (sudokuBox i₂ j₂))).1 + s.1, by omega⟩)]
    simp only [boxRowBundle_sudokuBox]
    rcases rowRel_cases i₁ i₂ with ⟨_, hrb, hr⟩ | ⟨_, hrb, hr⟩ | ⟨_, hrb, hr⟩ <;>
      (simp only [hr]; (try simp_rw [eqBit_eq_zero hrb]); (try simp_rw [eqBit_eq_one hrb])
       simp only [Nat.cast_mul, fin2_val_zero, fin2_val_one, fin3_val_zero, fin3_val_one,
         fin3_val_two, aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_cs,
      edgeRelIdx_cs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_eqBit hn k₁ (fun s ↦ aInvCoeff h w ⟨29 + s.1, by omega⟩),
      sum_eqBit hn k₁ (fun s ↦ aInvCoeff h w ⟨31 + 2 * (colRel j₁ j₂).1 + s.1, by omega⟩),
      sum_eqBit hn k₁ (fun s ↦ aInvCoeff h w
        ⟨53 + 2 * (eqBit (colBundle j₁) (boxColBundle (sudokuBox i₂ j₂))).1 + s.1, by omega⟩)]
    simp only [boxColBundle_sudokuBox]
    rcases colRel_cases j₁ j₂ with ⟨_, hcb, hc⟩ | ⟨_, hcb, hc⟩ | ⟨_, hcb, hc⟩ <;>
      (simp only [hc]; (try simp_rw [eqBit_eq_zero hcb]); (try simp_rw [eqBit_eq_one hcb])
       simp only [Nat.cast_mul, fin2_val_zero, fin2_val_one, fin3_val_zero, fin3_val_one,
         fin3_val_two, aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_cs,
      edgeRelIdx_bs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_eqBit hn k₁ (fun s ↦
        aInvCoeff h w ⟨49 + 2 * (eqBit (boxRowBundle ℓ₁) (rowBundle i₂)).1 + s.1, by omega⟩),
      sum_eqBit hn k₁ (fun s ↦
        aInvCoeff h w ⟨57 + 2 * (eqBit (boxColBundle ℓ₁) (colBundle j₂)).1 + s.1, by omega⟩),
      sum_eqBit hn k₁ (fun s ↦
        aInvCoeff h w ⟨61 + 2 * (boxRel ℓ₁ (sudokuBox i₂ j₂)).1 + s.1, by omega⟩)]
    simp only [boxRel_eq_ite, boxRowBundle_sudokuBox, boxColBundle_sudokuBox]
    by_cases h1 : boxRowBundle ℓ₁ = rowBundle i₂ <;>
      by_cases h2 : boxColBundle ℓ₁ = colBundle j₂ <;>
      ((try simp_rw [eqBit_eq_zero h1]); (try simp_rw [eqBit_eq_one h1])
       (try simp_rw [eqBit_eq_zero h2]); (try simp_rw [eqBit_eq_one h2])
       simp only [h1, h2, Nat.cast_mul, ite_true, ite_false, fin2_val_zero, fin2_val_one,
         fin4_val_zero, fin4_val_one, fin4_val_two, fin4_val_three, aInvCoeff_eq_at]
       norm_num only; simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)

private lemma aInvMat_mul_normalMatrix_rs {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (e : SudokuEdge h w) (i₂ k₂ : Fin (h * w)) :
    (relMat (h := h) (w := w) (aInvCoeff h w) * normalMatrix h w) e (.rs i₂ k₂) =
      ((144 * (h * w : ℝ) ^ 3) • (1 : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) -
        (12 * (h * w : ℝ)) • relMat (h := h) (w := w) (kCoeff h w)) e (.rs i₂ k₂) := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, relMat_apply]
  rw [mul_normalMatrix_rs]
  rcases e with ⟨i₁, j₁⟩ | ⟨i₁, k₁⟩ | ⟨j₁, k₁⟩ | ⟨ℓ₁, k₁⟩
  · simp only [relMat_apply, edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rc_cs,
      edgeRelIdx_rc_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_colRel hh hw j₁ (fun b ↦ aInvCoeff h w ⟨3 * (rowRel i₁ i₂).1 + b.1, by omega⟩),
      sum_colRel hh hw j₁ (fun b ↦ aInvCoeff h w ⟨21 + b.1, by omega⟩),
      sum_boxRel_sudokuBox_right hh (sudokuBox i₁ j₁) i₂
        (fun b ↦ aInvCoeff h w ⟨37 + b.1, by omega⟩)]
    simp only [boxRowBundle_sudokuBox]
    rcases rowRel_cases i₁ i₂ with ⟨_, hrb, hr⟩ | ⟨_, hrb, hr⟩ | ⟨_, hrb, hr⟩ <;>
      (simp only [hr, hrb, ite_true, ite_false, fin3_val_zero, fin3_val_one, fin3_val_two,
         fin4_val_zero, fin4_val_one, fin4_val_two, fin4_val_three, aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_rs_rc, edgeRelIdx_rs_rs, edgeRelIdx_rs_cs,
      edgeRelIdx_rs_bs, SudokuEdge.rs.injEq]
    have hsum1 : ∑ _j : Fin (h * w), aInvCoeff h w ⟨12 + (rowRel i₁ i₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w ⟨12 + (rowRel i₁ i₂).1, by omega⟩ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hsum2 : ∑ _j : Fin (h * w), aInvCoeff h w ⟨27 + (eqBit k₁ k₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w ⟨27 + (eqBit k₁ k₂).1, by omega⟩ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hsum3 : ∑ j : Fin (h * w), aInvCoeff h w
          ⟨45 + 2 * (eqBit (rowBundle i₁) (boxRowBundle (sudokuBox i₂ j))).1 +
            (eqBit k₁ k₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w
          ⟨45 + 2 * (eqBit (rowBundle i₁) (rowBundle i₂)).1 + (eqBit k₁ k₂).1, by omega⟩ := by
      rw [show (∑ j : Fin (h * w), aInvCoeff h w ⟨45 + 2 * (eqBit (rowBundle i₁)
              (boxRowBundle (sudokuBox i₂ j))).1 + (eqBit k₁ k₂).1, by omega⟩) =
            ∑ _j : Fin (h * w), aInvCoeff h w ⟨45 + 2 * (eqBit (rowBundle i₁) (rowBundle i₂)).1 +
              (eqBit k₁ k₂).1, by omega⟩ from
          Finset.sum_congr rfl fun j _ ↦
            c_eq_congr (aInvCoeff h w) _ _ (by simp [boxRowBundle_sudokuBox]),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [hsum1, hsum2, hsum3]
    rcases rowRel_cases i₁ i₂ with ⟨hi, hrb, hr⟩ | ⟨hi, hrb, hr⟩ | ⟨hi, hrb, hr⟩ <;>
      by_cases hk : k₁ = k₂ <;>
      (simp only [hr]; (try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       (try simp_rw [eqBit_eq_zero hrb]); (try simp_rw [eqBit_eq_one hrb])
       simp only [hi, hk, ite_true, ite_false, and_self, and_false, false_and,
         fin2_val_zero, fin2_val_one, fin3_val_zero, fin3_val_one, fin3_val_two,
         aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_cs,
      edgeRelIdx_cs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_colRel hh hw j₁ (fun b ↦ aInvCoeff h w ⟨24 + b.1, by omega⟩),
      sum_colRel hh hw j₁ (fun b ↦ aInvCoeff h w ⟨31 + 2 * b.1 + (eqBit k₁ k₂).1, by omega⟩)]
    have hsb : ∑ j : Fin (h * w), aInvCoeff h w
        ⟨53 + 2 * (eqBit (colBundle j₁) (boxColBundle (sudokuBox i₂ j))).1 +
          (eqBit k₁ k₂).1, by omega⟩ =
        ∑ j : Fin (h * w), aInvCoeff h w
          ⟨53 + 2 * (eqBit (colBundle j₁) (colBundle j)).1 + (eqBit k₁ k₂).1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦
        c_eq_congr (aInvCoeff h w) _ _ (by simp [boxColBundle_sudokuBox])
    rw [hsb, sum_eqBit_colBundle hh (colBundle j₁)
      (fun v ↦ aInvCoeff h w ⟨53 + 2 * v.1 + (eqBit k₁ k₂).1, by omega⟩)]
    by_cases hk : k₁ = k₂ <;>
      ((try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       simp only [fin2_val_zero, fin2_val_one, fin3_val_zero, fin3_val_one, fin3_val_two,
         aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_cs,
      edgeRelIdx_bs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_boxRel_sudokuBox_right hh ℓ₁ i₂ (fun b ↦ aInvCoeff h w ⟨41 + b.1, by omega⟩),
      sum_eqBit_colBundle hh (boxColBundle ℓ₁)
        (fun v ↦ aInvCoeff h w ⟨57 + 2 * v.1 + (eqBit k₁ k₂).1, by omega⟩),
      sum_boxRel_sudokuBox_right hh ℓ₁ i₂
        (fun b ↦ aInvCoeff h w ⟨61 + 2 * b.1 + (eqBit k₁ k₂).1, by omega⟩)]
    by_cases hrb : boxRowBundle ℓ₁ = rowBundle i₂ <;> by_cases hk : k₁ = k₂ <;>
      ((try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       (try simp_rw [eqBit_eq_zero hrb]); (try simp_rw [eqBit_eq_one hrb])
       simp only [hrb, ite_true, ite_false, fin2_val_zero, fin2_val_one, fin4_val_zero,
         fin4_val_one, fin4_val_two, fin4_val_three, aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)

private lemma aInvMat_mul_normalMatrix_cs {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (e : SudokuEdge h w) (j₂ k₂ : Fin (h * w)) :
    (relMat (h := h) (w := w) (aInvCoeff h w) * normalMatrix h w) e (.cs j₂ k₂) =
      ((144 * (h * w : ℝ) ^ 3) • (1 : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) -
        (12 * (h * w : ℝ)) • relMat (h := h) (w := w) (kCoeff h w)) e (.cs j₂ k₂) := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, relMat_apply]
  rw [mul_normalMatrix_cs]
  rcases e with ⟨i₁, j₁⟩ | ⟨i₁, k₁⟩ | ⟨j₁, k₁⟩ | ⟨ℓ₁, k₁⟩
  · simp only [relMat_apply, edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rc_cs,
      edgeRelIdx_rc_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_rowRel hh hw i₁ (fun a ↦ aInvCoeff h w ⟨3 * a.1 + (colRel j₁ j₂).1, by omega⟩),
      sum_rowRel hh hw i₁ (fun a ↦ aInvCoeff h w ⟨9 + a.1, by omega⟩),
      sum_boxRel_sudokuBox_left hw (sudokuBox i₁ j₁) j₂
        (fun b ↦ aInvCoeff h w ⟨37 + b.1, by omega⟩)]
    simp only [boxColBundle_sudokuBox]
    rcases colRel_cases j₁ j₂ with ⟨_, hcb, hc⟩ | ⟨_, hcb, hc⟩ | ⟨_, hcb, hc⟩ <;>
      (simp only [hc, hcb, ite_true, ite_false, fin3_val_zero, fin3_val_one, fin3_val_two,
         fin4_val_zero, fin4_val_one, fin4_val_two, fin4_val_three, aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_rs_rc, edgeRelIdx_rs_rs, edgeRelIdx_rs_cs,
      edgeRelIdx_rs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_rowRel hh hw i₁ (fun a ↦ aInvCoeff h w ⟨12 + a.1, by omega⟩),
      sum_rowRel hh hw i₁ (fun a ↦ aInvCoeff h w ⟨15 + 2 * a.1 + (eqBit k₁ k₂).1, by omega⟩)]
    have hsb : ∑ i : Fin (h * w), aInvCoeff h w
        ⟨45 + 2 * (eqBit (rowBundle i₁) (boxRowBundle (sudokuBox i j₂))).1 +
          (eqBit k₁ k₂).1, by omega⟩ =
        ∑ i : Fin (h * w), aInvCoeff h w
          ⟨45 + 2 * (eqBit (rowBundle i₁) (rowBundle i)).1 + (eqBit k₁ k₂).1, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦
        c_eq_congr (aInvCoeff h w) _ _ (by simp [boxRowBundle_sudokuBox])
    rw [hsb, sum_eqBit_rowBundle hw (rowBundle i₁)
      (fun u ↦ aInvCoeff h w ⟨45 + 2 * u.1 + (eqBit k₁ k₂).1, by omega⟩)]
    by_cases hk : k₁ = k₂ <;>
      ((try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       simp only [fin2_val_zero, fin2_val_one, fin3_val_zero, fin3_val_one, fin3_val_two,
         aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_cs,
      edgeRelIdx_cs_bs, SudokuEdge.cs.injEq]
    have hsum1 : ∑ _i : Fin (h * w), aInvCoeff h w ⟨24 + (colRel j₁ j₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w ⟨24 + (colRel j₁ j₂).1, by omega⟩ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hsum2 : ∑ _i : Fin (h * w), aInvCoeff h w ⟨29 + (eqBit k₁ k₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w ⟨29 + (eqBit k₁ k₂).1, by omega⟩ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hsum3 : ∑ i : Fin (h * w), aInvCoeff h w
          ⟨53 + 2 * (eqBit (colBundle j₁) (boxColBundle (sudokuBox i j₂))).1 +
            (eqBit k₁ k₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w
          ⟨53 + 2 * (eqBit (colBundle j₁) (colBundle j₂)).1 + (eqBit k₁ k₂).1, by omega⟩ := by
      rw [show (∑ i : Fin (h * w), aInvCoeff h w ⟨53 + 2 * (eqBit (colBundle j₁)
              (boxColBundle (sudokuBox i j₂))).1 + (eqBit k₁ k₂).1, by omega⟩) =
            ∑ _i : Fin (h * w), aInvCoeff h w ⟨53 + 2 * (eqBit (colBundle j₁) (colBundle j₂)).1 +
              (eqBit k₁ k₂).1, by omega⟩ from
          Finset.sum_congr rfl fun i _ ↦
            c_eq_congr (aInvCoeff h w) _ _ (by simp [boxColBundle_sudokuBox]),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [hsum1, hsum2, hsum3]
    rcases colRel_cases j₁ j₂ with ⟨hj, hcb, hc⟩ | ⟨hj, hcb, hc⟩ | ⟨hj, hcb, hc⟩ <;>
      by_cases hk : k₁ = k₂ <;>
      (simp only [hc]; (try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       (try simp_rw [eqBit_eq_zero hcb]); (try simp_rw [eqBit_eq_one hcb])
       simp only [hj, hk, ite_true, ite_false, and_self, and_false, false_and,
         fin2_val_zero, fin2_val_one, fin3_val_zero, fin3_val_one, fin3_val_two,
         aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_cs,
      edgeRelIdx_bs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    rw [sum_boxRel_sudokuBox_left hw ℓ₁ j₂ (fun b ↦ aInvCoeff h w ⟨41 + b.1, by omega⟩),
      sum_eqBit_rowBundle hw (boxRowBundle ℓ₁)
        (fun u ↦ aInvCoeff h w ⟨49 + 2 * u.1 + (eqBit k₁ k₂).1, by omega⟩),
      sum_boxRel_sudokuBox_left hw ℓ₁ j₂
        (fun b ↦ aInvCoeff h w ⟨61 + 2 * b.1 + (eqBit k₁ k₂).1, by omega⟩)]
    by_cases hcb : boxColBundle ℓ₁ = colBundle j₂ <;> by_cases hk : k₁ = k₂ <;>
      ((try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       (try simp_rw [eqBit_eq_zero hcb]); (try simp_rw [eqBit_eq_one hcb])
       simp only [hcb, ite_true, ite_false, fin2_val_zero, fin2_val_one, fin4_val_zero,
         fin4_val_one, fin4_val_two, fin4_val_three, aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)

private lemma aInvMat_mul_normalMatrix_bs {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (e : SudokuEdge h w) (ℓ₂ k₂ : Fin (h * w)) :
    (relMat (h := h) (w := w) (aInvCoeff h w) * normalMatrix h w) e (.bs ℓ₂ k₂) =
      ((144 * (h * w : ℝ) ^ 3) • (1 : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) -
        (12 * (h * w : ℝ)) • relMat (h := h) (w := w) (kCoeff h w)) e (.bs ℓ₂ k₂) := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, relMat_apply]
  rw [mul_normalMatrix_bs]
  rcases e with ⟨i₁, j₁⟩ | ⟨i₁, k₁⟩ | ⟨j₁, k₁⟩ | ⟨ℓ₁, k₁⟩
  · simp only [relMat_apply, edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rc_cs,
      edgeRelIdx_rc_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    have h2 : ∑ p ∈ boxCells ℓ₂, aInvCoeff h w ⟨9 + (rowRel i₁ p.1).1, by omega⟩ =
        (w : ℝ) * ∑ i ∈ rowsInBundle h (boxRowBundle ℓ₂),
          aInvCoeff h w ⟨9 + (rowRel i₁ i).1, by omega⟩ :=
      sum_boxCells_fst ℓ₂ (fun i ↦ aInvCoeff h w ⟨9 + (rowRel i₁ i).1, by omega⟩)
    have h3 : ∑ p ∈ boxCells ℓ₂, aInvCoeff h w ⟨21 + (colRel j₁ p.2).1, by omega⟩ =
        (h : ℝ) * ∑ j ∈ colsInBundle w (boxColBundle ℓ₂),
          aInvCoeff h w ⟨21 + (colRel j₁ j).1, by omega⟩ :=
      sum_boxCells_snd ℓ₂ (fun j ↦ aInvCoeff h w ⟨21 + (colRel j₁ j).1, by omega⟩)
    rw [sum_boxCells_prod, h2, h3,
      Finset.sum_congr rfl fun i _ ↦ sum_colRel_inBundle hw j₁ (boxColBundle ℓ₂)
        (fun b ↦ aInvCoeff h w ⟨3 * (rowRel i₁ i).1 + b.1, by omega⟩),
      sum_rowRel_inBundle hh i₁ (boxRowBundle ℓ₂) (fun a ↦ aInvCoeff h w ⟨9 + a.1, by omega⟩),
      sum_colRel_inBundle hw j₁ (boxColBundle ℓ₂) (fun b ↦ aInvCoeff h w ⟨21 + b.1, by omega⟩)]
    simp only [boxRel_eq_ite, boxRowBundle_sudokuBox, boxColBundle_sudokuBox]
    by_cases h1 : rowBundle i₁ = boxRowBundle ℓ₂ <;>
      by_cases h2c : colBundle j₁ = boxColBundle ℓ₂
    · simp only [h1, h2c, ↓reduceIte, fin3_val_zero, fin3_val_one, add_zero]
      rw [sum_rowRel_inBundle hh i₁ (boxRowBundle ℓ₂) (fun a ↦ aInvCoeff h w ⟨3 * a.1, by omega⟩ +
        ((w : ℝ) - 1) * aInvCoeff h w ⟨3 * a.1 + 1, by omega⟩)]
      simp only [h1, ↓reduceIte, fin3_val_zero, fin3_val_one, fin4_val_zero, aInvCoeff_eq_at]
      norm_num only; simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring
    · simp only [h1, h2c, ↓reduceIte, fin3_val_two]
      rw [sum_rowRel_inBundle hh i₁ (boxRowBundle ℓ₂)
        (fun a ↦ (w : ℝ) * aInvCoeff h w ⟨3 * a.1 + 2, by omega⟩)]
      simp only [h1, ↓reduceIte, fin3_val_zero, fin3_val_one, fin4_val_one, aInvCoeff_eq_at]
      norm_num only; simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring
    · simp only [h1, h2c, ↓reduceIte, fin3_val_zero, fin3_val_one, add_zero]
      rw [sum_rowRel_inBundle hh i₁ (boxRowBundle ℓ₂) (fun a ↦ aInvCoeff h w ⟨3 * a.1, by omega⟩ +
        ((w : ℝ) - 1) * aInvCoeff h w ⟨3 * a.1 + 1, by omega⟩)]
      simp only [h1, ↓reduceIte, fin3_val_two, fin4_val_two, aInvCoeff_eq_at]
      norm_num only; simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring
    · simp only [h1, h2c, ↓reduceIte, fin3_val_two]
      rw [sum_rowRel_inBundle hh i₁ (boxRowBundle ℓ₂)
        (fun a ↦ (w : ℝ) * aInvCoeff h w ⟨3 * a.1 + 2, by omega⟩)]
      simp only [h1, ↓reduceIte, fin3_val_two, fin4_val_three, aInvCoeff_eq_at]
      norm_num only; simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring
  · simp only [relMat_apply, edgeRelIdx_rs_rc, edgeRelIdx_rs_rs, edgeRelIdx_rs_cs,
      edgeRelIdx_rs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    have h1 : ∑ p ∈ boxCells ℓ₂, aInvCoeff h w ⟨12 + (rowRel i₁ p.1).1, by omega⟩ =
        (w : ℝ) * ∑ i ∈ rowsInBundle h (boxRowBundle ℓ₂),
          aInvCoeff h w ⟨12 + (rowRel i₁ i).1, by omega⟩ :=
      sum_boxCells_fst ℓ₂ (fun i ↦ aInvCoeff h w ⟨12 + (rowRel i₁ i).1, by omega⟩)
    have h2 : ∑ p ∈ boxCells ℓ₂,
          aInvCoeff h w ⟨15 + 2 * (rowRel i₁ p.1).1 + (eqBit k₁ k₂).1, by omega⟩ =
        (w : ℝ) * ∑ i ∈ rowsInBundle h (boxRowBundle ℓ₂),
          aInvCoeff h w ⟨15 + 2 * (rowRel i₁ i).1 + (eqBit k₁ k₂).1, by omega⟩ :=
      sum_boxCells_fst ℓ₂
        (fun i ↦ aInvCoeff h w ⟨15 + 2 * (rowRel i₁ i).1 + (eqBit k₁ k₂).1, by omega⟩)
    have h3 : ∑ _p ∈ boxCells ℓ₂, aInvCoeff h w ⟨27 + (eqBit k₁ k₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w ⟨27 + (eqBit k₁ k₂).1, by omega⟩ := by
      rw [Finset.sum_const, card_boxCells, nsmul_eq_mul, Nat.cast_mul]
    rw [h1, h2, h3,
      sum_rowRel_inBundle hh i₁ (boxRowBundle ℓ₂) (fun a ↦ aInvCoeff h w ⟨12 + a.1, by omega⟩),
      sum_rowRel_inBundle hh i₁ (boxRowBundle ℓ₂)
        (fun a ↦ aInvCoeff h w ⟨15 + 2 * a.1 + (eqBit k₁ k₂).1, by omega⟩)]
    by_cases h1c : rowBundle i₁ = boxRowBundle ℓ₂ <;> by_cases hk : k₁ = k₂ <;>
      ((try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       (try simp_rw [eqBit_eq_zero h1c]); (try simp_rw [eqBit_eq_one h1c])
       simp only [h1c, ite_true, ite_false, fin2_val_zero, fin2_val_one, fin3_val_zero,
         fin3_val_one, fin3_val_two, aInvCoeff_eq_at]
       norm_num only; simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_cs,
      edgeRelIdx_cs_bs, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
    have h1 : ∑ p ∈ boxCells ℓ₂, aInvCoeff h w ⟨24 + (colRel j₁ p.2).1, by omega⟩ =
        (h : ℝ) * ∑ j ∈ colsInBundle w (boxColBundle ℓ₂),
          aInvCoeff h w ⟨24 + (colRel j₁ j).1, by omega⟩ :=
      sum_boxCells_snd ℓ₂ (fun j ↦ aInvCoeff h w ⟨24 + (colRel j₁ j).1, by omega⟩)
    have h2 : ∑ _p ∈ boxCells ℓ₂, aInvCoeff h w ⟨29 + (eqBit k₁ k₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w ⟨29 + (eqBit k₁ k₂).1, by omega⟩ := by
      rw [Finset.sum_const, card_boxCells, nsmul_eq_mul, Nat.cast_mul]
    have h3 : ∑ p ∈ boxCells ℓ₂,
          aInvCoeff h w ⟨31 + 2 * (colRel j₁ p.2).1 + (eqBit k₁ k₂).1, by omega⟩ =
        (h : ℝ) * ∑ j ∈ colsInBundle w (boxColBundle ℓ₂),
          aInvCoeff h w ⟨31 + 2 * (colRel j₁ j).1 + (eqBit k₁ k₂).1, by omega⟩ :=
      sum_boxCells_snd ℓ₂
        (fun j ↦ aInvCoeff h w ⟨31 + 2 * (colRel j₁ j).1 + (eqBit k₁ k₂).1, by omega⟩)
    rw [h1, h2, h3,
      sum_colRel_inBundle hw j₁ (boxColBundle ℓ₂) (fun b ↦ aInvCoeff h w ⟨24 + b.1, by omega⟩),
      sum_colRel_inBundle hw j₁ (boxColBundle ℓ₂)
        (fun b ↦ aInvCoeff h w ⟨31 + 2 * b.1 + (eqBit k₁ k₂).1, by omega⟩)]
    by_cases h2c : colBundle j₁ = boxColBundle ℓ₂ <;> by_cases hk : k₁ = k₂ <;>
      ((try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       (try simp_rw [eqBit_eq_zero h2c]); (try simp_rw [eqBit_eq_one h2c])
       simp only [h2c, ite_true, ite_false, fin2_val_zero, fin2_val_one, fin3_val_zero,
         fin3_val_one, fin3_val_two, aInvCoeff_eq_at]
       norm_num only; simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)
  · simp only [relMat_apply, edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_cs,
      edgeRelIdx_bs_bs]
    have hrc : ∑ p ∈ boxCells ℓ₂, aInvCoeff h w
          ⟨41 + (boxRel ℓ₁ (sudokuBox p.1 p.2)).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w ⟨41 + (boxRel ℓ₁ ℓ₂).1, by omega⟩ := by
      rw [show ∑ p ∈ boxCells ℓ₂,
            aInvCoeff h w ⟨41 + (boxRel ℓ₁ (sudokuBox p.1 p.2)).1, by omega⟩ =
          ∑ _p ∈ boxCells ℓ₂, aInvCoeff h w ⟨41 + (boxRel ℓ₁ ℓ₂).1, by omega⟩ from
          Finset.sum_congr rfl fun p hp ↦
            c_eq_congr (aInvCoeff h w) _ _ (by rw [mem_boxCells_iff.mp hp]),
        Finset.sum_const, card_boxCells, nsmul_eq_mul, Nat.cast_mul]
    have hrs : ∑ p ∈ boxCells ℓ₂, aInvCoeff h w
          ⟨49 + 2 * (eqBit (boxRowBundle ℓ₁) (rowBundle p.1)).1 + (eqBit k₁ k₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w
          ⟨49 + 2 * (eqBit (boxRowBundle ℓ₁) (boxRowBundle ℓ₂)).1 + (eqBit k₁ k₂).1,
            by omega⟩ := by
      rw [show ∑ p ∈ boxCells ℓ₂, aInvCoeff h w
            ⟨49 + 2 * (eqBit (boxRowBundle ℓ₁) (rowBundle p.1)).1 + (eqBit k₁ k₂).1, by omega⟩ =
          ∑ _p ∈ boxCells ℓ₂, aInvCoeff h w
            ⟨49 + 2 * (eqBit (boxRowBundle ℓ₁) (boxRowBundle ℓ₂)).1 + (eqBit k₁ k₂).1, by omega⟩
          from Finset.sum_congr rfl fun p hp ↦
            c_eq_congr (aInvCoeff h w) _ _
              (by rw [(sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hp)).1]),
        Finset.sum_const, card_boxCells, nsmul_eq_mul, Nat.cast_mul]
    have hcs : ∑ p ∈ boxCells ℓ₂, aInvCoeff h w
          ⟨57 + 2 * (eqBit (boxColBundle ℓ₁) (colBundle p.2)).1 + (eqBit k₁ k₂).1, by omega⟩ =
        (h * w : ℝ) * aInvCoeff h w
          ⟨57 + 2 * (eqBit (boxColBundle ℓ₁) (boxColBundle ℓ₂)).1 + (eqBit k₁ k₂).1,
            by omega⟩ := by
      rw [show ∑ p ∈ boxCells ℓ₂, aInvCoeff h w
            ⟨57 + 2 * (eqBit (boxColBundle ℓ₁) (colBundle p.2)).1 + (eqBit k₁ k₂).1, by omega⟩ =
          ∑ _p ∈ boxCells ℓ₂, aInvCoeff h w
            ⟨57 + 2 * (eqBit (boxColBundle ℓ₁) (boxColBundle ℓ₂)).1 + (eqBit k₁ k₂).1, by omega⟩
          from Finset.sum_congr rfl fun p hp ↦
            c_eq_congr (aInvCoeff h w) _ _
              (by rw [(sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hp)).2]),
        Finset.sum_const, card_boxCells, nsmul_eq_mul, Nat.cast_mul]
    rw [hrc, hrs, hcs]
    simp only [boxRel_eq_ite, SudokuEdge.bs.injEq]
    have hbox_iff : ℓ₁ = ℓ₂ ↔
        boxRowBundle ℓ₁ = boxRowBundle ℓ₂ ∧ boxColBundle ℓ₁ = boxColBundle ℓ₂ :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hr, hc⟩ ↦ Fin.ext (by
        have h1' : ℓ₁.1 / h = ℓ₂.1 / h := by simpa [val_boxRowBundle] using congrArg Fin.val hr
        have h2' : ℓ₁.1 % h = ℓ₂.1 % h := by simpa [val_boxColBundle] using congrArg Fin.val hc
        rw [← Nat.div_add_mod ℓ₁.1 h, ← Nat.div_add_mod ℓ₂.1 h, h1', h2'])⟩
    simp only [hbox_iff]
    by_cases h1 : boxRowBundle ℓ₁ = boxRowBundle ℓ₂ <;>
      by_cases h2 : boxColBundle ℓ₁ = boxColBundle ℓ₂ <;> by_cases hk : k₁ = k₂ <;>
      ((try simp_rw [eqBit_eq_zero hk]); (try simp_rw [eqBit_eq_one hk])
       (try simp_rw [eqBit_eq_zero h1]); (try simp_rw [eqBit_eq_one h1])
       (try simp_rw [eqBit_eq_zero h2]); (try simp_rw [eqBit_eq_one h2])
       simp only [h1, h2, hk, ite_true, ite_false, and_self, and_false, false_and, fin2_val_zero,
         fin2_val_one, fin4_val_zero, fin4_val_one, fin4_val_two, fin4_val_three,
         aInvCoeff_eq_at]; norm_num only
       simp only [aInvTable3At_val_eq, kCoeff_val_eq]; ring)

private lemma aInvMat_mul_normalMatrix {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    relMat (h := h) (w := w) (aInvCoeff h w) * normalMatrix h w =
      (144 * (h * w : ℝ) ^ 3) • (1 : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) -
        (12 * (h * w : ℝ)) • relMat (h := h) (w := w) (kCoeff h w) := by
  ext e f
  rcases f with ⟨i₂, j₂⟩ | ⟨i₂, k₂⟩ | ⟨j₂, k₂⟩ | ⟨ℓ₂, k₂⟩
  · exact aInvMat_mul_normalMatrix_rc hh hw e i₂ j₂
  · exact aInvMat_mul_normalMatrix_rs hh hw e i₂ k₂
  · exact aInvMat_mul_normalMatrix_cs hh hw e j₂ k₂
  · exact aInvMat_mul_normalMatrix_bs hh hw e ℓ₂ k₂

/-! ### Exact 69-relation formula for `A⁻¹ = (M + (2n / 3) K)⁻¹` (Table 3) -/

/-- Exact expansion of `(M + (2n / 3) K)⁻¹` in the 69-relation basis of
`sudokuAdjacencyAlgebra h w` for `h, w ≥ 2`. -/
theorem shiftedNormalMatrix_inv_eq_sum_edgeRelAdj {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    (shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ =
      (1 / (144 * (h * w : ℝ) ^ 3)) • ∑ r : Fin 69, aInvCoeff h w r • edgeRelAdj h w r := by
  have hn0 : (h * w : ℝ) ≠ 0 := by positivity
  have h144 : (144 * (h * w : ℝ) ^ 3) ≠ 0 := by positivity
  rw [← relMat_eq_sum_edgeRelAdj]
  let Ainv : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
    (1 / (144 * (h * w : ℝ) ^ 3)) • relMat (aInvCoeff h w)
  have hMA : normalMatrix h w * Ainv = 1 - kernelProj h w := by
    have hMA0 : normalMatrix h w * relMat (h := h) (w := w) (aInvCoeff h w) =
        (144 * (h * w : ℝ) ^ 3) • (1 : Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ) -
          (12 * (h * w : ℝ)) • relMat (kCoeff h w) := by
      have ht := congrArg Matrix.transpose (aInvMat_mul_normalMatrix (h := h) (w := w)
        (by omega) (by omega))
      simpa [Matrix.transpose_mul, transpose_normalMatrix, transpose_aInvMat, transpose_kMat]
        using ht
    rw [show Ainv = (1 / (144 * (h * w : ℝ) ^ 3)) • relMat (aInvCoeff h w) from rfl,
      Matrix.mul_smul, hMA0, smul_sub, smul_smul, smul_smul, one_div_mul_cancel h144, one_smul,
      kernelProj_eq_sum_edgeRelAdj hh hw, ← relMat_eq_sum_edgeRelAdj]
    congr 2; field_simp [hn0]; ring
  have hKA : kernelProj h w * Ainv = (3 / (2 * (h * w : ℝ))) • kernelProj h w := by
    have hAK : Ainv * kernelProj h w = (3 / (2 * (h * w : ℝ))) • kernelProj h w := by
      apply Matrix.toLin'.injective; refine LinearMap.ext fun u ↦ ?_
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      have hker : normalMatrix h w *ᵥ (kernelProj h w *ᵥ u) = 0 := by
        rw [Matrix.mulVec_mulVec, normalMatrix_mul_kernelProj, Matrix.zero_mulVec]
      rw [show Ainv = (1 / (144 * (h * w : ℝ) ^ 3)) • relMat (aInvCoeff h w) from rfl,
        Matrix.smul_mulVec, aInvMat_mulVec_on_ker (by omega) (by omega) _ hker, smul_smul]
      congr 1; field_simp [hn0]; ring
    have ht := congrArg Matrix.transpose hAK
    simpa [Ainv, Matrix.transpose_mul, transpose_kernelProj, transpose_aInvMat] using ht
  refine Matrix.inv_eq_right_inv ?_
  rw [shiftedNormalMatrix_def, add_mul, Matrix.smul_mul, hMA, hKA, smul_smul,
    show 2 * (h * w : ℝ) / 3 * (3 / (2 * (h * w : ℝ))) = 1 by field_simp [hn0],
    one_smul, sub_add_cancel]

/-- Entrywise 69-relation formula for `(M + (2n / 3) K)⁻¹` for `h, w ≥ 2`. -/
theorem shiftedNormalMatrix_inv_apply {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (e f : SudokuEdge h w) :
    (shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ e f =
      aInvCoeff h w (edgeRelIdx e f) / (144 * (h * w : ℝ) ^ 3) := by
  rw [shiftedNormalMatrix_inv_eq_sum_edgeRelAdj hh hw, ← relMat_eq_sum_edgeRelAdj,
    Matrix.smul_apply, relMat_apply, smul_eq_mul, one_div, mul_comm, div_eq_mul_inv]

/-- Table 3: `9 n^3 A⁻¹ + (5 / 16) J` expands in the 69-relation basis
with coefficients `aInvTable3Coeff h w r`. -/
theorem shiftedNormalMatrix_inv_eq_table3 {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    (9 * (h * w : ℝ) ^ 3) • (shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ +
        (5 / 16 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      ∑ r : Fin 69, aInvTable3Coeff h w r • edgeRelAdj h w r := by
  have hn0 : (h * w : ℝ) ≠ 0 := by positivity
  rw [← relMat_eq_sum_edgeRelAdj]; ext e f
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    shiftedNormalMatrix_inv_apply hh hw, relMat_apply, aInvCoeff_def]
  field_simp [hn0]; ring

end Papers.arxiv_2310_15279
