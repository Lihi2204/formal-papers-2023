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

import Papers.arxiv_2310_15279.GraphDecomp
import Papers.arxiv_2310_15279.InverseFormula
import Papers.arxiv_2310_15279.InverseNormBounds
import Papers.arxiv_2310_15279.RelationCalculus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Fractional Sudoku Completion Threshold (Lemma 5.4, Prop 5.5, Theorem 1.1, Figure 1)

Formalizes the main perturbation bounds and the `1 / 101` fractional completion threshold of Dukes
and Nimegeers (`arXiv:2310.15279v3`), together with an explicit non-vacuity witness and the
`(2, 3)` illustration of Figure 1, under standard Lean axioms:

- `linfty_opNorm_kPrime_le` and `linfty_opNorm_kPrime_asymptotic` (Lemma 5.4): explicit and
  asymptotic `ℓ_∞` norm bounds for `K'`.
- `linfty_opNorm_inv_mul_deltaA_le` and `linfty_opNorm_inv_mul_deltaA_asymptotic`
  (Proposition 5.5): explicit and asymptotic `ℓ_∞` norm bounds for
  `A⁻¹ * ΔA` at shift `η = 2 n / 3`.
- `hasFractionalSudokuCompletion_of_epsDense_le` (`h, w ≥ 9`, `0 ≤ ε ≤ 1 / 101`), `thm_main`
  (Theorem 1.1), and `thm_main_nonvacuous_witness`: for every `ε < 1 / 101`,
  every `ε`-dense partial Sudoku of type `(h, w)` with sufficiently large `h` and `w` admits a
  fractional completion, witnessed jointly on a non-empty `(102, 102)` partial Sudoku.
- `figFracSudExampleS`, `isPartialSudoku_figFracSudExampleS`, `figFracSudExampleCompletion`,
  `isSudokuCompletion_figFracSudExample`, and `hasFractionalSudokuCompletion_figFracSudExampleS`
  (Figure 1): the `(2, 3)` partial Sudoku with three pre-filled
  entries and an explicit completion.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix Matrix.Norms.Operator

private lemma exists_nonneg_shift_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℝ, 0 ≤ a ∧ (n : ℝ) = 2 + a := by
  refine ⟨(n : ℝ) - 2, ?_, by ring⟩
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ### Lemma 5.4 -/

/-- Explicit `ℓ_∞` operator-norm bound for the zeroed-residual-column kernel perturbation `K'` of
an `ε`-dense partial Sudoku of type `(h, w)` with `h, w ≥ 2`. -/
theorem linfty_opNorm_kPrime_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hdense : IsEpsDenseSudoku ε S) :
    ‖kPrime S‖ ≤ (11 / 2) * ε + ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) := by
  have hrhs_nonneg :
      0 ≤ (11 / 2) * ε + ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) := by
    positivity
  refine (linfty_opNorm_le_iff (kPrime S) hrhs_nonneg).mpr fun e ↦ ?_
  have hrow := sum_abs_kernelProjRestrict_row_le hh hw
    (edgeSubsetSparsity_compl_residual hdense hε) e
  rw [← kPrime_def S] at hrow
  have hmax : max ε (max ε ε) = ε := by simp
  rw [hmax] at hrow
  have hterm_nonneg : 0 ≤ ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) := by
    positivity
  split_ifs at hrow <;> linarith

private lemma one_le_linfty_opNorm_kernelProj {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    1 ≤ ‖kernelProj h w‖ := by
  rw [linfty_opNorm_kernelProj_eq hh hw]
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  have hn0 : (h : ℝ) * w ≠ 0 := by positivity
  have hden : (0 : ℝ) < 6 * ((h : ℝ) * w) ^ 2 := by positivity
  have hnum : 0 ≤ 27 * (h : ℝ) ^ 2 * w ^ 2 - 17 * (h : ℝ) ^ 2 * w - 17 * (h : ℝ) * w ^ 2 -
      5 * (h : ℝ) * w + 12 * (h : ℝ) + 12 * (w : ℝ) - 9 := by
    rw [hh_eq, hw_eq]; ring_nf; positivity
  have hdiff :
      11 / 2 - 17 * ((h : ℝ) + w) / (6 * ((h : ℝ) * w)) +
          (-5 * ((h : ℝ) * w) + 12 * ((h : ℝ) + w) - 9) / (6 * ((h : ℝ) * w) ^ 2) - 1 =
        (27 * (h : ℝ) ^ 2 * w ^ 2 - 17 * (h : ℝ) ^ 2 * w - 17 * (h : ℝ) * w ^ 2 -
          5 * (h : ℝ) * w + 12 * (h : ℝ) + 12 * (w : ℝ) - 9) / (6 * ((h : ℝ) * w) ^ 2) := by
    field_simp [hn0]; ring
  linarith [div_nonneg hnum hden.le]

private lemma eleven_halves_sub_linfty_opNorm_kernelProj_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    11 / 2 - ‖kernelProj h w‖ ≤
      17 * ((h : ℝ) + w) / (6 * (h * w : ℝ)) + 1 / (h * w : ℝ) := by
  rw [linfty_opNorm_kernelProj_eq hh hw]
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  have hn0 : (h : ℝ) * w ≠ 0 := by positivity
  have hden : (0 : ℝ) < 6 * ((h : ℝ) * w) ^ 2 := by positivity
  have hnum : 0 ≤ (h : ℝ) * w + 12 * (h : ℝ) + 12 * (w : ℝ) - 9 := by
    rw [hh_eq, hw_eq]; ring_nf; positivity
  have hdiff :
      17 * ((h : ℝ) + w) / (6 * ((h : ℝ) * w)) + 1 / ((h : ℝ) * w) -
        (11 / 2 - (11 / 2 - 17 * ((h : ℝ) + w) / (6 * ((h : ℝ) * w)) +
          (-5 * ((h : ℝ) * w) + 12 * ((h : ℝ) + w) - 9) / (6 * ((h : ℝ) * w) ^ 2))) =
        ((h : ℝ) * w + 12 * (h : ℝ) + 12 * (w : ℝ) - 9) / (6 * ((h : ℝ) * w) ^ 2) := by
    field_simp [hn0]; ring
  linarith [div_nonneg hnum hden.le]

private lemma add_div_mul_le_two_div {h w H : ℕ} (hH : 1 ≤ H) (hh : H ≤ h) (hw : H ≤ w) :
    ((h : ℝ) + w) / (h * w : ℝ) ≤ 2 / (H : ℝ) := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (lt_of_lt_of_le hH hh)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (lt_of_lt_of_le hH hw)
  have hHr : (H : ℝ) ≤ h := by exact_mod_cast hh
  have hWr : (H : ℝ) ≤ w := by exact_mod_cast hw
  have hsplit : ((h : ℝ) + w) / ((h : ℝ) * w) = 1 / (w : ℝ) + 1 / (h : ℝ) := by
    field_simp [hh_pos.ne', hw_pos.ne']
  have h1 : 1 / (w : ℝ) ≤ 1 / (H : ℝ) := one_div_le_one_div_of_le hH_pos hWr
  have h2 : 1 / (h : ℝ) ≤ 1 / (H : ℝ) := one_div_le_one_div_of_le hH_pos hHr
  have hsum : 1 / (H : ℝ) + 1 / (H : ℝ) = 2 / (H : ℝ) := by ring
  linarith

private lemma one_div_mul_le_one_div {h w H : ℕ} (hH : 1 ≤ H) (hh : H ≤ h) (hw : H ≤ w) :
    1 / (h * w : ℝ) ≤ 1 / (H : ℝ) := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hle : (H : ℝ) ≤ (h : ℝ) * w := by
    have h1 : H ≤ h * w := le_trans hh (Nat.le_mul_of_pos_right h (lt_of_lt_of_le hH hw))
    exact_mod_cast h1
  exact one_div_le_one_div_of_le hH_pos hle

/-- Asymptotic `ℓ_∞` operator-norm bound `‖K'‖ ≤ (ε + δ) ‖K‖` for `ε`-dense partial Sudokus of
sufficiently large box dimensions `h` and `w`. -/
theorem linfty_opNorm_kPrime_asymptotic :
    ∀ ε : ℝ, 0 ≤ ε → ∀ δ : ℝ, 0 < δ → ∃ H : ℕ, ∀ h w : ℕ, H ≤ h → H ≤ w →
      ∀ S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)),
        IsEpsDenseSudoku ε S → ‖kPrime S‖ ≤ (ε + δ) * ‖kernelProj h w‖ := by
  intro ε hε δ hδ
  let C : ℝ := 20 * ε / 3 + 7 / 6
  let H : ℕ := max 2 (Nat.floor (C / δ) + 1)
  have hC : 0 < C := by positivity
  refine ⟨H, fun h w hh hw S hdense ↦ ?_⟩
  have hh2 : 2 ≤ h := le_trans (le_max_left _ _) hh
  have hw2 : 2 ≤ w := le_trans (le_max_left _ _) hw
  have hH_pos : 1 ≤ H := le_trans (by omega) (le_max_left 2 _)
  have hH_lt : C / δ < (H : ℝ) := by
    have h1 : C / δ < ((Nat.floor (C / δ) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (C / δ)
    have h2 : ((Nat.floor (C / δ) + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.floor (C / δ) + 1)
    linarith
  have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hC_div_le : C / (H : ℝ) ≤ δ := by
    rw [div_le_iff₀ hH_posR]
    have hmul := (div_lt_iff₀ hδ).mp hH_lt
    linarith
  have hkP := linfty_opNorm_kPrime_le hh2 hw2 hε hdense
  have hKdiff := eleven_halves_sub_linfty_opNorm_kernelProj_le hh2 hw2
  have hKge := one_le_linfty_opNorm_kernelProj hh2 hw2
  have hhw1 := add_div_mul_le_two_div hH_pos hh hw
  have hhw2 := one_div_mul_le_one_div hH_pos hh hw
  have hgap1 : ε * (11 / 2 - ‖kernelProj h w‖) ≤
      ε * (17 * ((h : ℝ) + w) / (6 * (h * w : ℝ)) + 1 / (h * w : ℝ)) :=
    mul_le_mul_of_nonneg_left hKdiff hε
  have hrewrite :
      ε * (17 * ((h : ℝ) + w) / (6 * (h * w : ℝ)) + 1 / (h * w : ℝ)) +
          ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) =
        (17 * ε / 6 + 1 / 2) * (((h : ℝ) + w) / (h * w : ℝ)) +
          (ε + 1 / 6) * (1 / (h * w : ℝ)) := by
    ring
  have hterm1 : (17 * ε / 6 + 1 / 2) * (((h : ℝ) + w) / (h * w : ℝ)) ≤
      (17 * ε / 6 + 1 / 2) * (2 / (H : ℝ)) :=
    mul_le_mul_of_nonneg_left hhw1 (by positivity)
  have hterm2 : (ε + 1 / 6) * (1 / (h * w : ℝ)) ≤ (ε + 1 / 6) * (1 / (H : ℝ)) :=
    mul_le_mul_of_nonneg_left hhw2 (by positivity)
  have hsumC :
      (17 * ε / 6 + 1 / 2) * (2 / (H : ℝ)) + (ε + 1 / 6) * (1 / (H : ℝ)) = C / (H : ℝ) := by
    dsimp only [C]; ring
  have hδK : δ ≤ δ * ‖kernelProj h w‖ := by nlinarith
  linarith

/-! ### Proposition 5.5 -/

/-- Explicit `ℓ_∞` operator-norm bound for `A⁻¹ * ΔA` at shift `η = 2 n / 3` on an `ε`-dense
partial Sudoku of type `(h, w)` with `h, w ≥ 2`. -/
theorem linfty_opNorm_inv_mul_deltaA_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hdense : IsEpsDenseSudoku ε S) :
    ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ *
        deltaA h w (2 * (h * w : ℝ) / 3) S‖ ≤
      (101 / 2) * ε + ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) := by
  have hn_pos : (0 : ℝ) < (h * w : ℝ) := by positivity
  have hη : 2 * (h * w : ℝ) / 3 ≠ 0 := by positivity
  rw [shiftedNormalMatrix_inv_mul_deltaA_eq hh hw hη S]
  have hAinv : ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹‖ ≤
      15 / (4 * (h * w : ℝ)) := (linfty_opNorm_shiftedNormalMatrix_inv_lt hh hw).le
  have hΔM : ‖normalMatrixDelta S‖ ≤ 12 * ε * (h * w : ℝ) := by
    simpa [Nat.cast_mul] using
      linfty_opNorm_normalMatrixDelta_le_of_epsDense (by omega) (by omega) hdense
  have hmul : ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ * normalMatrixDelta S‖ ≤
      45 * ε := by
    calc ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ * normalMatrixDelta S‖
        ≤ ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹‖ * ‖normalMatrixDelta S‖ :=
          Matrix.linfty_opNorm_mul _ _
      _ ≤ (15 / (4 * (h * w : ℝ))) * (12 * ε * (h * w : ℝ)) :=
          mul_le_mul hAinv hΔM (norm_nonneg _) (by positivity)
      _ = 45 * ε := by field_simp [hn_pos.ne']; ring
  have hkP := linfty_opNorm_kPrime_le hh hw hε hdense
  have htri := norm_add_le
    ((shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ * normalMatrixDelta S) (kPrime S)
  linarith

/-- Asymptotic `ℓ_∞` operator-norm bound `‖A⁻¹ * ΔA‖ < 101 ε / 2 + δ` at shift `η = 2 n / 3` for
`ε`-dense partial Sudokus of sufficiently large box dimensions `h` and `w`. -/
theorem linfty_opNorm_inv_mul_deltaA_asymptotic :
    ∀ ε : ℝ, 0 ≤ ε → ∀ δ : ℝ, 0 < δ → ∃ H : ℕ, ∀ h w : ℕ, H ≤ h → H ≤ w →
      ∀ S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)),
        IsEpsDenseSudoku ε S →
        ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ *
            deltaA h w (2 * (h * w : ℝ) / 3) S‖ < 101 * ε / 2 + δ := by
  intro ε hε δ hδ
  let H : ℕ := max 2 (Nat.floor (7 / (6 * δ)) + 1)
  refine ⟨H, fun h w hh hw S hdense ↦ ?_⟩
  have hh2 : 2 ≤ h := le_trans (le_max_left _ _) hh
  have hw2 : 2 ≤ w := le_trans (le_max_left _ _) hw
  have hH_pos : 1 ≤ H := le_trans (by omega) (le_max_left 2 _)
  have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hH_lt : 7 / (6 * δ) < (H : ℝ) := by
    have h1 : 7 / (6 * δ) < ((Nat.floor (7 / (6 * δ)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (7 / (6 * δ))
    have h2 : ((Nat.floor (7 / (6 * δ)) + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.floor (7 / (6 * δ)) + 1)
    linarith
  have h76_lt : 7 / (6 * (H : ℝ)) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ (show (0 : ℝ) < 6 * δ by positivity)).mp hH_lt
    linarith
  have hhw1 := add_div_mul_le_two_div hH_pos hh hw
  have hhw2 := one_div_mul_le_one_div hH_pos hh hw
  have hrem :
      ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) ≤ 7 / (6 * (H : ℝ)) := by
    have h1 : ((h : ℝ) + w) / (2 * (h * w : ℝ)) =
        (1 / 2) * (((h : ℝ) + w) / (h * w : ℝ)) := by ring
    have h2 : 1 / (6 * (h * w : ℝ)) = (1 / 6) * (1 / (h * w : ℝ)) := by ring
    have h3 : (1 / 2) * (2 / (H : ℝ)) + (1 / 6) * (1 / (H : ℝ)) = 7 / (6 * (H : ℝ)) := by ring
    linarith
  have hle := linfty_opNorm_inv_mul_deltaA_le hh2 hw2 hε hdense
  linarith

/-! ### Theorem 1.1 (`\label{thm:main}`, `< 1 / 101` density threshold) -/

private lemma shiftedNormalMatrix_inv_diag_ge {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (e : SudokuEdge h w) :
    1 / (h * w : ℝ) ≤ (shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ e e := by
  rw [shiftedNormalMatrix_inv_apply hh hw e e]
  have hn_pos : (0 : ℝ) < (h * w : ℝ) := by positivity
  have hden : (0 : ℝ) < 144 * (h * w : ℝ) ^ 3 := by positivity
  rw [div_le_div_iff₀ hn_pos hden]
  have hhr : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hwr : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hmul : 4 ≤ (h : ℝ) * w := by nlinarith
  have hmain : 144 * ((h : ℝ) * w) ^ 2 ≤ aInvCoeff h w (edgeRelIdx e e) := by
    cases e with
    | rc i j =>
      have hidx : edgeRelIdx (SudokuEdge.rc i j) (SudokuEdge.rc i j) = ⟨0, by omega⟩ := by
        ext; simp [edgeRelIdx_rc_rc, rowRel_self, colRel_self]
      rw [hidx, aInvCoeff_def, aInvTable3Coeff_def]
      change 144 * ((h : ℝ) * w) ^ 2 ≤ 16 * (9 * ((h : ℝ) * w) ^ 2 + h + w) - 5
      linarith
    | rs i k =>
      have hidx : edgeRelIdx (SudokuEdge.rs i k) (SudokuEdge.rs i k) = ⟨15, by omega⟩ := by
        ext; simp [edgeRelIdx_rs_rs, rowRel_self, eqBit_self]
      rw [hidx, aInvCoeff_def, aInvTable3Coeff_def]
      change 144 * ((h : ℝ) * w) ^ 2 ≤ 16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + w) - 5
      linarith
    | cs j k =>
      have hidx : edgeRelIdx (SudokuEdge.cs j k) (SudokuEdge.cs j k) = ⟨31, by omega⟩ := by
        ext; simp [edgeRelIdx_cs_cs, colRel_self, eqBit_self]
      rw [hidx, aInvCoeff_def, aInvTable3Coeff_def]
      change 144 * ((h : ℝ) * w) ^ 2 ≤ 16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + h) - 5
      linarith
    | bs ℓ k =>
      have hidx : edgeRelIdx (SudokuEdge.bs ℓ k) (SudokuEdge.bs ℓ k) = ⟨61, by omega⟩ := by
        ext; simp [edgeRelIdx_bs_bs, boxRel_self, eqBit_self]
      rw [hidx, aInvCoeff_def, aInvTable3Coeff_def]
      change 144 * ((h : ℝ) * w) ^ 2 ≤ 16 * (9 * ((h : ℝ) * w) ^ 2 + h * w + h + w - 1) - 5
      linarith
  nlinarith

private lemma linfty_opNorm_inv_mul_deltaA_le_half {h w : ℕ} (hh : 9 ≤ h) (hw : 9 ≤ w)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 101)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))} (hdense : IsEpsDenseSudoku ε S) :
    ‖(shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3))⁻¹ *
        deltaA h w (2 * (h * w : ℝ) / 3) S‖ ≤ 1 / 2 := by
  have hh2 : 2 ≤ h := by omega
  have hw2 : 2 ≤ w := by omega
  have hn_pos : (0 : ℝ) < (h * w : ℝ) := by positivity
  have hη : 2 * (h * w : ℝ) / 3 ≠ 0 := by positivity
  set A := shiftedNormalMatrix h w (2 * (h * w : ℝ) / 3)
  rw [shiftedNormalMatrix_inv_mul_deltaA_eq hh2 hw2 hη S]
  refine (linfty_opNorm_le_iff (A⁻¹ * normalMatrixDelta S + kPrime S) (by norm_num)).mpr fun e ↦ ?_
  have hAinv : ‖A⁻¹‖ ≤ 15 / (4 * (h * w : ℝ)) :=
    (linfty_opNorm_shiftedNormalMatrix_inv_lt hh2 hw2).le
  have hΔM : ‖normalMatrixDelta S‖ ≤ 12 * ε * (h * w : ℝ) := by
    simpa [Nat.cast_mul] using
      linfty_opNorm_normalMatrixDelta_le_of_epsDense (by omega) (by omega) hdense
  have hsplit_row :
      ∑ f : SudokuEdge h w, |(A⁻¹ * normalMatrixDelta S + kPrime S) e f| ≤
        (∑ f : SudokuEdge h w, |(A⁻¹ * normalMatrixDelta S) e f|) +
          ∑ f : SudokuEdge h w, |kPrime S e f| := by
    calc ∑ f : SudokuEdge h w, |(A⁻¹ * normalMatrixDelta S + kPrime S) e f|
        ≤ ∑ f : SudokuEdge h w, (|(A⁻¹ * normalMatrixDelta S) e f| + |kPrime S e f|) :=
          Finset.sum_le_sum fun f _ ↦ by
            rw [Matrix.add_apply]; exact abs_add_le _ _
      _ = (∑ f : SudokuEdge h w, |(A⁻¹ * normalMatrixDelta S) e f|) +
          ∑ f : SudokuEdge h w, |kPrime S e f| := Finset.sum_add_distrib
  have hkP_row := sum_abs_kernelProjRestrict_row_le hh2 hw2
    (edgeSubsetSparsity_compl_residual hdense hε0) e
  rw [← kPrime_def S, show max ε (max ε ε) = ε by simp] at hkP_row
  by_cases he : e ∈ residualEdgeFinset S
  · have hnotin : e ∉ Finset.univ \ residualEdgeFinset S := by simp [he]
    simp only [hnotin, ↓reduceIte, add_zero] at hkP_row
    have hmul_row : ∑ f : SudokuEdge h w, |(A⁻¹ * normalMatrixDelta S) e f| ≤ 45 * ε := by
      calc ∑ f : SudokuEdge h w, |(A⁻¹ * normalMatrixDelta S) e f|
          ≤ ‖A⁻¹ * normalMatrixDelta S‖ := row_sum_abs_le_linfty_opNorm _ e
        _ ≤ ‖A⁻¹‖ * ‖normalMatrixDelta S‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ (15 / (4 * (h * w : ℝ))) * (12 * ε * (h * w : ℝ)) :=
            mul_le_mul hAinv hΔM (norm_nonneg _) (by positivity)
        _ = 45 * ε := by field_simp [hn_pos.ne']; ring
    linarith
  · have hin : e ∈ Finset.univ \ residualEdgeFinset S := by simp [he]
    simp only [hin, ↓reduceIte] at hkP_row
    have hΔM_zero : ∀ f : SudokuEdge h w, normalMatrixDelta S e f = 0 := fun f ↦ by
      rw [normalMatrixDelta_apply_eq_ite]; simp only [he, ↓reduceIte]
    have hmul_row : ∑ f : SudokuEdge h w, |(A⁻¹ * normalMatrixDelta S) e f| ≤ 33 * ε := by
      have hpoint : ∀ f : SudokuEdge h w,
          |(A⁻¹ * normalMatrixDelta S) e f| ≤
            ∑ g ∈ Finset.univ.erase e, |A⁻¹ e g| * |normalMatrixDelta S g f| := fun f ↦ by
        rw [Matrix.mul_apply,
          ← Finset.add_sum_erase Finset.univ (fun g ↦ A⁻¹ e g * normalMatrixDelta S g f)
            (Finset.mem_univ e),
          hΔM_zero f, mul_zero, zero_add]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun g _ ↦ abs_mul _ _
      have herase_le : ∑ g ∈ Finset.univ.erase e, |A⁻¹ e g| ≤ 11 / (4 * (h * w : ℝ)) := by
        have hsum_all : ∑ g : SudokuEdge h w, |A⁻¹ e g| ≤ 15 / (4 * (h * w : ℝ)) :=
          (row_sum_abs_le_linfty_opNorm A⁻¹ e).trans hAinv
        have hdiag : 1 / (h * w : ℝ) ≤ |A⁻¹ e e| :=
          (shiftedNormalMatrix_inv_diag_ge hh2 hw2 e).trans (le_abs_self _)
        have hdecomp : |A⁻¹ e e| + ∑ g ∈ Finset.univ.erase e, |A⁻¹ e g| =
            ∑ g : SudokuEdge h w, |A⁻¹ e g| :=
          Finset.add_sum_erase Finset.univ (fun g ↦ |A⁻¹ e g|) (Finset.mem_univ e)
        have h11 : 15 / (4 * (h * w : ℝ)) - 1 / (h * w : ℝ) = 11 / (4 * (h * w : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith
      calc ∑ f : SudokuEdge h w, |(A⁻¹ * normalMatrixDelta S) e f|
          ≤ ∑ f : SudokuEdge h w,
              ∑ g ∈ Finset.univ.erase e, |A⁻¹ e g| * |normalMatrixDelta S g f| :=
            Finset.sum_le_sum fun f _ ↦ hpoint f
        _ = ∑ g ∈ Finset.univ.erase e,
              ∑ f : SudokuEdge h w, |A⁻¹ e g| * |normalMatrixDelta S g f| := Finset.sum_comm
        _ = ∑ g ∈ Finset.univ.erase e,
              |A⁻¹ e g| * ∑ f : SudokuEdge h w, |normalMatrixDelta S g f| := by
            refine Finset.sum_congr rfl fun g _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ g ∈ Finset.univ.erase e, |A⁻¹ e g| * ‖normalMatrixDelta S‖ :=
            Finset.sum_le_sum fun g _ ↦
              mul_le_mul_of_nonneg_left (row_sum_abs_le_linfty_opNorm _ g) (abs_nonneg _)
        _ = (∑ g ∈ Finset.univ.erase e, |A⁻¹ e g|) * ‖normalMatrixDelta S‖ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (11 / (4 * (h * w : ℝ))) * (12 * ε * (h * w : ℝ)) :=
            mul_le_mul herase_le hΔM (norm_nonneg _) (by positivity)
        _ = 33 * ε := by field_simp [hn_pos.ne']; ring
    have hhr : (9 : ℝ) ≤ h := by exact_mod_cast hh
    have hwr : (9 : ℝ) ≤ w := by exact_mod_cast hw
    have hh_pos : (0 : ℝ) < h := by linarith
    have hw_pos : (0 : ℝ) < w := by linarith
    have h1h : 1 / (2 * (h : ℝ)) ≤ 1 / 18 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h1w : 1 / (2 * (w : ℝ)) ≤ 1 / 18 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h1hw : 1 / (6 * (h * w : ℝ)) ≤ 1 / 486 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hsplit_hw : ((h : ℝ) + w) / (2 * (h * w : ℝ)) =
        1 / (2 * (w : ℝ)) + 1 / (2 * (h : ℝ)) := by
      field_simp [hh_pos.ne', hw_pos.ne']
    linarith

/-- Explicit fractional completion threshold: every `ε`-dense partial Sudoku of type `(h, w)` with
`h, w ≥ 9` and `0 ≤ ε ≤ 1 / 101` admits a fractional Sudoku completion. -/
theorem hasFractionalSudokuCompletion_of_epsDense_le {h w : ℕ} (hh : 9 ≤ h) (hw : 9 ≤ w)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 101)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : IsPartialSudoku S) (hdense : IsEpsDenseSudoku ε S) :
    HasFractionalSudokuCompletion S := by
  have hh2 : 2 ≤ h := by omega
  have hw2 : 2 ≤ w := by omega
  have hη : 2 * (h * w : ℝ) / 3 ≠ 0 := by positivity
  refine hasFractionalSudokuCompletion_of_shiftedNormalMatrix_perturb hh2 hw2 hη hS
    (deltaA h w (2 * (h * w : ℝ) / 3) S)
    (linfty_opNorm_inv_mul_deltaA_le_half hh hw hε0 hε hdense) ?_ ?_
  · intro e f
    simp only [Matrix.sub_apply, shiftedNormalMatrix_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, deltaA_apply, normalMatrixDelta_apply,
      borderedNormalMatrix_apply_res_res e.2 f.2, kPrime_apply, f.2, ↓reduceIte,
      kernelProjSub_apply]
    ring
  · intro e f hf
    simp only [Matrix.sub_apply, shiftedNormalMatrix_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, deltaA_apply, normalMatrixDelta_apply,
      borderedNormalMatrix_apply_res_notRes e.2 hf, kPrime_apply, hf, ↓reduceIte]
    ring

/-- Main fractional completion threshold: for every `ε < 1 / 101` and sufficiently large `h` and
`w`, every `ε`-dense partial Sudoku of type `(h, w)` admits a fractional completion. -/
theorem thm_main :
    ∀ ε : ℝ, ε < 1 / 101 → ∃ H : ℕ, ∀ h w : ℕ, H ≤ h → H ≤ w →
      ∀ S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)),
        IsPartialSudoku S → IsEpsDenseSudoku ε S →
        HasFractionalSudokuCompletion S := by
  intro ε hε
  by_cases hε0 : 0 ≤ ε
  · exact ⟨9, fun _ _ hh hw _ hS hdense ↦
      hasFractionalSudokuCompletion_of_epsDense_le hh hw hε0 hε.le hS hdense⟩
  · refine ⟨9, fun h w hh hw S _ hdense ↦ False.elim ?_⟩
    have hn : 0 < h * w := Nat.mul_pos (by omega) (by omega)
    have hrow0 : ((filledColsInRow S ⟨0, hn⟩).card : ℝ) ≤ ε * (h * w : ℕ) :=
      (isEpsDenseSudoku_iff.mp hdense).1 ⟨0, hn⟩
    have hn_pos : (0 : ℝ) < (h * w : ℕ) := by exact_mod_cast hn
    exact hε0 (nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hrow0) hn_pos)

private lemma nonempty_compl_residualEdgeFinset {h w : ℕ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hS : ∃ i j, S i j ≠ none) :
    (Finset.univ \ residualEdgeFinset S).Nonempty := by
  obtain ⟨i, j, hij⟩ := hS
  refine ⟨SudokuEdge.rc i j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [mem_residualEdgeFinset_iff, isResidualEdge_rc]
  exact hij

/-- Unconditional joint non-vacuity witness for `hasFractionalSudokuCompletion_of_epsDense_le`,
`thm_main`, and `edgeSubsetSparsity_compl_residual`: on `h = 102`, `w = 102`, `ε = 1 / 102`, the
single-filled-cell partial Sudoku `(0, 0) ↦ some 0` satisfies every hypothesis jointly (`9 ≤ 102`,
`0 ≤ ε < 1 / 101`, nonempty support, `IsPartialSudoku`, `IsEpsDenseSudoku`, nonempty edge subset
with `EdgeSubsetSparsity`) and admits a fractional completion. -/
theorem thm_main_nonvacuous_witness :
    ∃ S : Fin (102 * 102) → Fin (102 * 102) → Option (Fin (102 * 102)),
      9 ≤ 102 ∧ (0 : ℝ) ≤ 1 / 102 ∧ (1 : ℝ) / 102 < 1 / 101 ∧
        (∃ i j, S i j ≠ none) ∧ IsPartialSudoku S ∧
        IsEpsDenseSudoku (1 / 102 : ℝ) S ∧
        EdgeSubsetSparsity (Finset.univ \ residualEdgeFinset S)
          (1 / 102) (1 / 102) (1 / 102) ∧
        (Finset.univ \ residualEdgeFinset S).Nonempty ∧
        HasFractionalSudokuCompletion S := by
  let z : Fin (102 * 102) := ⟨0, by omega⟩
  let S : Fin (102 * 102) → Fin (102 * 102) → Option (Fin (102 * 102)) :=
    fun i j ↦ if i = z ∧ j = z then some z else none
  have hε0 : (0 : ℝ) ≤ 1 / 102 := by norm_num
  have hε_lt : (1 : ℝ) / 102 < 1 / 101 := by norm_num
  have hSzz : S z z ≠ none := by
    dsimp only [S]
    split_ifs with h
    · exact fun h0 ↦ nomatch h0
    · exact (h ⟨rfl, rfl⟩).elim
  have hS_eq : ∀ {i j : Fin (102 * 102)}, S i j ≠ none → i = z ∧ j = z := by
    intro i j hne
    dsimp only [S] at hne
    split_ifs at hne with h
    · exact h
    · exact (hne rfl).elim
  have hS_some : ∀ {i j k : Fin (102 * 102)}, S i j = some k → i = z ∧ j = z :=
    fun h ↦ hS_eq (by rw [h]; exact fun h0 ↦ nomatch h0)
  have hS_part : IsPartialSudoku S := by
    rw [isPartialSudoku_iff, isPartialLatinSquare_iff]
    refine ⟨⟨fun _ c₁ c₂ _ h₁ h₂ ↦ (hS_some h₁).2.trans (hS_some h₂).2.symm,
      fun _ r₁ r₂ _ h₁ h₂ ↦ (hS_some h₁).1.trans (hS_some h₂).1.symm⟩,
      fun _ _ _ _ _ _ h₁ h₂ ↦ ⟨(hS_some h₁).1.trans (hS_some h₂).1.symm,
        (hS_some h₁).2.trans (hS_some h₂).2.symm⟩⟩
  have hcard_le_one : ∀ {α : Type} {F : Finset α} (a : α),
      (∀ x ∈ F, x = a) → (F.card : ℝ) ≤ 1 := fun a hx ↦
    ((Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card fun x hmem ↦
      Finset.mem_singleton.mpr (hx x hmem)).trans_eq (Finset.card_singleton a))).trans_eq
      Nat.cast_one
  have hS_dense : IsEpsDenseSudoku (1 / 102 : ℝ) S := by
    rw [isEpsDenseSudoku_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun ℓ ↦ ?_, fun p k ↦ ?_, fun q k ↦ ?_⟩
    · refine (hcard_le_one z fun j hj ↦ ?_).trans (by norm_num)
      exact (hS_eq (mem_filledColsInRow_iff.mp hj)).2
    · refine (hcard_le_one z fun i hi ↦ ?_).trans (by norm_num)
      exact (hS_eq (mem_filledRowsInCol_iff.mp hi)).1
    · refine (hcard_le_one (z, z) fun p hp ↦ ?_).trans (by norm_num)
      have hne := (mem_filledCellsInBox_iff.mp hp).2
      exact Prod.ext (hS_eq hne).1 (hS_eq hne).2
    · refine (hcard_le_one (z, z) fun ij hij ↦ ?_).trans (by norm_num)
      have hs := (mem_symCellsInRowBundle_iff.mp hij).2
      exact Prod.ext (hS_some hs).1 (hS_some hs).2
    · refine (hcard_le_one (z, z) fun ij hij ↦ ?_).trans (by norm_num)
      have hs := (mem_symCellsInColBundle_iff.mp hij).2
      exact Prod.ext (hS_some hs).1 (hS_some hs).2
  have hS_sparse : EdgeSubsetSparsity (Finset.univ \ residualEdgeFinset S)
      (1 / 102) (1 / 102) (1 / 102) :=
    edgeSubsetSparsity_compl_residual hS_dense hε0
  have hB_ne : (Finset.univ \ residualEdgeFinset S).Nonempty :=
    nonempty_compl_residualEdgeFinset (h := 102) (w := 102) (S := S) ⟨z, z, hSzz⟩
  have hS_comp : HasFractionalSudokuCompletion S :=
    hasFractionalSudokuCompletion_of_epsDense_le (by omega) (by omega) hε0 hε_lt.le
      hS_part hS_dense
  exact ⟨S, by omega, hε0, hε_lt, ⟨z, z, hSzz⟩, hS_part, hS_dense, hS_sparse, hB_ne, hS_comp⟩

/-! ### Figure 1 -/

/-- Partial `(2, 3)` Sudoku with three pre-filled entries: symbol `0` at `(1, 5)`, symbol `1` at
`(2, 0)`, and symbol `2` at `(4, 3)`. -/
def figFracSudExampleS : Fin (2 * 3) → Fin (2 * 3) → Option (Fin (2 * 3)) :=
  fun i j ↦
    if i = 1 ∧ j = 5 then some 0
    else if i = 2 ∧ j = 0 then some 1
    else if i = 4 ∧ j = 3 then some 2
    else none

lemma figFracSudExampleS_def :
    figFracSudExampleS = fun i j ↦
      if i = 1 ∧ j = 5 then some 0
      else if i = 2 ∧ j = 0 then some 1
      else if i = 4 ∧ j = 3 then some 2
      else none := by rfl

@[grind =]
lemma figFracSudExampleS_apply (i j : Fin (2 * 3)) :
    figFracSudExampleS i j =
      if i = 1 ∧ j = 5 then some 0
      else if i = 2 ∧ j = 0 then some 1
      else if i = 4 ∧ j = 3 then some 2
      else none := by rfl

/-- The `(2, 3)` example array `figFracSudExampleS` is a valid partial Sudoku. -/
theorem isPartialSudoku_figFracSudExampleS : IsPartialSudoku figFracSudExampleS := by
  rw [isPartialSudoku_iff, isPartialLatinSquare_iff]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  simp only [Fin.ext_iff, val_sudokuBox]
  decide

/-- Explicit `(2, 3)` Sudoku extending `figFracSudExampleS`. -/
def figFracSudExampleCompletion : Fin (2 * 3) → Fin (2 * 3) → Fin (2 * 3) :=
  fun i j ↦
    ![![0, 1, 4, 5, 2, 3],
      ![3, 2, 5, 4, 1, 0],
      ![1, 4, 0, 3, 5, 2],
      ![2, 5, 3, 0, 4, 1],
      ![4, 0, 1, 2, 3, 5],
      ![5, 3, 2, 1, 0, 4]] i j

lemma figFracSudExampleCompletion_def :
    figFracSudExampleCompletion = fun i j ↦
      ![![0, 1, 4, 5, 2, 3],
        ![3, 2, 5, 4, 1, 0],
        ![1, 4, 0, 3, 5, 2],
        ![2, 5, 3, 0, 4, 1],
        ![4, 0, 1, 2, 3, 5],
        ![5, 3, 2, 1, 0, 4]] i j := by rfl

@[grind =]
lemma figFracSudExampleCompletion_apply (i j : Fin (2 * 3)) :
    figFracSudExampleCompletion i j =
      ![![0, 1, 4, 5, 2, 3],
        ![3, 2, 5, 4, 1, 0],
        ![1, 4, 0, 3, 5, 2],
        ![2, 5, 3, 0, 4, 1],
        ![4, 0, 1, 2, 3, 5],
        ![5, 3, 2, 1, 0, 4]] i j := by rfl

/-- `figFracSudExampleCompletion` is an exact Sudoku completion of `figFracSudExampleS`. -/
theorem isSudokuCompletion_figFracSudExample :
    IsSudokuCompletion figFracSudExampleS figFracSudExampleCompletion := by
  rw [isSudokuCompletion_iff, isSudoku_iff, isLatinSquare_iff, partialExtends_iff]
  refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, by decide⟩
  simp only [mem_boxCells_iff, Fin.ext_iff, val_sudokuBox]
  decide

/-- The `(2, 3)` partial Sudoku `figFracSudExampleS` admits a fractional Sudoku completion. -/
theorem hasFractionalSudokuCompletion_figFracSudExampleS :
    HasFractionalSudokuCompletion figFracSudExampleS :=
  hasFractionalSudokuCompletion_iff.mpr
    ⟨_, isSudokuCompletion_figFracSudExample.isFractionalSudokuCompletion⟩

end Papers.arxiv_2310_15279
