module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2301_02495.AppendixNextAndJacobi
public import Papers.arxiv_2301_02495.DarbouxAndBacklund

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# N-Fold Bäcklund Transformation of the Geng–Xue System

This module formalizes Section 3 (`\eqref{expA}`–`\eqref{656}`, Theorems 1 and 2) of Wu and Li
(`arXiv:2301.02495v1`):

1. **Theorem 1 base cases (`\eqref{w13}`)**:
   explicit verification of `w_1 = A_1 / B_1`, `w_{12} = A_2 / B_2`, `w_{123} = A_3 / B_3`, and
   `\sigma^3_{12}` (`gx_nbacklund_base_w1`, `gx_nbacklund_base_w2`, `gx_nbacklund_base_w3`,
   `gx_nbacklund_base_sigma3`).
2. **Theorem 1 inductive steps (`\eqref{sin+1}`–`\eqref{wn4}`, `\eqref{wn3}`, `\eqref{sin3}`)**:
   `theorem1_step_sigma` (all `N = k + 3 ≥ 3`, deducing `\sigma^{N+1}_{\widehat{N}}` in
   `\eqref{sin3}` via `\eqref{jac}`, `\eqref{plu2}`, and `\eqref{jac2}`) and `theorem1_step_w`
   (all `N = M + 2 ≥ 2`, deducing `w_{\widehat{N+1}} = A_{N+1} / B_{N+1}` in `\eqref{wn3}` via
   `\eqref{plu2}` and `jacobi_two_row_col_det`). Full induction over `N` from Bianchi
   permutability appears in `Papers.arxiv_2301_02495.NBacklundInduction`.
3. **Theorem 2 (`\eqref{an4}`, `\eqref{656}`)**:
   closed-form determinant expression `gx_nbacklund_a_formula` for `a_{\widehat{N}}`, telescoping
   step `gx_nbacklund_telescope_step`, the single-step `N`-fold Bäcklund transformation
   `theorem2_gx_n_backlund` (`(x_{[\widehat{N}]}, t_{[\widehat{N}]}, u_{[\widehat{N}]},
   v_{[\widehat{N}]})`) bridging Proposition 2 and the `HasDerivAt` chain rule, and the
   non-vacuity witness `theorem2_gx_n_backlund_nonvacuity`. Full induction over `N` via
   `gxIterBtX` appears in `Papers.arxiv_2301_02495.NBacklundTheorem2`.

## Main declarations

* `gx_nbacklund_base_w1`, `gx_nbacklund_base_w2`, `gx_nbacklund_base_w3`,
  `gx_nbacklund_base_sigma3`: small-`N` formulas (`\eqref{w13}`).
* `gxDetSigma`, `theorem1_step_sigma`, `theorem1_step_w`: arbitrary-`N` Theorem 1 step identities
  (`\eqref{wn3}`, `\eqref{sin3}`).
* `gx_nbacklund_a_formula`, `gx_nbacklund_telescope_step`: Eqs. `\eqref{an4}`, `\eqref{an2}`.
* `gxNBacklundX`, `gxNBacklundU`, `gxNBacklundV`, `theorem2_gx_n_backlund`,
  `theorem2_gx_n_backlund_nonvacuity`: Theorem 2 (`\eqref{656}`).

## Source correspondence

* Section 3, Eqs. `\eqref{expA}`–`\eqref{w13}`: `gx_nbacklund_base_*`,
  `gx_nbacklund_telescope_step`.
* Section 3, Theorem 1, Eqs. `\eqref{wn3}`–`\eqref{wn4}`: `gxDetSigma`, `theorem1_step_sigma`,
  `theorem1_step_w`.
* Section 3, Theorem 2, Eqs. `\eqref{an4}`, `\eqref{656}`: `gx_nbacklund_a_formula`,
  `theorem2_gx_n_backlund`, `theorem2_gx_n_backlund_nonvacuity`.
-/

public section

open Matrix

namespace Papers.arxiv_2301_02495

/-! ### 1. Base cases `N ≤ 3` (`\eqref{w13}`) -/

section BaseCases

private lemma gxMinorA_one (lam a b : ℕ → ℝ) : gxMinorA 1 lam a b = a 0 := by
  rw [gxMinorA_def]
  simp [gxDeltaMat_def, gxDeltaEntry_def, Fin.succAbove]

private lemma gxMinorB_one (lam a b : ℕ → ℝ) : gxMinorB 1 (by omega) lam a b = 1 := by
  rw [gxMinorB_def]
  simp [gxDeltaMat_def, gxDeltaEntry_def, Fin.succAbove]

private lemma gxMinorA_two (lam a b : ℕ → ℝ) :
    gxMinorA 2 lam a b = a 0 * (lam 1 * b 1) - a 1 * (lam 0 * b 0) := by
  rw [gxMinorA_def, Matrix.det_fin_two]
  simp [gxDeltaMat_def, gxDeltaEntry_def, Fin.succAbove]
  ring

private lemma gxMinorB_two (lam a b : ℕ → ℝ) :
    gxMinorB 2 (by omega) lam a b = lam 1 * b 1 - lam 0 * b 0 := by
  rw [gxMinorB_def, Matrix.det_fin_two]
  simp [gxDeltaMat_def, gxDeltaEntry_def, Fin.succAbove]

private lemma gxMinorC_two (lam a b : ℕ → ℝ) :
    gxMinorC 2 (by omega) lam a b = a 0 * (lam 2 * b 2) - a 2 * (lam 0 * b 0) := by
  rw [gxMinorC_def, Matrix.det_fin_two]
  simp [gxDeltaMat_def, gxDeltaEntry_def, Fin.succAbove]
  ring

private lemma gxMinorD_two (lam a b : ℕ → ℝ) :
    gxMinorD 2 (by omega) lam a b = lam 2 * b 2 - lam 0 * b 0 := by
  rw [gxMinorD_def, Matrix.det_fin_two]
  simp [gxDeltaMat_def, gxDeltaEntry_def, Fin.succAbove]

private lemma gxMinorA_three (lam a b : ℕ → ℝ) :
    gxMinorA 3 lam a b =
      lam 0 * b 0 * (a 2 * lam 1 ^ 2 - a 1 * lam 2 ^ 2) +
        lam 1 * b 1 * (a 0 * lam 2 ^ 2 - a 2 * lam 0 ^ 2) +
        lam 2 * b 2 * (a 1 * lam 0 ^ 2 - a 0 * lam 1 ^ 2) := by
  rw [gxMinorA_def, Matrix.det_fin_three]
  simp [gxDeltaMat_def, gxDeltaEntry_def, Fin.succAbove]
  ring

private lemma gxMinorB_three (lam a b : ℕ → ℝ) :
    gxMinorB 3 (by omega) lam a b =
      lam 0 * b 0 * (lam 1 ^ 2 - lam 2 ^ 2) +
        lam 1 * b 1 * (lam 2 ^ 2 - lam 0 ^ 2) +
        lam 2 * b 2 * (lam 0 ^ 2 - lam 1 ^ 2) := by
  rw [gxMinorB_def, Matrix.det_fin_three]
  simp [gxDeltaMat_def, gxDeltaEntry_def, Fin.succAbove]
  ring

private lemma gxDeltaDel22_two_13_01 (lam a b : ℕ → ℝ) :
    gxDeltaDel22 2 lam a b ⟨1, by omega⟩ (Fin.last 3) (0 : Fin (2 + 2)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) =
      lam 0 * lam 2 * (lam 2 * b 0 - lam 0 * b 2) := by
  rw [gxDeltaDel22_def, Matrix.det_fin_two]
  simp [gxDeltaMat_def, gxDeltaEntry_def, del2_apply, Fin.succAbove]
  ring

private lemma gxDeltaDel22_two_23_01 (lam a b : ℕ → ℝ) :
    gxDeltaDel22 2 lam a b ⟨2, by omega⟩ (Fin.last 3) (0 : Fin (2 + 2)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) =
      lam 0 * lam 1 * (lam 1 * b 0 - lam 0 * b 1) := by
  rw [gxDeltaDel22_def, Matrix.det_fin_two]
  simp [gxDeltaMat_def, gxDeltaEntry_def, del2_apply, Fin.succAbove]
  ring

/-- **Base case `N = 1` of Theorem 1 (`\eqref{w13}`)**: `A_1 / B_1 = a_1`. -/
theorem gx_nbacklund_base_w1 (lam a b : ℕ → ℝ) :
    gxMinorA 1 lam a b / gxMinorB 1 (by omega) lam a b = a 0 := by
  rw [gxMinorA_one, gxMinorB_one, div_one]

/-- **Base case `N = 2` of Theorem 1 (`\eqref{w13}`)**:
`A_2 / B_2 = (λ_1 b_1 a_2 - λ_2 b_2 a_1) / (λ_1 b_1 - λ_2 b_2)`. -/
theorem gx_nbacklund_base_w2 (lam a b : ℕ → ℝ) :
    gxMinorA 2 lam a b / gxMinorB 2 (by omega) lam a b =
      (lam 0 * b 0 * a 1 - lam 1 * b 1 * a 0) / (lam 0 * b 0 - lam 1 * b 1) := by
  rw [gxMinorA_two, gxMinorB_two]
  by_cases hden : lam 0 * b 0 - lam 1 * b 1 = 0
  · have hden' : lam 1 * b 1 - lam 0 * b 0 = 0 := by linear_combination -hden
    simp [hden, hden']
  · have hden' : lam 1 * b 1 - lam 0 * b 0 ≠ 0 := fun h ↦ hden (by linear_combination -h)
    rw [div_eq_div_iff hden' hden]
    ring

/-- **Base case `N = 3` of Theorem 1 (`\eqref{w13}`)**:
`A_3 / B_3 = w_{123}`. -/
theorem gx_nbacklund_base_w3 (lam a b : ℕ → ℝ) :
    gxMinorA 3 lam a b / gxMinorB 3 (by omega) lam a b =
      (lam 0 * b 0 * (a 2 * lam 1 ^ 2 - a 1 * lam 2 ^ 2) +
        lam 1 * b 1 * (a 0 * lam 2 ^ 2 - a 2 * lam 0 ^ 2) +
        lam 2 * b 2 * (a 1 * lam 0 ^ 2 - a 0 * lam 1 ^ 2)) /
        (lam 0 * b 0 * (lam 1 ^ 2 - lam 2 ^ 2) +
          lam 1 * b 1 * (lam 2 ^ 2 - lam 0 ^ 2) +
          lam 2 * b 2 * (lam 0 ^ 2 - lam 1 ^ 2)) := by
  rw [gxMinorA_three, gxMinorB_three]

/-- Closed-form determinant expression `\eqref{sin3}` for `σ^{N}_{\widehat{N-1}}` at
`N = k + 3 ≥ 3`. -/
@[expose] noncomputable def gxDetSigma (k : ℕ) (lam a b : ℕ → ℝ) : ℝ :=
  (lam (k + 1) *
    (gxMinorA (k + 1) lam a b * gxMinorB (k + 2) (by omega) lam a b -
      gxMinorA (k + 2) lam a b * gxMinorB (k + 1) (by omega) lam a b) *
    (gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 3) (by omega) lam a b -
      gxMinorA (k + 3) lam a b * gxMinorD (k + 2) (by omega) lam a b)) /
    (lam (k + 2) *
      (gxMinorA (k + 1) lam a b * gxMinorD (k + 2) (by omega) lam a b -
        gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 1) (by omega) lam a b) *
      (gxMinorA (k + 2) lam a b * gxMinorB (k + 3) (by omega) lam a b -
        gxMinorB (k + 2) (by omega) lam a b * gxMinorA (k + 3) lam a b))

theorem gxDetSigma_def (k : ℕ) (lam a b : ℕ → ℝ) :
    gxDetSigma k lam a b =
      (lam (k + 1) *
        (gxMinorA (k + 1) lam a b * gxMinorB (k + 2) (by omega) lam a b -
          gxMinorA (k + 2) lam a b * gxMinorB (k + 1) (by omega) lam a b) *
        (gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 3) (by omega) lam a b -
          gxMinorA (k + 3) lam a b * gxMinorD (k + 2) (by omega) lam a b)) /
        (lam (k + 2) *
          (gxMinorA (k + 1) lam a b * gxMinorD (k + 2) (by omega) lam a b -
            gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 1) (by omega) lam a b) *
          (gxMinorA (k + 2) lam a b * gxMinorB (k + 3) (by omega) lam a b -
            gxMinorB (k + 2) (by omega) lam a b * gxMinorA (k + 3) lam a b)) := rfl

/-- **Base case `N = 3` for `σ^3_{12}` (`\eqref{w13}`, `\eqref{sin3}`)**:
the determinant formula `\eqref{sin3}` at `N = 3` reduces to
`((λ_3 b_1 - λ_1 b_3)(a_2 - a_1)) / ((λ_2 b_1 - λ_1 b_2)(a_3 - a_1))`. -/
theorem gx_nbacklund_base_sigma3 (lam a b : ℕ → ℝ)
    (hlam0 : lam 0 ≠ 0) (hlam1 : lam 1 ≠ 0) (hlam2 : lam 2 ≠ 0) (hb0 : b 0 ≠ 0)
    (hd1 : lam 1 * b 0 - lam 0 * b 1 ≠ 0) (hd2 : a 2 - a 0 ≠ 0)
    (hDel3 : gxDelta 3 lam a b ≠ 0) :
    gxDetSigma 0 lam a b =
      ((lam 2 * b 0 - lam 0 * b 2) * (a 1 - a 0)) /
        ((lam 1 * b 0 - lam 0 * b 1) * (a 2 - a 0)) := by
  rw [gxDetSigma_def]
  have hplu2 := appendix_plu2_2 1 lam a b
  have hplu1 := appendix_plu2_1 1 lam a b
  rw [gxDeltaDel22_two_13_01] at hplu2
  rw [gxDeltaDel22_two_23_01] at hplu1
  have hplu1' : gxMinorA 2 lam a b * gxMinorB 3 (by omega) lam a b -
      gxMinorB 2 (by omega) lam a b * gxMinorA 3 lam a b =
      gxDelta 3 lam a b * (lam 0 * lam 1 * (lam 1 * b 0 - lam 0 * b 1)) := by
    linear_combination hplu1
  rw [hplu2, hplu1', gxMinorA_one, gxMinorB_one, gxMinorA_two, gxMinorB_two,
    gxMinorC_two, gxMinorD_two]
  have hnum1 : a 0 * (lam 1 * b 1 - lam 0 * b 0) - (a 0 * (lam 1 * b 1) - a 1 * (lam 0 * b 0)) * 1 =
      lam 0 * b 0 * (a 1 - a 0) := by ring
  have hden1 : a 0 * (lam 2 * b 2 - lam 0 * b 0) - (a 0 * (lam 2 * b 2) - a 2 * (lam 0 * b 0)) * 1 =
      lam 0 * b 0 * (a 2 - a 0) := by ring
  rw [hnum1, hden1]
  have hdenL : lam 2 * (lam 0 * b 0 * (a 2 - a 0)) *
      (gxDelta 3 lam a b * (lam 0 * lam 1 * (lam 1 * b 0 - lam 0 * b 1))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam2 (mul_ne_zero (mul_ne_zero hlam0 hb0) hd2))
      (mul_ne_zero hDel3 (mul_ne_zero (mul_ne_zero hlam0 hlam1) hd1))
  have hdenR : (lam 1 * b 0 - lam 0 * b 1) * (a 2 - a 0) ≠ 0 := mul_ne_zero hd1 hd2
  rw [div_eq_div_iff hdenL hdenR]
  ring

end BaseCases

/-! ### 2. Inductive steps of Theorem 1 (`\eqref{sin+1}`–`\eqref{wn4}`, `\eqref{wn3}`) -/

section Theorem1Step

private lemma succAbove_nat {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    (i.succAbove k : ℕ) = if (k : ℕ) < (i : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  by_cases hk : (k : ℕ) < (i : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hk)]; simp [hk]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))]
    simp [hk]

private lemma del2_nat {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) (k : Fin m) :
    (del2 a b hab k : ℕ) =
      if (k : ℕ) < (a : ℕ) then (k : ℕ)
      else if (k : ℕ) + 1 < (b : ℕ) then (k : ℕ) + 1
      else (k : ℕ) + 2 := by
  rw [del2_apply, succAbove_nat, succAbove_nat, Fin.val_pred]
  have ha : (a : ℕ) < (b : ℕ) := hab
  split_ifs <;> omega

private lemma div_sub_div_ne_zero {K : Type*} [Field K] {a b c d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d - c * b ≠ 0) : a / b - c / d ≠ 0 := by
  intro h0
  apply h
  rw [div_sub_div _ _ hb hd, div_eq_zero_iff] at h0
  linear_combination h0.resolve_right (mul_ne_zero hb hd)

private lemma a_sub_a_eq {K : Type*} [Field K] {w0 w1 w2 : K}
    (h1 : w1 - w0 ≠ 0) (h2 : w2 - w0 ≠ 0) :
    (1 - w0 * w2) / (w2 - w0) - (1 - w0 * w1) / (w1 - w0) =
      ((1 - w0 ^ 2) * (w1 - w2)) / ((w2 - w0) * (w1 - w0)) := by
  rw [div_sub_div _ _ h2 h1]
  congr 1
  ring

private lemma gxMinor_M33_eq {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    ((gxDeltaMat (k + 5) lam a b).submatrix
      (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
      (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
        (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
        (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det =
      (∏ i : Fin (k + 1), lam (i : ℕ) ^ 2) * gxDelta (k + 1) lam a b := by
  let w : Fin (k + 1) → R := fun r ↦ lam (r : ℕ) ^ 2
  have hrow : ∀ r : Fin (k + 1),
      ((del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)) r) :
          Fin (k + 5)) : ℕ) = (r : ℕ) := by
    intro r
    have hr := r.isLt
    simp only [del2_nat, Fin.val_last]
    split_ifs <;> omega
  have hcol : ∀ s : Fin (k + 1),
      ((del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)
        (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)) s) : Fin (k + 5)) : ℕ) =
        (s : ℕ) + 3 := by
    intro s
    have hs := s.isLt
    set t := del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
      (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)) s
    have ht : (t : ℕ) = (s : ℕ) + 1 := by
      dsimp only [t]
      rw [del2_nat, Fin.val_zero, Fin.val_last]
      split_ifs <;> omega
    rw [del2_nat]
    simp only [Fin.val_zero, ht]
    split_ifs <;> omega
  have hmat : ((gxDeltaMat (k + 5) lam a b).submatrix
      (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
      (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
        (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
        (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))) =
      Matrix.of fun r s ↦ w r * gxDeltaMat (k + 1) lam a b r s := by
    ext r s
    simp only [submatrix_apply, gxDeltaMat_apply, of_apply, w]
    rw [hrow r, hcol s, gxDeltaEntry_add_three]
  rw [hmat, Matrix.det_mul_column, gxDelta_def]

/-- **Theorem 1 inductive step for `σ^{N+1}_{\widehat{N}}` (`\eqref{sin+1}`–`\eqref{sin7}`)**:
for every `N = k + 3 ≥ 3`, assuming the inductive formulas `\eqref{wn3}` and `\eqref{sin3}` at
`N - 1` (`w_{\widehat{N-2}}`, `w_{\widehat{N-1}}`, `w_{\widehat{N-2}N}`, `w_{\widehat{N-2}N+1}`,
`σ^N_{\widehat{N-1}}`, `σ^{N+1}_{\widehat{N-1}}`), the recurrence `\eqref{sin+1}` evaluates to
the closed determinant expression `\eqref{sin7}` (`\eqref{sin3}` at `N + 1`). -/
theorem theorem1_step_sigma (k : ℕ) (lam a b : ℕ → ℝ)
    (hlam_prod : (∏ i : Fin (k + 1), lam (i : ℕ) ^ 2) ≠ 0)
    (hlamNm1 : lam (k + 2) ≠ 0)
    (hlamN : lam (k + 3) ≠ 0)
    (hB_Nm2 : gxMinorB (k + 1) (by omega) lam a b ≠ 0)
    (hB_Nm1 : gxMinorB (k + 2) (by omega) lam a b ≠ 0)
    (hD_Nm1 : gxMinorD (k + 2) (by omega) lam a b ≠ 0)
    (hH_Nm1 : gxMinorH (k + 2) (by omega) lam a b ≠ 0)
    (hw_diff1 : gxMinorA (k + 2) lam a b * gxMinorB (k + 1) (by omega) lam a b -
      gxMinorA (k + 1) lam a b * gxMinorB (k + 2) (by omega) lam a b ≠ 0)
    (hw_diff2 :
      gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 1) (by omega) lam a b -
      gxMinorA (k + 1) lam a b * gxMinorD (k + 2) (by omega) lam a b ≠ 0)
    (hw_diff3 :
      gxMinorE (k + 2) (by omega) lam a b * gxMinorB (k + 1) (by omega) lam a b -
      gxMinorA (k + 1) lam a b * gxMinorH (k + 2) (by omega) lam a b ≠ 0)
    (h1_w2 : gxMinorB (k + 1) (by omega) lam a b ^ 2 -
      gxMinorA (k + 1) lam a b ^ 2 ≠ 0)
    (hAD_BC : gxMinorA (k + 2) lam a b * gxMinorD (k + 3) (by omega) lam a b -
      gxMinorB (k + 2) (by omega) lam a b * gxMinorC (k + 3) (by omega) lam a b ≠ 0)
    (hAB_BA : gxMinorA (k + 2) lam a b * gxMinorB (k + 3) (by omega) lam a b -
      gxMinorB (k + 2) (by omega) lam a b * gxMinorA (k + 3) lam a b ≠ 0)
    (hAB_Np1 : gxMinorA (k + 3) lam a b * gxMinorB (k + 4) (by omega) lam a b -
      gxMinorB (k + 3) (by omega) lam a b * gxMinorA (k + 4) lam a b ≠ 0)
    (hDelNm2 : gxDelta (k + 1) lam a b ≠ 0)
    (hDelN : gxDelta (k + 3) lam a b ≠ 0)
    (hDelNp1_11 : gxDeltaDel11 (k + 3) lam a b
      ⟨k + 2, by omega⟩ (Fin.last (k + 3)) ≠ 0)
    (hDel22_Nm1N : gxDeltaDel22 (k + 1) lam a b
      ⟨k + 1, by omega⟩ (Fin.last (k + 2))
      (0 : Fin (k + 3)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0) :
    let A_Nm2 := gxMinorA (k + 1) lam a b
    let B_Nm2 := gxMinorB (k + 1) (by omega) lam a b
    let A_Nm1 := gxMinorA (k + 2) lam a b
    let B_Nm1 := gxMinorB (k + 2) (by omega) lam a b
    let C_Nm1 := gxMinorC (k + 2) (by omega) lam a b
    let D_Nm1 := gxMinorD (k + 2) (by omega) lam a b
    let E_Nm1 := gxMinorE (k + 2) (by omega) lam a b
    let H_Nm1 := gxMinorH (k + 2) (by omega) lam a b
    let A_N := gxMinorA (k + 3) lam a b
    let B_N := gxMinorB (k + 3) (by omega) lam a b
    let C_N := gxMinorC (k + 3) (by omega) lam a b
    let D_N := gxMinorD (k + 3) (by omega) lam a b
    let w_Nm2 := A_Nm2 / B_Nm2
    let w_Nm1 := A_Nm1 / B_Nm1
    let w_Nm2_N := C_Nm1 / D_Nm1
    let w_Nm2_Np1 := E_Nm1 / H_Nm1
    let a_Nm1 := (1 - w_Nm2 * w_Nm1) / (w_Nm1 - w_Nm2)
    let a_Nm2_N := (1 - w_Nm2 * w_Nm2_N) / (w_Nm2_N - w_Nm2)
    let a_Nm2_Np1 := (1 - w_Nm2 * w_Nm2_Np1) / (w_Nm2_Np1 - w_Nm2)
    let sig_N_Nm1 :=
      (lam (k + 1) * (A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2) * (C_Nm1 * B_N - A_N * D_Nm1)) /
        (lam (k + 2) * (A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2) * (A_Nm1 * B_N - A_N * B_Nm1))
    let sig_Np1_Nm1 :=
      (lam (k + 1) * (A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2) * (E_Nm1 * D_N - C_N * H_Nm1)) /
        (lam (k + 3) * (A_Nm2 * H_Nm1 - B_Nm2 * E_Nm1) * (A_Nm1 * D_N - C_N * B_Nm1))
    ((a_Nm2_N - a_Nm1) / (a_Nm2_Np1 - a_Nm1)) *
      ((lam (k + 3) - lam (k + 1) * sig_Np1_Nm1) / (lam (k + 2) - lam (k + 1) * sig_N_Nm1)) =
      gxDetSigma (k + 1) lam a b := by
  intro A_Nm2 B_Nm2 A_Nm1 B_Nm1 C_Nm1 D_Nm1 E_Nm1 H_Nm1 A_N B_N C_N D_N
    w_Nm2 w_Nm1 w_Nm2_N w_Nm2_Np1 a_Nm1 a_Nm2_N a_Nm2_Np1 sig_N_Nm1 sig_Np1_Nm1
  rw [gxDetSigma_def]
  set pLam := ∏ i : Fin (k + 1), lam (i : ℕ) ^ 2
  set M_DelNm1 := gxDelta (k + 2) lam a b
  set M_DelN := gxDelta (k + 3) lam a b
  set M_DelNp1_full := gxDelta (k + 4) lam a b
  set M_DelNp1 := gxDeltaDel11 (k + 3) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 3))
  set M_N_Np1 := gxDeltaDel11 (k + 2) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2))
  set M_Nm1N12 := gxDeltaDel22 (k + 1) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2))
    (0 : Fin (k + 3)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_N12 := gxDeltaDel22 (k + 2) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 3))
    (0 : Fin (k + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Nm112 := gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
    (0 : Fin (k + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Nm1Np112 := gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 3))
    (0 : Fin (k + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_NNp1_NNp1 := gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
    ⟨k + 2, by omega⟩ (Fin.last (k + 3))
    (Fin.lt_def.mpr (by dsimp only; omega))
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
  set M_Np1_Np2_12 := gxDeltaDel22 (k + 3) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 4))
    (0 : Fin (k + 5)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Np1p2_12 := gxDeltaDel22 (k + 3) lam a b ⟨k + 3, by omega⟩ (Fin.last (k + 4))
    (0 : Fin (k + 5)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_33 := ((gxDeltaMat (k + 5) lam a b).submatrix
    (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
    (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
      (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
      (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
        (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det
  set A_Np1 := gxMinorA (k + 4) lam a b
  set B_Np1 := gxMinorB (k + 4) (by omega) lam a b
  have hjac1 : C_Nm1 * B_Nm1 - A_Nm1 * D_Nm1 = M_DelN * M_Nm1N12 := appendix_jac_1 (k + 1) lam a b
  have hjac2 : E_Nm1 * B_Nm1 - A_Nm1 * H_Nm1 = M_DelNp1 * M_Nm1N12 :=
    appendix_jac_2 (k + 1) lam a b
  have hplu1 : A_Nm1 * B_N - A_N * B_Nm1 = M_DelN * M_N12 := appendix_plu2_1 (k + 1) lam a b
  have hplu2 : C_Nm1 * B_N - A_N * D_Nm1 = M_DelN * M_Nm1Np112 :=
    appendix_plu2_2 (k + 1) lam a b
  have hplu3 : A_Nm1 * D_N - C_N * B_Nm1 = M_DelNp1 * M_N12 := appendix_plu2_3 (k + 1) lam a b
  have hplu4 : E_Nm1 * D_N - C_N * H_Nm1 = M_DelNp1 * M_Nm112 := appendix_plu2_4 (k + 1) lam a b
  have hplu5 : A_Nm2 * H_Nm1 - B_Nm2 * E_Nm1 = M_NNp1_NNp1 * M_Nm1N12 :=
    appendix_plu2_5 k lam a b
  have hplu1_prev : A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2 = M_DelNm1 * M_Nm1N12 :=
    appendix_plu2_1 k lam a b
  have hplu3_prev : A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2 = M_N_Np1 * M_Nm1N12 :=
    appendix_plu2_3 k lam a b
  have hplu1_next : A_N * B_Np1 - A_Np1 * B_N = M_DelNp1_full * M_Np1p2_12 :=
    appendix_plu2_1_next (k + 1) lam a b
  have hplu2_next : C_N * B_Np1 - A_Np1 * D_N = M_DelNp1_full * M_Np1_Np2_12 :=
    appendix_plu2_2_next (k + 1) lam a b
  have hR3 := appendix_jac2_R3 k lam a b
  have hR4 := appendix_jac2_R4 k lam a b
  have h33 := appendix_jac2_33_eq k lam a b
  rw [← h33] at hR4
  have hDel33 : M_33 ≠ 0 := by
    rw [show M_33 = pLam * gxDelta (k + 1) lam a b from gxMinor_M33_eq k lam a b]
    exact mul_ne_zero hlam_prod hDelNm2
  have hw1_div : w_Nm1 - w_Nm2 ≠ 0 := by
    dsimp only [w_Nm1, w_Nm2]
    exact div_sub_div_ne_zero hB_Nm1 hB_Nm2 hw_diff1
  have hw2_div : w_Nm2_N - w_Nm2 ≠ 0 := by
    dsimp only [w_Nm2_N, w_Nm2]
    exact div_sub_div_ne_zero hD_Nm1 hB_Nm2 hw_diff2
  have hw3_div : w_Nm2_Np1 - w_Nm2 ≠ 0 := by
    dsimp only [w_Nm2_Np1, w_Nm2]
    exact div_sub_div_ne_zero hH_Nm1 hB_Nm2 hw_diff3
  have hEB_ne : E_Nm1 * B_Nm1 - A_Nm1 * H_Nm1 ≠ 0 := by
    rw [hjac2]; exact mul_ne_zero hDelNp1_11 hDel22_Nm1N
  have hAD_Nm1_ne : A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2 ≠ 0 := by
    intro h0; apply hw_diff2; linear_combination -h0
  have hAD_Nm1_ne' : C_Nm1 * B_Nm2 - A_Nm2 * D_Nm1 ≠ 0 := by
    intro h0; apply hw_diff2; linear_combination h0
  have hAH_Nm1_ne : A_Nm2 * H_Nm1 - B_Nm2 * E_Nm1 ≠ 0 := by
    intro h0; apply hw_diff3; linear_combination -h0
  have hAH_Nm1_ne' : E_Nm1 * B_Nm2 - A_Nm2 * H_Nm1 ≠ 0 := by
    intro h0; apply hw_diff3; linear_combination h0
  have h1_w2_field : 1 - w_Nm2 ^ 2 ≠ 0 := by
    dsimp only [w_Nm2]
    rw [div_pow, one_sub_div (pow_ne_zero 2 hB_Nm2)]
    exact div_ne_zero h1_w2 (pow_ne_zero 2 hB_Nm2)
  have hw1_3 : w_Nm1 - w_Nm2_Np1 ≠ 0 := by
    dsimp only [w_Nm1, w_Nm2_Np1]
    exact div_sub_div_ne_zero hB_Nm1 hH_Nm1 fun h ↦ hEB_ne (by linear_combination -h)
  have hw1_2 : w_Nm1 - w_Nm2_N = (A_Nm1 * D_Nm1 - C_Nm1 * B_Nm1) / (B_Nm1 * D_Nm1) := by
    dsimp only [w_Nm1, w_Nm2_N]; rw [div_sub_div _ _ hB_Nm1 hD_Nm1]; ring
  have hw1_3_eq : w_Nm1 - w_Nm2_Np1 = (A_Nm1 * H_Nm1 - E_Nm1 * B_Nm1) / (B_Nm1 * H_Nm1) := by
    dsimp only [w_Nm1, w_Nm2_Np1]; rw [div_sub_div _ _ hB_Nm1 hH_Nm1]; ring
  have hw3_0_eq : w_Nm2_Np1 - w_Nm2 = (E_Nm1 * B_Nm2 - A_Nm2 * H_Nm1) / (H_Nm1 * B_Nm2) := by
    dsimp only [w_Nm2_Np1, w_Nm2]; rw [div_sub_div _ _ hH_Nm1 hB_Nm2]; ring
  have hw2_0_eq : w_Nm2_N - w_Nm2 = (C_Nm1 * B_Nm2 - A_Nm2 * D_Nm1) / (D_Nm1 * B_Nm2) := by
    dsimp only [w_Nm2_N, w_Nm2]; rw [div_sub_div _ _ hD_Nm1 hB_Nm2]; ring
  have ha_num_eq : a_Nm2_N - a_Nm1 =
      ((1 - w_Nm2 ^ 2) * (w_Nm1 - w_Nm2_N)) / ((w_Nm2_N - w_Nm2) * (w_Nm1 - w_Nm2)) :=
    a_sub_a_eq hw1_div hw2_div
  have ha_den_eq : a_Nm2_Np1 - a_Nm1 =
      ((1 - w_Nm2 ^ 2) * (w_Nm1 - w_Nm2_Np1)) / ((w_Nm2_Np1 - w_Nm2) * (w_Nm1 - w_Nm2)) :=
    a_sub_a_eq hw1_div hw3_div
  have ha_den_ne : a_Nm2_Np1 - a_Nm1 ≠ 0 := by
    rw [ha_den_eq]
    exact div_ne_zero (mul_ne_zero h1_w2_field hw1_3) (mul_ne_zero hw3_div hw1_div)
  have ha_ratio : (a_Nm2_N - a_Nm1) / (a_Nm2_Np1 - a_Nm1) =
      ((C_Nm1 * B_Nm1 - A_Nm1 * D_Nm1) * (E_Nm1 * B_Nm2 - A_Nm2 * H_Nm1)) /
        ((E_Nm1 * B_Nm1 - A_Nm1 * H_Nm1) * (C_Nm1 * B_Nm2 - A_Nm2 * D_Nm1)) := by
    rw [ha_num_eq, ha_den_eq, div_div_div_eq]
    have hdL : (w_Nm2_N - w_Nm2) * (w_Nm1 - w_Nm2) ≠ 0 := mul_ne_zero hw2_div hw1_div
    have h1 : (((1 - w_Nm2 ^ 2) * (w_Nm1 - w_Nm2_N)) * ((w_Nm2_Np1 - w_Nm2) * (w_Nm1 - w_Nm2))) /
        (((w_Nm2_N - w_Nm2) * (w_Nm1 - w_Nm2)) * ((1 - w_Nm2 ^ 2) * (w_Nm1 - w_Nm2_Np1))) =
        ((w_Nm1 - w_Nm2_N) * (w_Nm2_Np1 - w_Nm2)) /
          ((w_Nm2_N - w_Nm2) * (w_Nm1 - w_Nm2_Np1)) := by
      rw [div_eq_div_iff]
      · ring
      · exact mul_ne_zero hdL (mul_ne_zero h1_w2_field hw1_3)
      · exact mul_ne_zero hw2_div hw1_3
    rw [h1, hw1_2, hw3_0_eq, hw2_0_eq, hw1_3_eq, div_mul_div_comm, div_mul_div_comm,
      div_div_div_eq, div_eq_div_iff]
    · ring
    · simp only [ne_eq, mul_eq_zero, not_or]
      exact ⟨⟨⟨hB_Nm1, hD_Nm1⟩, ⟨hH_Nm1, hB_Nm2⟩⟩,
        ⟨hAD_Nm1_ne', fun h ↦ hEB_ne (by linear_combination -h)⟩⟩
    · exact mul_ne_zero hEB_ne hAD_Nm1_ne'
  set R1 := lam (k + 3) ^ 2 * (A_Nm2 * H_Nm1 - B_Nm2 * E_Nm1) * (A_Nm1 * D_N - C_N * B_Nm1) -
    lam (k + 1) ^ 2 * (E_Nm1 * D_N - C_N * H_Nm1) * (A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2)
  set R2 := lam (k + 2) ^ 2 * (A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2) * (A_Nm1 * B_N - A_N * B_Nm1) -
    lam (k + 1) ^ 2 * (C_Nm1 * B_N - A_N * D_Nm1) * (A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2)
  set R3_in := lam (k + 3) ^ 2 * M_NNp1_NNp1 * M_N12 - lam (k + 1) ^ 2 * M_DelNm1 * M_Nm112
  set R4_in := lam (k + 2) ^ 2 * M_N_Np1 * M_N12 - lam (k + 1) ^ 2 * M_DelNm1 * M_Nm1Np112
  have hR1_eq : R1 = M_DelNp1 * M_Nm1N12 * R3_in := by
    dsimp only [R1, R3_in]
    linear_combination
      (lam (k + 3) ^ 2 * M_NNp1_NNp1 * M_Nm1N12) * hplu3 +
      (lam (k + 3) ^ 2 * (A_Nm1 * D_N - C_N * B_Nm1)) * hplu5 -
      (lam (k + 1) ^ 2 * M_DelNm1 * M_Nm1N12) * hplu4 -
      (lam (k + 1) ^ 2 * (E_Nm1 * D_N - C_N * H_Nm1)) * hplu1_prev
  have hR2_eq : R2 = M_DelN * M_Nm1N12 * R4_in := by
    dsimp only [R2, R4_in]
    linear_combination
      (lam (k + 2) ^ 2 * M_N_Np1 * M_Nm1N12) * hplu1 +
      (lam (k + 2) ^ 2 * (A_Nm1 * B_N - A_N * B_Nm1)) * hplu3_prev -
      (lam (k + 1) ^ 2 * M_DelNm1 * M_Nm1N12) * hplu2 -
      (lam (k + 1) ^ 2 * (C_Nm1 * B_N - A_N * D_Nm1)) * hplu1_prev
  have hNp1p2_ne : M_Np1p2_12 ≠ 0 := by
    intro h0; apply hAB_Np1; linear_combination hplu1_next + M_DelNp1_full * h0
  have hR4_in_ne : R4_in ≠ 0 := by
    intro h0
    have hzero : M_Np1p2_12 * M_33 = 0 := by linear_combination -hR4 + pLam * h0
    exact mul_ne_zero hNp1p2_ne hDel33 hzero
  have hR2_ne : R2 ≠ 0 := by
    rw [hR2_eq]; exact mul_ne_zero (mul_ne_zero hDelN hDel22_Nm1N) hR4_in_ne
  have hAB_BA' : A_Nm1 * B_N - A_N * B_Nm1 ≠ 0 := by
    intro h0; apply hAB_BA; linear_combination h0
  have hAD_BC' : A_Nm1 * D_N - C_N * B_Nm1 ≠ 0 := by
    intro h0; apply hAD_BC; linear_combination h0
  set S_den1 := lam (k + 2) * (A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2) * (A_Nm1 * B_N - A_N * B_Nm1)
  set S_den2 := lam (k + 3) * (A_Nm2 * H_Nm1 - B_Nm2 * E_Nm1) * (A_Nm1 * D_N - C_N * B_Nm1)
  have hS_den1_ne : S_den1 ≠ 0 := mul_ne_zero (mul_ne_zero hlamNm1 hAD_Nm1_ne) hAB_BA'
  have hS_den2_ne : S_den2 ≠ 0 := mul_ne_zero (mul_ne_zero hlamN hAH_Nm1_ne) hAD_BC'
  have hsig_N_eq : lam (k + 2) - lam (k + 1) * sig_N_Nm1 = R2 / S_den1 := by
    dsimp only [sig_N_Nm1, R2]
    change lam (k + 2) - lam (k + 1) * (_ / S_den1) = _
    rw [mul_div_assoc', eq_div_iff hS_den1_ne, sub_mul, div_mul_cancel₀ _ hS_den1_ne]
    dsimp only [S_den1]; ring
  have hsig_Np1_eq : lam (k + 3) - lam (k + 1) * sig_Np1_Nm1 = R1 / S_den2 := by
    dsimp only [sig_Np1_Nm1, R1]
    change lam (k + 3) - lam (k + 1) * (_ / S_den2) = _
    rw [mul_div_assoc', eq_div_iff hS_den2_ne, sub_mul, div_mul_cancel₀ _ hS_den2_ne]
    dsimp only [S_den2]; ring
  have hsig_den_ne : lam (k + 2) - lam (k + 1) * sig_N_Nm1 ≠ 0 := by
    rw [hsig_N_eq]; exact div_ne_zero hR2_ne hS_den1_ne
  have hsig_ratio :
      (lam (k + 3) - lam (k + 1) * sig_Np1_Nm1) / (lam (k + 2) - lam (k + 1) * sig_N_Nm1) =
      (lam (k + 2) * R1 * (A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2) * (A_Nm1 * B_N - A_N * B_Nm1)) /
      (lam (k + 3) * R2 * (A_Nm2 * H_Nm1 - B_Nm2 * E_Nm1) * (A_Nm1 * D_N - C_N * B_Nm1)) := by
    rw [hsig_Np1_eq, hsig_N_eq, div_div_div_eq, div_eq_div_iff]
    · dsimp only [S_den1, S_den2]; ring
    · exact mul_ne_zero hS_den2_ne hR2_ne
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlamN hR2_ne) hAH_Nm1_ne) hAD_BC'
  rw [ha_ratio, hsig_ratio]
  have hsin5 :
      (((C_Nm1 * B_Nm1 - A_Nm1 * D_Nm1) * (E_Nm1 * B_Nm2 - A_Nm2 * H_Nm1)) /
        ((E_Nm1 * B_Nm1 - A_Nm1 * H_Nm1) * (C_Nm1 * B_Nm2 - A_Nm2 * D_Nm1))) *
      ((lam (k + 2) * R1 * (A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2) * (A_Nm1 * B_N - A_N * B_Nm1)) /
      (lam (k + 3) * R2 * (A_Nm2 * H_Nm1 - B_Nm2 * E_Nm1) * (A_Nm1 * D_N - C_N * B_Nm1))) =
      (lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) * R3_in) /
        (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * R4_in) := by
    rw [hjac1, hjac2, hR1_eq, hR2_eq, div_mul_div_comm, div_eq_div_iff]
    · ring
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hDelNp1_11 hDel22_Nm1N) hAD_Nm1_ne')
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hlamN
          (mul_ne_zero (mul_ne_zero hDelN hDel22_Nm1N) hR4_in_ne)) hAH_Nm1_ne) hAD_BC')
    · exact mul_ne_zero (mul_ne_zero hlamN hAD_BC') hR4_in_ne
  rw [hsin5]
  have hDel33_prod_ne : pLam * M_33 ≠ 0 := mul_ne_zero hlam_prod hDel33
  have hsin7_1' :
      (lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) * R3_in) /
        (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * R4_in) =
      (lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) * M_Np1_Np2_12) /
        (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * M_Np1p2_12) := by
    have hR3' : pLam * R3_in = M_Np1_Np2_12 * M_33 := hR3
    have hR4' : pLam * R4_in = M_Np1p2_12 * M_33 := hR4
    have hden1 : lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * R4_in ≠ 0 :=
      mul_ne_zero (mul_ne_zero hlamN hAD_BC') hR4_in_ne
    have hden2 : lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * M_Np1p2_12 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hlamN hAD_BC') hNp1p2_ne
    rw [div_eq_div_iff hden1 hden2]
    apply mul_right_cancel₀ hDel33_prod_ne
    calc
      lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) * R3_in *
          (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * M_Np1p2_12) * (pLam * M_33) =
        lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) *
          (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1)) * (pLam * R3_in) * (M_Np1p2_12 * M_33) := by
        ring
      _ = lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) *
          (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1)) * (M_Np1_Np2_12 * M_33) * (pLam * R4_in) := by
        rw [hR3', ← hR4']
      _ = lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) * M_Np1_Np2_12 *
          (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * R4_in) * (pLam * M_33) := by ring
  rw [hsin7_1']
  have hDelNp1_full_ne : M_DelNp1_full ≠ 0 := by
    intro h0; apply hAB_Np1; linear_combination hplu1_next + h0 * M_Np1p2_12
  have hden2 : lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * M_Np1p2_12 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlamN hAD_BC') hNp1p2_ne
  have hden3 : lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * (A_N * B_Np1 - B_N * A_Np1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlamN hAD_BC') hAB_Np1
  change _ = (lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) * (C_N * B_Np1 - A_Np1 * D_N)) /
    (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * (A_N * B_Np1 - B_N * A_Np1))
  rw [div_eq_div_iff hden2 hden3]
  apply mul_right_cancel₀ hDelNp1_full_ne
  calc
    lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) * M_Np1_Np2_12 *
        (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * (A_N * B_Np1 - B_N * A_Np1)) *
        M_DelNp1_full =
      lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) *
        (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1)) *
        (M_DelNp1_full * M_Np1_Np2_12) * (A_N * B_Np1 - A_Np1 * B_N) := by ring
    _ = lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) *
        (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1)) *
        (C_N * B_Np1 - A_Np1 * D_N) * (M_DelNp1_full * M_Np1p2_12) := by
      rw [← hplu2_next, hplu1_next]
    _ = lam (k + 2) * (A_Nm1 * B_N - A_N * B_Nm1) * (C_N * B_Np1 - A_Np1 * D_N) *
        (lam (k + 3) * (A_Nm1 * D_N - C_N * B_Nm1) * M_Np1p2_12) * M_DelNp1_full := by ring

/-- **Theorem 1 inductive step for `w_{\widehat{N+1}}` (`\eqref{wn4}`, `\eqref{wn3}`)**:
for every `N = M + 2 ≥ 2`, substituting `w_{\widehat{N-1}} = A_{N-1}/B_{N-1}`,
`w_{\widehat{N}} = A_N/B_N`, `w_{\widehat{N-1}N+1} = C_N/D_N`, and `σ^{N+1}_{\widehat{N}}`
(`\eqref{sin3}`) into `\eqref{wn4}` yields `w_{\widehat{N+1}} = A_{N+1}/B_{N+1}`. -/
theorem theorem1_step_w (M : ℕ) (lam a b : ℕ → ℝ)
    (hlamN : lam (M + 1) ≠ 0)
    (hlamNp1 : lam (M + 2) ≠ 0)
    (hB_Nm1 : gxMinorB (M + 1) (by omega) lam a b ≠ 0)
    (hB_N : gxMinorB (M + 2) (by omega) lam a b ≠ 0)
    (hD_N : gxMinorD (M + 2) (by omega) lam a b ≠ 0)
    (hB_Np1 : gxMinorB (M + 3) (by omega) lam a b ≠ 0)
    (hAD_BC : gxMinorA (M + 1) lam a b * gxMinorD (M + 2) (by omega) lam a b -
      gxMinorB (M + 1) (by omega) lam a b *
        gxMinorC (M + 2) (by omega) lam a b ≠ 0)
    (hAB_BA : gxMinorA (M + 1) lam a b * gxMinorB (M + 2) (by omega) lam a b -
      gxMinorB (M + 1) (by omega) lam a b * gxMinorA (M + 2) lam a b ≠ 0)
    (hAB_Np1 : gxMinorA (M + 2) lam a b * gxMinorB (M + 3) (by omega) lam a b -
      gxMinorB (M + 2) (by omega) lam a b * gxMinorA (M + 3) lam a b ≠ 0)
    (hDelNp1 : gxDelta (M + 3) lam a b ≠ 0)
    (hDel22_N : gxDeltaDel22 (M + 1) lam a b
      ⟨M + 1, by omega⟩ (Fin.last (M + 2))
      (0 : Fin (M + 3)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0) :
    let A_Nm1 := gxMinorA (M + 1) lam a b
    let B_Nm1 := gxMinorB (M + 1) (by omega) lam a b
    let A_N := gxMinorA (M + 2) lam a b
    let B_N := gxMinorB (M + 2) (by omega) lam a b
    let C_N := gxMinorC (M + 2) (by omega) lam a b
    let D_N := gxMinorD (M + 2) (by omega) lam a b
    let A_Np1 := gxMinorA (M + 3) lam a b
    let B_Np1 := gxMinorB (M + 3) (by omega) lam a b
    let w_Nm1 := A_Nm1 / B_Nm1
    let w_N := A_N / B_N
    let w_Nm1_Np1 := C_N / D_N
    let sig_Np1_N :=
      (lam (M + 1) * (A_Nm1 * B_N - A_N * B_Nm1) * (C_N * B_Np1 - A_Np1 * D_N)) /
        (lam (M + 2) * (A_Nm1 * D_N - B_Nm1 * C_N) * (A_N * B_Np1 - B_N * A_Np1))
    (lam (M + 2) * sig_Np1_N * w_N * (w_Nm1_Np1 - w_Nm1) +
      lam (M + 1) * w_Nm1_Np1 * (w_Nm1 - w_N)) /
      (lam (M + 2) * sig_Np1_N * (w_Nm1_Np1 - w_Nm1) +
        lam (M + 1) * (w_Nm1 - w_N)) = A_Np1 / B_Np1 := by
  intro A_Nm1 B_Nm1 A_N B_N C_N D_N A_Np1 B_Np1 w_Nm1 w_N w_Nm1_Np1 sig_Np1_N
  set M_DelNp1_full := gxDelta (M + 3) lam a b
  set M_N12 := gxDeltaDel22 (M + 1) lam a b
    ⟨M + 1, by omega⟩ (Fin.last (M + 2))
    (0 : Fin (M + 3)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
    (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Np1_Np2_12 := gxDeltaDel22 (M + 2) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 3))
    (0 : Fin (M + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Np1p2_12 := gxDeltaDel22 (M + 2) lam a b ⟨M + 2, by omega⟩ (Fin.last (M + 3))
    (0 : Fin (M + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  have hplu1_next : A_N * B_Np1 - A_Np1 * B_N = M_DelNp1_full * M_Np1p2_12 :=
    appendix_plu2_1_next M lam a b
  have hplu2_next : C_N * B_Np1 - A_Np1 * D_N = M_DelNp1_full * M_Np1_Np2_12 :=
    appendix_plu2_2_next M lam a b
  have hjacA : M_Np1_Np2_12 * A_N - M_Np1p2_12 * C_N = A_Np1 * M_N12 :=
    appendix_jac_A_next M lam a b
  have hjacB : M_Np1_Np2_12 * B_N - M_Np1p2_12 * D_N = B_Np1 * M_N12 :=
    appendix_jac_B_next M lam a b
  set P := (A_Nm1 * B_N - A_N * B_Nm1) * (C_N * B_Np1 - A_Np1 * D_N)
  set Q := (A_Nm1 * D_N - B_Nm1 * C_N) * (A_N * B_Np1 - B_N * A_Np1)
  set num_w := P * A_N * (C_N * B_Nm1 - A_Nm1 * D_N) +
    Q * C_N * (A_Nm1 * B_N - A_N * B_Nm1)
  set den_w := P * B_N * (C_N * B_Nm1 - A_Nm1 * D_N) +
    Q * D_N * (A_Nm1 * B_N - A_N * B_Nm1)
  set scale := -((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) *
    M_DelNp1_full * M_N12)
  have hnum_eq : num_w = scale * A_Np1 := by
    dsimp only [num_w, P, Q, scale]
    linear_combination
      (-((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * A_N)) * hplu2_next +
      ((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * C_N) * hplu1_next -
      ((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * M_DelNp1_full) * hjacA
  have hden_eq : den_w = scale * B_Np1 := by
    dsimp only [den_w, P, Q, scale]
    linear_combination
      (-((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * B_N)) * hplu2_next +
      ((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * D_N) * hplu1_next -
      ((A_Nm1 * B_N - A_N * B_Nm1) * (A_Nm1 * D_N - B_Nm1 * C_N) * M_DelNp1_full) * hjacB
  have hAB_BA' : A_Nm1 * B_N - A_N * B_Nm1 ≠ 0 := by
    intro h0; apply hAB_BA; linear_combination h0
  have hscale_ne : scale ≠ 0 := by
    dsimp only [scale]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hAB_BA' hAD_BC) hDelNp1)
      hDel22_N)
  have hden_w_ne : den_w ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero hscale_ne hB_Np1
  have hQ_ne : Q ≠ 0 := mul_ne_zero hAD_BC hAB_Np1
  have hD_sig_ne : lam (M + 2) * Q ≠ 0 := mul_ne_zero hlamNp1 hQ_ne
  have hDw_ne : Q * B_Nm1 * B_N * D_N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hQ_ne hB_Nm1) hB_N) hD_N
  have hs : sig_Np1_N = (lam (M + 1) * P) / (lam (M + 2) * Q) := by
    dsimp only [sig_Np1_N, P, Q]; ring
  have hw1 : w_Nm1_Np1 - w_Nm1 = (C_N * B_Nm1 - A_Nm1 * D_N) / (D_N * B_Nm1) := by
    dsimp only [w_Nm1_Np1, w_Nm1]; rw [div_sub_div _ _ hD_N hB_Nm1]; ring
  have hw2 : w_Nm1 - w_N = (A_Nm1 * B_N - A_N * B_Nm1) / (B_Nm1 * B_N) := by
    dsimp only [w_Nm1, w_N]; rw [div_sub_div _ _ hB_Nm1 hB_N]; ring
  have hB_Nm1' : B_Nm1 ≠ 0 := hB_Nm1
  have hB_N' : B_N ≠ 0 := hB_N
  have hD_N' : D_N ≠ 0 := hD_N
  have hden_lhs_eq : lam (M + 2) * sig_Np1_N * (w_Nm1_Np1 - w_Nm1) +
      lam (M + 1) * (w_Nm1 - w_N) = (lam (M + 1) * den_w) / (Q * B_Nm1 * B_N * D_N) := by
    rw [hs, hw1, hw2]
    dsimp only [den_w]
    field_simp [hlamNp1, hQ_ne, hD_N', hB_Nm1', hB_N']
  have hnum_lhs_eq : lam (M + 2) * sig_Np1_N * w_N * (w_Nm1_Np1 - w_Nm1) +
      lam (M + 1) * w_Nm1_Np1 * (w_Nm1 - w_N) =
      (lam (M + 1) * num_w) / (Q * B_Nm1 * B_N * D_N) := by
    rw [hs, hw1, hw2]
    dsimp only [w_N, w_Nm1_Np1, num_w]
    field_simp [hlamNp1, hQ_ne, hB_N', hD_N', hB_Nm1']
  rw [hnum_lhs_eq, hden_lhs_eq, div_div_div_cancel_right₀ hDw_ne,
    mul_div_mul_left _ _ hlamN, hnum_eq, hden_eq, mul_div_mul_left _ _ hscale_ne]

end Theorem1Step

/-! ### 3. Theorem 2 (`\eqref{an4}`, `\eqref{656}`) -/

section Theorem2

/-- **Equation `\eqref{an4}`**: substituting `w_{\widehat{N-1}} = A_{N-1} / B_{N-1}` and
`w_{\widehat{N}} = A_N / B_N` into `a_{\widehat{N}} = (1 - w_{\widehat{N-1}} w_{\widehat{N}}) /
(w_{\widehat{N}} - w_{\widehat{N-1}})` yields
`a_{\widehat{N}} = (A_{N-1} A_N - B_{N-1} B_N) / (A_{N-1} B_N - B_{N-1} A_N)`. -/
theorem gx_nbacklund_a_formula {K : Type*} [Field K]
    (A_prev B_prev A_curr B_curr : K)
    (hB_prev : B_prev ≠ 0) (hB_curr : B_curr ≠ 0)
    (hcross : A_prev * B_curr - B_prev * A_curr ≠ 0) :
    let w_prev := A_prev / B_prev
    let w_curr := A_curr / B_curr
    (1 - w_prev * w_curr) / (w_curr - w_prev) =
      (A_prev * A_curr - B_prev * B_curr) / (A_prev * B_curr - B_prev * A_curr) := by
  dsimp only
  have hdiff : A_curr / B_curr - A_prev / B_prev ≠ 0 := by
    intro h
    apply hcross
    have h1 : B_prev * B_curr * (A_curr / B_curr - A_prev / B_prev) = 0 := by rw [h, mul_zero]
    field_simp at h1
    linear_combination -h1
  have hcross' : B_prev * A_curr - A_prev * B_curr ≠ 0 := fun h ↦
    hcross (by linear_combination -h)
  field_simp
  ring

/-- **Telescoping product identity (`\eqref{expA}`–`\eqref{an2}`)**:
if `a_k = (1 - w_{k-1} w_k) / (w_k - w_{k-1})` for `k ≥ 1` with `w_{k-1} ≠ ±1`, `w_k ≠ 1`, then
`((w_{k-1} + 1) / (w_{k-1} - 1)) * ((a_k + 1) / (a_k - 1)) = (w_k + 1) / (w_k - 1)`. -/
theorem gx_nbacklund_telescope_step {K : Type*} [Field K]
    (w_prev w_curr : K)
    (hw_prev : w_prev ≠ 1) (hw_prev_m1 : w_prev ≠ -1)
    (hw_curr : w_curr ≠ 1) (hdiff : w_curr - w_prev ≠ 0) :
    let a_curr := (1 - w_prev * w_curr) / (w_curr - w_prev)
    ((w_prev + 1) / (w_prev - 1)) * ((a_curr + 1) / (a_curr - 1)) =
      (w_curr + 1) / (w_curr - 1) := by
  dsimp only
  have hp1 : w_prev - 1 ≠ 0 := sub_ne_zero.mpr hw_prev
  have hpm1 : w_prev + 1 ≠ 0 := by intro h; apply hw_prev_m1; linear_combination h
  have hc1 : w_curr - 1 ≠ 0 := sub_ne_zero.mpr hw_curr
  have ha_add : (1 - w_prev * w_curr) / (w_curr - w_prev) + 1 =
      (1 + w_curr) * (1 - w_prev) / (w_curr - w_prev) := by
    rw [div_add_one hdiff]; congr 1; ring
  have ha_sub : (1 - w_prev * w_curr) / (w_curr - w_prev) - 1 =
      (1 - w_curr) * (w_prev + 1) / (w_curr - w_prev) := by
    rw [div_sub_one hdiff]; congr 1; ring
  have haden : (1 - w_prev * w_curr) / (w_curr - w_prev) - 1 ≠ 0 := by
    rw [ha_sub]
    exact div_ne_zero (mul_ne_zero (fun h ↦ hc1 (by linear_combination -h)) hpm1) hdiff
  rw [ha_add, ha_sub, div_div_div_cancel_right₀ hdiff, div_mul_div_comm]
  have hdenL : (w_prev - 1) * ((1 - w_curr) * (w_prev + 1)) ≠ 0 :=
    mul_ne_zero hp1 (mul_ne_zero (fun h ↦ hc1 (by linear_combination -h)) hpm1)
  rw [div_eq_div_iff hdenL hc1]
  ring

/-- `N`-fold Bäcklund transformation for the spatial coordinate `x_{[\widehat{N}]}`
(`\eqref{656}`). -/
@[expose] noncomputable def gxNBacklundX (x A_N B_N : ℝ) : ℝ :=
  x - (1 / 2 : ℝ) * Real.log |(A_N + B_N) / (A_N - B_N)|

theorem gxNBacklundX_def (x A_N B_N : ℝ) :
    gxNBacklundX x A_N B_N = x - (1 / 2 : ℝ) * Real.log |(A_N + B_N) / (A_N - B_N)| := rfl

/-- `N`-fold Bäcklund transformation for the field `u_{[\widehat{N}]}` (`\eqref{656}`). -/
@[expose] noncomputable def gxNBacklundU (u_prev u_prev_x x_prev_x a_N : ℝ) : ℝ :=
  let c_N := Real.sqrt |a_N ^ 2 - 1|
  (1 / c_N) * (u_prev * a_N - u_prev_x / x_prev_x)

theorem gxNBacklundU_def (u_prev u_prev_x x_prev_x a_N : ℝ) :
    gxNBacklundU u_prev u_prev_x x_prev_x a_N =
      (1 / Real.sqrt |a_N ^ 2 - 1|) * (u_prev * a_N - u_prev_x / x_prev_x) := rfl

/-- `N`-fold Bäcklund transformation for the field `v_{[\widehat{N}]}` (`\eqref{656}`). -/
@[expose] noncomputable def gxNBacklundV
    (v_prev v_prev_x x_prev_x m_prev a_N a_N_x lam_N : ℝ) : ℝ :=
  let c_N := Real.sqrt |a_N ^ 2 - 1|
  (c_N / (a_N ^ 2 - 1)) *
    (v_prev * a_N - v_prev_x / x_prev_x -
      (1 / (lam_N ^ 2 * m_prev)) * (a_N_x / x_prev_x + a_N ^ 2 - 1))

theorem gxNBacklundV_def (v_prev v_prev_x x_prev_x m_prev a_N a_N_x lam_N : ℝ) :
    gxNBacklundV v_prev v_prev_x x_prev_x m_prev a_N a_N_x lam_N =
      (Real.sqrt |a_N ^ 2 - 1| / (a_N ^ 2 - 1)) *
        (v_prev * a_N - v_prev_x / x_prev_x -
          (1 / (lam_N ^ 2 * m_prev)) * (a_N_x / x_prev_x + a_N ^ 2 - 1)) := rfl

/-- **Theorem 2 (`\eqref{656}`)**:
given the `(N - 1)`-step coordinate `X_prev x = gxNBacklundX x A_prev B_prev`, non-vanishing
guards (`B_prev ≠ 0`, `B_N ≠ 0`, `A_prev ± B_prev ≠ 0`, `A_N ± B_N ≠ 0`,
`A_prev B_N - B_prev A_N ≠ 0`, `X_prev_x x ≠ 0`, `λ_N ≠ 0`, `m_prev ≠ 0`), and the `HasDerivAt`
spatial chain rule for `(u_prev, v_prev, a_N_fn, u_prev_x / X_prev_x)` factoring locally through
`X_prev`:
1. `gxBtX (X_prev x) a_N = gxNBacklundX x A_N B_N` and the `w_N`-ratio formula equals
   `gxNBacklundX x A_N B_N` (via `gx_nbacklund_telescope_step` and `Real.log_mul`);
2. iterated temporal invariance `Nat.iterate (fun s : ℝ ↦ s) N t = t`;
3. Eq. `\eqref{an4}` for `a_{\widehat{N}}` together with `a_{\widehat{N}}^2 - 1 ≠ 0` and
   `c_{\widehat{N}} = gxDarbouxC a_{\widehat{N}} ≠ 0`;
4. Eq. `\eqref{656}` for `u_{[\widehat{N}]}` matching `gxBtU` and `gxNBacklundU`;
5. Eq. `\eqref{656}` for `v_{[\widehat{N}]}` matching `gxBtV` and `gxNBacklundV`.

The full induction over `N` via `gxIterBtX` appears in
`Papers.arxiv_2301_02495.NBacklundTheorem2` (`theorem2_gx_n_backlund_full`). -/
theorem theorem2_gx_n_backlund
    (N : ℕ) (x t A_prev B_prev A_N B_N lam_N : ℝ)
    {X_prev X_prev_x u_prev u_prev_x v_prev v_prev_x a_N_fn U_X V_X U_XX A_X : ℝ → ℝ}
    {X_prev_xx u_prev_xx v_prev_x0 a_N_x u_X v_X u_XX a_X : ℝ}
    (hB_prev : B_prev ≠ 0) (hB_N : B_N ≠ 0)
    (hAB_prev_sum : A_prev + B_prev ≠ 0) (hAB_prev_diff : A_prev - B_prev ≠ 0)
    (hAB_sum : A_N + B_N ≠ 0) (hAB_diff : A_N - B_N ≠ 0)
    (hcross : A_prev * B_N - B_prev * A_N ≠ 0)
    (hXx : X_prev_x x ≠ 0) (hlam_N : lam_N ≠ 0)
    (hm_prev : u_prev x - (1 / X_prev_x x) *
      ((u_prev_xx * X_prev_x x - u_prev_x x * X_prev_xx) / X_prev_x x ^ 2) ≠ 0)
    (hX_prev : X_prev x = gxNBacklundX x A_prev B_prev)
    (hX : HasDerivAt X_prev (X_prev_x x) x)
    (hX_x : HasDerivAt X_prev_x X_prev_xx x)
    (hu : HasDerivAt u_prev (u_prev_x x) x)
    (hu_x : HasDerivAt u_prev_x u_prev_xx x)
    (hv : HasDerivAt v_prev v_prev_x0 x) (hv_val : v_prev_x x = v_prev_x0)
    (ha : HasDerivAt a_N_fn a_N_x x)
    (ha_val : a_N_fn x = (1 - (A_prev / B_prev) * (A_N / B_N)) /
      (A_N / B_N - A_prev / B_prev))
    (hu_fac : u_prev =ᶠ[nhds x] fun s ↦ U_X (X_prev s))
    (hv_fac : v_prev =ᶠ[nhds x] fun s ↦ V_X (X_prev s))
    (ha_fac : a_N_fn =ᶠ[nhds x] fun s ↦ A_X (X_prev s))
    (hux_fac : (fun s ↦ u_prev_x s / X_prev_x s) =ᶠ[nhds x] fun s ↦ U_XX (X_prev s))
    (hU_X : HasDerivAt U_X u_X (X_prev x))
    (hV_X : HasDerivAt V_X v_X (X_prev x))
    (hA_X : HasDerivAt A_X a_X (X_prev x))
    (hU_XX : HasDerivAt U_XX u_XX (X_prev x)) :
    let w_prev := A_prev / B_prev
    let w_N := A_N / B_N
    let a_N := (1 - w_prev * w_N) / (w_N - w_prev)
    let c_N := gxDarbouxC a_N
    let m_prev := u_prev x - (1 / X_prev_x x) *
      ((u_prev_xx * X_prev_x x - u_prev_x x * X_prev_xx) / X_prev_x x ^ 2)
    (gxBtX (X_prev x) a_N = gxNBacklundX x A_N B_N ∧
        x - (1 / 2 : ℝ) * Real.log |(w_N + 1) / (w_N - 1)| = gxNBacklundX x A_N B_N) ∧
      Nat.iterate (fun s : ℝ ↦ s) N t = t ∧
      (a_N_fn x = a_N ∧
        a_N = (A_prev * A_N - B_prev * B_N) / (A_prev * B_N - B_prev * A_N) ∧
        a_N ^ 2 - 1 ≠ 0 ∧ c_N ≠ 0) ∧
      gxBtU (u_prev x) u_X a_N c_N =
        gxNBacklundU (u_prev x) (u_prev_x x) (X_prev_x x) a_N ∧
      gxBtV (v_prev x) v_X (u_prev x - u_XX) lam_N a_N a_X c_N =
        gxNBacklundV (v_prev x) (v_prev_x x) (X_prev_x x) m_prev a_N a_N_x lam_N := by
  intro w_prev w_N a_N c_N m_prev
  have hw_diff : w_N - w_prev ≠ 0 := by
    dsimp only [w_N, w_prev]
    intro h
    apply hcross
    have h1 : B_prev * B_N * (A_N / B_N - A_prev / B_prev) = 0 := by rw [h, mul_zero]
    field_simp at h1
    linear_combination -h1
  have hw_prev_p1 : w_prev + 1 ≠ 0 := by
    dsimp only [w_prev]
    rw [div_add_one hB_prev]
    exact div_ne_zero hAB_prev_sum hB_prev
  have hw_prev_m1 : w_prev - 1 ≠ 0 := by
    dsimp only [w_prev]
    rw [div_sub_one hB_prev]
    exact div_ne_zero hAB_prev_diff hB_prev
  have hw_prev_ne_1 : w_prev ≠ 1 := sub_ne_zero.mp hw_prev_m1
  have hw_prev_ne_m1 : w_prev ≠ -1 := fun h ↦ hw_prev_p1 (by linear_combination h)
  have hw_N_p1 : w_N + 1 ≠ 0 := by
    dsimp only [w_N]
    rw [div_add_one hB_N]
    exact div_ne_zero hAB_sum hB_N
  have hw_N_m1 : w_N - 1 ≠ 0 := by
    dsimp only [w_N]
    rw [div_sub_one hB_N]
    exact div_ne_zero hAB_diff hB_N
  have hw_N_ne_1 : w_N ≠ 1 := sub_ne_zero.mp hw_N_m1
  have h1_wprev : 1 - w_prev ^ 2 ≠ 0 := by
    have hmul : -((w_prev + 1) * (w_prev - 1)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hw_prev_p1 hw_prev_m1)
    convert hmul using 1
    ring
  have h1_wN : 1 - w_N ^ 2 ≠ 0 := by
    have hmul : -((w_N + 1) * (w_N - 1)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hw_N_p1 hw_N_m1)
    convert hmul using 1
    ring
  have ha_sq_eq :
      a_N ^ 2 - 1 = ((1 - w_prev ^ 2) * (1 - w_N ^ 2)) / (w_N - w_prev) ^ 2 := by
    dsimp only [a_N]
    rw [div_pow, div_sub_one (pow_ne_zero 2 hw_diff)]
    congr 1
    ring
  have ha_sq : a_N ^ 2 - 1 ≠ 0 := by
    rw [ha_sq_eq]
    exact div_ne_zero (mul_ne_zero h1_wprev h1_wN) (pow_ne_zero 2 hw_diff)
  have hc_ne : c_N ≠ 0 := gxDarbouxC_ne_zero ha_sq
  have hw_prev_ratio :
      (w_prev + 1) / (w_prev - 1) = (A_prev + B_prev) / (A_prev - B_prev) := by
    dsimp only [w_prev]
    rw [div_add_one hB_prev, div_sub_one hB_prev, div_div_div_cancel_right₀ hB_prev]
  have hw_N_ratio : (w_N + 1) / (w_N - 1) = (A_N + B_N) / (A_N - B_N) := by
    dsimp only [w_N]
    rw [div_add_one hB_N, div_sub_one hB_N, div_div_div_cancel_right₀ hB_N]
  have htel :
      ((w_prev + 1) / (w_prev - 1)) * ((a_N + 1) / (a_N - 1)) = (w_N + 1) / (w_N - 1) :=
    gx_nbacklund_telescope_step w_prev w_N hw_prev_ne_1 hw_prev_ne_m1 hw_N_ne_1 hw_diff
  have ha_p1 : a_N + 1 ≠ 0 := fun h ↦ ha_sq (by linear_combination (a_N - 1) * h)
  have ha_m1 : a_N - 1 ≠ 0 := fun h ↦ ha_sq (by linear_combination (a_N + 1) * h)
  have hwp_ratio_ne : (w_prev + 1) / (w_prev - 1) ≠ 0 := div_ne_zero hw_prev_p1 hw_prev_m1
  have ha_ratio_ne : (a_N + 1) / (a_N - 1) ≠ 0 := div_ne_zero ha_p1 ha_m1
  have hquot :
      HasDerivAt (fun s ↦ u_prev_x s / X_prev_x s)
        ((u_prev_xx * X_prev_x x - u_prev_x x * X_prev_xx) / X_prev_x x ^ 2) x :=
    hu_x.div hX_x hXx
  have hu_eq : u_X * X_prev_x x = u_prev_x x :=
    ((hU_X.comp x hX).congr_of_eventuallyEq hu_fac).unique hu
  have hv_eq : v_X * X_prev_x x = v_prev_x0 :=
    ((hV_X.comp x hX).congr_of_eventuallyEq hv_fac).unique hv
  have ha_eq : a_X * X_prev_x x = a_N_x :=
    ((hA_X.comp x hX).congr_of_eventuallyEq ha_fac).unique ha
  have huXX_eq :
      u_XX * X_prev_x x = (u_prev_xx * X_prev_x x - u_prev_x x * X_prev_xx) / X_prev_x x ^ 2 :=
    ((hU_XX.comp x hX).congr_of_eventuallyEq hux_fac).unique hquot
  have hu_X_eq : u_X = u_prev_x x / X_prev_x x := (eq_div_iff hXx).mpr hu_eq
  have hv_X_eq : v_X = v_prev_x x / X_prev_x x := by
    rw [hv_val]
    exact (eq_div_iff hXx).mpr hv_eq
  have ha_X_eq : a_X = a_N_x / X_prev_x x := (eq_div_iff hXx).mpr ha_eq
  have hm_eq : u_prev x - u_XX = m_prev := by
    have huXX' :
        u_XX = (1 / X_prev_x x) *
          ((u_prev_xx * X_prev_x x - u_prev_x x * X_prev_xx) / X_prev_x x ^ 2) := by
      rw [← huXX_eq]
      field_simp [hXx]
    dsimp only [m_prev]
    rw [huXX']
  have hm_ne : m_prev ≠ 0 := hm_prev
  have hc_eq : c_N = Real.sqrt |a_N ^ 2 - 1| := gxDarbouxC_def a_N
  refine ⟨⟨?_, ?_⟩, ?_, ⟨ha_val, ?_, ha_sq, hc_ne⟩, ?_, ?_⟩
  · rw [hX_prev, gxBtX_def, gxNBacklundX_def, gxNBacklundX_def, ← hw_prev_ratio, ← hw_N_ratio,
      ← htel, abs_mul, Real.log_mul (abs_ne_zero.mpr hwp_ratio_ne) (abs_ne_zero.mpr ha_ratio_ne)]
    ring
  · rw [hw_N_ratio, gxNBacklundX_def]
  · rw [show (fun s : ℝ ↦ s) = id from rfl, Function.iterate_id N]
    rfl
  · exact gx_nbacklund_a_formula A_prev B_prev A_N B_N hB_prev hB_N hcross
  · rw [gxBtU_def, gxNBacklundU_def, hu_X_eq, hc_eq]
  · rw [gxBtV_def, gxNBacklundV_def, hv_X_eq, ha_X_eq, hm_eq, hc_eq]
    field_simp [hXx, hlam_N, hm_ne, ha_sq]

/-- **Non-vacuity witness for `theorem2_gx_n_backlund`**:
all non-vanishing, coordinate, `HasDerivAt`, and local-factorization hypotheses of
`theorem2_gx_n_backlund` hold jointly on an explicit non-degenerate configuration (`N = 2`,
`A_{prev} = 0`, `B_{prev} = 1`, `A_N = 1`, `B_N = 2`, `x = 0`, `t = 1`, `λ_N = 1`). -/
theorem theorem2_gx_n_backlund_nonvacuity :
    ∃ (N : ℕ) (x t A_prev B_prev A_N B_N lam_N : ℝ)
      (X_prev X_prev_x u_prev u_prev_x v_prev v_prev_x a_N_fn U_X V_X U_XX A_X : ℝ → ℝ)
      (X_prev_xx u_prev_xx v_prev_x0 a_N_x u_X v_X u_XX a_X : ℝ),
      1 ≤ N ∧ t ≠ 0 ∧ B_prev ≠ 0 ∧ B_N ≠ 0 ∧
        A_prev + B_prev ≠ 0 ∧ A_prev - B_prev ≠ 0 ∧
        A_N + B_N ≠ 0 ∧ A_N - B_N ≠ 0 ∧
        A_prev * B_N - B_prev * A_N ≠ 0 ∧
        X_prev_x x ≠ 0 ∧ lam_N ≠ 0 ∧
        u_prev x - (1 / X_prev_x x) *
          ((u_prev_xx * X_prev_x x - u_prev_x x * X_prev_xx) / X_prev_x x ^ 2) ≠ 0 ∧
        X_prev x = gxNBacklundX x A_prev B_prev ∧
        HasDerivAt X_prev (X_prev_x x) x ∧
        HasDerivAt X_prev_x X_prev_xx x ∧
        HasDerivAt u_prev (u_prev_x x) x ∧
        HasDerivAt u_prev_x u_prev_xx x ∧
        HasDerivAt v_prev v_prev_x0 x ∧
        v_prev_x x = v_prev_x0 ∧
        HasDerivAt a_N_fn a_N_x x ∧
        a_N_fn x = (1 - (A_prev / B_prev) * (A_N / B_N)) / (A_N / B_N - A_prev / B_prev) ∧
        (u_prev =ᶠ[nhds x] fun s ↦ U_X (X_prev s)) ∧
        (v_prev =ᶠ[nhds x] fun s ↦ V_X (X_prev s)) ∧
        (a_N_fn =ᶠ[nhds x] fun s ↦ A_X (X_prev s)) ∧
        ((fun s ↦ u_prev_x s / X_prev_x s) =ᶠ[nhds x] fun s ↦ U_XX (X_prev s)) ∧
        HasDerivAt U_X u_X (X_prev x) ∧
        HasDerivAt V_X v_X (X_prev x) ∧
        HasDerivAt A_X a_X (X_prev x) ∧
        HasDerivAt U_XX u_XX (X_prev x) := by
  refine ⟨2, 0, 1, 0, 1, 1, 2, 1,
    (fun s ↦ s), (fun _ ↦ 1), (fun s ↦ s + 2), (fun _ ↦ 1), (fun s ↦ s + 1), (fun _ ↦ 1),
    (fun s ↦ s + 2), (fun s ↦ s + 2), (fun s ↦ s + 1), (fun _ ↦ 1), (fun s ↦ s + 2),
    0, 0, 1, 1, 1, 1, 0, 1,
    by omega, one_ne_zero, one_ne_zero, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    one_ne_zero, one_ne_zero, by norm_num, ?_,
    hasDerivAt_id' 0, hasDerivAt_const 0 1,
    (hasDerivAt_id' 0).add_const 2, hasDerivAt_const 0 1,
    (hasDerivAt_id' 0).add_const 1, rfl,
    (hasDerivAt_id' 0).add_const 2, by norm_num,
    Filter.Eventually.of_forall (fun _ ↦ rfl), Filter.Eventually.of_forall (fun _ ↦ rfl),
    Filter.Eventually.of_forall (fun _ ↦ rfl), Filter.Eventually.of_forall (fun _ ↦ by norm_num),
    (hasDerivAt_id' 0).add_const 2, (hasDerivAt_id' 0).add_const 1,
    (hasDerivAt_id' 0).add_const 2, hasDerivAt_const 0 1⟩
  rw [gxNBacklundX_def, show |(0 + 1 : ℝ) / (0 - 1)| = 1 by norm_num, Real.log_one]
  norm_num

end Theorem2

end Papers.arxiv_2301_02495
