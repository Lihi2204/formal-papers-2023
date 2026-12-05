module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
public import Papers.arxiv_2308_12809.GTBasis
import Papers.arxiv_2308_12809.RacahContiguity
import Papers.arxiv_2308_12809.RacahRelations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Change of Basis for the Rotation `T` and Racah Polynomials (`arXiv:2308.12809v2`, Section 5)

This module formalizes Section 5 (`rotation-su3_v2.tex`, lines 665–927) and the inverse formula
`eq:ttaui` (lines 1003–1008):

* Action of `Ψ_T` on the `sl₂` Casimir `J`, `y`, and `h` (`eq:TJ`),
* Support constraints (`eq:11`, `eq:tau4t`) and the explicit formula `eq:ttaui` for `τ⁻¹`,
* Full `sl₃` intertwining `IsChangeOfBasis w rotT (tauMat w)` via Wilson's contiguity `(4.13)`,
  the four-term Racah contiguity `eq:quatre_racah`, weighted-adjoint duality, and Lie brackets,
* Weighted orthogonality `IsWeightedOrthogonal w (tauMat w)` and two-sided inverse identities
  `tauInvMat w * tauMat w = 1`, `tauMat w * tauInvMat w = 1`,
* Three-term Racah recurrence `eq:recN` from `J`,
* Proposition `prop_tau` (`eq:tau`) and Corollary `coro:symmetric_racah` (`eq:1row`, `eq:2row`).
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset

public section
noncomputable section

/-! ### Local Helper Equations for GT Pattern Offsets -/

private theorem d21_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_22 = Λ.k21 + (w.b - Λ.k22) := rfl

private theorem d21_11_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_11 = Λ.k21 + (w.b - Λ.k22) - Λ.k11 := rfl

private theorem d31_21_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d31_21 = w.a - Λ.k21 := rfl

private theorem d32_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d32_22 = w.b - Λ.k22 := rfl

private theorem gt_l_sum (w : Sl3Weight) : w.l31 + w.l32 + w.l33 = 0 := by
  simp only [Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring

private theorem fact_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem nat_succ_ne_zero (n : ℕ) : ((n + 1 : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

private theorem zpow_neg_one_sub_one (k : ℤ) :
    (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
  have h : k - 1 = k + (-1) := by ring
  rw [h, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_neg_one]
  ring

private theorem zpow_neg_one_add_one (k : ℤ) :
    (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

/-! ### 1. Action of `Ψ_T` on `J`, `y`, and `h` (`eq:TJ`) -/

/-- Under the rotation `T`, the `sl₂` Casimir `J` maps to `J̄` (`eq:TJ`, line 672). -/
theorem psiR_rotT_uJ : psiR rotT (uJ ℝ) = uJbar ℝ :=
  psi_rotT_uJ (psiR rotT) (psiR_uE rotT)

/-- Under the rotation `T`, `y` is fixed (`Ψ_T(y) = y`). -/
theorem psiR_rotT_uy : psiR rotT (uy ℝ) = uy ℝ :=
  psi_rotT_uy (psiR rotT) (psiR_uE rotT)

/-- Under the rotation `T`, `h` changes sign (`Ψ_T(h) = -h`). -/
theorem psiR_rotT_uh : psiR rotT (uh ℝ) = -uh ℝ :=
  psi_rotT_uh (psiR rotT) (psiR_uE rotT)

theorem psiGtMat_rotT_02 (w : Sl3Weight) : psiGtMat w rotT 0 2 = gtMat w 0 1 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]

theorem psiGtMat_rotT_10 (w : Sl3Weight) : psiGtMat w rotT 1 0 = -gtMat w 2 0 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]

theorem psiGtMat_rotT_21 (w : Sl3Weight) : psiGtMat w rotT 2 1 = -gtMat w 1 2 := by
  simp [psiGtMat_def, Fin.sum_univ_three, rotTMat_def]

/-! ### 2. Support Constraints (`eq:11`, `eq:tau4t`) and Explicit `τ⁻¹` Formula (`eq:ttaui`) -/

private theorem support_l11_iff {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w) :
    Λ'.l11 = Λ.l11 ↔ Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 := by
  simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l22_def]
  constructor
  · intro h
    have h' : (Λ'.k22 : ℝ) + (Λ'.k11 : ℝ) = (Λ.k22 : ℝ) + (Λ.k11 : ℝ) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (Λ'.k22 : ℝ) + (Λ'.k11 : ℝ) = (Λ.k22 : ℝ) + (Λ.k11 : ℝ) := by exact_mod_cast h
    linarith

private theorem support_sum2_iff {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w) :
    Λ.l21 + Λ.l22 = Λ'.l11 - Λ'.l21 - Λ'.l22 ↔
      Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a := by
  simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, Sl3GTPattern.l11_def,
    Sl3Weight.l32_def, Sl3Weight.l33_def]
  push_cast
  constructor
  · intro h
    have h' : (Λ.k21 : ℝ) + (Λ.k22 : ℝ) + (Λ'.k21 : ℝ) = (Λ'.k11 : ℝ) + (w.a : ℝ) := by
      linarith
    exact_mod_cast h'
  · intro h
    have h' : (Λ.k21 : ℝ) + (Λ.k22 : ℝ) + (Λ'.k21 : ℝ) = (Λ'.k11 : ℝ) + (w.a : ℝ) := by
      exact_mod_cast h
    linarith

/-- Support constraint `eq:l11`: `τ_{Λ', Λ} = 0` whenever `λ'_{11} ≠ λ_{11}`. -/
theorem tauMat_eq_zero_of_ne_l11 (w : Sl3Weight) {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.l11 ≠ Λ.l11) : tauMat w Λ' Λ = 0 := by
  rw [tauMat_def]
  exact ite_eq_right_iff.mpr fun hc => absurd ((support_l11_iff Λ' Λ).mpr hc.1) h

/-- Support constraint `eq:11` / `eq:tau4t`: `τ_{Λ', Λ} = 0` whenever
`λ_{21} + λ_{22} ≠ λ'_{11} - λ'_{21} - λ'_{22}`. -/
theorem tauMat_eq_zero_of_ne_sum2 (w : Sl3Weight) {Λ' Λ : Sl3GTPattern w}
    (h : Λ.l21 + Λ.l22 ≠ Λ'.l11 - Λ'.l21 - Λ'.l22) : tauMat w Λ' Λ = 0 := by
  rw [tauMat_def]
  exact ite_eq_right_iff.mpr fun hc => absurd ((support_sum2_iff Λ' Λ).mpr hc.2) h

/-- `tauInvMat` coincides with the weighted adjoint `weightedStar w (tauMat w)`. -/
theorem tauInvMat_eq_weightedStar (w : Sl3Weight) :
    tauInvMat w = weightedStar w (tauMat w) := by
  ext Λ Λ'; rw [tauInvMat_def, weightedStar_def]

theorem gtNormSq_mul_tFactor (w : Sl3Weight) (Λ : Sl3GTPattern w) :
    gtNormSq w Λ * tFactor w Λ.k21 Λ.k22 Λ.k11 =
      (w.a.factorial : ℝ) ^ 2 * (w.b.factorial : ℝ) * ((w.a + w.b + 1).factorial : ℝ) ^ 2 *
        ((w.a + w.b - (Λ.k22 + Λ.k11)).factorial : ℝ) := by
  rw [gtNormSq_def, tFactor_def, d21_22_eq, d21_11_eq, d31_21_eq, d32_22_eq]
  have h1 := fact_ne_zero (Λ.k21 + (w.b - Λ.k22) - Λ.k11)
  have h2 := fact_ne_zero (w.a - Λ.k21)
  have h3 := fact_ne_zero (w.a + (w.b - Λ.k22) + 1)
  have h4 := fact_ne_zero Λ.k22
  have h5 := fact_ne_zero Λ.k21
  have h6 := fact_ne_zero (Λ.k21 + w.b + 1)
  have h7 := nat_succ_ne_zero (Λ.k21 + (w.b - Λ.k22))
  have h8 := fact_ne_zero Λ.k11
  have h9 := fact_ne_zero (w.b - Λ.k22)
  field_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Explicit formula `eq:ttaui` (lines 1003–1008) for the inverse matrix `τ⁻¹`. -/
theorem tauInvMat_formula (w : Sl3Weight) (Λ Λ' : Sl3GTPattern w) :
    tauInvMat w Λ Λ' =
      if Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧
          Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a then
        tFactor w Λ.k21 Λ.k22 Λ.k11 *
          (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
          racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
            (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
            (Λ.l11 - w.l31 - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1)
      else 0 := by
  rw [tauInvMat_def, tauMat_def]
  split_ifs with h
  · have hprod : gtNormSq w Λ' * tFactor w Λ'.k21 Λ'.k22 Λ'.k11 =
        gtNormSq w Λ * tFactor w Λ.k21 Λ.k22 Λ.k11 := by
      rw [gtNormSq_mul_tFactor, gtNormSq_mul_tFactor, h.1]
    have hpos : gtNormSq w Λ ≠ 0 := (gtNormSq_pos w Λ).ne'
    have hdiv : (gtNormSq w Λ' / gtNormSq w Λ) * tFactor w Λ'.k21 Λ'.k22 Λ'.k11 =
        tFactor w Λ.k21 Λ.k22 Λ.k11 := by
      rw [div_mul_eq_mul_div, hprod, mul_div_cancel_left₀ _ hpos]
    rw [← mul_assoc, ← mul_assoc, hdiv]
  · simp

/-- Diagonal sign matrix `(-1)^{k22 + k11 + a}` relating `τ⁻¹` and `τ`. -/
def signDiag (w : Sl3Weight) : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  Matrix.diagonal fun Λ => (-1 : ℝ) ^ (Λ.k22 + Λ.k11 + w.a)

theorem signDiag_def (w : Sl3Weight) :
    signDiag w = Matrix.diagonal fun Λ => (-1 : ℝ) ^ (Λ.k22 + Λ.k11 + w.a) := by rfl

theorem signDiag_mul_self (w : Sl3Weight) : signDiag w * signDiag w = 1 := by
  ext Λ Λ'
  simp only [signDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · rw [← pow_add, ← two_mul, pow_mul]; norm_num
  · rfl

/-- Relation `τ⁻¹ = D τ` expressing the weighted adjoint in terms of `signDiag` and `τ`. -/
theorem tauInvMat_eq_signDiag_mul_tauMat (w : Sl3Weight) :
    tauInvMat w = signDiag w * tauMat w := by
  ext Λ Λ'
  rw [tauInvMat_formula, signDiag_def, Matrix.diagonal_mul, tauMat_def]
  have hcond :
      (Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) ↔
      (Λ.k22 + Λ.k11 = Λ'.k22 + Λ'.k11 ∧ Λ'.k21 + Λ'.k22 + Λ.k21 = Λ.k11 + w.a) := by
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1.symm, by omega⟩)
  split_ifs with h1 h2 h3
  · rw [racahTilde_gt_symm w Λ Λ' h1.1 h1.2]
    have hexp :
        ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) =
          ((Λ.k22 + Λ.k11 + w.a : ℕ) : ℤ) +
            ((Λ.k22 : ℤ) - (Λ'.k21 : ℤ) - (w.b : ℤ)) -
            2 * ((Λ.k21 + Λ.k22 : ℕ) : ℤ) := by
      have ha : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 := h1.1
      have hb : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a := h1.2
      omega
    have hpow : (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) =
        (-1 : ℝ) ^ (Λ.k22 + Λ.k11 + w.a) *
          (-1 : ℝ) ^ ((Λ.k22 : ℤ) - (Λ'.k21 : ℤ) - (w.b : ℤ)) := by
      rw [hexp, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast,
        _root_.zpow_mul, show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num, _root_.one_zpow, div_one]
    rw [hpow]; ring
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h3) h1
  · simp

private theorem gtMat_10_mul_signDiag (w : Sl3Weight) :
    gtMat w 1 0 * signDiag w = -(signDiag w * gtMat w 1 0) := by
  ext Λ' Λ
  simp only [signDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, gtMat_def]
  split_ifs with h
  · have hk : Λ.k22 + Λ.k11 + w.a = (Λ'.k22 + Λ'.k11 + w.a) + 1 := by omega
    rw [hk, pow_succ]; ring
  · ring

/-! ### 3. Intertwining Proof (`IsChangeOfBasis w rotT (tauMat w)`) -/

private theorem tFactor_shift_k21_k11 (w : Sl3Weight) (Λ' : Sl3GTPattern w)
    (hk21 : 1 ≤ Λ'.k21) (hk11 : 1 ≤ Λ'.k11) :
    tFactor w (Λ'.k21 - 1) Λ'.k22 (Λ'.k11 - 1) =
      tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
        (((Λ'.d21_22 : ℝ) / ((Λ'.d21_22 + 1 : ℕ) : ℝ)) *
         (((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) / (Λ'.k11 : ℝ)) *
         (((Λ'.k21 : ℝ) * ((Λ'.k21 + w.b + 1 : ℕ) : ℝ)) / ((Λ'.d31_21 + 1 : ℕ) : ℝ))) := by
  have hk21_le := Λ'.hk21; have hk22_le := Λ'.hk22; have hk11_le := Λ'.hk11
  rw [tFactor_def, tFactor_def, d21_22_eq, d31_21_eq]
  have e1 : Λ'.k21 - 1 + (w.b - Λ'.k22) + 1 = Λ'.k21 + (w.b - Λ'.k22) := by omega
  have e2 : w.a + w.b - (Λ'.k22 + (Λ'.k11 - 1)) = w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 := by omega
  have e3 : Λ'.k21 - 1 + (w.b - Λ'.k22) - (Λ'.k11 - 1) = Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11 := by
    omega
  have e4 : w.a - (Λ'.k21 - 1) = w.a - Λ'.k21 + 1 := by omega
  have f1 : Λ'.k11.factorial = Λ'.k11 * (Λ'.k11 - 1).factorial := by
    cases h : Λ'.k11 with | zero => omega | succ m => exact Nat.factorial_succ m
  have f2 : Λ'.k21.factorial = Λ'.k21 * (Λ'.k21 - 1).factorial := by
    cases h : Λ'.k21 with | zero => omega | succ m => exact Nat.factorial_succ m
  have f3 : (Λ'.k21 + w.b + 1).factorial =
      (Λ'.k21 + w.b + 1) * (Λ'.k21 - 1 + w.b + 1).factorial := by
    rw [show Λ'.k21 + w.b + 1 = (Λ'.k21 - 1 + w.b + 1) + 1 by omega]; exact Nat.factorial_succ _
  have f4 : (w.a + w.b - (Λ'.k22 + Λ'.k11) + 1).factorial =
      (w.a + w.b - (Λ'.k22 + Λ'.k11) + 1) * (w.a + w.b - (Λ'.k22 + Λ'.k11)).factorial :=
    Nat.factorial_succ _
  have f5 : (w.a - Λ'.k21 + 1).factorial = (w.a - Λ'.k21 + 1) * (w.a - Λ'.k21).factorial :=
    Nat.factorial_succ _
  rw [e1, e2, e3, e4, f1, f2, f3, f4, f5]; push_cast
  have hnz1 : ((Λ'.k21 + (w.b - Λ'.k22) + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
  have hnz2 : (Λ'.k11 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnz3 : ((w.a - Λ'.k21 + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
  have hnz4 : (Λ'.k21 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnz5 : ((Λ'.k21 + w.b + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
  push_cast at hnz1 hnz3 hnz5
  field_simp [hnz1, hnz2, hnz3, hnz4, hnz5, fact_ne_zero (Λ'.k21 - 1),
    fact_ne_zero (Λ'.k21 - 1 + w.b + 1), fact_ne_zero (Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11),
    fact_ne_zero (w.a + (w.b - Λ'.k22) + 1), fact_ne_zero (w.a - Λ'.k21),
    fact_ne_zero Λ'.k22, fact_ne_zero (Λ'.k11 - 1)]

private theorem tFactor_shift_k22_sub (w : Sl3Weight) (Λ' : Sl3GTPattern w) (hk22 : 1 ≤ Λ'.k22) :
    tFactor w Λ'.k21 (Λ'.k22 - 1) Λ'.k11 =
      tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
        ((((Λ'.d21_22 + 2 : ℕ) : ℝ) / ((Λ'.d21_22 + 1 : ℕ) : ℝ)) *
         (((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) * ((Λ'.d32_22 + 1 : ℕ) : ℝ) *
           (Λ'.k22 : ℝ)) /
         (((Λ'.d21_11 + 1 : ℕ) : ℝ) * ((w.a + Λ'.d32_22 + 2 : ℕ) : ℝ))) := by
  have hk21_le := Λ'.hk21; have hk22_le := Λ'.hk22; have hk11_le := Λ'.hk11
  rw [tFactor_def, tFactor_def, d21_22_eq, d21_11_eq, d32_22_eq]
  have e1 : Λ'.k21 + (w.b - (Λ'.k22 - 1)) + 1 = Λ'.k21 + (w.b - Λ'.k22) + 2 := by omega
  have e2 : w.a + w.b - (Λ'.k22 - 1 + Λ'.k11) = w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 := by omega
  have e3 : w.b - (Λ'.k22 - 1) = w.b - Λ'.k22 + 1 := by omega
  have e4 : Λ'.k21 + (w.b - (Λ'.k22 - 1)) - Λ'.k11 = Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11 + 1 := by
    omega
  have e5 : w.a + (w.b - (Λ'.k22 - 1)) + 1 = w.a + (w.b - Λ'.k22) + 2 := by omega
  have f1 : (w.a + w.b - (Λ'.k22 + Λ'.k11) + 1).factorial =
      (w.a + w.b - (Λ'.k22 + Λ'.k11) + 1) * (w.a + w.b - (Λ'.k22 + Λ'.k11)).factorial :=
    Nat.factorial_succ _
  have f2 : (w.b - Λ'.k22 + 1).factorial = (w.b - Λ'.k22 + 1) * (w.b - Λ'.k22).factorial :=
    Nat.factorial_succ _
  have f3 : (Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11 + 1).factorial =
      (Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11 + 1) * (Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11).factorial :=
    Nat.factorial_succ _
  have f4 : (w.a + (w.b - Λ'.k22) + 2).factorial =
      (w.a + (w.b - Λ'.k22) + 2) * (w.a + (w.b - Λ'.k22) + 1).factorial :=
    Nat.factorial_succ _
  have f5 : Λ'.k22.factorial = Λ'.k22 * (Λ'.k22 - 1).factorial := by
    cases h : Λ'.k22 with | zero => omega | succ m => exact Nat.factorial_succ m
  rw [e1, e2, e4, e5, e3, f1, f2, f3, f4, f5]; push_cast
  have hnz1 : ((Λ'.k21 + (w.b - Λ'.k22) + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
  have hnz2 : ((Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11 + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
  have hnz3 : ((w.a + (w.b - Λ'.k22) + 2 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
  have hnz4 : (Λ'.k22 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hnz1 hnz2 hnz3
  field_simp [hnz1, hnz2, hnz3, hnz4, fact_ne_zero Λ'.k21, fact_ne_zero (Λ'.k21 + w.b + 1),
    fact_ne_zero (Λ'.k21 + (w.b - Λ'.k22) - Λ'.k11), fact_ne_zero (w.a + (w.b - Λ'.k22) + 1),
    fact_ne_zero (w.a - Λ'.k21), fact_ne_zero (Λ'.k22 - 1)]

private theorem tauMat_mul_gtMat_01_apply (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    (tauMat w * gtMat w 0 1) Λ' Λ =
      if h : Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22) then
        tauMat w Λ' ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩ *
          ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1))
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · set ν₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩
    rw [Finset.sum_eq_single ν₀]
    · simp only [gtMat_def, ν₀, true_and, ite_true]
    · intro ν _ hne
      simp only [gtMat_def]
      split_ifs with hc
      · exfalso; apply hne; ext <;> [exact hc.1; exact hc.2.1; exact hc.2.2]
      · ring
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun ν _ => ?_
    simp only [gtMat_def]
    split_ifs with hc
    · exfalso; apply h; have := ν.hk11; omega
    · ring

private theorem gtMat_02_mul_tauMat_apply (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    (gtMat w 0 2 * tauMat w) Λ' Λ =
      (if h1 : 1 ≤ Λ'.k21 ∧ 1 ≤ Λ'.k11 then
        gtMat w 0 2 Λ' ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega, Λ'.hk22,
            by have := Λ'.hk11; omega⟩ *
          tauMat w ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega, Λ'.hk22,
            by have := Λ'.hk11; omega⟩ Λ
      else 0) +
      (if h2 : 1 ≤ Λ'.k22 then
        gtMat w 0 2 Λ' ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21, by have := Λ'.hk22; omega,
            by have := Λ'.hk11; have := Λ'.hk22; omega⟩ *
          tauMat w ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21, by have := Λ'.hk22; omega,
            by have := Λ'.hk11; have := Λ'.hk22; omega⟩ Λ
      else 0) := by
  have hsplit : ∀ μ : Sl3GTPattern w,
      gtMat w 0 2 Λ' μ * tauMat w μ Λ =
        (if Λ'.k21 = μ.k21 + 1 ∧ Λ'.k22 = μ.k22 ∧ Λ'.k11 = μ.k11 + 1 then
          gtMat w 0 2 Λ' μ * tauMat w μ Λ else 0) +
        (if Λ'.k21 = μ.k21 ∧ Λ'.k22 = μ.k22 + 1 ∧ Λ'.k11 = μ.k11 then
          gtMat w 0 2 Λ' μ * tauMat w μ Λ else 0) := fun μ => by
    by_cases c1 : Λ'.k21 = μ.k21 + 1 ∧ Λ'.k22 = μ.k22 ∧ Λ'.k11 = μ.k11 + 1
    · have c2 : ¬(Λ'.k21 = μ.k21 ∧ Λ'.k22 = μ.k22 + 1 ∧ Λ'.k11 = μ.k11) := fun h => by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd c1 h),
        ite_eq_right_iff.mpr (fun h => absurd h c2), add_zero]
    · by_cases c2 : Λ'.k21 = μ.k21 ∧ Λ'.k22 = μ.k22 + 1 ∧ Λ'.k11 = μ.k11
      · rw [ite_eq_right_iff.mpr (fun h => absurd h c1),
          ite_eq_left_iff.mpr (fun h => absurd c2 h), zero_add]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h c1),
          ite_eq_right_iff.mpr (fun h => absurd h c2), add_zero, gtMat_def]
        rw [ite_eq_right_iff.mpr (fun h => absurd h c1),
          ite_eq_right_iff.mpr (fun h => absurd h c2), zero_mul]
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun μ _ => hsplit μ), Finset.sum_add_distrib]
  congr 1
  · split_ifs with h1
    · set μ₁ : Sl3GTPattern w := ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1,
        by have := Λ'.hk21; omega, Λ'.hk22, by have := Λ'.hk11; omega⟩
      rw [Finset.sum_eq_single μ₁]
      · have hc : Λ'.k21 = μ₁.k21 + 1 ∧ Λ'.k22 = μ₁.k22 ∧ Λ'.k11 = μ₁.k11 + 1 := by
          dsimp only [μ₁]; omega
        exact ite_eq_left_iff.mpr fun h => absurd hc h
      · intro μ _ hne
        refine ite_eq_right_iff.mpr fun hc => ?_
        exfalso; apply hne; ext <;> [dsimp only [μ₁]; dsimp only [μ₁]; dsimp only [μ₁]] <;> omega
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun μ _ => ite_eq_right_iff.mpr fun hc => ?_
      exfalso; apply h1; omega
  · split_ifs with h2
    · set μ₂ : Sl3GTPattern w := ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21,
        by have := Λ'.hk22; omega, by have := Λ'.hk11; have := Λ'.hk22; omega⟩
      rw [Finset.sum_eq_single μ₂]
      · have hc : Λ'.k21 = μ₂.k21 ∧ Λ'.k22 = μ₂.k22 + 1 ∧ Λ'.k11 = μ₂.k11 := by
          dsimp only [μ₂]; omega
        exact ite_eq_left_iff.mpr fun h => absurd hc h
      · intro μ _ hne
        refine ite_eq_right_iff.mpr fun hc => ?_
        exfalso; apply hne; ext <;> [dsimp only [μ₂]; dsimp only [μ₂]; dsimp only [μ₂]] <;> omega
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun μ _ => ite_eq_right_iff.mpr fun hc => ?_
      exfalso; apply h2; omega

private theorem tauMat_02_lhs_eq {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w)
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 + 1)
    (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    (if h : Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22) then
      tauMat w Λ' ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩ *
        ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1))
    else 0) =
    tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
      (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
      (((Λ.d31_21 : ℝ) + (Λ.l11 - w.l31)) *
        ((Λ.d31_21 : ℝ) - (Λ.l11 - w.l31) + (w.l32 - w.l31 - 1) +
          (Λ.l21 + Λ.l22 + w.l33 - 1) + 1) *
        racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
          (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
          (Λ.l11 - w.l31) (-(Λ.l21 + Λ.l22) - w.l31 - 1)) := by
  set n := Λ.d31_21; set α := w.l32 - w.l31 - 1; set β := Λ.l21 + Λ.l22 + w.l33 - 1
  set γ := Λ.l11 - w.l31; set T0 := tFactor w Λ'.k21 Λ'.k22 Λ'.k11
  set S0 := (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ))
  have hF_lhs : ((n : ℝ) + γ) * ((n : ℝ) - γ + α + β + 1) =
      (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1) := by
    have hn_c : (n : ℝ) + (Λ.k21 : ℝ) = (w.a : ℝ) := by
      dsimp only [n]; rw [d31_21_eq]; exact_mod_cast Nat.sub_add_cancel Λ.hk21
    have hf1 : (n : ℝ) + γ = -(Λ.l21 - Λ.l11) := by
      simp only [γ, Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
        Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith
    have hf2 : (n : ℝ) - γ + α + β + 1 = -(Λ.l11 - Λ.l22 + 1) := by
      simp only [α, β, γ, Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
        Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith
    rw [hf1, hf2]; ring
  split_ifs with h
  · rw [tauMat_def]
    have hc : Λ'.k22 + Λ'.k11 = Λ.k22 + (Λ.k11 + 1) ∧
        Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a := ⟨by omega, hs2⟩
    rw [ite_eq_left_iff.mpr fun hn => absurd hc hn]
    have hγ_nu : (Sl3GTPattern.l11 ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩) -
        w.l31 - 1 = γ := by
          simp only [γ, Sl3GTPattern.l11_def, Sl3GTPattern.l22_def]; push_cast; ring
    have hl21_nu : (Sl3GTPattern.l21 ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩) = Λ.l21 := by
      simp only [Sl3GTPattern.l21_def]
    have hl22_nu : (Sl3GTPattern.l22 ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩) = Λ.l22 := by
      simp only [Sl3GTPattern.l22_def]
    have hd31_nu : (Sl3GTPattern.d31_21 ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩) = n := rfl
    rw [hγ_nu, hl21_nu, hl22_nu, hd31_nu, hF_lhs]
    change T0 * S0 * _ * _ = T0 * S0 * _; ring
  · have h0 : Λ.l21 - Λ.l11 = 0 := by
      have hk : Λ.k11 = Λ.k21 + (w.b - Λ.k22) := by have := Λ.hk11; omega
      have hkr : (Λ.k11 : ℝ) + (Λ.k22 : ℝ) = (Λ.k21 : ℝ) + (w.b : ℝ) :=
        by exact_mod_cast (by have := Λ.hk22; omega : Λ.k11 + Λ.k22 = Λ.k21 + w.b)
      simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
        Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith
    rw [hF_lhs, h0, zero_mul, zero_mul, mul_zero]

private theorem racah_alpha_val (w : Sl3Weight) : -(w.l32 - w.l31 - 1) - 1 = (w.a : ℝ) := by
  simp only [Sl3Weight.l31_def, Sl3Weight.l32_def]; push_cast; ring

private theorem racah_beta_delta_val (w : Sl3Weight) (Λ : Sl3GTPattern w) :
    -(Λ.l21 + Λ.l22 + w.l33 - 1) - (-(Λ.l21 + Λ.l22) - w.l31 - 1) - 1 =
      ((w.a + w.b + 1 : ℕ) : ℝ) := by
  simp only [Sl3Weight.l31_def, Sl3Weight.l33_def]; push_cast; ring

private theorem racah_gamma_val (w : Sl3Weight) (Λ : Sl3GTPattern w) :
    -(Λ.l11 - w.l31) = ((w.a + w.b - (Λ.k22 + Λ.k11) : ℕ) : ℝ) := by
  have hle : Λ.k22 + Λ.k11 ≤ w.a + w.b := by
    have := Λ.hk21; have := Λ.hk22; have := Λ.hk11; omega
  have hcast : ((w.a + w.b - (Λ.k22 + Λ.k11) : ℕ) : ℝ) + ((Λ.k22 + Λ.k11 : ℕ) : ℝ) =
      ((w.a + w.b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel hle
  simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l22_def, Sl3Weight.l31_def, Sl3Weight.l33_def]
  push_cast at hcast ⊢; linarith

private theorem racah_dx_val {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 + 1)
    (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    2 * (Λ'.d31_21 : ℝ) + (Λ.l11 - w.l31) + (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1 =
      -((Λ'.d21_22 + 1 : ℕ) : ℝ) := by
  have hx_c : (Λ'.d31_21 : ℝ) + (Λ'.k21 : ℝ) = (w.a : ℝ) := by
    rw [d31_21_eq]; exact_mod_cast Nat.sub_add_cancel Λ'.hk21
  have hd_c : ((Λ'.d21_22 : ℕ) : ℝ) + (Λ'.k22 : ℝ) = (Λ'.k21 : ℝ) + (w.b : ℝ) := by
    rw [d21_22_eq]; exact_mod_cast (by have := Λ'.hk22; omega :
      Λ'.k21 + (w.b - Λ'.k22) + Λ'.k22 = Λ'.k21 + w.b)
  have hs1r : (Λ'.k22 : ℝ) + (Λ'.k11 : ℝ) = (Λ.k22 : ℝ) + (Λ.k11 : ℝ) + 1 := by exact_mod_cast hs1
  have hs2r : (Λ.k21 : ℝ) + (Λ.k22 : ℝ) + (Λ'.k21 : ℝ) = (Λ'.k11 : ℝ) + (w.a : ℝ) := by
    exact_mod_cast hs2
  simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
    Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith

private theorem tauMat_02_rhs1_eq {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w)
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 + 1)
    (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    (if h1 : 1 ≤ Λ'.k21 ∧ 1 ≤ Λ'.k11 then
      gtMat w 0 2 Λ' ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega, Λ'.hk22,
          by have := Λ'.hk11; omega⟩ *
        tauMat w ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega, Λ'.hk22,
          by have := Λ'.hk11; omega⟩ Λ
    else 0) =
    tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
      (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
      (((Λ.l11 - w.l31) / (2 * (Λ'.d31_21 : ℝ) + (Λ.l11 - w.l31) +
        (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1)) *
        (((Λ'.d31_21 : ℝ) + (w.l32 - w.l31 - 1) + 1) *
          ((Λ'.d31_21 : ℝ) + (Λ.l21 + Λ.l22 + w.l33 - 1) +
            (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1) *
          racahTilde (Λ.d31_21 : ℤ) ((Λ'.d31_21 : ℤ) + 1)
            (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
            ((Λ.l11 - w.l31) - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1))) := by
  set n := Λ.d31_21; set x := Λ'.d31_21; set α := w.l32 - w.l31 - 1
  set β := Λ.l21 + Λ.l22 + w.l33 - 1; set γ := Λ.l11 - w.l31; set δ := -(Λ.l21 + Λ.l22) - w.l31 - 1
  set T0 := tFactor w Λ'.k21 Λ'.k22 Λ'.k11
  set S0 := (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ))
  have hx_c : (x : ℝ) + (Λ'.k21 : ℝ) = (w.a : ℝ) := by
    dsimp only [x]; rw [d31_21_eq]; exact_mod_cast Nat.sub_add_cancel Λ'.hk21
  have hxα : (x : ℝ) + α + 1 = -(Λ'.k21 : ℝ) := by
    simp only [α, Sl3Weight.l31_def, Sl3Weight.l32_def]; push_cast; linarith
  have hxβδ : (x : ℝ) + β + δ + 1 = -((Λ'.k21 + w.b + 1 : ℕ) : ℝ) := by
    simp only [β, δ, Sl3Weight.l31_def, Sl3Weight.l33_def]; push_cast; linarith
  split_ifs with h1
  · set μ₁ : Sl3GTPattern w := ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1,
      by have := Λ'.hk21; omega, Λ'.hk22, by have := Λ'.hk11; omega⟩
    have hg : gtMat w 0 2 Λ' μ₁ =
        ((Λ'.k11 : ℝ) * ((Λ'.d31_21 + 1 : ℕ) : ℝ)) / (Λ'.d21_22 : ℝ) := by
      rw [gtMat_def]
      have hc : Λ'.k21 = μ₁.k21 + 1 ∧ Λ'.k22 = μ₁.k22 ∧ Λ'.k11 = μ₁.k11 + 1 := by
        dsimp only [μ₁]; omega
      rw [ite_eq_left_iff.mpr fun hn => absurd hc hn]
      have h21 : ((Λ'.k21 - 1 : ℕ) : ℝ) + 1 = (Λ'.k21 : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel h1.1
      have h11 : ((Λ'.k11 - 1 : ℕ) : ℝ) + 1 = (Λ'.k11 : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel h1.2
      have hd : ((w.a - Λ'.k21 : ℕ) : ℝ) + (Λ'.k21 : ℝ) = (w.a : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel Λ'.hk21
      have hb : ((w.b - Λ'.k22 : ℕ) : ℝ) + (Λ'.k22 : ℝ) = (w.b : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel Λ'.hk22
      have he1 : μ₁.l11 - μ₁.l22 + 1 = (Λ'.k11 : ℝ) := by
        simp only [μ₁, Sl3GTPattern.l11_def, Sl3GTPattern.l22_def]; linarith
      have he2 : w.l31 - μ₁.l21 = ((Λ'.d31_21 + 1 : ℕ) : ℝ) := by
        simp only [μ₁, Sl3GTPattern.l21_def, Sl3Weight.l31_def, Sl3Weight.l32_def, d31_21_eq]
        push_cast; linarith
      have he3 : μ₁.l21 - μ₁.l22 + 1 = (Λ'.d21_22 : ℝ) := by
        simp only [μ₁, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, Sl3Weight.l32_def,
          Sl3Weight.l33_def, d21_22_eq]; push_cast; linarith
      rw [he1, he2, he3]
    have hc : μ₁.k22 + μ₁.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + μ₁.k21 = μ₁.k11 + w.a := by
      dsimp only [μ₁]; omega
    have hx_mu : (μ₁.d31_21 : ℤ) = (x : ℤ) + 1 := by
      simp only [μ₁, d31_21_eq, x]; have := Λ'.hk21; omega
    have hdx_val := racah_dx_val hs1 hs2
    have hγ_eq : γ = -((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) := by
      have : w.a + w.b - (Λ.k22 + Λ.k11) = w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 := by
        have := Λ'.hk21; have := Λ'.hk22; have := Λ'.hk11; omega
      linarith [racah_gamma_val w Λ, show ((w.a + w.b - (Λ.k22 + Λ.k11) : ℕ) : ℝ) =
        ((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) by exact_mod_cast this]
    have hd_nz : (Λ'.d21_22 : ℝ) ≠ 0 := by rw [d21_22_eq]; exact Nat.cast_ne_zero.mpr (by omega)
    have hd1_nz : ((Λ'.d21_22 + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
    have hk11_nz : (Λ'.k11 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h31_nz : ((Λ'.d31_21 + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
    have hcoeff :
        (((Λ'.k11 : ℝ) * ((Λ'.d31_21 + 1 : ℕ) : ℝ)) / (Λ'.d21_22 : ℝ)) *
          (((Λ'.d21_22 : ℝ) / ((Λ'.d21_22 + 1 : ℕ) : ℝ)) *
           (((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) / (Λ'.k11 : ℝ)) *
           (((Λ'.k21 : ℝ) * ((Λ'.k21 + w.b + 1 : ℕ) : ℝ)) / ((Λ'.d31_21 + 1 : ℕ) : ℝ))) =
          (γ / (2 * (x : ℝ) + γ + δ + 1)) * (((x : ℝ) + α + 1) * ((x : ℝ) + β + δ + 1)) := by
      rw [hdx_val, hxα, hxβδ, hγ_eq]
      field_simp [hd_nz, hd1_nz, hk11_nz, h31_nz]
    set R1 := racahTilde (n : ℤ) ((x : ℤ) + 1) α β (γ - 1) δ
    rw [hg, tauMat_def, ite_eq_left_iff.mpr fun hn => absurd hc hn, hx_mu]
    change _ * (tFactor w (Λ'.k21 - 1) Λ'.k22 (Λ'.k11 - 1) * S0 * R1) =
      T0 * S0 * ((γ / (2 * (x : ℝ) + γ + δ + 1)) * (((x : ℝ) + α + 1) * ((x : ℝ) + β + δ + 1) * R1))
    rw [tFactor_shift_k21_k11 w Λ' h1.1 h1.2]
    calc
      _ = T0 * S0 * (((((Λ'.k11 : ℝ) * ((Λ'.d31_21 + 1 : ℕ) : ℝ)) / (Λ'.d21_22 : ℝ)) *
            (((Λ'.d21_22 : ℝ) / ((Λ'.d21_22 + 1 : ℕ) : ℝ)) *
             (((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) / (Λ'.k11 : ℝ)) *
             (((Λ'.k21 : ℝ) * ((Λ'.k21 + w.b + 1 : ℕ) : ℝ)) /
               ((Λ'.d31_21 + 1 : ℕ) : ℝ)))) * R1) := by ring
      _ = _ := by rw [hcoeff]; ring
  · by_cases hk21 : Λ'.k21 = 0
    · rw [hxα, hk21, Nat.cast_zero, neg_zero, zero_mul, zero_mul, mul_zero, mul_zero]
    · have hk11 : Λ'.k11 = 0 := by omega
      have hk21_pos : 1 ≤ Λ'.k21 := by omega
      have hα_val := racah_alpha_val w; have hβδ_val := racah_beta_delta_val w Λ
      have hγ_val := racah_gamma_val w Λ
      have hn_α : (n : ℝ) ≤ -α - 1 := by
        rw [hα_val]; dsimp only [n]; rw [d31_21_eq]; exact_mod_cast Nat.sub_le w.a Λ.k21
      have hn_βδ : (n : ℝ) ≤ -β - δ - 1 := by
        rw [hβδ_val]; dsimp only [n]; rw [d31_21_eq]
        exact_mod_cast (by omega : w.a - Λ.k21 ≤ w.a + w.b + 1)
      have hn_γ : (n : ℝ) ≤ -(γ - 1) - 1 := by
        rw [show -(γ - 1) - 1 = -γ by ring, hγ_val]; dsimp only [n]; rw [d31_21_eq]
        exact_mod_cast (by have := Λ.hk21; have := Λ.hk22; have := Λ.hk11; omega :
          w.a - Λ.k21 ≤ w.a + w.b - (Λ.k22 + Λ.k11))
      have hR0 : racahTilde (n : ℤ) ((x : ℤ) + 1) α β (γ - 1) δ = 0 := by
        have hcast : ((x : ℤ) + 1) = ((x + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast]
        refine racahTilde_eq_zero_of_cancel_x_gamma (k := Λ'.k21 - 1) ?_ ?_ ?_ ?_ ?_
        · exact le_min (le_min hn_α hn_βδ) hn_γ
        · refine le_min (le_min ?_ ?_) ?_
          · rw [hα_val]; dsimp only [x]; rw [d31_21_eq]
            exact_mod_cast (by omega : w.a - Λ'.k21 + 1 ≤ w.a)
          · rw [hβδ_val]; dsimp only [x]; rw [d31_21_eq]
            exact_mod_cast (by omega : w.a - Λ'.k21 + 1 ≤ w.a + w.b + 1)
          · rw [show -(γ - 1) - 1 = -γ by ring, hγ_val]; dsimp only [x]; rw [d31_21_eq]
            exact_mod_cast (by have := Λ'.hk21; have := Λ'.hk22; have := Λ'.hk11; omega :
              w.a - Λ'.k21 + 1 ≤ w.a + w.b - (Λ.k22 + Λ.k11))
        · have hs2r : (Λ.k21 : ℝ) + (Λ.k22 : ℝ) + (Λ'.k21 : ℝ) = (w.a : ℝ) := by
            exact_mod_cast (by omega : Λ.k21 + Λ.k22 + Λ'.k21 = w.a)
          simp only [δ, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, Sl3Weight.l31_def,
            Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith
        · have h21 : ((Λ'.k21 - 1 : ℕ) : ℝ) + 1 = (Λ'.k21 : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hk21_pos
          push_cast; linarith [hxα]
        · dsimp only [n]; rw [d31_21_eq]; omega
      rw [hR0, mul_zero, mul_zero, mul_zero]

private theorem tauMat_02_rhs2_eq {w : Sl3Weight} (Λ' Λ : Sl3GTPattern w)
    (hs1 : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 + 1)
    (hs2 : Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a) :
    (if h2 : 1 ≤ Λ'.k22 then
      gtMat w 0 2 Λ' ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21, by have := Λ'.hk22; omega,
          by have := Λ'.hk11; have := Λ'.hk22; omega⟩ *
        tauMat w ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21, by have := Λ'.hk22; omega,
          by have := Λ'.hk11; have := Λ'.hk22; omega⟩ Λ
    else 0) =
    -(tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
      (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
      (((Λ.l11 - w.l31) / (2 * (Λ'.d31_21 : ℝ) + (Λ.l11 - w.l31) +
        (-(Λ.l21 + Λ.l22) - w.l31 - 1) + 1)) *
        (((Λ'.d31_21 : ℝ) - (w.l32 - w.l31 - 1) + (Λ.l11 - w.l31) +
          (-(Λ.l21 + Λ.l22) - w.l31 - 1)) *
          ((Λ'.d31_21 : ℝ) - (Λ.l21 + Λ.l22 + w.l33 - 1) + (Λ.l11 - w.l31)) *
          racahTilde (Λ.d31_21 : ℤ) (Λ'.d31_21 : ℤ)
            (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
            ((Λ.l11 - w.l31) - 1) (-(Λ.l21 + Λ.l22) - w.l31 - 1)))) := by
  set n := Λ.d31_21; set x := Λ'.d31_21; set α := w.l32 - w.l31 - 1
  set β := Λ.l21 + Λ.l22 + w.l33 - 1; set γ := Λ.l11 - w.l31; set δ := -(Λ.l21 + Λ.l22) - w.l31 - 1
  set T0 := tFactor w Λ'.k21 Λ'.k22 Λ'.k11
  set S0 := (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ))
  have hx_c : (x : ℝ) + (Λ'.k21 : ℝ) = (w.a : ℝ) := by
    dsimp only [x]; rw [d31_21_eq]; exact_mod_cast Nat.sub_add_cancel Λ'.hk21
  have hs1r : (Λ'.k22 : ℝ) + (Λ'.k11 : ℝ) = (Λ.k22 : ℝ) + (Λ.k11 : ℝ) + 1 := by exact_mod_cast hs1
  have hs2r : (Λ.k21 : ℝ) + (Λ.k22 : ℝ) + (Λ'.k21 : ℝ) = (Λ'.k11 : ℝ) + (w.a : ℝ) := by
    exact_mod_cast hs2
  have hxβγ : (x : ℝ) - β + γ = (Λ'.k22 : ℝ) := by
    simp only [β, γ, Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
      Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith
  split_ifs with h2
  · set μ₂ : Sl3GTPattern w := ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21,
      by have := Λ'.hk22; omega, by have := Λ'.hk11; have := Λ'.hk22; omega⟩
    have h22 : ((Λ'.k22 - 1 : ℕ) : ℝ) + 1 = (Λ'.k22 : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel h2
    have hb : ((Λ'.d32_22 : ℕ) : ℝ) + (Λ'.k22 : ℝ) = (w.b : ℝ) := by
      rw [d32_22_eq]; exact_mod_cast Nat.sub_add_cancel Λ'.hk22
    have hd : ((Λ'.d21_22 : ℕ) : ℝ) + (Λ'.k22 : ℝ) = (Λ'.k21 : ℝ) + (w.b : ℝ) := by
      rw [d21_22_eq]; exact_mod_cast (by have := Λ'.hk22; omega :
        Λ'.k21 + (w.b - Λ'.k22) + Λ'.k22 = Λ'.k21 + w.b)
    have hd11 : ((Λ'.d21_11 : ℕ) : ℝ) + (Λ'.k11 : ℝ) = ((Λ'.d21_22 : ℕ) : ℝ) := by
      rw [d21_11_eq, d21_22_eq]; exact_mod_cast Nat.sub_add_cancel Λ'.hk11
    have hg : gtMat w 0 2 Λ' μ₂ =
        -(((Λ'.d21_11 + 1 : ℕ) : ℝ) * ((w.a + Λ'.d32_22 + 2 : ℕ) : ℝ)) /
          ((Λ'.d21_22 + 2 : ℕ) : ℝ) := by
      rw [gtMat_def]
      have hc1 : ¬(Λ'.k21 = μ₂.k21 + 1 ∧ Λ'.k22 = μ₂.k22 ∧ Λ'.k11 = μ₂.k11 + 1) := by
        dsimp only [μ₂]; omega
      have hc2 : Λ'.k21 = μ₂.k21 ∧ Λ'.k22 = μ₂.k22 + 1 ∧ Λ'.k11 = μ₂.k11 := by
        dsimp only [μ₂]; omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hc1, ite_eq_left_iff.mpr fun h => absurd hc2 h]
      have he1 : μ₂.l21 - μ₂.l11 = ((Λ'.d21_11 + 1 : ℕ) : ℝ) := by
        simp only [μ₂, Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
          Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith
      have he2 : w.l31 - μ₂.l22 + 1 = ((w.a + Λ'.d32_22 + 2 : ℕ) : ℝ) := by
        simp only [μ₂, Sl3GTPattern.l22_def, Sl3Weight.l31_def, Sl3Weight.l33_def]
        push_cast; linarith
      have he3 : μ₂.l21 - μ₂.l22 + 1 = ((Λ'.d21_22 + 2 : ℕ) : ℝ) := by
        simp only [μ₂, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, Sl3Weight.l32_def,
          Sl3Weight.l33_def]; push_cast; linarith
      rw [he1, he2, he3]
    have hc : μ₂.k22 + μ₂.k11 = Λ.k22 + Λ.k11 ∧ Λ.k21 + Λ.k22 + μ₂.k21 = μ₂.k11 + w.a := by
      dsimp only [μ₂]; omega
    have hS2 : (-1 : ℝ) ^ ((μ₂.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) = -S0 := by
      have hexp : (μ₂.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ) =
          ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) - 1 := by dsimp only [μ₂]; omega
      rw [hexp, zpow_neg_one_sub_one]
    have hxαγδ : (x : ℝ) - α + γ + δ = -((Λ'.d32_22 + 1 : ℕ) : ℝ) := by
      simp only [α, γ, δ, Sl3GTPattern.l11_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
        Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; linarith
    have hdx_val := racah_dx_val hs1 hs2
    have hγ_eq : γ = -((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) := by
      have : w.a + w.b - (Λ.k22 + Λ.k11) = w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 := by
        have := Λ'.hk21; have := Λ'.hk22; have := Λ'.hk11; omega
      linarith [racah_gamma_val w Λ, show ((w.a + w.b - (Λ.k22 + Λ.k11) : ℕ) : ℝ) =
        ((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) by exact_mod_cast this]
    have hd1_nz : ((Λ'.d21_22 + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
    have hd2_nz : ((Λ'.d21_22 + 2 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
    have hd11_nz : ((Λ'.d21_11 + 1 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
    have ha2_nz : ((w.a + Λ'.d32_22 + 2 : ℕ) : ℝ) ≠ 0 := nat_succ_ne_zero _
    have hcoeff :
        (-(((Λ'.d21_11 + 1 : ℕ) : ℝ) * ((w.a + Λ'.d32_22 + 2 : ℕ) : ℝ)) /
          ((Λ'.d21_22 + 2 : ℕ) : ℝ)) *
          ((((Λ'.d21_22 + 2 : ℕ) : ℝ) / ((Λ'.d21_22 + 1 : ℕ) : ℝ)) *
           (((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) * ((Λ'.d32_22 + 1 : ℕ) : ℝ) *
             (Λ'.k22 : ℝ)) /
           (((Λ'.d21_11 + 1 : ℕ) : ℝ) * ((w.a + Λ'.d32_22 + 2 : ℕ) : ℝ))) * (-1) =
          -((γ / (2 * (x : ℝ) + γ + δ + 1)) * (((x : ℝ) - α + γ + δ) * ((x : ℝ) - β + γ))) := by
      rw [hdx_val, hxαγδ, hxβγ, hγ_eq]
      field_simp [hd1_nz, hd2_nz, hd11_nz, ha2_nz]
    set R2 := racahTilde (n : ℤ) (x : ℤ) α β (γ - 1) δ
    rw [hg, tauMat_def, ite_eq_left_iff.mpr fun hn => absurd hc hn, hS2]
    change _ * (tFactor w Λ'.k21 (Λ'.k22 - 1) Λ'.k11 * (-S0) * R2) =
      -(T0 * S0 * ((γ / (2 * (x : ℝ) + γ + δ + 1)) *
        (((x : ℝ) - α + γ + δ) * ((x : ℝ) - β + γ) * R2)))
    rw [tFactor_shift_k22_sub w Λ' h2]
    calc
      _ = T0 * S0 * (((-(((Λ'.d21_11 + 1 : ℕ) : ℝ) * ((w.a + Λ'.d32_22 + 2 : ℕ) : ℝ)) /
              ((Λ'.d21_22 + 2 : ℕ) : ℝ)) *
            ((((Λ'.d21_22 + 2 : ℕ) : ℝ) / ((Λ'.d21_22 + 1 : ℕ) : ℝ)) *
             (((w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 : ℕ) : ℝ) * ((Λ'.d32_22 + 1 : ℕ) : ℝ) *
               (Λ'.k22 : ℝ)) /
             (((Λ'.d21_11 + 1 : ℕ) : ℝ) * ((w.a + Λ'.d32_22 + 2 : ℕ) : ℝ))) * (-1)) * R2) := by
          ring
      _ = _ := by rw [hcoeff]; ring
  · have hk22 : Λ'.k22 = 0 := by omega
    rw [hxβγ, hk22, Nat.cast_zero, mul_zero, zero_mul, mul_zero, mul_zero, neg_zero]

/-- Intertwining relation `τ Ψ_T(e₁₃) = e₁₃ τ` (0-based `(0, 2)`), proved via Wilson's
Racah contiguity relation `(4.13)`. -/
theorem tauMat_intertwine_02 (w : Sl3Weight) :
    tauMat w * psiGtMat w rotT 0 2 = gtMat w 0 2 * tauMat w := by
  rw [psiGtMat_rotT_02]
  ext Λ' Λ
  rw [tauMat_mul_gtMat_01_apply, gtMat_02_mul_tauMat_apply]
  by_cases hsup : Λ'.k22 + Λ'.k11 = Λ.k22 + Λ.k11 + 1 ∧
      Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a
  · rcases hsup with ⟨hs1, hs2⟩
    set n := Λ.d31_21; set x := Λ'.d31_21; set α := w.l32 - w.l31 - 1
    set β := Λ.l21 + Λ.l22 + w.l33 - 1; set γ := Λ.l11 - w.l31
    set δ := -(Λ.l21 + Λ.l22) - w.l31 - 1
    have hα_val := racah_alpha_val w; have hβδ_val := racah_beta_delta_val w Λ
    have hγ_val := racah_gamma_val w Λ
    have hγ1_val : -γ - 1 = ((w.a + w.b - (Λ'.k22 + Λ'.k11) : ℕ) : ℝ) := by
      have : w.a + w.b - (Λ.k22 + Λ.k11) = w.a + w.b - (Λ'.k22 + Λ'.k11) + 1 := by
        have := Λ'.hk21; have := Λ'.hk22; have := Λ'.hk11; omega
      have hcast : ((w.a + w.b - (Λ.k22 + Λ.k11) : ℕ) : ℝ) =
          ((w.a + w.b - (Λ'.k22 + Λ'.k11) : ℕ) : ℝ) + 1 := by exact_mod_cast this
      dsimp only [γ]
      linarith [hγ_val, hcast]
    have hdx_val := racah_dx_val hs1 hs2
    have hn_α : (n : ℝ) ≤ -α - 1 := by
      rw [hα_val]; dsimp only [n]; rw [d31_21_eq]; exact_mod_cast Nat.sub_le w.a Λ.k21
    have hn_βδ : (n : ℝ) ≤ -β - δ - 1 := by
      rw [hβδ_val]; dsimp only [n]; rw [d31_21_eq]
      exact_mod_cast (by omega : w.a - Λ.k21 ≤ w.a + w.b + 1)
    have hn_γ : (n : ℝ) ≤ -γ - 1 ∨ (n : ℝ) = -γ := by
      have hle : w.a - Λ.k21 ≤ w.a + w.b - (Λ.k22 + Λ.k11) := by
        have := Λ.hk21; have := Λ.hk22; have := Λ.hk11; omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; rw [hγ1_val]; dsimp only [n]; rw [d31_21_eq]
        exact_mod_cast (by omega : w.a - Λ.k21 ≤ w.a + w.b - (Λ'.k22 + Λ'.k11))
      · right; rw [hγ_val]; dsimp only [n]; rw [d31_21_eq]; exact_mod_cast heq
    have hx_α : (x : ℝ) ≤ -α - 1 := by
      rw [hα_val]; dsimp only [x]; rw [d31_21_eq]; exact_mod_cast Nat.sub_le w.a Λ'.k21
    have hx_βδ : (x : ℝ) ≤ -β - δ - 1 := by
      rw [hβδ_val]; dsimp only [x]; rw [d31_21_eq]
      exact_mod_cast (by omega : w.a - Λ'.k21 ≤ w.a + w.b + 1)
    have hx_γ : (x : ℝ) ≤ -γ - 1 := by
      rw [hγ1_val]; dsimp only [x]; rw [d31_21_eq]
      exact_mod_cast (by have := Λ'.hk21; have := Λ'.hk22; have := Λ'.hk11; omega :
        w.a - Λ'.k21 ≤ w.a + w.b - (Λ'.k22 + Λ'.k11))
    have hx1_α : (x : ℝ) + 1 ≤ -α - 1 ∨ (x : ℝ) = -α - 1 := by
      rw [hα_val]; dsimp only [x]; rw [d31_21_eq]
      rcases lt_or_eq_of_le (Nat.sub_le w.a Λ'.k21) with hlt | heq
      · left; exact_mod_cast hlt
      · right; exact_mod_cast heq
    have hx1_βδ : (x : ℝ) + 1 ≤ -β - δ - 1 ∨ (x : ℝ) = -β - δ - 1 := by
      left; rw [hβδ_val]; dsimp only [x]; rw [d31_21_eq]
      exact_mod_cast (by omega : w.a - Λ'.k21 + 1 ≤ w.a + w.b + 1)
    have hdx : 2 * (x : ℝ) + γ + δ + 1 ≠ 0 := by
      rw [hdx_val]; exact neg_ne_zero.mpr (nat_succ_ne_zero _)
    have hW := racahTilde_wilson_4_13 n x hn_α hn_βδ hn_γ hx_α hx_βδ hx_γ hx1_α hx1_βδ hdx
    rw [tauMat_02_lhs_eq Λ' Λ hs1 hs2, tauMat_02_rhs1_eq Λ' Λ hs1 hs2,
      tauMat_02_rhs2_eq Λ' Λ hs1 hs2]
    change tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
        (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
        (((n : ℝ) + γ) * ((n : ℝ) - γ + α + β + 1) * racahTilde (n : ℤ) (x : ℤ) α β γ δ) =
      tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
        (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
        ((γ / (2 * (x : ℝ) + γ + δ + 1)) * (((x : ℝ) + α + 1) * ((x : ℝ) + β + δ + 1) *
          racahTilde (n : ℤ) ((x : ℤ) + 1) α β (γ - 1) δ)) +
      -(tFactor w Λ'.k21 Λ'.k22 Λ'.k11 *
        (-1 : ℝ) ^ ((Λ'.k22 : ℤ) - (Λ.k21 : ℤ) - (w.b : ℤ)) *
        ((γ / (2 * (x : ℝ) + γ + δ + 1)) * (((x : ℝ) - α + γ + δ) * ((x : ℝ) - β + γ) *
          racahTilde (n : ℤ) (x : ℤ) α β (γ - 1) δ)))
    rw [hW]; ring
  · have hL0 :
        (if h : Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22) then
          tauMat w Λ' ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩ *
            ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)) else 0) = 0 := by
      split_ifs with h
      · rw [tauMat_def]; refine mul_eq_zero_of_left (ite_eq_right_iff.mpr fun hc => ?_) _
        change Λ'.k22 + Λ'.k11 = Λ.k22 + (Λ.k11 + 1) ∧
          Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a at hc
        exact absurd ⟨by omega, hc.2⟩ hsup
      · rfl
    have hR10 :
        (if h1 : 1 ≤ Λ'.k21 ∧ 1 ≤ Λ'.k11 then
          gtMat w 0 2 Λ' ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega, Λ'.hk22,
              by have := Λ'.hk11; omega⟩ *
            tauMat w ⟨Λ'.k21 - 1, Λ'.k22, Λ'.k11 - 1, by have := Λ'.hk21; omega, Λ'.hk22,
              by have := Λ'.hk11; omega⟩ Λ else 0) = 0 := by
      split_ifs with h1
      · rw [tauMat_def]; refine mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun hc => ?_)
        change Λ'.k22 + (Λ'.k11 - 1) = Λ.k22 + Λ.k11 ∧
          Λ.k21 + Λ.k22 + (Λ'.k21 - 1) = (Λ'.k11 - 1) + w.a at hc
        exact absurd ⟨by omega, by omega⟩ hsup
      · rfl
    have hR20 :
        (if h2 : 1 ≤ Λ'.k22 then
          gtMat w 0 2 Λ' ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21, by have := Λ'.hk22; omega,
              by have := Λ'.hk11; have := Λ'.hk22; omega⟩ *
            tauMat w ⟨Λ'.k21, Λ'.k22 - 1, Λ'.k11, Λ'.hk21, by have := Λ'.hk22; omega,
              by have := Λ'.hk11; have := Λ'.hk22; omega⟩ Λ else 0) = 0 := by
      split_ifs with h2
      · rw [tauMat_def]; refine mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun hc => ?_)
        change (Λ'.k22 - 1) + Λ'.k11 = Λ.k22 + Λ.k11 ∧
          Λ.k21 + Λ.k22 + Λ'.k21 = Λ'.k11 + w.a at hc
        exact absurd ⟨by omega, hc.2⟩ hsup
      · rfl
    rw [hL0, hR10, hR20, add_zero]

/-- Intertwining relation `τ Ψ_T(e₂₁) = e₂₁ τ` (0-based `(1, 0)`), derived from
`tauMat_intertwine_02` via weighted-adjoint duality. -/
theorem tauMat_intertwine_10 (w : Sl3Weight) :
    tauMat w * psiGtMat w rotT 1 0 = gtMat w 1 0 * tauMat w := by
  have h02 := congrArg (weightedStar w) (tauMat_intertwine_02 w)
  rw [psiGtMat_rotT_02, weightedStar_mul, weightedStar_mul, weightedStar_gtMat,
    weightedStar_gtMat, ← tauInvMat_eq_weightedStar, tauInvMat_eq_signDiag_mul_tauMat] at h02
  have hleft : gtMat w 1 0 * (signDiag w * tauMat w) =
      -(signDiag w * (gtMat w 1 0 * tauMat w)) := by
    rw [← Matrix.mul_assoc, gtMat_10_mul_signDiag, Matrix.neg_mul, Matrix.mul_assoc]
  rw [hleft, Matrix.mul_assoc] at h02
  have hmul := congrArg (fun M => signDiag w * M) h02
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, signDiag_mul_self, Matrix.one_mul] at hmul
  rw [psiGtMat_rotT_10, Matrix.mul_neg]
  exact (neg_eq_iff_eq_neg.mp hmul).symm

end
end

end Papers.arxiv_2308_12809
