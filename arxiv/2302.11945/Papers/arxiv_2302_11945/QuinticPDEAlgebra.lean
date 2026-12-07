module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2302_11945.Quintic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Algebraic $\mathfrak{sl}_2$ and 2D Weyl Verification for $\mathfrak{Q}(5)$ PDE Operators

Purely algebraic helper module supporting `Papers.arxiv_2302_11945.QuinticPDE`: verifies in any
associative `ℝ`-algebra that the 2D Weyl generators `(dx, dy, mx, my)` realize an $\mathfrak{sl}_2$
triple `(Y₁, D, D₆)` with Casimir `C = D^2 - D₆ Y₁ - D`, that `KFix` and `Y₂Fix` match their
$\mathfrak{sl}_2$ normal forms, and that any such $\mathfrak{sl}_2$ realization satisfies all
quintic algebra relations `IsQuinticTuple` and the functional identity `casimir = H^3`.
-/

public section

namespace Papers.arxiv_2302_11945.Quintic

section AbstractAlgebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

private lemma two_smul_eq (x : R) : (2 : ℝ) • x = 2 * x := by rw [two_smul, two_mul]

private lemma sl2_casimir_comm {Y₁ D D₆ C : R} (hY1D : Y₁ * D - D * Y₁ = Y₁)
    (hY1D6 : Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) (hDD6 : D * D₆ - D₆ * D = D₆)
    (hC : C = D ^ 2 - D₆ * Y₁ - D) :
    C * Y₁ = Y₁ * C ∧ C * D = D * C ∧ C * D₆ = D₆ * C := by
  have h1 : Y₁ * D = D * Y₁ + Y₁ := eq_add_of_sub_eq' hY1D
  have h2 : Y₁ * D₆ = D₆ * Y₁ + 2 * D := by rw [← two_smul_eq]; exact eq_add_of_sub_eq' hY1D6
  have h3 : D * D₆ = D₆ * D + D₆ := eq_add_of_sub_eq' hDD6
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · calc C * Y₁ - Y₁ * C
        = (D ^ 2 - D₆ * Y₁ - D) * Y₁ - Y₁ * (D ^ 2 - D₆ * Y₁ - D) := by rw [hC]
      _ = D * (D * Y₁) - (Y₁ * D) * D - (D₆ * Y₁ ^ 2 - (Y₁ * D₆) * Y₁) -
            (D * Y₁ - Y₁ * D) := by noncomm_ring
      _ = D * (D * Y₁) - (D * Y₁ + Y₁) * D - (D₆ * Y₁ ^ 2 - (D₆ * Y₁ + 2 * D) * Y₁) -
            (D * Y₁ - (D * Y₁ + Y₁)) := by rw [h1, h2]
      _ = D * (D * Y₁) - D * (Y₁ * D) - Y₁ * D -
            (D₆ * Y₁ ^ 2 - (D₆ * Y₁ + 2 * D) * Y₁) + Y₁ := by noncomm_ring
      _ = D * (D * Y₁) - D * (D * Y₁ + Y₁) - (D * Y₁ + Y₁) -
            (D₆ * Y₁ ^ 2 - (D₆ * Y₁ + 2 * D) * Y₁) + Y₁ := by rw [h1]
      _ = 0 := by noncomm_ring
  · rw [hC, show (D ^ 2 - D₆ * Y₁ - D) * D - D * (D ^ 2 - D₆ * Y₁ - D) =
      -D₆ * (Y₁ * D) + (D * D₆) * Y₁ by noncomm_ring, h1, h3]; noncomm_ring
  · calc C * D₆ - D₆ * C
        = (D ^ 2 - D₆ * Y₁ - D) * D₆ - D₆ * (D ^ 2 - D₆ * Y₁ - D) := by rw [hC]
      _ = D * (D * D₆) - D₆ * D ^ 2 - D₆ * (Y₁ * D₆) + D₆ * (D₆ * Y₁) -
            (D * D₆ - D₆ * D) := by noncomm_ring
      _ = D * (D₆ * D + D₆) - D₆ * D ^ 2 - D₆ * (D₆ * Y₁ + 2 * D) +
            D₆ * (D₆ * Y₁) - (D₆ * D + D₆ - D₆ * D) := by rw [h3, h2]
      _ = (D * D₆) * D + D * D₆ - D₆ * D ^ 2 - 2 * (D₆ * D) - D₆ := by noncomm_ring
      _ = (D₆ * D + D₆) * D + (D₆ * D + D₆) - D₆ * D ^ 2 - 2 * (D₆ * D) - D₆ := by rw [h3]
      _ = 0 := by noncomm_ring

private lemma sl2_shift_rules {Y₁ D D₆ C : R} (hY1D : Y₁ * D - D * Y₁ = Y₁)
    (hY1D6 : Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) (hDD6 : D * D₆ - D₆ * D = D₆)
    (hC : C = D ^ 2 - D₆ * Y₁ - D) :
    (Y₁ * D = (D + 1) * Y₁ ∧
      Y₁ * D ^ 2 = (D ^ 2 + 2 * D + 1) * Y₁ ∧
      Y₁ ^ 2 * D = (D + 2) * Y₁ ^ 2 ∧
      Y₁ ^ 2 * D ^ 2 = (D ^ 2 + 4 * D + 4) * Y₁ ^ 2 ∧
      Y₁ ^ 3 * D = (D + 3) * Y₁ ^ 3 ∧
      Y₁ ^ 3 * D ^ 2 = (D ^ 2 + 6 * D + 9) * Y₁ ^ 3) ∧
    (D₆ * Y₁ = D ^ 2 - D - C ∧ Y₁ * D₆ = D ^ 2 + D - C ∧
      anticomm Y₁ D₆ = 2 * (D ^ 2 - C) ∧
      anticomm (Y₁ ^ 2) D₆ = (2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁ ∧
      anticomm (Y₁ ^ 3) D₆ = (2 * D ^ 2 + 4 * D + 6 - 2 * C) * Y₁ ^ 2 ∧
      comm D₆ ((D + 1) * Y₁ ^ 2) = (C - 5 * D ^ 2 - 5 * D - 2) * Y₁) := by
  have hCY1 : C * Y₁ = Y₁ * C := (sl2_casimir_comm hY1D hY1D6 hDD6 hC).1
  have hY2C : Y₁ ^ 2 * C = C * Y₁ ^ 2 := by
    rw [sq, mul_assoc, ← hCY1, ← mul_assoc, ← hCY1, mul_assoc]
  have hy1d : Y₁ * D = (D + 1) * Y₁ := by rw [eq_add_of_sub_eq' hY1D]; noncomm_ring
  have hy1d2 : Y₁ * D ^ 2 = (D ^ 2 + 2 * D + 1) * Y₁ := by
    rw [sq, ← mul_assoc, hy1d, mul_assoc (D + 1), hy1d]; noncomm_ring
  have hy2d : Y₁ ^ 2 * D = (D + 2) * Y₁ ^ 2 := by
    rw [sq, mul_assoc Y₁ Y₁ D, hy1d, ← mul_assoc Y₁ (D + 1) Y₁, mul_add, mul_one, hy1d]
    noncomm_ring
  have hy2d2 : Y₁ ^ 2 * D ^ 2 = (D ^ 2 + 4 * D + 4) * Y₁ ^ 2 := by
    rw [sq D, ← mul_assoc, hy2d, mul_assoc (D + 2), hy2d]; noncomm_ring
  have hy3d : Y₁ ^ 3 * D = (D + 3) * Y₁ ^ 3 := by
    rw [pow_succ', mul_assoc Y₁ (Y₁ ^ 2) D, hy2d, ← mul_assoc Y₁ (D + 2) (Y₁ ^ 2), mul_add, hy1d,
      ← pow_succ']
    noncomm_ring
  have hy3d2 : Y₁ ^ 3 * D ^ 2 = (D ^ 2 + 6 * D + 9) * Y₁ ^ 3 := by
    rw [sq, ← mul_assoc, hy3d, mul_assoc (D + 3), hy3d]; noncomm_ring
  have hd6y1 : D₆ * Y₁ = D ^ 2 - D - C := by
    rw [hC]; abel
  have hy1d6 : Y₁ * D₆ = D ^ 2 + D - C := by
    rw [eq_add_of_sub_eq' hY1D6, two_smul_eq, hd6y1]; noncomm_ring
  have ha1 : anticomm Y₁ D₆ = 2 * (D ^ 2 - C) := by
    rw [anticomm_def, hy1d6, hd6y1]; noncomm_ring
  have ha2 : anticomm (Y₁ ^ 2) D₆ = (2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁ := by
    calc anticomm (Y₁ ^ 2) D₆
        = Y₁ * (Y₁ * D₆) + (D₆ * Y₁) * Y₁ := by rw [anticomm_def, sq]; noncomm_ring
      _ = Y₁ * (D ^ 2 + D - C) + (D ^ 2 - D - C) * Y₁ := by rw [hy1d6, hd6y1]
      _ = (Y₁ * D ^ 2 + Y₁ * D - Y₁ * C) + (D ^ 2 - D - C) * Y₁ := by noncomm_ring
      _ = ((D ^ 2 + 2 * D + 1) * Y₁ + (D + 1) * Y₁ - C * Y₁) +
            (D ^ 2 - D - C) * Y₁ := by rw [hy1d2, hy1d, hCY1]
      _ = (2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁ := by noncomm_ring
  have ha3 : anticomm (Y₁ ^ 3) D₆ = (2 * D ^ 2 + 4 * D + 6 - 2 * C) * Y₁ ^ 2 := by
    calc anticomm (Y₁ ^ 3) D₆
        = Y₁ ^ 2 * (Y₁ * D₆) + (D₆ * Y₁) * Y₁ ^ 2 := by rw [anticomm_def]; noncomm_ring
      _ = Y₁ ^ 2 * (D ^ 2 + D - C) + (D ^ 2 - D - C) * Y₁ ^ 2 := by rw [hy1d6, hd6y1]
      _ = (Y₁ ^ 2 * D ^ 2 + Y₁ ^ 2 * D - Y₁ ^ 2 * C) + (D ^ 2 - D - C) * Y₁ ^ 2 := by
          noncomm_ring
      _ = ((D ^ 2 + 4 * D + 4) * Y₁ ^ 2 + (D + 2) * Y₁ ^ 2 - C * Y₁ ^ 2) +
            (D ^ 2 - D - C) * Y₁ ^ 2 := by rw [hy2d2, hy2d, hY2C]
      _ = (2 * D ^ 2 + 4 * D + 6 - 2 * C) * Y₁ ^ 2 := by noncomm_ring
  have hcd6 : comm D₆ ((D + 1) * Y₁ ^ 2) = (C - 5 * D ^ 2 - 5 * D - 2) * Y₁ := by
    have hD6D : D₆ * (D + 1) = D * D₆ := by
      rw [mul_add, mul_one, ← eq_add_of_sub_eq' hDD6]
    have hd6y2 : D₆ * Y₁ ^ 2 - Y₁ ^ 2 * D₆ = -(4 * D + 2) * Y₁ := by
      calc D₆ * Y₁ ^ 2 - Y₁ ^ 2 * D₆
          = (D₆ * Y₁) * Y₁ - Y₁ * (Y₁ * D₆) := by rw [sq]; noncomm_ring
        _ = (D ^ 2 - D - C) * Y₁ - Y₁ * (D ^ 2 + D - C) := by rw [hd6y1, hy1d6]
        _ = (D ^ 2 - D - C) * Y₁ - (Y₁ * D ^ 2 + Y₁ * D - Y₁ * C) := by noncomm_ring
        _ = (D ^ 2 - D - C) * Y₁ -
              ((D ^ 2 + 2 * D + 1) * Y₁ + (D + 1) * Y₁ - C * Y₁) := by rw [hy1d2, hy1d, hCY1]
        _ = -(4 * D + 2) * Y₁ := by noncomm_ring
    calc comm D₆ ((D + 1) * Y₁ ^ 2)
        = (D₆ * (D + 1)) * Y₁ ^ 2 - (D + 1) * (Y₁ ^ 2 * D₆) := by rw [comm_def]; noncomm_ring
      _ = (D * D₆) * Y₁ ^ 2 - (D + 1) * (Y₁ ^ 2 * D₆) := by rw [hD6D]
      _ = -(D₆ * Y₁) * Y₁ + (D + 1) * (D₆ * Y₁ ^ 2 - Y₁ ^ 2 * D₆) := by noncomm_ring
      _ = -(D ^ 2 - D - C) * Y₁ + (D + 1) * (-(4 * D + 2) * Y₁) := by rw [hd6y1, hd6y2]
      _ = (C - 5 * D ^ 2 - 5 * D - 2) * Y₁ := by noncomm_ring
  exact ⟨⟨hy1d, hy1d2, hy2d, hy2d2, hy3d, hy3d2⟩, ⟨hd6y1, hy1d6, ha1, ha2, ha3, hcd6⟩⟩

private noncomputable def sl2H (C : R) (c₀ : ℝ) : R := c₀ ^ 2 • C

private noncomputable def sl2K (Y₁ D C : R) (c₀ c₁ : ℝ) : R :=
  c₀ • (D * sl2H C c₀) + (c₁ / 2) • anticomm D (Y₁ ^ 2)

private noncomputable def sl2Y₂ (Y₁ D₆ C : R) (c₀ c₁ c₂ : ℝ) : R :=
  (c₀ / 2) • (D₆ * sl2H C c₀) + (c₁ / 4) • anticomm D₆ (Y₁ ^ 2) +
    (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ • (sl2H C c₀ * Y₁) + c₁ • Y₁ ^ 3)

private lemma sl2_quintic_decomp {Y₁ D D₆ C : R} (hY1D : Y₁ * D - D * Y₁ = Y₁)
    (hY1D6 : Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) (hDD6 : D * D₆ - D₆ * D = D₆)
    (hC : C = D ^ 2 - D₆ * Y₁ - D) (c₀ c₁ c₂ : ℝ) :
    sl2K Y₁ D C c₀ c₁ = c₀ ^ 3 • (C * D) + c₁ • ((D + 1) * Y₁ ^ 2) ∧
      sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ =
        ((c₀ ^ 3 / 2) • (C * D₆) + (c₁ / 2) • ((D ^ 2 + D + 1 - C) * Y₁)) +
          (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ ^ 3 • (C * Y₁) + c₁ • Y₁ ^ 3) := by
  obtain ⟨_, hCD, hCD6⟩ := sl2_casimir_comm hY1D hY1D6 hDD6 hC
  obtain ⟨⟨_, _, hy2d, _, _, _⟩, ⟨_, _, _, ha2, _, _⟩⟩ := sl2_shift_rules hY1D hY1D6 hDD6 hC
  have hK_eq : sl2K Y₁ D C c₀ c₁ = c₀ ^ 3 • (C * D) + c₁ • ((D + 1) * Y₁ ^ 2) := by
    have haD : anticomm D (Y₁ ^ 2) = 2 * ((D + 1) * Y₁ ^ 2) := by
      rw [anticomm_def, hy2d]; noncomm_ring
    simp only [sl2K, sl2H, mul_smul_comm, smul_smul, haD, ← two_smul_eq]
    rw [show c₀ * c₀ ^ 2 = c₀ ^ 3 by ring, show c₁ / 2 * 2 = c₁ by ring, hCD]
  have hB2 : anticomm D₆ (Y₁ ^ 2) = 2 * ((D ^ 2 + D + 1 - C) * Y₁) := by
    rw [anticomm_symm, ha2,
      show 2 * D ^ 2 + 2 * D + 2 - 2 * C = 2 * (D ^ 2 + D + 1 - C) by
        rw [mul_sub, mul_add, mul_add, mul_one], mul_assoc]
  have hY2_eq : sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ =
      ((c₀ ^ 3 / 2) • (C * D₆) + (c₁ / 2) • ((D ^ 2 + D + 1 - C) * Y₁)) +
        (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ ^ 3 • (C * Y₁) + c₁ • Y₁ ^ 3) := by
    dsimp only [sl2Y₂, sl2H]
    rw [mul_smul_comm, smul_smul, show c₀ / 2 * c₀ ^ 2 = c₀ ^ 3 / 2 by ring, hCD6,
      hB2, ← two_smul_eq ((D ^ 2 + D + 1 - C) * Y₁), smul_smul,
      show c₁ / 4 * 2 = c₁ / 2 by ring, smul_mul_assoc, smul_smul,
      show c₀ * c₀ ^ 2 = c₀ ^ 3 by ring]
  exact ⟨hK_eq, hY2_eq⟩

private lemma sl2_quintic_C_comm {Y₁ D D₆ C : R} (hY1D : Y₁ * D - D * Y₁ = Y₁)
    (hY1D6 : Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) (hDD6 : D * D₆ - D₆ * D = D₆)
    (hC : C = D ^ 2 - D₆ * Y₁ - D) :
    Y₁ ^ 2 * C = C * Y₁ ^ 2 ∧ Y₁ ^ 3 * C = C * Y₁ ^ 3 ∧
      (D ^ 2 + D + 1 - C) * C = C * (D ^ 2 + D + 1 - C) := by
  obtain ⟨hCY1, hCD, _⟩ := sl2_casimir_comm hY1D hY1D6 hDD6 hC
  have hY2_C : Y₁ ^ 2 * C = C * Y₁ ^ 2 := by
    rw [sq, mul_assoc, ← hCY1, ← mul_assoc, ← hCY1, mul_assoc]
  have hY3_C : Y₁ ^ 3 * C = C * Y₁ ^ 3 := by
    rw [pow_succ', mul_assoc, hY2_C, ← mul_assoc, ← hCY1, mul_assoc]
  have hCD2 : D ^ 2 * C = C * D ^ 2 := (Commute.pow_left hCD.symm 2).eq
  have hQC : (D ^ 2 + D + 1 - C) * C = C * (D ^ 2 + D + 1 - C) := by
    rw [sub_mul, add_mul, add_mul, one_mul, mul_sub, mul_add, mul_add, mul_one, hCD2, ← hCD]
  exact ⟨hY2_C, hY3_C, hQC⟩

private lemma sl2_quintic_h2K_aux {Y₁ D D₆ C : R} (hY1D : Y₁ * D - D * Y₁ = Y₁)
    (hY1D6 : Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) (hDD6 : D * D₆ - D₆ * D = D₆)
    (hC : C = D ^ 2 - D₆ * Y₁ - D) {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ * sl2K Y₁ D C c₀ c₁ - sl2K Y₁ D C c₀ c₁ * sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ =
      quinticParamR5 c₂ • Y₁ ^ 5 - c₀ • (sl2H C c₀ * sl2Y₂ Y₁ D₆ C c₀ c₁ c₂) -
        (3 / 2 : ℝ) • (c₁ • (Y₁ ^ 2 * sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ +
          sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ * Y₁ ^ 2)) +
        quinticParamD1 c₀ c₁ c₂ • (sl2H C c₀ ^ 2 * Y₁) +
        quinticParamD2 c₀ c₁ c₂ • (sl2H C c₀ * Y₁ ^ 3) +
        (3 / 2 * c₀ * c₁) • (sl2H C c₀ * Y₁) + (7 / 2 * c₁ ^ 2) • Y₁ ^ 3 := by
  set H := sl2H C c₀; set K := sl2K Y₁ D C c₀ c₁; set Y₂ := sl2Y₂ Y₁ D₆ C c₀ c₁ c₂
  set r₅ := quinticParamR5 c₂; set d₁ := quinticParamD1 c₀ c₁ c₂; set d₂ := quinticParamD2 c₀ c₁ c₂
  obtain ⟨hCY1, hCD, hCD6⟩ := sl2_casimir_comm hY1D hY1D6 hDD6 hC
  obtain ⟨⟨hy1d, hy1d2, hy2d, hy2d2, hy3d, _⟩, ⟨_, _, _, ha2, _, hcd6⟩⟩ :=
    sl2_shift_rules hY1D hY1D6 hDD6 hC
  obtain ⟨hY2_C, hY3_C, hQC⟩ := sl2_quintic_C_comm hY1D hY1D6 hDD6 hC
  let Q : R := D ^ 2 + D + 1 - C
  change Q * C = C * Q at hQC
  have hQD : Q * D = D * Q := by
    simp only [Q, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, ← hCD]; noncomm_ring
  have hy2Q : Y₁ ^ 2 * Q = (D ^ 2 + 5 * D + 7 - C) * Y₁ ^ 2 := by
    simp only [Q, mul_sub, mul_add, mul_one, hy2d2, hy2d, hY2_C]; noncomm_ring
  let Y₂₀ : R := (c₀ ^ 3 / 2) • (C * D₆) + (c₁ / 2) • (Q * Y₁)
  let Δ : R := c₀ ^ 3 • (C * Y₁) + c₁ • Y₁ ^ 3
  let μ : ℝ := c₂ ^ 2 / (2 * c₁ ^ 2)
  obtain ⟨hK_eq, hY2_eq⟩ := sl2_quintic_decomp hY1D hY1D6 hDD6 hC c₀ c₁ c₂
  change K = _ at hK_eq; change Y₂ = Y₂₀ + μ • Δ at hY2_eq
  have h2K₀ : Y₂₀ * K - K * Y₂₀ + c₀ • (H * Y₂₀) + (3 / 2 : ℝ) • (c₁ • anticomm (Y₁ ^ 2) Y₂₀) =
      ((-2 * c₁ / c₀) • (H ^ 2 * Y₁) + (-2 * c₁ ^ 2 / c₀ ^ 2) • (H * Y₁ ^ 3) +
        (3 / 2 * c₀ * c₁) • (H * Y₁) + (7 / 2 * c₁ ^ 2) • Y₁ ^ 3) := by
    have hA_comm : comm (C * D₆) (C * D) + C * (C * D₆) = 0 := by
      calc comm (C * D₆) (C * D) + C * (C * D₆)
          = (C * D₆) * (C * D) - (C * D) * (C * D₆) + C * (C * D₆) := by rw [comm_def]
        _ = C * (D₆ * C) * D - C * (D * C) * D₆ + C * C * D₆ := by noncomm_ring
        _ = C * (C * D₆) * D - C * (C * D) * D₆ + C * C * D₆ := by rw [← hCD6, ← hCD]
        _ = C * C * (D₆ * D - D * D₆ + D₆) := by noncomm_ring
        _ = 0 := by
            have h : D₆ * D - D * D₆ + D₆ = 0 := by
              rw [eq_add_of_sub_eq' hDD6]; noncomm_ring
            rw [h, mul_zero]
    have hB_K : comm (C * D₆) ((D + 1) * Y₁ ^ 2) =
        C * ((C - 5 * D ^ 2 - 5 * D - 2) * Y₁) := by
      have hDC : (D + 1) * C = C * (D + 1) := by
        rw [add_mul, one_mul, ← hCD, mul_add, mul_one]
      calc comm (C * D₆) ((D + 1) * Y₁ ^ 2)
          = C * (D₆ * ((D + 1) * Y₁ ^ 2)) - (D + 1) * (Y₁ ^ 2 * C) * D₆ := by
            rw [comm_def]; noncomm_ring
        _ = C * (D₆ * ((D + 1) * Y₁ ^ 2)) - ((D + 1) * C) * (Y₁ ^ 2 * D₆) := by
            rw [hY2_C]; noncomm_ring
        _ = C * (D₆ * ((D + 1) * Y₁ ^ 2) - (D + 1) * Y₁ ^ 2 * D₆) := by
            rw [hDC]; noncomm_ring
        _ = C * ((C - 5 * D ^ 2 - 5 * D - 2) * Y₁) := by rw [← comm_def, hcd6]
    have hAY12 : anticomm (Y₁ ^ 2) (C * D₆) =
        C * ((2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁) := by
      calc anticomm (Y₁ ^ 2) (C * D₆)
          = (Y₁ ^ 2 * C) * D₆ + C * (D₆ * Y₁ ^ 2) := by rw [anticomm_def]; noncomm_ring
        _ = C * (Y₁ ^ 2 * D₆ + D₆ * Y₁ ^ 2) := by rw [hY2_C]; noncomm_ring
        _ = C * ((2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁) := by rw [← anticomm_def, ha2]
    have hc0c1_term :
        (c₀ ^ 3 / 2) • comm (C * D₆) ((D + 1) * Y₁ ^ 2) +
          (c₀ ^ 3 / 2) • comm (Q * Y₁) (C * D) +
          (c₀ ^ 3 / 2) • (C * (Q * Y₁)) +
          (3 / 4 * c₀ ^ 3) • anticomm (Y₁ ^ 2) (C * D₆) =
        (-2 * c₀ ^ 3) • (C ^ 2 * Y₁) + (3 / 2 * c₀ ^ 3) • (C * Y₁) := by
      have hQD_comm : comm (Q * Y₁) (C * D) = C * (Q * Y₁) := by
        calc comm (Q * Y₁) (C * D)
            = Q * (Y₁ * C) * D - C * (D * Q) * Y₁ := by rw [comm_def]; noncomm_ring
          _ = (Q * C) * (Y₁ * D) - C * (Q * D) * Y₁ := by
              rw [← hCY1, ← hQD]; noncomm_ring
          _ = C * Q * ((D + 1) * Y₁) - C * Q * (D * Y₁) := by
              rw [hQC, hy1d]; noncomm_ring
          _ = C * (Q * Y₁) := by rw [add_mul, one_mul, mul_add, add_sub_cancel_left, mul_assoc]
      rw [hB_K, hQD_comm, hAY12]
      have hpoly : (1 / 2 : ℝ) • ((C - 5 * D ^ 2 - 5 * D - 2) * Y₁) +
          (1 / 2 : ℝ) • (Q * Y₁) + (1 / 2 : ℝ) • (Q * Y₁) +
          (3 / 4 : ℝ) • ((2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁) =
          (-2 : ℝ) • (C * Y₁) + (3 / 2 : ℝ) • Y₁ := by
        rw [show (C - 5 * D ^ 2 - 5 * D - 2) * Y₁ =
            C * Y₁ - (5 : ℝ) • (D ^ 2 * Y₁) - (5 : ℝ) • (D * Y₁) - (2 : ℝ) • Y₁ by
              simp only [Algebra.smul_def, map_ofNat]; noncomm_ring,
          show Q * Y₁ = D ^ 2 * Y₁ + D * Y₁ + Y₁ - C * Y₁ by simp only [Q]; noncomm_ring,
          show (2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁ =
            (2 : ℝ) • (D ^ 2 * Y₁) + (2 : ℝ) • (D * Y₁) + (2 : ℝ) • Y₁ - (2 : ℝ) • (C * Y₁) by
              simp only [two_smul_eq]; noncomm_ring]
        module
      calc (c₀ ^ 3 / 2) • (C * ((C - 5 * D ^ 2 - 5 * D - 2) * Y₁)) +
              (c₀ ^ 3 / 2) • (C * (Q * Y₁)) + (c₀ ^ 3 / 2) • (C * (Q * Y₁)) +
              (3 / 4 * c₀ ^ 3) • (C * ((2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁))
          = c₀ ^ 3 • (C * ((1 / 2 : ℝ) • ((C - 5 * D ^ 2 - 5 * D - 2) * Y₁) +
              (1 / 2 : ℝ) • (Q * Y₁) + (1 / 2 : ℝ) • (Q * Y₁) +
              (3 / 4 : ℝ) • ((2 * D ^ 2 + 2 * D + 2 - 2 * C) * Y₁))) := by
            simp only [mul_add, mul_smul_comm, smul_add, smul_smul]
            rw [show c₀ ^ 3 * (1 / 2 : ℝ) = c₀ ^ 3 / 2 by ring,
              show c₀ ^ 3 * (3 / 4 : ℝ) = 3 / 4 * c₀ ^ 3 by ring]
        _ = c₀ ^ 3 • (C * ((-2 : ℝ) • (C * Y₁) + (3 / 2 : ℝ) • Y₁)) := by rw [hpoly]
        _ = (-2 * c₀ ^ 3) • (C ^ 2 * Y₁) + (3 / 2 * c₀ ^ 3) • (C * Y₁) := by
            rw [mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← sq, smul_add, smul_smul,
              smul_smul, show c₀ ^ 3 * (-2 : ℝ) = -2 * c₀ ^ 3 by ring,
              show c₀ ^ 3 * (3 / 2 : ℝ) = 3 / 2 * c₀ ^ 3 by ring]
    have hc12_term :
        (1 / 2 : ℝ) • comm (Q * Y₁) ((D + 1) * Y₁ ^ 2) +
          (3 / 4 : ℝ) • anticomm (Y₁ ^ 2) (Q * Y₁) =
        (-2 : ℝ) • (C * Y₁ ^ 3) + (7 / 2 : ℝ) • Y₁ ^ 3 := by
      have hcommQY : comm (Q * Y₁) ((D + 1) * Y₁ ^ 2) =
          (Q * (D + 2) - (D + 1) * (D ^ 2 + 5 * D + 7 - C)) * Y₁ ^ 3 := by
        have hy1_D1 : Y₁ * (D + 1) = (D + 2) * Y₁ := by
          rw [mul_add, mul_one, hy1d]; noncomm_ring
        calc comm (Q * Y₁) ((D + 1) * Y₁ ^ 2)
            = Q * (Y₁ * (D + 1)) * Y₁ ^ 2 - (D + 1) * (Y₁ ^ 2 * Q) * Y₁ := by
              rw [comm_def]; noncomm_ring
          _ = Q * ((D + 2) * Y₁) * Y₁ ^ 2 -
              (D + 1) * ((D ^ 2 + 5 * D + 7 - C) * Y₁ ^ 2) * Y₁ := by
              rw [hy1_D1, hy2Q]
          _ = (Q * (D + 2) - (D + 1) * (D ^ 2 + 5 * D + 7 - C)) * Y₁ ^ 3 := by noncomm_ring
      have hantiQY : anticomm (Y₁ ^ 2) (Q * Y₁) =
          ((D ^ 2 + 5 * D + 7 - C) + Q) * Y₁ ^ 3 := by
        rw [anticomm_def, ← mul_assoc (Y₁ ^ 2) Q, hy2Q]; noncomm_ring
      have hinner1 : (Q * (D + 2) - (D + 1) * (D ^ 2 + 5 * D + 7 - C)) * Y₁ ^ 3 =
          (-3 * D ^ 2 - 9 * D - 5 - C) * Y₁ ^ 3 := by
        simp only [Q, mul_add, add_mul, sub_mul, mul_sub, one_mul, hCD]; noncomm_ring
      have hinner2 : ((D ^ 2 + 5 * D + 7 - C) + Q) * Y₁ ^ 3 =
          (2 * D ^ 2 + 6 * D + 8 - 2 * C) * Y₁ ^ 3 := by simp only [Q]; noncomm_ring
      rw [hcommQY, hantiQY, hinner1, hinner2,
        show (-3 * D ^ 2 - 9 * D - 5 - C) * Y₁ ^ 3 =
          -(3 : ℝ) • (D ^ 2 * Y₁ ^ 3) - (9 : ℝ) • (D * Y₁ ^ 3) -
            (5 : ℝ) • Y₁ ^ 3 - C * Y₁ ^ 3 by
            simp only [Algebra.smul_def, map_neg, map_ofNat]; noncomm_ring,
        show (2 * D ^ 2 + 6 * D + 8 - 2 * C) * Y₁ ^ 3 =
          (2 : ℝ) • (D ^ 2 * Y₁ ^ 3) + (6 : ℝ) • (D * Y₁ ^ 3) + (8 : ℝ) • Y₁ ^ 3 -
            (2 : ℝ) • (C * Y₁ ^ 3) by
            simp only [Algebra.smul_def, map_ofNat]; noncomm_ring]
      module
    have hsplit : Y₂₀ * K - K * Y₂₀ + c₀ • (H * Y₂₀) +
        (3 / 2 : ℝ) • (c₁ • anticomm (Y₁ ^ 2) Y₂₀) =
        (c₀ ^ 6 / 2) • (comm (C * D₆) (C * D) + C * (C * D₆)) +
        c₁ • ((c₀ ^ 3 / 2) • comm (C * D₆) ((D + 1) * Y₁ ^ 2) +
          (c₀ ^ 3 / 2) • comm (Q * Y₁) (C * D) + (c₀ ^ 3 / 2) • (C * (Q * Y₁)) +
          (3 / 4 * c₀ ^ 3) • anticomm (Y₁ ^ 2) (C * D₆)) +
        c₁ ^ 2 • ((1 / 2 : ℝ) • comm (Q * Y₁) ((D + 1) * Y₁ ^ 2) +
          (3 / 4 : ℝ) • anticomm (Y₁ ^ 2) (Q * Y₁)) := by
      rw [hK_eq, show Y₂₀ * (c₀ ^ 3 • (C * D) + c₁ • ((D + 1) * Y₁ ^ 2)) -
          (c₀ ^ 3 • (C * D) + c₁ • ((D + 1) * Y₁ ^ 2)) * Y₂₀ =
          comm Y₂₀ (c₀ ^ 3 • (C * D) + c₁ • ((D + 1) * Y₁ ^ 2)) from (comm_def _ _).symm]
      dsimp only [Y₂₀, H, sl2H]
      simp only [comm_add_left, comm_add_right, comm_smul_left, comm_smul_right,
        anticomm_add_right, anticomm_smul_right, mul_add, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_smul]
      rw [show c₀ * (c₀ ^ 3 / 2 * c₀ ^ 2) = c₀ ^ 6 / 2 by ring,
        show c₀ * (c₁ / 2 * c₀ ^ 2) = c₁ * (c₀ ^ 3 / 2) by ring,
        show (3 / 2 : ℝ) * (c₁ * (c₀ ^ 3 / 2)) = c₁ * (3 / 4 * c₀ ^ 3) by ring,
        show (3 / 2 : ℝ) * (c₁ * (c₁ / 2)) = c₁ ^ 2 * (3 / 4) by ring,
        show c₀ ^ 3 * (c₀ ^ 3 / 2) = c₀ ^ 6 / 2 by ring,
        show c₀ ^ 3 * (c₁ / 2) = c₁ * (c₀ ^ 3 / 2) by ring,
        show c₁ * (c₁ / 2) = c₁ ^ 2 * (1 / 2) by ring]
      abel
    rw [hsplit, hA_comm, smul_zero, zero_add, hc0c1_term, hc12_term]
    have hH2Y1 : H ^ 2 * Y₁ = c₀ ^ 4 • (C ^ 2 * Y₁) := by
      dsimp only [H, sl2H]
      rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq C, smul_mul_assoc,
        show c₀ ^ 2 * c₀ ^ 2 = c₀ ^ 4 by ring]
    have hHY1_3 : H * Y₁ ^ 3 = c₀ ^ 2 • (C * Y₁ ^ 3) := by
      dsimp only [H, sl2H]; rw [smul_mul_assoc]
    have hHY1 : H * Y₁ = c₀ ^ 2 • (C * Y₁) := by dsimp only [H, sl2H]; rw [smul_mul_assoc]
    rw [hH2Y1, hHY1_3, hHY1]
    simp only [smul_add, smul_smul]
    rw [show c₁ * (-2 * c₀ ^ 3) = -2 * c₁ / c₀ * c₀ ^ 4 by field_simp [hc₀],
      show c₁ * (3 / 2 * c₀ ^ 3) = 3 / 2 * c₀ * c₁ * c₀ ^ 2 by ring,
      show c₁ ^ 2 * (-2 : ℝ) = -2 * c₁ ^ 2 / c₀ ^ 2 * c₀ ^ 2 by field_simp [hc₀],
      show c₁ ^ 2 * (7 / 2 : ℝ) = 7 / 2 * c₁ ^ 2 by ring]
    module
  have hΔK : Δ * K - K * Δ =
      c₀ ^ 6 • (C ^ 2 * Y₁) + (4 * c₀ ^ 3 * c₁) • (C * Y₁ ^ 3) + (3 * c₁ ^ 2) • Y₁ ^ 5 := by
    rw [← comm_def, hK_eq]
    simp only [Δ, comm_add_left, comm_add_right, comm_smul_left, comm_smul_right]
    have ha1' : comm (C * Y₁) (C * D) = C ^ 2 * Y₁ := by
      calc comm (C * Y₁) (C * D)
          = C * (Y₁ * C) * D - C * (D * C) * Y₁ := by rw [comm_def]; noncomm_ring
        _ = C * C * (Y₁ * D - D * Y₁) := by rw [← hCY1, ← hCD]; noncomm_ring
        _ = C ^ 2 * Y₁ := by rw [hY1D, sq]
    have ha2' : comm (C * Y₁) ((D + 1) * Y₁ ^ 2) = C * Y₁ ^ 3 := by
      have hDC : (D + 1) * C = C * (D + 1) := by
        rw [add_mul, one_mul, ← hCD, mul_add, mul_one]
      have hy1_D1 : Y₁ * (D + 1) = (D + 2) * Y₁ := by
        rw [mul_add, mul_one, hy1d]; noncomm_ring
      calc comm (C * Y₁) ((D + 1) * Y₁ ^ 2)
          = C * (Y₁ * (D + 1) * Y₁ ^ 2) - (D + 1) * (Y₁ ^ 2 * C) * Y₁ := by
            rw [comm_def]; noncomm_ring
        _ = C * ((D + 2) * Y₁ ^ 3) - C * ((D + 1) * Y₁ ^ 3) := by
            rw [hY2_C, show ((D + 1) * (C * Y₁ ^ 2)) * Y₁ = ((D + 1) * C) * (Y₁ ^ 2 * Y₁) by
                noncomm_ring, hDC, hy1_D1,
              show Y₁ ^ 2 * Y₁ = Y₁ ^ 3 by noncomm_ring,
              show (D + 2) * Y₁ * Y₁ ^ 2 = (D + 2) * Y₁ ^ 3 by
                rw [mul_assoc, show Y₁ * Y₁ ^ 2 = Y₁ ^ 3 by noncomm_ring]]
            noncomm_ring
        _ = C * Y₁ ^ 3 := by noncomm_ring
    have ha3' : comm (Y₁ ^ 3) (C * D) = 3 * (C * Y₁ ^ 3) := by
      calc comm (Y₁ ^ 3) (C * D)
          = (Y₁ ^ 3 * C) * D - C * (D * Y₁ ^ 3) := by rw [comm_def]; noncomm_ring
        _ = C * (Y₁ ^ 3 * D - D * Y₁ ^ 3) := by rw [hY3_C]; noncomm_ring
        _ = 3 * (C * Y₁ ^ 3) := by rw [hy3d]; noncomm_ring
    have ha4' : comm (Y₁ ^ 3) ((D + 1) * Y₁ ^ 2) = 3 * Y₁ ^ 5 := by
      calc comm (Y₁ ^ 3) ((D + 1) * Y₁ ^ 2)
          = (Y₁ ^ 3 * D) * Y₁ ^ 2 + Y₁ ^ 3 * Y₁ ^ 2 - (D + 1) * (Y₁ ^ 2 * Y₁ ^ 3) := by
            rw [comm_def]; noncomm_ring
        _ = (D + 3) * Y₁ ^ 5 + Y₁ ^ 5 - (D + 1) * Y₁ ^ 5 := by
            rw [hy3d, show Y₁ ^ 3 * Y₁ ^ 2 = Y₁ ^ 5 by noncomm_ring,
              show Y₁ ^ 2 * Y₁ ^ 3 = Y₁ ^ 5 by noncomm_ring]; noncomm_ring
        _ = 3 * Y₁ ^ 5 := by noncomm_ring
    have h3mul : ∀ x : R, (3 : ℝ) • x = 3 * x := fun x ↦ by rw [Algebra.smul_def, map_ofNat]
    rw [ha1', ha2', ha3', ha4', ← h3mul (C * Y₁ ^ 3), ← h3mul (Y₁ ^ 5)]
    simp only [smul_add, smul_smul]
    rw [show c₀ ^ 3 * c₀ ^ 3 = c₀ ^ 6 by ring,
      show c₀ ^ 3 * (c₁ * 3) = 3 * c₀ ^ 3 * c₁ by ring,
      show c₁ * c₀ ^ 3 = c₀ ^ 3 * c₁ by ring,
      show c₁ * (c₁ * 3) = 3 * c₁ ^ 2 by ring]
    have hmid : (3 * c₀ ^ 3 * c₁) • (C * Y₁ ^ 3) + (c₀ ^ 3 * c₁) • (C * Y₁ ^ 3) =
        (4 * c₀ ^ 3 * c₁) • (C * Y₁ ^ 3) := by rw [← add_smul]; congr 1; ring
    rw [add_assoc (c₀ ^ 6 • (C ^ 2 * Y₁)), ← add_assoc ((3 * c₀ ^ 3 * c₁) • (C * Y₁ ^ 3)), hmid]
    abel
  have hRHS_Δ : c₀ • (H * Δ) + (3 / 2 : ℝ) • (c₁ • anticomm (Y₁ ^ 2) Δ) =
      c₀ ^ 6 • (C ^ 2 * Y₁) + (4 * c₀ ^ 3 * c₁) • (C * Y₁ ^ 3) + (3 * c₁ ^ 2) • Y₁ ^ 5 := by
    have haΔ : anticomm (Y₁ ^ 2) Δ = (2 : ℝ) • (c₀ ^ 3 • (C * Y₁ ^ 3) + c₁ • Y₁ ^ 5) := by
      have ht1 : Y₁ ^ 2 * (C * Y₁) + (C * Y₁) * Y₁ ^ 2 = (2 : ℝ) • (C * Y₁ ^ 3) := by
        calc Y₁ ^ 2 * (C * Y₁) + (C * Y₁) * Y₁ ^ 2
            = (Y₁ ^ 2 * C) * Y₁ + C * (Y₁ * Y₁ ^ 2) := by noncomm_ring
          _ = C * (Y₁ ^ 2 * Y₁) + C * (Y₁ * Y₁ ^ 2) := by rw [hY2_C]; noncomm_ring
          _ = (2 : ℝ) • (C * Y₁ ^ 3) := by
              rw [show Y₁ ^ 2 * Y₁ = Y₁ ^ 3 by noncomm_ring,
                show Y₁ * Y₁ ^ 2 = Y₁ ^ 3 by noncomm_ring, two_smul_eq]; noncomm_ring
      have ht2 : Y₁ ^ 2 * Y₁ ^ 3 + Y₁ ^ 3 * Y₁ ^ 2 = (2 : ℝ) • Y₁ ^ 5 := by
        rw [show Y₁ ^ 2 * Y₁ ^ 3 = Y₁ ^ 5 by noncomm_ring,
          show Y₁ ^ 3 * Y₁ ^ 2 = Y₁ ^ 5 by noncomm_ring, two_smul_eq, two_mul]
      rw [anticomm_def]; simp only [Δ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      rw [show c₀ ^ 3 • (Y₁ ^ 2 * (C * Y₁)) + c₁ • (Y₁ ^ 2 * Y₁ ^ 3) +
          (c₀ ^ 3 • ((C * Y₁) * Y₁ ^ 2) + c₁ • (Y₁ ^ 3 * Y₁ ^ 2)) =
          c₀ ^ 3 • (Y₁ ^ 2 * (C * Y₁) + (C * Y₁) * Y₁ ^ 2) +
            c₁ • (Y₁ ^ 2 * Y₁ ^ 3 + Y₁ ^ 3 * Y₁ ^ 2) by simp only [smul_add]; abel,
        ht1, ht2]
      module
    have hHΔ : H * Δ = c₀ ^ 5 • (C ^ 2 * Y₁) + (c₀ ^ 2 * c₁) • (C * Y₁ ^ 3) := by
      simp only [H, sl2H, Δ, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [show c₀ ^ 3 * c₀ ^ 2 = c₀ ^ 5 by ring, mul_comm c₁ (c₀ ^ 2),
        show C * (C * Y₁) = C ^ 2 * Y₁ by rw [sq, mul_assoc]]
    rw [haΔ, hHΔ]
    simp only [smul_add, smul_smul]
    rw [show (3 / 2 : ℝ) * (c₁ * (2 * c₀ ^ 3)) = 3 * c₀ ^ 3 * c₁ by ring,
      show (3 / 2 : ℝ) * (c₁ * (2 * c₁)) = 3 * c₁ ^ 2 by ring,
      show c₀ * c₀ ^ 5 = c₀ ^ 6 by ring, show c₀ * (c₀ ^ 2 * c₁) = c₀ ^ 3 * c₁ by ring]
    module
  have hfull : Y₂ * K - K * Y₂ + c₀ • (H * Y₂) + (3 / 2 : ℝ) • (c₁ • anticomm (Y₁ ^ 2) Y₂) =
      (Y₂₀ * K - K * Y₂₀ + c₀ • (H * Y₂₀) + (3 / 2 : ℝ) • (c₁ • anticomm (Y₁ ^ 2) Y₂₀)) +
        μ • ((Δ * K - K * Δ) + (c₀ • (H * Δ) + (3 / 2 : ℝ) • (c₁ • anticomm (Y₁ ^ 2) Δ))) := by
    rw [hY2_eq]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      anticomm_add_right, anticomm_smul_right]; module
  have hsum_eq : Y₂ * K - K * Y₂ + c₀ • (H * Y₂) +
      (3 / 2 : ℝ) • (c₁ • (Y₁ ^ 2 * Y₂ + Y₂ * Y₁ ^ 2)) =
      r₅ • Y₁ ^ 5 + d₁ • (H ^ 2 * Y₁) + d₂ • (H * Y₁ ^ 3) + (3 / 2 * c₀ * c₁) • (H * Y₁) +
        (7 / 2 * c₁ ^ 2) • Y₁ ^ 3 := by
    have hH2Y1 : H ^ 2 * Y₁ = c₀ ^ 4 • (C ^ 2 * Y₁) := by
      dsimp only [H, sl2H]
      rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq C, smul_mul_assoc,
        show c₀ ^ 2 * c₀ ^ 2 = c₀ ^ 4 by ring]
    have hHY1_3 : H * Y₁ ^ 3 = c₀ ^ 2 • (C * Y₁ ^ 3) := by dsimp only [H, sl2H]; rw [smul_mul_assoc]
    have hHY1 : H * Y₁ = c₀ ^ 2 • (C * Y₁) := by dsimp only [H, sl2H]; rw [smul_mul_assoc]
    rw [← anticomm_def (Y₁ ^ 2) Y₂, hfull, h2K₀, hΔK, hRHS_Δ, hH2Y1, hHY1_3, hHY1]
    simp only [μ, r₅, d₁, d₂, quinticParamR5_def, quinticParamD1_def, quinticParamD2_def,
      smul_add, smul_smul]
    have hA : -2 * c₁ / c₀ * c₀ ^ 4 + c₂ ^ 2 / (2 * c₁ ^ 2) * (c₀ ^ 6 + c₀ ^ 6) =
        (c₀ ^ 3 * c₂ ^ 2 - 2 * c₁ ^ 3) / (c₀ * c₁ ^ 2) * c₀ ^ 4 := by
      field_simp [hc₀, hc₁]; ring
    have hB : -2 * c₁ ^ 2 / c₀ ^ 2 * c₀ ^ 2 +
        c₂ ^ 2 / (2 * c₁ ^ 2) * (4 * c₀ ^ 3 * c₁ + 4 * c₀ ^ 3 * c₁) =
        2 * (2 * c₀ ^ 3 * c₂ ^ 2 - c₁ ^ 3) / (c₀ ^ 2 * c₁) * c₀ ^ 2 := by
      field_simp [hc₀, hc₁]; ring
    have hC' : c₂ ^ 2 / (2 * c₁ ^ 2) * (3 * c₁ ^ 2 + 3 * c₁ ^ 2) = 3 * c₂ ^ 2 := by
      field_simp [hc₁]; ring
    calc _ = (-2 * c₁ / c₀ * c₀ ^ 4 + c₂ ^ 2 / (2 * c₁ ^ 2) * (c₀ ^ 6 + c₀ ^ 6)) • (C ^ 2 * Y₁) +
        (-2 * c₁ ^ 2 / c₀ ^ 2 * c₀ ^ 2 +
          c₂ ^ 2 / (2 * c₁ ^ 2) * (4 * c₀ ^ 3 * c₁ + 4 * c₀ ^ 3 * c₁)) • (C * Y₁ ^ 3) +
        (3 / 2 * c₀ * c₁ * c₀ ^ 2) • (C * Y₁) +
        (7 / 2 * c₁ ^ 2) • Y₁ ^ 3 +
        (c₂ ^ 2 / (2 * c₁ ^ 2) * (3 * c₁ ^ 2 + 3 * c₁ ^ 2)) • Y₁ ^ 5 := by module
      _ = _ := by rw [hA, hB, hC']; module
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at hsum_eq; rw [← hsum_eq]; module)

private lemma sl2_quintic_tuple_aux {Y₁ D D₆ C : R} (hY1D : Y₁ * D - D * Y₁ = Y₁)
    (hY1D6 : Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) (hDD6 : D * D₆ - D₆ * D = D₆)
    (hC : C = D ^ 2 - D₆ * Y₁ - D) {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    IsQuinticTuple c₀ c₁ (quinticParamR5 c₂) (quinticParamD1 c₀ c₁ c₂) (quinticParamD2 c₀ c₁ c₂)
      Y₁ (sl2Y₂ Y₁ D₆ C c₀ c₁ c₂) (sl2K Y₁ D C c₀ c₁) (sl2H C c₀) := by
  set H := sl2H C c₀; set K := sl2K Y₁ D C c₀ c₁; set Y₂ := sl2Y₂ Y₁ D₆ C c₀ c₁ c₂
  obtain ⟨hCY1, hCD, hCD6⟩ := sl2_casimir_comm hY1D hY1D6 hDD6 hC
  obtain ⟨⟨hy1d, _, _, _, _, _⟩, _⟩ := sl2_shift_rules hY1D hY1D6 hDD6 hC
  obtain ⟨hY2_C, hY3_C, hQC⟩ := sl2_quintic_C_comm hY1D hY1D6 hDD6 hC
  let Q : R := D ^ 2 + D + 1 - C
  let Y₂₀ : R := (c₀ ^ 3 / 2) • (C * D₆) + (c₁ / 2) • (Q * Y₁)
  let Δ : R := c₀ ^ 3 • (C * Y₁) + c₁ • Y₁ ^ 3
  have hy1Q : Y₁ * Q = (D ^ 2 + 3 * D + 3 - C) * Y₁ := by
    simp only [Q, mul_sub, mul_add, mul_one, hy1d, show Y₁ * D ^ 2 = (D ^ 2 + 2 * D + 1) * Y₁ by
      rw [sq, ← mul_assoc, hy1d, mul_assoc (D + 1), hy1d]; noncomm_ring, ← hCY1]; noncomm_ring
  obtain ⟨hK_eq, hY2_eq⟩ := sl2_quintic_decomp hY1D hY1D6 hDD6 hC c₀ c₁ c₂
  change K = _ at hK_eq
  change Y₂ = Y₂₀ + (c₂ ^ 2 / (2 * c₁ ^ 2)) • Δ at hY2_eq
  have hΔ_eq : c₀ • (H * Y₁) + c₁ • Y₁ ^ 3 = Δ := by
    dsimp only [H, sl2H, Δ]
    rw [smul_mul_assoc, smul_smul, show c₀ * c₀ ^ 2 = c₀ ^ 3 by ring]
  have hH_comm : H * Y₁ = Y₁ * H ∧ H * Y₂ = Y₂ * H ∧ H * K = K * H := by
    have hHC : ∀ x : R, C * x = x * C → H * x = x * H := fun x hx ↦ by
      simp only [H, sl2H, smul_mul_assoc, mul_smul_comm, hx]
    refine ⟨hHC Y₁ hCY1, hHC Y₂ ?_, hHC K ?_⟩
    · have hQY1_C : C * (Q * Y₁) = (Q * Y₁) * C := by
        rw [← mul_assoc, ← hQC, mul_assoc, hCY1, mul_assoc]
      have hCY1_C : C * (C * Y₁) = (C * Y₁) * C := by
        calc C * (C * Y₁) = C * (Y₁ * C) := by rw [hCY1]
          _ = (C * Y₁) * C := by rw [mul_assoc]
      have hCD6_C : C * (C * D₆) = (C * D₆) * C := by
        calc C * (C * D₆) = C * (D₆ * C) := by rw [hCD6]
          _ = (C * D₆) * C := by rw [mul_assoc]
      rw [hY2_eq]
      simp only [Y₂₀, Δ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        hCD6_C, hQY1_C, hCY1_C, hY3_C]
    · have hCD_C : C * (C * D) = (C * D) * C := by
        calc C * (C * D) = C * (D * C) := by rw [hCD]
          _ = (C * D) * C := by rw [mul_assoc]
      have hDY2_C : C * ((D + 1) * Y₁ ^ 2) = ((D + 1) * Y₁ ^ 2) * C := by
        calc C * ((D + 1) * Y₁ ^ 2) = (C * (D + 1)) * Y₁ ^ 2 := (mul_assoc _ _ _).symm
          _ = ((D + 1) * C) * Y₁ ^ 2 := by
              rw [show C * (D + 1) = (D + 1) * C by rw [mul_add, add_mul, mul_one, one_mul, hCD]]
          _ = (D + 1) * (C * Y₁ ^ 2) := mul_assoc _ _ _
          _ = ((D + 1) * Y₁ ^ 2) * C := by rw [← hY2_C, ← mul_assoc]
      rw [hK_eq, mul_add C, add_mul _ _ C]
      simp only [mul_smul_comm, smul_mul_assoc]
      rw [hCD_C, hDY2_C]
  have h12₀ : Y₁ * Y₂₀ - Y₂₀ * Y₁ = K := by
    rw [← comm_def, hK_eq]; simp only [Y₂₀, comm_add_right, comm_smul_right]
    have hc1 : comm Y₁ (C * D₆) = (2 : ℝ) • (C * D) := by
      calc comm Y₁ (C * D₆) = Y₁ * (C * D₆) - (C * D₆) * Y₁ := comm_def _ _
        _ = C * (Y₁ * D₆) - C * (D₆ * Y₁) := by
            rw [← mul_assoc Y₁ C D₆, ← hCY1, mul_assoc C Y₁ D₆, mul_assoc C D₆ Y₁]
        _ = C * (Y₁ * D₆ - D₆ * Y₁) := by rw [← mul_sub]
        _ = (2 : ℝ) • (C * D) := by rw [hY1D6, mul_smul_comm]
    have hc2 : comm Y₁ (Q * Y₁) = (2 : ℝ) • ((D + 1) * Y₁ ^ 2) := by
      rw [comm_def, ← mul_assoc, hy1Q, two_smul_eq]; simp only [Q]; noncomm_ring
    rw [hc1, hc2, smul_smul, smul_smul,
      show c₀ ^ 3 / 2 * 2 = c₀ ^ 3 by ring, show c₁ / 2 * 2 = c₁ by ring]
  have hY1_Δ : Y₁ * Δ - Δ * Y₁ = 0 := by
    simp only [Δ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [← mul_assoc Y₁ C Y₁, ← hCY1, mul_assoc]; noncomm_ring
  have h12 : Y₁ * Y₂ - Y₂ * Y₁ = K := by
    rw [hY2_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      show Y₁ * Y₂₀ + (c₂ ^ 2 / (2 * c₁ ^ 2)) • (Y₁ * Δ) -
          (Y₂₀ * Y₁ + (c₂ ^ 2 / (2 * c₁ ^ 2)) • (Δ * Y₁)) =
        (Y₁ * Y₂₀ - Y₂₀ * Y₁) + (c₂ ^ 2 / (2 * c₁ ^ 2)) • (Y₁ * Δ - Δ * Y₁) by module,
      h12₀, hY1_Δ, smul_zero, add_zero]
  have h1K : Y₁ * K - K * Y₁ = c₁ • Y₁ ^ 3 + c₀ • (H * Y₁) := by
    rw [hK_eq, add_comm (c₁ • Y₁ ^ 3), hΔ_eq, ← comm_def]
    simp only [Δ, comm_add_right, comm_smul_right]
    have hc1 : comm Y₁ (C * D) = C * Y₁ := by
      rw [comm_def, ← mul_assoc, ← hCY1, mul_assoc, mul_assoc C D Y₁, ← mul_sub, hY1D]
    have hc2 : comm Y₁ ((D + 1) * Y₁ ^ 2) = Y₁ ^ 3 := by
      rw [comm_def, ← mul_assoc, mul_add, mul_one, hy1d]; noncomm_ring
    rw [hc1, hc2]
  exact isQuinticTuple_iff.mpr ⟨hH_comm.1, hH_comm.2.1, hH_comm.2.2, h12, h1K,
    sl2_quintic_h2K_aux hY1D hY1D6 hDD6 hC hc₀ hc₁⟩

private lemma sl2_quintic_casimir_aux {Y₁ D D₆ C : R} (hY1D : Y₁ * D - D * Y₁ = Y₁)
    (hY1D6 : Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) (hDD6 : D * D₆ - D₆ * D = D₆)
    (hC : C = D ^ 2 - D₆ * Y₁ - D) {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    sl2K Y₁ D C c₀ c₁ ^ 2 -
        c₁ • (Y₁ ^ 3 * sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ + sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ * Y₁ ^ 3) -
        c₀ • (sl2H C c₀ * (Y₁ * sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ + sl2Y₂ Y₁ D₆ C c₀ c₁ c₂ * Y₁)) +
        (quinticParamR5 c₂ / 3) • Y₁ ^ 6 + (4 * c₁ ^ 2) • Y₁ ^ 4 +
        (quinticParamD2 c₀ c₁ c₂ / 2) • (sl2H C c₀ * Y₁ ^ 4) +
        (3 * c₀ * c₁) • (sl2H C c₀ * Y₁ ^ 2) +
        quinticParamD1 c₀ c₁ c₂ • (sl2H C c₀ ^ 2 * Y₁ ^ 2) =
      sl2H C c₀ ^ 3 := by
  set H := sl2H C c₀; set K := sl2K Y₁ D C c₀ c₁; set Y₂ := sl2Y₂ Y₁ D₆ C c₀ c₁ c₂
  set r₅ := quinticParamR5 c₂; set d₁ := quinticParamD1 c₀ c₁ c₂; set d₂ := quinticParamD2 c₀ c₁ c₂
  obtain ⟨hCY1, hCD, _⟩ := sl2_casimir_comm hY1D hY1D6 hDD6 hC
  obtain ⟨⟨hy1d, hy1d2, hy2d, _, hy3d, hy3d2⟩, ⟨_, _, ha1, _, ha3, _⟩⟩ :=
    sl2_shift_rules hY1D hY1D6 hDD6 hC
  obtain ⟨hY2_C, hY3_C, _⟩ := sl2_quintic_C_comm hY1D hY1D6 hDD6 hC
  let Q : R := D ^ 2 + D + 1 - C
  let μ : ℝ := c₂ ^ 2 / (2 * c₁ ^ 2)
  have hy1Q : Y₁ * Q = (D ^ 2 + 3 * D + 3 - C) * Y₁ := by
    simp only [Q, mul_sub, mul_add, mul_one, hy1d2, hy1d, ← hCY1]; noncomm_ring
  have hy3Q : Y₁ ^ 3 * Q = (D ^ 2 + 7 * D + 13 - C) * Y₁ ^ 3 := by
    simp only [Q, mul_sub, mul_add, mul_one, hy3d2, hy3d, hY3_C]; noncomm_ring
  let Δ : R := c₀ ^ 3 • (C * Y₁) + c₁ • Y₁ ^ 3
  let Y₂₀ : R := (c₀ ^ 3 / 2) • (C * D₆) + (c₁ / 2) • (Q * Y₁)
  obtain ⟨hK_eq, hY2_eq⟩ := sl2_quintic_decomp hY1D hY1D6 hDD6 hC c₀ c₁ c₂
  change K = _ at hK_eq
  change Y₂ = Y₂₀ + μ • Δ at hY2_eq
  have hK₀_sq : K ^ 2 = c₀ ^ 6 • (C ^ 2 * D ^ 2) +
      (c₀ ^ 3 * c₁) • ((2 * C * D ^ 2 + 4 * C * D + 2 * C) * Y₁ ^ 2) +
      c₁ ^ 2 • ((D ^ 2 + 4 * D + 3) * Y₁ ^ 4) := by
    rw [sq K, hK_eq]
    have ht1 : (C * D) * (C * D) = C ^ 2 * D ^ 2 := by
      rw [mul_assoc C D (C * D), ← mul_assoc D C D, ← hCD, sq C, sq D]; noncomm_ring
    have ht2 : (C * D) * ((D + 1) * Y₁ ^ 2) + ((D + 1) * Y₁ ^ 2) * (C * D) =
        (2 * C * D ^ 2 + 4 * C * D + 2 * C) * Y₁ ^ 2 := by
      rw [show ((D + 1) * Y₁ ^ 2) * (C * D) = (D + 1) * (Y₁ ^ 2 * C) * D by noncomm_ring,
        hY2_C, show (D + 1) * (C * Y₁ ^ 2) * D = ((D + 1) * C) * (Y₁ ^ 2 * D) by noncomm_ring,
        hy2d, show (D + 1) * C = C * (D + 1) by rw [add_mul, one_mul, ← hCD, mul_add, mul_one]]
      noncomm_ring
    have ht3 : ((D + 1) * Y₁ ^ 2) * ((D + 1) * Y₁ ^ 2) = (D ^ 2 + 4 * D + 3) * Y₁ ^ 4 := by
      rw [mul_assoc (D + 1) (Y₁ ^ 2), ← mul_assoc (Y₁ ^ 2) (D + 1), mul_add (Y₁ ^ 2) D 1, mul_one,
        hy2d]; noncomm_ring
    rw [add_mul, mul_add, mul_add]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [ht1, ht3, show c₀ ^ 3 * c₀ ^ 3 = c₀ ^ 6 by ring,
      show c₁ * c₀ ^ 3 = c₀ ^ 3 * c₁ by ring, show c₁ * c₁ = c₁ ^ 2 by ring]
    have hmid : (c₀ ^ 3 * c₁) • (C * D * ((D + 1) * Y₁ ^ 2)) +
        (c₀ ^ 3 * c₁) • (((D + 1) * Y₁ ^ 2) * (C * D)) =
        (c₀ ^ 3 * c₁) • ((2 * C * D ^ 2 + 4 * C * D + 2 * C) * Y₁ ^ 2) := by
      rw [← smul_add, ht2]
    rw [← hmid]; abel
  have haY1_0 : Y₁ * Y₂₀ + Y₂₀ * Y₁ =
      c₀ ^ 3 • (C * (D ^ 2 - C)) + c₁ • ((D ^ 2 + 2 * D + 2 - C) * Y₁ ^ 2) := by
    have hp1 : Y₁ * (C * D₆) + (C * D₆) * Y₁ = 2 * (C * (D ^ 2 - C)) := by
      calc Y₁ * (C * D₆) + (C * D₆) * Y₁
          = (Y₁ * C) * D₆ + C * (D₆ * Y₁) := by noncomm_ring
        _ = C * (Y₁ * D₆ + D₆ * Y₁) := by rw [← hCY1]; noncomm_ring
        _ = 2 * (C * (D ^ 2 - C)) := by rw [← anticomm_def, ha1]; noncomm_ring
    have hp2 : Y₁ * (Q * Y₁) + (Q * Y₁) * Y₁ = (2 * D ^ 2 + 4 * D + 4 - 2 * C) * Y₁ ^ 2 := by
      calc Y₁ * (Q * Y₁) + (Q * Y₁) * Y₁
          = (Y₁ * Q) * Y₁ + Q * Y₁ ^ 2 := by rw [sq]; noncomm_ring
        _ = (D ^ 2 + 3 * D + 3 - C) * Y₁ ^ 2 + Q * Y₁ ^ 2 := by rw [hy1Q, mul_assoc, ← sq]
        _ = (2 * D ^ 2 + 4 * D + 4 - 2 * C) * Y₁ ^ 2 := by simp only [Q]; noncomm_ring
    simp only [Y₂₀, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [show (c₀ ^ 3 / 2) • (Y₁ * (C * D₆)) + (c₁ / 2) • (Y₁ * (Q * Y₁)) +
          ((c₀ ^ 3 / 2) • (C * D₆ * Y₁) + (c₁ / 2) • (Q * Y₁ * Y₁)) =
        (c₀ ^ 3 / 2) • (Y₁ * (C * D₆) + (C * D₆) * Y₁) +
          (c₁ / 2) • (Y₁ * (Q * Y₁) + (Q * Y₁) * Y₁) by simp only [smul_add]; abel,
      hp1, hp2, show (2 * D ^ 2 + 4 * D + 4 - 2 * C) * Y₁ ^ 2 =
        2 * ((D ^ 2 + 2 * D + 2 - C) * Y₁ ^ 2) by noncomm_ring,
      ← two_smul_eq, ← two_smul_eq, smul_smul, smul_smul,
      show c₀ ^ 3 / 2 * 2 = c₀ ^ 3 by ring, show c₁ / 2 * 2 = c₁ by ring]
  have haY3_0 : Y₁ ^ 3 * Y₂₀ + Y₂₀ * Y₁ ^ 3 =
      c₀ ^ 3 • ((C * D ^ 2 + 2 * C * D + 3 * C - C ^ 2) * Y₁ ^ 2) +
        c₁ • ((D ^ 2 + 4 * D + 7 - C) * Y₁ ^ 4) := by
    have hp1 : Y₁ ^ 3 * (C * D₆) + (C * D₆) * Y₁ ^ 3 =
        2 * ((C * D ^ 2 + 2 * C * D + 3 * C - C ^ 2) * Y₁ ^ 2) := by
      calc Y₁ ^ 3 * (C * D₆) + (C * D₆) * Y₁ ^ 3
          = (Y₁ ^ 3 * C) * D₆ + C * (D₆ * Y₁ ^ 3) := by noncomm_ring
        _ = C * (Y₁ ^ 3 * D₆ + D₆ * Y₁ ^ 3) := by rw [hY3_C]; noncomm_ring
        _ = 2 * ((C * D ^ 2 + 2 * C * D + 3 * C - C ^ 2) * Y₁ ^ 2) := by
            rw [← anticomm_def, ha3, sq]; noncomm_ring
    have hp2 : Y₁ ^ 3 * (Q * Y₁) + (Q * Y₁) * Y₁ ^ 3 =
        (2 * D ^ 2 + 8 * D + 14 - 2 * C) * Y₁ ^ 4 := by
      calc Y₁ ^ 3 * (Q * Y₁) + (Q * Y₁) * Y₁ ^ 3
          = (Y₁ ^ 3 * Q) * Y₁ + Q * Y₁ ^ 4 := by
            rw [mul_assoc Q Y₁ (Y₁ ^ 3), show Y₁ * Y₁ ^ 3 = Y₁ ^ 4 by noncomm_ring]
            noncomm_ring
        _ = (D ^ 2 + 7 * D + 13 - C) * Y₁ ^ 4 + Q * Y₁ ^ 4 := by
            rw [hy3Q, mul_assoc, show Y₁ ^ 3 * Y₁ = Y₁ ^ 4 by noncomm_ring]
        _ = (2 * D ^ 2 + 8 * D + 14 - 2 * C) * Y₁ ^ 4 := by simp only [Q]; noncomm_ring
    simp only [Y₂₀, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [show (c₀ ^ 3 / 2) • (Y₁ ^ 3 * (C * D₆)) + (c₁ / 2) • (Y₁ ^ 3 * (Q * Y₁)) +
          ((c₀ ^ 3 / 2) • (C * D₆ * Y₁ ^ 3) + (c₁ / 2) • (Q * Y₁ * Y₁ ^ 3)) =
        (c₀ ^ 3 / 2) • (Y₁ ^ 3 * (C * D₆) + (C * D₆) * Y₁ ^ 3) +
          (c₁ / 2) • (Y₁ ^ 3 * (Q * Y₁) + (Q * Y₁) * Y₁ ^ 3) by simp only [smul_add]; abel,
      hp1, hp2, show (2 * D ^ 2 + 8 * D + 14 - 2 * C) * Y₁ ^ 4 =
        2 * ((D ^ 2 + 4 * D + 7 - C) * Y₁ ^ 4) by noncomm_ring,
      ← two_smul_eq ((C * D ^ 2 + 2 * C * D + 3 * C - C ^ 2) * Y₁ ^ 2),
      ← two_smul_eq ((D ^ 2 + 4 * D + 7 - C) * Y₁ ^ 4), smul_smul, smul_smul,
      show c₀ ^ 3 / 2 * 2 = c₀ ^ 3 by ring, show c₁ / 2 * 2 = c₁ by ring]
  have hH2Y2 : H ^ 2 * Y₁ ^ 2 = c₀ ^ 4 • (C ^ 2 * Y₁ ^ 2) := by
    dsimp only [H, sl2H]
    rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq C, smul_mul_assoc,
      show c₀ ^ 2 * c₀ ^ 2 = c₀ ^ 4 by ring]
  have hHY4 : H * Y₁ ^ 4 = c₀ ^ 2 • (C * Y₁ ^ 4) := by dsimp only [H, sl2H]; rw [smul_mul_assoc]
  have hcas₀ : K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂₀ + Y₂₀ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂₀ + Y₂₀ * Y₁)) +
      (4 * c₁ ^ 2) • Y₁ ^ 4 - (c₁ ^ 2 / c₀ ^ 2) • (H * Y₁ ^ 4) + (3 * c₀ * c₁) • (H * Y₁ ^ 2) -
      (2 * c₁ / c₀) • (H ^ 2 * Y₁ ^ 2) = H ^ 3 := by
    have hHY0 : H * (C * (D ^ 2 - C)) = c₀ ^ 2 • (C ^ 2 * D ^ 2 - C ^ 3) := by
      dsimp only [H, sl2H]; rw [smul_mul_assoc]; congr 1; simp only [sq, pow_three]; noncomm_ring
    have hHY2 : H * ((D ^ 2 + 2 * D + 2 - C) * Y₁ ^ 2) =
        c₀ ^ 2 • ((C * D ^ 2 + 2 * C * D + 2 * C - C ^ 2) * Y₁ ^ 2) := by
      dsimp only [H, sl2H]; rw [smul_mul_assoc]; congr 1; simp only [sq]; noncomm_ring
    have hHY2' : H * Y₁ ^ 2 = c₀ ^ 2 • (C * Y₁ ^ 2) := by dsimp only [H, sl2H]; rw [smul_mul_assoc]
    have hH1 : H * (c₀ ^ 3 • (C * (D ^ 2 - C)) + c₁ • ((D ^ 2 + 2 * D + 2 - C) * Y₁ ^ 2)) =
        c₀ ^ 5 • (C ^ 2 * D ^ 2 - C ^ 3) +
          (c₀ ^ 2 * c₁) • ((C * D ^ 2 + 2 * C * D + 2 * C - C ^ 2) * Y₁ ^ 2) := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, hHY0, hHY2, smul_smul, smul_smul,
        show c₀ ^ 3 * c₀ ^ 2 = c₀ ^ 5 by ring, show c₁ * c₀ ^ 2 = c₀ ^ 2 * c₁ by ring]
    have hH3 : H ^ 3 = c₀ ^ 6 • C ^ 3 := by
      simp only [H, sl2H, pow_three, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    have hC_sub1 : (2 * C * D ^ 2 + 4 * C * D + 2 * C) * Y₁ ^ 2 -
        (C * D ^ 2 + 2 * C * D + 3 * C - C ^ 2) * Y₁ ^ 2 -
        (C * D ^ 2 + 2 * C * D + 2 * C - C ^ 2) * Y₁ ^ 2 +
        (3 : ℝ) • (C * Y₁ ^ 2) - (2 : ℝ) • (C ^ 2 * Y₁ ^ 2) = 0 := by
      rw [show (3 : ℝ) • (C * Y₁ ^ 2) = 3 * (C * Y₁ ^ 2) by rw [Algebra.smul_def, map_ofNat],
        two_smul_eq]; noncomm_ring
    have hC_sub2 : (D ^ 2 + 4 * D + 3) * Y₁ ^ 4 - (D ^ 2 + 4 * D + 7 - C) * Y₁ ^ 4 +
        (4 : ℝ) • Y₁ ^ 4 - C * Y₁ ^ 4 = 0 := by
      rw [show (4 : ℝ) • Y₁ ^ 4 = 4 * Y₁ ^ 4 by rw [Algebra.smul_def, map_ofNat]]; noncomm_ring
    rw [hK₀_sq, haY3_0, haY1_0, hH2Y2, hHY4, hHY2', hH1, hH3]
    simp only [smul_add, smul_sub, smul_smul]
    rw [show c₁ * c₀ ^ 3 = c₀ ^ 3 * c₁ by ring,
      show c₀ * c₀ ^ 5 = c₀ ^ 6 by ring,
      show c₀ * (c₀ ^ 2 * c₁) = c₀ ^ 3 * c₁ by ring,
      show c₁ ^ 2 / c₀ ^ 2 * c₀ ^ 2 = c₁ ^ 2 by field_simp [hc₀],
      show 3 * c₀ * c₁ * c₀ ^ 2 = 3 * c₀ ^ 3 * c₁ by ring,
      show 2 * c₁ / c₀ * c₀ ^ 4 = 2 * c₀ ^ 3 * c₁ by field_simp [hc₀]]
    rw [show c₀ ^ 6 • (C ^ 2 * D ^ 2) +
        (c₀ ^ 3 * c₁) • ((2 * C * D ^ 2 + 4 * C * D + 2 * C) * Y₁ ^ 2) +
        c₁ ^ 2 • ((D ^ 2 + 4 * D + 3) * Y₁ ^ 4) -
        ((c₀ ^ 3 * c₁) • ((C * D ^ 2 + 2 * C * D + 3 * C - C ^ 2) * Y₁ ^ 2) +
          (c₁ * c₁) • ((D ^ 2 + 4 * D + 7 - C) * Y₁ ^ 4)) -
        (c₀ ^ 6 • (C ^ 2 * D ^ 2) - c₀ ^ 6 • C ^ 3 +
          (c₀ ^ 3 * c₁) • ((C * D ^ 2 + 2 * C * D + 2 * C - C ^ 2) * Y₁ ^ 2)) +
        (4 * c₁ ^ 2) • Y₁ ^ 4 - c₁ ^ 2 • (C * Y₁ ^ 4) +
        (3 * c₀ ^ 3 * c₁) • (C * Y₁ ^ 2) - (2 * c₀ ^ 3 * c₁) • (C ^ 2 * Y₁ ^ 2) =
        c₀ ^ 6 • C ^ 3 +
        (c₀ ^ 3 * c₁) • ((2 * C * D ^ 2 + 4 * C * D + 2 * C) * Y₁ ^ 2 -
          (C * D ^ 2 + 2 * C * D + 3 * C - C ^ 2) * Y₁ ^ 2 -
          (C * D ^ 2 + 2 * C * D + 2 * C - C ^ 2) * Y₁ ^ 2 +
          (3 : ℝ) • (C * Y₁ ^ 2) - (2 : ℝ) • (C ^ 2 * Y₁ ^ 2)) +
        c₁ ^ 2 • ((D ^ 2 + 4 * D + 3) * Y₁ ^ 4 - (D ^ 2 + 4 * D + 7 - C) * Y₁ ^ 4 +
          (4 : ℝ) • Y₁ ^ 4 - C * Y₁ ^ 4) by
      simp only [smul_add, smul_sub, smul_smul, ← sq c₁]; module]
    rw [hC_sub1, hC_sub2, smul_zero, smul_zero, add_zero, add_zero]
  have hY3Δ : Y₁ ^ 3 * Δ + Δ * Y₁ ^ 3 = (2 : ℝ) • (c₀ ^ 3 • (C * Y₁ ^ 4) + c₁ • Y₁ ^ 6) := by
    have ht1 : Y₁ ^ 3 * (C * Y₁) + (C * Y₁) * Y₁ ^ 3 = (2 : ℝ) • (C * Y₁ ^ 4) := by
      calc Y₁ ^ 3 * (C * Y₁) + (C * Y₁) * Y₁ ^ 3
          = (Y₁ ^ 3 * C) * Y₁ + C * (Y₁ * Y₁ ^ 3) := by noncomm_ring
        _ = C * (Y₁ ^ 3 * Y₁) + C * (Y₁ * Y₁ ^ 3) := by rw [hY3_C]; noncomm_ring
        _ = (2 : ℝ) • (C * Y₁ ^ 4) := by
            rw [show Y₁ ^ 3 * Y₁ = Y₁ ^ 4 by noncomm_ring,
              show Y₁ * Y₁ ^ 3 = Y₁ ^ 4 by noncomm_ring, two_smul_eq, two_mul]
    have ht2 : Y₁ ^ 3 * Y₁ ^ 3 + Y₁ ^ 3 * Y₁ ^ 3 = (2 : ℝ) • Y₁ ^ 6 := by
      rw [show Y₁ ^ 3 * Y₁ ^ 3 = Y₁ ^ 6 by noncomm_ring, two_smul_eq, two_mul]
    simp only [Δ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [show c₀ ^ 3 • (Y₁ ^ 3 * (C * Y₁)) + c₁ • (Y₁ ^ 3 * Y₁ ^ 3) +
        (c₀ ^ 3 • ((C * Y₁) * Y₁ ^ 3) + c₁ • (Y₁ ^ 3 * Y₁ ^ 3)) =
        c₀ ^ 3 • (Y₁ ^ 3 * (C * Y₁) + (C * Y₁) * Y₁ ^ 3) +
          c₁ • (Y₁ ^ 3 * Y₁ ^ 3 + Y₁ ^ 3 * Y₁ ^ 3) by simp only [smul_add]; abel,
      ht1, ht2]
    module
  have hY1Δ : Y₁ * Δ + Δ * Y₁ = (2 : ℝ) • (c₀ ^ 3 • (C * Y₁ ^ 2) + c₁ • Y₁ ^ 4) := by
    have ht1 : Y₁ * (C * Y₁) + (C * Y₁) * Y₁ = (2 : ℝ) • (C * Y₁ ^ 2) := by
      calc Y₁ * (C * Y₁) + (C * Y₁) * Y₁
          = (Y₁ * C) * Y₁ + C * (Y₁ * Y₁) := by noncomm_ring
        _ = C * (Y₁ * Y₁) + C * (Y₁ * Y₁) := by rw [← hCY1]; noncomm_ring
        _ = (2 : ℝ) • (C * Y₁ ^ 2) := by rw [← sq, two_smul_eq, two_mul]
    have ht2 : Y₁ * Y₁ ^ 3 + Y₁ ^ 3 * Y₁ = (2 : ℝ) • Y₁ ^ 4 := by
      rw [show Y₁ * Y₁ ^ 3 = Y₁ ^ 4 by noncomm_ring,
        show Y₁ ^ 3 * Y₁ = Y₁ ^ 4 by noncomm_ring, two_smul_eq, two_mul]
    simp only [Δ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [show c₀ ^ 3 • (Y₁ * (C * Y₁)) + c₁ • (Y₁ * Y₁ ^ 3) +
        (c₀ ^ 3 • ((C * Y₁) * Y₁) + c₁ • (Y₁ ^ 3 * Y₁)) =
        c₀ ^ 3 • (Y₁ * (C * Y₁) + (C * Y₁) * Y₁) + c₁ • (Y₁ * Y₁ ^ 3 + Y₁ ^ 3 * Y₁) by
          simp only [smul_add]; abel,
      ht1, ht2]
    module
  have hdiff : (K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂ + Y₂ * Y₁)) +
      (r₅ / 3) • Y₁ ^ 6 + (4 * c₁ ^ 2) • Y₁ ^ 4 + (d₂ / 2) • (H * Y₁ ^ 4) +
      (3 * c₀ * c₁) • (H * Y₁ ^ 2) + d₁ • (H ^ 2 * Y₁ ^ 2)) -
      (K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂₀ + Y₂₀ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂₀ + Y₂₀ * Y₁)) +
      (4 * c₁ ^ 2) • Y₁ ^ 4 - (c₁ ^ 2 / c₀ ^ 2) • (H * Y₁ ^ 4) + (3 * c₀ * c₁) • (H * Y₁ ^ 2) -
      (2 * c₁ / c₀) • (H ^ 2 * Y₁ ^ 2)) = 0 := by
    have ha3' : Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3 =
        (Y₁ ^ 3 * Y₂₀ + Y₂₀ * Y₁ ^ 3) + μ • (Y₁ ^ 3 * Δ + Δ * Y₁ ^ 3) := by
      rw [hY2_eq]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
    have ha1' : Y₁ * Y₂ + Y₂ * Y₁ =
        (Y₁ * Y₂₀ + Y₂₀ * Y₁) + μ • (Y₁ * Δ + Δ * Y₁) := by
      rw [hY2_eq]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
    have hHCY2 : H * (C * Y₁ ^ 2) = c₀ ^ 2 • (C ^ 2 * Y₁ ^ 2) := by
      dsimp only [H, sl2H]; rw [smul_mul_assoc, ← mul_assoc, ← sq]
    have hstep1 :
        (K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂ + Y₂ * Y₁)) +
          (r₅ / 3) • Y₁ ^ 6 + (4 * c₁ ^ 2) • Y₁ ^ 4 + (d₂ / 2) • (H * Y₁ ^ 4) +
          (3 * c₀ * c₁) • (H * Y₁ ^ 2) + d₁ • (H ^ 2 * Y₁ ^ 2)) -
        (K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂₀ + Y₂₀ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂₀ + Y₂₀ * Y₁)) +
          (4 * c₁ ^ 2) • Y₁ ^ 4 - (c₁ ^ 2 / c₀ ^ 2) • (H * Y₁ ^ 4) +
          (3 * c₀ * c₁) • (H * Y₁ ^ 2) - (2 * c₁ / c₀) • (H ^ 2 * Y₁ ^ 2)) =
        -(c₁ * μ) • (Y₁ ^ 3 * Δ + Δ * Y₁ ^ 3) - (c₀ * μ) • (H * (Y₁ * Δ + Δ * Y₁)) +
          (r₅ / 3) • Y₁ ^ 6 + (d₂ / 2 + c₁ ^ 2 / c₀ ^ 2) • (H * Y₁ ^ 4) +
          (d₁ + 2 * c₁ / c₀) • (H ^ 2 * Y₁ ^ 2) := by
      rw [ha3', ha1']
      simp only [mul_add, mul_smul_comm, smul_add, smul_smul, add_smul, neg_smul]
      abel
    have hA6 : -(c₁ * μ * (2 * c₁)) + r₅ / 3 = 0 := by
      dsimp only [μ, r₅]; rw [quinticParamR5_def]; field_simp [hc₁]; ring
    have hA4 : -(c₁ * μ * (2 * c₀ ^ 3)) - c₀ * μ * (c₀ ^ 2 * (2 * c₁)) +
        (d₂ / 2 + c₁ ^ 2 / c₀ ^ 2) * c₀ ^ 2 = 0 := by
      dsimp only [μ, d₂]; rw [quinticParamD2_def]; field_simp [hc₀, hc₁]; ring
    have hA2 : -(c₀ * μ * (c₀ ^ 2 * (2 * c₀ ^ 3))) + (d₁ + 2 * c₁ / c₀) * c₀ ^ 4 = 0 := by
      dsimp only [μ, d₁]; rw [quinticParamD1_def]; field_simp [hc₀, hc₁]; ring
    rw [hstep1, hY3Δ, hY1Δ]
    simp only [mul_add, mul_smul_comm, smul_add, smul_smul, hH2Y2, hHY4, hHCY2]
    calc _ = (-(c₁ * μ * (2 * c₁)) + r₅ / 3) • Y₁ ^ 6 +
          (-(c₁ * μ * (2 * c₀ ^ 3)) - c₀ * μ * (c₀ ^ 2 * (2 * c₁)) +
            (d₂ / 2 + c₁ ^ 2 / c₀ ^ 2) * c₀ ^ 2) • (C * Y₁ ^ 4) +
          (-(c₀ * μ * (c₀ ^ 2 * (2 * c₀ ^ 3))) +
            (d₁ + 2 * c₁ / c₀) * c₀ ^ 4) • (C ^ 2 * Y₁ ^ 2) := by module
      _ = 0 := by rw [hA6, hA4, hA2]; simp
  exact eq_of_sub_eq_zero (by rw [← hcas₀, hdiff])

/-- From an $\mathfrak{sl}_2$ triple `(Y₁, D, D₆)` with Casimir `C = D^2 - D₆ * Y₁ - D` in any
associative `ℝ`-algebra, the deformed quintic operators `(Y₁, Y₂, K, H)` satisfy `IsQuinticTuple`
and the functional identity `casimir = H^3`. -/
theorem sl2_quinticTuple_and_casimir {Y₁ D D₆ C : R} (hY1D : Y₁ * D - D * Y₁ = Y₁)
    (hY1D6 : Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) (hDD6 : D * D₆ - D₆ * D = D₆)
    (hC : C = D ^ 2 - D₆ * Y₁ - D) {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    let H : R := c₀ ^ 2 • C
    let K : R := c₀ • (D * H) + (c₁ / 2) • anticomm D (Y₁ ^ 2)
    let Y₂ : R := (c₀ / 2) • (D₆ * H) + (c₁ / 4) • anticomm D₆ (Y₁ ^ 2) +
      (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ • (H * Y₁) + c₁ • Y₁ ^ 3)
    let r₅ := (3 : ℝ) * c₂ ^ 2
    let d₁ := (c₀ ^ 3 * c₂ ^ 2 - 2 * c₁ ^ 3) / (c₀ * c₁ ^ 2)
    let d₂ := 2 * (2 * c₀ ^ 3 * c₂ ^ 2 - c₁ ^ 3) / (c₀ ^ 2 * c₁)
    IsQuinticTuple c₀ c₁ r₅ d₁ d₂ Y₁ Y₂ K H ∧
      (K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂ + Y₂ * Y₁)) +
        (r₅ / 3) • Y₁ ^ 6 + (4 * c₁ ^ 2) • Y₁ ^ 4 + (d₂ / 2) • (H * Y₁ ^ 4) +
        (3 * c₀ * c₁) • (H * Y₁ ^ 2) + d₁ • (H ^ 2 * Y₁ ^ 2) = H ^ 3) := by
  dsimp only
  rw [← quinticParamR5_def c₂, ← quinticParamD1_def c₀ c₁ c₂, ← quinticParamD2_def c₀ c₁ c₂]
  exact ⟨sl2_quintic_tuple_aux hY1D hY1D6 hDD6 hC hc₀ hc₁,
    sl2_quintic_casimir_aux hY1D hY1D6 hDD6 hC hc₀ hc₁⟩

/-- Any 2D Weyl realization `(dx, dy, mXs, my)` generates an $\mathfrak{sl}_2$ triple
`(Y₁, D, D₆)` with Casimir `C = mXs^2 * (dx^2 + dy^2)`. -/
theorem weyl2d_to_sl2 {dx dy mXs my : R}
    (hxy : dx * dy = dy * dx) (hm : mXs * my = my * mXs)
    (hdxx : dx * mXs = mXs * dx + 1) (hdyx : dy * mXs = mXs * dy)
    (hdxy : dx * my = my * dx) (hdyy : dy * my = my * dy + 1) :
    let Y₁ := dy
    let D := mXs * dx + my * dy
    let D₆ := (2 : ℝ) • (mXs * my * dx) + (my ^ 2 - mXs ^ 2) * dy
    let C := mXs ^ 2 * (dx ^ 2 + dy ^ 2)
    (Y₁ * D - D * Y₁ = Y₁) ∧ (Y₁ * D₆ - D₆ * Y₁ = (2 : ℝ) • D) ∧
      (D * D₆ - D₆ * D = D₆) ∧ (C = D ^ 2 - D₆ * Y₁ - D) := by
  have hm2 : mXs ^ 2 * my = my * mXs ^ 2 := by rw [sq, mul_assoc, hm, ← mul_assoc, hm, mul_assoc]
  have hy2 : dy * my ^ 2 = my ^ 2 * dy + 2 * my := by
    rw [sq, ← mul_assoc, hdyy, add_mul, one_mul, mul_assoc, hdyy]; noncomm_ring
  have hx2 : dx * mXs ^ 2 = mXs ^ 2 * dx + 2 * mXs := by
    rw [sq, ← mul_assoc, hdxx, add_mul, one_mul, mul_assoc, hdxx]; noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_add, add_mul, ← mul_assoc dy mXs dx, hdyx, mul_assoc mXs dy dx, ← hxy,
      ← mul_assoc mXs dx dy, ← mul_assoc dy my dy, hdyy, add_mul, one_mul]; noncomm_ring
  · have hdy_mxy : dy * (mXs * my) = mXs * my * dy + mXs := by
      rw [← mul_assoc, hdyx, mul_assoc, hdyy, mul_add, mul_one, ← mul_assoc]
    have hy_my2 : dy * ((my ^ 2 - mXs ^ 2) * dy) =
        (my ^ 2 - mXs ^ 2) * dy * dy + 2 * (my * dy) := by
      rw [← mul_assoc, mul_sub, hy2,
        show dy * mXs ^ 2 = mXs ^ 2 * dy by
          rw [sq, ← mul_assoc, hdyx, mul_assoc, hdyx, mul_assoc]]
      noncomm_ring
    rw [two_smul_eq, two_smul_eq, mul_add, add_mul,
      show dy * (2 * (mXs * my * dx)) = 2 * ((dy * (mXs * my)) * dx) by noncomm_ring,
      hdy_mxy, hy_my2, show 2 * (mXs * my * dx) * dy = 2 * (mXs * my * (dx * dy)) by noncomm_ring,
      hxy, show 2 * ((mXs * my * dy + mXs) * dx) = 2 * (mXs * my * (dy * dx)) + 2 * (mXs * dx) by
        noncomm_ring, ← hxy]
    noncomm_ring
  · rw [two_smul_eq]
    have hx_my2 : dx * (my ^ 2 - mXs ^ 2) = (my ^ 2 - mXs ^ 2) * dx - 2 * mXs := by
      rw [mul_sub, show dx * my ^ 2 = my ^ 2 * dx by
        rw [sq, ← mul_assoc, hdxy, mul_assoc, hdxy, mul_assoc], hx2]; noncomm_ring
    have hy_my2 : dy * (my ^ 2 - mXs ^ 2) = (my ^ 2 - mXs ^ 2) * dy + 2 * my := by
      rw [mul_sub, hy2, show dy * mXs ^ 2 = mXs ^ 2 * dy by
        rw [sq, ← mul_assoc, hdyx, mul_assoc, hdyx, mul_assoc]]; noncomm_ring
    have hx_mxy : dx * (mXs * my) = mXs * my * dx + my := by
      rw [← mul_assoc, hdxx, add_mul, one_mul, mul_assoc, hdxy, ← mul_assoc]
    have hy_mxy : dy * (mXs * my) = mXs * my * dy + mXs := by
      rw [← mul_assoc, hdyx, mul_assoc, hdyy, mul_add, mul_one, ← mul_assoc]
    rw [add_mul, mul_add, mul_add, mul_add, add_mul, add_mul,
      show mXs * dx * (2 * (mXs * my * dx)) = 2 * (mXs * ((dx * (mXs * my)) * dx)) by
        noncomm_ring, hx_mxy,
      mul_assoc mXs dx ((my ^ 2 - mXs ^ 2) * dy), ← mul_assoc dx (my ^ 2 - mXs ^ 2) dy, hx_my2,
      show my * dy * (2 * (mXs * my * dx)) = 2 * (my * ((dy * (mXs * my)) * dx)) by
        noncomm_ring, hy_mxy,
      mul_assoc my dy ((my ^ 2 - mXs ^ 2) * dy), ← mul_assoc dy (my ^ 2 - mXs ^ 2) dy, hy_my2,
      show (2 * (mXs * my * dx)) * (mXs * dx) = 2 * (mXs * my * ((dx * mXs) * dx)) by
        noncomm_ring, hdxx,
      show (2 * (mXs * my * dx)) * (my * dy) = 2 * (mXs * my * ((dx * my) * dy)) by noncomm_ring,
      hdxy,
      show (my ^ 2 - mXs ^ 2) * dy * (mXs * dx) = (my ^ 2 - mXs ^ 2) * ((dy * mXs) * dx) by
        noncomm_ring, hdyx,
      show (my ^ 2 - mXs ^ 2) * dy * (my * dy) = (my ^ 2 - mXs ^ 2) * ((dy * my) * dy) by
        noncomm_ring, hdyy]
    have h1 : 2 * (mXs * ((mXs * my * dx + my) * dx)) =
        2 * (mXs ^ 2 * my * dx ^ 2) + 2 * (mXs * my * dx) := by rw [sq, sq]; noncomm_ring
    have h2 : 2 * (my * ((mXs * my * dy + mXs) * dx)) =
        2 * (mXs * my ^ 2 * (dx * dy)) + 2 * (mXs * my * dx) := by
      calc 2 * (my * ((mXs * my * dy + mXs) * dx))
          = 2 * ((my * mXs) * my * (dy * dx)) + 2 * ((my * mXs) * dx) := by noncomm_ring
        _ = 2 * (mXs * my ^ 2 * (dx * dy)) + 2 * (mXs * my * dx) := by
            rw [← hm, ← hxy, sq]; noncomm_ring
    have h3 : 2 * (mXs * my * ((mXs * dx + 1) * dx)) =
        2 * (mXs ^ 2 * my * dx ^ 2) + 2 * (mXs * my * dx) := by
      calc 2 * (mXs * my * ((mXs * dx + 1) * dx))
          = 2 * (mXs * (my * mXs) * dx ^ 2) + 2 * (mXs * my * dx) := by rw [sq]; noncomm_ring
        _ = 2 * (mXs ^ 2 * my * dx ^ 2) + 2 * (mXs * my * dx) := by rw [← hm, sq]; noncomm_ring
    have h4 : 2 * (mXs * my * (my * dx * dy)) = 2 * (mXs * my ^ 2 * (dx * dy)) := by
      rw [sq]; noncomm_ring
    have h5 : mXs * (((my ^ 2 - mXs ^ 2) * dx - 2 * mXs) * dy) =
        mXs * (my ^ 2 - mXs ^ 2) * (dx * dy) - 2 * mXs ^ 2 * dy := by rw [sq]; noncomm_ring
    have h6 : (my ^ 2 - mXs ^ 2) * (mXs * dy * dx) =
        (my ^ 2 - mXs ^ 2) * mXs * (dx * dy) := by
      rw [mul_assoc _ dy dx, ← hxy, mul_assoc]
    have h7 : mXs * (my ^ 2 - mXs ^ 2) = (my ^ 2 - mXs ^ 2) * mXs := by
      have hm_sq : mXs * my ^ 2 = my ^ 2 * mXs := by
        rw [sq, ← mul_assoc, hm, mul_assoc, hm, ← mul_assoc]
      rw [mul_sub, sub_mul, hm_sq, show mXs * mXs ^ 2 = mXs ^ 2 * mXs by rw [sq]; noncomm_ring]
    have h8 : my * (((my ^ 2 - mXs ^ 2) * dy + 2 * my) * dy) =
        my * (my ^ 2 - mXs ^ 2) * dy ^ 2 + 2 * my ^ 2 * dy := by rw [sq, sq]; noncomm_ring
    have h9 : my * (my ^ 2 - mXs ^ 2) = (my ^ 2 - mXs ^ 2) * my := by
      rw [mul_sub, sub_mul, hm2, show my * my ^ 2 = my ^ 2 * my by rw [sq]; noncomm_ring]
    have h10 : (my ^ 2 - mXs ^ 2) * ((my * dy + 1) * dy) =
        (my ^ 2 - mXs ^ 2) * my * dy ^ 2 + (my ^ 2 - mXs ^ 2) * dy := by rw [sq]; noncomm_ring
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; noncomm_ring
  · rw [two_smul_eq]
    have hx_dy : mXs * (dx * (my * dy)) = mXs * my * (dx * dy) := by
      rw [← mul_assoc dx my dy, hdxy, mul_assoc my dx dy, ← mul_assoc mXs my (dx * dy)]
    have hy_dx : my * (dy * (mXs * dx)) = mXs * my * (dx * dy) := by
      rw [← mul_assoc dy mXs dx, hdyx, mul_assoc mXs dy dx, ← hxy, ← mul_assoc my mXs, ← hm,
        mul_assoc mXs my (dx * dy)]
    calc mXs ^ 2 * (dx ^ 2 + dy ^ 2)
        = mXs ^ 2 * dx ^ 2 + mXs ^ 2 * dy ^ 2 := by rw [mul_add]
      _ = ((mXs * dx + my * dy) ^ 2 -
            (2 * (mXs * my * dx) + (my ^ 2 - mXs ^ 2) * dy) * dy) - (mXs * dx + my * dy) := by
          rw [sq (mXs * dx + my * dy), add_mul, mul_add, mul_add, mul_assoc mXs dx (my * dy),
            hx_dy, mul_assoc my dy (mXs * dx), hy_dx,
            show (my * dy) * (my * dy) = my ^ 2 * dy ^ 2 + my * dy by
              rw [mul_assoc my dy (my * dy), ← mul_assoc dy my dy, hdyy, sq]; noncomm_ring,
            show (mXs * dx) * (mXs * dx) = mXs ^ 2 * dx ^ 2 + mXs * dx by
              rw [mul_assoc mXs dx (mXs * dx), ← mul_assoc dx mXs dx, hdxx, sq]; noncomm_ring,
            add_mul,
            show (2 * (mXs * my * dx)) * dy = 2 * (mXs * my * (dx * dy)) by noncomm_ring,
            mul_assoc (my ^ 2 - mXs ^ 2) dy dy, ← sq dy]; noncomm_ring

/-- Rewrites the explicit 2D Weyl expressions for `ham5`, `pdeKFix`, and `pdeY₂Fix` into their
$\mathfrak{sl}_2$ normal forms. -/
theorem weyl2d_rewrite_K_Y2 {dx dy mx my : R}
    (hxy : dx * dy = dy * dx) (hm : mx * my = my * mx)
    (hdxx : dx * mx = mx * dx + 1) (hdyx : dy * mx = mx * dy)
    (hdxy : dx * my = my * dx) (hdyy : dy * my = my * dy + 1)
    {c₀ c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) :
    let mXs : R := mx + (c₂ / c₁) • 1
    let mLin : R := algebraMap ℝ R c₂ + c₁ • mx
    let H : R := (c₀ ^ 2 / c₁ ^ 2) • (mLin ^ 2 * (dx ^ 2 + dy ^ 2))
    let D : R := mXs * dx + my * dy
    let D₆ : R := (2 : ℝ) • (mXs * my * dx) + (my ^ 2 - mXs ^ 2) * dy
    H = c₀ ^ 2 • (mXs ^ 2 * (dx ^ 2 + dy ^ 2)) ∧
      (c₀ / 2) • anticomm dy (my * H) +
          (c₁ / 2) • anticomm (mx * dx + my * dy) (dy ^ 2) +
          c₂ • (dx * dy ^ 2) +
          (1 / 2 : ℝ) • anticomm (((c₀ / c₁) • mLin) * H) dx =
        c₀ • (D * H) + (c₁ / 2) • anticomm D (dy ^ 2) ∧
      (c₀ / 4) • anticomm dy (my ^ 2 * H) +
          (c₁ / 4) • anticomm ((2 : ℝ) • (mx * my * dx) + (my ^ 2 - mx ^ 2) * dy) (dy ^ 2) +
          (c₂ / 2) • anticomm (my * dx - mx * dy) (dy ^ 2) +
          (1 / 2 : ℝ) • anticomm (((c₀ / c₁) • mLin) * H) (my * dx - mx * dy) +
          ((c₀ / 2) • mx ^ 2) * H * dy =
        (c₀ / 2) • (D₆ * H) + (c₁ / 4) • anticomm D₆ (dy ^ 2) +
          (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ • (H * dy) + c₁ • dy ^ 3) := by
  intro mXs mLin H D D₆
  have hmLin : mLin = c₁ • mXs := by
    simp only [mLin, mXs, smul_add, smul_smul, Algebra.algebraMap_eq_smul_one]
    rw [mul_div_cancel₀ _ hc₁, add_comm]
  have hmx : mx = mXs - (c₂ / c₁) • 1 := by simp only [mXs]; abel
  have hmXs_my : mXs * my = my * mXs := by
    simp only [mXs, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hm]
  have hdxxs : dx * mXs = mXs * dx + 1 := by
    simp only [mXs, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hdxx]; abel
  have hdyxs : dy * mXs = mXs * dy := by
    simp only [mXs, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hdyx]
  have hH_eq : H = c₀ ^ 2 • (mXs ^ 2 * (dx ^ 2 + dy ^ 2)) := by
    simp only [H, hmLin, smul_pow, smul_mul_assoc, smul_smul]
    rw [show c₀ ^ 2 / c₁ ^ 2 * c₁ ^ 2 = c₀ ^ 2 by field_simp [hc₁]]
  obtain ⟨hsl1, hsl2, hsl3, hC_eq⟩ := weyl2d_to_sl2 hxy hmXs_my hdxxs hdyxs hdxy hdyy
  obtain ⟨hCY1, _, _⟩ := sl2_casimir_comm hsl1 hsl2 hsl3 hC_eq
  set lap : R := dx ^ 2 + dy ^ 2
  set C : R := mXs ^ 2 * lap
  have hlap_dx : dx * lap = lap * dx := by
    dsimp only [lap]
    calc dx * (dx ^ 2 + dy ^ 2) = dx ^ 3 + dx * dy ^ 2 := by rw [mul_add, ← pow_succ']
      _ = dx ^ 3 + dy ^ 2 * dx := by rw [sq dy, ← mul_assoc, hxy, mul_assoc, hxy, ← mul_assoc]
      _ = (dx ^ 2 + dy ^ 2) * dx := by rw [add_mul, ← pow_succ]
  have hdx_x2 : dx * mXs ^ 2 = mXs ^ 2 * dx + 2 * mXs := by
    rw [sq, ← mul_assoc, hdxxs, add_mul, one_mul, mul_assoc, hdxxs]; noncomm_ring
  have hdy_y2 : dy * my ^ 2 = my ^ 2 * dy + 2 * my := by
    rw [sq, ← mul_assoc, hdyy, add_mul, one_mul, mul_assoc, hdyy]; noncomm_ring
  have hC_dx : C * dx = dx * C - 2 * (mXs * lap) := by
    have heq : mXs ^ 2 * (dx * lap) = (dx * mXs ^ 2 - 2 * mXs) * lap := by
      rw [hdx_x2]; noncomm_ring
    calc C * dx = mXs ^ 2 * (lap * dx) := by simp only [C, mul_assoc]
      _ = mXs ^ 2 * (dx * lap) := by rw [hlap_dx]
      _ = (dx * mXs ^ 2 - 2 * mXs) * lap := heq
      _ = dx * C - 2 * (mXs * lap) := by simp only [C, sub_mul, mul_assoc]
  have hC_x : C * mXs = mXs * C + 2 * (mXs ^ 2 * dx) := by
    have hlap_x : lap * mXs = mXs * lap + 2 * dx := by
      have hx2' : dx ^ 2 * mXs = mXs * dx ^ 2 + 2 * dx := by
        rw [sq, mul_assoc, hdxxs, mul_add, mul_one, ← mul_assoc, hdxxs]; noncomm_ring
      have hy2' : dy ^ 2 * mXs = mXs * dy ^ 2 := by
        rw [sq, mul_assoc, hdyxs, ← mul_assoc, hdyxs, mul_assoc]
      simp only [lap, add_mul, hx2', hy2', mul_add]; noncomm_ring
    simp only [C, mul_assoc, hlap_x, mul_add]
    rw [show mXs ^ 2 * (mXs * lap) = mXs * (mXs ^ 2 * lap) by rw [sq]; noncomm_ring]
    noncomm_ring
  have hC_y : C * my = my * C + 2 * (mXs ^ 2 * dy) := by
    have hlap_y : lap * my = my * lap + 2 * dy := by
      have hx2' : dx ^ 2 * my = my * dx ^ 2 := by
        rw [sq, mul_assoc, hdxy, ← mul_assoc, hdxy, mul_assoc]
      have hy2' : dy ^ 2 * my = my * dy ^ 2 + 2 * dy := by
        rw [sq, mul_assoc, hdyy, mul_add, mul_one, ← mul_assoc, hdyy]; noncomm_ring
      simp only [lap, add_mul, hx2', hy2', mul_add]; noncomm_ring
    have hm2y : mXs ^ 2 * my = my * mXs ^ 2 := by
      rw [sq, mul_assoc, hmXs_my, ← mul_assoc, hmXs_my, mul_assoc]
    simp only [C, mul_assoc, hlap_y, mul_add]
    rw [← mul_assoc (mXs ^ 2) my lap, hm2y, mul_assoc my (mXs ^ 2) lap]; noncomm_ring
  have hC_dy : C * dy = dy * C := hCY1
  have hbH : ((c₀ / c₁) • mLin) * H = c₀ ^ 3 • (mXs * C) := by
    rw [hmLin, hH_eq, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      show c₀ / c₁ * c₁ * c₀ ^ 2 = c₀ ^ 3 by field_simp [hc₁]]
  have hc0_K : (c₀ / 2) • anticomm dy (my * C) + (c₀ / 2) • anticomm (mXs * C) dx =
      c₀ • ((mXs * dx + my * dy) * C) := by
    have ht1 : anticomm dy (my * C) = 2 * (my * dy * C) + C := by
      calc anticomm dy (my * C)
          = (dy * my) * C + my * (C * dy) := by rw [anticomm_def]; noncomm_ring
        _ = (my * dy + 1) * C + my * (dy * C) := by rw [hdyy, hC_dy]
        _ = 2 * (my * dy * C) + C := by noncomm_ring
    have ht2 : anticomm (mXs * C) dx = 2 * (mXs * dx * C) - C := by
      rw [anticomm_def, mul_assoc mXs C dx, hC_dx, ← mul_assoc dx mXs C, hdxxs]
      have hxC : mXs * (mXs * lap) = C := by simp only [C, sq, mul_assoc]
      calc mXs * (dx * C - 2 * (mXs * lap)) + (mXs * dx + 1) * C
          = 2 * (mXs * dx * C) + C - 2 * (mXs * (mXs * lap)) := by noncomm_ring
        _ = 2 * (mXs * dx * C) - C := by rw [hxC]; noncomm_ring
    rw [ht1, ht2, ← smul_add, show (2 * (my * dy * C) + C) + (2 * (mXs * dx * C) - C) =
        2 * ((mXs * dx + my * dy) * C) by noncomm_ring, ← two_smul_eq, smul_smul,
      show c₀ / 2 * 2 = c₀ by ring]
  have hc1_K : (c₁ / 2) • anticomm (mx * dx + my * dy) (dy ^ 2) + c₂ • (dx * dy ^ 2) =
      (c₁ / 2) • anticomm D (dy ^ 2) := by
    have hD_sub : D = (mx * dx + my * dy) + (c₂ / c₁) • dx := by
      simp only [D, mXs, add_mul, smul_mul_assoc, one_mul]; abel
    have hdx_dy2 : anticomm dx (dy ^ 2) = 2 * (dx * dy ^ 2) := by
      rw [anticomm_def, sq, mul_assoc dy dy dx, ← hxy, ← mul_assoc dy dx dy, ← hxy]; noncomm_ring
    have hsub : anticomm D (dy ^ 2) =
        anticomm (mx * dx + my * dy) (dy ^ 2) + (c₂ / c₁) • anticomm dx (dy ^ 2) := by
      rw [hD_sub, anticomm_add_left, anticomm_smul_left]
    rw [hsub, hdx_dy2, smul_add, ← two_smul_eq, smul_smul, smul_smul,
      show c₁ / 2 * (c₂ / c₁) * 2 = c₂ by field_simp [hc₁]]
  have hK_res : (c₀ / 2) • anticomm dy (my * H) +
      (c₁ / 2) • anticomm (mx * dx + my * dy) (dy ^ 2) + c₂ • (dx * dy ^ 2) +
      (1 / 2 : ℝ) • anticomm (((c₀ / c₁) • mLin) * H) dx =
      c₀ • (D * H) + (c₁ / 2) • anticomm D (dy ^ 2) := by
    rw [hbH, hH_eq, mul_smul_comm, mul_smul_comm, anticomm_smul_right, anticomm_smul_left,
      smul_smul, smul_smul, show c₀ / 2 * c₀ ^ 2 = c₀ ^ 3 / 2 by ring,
      show (1 / 2 : ℝ) * c₀ ^ 3 = c₀ ^ 3 / 2 by ring]
    have hc0_scaled : (c₀ ^ 3 / 2) • anticomm dy (my * C) + (c₀ ^ 3 / 2) • anticomm (mXs * C) dx =
        c₀ ^ 3 • ((mXs * dx + my * dy) * C) := by
      have hsc := congrArg (c₀ ^ 2 • ·) hc0_K
      simp only [smul_add, smul_smul, show c₀ ^ 2 * (c₀ / 2) = c₀ ^ 3 / 2 by ring,
        show c₀ ^ 2 * c₀ = c₀ ^ 3 by ring] at hsc
      exact hsc
    rw [show (c₀ ^ 3 / 2) • anticomm dy (my * C) + (c₁ / 2) • anticomm (mx * dx + my * dy) (dy ^ 2)
        + c₂ • (dx * dy ^ 2) + (c₀ ^ 3 / 2) • anticomm (mXs * C) dx =
        ((c₀ ^ 3 / 2) • anticomm dy (my * C) + (c₀ ^ 3 / 2) • anticomm (mXs * C) dx) +
        ((c₁ / 2) • anticomm (mx * dx + my * dy) (dy ^ 2) + c₂ • (dx * dy ^ 2)) by abel,
      hc0_scaled, hc1_K]
    dsimp only [D]; rw [smul_smul, show c₀ * c₀ ^ 2 = c₀ ^ 3 by ring]
  have hc0_Y2_pure :
      (1 / 4 : ℝ) • anticomm dy (my ^ 2 * C) +
        (1 / 2 : ℝ) • anticomm (mXs * C) (my * dx - mXs * dy) +
        (1 / 2 : ℝ) • (mXs ^ 2 * C * dy) = (1 / 2 : ℝ) • (D₆ * C) := by
    have h1 : anticomm dy (my ^ 2 * C) = 2 * (my ^ 2 * dy * C) + 2 * (my * C) := by
      calc anticomm dy (my ^ 2 * C)
          = (dy * my ^ 2) * C + my ^ 2 * (C * dy) := by rw [anticomm_def]; noncomm_ring
        _ = (my ^ 2 * dy + 2 * my) * C + my ^ 2 * (dy * C) := by rw [hdy_y2, hC_dy]
        _ = 2 * (my ^ 2 * dy * C) + 2 * (my * C) := by noncomm_ring
    have h2 : anticomm (mXs * C) (my * dx) =
        2 * (mXs * my * dx * C) - 2 * (mXs ^ 2 * my * lap) + 2 * (mXs ^ 3 * dx * dy) + my * C := by
      have hmCydx : mXs * C * (my * dx) =
          mXs * my * dx * C - 2 * (mXs ^ 2 * my * lap) + 2 * (mXs ^ 3 * dx * dy) := by
        calc mXs * C * (my * dx)
            = mXs * (C * my) * dx := by noncomm_ring
          _ = mXs * (my * C + 2 * (mXs ^ 2 * dy)) * dx := by rw [hC_y]
          _ = mXs * my * (C * dx) + 2 * (mXs ^ 3 * (dy * dx)) := by
              rw [mul_add, add_mul, show mXs * (my * C) * dx = mXs * my * (C * dx) by noncomm_ring,
                show mXs * (2 * (mXs ^ 2 * dy)) * dx = 2 * (mXs ^ 3 * (dy * dx)) by
                  rw [pow_succ']; noncomm_ring]
          _ = mXs * my * (dx * C - 2 * (mXs * lap)) + 2 * (mXs ^ 3 * (dx * dy)) := by
              rw [hC_dx, hxy]
          _ = mXs * my * dx * C - 2 * (mXs ^ 2 * my * lap) + 2 * (mXs ^ 3 * dx * dy) := by
              rw [mul_sub, show mXs * my * (2 * (mXs * lap)) = 2 * (mXs * (my * mXs) * lap) by
                noncomm_ring, ← hmXs_my, sq]; noncomm_ring
      have hydxmC : (my * dx) * (mXs * C) = mXs * my * dx * C + my * C := by
        calc (my * dx) * (mXs * C) = my * (dx * mXs) * C := by noncomm_ring
          _ = my * (mXs * dx + 1) * C := by rw [hdxxs]
          _ = (my * mXs) * dx * C + my * C := by noncomm_ring
          _ = mXs * my * dx * C + my * C := by rw [← hmXs_my]
      rw [anticomm_def, hmCydx, hydxmC]; noncomm_ring
    have h3 : anticomm (mXs * C) (mXs * dy) = 2 * (mXs ^ 2 * dy * C) + 2 * (mXs ^ 3 * dx * dy) := by
      have hmCm : mXs * C * (mXs * dy) = mXs ^ 2 * dy * C + 2 * (mXs ^ 3 * dx * dy) := by
        calc mXs * C * (mXs * dy) = mXs * (C * mXs) * dy := by noncomm_ring
          _ = mXs * (mXs * C + 2 * (mXs ^ 2 * dx)) * dy := by rw [hC_x]
          _ = mXs ^ 2 * (C * dy) + 2 * (mXs ^ 3 * dx * dy) := by
              rw [sq, pow_succ']; noncomm_ring
          _ = mXs ^ 2 * dy * C + 2 * (mXs ^ 3 * dx * dy) := by rw [hC_dy]; noncomm_ring
      have hmxC : (mXs * dy) * (mXs * C) = mXs ^ 2 * dy * C := by
        calc (mXs * dy) * (mXs * C) = mXs * (dy * mXs) * C := by noncomm_ring
          _ = mXs ^ 2 * dy * C := by rw [hdyxs, sq]; noncomm_ring
      rw [anticomm_def, hmCm, hmxC]; noncomm_ring
    have hm2lap : mXs ^ 2 * my * lap = my * C := by
      have hm2 : mXs ^ 2 * my = my * mXs ^ 2 := by
        rw [sq, mul_assoc, hmXs_my, ← mul_assoc, hmXs_my, mul_assoc]
      rw [hm2, mul_assoc]
    have h2' : anticomm (mXs * C) (my * dx - mXs * dy) =
        2 * (mXs * my * dx * C) - my * C - 2 * (mXs ^ 2 * dy * C) := by
      rw [sub_eq_add_neg, anticomm_add_right,
        show anticomm (mXs * C) (-(mXs * dy)) = -anticomm (mXs * C) (mXs * dy) by
          rw [anticomm_def, anticomm_def]; noncomm_ring,
        h2, hm2lap, h3]
      noncomm_ring
    have h3' : mXs ^ 2 * C * dy = mXs ^ 2 * dy * C := by
      rw [mul_assoc (mXs ^ 2) C dy, hC_dy, ← mul_assoc]
    rw [h1, h2', h3']
    have h4 : (1 / 4 : ℝ) • (2 * (my ^ 2 * dy * C) + 2 * (my * C)) +
        (1 / 2 : ℝ) • (2 * (mXs * my * dx * C) - my * C - 2 * (mXs ^ 2 * dy * C)) +
        (1 / 2 : ℝ) • (mXs ^ 2 * dy * C) =
        (1 / 2 : ℝ) • ((2 * (mXs * my * dx) + (my ^ 2 - mXs ^ 2) * dy) * C) := by
      rw [show 2 * (my ^ 2 * dy * C) + 2 * (my * C) =
          (2 : ℝ) • (my ^ 2 * dy * C) + (2 : ℝ) • (my * C) by rw [two_smul_eq, two_smul_eq],
        show 2 * (mXs * my * dx * C) - my * C - 2 * (mXs ^ 2 * dy * C) =
          (2 : ℝ) • (mXs * my * dx * C) - my * C - (2 : ℝ) • (mXs ^ 2 * dy * C) by
            rw [two_smul_eq, two_smul_eq],
        show (2 * (mXs * my * dx) + (my ^ 2 - mXs ^ 2) * dy) * C =
          (2 : ℝ) • (mXs * my * dx * C) + my ^ 2 * dy * C - mXs ^ 2 * dy * C by
            rw [two_smul_eq]; noncomm_ring]
      module
    simpa only [D₆, two_smul_eq] using h4
  have hc0_Y2 : (c₀ / 4) • anticomm dy (my ^ 2 * H) +
      (1 / 2 : ℝ) • anticomm (((c₀ / c₁) • mLin) * H) (my * dx - mx * dy) +
      ((c₀ / 2) • mx ^ 2) * H * dy =
      (c₀ / 2) • (D₆ * H) + (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ • (H * dy)) := by
    let s : ℝ := c₂ / c₁
    have hmL : my * dx - mx * dy = (my * dx - mXs * dy) + s • dy := by
      simp only [hmx, s, sub_mul, smul_mul_assoc, one_mul]; abel
    have hmx2 : mx ^ 2 = mXs ^ 2 - (2 * s) • mXs + s ^ 2 • (1 : R) := by
      rw [hmx, sq mXs, sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_one, smul_smul, ← sq s]
      module
    have ha_s : anticomm (mXs * C) dy = 2 * (mXs * C * dy) := by
      calc anticomm (mXs * C) dy
          = mXs * (C * dy) + (dy * mXs) * C := by rw [anticomm_def]; noncomm_ring
        _ = mXs * (C * dy) + mXs * (dy * C) := by rw [hdyxs, mul_assoc mXs dy C]
        _ = mXs * (C * dy) + mXs * (C * dy) := by rw [← hC_dy]
        _ = 2 * (mXs * C * dy) := by noncomm_ring
    have hscaled : (c₀ ^ 3 / 4) • anticomm dy (my ^ 2 * C) +
        (c₀ ^ 3 / 2) • anticomm (mXs * C) (my * dx - mXs * dy) +
        (c₀ ^ 3 / 2) • (mXs ^ 2 * C * dy) = (c₀ ^ 3 / 2) • (D₆ * C) := by
      have hsc := congrArg (c₀ ^ 3 • ·) hc0_Y2_pure
      simp only [smul_add, smul_smul, show c₀ ^ 3 * (1 / 4 : ℝ) = c₀ ^ 3 / 4 by ring,
        show c₀ ^ 3 * (1 / 2 : ℝ) = c₀ ^ 3 / 2 by ring] at hsc
      exact hsc
    have ht1 : (c₀ / 4) • anticomm dy (my ^ 2 * H) =
        (c₀ ^ 3 / 4) • anticomm dy (my ^ 2 * C) := by
      rw [hH_eq, mul_smul_comm, anticomm_smul_right, smul_smul,
        show c₀ / 4 * c₀ ^ 2 = c₀ ^ 3 / 4 by ring]
    have ht2 : (1 / 2 : ℝ) • anticomm (((c₀ / c₁) • mLin) * H) (my * dx - mx * dy) =
        (c₀ ^ 3 / 2) • anticomm (mXs * C) (my * dx - mXs * dy) + (c₀ ^ 3 * s) • (mXs * C * dy) := by
      rw [hbH, hmL, anticomm_add_right, anticomm_smul_left, anticomm_smul_left, anticomm_smul_right,
        ha_s, ← two_smul_eq]
      simp only [smul_add, smul_smul]
      rw [show (1 / 2 : ℝ) * c₀ ^ 3 = c₀ ^ 3 / 2 by ring,
        show (1 / 2 : ℝ) * (c₀ ^ 3 * (s * 2)) = c₀ ^ 3 * s by ring]
    have ht3 : ((c₀ / 2) • mx ^ 2) * H * dy =
        (c₀ ^ 3 / 2) • (mXs ^ 2 * C * dy) - (c₀ ^ 3 * s) • (mXs * C * dy) +
          (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ • (H * dy)) := by
      rw [hH_eq, hmx2]
      simp only [add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, smul_add, smul_sub,
        smul_smul]
      rw [show c₀ ^ 2 * (c₀ / 2) = c₀ ^ 3 / 2 by ring,
        show c₀ ^ 2 * (c₀ / 2 * (2 * s)) = c₀ ^ 3 * s by ring,
        show c₀ ^ 2 * (c₀ / 2 * s ^ 2) = c₂ ^ 2 / (2 * c₁ ^ 2) * (c₀ * c₀ ^ 2) by
          dsimp only [s]; field_simp [hc₁]]
    have hrhs : (c₀ / 2) • (D₆ * H) = (c₀ ^ 3 / 2) • (D₆ * C) := by
      rw [hH_eq, mul_smul_comm, smul_smul, show c₀ / 2 * c₀ ^ 2 = c₀ ^ 3 / 2 by ring]
    rw [ht1, ht2, ht3, hrhs, ← hscaled]; abel
  have hc1_Y2 : (c₁ / 4) • anticomm ((2 : ℝ) • (mx * my * dx) + (my ^ 2 - mx ^ 2) * dy) (dy ^ 2) +
      (c₂ / 2) • anticomm (my * dx - mx * dy) (dy ^ 2) =
      (c₁ / 4) • anticomm D₆ (dy ^ 2) + (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₁ • dy ^ 3) := by
    let s : ℝ := c₂ / c₁
    have hL : (c₁ / 4) • ((2 : ℝ) • (mx * my * dx) + (my ^ 2 - mx ^ 2) * dy) +
        (c₂ / 2) • (my * dx - mx * dy) = (c₁ / 4) • (D₆ + (s ^ 2) • dy) := by
      have hsub : (2 : ℝ) • (mx * my * dx) + (my ^ 2 - mx ^ 2) * dy +
          (2 * s) • (my * dx - mx * dy) = D₆ + (s ^ 2) • dy := by
        have ht1 : mx * my * dx = mXs * my * dx - s • (my * dx) := by
          rw [hmx, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        have ht2 : (my ^ 2 - mx ^ 2) * dy =
            (my ^ 2 - mXs ^ 2) * dy + (2 * s) • (mXs * dy) - s ^ 2 • dy := by
          have hmx2 : mx ^ 2 = mXs ^ 2 - (2 * s) • mXs + s ^ 2 • (1 : R) := by
            rw [hmx, sq mXs, sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
              smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_one, smul_smul, ← sq s]
            module
          rw [hmx2]
          simp only [sub_mul, add_mul, smul_mul_assoc, one_mul]
          abel
        have ht3 : my * dx - mx * dy = my * dx - mXs * dy + s • dy := by
          rw [hmx, sub_mul, smul_mul_assoc, one_mul]; abel
        rw [ht1, ht2, ht3, show D₆ = (2 : ℝ) • (mXs * my * dx) + (my ^ 2 - mXs ^ 2) * dy by rfl]
        simp only [smul_add, smul_sub, smul_smul, show (2 * s) * s = 2 * s ^ 2 by ring]
        module
      calc
        (c₁ / 4) • ((2 : ℝ) • (mx * my * dx) + (my ^ 2 - mx ^ 2) * dy) +
            (c₂ / 2) • (my * dx - mx * dy)
          = (c₁ / 4) • ((2 : ℝ) • (mx * my * dx) + (my ^ 2 - mx ^ 2) * dy +
              (2 * s) • (my * dx - mx * dy)) := by
            simp only [smul_add, smul_smul]
            rw [show c₁ / 4 * (2 * s) = c₂ / 2 by dsimp only [s]; field_simp [hc₁]; ring]
        _ = (c₁ / 4) • (D₆ + (s ^ 2) • dy) := by rw [hsub]
    have ha_dy : anticomm dy (dy ^ 2) = 2 * dy ^ 3 := by
      rw [anticomm_def, show dy * dy ^ 2 = dy ^ 3 by noncomm_ring,
        show dy ^ 2 * dy = dy ^ 3 by noncomm_ring]; noncomm_ring
    calc _ = anticomm ((c₁ / 4) • ((2 : ℝ) • (mx * my * dx) + (my ^ 2 - mx ^ 2) * dy) +
          (c₂ / 2) • (my * dx - mx * dy)) (dy ^ 2) := by
          rw [← anticomm_smul_left, ← anticomm_smul_left, ← anticomm_add_left]
      _ = anticomm ((c₁ / 4) • (D₆ + (s ^ 2) • dy)) (dy ^ 2) := by rw [hL]
      _ = (c₁ / 4) • anticomm D₆ (dy ^ 2) + (c₁ / 4 * s ^ 2) • (2 * dy ^ 3) := by
          rw [anticomm_smul_left, anticomm_add_left, anticomm_smul_left, ha_dy, smul_add, smul_smul]
      _ = (c₁ / 4) • anticomm D₆ (dy ^ 2) + (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₁ • dy ^ 3) := by
          rw [← two_smul_eq, smul_smul, smul_smul,
            show c₁ / 4 * s ^ 2 * 2 = c₂ ^ 2 / (2 * c₁ ^ 2) * c₁ by
              dsimp only [s]; field_simp [hc₁]; ring]
  refine ⟨hH_eq, hK_res, ?_⟩
  calc _ = ((c₀ / 4) • anticomm dy (my ^ 2 * H) +
          (1 / 2 : ℝ) • anticomm (((c₀ / c₁) • mLin) * H) (my * dx - mx * dy) +
          ((c₀ / 2) • mx ^ 2) * H * dy) +
          ((c₁ / 4) • anticomm ((2 : ℝ) • (mx * my * dx) + (my ^ 2 - mx ^ 2) * dy) (dy ^ 2) +
          (c₂ / 2) • anticomm (my * dx - mx * dy) (dy ^ 2)) := by abel
    _ = ((c₀ / 2) • (D₆ * H) + (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ • (H * dy))) +
          ((c₁ / 4) • anticomm D₆ (dy ^ 2) + (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₁ • dy ^ 3)) := by
        rw [hc0_Y2, hc1_Y2]
    _ = _ := by rw [smul_add]; abel

end AbstractAlgebra

end Papers.arxiv_2302_11945.Quintic
