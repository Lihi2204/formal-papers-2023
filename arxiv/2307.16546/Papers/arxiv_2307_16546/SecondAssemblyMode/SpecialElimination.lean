module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_16546.SecondAssemblyMode.CircleCondition

/-!
# Rotated Horizontal Basis and Special-Case Elimination for the Second Assembly Mode

This module formalizes the rotated horizontal quaternion frame `rotQuat`, the unified closure
elimination (`secondClosure_elimination`), the `z`-sign discrepancy witness
(`secondModeS_erratum_counterexample`, `secondModeS_corrected_consistency`), and the unconditional
witness for `secondClosure_forces_circle_condition`
(`secondClosure_forces_circle_condition_witness`) from Section 4.2 of Johannes Siegele and Martin
Pfurner, *An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`).

## Main declarations

* `Papers.arxiv_2307_16546.equiv_fst_mul`
* `Papers.arxiv_2307_16546.secondClosure_elimination`
* `Papers.arxiv_2307_16546.secondModeS_erratum_counterexample`,
  `Papers.arxiv_2307_16546.secondModeS_corrected_consistency`,
  `Papers.arxiv_2307_16546.secondClosure_forces_circle_condition_witness`

## Formalization notes

* `4rc.tex:313,461`: `secondModeS` (`4rc.tex:461`) requires the negated `z` sign convention in
  `z1Special` and `z2Special` (`secondModeS_corrected_consistency`); combining the literal
  unnegated `z1SpecialPaper` and `z2SpecialPaper` (`4rc.tex:313`) with `P1SpecialPoly`
  (`4rc.tex:317`) and `secondModeS` (`4rc.tex:461`) violates `SecondClosureCondition`
  (`secondModeS_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2307_16546

open Quaternion TrivSqZeroExt DualNumber

private lemma dqMk_mul (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ * dqMk c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ =
      dqMk (a₀ * c₀ - a₁ * c₁ - a₂ * c₂ - a₃ * c₃) (a₀ * c₁ + a₁ * c₀ + a₂ * c₃ - a₃ * c₂)
        (a₀ * c₂ - a₁ * c₃ + a₂ * c₀ + a₃ * c₁) (a₀ * c₃ + a₁ * c₂ - a₂ * c₁ + a₃ * c₀)
        ((a₀ * d₀ - a₁ * d₁ - a₂ * d₂ - a₃ * d₃) + (b₀ * c₀ - b₁ * c₁ - b₂ * c₂ - b₃ * c₃))
        ((a₀ * d₁ + a₁ * d₀ + a₂ * d₃ - a₃ * d₂) + (b₀ * c₁ + b₁ * c₀ + b₂ * c₃ - b₃ * c₂))
        ((a₀ * d₂ - a₁ * d₃ + a₂ * d₀ + a₃ * d₁) + (b₀ * c₂ - b₁ * c₃ + b₂ * c₀ + b₃ * c₁))
        ((a₀ * d₃ + a₁ * d₂ - a₂ * d₁ + a₃ * d₀) + (b₀ * c₃ + b₁ * c₂ - b₂ * c₁ + b₃ * c₀)) := by
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp <;> ring

private lemma X_add_C_mul_X_add_C {A : Type*} [Ring A] (a₁ a₂ : A) :
    (Polynomial.X + Polynomial.C a₁) * (Polynomial.X + Polynomial.C a₂) =
      (Polynomial.X ^ 2 + 1) + Polynomial.C (a₁ * a₂ - 1) +
        Polynomial.C (a₁ + a₂) * Polynomial.X := by
  rw [add_mul, mul_add, mul_add, ← sq Polynomial.X, Polynomial.X_mul_C,
    ← Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_1, Polynomial.C_add, add_mul]
  abel


/-! ### 4. Rotated horizontal basis and elimination in the special case -/

/-- Horizontal rotation of standard quaternion coordinates `(x₀, x₁, x₂, x₃)` by a planar vector
`(u₁, u₂)`. When `u₁ ^ 2 + u₂ ^ 2 = 1`, this defines an `ℝ`-algebra automorphism of `ℍ[ℝ]`
eliminating `(q₁, q₂)` from the special-case kinematic chain. -/
def rotQuat (u₁ u₂ x₀ x₁ x₂ x₃ : ℝ) : ℍ[ℝ] :=
  ⟨x₀, u₁ * x₁ - u₂ * x₂, u₂ * x₁ + u₁ * x₂, x₃⟩

/-- Explicit definition of `rotQuat`. -/
theorem rotQuat_def (u₁ u₂ x₀ x₁ x₂ x₃ : ℝ) :
    rotQuat u₁ u₂ x₀ x₁ x₂ x₃ = ⟨x₀, u₁ * x₁ - u₂ * x₂, u₂ * x₁ + u₁ * x₂, x₃⟩ := by
  simp only [rotQuat]

theorem rotQuat_congr (u₁ u₂ : ℝ) {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (h0 : a₀ = b₀) (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) :
    rotQuat u₁ u₂ a₀ a₁ a₂ a₃ = rotQuat u₁ u₂ b₀ b₁ b₂ b₃ := by
  rw [h0, h1, h2, h3]

theorem rotQuat_add (u₁ u₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    rotQuat u₁ u₂ a₀ a₁ a₂ a₃ + rotQuat u₁ u₂ b₀ b₁ b₂ b₃ =
      rotQuat u₁ u₂ (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  apply QuaternionAlgebra.ext <;> simp [rotQuat] <;> ring

theorem rotQuat_mul {u₁ u₂ : ℝ} (hu : u₁ ^ 2 + u₂ ^ 2 = 1)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    rotQuat u₁ u₂ a₀ a₁ a₂ a₃ * rotQuat u₁ u₂ b₀ b₁ b₂ b₃ =
      rotQuat u₁ u₂
        (a₀ * b₀ - a₁ * b₁ - a₂ * b₂ - a₃ * b₃)
        (a₀ * b₁ + a₁ * b₀ + a₂ * b₃ - a₃ * b₂)
        (a₀ * b₂ - a₁ * b₃ + a₂ * b₀ + a₃ * b₁)
        (a₀ * b₃ + a₁ * b₂ - a₂ * b₁ + a₃ * b₀) := by
  apply QuaternionAlgebra.ext <;> simp [rotQuat]
  · linear_combination (-a₁ * b₁ - a₂ * b₂) * hu
  · ring
  · ring
  · linear_combination (a₁ * b₂ - a₂ * b₁) * hu

private lemma rotQuat_eq_zero_iff {u₁ u₂ : ℝ} (hu : u₁ ^ 2 + u₂ ^ 2 = 1)
    (x₀ x₁ x₂ x₃ : ℝ) :
    rotQuat u₁ u₂ x₀ x₁ x₂ x₃ = 0 ↔ x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  constructor
  · intro h
    have h0 : x₀ = 0 := by simpa [rotQuat] using congrArg QuaternionAlgebra.re h
    have h1 : u₁ * x₁ - u₂ * x₂ = 0 := by simpa [rotQuat] using congrArg QuaternionAlgebra.imI h
    have h2 : u₂ * x₁ + u₁ * x₂ = 0 := by simpa [rotQuat] using congrArg QuaternionAlgebra.imJ h
    have h3 : x₃ = 0 := by simpa [rotQuat] using congrArg QuaternionAlgebra.imK h
    have hx1 : x₁ = 0 := by linear_combination u₁ * h1 + u₂ * h2 - x₁ * hu
    have hx2 : x₂ = 0 := by linear_combination -u₂ * h1 + u₁ * h2 - x₂ * hu
    exact ⟨h0, hx1, hx2, h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    apply QuaternionAlgebra.ext <;> simp [rotQuat]

theorem special_circle_unit {b c q₁ q₂ : ℝ}
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) :
    0 < q₁ ^ 2 + q₂ ^ 2 ∧ 0 < b ^ 2 + c ^ 2 ∧
      (2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2)) ^ 2 +
        (2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2)) ^ 2 = 1 := by
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := by
    rcases hq with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
  have hS_pos : 0 < b ^ 2 + c ^ 2 := by linarith
  have hS_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt hS_pos
  refine ⟨hq_pos, hS_pos, ?_⟩
  field_simp [hS_ne]
  linear_combination (b ^ 2 + c ^ 2) * hbcq.symm

theorem equiv_fst_mul (x y : ℍ[ℝ[ε]]) :
    (Quaternion.dualNumberEquiv (x * y)).fst =
      (Quaternion.dualNumberEquiv x).fst * (Quaternion.dualNumberEquiv y).fst := by
  rw [map_mul, TrivSqZeroExt.fst_mul]

theorem equiv_snd_mul (x y : ℍ[ℝ[ε]]) :
    (Quaternion.dualNumberEquiv (x * y)).snd =
      (Quaternion.dualNumberEquiv x).fst * (Quaternion.dualNumberEquiv y).snd +
        (Quaternion.dualNumberEquiv x).snd * (Quaternion.dualNumberEquiv y).fst := by
  rw [map_mul, TrivSqZeroExt.snd_mul]
  rfl

private lemma special_factors_rotQuat {b c q₁ q₂ : ℝ} (z z₃ v₁ v₂ v₃ v₄ : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) :
    let S := b ^ 2 + c ^ 2
    let u₁ := 2 * (b * q₁ - c * q₂) / S
    let u₂ := 2 * (b * q₂ + c * q₁) / S
    (Quaternion.dualNumberEquiv (evalPoly (P1SpecialPoly b c q₁ q₂ z z₃) v₁)).fst =
        rotQuat u₁ u₂ v₁ (-1) 0 0 ∧
      (Quaternion.dualNumberEquiv (evalPoly (P1SpecialPoly b c q₁ q₂ z z₃) v₁)).snd =
        rotQuat u₁ u₂ 0 0 ((S * z - 2 * c) / 2) (z₃ - b) ∧
      (Quaternion.dualNumberEquiv
        (evalPoly (P2SpecialPoly b c q₁ q₂
          (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃) v₂)).fst =
        rotQuat u₁ u₂ v₂ 1 0 0 ∧
      (Quaternion.dualNumberEquiv
        (evalPoly (P2SpecialPoly b c q₁ q₂
          (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃) v₂)).snd =
        rotQuat u₁ u₂ 0 0 (-(S * z) / 2) (-z₃) ∧
      (Quaternion.dualNumberEquiv (evalPoly (P3Poly b c q₁ q₂) v₃)).fst =
        rotQuat u₁ u₂ v₃ 0 0 1 ∧
      (Quaternion.dualNumberEquiv (evalPoly (P3Poly b c q₁ q₂) v₃)).snd =
        rotQuat u₁ u₂ 0 b 0 0 ∧
      (Quaternion.dualNumberEquiv (evalPoly (P4Poly q₁ q₂) v₄)).fst =
        rotQuat u₁ u₂ v₄ 0 0 (-1) ∧
      (Quaternion.dualNumberEquiv (evalPoly (P4Poly q₁ q₂) v₄)).snd =
        rotQuat u₁ u₂ 0 (-b / 2) (c / 2) 0 := by
  rcases special_circle_unit hq hbcq with ⟨_, hS_pos, _⟩
  have hS_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt hS_pos
  have hy1 : y1Coeff b c q₁ q₂ = 2 * b * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2) := by
    rw [y1Coeff_def]
    have hnum : b ^ 2 * q₁ - 2 * b * c * q₂ - c ^ 2 * q₁ + 4 * q₁ ^ 3 + 4 * q₁ * q₂ ^ 2 =
        b ^ 2 * q₁ - 2 * b * c * q₂ - c ^ 2 * q₁ + 4 * (q₁ ^ 2 + q₂ ^ 2) * q₁ := by ring
    rw [hnum, ← hbcq]
    field_simp [hS_ne]
    ring
  have hy2 : y2Coeff b c q₁ q₂ = 2 * b * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2) := by
    rw [y2Coeff_def]
    have hnum : b ^ 2 * q₂ + 2 * b * c * q₁ - c ^ 2 * q₂ + 4 * q₁ ^ 2 * q₂ + 4 * q₂ ^ 3 =
        b ^ 2 * q₂ + 2 * b * c * q₁ - c ^ 2 * q₂ + 4 * (q₁ ^ 2 + q₂ ^ 2) * q₂ := by ring
    rw [hnum, ← hbcq]
    field_simp [hS_ne]
    ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalPoly_P1SpecialPoly, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp [rotQuat]
  · rw [evalPoly_P1SpecialPoly, snd_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp [rotQuat] <;> field_simp [hS_ne]
  · rw [evalPoly_P2SpecialPoly, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp [rotQuat]
  · rw [evalPoly_P2SpecialPoly, snd_dualNumberEquiv_dqMk, z1Special_def, z2Special_def]
    apply QuaternionAlgebra.ext <;> simp [rotQuat] <;> field_simp [hS_ne]; ring
  · rw [evalPoly_P3Poly, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp [rotQuat]
  · rw [evalPoly_P3Poly, snd_dualNumberEquiv_dqMk, hy1, hy2]
    apply QuaternionAlgebra.ext <;> simp [rotQuat] <;> ring
  · rw [evalPoly_P4Poly, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp [rotQuat]
  · rw [evalPoly_P4Poly, snd_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp [rotQuat] <;> field_simp [hS_ne] <;> ring

/-- Scalar polynomial governing the remaining `ε`-real dual equation after substituting
`v₂ = -1 / v₁`, `τ = secondModeTau v₃ v₄`, and `s = secondModeS b c z v₁`. -/
noncomputable def specialDualRePoly (b c z₃ v₁ v₃ v₄ : ℝ) : ℝ :=
  (b / 2) * v₁ ^ 2 * v₃ ^ 2 - b * v₁ ^ 2 * v₃ * v₄ + b * v₁ ^ 2 * v₄ ^ 2 + (b / 2) * v₁ ^ 2 +
    b * v₃ ^ 2 * v₄ ^ 2 + (3 * b / 2) * v₃ ^ 2 - b * v₃ * v₄ + 2 * b * v₄ ^ 2 + 3 * b / 2 +
    (c / 2) * v₁ ^ 2 * v₃ ^ 2 * v₄ + c * v₁ ^ 2 * v₃ - (c / 2) * v₁ ^ 2 * v₄ +
    c * v₁ * (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) + (c / 2) * v₃ ^ 2 * v₄ + c * v₃ - (c / 2) * v₄ -
    z₃ * (v₁ ^ 2 + 1) * (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1)

/-- Explicit definition of `specialDualRePoly`. -/
theorem specialDualRePoly_def (b c z₃ v₁ v₃ v₄ : ℝ) :
    specialDualRePoly b c z₃ v₁ v₃ v₄ =
      (b / 2) * v₁ ^ 2 * v₃ ^ 2 - b * v₁ ^ 2 * v₃ * v₄ + b * v₁ ^ 2 * v₄ ^ 2 +
        (b / 2) * v₁ ^ 2 + b * v₃ ^ 2 * v₄ ^ 2 + (3 * b / 2) * v₃ ^ 2 - b * v₃ * v₄ +
        2 * b * v₄ ^ 2 + 3 * b / 2 + (c / 2) * v₁ ^ 2 * v₃ ^ 2 * v₄ + c * v₁ ^ 2 * v₃ -
        (c / 2) * v₁ ^ 2 * v₄ + c * v₁ * (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) +
        (c / 2) * v₃ ^ 2 * v₄ + c * v₃ - (c / 2) * v₄ -
        z₃ * (v₁ ^ 2 + 1) * (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) := by
  simp only [specialDualRePoly]

theorem coupler_special_sub_rotQuat {b c q₁ q₂ : ℝ} (z z₃ v₁ v₃ v₄ : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) (hv₁ : v₁ ≠ 0) :
    let S := b ^ 2 + c ^ 2
    let u₁ := 2 * (b * q₁ - c * q₂) / S
    let u₂ := 2 * (b * q₂ + c * q₁) / S
    let A := (v₁ ^ 2 + 1) / v₁
    let d₂ := (-S * z * (v₁ ^ 2 + 1) - 2 * b * v₁ + 2 * c) / (2 * v₁)
    let d₃ := (-z₃ * (v₁ ^ 2 + 1) + c * v₁ + b) / v₁
    let D := v₃ * v₄ + 1
    let N := v₃ - v₄
    let e₁ := (2 * b * v₄ - b * v₃ - c) / 2
    let e₂ := (c * v₃ + b) / 2
    let H := couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
      (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
      (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ (-1 / v₁) v₃ v₄
    (Quaternion.dualNumberEquiv H).fst = rotQuat u₁ u₂ 0 (A * D) (A * N) 0 ∧
      (Quaternion.dualNumberEquiv H).snd =
        rotQuat u₁ u₂ (-A * e₁ + d₃ * N) (-d₂ * N) (d₂ * D) (A * e₂ + d₃ * D) := by
  rcases special_circle_unit hq hbcq with ⟨_, _, hu⟩
  rcases special_factors_rotQuat z z₃ v₁ (-1 / v₁) v₃ v₄ hq hbcq with
    ⟨hP1f, hP1s, hP2f, hP2s, hP3f, hP3s, hP4f, hP4s⟩
  dsimp only
  set S := b ^ 2 + c ^ 2
  set u₁ := 2 * (b * q₁ - c * q₂) / S
  set u₂ := 2 * (b * q₂ + c * q₁) / S
  set P12 := evalPoly (P1SpecialPoly b c q₁ q₂ z z₃) v₁ *
    evalPoly (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
      (-1 / v₁)
  set P34 := evalPoly (P3Poly b c q₁ q₂) v₃ * evalPoly (P4Poly q₁ q₂) v₄
  have h12f : (Quaternion.dualNumberEquiv P12).fst =
      rotQuat u₁ u₂ 0 ((v₁ ^ 2 + 1) / v₁) 0 0 := by
    simp only [P12, equiv_fst_mul, hP1f, hP2f, rotQuat_mul hu]
    apply rotQuat_congr <;> field_simp [hv₁] <;> ring
  have h12s : (Quaternion.dualNumberEquiv P12).snd =
      rotQuat u₁ u₂ 0 0
        ((-S * z * (v₁ ^ 2 + 1) - 2 * b * v₁ + 2 * c) / (2 * v₁))
        ((-z₃ * (v₁ ^ 2 + 1) + c * v₁ + b) / v₁) := by
    simp only [P12, equiv_snd_mul, hP1f, hP1s, hP2f, hP2s, rotQuat_mul hu, rotQuat_add]
    apply rotQuat_congr <;> field_simp [hv₁] <;> ring
  have h34f : (Quaternion.dualNumberEquiv P34).fst =
      rotQuat u₁ u₂ (v₃ * v₄ + 1) 0 0 (v₄ - v₃) := by
    simp only [P34, equiv_fst_mul, hP3f, hP4f, rotQuat_mul hu]
    apply rotQuat_congr <;> ring
  have h34s : (Quaternion.dualNumberEquiv P34).snd =
      rotQuat u₁ u₂ 0 ((2 * b * v₄ - b * v₃ - c) / 2) ((c * v₃ + b) / 2) 0 := by
    simp only [P34, equiv_snd_mul, hP3f, hP3s, hP4f, hP4s, rotQuat_mul hu, rotQuat_add]
    apply rotQuat_congr <;> ring
  have hmul_assoc : couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
      (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
      (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ (-1 / v₁) v₃ v₄ = P12 * P34 := by
    rw [couplerEval_def, mul_assoc]
  rw [hmul_assoc]
  constructor
  · rw [equiv_fst_mul, h12f, h34f, rotQuat_mul hu]
    apply rotQuat_congr <;> ring
  · rw [equiv_snd_mul, h12f, h12s, h34f, h34s, rotQuat_mul hu, rotQuat_mul hu, rotQuat_add]
    apply rotQuat_congr <;> ring

theorem special_chain_iff_core {b c q₁ q₂ : ℝ} (z z₃ v₁ v₂ v₃ v₄ τ s : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)) :
    SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s) ↔
      v₁ ≠ 0 ∧ v₂ = -1 / v₁ ∧ v₃ * v₄ + 1 ≠ 0 ∧ τ = secondModeTau v₃ v₄ ∧
        s = secondModeS b c z v₁ ∧
        (b * v₄ - c) * (v₃ ^ 2 - 2 * v₃ * v₄ - 1) = 0 ∧
        specialDualRePoly b c z₃ v₁ v₃ v₄ = 0 := by
  rcases special_circle_unit hq hbcq with ⟨_, hS_pos, hu⟩
  have hS_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt hS_pos
  rcases special_factors_rotQuat z z₃ v₁ v₂ v₃ v₄ hq hbcq with
    ⟨hP1f, _, hP2f, _, hP3f, _, hP4f, _⟩
  set S := b ^ 2 + c ^ 2
  set u₁ := 2 * (b * q₁ - c * q₂) / S
  set u₂ := 2 * (b * q₂ + c * q₁) / S
  have hCJf : ∀ τ' s', (Quaternion.dualNumberEquiv (cJointElem τ' s')).fst =
      rotQuat u₁ u₂ τ' 0 0 (-1) := by
    intro τ' s'
    rw [cJointElem_eq_dqMk, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp [rotQuat]
  have hCJs : ∀ τ' s', (Quaternion.dualNumberEquiv (cJointElem τ' s')).snd =
      rotQuat u₁ u₂ (-s') 0 0 (-τ' * s') := by
    intro τ' s'
    rw [cJointElem_eq_dqMk, snd_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp [rotQuat]
  set C := chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
    (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
    (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s
  have hCf : (Quaternion.dualNumberEquiv C).fst =
      rotQuat u₁ u₂
        ((v₁ * v₂ + 1) * (τ * (v₃ * v₄ + 1) - (v₃ - v₄)))
        ((v₁ - v₂) * (τ * (v₃ * v₄ + 1) - (v₃ - v₄)))
        (-(v₁ - v₂) * (-(v₃ * v₄ + 1) - τ * (v₃ - v₄)))
        ((v₁ * v₂ + 1) * (-(v₃ * v₄ + 1) - τ * (v₃ - v₄))) := by
    simp only [C, chainEval_def, couplerEval_def, equiv_fst_mul,
      hP1f, hP2f, hP3f, hP4f, hCJf, rotQuat_mul hu]
    apply rotQuat_congr <;> ring
  have hCs_sub : ∀ (hv₁ : v₁ ≠ 0) (hv₂ : v₂ = -1 / v₁)
      (hv₃₄ : v₃ * v₄ + 1 ≠ 0) (hτ : τ = secondModeTau v₃ v₄),
      (Quaternion.dualNumberEquiv C).snd =
        rotQuat u₁ u₂
          (specialDualRePoly b c z₃ v₁ v₃ v₄ / (v₁ * (v₃ * v₄ + 1)))
          (((v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) *
            (S * z * (v₁ ^ 2 + 1) / 2 + b * v₁ - c - s * (v₁ ^ 2 + 1))) /
            (v₁ * (v₃ * v₄ + 1)))
          0
          ((-(v₁ ^ 2 + 1) * ((b * v₄ - c) * (v₃ ^ 2 - 2 * v₃ * v₄ - 1))) /
            (2 * v₁ * (v₃ * v₄ + 1))) := by
    intro hv₁ hv₂ hv₃₄ hτ
    rcases coupler_special_sub_rotQuat z z₃ v₁ v₃ v₄ hq hbcq hv₁ with ⟨hHf, hHs⟩
    have hC_eq : C = couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ (-1 / v₁) v₃ v₄ *
        cJointElem (secondModeTau v₃ v₄) s := by
      simp only [C, chainEval_def, hv₂, hτ]
    rw [hC_eq, equiv_snd_mul, hHf, hHs, hCJf, hCJs, secondModeTau_def,
      rotQuat_mul hu, rotQuat_mul hu, rotQuat_add]
    apply rotQuat_congr
    · simp only [specialDualRePoly]; field_simp [hv₁, hv₃₄]; ring
    · field_simp [hv₁, hv₃₄]; ring
    · field_simp [hv₁, hv₃₄]; ring
    · field_simp [hv₁, hv₃₄]; ring
  constructor
  · intro hC
    have hCf_chk := hCf
    rw [secondClosureCondition_iff, hCf_chk] at hC
    rcases hC with ⟨hpre, hplin, hpk, hdre, hdi, hdj, hdk⟩
    simp only [rotQuat] at hpre hplin hpk
    set R₀ := τ * (v₃ * v₄ + 1) - (v₃ - v₄)
    set Rk := -(v₃ * v₄ + 1) - τ * (v₃ - v₄)
    have hR_pos : 0 < R₀ ^ 2 + Rk ^ 2 := by
      have : R₀ ^ 2 + Rk ^ 2 = (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) * (τ ^ 2 + 1) := by
        simp only [R₀, Rk]; ring
      rw [this]; positivity
    have hA0 : v₁ * v₂ + 1 = 0 := by
      have hcomb : (v₁ * v₂ + 1) * (R₀ ^ 2 + Rk ^ 2) = 0 := by
        linear_combination R₀ * hpre + Rk * hpk
      exact (mul_eq_zero.mp hcomb).resolve_right (ne_of_gt hR_pos)
    have hv₁ : v₁ ≠ 0 := by
      intro hv0; rw [hv0, zero_mul, zero_add] at hA0; exact one_ne_zero hA0
    have hv₂ : v₂ = -1 / v₁ := by field_simp [hv₁]; linarith
    have hv_diff : v₁ - v₂ ≠ 0 := by
      intro hsub; have : v₂ = v₁ := by linarith
      rw [this] at hA0; nlinarith
    have hR0 : R₀ = 0 := by
      have hlin_simp : (S / 2) * (v₁ - v₂) * R₀ = 0 := by
        have hu1_def : b * q₁ - c * q₂ = (S / 2) * u₁ := by
          simp only [u₁]; field_simp [hS_ne]
        have hu2_def : b * q₂ + c * q₁ = (S / 2) * u₂ := by
          simp only [u₂]; field_simp [hS_ne]
        rw [hu1_def, hu2_def] at hplin
        linear_combination hplin - (S / 2) * (v₁ - v₂) * R₀ * hu
      have hS2 : S / 2 ≠ 0 := by positivity
      exact ((mul_eq_zero.mp hlin_simp).resolve_left (mul_ne_zero hS2 hv_diff))
    have hv₃₄ : v₃ * v₄ + 1 ≠ 0 := by
      intro h0
      have hv34_eq : v₃ - v₄ = 0 := by
        simp only [R₀, h0, mul_zero, zero_sub, neg_eq_zero] at hR0; exact hR0
      have hpos34 : 0 < (v₃ * v₄ + 1) ^ 2 + (v₃ - v₄) ^ 2 := by
        have : (v₃ * v₄ + 1) ^ 2 + (v₃ - v₄) ^ 2 = (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) := by ring
        rw [this]; positivity
      rw [h0, hv34_eq] at hpos34
      norm_num at hpos34
    have hτ : τ = secondModeTau v₃ v₄ := by
      rw [secondModeTau_def]
      field_simp [hv₃₄]
      linarith [show τ * (v₃ * v₄ + 1) - (v₃ - v₄) = 0 from hR0]
    have hd_zero : (Quaternion.dualNumberEquiv C).snd = 0 := by
      apply QuaternionAlgebra.ext <;> simp [hdre, hdi, hdj, hdk]
    rw [hCs_sub hv₁ hv₂ hv₃₄ hτ, rotQuat_eq_zero_iff hu] at hd_zero
    rcases hd_zero with ⟨hd0, hd1, _, hd3⟩
    have hden_ne : v₁ * (v₃ * v₄ + 1) ≠ 0 := mul_ne_zero hv₁ hv₃₄
    have hden2_ne : 2 * v₁ * (v₃ * v₄ + 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hv₁) hv₃₄
    rw [div_eq_zero_iff] at hd0 hd1 hd3
    have hd0' := hd0.resolve_right hden_ne
    have hd1' := hd1.resolve_right hden_ne
    have hd3' := hd3.resolve_right hden2_ne
    have hv34_pos : (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) ≠ 0 := by positivity
    have hs_lin := (mul_eq_zero.mp hd1').resolve_left hv34_pos
    have hs_eq : s = secondModeS b c z v₁ := by
      rw [secondModeS_def]
      have hv12_ne : 2 * (v₁ ^ 2 + 1) ≠ 0 := by positivity
      field_simp [hv12_ne]
      linarith
    have hv12_neg_ne : -(v₁ ^ 2 + 1) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have heq2 : (b * v₄ - c) * (v₃ ^ 2 - 2 * v₃ * v₄ - 1) = 0 :=
      (mul_eq_zero.mp hd3').resolve_left hv12_neg_ne
    exact ⟨hv₁, hv₂, hv₃₄, hτ, hs_eq, heq2, hd0'⟩
  · rintro ⟨hv₁, hv₂, hv₃₄, hτ, hs_eq, heq2, hd0⟩
    rw [secondClosureCondition_iff, hCf, hCs_sub hv₁ hv₂ hv₃₄ hτ]
    have hA0 : v₁ * v₂ + 1 = 0 := by rw [hv₂]; field_simp [hv₁]; ring
    have hR0 : τ * (v₃ * v₄ + 1) - (v₃ - v₄) = 0 := by
      rw [hτ, secondModeTau_def]; field_simp [hv₃₄]; ring
    have hs_lin : S * z * (v₁ ^ 2 + 1) / 2 + b * v₁ - c - s * (v₁ ^ 2 + 1) = 0 := by
      rw [hs_eq, secondModeS_def]
      have hv12_ne : 2 * (v₁ ^ 2 + 1) ≠ 0 := by positivity
      field_simp [hv12_ne]
      ring
    have hu_orth : (b * q₁ - c * q₂) * (-u₂) + (b * q₂ + c * q₁) * u₁ = 0 := by
      simp only [u₁, u₂]; field_simp [hS_ne]; ring
    simp [hA0, hR0, hd0, hs_lin, heq2, rotQuat]
    linear_combination (-(v₁ - v₂) * (-(v₃ * v₄ + 1) - τ * (v₃ - v₄))) * hu_orth

/-- Elimination theorem in the second assembly mode: when `(q₁, q₂) ≠ (0, 0)` and
`b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2)`, any solution to `SecondClosureCondition` satisfies
`v₁ ≠ 0`, `v₂ = -1 / v₁`, `v₃ * v₄ + 1 ≠ 0`, `τ = secondModeTau v₃ v₄`,
`s = secondModeS b c z v₁`, and `(b * v₄ - c) * (v₃ ^ 2 - 2 * v₃ * v₄ - 1) = 0`. -/
theorem secondClosure_elimination (b c q₁ q₂ z z₃ v₁ v₂ v₃ v₄ τ s : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hC : SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ ≠ 0 ∧ v₂ = -1 / v₁ ∧ v₃ * v₄ + 1 ≠ 0 ∧ τ = secondModeTau v₃ v₄ ∧
      s = secondModeS b c z v₁ ∧ (b * v₄ - c) * (v₃ ^ 2 - 2 * v₃ * v₄ - 1) = 0 := by
  rcases (special_chain_iff_core z z₃ v₁ v₂ v₃ v₄ τ s hq hbcq).mp hC with
    ⟨hv₁, hv₂, hv₃₄, hτ, hs, heq2, _⟩
  exact ⟨hv₁, hv₂, hv₃₄, hτ, hs, heq2⟩

/-- Explicit counterexample showing that combining the literal unnegated formulas
`z1SpecialPaper` and `z2SpecialPaper` with `P1SpecialPoly` and `secondModeS` fails
`SecondClosureCondition` at `(b, c, q₁, q₂, z, z₃) = (3, 4, 3/2, 2, 5, 1)` and
`(v₁, v₂, v₃, v₄) = (-1, 1, 2, 4/3)`. -/
theorem secondModeS_erratum_counterexample :
    let b : ℝ := 3
    let c : ℝ := 4
    let q₁ : ℝ := 3 / 2
    let q₂ : ℝ := 2
    let z : ℝ := 5
    let z₃ : ℝ := 1
    let v₁ : ℝ := -1
    let v₂ : ℝ := 1
    let v₃ : ℝ := 2
    let v₄ : ℝ := 4 / 3
    ¬ SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂
          (z1SpecialPaper b c q₁ q₂ z) (z2SpecialPaper b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
        v₁ v₂ v₃ v₄ (secondModeTau v₃ v₄) (secondModeS b c z v₁)) := by
  dsimp only
  rw [secondClosureCondition_iff]
  rintro ⟨_, _, _, hdre, _⟩
  simp only [chainEval_def, couplerEval_def, equiv_fst_mul, equiv_snd_mul,
    evalPoly_P1SpecialPoly, evalPoly_P2SpecialPoly, evalPoly_P3Poly,
    evalPoly_P4Poly, cJointElem_eq_dqMk, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk,
    z1SpecialPaper_def, z2SpecialPaper_def, y1Coeff_def, y2Coeff_def, secondModeTau_def,
    secondModeS_def] at hdre
  norm_num at hdre

/-- At the exact same parameter tuple `(b, c, q₁, q₂, z, z₃) = (3, 4, 3/2, 2, 5, 1)` and
`(v₁, v₂, v₃, v₄) = (-1, 1, 2, 4/3)`, the sign-consistent formulas `z1Special` and `z2Special`
satisfy `SecondClosureCondition` with `secondModeS`. -/
theorem secondModeS_corrected_consistency :
    let b : ℝ := 3
    let c : ℝ := 4
    let q₁ : ℝ := 3 / 2
    let q₂ : ℝ := 2
    let z : ℝ := 5
    let z₃ : ℝ := 1
    let v₁ : ℝ := -1
    let v₂ : ℝ := 1
    let v₃ : ℝ := 2
    let v₄ : ℝ := 4 / 3
    SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂
          (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
        v₁ v₂ v₃ v₄ (secondModeTau v₃ v₄) (secondModeS b c z v₁)) := by
  dsimp only
  rw [special_chain_iff_core 5 1 (-1) 1 2 (4 / 3) (secondModeTau 2 (4 / 3))
    (secondModeS 3 4 5 (-1)) (Or.inl (by norm_num)) (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, rfl, by norm_num, ?_⟩
  simp only [specialDualRePoly]
  norm_num

/-- Unconditional non-vacuity witness for `secondClosure_forces_circle_condition` using
`P1SpecialPoly 3 4 (3 / 2) 2 5 1` and
`P2SpecialPoly 3 4 (3 / 2) 2 (z1Special 3 4 (3 / 2) 2 5) (z2Special 3 4 (3 / 2) 2 5) 1` at
`(v₁, v₂, v₃, v₄) = (-1, 1, 2, 4 / 3)`, with every denominator strictly nonzero. -/
theorem secondClosure_forces_circle_condition_witness :
    let P₁ := P1SpecialPoly 3 4 (3 / 2) 2 5 1
    let P₂ := P2SpecialPoly 3 4 (3 / 2) 2
      (z1Special 3 4 (3 / 2) 2 5) (z2Special 3 4 (3 / 2) 2 5) 1
    ((3 / 2 : ℝ) ≠ 0 ∨ (2 : ℝ) ≠ 0) ∧
      P₁ * P₂ = TPoly 3 4 (3 / 2) 2 ∧
      primalPoly P₂ = Polynomial.X + Polynomial.C
        ⟨0,
          4 * (3 * (3 / 2) - 4 * 2) / (3 ^ 2 + 4 ^ 2 + 4 * (3 / 2) ^ 2 + 4 * 2 ^ 2),
          4 * (3 * 2 + 4 * (3 / 2)) / (3 ^ 2 + 4 ^ 2 + 4 * (3 / 2) ^ 2 + 4 * 2 ^ 2),
          -(3 ^ 2 + 4 ^ 2 - 4 * (3 / 2) ^ 2 - 4 * 2 ^ 2) /
            (3 ^ 2 + 4 ^ 2 + 4 * (3 / 2) ^ 2 + 4 * 2 ^ 2)⟩ ∧
      SecondClosureCondition 3 4 (3 / 2) 2
        (chainEval P₁ P₂ (P3Poly 3 4 (3 / 2) 2) (P4Poly (3 / 2) 2)
          (-1) 1 2 (4 / 3) (secondModeTau 2 (4 / 3)) (secondModeS 3 4 5 (-1))) := by
  dsimp only
  refine ⟨Or.inl (by norm_num), ?_, ?_, secondModeS_corrected_consistency⟩
  · rw [P1SpecialPoly_def, P2SpecialPoly_def, TPoly_def, z1Special_def, z2Special_def,
      y1Coeff_def, y2Coeff_def, X_add_C_mul_X_add_C (A := ℍ[ℝ[ε]])]
    refine congrArg₂ (fun a b : ℍ[ℝ[ε]] ↦
        (Polynomial.X ^ 2 + 1) + Polynomial.C a + Polynomial.C b * Polynomial.X) ?_ ?_
    · rw [dqMk_mul, ← map_one (algebraMap ℝ ℍ[ℝ[ε]]), algebraMap_real_eq_dqMk]
      apply dq_ext
      · rw [map_sub, TrivSqZeroExt.fst_sub, fst_dualNumberEquiv_dqMk, fst_dualNumberEquiv_dqMk]
        apply QuaternionAlgebra.ext <;>
          simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
            QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub] <;> norm_num
      · rw [map_sub, TrivSqZeroExt.snd_sub, snd_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
        apply QuaternionAlgebra.ext <;>
          simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
            QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub] <;> norm_num
    · apply dq_ext
      · rw [map_add, TrivSqZeroExt.fst_add, fst_dualNumberEquiv_dqMk, fst_dualNumberEquiv_dqMk,
          fst_dualNumberEquiv_dqMk]
        apply QuaternionAlgebra.ext <;>
          simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add] <;> norm_num
      · rw [map_add, TrivSqZeroExt.snd_add, snd_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk,
          snd_dualNumberEquiv_dqMk]
        apply QuaternionAlgebra.ext <;>
          simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add] <;> norm_num
  · rw [P2SpecialPoly_def, primalPoly_add, primalPoly_X, primalPoly_C, fst_dualNumberEquiv_dqMk]
    refine congrArg (fun q : ℍ[ℝ] ↦ Polynomial.X + Polynomial.C q) ?_
    apply QuaternionAlgebra.ext <;> norm_num

end Papers.arxiv_2307_16546
