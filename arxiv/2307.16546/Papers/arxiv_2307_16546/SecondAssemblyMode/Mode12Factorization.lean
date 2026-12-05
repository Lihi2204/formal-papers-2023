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


public import Papers.arxiv_2307_16546.SecondAssemblyMode.SpecialElimination

/-!
# Second Assembly Mode: Coupler Factorization for Operation Modes 1 and 2

This module formalizes the explicit coupler factorization and primal norm positivity for operation
modes 1 and 2 (`v₄ = c / b`) in Section 4.2 of Johannes Siegele and Martin Pfurner, *An
Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`).

## Main declarations

* `Papers.arxiv_2307_16546.couplerEval_mode12_factorization`,
  `Papers.arxiv_2307_16546.normSq_couplerEval_mode12_pos`
-/

public section

namespace Papers.arxiv_2307_16546

open Quaternion TrivSqZeroExt DualNumber

/-- Explicit factorization of the open 4R coupler `couplerEval` in operation modes 1 and 2 into
a constant dual quaternion displacement composed with the canonical vertical-axis rotation
`t + k`. -/
theorem couplerEval_mode12_factorization (b c q₁ q₂ z z₃ v₁ t : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hb : b ≠ 0)
    (hv₁ : v₁ ≠ 0)
    (hquad : (b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0) :
    let S := b ^ 2 + c ^ 2
    let u₁ := 2 * (b * q₁ - c * q₂) / S
    let u₂ := 2 * (b * q₂ + c * q₁) / S
    let sc := (v₁ ^ 2 + 1) / (b * v₁)
    couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
      (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
      (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ (-1 / v₁) t (c / b) =
      dqMk 0 (-sc * u₂) (sc * u₁) 0 0 0 0 0 *
        dqMk 1 0 0 0 0 0 0 (secondModeS b c z v₁) *
        dqMk b 0 0 c 0 0 0 0 *
        dqMk t 0 0 1 0 0 0 0 := by
  dsimp only
  rcases special_circle_unit hq hbcq with ⟨_, _, hu⟩
  rcases coupler_special_sub_rotQuat z z₃ v₁ t (c / b) hq hbcq hv₁ with ⟨hHf, hHs⟩
  set S := b ^ 2 + c ^ 2
  set u₁ := 2 * (b * q₁ - c * q₂) / S
  set u₂ := 2 * (b * q₂ + c * q₁) / S
  set sc := (v₁ ^ 2 + 1) / (b * v₁)
  set s₀ := secondModeS b c z v₁
  set R := dqMk 0 (-sc * u₂) (sc * u₁) 0 0 0 0 0 * dqMk 1 0 0 0 0 0 0 s₀ *
    dqMk b 0 0 c 0 0 0 0 * dqMk t 0 0 1 0 0 0 0
  have hRf : (Quaternion.dualNumberEquiv R).fst =
      rotQuat u₁ u₂ 0 (sc * (b + c * t)) (sc * (b * t - c)) 0 := by
    have hWf : (Quaternion.dualNumberEquiv (dqMk 0 (-sc * u₂) (sc * u₁) 0 0 0 0 0)).fst =
        rotQuat u₁ u₂ 0 0 sc 0 := by
      rw [fst_dualNumberEquiv_dqMk]
      apply QuaternionAlgebra.ext <;> simp only [rotQuat_def] <;> ring
    have hEf : (Quaternion.dualNumberEquiv (dqMk 1 0 0 0 0 0 0 s₀)).fst =
        rotQuat u₁ u₂ 1 0 0 0 := by
      rw [fst_dualNumberEquiv_dqMk]
      apply QuaternionAlgebra.ext <;> simp only [rotQuat_def, mul_zero, sub_zero, add_zero]
    have hBf : (Quaternion.dualNumberEquiv (dqMk b 0 0 c 0 0 0 0)).fst =
        rotQuat u₁ u₂ b 0 0 c := by
      rw [fst_dualNumberEquiv_dqMk]
      apply QuaternionAlgebra.ext <;> simp only [rotQuat_def, mul_zero, sub_zero, add_zero]
    have hTf : (Quaternion.dualNumberEquiv (dqMk t 0 0 1 0 0 0 0)).fst =
        rotQuat u₁ u₂ t 0 0 1 := by
      rw [fst_dualNumberEquiv_dqMk]
      apply QuaternionAlgebra.ext <;> simp only [rotQuat_def, mul_zero, sub_zero, add_zero]
    simp only [R, equiv_fst_mul, hWf, hEf, hBf, hTf, rotQuat_mul hu]
    apply rotQuat_congr <;> ring
  have hRs : (Quaternion.dualNumberEquiv R).snd =
      rotQuat u₁ u₂ 0 (sc * s₀ * (b * t - c)) (-sc * s₀ * (b + c * t)) 0 := by
    have hR_eq : R = (dqMk 0 (-sc * u₂) (sc * u₁) 0 0 0 0 0 * dqMk 1 0 0 0 0 0 0 s₀) *
        (dqMk b 0 0 c 0 0 0 0 * dqMk t 0 0 1 0 0 0 0) := by simp only [R, mul_assoc]
    have hL_f : (Quaternion.dualNumberEquiv
        (dqMk 0 (-sc * u₂) (sc * u₁) 0 0 0 0 0 * dqMk 1 0 0 0 0 0 0 s₀)).fst =
        rotQuat u₁ u₂ 0 0 sc 0 := by
      rw [equiv_fst_mul, fst_dualNumberEquiv_dqMk, fst_dualNumberEquiv_dqMk]
      apply QuaternionAlgebra.ext <;> simp only [rotQuat_def, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
    have hL_s : (Quaternion.dualNumberEquiv
        (dqMk 0 (-sc * u₂) (sc * u₁) 0 0 0 0 0 * dqMk 1 0 0 0 0 0 0 s₀)).snd =
        rotQuat u₁ u₂ 0 (sc * s₀) 0 0 := by
      rw [equiv_snd_mul, fst_dualNumberEquiv_dqMk, fst_dualNumberEquiv_dqMk,
        snd_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
      apply QuaternionAlgebra.ext <;> simp only [rotQuat_def, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add] <;> ring
    have hM_f : (Quaternion.dualNumberEquiv
        (dqMk b 0 0 c 0 0 0 0 * dqMk t 0 0 1 0 0 0 0)).fst =
        rotQuat u₁ u₂ (b * t - c) 0 0 (b + c * t) := by
      rw [equiv_fst_mul, fst_dualNumberEquiv_dqMk, fst_dualNumberEquiv_dqMk]
      apply QuaternionAlgebra.ext <;> simp only [rotQuat_def, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
    have hM_s : (Quaternion.dualNumberEquiv
        (dqMk b 0 0 c 0 0 0 0 * dqMk t 0 0 1 0 0 0 0)).snd =
        rotQuat u₁ u₂ 0 0 0 0 := by
      rw [equiv_snd_mul, fst_dualNumberEquiv_dqMk, fst_dualNumberEquiv_dqMk,
        snd_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
      apply QuaternionAlgebra.ext <;> simp only [rotQuat_def, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add] <;> ring
    rw [hR_eq, equiv_snd_mul, hL_f, hL_s, hM_f, hM_s,
      rotQuat_mul hu, rotQuat_mul hu, rotQuat_add]
    apply rotQuat_congr <;> ring
  apply dq_ext
  · rw [hHf, hRf]
    apply rotQuat_congr
    · rfl
    · simp only [sc]; field_simp [hb, hv₁]; ring
    · simp only [sc]; field_simp [hb, hv₁]
    · rfl
  · rw [hHs, hRs]
    have hv12_ne : 2 * (v₁ ^ 2 + 1) ≠ 0 := by positivity
    have hz3 : z₃ = (b * v₁ ^ 2 + 2 * c * v₁ + 3 * b) / (2 * (v₁ ^ 2 + 1)) := by
      field_simp [hv12_ne]
      linarith
    apply rotQuat_congr
    · rw [hz3]; field_simp [hb, hv₁, hv12_ne]; ring
    · simp only [sc, s₀, secondModeS_def, S]; field_simp [hb, hv₁, hv12_ne]; ring
    · simp only [sc, s₀, secondModeS_def, S]; field_simp [hb, hv₁, hv12_ne]; ring
    · rw [hz3]; field_simp [hb, hv₁, hv12_ne]; ring

/-- Positive primal norm of the coupler in operation modes 1 and 2 at every real parameter `t`,
ensuring `studyActAffine` is everywhere non-singular. -/
theorem normSq_couplerEval_mode12_pos (b c q₁ q₂ z z₃ v₁ t : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hb : b ≠ 0)
    (hv₁ : v₁ ≠ 0)
    (hquad : (b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0) :
    0 < normSq (Quaternion.dualNumberEquiv
      (couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ (-1 / v₁) t (c / b))).fst := by
  rcases special_circle_unit hq hbcq with ⟨_, hS_pos, hu⟩
  rw [couplerEval_mode12_factorization b c q₁ q₂ z z₃ v₁ t hq hbcq hb hv₁ hquad]
  simp only [equiv_fst_mul, fst_dualNumberEquiv_dqMk]
  set S := b ^ 2 + c ^ 2
  set u₁ := 2 * (b * q₁ - c * q₂) / S
  set u₂ := 2 * (b * q₂ + c * q₁) / S
  set sc := (v₁ ^ 2 + 1) / (b * v₁)
  have hnorm_eq : normSq (⟨0, -sc * u₂, sc * u₁, 0⟩ * ⟨1, 0, 0, 0⟩ * ⟨b, 0, 0, c⟩ *
      (⟨t, 0, 0, 1⟩ : ℍ[ℝ])) = sc ^ 2 * S * (t ^ 2 + 1) := by
    rw [map_mul, map_mul, map_mul]
    simp only [normSq_def']
    linear_combination sc ^ 2 * S * (t ^ 2 + 1) * hu
  rw [hnorm_eq]
  have hsc_ne : sc ≠ 0 := div_ne_zero (by positivity) (mul_ne_zero hb hv₁)
  positivity

end Papers.arxiv_2307_16546
