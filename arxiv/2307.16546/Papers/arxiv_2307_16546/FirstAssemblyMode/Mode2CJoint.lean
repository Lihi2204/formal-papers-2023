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

public import Papers.arxiv_2307_16546.FirstAssemblyMode.Elimination
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2Polys
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First Assembly Mode: Mode 2 Cylindrical-Joint Factorization

This module formalizes the Mode 2 cylindrical-joint identity `mode2_cJoint_eq_darboux_mul_rot`
from Section 4.1 of Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux
Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.mode2_cJoint_eq_darboux_mul_rot`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion FirstModeHelpers

private lemma cJointElem_elim_smul {b c v₁ v₃ v₄ : ℝ} (hv34 : v₃ - v₄ ≠ 0) :
    (-(v₃ - v₄) * (v₁ ^ 2 + 1)) •
        cJointElem (-(v₃ * v₄ + 1) / (v₃ - v₄)) (-(b * v₁ - c) / (v₁ ^ 2 + 1)) =
      dqMk ((v₃ * v₄ + 1) * (v₁ ^ 2 + 1)) 0 0 ((v₃ - v₄) * (v₁ ^ 2 + 1))
        (-(v₃ - v₄) * (b * v₁ - c)) 0 0 ((v₃ * v₄ + 1) * (b * v₁ - c)) := by
  have hv1 : v₁ ^ 2 + 1 ≠ 0 := by positivity
  rw [cJointElem_eq_dqMk, dqMk_smul, dqMk_eq_iff]
  refine ⟨by field_simp [hv34], by ring, by ring, by ring,
    by field_simp [hv1], by ring, by ring, by field_simp [hv34, hv1]⟩

namespace FirstModeHelpers

theorem clear_frac_add {n₃ d₃ n₄ d₄ : ℝ} (h3 : d₃ ≠ 0) (h4 : d₄ ≠ 0) :
    d₃ * d₄ * ((n₃ / d₃) * (n₄ / d₄) + 1) = n₃ * n₄ + d₃ * d₄ := by
  calc d₃ * d₄ * ((n₃ / d₃) * (n₄ / d₄) + 1)
      = (d₃ * (n₃ / d₃)) * (d₄ * (n₄ / d₄)) + d₃ * d₄ := by ring
    _ = n₃ * n₄ + d₃ * d₄ := by rw [mul_div_cancel₀ _ h3, mul_div_cancel₀ _ h4]

theorem clear_frac_sub {n₃ d₃ n₄ d₄ : ℝ} (h3 : d₃ ≠ 0) (h4 : d₄ ≠ 0) :
    d₃ * d₄ * (n₃ / d₃ - n₄ / d₄) = n₃ * d₄ - n₄ * d₃ := by
  calc d₃ * d₄ * (n₃ / d₃ - n₄ / d₄)
      = (d₃ * (n₃ / d₃)) * d₄ - (d₄ * (n₄ / d₄)) * d₃ := by ring
    _ = n₃ * d₄ - n₄ * d₃ := by rw [mul_div_cancel₀ _ h3, mul_div_cancel₀ _ h4]

end FirstModeHelpers

/-- In the second operation mode, `cJointElem τ s` equals
`evalPoly (mode2DarbouxPoly b c) v₁ * evalPoly (mode2RotPoly b c q₁ q₂) v₁` up to an explicit
nonzero real scalar factor. -/
theorem mode2_cJoint_eq_darboux_mul_rot {b c q₁ q₂ v₁ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hden : mode2V3Den b c q₁ q₂ v₁ ≠ 0)
    (hcv : c * v₁ + b ≠ 0) (hbv : b * v₁ - c ≠ 0)
    (hne : mode2V3 b c q₁ q₂ v₁ ≠ mode2V4 b c v₁) :
    let v₃ := mode2V3 b c q₁ q₂ v₁; let v₄ := mode2V4 b c v₁
    let τ := -(v₃ * v₄ + 1) / (v₃ - v₄); let s := -(b * v₁ - c) / (v₁ ^ 2 + 1)
    let μ := -(v₃ - v₄) * mode2V3Den b c q₁ q₂ v₁ * 2 * (c * v₁ + b) * (b * v₁ - c) /
      (b ^ 2 + c ^ 2)
    μ ≠ 0 ∧
      evalPoly (mode2DarbouxPoly b c) v₁ * evalPoly (mode2RotPoly b c q₁ q₂) v₁ =
        μ • cJointElem τ s := by
  dsimp only
  set v₃ := mode2V3 b c q₁ q₂ v₁; set v₄ := mode2V4 b c v₁
  set N₃ := mode2V3Num b c q₁ q₂ v₁; set D₃ := mode2V3Den b c q₁ q₂ v₁
  set N₄ := -((b * v₁ + c * v₁ + b - c) * (b * v₁ - c * v₁ - b - c))
  set D₄ := 2 * (c * v₁ + b) * (b * v₁ - c)
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_or_ne_zero hbc)
  have hv1_ne : v₁ ^ 2 + 1 ≠ 0 := by positivity
  have hv34 : v₃ - v₄ ≠ 0 := sub_ne_zero.mpr hne
  have hD4_ne : D₄ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hcv) hbv
  have hμ_ne : -(v₃ - v₄) * D₃ * 2 * (c * v₁ + b) * (b * v₁ - c) / (b ^ 2 + c ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr hv34) hden) two_ne_zero) hcv) hbv) hbc_ne
  refine ⟨hμ_ne, ?_⟩
  apply smul_right_injective _ (mul_ne_zero hbc_ne hv1_ne); dsimp only
  have hsmul_μ : ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1)) *
      (-(v₃ - v₄) * D₃ * 2 * (c * v₁ + b) * (b * v₁ - c) / (b ^ 2 + c ^ 2)) =
      (D₃ * D₄) * (-(v₃ - v₄) * (v₁ ^ 2 + 1)) := by
    calc ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1)) *
            (-(v₃ - v₄) * D₃ * 2 * (c * v₁ + b) * (b * v₁ - c) / (b ^ 2 + c ^ 2))
        = (v₁ ^ 2 + 1) * ((b ^ 2 + c ^ 2) *
            ((-(v₃ - v₄) * D₃ * 2 * (c * v₁ + b) * (b * v₁ - c)) / (b ^ 2 + c ^ 2))) := by ring
      _ = (v₁ ^ 2 + 1) * (-(v₃ - v₄) * D₃ * 2 * (c * v₁ + b) * (b * v₁ - c)) := by
          rw [mul_div_cancel₀ _ hbc_ne]
      _ = (D₃ * D₄) * (-(v₃ - v₄) * (v₁ ^ 2 + 1)) := by simp only [D₄]; ring
  rw [smul_smul, hsmul_μ, mul_smul (D₃ * D₄), cJointElem_elim_smul hv34]
  have hv3_eq : v₃ = N₃ / D₃ := mode2V3_def b c q₁ q₂ v₁
  have hv4_eq : v₄ = N₄ / D₄ := mode2V4_def b c v₁
  have hA : D₃ * D₄ * (v₃ * v₄ + 1) = N₃ * N₄ + D₃ * D₄ := by
    rw [hv3_eq, hv4_eq]
    exact clear_frac_add hden hD4_ne
  have hB : D₃ * D₄ * (v₃ - v₄) = N₃ * D₄ - N₄ * D₃ := by
    rw [hv3_eq, hv4_eq]
    exact clear_frac_sub hden hD4_ne
  rw [evalPoly_mode2DarbouxPoly, evalPoly_mode2RotPoly, dqMk_mul, dqMk_smul, dqMk_smul,
    dqMk_eq_iff]
  refine ⟨?_, by ring, by ring, ?_, ?_, by ring, by ring, ?_⟩
  · rw [show D₃ * D₄ * ((v₃ * v₄ + 1) * (v₁ ^ 2 + 1)) =
      (D₃ * D₄ * (v₃ * v₄ + 1)) * (v₁ ^ 2 + 1) by ring, hA]
    simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
  · rw [show D₃ * D₄ * ((v₃ - v₄) * (v₁ ^ 2 + 1)) =
      (D₃ * D₄ * (v₃ - v₄)) * (v₁ ^ 2 + 1) by ring, hB]
    simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
  · rw [show D₃ * D₄ * (-(v₃ - v₄) * (b * v₁ - c)) =
      -(D₃ * D₄ * (v₃ - v₄)) * (b * v₁ - c) by ring, hB]
    simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
  · rw [show D₃ * D₄ * ((v₃ * v₄ + 1) * (b * v₁ - c)) =
      (D₃ * D₄ * (v₃ * v₄ + 1)) * (b * v₁ - c) by ring, hA]
    simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring

end Papers.arxiv_2307_16546
