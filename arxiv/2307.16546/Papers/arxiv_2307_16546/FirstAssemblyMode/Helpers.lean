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

public import Papers.arxiv_2307_16546.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First Assembly Mode: Dual-Quaternion Arithmetic and Study Scaling Helpers

This module provides internal dual-quaternion coordinate arithmetic and Study scaling helpers
(`FirstModeHelpers`, including `FirstModeHelpers.dq_smul_mul_smul`) used across Section 4.1 of
Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism*
(`arXiv:2307.16546v1`).
-/

public section

namespace Papers.arxiv_2307_16546

open TrivSqZeroExt DualNumber Quaternion

namespace FirstModeHelpers

theorem dqMk_eq_iff {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ} :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ = dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ ∧ a₅ = b₅ ∧ a₆ = b₆ ∧ a₇ = b₇ := by
  refine ⟨fun h => ?_, fun ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => by subst_vars; rfl⟩
  have hf := congrArg (fun q => (Quaternion.dualNumberEquiv q).fst) h
  have hs := congrArg (fun q => (Quaternion.dualNumberEquiv q).snd) h
  simp only [fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk] at hf hs
  exact ⟨congrArg QuaternionAlgebra.re hf, congrArg QuaternionAlgebra.imI hf,
    congrArg QuaternionAlgebra.imJ hf, congrArg QuaternionAlgebra.imK hf,
    congrArg QuaternionAlgebra.re hs, congrArg QuaternionAlgebra.imI hs,
    congrArg QuaternionAlgebra.imJ hs, congrArg QuaternionAlgebra.imK hs⟩

theorem dqMk_add (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ + dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
      dqMk (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        (a₄ + b₄) (a₅ + b₅) (a₆ + b₆) (a₇ + b₇) := by
  rw [dqMk_def, dqMk_def, dqMk_def]
  refine QuaternionAlgebra.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)
    (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)

theorem dqMk_sub (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ - dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
      dqMk (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃)
        (a₄ - b₄) (a₅ - b₅) (a₆ - b₆) (a₇ - b₇) := by
  rw [dqMk_def, dqMk_def, dqMk_def]
  refine QuaternionAlgebra.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)
    (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)

theorem dqMk_neg (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    -dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ =
      dqMk (-a₀) (-a₁) (-a₂) (-a₃) (-a₄) (-a₅) (-a₆) (-a₇) := by
  rw [dqMk_def, dqMk_def]
  refine QuaternionAlgebra.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)
    (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)

theorem dqMk_smul (r a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    r • dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ =
      dqMk (r * a₀) (r * a₁) (r * a₂) (r * a₃) (r * a₄) (r * a₅) (r * a₆) (r * a₇) := by
  rw [dqMk_def, dqMk_def]
  refine QuaternionAlgebra.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)
    (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)

theorem dqMk_star (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    star (dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) =
      dqMk a₀ (-a₁) (-a₂) (-a₃) a₄ (-a₅) (-a₆) (-a₇) := by
  rw [dqMk_def, dqMk_def]
  apply QuaternionAlgebra.ext
  · exact Quaternion.re_star _
  · exact (Quaternion.imI_star _).trans (TrivSqZeroExt.ext rfl rfl)
  · exact (Quaternion.imJ_star _).trans (TrivSqZeroExt.ext rfl rfl)
  · exact (Quaternion.imK_star _).trans (TrivSqZeroExt.ext rfl rfl)

theorem dqMk_mul (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ * dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
      dqMk (a₀ * b₀ - a₁ * b₁ - a₂ * b₂ - a₃ * b₃) (a₀ * b₁ + a₁ * b₀ + a₂ * b₃ - a₃ * b₂)
        (a₀ * b₂ - a₁ * b₃ + a₂ * b₀ + a₃ * b₁) (a₀ * b₃ + a₁ * b₂ - a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ - a₁ * b₅ - a₂ * b₆ - a₃ * b₇ + a₄ * b₀ - a₅ * b₁ - a₆ * b₂ - a₇ * b₃)
        (a₀ * b₅ + a₁ * b₄ + a₂ * b₇ - a₃ * b₆ + a₄ * b₁ + a₅ * b₀ + a₆ * b₃ - a₇ * b₂)
        (a₀ * b₆ - a₁ * b₇ + a₂ * b₄ + a₃ * b₅ + a₄ * b₂ - a₅ * b₃ + a₆ * b₀ + a₇ * b₁)
        (a₀ * b₇ + a₁ * b₆ - a₂ * b₅ + a₃ * b₄ + a₄ * b₃ + a₅ * b₂ - a₆ * b₁ + a₇ * b₀) := by
  have hp :
      (Quaternion.dualNumberEquiv
        (dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ * dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)).fst =
        (⟨a₀, a₁, a₂, a₃⟩ : ℍ[ℝ]) * ⟨b₀, b₁, b₂, b₃⟩ := by
    rw [map_mul, TrivSqZeroExt.fst_mul, fst_dualNumberEquiv_dqMk, fst_dualNumberEquiv_dqMk]
  have hd :
      (Quaternion.dualNumberEquiv
        (dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ * dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)).snd =
        (⟨a₀, a₁, a₂, a₃⟩ : ℍ[ℝ]) * ⟨b₄, b₅, b₆, b₇⟩ +
          (⟨a₄, a₅, a₆, a₇⟩ : ℍ[ℝ]) * ⟨b₀, b₁, b₂, b₃⟩ := by
    rw [map_mul, DualNumber.snd_mul, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk,
      fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
  apply dq_ext
  · rw [hp, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext
    · simp only [QuaternionAlgebra.re_mul]; ring
    · simp only [QuaternionAlgebra.imI_mul]; ring
    · simp only [QuaternionAlgebra.imJ_mul]; ring
    · simp only [QuaternionAlgebra.imK_mul]; ring
  · rw [hd, snd_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext
    · simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul]; ring
    · simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_mul]; ring
    · simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_mul]; ring
    · simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_mul]; ring

theorem dq_smul_mul_smul (r₁ r₂ : ℝ) (x y : ℍ[ℝ[ε]]) :
    (r₁ • x) * (r₂ • y) = (r₁ * r₂) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem smul_algebraMap_real (a r : ℝ) :
    a • algebraMap ℝ ℍ[ℝ[ε]] r = algebraMap ℝ ℍ[ℝ[ε]] (a * r) := by
  rw [algebraMap_real_eq_dqMk, algebraMap_real_eq_dqMk, dqMk_smul, dqMk_eq_iff]
  exact ⟨rfl, mul_zero a, mul_zero a, mul_zero a, mul_zero a, mul_zero a, mul_zero a, mul_zero a⟩

theorem sq_add_sq_pos_of_or_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + y ^ 2 := by
  rcases h with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)

theorem studyActAffine_smul_of_ne_zero {r : ℝ} (hr : r ≠ 0) (h : ℍ[ℝ[ε]])
    (x : EuclideanSpace ℝ (Fin 3)) :
    studyActAffine (r • h) x = studyActAffine h x := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hp_fst : (Quaternion.dualNumberEquiv (r • h)).fst =
      r • (Quaternion.dualNumberEquiv h).fst := by rw [map_smul]; rfl
  have hp_snd : (Quaternion.dualNumberEquiv (r • h)).snd =
      r • (Quaternion.dualNumberEquiv h).snd := by rw [map_smul]; rfl
  set p := (Quaternion.dualNumberEquiv h).fst
  set d := (Quaternion.dualNumberEquiv h).snd
  have hnsq : normSq (r • p) = r ^ 2 * normSq p := by
    rw [normSq_def', normSq_def']
    simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
    ring
  have hrot : rotateVec (r • p) x = r ^ 2 • rotateVec p x := by
    rw [rotateVec_def, rotateVec_def, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, smul_smul, vecPart_smul, sq]
  have hvec : ((r • p) * star (r • d) - (r • d) * star (r • p)).vecPart =
      r ^ 2 • (p * star d - d * star p).vecPart := by
    rw [Quaternion.star_smul, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, ← smul_sub, vecPart_smul, sq]
  rw [studyActAffine_def, studyActAffine_def, hp_fst, hp_snd, hnsq, hrot, hvec, ← smul_add,
    mul_inv_rev, mul_smul, inv_smul_smul₀ hr2]

end FirstModeHelpers

end Papers.arxiv_2307_16546
