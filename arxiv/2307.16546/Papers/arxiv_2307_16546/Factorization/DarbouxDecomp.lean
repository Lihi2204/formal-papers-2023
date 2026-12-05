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
import Mathlib.Algebra.Polynomial.Roots

/-!
# Vertical Darboux Translation-Rotation Decomposition and Polynomial Helpers

This module provides shared dual-quaternion polynomial evaluation helpers (`FacHelpers`) and
formalizes the vertical Darboux translation-rotation decomposition (`verticalOscTransPoly`,
`verticalDarbouxPoly_eq_trans_mul_rot`) and norm/motion-polynomial properties of `P4Poly` from
Section 3 of Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism*
(`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.verticalOscTransPoly`,
  `Papers.arxiv_2307_16546.verticalOscTransPoly_def`,
  `Papers.arxiv_2307_16546.evalPoly_verticalOscTransPoly`,
  `Papers.arxiv_2307_16546.normPoly_verticalOscTransPoly`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_verticalOscTransPoly`,
  `Papers.arxiv_2307_16546.studyActAffine_verticalOscTransPoly`
* `Papers.arxiv_2307_16546.normPoly_P4Poly`, `Papers.arxiv_2307_16546.isMotionPolynomial_P4Poly`
* `Papers.arxiv_2307_16546.verticalDarbouxPoly_eq_trans_mul_rot`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion
open scoped Matrix

/-! ### 0. Shared dual-quaternion coordinate and evaluation helpers -/

namespace FacHelpers

theorem dqMk_one : (1 : ℍ[ℝ[ε]]) = dqMk 1 0 0 0 0 0 0 0 := by
  rw [← map_one (algebraMap ℝ ℍ[ℝ[ε]]), algebraMap_real_eq_dqMk]

theorem eq_dqMk (q : ℍ[ℝ[ε]]) :
    q = dqMk (Quaternion.dualNumberEquiv q).fst.re (Quaternion.dualNumberEquiv q).fst.imI
      (Quaternion.dualNumberEquiv q).fst.imJ (Quaternion.dualNumberEquiv q).fst.imK
      (Quaternion.dualNumberEquiv q).snd.re (Quaternion.dualNumberEquiv q).snd.imI
      (Quaternion.dualNumberEquiv q).snd.imJ (Quaternion.dualNumberEquiv q).snd.imK := by
  apply dq_ext
  · rw [fst_dualNumberEquiv_dqMk]
  · rw [snd_dualNumberEquiv_dqMk]

theorem dqMk_add (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ + dqMk c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ =
      dqMk (a₀ + c₀) (a₁ + c₁) (a₂ + c₂) (a₃ + c₃)
        (b₀ + d₀) (b₁ + d₁) (b₂ + d₂) (b₃ + d₃) := by
  rw [dqMk_def, dqMk_def, dqMk_def]
  refine QuaternionAlgebra.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)
    (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)

theorem dqMk_sub (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ - dqMk c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ =
      dqMk (a₀ - c₀) (a₁ - c₁) (a₂ - c₂) (a₃ - c₃)
        (b₀ - d₀) (b₁ - d₁) (b₂ - d₂) (b₃ - d₃) := by
  rw [dqMk_def, dqMk_def, dqMk_def]
  refine QuaternionAlgebra.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)
    (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)

theorem dqMk_star (p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃ : ℝ) :
    star (dqMk p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃) =
      dqMk p₀ (-p₁) (-p₂) (-p₃) d₀ (-d₁) (-d₂) (-d₃) := by
  rw [dqMk_def, dqMk_def]
  apply QuaternionAlgebra.ext
  · exact Quaternion.re_star _
  · exact (Quaternion.imI_star _).trans (TrivSqZeroExt.ext rfl rfl)
  · exact (Quaternion.imJ_star _).trans (TrivSqZeroExt.ext rfl rfl)
  · exact (Quaternion.imK_star _).trans (TrivSqZeroExt.ext rfl rfl)

theorem dqMk_mul (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ * dqMk c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ =
      dqMk (a₀ * c₀ - a₁ * c₁ - a₂ * c₂ - a₃ * c₃)
        (a₀ * c₁ + a₁ * c₀ + a₂ * c₃ - a₃ * c₂)
        (a₀ * c₂ - a₁ * c₃ + a₂ * c₀ + a₃ * c₁)
        (a₀ * c₃ + a₁ * c₂ - a₂ * c₁ + a₃ * c₀)
        ((a₀ * d₀ - a₁ * d₁ - a₂ * d₂ - a₃ * d₃) + (b₀ * c₀ - b₁ * c₁ - b₂ * c₂ - b₃ * c₃))
        ((a₀ * d₁ + a₁ * d₀ + a₂ * d₃ - a₃ * d₂) + (b₀ * c₁ + b₁ * c₀ + b₂ * c₃ - b₃ * c₂))
        ((a₀ * d₂ - a₁ * d₃ + a₂ * d₀ + a₃ * d₁) + (b₀ * c₂ - b₁ * c₃ + b₂ * c₀ + b₃ * c₁))
        ((a₀ * d₃ + a₁ * d₂ - a₂ * d₁ + a₃ * d₀) + (b₀ * c₃ + b₁ * c₂ - b₂ * c₁ + b₃ * c₀)) := by
  have hp :
      (Quaternion.dualNumberEquiv
        (dqMk a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ * dqMk c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃)).fst =
        (⟨a₀, a₁, a₂, a₃⟩ : ℍ[ℝ]) * ⟨c₀, c₁, c₂, c₃⟩ := by
    simp
  have hd :
      (Quaternion.dualNumberEquiv
        (dqMk a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ * dqMk c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃)).snd =
        (⟨a₀, a₁, a₂, a₃⟩ : ℍ[ℝ]) * ⟨d₀, d₁, d₂, d₃⟩ +
          (⟨b₀, b₁, b₂, b₃⟩ : ℍ[ℝ]) * ⟨c₀, c₁, c₂, c₃⟩ := by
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

theorem dqMk_eq_iff {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ} :
    dqMk a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = dqMk c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ ↔
      a₀ = c₀ ∧ a₁ = c₁ ∧ a₂ = c₂ ∧ a₃ = c₃ ∧ b₀ = d₀ ∧ b₁ = d₁ ∧ b₂ = d₂ ∧ b₃ = d₃ := by
  constructor
  · intro h
    have hp := congrArg (fun z ↦ (Quaternion.dualNumberEquiv z).fst) h
    have hd := congrArg (fun z ↦ (Quaternion.dualNumberEquiv z).snd) h
    rw [fst_dualNumberEquiv_dqMk, fst_dualNumberEquiv_dqMk] at hp
    rw [snd_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk] at hd
    exact ⟨congrArg QuaternionAlgebra.re hp, congrArg QuaternionAlgebra.imI hp,
      congrArg QuaternionAlgebra.imJ hp, congrArg QuaternionAlgebra.imK hp,
      congrArg QuaternionAlgebra.re hd, congrArg QuaternionAlgebra.imI hd,
      congrArg QuaternionAlgebra.imJ hd, congrArg QuaternionAlgebra.imK hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

theorem isMotionPolynomial_X_sub_C_dqMk_iff (p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃ : ℝ) :
    IsMotionPolynomial (Polynomial.X - Polynomial.C (dqMk p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃)) ↔
      d₀ = 0 ∧ p₁ * d₁ + p₂ * d₂ + p₃ * d₃ = 0 := by
  simpa using isMotionPolynomial_X_sub_C_iff (dqMk p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃)

theorem isMotionPolynomial_X_sub_C_dqMk_zero_iff (p₀ p₁ p₂ p₃ d₁ d₂ d₃ : ℝ) :
    IsMotionPolynomial (Polynomial.X - Polynomial.C (dqMk p₀ p₁ p₂ p₃ 0 d₁ d₂ d₃)) ↔
      p₁ * d₁ + p₂ * d₂ + p₃ * d₃ = 0 := by
  rw [isMotionPolynomial_X_sub_C_dqMk_iff]
  simp

private lemma poly_real_eq_of_eval_eq {p q : Polynomial ℝ}
    (h : ∀ t : ℝ, p.eval t = q.eval t) : p = q := by
  rw [← sub_eq_zero]
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q)
    (f := fun k : Fin ((p - q).natDegree + 1) ↦ (k.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective)
    (fun k ↦ by simp only [Polynomial.eval_sub, h, sub_self])
    (by simp only [Fintype.card_fin, Nat.lt_succ_self])

private lemma evalPoly_eq_dqMk_eval (P : Polynomial ℍ[ℝ[ε]]) (t : ℝ) :
    evalPoly P t =
      dqMk ((rePoly (primalPoly P)).eval t) ((imIPoly (primalPoly P)).eval t)
        ((imJPoly (primalPoly P)).eval t) ((imKPoly (primalPoly P)).eval t)
        ((rePoly (dualPoly P)).eval t) ((imIPoly (dualPoly P)).eval t)
        ((imJPoly (dualPoly P)).eval t) ((imKPoly (dualPoly P)).eval t) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [evalPoly_add, hA, hB, dqMk_add, dqMk_eq_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [primalPoly_add, rePoly_add, Polynomial.eval_add]
      · simp only [primalPoly_add, imIPoly_add, Polynomial.eval_add]
      · simp only [primalPoly_add, imJPoly_add, Polynomial.eval_add]
      · simp only [primalPoly_add, imKPoly_add, Polynomial.eval_add]
      · simp only [dualPoly_add, rePoly_add, Polynomial.eval_add]
      · simp only [dualPoly_add, imIPoly_add, Polynomial.eval_add]
      · simp only [dualPoly_add, imJPoly_add, Polynomial.eval_add]
      · simp only [dualPoly_add, imKPoly_add, Polynomial.eval_add]
  | monomial n q =>
      induction n with
      | zero =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, evalPoly_C]
          nth_rw 1 [eq_dqMk q]
          rw [dqMk_eq_iff]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
      | succ m ih =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial] at ih ⊢
          rw [pow_succ, ← mul_assoc, evalPoly_mul, ih, evalPoly_X, algebraMap_real_eq_dqMk,
            dqMk_mul, dqMk_eq_iff]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem poly_dualQuat_eq_of_evalPoly_eq {P Q : Polynomial ℍ[ℝ[ε]]}
    (h : ∀ t : ℝ, evalPoly P t = evalPoly Q t) : P = Q := by
  have hcoord : ∀ t : ℝ,
      ((rePoly (primalPoly P)).eval t = (rePoly (primalPoly Q)).eval t ∧
       (imIPoly (primalPoly P)).eval t = (imIPoly (primalPoly Q)).eval t ∧
       (imJPoly (primalPoly P)).eval t = (imJPoly (primalPoly Q)).eval t ∧
       (imKPoly (primalPoly P)).eval t = (imKPoly (primalPoly Q)).eval t ∧
       (rePoly (dualPoly P)).eval t = (rePoly (dualPoly Q)).eval t ∧
       (imIPoly (dualPoly P)).eval t = (imIPoly (dualPoly Q)).eval t ∧
       (imJPoly (dualPoly P)).eval t = (imJPoly (dualPoly Q)).eval t ∧
       (imKPoly (dualPoly P)).eval t = (imKPoly (dualPoly Q)).eval t) := by
    intro t
    have ht := h t
    rw [evalPoly_eq_dqMk_eval P t, evalPoly_eq_dqMk_eval Q t, dqMk_eq_iff] at ht
    exact ht
  apply poly_dualQuat_ext
  · exact poly_quat_ext
      (poly_real_eq_of_eval_eq fun t ↦ (hcoord t).1)
      (poly_real_eq_of_eval_eq fun t ↦ (hcoord t).2.1)
      (poly_real_eq_of_eval_eq fun t ↦ (hcoord t).2.2.1)
      (poly_real_eq_of_eval_eq fun t ↦ (hcoord t).2.2.2.1)
  · exact poly_quat_ext
      (poly_real_eq_of_eval_eq fun t ↦ (hcoord t).2.2.2.2.1)
      (poly_real_eq_of_eval_eq fun t ↦ (hcoord t).2.2.2.2.2.1)
      (poly_real_eq_of_eval_eq fun t ↦ (hcoord t).2.2.2.2.2.2.1)
      (poly_real_eq_of_eval_eq fun t ↦ (hcoord t).2.2.2.2.2.2.2)

theorem sq_sum_pos_of_ne_zero {q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    0 < q₁ ^ 2 + q₂ ^ 2 := by
  rcases hq with hq1 | hq2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq1) (sq_nonneg q₂)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg q₁) (sq_pos_of_ne_zero hq2)

end FacHelpers

open FacHelpers

/-! ### 1. Vertical Darboux translation-rotation decomposition -/

/-- Oscillating vertical translation polynomial `(X^2 + 1) + ε(-b k X + c k)` along the third
coordinate axis. -/
noncomputable def verticalOscTransPoly (b c : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  (Polynomial.X ^ 2 + 1) +
    Polynomial.C (dqMk 0 0 0 0 0 0 0 (-b)) * Polynomial.X +
    Polynomial.C (dqMk 0 0 0 0 0 0 0 c)

/-- Explicit definition of `verticalOscTransPoly`. -/
theorem verticalOscTransPoly_def (b c : ℝ) :
    verticalOscTransPoly b c =
      (Polynomial.X ^ 2 + 1) +
        Polynomial.C (dqMk 0 0 0 0 0 0 0 (-b)) * Polynomial.X +
        Polynomial.C (dqMk 0 0 0 0 0 0 0 c) := by
  simp only [verticalOscTransPoly]

@[simp, grind =] theorem evalPoly_verticalOscTransPoly (b c t : ℝ) :
    evalPoly (verticalOscTransPoly b c) t = dqMk (t ^ 2 + 1) 0 0 0 0 0 0 (-b * t + c) := by
  rw [verticalOscTransPoly_def]
  simp only [evalPoly_add, evalPoly_mul, evalPoly_X, evalPoly_one, evalPoly_C,
    algebraMap_real_eq_dqMk, sq, dqMk_one, dqMk_mul, dqMk_add, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Norm polynomial of `verticalOscTransPoly b c`. -/
@[simp, grind =] theorem normPoly_verticalOscTransPoly (b c : ℝ) :
    normPoly (verticalOscTransPoly b c) =
      ((Polynomial.X ^ 2 + 1) ^ 2).map (algebraMap ℝ ℍ[ℝ[ε]]) := by
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [normPoly_def, evalPoly_mul, evalPoly_conjPoly, evalPoly_verticalOscTransPoly,
    evalPoly_map_algebraMap]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    algebraMap_real_eq_dqMk, dqMk_star, dqMk_mul, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- `verticalOscTransPoly b c` is a motion polynomial for all `b, c : ℝ`. -/
theorem isMotionPolynomial_verticalOscTransPoly (b c : ℝ) :
    IsMotionPolynomial (verticalOscTransPoly b c) :=
  ⟨(Polynomial.X ^ 2 + 1) ^ 2, normPoly_verticalOscTransPoly b c⟩

/-- Affine Euclidean action of `verticalOscTransPoly b c`: pure oscillating translation along the
third coordinate axis by `2 * (b * t - c) / (t ^ 2 + 1)`. -/
theorem studyActAffine_verticalOscTransPoly (b c t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    studyActAffine (evalPoly (verticalOscTransPoly b c) t) x =
      x + !₂[0, 0, 2 * (b * t - c) / (t ^ 2 + 1)] := by
  have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
  rw [evalPoly_verticalOscTransPoly, studyActAffine_def]
  simp only [fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
  have hnorm : normSq (⟨t ^ 2 + 1, 0, 0, 0⟩ : ℍ[ℝ]) = (t ^ 2 + 1) ^ 2 := by
    rw [normSq_def']; ring
  rw [hnorm]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rotateVec_def, vecPart_def]
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ofVec_def, mkVec_def,
      QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    field_simp [ht2]
    ring

/-- Norm polynomial of `P4Poly q₁ q₂`. -/
@[simp, grind =] theorem normPoly_P4Poly (q₁ q₂ : ℝ) :
    normPoly (P4Poly q₁ q₂) = (Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]]) := by
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [normPoly_def, evalPoly_mul, evalPoly_conjPoly, evalPoly_P4Poly, evalPoly_map_algebraMap]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    algebraMap_real_eq_dqMk, dqMk_star, dqMk_mul, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- `P4Poly q₁ q₂` is a motion polynomial for all `q₁, q₂ : ℝ`. -/
theorem isMotionPolynomial_P4Poly (q₁ q₂ : ℝ) : IsMotionPolynomial (P4Poly q₁ q₂) :=
  ⟨Polynomial.X ^ 2 + 1, normPoly_P4Poly q₁ q₂⟩

/-- Decomposition of `verticalDarbouxPoly b c` into the oscillating vertical translation
`verticalOscTransPoly b c` and the rotation `P4Poly 0 0 = X - C k` around the third coordinate
axis, together with its affine Euclidean displacement action. -/
theorem verticalDarbouxPoly_eq_trans_mul_rot (b c : ℝ) :
    verticalDarbouxPoly b c = verticalOscTransPoly b c * P4Poly 0 0 ∧
    IsMotionPolynomial (verticalOscTransPoly b c) ∧
    IsMotionPolynomial (P4Poly 0 0) ∧
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      studyActAffine (evalPoly (verticalOscTransPoly b c) t) x =
        x + !₂[0, 0, 2 * (b * t - c) / (t ^ 2 + 1)]) ∧
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      studyActAffine (evalPoly (verticalDarbouxPoly b c) t) x =
        studyActAffine (evalPoly (verticalOscTransPoly b c) t)
          (studyActAffine (evalPoly (P4Poly 0 0) t) x)) := by
  refine ⟨?_, isMotionPolynomial_verticalOscTransPoly b c, isMotionPolynomial_P4Poly 0 0,
    studyActAffine_verticalOscTransPoly b c, ?_⟩
  · apply poly_dualQuat_eq_of_evalPoly_eq
    intro t
    rw [evalPoly_mul, evalPoly_verticalDarbouxPoly, evalPoly_verticalOscTransPoly,
      evalPoly_P4Poly, dqMk_mul, dqMk_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro t x
    have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
    rw [studyActAffine_verticalDarbouxPoly, studyActAffine_verticalOscTransPoly, evalPoly_P4Poly,
      studyActAffine_def]
    simp only [fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
    have hnorm : normSq (⟨t, 0, 0, -1⟩ : ℍ[ℝ]) = t ^ 2 + 1 := by
      rw [normSq_def']; ring
    rw [hnorm]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotateVec_def, vecPart_def]
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ofVec_def, mkVec_def,
        QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
        QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
      field_simp [ht2]
      ring

end Papers.arxiv_2307_16546
