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

public import Papers.arxiv_2307_16546.FirstAssemblyMode
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Degree-Six Point Trajectories of the Second Operation Mode

This module formalizes the reduced rational degree-six point trajectories of the generic second
operation mode (`4rc.tex:391`, Section 4.1 of Johannes Siegele and Martin Pfurner, *An
Overconstrained Vertical Darboux Mechanism*, `arXiv:2307.16546v1`), proved under standard Lean
axioms.

Cancelling the common factor `(t^2 + 1)^2` from the primal Study norm of
`star (evalPoly (mode2DarbouxPoly b c) t * evalPoly (mode2RotPoly b c q₁ q₂) t)` expresses the
affine coupler action `studyActAffine` as a rational vector with positive common denominator
`mode2TrajDen b c q₁ q₂` of exact `natDegree = 6` and numerator polynomials
`mode2TrajNum0`, `mode2TrajNum1`, `mode2TrajNum2` of `natDegree ≤ 6`. Whenever
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0` (`b ≠ 0 ∨ c ≠ 0`) and `x` does not lie on the third coordinate
axis (`x 0 ≠ 0 ∨ x 1 ≠ 0`), both horizontal numerator polynomials are coprime to `mode2TrajDen` in
`Polynomial ℝ` and at least one has exact `natDegree = 6`.

## Main declarations

* `Papers.arxiv_2307_16546.mode2TrajP0`, `Papers.arxiv_2307_16546.mode2TrajP3`: cubic scalar
  polynomials representing the reduced primal real and `k` components of the Mode 2 coupler motion.
* `Papers.arxiv_2307_16546.mode2TrajDen`, `Papers.arxiv_2307_16546.mode2TrajNum0`,
  `Papers.arxiv_2307_16546.mode2TrajNum1`, `Papers.arxiv_2307_16546.mode2TrajNum2`: reduced
  degree-six trajectory denominator and coordinate numerator polynomials over `ℝ`.
* `Papers.arxiv_2307_16546.mode2_trajectory_degree_six`: proves `natDegree = 6` and positivity of
  `mode2TrajDen`, `natDegree ≤ 6` and exact `studyActAffine` representation of the three coordinate
  numerators, and coprimality (`IsCoprime`) plus exact `natDegree = 6` off the third axis.

## Source correspondence

* `4rc.tex` (`arXiv:2307.16546v1`), Section 4.1:
  * Lines 391–403: `mode2TrajP0`, `mode2TrajP3`, `mode2TrajDen`,
    `mode2TrajNum0`, `mode2TrajNum1`, `mode2TrajNum2`, `mode2_trajectory_degree_six`.
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion

/-! ### 1. Local coordinate and positivity helpers -/

private lemma dqMk_star (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    star (dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇) = dqMk a₀ (-a₁) (-a₂) (-a₃) a₄ (-a₅) (-a₆) (-a₇) := by
  rw [dqMk_def, dqMk_def]
  apply QuaternionAlgebra.ext <;> apply TrivSqZeroExt.ext <;> simp
  all_goals rfl

private lemma dqMk_mul (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ * dqMk b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =
      dqMk (a₀ * b₀ - a₁ * b₁ - a₂ * b₂ - a₃ * b₃) (a₀ * b₁ + a₁ * b₀ + a₂ * b₃ - a₃ * b₂)
        (a₀ * b₂ - a₁ * b₃ + a₂ * b₀ + a₃ * b₁) (a₀ * b₃ + a₁ * b₂ - a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ - a₁ * b₅ - a₂ * b₆ - a₃ * b₇ + a₄ * b₀ - a₅ * b₁ - a₆ * b₂ - a₇ * b₃)
        (a₀ * b₅ + a₁ * b₄ + a₂ * b₇ - a₃ * b₆ + a₄ * b₁ + a₅ * b₀ + a₆ * b₃ - a₇ * b₂)
        (a₀ * b₆ - a₁ * b₇ + a₂ * b₄ + a₃ * b₅ + a₄ * b₂ - a₅ * b₃ + a₆ * b₀ + a₇ * b₁)
        (a₀ * b₇ + a₁ * b₆ - a₂ * b₅ + a₃ * b₄ + a₄ * b₃ + a₅ * b₂ - a₆ * b₁ + a₇ * b₀) := by
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp <;> ring

private lemma sq_add_sq_pos_of_or_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + y ^ 2 := by
  rcases h with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)

private lemma mode2Rot_normSq_pos {b c q₁ q₂ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (t : ℝ) :
    0 < (-(b * t ^ 2 - 2 * c * t - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) ^ 2 +
      ((c * t ^ 2 + 2 * b * t - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) ^ 2 := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hsum_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by positivity
  set A₀ := -(b * t ^ 2 - 2 * c * t - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)
  set A₃ := (c * t ^ 2 + 2 * b * t - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)
  by_contra! hle
  have hA0 : A₀ = 0 := by nlinarith [sq_nonneg A₀, sq_nonneg A₃]
  have hA3 : A₃ = 0 := by nlinarith [sq_nonneg A₀, sq_nonneg A₃]
  have hf1 : b * t ^ 2 - 2 * c * t - b = 0 :=
    neg_eq_zero.mp ((mul_eq_zero.mp hA0).resolve_right (ne_of_gt hsum_pos))
  have hf2 : c * t ^ 2 + 2 * b * t - c = 0 := (mul_eq_zero.mp hA3).resolve_right hgen
  have ht0 : (b ^ 2 + c ^ 2) * (2 * t) = 0 := by linear_combination -c * hf1 + b * hf2
  have ht_eq : t = 0 := by nlinarith
  have ht1 : (b ^ 2 + c ^ 2) * (t ^ 2 - 1) = 0 := by linear_combination b * hf1 + c * hf2
  rw [ht_eq] at ht1; linarith

/-! ### 2. Reduced degree-six rational trajectory polynomials and main theorem -/

/-- Cubic scalar polynomial `P₀(t) = (b t - c) A₀(t) + (c t + b) A₃(t)` giving the primal real
factor (after dividing out `t^2 + 1`) of the Mode 2 coupler motion. -/
noncomputable def mode2TrajP0 (b c q₁ q₂ : ℝ) : Polynomial ℝ :=
  (C b * X - C c) *
      (-(C b * X ^ 2 - C (2 * c) * X - C b) * C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) +
    (C c * X + C b) *
      ((C c * X ^ 2 + C (2 * b) * X - C c) * C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2))

/-- Explicit definition of `mode2TrajP0`. -/
theorem mode2TrajP0_def (b c q₁ q₂ : ℝ) :
    mode2TrajP0 b c q₁ q₂ =
      (C b * X - C c) *
          (-(C b * X ^ 2 - C (2 * c) * X - C b) * C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) +
        (C c * X + C b) *
          ((C c * X ^ 2 + C (2 * b) * X - C c) *
            C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) := by
  unfold mode2TrajP0; rfl

/-- Cubic scalar polynomial `P₃(t) = (c t + b) A₀(t) - (b t - c) A₃(t)` giving the primal `k`
factor (after dividing out `t^2 + 1`) of the Mode 2 coupler motion. -/
noncomputable def mode2TrajP3 (b c q₁ q₂ : ℝ) : Polynomial ℝ :=
  (C c * X + C b) *
      (-(C b * X ^ 2 - C (2 * c) * X - C b) * C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) -
    (C b * X - C c) *
      ((C c * X ^ 2 + C (2 * b) * X - C c) * C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2))

/-- Explicit definition of `mode2TrajP3`. -/
theorem mode2TrajP3_def (b c q₁ q₂ : ℝ) :
    mode2TrajP3 b c q₁ q₂ =
      (C c * X + C b) *
          (-(C b * X ^ 2 - C (2 * c) * X - C b) * C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) -
        (C b * X - C c) *
          ((C c * X ^ 2 + C (2 * b) * X - C c) *
            C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) := by
  unfold mode2TrajP3; rfl

/-- Degree-six trajectory denominator polynomial `D(t) = P₀(t)^2 + P₃(t)^2` obtained after
cancelling `(t^2 + 1)^2` from the primal Study norm of the Mode 2 coupler motion. -/
noncomputable def mode2TrajDen (b c q₁ q₂ : ℝ) : Polynomial ℝ :=
  mode2TrajP0 b c q₁ q₂ ^ 2 + mode2TrajP3 b c q₁ q₂ ^ 2

/-- Explicit definition of `mode2TrajDen`. -/
theorem mode2TrajDen_def (b c q₁ q₂ : ℝ) :
    mode2TrajDen b c q₁ q₂ = mode2TrajP0 b c q₁ q₂ ^ 2 + mode2TrajP3 b c q₁ q₂ ^ 2 := by
  unfold mode2TrajDen; rfl

/-- First coordinate numerator polynomial `(P₀^2 - P₃^2) x₀ - 2 P₀ P₃ x₁` of the Mode 2 coupler
trajectory. -/
noncomputable def mode2TrajNum0 (b c q₁ q₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Polynomial ℝ :=
  (mode2TrajP0 b c q₁ q₂ ^ 2 - mode2TrajP3 b c q₁ q₂ ^ 2) * C (x 0) -
    2 * mode2TrajP0 b c q₁ q₂ * mode2TrajP3 b c q₁ q₂ * C (x 1)

/-- Explicit definition of `mode2TrajNum0`. -/
theorem mode2TrajNum0_def (b c q₁ q₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mode2TrajNum0 b c q₁ q₂ x =
      (mode2TrajP0 b c q₁ q₂ ^ 2 - mode2TrajP3 b c q₁ q₂ ^ 2) * C (x 0) -
        2 * mode2TrajP0 b c q₁ q₂ * mode2TrajP3 b c q₁ q₂ * C (x 1) := by
  unfold mode2TrajNum0; rfl

/-- Second coordinate numerator polynomial `2 P₀ P₃ x₀ + (P₀^2 - P₃^2) x₁` of the Mode 2 coupler
trajectory. -/
noncomputable def mode2TrajNum1 (b c q₁ q₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Polynomial ℝ :=
  2 * mode2TrajP0 b c q₁ q₂ * mode2TrajP3 b c q₁ q₂ * C (x 0) +
    (mode2TrajP0 b c q₁ q₂ ^ 2 - mode2TrajP3 b c q₁ q₂ ^ 2) * C (x 1)

/-- Explicit definition of `mode2TrajNum1`. -/
theorem mode2TrajNum1_def (b c q₁ q₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mode2TrajNum1 b c q₁ q₂ x =
      2 * mode2TrajP0 b c q₁ q₂ * mode2TrajP3 b c q₁ q₂ * C (x 0) +
        (mode2TrajP0 b c q₁ q₂ ^ 2 - mode2TrajP3 b c q₁ q₂ ^ 2) * C (x 1) := by
  unfold mode2TrajNum1; rfl

/-- Third coordinate numerator polynomial of the Mode 2 coupler trajectory over the common
denominator `mode2TrajDen`. -/
noncomputable def mode2TrajNum2 (b c q₁ q₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Polynomial ℝ :=
  mode2TrajDen b c q₁ q₂ * C (x 2) +
    2 * C (b ^ 2 + c ^ 2) * (C b * X - C c) *
      ((-(C b * X ^ 2 - C (2 * c) * X - C b) * C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) ^ 2 +
        ((C c * X ^ 2 + C (2 * b) * X - C c) * C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) ^ 2)

/-- Explicit definition of `mode2TrajNum2`. -/
theorem mode2TrajNum2_def (b c q₁ q₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mode2TrajNum2 b c q₁ q₂ x =
      mode2TrajDen b c q₁ q₂ * C (x 2) +
        2 * C (b ^ 2 + c ^ 2) * (C b * X - C c) *
          ((-(C b * X ^ 2 - C (2 * c) * X - C b) *
              C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) ^ 2 +
            ((C c * X ^ 2 + C (2 * b) * X - C c) *
              C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) ^ 2) := by
  unfold mode2TrajNum2; rfl

private lemma natDegree_linear_le (a b : ℝ) : (C a * X + C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_C_mul_le a X).trans Polynomial.natDegree_X_le

private lemma natDegree_linear_sub_le (a b : ℝ) : (C a * X - C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_C_mul_le a X).trans Polynomial.natDegree_X_le

private lemma natDegree_quad_sub_le (a b c : ℝ) :
    (C a * X ^ 2 - C b * X - C c).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le a (X ^ 2)).trans (Polynomial.natDegree_X_pow_le 2)
  · exact ((Polynomial.natDegree_C_mul_le b X).trans Polynomial.natDegree_X_le).trans (by omega)

private lemma natDegree_quad_add_sub_le (a b c : ℝ) :
    (C a * X ^ 2 + C b * X - C c).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le a (X ^ 2)).trans (Polynomial.natDegree_X_pow_le 2)
  · exact ((Polynomial.natDegree_C_mul_le b X).trans Polynomial.natDegree_X_le).trans (by omega)

private lemma natDegree_mode2TrajP0_le (b c q₁ q₂ : ℝ) :
    (mode2TrajP0 b c q₁ q₂).natDegree ≤ 3 := by
  rw [mode2TrajP0_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := natDegree_linear_sub_le b c
    have h2 : (-(C b * X ^ 2 - C (2 * c) * X - C b) *
        C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      rw [Polynomial.natDegree_neg]
      exact natDegree_quad_sub_le b (2 * c) b
    omega
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := natDegree_linear_le c b
    have h2 : ((C c * X ^ 2 + C (2 * b) * X - C c) *
        C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_C_le _ _).trans (natDegree_quad_add_sub_le c (2 * b) c)
    omega

private lemma natDegree_mode2TrajP3_le (b c q₁ q₂ : ℝ) :
    (mode2TrajP3 b c q₁ q₂).natDegree ≤ 3 := by
  rw [mode2TrajP3_def]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := natDegree_linear_le c b
    have h2 : (-(C b * X ^ 2 - C (2 * c) * X - C b) *
        C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      rw [Polynomial.natDegree_neg]
      exact natDegree_quad_sub_le b (2 * c) b
    omega
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := natDegree_linear_sub_le b c
    have h2 : ((C c * X ^ 2 + C (2 * b) * X - C c) *
        C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_C_le _ _).trans (natDegree_quad_add_sub_le c (2 * b) c)
    omega

private lemma coeff3_lin_mul_quad (u v a₂ a₁ a₀ : ℝ) :
    ((C u * X + C v) * (C a₂ * X ^ 2 + C a₁ * X + C a₀)).coeff 3 = u * a₂ := by
  have hexp : (C u * X + C v) * (C a₂ * X ^ 2 + C a₁ * X + C a₀) =
      C (u * a₂) * X ^ 3 + C (u * a₁ + v * a₂) * X ^ 2 +
        C (u * a₀ + v * a₁) * X + C (v * a₀) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma coeff3_mode2TrajP0 (b c q₁ q₂ : ℝ) :
    (mode2TrajP0 b c q₁ q₂).coeff 3 =
      -b ^ 2 * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) +
        c ^ 2 * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) := by
  have h1 : C b * X - C c = C b * X + C (-c) := by simp [sub_eq_add_neg]
  have h2 : -(C b * X ^ 2 - C (2 * c) * X - C b) * C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) =
      C (-b * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) * X ^ 2 +
        C (2 * c * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) * X +
        C (b * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) := by
    simp only [map_mul, map_neg]; ring
  have h3 : (C c * X ^ 2 + C (2 * b) * X - C c) * C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) =
      C (c * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) * X ^ 2 +
        C (2 * b * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) * X +
        C (-c * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) := by
    simp only [map_mul, map_neg]; ring
  rw [mode2TrajP0_def, h1, h2, h3, Polynomial.coeff_add, coeff3_lin_mul_quad, coeff3_lin_mul_quad]
  ring

private lemma coeff3_mode2TrajP3 (b c q₁ q₂ : ℝ) :
    (mode2TrajP3 b c q₁ q₂).coeff 3 = -2 * b * c * (b ^ 2 + c ^ 2) := by
  have h1 : C b * X - C c = C b * X + C (-c) := by simp [sub_eq_add_neg]
  have h2 : -(C b * X ^ 2 - C (2 * c) * X - C b) * C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) =
      C (-b * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) * X ^ 2 +
        C (2 * c * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) * X +
        C (b * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) := by
    simp only [map_mul, map_neg]; ring
  have h3 : (C c * X ^ 2 + C (2 * b) * X - C c) * C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) =
      C (c * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) * X ^ 2 +
        C (2 * b * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) * X +
        C (-c * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) := by
    simp only [map_mul, map_neg]; ring
  rw [mode2TrajP3_def, h1, h2, h3, Polynomial.coeff_sub, coeff3_lin_mul_quad, coeff3_lin_mul_quad]
  ring

private lemma coeff6_mul_of_le3 {A B : Polynomial ℝ}
    (hA : A.natDegree ≤ 3) (hB : B.natDegree ≤ 3) :
    (A * B).coeff 6 = A.coeff 3 * B.coeff 3 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (3, 3)]
  · intro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    dsimp only at hij
    rcases lt_trichotomy i 3 with hi | h3 | hi
    · have hj : 3 < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hB.trans_lt hj), mul_zero]
    · exact absurd (Prod.ext h3 (by omega)) hne
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hA.trans_lt hi), zero_mul]
  · simp

private lemma isCoprime_of_no_common_complex_root {f g : Polynomial ℝ} (hg : g ≠ 0)
    (hno : ∀ z : ℂ, Polynomial.aeval z g = 0 → Polynomial.aeval z f ≠ 0) : IsCoprime f g := by
  refine EuclideanDomain.isCoprime_of_dvd (fun h => hg h.2) fun d hd_nu hd0 hdf hdg => ?_
  have hdeg_pos : 0 < d.degree := by
    rcases lt_or_ge 0 d.degree with hlt | hle
    · exact hlt
    · exfalso; apply hd_nu
      rw [Polynomial.eq_C_of_degree_le_zero hle] at hd0 ⊢
      exact isUnit_C.mpr (IsUnit.mk0 _ (Polynomial.C_ne_zero.mp hd0))
  have hmap_deg : 0 < (d.map (algebraMap ℝ ℂ)).degree := by
    rwa [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]
  obtain ⟨z, hz⟩ := Complex.exists_root hmap_deg
  have hzd : Polynomial.aeval z d = 0 := by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hz
  obtain ⟨qf, rfl⟩ := hdf
  obtain ⟨qg, rfl⟩ := hdg
  exact hno z (by rw [map_mul, hzd, zero_mul]) (by rw [map_mul, hzd, zero_mul])

private lemma mode2TrajDen_eval (b c q₁ q₂ t : ℝ) :
    (mode2TrajDen b c q₁ q₂).eval t = (b ^ 2 + c ^ 2) * (t ^ 2 + 1) *
      ((-(b * t ^ 2 - 2 * c * t - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) ^ 2 +
        ((c * t ^ 2 + 2 * b * t - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) ^ 2) := by
  simp only [mode2TrajDen_def, mode2TrajP0_def, mode2TrajP3_def, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

private lemma studyActAffine_z_form {t p₀ p₃ b c : ℝ}
    (ht1 : t ^ 2 + 1 ≠ 0) (hp : p₀ ^ 2 + p₃ ^ 2 ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    ((t ^ 2 + 1) ^ 2 * (p₀ ^ 2 + p₃ ^ 2))⁻¹ •
      (rotateVec (⟨(t ^ 2 + 1) * p₀, 0, 0, (t ^ 2 + 1) * p₃⟩ : ℍ[ℝ]) x +
        Quaternion.vecPart
          ((⟨(t ^ 2 + 1) * p₀, 0, 0, (t ^ 2 + 1) * p₃⟩ : ℍ[ℝ]) *
            star (⟨(b * t - c) * p₃, 0, 0, -(b * t - c) * p₀⟩ : ℍ[ℝ]) -
            (⟨(b * t - c) * p₃, 0, 0, -(b * t - c) * p₀⟩ : ℍ[ℝ]) *
            star (⟨(t ^ 2 + 1) * p₀, 0, 0, (t ^ 2 + 1) * p₃⟩ : ℍ[ℝ]))) =
      !₂[((p₀ ^ 2 - p₃ ^ 2) * x 0 - 2 * p₀ * p₃ * x 1) / (p₀ ^ 2 + p₃ ^ 2),
         (2 * p₀ * p₃ * x 0 + (p₀ ^ 2 - p₃ ^ 2) * x 1) / (p₀ ^ 2 + p₃ ^ 2),
         x 2 + 2 * (b * t - c) / (t ^ 2 + 1)] := by
  have ht2 : (t ^ 2 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 ht1
  ext i
  fin_cases i <;>
    simp [rotateVec_def, vecPart_def, ofVec_def, mkVec_def] <;>
    field_simp [ht1, ht2, hp] <;> ring

private lemma studyActAffine_mode2 {b c q₁ q₂ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    studyActAffine
      (star (evalPoly (mode2DarbouxPoly b c) t * evalPoly (mode2RotPoly b c q₁ q₂) t)) x =
      !₂[(mode2TrajNum0 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t,
         (mode2TrajNum1 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t,
         (mode2TrajNum2 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t] := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hD_pos : 0 < (mode2TrajDen b c q₁ q₂).eval t := by
    rw [mode2TrajDen_eval]
    exact mul_pos (mul_pos hbc_pos (by positivity)) (mode2Rot_normSq_pos hbc hgen t)
  have hDt_ne : (mode2TrajDen b c q₁ q₂).eval t ≠ 0 := hD_pos.ne'
  have hD_p : (mode2TrajDen b c q₁ q₂).eval t =
      (mode2TrajP0 b c q₁ q₂).eval t ^ 2 + (mode2TrajP3 b c q₁ q₂).eval t ^ 2 := by
    simp [mode2TrajDen_def]
  have hp_ne : (mode2TrajP0 b c q₁ q₂).eval t ^ 2 + (mode2TrajP3 b c q₁ q₂).eval t ^ 2 ≠ 0 := by
    rwa [← hD_p]
  have ht1_ne : t ^ 2 + 1 ≠ 0 := by positivity
  have hp_eq : (Quaternion.dualNumberEquiv
      (star (evalPoly (mode2DarbouxPoly b c) t * evalPoly (mode2RotPoly b c q₁ q₂) t))).fst =
      ⟨(t ^ 2 + 1) * (mode2TrajP0 b c q₁ q₂).eval t, 0, 0,
        (t ^ 2 + 1) * (mode2TrajP3 b c q₁ q₂).eval t⟩ := by
    simp only [evalPoly_mode2DarbouxPoly, evalPoly_mode2RotPoly, dqMk_mul, dqMk_star,
      fst_dualNumberEquiv_dqMk, mode2TrajP0_def, mode2TrajP3_def, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ext <;> simp <;> ring
  have hd_eq : (Quaternion.dualNumberEquiv
      (star (evalPoly (mode2DarbouxPoly b c) t * evalPoly (mode2RotPoly b c q₁ q₂) t))).snd =
      ⟨(b * t - c) * (mode2TrajP3 b c q₁ q₂).eval t, 0, 0,
        -(b * t - c) * (mode2TrajP0 b c q₁ q₂).eval t⟩ := by
    simp only [evalPoly_mode2DarbouxPoly, evalPoly_mode2RotPoly, dqMk_mul, dqMk_star,
      snd_dualNumberEquiv_dqMk, mode2TrajP0_def, mode2TrajP3_def, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ext <;> simp <;> ring
  have hnsq : normSq (Quaternion.dualNumberEquiv
      (star (evalPoly (mode2DarbouxPoly b c) t * evalPoly (mode2RotPoly b c q₁ q₂) t))).fst =
      (t ^ 2 + 1) ^ 2 *
        ((mode2TrajP0 b c q₁ q₂).eval t ^ 2 + (mode2TrajP3 b c q₁ q₂).eval t ^ 2) := by
    rw [hp_eq, normSq_def']; simp [sq]; ring
  have h0 :
      (((mode2TrajP0 b c q₁ q₂).eval t ^ 2 - (mode2TrajP3 b c q₁ q₂).eval t ^ 2) * x 0 -
          2 * (mode2TrajP0 b c q₁ q₂).eval t * (mode2TrajP3 b c q₁ q₂).eval t * x 1) /
        ((mode2TrajP0 b c q₁ q₂).eval t ^ 2 + (mode2TrajP3 b c q₁ q₂).eval t ^ 2) =
      (mode2TrajNum0 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t := by
    simp only [mode2TrajNum0_def, hD_p, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_C]
  have h1 :
      (2 * (mode2TrajP0 b c q₁ q₂).eval t * (mode2TrajP3 b c q₁ q₂).eval t * x 0 +
          ((mode2TrajP0 b c q₁ q₂).eval t ^ 2 - (mode2TrajP3 b c q₁ q₂).eval t ^ 2) * x 1) /
        ((mode2TrajP0 b c q₁ q₂).eval t ^ 2 + (mode2TrajP3 b c q₁ q₂).eval t ^ 2) =
      (mode2TrajNum1 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t := by
    simp only [mode2TrajNum1_def, hD_p, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_C]
  have h2 :
      x 2 + 2 * (b * t - c) / (t ^ 2 + 1) =
        (mode2TrajNum2 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t := by
    rw [eq_div_iff hDt_ne, mode2TrajNum2_def]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C]
    have hdiv : ∀ r : ℝ,
        2 * (b * t - c) / (t ^ 2 + 1) * ((b ^ 2 + c ^ 2) * (t ^ 2 + 1) * r) =
          2 * (b ^ 2 + c ^ 2) * (b * t - c) * r := fun r => by field_simp [ht1_ne]
    rw [add_mul, mul_comm (x 2), mode2TrajDen_eval, hdiv]
  rw [studyActAffine_def, hnsq, hp_eq, hd_eq, studyActAffine_z_form ht1_ne hp_ne x, h0, h1, h2]

private lemma mode2Traj_no_common_complex_root {b c q₁ q₂ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (z : ℂ)
    (hp0 : Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) = 0) :
    Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ≠ 0 := by
  intro hp3
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hsum_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by positivity
  have hbc_c : (b : ℂ) ^ 2 + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hbc_pos.ne'
  have hsum_c : (b : ℂ) ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := by
    exact_mod_cast hsum_pos.ne'
  have hgen_c : (b : ℂ) ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0 := by
    exact_mod_cast hgen
  simp only [mode2TrajP0_def, mode2TrajP3_def, map_add, map_sub, map_neg, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap] at hp0 hp3
  push_cast at hp0 hp3
  by_cases hz : z ^ 2 + 1 = 0
  · have hz2 : z ^ 2 = -1 := by linear_combination hz
    rw [hz2] at hp0 hp3
    have hp0_fac :
        4 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * ((b : ℂ) * z - c) * ((c : ℂ) * z + b) = 0 := by
      linear_combination hp0
    have hprod : ((b : ℂ) * z - c) * ((c : ℂ) * z + b) = 0 := by
      have h1 := (mul_eq_zero.mp (by rwa [mul_assoc] at hp0_fac)).resolve_left
        (mul_ne_zero (by norm_num) hbc_c)
      exact h1
    rcases mul_eq_zero.mp hprod with hbz | hcz
    · have hcz2 : 2 * ((c : ℂ) * z + b) ^ 2 *
          ((b : ℂ) ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) = 0 := by
        linear_combination hp3 +
          2 * ((b : ℂ) * z - c) * ((b : ℂ) ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) * hbz
      have hcz : (c : ℂ) * z + b = 0 := by
        have hsq := (mul_eq_zero.mp (mul_eq_zero.mp hcz2 |>.resolve_right hsum_c)).resolve_left
          two_ne_zero
        exact sq_eq_zero_iff.mp hsq
      exact hbc_c (by linear_combination -(c : ℂ) * hbz + (b : ℂ) * hcz)
    · have hbz2 : -2 * ((b : ℂ) * z - c) ^ 2 *
          ((b : ℂ) ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) = 0 := by
        linear_combination hp3 -
          2 * ((c : ℂ) * z + b) * ((b : ℂ) ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) * hcz
      have hbz : (b : ℂ) * z - c = 0 := by
        have hsq := (mul_eq_zero.mp (mul_eq_zero.mp hbz2 |>.resolve_right hgen_c)).resolve_left
          (by norm_num)
        exact sq_eq_zero_iff.mp hsq
      exact hbc_c (by linear_combination -(c : ℂ) * hbz + (b : ℂ) * hcz)
  · have ha0 : ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * (z ^ 2 + 1) *
        (-((b : ℂ) * z ^ 2 - 2 * c * z - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) = 0 := by
      linear_combination ((b : ℂ) * z - c) * hp0 + ((c : ℂ) * z + b) * hp3
    have ha3 : ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * (z ^ 2 + 1) *
        (((c : ℂ) * z ^ 2 + 2 * b * z - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) = 0 := by
      linear_combination ((c : ℂ) * z + b) * hp0 - ((b : ℂ) * z - c) * hp3
    have hf1 : (b : ℂ) * z ^ 2 - 2 * c * z - b = 0 := by
      have ha0' := (mul_eq_zero.mp ha0).resolve_left (mul_ne_zero hbc_c hz)
      exact neg_eq_zero.mp ((mul_eq_zero.mp ha0').resolve_right hsum_c)
    have hf2 : (c : ℂ) * z ^ 2 + 2 * b * z - c = 0 := by
      have ha3' := (mul_eq_zero.mp ha3).resolve_left (mul_ne_zero hbc_c hz)
      exact (mul_eq_zero.mp ha3').resolve_right hgen_c
    have hz0 : 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * z = 0 := by
      linear_combination -(c : ℂ) * hf1 + (b : ℂ) * hf2
    have hz_eq : z = 0 := (mul_eq_zero.mp hz0).resolve_left (mul_ne_zero two_ne_zero hbc_c)
    have h1 : ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) * (z ^ 2 - 1) = 0 := by
      linear_combination (b : ℂ) * hf1 + (c : ℂ) * hf2
    rw [hz_eq] at h1
    exact hbc_c (by linear_combination -h1)

/-- In the generic case `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0` (`b ≠ 0 ∨ c ≠ 0`), the Mode 2 coupler
motion traces rational trajectories of exact degree six: after cancelling `(t^2 + 1)^2` from the
Study norm, `mode2TrajDen` has `natDegree = 6` and is strictly positive on `ℝ`, all three
numerator polynomials have `natDegree ≤ 6` and represent `studyActAffine` everywhere, and for
every point off the third coordinate axis (`x 0 ≠ 0 ∨ x 1 ≠ 0`), both horizontal numerators are
coprime to `mode2TrajDen` in `Polynomial ℝ` and at least one has `natDegree = 6`. -/
theorem mode2_trajectory_degree_six {b c q₁ q₂ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) :
    (mode2TrajDen b c q₁ q₂).natDegree = 6 ∧
      (∀ t : ℝ, 0 < (mode2TrajDen b c q₁ q₂).eval t) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        (mode2TrajNum0 b c q₁ q₂ x).natDegree ≤ 6 ∧
          (mode2TrajNum1 b c q₁ q₂ x).natDegree ≤ 6 ∧
          (mode2TrajNum2 b c q₁ q₂ x).natDegree ≤ 6) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        studyActAffine
          (star (evalPoly (mode2DarbouxPoly b c) t * evalPoly (mode2RotPoly b c q₁ q₂) t)) x =
          !₂[(mode2TrajNum0 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t,
             (mode2TrajNum1 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t,
             (mode2TrajNum2 b c q₁ q₂ x).eval t / (mode2TrajDen b c q₁ q₂).eval t]) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x 0 ≠ 0 ∨ x 1 ≠ 0 →
        IsCoprime (mode2TrajNum0 b c q₁ q₂ x) (mode2TrajDen b c q₁ q₂) ∧
          IsCoprime (mode2TrajNum1 b c q₁ q₂ x) (mode2TrajDen b c q₁ q₂) ∧
          ((mode2TrajNum0 b c q₁ q₂ x).natDegree = 6 ∨
            (mode2TrajNum1 b c q₁ q₂ x).natDegree = 6)) := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hsum_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by positivity
  have hdeg_P0 : (mode2TrajP0 b c q₁ q₂).natDegree ≤ 3 := natDegree_mode2TrajP0_le b c q₁ q₂
  have hdeg_P3 : (mode2TrajP3 b c q₁ q₂).natDegree ≤ 3 := natDegree_mode2TrajP3_le b c q₁ q₂
  have hc3_P0 := coeff3_mode2TrajP0 b c q₁ q₂
  have hc3_P3 := coeff3_mode2TrajP3 b c q₁ q₂
  have hl_pos : 0 < (mode2TrajP0 b c q₁ q₂).coeff 3 ^ 2 +
      (mode2TrajP3 b c q₁ q₂).coeff 3 ^ 2 := by
    have hl_eq : (mode2TrajP0 b c q₁ q₂).coeff 3 ^ 2 + (mode2TrajP3 b c q₁ q₂).coeff 3 ^ 2 =
        (b ^ 2 + c ^ 2) *
          (b ^ 2 * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) ^ 2 +
            c ^ 2 * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) ^ 2) := by
      rw [hc3_P0, hc3_P3]; ring
    rw [hl_eq]
    refine mul_pos hbc_pos ?_
    rcases hbc with hb | hc
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero hsum_pos.ne')) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hgen))
  have hdeg_P0_sq : (mode2TrajP0 b c q₁ q₂ ^ 2).natDegree ≤ 6 :=
    Polynomial.natDegree_pow_le.trans (by omega)
  have hdeg_P3_sq : (mode2TrajP3 b c q₁ q₂ ^ 2).natDegree ≤ 6 :=
    Polynomial.natDegree_pow_le.trans (by omega)
  have hdeg_P0P3 : (mode2TrajP0 b c q₁ q₂ * mode2TrajP3 b c q₁ q₂).natDegree ≤ 6 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have hdeg_D_le : (mode2TrajDen b c q₁ q₂).natDegree ≤ 6 := by
    rw [mode2TrajDen_def]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hdeg_P0_sq hdeg_P3_sq)
  have hc6_D : (mode2TrajDen b c q₁ q₂).coeff 6 =
      (mode2TrajP0 b c q₁ q₂).coeff 3 ^ 2 + (mode2TrajP3 b c q₁ q₂).coeff 3 ^ 2 := by
    rw [mode2TrajDen_def, Polynomial.coeff_add, sq, sq,
      coeff6_mul_of_le3 hdeg_P0 hdeg_P0, coeff6_mul_of_le3 hdeg_P3 hdeg_P3, ← sq, ← sq]
  have hdeg_D : (mode2TrajDen b c q₁ q₂).natDegree = 6 :=
    le_antisymm hdeg_D_le (Polynomial.le_natDegree_of_ne_zero (by rw [hc6_D]; exact hl_pos.ne'))
  have hD_ne : mode2TrajDen b c q₁ q₂ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_D; norm_num at hdeg_D
  have hD_pos : ∀ t : ℝ, 0 < (mode2TrajDen b c q₁ q₂).eval t := fun t => by
    rw [mode2TrajDen_eval]
    exact mul_pos (mul_pos hbc_pos (by positivity)) (mode2Rot_normSq_pos hbc hgen t)
  have hdeg_nums : ∀ x : EuclideanSpace ℝ (Fin 3),
      (mode2TrajNum0 b c q₁ q₂ x).natDegree ≤ 6 ∧
        (mode2TrajNum1 b c q₁ q₂ x).natDegree ≤ 6 ∧
        (mode2TrajNum2 b c q₁ q₂ x).natDegree ≤ 6 := by
    intro x
    have hdiff_le : (mode2TrajP0 b c q₁ q₂ ^ 2 - mode2TrajP3 b c q₁ q₂ ^ 2).natDegree ≤ 6 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_P0_sq hdeg_P3_sq)
    have h2prod_le : (2 * mode2TrajP0 b c q₁ q₂ * mode2TrajP3 b c q₁ q₂).natDegree ≤ 6 := by
      rw [mul_assoc, two_mul]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le hdeg_P0P3 hdeg_P0P3)
    have hN0_le : (mode2TrajNum0 b c q₁ q₂ x).natDegree ≤ 6 := by
      rw [mode2TrajNum0_def]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_mul_C_le _ _).trans hdiff_le)
          ((Polynomial.natDegree_mul_C_le _ _).trans h2prod_le))
    have hN1_le : (mode2TrajNum1 b c q₁ q₂ x).natDegree ≤ 6 := by
      rw [mode2TrajNum1_def]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_mul_C_le _ _).trans h2prod_le)
          ((Polynomial.natDegree_mul_C_le _ _).trans hdiff_le))
    have hN2_le : (mode2TrajNum2 b c q₁ q₂ x).natDegree ≤ 6 := by
      have hq1_le :
          ((-(C b * X ^ 2 - C (2 * c) * X - C b) *
              C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) ^ 2).natDegree ≤ 4 := by
        refine Polynomial.natDegree_pow_le.trans ?_
        have h : (-(C b * X ^ 2 - C (2 * c) * X - C b) *
            C (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)).natDegree ≤ 2 := by
          refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
          rw [Polynomial.natDegree_neg]
          exact natDegree_quad_sub_le b (2 * c) b
        omega
      have hq2_le :
          (((C c * X ^ 2 + C (2 * b) * X - C c) *
              C (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) ^ 2).natDegree ≤ 4 := by
        refine Polynomial.natDegree_pow_le.trans ?_
        have h := (Polynomial.natDegree_mul_C_le
            (C c * X ^ 2 + C (2 * b) * X - C c)
            (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)).trans
          (natDegree_quad_add_sub_le c (2 * b) c)
        omega
      have hR_sq_le := (Polynomial.natDegree_add_le _ _).trans (max_le hq1_le hq2_le)
      have h1_le : (C (b ^ 2 + c ^ 2) * (C b * X - C c)).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_linear_sub_le b c)
      have hlin_le : (2 * C (b ^ 2 + c ^ 2) * (C b * X - C c)).natDegree ≤ 1 := by
        rw [mul_assoc, two_mul]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le h1_le h1_le)
      have hterm_le := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hlin_le hR_sq_le)
      rw [mode2TrajNum2_def]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_mul_C_le _ _).trans hdeg_D_le) (hterm_le.trans (by omega)))
    exact ⟨hN0_le, hN1_le, hN2_le⟩
  refine ⟨hdeg_D, hD_pos, hdeg_nums, studyActAffine_mode2 hbc hgen, fun x hx => ?_⟩
  have hx_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := sq_add_sq_pos_of_or_ne_zero hx
  have hx_c : ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hx_pos.ne'
  have hp3_ne_of_D : ∀ z : ℂ,
      Polynomial.aeval z (mode2TrajDen b c q₁ q₂) = 0 →
        Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ≠ 0 := by
    intro z hzD h0
    have hd0 : Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) ^ 2 +
        Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ^ 2 = 0 := by
      simpa [mode2TrajDen_def, map_add, map_pow] using hzD
    rw [h0] at hd0; norm_num at hd0
    exact mode2Traj_no_common_complex_root hbc hgen z hd0 h0
  have hcop0 : IsCoprime (mode2TrajNum0 b c q₁ q₂ x) (mode2TrajDen b c q₁ q₂) := by
    refine isCoprime_of_no_common_complex_root hD_ne fun z hzD hzN0 => ?_
    have hp3_ne := hp3_ne_of_D z hzD
    have hd0 : Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) ^ 2 +
        Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ^ 2 = 0 := by
      simpa [mode2TrajDen_def, map_add, map_pow] using hzD
    have hn0 : (Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) ^ 2 -
          Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ^ 2) * (x 0 : ℂ) -
        2 * Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) *
          Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) * (x 1 : ℂ) = 0 := by
      simpa [mode2TrajNum0_def, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_C,
        Complex.coe_algebraMap] using hzN0
    have hcontra : 2 * Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ^ 3 *
        ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2) = 0 := by
      linear_combination
        -(Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) * (x 0 : ℂ) -
            Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) * (x 1 : ℂ)) * hn0 +
        ((x 0 : ℂ) * (Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) * (x 0 : ℂ) -
            Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) * (x 1 : ℂ)) +
          2 * Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) * (x 1 : ℂ) ^ 2) * hd0
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hp3_ne)) hx_c hcontra
  have hcop1 : IsCoprime (mode2TrajNum1 b c q₁ q₂ x) (mode2TrajDen b c q₁ q₂) := by
    refine isCoprime_of_no_common_complex_root hD_ne fun z hzD hzN1 => ?_
    have hp3_ne := hp3_ne_of_D z hzD
    have hd0 : Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) ^ 2 +
        Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ^ 2 = 0 := by
      simpa [mode2TrajDen_def, map_add, map_pow] using hzD
    have hn1 : 2 * Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) *
          Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) * (x 0 : ℂ) +
        (Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) ^ 2 -
          Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ^ 2) * (x 1 : ℂ) = 0 := by
      simpa [mode2TrajNum1_def, map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_C,
        Complex.coe_algebraMap] using hzN1
    have hcontra : 2 * Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) ^ 3 *
        ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2) = 0 := by
      linear_combination
        -(Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) * (x 0 : ℂ) +
            Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) * (x 1 : ℂ)) * hn1 +
        ((x 1 : ℂ) * (Polynomial.aeval z (mode2TrajP0 b c q₁ q₂) * (x 0 : ℂ) +
            Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) * (x 1 : ℂ)) +
          2 * Polynomial.aeval z (mode2TrajP3 b c q₁ q₂) * (x 0 : ℂ) ^ 2) * hd0
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hp3_ne)) hx_c hcontra
  have hdeg6_or :
      (mode2TrajNum0 b c q₁ q₂ x).natDegree = 6 ∨ (mode2TrajNum1 b c q₁ q₂ x).natDegree = 6 := by
    obtain ⟨hN0_le, hN1_le, -⟩ := hdeg_nums x
    have hcN0 : (mode2TrajNum0 b c q₁ q₂ x).coeff 6 =
        ((mode2TrajP0 b c q₁ q₂).coeff 3 ^ 2 - (mode2TrajP3 b c q₁ q₂).coeff 3 ^ 2) * x 0 -
          2 * (mode2TrajP0 b c q₁ q₂).coeff 3 * (mode2TrajP3 b c q₁ q₂).coeff 3 * x 1 := by
      rw [mode2TrajNum0_def, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
        Polynomial.coeff_sub, sq, sq, coeff6_mul_of_le3 hdeg_P0 hdeg_P0,
        coeff6_mul_of_le3 hdeg_P3 hdeg_P3, mul_assoc 2, two_mul, Polynomial.coeff_add,
        coeff6_mul_of_le3 hdeg_P0 hdeg_P3]
      ring
    have hcN1 : (mode2TrajNum1 b c q₁ q₂ x).coeff 6 =
        2 * (mode2TrajP0 b c q₁ q₂).coeff 3 * (mode2TrajP3 b c q₁ q₂).coeff 3 * x 0 +
          ((mode2TrajP0 b c q₁ q₂).coeff 3 ^ 2 - (mode2TrajP3 b c q₁ q₂).coeff 3 ^ 2) * x 1 := by
      rw [mode2TrajNum1_def, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
        Polynomial.coeff_sub, sq, sq, coeff6_mul_of_le3 hdeg_P0 hdeg_P0,
        coeff6_mul_of_le3 hdeg_P3 hdeg_P3, mul_assoc 2, two_mul, Polynomial.coeff_add,
        coeff6_mul_of_le3 hdeg_P0 hdeg_P3]
      ring
    have hc_pos : 0 < (mode2TrajNum0 b c q₁ q₂ x).coeff 6 ^ 2 +
        (mode2TrajNum1 b c q₁ q₂ x).coeff 6 ^ 2 := by
      have hid : (mode2TrajNum0 b c q₁ q₂ x).coeff 6 ^ 2 +
          (mode2TrajNum1 b c q₁ q₂ x).coeff 6 ^ 2 =
          ((mode2TrajP0 b c q₁ q₂).coeff 3 ^ 2 + (mode2TrajP3 b c q₁ q₂).coeff 3 ^ 2) ^ 2 *
            (x 0 ^ 2 + x 1 ^ 2) := by
        rw [hcN0, hcN1]; ring
      rw [hid]; exact mul_pos (sq_pos_of_ne_zero hl_pos.ne') hx_pos
    by_cases h0 : (mode2TrajNum0 b c q₁ q₂ x).coeff 6 ≠ 0
    · exact Or.inl (le_antisymm hN0_le (Polynomial.le_natDegree_of_ne_zero h0))
    · push Not at h0
      have h1 : (mode2TrajNum1 b c q₁ q₂ x).coeff 6 ≠ 0 := by
        intro h10; rw [h0, h10] at hc_pos; norm_num at hc_pos
      exact Or.inr (le_antisymm hN1_le (Polynomial.le_natDegree_of_ne_zero h1))
  exact ⟨hcop0, hcop1, hdeg6_or⟩

end Papers.arxiv_2307_16546
