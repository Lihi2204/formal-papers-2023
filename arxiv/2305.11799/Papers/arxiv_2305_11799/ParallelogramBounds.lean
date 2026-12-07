module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v4), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11799.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Parallelogram Spectral Bound Quantities `λ±` and `η±`

Defines the cosinoidal and affine eigenvalue bound quantities `λ±(P)` and `η±(P)` from Theorem 3.1
of Corentin Léna and Jonathan Rohleder, *"Estimates for the lowest Neumann eigenvalues of
parallelograms and domains of constant width"* (`arXiv:2305.11799v4`), together with their basic
positivity, ordering, mean, and rectangular specialization identities, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.lambdaPlus`, `lambdaMinus`: cosinoidal eigenvalue bounds
  `λ±` from Theorem 3.1 (`\label{thm:parallel}`, `main.tex:445-447`).
* `Papers.arxiv_2305_11799.etaPlus`, `etaMinus`: affine trial eigenvalue bounds
  `η±` from Theorem 3.1 (`\label{thm:parallel}`, `main.tex:449-451`).

## Source correspondence

Corresponds to the bound definitions in Theorem 3.1 (`\label{thm:parallel}`,
`main.tex:443-451`) of `main.tex` (`arXiv:2305.11799v4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open scoped Real

/-! ### Spectral Bound Quantities `λ±` and `η±` -/

section BoundDefinitions

/-- Upper cosinoidal eigenvalue bound quantity
`λ₊(P) = (π² / (2 |P|²)) (ℓ₁² + ℓ₂² + √((ℓ₁² - ℓ₂²)² + (256 / π⁴) ℓ₁² ℓ₂² cos² φ))`. -/
def lambdaPlus (P : Parallelogram) : ℝ :=
  (Real.pi ^ 2 / (2 * P.area ^ 2)) * (P.side1 ^ 2 + P.side2 ^ 2 +
    Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2))

/-- Definitional unfolding of `lambdaPlus`. -/
theorem lambdaPlus_def (P : Parallelogram) : lambdaPlus P =
    (Real.pi ^ 2 / (2 * P.area ^ 2)) * (P.side1 ^ 2 + P.side2 ^ 2 +
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) := by exact rfl

@[simp] theorem lambdaPlus_apply (P : Parallelogram) : lambdaPlus P =
    (Real.pi ^ 2 / (2 * P.area ^ 2)) * (P.side1 ^ 2 + P.side2 ^ 2 +
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) := by exact rfl

/-- Lower cosinoidal eigenvalue bound quantity
`λ₋(P) = (π² / (2 |P|²)) (ℓ₁² + ℓ₂² - √((ℓ₁² - ℓ₂²)² + (256 / π⁴) ℓ₁² ℓ₂² cos² φ))`. -/
def lambdaMinus (P : Parallelogram) : ℝ :=
  (Real.pi ^ 2 / (2 * P.area ^ 2)) * (P.side1 ^ 2 + P.side2 ^ 2 -
    Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2))

/-- Definitional unfolding of `lambdaMinus`. -/
theorem lambdaMinus_def (P : Parallelogram) : lambdaMinus P =
    (Real.pi ^ 2 / (2 * P.area ^ 2)) * (P.side1 ^ 2 + P.side2 ^ 2 -
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) := by exact rfl

@[simp] theorem lambdaMinus_apply (P : Parallelogram) : lambdaMinus P =
    (Real.pi ^ 2 / (2 * P.area ^ 2)) * (P.side1 ^ 2 + P.side2 ^ 2 -
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) := by exact rfl

/-- Upper affine eigenvalue bound quantity
`η₊(P) = (6 / |P|²) (ℓ₁² + ℓ₂² + √((ℓ₁² - ℓ₂²)² + 4 ℓ₁² ℓ₂² cos² φ))`. -/
def etaPlus (P : Parallelogram) : ℝ :=
  (6 / P.area ^ 2) * (P.side1 ^ 2 + P.side2 ^ 2 +
    Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2))

/-- Definitional unfolding of `etaPlus`. -/
theorem etaPlus_def (P : Parallelogram) : etaPlus P =
    (6 / P.area ^ 2) * (P.side1 ^ 2 + P.side2 ^ 2 +
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) := by exact rfl

@[simp] theorem etaPlus_apply (P : Parallelogram) : etaPlus P =
    (6 / P.area ^ 2) * (P.side1 ^ 2 + P.side2 ^ 2 +
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) := by exact rfl

/-- Lower affine eigenvalue bound quantity
`η₋(P) = (6 / |P|²) (ℓ₁² + ℓ₂² - √((ℓ₁² - ℓ₂²)² + 4 ℓ₁² ℓ₂² cos² φ))`. -/
def etaMinus (P : Parallelogram) : ℝ :=
  (6 / P.area ^ 2) * (P.side1 ^ 2 + P.side2 ^ 2 -
    Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2))

/-- Definitional unfolding of `etaMinus`. -/
theorem etaMinus_def (P : Parallelogram) : etaMinus P =
    (6 / P.area ^ 2) * (P.side1 ^ 2 + P.side2 ^ 2 -
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) := by exact rfl

@[simp] theorem etaMinus_apply (P : Parallelogram) : etaMinus P =
    (6 / P.area ^ 2) * (P.side1 ^ 2 + P.side2 ^ 2 -
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) := by exact rfl

/-- Numerical bound `π⁴ > 64` (used in `256 / π⁴ < 4`). -/
theorem pi_pow_four_gt_64 : (64 : ℝ) < Real.pi ^ 4 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  nlinarith

/-- Numerical bound `π² < 12`. -/
theorem pi_sq_lt_12 : Real.pi ^ 2 < 12 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2; have := Real.pi_pos; nlinarith

/-- For every nondegenerate parallelogram `P`, `cos² φ < 1`. -/
theorem cos_angle_sq_lt_one (P : Parallelogram) : Real.cos P.angle ^ 2 < 1 := by
  have hsin_pos : 0 < Real.sin P.angle :=
    pos_of_mul_pos_right (P.area_eq_mul_sin_angle ▸ P.area_pos)
      (mul_nonneg P.side1_pos.le P.side2_pos.le)
  linarith [Real.sin_sq_add_cos_sq P.angle, sq_pos_of_pos hsin_pos]

/-- Positivity `η₋(P) > 0` for every parallelogram `P`. -/
theorem etaMinus_pos (P : Parallelogram) : 0 < etaMinus P := by
  rw [etaMinus_apply]
  have h12 : 0 < P.side1 ^ 2 * P.side2 ^ 2 := mul_pos (sq_pos_of_pos P.side1_pos)
    (sq_pos_of_pos P.side2_pos)
  have hrad_lt : (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 < (P.side1 ^ 2 + P.side2 ^ 2) ^ 2 := by
    have hcos := cos_angle_sq_lt_one P
    have : 4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 <
        4 * P.side1 ^ 2 * P.side2 ^ 2 := by nlinarith
    linarith [show (P.side1 ^ 2 + P.side2 ^ 2) ^ 2 =
      (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 + 4 * P.side1 ^ 2 * P.side2 ^ 2 by ring]
  have hsqrt : Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2) < P.side1 ^ 2 + P.side2 ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ P.side1 ^ 2 + P.side2 ^ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) hrad_lt
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos P.area_pos)) (sub_pos.mpr hsqrt)

/-- Positivity `λ₋(P) > 0` for every parallelogram `P`. -/
theorem lambdaMinus_pos (P : Parallelogram) : 0 < lambdaMinus P := by
  rw [lambdaMinus_apply]
  have h256 : 256 / Real.pi ^ 4 < 4 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [pi_pow_four_gt_64]
  have h12 : 0 < P.side1 ^ 2 * P.side2 ^ 2 := mul_pos (sq_pos_of_pos P.side1_pos)
    (sq_pos_of_pos P.side2_pos)
  have hstep1 : (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 ≤
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [cos_angle_sq_lt_one P]) (by positivity)
  have hrad_lt : (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 <
      (P.side1 ^ 2 + P.side2 ^ 2) ^ 2 := by
    have : (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 < 4 * P.side1 ^ 2 * P.side2 ^ 2 := by
      nlinarith
    linarith [show (P.side1 ^ 2 + P.side2 ^ 2) ^ 2 =
      (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 + 4 * P.side1 ^ 2 * P.side2 ^ 2 by ring]
  have hsqrt : Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2) <
      P.side1 ^ 2 + P.side2 ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ P.side1 ^ 2 + P.side2 ^ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) hrad_lt
  exact mul_pos (div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos zero_lt_two
    (sq_pos_of_pos P.area_pos))) (sub_pos.mpr hsqrt)

/-- Ordering `λ₋(P) ≤ λ₊(P)` for every parallelogram `P`. -/
theorem lambdaMinus_le_lambdaPlus (P : Parallelogram) : lambdaMinus P ≤ lambdaPlus P := by
  rw [lambdaMinus_apply, lambdaPlus_apply]
  have hcoef : 0 ≤ Real.pi ^ 2 / (2 * P.area ^ 2) := by positivity
  have hsqrt : 0 ≤ Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2) :=
    Real.sqrt_nonneg _
  nlinarith

/-- Arithmetic mean identity `(λ₋(P) + λ₊(P)) / 2 = (π² / |P|²) ((ℓ₁² + ℓ₂²) / 2)`. -/
theorem lambdaMinus_add_lambdaPlus_div_two (P : Parallelogram) :
    (lambdaMinus P + lambdaPlus P) / 2 =
      (Real.pi ^ 2 / P.area ^ 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / 2) := by
  rw [lambdaMinus_apply, lambdaPlus_apply]; ring

/-- For a rectangle `P`, `|P| = ℓ₁ ℓ₂`. -/
theorem area_eq_mul_of_isRectangle {P : Parallelogram} (hrect : P.IsRectangle) :
    P.area = P.side1 * P.side2 := by
  have hcos : Real.cos P.angle = 0 := (P.isRectangle_iff_cos_angle_eq_zero).mp hrect
  have hsin_nn : 0 ≤ Real.sin P.angle := by
    rw [P.angle_apply]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hsin1 : Real.sin P.angle = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq P.angle, show Real.cos P.angle ^ 2 = 0 by rw [hcos]; ring]
  rw [P.area_eq_mul_sin_angle, hsin1, mul_one]

/-- Explicit formulas for `λ₋(P)`, `λ₊(P)`, and `η₋(P)` when `P` is a rectangle. -/
theorem rect_bounds_eq {P : Parallelogram} (hrect : P.IsRectangle) :
    lambdaMinus P = Real.pi ^ 2 / (max P.side1 P.side2) ^ 2 ∧
      lambdaPlus P = Real.pi ^ 2 / (min P.side1 P.side2) ^ 2 ∧
      etaMinus P = 12 / (max P.side1 P.side2) ^ 2 := by
  have hcos : Real.cos P.angle = 0 := (P.isRectangle_iff_cos_angle_eq_zero).mp hrect
  have harea : P.area = P.side1 * P.side2 := area_eq_mul_of_isRectangle hrect
  have h1 := P.side1_pos.ne'; have h2 := P.side2_pos.ne'
  rw [lambdaMinus_apply, lambdaPlus_apply, etaMinus_apply, hcos, harea]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    Real.sqrt_sq_eq_abs]
  rcases le_total P.side1 P.side2 with hle | hle
  · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (by nlinarith [P.side1_pos, P.side2_pos])]
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [h1, h2]; ring)
  · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (by nlinarith [P.side1_pos, P.side2_pos])]
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [h1, h2]; ring)

end BoundDefinitions

end Papers.arxiv_2305_11799
