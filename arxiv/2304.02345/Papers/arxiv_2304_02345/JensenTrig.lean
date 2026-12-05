module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Angular Trigonometric Identities and Jensen-Type Entropy Estimate (`arxiv-2304.02345`)

Self-contained Lean 4 formalization of the angular trigonometric factor
`angularTrig α = 3 * Real.sin α ^ 2 - Real.cos α ^ 2`, its third-of-a-circle sum and
sum-of-squares identities, and the sharp logarithmic inequality from
`main.tex` (`arXiv:2304.02345`).

## Main declarations

* `Papers.arxiv_2304_02345.angularTrig`: the angular factor `3 * sin² α - cos² α`.
* `Papers.arxiv_2304_02345.angularTrig_def`,
  `Papers.arxiv_2304_02345.angularTrig_eq_sub_two_cos`,
  `Papers.arxiv_2304_02345.angularTrig_bounds`,
  `Papers.arxiv_2304_02345.abs_angularTrig_le_three`: double-angle identity and range bounds
  `[-1, 3]`.
* `Papers.arxiv_2304_02345.angularTrig_add_pi`,
  `Papers.arxiv_2304_02345.angularTrig_add_two_pi`: periodicity of `angularTrig`.
* `Papers.arxiv_2304_02345.sum_angularTrig_thirds`,
  `Papers.arxiv_2304_02345.angularTrig_add_thirds`,
  `Papers.arxiv_2304_02345.sum_sq_angularTrig_thirds`: third-turn trigonometric sum and
  sum-of-squares identities.
* `Papers.arxiv_2304_02345.sum_angularTrig_mul_log_abs_le`,
  `Papers.arxiv_2304_02345.angularTrig_mul_log_abs_add_thirds_le`,
  `Papers.arxiv_2304_02345.angularTrig_mul_log_abs_add_thirds_eq_at_half_pi`: sharp logarithmic
  upper bound `3 * log 3` and equality witness at `α = π / 2`.

## Source correspondence

* `main.tex`:
  * Trigonometric sum identity (line 384): `Papers.arxiv_2304_02345.sum_angularTrig_thirds`,
    `Papers.arxiv_2304_02345.angularTrig_add_thirds`.
  * Equations `\label{aproperties}`: `Papers.arxiv_2304_02345.sum_angularTrig_thirds`,
    `Papers.arxiv_2304_02345.sum_sq_angularTrig_thirds`.
  * Lemma `\label{auxilliary4}`: `Papers.arxiv_2304_02345.sum_angularTrig_mul_log_abs_le`,
    `Papers.arxiv_2304_02345.angularTrig_mul_log_abs_add_thirds_le`,
    `Papers.arxiv_2304_02345.angularTrig_mul_log_abs_add_thirds_eq_at_half_pi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_02345

/-- Angular trigonometric weight `3 * sin² α - cos² α` arising in the second-order expansion
along the boundary of the cylinder. -/
noncomputable def angularTrig (α : ℝ) : ℝ :=
  3 * Real.sin α ^ 2 - Real.cos α ^ 2

/-- Definitional unfolding of `angularTrig`. -/
theorem angularTrig_def (α : ℝ) :
    angularTrig α = 3 * Real.sin α ^ 2 - Real.cos α ^ 2 :=
  rfl

/-- Double-angle identity `3 * sin² α - cos² α = 1 - 2 * cos (2 * α)`. -/
theorem angularTrig_eq_sub_two_cos (α : ℝ) :
    angularTrig α = 1 - 2 * Real.cos (2 * α) := by
  rw [angularTrig_def, Real.sin_sq, Real.cos_two_mul]
  ring

/-- `angularTrig` is `π`-periodic. -/
@[simp]
theorem angularTrig_add_pi (α : ℝ) : angularTrig (α + Real.pi) = angularTrig α := by
  rw [angularTrig_def, Real.sin_add_pi, Real.cos_add_pi, angularTrig_def]
  ring

/-- `angularTrig` is `2 * π`-periodic. -/
@[simp]
theorem angularTrig_add_two_pi (α : ℝ) : angularTrig (α + 2 * Real.pi) = angularTrig α := by
  rw [angularTrig_def, Real.sin_add_two_pi, Real.cos_add_two_pi, angularTrig_def]

/-- Range bounds `-1 ≤ angularTrig α ∧ angularTrig α ≤ 3` for all real `α`. -/
theorem angularTrig_bounds (α : ℝ) : -1 ≤ angularTrig α ∧ angularTrig α ≤ 3 := by
  rw [angularTrig_eq_sub_two_cos]
  have hlo : -1 ≤ Real.cos (2 * α) := Real.neg_one_le_cos (2 * α)
  have hhi : Real.cos (2 * α) ≤ 1 := Real.cos_le_one (2 * α)
  constructor <;> linarith

/-- Absolute value bound `|angularTrig α| ≤ 3` for all real `α`. -/
theorem abs_angularTrig_le_three (α : ℝ) : |angularTrig α| ≤ 3 := by
  obtain ⟨hlo, hhi⟩ := angularTrig_bounds α
  exact abs_le.mpr ⟨by linarith, hhi⟩

private lemma cos_add_thirds_sum (x : ℝ) :
    Real.cos x + Real.cos (x + 2 * Real.pi / 3) + Real.cos (x + 4 * Real.pi / 3) = 0 := by
  have h1 : x + 2 * Real.pi / 3 = x + Real.pi - Real.pi / 3 := by ring
  have h2 : x + 4 * Real.pi / 3 = x + Real.pi + Real.pi / 3 := by ring
  rw [h1, h2, Real.cos_sub (x + Real.pi) (Real.pi / 3),
    Real.cos_add (x + Real.pi) (Real.pi / 3), Real.cos_add_pi, Real.cos_pi_div_three]
  ring

private lemma cos_sq_add_thirds_sum (x : ℝ) :
    Real.cos x ^ 2 + Real.cos (x + 2 * Real.pi / 3) ^ 2 +
      Real.cos (x + 4 * Real.pi / 3) ^ 2 = 3 / 2 := by
  have h1 : x + 2 * Real.pi / 3 = x + Real.pi - Real.pi / 3 := by ring
  have h2 : x + 4 * Real.pi / 3 = x + Real.pi + Real.pi / 3 := by ring
  rw [h1, h2, Real.cos_sub (x + Real.pi) (Real.pi / 3),
    Real.cos_add (x + Real.pi) (Real.pi / 3), Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three]
  have halg : Real.cos x ^ 2 +
      (-Real.cos x * (1 / 2) + -Real.sin x * Real.sin (Real.pi / 3)) ^ 2 +
      (-Real.cos x * (1 / 2) - -Real.sin x * Real.sin (Real.pi / 3)) ^ 2 =
      3 / 2 * Real.cos x ^ 2 + 2 * Real.sin x ^ 2 * Real.sin (Real.pi / 3) ^ 2 := by ring
  rw [halg, Real.sq_sin_pi_div_three, Real.sin_sq x]
  ring

private lemma sum_Icc_one_three_eq {f : ℝ → ℝ} (hf : ∀ x, f (x + 2 * Real.pi) = f x)
    (α : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) 3, f (α + 2 * Real.pi * j / 3) =
      f α + f (α + 4 * Real.pi / 3) + f (α + 2 * Real.pi / 3) := by
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat]
  have h1 : α + 2 * Real.pi * 1 / 3 = α + 2 * Real.pi / 3 := by ring
  have h2 : α + 2 * Real.pi * 2 / 3 = α + 4 * Real.pi / 3 := by ring
  have h3 : α + 2 * Real.pi * 3 / 3 = α + 2 * Real.pi := by ring
  rw [h1, h2, h3, hf α]
  ring

private lemma angularTrig_thirds_cos (α : ℝ) :
    angularTrig α = 1 - 2 * Real.cos (2 * α) ∧
    angularTrig (α + 4 * Real.pi / 3) = 1 - 2 * Real.cos (2 * α + 2 * Real.pi / 3) ∧
    angularTrig (α + 2 * Real.pi / 3) = 1 - 2 * Real.cos (2 * α + 4 * Real.pi / 3) := by
  refine ⟨angularTrig_eq_sub_two_cos α, ?_, ?_⟩
  · rw [angularTrig_eq_sub_two_cos,
      show 2 * (α + 4 * Real.pi / 3) = 2 * α + 2 * Real.pi / 3 + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · rw [angularTrig_eq_sub_two_cos,
      show 2 * (α + 2 * Real.pi / 3) = 2 * α + 4 * Real.pi / 3 by ring]

/-- Explicit three-term third-turn sum identity for `angularTrig`. -/
theorem angularTrig_add_thirds (α : ℝ) :
    angularTrig α + angularTrig (α + 4 * Real.pi / 3) + angularTrig (α + 2 * Real.pi / 3) = 3 := by
  obtain ⟨h0, h4, h2⟩ := angularTrig_thirds_cos α
  rw [h0, h4, h2]
  linarith [cos_add_thirds_sum (2 * α)]

/-- Indexed third-turn sum identity `∑ j ∈ Icc 1 3, angularTrig (α + 2πj/3) = 3`. -/
theorem sum_angularTrig_thirds (α : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) 3, angularTrig (α + 2 * Real.pi * j / 3) = 3 := by
  rw [sum_Icc_one_three_eq angularTrig_add_two_pi α]
  exact angularTrig_add_thirds α

private lemma angularTrig_sq_add_thirds (α : ℝ) :
    (angularTrig α / 3) ^ 2 + (angularTrig (α + 4 * Real.pi / 3) / 3) ^ 2 +
      (angularTrig (α + 2 * Real.pi / 3) / 3) ^ 2 = 1 := by
  obtain ⟨h0, h4, h2⟩ := angularTrig_thirds_cos α
  rw [h0, h4, h2]
  have hsum := cos_add_thirds_sum (2 * α)
  have hsq := cos_sq_add_thirds_sum (2 * α)
  linarith [show ((1 - 2 * Real.cos (2 * α)) / 3) ^ 2 +
      ((1 - 2 * Real.cos (2 * α + 2 * Real.pi / 3)) / 3) ^ 2 +
      ((1 - 2 * Real.cos (2 * α + 4 * Real.pi / 3)) / 3) ^ 2 =
      1 / 3 - 4 / 9 * (Real.cos (2 * α) + Real.cos (2 * α + 2 * Real.pi / 3) +
        Real.cos (2 * α + 4 * Real.pi / 3)) +
      4 / 9 * (Real.cos (2 * α) ^ 2 + Real.cos (2 * α + 2 * Real.pi / 3) ^ 2 +
        Real.cos (2 * α + 4 * Real.pi / 3) ^ 2) by ring]

/-- Sum-of-squares identity `∑ j ∈ Icc 1 3, (angularTrig (α + 2πj/3) / 3)^2 = 1`. -/
theorem sum_sq_angularTrig_thirds (α : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) 3, (angularTrig (α + 2 * Real.pi * j / 3) / 3) ^ 2 = 1 := by
  have hper : ∀ x, (angularTrig (x + 2 * Real.pi) / 3) ^ 2 = (angularTrig x / 3) ^ 2 := by
    intro x
    rw [angularTrig_add_two_pi]
  rw [sum_Icc_one_three_eq (f := fun x ↦ (angularTrig x / 3) ^ 2) hper α]
  exact angularTrig_sq_add_thirds α

private lemma mul_log_abs_add_eq_zero_of_third_eq_zero {x y z : ℝ}
    (hsum : x + y + z = 1) (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hz : z = 0) :
    x * Real.log |x| + y * Real.log |y| + z * Real.log |z| = 0 := by
  subst hz
  have hxy : x * y = 0 := by nlinarith
  rcases mul_eq_zero.mp hxy with rfl | rfl
  · have hy : y = 1 := by linarith
    simp [hy]
  · have hx : x = 1 := by linarith
    simp [hx]

private lemma log_one_sub_eq {x y z : ℝ} (hsum : x + y + z = 1)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hy1 : y < 1) :
    Real.log (1 - y) = Real.log |x| + Real.log |z| - Real.log |y| := by
  have hy_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hxz : x * z = -(y * (1 - y)) := by
    have h1 : x + z = 1 - y := by linarith
    have h2 : x ^ 2 + z ^ 2 = 1 - y ^ 2 := by linarith
    nlinarith
  have habs : |x| * |z| = |y| * (1 - y) := by
    rw [← abs_mul, hxz, abs_neg, abs_mul, abs_of_pos hy_pos]
  have hlog : Real.log (|x| * |z|) = Real.log (|y| * (1 - y)) := by rw [habs]
  rw [Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hz),
    Real.log_mul (abs_ne_zero.mpr hy) hy_pos.ne'] at hlog
  linarith

private lemma mul_log_abs_add_le_zero {a₁ a₂ a₃ : ℝ}
    (hsum : a₁ + a₂ + a₃ = 1) (hsq : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1) :
    a₁ * Real.log |a₁| + a₂ * Real.log |a₂| + a₃ * Real.log |a₃| ≤ 0 := by
  by_cases ha₁ : a₁ = 0
  · have h := mul_log_abs_add_eq_zero_of_third_eq_zero
      (by linarith : a₂ + a₃ + a₁ = 1) (by linarith : a₂ ^ 2 + a₃ ^ 2 + a₁ ^ 2 = 1) ha₁
    linarith
  by_cases ha₂ : a₂ = 0
  · have h := mul_log_abs_add_eq_zero_of_third_eq_zero
      (by linarith : a₁ + a₃ + a₂ = 1) (by linarith : a₁ ^ 2 + a₃ ^ 2 + a₂ ^ 2 = 1) ha₂
    linarith
  by_cases ha₃ : a₃ = 0
  · exact le_of_eq (mul_log_abs_add_eq_zero_of_third_eq_zero hsum hsq ha₃)
  have hp₁ : 0 < a₁ ^ 2 := sq_pos_of_ne_zero ha₁
  have hp₂ : 0 < a₂ ^ 2 := sq_pos_of_ne_zero ha₂
  have hp₃ : 0 < a₃ ^ 2 := sq_pos_of_ne_zero ha₃
  have hlt₁ : a₁ < 1 := by nlinarith
  have hlt₂ : a₂ < 1 := by nlinarith
  have hlt₃ : a₃ < 1 := by nlinarith
  have hlog₂ : Real.log (1 - a₂) = Real.log |a₁| + Real.log |a₃| - Real.log |a₂| :=
    log_one_sub_eq hsum hsq ha₁ ha₂ ha₃ hlt₂
  have hlog₃ : Real.log (1 - a₃) = Real.log |a₂| + Real.log |a₁| - Real.log |a₃| :=
    log_one_sub_eq (by linarith) (by linarith) ha₂ ha₃ ha₁ hlt₃
  have hlog₁ : Real.log (1 - a₁) = Real.log |a₃| + Real.log |a₂| - Real.log |a₁| :=
    log_one_sub_eq (by linarith) (by linarith) ha₃ ha₁ ha₂ hlt₁
  let b₁ : ℝ := (1 - a₂) / 2
  let b₂ : ℝ := (1 - a₃) / 2
  let b₃ : ℝ := (1 - a₁) / 2
  have hb₁ : 0 ≤ b₁ := by dsimp [b₁]; linarith
  have hb₂ : 0 ≤ b₂ := by dsimp [b₂]; linarith
  have hb₃ : 0 ≤ b₃ := by dsimp [b₃]; linarith
  have hid :
      a₁ * Real.log |a₁| + a₂ * Real.log |a₂| + a₃ * Real.log |a₃| =
        b₁ * Real.log (1 - a₂) + b₂ * Real.log (1 - a₃) + b₃ * Real.log (1 - a₁) := by
    rw [hlog₁, hlog₂, hlog₃]
    have hc1 : b₁ + b₂ - b₃ = a₁ := by dsimp [b₁, b₂, b₃]; linarith
    have hc2 : -b₁ + b₂ + b₃ = a₂ := by dsimp [b₁, b₂, b₃]; linarith
    have hc3 : b₁ - b₂ + b₃ = a₃ := by dsimp [b₁, b₂, b₃]; linarith
    rw [← hc1, ← hc2, ← hc3]
    ring
  have hineq₁ : b₃ * Real.log (1 - a₁) ≤ b₃ * (-a₁) :=
    mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (sub_pos.mpr hlt₁)).trans_eq (by ring)) hb₃
  have hineq₂ : b₁ * Real.log (1 - a₂) ≤ b₁ * (-a₂) :=
    mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (sub_pos.mpr hlt₂)).trans_eq (by ring)) hb₁
  have hineq₃ : b₂ * Real.log (1 - a₃) ≤ b₂ * (-a₃) :=
    mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (sub_pos.mpr hlt₃)).trans_eq (by ring)) hb₂
  have hrhs : b₁ * (-a₂) + b₂ * (-a₃) + b₃ * (-a₁) = 0 := by
    dsimp [b₁, b₂, b₃]
    linarith
  linarith

private lemma three_mul_log_abs_three_mul (u : ℝ) :
    3 * u * Real.log |3 * u| = 3 * u * Real.log 3 + 3 * (u * Real.log |u|) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.log_mul (by norm_num) (abs_ne_zero.mpr hu)]
    ring

/-- Sharp logarithmic inequality for the third-turn translates of `angularTrig` in explicit
three-term form. -/
theorem angularTrig_mul_log_abs_add_thirds_le (α : ℝ) :
    angularTrig α * Real.log |angularTrig α| +
      angularTrig (α + 4 * Real.pi / 3) * Real.log |angularTrig (α + 4 * Real.pi / 3)| +
      angularTrig (α + 2 * Real.pi / 3) * Real.log |angularTrig (α + 2 * Real.pi / 3)| ≤
      3 * Real.log 3 := by
  let a₁ : ℝ := angularTrig α / 3
  let a₂ : ℝ := angularTrig (α + 4 * Real.pi / 3) / 3
  let a₃ : ℝ := angularTrig (α + 2 * Real.pi / 3) / 3
  have hsum : a₁ + a₂ + a₃ = 1 := by
    dsimp [a₁, a₂, a₃]
    linarith [angularTrig_add_thirds α]
  have hsq : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1 := angularTrig_sq_add_thirds α
  have he₁ : angularTrig α = 3 * a₁ := by dsimp [a₁]; ring
  have he₂ : angularTrig (α + 4 * Real.pi / 3) = 3 * a₂ := by dsimp [a₂]; ring
  have he₃ : angularTrig (α + 2 * Real.pi / 3) = 3 * a₃ := by dsimp [a₃]; ring
  rw [he₁, he₂, he₃, three_mul_log_abs_three_mul, three_mul_log_abs_three_mul,
    three_mul_log_abs_three_mul]
  have hle := mul_log_abs_add_le_zero hsum hsq
  linarith [show (3 * a₁ * Real.log 3 + 3 * (a₁ * Real.log |a₁|)) +
      (3 * a₂ * Real.log 3 + 3 * (a₂ * Real.log |a₂|)) +
      (3 * a₃ * Real.log 3 + 3 * (a₃ * Real.log |a₃|)) =
      3 * (a₁ + a₂ + a₃) * Real.log 3 +
        3 * (a₁ * Real.log |a₁| + a₂ * Real.log |a₂| + a₃ * Real.log |a₃|) by ring,
    show 3 * (a₁ + a₂ + a₃) * Real.log 3 = 3 * Real.log 3 by rw [hsum]; ring]

/-- Sharp logarithmic inequality for the third-turn translates of `angularTrig` in indexed
`Finset.Icc 1 3` form. -/
theorem sum_angularTrig_mul_log_abs_le (α : ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) 3,
      angularTrig (α + 2 * Real.pi * j / 3) *
        Real.log |angularTrig (α + 2 * Real.pi * j / 3)| ≤ 3 * Real.log 3 := by
  have hper : ∀ x, angularTrig (x + 2 * Real.pi) * Real.log |angularTrig (x + 2 * Real.pi)| =
      angularTrig x * Real.log |angularTrig x| := by
    intro x
    rw [angularTrig_add_two_pi]
  rw [sum_Icc_one_three_eq (f := fun x ↦ angularTrig x * Real.log |angularTrig x|) hper α]
  exact angularTrig_mul_log_abs_add_thirds_le α

/-- Sharpness witness: equality holds in `angularTrig_mul_log_abs_add_thirds_le` at
`α = Real.pi / 2`. -/
theorem angularTrig_mul_log_abs_add_thirds_eq_at_half_pi :
    angularTrig (Real.pi / 2) * Real.log |angularTrig (Real.pi / 2)| +
      angularTrig (Real.pi / 2 + 4 * Real.pi / 3) *
        Real.log |angularTrig (Real.pi / 2 + 4 * Real.pi / 3)| +
      angularTrig (Real.pi / 2 + 2 * Real.pi / 3) *
        Real.log |angularTrig (Real.pi / 2 + 2 * Real.pi / 3)| =
      3 * Real.log 3 := by
  have h0 : angularTrig (Real.pi / 2) = 3 := by
    rw [angularTrig_eq_sub_two_cos, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    norm_num
  have h4 : angularTrig (Real.pi / 2 + 4 * Real.pi / 3) = 0 := by
    rw [angularTrig_eq_sub_two_cos,
      show 2 * (Real.pi / 2 + 4 * Real.pi / 3) =
        (-(Real.pi / 3) + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]
    norm_num
  have h2 : angularTrig (Real.pi / 2 + 2 * Real.pi / 3) = 0 := by
    rw [angularTrig_eq_sub_two_cos,
      show 2 * (Real.pi / 2 + 2 * Real.pi / 3) = Real.pi / 3 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_three]
    norm_num
  rw [h0, h4, h2]
  norm_num

end Papers.arxiv_2304_02345
