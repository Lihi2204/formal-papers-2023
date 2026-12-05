module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, "An Accelerated Lyapunov
   Function for Polyak's Heavy-Ball on Convex Quadratics", arXiv:2301.05799 (v1),
   https://arxiv.org/abs/2301.05799. Original paper copyright (c) 2023 Antonio Orvieto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_05799.QuadraticsAndAlgorithms

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Generalized Heavy-Ball (`HB_r`) Lyapunov Function and `O(1/k^2)` Quadratic Acceleration

Formalization of Section 3 (`\label{sec:gener_quadratic}`, and `\label{thm:proof_quadratic}`) of
Antonio Orvieto, *An Accelerated Lyapunov Function for Polyak's Heavy-Ball on Convex Quadratics*
(`arXiv:2301.05799v1`), formalized under standard Lean axioms inside `Papers.arxiv_2301_05799`.

## Main declarations

* **Lyapunov function and splitting**: `hbrLyapunovV11`, `hbrLyapunovV2`, `hbrLyapunovV12`,
  `hbrLyapunovV1`, `hbrLyapunov` (each with `_def` and `@[simp, grind =] _apply` APIs),
  `hbrLyapunov_eq_of_ne_zero`, `hbrLyapunov_eq_v1_add_v2`, `hbrLyapunov_eq_v11_add_v12_add_v2`.
* **Step-difference lemmata**: `hbrLyapunovV2_step_sub`, `hbrLyapunovV2_step_sub_of_two_le`,
  `hbrLyapunovV1_quadObj_eq`, `hbrLyapunovV1_quadObj_step_sub`.
* **Quadratic decrease, nonnegativity, and `O(1/k^2)` rate**: `hbrLyapunov_quadObj_step_sub`,
  `hbrLyapunov_quadObj_step_sub_nonpos_of_posSemidef`, `hbrLyapunov_quadObj_step_sub_nonpos`,
  `hbrLyapunov_quadObj_le_zero`, `hbrLyapunov_quadObj_eq_scaled_add_tilde`,
  `hbrLyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le`, `quadObj_sub_fStar_le_of_isHBrTraj_of_lt`,
  `quadObj_sub_fStar_le_of_isHBrTraj`, `quadObj_sub_fStar_le_of_isHBrTraj_half_step`.

## Source correspondence

From `main.tex`, Section 3 (`\label{sec:gener_quadratic}`,
`lines 321–520`):

* `\label{eq:lyapunov_HB}`, and `\label{eq:V2}` (`lines 345–377`,
  `lines 515–520`): `hbrLyapunovV11`, `hbrLyapunovV2`, `hbrLyapunovV12`, `hbrLyapunovV1`,
  `hbrLyapunov`, `hbrLyapunov_eq_of_ne_zero`, `hbrLyapunov_eq_v1_add_v2`,
  `hbrLyapunov_eq_v11_add_v12_add_v2`.
* `\label{lemma:V2_quad}` (`lines 382–409`): `hbrLyapunovV2_step_sub`,
  `hbrLyapunovV2_step_sub_of_two_le`.
* `\label{lemma:V1_quad}` (`lines 413–455`): `hbrLyapunovV1_quadObj_eq`,
  `hbrLyapunovV1_quadObj_step_sub`.
* `\label{thm:proof_quadratic}` (`lines 350–359`, proof `lines 457–512`):
  `hbrLyapunov_quadObj_step_sub`, `hbrLyapunov_quadObj_step_sub_nonpos_of_posSemidef`,
  `hbrLyapunov_quadObj_step_sub_nonpos`, `hbrLyapunov_quadObj_le_zero`,
  `hbrLyapunov_quadObj_eq_scaled_add_tilde`, `hbrLyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le`,
  `quadObj_sub_fStar_le_of_isHBrTraj_of_lt`, `quadObj_sub_fStar_le_of_isHBrTraj`,
  `quadObj_sub_fStar_le_of_isHBrTraj_half_step`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05799

open scoped InnerProductSpace Matrix

/-! ### 1. Generalized Heavy-Ball (`HB_r`) Lyapunov Function and Splitting -/

section HBRLyapunovDefs

section V11Defs

variable {E : Type*}

/-- Suboptimality term `V_k^{11} = 2 * (k + r - 2) ^ 2 * h ^ 2 * (f (q k) - fStar)` in the
splitting of the `HB_r` Lyapunov function. -/
def hbrLyapunovV11 (f : E → ℝ) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) : ℝ :=
  2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q k) - fStar)

/-- Defining formula for `hbrLyapunovV11`. -/
theorem hbrLyapunovV11_def (f : E → ℝ) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunovV11 f fStar r h q k =
      2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q k) - fStar) := by rfl

/-- Evaluation formula for `hbrLyapunovV11`. -/
@[simp, grind =]
theorem hbrLyapunovV11_apply (f : E → ℝ) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunovV11 f fStar r h q k =
      2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q k) - fStar) := by rfl

end V11Defs

section V2Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Momentum-displacement squared norm term
`V_k^2 = ‖(k - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)‖ ^ 2`. -/
def hbrLyapunovV2 (qStar : E) (r : ℝ) (q : ℤ → E) (k : ℤ) : ℝ :=
  ‖((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)‖ ^ 2

/-- Defining formula for `hbrLyapunovV2`. -/
theorem hbrLyapunovV2_def (qStar : E) (r : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunovV2 qStar r q k =
      ‖((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)‖ ^ 2 := by rfl

/-- Evaluation formula for `hbrLyapunovV2`. -/
@[simp, grind =]
theorem hbrLyapunovV2_apply (qStar : E) (r : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunovV2 qStar r q k =
      ‖((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)‖ ^ 2 := by rfl

end V2Defs

section InnerDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Cross-term correction
`V_k^{12} = -h^2 (k + r - 2) ⟪∇f(q_k), (k - 1)(q_k - q_{k-1}) + (r - 1)(q_k - q^*)⟫` in the
splitting of the `HB_r` Lyapunov function. -/
def hbrLyapunovV12 (f : E → ℝ) (qStar : E) (r h : ℝ) (q : ℤ → E) (k : ℤ) : ℝ :=
  -h ^ 2 * ((k : ℝ) + r - 2) *
    ⟪gradient f (q k), ((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)⟫_ℝ

/-- Defining formula for `hbrLyapunovV12`. -/
theorem hbrLyapunovV12_def (f : E → ℝ) (qStar : E) (r h : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunovV12 f qStar r h q k =
      -h ^ 2 * ((k : ℝ) + r - 2) *
        ⟪gradient f (q k), ((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)⟫_ℝ := by
  rfl

/-- Evaluation formula for `hbrLyapunovV12`. -/
@[simp, grind =]
theorem hbrLyapunovV12_apply (f : E → ℝ) (qStar : E) (r h : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunovV12 f qStar r h q k =
      -h ^ 2 * ((k : ℝ) + r - 2) *
        ⟪gradient f (q k), ((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)⟫_ℝ := by
  rfl

/-- Combined potential and cross term `V_k^1 = V_k^{11} + V_k^{12}` in the splitting of the
`HB_r` Lyapunov function. -/
def hbrLyapunovV1 (f : E → ℝ) (qStar : E) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) : ℝ :=
  hbrLyapunovV11 f fStar r h q k + hbrLyapunovV12 f qStar r h q k

/-- Defining formula for `hbrLyapunovV1`. -/
theorem hbrLyapunovV1_def (f : E → ℝ) (qStar : E) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunovV1 f qStar fStar r h q k =
      hbrLyapunovV11 f fStar r h q k + hbrLyapunovV12 f qStar r h q k := by rfl

/-- Evaluation formula for `hbrLyapunovV1`. -/
@[simp, grind =]
theorem hbrLyapunovV1_apply (f : E → ℝ) (qStar : E) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunovV1 f qStar fStar r h q k =
      hbrLyapunovV11 f fStar r h q k + hbrLyapunovV12 f qStar r h q k := by rfl

/-- Discrete-time Lyapunov function for `HB_r` in velocity variables `p_k = velocitySeq h q k`:
`2(k + r - 2)^2 h^2 (f(q_k) - f^*) + ‖h(k - 1) p_k + (r - 1)(q_k - q^*)‖^2`
`- h^2 (k + r - 2) ⟪∇f(q_k), h(k - 1) p_k + (r - 1)(q_k - q^*)⟫`. -/
def hbrLyapunov (f : E → ℝ) (qStar : E) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) : ℝ :=
  let pk := velocitySeq h q k
  let gk := (h * ((k : ℝ) - 1)) • pk + (r - 1) • (q k - qStar)
  2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q k) - fStar) + ‖gk‖ ^ 2 -
    h ^ 2 * ((k : ℝ) + r - 2) * ⟪gradient f (q k), gk⟫_ℝ

/-- Defining formula for `hbrLyapunov`. -/
theorem hbrLyapunov_def (f : E → ℝ) (qStar : E) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunov f qStar fStar r h q k =
      2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q k) - fStar) +
        ‖(h * ((k : ℝ) - 1)) • velocitySeq h q k + (r - 1) • (q k - qStar)‖ ^ 2 -
        h ^ 2 * ((k : ℝ) + r - 2) *
          ⟪gradient f (q k), (h * ((k : ℝ) - 1)) • velocitySeq h q k +
            (r - 1) • (q k - qStar)⟫_ℝ := by
  rfl

/-- Evaluation formula for `hbrLyapunov`. -/
@[simp, grind =]
theorem hbrLyapunov_apply (f : E → ℝ) (qStar : E) (fStar r h : ℝ) (q : ℤ → E) (k : ℤ) :
    hbrLyapunov f qStar fStar r h q k =
      2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q k) - fStar) +
        ‖(h * ((k : ℝ) - 1)) • velocitySeq h q k + (r - 1) • (q k - qStar)‖ ^ 2 -
        h ^ 2 * ((k : ℝ) + r - 2) *
          ⟪gradient f (q k), (h * ((k : ℝ) - 1)) • velocitySeq h q k +
            (r - 1) • (q k - qStar)⟫_ℝ := by
  rfl

/-- Velocity-free expression for `hbrLyapunov` when `h ≠ 0`. -/
theorem hbrLyapunov_eq_of_ne_zero (f : E → ℝ) (qStar : E) (fStar r : ℝ) {h : ℝ} (hh : h ≠ 0)
    (q : ℤ → E) (k : ℤ) :
    hbrLyapunov f qStar fStar r h q k =
      2 * ((k : ℝ) + r - 2) ^ 2 * h ^ 2 * (f (q k) - fStar) +
        ‖((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)‖ ^ 2 -
        h ^ 2 * ((k : ℝ) + r - 2) *
          ⟪gradient f (q k), ((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar)⟫_ℝ := by
  have hv : (h * ((k : ℝ) - 1)) • velocitySeq h q k = ((k : ℝ) - 1) • (q k - q (k - 1)) := by
    rw [mul_comm h ((k : ℝ) - 1), ← smul_smul, smul_velocitySeq_eq hh q k]
  rw [hbrLyapunov_def, hv]

/-- Two-part splitting `V_k = V_k^1 + V_k^2` when `h ≠ 0`. -/
theorem hbrLyapunov_eq_v1_add_v2 (f : E → ℝ) (qStar : E) (fStar r : ℝ) {h : ℝ} (hh : h ≠ 0)
    (q : ℤ → E) (k : ℤ) :
    hbrLyapunov f qStar fStar r h q k =
      hbrLyapunovV1 f qStar fStar r h q k + hbrLyapunovV2 qStar r q k := by
  rw [hbrLyapunov_eq_of_ne_zero f qStar fStar r hh q k, hbrLyapunovV1_apply,
    hbrLyapunovV11_apply, hbrLyapunovV12_apply, hbrLyapunovV2_apply]
  ring

/-- Three-part splitting `V_k = V_k^{11} + V_k^{12} + V_k^2` when `h ≠ 0`. -/
theorem hbrLyapunov_eq_v11_add_v12_add_v2 (f : E → ℝ) (qStar : E) (fStar r : ℝ) {h : ℝ}
    (hh : h ≠ 0) (q : ℤ → E) (k : ℤ) :
    hbrLyapunov f qStar fStar r h q k =
      hbrLyapunovV11 f fStar r h q k + hbrLyapunovV12 f qStar r h q k +
        hbrLyapunovV2 qStar r q k := by
  rw [hbrLyapunov_eq_v1_add_v2 f qStar fStar r hh q k, hbrLyapunovV1_apply]

end InnerDefs

end HBRLyapunovDefs

/-! ### 2. Step-Difference Lemmata (`lemma:V2_quad` and `lemma:V1_quad`) -/

section StepLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact one-step difference `V_{k+1}^2 - V_k^2` along any `IsHBrTraj f r h q` trajectory
(without requiring convexity, smoothness, or differentiability of `f`), provided
`(k : ℝ) + r - 1 ≠ 0`. -/
theorem hbrLyapunovV2_step_sub (f : E → ℝ) (qStar : E) {r h : ℝ} {q : ℤ → E}
    (hq : IsHBrTraj f r h q) (k : ℕ) (hr : (k : ℝ) + r - 1 ≠ 0) :
    hbrLyapunovV2 qStar r q ((k : ℤ) + 1) - hbrLyapunovV2 qStar r q (k : ℤ) =
      -h ^ 2 * (r - 1) * (2 * (k : ℝ) + r - 2) *
          ⟪gradient f (q (k : ℤ)), q (k : ℤ) - qStar⟫_ℝ -
        h ^ 2 * ((k : ℝ) - 1) * (2 * (k : ℝ) + r - 2) *
          ⟪gradient f (q (k : ℤ)), q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ +
        h ^ 4 / 4 * (2 * (k : ℝ) + r - 2) ^ 2 * ‖gradient f (q (k : ℤ))‖ ^ 2 := by
  let g0 : E := ((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) + (r - 1) • (q (k : ℤ) - qStar)
  let g1 : E := (k : ℝ) • (q ((k : ℤ) + 1) - q (k : ℤ)) + (r - 1) • (q ((k : ℤ) + 1) - qStar)
  have hV0 : hbrLyapunovV2 qStar r q (k : ℤ) = ‖g0‖ ^ 2 := by
    rw [hbrLyapunovV2_apply, Int.cast_natCast]
  have hV1 : hbrLyapunovV2 qStar r q ((k : ℤ) + 1) = ‖g1‖ ^ 2 := by
    rw [hbrLyapunovV2_apply]
    have hk1 : (((((k : ℤ) + 1) : ℤ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
    rw [hk1, add_sub_cancel_right]
  have hstep := (isHBrTraj_iff.mp hq) k
  have hmul_step : ((k : ℝ) + r - 1) • (q ((k : ℤ) + 1) - q (k : ℤ)) =
      ((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
        (h ^ 2 * ((k : ℝ) + (r - 2) / 2)) • gradient f (q (k : ℤ)) := by
    have hdiff : q ((k : ℤ) + 1) - q (k : ℤ) =
        (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
          (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) • gradient f (q (k : ℤ)) := by
      rw [hstep]; abel
    rw [hdiff, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hr,
      show ((k : ℝ) + r - 1) * (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) =
        h ^ 2 * ((k : ℝ) + (r - 2) / 2) by field_simp [hr]]
  have hsub_g : g1 - g0 = -(h ^ 2 * ((k : ℝ) + (r - 2) / 2)) • gradient f (q (k : ℤ)) := by
    have hdecomp : g1 - g0 = ((k : ℝ) + r - 1) • (q ((k : ℤ) + 1) - q (k : ℤ)) -
        ((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) := by
      dsimp only [g1, g0]; module
    rw [hdecomp, hmul_step]; module
  have hadd_g : g1 + g0 =
      (2 * (r - 1)) • (q (k : ℤ) - qStar) + (2 * ((k : ℝ) - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
        (h ^ 2 * ((k : ℝ) + (r - 2) / 2)) • gradient f (q (k : ℤ)) := by
    have hdecomp : g1 + g0 = ((k : ℝ) + r - 1) • (q ((k : ℤ) + 1) - q (k : ℤ)) +
        (2 * (r - 1)) • (q (k : ℤ) - qStar) + ((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) := by
      dsimp only [g1, g0]; module
    rw [hdecomp, hmul_step]; module
  have hnorm_diff : ‖g1‖ ^ 2 - ‖g0‖ ^ 2 = ⟪g1 + g0, g1 - g0⟫_ℝ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm g0 g1]
    ring
  rw [hV1, hV0, hnorm_diff, hadd_g, hsub_g, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (q (k : ℤ) - qStar), real_inner_comm (q (k : ℤ) - q ((k : ℤ) - 1))]
  ring

/-- Exact one-step difference `V_{k+1}^2 - V_k^2` along `IsHBrTraj f r h q` when `2 ≤ r`,
automatically discharging `(k : ℝ) + r - 1 ≠ 0` for all `k : ℕ`. -/
theorem hbrLyapunovV2_step_sub_of_two_le (f : E → ℝ) (qStar : E) {r : ℝ} (hr : 2 ≤ r) (h : ℝ)
    {q : ℤ → E} (hq : IsHBrTraj f r h q) (k : ℕ) :
    hbrLyapunovV2 qStar r q ((k : ℤ) + 1) - hbrLyapunovV2 qStar r q (k : ℤ) =
      -h ^ 2 * (r - 1) * (2 * (k : ℝ) + r - 2) *
          ⟪gradient f (q (k : ℤ)), q (k : ℤ) - qStar⟫_ℝ -
        h ^ 2 * ((k : ℝ) - 1) * (2 * (k : ℝ) + r - 2) *
          ⟪gradient f (q (k : ℤ)), q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ +
        h ^ 4 / 4 * (2 * (k : ℝ) + r - 2) ^ 2 * ‖gradient f (q (k : ℤ))‖ ^ 2 :=
  hbrLyapunovV2_step_sub f qStar hq k (by linarith [Nat.cast_nonneg (α := ℝ) k])

end StepLemmas

section QuadraticStepLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Simplified expression on convex quadratics with symmetric `A`:
`V_k^1 = h^2 (k + r - 2)(k - 1) ⟪q_{k-1} - q*, A(q_k - q*)⟫`. -/
theorem hbrLyapunovV1_quadObj_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar r h : ℝ) (q : ℤ → EuclideanSpace ℝ ι) (k : ℤ) :
    hbrLyapunovV1 (quadObj A qStar fStar) qStar fStar r h q k =
      h ^ 2 * ((k : ℝ) + r - 2) * ((k : ℝ) - 1) *
        ⟪q (k - 1) - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ := by
  rw [hbrLyapunovV1_apply, hbrLyapunovV11_apply, hbrLyapunovV12_apply, quadObj_apply,
    gradient_quadObj hA qStar fStar (q k)]
  have hvec : ((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar) =
      ((k : ℝ) + r - 2) • (q k - qStar) - ((k : ℝ) - 1) • (q (k - 1) - qStar) := by
    rw [show q k - q (k - 1) = (q k - qStar) - (q (k - 1) - qStar) by abel]
    module
  rw [hvec, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (A.toEuclideanLin (q k - qStar)) (q k - qStar),
    real_inner_comm (A.toEuclideanLin (q k - qStar)) (q (k - 1) - qStar)]
  ring

/-- Exact one-step difference `V_{k+1}^1 - V_k^1` on convex quadratics along
`IsHBrTraj (quadObj A qStar fStar) r h q` when `(k : ℝ) + r - 1 ≠ 0`. -/
theorem hbrLyapunovV1_quadObj_step_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {r h : ℝ} {q : ℤ → EuclideanSpace ℝ ι}
    (hq : IsHBrTraj (quadObj A qStar fStar) r h q) (k : ℕ) (hr : (k : ℝ) + r - 1 ≠ 0) :
    hbrLyapunovV1 (quadObj A qStar fStar) qStar fStar r h q ((k : ℤ) + 1) -
        hbrLyapunovV1 (quadObj A qStar fStar) qStar fStar r h q (k : ℤ) =
      h ^ 2 * (2 * (k : ℝ) + r - 2) *
          ⟪q (k : ℤ) - qStar, A.toEuclideanLin (q (k : ℤ) - qStar)⟫_ℝ +
        h ^ 2 * ((k : ℝ) - 1) * (2 * (k : ℝ) + r - 2) *
          ⟪q (k : ℤ) - qStar, A.toEuclideanLin (q (k : ℤ) - q ((k : ℤ) - 1))⟫_ℝ -
        h ^ 4 / 2 * (2 * (k : ℝ) + r - 2) * (k : ℝ) *
          ‖A.toEuclideanLin (q (k : ℤ) - qStar)‖ ^ 2 := by
  rw [hbrLyapunovV1_quadObj_eq hA qStar fStar r h q ((k : ℤ) + 1),
    hbrLyapunovV1_quadObj_eq hA qStar fStar r h q (k : ℤ)]
  have hk_add : ((((k : ℤ) + 1 : ℤ) : ℝ) + r - 2) = (k : ℝ) + r - 1 := by push_cast; ring
  have hk_sub : ((((k : ℤ) + 1 : ℤ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  rw [hk_add, hk_sub, add_sub_cancel_right]
  have hsymm : ∀ x y : EuclideanSpace ℝ ι,
      ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := fun x y ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
      ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  have hstep := (isHBrTraj_iff.mp hq) k
  rw [gradient_quadObj hA qStar fStar (q (k : ℤ))] at hstep
  have hnext : ((k : ℝ) + r - 1) • (q ((k : ℤ) + 1) - qStar) =
      ((k : ℝ) + r - 1) • (q (k : ℤ) - qStar) +
        ((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
        (h ^ 2 * ((k : ℝ) + (r - 2) / 2)) • A.toEuclideanLin (q (k : ℤ) - qStar) := by
    have hdiff : q ((k : ℤ) + 1) - qStar =
        (q (k : ℤ) - qStar) +
          (((k : ℝ) - 1) / ((k : ℝ) + r - 1)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
          (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) •
            A.toEuclideanLin (q (k : ℤ) - qStar) := by
      rw [hstep]; abel
    rw [hdiff, smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr,
      show ((k : ℝ) + r - 1) * (h ^ 2 * (((k : ℝ) + (r - 2) / 2) / ((k : ℝ) + r - 1))) =
        h ^ 2 * ((k : ℝ) + (r - 2) / 2) by field_simp [hr]]
  have hdelta :
      (((k : ℝ) + r - 1) * (k : ℝ)) • (q ((k : ℤ) + 1) - qStar) -
          (((k : ℝ) + r - 2) * ((k : ℝ) - 1)) • (q ((k : ℤ) - 1) - qStar) =
        (2 * (k : ℝ) + r - 2) • (q (k : ℤ) - qStar) +
          (((k : ℝ) - 1) * (2 * (k : ℝ) + r - 2)) • (q (k : ℤ) - q ((k : ℤ) - 1)) -
          (h ^ 2 / 2 * (2 * (k : ℝ) + r - 2) * (k : ℝ)) •
            A.toEuclideanLin (q (k : ℤ) - qStar) := by
    have hmul : (((k : ℝ) + r - 1) * (k : ℝ)) • (q ((k : ℤ) + 1) - qStar) =
        (k : ℝ) • (((k : ℝ) + r - 1) • (q ((k : ℤ) + 1) - qStar)) := by
      rw [smul_smul, mul_comm]
    rw [hmul, hnext]
    have hq_rel : q ((k : ℤ) - 1) - qStar =
        (q (k : ℤ) - qStar) - (q (k : ℤ) - q ((k : ℤ) - 1)) := by abel
    rw [hq_rel]
    module
  have hrew :
      h ^ 2 * ((k : ℝ) + r - 1) * (k : ℝ) *
            ⟪q (k : ℤ) - qStar, A.toEuclideanLin (q ((k : ℤ) + 1) - qStar)⟫_ℝ -
          h ^ 2 * ((k : ℝ) + r - 2) * ((k : ℝ) - 1) *
            ⟪q ((k : ℤ) - 1) - qStar, A.toEuclideanLin (q (k : ℤ) - qStar)⟫_ℝ =
        h ^ 2 *
          ⟪A.toEuclideanLin (q (k : ℤ) - qStar),
            (((k : ℝ) + r - 1) * (k : ℝ)) • (q ((k : ℤ) + 1) - qStar) -
              (((k : ℝ) + r - 2) * ((k : ℝ) - 1)) • (q ((k : ℤ) - 1) - qStar)⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hsymm (q (k : ℤ) - qStar) (q ((k : ℤ) + 1) - qStar),
      real_inner_comm (A.toEuclideanLin (q (k : ℤ) - qStar)) (q ((k : ℤ) + 1) - qStar),
      real_inner_comm (A.toEuclideanLin (q (k : ℤ) - qStar)) (q ((k : ℤ) - 1) - qStar)]
    ring
  rw [show h ^ 2 * (↑k + r - 1) * ↑k * ⟪q ↑k - qStar, A.toEuclideanLin (q (↑k + 1) - qStar)⟫_ℝ -
      h ^ 2 * (↑(k : ℤ) + r - 2) * (↑(k : ℤ) - 1) *
        ⟪q (↑k - 1) - qStar, A.toEuclideanLin (q ↑k - qStar)⟫_ℝ =
      h ^ 2 * ((k : ℝ) + r - 1) * (k : ℝ) *
          ⟪q (k : ℤ) - qStar, A.toEuclideanLin (q ((k : ℤ) + 1) - qStar)⟫_ℝ -
        h ^ 2 * ((k : ℝ) + r - 2) * ((k : ℝ) - 1) *
          ⟪q ((k : ℤ) - 1) - qStar, A.toEuclideanLin (q (k : ℤ) - qStar)⟫_ℝ by norm_cast]
  rw [hrew, hdelta, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (A.toEuclideanLin (q (k : ℤ) - qStar)) (q (k : ℤ) - qStar),
    real_inner_comm (q (k : ℤ) - q ((k : ℤ) - 1)) (A.toEuclideanLin (q (k : ℤ) - qStar)),
    ← hsymm (q (k : ℤ) - qStar) (q (k : ℤ) - q ((k : ℤ) - 1))]
  ring

end QuadraticStepLemmas

/-! ### 3. Main Theorem (`thm:proof_quadratic`): Decrease, Positivity, and `O(1/k^2)` Rate -/

section MainQuadraticTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_nonneg {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simpa using hB.dotProduct_mulVec_nonneg x.ofLp

private lemma inner_toEuclideanLin_sub_sq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, (A - c • A ^ 2).toEuclideanLin x⟫_ℝ =
      ⟪x, A.toEuclideanLin x⟫_ℝ - c * ‖A.toEuclideanLin x‖ ^ 2 := by
  have hlin : (A - c • A ^ 2).toEuclideanLin x =
      A.toEuclideanLin x - c • (A ^ 2).toEuclideanLin x := by
    rw [← Matrix.toEuclideanCLM_apply, map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)), sub_apply,
      map_smul, smul_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
  have hA2 : ⟪x, (A ^ 2).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM, sq, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, EuclideanSpace.real_norm_sq_eq]
    change ∑ i : ι, (A *ᵥ x.ofLp) i * (A *ᵥ x.ofLp) i = ∑ i : ι, ((A *ᵥ x.ofLp) i) ^ 2
    simp [sq]
  rw [hlin, inner_sub_right, real_inner_smul_right, hA2]

/-- Exact Lyapunov step difference along `IsHBrTraj (quadObj A qStar fStar) r h q` for symmetric
`A` and `h ≠ 0`:
`V_{k+1} - V_k = -h^2 (r - 2) (2k + r - 2) ⟪q_k - q*, (A - (h^2 / 4) A^2)(q_k - q*)⟫`
whenever `(k : ℝ) + r - 1 ≠ 0`. -/
theorem hbrLyapunov_quadObj_step_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {r h : ℝ} (hh : h ≠ 0)
    {q : ℤ → EuclideanSpace ℝ ι} (hq : IsHBrTraj (quadObj A qStar fStar) r h q) (k : ℕ)
    (hr : (k : ℝ) + r - 1 ≠ 0) :
    hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q ((k : ℤ) + 1) -
        hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q (k : ℤ) =
      -h ^ 2 * (r - 2) * (2 * (k : ℝ) + r - 2) *
        ⟪q (k : ℤ) - qStar, (A - (h ^ 2 / 4) • A ^ 2).toEuclideanLin (q (k : ℤ) - qStar)⟫_ℝ := by
  rw [hbrLyapunov_eq_v1_add_v2 _ _ _ _ hh, hbrLyapunov_eq_v1_add_v2 _ _ _ _ hh]
  have h1 := hbrLyapunovV1_quadObj_step_sub hA qStar fStar hq k hr
  have h2 := hbrLyapunovV2_step_sub (quadObj A qStar fStar) qStar hq k hr
  rw [gradient_quadObj hA qStar fStar (q (k : ℤ))] at h2
  have hcomm :
      ⟪A.toEuclideanLin (q (k : ℤ) - qStar), q (k : ℤ) - q ((k : ℤ) - 1)⟫_ℝ =
        ⟪q (k : ℤ) - qStar, A.toEuclideanLin (q (k : ℤ) - q ((k : ℤ) - 1))⟫_ℝ := by
    rw [real_inner_comm, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
      ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  have hcomm0 :
      ⟪A.toEuclideanLin (q (k : ℤ) - qStar), q (k : ℤ) - qStar⟫_ℝ =
        ⟪q (k : ℤ) - qStar, A.toEuclideanLin (q (k : ℤ) - qStar)⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm0, hcomm] at h2
  rw [inner_toEuclideanLin_sub_sq hA (h ^ 2 / 4) (q (k : ℤ) - qStar)]
  linarith

/-- Monotonicity step `V_{k+1} - V_k ≤ 0` on convex quadratics under
`(A - (h ^ 2 / 4) • A ^ 2).PosSemidef` and `2 ≤ r` (without requiring `[Nonempty ι]`). -/
theorem hbrLyapunov_quadObj_step_sub_nonpos_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {r : ℝ} (hr : 2 ≤ r) {h : ℝ} (hh : h ≠ 0)
    (hB : (A - (h ^ 2 / 4) • A ^ 2).PosSemidef) {q : ℤ → EuclideanSpace ℝ ι}
    (hq : IsHBrTraj (quadObj A qStar fStar) r h q) (k : ℕ) :
    hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q ((k : ℤ) + 1) -
      hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q (k : ℤ) ≤ 0 := by
  have hk_ne : (k : ℝ) + r - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hbrLyapunov_quadObj_step_sub hA qStar fStar hh hq k hk_ne]
  have hcoef : 0 ≤ h ^ 2 * (r - 2) * (2 * (k : ℝ) + r - 2) := by
    have hr2 : 0 ≤ r - 2 := sub_nonneg.mpr hr
    have h2k : 0 ≤ 2 * (k : ℝ) + r - 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_nonneg (mul_nonneg (sq_nonneg h) hr2) h2k
  have hquad := inner_toEuclideanLin_nonneg hB (q (k : ℤ) - qStar)
  linarith [mul_nonneg hcoef hquad]

/-- Monotonicity step `V_{k+1} - V_k ≤ 0` on convex quadratics under
`h ^ 2 * hA.1.maxEigenvalue ≤ 4` and `2 ≤ r`. -/
theorem hbrLyapunov_quadObj_step_sub_nonpos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {r : ℝ} (hr : 2 ≤ r) {h : ℝ} (hh : h ≠ 0)
    (hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4) {q : ℤ → EuclideanSpace ℝ ι}
    (hq : IsHBrTraj (quadObj A qStar fStar) r h q) (k : ℕ) :
    hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q ((k : ℤ) + 1) -
      hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q (k : ℤ) ≤ 0 :=
  hbrLyapunov_quadObj_step_sub_nonpos_of_posSemidef hA.1.isSymm qStar fStar hr hh
    (posSemidef_sub_sq_of_mul_maxEigenvalue_le hA hstep) hq k

/-- Multi-step monotonicity `V_k ≤ V_0` along `IsHBrTraj (quadObj A qStar fStar) r h q` for all
`k : ℕ` when `2 ≤ r`, `h ≠ 0`, and `h ^ 2 * hA.1.maxEigenvalue ≤ 4`. -/
theorem hbrLyapunov_quadObj_le_zero [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {r : ℝ} (hr : 2 ≤ r) {h : ℝ} (hh : h ≠ 0)
    (hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4) {q : ℤ → EuclideanSpace ℝ ι}
    (hq : IsHBrTraj (quadObj A qStar fStar) r h q) (k : ℕ) :
    hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q (k : ℤ) ≤
      hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep_le := hbrLyapunov_quadObj_step_sub_nonpos hA qStar fStar hr hh hstep hq k
    rw [Nat.cast_succ]
    linarith

/-- Scaled shifted block-matrix decomposition: for symmetric `A` and `h ≠ 0`,
`V_k = c h^2 (k + r - 2)^2 ⟪q_k - q*, A(q_k - q*)⟫ + (u, w)ᵀ P̃ (u, w)` where
`u = (k + r - 2)(q_k - q*)`, `w = (k - 1)(q_{k-1} - q*)`, and
`P̃ = [1 - (c h^2) A, -(1 - (h^2 / 2) A); -(1 - (h^2 / 2) A), 1]`. -/
theorem hbrLyapunov_quadObj_eq_scaled_add_tilde {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar r c : ℝ) {h : ℝ} (hh : h ≠ 0)
    (q : ℤ → EuclideanSpace ℝ ι) (k : ℤ) :
    let u : EuclideanSpace ℝ ι := ((k : ℝ) + r - 2) • (q k - qStar)
    let w : EuclideanSpace ℝ ι := ((k : ℝ) - 1) • (q (k - 1) - qStar)
    hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q k =
      c * h ^ 2 * ((k : ℝ) + r - 2) ^ 2 *
          ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ +
        Sum.elim u.ofLp w.ofLp ⬝ᵥ
          (Matrix.fromBlocks ((1 : Matrix ι ι ℝ) - (c * h ^ 2) • A)
              (-(1 - (h ^ 2 / 2) • A)) (-(1 - (h ^ 2 / 2) • A)) 1 *ᵥ
            Sum.elim u.ofLp w.ofLp) := by
  intro u w
  rw [hbrLyapunov_eq_v1_add_v2 _ _ _ _ hh, hbrLyapunovV1_quadObj_eq hA, hbrLyapunovV2_apply]
  have hdiff : ((k : ℝ) - 1) • (q k - q (k - 1)) + (r - 1) • (q k - qStar) = u - w := by
    dsimp only [u, w]
    rw [show q k - q (k - 1) = (q k - qStar) - (q (k - 1) - qStar) by abel]
    module
  have huAu : ⟪u, A.toEuclideanLin u⟫_ℝ =
      ((k : ℝ) + r - 2) ^ 2 * ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ := by
    dsimp only [u]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  have huAw : ⟪u, A.toEuclideanLin w⟫_ℝ =
      ((k : ℝ) + r - 2) * ((k : ℝ) - 1) *
        ⟪q (k - 1) - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ := by
    dsimp only [u, w]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right,
      ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
      ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
    ring
  have hu_dot : u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = ⟪u, A.toEuclideanLin u⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  have hw_dot : u.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = ⟪u, A.toEuclideanLin w⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  have hwu_dot : w.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = ⟪u, A.toEuclideanLin w⟫_ℝ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm, hw_dot]
  have hnorm_uw : ‖u - w‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp - 2 * (u.ofLp ⬝ᵥ w.ofLp) + w.ofLp ⬝ᵥ w.ofLp := by
    rw [norm_sub_sq_real]
    have hnu : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq u
    have hnw : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq w
    have hin : ⟪u, w⟫_ℝ = u.ofLp ⬝ᵥ w.ofLp := by
      rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
    rw [hnu, hnw, hin]
  rw [hdiff, hnorm_uw, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec, Matrix.neg_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg,
    dotProduct_smul, smul_eq_mul]
  rw [hu_dot, hw_dot, hwu_dot, dotProduct_comm w.ofLp u.ofLp, huAu, huAw]
  ring

private lemma tilde_block_nonneg_of_mul_maxEigenvalue_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {c h : ℝ} (hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4 * (1 - c))
    (u w : EuclideanSpace ℝ ι) :
    0 ≤ Sum.elim u.ofLp w.ofLp ⬝ᵥ
      (Matrix.fromBlocks ((1 : Matrix ι ι ℝ) - (c * h ^ 2) • A)
          (-(1 - (h ^ 2 / 2) • A)) (-(1 - (h ^ 2 / 2) • A)) 1 *ᵥ
        Sum.elim u.ofLp w.ofLp) := by
  have hpsd : (Matrix.fromBlocks ((1 : Matrix ι ι ℝ) - (c * h ^ 2) • A)
      (-(1 - (h ^ 2 / 2) • A)) (-(1 - (h ^ 2 / 2) • A)) (1 : Matrix ι ι ℝ)).PosSemidef :=
    (posSemidef_fromBlocks_tilde_iff hA.1.isSymm c h).mpr
      (posSemidef_scaled_sub_sq_of_mul_maxEigenvalue_le hA hstep)
  simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (Sum.elim u.ofLp w.ofLp)

/-- **Nonnegativity of `hbrLyapunov`** on convex quadratics under
`h ^ 2 * hA.1.maxEigenvalue ≤ 4` (`h ≠ 0`, valid for all `k : ℤ`). -/
theorem hbrLyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (qStar : EuclideanSpace ℝ ι) (fStar r : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4) (q : ℤ → EuclideanSpace ℝ ι) (k : ℤ) :
    0 ≤ hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q k := by
  rw [hbrLyapunov_quadObj_eq_scaled_add_tilde hA.1.isSymm qStar fStar r 0 hh q k]
  have h0 : (0 : ℝ) * h ^ 2 * ((k : ℝ) + r - 2) ^ 2 *
      ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ = 0 := by ring
  rw [h0, zero_add]
  have htilde := tilde_block_nonneg_of_mul_maxEigenvalue_le hA (c := 0) (h := h) (by linarith)
    (((k : ℝ) + r - 2) • (q k - qStar)) (((k : ℝ) - 1) • (q (k - 1) - qStar))
  simpa only [zero_mul] using htilde

/-- **General `O(1/k^2)` suboptimality bound for `HB_r` on convex quadratics**: for `2 ≤ r`,
`h ≠ 0`, `0 < c`, `h ^ 2 * hA.1.maxEigenvalue ≤ 4 * (1 - c)`, and `((k : ℝ) + r - 2) ≠ 0`,
`quadObj A qStar fStar (q k) - fStar ≤ V_0 / (2 * c * h^2 * (k + r - 2)^2)`. -/
theorem quadObj_sub_fStar_le_of_isHBrTraj_of_lt [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {r : ℝ} (hr : 2 ≤ r) {c h : ℝ}
    (hc : 0 < c) (hh : h ≠ 0) (hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4 * (1 - c))
    {q : ℤ → EuclideanSpace ℝ ι} (hq : IsHBrTraj (quadObj A qStar fStar) r h q)
    {k : ℕ} (hk : (k : ℝ) + r - 2 ≠ 0) :
    quadObj A qStar fStar (q (k : ℤ)) - fStar ≤
      hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q 0 /
        (2 * c * h ^ 2 * ((k : ℝ) + r - 2) ^ 2) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hk2 : 0 < ((k : ℝ) + r - 2) ^ 2 := sq_pos_of_ne_zero hk
  have hden : 0 < 2 * c * h ^ 2 * ((k : ℝ) + r - 2) ^ 2 := by positivity
  have hstep4 : h ^ 2 * hA.1.maxEigenvalue ≤ 4 := by linarith
  have hV_le := hbrLyapunov_quadObj_le_zero hA qStar fStar hr hh hstep4 hq k
  have hsplit := hbrLyapunov_quadObj_eq_scaled_add_tilde hA.1.isSymm qStar fStar r c hh q (k : ℤ)
  dsimp only at hsplit
  have htilde := tilde_block_nonneg_of_mul_maxEigenvalue_le hA hstep
    (((k : ℝ) + r - 2) • (q (k : ℤ) - qStar)) (((k : ℝ) - 1) • (q ((k : ℤ) - 1) - qStar))
  have hsub : quadObj A qStar fStar (q (k : ℤ)) - fStar =
      1 / 2 * ⟪q (k : ℤ) - qStar, A.toEuclideanLin (q (k : ℤ) - qStar)⟫_ℝ := by
    rw [quadObj_apply]; ring
  refine (le_div_iff₀' hden).mpr ?_
  calc (2 * c * h ^ 2 * ((k : ℝ) + r - 2) ^ 2) * (quadObj A qStar fStar (q (k : ℤ)) - fStar)
      = c * h ^ 2 * ((k : ℝ) + r - 2) ^ 2 *
          ⟪q (k : ℤ) - qStar, A.toEuclideanLin (q (k : ℤ) - qStar)⟫_ℝ := by rw [hsub]; ring
    _ ≤ hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q (k : ℤ) := by
        rw [hsplit]; exact le_add_of_nonneg_right (by simpa only [Int.cast_natCast] using htilde)
    _ ≤ hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q 0 := hV_le

/-- **`O(1/k^2)` suboptimality bound for `HB_r` on convex quadratics** for any step-size
`h ^ 2 * hA.1.maxEigenvalue < 4`, choosing `c = 1 - h ^ 2 * hA.1.maxEigenvalue / 4`. -/
theorem quadObj_sub_fStar_le_of_isHBrTraj [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {r : ℝ} (hr : 2 ≤ r) {h : ℝ} (hh : h ≠ 0)
    (hstep : h ^ 2 * hA.1.maxEigenvalue < 4)
    {q : ℤ → EuclideanSpace ℝ ι} (hq : IsHBrTraj (quadObj A qStar fStar) r h q)
    {k : ℕ} (hk : (k : ℝ) + r - 2 ≠ 0) :
    quadObj A qStar fStar (q (k : ℤ)) - fStar ≤
      hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q 0 /
        (2 * (1 - h ^ 2 * hA.1.maxEigenvalue / 4) * h ^ 2 * ((k : ℝ) + r - 2) ^ 2) :=
  quadObj_sub_fStar_le_of_isHBrTraj_of_lt hA qStar fStar hr (by linarith) hh (by linarith) hq hk

/-- **Half-step `O(1/k^2)` suboptimality bound for `HB_r` on convex quadratics**: at step-size
`h ^ 2 = 2 / hA.1.maxEigenvalue` (`0 < hA.1.maxEigenvalue`, `2 ≤ r`),
`quadObj A qStar fStar (q k) - fStar ≤ hA.1.maxEigenvalue * V_0 / (2 * (k + r - 2)^2)`. -/
theorem quadObj_sub_fStar_le_of_isHBrTraj_half_step [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hL : 0 < hA.1.maxEigenvalue) (qStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) {r : ℝ} (hr : 2 ≤ r) {h : ℝ} (hh_sq : h ^ 2 = 2 / hA.1.maxEigenvalue)
    {q : ℤ → EuclideanSpace ℝ ι} (hq : IsHBrTraj (quadObj A qStar fStar) r h q)
    {k : ℕ} (hk : (k : ℝ) + r - 2 ≠ 0) :
    quadObj A qStar fStar (q (k : ℤ)) - fStar ≤
      hA.1.maxEigenvalue * hbrLyapunov (quadObj A qStar fStar) qStar fStar r h q 0 /
        (2 * ((k : ℝ) + r - 2) ^ 2) := by
  have hh_ne : h ≠ 0 := fun hh0 ↦ by
    rw [hh0, zero_pow two_ne_zero] at hh_sq; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hL]
  have hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4 * (1 - (1 / 2 : ℝ)) := by
    rw [hh_sq, div_mul_cancel₀ _ hL.ne']; norm_num
  have hbd := quadObj_sub_fStar_le_of_isHBrTraj_of_lt hA qStar fStar hr
    (by norm_num : (0 : ℝ) < 1 / 2) hh_ne hstep hq hk
  refine hbd.trans_eq ?_
  rw [hh_sq]; field_simp [hL.ne', hk]

end MainQuadraticTheorem

end Papers.arxiv_2301_05799

end
