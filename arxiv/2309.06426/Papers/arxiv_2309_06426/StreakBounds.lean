module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Coti Zelati, Augusto Del Zotto,
   "Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified
   Couette flow", arXiv:2309.06426v1, https://arxiv.org/abs/2309.06426v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06426.ZeroModes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Streak Propagator Bounds and Suppression of Lift-Up (Theorem 2)

Uniform-in-time matrix-entry estimates (`eq:stimecoshsinh2`, lines 573–576), pointwise
mode bounds (`lines 594–599`), and $L^2_y / \ell^2_l L^2_y$ decay estimates proving Theorem 2
(`thm:noliftup`, eqs. (1.11)–(1.12)) on $z$-mean-free streak modes ($l \neq 0$).

## Main declarations

* `Papers.«arxiv-2309.06426».streakM_entries_bound`: uniform-in-time estimates on
  $e^{\min\{\nu,\kappa\}|\eta,l|^2 t} \mathfrak{m}_{ij}(t)$ (`eq:stimecoshsinh2`, lines 573–576),
  retaining the sharp $\frac{|\nu - \kappa|}{\beta^2} + \frac{1}{\beta}$ scaling in
  $\mathfrak{m}_{11}$.
* `Papers.«arxiv-2309.06426».streak_mode_pointwise_bounds`: pointwise bounds on
  $(u^1_0, u^2_0, u^3_0, \theta_0)$ for $l \neq 0$ (`lines 594–599`).
* `Papers.«arxiv-2309.06426».thm_noliftup_u1`,
  `Papers.«arxiv-2309.06426».thm_noliftup`: Theorem 2 (`thm:noliftup`, eqs. (1.11)–(1.12)),
  suppression of the lift-up effect on $z$-mean-free streak modes ($l \neq 0$).

## Source correspondence

* Section 1.2 (`thm:noliftup`, eqs. (1.11)–(1.12)) and Section 3.1 (`eq:stimecoshsinh2`–line 600) of
  `CZDZ-Linear3DBoussinesq.tex` (`arXiv:2309.06426`).

## Formalization notes

* Restricts Theorem 2 (`thm:noliftup`) to $z$-mean-free streak modes ($l \neq 0$) and records the
  sharp $\frac{|\nu - \kappa|}{\beta^2} + \frac{1}{\beta}$ scaling in eq. (1.12) when
  $\nu \neq \kappa$; see `README.md#formalization-notes`.
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real

namespace Papers.arxiv_2309_06426

/-! ### Uniform bounds on the off-diagonal propagator entries (`eq:stimecoshsinh2`) -/

/-- Uniform bounds on the rescaled matrix entries (`eq:stimecoshsinh2`, lines 573–576), keeping the
sharp $\frac{|\nu - \kappa|}{\beta^2} + \frac{1}{\beta}$ dependence in $\mathfrak{m}_{11}$:
- $e^{\min\{\nu,\kappa\}|\eta,l|^2 t} \|\mathfrak{m}_{11}(t)\| \le
  \frac{4|\nu-\kappa||\eta,l|^4}{\beta^2 l^2} + \frac{2|\eta,l|}{\beta|l|}$,
- $e^{\min\{\nu,\kappa\}|\eta,l|^2 t} \|\mathfrak{m}_{12}(t)\| \le \frac{4|\eta,l|}{\beta|l|}$,
- $e^{\min\{\nu,\kappa\}|\eta,l|^2 t} \|\mathfrak{m}_{22}(t)\| \le \frac{2|\eta,l|}{\beta|l|}$. -/
theorem streakM_entries_bound {β ν κ : ℝ} (hβ : 0 < β) (_hν : 0 < ν) (_hκ : 0 < κ)
    (η : ℝ) {l : ℤ} (hl : l ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM11 β ν κ η l t‖ ≤
      4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
        2 * yzNorm η l / (β * |(l : ℝ)|) ∧
    Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM12 β ν κ η l t‖ ≤
      4 * yzNorm η l / (β * |(l : ℝ)|) ∧
    Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM22 β ν κ η l t‖ ≤
      2 * yzNorm η l / (β * |(l : ℝ)|) := by
  have hyz_pos : 0 < yzNorm η l := yzNorm_pos_of_ne_zero η hl
  have hyz_ne : yzNorm η l ≠ 0 := ne_of_gt hyz_pos
  have hyz_sq : yzNorm η l ^ 2 = yzNormSq η l := yzNorm_sq η l
  have hl_ne : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
  have hl_abs : 0 < |(l : ℝ)| := abs_pos.mpr hl_ne
  have hl_abs_ne : |(l : ℝ)| ≠ 0 := ne_of_gt hl_abs
  have hb_pos : 0 < streakParamB β η l := by
    rw [streakParamB_def]
    positivity
  have hmax_ge_b : streakParamB β η l ≤ max (streakParamA ν κ η l) (streakParamB β η l) :=
    le_max_right _ _
  have hem_norm :
      Real.exp (min ν κ * yzNormSq η l * t) *
        ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ =
      Real.exp (-streakParamA ν κ η l * t) := by
    have harg : -(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ) =
        ((-((ν + κ) / 2 * yzNormSq η l * t) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal, ← Real.exp_add]
    congr 1
    have hsp_t : (ν + κ) / 2 * yzNormSq η l * t =
        min ν κ * yzNormSq η l * t + streakParamA ν κ η l * t := by
      rw [half_add_mul_yzNormSq_eq]
      ring
    linarith
  have heν_norm :
      Real.exp (min ν κ * yzNormSq η l * t) *
        ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ ≤ 1 := by
    have harg : -((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ) =
        ((-(ν * yzNormSq η l * t) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have hmin_le : min ν κ ≤ ν := min_le_left ν κ
    have hyz_nn : 0 ≤ yzNormSq η l := yzNormSq_nonneg η l
    have h1 : min ν κ * yzNormSq η l * t ≤ ν * yzNormSq η l * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin_le hyz_nn) ht
    linarith
  have hφm := (exp_neg_mul_norm_streakPhi_le hβ ν κ η hl ht).1
  have hsin := exp_neg_mul_norm_streakSinc_le hβ ν κ η hl ht
  have hm22 :
      Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM22 β ν κ η l t‖ ≤
        2 * yzNorm η l / (β * |(l : ℝ)|) := by
    rw [streakM22_def, norm_mul, ← mul_assoc, hem_norm]
    calc
      Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖
        ≤ 2 / max (streakParamA ν κ η l) (streakParamB β η l) := hsin
      _ ≤ 2 / streakParamB β η l := by gcongr
      _ = 2 * yzNorm η l / (β * |(l : ℝ)|) := by
          rw [streakParamB_def]
          field_simp [ne_of_gt hβ, hl_abs_ne, hyz_ne]
  have hm12 :
      Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM12 β ν κ η l t‖ ≤
        4 * yzNorm η l / (β * |(l : ℝ)|) := by
    rw [streakM12_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    have htri :
        ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            streakPhiMinus β ν κ η l t -
          Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ ≤
        ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
            ‖streakPhiMinus β ν κ η l t‖ +
          ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ := by
      simpa [norm_mul] using norm_sub_le
        (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
          streakPhiMinus β ν κ η l t)
        (Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)))
    have hbr :
        Real.exp (min ν κ * yzNormSq η l * t) *
          (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
              ‖streakPhiMinus β ν κ η l t‖ +
            ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖) ≤ 4 := by
      have h1 :
          Real.exp (min ν κ * yzNormSq η l * t) *
            (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
              ‖streakPhiMinus β ν κ η l t‖) ≤ 3 := by
        rw [← mul_assoc, hem_norm]
        exact hφm
      linarith [mul_add (Real.exp (min ν κ * yzNormSq η l * t))
        (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
          ‖streakPhiMinus β ν κ η l t‖)
        ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖]
    calc
      Real.exp (min ν κ * yzNormSq η l * t) * (1 / streakParamB β η l) *
          ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              streakPhiMinus β ν κ η l t -
            Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖
        = (1 / streakParamB β η l) *
            (Real.exp (min ν κ * yzNormSq η l * t) *
              ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                  streakPhiMinus β ν κ η l t -
                Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖) := by ring
      _ ≤ (1 / streakParamB β η l) * 4 :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le).trans hbr) (by positivity)
      _ = 4 * yzNorm η l / (β * |(l : ℝ)|) := by
          rw [streakParamB_def]
          field_simp [ne_of_gt hβ, hl_abs_ne, hyz_ne]
  have hm11 :
      Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM11 β ν κ η l t‖ ≤
        4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
          2 * yzNorm η l / (β * |(l : ℝ)|) := by
    rw [streakM11_def]
    have hyz_nn : 0 ≤ yzNormSq η l := yzNormSq_nonneg η l
    have hc_nn : 0 ≤ |ν - κ| / streakParamB β η l ^ 2 * yzNormSq η l := by positivity
    have htri :
        ‖(((ν - κ) / streakParamB β η l ^ 2 * yzNormSq η l : ℝ) : ℂ) *
            (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                streakPhiMinus β ν κ η l t -
              Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))) +
          Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            streakSinc β ν κ η l t‖ ≤
        (|ν - κ| / streakParamB β η l ^ 2 * yzNormSq η l) *
            (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
                ‖streakPhiMinus β ν κ η l t‖ +
              ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖) +
          ‖streakM22 β ν κ η l t‖ := by
      have h1 := norm_add_le
        ((((ν - κ) / streakParamB β η l ^ 2 * yzNormSq η l : ℝ) : ℂ) *
          (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              streakPhiMinus β ν κ η l t -
            Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))))
        (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
          streakSinc β ν κ η l t)
      have h2 :
          ‖(((ν - κ) / streakParamB β η l ^ 2 * yzNormSq η l : ℝ) : ℂ) *
            (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                streakPhiMinus β ν κ η l t -
              Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)))‖ ≤
          (|ν - κ| / streakParamB β η l ^ 2 * yzNormSq η l) *
            (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
                ‖streakPhiMinus β ν κ η l t‖ +
              ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (sq_pos_of_pos hb_pos), abs_of_nonneg (yzNormSq_nonneg η l)]
        refine mul_le_mul_of_nonneg_left ?_ hc_nn
        have hsub := norm_sub_le
          (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            streakPhiMinus β ν κ η l t)
          (Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)))
        simpa [norm_mul] using hsub
      rw [streakM22_def]
      linarith
    have hbr :
        Real.exp (min ν κ * yzNormSq η l * t) *
          (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
              ‖streakPhiMinus β ν κ η l t‖ +
            ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖) ≤ 4 := by
      have h1 :
          Real.exp (min ν κ * yzNormSq η l * t) *
            (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
              ‖streakPhiMinus β ν κ η l t‖) ≤ 3 := by
        rw [← mul_assoc, hem_norm]
        exact hφm
      linarith [mul_add (Real.exp (min ν κ * yzNormSq η l * t))
        (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
          ‖streakPhiMinus β ν κ η l t‖)
        ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖]
    have hcoeff_eq :
        (|ν - κ| / streakParamB β η l ^ 2 * yzNormSq η l) * 4 =
          4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) := by
      rw [streakParamB_def, ← hyz_sq, ← sq_abs (l : ℝ)]
      field_simp [ne_of_gt hβ, hl_abs_ne, hyz_ne]
    calc
      Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM11 β ν κ η l t‖
        ≤ Real.exp (min ν κ * yzNormSq η l * t) *
            ((|ν - κ| / streakParamB β η l ^ 2 * yzNormSq η l) *
                (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
                    ‖streakPhiMinus β ν κ η l t‖ +
                  ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖) +
              ‖streakM22 β ν κ η l t‖) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = (|ν - κ| / streakParamB β η l ^ 2 * yzNormSq η l) *
            (Real.exp (min ν κ * yzNormSq η l * t) *
              (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
                  ‖streakPhiMinus β ν κ η l t‖ +
                ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖)) +
            Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM22 β ν κ η l t‖ := by ring
      _ ≤ (|ν - κ| / streakParamB β η l ^ 2 * yzNormSq η l) * 4 +
            2 * yzNorm η l / (β * |(l : ℝ)|) :=
          add_le_add (mul_le_mul_of_nonneg_left hbr hc_nn) hm22
      _ = 4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
            2 * yzNorm η l / (β * |(l : ℝ)|) := by rw [hcoeff_eq]
  exact ⟨hm11, hm12, hm22⟩

/-! ### Pointwise and $L^2$ bounds on physical streak components (`lines 594–599` & Theorem 2) -/

/-- Pointwise decay and suppression of lift-up for a $z$-mean-free streak mode ($l \neq 0$) in the
original Fourier variables $(u^1_0, u^2_0, u^3_0, \theta_0)$ (`lines 594–599`), preserving the sharp
$\frac{|\nu - \kappa|}{\beta^2} + \frac{1}{\beta}$ scaling in $u^1_0$:
- $|u^1_0(t)| \le e^{-\min\{\nu,\kappa\}|\eta,l|^2 t}\left(|u^1_0(0)| +
  \left(\frac{4|\nu-\kappa||\eta,l|^4}{\beta^2 l^2} + \frac{2|\eta,l|}{\beta|l|}\right)|u^2_0(0)| +
  \frac{4}{\beta}|\theta_0(0)|\right)$,
- $|u^2_0(t)| \le e^{-\min\{\nu,\kappa\}|\eta,l|^2 t}\left(3|u^2_0(0)| +
  \frac{2|l|}{|\eta,l|}|\theta_0(0)|\right)$,
- $|u^3_0(t)| \le e^{-\min\{\nu,\kappa\}|\eta,l|^2 t}\left(|u^3_0(0)| +
  \frac{4|\eta|}{|l|}|u^2_0(0)| + \frac{2|\eta|}{|\eta,l|}|\theta_0(0)|\right)$,
- $|\theta_0(t)| \le e^{-\min\{\nu,\kappa\}|\eta,l|^2 t}\left(\frac{2|\eta,l|}{|l|}|u^2_0(0)| +
  3|\theta_0(0)|\right)$. -/
theorem streak_mode_pointwise_bounds {β ν κ : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (η : ℝ) {l : ℤ} (hl : l ≠ 0) {u1 u2 u3 θ : ℝ → ℂ}
    (hsol : IsZeroFourierSol β ν κ η l u1 u2 u3 θ) {t : ℝ} (ht : 0 ≤ t) :
    ‖u1 t‖ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
        (‖u1 0‖ +
          (4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
            2 * yzNorm η l / (β * |(l : ℝ)|)) * ‖u2 0‖ +
          (4 / β) * ‖θ 0‖) ∧
    ‖u2 t‖ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
        (3 * ‖u2 0‖ + (2 * |(l : ℝ)| / yzNorm η l) * ‖θ 0‖) ∧
    ‖u3 t‖ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
        (‖u3 0‖ + (4 * |η| / |(l : ℝ)|) * ‖u2 0‖ + (2 * |η| / yzNorm η l) * ‖θ 0‖) ∧
    ‖θ t‖ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
        ((2 * yzNorm η l / |(l : ℝ)|) * ‖u2 0‖ + 3 * ‖θ 0‖) := by
  have ha : 0 < yzNorm η l := yzNorm_pos_of_ne_zero η hl
  have ha_ne : yzNorm η l ≠ 0 := ne_of_gt ha
  have ha2 : yzNorm η l ^ 2 = yzNormSq η l := yzNorm_sq η l
  have hl_ne : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
  have hb : 0 < |(l : ℝ)| := abs_pos.mpr hl_ne
  have hb_ne : |(l : ℝ)| ≠ 0 := ne_of_gt hb
  have ha_rpow1 : yzNorm η l ^ (1 / 2 : ℝ) * yzNorm η l ^ (1 / 2 : ℝ) = yzNorm η l := by
    rw [← Real.rpow_add ha]
    norm_num
  have ha_rpow3 : yzNorm η l ^ (3 / 2 : ℝ) = yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one]
  have ha_rpow5 : yzNorm η l ^ (5 / 2 : ℝ) = yzNorm η l ^ 2 * yzNorm η l ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add ha]
    norm_cast
  have hb_rpow1 : |(l : ℝ)| ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) = |(l : ℝ)| := by
    rw [← Real.rpow_add hb]
    norm_num
  have hode := fun {s : ℝ} (hs : 0 ≤ s) ↦ hasDerivAt_streakRescaled (ne_of_gt hβ) hl hsol hs
  have heq := eq_streakRescaledSolution_of_ode (ne_of_gt hβ) hl
    (fun s hs ↦ (hode hs).1) (fun s hs ↦ (hode hs).2.1)
    (fun s hs ↦ (hode hs).2.2.1) (fun s hs ↦ (hode hs).2.2.2) ht
  have hf_eq := congr_arg Prod.fst heq
  have hh_eq := congr_arg (fun p ↦ p.2.1) heq
  have hg_eq := congr_arg (fun p ↦ p.2.2.1) heq
  have hγ_eq := congr_arg (fun p ↦ p.2.2.2) heq
  simp only [streakRescaled_def, streakRescaledSolution_def] at hf_eq hh_eq hg_eq hγ_eq
  obtain ⟨hm11, hm12, hm22⟩ := streakM_entries_bound hβ hν hκ η hl ht
  obtain ⟨hφm, hφp⟩ := exp_neg_mul_norm_streakPhi_le hβ ν κ η hl ht
  have hsin := exp_neg_mul_norm_streakSinc_le hβ ν κ η hl ht
  have hb_coup : 0 < streakParamB β η l := by
    rw [streakParamB_def]
    positivity
  have hsin_b :
      Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖ ≤
        2 / streakParamB β η l :=
    hsin.trans (div_le_div_of_nonneg_left (by norm_num) hb_coup (le_max_right _ _))
  have hem_norm :
      Real.exp (min ν κ * yzNormSq η l * t) *
        ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ =
      Real.exp (-streakParamA ν κ η l * t) := by
    have harg : -(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ) =
        ((-((ν + κ) / 2 * yzNormSq η l * t) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal, ← Real.exp_add]
    congr 1
    have hsp_t : (ν + κ) / 2 * yzNormSq η l * t =
        min ν κ * yzNormSq η l * t + streakParamA ν κ η l * t := by
      rw [half_add_mul_yzNormSq_eq]
      ring
    linarith
  have heν_norm :
      Real.exp (min ν κ * yzNormSq η l * t) *
        ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ ≤ 1 := by
    have harg : -((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ) =
        ((-(ν * yzNormSq η l * t) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have hmin_le : min ν κ ≤ ν := min_le_left ν κ
    have hyz_nn : 0 ≤ yzNormSq η l := yzNormSq_nonneg η l
    have h1 : min ν κ * yzNormSq η l * t ≤ ν * yzNormSq η l * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin_le hyz_nn) ht
    linarith
  have hscale_f : yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hscale_γ : yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hexp_pos : 0 < Real.exp (min ν κ * yzNormSq η l * t) := Real.exp_pos _
  have hexp_inv :
      (Real.exp (min ν κ * yzNormSq η l * t))⁻¹ =
        Real.exp (-min ν κ * yzNormSq η l * t) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Bound on $\|u^1_0(t)\|$
    have hf_norm :
        Real.exp (min ν κ * yzNormSq η l * t) *
          ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u1 t‖) ≤
        (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
          (‖u1 0‖ +
            (4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
              2 * yzNorm η l / (β * |(l : ℝ)|)) * ‖u2 0‖ +
            (4 / β) * ‖θ 0‖) := by
      have hlhs :
          (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u1 t‖ =
            ‖-((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u1 t‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hlhs, hf_eq]
      have htri :
          ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (-((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u1 0) +
            streakM11 β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0) +
            streakM12 β ν κ η l t *
              (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0)‖ ≤
          ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u1 0‖) +
            ‖streakM11 β ν κ η l t‖ *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            ‖streakM12 β ν κ η l t‖ *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by
        have h1 := norm_add_le
          (Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (-((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u1 0) +
            streakM11 β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0))
          (streakM12 β ν κ η l t *
            (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0))
        have h2 := norm_add_le
          (Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (-((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u1 0))
          (streakM11 β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0))
        simp only [norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg
            (by positivity : 0 ≤ yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)),
          Real.norm_of_nonneg
            (by positivity : 0 ≤ yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))]
          at h1 h2
        linarith
      have hθ_coeff :
          (4 * yzNorm η l / (β * |(l : ℝ)|)) *
              (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) =
            (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * (4 / β) := by
        rw [ha_rpow3]
        calc
          (4 * yzNorm η l / (β * |(l : ℝ)|)) *
              (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))
            = (yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                (4 / β) * (|(l : ℝ)| ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / |(l : ℝ)|) := by
              field_simp [ne_of_gt hβ, hb_ne, ha_ne]
          _ = (yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                (4 / β) * (|(l : ℝ)| / |(l : ℝ)|) := by rw [hb_rpow1]
          _ = (yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * (4 / β) := by
              rw [div_self hb_ne, mul_one]
      calc
        Real.exp (min ν κ * yzNormSq η l * t) *
            ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                (-((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u1 0) +
              streakM11 β ν κ η l t *
                (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0) +
              streakM12 β ν κ η l t *
                (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0)‖
          ≤ (Real.exp (min ν κ * yzNormSq η l * t) *
                ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u1 0‖) +
            (Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM11 β ν κ η l t‖) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            (Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM12 β ν κ η l t‖) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by
            have := mul_le_mul_of_nonneg_left htri hexp_pos.le
            linarith
        _ ≤ 1 * ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u1 0‖) +
            (4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
              2 * yzNorm η l / (β * |(l : ℝ)|)) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            (4 * yzNorm η l / (β * |(l : ℝ)|)) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by gcongr
        _ = (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
              (‖u1 0‖ +
                (4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
                  2 * yzNorm η l / (β * |(l : ℝ)|)) * ‖u2 0‖ +
                (4 / β) * ‖θ 0‖) := by
            have h3 :
                (4 * yzNorm η l / (β * |(l : ℝ)|)) *
                  ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) =
                (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ((4 / β) * ‖θ 0‖) := by
              calc
                (4 * yzNorm η l / (β * |(l : ℝ)|)) *
                    ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖)
                  = ((4 * yzNorm η l / (β * |(l : ℝ)|)) *
                      (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))) * ‖θ 0‖ := by ring
                _ = ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * (4 / β)) * ‖θ 0‖ := by
                      rw [hθ_coeff]
                _ = (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ((4 / β) * ‖θ 0‖) := by
                      ring
            rw [h3]
            ring
    have hdiv := mul_le_mul_of_nonneg_left hf_norm
      (mul_nonneg (inv_nonneg.mpr hexp_pos.le)
        (inv_nonneg.mpr (by positivity : 0 ≤ yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))))
    rw [hexp_inv] at hdiv
    have hcancel_lhs :
        Real.exp (-min ν κ * yzNormSq η l * t) *
          (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
          (Real.exp (min ν κ * yzNormSq η l * t) *
            ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u1 t‖)) = ‖u1 t‖ := by
      have he : Real.exp (-min ν κ * yzNormSq η l * t) *
          Real.exp (min ν κ * yzNormSq η l * t) = 1 := by
        rw [← Real.exp_add]
        have : -min ν κ * yzNormSq η l * t + min ν κ * yzNormSq η l * t = 0 := by ring
        rw [this, Real.exp_zero]
      calc
        Real.exp (-min ν κ * yzNormSq η l * t) *
            (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
            (Real.exp (min ν κ * yzNormSq η l * t) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u1 t‖))
          = (Real.exp (-min ν κ * yzNormSq η l * t) * Real.exp (min ν κ * yzNormSq η l * t)) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
                (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))) * ‖u1 t‖ := by ring
        _ = ‖u1 t‖ := by rw [he, inv_mul_cancel₀ hscale_f, one_mul, one_mul]
    have hcancel_rhs :
        Real.exp (-min ν κ * yzNormSq η l * t) *
          (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
          ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
            (‖u1 0‖ +
              (4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
                2 * yzNorm η l / (β * |(l : ℝ)|)) * ‖u2 0‖ +
              (4 / β) * ‖θ 0‖)) =
          Real.exp (-min ν κ * yzNormSq η l * t) *
            (‖u1 0‖ +
              (4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
                2 * yzNorm η l / (β * |(l : ℝ)|)) * ‖u2 0‖ +
              (4 / β) * ‖θ 0‖) := by
      rw [← mul_assoc, mul_assoc (Real.exp (-min ν κ * yzNormSq η l * t)),
        inv_mul_cancel₀ hscale_f, mul_one]
    linarith [hdiv, hcancel_lhs, hcancel_rhs]
  · -- Bound on $\|u^2_0(t)\|$
    have hg_norm :
        Real.exp (min ν κ * yzNormSq η l * t) *
          ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 t‖) ≤
        (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
          (3 * ‖u2 0‖ + (2 * |(l : ℝ)| / yzNorm η l) * ‖θ 0‖) := by
      have hlhs :
          (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 t‖ =
            ‖((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 t‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hlhs, hg_eq]
      have htri :
          ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              streakPhiMinus β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0) -
            Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (streakParamB β η l : ℂ) * streakSinc β ν κ η l t *
              (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0)‖ ≤
          (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
              ‖streakPhiMinus β ν κ η l t‖) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            streakParamB β η l *
              (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
                ‖streakSinc β ν κ η l t‖) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by
        have h1 := norm_sub_le
          (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              streakPhiMinus β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0))
          (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (streakParamB β η l : ℂ) * streakSinc β ν κ η l t *
              (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0))
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_coup.le,
          Real.norm_of_nonneg
            (by positivity : 0 ≤ yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)),
          Real.norm_of_nonneg
            (by positivity : 0 ≤ yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))]
          at h1
        linarith
      have hb_sin :
          streakParamB β η l *
            (Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖) ≤ 2 := by
        calc
          streakParamB β η l * (Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖)
            ≤ streakParamB β η l * (2 / streakParamB β η l) := by gcongr
          _ = 2 := mul_div_cancel₀ _ (ne_of_gt hb_coup)
      have hθ_coeff :
          2 * (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) =
            (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
              (2 * |(l : ℝ)| / yzNorm η l) := by
        rw [ha_rpow3]
        calc
          2 * (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))
            = (yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                (2 * (|(l : ℝ)| ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) / yzNorm η l) := by
              field_simp [hb_ne, ha_ne]
          _ = (yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                (2 * |(l : ℝ)| / yzNorm η l) := by rw [hb_rpow1]
      calc
        Real.exp (min ν κ * yzNormSq η l * t) *
            ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                streakPhiMinus β ν κ η l t *
                (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0) -
              Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                (streakParamB β η l : ℂ) * streakSinc β ν κ η l t *
                (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0)‖
          ≤ (Real.exp (-streakParamA ν κ η l * t) * ‖streakPhiMinus β ν κ η l t‖) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            (streakParamB β η l *
                (Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖)) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by
            have := mul_le_mul_of_nonneg_left htri hexp_pos.le
            rw [← hem_norm]
            linarith
        _ ≤ 3 * ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            2 * ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by gcongr
        _ = (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
              (3 * ‖u2 0‖ + (2 * |(l : ℝ)| / yzNorm η l) * ‖θ 0‖) := by
            have h2 :
                2 * ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) =
                (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                  ((2 * |(l : ℝ)| / yzNorm η l) * ‖θ 0‖) := by
              calc
                2 * ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖)
                  = (2 * (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))) * ‖θ 0‖ := by ring
                _ = ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                      (2 * |(l : ℝ)| / yzNorm η l)) * ‖θ 0‖ := by rw [hθ_coeff]
                _ = (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                      ((2 * |(l : ℝ)| / yzNorm η l) * ‖θ 0‖) := by ring
            rw [h2]
            ring
    have hdiv := mul_le_mul_of_nonneg_left hg_norm
      (mul_nonneg (inv_nonneg.mpr hexp_pos.le)
        (inv_nonneg.mpr (by positivity : 0 ≤ yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))))
    rw [hexp_inv] at hdiv
    have hcancel_lhs :
        Real.exp (-min ν κ * yzNormSq η l * t) *
          (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
          (Real.exp (min ν κ * yzNormSq η l * t) *
            ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 t‖)) = ‖u2 t‖ := by
      have he : Real.exp (-min ν κ * yzNormSq η l * t) *
          Real.exp (min ν κ * yzNormSq η l * t) = 1 := by
        rw [← Real.exp_add]
        have : -min ν κ * yzNormSq η l * t + min ν κ * yzNormSq η l * t = 0 := by ring
        rw [this, Real.exp_zero]
      calc
        Real.exp (-min ν κ * yzNormSq η l * t) *
            (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
            (Real.exp (min ν κ * yzNormSq η l * t) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 t‖))
          = (Real.exp (-min ν κ * yzNormSq η l * t) * Real.exp (min ν κ * yzNormSq η l * t)) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
                (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))) * ‖u2 t‖ := by ring
        _ = ‖u2 t‖ := by rw [he, inv_mul_cancel₀ hscale_f, one_mul, one_mul]
    have hcancel_rhs :
        Real.exp (-min ν κ * yzNormSq η l * t) *
          (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
          ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
            (3 * ‖u2 0‖ + (2 * |(l : ℝ)| / yzNorm η l) * ‖θ 0‖)) =
          Real.exp (-min ν κ * yzNormSq η l * t) *
            (3 * ‖u2 0‖ + (2 * |(l : ℝ)| / yzNorm η l) * ‖θ 0‖) := by
      rw [← mul_assoc, mul_assoc (Real.exp (-min ν κ * yzNormSq η l * t)),
        inv_mul_cancel₀ hscale_f, mul_one]
    linarith [hdiv, hcancel_lhs, hcancel_rhs]
  · -- Bound on $\|u^3_0(t)\|$
    let sc : ℝ := yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * |(l : ℝ)|)
    have hsc_pos : 0 < sc := by positivity
    have hsc_ne : sc ≠ 0 := ne_of_gt hsc_pos
    have hsc_eq : |yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ))| = sc := by
      dsimp only [sc]
      rw [abs_div, abs_of_pos (by positivity), abs_mul, abs_of_pos hβ]
    have hh_norm :
        Real.exp (min ν κ * yzNormSq η l * t) * (sc * ‖u3 t‖) ≤
        sc * (‖u3 0‖ + (4 * |η| / |(l : ℝ)|) * ‖u2 0‖ + (2 * |η| / yzNorm η l) * ‖θ 0‖) := by
      have hlhs :
          sc * ‖u3 t‖ =
            ‖((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) *
              u3 t‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsc_eq]
      rw [hlhs, hh_eq]
      have htri :
          ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) *
                u3 0) -
            (η : ℂ) * streakM12 β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0) +
            (η : ℂ) * streakM22 β ν κ η l t *
              (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0)‖ ≤
          ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ * (sc * ‖u3 0‖) +
            |η| * ‖streakM12 β ν κ η l t‖ *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            |η| * ‖streakM22 β ν κ η l t‖ *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by
        have h1 := norm_add_le
          (Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) *
                u3 0) -
            (η : ℂ) * streakM12 β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0))
          ((η : ℂ) * streakM22 β ν κ η l t *
            (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0))
        have h2 := norm_sub_le
          (Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) *
                u3 0))
          ((η : ℂ) * streakM12 β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0))
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsc_eq,
          Real.norm_of_nonneg
            (by positivity : 0 ≤ yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)),
          Real.norm_of_nonneg
            (by positivity : 0 ≤ yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))]
          at h1 h2
        linarith
      have hu2_coeff :
          |η| * (4 * yzNorm η l / (β * |(l : ℝ)|)) *
              (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) =
            sc * (4 * |η| / |(l : ℝ)|) := by
        dsimp only [sc]
        rw [ha_rpow5, ha_rpow3]
        calc
          |η| * (4 * yzNorm η l / (β * |(l : ℝ)|)) *
              (yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))
            = |η| * (4 * yzNorm η l / (β * (|(l : ℝ)| ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)))) *
                (yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) := by
              rw [hb_rpow1]
          _ = (yzNorm η l ^ 2 * yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) /
                (β * (|(l : ℝ)| ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)))) *
                (4 * |η| / (|(l : ℝ)| ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))) := by
              field_simp [ne_of_gt hβ, hb_ne, ha_ne]
          _ = (yzNorm η l ^ 2 * yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) /
                (β * |(l : ℝ)|)) * (4 * |η| / |(l : ℝ)|) := by
              rw [hb_rpow1]
      have hθ_coeff :
          |η| * (2 * yzNorm η l / (β * |(l : ℝ)|)) *
              (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) =
            sc * (2 * |η| / yzNorm η l) := by
        dsimp only [sc]
        rw [ha_rpow5]
        field_simp [ne_of_gt hβ, hb_ne, ha_ne]
      calc
        Real.exp (min ν κ * yzNormSq η l * t) *
            ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                (((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) *
                  u3 0) -
              (η : ℂ) * streakM12 β ν κ η l t *
                (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0) +
              (η : ℂ) * streakM22 β ν κ η l t *
                (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0)‖
          ≤ (Real.exp (min ν κ * yzNormSq η l * t) *
                ‖Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖) * (sc * ‖u3 0‖) +
            |η| * (Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM12 β ν κ η l t‖) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            |η| * (Real.exp (min ν κ * yzNormSq η l * t) * ‖streakM22 β ν κ η l t‖) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by
            have := mul_le_mul_of_nonneg_left htri hexp_pos.le
            linarith
        _ ≤ 1 * (sc * ‖u3 0‖) +
            |η| * (4 * yzNorm η l / (β * |(l : ℝ)|)) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            |η| * (2 * yzNorm η l / (β * |(l : ℝ)|)) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by gcongr
        _ = sc * (‖u3 0‖ + (4 * |η| / |(l : ℝ)|) * ‖u2 0‖ + (2 * |η| / yzNorm η l) * ‖θ 0‖) := by
            have h2 :
                |η| * (4 * yzNorm η l / (β * |(l : ℝ)|)) *
                  ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) =
                sc * ((4 * |η| / |(l : ℝ)|) * ‖u2 0‖) := by
              calc
                |η| * (4 * yzNorm η l / (β * |(l : ℝ)|)) *
                    ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖)
                  = (|η| * (4 * yzNorm η l / (β * |(l : ℝ)|)) *
                      (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))) * ‖u2 0‖ := by ring
                _ = (sc * (4 * |η| / |(l : ℝ)|)) * ‖u2 0‖ := by rw [hu2_coeff]
                _ = sc * ((4 * |η| / |(l : ℝ)|) * ‖u2 0‖) := by ring
            have h3 :
                |η| * (2 * yzNorm η l / (β * |(l : ℝ)|)) *
                  ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) =
                sc * ((2 * |η| / yzNorm η l) * ‖θ 0‖) := by
              calc
                |η| * (2 * yzNorm η l / (β * |(l : ℝ)|)) *
                    ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖)
                  = (|η| * (2 * yzNorm η l / (β * |(l : ℝ)|)) *
                      (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))) * ‖θ 0‖ := by ring
                _ = (sc * (2 * |η| / yzNorm η l)) * ‖θ 0‖ := by rw [hθ_coeff]
                _ = sc * ((2 * |η| / yzNorm η l) * ‖θ 0‖) := by ring
            rw [h2, h3]
            ring
    have hdiv := mul_le_mul_of_nonneg_left hh_norm
      (mul_nonneg (inv_nonneg.mpr hexp_pos.le) (inv_nonneg.mpr hsc_pos.le))
    rw [hexp_inv] at hdiv
    have hcancel_lhs :
        Real.exp (-min ν κ * yzNormSq η l * t) * sc⁻¹ *
          (Real.exp (min ν κ * yzNormSq η l * t) * (sc * ‖u3 t‖)) = ‖u3 t‖ := by
      have he : Real.exp (-min ν κ * yzNormSq η l * t) *
          Real.exp (min ν κ * yzNormSq η l * t) = 1 := by
        rw [← Real.exp_add]
        have : -min ν κ * yzNormSq η l * t + min ν κ * yzNormSq η l * t = 0 := by ring
        rw [this, Real.exp_zero]
      calc
        Real.exp (-min ν κ * yzNormSq η l * t) * sc⁻¹ *
            (Real.exp (min ν κ * yzNormSq η l * t) * (sc * ‖u3 t‖))
          = (Real.exp (-min ν κ * yzNormSq η l * t) * Real.exp (min ν κ * yzNormSq η l * t)) *
              (sc⁻¹ * sc) * ‖u3 t‖ := by ring
        _ = ‖u3 t‖ := by rw [he, inv_mul_cancel₀ hsc_ne, one_mul, one_mul]
    have hcancel_rhs :
        Real.exp (-min ν κ * yzNormSq η l * t) * sc⁻¹ *
          (sc * (‖u3 0‖ + (4 * |η| / |(l : ℝ)|) * ‖u2 0‖ + (2 * |η| / yzNorm η l) * ‖θ 0‖)) =
          Real.exp (-min ν κ * yzNormSq η l * t) *
            (‖u3 0‖ + (4 * |η| / |(l : ℝ)|) * ‖u2 0‖ + (2 * |η| / yzNorm η l) * ‖θ 0‖) := by
      rw [← mul_assoc, mul_assoc (Real.exp (-min ν κ * yzNormSq η l * t)),
        inv_mul_cancel₀ hsc_ne, mul_one]
    linarith [hdiv, hcancel_lhs, hcancel_rhs]
  · -- Bound on $\|\theta_0(t)\|$
    have hγ_norm :
        Real.exp (min ν κ * yzNormSq η l * t) *
          ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ t‖) ≤
        (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
          ((2 * yzNorm η l / |(l : ℝ)|) * ‖u2 0‖ + 3 * ‖θ 0‖) := by
      have hlhs :
          (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ t‖ =
            ‖((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ t‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hlhs, hγ_eq]
      have htri :
          ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (streakParamB β η l : ℂ) * streakSinc β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0) +
            Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              streakPhiPlus β ν κ η l t *
              (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0)‖ ≤
          streakParamB β η l *
              (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
                ‖streakSinc β ν κ η l t‖) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            (‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))‖ *
                ‖streakPhiPlus β ν κ η l t‖) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by
        have h1 := norm_add_le
          (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              (streakParamB β η l : ℂ) * streakSinc β ν κ η l t *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0))
          (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
              streakPhiPlus β ν κ η l t *
              (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0))
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_coup.le,
          Real.norm_of_nonneg
            (by positivity : 0 ≤ yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)),
          Real.norm_of_nonneg
            (by positivity : 0 ≤ yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))]
          at h1
        linarith
      have hb_sin :
          streakParamB β η l *
            (Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖) ≤ 2 := by
        calc
          streakParamB β η l * (Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖)
            ≤ streakParamB β η l * (2 / streakParamB β η l) := by gcongr
          _ = 2 := mul_div_cancel₀ _ (ne_of_gt hb_coup)
      have hu2_coeff :
          2 * (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) =
            (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
              (2 * yzNorm η l / |(l : ℝ)|) := by
        rw [ha_rpow3]
        calc
          2 * (yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))
            = (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                (2 * yzNorm η l / (|(l : ℝ)| ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))) := by
              field_simp [hb_ne, ha_ne]
          _ = (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                (2 * yzNorm η l / |(l : ℝ)|) := by rw [hb_rpow1]
      calc
        Real.exp (min ν κ * yzNormSq η l * t) *
            ‖Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                (streakParamB β η l : ℂ) * streakSinc β ν κ η l t *
                (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 0) +
              Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
                streakPhiPlus β ν κ η l t *
                (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ 0)‖
          ≤ (streakParamB β η l *
                (Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖)) *
              ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            (Real.exp (-streakParamA ν κ η l * t) * ‖streakPhiPlus β ν κ η l t‖) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by
            have := mul_le_mul_of_nonneg_left htri hexp_pos.le
            rw [← hem_norm]
            linarith
        _ ≤ 2 * ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) +
            3 * ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ 0‖) := by gcongr
        _ = (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
              ((2 * yzNorm η l / |(l : ℝ)|) * ‖u2 0‖ + 3 * ‖θ 0‖) := by
            have h1 :
                2 * ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖) =
                (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                  ((2 * yzNorm η l / |(l : ℝ)|) * ‖u2 0‖) := by
              calc
                2 * ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖u2 0‖)
                  = (2 * (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ))) * ‖u2 0‖ := by ring
                _ = ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                      (2 * yzNorm η l / |(l : ℝ)|)) * ‖u2 0‖ := by rw [hu2_coeff]
                _ = (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
                      ((2 * yzNorm η l / |(l : ℝ)|) * ‖u2 0‖) := by ring
            rw [h1]
            ring
    have hdiv := mul_le_mul_of_nonneg_left hγ_norm
      (mul_nonneg (inv_nonneg.mpr hexp_pos.le)
        (inv_nonneg.mpr (by positivity : 0 ≤ yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))))
    rw [hexp_inv] at hdiv
    have hcancel_lhs :
        Real.exp (-min ν κ * yzNormSq η l * t) *
          (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
          (Real.exp (min ν κ * yzNormSq η l * t) *
            ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ t‖)) = ‖θ t‖ := by
      have he : Real.exp (-min ν κ * yzNormSq η l * t) *
          Real.exp (min ν κ * yzNormSq η l * t) = 1 := by
        rw [← Real.exp_add]
        have : -min ν κ * yzNormSq η l * t + min ν κ * yzNormSq η l * t = 0 := by ring
        rw [this, Real.exp_zero]
      calc
        Real.exp (-min ν κ * yzNormSq η l * t) *
            (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
            (Real.exp (min ν κ * yzNormSq η l * t) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * ‖θ t‖))
          = (Real.exp (-min ν κ * yzNormSq η l * t) * Real.exp (min ν κ * yzNormSq η l * t)) *
              ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
                (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))) * ‖θ t‖ := by ring
        _ = ‖θ t‖ := by rw [he, inv_mul_cancel₀ hscale_γ, one_mul, one_mul]
    have hcancel_rhs :
        Real.exp (-min ν κ * yzNormSq η l * t) *
          (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ))⁻¹ *
          ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) *
            ((2 * yzNorm η l / |(l : ℝ)|) * ‖u2 0‖ + 3 * ‖θ 0‖)) =
          Real.exp (-min ν κ * yzNormSq η l * t) *
            ((2 * yzNorm η l / |(l : ℝ)|) * ‖u2 0‖ + 3 * ‖θ 0‖) := by
      rw [← mul_assoc, mul_assoc (Real.exp (-min ν κ * yzNormSq η l * t)),
        inv_mul_cancel₀ hscale_γ, mul_one]
    linarith [hdiv, hcancel_lhs, hcancel_rhs]

/-! ### Integration and summation over $z$-mean-free streak modes (Theorem 2) -/

private lemma yzNorm_le_yzBracket_pow_four (η : ℝ) (l : ℤ) :
    yzNorm η l ≤ yzBracket η l ^ 4 := by
  have hbr1 : 1 ≤ yzBracket η l := one_le_yzBracket η l
  have hyz_br : yzNorm η l ≤ yzBracket η l := by
    rw [yzNorm_def, yzBracket_def]
    exact Real.sqrt_le_sqrt (by linarith)
  exact hyz_br.trans (le_self_pow₀ hbr1 (by norm_num))

private lemma yzNormSq_sq_le_yzBracket_pow_four (η : ℝ) (l : ℤ) :
    yzNormSq η l ^ 2 ≤ yzBracket η l ^ 4 := by
  have hbr_sq : yzBracket η l ^ 2 = 1 + yzNormSq η l := by
    rw [yzBracket_def]
    exact Real.sq_sqrt (by linarith [yzNormSq_nonneg η l])
  have hyz_nn : 0 ≤ yzNormSq η l := yzNormSq_nonneg η l
  have hyz_le : yzNormSq η l ≤ yzBracket η l ^ 2 := by linarith
  calc
    yzNormSq η l ^ 2 ≤ (yzBracket η l ^ 2) ^ 2 := by gcongr
    _ = yzBracket η l ^ 4 := by ring

private lemma streak_l2_three_term_bound {ν κ : ℝ} (c1 c2 c3 : ℝ)
    (hν : 0 < ν) (hκ : 0 < κ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    {w f1 f2 f3 : ℤ → ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hpt : ∀ {l : ℤ}, l ≠ 0 → ∀ η : ℝ,
      ‖w l η‖ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
        (c1 * yzBracket η l ^ 4 * ‖f1 l η‖ +
          c2 * yzBracket η l ^ 4 * ‖f2 l η‖ +
          c3 * yzBracket η l ^ 4 * ‖f3 l η‖))
    (hint1 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖f1 l η‖ ^ 2))
    (hint2 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖f2 l η‖ ^ 2))
    (hint3 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖f3 l η‖ ^ 2))
    (hint_w : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ ‖w l η‖ ^ 2))
    (hsum1 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2))
    (hsum2 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2))
    (hsum3 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f3 l.1 η‖ ^ 2)) :
    Real.sqrt (streakNonzeroL2NormSq w) ≤
      Real.sqrt 3 * Real.exp (-min ν κ * t) *
        (c1 * Real.sqrt (streakNonzeroSobolevNormSq 4 f1) +
          c2 * Real.sqrt (streakNonzeroSobolevNormSq 4 f2) +
          c3 * Real.sqrt (streakNonzeroSobolevNormSq 4 f3)) := by
  let E : ℝ := Real.exp (-2 * min ν κ * t)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hmode : ∀ l : {l : ℤ // l ≠ 0},
      (∫ η : ℝ, ‖w l.1 η‖ ^ 2) ≤
        3 * E * ((∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2) * c1 ^ 2 +
          (∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2) * c2 ^ 2 +
          (∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f3 l.1 η‖ ^ 2) * c3 ^ 2) := by
    intro ⟨l, hl⟩
    have hj1 := hint1 l hl
    have hj2 := hint2 l hl
    have hj3 := hint3 l hl
    have hj12 : Integrable (fun η : ℝ ↦
        yzBracket η l ^ 8 * ‖f1 l η‖ ^ 2 * c1 ^ 2 +
          yzBracket η l ^ 8 * ‖f2 l η‖ ^ 2 * c2 ^ 2) :=
      (hj1.mul_const _).add (hj2.mul_const _)
    have hrhs :
        3 * E * ((∫ η : ℝ, yzBracket η l ^ 8 * ‖f1 l η‖ ^ 2) * c1 ^ 2 +
          (∫ η : ℝ, yzBracket η l ^ 8 * ‖f2 l η‖ ^ 2) * c2 ^ 2 +
          (∫ η : ℝ, yzBracket η l ^ 8 * ‖f3 l η‖ ^ 2) * c3 ^ 2) =
        ∫ η : ℝ, 3 * E * ((yzBracket η l ^ 8 * ‖f1 l η‖ ^ 2) * c1 ^ 2 +
          (yzBracket η l ^ 8 * ‖f2 l η‖ ^ 2) * c2 ^ 2 +
          (yzBracket η l ^ 8 * ‖f3 l η‖ ^ 2) * c3 ^ 2) := by
      rw [← integral_mul_const, ← integral_mul_const, ← integral_mul_const,
        ← integral_add (hj1.mul_const _) (hj2.mul_const _),
        ← integral_add hj12 (hj3.mul_const _),
        ← integral_const_mul]
    rw [hrhs]
    refine integral_mono (hint_w l hl)
      ((hj12.add (hj3.mul_const _)).const_mul _) fun η ↦ ?_
    have hexp_decay : (Real.exp (-min ν κ * yzNormSq η l * t)) ^ 2 ≤ E := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hmin_pos : 0 < min ν κ := lt_min hν hκ
      have hyz1 : 1 ≤ yzNormSq η l := one_le_yzNormSq_of_ne_zero η hl
      have h1 : min ν κ * t ≤ min ν κ * yzNormSq η l * t := by
        nlinarith [mul_nonneg hmin_pos.le ht]
      push_cast
      linarith
    have hsq3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      intro x y z
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have h2 : ‖w l η‖ ^ 2 ≤
        (Real.exp (-min ν κ * yzNormSq η l * t) *
          (c1 * yzBracket η l ^ 4 * ‖f1 l η‖ +
            c2 * yzBracket η l ^ 4 * ‖f2 l η‖ +
            c3 * yzBracket η l ^ 4 * ‖f3 l η‖)) ^ 2 := by
      have hb := hpt hl η
      gcongr
    rw [mul_pow] at h2
    have h3 := hsq3 (c1 * yzBracket η l ^ 4 * ‖f1 l η‖)
      (c2 * yzBracket η l ^ 4 * ‖f2 l η‖) (c3 * yzBracket η l ^ 4 * ‖f3 l η‖)
    have hpow_eq :
        (c1 * yzBracket η l ^ 4 * ‖f1 l η‖) ^ 2 +
          (c2 * yzBracket η l ^ 4 * ‖f2 l η‖) ^ 2 +
          (c3 * yzBracket η l ^ 4 * ‖f3 l η‖) ^ 2 =
        (yzBracket η l ^ 8 * ‖f1 l η‖ ^ 2) * c1 ^ 2 +
          (yzBracket η l ^ 8 * ‖f2 l η‖ ^ 2) * c2 ^ 2 +
          (yzBracket η l ^ 8 * ‖f3 l η‖ ^ 2) * c3 ^ 2 := by ring
    calc
      ‖w l η‖ ^ 2
        ≤ (Real.exp (-min ν κ * yzNormSq η l * t)) ^ 2 *
            (c1 * yzBracket η l ^ 4 * ‖f1 l η‖ +
              c2 * yzBracket η l ^ 4 * ‖f2 l η‖ +
              c3 * yzBracket η l ^ 4 * ‖f3 l η‖) ^ 2 := h2
      _ ≤ E * (3 * ((yzBracket η l ^ 8 * ‖f1 l η‖ ^ 2) * c1 ^ 2 +
            (yzBracket η l ^ 8 * ‖f2 l η‖ ^ 2) * c2 ^ 2 +
            (yzBracket η l ^ 8 * ‖f3 l η‖ ^ 2) * c3 ^ 2)) := by
          rw [← hpow_eq]
          gcongr
      _ = 3 * E * ((yzBracket η l ^ 8 * ‖f1 l η‖ ^ 2) * c1 ^ 2 +
            (yzBracket η l ^ 8 * ‖f2 l η‖ ^ 2) * c2 ^ 2 +
            (yzBracket η l ^ 8 * ‖f3 l η‖ ^ 2) * c3 ^ 2) := by ring
  have hsum_R : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      3 * E * ((∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2) * c1 ^ 2 +
        (∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2) * c2 ^ 2 +
        (∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f3 l.1 η‖ ^ 2) * c3 ^ 2)) :=
    (((hsum1.mul_right _).add (hsum2.mul_right _)).add (hsum3.mul_right _)).mul_left (3 * E)
  have hsum_L : Summable (fun l : {l : ℤ // l ≠ 0} ↦ ∫ η : ℝ, ‖w l.1 η‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hmode hsum_R
  have htsum := hsum_L.tsum_le_tsum hmode hsum_R
  rw [streakNonzeroL2NormSq_def, streakNonzeroSobolevNormSq_def,
    streakNonzeroSobolevNormSq_def, streakNonzeroSobolevNormSq_def]
  have h2_4 : (2 : ℝ) * (4 : ℝ) = 8 := by norm_num
  have hbr_rw : ∀ (φ : ℤ → ℝ → ℂ) (l : {l : ℤ // l ≠ 0}),
      (∫ η : ℝ, yzBracket η l.1 ^ ((2 : ℝ) * (4 : ℝ)) * ‖φ l.1 η‖ ^ 2) =
      (∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖φ l.1 η‖ ^ 2) := by
    intro φ l
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [h2_4]
    norm_cast
  simp_rw [hbr_rw]
  have htsum_split :
      (∑' i : {l : ℤ // l ≠ 0},
        ((∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f1 i.1 η‖ ^ 2) * c1 ^ 2 +
          (∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f2 i.1 η‖ ^ 2) * c2 ^ 2 +
          (∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f3 i.1 η‖ ^ 2) * c3 ^ 2)) =
      (∑' i : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f1 i.1 η‖ ^ 2) * c1 ^ 2 +
        (∑' i : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f2 i.1 η‖ ^ 2) * c2 ^ 2 +
        (∑' i : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f3 i.1 η‖ ^ 2) * c3 ^ 2 := by
    have hs12 : Summable (fun i : {l : ℤ // l ≠ 0} ↦
        (∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f1 i.1 η‖ ^ 2) * c1 ^ 2 +
          (∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f2 i.1 η‖ ^ 2) * c2 ^ 2) :=
      (hsum1.mul_right _).add (hsum2.mul_right _)
    rw [Summable.tsum_add hs12 (hsum3.mul_right _),
      Summable.tsum_add (hsum1.mul_right _) (hsum2.mul_right _),
      tsum_mul_right, tsum_mul_right, tsum_mul_right]
  have hsum_123 :
      Summable (fun i : {l : ℤ // l ≠ 0} ↦
        (∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f1 i.1 η‖ ^ 2) * c1 ^ 2 +
          (∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f2 i.1 η‖ ^ 2) * c2 ^ 2 +
          (∫ η : ℝ, yzBracket η i.1 ^ 8 * ‖f3 i.1 η‖ ^ 2) * c3 ^ 2) :=
    ((hsum1.mul_right _).add (hsum2.mul_right _)).add (hsum3.mul_right _)
  rw [hsum_123.tsum_mul_left (3 * E), htsum_split] at htsum
  have hsqrt_le := Real.sqrt_le_sqrt htsum
  have hE_sqrt : Real.sqrt E = Real.exp (-min ν κ * t) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hE_sqrt] at hsqrt_le
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    apply Real.sqrt_le_sqrt
    calc
      a + b ≤ a + 2 * (Real.sqrt a * Real.sqrt b) + b := by
          nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
      _ = Real.sqrt a ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt b ^ 2 := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
      _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring
  have hT1_nn :
      0 ≤ ∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2 :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
  have hT2_nn :
      0 ≤ ∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2 :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
  have hT3_nn :
      0 ≤ ∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f3 l.1 η‖ ^ 2 :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
  have h1 := hsqrt_add
    ((∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2) * c1 ^ 2 +
      (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2) * c2 ^ 2)
    ((∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f3 l.1 η‖ ^ 2) * c3 ^ 2)
    (add_nonneg (mul_nonneg hT1_nn (sq_nonneg c1)) (mul_nonneg hT2_nn (sq_nonneg c2)))
    (mul_nonneg hT3_nn (sq_nonneg c3))
  have h2 := hsqrt_add
    ((∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2) * c1 ^ 2)
    ((∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2) * c2 ^ 2)
    (mul_nonneg hT1_nn (sq_nonneg c1))
    (mul_nonneg hT2_nn (sq_nonneg c2))
  simp only [Real.sqrt_mul hT1_nn, Real.sqrt_mul hT2_nn, Real.sqrt_mul hT3_nn,
    Real.sqrt_sq hc1, Real.sqrt_sq hc2, Real.sqrt_sq hc3] at h1 h2
  have hfac_nn : 0 ≤ Real.sqrt 3 * Real.exp (-min ν κ * t) := by positivity
  calc
    Real.sqrt (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, ‖w l.1 η‖ ^ 2)
      ≤ Real.sqrt 3 * Real.exp (-min ν κ * t) *
          Real.sqrt ((∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2) *
              c1 ^ 2 +
            (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2) *
              c2 ^ 2 +
            (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f3 l.1 η‖ ^ 2) *
              c3 ^ 2) := hsqrt_le
    _ ≤ Real.sqrt 3 * Real.exp (-min ν κ * t) *
          (Real.sqrt (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2) *
              c1 +
            Real.sqrt (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2) *
              c2 +
            Real.sqrt (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f3 l.1 η‖ ^ 2) *
              c3) := by
        gcongr
        linarith
    _ = Real.sqrt 3 * Real.exp (-min ν κ * t) *
          (c1 *
              Real.sqrt (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f1 l.1 η‖ ^ 2) +
            c2 *
              Real.sqrt (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f2 l.1 η‖ ^ 2) +
            c3 *
              Real.sqrt
                (∑' l : {l : ℤ // l ≠ 0}, ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖f3 l.1 η‖ ^ 2)) := by
        ring

/-- Theorem 2 (`thm:noliftup`, eq. (1.12) of `CZDZ-Linear3DBoussinesq.tex`, with the sharp
$\frac{|\nu - \kappa|}{\beta^2} + \frac{1}{\beta}$ scaling when $\nu \neq \kappa$) on
$z$-mean-free streak modes ($l \neq 0$):
$$\sqrt{\|u^1_{0,\neq z}(t)\|_{L^2}^2} \le \sqrt{3} e^{-\min\{\nu,\kappa\} t}
\left(\sqrt{\|u^1_{0,\neq z}(0)\|_{H^4}^2} +
\left(\frac{4|\nu - \kappa|}{\beta^2} + \frac{2}{\beta}\right)
\sqrt{\|u^2_{0,\neq z}(0)\|_{H^4}^2} +
\frac{4}{\beta} \sqrt{\|\theta_{0,\neq z}(0)\|_{H^4}^2}\right).$$ -/
theorem thm_noliftup_u1 {β ν κ : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hκ : 0 < κ)
    {u1 u2 u3 θ : ℝ → ℤ → ℝ → ℂ}
    (hsol : ∀ (η : ℝ) {l : ℤ}, l ≠ 0 →
      IsZeroFourierSol β ν κ η l
        (fun t ↦ u1 t l η) (fun t ↦ u2 t l η) (fun t ↦ u3 t l η) (fun t ↦ θ t l η))
    (hint_u1 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖u1 0 l η‖ ^ 2))
    (hint_u2 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖u2 0 l η‖ ^ 2))
    (hint_θ : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖θ 0 l η‖ ^ 2))
    (hint_t_u1 : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖u1 t l η‖ ^ 2))
    (hsum_u1 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖u1 0 l.1 η‖ ^ 2))
    (hsum_u2 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖u2 0 l.1 η‖ ^ 2))
    (hsum_θ : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖θ 0 l.1 η‖ ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (streakNonzeroL2NormSq (u1 t)) ≤
      Real.sqrt 3 * Real.exp (-min ν κ * t) *
        (Real.sqrt (streakNonzeroSobolevNormSq 4 (u1 0)) +
          (4 * |ν - κ| / β ^ 2 + 2 / β) * Real.sqrt (streakNonzeroSobolevNormSq 4 (u2 0)) +
          (4 / β) * Real.sqrt (streakNonzeroSobolevNormSq 4 (θ 0))) := by
  have hb := streak_l2_three_term_bound 1 (4 * |ν - κ| / β ^ 2 + 2 / β) (4 / β)
    hν hκ (by norm_num) (by positivity) (by positivity) ht
    (fun {l} hl η ↦ ?_) hint_u1 hint_u2 hint_θ (fun l hl ↦ hint_t_u1 t l ht hl)
    hsum_u1 hsum_u2 hsum_θ
  · simpa only [one_mul] using hb
  · have hpt := (streak_mode_pointwise_bounds hβ hν hκ η hl (hsol η hl) ht).1
    have hl_abs : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
    have hl_sq : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith [sq_abs (l : ℝ)]
    have hbr1 : 1 ≤ yzBracket η l := one_le_yzBracket η l
    have hbr4 : 1 ≤ yzBracket η l ^ 4 := one_le_pow₀ hbr1
    have hyz_nn : 0 ≤ yzNormSq η l := yzNormSq_nonneg η l
    have h1 : 4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) ≤
        (4 * |ν - κ| / β ^ 2) * yzBracket η l ^ 4 := by
      have hd : 4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) ≤
          4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * 1) := by gcongr
      have hn : 4 * |ν - κ| * yzNormSq η l ^ 2 ≤ 4 * |ν - κ| * yzBracket η l ^ 4 := by
        have := yzNormSq_sq_le_yzBracket_pow_four η l
        gcongr
      calc
        4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2)
          ≤ 4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * 1) := hd
        _ = (4 * |ν - κ| * yzNormSq η l ^ 2) / β ^ 2 := by ring
        _ ≤ (4 * |ν - κ| * yzBracket η l ^ 4) / β ^ 2 := by gcongr
        _ = (4 * |ν - κ| / β ^ 2) * yzBracket η l ^ 4 := by ring
    have h2 : 2 * yzNorm η l / (β * |(l : ℝ)|) ≤ (2 / β) * yzBracket η l ^ 4 := by
      have hyz0 : 0 ≤ yzNorm η l := Real.sqrt_nonneg _
      have hd : 2 * yzNorm η l / (β * |(l : ℝ)|) ≤ 2 * yzNorm η l / (β * 1) := by gcongr
      have hn : yzNorm η l ≤ yzBracket η l ^ 4 := yzNorm_le_yzBracket_pow_four η l
      calc
        2 * yzNorm η l / (β * |(l : ℝ)|)
          ≤ 2 * yzNorm η l / (β * 1) := hd
        _ = (2 * yzNorm η l) / β := by ring
        _ ≤ (2 * yzBracket η l ^ 4) / β := by gcongr
        _ = (2 / β) * yzBracket η l ^ 4 := by ring
    have hcoeff :
        4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
          2 * yzNorm η l / (β * |(l : ℝ)|) ≤
        (4 * |ν - κ| / β ^ 2 + 2 / β) * yzBracket η l ^ 4 := by linarith
    have hexp_nn : 0 ≤ Real.exp (-min ν κ * yzNormSq η l * t) := (Real.exp_pos _).le
    calc
      ‖u1 t l η‖
        ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
            (‖u1 0 l η‖ +
              (4 * |ν - κ| * yzNormSq η l ^ 2 / (β ^ 2 * (l : ℝ) ^ 2) +
                2 * yzNorm η l / (β * |(l : ℝ)|)) * ‖u2 0 l η‖ +
              (4 / β) * ‖θ 0 l η‖) := hpt
      _ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
            (1 * yzBracket η l ^ 4 * ‖u1 0 l η‖ +
              (4 * |ν - κ| / β ^ 2 + 2 / β) * yzBracket η l ^ 4 * ‖u2 0 l η‖ +
              (4 / β) * yzBracket η l ^ 4 * ‖θ 0 l η‖) := by
          gcongr
          · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
          · exact le_mul_of_one_le_right (by positivity) hbr4

/-- Combined $\beta$-dependent constant in Theorem 2 (`thm:noliftup`, eq. (1.11)). -/
noncomputable def streakNoLiftUpConst (β ν κ : ℝ) : ℝ :=
  Real.sqrt 3 * (9 + (4 * |ν - κ| / β ^ 2 + 2 / β) + 4 / β)

/-- Theorem 2 (`thm:noliftup`, eq. (1.11) of `CZDZ-Linear3DBoussinesq.tex`, on $z$-mean-free streak
modes $l \neq 0$): for $\beta > 0$ and $\nu, \kappa > 0$,
$$\sqrt{\|u^1_{0,\neq z}(t)\|_{L^2}^2} + \sqrt{\|u^2_{0,\neq z}(t)\|_{L^2}^2} +
\sqrt{\|u^3_{0,\neq z}(t)\|_{L^2}^2} + \sqrt{\|\theta_{0,\neq z}(t)\|_{L^2}^2} \le
C(\beta, \nu, \kappa) e^{-\min\{\nu, \kappa\} t}
\left(\sqrt{\|u^1_{0,\neq z}(0)\|_{H^4}^2} + \sqrt{\|u^2_{0,\neq z}(0)\|_{H^4}^2} +
\sqrt{\|u^3_{0,\neq z}(0)\|_{H^4}^2} + \sqrt{\|\theta_{0,\neq z}(0)\|_{H^4}^2}\right).$$ -/
theorem thm_noliftup {β ν κ : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hκ : 0 < κ)
    {u1 u2 u3 θ : ℝ → ℤ → ℝ → ℂ}
    (hsol : ∀ (η : ℝ) {l : ℤ}, l ≠ 0 →
      IsZeroFourierSol β ν κ η l
        (fun t ↦ u1 t l η) (fun t ↦ u2 t l η) (fun t ↦ u3 t l η) (fun t ↦ θ t l η))
    (hint_u1 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖u1 0 l η‖ ^ 2))
    (hint_u2 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖u2 0 l η‖ ^ 2))
    (hint_u3 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖u3 0 l η‖ ^ 2))
    (hint_θ : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖θ 0 l η‖ ^ 2))
    (hint_t_u1 : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖u1 t l η‖ ^ 2))
    (hint_t_u2 : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖u2 t l η‖ ^ 2))
    (hint_t_u3 : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖u3 t l η‖ ^ 2))
    (hint_t_θ : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖θ t l η‖ ^ 2))
    (hsum_u1 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖u1 0 l.1 η‖ ^ 2))
    (hsum_u2 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖u2 0 l.1 η‖ ^ 2))
    (hsum_u3 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖u3 0 l.1 η‖ ^ 2))
    (hsum_θ : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖θ 0 l.1 η‖ ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (streakNonzeroL2NormSq (u1 t)) + Real.sqrt (streakNonzeroL2NormSq (u2 t)) +
        Real.sqrt (streakNonzeroL2NormSq (u3 t)) + Real.sqrt (streakNonzeroL2NormSq (θ t)) ≤
      streakNoLiftUpConst β ν κ * Real.exp (-min ν κ * t) *
        (Real.sqrt (streakNonzeroSobolevNormSq 4 (u1 0)) +
          Real.sqrt (streakNonzeroSobolevNormSq 4 (u2 0)) +
          Real.sqrt (streakNonzeroSobolevNormSq 4 (u3 0)) +
          Real.sqrt (streakNonzeroSobolevNormSq 4 (θ 0))) := by
  have hb1 := thm_noliftup_u1 hβ hν hκ hsol hint_u1 hint_u2 hint_θ hint_t_u1
    hsum_u1 hsum_u2 hsum_θ ht
  have hb2 := streak_l2_three_term_bound 0 3 2 hν hκ (by norm_num) (by norm_num) (by norm_num) ht
    (fun {l} hl η ↦ ?_) hint_u1 hint_u2 hint_θ (fun l hl ↦ hint_t_u2 t l ht hl)
    hsum_u1 hsum_u2 hsum_θ
  · have hb3 := streak_l2_three_term_bound 1 4 2 hν hκ (by norm_num) (by norm_num) (by norm_num) ht
      (fun {l} hl η ↦ ?_) hint_u3 hint_u2 hint_θ (fun l hl ↦ hint_t_u3 t l ht hl)
      hsum_u3 hsum_u2 hsum_θ
    · have hb4 := streak_l2_three_term_bound 0 2 3 hν hκ
        (by norm_num) (by norm_num) (by norm_num) ht
        (fun {l} hl η ↦ ?_) hint_u1 hint_u2 hint_θ (fun l hl ↦ hint_t_θ t l ht hl)
        hsum_u1 hsum_u2 hsum_θ
      · set S1 := Real.sqrt (streakNonzeroSobolevNormSq 4 (u1 0))
        set S2 := Real.sqrt (streakNonzeroSobolevNormSq 4 (u2 0))
        set S3 := Real.sqrt (streakNonzeroSobolevNormSq 4 (u3 0))
        set S4 := Real.sqrt (streakNonzeroSobolevNormSq 4 (θ 0))
        have hS1 : 0 ≤ S1 := Real.sqrt_nonneg _
        have hS2 : 0 ≤ S2 := Real.sqrt_nonneg _
        have hS3 : 0 ≤ S3 := Real.sqrt_nonneg _
        have hS4 : 0 ≤ S4 := Real.sqrt_nonneg _
        set A : ℝ := 4 * |ν - κ| / β ^ 2 + 2 / β
        have hA : 0 ≤ A := by positivity
        have hexp_nn : 0 ≤ Real.exp (-min ν κ * t) := (Real.exp_pos _).le
        have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
        simp only [zero_mul, zero_add, one_mul] at hb2 hb3 hb4
        have hsum_all :
            Real.sqrt (streakNonzeroL2NormSq (u1 t)) + Real.sqrt (streakNonzeroL2NormSq (u2 t)) +
              Real.sqrt (streakNonzeroL2NormSq (u3 t)) + Real.sqrt (streakNonzeroL2NormSq (θ t)) ≤
            Real.sqrt 3 * Real.exp (-min ν κ * t) *
              (S1 + (A + 9) * S2 + S3 + (4 / β + 7) * S4) := by
          calc
            Real.sqrt (streakNonzeroL2NormSq (u1 t)) + Real.sqrt (streakNonzeroL2NormSq (u2 t)) +
                Real.sqrt (streakNonzeroL2NormSq (u3 t)) + Real.sqrt (streakNonzeroL2NormSq (θ t))
              ≤ Real.sqrt 3 * Real.exp (-min ν κ * t) * (S1 + A * S2 + (4 / β) * S4) +
                  Real.sqrt 3 * Real.exp (-min ν κ * t) * (3 * S2 + 2 * S4) +
                  Real.sqrt 3 * Real.exp (-min ν κ * t) * (S3 + 4 * S2 + 2 * S4) +
                  Real.sqrt 3 * Real.exp (-min ν κ * t) * (2 * S2 + 3 * S4) := by linarith
            _ = Real.sqrt 3 * Real.exp (-min ν κ * t) *
                  (S1 + (A + 9) * S2 + S3 + (4 / β + 7) * S4) := by ring
        have hdom :
            S1 + (A + 9) * S2 + S3 + (4 / β + 7) * S4 ≤
              (9 + A + 4 / β) * (S1 + S2 + S3 + S4) := by
          have h1 : S1 ≤ (9 + A + 4 / β) * S1 := by
            have : (1 : ℝ) ≤ 9 + A + 4 / β := by linarith [show (0 : ℝ) < 4 / β by positivity]
            nlinarith
          have h2 : (A + 9) * S2 ≤ (9 + A + 4 / β) * S2 := by
            have : A + 9 ≤ 9 + A + 4 / β := by linarith [show (0 : ℝ) < 4 / β by positivity]
            nlinarith
          have h3 : S3 ≤ (9 + A + 4 / β) * S3 := by
            have : (1 : ℝ) ≤ 9 + A + 4 / β := by linarith [show (0 : ℝ) < 4 / β by positivity]
            nlinarith
          have h4 : (4 / β + 7) * S4 ≤ (9 + A + 4 / β) * S4 := by
            have : 4 / β + 7 ≤ 9 + A + 4 / β := by linarith
            nlinarith
          linarith [mul_add (9 + A + 4 / β) (S1 + S2 + S3) S4,
            mul_add (9 + A + 4 / β) (S1 + S2) S3, mul_add (9 + A + 4 / β) S1 S2]
        calc
          Real.sqrt (streakNonzeroL2NormSq (u1 t)) + Real.sqrt (streakNonzeroL2NormSq (u2 t)) +
              Real.sqrt (streakNonzeroL2NormSq (u3 t)) + Real.sqrt (streakNonzeroL2NormSq (θ t))
            ≤ Real.sqrt 3 * Real.exp (-min ν κ * t) *
                (S1 + (A + 9) * S2 + S3 + (4 / β + 7) * S4) := hsum_all
          _ ≤ Real.sqrt 3 * Real.exp (-min ν κ * t) *
                ((9 + A + 4 / β) * (S1 + S2 + S3 + S4)) := by gcongr
          _ = streakNoLiftUpConst β ν κ * Real.exp (-min ν κ * t) * (S1 + S2 + S3 + S4) := by
              unfold streakNoLiftUpConst
              dsimp only [A]
              ring
      · have hpt := (streak_mode_pointwise_bounds hβ hν hκ η hl (hsol η hl) ht).2.2.2
        have hl_abs : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
        have hbr1 : 1 ≤ yzBracket η l := one_le_yzBracket η l
        have hbr4 : 1 ≤ yzBracket η l ^ 4 := one_le_pow₀ hbr1
        have hyz0 : 0 ≤ yzNorm η l := Real.sqrt_nonneg _
        have hdiv : 2 * yzNorm η l / |(l : ℝ)| ≤ 2 * yzBracket η l ^ 4 := by
          have hd : 2 * yzNorm η l / |(l : ℝ)| ≤ 2 * yzNorm η l / 1 := by gcongr
          have hn : yzNorm η l ≤ yzBracket η l ^ 4 := yzNorm_le_yzBracket_pow_four η l
          linarith
        have hexp_nn : 0 ≤ Real.exp (-min ν κ * yzNormSq η l * t) := (Real.exp_pos _).le
        calc
          ‖θ t l η‖
            ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
                ((2 * yzNorm η l / |(l : ℝ)|) * ‖u2 0 l η‖ + 3 * ‖θ 0 l η‖) := hpt
          _ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
                (0 * yzBracket η l ^ 4 * ‖u1 0 l η‖ +
                  2 * yzBracket η l ^ 4 * ‖u2 0 l η‖ +
                  3 * yzBracket η l ^ 4 * ‖θ 0 l η‖) := by
              simp only [zero_mul, zero_add]
              gcongr
              linarith
    · have hpt := (streak_mode_pointwise_bounds hβ hν hκ η hl (hsol η hl) ht).2.2.1
      have hl_abs : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
      have hbr1 : 1 ≤ yzBracket η l := one_le_yzBracket η l
      have hbr4 : 1 ≤ yzBracket η l ^ 4 := one_le_pow₀ hbr1
      have hη_le : |η| ≤ yzNorm η l := by
        rw [yzNorm_def, yzNormSq_def, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (l : ℝ)])
      have hc1 : 4 * |η| / |(l : ℝ)| ≤ 4 * yzBracket η l ^ 4 := by
        have hd : 4 * |η| / |(l : ℝ)| ≤ 4 * |η| / 1 := by gcongr
        have hn : |η| ≤ yzBracket η l ^ 4 := hη_le.trans (yzNorm_le_yzBracket_pow_four η l)
        linarith
      have hc2 : 2 * |η| / yzNorm η l ≤ 2 * yzBracket η l ^ 4 := by
        have hdiv : 2 * |η| / yzNorm η l ≤ 2 := by
          rw [div_le_iff₀ (yzNorm_pos_of_ne_zero η hl)]
          linarith
        nlinarith
      have hexp_nn : 0 ≤ Real.exp (-min ν κ * yzNormSq η l * t) := (Real.exp_pos _).le
      calc
        ‖u3 t l η‖
          ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
              (‖u3 0 l η‖ + (4 * |η| / |(l : ℝ)|) * ‖u2 0 l η‖ +
                (2 * |η| / yzNorm η l) * ‖θ 0 l η‖) := hpt
        _ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
              (1 * yzBracket η l ^ 4 * ‖u3 0 l η‖ +
                4 * yzBracket η l ^ 4 * ‖u2 0 l η‖ +
                2 * yzBracket η l ^ 4 * ‖θ 0 l η‖) := by
            gcongr
            exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  · have hpt := (streak_mode_pointwise_bounds hβ hν hκ η hl (hsol η hl) ht).2.1
    have hl_abs : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
    have hbr1 : 1 ≤ yzBracket η l := one_le_yzBracket η l
    have hbr4 : 1 ≤ yzBracket η l ^ 4 := one_le_pow₀ hbr1
    have hl_le : |(l : ℝ)| ≤ yzNorm η l := by
      rw [yzNorm_def, yzNormSq_def, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have hc2 : 2 * |(l : ℝ)| / yzNorm η l ≤ 2 * yzBracket η l ^ 4 := by
      have hdiv : 2 * |(l : ℝ)| / yzNorm η l ≤ 2 := by
        rw [div_le_iff₀ (yzNorm_pos_of_ne_zero η hl)]
        linarith
      nlinarith
    have hexp_nn : 0 ≤ Real.exp (-min ν κ * yzNormSq η l * t) := (Real.exp_pos _).le
    calc
      ‖u2 t l η‖
        ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
            (3 * ‖u2 0 l η‖ + (2 * |(l : ℝ)| / yzNorm η l) * ‖θ 0 l η‖) := hpt
      _ ≤ Real.exp (-min ν κ * yzNormSq η l * t) *
            (0 * yzBracket η l ^ 4 * ‖u1 0 l η‖ +
              3 * yzBracket η l ^ 4 * ‖u2 0 l η‖ +
              2 * yzBracket η l ^ 4 * ‖θ 0 l η‖) := by
          simp only [zero_mul, zero_add]
          gcongr
          linarith

end Papers.arxiv_2309_06426
