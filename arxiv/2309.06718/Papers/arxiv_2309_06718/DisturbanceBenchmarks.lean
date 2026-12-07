module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v2), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2309_06718.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section V Multi-Harmonic Disturbance, Counterexamples, and Repaired Sharp Bounds

Concrete analysis of the Section V multi-harmonic disturbance
$w(t) = 5 \sin t + 2 \cos(2 t) + 4 \sin(3 t) + 3 \cos(4 t)$ for `arXiv:2309.06718v2`, including the
exact Chebyshev polynomial representation $w(t) = P(\sin t)$, global extremum bounds,
counterexamples disproving the claimed bounds $\omega_0 = 8$ (Example 1) and
$\omega_0 = 11$ (Example 2), and integer-sharp repaired Assumption 1 certificates `(10, 26)` and
`(14, 37)`, proved under standard Lean axioms.

## Main declarations

* `exDisturbanceScalar`, `ex1Disturbance`, `ex2Disturbance`, `exDistPoly`, `exDistPolyDeriv`,
  `exDisturbanceScalar_eq_poly`, `hasDerivAt_exDisturbanceScalar`,
  `deriv_exDisturbanceScalar_sq_eq`.
* `example1_disturbance_le_8`, `exDisturbanceScalar_bounds`, `abs_exDisturbanceScalar_le`,
  `deriv_exDisturbanceScalar_sq_le`, `exDisturbanceScalar_seven_pi_div_four`.
* `example1_disturbance_omega0_gt_9`, `example1_disturbance_not_bounded_by_8`,
  `example2_disturbance_omega0_gt_13`, `example2_disturbance_not_bounded_by_11`,
  `example1_disturbance_omega1_gt_25`, `example2_disturbance_omega1_gt_36`.
* `satisfiesDisturbanceBound_ex1Disturbance`, `satisfiesDisturbanceBound_ex2Disturbance`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v2`), Section V (lines 610 and 656):
* Example 1 scalar disturbance $w(t) = 5 \sin t + 2 \cos(2 t) + 4 \sin(3 t) + 3 \cos(4 t)$
  (line 610): `exDisturbanceScalar`, `ex1Disturbance`, `satisfiesDisturbanceBound_ex1Disturbance`.
* Example 2 force disturbance $F_d(t) = [w(t), w(t)]^\top$ (line 656): `ex2Disturbance`,
  `satisfiesDisturbanceBound_ex2Disturbance`.

## Formalization notes

In `main.tex` (`arXiv:2309.06718v2`), Section V:
1. Line 610 claims that $w(t)$ satisfies Assumption 1 (`SatisfiesDisturbanceBound`) with
   $\omega_0 = 8, \omega_1 = 26$. While $w(t) \le 8$ holds globally (`example1_disturbance_le_8`),
   at $t_0 = 7\pi/4 \ge 0$ one has $w(7\pi/4) = -\frac{9\sqrt{2}}{2} - 3 < -9$, so $|w(7\pi/4)| > 9$
   (`example1_disturbance_not_bounded_by_8`, `example1_disturbance_omega0_gt_9`). The proved global
   enclosure is $[-79/8, 8]$ (via SOS decompositions with strictly positive remainders $13/64$ and
   $71/240$; the actual global range is approximately $[-9.37, 7.36]$), making
   $\omega_0 = 10, \omega_1 = 26$ the smallest valid integer constants
   (`satisfiesDisturbanceBound_ex1Disturbance`, `example1_disturbance_omega1_gt_25`).
2. Line 656 claims that $F_d(t) = [w(t), w(t)]^\top$ satisfies Assumption 1 with
   $\omega_0 = 11, \omega_1 = 37$. At $t_0 = 7\pi/4 \ge 0$, $\|F_d(7\pi/4)\|_2 = 9 + 3\sqrt{2} > 13$
   (`example2_disturbance_not_bounded_by_11`, `example2_disturbance_omega0_gt_13`). The smallest
   valid integer constants are $\omega_0 = 14, \omega_1 = 37$
   (`satisfiesDisturbanceBound_ex2Disturbance`, `example2_disturbance_omega1_gt_36`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_06718

section BenchmarkDisturbance

/-- Scalar multi-harmonic benchmark disturbance signal
$w(t) = 5 \sin t + 2 \cos(2 t) + 4 \sin(3 t) + 3 \cos(4 t)$. -/
def exDisturbanceScalar (t : ℝ) : ℝ :=
  5 * Real.sin t + 2 * Real.cos (2 * t) + 4 * Real.sin (3 * t) + 3 * Real.cos (4 * t)

/-- Definitional unfolding of `exDisturbanceScalar`. -/
theorem exDisturbanceScalar_def (t : ℝ) : exDisturbanceScalar t =
    5 * Real.sin t + 2 * Real.cos (2 * t) + 4 * Real.sin (3 * t) + 3 * Real.cos (4 * t) := rfl

/-- Single-channel disturbance vector $w(t) e_0 \in \mathbb{R}^1$ for Example 1. -/
def ex1Disturbance (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  exDisturbanceScalar t • EuclideanSpace.single 0 1

/-- Definitional unfolding of `ex1Disturbance`. -/
theorem ex1Disturbance_def (t : ℝ) :
    ex1Disturbance t = exDisturbanceScalar t • EuclideanSpace.single 0 1 := rfl

@[simp, grind =] theorem ex1Disturbance_apply (t : ℝ) (i : Fin 1) :
    (ex1Disturbance t).ofLp i = exDisturbanceScalar t := by fin_cases i; simp [ex1Disturbance_def]

/-- Two-channel force disturbance $F_d(t) = [w(t), w(t)]^\top \in \mathbb{R}^2$ for Example 2. -/
def ex2Disturbance (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  exDisturbanceScalar t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

/-- Definitional unfolding of `ex2Disturbance`. -/
theorem ex2Disturbance_def (t : ℝ) : ex2Disturbance t =
    exDisturbanceScalar t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := rfl

@[simp, grind =] theorem ex2Disturbance_apply (t : ℝ) (i : Fin 2) :
    (ex2Disturbance t).ofLp i = exDisturbanceScalar t := by
  fin_cases i <;> simp [ex2Disturbance_def]

/-- Quartic Chebyshev polynomial $P(s) = 24 s^4 - 16 s^3 - 28 s^2 + 17 s + 5$. -/
def exDistPoly (s : ℝ) : ℝ := 24 * s ^ 4 - 16 * s ^ 3 - 28 * s ^ 2 + 17 * s + 5

/-- Definitional unfolding of `exDistPoly`. -/
theorem exDistPoly_def (s : ℝ) :
    exDistPoly s = 24 * s ^ 4 - 16 * s ^ 3 - 28 * s ^ 2 + 17 * s + 5 := rfl

/-- Derivative polynomial $P'(s) = 96 s^3 - 48 s^2 - 56 s + 17$ of `exDistPoly`. -/
def exDistPolyDeriv (s : ℝ) : ℝ := 96 * s ^ 3 - 48 * s ^ 2 - 56 * s + 17

/-- Definitional unfolding of `exDistPolyDeriv`. -/
theorem exDistPolyDeriv_def (s : ℝ) :
    exDistPolyDeriv s = 96 * s ^ 3 - 48 * s ^ 2 - 56 * s + 17 := rfl

/-- Exact Chebyshev polynomial representation `exDisturbanceScalar t = exDistPoly (Real.sin t)`. -/
theorem exDisturbanceScalar_eq_poly (t : ℝ) :
    exDisturbanceScalar t = exDistPoly (Real.sin t) := by
  have hc2 : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hs3 : Real.sin (3 * t) = 3 * Real.sin t - 4 * Real.sin t ^ 3 := by
    rw [show 3 * t = 2 * t + t by ring, Real.sin_add, Real.sin_two_mul, hc2]
    calc 2 * Real.sin t * Real.cos t * Real.cos t + (1 - 2 * Real.sin t ^ 2) * Real.sin t
        = 2 * Real.sin t * Real.cos t ^ 2 + (1 - 2 * Real.sin t ^ 2) * Real.sin t := by ring
      _ = 3 * Real.sin t - 4 * Real.sin t ^ 3 := by rw [Real.cos_sq']; ring
  have hc4 : Real.cos (4 * t) = 8 * Real.sin t ^ 4 - 8 * Real.sin t ^ 2 + 1 := by
    rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul, hc2]; ring
  rw [exDisturbanceScalar_def, exDistPoly_def, hc2, hs3, hc4]; ring

private lemma hasDerivAt_exDistPoly (s : ℝ) : HasDerivAt exDistPoly (exDistPolyDeriv s) s := by
  rw [funext exDistPoly_def, exDistPolyDeriv_def]
  exact ((((((hasDerivAt_id s).pow 4).const_mul 24).sub
    (((hasDerivAt_id s).pow 3).const_mul 16)).sub
    (((hasDerivAt_id s).pow 2).const_mul 28)).add
    ((hasDerivAt_id s).const_mul 17) |>.add_const 5).congr_deriv (by norm_num; ring)

/-- Exact derivative $\dot{w}(t) = (\cos t) P'(\sin t)$ of `exDisturbanceScalar`. -/
theorem hasDerivAt_exDisturbanceScalar (t : ℝ) :
    HasDerivAt exDisturbanceScalar (Real.cos t * exDistPolyDeriv (Real.sin t)) t := by
  have hcomp := (hasDerivAt_exDistPoly (Real.sin t)).comp t (Real.hasDerivAt_sin t)
  rw [show exDistPoly ∘ Real.sin = exDisturbanceScalar from
    funext fun τ ↦ (exDisturbanceScalar_eq_poly τ).symm] at hcomp
  exact hcomp.congr_deriv (mul_comm _ _)

/-- Squared derivative identity $(\dot{w}(t))^2 = (1 - \sin^2 t) P'(\sin t)^2$. -/
theorem deriv_exDisturbanceScalar_sq_eq (t : ℝ) :
    deriv exDisturbanceScalar t ^ 2 = (1 - Real.sin t ^ 2) * exDistPolyDeriv (Real.sin t) ^ 2 := by
  rw [(hasDerivAt_exDisturbanceScalar t).deriv, mul_pow, Real.cos_sq']

/-- Diagnostic one-sided upper bound `exDisturbanceScalar t ≤ 8` for all $t \in \mathbb{R}$. -/
theorem example1_disturbance_le_8 (t : ℝ) : exDisturbanceScalar t ≤ 8 := by
  rw [exDisturbanceScalar_eq_poly]; set s := Real.sin t
  have hs : 0 ≤ 1 - s ^ 2 := by rw [← Real.cos_sq' t]; exact sq_nonneg _
  have hsos : 8 - exDistPoly s =
      24 * (1 - s ^ 2) * (s - 1 / 3) ^ 2 + (20 / 3) * (s - 3 / 40) ^ 2 + 71 / 240 := by
    rw [exDistPoly_def]; ring
  linarith [show 0 ≤ 24 * (1 - s ^ 2) * (s - 1 / 3) ^ 2 + (20 / 3) * (s - 3 / 40) ^ 2 + 71 / 240
    by positivity]

/-- Sharp global two-sided bounds $-\frac{79}{8} \le w(t) \le 8$ on `exDisturbanceScalar`. -/
theorem exDisturbanceScalar_bounds (t : ℝ) :
    -79 / 8 ≤ exDisturbanceScalar t ∧ exDisturbanceScalar t ≤ 8 := by
  refine ⟨?_, example1_disturbance_le_8 t⟩
  rw [exDisturbanceScalar_eq_poly]; set s := Real.sin t
  have hsos : exDistPoly s + 79 / 8 =
      24 * (s ^ 2 - s / 3 - 3 / 4) ^ 2 + (16 / 3) * (s + 15 / 32) ^ 2 + 13 / 64 := by
    rw [exDistPoly_def]; ring
  linarith [show 0 ≤ 24 * (s ^ 2 - s / 3 - 3 / 4) ^ 2 + (16 / 3) * (s + 15 / 32) ^ 2 + 13 / 64
    by positivity]

/-- Sharp rational amplitude bound $|w(t)| \le \frac{79}{8}$ for all $t \in \mathbb{R}$. -/
theorem abs_exDisturbanceScalar_le (t : ℝ) : |exDisturbanceScalar t| ≤ 79 / 8 :=
  abs_le.mpr ⟨by linarith [(exDisturbanceScalar_bounds t).1],
    by linarith [(exDisturbanceScalar_bounds t).2]⟩

/-- Global squared-derivative bound $(\dot{w}(t))^2 \le 676 = 26^2$ for all $t \in \mathbb{R}$. -/
theorem deriv_exDisturbanceScalar_sq_le (t : ℝ) : deriv exDisturbanceScalar t ^ 2 ≤ 676 := by
  rw [deriv_exDisturbanceScalar_sq_eq, exDistPolyDeriv_def]; set s := Real.sin t
  let A : ℝ := 96 * s ^ 4 - 48 * s ^ 3 - (3929 / 32) * s ^ 2 + (515 / 16) * s + 139 / 8
  let B : ℝ := -(1921 / 32) * s ^ 3 + (29 / 32) * s ^ 2 + (1431 / 32) * s + 281 / 32
  let R : ℝ := 8191 + 114 * s - 71 * s ^ 2 + 1320 * s ^ 3 - 1036 * s ^ 4 -
    2246 * s ^ 5 + 2303 * s ^ 6
  have hsos : 676 - (1 - s ^ 2) * (96 * s ^ 3 - 48 * s ^ 2 - 56 * s + 17) ^ 2 =
      A ^ 2 + B ^ 2 + R / 1024 := by dsimp only [A, B, R]; ring
  have hs_abs : |s| ≤ 1 := Real.abs_sin_le_one t
  have hs1 : -1 ≤ s ∧ s ≤ 1 := abs_le.mp hs_abs
  have hs2 : s ^ 2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg s) hs_abs (n := 2)
  have hs3 : -1 ≤ s ^ 3 :=
    (abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs_abs : |s ^ 3| ≤ 1)).1
  have hs4 : s ^ 4 ≤ 1 :=
    (abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs_abs : |s ^ 4| ≤ 1)).2
  have hs5 : s ^ 5 ≤ 1 :=
    (abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs_abs : |s ^ 5| ≤ 1)).2
  have hs6 : 0 ≤ s ^ 6 := by positivity
  have hR_pos : 0 ≤ R := by dsimp only [R]; linarith [hs1.1, hs2, hs3, hs4, hs5, hs6]
  linarith [show 0 ≤ A ^ 2 + B ^ 2 + R / 1024 by positivity]

/-- Exact evaluation $w(7\pi/4) = -\frac{9\sqrt{2}}{2} - 3 < -9$ at $t_0 = \frac{7\pi}{4} \ge 0$. -/
theorem exDisturbanceScalar_seven_pi_div_four :
    exDisturbanceScalar (7 * Real.pi / 4) = -9 * Real.sqrt 2 / 2 - 3 ∧
      exDisturbanceScalar (7 * Real.pi / 4) < -9 := by
  have hsin : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 7 * Real.pi / 4 = -(Real.pi / 4) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_neg, Real.sin_pi_div_four]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hval : exDisturbanceScalar (7 * Real.pi / 4) = -9 * Real.sqrt 2 / 2 - 3 := by
    rw [exDisturbanceScalar_eq_poly, hsin, exDistPoly_def]
    calc 24 * (-(Real.sqrt 2 / 2)) ^ 4 - 16 * (-(Real.sqrt 2 / 2)) ^ 3 -
            28 * (-(Real.sqrt 2 / 2)) ^ 2 + 17 * -(Real.sqrt 2 / 2) + 5
        = (3 / 2) * (Real.sqrt 2 ^ 2) ^ 2 + 2 * Real.sqrt 2 ^ 2 * Real.sqrt 2 -
            7 * Real.sqrt 2 ^ 2 - (17 / 2) * Real.sqrt 2 + 5 := by ring
      _ = -9 * Real.sqrt 2 / 2 - 3 := by rw [hsq2]; ring
  refine ⟨hval, ?_⟩; rw [hval]
  have hsq : (12 : ℝ) ^ 2 < (9 * Real.sqrt 2) ^ 2 := by rw [mul_pow, hsq2]; norm_num
  have h12 : (12 : ℝ) < 9 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma norm_single0_fin1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp

private lemma norm_sq_smul_ones_fin2 (c : ℝ) :
    ‖c • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)‖ ^ 2 =
      2 * c ^ 2 := by
  have he00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by simp
  have he01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
  have he10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by simp
  have he11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by simp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, he00, he01, he10, he11]; ring

private lemma norm_ex1Disturbance (t : ℝ) : ‖ex1Disturbance t‖ = |exDisturbanceScalar t| := by
  rw [ex1Disturbance_def, norm_smul, Real.norm_eq_abs, norm_single0_fin1, mul_one]

private lemma norm_sq_ex2Disturbance (t : ℝ) :
    ‖ex2Disturbance t‖ ^ 2 = 2 * exDisturbanceScalar t ^ 2 := by
  rw [ex2Disturbance_def, norm_sq_smul_ones_fin2]

/-- Integer amplitude sharpness for `ex1Disturbance`: any valid $(\omega_0, \omega_1)$ satisfies
$\omega_0 > 9$. -/
theorem example1_disturbance_omega0_gt_9 (ω₀ ω₁ : ℝ)
    (hw : SatisfiesDisturbanceBound ex1Disturbance ω₀ ω₁) : 9 < ω₀ := by
  have hle := hw.norm_le (by positivity : (0 : ℝ) ≤ 7 * Real.pi / 4)
  rw [norm_ex1Disturbance] at hle; have hlt := exDisturbanceScalar_seven_pi_div_four.2
  rw [abs_of_neg (by linarith)] at hle; linarith

/-- Source-errata counterexample: `ex1Disturbance` violates `SatisfiesDisturbanceBound` for
$\omega_0 = 8, \omega_1 = 26$. -/
theorem example1_disturbance_not_bounded_by_8 :
    ¬ SatisfiesDisturbanceBound ex1Disturbance 8 26 :=
  fun h ↦ by linarith [example1_disturbance_omega0_gt_9 8 26 h]

/-- Integer amplitude sharpness for `ex2Disturbance`: any valid $(\omega_0, \omega_1)$ satisfies
$\omega_0 > 13$. -/
theorem example2_disturbance_omega0_gt_13 (ω₀ ω₁ : ℝ)
    (hw : SatisfiesDisturbanceBound ex2Disturbance ω₀ ω₁) : 13 < ω₀ := by
  have hle := hw.norm_le (by positivity : (0 : ℝ) ≤ 7 * Real.pi / 4)
  have hω₀_pos := hw.omega0_pos; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : ‖ex2Disturbance (7 * Real.pi / 4)‖ ^ 2 = (9 + 3 * Real.sqrt 2) ^ 2 := by
    rw [norm_sq_ex2Disturbance, exDisturbanceScalar_seven_pi_div_four.1]
    calc 2 * (-9 * Real.sqrt 2 / 2 - 3) ^ 2
        = (81 / 2) * Real.sqrt 2 ^ 2 + 54 * Real.sqrt 2 + 18 := by ring
      _ = 81 + 54 * Real.sqrt 2 + 9 * Real.sqrt 2 ^ 2 := by rw [hsq2]; ring
      _ = (9 + 3 * Real.sqrt 2) ^ 2 := by ring
  have hgt4 : (4 : ℝ) < 3 * Real.sqrt 2 := by
    have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by rw [mul_pow, hsq2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [hnorm_sq] at hle_sq; nlinarith

/-- Source-errata counterexample: `ex2Disturbance` violates `SatisfiesDisturbanceBound` for
$\omega_0 = 11, \omega_1 = 37$. -/
theorem example2_disturbance_not_bounded_by_11 :
    ¬ SatisfiesDisturbanceBound ex2Disturbance 11 37 :=
  fun h ↦ by linarith [example2_disturbance_omega0_gt_13 11 37 h]

private lemma hasDerivAt_ex1Disturbance (t : ℝ) :
    HasDerivAt ex1Disturbance (deriv exDisturbanceScalar t • EuclideanSpace.single 0 1) t := by
  rw [funext ex1Disturbance_def]
  exact ((hasDerivAt_exDisturbanceScalar t).differentiableAt.hasDerivAt).smul_const _

private lemma hasDerivAt_ex2Disturbance (t : ℝ) :
    HasDerivAt ex2Disturbance (deriv exDisturbanceScalar t •
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) t := by
  rw [funext ex2Disturbance_def]
  exact ((hasDerivAt_exDisturbanceScalar t).differentiableAt.hasDerivAt).smul_const _

private lemma exists_nonneg_sin_eq_neg_quarter : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ Real.sin t₀ = -1 / 4 := by
  have hpi : Real.pi ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hmem : (1 / 4 : ℝ) ∈ Set.Icc (-Real.sin Real.pi) (-Real.sin (3 * Real.pi / 2)) := by
    rw [Real.sin_pi, hsin_3pi2]; norm_num
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc hpi Real.continuous_sin.neg.continuousOn hmem
  change -Real.sin t₀ = 1 / 4 at ht₀_eq
  exact ⟨t₀, le_trans Real.pi_pos.le ht₀_mem.1, by linarith⟩

/-- Integer derivative sharpness for `ex1Disturbance`: any valid $(\omega_0, \omega_1)$ satisfies
$\omega_1 > 25$. -/
theorem example1_disturbance_omega1_gt_25 (ω₀ ω₁ : ℝ)
    (hw : SatisfiesDisturbanceBound ex1Disturbance ω₀ ω₁) : 25 < ω₁ := by
  obtain ⟨t₀, ht₀, hsin⟩ := exists_nonneg_sin_eq_neg_quarter
  have hω₁_pos := hw.omega1_pos
  have hd_eq : derivWithin ex1Disturbance (Set.Ici 0) t₀ =
      deriv exDisturbanceScalar t₀ • EuclideanSpace.single 0 1 := by
    rw [(hasDerivAt_ex1Disturbance t₀).differentiableAt.derivWithin (uniqueDiffOn_Ici 0 t₀ ht₀),
      (hasDerivAt_ex1Disturbance t₀).deriv]
  have hle := hw.norm_derivWithin_le ht₀
  rw [hd_eq, norm_smul, Real.norm_eq_abs, norm_single0_fin1, mul_one] at hle
  have hsq_val : deriv exDisturbanceScalar t₀ ^ 2 = 42135 / 64 := by
    rw [deriv_exDisturbanceScalar_sq_eq, hsin, exDistPolyDeriv_def]; norm_num
  have hle_sq : deriv exDisturbanceScalar t₀ ^ 2 ≤ ω₁ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  nlinarith

/-- Integer derivative sharpness for `ex2Disturbance`: any valid $(\omega_0, \omega_1)$ satisfies
$\omega_1 > 36$. -/
theorem example2_disturbance_omega1_gt_36 (ω₀ ω₁ : ℝ)
    (hw : SatisfiesDisturbanceBound ex2Disturbance ω₀ ω₁) : 36 < ω₁ := by
  obtain ⟨t₀, ht₀, hsin⟩ := exists_nonneg_sin_eq_neg_quarter
  have hω₁_pos := hw.omega1_pos
  have hd_eq : derivWithin ex2Disturbance (Set.Ici 0) t₀ =
      deriv exDisturbanceScalar t₀ • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
    rw [(hasDerivAt_ex2Disturbance t₀).differentiableAt.derivWithin (uniqueDiffOn_Ici 0 t₀ ht₀),
      (hasDerivAt_ex2Disturbance t₀).deriv]
  have hnorm_sq : ‖derivWithin ex2Disturbance (Set.Ici 0) t₀‖ ^ 2 = 42135 / 32 := by
    rw [hd_eq, norm_sq_smul_ones_fin2, deriv_exDisturbanceScalar_sq_eq, hsin, exDistPolyDeriv_def]
    norm_num
  have hle_sq := pow_le_pow_left₀ (norm_nonneg _) (hw.norm_derivWithin_le ht₀) 2
  nlinarith

/-- Sharp repaired disturbance bound `(10, 26)` for `ex1Disturbance`. -/
theorem satisfiesDisturbanceBound_ex1Disturbance :
    SatisfiesDisturbanceBound ex1Disturbance 10 26 := by
  refine SatisfiesDisturbanceBound.of_differentiable (by norm_num) (by norm_num)
    (fun t ↦ (hasDerivAt_ex1Disturbance t).differentiableAt) (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · rw [norm_ex1Disturbance]; exact (abs_exDisturbanceScalar_le t).trans (by norm_num)
  · rw [(hasDerivAt_ex1Disturbance t).deriv, norm_smul, Real.norm_eq_abs, norm_single0_fin1,
      mul_one]
    have hsq := deriv_exDisturbanceScalar_sq_le t
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg (deriv exDisturbanceScalar t)]

/-- Sharp repaired disturbance bound `(14, 37)` for `ex2Disturbance`. -/
theorem satisfiesDisturbanceBound_ex2Disturbance :
    SatisfiesDisturbanceBound ex2Disturbance 14 37 := by
  refine SatisfiesDisturbanceBound.of_differentiable (by norm_num) (by norm_num)
    (fun t ↦ (hasDerivAt_ex2Disturbance t).differentiableAt) (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · have h79 := pow_le_pow_left₀ (abs_nonneg _) (abs_exDisturbanceScalar_le t) 2
    have hsq : ‖ex2Disturbance t‖ ^ 2 ≤ 14 ^ 2 := by
      rw [norm_sq_ex2Disturbance, ← sq_abs]; linarith
    nlinarith [norm_nonneg (ex2Disturbance t)]
  · rw [(hasDerivAt_ex2Disturbance t).deriv]
    have hsq : ‖deriv exDisturbanceScalar t •
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)‖ ^ 2 ≤ 37 ^ 2 := by
      rw [norm_sq_smul_ones_fin2]; linarith [deriv_exDisturbanceScalar_sq_le t]
    nlinarith [norm_nonneg (deriv exDisturbanceScalar t •
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1))]

end BenchmarkDisturbance

end Papers.arxiv_2309_06718
