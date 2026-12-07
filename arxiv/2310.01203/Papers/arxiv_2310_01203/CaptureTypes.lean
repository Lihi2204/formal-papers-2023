module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braulio Mora, Alexander Von Moll, Isaac
   Weintraub, David W. Casbeer, and Animesh Chakravarthy, "Escape from an Orbiting Pursuer with a
   Nonzero Capture Radius", arXiv:2310.01203 (v1), https://arxiv.org/abs/2310.01203v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01203.Kinematics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Point Capture, Exit Point Capture, and Tangent Capture

Closed-form geometry, initial-angle formulas, angular capture ranges, terminal relative-distance
derivatives, interior early-capture phenomena, and parameter-regime comparisons for point capture,
exit point capture, and tangent capture in `arXiv:2310.01203v1`, proved in Lean with standard
axioms on `EuclideanSpace ℝ (Fin 2)`:

* **Aim-point angle and inverse heading**: exit polar angle `aimAngle`, chord distance
  `aimChordDist`, horizontal-axis equivalence with `exitDist`, inverse heading `aimHeading`, and
  upper/lower half-ring `arccos` formulas.
* **Point capture (`ρ = 0`)**: `travelTime`, orientation-signed `pursuerArcDist`, `pcInitialAngle`,
  `pcRange`, modulo-`2π` characterization `capturesBeforeEscape_zero_iff`, and clockwise sign
  counterexample `erratum_pointCapture_literal_cw_fails`.
* **Exit point capture (`ρ > 0`) and interior two-crossing capture**: `excOffsetAngle`,
  `excFinalAngle`, `excInitialAngle`, `excRange`, clockwise sign counterexample
  `erratum_excInitialAngle_literal_cw_fails`, terminal derivative `excTerminalDistRate`
  (`hasDerivAt_losDist_excInitialAngle_exitTime`), analytical two-crossing theorem
  `exists_earlier_strict_capture_of_excTerminalDistRate_pos`, and benchmark
  `benchmark_exc_earlier_capture`.
* **Tangent capture (`ρ > 0`), vector loop closure, and range comparison**: `tacPerpVec`,
  `tacDiscriminant`, `tacDist`, `tacPursuerPoint`, unsquared-sine radicand counterexample
  `erratum_tacDist_literal_unsquared_sin_fails`, `tacChordLen`, `tacOffsetAngle`, `tacFinalAngle`,
  `tacInitialAngle`, `tacRange`, polar identity `tacPursuerPoint_eq_smul_unitDir_tacFinalAngle`,
  capture before escape when `tacDist ≤ exitDist`, `benchmark_tac_vs_exc_comparison`, and
  `exists_gamma_tacRange_gt_excRange`.

## Main declarations

* `Papers.arxiv_2310_01203.aimAngle`, `Papers.arxiv_2310_01203.aimChordDist`,
  `Papers.arxiv_2310_01203.aimHeading`,
  `Papers.arxiv_2310_01203.exitPoint_eq_smul_unitDir_aimAngle`,
  `Papers.arxiv_2310_01203.exitDist_evaderAxisInit_eq_aimChordDist`,
  `Papers.arxiv_2310_01203.aimHeading_eq_pi_sub_arccos`,
  `Papers.arxiv_2310_01203.unitDir_aimHeading_eq_pi_add_arccos`.
* `Papers.arxiv_2310_01203.travelTime`, `Papers.arxiv_2310_01203.pursuerArcDist`,
  `Papers.arxiv_2310_01203.pcInitialAngle`, `Papers.arxiv_2310_01203.pcRange`,
  `Papers.arxiv_2310_01203.capturesBeforeEscape_zero_iff`,
  `Papers.arxiv_2310_01203.erratum_pointCapture_literal_cw_fails`.
* `Papers.arxiv_2310_01203.excOffsetAngle`, `Papers.arxiv_2310_01203.excFinalAngle`,
  `Papers.arxiv_2310_01203.excInitialAngle`, `Papers.arxiv_2310_01203.excRange`,
  `Papers.arxiv_2310_01203.losDist_excInitialAngle_exitTime`,
  `Papers.arxiv_2310_01203.erratum_excInitialAngle_literal_cw_fails`,
  `Papers.arxiv_2310_01203.excTerminalDistRate`,
  `Papers.arxiv_2310_01203.hasDerivAt_losDist_excInitialAngle_exitTime`,
  `Papers.arxiv_2310_01203.exists_earlier_strict_capture_of_excTerminalDistRate_pos`,
  `Papers.arxiv_2310_01203.benchmark_exc_earlier_capture`.
* `Papers.arxiv_2310_01203.tacPerpVec`, `Papers.arxiv_2310_01203.tacDiscriminant`,
  `Papers.arxiv_2310_01203.tacDist`, `Papers.arxiv_2310_01203.tacDist_quadratic_eq`,
  `Papers.arxiv_2310_01203.tacPursuerPoint`, `Papers.arxiv_2310_01203.tacDistLiteral`,
  `Papers.arxiv_2310_01203.erratum_tacDist_literal_unsquared_sin_fails`,
  `Papers.arxiv_2310_01203.tacChordLen`, `Papers.arxiv_2310_01203.tacOffsetAngle`,
  `Papers.arxiv_2310_01203.tacFinalAngle`, `Papers.arxiv_2310_01203.tacInitialAngle`,
  `Papers.arxiv_2310_01203.tacRange`,
  `Papers.arxiv_2310_01203.tacPursuerPoint_eq_smul_unitDir_tacFinalAngle`,
  `Papers.arxiv_2310_01203.capturesBeforeEscape_tacInitialAngle`,
  `Papers.arxiv_2310_01203.benchmark_tac_vs_exc_comparison`,
  `Papers.arxiv_2310_01203.exists_gamma_tacRange_gt_excRange`.

## Source correspondence

* `ContainmentRingMoraACC24.tex`:
  - Eqs. (14)–(20) (lines 229–268): `aimAngle`, `aimChordDist`, `aimHeading`, `travelTime`,
    `pursuerArcDist`, `pcInitialAngle`, `pcRange`, `capturesBeforeEscape_zero_iff`.
  - Eqs. (21)–(24) and Fig. 4 (lines 271–302): `excOffsetAngle`, `excFinalAngle`,
    `excInitialAngle`, `excRange`, `excTerminalDistRate`,
    `hasDerivAt_losDist_excInitialAngle_exitTime`,
    `exists_earlier_strict_capture_of_excTerminalDistRate_pos`,
    `benchmark_exc_earlier_capture`.
  - Eqs. (25)–(35) and Fig. 6 (lines 312–375): `tacPerpVec`, `tacDiscriminant`, `tacDist`,
    `tacDist_quadratic_eq`, `tacPursuerPoint`, `tacChordLen`, `tacOffsetAngle`, `tacFinalAngle`,
    `tacInitialAngle`, `tacRange`, `tacPursuerPoint_eq_smul_unitDir_tacFinalAngle`,
    `capturesBeforeEscape_tacInitialAngle`, `benchmark_tac_vs_exc_comparison`,
    `exists_gamma_tacRange_gt_excRange`.

## Formalization Notes

* **Clockwise vs. counter-clockwise sign in initial and final pursuer angles**
  (`arXiv:2310.01203v1`, Section III-A, line 220 and Eq. (17) at line 248): Section III-A
  specifies clockwise motion (`a = -1` in Eq. (2) at line 151 and Eq. (11) at line 188,
  $\dot{\theta}_P = -v_P/R$), for which Eq. (17) (line 248) and Eq. (21) (line 273) write positive
  arc length $R(\theta_{P0} - \theta_{Pf})$, whereas Eqs. (19), (23), (24), (34), and (35) (lines
  259, 283, 288, 357, 362) write minus signs corresponding to counter-clockwise motion (`a = 1`).
  Introducing `-a` unifies `a ^ 2 = 1`; see `erratum_pointCapture_literal_cw_fails` and
  `erratum_excInitialAngle_literal_cw_fails`.
* **Missing square on $\sin \psi_E$ in the tangent-capture radicand** (`arXiv:2310.01203v1`,
  Section III-A3, Eq. (32), lines 331–339): Solving
  $\overline{EI}^2 + (2 x_E \cos \psi_E)\overline{EI} +
  (x_E^2 + \rho^2 - 2 x_E \rho \sin \psi_E - R^2) = 0$ gives reduced discriminant
  $-x_E^2 \sin^2 \psi_E + 2 x_E \rho \sin \psi_E - \rho^2 + R^2$, whereas Eq. (32) (line 338)
  omits the exponent `2` on the first $\sin \psi_E$; see `tacDiscriminant`, `tacDist`, and
  `erratum_tacDist_literal_unsquared_sin_fails`.
-/

public section

namespace Papers.arxiv_2310_01203

open Filter Metric Set
open scoped EuclideanGeometry InnerProductSpace Real Topology

/-! ### Private Planar Geometry and Trigonometric Helpers -/

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma eq_of_sq_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hsqrt := congrArg Real.sqrt h; rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at hsqrt

private lemma sqrt_Ioo {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlo : a ^ 2 < x)
    (hhi : x < b ^ 2) : a < Real.sqrt x ∧ Real.sqrt x < b :=
  ⟨by rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) hlo,
   by rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt ((sq_nonneg a).trans hlo.le) hhi⟩

private lemma unitDir_eq_unitDir_iff {α β : ℝ} :
    EuclideanGeometry.unitDir α = EuclideanGeometry.unitDir β ↔
      ∃ k : ℤ, α = β + k * (2 * Real.pi) := by
  constructor
  · intro h
    have hc : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) := by
      rw [← EuclideanGeometry.planeToComplexL2_unitDir,
        ← EuclideanGeometry.planeToComplexL2_unitDir, h]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hc
    refine ⟨k, Complex.ofReal_injective (mul_left_injective₀ Complex.I_ne_zero ?_)⟩
    dsimp only; rw [hk]; push_cast; ring
  · rintro ⟨k, rfl⟩
    simpa [add_comm, mul_comm] using EuclideanGeometry.unitDir_periodic.int_mul k β

private lemma lt_arcsin_of_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : y < Real.arcsin y := by
  simpa [Real.sin_arcsin (by linarith) hy1] using Real.sin_lt (Real.arcsin_pos.mpr hy0)

private lemma arcsin_lt_of_le_sub_cube {y b : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ Real.pi / 2) (h : y ≤ b - b ^ 3 / 6) : Real.arcsin y < b := by
  have hsin_lt : Real.sin (Real.arcsin y) < Real.sin b := by
    rw [Real.sin_arcsin (by linarith) hy1]; exact h.trans_lt (Real.sin_gt_sub_cube hb0)
  by_contra hge; push Not at hge
  linarith [Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (Real.arcsin_le_pi_div_two y) hge]

private lemma sin_eight_pi_div_five_bounds :
    Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) ∧
      -31 / 32 < Real.sin (8 * Real.pi / 5) ∧ Real.sin (8 * Real.pi / 5) < -19 / 20 := by
  have hsin_eq : Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_neg]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination hs5 / 8
  have hsin2_sq : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
    have hsq : ((Real.sqrt 5 - 1) / 4) ^ 2 = (6 - 2 * Real.sqrt 5) / 16 := by
      linear_combination hs5 / 16
    rw [hcos2, hsq] at hcs; linarith
  obtain ⟨h5_lo, h5_hi⟩ := sqrt_Ioo (x := 5) (a := 89 / 40) (b := 9 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsin_nn : 0 ≤ Real.sin (2 * Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hlo : (19 / 20 : ℝ) < Real.sin (2 * Real.pi / 5) := by nlinarith
  have hhi : Real.sin (2 * Real.pi / 5) < 31 / 32 := by nlinarith
  exact ⟨hsin_eq, by linarith, by linarith⟩

/-! ### Section 1: Aim-Point Angle, Law of Cosines, and Inverse Evader Heading -/

/-- Polar aim-point angle $\theta_F = \mathrm{arctan2}(y_F, x_F) \in (-\pi, \pi]$ of
`exitPoint pE0 R ψE`. -/
noncomputable def aimAngle (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) : ℝ :=
  Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)

/-- Definitional unfolding of `aimAngle`. -/
theorem aimAngle_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    aimAngle pE0 R ψE = Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) := by
  rw [aimAngle]

/-- Values of `aimAngle pE0 R ψE` lie in `(-π, π]`. -/
theorem aimAngle_mem_Ioc (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    aimAngle pE0 R ψE ∈ Set.Ioc (-Real.pi) Real.pi := Real.arctan2_mem_Ioc _ _

/-- Polar representation `exitPoint pE0 R ψE = R • unitDir (aimAngle pE0 R ψE)` for `‖pE0‖ < R`. -/
theorem exitPoint_eq_smul_unitDir_aimAngle {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (ψE : ℝ) :
    exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir (aimAngle pE0 R ψE) := by
  have hsqrt : Real.sqrt (exitPoint pE0 R ψE 0 ^ 2 + exitPoint pE0 R ψE 1 ^ 2) = R := by
    rw [← norm_sq_fin2, Real.sqrt_sq (norm_nonneg _), norm_exitPoint hp]
  apply planar_ext
  · rw [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_zero]
    exact (Real.norm_mul_cos_arctan2 _ _).symm.trans (by rw [hsqrt, aimAngle_def])
  · rw [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_one]
    exact (Real.norm_mul_sin_arctan2 _ _).symm.trans (by rw [hsqrt, aimAngle_def])

/-- Along the horizontal axis with `|r| < R` and heading `ψE = 0`, `aimAngle` is `0`. -/
@[simp, grind =] theorem aimAngle_evaderAxisInit_zero {r R : ℝ} (hr : |r| < R) :
    aimAngle (evaderAxisInit r) R 0 = 0 := by
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg r) hr
  have hd : exitDist (evaderAxisInit r) R 0 = R - r := by
    rw [exitDist_evaderAxisInit]; simp [Real.sqrt_sq hR.le]; ring
  rw [aimAngle_def, exitPoint_apply_zero, exitPoint_apply_one, hd]
  simp [Real.arctan2_eq_zero_iff, hR.le]

/-- Law-of-cosines exit segment length $\overline{EF} = \sqrt{R^2 + r^2 - 2 R r \cos \theta_F}$. -/
noncomputable def aimChordDist (R r θF : ℝ) : ℝ :=
  Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θF)

/-- Definitional unfolding of `aimChordDist`. -/
theorem aimChordDist_def (R r θF : ℝ) :
    aimChordDist R r θF = Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θF) := by
  rw [aimChordDist]

/-- At the center `r = 0`, `aimChordDist R 0 θF = |R|`. -/
@[simp, grind =] theorem aimChordDist_zero_right (R θF : ℝ) : aimChordDist R 0 θF = |R| := by
  simp [aimChordDist_def, Real.sqrt_sq_eq_abs]

/-- Euclidean distance between `R • unitDir θF` and `evaderAxisInit r` equals `aimChordDist`. -/
theorem dist_smul_unitDir_evaderAxisInit (R r θF : ℝ) :
    dist (R • EuclideanGeometry.unitDir θF) (evaderAxisInit r) = aimChordDist R r θF := by
  rw [← Real.sqrt_sq dist_nonneg, EuclideanGeometry.dist_sq_eq, aimChordDist_def]; congr 1
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_zero,
    EuclideanGeometry.unitDir_apply_one, evaderAxisInit_apply_zero, evaderAxisInit_apply_one]
  linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θF

/-- Strict positivity of `aimChordDist R r θF` for `0 ≤ r < R`. -/
theorem aimChordDist_pos {R r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (θF : ℝ) :
    0 < aimChordDist R r θF := by
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hr
  have hmul : 2 * R * r * Real.cos θF ≤ 2 * R * r :=
    mul_le_of_le_one_right (by positivity) (Real.cos_le_one θF)
  have hid : (R - r) ^ 2 = R ^ 2 + r ^ 2 - 2 * R * r := by ring
  exact Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos (sub_pos.mpr hr)])

/-- Forward Law-of-Cosines identity: for `0 ≤ r < R`, `exitDist` from `evaderAxisInit r` equals
`aimChordDist R r (aimAngle (evaderAxisInit r) R ψE)`. -/
theorem exitDist_evaderAxisInit_eq_aimChordDist {R r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (ψE : ℝ) :
    exitDist (evaderAxisInit r) R ψE = aimChordDist R r (aimAngle (evaderAxisInit r) R ψE) := by
  have hp : ‖evaderAxisInit r‖ < R := by rw [norm_evaderAxisInit, abs_of_nonneg hr0]; exact hr
  rw [← dist_smul_unitDir_evaderAxisInit, ← exitPoint_eq_smul_unitDir_aimAngle hp, exitPoint_def,
    dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (exitDist_pos hp ψE).le,
    EuclideanGeometry.norm_unitDir, mul_one]

/-- Constant evader heading $\psi_E = \mathrm{arctan2}(R \sin \theta_F, R \cos \theta_F - r)$ from
`evaderAxisInit r = (r, 0)` toward `R • unitDir θF`. -/
noncomputable def aimHeading (R r θF : ℝ) : ℝ :=
  Real.arctan2 (R * Real.sin θF) (R * Real.cos θF - r)

/-- Definitional unfolding of `aimHeading`. -/
theorem aimHeading_def (R r θF : ℝ) :
    aimHeading R r θF = Real.arctan2 (R * Real.sin θF) (R * Real.cos θF - r) := by rw [aimHeading]

/-- Values of `aimHeading R r θF` lie in `(-π, π]`. -/
theorem aimHeading_mem_Ioc (R r θF : ℝ) :
    aimHeading R r θF ∈ Set.Ioc (-Real.pi) Real.pi := Real.arctan2_mem_Ioc _ _

/-- At `θF = 0` with `r < R`, `aimHeading R r 0 = 0`. -/
@[simp, grind =] theorem aimHeading_zero {R r : ℝ} (hr : r < R) : aimHeading R r 0 = 0 := by
  rw [aimHeading_def, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, Real.arctan2_eq_zero_iff]
  exact ⟨by linarith, rfl⟩

/-- Horizontal component recovery `aimChordDist R r θF * cos (aimHeading R r θF) = R cos θF - r`. -/
theorem aimChordDist_mul_cos_aimHeading (R r θF : ℝ) :
    aimChordDist R r θF * Real.cos (aimHeading R r θF) = R * Real.cos θF - r := by
  have hrad : R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θF =
      (R * Real.cos θF - r) ^ 2 + (R * Real.sin θF) ^ 2 := by
    linear_combination -R ^ 2 * Real.cos_sq_add_sin_sq θF
  rw [aimChordDist_def, hrad, aimHeading_def, Real.norm_mul_cos_arctan2]

/-- Vertical component recovery `aimChordDist R r θF * sin (aimHeading R r θF) = R sin θF`. -/
theorem aimChordDist_mul_sin_aimHeading (R r θF : ℝ) :
    aimChordDist R r θF * Real.sin (aimHeading R r θF) = R * Real.sin θF := by
  have hrad : R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θF =
      (R * Real.cos θF - r) ^ 2 + (R * Real.sin θF) ^ 2 := by
    linear_combination -R ^ 2 * Real.cos_sq_add_sin_sq θF
  rw [aimChordDist_def, hrad, aimHeading_def, Real.norm_mul_sin_arctan2]

/-- Inverse exit-distance theorem: for `0 ≤ r < R`, heading `aimHeading R r θF` from
`evaderAxisInit r` produces exit distance `aimChordDist R r θF`. -/
theorem exitDist_evaderAxisInit_aimHeading {R r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (θF : ℝ) :
    exitDist (evaderAxisInit r) R (aimHeading R r θF) = aimChordDist R r θF := by
  have hR : 0 < R := lt_of_le_of_lt hr0 hr
  have hp : ‖evaderAxisInit r‖ < R := by rw [norm_evaderAxisInit, abs_of_nonneg hr0]; exact hr
  have hd : 0 < aimChordDist R r θF := aimChordDist_pos hr0 hr θF
  have hev : evaderPos (evaderAxisInit r) 1 (aimHeading R r θF) (aimChordDist R r θF) =
      R • EuclideanGeometry.unitDir θF := by
    apply planar_ext
    · simp only [evaderPos_apply_zero, evaderAxisInit_apply_zero, one_mul,
        aimChordDist_mul_cos_aimHeading, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.unitDir_apply_zero]; ring
    · simp only [evaderPos_apply_one, evaderAxisInit_apply_one, zero_add, one_mul,
        aimChordDist_mul_sin_aimHeading, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.unitDir_apply_one]
  have hmem : evaderPos (evaderAxisInit r) 1 (aimHeading R r θF) (aimChordDist R r θF) ∈
      containmentRing R := by
    rw [hev, mem_containmentRing_iff, norm_smul, Real.norm_of_nonneg hR.le,
      EuclideanGeometry.norm_unitDir, mul_one]
  have htime := (evaderPos_mem_containmentRing_iff hp zero_lt_one hd.le).mp hmem
  rw [exitTime_def, div_one] at htime; exact htime.symm

/-- Inverse exit-point theorem: for `0 ≤ r < R`, heading `aimHeading R r θF` from
`evaderAxisInit r` exits `containmentRing R` at `R • unitDir θF`. -/
theorem exitPoint_evaderAxisInit_aimHeading {R r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (θF : ℝ) :
    exitPoint (evaderAxisInit r) R (aimHeading R r θF) = R • EuclideanGeometry.unitDir θF := by
  rw [exitPoint_def, exitDist_evaderAxisInit_aimHeading hr0 hr θF]
  apply planar_ext <;> simp [aimChordDist_mul_cos_aimHeading, aimChordDist_mul_sin_aimHeading]

/-- Right-inverse property of `aimHeading` for `0 ≤ r < R` and `θF ∈ (-π, π]`. -/
theorem aimAngle_evaderAxisInit_aimHeading {R r θF : ℝ} (hr0 : 0 ≤ r) (hr : r < R)
    (hθ : θF ∈ Set.Ioc (-Real.pi) Real.pi) :
    aimAngle (evaderAxisInit r) R (aimHeading R r θF) = θF := by
  rw [aimAngle_def, exitPoint_evaderAxisInit_aimHeading hr0 hr θF]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_one,
    EuclideanGeometry.unitDir_apply_zero]
  exact Real.arctan2_mul_sin_cos (lt_of_le_of_lt hr0 hr) hθ

private lemma law_of_cosines_ratio_eq_neg_cos_aimHeading {R r : ℝ} (hr0 : 0 < r) (hr : r < R)
    (θF : ℝ) :
    (r ^ 2 + aimChordDist R r θF ^ 2 - R ^ 2) / (2 * r * aimChordDist R r θF) =
      -Real.cos (aimHeading R r θF) := by
  have hR : 0 < R := hr0.trans hr
  have hd : 0 < aimChordDist R r θF := aimChordDist_pos hr0.le hr θF
  have hrad_nn : 0 ≤ R ^ 2 + r ^ 2 - 2 * R * r * Real.cos θF := by
    have hmul : 2 * R * r * Real.cos θF ≤ 2 * R * r :=
      mul_le_of_le_one_right (by positivity) (Real.cos_le_one θF)
    have hid : (R - r) ^ 2 = R ^ 2 + r ^ 2 - 2 * R * r := by ring
    linarith [sq_nonneg (R - r)]
  have hnum : r ^ 2 + aimChordDist R r θF ^ 2 - R ^ 2 =
      -2 * r * (aimChordDist R r θF * Real.cos (aimHeading R r θF)) := by
    rw [aimChordDist_mul_cos_aimHeading, aimChordDist_def, Real.sq_sqrt hrad_nn]; ring
  rw [hnum]; field_simp [hr0.ne', hd.ne']

/-- Upper half-ring Law-of-Cosines heading formula (`θF ∈ [0, π]`): for `0 < r < R`,
`aimHeading R r θF = π - arccos ((r ^ 2 + aimChordDist R r θF ^ 2 - R ^ 2) / (2 * r * EF))`. -/
theorem aimHeading_eq_pi_sub_arccos {R r θF : ℝ} (hr0 : 0 < r) (hr : r < R)
    (hθ : θF ∈ Set.Icc 0 Real.pi) :
    aimHeading R r θF =
      Real.pi - Real.arccos
        ((r ^ 2 + aimChordDist R r θF ^ 2 - R ^ 2) / (2 * r * aimChordDist R r θF)) := by
  have hψ0 : 0 ≤ aimHeading R r θF := by
    rw [aimHeading_def, Real.arctan2_nonneg_iff]
    exact mul_nonneg (hr0.trans hr).le (Real.sin_nonneg_of_mem_Icc hθ)
  have hψ1 : aimHeading R r θF ≤ Real.pi := (aimHeading_mem_Ioc R r θF).2
  rw [law_of_cosines_ratio_eq_neg_cos_aimHeading hr0 hr θF, ← Real.cos_pi_sub,
    Real.arccos_cos (by linarith) (by linarith)]; ring

/-- Lower half-ring Law-of-Cosines unit-direction formula (`θF ∈ [-π, 0]`): for `0 < r < R`, the
unit heading vector of `aimHeading R r θF` agrees with `π + arccos (...)` (representing `[π, 2π]`
modulo `2π`). -/
theorem unitDir_aimHeading_eq_pi_add_arccos {R r θF : ℝ} (hr0 : 0 < r) (hr : r < R)
    (hθ : θF ∈ Set.Icc (-Real.pi) 0) :
    EuclideanGeometry.unitDir (aimHeading R r θF) =
      EuclideanGeometry.unitDir
        (Real.pi + Real.arccos
          ((r ^ 2 + aimChordDist R r θF ^ 2 - R ^ 2) / (2 * r * aimChordDist R r θF))) := by
  let ψ := aimHeading R r θF
  have hR : 0 < R := hr0.trans hr
  have hd : 0 < aimChordDist R r θF := aimChordDist_pos hr0.le hr θF
  have hratio := law_of_cosines_ratio_eq_neg_cos_aimHeading hr0 hr θF
  have hcos_bdd : -1 ≤ -Real.cos ψ ∧ -Real.cos ψ ≤ 1 :=
    ⟨neg_le_neg (Real.cos_le_one ψ), by linarith [Real.neg_one_le_cos ψ]⟩
  have hsin_θF : Real.sin θF ≤ 0 := by
    have hneg := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θF) (by linarith [hθ.2])
      (by linarith [hθ.1])
    rw [Real.sin_neg] at hneg; linarith
  have hsin_ψ : Real.sin ψ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right ?_ hd
    rw [aimChordDist_mul_sin_aimHeading]; exact mul_nonpos_of_nonneg_of_nonpos hR.le hsin_θF
  apply planar_ext
  · simp only [EuclideanGeometry.unitDir_apply_zero, hratio]
    rw [add_comm Real.pi, Real.cos_add_pi, Real.cos_arccos hcos_bdd.1 hcos_bdd.2, neg_neg]
  · simp only [EuclideanGeometry.unitDir_apply_one, hratio]
    rw [add_comm Real.pi, Real.sin_add_pi, Real.sin_arccos]
    have h1 : 1 - (-Real.cos ψ) ^ 2 = Real.sin ψ ^ 2 := by
      linear_combination -Real.cos_sq_add_sin_sq ψ
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos hsin_ψ, neg_neg]

/-! ### Section 2: Point Capture (`ρ = 0`) and Clockwise Sign Counterexample -/

/-- Constant-speed travel time $t_c = d / v$ for distance `d` at speed `v`. -/
noncomputable def travelTime (d v : ℝ) : ℝ := d / v

/-- Definitional unfolding of `travelTime`. -/
theorem travelTime_def (d v : ℝ) : travelTime d v = d / v := by rw [travelTime]

/-- Zero distance requires zero travel time when `v ≠ 0`. -/
@[simp, grind =] theorem travelTime_zero {v : ℝ} (hv : v ≠ 0) : travelTime 0 v = 0 := by
  have _ := hv; exact zero_div v

/-- Travel time at unit speed `v = 1` equals distance `d`. -/
@[simp, grind =] theorem travelTime_one (d : ℝ) : travelTime d 1 = d := div_one d

/-- Expressing `exitTime` via `travelTime`. -/
theorem exitTime_eq_travelTime (pE0 : EuclideanSpace ℝ (Fin 2)) (R vE ψE : ℝ) :
    exitTime pE0 R vE ψE = travelTime (exitDist pE0 R ψE) vE := by
  rw [exitTime_def, travelTime_def]

/-- Orientation-signed circular arc length $d = -a R (\theta_{P0} - \theta_{Pf})$ travelled by the
pursuer from `θP0` to `θPf` along `containmentRing R`. -/
noncomputable def pursuerArcDist (R a θP0 θPf : ℝ) : ℝ := -a * R * (θP0 - θPf)

/-- Definitional unfolding of `pursuerArcDist`. -/
theorem pursuerArcDist_def (R a θP0 θPf : ℝ) :
    pursuerArcDist R a θP0 θPf = -a * R * (θP0 - θPf) := by rw [pursuerArcDist]

/-- Zero angular displacement yields zero arc distance. -/
@[simp, grind =] theorem pursuerArcDist_self (R a θ : ℝ) : pursuerArcDist R a θ θ = 0 := by
  simp [pursuerArcDist_def]

/-- Clockwise (`a = -1`) specialization `pursuerArcDist R (-1) θP0 θPf = R * (θP0 - θPf)`. -/
theorem pursuerArcDist_cw (R θP0 θPf : ℝ) :
    pursuerArcDist R (-1) θP0 θPf = R * (θP0 - θPf) := by rw [pursuerArcDist_def]; ring

/-- Counter-clockwise (`a = 1`) specialization `pursuerArcDist R 1 θP0 θPf = R * (θPf - θP0)`. -/
theorem pursuerArcDist_ccw (R θP0 θPf : ℝ) :
    pursuerArcDist R 1 θP0 θPf = R * (θPf - θP0) := by rw [pursuerArcDist_def]; ring

/-- Arc distance accumulated along `pursuerAngle R vP a θP0 t` for `R ≠ 0` and `a ^ 2 = 1` equals
`vP * t`. -/
theorem pursuerArcDist_pursuerAngle {R vP a θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1) :
    pursuerArcDist R a θP0 (pursuerAngle R vP a θP0 t) = vP * t := by
  rw [pursuerArcDist_def, pursuerAngle_def]
  calc
    -a * R * (θP0 - (θP0 + a * (vP / R) * t)) = a ^ 2 * (R * (vP / R)) * t := by ring
    _ = vP * t := by rw [ha, one_mul, mul_div_cancel₀ _ hR]

/-- Travel time corresponding to `pursuerArcDist` along `pursuerAngle` recovers `t` when `R ≠ 0`,
`vP ≠ 0`, and `a ^ 2 = 1`. -/
theorem travelTime_pursuerArcDist_pursuerAngle {R vP a θP0 t : ℝ} (hR : R ≠ 0) (hvP : vP ≠ 0)
    (ha : a ^ 2 = 1) :
    travelTime (pursuerArcDist R a θP0 (pursuerAngle R vP a θP0 t)) vP = t := by
  rw [travelTime_def, pursuerArcDist_pursuerAngle hR ha, mul_div_cancel_left₀ t hvP]

/-- Initial pursuer angle $\theta_{P0} = \theta_F - a \frac{\gamma \overline{EF}}{R}$ achieving
point capture (`ρ = 0`) at `exitPoint pE0 R ψE`. -/
noncomputable def pcInitialAngle (pE0 : EuclideanSpace ℝ (Fin 2)) (R vP vE a ψE : ℝ) : ℝ :=
  aimAngle pE0 R ψE - a * (speedRatio vP vE * exitDist pE0 R ψE / R)

/-- Definitional unfolding of `pcInitialAngle`. -/
theorem pcInitialAngle_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R vP vE a ψE : ℝ) :
    pcInitialAngle pE0 R vP vE a ψE =
      aimAngle pE0 R ψE - a * (speedRatio vP vE * exitDist pE0 R ψE / R) := by
  rw [pcInitialAngle]

/-- At `vP = 0`, `pcInitialAngle pE0 R 0 vE a ψE = aimAngle pE0 R ψE` when `R ≠ 0` and
`vE ≠ 0`. -/
@[simp, grind =] theorem pcInitialAngle_zero_speed (pE0 : EuclideanSpace ℝ (Fin 2))
    {R vE : ℝ} (a ψE : ℝ) (hR : R ≠ 0) (hvE : vE ≠ 0) :
    pcInitialAngle pE0 R 0 vE a ψE = aimAngle pE0 R ψE := by
  have _ := hR; have _ := hvE; simp [pcInitialAngle_def, speedRatio_def]

/-- Angular range $\frac{\gamma \overline{EF}}{R}$ between `pcInitialAngle` and `aimAngle`. -/
noncomputable def pcRange (pE0 : EuclideanSpace ℝ (Fin 2)) (R vP vE ψE : ℝ) : ℝ :=
  speedRatio vP vE * exitDist pE0 R ψE / R

/-- Definitional unfolding of `pcRange`. -/
theorem pcRange_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R vP vE ψE : ℝ) :
    pcRange pE0 R vP vE ψE = speedRatio vP vE * exitDist pE0 R ψE / R := by rw [pcRange]

/-- At `vP = 0`, `pcRange pE0 R 0 vE ψE = 0` when `R ≠ 0` and `vE ≠ 0`. -/
@[simp, grind =] theorem pcRange_zero_speed (pE0 : EuclideanSpace ℝ (Fin 2))
    {R vE : ℝ} (ψE : ℝ) (hR : R ≠ 0) (hvE : vE ≠ 0) :
    pcRange pE0 R 0 vE ψE = 0 := by
  have _ := hR; have _ := hvE; simp [pcRange_def, speedRatio_def]

/-- Relationship `pcInitialAngle = aimAngle - a * pcRange`. -/
theorem pcInitialAngle_eq_sub_mul_pcRange (pE0 : EuclideanSpace ℝ (Fin 2)) (R vP vE a ψE : ℝ) :
    pcInitialAngle pE0 R vP vE a ψE = aimAngle pE0 R ψE - a * pcRange pE0 R vP vE ψE := by
  rw [pcInitialAngle_def, pcRange_def]

/-- Positivity of `pcRange` when `‖pE0‖ < R`, `0 < vP`, and `0 < vE`. -/
theorem pcRange_pos {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE : ℝ} (hp : ‖pE0‖ < R)
    (hvP : 0 < vP) (hvE : 0 < vE) (ψE : ℝ) : 0 < pcRange pE0 R vP vE ψE :=
  div_pos (mul_pos (speedRatio_pos hvP hvE) (exitDist_pos hp ψE))
    (lt_of_le_of_lt (norm_nonneg pE0) hp)

/-- Starting at `pcInitialAngle`, the pursuer angle reaches `aimAngle pE0 R ψE` at `exitTime` when
`0 < R` and `0 < vE`. -/
theorem pursuerAngle_pcInitialAngle_exitTime (pE0 : EuclideanSpace ℝ (Fin 2))
    {R vE : ℝ} (vP a ψE : ℝ) (hR : 0 < R) (hvE : 0 < vE) :
    pursuerAngle R vP a (pcInitialAngle pE0 R vP vE a ψE) (exitTime pE0 R vE ψE) =
      aimAngle pE0 R ψE := by
  rw [pursuerAngle_def, pcInitialAngle_def, speedRatio_def, exitTime_def]
  field_simp [hR.ne', hvE.ne']; ring

/-- Starting at `pcInitialAngle`, the pursuer position coincides with `exitPoint pE0 R ψE` at
`exitTime` whenever `‖pE0‖ < R` and `0 < vE`. -/
theorem pursuerPos_pcInitialAngle_exitTime {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE : ℝ}
    (vP a ψE : ℝ) (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    pursuerPos R vP a (pcInitialAngle pE0 R vP vE a ψE) (exitTime pE0 R vE ψE) =
      exitPoint pE0 R ψE := by
  rw [pursuerPos_def,
    pursuerAngle_pcInitialAngle_exitTime pE0 vP a ψE (lt_of_le_of_lt (norm_nonneg pE0) hp) hvE,
    exitPoint_eq_smul_unitDir_aimAngle hp]

/-- Point capture (`ρ = 0`) occurs at `exitTime` from initial angle `pcInitialAngle`. -/
theorem capturesAt_pcInitialAngle_exitTime {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE : ℝ}
    (vP a ψE : ℝ) (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    CapturesAt pE0 R 0 vP vE a ψE (pcInitialAngle pE0 R vP vE a ψE) (exitTime pE0 R vE ψE) := by
  rw [capturesAt_iff]; refine ⟨⟨(exitTime_pos hp hvE ψE).le, le_rfl⟩, ?_⟩
  rw [pursuerPos_pcInitialAngle_exitTime vP a ψE hp hvE, evaderPos_exitTime pE0 R hvE.ne' ψE,
    losDist_self]

/-- Point capture before escape (`ρ = 0`) is achieved from `pcInitialAngle`. -/
theorem capturesBeforeEscape_pcInitialAngle {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE : ℝ}
    (vP a ψE : ℝ) (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    CapturesBeforeEscape pE0 R 0 vP vE a ψE (pcInitialAngle pE0 R vP vE a ψE) := by
  rw [capturesBeforeEscape_iff]; exact ⟨_, capturesAt_pcInitialAngle_exitTime vP a ψE hp hvE⟩

/-- Exact characterization of point capture (`ρ = 0`): for `‖pE0‖ < R` and `0 < vE`, capture before
escape holds if and only if `θP0` differs from `pcInitialAngle pE0 R vP vE a ψE` by an integer
multiple of `2 * π`. -/
theorem capturesBeforeEscape_zero_iff {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE a ψE θP0 : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    CapturesBeforeEscape pE0 R 0 vP vE a ψE θP0 ↔
      ∃ k : ℤ, θP0 = pcInitialAngle pE0 R vP vE a ψE + k * (2 * Real.pi) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  constructor
  · rw [capturesBeforeEscape_iff]; rintro ⟨t, ht⟩; rw [capturesAt_iff] at ht
    obtain ⟨ht_mem, hdist⟩ := ht
    have heq_pos : evaderPos pE0 vE ψE t = pursuerPos R vP a θP0 t :=
      losDist_eq_zero_iff.mp (le_antisymm hdist (losDist_nonneg _ _))
    have hring : evaderPos pE0 vE ψE t ∈ containmentRing R := by
      rw [heq_pos]; exact pursuerPos_mem_containmentRing hR.le vP a θP0 t
    have ht_eq : t = exitTime pE0 R vE ψE :=
      (evaderPos_mem_containmentRing_iff hp hvE ht_mem.1).mp hring
    subst ht_eq
    rw [evaderPos_exitTime pE0 R hvE.ne' ψE, exitPoint_eq_smul_unitDir_aimAngle hp,
      pursuerPos_def] at heq_pos
    obtain ⟨k, hk⟩ := unitDir_eq_unitDir_iff.mp (smul_right_injective _ hR.ne' heq_pos).symm
    refine ⟨k, ?_⟩
    have hpc := pursuerAngle_pcInitialAngle_exitTime pE0 vP a ψE hR hvE
    have hshift : pursuerAngle R vP a θP0 (exitTime pE0 R vE ψE) -
        pursuerAngle R vP a (pcInitialAngle pE0 R vP vE a ψE) (exitTime pE0 R vE ψE) =
        θP0 - pcInitialAngle pE0 R vP vE a ψE := by rw [pursuerAngle_def, pursuerAngle_def]; ring
    linarith
  · rintro ⟨k, rfl⟩; rw [capturesBeforeEscape_iff]; refine ⟨exitTime pE0 R vE ψE, ?_⟩
    rw [capturesAt_iff]; refine ⟨⟨(exitTime_pos hp hvE ψE).le, le_rfl⟩, ?_⟩
    have hang : pursuerAngle R vP a (pcInitialAngle pE0 R vP vE a ψE + k * (2 * Real.pi))
        (exitTime pE0 R vE ψE) = aimAngle pE0 R ψE + k * (2 * Real.pi) := by
      rw [pursuerAngle_add_init, pursuerAngle_pcInitialAngle_exitTime pE0 vP a ψE hR hvE]
    rw [pursuerPos_def, hang, unitDir_eq_unitDir_iff.mpr ⟨k, rfl⟩,
      ← exitPoint_eq_smul_unitDir_aimAngle hp, evaderPos_exitTime pE0 R hvE.ne' ψE, losDist_self]

/-- Counterexample on `R = 1`, `r = 2 / 5`, `ρ = 0`, `vP = 1 / 2`, `vE = 1`, `a = -1` (clockwise),
`ψE = 0`: the literal minus-sign initial angle `0 - (1 / 2) * (3 / 5) / 1 = -3 / 10` moves
clockwise away from `(1, 0)` and fails to achieve point capture. -/
theorem erratum_pointCapture_literal_cw_fails :
    ¬ CapturesBeforeEscape (evaderAxisInit (2 / 5)) 1 0 (1 / 2) 1 (-1) 0
        (0 - (1 / 2) * (3 / 5) / 1) := by
  have hp : ‖evaderAxisInit (2 / 5)‖ < 1 := by rw [norm_evaderAxisInit]; norm_num
  rw [capturesBeforeEscape_zero_iff hp zero_lt_one]; rintro ⟨k, hk⟩
  have hexit : exitDist (evaderAxisInit (2 / 5)) 1 0 = 3 / 5 := by
    rw [exitDist_evaderAxisInit]; norm_num
  have hpc : pcInitialAngle (evaderAxisInit (2 / 5)) 1 (1 / 2) 1 (-1) 0 = 3 / 10 := by
    rw [pcInitialAngle_def, aimAngle_evaderAxisInit_zero (by norm_num), hexit, speedRatio_def]
    norm_num
  rw [hpc] at hk
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith
  · norm_num at hk
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
    nlinarith

/-! ### Section 3: Exit Point Capture (`ρ > 0`), Terminal Distance Rate, and Interior Crossing -/

/-- Chord offset angle $\phi = 2 \arcsin \frac{\rho}{2 R}$ for exit point capture. -/
noncomputable def excOffsetAngle (R ρ : ℝ) : ℝ := chordOffsetAngle R ρ

/-- Definitional unfolding of `excOffsetAngle`. -/
theorem excOffsetAngle_def (R ρ : ℝ) : excOffsetAngle R ρ = chordOffsetAngle R ρ := by
  rw [excOffsetAngle]

/-- Zero capture radius produces zero `excOffsetAngle` when `R ≠ 0`. -/
@[simp, grind =] theorem excOffsetAngle_zero {R : ℝ} (hR : R ≠ 0) : excOffsetAngle R 0 = 0 :=
  chordOffsetAngle_zero hR

/-- Final pursuer angle $\theta_{Pf} = \theta_F - a \, \phi$ at `exitTime` under exit point
capture. -/
noncomputable def excFinalAngle (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ a ψE : ℝ) : ℝ :=
  aimAngle pE0 R ψE - a * excOffsetAngle R ρ

/-- Definitional unfolding of `excFinalAngle`. -/
theorem excFinalAngle_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ a ψE : ℝ) :
    excFinalAngle pE0 R ρ a ψE = aimAngle pE0 R ψE - a * excOffsetAngle R ρ := by rw [excFinalAngle]

/-- At `ρ = 0`, `excFinalAngle` reduces to `aimAngle` when `R ≠ 0`. -/
@[simp, grind =] theorem excFinalAngle_zero_radius (pE0 : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (a ψE : ℝ) (hR : R ≠ 0) : excFinalAngle pE0 R 0 a ψE = aimAngle pE0 R ψE := by
  simp [excFinalAngle_def, hR]

/-- Initial pursuer angle $\theta_{P0} = \theta_F - a \frac{\gamma \overline{EF}}{R} -
2 a \arcsin \frac{\rho}{2 R}$ for exit point capture. -/
noncomputable def excInitialAngle (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE : ℝ) : ℝ :=
  aimAngle pE0 R ψE - a * (speedRatio vP vE * exitDist pE0 R ψE / R) - a * excOffsetAngle R ρ

/-- Definitional unfolding of `excInitialAngle`. -/
theorem excInitialAngle_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE : ℝ) :
    excInitialAngle pE0 R ρ vP vE a ψE =
      aimAngle pE0 R ψE - a * (speedRatio vP vE * exitDist pE0 R ψE / R) -
        a * excOffsetAngle R ρ := by rw [excInitialAngle]

/-- At `ρ = 0`, `excInitialAngle` reduces to `pcInitialAngle` when `R ≠ 0`. -/
@[simp, grind =] theorem excInitialAngle_zero_radius (pE0 : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (vP vE a ψE : ℝ) (hR : R ≠ 0) :
    excInitialAngle pE0 R 0 vP vE a ψE = pcInitialAngle pE0 R vP vE a ψE := by
  simp [excInitialAngle_def, pcInitialAngle_def, hR]

/-- Angular range $\frac{\gamma \overline{EF}}{R} + 2 \arcsin \frac{\rho}{2 R}$ for exit point
capture. -/
noncomputable def excRange (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE ψE : ℝ) : ℝ :=
  speedRatio vP vE * exitDist pE0 R ψE / R + excOffsetAngle R ρ

/-- Definitional unfolding of `excRange`. -/
theorem excRange_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE ψE : ℝ) :
    excRange pE0 R ρ vP vE ψE =
      speedRatio vP vE * exitDist pE0 R ψE / R + excOffsetAngle R ρ := by rw [excRange]

/-- At `ρ = 0`, `excRange` reduces to `pcRange` when `R ≠ 0`. -/
@[simp, grind =] theorem excRange_zero_radius (pE0 : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (vP vE ψE : ℝ) (hR : R ≠ 0) :
    excRange pE0 R 0 vP vE ψE = pcRange pE0 R vP vE ψE := by
  simp [excRange_def, pcRange_def, hR]

/-- Relationship `excInitialAngle = aimAngle - a * excRange`. -/
theorem excInitialAngle_eq_sub_mul_excRange (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a ψE : ℝ) :
    excInitialAngle pE0 R ρ vP vE a ψE = aimAngle pE0 R ψE - a * excRange pE0 R ρ vP vE ψE := by
  rw [excInitialAngle_def, excRange_def]; ring

/-- Starting at `excInitialAngle`, the pursuer angle reaches `excFinalAngle` at `exitTime` when
`0 < R` and `0 < vE`. -/
theorem pursuerAngle_excInitialAngle_exitTime (pE0 : EuclideanSpace ℝ (Fin 2)) {R vE : ℝ}
    (ρ vP a ψE : ℝ) (hR : 0 < R) (hvE : 0 < vE) :
    pursuerAngle R vP a (excInitialAngle pE0 R ρ vP vE a ψE) (exitTime pE0 R vE ψE) =
      excFinalAngle pE0 R ρ a ψE := by
  have heq : excInitialAngle pE0 R ρ vP vE a ψE =
      pcInitialAngle pE0 R vP vE a ψE + (-a * excOffsetAngle R ρ) := by
    rw [excInitialAngle_def, pcInitialAngle_def]; ring
  rw [heq, pursuerAngle_add_init, pursuerAngle_pcInitialAngle_exitTime pE0 vP a ψE hR hvE,
    excFinalAngle_def]; ring

/-- Terminal line-of-sight distance at `exitTime` under `excInitialAngle` equals `ρ` whenever
`‖pE0‖ < R`, `0 ≤ ρ ≤ 2 * R`, `0 < vE`, and `a ^ 2 = 1`. -/
theorem losDist_excInitialAngle_exitTime {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vE a : ℝ}
    (vP ψE : ℝ) (hp : ‖pE0‖ < R) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2 * R) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) :
    losDist (pursuerPos R vP a (excInitialAngle pE0 R ρ vP vE a ψE) (exitTime pE0 R vE ψE))
      (evaderPos pE0 vE ψE (exitTime pE0 R vE ψE)) = ρ := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  rw [losDist_def, dist_comm, pursuerPos_def,
    pursuerAngle_excInitialAngle_exitTime pE0 ρ vP a ψE hR hvE, excFinalAngle_def,
    excOffsetAngle_def, evaderPos_exitTime pE0 R hvE.ne' ψE,
    exitPoint_eq_smul_unitDir_aimAngle hp]
  exact dist_smul_unitDir_sub_chordOffsetAngle hR hρ0 hρ2 ha (aimAngle pE0 R ψE)

/-- Exit point capture (`CapturesAt`) holds at `exitTime` from `excInitialAngle`. -/
theorem capturesAt_excInitialAngle_exitTime {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vE a : ℝ}
    (vP ψE : ℝ) (hp : ‖pE0‖ < R) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2 * R) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) :
    CapturesAt pE0 R ρ vP vE a ψE (excInitialAngle pE0 R ρ vP vE a ψE)
      (exitTime pE0 R vE ψE) := by
  rw [capturesAt_iff]; exact ⟨⟨(exitTime_pos hp hvE ψE).le, le_rfl⟩,
    (losDist_excInitialAngle_exitTime vP ψE hp hρ0 hρ2 hvE ha).le⟩

/-- Exit point capture achieves `CapturesBeforeEscape` whenever `‖pE0‖ < R`, `0 ≤ ρ ≤ 2 * R`,
`0 < vE`, and `a ^ 2 = 1`. -/
theorem capturesBeforeEscape_excInitialAngle {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vE a : ℝ}
    (vP ψE : ℝ) (hp : ‖pE0‖ < R) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2 * R) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) :
    CapturesBeforeEscape pE0 R ρ vP vE a ψE (excInitialAngle pE0 R ρ vP vE a ψE) := by
  rw [capturesBeforeEscape_iff]
  exact ⟨_, capturesAt_excInitialAngle_exitTime vP ψE hp hρ0 hρ2 hvE ha⟩

/-- Counterexample on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`, `vP = 1 / 2`, `vE = 1`, `a = -1`
(clockwise), `ψE = 0`: the literal minus-sign exit-point-capture initial angle
`0 - (1 / 2) * (3 / 5) / 1 - 2 * Real.arcsin (1 / 4)` moves clockwise away from `(1, 0)` and keeps
`losDist > 1 / 2` throughout `[0, exitTime]`. -/
theorem erratum_excInitialAngle_literal_cw_fails :
    ¬ CapturesBeforeEscape (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) 0
        (0 - (1 / 2) * (3 / 5) / 1 - 2 * Real.arcsin (1 / 4)) := by
  rw [capturesBeforeEscape_iff]; rintro ⟨t, ht⟩; rw [capturesAt_iff] at ht
  obtain ⟨ht_mem, hdist⟩ := ht
  have hexit : exitTime (evaderAxisInit (2 / 5)) 1 1 0 = 3 / 5 := by
    rw [exitTime_def, exitDist_evaderAxisInit]; norm_num
  rw [hexit, Set.mem_Icc] at ht_mem
  let u := Real.arcsin (1 / 4)
  let δ := 3 / 10 + t / 2
  have hsin_u : Real.sin u = 1 / 4 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos_β : Real.cos (2 * u) = 7 / 8 := by
    have hcos2 : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
      rw [Real.cos_two_mul']; linear_combination Real.cos_sq_add_sin_sq u
    rw [hcos2, hsin_u]; norm_num
  have hsin_β_gt : 3 / 8 < Real.sin (2 * u) := by
    have hcu_gt : 3 / 4 < Real.cos u := by
      rw [Real.cos_arcsin, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [Real.sin_two_mul, hsin_u]; linarith
  have hsin_δ_gt : 1 / 4 < Real.sin δ :=
    (show (1 / 4 : ℝ) < Real.sin (3 / 10) by
      linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 3 / 10 by norm_num)]).trans_le
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by dsimp [δ]; linarith [Real.two_le_pi, ht_mem.2]) (by dsimp [δ]; linarith [ht_mem.1]))
  let θ := pursuerAngle 1 (1 / 2) (-1) (0 - (1 / 2) * (3 / 5) / 1 - 2 * Real.arcsin (1 / 4)) t
  have hθ_eq : θ = -(2 * u + δ) := by
    dsimp [θ, δ]; rw [pursuerAngle_def]; ring
  have hcos_θ_lt : Real.cos θ < 25 / 32 := by
    rw [hθ_eq, Real.cos_neg, Real.cos_add, hcos_β]; nlinarith [Real.cos_le_one δ]
  let xE : ℝ := 2 / 5 + t
  have hxE_pos : 0 < xE := by dsimp [xE]; linarith [ht_mem.1]
  have hlos_sq : losDist (pursuerPos 1 (1 / 2) (-1)
      (0 - (1 / 2) * (3 / 5) / 1 - 2 * Real.arcsin (1 / 4)) t)
      (evaderPos (evaderAxisInit (2 / 5)) 1 0 t) ^ 2 = xE ^ 2 - 2 * xE * Real.cos θ + 1 := by
    rw [losDist_eq_sqrt, Real.sq_sqrt (by positivity)]
    simp only [evaderPos_apply_zero, evaderPos_apply_one, evaderAxisInit_apply_zero,
      evaderAxisInit_apply_one, Real.cos_zero, Real.sin_zero, pursuerPos_apply_zero,
      pursuerPos_apply_one, one_mul, mul_one, mul_zero, add_zero]
    change (xE - Real.cos θ) ^ 2 + (0 - Real.sin θ) ^ 2 = _
    linear_combination Real.cos_sq_add_sin_sq θ
  have hgt : (1 / 2 : ℝ) ^ 2 < xE ^ 2 - 2 * xE * Real.cos θ + 1 := by
    nlinarith [sq_nonneg (xE - 25 / 32)]
  rw [← hlos_sq] at hgt
  nlinarith [losDist_nonneg
    (pursuerPos 1 (1 / 2) (-1) (0 - (1 / 2) * (3 / 5) / 1 - 2 * Real.arcsin (1 / 4)) t)
    (evaderPos (evaderAxisInit (2 / 5)) 1 0 t)]

/-- Closed-form terminal relative-distance derivative $\dot{R}_{PE}(t_c)$ at `exitTime` under
`excInitialAngle`. -/
noncomputable def excTerminalDistRate (R ρ vP vE a : ℝ)
    (pE0 : EuclideanSpace ℝ (Fin 2)) (ψE : ℝ) : ℝ :=
  (ρ / (2 * R)) * vE * (⟪exitPoint pE0 R ψE, EuclideanGeometry.unitDir ψE⟫_ℝ / R) +
    Real.sqrt (1 - (ρ / (2 * R)) ^ 2) *
      (a * vE * ((exitPoint pE0 R ψE 0 * Real.sin ψE -
        exitPoint pE0 R ψE 1 * Real.cos ψE) / R) - vP)

/-- Definitional unfolding of `excTerminalDistRate`. -/
theorem excTerminalDistRate_def (R ρ vP vE a : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2)) (ψE : ℝ) :
    excTerminalDistRate R ρ vP vE a pE0 ψE =
      (ρ / (2 * R)) * vE * (⟪exitPoint pE0 R ψE, EuclideanGeometry.unitDir ψE⟫_ℝ / R) +
        Real.sqrt (1 - (ρ / (2 * R)) ^ 2) *
          (a * vE * ((exitPoint pE0 R ψE 0 * Real.sin ψE -
            exitPoint pE0 R ψE 1 * Real.cos ψE) / R) - vP) := by
  rw [excTerminalDistRate]

/-- Planar cross-product identity along the horizontal axis:
`exitPoint (evaderAxisInit r) R ψE 0 * sin ψE - exitPoint (evaderAxisInit r) R ψE 1 * cos ψE =
r * sin ψE`. -/
theorem exitPoint_evaderAxisInit_cross_unitDir (r R ψE : ℝ) :
    exitPoint (evaderAxisInit r) R ψE 0 * Real.sin ψE -
        exitPoint (evaderAxisInit r) R ψE 1 * Real.cos ψE = r * Real.sin ψE := by
  simp only [exitPoint_apply_zero, exitPoint_apply_one, evaderAxisInit_apply_zero,
    evaderAxisInit_apply_one]; ring

/-- Horizontal-axis specialization of `excTerminalDistRate` for `evaderAxisInit r = (r, 0)`. -/
theorem excTerminalDistRate_evaderAxisInit (R ρ vP vE a r ψE : ℝ) :
    excTerminalDistRate R ρ vP vE a (evaderAxisInit r) ψE =
      (ρ / (2 * R)) * vE * (Real.sqrt (R ^ 2 - r ^ 2 * Real.sin ψE ^ 2) / R) +
        Real.sqrt (1 - (ρ / (2 * R)) ^ 2) * (a * vE * (r * Real.sin ψE / R) - vP) := by
  have hinner : ⟪exitPoint (evaderAxisInit r) R ψE, EuclideanGeometry.unitDir ψE⟫_ℝ =
      Real.sqrt (R ^ 2 - r ^ 2 * Real.sin ψE ^ 2) := by
    have h1 : ⟪exitPoint (evaderAxisInit r) R ψE, EuclideanGeometry.unitDir ψE⟫_ℝ =
        r * Real.cos ψE + exitDist (evaderAxisInit r) R ψE := by
      rw [inner_fin2, exitPoint_apply_zero, exitPoint_apply_one, evaderAxisInit_apply_zero,
        evaderAxisInit_apply_one, EuclideanGeometry.unitDir_apply_zero,
        EuclideanGeometry.unitDir_apply_one]
      linear_combination exitDist (evaderAxisInit r) R ψE * Real.cos_sq_add_sin_sq ψE
    rw [h1, exitDist_evaderAxisInit]; ring
  rw [excTerminalDistRate_def, hinner, exitPoint_evaderAxisInit_cross_unitDir]

/-- Normalized clockwise (`a = -1`, `0 < R`) horizontal-axis formula for `excTerminalDistRate`. -/
theorem excTerminalDistRate_evaderAxisInit_cw {R : ℝ} (hR : 0 < R) (ρ vP vE r ψE : ℝ) :
    excTerminalDistRate R ρ vP vE (-1) (evaderAxisInit r) ψE =
      (ρ / (2 * R)) * vE * Real.sqrt (1 - (r / R) ^ 2 * Real.sin ψE ^ 2) -
        Real.sqrt (1 - (ρ / (2 * R)) ^ 2) * (vE * ((r / R) * Real.sin ψE) + vP) := by
  rw [excTerminalDistRate_evaderAxisInit]
  have hsqrt : Real.sqrt (R ^ 2 - r ^ 2 * Real.sin ψE ^ 2) / R =
      Real.sqrt (1 - (r / R) ^ 2 * Real.sin ψE ^ 2) := by
    have h1 : Real.sqrt ((R ^ 2 - r ^ 2 * Real.sin ψE ^ 2) / R ^ 2) =
        Real.sqrt (R ^ 2 - r ^ 2 * Real.sin ψE ^ 2) / R := by
      rw [Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq hR.le]
    rw [← h1]; congr 1; field_simp [hR.ne']
  rw [hsqrt]; ring

/-- Terminal derivative theorem for exit point capture: when `‖pE0‖ < R`, `0 < ρ ≤ 2 * R`,
`0 < vE`, and `a ^ 2 = 1`, `losDist` along `excInitialAngle` has derivative `excTerminalDistRate`
at `exitTime pE0 R vE ψE`. -/
theorem hasDerivAt_losDist_excInitialAngle_exitTime {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (hp : ‖pE0‖ < R) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2 * R)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    HasDerivAt
      (fun s ↦ losDist (pursuerPos R vP a (excInitialAngle pE0 R ρ vP vE a ψE) s)
        (evaderPos pE0 vE ψE s))
      (excTerminalDistRate R ρ vP vE a pE0 ψE) (exitTime pE0 R vE ψE) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  let θ0 := excInitialAngle pE0 R ρ vP vE a ψE; let tc := exitTime pE0 R vE ψE
  let θF := aimAngle pE0 R ψE; let u := Real.arcsin (ρ / (2 * R))
  let lam := pursuerHeading (θF - a * u) a
  have h2R : 0 < 2 * R := by positivity
  have hsin_u : Real.sin u = ρ / (2 * R) :=
    Real.sin_arcsin (by linarith [div_nonneg hρ0.le h2R.le]) ((div_le_one h2R).mpr hρ2)
  have hcos_u : Real.cos u = Real.sqrt (1 - (ρ / (2 * R)) ^ 2) := Real.cos_arcsin _
  have hρ_eq : ρ = 2 * R * Real.sin u := by rw [hsin_u]; field_simp [hR.ne']
  have hcos2u : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [Real.cos_two_mul']; linear_combination Real.cos_sq_add_sin_sq u
  have hang_tc : pursuerAngle R vP a θ0 tc = θF - a * (2 * u) := by
    dsimp [θ0, tc]
    rw [pursuerAngle_excInitialAngle_exitTime pE0 ρ vP a ψE hR hvE,
      excFinalAngle_def, excOffsetAngle_def, chordOffsetAngle_def]
  have hlos_tc : losDist (pursuerPos R vP a θ0 tc) (evaderPos pE0 vE ψE tc) = ρ :=
    losDist_excInitialAngle_exitTime vP ψE hp hρ0.le hρ2 hvE ha
  have hexit_polar := exitPoint_eq_smul_unitDir_aimAngle hp ψE
  have hpolar : evaderPos pE0 vE ψE tc - pursuerPos R vP a θ0 tc =
      losDist (pursuerPos R vP a θ0 tc) (evaderPos pE0 vE ψE tc) •
        EuclideanGeometry.unitDir lam := by
    rw [hlos_tc, evaderPos_exitTime pE0 R hvE.ne' ψE, hexit_polar, pursuerPos_def, hang_tc]
    apply planar_ext <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one, lam,
        cos_pursuerHeading ha, sin_pursuerHeading ha, hρ_eq] <;>
      (rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
        simp [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, hcos2u, Real.sin_two_mul] <;>
        ring)
  have hd := hasDerivAt_losDist_of_polar hR.ne' ha (by rw [hlos_tc]; exact hρ0.ne') hpolar
  convert hd using 1
  have hexit0 : exitPoint pE0 R ψE 0 = R * Real.cos θF := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hexit_polar
  have hexit1 : exitPoint pE0 R ψE 1 = R * Real.sin θF := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hexit_polar
  rw [excTerminalDistRate_def, inner_fin2, hexit0, hexit1, EuclideanGeometry.unitDir_apply_zero,
    EuclideanGeometry.unitDir_apply_one, evaderRelAngle_def, pursuerRelAngle_def, hang_tc,
    ← hcos_u, ← hsin_u]
  have hp_rel : pursuerHeading (θF - a * (2 * u)) a - lam = -a * u := by
    dsimp [lam]; rw [pursuerHeading_def, pursuerHeading_def]; ring
  rw [hp_rel, Real.cos_sub ψE lam]
  dsimp [lam]; rw [cos_pursuerHeading ha, sin_pursuerHeading ha]
  field_simp [hR.ne']
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
    simp [Real.sin_sub, Real.cos_sub, Real.sin_add, Real.cos_add] <;> ring

/-- Analytical interior two-crossing capture theorem: when `‖pE0‖ < R`, `0 < ρ ≤ 2 * R`, `0 < vE`,
`a ^ 2 = 1`, `‖pE0‖ + ρ < R`, and `0 < excTerminalDistRate R ρ vP vE a pE0 ψE`, the trajectory
under `excInitialAngle` enters `losDist = ρ` at `0 < t₁` and penetrates strictly inside
`losDist < ρ` at `t₁ < t₂ < exitTime pE0 R vE ψE`. -/
theorem exists_earlier_strict_capture_of_excTerminalDistRate_pos {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (hp : ‖pE0‖ < R) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2 * R)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) (hinit : ‖pE0‖ + ρ < R)
    (hrate : 0 < excTerminalDistRate R ρ vP vE a pE0 ψE) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < exitTime pE0 R vE ψE ∧
      losDist (pursuerPos R vP a (excInitialAngle pE0 R ρ vP vE a ψE) t₁)
        (evaderPos pE0 vE ψE t₁) = ρ ∧
      losDist (pursuerPos R vP a (excInitialAngle pE0 R ρ vP vE a ψE) t₂)
        (evaderPos pE0 vE ψE t₂) < ρ := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  set θ0 := excInitialAngle pE0 R ρ vP vE a ψE; set tc := exitTime pE0 R vE ψE
  set f : ℝ → ℝ := fun s ↦ losDist (pursuerPos R vP a θ0 s) (evaderPos pE0 vE ψE s)
  have htc_pos : 0 < tc := exitTime_pos hp hvE ψE
  have hf_tc : f tc = ρ := losDist_excInitialAngle_exitTime vP ψE hp hρ0.le hρ2 hvE ha
  have hf0_gt : ρ < f 0 := by
    have htri : R ≤ ‖pE0‖ + f 0 := by
      calc
        R = ‖pE0 - (pE0 - pursuerPos R vP a θ0 0)‖ := by
          rw [sub_sub_cancel, norm_pursuerPos_of_nonneg hR.le]
        _ ≤ ‖pE0‖ + f 0 := by
          simpa [f, losDist_def, dist_eq_norm] using norm_sub_le pE0 (pE0 - pursuerPos R vP a θ0 0)
    linarith
  have hderiv :=
    hasDerivAt_losDist_excInitialAngle_exitTime (vP := vP) (ψE := ψE) hp hρ0 hρ2 hvE ha
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hderiv).eventually (Ioi_mem_nhds hrate))
  let h := min (δ / 2) (tc / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (half_pos htc_pos)
  let t₂ := tc - h
  have ht₂_pos : 0 < t₂ := by have := min_le_right (δ / 2) (tc / 2); dsimp [t₂, h]; linarith
  have ht₂_lt : t₂ < tc := sub_lt_self tc hh_pos
  have ht₂_ball : t₂ ∈ Metric.ball tc δ := by
    rw [Metric.mem_ball, Real.dist_eq, show t₂ - tc = -h by ring, abs_neg, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hslope_pos : 0 < (f t₂ - f tc) / (t₂ - tc) := by
    simpa [slope_def_field] using hδ ⟨ht₂_ball, ne_of_lt ht₂_lt⟩
  have hft₂_lt : f t₂ < ρ := by
    by_contra hge; push Not at hge
    linarith [div_nonpos_of_nonneg_of_nonpos (show 0 ≤ f t₂ - f tc by linarith [hf_tc])
      (sub_neg.mpr ht₂_lt).le]
  have hcont : Continuous f := by
    simp only [f, losDist_def]
    exact (continuous_evaderPos pE0 vE ψE).dist (continuous_pursuerPos R vP a θ0)
  obtain ⟨t₁, ht₁_mem, hft₁⟩ :=
    intermediate_value_Ioo' ht₂_pos.le hcont.continuousOn ⟨hft₂_lt, hf0_gt⟩
  exact ⟨t₁, t₂, ht₁_mem.1, ht₁_mem.2, ht₂_lt, hft₁, hft₂_lt⟩

/-- Concrete benchmark instantiation of earlier interior capture under exit point capture on
`R = 1`, `r = 2 / 5`, `ρ = 1 / 2`, `vP = 1 / 2`, `vE = 1`, `a = -1` (clockwise), and
`ψE = 8 * π / 5`: `excTerminalDistRate > 0`, and `losDist` crosses `1 / 2` into `(0, 1 / 2)` at
`0 < t₁ < t₂ < exitTime`. -/
theorem benchmark_exc_earlier_capture :
    0 < excTerminalDistRate 1 (1 / 2) (1 / 2) 1 (-1) (evaderAxisInit (2 / 5))
        (8 * Real.pi / 5) ∧
      ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
        t₂ < exitTime (evaderAxisInit (2 / 5)) 1 1 (8 * Real.pi / 5) ∧
        losDist
          (pursuerPos 1 (1 / 2) (-1)
            (excInitialAngle (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1)
              (8 * Real.pi / 5)) t₁)
          (evaderPos (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) t₁) = 1 / 2 ∧
        losDist
          (pursuerPos 1 (1 / 2) (-1)
            (excInitialAngle (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1)
              (8 * Real.pi / 5)) t₂)
          (evaderPos (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) t₂) < 1 / 2 := by
  have hrate : 0 < excTerminalDistRate 1 (1 / 2) (1 / 2) 1 (-1) (evaderAxisInit (2 / 5))
      (8 * Real.pi / 5) := by
    rw [excTerminalDistRate_evaderAxisInit_cw zero_lt_one]
    obtain ⟨_, _, hs_hi⟩ := sin_eight_pi_div_five_bounds
    have hs_sq_le : Real.sin (8 * Real.pi / 5) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hterm1 : (9 / 10 : ℝ) <
        Real.sqrt (1 - (2 / 5 / 1) ^ 2 * Real.sin (8 * Real.pi / 5) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hterm2_sqrt : Real.sqrt (1 - (1 / 2 / (2 * 1)) ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlin : 1 * (2 / 5 / 1 * Real.sin (8 * Real.pi / 5)) + 1 / 2 < 3 / 25 := by linarith
    have hprod : Real.sqrt (1 - (1 / 2 / (2 * 1)) ^ 2) *
        (1 * (2 / 5 / 1 * Real.sin (8 * Real.pi / 5)) + 1 / 2) ≤ 3 / 25 := by
      rcases le_or_gt (1 * (2 / 5 / 1 * Real.sin (8 * Real.pi / 5)) + 1 / 2) 0 with hnp | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hnp).trans (by norm_num)
      · exact (mul_le_mul hterm2_sqrt.le hlin.le hpos.le zero_le_one).trans (by norm_num)
    linarith
  have hp : ‖evaderAxisInit (2 / 5)‖ < 1 := by rw [norm_evaderAxisInit]; norm_num
  have hinit : ‖evaderAxisInit (2 / 5)‖ + 1 / 2 < 1 := by rw [norm_evaderAxisInit]; norm_num
  exact ⟨hrate, exists_earlier_strict_capture_of_excTerminalDistRate_pos hp (by norm_num)
    (by norm_num) zero_lt_one (by norm_num) hinit hrate⟩

/-! ### Section 4: Tangent Capture, Vector Loop Closure, and Range Comparison -/

/-- Perpendicular displacement vector $(-a \rho) (-\sin \psi_E, \cos \psi_E)$ of length `|ρ|`
pointing from the tangent foot on the evader path toward the approaching pursuer. -/
noncomputable def tacPerpVec (ρ a ψE : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-a * ρ) • EuclideanGeometry.planarPoint (-Real.sin ψE) (Real.cos ψE)

/-- Definitional unfolding of `tacPerpVec`. -/
theorem tacPerpVec_def (ρ a ψE : ℝ) :
    tacPerpVec ρ a ψE =
      (-a * ρ) • EuclideanGeometry.planarPoint (-Real.sin ψE) (Real.cos ψE) := by rw [tacPerpVec]

/-- Zero capture radius gives `tacPerpVec 0 a ψE = 0`. -/
@[simp, grind =] theorem tacPerpVec_zero_radius (a ψE : ℝ) : tacPerpVec 0 a ψE = 0 := by
  simp [tacPerpVec_def]

/-- First coordinate of `tacPerpVec`. -/
@[simp, grind =] theorem tacPerpVec_apply_zero (ρ a ψE : ℝ) :
    tacPerpVec ρ a ψE 0 = a * ρ * Real.sin ψE := by simp [tacPerpVec_def]

/-- Second coordinate of `tacPerpVec`. -/
@[simp, grind =] theorem tacPerpVec_apply_one (ρ a ψE : ℝ) :
    tacPerpVec ρ a ψE 1 = -a * ρ * Real.cos ψE := by simp [tacPerpVec_def]

/-- Orthogonal relation `⟪tacPerpVec ρ a ψE, unitDir ψE⟫_ℝ = 0`. -/
@[simp, grind =] theorem inner_tacPerpVec_unitDir (ρ a ψE : ℝ) :
    ⟪tacPerpVec ρ a ψE, EuclideanGeometry.unitDir ψE⟫_ℝ = 0 := by rw [inner_fin2]; simp; ring

/-- Euclidean norm of `tacPerpVec ρ a ψE` equals `ρ` when `0 ≤ ρ` and `a ^ 2 = 1`. -/
theorem norm_tacPerpVec {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : a ^ 2 = 1) (ψE : ℝ) :
    ‖tacPerpVec ρ a ψE‖ = ρ := by
  refine eq_of_sq_eq_of_nonneg (norm_nonneg _) hρ ?_
  rw [norm_sq_fin2, tacPerpVec_apply_zero, tacPerpVec_apply_one]
  linear_combination a ^ 2 * ρ ^ 2 * Real.cos_sq_add_sin_sq ψE + ρ ^ 2 * ha

/-- Reduced quadratic discriminant $-r^2 \sin^2 \psi_E - 2 a r \rho \sin \psi_E - \rho^2 + R^2$
of the four-bar vector loop closure for tangent capture from `evaderAxisInit r = (r, 0)`. -/
noncomputable def tacDiscriminant (r R ρ a ψE : ℝ) : ℝ :=
  -r ^ 2 * Real.sin ψE ^ 2 - 2 * a * r * ρ * Real.sin ψE - ρ ^ 2 + R ^ 2

/-- Definitional unfolding of `tacDiscriminant`. -/
theorem tacDiscriminant_def (r R ρ a ψE : ℝ) :
    tacDiscriminant r R ρ a ψE =
      -r ^ 2 * Real.sin ψE ^ 2 - 2 * a * r * ρ * Real.sin ψE - ρ ^ 2 + R ^ 2 := by
  rw [tacDiscriminant]

/-- At `r = 0`, `tacDiscriminant 0 R ρ a ψE = R ^ 2 - ρ ^ 2`. -/
@[simp, grind =] theorem tacDiscriminant_zero_left (R ρ a ψE : ℝ) :
    tacDiscriminant 0 R ρ a ψE = R ^ 2 - ρ ^ 2 := by rw [tacDiscriminant_def]; ring

/-- Sum-of-squares factorization `tacDiscriminant r R ρ a ψE = R ^ 2 - (r sin ψE + a ρ) ^ 2`
for `a ^ 2 = 1`. -/
theorem tacDiscriminant_eq_sq_sub_sq {r R ρ a ψE : ℝ} (ha : a ^ 2 = 1) :
    tacDiscriminant r R ρ a ψE = R ^ 2 - (r * Real.sin ψE + a * ρ) ^ 2 := by
  rw [tacDiscriminant_def]; linear_combination ρ ^ 2 * ha

/-- Strict positivity of `tacDiscriminant` whenever `0 ≤ r`, `0 ≤ ρ`, `r + ρ < R`, and
`a ^ 2 = 1`. -/
theorem tacDiscriminant_pos_of_add_lt {r R ρ a : ℝ} (hr0 : 0 ≤ r) (hρ0 : 0 ≤ ρ)
    (hrR : r + ρ < R) (ha : a ^ 2 = 1) (ψE : ℝ) : 0 < tacDiscriminant r R ρ a ψE := by
  rw [tacDiscriminant_eq_sq_sub_sq ha]
  have habs_a : |a| = 1 := by rcases sq_eq_one_iff.mp ha with rfl | rfl <;> norm_num
  have habs_le : |r * Real.sin ψE + a * ρ| ≤ r + ρ := by
    calc
      |r * Real.sin ψE + a * ρ| ≤ |r * Real.sin ψE| + |a * ρ| := abs_add_le _ _
      _ = r * |Real.sin ψE| + |a| * ρ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg hρ0]
      _ ≤ r + ρ := by rw [habs_a]; linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψE) hr0]
  have hsq_le : (r * Real.sin ψE + a * ρ) ^ 2 ≤ (r + ρ) ^ 2 := by
    rw [← sq_abs (r * Real.sin ψE + a * ρ)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  linarith [pow_lt_pow_left₀ hrR (by positivity) two_ne_zero]

/-- Forward tangent-foot distance $\overline{EI} = -r \cos \psi_E + \sqrt{\Delta}$ travelled before
tangent capture. -/
noncomputable def tacDist (r R ρ a ψE : ℝ) : ℝ :=
  -r * Real.cos ψE + Real.sqrt (tacDiscriminant r R ρ a ψE)

/-- Definitional unfolding of `tacDist`. -/
theorem tacDist_def (r R ρ a ψE : ℝ) :
    tacDist r R ρ a ψE = -r * Real.cos ψE + Real.sqrt (tacDiscriminant r R ρ a ψE) := by
  rw [tacDist]

/-- Strict positivity of `tacDist` whenever `0 ≤ r`, `0 ≤ ρ`, `r + ρ < R`, and `a ^ 2 = 1`. -/
theorem tacDist_pos_of_add_lt {r R ρ a : ℝ} (hr0 : 0 ≤ r) (hρ0 : 0 ≤ ρ)
    (hrR : r + ρ < R) (ha : a ^ 2 = 1) (ψE : ℝ) : 0 < tacDist r R ρ a ψE := by
  have habs : a * Real.sin ψE ≤ 1 := by
    rcases sq_eq_one_iff.mp ha with rfl | rfl
    · simpa using Real.sin_le_one ψE
    · linarith [Real.neg_one_le_sin ψE]
  have hprod : 2 * r * ρ * (a * Real.sin ψE) ≤ 2 * r * ρ :=
    mul_le_of_le_one_right (by positivity) habs
  have hexpand : (r * Real.cos ψE) ^ 2 + (r * Real.sin ψE + a * ρ) ^ 2 =
      r ^ 2 + 2 * r * ρ * (a * Real.sin ψE) + ρ ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq ψE + ρ ^ 2 * ha
  have hlt_disc : (r * Real.cos ψE) ^ 2 < tacDiscriminant r R ρ a ψE := by
    have hid : (r + ρ) ^ 2 = r ^ 2 + 2 * r * ρ + ρ ^ 2 := by ring
    rw [tacDiscriminant_eq_sq_sub_sq ha]
    linarith [pow_lt_pow_left₀ hrR (by positivity) two_ne_zero]
  have habs_lt : |r * Real.cos ψE| < Real.sqrt (tacDiscriminant r R ρ a ψE) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_disc
  rw [tacDist_def]; linarith [le_abs_self (r * Real.cos ψE)]

/-- General orientation-signed loop-closure quadratic equation satisfied by `tacDist` when
`0 ≤ tacDiscriminant r R ρ a ψE`. -/
theorem tacDist_quadratic_general_eq {r R ρ a ψE : ℝ}
    (hdisc : 0 ≤ tacDiscriminant r R ρ a ψE) :
    tacDist r R ρ a ψE ^ 2 + 2 * r * Real.cos ψE * tacDist r R ρ a ψE +
      (r ^ 2 + ρ ^ 2 + 2 * a * r * ρ * Real.sin ψE - R ^ 2) = 0 := by
  have hs : Real.sqrt (tacDiscriminant r R ρ a ψE) ^ 2 =
      -r ^ 2 * Real.sin ψE ^ 2 - 2 * a * r * ρ * Real.sin ψE - ρ ^ 2 + R ^ 2 := by
    rw [Real.sq_sqrt hdisc, tacDiscriminant_def]
  rw [tacDist_def]; linear_combination hs - r ^ 2 * Real.cos_sq_add_sin_sq ψE

/-- Clockwise (`a = -1`) loop-closure quadratic equation:
$\overline{EI}^2 + (2 r \cos \psi_E)\overline{EI} + (r^2 + \rho^2 - 2 r \rho \sin \psi_E - R^2)
= 0$. -/
theorem tacDist_quadratic_eq {r R ρ ψE : ℝ} (hdisc : 0 ≤ tacDiscriminant r R ρ (-1) ψE) :
    tacDist r R ρ (-1) ψE ^ 2 + 2 * r * Real.cos ψE * tacDist r R ρ (-1) ψE +
      (r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.sin ψE - R ^ 2) = 0 := by
  simpa [sub_eq_add_neg, mul_assoc] using tacDist_quadratic_general_eq hdisc

/-- Pursuer position $p_{E0} + \overline{EI} \, u(\psi_E) + v_{\perp}$ on `containmentRing R` at
the instant of tangent capture. -/
noncomputable def tacPursuerPoint (r R ρ a ψE : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  evaderAxisInit r + tacDist r R ρ a ψE • EuclideanGeometry.unitDir ψE + tacPerpVec ρ a ψE

/-- Definitional unfolding of `tacPursuerPoint`. -/
theorem tacPursuerPoint_def (r R ρ a ψE : ℝ) :
    tacPursuerPoint r R ρ a ψE =
      evaderAxisInit r + tacDist r R ρ a ψE • EuclideanGeometry.unitDir ψE +
        tacPerpVec ρ a ψE := by rw [tacPursuerPoint]

private lemma norm_loop_point_sq (r d ρ a ψE : ℝ) (ha : a ^ 2 = 1) :
    ‖evaderAxisInit r + d • EuclideanGeometry.unitDir ψE + tacPerpVec ρ a ψE‖ ^ 2 =
      d ^ 2 + 2 * r * Real.cos ψE * d + (r ^ 2 + ρ ^ 2 + 2 * a * r * ρ * Real.sin ψE) := by
  rw [norm_sq_fin2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, evaderAxisInit_apply_zero,
    evaderAxisInit_apply_one, EuclideanGeometry.unitDir_apply_zero,
    EuclideanGeometry.unitDir_apply_one, tacPerpVec_apply_zero, tacPerpVec_apply_one]
  linear_combination (d ^ 2 + a ^ 2 * ρ ^ 2) * Real.cos_sq_add_sin_sq ψE + ρ ^ 2 * ha

/-- Vector-loop closure on `containmentRing R`: for `0 ≤ R`, `0 ≤ tacDiscriminant r R ρ a ψE`, and
`a ^ 2 = 1`, `‖tacPursuerPoint r R ρ a ψE‖ = R`. -/
theorem norm_tacPursuerPoint_eq {r R ρ a ψE : ℝ} (hR : 0 ≤ R)
    (hdisc : 0 ≤ tacDiscriminant r R ρ a ψE) (ha : a ^ 2 = 1) :
    ‖tacPursuerPoint r R ρ a ψE‖ = R := by
  refine eq_of_sq_eq_of_nonneg (norm_nonneg _) hR ?_
  rw [tacPursuerPoint_def, norm_loop_point_sq r _ ρ a ψE ha]
  linear_combination tacDist_quadratic_general_eq hdisc

/-- Membership `tacPursuerPoint r R ρ a ψE ∈ containmentRing R`. -/
theorem tacPursuerPoint_mem_containmentRing {r R ρ a ψE : ℝ} (hR : 0 ≤ R)
    (hdisc : 0 ≤ tacDiscriminant r R ρ a ψE) (ha : a ^ 2 = 1) :
    tacPursuerPoint r R ρ a ψE ∈ containmentRing R := by
  rw [mem_containmentRing_iff, norm_tacPursuerPoint_eq hR hdisc ha]

/-- Distance from `tacPursuerPoint` to the tangent foot `evaderAxisInit r + tacDist • unitDir ψE`
equals `ρ` when `0 ≤ ρ` and `a ^ 2 = 1`. -/
theorem losDist_tacPursuerPoint_foot {r R ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : a ^ 2 = 1) (ψE : ℝ) :
    losDist (tacPursuerPoint r R ρ a ψE)
      (evaderAxisInit r + tacDist r R ρ a ψE • EuclideanGeometry.unitDir ψE) = ρ := by
  rw [losDist_def, dist_comm, dist_eq_norm, tacPursuerPoint_def, add_sub_cancel_left,
    norm_tacPerpVec hρ ha]

/-- Literal tangent-foot formula $-r \cos \psi_E + \sqrt{-r^2 \sin \psi_E + 2 r \rho \sin \psi_E -
\rho^2 + R^2}$ with unsquared first $\sin \psi_E$ term. -/
noncomputable def tacDistLiteral (r R ρ ψE : ℝ) : ℝ :=
  -r * Real.cos ψE + Real.sqrt (-r ^ 2 * Real.sin ψE + 2 * r * ρ * Real.sin ψE - ρ ^ 2 + R ^ 2)

/-- Definitional unfolding of `tacDistLiteral`. -/
theorem tacDistLiteral_def (r R ρ ψE : ℝ) :
    tacDistLiteral r R ρ ψE =
      -r * Real.cos ψE +
        Real.sqrt (-r ^ 2 * Real.sin ψE + 2 * r * ρ * Real.sin ψE - ρ ^ 2 + R ^ 2) := by
  rw [tacDistLiteral]

/-- Counterexample on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`, `ψE = 8 * π / 5`: the unsquared-sine
formula `tacDistLiteral` fails the loop-closure quadratic equation and produces a point strictly
outside `containmentRing 1`. -/
theorem erratum_tacDist_literal_unsquared_sin_fails :
    tacDistLiteral (2 / 5) 1 (1 / 2) (8 * Real.pi / 5) ^ 2 +
        2 * (2 / 5) * Real.cos (8 * Real.pi / 5) *
          tacDistLiteral (2 / 5) 1 (1 / 2) (8 * Real.pi / 5) +
        ((2 / 5) ^ 2 + (1 / 2) ^ 2 - 2 * (2 / 5) * (1 / 2) * Real.sin (8 * Real.pi / 5) -
          1 ^ 2) ≠ 0 ∧
      evaderAxisInit (2 / 5) +
          tacDistLiteral (2 / 5) 1 (1 / 2) (8 * Real.pi / 5) •
            EuclideanGeometry.unitDir (8 * Real.pi / 5) +
          tacPerpVec (1 / 2) (-1) (8 * Real.pi / 5) ∉
        containmentRing 1 := by
  obtain ⟨_, hs_lo, hs_hi⟩ := sin_eight_pi_div_five_bounds
  have hrad_nn : 0 ≤ -(2 / 5 : ℝ) ^ 2 * Real.sin (8 * Real.pi / 5) +
      2 * (2 / 5) * (1 / 2) * Real.sin (8 * Real.pi / 5) - (1 / 2) ^ 2 + 1 ^ 2 := by linarith
  have hs_sq := Real.sq_sqrt hrad_nn
  have hres : tacDistLiteral (2 / 5) 1 (1 / 2) (8 * Real.pi / 5) ^ 2 +
      2 * (2 / 5) * Real.cos (8 * Real.pi / 5) *
        tacDistLiteral (2 / 5) 1 (1 / 2) (8 * Real.pi / 5) +
      ((2 / 5) ^ 2 + (1 / 2) ^ 2 -
        2 * (2 / 5) * (1 / 2) * Real.sin (8 * Real.pi / 5) - 1 ^ 2) =
      (2 / 5) ^ 2 * Real.sin (8 * Real.pi / 5) * (Real.sin (8 * Real.pi / 5) - 1) := by
    rw [tacDistLiteral_def]
    linear_combination hs_sq - (2 / 5) ^ 2 * Real.cos_sq_add_sin_sq (8 * Real.pi / 5)
  have hpos_res :
      0 < (2 / 5 : ℝ) ^ 2 * Real.sin (8 * Real.pi / 5) * (Real.sin (8 * Real.pi / 5) - 1) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) (by linarith)
  refine ⟨by rw [hres]; exact hpos_res.ne', ?_⟩
  rw [mem_containmentRing_iff]; intro hnorm
  have hnorm_sq : ‖evaderAxisInit (2 / 5) +
      tacDistLiteral (2 / 5) 1 (1 / 2) (8 * Real.pi / 5) •
        EuclideanGeometry.unitDir (8 * Real.pi / 5) +
      tacPerpVec (1 / 2) (-1) (8 * Real.pi / 5)‖ ^ 2 =
      1 ^ 2 + (2 / 5) ^ 2 * Real.sin (8 * Real.pi / 5) * (Real.sin (8 * Real.pi / 5) - 1) := by
    rw [norm_loop_point_sq (2 / 5) _ (1 / 2) (-1) (8 * Real.pi / 5) (by norm_num)]
    linear_combination hres
  rw [hnorm] at hnorm_sq; linarith

/-- Chord length $c = \sqrt{(\overline{EF} - \overline{EI})^2 + \rho^2}$ between `exitPoint` and
`tacPursuerPoint` on `containmentRing R`. -/
noncomputable def tacChordLen (r R ρ a ψE : ℝ) : ℝ :=
  Real.sqrt ((exitDist (evaderAxisInit r) R ψE - tacDist r R ρ a ψE) ^ 2 + ρ ^ 2)

/-- Definitional unfolding of `tacChordLen`. -/
theorem tacChordLen_def (r R ρ a ψE : ℝ) :
    tacChordLen r R ρ a ψE =
      Real.sqrt ((exitDist (evaderAxisInit r) R ψE - tacDist r R ρ a ψE) ^ 2 + ρ ^ 2) := by
  rw [tacChordLen]

/-- Nonnegativity of `tacChordLen`. -/
theorem tacChordLen_nonneg (r R ρ a ψE : ℝ) : 0 ≤ tacChordLen r R ρ a ψE := Real.sqrt_nonneg _

/-- Pythagorean chord identity between `tacPursuerPoint` and `exitPoint (evaderAxisInit r)` when
`a ^ 2 = 1`. -/
theorem dist_tacPursuerPoint_exitPoint {r R ρ a ψE : ℝ} (ha : a ^ 2 = 1) :
    dist (tacPursuerPoint r R ρ a ψE) (exitPoint (evaderAxisInit r) R ψE) =
      tacChordLen r R ρ a ψE := by
  have hdiff : tacPursuerPoint r R ρ a ψE - exitPoint (evaderAxisInit r) R ψE =
      (tacDist r R ρ a ψE - exitDist (evaderAxisInit r) R ψE) • EuclideanGeometry.unitDir ψE +
        tacPerpVec ρ a ψE := by
    ext i; fin_cases i <;> simp [tacPursuerPoint_def, exitPoint_def] <;> ring
  have hsq : dist (tacPursuerPoint r R ρ a ψE) (exitPoint (evaderAxisInit r) R ψE) ^ 2 =
      (exitDist (evaderAxisInit r) R ψE - tacDist r R ρ a ψE) ^ 2 + ρ ^ 2 := by
    rw [dist_eq_norm, hdiff, norm_add_sq_real, real_inner_smul_left, real_inner_comm,
      inner_tacPerpVec_unitDir, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
      EuclideanGeometry.norm_unitDir, mul_one, sq_abs, norm_sq_fin2, tacPerpVec_apply_zero,
      tacPerpVec_apply_one]
    linear_combination a ^ 2 * ρ ^ 2 * Real.cos_sq_add_sin_sq ψE + ρ ^ 2 * ha
  rw [← Real.sqrt_sq dist_nonneg, hsq, tacChordLen_def]

/-- Diameter bound `tacChordLen r R ρ a ψE ≤ 2 * R` whenever `|r| < R`, `a ^ 2 = 1`, and
`0 ≤ tacDiscriminant r R ρ a ψE`. -/
theorem tacChordLen_le_two_mul {r R ρ a ψE : ℝ} (hr : |r| < R) (ha : a ^ 2 = 1)
    (hdisc : 0 ≤ tacDiscriminant r R ρ a ψE) : tacChordLen r R ρ a ψE ≤ 2 * R := by
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg r) hr
  have hp : ‖evaderAxisInit r‖ < R := by rwa [norm_evaderAxisInit]
  rw [← dist_tacPursuerPoint_exitPoint ha]
  calc
    dist (tacPursuerPoint r R ρ a ψE) (exitPoint (evaderAxisInit r) R ψE) ≤
        ‖tacPursuerPoint r R ρ a ψE‖ + ‖exitPoint (evaderAxisInit r) R ψE‖ :=
      dist_le_norm_add_norm _ _
    _ = 2 * R := by rw [norm_tacPursuerPoint_eq hR.le hdisc ha, norm_exitPoint hp]; ring

/-- Central offset angle $\phi = 2 \arcsin \frac{c}{2 R}$ subtended by `tacChordLen`. -/
noncomputable def tacOffsetAngle (r R ρ a ψE : ℝ) : ℝ :=
  chordOffsetAngle R (tacChordLen r R ρ a ψE)

/-- Definitional unfolding of `tacOffsetAngle`. -/
theorem tacOffsetAngle_def (r R ρ a ψE : ℝ) :
    tacOffsetAngle r R ρ a ψE = chordOffsetAngle R (tacChordLen r R ρ a ψE) := by
  rw [tacOffsetAngle]

/-- Final pursuer angle $\theta_{Pf} = \theta_F - 2 a \arcsin \frac{c}{2 R}$ at tangent capture. -/
noncomputable def tacFinalAngle (r R ρ a ψE : ℝ) : ℝ :=
  aimAngle (evaderAxisInit r) R ψE - a * tacOffsetAngle r R ρ a ψE

/-- Definitional unfolding of `tacFinalAngle`. -/
theorem tacFinalAngle_def (r R ρ a ψE : ℝ) :
    tacFinalAngle r R ρ a ψE =
      aimAngle (evaderAxisInit r) R ψE - a * tacOffsetAngle r R ρ a ψE := by rw [tacFinalAngle]

/-- Initial pursuer angle $\theta_{P0} = \theta_F - a \frac{\gamma \overline{EI}}{R} -
2 a \arcsin \frac{c}{2 R}$ for tangent capture. -/
noncomputable def tacInitialAngle (r R ρ vP vE a ψE : ℝ) : ℝ :=
  aimAngle (evaderAxisInit r) R ψE -
    a * (speedRatio vP vE * tacDist r R ρ a ψE / R) - a * tacOffsetAngle r R ρ a ψE

/-- Definitional unfolding of `tacInitialAngle`. -/
theorem tacInitialAngle_def (r R ρ vP vE a ψE : ℝ) :
    tacInitialAngle r R ρ vP vE a ψE =
      aimAngle (evaderAxisInit r) R ψE -
        a * (speedRatio vP vE * tacDist r R ρ a ψE / R) - a * tacOffsetAngle r R ρ a ψE := by
  rw [tacInitialAngle]

/-- Angular range $\frac{\gamma \overline{EI}}{R} + 2 \arcsin \frac{c}{2 R}$ for tangent capture. -/
noncomputable def tacRange (r R ρ vP vE a ψE : ℝ) : ℝ :=
  speedRatio vP vE * tacDist r R ρ a ψE / R + tacOffsetAngle r R ρ a ψE

/-- Definitional unfolding of `tacRange`. -/
theorem tacRange_def (r R ρ vP vE a ψE : ℝ) :
    tacRange r R ρ vP vE a ψE =
      speedRatio vP vE * tacDist r R ρ a ψE / R + tacOffsetAngle r R ρ a ψE := by rw [tacRange]

/-- Relationship `tacInitialAngle = aimAngle - a * tacRange`. -/
theorem tacInitialAngle_eq_sub_mul_tacRange (r R ρ vP vE a ψE : ℝ) :
    tacInitialAngle r R ρ vP vE a ψE =
      aimAngle (evaderAxisInit r) R ψE - a * tacRange r R ρ vP vE a ψE := by
  rw [tacInitialAngle_def, tacRange_def]; ring

private lemma tacPursuerPoint_cross_nonneg {r R ρ a ψE : ℝ} (hr : |r| < R) (hρ0 : 0 ≤ ρ)
    (ha : a ^ 2 = 1) (hdisc : 0 ≤ tacDiscriminant r R ρ a ψE) :
    0 ≤ -a * (exitPoint (evaderAxisInit r) R ψE 0 * tacPursuerPoint r R ρ a ψE 1 -
      exitPoint (evaderAxisInit r) R ψE 1 * tacPursuerPoint r R ρ a ψE 0) := by
  let A := Real.sqrt (R ^ 2 - r ^ 2 * Real.sin ψE ^ 2)
  let B := Real.sqrt (tacDiscriminant r R ρ a ψE)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _; have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = R ^ 2 - r ^ 2 * Real.sin ψE ^ 2 := by
    apply Real.sq_sqrt
    have hle := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one ψE) (sq_nonneg r)
    have hr_sq : r ^ 2 < R ^ 2 := by
      rw [← sq_abs r]; exact pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero
    linarith
  have hB_sq : B ^ 2 = -r ^ 2 * Real.sin ψE ^ 2 - 2 * a * r * ρ * Real.sin ψE - ρ ^ 2 + R ^ 2 := by
    rw [Real.sq_sqrt hdisc, tacDiscriminant_def]
  have hexpr : -a * (exitPoint (evaderAxisInit r) R ψE 0 * tacPursuerPoint r R ρ a ψE 1 -
      exitPoint (evaderAxisInit r) R ψE 1 * tacPursuerPoint r R ρ a ψE 0) =
      (A - B) * (a * r * Real.sin ψE) + ρ * A := by
    rw [exitPoint_apply_zero, exitPoint_apply_one, tacPursuerPoint_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, evaderAxisInit_apply_zero,
      evaderAxisInit_apply_one, EuclideanGeometry.unitDir_apply_zero,
      EuclideanGeometry.unitDir_apply_one, tacPerpVec_apply_zero, tacPerpVec_apply_one]
    rw [exitDist_evaderAxisInit, tacDist_def]
    change -a * ((r + (-r * Real.cos ψE + A) * Real.cos ψE) *
        (0 + (-r * Real.cos ψE + B) * Real.sin ψE + -a * ρ * Real.cos ψE) -
        (0 + (-r * Real.cos ψE + A) * Real.sin ψE) *
        (r + (-r * Real.cos ψE + B) * Real.cos ψE + a * ρ * Real.sin ψE)) =
      (A - B) * (a * r * Real.sin ψE) + ρ * A
    linear_combination
      a ^ 2 * ρ * (-r * Real.cos ψE + A) * Real.cos_sq_add_sin_sq ψE + ρ * A * ha
  rw [hexpr]
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · rw [eq_of_sq_eq_of_nonneg hA_nn hB_nn (by rw [hA_sq, hB_sq]; ring)]; simp
  · have h2ρ : 2 * ρ * ((A - B) * (a * r * Real.sin ψE) + ρ * A) =
        (A + B) * ((A - B) ^ 2 + ρ ^ 2) := by linear_combination (A - B) * (hB_sq - hA_sq)
    have hrhs_nn : 0 ≤ (A + B) * ((A - B) ^ 2 + ρ ^ 2) := by positivity
    rw [← h2ρ] at hrhs_nn; exact nonneg_of_mul_nonneg_right hrhs_nn (by positivity)

/-- Polar-angle exactness of `tacFinalAngle`: whenever `|r| < R`, `0 ≤ ρ`, `a ^ 2 = 1`, and
`0 ≤ tacDiscriminant r R ρ a ψE`, `tacPursuerPoint r R ρ a ψE = R • unitDir (tacFinalAngle ...)`. -/
theorem tacPursuerPoint_eq_smul_unitDir_tacFinalAngle {r R ρ a ψE : ℝ} (hr : |r| < R)
    (hρ0 : 0 ≤ ρ) (ha : a ^ 2 = 1) (hdisc : 0 ≤ tacDiscriminant r R ρ a ψE) :
    tacPursuerPoint r R ρ a ψE = R • EuclideanGeometry.unitDir (tacFinalAngle r R ρ a ψE) := by
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg r) hr
  have hp : ‖evaderAxisInit r‖ < R := by rwa [norm_evaderAxisInit]
  let F := exitPoint (evaderAxisInit r) R ψE; let P := tacPursuerPoint r R ρ a ψE
  let θF := aimAngle (evaderAxisInit r) R ψE; let φ := tacOffsetAngle r R ρ a ψE
  let Q := R • EuclideanGeometry.unitDir (θF - a * φ)
  have hF_eq : F = R • EuclideanGeometry.unitDir θF := exitPoint_eq_smul_unitDir_aimAngle hp ψE
  have hF0 : F 0 = R * Real.cos θF := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hF_eq
  have hF1 : F 1 = R * Real.sin θF := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hF_eq
  have hP_norm : ‖P‖ = R := norm_tacPursuerPoint_eq hR.le hdisc ha
  have hQ_norm : ‖Q‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, EuclideanGeometry.norm_unitDir, mul_one]
  have hc_le : tacChordLen r R ρ a ψE ≤ 2 * R := tacChordLen_le_two_mul hr ha hdisc
  have hdist_PQ : dist P F = dist Q F := by
    rw [dist_tacPursuerPoint_exitPoint ha, hF_eq]
    exact (dist_smul_unitDir_sub_chordOffsetAngle hR (tacChordLen_nonneg _ _ _ _ _) hc_le ha
      θF).symm
  have hinner_eq : ⟪F, P⟫_ℝ = ⟪F, Q⟫_ℝ := by
    have h1 : dist P F ^ 2 = ‖P‖ ^ 2 + ‖F‖ ^ 2 - 2 * ⟪F, P⟫_ℝ := by
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm]; ring
    have h2 : dist Q F ^ 2 = ‖Q‖ ^ 2 + ‖F‖ ^ 2 - 2 * ⟪F, Q⟫_ℝ := by
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm]; ring
    rw [hP_norm] at h1; rw [hQ_norm] at h2; rw [hdist_PQ] at h1; linarith
  let detP : ℝ := F 0 * P 1 - F 1 * P 0; let detQ : ℝ := F 0 * Q 1 - F 1 * Q 0
  have hlagrange (v : EuclideanSpace ℝ (Fin 2)) :
      ⟪F, v⟫_ℝ ^ 2 + (F 0 * v 1 - F 1 * v 0) ^ 2 = R ^ 2 * ‖v‖ ^ 2 := by
    rw [inner_fin2, norm_sq_fin2, hF0, hF1]
    linear_combination R ^ 2 * (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θF
  have hdet_sq : detP ^ 2 = detQ ^ 2 := by
    have hL1 := hlagrange P; have hL2 := hlagrange Q
    rw [hP_norm, hinner_eq] at hL1; rw [hQ_norm] at hL2; linarith
  have hdetQ_val : -a * detQ = R ^ 2 * Real.sin φ := by
    dsimp only [detQ, Q]
    simp only [hF0, hF1, PiLp.smul_apply, smul_eq_mul,
      EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]
    have hF_cs := Real.cos_sq_add_sin_sq θF
    rcases sq_eq_one_iff.mp ha with rfl | rfl
    · simp only [one_mul, neg_one_mul]; rw [Real.sin_sub, Real.cos_sub]
      linear_combination R ^ 2 * Real.sin φ * hF_cs
    · simp only [neg_one_mul, neg_neg, sub_neg_eq_add]; rw [Real.sin_add, Real.cos_add]
      linear_combination R ^ 2 * Real.sin φ * hF_cs
  have hdetQ_nn : 0 ≤ -a * detQ := by
    rw [hdetQ_val]
    exact mul_nonneg (sq_nonneg R) (Real.sin_nonneg_of_nonneg_of_le_pi
      (chordOffsetAngle_nonneg hR (tacChordLen_nonneg _ _ _ _ _) hc_le)
      (chordOffsetAngle_le_pi hR (tacChordLen_nonneg _ _ _ _ _) hc_le))
  have heq_a : -a * detP = -a * detQ :=
    eq_of_sq_eq_of_nonneg (tacPursuerPoint_cross_nonneg hr hρ0 ha hdisc) hdetQ_nn
      (by linear_combination a ^ 2 * hdet_sq)
  have hdet_eq : detP = detQ := by linear_combination -a * heq_a - detP * ha + detQ * ha
  have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have hx : R ^ 2 * (P 0 - Q 0) = F 0 * (⟪F, P⟫_ℝ - ⟪F, Q⟫_ℝ) - F 1 * (detP - detQ) := by
    simp only [inner_fin2, detP, detQ, hF0, hF1]
    linear_combination -R ^ 2 * (P 0 - Q 0) * Real.cos_sq_add_sin_sq θF
  have hy : R ^ 2 * (P 1 - Q 1) = F 1 * (⟪F, P⟫_ℝ - ⟪F, Q⟫_ℝ) + F 0 * (detP - detQ) := by
    simp only [inner_fin2, detP, detQ, hF0, hF1]
    linear_combination -R ^ 2 * (P 1 - Q 1) * Real.cos_sq_add_sin_sq θF
  have hx0 : R ^ 2 * (P 0 - Q 0) = 0 := by rw [hx, hinner_eq, hdet_eq]; ring
  have hy0 : R ^ 2 * (P 1 - Q 1) = 0 := by rw [hy, hinner_eq, hdet_eq]; ring
  exact planar_ext (sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left hR2_ne))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left hR2_ne))

/-- Starting at `tacInitialAngle`, the pursuer angle reaches `tacFinalAngle` at time
`tacDist r R ρ a ψE / vE` when `0 < R` and `0 < vE`. -/
theorem pursuerAngle_tacInitialAngle {r R ρ vP vE a ψE : ℝ} (hR : 0 < R) (hvE : 0 < vE) :
    pursuerAngle R vP a (tacInitialAngle r R ρ vP vE a ψE) (tacDist r R ρ a ψE / vE) =
      tacFinalAngle r R ρ a ψE := by
  rw [pursuerAngle_def, tacInitialAngle_def, tacFinalAngle_def, speedRatio_def]
  field_simp [hR.ne', hvE.ne']; ring

/-- Starting at `tacInitialAngle`, the pursuer reaches `tacPursuerPoint` at time
`tacDist r R ρ a ψE / vE` whenever `|r| < R`, `0 ≤ ρ`, `0 < vE`, `a ^ 2 = 1`, and
`0 ≤ tacDiscriminant r R ρ a ψE`. -/
theorem pursuerPos_tacInitialAngle {r R ρ vP vE a ψE : ℝ} (hr : |r| < R) (hρ0 : 0 ≤ ρ)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) (hdisc : 0 ≤ tacDiscriminant r R ρ a ψE) :
    pursuerPos R vP a (tacInitialAngle r R ρ vP vE a ψE) (tacDist r R ρ a ψE / vE) =
      tacPursuerPoint r R ρ a ψE := by
  rw [pursuerPos_def, pursuerAngle_tacInitialAngle (lt_of_le_of_lt (abs_nonneg r) hr) hvE,
    ← tacPursuerPoint_eq_smul_unitDir_tacFinalAngle hr hρ0 ha hdisc]

/-- Tangent capture (`CapturesAt`) at `tacDist r R ρ a ψE / vE` when `0 ≤ r`, `0 ≤ ρ`,
`r + ρ < R`, `0 < vE`, `a ^ 2 = 1`, and `tacDist r R ρ a ψE ≤ exitDist (evaderAxisInit r) R ψE`. -/
theorem capturesAt_tacInitialAngle {r R ρ vP vE a ψE : ℝ} (hr0 : 0 ≤ r) (hρ0 : 0 ≤ ρ)
    (hrR : r + ρ < R) (hvE : 0 < vE) (ha : a ^ 2 = 1)
    (hle : tacDist r R ρ a ψE ≤ exitDist (evaderAxisInit r) R ψE) :
    CapturesAt (evaderAxisInit r) R ρ vP vE a ψE (tacInitialAngle r R ρ vP vE a ψE)
      (tacDist r R ρ a ψE / vE) := by
  have hr_abs : |r| < R := by rw [abs_of_nonneg hr0]; linarith
  have hdisc := (tacDiscriminant_pos_of_add_lt hr0 hρ0 hrR ha ψE).le
  have hd_pos := tacDist_pos_of_add_lt hr0 hρ0 hrR ha ψE
  rw [capturesAt_iff]; refine ⟨⟨div_nonneg hd_pos.le hvE.le, ?_⟩, ?_⟩
  · rw [exitTime_def]; exact div_le_div_of_nonneg_right hle hvE.le
  · rw [pursuerPos_tacInitialAngle hr_abs hρ0 hvE ha hdisc, evaderPos_def,
      mul_div_cancel₀ _ hvE.ne', losDist_tacPursuerPoint_foot hρ0 ha]

/-- Tangent capture achieves `CapturesBeforeEscape` whenever `0 ≤ r`, `0 ≤ ρ`, `r + ρ < R`,
`0 < vE`, `a ^ 2 = 1`, and `tacDist r R ρ a ψE ≤ exitDist (evaderAxisInit r) R ψE`. -/
theorem capturesBeforeEscape_tacInitialAngle {r R ρ vP vE a ψE : ℝ} (hr0 : 0 ≤ r)
    (hρ0 : 0 ≤ ρ) (hrR : r + ρ < R) (hvE : 0 < vE) (ha : a ^ 2 = 1)
    (hle : tacDist r R ρ a ψE ≤ exitDist (evaderAxisInit r) R ψE) :
    CapturesBeforeEscape (evaderAxisInit r) R ρ vP vE a ψE
      (tacInitialAngle r R ρ vP vE a ψE) := by
  rw [capturesBeforeEscape_iff]; exact ⟨_, capturesAt_tacInitialAngle hr0 hρ0 hrR hvE ha hle⟩

private lemma sq_bounds_of_neg_Ioo {x a b : ℝ} (hlo : a < x) (hhi : x < b) (hb : b ≤ 0) :
    b ^ 2 < x ^ 2 ∧ x ^ 2 < a ^ 2 := ⟨by nlinarith, by nlinarith⟩

private lemma benchmark_tac_geometry_bounds :
    tacDist (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) ≤
        exitDist (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) ∧
      (11 / 25 : ℝ) < exitDist (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) -
        tacDist (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) ∧
      exitDist (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) -
        tacDist (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) < 93 / 200 ∧
      (1 / 2 : ℝ) < excOffsetAngle 1 (1 / 2) ∧ excOffsetAngle 1 (1 / 2) < 26 / 50 ∧
      (33 / 50 : ℝ) < tacOffsetAngle (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) ∧
      tacOffsetAngle (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) < 71 / 100 := by
  obtain ⟨_, hs_lo, hs_hi⟩ := sin_eight_pi_div_five_bounds
  obtain ⟨hs2_lo, hs2_hi⟩ := sq_bounds_of_neg_Ioo hs_lo hs_hi (by norm_num)
  obtain ⟨hA_lo, hA_hi⟩ := sqrt_Ioo (x := 1 ^ 2 - (2 / 5) ^ 2 * Real.sin (8 * Real.pi / 5) ^ 2)
    (a := 23 / 25) (b := 37 / 40) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hdisc_eq : tacDiscriminant (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) =
      1 - (2 / 5 * Real.sin (8 * Real.pi / 5) - 1 / 2) ^ 2 := by
    simpa [sub_eq_add_neg] using tacDiscriminant_eq_sq_sub_sq (r := 2 / 5) (R := 1) (ρ := 1 / 2)
      (a := -1) (ψE := 8 * Real.pi / 5) (by norm_num)
  obtain ⟨hw2_lo, hw2_hi⟩ := sq_bounds_of_neg_Ioo
    (x := 2 / 5 * Real.sin (8 * Real.pi / 5) - 1 / 2) (a := -71 / 80) (b := -22 / 25)
    (by linarith) (by linarith) (by norm_num)
  obtain ⟨hB_lo, hB_hi⟩ := sqrt_Ioo (x := tacDiscriminant (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5))
    (a := 23 / 50) (b := 12 / 25) (by norm_num) (by norm_num)
    (by rw [hdisc_eq]; linarith) (by rw [hdisc_eq]; linarith)
  have hdiff_AB : exitDist (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) -
      tacDist (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) =
      Real.sqrt (1 ^ 2 - (2 / 5) ^ 2 * Real.sin (8 * Real.pi / 5) ^ 2) -
        Real.sqrt (tacDiscriminant (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5)) := by
    rw [exitDist_evaderAxisInit, tacDist_def]; ring
  have hdiff_lo : (11 / 25 : ℝ) < exitDist (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) -
      tacDist (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) := by linarith
  have hdiff_hi : exitDist (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) -
      tacDist (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) < 93 / 200 := by linarith
  have hd_sq_lo := pow_lt_pow_left₀ hdiff_lo (by norm_num) two_ne_zero
  have hd_sq_hi := pow_lt_pow_left₀ hdiff_hi (by linarith) two_ne_zero
  obtain ⟨hc_lo, hc_hi⟩ := sqrt_Ioo
    (x := (exitDist (evaderAxisInit (2 / 5)) 1 (8 * Real.pi / 5) -
      tacDist (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5)) ^ 2 + (1 / 2) ^ 2)
    (a := 33 / 50) (b := 69 / 100) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [← tacChordLen_def] at hc_lo hc_hi
  have hexc_lo : (1 / 2 : ℝ) < excOffsetAngle 1 (1 / 2) := by
    rw [excOffsetAngle_def, chordOffsetAngle_def]
    linarith [lt_arcsin_of_pos (y := (1 / 2 : ℝ) / (2 * 1)) (by norm_num) (by norm_num)]
  have hexc_hi : excOffsetAngle 1 (1 / 2) < 26 / 50 := by
    rw [excOffsetAngle_def, chordOffsetAngle_def]
    linarith [arcsin_lt_of_le_sub_cube (y := (1 / 2 : ℝ) / (2 * 1)) (b := 13 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.two_le_pi]) (by norm_num)]
  have htac_lo : (33 / 50 : ℝ) < tacOffsetAngle (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) := by
    rw [tacOffsetAngle_def, chordOffsetAngle_def]
    linarith [lt_arcsin_of_pos (y := tacChordLen (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) / (2 * 1))
      (by linarith) (by linarith)]
  have htac_hi : tacOffsetAngle (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) < 71 / 100 := by
    rw [tacOffsetAngle_def, chordOffsetAngle_def]
    linarith [arcsin_lt_of_le_sub_cube
      (y := tacChordLen (2 / 5) 1 (1 / 2) (-1) (8 * Real.pi / 5) / (2 * 1)) (b := 71 / 200)
      (by linarith) (by linarith) (by norm_num) (by linarith [Real.two_le_pi]) (by linarith)]
  exact ⟨by linarith, hdiff_lo, hdiff_hi, hexc_lo, hexc_hi, htac_lo, htac_hi⟩

/-- Benchmark comparison on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`, `vP = 1 / 2`, `vE = 1`, `a = -1`,
`ψE = 8 * π / 5`: tangent capture achieves capture before escape with `tacRange < excRange`. -/
theorem benchmark_tac_vs_exc_comparison :
    CapturesBeforeEscape (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) (8 * Real.pi / 5)
        (tacInitialAngle (2 / 5) 1 (1 / 2) (1 / 2) 1 (-1) (8 * Real.pi / 5)) ∧
      tacRange (2 / 5) 1 (1 / 2) (1 / 2) 1 (-1) (8 * Real.pi / 5) <
        excRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (8 * Real.pi / 5) := by
  obtain ⟨hle, hdiff_lo, _, hexc_lo, _, _, htac_hi⟩ := benchmark_tac_geometry_bounds
  refine ⟨capturesBeforeEscape_tacInitialAngle (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num) hle, ?_⟩
  rw [tacRange_def, excRange_def, speedRatio_def]; linarith

/-- Parameter-regime sharpness on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`, `a = -1`, `ψE = 8 * π / 5`:
at `vP = 1 / 10, vE = 1` (`γ = 1 / 10`), `excRange < tacRange` with interior tangent capture. -/
theorem exists_gamma_tacRange_gt_excRange :
    CapturesBeforeEscape (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 10) 1 (-1) (8 * Real.pi / 5)
        (tacInitialAngle (2 / 5) 1 (1 / 2) (1 / 10) 1 (-1) (8 * Real.pi / 5)) ∧
      excRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 10) 1 (8 * Real.pi / 5) <
        tacRange (2 / 5) 1 (1 / 2) (1 / 10) 1 (-1) (8 * Real.pi / 5) := by
  obtain ⟨hle, _, hdiff_hi, _, hexc_hi, htac_lo, _⟩ := benchmark_tac_geometry_bounds
  refine ⟨capturesBeforeEscape_tacInitialAngle (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num) hle, ?_⟩
  rw [tacRange_def, excRange_def, speedRatio_def]; linarith

end Papers.arxiv_2310_01203
