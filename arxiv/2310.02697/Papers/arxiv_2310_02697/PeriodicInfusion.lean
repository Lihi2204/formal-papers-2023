module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ruschel, Benoit Huard, "Sounding the
   metabolic orchestra: A delay dynamical systems perspective on the glucose-insulin regulatory
   response to on-off glucose infusion", arXiv:2310.02697, https://arxiv.org/abs/2310.02697.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_02697.Model
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Periodic On-Off Glucose Infusion, Dose Asymptotics, and Autonomous Oscillator Embedding

This module formalizes the periodic on-off glucose infusion protocol, square-wave Heaviside and
period-averaged dose asymptotics, clinical equal-dose pulse comparisons, rational `(p : q)`
period-locking kinematics, timing-shift (`σ_G`) invariance of trajectories and glycemic extrema,
and the appended two-dimensional Stuart-Landau autonomous oscillator embedding studied by Ruschel
and Huard under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.02697».smoothStep`, `Papers.«arxiv-2310.02697».infusionHeaviside`:
  steepness-`k` sigmoidal step function `h(y) = (1 + exp(-k y))⁻¹` and Heaviside limit `H(y)` as
  `k → +∞`.
- `Papers.«arxiv-2310.02697».shotProfile`,
  `Papers.«arxiv-2310.02697».periodicGlucoseInfusion`,
  `Papers.«arxiv-2310.02697».avgInfusionRate`: smooth `T_in`-periodic on-off shot profile `s(t)`,
  shifted glucose infusion protocol `G_in(t) = G_max * s(t - σ_G)`, smoothness, positivity and
  dissipative trajectory bounds, pointwise square-wave limits, and period-averaged integral
  convergence to `Ḡ = G_max * t_in / T_in` as `k → +∞`.
- `Papers.«arxiv-2310.02697».clinicalEqualDoseComparison_720`,
  `Papers.«arxiv-2310.02697».IsRationalResonance`,
  `Papers.«arxiv-2310.02697».periodic_of_isRationalResonance`: pulse-stretching dose invariance,
  12-hour (`720`-minute, `T_in = 180`) clinical pulse comparison converging to `288` mg/dl, and
  common locking period `p * T_in` at rational `(p : q)` resonance `p * T_in = q * T_0`.
- `Papers.«arxiv-2310.02697».isGlucoseInsulinSol_periodicGlucoseInfusion_shift_iff`,
  `Papers.«arxiv-2310.02697».timingShift_preserves_periodic_and_ranges`,
  `Papers.«arxiv-2310.02697».timingShift_preserves_extrema`: invariance of solution trajectories
  up to time translation, periodicity, ranges, and glycemic/insulin extrema with respect to the
  infusion timing lag `σ_G`.
- `Papers.«arxiv-2310.02697».IsPrintedAppendedOscillatorSol`,
  `Papers.«arxiv-2310.02697».IsRepairedAppendedOscillatorSol`,
  `Papers.«arxiv-2310.02697».printedAutonomousInfusion`,
  `Papers.«arxiv-2310.02697».repairedAutonomousInfusion`,
  `Papers.«arxiv-2310.02697».oscillatorTrajX`,
  `Papers.«arxiv-2310.02697».oscillatorTrajY`,
  `Papers.«arxiv-2310.02697».IsCoupledAutonomousInfusionSol`: counterexamples to the printed
  appended oscillator and phase shift, closed-form global orbital asymptotic stability of the unit
  circle for every nonzero initial state on `[0, ∞)`, and exact equivalence between periodic
  forcing and the repaired autonomous oscillator embedding.

## Source correspondence

- `main.tex` (`arXiv:2310.02697v1`):
  - Results, lines 203–288: periodic on-off glucose infusion, `(p : q)` rational resonance
    condition `p T_in = q T_0` (line 238), and average glucose dose per minute
    `Ḡ = G_max t_in / T_in` (lines 272, 282).
  - Discussion, lines 301–304: 12-hour (`T_in = 180` min) equal-dose comparison between
    `(G_max = 2.4, t_in = 30)` and `(G_max = 1.2, t_in = 60)` with `Ḡ = 0.4` and total dose `288`.
  - Discussion, lines 320–324: independence of periodic glucose-insulin ranges from infusion start
    timing `σ_G` and forward positivity under bounded periodic infusion.
  - Methods, lines 432–448, Eq. `\label{eq:Gin-periodic-forcing}`: smooth periodic on-off infusion
    `G_in(t)` and sigmoidal step `h(y) = (1 + exp(-k y))⁻¹` approximating `H(y)`.
  - Methods, lines 457–472: appended two-dimensional autonomous oscillator ODE and autonomous
    representation of `G_in(t)` for numerical bifurcation continuation.
-/

public section

namespace Papers.arxiv_2310_02697

open Real Set Filter Topology MeasureTheory

/-! ### 1. Smooth Sigmoid Step `h(y)` and Heaviside Limit -/

/-- Smooth sigmoidal step function `h(y) = Real.sigmoid (k * y) = (1 + exp(-k * y))⁻¹` with
steepness parameter `k`. -/
noncomputable def smoothStep (k y : ℝ) : ℝ := Real.sigmoid (k * y)

theorem smoothStep_def (k : ℝ) : smoothStep k = fun y ↦ Real.sigmoid (k * y) := by rfl

theorem smoothStep_apply (k y : ℝ) : smoothStep k y = Real.sigmoid (k * y) := by rfl

/-- Explicit exponential-inverse formula `h(y) = (1 + exp(-k * y))⁻¹`. -/
theorem smoothStep_eq_inv_one_add_exp (k y : ℝ) :
    smoothStep k y = (1 + Real.exp (-k * y))⁻¹ := by
  rw [smoothStep_apply, Real.sigmoid_def]; ring_nf

/-- Strict positivity `0 < smoothStep k y` for all `k, y : ℝ`. -/
theorem smoothStep_pos (k y : ℝ) : 0 < smoothStep k y := Real.sigmoid_pos (k * y)

/-- Nonnegativity `0 ≤ smoothStep k y` for all `k, y : ℝ`. -/
theorem smoothStep_nonneg (k y : ℝ) : 0 ≤ smoothStep k y := Real.sigmoid_nonneg (k * y)

/-- Strict upper bound `smoothStep k y < 1` for all `k, y : ℝ`. -/
theorem smoothStep_lt_one (k y : ℝ) : smoothStep k y < 1 := Real.sigmoid_lt_one (k * y)

/-- Non-strict upper bound `smoothStep k y ≤ 1` for all `k, y : ℝ`. -/
theorem smoothStep_le_one (k y : ℝ) : smoothStep k y ≤ 1 := Real.sigmoid_le_one (k * y)

@[simp]
theorem smoothStep_zero_right (k : ℝ) : smoothStep k 0 = 1 / 2 := by
  rw [smoothStep_apply, mul_zero, Real.sigmoid_zero]; norm_num

@[simp]
theorem smoothStep_zero_left (y : ℝ) : smoothStep 0 y = 1 / 2 := by
  rw [smoothStep_apply, zero_mul, Real.sigmoid_zero]; norm_num

/-- Reflection symmetry `smoothStep k (-y) = 1 - smoothStep k y`. -/
theorem smoothStep_neg (k y : ℝ) : smoothStep k (-y) = 1 - smoothStep k y := by
  rw [smoothStep_apply, smoothStep_apply, mul_neg, Real.sigmoid_neg]

/-- Strict monotonicity of `y ↦ smoothStep k y` for positive steepness `0 < k`. -/
theorem strictMono_smoothStep {k : ℝ} (hk : 0 < k) : StrictMono (smoothStep k) :=
  fun _ _ hab ↦ Real.sigmoid_strictMono (mul_lt_mul_of_pos_left hab hk)

/-- Analytic (`ContDiff ℝ ⊤`) regularity of `y ↦ smoothStep k y`. -/
theorem contDiff_top_smoothStep (k : ℝ) : ContDiff ℝ ⊤ (smoothStep k) := by
  rw [smoothStep_def]; exact contDiff_sigmoid.comp (contDiff_const.mul contDiff_id)

/-- Smoothness `ContDiff ℝ n (smoothStep k)` at arbitrary smoothness order `n : WithTop ℕ∞`. -/
theorem contDiff_smoothStep (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (smoothStep k) :=
  (contDiff_top_smoothStep k).of_le le_top

/-- Continuity of `y ↦ smoothStep k y`. -/
theorem continuous_smoothStep (k : ℝ) : Continuous (smoothStep k) :=
  (contDiff_top_smoothStep k).continuous

/-- Right-continuous Heaviside unit step function `H(y) = 1` for `y ≥ 0` and `H(y) = 0` for
`y < 0`. -/
noncomputable def infusionHeaviside (y : ℝ) : ℝ := if 0 ≤ y then 1 else 0

theorem infusionHeaviside_def : infusionHeaviside = fun y ↦ if 0 ≤ y then 1 else 0 := by rfl

theorem infusionHeaviside_apply (y : ℝ) : infusionHeaviside y = if 0 ≤ y then 1 else 0 := by rfl

theorem infusionHeaviside_of_nonneg {y : ℝ} (hy : 0 ≤ y) : infusionHeaviside y = 1 := by
  rw [infusionHeaviside_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

theorem infusionHeaviside_of_neg {y : ℝ} (hy : y < 0) : infusionHeaviside y = 0 := by
  rw [infusionHeaviside_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)]

@[simp]
theorem infusionHeaviside_zero : infusionHeaviside 0 = 1 :=
  infusionHeaviside_of_nonneg le_rfl

/-- For `y < 0`, `smoothStep k y → 0` as `k → +∞`. -/
theorem tendsto_smoothStep_atTop_nhds_zero {y : ℝ} (hy : y < 0) :
    Tendsto (fun k : ℝ ↦ smoothStep k y) atTop (𝓝 0) :=
  Real.tendsto_sigmoid_atBot.comp (tendsto_id.atTop_mul_const_of_neg hy)

/-- For `0 < y`, `smoothStep k y → 1` as `k → +∞`. -/
theorem tendsto_smoothStep_atTop_nhds_one {y : ℝ} (hy : 0 < y) :
    Tendsto (fun k : ℝ ↦ smoothStep k y) atTop (𝓝 1) :=
  Real.tendsto_sigmoid_atTop.comp (tendsto_id.atTop_mul_const hy)

/-- Steep-sigmoid limit `smoothStep k y → infusionHeaviside y` (`= 0`) for `y < 0` as `k → +∞`. -/
theorem tendsto_smoothStep_atTop_of_neg {y : ℝ} (hy : y < 0) :
    Tendsto (fun k : ℝ ↦ smoothStep k y) atTop (𝓝 (infusionHeaviside y)) := by
  rw [infusionHeaviside_of_neg hy]; exact tendsto_smoothStep_atTop_nhds_zero hy

/-- Steep-sigmoid limit `smoothStep k y → infusionHeaviside y` (`= 1`) for `0 < y` as `k → +∞`. -/
theorem tendsto_smoothStep_atTop_of_pos {y : ℝ} (hy : 0 < y) :
    Tendsto (fun k : ℝ ↦ smoothStep k y) atTop (𝓝 (infusionHeaviside y)) := by
  rw [infusionHeaviside_of_nonneg hy.le]; exact tendsto_smoothStep_atTop_nhds_one hy

/-! ### 2. On-Off Periodic Infusion Protocol and Square-Wave Dose Asymptotics -/

/-- Dimensionless periodic shot profile
`s(t) = h(sin(2π t / T_in)) * h(sin(2π(t - t_in) / T_in - π))`. -/
noncomputable def shotProfile (k tin Tin t : ℝ) : ℝ :=
  smoothStep k (Real.sin (2 * Real.pi * t / Tin)) *
    smoothStep k (Real.sin (2 * Real.pi * (t - tin) / Tin - Real.pi))

theorem shotProfile_def (k tin Tin : ℝ) :
    shotProfile k tin Tin = fun t ↦
      smoothStep k (Real.sin (2 * Real.pi * t / Tin)) *
        smoothStep k (Real.sin (2 * Real.pi * (t - tin) / Tin - Real.pi)) := by rfl

theorem shotProfile_apply (k tin Tin t : ℝ) :
    shotProfile k tin Tin t =
      smoothStep k (Real.sin (2 * Real.pi * t / Tin)) *
        smoothStep k (Real.sin (2 * Real.pi * (t - tin) / Tin - Real.pi)) := by rfl

/-- Rewriting the second sine factor via `sin(θ - π) = sin(-θ)` as `sin(2π(t_in - t) / T_in)`. -/
theorem shotProfile_eq_mul_sin_sub (k tin Tin t : ℝ) :
    shotProfile k tin Tin t =
      smoothStep k (Real.sin (2 * Real.pi * t / Tin)) *
        smoothStep k (Real.sin (2 * Real.pi * (tin - t) / Tin)) := by
  rw [shotProfile_apply, Real.sin_sub_pi, ← Real.sin_neg]; congr 3; ring

/-- Shifted periodic glucose infusion protocol `G_in(t) = G_max * s(t - σ_G)`. -/
noncomputable def periodicGlucoseInfusion (Gmax k tin Tin sigmaG t : ℝ) : ℝ :=
  Gmax * shotProfile k tin Tin (t - sigmaG)

theorem periodicGlucoseInfusion_def (Gmax k tin Tin sigmaG : ℝ) :
    periodicGlucoseInfusion Gmax k tin Tin sigmaG =
      fun t ↦ Gmax * shotProfile k tin Tin (t - sigmaG) := by rfl

theorem periodicGlucoseInfusion_apply (Gmax k tin Tin sigmaG t : ℝ) :
    periodicGlucoseInfusion Gmax k tin Tin sigmaG t =
      Gmax * shotProfile k tin Tin (t - sigmaG) := by rfl

/-- Average glucose infusion rate `Ḡ = G_max * t_in / T_in` over one period `T_in`. -/
noncomputable def avgInfusionRate (Gmax tin Tin : ℝ) : ℝ := Gmax * tin / Tin

theorem avgInfusionRate_def (Gmax tin Tin : ℝ) :
    avgInfusionRate Gmax tin Tin = Gmax * tin / Tin := by rfl

/-- Strict positivity `0 < shotProfile k tin Tin t` for all `k, tin, Tin, t : ℝ`. -/
theorem shotProfile_pos (k tin Tin t : ℝ) : 0 < shotProfile k tin Tin t :=
  mul_pos (smoothStep_pos _ _) (smoothStep_pos _ _)

/-- Strict upper bound `shotProfile k tin Tin t < 1` for all `k, tin, Tin, t : ℝ`. -/
theorem shotProfile_lt_one (k tin Tin t : ℝ) : shotProfile k tin Tin t < 1 := by
  rw [shotProfile_apply]
  have h1 := smoothStep_lt_one k (Real.sin (2 * Real.pi * t / Tin))
  have h2 := smoothStep_lt_one k (Real.sin (2 * Real.pi * (t - tin) / Tin - Real.pi))
  have hpos := smoothStep_pos k (Real.sin (2 * Real.pi * t / Tin))
  nlinarith

/-- Nonnegativity and unit upper bound `0 ≤ shotProfile k tin Tin t ≤ 1`. -/
theorem shotProfile_bounds (k tin Tin t : ℝ) :
    0 ≤ shotProfile k tin Tin t ∧ shotProfile k tin Tin t ≤ 1 :=
  ⟨(shotProfile_pos k tin Tin t).le, (shotProfile_lt_one k tin Tin t).le⟩

/-- Periodicity `shotProfile k tin Tin (t + Tin) = shotProfile k tin Tin t` for `Tin ≠ 0`. -/
theorem periodic_shotProfile (k tin : ℝ) {Tin : ℝ} (hTin : Tin ≠ 0) :
    Function.Periodic (shotProfile k tin Tin) Tin := by
  intro t; rw [shotProfile_apply, shotProfile_apply]
  have h1 : 2 * Real.pi * (t + Tin) / Tin = 2 * Real.pi * t / Tin + 2 * Real.pi := by
    field_simp [hTin]
  have h2 : 2 * Real.pi * (t + Tin - tin) / Tin - Real.pi =
      (2 * Real.pi * (t - tin) / Tin - Real.pi) + 2 * Real.pi := by field_simp [hTin]; ring
  rw [h1, h2, Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- Periodicity `periodicGlucoseInfusion Gmax k tin Tin sigmaG (t + Tin) = ...` for `Tin ≠ 0`. -/
theorem periodic_periodicGlucoseInfusion (Gmax k tin : ℝ) {Tin : ℝ} (hTin : Tin ≠ 0)
    (sigmaG : ℝ) :
    Function.Periodic (periodicGlucoseInfusion Gmax k tin Tin sigmaG) Tin := by
  intro t; rw [periodicGlucoseInfusion_apply, periodicGlucoseInfusion_apply]
  rw [show t + Tin - sigmaG = (t - sigmaG) + Tin by ring,
    periodic_shotProfile k tin hTin (t - sigmaG)]

/-- Analytic (`ContDiff ℝ ⊤`) regularity of `shotProfile k tin Tin`. -/
theorem contDiff_top_shotProfile (k tin Tin : ℝ) : ContDiff ℝ ⊤ (shotProfile k tin Tin) := by
  rw [shotProfile_def]
  have hlin1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ 2 * Real.pi * t / Tin) :=
    (contDiff_const.mul contDiff_id).div_const Tin
  have hlin2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ 2 * Real.pi * (t - tin) / Tin - Real.pi) :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const Tin).sub contDiff_const
  exact ((contDiff_top_smoothStep k).comp (Real.contDiff_sin.comp hlin1)).mul
    ((contDiff_top_smoothStep k).comp (Real.contDiff_sin.comp hlin2))

/-- Analytic (`ContDiff ℝ ⊤`) regularity of `periodicGlucoseInfusion Gmax k tin Tin sigmaG`. -/
theorem contDiff_top_periodicGlucoseInfusion (Gmax k tin Tin sigmaG : ℝ) :
    ContDiff ℝ ⊤ (periodicGlucoseInfusion Gmax k tin Tin sigmaG) := by
  rw [periodicGlucoseInfusion_def]
  exact contDiff_const.mul
    ((contDiff_top_shotProfile k tin Tin).comp (contDiff_id.sub contDiff_const))

/-- Smoothness `ContDiff ℝ n` of `periodicGlucoseInfusion` for any smoothness order `n`. -/
theorem contDiff_periodicGlucoseInfusion (Gmax k tin Tin sigmaG : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (periodicGlucoseInfusion Gmax k tin Tin sigmaG) :=
  (contDiff_top_periodicGlucoseInfusion Gmax k tin Tin sigmaG).of_le le_top

/-- Continuity of `periodicGlucoseInfusion Gmax k tin Tin sigmaG`. -/
theorem continuous_periodicGlucoseInfusion (Gmax k tin Tin sigmaG : ℝ) :
    Continuous (periodicGlucoseInfusion Gmax k tin Tin sigmaG) :=
  (contDiff_top_periodicGlucoseInfusion Gmax k tin Tin sigmaG).continuous

/-- Nonnegativity and amplitude upper bound `0 ≤ periodicGlucoseInfusion ... t ≤ Gmax` for
`0 ≤ Gmax`. -/
theorem periodicGlucoseInfusion_bounds {Gmax : ℝ} (hGmax : 0 ≤ Gmax)
    (k tin Tin sigmaG t : ℝ) :
    0 ≤ periodicGlucoseInfusion Gmax k tin Tin sigmaG t ∧
      periodicGlucoseInfusion Gmax k tin Tin sigmaG t ≤ Gmax := by
  rw [periodicGlucoseInfusion_apply]
  obtain ⟨h0, h1⟩ := shotProfile_bounds k tin Tin (t - sigmaG)
  exact ⟨mul_nonneg hGmax h0, by nlinarith⟩

/-- Strict bounds `0 < periodicGlucoseInfusion ... t < Gmax` when `0 < Gmax`. -/
theorem periodicGlucoseInfusion_strict_bounds {Gmax : ℝ} (hGmax : 0 < Gmax)
    (k tin Tin sigmaG t : ℝ) :
    0 < periodicGlucoseInfusion Gmax k tin Tin sigmaG t ∧
      periodicGlucoseInfusion Gmax k tin Tin sigmaG t < Gmax := by
  rw [periodicGlucoseInfusion_apply]
  exact ⟨mul_pos hGmax (shotProfile_pos k tin Tin (t - sigmaG)),
    by nlinarith [shotProfile_lt_one k tin Tin (t - sigmaG)]⟩

/-- Norm bound `‖periodicGlucoseInfusion Gmax k tin Tin sigmaG t‖ ≤ |Gmax|`. -/
theorem norm_periodicGlucoseInfusion_le (Gmax k tin Tin sigmaG t : ℝ) :
    ‖periodicGlucoseInfusion Gmax k tin Tin sigmaG t‖ ≤ |Gmax| := by
  rw [periodicGlucoseInfusion_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (shotProfile_pos k tin Tin (t - sigmaG))]
  nlinarith [abs_nonneg Gmax, shotProfile_lt_one k tin Tin (t - sigmaG)]

/-- Forward strict positivity and exponential dissipative bounds on `[0, T]` for trajectories of
the standard physiological glucose-insulin DDE driven by `periodicGlucoseInfusion` with
`0 ≤ Gmax` and zero exogenous insulin infusion. -/
theorem dissipative_bounds_of_periodicGlucoseInfusion {tauI tauG T Gmax : ℝ}
    {k tin Tin sigmaG : ℝ} {G I : ℝ → ℝ}
    (htauI : 0 ≤ tauI) (htauG : 0 ≤ tauG) (hGmax : 0 ≤ Gmax)
    (hGcont : ContinuousOn G (Icc (-max tauI tauG) T))
    (hIcont : ContinuousOn I (Icc (-max tauI tauG) T))
    (hsol : IsStdGlucoseInsulinSolOn tauI tauG
      (periodicGlucoseInfusion Gmax k tin Tin sigmaG) (fun _ ↦ 0) G I (Icc 0 T))
    (hhist : ∀ s ∈ Icc (-max tauI tauG) 0, 0 < G s ∧ 0 < I s) :
    ∀ t ∈ Icc 0 T,
      (0 < G t ∧ 0 < I t) ∧
      G t ≤ (Gmax + 180) * 250 + (G 0 - (Gmax + 180) * 250) * Real.exp (-(1 / 250) * t) ∧
      I t ≤ 210 / stdD + (I 0 - 210 / stdD) * Real.exp (-stdD * t) := by
  have hdiss := dissipative_bounds_of_isStdGlucoseInsulinSolOn
    (Imax := 0) htauI htauG hGcont hIcont hsol hhist
    (fun t _ht ↦ ⟨periodicGlucoseInfusion_bounds hGmax k tin Tin sigmaG t, ⟨le_rfl, le_rfl⟩⟩)
  intro t ht
  simpa [zero_add] using hdiss t ht

/-- Pointwise ON-phase limit: for `t ∈ (0, t_in)` with `t_in ≤ T_in / 2`,
`shotProfile k tin Tin t → 1` as `k → +∞`. -/
theorem tendsto_shotProfile_atTop_one {tin Tin t : ℝ} (htin : tin ≤ Tin / 2)
    (ht : t ∈ Ioo 0 tin) :
    Tendsto (fun k : ℝ ↦ shotProfile k tin Tin t) atTop (𝓝 1) := by
  have ht0 : 0 < t := ht.1
  have hTin : 0 < Tin := by linarith [ht.1, ht.2]
  have ha1 : 0 < 2 * Real.pi * t / Tin := by positivity
  have hb1 : 2 * Real.pi * t / Tin < Real.pi := by
    rw [div_lt_iff₀ hTin]; nlinarith [Real.pi_pos, ht.2, htin]
  have hsin1 := Real.sin_pos_of_pos_of_lt_pi ha1 hb1
  have hsub : 0 < tin - t := sub_pos.mpr ht.2
  have ha2 : 0 < 2 * Real.pi * (tin - t) / Tin := by positivity
  have hb2 : 2 * Real.pi * (tin - t) / Tin < Real.pi := by
    rw [div_lt_iff₀ hTin]; nlinarith [Real.pi_pos, ht.1, htin]
  have hsin2 := Real.sin_pos_of_pos_of_lt_pi ha2 hb2
  have hlim := (tendsto_smoothStep_atTop_nhds_one hsin1).mul
    (tendsto_smoothStep_atTop_nhds_one hsin2)
  rw [mul_one] at hlim
  exact hlim.congr fun k ↦ (shotProfile_eq_mul_sin_sub k tin Tin t).symm

/-- Pointwise OFF-phase limit: for `t ∈ (t_in, T_in)` with `0 ≤ t_in` and `t ≠ T_in / 2`,
`shotProfile k tin Tin t → 0` as `k → +∞`. -/
theorem tendsto_shotProfile_atTop_zero_of_ne_half {tin Tin t : ℝ}
    (htin0 : 0 ≤ tin) (ht : t ∈ Ioo tin Tin) (hne : t ≠ Tin / 2) :
    Tendsto (fun k : ℝ ↦ shotProfile k tin Tin t) atTop (𝓝 0) := by
  have hTin : 0 < Tin := by linarith [htin0, ht.1, ht.2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : 0 < t - tin := sub_pos.mpr ht.1
    have ha : 0 < 2 * Real.pi * (t - tin) / Tin := by positivity
    have hb : 2 * Real.pi * (t - tin) / Tin < Real.pi := by
      rw [div_lt_iff₀ hTin]; nlinarith [Real.pi_pos, hlt, htin0]
    have hsin_neg : Real.sin (2 * Real.pi * (t - tin) / Tin - Real.pi) < 0 := by
      rw [Real.sin_sub_pi]; linarith [Real.sin_pos_of_pos_of_lt_pi ha hb]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_smoothStep_atTop_nhds_zero hsin_neg) (fun k ↦ (shotProfile_pos k tin Tin t).le)
      (fun k ↦ by
        rw [shotProfile_apply]
        exact mul_le_of_le_one_left (smoothStep_nonneg _ _) (smoothStep_le_one _ _))
  · have ha : 0 < 2 * Real.pi * t / Tin - Real.pi := by
      have : Real.pi < 2 * Real.pi * t / Tin := by
        rw [lt_div_iff₀ hTin]; nlinarith [Real.pi_pos, hgt]
      linarith
    have hb : 2 * Real.pi * t / Tin - Real.pi < Real.pi := by
      have : 2 * Real.pi * t / Tin < 2 * Real.pi := by
        rw [div_lt_iff₀ hTin]; nlinarith [Real.pi_pos, ht.2]
      linarith
    have hsin_neg : Real.sin (2 * Real.pi * t / Tin) < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi ha hb; rw [Real.sin_sub_pi] at hpos; linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_smoothStep_atTop_nhds_zero hsin_neg) (fun k ↦ (shotProfile_pos k tin Tin t).le)
      (fun k ↦ by
        rw [shotProfile_apply]
        exact mul_le_of_le_one_right (smoothStep_nonneg _ _) (smoothStep_le_one _ _))

/-- Pointwise OFF-phase limit on the entire open interval `(t_in, T_in)` when `0 < t_in`
(including at `t = T_in / 2` when `t_in < T_in / 2`). -/
theorem tendsto_shotProfile_atTop_zero {tin Tin t : ℝ}
    (htin0 : 0 < tin) (ht : t ∈ Ioo tin Tin) :
    Tendsto (fun k : ℝ ↦ shotProfile k tin Tin t) atTop (𝓝 0) := by
  by_cases hEq : t = Tin / 2
  · subst hEq
    have hTin : 0 < Tin := by linarith [htin0, ht.1]
    have hsub : 0 < Tin / 2 - tin := sub_pos.mpr ht.1
    have ha : 0 < 2 * Real.pi * (Tin / 2 - tin) / Tin := by positivity
    have hb : 2 * Real.pi * (Tin / 2 - tin) / Tin < Real.pi := by
      rw [div_lt_iff₀ hTin]; nlinarith [Real.pi_pos, htin0]
    have hsin_neg : Real.sin (2 * Real.pi * (Tin / 2 - tin) / Tin - Real.pi) < 0 := by
      rw [Real.sin_sub_pi]; linarith [Real.sin_pos_of_pos_of_lt_pi ha hb]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_smoothStep_atTop_nhds_zero hsin_neg)
      (fun k ↦ (shotProfile_pos k tin Tin (Tin / 2)).le)
      (fun k ↦ by
        rw [shotProfile_apply]
        exact mul_le_of_le_one_left (smoothStep_nonneg _ _) (smoothStep_le_one _ _))
  · exact tendsto_shotProfile_atTop_zero_of_ne_half htin0.le ht hEq

/-- Single-period integral invariance with respect to the timing lag `σ_G`: for `Tin ≠ 0`,
`∫ t in a..(a + Tin), periodicGlucoseInfusion Gmax k tin Tin sigmaG t` equals
`Gmax * ∫ t in 0..Tin, shotProfile k tin Tin t`. -/
theorem intervalIntegral_periodicGlucoseInfusion_period (Gmax k tin : ℝ) {Tin : ℝ}
    (hTin : Tin ≠ 0) (sigmaG a : ℝ) :
    ∫ t in a..(a + Tin), periodicGlucoseInfusion Gmax k tin Tin sigmaG t =
      Gmax * ∫ t in (0 : ℝ)..Tin, shotProfile k tin Tin t := by
  rw [(periodic_periodicGlucoseInfusion Gmax k tin hTin sigmaG).intervalIntegral_add_eq a sigmaG]
  simp only [periodicGlucoseInfusion_apply]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
  congr 1
  rw [sub_self, show sigmaG + Tin - sigmaG = Tin by ring]

/-- Convergence of the single-period integral of `shotProfile k tin Tin` to `tin` as `k → +∞`
for `0 < Tin` and `0 ≤ tin ≤ Tin / 2`. -/
theorem tendsto_intervalIntegral_shotProfile_atTop {tin Tin : ℝ}
    (hTin : 0 < Tin) (htin0 : 0 ≤ tin) (htin : tin ≤ Tin / 2) :
    Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..Tin, shotProfile k tin Tin t) atTop (𝓝 tin) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 Tin)
  let g : ℝ → ℝ := (Ioo 0 tin).indicator (fun _ ↦ (1 : ℝ))
  have htin_lt : tin < Tin := by linarith
  have hg_int : ∫ t, g t ∂μ = tin := by
    change ∫ t in Ioc 0 Tin, (Ioo 0 tin).indicator (fun _ ↦ (1 : ℝ)) t = tin
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Ioc 0 Tin ∩ Ioo 0 tin = Ioo 0 tin :=
      inter_eq_self_of_subset_right fun x hx ↦ ⟨hx.1, le_trans hx.2.le htin_lt.le⟩
    rw [hinter, setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left htin0, smul_eq_mul,
      mul_one]
  have hcongr : (fun k : ℝ ↦ ∫ t in (0 : ℝ)..Tin, shotProfile k tin Tin t) =
      fun k : ℝ ↦ ∫ t, shotProfile k tin Tin t ∂μ :=
    funext fun _ ↦ intervalIntegral.integral_of_le hTin.le
  rw [hcongr]
  suffices hlim : Tendsto (fun k : ℝ ↦ ∫ t, shotProfile k tin Tin t ∂μ) atTop (𝓝 (∫ t, g t ∂μ)) by
    rwa [hg_int] at hlim
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun k ↦
      (contDiff_top_shotProfile k tin Tin).continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (shotProfile_pos k tin Tin t)]
      exact (shotProfile_lt_one k tin Tin t).le)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
  have hfin : ({tin, Tin / 2, Tin} : Set ℝ).Finite := by simp
  have hae_not : ∀ᵐ t ∂μ, t ∉ ({tin, Tin / 2, Tin} : Set ℝ) :=
    compl_mem_ae_iff.mpr (hfin.measure_zero μ)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_not] with t htIoc htnot
  have hne_tin : t ≠ tin := fun h ↦ htnot (by simp [h])
  have hne_half : t ≠ Tin / 2 := fun h ↦ htnot (by simp [h])
  have hne_Tin : t ≠ Tin := fun h ↦ htnot (by simp [h])
  rcases lt_or_gt_of_ne hne_tin with hlt | hgt
  · have htIoo : t ∈ Ioo 0 tin := ⟨htIoc.1, hlt⟩
    simp only [g, indicator_of_mem htIoo]; exact tendsto_shotProfile_atTop_one htin htIoo
  · have htOff : t ∈ Ioo tin Tin := ⟨hgt, lt_of_le_of_ne htIoc.2 hne_Tin⟩
    have hnotIoo : t ∉ Ioo 0 tin := fun h ↦ not_lt.mpr hgt.le h.2
    simp only [g, indicator_of_notMem hnotIoo]
    exact tendsto_shotProfile_atTop_zero_of_ne_half htin0 htOff hne_half

/-- Period-averaged infusion rate convergence: as `k → +∞`, the average of
`periodicGlucoseInfusion Gmax k tin Tin sigmaG` over `[0, Tin]` converges to
`avgInfusionRate Gmax tin Tin = Gmax * tin / Tin` for all `0 < Tin` and `0 ≤ tin ≤ Tin / 2`. -/
theorem tendsto_periodAvg_periodicGlucoseInfusion (Gmax : ℝ) {tin Tin : ℝ}
    (hTin : 0 < Tin) (htin0 : 0 ≤ tin) (htin : tin ≤ Tin / 2) (sigmaG : ℝ) :
    Tendsto (fun k : ℝ ↦ (1 / Tin) * ∫ t in (0 : ℝ)..Tin,
      periodicGlucoseInfusion Gmax k tin Tin sigmaG t)
      atTop (𝓝 (avgInfusionRate Gmax tin Tin)) := by
  have hcongr : (fun k : ℝ ↦ (1 / Tin) * ∫ t in (0 : ℝ)..Tin,
      periodicGlucoseInfusion Gmax k tin Tin sigmaG t) =
      fun k : ℝ ↦ (Gmax / Tin) * ∫ t in (0 : ℝ)..Tin, shotProfile k tin Tin t := by
    ext k
    have hper := intervalIntegral_periodicGlucoseInfusion_period Gmax k tin hTin.ne' sigmaG 0
    rw [zero_add] at hper; rw [hper]; ring
  rw [hcongr, avgInfusionRate_def]
  convert (tendsto_intervalIntegral_shotProfile_atTop hTin htin0 htin).const_mul (Gmax / Tin)
    using 2
  ring

/-! ### 3. Multi-Period Dose, Clinical Pulse Stretching, and `(p : q)` Rational Resonance -/

/-- Exact integral of `periodicGlucoseInfusion` over `n` consecutive periods `[a, a + n * Tin]`. -/
theorem intervalIntegral_periodicGlucoseInfusion_nat_mul (Gmax k tin : ℝ) {Tin : ℝ}
    (hTin : Tin ≠ 0) (sigmaG a : ℝ) (n : ℕ) :
    ∫ t in a..(a + (n : ℝ) * Tin), periodicGlucoseInfusion Gmax k tin Tin sigmaG t =
      (n : ℝ) * Gmax * ∫ t in (0 : ℝ)..Tin, shotProfile k tin Tin t := by
  have hper := periodic_periodicGlucoseInfusion Gmax k tin hTin sigmaG
  have hint : ∀ t₁ t₂ : ℝ, IntervalIntegrable
      (periodicGlucoseInfusion Gmax k tin Tin sigmaG) volume t₁ t₂ :=
    fun t₁ t₂ ↦ (continuous_periodicGlucoseInfusion Gmax k tin Tin sigmaG).intervalIntegrable t₁ t₂
  have hz := hper.intervalIntegral_add_zsmul_eq (n : ℤ) a hint
  simp only [Int.cast_natCast, zsmul_eq_mul] at hz
  rw [hz, intervalIntegral_periodicGlucoseInfusion_period Gmax k tin hTin sigmaG a]; ring

/-- Convergence of the `n`-period cumulative glucose dose over `[a, a + n * Tin]` to
`(n * Tin) * avgInfusionRate Gmax tin Tin = n * Gmax * tin` as `k → +∞`. -/
theorem tendsto_totalDose_periodicGlucoseInfusion (Gmax : ℝ) {tin Tin : ℝ}
    (hTin : 0 < Tin) (htin0 : 0 ≤ tin) (htin : tin ≤ Tin / 2) (sigmaG a : ℝ) (n : ℕ) :
    Tendsto (fun k : ℝ ↦ ∫ t in a..(a + (n : ℝ) * Tin),
      periodicGlucoseInfusion Gmax k tin Tin sigmaG t)
      atTop (𝓝 (((n : ℝ) * Tin) * avgInfusionRate Gmax tin Tin)) := by
  have hcongr : (fun k : ℝ ↦ ∫ t in a..(a + (n : ℝ) * Tin),
      periodicGlucoseInfusion Gmax k tin Tin sigmaG t) =
      fun k : ℝ ↦ ((n : ℝ) * Gmax) * ∫ t in (0 : ℝ)..Tin, shotProfile k tin Tin t :=
    funext fun k ↦ intervalIntegral_periodicGlucoseInfusion_nat_mul Gmax k tin hTin.ne' sigmaG a n
  rw [hcongr, avgInfusionRate_def]
  convert (tendsto_intervalIntegral_shotProfile_atTop hTin htin0 htin).const_mul ((n : ℝ) * Gmax)
    using 2
  field_simp [hTin.ne']

/-- Pulse-stretching invariance: scaling `t_in` by `c ≠ 0` and dividing `G_max` by `c` preserves
`avgInfusionRate`. -/
theorem avgInfusionRate_div_mul (Gmax : ℝ) {c : ℝ} (hc : c ≠ 0) (tin Tin : ℝ) :
    avgInfusionRate (Gmax / c) (c * tin) Tin = avgInfusionRate Gmax tin Tin := by
  rw [avgInfusionRate_def, avgInfusionRate_def]; field_simp [hc]

/-- Ideal square-wave 12-hour (`720`-minute) clinical total glucose doses `720 * Ḡ = 288` mg/dl
for both `(G_max = 12 / 5, t_in = 30)` and `(G_max = 6 / 5, t_in = 60)` at `T_in = 180` min. -/
theorem clinicalIdealDose_720 :
    720 * avgInfusionRate (12 / 5) 30 180 = 288 ∧
    720 * avgInfusionRate (6 / 5) 60 180 = 288 := by
  rw [avgInfusionRate_def, avgInfusionRate_def]; norm_num

/-- Clinical 12-hour (`720`-minute, four `180`-minute cycles) equal-dose pulse comparison:
both `(G_max = 12 / 5, t_in = 30)` and `(G_max = 6 / 5, t_in = 60)` satisfy the non-overlapping
shot condition `0 < t_in ≤ T_in / 2`, have identical average infusion rate `2 / 5` (`0.4`
mg/(dl min)), and deliver cumulative smooth 12-hour glucose doses converging to `288` mg/dl as
`k → +∞` for every lag `σ_G`. -/
theorem clinicalEqualDoseComparison_720 (sigmaG : ℝ) :
    ((0 : ℝ) < 30 ∧ (30 : ℝ) ≤ 180 / 2) ∧
    ((0 : ℝ) < 60 ∧ (60 : ℝ) ≤ 180 / 2) ∧
    avgInfusionRate (12 / 5) 30 180 = 2 / 5 ∧
    avgInfusionRate (6 / 5) 60 180 = 2 / 5 ∧
    Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..720,
      periodicGlucoseInfusion (12 / 5) k 30 180 sigmaG t) atTop (𝓝 288) ∧
    Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..720,
      periodicGlucoseInfusion (6 / 5) k 60 180 sigmaG t) atTop (𝓝 288) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [avgInfusionRate_def]; norm_num
  · rw [avgInfusionRate_def]; norm_num
  · have h := tendsto_totalDose_periodicGlucoseInfusion (12 / 5)
      (tin := 30) (Tin := 180) (by norm_num) (by norm_num) (by norm_num) sigmaG 0 4
    rw [avgInfusionRate_def] at h; norm_num at h; exact h
  · have h := tendsto_totalDose_periodicGlucoseInfusion (6 / 5)
      (tin := 60) (Tin := 180) (by norm_num) (by norm_num) (by norm_num) sigmaG 0 4
    rw [avgInfusionRate_def] at h; norm_num at h; exact h

/-- Rational `(p : q)` period-locking relation `p * T_in = q * T_0` between positive integers
`p, q : ℕ`, infusion period `T_in`, and unforced natural oscillation period `T_0`. -/
def IsRationalResonance (p q : ℕ) (Tin T0 : ℝ) : Prop :=
  0 < p ∧ 0 < q ∧ (p : ℝ) * Tin = (q : ℝ) * T0

@[simp]
theorem isRationalResonance_iff (p q : ℕ) (Tin T0 : ℝ) :
    IsRationalResonance p q Tin T0 ↔ 0 < p ∧ 0 < q ∧ (p : ℝ) * Tin = (q : ℝ) * T0 := by rfl

/-- At a `(p : q)` rational resonance `p * T_in = q * T_0` with `0 < T_in`, `p * T_in` is a
strictly positive common period of both any `T_0`-periodic natural rhythm `f` and
`periodicGlucoseInfusion Gmax k tin Tin sigmaG`. -/
theorem periodic_of_isRationalResonance {f : ℝ → ℝ} {p q : ℕ} {Tin T0 : ℝ}
    (hf : Function.Periodic f T0) (hTin : 0 < Tin) (hres : IsRationalResonance p q Tin T0)
    (Gmax k tin sigmaG : ℝ) :
    0 < (p : ℝ) * Tin ∧
      Function.Periodic f ((p : ℝ) * Tin) ∧
      Function.Periodic (periodicGlucoseInfusion Gmax k tin Tin sigmaG) ((p : ℝ) * Tin) := by
  obtain ⟨hp, _hq, heq⟩ := hres
  refine ⟨mul_pos (Nat.cast_pos.mpr hp) hTin, heq ▸ hf.nat_mul q,
    (periodic_periodicGlucoseInfusion Gmax k tin hTin.ne' sigmaG).nat_mul p⟩

/-! ### 4. Timing-Shift (`σ_G`) Invariance of Solutions, Ranges, and Extrema -/

/-- Exact time-translation identity shifting lag `σ₁` to lag `σ₂` in `periodicGlucoseInfusion`. -/
theorem periodicGlucoseInfusion_add_sub (Gmax k tin Tin sigma1 sigma2 t : ℝ) :
    periodicGlucoseInfusion Gmax k tin Tin sigma1 (t + sigma1 - sigma2) =
      periodicGlucoseInfusion Gmax k tin Tin sigma2 t := by
  rw [periodicGlucoseInfusion_apply, periodicGlucoseInfusion_apply]; congr 2; ring

private lemma isGlucoseInsulinSol_shift {f1 f2 f3 f4 f5 : ℝ → ℝ}
    {d tauI tauG : ℝ} {Gin Iin G I : ℝ → ℝ} (c : ℝ)
    (h : IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG Gin Iin G I) :
    IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
      (fun t ↦ Gin (t + c)) (fun t ↦ Iin (t + c))
      (fun t ↦ G (t + c)) (fun t ↦ I (t + c)) := by
  rw [isGlucoseInsulinSol_iff] at h ⊢
  intro t
  obtain ⟨hG, hI⟩ := h (t + c)
  have ht : HasDerivAt (fun s : ℝ ↦ s + c) 1 t := by simpa using (hasDerivAt_id t).add_const c
  have hdG : (t + c) - tauG = (t - tauG) + c := by ring
  have hdI : (t + c) - tauI = (t - tauI) + c := by ring
  rw [hdG] at hG; rw [hdI] at hI
  have hGc := hG.comp t ht; have hIc := hI.comp t ht
  rw [mul_one] at hGc hIc
  exact ⟨hGc, hIc⟩

/-- General time-translation equivalence for `IsGlucoseInsulinSol`. -/
theorem isGlucoseInsulinSol_shift_iff (f1 f2 f3 f4 f5 : ℝ → ℝ)
    (d tauI tauG : ℝ) (Gin Iin G I : ℝ → ℝ) (c : ℝ) :
    IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
      (fun t ↦ Gin (t + c)) (fun t ↦ Iin (t + c))
      (fun t ↦ G (t + c)) (fun t ↦ I (t + c)) ↔
      IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG Gin Iin G I :=
  ⟨fun h ↦ by simpa [add_neg_cancel_right] using isGlucoseInsulinSol_shift (-c) h,
    isGlucoseInsulinSol_shift c⟩

/-- Shifting the glucose infusion lag from `σ₁` to `σ₂` under constant exogenous insulin infusion
`Iin0` acts by translating trajectories `(G(t), I(t)) ↦ (G(t + σ₁ - σ₂), I(t + σ₁ - σ₂))`. -/
theorem isGlucoseInsulinSol_periodicGlucoseInfusion_shift_iff
    (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG Gmax k tin Tin sigma1 sigma2 Iin0 : ℝ)
    (G I : ℝ → ℝ) :
    IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
      (periodicGlucoseInfusion Gmax k tin Tin sigma2) (fun _ ↦ Iin0)
      (fun t ↦ G (t + sigma1 - sigma2)) (fun t ↦ I (t + sigma1 - sigma2)) ↔
      IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
        (periodicGlucoseInfusion Gmax k tin Tin sigma1) (fun _ ↦ Iin0) G I := by
  have hfun : periodicGlucoseInfusion Gmax k tin Tin sigma2 =
      fun t ↦ periodicGlucoseInfusion Gmax k tin Tin sigma1 (t + (sigma1 - sigma2)) := by
    ext t; rw [← add_sub_assoc, periodicGlucoseInfusion_add_sub]
  have hG : (fun t ↦ G (t + sigma1 - sigma2)) = fun t ↦ G (t + (sigma1 - sigma2)) := by
    ext t; rw [add_sub_assoc]
  have hI : (fun t ↦ I (t + sigma1 - sigma2)) = fun t ↦ I (t + (sigma1 - sigma2)) := by
    ext t; rw [add_sub_assoc]
  rw [hfun, hG, hI]
  exact isGlucoseInsulinSol_shift_iff f1 f2 f3 f4 f5 d tauI tauG
    (periodicGlucoseInfusion Gmax k tin Tin sigma1) (fun _ ↦ Iin0) G I (sigma1 - sigma2)

/-- Time translation preserves `T`-periodicity and `Set.range` of both glucose and insulin
trajectories `(G, I)`. -/
theorem timingShift_preserves_periodic_and_ranges (G I : ℝ → ℝ) (sigma1 sigma2 T : ℝ) :
    (Function.Periodic (fun t ↦ G (t + sigma1 - sigma2)) T ↔ Function.Periodic G T) ∧
    (Function.Periodic (fun t ↦ I (t + sigma1 - sigma2)) T ↔ Function.Periodic I T) ∧
    Set.range (fun t ↦ G (t + sigma1 - sigma2)) = Set.range G ∧
    Set.range (fun t ↦ I (t + sigma1 - sigma2)) = Set.range I := by
  have hcancel : ∀ t : ℝ, t - sigma1 + sigma2 + sigma1 - sigma2 = t := fun t ↦ by ring
  have hcancelT : ∀ t : ℝ, t - sigma1 + sigma2 + T + sigma1 - sigma2 = t + T := fun t ↦ by ring
  have hcommT : ∀ t : ℝ, t + T + sigma1 - sigma2 = t + sigma1 - sigma2 + T := fun t ↦ by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
    · have ht := h (t - sigma1 + sigma2); dsimp only at ht; rwa [hcancelT t, hcancel t] at ht
    · dsimp only; rw [hcommT t]; exact h (t + sigma1 - sigma2)
  · refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
    · have ht := h (t - sigma1 + sigma2); dsimp only at ht; rwa [hcancelT t, hcancel t] at ht
    · dsimp only; rw [hcommT t]; exact h (t + sigma1 - sigma2)
  · ext y
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + sigma1 - sigma2, ht⟩,
      fun ⟨t, ht⟩ ↦ ⟨t - sigma1 + sigma2, by dsimp only; rwa [hcancel t]⟩⟩
  · ext y
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + sigma1 - sigma2, ht⟩,
      fun ⟨t, ht⟩ ↦ ⟨t - sigma1 + sigma2, by dsimp only; rwa [hcancel t]⟩⟩

/-- Time translation preserves `sInf` and `sSup` of `Set.range G` and `Set.range I`. -/
theorem timingShift_preserves_extrema (G I : ℝ → ℝ) (sigma1 sigma2 : ℝ) :
    sInf (Set.range (fun t ↦ G (t + sigma1 - sigma2))) = sInf (Set.range G) ∧
    sSup (Set.range (fun t ↦ G (t + sigma1 - sigma2))) = sSup (Set.range G) ∧
    sInf (Set.range (fun t ↦ I (t + sigma1 - sigma2))) = sInf (Set.range I) ∧
    sSup (Set.range (fun t ↦ I (t + sigma1 - sigma2))) = sSup (Set.range I) := by
  obtain ⟨_, _, hrG, hrI⟩ := timingShift_preserves_periodic_and_ranges G I sigma1 sigma2 0
  exact ⟨by rw [hrG], by rw [hrG], by rw [hrI], by rw [hrI]⟩

/-- Every continuous `T`-periodic function (`0 < T`) has nonempty, bounded-below, and
bounded-above range equal to `f '' Icc 0 T`. -/
theorem range_eq_image_Icc_and_bdd_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hf : Function.Periodic f T) (hcont : Continuous f) :
    Set.range f = f '' Icc 0 T ∧
      (Set.range f).Nonempty ∧ BddBelow (Set.range f) ∧ BddAbove (Set.range f) := by
  have himg : Set.range f = f '' Icc 0 T := by
    ext y; constructor
    · rintro ⟨t, rfl⟩
      let k : ℤ := ⌊t / T⌋
      refine ⟨t - k * T, ⟨?_, ?_⟩, ?_⟩
      · have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
      · have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
      · have hz : f (t - k • T) = f t := hf.sub_zsmul_eq k
        simpa [zsmul_eq_mul] using hz
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hcomp : IsCompact (Set.range f) := himg ▸ isCompact_Icc.image hcont
  exact ⟨himg, range_nonempty f, hcomp.bddBelow, hcomp.bddAbove⟩

/-! ### 5. Appended Autonomous Oscillator ODE, Source Counterexamples, and Repaired Embedding -/

/-- Solution predicate for the printed appended two-dimensional oscillator ODE
`x' = x - ω y - x(x^2 + y^2)`, `y' = -ω x + y - y(x^2 + y^2)`. -/
def IsPrintedAppendedOscillatorSol (ω : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x (x t - ω * y t - x t * (x t ^ 2 + y t ^ 2)) t ∧
    HasDerivAt y (-ω * x t + y t - y t * (x t ^ 2 + y t ^ 2)) t

@[simp]
theorem isPrintedAppendedOscillatorSol_iff (ω : ℝ) (x y : ℝ → ℝ) :
    IsPrintedAppendedOscillatorSol ω x y ↔
      ∀ t : ℝ,
        HasDerivAt x (x t - ω * y t - x t * (x t ^ 2 + y t ^ 2)) t ∧
        HasDerivAt y (-ω * x t + y t - y t * (x t ^ 2 + y t ^ 2)) t := by rfl

/-- Solution predicate for the sign-repaired appended Stuart-Landau oscillator ODE
`x' = x - ω y - x(x^2 + y^2)`, `y' = ω x + y - y(x^2 + y^2)`. -/
def IsRepairedAppendedOscillatorSol (ω : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x (x t - ω * y t - x t * (x t ^ 2 + y t ^ 2)) t ∧
    HasDerivAt y (ω * x t + y t - y t * (x t ^ 2 + y t ^ 2)) t

@[simp]
theorem isRepairedAppendedOscillatorSol_iff (ω : ℝ) (x y : ℝ → ℝ) :
    IsRepairedAppendedOscillatorSol ω x y ↔
      ∀ t : ℝ,
        HasDerivAt x (x t - ω * y t - x t * (x t ^ 2 + y t ^ 2)) t ∧
        HasDerivAt y (ω * x t + y t - y t * (x t ^ 2 + y t ^ 2)) t := by rfl

/-- Set-restricted solution predicate for the repaired Stuart-Landau oscillator ODE. -/
def IsRepairedAppendedOscillatorSolOn (ω : ℝ) (x y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt x (x t - ω * y t - x t * (x t ^ 2 + y t ^ 2)) t ∧
    HasDerivAt y (ω * x t + y t - y t * (x t ^ 2 + y t ^ 2)) t

@[simp]
theorem isRepairedAppendedOscillatorSolOn_iff (ω : ℝ) (x y : ℝ → ℝ) (s : Set ℝ) :
    IsRepairedAppendedOscillatorSolOn ω x y s ↔
      ∀ t ∈ s,
        HasDerivAt x (x t - ω * y t - x t * (x t ^ 2 + y t ^ 2)) t ∧
        HasDerivAt y (ω * x t + y t - y t * (x t ^ 2 + y t ^ 2)) t := by rfl

/-- Printed autonomous infusion readout
`G_max * h(y(t - σ_G)) * h(y(t - σ_G - t_in * ω - π))`. -/
noncomputable def printedAutonomousInfusion (Gmax k tin ω sigmaG : ℝ)
    (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Gmax * smoothStep k (y (t - sigmaG)) * smoothStep k (y (t - sigmaG - tin * ω - Real.pi))

theorem printedAutonomousInfusion_def (Gmax k tin ω sigmaG : ℝ) (y : ℝ → ℝ) :
    printedAutonomousInfusion Gmax k tin ω sigmaG y = fun t ↦
      Gmax * smoothStep k (y (t - sigmaG)) *
        smoothStep k (y (t - sigmaG - tin * ω - Real.pi)) := by rfl

theorem printedAutonomousInfusion_apply (Gmax k tin ω sigmaG : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    printedAutonomousInfusion Gmax k tin ω sigmaG y t =
      Gmax * smoothStep k (y (t - sigmaG)) *
        smoothStep k (y (t - sigmaG - tin * ω - Real.pi)) := by rfl

/-- Repaired autonomous infusion readout
`G_max * h(y(t - σ_G)) * h(y(t - σ_G - t_in - π / ω))`. -/
noncomputable def repairedAutonomousInfusion (Gmax k tin ω sigmaG : ℝ)
    (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Gmax * smoothStep k (y (t - sigmaG)) * smoothStep k (y (t - sigmaG - tin - Real.pi / ω))

theorem repairedAutonomousInfusion_def (Gmax k tin ω sigmaG : ℝ) (y : ℝ → ℝ) :
    repairedAutonomousInfusion Gmax k tin ω sigmaG y = fun t ↦
      Gmax * smoothStep k (y (t - sigmaG)) *
        smoothStep k (y (t - sigmaG - tin - Real.pi / ω)) := by rfl

theorem repairedAutonomousInfusion_apply (Gmax k tin ω sigmaG : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    repairedAutonomousInfusion Gmax k tin ω sigmaG y t =
      Gmax * smoothStep k (y (t - sigmaG)) *
        smoothStep k (y (t - sigmaG - tin - Real.pi / ω)) := by rfl

/-- Counterexample to the printed appended oscillator ODE: for every `ω ≠ 0`,
`(cos(ω t), sin(ω t))` does not satisfy `IsPrintedAppendedOscillatorSol ω`. -/
theorem not_isPrintedAppendedOscillatorSol_cos_sin {ω : ℝ} (hω : ω ≠ 0) :
    ¬ IsPrintedAppendedOscillatorSol ω
      (fun t ↦ Real.cos (ω * t)) (fun t ↦ Real.sin (ω * t)) := by
  intro hsol
  have hy0 := (hsol 0).2
  have htrue : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) ω 0 := by
    simpa [mul_zero, Real.cos_zero] using ((hasDerivAt_id (0 : ℝ)).const_mul ω).sin
  have heq := htrue.unique hy0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero] at heq
  exact hω (by linarith)

/-- Concrete Figure 1(d) specialization (`T_in = 60`, `ω = 2π / 60`): `(cos(ω t), sin(ω t))`
does not satisfy `IsPrintedAppendedOscillatorSol (2 * Real.pi / 60)`. -/
theorem not_isPrintedAppendedOscillatorSol_fig1d :
    ¬ IsPrintedAppendedOscillatorSol (2 * Real.pi / 60)
      (fun t ↦ Real.cos ((2 * Real.pi / 60) * t))
      (fun t ↦ Real.sin ((2 * Real.pi / 60) * t)) :=
  not_isPrintedAppendedOscillatorSol_cos_sin (by positivity)

/-- Counterexample to the printed autonomous phase shift: at Figure 1(d) parameters (`T_in = 60`,
`t_in = 30`, `σ_G = 0`, `G_max = 27 / 20`, `k = 100`, `ω = 2π / 60`) and `t = π`,
`printedAutonomousInfusion` along `y(τ) = sin(ω τ)` strictly disagrees with
`periodicGlucoseInfusion`. -/
theorem printedAutonomousInfusion_ne_periodicGlucoseInfusion_fig1d :
    printedAutonomousInfusion (27 / 20) 100 30 (2 * Real.pi / 60) 0
      (fun tau ↦ Real.sin ((2 * Real.pi / 60) * tau)) Real.pi ≠
    periodicGlucoseInfusion (27 / 20) 100 30 60 0 Real.pi := by
  rw [printedAutonomousInfusion_apply, periodicGlucoseInfusion_apply, shotProfile_apply]
  have harg1 : (2 * Real.pi / 60) * (Real.pi - 0) = 2 * Real.pi * (Real.pi - 0) / 60 := by ring
  have harg_p : (2 * Real.pi / 60) * (Real.pi - 0 - 30 * (2 * Real.pi / 60) - Real.pi) =
      -(Real.pi ^ 2 / 30) := by ring
  have harg_true : 2 * Real.pi * (Real.pi - 0 - 30) / 60 - Real.pi =
      Real.pi ^ 2 / 30 - 2 * Real.pi := by ring
  rw [harg1, harg_p, harg_true, Real.sin_neg, Real.sin_sub_two_pi]
  have hsin_pos : 0 < Real.sin (Real.pi ^ 2 / 30) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, Real.pi_lt_four])
  have hstep_lt : smoothStep 100 (-Real.sin (Real.pi ^ 2 / 30)) <
      smoothStep 100 (Real.sin (Real.pi ^ 2 / 30)) :=
    strictMono_smoothStep (by norm_num) (by linarith)
  have hfac_pos : 0 < (27 / 20 : ℝ) *
      smoothStep 100 (Real.sin (2 * Real.pi * (Real.pi - 0) / 60)) :=
    mul_pos (by norm_num) (smoothStep_pos _ _)
  have hlt : (27 / 20 : ℝ) * smoothStep 100 (Real.sin (2 * Real.pi * (Real.pi - 0) / 60)) *
      smoothStep 100 (-Real.sin (Real.pi ^ 2 / 30)) <
      (27 / 20 : ℝ) * (smoothStep 100 (Real.sin (2 * Real.pi * (Real.pi - 0) / 60)) *
      smoothStep 100 (Real.sin (Real.pi ^ 2 / 30))) := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_left hstep_lt hfac_pos
  exact hlt.ne

/-- Every phase-shifted unit-circle harmonic pair `(cos(ω t + φ₀), sin(ω t + φ₀))` solves the
repaired appended oscillator ODE on all of `ℝ`. -/
theorem isRepairedAppendedOscillatorSol_cos_sin (ω phi0 : ℝ) :
    IsRepairedAppendedOscillatorSol ω
      (fun t ↦ Real.cos (ω * t + phi0)) (fun t ↦ Real.sin (ω * t + phi0)) := by
  rw [isRepairedAppendedOscillatorSol_iff]
  intro t
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s + phi0) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const phi0
  have hsq := Real.cos_sq_add_sin_sq (ω * t + phi0)
  exact ⟨by convert hlin.cos using 1; rw [hsq]; ring, by convert hlin.sin using 1; rw [hsq]; ring⟩

/-- The origin `(0, 0)` is an equilibrium solution of `IsRepairedAppendedOscillatorSol ω`, showing
that `x₀^2 + y₀^2 ≠ 0` is sharp for convergence to the unit circle. -/
theorem isRepairedAppendedOscillatorSol_zero (ω : ℝ) :
    IsRepairedAppendedOscillatorSol ω (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isRepairedAppendedOscillatorSol_iff]
  exact fun t ↦ by simpa using And.intro (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ))

/-- Radial denominator `D(t) = (x₀^2 + y₀^2) + (1 - (x₀^2 + y₀^2)) * exp(-2 t)` governing the
closed-form polar flow of the repaired Stuart-Landau oscillator. -/
noncomputable def oscillatorDenom (x0 y0 t : ℝ) : ℝ :=
  (x0 ^ 2 + y0 ^ 2) + (1 - (x0 ^ 2 + y0 ^ 2)) * Real.exp (-2 * t)

/-- Radial scaling factor `s(t) = 1 / √D(t)` normalizing `(x₀, y₀)` along the Stuart-Landau flow. -/
noncomputable def oscillatorRadialScale (x0 y0 t : ℝ) : ℝ :=
  1 / Real.sqrt (oscillatorDenom x0 y0 t)

/-- Closed-form first coordinate `x(t)` of the repaired Stuart-Landau trajectory starting at
`(x₀, y₀)`. -/
noncomputable def oscillatorTrajX (ω x0 y0 t : ℝ) : ℝ :=
  oscillatorRadialScale x0 y0 t * (x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t))

/-- Closed-form second coordinate `y(t)` of the repaired Stuart-Landau trajectory starting at
`(x₀, y₀)`. -/
noncomputable def oscillatorTrajY (ω x0 y0 t : ℝ) : ℝ :=
  oscillatorRadialScale x0 y0 t * (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t))

theorem oscillatorDenom_def (x0 y0 t : ℝ) : oscillatorDenom x0 y0 t =
    (x0 ^ 2 + y0 ^ 2) + (1 - (x0 ^ 2 + y0 ^ 2)) * Real.exp (-2 * t) := by rfl

theorem oscillatorRadialScale_def (x0 y0 t : ℝ) :
    oscillatorRadialScale x0 y0 t = 1 / Real.sqrt (oscillatorDenom x0 y0 t) := by rfl

theorem oscillatorTrajX_def (ω x0 y0 t : ℝ) : oscillatorTrajX ω x0 y0 t =
    oscillatorRadialScale x0 y0 t * (x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t)) := by rfl

theorem oscillatorTrajY_def (ω x0 y0 t : ℝ) : oscillatorTrajY ω x0 y0 t =
    oscillatorRadialScale x0 y0 t * (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t)) := by rfl

/-- Strict positivity `0 < oscillatorDenom x0 y0 t` on `[0, ∞)` for every initial state `(x₀, y₀)`
with `0 ≤ x₀^2 + y₀^2` (hence for all `(x₀, y₀) : ℝ × ℝ`). -/
theorem oscillatorDenom_pos_of_nonneg (x0 y0 : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < oscillatorDenom x0 y0 t := by
  rw [oscillatorDenom_def]
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr_nonneg : 0 ≤ x0 ^ 2 + y0 ^ 2 := by positivity
  have hrew : (x0 ^ 2 + y0 ^ 2) + (1 - (x0 ^ 2 + y0 ^ 2)) * Real.exp (-2 * t) =
      (x0 ^ 2 + y0 ^ 2) * (1 - Real.exp (-2 * t)) + Real.exp (-2 * t) := by ring
  rw [hrew]; nlinarith

@[simp] theorem oscillatorDenom_zero (x0 y0 : ℝ) : oscillatorDenom x0 y0 0 = 1 := by
  rw [oscillatorDenom_def, mul_zero, Real.exp_zero]; ring

@[simp] theorem oscillatorRadialScale_zero (x0 y0 : ℝ) : oscillatorRadialScale x0 y0 0 = 1 := by
  rw [oscillatorRadialScale_def, oscillatorDenom_zero, Real.sqrt_one, div_one]

@[simp] theorem oscillatorTrajX_zero (ω x0 y0 : ℝ) : oscillatorTrajX ω x0 y0 0 = x0 := by
  rw [oscillatorTrajX_def, oscillatorRadialScale_zero, mul_zero, Real.cos_zero, Real.sin_zero]; ring

@[simp] theorem oscillatorTrajY_zero (ω x0 y0 : ℝ) : oscillatorTrajY ω x0 y0 0 = y0 := by
  rw [oscillatorTrajY_def, oscillatorRadialScale_zero, mul_zero, Real.sin_zero, Real.cos_zero]; ring

/-- Exact squared-radius formula `x(t)^2 + y(t)^2 = (x₀^2 + y₀^2) / oscillatorDenom x0 y0 t`
whenever `0 < oscillatorDenom x0 y0 t`. -/
theorem oscillatorTraj_sq_add_sq (ω x0 y0 : ℝ) {t : ℝ} (hD : 0 < oscillatorDenom x0 y0 t) :
    oscillatorTrajX ω x0 y0 t ^ 2 + oscillatorTrajY ω x0 y0 t ^ 2 =
      (x0 ^ 2 + y0 ^ 2) / oscillatorDenom x0 y0 t := by
  rw [oscillatorTrajX_def, oscillatorTrajY_def, oscillatorRadialScale_def]
  have hrot : (x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t)) ^ 2 +
      (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t)) ^ 2 =
      (x0 ^ 2 + y0 ^ 2) * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by ring
  calc
    (1 / Real.sqrt (oscillatorDenom x0 y0 t) * (x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t))) ^ 2
      + (1 / Real.sqrt (oscillatorDenom x0 y0 t) *
          (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t))) ^ 2
      = (1 / Real.sqrt (oscillatorDenom x0 y0 t)) ^ 2 *
          ((x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t)) ^ 2 +
            (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t)) ^ 2) := by ring
    _ = (1 / Real.sqrt (oscillatorDenom x0 y0 t) ^ 2) * (x0 ^ 2 + y0 ^ 2) := by
          rw [hrot, Real.cos_sq_add_sin_sq, mul_one, div_pow, one_pow]
    _ = (x0 ^ 2 + y0 ^ 2) / oscillatorDenom x0 y0 t := by rw [Real.sq_sqrt hD.le]; ring

private lemma hasDerivAt_oscillatorRadialScale (x0 y0 : ℝ) {t : ℝ}
    (hD : 0 < oscillatorDenom x0 y0 t) :
    HasDerivAt (oscillatorRadialScale x0 y0)
      (oscillatorRadialScale x0 y0 t *
        (1 - (x0 ^ 2 + y0 ^ 2) / oscillatorDenom x0 y0 t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hDen : HasDerivAt (oscillatorDenom x0 y0)
      (2 * ((x0 ^ 2 + y0 ^ 2) - oscillatorDenom x0 y0 t)) t := by
    have h1 : HasDerivAt (oscillatorDenom x0 y0)
        ((1 - (x0 ^ 2 + y0 ^ 2)) * (-2 * Real.exp (-2 * t))) t :=
      (hexp.const_mul (1 - (x0 ^ 2 + y0 ^ 2))).const_add (x0 ^ 2 + y0 ^ 2)
    convert h1 using 1; rw [oscillatorDenom_def]; ring
  have hsqrt := hDen.sqrt hD.ne'
  have hsqrt_pos : 0 < Real.sqrt (oscillatorDenom x0 y0 t) := Real.sqrt_pos.mpr hD
  have hinv := hsqrt.inv hsqrt_pos.ne'
  have hfun : oscillatorRadialScale x0 y0 = fun s ↦ (Real.sqrt (oscillatorDenom x0 y0 s))⁻¹ := by
    ext s; rw [oscillatorRadialScale_def, one_div]
  rw [hfun]; convert hinv using 1; dsimp only
  rw [Real.sq_sqrt hD.le]; field_simp [hsqrt_pos.ne', hD.ne']; ring

/-- Global orbital asymptotic stability of the unit circle on `[0, ∞)` for the repaired
Stuart-Landau oscillator: for any `(x₀, y₀)` with `x₀^2 + y₀^2 ≠ 0` and any `ω : ℝ`,
`(oscillatorTrajX ω x0 y0, oscillatorTrajY ω x0 y0)` solves the repaired ODE on `[0, ∞)`, starts
at `(x₀, y₀)`, converges radially to `x(t)^2 + y(t)^2 → 1`, and converges asymptotically to the
phase-locked unit-circle harmonic orbit as `t → +∞`. -/
theorem global_orbital_stability_repairedOscillator (ω : ℝ) {x0 y0 : ℝ}
    (hxy : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    IsRepairedAppendedOscillatorSolOn ω
      (oscillatorTrajX ω x0 y0) (oscillatorTrajY ω x0 y0) (Ici 0) ∧
    (oscillatorTrajX ω x0 y0 0 = x0 ∧ oscillatorTrajY ω x0 y0 0 = y0) ∧
    Tendsto
      (fun t : ℝ ↦ oscillatorTrajX ω x0 y0 t ^ 2 + oscillatorTrajY ω x0 y0 t ^ 2)
      atTop (𝓝 1) ∧
    Tendsto
      (fun t : ℝ ↦
        (oscillatorTrajX ω x0 y0 t -
          (x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t)) / Real.sqrt (x0 ^ 2 + y0 ^ 2)) ^ 2 +
        (oscillatorTrajY ω x0 y0 t -
          (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t)) / Real.sqrt (x0 ^ 2 + y0 ^ 2)) ^ 2)
      atTop (𝓝 0) := by
  have hR_pos : 0 < x0 ^ 2 + y0 ^ 2 := lt_of_le_of_ne (by positivity) hxy.symm
  have hDen_lim : Tendsto (oscillatorDenom x0 y0) atTop (𝓝 (x0 ^ 2 + y0 ^ 2)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h1 := (tendsto_const_nhds (x := x0 ^ 2 + y0 ^ 2)).add
      (hexp.const_mul (1 - (x0 ^ 2 + y0 ^ 2)))
    rw [mul_zero, add_zero] at h1; exact h1
  refine ⟨?_, ⟨oscillatorTrajX_zero ω x0 y0, oscillatorTrajY_zero ω x0 y0⟩, ?_, ?_⟩
  · rw [isRepairedAppendedOscillatorSolOn_iff]
    intro t ht
    have hD : 0 < oscillatorDenom x0 y0 t := oscillatorDenom_pos_of_nonneg x0 y0 ht
    have hs := hasDerivAt_oscillatorRadialScale x0 y0 hD
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hu : HasDerivAt (fun s : ℝ ↦ x0 * Real.cos (ω * s) - y0 * Real.sin (ω * s))
        (-ω * (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t))) t := by
      convert (hlin.cos.const_mul x0).sub (hlin.sin.const_mul y0) using 1; ring
    have hv : HasDerivAt (fun s : ℝ ↦ x0 * Real.sin (ω * s) + y0 * Real.cos (ω * s))
        (ω * (x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t))) t := by
      convert (hlin.sin.const_mul x0).add (hlin.cos.const_mul y0) using 1; ring
    have hsq := oscillatorTraj_sq_add_sq ω x0 y0 hD
    constructor
    · have hmulX : HasDerivAt (oscillatorTrajX ω x0 y0) _ t := hs.mul hu
      convert hmulX using 1; rw [hsq, oscillatorTrajX_def, oscillatorTrajY_def]; ring
    · have hmulY : HasDerivAt (oscillatorTrajY ω x0 y0) _ t := hs.mul hv
      convert hmulY using 1; rw [hsq, oscillatorTrajX_def, oscillatorTrajY_def]; ring
  · have hcongr : (fun t : ℝ ↦
        oscillatorTrajX ω x0 y0 t ^ 2 + oscillatorTrajY ω x0 y0 t ^ 2) =ᶠ[atTop]
        fun t : ℝ ↦ (x0 ^ 2 + y0 ^ 2) / oscillatorDenom x0 y0 t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact oscillatorTraj_sq_add_sq ω x0 y0 (oscillatorDenom_pos_of_nonneg x0 y0 ht)
    rw [tendsto_congr' hcongr, ← div_self hxy]
    exact tendsto_const_nhds.div hDen_lim hxy
  · have hsqrt_ne : Real.sqrt (x0 ^ 2 + y0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
    have hs_lim : Tendsto (oscillatorRadialScale x0 y0) atTop
        (𝓝 (1 / Real.sqrt (x0 ^ 2 + y0 ^ 2))) :=
      tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hDen_lim) hsqrt_ne
    have hdiff : Tendsto (fun t : ℝ ↦ (oscillatorRadialScale x0 y0 t -
        1 / Real.sqrt (x0 ^ 2 + y0 ^ 2)) ^ 2 * (x0 ^ 2 + y0 ^ 2)) atTop (𝓝 0) := by
      have h0 := ((hs_lim.sub_const (1 / Real.sqrt (x0 ^ 2 + y0 ^ 2))).pow 2).mul_const
        (x0 ^ 2 + y0 ^ 2)
      simpa using h0
    refine hdiff.congr fun t ↦ ?_
    rw [oscillatorTrajX_def, oscillatorTrajY_def]
    calc
      (oscillatorRadialScale x0 y0 t - 1 / Real.sqrt (x0 ^ 2 + y0 ^ 2)) ^ 2 * (x0 ^ 2 + y0 ^ 2)
        = (oscillatorRadialScale x0 y0 t - 1 / Real.sqrt (x0 ^ 2 + y0 ^ 2)) ^ 2 *
            ((x0 ^ 2 + y0 ^ 2) * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2)) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = (oscillatorRadialScale x0 y0 t * (x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t)) -
            (x0 * Real.cos (ω * t) - y0 * Real.sin (ω * t)) / Real.sqrt (x0 ^ 2 + y0 ^ 2)) ^ 2 +
          (oscillatorRadialScale x0 y0 t * (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t)) -
            (x0 * Real.sin (ω * t) + y0 * Real.cos (ω * t)) / Real.sqrt (x0 ^ 2 + y0 ^ 2)) ^ 2 := by
            ring

/-- Exact pointwise identity between `repairedAutonomousInfusion` along `y(τ) = sin((2π / T_in) τ)`
and `periodicGlucoseInfusion` for every `T_in ≠ 0` and all `t : ℝ`. -/
theorem repairedAutonomousInfusion_eq_periodicGlucoseInfusion
    (Gmax k tin : ℝ) {Tin : ℝ} (hTin : Tin ≠ 0) (sigmaG t : ℝ) :
    repairedAutonomousInfusion Gmax k tin (2 * Real.pi / Tin) sigmaG
      (fun tau ↦ Real.sin ((2 * Real.pi / Tin) * tau)) t =
    periodicGlucoseInfusion Gmax k tin Tin sigmaG t := by
  rw [repairedAutonomousInfusion_apply, periodicGlucoseInfusion_apply, shotProfile_apply, mul_assoc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (2 * Real.pi / Tin) * (t - sigmaG) = 2 * Real.pi * (t - sigmaG) / Tin := by ring
  have h2 : (2 * Real.pi / Tin) * (t - sigmaG - tin - Real.pi / (2 * Real.pi / Tin)) =
      2 * Real.pi * (t - sigmaG - tin) / Tin - Real.pi := by field_simp [hTin, hpi]
  rw [h1, h2]

/-- Direct equivalence of `IsGlucoseInsulinSol` under `periodicGlucoseInfusion` and under
`repairedAutonomousInfusion` evaluated along the harmonic limit cycle `y(τ) = sin((2π / T_in) τ)`
for `T_in ≠ 0`. -/
theorem isGlucoseInsulinSol_repairedAutonomousInfusion_iff
    (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG Gmax k tin : ℝ) {Tin : ℝ} (hTin : Tin ≠ 0)
    (sigmaG : ℝ) (Iin G I : ℝ → ℝ) :
    IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
      (periodicGlucoseInfusion Gmax k tin Tin sigmaG) Iin G I ↔
    IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
      (repairedAutonomousInfusion Gmax k tin (2 * Real.pi / Tin) sigmaG
        (fun tau ↦ Real.sin ((2 * Real.pi / Tin) * tau))) Iin G I := by
  rw [funext (repairedAutonomousInfusion_eq_periodicGlucoseInfusion Gmax k tin hTin sigmaG)]

/-- Coupled four-variable autonomous system predicate combining the repaired Stuart-Landau
oscillator `(x, y)` and the two-delay glucose-insulin DDE `(G, I)` driven by
`repairedAutonomousInfusion` through `y`. -/
def IsCoupledAutonomousInfusionSol (f1 f2 f3 f4 f5 : ℝ → ℝ)
    (d tauI tauG Gmax k tin ω sigmaG : ℝ) (Iin G I x y : ℝ → ℝ) : Prop :=
  IsRepairedAppendedOscillatorSol ω x y ∧
    IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
      (repairedAutonomousInfusion Gmax k tin ω sigmaG y) Iin G I

@[simp]
theorem isCoupledAutonomousInfusionSol_iff (f1 f2 f3 f4 f5 : ℝ → ℝ)
    (d tauI tauG Gmax k tin ω sigmaG : ℝ) (Iin G I x y : ℝ → ℝ) :
    IsCoupledAutonomousInfusionSol f1 f2 f3 f4 f5 d tauI tauG Gmax k tin ω sigmaG Iin G I x y ↔
      IsRepairedAppendedOscillatorSol ω x y ∧
        IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
          (repairedAutonomousInfusion Gmax k tin ω sigmaG y) Iin G I := by rfl

/-- Exact autonomous embedding equivalence: for `Tin ≠ 0` and `ω = 2π / Tin`, `(G, I)` solves the
non-autonomous two-delay DDE driven by `periodicGlucoseInfusion` if and only if
`(G, I, cos(ω ·), sin(ω ·))` solves `IsCoupledAutonomousInfusionSol`, with `Tin`-periodic
oscillator components `(cos(ω ·), sin(ω ·))`. -/
theorem isGlucoseInsulinSol_periodic_iff_coupledAutonomous
    (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG Gmax k tin : ℝ) {Tin : ℝ} (hTin : Tin ≠ 0)
    (sigmaG : ℝ) (Iin G I : ℝ → ℝ) :
    (IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
        (periodicGlucoseInfusion Gmax k tin Tin sigmaG) Iin G I ↔
      IsCoupledAutonomousInfusionSol f1 f2 f3 f4 f5 d tauI tauG Gmax k tin
        (2 * Real.pi / Tin) sigmaG Iin G I
        (fun t ↦ Real.cos ((2 * Real.pi / Tin) * t))
        (fun t ↦ Real.sin ((2 * Real.pi / Tin) * t))) ∧
    Function.Periodic (fun t ↦ Real.cos ((2 * Real.pi / Tin) * t)) Tin ∧
    Function.Periodic (fun t ↦ Real.sin ((2 * Real.pi / Tin) * t)) Tin := by
  have hfun : repairedAutonomousInfusion Gmax k tin (2 * Real.pi / Tin) sigmaG
      (fun tau ↦ Real.sin ((2 * Real.pi / Tin) * tau)) =
      periodicGlucoseInfusion Gmax k tin Tin sigmaG :=
    funext (repairedAutonomousInfusion_eq_periodicGlucoseInfusion Gmax k tin hTin sigmaG)
  have hosc : IsRepairedAppendedOscillatorSol (2 * Real.pi / Tin)
      (fun t ↦ Real.cos ((2 * Real.pi / Tin) * t))
      (fun t ↦ Real.sin ((2 * Real.pi / Tin) * t)) := by
    simpa using isRepairedAppendedOscillatorSol_cos_sin (2 * Real.pi / Tin) 0
  have harg : ∀ t : ℝ, (2 * Real.pi / Tin) * (t + Tin) = (2 * Real.pi / Tin) * t + 2 * Real.pi :=
    fun t ↦ by field_simp [hTin]
  refine ⟨?_, fun t ↦ by dsimp only; rw [harg t, Real.cos_add_two_pi],
    fun t ↦ by dsimp only; rw [harg t, Real.sin_add_two_pi]⟩
  rw [isCoupledAutonomousInfusionSol_iff, hfun]
  exact ⟨fun h ↦ ⟨hosc, h⟩, fun h ↦ h.2⟩

end Papers.arxiv_2310_02697
