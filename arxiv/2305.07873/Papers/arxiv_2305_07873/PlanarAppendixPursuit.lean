module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07873.PlanarCurve
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix Parametrizations and Pursuit-Curve Comparisons

Formalization of the Section 6 (Appendix) alternative slope parametrizations (`p ≥ 1`) and the
Section 2 pursuit-evasion and Bouguer pursuit-curve comparisons from Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`).

## Main definitions

* `Papers.«arxiv-2305.07873».appendix1X`, `Papers.«arxiv-2305.07873».appendix1Y` — first Appendix
  parametrization `(x₁(p), y₁(p))` for `p ≥ 1`.
* `Papers.«arxiv-2305.07873».appendix2Z`, `Papers.«arxiv-2305.07873».appendix2X`,
  `Papers.«arxiv-2305.07873».appendix2Y` — second Appendix parametrization `(x₂(p), y₂(p))` via
  `z(p) = y/x` for `p ≥ 1`.
* `Papers.«arxiv-2305.07873».lineVerticalSeparation` — terminal separation `√(k^2 + 1) - k` for
  the straight-line-then-vertical pursuit trajectory `y = k x`.
* `Papers.«arxiv-2305.07873».bouguerPursuitY` — Bouguer's classical pursuit curve (1732).

## Main results

* `Papers.«arxiv-2305.07873».intervalIntegrable_appendix1`, `intervalIntegrable_appendix2` —
  interval integrability of both singular Appendix integrands on `[1, p]` for `p ≥ 1`.
* `Papers.«arxiv-2305.07873».appendix_initial`, `hasDerivAt_appendix1X`,
  `appendix1_printed_ode_false`, `hasDerivAt_appendix1Y`, `hasDerivAt_appendix2Z`,
  `hasDerivAt_appendix2X`, `hasDerivAt_appendix2Y` — genuine calculus verification of the
  Appendix ODEs, counterexample to the printed intermediate ODE, and initial values.
* `Papers.«arxiv-2305.07873».appendix1_eq_appendix2` — exact equality of both Appendix
  parametrizations for all `p ≥ 1`.
* `Papers.«arxiv-2305.07873».appendix1_satisfies_ODE`, `appendix2_satisfies_ODE` — both Appendix
  parametrizations satisfy `SatisfiesCartesianInterceptionODE` with slope `√(p^2 - 1)`.
* `Papers.«arxiv-2305.07873».appendix1_eq_planarParam` — equivalence of the Section 6
  parametrization `(appendix1X p, appendix1Y p)` (`p ≥ 1`) with `(planarParamX, planarParamY)` at
  slope `√(p^2 - 1)`.
* `Papers.«arxiv-2305.07873».lineVerticalSeparation_eq_and_tendsto` — algebraic formula and zero
  limit for `lineVerticalSeparation`.
* `Papers.«arxiv-2305.07873».pursuit_vertical_gap_monotone_and_pos`,
  `pursuit_vertical_gap_witness` — monotonicity and strict positivity of the projected vertical gap
  `t - y(t)` for any `C^1` unit-speed pursuit curve, with explicit witness.
* `Papers.«arxiv-2305.07873».pursuit_no_optimal_trajectory`,
  `pursuit_no_optimal_trajectory_asymptotic` — non-existence of an optimal pursuit trajectory in
  both finite-time (`x(T) = 1`) and infinite-horizon (`T = +∞`) regimes.
* `Papers.«arxiv-2305.07873».bouguerPursuit_initial`, `bouguerPursuit_ODE`,
  `bouguerPursuit_arcLength`, `bouguerPursuit_dist_and_tendsto` — initial conditions, pursuit ODE,
  arc-length equality, and terminal separation `1 / 2` for Bouguer's pursuit curve.

## Formalization notes

* At `untitled-2.tex:439` (Section 6, Appendix), the linear differential equation for `x(p)` is
  printed as `dx/dp + x/(2p) = p/(2√(p^2 - 1))`; differentiating `z = √(p^2 - 1) - x p` with
  `dz = p dx` yields `dx/dp + x/(2p) = 1/(2√(p^2 - 1))` (with `1` rather than `p` in the
  numerator), which is proved in `hasDerivAt_appendix1X` and integrates to the printed formula
  `appendix1X`. `Papers.«arxiv-2305.07873».appendix1_printed_ode_false` refutes the printed
  intermediate ODE both at `p = 2` along `appendix1X` and for any local solution.
-/

open scoped Real
open Filter MeasureTheory Set

public section

namespace Papers.arxiv_2305_07873

/-! ### Appendix: Alternative Parametrizations for `p ≥ 1` -/

/-- First alternative abscissa from Section 6 (Appendix), valid for `p ≥ 1`:
`x₁(p) = (1 / √p) ∫_1^p √t / (2 √(t^2 - 1)) dt`. -/
@[expose] noncomputable def appendix1X (p : ℝ) : ℝ :=
  (Real.sqrt p)⁻¹ * ∫ t in (1 : ℝ)..p, Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1))

/-- First alternative ordinate from Section 6 (Appendix):
`y₁(p) = x₁(p) √(p^2 - 1) - x₁(p)^2 p`. -/
@[expose] noncomputable def appendix1Y (p : ℝ) : ℝ :=
  appendix1X p * Real.sqrt (p ^ 2 - 1) - appendix1X p ^ 2 * p

/-- Auxiliary function `z(p) = y/x` in the second alternative parametrization of Section 6:
`z(p) = √p ∫_1^p dt / (2 t √t √(t^2 - 1))`. -/
@[expose] noncomputable def appendix2Z (p : ℝ) : ℝ :=
  Real.sqrt p * ∫ t in (1 : ℝ)..p, 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1))

/-- Second alternative abscissa from Section 6 (Appendix):
`x₂(p) = √(p^2 - 1) / p - z(p) / p`. -/
@[expose] noncomputable def appendix2X (p : ℝ) : ℝ :=
  Real.sqrt (p ^ 2 - 1) / p - appendix2Z p / p

/-- Second alternative ordinate from Section 6 (Appendix):
`y₂(p) = x₂(p) * z(p)`. -/
@[expose] noncomputable def appendix2Y (p : ℝ) : ℝ :=
  appendix2X p * appendix2Z p

lemma appendix1X_def (p : ℝ) :
    appendix1X p =
      (Real.sqrt p)⁻¹ * ∫ t in (1 : ℝ)..p, Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1)) :=
  rfl

lemma appendix1Y_def (p : ℝ) :
    appendix1Y p = appendix1X p * Real.sqrt (p ^ 2 - 1) - appendix1X p ^ 2 * p :=
  rfl

lemma appendix2Z_def (p : ℝ) :
    appendix2Z p =
      Real.sqrt p * ∫ t in (1 : ℝ)..p, 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1)) :=
  rfl

lemma appendix2X_def (p : ℝ) :
    appendix2X p = Real.sqrt (p ^ 2 - 1) / p - appendix2Z p / p :=
  rfl

lemma appendix2Y_def (p : ℝ) :
    appendix2Y p = appendix2X p * appendix2Z p :=
  rfl

private lemma intervalIntegrable_sub_one_rpow_neg_half (p : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (t - 1) ^ (-(1 : ℝ) / 2)) volume 1 p := by
  have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) volume 0 (p - 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)
  have hsh := hr.comp_sub_right 1
  simpa using hsh

/-- Interval integrability of the integrand of `appendix1X` on `[1, p]` for `p ≥ 1`. -/
theorem intervalIntegrable_appendix1 {p : ℝ} (hp : 1 ≤ p) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1))) volume 1 p := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt t / (2 * Real.sqrt (t + 1))
  have hg : ContinuousOn g (Icc 1 p) := by
    refine ContinuousOn.div (continuous_id.sqrt.continuousOn)
      (continuous_const.mul ((continuous_id.add continuous_const).sqrt)).continuousOn ?_
    intro t ht
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    positivity
  have hmul : IntervalIntegrable (fun t : ℝ ↦ g t * (t - 1) ^ (-(1 : ℝ) / 2)) volume 1 p := by
    refine (intervalIntegrable_sub_one_rpow_neg_half p).continuousOn_mul ?_
    rwa [uIcc_of_le hp]
  refine hmul.congr fun t ht ↦ ?_
  rw [uIoc_of_le hp] at ht
  have ht_sub : 0 < t - 1 := sub_pos.mpr ht.1
  have ht_add : 0 < t + 1 := by linarith [ht.1]
  have hsq : t ^ 2 - 1 = (t + 1) * (t - 1) := by ring
  have hsqrt : Real.sqrt (t ^ 2 - 1) = Real.sqrt (t + 1) * Real.sqrt (t - 1) := by
    rw [hsq, Real.sqrt_mul ht_add.le]
  have hrpow : (t - 1) ^ (-(1 : ℝ) / 2) = (Real.sqrt (t - 1))⁻¹ := by
    rw [neg_div, Real.rpow_neg ht_sub.le, ← Real.sqrt_eq_rpow]
  dsimp [g]
  rw [hsqrt, hrpow]
  field_simp [ht_add.ne', ht_sub.ne', (Real.sqrt_pos.mpr ht_add).ne',
    (Real.sqrt_pos.mpr ht_sub).ne']

/-- Interval integrability of the integrand of `appendix2Z` on `[1, p]` for `p ≥ 1`. -/
theorem intervalIntegrable_appendix2 {p : ℝ} (hp : 1 ≤ p) :
    IntervalIntegrable
      (fun t : ℝ ↦ 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1))) volume 1 p := by
  let g : ℝ → ℝ := fun t ↦ 1 / (2 * t * Real.sqrt t * Real.sqrt (t + 1))
  have hg : ContinuousOn g (Icc 1 p) := by
    refine continuousOn_const.div ?_ ?_
    · exact (((continuous_const.mul continuous_id).mul continuous_id.sqrt).mul
        ((continuous_id.add continuous_const).sqrt)).continuousOn
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : 0 < t + 1 := by linarith [ht.1]
      positivity
  have hmul : IntervalIntegrable (fun t : ℝ ↦ g t * (t - 1) ^ (-(1 : ℝ) / 2)) volume 1 p := by
    refine (intervalIntegrable_sub_one_rpow_neg_half p).continuousOn_mul ?_
    rwa [uIcc_of_le hp]
  refine hmul.congr fun t ht ↦ ?_
  rw [uIoc_of_le hp] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have ht_sub : 0 < t - 1 := sub_pos.mpr ht.1
  have ht_add : 0 < t + 1 := by linarith [ht.1]
  have hsq : t ^ 2 - 1 = (t + 1) * (t - 1) := by ring
  have hsqrt : Real.sqrt (t ^ 2 - 1) = Real.sqrt (t + 1) * Real.sqrt (t - 1) := by
    rw [hsq, Real.sqrt_mul ht_add.le]
  have hrpow : (t - 1) ^ (-(1 : ℝ) / 2) = (Real.sqrt (t - 1))⁻¹ := by
    rw [neg_div, Real.rpow_neg ht_sub.le, ← Real.sqrt_eq_rpow]
  dsimp [g]
  rw [hsqrt, hrpow]
  field_simp [ht0.ne', ht_add.ne', ht_sub.ne', (Real.sqrt_pos.mpr ht0).ne',
    (Real.sqrt_pos.mpr ht_add).ne', (Real.sqrt_pos.mpr ht_sub).ne']

/-- Initial values of the Section 6 (Appendix) functions at `p = 1`: all vanish. -/
theorem appendix_initial :
    appendix1X 1 = 0 ∧ appendix1Y 1 = 0 ∧ appendix2Z 1 = 0 ∧
      appendix2X 1 = 0 ∧ appendix2Y 1 = 0 := by
  simp [appendix1X, appendix1Y, appendix2Z, appendix2X, appendix2Y]

private lemma continuousOn_appendix1_integrand :
    ContinuousOn (fun t : ℝ ↦ Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1))) (Ioi 1) := by
  refine continuous_id.sqrt.continuousOn.div
    (continuous_const.mul ((continuous_pow 2).sub continuous_const).sqrt).continuousOn ?_
  intro t ht
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith [mem_Ioi.mp ht]
  positivity

private lemma continuousOn_appendix2_integrand :
    ContinuousOn
      (fun t : ℝ ↦ 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1))) (Ioi 1) := by
  refine continuousOn_const.div ?_ ?_
  · exact (((continuous_const.mul continuous_id).mul continuous_id.sqrt).mul
      ((continuous_pow 2).sub continuous_const).sqrt).continuousOn
  · intro t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have ht2 : 0 < t ^ 2 - 1 := by nlinarith [mem_Ioi.mp ht]
    positivity

private lemma hasDerivAt_sqrt_sq_sub_one {p : ℝ} (hp : 1 < p) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 - 1)) (p / Real.sqrt (p ^ 2 - 1)) p := by
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).sub_const (1 : ℝ)
  have h2 := (Real.hasDerivAt_sqrt hp2.ne').comp p h1
  refine h2.congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr hp2).ne']

/-- Genuine ODE verification for `appendix1X`: for all `p > 1`,
`x₁'(p) = 1 / (2 √(p^2 - 1)) - x₁(p) / (2 p)`.
Note: `untitled-2.tex:439` prints `+ p / (2 √(p^2 - 1))` on the right-hand side; the true ODE
satisfied by `x₁(p)` has `1` in the numerator. -/
theorem hasDerivAt_appendix1X {p : ℝ} (hp : 1 < p) :
    HasDerivAt appendix1X (1 / (2 * Real.sqrt (p ^ 2 - 1)) - appendix1X p / (2 * p)) p := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have hinv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt s)⁻¹)
      (-(1 / (2 * Real.sqrt p)) / Real.sqrt p ^ 2) p :=
    (Real.hasDerivAt_sqrt hp0.ne').inv (Real.sqrt_pos.mpr hp0).ne'
  have hint : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (1 : ℝ)..s, Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1)))
      (Real.sqrt p / (2 * Real.sqrt (p ^ 2 - 1))) p :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_appendix1 hp.le)
      (continuousOn_appendix1_integrand.stronglyMeasurableAtFilter isOpen_Ioi p hp)
      (continuousOn_appendix1_integrand.continuousAt (isOpen_Ioi.mem_nhds hp))
  refine (hinv.mul hint).congr_deriv ?_
  rw [appendix1X_def, Real.sq_sqrt hp0.le]
  field_simp [hp0.ne', (Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr hp2).ne']
  ring

/-- **Counterexample to printed Section 6 Appendix intermediate ODE (`untitled-2.tex:439`)**:
the printed linear ODE `dx/dp + x / (2 p) = p / (2 √(p^2 - 1))` fails both concretely along
`appendix1X` at `p = 2` and generally for any local solution of `z = √(p^2 - 1) - x p` with
`dz = p dx` on `p > 1` (since differentiating gives `dx + x / (2 p) = 1 / (2 √(p^2 - 1))`). -/
theorem appendix1_printed_ode_false :
    (deriv appendix1X 2 + appendix1X 2 / (2 * 2) ≠ 2 / (2 * Real.sqrt (2 ^ 2 - 1))) ∧
    (∀ {p dx : ℝ} {x z : ℝ → ℝ}, 1 < p →
      HasDerivAt x dx p →
      HasDerivAt z (p * dx) p →
      (∀ᶠ q in nhds p, z q = Real.sqrt (q ^ 2 - 1) - x q * q) →
      dx + x p / (2 * p) ≠ p / (2 * Real.sqrt (p ^ 2 - 1))) := by
  refine ⟨?_, ?_⟩
  · have hx2 := hasDerivAt_appendix1X (by norm_num : (1 : ℝ) < 2)
    rw [hx2.deriv]
    intro heq
    have hden : (0 : ℝ) < 2 * Real.sqrt ((2 : ℝ) ^ 2 - 1) := by positivity
    have hsub : 1 / (2 * Real.sqrt ((2 : ℝ) ^ 2 - 1)) - appendix1X 2 / (2 * 2) +
        appendix1X 2 / (2 * 2) = 1 / (2 * Real.sqrt ((2 : ℝ) ^ 2 - 1)) := by ring
    rw [hsub] at heq
    field_simp [hden.ne'] at heq
    norm_num at heq
  · intro p dx x z hp hx hz hev hode
    have hp0 : 0 < p := by linarith
    have hp2 : 0 < p ^ 2 - 1 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (p ^ 2 - 1) := Real.sqrt_pos.mpr hp2
    have hrhs : HasDerivAt (fun q : ℝ ↦ Real.sqrt (q ^ 2 - 1) - x q * q)
        (p / Real.sqrt (p ^ 2 - 1) - (dx * p + x p * 1)) p :=
      (hasDerivAt_sqrt_sq_sub_one hp).sub (hx.mul (hasDerivAt_id p))
    have hderiv_eq : p * dx = p / Real.sqrt (p ^ 2 - 1) - (dx * p + x p * 1) :=
      hz.unique (hrhs.congr_of_eventuallyEq hev)
    have h1 : 2 * p * dx + x p = p / Real.sqrt (p ^ 2 - 1) := by linarith
    have h2 : (2 * p * dx + x p) * Real.sqrt (p ^ 2 - 1) = p := by
      rw [h1, div_mul_cancel₀ _ hsqrt_pos.ne']
    have h3 : (2 * p * dx + x p) * Real.sqrt (p ^ 2 - 1) = p ^ 2 := by
      calc (2 * p * dx + x p) * Real.sqrt (p ^ 2 - 1)
          = 2 * p * Real.sqrt (p ^ 2 - 1) * (dx + x p / (2 * p)) := by
              field_simp [hp0.ne']
        _ = 2 * p * Real.sqrt (p ^ 2 - 1) * (p / (2 * Real.sqrt (p ^ 2 - 1))) := by rw [hode]
        _ = p ^ 2 := by
              field_simp [hsqrt_pos.ne']
    nlinarith

/-- Positivity of `appendix1X p` for all `p > 1`. -/
theorem appendix1X_pos {p : ℝ} (hp : 1 < p) : 0 < appendix1X p := by
  have hp0 : 0 < p := by linarith
  let c : ℝ := (1 + p) / 2
  have h1c : 1 < c := by dsimp [c]; linarith
  have hcp : c < p := by dsimp [c]; linarith
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1))) volume 1 c :=
    intervalIntegrable_appendix1 h1c.le
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1))) volume c p :=
    (intervalIntegrable_appendix1 hp.le).mono_set (by
      rw [uIcc_of_le hp.le, uIcc_of_le hcp.le]
      exact Icc_subset_Icc h1c.le le_rfl)
  have hsplit : ∫ t in (1 : ℝ)..p, Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1)) =
      (∫ t in (1 : ℝ)..c, Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1))) +
        (∫ t in c..p, Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1))) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hnonneg : 0 ≤ ∫ t in (1 : ℝ)..c, Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1)) :=
    intervalIntegral.integral_nonneg h1c.le fun t _ ↦ by positivity
  have hpos : 0 < ∫ t in c..p, Real.sqrt t / (2 * Real.sqrt (t ^ 2 - 1)) := by
    refine (intervalIntegral.integral_pos hcp ?_ (fun t _ ↦ by positivity))
      ⟨c, left_mem_Icc.mpr hcp.le, ?_⟩
    · exact continuousOn_appendix1_integrand.mono fun t ht ↦ by
        rw [mem_Ioi]
        linarith [ht.1]
    · have hc2 : 0 < c ^ 2 - 1 := by nlinarith
      have hc0 : 0 < c := by linarith
      positivity
  rw [appendix1X_def, hsplit]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp0)) (by linarith)

/-- Positivity of `appendix2Z p` for all `p > 1`. -/
theorem appendix2Z_pos {p : ℝ} (hp : 1 < p) : 0 < appendix2Z p := by
  have hp0 : 0 < p := by linarith
  let c : ℝ := (1 + p) / 2
  have h1c : 1 < c := by dsimp [c]; linarith
  have hcp : c < p := by dsimp [c]; linarith
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1))) volume 1 c :=
    intervalIntegrable_appendix2 h1c.le
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1))) volume c p :=
    (intervalIntegrable_appendix2 hp.le).mono_set (by
      rw [uIcc_of_le hp.le, uIcc_of_le hcp.le]
      exact Icc_subset_Icc h1c.le le_rfl)
  have hsplit : ∫ t in (1 : ℝ)..p, 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1)) =
      (∫ t in (1 : ℝ)..c, 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1))) +
        (∫ t in c..p, 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1))) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hnonneg : 0 ≤ ∫ t in (1 : ℝ)..c, 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1)) := by
    refine intervalIntegral.integral_nonneg h1c.le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := by linarith [ht.1]
    positivity
  have hpos : 0 < ∫ t in c..p, 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1)) := by
    refine (intervalIntegral.integral_pos hcp ?_ fun t ht ↦ ?_) ⟨c, left_mem_Icc.mpr hcp.le, ?_⟩
    · exact continuousOn_appendix2_integrand.mono fun t ht ↦ by
        rw [mem_Ioi]
        linarith [ht.1]
    · have ht0 : 0 ≤ t := by linarith [ht.1]
      positivity
    · have hc2 : 0 < c ^ 2 - 1 := by nlinarith
      have hc0 : 0 < c := by linarith
      positivity
  rw [appendix2Z_def, hsplit]
  exact mul_pos (Real.sqrt_pos.mpr hp0) (by linarith)

/-- Genuine ODE verification for `appendix2Z`: for all `p > 1`,
`z'(p) = z(p) / (2 p) + 1 / (2 p √(p^2 - 1))`. -/
theorem hasDerivAt_appendix2Z {p : ℝ} (hp : 1 < p) :
    HasDerivAt appendix2Z (appendix2Z p / (2 * p) + 1 / (2 * p * Real.sqrt (p ^ 2 - 1))) p := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt p)) p := Real.hasDerivAt_sqrt hp0.ne'
  have hint : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (1 : ℝ)..s, 1 / (2 * t * Real.sqrt t * Real.sqrt (t ^ 2 - 1)))
      (1 / (2 * p * Real.sqrt p * Real.sqrt (p ^ 2 - 1))) p :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_appendix2 hp.le)
      (continuousOn_appendix2_integrand.stronglyMeasurableAtFilter isOpen_Ioi p hp)
      (continuousOn_appendix2_integrand.continuousAt (isOpen_Ioi.mem_nhds hp))
  refine (hsqrt.mul hint).congr_deriv ?_
  rw [appendix2Z_def]
  field_simp [hp0.ne', (Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr hp2).ne']
  ring_nf
  rw [Real.sq_sqrt hp0.le]
  ring

/-- Genuine ODE verification for `appendix2X`: for all `p > 1`, `x₂'(p) = z'(p) / p`. -/
theorem hasDerivAt_appendix2X {p : ℝ} (hp : 1 < p) :
    HasDerivAt appendix2X (deriv appendix2Z p / p) p := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have hsqrt := hasDerivAt_sqrt_sq_sub_one hp
  have hz := hasDerivAt_appendix2Z hp
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 - 1) / s)
      (((p / Real.sqrt (p ^ 2 - 1)) * p - Real.sqrt (p ^ 2 - 1) * 1) / p ^ 2) p :=
    hsqrt.div (hasDerivAt_id p) hp0.ne'
  have h2 : HasDerivAt (fun s : ℝ ↦ appendix2Z s / s)
      ((deriv appendix2Z p * p - appendix2Z p * 1) / p ^ 2) p := by
    have hz' : HasDerivAt appendix2Z (deriv appendix2Z p) p := by
      rw [hz.deriv]
      exact hz
    exact hz'.div (hasDerivAt_id p) hp0.ne'
  refine (h1.sub h2).congr_deriv ?_
  rw [hz.deriv]
  have hsq : Real.sqrt (p ^ 2 - 1) ^ 2 = p ^ 2 - 1 := Real.sq_sqrt hp2.le
  field_simp [hp0.ne', (Real.sqrt_pos.mpr hp2).ne']
  nlinarith [hsq]

/-- Genuine ODE verification for `appendix2Y`: for all `p > 1`, `y₂'(p) = √(p^2 - 1) * x₂'(p)`. -/
theorem hasDerivAt_appendix2Y {p : ℝ} (hp : 1 < p) :
    HasDerivAt appendix2Y (Real.sqrt (p ^ 2 - 1) * deriv appendix2X p) p := by
  have hp0 : 0 < p := by linarith
  have hx := hasDerivAt_appendix2X hp
  have hz := hasDerivAt_appendix2Z hp
  have hx' : HasDerivAt appendix2X (deriv appendix2X p) p := by
    rw [hx.deriv]
    exact hx
  have hz' : HasDerivAt appendix2Z (deriv appendix2Z p) p := by
    rw [hz.deriv]
    exact hz
  refine (hx'.mul hz').congr_deriv ?_
  have hz_eq : appendix2Z p = Real.sqrt (p ^ 2 - 1) - p * appendix2X p := by
    rw [appendix2X_def]
    field_simp [hp0.ne']
    ring
  have hzx : deriv appendix2Z p = p * deriv appendix2X p := by
    rw [hx.deriv]
    field_simp [hp0.ne']
  rw [hz_eq, hzx]
  ring

/-- Equality of the two Section 6 (Appendix) parametrizations for all `p ≥ 1`:
`x₁(p) = x₂(p)` and `y₁(p) = y₂(p)`. -/
theorem appendix1_eq_appendix2 {p : ℝ} (hp : 1 ≤ p) :
    appendix1X p = appendix2X p ∧ appendix1Y p = appendix2Y p := by
  have hp0 : 0 < p := by linarith
  let Φ : ℝ → ℝ := fun t ↦ Real.sqrt t * (appendix1X t - appendix2X t)
  have hcont1 : ContinuousOn
      (fun t : ℝ ↦ ∫ s in (1 : ℝ)..t, Real.sqrt s / (2 * Real.sqrt (s ^ 2 - 1))) (Icc 1 p) := by
    simpa [uIcc_of_le hp] using intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_appendix1 hp) (left_mem_uIcc)
  have hcont2 : ContinuousOn
      (fun t : ℝ ↦ ∫ s in (1 : ℝ)..t, 1 / (2 * s * Real.sqrt s * Real.sqrt (s ^ 2 - 1)))
      (Icc 1 p) := by
    simpa [uIcc_of_le hp] using intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_appendix2 hp) (left_mem_uIcc)
  have hcont_x1 : ContinuousOn appendix1X (Icc 1 p) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Icc 1 p) :=
      (continuous_id.sqrt.continuousOn.inv₀ fun t ht ↦ by
        have ht0 : 0 < t := by linarith [ht.1]
        exact (Real.sqrt_pos.mpr ht0).ne')
    exact hinv.mul hcont1
  have hcont_z : ContinuousOn appendix2Z (Icc 1 p) :=
    continuous_id.sqrt.continuousOn.mul hcont2
  have hcont_x2 : ContinuousOn appendix2X (Icc 1 p) := by
    have hnum : ContinuousOn (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1)) (Icc 1 p) :=
      ((continuous_pow 2).sub continuous_const).sqrt.continuousOn
    have hdiv1 : ContinuousOn (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1) / t) (Icc 1 p) :=
      hnum.div continuousOn_id fun t ht ↦ by linarith [ht.1]
    have hdiv2 : ContinuousOn (fun t : ℝ ↦ appendix2Z t / t) (Icc 1 p) :=
      hcont_z.div continuousOn_id fun t ht ↦ by linarith [ht.1]
    exact hdiv1.sub hdiv2
  have hcont_Φ : ContinuousOn Φ (Icc 1 p) :=
    continuous_id.sqrt.continuousOn.mul (hcont_x1.sub hcont_x2)
  have hderiv_Φ : ∀ t ∈ Ioo (1 : ℝ) p, HasDerivAt Φ 0 t := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have ht0 : 0 < t := by linarith
    have ht2 : 0 < t ^ 2 - 1 := by nlinarith
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht0.ne'
    have hx1 := hasDerivAt_appendix1X ht1
    have hx2 := hasDerivAt_appendix2X ht1
    have hz := hasDerivAt_appendix2Z ht1
    have hx2' : HasDerivAt appendix2X (1 / (2 * Real.sqrt (t ^ 2 - 1)) -
      appendix2X t / (2 * t)) t := by
      refine hx2.congr_deriv ?_
      rw [hz.deriv]
      have hz_eq : appendix2Z t = Real.sqrt (t ^ 2 - 1) - t * appendix2X t := by
        rw [appendix2X_def]
        field_simp [ht0.ne']
        ring
      rw [hz_eq]
      have hsq : Real.sqrt (t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1) = t ^ 2 - 1 :=
        Real.mul_self_sqrt ht2.le
      field_simp [ht0.ne', (Real.sqrt_pos.mpr ht2).ne']
      nlinarith [hsq]
    refine (hsqrt.mul (hx1.sub hx2')).congr_deriv ?_
    dsimp
    field_simp [ht0.ne', (Real.sqrt_pos.mpr ht0).ne']
    rw [Real.sq_sqrt ht0.le]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp hcont_Φ hderiv_Φ
    (intervalIntegrable_const)
  have hΦ0 : Φ p = 0 := by
    have h1 : Φ 1 = 0 := by
      dsimp [Φ]
      rw [appendix_initial.1, appendix_initial.2.2.2.1, sub_self, mul_zero]
    rw [intervalIntegral.integral_zero] at hFTC
    linarith
  have hx_eq : appendix1X p = appendix2X p := by
    have hmul : Real.sqrt p * (appendix1X p - appendix2X p) = 0 := hΦ0
    have hsub : appendix1X p - appendix2X p = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (Real.sqrt_pos.mpr hp0).ne'
    linarith
  have hy_eq : appendix1Y p = appendix2Y p := by
    have hz_eq : appendix2Z p = Real.sqrt (p ^ 2 - 1) - p * appendix2X p := by
      rw [appendix2X_def]
      field_simp [hp0.ne']
      ring
    rw [appendix1Y_def, appendix2Y_def, hz_eq, ← hx_eq]
    ring
  exact ⟨hx_eq, hy_eq⟩

/-- Positivity of `appendix1Y p` for all `p > 1`. -/
theorem appendix1Y_pos {p : ℝ} (hp : 1 < p) : 0 < appendix1Y p := by
  have hx_pos : 0 < appendix1X p := appendix1X_pos hp
  have hz_pos : 0 < appendix2Z p := appendix2Z_pos hp
  have heq := appendix1_eq_appendix2 hp.le
  rw [heq.2, appendix2Y_def, ← heq.1]
  exact mul_pos hx_pos hz_pos

/-- Positivity of `deriv appendix1X p` for all `p > 1`. -/
theorem deriv_appendix1X_pos {p : ℝ} (hp : 1 < p) : 0 < deriv appendix1X p := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have hx := hasDerivAt_appendix1X hp
  rw [hx.deriv]
  have hy_pos : 0 < appendix1Y p := appendix1Y_pos hp
  have hxp_lt : appendix1X p * p < Real.sqrt (p ^ 2 - 1) := by
    rw [appendix1Y_def] at hy_pos
    have hx_pos : 0 < appendix1X p := appendix1X_pos hp
    nlinarith
  have hsqrt_lt : Real.sqrt (p ^ 2 - 1) < p := by
    calc Real.sqrt (p ^ 2 - 1) < Real.sqrt (p ^ 2) :=
          Real.sqrt_lt_sqrt hp2.le (by linarith)
      _ = p := Real.sqrt_sq hp0.le
  have hx_lt : appendix1X p < p / Real.sqrt (p ^ 2 - 1) := by
    calc appendix1X p < Real.sqrt (p ^ 2 - 1) / p := (lt_div_iff₀ hp0).mpr hxp_lt
      _ < p / Real.sqrt (p ^ 2 - 1) := by
          rw [div_lt_div_iff₀ hp0 (Real.sqrt_pos.mpr hp2)]
          nlinarith [Real.sqrt_nonneg (p ^ 2 - 1)]
  have hsub : appendix1X p / (2 * p) < 1 / (2 * Real.sqrt (p ^ 2 - 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : appendix1X p * Real.sqrt (p ^ 2 - 1) < p :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr hp2)).mp hx_lt
    linarith
  linarith

/-- Genuine ODE verification for `appendix1Y`: for all `p > 1`, `y₁'(p) = √(p^2 - 1) * x₁'(p)`. -/
theorem hasDerivAt_appendix1Y {p : ℝ} (hp : 1 < p) :
    HasDerivAt appendix1Y (Real.sqrt (p ^ 2 - 1) * deriv appendix1X p) p := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have hx := hasDerivAt_appendix1X hp
  have hx' : HasDerivAt appendix1X (deriv appendix1X p) p := by
    rw [hx.deriv]
    exact hx
  have hsqrt := hasDerivAt_sqrt_sq_sub_one hp
  have hxsq : HasDerivAt (fun s : ℝ ↦ appendix1X s ^ 2)
      (2 * appendix1X p * deriv appendix1X p) p := by
    convert hx'.pow 2 using 1
    ring
  refine ((hx'.mul hsqrt).sub (hxsq.mul (hasDerivAt_id p))).congr_deriv ?_
  have hdx : deriv appendix1X p =
      1 / (2 * Real.sqrt (p ^ 2 - 1)) - appendix1X p / (2 * p) := hx.deriv
  rw [hdx]
  simp only [id_eq]
  field_simp [hp0.ne', (Real.sqrt_pos.mpr hp2).ne']
  ring

/-- The first Appendix parametrization satisfies the Cartesian interception ODE `(4)` with
tangent slope `√(p^2 - 1)` for all `p ≥ 1`. -/
theorem appendix1_satisfies_ODE {p : ℝ} (hp : 1 ≤ p) :
    SatisfiesCartesianInterceptionODE (appendix1X p) (appendix1Y p) (Real.sqrt (p ^ 2 - 1)) := by
  rw [SatisfiesCartesianInterceptionODE_def, appendix1Y_def]
  have hp2 : 0 ≤ p ^ 2 - 1 := by nlinarith
  have hp0 : 0 ≤ p := by linarith
  rw [Real.sq_sqrt hp2, show 1 + (p ^ 2 - 1) = p ^ 2 by ring, Real.sqrt_sq hp0]
  ring

/-- The second Appendix parametrization also satisfies the Cartesian interception ODE `(4)` with
tangent slope `√(p^2 - 1)` for all `p ≥ 1`. -/
theorem appendix2_satisfies_ODE {p : ℝ} (hp : 1 ≤ p) :
    SatisfiesCartesianInterceptionODE (appendix2X p) (appendix2Y p) (Real.sqrt (p ^ 2 - 1)) := by
  rw [SatisfiesCartesianInterceptionODE_def, appendix2Y_def]
  have hp2 : 0 ≤ p ^ 2 - 1 := by nlinarith
  have hp0 : 0 < p := by linarith
  have hrel : appendix2X p * p = Real.sqrt (p ^ 2 - 1) - appendix2Z p := by
    rw [appendix2X_def]
    field_simp [hp0.ne']
  rw [Real.sq_sqrt hp2, show 1 + (p ^ 2 - 1) = p ^ 2 by ring, Real.sqrt_sq hp0.le]
  calc appendix2X p ^ 2 * p
      = appendix2X p * (appendix2X p * p) := by ring
    _ = appendix2X p * (Real.sqrt (p ^ 2 - 1) - appendix2Z p) := by rw [hrel]
    _ = Real.sqrt (p ^ 2 - 1) * appendix2X p - appendix2X p * appendix2Z p := by ring

/-- Equivalence of the Section 6 (Appendix) parametrization `(x₁(p), y₁(p))` (`p ≥ 1`) with the
Section 2 slope parametrization `(planarParamX, planarParamY)` at slope `√(p^2 - 1)`. -/
theorem appendix1_eq_planarParam {p : ℝ} (hp : 1 ≤ p) :
    appendix1X p = planarParamX (Real.sqrt (p ^ 2 - 1)) ∧
      appendix1Y p = planarParamY (Real.sqrt (p ^ 2 - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p ^ 2 - 1 := by nlinarith
  let g : ℝ → ℝ := fun t ↦ planarParamX (Real.sqrt (t ^ 2 - 1))
  let Ψ : ℝ → ℝ := fun t ↦ Real.sqrt t * (appendix1X t - g t)
  have hcont1 : ContinuousOn
      (fun t : ℝ ↦ ∫ s in (1 : ℝ)..t, Real.sqrt s / (2 * Real.sqrt (s ^ 2 - 1))) (Icc 1 p) := by
    simpa [uIcc_of_le hp] using intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_appendix1 hp) left_mem_uIcc
  have hcont_x1 : ContinuousOn appendix1X (Icc 1 p) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Icc 1 p) :=
      continuous_id.sqrt.continuousOn.inv₀ fun t ht ↦ by
        have ht0 : 0 < t := by linarith [ht.1]
        exact (Real.sqrt_pos.mpr ht0).ne'
    exact hinv.mul hcont1
  have hx_cont : Continuous planarParamX :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_planarParamX s).continuousAt
  have hg_cont : Continuous g :=
    hx_cont.comp ((continuous_pow 2).sub continuous_const).sqrt
  have hcont_Ψ : ContinuousOn Ψ (Icc 1 p) :=
    continuous_id.sqrt.continuousOn.mul (hcont_x1.sub hg_cont.continuousOn)
  have hderiv_Ψ : ∀ t ∈ Ioo (1 : ℝ) p, HasDerivAt Ψ 0 t := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have ht0 : 0 < t := by linarith
    have ht2 : 0 < t ^ 2 - 1 := by nlinarith
    have hsqrt_t : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
      Real.hasDerivAt_sqrt ht0.ne'
    have hx1 := hasDerivAt_appendix1X ht1
    have hq := hasDerivAt_sqrt_sq_sub_one ht1
    have hpx := hasDerivAt_planarParamX (Real.sqrt (t ^ 2 - 1))
    have hg_deriv : HasDerivAt g
        (1 / (2 * Real.sqrt (t ^ 2 - 1)) - g t / (2 * t)) t := by
      refine (hpx.comp t hq).congr_deriv ?_
      change ((Real.sqrt (Real.sqrt (t ^ 2 - 1) ^ 2 + 1) -
          Real.sqrt (t ^ 2 - 1) * g t) /
          (2 * (Real.sqrt (t ^ 2 - 1) ^ 2 + 1))) *
          (t / Real.sqrt (t ^ 2 - 1)) =
        1 / (2 * Real.sqrt (t ^ 2 - 1)) - g t / (2 * t)
      rw [Real.sq_sqrt ht2.le, show t ^ 2 - 1 + 1 = t ^ 2 by ring, Real.sqrt_sq ht0.le]
      field_simp [ht0.ne', (Real.sqrt_pos.mpr ht2).ne']
    refine (hsqrt_t.mul (hx1.sub hg_deriv)).congr_deriv ?_
    dsimp
    field_simp [ht0.ne', (Real.sqrt_pos.mpr ht0).ne']
    rw [Real.sq_sqrt ht0.le]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp hcont_Ψ hderiv_Ψ
    intervalIntegrable_const
  have hΨ0 : Ψ p = 0 := by
    have h1 : Ψ 1 = 0 := by
      dsimp only [Ψ, g]
      rw [appendix_initial.1, show (1 : ℝ) ^ 2 - 1 = 0 by norm_num, Real.sqrt_zero,
        planarParamX_zero, sub_self, mul_zero]
    rw [intervalIntegral.integral_zero] at hFTC
    linarith
  have hx_eq : appendix1X p = planarParamX (Real.sqrt (p ^ 2 - 1)) := by
    have hmul : Real.sqrt p * (appendix1X p - planarParamX (Real.sqrt (p ^ 2 - 1))) = 0 := hΨ0
    have hsub : appendix1X p - planarParamX (Real.sqrt (p ^ 2 - 1)) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (Real.sqrt_pos.mpr hp0).ne'
    linarith
  have hy_eq : appendix1Y p = planarParamY (Real.sqrt (p ^ 2 - 1)) := by
    rw [appendix1Y_def, planarParamY_def, hx_eq, Real.sq_sqrt hp2,
      show p ^ 2 - 1 + 1 = p ^ 2 by ring, Real.sqrt_sq hp0.le]
    ring
  exact ⟨hx_eq, hy_eq⟩

/-! ### Pursuit-Evasion & Classical Pursuit Curve Comparison -/

/-- Terminal separation `√(k^2 + 1) - k` for the straight-line-then-vertical trajectory
`y = k x` (`k ≥ 0`) discussed in Section 2. -/
@[expose] noncomputable def lineVerticalSeparation (k : ℝ) : ℝ :=
  Real.sqrt (k ^ 2 + 1) - k

lemma lineVerticalSeparation_def (k : ℝ) :
    lineVerticalSeparation k = Real.sqrt (k ^ 2 + 1) - k :=
  rfl

/-- `lineVerticalSeparation k = 1 / (√(k^2 + 1) + k) > 0` and tends to `0` as `k → +∞`. -/
theorem lineVerticalSeparation_eq_and_tendsto :
    (∀ k : ℝ, 0 ≤ k → lineVerticalSeparation k = 1 / (Real.sqrt (k ^ 2 + 1) + k) ∧
      0 < lineVerticalSeparation k) ∧
    Tendsto lineVerticalSeparation atTop (nhds 0) := by
  have heq : ∀ k : ℝ, 0 ≤ k →
      lineVerticalSeparation k = 1 / (Real.sqrt (k ^ 2 + 1) + k) ∧
      0 < lineVerticalSeparation k := by
    intro k hk
    have hbase : 0 < k ^ 2 + 1 := by positivity
    have hden : 0 < Real.sqrt (k ^ 2 + 1) + k := by positivity
    have hsq : Real.sqrt (k ^ 2 + 1) ^ 2 = k ^ 2 + 1 := Real.sq_sqrt hbase.le
    have hform : lineVerticalSeparation k = 1 / (Real.sqrt (k ^ 2 + 1) + k) := by
      unfold lineVerticalSeparation
      field_simp [hden.ne']
      nlinarith [hsq]
    rw [hform]
    exact ⟨rfl, one_div_pos.mpr hden⟩
  refine ⟨heq, ?_⟩
  have hlim : Tendsto (fun k : ℝ ↦ 1 / (Real.sqrt (k ^ 2 + 1) + k)) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
  exact (heq k hk).1.symm

/-- For any `C^1` unit-speed pursuit trajectory `(x(t), y(t))` starting at `(0, 0)` and reaching
`x(T) = 1` at `T > 0` while the evader moves along `(1, t)`:
the projected vertical separation `t - y(t)` is non-decreasing on `[0, T]`, strictly positive at
`t = T`, and bounded above by `|PQ| = dist (x(t), y(t)) (1, t)` (Section 2). -/
theorem pursuit_vertical_gap_monotone_and_pos {x y : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hx_cd : ContDiff ℝ 1 x) (hy_cd : ContDiff ℝ 1 y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hxT : x T = 1)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, deriv x t ^ 2 + deriv y t ^ 2 = 1) :
    MonotoneOn (fun t : ℝ ↦ t - y t) (Icc 0 T) ∧
      0 < T - y T ∧
      ∀ t ∈ Icc (0 : ℝ) T, t - y t ≤ dist (planePt (x t) (y t)) (planePt 1 t) := by
  have hx_diff : Differentiable ℝ x := hx_cd.differentiable one_ne_zero
  have hy_diff : Differentiable ℝ y := hy_cd.differentiable one_ne_zero
  have hx'_cont : Continuous (deriv x) := hx_cd.continuous_deriv le_rfl
  have hy'_cont : Continuous (deriv y) := hy_cd.continuous_deriv le_rfl
  have hdy_le : ∀ t ∈ Icc (0 : ℝ) T, deriv y t ≤ 1 := by
    intro t ht
    have hsq := hspeed t ht
    by_contra hlt
    push Not at hlt
    nlinarith [sq_nonneg (deriv x t)]
  let g : ℝ → ℝ := fun t ↦ t - y t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 - deriv y t) t :=
    fun t ↦ (hasDerivAt_id t).sub (hy_diff t).hasDerivAt
  have hmono : MonotoneOn (fun t : ℝ ↦ t - y t) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (continuous_id.sub hy_cd.continuous).continuousOn
      (differentiable_id.sub hy_diff).differentiableOn fun t ht ↦ ?_
    rw [(hg_deriv t).deriv]
    linarith [hdy_le t (interior_subset ht)]
  have hT_nonneg : 0 ≤ T - y T := by
    have h0T := hmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
    simpa [hy0] using h0T
  have hT_pos : 0 < T - y T := by
    by_contra hle
    have hT_eq : T - y T = 0 := by linarith
    have hint_eq : ∫ t in (0 : ℝ)..T, (1 - deriv y t) = 0 := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hg_deriv t) ((continuous_const.sub hy'_cont).intervalIntegrable 0 T)
      dsimp only [g] at hFTC
      rw [hT_eq, hy0] at hFTC
      linarith
    have hdy_eq_one : ∀ t ∈ Icc (0 : ℝ) T, deriv y t = 1 := by
      intro t ht
      by_contra hne
      have hpos_val : 0 < 1 - deriv y t :=
        lt_of_le_of_ne (sub_nonneg.mpr (hdy_le t ht)) (fun h0 ↦ hne (by linarith))
      have hint_pos : 0 < ∫ s in (0 : ℝ)..T, (1 - deriv y s) :=
        intervalIntegral.integral_pos hT (continuous_const.sub hy'_cont).continuousOn
          (fun s hs ↦ sub_nonneg.mpr (hdy_le s ⟨hs.1.le, hs.2⟩)) ⟨t, ht, hpos_val⟩
      linarith
    have hdx_eq_zero : ∀ t ∈ Icc (0 : ℝ) T, deriv x t = 0 := by
      intro t ht
      have hsq := hspeed t ht
      rw [hdy_eq_one t ht] at hsq
      nlinarith
    have hx_int : ∫ t in (0 : ℝ)..T, deriv x t = x T - x 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hx_diff t).hasDerivAt) (hx'_cont.intervalIntegrable 0 T)
    have hx_int_zero : ∫ t in (0 : ℝ)..T, deriv x t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      exact hdx_eq_zero t ht
    linarith [hx0, hxT, hx_int, hx_int_zero]
  have hdist_ge : ∀ t ∈ Icc (0 : ℝ) T,
      t - y t ≤ dist (planePt (x t) (y t)) (planePt 1 t) := by
    intro t _
    rw [dist_planePt]
    calc t - y t ≤ |t - y t| := le_abs_self (t - y t)
      _ = Real.sqrt ((t - y t) ^ 2) := (Real.sqrt_sq_eq_abs (t - y t)).symm
      _ ≤ Real.sqrt ((x t - 1) ^ 2 + (y t - t) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hsq : (t - y t) ^ 2 = (y t - t) ^ 2 := by ring
          rw [hsq]
          exact le_add_of_nonneg_left (sq_nonneg _)
  exact ⟨hmono, hT_pos, hdist_ge⟩

/-- Concrete non-vacuity witness for `pursuit_vertical_gap_monotone_and_pos` along the
unit-speed ray `x(t) = t / √2`, `y(t) = t / √2` reaching `x(√2) = 1` at `T = √2`. -/
theorem pursuit_vertical_gap_witness :
    ∃ (x y : ℝ → ℝ) (T : ℝ),
      0 < T ∧ ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧
      x 0 = 0 ∧ y 0 = 0 ∧ x T = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) T, deriv x t ^ 2 + deriv y t ^ 2 = 1) ∧
      MonotoneOn (fun t : ℝ ↦ t - y t) (Icc 0 T) ∧
      0 < T - y T ∧
      ∀ t ∈ Icc (0 : ℝ) T, t - y t ≤ dist (planePt (x t) (y t)) (planePt 1 t) := by
  let x : ℝ → ℝ := fun t ↦ t / Real.sqrt 2
  let y : ℝ → ℝ := fun t ↦ t / Real.sqrt 2
  let T : ℝ := Real.sqrt 2
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hT : 0 < T := hs2_pos
  have hx_cd : ContDiff ℝ 1 x := contDiff_id.div_const (Real.sqrt 2)
  have hy_cd : ContDiff ℝ 1 y := contDiff_id.div_const (Real.sqrt 2)
  have hx0 : x 0 = 0 := zero_div _
  have hy0 : y 0 = 0 := zero_div _
  have hxT : x T = 1 := div_self hs2_pos.ne'
  have hspeed : ∀ t ∈ Icc (0 : ℝ) T, deriv x t ^ 2 + deriv y t ^ 2 = 1 := by
    intro t _
    have hd : HasDerivAt (fun s : ℝ ↦ s / Real.sqrt 2) (1 / Real.sqrt 2) t :=
      (hasDerivAt_id t).div_const (Real.sqrt 2)
    change deriv (fun s : ℝ ↦ s / Real.sqrt 2) t ^ 2 +
      deriv (fun s : ℝ ↦ s / Real.sqrt 2) t ^ 2 = 1
    rw [hd.deriv]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2_pos.ne']
    linarith
  exact ⟨x, y, T, hT, hx_cd, hy_cd, hx0, hy0, hxT, hspeed,
    pursuit_vertical_gap_monotone_and_pos hT hx_cd hy_cd hx0 hy0 hxT hspeed⟩

private lemma exists_lineVerticalSeparation_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 ≤ k ∧ lineVerticalSeparation k < ε := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (lineVerticalSeparation_eq_and_tendsto.2.eventually (Iio_mem_nhds hε))
  exact ⟨max K 0, le_max_right K 0, hK (max K 0) (le_max_left K 0)⟩

/-- **Non-existence of an optimal pursuit trajectory** (Section 2, lines 226–228):
for any `C^1` unit-speed pursuit trajectory `(x, y)` starting at `(0, 0)`, either
(a) reaching `x(T) = 1` at finite time `T > 0`, or
(b) defined on `[0, ∞)` and leaving `x = 0` (in particular, approaching `x = 1` as `t → +∞`),
the separation `|PQ(t)| = dist (x(t), y(t)) (1, t)` is bounded below by a positive vertical gap,
whereas the straight-line-then-vertical trajectory `y = k x` (`k ≥ 0`) achieves strictly smaller
terminal separation `lineVerticalSeparation k`. -/
theorem pursuit_no_optimal_trajectory :
    (∀ {x y : ℝ → ℝ} {T : ℝ},
      0 < T → ContDiff ℝ 1 x → ContDiff ℝ 1 y →
      x 0 = 0 → y 0 = 0 → x T = 1 →
      (∀ t ∈ Icc (0 : ℝ) T, deriv x t ^ 2 + deriv y t ^ 2 = 1) →
      ∃ k : ℝ, 0 ≤ k ∧ lineVerticalSeparation k < T - y T ∧
        T - y T ≤ dist (planePt (x T) (y T)) (planePt 1 T)) ∧
    (∀ {x y : ℝ → ℝ},
      ContDiffOn ℝ 1 x (Ici 0) → ContDiffOn ℝ 1 y (Ici 0) →
      x 0 = 0 → y 0 = 0 → (∃ t₀ > 0, x t₀ ≠ 0) →
      (∀ t ∈ Ioi (0 : ℝ), deriv x t ^ 2 + deriv y t ^ 2 = 1) →
      MonotoneOn (fun t : ℝ ↦ t - y t) (Ici 0) ∧
        ∃ t₀ > 0, 0 < t₀ - y t₀ ∧
          (∀ t ≥ t₀, t₀ - y t₀ ≤ dist (planePt (x t) (y t)) (planePt 1 t)) ∧
          (∃ k : ℝ, 0 ≤ k ∧ lineVerticalSeparation k < t₀ - y t₀)) := by
  refine ⟨?_, ?_⟩
  · intro x y T hT hx_cd hy_cd hx0 hy0 hxT hspeed
    obtain ⟨_, hT_pos, hdist_ge⟩ :=
      pursuit_vertical_gap_monotone_and_pos hT hx_cd hy_cd hx0 hy0 hxT hspeed
    obtain ⟨k, hk0, hk_lt⟩ := exists_lineVerticalSeparation_lt hT_pos
    exact ⟨k, hk0, hk_lt, hdist_ge T ⟨hT.le, le_rfl⟩⟩
  · intro x y hx_cd hy_cd hx0 hy0 hne hspeed
    have hy_diffOn : DifferentiableOn ℝ y (Ici 0) := hy_cd.differentiableOn one_ne_zero
    have hx_diffOn : DifferentiableOn ℝ x (Ici 0) := hx_cd.differentiableOn one_ne_zero
    have hdy_le : ∀ t ∈ Ioi (0 : ℝ), deriv y t ≤ 1 := by
      intro t ht
      have hsq := hspeed t ht
      by_contra hlt
      push Not at hlt
      nlinarith [sq_nonneg (deriv x t)]
    have hmono : MonotoneOn (fun t : ℝ ↦ t - y t) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuousOn_id.sub hy_cd.continuousOn)
        ((differentiableOn_id.sub hy_diffOn).mono interior_subset) fun t ht ↦ ?_
      have ht_pos : t ∈ Ioi (0 : ℝ) := by simpa [interior_Ici] using ht
      have hy_at : DifferentiableAt ℝ y t := hy_diffOn.differentiableAt (Ici_mem_nhds ht_pos)
      have hg : HasDerivAt (fun s : ℝ ↦ s - y s) (1 - deriv y t) t :=
        (hasDerivAt_id t).sub hy_at.hasDerivAt
      rw [hg.deriv]
      linarith [hdy_le t ht_pos]
    obtain ⟨t₀, ht₀_pos, hxt₀_ne⟩ := hne
    have ht₀_nonneg : 0 ≤ t₀ - y t₀ := by
      have h0T := hmono (le_rfl : (0 : ℝ) ≤ 0) ht₀_pos.le ht₀_pos.le
      simpa [hy0] using h0T
    have ht₀_pos_gap : 0 < t₀ - y t₀ := by
      by_contra hle
      have ht₀_eq : t₀ - y t₀ = 0 := by linarith
      have hy_eq_id : ∀ t ∈ Icc (0 : ℝ) t₀, y t = t := by
        intro t ht
        have h1 : 0 - y 0 ≤ t - y t := hmono (le_rfl : (0 : ℝ) ≤ 0) ht.1 ht.1
        have h2 : t - y t ≤ t₀ - y t₀ := hmono ht.1 ht₀_pos.le ht.2
        linarith [hy0, ht₀_eq]
      have hx_deriv_zero : ∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt x 0 t := by
        intro t ht
        have hy_ev : y =ᶠ[nhds t] id := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          exact hy_eq_id s (Ioo_subset_Icc_self hs)
        have hy_deriv : HasDerivAt y 1 t := (hasDerivAt_id t).congr_of_eventuallyEq hy_ev
        have hsq := hspeed t ht.1
        rw [hy_deriv.deriv] at hsq
        have hdx0 : deriv x t = 0 := by nlinarith
        have hx_at : DifferentiableAt ℝ x t := hx_diffOn.differentiableAt (Ici_mem_nhds ht.1)
        simpa [hdx0] using hx_at.hasDerivAt
      obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope x (fun _ ↦ (0 : ℝ)) ht₀_pos
        (hx_cd.continuousOn.mono Icc_subset_Ici_self) hx_deriv_zero
      have hxt₀_zero : x t₀ = 0 := by
        have hdiv : (x t₀ - x 0) / (t₀ - 0) = 0 := hc_slope.symm
        rw [hx0, sub_zero, sub_zero, div_eq_zero_iff] at hdiv
        exact hdiv.resolve_right ht₀_pos.ne'
      exact hxt₀_ne hxt₀_zero
    have hdist_ge : ∀ t ≥ t₀, t₀ - y t₀ ≤ dist (planePt (x t) (y t)) (planePt 1 t) := by
      intro t ht
      have hle_gap : t₀ - y t₀ ≤ t - y t :=
        hmono ht₀_pos.le (le_trans ht₀_pos.le ht) ht
      rw [dist_planePt]
      have hle_dist : t - y t ≤ Real.sqrt ((x t - 1) ^ 2 + (y t - t) ^ 2) := by
        calc t - y t ≤ |t - y t| := le_abs_self (t - y t)
          _ = Real.sqrt ((t - y t) ^ 2) := (Real.sqrt_sq_eq_abs (t - y t)).symm
          _ ≤ Real.sqrt ((x t - 1) ^ 2 + (y t - t) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have hsq : (t - y t) ^ 2 = (y t - t) ^ 2 := by ring
              rw [hsq]
              exact le_add_of_nonneg_left (sq_nonneg _)
      exact le_trans hle_gap hle_dist
    obtain ⟨k, hk0, hk_lt⟩ := exists_lineVerticalSeparation_lt ht₀_pos_gap
    exact ⟨hmono, t₀, ht₀_pos, ht₀_pos_gap, hdist_ge, k, hk0, hk_lt⟩

/-- Asymptotic specialization of `pursuit_no_optimal_trajectory` for `C^1` unit-speed trajectories
`(x, y)` on `[0, ∞)` with `x(0) = y(0) = 0` and `x(t) → 1` as `t → +∞`. -/
theorem pursuit_no_optimal_trajectory_asymptotic {x y : ℝ → ℝ}
    (hx_cd : ContDiffOn ℝ 1 x (Ici 0)) (hy_cd : ContDiffOn ℝ 1 y (Ici 0))
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hlim : Tendsto x atTop (nhds 1))
    (hspeed : ∀ t ∈ Ioi (0 : ℝ), deriv x t ^ 2 + deriv y t ^ 2 = 1) :
    MonotoneOn (fun t : ℝ ↦ t - y t) (Ici 0) ∧
      ∃ t₀ > 0, 0 < t₀ - y t₀ ∧
        (∀ t ≥ t₀, t₀ - y t₀ ≤ dist (planePt (x t) (y t)) (planePt 1 t)) ∧
        (∃ k : ℝ, 0 ≤ k ∧ lineVerticalSeparation k < t₀ - y t₀) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)))
  let t₁ : ℝ := max N 1
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hxt₁_gt : (1 : ℝ) / 2 < x t₁ := hN t₁ (le_max_left N 1)
  have hxt₁_ne : x t₁ ≠ 0 := by linarith
  exact pursuit_no_optimal_trajectory.2 hx_cd hy_cd hx0 hy0 ⟨t₁, ht₁_pos, hxt₁_ne⟩ hspeed

/-- Bouguer's classical pursuit curve (1732):
`y(x) = (1 - x)^2 / 4 - ln(1 - x) / 2 - 1 / 4` for `0 ≤ x < 1`. -/
@[expose] noncomputable def bouguerPursuitY (x : ℝ) : ℝ :=
  (1 - x) ^ 2 / 4 - Real.log (1 - x) / 2 - 1 / 4

lemma bouguerPursuitY_def (x : ℝ) :
    bouguerPursuitY x = (1 - x) ^ 2 / 4 - Real.log (1 - x) / 2 - 1 / 4 :=
  rfl

private lemma hasDerivAt_bouguerPursuitY {t : ℝ} (ht : t < 1) :
    HasDerivAt bouguerPursuitY ((1 - (1 - t) ^ 2) / (2 * (1 - t))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hsq : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2 / 4) (2 * (1 - t) ^ (2 - 1) * (-1) / 4) t :=
    (h1.pow 2).div_const 4
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u) / 2) ((-1) / (1 - t) / 2) t :=
    (h1.log h1t.ne').div_const 2
  change HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2 / 4 - Real.log (1 - u) / 2 - 1 / 4) _ t
  convert (hsq.sub hlog).sub_const (1 / 4 : ℝ) using 1
  field_simp [h1t.ne']
  ring

/-- Initial conditions `y(0) = 0` and `y'(0) = 0` for Bouguer's pursuit curve. -/
theorem bouguerPursuit_initial :
    bouguerPursuitY 0 = 0 ∧ deriv bouguerPursuitY 0 = 0 := by
  have h0 : bouguerPursuitY 0 = 0 := by
    unfold bouguerPursuitY
    norm_num
  have hd : HasDerivAt bouguerPursuitY (-(1 - (0 : ℝ)) / 2 + 1 / (2 * (1 - 0))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / 4) (2 * (1 - 0) ^ (2 - 1) * (-1) / 4) 0 :=
      (h1.pow 2).div_const 4
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) / 2) ((-1) / (1 - 0) / 2) 0 :=
      (h1.log (by norm_num)).div_const 2
    change HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / 4 - Real.log (1 - t) / 2 - 1 / 4) _ 0
    convert (hsq.sub hlog).sub_const (1 / 4 : ℝ) using 1
    norm_num
  refine ⟨h0, ?_⟩
  rw [hd.deriv]
  norm_num

/-- Bouguer's pursuit curve satisfies `√(1 + (y')^2) = (1 - x) y''` on `(0, 1)`. -/
theorem bouguerPursuit_ODE {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt (1 + deriv bouguerPursuitY x ^ 2) =
      (1 - x) * deriv (deriv bouguerPursuitY) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hd1_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt bouguerPursuitY ((1 - (1 - u) ^ 2) / (2 * (1 - u))) u := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / 4) (2 * (1 - u) ^ (2 - 1) * (-1) / 4) u :=
      (h1.pow 2).div_const 4
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) / 2) ((-1) / (1 - u) / 2) u :=
      (h1.log h1u.ne').div_const 2
    change HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / 4 - Real.log (1 - t) / 2 - 1 / 4) _ u
    convert (hsq.sub hlog).sub_const (1 / 4 : ℝ) using 1
    field_simp [h1u.ne']
    ring
  have hev : deriv bouguerPursuitY =ᶠ[nhds x]
      fun u ↦ (1 - (1 - u) ^ 2) / (2 * (1 - u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with u hu
    exact (hd1_eq u hu).deriv
  have hd2 : HasDerivAt (fun u ↦ (1 - (1 - u) ^ 2) / (2 * (1 - u)))
      ((1 + (1 - x) ^ 2) / (2 * (1 - x) ^ 2)) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hnum : HasDerivAt (fun u : ℝ ↦ 1 - (1 - u) ^ 2)
        (0 - 2 * (1 - x) ^ (2 - 1) * (-1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (h1.pow 2)
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u)) (2 * (-1)) x :=
      h1.const_mul 2
    change HasDerivAt (fun u : ℝ ↦ (1 - (1 - u) ^ 2) / (2 * (1 - u))) _ x
    convert hnum.div hden (by positivity) using 1
    field_simp [h1x.ne']
    ring
  rw [(hd1_eq x ⟨hx0, hx1⟩).deriv, (hd2.congr_of_eventuallyEq hev).deriv]
  have hid : 1 + ((1 - (1 - x) ^ 2) / (2 * (1 - x))) ^ 2 =
      ((1 + (1 - x) ^ 2) / (2 * (1 - x))) ^ 2 := by
    field_simp [h1x.ne']
    ring
  rw [hid, Real.sqrt_sq (by positivity)]
  field_simp [h1x.ne']

/-- Arc-length identity along Bouguer's pursuit curve for `x ∈ [0, 1)`:
`∫_0^x √(1 + y'(t)^2) dt = y(x) + (1 - x) y'(x)`, showing that the arc length traveled by the
pursuer from `O(0, 0)` to `P(x, y(x))` equals the `y`-coordinate of the evader `Q` on `x = 1`
where the tangent at `P` meets `x = 1`. -/
theorem bouguerPursuit_arcLength {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, Real.sqrt (1 + deriv bouguerPursuitY t ^ 2) =
      bouguerPursuitY x + (1 - x) * deriv bouguerPursuitY x := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x < 1 := hx.2
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  let F : ℝ → ℝ := fun t ↦ 1 / 4 - (1 - t) ^ 2 / 4 - Real.log (1 - t) / 2
  let g : ℝ → ℝ := fun t ↦ (1 + (1 - t) ^ 2) / (2 * (1 - t))
  have hintegrand_eq : ∀ t ∈ Icc (0 : ℝ) x,
      Real.sqrt (1 + deriv bouguerPursuitY t ^ 2) = g t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    rw [(hasDerivAt_bouguerPursuitY ht1).deriv]
    have hid : 1 + ((1 - (1 - t) ^ 2) / (2 * (1 - t))) ^ 2 = g t ^ 2 := by
      dsimp only [g]
      field_simp [h1t.ne']
      ring
    rw [hid, Real.sqrt_sq (by dsimp only [g]; positivity)]
  have hd : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt F (Real.sqrt (1 + deriv bouguerPursuitY t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hx0] at ht
    rw [hintegrand_eq t ht]
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hsq : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2 / 4)
        (2 * (1 - t) ^ (2 - 1) * (-1) / 4) t :=
      (h1.pow 2).div_const 4
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u) / 2) ((-1) / (1 - t) / 2) t :=
      (h1.log h1t.ne').div_const 2
    have hF : HasDerivAt F
        (0 - 2 * (1 - t) ^ (2 - 1) * (-1) / 4 - (-1) / (1 - t) / 2) t :=
      ((hasDerivAt_const t (1 / 4 : ℝ)).sub hsq).sub hlog
    refine hF.congr_deriv ?_
    dsimp only [g]
    field_simp [h1t.ne']
    ring
  have hg_cont : ContinuousOn g (Icc 0 x) := by
    refine ContinuousOn.div
      (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).pow 2))
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 hx1)
    positivity
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt (1 + deriv bouguerPursuitY t ^ 2)) volume 0 x :=
    (hg_cont.congr hintegrand_eq).intervalIntegrable_of_Icc hx0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    norm_num
  rw [hF0, sub_zero, (hasDerivAt_bouguerPursuitY hx1).deriv, bouguerPursuitY_def]
  dsimp only [F]
  field_simp [h1x.ne']
  ring

/-- Along Bouguer's pursuit curve, the distance from `P(x, y(x))` to the tangent intercept
`Q(1, y(x) + (1 - x) y'(x))` on `x = 1` is `|PQ| = 1 / 2 + (1 - x)^2 / 2`, and approaches
`1 / 2` as `x → 1⁻`. -/
theorem bouguerPursuit_dist_and_tendsto :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      dist (planePt x (bouguerPursuitY x))
        (planePt 1 (bouguerPursuitY x + (1 - x) * deriv bouguerPursuitY x)) =
        1 / 2 + (1 - x) ^ 2 / 2) ∧
    Tendsto (fun x ↦ dist (planePt x (bouguerPursuitY x))
        (planePt 1 (bouguerPursuitY x + (1 - x) * deriv bouguerPursuitY x)))
      (nhdsWithin 1 (Iio 1)) (nhds (1 / 2)) := by
  have hdist : ∀ x ∈ Ioo (0 : ℝ) 1,
      dist (planePt x (bouguerPursuitY x))
        (planePt 1 (bouguerPursuitY x + (1 - x) * deriv bouguerPursuitY x)) =
        1 / 2 + (1 - x) ^ 2 / 2 := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hd : HasDerivAt bouguerPursuitY ((1 - (1 - x) ^ 2) / (2 * (1 - x))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hsq : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / 4) (2 * (1 - x) ^ (2 - 1) * (-1) / 4) x :=
        (h1.pow 2).div_const 4
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) / 2) ((-1) / (1 - x) / 2) x :=
        (h1.log h1x.ne').div_const 2
      change HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / 4 - Real.log (1 - t) / 2 - 1 / 4) _ x
      convert (hsq.sub hlog).sub_const (1 / 4 : ℝ) using 1
      field_simp [h1x.ne']
      ring
    rw [dist_planePt, hd.deriv]
    have hsq : (x - 1) ^ 2 +
        (bouguerPursuitY x -
          (bouguerPursuitY x + (1 - x) * ((1 - (1 - x) ^ 2) / (2 * (1 - x))))) ^ 2 =
        (1 / 2 + (1 - x) ^ 2 / 2) ^ 2 := by
      field_simp [h1x.ne']
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  refine ⟨hdist, ?_⟩
  have hlim : Tendsto (fun x : ℝ ↦ 1 / 2 + (1 - x) ^ 2 / 2)
      (nhdsWithin 1 (Iio 1)) (nhds (1 / 2)) := by
    have hc : Continuous (fun x : ℝ ↦ 1 / 2 + (1 - x) ^ 2 / 2) := by continuity
    have h0 : (1 : ℝ) / 2 + (1 - (1 : ℝ)) ^ 2 / 2 = 1 / 2 := by norm_num
    convert (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  exact (hdist x hx).symm

private lemma unit_speed_chord_le {x y : ℝ → ℝ} {T a b : ℝ}
    (hx_cd : ContDiffOn ℝ 1 x (Icc 0 T)) (hy_cd : ContDiffOn ℝ 1 y (Icc 0 T))
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) T, deriv x t ^ 2 + deriv y t ^ 2 = 1) :
    dist (planePt (x a) (y a)) (planePt (x b) (y b)) ≤ b - a := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt; · simp
  have hT : 0 < T := by linarith
  set dx := x b - x a; set dy := y b - y a; set r := Real.sqrt (dx ^ 2 + dy ^ 2)
  rw [dist_planePt, show Real.sqrt ((x a - x b) ^ 2 + (y a - y b) ^ 2) = r by
    dsimp [r, dx, dy]; ring_nf]
  rcases eq_or_ne r 0 with hr0 | hr_ne; · rw [hr0]; linarith
  have hr_sq : r ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
  set c := dx / r; set s := dy / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp [c, s]; field_simp [hr_ne]; linarith [hr_sq]
  have hr_eq : c * dx + s * dy = r := by dsimp [c, s]; field_simp [hr_ne]; linarith [hr_sq]
  have hi : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Icc 0 T) →
      IntervalIntegrable (derivWithin f (Icc 0 T)) volume a b := fun hf ↦
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).mono
      (Icc_subset_Icc ha0 hbT)).intervalIntegrable_of_Icc hab
  have hd : ∀ (f : ℝ → ℝ), ContDiffOn ℝ 1 f (Icc 0 T) → ∀ t ∈ Ioo a b,
      HasDerivAt f (derivWithin f (Icc 0 T) t) t := fun f hf t ht ↦ by
    have hm := Icc_mem_nhds (ha0.trans_lt ht.1) (ht.2.trans_le hbT)
    rw [derivWithin_of_mem_nhds hm]
    exact ((hf.differentiableOn one_ne_zero).differentiableAt hm).hasDerivAt
  have hint : ∫ t in a..b, (c * derivWithin x (Icc 0 T) t + s * derivWithin y (Icc 0 T) t) = r := by
    rw [intervalIntegral.integral_add ((hi hx_cd).const_mul c) ((hi hy_cd).const_mul s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hx_cd.continuousOn.mono
        (Icc_subset_Icc ha0 hbT)) (hd x hx_cd) (hi hx_cd),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hy_cd.continuousOn.mono
        (Icc_subset_Icc ha0 hbT)) (hd y hy_cd) (hi hy_cd), hr_eq]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (g := fun _ : ℝ ↦ (1 : ℝ)) hab
    (((hi hx_cd).const_mul c).add ((hi hy_cd).const_mul s)) intervalIntegrable_const fun t ht ↦ by
      have hm := Icc_mem_nhds (ha0.trans_lt ht.1) (ht.2.trans_le hbT)
      have hid : (c * deriv x t + s * deriv y t) ^ 2 + (c * deriv y t - s * deriv x t) ^ 2 =
          (c ^ 2 + s ^ 2) * (deriv x t ^ 2 + deriv y t ^ 2) := by ring
      rw [hcs, hspeed t ⟨ha0.trans_lt ht.1, ht.2.trans_le hbT⟩, mul_one] at hid
      rw [derivWithin_of_mem_nhds hm, derivWithin_of_mem_nhds hm]
      nlinarith [sq_nonneg (c * deriv y t - s * deriv x t)]
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono; exact hmono

private lemma unit_speed_curved_chord_lt {x y : ℝ → ℝ} {T t₁ t₂ : ℝ}
    (hx_cd : ContDiffOn ℝ 1 x (Icc 0 T)) (hy_cd : ContDiffOn ℝ 1 y (Icc 0 T))
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) T, deriv x t ^ 2 + deriv y t ^ 2 = 1)
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂T : t₂ ≤ T)
    (hcurved : ¬Collinear ℝ ((fun t : ℝ ↦ planePt (x t) (y t)) '' Icc t₁ t₂)) :
    dist (planePt (x t₁) (y t₁)) (planePt (x t₂) (y t₂)) < t₂ - t₁ := by
  let P : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planePt (x t) (y t)
  by_cases hPeq : P t₁ = P t₂
  · change dist (P t₁) (P t₂) < t₂ - t₁; rw [hPeq, dist_self]; linarith
  obtain ⟨t₀, ht₀, hnotcol⟩ : ∃ t₀ ∈ Icc t₁ t₂, ¬Collinear ℝ ({P t₁, P t₀, P t₂} : Set _) := by
    by_contra hall; push Not at hall; apply hcurved
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨P t₁, P t₂ -ᵥ P t₁, fun _ ⟨t₀, ht₀, hp⟩ ↦ ?_⟩; subst hp
    obtain ⟨q₀, w, hw⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp (hall t₀ ht₀)
    obtain ⟨r₁, hr₁⟩ := hw (P t₁) (by simp); obtain ⟨r₀, hr₀⟩ := hw (P t₀) (by simp)
    obtain ⟨r₂, hr₂⟩ := hw (P t₂) (by simp)
    have h21 : P t₂ -ᵥ P t₁ = (r₂ - r₁) • w := by
      rw [hr₂, hr₁, vadd_vsub_vadd_cancel_right, sub_smul]
    have h01 : P t₀ -ᵥ P t₁ = (r₀ - r₁) • w := by
      rw [hr₀, hr₁, vadd_vsub_vadd_cancel_right, sub_smul]
    exact ⟨(r₀ - r₁) / (r₂ - r₁), by
      rw [eq_vadd_iff_vsub_eq, h01, h21, smul_smul, div_mul_cancel₀ _ fun h0 ↦
        hPeq (by rw [h0, zero_smul, vsub_eq_zero_iff_eq] at h21; exact h21.symm)]⟩
  linarith [dist_lt_dist_add_dist_iff.mpr (mt Wbtw.collinear hnotcol),
    unit_speed_chord_le hx_cd hy_cd ht₁0 ht₀.1 (ht₀.2.trans ht₂T) hspeed,
    unit_speed_chord_le hx_cd hy_cd (ht₁0.trans ht₀.1) ht₀.2 ht₂T hspeed]

private noncomputable def replaceArcCoord (f : ℝ → ℝ) (t₁ t₂ d t : ℝ) : ℝ :=
  if t ≤ t₁ then f t else if t ≤ t₁ + d then f t₁ + ((t - t₁) / d) * (f t₂ - f t₁)
  else f (t + ((t₂ - t₁) - d))

private lemma replaceArcCoord_spec (f : ℝ → ℝ) {t₁ t₂ d T' : ℝ}
    (hf : ContDiff ℝ 1 f) (hd : 0 ≤ d) (hdeq : d = 0 → f t₂ = f t₁) :
    Continuous (replaceArcCoord f t₁ t₂ d) ∧
    (∀ t, t₁ + d ≤ t → replaceArcCoord f t₁ t₂ d t = f (t + ((t₂ - t₁) - d))) ∧
    ContDiffOn ℝ 1 (replaceArcCoord f t₁ t₂ d) (Icc 0 t₁) ∧
    ContDiffOn ℝ 1 (replaceArcCoord f t₁ t₂ d) (Icc t₁ (t₁ + d)) ∧
    ContDiffOn ℝ 1 (replaceArcCoord f t₁ t₂ d) (Icc (t₁ + d) T') ∧
    (∀ t, (t < t₁ → HasDerivAt (replaceArcCoord f t₁ t₂ d) (deriv f t) t) ∧
      (t₁ < t → t < t₁ + d → HasDerivAt (replaceArcCoord f t₁ t₂ d) ((f t₂ - f t₁) / d) t) ∧
      (t₁ + d < t → HasDerivAt (replaceArcCoord f t₁ t₂ d)
        (deriv f (t + ((t₂ - t₁) - d))) t)) := by
  have hmid : ∀ t ∈ Icc t₁ (t₁ + d),
      replaceArcCoord f t₁ t₂ d t = f t₁ + ((t - t₁) / d) * (f t₂ - f t₁) := fun t ht ↦ by
    dsimp [replaceArcCoord]
    split_ifs with h1 h2 <;> [rw [le_antisymm h1 ht.1]; rfl; linarith [ht.2]]; simp
  have hright : ∀ t, t₁ + d ≤ t →
      replaceArcCoord f t₁ t₂ d t = f (t + ((t₂ - t₁) - d)) := fun t ht ↦ by
    dsimp [replaceArcCoord]; split_ifs with h1 h2
    · rw [show t = t₁ by linarith, show d = 0 by linarith, sub_zero, add_sub_cancel,
        hdeq (by linarith)]
    · rw [le_antisymm h2 ht, add_sub_cancel_left, div_self (fun hd0 ↦ h1 (by linarith)), one_mul,
        show t₁ + d + (t₂ - t₁ - d) = t₂ by ring]; ring
    · rfl
  have hcont : Continuous (replaceArcCoord f t₁ t₂ d) := Continuous.if_le hf.continuous
    (Continuous.if_le (by fun_prop) (hf.continuous.comp (continuous_id.add continuous_const))
      continuous_id continuous_const fun t ht ↦ by
        rcases eq_or_ne d 0 with rfl | hd_ne
        · rw [ht, add_zero, sub_zero, add_sub_cancel, hdeq rfl]; simp
        · rw [ht, add_sub_cancel_left, div_self hd_ne, one_mul,
            show t₁ + d + (t₂ - t₁ - d) = t₂ by ring]; ring)
    continuous_id continuous_const fun t ht ↦ by
      split_ifs <;> [rw [ht, sub_self, zero_div, zero_mul, add_zero]; linarith]
  have hdiff := hf.differentiable one_ne_zero
  refine ⟨hcont, hright, hf.contDiffOn.congr fun t ht ↦ by simp [replaceArcCoord, ht.2],
    (contDiff_const.add (((contDiff_id.sub contDiff_const).div_const d).mul
      contDiff_const)).contDiffOn.congr hmid,
    (hf.comp (contDiff_id.add contDiff_const)).contDiffOn.congr fun _ ht ↦ hright _ ht.1,
    fun t ↦ ⟨fun h ↦ (hdiff t).hasDerivAt.congr_of_eventuallyEq <| by
        filter_upwards [Iio_mem_nhds h] with s hs; simp [replaceArcCoord, hs.le],
      fun h1 h2 ↦ (by
        convert (hasDerivAt_const t (f t₁)).fun_add ((((hasDerivAt_id' t).sub_const t₁).div_const
          d).mul_const (f t₂ - f t₁)) using 1; ring :
        HasDerivAt (fun s ↦ f t₁ + ((s - t₁) / d) * (f t₂ - f t₁)) ((f t₂ - f t₁) / d) t
      ).congr_of_eventuallyEq <|
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) fun s hs ↦ hmid s ⟨hs.1.le, hs.2.le⟩,
      fun h ↦ by
        have h0 := (hdiff _).hasDerivAt.comp t ((hasDerivAt_id' t).add_const ((t₂ - t₁) - d))
        rw [mul_one] at h0
        exact h0.congr_of_eventuallyEq <| Filter.Eventually.mono (Ioi_mem_nhds h)
          fun s (hs : t₁ + d < s) ↦ by dsimp [replaceArcCoord]; split_ifs <;> linarith⟩⟩

/-- **Curve-shortening improvement** (`untitled-2.tex:226`): replacing a non-collinear sub-arc on
`[t₁, t₂] ⊆ [0, T]` by its straight chord gives `T' - y' T' < T - y T` and `|P' Q'| < |P Q|`. -/
theorem pursuit_replace_curved_arc_improves {x y : ℝ → ℝ} {T t₁ t₂ : ℝ}
    (hT : 0 < T) (hx_cd : ContDiff ℝ 1 x) (hy_cd : ContDiff ℝ 1 y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hxT : x T = 1)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, deriv x t ^ 2 + deriv y t ^ 2 = 1)
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂T : t₂ ≤ T)
    (hcurved : ¬Collinear ℝ ((fun t : ℝ ↦ planePt (x t) (y t)) '' Icc t₁ t₂)) :
    let d : ℝ := dist (planePt (x t₁) (y t₁)) (planePt (x t₂) (y t₂))
    let T' : ℝ := T - ((t₂ - t₁) - d)
    d < t₂ - t₁ ∧ 0 < T' ∧ T' < T ∧
    ∃ x' y' : ℝ → ℝ,
      Continuous x' ∧ Continuous y' ∧ x' 0 = 0 ∧ y' 0 = 0 ∧ x' T' = 1 ∧ y' T' = y T ∧
      ContDiffOn ℝ 1 x' (Icc 0 t₁) ∧ ContDiffOn ℝ 1 y' (Icc 0 t₁) ∧
      ContDiffOn ℝ 1 x' (Icc t₁ (t₁ + d)) ∧ ContDiffOn ℝ 1 y' (Icc t₁ (t₁ + d)) ∧
      ContDiffOn ℝ 1 x' (Icc (t₁ + d) T') ∧ ContDiffOn ℝ 1 y' (Icc (t₁ + d) T') ∧
      (∀ t ∈ Ioo (0 : ℝ) T', t ≠ t₁ → t ≠ t₁ + d →
        DifferentiableAt ℝ x' t ∧ DifferentiableAt ℝ y' t ∧
          deriv x' t ^ 2 + deriv y' t ^ 2 = 1) ∧
      T' - y T < T - y T ∧ T' - y' T' < T - y T ∧
      dist (planePt (x' T') (y' T')) (planePt 1 T') <
        dist (planePt (x T) (y T)) (planePt 1 T) := by
  intro d T'
  have hd_lt := unit_speed_curved_chord_lt hx_cd.contDiffOn hy_cd.contDiffOn
    (fun t ht ↦ hspeed t ⟨ht.1.le, ht.2.le⟩) ht₁0 ht₁₂ ht₂T hcurved
  have hd0 : 0 ≤ d := dist_nonneg
  have hd_zero_imp : d = 0 → x t₂ = x t₁ ∧ y t₂ = y t₁ := fun h ↦
    let p := dist_eq_zero.mp h; ⟨(congrArg (fun q ↦ q 0) p).symm, (congrArg (fun q ↦ q 1) p).symm⟩
  have hT'_pos : 0 < T' := lt_of_le_of_ne (by dsimp [T']; linarith) fun h0 ↦ by
    have hx_eq := (hd_zero_imp (by dsimp [T'] at h0; linarith)).1
    rw [show t₁ = 0 by dsimp [T'] at h0; linarith,
      show t₂ = T by dsimp [T'] at h0; linarith, hx0, hxT] at hx_eq; norm_num at hx_eq
  let x' := replaceArcCoord x t₁ t₂ d; let y' := replaceArcCoord y t₁ t₂ d
  obtain ⟨hx'c, hx'r, hx'1, hx'2, hx'3, hx'd⟩ :=
    replaceArcCoord_spec x (T' := T') hx_cd hd0 (fun h ↦ (hd_zero_imp h).1)
  obtain ⟨hy'c, hy'r, hy'1, hy'2, hy'3, hy'd⟩ :=
    replaceArcCoord_spec y (T' := T') hy_cd hd0 (fun h ↦ (hd_zero_imp h).2)
  have hsum : T' + ((t₂ - t₁) - d) = T := by dsimp [T']; ring
  have hx'T' : x' T' = 1 := by dsimp [x']; rw [hx'r T' (by dsimp [T']; linarith), hsum, hxT]
  have hy'T' : y' T' = y T := by dsimp [y']; rw [hy'r T' (by dsimp [T']; linarith), hsum]
  have hunit : ∀ t ∈ Ioo (0 : ℝ) T', t ≠ t₁ → t ≠ t₁ + d →
      DifferentiableAt ℝ x' t ∧ DifferentiableAt ℝ y' t ∧
        deriv x' t ^ 2 + deriv y' t ^ 2 = 1 := fun t ht hne1 hne2 ↦ by
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hx := (hx'd t).1 hlt1; have hy := (hy'd t).1 hlt1
      exact ⟨hx.differentiableAt, hy.differentiableAt, by
        rw [hx.deriv, hy.deriv]; exact hspeed t ⟨ht.1.le, (hlt1.le.trans ht₁₂.le).trans ht₂T⟩⟩
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · have hx := (hx'd t).2.1 hgt1 hlt2; have hy := (hy'd t).2.1 hgt1 hlt2
        refine ⟨hx.differentiableAt, hy.differentiableAt, ?_⟩; rw [hx.deriv, hy.deriv]
        have hsq : d ^ 2 = (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 := by
          dsimp [d]; rw [dist_planePt, Real.sq_sqrt (by positivity)]
        field_simp [(by linarith : 0 < d).ne']; linarith [hsq]
      · exact ⟨((hx'd t).2.2 hgt2).differentiableAt, ((hy'd t).2.2 hgt2).differentiableAt, by
          rw [((hx'd t).2.2 hgt2).deriv, ((hy'd t).2.2 hgt2).deriv]
          exact hspeed (t + ((t₂ - t₁) - d)) ⟨by linarith, by dsimp [T'] at ht; linarith [ht.2]⟩⟩
  obtain ⟨hmono, hgap_pos, _⟩ :=
    pursuit_vertical_gap_monotone_and_pos hT hx_cd hy_cd hx0 hy0 hxT hspeed
  have hy_T'_nonneg : 0 ≤ T' - y' T' := by
    have hdy : y t₂ - y t₁ ≤ d := ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans <| by
      dsimp [d]; rw [← Real.sqrt_sq_eq_abs, dist_planePt]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    rw [hy'T']; dsimp [T']; linarith [hy0, hmono ⟨le_rfl, hT.le⟩ ⟨ht₁0, ht₁₂.le.trans ht₂T⟩ ht₁0,
      hmono ⟨ht₁0.trans ht₁₂.le, ht₂T⟩ ⟨hT.le, le_rfl⟩ ht₂T]
  have hdist_lt : dist (planePt (x' T') (y' T')) (planePt 1 T') <
      dist (planePt (x T) (y T)) (planePt 1 T) := by
    rw [hx'T', hxT, dist_planePt, dist_planePt,
      show (1 - 1 : ℝ) ^ 2 + (y' T' - T') ^ 2 = (T' - y' T') ^ 2 by ring,
      show (1 - 1 : ℝ) ^ 2 + (y T - T) ^ 2 = (T - y T) ^ 2 by ring,
      Real.sqrt_sq hy_T'_nonneg, Real.sqrt_sq hgap_pos.le, hy'T']; linarith
  exact ⟨hd_lt, hT'_pos, by dsimp [T']; linarith, x', y', hx'c, hy'c,
    by simp [x', replaceArcCoord, ht₁0, hx0], by simp [y', replaceArcCoord, ht₁0, hy0], hx'T',
    hy'T', hx'1, hy'1, hx'2, hy'2, hx'3, hy'3, hunit, by dsimp [T']; linarith,
    by rw [hy'T']; dsimp [T']; linarith, hdist_lt⟩

/-- Non-vacuity witness for `pursuit_replace_curved_arc_improves` (`x = sin`, `y = 1 - cos`). -/
theorem pursuit_replace_curved_arc_witness :
    ∃ (x y : ℝ → ℝ) (T t₁ t₂ : ℝ),
      0 < T ∧ ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧ x 0 = 0 ∧ y 0 = 0 ∧ x T = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) T, deriv x t ^ 2 + deriv y t ^ 2 = 1) ∧
      0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ T ∧
      ¬Collinear ℝ ((fun t : ℝ ↦ planePt (x t) (y t)) '' Icc t₁ t₂) := by
  let x : ℝ → ℝ := Real.sin; let y : ℝ → ℝ := fun t ↦ 1 - Real.cos t
  let T : ℝ := Real.pi / 2; have hTpos : 0 < T := div_pos Real.pi_pos zero_lt_two
  refine ⟨x, y, T, 0, T, hTpos, Real.contDiff_sin, contDiff_const.sub Real.contDiff_cos,
    Real.sin_zero, by simp [y], Real.sin_pi_div_two, fun t _ ↦ ?_, le_rfl, hTpos, le_rfl, ?_⟩
  · rw [(Real.hasDerivAt_sin t).deriv, ((hasDerivAt_const t (1 : ℝ)).fun_sub
      (Real.hasDerivAt_cos t)).deriv, zero_sub, neg_neg, Real.cos_sq_add_sin_sq]
  · intro hcol
    obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
    obtain ⟨r₀, hr₀⟩ := hv _ ⟨0, ⟨le_rfl, hTpos.le⟩, rfl⟩
    obtain ⟨r₆, hr₆⟩ := hv _ ⟨Real.pi / 6, ⟨by positivity, by dsimp [T]; linarith [Real.pi_pos]⟩,
      rfl⟩
    obtain ⟨r₂, hr₂⟩ := hv _ ⟨T, ⟨hTpos.le, le_rfl⟩, rfl⟩
    have h0 := congrArg (fun p ↦ p 0 - p 1) hr₀; have h6 := congrArg (fun p ↦ p 0 - p 1) hr₆
    have h2 := congrArg (fun p ↦ p 0 - p 1) hr₂
    have h00 := congrArg (fun p ↦ p 0) hr₀; have h20 := congrArg (fun p ↦ p 0) hr₂
    simp only [planePt_apply_zero, planePt_apply_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, vadd_eq_add, x, y, T, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_pi_div_six, Real.cos_pi_div_six] at h0 h6 h2 h00 h20
    have hr20 : r₂ - r₀ ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h] at h20; linarith
    have hv01 : v 0 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      rw [show (r₂ - r₀) * (v 0 - v 1) = (r₂ * v 0 + p₀ 0 - (r₂ * v 1 + p₀ 1)) -
        (r₀ * v 0 + p₀ 0 - (r₀ * v 1 + p₀ 1)) by ring, ← h2, ← h0]; ring)).resolve_left hr20)
    rw [hv01] at h6 h0
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 3 = 1 by linarith]

/-- **Existence of a curved arc under the barrier `x = 1`** (`untitled-2.tex:226`):
any `C^1` unit-speed trajectory `(x, y)` on `[0, ∞)` starting at `(0, 0)` with `x(t) ≤ 1` and
`x(t) → 1` as `t → +∞` must contain a non-collinear initial arc `[0, t₂]` (`t₂ > 0`). -/
theorem pursuit_curved_arc_exists_of_barrier {x y : ℝ → ℝ}
    (hx_cd : ContDiffOn ℝ 1 x (Ici 0)) (hy_cd : ContDiffOn ℝ 1 y (Ici 0))
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hbarrier : ∀ t ≥ 0, x t ≤ 1) (hlim : Tendsto x atTop (nhds 1))
    (hspeed : ∀ t ∈ Ioi (0 : ℝ), deriv x t ^ 2 + deriv y t ^ 2 = 1) :
    ∃ t₂ > 0, ¬Collinear ℝ ((fun t : ℝ ↦ planePt (x t) (y t)) '' Icc 0 t₂) := by
  by_contra hcol; push Not at hcol
  let P : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planePt (x t) (y t)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let t₀ := max N 1; have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hxt₀ : 0 < x t₀ := hN t₀ (le_max_left N 1)
  let r := Real.sqrt (x t₀ ^ 2 + y t₀ ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let u₀ := x t₀ / r; let u₁ := y t₀ / r; have hu0_pos : 0 < u₀ := div_pos hxt₀ hr_pos
  have hu_sq : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    dsimp [u₀, u₁]; field_simp [hr_pos.ne']; rw [Real.sq_sqrt (by positivity)]
  have hcross : ∀ t ≥ 0, x t * u₁ = y t * u₀ := fun t ht ↦ by
    have hT : 0 < max t t₀ := lt_of_lt_of_le ht₀_pos (le_max_right t t₀)
    obtain ⟨q₀, w, hw⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp (hcol (max t t₀) hT)
    obtain ⟨r₀, hr₀⟩ := hw (P 0) ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩
    obtain ⟨r₁, hr₁⟩ := hw (P t₀) ⟨t₀, ⟨ht₀_pos.le, le_max_right t t₀⟩, rfl⟩
    obtain ⟨rt, hrt⟩ := hw (P t) ⟨t, ⟨ht, le_max_left t t₀⟩, rfl⟩
    have hc : ∀ {a k}, P a = k • w +ᵥ q₀ → x a = k * w 0 + q₀ 0 ∧ y a = k * w 1 + q₀ 1 := fun h ↦
      ⟨by simpa [P] using congrArg (fun q ↦ q 0) h, by simpa [P] using congrArg (fun q ↦ q 1) h⟩
    obtain ⟨hx0', hy0'⟩ := hc hr₀; obtain ⟨hx1', hy1'⟩ := hc hr₁; obtain ⟨hxt', hyt'⟩ := hc hrt
    rw [hx0] at hx0'; rw [hy0] at hy0'; dsimp [u₀, u₁]; field_simp [hr_pos.ne']
    rw [hxt', hy1', hyt', hx1', show q₀ 0 = -(r₀ * w 0) by linarith,
      show q₀ 1 = -(r₀ * w 1) by linarith]; ring
  let s : ℝ → ℝ := fun t ↦ x t * u₀ + y t * u₁
  have hs_cd : ContDiffOn ℝ 1 s (Ici 0) :=
    (hx_cd.mul contDiffOn_const).add (hy_cd.mul contDiffOn_const)
  have hx_eq : ∀ t ≥ 0, x t = s t * u₀ := fun t ht ↦ by
    have h := hcross t ht; dsimp [s]; linear_combination -x t * hu_sq + u₁ * h
  have hy_eq : ∀ t ≥ 0, y t = s t * u₁ := fun t ht ↦ by
    have h := hcross t ht; dsimp [s]; linear_combination -y t * hu_sq - u₀ * h
  have hs_sq : ∀ t ∈ Ioi (0 : ℝ), deriv s t ^ 2 = 1 := fun t ht ↦ by
    have hsp := hspeed t ht
    have hs_at := (hs_cd.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds ht)
    have hev (f : ℝ → ℝ) (c : ℝ) (hf : ∀ r ≥ 0, f r = s r * c) : deriv f t = deriv s t * c := by
      have h : f =ᶠ[nhds t] fun k ↦ s k * c :=
        Filter.Eventually.mono (Ioi_mem_nhds ht) fun k hk ↦ hf k hk.le
      rw [h.deriv_eq, (hs_at.hasDerivAt.mul_const c).deriv]
    rw [hev x u₀ hx_eq, hev y u₁ hy_eq] at hsp; nlinarith [hsp, hu_sq]
  have hs'_cont : ContinuousOn (deriv s) (Ioi 0) :=
    ((hs_cd.mono Ioi_subset_Ici_self).continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn
      le_rfl).congr fun _ ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
  have hs'_const : ∀ t ∈ Ioi (0 : ℝ), deriv s t = deriv s t₀ := fun t ht ↦ by
    by_contra hne
    have h0_mem : (0 : ℝ) ∈ uIcc (deriv s t₀) (deriv s t) := by
      rcases sq_eq_one_iff.mp (hs_sq t₀ ht₀_pos) with h0 | h0 <;>
        rcases sq_eq_one_iff.mp (hs_sq t ht) with h1 | h1 <;> simp_all [uIcc_of_le, uIcc_of_ge]
    have hsub : uIcc t₀ t ⊆ Ioi 0 := fun _ hr ↦ lt_of_lt_of_le (lt_min ht₀_pos ht) hr.1
    obtain ⟨k, hk, hk0⟩ := intermediate_value_uIcc (hs'_cont.mono hsub) h0_mem
    have hksq := hs_sq k (hsub hk); rw [hk0] at hksq; norm_num at hksq
  have hs_lin : ∀ σ, (∀ t ∈ Ioi (0 : ℝ), deriv s t = σ) → ∀ t > 0, s t = σ * t := fun σ hσ t ht ↦ by
    obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope (fun k ↦ s k - σ * k) (fun _ ↦ 0) ht
      ((hs_cd.continuousOn.sub (continuousOn_const.mul continuousOn_id)).mono Icc_subset_Ici_self)
      fun k hk ↦ by simpa [hσ k hk.1] using ((hs_cd.differentiableOn one_ne_zero).differentiableAt
        (Ici_mem_nhds hk.1)).hasDerivAt.fun_sub ((hasDerivAt_id k).const_mul σ)
    linarith [(div_eq_zero_iff.mp (by simpa [s, hx0, hy0] using h.symm)).resolve_right ht.ne']
  rcases sq_eq_one_iff.mp (hs_sq t₀ ht₀_pos) with h0 | h0
  · have ht : 0 < 2 / u₀ := div_pos zero_lt_two hu0_pos
    have h2 : x (2 / u₀) = 2 := by rw [hx_eq (2 / u₀) ht.le, hs_lin 1
      (fun t ht ↦ (hs'_const t ht).trans h0) (2 / u₀) ht, one_mul, div_mul_cancel₀ _ hu0_pos.ne']
    linarith [hbarrier (2 / u₀) ht.le]
  · have hst := hs_lin (-1) (fun t ht ↦ (hs'_const t ht).trans h0) t₀ ht₀_pos
    have hneg := hx_eq t₀ ht₀_pos.le; rw [hst] at hneg; nlinarith [hu0_pos, ht₀_pos, hxt₀]

/-- **Combined non-optimality under the barrier `x = 1`** (`untitled-2.tex:226`): a `C^1` unit-speed
curve `(x, y)` on `[0, ∞)` with `x 0 = y 0 = 0`, `x ≤ 1`, `x → 1` has a curved arc `[0, t₂]`
shorter than `t₂` by chord and is strictly beaten by a ray `y = k x`. -/
theorem pursuit_no_optimal_trajectory_of_barrier {x y : ℝ → ℝ}
    (hx_cd : ContDiffOn ℝ 1 x (Ici 0)) (hy_cd : ContDiffOn ℝ 1 y (Ici 0))
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hbarrier : ∀ t ≥ 0, x t ≤ 1) (hlim : Tendsto x atTop (nhds 1))
    (hspeed : ∀ t ∈ Ioi (0 : ℝ), deriv x t ^ 2 + deriv y t ^ 2 = 1) :
    (∃ t₂ > 0, ¬Collinear ℝ ((fun t : ℝ ↦ planePt (x t) (y t)) '' Icc 0 t₂) ∧
      dist (planePt (x 0) (y 0)) (planePt (x t₂) (y t₂)) < t₂) ∧
      MonotoneOn (fun t : ℝ ↦ t - y t) (Ici 0) ∧ ∃ t₀ > 0, 0 < t₀ - y t₀ ∧
        (∀ t ≥ t₀, t₀ - y t₀ ≤ dist (planePt (x t) (y t)) (planePt 1 t)) ∧
        (∃ k : ℝ, 0 ≤ k ∧ lineVerticalSeparation k < t₀ - y t₀) := by
  obtain ⟨t₂, ht₂, hcurved⟩ :=
    pursuit_curved_arc_exists_of_barrier hx_cd hy_cd hx0 hy0 hbarrier hlim hspeed
  have hchord : dist (planePt (x 0) (y 0)) (planePt (x t₂) (y t₂)) < t₂ := by
    simpa using unit_speed_curved_chord_lt (hx_cd.mono Icc_subset_Ici_self)
      (hy_cd.mono Icc_subset_Ici_self) (fun t ht ↦ hspeed t ht.1) le_rfl ht₂ le_rfl hcurved
  exact ⟨⟨t₂, ht₂, hcurved, hchord⟩,
    pursuit_no_optimal_trajectory_asymptotic hx_cd hy_cd hx0 hy0 hlim hspeed⟩

end Papers.arxiv_2305_07873
