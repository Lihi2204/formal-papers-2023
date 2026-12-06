module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning for Stochastic Nonlinear
   Systems in Uncertain Environments via Motion Primitives", arXiv:2303.01631 (v2),
   https://arxiv.org/abs/2303.01631. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2303_01631.MotionPrimitives
public import Papers.arxiv_2303_01631.RiskContour
public import Papers.arxiv_2303_01631.TubeVerification
public import Papers.arxiv_2303_01631.OnlinePlanning

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Uniform
import PaperLib.Optimization.SumOfSquares.GramMatrix
import Papers.arxiv_2303_01631.RiskBounds
import Papers.arxiv_2303_01631.TubeConstruction
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Continuous Uniform Uncertainty Moments and Section 4.1 Underwater Robot Experiment

This module formalizes the continuous uniform obstacle-uncertainty distribution
`Uniform[3/10, 4/10]` (`uniform34Measure`), its exact raw moments (`E[w^2] = 37/300`,
`E[w^4] = 781/50000`) and variance (`Var(w^2) = 23/56250`), and the Section 4.1 underwater robot
motion-planning experiment in a clustered uncertain environment from Han, Jasour, and Williams
(`arXiv:2303.01631v2`).

## Main declarations

- **Continuous uniform distribution `Uniform[3/10, 4/10]` moments**:
  `Papers.arxiv_2303_01631.uniform34Measure`,
  `Papers.arxiv_2303_01631.uniform34Measure_def`,
  `Papers.arxiv_2303_01631.isProbabilityMeasure_uniform34Measure`,
  `Papers.arxiv_2303_01631.integrable_uniform34_pow`,
  `Papers.arxiv_2303_01631.integral_uniform34_pow`,
  `Papers.arxiv_2303_01631.integral_uniform34_sq`,
  `Papers.arxiv_2303_01631.integral_uniform34_pow_four`,
  `Papers.arxiv_2303_01631.variance_uniform34_sq`.
- **Section 4.1 — Underwater robot in clustered environment**:
  `Papers.arxiv_2303_01631.underwaterClusterObstacle`,
  `Papers.arxiv_2303_01631.underwaterClusterObstacle_def`,
  `Papers.arxiv_2303_01631.evalObstaclePoly_underwaterClusterObstacle`,
  `Papers.arxiv_2303_01631.mem_obstacleSet_underwaterClusterObstacle_iff`,
  `Papers.arxiv_2303_01631.underwaterClusterObstacle_eq_ballObstaclePoly`,
  `Papers.arxiv_2303_01631.underwaterGoalRegion`,
  `Papers.arxiv_2303_01631.underwaterGoalRegion_def`,
  `Papers.arxiv_2303_01631.mem_underwaterGoalRegion_iff`,
  `Papers.arxiv_2303_01631.isClosed_underwaterGoalRegion`,
  `Papers.arxiv_2303_01631.measurableSet_underwaterGoalRegion`,
  `Papers.arxiv_2303_01631.piecewiseLinearPoint`,
  `Papers.arxiv_2303_01631.piecewiseLinearPoint_def`,
  `Papers.arxiv_2303_01631.piecewiseLinearPoint_node`,
  `Papers.arxiv_2303_01631.pathTrackingCost`,
  `Papers.arxiv_2303_01631.pathTrackingCost_def`,
  `Papers.arxiv_2303_01631.pathTrackingCost_nonneg`,
  `Papers.arxiv_2303_01631.pathTrackingCost_eq_zero_iff`,
  `Papers.arxiv_2303_01631.underwaterClusterObstacle_innerRiskContour_of_dist_sq_ge`,
  `Papers.arxiv_2303_01631.underwaterClusterObstacle_riskContour_of_dist_sq_ge`,
  `Papers.arxiv_2303_01631.exp1_risk_numbers`,
  `Papers.arxiv_2303_01631.exp1_underwater_endToEnd_witness`.

## Source correspondence

In `arXiv:2303.01631v2`, Section 4.1 (`sec/experiments.tex`, lines 16--45, Figure 3, Figure 4):
- Uncertain disc obstacle `(x - x_i)^2 + (y - y_i)^2 ≤ w^2` with `w ~ Uniform[0.3, 0.4]`:
  `uniform34Measure`, `underwaterClusterObstacle`,
  `underwaterClusterObstacle_innerRiskContour_of_dist_sq_ge`.
- Goal region `(x - 5.5)^2 + (y - 2)^2 ≤ 0.09^2`, piecewise-linear high-level reference path,
  and path-tracking objective: `underwaterGoalRegion`, `piecewiseLinearPoint`,
  `pathTrackingCost`.
- Planning-cycle risk bounds for `N₁ = 34` and `N₂ = 40` cycles (`Δ_o = 0.1`, `Δ_tube = 0.001`)
  and closed-loop witness: `exp1_risk_numbers`, `exp1_underwater_endToEnd_witness`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2303_01631

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

/-! ### 1. Continuous Uniform Distribution `Uniform[3/10, 4/10]` Moments -/

section Uniform34Moments

/-- Continuous uniform probability measure on `Set.Icc (3 / 10 : ℝ) (4 / 10)`. -/
@[nolint defsWithUnderscore]
noncomputable def uniform34Measure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (3 / 10 : ℝ) (4 / 10))

/-- Definitional unfolding of `uniform34Measure`. -/
theorem uniform34Measure_def :
    uniform34Measure = ProbabilityTheory.cond volume (Set.Icc (3 / 10 : ℝ) (4 / 10)) := by rfl

/-- `uniform34Measure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_uniform34Measure : IsProbabilityMeasure uniform34Measure := by
  rw [uniform34Measure_def]
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- Integrability of every natural power `w ^ k` under `uniform34Measure`. -/
theorem integrable_uniform34_pow (k : ℕ) :
    Integrable (fun w : ℝ ↦ w ^ k) uniform34Measure := by
  rw [uniform34Measure_def, ProbabilityTheory.cond, Real.volume_Icc]
  have hVolNe : ENNReal.ofReal ((4 / 10 : ℝ) - 3 / 10) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  exact (continuous_pow k).continuousOn.integrableOn_Icc.smul_measure
    (ENNReal.inv_ne_top.mpr hVolNe)

/-- Closed-form `k`th raw moment of `uniform34Measure`. -/
theorem integral_uniform34_pow (k : ℕ) :
    (∫ w : ℝ, w ^ k ∂uniform34Measure) =
      10 * (((4 / 10 : ℝ) ^ (k + 1) - (3 / 10 : ℝ) ^ (k + 1)) / (k + 1)) := by
  rw [uniform34Measure_def, ProbabilityTheory.cond, Real.volume_Icc, integral_smul_measure]
  have hba : (0 : ℝ) < 4 / 10 - 3 / 10 := by norm_num
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (3 / 10 : ℝ) ≤ 4 / 10), integral_pow,
    smul_eq_mul]
  ring

/-- Exact second raw moment `E[w ^ 2] = 37 / 300` of `uniform34Measure`. -/
theorem integral_uniform34_sq : (∫ w : ℝ, w ^ 2 ∂uniform34Measure) = 37 / 300 := by
  rw [integral_uniform34_pow]
  norm_num

/-- Exact fourth raw moment `E[w ^ 4] = 781 / 50000` of `uniform34Measure`. -/
theorem integral_uniform34_pow_four : (∫ w : ℝ, w ^ 4 ∂uniform34Measure) = 781 / 50000 := by
  rw [integral_uniform34_pow]
  norm_num

/-- Expectation of `a * ω ^ 4 + b * ω ^ 2 + c` under `uniform34Measure`. -/
lemma integral_uniform34_quad_poly (a b c : ℝ) :
    (∫ ω : ℝ, (a * ω ^ 4 + b * ω ^ 2 + c) ∂uniform34Measure) =
      a * (781 / 50000) + b * (37 / 300) + c := by
  have ha : Integrable (fun ω : ℝ ↦ a * ω ^ 4) uniform34Measure :=
    (integrable_uniform34_pow 4).const_mul a
  have hb : Integrable (fun ω : ℝ ↦ b * ω ^ 2) uniform34Measure :=
    (integrable_uniform34_pow 2).const_mul b
  rw [integral_add (f := fun ω : ℝ ↦ a * ω ^ 4 + b * ω ^ 2) (g := fun _ : ℝ ↦ c)
      (ha.add hb) (integrable_const c),
    integral_add (f := fun ω : ℝ ↦ a * ω ^ 4) (g := fun ω : ℝ ↦ b * ω ^ 2) ha hb,
    integral_const_mul, integral_const_mul, integral_uniform34_pow_four, integral_uniform34_sq,
    integral_const, probReal_univ, one_smul]

/-- Exact variance `Var(w ^ 2) = 23 / 56250` under `uniform34Measure`. -/
theorem variance_uniform34_sq :
    variance (fun w : ℝ ↦ w ^ 2) uniform34Measure = 23 / 56250 := by
  have hLp : MemLp (fun w : ℝ ↦ w ^ 2) 2 uniform34Measure := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    have hEq : (fun w : ℝ ↦ (w ^ 2) ^ 2) = fun w : ℝ ↦ w ^ 4 := by
      ext w
      ring
    rw [hEq]
    exact integrable_uniform34_pow 4
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  have hEq : (fun w : ℝ ↦ (w ^ 2) ^ 2) = fun w : ℝ ↦ w ^ 4 := by
    ext w
    ring
  rw [hEq, integral_uniform34_sq, integral_uniform34_pow_four]
  norm_num

/-- Integrability of 1D noise monomials under `uniform34Measure`. -/
lemma integrable_uniform34_noise_monomial (β : Fin 1 →₀ ℕ) :
    Integrable (fun ω : ℝ ↦ ∏ j : Fin 1, (fun w _ : ℝ ↦ w) ω j ^ β j) uniform34Measure := by
  have hEq : (fun ω : ℝ ↦ ∏ j : Fin 1, (fun w _ : ℝ ↦ w) ω j ^ β j) =
      fun ω : ℝ ↦ ω ^ β 0 := by
    ext ω
    simp
  rw [hEq]
  exact integrable_uniform34_pow (β 0)

/-- Cantelli inner risk-contour membership under `uniform34Measure` whenever the radial squared
distance `rSq ≥ 1 / 5` and `evalObstaclePoly p x (fun _ ↦ ω) t = rSq - ω ^ 2`. -/
lemma mem_innerRiskContour_uniform34_of_sq_ge {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin 1 ⊕ Unit) ℝ) (rSq : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (t : ℝ) (hrSq : (1 : ℝ) / 5 ≤ rSq)
    (heval : ∀ ω : ℝ, evalObstaclePoly p x (fun _ ↦ ω) t = rSq - ω ^ 2) :
    x ∈ innerRiskContour uniform34Measure (fun w _ ↦ w) p (1 / 10) t := by
  have hLp : MemLp (negObstacleRV p (fun w _ ↦ w) x t) 2 uniform34Measure := by
    refine (memLp_two_iff_integrable_sq (by
      have hFn : negObstacleRV p (fun w _ ↦ w) x t = fun ω ↦ ω ^ 2 - rSq := by
        ext ω
        rw [negObstacleRV_apply, heval]
        ring
      rw [hFn]
      fun_prop)).mpr ?_
    have hFn : (fun ω ↦ negObstacleRV p (fun w _ ↦ w) x t ω ^ 2) =
        fun ω ↦ 1 * ω ^ 4 + (-2 * rSq) * ω ^ 2 + rSq ^ 2 := by
      ext ω
      rw [negObstacleRV_apply, heval]
      ring
    rw [hFn]
    exact (((integrable_uniform34_pow 4).const_mul 1).add
      ((integrable_uniform34_pow 2).const_mul (-2 * rSq))).add (integrable_const (rSq ^ 2))
  have hmean : (∫ ω, negObstacleRV p (fun w _ ↦ w) x t ω ∂uniform34Measure) =
      37 / 300 - rSq := by
    have hFn : negObstacleRV p (fun w _ ↦ w) x t = fun ω ↦ 0 * ω ^ 4 + 1 * ω ^ 2 + (-rSq) := by
      ext ω
      rw [negObstacleRV_apply, heval]
      ring
    rw [hFn, integral_uniform34_quad_poly]
    ring
  have hsq : (∫ ω, negObstacleRV p (fun w _ ↦ w) x t ω ^ 2 ∂uniform34Measure) =
      781 / 50000 - 2 * rSq * (37 / 300) + rSq ^ 2 := by
    have hFn : (fun ω ↦ negObstacleRV p (fun w _ ↦ w) x t ω ^ 2) =
        fun ω ↦ 1 * ω ^ 4 + (-2 * rSq) * ω ^ 2 + rSq ^ 2 := by
      ext ω
      rw [negObstacleRV_apply, heval]
      ring
    rw [hFn, integral_uniform34_quad_poly]
    ring
  refine mem_innerRiskContour_of_neg_mean_of_sq_le hLp (by linarith) ?_
  rw [hmean, hsq]
  nlinarith [sq_nonneg (rSq - 1 / 5)]

end Uniform34Moments

/-! ### 2. Shared Polynomial & Measure Helpers -/

section SharedHelpers

/-- Extensionality for state-time polynomials via pointwise evaluation on
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
lemma stateTimePoly_ext_of_eval {n : ℕ} {P Q : MvPolynomial (Fin n ⊕ Unit) ℝ}
    (h : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      evalStateTimePoly P x t = evalStateTimePoly Q x t) : P = Q := by
  apply MvPolynomial.funext
  intro v
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ v (Sum.inl i)
  have hv : v = Sum.elim x (fun _ : Unit ↦ v (Sum.inr ())) := by
    ext (i | u) <;> rfl
  rw [hv, ← evalStateTimePoly_def, ← evalStateTimePoly_def, h x (v (Sum.inr ()))]

/-- Nonnegative real constants are SOS polynomials. -/
lemma isSumSq_const {σ : Type*} {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (MvPolynomial.C c : MvPolynomial σ ℝ) := by
  rw [← Real.sq_sqrt hc, map_pow]
  exact (IsSquare.sq _).isSumSq

/-- Nonnegative scalar multiples of squares have bounded SOS degree `2 * d`. -/
lemma isBoundedDegreeSOS_const_mul_sq {σ : Type*} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ d) :
    Optimization.SumOfSquares.IsBoundedDegreeSOS d (MvPolynomial.C c * f ^ 2) := by
  rw [← Real.sq_sqrt hc, map_pow, ← mul_pow]
  exact Optimization.SumOfSquares.isBoundedDegreeSOS_sq
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [hf]))

/-- Total degree bound for sums of polynomials. -/
lemma totalDegree_add_le_bound {σ : Type*} {f g : MvPolynomial σ ℝ} {k : ℕ}
    (hf : f.totalDegree ≤ k) (hg : g.totalDegree ≤ k) : (f + g).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_add f g).trans (max_le hf hg)

/-- Action of `tubeSubstHom` on a state variable `Sum.inl i` when `traj i = C a + C b * X`. -/
lemma tubeSubstHom_X_state_linear {n : ℕ} (traj : PolyTrajectory n) (i : Fin n) (a b : ℝ)
    (hi : traj i = Polynomial.C a + Polynomial.C b * Polynomial.X) :
    tubeSubstHom traj (MvPolynomial.X (Sum.inl i)) =
      MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X (Sum.inl ()) +
        MvPolynomial.X (Sum.inr i) := by
  rw [tubeSubstHom_X_state, hi, polyToTubeVar_def]
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]

/-- Action of `tubeSubstHom` on a state variable `Sum.inl i` when `traj i = 0`. -/
lemma tubeSubstHom_X_state_zero {n : ℕ} (traj : PolyTrajectory n) (i : Fin n)
    (hi : traj i = 0) :
    tubeSubstHom traj (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X (Sum.inr i) := by
  rw [tubeSubstHom_X_state, hi, polyToTubeVar_def, map_zero, zero_add]

/-- Total Rademacher mass of `{-1, 1}` is `1`. -/
lemma rademacherMeasure_real_pair_neg_one_one :
    TauCeti.Probability.rademacherMeasure.real {(-1 : ℝ), (1 : ℝ)} = 1 := by
  have hDisj : Disjoint {(-1 : ℝ)} {(1 : ℝ)} :=
    (Set.disjoint_singleton (a := (-1 : ℝ)) (b := (1 : ℝ))).mpr (by norm_num)
  rw [← Set.singleton_union, measureReal_union hDisj (MeasurableSet.singleton _),
    Measure.real, TauCeti.Probability.rademacherMeasure_singleton,
    Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
  norm_num

end SharedHelpers

/-! ### 3. Section 4.1 — Underwater Robot in Clustered Environment -/

section Experiment1Underwater

/-- Uncertain 2D disc obstacle polynomial `(x - cx) ^ 2 + (y - cy) ^ 2 - w ^ 2` centered at
`(cx, cy)` with uncertain radius `w`. -/
@[nolint defsWithUnderscore]
noncomputable def underwaterClusterObstacle (cx cy : ℝ) :
    MvPolynomial (Fin 2 ⊕ Fin 1 ⊕ Unit) ℝ :=
  (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
    (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2 -
    MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2

/-- Definitional unfolding of `underwaterClusterObstacle`. -/
theorem underwaterClusterObstacle_def (cx cy : ℝ) :
    underwaterClusterObstacle cx cy =
      (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
        (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2 -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2 := by rfl

/-- Pointwise evaluation of `underwaterClusterObstacle cx cy`. -/
@[simp, grind =]
theorem evalObstaclePoly_underwaterClusterObstacle (cx cy : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (w : Fin 1 → ℝ) (t : ℝ) :
    evalObstaclePoly (underwaterClusterObstacle cx cy) x w t =
      (x 0 - cx) ^ 2 + (x 1 - cy) ^ 2 - w 0 ^ 2 := by
  rw [underwaterClusterObstacle_def]
  simp

/-- Membership characterization for `obstacleSet (underwaterClusterObstacle cx cy) w t`. -/
@[grind =]
theorem mem_obstacleSet_underwaterClusterObstacle_iff (cx cy : ℝ)
    (w : Fin 1 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ obstacleSet (underwaterClusterObstacle cx cy) w t ↔
      (x 0 - cx) ^ 2 + (x 1 - cy) ^ 2 ≤ w 0 ^ 2 := by
  rw [mem_obstacleSet_iff, evalObstaclePoly_underwaterClusterObstacle, sub_nonpos]

/-- Identification of `underwaterClusterObstacle cx cy` with `ballObstaclePoly ![cx, cy]`. -/
theorem underwaterClusterObstacle_eq_ballObstaclePoly (cx cy : ℝ) :
    underwaterClusterObstacle cx cy = ballObstaclePoly ![cx, cy] := by
  rw [underwaterClusterObstacle_def, ballObstaclePoly_def, Fin.sum_univ_two]
  simp

/-- Terminal goal region `{(x, y) | (x - 11/2) ^ 2 + (y - 2) ^ 2 ≤ (9/100) ^ 2}`. -/
@[nolint defsWithUnderscore]
def underwaterGoalRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 - 11 / 2) ^ 2 + (x 1 - 2) ^ 2 ≤ (9 / 100) ^ 2}

/-- Definitional unfolding of `underwaterGoalRegion`. -/
theorem underwaterGoalRegion_def :
    underwaterGoalRegion =
      {x : EuclideanSpace ℝ (Fin 2) | (x 0 - 11 / 2) ^ 2 + (x 1 - 2) ^ 2 ≤ (9 / 100) ^ 2} :=
  by rfl

/-- Membership characterization for `underwaterGoalRegion`. -/
@[simp, grind =]
theorem mem_underwaterGoalRegion_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ underwaterGoalRegion ↔ (x 0 - 11 / 2) ^ 2 + (x 1 - 2) ^ 2 ≤ (9 / 100) ^ 2 :=
  by rfl

/-- `underwaterGoalRegion` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_underwaterGoalRegion : IsClosed underwaterGoalRegion := by
  rw [underwaterGoalRegion_def]
  have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - 11 / 2) ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).pow 2
  have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 - 2) ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub continuous_const).pow 2
  exact isClosed_le (hx0.add hx1) continuous_const

/-- `underwaterGoalRegion` is Borel measurable. -/
theorem measurableSet_underwaterGoalRegion : MeasurableSet underwaterGoalRegion :=
  isClosed_underwaterGoalRegion.measurableSet

/-- Piecewise-linear interpolation along `M + 1` reference waypoints `waypoints : Fin (M + 1) →
EuclideanSpace ℝ (Fin n)` parameterized by `s ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def piecewiseLinearPoint {n M : ℕ}
    (waypoints : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  match M with
  | 0 => waypoints 0
  | m + 1 =>
    let idx := min m (Nat.floor (max 0 s * ((m + 1 : ℕ) : ℝ)))
    have hidx : idx < m + 1 := Nat.lt_succ_of_le (min_le_left m _)
    let j : Fin (m + 1) := ⟨idx, hidx⟩
    let τ := max 0 (min 1 (s * ((m + 1 : ℕ) : ℝ) - (idx : ℝ)))
    (1 - τ) • waypoints j.castSucc + τ • waypoints j.succ

/-- Definitional unfolding of `piecewiseLinearPoint`. -/
theorem piecewiseLinearPoint_def {n M : ℕ}
    (waypoints : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    piecewiseLinearPoint waypoints s =
      match M with
      | 0 => waypoints 0
      | m + 1 =>
        let idx := min m (Nat.floor (max 0 s * ((m + 1 : ℕ) : ℝ)))
        have hidx : idx < m + 1 := Nat.lt_succ_of_le (min_le_left m _)
        let j : Fin (m + 1) := ⟨idx, hidx⟩
        let τ := max 0 (min 1 (s * ((m + 1 : ℕ) : ℝ) - (idx : ℝ)))
        (1 - τ) • waypoints j.castSucc + τ • waypoints j.succ := by rfl

/-- At normalized breakpoint `s = j / M` (`0 < M`), `piecewiseLinearPoint waypoints (j / M)`
evaluates to `waypoints j`. -/
theorem piecewiseLinearPoint_node {n M : ℕ} (hM : 0 < M)
    (waypoints : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin (M + 1)) :
    piecewiseLinearPoint waypoints ((j : ℝ) / M) = waypoints j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [piecewiseLinearPoint_def]
  dsimp only
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hM
  have hmul : ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) = (j : ℝ) :=
    div_mul_cancel₀ _ hm_pos.ne'
  have hmax : max (0 : ℝ) ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) = (j : ℝ) / ((m + 1 : ℕ) : ℝ) :=
    max_eq_right (div_nonneg (Nat.cast_nonneg j.1) hm_pos.le)
  rw [hmax, hmul, Nat.floor_natCast]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjlt | hjeq
  · have hmin : min m j.1 = j.1 := min_eq_right (Nat.lt_succ_iff.mp hjlt)
    simp only [hmin, sub_self, min_eq_right zero_le_one, max_self, sub_zero, one_smul, zero_smul,
      add_zero]
    exact congrArg waypoints (Fin.ext rfl)
  · have hmin : min m j.1 = m := min_eq_left (by omega)
    have hdiff : (j : ℝ) - (m : ℝ) = 1 := by
      rw [hjeq]
      push_cast
      ring
    simp only [hmin, hdiff, min_self, max_eq_right zero_le_one, sub_self, zero_smul, one_smul,
      zero_add]
    exact congrArg waypoints (Fin.ext (by simp [hjeq]))

/-- Sum of squared distances between expected rolled-out states and the piecewise-linear reference
path at normalized horizon steps `(k + 1) / T`. -/
@[nolint defsWithUnderscore]
noncomputable def pathTrackingCost {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T M : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (waypoints : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin T,
    ‖(∫ ω, stochasticRollout f (x₀ ω) mp (w ω) k.succ ∂μ) -
      piecewiseLinearPoint waypoints ((k.1 + 1 : ℝ) / T)‖ ^ 2

/-- Definitional unfolding of `pathTrackingCost`. -/
theorem pathTrackingCost_def {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T M : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (waypoints : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) :
    pathTrackingCost μ f x₀ mp w waypoints =
      ∑ k : Fin T,
        ‖(∫ ω, stochasticRollout f (x₀ ω) mp (w ω) k.succ ∂μ) -
          piecewiseLinearPoint waypoints ((k.1 + 1 : ℝ) / T)‖ ^ 2 := by rfl

/-- Nonnegativity of `pathTrackingCost`. -/
theorem pathTrackingCost_nonneg {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T M : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (waypoints : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ pathTrackingCost μ f x₀ mp w waypoints :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-cost characterization of `pathTrackingCost`. -/
theorem pathTrackingCost_eq_zero_iff {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T M : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (waypoints : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) :
    pathTrackingCost μ f x₀ mp w waypoints = 0 ↔
      ∀ k : Fin T,
        (∫ ω, stochasticRollout f (x₀ ω) mp (w ω) k.succ ∂μ) =
          piecewiseLinearPoint waypoints ((k.1 + 1 : ℝ) / T) := by
  rw [pathTrackingCost_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk := h k (Finset.mem_univ k)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hk
    exact hk
  · rw [h k, sub_self, norm_zero, sq_eq_zero_iff]

/-- Under `uniform34Measure` (`w ~ Uniform[0.3, 0.4]`) and risk threshold `Δ_o = 1 / 10`, any
2D state `x` with `(x 0 - cx) ^ 2 + (x 1 - cy) ^ 2 ≥ 1 / 5` lies in `innerRiskContour`. -/
theorem underwaterClusterObstacle_innerRiskContour_of_dist_sq_ge
    (cx cy t : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hDist : (1 : ℝ) / 5 ≤ (x 0 - cx) ^ 2 + (x 1 - cy) ^ 2) :
    x ∈ innerRiskContour uniform34Measure (fun w _ ↦ w)
      (underwaterClusterObstacle cx cy) (1 / 10) t :=
  mem_innerRiskContour_uniform34_of_sq_ge (underwaterClusterObstacle cx cy)
    ((x 0 - cx) ^ 2 + (x 1 - cy) ^ 2) x t hDist fun ω ↦ by
      simp

/-- Under `uniform34Measure` and `Δ_o = 1 / 10`, any 2D state `x` with
`(x 0 - cx) ^ 2 + (x 1 - cy) ^ 2 ≥ 1 / 5` lies in `riskContour`. -/
theorem underwaterClusterObstacle_riskContour_of_dist_sq_ge
    (cx cy t : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hDist : (1 : ℝ) / 5 ≤ (x 0 - cx) ^ 2 + (x 1 - cy) ^ 2) :
    x ∈ riskContour uniform34Measure (fun w _ ↦ w)
      (underwaterClusterObstacle cx cy) (1 / 10) t :=
  innerRiskContour_subset_riskContour_of_moments (fun β _ ↦ integrable_uniform34_noise_monomial β)
    (underwaterClusterObstacle_innerRiskContour_of_dist_sq_ge cx cy t hDist)

/-- Exact arithmetic and exponential-vs-linear bounds for the two underwater robot trajectories
(`N₁ = 34` cycles and `N₂ = 40` cycles) with `Δ_o = 1 / 10` and `Δ_tube = 1 / 1000`. -/
theorem exp1_risk_numbers :
    let Δ_o : ℝ := 1 / 10
    let Δ_tube : ℝ := 1 / 1000
    let N₁ : ℕ := 34
    let N₂ : ℕ := 40
    Δ_o + (N₁ : ℝ) * Δ_tube = 134 / 1000 ∧
    (N₁ : ℝ) * Δ_o + (N₁ : ℝ) * Δ_tube = 3434 / 1000 ∧
    Δ_o + (1 - (1 - Δ_tube) ^ N₁) ≤ Δ_o + (N₁ : ℝ) * Δ_tube ∧
    (N₁ : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N₁) ≤ (N₁ : ℝ) * Δ_o + (N₁ : ℝ) * Δ_tube ∧
    13344 / 100000 < Δ_o + (1 - (1 - Δ_tube) ^ N₁) ∧
    Δ_o + (1 - (1 - Δ_tube) ^ N₁) < 13345 / 100000 ∧
    Δ_o + (N₂ : ℝ) * Δ_tube = 14 / 100 ∧
    (N₂ : ℝ) * Δ_o + (N₂ : ℝ) * Δ_tube = 404 / 100 ∧
    Δ_o + (1 - (1 - Δ_tube) ^ N₂) ≤ Δ_o + (N₂ : ℝ) * Δ_tube ∧
    (N₂ : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N₂) ≤ (N₂ : ℝ) * Δ_o + (N₂ : ℝ) * Δ_tube ∧
    13922 / 100000 < Δ_o + (1 - (1 - Δ_tube) ^ N₂) ∧
    Δ_o + (1 - (1 - Δ_tube) ^ N₂) < 13923 / 100000 := by
  intro Δ_o Δ_tube N₁ N₂
  have h1 := one_sub_pow_le_mul N₁ (by norm_num : (0 : ℝ) ≤ Δ_tube) (by norm_num : Δ_tube ≤ 1)
  have h2 := one_sub_pow_le_mul N₂ (by norm_num : (0 : ℝ) ≤ Δ_tube) (by norm_num : Δ_tube ≤ 1)
  refine ⟨by norm_num, by norm_num, by linarith, by linarith, by norm_num, by norm_num,
    by norm_num, by norm_num, by linarith, by linarith, by norm_num, by norm_num⟩

private lemma uniform34_cluster_moments (cx cy : ℝ) :
    (∀ β : Fin 1 →₀ ℕ, β.degree ≤ 2 * (underwaterClusterObstacle cx cy).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, (fun w _ : ℝ ↦ w) ω j ^ β j) uniform34Measure) ∧
    firstMomentPoly uniform34Measure (fun w _ ↦ w) (underwaterClusterObstacle cx cy) =
      MvPolynomial.C (37 / 300 : ℝ) -
        ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
          (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2) ∧
    secondMomentPoly uniform34Measure (fun w _ ↦ w) (underwaterClusterObstacle cx cy) =
      ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
          (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2) ^ 2 -
        MvPolynomial.C (37 / 150 : ℝ) *
          ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
            (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2) +
        MvPolynomial.C (781 / 50000 : ℝ) := by
  have hmom : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ 2 * (underwaterClusterObstacle cx cy).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, (fun w _ : ℝ ↦ w) ω j ^ β j) uniform34Measure :=
    fun β _ ↦ integrable_uniform34_noise_monomial β
  have hmom1 : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ (underwaterClusterObstacle cx cy).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, (fun w _ : ℝ ↦ w) ω j ^ β j) uniform34Measure :=
    fun β hβ ↦ hmom β
      (hβ.trans (Nat.le_mul_of_pos_left (underwaterClusterObstacle cx cy).totalDegree two_pos))
  refine ⟨hmom, stateTimePoly_ext_of_eval fun x t ↦ ?_, stateTimePoly_ext_of_eval fun x t ↦ ?_⟩
  · rw [evalStateTimePoly_firstMomentPoly _ _ _ x t hmom1]
    have hval : negObstacleRV (underwaterClusterObstacle cx cy) (fun w _ ↦ w) x t =
        fun ω ↦ 0 * ω ^ 4 + 1 * ω ^ 2 + (-((x 0 - cx) ^ 2 + (x 1 - cy) ^ 2)) := by
      ext ω
      simp
      ring
    rw [hval, integral_uniform34_quad_poly]
    simp only [evalStateTimePoly_sub, evalStateTimePoly_C, evalStateTimePoly_add,
      evalStateTimePoly_pow, evalStateTimePoly_X_state]
    ring
  · rw [evalStateTimePoly_secondMomentPoly _ _ _ x t hmom]
    let dSq : ℝ := (x 0 - cx) ^ 2 + (x 1 - cy) ^ 2
    have hval : (fun ω ↦ negObstacleRV (underwaterClusterObstacle cx cy) (fun w _ ↦ w) x t ω ^ 2) =
        fun ω ↦ 1 * ω ^ 4 + (-2 * dSq) * ω ^ 2 + dSq ^ 2 := by
      ext ω
      simp [dSq]
      ring
    rw [hval, integral_uniform34_quad_poly]
    simp only [evalStateTimePoly_add, evalStateTimePoly_sub, evalStateTimePoly_C,
      evalStateTimePoly_mul, evalStateTimePoly_pow, evalStateTimePoly_X_state, dSq]
    ring

private lemma exp1_degree4_sos_certificate :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let traj : PolyTrajectory 2 := quadNominalTraj 1 0
    let p := underwaterClusterObstacle (-1) 0
    IsBoundedDegreeSOSTubeCertificate 2
      (secondMomentPoly uniform34Measure (fun w _ ↦ w) p)
      (firstMomentPoly uniform34Measure (fun w _ ↦ w) p) Q traj (1 / 10) 0 1 := by
  intro Q traj p
  obtain ⟨_, hP1_eq, hP2_eq⟩ := uniform34_cluster_moments (-1) 0
  let T : MvPolynomial (Unit ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inl ())
  let Y₀ : MvPolynomial (Unit ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 0)
  let Y₁ : MvPolynomial (Unit ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 1)
  let s : MvPolynomial (Unit ⊕ Fin 2) ℝ := T + Y₀ + MvPolynomial.C (1 / 2 : ℝ)
  let sBase : MvPolynomial (Unit ⊕ Fin 2) ℝ :=
    T ^ 2 + (Y₀ + MvPolynomial.C (1 / 2 : ℝ)) ^ 2 + Y₁ ^ 2
  let U : MvPolynomial (Unit ⊕ Fin 2) ℝ := sBase + s ^ 2 + Y₁ ^ 2
  let G : MvPolynomial (Unit ⊕ Fin 2) ℝ :=
    timeIntervalPoly (n := 2) 0 1 + MvPolynomial.C (1 / 4 : ℝ) * ellipsoidGenPoly Q
  have hsub0 : tubeSubstHom traj (MvPolynomial.X (Sum.inl 0)) = T + Y₀ := by
    have hlin := tubeSubstHom_X_state_linear traj 0 0 1 (by
      simp only [traj, quadNominalTraj_zero, Polynomial.C_0, Polynomial.C_1, zero_add, one_mul])
    simpa [T, Y₀] using hlin
  have hsub1 : tubeSubstHom traj (MvPolynomial.X (Sum.inl 1)) = Y₁ :=
    tubeSubstHom_X_state_zero traj 1 (by simp [traj, quadNominalTraj_one])
  have hEG : ellipsoidGenPoly Q = 1 - MvPolynomial.C 4 * (Y₀ ^ 2 + Y₁ ^ 2) := by
    apply MvPolynomial.funext
    intro v
    rw [ellipsoidGenPoly_def]
    simp [Q, Fin.sum_univ_two, Y₀, Y₁]
    ring
  let σ₃ : MvPolynomial (Unit ⊕ Fin 2) ℝ := MvPolynomial.C (19 / 150 : ℝ) + U
  let σ₀ : MvPolynomial (Unit ⊕ Fin 2) ℝ :=
    MvPolynomial.C (1391 / 1125000 : ℝ) + MvPolynomial.C (19 / 750 : ℝ) * U +
      MvPolynomial.C (1 / 10 : ℝ) * (U + G) ^ 2
  have heq₂ : -tubeSubstHom traj (firstMomentPoly uniform34Measure (fun w _ ↦ w) p) =
      σ₃ + MvPolynomial.C 1 * timeIntervalPoly (n := 2) 0 1 +
        MvPolynomial.C (1 / 4 : ℝ) * ellipsoidGenPoly Q := by
    dsimp [p]
    rw [hP1_eq]
    apply MvPolynomial.funext
    intro v
    simp only [σ₃, U, sBase, s, timeIntervalPoly_def, hEG,
      map_neg, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      tubeSubstHom_C, hsub0, hsub1, MvPolynomial.eval_X, MvPolynomial.eval_C, T, Y₀, Y₁]
    ring
  have heq₁ : tubeSubstHom traj (firstMomentPoly uniform34Measure (fun w _ ↦ w) p) ^ 2 -
      MvPolynomial.C (1 - (1 : ℝ) / 10) *
        tubeSubstHom traj (secondMomentPoly uniform34Measure (fun w _ ↦ w) p) =
      σ₀ + MvPolynomial.C (19 / 750 : ℝ) * timeIntervalPoly (n := 2) 0 1 +
        MvPolynomial.C (19 / 3000 : ℝ) * ellipsoidGenPoly Q := by
    dsimp [p]
    rw [hP1_eq, hP2_eq]
    apply MvPolynomial.funext
    intro v
    simp only [σ₀, U, sBase, s, G, timeIntervalPoly_def, hEG,
      map_neg, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      tubeSubstHom_C, hsub0, hsub1, MvPolynomial.eval_X, MvPolynomial.eval_C, T, Y₀, Y₁]
    ring
  have hdegT : T.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X _).le
  have hdegY0 : Y₀.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X _).le
  have hdegY1 : Y₁.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X _).le
  have hdegs : s.totalDegree ≤ 1 :=
    totalDegree_add_le_bound (totalDegree_add_le_bound hdegT hdegY0) (by simp)
  have hb_sBase : Optimization.SumOfSquares.IsBoundedDegreeSOS 2 sBase :=
    ((Optimization.SumOfSquares.isBoundedDegreeSOS_sq (hdegT.trans (by omega))).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq
        ((MvPolynomial.totalDegree_add _ _).trans
          (max_le (hdegY0.trans (by omega)) (by simp))))).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq (hdegY1.trans (by omega)))
  have hbU_sos : Optimization.SumOfSquares.IsBoundedDegreeSOS 2 U :=
    (hb_sBase.add (Optimization.SumOfSquares.isBoundedDegreeSOS_sq (hdegs.trans (by omega)))).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq (hdegY1.trans (by omega)))
  have hdegU : U.totalDegree ≤ 2 := by
    have h1 : sBase.totalDegree ≤ 2 :=
      totalDegree_add_le_bound
        (totalDegree_add_le_bound
          ((MvPolynomial.totalDegree_pow T 2).trans (by omega))
          ((MvPolynomial.totalDegree_pow (Y₀ + MvPolynomial.C (1 / 2 : ℝ)) 2).trans
            (Nat.mul_le_mul_left 2 ((MvPolynomial.totalDegree_add _ _).trans
              (max_le hdegY0 (by simp))))))
        ((MvPolynomial.totalDegree_pow Y₁ 2).trans (by omega))
    exact totalDegree_add_le_bound
      (totalDegree_add_le_bound h1 ((MvPolynomial.totalDegree_pow s 2).trans (by omega)))
      ((MvPolynomial.totalDegree_pow Y₁ 2).trans (by omega))
  have hdegTI : (timeIntervalPoly (n := 2) 0 1).totalDegree ≤ 2 := by
    rw [timeIntervalPoly_def]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le hdegT (by simp)))
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hdegT)))
  have hdegEG : (ellipsoidGenPoly Q).totalDegree ≤ 2 := by
    rw [hEG]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    have hdegYsq : (Y₀ ^ 2 + Y₁ ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_pow Y₀ 2).trans (by omega))
        ((MvPolynomial.totalDegree_pow Y₁ 2).trans (by omega)))
    exact (MvPolynomial.totalDegree_mul (MvPolynomial.C (4 : ℝ)) (Y₀ ^ 2 + Y₁ ^ 2)).trans
      (by simp [hdegYsq])
  have hdegG : G.totalDegree ≤ 2 :=
    totalDegree_add_le_bound hdegTI
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp [hdegEG]))
  have hb₀ : Optimization.SumOfSquares.IsBoundedDegreeSOS 2 σ₀ := by
    refine ((Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num)).add ?_).add
      (isBoundedDegreeSOS_const_mul_sq (by norm_num) (totalDegree_add_le_bound hdegU hdegG))
    rw [← MvPolynomial.smul_eq_C_mul]
    exact hbU_sos.smul (by norm_num)
  have hb₃ : Optimization.SumOfSquares.IsBoundedDegreeSOS 2 σ₃ :=
    (Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num)).add hbU_sos
  rw [isBoundedDegreeSOSTubeCertificate_iff]
  exact ⟨σ₀, MvPolynomial.C (19 / 750 : ℝ), MvPolynomial.C (19 / 3000 : ℝ),
    σ₃, MvPolynomial.C 1, MvPolynomial.C (1 / 4 : ℝ), hb₀,
    Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num),
    Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num), hb₃,
    Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num),
    Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num), heq₁, heq₂⟩

/-- **Section 4.1 End-to-End Underwater Robot Witness**: combines closed-loop `underwaterStep`
rollouts, `quadNominalTraj` nominal curves, `uniform34Measure` (`Uniform[0.3, 0.4]`) obstacle
radius uncertainty, an explicit degree-4 `IsJointSOSTubeCertificate`,
`selectBestFeasiblePrimitive` (rejecting unsafe primitive `0` of cost `1` and selecting safe
primitive `1` of cost `5`), and `algorithm1_onlineSelection_soundness` across `N = 2` planning
cycles (`M = 2`, `K = 1`). -/
theorem exp1_underwater_endToEnd_witness :
    let P_x := TauCeti.Probability.rademacherMeasure
    let P_w := uniform34Measure
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let lib : PrimitiveLibrary 2 2 1 2 :=
      { primitives := fun k _ _ ↦ if k = 0 then 0 else WithLp.toLp 2 ![10, 0]
        trajectories := fun k ↦ if k = 0 then quadNominalTraj (-1) 0 else quadNominalTraj 1 0
        shapeMatrices := fun _ ↦ Q
        cost := fun k ↦ if k = 0 then 1 else 5 }
    let w : ℕ → Fin 1 → ℝ → Fin 1 → ℝ := fun _ _ ω_w _ ↦ ω_w
    let p : ℕ → Fin 1 → ObstaclePoly 2 1 :=
      fun _ _ ↦ underwaterClusterObstacle (-1) 0
    let feasible : ℕ → Fin 2 → Prop := fun c k ↦
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
        (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
        (lib.shapeMatrices k) (lib.trajectories k) (1 / 10) 0 1
    let X : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ω_x ↦
      stochasticRollout (T := 1) (underwaterStep (1 / 10)) 0 (lib.primitives 1)
        (fun _ ↦ WithLp.toLp 2 ![ω_x / 4, 0]) 1
    ∃ _ : ∀ c, DecidablePred (feasible c),
      (∀ c, ¬ feasible c 0 ∧ feasible c 1) ∧
      (∀ [inst : ∀ c, DecidablePred (feasible c)], ∀ c,
        @selectBestFeasiblePrimitive _ (feasible c) (inst c) lib.cost = some 1) ∧
      (P_x.prod P_w).real
        (⋃ c ∈ Finset.range 2, ⋃ i : Fin 1,
          {ω : ℝ × ℝ | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) 1}) ≤
        1 / 4 := by
  classical
  intro P_x P_w Q lib w p feasible X
  obtain ⟨hmom0, hP1_eq, _⟩ := uniform34_cluster_moments (-1) 0
  have h1 : ∀ c, feasible c 1 := fun c ↦
    (isJointSOSTubeCertificate_iff _ _ _ _ _ _ _).mpr fun i ↦ by
      fin_cases i
      exact exp1_degree4_sos_certificate.isSOSTubeCertificate
  have hpos1 : ∀ c : ℕ, ∀ i : Fin 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices 1) (lib.trajectories 1) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s := by
    intro c i s hs x hx
    fin_cases i
    have hsos1 : IsSOSTubeCertificate (secondMomentPoly P_w (w c 0) (p c 0))
        (firstMomentPoly P_w (w c 0) (p c 0))
        (lib.shapeMatrices 1) (lib.trajectories 1) (1 / 10) 0 1 :=
      (isJointSOSTubeCertificate_iff _ _ _ _ _ _ _).mp (h1 c) 0
    have hNeg : evalStateTimePoly (firstMomentPoly P_w (w c 0) (p c 0)) x s < 0 := by
      have hSub : x ∈ ellipsoidTube Q (quadNominalTraj 1 0) s := hx
      rw [mem_ellipsoidTube_smul_one_iff] at hSub
      have hsq : (x 0 - evalPolyTraj (quadNominalTraj 1 0) s 0) ^ 2 ≤
          ‖x - evalPolyTraj (quadNominalTraj 1 0) s‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x 1 - evalPolyTraj (quadNominalTraj 1 0) s 1)]
      have htraj0 : evalPolyTraj (quadNominalTraj 1 0) s 0 = s := by
        rw [evalPolyTraj_quadNominalTraj_zero, one_mul]
      rw [htraj0] at hsq
      have hx0_ge : -(1 / 2 : ℝ) ≤ x 0 := by
        linarith [(abs_le_of_sq_le_sq' (by linarith : (x 0 - s) ^ 2 ≤ (1 / 2) ^ 2)
          (by norm_num)).1, hs.1]
      change evalStateTimePoly
        (firstMomentPoly uniform34Measure (fun w _ ↦ w) (underwaterClusterObstacle (-1) 0))
        x s < 0
      rw [hP1_eq]
      simp only [evalStateTimePoly_sub, evalStateTimePoly_C, evalStateTimePoly_add,
        evalStateTimePoly_pow, evalStateTimePoly_X_state]
      nlinarith [sq_nonneg (x 1)]
    have hrc := mem_innerRiskContour_of_momentPoly_neg P_w (w c 0) (p c 0) (1 / 10) s x
      hmom0 hNeg ?_
    · exact (mem_innerRiskContour_iff_momentPoly P_w (w c 0) (p c 0) (1 / 10) s x
        hmom0).mp hrc |>.2.1
    · rw [isSOSTubeCertificate_iff] at hsos1
      obtain ⟨σ₀, σ₁, σ₂, σ₃, σ₄, σ₅, hσ₀, hσ₁, hσ₂, _, _, _, eq₁, _⟩ := hsos1
      have hnonneg := evalStateTimePoly_nonneg_on_ellipsoidTube_of_sos
        (firstMomentPoly P_w (w c 0) (p c 0) ^ 2 -
          MvPolynomial.C (1 - (1 : ℝ) / 10) * secondMomentPoly P_w (w c 0) (p c 0))
        (lib.shapeMatrices 1) (lib.trajectories 1) 0 1 σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂
        (by simpa [map_sub, map_pow, map_mul] using eq₁) s hs x hx
      simp only [evalStateTimePoly_sub, evalStateTimePoly_pow, evalStateTimePoly_mul,
        evalStateTimePoly_C] at hnonneg
      linarith
  have h0 : ∀ c, ¬ feasible c 0 := by
    intro c hf0
    have hpos0 : ∀ i : Fin 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ ellipsoidTube (lib.shapeMatrices 0) (lib.trajectories 0) s,
          0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s := by
      intro i s _ x _
      fin_cases i
      change 0 < evalStateTimePoly
        (secondMomentPoly uniform34Measure (fun w _ ↦ w) (underwaterClusterObstacle (-1) 0))
        x s
      rw [evalStateTimePoly_secondMomentPoly _ _ _ x s hmom0]
      let dSq : ℝ := (x 0 - (-1)) ^ 2 + (x 1 - 0) ^ 2
      have hval : (fun ω : ℝ ↦ negObstacleRV (underwaterClusterObstacle (-1) 0)
          (fun w _ ↦ w) x s ω ^ 2) =
          fun ω ↦ 1 * ω ^ 4 + (-2 * dSq) * ω ^ 2 + dSq ^ 2 := by
        ext ω
        simp [dSq]
        ring
      rw [hval, integral_uniform34_quad_poly]
      nlinarith [sq_nonneg (dSq - 37 / 300)]
    have hSafe0 := ellipsoidTube_subset_jointRiskContour_of_sos P_w (w c) (p c)
      (lib.shapeMatrices 0) (lib.trajectories 0) (1 / 10) 0 1 (fun _ ↦ hmom0) (hf0) hpos0
      1 (by simp)
    have hMem0 : evalPolyTraj (lib.trajectories 0) 1 ∈
        ellipsoidTube (lib.shapeMatrices 0) (lib.trajectories 0) 1 :=
      evalPolyTraj_mem_ellipsoidTube _ _ _
    have hProb := (mem_jointRiskContour_iff P_w (w c) (p c) (1 / 10) 1 _).mp (hSafe0 hMem0) 0
    have hTraj0 : evalPolyTraj (lib.trajectories 0) 1 = WithLp.toLp 2 ![-1, 0] := by
      ext j
      fin_cases j
      · change evalPolyTraj (quadNominalTraj (-1) 0) 1 0 = -1
        rw [evalPolyTraj_quadNominalTraj_zero]
        ring
      · change evalPolyTraj (quadNominalTraj (-1) 0) 1 1 = 0
        rw [evalPolyTraj_quadNominalTraj_one]
        ring
    have hUniv : {ω : ℝ | evalPolyTraj (lib.trajectories 0) 1 ∈
        obstacleSet (p c 0) (w c 0 ω) 1} ⊇ Set.Icc (3 / 10 : ℝ) (4 / 10) := by
      intro ω hω
      change evalPolyTraj (lib.trajectories 0) 1 ∈ obstacleSet (p c 0) (w c 0 ω) 1
      dsimp only [p, w]
      rw [hTraj0, mem_obstacleSet_underwaterClusterObstacle_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact sq_nonneg ω
    have hMeasIcc : (P_w.real (Set.Icc (3 / 10 : ℝ) (4 / 10))) ≤
        P_w.real {ω : ℝ | evalPolyTraj (lib.trajectories 0) 1 ∈
          obstacleSet (p c 0) (w c 0 ω) 1} :=
      measureReal_mono hUniv (measure_ne_top P_w _)
    have hIccOne : P_w.real (Set.Icc (3 / 10 : ℝ) (4 / 10)) = 1 := by
      change uniform34Measure.real (Set.Icc (3 / 10 : ℝ) (4 / 10)) = 1
      rw [Measure.real, uniform34Measure_def, cond_apply_self
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top), ENNReal.toReal_one]
    linarith
  have hSel : ∀ [inst : ∀ c, DecidablePred (feasible c)], ∀ c,
      @selectBestFeasiblePrimitive 2 (feasible c) (inst c) lib.cost = some 1 := by
    intro inst c
    let _ := inst c
    have hSome := (selectBestFeasiblePrimitive_isSome_iff (feasible c) lib.cost).mpr ⟨1, h1 c⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hSome
    fin_cases k
    · exact False.elim (h0 c (selectBestFeasiblePrimitive_feasible hk))
    · exact hk
  refine ⟨inferInstance, fun c ↦ ⟨h0 c, h1 c⟩, fun {inst} c ↦ @hSel inst c, ?_⟩
  have hXEq : ∀ c (ω_x : ℝ), X c ω_x = WithLp.toLp 2 ![1 + ω_x / 40, 0] := by
    intro c ω_x
    dsimp [X]
    have hcast : (0 : Fin 1).castSucc = 0 := rfl
    change stochasticRollout (underwaterStep (1 / 10)) 0 (lib.primitives 1)
      (fun _ ↦ WithLp.toLp 2 ![ω_x / 4, 0]) (0 : Fin 1).succ = _
    rw [stochasticRollout_succ, hcast, stochasticRollout_zero]
    ext j
    fin_cases j
    · dsimp [lib]
      simp [Real.cos_zero]
      ring
    · dsimp [lib]
      simp [Real.sin_zero]
  have hXMeas : ∀ c < 2, Measurable (X c) := by
    intro c _
    have hEq : X c = fun ω_x : ℝ ↦ WithLp.toLp 2 ![1 + ω_x / 40, 0] := funext (hXEq c)
    rw [hEq]
    fun_prop
  have hwMeas : ∀ c < 2, ∀ i : Fin 1, Measurable (w c i) :=
    fun _ _ _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hCont : (1 - (1 / 1000 : ℝ)) ^ 2 ≤
      P_x.real (⋂ c ∈ Finset.range 2, {ω_x |
        X c ω_x ∈ ellipsoidTube (lib.shapeMatrices 1) (lib.trajectories 1) 1}) := by
    have hSub : {(-1 : ℝ), (1 : ℝ)} ⊆ ⋂ c ∈ Finset.range 2,
        {ω_x | X c ω_x ∈ ellipsoidTube (lib.shapeMatrices 1) (lib.trajectories 1) 1} := by
      intro ω_x hω
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
      intro c _
      rw [mem_ellipsoidTube_smul_one_iff]
      have hNormSq : ‖X c ω_x - evalPolyTraj (lib.trajectories 1) 1‖ ^ 2 =
          (ω_x / 40) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hXEq c ω_x, lib,
          one_ne_zero, ↓reduceIte, evalPolyTraj_quadNominalTraj_zero,
          evalPolyTraj_quadNominalTraj_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hNormSq]
      rcases hω with rfl | rfl <;> norm_num
    have hMono := measureReal_mono hSub (measure_ne_top P_x _)
    have hPair : P_x.real {(-1 : ℝ), (1 : ℝ)} = 1 := rademacherMeasure_real_pair_neg_one_one
    linarith
  exact algorithm1_onlineSelection_soundness P_x P_w (N := 2) (M := 2) (K := 1) le_rfl
    lib X hXMeas w hwMeas p (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ by simp)
    (by norm_num) (by norm_num) (by norm_num) feasible (fun c _ k hk ↦ hk) (fun _ ↦ 1)
    (fun c _ ↦ hSel c) (by norm_num) (fun _ _ _ ↦ hmom0) (fun c _ ↦ hpos1 c) hCont

end Experiment1Underwater

end Papers.arxiv_2303_01631
