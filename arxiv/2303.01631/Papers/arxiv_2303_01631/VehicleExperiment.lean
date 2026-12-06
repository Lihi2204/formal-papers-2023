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

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2303_01631.RiskContour
public import Papers.arxiv_2303_01631.TubeVerification
public import Papers.arxiv_2303_01631.UnderwaterExperiment

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2303_01631.MotionPrimitives
import Papers.arxiv_2303_01631.OnlinePlanning
import Papers.arxiv_2303_01631.RiskBounds
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Section 4.2 Ground Vehicle Lane-Changing Experiment

This module formalizes the Section 4.2 autonomous ground-vehicle lane-changing experiment from
Han, Jasour, and Williams (`arXiv:2303.01631v2`), including the elliptical uncertain vehicle
obstacle `laneVehicleObstacle`, the degree-2 quadratic outer approximation `laneVehicleOuterQuad`
of the degree-4 risk contour, the heading-penalty cost function `laneChangeCost` (contrasted with
the literal preprint expression `laneChangeCostPaper`), the `N = 133` cycle risk numbers
`exp2_risk_numbers`, and the closed-loop multi-cycle soundness witness
`exp2_groundVehicle_endToEnd_witness`.

## Main declarations

- `Papers.arxiv_2303_01631.laneVehicleObstacle`,
  `Papers.arxiv_2303_01631.laneVehicleObstacle_def`,
  `Papers.arxiv_2303_01631.evalObstaclePoly_laneVehicleObstacle`,
  `Papers.arxiv_2303_01631.mem_obstacleSet_laneVehicleObstacle_iff`.
- `Papers.arxiv_2303_01631.laneVehicleOuterQuad`,
  `Papers.arxiv_2303_01631.laneVehicleOuterQuad_def`,
  `Papers.arxiv_2303_01631.evalStateTimePoly_laneVehicleOuterQuad`,
  `Papers.arxiv_2303_01631.laneVehicleOuterQuad_subset_innerRiskContour`,
  `Papers.arxiv_2303_01631.laneVehicleOuterQuad_subset_riskContour`.
- `Papers.arxiv_2303_01631.laneChangeCost`,
  `Papers.arxiv_2303_01631.laneChangeCost_def`,
  `Papers.arxiv_2303_01631.laneChangeCostPaper`,
  `Papers.arxiv_2303_01631.laneChangeCostPaper_def`,
  `Papers.arxiv_2303_01631.laneChangeCost_goal_lt_tilted`.
- `Papers.arxiv_2303_01631.exp2_risk_numbers`,
  `Papers.arxiv_2303_01631.exp2_groundVehicle_endToEnd_witness`.

## Source correspondence

In `arXiv:2303.01631v2`, Section 4.2 (`sec/experiments.tex`, lines 104--133, Figures 5--7):
- Elliptical uncertain surrounding vehicles `(x - x_i)^2 + 4(y - y_i)^2 ≤ w^2` with
  `w ~ Uniform[0.3, 0.4]` and degree-2 quadratic outer approximation of the degree-4 risk contour:
  `laneVehicleObstacle`, `laneVehicleOuterQuad`, `laneVehicleOuterQuad_subset_innerRiskContour`,
  `laneVehicleOuterQuad_subset_riskContour`.
- Terminal lane-changing cost `(y - 1)^2 + 10 θ^2 + 10^7 I(|θ| > π/6)`:
  `laneChangeCost`, `laneChangeCostPaper`, `laneChangeCost_goal_lt_tilted`.
- `N = 133` cycle risk bounds (`M = 200`, `Δ = 0.3`, `Δ_o = 0.1`, `Δ_tube = 0.001`) and
  closed-loop 4D ground vehicle rollout witness: `exp2_risk_numbers`,
  `exp2_groundVehicle_endToEnd_witness`.

## Formalization notes

In Section 4.2 (`sec/experiments.tex`, line 125 of `arXiv:2303.01631v2`), the terminal cost is
written `(y - 1)^2 + 10 \theta^2 + 10^7 * I(|\theta - \pi/6| > 0)` (`laneChangeCostPaper`),
which penalizes the desired aligned heading `\theta = 0` by `10^7` while assigning zero penalty to
the tilted heading `\theta = \pi/6`. The intended large-heading threshold `|\theta| > \pi/6` is
formalized in `laneChangeCost` and compared in `laneChangeCost_goal_lt_tilted`.
-/

public section

namespace Papers.arxiv_2303_01631

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

section Experiment2GroundVehicle

/-- Uncertain 2D elliptical vehicle obstacle polynomial
`(x - cx) ^ 2 + 4 * (y - cy) ^ 2 - w ^ 2` in 4D ground-vehicle state space `(x, y, v, θ)`. -/
@[nolint defsWithUnderscore]
noncomputable def laneVehicleObstacle (cx cy : ℝ) :
    MvPolynomial (Fin 4 ⊕ Fin 1 ⊕ Unit) ℝ :=
  (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
    MvPolynomial.C 4 * (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2 -
    MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2

/-- Definitional unfolding of `laneVehicleObstacle`. -/
theorem laneVehicleObstacle_def (cx cy : ℝ) :
    laneVehicleObstacle cx cy =
      (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
        MvPolynomial.C 4 * (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2 -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2 := by rfl

/-- Pointwise evaluation of `laneVehicleObstacle cx cy`. -/
@[simp, grind =]
theorem evalObstaclePoly_laneVehicleObstacle (cx cy : ℝ)
    (s : EuclideanSpace ℝ (Fin 4)) (w : Fin 1 → ℝ) (t : ℝ) :
    evalObstaclePoly (laneVehicleObstacle cx cy) s w t =
      (s 0 - cx) ^ 2 + 4 * (s 1 - cy) ^ 2 - w 0 ^ 2 := by
  rw [laneVehicleObstacle_def]
  simp

/-- Membership characterization for `obstacleSet (laneVehicleObstacle cx cy) w t`. -/
@[grind =]
theorem mem_obstacleSet_laneVehicleObstacle_iff (cx cy : ℝ)
    (w : Fin 1 → ℝ) (t : ℝ) (s : EuclideanSpace ℝ (Fin 4)) :
    s ∈ obstacleSet (laneVehicleObstacle cx cy) w t ↔
      (s 0 - cx) ^ 2 + 4 * (s 1 - cy) ^ 2 ≤ w 0 ^ 2 := by
  rw [mem_obstacleSet_iff, evalObstaclePoly_laneVehicleObstacle, sub_nonpos]

/-- Quadratic outer-approximation polynomial `1 / 5 - ((x - cx) ^ 2 + 4 * (y - cy) ^ 2)`
reducing degree-4 risk-contour verification to degree 2. -/
@[nolint defsWithUnderscore]
noncomputable def laneVehicleOuterQuad (cx cy : ℝ) : MvPolynomial (Fin 4 ⊕ Unit) ℝ :=
  MvPolynomial.C (1 / 5 : ℝ) -
    ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
      MvPolynomial.C 4 * (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2)

/-- Definitional unfolding of `laneVehicleOuterQuad`. -/
theorem laneVehicleOuterQuad_def (cx cy : ℝ) :
    laneVehicleOuterQuad cx cy =
      MvPolynomial.C (1 / 5 : ℝ) -
        ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
          MvPolynomial.C 4 * (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2) := by rfl

/-- Pointwise evaluation of `laneVehicleOuterQuad cx cy`. -/
@[simp, grind =]
theorem evalStateTimePoly_laneVehicleOuterQuad (cx cy : ℝ)
    (s : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    evalStateTimePoly (laneVehicleOuterQuad cx cy) s t =
      1 / 5 - ((s 0 - cx) ^ 2 + 4 * (s 1 - cy) ^ 2) := by
  rw [laneVehicleOuterQuad_def]
  simp

/-- Soundness of the quadratic outer approximation `laneVehicleOuterQuad cx cy`: its sublevel
set `{s | evalStateTimePoly (laneVehicleOuterQuad cx cy) s t ≤ 0}` is contained in
`innerRiskContour uniform34Measure (fun w _ ↦ w) (laneVehicleObstacle cx cy) (1 / 10) t`. -/
theorem laneVehicleOuterQuad_subset_innerRiskContour (cx cy t : ℝ) :
    {s : EuclideanSpace ℝ (Fin 4) |
      evalStateTimePoly (laneVehicleOuterQuad cx cy) s t ≤ 0} ⊆
      innerRiskContour uniform34Measure (fun w _ ↦ w)
        (laneVehicleObstacle cx cy) (1 / 10) t := by
  intro s hs
  change evalStateTimePoly (laneVehicleOuterQuad cx cy) s t ≤ 0 at hs
  rw [evalStateTimePoly_laneVehicleOuterQuad] at hs
  exact mem_innerRiskContour_uniform34_of_sq_ge (laneVehicleObstacle cx cy)
    ((s 0 - cx) ^ 2 + 4 * (s 1 - cy) ^ 2) s t (by linarith) fun ω ↦ by
      simp

/-- Exact risk-contour inclusion for `laneVehicleOuterQuad cx cy` under `uniform34Measure`. -/
theorem laneVehicleOuterQuad_subset_riskContour (cx cy t : ℝ) :
    {s : EuclideanSpace ℝ (Fin 4) |
      evalStateTimePoly (laneVehicleOuterQuad cx cy) s t ≤ 0} ⊆
      riskContour uniform34Measure (fun w _ ↦ w)
        (laneVehicleObstacle cx cy) (1 / 10) t :=
  (laneVehicleOuterQuad_subset_innerRiskContour cx cy t).trans
    (innerRiskContour_subset_riskContour_of_moments
      (fun β _ ↦ integrable_uniform34_noise_monomial β))

/-- Repaired lane-change terminal cost `(y - 1) ^ 2 + 10 * θ ^ 2 + 10 ^ 7 * I(|θ| > π / 6)`
penalizing heading magnitudes exceeding `π / 6`. -/
@[nolint defsWithUnderscore]
noncomputable def laneChangeCost (s : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (s 1 - 1) ^ 2 + 10 * s 3 ^ 2 + if |s 3| > Real.pi / 6 then 10 ^ 7 else 0

/-- Definitional unfolding of `laneChangeCost`. -/
theorem laneChangeCost_def (s : EuclideanSpace ℝ (Fin 4)) :
    laneChangeCost s =
      (s 1 - 1) ^ 2 + 10 * s 3 ^ 2 + if |s 3| > Real.pi / 6 then 10 ^ 7 else 0 := by rfl

/-- Literal lane-change cost formula `(y - 1) ^ 2 + 10 * θ ^ 2 + 10 ^ 7 * I(|θ - π / 6| > 0)`
written in Section 4.2 of the paper. -/
@[nolint defsWithUnderscore]
noncomputable def laneChangeCostPaper (s : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (s 1 - 1) ^ 2 + 10 * s 3 ^ 2 + if |s 3 - Real.pi / 6| > 0 then 10 ^ 7 else 0

/-- Definitional unfolding of `laneChangeCostPaper`. -/
theorem laneChangeCostPaper_def (s : EuclideanSpace ℝ (Fin 4)) :
    laneChangeCostPaper s =
      (s 1 - 1) ^ 2 + 10 * s 3 ^ 2 + if |s 3 - Real.pi / 6| > 0 then 10 ^ 7 else 0 := by rfl

/-- Comparison of `laneChangeCost` and `laneChangeCostPaper` at the aligned goal state `θ = 0`
versus the tilted state `θ = π / 6`, showing why the heading penalty requires `|θ| > π / 6`
rather than `|θ - π / 6| > 0`. -/
theorem laneChangeCost_goal_lt_tilted (x v : ℝ) :
    let sGoal : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x, 1, v, 0]
    let sTilted : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x, 1, v, Real.pi / 6]
    laneChangeCost sGoal = 0 ∧
    laneChangeCost sTilted = 10 * (Real.pi / 6) ^ 2 ∧
    laneChangeCost sGoal < laneChangeCost sTilted ∧
    laneChangeCostPaper sTilted = 10 * (Real.pi / 6) ^ 2 ∧
    laneChangeCostPaper sGoal = 10 ^ 7 ∧
    laneChangeCostPaper sTilted < laneChangeCostPaper sGoal := by
  intro sGoal sTilted
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hpiFour : Real.pi < 4 := Real.pi_lt_four
  have hs1 : sGoal 1 = 1 := rfl
  have hs3 : sGoal 3 = 0 := rfl
  have ht1 : sTilted 1 = 1 := rfl
  have ht3 : sTilted 3 = Real.pi / 6 := rfl
  have hGoalCost : laneChangeCost sGoal = 0 := by
    rw [laneChangeCost_def, hs1, hs3,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [abs_zero, not_lt]; positivity)]
    norm_num
  have hTiltedCost : laneChangeCost sTilted = 10 * (Real.pi / 6) ^ 2 := by
    rw [laneChangeCost_def, ht1, ht3,
      ite_eq_right_iff.mpr fun h ↦
        absurd h (by rw [abs_of_pos (by positivity)]; exact lt_irrefl _)]
    norm_num
  have hTiltedPaper : laneChangeCostPaper sTilted = 10 * (Real.pi / 6) ^ 2 := by
    rw [laneChangeCostPaper_def]
    simp [sTilted]
  have hGoalPaper : laneChangeCostPaper sGoal = 10 ^ 7 := by
    rw [laneChangeCostPaper_def, hs1, hs3,
      ite_eq_left_iff.mpr fun h ↦
        absurd (by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]; positivity) h]
    norm_num
  refine ⟨hGoalCost, hTiltedCost, ?_, hTiltedPaper, hGoalPaper, ?_⟩
  · rw [hGoalCost, hTiltedCost]
    positivity
  · rw [hTiltedPaper, hGoalPaper]
    nlinarith

/-- Exact Section 4.2 risk bounds for `Δ_o = 1 / 10`, `Δ_tube = 1 / 1000`, `N = 133` cycles,
`M = 200` estimated max cycles, and total risk budget `Δ = 3 / 10`. -/
theorem exp2_risk_numbers :
    let Δ_o : ℝ := 1 / 10
    let Δ_tube : ℝ := 1 / 1000
    let N : ℕ := 133
    let M : ℕ := 200
    let Δ : ℝ := 3 / 10
    22459 / 100000 < Δ_o + (1 - (1 - Δ_tube) ^ N) ∧
    Δ_o + (1 - (1 - Δ_tube) ^ N) < 22461 / 100000 ∧
    Δ_o + (N : ℝ) * Δ_tube = 233 / 1000 ∧
    Δ_o + (M : ℝ) * Δ_tube = Δ ∧
    Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ Δ_o + (N : ℝ) * Δ_tube ∧
    Δ_o + (N : ℝ) * Δ_tube ≤ Δ_o + (M : ℝ) * Δ_tube ∧
    Δ_o + (M : ℝ) * Δ_tube ≤ Δ := by
  intro Δ_o Δ_tube N M Δ
  obtain ⟨h1, h2, h3⟩ := riskAllocation_paper_algebra (N := N) (M := M) (by omega)
    (by norm_num : (0 : ℝ) ≤ Δ_tube) (by norm_num : Δ_tube ≤ 1) (by norm_num : Δ_o + M * Δ_tube ≤ Δ)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, h1, h2, h3⟩

private lemma isSOSTubeCertificate_laneVehicleObstacle_of_outerQuad
    (traj : PolyTrajectory 4) (Q : Matrix (Fin 4) (Fin 4) ℝ) (t₀ tf cx cy : ℝ)
    (σ₀ σ₁ σ₂ : MvPolynomial (Unit ⊕ Fin 4) ℝ)
    (hσ₀ : IsSumSq σ₀) (hσ₁ : IsSumSq σ₁) (hσ₂ : IsSumSq σ₂)
    (hcert : -tubeSubstHom traj (laneVehicleOuterQuad cx cy) =
      σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q) :
    IsSOSTubeCertificate
      (secondMomentPoly uniform34Measure (fun w _ ↦ w) (laneVehicleObstacle cx cy))
      (firstMomentPoly uniform34Measure (fun w _ ↦ w) (laneVehicleObstacle cx cy))
      Q traj (1 / 10) t₀ tf := by
  have hmom : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ 2 * (laneVehicleObstacle cx cy).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, (fun w _ : ℝ ↦ w) ω j ^ β j) uniform34Measure :=
    fun β _ ↦ integrable_uniform34_noise_monomial β
  have hmom1 : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ (laneVehicleObstacle cx cy).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, (fun w _ : ℝ ↦ w) ω j ^ β j) uniform34Measure :=
    fun β hβ ↦ hmom β
      (hβ.trans (Nat.le_mul_of_pos_left (laneVehicleObstacle cx cy).totalDegree two_pos))
  let R : MvPolynomial (Fin 4 ⊕ Unit) ℝ :=
    (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C cx) ^ 2 +
      MvPolynomial.C 4 * (MvPolynomial.X (Sum.inl 1) - MvPolynomial.C cy) ^ 2
  have hOuterEq : laneVehicleOuterQuad cx cy = MvPolynomial.C (1 / 5 : ℝ) - R := rfl
  have hP2_eq : firstMomentPoly uniform34Measure (fun w _ ↦ w) (laneVehicleObstacle cx cy) =
      MvPolynomial.C (37 / 300 : ℝ) - R := by
    refine stateTimePoly_ext_of_eval fun x t ↦ ?_
    rw [evalStateTimePoly_firstMomentPoly _ _ _ x t hmom1]
    have hval : negObstacleRV (laneVehicleObstacle cx cy) (fun w _ ↦ w) x t =
        fun ω ↦ 0 * ω ^ 4 + 1 * ω ^ 2 + (-((x 0 - cx) ^ 2 + 4 * (x 1 - cy) ^ 2)) := by
      ext ω
      simp
      ring
    rw [hval, integral_uniform34_quad_poly]
    simp only [R, evalStateTimePoly_sub, evalStateTimePoly_C, evalStateTimePoly_add,
      evalStateTimePoly_mul, evalStateTimePoly_pow, evalStateTimePoly_X_state]
    ring
  have hP1_eq : secondMomentPoly uniform34Measure (fun w _ ↦ w) (laneVehicleObstacle cx cy) =
      R ^ 2 - MvPolynomial.C (37 / 150 : ℝ) * R + MvPolynomial.C (781 / 50000 : ℝ) := by
    refine stateTimePoly_ext_of_eval fun x t ↦ ?_
    rw [evalStateTimePoly_secondMomentPoly _ _ _ x t hmom]
    let dSq : ℝ := (x 0 - cx) ^ 2 + 4 * (x 1 - cy) ^ 2
    have hval : (fun ω ↦ negObstacleRV (laneVehicleObstacle cx cy) (fun w _ ↦ w) x t ω ^ 2) =
        fun ω ↦ 1 * ω ^ 4 + (-2 * dSq) * ω ^ 2 + dSq ^ 2 := by
      ext ω
      simp [dSq]
      ring
    rw [hval, integral_uniform34_quad_poly]
    simp only [R, evalStateTimePoly_add, evalStateTimePoly_sub, evalStateTimePoly_C,
      evalStateTimePoly_mul, evalStateTimePoly_pow, evalStateTimePoly_X_state, dSq]
    ring
  let H : MvPolynomial (Unit ⊕ Fin 4) ℝ :=
    σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q
  have hRSub : tubeSubstHom traj R = MvPolynomial.C (1 / 5 : ℝ) + H := by
    have h1 : -tubeSubstHom traj (MvPolynomial.C (1 / 5 : ℝ) - R) = H := by
      rwa [← hOuterEq]
    rw [map_sub, tubeSubstHom_C, neg_sub] at h1
    calc tubeSubstHom traj R
        = MvPolynomial.C (1 / 5 : ℝ) + (tubeSubstHom traj R - MvPolynomial.C (1 / 5 : ℝ)) := by
          ring
      _ = MvPolynomial.C (1 / 5 : ℝ) + H := by rw [h1]
  let τ₀ : MvPolynomial (Unit ⊕ Fin 4) ℝ :=
    MvPolynomial.C (989 / 4500000 : ℝ) + MvPolynomial.C (23 / 1500 : ℝ) * σ₀ +
      MvPolynomial.C (1 / 10 : ℝ) * H ^ 2
  let τ₁ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.C (23 / 1500 : ℝ) * σ₁
  let τ₂ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.C (23 / 1500 : ℝ) * σ₂
  let τ₃ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.C (23 / 300 : ℝ) + σ₀
  have hτ₀ : IsSumSq τ₀ :=
    ((isSumSq_const (by norm_num)).add ((isSumSq_const (by norm_num)).mul hσ₀)).add
      ((isSumSq_const (by norm_num)).mul (IsSquare.sq H).isSumSq)
  have hτ₁ : IsSumSq τ₁ := (isSumSq_const (by norm_num)).mul hσ₁
  have hτ₂ : IsSumSq τ₂ := (isSumSq_const (by norm_num)).mul hσ₂
  have hτ₃ : IsSumSq τ₃ := (isSumSq_const (by norm_num)).add hσ₀
  rw [isSOSTubeCertificate_iff]
  refine ⟨τ₀, τ₁, τ₂, τ₃, σ₁, σ₂, hτ₀, hτ₁, hτ₂, hτ₃, hσ₁, hσ₂, ?_, ?_⟩
  · rw [hP2_eq, hP1_eq]
    simp only [map_sub, map_add, map_mul, map_pow, tubeSubstHom_C]
    rw [hRSub]
    apply MvPolynomial.funext
    intro v
    simp only [τ₀, τ₁, τ₂, H, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C]
    ring
  · rw [hP2_eq, map_sub, tubeSubstHom_C, neg_sub, hRSub]
    apply MvPolynomial.funext
    intro v
    simp only [τ₃, H, map_add, map_sub, map_mul, MvPolynomial.eval_C]
    ring

private lemma exp2_traj_subst (c : ℕ) :
    let traj : PolyTrajectory 4 :=
      ![Polynomial.C (2 * (c : ℝ)) + Polynomial.C (1 / 10) * Polynomial.X, 0,
        Polynomial.C 1 + Polynomial.C 9 * Polynomial.X, 0]
    tubeSubstHom traj (MvPolynomial.X (Sum.inl 0)) =
      MvPolynomial.C (2 * (c : ℝ)) + MvPolynomial.C (1 / 10 : ℝ) * MvPolynomial.X (Sum.inl ()) +
        MvPolynomial.X (Sum.inr 0) ∧
    tubeSubstHom traj (MvPolynomial.X (Sum.inl 1)) = MvPolynomial.X (Sum.inr 1) := by
  intro traj
  refine ⟨tubeSubstHom_X_state_linear traj 0 (2 * (c : ℝ)) (1 / 10) rfl,
    tubeSubstHom_X_state_zero traj 1 rfl⟩

private lemma ellipsoidGenPoly_four_smul_one_dim4 :
    ellipsoidGenPoly ((4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      1 - MvPolynomial.C 4 *
        (MvPolynomial.X (Sum.inr 0) ^ 2 + MvPolynomial.X (Sum.inr 1) ^ 2 +
          MvPolynomial.X (Sum.inr 2) ^ 2 + MvPolynomial.X (Sum.inr 3) ^ 2) := by
  apply MvPolynomial.funext
  intro v
  rw [ellipsoidGenPoly_def]
  simp [Fin.sum_univ_four]
  ring

private lemma exp2_outerQuad_sos_top_left (c : ℕ) :
    let Q : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let traj : PolyTrajectory 4 :=
      ![Polynomial.C (2 * (c : ℝ)) + Polynomial.C (1 / 10) * Polynomial.X, 0,
        Polynomial.C 1 + Polynomial.C 9 * Polynomial.X, 0]
    ∃ σ₀ σ₁ σ₂ : MvPolynomial (Unit ⊕ Fin 4) ℝ,
      IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧
      -tubeSubstHom traj (laneVehicleOuterQuad (2 * (c : ℝ)) 1) =
        σ₀ + σ₁ * timeIntervalPoly 0 1 + σ₂ * ellipsoidGenPoly Q := by
  intro Q traj
  let T : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inl ())
  let Y₀ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inr 0)
  let Y₁ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inr 1)
  let Y₂ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inr 2)
  let Y₃ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inr 3)
  let σ₀ : MvPolynomial (Unit ⊕ Fin 4) ℝ :=
    MvPolynomial.C (4 / 5 : ℝ) +
      (MvPolynomial.C (1 / 10 : ℝ) * T + Y₀) ^ 2 +
      MvPolynomial.C 2 * (MvPolynomial.C 2 * Y₁ - 1) ^ 2 +
      MvPolynomial.C 4 * Y₀ ^ 2 + MvPolynomial.C 4 * Y₂ ^ 2 + MvPolynomial.C 4 * Y₃ ^ 2
  have hσ₀ : IsSumSq σ₀ :=
    (((((isSumSq_const (by norm_num)).add (IsSquare.sq _).isSumSq).add
      ((isSumSq_const (by norm_num)).mul (IsSquare.sq _).isSumSq)).add
      ((isSumSq_const (by norm_num)).mul (IsSquare.sq _).isSumSq)).add
      ((isSumSq_const (by norm_num)).mul (IsSquare.sq _).isSumSq)).add
      ((isSumSq_const (by norm_num)).mul (IsSquare.sq _).isSumSq)
  refine ⟨σ₀, 0, 1, hσ₀, IsSumSq.zero, IsSumSq.one, ?_⟩
  obtain ⟨hsub0, hsub1⟩ := exp2_traj_subst c
  rw [laneVehicleOuterQuad_def]
  simp only [map_sub, map_add, map_mul, map_pow, tubeSubstHom_C, neg_sub]
  rw [hsub0, hsub1]
  apply MvPolynomial.funext
  intro v
  simp only [σ₀, timeIntervalPoly_def, Q, ellipsoidGenPoly_four_smul_one_dim4,
    map_zero, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    MvPolynomial.eval_X, MvPolynomial.eval_C, T, Y₀, Y₁, Y₂, Y₃]
  ring

private lemma exp2_outerQuad_sos_ahead (c : ℕ) (cy : ℝ) :
    let Q : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let traj : PolyTrajectory 4 :=
      ![Polynomial.C (2 * (c : ℝ)) + Polynomial.C (1 / 10) * Polynomial.X, 0,
        Polynomial.C 1 + Polynomial.C 9 * Polynomial.X, 0]
    ∃ σ₀ σ₁ σ₂ : MvPolynomial (Unit ⊕ Fin 4) ℝ,
      IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧
      -tubeSubstHom traj (laneVehicleOuterQuad (2 * (c : ℝ) + 2) cy) =
        σ₀ + σ₁ * timeIntervalPoly 0 1 + σ₂ * ellipsoidGenPoly Q := by
  intro Q traj
  let T : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inl ())
  let Y₀ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inr 0)
  let Y₁ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inr 1)
  let Y₂ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inr 2)
  let Y₃ : MvPolynomial (Unit ⊕ Fin 4) ℝ := MvPolynomial.X (Sum.inr 3)
  let S₁ : MvPolynomial (Unit ⊕ Fin 4) ℝ :=
    MvPolynomial.C (1 / 10 : ℝ) * (1 - T) ^ 2 +
      MvPolynomial.C (1 / 4 : ℝ) * (1 - MvPolynomial.C 2 * Y₀) ^ 2 +
      Y₁ ^ 2 + Y₂ ^ 2 + Y₃ ^ 2
  let G₁ : MvPolynomial (Unit ⊕ Fin 4) ℝ :=
    MvPolynomial.C (1 / 10 : ℝ) * timeIntervalPoly (n := 4) 0 1 +
      MvPolynomial.C (1 / 4 : ℝ) * ellipsoidGenPoly Q
  let σ₀ : MvPolynomial (Unit ⊕ Fin 4) ℝ :=
    MvPolynomial.C (44 / 25 : ℝ) + MvPolynomial.C (14 / 5 : ℝ) * S₁ +
      (S₁ + G₁) ^ 2 + (MvPolynomial.C 2 * (Y₁ - MvPolynomial.C cy)) ^ 2
  have hS₁ : IsSumSq S₁ :=
    ((((isSumSq_const (by norm_num)).mul (IsSquare.sq _).isSumSq).add
      ((isSumSq_const (by norm_num)).mul (IsSquare.sq _).isSumSq)).add
      (IsSquare.sq Y₁).isSumSq).add (IsSquare.sq Y₂).isSumSq |>.add (IsSquare.sq Y₃).isSumSq
  have hσ₀ : IsSumSq σ₀ :=
    (((isSumSq_const (by norm_num)).add ((isSumSq_const (by norm_num)).mul hS₁)).add
      (IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq
  refine ⟨σ₀, MvPolynomial.C (7 / 25 : ℝ), MvPolynomial.C (7 / 10 : ℝ),
    hσ₀, isSumSq_const (by norm_num), isSumSq_const (by norm_num), ?_⟩
  obtain ⟨hsub0, hsub1⟩ := exp2_traj_subst c
  rw [laneVehicleOuterQuad_def]
  simp only [map_sub, map_add, map_mul, map_pow, tubeSubstHom_C, neg_sub]
  rw [hsub0, hsub1]
  apply MvPolynomial.funext
  intro v
  simp only [σ₀, S₁, G₁, timeIntervalPoly_def, Q, ellipsoidGenPoly_four_smul_one_dim4,
    map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    MvPolynomial.eval_X, MvPolynomial.eval_C, T, Y₀, Y₁, Y₂, Y₃]
  ring

/-- **Section 4.2 End-to-End Ground Vehicle Lane-Changing Witness**: verifies a closed-loop 4D
ground vehicle rollout (`groundVehicleStep` with feedback-linearizing tracking controller
`groundVehicleTrackingPrimitive`) against three surrounding uncertain vehicles
(`laneVehicleObstacle`) under `uniform34Measure` (`Uniform[0.3, 0.4]`) via quadratic outer
approximations (`laneVehicleOuterQuad`, `ellipsoidTube_subset_jointRiskContour_of_outerQuad`) and
`algorithm1_closedLoop_soundness` across `N = 2` planning cycles (`M = 2`, `K = 3`). -/
theorem exp2_groundVehicle_endToEnd_witness :
    let P_x := TauCeti.Probability.rademacherMeasure
    let P_w := uniform34Measure
    let dt : ℝ := 1 / 10
    let Q : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let traj : ℕ → PolyTrajectory 4 := fun c ↦
      ![Polynomial.C (2 * (c : ℝ)) + Polynomial.C (1 / 10) * Polynomial.X, 0,
        Polynomial.C 1 + Polynomial.C 9 * Polynomial.X, 0]
    let X : ℕ → ℝ → EuclideanSpace ℝ (Fin 4) := fun c ω_x ↦
      stochasticRollout (T := 1) (groundVehicleStep dt)
        (WithLp.toLp 2 ![2 * (c : ℝ), 0, 1, 0])
        (groundVehicleTrackingPrimitive dt (fun _ ↦ 10) (fun _ ↦ 0))
        (fun _ ↦ WithLp.toLp 2 ![ω_x, 0]) 1
    let w : ℕ → Fin 3 → ℝ → Fin 1 → ℝ := fun _ _ ω_w _ ↦ ω_w
    let p : ℕ → Fin 3 → ObstaclePoly 4 1 := fun c i ↦
      match i with
      | ⟨0, _⟩ => laneVehicleObstacle (2 * (c : ℝ)) 1
      | ⟨1, _⟩ => laneVehicleObstacle (2 * (c : ℝ) + 2) 1
      | ⟨2, _⟩ => laneVehicleObstacle (2 * (c : ℝ) + 2) 0
    (∀ c < 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ellipsoidTube Q (traj c) t ⊆ jointRiskContour P_w (w c) (p c) (1 / 10) t) ∧
    (P_x.prod P_w).real
      (⋃ c ∈ Finset.range 2, ⋃ i : Fin 3,
        {ω : ℝ × ℝ | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) 1}) ≤
      7 / 10 := by
  classical
  intro P_x P_w dt Q traj X w p
  let lib : PrimitiveLibrary 4 2 1 2 :=
    { primitives := fun _ ↦ groundVehicleTrackingPrimitive dt (fun _ ↦ 10) (fun _ ↦ 0)
      trajectories := fun c ↦ traj c.1
      shapeMatrices := fun _ ↦ Q
      cost := fun _ ↦ 0 }
  let q : ℕ → Fin 3 → StateTimePoly 4 := fun c i ↦
    match i with
    | ⟨0, _⟩ => laneVehicleOuterQuad (2 * (c : ℝ)) 1
    | ⟨1, _⟩ => laneVehicleOuterQuad (2 * (c : ℝ) + 2) 1
    | ⟨2, _⟩ => laneVehicleOuterQuad (2 * (c : ℝ) + 2) 0
  have hOuterCert : ∀ c : ℕ, ∀ i : Fin 3,
      ∃ σ₀ σ₁ σ₂ : TubeSOSPoly 4,
        IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧
        -tubeSubstHom (traj c) (q c i) =
          σ₀ + σ₁ * timeIntervalPoly 0 1 + σ₂ * ellipsoidGenPoly Q := by
    intro c i
    fin_cases i
    · exact exp2_outerQuad_sos_top_left c
    · exact exp2_outerQuad_sos_ahead c 1
    · exact exp2_outerQuad_sos_ahead c 0
  have hOuterSub : ∀ c : ℕ, ∀ i : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      {s | evalStateTimePoly (q c i) s t ≤ 0} ⊆
        innerRiskContour P_w (w c i) (p c i) (1 / 10) t := by
    intro c i t _
    fin_cases i
    · exact laneVehicleOuterQuad_subset_innerRiskContour (2 * (c : ℝ)) 1 t
    · exact laneVehicleOuterQuad_subset_innerRiskContour (2 * (c : ℝ) + 2) 1 t
    · exact laneVehicleOuterQuad_subset_innerRiskContour (2 * (c : ℝ) + 2) 0 t
  have hmom : ∀ c < 2, ∀ (i : Fin 3) (β : Fin 1 →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin 1, w c i ω_w j ^ β j) P_w :=
    fun _ _ _ β _ ↦ integrable_uniform34_noise_monomial β
  have hJointRC : ∀ c < 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ellipsoidTube Q (traj c) t ⊆ jointRiskContour P_w (w c) (p c) (1 / 10) t := by
    intro c hc
    choose σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂ hcert using hOuterCert c
    exact ellipsoidTube_subset_jointRiskContour_of_outerQuad P_w (w c) (p c) (q c)
      Q (traj c) (1 / 10) 0 1 (hmom c hc) (hOuterSub c) σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂ hcert
  refine ⟨hJointRC, ?_⟩
  let k_c : ℕ → Fin 2 := fun c ↦ if c = 0 then 0 else 1
  have hTrajEq : ∀ c < 2, lib.trajectories (k_c c) = traj c := by
    intro c hc
    have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl <;> rfl
  have hsos : ∀ c < 2, IsJointSOSTubeCertificate
      (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
      (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
      (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (1 / 10) 0 1 := by
    intro c hc
    rw [isJointSOSTubeCertificate_iff]
    intro i
    rw [hTrajEq c hc]
    obtain ⟨σ₀, σ₁, σ₂, hσ₀, hσ₁, hσ₂, hcert⟩ := hOuterCert c i
    fin_cases i
    · exact isSOSTubeCertificate_laneVehicleObstacle_of_outerQuad (traj c) Q 0 1
        (2 * (c : ℝ)) 1 σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂ hcert
    · exact isSOSTubeCertificate_laneVehicleObstacle_of_outerQuad (traj c) Q 0 1
        (2 * (c : ℝ) + 2) 1 σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂ hcert
    · exact isSOSTubeCertificate_laneVehicleObstacle_of_outerQuad (traj c) Q 0 1
        (2 * (c : ℝ) + 2) 0 σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂ hcert
  have hpos : ∀ c < 2, ∀ i : Fin 3, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s := by
    intro c hc i s hs x hx
    rw [hTrajEq c hc] at hx
    have hxInner : x ∈ innerRiskContour P_w (w c i) (p c i) (1 / 10) s := by
      obtain ⟨σ₀, σ₁, σ₂, hσ₀, hσ₁, hσ₂, hcert⟩ := hOuterCert c i
      exact ellipsoidTube_subset_innerRiskContour_of_outerQuad P_w (w c i) (p c i) (q c i)
        Q (traj c) (1 / 10) 0 1 (hOuterSub c i) σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂ hcert s hs hx
    exact (mem_innerRiskContour_iff_momentPoly P_w (w c i) (p c i) (1 / 10) s x
      (hmom c hc i)).mp hxInner |>.2.1
  have hdt : dt ≠ 0 := by norm_num [dt]
  have hXEq : ∀ c (ω_x : ℝ), X c ω_x =
      WithLp.toLp 2 ![2 * (c : ℝ) + 1 / 10, 0, 10 + ω_x / 10, 0] := by
    intro c ω_x
    dsimp [X]
    have hcast : (0 : Fin 1).castSucc = 0 := rfl
    change stochasticRollout (groundVehicleStep dt)
      (WithLp.toLp 2 ![2 * (c : ℝ), 0, 1, 0])
      (groundVehicleTrackingPrimitive dt (fun _ ↦ 10) (fun _ ↦ 0))
      (fun _ ↦ WithLp.toLp 2 ![ω_x, 0]) (0 : Fin 1).succ = _
    rw [stochasticRollout_succ, hcast, stochasticRollout_zero,
      groundVehicleTrackingPrimitive_apply, groundVehicleStep_tracking_closedLoop hdt]
    ext j
    fin_cases j
    · dsimp
      simp [dt]
    · dsimp
      simp
    · dsimp
      simp [dt]
      ring
    · dsimp
      simp [dt]
  have hXMeas : ∀ c < 2, Measurable (X c) := by
    intro c _
    have hEq : X c = fun ω_x : ℝ ↦
        WithLp.toLp 2 ![2 * (c : ℝ) + 1 / 10, 0, 10 + ω_x / 10, 0] := funext (hXEq c)
    rw [hEq]
    fun_prop
  have hwMeas : ∀ c < 2, ∀ i : Fin 3, Measurable (w c i) :=
    fun _ _ _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hCont : (1 - (1 / 100 : ℝ)) ^ 2 ≤
      P_x.real (⋂ c ∈ Finset.range 2, {ω_x |
        X c ω_x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) 1}) := by
    have hSub : {(-1 : ℝ), (1 : ℝ)} ⊆ ⋂ c ∈ Finset.range 2, {ω_x |
        X c ω_x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) 1} := by
      intro ω_x hω
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
      intro c hc
      rw [hTrajEq c hc]
      change X c ω_x ∈ ellipsoidTube Q (traj c) 1
      rw [mem_ellipsoidTube_smul_one_iff]
      have hNormSq : ‖X c ω_x - evalPolyTraj (traj c) 1‖ ^ 2 = (ω_x / 10) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 ↦ ℝ), Fin.sum_univ_four, hXEq c ω_x]
        dsimp [traj, evalPolyTraj_apply]
        norm_num
      rw [hNormSq]
      rcases hω with rfl | rfl <;> norm_num
    have hMono := measureReal_mono hSub (measure_ne_top P_x _)
    have hPair : P_x.real {(-1 : ℝ), (1 : ℝ)} = 1 := rademacherMeasure_real_pair_neg_one_one
    linarith
  exact algorithm1_closedLoop_soundness P_x P_w (N := 2) (M := 2) (K := 3) le_rfl
    lib X hXMeas w hwMeas p (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ by simp) k_c
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmom hsos hpos hCont

end Experiment2GroundVehicle

end Papers.arxiv_2303_01631
