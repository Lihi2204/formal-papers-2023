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

public import Papers.arxiv_2303_01631.MotionPrimitives
public import Papers.arxiv_2303_01631.RiskContour
public import Papers.arxiv_2303_01631.TubeVerification

import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2303_01631.RiskBounds

/-!
# Online Execution, Pruning, Binary Search, and Closed-Loop Algorithm 1 Soundness

This module formalizes the online execution optimizations and end-to-end closed-loop safety
guarantees for real-time tube-based non-Gaussian risk-bounded motion planning from Han, Jasour,
and Williams (`arXiv:2303.01631v2`):

1. **Motion primitive library and objective-ranked selection**:
   - Pure-data `PrimitiveLibrary` storing offline closed-loop motion primitives, fitted polynomial
     nominal trajectories, ellipsoidal tube shape matrices, and online ranking costs, together with
     tube and nominal evaluation helpers (`PrimitiveLibrary.tube`, `PrimitiveLibrary.evalNominal`).
   - `selectBestFeasiblePrimitive`, selecting a feasible motion primitive of minimum cost when one
     exists, with completeness (`selectBestFeasiblePrimitive_isSome_iff`), feasibility
     (`selectBestFeasiblePrimitive_feasible`), cost optimality
     (`selectBestFeasiblePrimitive_optimal`), and SOS risk-contour safety
     (`selectBestFeasiblePrimitive_sos_safe`, `selectBestFeasiblePrimitive_sos_safe_strict`).
2. **Distant-obstacle pruning**:
   - Pointwise and tube-wide safety of obstacles strictly positive on an ellipsoidal tube
     (`distantObstacle_collision_prob_zero`, `distantObstacle_subset_riskContour`,
     `distantObstacle_subset_innerRiskContour`), random-radius ball obstacle polynomial
     (`ballObstaclePoly`, `distantBallObstacle_subset_riskContour`, `distantBallObstacle_safe`,
     `distantBallObstacle_of_center_dist`), and combined near/distant multi-obstacle certification
     (`jointSafety_of_near_and_distant`).
3. **Left-to-right ordered primitive binary search**:
   - Midpoint bisection step `orderedSearchStep` and recursive search `orderedPrimitiveSearch`,
     proving unconditional soundness (`orderedPrimitiveSearch_feasible`), completeness and leftmost
     optimality under monotone feasibility (`orderedPrimitiveSearch_complete_of_monotone`,
     `orderedPrimitiveSearch_eq_some_of_monotone`), and completeness under antitone feasibility
     (`orderedPrimitiveSearch_complete_of_antitone`).
4. **Closed-loop online execution and Algorithm 1 end-to-end soundness**:
   - Single-cycle product-space SOS collision probability bounds
     (`onlineCycle_sos_collision_prob_le`, `onlineCycle_sos_collision_prob_le_of_div`,
     `onlineCycle_rollout_sos_collision_prob_le`).
   - Full `N`-cycle closed-loop soundness of Algorithm 1 under user-side risk allocation
     (`algorithm1_closedLoop_soundness`, `algorithm1_closedLoop_soundness_of_div`, and
     `algorithm1_onlineSelection_soundness`), together with non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2303_01631.PrimitiveLibrary`,
  `Papers.arxiv_2303_01631.PrimitiveLibrary.tube`,
  `Papers.arxiv_2303_01631.PrimitiveLibrary.evalNominal`,
  `Papers.arxiv_2303_01631.selectBestFeasiblePrimitive`,
  `Papers.arxiv_2303_01631.selectBestFeasiblePrimitive_isSome_iff`,
  `Papers.arxiv_2303_01631.selectBestFeasiblePrimitive_feasible`,
  `Papers.arxiv_2303_01631.selectBestFeasiblePrimitive_optimal`,
  `Papers.arxiv_2303_01631.selectBestFeasiblePrimitive_sos_safe`.
- `Papers.arxiv_2303_01631.distantObstacle_subset_riskContour`,
  `Papers.arxiv_2303_01631.distantObstacle_subset_innerRiskContour`,
  `Papers.arxiv_2303_01631.ballObstaclePoly`,
  `Papers.arxiv_2303_01631.distantBallObstacle_subset_riskContour`,
  `Papers.arxiv_2303_01631.distantBallObstacle_safe`,
  `Papers.arxiv_2303_01631.jointSafety_of_near_and_distant`.
- `Papers.arxiv_2303_01631.orderedSearchStep`,
  `Papers.arxiv_2303_01631.orderedPrimitiveSearch`,
  `Papers.arxiv_2303_01631.orderedPrimitiveSearch_feasible`,
  `Papers.arxiv_2303_01631.orderedPrimitiveSearch_complete_of_monotone`,
  `Papers.arxiv_2303_01631.orderedPrimitiveSearch_complete_of_antitone`.
- `Papers.arxiv_2303_01631.onlineCycle_sos_collision_prob_le`,
  `Papers.arxiv_2303_01631.onlineCycle_sos_collision_prob_le_of_div`,
  `Papers.arxiv_2303_01631.algorithm1_closedLoop_soundness`,
  `Papers.arxiv_2303_01631.algorithm1_closedLoop_soundness_of_div`,
  `Papers.arxiv_2303_01631.algorithm1_onlineSelection_soundness`.

## Source correspondence

In `arXiv:2303.01631v2`:
- Section 3.5 (`sec/method/method_5_online_execution.tex`):
  - Offline primitive library and cost-ranked selection (lines 1--6, 14): `PrimitiveLibrary`,
    `selectBestFeasiblePrimitive`, `selectBestFeasiblePrimitive_feasible`,
    `selectBestFeasiblePrimitive_optimal`, `selectBestFeasiblePrimitive_sos_safe`.
  - Left-to-right ordered primitive binary search (bullet 1, line 9): `orderedSearchStep`,
    `orderedPrimitiveSearch`, `orderedPrimitiveSearch_feasible`,
    `orderedPrimitiveSearch_complete_of_monotone`, `orderedPrimitiveSearch_complete_of_antitone`.
  - Distant-obstacle pruning (bullet 2, line 11): `distantObstacle_subset_riskContour`,
    `distantObstacle_subset_innerRiskContour`, `ballObstaclePoly`, `distantBallObstacle_safe`,
    `jointSafety_of_near_and_distant`.
- Section 3.6 (`sec/method/method_6_summary.tex`, Algorithm 1, lines 58--72):
  - Single-cycle and multi-cycle closed-loop online execution guarantees:
    `onlineCycle_sos_collision_prob_le`, `onlineCycle_sos_collision_prob_le_of_div`,
    `algorithm1_closedLoop_soundness`, `algorithm1_closedLoop_soundness_of_div`.

## Formalization notes

- As noted in `Papers.arxiv_2303_01631.RiskBounds`, Eqs. (22)--(24)
  (`sec/method/method_6_summary.tex`, lines 28--38) omit the cycle-count factor
  $N$ (and obstacle-count factor $K$ under unscaled per-obstacle thresholds) on $\Delta_o$ in the
  multi-cycle union bound. Accordingly, `algorithm1_closedLoop_soundness` assumes the repaired
  user-side budget `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ` (and
  `algorithm1_closedLoop_soundness_of_div` assumes `(M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ` under
  per-obstacle SOS thresholds `Δ_o / K`).
-/

public section

namespace Papers.arxiv_2303_01631

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

/-! ### 1. Motion Primitive Library and Objective-Ranked Selection -/

section PrimitiveLibraryAndSelection

/-- Offline library of `K` closed-loop motion primitives of horizon `T`, state dimension `n`, and
control dimension `m`, paired with polynomial nominal trajectories, ellipsoidal tube shape
matrices, and online ranking costs. -/
@[ext]
structure PrimitiveLibrary (n m T K : ℕ) where
  /-- Closed-loop feedback motion primitives `k ↦ mp_k`. -/
  primitives : Fin K → MotionPrimitive n m T
  /-- Fitted polynomial nominal trajectories `k ↦ P_k(t)`. -/
  trajectories : Fin K → PolyTrajectory n
  /-- Ellipsoidal tube shape matrices `k ↦ Q_k`. -/
  shapeMatrices : Fin K → Matrix (Fin n) (Fin n) ℝ
  /-- Online ranking costs `k ↦ J_k` (lower cost is preferred). -/
  cost : Fin K → ℝ

attribute [nolint defsWithUnderscore] PrimitiveLibrary.primitives PrimitiveLibrary.trajectories
attribute [nolint defsWithUnderscore] PrimitiveLibrary.shapeMatrices PrimitiveLibrary.cost

/-- Ellipsoidal safety tube cross-section of library entry `k` at time `t`. -/
@[nolint defsWithUnderscore] noncomputable def PrimitiveLibrary.tube {n m T K : ℕ}
    (lib : PrimitiveLibrary n m T K) (k : Fin K) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ellipsoidTube (lib.shapeMatrices k) (lib.trajectories k) t

/-- Definitional unfolding of `PrimitiveLibrary.tube`. -/
theorem PrimitiveLibrary.tube_def {n m T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (k : Fin K) (t : ℝ) :
    lib.tube k t = ellipsoidTube (lib.shapeMatrices k) (lib.trajectories k) t := by rfl

/-- Membership characterization for `PrimitiveLibrary.tube`. -/
@[simp, grind =]
theorem PrimitiveLibrary.mem_tube_iff {n m T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (k : Fin K) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ lib.tube k t ↔ x ∈ ellipsoidTube (lib.shapeMatrices k) (lib.trajectories k) t := by rfl

/-- Nominal state evaluation `evalPolyTraj (lib.trajectories k) t` of library entry `k` at time
`t`. -/
@[nolint defsWithUnderscore] noncomputable def PrimitiveLibrary.evalNominal {n m T K : ℕ}
    (lib : PrimitiveLibrary n m T K) (k : Fin K) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  evalPolyTraj (lib.trajectories k) t

/-- Definitional unfolding of `PrimitiveLibrary.evalNominal`. -/
theorem PrimitiveLibrary.evalNominal_def {n m T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (k : Fin K) (t : ℝ) :
    lib.evalNominal k t = evalPolyTraj (lib.trajectories k) t := by rfl

/-- Coordinate evaluation of `PrimitiveLibrary.evalNominal`. -/
@[simp, grind =]
lemma PrimitiveLibrary.evalNominal_apply {n m T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (k : Fin K) (t : ℝ) (i : Fin n) :
    lib.evalNominal k t i = (lib.trajectories k i).eval t :=
  evalPolyTraj_apply (lib.trajectories k) t i

/-- Selects an index `k* : Fin K` minimizing `cost` over `{k : Fin K | feasible k}` when at
least one feasible primitive exists, returning `none` otherwise. -/
@[nolint defsWithUnderscore] noncomputable def selectBestFeasiblePrimitive {K : ℕ}
    (feasible : Fin K → Prop) [DecidablePred feasible] (cost : Fin K → ℝ) : Option (Fin K) :=
  if h : (Finset.univ.filter feasible).Nonempty then
    some (Classical.choose (Finset.exists_min_image (Finset.univ.filter feasible) cost h))
  else
    none

/-- Definitional unfolding of `selectBestFeasiblePrimitive`. -/
theorem selectBestFeasiblePrimitive_def {K : ℕ} (feasible : Fin K → Prop)
    [DecidablePred feasible] (cost : Fin K → ℝ) :
    selectBestFeasiblePrimitive feasible cost =
      if h : (Finset.univ.filter feasible).Nonempty then
        some (Classical.choose (Finset.exists_min_image (Finset.univ.filter feasible) cost h))
      else
        none := by rfl

/-- `selectBestFeasiblePrimitive feasible cost` returns `some k` if and only if at least one
primitive satisfies `feasible`. -/
@[simp, grind =]
theorem selectBestFeasiblePrimitive_isSome_iff {K : ℕ} (feasible : Fin K → Prop)
    [DecidablePred feasible] (cost : Fin K → ℝ) :
    (selectBestFeasiblePrimitive feasible cost).isSome ↔ ∃ k, feasible k := by
  rw [selectBestFeasiblePrimitive_def]
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨k, hk⟩ := h
    exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  · rw [Option.isSome_none]
    constructor
    · intro hFalse
      cases hFalse
    · rintro ⟨k, hk⟩
      exact False.elim (h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)

/-- `selectBestFeasiblePrimitive feasible cost = none` if and only if no primitive satisfies
`feasible`. -/
@[simp, grind =]
theorem selectBestFeasiblePrimitive_eq_none_iff {K : ℕ} (feasible : Fin K → Prop)
    [DecidablePred feasible] (cost : Fin K → ℝ) :
    selectBestFeasiblePrimitive feasible cost = none ↔ ∀ k, ¬ feasible k := by
  rw [← Option.not_isSome_iff_eq_none, selectBestFeasiblePrimitive_isSome_iff, not_exists]

/-- Any primitive index returned by `selectBestFeasiblePrimitive feasible cost` satisfies
`feasible`. -/
theorem selectBestFeasiblePrimitive_feasible {K : ℕ} {feasible : Fin K → Prop}
    [DecidablePred feasible] {cost : Fin K → ℝ} {k : Fin K}
    (hk : selectBestFeasiblePrimitive feasible cost = some k) :
    feasible k := by
  rw [selectBestFeasiblePrimitive_def] at hk
  split_ifs at hk with h
  have hspec :=
    Classical.choose_spec (Finset.exists_min_image (Finset.univ.filter feasible) cost h)
  have hEq :
      Classical.choose (Finset.exists_min_image (Finset.univ.filter feasible) cost h) = k :=
    Option.some.inj hk
  rw [← hEq]
  exact (Finset.mem_filter.mp hspec.1).2

/-- Any primitive index `k` returned by `selectBestFeasiblePrimitive feasible cost` achieves
minimum cost among all feasible primitives. -/
theorem selectBestFeasiblePrimitive_optimal {K : ℕ} {feasible : Fin K → Prop}
    [DecidablePred feasible] {cost : Fin K → ℝ} {k : Fin K}
    (hk : selectBestFeasiblePrimitive feasible cost = some k) :
    ∀ j : Fin K, feasible j → cost k ≤ cost j := by
  rw [selectBestFeasiblePrimitive_def] at hk
  split_ifs at hk with h
  have hspec :=
    Classical.choose_spec (Finset.exists_min_image (Finset.univ.filter feasible) cost h)
  have hEq :
      Classical.choose (Finset.exists_min_image (Finset.univ.filter feasible) cost h) = k :=
    Option.some.inj hk
  rw [← hEq]
  intro j hj
  exact hspec.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- **Objective-Ranked SOS Primitive Safety**: when feasibility is defined via
`IsJointSOSTubeCertificate` against `M` obstacles (with positive second moment `0 < P₁` on the
tube), any selected primitive `k*` guarantees
`ellipsoidTube (lib.shapeMatrices k*) (lib.trajectories k*) t ⊆ jointRiskContour P_w w p Δ_o t`
for all `t ∈ Set.Icc t₀ tf`. -/
theorem selectBestFeasiblePrimitive_sos_safe
    {Ω_w : Type*} [MeasurableSpace Ω_w] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n m d T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (w : Fin M → Ω_w → Fin d → ℝ) (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (Δ_o t₀ tf : ℝ)
    [DecidablePred fun k : Fin K ↦
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w i) (p i))
        (fun i ↦ firstMomentPoly P_w (w i) (p i))
        (lib.shapeMatrices k) (lib.trajectories k) Δ_o t₀ tf]
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) P_w)
    {kStar : Fin K}
    (hsel : selectBestFeasiblePrimitive
      (fun k : Fin K ↦
        IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w i) (p i))
          (fun i ↦ firstMomentPoly P_w (w i) (p i))
          (lib.shapeMatrices k) (lib.trajectories k) Δ_o t₀ tf)
      lib.cost = some kStar)
    (hpos : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices kStar) (lib.trajectories kStar) t,
        0 < evalStateTimePoly (secondMomentPoly P_w (w i) (p i)) x t) :
    ∀ t ∈ Set.Icc t₀ tf,
      ellipsoidTube (lib.shapeMatrices kStar) (lib.trajectories kStar) t ⊆
        jointRiskContour P_w w p Δ_o t :=
  ellipsoidTube_subset_jointRiskContour_of_sos P_w w p
    (lib.shapeMatrices kStar) (lib.trajectories kStar) Δ_o t₀ tf hmom
    (selectBestFeasiblePrimitive_feasible hsel) hpos

/-- **Strict-Mean Objective-Ranked SOS Primitive Safety**: under strict negativity of the
first-moment polynomial `evalStateTimePoly (firstMomentPoly P_w (w i) (p i)) x t < 0` on the
selected tube, second-moment positivity holds automatically and any selected primitive `k*`
guarantees `ellipsoidTube (lib.shapeMatrices kStar) (lib.trajectories kStar) t ⊆
jointRiskContour P_w w p Δ_o t` for all `t ∈ Set.Icc t₀ tf`. -/
theorem selectBestFeasiblePrimitive_sos_safe_strict
    {Ω_w : Type*} [MeasurableSpace Ω_w] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n m d T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (w : Fin M → Ω_w → Fin d → ℝ) (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (Δ_o t₀ tf : ℝ)
    [DecidablePred fun k : Fin K ↦
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w i) (p i))
        (fun i ↦ firstMomentPoly P_w (w i) (p i))
        (lib.shapeMatrices k) (lib.trajectories k) Δ_o t₀ tf]
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) P_w)
    {kStar : Fin K}
    (hsel : selectBestFeasiblePrimitive
      (fun k : Fin K ↦
        IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w i) (p i))
          (fun i ↦ firstMomentPoly P_w (w i) (p i))
          (lib.shapeMatrices k) (lib.trajectories k) Δ_o t₀ tf)
      lib.cost = some kStar)
    (hneg : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices kStar) (lib.trajectories kStar) t,
        evalStateTimePoly (firstMomentPoly P_w (w i) (p i)) x t < 0) :
    ∀ t ∈ Set.Icc t₀ tf,
      ellipsoidTube (lib.shapeMatrices kStar) (lib.trajectories kStar) t ⊆
        jointRiskContour P_w w p Δ_o t :=
  ellipsoidTube_subset_jointRiskContour_of_sos_strict P_w w p
    (lib.shapeMatrices kStar) (lib.trajectories kStar) Δ_o t₀ tf hmom
    (selectBestFeasiblePrimitive_feasible hsel) hneg

end PrimitiveLibraryAndSelection

/-! ### 2. Distant-Obstacle Pruning -/

section DistantObstaclePruning

/-- Pointwise zero collision probability: if `evalObstaclePoly p x (w ω) t > 0` for all `ω`, then
the collision event `{ω | x ∈ obstacleSet p (w ω) t}` is empty and has measure `0`. -/
theorem distantObstacle_collision_prob_zero {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ) (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hfar : ∀ ω : Ω, 0 < evalObstaclePoly p x (w ω) t) :
    μ.real {ω | x ∈ obstacleSet p (w ω) t} = 0 := by
  have hempty : {ω : Ω | x ∈ obstacleSet p (w ω) t} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_obstacleSet_iff, Set.mem_empty_iff_false, iff_false, not_le]
    exact hfar ω
  rw [hempty, measureReal_empty]

/-- **Distant-Obstacle Exact Risk-Contour Inclusion**: if `evalObstaclePoly p x (w ω) t > 0` for
all `x ∈ ellipsoidTube Q traj t` and all `ω`, then every point of `ellipsoidTube Q traj t` has
collision probability `0 ≤ Δ`, hence `ellipsoidTube Q traj t ⊆ riskContour μ w p Δ t` for every
`0 ≤ Δ`. -/
theorem distantObstacle_subset_riskContour {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ) (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℝ)
    (hfar : ∀ x ∈ ellipsoidTube Q traj t, ∀ ω : Ω, 0 < evalObstaclePoly p x (w ω) t) :
    ellipsoidTube Q traj t ⊆ riskContour μ w p Δ t := by
  intro x hx
  rw [mem_riskContour_iff, distantObstacle_collision_prob_zero μ w p x t (hfar x hx)]
  exact hΔ

private lemma negObstacleRV_integral_neg_of_pos {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hp : MemLp (fun ω ↦ evalObstaclePoly p x (w ω) t) 2 μ)
    (hfar : ∀ ω : Ω, 0 < evalObstaclePoly p x (w ω) t) :
    (∫ ω, negObstacleRV p w x t ω ∂μ) < 0 := by
  let f : Ω → ℝ := fun ω ↦ evalObstaclePoly p x (w ω) t
  have hfInt : Integrable f μ := hp.integrable one_le_two
  have hfNonneg : 0 ≤ᵐ[μ] f := ae_of_all μ fun ω ↦ (hfar ω).le
  have hSupp : Function.support f = Set.univ := by
    ext ω
    simp [f, (hfar ω).ne']
  have hfPos : 0 < ∫ ω, f ω ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hfNonneg hfInt, hSupp, measure_univ]
    exact zero_lt_one
  have hEq : (fun ω ↦ negObstacleRV p w x t ω) = fun ω ↦ -f ω := by
    ext ω
    exact negObstacleRV_apply p w x t ω
  rw [hEq, integral_neg]
  linarith

/-- **Distant-Obstacle Inner Risk-Contour Inclusion**: on a probability space `(Ω, μ)`, if
`evalObstaclePoly p x (w ω) t` lies in `L^2(μ)` and is strictly positive for all
`x ∈ ellipsoidTube Q traj t` and all `ω`, and the variance-to-squared-mean margin
`variance (negObstacleRV p w x t) μ ≤ Δ * (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2` holds on the
tube, then `ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t`. -/
theorem distantObstacle_subset_innerRiskContour {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t : ℝ)
    (hp : ∀ x ∈ ellipsoidTube Q traj t, MemLp (fun ω ↦ evalObstaclePoly p x (w ω) t) 2 μ)
    (hfar : ∀ x ∈ ellipsoidTube Q traj t, ∀ ω : Ω, 0 < evalObstaclePoly p x (w ω) t)
    (hvar : ∀ x ∈ ellipsoidTube Q traj t,
      variance (negObstacleRV p w x t) μ ≤ Δ * (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2) :
    ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t := by
  intro x hx
  have hg : MemLp (negObstacleRV p w x t) 2 μ := by
    rw [negObstacleRV_def]
    exact (hp x hx).neg
  have hneg : (∫ ω, negObstacleRV p w x t ω ∂μ) < 0 :=
    negObstacleRV_integral_neg_of_pos μ w p x t (hp x hx) (hfar x hx)
  have hvarEq : variance (negObstacleRV p w x t) μ =
      (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) - (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hg
  have hvarNonneg : 0 ≤ variance (negObstacleRV p w x t) μ :=
    variance_nonneg (negObstacleRV p w x t) μ
  have hm2Pos : 0 < (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2 := sq_pos_of_neg hneg
  have hvarLe := hvar x hx
  have hΔ : 0 ≤ Δ := by
    by_contra hlt
    push Not at hlt
    have hprod : Δ * (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hlt hm2Pos
    linarith
  have hsq : (1 - Δ) * (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ≤
      (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2 := by
    rw [hvarEq] at hvarLe hvarNonneg
    have h1 : 0 ≤ Δ * (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2 -
        ((∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) - (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2) :=
      sub_nonneg.mpr hvarLe
    have h2 : 0 ≤ Δ *
        ((∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) - (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2) :=
      mul_nonneg hΔ hvarNonneg
    linarith
  exact mem_innerRiskContour_of_neg_mean_of_sq_le hg hneg hsq

/-- Uncertain Euclidean ball obstacle polynomial
$$p(\mathbf{x}, w, t) = \sum_{i=0}^{n-1} (x_i - c_i)^2 - w_0^2$$
centered at `c : Fin n → ℝ` with random radius `w 0`. -/
@[nolint defsWithUnderscore] noncomputable def ballObstaclePoly {n : ℕ} (c : Fin n → ℝ) :
    MvPolynomial (Fin n ⊕ Fin 1 ⊕ Unit) ℝ :=
  (∑ i : Fin n, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (c i)) ^ 2) -
    MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2

/-- Definitional unfolding of `ballObstaclePoly`. -/
theorem ballObstaclePoly_def {n : ℕ} (c : Fin n → ℝ) :
    ballObstaclePoly c =
      (∑ i : Fin n, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (c i)) ^ 2) -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2 := by rfl

/-- Pointwise evaluation of `ballObstaclePoly c`. -/
@[simp, grind =]
theorem evalObstaclePoly_ballObstaclePoly {n : ℕ} (c : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin 1 → ℝ) (t : ℝ) :
    evalObstaclePoly (ballObstaclePoly c) x w t = (∑ i : Fin n, (x i - c i) ^ 2) - w 0 ^ 2 := by
  rw [ballObstaclePoly_def, evalObstaclePoly_sub, evalObstaclePoly_pow, evalObstaclePoly_X_noise]
  simp only [evalObstaclePoly_def, map_sum, map_pow, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Sum.elim_inl]

/-- Membership characterization for `obstacleSet (ballObstaclePoly c) w t`. -/
@[grind =]
theorem mem_obstacleSet_ballObstaclePoly_iff {n : ℕ} (c : Fin n → ℝ)
    (w : Fin 1 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ obstacleSet (ballObstaclePoly c) w t ↔ ∑ i : Fin n, (x i - c i) ^ 2 ≤ w 0 ^ 2 := by
  rw [mem_obstacleSet_iff, evalObstaclePoly_ballObstaclePoly, sub_nonpos]

private lemma memLp_evalObstaclePoly_ballObstaclePoly {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (w : Ω → Fin 1 → ℝ) (c : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (hw : MemLp (fun ω ↦ w ω 0 ^ 2) 2 μ) :
    MemLp (fun ω ↦ evalObstaclePoly (ballObstaclePoly c) x (w ω) t) 2 μ := by
  have hEq : (fun ω ↦ evalObstaclePoly (ballObstaclePoly c) x (w ω) t) =
      (fun _ ↦ ∑ i : Fin n, (x i - c i) ^ 2) - (fun ω ↦ w ω 0 ^ 2) := by
    ext ω
    simp [evalObstaclePoly_ballObstaclePoly]
  rw [hEq]
  exact (memLp_const _).sub hw

/-- **Distant Ball Obstacle Exact Risk-Contour Safety**: if on `ellipsoidTube Q traj t` the
squared Euclidean distance to `c` strictly exceeds `w ω 0 ^ 2` for all `ω`, then
`ellipsoidTube Q traj t ⊆ riskContour μ w (ballObstaclePoly c) Δ t` for every `0 ≤ Δ`. -/
theorem distantBallObstacle_subset_riskContour {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (w : Ω → Fin 1 → ℝ) (c : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℝ)
    (hfar : ∀ x ∈ ellipsoidTube Q traj t, ∀ ω : Ω, w ω 0 ^ 2 < ∑ i : Fin n, (x i - c i) ^ 2) :
    ellipsoidTube Q traj t ⊆ riskContour μ w (ballObstaclePoly c) Δ t := by
  refine distantObstacle_subset_riskContour μ w (ballObstaclePoly c) Q traj hΔ t ?_
  intro x hx ω
  rw [evalObstaclePoly_ballObstaclePoly, sub_pos]
  exact hfar x hx ω

/-- **Distant Ball Obstacle Inner and Exact Risk-Contour Safety**: on a probability space
`(Ω, μ)` with `MemLp (fun ω ↦ w ω 0 ^ 2) 2 μ`, if on `ellipsoidTube Q traj t` the squared
distance to `c` strictly exceeds `w ω 0 ^ 2` for all `ω` and satisfies the Cantelli variance
margin `variance (fun ω ↦ w ω 0 ^ 2) μ ≤ Δ * ((∑ i, (x i - c i) ^ 2) - ∫ ω, w ω 0 ^ 2 ∂μ) ^ 2`,
then `ellipsoidTube Q traj t ⊆ innerRiskContour μ w (ballObstaclePoly c) Δ t` and
`ellipsoidTube Q traj t ⊆ riskContour μ w (ballObstaclePoly c) Δ t`. -/
theorem distantBallObstacle_safe {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Fin 1 → ℝ) (c : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t : ℝ)
    (hw : MemLp (fun ω ↦ w ω 0 ^ 2) 2 μ)
    (hfar : ∀ x ∈ ellipsoidTube Q traj t, ∀ ω : Ω, w ω 0 ^ 2 < ∑ i : Fin n, (x i - c i) ^ 2)
    (hvar : ∀ x ∈ ellipsoidTube Q traj t, variance (fun ω ↦ w ω 0 ^ 2) μ ≤
      Δ * ((∑ i : Fin n, (x i - c i) ^ 2) - ∫ ω, w ω 0 ^ 2 ∂μ) ^ 2) :
    ellipsoidTube Q traj t ⊆ innerRiskContour μ w (ballObstaclePoly c) Δ t ∧
      ellipsoidTube Q traj t ⊆ riskContour μ w (ballObstaclePoly c) Δ t := by
  have hp : ∀ x ∈ ellipsoidTube Q traj t,
      MemLp (fun ω ↦ evalObstaclePoly (ballObstaclePoly c) x (w ω) t) 2 μ :=
    fun x _ ↦ memLp_evalObstaclePoly_ballObstaclePoly μ w c x t hw
  have hfar' : ∀ x ∈ ellipsoidTube Q traj t,
      ∀ ω : Ω, 0 < evalObstaclePoly (ballObstaclePoly c) x (w ω) t := by
    intro x hx ω
    rw [evalObstaclePoly_ballObstaclePoly, sub_pos]
    exact hfar x hx ω
  have hvar' : ∀ x ∈ ellipsoidTube Q traj t, variance (negObstacleRV (ballObstaclePoly c) w x t) μ ≤
      Δ * (∫ ω, negObstacleRV (ballObstaclePoly c) w x t ω ∂μ) ^ 2 := by
    intro x hx
    let dSq : ℝ := ∑ i : Fin n, (x i - c i) ^ 2
    have hEq : negObstacleRV (ballObstaclePoly c) w x t = fun ω ↦ w ω 0 ^ 2 - dSq := by
      ext ω
      rw [negObstacleRV_apply, evalObstaclePoly_ballObstaclePoly]
      ring
    have hInt : Integrable (fun ω ↦ w ω 0 ^ 2) μ := hw.integrable one_le_two
    have hMean : (∫ ω, negObstacleRV (ballObstaclePoly c) w x t ω ∂μ) =
        (∫ ω, w ω 0 ^ 2 ∂μ) - dSq := by
      rw [hEq, integral_sub hInt (integrable_const dSq), integral_const, probReal_univ, one_smul]
    have hVarEq : variance (negObstacleRV (ballObstaclePoly c) w x t) μ =
        variance (fun ω ↦ w ω 0 ^ 2) μ := by
      rw [hEq]
      exact variance_sub_const hw.aestronglyMeasurable dSq
    rw [hVarEq, hMean]
    have hSqEq : ((∫ ω, w ω 0 ^ 2 ∂μ) - dSq) ^ 2 = (dSq - ∫ ω, w ω 0 ^ 2 ∂μ) ^ 2 := by ring
    rw [hSqEq]
    exact hvar x hx
  have hInner :=
    distantObstacle_subset_innerRiskContour μ w (ballObstaclePoly c) Q traj Δ t hp hfar' hvar'
  exact ⟨hInner, fun x hx ↦ mem_riskContour_of_mem_innerRiskContour (hp x hx) (hInner hx)⟩

/-- **Center-Distance Pruning Criterion**: for an isotropic tube of radius `rTube > 0`
(`Q = (rTube ^ 2)⁻¹ • 1`), if the nominal trajectory center `evalPolyTraj traj t` is at distance
strictly greater than `rTube + rObsMax` from `c` where `|w ω 0| ≤ rObsMax` for all `ω`, then
`ellipsoidTube ((rTube ^ 2)⁻¹ • 1) traj t ⊆ riskContour μ w (ballObstaclePoly c) Δ t` for every
`0 ≤ Δ`. -/
theorem distantBallObstacle_of_center_dist {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (w : Ω → Fin 1 → ℝ) (c : Fin n → ℝ)
    {rTube rObsMax : ℝ} (hrTube : 0 < rTube) (traj : PolyTrajectory n) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (t : ℝ) (hwBound : ∀ ω : Ω, |w ω 0| ≤ rObsMax)
    (hDist : rTube + rObsMax < ‖evalPolyTraj traj t - WithLp.toLp 2 c‖) :
    ellipsoidTube ((rTube ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) traj t ⊆
      riskContour μ w (ballObstaclePoly c) Δ t := by
  refine distantBallObstacle_subset_riskContour μ w c _ traj hΔ t ?_
  intro x hx ω
  rw [mem_ellipsoidTube_inv_sq_smul_one_iff hrTube] at hx
  have htri : ‖evalPolyTraj traj t - WithLp.toLp 2 c‖ ≤
      ‖x - evalPolyTraj traj t‖ + ‖x - WithLp.toLp 2 c‖ := by
    have hEq : evalPolyTraj traj t - WithLp.toLp 2 c =
        (evalPolyTraj traj t - x) + (x - WithLp.toLp 2 c) := by abel
    calc ‖evalPolyTraj traj t - WithLp.toLp 2 c‖
        = ‖(evalPolyTraj traj t - x) + (x - WithLp.toLp 2 c)‖ := by rw [hEq]
      _ ≤ ‖evalPolyTraj traj t - x‖ + ‖x - WithLp.toLp 2 c‖ := norm_add_le _ _
      _ = ‖x - evalPolyTraj traj t‖ + ‖x - WithLp.toLp 2 c‖ := by rw [norm_sub_rev]
  have hNormGt : |w ω 0| < ‖x - WithLp.toLp 2 c‖ := by linarith [hwBound ω]
  have hSqLt : w ω 0 ^ 2 < ‖x - WithLp.toLp 2 c‖ ^ 2 := by
    rw [← sq_abs (w ω 0)]
    exact sq_lt_sq' (by linarith [abs_nonneg (w ω 0)]) hNormGt
  have hSumEq : ‖x - WithLp.toLp 2 c‖ ^ 2 = ∑ i : Fin n, (x i - c i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) (x - WithLp.toLp 2 c)]
    simp [Real.norm_eq_abs, sq_abs]
  rwa [← hSumEq]

/-- **Combined Near-and-Distant Multi-Obstacle Safety**: given `M` uncertain obstacles partitioned
by `near : Fin M → Prop`, if every near obstacle (`near i`) is verified via `IsSOSTubeCertificate`
at threshold `Δ_o ≥ 0` over `[t₀, tf]` and every distant obstacle (`¬ near i`) is strictly positive
throughout the tube over `[t₀, tf]`, then:
1. `ellipsoidTube Q traj t ⊆ jointRiskContour P_w w p Δ_o t` for all `t ∈ Set.Icc t₀ tf`, and
2. the joint collision probability at any point in the tube is at most
   `((Finset.univ.filter near).card : ℝ) * Δ_o` (charging `Δ_o` only for near obstacles). -/
theorem jointSafety_of_near_and_distant
    {Ω_w : Type*} [MeasurableSpace Ω_w] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n d : ℕ} (w : Fin M → Ω_w → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n)
    {Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t₀ tf : ℝ) (near : Fin M → Prop) [DecidablePred near]
    (hmom : ∀ i : Fin M, near i → ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) P_w)
    (hsos : ∀ i : Fin M, near i →
      IsSOSTubeCertificate (secondMomentPoly P_w (w i) (p i))
        (firstMomentPoly P_w (w i) (p i)) Q traj Δ_o t₀ tf)
    (hpos : ∀ i : Fin M, near i → ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly P_w (w i) (p i)) x t)
    (hfar : ∀ i : Fin M, ¬ near i → ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      ∀ ω : Ω_w, 0 < evalObstaclePoly (p i) x (w i ω) t) :
    (∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ jointRiskContour P_w w p Δ_o t) ∧
      (∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
        P_w.real {ω | ∃ i : Fin M, x ∈ obstacleSet (p i) (w i ω) t} ≤
          ((Finset.univ.filter near).card : ℝ) * Δ_o) := by
  have hPerObs : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf,
      ellipsoidTube Q traj t ⊆ riskContour P_w (w i) (p i) Δ_o t := by
    intro i t ht
    by_cases hi : near i
    · exact ellipsoidTube_subset_riskContour_of_sos P_w (w i) (p i) Q traj Δ_o t₀ tf
        (hmom i hi) (hsos i hi) (hpos i hi) t ht
    · exact distantObstacle_subset_riskContour P_w (w i) (p i) Q traj hΔo t (hfar i hi t ht)
  refine ⟨fun t ht x hx ↦ (mem_jointRiskContour_iff P_w w p Δ_o t x).mpr
    fun i ↦ (mem_riskContour_iff P_w (w i) (p i) Δ_o t x).mp (hPerObs i t ht hx), ?_⟩
  intro t ht x hx
  have hunion : {ω | ∃ i : Fin M, x ∈ obstacleSet (p i) (w i ω) t} =
      ⋃ i : Fin M, {ω | x ∈ obstacleSet (p i) (w i ω) t} := by ext ω; simp
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ i : Fin M, P_w.real {ω | x ∈ obstacleSet (p i) (w i ω) t}
      ≤ ∑ i : Fin M, if near i then Δ_o else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · exact (mem_riskContour_iff P_w (w i) (p i) Δ_o t x).mp (hPerObs i t ht hx)
        · rw [distantObstacle_collision_prob_zero P_w (w i) (p i) x t (hfar i hi t ht x hx)]
    _ = ((Finset.univ.filter near).card : ℝ) * Δ_o := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end DistantObstaclePruning

/-! ### 3. Left-to-Right Ordered Primitive Binary Search -/

section OrderedPrimitiveBinarySearch

/-- One midpoint bisection step of binary search over primitive index bounds `(lo, hi)` in
`Fin K`. When `lo < hi < K`, tests `feasible` at `mid = (lo + hi) / 2` and narrows the interval
to `(lo, mid)` if `mid` is feasible or if the right endpoint `hi` is infeasible, and to
`(mid + 1, hi)` when `mid` is infeasible and `hi` is feasible. -/
@[nolint defsWithUnderscore] def orderedSearchStep {K : ℕ} (feasible : Fin K → Prop)
    [DecidablePred feasible] (bounds : ℕ × ℕ) : ℕ × ℕ :=
  let lo := bounds.1
  let hi := bounds.2
  if lo < hi then
    let mid := (lo + hi) / 2
    if hmid : mid < K then
      if feasible ⟨mid, hmid⟩ then
        (lo, mid)
      else if hhi : hi < K then
        if feasible ⟨hi, hhi⟩ then (mid + 1, hi) else (lo, mid)
      else
        (lo, mid)
    else
      (lo, lo)
  else
    (lo, hi)

/-- Definitional unfolding of `orderedSearchStep`. -/
theorem orderedSearchStep_def {K : ℕ} (feasible : Fin K → Prop) [DecidablePred feasible]
    (bounds : ℕ × ℕ) :
    orderedSearchStep feasible bounds =
      let lo := bounds.1
      let hi := bounds.2
      if lo < hi then
        let mid := (lo + hi) / 2
        if hmid : mid < K then
          if feasible ⟨mid, hmid⟩ then
            (lo, mid)
          else if hhi : hi < K then
            if feasible ⟨hi, hhi⟩ then (mid + 1, hi) else (lo, mid)
          else
            (lo, mid)
        else
          (lo, lo)
      else
        (lo, hi) := by rfl

/-- Bounds and strict interval-length decrease for `orderedSearchStep` when `lo < hi < K`. -/
theorem orderedSearchStep_bounds {K : ℕ} (feasible : Fin K → Prop) [DecidablePred feasible]
    {lo hi : ℕ} (hlt : lo < hi) (hhi : hi < K) :
    let next := orderedSearchStep feasible (lo, hi)
    next.1 ≤ next.2 ∧ next.2 < K ∧ next.2 - next.1 < hi - lo := by
  have hmid : (lo + hi) / 2 < K := by omega
  rw [orderedSearchStep_def]
  dsimp only
  simp only [hlt, hmid, hhi, ↓reduceIte, ↓reduceDIte]
  by_cases hMid : feasible ⟨(lo + hi) / 2, hmid⟩
  · simp only [hMid, ↓reduceIte]
    exact ⟨by omega, hmid, by omega⟩
  · simp only [hMid, ↓reduceIte]
    by_cases hHi : feasible ⟨hi, hhi⟩
    · simp only [hHi, ↓reduceIte]
      exact ⟨by omega, hhi, by omega⟩
    · simp only [hHi, ↓reduceIte]
      exact ⟨by omega, hmid, by omega⟩

/-- Recursive bisection search loop over bounds `lo ≤ hi < K` using `orderedSearchStep`. -/
@[nolint defsWithUnderscore] def orderedSearchLoop {K : ℕ} (feasible : Fin K → Prop)
    [DecidablePred feasible] (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < K) : Option (Fin K) :=
  if hlt : lo < hi then
    let next := orderedSearchStep feasible (lo, hi)
    have hb := orderedSearchStep_bounds feasible hlt hhi
    orderedSearchLoop feasible next.1 next.2 hb.1 hb.2.1
  else
    have hloK : lo < K := lt_of_le_of_lt hlo hhi
    if feasible ⟨lo, hloK⟩ then some ⟨lo, hloK⟩ else none
termination_by hi - lo
decreasing_by
  exact (orderedSearchStep_bounds feasible hlt hhi).2.2

/-- Definitional unfolding of `orderedSearchLoop`. -/
theorem orderedSearchLoop_def {K : ℕ} (feasible : Fin K → Prop) [DecidablePred feasible]
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < K) :
    orderedSearchLoop feasible lo hi hlo hhi =
      if hlt : lo < hi then
        let next := orderedSearchStep feasible (lo, hi)
        have hb := orderedSearchStep_bounds feasible hlt hhi
        orderedSearchLoop feasible next.1 next.2 hb.1 hb.2.1
      else
        have hloK : lo < K := lt_of_le_of_lt hlo hhi
        if feasible ⟨lo, hloK⟩ then some ⟨lo, hloK⟩ else none := by
  rw [orderedSearchLoop]

/-- Binary search over an ordered library of `K` motion primitives (`Fin K`) using
`orderedSearchStep`, returning a feasible primitive index if found. -/
@[nolint defsWithUnderscore] def orderedPrimitiveSearch {K : ℕ} (feasible : Fin K → Prop)
    [DecidablePred feasible] : Option (Fin K) :=
  if hK : 0 < K then
    orderedSearchLoop feasible 0 (K - 1) (Nat.zero_le _) (Nat.pred_lt hK.ne')
  else
    none

/-- Definitional unfolding of `orderedPrimitiveSearch`. -/
theorem orderedPrimitiveSearch_def {K : ℕ} (feasible : Fin K → Prop)
    [DecidablePred feasible] :
    orderedPrimitiveSearch feasible =
      if hK : 0 < K then
        orderedSearchLoop feasible 0 (K - 1) (Nat.zero_le _) (Nat.pred_lt hK.ne')
      else
        none :=
  by rfl

private lemma orderedSearchLoop_feasible {K : ℕ} (feasible : Fin K → Prop)
    [DecidablePred feasible] (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < K) {k : Fin K}
    (hk : orderedSearchLoop feasible lo hi hlo hhi = some k) :
    feasible k := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    by_cases hlt : lo < hi
    · rw [orderedSearchLoop_def] at hk
      simp only [hlt, ↓reduceDIte] at hk
      have hb := orderedSearchStep_bounds feasible hlt hhi
      exact ih _ (hd ▸ hb.2.2) _ _ hb.1 hb.2.1 hk rfl
    · rw [orderedSearchLoop_def] at hk
      simp only [hlt, ↓reduceDIte] at hk
      by_cases hf : feasible ⟨lo, lt_of_le_of_lt hlo hhi⟩
      · simp only [hf, ↓reduceIte] at hk
        exact Option.some.inj hk ▸ hf
      · simp [hf] at hk

/-- **Unconditional Soundness of `orderedPrimitiveSearch`**: for any predicate
`feasible : Fin K → Prop` (monotone, antitone, or arbitrary), if
`orderedPrimitiveSearch feasible = some k`, then `feasible k` holds. -/
theorem orderedPrimitiveSearch_feasible {K : ℕ} {feasible : Fin K → Prop}
    [DecidablePred feasible] {k : Fin K}
    (hk : orderedPrimitiveSearch feasible = some k) :
    feasible k := by
  rw [orderedPrimitiveSearch_def] at hk
  split_ifs at hk with hK
  exact orderedSearchLoop_feasible feasible 0 (K - 1) _ _ hk

private lemma orderedSearchLoop_monotone_spec {K : ℕ}
    {feasible : Fin K → Prop} [DecidablePred feasible] (hmono : Monotone feasible)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < K)
    (hInv : (∃ k : Fin K, feasible k) → feasible ⟨hi, hhi⟩)
    (hLeft : ∀ j : Fin K, feasible j → lo ≤ j.1) :
    ((orderedSearchLoop feasible lo hi hlo hhi).isSome ↔ ∃ k : Fin K, feasible k) ∧
      (∀ k : Fin K, orderedSearchLoop feasible lo hi hlo hhi = some k →
        ∀ j : Fin K, feasible j → k ≤ j) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    by_cases hlt : lo < hi
    · have hb := orderedSearchStep_bounds feasible hlt hhi
      have hmid : (lo + hi) / 2 < K := by omega
      have hNextInv :
          (∃ k : Fin K, feasible k) →
            feasible ⟨(orderedSearchStep feasible (lo, hi)).2, hb.2.1⟩ := by
        intro hex
        have hHiTrue : feasible ⟨hi, hhi⟩ := hInv hex
        simp only [orderedSearchStep_def, hlt, hmid, hhi, ↓reduceIte, ↓reduceDIte]
        by_cases hMid : feasible ⟨(lo + hi) / 2, hmid⟩
        · simp [hMid]
        · simp [hMid, hHiTrue]
      have hNextLeft :
          ∀ j : Fin K, feasible j → (orderedSearchStep feasible (lo, hi)).1 ≤ j.1 := by
        intro j hj
        simp only [orderedSearchStep_def, hlt, hmid, hhi, ↓reduceIte, ↓reduceDIte]
        by_cases hMid : feasible ⟨(lo + hi) / 2, hmid⟩
        · simp [hMid, hLeft j hj]
        · have hGt : (lo + hi) / 2 < j.1 := by
            by_contra hle
            exact hMid (hmono (Fin.mk_le_mk.mpr (not_lt.mp hle)) hj)
          by_cases hHi : feasible ⟨hi, hhi⟩ <;> simp [hMid, hHi] <;> omega
      have hRec := ih _ (hd ▸ hb.2.2) _ _ hb.1 hb.2.1 hNextInv hNextLeft rfl
      conv_lhs => rw [orderedSearchLoop_def]
      conv_rhs =>
        intro k
        rw [orderedSearchLoop_def]
      simp only [hlt, ↓reduceDIte]
      exact hRec
    · conv_lhs => rw [orderedSearchLoop_def]
      conv_rhs =>
        intro k
        rw [orderedSearchLoop_def]
      simp only [hlt, ↓reduceDIte]
      by_cases hf : feasible ⟨lo, lt_of_le_of_lt hlo hhi⟩
      · simp only [hf, ↓reduceIte, Option.isSome_some, true_iff]
        refine ⟨⟨⟨lo, lt_of_le_of_lt hlo hhi⟩, hf⟩, fun k hk j hj ↦ ?_⟩
        rw [← Option.some.inj hk]
        exact hLeft j hj
      · simp only [hf, ↓reduceIte, Option.isSome_none]
        refine ⟨⟨fun hF ↦ False.elim (Bool.false_ne_true hF), fun hex ↦ ?_⟩, fun k hk ↦ ?_⟩
        · have hlo_eq : lo = hi := Nat.le_antisymm hlo (not_lt.mp hlt)
          have hEq : (⟨lo, lt_of_le_of_lt hlo hhi⟩ : Fin K) = ⟨hi, hhi⟩ := Fin.ext hlo_eq
          exact False.elim (hf (hEq ▸ hInv hex))
        · cases hk

/-- **Completeness of `orderedPrimitiveSearch` under Monotone Feasibility**: when primitives are
ordered left-to-right such that feasibility is monotone (`Monotone feasible`),
`orderedPrimitiveSearch feasible` succeeds if and only if at least one feasible primitive exists. -/
theorem orderedPrimitiveSearch_complete_of_monotone {K : ℕ}
    {feasible : Fin K → Prop} [DecidablePred feasible] (hmono : Monotone feasible) :
    (orderedPrimitiveSearch feasible).isSome ↔ ∃ k : Fin K, feasible k := by
  rw [orderedPrimitiveSearch_def]
  split_ifs with hK
  · exact (orderedSearchLoop_monotone_spec hmono 0 (K - 1) (Nat.zero_le _)
      (Nat.pred_lt hK.ne') (fun ⟨k, hk⟩ ↦ hmono (Nat.le_pred_of_lt k.2) hk)
      (fun j _ ↦ Nat.zero_le j.1)).1
  · rw [Option.isSome_none]
    exact ⟨fun hF ↦ False.elim (Bool.false_ne_true hF),
      fun ⟨k, _⟩ ↦ False.elim (hK (Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2))⟩

/-- **Leftmost Optimality under Monotone Feasibility**: when `Monotone feasible`,
`orderedPrimitiveSearch feasible = some k` returns the smallest feasible index `k : Fin K`. -/
theorem orderedPrimitiveSearch_eq_some_of_monotone {K : ℕ}
    {feasible : Fin K → Prop} [DecidablePred feasible] (hmono : Monotone feasible)
    {k : Fin K} (hk : orderedPrimitiveSearch feasible = some k) :
    ∀ j : Fin K, feasible j → k ≤ j := by
  rw [orderedPrimitiveSearch_def] at hk
  split_ifs at hk with hK
  exact (orderedSearchLoop_monotone_spec hmono 0 (K - 1) (Nat.zero_le _)
    (Nat.pred_lt hK.ne') (fun ⟨m, hm⟩ ↦ hmono (Nat.le_pred_of_lt m.2) hm)
    (fun j _ ↦ Nat.zero_le j.1)).2 k hk

private lemma orderedSearchLoop_complete_of_antitone {K : ℕ}
    {feasible : Fin K → Prop} [DecidablePred feasible] (hanti : Antitone feasible)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < K)
    (hInv : (∃ k : Fin K, feasible k) → feasible ⟨lo, lt_of_le_of_lt hlo hhi⟩) :
    (orderedSearchLoop feasible lo hi hlo hhi).isSome ↔ ∃ k : Fin K, feasible k := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    by_cases hlt : lo < hi
    · have hb := orderedSearchStep_bounds feasible hlt hhi
      have hmid : (lo + hi) / 2 < K := by omega
      have hNextInv :
          (∃ k : Fin K, feasible k) →
            feasible ⟨(orderedSearchStep feasible (lo, hi)).1, lt_of_le_of_lt hb.1 hb.2.1⟩ := by
        intro hex
        have hLoTrue : feasible ⟨lo, lt_of_le_of_lt hlo hhi⟩ := hInv hex
        simp only [orderedSearchStep_def, hlt, hmid, hhi, ↓reduceIte, ↓reduceDIte]
        by_cases hMid : feasible ⟨(lo + hi) / 2, hmid⟩
        · simp [hMid, hLoTrue]
        · have hNotHi : ¬ feasible ⟨hi, hhi⟩ :=
            fun hHi ↦ hMid (hanti (Fin.mk_le_mk.mpr (by omega)) hHi)
          simp [hMid, hNotHi, hLoTrue]
      conv_lhs => rw [orderedSearchLoop_def]
      simp only [hlt, ↓reduceDIte]
      exact ih _ (hd ▸ hb.2.2) _ _ hb.1 hb.2.1 hNextInv rfl
    · conv_lhs => rw [orderedSearchLoop_def]
      simp only [hlt, ↓reduceDIte]
      by_cases hf : feasible ⟨lo, lt_of_le_of_lt hlo hhi⟩
      · simp only [hf, ↓reduceIte, Option.isSome_some, true_iff]
        exact ⟨⟨lo, lt_of_le_of_lt hlo hhi⟩, hf⟩
      · simp only [hf, ↓reduceIte, Option.isSome_none]
        exact ⟨fun hF ↦ False.elim (Bool.false_ne_true hF), fun hex ↦ False.elim (hf (hInv hex))⟩

/-- **Completeness of `orderedPrimitiveSearch` under Antitone Feasibility**: when primitives are
ordered left-to-right such that feasibility is antitone (`Antitone feasible`),
`orderedPrimitiveSearch feasible` succeeds if and only if at least one feasible primitive exists. -/
theorem orderedPrimitiveSearch_complete_of_antitone {K : ℕ}
    {feasible : Fin K → Prop} [DecidablePred feasible] (hanti : Antitone feasible) :
    (orderedPrimitiveSearch feasible).isSome ↔ ∃ k : Fin K, feasible k := by
  rw [orderedPrimitiveSearch_def]
  split_ifs with hK
  · exact orderedSearchLoop_complete_of_antitone hanti 0 (K - 1) (Nat.zero_le _)
      (Nat.pred_lt hK.ne') fun ⟨k, hk⟩ ↦ hanti (Nat.zero_le k.1) hk
  · rw [Option.isSome_none]
    exact ⟨fun hF ↦ False.elim (Bool.false_ne_true hF),
      fun ⟨k, _⟩ ↦ False.elim (hK (Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2))⟩

end OrderedPrimitiveBinarySearch

/-! ### 4. Closed-Loop Online Execution and Algorithm 1 End-to-End Soundness -/

section OnlineClosedLoopSoundness

/-- **Single-Cycle Online SOS Collision Probability Bound**: on `(Ω_x × Ω_w, P_x.prod P_w)`, if
at planning cycle `c` the selected primitive `k_c : Fin K` satisfies
`1 - Δ_tube ≤ P_x.real {ω_x | X c ω_x ∈ ellipsoidTube (lib.shapeMatrices k_c)
(lib.trajectories k_c) (t c)}` and `IsJointSOSTubeCertificate` against `M` uncertain obstacles
at per-obstacle threshold `Δ_o ≥ 0` (with moment integrability and positive second moment
`0 < P₁`), then the single-cycle joint collision probability is at most `(M : ℝ) * Δ_o + Δ_tube`. -/
theorem onlineCycle_sos_collision_prob_le {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n m d T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (X : ℕ → Ω_x → EuclideanSpace ℝ (Fin n)) (c : ℕ) (hX : Measurable (X c))
    {w : Fin M → Ω_w → Fin d → ℝ} (hw : ∀ i : Fin M, Measurable (w i))
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (t : ℕ → ℝ) {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t₀ tf : ℝ)
    (ht : t c ∈ Set.Icc t₀ tf) (k_c : Fin K)
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w i ω_w j ^ β j) P_w)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w i) (p i))
      (fun i ↦ firstMomentPoly P_w (w i) (p i))
      (lib.shapeMatrices k_c) (lib.trajectories k_c) Δ_o t₀ tf)
    (hpos : ∀ (i : Fin M), ∀ s ∈ Set.Icc t₀ tf,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w i) (p i)) x s)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x |
      X c ω_x ∈ ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) (t c)}) :
    (P_x.prod P_w).real {ω : Ω_x × Ω_w |
      X c ω.1 ∈ jointObstacleSet p (fun i ↦ w i ω.2) (t c)} ≤ (M : ℝ) * Δ_o + Δ_tube :=
  singleCycle_multiObstacle_product_collision_prob_le P_x P_w hX hw p
    (measurableSet_ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) (t c))
    hΔo (t c) hTube
    (ellipsoidTube_subset_jointRiskContour_of_sos P_w w p
      (lib.shapeMatrices k_c) (lib.trajectories k_c) Δ_o t₀ tf hmom hsos hpos (t c) ht)

/-- **Single-Cycle Online SOS Collision Probability Bound under Per-Obstacle Budget `Δ_o / M`**:
when the selected primitive `k_c` satisfies `IsJointSOSTubeCertificate` at per-obstacle budget
`Δ_o / M` (`0 ≤ Δ_o`), the single-cycle joint collision probability is at most `Δ_o + Δ_tube`. -/
theorem onlineCycle_sos_collision_prob_le_of_div {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n m d T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (X : ℕ → Ω_x → EuclideanSpace ℝ (Fin n)) (c : ℕ) (hX : Measurable (X c))
    {w : Fin M → Ω_w → Fin d → ℝ} (hw : ∀ i : Fin M, Measurable (w i))
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (t : ℕ → ℝ) {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t₀ tf : ℝ)
    (ht : t c ∈ Set.Icc t₀ tf) (k_c : Fin K)
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w i ω_w j ^ β j) P_w)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w i) (p i))
      (fun i ↦ firstMomentPoly P_w (w i) (p i))
      (lib.shapeMatrices k_c) (lib.trajectories k_c) (Δ_o / M) t₀ tf)
    (hpos : ∀ (i : Fin M), ∀ s ∈ Set.Icc t₀ tf,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w i) (p i)) x s)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x |
      X c ω_x ∈ ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) (t c)}) :
    (P_x.prod P_w).real {ω : Ω_x × Ω_w |
      X c ω.1 ∈ jointObstacleSet p (fun i ↦ w i ω.2) (t c)} ≤ Δ_o + Δ_tube :=
  singleCycle_multiObstacle_product_collision_prob_le_of_div P_x P_w hX hw p
    (measurableSet_ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) (t c))
    hΔo (t c) hTube
    (ellipsoidTube_subset_jointRiskContour_of_sos P_w w p
      (lib.shapeMatrices k_c) (lib.trajectories k_c) (Δ_o / M) t₀ tf hmom hsos hpos (t c) ht)

/-- **Single-Cycle Closed-Loop Rollout SOS Collision Bound**: connects a closed-loop rollout
`stochasticRollout f (x₀ ω_x) (lib.primitives k_c) (wSys ω_x) step` of library primitive `k_c`
to its tube `ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) tc` and SOS safety
certificate against `M` obstacles. -/
theorem onlineCycle_rollout_sos_collision_prob_le {Ω_x Ω_w Ω_sys : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w] [MeasurableSpace Ω_sys]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n m d T K : ℕ} (lib : PrimitiveLibrary n m T K)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_sys → EuclideanSpace ℝ (Fin n))
    (hf : Measurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × Ω_sys ↦ f z.1 z.2.1 z.2.2))
    {x₀ : Ω_x → EuclideanSpace ℝ (Fin n)} (hx₀ : Measurable x₀)
    (k_c : Fin K) (hmp : ∀ s : Fin T, Measurable (lib.primitives k_c s))
    {wSys : Ω_x → Fin T → Ω_sys} (hwSys : ∀ s : Fin T, Measurable (fun ω_x ↦ wSys ω_x s))
    (step : Fin (T + 1)) {wObs : Fin M → Ω_w → Fin d → ℝ} (hwObs : ∀ i : Fin M, Measurable (wObs i))
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (tc t₀ tf : ℝ) (ht : tc ∈ Set.Icc t₀ tf)
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, wObs i ω_w j ^ β j) P_w)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (wObs i) (p i))
      (fun i ↦ firstMomentPoly P_w (wObs i) (p i))
      (lib.shapeMatrices k_c) (lib.trajectories k_c) Δ_o t₀ tf)
    (hpos : ∀ (i : Fin M), ∀ s ∈ Set.Icc t₀ tf,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (wObs i) (p i)) x s)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x |
      stochasticRollout f (x₀ ω_x) (lib.primitives k_c) (wSys ω_x) step ∈
        ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) tc}) :
    (P_x.prod P_w).real {ω : Ω_x × Ω_w |
      stochasticRollout f (x₀ ω.1) (lib.primitives k_c) (wSys ω.1) step ∈
        jointObstacleSet p (fun i ↦ wObs i ω.2) tc} ≤ (M : ℝ) * Δ_o + Δ_tube :=
  singleCycle_multiObstacle_product_collision_prob_le P_x P_w
    (measurable_stochasticRollout f hf hx₀ hmp hwSys step) hwObs p
    (measurableSet_ellipsoidTube (lib.shapeMatrices k_c) (lib.trajectories k_c) tc)
    hΔo tc hTube
    (ellipsoidTube_subset_jointRiskContour_of_sos P_w wObs p
      (lib.shapeMatrices k_c) (lib.trajectories k_c) Δ_o t₀ tf hmom hsos hpos tc ht)

private lemma prod_obstacle_inter_tube_le {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x]
    (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {n d : ℕ} {Xc : Ω_x → EuclideanSpace ℝ (Fin n)} (hXc : Measurable Xc)
    {wi : Ω_w → Fin d → ℝ} (hwi : Measurable wi)
    (pi : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {δ : ℝ} (hδ : 0 ≤ δ) (tc : ℝ) (hSafe : S ⊆ riskContour P_w wi pi δ tc) :
    (P_x.prod P_w).real
        ({ω : Ω_x × Ω_w | Xc ω.1 ∈ obstacleSet pi (wi ω.2) tc} ∩
          {ω : Ω_x × Ω_w | Xc ω.1 ∈ S}) ≤
      δ := by
  let C : Set (Ω_x × Ω_w) := {ω | Xc ω.1 ∈ obstacleSet pi (wi ω.2) tc}
  let E : Set (Ω_x × Ω_w) := {ω | Xc ω.1 ∈ S}
  have hC : MeasurableSet C := measurableSet_obstacleSet_prod pi hXc hwi tc
  have hE : MeasurableSet E := hS.preimage (hXc.comp measurable_fst)
  have hSlice : ∀ ω_x : Ω_x, P_w (Prod.mk ω_x ⁻¹' (C ∩ E)) ≤ ENNReal.ofReal δ := by
    intro ω_x
    by_cases hx : Xc ω_x ∈ S
    · have hpre : Prod.mk ω_x ⁻¹' (C ∩ E) = {ω_w | Xc ω_x ∈ obstacleSet pi (wi ω_w) tc} := by
        ext ω_w
        simp [C, E, hx]
      rw [hpre, ← ofReal_measureReal (measure_ne_top P_w _)]
      exact ENNReal.ofReal_le_ofReal ((mem_riskContour_iff P_w wi pi δ tc (Xc ω_x)).mp (hSafe hx))
    · have hpre : Prod.mk ω_x ⁻¹' (C ∩ E) = ∅ := by
        ext ω_w
        simp [C, E, hx]
      simp [hpre]
  have hLInt : (P_x.prod P_w) (C ∩ E) ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply (hC.inter hE)]
    refine (lintegral_mono hSlice).trans ?_
    simp
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLInt).trans_eq (ENNReal.toReal_ofReal hδ)

private lemma prod_biInter_tube_eq {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    (N : ℕ) (S_x : ℕ → Set Ω_x) :
    (P_x.prod P_w).real (⋂ c ∈ Finset.range N, {ω : Ω_x × Ω_w | ω.1 ∈ S_x c}) =
      P_x.real (⋂ c ∈ Finset.range N, S_x c) := by
  have hEq :
      (⋂ c ∈ Finset.range N, {ω : Ω_x × Ω_w | ω.1 ∈ S_x c}) =
        (⋂ c ∈ Finset.range N, S_x c) ×ˢ (Set.univ : Set Ω_w) := by
    ext ω
    simp
  rw [hEq, Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real]

private lemma algorithm1_closedLoop_core {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x]
    (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N K L n m d T : ℕ} (lib : PrimitiveLibrary n m T L)
    (X : ℕ → Ω_x → EuclideanSpace ℝ (Fin n)) (hX : ∀ c < N, Measurable (X c))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (t : ℕ → ℝ) (k_c : ℕ → Fin L)
    {Δ_tube δ : ℝ} (hδ : 0 ≤ δ) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hSafe : ∀ c < N, ∀ i : Fin K,
      ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c) ⊆
        riskContour P_w (w c i) (p c i) δ (t c))
    (hCont : (1 - Δ_tube) ^ N ≤
      P_x.real (⋂ c ∈ Finset.range N,
        {ω_x | X c ω_x ∈ ellipsoidTube (lib.shapeMatrices (k_c c))
          (lib.trajectories (k_c c)) (t c)})) :
    (P_x.prod P_w).real
        (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
          {ω : Ω_x × Ω_w | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤
      (N : ℝ) * (K : ℝ) * δ + (N : ℝ) * Δ_tube := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun c ↦ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)
  let E : ℕ → Set (Ω_x × Ω_w) := fun c ↦ {ω | X c ω.1 ∈ S c}
  let C : ℕ → Fin K → Set (Ω_x × Ω_w) :=
    fun c i ↦ {ω | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}
  have hS : ∀ c < N, MeasurableSet (S c) := fun c _ ↦
    measurableSet_ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)
  have hE : ∀ c < N, MeasurableSet (E c) :=
    fun c hc ↦ (hS c hc).preimage ((hX c hc).comp measurable_fst)
  have hC : ∀ c < N, ∀ i : Fin K, MeasurableSet (C c i) :=
    fun c hc i ↦ measurableSet_obstacleSet_prod (p c i) (hX c hc) (hw c hc i) (t c)
  have hContProd : (1 - Δ_tube) ^ N ≤ (P_x.prod P_w).real (⋂ c ∈ Finset.range N, E c) := by
    change (1 - Δ_tube) ^ N ≤
      (P_x.prod P_w).real (⋂ c ∈ Finset.range N, {ω | ω.1 ∈ {ω_x | X c ω_x ∈ S c}})
    rw [prod_biInter_tube_eq P_x P_w N fun c ↦ {ω_x | X c ω_x ∈ S c}]
    exact hCont
  have hColl : ∀ c < N, ∀ i : Fin K, (P_x.prod P_w).real (C c i ∩ E c) ≤ δ :=
    fun c hc i ↦ prod_obstacle_inter_tube_le P_x P_w (hX c hc) (hw c hc i) (p c i)
      (hS c hc) hδ (t c) (hSafe c hc i)
  obtain ⟨h1, h2⟩ := multiCycle_multiObstacle_collision_prob_le
    (P_x.prod P_w) N K E C hE hC hΔ0 hΔ1 hContProd hColl
  exact h1.trans h2

/-- **End-to-End Closed-Loop Soundness of Algorithm 1**: suppose `N ≤ M` planning cycles are
executed under user-side risk budget `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ` with
`0 ≤ Δ_o` and `0 ≤ Δ_tube ≤ 1`. If at each cycle `c < N` the selected primitive `k_c c` is
verified via `IsJointSOSTubeCertificate` against the `K` uncertain obstacles at threshold `Δ_o`
over `[t₀ c, tf c]` (with finite noise moments and positive second moment `0 < P₁`) and the
`N`-cycle tube containment event holds with probability at least `(1 - Δ_tube) ^ N`, then the
probability of colliding with any obstacle across all `N` planning cycles is at most `Δ`. -/
theorem algorithm1_closedLoop_soundness {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N M K L n m d T : ℕ} (hNM : N ≤ M) (lib : PrimitiveLibrary n m T L)
    (X : ℕ → Ω_x → EuclideanSpace ℝ (Fin n)) (hX : ∀ c < N, Measurable (X c))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (t t₀ tf : ℕ → ℝ) (ht : ∀ c < N, t c ∈ Set.Icc (t₀ c) (tf c)) (k_c : ℕ → Fin L)
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hAlloc : (M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hmom : ∀ c < N, ∀ (i : Fin K) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w c i ω_w j ^ β j) P_w)
    (hsos : ∀ c < N, IsJointSOSTubeCertificate
      (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
      (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
      (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) Δ_o (t₀ c) (tf c))
    (hpos : ∀ c < N, ∀ i : Fin K, ∀ s ∈ Set.Icc (t₀ c) (tf c),
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s)
    (hCont : (1 - Δ_tube) ^ N ≤ P_x.real (⋂ c ∈ Finset.range N, {ω_x |
      X c ω_x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)})) :
    (P_x.prod P_w).real (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
      {ω : Ω_x × Ω_w | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤ Δ := by
  have hCore := algorithm1_closedLoop_core P_x P_w lib X hX w hw p t k_c hΔo hΔ0 hΔ1
    (fun c hc i ↦ ellipsoidTube_subset_riskContour_of_sos P_w (w c i) (p c i)
      (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) Δ_o (t₀ c) (tf c)
      (hmom c hc i) ((isJointSOSTubeCertificate_iff _ _ _ _ _ _ _).mp (hsos c hc) i)
      (hpos c hc i) (t c) (ht c hc)) hCont
  obtain ⟨_, hAllocBound⟩ := riskAllocation_multiObstacle_bound hNM hΔo hΔ0 hΔ1 hAlloc
  exact hCore.trans hAllocBound

/-- **Strict-Mean End-to-End Closed-Loop Soundness of Algorithm 1**: under strict negativity of
the first-moment polynomials `evalStateTimePoly (firstMomentPoly P_w (w c i) (p c i)) x s < 0`
on the selected tubes across cycles `c < N`, total collision probability over all `N` cycles and
`K` obstacles is at most `Δ`. -/
theorem algorithm1_closedLoop_soundness_strict {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N M K L n m d T : ℕ} (hNM : N ≤ M) (lib : PrimitiveLibrary n m T L)
    (X : ℕ → Ω_x → EuclideanSpace ℝ (Fin n)) (hX : ∀ c < N, Measurable (X c))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (t t₀ tf : ℕ → ℝ) (ht : ∀ c < N, t c ∈ Set.Icc (t₀ c) (tf c)) (k_c : ℕ → Fin L)
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hAlloc : (M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hmom : ∀ c < N, ∀ (i : Fin K) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w c i ω_w j ^ β j) P_w)
    (hsos : ∀ c < N, IsJointSOSTubeCertificate
      (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
      (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
      (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) Δ_o (t₀ c) (tf c))
    (hneg : ∀ c < N, ∀ i : Fin K, ∀ s ∈ Set.Icc (t₀ c) (tf c),
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        evalStateTimePoly (firstMomentPoly P_w (w c i) (p c i)) x s < 0)
    (hCont : (1 - Δ_tube) ^ N ≤ P_x.real (⋂ c ∈ Finset.range N, {ω_x |
      X c ω_x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)})) :
    (P_x.prod P_w).real (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
      {ω : Ω_x × Ω_w | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤ Δ := by
  have hCore := algorithm1_closedLoop_core P_x P_w lib X hX w hw p t k_c hΔo hΔ0 hΔ1
    (fun c hc i ↦ ellipsoidTube_subset_riskContour_of_sos_strict P_w (w c i) (p c i)
      (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) Δ_o (t₀ c) (tf c)
      (hmom c hc i) ((isJointSOSTubeCertificate_iff _ _ _ _ _ _ _).mp (hsos c hc) i)
      (hneg c hc i) (t c) (ht c hc)) hCont
  obtain ⟨_, hAllocBound⟩ := riskAllocation_multiObstacle_bound hNM hΔo hΔ0 hΔ1 hAlloc
  exact hCore.trans hAllocBound

/-- **End-to-End Closed-Loop Soundness of Algorithm 1 under Per-Obstacle Budget `Δ_o / K`**:
under user-side risk budget `(M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ` with `N ≤ M`, `0 ≤ Δ_o`, and
`0 ≤ Δ_tube ≤ 1`, if each cycle `c < N` verifies `IsJointSOSTubeCertificate` against the `K`
obstacles at per-obstacle threshold `Δ_o / K`, then total collision probability over all `N`
planning cycles and `K` obstacles is at most `Δ`. -/
theorem algorithm1_closedLoop_soundness_of_div {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N M K L n m d T : ℕ} (hNM : N ≤ M) (lib : PrimitiveLibrary n m T L)
    (X : ℕ → Ω_x → EuclideanSpace ℝ (Fin n)) (hX : ∀ c < N, Measurable (X c))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (t t₀ tf : ℕ → ℝ) (ht : ∀ c < N, t c ∈ Set.Icc (t₀ c) (tf c)) (k_c : ℕ → Fin L)
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hAlloc : (M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hmom : ∀ c < N, ∀ (i : Fin K) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w c i ω_w j ^ β j) P_w)
    (hsos : ∀ c < N, IsJointSOSTubeCertificate
      (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
      (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
      (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (Δ_o / K) (t₀ c) (tf c))
    (hpos : ∀ c < N, ∀ i : Fin K, ∀ s ∈ Set.Icc (t₀ c) (tf c),
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s)
    (hCont : (1 - Δ_tube) ^ N ≤ P_x.real (⋂ c ∈ Finset.range N, {ω_x |
      X c ω_x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)})) :
    (P_x.prod P_w).real (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
      {ω : Ω_x × Ω_w | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤ Δ := by
  have hDivNonneg : 0 ≤ Δ_o / (K : ℝ) := div_nonneg hΔo (Nat.cast_nonneg K)
  have hCore := algorithm1_closedLoop_core P_x P_w lib X hX w hw p t k_c hDivNonneg hΔ0 hΔ1
    (fun c hc i ↦ ellipsoidTube_subset_riskContour_of_sos P_w (w c i) (p c i)
      (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (Δ_o / K) (t₀ c) (tf c)
      (hmom c hc i) ((isJointSOSTubeCertificate_iff _ _ _ _ _ _ _).mp (hsos c hc) i)
      (hpos c hc i) (t c) (ht c hc)) hCont
  have hK : (K : ℝ) * (Δ_o / K) ≤ Δ_o := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simpa using hΔo
    · rw [mul_div_cancel₀ Δ_o (Nat.cast_ne_zero.mpr hKpos.ne')]
  have hNK : (N : ℝ) * (K : ℝ) * (Δ_o / K) ≤ (N : ℝ) * Δ_o := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg N)
  obtain ⟨_, hAllocBound⟩ := riskAllocation_bound hNM hΔo hΔ0 hΔ1 hAlloc
  linarith

/-- **Algorithm 1 Online Selection Soundness**: when at each cycle `c < N` the online planner
invokes `selectBestFeasiblePrimitive` on a decidable feasibility predicate `feasible c` implying
`IsJointSOSTubeCertificate` and selects `k_c c`, the closed-loop `N`-cycle collision probability
is bounded by `Δ` under `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ`. -/
theorem algorithm1_onlineSelection_soundness {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N M K L n m d T : ℕ} (hNM : N ≤ M) (lib : PrimitiveLibrary n m T L)
    (X : ℕ → Ω_x → EuclideanSpace ℝ (Fin n)) (hX : ∀ c < N, Measurable (X c))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (t t₀ tf : ℕ → ℝ) (ht : ∀ c < N, t c ∈ Set.Icc (t₀ c) (tf c))
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (feasible : ℕ → Fin L → Prop) [∀ c, DecidablePred (feasible c)]
    (hImp : ∀ c < N, ∀ k : Fin L, feasible c k →
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
        (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
        (lib.shapeMatrices k) (lib.trajectories k) Δ_o (t₀ c) (tf c))
    (k_c : ℕ → Fin L)
    (hsel : ∀ c < N, selectBestFeasiblePrimitive (feasible c) lib.cost = some (k_c c))
    (hAlloc : (M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hmom : ∀ c < N, ∀ (i : Fin K) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w c i ω_w j ^ β j) P_w)
    (hpos : ∀ c < N, ∀ i : Fin K, ∀ s ∈ Set.Icc (t₀ c) (tf c),
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s)
    (hCont : (1 - Δ_tube) ^ N ≤ P_x.real (⋂ c ∈ Finset.range N, {ω_x |
      X c ω_x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)})) :
    (P_x.prod P_w).real (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
      {ω : Ω_x × Ω_w | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤ Δ :=
  algorithm1_closedLoop_soundness P_x P_w hNM lib X hX w hw p t t₀ tf ht k_c
    hΔo hΔ0 hΔ1 hAlloc hmom
    (fun c hc ↦ hImp c hc (k_c c) (selectBestFeasiblePrimitive_feasible (hsel c hc)))
    hpos hCont

end OnlineClosedLoopSoundness

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma rademacher_disc_moments_int (β : Fin 1 →₀ ℕ) :
    Integrable (fun ω ↦ ∏ _j : Fin 1, ((7 + ω) / 20) ^ β 0)
      TauCeti.Probability.rademacherMeasure := by
  simp

private lemma movingDiscTube_dist_ge {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ellipsoidTube ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ![Polynomial.X + Polynomial.C 2, 0] t) :
    (9000 : ℝ) ≤ (x 0 - 100) ^ 2 + (x 1 - 0) ^ 2 := by
  rw [mem_ellipsoidTube_smul_one_iff] at hx
  let traj : PolyTrajectory 2 := ![Polynomial.X + Polynomial.C 2, 0]
  have hsq : (x 0 - evalPolyTraj traj t 0) ^ 2 ≤ ‖x - evalPolyTraj traj t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (x - evalPolyTraj traj t), Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x 1 - evalPolyTraj traj t 1)]
  have htraj0 : evalPolyTraj traj t 0 = t + 2 := by simp [traj]
  rw [htraj0] at hsq
  have hx0Le : x 0 ≤ 7 / 2 := by
    linarith [(abs_le_of_sq_le_sq' (by linarith : (x 0 - (t + 2)) ^ 2 ≤ (1 / 2) ^ 2)
      (by norm_num)).2, ht.2]
  nlinarith [sq_nonneg (x 1)]

/-- **Non-Vacuity Witness for Objective-Ranked Selection and Monotone Binary Search**:
constructs a 2-primitive library `lib : PrimitiveLibrary 2 1 1 2` against the 2D Rademacher disc
obstacle `p(x, y, w, t) = x^2 + y^2 - w^2` (`w ∈ {3/10, 4/10}`), showing primitive `0` is unsafe,
primitive `1` is SOS-safe, `feasible` is monotone, both `selectBestFeasiblePrimitive` and
`orderedPrimitiveSearch` return `some 1`, and the selected tube lies in `jointRiskContour`. -/
theorem nonvacuous_onlineSelection_and_binarySearch :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : Fin 1 → ℝ → Fin 1 → ℝ := fun _ ω _ ↦ (7 + ω) / 20
    let p : Fin 1 → ObstaclePoly 2 1 := fun _ ↦
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let lib : PrimitiveLibrary 2 1 1 2 :=
      { primitives := fun k _ _ ↦ if k = 0 then 0 else WithLp.toLp 2 ![1]
        trajectories := fun k ↦ if k = 0 then 0 else ![Polynomial.X + Polynomial.C 2, 0]
        shapeMatrices := fun _ ↦ Q
        cost := fun k ↦ if k = 0 then 1 else 5 }
    let feasible : Fin 2 → Prop := fun k ↦
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly μ (w i) (p i))
        (fun i ↦ firstMomentPoly μ (w i) (p i))
        (lib.shapeMatrices k) (lib.trajectories k) (1 / 10) 0 1
    ∃ _ : DecidablePred feasible,
      ¬ feasible 0 ∧ feasible 1 ∧ Monotone feasible ∧
      (∀ [DecidablePred feasible],
        selectBestFeasiblePrimitive feasible lib.cost = some 1 ∧
        orderedPrimitiveSearch feasible = some 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ellipsoidTube (lib.shapeMatrices 1) (lib.trajectories 1) t ⊆
          jointRiskContour μ w p (1 / 10) t) := by
  classical
  intro μ w p Q lib feasible
  obtain ⟨_, _, hsos1, hsub1⟩ := nonvacuous_sosTubeCertificate_moving_disc
  have hmom : ∀ (i : Fin 1) (β : Fin 1 →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, w i ω j ^ β j) μ :=
    fun _ β _ ↦ rademacher_disc_moments_int β
  have h1 : feasible 1 :=
    (isJointSOSTubeCertificate_iff _ _ _ _ _ _ _).mpr fun i ↦ by
      fin_cases i
      exact hsos1
  have hpos1 : ∀ (i : Fin 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices 1) (lib.trajectories 1) t,
        0 < evalStateTimePoly (secondMomentPoly μ (w i) (p i)) x t := by
    intro i t ht x hx
    fin_cases i
    have hrc : x ∈ innerRiskContour μ (w 0) (p 0) (1 / 10) t := (hsub1 t ht).1 hx
    exact (mem_innerRiskContour_iff_momentPoly μ (w 0) (p 0) (1 / 10) t x (hmom 0)).mp hrc |>.2.1
  have h0 : ¬ feasible 0 := by
    intro hf0
    have hpos0 : ∀ (i : Fin 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ ellipsoidTube (lib.shapeMatrices 0) (lib.trajectories 0) t,
          0 < evalStateTimePoly (secondMomentPoly μ (w i) (p i)) x t := by
      intro i t _ x _
      fin_cases i
      have hVal : ∀ ω : ℝ, negObstacleRV (p 0) (w 0) x t ω =
          ((7 + ω) / 20) ^ 2 - (x 0 ^ 2 + x 1 ^ 2) := fun ω ↦ by
        simp [p, w]
      rw [evalStateTimePoly_secondMomentPoly μ (w 0) (p 0) x t (hmom 0)]
      simp_rw [hVal]
      rw [TauCeti.Probability.integral_rademacherMeasure]
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (x 0 ^ 2 + x 1 ^ 2 - 1 / 8)]
    have hSafe0 := ellipsoidTube_subset_jointRiskContour_of_sos μ w p
      (lib.shapeMatrices 0) (lib.trajectories 0) (1 / 10) 0 1 hmom hf0 hpos0 0 (by simp)
    have hMem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        ellipsoidTube (lib.shapeMatrices 0) (lib.trajectories 0) 0 := by
      have hTraj0 : evalPolyTraj (lib.trajectories 0) 0 = 0 := by simp [lib]
      rw [mem_ellipsoidTube_iff, hTraj0, sub_zero, quadForm_zero]
      norm_num
    have hProb := (mem_jointRiskContour_iff μ w p (1 / 10) 0 0).mp (hSafe0 hMem0) 0
    have hUniv : {ω : ℝ | (0 : EuclideanSpace ℝ (Fin 2)) ∈ obstacleSet (p 0) (w 0 ω) 0} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_obstacleSet_iff, evalObstaclePoly_sub,
        evalObstaclePoly_add, evalObstaclePoly_pow, evalObstaclePoly_X_state,
        evalObstaclePoly_X_noise, PiLp.zero_apply, Set.mem_univ, iff_true, p, w]
      norm_num
      positivity
    rw [hUniv, probReal_univ] at hProb
    norm_num at hProb
  have hMono : Monotone feasible := by
    intro a b hab ha
    fin_cases a <;> fin_cases b
    · exact ha
    · exact h1
    · exact False.elim (absurd hab (by decide))
    · exact h1
  have hSel : ∀ [DecidablePred feasible],
      selectBestFeasiblePrimitive feasible lib.cost = some 1 := by
    intro _
    have hSome := (selectBestFeasiblePrimitive_isSome_iff feasible lib.cost).mpr ⟨1, h1⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hSome
    fin_cases k
    · exact False.elim (h0 (selectBestFeasiblePrimitive_feasible hk))
    · exact hk
  refine ⟨inferInstance, h0, h1, hMono, fun [DecidablePred feasible] ↦ ⟨hSel, ?_⟩, ?_⟩
  · have hSome := (orderedPrimitiveSearch_complete_of_monotone hMono).mpr ⟨1, h1⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hSome
    fin_cases k
    · exact False.elim (h0 (orderedPrimitiveSearch_feasible hk))
    · exact hk
  · intro t ht
    exact selectBestFeasiblePrimitive_sos_safe μ lib w p (1 / 10) 0 1 hmom hSel hpos1 t ht

/-- **Non-Vacuity Witness for Distant Ball Obstacle Pruning**: for the moving 2D tube
`traj(t) = (2 + t, 0)`, `Q = 4 • 1` over `[0, 1]` and a distant uncertain ball obstacle centered
at `(100, 0)` with Rademacher radius `w(ω) ∈ {3/10, 4/10}`, `distantBallObstacle_safe` certifies
both `innerRiskContour` and `riskContour` inclusion at `Δ = 1 / 10`. -/
theorem nonvacuous_distantBallObstacle_pruning :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : ℝ → Fin 1 → ℝ := fun ω _ ↦ if ω ≤ 0 then 3 / 10 else 4 / 10
    let c : Fin 2 → ℝ := ![100, 0]
    let traj : PolyTrajectory 2 := ![Polynomial.X + Polynomial.C 2, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ellipsoidTube Q traj t ⊆ innerRiskContour μ w (ballObstaclePoly c) (1 / 10) t ∧
      ellipsoidTube Q traj t ⊆ riskContour μ w (ballObstaclePoly c) (1 / 10) t := by
  intro μ w c traj Q t ht
  have hwMeas : Measurable (fun ω : ℝ ↦ w ω 0 ^ 2) :=
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const).pow_const 2
  have hwBound : ∀ ω : ℝ, w ω 0 ^ 2 ≤ 1 := fun ω ↦ by
    dsimp only [w]
    split_ifs <;> norm_num
  have hwMemLp : MemLp (fun ω ↦ w ω 0 ^ 2) 2 μ :=
    MemLp.of_bound hwMeas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hwBound ω)
  have hMean : (∫ ω, w ω 0 ^ 2 ∂μ) = 1 / 8 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num [w]
  have hVarLe : variance (fun ω ↦ w ω 0 ^ 2) μ ≤ 1 := by
    rw [variance_eq_sub hwMemLp]
    simp only [Pi.pow_apply]
    have h2 : (∫ ω, (w ω 0 ^ 2) ^ 2 ∂μ) ≤ 1 := by
      rw [TauCeti.Probability.integral_rademacherMeasure]
      norm_num [w]
    nlinarith [sq_nonneg (∫ ω, w ω 0 ^ 2 ∂μ)]
  refine distantBallObstacle_safe μ w c Q traj (1 / 10) t hwMemLp (fun x hx ω ↦ ?_)
    (fun x hx ↦ ?_)
  · have hDist := movingDiscTube_dist_ge ht hx
    rw [Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hwBound ω]
  · have hDist := movingDiscTube_dist_ge ht hx
    have hRhs : (1 : ℝ) ≤ (1 / 10) * ((∑ i : Fin 2, (x i - c i) ^ 2) - 1 / 8) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    rw [hMean]
    exact hVarLe.trans hRhs

/-- **Non-Vacuity Witness for End-to-End Closed-Loop Algorithm 1**: instantiates
`algorithm1_closedLoop_soundness` over `N = 2` planning cycles (`M = 2`, `K = 1`) on
`(ℝ, rademacherMeasure) × (ℝ, rademacherMeasure)` with moving 2D ellipsoidal tubes, Rademacher disc
obstacle, `Δ_o = 1 / 10`, `Δ_tube = 1 / 20`, and user risk budget `Δ = 3 / 10`. -/
theorem nonvacuous_algorithm1_closedLoop :
    let P_x := TauCeti.Probability.rademacherMeasure
    let P_w := TauCeti.Probability.rademacherMeasure
    let X : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun c ω_x ↦ WithLp.toLp 2 ![2 + (c : ℝ) + ω_x / 4, 0]
    let w : ℕ → Fin 1 → ℝ → Fin 1 → ℝ := fun _ _ ω_w _ ↦ (7 + ω_w) / 20
    let p : ℕ → Fin 1 → ObstaclePoly 2 1 := fun _ _ ↦
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2
    let t : ℕ → ℝ := fun c ↦ (c : ℝ)
    (P_x.prod P_w).real
        (⋃ c ∈ Finset.range 2, ⋃ i : Fin 1,
          {ω : ℝ × ℝ | X c ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤
      3 / 10 := by
  intro P_x P_w X w p t
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let traj : PolyTrajectory 2 := ![Polynomial.X + Polynomial.C 2, 0]
  let lib : PrimitiveLibrary 2 1 1 1 :=
    { primitives := fun _ _ _ ↦ WithLp.toLp 2 ![1]
      trajectories := fun _ ↦ traj
      shapeMatrices := fun _ ↦ Q
      cost := fun _ ↦ 1 }
  obtain ⟨_, _, hsos, hsub⟩ := nonvacuous_sosTubeCertificate_moving_disc
  have hX : ∀ c < 2, Measurable (X c) := by
    intro c _
    refine (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).measurable.comp (measurable_pi_iff.mpr ?_)
    intro j
    fin_cases j
    · exact measurable_const.add (measurable_id.div_const 4)
    · exact measurable_const
  have hw : ∀ c < 2, ∀ i : Fin 1, Measurable (w c i) :=
    fun _ _ _ ↦ measurable_pi_iff.mpr fun _ ↦ (measurable_const.add measurable_id).div_const 20
  have ht : ∀ c < 2, t c ∈ Set.Icc (0 : ℝ) 1 := by
    intro c hc
    have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl <;> simp [t]
  have hmom : ∀ c < 2, ∀ (i : Fin 1) (β : Fin 1 →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin 1, w c i ω_w j ^ β j) P_w :=
    fun _ _ _ β _ ↦ rademacher_disc_moments_int β
  have hsos' : ∀ c < 2, IsJointSOSTubeCertificate
      (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
      (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
      (lib.shapeMatrices 0) (lib.trajectories 0) (1 / 10) 0 1 := fun _ _ ↦
    (isJointSOSTubeCertificate_iff _ _ _ _ _ _ _).mpr fun i ↦ by
      fin_cases i
      exact hsos
  have hpos : ∀ c < 2, ∀ i : Fin 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices 0) (lib.trajectories 0) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s := by
    intro c _ i s hs x hx
    fin_cases i
    have hrc : x ∈ innerRiskContour P_w (w c 0) (p c 0) (1 / 10) s := (hsub s hs).1 hx
    exact (mem_innerRiskContour_iff_momentPoly P_w (w c 0) (p c 0) (1 / 10) s x
      (hmom c (by omega) 0)).mp hrc |>.2.1
  have hCont : (1 - (1 / 20 : ℝ)) ^ 2 ≤
      P_x.real (⋂ c ∈ Finset.range 2,
        {ω_x | X c ω_x ∈ ellipsoidTube (lib.shapeMatrices 0) (lib.trajectories 0) (t c)}) := by
    have hSub : {(-1 : ℝ), (1 : ℝ)} ⊆ ⋂ c ∈ Finset.range 2,
        {ω_x | X c ω_x ∈ ellipsoidTube (lib.shapeMatrices 0) (lib.trajectories 0) (t c)} := by
      intro ω_x hω
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
      intro c _
      rw [mem_ellipsoidTube_smul_one_iff]
      have hNormSq : ‖X c ω_x - evalPolyTraj (lib.trajectories 0) (t c)‖ ^ 2 =
          (ω_x / 4) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, evalPolyTraj_apply, X, lib, traj, t]
        simp
        ring
      rw [hNormSq]
      rcases hω with rfl | rfl <;> norm_num
    have hMono := measureReal_mono hSub (measure_ne_top P_x _)
    have hDisj : Disjoint {(-1 : ℝ)} {(1 : ℝ)} :=
      (Set.disjoint_singleton (a := (-1 : ℝ)) (b := (1 : ℝ))).mpr (by norm_num)
    have hPair : P_x.real {(-1 : ℝ), (1 : ℝ)} = 1 := by
      rw [← Set.singleton_union, measureReal_union hDisj (MeasurableSet.singleton _),
        Measure.real, TauCeti.Probability.rademacherMeasure_singleton,
        Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
      norm_num
    linarith
  exact algorithm1_closedLoop_soundness P_x P_w (N := 2) (M := 2) (K := 1) le_rfl
    lib X hX w hw p t (fun _ ↦ 0) (fun _ ↦ 1) ht (fun _ ↦ 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmom hsos' hpos hCont

end NonVacuityWitnesses

end Papers.arxiv_2303_01631
