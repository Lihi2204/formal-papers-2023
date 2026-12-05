module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janine Matschek, Johanna Bethge, Rolf
   Findeisen, "Safe Machine-Learning-supported Model Predictive Force and Motion Control in
   Robotics", arXiv:2303.04569 (v1), https://arxiv.org/abs/2303.04569. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.RecedingHorizon
public import PaperLib.Statistics.GaussianProcess.Posterior
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Problem Setup, Path-Following Optimal Control, and Gaussian Process Force Modeling

Core definitions, task specifications, path-following sampled-data optimal control problem
formulations, and Gaussian process hybrid output models for constrained safe robot force and
motion control (`arXiv:2303.04569v1`), proved under standard Lean axioms:

1. **Nonlinear controlled plant, standing regularity, and path-following task**:
   `systemOutput`, `IsGlobalSystemTrajectory`, `IsClosedOutputCompactInput`,
   `IsRegularStateDynamics`, `IsRegularOutputMap`, `IsRegularSystemDynamics`,
   `pathParamInterval`, `pathEndParam`, `referencePathSet`, `SatisfiesPathFollowingTask`, and
   `tendsto_infDist_referencePathSet_zero`.
2. **Hybrid first-principles plus machine-learning output model and learning task**:
   `hybridOutput`, `IsRegularOutputMap.hybridOutput`, and `SatisfiesOutputLearningTask`.
3. **Path-following sampled-data optimal control problem and augmented Bolza bridges**:
   `pathFollowingError`, `augmentedTraj`, `augmentedInput`, `augmentedDynamics`,
   `augmentedStageCost`, `augmentedTerminalCost`, `augmentedConstraintSet`,
   `isClosed_augmentedConstraintSet`, `pathFollowingCost`, `pathFollowingCost_eq_bolzaCost`,
   `IsFeasiblePathFollowingOCP`, `isFeasiblePathFollowingOCP_iff_augmented`,
   `IsOptimalPathFollowingOCP`, `isOptimalPathFollowingOCP_iff_augmented`,
   `IsPathFollowingMPCLoop`, and `isPathFollowingMPCLoop_iff_augmented`.
4. **Gaussian process noisy force observations and hybrid posterior mean**:
   `noisyForceObs`, `gpResidualTargets`, `gpMeanVec`, `hybridGPMean`,
   `hybridGPMean_eq_hybridOutput`, `hybridGPMean_eval_of_posDef`, and
   `gpResidualJointObservation_hasLaw`.

## Main declarations

- `Papers.arxiv_2303_04569.systemOutput`, `Papers.arxiv_2303_04569.IsGlobalSystemTrajectory`,
  `Papers.arxiv_2303_04569.IsClosedOutputCompactInput`,
  `Papers.arxiv_2303_04569.IsRegularStateDynamics`,
  `Papers.arxiv_2303_04569.IsRegularOutputMap`,
  `Papers.arxiv_2303_04569.IsRegularSystemDynamics`.
- `Papers.arxiv_2303_04569.pathParamInterval`, `Papers.arxiv_2303_04569.pathEndParam`,
  `Papers.arxiv_2303_04569.referencePathSet`,
  `Papers.arxiv_2303_04569.SatisfiesPathFollowingTask`,
  `Papers.arxiv_2303_04569.tendsto_infDist_referencePathSet_zero`.
- `Papers.arxiv_2303_04569.hybridOutput`,
  `Papers.arxiv_2303_04569.SatisfiesOutputLearningTask`.
- `Papers.arxiv_2303_04569.pathFollowingError`, `Papers.arxiv_2303_04569.augmentedDynamics`,
  `Papers.arxiv_2303_04569.augmentedStageCost`,
  `Papers.arxiv_2303_04569.augmentedTerminalCost`,
  `Papers.arxiv_2303_04569.augmentedConstraintSet`,
  `Papers.arxiv_2303_04569.pathFollowingCost`,
  `Papers.arxiv_2303_04569.IsFeasiblePathFollowingOCP`,
  `Papers.arxiv_2303_04569.IsOptimalPathFollowingOCP`,
  `Papers.arxiv_2303_04569.IsPathFollowingMPCLoop`.
- `Papers.arxiv_2303_04569.noisyForceObs`, `Papers.arxiv_2303_04569.gpResidualTargets`,
  `Papers.arxiv_2303_04569.gpMeanVec`, `Papers.arxiv_2303_04569.hybridGPMean`,
  `Papers.arxiv_2303_04569.gpResidualJointObservation_hasLaw`.

## Source correspondence

Compiled source in `arXiv:2303.04569v1`:
- `Section_Task.tex:19-25`:
  `systemOutput`, `IsGlobalSystemTrajectory` (reusing `Dynamics.IsACTrajectoryOn`).
- `Section_Task.tex:35-37` (`\label{ass:compact_sets_xu}`, Assumption 1):
  `IsClosedOutputCompactInput`.
- `Section_Task.tex:39-44` (`\label{ass:Lipschitz_xy_unique}`, Assumption 2):
  `IsRegularStateDynamics`, `IsRegularOutputMap`, `IsRegularSystemDynamics`,
  `isRegularSystemDynamics_of_state_and_output`.
- `Section_Task.tex:46-51`:
  `pathParamInterval`, `pathEndParam`, `referencePathSet`.
- `Section_Task.tex:55-67` (`\label{task:path_following}`, Task 1):
  `SatisfiesPathFollowingTask`, `tendsto_infDist_referencePathSet_zero`.
- `Section_Task.tex:75-78`: `hybridOutput`.
- `Section_Task.tex:94-104` (`\label{task:GP}`, Task 2): `SatisfiesOutputLearningTask`.
- `Section_MPC_Force.tex:8-35`:
  `pathFollowingError`, `augmentedTraj`, `augmentedInput`, `augmentedDynamics`,
  `augmentedStageCost`, `augmentedTerminalCost`, `augmentedConstraintSet`, `pathFollowingCost`,
  `pathFollowingCost_eq_bolzaCost`, `IsFeasiblePathFollowingOCP`,
  `isFeasiblePathFollowingOCP_iff_augmented`, `IsOptimalPathFollowingOCP`,
  `isOptimalPathFollowingOCP_iff_augmented`, `IsPathFollowingMPCLoop`,
  `isPathFollowingMPCLoop_iff_augmented`.
- `Section_GP.tex:30-85` and
  `Section_GPMPC.tex:26-27,60-61`: `noisyForceObs`, `gpResidualTargets`, `gpMeanVec`,
  `hybridGPMean`, `hybridGPMean_eq_hybridOutput`, `hybridGPMean_eval_of_posDef`,
  `gpResidualJointObservation_hasLaw`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04569

open Filter MeasureTheory Metric ProbabilityTheory Set Topology

/-! ### 1. Nonlinear controlled plant, standing regularity, and path-following task -/

section PlantAndTask

variable {nx nu ny : ℕ}

/-- Time-varying controlled output signal `t ↦ h (x t)` associated with a state trajectory `x`
and output map `h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)`. -/
def systemOutput (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) : EuclideanSpace ℝ (Fin ny) :=
  h (x t)

theorem systemOutput_def (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) : systemOutput h x = fun t ↦ h (x t) := by rfl

@[simp, grind =]
theorem systemOutput_apply (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) : systemOutput h x t = h (x t) := by rfl

/-- Global forward-time Carathéodory / absolutely continuous trajectory on `[0, ∞)` starting at
`x₀`, meaning `Dynamics.IsACTrajectoryOn f 0 b x₀ x u` holds for all `b ≥ 0`. -/
def IsGlobalSystemTrajectory
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) : Prop :=
  ∀ b ≥ (0 : ℝ), Dynamics.IsACTrajectoryOn f 0 b x₀ x u

theorem isGlobalSystemTrajectory_def
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) :
    IsGlobalSystemTrajectory f x₀ x u = (∀ b ≥ (0 : ℝ), Dynamics.IsACTrajectoryOn f 0 b x₀ x u) :=
  by rfl

@[simp, grind =]
theorem isGlobalSystemTrajectory_iff
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {x₀ : EuclideanSpace ℝ (Fin nx)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} :
    IsGlobalSystemTrajectory f x₀ x u ↔ ∀ b ≥ (0 : ℝ), Dynamics.IsACTrajectoryOn f 0 b x₀ x u :=
  by rfl

/-- Initial-state projection `x 0 = x₀` for a global controlled trajectory. -/
theorem IsGlobalSystemTrajectory.init
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {x₀ : EuclideanSpace ℝ (Fin nx)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} (h : IsGlobalSystemTrajectory f x₀ x u) : x 0 = x₀ :=
  (h 0 le_rfl).init

/-- Standing topological hypothesis on constraint sets: state set `X_set` is closed, output set
`Y_set` is closed, and control input set `U_set` is compact. -/
def IsClosedOutputCompactInput (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (Y_set : Set (EuclideanSpace ℝ (Fin ny))) (U_set : Set (EuclideanSpace ℝ (Fin nu))) : Prop :=
  IsClosed X_set ∧ IsClosed Y_set ∧ IsCompact U_set

theorem isClosedOutputCompactInput_def (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (Y_set : Set (EuclideanSpace ℝ (Fin ny))) (U_set : Set (EuclideanSpace ℝ (Fin nu))) :
    IsClosedOutputCompactInput X_set Y_set U_set =
      (IsClosed X_set ∧ IsClosed Y_set ∧ IsCompact U_set) := by rfl

@[simp, grind =]
theorem isClosedOutputCompactInput_iff {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    {Y_set : Set (EuclideanSpace ℝ (Fin ny))} {U_set : Set (EuclideanSpace ℝ (Fin nu))} :
    IsClosedOutputCompactInput X_set Y_set U_set ↔
      IsClosed X_set ∧ IsClosed Y_set ∧ IsCompact U_set := by rfl

/-- Replacing the output constraint set by any closed tightened set `Y_tilde` preserves
`IsClosedOutputCompactInput`. -/
theorem IsClosedOutputCompactInput.replace_output {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    {Y_set Y_tilde : Set (EuclideanSpace ℝ (Fin ny))} {U_set : Set (EuclideanSpace ℝ (Fin nu))}
    (h : IsClosedOutputCompactInput X_set Y_set U_set) (hY : IsClosed Y_tilde) :
    IsClosedOutputCompactInput X_set Y_tilde U_set := by
  rw [isClosedOutputCompactInput_iff] at h ⊢; exact ⟨h.1, hY, h.2.2⟩

section Regularity

variable (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
  (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
  (X_set : Set (EuclideanSpace ℝ (Fin nx))) (U_set : Set (EuclideanSpace ℝ (Fin nu)))

/-- State-dynamics regularity and well-posedness on `X_set ×ˢ U_set`: `Function.uncurry f` is
`C¹` and locally Lipschitz on `X_set ×ˢ U_set`, and for every `b ≥ 0`, `x₀ ∈ X_set`, and
continuous input `u` on `[0, b]` valued in `U_set`, there exists an absolutely continuous
solution on `[0, b]` that is unique on `Icc 0 b`. -/
def IsRegularStateDynamics : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry f) (X_set ×ˢ U_set) ∧
    LocallyLipschitzOn (X_set ×ˢ U_set) (Function.uncurry f) ∧
    ∀ ⦃b : ℝ⦄, 0 ≤ b → ∀ ⦃x₀ : EuclideanSpace ℝ (Fin nx)⦄, x₀ ∈ X_set →
      ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin nu)⦄, ContinuousOn u (Icc 0 b) →
        (∀ τ ∈ Icc 0 b, u τ ∈ U_set) →
        (∃ x : ℝ → EuclideanSpace ℝ (Fin nx), Dynamics.IsACTrajectoryOn f 0 b x₀ x u) ∧
          ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin nx),
            Dynamics.IsACTrajectoryOn f 0 b x₀ x₁ u →
            Dynamics.IsACTrajectoryOn f 0 b x₀ x₂ u → EqOn x₁ x₂ (Icc 0 b)

theorem isRegularStateDynamics_def :
    IsRegularStateDynamics f X_set U_set =
      (ContDiffOn ℝ 1 (Function.uncurry f) (X_set ×ˢ U_set) ∧
        LocallyLipschitzOn (X_set ×ˢ U_set) (Function.uncurry f) ∧
        ∀ ⦃b : ℝ⦄, 0 ≤ b → ∀ ⦃x₀ : EuclideanSpace ℝ (Fin nx)⦄, x₀ ∈ X_set →
          ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin nu)⦄, ContinuousOn u (Icc 0 b) →
            (∀ τ ∈ Icc 0 b, u τ ∈ U_set) →
            (∃ x : ℝ → EuclideanSpace ℝ (Fin nx), Dynamics.IsACTrajectoryOn f 0 b x₀ x u) ∧
              ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin nx),
                Dynamics.IsACTrajectoryOn f 0 b x₀ x₁ u →
                Dynamics.IsACTrajectoryOn f 0 b x₀ x₂ u → EqOn x₁ x₂ (Icc 0 b)) := by rfl

variable {f X_set U_set} in
@[simp, grind =]
theorem isRegularStateDynamics_iff :
    IsRegularStateDynamics f X_set U_set ↔
      ContDiffOn ℝ 1 (Function.uncurry f) (X_set ×ˢ U_set) ∧
        LocallyLipschitzOn (X_set ×ˢ U_set) (Function.uncurry f) ∧
        ∀ ⦃b : ℝ⦄, 0 ≤ b → ∀ ⦃x₀ : EuclideanSpace ℝ (Fin nx)⦄, x₀ ∈ X_set →
          ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin nu)⦄, ContinuousOn u (Icc 0 b) →
            (∀ τ ∈ Icc 0 b, u τ ∈ U_set) →
            (∃ x : ℝ → EuclideanSpace ℝ (Fin nx), Dynamics.IsACTrajectoryOn f 0 b x₀ x u) ∧
              ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin nx),
                Dynamics.IsACTrajectoryOn f 0 b x₀ x₁ u →
                Dynamics.IsACTrajectoryOn f 0 b x₀ x₂ u → EqOn x₁ x₂ (Icc 0 b) := by rfl

/-- Output-map regularity on `X_set`: `h` is `C¹` and locally Lipschitz on `X_set`. -/
def IsRegularOutputMap : Prop :=
  ContDiffOn ℝ 1 h X_set ∧ LocallyLipschitzOn X_set h

theorem isRegularOutputMap_def :
    IsRegularOutputMap h X_set = (ContDiffOn ℝ 1 h X_set ∧ LocallyLipschitzOn X_set h) := by rfl

variable {h X_set} in
@[simp, grind =]
theorem isRegularOutputMap_iff :
    IsRegularOutputMap h X_set ↔ ContDiffOn ℝ 1 h X_set ∧ LocallyLipschitzOn X_set h := by rfl

variable {h X_set} in
/-- Any `C¹` map on a convex state set `X_set` is automatically locally Lipschitz on `X_set`,
hence satisfies `IsRegularOutputMap`. -/
theorem isRegularOutputMap_of_contDiffOn_convex
    (hX : Convex ℝ X_set) (hh : ContDiffOn ℝ 1 h X_set) : IsRegularOutputMap h X_set :=
  ⟨hh, hh.locallyLipschitzOn hX⟩

variable {h} in
/-- Any globally `C¹` map on `EuclideanSpace ℝ (Fin nx)` satisfies `IsRegularOutputMap` on every
subset `X_set`, without requiring convexity of `X_set`. -/
theorem isRegularOutputMap_of_contDiff (hh : ContDiff ℝ 1 h) : IsRegularOutputMap h X_set :=
  ⟨hh.contDiffOn, (hh.contDiffOn.locallyLipschitzOn convex_univ).mono (subset_univ X_set)⟩

/-- Combined nonlinear plant and output regularity on `(X_set, U_set)`: conjunction of
`IsRegularStateDynamics f X_set U_set` and `IsRegularOutputMap h X_set`. -/
def IsRegularSystemDynamics : Prop :=
  IsRegularStateDynamics f X_set U_set ∧ IsRegularOutputMap h X_set

theorem isRegularSystemDynamics_def :
    IsRegularSystemDynamics f h X_set U_set =
      (IsRegularStateDynamics f X_set U_set ∧ IsRegularOutputMap h X_set) := by rfl

variable {f h X_set U_set} in
@[simp, grind =]
theorem isRegularSystemDynamics_iff :
    IsRegularSystemDynamics f h X_set U_set ↔
      IsRegularStateDynamics f X_set U_set ∧ IsRegularOutputMap h X_set := by rfl

variable {f h X_set U_set} in
/-- Assembling `IsRegularSystemDynamics` from state-dynamics regularity and `C¹` plus locally
Lipschitz regularity of the output map `h` on `X_set`. -/
theorem isRegularSystemDynamics_of_state_and_output (hf : IsRegularStateDynamics f X_set U_set)
    (hh_diff : ContDiffOn ℝ 1 h X_set) (hh_lip : LocallyLipschitzOn X_set h) :
    IsRegularSystemDynamics f h X_set U_set :=
  ⟨hf, hh_diff, hh_lip⟩

variable {f h X_set U_set} in
/-- Replacing the output model `h` by a regular learned output model `h_tilde` preserves
`IsRegularSystemDynamics`. -/
theorem IsRegularSystemDynamics.replace_output
    {h_tilde : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    (hsys : IsRegularSystemDynamics f h X_set U_set)
    (hh_tilde : IsRegularOutputMap h_tilde X_set) :
    IsRegularSystemDynamics f h_tilde X_set U_set :=
  ⟨(isRegularSystemDynamics_iff.mp hsys).1, hh_tilde⟩

end Regularity

/-- Canonical path-parameter interval `[-1, 0]`. -/
def pathParamInterval : Set ℝ := Icc (-1) 0

theorem pathParamInterval_def : pathParamInterval = Icc (-1) 0 := by rfl

@[simp, grind =]
theorem mem_pathParamInterval_iff {θ : ℝ} : θ ∈ pathParamInterval ↔ -1 ≤ θ ∧ θ ≤ 0 := by rfl

/-- Compactness of `pathParamInterval`. -/
theorem isCompact_pathParamInterval : IsCompact pathParamInterval := by
  rw [pathParamInterval_def]; exact isCompact_Icc

/-- Closedness of `pathParamInterval`. -/
theorem isClosed_pathParamInterval : IsClosed pathParamInterval := by
  rw [pathParamInterval_def]; exact isClosed_Icc

/-- Convexity of `pathParamInterval`. -/
theorem convex_pathParamInterval : Convex ℝ pathParamInterval := by
  rw [pathParamInterval_def]; exact convex_Icc (-1) 0

/-- Target terminal path parameter `0`. -/
def pathEndParam : ℝ := 0

theorem pathEndParam_def : pathEndParam = 0 := by rfl

@[simp, grind =]
theorem pathEndParam_eq : pathEndParam = 0 := by rfl

/-- The terminal path parameter `pathEndParam` belongs to `pathParamInterval`. -/
theorem pathEndParam_mem_pathParamInterval : pathEndParam ∈ pathParamInterval := by
  simp [mem_pathParamInterval_iff]

/-- Geometric reference path set `r_pf '' pathParamInterval` in output space. -/
def referencePathSet (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) : Set (EuclideanSpace ℝ (Fin ny)) :=
  r_pf '' pathParamInterval

theorem referencePathSet_def (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) :
    referencePathSet r_pf = r_pf '' pathParamInterval := by rfl

@[simp, grind =]
theorem mem_referencePathSet_iff {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)}
    {y : EuclideanSpace ℝ (Fin ny)} :
    y ∈ referencePathSet r_pf ↔ ∃ θ ∈ pathParamInterval, r_pf θ = y := by rfl

/-- Every parameter `θ ∈ pathParamInterval` maps into `referencePathSet r_pf`. -/
theorem r_pf_mem_referencePathSet (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) {θ : ℝ}
    (hθ : θ ∈ pathParamInterval) : r_pf θ ∈ referencePathSet r_pf := by
  rw [mem_referencePathSet_iff]; exact ⟨θ, hθ, rfl⟩

/-- Nonemptiness of `referencePathSet r_pf`. -/
theorem nonempty_referencePathSet (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) :
    (referencePathSet r_pf).Nonempty :=
  ⟨r_pf pathEndParam, r_pf_mem_referencePathSet r_pf pathEndParam_mem_pathParamInterval⟩

/-- Closed-loop specification for path-following force and motion control along `(x, u, θ)`:
output convergence `h (x t) - r_pf (θ t) → 0`, forward parameter evolution in `pathParamInterval`
with `0 ≤ deriv θ t` a.e. on `(0, ∞)` and `θ t → pathEndParam`, and hard state/input/output
constraint satisfaction on `[0, ∞)`. -/
def SatisfiesPathFollowingTask (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (U_set : Set (EuclideanSpace ℝ (Fin nu))) (Y_set : Set (EuclideanSpace ℝ (Fin ny)))
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (θ : ℝ → ℝ) : Prop :=
  Tendsto (fun t ↦ h (x t) - r_pf (θ t)) atTop (𝓝 0) ∧
    ((∀ t ≥ 0, θ t ∈ pathParamInterval) ∧ (∀ᵐ t, 0 < t → 0 ≤ deriv θ t) ∧
      Tendsto θ atTop (𝓝 pathEndParam)) ∧
    ∀ t ≥ 0, x t ∈ X_set ∧ u t ∈ U_set ∧ h (x t) ∈ Y_set

theorem satisfiesPathFollowingTask_def (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (U_set : Set (EuclideanSpace ℝ (Fin nu))) (Y_set : Set (EuclideanSpace ℝ (Fin ny)))
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (θ : ℝ → ℝ) :
    SatisfiesPathFollowingTask h r_pf X_set U_set Y_set x u θ =
      (Tendsto (fun t ↦ h (x t) - r_pf (θ t)) atTop (𝓝 0) ∧
        ((∀ t ≥ 0, θ t ∈ pathParamInterval) ∧ (∀ᵐ t, 0 < t → 0 ≤ deriv θ t) ∧
          Tendsto θ atTop (𝓝 pathEndParam)) ∧
        ∀ t ≥ 0, x t ∈ X_set ∧ u t ∈ U_set ∧ h (x t) ∈ Y_set) := by rfl

@[simp, grind =]
theorem satisfiesPathFollowingTask_iff
    {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    {U_set : Set (EuclideanSpace ℝ (Fin nu))} {Y_set : Set (EuclideanSpace ℝ (Fin ny))}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {u : ℝ → EuclideanSpace ℝ (Fin nu)} {θ : ℝ → ℝ} :
    SatisfiesPathFollowingTask h r_pf X_set U_set Y_set x u θ ↔
      Tendsto (fun t ↦ h (x t) - r_pf (θ t)) atTop (𝓝 0) ∧
        ((∀ t ≥ 0, θ t ∈ pathParamInterval) ∧ (∀ᵐ t, 0 < t → 0 ≤ deriv θ t) ∧
          Tendsto θ atTop (𝓝 pathEndParam)) ∧
        ∀ t ≥ 0, x t ∈ X_set ∧ u t ∈ U_set ∧ h (x t) ∈ Y_set := by rfl

/-- If `θ t ∈ pathParamInterval` eventually as `t → ∞` and `h (x t) - r_pf (θ t) → 0`, then the
metric distance `Metric.infDist (h (x t)) (referencePathSet r_pf)` converges to `0`. -/
theorem tendsto_infDist_referencePathSet_zero
    {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {x : ℝ → EuclideanSpace ℝ (Fin nx)} {θ : ℝ → ℝ}
    (hθ : ∀ᶠ t in atTop, θ t ∈ pathParamInterval)
    (herr : Tendsto (fun t ↦ h (x t) - r_pf (θ t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ Metric.infDist (h (x t)) (referencePathSet r_pf)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun t ↦ ‖h (x t) - r_pf (θ t)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using herr.norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
    (Filter.Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
  filter_upwards [hθ] with t ht
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (r_pf_mem_referencePathSet r_pf ht)

/-- Under `SatisfiesPathFollowingTask`, the output trajectory converges in metric distance to the
geometric path `referencePathSet r_pf`. -/
theorem SatisfiesPathFollowingTask.tendsto_infDist_referencePathSet
    {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    {U_set : Set (EuclideanSpace ℝ (Fin nu))} {Y_set : Set (EuclideanSpace ℝ (Fin ny))}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {u : ℝ → EuclideanSpace ℝ (Fin nu)} {θ : ℝ → ℝ}
    (htask : SatisfiesPathFollowingTask h r_pf X_set U_set Y_set x u θ) :
    Tendsto (fun t ↦ Metric.infDist (h (x t)) (referencePathSet r_pf)) atTop (𝓝 0) :=
  tendsto_infDist_referencePathSet_zero
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (satisfiesPathFollowingTask_iff.mp htask).2.1.1 t ht)
    (satisfiesPathFollowingTask_iff.mp htask).1

/-- Under `SatisfiesPathFollowingTask` and continuity of `r_pf` at `pathEndParam`, the system
output `h (x t)` converges to the terminal path point `r_pf pathEndParam`. -/
theorem SatisfiesPathFollowingTask.tendsto_output_end
    {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    {U_set : Set (EuclideanSpace ℝ (Fin nu))} {Y_set : Set (EuclideanSpace ℝ (Fin ny))}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {u : ℝ → EuclideanSpace ℝ (Fin nu)} {θ : ℝ → ℝ}
    (htask : SatisfiesPathFollowingTask h r_pf X_set U_set Y_set x u θ)
    (hr : ContinuousAt r_pf pathEndParam) :
    Tendsto (fun t ↦ h (x t)) atTop (𝓝 (r_pf pathEndParam)) := by
  rw [satisfiesPathFollowingTask_iff] at htask
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    htask.1.add (hr.tendsto.comp htask.2.1.2.2)

end PlantAndTask

/-! ### 2. Hybrid first-principles plus machine-learning output model and learning task -/

section HybridLearning

variable {nx ny nD : ℕ}

/-- Hybrid output map `x ↦ h_fp x + h_ml x` combining a first-principles output model `h_fp` with
a data-driven machine-learning component `h_ml`. -/
def hybridOutput (h_fp h_ml : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin ny) :=
  h_fp x + h_ml x

theorem hybridOutput_def (h_fp h_ml : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)) :
    hybridOutput h_fp h_ml = fun x ↦ h_fp x + h_ml x := by rfl

@[simp, grind =]
theorem hybridOutput_apply (h_fp h_ml : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (x : EuclideanSpace ℝ (Fin nx)) : hybridOutput h_fp h_ml x = h_fp x + h_ml x := by rfl

/-- Coordinatewise evaluation of `hybridOutput`. -/
theorem hybridOutput_coord (h_fp h_ml : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (x : EuclideanSpace ℝ (Fin nx)) (j : Fin ny) :
    hybridOutput h_fp h_ml x j = h_fp x j + h_ml x j := by rfl

/-- `IsRegularOutputMap` is closed under forming `hybridOutput h_fp h_ml` on any state set
`X_set`. -/
theorem IsRegularOutputMap.hybridOutput
    {h_fp h_ml : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    (hfp : IsRegularOutputMap h_fp X_set) (hml : IsRegularOutputMap h_ml X_set) :
    IsRegularOutputMap (Papers.arxiv_2303_04569.hybridOutput h_fp h_ml) X_set := by
  rw [isRegularOutputMap_iff] at hfp hml ⊢
  rw [hybridOutput_def]
  refine ⟨hfp.1.add hml.1, fun x hx ↦ ?_⟩
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hfp.2 hx
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hml.2 hx
  refine ⟨K₁ + K₂, t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  push_cast
  calc
    dist (h_fp a + h_ml a) (h_fp b + h_ml b) ≤ dist (h_fp a) (h_fp b) + dist (h_ml a) (h_ml b) :=
      dist_add_add_le _ _ _ _
    _ ≤ K₁ * dist a b + K₂ * dist a b :=
      add_le_add (hL₁.dist_le_mul a ha.1 b hb.1) (hL₂.dist_le_mul a ha.2 b hb.2)
    _ = (K₁ + K₂) * dist a b := (add_mul _ _ _).symm

/-- Output/force model learning specification on dataset `(xs, y_hat)` and evaluation region `S`:
the hybrid model fits each measured datum within `ε_fit` and admits pointwise approximation error
bound `b_err x` against the true output map `h` on `S`. -/
def SatisfiesOutputLearningTask
    (h h_fp h_ml : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (y_hat : Fin nD → EuclideanSpace ℝ (Fin ny))
    (S : Set (EuclideanSpace ℝ (Fin nx))) (ε_fit : ℝ)
    (b_err : EuclideanSpace ℝ (Fin nx) → ℝ) : Prop :=
  (∀ i : Fin nD, ‖hybridOutput h_fp h_ml (xs i) - y_hat i‖ ≤ ε_fit) ∧
    ∀ x ∈ S, ‖hybridOutput h_fp h_ml x - h x‖ ≤ b_err x

theorem satisfiesOutputLearningTask_def
    (h h_fp h_ml : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (y_hat : Fin nD → EuclideanSpace ℝ (Fin ny))
    (S : Set (EuclideanSpace ℝ (Fin nx))) (ε_fit : ℝ)
    (b_err : EuclideanSpace ℝ (Fin nx) → ℝ) :
    SatisfiesOutputLearningTask h h_fp h_ml xs y_hat S ε_fit b_err =
      ((∀ i : Fin nD, ‖hybridOutput h_fp h_ml (xs i) - y_hat i‖ ≤ ε_fit) ∧
        ∀ x ∈ S, ‖hybridOutput h_fp h_ml x - h x‖ ≤ b_err x) := by rfl

@[simp, grind =]
theorem satisfiesOutputLearningTask_iff
    {h h_fp h_ml : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {xs : Fin nD → EuclideanSpace ℝ (Fin nx)} {y_hat : Fin nD → EuclideanSpace ℝ (Fin ny)}
    {S : Set (EuclideanSpace ℝ (Fin nx))} {ε_fit : ℝ} {b_err : EuclideanSpace ℝ (Fin nx) → ℝ} :
    SatisfiesOutputLearningTask h h_fp h_ml xs y_hat S ε_fit b_err ↔
      (∀ i : Fin nD, ‖hybridOutput h_fp h_ml (xs i) - y_hat i‖ ≤ ε_fit) ∧
        ∀ x ∈ S, ‖hybridOutput h_fp h_ml x - h x‖ ≤ b_err x := by rfl

end HybridLearning

/-! ### 3. Path-following sampled-data optimal control problem and augmented Bolza bridges -/

section AugmentedCarriers

variable {nx nu ny nz : ℕ}

/-- Instantaneous path-following output error `r_pf (l z) - h x` between the virtual path
reference `r_pf (l z)` and plant output `h x`. -/
def pathFollowingError (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (x : EuclideanSpace ℝ (Fin nx)) (z : EuclideanSpace ℝ (Fin nz)) :
    EuclideanSpace ℝ (Fin ny) :=
  r_pf (l z) - h x

theorem pathFollowingError_def (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ)
    (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)) :
    pathFollowingError r_pf l h = fun x z ↦ r_pf (l z) - h x := by rfl

@[simp, grind =]
theorem pathFollowingError_apply (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (x : EuclideanSpace ℝ (Fin nx)) (z : EuclideanSpace ℝ (Fin nz)) :
    pathFollowingError r_pf l h x z = r_pf (l z) - h x := by rfl

/-- Convergence of `pathFollowingError r_pf l h (x t) (z t)` to `0` is equivalent to convergence
of `h (x t) - r_pf (l (z t))` to `0`. -/
theorem tendsto_pathFollowingError_zero_iff
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {l : EuclideanSpace ℝ (Fin nz) → ℝ}
    {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {z : ℝ → EuclideanSpace ℝ (Fin nz)} :
    Tendsto (fun t ↦ pathFollowingError r_pf l h (x t) (z t)) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ h (x t) - r_pf (l (z t))) atTop (𝓝 0) :=
  ⟨fun ht ↦ by simpa only [pathFollowingError_apply, neg_sub, neg_zero] using ht.neg,
    fun ht ↦ by simpa only [pathFollowingError_apply, neg_sub, neg_zero] using ht.neg⟩

/-- Augmented `ℓ²`-product trajectory `τ ↦ WithLp.toLp 2 (x τ, z τ)` pairing plant state `x` and
virtual reference state `z`. -/
def augmentedTraj (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz)) (τ : ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) :=
  WithLp.toLp 2 (x τ, z τ)

theorem augmentedTraj_def (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) :
    augmentedTraj x z = fun τ ↦ WithLp.toLp 2 (x τ, z τ) := by rfl

@[simp, grind =]
theorem augmentedTraj_apply (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (τ : ℝ) :
    augmentedTraj x z τ = WithLp.toLp 2 (x τ, z τ) := by rfl

/-- Augmented control signal `τ ↦ (u τ, v τ)` pairing plant input `u` and virtual input `v`. -/
def augmentedInput (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) (τ : ℝ) :
    EuclideanSpace ℝ (Fin nu) × ℝ :=
  (u τ, v τ)

theorem augmentedInput_def (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) :
    augmentedInput u v = fun τ ↦ (u τ, v τ) := by rfl

@[simp, grind =]
theorem augmentedInput_apply (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) (τ : ℝ) :
    augmentedInput u v τ = (u τ, v τ) := by rfl

/-- Augmented plant-plus-virtual vector field `(xz, uv) ↦ (f xz.1 uv.1, g xz.2 uv.2)` on the
`ℓ²`-product state space `WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))`. -/
def augmentedDynamics
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz))
    (xz : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))
    (uv : EuclideanSpace ℝ (Fin nu) × ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) :=
  WithLp.toLp 2 (f xz.ofLp.1 uv.1, g xz.ofLp.2 uv.2)

theorem augmentedDynamics_def
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz)) :
    augmentedDynamics f g = fun xz uv ↦ WithLp.toLp 2 (f xz.ofLp.1 uv.1, g xz.ofLp.2 uv.2) :=
  by rfl

@[simp, grind =]
theorem augmentedDynamics_apply
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz))
    (xz : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))
    (uv : EuclideanSpace ℝ (Fin nu) × ℝ) :
    augmentedDynamics f g xz uv = WithLp.toLp 2 (f xz.ofLp.1 uv.1, g xz.ofLp.2 uv.2) := by rfl

/-- Stage cost induced on the augmented state-control space by `L_pf`, `r_pf`, `l`, and `h`. -/
def augmentedStageCost (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (xz : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))
    (uv : EuclideanSpace ℝ (Fin nu) × ℝ) : ℝ :=
  L_pf (pathFollowingError r_pf l h xz.ofLp.1 xz.ofLp.2) (l xz.ofLp.2) uv.1 uv.2

theorem augmentedStageCost_def (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ) :
    augmentedStageCost r_pf l h L_pf =
      fun xz uv ↦ L_pf (pathFollowingError r_pf l h xz.ofLp.1 xz.ofLp.2) (l xz.ofLp.2) uv.1 uv.2 :=
  by rfl

@[simp, grind =]
theorem augmentedStageCost_apply (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (xz : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))
    (uv : EuclideanSpace ℝ (Fin nu) × ℝ) :
    augmentedStageCost r_pf l h L_pf xz uv =
      L_pf (pathFollowingError r_pf l h xz.ofLp.1 xz.ofLp.2) (l xz.ofLp.2) uv.1 uv.2 := by rfl

/-- Terminal penalty induced on the augmented `ℓ²`-product state space by `E_pf`. -/
def augmentedTerminalCost (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ)
    (xz : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))) : ℝ :=
  E_pf xz.ofLp.1 xz.ofLp.2

theorem augmentedTerminalCost_def
    (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ) :
    augmentedTerminalCost E_pf = fun xz ↦ E_pf xz.ofLp.1 xz.ofLp.2 := by rfl

@[simp, grind =]
theorem augmentedTerminalCost_apply
    (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ)
    (xz : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))) :
    augmentedTerminalCost E_pf xz = E_pf xz.ofLp.1 xz.ofLp.2 := by rfl

/-- Joint state, output, virtual-state, and path-parameter constraint set on the augmented
`ℓ²`-product state space. -/
def augmentedConstraintSet (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (Y_set : Set (EuclideanSpace ℝ (Fin ny))) (Z_set : Set (EuclideanSpace ℝ (Fin nz)))
    (Θ_set : Set ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))) :=
  {xz | xz.ofLp.1 ∈ X_set ∧ h xz.ofLp.1 ∈ Y_set ∧ xz.ofLp.2 ∈ Z_set ∧ l xz.ofLp.2 ∈ Θ_set}

theorem augmentedConstraintSet_def (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (Y_set : Set (EuclideanSpace ℝ (Fin ny))) (Z_set : Set (EuclideanSpace ℝ (Fin nz)))
    (Θ_set : Set ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) :
    augmentedConstraintSet X_set Y_set Z_set Θ_set h l =
      {xz | xz.ofLp.1 ∈ X_set ∧ h xz.ofLp.1 ∈ Y_set ∧ xz.ofLp.2 ∈ Z_set ∧ l xz.ofLp.2 ∈ Θ_set} :=
  by rfl

@[simp, grind =]
theorem mem_augmentedConstraintSet_iff {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    {Y_set : Set (EuclideanSpace ℝ (Fin ny))} {Z_set : Set (EuclideanSpace ℝ (Fin nz))}
    {Θ_set : Set ℝ} {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {l : EuclideanSpace ℝ (Fin nz) → ℝ}
    {xz : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))} :
    xz ∈ augmentedConstraintSet X_set Y_set Z_set Θ_set h l ↔
      xz.ofLp.1 ∈ X_set ∧ h xz.ofLp.1 ∈ Y_set ∧ xz.ofLp.2 ∈ Z_set ∧ l xz.ofLp.2 ∈ Θ_set := by rfl

private def augFstL (nx nz : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) →L[ℝ]
      EuclideanSpace ℝ (Fin nx) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).toContinuousLinearMap

private def augSndL (nx nz : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) →L[ℝ]
      EuclideanSpace ℝ (Fin nz) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).toContinuousLinearMap

private def augInlL (nx nz : ℕ) :
    EuclideanSpace ℝ (Fin nx) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz)))

private def augInrL (nx nz : ℕ) :
    EuclideanSpace ℝ (Fin nz) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz)))

/-- Closedness of `augmentedConstraintSet` when `X_set`, `Y_set`, `Z_set`, `Θ_set` are closed and
`h` and `l` are continuous on `X_set` and `Z_set`. -/
theorem isClosed_augmentedConstraintSet {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    {Y_set : Set (EuclideanSpace ℝ (Fin ny))} {Z_set : Set (EuclideanSpace ℝ (Fin nz))}
    {Θ_set : Set ℝ} {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {l : EuclideanSpace ℝ (Fin nz) → ℝ} (hX : IsClosed X_set) (hY : IsClosed Y_set)
    (hZ : IsClosed Z_set) (hΘ : IsClosed Θ_set) (hh : ContinuousOn h X_set)
    (hl : ContinuousOn l Z_set) :
    IsClosed (augmentedConstraintSet X_set Y_set Z_set Θ_set h l) := by
  have h1 : IsClosed ((augFstL nx nz) ⁻¹' (X_set ∩ h ⁻¹' Y_set)) :=
    (hh.preimage_isClosed_of_isClosed hX hY).preimage (augFstL nx nz).continuous
  have h2 : IsClosed ((augSndL nx nz) ⁻¹' (Z_set ∩ l ⁻¹' Θ_set)) :=
    (hl.preimage_isClosed_of_isClosed hZ hΘ).preimage (augSndL nx nz).continuous
  convert h1.inter h2 using 1
  ext xz; simp [augFstL, augSndL, and_assoc]

/-- Finite-horizon path-following cost functional combining the integral of `L_pf` over `[0, T]`
with the terminal penalty `E_pf (x T) (z T)`. -/
noncomputable def pathFollowingCost (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..T, L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ)) +
    E_pf (x T) (z T)

theorem pathFollowingCost_def (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ) (T : ℝ) :
    pathFollowingCost r_pf l h L_pf E_pf T = fun x z u v ↦
      (∫ τ in (0 : ℝ)..T, L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ)) +
        E_pf (x T) (z T) := by rfl

@[simp, grind =]
theorem pathFollowingCost_apply (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) :
    pathFollowingCost r_pf l h L_pf E_pf T x z u v =
      (∫ τ in (0 : ℝ)..T, L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ)) +
        E_pf (x T) (z T) := by rfl

/-- Exact equality between `pathFollowingCost` and `Dynamics.bolzaCost` on the augmented
`ℓ²`-product state-control trajectories. -/
theorem pathFollowingCost_eq_bolzaCost (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ) (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) :
    pathFollowingCost r_pf l h L_pf E_pf T x z u v =
      Dynamics.bolzaCost (fun _ ↦ augmentedStageCost r_pf l h L_pf)
        (augmentedTerminalCost E_pf) 0 T (augmentedTraj x z) (augmentedInput u v) := by
  simp [Dynamics.bolzaCost_apply]

private lemma dist_toLp_prod_le_add {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] (a₁ b₁ : E₁) (a₂ b₂ : E₂) :
    dist (WithLp.toLp 2 (a₁, a₂)) (WithLp.toLp 2 (b₁, b₂)) ≤ dist a₁ b₁ + dist a₂ b₂ := by
  rw [WithLp.prod_dist_eq_of_L2]
  change √(dist a₁ b₁ ^ 2 + dist a₂ b₂ ^ 2) ≤ dist a₁ b₁ + dist a₂ b₂
  rw [← Real.sqrt_sq (add_nonneg dist_nonneg dist_nonneg)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [dist_nonneg (x := a₁) (y := b₁), dist_nonneg (x := a₂) (y := b₂)]

private lemma absolutelyContinuousOnInterval_augmentedTraj_iff
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {z : ℝ → EuclideanSpace ℝ (Fin nz)} {a b : ℝ} :
    AbsolutelyContinuousOnInterval (augmentedTraj x z) a b ↔
      AbsolutelyContinuousOnInterval x a b ∧ AbsolutelyContinuousOnInterval z a b := by
  simp only [absolutelyContinuousOnInterval_iff]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, fun ⟨hx, hz⟩ ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hE⟩ := h ε hε
    exact ⟨δ, hδ, fun E hEd hsum ↦ lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ by
      simpa [augmentedTraj_apply] using
        WithLp.dist_fst_le (augmentedTraj x z (E.2 i).1) (augmentedTraj x z (E.2 i).2))
      (hE E hEd hsum)⟩
  · obtain ⟨δ, hδ, hE⟩ := h ε hε
    exact ⟨δ, hδ, fun E hEd hsum ↦ lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ by
      simpa [augmentedTraj_apply] using
        WithLp.dist_snd_le (augmentedTraj x z (E.2 i).1) (augmentedTraj x z (E.2 i).2))
      (hE E hEd hsum)⟩
  · obtain ⟨δ₁, hδ₁, hE₁⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hE₂⟩ := hz (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hEd hsum ↦ ?_⟩
    have hle : ∑ i ∈ Finset.range E.1,
        dist (augmentedTraj x z (E.2 i).1) (augmentedTraj x z (E.2 i).2) ≤
        (∑ i ∈ Finset.range E.1, dist (x (E.2 i).1) (x (E.2 i).2)) +
          ∑ i ∈ Finset.range E.1, dist (z (E.2 i).1) (z (E.2 i).2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ dist_toLp_prod_le_add _ _ _ _
    linarith [hE₁ E hEd (hsum.trans_le (min_le_left _ _)),
      hE₂ E hEd (hsum.trans_le (min_le_right _ _))]

private lemma clm_intervalIntegrable_comp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂)
    {φ : ℝ → E₁} {a b : ℝ} (hφ : IntervalIntegrable φ volume a b) :
    IntervalIntegrable (fun τ ↦ L (φ τ)) volume a b :=
  ⟨L.integrable_comp hφ.1, L.integrable_comp hφ.2⟩

/-- Componentwise decomposition of `Dynamics.IsACTrajectoryOn` for `augmentedDynamics f g` along
paired state-control signals `(augmentedTraj x z, augmentedInput u v)`. -/
theorem isACTrajectoryOn_augmentedDynamics_iff
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz))
    (a b : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx)) (z₀ : EuclideanSpace ℝ (Fin nz))
    (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) :
    Dynamics.IsACTrajectoryOn (augmentedDynamics f g) a b (WithLp.toLp 2 (x₀, z₀))
      (augmentedTraj x z) (augmentedInput u v) ↔
      Dynamics.IsACTrajectoryOn f a b x₀ x u ∧ Dynamics.IsACTrajectoryOn g a b z₀ z v := by
  simp only [Dynamics.isACTrajectoryOn_iff, absolutelyContinuousOnInterval_augmentedTraj_iff]
  have hinit : augmentedTraj x z a = WithLp.toLp 2 (x₀, z₀) ↔ x a = x₀ ∧ z a = z₀ := by
    simp [augmentedTraj_apply, Prod.mk.injEq]
  have hint : IntervalIntegrable
      (fun τ ↦ augmentedDynamics f g (augmentedTraj x z τ) (augmentedInput u v τ)) volume a b ↔
      IntervalIntegrable (fun τ ↦ f (x τ) (u τ)) volume a b ∧
        IntervalIntegrable (fun τ ↦ g (z τ) (v τ)) volume a b := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
    · simpa [augFstL] using clm_intervalIntegrable_comp (augFstL nx nz) h
    · simpa [augSndL] using clm_intervalIntegrable_comp (augSndL nx nz) h
    · refine ((clm_intervalIntegrable_comp (augInlL nx nz) hf).add
        (clm_intervalIntegrable_comp (augInrL nx nz) hg)).congr fun τ _ ↦ ?_
      apply WithLp.ofLp_injective; ext <;> simp [augInlL, augInrL]
  have hder : (∀ᵐ τ, τ ∈ uIoc a b →
        HasDerivAt (augmentedTraj x z)
          (augmentedDynamics f g (augmentedTraj x z τ) (augmentedInput u v τ)) τ) ↔
      (∀ᵐ τ, τ ∈ uIoc a b → HasDerivAt x (f (x τ) (u τ)) τ) ∧
        (∀ᵐ τ, τ ∈ uIoc a b → HasDerivAt z (g (z τ) (v τ)) τ) := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hz⟩ ↦ ?_⟩
    · filter_upwards [h] with τ hd hmem
      simpa [augFstL, Function.comp_def] using
        (augFstL nx nz).hasFDerivAt.comp_hasDerivAt τ (hd hmem)
    · filter_upwards [h] with τ hd hmem
      simpa [augSndL, Function.comp_def] using
        (augSndL nx nz).hasFDerivAt.comp_hasDerivAt τ (hd hmem)
    · filter_upwards [hx, hz] with τ hdx hdz hmem
      have hsum := ((augInlL nx nz).hasFDerivAt.comp_hasDerivAt τ (hdx hmem)).add
        ((augInrL nx nz).hasFDerivAt.comp_hasDerivAt τ (hdz hmem))
      have hfn : ((augInlL nx nz ∘ x) + (augInrL nx nz ∘ z)) = augmentedTraj x z := by
        funext t; apply WithLp.ofLp_injective; ext <;> simp [augInlL, augInrL]
      have hval : augInlL nx nz (f (x τ) (u τ)) + augInrL nx nz (g (z τ) (v τ)) =
          augmentedDynamics f g (augmentedTraj x z τ) (augmentedInput u v τ) := by
        apply WithLp.ofLp_injective; ext <;> simp [augInlL, augInrL]
      rwa [hfn, hval] at hsum
  rw [hinit, hint, hder]; tauto

/-- Splicing augmented open-loop state segments via `Dynamics.sampledDataState` commutes with
`augmentedTraj`. -/
theorem sampledDataState_augmentedTraj (Ts : ℝ)
    (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)) (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)) :
    Dynamics.sampledDataState Ts (fun k ↦ augmentedTraj (x_seq k) (z_seq k)) =
      augmentedTraj (Dynamics.sampledDataState Ts x_seq) (Dynamics.sampledDataState Ts z_seq) := by
  funext t; simp [Dynamics.sampledDataState_apply]

/-- Splicing augmented open-loop control segments via `Dynamics.sampledDataControl` commutes with
`augmentedInput`. -/
theorem sampledDataControl_augmentedInput (Ts : ℝ)
    (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)) (v_seq : ℕ → ℝ → ℝ) :
    Dynamics.sampledDataControl Ts (fun k ↦ augmentedInput (u_seq k) (v_seq k)) =
      augmentedInput (Dynamics.sampledDataControl Ts u_seq)
        (Dynamics.sampledDataControl Ts v_seq) := by
  funext t; simp [Dynamics.sampledDataControl_apply]

end AugmentedCarriers

section FeasibleOCP

variable {nx nu ny nz : ℕ}
  (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
  (g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz))
  (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
  (l : EuclideanSpace ℝ (Fin nz) → ℝ) (X_set : Set (EuclideanSpace ℝ (Fin nx)))
  (U_set : Set (EuclideanSpace ℝ (Fin nu))) (Y_set : Set (EuclideanSpace ℝ (Fin ny)))
  (Z_set : Set (EuclideanSpace ℝ (Fin nz))) (V_set Θ_set : Set ℝ)
  (F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))) (T : ℝ)
  (x₀ : EuclideanSpace ℝ (Fin nx)) (z₀ : EuclideanSpace ℝ (Fin nz))
  (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz))
  (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ)

/-- Open-loop admissibility / feasibility for the path-following optimal control problem on
`[0, T]` from `(x₀, z₀)`, enforcing plant and virtual dynamics, state/input/output constraints,
virtual-state/input/path-parameter constraints, and terminal region membership in `F_pf`. -/
def IsFeasiblePathFollowingOCP : Prop :=
  Dynamics.IsACTrajectoryOn f 0 T x₀ x u ∧ Dynamics.IsACTrajectoryOn g 0 T z₀ z v ∧
    (∀ τ ∈ Icc 0 T, x τ ∈ X_set ∧ u τ ∈ U_set ∧ h (x τ) ∈ Y_set) ∧
    (∀ τ ∈ Icc 0 T, z τ ∈ Z_set ∧ v τ ∈ V_set ∧ l (z τ) ∈ Θ_set) ∧
    WithLp.toLp 2 (x T, z T) ∈ F_pf

theorem isFeasiblePathFollowingOCP_def :
    IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T x₀ z₀ x z u v =
      (Dynamics.IsACTrajectoryOn f 0 T x₀ x u ∧ Dynamics.IsACTrajectoryOn g 0 T z₀ z v ∧
        (∀ τ ∈ Icc 0 T, x τ ∈ X_set ∧ u τ ∈ U_set ∧ h (x τ) ∈ Y_set) ∧
        (∀ τ ∈ Icc 0 T, z τ ∈ Z_set ∧ v τ ∈ V_set ∧ l (z τ) ∈ Θ_set) ∧
        WithLp.toLp 2 (x T, z T) ∈ F_pf) := by rfl

/-- Exact equivalence between `IsFeasiblePathFollowingOCP` and `Dynamics.IsFeasibleOCP` on the
augmented `ℓ²`-product state-control system. -/
theorem isFeasiblePathFollowingOCP_iff_augmented :
    IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T x₀ z₀ x z u v ↔
      Dynamics.IsFeasibleOCP (augmentedDynamics f g)
        (augmentedConstraintSet X_set Y_set Z_set Θ_set h l) (U_set ×ˢ V_set) F_pf T
        (WithLp.toLp 2 (x₀, z₀)) (augmentedTraj x z) (augmentedInput u v) := by
  rw [isFeasiblePathFollowingOCP_def]
  simp only [Dynamics.isFeasibleOCP_iff, isACTrajectoryOn_augmentedDynamics_iff,
    mem_augmentedConstraintSet_iff, augmentedTraj_apply, augmentedInput_apply, mem_prod]
  exact ⟨fun ⟨hx, hz, hcX, hcZ, hF⟩ ↦ ⟨⟨hx, hz⟩, fun τ hτ ↦
    ⟨⟨(hcX τ hτ).1, (hcX τ hτ).2.2, (hcZ τ hτ).1, (hcZ τ hτ).2.2⟩,
      ⟨(hcX τ hτ).2.1, (hcZ τ hτ).2.1⟩⟩, hF⟩,
    fun ⟨⟨hx, hz⟩, hc, hF⟩ ↦ ⟨hx, hz,
      fun τ hτ ↦ ⟨(hc τ hτ).1.1, (hc τ hτ).2.1, (hc τ hτ).1.2.1⟩,
      fun τ hτ ↦ ⟨(hc τ hτ).1.2.2.1, (hc τ hτ).2.2, (hc τ hτ).1.2.2.2⟩, hF⟩⟩

variable {f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T x₀ z₀ x z u v} in
@[simp, grind =]
theorem isFeasiblePathFollowingOCP_iff :
    IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T x₀ z₀ x z u v ↔
      Dynamics.IsACTrajectoryOn f 0 T x₀ x u ∧ Dynamics.IsACTrajectoryOn g 0 T z₀ z v ∧
        (∀ τ ∈ Icc 0 T, x τ ∈ X_set ∧ u τ ∈ U_set ∧ h (x τ) ∈ Y_set) ∧
        (∀ τ ∈ Icc 0 T, z τ ∈ Z_set ∧ v τ ∈ V_set ∧ l (z τ) ∈ Θ_set) ∧
        WithLp.toLp 2 (x T, z T) ∈ F_pf := by rfl

end FeasibleOCP

section OptimalAndLoop

variable {nx nu ny nz : ℕ}
  (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
  (g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz))
  (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) (l : EuclideanSpace ℝ (Fin nz) → ℝ)
  (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
  (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
  (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ)
  (X_set : Set (EuclideanSpace ℝ (Fin nx))) (U_set : Set (EuclideanSpace ℝ (Fin nu)))
  (Y_set : Set (EuclideanSpace ℝ (Fin ny))) (Z_set : Set (EuclideanSpace ℝ (Fin nz)))
  (V_set Θ_set : Set ℝ)
  (F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))))

/-- Open-loop optimality for the path-following optimal control problem on `[0, T]` minimizing
`pathFollowingCost r_pf l h L_pf E_pf T` over all feasible stage-integrable trajectories. -/
def IsOptimalPathFollowingOCP (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) : Prop :=
  IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T x₀ z₀ x z u v ∧
    IntervalIntegrable
      (fun τ ↦ L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ)) volume 0 T ∧
    ∀ x' z' u' v',
      IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
        x₀ z₀ x' z' u' v' →
      IntervalIntegrable
        (fun τ ↦ L_pf (pathFollowingError r_pf l h (x' τ) (z' τ)) (l (z' τ)) (u' τ) (v' τ))
        volume 0 T →
      pathFollowingCost r_pf l h L_pf E_pf T x z u v ≤
        pathFollowingCost r_pf l h L_pf E_pf T x' z' u' v'

theorem isOptimalPathFollowingOCP_def (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) :
    IsOptimalPathFollowingOCP f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf T
      x₀ z₀ x z u v =
      (IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
          x₀ z₀ x z u v ∧
        IntervalIntegrable
          (fun τ ↦ L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ))
          volume 0 T ∧
        ∀ x' z' u' v',
          IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
            x₀ z₀ x' z' u' v' →
          IntervalIntegrable
            (fun τ ↦ L_pf (pathFollowingError r_pf l h (x' τ) (z' τ)) (l (z' τ)) (u' τ) (v' τ))
            volume 0 T →
          pathFollowingCost r_pf l h L_pf E_pf T x z u v ≤
            pathFollowingCost r_pf l h L_pf E_pf T x' z' u' v') := by rfl

variable {f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf} in
@[simp, grind =]
theorem isOptimalPathFollowingOCP_iff {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin nx)}
    {z₀ : EuclideanSpace ℝ (Fin nz)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {z : ℝ → EuclideanSpace ℝ (Fin nz)} {u : ℝ → EuclideanSpace ℝ (Fin nu)} {v : ℝ → ℝ} :
    IsOptimalPathFollowingOCP f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf T
      x₀ z₀ x z u v ↔
      IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
          x₀ z₀ x z u v ∧
        IntervalIntegrable
          (fun τ ↦ L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ))
          volume 0 T ∧
        ∀ x' z' u' v',
          IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
            x₀ z₀ x' z' u' v' →
          IntervalIntegrable
            (fun τ ↦ L_pf (pathFollowingError r_pf l h (x' τ) (z' τ)) (l (z' τ)) (u' τ) (v' τ))
            volume 0 T →
          pathFollowingCost r_pf l h L_pf E_pf T x z u v ≤
            pathFollowingCost r_pf l h L_pf E_pf T x' z' u' v' := by rfl

/-- Exact equivalence between `IsOptimalPathFollowingOCP` and `Dynamics.IsOptimalOCP` on the
augmented `ℓ²`-product state-control system. -/
theorem isOptimalPathFollowingOCP_iff_augmented (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) :
    IsOptimalPathFollowingOCP f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf T
      x₀ z₀ x z u v ↔
      Dynamics.IsOptimalOCP (augmentedDynamics f g) (augmentedStageCost r_pf l h L_pf)
        (augmentedTerminalCost E_pf) (augmentedConstraintSet X_set Y_set Z_set Θ_set h l)
        (U_set ×ˢ V_set) F_pf T (WithLp.toLp 2 (x₀, z₀))
        (augmentedTraj x z) (augmentedInput u v) := by
  simp only [isOptimalPathFollowingOCP_iff, Dynamics.isOptimalOCP_iff,
    isFeasiblePathFollowingOCP_iff_augmented]
  refine ⟨fun ⟨hfeas, hint, hopt⟩ ↦ ⟨hfeas, hint, fun xz' uv' hfeas' hint' ↦ ?_⟩,
    fun ⟨hfeas, hint, hopt⟩ ↦ ⟨hfeas, hint, fun x' z' u' v' hfeas' hint' ↦ ?_⟩⟩
  · have hxz : augmentedTraj (fun τ ↦ (xz' τ).ofLp.1) (fun τ ↦ (xz' τ).ofLp.2) = xz' := by
      funext τ; rw [augmentedTraj_apply]
    have huv : augmentedInput (fun τ ↦ (uv' τ).1) (fun τ ↦ (uv' τ).2) = uv' := by
      funext τ; rw [augmentedInput_apply]
    rw [← hxz, ← huv, ← pathFollowingCost_eq_bolzaCost, ← pathFollowingCost_eq_bolzaCost]
    exact hopt _ _ _ _ (by rwa [hxz, huv]) hint'
  · rw [pathFollowingCost_eq_bolzaCost, pathFollowingCost_eq_bolzaCost]
    exact hopt (augmentedTraj x' z') (augmentedInput u' v') hfeas' hint'

/-- Dissipative sampled-data receding-horizon sequence of open-loop path-following trajectories
`(x_seq k, z_seq k, u_seq k, v_seq k)` with sampling period `Ts` and prediction horizon `T`. -/
def IsPathFollowingMPCLoop (Ts T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx))
    (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu))
    (v_seq : ℕ → ℝ → ℝ) : Prop :=
  x_seq 0 0 = x₀ ∧ z_seq 0 0 = z₀ ∧ ∀ k : ℕ,
    IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
      (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k) ∧
      IntervalIntegrable
        (fun τ ↦ L_pf (pathFollowingError r_pf l h (x_seq k τ) (z_seq k τ))
          (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)) volume 0 T ∧
      x_seq (k + 1) 0 = x_seq k Ts ∧ z_seq (k + 1) 0 = z_seq k Ts ∧
      pathFollowingCost r_pf l h L_pf E_pf T (x_seq (k + 1)) (z_seq (k + 1))
        (u_seq (k + 1)) (v_seq (k + 1)) ≤
        pathFollowingCost r_pf l h L_pf E_pf T (x_seq k) (z_seq k) (u_seq k) (v_seq k) -
          ∫ τ in (0 : ℝ)..Ts,
            L_pf (pathFollowingError r_pf l h (x_seq k τ) (z_seq k τ))
              (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)

theorem isPathFollowingMPCLoop_def (Ts T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx))
    (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu))
    (v_seq : ℕ → ℝ → ℝ) :
    IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf
      Ts T x₀ z₀ x_seq z_seq u_seq v_seq =
      (x_seq 0 0 = x₀ ∧ z_seq 0 0 = z₀ ∧ ∀ k : ℕ,
        IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
          (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k) ∧
          IntervalIntegrable
            (fun τ ↦ L_pf (pathFollowingError r_pf l h (x_seq k τ) (z_seq k τ))
              (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)) volume 0 T ∧
          x_seq (k + 1) 0 = x_seq k Ts ∧ z_seq (k + 1) 0 = z_seq k Ts ∧
          pathFollowingCost r_pf l h L_pf E_pf T (x_seq (k + 1)) (z_seq (k + 1))
            (u_seq (k + 1)) (v_seq (k + 1)) ≤
            pathFollowingCost r_pf l h L_pf E_pf T (x_seq k) (z_seq k) (u_seq k) (v_seq k) -
              ∫ τ in (0 : ℝ)..Ts,
                L_pf (pathFollowingError r_pf l h (x_seq k τ) (z_seq k τ))
                  (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)) := by rfl

variable {f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf} in
@[simp, grind =]
theorem isPathFollowingMPCLoop_iff {Ts T : ℝ} {x₀ : EuclideanSpace ℝ (Fin nx)}
    {z₀ : EuclideanSpace ℝ (Fin nz)} {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)}
    {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)} {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)}
    {v_seq : ℕ → ℝ → ℝ} :
    IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf
      Ts T x₀ z₀ x_seq z_seq u_seq v_seq ↔
      x_seq 0 0 = x₀ ∧ z_seq 0 0 = z₀ ∧ ∀ k : ℕ,
        IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
          (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k) ∧
          IntervalIntegrable
            (fun τ ↦ L_pf (pathFollowingError r_pf l h (x_seq k τ) (z_seq k τ))
              (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)) volume 0 T ∧
          x_seq (k + 1) 0 = x_seq k Ts ∧ z_seq (k + 1) 0 = z_seq k Ts ∧
          pathFollowingCost r_pf l h L_pf E_pf T (x_seq (k + 1)) (z_seq (k + 1))
            (u_seq (k + 1)) (v_seq (k + 1)) ≤
            pathFollowingCost r_pf l h L_pf E_pf T (x_seq k) (z_seq k) (u_seq k) (v_seq k) -
              ∫ τ in (0 : ℝ)..Ts,
                L_pf (pathFollowingError r_pf l h (x_seq k τ) (z_seq k τ))
                  (l (z_seq k τ)) (u_seq k τ) (v_seq k τ) := by rfl

/-- Exact equivalence between `IsPathFollowingMPCLoop` and `Dynamics.IsSampledDataMPCSequence`
on the augmented `ℓ²`-product state-control system. -/
theorem isPathFollowingMPCLoop_iff_augmented (Ts T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx))
    (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu))
    (v_seq : ℕ → ℝ → ℝ) :
    IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf
      Ts T x₀ z₀ x_seq z_seq u_seq v_seq ↔
      Dynamics.IsSampledDataMPCSequence (augmentedDynamics f g)
        (augmentedStageCost r_pf l h L_pf) (augmentedTerminalCost E_pf)
        (augmentedConstraintSet X_set Y_set Z_set Θ_set h l) (U_set ×ˢ V_set) F_pf
        Ts T (WithLp.toLp 2 (x₀, z₀))
        (fun k ↦ augmentedTraj (x_seq k) (z_seq k))
        (fun k ↦ augmentedInput (u_seq k) (v_seq k)) := by
  simp only [isPathFollowingMPCLoop_iff, Dynamics.isSampledDataMPCSequence_iff,
    isFeasiblePathFollowingOCP_iff_augmented, pathFollowingCost_eq_bolzaCost,
    augmentedTraj_apply, WithLp.toLp.injEq, Prod.mk.injEq, augmentedStageCost_apply,
    augmentedInput_apply]
  exact ⟨fun ⟨hx0, hz0, hk⟩ ↦ ⟨⟨hx0, hz0⟩, fun k ↦
    ⟨(hk k).1, (hk k).2.1, ⟨(hk k).2.2.1, (hk k).2.2.2.1⟩, (hk k).2.2.2.2⟩⟩,
    fun ⟨⟨hx0, hz0⟩, hk⟩ ↦ ⟨hx0, hz0, fun k ↦
      ⟨(hk k).1, (hk k).2.1, (hk k).2.2.1.1, (hk k).2.2.1.2, (hk k).2.2.2⟩⟩⟩

end OptimalAndLoop

/-! ### 4. Gaussian process noisy force observations and hybrid posterior mean -/

section GaussianProcessModel

variable {nx ny nD : ℕ}

/-- Noisy scalar force / output observation `h_i x + η_i` for output component `h_i` corrupted by
additive scalar measurement noise `η_i`. -/
def noisyForceObs (h_i : EuclideanSpace ℝ (Fin nx) → ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (η_i : ℝ) : ℝ :=
  h_i x + η_i

theorem noisyForceObs_def (h_i : EuclideanSpace ℝ (Fin nx) → ℝ) :
    noisyForceObs h_i = fun x η_i ↦ h_i x + η_i := by rfl

@[simp, grind =]
theorem noisyForceObs_apply (h_i : EuclideanSpace ℝ (Fin nx) → ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (η_i : ℝ) : noisyForceObs h_i x η_i = h_i x + η_i := by rfl

/-- Residual training targets `k ↦ F_hat k - h_fp_i (xs k)` obtained by subtracting the
first-principles output prediction from the measured scalar force observations `F_hat`. -/
def gpResidualTargets (h_fp_i : EuclideanSpace ℝ (Fin nx) → ℝ)
    (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (F_hat : Fin nD → ℝ) (k : Fin nD) : ℝ :=
  F_hat k - h_fp_i (xs k)

theorem gpResidualTargets_def (h_fp_i : EuclideanSpace ℝ (Fin nx) → ℝ)
    (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (F_hat : Fin nD → ℝ) :
    gpResidualTargets h_fp_i xs F_hat = fun k ↦ F_hat k - h_fp_i (xs k) := by rfl

@[simp, grind =]
theorem gpResidualTargets_apply (h_fp_i : EuclideanSpace ℝ (Fin nx) → ℝ)
    (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (F_hat : Fin nD → ℝ) (k : Fin nD) :
    gpResidualTargets h_fp_i xs F_hat k = F_hat k - h_fp_i (xs k) := by rfl

/-- When observations arise from `noisyForceObs (fun x ↦ h_fp_i x + h_ml_i x)`, subtracting the
first-principles model `h_fp_i` isolates the noisy residual `noisyForceObs h_ml_i (xs k) (η k)`. -/
theorem gpResidualTargets_noisy_hybrid (h_fp_i h_ml_i : EuclideanSpace ℝ (Fin nx) → ℝ)
    (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (η : Fin nD → ℝ) (k : Fin nD) :
    gpResidualTargets h_fp_i xs
      (fun r ↦ noisyForceObs (fun x ↦ h_fp_i x + h_ml_i x) (xs r) (η r)) k =
      noisyForceObs h_ml_i (xs k) (η k) := by
  simp [gpResidualTargets_apply, noisyForceObs_apply]; ring

section GPMean

variable (h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
  (m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ)
  (κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ)
  (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (σ : Fin ny → ℝ) (F_hat : Fin ny → Fin nD → ℝ)

/-- Multi-output Gaussian process posterior mean vector assembling the componentwise scalar
posteriors `ProbabilityTheory.gpPosteriorMean` trained on residual targets `gpResidualTargets`. -/
noncomputable def gpMeanVec (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin ny) :=
  WithLp.toLp 2 fun j ↦
    gpPosteriorMean (m j) (κ j) xs (σ j)
      (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x

theorem gpMeanVec_def :
    gpMeanVec h_fp m κ xs σ F_hat = fun x ↦ WithLp.toLp 2 fun j ↦
      gpPosteriorMean (m j) (κ j) xs (σ j)
        (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x := by rfl

@[simp, grind =]
theorem gpMeanVec_apply (x : EuclideanSpace ℝ (Fin nx)) (j : Fin ny) :
    gpMeanVec h_fp m κ xs σ F_hat x j =
      gpPosteriorMean (m j) (κ j) xs (σ j)
        (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x := by rfl

/-- Hybrid nominal Gaussian process output mean combining the first-principles output `h_fp x`
with componentwise Gaussian process posterior means trained on `gpResidualTargets`. -/
noncomputable def hybridGPMean (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin ny) :=
  WithLp.toLp 2 fun j ↦
    h_fp x j + gpPosteriorMean (m j) (κ j) xs (σ j)
      (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x

theorem hybridGPMean_def :
    hybridGPMean h_fp m κ xs σ F_hat = fun x ↦ WithLp.toLp 2 fun j ↦
      h_fp x j + gpPosteriorMean (m j) (κ j) xs (σ j)
        (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x := by rfl

@[simp, grind =]
theorem hybridGPMean_apply (x : EuclideanSpace ℝ (Fin nx)) (j : Fin ny) :
    hybridGPMean h_fp m κ xs σ F_hat x j =
      h_fp x j + gpPosteriorMean (m j) (κ j) xs (σ j)
        (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x := by rfl

/-- Decomposition of `hybridGPMean` as `hybridOutput h_fp (gpMeanVec h_fp m κ xs σ F_hat)`. -/
theorem hybridGPMean_eq_hybridOutput (x : EuclideanSpace ℝ (Fin nx)) :
    hybridGPMean h_fp m κ xs σ F_hat x =
      hybridOutput h_fp (gpMeanVec h_fp m κ xs σ F_hat) x := by
  ext j; simp

end GPMean

/-- Noiseless interpolation of `hybridGPMean` (`σ = 0`) at every training input `xs k` when each
component Gram matrix `gpGramMatrix (κ j) xs` is positive definite. -/
theorem hybridGPMean_eval_of_posDef (h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ)
    {κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ}
    {xs : Fin nD → EuclideanSpace ℝ (Fin nx)}
    (hK : ∀ j : Fin ny, (gpGramMatrix (κ j) xs).PosDef)
    (F_hat : Fin ny → Fin nD → ℝ) (k : Fin nD) (j : Fin ny) :
    hybridGPMean h_fp m κ xs 0 F_hat (xs k) j = F_hat j k := by
  rw [hybridGPMean_apply, Pi.zero_apply, gpPosteriorMean_eval_of_posDef (m j) (hK j),
    gpResidualTargets_apply, add_sub_cancel]

/-- Joint `(nD + 1)`-dimensional multivariate Gaussian marginal distribution of the residual
training observations `gpResidualTargets` and the latent Gaussian process force component
`h_ml_i xStar` at query state `xStar`. -/
theorem gpResidualJointObservation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (h_fp_i : EuclideanSpace ℝ (Fin nx) → ℝ)
    {h_ml_i : EuclideanSpace ℝ (Fin nx) → Ω → ℝ} {m : EuclideanSpace ℝ (Fin nx) → ℝ}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ}
    {xs : Fin nD → EuclideanSpace ℝ (Fin nx)} {xStar : EuclideanSpace ℝ (Fin nx)}
    {η : Fin nD → Ω → ℝ} {σ : ℝ} (hf : IsMeanCovGaussianProcess h_ml_i m κ P)
    (hη : HasLaw (fun ω ↦ WithLp.toLp 2 fun k ↦ η k ω)
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin nD) (Fin nD) ℝ))) P)
    (hindep : IndepFun
      (fun ω ↦ WithLp.toLp 2
        (Sum.elim (fun k ↦ h_ml_i (xs k) ω) (fun _ : Fin 1 ↦ h_ml_i xStar ω)))
      (fun ω ↦ WithLp.toLp 2 fun k ↦ η k ω) P) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2 (Sum.elim
        (fun k ↦ gpResidualTargets h_fp_i xs
          (fun r ↦ noisyForceObs (fun x ↦ h_fp_i x + h_ml_i x ω) (xs r) (η r ω)) k)
        (fun _ : Fin 1 ↦ h_ml_i xStar ω)))
      (multivariateGaussian
        (WithLp.toLp 2 (Sum.elim (fun k ↦ m (xs k)) (fun _ : Fin 1 ↦ m xStar)))
        (Matrix.fromBlocks (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))
          (Matrix.replicateCol (Fin 1) (gpCrossCov κ xs xStar))
          (Matrix.replicateRow (Fin 1) (gpCrossCov κ xs xStar))
          (Matrix.of fun _ _ : Fin 1 ↦ κ xStar xStar))) P := by
  have hlaw := gpJointObservation_hasLaw hf hη hindep
  have heq : (fun ω ↦ WithLp.toLp 2 (Sum.elim
      (fun k ↦ gpResidualTargets h_fp_i xs
        (fun r ↦ noisyForceObs (fun x ↦ h_fp_i x + h_ml_i x ω) (xs r) (η r ω)) k)
      (fun _ : Fin 1 ↦ h_ml_i xStar ω))) =
      fun ω ↦ WithLp.toLp 2
        (Sum.elim (fun k ↦ h_ml_i (xs k) ω + η k ω) (fun _ : Fin 1 ↦ h_ml_i xStar ω)) := by
    ext ω (k | _)
    · simp; ring
    · rfl
  rwa [heq]

end GaussianProcessModel

end Papers.arxiv_2303_04569
