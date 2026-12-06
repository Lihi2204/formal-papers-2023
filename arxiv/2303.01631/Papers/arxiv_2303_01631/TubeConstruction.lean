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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_01631.MotionPrimitives
public import Papers.arxiv_2303_01631.TubeVerification

import PaperLib.Probability.Moments.Cantelli
import Papers.arxiv_2303_01631.RiskContour

/-!
# Tube Construction: Parametric Tubes, Binary Search, and Analytical Cantelli Bounds

This module formalizes tube construction for discrete-time stochastic nonlinear systems along
polynomial nominal trajectories from Han, Jasour, and Williams (`arXiv:2303.01631v2`,
Section 3.4):

1. **Parametric tubes and 2D disc tubes**: `parametricTube` and `discTube`, membership
   equivalences `mem_parametricTube_iff`, `mem_discTube_iff`, and `mem_discTube_iff_norm_le`,
   closedness and Borel measurability `isClosed_discTube` and `measurableSet_discTube`,
   monotonicity `parametricTube_mono_of_le` and `discTube_mono`, and the ellipsoidal
   identification `discTube_eq_ellipsoidTube` for `0 < r`.
2. **Discrete-time tube containment validity**: `IsTubeContainmentValid` and
   `IsDiscTubeContainmentValid` over normalized horizon nodes `k / T` for `k : Fin (T + 1)`,
   monotonicity with respect to shape matrices and disc radii, and equivalence
   `isDiscTubeContainmentValid_iff_ellipsoidTube`.
3. **Sampling-based empirical tube verification (Method 1)**: `empiricalTubeCount` and
   `IsEmpiricalTubeFeasible`, cardinality upper bound `empiricalTubeCount_le`, and Loewner
   monotonicity `empiricalTubeCount_mono_of_le` and `isEmpiricalTubeFeasible_mono_of_le`.
4. **Binary search for minimum-size tubes**: `tubeBinarySearchStep` and `tubeBinarySearchIter`,
   interval ordering `tubeBinarySearchIter_ordered`, exponential width contraction
   `tubeBinarySearchIter_width`, invariant preservation `tubeBinarySearchIter_snd_ok` and
   `tubeBinarySearchIter_fst_not_ok`, finite-step precision `exists_tubeBinarySearchIter_width_lt`,
   and convergence to the minimum feasible disc radius `discTube_binarySearch_converges`.
5. **Analytical tube verification via Cantelli's inequality (Method 2)**: `tubeDeviationRV`,
   one-step and horizon-wide ellipsoidal containment certificates
   `tubeContainment_step_of_cantelli`, `tubeContainment_step_of_cantelli_sq_le`,
   `tubeContainment_step_of_cantelli_neg_mean`, `isTubeContainmentValid_of_cantelli`,
   `isTubeContainmentValid_of_cantelli_sq_le`, and `isTubeContainmentValid_of_cantelli_neg_mean`,
   together with closed-form 2nd- and 4th-moment disc radius certificates
   `discTubeContainment_step_of_moments`,
   `discTubeContainment_step_of_moments_of_variance_pos`, `isDiscTubeContainmentValid_of_moments`,
   and `isDiscTubeContainmentValid_of_moments_of_variance_pos`.
6. **Vehicle dispersion identities, non-vacuity witnesses, and source erratum**: exact squared
   step-displacement formulas `underwaterStep_sub_norm_sq` and
   `groundVehicleStep_tracking_pos_sub_norm_sq`, concrete non-Gaussian Rademacher underwater
   rollout witnesses `nonvacuous_underwater_tube_construction` and
   `nonvacuous_empirical_tube_feasibility`, and formalization of the disc-tube parameter
   exponent erratum `erratum_discTube_inv_smul_one_iff_eq_one` and
   `erratum_discTube_parameter_exponent_counterexample`.

## Main declarations

- `parametricTube`, `parametricTube_def`, `mem_parametricTube_iff`, `parametricTube_mono_of_le`,
  `evalPolyTraj_mem_parametricTube`, `isClosed_parametricTube`, `measurableSet_parametricTube`.
- `discTube`, `discTube_def`, `mem_discTube_iff`, `mem_discTube_iff_norm_le`,
  `evalPolyTraj_mem_discTube`, `isClosed_discTube`, `measurableSet_discTube`, `discTube_mono`,
  `discTube_eq_ellipsoidTube`.
- `IsTubeContainmentValid`, `isTubeContainmentValid_def`, `isTubeContainmentValid_iff`,
  `isTubeContainmentValid_mono_of_le`, `isTubeContainmentValid_mono_delta`,
  `IsDiscTubeContainmentValid`, `isDiscTubeContainmentValid_def`, `isDiscTubeContainmentValid_iff`,
  `isDiscTubeContainmentValid_iff_ellipsoidTube`, `isDiscTubeContainmentValid_mono`,
  `isDiscTubeContainmentValid_mono_delta`, `measurableSet_mem_ellipsoidTube`,
  `measurableSet_mem_discTube`.
- `empiricalTubeCount`, `empiricalTubeCount_def`, `empiricalTubeCount_zero`,
  `empiricalTubeCount_le`, `empiricalTubeCount_mono_of_le`, `IsEmpiricalTubeFeasible`,
  `isEmpiricalTubeFeasible_def`, `isEmpiricalTubeFeasible_iff`,
  `isEmpiricalTubeFeasible_mono_of_le`.
- `tubeBinarySearchStep`, `tubeBinarySearchStep_def`, `tubeBinarySearchStep_of_pos`,
  `tubeBinarySearchStep_of_neg`, `tubeBinarySearchStep_ordered`, `tubeBinarySearchStep_width`,
  `tubeBinarySearchStep_mem_Icc`, `tubeBinarySearchIter`, `tubeBinarySearchIter_def`,
  `tubeBinarySearchIter_zero`, `tubeBinarySearchIter_succ`, `tubeBinarySearchIter_ordered`,
  `tubeBinarySearchIter_width`, `tubeBinarySearchIter_mem_Icc`, `tubeBinarySearchIter_snd_ok`,
  `tubeBinarySearchIter_fst_not_ok`, `tubeBinarySearchIter_lt_of_monotoneOn`,
  `tubeBinarySearchIter_sub_lt_of_monotoneOn`, `exists_tubeBinarySearchIter_width_lt`,
  `discTube_binarySearch_converges`.
- `tubeDeviationRV`, `tubeDeviationRV_def`, `tubeDeviationRV_apply`,
  `notMem_ellipsoidTube_iff_tubeDeviationRV_pos`,
  `mem_ellipsoidTube_iff_tubeDeviationRV_nonpos`, `tubeContainment_step_of_cantelli`,
  `tubeContainment_step_of_cantelli_sq_le`, `tubeContainment_step_of_cantelli_neg_mean`,
  `isTubeContainmentValid_of_cantelli`, `isTubeContainmentValid_of_cantelli_sq_le`,
  `isTubeContainmentValid_of_cantelli_neg_mean`, `discTubeContainment_step_of_moments`,
  `discTubeContainment_step_of_moments_of_variance_pos`, `isDiscTubeContainmentValid_of_moments`,
  `isDiscTubeContainmentValid_of_moments_of_variance_pos`.
- `underwaterStep_sub_norm_sq`, `groundVehicleStep_tracking_pos_sub_norm_sq`,
  `nonvacuous_underwater_tube_construction`, `nonvacuous_cantelli_tubeDeviationRV`,
  `nonvacuous_empirical_tube_feasibility`, `erratum_discTube_inv_smul_one_iff_eq_one`,
  `erratum_discTube_parameter_exponent_counterexample`.

## Source correspondence

In `arXiv:2303.01631v2`, Section 3.4 (`sec/method/method_4_tube_construction.tex`):
- Parametric ellipsoidal tubes (Eq. (10), line 3), discrete-time tube containment
  (Eq. (11), line 7), and 2D disc tubes (Eq. (12), line 12): `parametricTube`,
  `discTube`, `discTube_eq_ellipsoidTube`, `IsTubeContainmentValid`,
  `IsDiscTubeContainmentValid`.
- Method 1 (Sampling-based empirical verification): `empiricalTubeCount`,
  `IsEmpiricalTubeFeasible`.
- Binary search for minimum-size tubes: `tubeBinarySearchStep`, `tubeBinarySearchIter`,
  `exists_tubeBinarySearchIter_width_lt`, `discTube_binarySearch_converges`.
- Method 2 (Analytical Cantelli tube verification, Eq. (14), line 36):
  `tubeDeviationRV`, `tubeContainment_step_of_cantelli`, `isTubeContainmentValid_of_cantelli`,
  `discTubeContainment_step_of_moments`, `isDiscTubeContainmentValid_of_moments`.
- Examples 1 and 2 (Eq. (15), lines 45--50; Eq. (16), lines 53--59; Eq. (17), lines 67--74):
  `underwaterStep_sub_norm_sq`, `groundVehicleStep_tracking_pos_sub_norm_sq`,
  `nonvacuous_underwater_tube_construction`.

## Formalization notes

- In `sec/method/method_4_tube_construction.tex`
  (`arXiv:2303.01631v2`), Eq. (12) (lines 11--14) defines the 2D disc tube of radius $r$
  around $\bar{\mathbf{x}}(t)$ as
  $$\mathcal{Q}_\phi(\bar{\mathbf{x}}(t)) =
    \{ \mathbf{x} \in \mathbb{R}^2 : \|(\mathbf{x} - \bar{\mathbf{x}}(t))\|^2 \leq r^2 \}$$
  and states that the parameter is $\phi = r^{-1}$ for $Q_\phi = \phi * I_2$. With
  $Q_\phi = r^{-1} I_2$, the quadratic inequality $(\mathbf{x} - \bar{\mathbf{x}}(t))^T Q_\phi
  (\mathbf{x} - \bar{\mathbf{x}}(t)) \leq 1$ expands to
  $\|\mathbf{x} - \bar{\mathbf{x}}(t)\|^2 \leq r$ rather than $\leq r^2$ (coinciding with
  Eq. (12) only when $r = 1$, as shown in `erratum_discTube_inv_smul_one_iff_eq_one`
  and `erratum_discTube_parameter_exponent_counterexample`). The intended parameterization for
  radius $r > 0$ is $\phi = r^{-2}$ with $Q_\phi = \phi I_2 = r^{-2} I_2$ (or $Q_\phi = \phi^2 I_2$
  with $\phi = r^{-1}$), matching `discTube_eq_ellipsoidTube`.
-/

public section

namespace Papers.arxiv_2303_01631

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Parametric Tubes and 2D Disc Tubes -/

section ParametricAndDiscTubes

/-- Parametric ellipsoidal tube cross-section `ellipsoidTube (Q_fn φ) traj t` parameterized by
`φ : Φ` along polynomial nominal trajectory `traj : PolyTrajectory n` at time `t : ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def parametricTube {Φ : Type*} {n : ℕ}
    (Q_fn : Φ → Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (φ : Φ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ellipsoidTube (Q_fn φ) traj t

/-- Definitional characterization of `parametricTube`. -/
theorem parametricTube_def {Φ : Type*} {n : ℕ}
    (Q_fn : Φ → Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (φ : Φ) (t : ℝ) :
    parametricTube Q_fn traj φ t = ellipsoidTube (Q_fn φ) traj t := by rfl

/-- Membership characterization for `parametricTube`. -/
@[simp, grind =]
lemma mem_parametricTube_iff {Φ : Type*} {n : ℕ}
    (Q_fn : Φ → Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (φ : Φ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ parametricTube Q_fn traj φ t ↔
      quadForm (Q_fn φ) (x - evalPolyTraj traj t) ≤ 1 := by
  rw [parametricTube_def, mem_ellipsoidTube_iff]

/-- The nominal trajectory point `evalPolyTraj traj t` always lies in `parametricTube`. -/
theorem evalPolyTraj_mem_parametricTube {Φ : Type*} {n : ℕ}
    (Q_fn : Φ → Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (φ : Φ) (t : ℝ) :
    evalPolyTraj traj t ∈ parametricTube Q_fn traj φ t := by
  simp

/-- Every `parametricTube Q_fn traj φ t` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_parametricTube {Φ : Type*} {n : ℕ}
    (Q_fn : Φ → Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (φ : Φ) (t : ℝ) :
    IsClosed (parametricTube Q_fn traj φ t) := by
  rw [parametricTube_def]
  exact isClosed_ellipsoidTube (Q_fn φ) traj t

/-- Every `parametricTube Q_fn traj φ t` is Borel measurable. -/
theorem measurableSet_parametricTube {Φ : Type*} {n : ℕ}
    (Q_fn : Φ → Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (φ : Φ) (t : ℝ) :
    MeasurableSet (parametricTube Q_fn traj φ t) :=
  (isClosed_parametricTube Q_fn traj φ t).measurableSet

/-- Antitonicity of `parametricTube` in the Loewner matrix order `Q_fn φ₁ ≤ Q_fn φ₂`. -/
theorem parametricTube_mono_of_le {Φ : Type*} {n : ℕ}
    (Q_fn : Φ → Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) {φ₁ φ₂ : Φ}
    (hQ : Q_fn φ₁ ≤ Q_fn φ₂) (t : ℝ) :
    parametricTube Q_fn traj φ₂ t ⊆ parametricTube Q_fn traj φ₁ t := by
  rw [parametricTube_def, parametricTube_def]
  exact ellipsoidTube_mono_of_le hQ traj t

/-- Two-dimensional Euclidean disc tube cross-section
`{x | ‖x - evalPolyTraj traj t‖ ^ 2 ≤ r ^ 2}` of radius `r` centered at `evalPolyTraj traj t`. -/
@[nolint defsWithUnderscore]
noncomputable def discTube (traj : PolyTrajectory 2) (r t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x - evalPolyTraj traj t‖ ^ 2 ≤ r ^ 2}

/-- Definitional characterization of `discTube`. -/
theorem discTube_def (traj : PolyTrajectory 2) (r t : ℝ) :
    discTube traj r t = {x | ‖x - evalPolyTraj traj t‖ ^ 2 ≤ r ^ 2} := by rfl

/-- Membership characterization for `discTube`. -/
@[simp, grind =]
lemma mem_discTube_iff (traj : PolyTrajectory 2) (r t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ discTube traj r t ↔ ‖x - evalPolyTraj traj t‖ ^ 2 ≤ r ^ 2 := by rfl

/-- Norm-bound membership characterization for `discTube` when `0 ≤ r`. -/
theorem mem_discTube_iff_norm_le (traj : PolyTrajectory 2) {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ discTube traj r t ↔ ‖x - evalPolyTraj traj t‖ ≤ r := by
  rw [mem_discTube_iff]
  exact sq_le_sq₀ (norm_nonneg _) hr

/-- The nominal trajectory point `evalPolyTraj traj t` belongs to `discTube traj r t` for all
`r : ℝ`. -/
theorem evalPolyTraj_mem_discTube (traj : PolyTrajectory 2) (r t : ℝ) :
    evalPolyTraj traj t ∈ discTube traj r t := by
  simp [sq_nonneg r]

/-- Every `discTube traj r t` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_discTube (traj : PolyTrajectory 2) (r t : ℝ) :
    IsClosed (discTube traj r t) := by
  rw [discTube_def]
  exact isClosed_le ((continuous_id.sub continuous_const).norm.pow 2) continuous_const

/-- Every `discTube traj r t` is Borel measurable. -/
theorem measurableSet_discTube (traj : PolyTrajectory 2) (r t : ℝ) :
    MeasurableSet (discTube traj r t) :=
  (isClosed_discTube traj r t).measurableSet

/-- Monotonicity of `discTube` with respect to nonnegative radii `0 ≤ r₁ ≤ r₂`. -/
theorem discTube_mono (traj : PolyTrajectory 2) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (t : ℝ) :
    discTube traj r₁ t ⊆ discTube traj r₂ t := by
  intro x hx
  rw [mem_discTube_iff] at hx ⊢
  exact hx.trans (pow_le_pow_left₀ hr₁ hr 2)

/-- Identification of a positive-radius 2D disc tube `discTube traj r t` (`0 < r`) with the
isotropic ellipsoidal tube `ellipsoidTube ((r ^ 2)⁻¹ • 1) traj t`. -/
theorem discTube_eq_ellipsoidTube (traj : PolyTrajectory 2) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    discTube traj r t =
      ellipsoidTube ((r ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) traj t := by
  ext x
  rw [mem_discTube_iff_norm_le traj hr.le t x,
    mem_ellipsoidTube_inv_sq_smul_one_iff hr traj t x]

end ParametricAndDiscTubes

/-! ### 2. Discrete-Time Tube Containment Validity -/

section TubeContainmentValidity

/-- Discrete-time ellipsoidal tube containment validity: at every normalized step `k / T` for
`k : Fin (T + 1)`, the probability that `X k` lies inside `ellipsoidTube Q traj ((k : ℝ) / T)`
is at least `1 - Δ_tube`. -/
@[nolint defsWithUnderscore]
def IsTubeContainmentValid {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ_tube : ℝ) : Prop :=
  ∀ k : Fin (T + 1),
    1 - Δ_tube ≤ μ.real {ω | X k ω ∈ ellipsoidTube Q traj ((k : ℝ) / T)}

/-- Definitional characterization of `IsTubeContainmentValid`. -/
theorem isTubeContainmentValid_def {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ_tube : ℝ) :
    IsTubeContainmentValid μ X Q traj Δ_tube =
      (∀ k : Fin (T + 1),
        1 - Δ_tube ≤ μ.real {ω | X k ω ∈ ellipsoidTube Q traj ((k : ℝ) / T)}) := by rfl

/-- Equivalence characterization of `IsTubeContainmentValid`. -/
@[simp, grind =]
lemma isTubeContainmentValid_iff {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ_tube : ℝ) :
    IsTubeContainmentValid μ X Q traj Δ_tube ↔
      ∀ k : Fin (T + 1),
        1 - Δ_tube ≤ μ.real {ω | X k ω ∈ ellipsoidTube Q traj ((k : ℝ) / T)} := by rfl

/-- Antitonicity of `IsTubeContainmentValid` in the Loewner matrix order `Q₁ ≤ Q₂`. -/
theorem isTubeContainmentValid_mono_of_le {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin n))
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : Q₁ ≤ Q₂)
    (traj : PolyTrajectory n) (Δ_tube : ℝ) :
    IsTubeContainmentValid μ X Q₂ traj Δ_tube →
      IsTubeContainmentValid μ X Q₁ traj Δ_tube := by
  intro h k
  refine (h k).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  exact ellipsoidTube_mono_of_le hQ traj ((k : ℝ) / T) hω

/-- Monotonicity of `IsTubeContainmentValid` in the failure-probability budget `Δ_tube`. -/
theorem isTubeContainmentValid_mono_delta {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n)
    {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    IsTubeContainmentValid μ X Q traj Δ₁ →
      IsTubeContainmentValid μ X Q traj Δ₂ :=
  fun h k ↦ (sub_le_sub_left hΔ 1).trans (h k)

/-- Discrete-time 2D disc tube containment validity: at every normalized step `k / T` for
`k : Fin (T + 1)`, `1 - Δ_tube ≤ μ.real {ω | X k ω ∈ discTube traj r ((k : ℝ) / T)}`. -/
@[nolint defsWithUnderscore]
def IsDiscTubeContainmentValid {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) (r Δ_tube : ℝ) : Prop :=
  ∀ k : Fin (T + 1),
    1 - Δ_tube ≤ μ.real {ω | X k ω ∈ discTube traj r ((k : ℝ) / T)}

/-- Definitional characterization of `IsDiscTubeContainmentValid`. -/
theorem isDiscTubeContainmentValid_def {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) (r Δ_tube : ℝ) :
    IsDiscTubeContainmentValid μ X traj r Δ_tube =
      (∀ k : Fin (T + 1),
        1 - Δ_tube ≤ μ.real {ω | X k ω ∈ discTube traj r ((k : ℝ) / T)}) := by rfl

/-- Equivalence characterization of `IsDiscTubeContainmentValid`. -/
@[simp, grind =]
lemma isDiscTubeContainmentValid_iff {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) (r Δ_tube : ℝ) :
    IsDiscTubeContainmentValid μ X traj r Δ_tube ↔
      ∀ k : Fin (T + 1),
        1 - Δ_tube ≤ μ.real {ω | X k ω ∈ discTube traj r ((k : ℝ) / T)} := by rfl

/-- Equivalence between `IsDiscTubeContainmentValid` for `0 < r` and `IsTubeContainmentValid`
with isotropic shape matrix `(r ^ 2)⁻¹ • 1`. -/
theorem isDiscTubeContainmentValid_iff_ellipsoidTube {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) {r : ℝ} (hr : 0 < r) (Δ_tube : ℝ) :
    IsDiscTubeContainmentValid μ X traj r Δ_tube ↔
      IsTubeContainmentValid μ X
        ((r ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) traj Δ_tube := by
  simp only [isDiscTubeContainmentValid_iff, isTubeContainmentValid_iff,
    discTube_eq_ellipsoidTube traj hr]

/-- Monotonicity of `IsDiscTubeContainmentValid` with respect to nonnegative radii `0 ≤ r₁ ≤ r₂`. -/
theorem isDiscTubeContainmentValid_mono {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (Δ_tube : ℝ) :
    IsDiscTubeContainmentValid μ X traj r₁ Δ_tube →
      IsDiscTubeContainmentValid μ X traj r₂ Δ_tube := by
  intro h k
  refine (h k).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  exact discTube_mono traj hr₁ hr ((k : ℝ) / T) hω

/-- Monotonicity of `IsDiscTubeContainmentValid` in the failure-probability budget `Δ_tube`. -/
theorem isDiscTubeContainmentValid_mono_delta {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) (r : ℝ) {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    IsDiscTubeContainmentValid μ X traj r Δ₁ →
      IsDiscTubeContainmentValid μ X traj r Δ₂ :=
  fun h k ↦ (sub_le_sub_left hΔ 1).trans (h k)

/-- Measurability of `{ω | X ω ∈ ellipsoidTube Q traj t}` for measurable `X`. -/
theorem measurableSet_mem_ellipsoidTube {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (t : ℝ) :
    MeasurableSet {ω | X ω ∈ ellipsoidTube Q traj t} :=
  hX (measurableSet_ellipsoidTube Q traj t)

/-- Measurability of `{ω | X ω ∈ discTube traj r t}` for measurable `X`. -/
theorem measurableSet_mem_discTube {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : Measurable X)
    (traj : PolyTrajectory 2) (r t : ℝ) :
    MeasurableSet {ω | X ω ∈ discTube traj r t} :=
  hX (measurableSet_discTube traj r t)

end TubeContainmentValidity

/-! ### 3. Sampling-Based Empirical Tube Verification (Method 1) -/

section EmpiricalTubeVerification

/-- Number of sample states `samples j` (`j : Fin N`) lying inside `ellipsoidTube Q traj t`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalTubeCount {n N : ℕ}
    (samples : Fin N → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j ↦ quadForm Q (samples j - evalPolyTraj traj t) ≤ 1).card

/-- Definitional characterization of `empiricalTubeCount`. -/
theorem empiricalTubeCount_def {n N : ℕ}
    (samples : Fin N → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) :
    empiricalTubeCount samples Q traj t =
      (Finset.univ.filter fun j ↦
        quadForm Q (samples j - evalPolyTraj traj t) ≤ 1).card := by rfl

/-- Characterization of `empiricalTubeCount` via set membership in `ellipsoidTube Q traj t`. -/
theorem empiricalTubeCount_eq_card_mem {n N : ℕ}
    (samples : Fin N → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) :
    let _ : DecidablePred (fun j ↦ samples j ∈ ellipsoidTube Q traj t) :=
      Classical.decPred _
    empiricalTubeCount samples Q traj t =
      (Finset.univ.filter fun j ↦ samples j ∈ ellipsoidTube Q traj t).card := by
  intro _
  rw [empiricalTubeCount_def]
  exact congrArg Finset.card
    (Finset.filter_congr fun j _ ↦ (mem_ellipsoidTube_iff Q traj t (samples j)).symm)

/-- When `N = 0`, `empiricalTubeCount` vanishes. -/
@[simp, grind =]
lemma empiricalTubeCount_zero {n : ℕ}
    (samples : Fin 0 → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) :
    empiricalTubeCount samples Q traj t = 0 := by
  rw [empiricalTubeCount_def, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]

/-- Upper bound `empiricalTubeCount samples Q traj t ≤ N`. -/
theorem empiricalTubeCount_le {n N : ℕ}
    (samples : Fin N → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) :
    empiricalTubeCount samples Q traj t ≤ N := by
  rw [empiricalTubeCount_def]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin N)

/-- Antitonicity of `empiricalTubeCount` in the Loewner matrix order `Q₁ ≤ Q₂`. -/
theorem empiricalTubeCount_mono_of_le {n N : ℕ}
    (samples : Fin N → EuclideanSpace ℝ (Fin n)) {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q₁ ≤ Q₂) (traj : PolyTrajectory n) (t : ℝ) :
    empiricalTubeCount samples Q₂ traj t ≤ empiricalTubeCount samples Q₁ traj t := by
  rw [empiricalTubeCount_def, empiricalTubeCount_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rw [← mem_ellipsoidTube_iff] at hj ⊢
  exact ellipsoidTube_mono_of_le hQ traj t hj

/-- Sampling-based empirical tube feasibility across discrete time nodes `k = 0, ..., T`: at
every step `k : Fin (T + 1)`, the empirical containment fraction `N_in(k) / N` is at least
`1 - Δ_tube`. -/
@[nolint defsWithUnderscore]
def IsEmpiricalTubeFeasible {n N T : ℕ}
    (samples : Fin (T + 1) → Fin N → EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ_tube : ℝ) : Prop :=
  ∀ k : Fin (T + 1),
    1 - Δ_tube ≤ (empiricalTubeCount (samples k) Q traj ((k : ℝ) / T) : ℝ) / N

/-- Definitional characterization of `IsEmpiricalTubeFeasible`. -/
theorem isEmpiricalTubeFeasible_def {n N T : ℕ}
    (samples : Fin (T + 1) → Fin N → EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ_tube : ℝ) :
    IsEmpiricalTubeFeasible samples Q traj Δ_tube =
      (∀ k : Fin (T + 1),
        1 - Δ_tube ≤ (empiricalTubeCount (samples k) Q traj ((k : ℝ) / T) : ℝ) / N) := by rfl

/-- Equivalence characterization of `IsEmpiricalTubeFeasible`. -/
@[simp, grind =]
lemma isEmpiricalTubeFeasible_iff {n N T : ℕ}
    (samples : Fin (T + 1) → Fin N → EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ_tube : ℝ) :
    IsEmpiricalTubeFeasible samples Q traj Δ_tube ↔
      ∀ k : Fin (T + 1),
        1 - Δ_tube ≤ (empiricalTubeCount (samples k) Q traj ((k : ℝ) / T) : ℝ) / N := by rfl

/-- Antitonicity of `IsEmpiricalTubeFeasible` in the Loewner matrix order `Q₁ ≤ Q₂`. -/
theorem isEmpiricalTubeFeasible_mono_of_le {n N T : ℕ}
    (samples : Fin (T + 1) → Fin N → EuclideanSpace ℝ (Fin n))
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : Q₁ ≤ Q₂)
    (traj : PolyTrajectory n) (Δ_tube : ℝ) :
    IsEmpiricalTubeFeasible samples Q₂ traj Δ_tube →
      IsEmpiricalTubeFeasible samples Q₁ traj Δ_tube := by
  intro h k
  refine (h k).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
  exact Nat.cast_le.mpr (empiricalTubeCount_mono_of_le (samples k) hQ traj ((k : ℝ) / T))

end EmpiricalTubeVerification

/-! ### 4. Binary Search for Minimum-Size Tube -/

section BinarySearch

/-- One bisection step for a monotone feasibility predicate `P : ℝ → Prop` on interval
`(bounds.1, bounds.2)`: replaces the upper endpoint by the midpoint `mid` when `P mid` holds,
and replaces the lower endpoint by `mid` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def tubeBinarySearchStep (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (bounds.1 + bounds.2) / 2
  if P mid then (bounds.1, mid) else (mid, bounds.2)

/-- Definitional characterization of `tubeBinarySearchStep`. -/
theorem tubeBinarySearchStep_def (P : ℝ → Prop) [DecidablePred P] (bounds : ℝ × ℝ) :
    tubeBinarySearchStep P bounds =
      let mid := (bounds.1 + bounds.2) / 2
      if P mid then (bounds.1, mid) else (mid, bounds.2) := by rfl

/-- Reduction of `tubeBinarySearchStep` when the midpoint satisfies `P`. -/
@[simp, grind =]
lemma tubeBinarySearchStep_of_pos (P : ℝ → Prop) [DecidablePred P] (bounds : ℝ × ℝ)
    (h : P ((bounds.1 + bounds.2) / 2)) :
    tubeBinarySearchStep P bounds = (bounds.1, (bounds.1 + bounds.2) / 2) := by
  rw [tubeBinarySearchStep_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Reduction of `tubeBinarySearchStep` when the midpoint does not satisfy `P`. -/
@[simp, grind =]
lemma tubeBinarySearchStep_of_neg (P : ℝ → Prop) [DecidablePred P] (bounds : ℝ × ℝ)
    (h : ¬ P ((bounds.1 + bounds.2) / 2)) :
    tubeBinarySearchStep P bounds = ((bounds.1 + bounds.2) / 2, bounds.2) := by
  rw [tubeBinarySearchStep_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- Interval ordering preservation under `tubeBinarySearchStep`. -/
theorem tubeBinarySearchStep_ordered (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (hab : bounds.1 ≤ bounds.2) :
    (tubeBinarySearchStep P bounds).1 ≤ (tubeBinarySearchStep P bounds).2 := by
  rw [tubeBinarySearchStep_def]
  dsimp only
  split_ifs <;> linarith

/-- Exact interval width halving under `tubeBinarySearchStep`. -/
theorem tubeBinarySearchStep_width (P : ℝ → Prop) [DecidablePred P] (bounds : ℝ × ℝ) :
    (tubeBinarySearchStep P bounds).2 - (tubeBinarySearchStep P bounds).1 =
      (bounds.2 - bounds.1) / 2 := by
  rw [tubeBinarySearchStep_def]
  dsimp only
  split_ifs <;> ring

/-- Endpoint containment in `Set.Icc bounds.1 bounds.2` under `tubeBinarySearchStep`. -/
theorem tubeBinarySearchStep_mem_Icc (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (hab : bounds.1 ≤ bounds.2) :
    (tubeBinarySearchStep P bounds).1 ∈ Set.Icc bounds.1 bounds.2 ∧
    (tubeBinarySearchStep P bounds).2 ∈ Set.Icc bounds.1 bounds.2 := by
  rw [tubeBinarySearchStep_def]
  dsimp only
  split_ifs
  · exact ⟨⟨le_rfl, hab⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨hab, le_rfl⟩⟩

/-- `k`-step iterated bisection `tubeBinarySearchIter P k bounds` starting from initial bracket
`bounds : ℝ × ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def tubeBinarySearchIter (P : ℝ → Prop) [DecidablePred P] :
    ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, bounds => bounds
  | k + 1, bounds => tubeBinarySearchStep P (tubeBinarySearchIter P k bounds)

/-- Definitional characterization of `tubeBinarySearchIter`. -/
theorem tubeBinarySearchIter_def (P : ℝ → Prop) [DecidablePred P]
    (k : ℕ) (bounds : ℝ × ℝ) :
    tubeBinarySearchIter P k bounds =
      Nat.rec bounds (fun _ acc ↦ tubeBinarySearchStep P acc) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tubeBinarySearchStep P (tubeBinarySearchIter P k bounds) =
      tubeBinarySearchStep P (Nat.rec bounds (fun _ acc ↦ tubeBinarySearchStep P acc) k)
    rw [ih]

/-- Zero-step evaluation of `tubeBinarySearchIter`. -/
@[simp, grind =]
lemma tubeBinarySearchIter_zero (P : ℝ → Prop) [DecidablePred P] (bounds : ℝ × ℝ) :
    tubeBinarySearchIter P 0 bounds = bounds := by rfl

/-- Successor-step evaluation of `tubeBinarySearchIter`. -/
@[simp, grind =]
lemma tubeBinarySearchIter_succ (P : ℝ → Prop) [DecidablePred P]
    (k : ℕ) (bounds : ℝ × ℝ) :
    tubeBinarySearchIter P (k + 1) bounds =
      tubeBinarySearchStep P (tubeBinarySearchIter P k bounds) := by rfl

/-- Ordering preservation along `tubeBinarySearchIter`: if `bounds.1 ≤ bounds.2`, then
`(tubeBinarySearchIter P k bounds).1 ≤ (tubeBinarySearchIter P k bounds).2` for all `k`. -/
theorem tubeBinarySearchIter_ordered (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (hab : bounds.1 ≤ bounds.2) (k : ℕ) :
    (tubeBinarySearchIter P k bounds).1 ≤ (tubeBinarySearchIter P k bounds).2 := by
  induction k with
  | zero => exact hab
  | succ k ih =>
    rw [tubeBinarySearchIter_succ]
    exact tubeBinarySearchStep_ordered P _ ih

/-- Exact geometric width contraction along `tubeBinarySearchIter`:
`(tubeBinarySearchIter P k bounds).2 - (tubeBinarySearchIter P k bounds).1 =
(bounds.2 - bounds.1) / 2 ^ k`. -/
theorem tubeBinarySearchIter_width (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (k : ℕ) :
    (tubeBinarySearchIter P k bounds).2 - (tubeBinarySearchIter P k bounds).1 =
      (bounds.2 - bounds.1) / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tubeBinarySearchIter_succ, tubeBinarySearchStep_width, ih, pow_succ]
    ring

/-- Nested interval containment: for `bounds.1 ≤ bounds.2`, both endpoints of
`tubeBinarySearchIter P k bounds` remain in `Set.Icc bounds.1 bounds.2` for all `k`. -/
theorem tubeBinarySearchIter_mem_Icc (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (hab : bounds.1 ≤ bounds.2) (k : ℕ) :
    (tubeBinarySearchIter P k bounds).1 ∈ Set.Icc bounds.1 bounds.2 ∧
    (tubeBinarySearchIter P k bounds).2 ∈ Set.Icc bounds.1 bounds.2 := by
  induction k with
  | zero => exact ⟨⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩⟩
  | succ k ih =>
    rw [tubeBinarySearchIter_succ]
    have hstep := tubeBinarySearchStep_mem_Icc P (tubeBinarySearchIter P k bounds)
      (tubeBinarySearchIter_ordered P bounds hab k)
    exact ⟨⟨ih.1.1.trans hstep.1.1, hstep.1.2.trans ih.2.2⟩,
      ⟨ih.1.1.trans hstep.2.1, hstep.2.2.trans ih.2.2⟩⟩

/-- Upper-endpoint invariant of `tubeBinarySearchIter`: if `P bounds.2`, then
`P (tubeBinarySearchIter P k bounds).2` holds for all `k`. -/
theorem tubeBinarySearchIter_snd_ok (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (hok : P bounds.2) (k : ℕ) :
    P (tubeBinarySearchIter P k bounds).2 := by
  induction k with
  | zero => exact hok
  | succ k ih =>
    rw [tubeBinarySearchIter_succ, tubeBinarySearchStep_def]
    dsimp only
    split_ifs with hmid
    · exact hmid
    · exact ih

/-- Lower-endpoint invariant of `tubeBinarySearchIter`: if `¬ P bounds.1`, then
`¬ P (tubeBinarySearchIter P k bounds).1` holds for all `k`. -/
theorem tubeBinarySearchIter_fst_not_ok (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (hnot : ¬ P bounds.1) (k : ℕ) :
    ¬ P (tubeBinarySearchIter P k bounds).1 := by
  induction k with
  | zero => exact hnot
  | succ k ih =>
    rw [tubeBinarySearchIter_succ, tubeBinarySearchStep_def]
    dsimp only
    split_ifs with hmid
    · exact ih
    · exact hmid

/-- Optimality lower bound for monotone predicates on `Set.Icc bounds.1 bounds.2`: every feasible
point `r ∈ Set.Icc bounds.1 bounds.2` lies strictly above `(tubeBinarySearchIter P k bounds).1`. -/
theorem tubeBinarySearchIter_lt_of_monotoneOn (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (hab : bounds.1 ≤ bounds.2)
    (hmono : MonotoneOn P (Set.Icc bounds.1 bounds.2))
    (hnot : ¬ P bounds.1) (k : ℕ) {r : ℝ} (hr : r ∈ Set.Icc bounds.1 bounds.2)
    (hPr : P r) :
    (tubeBinarySearchIter P k bounds).1 < r := by
  by_contra! hle
  have h1_mem := (tubeBinarySearchIter_mem_Icc P bounds hab k).1
  exact tubeBinarySearchIter_fst_not_ok P bounds hnot k (hmono hr h1_mem hle hPr)

/-- Optimality gap bound for monotone predicates on `Set.Icc bounds.1 bounds.2`: for every
feasible `r ∈ Set.Icc bounds.1 bounds.2`, the upper iterate `(tubeBinarySearchIter P k bounds).2`
exceeds `r` by strictly less than `(bounds.2 - bounds.1) / 2 ^ k`. -/
theorem tubeBinarySearchIter_sub_lt_of_monotoneOn (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) (hab : bounds.1 ≤ bounds.2)
    (hmono : MonotoneOn P (Set.Icc bounds.1 bounds.2))
    (hnot : ¬ P bounds.1) (k : ℕ) {r : ℝ} (hr : r ∈ Set.Icc bounds.1 bounds.2)
    (hPr : P r) :
    (tubeBinarySearchIter P k bounds).2 - r < (bounds.2 - bounds.1) / 2 ^ k := by
  have hlt := tubeBinarySearchIter_lt_of_monotoneOn P bounds hab hmono hnot k hr hPr
  have hw := tubeBinarySearchIter_width P bounds k
  linarith

/-- Finite-step precision guarantee: for any `0 < ε`, there exists `k : ℕ` such that the bracket
width `(tubeBinarySearchIter P k bounds).2 - (tubeBinarySearchIter P k bounds).1 < ε`. -/
theorem exists_tubeBinarySearchIter_width_lt (P : ℝ → Prop) [DecidablePred P]
    (bounds : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      (tubeBinarySearchIter P k bounds).2 - (tubeBinarySearchIter P k bounds).1 < ε := by
  rcases le_or_gt (bounds.2 - bounds.1) 0 with hle | hpos
  · refine ⟨0, ?_⟩
    rw [tubeBinarySearchIter_width]
    simp only [pow_zero, div_one]
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hpos)
    refine ⟨k, ?_⟩
    rw [tubeBinarySearchIter_width, div_eq_mul_one_div]
    have h2k_ge : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (@Nat.lt_two_pow_self k)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le hk_pos h2k_ge
    have hlt : (1 : ℝ) / (2 : ℝ) ^ k < ε / (bounds.2 - bounds.1) := hinv.trans_lt hk
    have hmul : (bounds.2 - bounds.1) * ((1 : ℝ) / (2 : ℝ) ^ k) <
        (bounds.2 - bounds.1) * (ε / (bounds.2 - bounds.1)) :=
      mul_lt_mul_of_pos_left hlt hpos
    have hcancel : (bounds.2 - bounds.1) * (ε / (bounds.2 - bounds.1)) = ε :=
      mul_div_cancel₀ ε hpos.ne'
    exact hmul.trans_eq hcancel

/-- **Binary Search Convergence for Minimum-Radius 2D Disc Tubes**: given an initial bracket
`bounds = (r_lo, r_hi)` with `0 ≤ r_lo ≤ r_hi` where `r_lo` is infeasible and `r_hi` is feasible
for `IsDiscTubeContainmentValid μ X traj · Δ_tube`, for every tolerance `0 < ε` there exists an
iteration count `k : ℕ` whose iterate `res = (lo_k, hi_k)` satisfies `lo_k ≤ hi_k`,
`hi_k - lo_k < ε`, `0 ≤ hi_k`, feasibility at `hi_k`, infeasibility at `lo_k`, and
`lo_k < r` and `hi_k - r < ε` for every feasible radius `r ∈ Set.Icc r_lo r_hi`. -/
theorem discTube_binarySearch_converges {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) (Δ_tube : ℝ) (bounds : ℝ × ℝ)
    (h0 : 0 ≤ bounds.1) (hab : bounds.1 ≤ bounds.2)
    (hnot : ¬ IsDiscTubeContainmentValid μ X traj bounds.1 Δ_tube)
    (hok : IsDiscTubeContainmentValid μ X traj bounds.2 Δ_tube)
    {ε : ℝ} (hε : 0 < ε) :
    let P : ℝ → Prop := fun r ↦ 0 ≤ r ∧ IsDiscTubeContainmentValid μ X traj r Δ_tube
    let _ : DecidablePred P := Classical.decPred P
    ∃ k : ℕ,
      let res := tubeBinarySearchIter P k bounds
      res.1 ≤ res.2 ∧
      res.2 - res.1 < ε ∧
      0 ≤ res.2 ∧
      IsDiscTubeContainmentValid μ X traj res.2 Δ_tube ∧
      ¬ IsDiscTubeContainmentValid μ X traj res.1 Δ_tube ∧
      (∀ r ∈ Set.Icc bounds.1 bounds.2,
        IsDiscTubeContainmentValid μ X traj r Δ_tube → res.1 < r ∧ res.2 - r < ε) := by
  intro P _
  have hmono : MonotoneOn P (Set.Icc bounds.1 bounds.2) := by
    intro r₁ _ r₂ _ hr ⟨hr₁_nonneg, hvalid₁⟩
    exact ⟨hr₁_nonneg.trans hr,
      isDiscTubeContainmentValid_mono μ X traj hr₁_nonneg hr Δ_tube hvalid₁⟩
  have hPnot : ¬ P bounds.1 := fun h ↦ hnot h.2
  have hPok : P bounds.2 := ⟨h0.trans hab, hok⟩
  obtain ⟨k, hk⟩ := exists_tubeBinarySearchIter_width_lt P bounds hε
  refine ⟨k, ?_⟩
  dsimp only
  have hord := tubeBinarySearchIter_ordered P bounds hab k
  have hsnd := tubeBinarySearchIter_snd_ok P bounds hPok k
  have hfst := tubeBinarySearchIter_fst_not_ok P bounds hPnot k
  have hmem1 := (tubeBinarySearchIter_mem_Icc P bounds hab k).1
  refine ⟨hord, hk, hsnd.1, hsnd.2, fun hvalid1 ↦ hfst ⟨h0.trans hmem1.1, hvalid1⟩,
    fun r hr hvalid ↦ ?_⟩
  have hPr : P r := ⟨h0.trans hr.1, hvalid⟩
  have hlt := tubeBinarySearchIter_lt_of_monotoneOn P bounds hab hmono hPnot k hr hPr
  have hsub := tubeBinarySearchIter_sub_lt_of_monotoneOn P bounds hab hmono hPnot k hr hPr
  exact ⟨hlt, hsub.trans_le (by rw [← tubeBinarySearchIter_width P bounds k]; exact hk.le)⟩

end BinarySearch

/-! ### 5. Analytical Tube Verification via Cantelli's Inequality (Method 2) -/

section AnalyticalTubeVerification

/-- Ellipsoidal tube deviation random variable
`z(ω) = (X(ω) - evalPolyTraj traj t)ᵀ Q (X(ω) - evalPolyTraj traj t) - 1`, which is nonpositive
inside `ellipsoidTube Q traj t` and strictly positive outside. -/
@[nolint defsWithUnderscore]
noncomputable def tubeDeviationRV {Ω : Type*} {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) (X : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) : ℝ :=
  quadForm Q (X ω - evalPolyTraj traj t) - 1

/-- Definitional characterization of `tubeDeviationRV`. -/
theorem tubeDeviationRV_def {Ω : Type*} {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) (X : Ω → EuclideanSpace ℝ (Fin n)) :
    tubeDeviationRV Q traj t X = fun ω ↦ quadForm Q (X ω - evalPolyTraj traj t) - 1 := by rfl

/-- Pointwise evaluation of `tubeDeviationRV`. -/
@[simp, grind =]
lemma tubeDeviationRV_apply {Ω : Type*} {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) (X : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    tubeDeviationRV Q traj t X ω = quadForm Q (X ω - evalPolyTraj traj t) - 1 := by rfl

/-- Equivalence between escaping `ellipsoidTube Q traj t` and strict positivity of
`tubeDeviationRV Q traj t X ω`. -/
theorem notMem_ellipsoidTube_iff_tubeDeviationRV_pos {Ω : Type*} {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (t : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    X ω ∉ ellipsoidTube Q traj t ↔ 0 < tubeDeviationRV Q traj t X ω := by
  rw [mem_ellipsoidTube_iff, not_le, tubeDeviationRV_apply, sub_pos]

/-- Equivalence between belonging to `ellipsoidTube Q traj t` and non-positivity of
`tubeDeviationRV Q traj t X ω`. -/
theorem mem_ellipsoidTube_iff_tubeDeviationRV_nonpos {Ω : Type*} {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (t : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    X ω ∈ ellipsoidTube Q traj t ↔ tubeDeviationRV Q traj t X ω ≤ 0 := by
  rw [mem_ellipsoidTube_iff, tubeDeviationRV_apply, sub_nonpos]

/-- **One-Step Analytical Tube Containment via Cantelli's Inequality**: for `z = tubeDeviationRV Q
traj t X ∈ L^2(μ)` on a probability space, if `E[z] ≤ 0`, `0 < E[z ^ 2]`, and
`(E[z ^ 2] - E[z] ^ 2) / E[z ^ 2] ≤ Δ_tube`, then
`1 - Δ_tube ≤ μ.real {ω | X ω ∈ ellipsoidTube Q traj t}`. -/
theorem tubeContainment_step_of_cantelli {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t Δ_tube : ℝ)
    (hmeas : MeasurableSet {ω | X ω ∈ ellipsoidTube Q traj t})
    (hz : MemLp (tubeDeviationRV Q traj t X) 2 μ)
    (hmean : ∫ ω, tubeDeviationRV Q traj t X ω ∂μ ≤ 0)
    (hsq_pos : 0 < ∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ)
    (hbound :
      ((∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ) -
        (∫ ω, tubeDeviationRV Q traj t X ω ∂μ) ^ 2) /
        (∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ) ≤ Δ_tube) :
    1 - Δ_tube ≤ μ.real {ω | X ω ∈ ellipsoidTube Q traj t} := by
  have hcant := cantelli_measureReal_nonneg_le hz hmean hsq_pos
  have hsub : {ω | X ω ∈ ellipsoidTube Q traj t}ᶜ ⊆
      {ω | 0 ≤ tubeDeviationRV Q traj t X ω} :=
    fun ω hω ↦ ((notMem_ellipsoidTube_iff_tubeDeviationRV_pos Q traj t X ω).mp hω).le
  have hcompl : μ.real {ω | X ω ∈ ellipsoidTube Q traj t}ᶜ ≤
      μ.real {ω | 0 ≤ tubeDeviationRV Q traj t X ω} :=
    measureReal_mono hsub (measure_ne_top μ _)
  rw [probReal_compl_eq_one_sub hmeas] at hcompl
  linarith

/-- Division-free polynomial moment form of `tubeContainment_step_of_cantelli`: replaces the
quotient bound with `(1 - Δ_tube) * E[z ^ 2] ≤ E[z] ^ 2` when `0 < E[z ^ 2]`. -/
theorem tubeContainment_step_of_cantelli_sq_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t Δ_tube : ℝ)
    (hmeas : MeasurableSet {ω | X ω ∈ ellipsoidTube Q traj t})
    (hz : MemLp (tubeDeviationRV Q traj t X) 2 μ)
    (hmean : ∫ ω, tubeDeviationRV Q traj t X ω ∂μ ≤ 0)
    (hsq_pos : 0 < ∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ)
    (hsq_le :
      (1 - Δ_tube) * (∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ) ≤
        (∫ ω, tubeDeviationRV Q traj t X ω ∂μ) ^ 2) :
    1 - Δ_tube ≤ μ.real {ω | X ω ∈ ellipsoidTube Q traj t} := by
  have hbound :
      ((∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ) -
        (∫ ω, tubeDeviationRV Q traj t X ω ∂μ) ^ 2) /
        (∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ) ≤ Δ_tube := by
    rw [div_le_iff₀ hsq_pos]
    linarith
  exact tubeContainment_step_of_cantelli μ X Q traj t Δ_tube hmeas hz hmean hsq_pos hbound

/-- Strict-negative-mean form of `tubeContainment_step_of_cantelli_sq_le`: when `E[z] < 0` and
`z ∈ L^2(μ)`, `0 < E[z ^ 2]` holds automatically from `0 ≤ Var[z] = E[z ^ 2] - E[z] ^ 2`. -/
theorem tubeContainment_step_of_cantelli_neg_mean {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t Δ_tube : ℝ)
    (hmeas : MeasurableSet {ω | X ω ∈ ellipsoidTube Q traj t})
    (hz : MemLp (tubeDeviationRV Q traj t X) 2 μ)
    (hmean : ∫ ω, tubeDeviationRV Q traj t X ω ∂μ < 0)
    (hsq_le :
      (1 - Δ_tube) * (∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ) ≤
        (∫ ω, tubeDeviationRV Q traj t X ω ∂μ) ^ 2) :
    1 - Δ_tube ≤ μ.real {ω | X ω ∈ ellipsoidTube Q traj t} := by
  have hvar : 0 ≤ variance (tubeDeviationRV Q traj t X) μ :=
    variance_nonneg (tubeDeviationRV Q traj t X) μ
  rw [variance_eq_sub hz] at hvar
  simp only [Pi.pow_apply] at hvar
  have hsq_pos : 0 < ∫ ω, tubeDeviationRV Q traj t X ω ^ 2 ∂μ := by
    have hm2 : 0 < (∫ ω, tubeDeviationRV Q traj t X ω ∂μ) ^ 2 := sq_pos_of_neg hmean
    linarith
  exact tubeContainment_step_of_cantelli_sq_le μ X Q traj t Δ_tube hmeas hz hmean.le
    hsq_pos hsq_le

/-- **Horizon-Wide Analytical Ellipsoidal Tube Verification** via Cantelli's inequality across
all discrete steps `k : Fin (T + 1)`. -/
theorem isTubeContainmentValid_of_cantelli {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (Δ_tube : ℝ)
    (hmeas : ∀ k : Fin (T + 1),
      MeasurableSet {ω | X k ω ∈ ellipsoidTube Q traj ((k : ℝ) / T)})
    (hz : ∀ k : Fin (T + 1), MemLp (tubeDeviationRV Q traj ((k : ℝ) / T) (X k)) 2 μ)
    (hmean : ∀ k : Fin (T + 1),
      ∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ∂μ ≤ 0)
    (hsq_pos : ∀ k : Fin (T + 1),
      0 < ∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ^ 2 ∂μ)
    (hbound : ∀ k : Fin (T + 1),
      ((∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ^ 2 ∂μ) -
        (∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ∂μ) ^ 2) /
        (∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ^ 2 ∂μ) ≤ Δ_tube) :
    IsTubeContainmentValid μ X Q traj Δ_tube :=
  fun k ↦ tubeContainment_step_of_cantelli μ (X k) Q traj ((k : ℝ) / T) Δ_tube
    (hmeas k) (hz k) (hmean k) (hsq_pos k) (hbound k)

/-- Horizon-wide division-free polynomial moment form of `isTubeContainmentValid_of_cantelli`. -/
theorem isTubeContainmentValid_of_cantelli_sq_le {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (Δ_tube : ℝ)
    (hmeas : ∀ k : Fin (T + 1),
      MeasurableSet {ω | X k ω ∈ ellipsoidTube Q traj ((k : ℝ) / T)})
    (hz : ∀ k : Fin (T + 1), MemLp (tubeDeviationRV Q traj ((k : ℝ) / T) (X k)) 2 μ)
    (hmean : ∀ k : Fin (T + 1),
      ∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ∂μ ≤ 0)
    (hsq_pos : ∀ k : Fin (T + 1),
      0 < ∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ^ 2 ∂μ)
    (hsq_le : ∀ k : Fin (T + 1),
      (1 - Δ_tube) * (∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ^ 2 ∂μ) ≤
        (∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ∂μ) ^ 2) :
    IsTubeContainmentValid μ X Q traj Δ_tube :=
  fun k ↦ tubeContainment_step_of_cantelli_sq_le μ (X k) Q traj ((k : ℝ) / T) Δ_tube
    (hmeas k) (hz k) (hmean k) (hsq_pos k) (hsq_le k)

/-- Horizon-wide strict-negative-mean analytical ellipsoidal tube verification. -/
theorem isTubeContainmentValid_of_cantelli_neg_mean {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (Δ_tube : ℝ)
    (hmeas : ∀ k : Fin (T + 1),
      MeasurableSet {ω | X k ω ∈ ellipsoidTube Q traj ((k : ℝ) / T)})
    (hz : ∀ k : Fin (T + 1), MemLp (tubeDeviationRV Q traj ((k : ℝ) / T) (X k)) 2 μ)
    (hmean : ∀ k : Fin (T + 1),
      ∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ∂μ < 0)
    (hsq_le : ∀ k : Fin (T + 1),
      (1 - Δ_tube) * (∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ^ 2 ∂μ) ≤
        (∫ ω, tubeDeviationRV Q traj ((k : ℝ) / T) (X k) ω ∂μ) ^ 2) :
    IsTubeContainmentValid μ X Q traj Δ_tube :=
  fun k ↦ tubeContainment_step_of_cantelli_neg_mean μ (X k) Q traj ((k : ℝ) / T) Δ_tube
    (hmeas k) (hz k) (hmean k) (hsq_le k)

private lemma discTubeContainment_step_of_moments_aux {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ (Fin 2)) (traj : PolyTrajectory 2)
    (t : ℝ) {r Δ_tube : ℝ}
    (hΔ_pos : 0 < Δ_tube) (hΔ_le : Δ_tube ≤ 1) (hr : 0 < r)
    (hLp : MemLp (fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2) 2 μ)
    (ht_nonneg : 0 ≤ r ^ 2 - ∫ ω, ‖X ω - evalPolyTraj traj t‖ ^ 2 ∂μ)
    (hdenom_pos : 0 < variance (fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2) μ +
      (r ^ 2 - ∫ ω, ‖X ω - evalPolyTraj traj t‖ ^ 2 ∂μ) ^ 2)
    (hmom :
      (∫ ω, ‖X ω - evalPolyTraj traj t‖ ^ 2 ∂μ) +
        Real.sqrt ((1 - Δ_tube) / Δ_tube *
          variance (fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2) μ) ≤ r ^ 2) :
    1 - Δ_tube ≤ μ.real {ω | X ω ∈ discTube traj r t} := by
  set sqErr : Ω → ℝ := fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2
  set t_dev : ℝ := r ^ 2 - ∫ ω, sqErr ω ∂μ
  have hcant := ProbabilityTheory.add_sq_mul_measureReal_sub_integral_ge_le_variance
    hLp ht_nonneg
  have hset_eq : {ω | X ω ∈ discTube traj r t} = {ω | sqErr ω ≤ r ^ 2} := by
    ext ω
    exact mem_discTube_iff traj r t (X ω)
  have hnull : NullMeasurableSet {ω | X ω ∈ discTube traj r t} μ := by
    rw [hset_eq]
    exact hLp.aemeasurable.nullMeasurable measurableSet_Iic
  have hsub : {ω | X ω ∈ discTube traj r t}ᶜ ⊆ {ω | t_dev ≤ sqErr ω - μ[sqErr]} := by
    intro ω hω
    have hnot_norm : ¬ (‖X ω - evalPolyTraj traj t‖ ≤ r) :=
      (mem_discTube_iff_norm_le traj hr.le t (X ω)).not.mp hω
    have hlt_sq : r ^ 2 < sqErr ω :=
      (sq_lt_sq₀ hr.le (norm_nonneg _)).mpr (lt_of_not_ge hnot_norm)
    change r ^ 2 - ∫ ω', sqErr ω' ∂μ ≤ sqErr ω - ∫ ω', sqErr ω' ∂μ
    linarith
  have hcompl : μ.real {ω | X ω ∈ discTube traj r t}ᶜ ≤
      μ.real {ω | t_dev ≤ sqErr ω - μ[sqErr]} :=
    measureReal_mono hsub (measure_ne_top μ _)
  rw [probReal_compl_eq_one_sub₀ hnull] at hcompl
  have hsqrt_le : Real.sqrt ((1 - Δ_tube) / Δ_tube * variance sqErr μ) ≤ t_dev := by
    change Real.sqrt ((1 - Δ_tube) / Δ_tube * variance sqErr μ) ≤ r ^ 2 - ∫ ω, sqErr ω ∂μ
    linarith
  have hrad_nonneg : 0 ≤ (1 - Δ_tube) / Δ_tube * variance sqErr μ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hΔ_le) hΔ_pos.le) (variance_nonneg sqErr μ)
  have hsq_bound : (1 - Δ_tube) / Δ_tube * variance sqErr μ ≤ t_dev ^ 2 := by
    have hsq1 : Real.sqrt ((1 - Δ_tube) / Δ_tube * variance sqErr μ) ^ 2 ≤ t_dev ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hrad_nonneg] at hsq1
  have hvar_le : variance sqErr μ ≤ (variance sqErr μ + t_dev ^ 2) * Δ_tube := by
    have hmul : Δ_tube * ((1 - Δ_tube) / Δ_tube * variance sqErr μ) ≤ Δ_tube * t_dev ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_bound hΔ_pos.le
    have hcancel : Δ_tube * ((1 - Δ_tube) / Δ_tube * variance sqErr μ) =
        (1 - Δ_tube) * variance sqErr μ := by
      field_simp [hΔ_pos.ne']
    linarith
  have hmeas_le : μ.real {ω | t_dev ≤ sqErr ω - μ[sqErr]} ≤ Δ_tube :=
    le_of_mul_le_mul_left (hcant.trans hvar_le) hdenom_pos
  linarith

/-- **Closed-Form Analytical Disc Radius Containment Theorem (Strict Moment Bound)**: let
`sqErr ω = ‖X ω - evalPolyTraj traj t‖ ^ 2` have finite second moment (`sqErr ∈ L^2(μ)`, i.e.
finite fourth positional error moment). For `0 < Δ_tube ≤ 1` and `0 < r`, if
$$\mathbb{E}[\mathrm{sqErr}] + \sqrt{\frac{1 - \Delta_{\mathrm{tube}}}{\Delta_{\mathrm{tube}}}
  \mathrm{Var}(\mathrm{sqErr})} < r^2,$$
then `1 - Δ_tube ≤ μ.real {ω | X ω ∈ discTube traj r t}`. -/
theorem discTubeContainment_step_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ (Fin 2)) (traj : PolyTrajectory 2)
    (t : ℝ) {r Δ_tube : ℝ}
    (hΔ_pos : 0 < Δ_tube) (hΔ_le : Δ_tube ≤ 1) (hr : 0 < r)
    (hLp : MemLp (fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2) 2 μ)
    (hmom :
      (∫ ω, ‖X ω - evalPolyTraj traj t‖ ^ 2 ∂μ) +
        Real.sqrt ((1 - Δ_tube) / Δ_tube *
          variance (fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2) μ) < r ^ 2) :
    1 - Δ_tube ≤ μ.real {ω | X ω ∈ discTube traj r t} := by
  let sqErr : Ω → ℝ := fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2
  have ht_pos : 0 < r ^ 2 - ∫ ω, sqErr ω ∂μ := by
    have hs : 0 ≤ Real.sqrt ((1 - Δ_tube) / Δ_tube * variance sqErr μ) := Real.sqrt_nonneg _
    change (∫ ω, sqErr ω ∂μ) +
      Real.sqrt ((1 - Δ_tube) / Δ_tube * variance sqErr μ) < r ^ 2 at hmom
    linarith
  have hdenom_pos : 0 < variance sqErr μ + (r ^ 2 - ∫ ω, sqErr ω ∂μ) ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg sqErr μ) (sq_pos_of_pos ht_pos)
  exact discTubeContainment_step_of_moments_aux μ X traj t hΔ_pos hΔ_le hr hLp
    ht_pos.le hdenom_pos hmom.le

/-- **Closed-Form Analytical Disc Radius Containment Theorem (Non-Strict Bound with Positive
Variance)**: when `0 < variance sqErr μ`, the non-strict moment inequality
`E[sqErr] + √((1 - Δ_tube) / Δ_tube * Var[sqErr]) ≤ r ^ 2` suffices for
`1 - Δ_tube ≤ μ.real {ω | X ω ∈ discTube traj r t}`. -/
theorem discTubeContainment_step_of_moments_of_variance_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ (Fin 2)) (traj : PolyTrajectory 2)
    (t : ℝ) {r Δ_tube : ℝ}
    (hΔ_pos : 0 < Δ_tube) (hΔ_le : Δ_tube ≤ 1) (hr : 0 < r)
    (hLp : MemLp (fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2) 2 μ)
    (hv_pos : 0 < variance (fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2) μ)
    (hmom :
      (∫ ω, ‖X ω - evalPolyTraj traj t‖ ^ 2 ∂μ) +
        Real.sqrt ((1 - Δ_tube) / Δ_tube *
          variance (fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2) μ) ≤ r ^ 2) :
    1 - Δ_tube ≤ μ.real {ω | X ω ∈ discTube traj r t} := by
  let sqErr : Ω → ℝ := fun ω ↦ ‖X ω - evalPolyTraj traj t‖ ^ 2
  have ht_nonneg : 0 ≤ r ^ 2 - ∫ ω, sqErr ω ∂μ := by
    have hs : 0 ≤ Real.sqrt ((1 - Δ_tube) / Δ_tube * variance sqErr μ) := Real.sqrt_nonneg _
    change (∫ ω, sqErr ω ∂μ) +
      Real.sqrt ((1 - Δ_tube) / Δ_tube * variance sqErr μ) ≤ r ^ 2 at hmom
    linarith
  have hdenom_pos : 0 < variance sqErr μ + (r ^ 2 - ∫ ω, sqErr ω ∂μ) ^ 2 :=
    add_pos_of_pos_of_nonneg hv_pos (sq_nonneg _)
  exact discTubeContainment_step_of_moments_aux μ X traj t hΔ_pos hΔ_le hr hLp
    ht_nonneg hdenom_pos hmom

/-- **Horizon-Wide Closed-Form Disc Tube Containment Theorem** from 2nd and 4th positional error
moments across all steps `k : Fin (T + 1)`. -/
theorem isDiscTubeContainmentValid_of_moments {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) {r Δ_tube : ℝ}
    (hΔ_pos : 0 < Δ_tube) (hΔ_le : Δ_tube ≤ 1) (hr : 0 < r)
    (hLp : ∀ k : Fin (T + 1),
      MemLp (fun ω ↦ ‖X k ω - evalPolyTraj traj ((k : ℝ) / T)‖ ^ 2) 2 μ)
    (hmom : ∀ k : Fin (T + 1),
      (∫ ω, ‖X k ω - evalPolyTraj traj ((k : ℝ) / T)‖ ^ 2 ∂μ) +
        Real.sqrt ((1 - Δ_tube) / Δ_tube *
          variance (fun ω ↦ ‖X k ω - evalPolyTraj traj ((k : ℝ) / T)‖ ^ 2) μ) < r ^ 2) :
    IsDiscTubeContainmentValid μ X traj r Δ_tube :=
  fun k ↦ discTubeContainment_step_of_moments μ (X k) traj ((k : ℝ) / T)
    hΔ_pos hΔ_le hr (hLp k) (hmom k)

/-- Horizon-wide non-strict moment disc containment theorem under positive variance at every
step. -/
theorem isDiscTubeContainmentValid_of_moments_of_variance_pos
    {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin (T + 1) → Ω → EuclideanSpace ℝ (Fin 2))
    (traj : PolyTrajectory 2) {r Δ_tube : ℝ}
    (hΔ_pos : 0 < Δ_tube) (hΔ_le : Δ_tube ≤ 1) (hr : 0 < r)
    (hLp : ∀ k : Fin (T + 1),
      MemLp (fun ω ↦ ‖X k ω - evalPolyTraj traj ((k : ℝ) / T)‖ ^ 2) 2 μ)
    (hv_pos : ∀ k : Fin (T + 1),
      0 < variance (fun ω ↦ ‖X k ω - evalPolyTraj traj ((k : ℝ) / T)‖ ^ 2) μ)
    (hmom : ∀ k : Fin (T + 1),
      (∫ ω, ‖X k ω - evalPolyTraj traj ((k : ℝ) / T)‖ ^ 2 ∂μ) +
        Real.sqrt ((1 - Δ_tube) / Δ_tube *
          variance (fun ω ↦ ‖X k ω - evalPolyTraj traj ((k : ℝ) / T)‖ ^ 2) μ) ≤ r ^ 2) :
    IsDiscTubeContainmentValid μ X traj r Δ_tube :=
  fun k ↦ discTubeContainment_step_of_moments_of_variance_pos μ (X k) traj ((k : ℝ) / T)
    hΔ_pos hΔ_le hr (hLp k) (hv_pos k) (hmom k)

end AnalyticalTubeVerification

/-! ### 6. Vehicle Dispersion Identities, Non-Vacuity Witnesses, and Source Erratum -/

section VehicleExamplesAndErrata

/-- Exact squared Euclidean step-displacement identity for the 2D underwater robot model
`underwaterStep`: `‖underwaterStep dt x u w - x‖ ^ 2 = dt ^ 2 * (u 0 + w 0) ^ 2` by trigonometric
cancellation `cos(u 1 + w 1) ^ 2 + sin(u 1 + w 1) ^ 2 = 1`. -/
theorem underwaterStep_sub_norm_sq (dt : ℝ) (x u w : EuclideanSpace ℝ (Fin 2)) :
    ‖underwaterStep dt x u w - x‖ ^ 2 = dt ^ 2 * (u 0 + w 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    underwaterStep_zero, underwaterStep_one, add_sub_cancel_left]
  have hcs : Real.cos (u 1 + w 1) ^ 2 + Real.sin (u 1 + w 1) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (u 1 + w 1)
  calc
    (dt * (u 0 + w 0) * Real.cos (u 1 + w 1)) ^ 2 +
        (dt * (u 0 + w 0) * Real.sin (u 1 + w 1)) ^ 2
        = dt ^ 2 * (u 0 + w 0) ^ 2 *
            (Real.cos (u 1 + w 1) ^ 2 + Real.sin (u 1 + w 1) ^ 2) := by ring
    _ = dt ^ 2 * (u 0 + w 0) ^ 2 := by rw [hcs, mul_one]

/-- Exact 2D positional step-displacement identity for the closed-loop ground vehicle model
`groundVehicleStep dt` (`dt ≠ 0`) under `groundVehicleTrackingPrimitive dt vNom θNom` at step
`j + 1`: the squared 2D position increment `(x_{j+2} - x_{j+1})^2 + (y_{j+2} - y_{j+1})^2` equals
`dt ^ 2 * (vNom j + dt * w j 0) ^ 2`. -/
theorem groundVehicleStep_tracking_pos_sub_norm_sq {T : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (vNom θNom : Fin T → ℝ)
    (w : Fin T → EuclideanSpace ℝ (Fin 2)) (j : ℕ) (hj : j + 1 < T) :
    let j0 : Fin T := ⟨j, Nat.lt_of_succ_lt hj⟩
    let j1 : Fin T := ⟨j + 1, hj⟩
    let X := stochasticRollout (groundVehicleStep dt) x₀
      (groundVehicleTrackingPrimitive dt vNom θNom) w
    (X j1.succ 0 - X j1.castSucc 0) ^ 2 + (X j1.succ 1 - X j1.castSucc 1) ^ 2 =
      dt ^ 2 * (vNom j0 + dt * w j0 0) ^ 2 := by
  intro j0 j1 X
  have hj1Cast : j1.castSucc = j0.succ := rfl
  have hx : X j1.succ 0 = X j1.castSucc 0 + dt * X j1.castSucc 2 * Real.cos (X j1.castSucc 3) := by
    dsimp [X]
    rw [stochasticRollout_succ, groundVehicleStep_zero]
  have hy : X j1.succ 1 = X j1.castSucc 1 + dt * X j1.castSucc 2 * Real.sin (X j1.castSucc 3) := by
    dsimp [X]
    rw [stochasticRollout_succ, groundVehicleStep_one]
  obtain ⟨hv, _⟩ := stochasticRollout_groundVehicle_tracking hdt x₀ vNom θNom w j0
  have hv' : X j1.castSucc 2 = vNom j0 + dt * w j0 0 := by
    rw [hj1Cast]
    exact hv
  rw [hx, hy, hv']
  have hcs : Real.cos (X j1.castSucc 3) ^ 2 + Real.sin (X j1.castSucc 3) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (X j1.castSucc 3)
  calc
    (X j1.castSucc 0 + dt * (vNom j0 + dt * w j0 0) * Real.cos (X j1.castSucc 3) -
        X j1.castSucc 0) ^ 2 +
      (X j1.castSucc 1 + dt * (vNom j0 + dt * w j0 0) * Real.sin (X j1.castSucc 3) -
        X j1.castSucc 1) ^ 2
        = dt ^ 2 * (vNom j0 + dt * w j0 0) ^ 2 *
            (Real.cos (X j1.castSucc 3) ^ 2 + Real.sin (X j1.castSucc 3) ^ 2) := by ring
    _ = dt ^ 2 * (vNom j0 + dt * w j0 0) ^ 2 := by rw [hcs, mul_one]

private lemma euclideanSpace_fin_two_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  rcases i with ⟨_ | _ | _, hi⟩
  · exact h0
  · exact h1
  · omega

/-- **Non-Vacuity Witness (Underwater Rollout Analytical Tube & Binary Search)**: on
`TauCeti.Probability.rademacherMeasure`, for the 1-step (`T = 1`) underwater robot rollout
starting at `x₀ = 0` with control `u = ![1, 0]`, step `dt = 1 / 10`, asymmetric Rademacher noise
`w ω = ![(1 + ω) / 20, 0]`, quadratic nominal trajectory `traj = quadNominalTraj (1 / 10) 0`, and
risk budget `Δ_tube = 1 / 10`:
1. `isDiscTubeContainmentValid_of_moments` certifies `IsDiscTubeContainmentValid μ X traj (1 / 50)
   (1 / 10)` from the exact 2nd and 4th error moments (`E[sqErr] = 1 / 20000`, `Var[sqErr] =
   1 / 400000000 > 0`);
2. `isTubeContainmentValid_of_cantelli_neg_mean` certifies `IsTubeContainmentValid μ X
   ((1 / 50 ^ 2)⁻¹ • 1) traj (1 / 10)` via `tubeDeviationRV`;
3. `discTube_binarySearch_converges` converges on bracket `(1 / 200, 1 / 50)` for any `0 < ε`. -/
theorem nonvacuous_underwater_tube_construction :
    let μ := TauCeti.Probability.rademacherMeasure
    let traj : PolyTrajectory 2 := quadNominalTraj (1 / 10) 0
    let X : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
      stochasticRollout (underwaterStep (1 / 10)) 0
        (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![1, 0])
        (fun _ ↦ WithLp.toLp 2 ![(1 + ω) / 20, 0]) k
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 50 : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    IsDiscTubeContainmentValid μ X traj (1 / 50) (1 / 10) ∧
    IsTubeContainmentValid μ X Q traj (1 / 10) ∧
    ¬ IsDiscTubeContainmentValid μ X traj (1 / 200) (1 / 10) ∧
    (∀ {ε : ℝ}, 0 < ε →
      let P : ℝ → Prop := fun r ↦ 0 ≤ r ∧ IsDiscTubeContainmentValid μ X traj r (1 / 10)
      let _ : DecidablePred P := Classical.decPred P
      ∃ k : ℕ,
        let res := tubeBinarySearchIter P k (1 / 200, 1 / 50)
        res.1 ≤ res.2 ∧
        res.2 - res.1 < ε ∧
        IsDiscTubeContainmentValid μ X traj res.2 (1 / 10) ∧
        ¬ IsDiscTubeContainmentValid μ X traj res.1 (1 / 10)) := by
  intro μ traj X Q
  have htraj0 : evalPolyTraj traj 0 = 0 := by
    refine euclideanSpace_fin_two_ext ?_ ?_
    · rw [evalPolyTraj_quadNominalTraj_zero]
      simp
    · rw [evalPolyTraj_quadNominalTraj_one]
      simp
  have htraj1 : evalPolyTraj traj 1 = WithLp.toLp 2 ![1 / 10, 0] := by
    refine euclideanSpace_fin_two_ext ?_ ?_
    · rw [evalPolyTraj_quadNominalTraj_zero]
      simp
    · rw [evalPolyTraj_quadNominalTraj_one]
      simp
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω ↦ stochasticRollout_zero _ _ _ _
  have hX1 : ∀ ω, X 1 ω = WithLp.toLp 2 ![(1 + (1 + ω) / 20) / 10, 0] := by
    intro ω
    change stochasticRollout (underwaterStep (1 / 10)) 0
      (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![1, 0])
      (fun _ ↦ WithLp.toLp 2 ![(1 + ω) / 20, 0]) (0 : Fin 1).succ = _
    have hcast : (0 : Fin 1).castSucc = 0 := rfl
    rw [stochasticRollout_succ, hcast, stochasticRollout_zero, openLoopPrimitive_apply]
    refine euclideanSpace_fin_two_ext ?_ ?_
    · rw [underwaterStep_zero]
      simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
        add_zero, Real.cos_zero, mul_one]
      ring
    · rw [underwaterStep_one]
      simp
  have hsqErr0 : (fun ω ↦ ‖X 0 ω - evalPolyTraj traj (((0 : Fin 2) : ℝ) / ((1 : ℕ) : ℝ))‖ ^ 2) =
      fun _ ↦ 0 := by
    ext ω
    simp [hX0 ω, htraj0]
  have hsqErr1 : (fun ω ↦ ‖X 1 ω - evalPolyTraj traj (((1 : Fin 2) : ℝ) / ((1 : ℕ) : ℝ))‖ ^ 2) =
      fun ω ↦ ((1 + ω) / 200) ^ 2 := by
    ext ω
    have hdiv1 : (((1 : Fin 2) : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hdiv1]
    have hsub : X 1 ω - evalPolyTraj traj 1 = WithLp.toLp 2 ![(1 + ω) / 200, 0] := by
      refine euclideanSpace_fin_two_ext ?_ ?_
      · simp only [PiLp.sub_apply, hX1 ω, htraj1, Matrix.cons_val_zero]
        ring
      · simp [hX1 ω, htraj1]
    rw [hsub, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
    simp [div_pow, sq_abs]
  have hLp : ∀ k : Fin 2,
      MemLp (fun ω ↦ ‖X k ω - evalPolyTraj traj ((k : ℝ) / ((1 : ℕ) : ℝ))‖ ^ 2) 2 μ := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [hsqErr0]
      exact memLp_const 0
    · rw [hsqErr1]
      refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
      exact TauCeti.Probability.integrable_rademacherMeasure _
  have hvalid : IsDiscTubeContainmentValid μ X traj (1 / 50) (1 / 10) := by
    refine isDiscTubeContainmentValid_of_moments μ X traj (by norm_num) (by norm_num)
      (by norm_num) hLp (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [hsqErr0, variance_eq_sub (memLp_const 0)]
      simp
    · rw [hsqErr1]
      have hLp1 : MemLp (fun ω : ℝ ↦ ((1 + ω) / 200) ^ 2) 2 μ :=
        (memLp_two_iff_integrable_sq (by fun_prop)).mpr
          (TauCeti.Probability.integrable_rademacherMeasure _)
      have hint1 : ∫ ω : ℝ, ((1 + ω) / 200) ^ 2 ∂μ = 1 / 20000 := by
        dsimp [μ]
        rw [TauCeti.Probability.integral_rademacherMeasure]
        norm_num
      have hint2 : ∫ ω : ℝ, (((1 + ω) / 200) ^ 2) ^ 2 ∂μ = 1 / 200000000 := by
        dsimp [μ]
        rw [TauCeti.Probability.integral_rademacherMeasure]
        norm_num
      have hvar1 : variance (fun ω : ℝ ↦ ((1 + ω) / 200) ^ 2) μ = 1 / 400000000 := by
        rw [variance_eq_sub hLp1]
        simp only [Pi.pow_apply]
        rw [hint1, hint2]
        norm_num
      rw [hint1, hvar1]
      have hsq_eq : (1 - (1 : ℝ) / 10) / (1 / 10) * (1 / 400000000) = (3 / 20000) ^ 2 := by
        norm_num
      rw [hsq_eq, Real.sqrt_sq (by norm_num)]
      norm_num
  have hQvalid : IsTubeContainmentValid μ X Q traj (1 / 10) :=
    (isDiscTubeContainmentValid_iff_ellipsoidTube μ X traj (by norm_num : (0 : ℝ) < 1 / 50)
      (1 / 10)).mp hvalid
  have hnot : ¬ IsDiscTubeContainmentValid μ X traj (1 / 200) (1 / 10) := by
    intro h
    have h1 := h 1
    have hsub1 : {ω : ℝ | X 1 ω ∈ discTube traj (1 / 200) (((1 : Fin 2) : ℝ) / ((1 : ℕ) : ℝ))} ⊆
        {ω : ℝ | ¬ (ω = 1)} := by
      intro ω hω heq1
      change X 1 ω ∈ discTube traj (1 / 200) (((1 : Fin 2) : ℝ) / ((1 : ℕ) : ℝ)) at hω
      rw [mem_discTube_iff] at hω
      have hval : ‖X 1 ω - evalPolyTraj traj (((1 : Fin 2) : ℝ) / ((1 : ℕ) : ℝ))‖ ^ 2 =
          ((1 + ω) / 200) ^ 2 :=
        congrFun hsqErr1 ω
      rw [hval, heq1] at hω
      norm_num at hω
    have hmeas_le :
        μ.real {ω : ℝ | X 1 ω ∈ discTube traj (1 / 200) (((1 : Fin 2) : ℝ) / ((1 : ℕ) : ℝ))} ≤
          μ.real ({(1 : ℝ)}ᶜ) :=
      measureReal_mono hsub1 (measure_ne_top μ _)
    have hcompl1 : μ.real ({(1 : ℝ)}ᶜ) = 1 / 2 := by
      rw [probReal_compl_eq_one_sub (measurableSet_singleton (1 : ℝ)),
        Measure.real_def]
      dsimp [μ]
      rw [TauCeti.Probability.rademacherMeasure_singleton]
      norm_num
    linarith
  refine ⟨hvalid, hQvalid, hnot, fun {ε} hε ↦ ?_⟩
  obtain ⟨k, hord, hwidth, _, hok_k, hnot_k, _⟩ :=
    discTube_binarySearch_converges μ X traj (1 / 10) (1 / 200, 1 / 50)
      (by norm_num) (by norm_num) hnot hvalid hε
  exact ⟨k, hord, hwidth, hok_k, hnot_k⟩

/-- **Non-Vacuity Witness (Direct Cantelli `tubeDeviationRV` Certificate)**: on
`TauCeti.Probability.rademacherMeasure`, for the one-step underwater state
`X₁(ω) = underwaterStep (1 / 10) 0 ![1, 0] ![(1 + ω) / 20, 0]`, trajectory
`traj = quadNominalTraj (1 / 10) 0`, and shape matrix `Q = 2500 • 1`, the deviation variable
`z = tubeDeviationRV Q traj 1 X₁` satisfies `E[z] = -7 / 8 < 0`, `E[z ^ 2] = 25 / 32`, and
`(1 - 1 / 10) * E[z ^ 2] ≤ E[z] ^ 2`, directly certifying
`1 - 1 / 10 ≤ μ.real {ω | X₁ ω ∈ ellipsoidTube Q traj 1}` via
`tubeContainment_step_of_cantelli_neg_mean`. -/
theorem nonvacuous_cantelli_tubeDeviationRV :
    let μ := TauCeti.Probability.rademacherMeasure
    let traj : PolyTrajectory 2 := quadNominalTraj (1 / 10) 0
    let X₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      underwaterStep (1 / 10) 0 (WithLp.toLp 2 ![1, 0])
        (WithLp.toLp 2 ![(1 + ω) / 20, 0])
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (2500 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∫ ω, tubeDeviationRV Q traj 1 X₁ ω ∂μ) = -7 / 8 ∧
    (∫ ω, tubeDeviationRV Q traj 1 X₁ ω ^ 2 ∂μ) = 25 / 32 ∧
    1 - 1 / 10 ≤ μ.real {ω | X₁ ω ∈ ellipsoidTube Q traj 1} := by
  intro μ traj X₁ Q
  have htraj1 : evalPolyTraj traj 1 = WithLp.toLp 2 ![1 / 10, 0] := by
    refine euclideanSpace_fin_two_ext ?_ ?_
    · rw [evalPolyTraj_quadNominalTraj_zero]
      simp
    · rw [evalPolyTraj_quadNominalTraj_one]
      simp
  have hX1 : ∀ ω, X₁ ω = WithLp.toLp 2 ![(1 + (1 + ω) / 20) / 10, 0] := by
    intro ω
    refine euclideanSpace_fin_two_ext ?_ ?_
    · rw [underwaterStep_zero]
      simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
        add_zero, Real.cos_zero, mul_one]
      ring
    · rw [underwaterStep_one]
      simp
  have hz_eq : tubeDeviationRV Q traj 1 X₁ = fun ω ↦ (1 + ω) ^ 2 / 16 - 1 := by
    ext ω
    rw [tubeDeviationRV_apply, quadForm_smul_one]
    have hsub : X₁ ω - evalPolyTraj traj 1 = WithLp.toLp 2 ![(1 + ω) / 200, 0] := by
      refine euclideanSpace_fin_two_ext ?_ ?_
      · simp only [PiLp.sub_apply, hX1 ω, htraj1, Matrix.cons_val_zero]
        ring
      · simp [hX1 ω, htraj1]
    rw [hsub, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [sq_abs]
    ring
  have hint1 : (∫ ω, tubeDeviationRV Q traj 1 X₁ ω ∂μ) = -7 / 8 := by
    rw [hz_eq]
    dsimp [μ]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hint2 : (∫ ω, tubeDeviationRV Q traj 1 X₁ ω ^ 2 ∂μ) = 25 / 32 := by
    rw [hz_eq]
    dsimp [μ]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hX1_meas : Measurable X₁ := by
    have hX1_fn : X₁ = fun ω ↦ WithLp.toLp 2 ![(1 + (1 + ω) / 20) / 10, 0] := funext hX1
    rw [hX1_fn]
    fun_prop
  have hz_Lp : MemLp (tubeDeviationRV Q traj 1 X₁) 2 μ := by
    rw [hz_eq]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hcont : 1 - 1 / 10 ≤ μ.real {ω | X₁ ω ∈ ellipsoidTube Q traj 1} := by
    refine tubeContainment_step_of_cantelli_neg_mean μ X₁ Q traj 1 (1 / 10)
      (measurableSet_mem_ellipsoidTube hX1_meas Q traj 1) hz_Lp ?_ ?_
    · rw [hint1]
      norm_num
    · rw [hint1, hint2]
      norm_num
  exact ⟨hint1, hint2, hcont⟩

/-- **Non-Vacuity Witness (Empirical Tube Feasibility)**: for any `0 < N`, sampling at the
nominal trajectory gives `empiricalTubeCount samples Q traj t = N` and satisfies
`IsEmpiricalTubeFeasible samples Q traj Δ_tube` whenever `0 ≤ Δ_tube`. -/
theorem nonvacuous_empirical_tube_feasibility {n N T : ℕ} (hN : 0 < N)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n)
    {Δ_tube : ℝ} (hΔ : 0 ≤ Δ_tube) :
    let samples : Fin (T + 1) → Fin N → EuclideanSpace ℝ (Fin n) :=
      fun k _ ↦ evalPolyTraj traj ((k : ℝ) / T)
    (∀ k : Fin (T + 1), empiricalTubeCount (samples k) Q traj ((k : ℝ) / T) = N) ∧
    IsEmpiricalTubeFeasible samples Q traj Δ_tube := by
  intro samples
  have hcount : ∀ k : Fin (T + 1),
      empiricalTubeCount (samples k) Q traj ((k : ℝ) / T) = N := by
    intro k
    rw [empiricalTubeCount_def]
    have huniv : (Finset.univ.filter fun j : Fin N ↦
        quadForm Q (samples k j - evalPolyTraj traj ((k : ℝ) / T)) ≤ 1) = Finset.univ := by
      ext j
      simp [samples]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcount, fun k ↦ ?_⟩
  rw [hcount k, div_self (Nat.cast_ne_zero.mpr hN.ne')]
  linarith

/-- **Source Erratum Characterization (Disc-Tube Parameter Exponent)**: for `0 < r`, the
parameterization `Q_φ = r⁻¹ • I₂` (`φ = r⁻¹`) from Eq. (12)
(`sec/method/method_4_tube_construction.tex`, lines 11--14) of `arXiv:2303.01631v2` coincides with
`discTube traj r t` if and only if `r = 1` (since `Q_φ = r⁻¹ • I₂` defines the disc of squared
radius `r` rather than `r ^ 2`). -/
theorem erratum_discTube_inv_smul_one_iff_eq_one (traj : PolyTrajectory 2)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ellipsoidTube (r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) traj t = discTube traj r t ↔ r = 1 := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let x : EuclideanSpace ℝ (Fin 2) :=
        evalPolyTraj traj t + WithLp.toLp 2 ![Real.sqrt r, 0]
      have hx_in : x ∈ ellipsoidTube (r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) traj t := by
        rw [mem_ellipsoidTube_smul_one_iff]
        have hnorm : ‖x - evalPolyTraj traj t‖ ^ 2 = r := by
          have hsub : x - evalPolyTraj traj t = WithLp.toLp 2 ![Real.sqrt r, 0] :=
            add_sub_cancel_left _ _
          rw [hsub, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
          simp [Real.sq_sqrt hr.le]
        rw [hnorm, inv_mul_cancel₀ hr.ne']
      have hx_out : x ∉ discTube traj r t := by
        rw [mem_discTube_iff]
        have hnorm : ‖x - evalPolyTraj traj t‖ ^ 2 = r := by
          have hsub : x - evalPolyTraj traj t = WithLp.toLp 2 ![Real.sqrt r, 0] :=
            add_sub_cancel_left _ _
          rw [hsub, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
          simp [Real.sq_sqrt hr.le]
        rw [hnorm, not_le]
        nlinarith
      exact hx_out (heq ▸ hx_in)
    · let x : EuclideanSpace ℝ (Fin 2) :=
        evalPolyTraj traj t + WithLp.toLp 2 ![r, 0]
      have hx_in : x ∈ discTube traj r t := by
        rw [mem_discTube_iff]
        have hsub : x - evalPolyTraj traj t = WithLp.toLp 2 ![r, 0] :=
          add_sub_cancel_left _ _
        rw [hsub, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
        simp
      have hx_out : x ∉ ellipsoidTube (r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) traj t := by
        rw [mem_ellipsoidTube_smul_one_iff, not_le]
        have hsub : x - evalPolyTraj traj t = WithLp.toLp 2 ![r, 0] :=
          add_sub_cancel_left _ _
        have hnorm : ‖x - evalPolyTraj traj t‖ ^ 2 = r ^ 2 := by
          rw [hsub, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
          simp
        rw [hnorm]
        have hmul : r⁻¹ * r ^ 2 = r := by
          field_simp [hr.ne']
        linarith
      exact hx_out (heq.symm ▸ hx_in)
  · rintro rfl
    rw [discTube_eq_ellipsoidTube traj zero_lt_one t]
    norm_num

/-- **Source Erratum Concrete Counterexample**: at radius `r = 2`, nominal trajectory `traj = 0`,
and time `t = 0`, the point `(2, 0)` belongs to `discTube 0 2 0` (since `‖(2, 0)‖ ^ 2 = 4 ≤ 2 ^ 2`)
and to `ellipsoidTube ((2 ^ 2)⁻¹ • 1) 0 0`, yet fails membership in
`ellipsoidTube ((2 : ℝ)⁻¹ • 1) 0 0` (since `(2 : ℝ)⁻¹ * 4 = 2 > 1`). -/
theorem erratum_discTube_parameter_exponent_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    x ∈ discTube 0 2 0 ∧
    x ∈ ellipsoidTube (((2 : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ∧
    x ∉ ellipsoidTube ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := by
  intro x
  have hnorm : ‖x - evalPolyTraj (0 : PolyTrajectory 2) 0‖ ^ 2 = 4 := by
    rw [evalPolyTraj_zero, sub_zero, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ),
      Fin.sum_univ_two]
    simp [x]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_discTube_iff, hnorm]
    norm_num
  · rw [mem_ellipsoidTube_smul_one_iff, hnorm]
    norm_num
  · rw [mem_ellipsoidTube_smul_one_iff, hnorm]
    norm_num

end VehicleExamplesAndErrata

end Papers.arxiv_2303_01631
