module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vipul K. Sharma, S. Sivaranjani, "Safe
   Control Design through Risk-Tunable Control Barrier Functions", arXiv:2309.10251 (v1),
   https://arxiv.org/abs/2309.10251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.Control.ControlBarrier
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Control Barrier Functions and Chance-Constrained Formulations (Section 2)

Formalization of Section 2 of *Safe Control Design through Risk-Tunable Control Barrier Functions*
(`arXiv:2309.10251v1`), built on canonical `Mathlib` and `PaperLib` carriers
(`EuclideanSpace ℝ (Fin n)`, `Dynamics.safeSet`, `Dynamics.stateRollout`,
`Dynamics.IsControlInvariantSet`, `Dynamics.IsRobustControlInvariantSet`, and
`ChanceConstrained.IsMeasureJCCFeasible`):

1. **Control-affine discrete-time dynamics (`§2.1`)**: `controlAffineStep`, `controlBox`,
   `controlAffineTrajectory`, and Assumption II.1 forward completeness `IsForwardComplete`.
2. **Safety and nominal/uncertain CBFs (`§2.2–2.3`)**: `domainSafeSet`, `IsSafeTrajectory`,
   `thm_cbc_controlInvariant`, `uncertainCbfLoss`, and both the
   disturbance-dependent and robust versions of `thm_cbc_uncertain`.
3. **Examples E1 & E2 and concavity (`Remark \ref{rem:cbf_uncertainty}`, `\ref{rem:convex}`)**:
   `affineCbf`, `rem_cbf_uncertainty_e1_eq`, `obstacleCbf`,
   `rem_cbf_uncertainty_e2_literal_counterexample` (parenthesis omission erratum in E2),
   `rem_cbf_uncertainty_e2_repaired_eq`, `concaveOn_obstacleCbfLoss`, and
   `not_convexOn_obstacleCbfLoss_of_ne_zero`.
4. **Control design problem (`§2.4`)**: `IsRobustControlProgramFeasible`, `IsOptimalSolution`,
   `violationProb`, `satisfiedProb`, `IsEpsLevelSolution`, `IsCCPFeasible`, and `IsEpsSafe`.

## Source correspondence

Anchored to `Draft-Safe-RL-Scenario.tex`:
- Section 2.1 (lines 125–133): `controlAffineStep`, `controlBox`, `controlAffineTrajectory`,
  `IsForwardComplete`.
- Section 2.2 (lines 154–184): `domainSafeSet`, `IsSafeTrajectory`,
  `thm_cbc_controlInvariant`, `thm_cbc_rollout`.
- Section 2.3 (lines 191–255):
  `uncertainCbfLoss`, `thm_cbc_uncertain_disturbance_dependent`, `thm_cbc_uncertain_robust`,
  `rem_cbf_uncertainty_e1_eq`, `rem_cbf_uncertainty_e2_literal_counterexample`,
  `rem_cbf_uncertainty_e2_repaired_eq`, `concaveOn_obstacleCbfLoss`,
  `not_convexOn_obstacleCbfLoss_of_ne_zero`.
- Section 2.4 (lines 298–365):
  `IsRobustControlProgramFeasible`, `IsOptimalSolution`, `violationProb`, `satisfiedProb`,
  `IsEpsLevelSolution`, `IsCCPFeasible`, `IsEpsSafe`.

## Formalization Notes

- `Draft-Safe-RL-Scenario.tex:129` writes `d_t ∈ U ⊂ ℝ^n` where `D ⊂ ℝ^n` is intended.
- `Draft-Safe-RL-Scenario.tex:249–251` (`\label{rem:cbf_uncertainty}`, Example E2) omits
  parentheses around `(‖x_t - x^o_t - d_t‖_2^2 - r_s)` in `(1 - η)(...)`, differing from the true
  loss by `η * r_s` (`rem_cbf_uncertainty_e2_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2309_10251

open MeasureTheory PaperLib Set

/-! ### 1. Control-Affine Discrete-Time Dynamics and Actuator Box (§2.1) -/

section Dynamics

/-- One-step control-affine discrete-time dynamics `x_{t+1} = f(x_t) + g(x_t) u_t + d_t` on
`EuclideanSpace ℝ (Fin n)` with `u_t ∈ EuclideanSpace ℝ (Fin m)`. -/
noncomputable def controlAffineStep {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f x + WithLp.toLp 2 (Matrix.mulVec (g x) u.ofLp) + d

/-- Definitional unfolding of `controlAffineStep`. -/
theorem controlAffineStep_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    controlAffineStep f g =
      fun x u d ↦ f x + WithLp.toLp 2 (Matrix.mulVec (g x) u.ofLp) + d := by
  rfl

/-- Pointwise evaluation of `controlAffineStep`. -/
@[simp, grind =]
theorem controlAffineStep_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) :
    controlAffineStep f g x u d = f x + WithLp.toLp 2 (Matrix.mulVec (g x) u.ofLp) + d := by
  rfl

/-- `controlAffineStep` preserves convex combinations in the control input `u`. -/
theorem controlAffineStep_convex_comb {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    controlAffineStep f g x (a • u₁ + b • u₂) d =
      a • controlAffineStep f g x u₁ d + b • controlAffineStep f g x u₂ d := by
  ext i
  simp only [controlAffineStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  have hdot : (∑ j : Fin m, g x i j * (a * u₁ j + b * u₂ j)) =
      a * (∑ j : Fin m, g x i j * u₁ j) + b * (∑ j : Fin m, g x i j * u₂ j) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring
  calc
    f x i + (∑ j : Fin m, g x i j * (a * u₁ j + b * u₂ j)) + d i
      = (a + b) * f x i +
          (a * (∑ j : Fin m, g x i j * u₁ j) + b * (∑ j : Fin m, g x i j * u₂ j)) +
          (a + b) * d i := by rw [hab, one_mul, one_mul, hdot]
    _ = a * (f x i + (∑ j : Fin m, g x i j * u₁ j) + d i) +
          b * (f x i + (∑ j : Fin m, g x i j * u₂ j) + d i) := by ring

/-- Continuity of `u ↦ controlAffineStep f g x u d` for fixed `x` and `d`. -/
theorem continuous_controlAffineStep_control {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun u ↦ controlAffineStep f g x u d) := by
  have heq : (fun u ↦ controlAffineStep f g x u d) =
      fun u ↦ f x + (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec (g x) u.ofLp) + d := by
    ext u i
    simp [controlAffineStep_apply]
  rw [heq]
  have hlin : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec (g x) u.ofLp)) := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    have hsum : ∀ s : Finset (Fin m),
        Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ ∑ j ∈ s, g x i j * u j) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j s hj ih =>
        have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦ ∑ k ∈ insert j s, g x i k * u k) =
            fun u ↦ g x i j * u j + ∑ k ∈ s, g x i k * u k := by
          ext u
          exact Finset.sum_insert hj
        rw [heq]
        exact (continuous_const.mul (EuclideanSpace.proj j).continuous).add ih
    exact hsum Finset.univ
  exact (continuous_const.add hlin).add continuous_const

/-- Discrete-time rollout trajectory of `controlAffineStep` via `Dynamics.stateRollout`. -/
noncomputable def controlAffineTrajectory {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (d : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ x ud ↦ controlAffineStep f g x ud.1 ud.2) x₀ (fun t ↦ (u t, d t))

/-- Definitional unfolding of `controlAffineTrajectory`. -/
theorem controlAffineTrajectory_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (d : ℕ → EuclideanSpace ℝ (Fin n)) :
    controlAffineTrajectory f g x₀ u d =
      Dynamics.stateRollout (fun _ x ud ↦ controlAffineStep f g x ud.1 ud.2)
        x₀ (fun t ↦ (u t, d t)) := by
  rfl

/-- Initial state of `controlAffineTrajectory`. -/
@[simp, grind =]
theorem controlAffineTrajectory_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (d : ℕ → EuclideanSpace ℝ (Fin n)) :
    controlAffineTrajectory f g x₀ u d 0 = x₀ := by
  rfl

/-- One-step update of `controlAffineTrajectory`. -/
@[simp, grind =]
theorem controlAffineTrajectory_succ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (d : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    controlAffineTrajectory f g x₀ u d (t + 1) =
      controlAffineStep f g (controlAffineTrajectory f g x₀ u d t) (u t) (d t) := by
  rfl

/-- Coordinatewise actuator box constraint set `U = [uₗ, uₕ]` in `EuclideanSpace ℝ (Fin m)`. -/
def controlBox {m : ℕ} (uₗ uₕ : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin m, uₗ i ≤ u i ∧ u i ≤ uₕ i}

/-- Definitional unfolding of `controlBox`. -/
theorem controlBox_def {m : ℕ} (uₗ uₕ : EuclideanSpace ℝ (Fin m)) :
    controlBox uₗ uₕ = {u | ∀ i : Fin m, uₗ i ≤ u i ∧ u i ≤ uₕ i} := by
  rfl

/-- Membership characterization of `controlBox`. -/
@[simp, grind =]
theorem mem_controlBox_iff {m : ℕ} (uₗ uₕ u : EuclideanSpace ℝ (Fin m)) :
    u ∈ controlBox uₗ uₕ ↔ ∀ i : Fin m, uₗ i ≤ u i ∧ u i ≤ uₕ i := Iff.rfl

/-- `controlBox uₗ uₕ` is nonempty iff `uₗ i ≤ uₕ i` for every coordinate `i`. -/
theorem controlBox_nonempty_iff {m : ℕ} (uₗ uₕ : EuclideanSpace ℝ (Fin m)) :
    (controlBox uₗ uₕ).Nonempty ↔ ∀ i : Fin m, uₗ i ≤ uₕ i :=
  ⟨fun ⟨_, hu⟩ i ↦ (hu i).1.trans (hu i).2, fun h ↦ ⟨uₗ, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- `controlBox uₗ uₕ` is convex. -/
theorem convex_controlBox {m : ℕ} (uₗ uₕ : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (controlBox uₗ uₕ) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · calc
      uₗ i = (a + b) * uₗ i := by rw [hab, one_mul]
      _ = a * uₗ i + b * uₗ i := by ring
      _ ≤ a * u₁ i + b * u₂ i :=
        add_le_add (mul_le_mul_of_nonneg_left (hu₁ i).1 ha)
          (mul_le_mul_of_nonneg_left (hu₂ i).1 hb)
  · calc
      a * u₁ i + b * u₂ i ≤ a * uₕ i + b * uₕ i :=
        add_le_add (mul_le_mul_of_nonneg_left (hu₁ i).2 ha)
          (mul_le_mul_of_nonneg_left (hu₂ i).2 hb)
      _ = (a + b) * uₕ i := by ring
      _ = uₕ i := by rw [hab, one_mul]

/-- `controlBox uₗ uₕ` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_controlBox {m : ℕ} (uₗ uₕ : EuclideanSpace ℝ (Fin m)) :
    IsClosed (controlBox uₗ uₕ) := by
  have heq : controlBox uₗ uₕ =
      ⋂ i : Fin m, (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) ⁻¹' Icc (uₗ i) (uₕ i) := by
    ext u
    simp [mem_controlBox_iff, mem_Icc]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- `controlBox uₗ uₕ` is compact in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_controlBox {m : ℕ} (uₗ uₕ : EuclideanSpace ℝ (Fin m)) :
    IsCompact (controlBox uₗ uₕ) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have heq : controlBox uₗ uₕ = e.symm '' (Set.univ.pi fun i : Fin m ↦ Icc (uₗ i) (uₕ i)) := by
    ext u
    simp only [mem_controlBox_iff, mem_image, mem_pi, mem_univ, mem_Icc, true_implies]
    exact ⟨fun hu ↦ ⟨e u, hu, rfl⟩, fun ⟨v, hv, hvu⟩ ↦ by simpa [← hvu, e] using hv⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

/-- Assumption II.1 (forward completeness): trajectories initialized in `X` under admissible
inputs `u ∈ U` and disturbances `d ∈ D` remain inside `X`. -/
def IsForwardComplete {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t) : Prop :=
  ∀ x ∈ X, ∀ u ∈ U, ∀ d ∈ D, step x u d ∈ X

/-- Definitional unfolding of `IsForwardComplete`. -/
theorem isForwardComplete_def {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t) :
    IsForwardComplete step X U D = (∀ x ∈ X, ∀ u ∈ U, ∀ d ∈ D, step x u d ∈ X) := by
  rfl

/-- Characterization of `IsForwardComplete`. -/
@[simp, grind =]
theorem isForwardComplete_iff {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (X : Set X_t) (U : Set U_t) (D : Set D_t) :
    IsForwardComplete step X U D ↔ ∀ x ∈ X, ∀ u ∈ U, ∀ d ∈ D, step x u d ∈ X := Iff.rfl

/-- Forward completeness keeps every discrete rollout trajectory inside `X`. -/
theorem stateRollout_mem_of_isForwardComplete {X_t U_t D_t : Type*}
    {step : X_t → U_t → D_t → X_t} {X : Set X_t} {U : Set U_t} {D : Set D_t}
    (hfc : IsForwardComplete step X U D) {x₀ : X_t} (hx₀ : x₀ ∈ X)
    {u : ℕ → U_t} (hu : ∀ t, u t ∈ U) {d : ℕ → D_t} (hd : ∀ t, d t ∈ D) :
    ∀ t : ℕ, Dynamics.stateRollout (fun _ x ud ↦ step x ud.1 ud.2) x₀ (fun t ↦ (u t, d t)) t ∈ X :=
  fun t ↦ by
    induction t with
    | zero => exact hx₀
    | succ t ih => exact hfc _ ih _ (hu t) _ (hd t)

end Dynamics

/-! ### 2. Safe Sets, Safety, and CBF Theorems (§2.2–2.3) -/

section SafetyAndCBFs

/-- Safe set restricted to state domain `X`: `S = {x ∈ X | hBar x ≥ 0}`. -/
def domainSafeSet {E : Type*} (X : Set E) (hBar : E → ℝ) : Set E :=
  X ∩ Dynamics.safeSet hBar

/-- Definitional unfolding of `domainSafeSet`. -/
theorem domainSafeSet_def {E : Type*} (X : Set E) (hBar : E → ℝ) :
    domainSafeSet X hBar = X ∩ Dynamics.safeSet hBar := by
  rfl

/-- Membership characterization of `domainSafeSet`. -/
@[simp, grind =]
theorem mem_domainSafeSet_iff {E : Type*} (X : Set E) (hBar : E → ℝ) (x : E) :
    x ∈ domainSafeSet X hBar ↔ x ∈ X ∧ 0 ≤ hBar x := Iff.rfl

/-- Inclusion of `domainSafeSet X hBar` in `X`. -/
theorem domainSafeSet_subset {E : Type*} (X : Set E) (hBar : E → ℝ) :
    domainSafeSet X hBar ⊆ X := inter_subset_left

/-- Closedness of `domainSafeSet X hBar` when `X` is closed and `hBar` is continuous. -/
theorem isClosed_domainSafeSet {E : Type*} [TopologicalSpace E] {X : Set E} {hBar : E → ℝ}
    (hX : IsClosed X) (hh : Continuous hBar) :
    IsClosed (domainSafeSet X hBar) :=
  hX.inter (Dynamics.isClosed_safeSet hh)

/-- A trajectory `traj : ℕ → E` is safe with respect to `S` if `traj t ∈ S` for all `t : ℕ`. -/
def IsSafeTrajectory {E : Type*} (S : Set E) (traj : ℕ → E) : Prop :=
  ∀ t : ℕ, traj t ∈ S

/-- Definitional unfolding of `IsSafeTrajectory`. -/
theorem isSafeTrajectory_def {E : Type*} (S : Set E) (traj : ℕ → E) :
    IsSafeTrajectory S traj = (∀ t : ℕ, traj t ∈ S) := by
  rfl

/-- Characterization of `IsSafeTrajectory`. -/
@[simp, grind =]
theorem isSafeTrajectory_iff {E : Type*} (S : Set E) (traj : ℕ → E) :
    IsSafeTrajectory S traj ↔ ∀ t : ℕ, traj t ∈ S := Iff.rfl

/-- **Theorem `\ref{thm:cbc}` (control-invariance form)**: for `η ∈ [0, 1]`, if `hBar` satisfies
`hBar (step x u) - (1 - η) * hBar x ≥ 0` on `domainSafeSet X hBar` and `step` is forward
complete into `X` on `domainSafeSet X hBar × U`, then `domainSafeSet X hBar` is a
`Dynamics.IsControlInvariantSet`. -/
theorem thm_cbc_controlInvariant {X_t U_t : Type*}
    {step : X_t → U_t → X_t} {X : Set X_t} {U : Set U_t} {hBar : X_t → ℝ}
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1)
    (hfc : ∀ x ∈ domainSafeSet X hBar, ∀ u ∈ U, step x u ∈ X)
    (hcbf : ∀ x ∈ domainSafeSet X hBar, ∃ u ∈ U, 0 ≤ hBar (step x u) - (1 - η) * hBar x) :
    Dynamics.IsControlInvariantSet step X U (domainSafeSet X hBar) := by
  refine ⟨domainSafeSet_subset X hBar, fun x hx ↦ ?_⟩
  obtain ⟨u, huU, hineq⟩ := hcbf x hx
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
  have hnext : 0 ≤ hBar (step x u) := by
    have hmul : 0 ≤ (1 - η) * hBar x := mul_nonneg h1η hx.2
    linarith
  exact ⟨u, huU, hfc x hx u huU, hnext⟩

/-- **Theorem `\ref{thm:cbc}` (trajectory rollout form)**: every initial state
`x₀ ∈ domainSafeSet X hBar` admits an admissible control sequence `u : ℕ → U_t` (`∀ t, u t ∈ U`)
keeping `Dynamics.stateRollout` inside `domainSafeSet X hBar` for all `t : ℕ`. -/
theorem thm_cbc_rollout {X_t U_t : Type*}
    {step : X_t → U_t → X_t} {X : Set X_t} {U : Set U_t} {hBar : X_t → ℝ}
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1)
    (hfc : ∀ x ∈ domainSafeSet X hBar, ∀ u ∈ U, step x u ∈ X)
    (hcbf : ∀ x ∈ domainSafeSet X hBar, ∃ u ∈ U, 0 ≤ hBar (step x u) - (1 - η) * hBar x)
    {x₀ : X_t} (hx₀ : x₀ ∈ domainSafeSet X hBar) :
    ∃ u : ℕ → U_t, (∀ t, u t ∈ U) ∧
      IsSafeTrajectory (domainSafeSet X hBar)
        (Dynamics.stateRollout (fun _ ↦ step) x₀ u) := by
  classical
  have hinv := thm_cbc_controlInvariant hη hfc hcbf
  let seq : ℕ → {x : X_t // x ∈ domainSafeSet X hBar} :=
    Nat.rec ⟨x₀, hx₀⟩ fun _ x ↦
      ⟨step x.1 (hinv.exists_step_mem x.2).choose, (hinv.exists_step_mem x.2).choose_spec.2⟩
  let u : ℕ → U_t := fun t ↦ (hinv.exists_step_mem (seq t).2).choose
  have hu_mem : ∀ t : ℕ, u t ∈ U := fun t ↦ (hinv.exists_step_mem (seq t).2).choose_spec.1
  have htraj_eq : ∀ t : ℕ, Dynamics.stateRollout (fun _ ↦ step) x₀ u t = (seq t).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [Dynamics.stateRollout_succ, ih, seq, u]
  exact ⟨u, hu_mem, fun t ↦ by rw [htraj_eq t]; exact (seq t).2⟩

/-- Uncertain CBF loss `L(x, u, d) := -(hBar (step x u d) - hBar x) - η * hBar x`. -/
def uncertainCbfLoss {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (hBar : X_t → ℝ) (η : ℝ)
    (x : X_t) (u : U_t) (d : D_t) : ℝ :=
  -(hBar (step x u d) - hBar x) - η * hBar x

/-- Definitional unfolding of `uncertainCbfLoss`. -/
theorem uncertainCbfLoss_def {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (hBar : X_t → ℝ) (η : ℝ) :
    uncertainCbfLoss step hBar η =
      fun x u d ↦ -(hBar (step x u d) - hBar x) - η * hBar x := by
  rfl

/-- Pointwise evaluation of `uncertainCbfLoss`. -/
@[simp, grind =]
theorem uncertainCbfLoss_apply {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (hBar : X_t → ℝ) (η : ℝ)
    (x : X_t) (u : U_t) (d : D_t) :
    uncertainCbfLoss step hBar η x u d =
      -(hBar (step x u d) - hBar x) - η * hBar x := by
  rfl

/-- Simplified algebraic form `L(x, u, d) = -hBar (step x u d) + (1 - η) * hBar x`. -/
theorem uncertainCbfLoss_eq_add_mul {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (hBar : X_t → ℝ) (η : ℝ)
    (x : X_t) (u : U_t) (d : D_t) :
    uncertainCbfLoss step hBar η x u d = -hBar (step x u d) + (1 - η) * hBar x := by
  rw [uncertainCbfLoss_apply]
  ring

/-- Inequality equivalence `uncertainCbfLoss ≤ 0 ↔ (1 - η) * hBar x ≤ hBar (step x u d)`. -/
theorem uncertainCbfLoss_le_zero_iff {X_t U_t D_t : Type*}
    (step : X_t → U_t → D_t → X_t) (hBar : X_t → ℝ) (η : ℝ)
    (x : X_t) (u : U_t) (d : D_t) :
    uncertainCbfLoss step hBar η x u d ≤ 0 ↔ (1 - η) * hBar x ≤ hBar (step x u d) := by
  rw [uncertainCbfLoss_eq_add_mul]
  constructor <;> intro h <;> linarith

/-- **Theorem `\ref{thm:cbc_uncertain}` (disturbance-dependent quantifier order)**: matching the
literal quantifier order of `Draft-Safe-RL-Scenario.tex:192`, if for all `x ∈ domainSafeSet X hBar`
and all `d ∈ D` there exist `u ∈ U` and `η ∈ (0, 1]` with `uncertainCbfLoss step hBar η x u d ≤ 0`,
and `step` is forward complete into `X`, then every `x₀ ∈ domainSafeSet X hBar` and admissible
disturbance sequence `d : ℕ → D_t` admits an admissible control sequence `u : ℕ → U_t` keeping the
rolled-out trajectory safe for all `t : ℕ`. -/
theorem thm_cbc_uncertain_disturbance_dependent {X_t U_t D_t : Type*}
    {step : X_t → U_t → D_t → X_t} {X : Set X_t} {U : Set U_t} {D : Set D_t} {hBar : X_t → ℝ}
    (hfc : ∀ x ∈ domainSafeSet X hBar, ∀ u ∈ U, ∀ d ∈ D, step x u d ∈ X)
    (hcbf : ∀ x ∈ domainSafeSet X hBar, ∀ d ∈ D,
      ∃ u ∈ U, ∃ η ∈ Ioc (0 : ℝ) 1, uncertainCbfLoss step hBar η x u d ≤ 0)
    {x₀ : X_t} (hx₀ : x₀ ∈ domainSafeSet X hBar)
    {d : ℕ → D_t} (hd : ∀ t, d t ∈ D) :
    ∃ u : ℕ → U_t, (∀ t, u t ∈ U) ∧
      IsSafeTrajectory (domainSafeSet X hBar)
        (Dynamics.stateRollout (fun _ x ud ↦ step x ud.1 ud.2) x₀ (fun t ↦ (u t, d t))) := by
  classical
  have hstep_safe : ∀ x ∈ domainSafeSet X hBar, ∀ d₀ ∈ D,
      ∃ u₀ ∈ U, step x u₀ d₀ ∈ domainSafeSet X hBar := by
    intro x hx d₀ hd₀
    obtain ⟨u₀, hu₀, η, hη, hineq⟩ := hcbf x hx d₀ hd₀
    rw [uncertainCbfLoss_le_zero_iff] at hineq
    have hmul : 0 ≤ (1 - η) * hBar x := mul_nonneg (sub_nonneg.mpr hη.2) hx.2
    exact ⟨u₀, hu₀, hfc x hx u₀ hu₀ d₀ hd₀, hmul.trans hineq⟩
  let seq : ℕ → {x : X_t // x ∈ domainSafeSet X hBar} :=
    Nat.rec ⟨x₀, hx₀⟩ fun t x ↦
      ⟨step x.1 (hstep_safe x.1 x.2 (d t) (hd t)).choose (d t),
        (hstep_safe x.1 x.2 (d t) (hd t)).choose_spec.2⟩
  let u : ℕ → U_t := fun t ↦ (hstep_safe (seq t).1 (seq t).2 (d t) (hd t)).choose
  have hu_mem : ∀ t : ℕ, u t ∈ U := fun t ↦
    (hstep_safe (seq t).1 (seq t).2 (d t) (hd t)).choose_spec.1
  have htraj_eq : ∀ t : ℕ,
      Dynamics.stateRollout (fun _ x ud ↦ step x ud.1 ud.2) x₀ (fun k ↦ (u k, d k)) t =
        (seq t).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [Dynamics.stateRollout_succ, ih, seq, u]
  exact ⟨u, hu_mem, fun t ↦ by rw [htraj_eq t]; exact (seq t).2⟩

/-- Specialization of `thm_cbc_uncertain_disturbance_dependent` to `controlAffineTrajectory`,
`controlBox`, and forward completeness (`IsForwardComplete`). -/
theorem thm_cbc_uncertain_controlAffine {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X D : Set (EuclideanSpace ℝ (Fin n))} {uₗ uₕ : EuclideanSpace ℝ (Fin m)}
    {hBar : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfc : IsForwardComplete (controlAffineStep f g) X (controlBox uₗ uₕ) D)
    (hcbf : ∀ x ∈ domainSafeSet X hBar, ∀ d ∈ D,
      ∃ u ∈ controlBox uₗ uₕ, ∃ η ∈ Ioc (0 : ℝ) 1,
        uncertainCbfLoss (controlAffineStep f g) hBar η x u d ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ domainSafeSet X hBar)
    {d : ℕ → EuclideanSpace ℝ (Fin n)} (hd : ∀ t, d t ∈ D) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin m), (∀ t, u t ∈ controlBox uₗ uₕ) ∧
      IsSafeTrajectory (domainSafeSet X hBar) (controlAffineTrajectory f g x₀ u d) :=
  thm_cbc_uncertain_disturbance_dependent
    (fun x hx u hu d₀ hd₀ ↦ hfc x (domainSafeSet_subset X hBar hx) u hu d₀ hd₀)
    hcbf hx₀ hd

/-- **Theorem `\ref{thm:cbc_uncertain}` (robust control-invariance form)**: when `u ∈ U` and
`η ∈ (0, 1]` hold uniformly over `d ∈ D` (matching `RCP^t`), `domainSafeSet X hBar` is a
`Dynamics.IsRobustControlInvariantSet`. -/
theorem thm_cbc_uncertain_robust {X_t U_t D_t : Type*}
    {step : X_t → U_t → D_t → X_t} {X : Set X_t} {U : Set U_t} {D : Set D_t} {hBar : X_t → ℝ}
    (hfc : ∀ x ∈ domainSafeSet X hBar, ∀ u ∈ U, ∀ d ∈ D, step x u d ∈ X)
    (hcbf : ∀ x ∈ domainSafeSet X hBar,
      ∃ u ∈ U, ∃ η ∈ Ioc (0 : ℝ) 1, ∀ d ∈ D, uncertainCbfLoss step hBar η x u d ≤ 0) :
    Dynamics.IsRobustControlInvariantSet step X U D (domainSafeSet X hBar) := by
  refine ⟨domainSafeSet_subset X hBar, fun x hx ↦ ?_⟩
  obtain ⟨u, hu, η, hη, hineq⟩ := hcbf x hx
  refine ⟨u, hu, fun d hd ↦ ⟨hfc x hx u hu d hd, ?_⟩⟩
  have hle := (uncertainCbfLoss_le_zero_iff step hBar η x u d).mp (hineq d hd)
  exact (mul_nonneg (sub_nonneg.mpr hη.2) hx.2).trans hle

/-- Non-vacuity witness for `thm_cbc_uncertain_robust` on `EuclideanSpace ℝ (Fin 2)` using a
`ContDiff ℝ 1` affine barrier `hBar(x) = x 0` and bounded disturbances `‖d‖ ≤ 1`. -/
theorem thm_cbc_uncertain_nonvacuous :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let step := controlAffineStep f g
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      controlBox (WithLp.toLp 2 ![-2, -2]) (WithLp.toLp 2 ![2, 2])
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let hBar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    ContDiff ℝ 1 hBar ∧
      IsForwardComplete step X U D ∧
      Dynamics.IsRobustControlInvariantSet step X U D (domainSafeSet X hBar) := by
  intro f g step X U D hBar
  have hh : ContDiff ℝ 1 hBar :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hfc : IsForwardComplete step X U D := fun _ _ _ _ _ _ ↦ trivial
  have hrob : Dynamics.IsRobustControlInvariantSet step X U D (domainSafeSet X hBar) := by
    refine thm_cbc_uncertain_robust (fun _ _ _ _ _ _ ↦ trivial) fun x _ ↦ ?_
    refine ⟨WithLp.toLp 2 ![1, 0], fun i ↦ by fin_cases i <;> norm_num, 1,
      ⟨zero_lt_one, le_rfl⟩, fun d hd ↦ ?_⟩
    rw [uncertainCbfLoss_le_zero_iff, sub_self, zero_mul]
    have hd_abs : |d 0| ≤ 1 := by
      have hnorm : ‖d‖ ≤ 1 := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hd
      exact (PiLp.norm_apply_le d 0).trans (by simpa using hnorm)
    have hd0 : -1 ≤ d 0 := (abs_le.mp hd_abs).1
    have hstep0 : step x (WithLp.toLp 2 ![1, 0]) d 0 = 1 + d 0 := by
      simp [step, f, g, Matrix.one_mulVec]
    dsimp only [hBar]
    rw [hstep0]
    linarith
  exact ⟨hh, hfc, hrob⟩

end SafetyAndCBFs

/-! ### 3. Remark `rem:cbf_uncertainty`: Examples E1, E2, Erratum, and Concavity -/

section ExamplesE1E2

/-- Affine control barrier function `hBar(x) = ⟪p, x⟫ + q` (`Example E1`,
`Draft-Safe-RL-Scenario.tex:233–236`). -/
noncomputable def affineCbf {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ p x + q

/-- Definitional unfolding of `affineCbf`. -/
theorem affineCbf_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    affineCbf p q = fun x ↦ inner ℝ p x + q := by
  rfl

/-- Pointwise evaluation of `affineCbf`. -/
@[simp, grind =]
theorem affineCbf_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    affineCbf p q x = inner ℝ p x + q := by
  rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `affineCbf p q`. -/
theorem contDiff_affineCbf {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    ContDiff ℝ ⊤ (affineCbf p q) := by
  have h : affineCbf p q = fun x ↦ (innerSL ℝ p) x + q := by
    ext x
    simp [affineCbf_apply]
  rw [h]
  exact (innerSL ℝ p).contDiff.add contDiff_const

/-- **Remark `\ref{rem:cbf_uncertainty}`, Example E1**: exact identity for `uncertainCbfLoss`
along `controlAffineStep` with `affineCbf p q`. -/
theorem rem_cbf_uncertainty_e1_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (q η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) :
    uncertainCbfLoss (controlAffineStep f g) (affineCbf p q) η x u d =
      -(inner ℝ p (controlAffineStep f g x u d) + q) + (1 - η) * (inner ℝ p x + q) := by
  rw [uncertainCbfLoss_eq_add_mul, affineCbf_apply, affineCbf_apply]

/-- Obstacle avoidance barrier function `hBar(x) = ‖x - x_obs‖^2 - r_s` (`Example E2`,
`Draft-Safe-RL-Scenario.tex:244`). -/
noncomputable def obstacleCbf {n : ℕ}
    (x_obs : EuclideanSpace ℝ (Fin n)) (r_s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - x_obs‖ ^ 2 - r_s

/-- Definitional unfolding of `obstacleCbf`. -/
theorem obstacleCbf_def {n : ℕ} (x_obs : EuclideanSpace ℝ (Fin n)) (r_s : ℝ) :
    obstacleCbf x_obs r_s = fun x ↦ ‖x - x_obs‖ ^ 2 - r_s := by
  rfl

/-- Pointwise evaluation of `obstacleCbf`. -/
@[simp, grind =]
theorem obstacleCbf_apply {n : ℕ} (x_obs : EuclideanSpace ℝ (Fin n)) (r_s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    obstacleCbf x_obs r_s x = ‖x - x_obs‖ ^ 2 - r_s := by
  rfl

/-- Literal expression printed in `Draft-Safe-RL-Scenario.tex:249–251` (Example E2), which
omits parentheses around `(‖x_t - x^o_t - d_t‖^2 - r_s)`. -/
noncomputable def obstacleCbfLossLiteral {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(‖controlAffineStep f g x u 0 - x_o - d‖ ^ 2 - r_s) +
    (1 - η) * ‖x - x_o - d‖ ^ 2 - r_s

/-- Definitional unfolding of `obstacleCbfLossLiteral`. -/
theorem obstacleCbfLossLiteral_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ) :
    obstacleCbfLossLiteral f g x_o r_s η = fun x u d ↦
      -(‖controlAffineStep f g x u 0 - x_o - d‖ ^ 2 - r_s) +
        (1 - η) * ‖x - x_o - d‖ ^ 2 - r_s := by
  rfl

/-- Pointwise evaluation of `obstacleCbfLossLiteral`. -/
@[simp, grind =]
theorem obstacleCbfLossLiteral_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) :
    obstacleCbfLossLiteral f g x_o r_s η x u d =
      -(‖controlAffineStep f g x u 0 - x_o - d‖ ^ 2 - r_s) +
        (1 - η) * ‖x - x_o - d‖ ^ 2 - r_s := by
  rfl

/-- Repaired E2 expression with missing parentheses restored around
`(‖x_t - x^o_t - d_t‖^2 - r_s)`. -/
noncomputable def obstacleCbfLossRepaired {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(‖controlAffineStep f g x u 0 - x_o - d‖ ^ 2 - r_s) +
    (1 - η) * (‖x - x_o - d‖ ^ 2 - r_s)

/-- Definitional unfolding of `obstacleCbfLossRepaired`. -/
theorem obstacleCbfLossRepaired_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ) :
    obstacleCbfLossRepaired f g x_o r_s η = fun x u d ↦
      -(‖controlAffineStep f g x u 0 - x_o - d‖ ^ 2 - r_s) +
        (1 - η) * (‖x - x_o - d‖ ^ 2 - r_s) := by
  rfl

/-- Pointwise evaluation of `obstacleCbfLossRepaired`. -/
@[simp, grind =]
theorem obstacleCbfLossRepaired_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) :
    obstacleCbfLossRepaired f g x_o r_s η x u d =
      -(‖controlAffineStep f g x u 0 - x_o - d‖ ^ 2 - r_s) +
        (1 - η) * (‖x - x_o - d‖ ^ 2 - r_s) := by
  rfl

/-- Repaired E2 loss equals the exact `uncertainCbfLoss` for stationary obstacle `x_obs = x_o + d`
and deterministic state update `step x u _ = controlAffineStep f g x u 0`. -/
theorem rem_cbf_uncertainty_e2_repaired_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) :
    uncertainCbfLoss (fun y v _ ↦ controlAffineStep f g y v 0)
        (obstacleCbf (x_o + d) r_s) η x u d =
      obstacleCbfLossRepaired f g x_o r_s η x u d := by
  have h1 : controlAffineStep f g x u 0 - (x_o + d) = controlAffineStep f g x u 0 - x_o - d := by
    abel
  have h2 : x - (x_o + d) = x - x_o - d := by abel
  simp only [uncertainCbfLoss_eq_add_mul, obstacleCbf_apply, obstacleCbfLossRepaired_apply, h1, h2]

/-- Exact algebraic discrepancy `obstacleCbfLossLiteral - obstacleCbfLossRepaired = -(η * r_s)`. -/
theorem rem_cbf_uncertainty_e2_literal_sub_repaired {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) :
    obstacleCbfLossLiteral f g x_o r_s η x u d -
        obstacleCbfLossRepaired f g x_o r_s η x u d = -(η * r_s) := by
  simp only [obstacleCbfLossLiteral_apply, obstacleCbfLossRepaired_apply]
  ring

/-- Counterexample to the literal Example E2 expression (`Draft-Safe-RL-Scenario.tex:249–251`):
at `η = 1`, `r_s = 1` on `EuclideanSpace ℝ (Fin 2)` with `f = 0`, `g = 0`, `x = 0`, `u = 0`,
`x_o = 0`, `d = 0`, the true uncertain CBF loss is `1` while `obstacleCbfLossLiteral` is `0`. -/
theorem rem_cbf_uncertainty_e2_literal_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    uncertainCbfLoss (fun y v _ ↦ controlAffineStep f g y v 0)
        (obstacleCbf (x₀ + 0) 1) 1 x₀ 0 0 = 1 ∧
      obstacleCbfLossLiteral f g x₀ 1 1 x₀ 0 0 = 0 ∧
      obstacleCbfLossLiteral f g x₀ 1 1 x₀ 0 0 ≠
        uncertainCbfLoss (fun y v _ ↦ controlAffineStep f g y v 0)
          (obstacleCbf (x₀ + 0) 1) 1 x₀ 0 0 := by
  simp [uncertainCbfLoss_apply, obstacleCbf_apply, obstacleCbfLossLiteral_apply,
    controlAffineStep_apply]

/-- **Remark III.5 (`\label{rem:convex}`, `Draft-Safe-RL-Scenario.tex:449–452`) & Appendix
(`Draft-Safe-RL-Scenario.tex:828–829`)**: `obstacleCbfLossRepaired` is concave in the control
input `u`. -/
theorem concaveOn_obstacleCbfLoss {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (fun u ↦ obstacleCbfLossRepaired f g x_o r_s η x u d) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  set w₁ : EuclideanSpace ℝ (Fin n) := controlAffineStep f g x u₁ 0 - x_o - d
  set w₂ : EuclideanSpace ℝ (Fin n) := controlAffineStep f g x u₂ 0 - x_o - d
  have hcomb : controlAffineStep f g x (a • u₁ + b • u₂) 0 - x_o - d = a • w₁ + b • w₂ := by
    rw [controlAffineStep_convex_comb f g x u₁ u₂ 0 hab]
    have hsplit : a • controlAffineStep f g x u₁ 0 + b • controlAffineStep f g x u₂ 0 -
        (x_o + d) = a • (controlAffineStep f g x u₁ 0 - (x_o + d)) +
          b • (controlAffineStep f g x u₂ 0 - (x_o + d)) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        a * controlAffineStep f g x u₁ 0 i + b * controlAffineStep f g x u₂ 0 i -
            (x_o i + d i)
          = a * controlAffineStep f g x u₁ 0 i + b * controlAffineStep f g x u₂ 0 i -
              (a + b) * (x_o i + d i) := by rw [hab, one_mul]
        _ = a * (controlAffineStep f g x u₁ 0 i - (x_o i + d i)) +
              b * (controlAffineStep f g x u₂ 0 i - (x_o i + d i)) := by ring
    simpa only [w₁, w₂, sub_sub] using hsplit
  have hnorm_conv : ‖a • w₁ + b • w₂‖ ^ 2 ≤ a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 := by
    have hdiff_nonneg : 0 ≤ a * b * ‖w₁ - w₂‖ ^ 2 := by positivity
    have hid : a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 - ‖a • w₁ + b • w₂‖ ^ 2 =
        a * b * ‖w₁ - w₂‖ ^ 2 := by
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      have hsq1 : ‖a • w₁ + b • w₂‖ ^ 2 =
          a ^ 2 * ‖w₁‖ ^ 2 + 2 * a * b * inner ℝ w₁ w₂ + b ^ 2 * ‖w₂‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        ring
      have hsq2 : ‖w₁ - w₂‖ ^ 2 = ‖w₁‖ ^ 2 - 2 * inner ℝ w₁ w₂ + ‖w₂‖ ^ 2 := by
        rw [norm_sub_sq_real]
      rw [hsq1, hsq2, hb_eq]
      ring
    linarith
  have hnorm_neg : a * (-‖w₁‖ ^ 2) + b * (-‖w₂‖ ^ 2) ≤ -‖a • w₁ + b • w₂‖ ^ 2 := by
    linarith
  set C₀ : ℝ := r_s + (1 - η) * (‖x - x_o - d‖ ^ 2 - r_s)
  have heq_form : ∀ w : EuclideanSpace ℝ (Fin n),
      -(‖w‖ ^ 2 - r_s) + (1 - η) * (‖x - x_o - d‖ ^ 2 - r_s) = -‖w‖ ^ 2 + C₀ := fun w ↦ by
    dsimp only [C₀]; ring
  have hC₀ : a * C₀ + b * C₀ = C₀ := by
    calc
      a * C₀ + b * C₀ = (a + b) * C₀ := by ring
      _ = C₀ := by rw [hab, one_mul]
  simp only [obstacleCbfLossRepaired_apply, smul_eq_mul, hcomb]
  rw [heq_form (a • w₁ + b • w₂), heq_form w₁, heq_form w₂]
  linarith

/-- Whenever `Matrix.mulVec (g x) v.ofLp ≠ 0`, `obstacleCbfLossRepaired` is strictly concave along
`v` and hence fails `ConvexOn ℝ Set.univ` (confirming Remark `\ref{rem:convex}`). -/
theorem not_convexOn_obstacleCbfLoss_of_ne_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x_o : EuclideanSpace ℝ (Fin n)) (r_s η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin m)} (hv : Matrix.mulVec (g x) v.ofLp ≠ 0) :
    ¬ ConvexOn ℝ Set.univ (fun u ↦ obstacleCbfLossRepaired f g x_o r_s η x u d) := by
  intro hconv
  have hineq := hconv.2 (mem_univ (0 : EuclideanSpace ℝ (Fin m))) (mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, smul_zero, zero_add] at hineq
  have hmid : controlAffineStep f g x ((1 / 2 : ℝ) • v) 0 - x_o - d =
      (1 / 2 : ℝ) • (controlAffineStep f g x 0 0 - x_o - d) +
        (1 / 2 : ℝ) • (controlAffineStep f g x v 0 - x_o - d) := by
    have hcomb := controlAffineStep_convex_comb f g x (0 : EuclideanSpace ℝ (Fin m)) v 0
      (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
    rw [smul_zero, zero_add] at hcomb
    rw [hcomb]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  set w₀ : EuclideanSpace ℝ (Fin n) := controlAffineStep f g x 0 0 - x_o - d
  set w₁ : EuclideanSpace ℝ (Fin n) := controlAffineStep f g x v 0 - x_o - d
  have hdiff : w₁ - w₀ = WithLp.toLp 2 (Matrix.mulVec (g x) v.ofLp) := by
    ext i
    simp [w₁, w₀, controlAffineStep_apply]
  have hdiff_pos : 0 < ‖w₁ - w₀‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    intro h0
    apply hv
    ext i
    have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (hdiff.symm.trans h0)
    simpa using hi
  have hid : ‖(1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁‖ ^ 2 + (1 / 4 : ℝ) * ‖w₁ - w₀‖ ^ 2 =
      (1 / 2 : ℝ) * ‖w₀‖ ^ 2 + (1 / 2 : ℝ) * ‖w₁‖ ^ 2 := by
    have hnorm1 : ‖(1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁‖ ^ 2 =
        (1 / 4 : ℝ) * ‖w₀‖ ^ 2 + (1 / 2 : ℝ) * inner ℝ w₀ w₁ + (1 / 4 : ℝ) * ‖w₁‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hnorm2 : ‖w₁ - w₀‖ ^ 2 = ‖w₁‖ ^ 2 - 2 * inner ℝ w₁ w₀ + ‖w₀‖ ^ 2 :=
      norm_sub_sq_real w₁ w₀
    rw [hnorm1, hnorm2, real_inner_comm w₁ w₀]
    ring
  simp only [obstacleCbfLossRepaired_apply] at hineq
  rw [hmid] at hineq
  change -(‖(1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁‖ ^ 2 - r_s) +
      (1 - η) * (‖x - x_o - d‖ ^ 2 - r_s) ≤
    1 / 2 * (-(‖w₀‖ ^ 2 - r_s) + (1 - η) * (‖x - x_o - d‖ ^ 2 - r_s)) +
      1 / 2 * (-(‖w₁‖ ^ 2 - r_s) + (1 - η) * (‖x - x_o - d‖ ^ 2 - r_s)) at hineq
  linarith

end ExamplesE1E2

/-! ### 4. Robust, Chance-Constrained, and Risk-Tunable Control Design Definitions (§2.4) -/

section ControlDesignDefs

/-- Feasibility predicate for the robust control program `RCP^t`:
`u ∈ U` and `∀ d ∈ D, L u d ≤ 0`. -/
def IsRobustControlProgramFeasible {U_t D_t : Type*}
    (U : Set U_t) (D : Set D_t) (L : U_t → D_t → ℝ) (u : U_t) : Prop :=
  u ∈ U ∧ ∀ d ∈ D, L u d ≤ 0

/-- Definitional unfolding of `IsRobustControlProgramFeasible`. -/
theorem isRobustControlProgramFeasible_def {U_t D_t : Type*}
    (U : Set U_t) (D : Set D_t) (L : U_t → D_t → ℝ) (u : U_t) :
    IsRobustControlProgramFeasible U D L u = (u ∈ U ∧ ∀ d ∈ D, L u d ≤ 0) := by
  rfl

/-- Characterization of `IsRobustControlProgramFeasible`. -/
@[simp, grind =]
theorem isRobustControlProgramFeasible_iff {U_t D_t : Type*}
    (U : Set U_t) (D : Set D_t) (L : U_t → D_t → ℝ) (u : U_t) :
    IsRobustControlProgramFeasible U D L u ↔ u ∈ U ∧ ∀ d ∈ D, L u d ≤ 0 := Iff.rfl

/-- Optimal solution predicate for minimizing `C` over feasible set `F`:
`uStar ∈ F ∧ IsMinOn C F uStar`. -/
def IsOptimalSolution {U_t : Type*} (C : U_t → ℝ) (F : Set U_t) (uStar : U_t) : Prop :=
  uStar ∈ F ∧ IsMinOn C F uStar

/-- Definitional unfolding of `IsOptimalSolution`. -/
theorem isOptimalSolution_def {U_t : Type*} (C : U_t → ℝ) (F : Set U_t) (uStar : U_t) :
    IsOptimalSolution C F uStar = (uStar ∈ F ∧ IsMinOn C F uStar) := by
  rfl

/-- Characterization of `IsOptimalSolution`. -/
@[simp, grind =]
theorem isOptimalSolution_iff {U_t : Type*} (C : U_t → ℝ) (F : Set U_t) (uStar : U_t) :
    IsOptimalSolution C F uStar ↔ uStar ∈ F ∧ IsMinOn C F uStar := Iff.rfl

/-- Bridge connecting `IsRobustControlProgramFeasible` to
`Optimization.SemiInfiniteProgram.IsFeasible`. -/
theorem isRobustControlProgramFeasible_iff_semiInfinite {U_t D_t : Type*}
    (U : Set U_t) (D : Set D_t) (C : U_t → ℝ) (L : U_t → D_t → ℝ) (u : U_t) :
    IsRobustControlProgramFeasible U D L u ↔
      (Optimization.SemiInfiniteProgram.mk U D C L).IsFeasible u := by
  rw [Optimization.SemiInfiniteProgram.isFeasible_iff,
    Optimization.SemiInfiniteProgram.mem_feasibleSet_iff]
  rfl

/-- Bridge connecting `IsOptimalSolution` on `{u | IsRobustControlProgramFeasible U D L u}`
to `Optimization.SemiInfiniteProgram.IsOptimal`. -/
theorem isOptimalSolution_rcp_iff_semiInfinite {U_t D_t : Type*}
    (U : Set U_t) (D : Set D_t) (C : U_t → ℝ) (L : U_t → D_t → ℝ) (uStar : U_t) :
    IsOptimalSolution C {u | IsRobustControlProgramFeasible U D L u} uStar ↔
      (Optimization.SemiInfiniteProgram.mk U D C L).IsOptimal uStar := by
  have hfeas : {u | IsRobustControlProgramFeasible U D L u} =
      (Optimization.SemiInfiniteProgram.mk U D C L).feasibleSet := by
    ext u
    rw [Optimization.SemiInfiniteProgram.mem_feasibleSet_iff]
    rfl
  rw [Optimization.SemiInfiniteProgram.isOptimal_iff, ← hfeas]
  rfl

/-- Violation probability `V(u) := P.real {d ∈ D | 0 < L u d}`
(`Draft-Safe-RL-Scenario.tex:337`). -/
noncomputable def violationProb {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ) (u : U_t) : ℝ :=
  P.real {d ∈ D | 0 < L u d}

/-- Definitional unfolding of `violationProb`. -/
theorem violationProb_def {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ) (u : U_t) :
    violationProb P D L u = P.real {d ∈ D | 0 < L u d} := by
  rfl

/-- Satisfaction probability `P.real {d ∈ D | L u d ≤ 0}`. -/
noncomputable def satisfiedProb {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ) (u : U_t) : ℝ :=
  P.real {d ∈ D | L u d ≤ 0}

/-- Definitional unfolding of `satisfiedProb`. -/
theorem satisfiedProb_def {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ) (u : U_t) :
    satisfiedProb P D L u = P.real {d ∈ D | L u d ≤ 0} := by
  rfl

/-- On `D = Set.univ`, `violationProb P Set.univ L u + satisfiedProb P Set.univ L u = 1` when `P`
is a probability measure and `L u` is measurable. -/
theorem violationProb_add_satisfiedProb_univ {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) [IsProbabilityMeasure P] (L : U_t → D_t → ℝ) (u : U_t)
    (hL : Measurable (L u)) :
    violationProb P Set.univ L u + satisfiedProb P Set.univ L u = 1 := by
  rw [violationProb_def, satisfiedProb_def]
  have hcompl : {d ∈ (Set.univ : Set D_t) | 0 < L u d} =
      ({d ∈ (Set.univ : Set D_t) | L u d ≤ 0})ᶜ := by
    ext d
    simp
  have hmeas : MeasurableSet {d ∈ (Set.univ : Set D_t) | L u d ≤ 0} :=
    MeasurableSet.univ.inter (measurableSet_le hL measurable_const)
  rw [hcompl, add_comm]
  simpa [probReal_univ] using measureReal_add_measureReal_compl (μ := P) hmeas

/-- Bridge connecting `satisfiedProb` to `ChanceConstrained.IsMeasureJCCFeasible` from
`PaperLib`. -/
theorem isMeasureJCCFeasible_iff_satisfiedProb {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (L : U_t → D_t → ℝ) (ε : ℝ) (u : U_t) :
    ChanceConstrained.IsMeasureJCCFeasible P (fun (_ : Fin 1) v d ↦ L v d) ε u ↔
      1 - ε ≤ satisfiedProb P Set.univ L u := by
  rw [ChanceConstrained.isMeasureJCCFeasible_fin_one_iff, satisfiedProb_def]
  simp

/-- `u ∈ U` is an `ε`-level solution if `V(u) ≤ ε` (`Draft-Safe-RL-Scenario.tex:344–347`). -/
def IsEpsLevelSolution {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ)
    (ε : ℝ) (U : Set U_t) (u : U_t) : Prop :=
  u ∈ U ∧ violationProb P D L u ≤ ε

/-- Definitional unfolding of `IsEpsLevelSolution`. -/
theorem isEpsLevelSolution_def {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ)
    (ε : ℝ) (U : Set U_t) (u : U_t) :
    IsEpsLevelSolution P D L ε U u = (u ∈ U ∧ violationProb P D L u ≤ ε) := by
  rfl

/-- Characterization of `IsEpsLevelSolution`. -/
@[simp, grind =]
theorem isEpsLevelSolution_iff {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ)
    (ε : ℝ) (U : Set U_t) (u : U_t) :
    IsEpsLevelSolution P D L ε U u ↔ u ∈ U ∧ violationProb P D L u ≤ ε := Iff.rfl

/-- Feasibility predicate for `CCP^t(ε)`: `u ∈ U` and `1 - ε < P.real {d ∈ D | L u d ≤ 0}`
(`Draft-Safe-RL-Scenario.tex:355–361`). -/
def IsCCPFeasible {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ)
    (ε : ℝ) (U : Set U_t) (u : U_t) : Prop :=
  u ∈ U ∧ 1 - ε < satisfiedProb P D L u

/-- Definitional unfolding of `IsCCPFeasible`. -/
theorem isCCPFeasible_def {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ)
    (ε : ℝ) (U : Set U_t) (u : U_t) :
    IsCCPFeasible P D L ε U u = (u ∈ U ∧ 1 - ε < satisfiedProb P D L u) := by
  rfl

/-- Characterization of `IsCCPFeasible`. -/
@[simp, grind =]
theorem isCCPFeasible_iff {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ)
    (ε : ℝ) (U : Set U_t) (u : U_t) :
    IsCCPFeasible P D L ε U u ↔ u ∈ U ∧ 1 - ε < satisfiedProb P D L u := Iff.rfl

/-- When `P` is a probability measure and `L u` is measurable on `D = Set.univ`, `CCP^t(ε)`
feasibility implies `ε`-level solution (`V(u) < ε ≤ ε`). -/
theorem IsCCPFeasible.isEpsLevelSolution {U_t D_t : Type*} [MeasurableSpace D_t]
    {P : Measure D_t} [IsProbabilityMeasure P] {L : U_t → D_t → ℝ}
    {ε : ℝ} {U : Set U_t} {u : U_t} (hccp : IsCCPFeasible P Set.univ L ε U u)
    (hL : Measurable (L u)) :
    IsEpsLevelSolution P Set.univ L ε U u := by
  have hsum := violationProb_add_satisfiedProb_univ P L u hL
  refine ⟨hccp.1, ?_⟩
  linarith [hccp.2]

/-- Definition `\ref{def:epsilon-safe}` (`\epsilon`-safety, `Draft-Safe-RL-Scenario.tex:363–365`):
for all `d ∈ D`, there exists `u ∈ U` solving `CCP^t(ε)`. -/
def IsEpsSafe {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (U : Set U_t)
    (C : U_t → ℝ) (L : U_t → D_t → ℝ) (ε : ℝ) : Prop :=
  ∀ d ∈ D, ∃ u, IsOptimalSolution C {v | IsCCPFeasible P D L ε U v} u

/-- Definitional unfolding of `IsEpsSafe`. -/
theorem isEpsSafe_def {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (U : Set U_t)
    (C : U_t → ℝ) (L : U_t → D_t → ℝ) (ε : ℝ) :
    IsEpsSafe P D U C L ε =
      (∀ d ∈ D, ∃ u, IsOptimalSolution C {v | IsCCPFeasible P D L ε U v} u) := by
  rfl

/-- Characterization of `IsEpsSafe`. -/
@[simp, grind =]
theorem isEpsSafe_iff {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (U : Set U_t)
    (C : U_t → ℝ) (L : U_t → D_t → ℝ) (ε : ℝ) :
    IsEpsSafe P D U C L ε ↔
      ∀ d ∈ D, ∃ u, IsOptimalSolution C {v | IsCCPFeasible P D L ε U v} u := Iff.rfl

end ControlDesignDefs

end Papers.arxiv_2309_10251
