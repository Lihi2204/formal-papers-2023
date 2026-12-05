module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Bai, Yujie Wang, Xiaogang Xiong,
   Mikhail Svinin, "Safe Adaptive Multi-Agent Coverage Control", arXiv:2306.05187,
   https://arxiv.org/abs/2306.05187. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05187.Preliminaries
public import Papers.arxiv_2306_05187.Projection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone

/-!
# Safe Adaptive Control Barrier Function Controller

Formalization of the safe adaptive control barrier function (CBF) controller design for
multi-agent systems subject to unknown actuator effectiveness loss and time-varying disturbances
under standard Lean axioms:

1. **Actuator Fault Shifted Parameterization**: `thetaBar`, `thetaStar`, nonnegativity, norm
   bounds, sublevel containment `projLevel_thetaStar_nonpos`, and the shifted FAT dynamics
   identity `fault_fat_dynamics_eq`.
2. **Collision Avoidance Barrier Function**: `collisionBarrier`, minimum separation distance
   `two_mul_rSafe_le_dist_of_collisionBarrier_nonneg`, open-ball disjointness
   `disjoint_ball_of_collisionBarrier_nonneg`, and partial Fréchet derivatives
   `hasFDerivAt_collisionBarrier_left` and `hasFDerivAt_collisionBarrier_right`.
3. **Adaptive Update Laws & Admissible Safe Control Set**: disturbance/neighbor bound `zetaBound`,
   projection-based parameter update laws `thetaUpdateRHS` and `distWeightUpdateRHS`, and the
   admissible safe control half-space `adaptiveCBFSet`.
4. **Augmented Lyapunov-Barrier Function & Main Safety Theorem**: `augBarrier`, initial
   nonnegativity `augBarrier_zero_nonneg`, estimator invariance `thetaHat_bound_of_update`,
   nonemptiness of the admissible control set `nonempty_adaptiveCBFSet`, forward safety invariance
   `theorem1_safe_adaptive_cbf`, collision avoidance specialization
   `theorem1_collision_avoidance`, and the closed-form minimum-norm controller `cbfQPControl`.
-/

public section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_05187

/-! ## Actuator Fault Shifted Parameterization -/

section ActuatorFaultParameterization

/-- Half-width `θ̄ = (1 - α) / 2` of the shifted actuator fault interval `[-θ̄, θ̄]` for minimum
effectiveness bound `α ∈ (0, 1]`. -/
noncomputable def thetaBar (α : ℝ) : ℝ :=
  (1 - α) / 2

/-- Definitional equality for `thetaBar`. -/
theorem thetaBar_def (α : ℝ) : thetaBar α = (1 - α) / 2 := by
  unfold thetaBar; rfl

/-- Evaluation lemma for `thetaBar`. -/
@[simp, grind =]
theorem thetaBar_apply (α : ℝ) : thetaBar α = (1 - α) / 2 := by
  unfold thetaBar; rfl

/-- Shifted unknown actuator fault parameter `θ* = θ - (1 + α) / 2`. -/
noncomputable def thetaStar (α θ : ℝ) : ℝ :=
  θ - (1 + α) / 2

/-- Definitional equality for `thetaStar`. -/
theorem thetaStar_def (α θ : ℝ) : thetaStar α θ = θ - (1 + α) / 2 := by
  unfold thetaStar; rfl

/-- Evaluation lemma for `thetaStar`. -/
@[simp, grind =]
theorem thetaStar_apply (α θ : ℝ) : thetaStar α θ = θ - (1 + α) / 2 := by
  unfold thetaStar; rfl

/-- When `α ≤ 1`, the shifted actuator fault bound `thetaBar α` is nonnegative. -/
theorem thetaBar_nonneg {α : ℝ} (hα : α ≤ 1) : 0 ≤ thetaBar α := by
  rw [thetaBar_apply]
  linarith

/-- If `α ≤ θ ≤ 1`, then `|thetaStar α θ| ≤ thetaBar α`. -/
theorem abs_thetaStar_le_thetaBar {α θ : ℝ} (hlo : α ≤ θ) (hhi : θ ≤ 1) :
    |thetaStar α θ| ≤ thetaBar α := by
  rw [thetaStar_apply, thetaBar_apply, abs_le]
  constructor <;> linarith

/-- Under `0 < α` and `α ≤ θ ≤ 1`, the nominal shifted parameter `thetaStar α θ` lies in the
nonpositive sublevel set `{x | projLevel (thetaBar α) (α / 2) x ≤ 0}`. -/
theorem projLevel_thetaStar_nonpos {α θ : ℝ} (hα0 : 0 < α) (hlo : α ≤ θ) (hhi : θ ≤ 1) :
    projLevel (thetaBar α) (α / 2) (thetaStar α θ) ≤ 0 := by
  have hxbar : 0 ≤ thetaBar α := thetaBar_nonneg (hlo.trans hhi)
  have hη : 0 < α / 2 := by linarith
  rw [projLevel_le_zero_iff_norm_le hxbar hη, Real.norm_eq_abs]
  exact abs_thetaStar_le_thetaBar hlo hhi

/-- Decomposition of the faulty FAT agent dynamics `θ • u + fatApprox T d t + eps` into nominal
plus shifted actuator fault contributions. -/
theorem fault_fat_dynamics_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (T α θ : ℝ) (u : E) (d : Fin N → E) (eps : E) (t : ℝ) :
    θ • u + fatApprox T d t + eps =
      thetaStar α θ • u + ((1 + α) / 2) • u + fatApprox T d t + eps := by
  rw [thetaStar_apply, sub_smul, sub_add_cancel]

end ActuatorFaultParameterization

/-! ## Collision Avoidance Barrier Function -/

section CollisionBarrier

variable {E : Type*} [NormedAddCommGroup E]

/-- Pairwise collision-avoidance control barrier function
`h(p, z) = ‖p - z‖ ^ 2 - (2 * rSafe) ^ 2` for safety radius `rSafe`. -/
def collisionBarrier (rSafe : ℝ) (p z : E) : ℝ :=
  ‖p - z‖ ^ 2 - (2 * rSafe) ^ 2

/-- Definitional equality for `collisionBarrier`. -/
theorem collisionBarrier_def (rSafe : ℝ) (p z : E) :
    collisionBarrier rSafe p z = ‖p - z‖ ^ 2 - (2 * rSafe) ^ 2 := by
  unfold collisionBarrier; rfl

/-- Evaluation lemma for `collisionBarrier`. -/
@[simp, grind =]
theorem collisionBarrier_apply (rSafe : ℝ) (p z : E) :
    collisionBarrier rSafe p z = ‖p - z‖ ^ 2 - (2 * rSafe) ^ 2 := by
  unfold collisionBarrier; rfl

/-- Nonnegativity of `collisionBarrier rSafe p z` for `0 < rSafe` implies `2 * rSafe ≤ dist p z`. -/
theorem two_mul_rSafe_le_dist_of_collisionBarrier_nonneg {rSafe : ℝ} (hr : 0 < rSafe)
    {p z : E} (h : 0 ≤ collisionBarrier rSafe p z) :
    2 * rSafe ≤ dist p z := by
  rw [collisionBarrier_apply, sub_nonneg, sq_le_sq₀ (by positivity) (norm_nonneg _),
    ← dist_eq_norm] at h
  exact h

/-- When `0 < rSafe` and `0 ≤ collisionBarrier rSafe p z`, the open safety disks
`Metric.ball p rSafe` and `Metric.ball z rSafe` are disjoint. -/
theorem disjoint_ball_of_collisionBarrier_nonneg {rSafe : ℝ} (hr : 0 < rSafe)
    {p z : E} (h : 0 ≤ collisionBarrier rSafe p z) :
    Disjoint (Metric.ball p rSafe) (Metric.ball z rSafe) := by
  rw [Set.disjoint_left]
  intro x hxp hxz
  rw [Metric.mem_ball] at hxp hxz
  have hdist : 2 * rSafe ≤ dist p z := two_mul_rSafe_le_dist_of_collisionBarrier_nonneg hr h
  have htri : dist p z ≤ dist x p + dist x z := dist_triangle_left p z x
  linarith

section Differentiability

variable [InnerProductSpace ℝ E]

/-- Fréchet derivative of `q ↦ collisionBarrier rSafe q z` at `p` is
`innerSL ℝ ((2 : ℝ) • (p - z))`. -/
theorem hasFDerivAt_collisionBarrier_left (rSafe : ℝ) (p z : E) :
    HasFDerivAt (fun q ↦ collisionBarrier rSafe q z) (innerSL ℝ ((2 : ℝ) • (p - z))) p := by
  have hsub : HasFDerivAt (fun q : E ↦ q - z) (ContinuousLinearMap.id ℝ E) p :=
    (hasFDerivAt_id p).sub_const z
  have hsq : HasFDerivAt (fun q : E ↦ ‖q - z‖ ^ 2) (2 • innerSL ℝ (p - z)) p := by
    simpa using hsub.norm_sq
  have hbar : HasFDerivAt (fun q : E ↦ ‖q - z‖ ^ 2 - (2 * rSafe) ^ 2)
      (2 • innerSL ℝ (p - z)) p :=
    hsq.sub_const ((2 * rSafe) ^ 2)
  have hfun : (fun q : E ↦ ‖q - z‖ ^ 2 - (2 * rSafe) ^ 2) =
      fun q ↦ collisionBarrier rSafe q z := by
    ext q; exact (collisionBarrier_apply rSafe q z).symm
  have hlin : 2 • innerSL ℝ (p - z) = innerSL ℝ ((2 : ℝ) • (p - z)) := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left]
    ring
  rwa [hfun, hlin] at hbar

/-- Fréchet derivative of `w ↦ collisionBarrier rSafe p w` at `z` is
`innerSL ℝ ((-2 : ℝ) • (p - z))`. -/
theorem hasFDerivAt_collisionBarrier_right (rSafe : ℝ) (p z : E) :
    HasFDerivAt (fun w ↦ collisionBarrier rSafe p w) (innerSL ℝ ((-2 : ℝ) • (p - z))) z := by
  have hsub : HasFDerivAt (fun w : E ↦ p - w) (-ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).const_sub p
  have hsq : HasFDerivAt (fun w : E ↦ ‖p - w‖ ^ 2)
      ((2 • innerSL ℝ (p - z)).comp (-ContinuousLinearMap.id ℝ E)) z :=
    hsub.norm_sq
  have hbar : HasFDerivAt (fun w : E ↦ ‖p - w‖ ^ 2 - (2 * rSafe) ^ 2)
      ((2 • innerSL ℝ (p - z)).comp (-ContinuousLinearMap.id ℝ E)) z :=
    hsq.sub_const ((2 * rSafe) ^ 2)
  have hfun : (fun w : E ↦ ‖p - w‖ ^ 2 - (2 * rSafe) ^ 2) =
      fun w ↦ collisionBarrier rSafe p w := by
    ext w; exact (collisionBarrier_apply rSafe p w).symm
  have hlin : (2 • innerSL ℝ (p - z)).comp (-ContinuousLinearMap.id ℝ E) =
      innerSL ℝ ((-2 : ℝ) • (p - z)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
      smul_apply, innerSL_apply_apply, inner_neg_right, real_inner_smul_left]
    ring
  rwa [hfun, hlin] at hbar

end Differentiability

end CollisionBarrier

/-! ## Adaptive Update Laws and Admissible Safe Control Set -/

section AdaptiveLawsAndControlSet

variable {E : Type*} [NormedAddCommGroup E]

/-- Worst-case disturbance and neighbor-motion margin
`ζ = ‖∂h/∂p‖ * E_bound + ‖∂h/∂z‖ * V_z`. -/
def zetaBound (E_bound Vz : ℝ) (gradHp gradHz : E) : ℝ :=
  ‖gradHp‖ * E_bound + ‖gradHz‖ * Vz

/-- Definitional equality for `zetaBound`. -/
theorem zetaBound_def (E_bound Vz : ℝ) (gradHp gradHz : E) :
    zetaBound E_bound Vz gradHp gradHz = ‖gradHp‖ * E_bound + ‖gradHz‖ * Vz := by
  unfold zetaBound; rfl

/-- Evaluation lemma for `zetaBound`. -/
@[simp, grind =]
theorem zetaBound_apply (E_bound Vz : ℝ) (gradHp gradHz : E) :
    zetaBound E_bound Vz gradHp gradHz = ‖gradHp‖ * E_bound + ‖gradHz‖ * Vz := by
  unfold zetaBound; rfl

variable [InnerProductSpace ℝ E]

/-- Projected adaptive update law right-hand side for the shifted actuator fault estimate
`thetaHat`:
`Proj(thetaHat, -(1 / (2 * K)) * ⟪gradHp, u⟫ - (μ / 2) * thetaHat, l_θ)`. -/
noncomputable def thetaUpdateRHS (α K μ : ℝ) (gradHp u : E) (thetaHat : ℝ) : ℝ :=
  projOp (thetaBar α) (α / 2) thetaHat (-(1 / (2 * K)) * ⟪gradHp, u⟫ - (μ / 2) * thetaHat)

/-- Definitional equality for `thetaUpdateRHS`. -/
theorem thetaUpdateRHS_def (α K μ : ℝ) (gradHp u : E) (thetaHat : ℝ) :
    thetaUpdateRHS α K μ gradHp u thetaHat =
      projOp (thetaBar α) (α / 2) thetaHat (-(1 / (2 * K)) * ⟪gradHp, u⟫ - (μ / 2) * thetaHat) := by
  unfold thetaUpdateRHS; rfl

/-- Evaluation lemma for `thetaUpdateRHS`. -/
@[simp, grind =]
theorem thetaUpdateRHS_apply (α K μ : ℝ) (gradHp u : E) (thetaHat : ℝ) :
    thetaUpdateRHS α K μ gradHp u thetaHat =
      projOp (thetaBar α) (α / 2) thetaHat (-(1 / (2 * K)) * ⟪gradHp, u⟫ - (μ / 2) * thetaHat) := by
  unfold thetaUpdateRHS; rfl

/-- Projected adaptive update law right-hand side for the `j`-th FAT weight estimate `dHat`:
`Proj(dHat, (-(1 / (2 * Q)) * ψ_j(t)) • gradHp - (μ / 2) • dHat, l_d)`. -/
noncomputable def distWeightUpdateRHS (dBar ν Q μ T : ℝ) (j : ℕ) (t : ℝ)
    (gradHp dHat : E) : E :=
  projOp dBar ν dHat ((-(1 / (2 * Q)) * fourierBasis T j t) • gradHp - (μ / 2) • dHat)

/-- Definitional equality for `distWeightUpdateRHS`. -/
theorem distWeightUpdateRHS_def (dBar ν Q μ T : ℝ) (j : ℕ) (t : ℝ) (gradHp dHat : E) :
    distWeightUpdateRHS dBar ν Q μ T j t gradHp dHat =
      projOp dBar ν dHat ((-(1 / (2 * Q)) * fourierBasis T j t) • gradHp - (μ / 2) • dHat) := by
  unfold distWeightUpdateRHS; rfl

/-- Evaluation lemma for `distWeightUpdateRHS`. -/
@[simp, grind =]
theorem distWeightUpdateRHS_apply (dBar ν Q μ T : ℝ) (j : ℕ) (t : ℝ) (gradHp dHat : E) :
    distWeightUpdateRHS dBar ν Q μ T j t gradHp dHat =
      projOp dBar ν dHat ((-(1 / (2 * Q)) * fourierBasis T j t) • gradHp - (μ / 2) • dHat) := by
  unfold distWeightUpdateRHS; rfl

/-- Admissible safe control set `K_{bf}` enforcing the adaptive zeroing CBF inequality at
time `t`. -/
noncomputable def adaptiveCBFSet {N : ℕ} (T α μ E_bound Vz K : ℝ) (Q dBar : Fin N → ℝ)
    (hVal : ℝ) (gradHp gradHz : E) (thetaHat : ℝ) (dHat : Fin N → E) (t : ℝ) : Set E :=
  {u : E |
    0 ≤ ⟪gradHp, fatApprox T dHat t⟫ + (thetaHat + (1 + α) / 2) * ⟪gradHp, u⟫ -
      zetaBound E_bound Vz gradHp gradHz +
      (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2)}

/-- Definitional equality for `adaptiveCBFSet`. -/
theorem adaptiveCBFSet_def {N : ℕ} (T α μ E_bound Vz K : ℝ) (Q dBar : Fin N → ℝ)
    (hVal : ℝ) (gradHp gradHz : E) (thetaHat : ℝ) (dHat : Fin N → E) (t : ℝ) :
    adaptiveCBFSet T α μ E_bound Vz K Q dBar hVal gradHp gradHz thetaHat dHat t =
      {u : E |
        0 ≤ ⟪gradHp, fatApprox T dHat t⟫ + (thetaHat + (1 + α) / 2) * ⟪gradHp, u⟫ -
          zetaBound E_bound Vz gradHp gradHz +
          (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2)} := by
  unfold adaptiveCBFSet; rfl

/-- Membership characterization for `adaptiveCBFSet`. -/
@[simp, grind =]
theorem mem_adaptiveCBFSet_iff {N : ℕ} {T α μ E_bound Vz K : ℝ} {Q dBar : Fin N → ℝ}
    {hVal : ℝ} {gradHp gradHz : E} {thetaHat : ℝ} {dHat : Fin N → E} {t : ℝ} {u : E} :
    u ∈ adaptiveCBFSet T α μ E_bound Vz K Q dBar hVal gradHp gradHz thetaHat dHat t ↔
      0 ≤ ⟪gradHp, fatApprox T dHat t⟫ + (thetaHat + (1 + α) / 2) * ⟪gradHp, u⟫ -
        zetaBound E_bound Vz gradHp gradHz +
        (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2) := by
  unfold adaptiveCBFSet; rfl

end AdaptiveLawsAndControlSet

/-! ## Augmented Lyapunov-Barrier Function and Theorem 1 -/

section AugmentedBarrierAndTheorem1

variable {E : Type*} [NormedAddCommGroup E]

/-- Augmented Lyapunov-barrier candidate
`h̄ = h - K * (θ* - θ̂) ^ 2 - ∑ j, Q_j * ‖d*_j - d̂_j‖ ^ 2`. -/
def augBarrier {N : ℕ} (K : ℝ) (Q : Fin N → ℝ) (hVal θStar thetaHat : ℝ)
    (dStar dHat : Fin N → E) : ℝ :=
  hVal - K * (θStar - thetaHat) ^ 2 - ∑ j : Fin N, Q j * ‖dStar j - dHat j‖ ^ 2

/-- Definitional equality for `augBarrier`. -/
theorem augBarrier_def {N : ℕ} (K : ℝ) (Q : Fin N → ℝ) (hVal θStar thetaHat : ℝ)
    (dStar dHat : Fin N → E) :
    augBarrier K Q hVal θStar thetaHat dStar dHat =
      hVal - K * (θStar - thetaHat) ^ 2 - ∑ j : Fin N, Q j * ‖dStar j - dHat j‖ ^ 2 := by
  unfold augBarrier; rfl

/-- Evaluation lemma for `augBarrier`. -/
@[simp, grind =]
theorem augBarrier_apply {N : ℕ} (K : ℝ) (Q : Fin N → ℝ) (hVal θStar thetaHat : ℝ)
    (dStar dHat : Fin N → E) :
    augBarrier K Q hVal θStar thetaHat dStar dHat =
      hVal - K * (θStar - thetaHat) ^ 2 - ∑ j : Fin N, Q j * ‖dStar j - dHat j‖ ^ 2 := by
  unfold augBarrier; rfl

/-- When `0 < K` and `0 ≤ Q j` for all `j`, nonnegativity of `augBarrier` implies `0 ≤ hVal`. -/
theorem le_of_augBarrier_nonneg {N : ℕ} {K : ℝ} {Q : Fin N → ℝ} {hVal θStar thetaHat : ℝ}
    {dStar dHat : Fin N → E} (hK : 0 < K) (hQ : ∀ j : Fin N, 0 ≤ Q j)
    (hbar : 0 ≤ augBarrier K Q hVal θStar thetaHat dStar dHat) :
    0 ≤ hVal := by
  rw [augBarrier_apply] at hbar
  have h1 : 0 ≤ K * (θStar - thetaHat) ^ 2 := mul_nonneg hK.le (sq_nonneg _)
  have h2 : 0 ≤ ∑ j : Fin N, Q j * ‖dStar j - dHat j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQ j) (sq_nonneg _)
  linarith

/-- Initial nonnegativity of `augBarrier` under the adaptation gain bounds. -/
theorem augBarrier_zero_nonneg {N : ℕ} {K h0 θStar thetaHat0 θBar : ℝ}
    {Q dBar : Fin N → ℝ} {dStar dHat0 : Fin N → E}
    (hh0 : 0 ≤ h0) (hθStar : |θStar| ≤ θBar) (hdStar : ∀ j : Fin N, ‖dStar j‖ ≤ dBar j)
    (hK : 0 < K) (hK_bound : K ≤ h0 / (2 * (|thetaHat0| + θBar) ^ 2))
    (hQ : ∀ j : Fin N, 0 < Q j)
    (hQ_bound : ∀ j : Fin N, Q j ≤ h0 / (2 * (N : ℝ) * (‖dHat0 j‖ + dBar j) ^ 2)) :
    0 ≤ augBarrier K Q h0 θStar thetaHat0 dStar dHat0 := by
  have hθBar_nonneg : 0 ≤ θBar := (abs_nonneg θStar).trans hθStar
  have hθ_err : |θStar - thetaHat0| ≤ |thetaHat0| + θBar := by
    calc |θStar - thetaHat0|
        ≤ |θStar| + |thetaHat0| := abs_sub θStar thetaHat0
      _ ≤ θBar + |thetaHat0| := add_le_add_left hθStar _
      _ = |thetaHat0| + θBar := add_comm _ _
  have hθ_sq : (θStar - thetaHat0) ^ 2 ≤ (|thetaHat0| + θBar) ^ 2 := by
    rw [← sq_abs (θStar - thetaHat0)]
    exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hθ_err
  have hK_term : K * (θStar - thetaHat0) ^ 2 ≤ h0 / 2 := by
    have hmul : K * (θStar - thetaHat0) ^ 2 ≤ K * (|thetaHat0| + θBar) ^ 2 :=
      mul_le_mul_of_nonneg_left hθ_sq hK.le
    by_cases hc : |thetaHat0| + θBar = 0
    · rw [hc] at hmul
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hmul
      linarith
    · have hpos : 0 < 2 * (|thetaHat0| + θBar) ^ 2 := by positivity
      have hdiv := (le_div_iff₀ hpos).mp hK_bound
      linarith
  have hQ_sum : ∑ j : Fin N, Q j * ‖dStar j - dHat0 j‖ ^ 2 ≤ h0 / 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      linarith
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hterm : ∀ j : Fin N, Q j * ‖dStar j - dHat0 j‖ ^ 2 ≤ h0 / (2 * (N : ℝ)) := by
        intro j
        have hdBar_nonneg : 0 ≤ dBar j := (norm_nonneg (dStar j)).trans (hdStar j)
        have hd_err : ‖dStar j - dHat0 j‖ ≤ ‖dHat0 j‖ + dBar j := by
          calc ‖dStar j - dHat0 j‖
              ≤ ‖dStar j‖ + ‖dHat0 j‖ := norm_sub_le (dStar j) (dHat0 j)
            _ ≤ dBar j + ‖dHat0 j‖ := add_le_add_left (hdStar j) _
            _ = ‖dHat0 j‖ + dBar j := add_comm _ _
        have hd_sq : ‖dStar j - dHat0 j‖ ^ 2 ≤ (‖dHat0 j‖ + dBar j) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hd_err
        have hmul : Q j * ‖dStar j - dHat0 j‖ ^ 2 ≤ Q j * (‖dHat0 j‖ + dBar j) ^ 2 :=
          mul_le_mul_of_nonneg_left hd_sq (hQ j).le
        by_cases hc : ‖dHat0 j‖ + dBar j = 0
        · rw [hc] at hmul
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hmul
          have hdiv_nonneg : 0 ≤ h0 / (2 * (N : ℝ)) := by positivity
          linarith
        · have hpos : 0 < 2 * (N : ℝ) * (‖dHat0 j‖ + dBar j) ^ 2 := by positivity
          have hdiv := (le_div_iff₀ hpos).mp (hQ_bound j)
          have hle : Q j * (‖dHat0 j‖ + dBar j) ^ 2 ≤ h0 / (2 * (N : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          exact hmul.trans hle
      calc ∑ j : Fin N, Q j * ‖dStar j - dHat0 j‖ ^ 2
          ≤ ∑ _j : Fin N, h0 / (2 * (N : ℝ)) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (N : ℝ) * (h0 / (2 * (N : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = h0 / 2 := by
            have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
            field_simp
  rw [augBarrier_apply]
  linarith

section InnerProductResults

variable [InnerProductSpace ℝ E]

/-- Forward invariance of the shifted actuator fault estimate bound `|thetaHat t| ≤ 1 / 2` and
effective control gain interval `[α / 2, 1 + α / 2]`. -/
theorem thetaHat_bound_of_update {α K μ : ℝ} {gradHp u : ℝ → E} {thetaHat : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (h0 : |thetaHat 0| ≤ 1 / 2)
    (htheta : ∀ t ≥ 0, HasDerivAt thetaHat (thetaUpdateRHS α K μ (gradHp t) (u t) (thetaHat t)) t) :
    ∀ t ≥ 0,
      |thetaHat t| ≤ 1 / 2 ∧
        α / 2 ≤ thetaHat t + (1 + α) / 2 ∧ thetaHat t + (1 + α) / 2 ≤ 1 + α / 2 := by
  have hxbar : 0 ≤ thetaBar α := thetaBar_nonneg hα1
  have hη : 0 < α / 2 := by linarith
  have hsum : thetaBar α + α / 2 = 1 / 2 := by
    rw [thetaBar_apply]
    ring
  have hlev0 : projLevel (thetaBar α) (α / 2) (thetaHat 0) ≤ 1 := by
    rw [projLevel_le_one_iff_norm_le hxbar hη, Real.norm_eq_abs, hsum]
    exact h0
  have hdyn : ∀ t ≥ 0,
      HasDerivAt thetaHat
        (projOp (thetaBar α) (α / 2) (thetaHat t)
          (-(1 / (2 * K)) * ⟪gradHp t, u t⟫ - (μ / 2) * thetaHat t)) t := by
    intro t ht
    simpa only [thetaUpdateRHS_apply] using htheta t ht
  have hinv := lemma2_proj_invariant hxbar hη hdyn hlev0
  intro t ht
  have habs : |thetaHat t| ≤ 1 / 2 := by
    have hn := (hinv t ht).2
    rwa [Real.norm_eq_abs, hsum] at hn
  have hbounds := abs_le.mp habs
  exact ⟨habs, by linarith, by linarith⟩

/-- Nonemptiness of the admissible safe control set `adaptiveCBFSet` whenever `0 < α`,
`|thetaHat| ≤ 1 / 2`, and `gradHp ≠ 0`. -/
theorem nonempty_adaptiveCBFSet {N : ℕ} {T α μ E_bound Vz K : ℝ} {Q dBar : Fin N → ℝ}
    {hVal : ℝ} {gradHp gradHz : E} {thetaHat : ℝ} {dHat : Fin N → E} {t : ℝ}
    (hα0 : 0 < α) (htheta : |thetaHat| ≤ 1 / 2) (hgrad : gradHp ≠ 0) :
    (adaptiveCBFSet T α μ E_bound Vz K Q dBar hVal gradHp gradHz thetaHat dHat t).Nonempty := by
  let a : ℝ := thetaHat + (1 + α) / 2
  let b : ℝ :=
    ⟪gradHp, fatApprox T dHat t⟫ - zetaBound E_bound Vz gradHp gradHz +
      (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2)
  have ha_pos : 0 < a := by
    have hlo := (abs_le.mp htheta).1
    dsimp only [a]
    linarith
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hnorm_ne : ‖gradHp‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  have hnorm_sq_ne : ‖gradHp‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_ne
  refine ⟨(-b / (a * ‖gradHp‖ ^ 2)) • gradHp, ?_⟩
  rw [mem_adaptiveCBFSet_iff, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hcancel : a * (-b / (a * ‖gradHp‖ ^ 2) * ‖gradHp‖ ^ 2) = -b := by
    field_simp
  dsimp only [a, b] at hcancel ⊢
  linarith

private lemma inner_sub_theta_le {θS thetaHat θBar : ℝ} (hθS : |θS| ≤ θBar) :
    2 * ((θS - thetaHat) * thetaHat) ≤ θBar ^ 2 - (θS - thetaHat) ^ 2 := by
  have hsq : θS ^ 2 ≤ θBar ^ 2 := by
    rw [← sq_abs θS]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg θS).trans hθS)).mpr hθS
  nlinarith [sq_nonneg thetaHat]

private lemma inner_sub_vec_le {dStar dHat : E} {dBar : ℝ} (hdStar : ‖dStar‖ ≤ dBar) :
    2 * ⟪dStar - dHat, dHat⟫ ≤ dBar ^ 2 - ‖dStar - dHat‖ ^ 2 := by
  have hadd : dStar = (dStar - dHat) + dHat := (sub_add_cancel dStar dHat).symm
  have hnorm : ‖dStar‖ ^ 2 = ‖dStar - dHat‖ ^ 2 + 2 * ⟪dStar - dHat, dHat⟫ + ‖dHat‖ ^ 2 := by
    conv_lhs => rw [hadd]
    exact norm_add_sq_real (dStar - dHat) dHat
  have hsq : ‖dStar‖ ^ 2 ≤ dBar ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg dStar).trans hdStar)).mpr hdStar
  nlinarith [sq_nonneg ‖dHat‖]

/-- **Theorem 1**: Under the actuator fault bound `α ≤ θ ≤ 1`, bounded
FAT disturbance weights `‖dStar j‖ ≤ dBar j`, bounded approximation error `‖eps t‖ ≤ E_bound`
and neighbor velocity `‖dz t‖ ≤ Vz`, gain bounds (`\eqref{adaptiveparameters}`), initial
feasibility `0 ≤ h 0`, and projected adaptive update laws (`\eqref{adaptivelaw1}`,
`\eqref{adaptivelaw2}`), any trajectory driven by controls `u t ∈ adaptiveCBFSet ...` satisfies
`0 ≤ augBarrier ...`, `0 ≤ h t`, and `thetaHat t + (1 + α) / 2 ∈ [α / 2, 1 + α / 2]` for all
`t ≥ 0`. -/
theorem theorem1_safe_adaptive_cbf {N : ℕ} {T α ν μ E_bound Vz K θ : ℝ}
    {Q dBar : Fin N → ℝ} {h thetaHat : ℝ → ℝ} {u gradHp gradHz eps dz : ℝ → E}
    {dStar : Fin N → E} {dHat : ℝ → Fin N → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 < ν) (hμ : 0 < μ)
    (hK : 0 < K) (hQ : ∀ j : Fin N, 0 < Q j) (hdBar : ∀ j : Fin N, 0 ≤ dBar j)
    (hθ : α ≤ θ ∧ θ ≤ 1)
    (hdStar : ∀ j : Fin N, ‖dStar j‖ ≤ dBar j)
    (heps : ∀ t ≥ 0, ‖eps t‖ ≤ E_bound)
    (hdz : ∀ t ≥ 0, ‖dz t‖ ≤ Vz)
    (hK_bound : K ≤ h 0 / (2 * (|thetaHat 0| + thetaBar α) ^ 2))
    (hQ_bound : ∀ j : Fin N, Q j ≤ h 0 / (2 * (N : ℝ) * (‖dHat 0 j‖ + dBar j) ^ 2))
    (hh0 : 0 ≤ h 0) (htheta0 : |thetaHat 0| ≤ 1 / 2)
    (hh : ∀ t ≥ 0,
      HasDerivAt h (⟪gradHp t, θ • u t + fatApprox T dStar t + eps t⟫ + ⟪gradHz t, dz t⟫) t)
    (htheta : ∀ t ≥ 0,
      HasDerivAt thetaHat (thetaUpdateRHS α K μ (gradHp t) (u t) (thetaHat t)) t)
    (hdHat : ∀ j : Fin N, ∀ t ≥ 0,
      HasDerivAt (fun s ↦ dHat s j)
        (distWeightUpdateRHS (dBar j) ν (Q j) μ T (j.1 + 1) t (gradHp t) (dHat t j)) t)
    (hu : ∀ t ≥ 0,
      u t ∈ adaptiveCBFSet T α μ E_bound Vz K Q dBar (h t) (gradHp t) (gradHz t)
        (thetaHat t) (dHat t) t) :
    ∀ t ≥ 0,
      0 ≤ augBarrier K Q (h t) (thetaStar α θ) (thetaHat t) dStar (dHat t) ∧
        0 ≤ h t ∧
        α / 2 ≤ thetaHat t + (1 + α) / 2 ∧ thetaHat t + (1 + α) / 2 ≤ 1 + α / 2 := by
  let θS : ℝ := thetaStar α θ
  let V : ℝ → ℝ := fun s ↦ augBarrier K Q (h s) θS (thetaHat s) dStar (dHat s)
  let thetaDot : ℝ → ℝ := fun s ↦ thetaUpdateRHS α K μ (gradHp s) (u s) (thetaHat s)
  let dDot : ℝ → Fin N → E := fun s j ↦
    distWeightUpdateRHS (dBar j) ν (Q j) μ T (j.1 + 1) s (gradHp s) (dHat s j)
  have hθS_abs : |θS| ≤ thetaBar α := abs_thetaStar_le_thetaBar hθ.1 hθ.2
  have hθS_lev : projLevel (thetaBar α) (α / 2) θS ≤ 0 :=
    projLevel_thetaStar_nonpos hα0 hθ.1 hθ.2
  have hV_deriv : ∀ t ≥ 0,
      HasDerivAt V
        (⟪gradHp t, θ • u t + fatApprox T dStar t + eps t⟫ + ⟪gradHz t, dz t⟫ +
          2 * K * (θS - thetaHat t) * thetaDot t +
          ∑ j : Fin N, 2 * Q j * ⟪dStar j - dHat t j, dDot t j⟫) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ K * (θS - thetaHat s) ^ 2)
        (-(2 * K * (θS - thetaHat t) * thetaDot t)) t := by
      have hsub := (htheta t ht).const_sub θS
      have hpow := hsub.pow 2
      have hmul := hpow.const_mul K
      convert hmul using 1
      ring
    have h2 : HasDerivAt (fun s ↦ ∑ j : Fin N, Q j * ‖dStar j - dHat s j‖ ^ 2)
        (∑ j : Fin N, -(2 * Q j * ⟪dStar j - dHat t j, dDot t j⟫)) t := by
      have hterm : ∀ j : Fin N,
          HasDerivAt (fun s ↦ Q j * ‖dStar j - dHat s j‖ ^ 2)
            (-(2 * Q j * ⟪dStar j - dHat t j, dDot t j⟫)) t := by
        intro j
        have hsub : HasDerivAt (fun s ↦ dStar j - dHat s j) (-dDot t j) t :=
          (hdHat j t ht).const_sub (dStar j)
        have hsq : HasDerivAt (fun s ↦ ‖dStar j - dHat s j‖ ^ 2)
            (2 * ⟪dStar j - dHat t j, -dDot t j⟫) t :=
          hsub.norm_sq
        have hmul := hsq.const_mul (Q j)
        convert hmul using 1
        rw [inner_neg_right]
        ring
      convert HasDerivAt.sum fun j _ ↦ hterm j using 1
      ext s
      simp only [Finset.sum_apply]
    have hV_eq : V = fun s ↦ h s - K * (θS - thetaHat s) ^ 2 -
        ∑ j : Fin N, Q j * ‖dStar j - dHat s j‖ ^ 2 := by
      ext s; exact augBarrier_apply K Q (h s) θS (thetaHat s) dStar (dHat s)
    rw [hV_eq]
    convert ((hh t ht).sub h1).sub h2 using 1
    simp only [Finset.sum_neg_distrib]
    ring
  have hV_ineq : ∀ t ≥ 0,
      -(μ / 2) * V t ≤
        ⟪gradHp t, θ • u t + fatApprox T dStar t + eps t⟫ + ⟪gradHz t, dz t⟫ +
          2 * K * (θS - thetaHat t) * thetaDot t +
          ∑ j : Fin N, 2 * Q j * ⟪dStar j - dHat t j, dDot t j⟫ := by
    intro t ht
    -- Bound disturbance and neighbor velocity inner products by zetaBound
    have heps_ip : -⟪gradHp t, eps t⟫ ≤ ‖gradHp t‖ * E_bound :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm (gradHp t) (eps t)).trans
        (mul_le_mul_of_nonneg_left (heps t ht) (norm_nonneg _)))
    have hdz_ip : -⟪gradHz t, dz t⟫ ≤ ‖gradHz t‖ * Vz :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm (gradHz t) (dz t)).trans
        (mul_le_mul_of_nonneg_left (hdz t ht) (norm_nonneg _)))
    have hzeta : -zetaBound E_bound Vz (gradHp t) (gradHz t) ≤
        ⟪gradHp t, eps t⟫ + ⟪gradHz t, dz t⟫ := by
      have hsum_ip : -(⟪gradHp t, eps t⟫ + ⟪gradHz t, dz t⟫) ≤
          zetaBound E_bound Vz (gradHp t) (gradHz t) := by
        rw [zetaBound_apply, neg_add]
        exact add_le_add heps_ip hdz_ip
      exact neg_le.mp hsum_ip
    -- Projection inequality for thetaHat
    let yTheta : ℝ := -(1 / (2 * K)) * ⟪gradHp t, u t⟫ - (μ / 2) * thetaHat t
    have hproj_theta : ⟪thetaHat t - θS, thetaDot t - yTheta⟫ ≤ 0 := by
      simpa only [thetaDot, thetaUpdateRHS_apply] using
        lemma1_proj_ineq (thetaBar_nonneg hα1) (by linarith : 0 < α / 2) hθS_lev
          (x := thetaHat t) (y := yTheta)
    have htheta_term :
        -((θS - thetaHat t) * ⟪gradHp t, u t⟫) - μ * K * ((θS - thetaHat t) * thetaHat t) ≤
          2 * K * (θS - thetaHat t) * thetaDot t := by
      rw [RCLike.inner_apply, conj_trivial] at hproj_theta
      have h1 : (θS - thetaHat t) * yTheta ≤ (θS - thetaHat t) * thetaDot t := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K)
      have hK_ne : K ≠ 0 := hK.ne'
      have hid : 2 * K * ((θS - thetaHat t) * yTheta) =
          -((θS - thetaHat t) * ⟪gradHp t, u t⟫) - μ * K * ((θS - thetaHat t) * thetaHat t) := by
        dsimp only [yTheta]
        field_simp
      linarith
    -- Projection inequality for each FAT weight dHat t j
    have hd_term : ∀ j : Fin N,
        -⟪gradHp t, fourierBasis T (j.1 + 1) t • (dStar j - dHat t j)⟫ -
            μ * Q j * ⟪dStar j - dHat t j, dHat t j⟫ ≤
          2 * Q j * ⟪dStar j - dHat t j, dDot t j⟫ := by
      intro j
      let yD : E :=
        (-(1 / (2 * Q j)) * fourierBasis T (j.1 + 1) t) • gradHp t - (μ / 2) • dHat t j
      have hd_lev : projLevel (dBar j) ν (dStar j) ≤ 0 :=
        (projLevel_le_zero_iff_norm_le (hdBar j) hν (dStar j)).mpr (hdStar j)
      have hproj_d : ⟪dHat t j - dStar j, dDot t j - yD⟫ ≤ 0 := by
        simpa only [dDot, distWeightUpdateRHS_apply] using
          lemma1_proj_ineq (hdBar j) hν hd_lev (x := dHat t j) (y := yD)
      have hdiff_neg : dHat t j - dStar j = -(dStar j - dHat t j) := (neg_sub _ _).symm
      rw [hdiff_neg, inner_neg_left, neg_nonpos, inner_sub_right] at hproj_d
      have h1 : ⟪dStar j - dHat t j, yD⟫ ≤ ⟪dStar j - dHat t j, dDot t j⟫ := by linarith
      have hQj_pos : 0 < Q j := hQ j
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Q j)
      have hQ_ne : Q j ≠ 0 := hQj_pos.ne'
      have hid : 2 * Q j * ⟪dStar j - dHat t j, yD⟫ =
          -⟪gradHp t, fourierBasis T (j.1 + 1) t • (dStar j - dHat t j)⟫ -
            μ * Q j * ⟪dStar j - dHat t j, dHat t j⟫ := by
        dsimp only [yD]
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm (gradHp t)]
        field_simp
      linarith
    have hd_sum :
        -(⟪gradHp t, fatApprox T dStar t⟫ - ⟪gradHp t, fatApprox T (dHat t) t⟫) -
            μ * ∑ j : Fin N, Q j * ⟪dStar j - dHat t j, dHat t j⟫ ≤
          ∑ j : Fin N, 2 * Q j * ⟪dStar j - dHat t j, dDot t j⟫ := by
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hd_term j
      have hfat_diff :
          ∑ j : Fin N, ⟪gradHp t, fourierBasis T (j.1 + 1) t • (dStar j - dHat t j)⟫ =
            ⟪gradHp t, fatApprox T dStar t⟫ - ⟪gradHp t, fatApprox T (dHat t) t⟫ := by
        simp only [← inner_sum, fatApprox_apply, smul_sub, Finset.sum_sub_distrib, inner_sub_right]
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_assoc,
        ← Finset.mul_sum] at hsum_le
      simp only [mul_assoc, ← Finset.mul_sum]
      rwa [hfat_diff] at hsum_le
    -- Decompose agent dynamics using shifted actuator parameter
    have hdyn_ip :
        ⟪gradHp t, θ • u t + fatApprox T dStar t + eps t⟫ =
          θS * ⟪gradHp t, u t⟫ + ((1 + α) / 2) * ⟪gradHp t, u t⟫ +
            ⟪gradHp t, fatApprox T dStar t⟫ + ⟪gradHp t, eps t⟫ := by
      rw [fault_fat_dynamics_eq T α θ (u t) dStar (eps t) t, inner_add_right, inner_add_right,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
    -- Complete the square for parameter estimation cross terms
    have hcs_theta :
        -(μ / 2) * (K * (thetaBar α ^ 2 - (θS - thetaHat t) ^ 2)) ≤
          -(μ * K * ((θS - thetaHat t) * thetaHat t)) := by
      have hcs := inner_sub_theta_le hθS_abs (thetaHat := thetaHat t)
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (μ / 2) * K)
      linarith
    have hcs_d :
        -(μ / 2) * ∑ j : Fin N, Q j * (dBar j ^ 2 - ‖dStar j - dHat t j‖ ^ 2) ≤
          -(μ * ∑ j : Fin N, Q j * ⟪dStar j - dHat t j, dHat t j⟫) := by
      have hsum_cs :
          ∑ j : Fin N, Q j * (2 * ⟪dStar j - dHat t j, dHat t j⟫) ≤
            ∑ j : Fin N, Q j * (dBar j ^ 2 - ‖dStar j - dHat t j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (inner_sub_vec_le (hdStar j)) (hQ j).le
      have hfactor :
          ∑ j : Fin N, Q j * (2 * ⟪dStar j - dHat t j, dHat t j⟫) =
            2 * ∑ j : Fin N, Q j * ⟪dStar j - dHat t j, dHat t j⟫ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc -(μ / 2) * ∑ j : Fin N, Q j * (dBar j ^ 2 - ‖dStar j - dHat t j‖ ^ 2)
          ≤ -(μ / 2) * ∑ j : Fin N, Q j * (2 * ⟪dStar j - dHat t j, dHat t j⟫) :=
            mul_le_mul_of_nonpos_left hsum_cs (by linarith : -(μ / 2) ≤ 0)
        _ = -(μ * ∑ j : Fin N, Q j * ⟪dStar j - dHat t j, dHat t j⟫) := by
            rw [hfactor]
            ring
    -- Apply the CBF inequality u t ∈ adaptiveCBFSet
    have hcbf := mem_adaptiveCBFSet_iff.mp (hu t ht)
    have hV_expand :
        -(μ / 2) * V t =
          -(μ / 2) * (h t - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2) -
            (μ / 2) * (K * (thetaBar α ^ 2 - (θS - thetaHat t) ^ 2)) -
            (μ / 2) * ∑ j : Fin N, Q j * (dBar j ^ 2 - ‖dStar j - dHat t j‖ ^ 2) := by
      dsimp only [V]
      rw [augBarrier_apply]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    linarith
  -- Apply comparison lemma on -V
  have hV_nonneg : ∀ t ≥ 0, 0 ≤ V t := by
    have hV0 : 0 ≤ V 0 :=
      augBarrier_zero_nonneg hh0 hθS_abs hdStar hK hK_bound hQ hQ_bound
    let φ : ℝ → ℝ := fun s ↦ -V s
    let φ' : ℝ → ℝ := fun s ↦
      -(⟪gradHp s, θ • u s + fatApprox T dStar s + eps s⟫ + ⟪gradHz s, dz s⟫ +
        2 * K * (θS - thetaHat s) * thetaDot s +
        ∑ j : Fin N, 2 * Q j * ⟪dStar j - dHat s j, dDot s j⟫)
    have hd_neg : ∀ s ≥ 0, HasDerivAt φ (φ' s) s := fun s hs ↦ (hV_deriv s hs).neg
    have hbound : ∀ s ≥ 0, φ' s ≤ -(μ / 2) * φ s := fun s hs ↦ by
      dsimp only [φ, φ']
      linarith [hV_ineq s hs]
    intro t ht
    let ψ : ℝ → ℝ := fun s ↦ φ s * Real.exp ((μ / 2) * s)
    have hψ_deriv : ∀ s ≥ 0,
        HasDerivAt ψ (φ' s * Real.exp ((μ / 2) * s) + φ s * (Real.exp ((μ / 2) * s) * (μ / 2)))
          s := by
      intro s hs
      have hexp : HasDerivAt (fun r ↦ Real.exp ((μ / 2) * r))
          (Real.exp ((μ / 2) * s) * (μ / 2)) s := by
        have hlin : HasDerivAt (fun r ↦ (μ / 2) * r) (μ / 2) s := by
          simpa using (hasDerivAt_id s).const_mul (μ / 2)
        exact hlin.exp
      exact (hd_neg s hs).mul hexp
    have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
      fun s hs ↦ (hψ_deriv s hs.1).continuousAt.continuousWithinAt
    have hanti : AntitoneOn ψ (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hψ_cont ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hψ_deriv s hs.1.le).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hψ_deriv s hs.1.le).deriv]
        have hb := hbound s hs.1.le
        have hexp_pos : 0 ≤ Real.exp ((μ / 2) * s) := (Real.exp_pos _).le
        nlinarith
    have hle : ψ t ≤ ψ 0 := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have hψ0 : ψ 0 = -V 0 := by simp [ψ, φ]
    have hdec : -V t ≤ -V 0 * Real.exp (-(μ / 2) * t) := by
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(μ / 2) * t)).le
      have hψt : ψ t * Real.exp (-(μ / 2) * t) = -V t := by
        dsimp only [ψ, φ]
        rw [mul_assoc, ← Real.exp_add]
        simp
      rw [hψt, hψ0] at hmul
      linarith
    have hexp : V 0 * Real.exp (-(μ / 2) * t) ≤ V t := by linarith
    exact (mul_nonneg hV0 (Real.exp_pos _).le).trans hexp
  have htheta_bounds := thetaHat_bound_of_update hα0 hα1 htheta0 htheta
  intro t ht
  have hVt : 0 ≤ augBarrier K Q (h t) (thetaStar α θ) (thetaHat t) dStar (dHat t) := hV_nonneg t ht
  have hht : 0 ≤ h t := le_of_augBarrier_nonneg hK (fun j ↦ (hQ j).le) hVt
  obtain ⟨_, hlo, hhi⟩ := htheta_bounds t ht
  exact ⟨hVt, hht, hlo, hhi⟩

/-! ## Collision Avoidance Specialization and Closed-Form CBF-QP Controller -/

/-- Collision avoidance specialization of Theorem 1: for `h(p, z) = ‖p - z‖ ^ 2 - (2 * rSafe) ^ 2`
with `0 < rSafe` and initial distance `2 * rSafe ≤ dist (p 0) (z 0)`, the agents maintain the
minimum separation `2 * rSafe ≤ dist (p t) (z t)` for all `t ≥ 0`. -/
theorem theorem1_collision_avoidance {N : ℕ} {T α ν μ E_bound Vz K θ rSafe : ℝ}
    {Q dBar : Fin N → ℝ} {p z u eps dz : ℝ → E} {thetaHat : ℝ → ℝ}
    {dStar : Fin N → E} {dHat : ℝ → Fin N → E}
    (hr : 0 < rSafe) (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 < ν) (hμ : 0 < μ)
    (hK : 0 < K) (hQ : ∀ j : Fin N, 0 < Q j) (hdBar : ∀ j : Fin N, 0 ≤ dBar j)
    (hθ : α ≤ θ ∧ θ ≤ 1)
    (hdStar : ∀ j : Fin N, ‖dStar j‖ ≤ dBar j)
    (heps : ∀ t ≥ 0, ‖eps t‖ ≤ E_bound)
    (hdz : ∀ t ≥ 0, ‖dz t‖ ≤ Vz)
    (hdist0 : 2 * rSafe ≤ dist (p 0) (z 0))
    (hK_bound :
      K ≤ collisionBarrier rSafe (p 0) (z 0) / (2 * (|thetaHat 0| + thetaBar α) ^ 2))
    (hQ_bound : ∀ j : Fin N,
      Q j ≤ collisionBarrier rSafe (p 0) (z 0) / (2 * (N : ℝ) * (‖dHat 0 j‖ + dBar j) ^ 2))
    (htheta0 : |thetaHat 0| ≤ 1 / 2)
    (hp : ∀ t ≥ 0, HasDerivAt p (θ • u t + fatApprox T dStar t + eps t) t)
    (hz : ∀ t ≥ 0, HasDerivAt z (dz t) t)
    (htheta : ∀ t ≥ 0,
      HasDerivAt thetaHat
        (thetaUpdateRHS α K μ ((2 : ℝ) • (p t - z t)) (u t) (thetaHat t)) t)
    (hdHat : ∀ j : Fin N, ∀ t ≥ 0,
      HasDerivAt (fun s ↦ dHat s j)
        (distWeightUpdateRHS (dBar j) ν (Q j) μ T (j.1 + 1) t
          ((2 : ℝ) • (p t - z t)) (dHat t j)) t)
    (hu : ∀ t ≥ 0,
      u t ∈ adaptiveCBFSet T α μ E_bound Vz K Q dBar
        (collisionBarrier rSafe (p t) (z t))
        ((2 : ℝ) • (p t - z t)) ((-2 : ℝ) • (p t - z t)) (thetaHat t) (dHat t) t) :
    ∀ t ≥ 0, 2 * rSafe ≤ dist (p t) (z t) := by
  have hh0 : 0 ≤ collisionBarrier rSafe (p 0) (z 0) := by
    rw [collisionBarrier_apply, sub_nonneg, ← dist_eq_norm]
    exact sq_le_sq₀ (by positivity) dist_nonneg |>.mpr hdist0
  have hh : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ collisionBarrier rSafe (p s) (z s))
        (⟪(2 : ℝ) • (p t - z t), θ • u t + fatApprox T dStar t + eps t⟫ +
          ⟪(-2 : ℝ) • (p t - z t), dz t⟫) t := by
    intro t ht
    have hpz : HasDerivAt (fun s ↦ p s - z s)
        ((θ • u t + fatApprox T dStar t + eps t) - dz t) t :=
      (hp t ht).sub (hz t ht)
    have hsq : HasDerivAt (fun s ↦ ‖p s - z s‖ ^ 2)
        (2 * ⟪p t - z t, (θ • u t + fatApprox T dStar t + eps t) - dz t⟫) t :=
      hpz.norm_sq
    have hbar : HasDerivAt (fun s ↦ ‖p s - z s‖ ^ 2 - (2 * rSafe) ^ 2)
        (2 * ⟪p t - z t, (θ • u t + fatApprox T dStar t + eps t) - dz t⟫) t :=
      hsq.sub_const ((2 * rSafe) ^ 2)
    have hfun : (fun s ↦ ‖p s - z s‖ ^ 2 - (2 * rSafe) ^ 2) =
        fun s ↦ collisionBarrier rSafe (p s) (z s) := by
      ext s; exact (collisionBarrier_apply rSafe (p s) (z s)).symm
    have hval : 2 * ⟪p t - z t, (θ • u t + fatApprox T dStar t + eps t) - dz t⟫ =
        ⟪(2 : ℝ) • (p t - z t), θ • u t + fatApprox T dStar t + eps t⟫ +
          ⟪(-2 : ℝ) • (p t - z t), dz t⟫ := by
      simp only [inner_sub_right, real_inner_smul_left]
      ring
    rwa [hfun, hval] at hbar
  have hmain := theorem1_safe_adaptive_cbf hα0 hα1 hν hμ hK hQ hdBar hθ hdStar heps hdz
    hK_bound hQ_bound hh0 htheta0 hh htheta hdHat hu
  intro t ht
  exact two_mul_rSafe_le_dist_of_collisionBarrier_nonneg hr (hmain t ht).2.1

/-- Closed-form minimum-norm CBF-QP controller (`\eqref{cbfQP}`), projecting the nominal control
`uHat` onto the half-space `adaptiveCBFSet`. -/
noncomputable def cbfQPControl {N : ℕ} (T α μ E_bound Vz K : ℝ) (Q dBar : Fin N → ℝ)
    (hVal : ℝ) (gradHp gradHz : E) (thetaHat : ℝ) (dHat : Fin N → E) (t : ℝ) (uHat : E) : E :=
  let a : E := (thetaHat + (1 + α) / 2) • gradHp
  let psi : ℝ :=
    ⟪gradHp, fatApprox T dHat t⟫ + (thetaHat + (1 + α) / 2) * ⟪gradHp, uHat⟫ -
      zetaBound E_bound Vz gradHp gradHz +
      (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2)
  if psi < 0 then uHat - (psi / ‖a‖ ^ 2) • a else uHat

/-- Definitional equality for `cbfQPControl`. -/
theorem cbfQPControl_def {N : ℕ} (T α μ E_bound Vz K : ℝ) (Q dBar : Fin N → ℝ)
    (hVal : ℝ) (gradHp gradHz : E) (thetaHat : ℝ) (dHat : Fin N → E) (t : ℝ) (uHat : E) :
    cbfQPControl T α μ E_bound Vz K Q dBar hVal gradHp gradHz thetaHat dHat t uHat =
      let a : E := (thetaHat + (1 + α) / 2) • gradHp
      let psi : ℝ :=
        ⟪gradHp, fatApprox T dHat t⟫ + (thetaHat + (1 + α) / 2) * ⟪gradHp, uHat⟫ -
          zetaBound E_bound Vz gradHp gradHz +
          (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2)
      if psi < 0 then uHat - (psi / ‖a‖ ^ 2) • a else uHat := by
  unfold cbfQPControl; rfl

/-- Feasibility of `cbfQPControl`: whenever `0 < α`, `|thetaHat| ≤ 1 / 2`, and `gradHp ≠ 0`,
`cbfQPControl` belongs to `adaptiveCBFSet`. -/
theorem cbfQPControl_mem_adaptiveCBFSet {N : ℕ} {T α μ E_bound Vz K : ℝ} {Q dBar : Fin N → ℝ}
    {hVal : ℝ} {gradHp gradHz : E} {thetaHat : ℝ} {dHat : Fin N → E} {t : ℝ} {uHat : E}
    (hα0 : 0 < α) (htheta : |thetaHat| ≤ 1 / 2) (hgrad : gradHp ≠ 0) :
    cbfQPControl T α μ E_bound Vz K Q dBar hVal gradHp gradHz thetaHat dHat t uHat ∈
      adaptiveCBFSet T α μ E_bound Vz K Q dBar hVal gradHp gradHz thetaHat dHat t := by
  rw [cbfQPControl_def, mem_adaptiveCBFSet_iff]
  dsimp only
  set a : E := (thetaHat + (1 + α) / 2) • gradHp
  set psi : ℝ :=
    ⟪gradHp, fatApprox T dHat t⟫ + (thetaHat + (1 + α) / 2) * ⟪gradHp, uHat⟫ -
      zetaBound E_bound Vz gradHp gradHz +
      (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2)
  split_ifs with hpsi
  · have hgain_pos : 0 < thetaHat + (1 + α) / 2 := by
      have hlo := (abs_le.mp htheta).1
      linarith
    have ha_ne : a ≠ 0 := smul_ne_zero hgain_pos.ne' hgrad
    have ha_norm_sq_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha_ne)
    have hinner : (thetaHat + (1 + α) / 2) * ⟪gradHp, uHat - (psi / ‖a‖ ^ 2) • a⟫ =
        (thetaHat + (1 + α) / 2) * ⟪gradHp, uHat⟫ - psi := by
      rw [inner_sub_right, mul_sub]
      congr 1
      have ha_ip : (thetaHat + (1 + α) / 2) * ⟪gradHp, (psi / ‖a‖ ^ 2) • a⟫ =
          ⟪a, (psi / ‖a‖ ^ 2) • a⟫ := by
        dsimp only [a]
        rw [real_inner_smul_left]
      rw [ha_ip, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hpsi_eq :
        ⟪gradHp, fatApprox T dHat t⟫ + (thetaHat + (1 + α) / 2) * ⟪gradHp, uHat⟫ -
          zetaBound E_bound Vz gradHp gradHz +
          (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2) = psi := rfl
    linarith
  · exact not_lt.mp hpsi

/-- Global quadratic optimality of `cbfQPControl` (`\eqref{cbfQP}`): for every feasible control
`u ∈ adaptiveCBFSet ...`, `‖cbfQPControl ... uHat - uHat‖ ^ 2 ≤ ‖u - uHat‖ ^ 2`. -/
theorem cbfQPControl_norm_sq_le {N : ℕ} {T α μ E_bound Vz K : ℝ} {Q dBar : Fin N → ℝ}
    {hVal : ℝ} {gradHp gradHz : E} {thetaHat : ℝ} {dHat : Fin N → E} {t : ℝ} {uHat u : E}
    (hu : u ∈ adaptiveCBFSet T α μ E_bound Vz K Q dBar hVal gradHp gradHz thetaHat dHat t) :
    ‖cbfQPControl T α μ E_bound Vz K Q dBar hVal gradHp gradHz thetaHat dHat t uHat - uHat‖ ^ 2 ≤
      ‖u - uHat‖ ^ 2 := by
  rw [cbfQPControl_def]
  dsimp only
  set a : E := (thetaHat + (1 + α) / 2) • gradHp
  set psi : ℝ :=
    ⟪gradHp, fatApprox T dHat t⟫ + (thetaHat + (1 + α) / 2) * ⟪gradHp, uHat⟫ -
      zetaBound E_bound Vz gradHp gradHz +
      (μ / 2) * (hVal - K * thetaBar α ^ 2 - ∑ j : Fin N, Q j * dBar j ^ 2)
  split_ifs with hpsi
  · have hcbf := mem_adaptiveCBFSet_iff.mp hu
    have hfeas : -psi ≤ ⟪a, u - uHat⟫ := by
      have ha_ip : ⟪a, u - uHat⟫ =
          (thetaHat + (1 + α) / 2) * ⟪gradHp, u⟫ - (thetaHat + (1 + α) / 2) * ⟪gradHp, uHat⟫ := by
        dsimp only [a]
        rw [real_inner_smul_left, inner_sub_right, mul_sub]
      dsimp only [psi] at hcbf ⊢
      linarith
    have ha_norm_pos : 0 < ‖a‖ := by
      by_contra! hle
      have ha0 : a = 0 := norm_le_zero_iff.mp hle
      rw [ha0, inner_zero_left] at hfeas
      linarith
    have ha_norm_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_norm_pos
    have hcs : -psi ≤ ‖a‖ * ‖u - uHat‖ := hfeas.trans (real_inner_le_norm a (u - uHat))
    have hsq : psi ^ 2 ≤ ‖a‖ ^ 2 * ‖u - uHat‖ ^ 2 := by
      have h1 : (-psi) ^ 2 ≤ (‖a‖ * ‖u - uHat‖) ^ 2 :=
        (sq_le_sq₀ (by linarith) (by positivity)).mpr hcs
      linarith [show (-psi) ^ 2 = psi ^ 2 by ring,
        show (‖a‖ * ‖u - uHat‖) ^ 2 = ‖a‖ ^ 2 * ‖u - uHat‖ ^ 2 by ring]
    have hdiff : uHat - (psi / ‖a‖ ^ 2) • a - uHat = -((psi / ‖a‖ ^ 2) • a) := by abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ha_norm_sq_pos]
    have hnorm_sq : ((|psi| / ‖a‖ ^ 2) * ‖a‖) ^ 2 = psi ^ 2 / ‖a‖ ^ 2 := by
      have ha_ne : ‖a‖ ≠ 0 := ha_norm_pos.ne'
      calc ((|psi| / ‖a‖ ^ 2) * ‖a‖) ^ 2
          = |psi| ^ 2 / ‖a‖ ^ 2 := by field_simp
        _ = psi ^ 2 / ‖a‖ ^ 2 := by rw [sq_abs]
    rw [hnorm_sq, div_le_iff₀ ha_norm_sq_pos]
    linarith
  · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _

end InnerProductResults

end AugmentedBarrierAndTheorem1

end Papers.arxiv_2306_05187

end
