module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Autenrieb, Anuradha M. Annaswamy,
   "Safe and Stable Adaptive Control for a Class of Dynamic Systems", arXiv:2309.05533 (v1),
   https://arxiv.org/abs/2309.05533v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05533.OMRACSafety
public import Papers.arxiv_2309_05533.CCRMStability

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Calibrated Closed-Loop Reference Model: Safety under Input Limits and Simulation Models

Formalization of Section IV.B (`Safe_CCRM.tex`, Eqs. `(46)`–`(53)`), Appendix B
(`ExtendedDerivation2.tex`, Eqs. `(67)`–`(74)`), and Section V (`Simulation.tex`, Sections V.A
and V.B) of Johannes Autenrieb and Anuradha M. Annaswamy, *Safe and Stable Adaptive Control for a
Class of Dynamic Systems* (`arXiv:2309.05533v1`), under standard Lean axioms:

1. **Safety under input limits and Error-Based Relaxation (EBR)** (`ccrmFilterMismatch`,
   `ccrmFilterDrift_eq_unclipped_add_mismatch`, `ccrmVelPerturb`, `ccrm_plant_vel_eq`,
   `ccrmSafetyResidual`, `literal_ccrm_safety_residual_sign_counterexample`,
   `ccrm_barrier_hasDerivAt_ge`, `ccrmSafetyResidual_tendsto_zero`,
   `theorem_safe_ccrm_adaptive_controller`, `ccrm_safe_of_domain_of_attraction`): decomposes the
   plant barrier derivative using the calibrated CBF-QP mismatch `S_Δ`, exhibits a concrete
   counterexample to the literal `-C₀ S_Δ` sign in Eq. `(52)` / Eq. `(73)`, proves the repaired
   barrier derivative lower bound with `+‖c₀‖‖S_Δ‖`, establishes asymptotic convergence
   `F̄_Δ(t) → 0`, and synthesizes closed-loop forward invariance with `ebrGain` from `OMRACSafety`.
2. **Section V simulation models and non-vacuity witness** (`obstacleAvoidanceParams`,
   `obstacleAvoidanceBarrier`, `exists_obstacleAvoidance_ccrm_witness`, `missilePitchApMatrix`,
   `missilePitchBpMatrix`, `missileRefAMatrix`, `missileRefBmMatrix`,
   `missileRefAMatrix_isHurwitzStable`, `missileAoABarrier`, `missileAoABarrier_contDiff`):
   instantiates the planar obstacle-avoidance and missile-pitch models on canonical `EuclideanSpace`
   and `Matrix` carriers and proves a non-degenerate `n = 2, m = 2` CCRM safety witness.

## Main declarations

- `ccrmFilterMismatch`, `ccrmFilterDrift_eq_unclipped_add_mismatch`, `ccrmVelPerturb`,
  `ccrm_plant_vel_eq`, `ccrmSafetyResidual`, `ccrmSafetyResidual_nonneg`,
  `literal_ccrm_safety_residual_sign_counterexample`, `ccrm_barrier_hasDerivAt_ge`,
  `ccrmSafetyResidual_tendsto_zero`, `theorem_safe_ccrm_adaptive_controller`,
  `ccrm_safe_of_domain_of_attraction`.
- `obstacleAvoidanceAp`, `obstacleAvoidanceBp`, `obstacleAvoidanceAm`, `obstacleAvoidanceBm`,
  `obstacleAvoidanceL`, `obstacleAvoidanceParams`, `obstacleAvoidanceBarrier`,
  `obstacleAvoidanceBarrier_contDiff`, `fderiv_obstacleAvoidanceBarrier`,
  `exists_obstacleAvoidance_ccrm_witness`.
- `missilePitchApMatrix`, `missilePitchBpMatrix`, `missileRefAMatrix`, `missileRefBmMatrix`,
  `missileRefAMatrix_isHurwitzStable`, `missileAoABarrier`, `missileAoABarrier_contDiff`,
  `fderiv_missileAoABarrier`.

## Source correspondence

- `Safe_CCRM.tex` (Section IV.B):
  - Eqs. `(46)`–`(47)`:
    `ccrmFilterMismatch`, `ccrmFilterDrift_eq_unclipped_add_mismatch`.
  - Eqs. `(48)`–`(50)`: `ccrmVelPerturb`, `ccrm_plant_vel_eq`.
  - Eqs. `(51)`–`(52)` (`\label{lower_bound_h_dot2}` and unlabeled $\bar{F}_\Delta$):
    `ccrmSafetyResidual`, `literal_ccrm_safety_residual_sign_counterexample`,
    `ccrm_barrier_hasDerivAt_ge`, `ccrmSafetyResidual_tendsto_zero`.
  - Eq. `(53)` and concluding safety theorem:
    `theorem_safe_ccrm_adaptive_controller`, `ccrm_safe_of_domain_of_attraction`.
- `ExtendedDerivation2.tex` (Appendix B):
  - Eqs. `(67)`–`(74)`: extended derivation of `ccrmFilterMismatch`, `ccrm_plant_vel_eq`,
    `ccrm_barrier_hasDerivAt_ge`, and `theorem_safe_ccrm_adaptive_controller`.
- `Simulation.tex` (Section V):
  - Section V.A (Obstacle avoidance): `obstacleAvoidanceParams`, `obstacleAvoidanceBarrier`,
    `exists_obstacleAvoidance_ccrm_witness`.
  - Section V.B (Missile pitch dynamics): `missilePitchApMatrix`, `missilePitchBpMatrix`,
    `missileRefAMatrix`, `missileRefBmMatrix`, `missileRefAMatrix_isHurwitzStable`,
    `missileAoABarrier`.

## Formalization Notes

1. **Sign of $c_0 S_\Delta$ in Eq. `(52)` of `Safe_CCRM.tex` and Eq. `(73)` of
   `ExtendedDerivation2.tex` (`arXiv:2309.05533v1`)**: Eq. `(50)`
   and Eq. `(71)` yield $-c_0 S_\Delta$ on the lower bound
   of $\dot{h}_p$, so $\bar{F}_\Delta$ in Eq. `(52)` / Eq. `(73)` requires
   $+\|c_0\|\|S_\Delta\|$ rather than $-C_0 S_\Delta$ (verified in
   `literal_ccrm_safety_residual_sign_counterexample` and repaired in
   `ccrm_barrier_hasDerivAt_ge`). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2309_05533

/-! ### 1. Safety under Input Limits and Error-Based Relaxation -/

section CCRMSafetyAndEBR

private lemma opNorm_mul_toEuclideanLin_le {l k p : ℕ} (A : Matrix (Fin l) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖(A * B).toEuclideanLin v‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin v‖ := by
  have heq : (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [heq]; exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm _

/-- Saturation-filter mismatch `S_Δ = L Δe_x + B_p Λ̂ Δ̄u` from clipping `e_x` and `Δu`. -/
def ccrmFilterMismatch {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (B_p : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (e_x : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m)) (e₀ Δu₀ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  L.toEuclideanLin (satResidual e₀ e_x) + (B_p * Λ_hat).toEuclideanLin (satResidual Δu₀ Δu)

theorem ccrmFilterMismatch_def {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (B_p : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (e_x : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m)) (e₀ Δu₀ : ℝ) :
    ccrmFilterMismatch L B_p Λ_hat e_x Δu e₀ Δu₀ =
      L.toEuclideanLin (satResidual e₀ e_x) +
        (B_p * Λ_hat).toEuclideanLin (satResidual Δu₀ Δu) := rfl

/-- Decomposition of the calibrated CBF-QP drift into the unclipped CCRM drift plus `S_Δ`. -/
theorem ccrmFilterDrift_eq_unclipped_add_mismatch {n m : ℕ}
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p B_m : Matrix (Fin n) (Fin m) ℝ)
    (Λ_hat : Matrix (Fin m) (Fin m) ℝ) (x_m e_x : EuclideanSpace ℝ (Fin n))
    (Δu r_s : EuclideanSpace ℝ (Fin m)) (e₀ Δu₀ : ℝ) :
    ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀ + B_m.toEuclideanLin r_s =
      (A_m.toEuclideanLin x_m + B_m.toEuclideanLin r_s + L.toEuclideanLin e_x +
        (B_p * Λ_hat).toEuclideanLin Δu) +
        ccrmFilterMismatch L B_p Λ_hat e_x Δu e₀ Δu₀ := by
  rw [ccrmFilterDrift_def, ccrmFilterMismatch_def, vecSat_eq_add_satResidual e₀ e_x,
    vecSat_eq_add_satResidual Δu₀ Δu, map_add, map_add]; abel

/-- Closed-loop CCRM velocity perturbation `ē_Δ = (A_m - L) e_x + B_p Λ e_u + B_p Λ̃ Δu`. -/
def ccrmVelPerturb {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (params.A_m - params.L).toEuclideanLin (traj.stateError t) +
    (params.B_p * params.Λ).toEuclideanLin (traj.controlError t) +
    (params.B_p * traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t)

theorem ccrmVelPerturb_def {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    ccrmVelPerturb params traj t =
      (params.A_m - params.L).toEuclideanLin (traj.stateError t) +
        (params.B_p * params.Λ).toEuclideanLin (traj.controlError t) +
        (params.B_p * traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t) := rfl

/-- Exact decomposition of the saturated plant velocity `A_p x_p + B_p Λ sat(u)`. -/
theorem ccrm_plant_vel_eq {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    params.A_p.toEuclideanLin (traj.x_p t) +
      (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput t)) =
      (params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t) +
        params.L.toEuclideanLin (traj.stateError t) +
        (params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)) +
        ccrmVelPerturb params traj t := by
  have hmx := params.hMatch_x; have hmr := params.hMatch_r
  rw [vecSat_eq_add_satResidual u₀ (traj.controlInput t)]; ext i
  simp only [ccrmVelPerturb_def, CCRMParams.Λ_def, CCRMTrajectory.stateError_def,
    CCRMTrajectory.controlError_def, CCRMTrajectory.controlInput_def,
    CCRMTrajectory.idealControlInput_def, CCRMTrajectory.paramErrorΛ_def,
    CCRMTrajectory.satDisturbance_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sub, hmx, hmr, Matrix.sub_mulVec,
    Matrix.mul_sub, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec,
    Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]; abel

/-- Repaired CCRM safety residual `F̄_Δ(t)` with the positive `+ ‖c₀‖ ‖S_Δ‖` mismatch term. -/
def ccrmSafetyResidual {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (e₀ Δu₀ γ_t κ₁ κ₂ t : ℝ) : ℝ :=
  γ_t * κ₂ * ‖traj.stateError t‖ + ‖fderiv ℝ h (traj.x_m t)‖ * ‖ccrmVelPerturb params traj t‖ +
    κ₁ * ‖traj.stateError t‖ *
      (‖params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t)‖ +
        ‖params.L.toEuclideanLin (traj.stateError t)‖ +
        ‖(params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)‖ +
        ‖ccrmVelPerturb params traj t‖) +
    ‖fderiv ℝ h (traj.x_m t)‖ *
      ‖ccrmFilterMismatch params.L params.B_p (traj.Λ_hat t)
        (traj.stateError t) (traj.satDisturbance t) e₀ Δu₀‖

theorem ccrmSafetyResidual_def {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (e₀ Δu₀ γ_t κ₁ κ₂ t : ℝ) :
    ccrmSafetyResidual params traj h e₀ Δu₀ γ_t κ₁ κ₂ t =
      γ_t * κ₂ * ‖traj.stateError t‖ +
        ‖fderiv ℝ h (traj.x_m t)‖ * ‖ccrmVelPerturb params traj t‖ +
        κ₁ * ‖traj.stateError t‖ *
          (‖params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t)‖ +
            ‖params.L.toEuclideanLin (traj.stateError t)‖ +
            ‖(params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)‖ +
            ‖ccrmVelPerturb params traj t‖) +
        ‖fderiv ℝ h (traj.x_m t)‖ *
          ‖ccrmFilterMismatch params.L params.B_p (traj.Λ_hat t)
            (traj.stateError t) (traj.satDisturbance t) e₀ Δu₀‖ := rfl

/-- Nonnegativity of `ccrmSafetyResidual` for nonnegative `γ_t`, `κ₁`, and `κ₂`. -/
theorem ccrmSafetyResidual_nonneg {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {e₀ Δu₀ γ_t κ₁ κ₂ : ℝ} (hγ : 0 ≤ γ_t) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (t : ℝ) :
    0 ≤ ccrmSafetyResidual params traj h e₀ Δu₀ γ_t κ₁ κ₂ t := by
  rw [ccrmSafetyResidual_def]; positivity

/-- **Counterexample to the `-C₀ S_Δ` sign in the CCRM safety residual on `CCRMParams 1 1`**:
exhibits a genuine Hurwitz CCRM system (`A_m = -1`, `L = 2`, `A_m - L = -3`, `u₀ = 10`,
`e₀ = Δu₀ = 1/2`), barrier `h(x) = x 0 + 2` with verified Lipschitz constants `κ₁ = 0`, `κ₂ = 1`,
and strictly safe states `h(x_m) = 2 > 0`, `h(x_p) = 1 > 0` where the CBF-QP filter is feasible
and the literal `-c₀ S_Δ` sign in `F̄_Δ` makes the claimed lower bound strictly exceed the true
plant barrier derivative `ḣ_p = -2`, while `+‖c₀‖ ‖S_Δ‖` restores the bound with equality. -/
theorem literal_ccrm_safety_residual_sign_counterexample :
    ∃ (params : CCRMParams 1 1) (Λ_hat θ_hat_x θ_hat_r : Matrix (Fin 1) (Fin 1) ℝ)
      (x_m x_p r_s : EuclideanSpace ℝ (Fin 1)),
      let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 + 2
      let u := θ_hat_x.toEuclideanLin x_p + θ_hat_r.toEuclideanLin r_s
      let Δu := satResidual 10 u
      let e_u := u - (params.θ_x_star.toEuclideanLin x_p + params.θ_r_star.toEuclideanLin r_s)
      let e_bar_Δ := (params.A_m - params.L).toEuclideanLin (x_p - x_m) +
        (params.B_p * params.Λ).toEuclideanLin e_u +
        (params.B_p * (params.Λ - Λ_hat)).toEuclideanLin Δu
      let v_p := params.A_p.toEuclideanLin x_p +
        (params.B_p * params.Λ).toEuclideanLin (vecSat 10 u)
      let S_Δ := ccrmFilterMismatch params.L params.B_p Λ_hat (x_p - x_m) Δu (1 / 2) (1 / 2)
      let F_lit := (1 : ℝ) * 1 * ‖x_p - x_m‖ + ‖fderiv ℝ h x_m‖ * ‖e_bar_Δ‖ +
        0 * ‖x_p - x_m‖ * (‖params.A_m.toEuclideanLin x_m + params.B_m.toEuclideanLin r_s‖ +
          ‖params.L.toEuclideanLin (x_p - x_m)‖ + ‖(params.B_p * Λ_hat).toEuclideanLin Δu‖ +
          ‖e_bar_Δ‖) -
        fderiv ℝ h x_m S_Δ
      let F_rep := (1 : ℝ) * 1 * ‖x_p - x_m‖ + ‖fderiv ℝ h x_m‖ * ‖e_bar_Δ‖ +
        0 * ‖x_p - x_m‖ * (‖params.A_m.toEuclideanLin x_m + params.B_m.toEuclideanLin r_s‖ +
          ‖params.L.toEuclideanLin (x_p - x_m)‖ + ‖(params.B_p * Λ_hat).toEuclideanLin Δu‖ +
          ‖e_bar_Δ‖) +
        ‖fderiv ℝ h x_m‖ * ‖S_Δ‖
      0 < h x_m ∧ 0 < h x_p ∧
        (∀ x y : EuclideanSpace ℝ (Fin 1), ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ 0 * ‖x - y‖) ∧
        (∀ x y : EuclideanSpace ℝ (Fin 1), |h x - h y| ≤ 1 * ‖x - y‖) ∧
        IsCCRMCBFQPFeasible h params.A_m params.L params.B_p params.B_m Λ_hat x_m (x_p - x_m)
          Δu (1 / 2) (1 / 2) (fun s ↦ s) 1 r_s ∧
        fderiv ℝ h x_p v_p < -(1 : ℝ) * h x_p + 1 - F_lit ∧
        -(1 : ℝ) * h x_p + 1 - F_rep ≤ fderiv ℝ h x_p v_p := by
  have hAm_hur : (-1 : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hAmL_eq : (-1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (-3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp; norm_num
  have hAmL_hur : ((-1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • 1).IsHurwitzStable := by
    rw [hAmL_eq, Matrix.isHurwitzStable_smul_one_iff]; norm_num
  have hBm_rk : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by
    simp [Matrix.rank_one]
  have hMatch_x : (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.diagonal]; norm_num
  have hMatch_r : (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.diagonal]
  have hQ₀_pos : ((6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 6)
  have hLyap : ((-1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • 1)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * ((-1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • 1) =
      -((6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp; norm_num
  let params : CCRMParams 1 1 :=
    ⟨(-2 : ℝ) • 1, 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, -1, hAm_hur, 1, hBm_rk, (2 : ℝ) • 1,
      hAmL_hur, 1, 1, hMatch_x, hMatch_r, 1, (6 : ℝ) • 1, Matrix.PosDef.one, hQ₀_pos, hLyap,
      1, Matrix.PosDef.one, 1, Matrix.PosDef.one, 1, Matrix.PosDef.one⟩
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 + 2
  have hh_fd : ∀ x : EuclideanSpace ℝ (Fin 1), fderiv ℝ h x = proj₀ := fun x ↦
    (proj₀.hasFDerivAt.add_const (2 : ℝ)).fderiv
  let Λ_hat : Matrix (Fin 1) (Fin 1) ℝ := 1
  let θ_hat_x : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
  let θ_hat_r : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x_m : EuclideanSpace ℝ (Fin 1) := !₂[0]
  let x_p : EuclideanSpace ℝ (Fin 1) := !₂[-1]
  let r_s : EuclideanSpace ℝ (Fin 1) := !₂[0]
  have hu_eq : θ_hat_x.toEuclideanLin x_p + θ_hat_r.toEuclideanLin r_s = !₂[-4] := by
    ext i; rw [Subsingleton.elim i 0]
    simp [θ_hat_x, θ_hat_r, x_p, r_s, Matrix.toEuclideanLin]
  have hu_norm_sq : ‖θ_hat_x.toEuclideanLin x_p + θ_hat_r.toEuclideanLin r_s‖ ^ 2 = 16 := by
    rw [hu_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp; norm_num
  have hu_le : ‖θ_hat_x.toEuclideanLin x_p + θ_hat_r.toEuclideanLin r_s‖ ≤ 10 := by
    nlinarith [norm_nonneg (θ_hat_x.toEuclideanLin x_p + θ_hat_r.toEuclideanLin r_s)]
  have hdu0 : satResidual 10 (θ_hat_x.toEuclideanLin x_p + θ_hat_r.toEuclideanLin r_s) = 0 :=
    satResidual_of_le hu_le
  have hebar_zero : (params.A_m - params.L).toEuclideanLin (x_p - x_m) +
      (params.B_p * params.Λ).toEuclideanLin
        ((θ_hat_x.toEuclideanLin x_p + θ_hat_r.toEuclideanLin r_s) -
          (params.θ_x_star.toEuclideanLin x_p + params.θ_r_star.toEuclideanLin r_s)) +
      (params.B_p * (params.Λ - Λ_hat)).toEuclideanLin 0 = 0 := by
    rw [hu_eq]
    ext i; rw [Subsingleton.elim i 0]
    simp [params, CCRMParams.Λ_def, x_p, x_m, r_s, Matrix.toEuclideanLin]; norm_num
  have hex_sq : ‖x_p - x_m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [x_p, x_m]
  have hex_norm : ‖x_p - x_m‖ = 1 := by nlinarith [norm_nonneg (x_p - x_m)]
  have hsat_ex : vecSat (1 / 2 : ℝ) (x_p - x_m) = !₂[-(1 / 2 : ℝ)] := by
    rw [vecSat_of_gt (by linarith : (1 / 2 : ℝ) < ‖x_p - x_m‖), hex_norm]
    ext i; rw [Subsingleton.elim i 0]; simp [x_p, x_m]
  have hres_ex : satResidual (1 / 2 : ℝ) (x_p - x_m) = !₂[(1 / 2 : ℝ)] := by
    rw [satResidual_def, hsat_ex]
    ext i; rw [Subsingleton.elim i 0]; simp [x_p, x_m]; norm_num
  have hS_eq : ccrmFilterMismatch params.L params.B_p Λ_hat (x_p - x_m) 0 (1 / 2) (1 / 2) =
      !₂[1] := by
    rw [ccrmFilterMismatch_def, hres_ex, satResidual_of_le (by simp), map_zero, add_zero]
    ext i; rw [Subsingleton.elim i 0]
    simp [params, Matrix.toEuclideanLin]
  have hS_sq :
      ‖ccrmFilterMismatch params.L params.B_p Λ_hat (x_p - x_m) 0 (1 / 2) (1 / 2)‖ ^ 2 = 1 := by
    rw [hS_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
  have hS_norm :
      ‖ccrmFilterMismatch params.L params.B_p Λ_hat (x_p - x_m) 0 (1 / 2) (1 / 2)‖ = 1 := by
    nlinarith [norm_nonneg
      (ccrmFilterMismatch params.L params.B_p Λ_hat (x_p - x_m) 0 (1 / 2) (1 / 2))]
  have hproj_norm : ‖proj₀‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
    · rw [one_mul]; simpa [proj₀, Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    · have h1 : ‖(!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
        have hsq : ‖(!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
        nlinarith [norm_nonneg (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))]
      have hle := ContinuousLinearMap.le_opNorm proj₀ (!₂[(1 : ℝ)])
      rw [h1, mul_one] at hle; simpa [proj₀] using hle
  have hvp_eq : params.A_p.toEuclideanLin x_p +
      (params.B_p * params.Λ).toEuclideanLin
        (vecSat 10 (θ_hat_x.toEuclideanLin x_p + θ_hat_r.toEuclideanLin r_s)) = !₂[-2] := by
    rw [vecSat_of_le hu_le, hu_eq]
    ext i; rw [Subsingleton.elim i 0]
    simp [params, CCRMParams.Λ_def, x_p, Matrix.toEuclideanLin]; norm_num
  have hdrift0 : (ccrmFilterDrift params.A_m params.L params.B_p Λ_hat x_m (x_p - x_m) 0
      (1 / 2) (1 / 2) + params.B_m.toEuclideanLin r_s) 0 = -1 := by
    rw [ccrmFilterDrift_def, hsat_ex, vecSat_of_le (by simp), map_zero, add_zero]
    simp [params, x_m, r_s, Matrix.toEuclideanLin]
  refine ⟨params, Λ_hat, θ_hat_x, θ_hat_r, x_m, x_p, r_s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [x_m]; norm_num
  · dsimp only [x_p]; norm_num
  · intro x y; rw [hh_fd x, hh_fd y]; simp
  · intro x y
    change |(x 0 + 2) - (y 0 + 2)| ≤ 1 * ‖x - y‖
    rw [add_sub_add_right_eq_sub, one_mul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  · dsimp only; rw [hdu0, isCCRMCBFQPFeasible_iff, hh_fd]
    change -(x_m 0 + 2) + 1 ≤ (ccrmFilterDrift params.A_m params.L params.B_p Λ_hat x_m (x_p - x_m)
      0 (1 / 2) (1 / 2) + params.B_m.toEuclideanLin r_s) 0
    rw [hdrift0]; dsimp only [x_m]; norm_num
  · dsimp only; rw [hdu0, hebar_zero, hvp_eq, hh_fd, hh_fd, hS_eq, hex_norm]
    simp [proj₀, x_p]; norm_num
  · dsimp only; rw [hdu0, hebar_zero, hvp_eq, hh_fd, hh_fd, hproj_norm, hS_norm, hex_norm]
    simp [proj₀, x_p]

/-- Pointwise barrier derivative lower bound along a saturated CCRM trajectory with the
positive `+ ‖c₀‖ ‖S_Δ‖` mismatch term. -/
theorem ccrm_barrier_hasDerivAt_ge {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {e₀ Δu₀ γ_t Δ κ₁ κ₂ t : ℝ} (hh_diff : DifferentiableAt ℝ h (traj.x_p t)) (ht : t ≥ t₀)
    (hγ : 0 ≤ γ_t) (hκ₁ : 0 ≤ κ₁)
    (hgrad_lip : ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖)
    (hbar_lip : |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖)
    (hqp : IsCCRMCBFQPFeasible h params.A_m params.L params.B_p params.B_m (traj.Λ_hat t)
      (traj.x_m t) (traj.stateError t) (traj.satDisturbance t) e₀ Δu₀ (fun s ↦ γ_t * s) Δ
      (traj.r_s t)) :
    HasDerivAt (fun s ↦ h (traj.x_p s))
      (fderiv ℝ h (traj.x_p t) (params.A_p.toEuclideanLin (traj.x_p t) +
        (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput t)))) t ∧
      -γ_t * h (traj.x_p t) + Δ - ccrmSafetyResidual params traj h e₀ Δu₀ γ_t κ₁ κ₂ t ≤
        fderiv ℝ h (traj.x_p t) (params.A_p.toEuclideanLin (traj.x_p t) +
          (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput t))) := by
  refine ⟨hh_diff.hasFDerivAt.comp_hasDerivAt t (traj.hx_p_deriv t ht), ?_⟩
  let c_nom := params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t) +
    params.L.toEuclideanLin (traj.stateError t) +
    (params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)
  let e_bar := ccrmVelPerturb params traj t
  let S_Δ := ccrmFilterMismatch params.L params.B_p (traj.Λ_hat t)
    (traj.stateError t) (traj.satDisturbance t) e₀ Δu₀
  have hdecomp : fderiv ℝ h (traj.x_p t) (c_nom + e_bar) =
      fderiv ℝ h (traj.x_m t) (c_nom + S_Δ) + fderiv ℝ h (traj.x_m t) e_bar +
        (fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)) (c_nom + e_bar) -
        fderiv ℝ h (traj.x_m t) S_Δ := by simp only [sub_apply, map_add]; abel
  have hqp' : -(γ_t * h (traj.x_m t)) + Δ ≤ fderiv ℝ h (traj.x_m t) (c_nom + S_Δ) := by
    have hraw := isCCRMCBFQPFeasible_iff.mp hqp
    rwa [ccrmFilterDrift_eq_unclipped_add_mismatch _ _ _ _ _ _ _ _ _ _ _] at hraw
  have h1 : |fderiv ℝ h (traj.x_m t) e_bar| ≤ ‖fderiv ℝ h (traj.x_m t)‖ * ‖e_bar‖ := by
    simpa only [Real.norm_eq_abs] using (fderiv ℝ h (traj.x_m t)).le_opNorm e_bar
  have hcn : ‖c_nom + e_bar‖ ≤
      ‖params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t)‖ +
        ‖params.L.toEuclideanLin (traj.stateError t)‖ +
        ‖(params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)‖ + ‖e_bar‖ := by
    dsimp only [c_nom]
    have ha := norm_add_le (params.A_m.toEuclideanLin (traj.x_m t) +
      params.B_m.toEuclideanLin (traj.r_s t) + params.L.toEuclideanLin (traj.stateError t) +
      (params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)) e_bar
    have hb := norm_add_le (params.A_m.toEuclideanLin (traj.x_m t) +
      params.B_m.toEuclideanLin (traj.r_s t) + params.L.toEuclideanLin (traj.stateError t))
      ((params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t))
    have hc := norm_add_le (params.A_m.toEuclideanLin (traj.x_m t) +
      params.B_m.toEuclideanLin (traj.r_s t)) (params.L.toEuclideanLin (traj.stateError t))
    linarith
  have h2 : |(fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)) (c_nom + e_bar)| ≤
      κ₁ * ‖traj.stateError t‖ *
        (‖params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t)‖ +
          ‖params.L.toEuclideanLin (traj.stateError t)‖ +
          ‖(params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)‖ + ‖e_bar‖) :=
    le_trans (by simpa only [Real.norm_eq_abs] using
      (fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)).le_opNorm (c_nom + e_bar))
      (mul_le_mul hgrad_lip hcn (norm_nonneg _) (mul_nonneg hκ₁ (norm_nonneg _)))
  have h3 : |fderiv ℝ h (traj.x_m t) S_Δ| ≤ ‖fderiv ℝ h (traj.x_m t)‖ * ‖S_Δ‖ := by
    simpa only [Real.norm_eq_abs] using (fderiv ℝ h (traj.x_m t)).le_opNorm S_Δ
  have hγ_bar : -γ_t * h (traj.x_p t) - γ_t * κ₂ * ‖traj.stateError t‖ ≤ -(γ_t * h (traj.x_m t)) :=
    by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp hbar_lip).1] :
        h (traj.x_m t) - κ₂ * ‖traj.stateError t‖ ≤ h (traj.x_p t)) hγ
    rw [mul_sub, ← mul_assoc] at hmul; linarith
  have h1l := (abs_le.mp h1).1; have h2l := (abs_le.mp h2).1; have h3u := (abs_le.mp h3).2
  rw [ccrm_plant_vel_eq params traj t, hdecomp, ccrmSafetyResidual_def]
  dsimp only [e_bar, S_Δ]; linarith

/-- Asymptotic convergence `ccrmSafetyResidual params traj h e₀ Δu₀ (γ_fn t) κ₁ κ₂ t → 0`. -/
theorem ccrmSafetyResidual_tendsto_zero {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ 1 h) {e₀ Δu₀ : ℝ} (he₀ : 0 < e₀) (hΔu₀ : 0 < Δu₀)
    {γ_fn : ℝ → ℝ} (hγ_bdd : ∃ M_γ : ℝ, ∀ t ≥ t₀, |γ_fn t| ≤ M_γ)
    (hxm_bdd : ∃ M_xm : ℝ, ∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm)
    (hex_lim : Tendsto traj.stateError atTop (𝓝 0))
    (heu_lim : Tendsto traj.controlError atTop (𝓝 0))
    (hΔu_lim : Tendsto traj.satDisturbance atTop (𝓝 0)) (κ₁ κ₂ : ℝ) :
    Tendsto (fun t ↦ ccrmSafetyResidual params traj h e₀ Δu₀ (γ_fn t) κ₁ κ₂ t) atTop (𝓝 0) := by
  obtain ⟨c_V, hc_V, hc_V_le⟩ := exists_pos_quadratic_le_ccrmLyapunov params
  obtain ⟨hB_err_nn, herr_all⟩ := ccrm_lyapunov_error_bound traj hc_V hc_V_le
  set B_err := Real.sqrt (ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
    (traj.paramErrorR t₀) (traj.paramErrorΛ t₀) / c_V)
  obtain ⟨M_γ, hγ_bound⟩ := hγ_bdd; obtain ⟨M_xm, hxm_bound⟩ := hxm_bdd
  obtain ⟨M_r, hr_bound⟩ := traj.hr_s_bdd
  let R_xm : ℝ := max M_xm 0
  obtain ⟨C_fd, hfd_bdd⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_xm).exists_bound_of_continuousOn
      (hh.continuous_fderiv one_ne_zero).continuousOn
  let AmL_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (params.A_m - params.L)
  let A_m_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.A_m
  let B_m_clm := params.B_m.toEuclideanLin.toContinuousLinearMap
  let L_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.L
  let Bp_clm := params.B_p.toEuclideanLin.toContinuousLinearMap
  let BpΛ_clm := (params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap
  have hnorm_ex : Tendsto (fun t ↦ ‖traj.stateError t‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hex_lim
  have hnorm_Δu : Tendsto (fun t ↦ ‖traj.satDisturbance t‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hΔu_lim
  have hlim_Λ :
      Tendsto (fun t ↦ ‖Bp_clm‖ * ((m * m : ℝ) * B_err) * ‖traj.satDisturbance t‖)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hnorm_Δu.const_mul (‖Bp_clm‖ * ((m * m : ℝ) * B_err))
  have hterm_Λ : Tendsto
      (fun t ↦ (params.B_p * traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hlim_Λ
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact calc ‖(params.B_p * traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t)‖
        ≤ ‖Bp_clm‖ * ‖(traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t)‖ :=
          opNorm_mul_toEuclideanLin_le params.B_p (traj.paramErrorΛ t) (traj.satDisturbance t)
      _ ≤ ‖Bp_clm‖ * ((m * m : ℝ) * B_err * ‖traj.satDisturbance t‖) :=
          mul_le_mul_of_nonneg_left
            ((norm_toEuclideanLin_le (traj.paramErrorΛ t) (traj.satDisturbance t)).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (herr_all t ht).2.2.2 (by positivity))
                (norm_nonneg _))) (norm_nonneg _)
      _ = ‖Bp_clm‖ * ((m * m : ℝ) * B_err) * ‖traj.satDisturbance t‖ := by ring
  have hvel_lim : Tendsto (ccrmVelPerturb params traj) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ AmL_clm (traj.stateError t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (AmL_clm.continuous.tendsto 0).comp hex_lim
    have h2 : Tendsto (fun t ↦ BpΛ_clm (traj.controlError t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (BpΛ_clm.continuous.tendsto 0).comp heu_lim
    rw [show ccrmVelPerturb params traj = fun t ↦ AmL_clm (traj.stateError t) +
        BpΛ_clm (traj.controlError t) +
        (params.B_p * traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t) from rfl]
    simpa only [add_zero] using (h1.add h2).add hterm_Λ
  have hnorm_vel : Tendsto (fun t ↦ ‖ccrmVelPerturb params traj t‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hvel_lim
  have hterm1 : Tendsto (fun t ↦ γ_fn t * κ₂ * ‖traj.stateError t‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hnorm_ex.const_mul (max M_γ 0 * |κ₂|))
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hγ_bound t ht).trans (le_max_left _ _)) (abs_nonneg κ₂))
      (norm_nonneg _)
  have hterm2 : Tendsto
      (fun t ↦ ‖fderiv ℝ h (traj.x_m t)‖ * ‖ccrmVelPerturb params traj t‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hnorm_vel.const_mul (max C_fd 0))
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hxm_ball : traj.x_m t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_xm := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hxm_bound t ht).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right ((hfd_bdd _ hxm_ball).trans (le_max_left _ _)) (norm_nonneg _)
  let M_c : ℝ := (‖A_m_clm‖ * R_xm + ‖B_m_clm‖ * max M_r 0) + ‖L_clm‖ * B_err +
    ‖Bp_clm‖ * ((m * m : ℝ) * (‖params.Λ‖ + B_err) * 1) + 1
  have hMc_nn : 0 ≤ M_c := by dsimp only [M_c]; positivity
  have hlim3 : Tendsto (fun t ↦ |κ₁| * M_c * ‖traj.stateError t‖) atTop (𝓝 0) := by
    simpa using hnorm_ex.const_mul (|κ₁| * M_c)
  have hterm3 : Tendsto (fun t ↦ κ₁ * ‖traj.stateError t‖ *
      (‖params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t)‖ +
        ‖params.L.toEuclideanLin (traj.stateError t)‖ +
        ‖(params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)‖ +
        ‖ccrmVelPerturb params traj t‖)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim3
    filter_upwards [eventually_ge_atTop t₀, hnorm_vel.eventually (Iic_mem_nhds zero_lt_one),
      hnorm_Δu.eventually (Iic_mem_nhds zero_lt_one)] with t ht hvel1 hdu1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _))]
    have hc1 : ‖params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t)‖ ≤
        ‖A_m_clm‖ * R_xm + ‖B_m_clm‖ * max M_r 0 :=
      (norm_add_le _ _).trans (add_le_add
        ((A_m_clm.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hxm_bound t ht).trans (le_max_left _ _)) (norm_nonneg _)))
        ((B_m_clm.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hr_bound t ht).trans (le_max_left _ _)) (norm_nonneg _))))
    have hc2 : ‖params.L.toEuclideanLin (traj.stateError t)‖ ≤ ‖L_clm‖ * B_err :=
      (L_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_left (herr_all t ht).1 (norm_nonneg _))
    have hΛh : ‖traj.Λ_hat t‖ ≤ ‖params.Λ‖ + B_err := by
      rw [show traj.Λ_hat t = params.Λ - traj.paramErrorΛ t by
        simp [CCRMTrajectory.paramErrorΛ_def]]
      exact (norm_sub_le _ _).trans (add_le_add_right (herr_all t ht).2.2.2 _)
    have hc3 : ‖(params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)‖ ≤
        ‖Bp_clm‖ * ((m * m : ℝ) * (‖params.Λ‖ + B_err) * 1) :=
      (opNorm_mul_toEuclideanLin_le params.B_p (traj.Λ_hat t) _).trans
        (mul_le_mul_of_nonneg_left
          ((norm_toEuclideanLin_le (traj.Λ_hat t) (traj.satDisturbance t)).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hΛh (by positivity)) hdu1 (norm_nonneg _)
              (by positivity)))
          (norm_nonneg _))
    have hsum_le : ‖params.A_m.toEuclideanLin (traj.x_m t) +
        params.B_m.toEuclideanLin (traj.r_s t)‖ + ‖params.L.toEuclideanLin (traj.stateError t)‖ +
        ‖(params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)‖ +
        ‖ccrmVelPerturb params traj t‖ ≤ M_c := by dsimp only [M_c]; linarith
    calc |κ₁| * ‖traj.stateError t‖ *
          (‖params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t)‖ +
            ‖params.L.toEuclideanLin (traj.stateError t)‖ +
            ‖(params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)‖ +
            ‖ccrmVelPerturb params traj t‖)
        ≤ |κ₁| * ‖traj.stateError t‖ * M_c :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (abs_nonneg κ₁) (norm_nonneg _))
      _ = |κ₁| * M_c * ‖traj.stateError t‖ := by ring
  have hterm4 : Tendsto (fun t ↦ ‖fderiv ℝ h (traj.x_m t)‖ *
      ‖ccrmFilterMismatch params.L params.B_p (traj.Λ_hat t)
        (traj.stateError t) (traj.satDisturbance t) e₀ Δu₀‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnorm_ex.eventually (Iic_mem_nhds he₀),
      hnorm_Δu.eventually (Iic_mem_nhds hΔu₀)] with t hex_le hdu_le
    rw [ccrmFilterMismatch_def, satResidual_of_le hex_le, satResidual_of_le hdu_le,
      map_zero, map_zero, add_zero, norm_zero, mul_zero]
  simpa only [ccrmSafetyResidual_def, add_zero] using ((hterm1.add hterm2).add hterm3).add hterm4

/-- **Closed-loop safety of CCRM adaptive control with error-based relaxation**. -/
theorem theorem_safe_ccrm_adaptive_controller {n m : ℕ} (params : CCRMParams n m) {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ 1 h) {γ_fn : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ_fn (Set.Ici t₀)) (hγ_pos : ∀ t ≥ t₀, 0 < γ_fn t)
    {e₀ Δu₀ Δ κ₁ κ₂ T : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hT : 0 ≤ T)
    (hgrad_lip : ∀ t ≥ t₀,
      ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖)
    (hbar_lip : ∀ t ≥ t₀, |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖)
    (hqp : ∀ t ≥ t₀, IsCCRMCBFQPFeasible h params.A_m params.L params.B_p params.B_m
      (traj.Λ_hat t) (traj.x_m t) (traj.stateError t) (traj.satDisturbance t) e₀ Δu₀
      (fun s ↦ γ_fn t * s) Δ (traj.r_s t))
    (htail : ∀ t ≥ t₀ + T, ccrmSafetyResidual params traj h e₀ Δu₀ (γ_fn t) κ₁ κ₂ t ≤ Δ)
    (htrans : ∃ h₀ : ℝ, (∀ t ∈ Set.Icc t₀ (t₀ + T), h₀ ≤ h (traj.x_p t)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T),
        ccrmSafetyResidual params traj h e₀ Δu₀ (γ_fn t) κ₁ κ₂ t ≤ γ_fn t * h₀))
    (hex_lim : Tendsto traj.stateError atTop (𝓝 0)) :
    (∀ t ≥ t₀, traj.x_p t ∈ zeroSuperlevelSet Set.univ h) ∧
      Tendsto (fun t ↦ h (traj.x_p t) - h (traj.x_m t)) atTop (𝓝 0) := by
  obtain ⟨h₀, hh₀_lb, hh₀_res⟩ := htrans
  have hh_xp_cont : ContinuousOn (fun t ↦ h (traj.x_p t)) (Set.Ici t₀) :=
    hh.continuous.comp_continuousOn fun t ht ↦
      (traj.hx_p_deriv t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ≥ t₀, HasDerivAt (fun s ↦ h (traj.x_p s))
      (fderiv ℝ h (traj.x_p t) (params.A_p.toEuclideanLin (traj.x_p t) +
        (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput t)))) t ∧
      -γ_fn t * h (traj.x_p t) + Δ - ccrmSafetyResidual params traj h e₀ Δu₀ (γ_fn t) κ₁ κ₂ t ≤
        fderiv ℝ h (traj.x_p t) (params.A_p.toEuclideanLin (traj.x_p t) +
          (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput t))) :=
    fun t ht ↦ ccrm_barrier_hasDerivAt_ge params traj ((hh.differentiable one_ne_zero) _)
      ht (hγ_pos t ht).le hκ₁ (hgrad_lip t ht) (hbar_lip t ht) (hqp t ht)
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + T) := ⟨le_rfl, by linarith⟩
  have hh₀_nn : 0 ≤ h₀ := nonneg_of_mul_nonneg_right
    ((ccrmSafetyResidual_nonneg params traj h (hγ_pos t₀ le_rfl).le hκ₁ hκ₂ t₀).trans
      (hh₀_res t₀ ht₀_mem)) (hγ_pos t₀ le_rfl)
  have hsub_ici : Set.Ici (t₀ + T) ⊆ Set.Ici t₀ := Set.Ici_subset_Ici.mpr (by linarith)
  have htail_safe : ∀ t ≥ t₀ + T, 0 ≤ h (traj.x_p t) :=
    nonneg_of_hasDerivAt_ge_neg_mul (hh_xp_cont.mono hsub_ici) (hγ_cont.mono hsub_ici)
      (fun t ht ↦ (hderiv t (hsub_ici ht)).1)
      (fun t ht ↦ by have hbd := (hderiv t (hsub_ici ht)).2; linarith [htail t ht])
      (hh₀_nn.trans (hh₀_lb (t₀ + T) ⟨by linarith, le_rfl⟩))
  have hsafe : ∀ t ≥ t₀, 0 ≤ h (traj.x_p t) := fun t ht ↦ by
    rcases le_or_gt t (t₀ + T) with hle | hgt
    · exact hh₀_nn.trans (hh₀_lb t ⟨ht, hle⟩)
    · exact htail_safe t hgt.le
  refine ⟨fun t ht ↦ ⟨Set.mem_univ _, hsafe t ht⟩,
    squeeze_zero_norm' ?_
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hex_lim).const_mul κ₂)⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [Real.norm_eq_abs]; exact hbar_lip t ht

/-- **Combined local domain-of-attraction stability and EBR safety corollary**: inside the domain
of attraction of `ccrm_domain_of_attraction_bounded`, `ccrmSafetyResidual → 0`, a finite horizon
`T ≥ 0` exists with `F̄_Δ(t) ≤ Δ` for `t ≥ t₀ + T`, and
`traj.x_p t ∈ zeroSuperlevelSet Set.univ h` for all `t ≥ t₀`. -/
theorem ccrm_safe_of_domain_of_attraction {n m : ℕ} [NeZero n] [NeZero m]
    {params : CCRMParams n m} {t₀ u₀ M_r K e₀ Δu₀ γ₀ ε Δ κ₁ κ₂ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ M_r)
    (Q_m : Matrix (Fin n) (Fin n) ℝ) (hQm_posDef : Q_m.PosDef) (hK_pos : 0 < K)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    (he₀ : 0 < e₀) (hΔu₀ : 0 < Δu₀) (hγ₀ : 0 < γ₀) (hΔ : 0 < Δ) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) :
    let P_m := solveLyapunov params.A_m Q_m
    let hPm_posDef := solveLyapunov_posDef params.hAm_hurwitz hQm_posDef
    let p_min := hPm_posDef.isHermitian.eigenvalues₀
      ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
    let p_max := hPm_posDef.isHermitian.eigenvalues₀ ⟨0, by simp [NeZero.pos n]⟩
    let ρ := Real.sqrt (p_max / p_min)
    let q_min := hQm_posDef.isHermitian.eigenvalues₀
      ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
    let P_B := ‖(P_m * params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap‖
    let c_x := ‖params.θ_x_star.toEuclideanLin.toContinuousLinearMap‖
    let c_r := ‖params.θ_r_star.toEuclideanLin.toContinuousLinearMap‖
    let c_V := ccrmLyapCoercivity params
    let x_min := 2 * P_B * (c_r + K) * M_r / (q_min - 2 * P_B * K)
    let x_max := (u₀ - (c_r + K) * M_r) / (c_x + K)
    let γ_fn : ℝ → ℝ := fun t ↦ ebrGain γ₀ ε (h (traj.x_p t) - h (traj.x_m t))
    2 * P_B * K < q_min → (c_r + K) * M_r < u₀ → ρ * x_min < x_max →
    ‖traj.x_p t₀‖ < x_max / ρ →
    Real.sqrt (ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
      (traj.paramErrorR t₀) (traj.paramErrorΛ t₀)) ≤
      K * Real.sqrt c_V / max (n * m : ℝ) (m * m : ℝ) →
    Tendsto (fun t ↦ ccrmSafetyResidual params traj h e₀ Δu₀ (γ_fn t) κ₁ κ₂ t) atTop (𝓝 0) ∧
      ∃ T ≥ (0 : ℝ), (∀ t ≥ t₀ + T, ccrmSafetyResidual params traj h e₀ Δu₀ (γ_fn t) κ₁ κ₂ t ≤ Δ) ∧
        ((∀ t ≥ t₀,
            ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖) →
          (∀ t ≥ t₀, |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖) →
          (∀ t ≥ t₀, IsCCRMCBFQPFeasible h params.A_m params.L params.B_p params.B_m
            (traj.Λ_hat t) (traj.x_m t) (traj.stateError t) (traj.satDisturbance t) e₀ Δu₀
            (fun s ↦ γ_fn t * s) Δ (traj.r_s t)) →
          (∃ h₀ : ℝ, (∀ t ∈ Set.Icc t₀ (t₀ + T), h₀ ≤ h (traj.x_p t)) ∧
            (∀ t ∈ Set.Icc t₀ (t₀ + T),
              ccrmSafetyResidual params traj h e₀ Δu₀ (γ_fn t) κ₁ κ₂ t ≤ γ_fn t * h₀)) →
          (∀ t ≥ t₀, traj.x_p t ∈ zeroSuperlevelSet Set.univ h) ∧
            Tendsto (fun t ↦ h (traj.x_p t) - h (traj.x_m t)) atTop (𝓝 0)) := by
  dsimp only; intro hmargin hu_margin hxmin_xmax hxp0 hV0_bound
  obtain ⟨_, _, hsat_zero, _, hxm_bdd, _, _, _, _, hex_lim, heu_lim⟩ :=
    ccrm_domain_of_attraction_bounded traj hMr Q_m hQm_posDef hK_pos
      hmargin hu_margin hxmin_xmax hxp0 hV0_bound
  have hΔu_lim : Tendsto traj.satDisturbance atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hsat_zero t ht).symm)
  have hγ_bdd : ∃ M_γ : ℝ, ∀ t ≥ t₀,
      |ebrGain γ₀ ε (h (traj.x_p t) - h (traj.x_m t))| ≤ M_γ :=
    ⟨γ₀, fun t _ ↦ by
      rw [abs_of_nonneg (ebrGain_nonneg hγ₀.le _ _)]
      exact ebrGain_le hγ₀.le _ _⟩
  have hres_lim := ccrmSafetyResidual_tendsto_zero params traj hh he₀ hΔu₀ hγ_bdd hxm_bdd
    hex_lim heu_lim hΔu_lim κ₁ κ₂
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hres_lim.eventually (Iic_mem_nhds hΔ))
  let T := max (t₁ - t₀) 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have htail : ∀ t ≥ t₀ + T, ccrmSafetyResidual params traj h e₀ Δu₀
      (ebrGain γ₀ ε (h (traj.x_p t) - h (traj.x_m t))) κ₁ κ₂ t ≤ Δ :=
    fun t ht ↦ ht₁ t (by linarith [le_max_left (t₁ - t₀) 0])
  have hγ_cont : ContinuousOn
      (fun t ↦ ebrGain γ₀ ε (h (traj.x_p t) - h (traj.x_m t))) (Set.Ici t₀) :=
    (continuous_ebrGain γ₀ ε).comp_continuousOn
      ((hh.continuous.comp_continuousOn fun t ht ↦
        (traj.hx_p_deriv t ht).continuousAt.continuousWithinAt).sub
        (hh.continuous.comp_continuousOn fun t ht ↦
          (traj.hx_m_deriv t ht).continuousAt.continuousWithinAt))
  refine ⟨hres_lim, T, hT_nn, htail, fun hgrad_lip hbar_lip hqp htrans ↦ ?_⟩
  exact theorem_safe_ccrm_adaptive_controller params traj hh hγ_cont
    (fun t _ ↦ ebrGain_pos hγ₀ _ _) hκ₁ hκ₂ hT_nn hgrad_lip hbar_lip hqp htail htrans hex_lim

end CCRMSafetyAndEBR

/-! ### 2. Simulation Models and Non-Vacuity Witnesses -/

section SimulationModels

private lemma fin2_norm_fst (a : ℝ) : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  have hsq : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  nlinarith [norm_nonneg (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)), abs_nonneg a]

/-- Planar obstacle avoidance plant matrix `A_p`. -/
def obstacleAvoidanceAp : Matrix (Fin 2) (Fin 2) ℝ := !![-(2 : ℝ), 0; 0, -(2 : ℝ)]
/-- Planar obstacle avoidance input matrix `B_p`. -/
def obstacleAvoidanceBp : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Planar obstacle avoidance reference matrix `A_m`. -/
def obstacleAvoidanceAm : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 : ℝ), 0; 0, -(1 : ℝ)]
/-- Planar obstacle avoidance reference input matrix `B_m`. -/
def obstacleAvoidanceBm : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 : ℝ), 0; 0, -(1 : ℝ)]
/-- Planar obstacle avoidance CCRM Luenberger gain matrix `L = I_2`. -/
def obstacleAvoidanceL : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Complete `CCRMParams 2 2` instance for the planar obstacle avoidance model. -/
def obstacleAvoidanceParams : CCRMParams 2 2 :=
  CCRMParams.ofLyapunov obstacleAvoidanceAp obstacleAvoidanceBp ![4 / 5, 4 / 5]
    (fun i ↦ by fin_cases i <;> norm_num)
    obstacleAvoidanceAm
    (by
      rw [Matrix.isHurwitzStable_fin_two_iff]
      exact ⟨by simp [obstacleAvoidanceAm, Matrix.trace],
        by simp [obstacleAvoidanceAm, Matrix.det_fin_two]⟩)
    obstacleAvoidanceBm
    (by
      have hsq : obstacleAvoidanceBm * obstacleAvoidanceBm = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [obstacleAvoidanceBm]
      exact le_antisymm obstacleAvoidanceBm.rank_le_width
        (calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
          _ = (obstacleAvoidanceBm * obstacleAvoidanceBm).rank := by rw [hsq]
          _ ≤ obstacleAvoidanceBm.rank := Matrix.rank_mul_le_left _ _))
    obstacleAvoidanceL
    (by
      rw [Matrix.isHurwitzStable_fin_two_iff]
      exact ⟨by simp [obstacleAvoidanceAm, obstacleAvoidanceL, Matrix.trace]; norm_num,
        by simp [obstacleAvoidanceAm, obstacleAvoidanceL, Matrix.det_fin_two]; norm_num⟩)
    !![5 / 4, 0; 0, 5 / 4] !![-(5 / 4 : ℝ), 0; 0, -(5 / 4 : ℝ)]
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [obstacleAvoidanceAm, obstacleAvoidanceAp, obstacleAvoidanceBp,
        Matrix.diagonal, Matrix.mul_apply] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [obstacleAvoidanceBm, obstacleAvoidanceBp, Matrix.diagonal, Matrix.mul_apply])
    (Matrix.diagonal ![4, 4]) (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num)
    1 Matrix.PosDef.one 1 Matrix.PosDef.one 1 Matrix.PosDef.one

private lemma obstacleAvoidanceParams_Am : obstacleAvoidanceParams.A_m = obstacleAvoidanceAm := rfl
private lemma obstacleAvoidanceParams_Bm : obstacleAvoidanceParams.B_m = obstacleAvoidanceBm := rfl
private lemma obstacleAvoidanceParams_L : obstacleAvoidanceParams.L = obstacleAvoidanceL := rfl

/-- Circular obstacle avoidance barrier `h_o(x) = ‖x - x_o‖^2 - r_o^2`. -/
def obstacleAvoidanceBarrier (center : EuclideanSpace ℝ (Fin 2)) (r_o : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x - center‖ ^ 2 - r_o ^ 2

theorem obstacleAvoidanceBarrier_def (center : EuclideanSpace ℝ (Fin 2)) (r_o : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleAvoidanceBarrier center r_o x = ‖x - center‖ ^ 2 - r_o ^ 2 := rfl

/-- Smoothness of the circular obstacle avoidance barrier `obstacleAvoidanceBarrier`. -/
theorem obstacleAvoidanceBarrier_contDiff (center : EuclideanSpace ℝ (Fin 2)) (r_o : ℝ) :
    ContDiff ℝ ⊤ (obstacleAvoidanceBarrier center r_o) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const

/-- Fréchet derivative of `obstacleAvoidanceBarrier center r_o` at `x`. -/
theorem fderiv_obstacleAvoidanceBarrier (center : EuclideanSpace ℝ (Fin 2)) (r_o : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (obstacleAvoidanceBarrier center r_o) x = 2 • innerSL ℝ (x - center) := by
  have hd : HasFDerivAt (obstacleAvoidanceBarrier center r_o)
      ((2 • innerSL ℝ (x - center)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))
      x :=
    ((hasStrictFDerivAt_norm_sq (x - center)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const center)).sub_const (r_o ^ 2)
  simpa using hd.fderiv

private def oaCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 10 : ℝ) * Real.exp (-2 * t), 0]

private lemma oaCurve_hasDerivAt (t : ℝ) :
    HasDerivAt oaCurve (!₂[-(1 / 5 : ℝ) * Real.exp (-2 * t), 0]) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * Real.exp (-2 * s))
      (-(1 / 5 : ℝ) * Real.exp (-2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    refine (((Real.hasDerivAt_exp (-2 * t)).comp t hlin).const_mul (1 / 10 : ℝ)).congr_deriv ?_
    ring
  have hpi : HasDerivAt (fun s : ℝ ↦ ![(1 / 10 : ℝ) * Real.exp (-2 * s), 0])
      ![-(1 / 5 : ℝ) * Real.exp (-2 * t), 0] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact h0
    · exact hasDerivAt_const t 0
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)) hpi

private def oaTraj : CCRMTrajectory obstacleAvoidanceParams 0 10 where
  hu₀ := by norm_num
  x_p := fun _ ↦ 0
  x_m := oaCurve
  θ_hat_x := fun _ ↦ obstacleAvoidanceParams.θ_x_star
  θ_hat_r := fun _ ↦ obstacleAvoidanceParams.θ_r_star
  Λ_hat := fun _ ↦ obstacleAvoidanceParams.Λ
  r_s := fun _ ↦ 0
  r_s' := fun _ ↦ 0
  hx_p_deriv := fun t _ ↦ by
    have h0 : obstacleAvoidanceParams.A_p.toEuclideanLin 0 +
        (obstacleAvoidanceParams.B_p * obstacleAvoidanceParams.Λ).toEuclideanLin
          (vecSat 10 (obstacleAvoidanceParams.θ_x_star.toEuclideanLin 0 +
            obstacleAvoidanceParams.θ_r_star.toEuclideanLin 0)) = 0 := by
      simp only [map_zero, add_zero, vecSat_of_le (by simp : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 10)]
    rw [h0]; exact hasDerivAt_const t 0
  hx_m_deriv := fun t _ ↦ by
    rw [map_zero, map_zero, map_zero, add_zero, add_zero]
    refine (oaCurve_hasDerivAt t).congr_deriv ?_
    rw [satResidual_of_le (by simp : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 10),
      obstacleAvoidanceParams_Am, obstacleAvoidanceParams_L]
    ext i; fin_cases i <;>
      simp [obstacleAvoidanceAm, obstacleAvoidanceL, oaCurve,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
  hθ_x_deriv := fun t _ ↦ by
    have hz : obstacleAvoidanceParams.Γ_x *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := by simp
    rw [hz, Matrix.vecMulVec_zero, neg_zero]; exact hasDerivAt_const t _
  hθ_r_deriv := fun t _ ↦ by
    have hz : obstacleAvoidanceParams.Γ_r *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := by simp
    rw [hz, Matrix.vecMulVec_zero, neg_zero]; exact hasDerivAt_const t _
  hΛ_hat_deriv := fun t _ ↦ by
    simp only [map_zero, add_zero,
      satResidual_of_le (by simp : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 10)]
    have hz : obstacleAvoidanceParams.Γ_Λ *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := by simp
    rw [hz, Matrix.vecMulVec_zero]; exact hasDerivAt_const t _
  hr_s_deriv := fun t _ ↦ hasDerivAt_const t 0
  hr_s_bdd := ⟨0, fun _ _ ↦ by simp⟩
  hr_s'_bdd := ⟨0, fun _ _ ↦ by simp⟩

/-- Non-degenerate closed-loop CCRM witness for the planar obstacle avoidance system. -/
theorem exists_obstacleAvoidance_ccrm_witness :
    let h := obstacleAvoidanceBarrier !₂[3, 0] 1
    ∃ (traj : CCRMTrajectory obstacleAvoidanceParams 0 10) (γ Δ κ₁ κ₂ e₀ Δu₀ T : ℝ),
      (∀ t ≥ (0 : ℝ), traj.x_p t ≠ traj.x_m t) ∧
      0 < γ ∧ 0 < Δ ∧ 0 ≤ κ₁ ∧ 0 ≤ κ₂ ∧ 0 ≤ T ∧
      (∀ t ≥ (0 : ℝ),
        ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖) ∧
      (∀ t ≥ (0 : ℝ), |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖) ∧
      (∀ t ≥ (0 : ℝ), IsCCRMCBFQPFeasible h obstacleAvoidanceParams.A_m obstacleAvoidanceParams.L
        obstacleAvoidanceParams.B_p obstacleAvoidanceParams.B_m (traj.Λ_hat t) (traj.x_m t)
        (traj.stateError t) (traj.satDisturbance t) e₀ Δu₀ (fun s ↦ γ * s) Δ (traj.r_s t)) ∧
      (∀ t ≥ (0 : ℝ) + T,
        ccrmSafetyResidual obstacleAvoidanceParams traj h e₀ Δu₀ γ κ₁ κ₂ t ≤ Δ) ∧
      (∃ h₀ : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) (0 + T), h₀ ≤ h (traj.x_p t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (0 + T),
          ccrmSafetyResidual obstacleAvoidanceParams traj h e₀ Δu₀ γ κ₁ κ₂ t ≤ γ * h₀)) ∧
      (∀ t ≥ (0 : ℝ), traj.x_p t ∈ zeroSuperlevelSet Set.univ h) ∧
      Tendsto traj.stateError atTop (𝓝 0) := by
  dsimp only
  let h := obstacleAvoidanceBarrier !₂[3, 0] 1
  have hex_eq : ∀ t : ℝ, oaTraj.stateError t = !₂[-(1 / 10 : ℝ) * Real.exp (-2 * t), 0] :=
    fun t ↦ by
    change (0 : EuclideanSpace ℝ (Fin 2)) - oaCurve t = _
    ext i; fin_cases i <;> simp [oaCurve]
  have hex_norm : ∀ t : ℝ, ‖oaTraj.stateError t‖ = (1 / 10 : ℝ) * Real.exp (-2 * t) := fun t ↦ by
    have hneg : -(1 / 10 : ℝ) * Real.exp (-2 * t) < 0 := by
      have := Real.exp_pos (-2 * t); linarith
    rw [hex_eq, fin2_norm_fst, abs_of_neg hneg]; ring
  have hdu0 : ∀ t : ℝ, oaTraj.satDisturbance t = 0 := fun _ ↦ satResidual_of_le (by
    change ‖obstacleAvoidanceParams.θ_x_star.toEuclideanLin 0 +
      obstacleAvoidanceParams.θ_r_star.toEuclideanLin 0‖ ≤ 10
    rw [map_zero, map_zero, add_zero, norm_zero]; norm_num)
  have hex_lim : Tendsto oaTraj.stateError atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε; refine ⟨ε⁻¹, fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := (inv_pos.mpr hε).le.trans ht
    have h1 : 2 * t + 1 ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have hprod : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
    have hmul : 1 ≤ Real.exp (2 * t) * ε := calc
      1 = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ ≤ (2 * t + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ ≤ Real.exp (2 * t) * ε := mul_le_mul_of_nonneg_right h1 hε.le
    have hexp_le : Real.exp (-2 * t) ≤ ε := by nlinarith [Real.exp_pos (-2 * t)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hex_norm]; linarith
  have hgrad_lip : ∀ t ≥ (0 : ℝ),
      ‖fderiv ℝ h (oaTraj.x_p t) - fderiv ℝ h (oaTraj.x_m t)‖ ≤ 2 * ‖oaTraj.stateError t‖ :=
    fun t _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [sub_apply, fderiv_obstacleAvoidanceBarrier, fderiv_obstacleAvoidanceBarrier]
      have hlin : (2 • innerSL ℝ (oaTraj.x_p t - !₂[3, 0])) v -
          (2 • innerSL ℝ (oaTraj.x_m t - !₂[3, 0])) v = 2 * ⟪oaTraj.stateError t, v⟫_ℝ := by
        simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
          CCRMTrajectory.stateError_def]
        rw [← mul_sub, ← inner_sub_left,
          show (oaTraj.x_p t - !₂[3, 0]) - (oaTraj.x_m t - !₂[3, 0]) =
            oaTraj.x_p t - oaTraj.x_m t by abel]
      rw [hlin, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc 2 * |⟪oaTraj.stateError t, v⟫_ℝ|
          ≤ 2 * (‖oaTraj.stateError t‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
        _ = 2 * ‖oaTraj.stateError t‖ * ‖v‖ := by ring
  have hbar_lip : ∀ t ≥ (0 : ℝ),
      |h (oaTraj.x_p t) - h (oaTraj.x_m t)| ≤ 8 * ‖oaTraj.stateError t‖ := fun t ht ↦ by
    obtain ⟨s, hs_eq⟩ : ∃ s, s = (1 / 10 : ℝ) * Real.exp (-2 * t) := ⟨_, rfl⟩
    have hs_pos : 0 < s := by rw [hs_eq]; positivity
    have hs_le : s ≤ 1 / 10 := by
      have := Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0); linarith
    have hdiff : h (oaTraj.x_p t) - h (oaTraj.x_m t) = s * (6 - s) := by
      change ‖(0 : EuclideanSpace ℝ (Fin 2)) - !₂[3, 0]‖ ^ 2 - 1 ^ 2 -
        (‖oaCurve t - !₂[3, 0]‖ ^ 2 - 1 ^ 2) = _
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [oaCurve, hs_eq, PiLp.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hdiff, abs_of_nonneg (by nlinarith), hex_norm, ← hs_eq]; nlinarith
  have hqp : ∀ t ≥ (0 : ℝ), IsCCRMCBFQPFeasible h obstacleAvoidanceParams.A_m
      obstacleAvoidanceParams.L obstacleAvoidanceParams.B_p obstacleAvoidanceParams.B_m
      (oaTraj.Λ_hat t) (oaTraj.x_m t) (oaTraj.stateError t) (oaTraj.satDisturbance t) 10 10
      (fun r ↦ 10 * r) 1 (oaTraj.r_s t) := fun t ht ↦ by
    obtain ⟨s, hs_eq⟩ : ∃ s, s = (1 / 10 : ℝ) * Real.exp (-2 * t) := ⟨_, rfl⟩
    have hs_pos : 0 < s := by rw [hs_eq]; positivity
    have hs_le : s ≤ 1 / 10 := by
      have := Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0); linarith
    have hex_s : ‖oaTraj.stateError t‖ = s := (hex_norm t).trans hs_eq.symm
    have hdrift : ccrmFilterDrift obstacleAvoidanceParams.A_m obstacleAvoidanceParams.L
        obstacleAvoidanceParams.B_p (oaTraj.Λ_hat t) (oaTraj.x_m t) (oaTraj.stateError t)
        (oaTraj.satDisturbance t) 10 10 +
        obstacleAvoidanceParams.B_m.toEuclideanLin (oaTraj.r_s t) =
        !₂[-2 * s, 0] := by
      rw [ccrmFilterDrift_def, vecSat_of_le (by linarith), hdu0,
        vecSat_of_le (by simp : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 10), map_zero, add_zero,
        obstacleAvoidanceParams_Am, obstacleAvoidanceParams_Bm, obstacleAvoidanceParams_L]
      change obstacleAvoidanceAm.toEuclideanLin (oaCurve t) +
        obstacleAvoidanceL.toEuclideanLin (0 - oaCurve t) +
        obstacleAvoidanceBm.toEuclideanLin 0 = _
      ext i; fin_cases i <;>
        simp [obstacleAvoidanceAm, obstacleAvoidanceBm, obstacleAvoidanceL, oaCurve, hs_eq,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
    rw [isCCRMCBFQPFeasible_iff, hdrift, fderiv_obstacleAvoidanceBarrier]
    have hhm : h (oaTraj.x_m t) = (s - 3) ^ 2 - 1 := by
      change ‖oaCurve t - !₂[3, 0]‖ ^ 2 - 1 ^ 2 = _
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [oaCurve, hs_eq]
    have hinner : (2 • innerSL ℝ (oaTraj.x_m t - !₂[3, 0])) (!₂[-2 * s, 0]) =
        2 * (s - 3) * (-2 * s) := by
      simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
      change 2 * ⟪oaCurve t - !₂[3, 0], (!₂[-2 * s, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = _
      simp [oaCurve, hs_eq, PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hhm, hinner]; nlinarith
  have hres_le : ∀ t ≥ (0 : ℝ),
      ccrmSafetyResidual obstacleAvoidanceParams oaTraj h 10 10 10 2 8 t ≤
        (94 / 10 : ℝ) * Real.exp (-2 * t) := fun t ht ↦ by
    obtain ⟨s, hs_eq⟩ : ∃ s, s = (1 / 10 : ℝ) * Real.exp (-2 * t) := ⟨_, rfl⟩
    have hs_pos : 0 < s := by rw [hs_eq]; positivity
    have hs_le : s ≤ 1 / 10 := by
      have := Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0); linarith
    have hex_s : ‖oaTraj.stateError t‖ = s := (hex_norm t).trans hs_eq.symm
    have hmis0 : ccrmFilterMismatch obstacleAvoidanceParams.L obstacleAvoidanceParams.B_p
        (oaTraj.Λ_hat t) (oaTraj.stateError t) (oaTraj.satDisturbance t) 10 10 = 0 := by
      rw [ccrmFilterMismatch_def, hdu0, satResidual_of_le (by linarith),
        satResidual_of_le (by simp), map_zero, map_zero, add_zero]
    have hfd_le : ‖fderiv ℝ h (oaTraj.x_m t)‖ ≤ 6 := by
      rw [fderiv_obstacleAvoidanceBarrier]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, Real.norm_eq_abs,
        abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hxmc_sq : ‖oaTraj.x_m t - !₂[3, 0]‖ ^ 2 ≤ 9 := by
        change ‖oaCurve t - !₂[3, 0]‖ ^ 2 ≤ 9
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [oaCurve, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← hs_eq]; nlinarith
      have hxmc : ‖oaTraj.x_m t - !₂[3, 0]‖ ≤ 3 := by
        nlinarith [norm_nonneg (oaTraj.x_m t - !₂[3, 0])]
      calc 2 * |⟪oaTraj.x_m t - !₂[3, 0], v⟫_ℝ|
          ≤ 2 * (‖oaTraj.x_m t - !₂[3, 0]‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
        _ ≤ 2 * (3 * ‖v‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hxmc (norm_nonneg v)) two_pos.le
        _ = 6 * ‖v‖ := by ring
    have heu0 : oaTraj.controlError t = 0 := sub_self _
    have hvel_norm : ‖ccrmVelPerturb obstacleAvoidanceParams oaTraj t‖ = 2 * s := by
      have heq : ccrmVelPerturb obstacleAvoidanceParams oaTraj t = !₂[2 * s, 0] := by
        rw [ccrmVelPerturb_def, heu0, hdu0, map_zero, map_zero, add_zero, add_zero,
          obstacleAvoidanceParams_Am, obstacleAvoidanceParams_L]
        change (obstacleAvoidanceAm - obstacleAvoidanceL).toEuclideanLin (0 - oaCurve t) = _
        ext i; fin_cases i <;>
          simp [obstacleAvoidanceAm, obstacleAvoidanceL, oaCurve, hs_eq,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
      rw [heq, fin2_norm_fst, abs_of_pos (by positivity)]
    have hc1_norm : ‖obstacleAvoidanceParams.A_m.toEuclideanLin (oaTraj.x_m t) +
        obstacleAvoidanceParams.B_m.toEuclideanLin (oaTraj.r_s t)‖ = s := by
      have heq : obstacleAvoidanceParams.A_m.toEuclideanLin (oaTraj.x_m t) +
          obstacleAvoidanceParams.B_m.toEuclideanLin (oaTraj.r_s t) = !₂[-s, 0] := by
        rw [obstacleAvoidanceParams_Am, obstacleAvoidanceParams_Bm]
        change obstacleAvoidanceAm.toEuclideanLin (oaCurve t) +
          obstacleAvoidanceBm.toEuclideanLin 0 = _
        ext i; fin_cases i <;>
          simp [obstacleAvoidanceAm, obstacleAvoidanceBm, oaCurve, hs_eq,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [heq, fin2_norm_fst, abs_of_neg (by linarith), neg_neg]
    have hc2_norm : ‖obstacleAvoidanceParams.L.toEuclideanLin (oaTraj.stateError t)‖ = s := by
      have heq : obstacleAvoidanceParams.L.toEuclideanLin (oaTraj.stateError t) =
          oaTraj.stateError t := by
        rw [obstacleAvoidanceParams_L]; ext i; simp [obstacleAvoidanceL, Matrix.toEuclideanLin]
      rw [heq, hex_s]
    rw [ccrmSafetyResidual_def, hmis0, norm_zero, mul_zero, add_zero, hex_s, hvel_norm,
      hc1_norm, hc2_norm, hdu0, map_zero, norm_zero, hs_eq]
    nlinarith
  have htail : ∀ t ≥ (0 : ℝ) + 5,
      ccrmSafetyResidual obstacleAvoidanceParams oaTraj h 10 10 10 2 8 t ≤ 1 := fun t ht ↦ by
    have h11 : (11 : ℝ) ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have hprod : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
    have h11_mul : Real.exp (-2 * t) * 11 ≤ 1 := by nlinarith [Real.exp_pos (-2 * t)]
    linarith [hres_le t (by linarith)]
  have hxp_8 : ∀ t : ℝ, h (oaTraj.x_p t) = 8 := fun _ ↦ by
    change ‖(0 : EuclideanSpace ℝ (Fin 2)) - !₂[3, 0]‖ ^ 2 - 1 ^ 2 = 8
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have htrans : ∃ h₀ : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) (0 + 5), h₀ ≤ h (oaTraj.x_p t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (0 + 5),
        ccrmSafetyResidual obstacleAvoidanceParams oaTraj h 10 10 10 2 8 t ≤ 10 * h₀) := by
    refine ⟨8, fun t _ ↦ by rw [hxp_8], fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    linarith [hres_le t ht.1]
  have hh_c1 : ContDiff ℝ 1 h := (obstacleAvoidanceBarrier_contDiff !₂[3, 0] 1).of_le le_top
  obtain ⟨hsafe, _⟩ := theorem_safe_ccrm_adaptive_controller obstacleAvoidanceParams oaTraj hh_c1
    (γ_fn := fun _ ↦ 10) continuousOn_const (fun _ _ ↦ by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hgrad_lip hbar_lip hqp htail htrans hex_lim
  refine ⟨oaTraj, 10, 1, 2, 8, 10, 10, 5,
    fun t _ heq ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      simp [oaTraj, oaCurve] at h0,
    by norm_num, zero_lt_one, by norm_num, by norm_num, by norm_num,
    hgrad_lip, hbar_lip, hqp, htail, htrans, hsafe, hex_lim⟩

/-- Missile pitch plant matrix `A_p(ΔA_p)` parameterized by static deviation `ΔA_p`. -/
def missilePitchApMatrix (ΔA_p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ΔA_p • !![-(8757 / 10000 : ℝ), 1; -(68921 / 1000 : ℝ), 0]
/-- Missile pitch control effectiveness input matrix `B_p`. -/
def missilePitchBpMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  !![-(1531 / 10000 : ℝ); -(742313 / 10000 : ℝ)]
/-- Missile pitch LQR-designed reference-model matrix `A_m`. -/
def missileRefAMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(8707 / 10000 : ℝ), 9927 / 10000; -(655877 / 10000 : ℝ), -(35903 / 10000 : ℝ)]
/-- Missile pitch reference-model input matrix `B_m`. -/
def missileRefBmMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1395 / 10000, -(364 / 10000 : ℝ); 682893 / 10000, -(177947 / 10000 : ℝ)]

/-- `missileRefAMatrix` is Hurwitz-stable (`tr(A_m) = -4.461 < 0`, `det(A_m) = 68.234984 > 0`). -/
theorem missileRefAMatrix_isHurwitzStable : missileRefAMatrix.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  exact ⟨by simp [missileRefAMatrix, Matrix.trace, Fin.sum_univ_two]; norm_num,
    by simp [missileRefAMatrix, Matrix.det_fin_two]; norm_num⟩

/-- Missile angle-of-attack safety barrier `h_α(x) = α_max - α` where `α = x 0`. -/
def missileAoABarrier (α_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := α_max - x 0

theorem missileAoABarrier_def (α_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    missileAoABarrier α_max x = α_max - x 0 := rfl

/-- Smoothness of the missile angle-of-attack safety barrier `missileAoABarrier`. -/
theorem missileAoABarrier_contDiff (α_max : ℝ) : ContDiff ℝ ⊤ (missileAoABarrier α_max) :=
  contDiff_const.sub ((ContinuousLinearMap.proj (0 : Fin 2)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff

/-- Fréchet derivative of `missileAoABarrier α_max` at `x`. -/
theorem fderiv_missileAoABarrier (α_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (missileAoABarrier α_max) x =
      -((ContinuousLinearMap.proj (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap) :=
  (((ContinuousLinearMap.proj (0 : Fin 2)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).hasFDerivAt.const_sub α_max).fderiv

end SimulationModels

end Papers.arxiv_2309_05533
