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

public import Papers.arxiv_2309_05533.Preliminaries
public import Papers.arxiv_2309_05533.OMRACStability

import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.Analysis.ODE.ScalarComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Open-Loop Reference Model Adaptive Control: Safety Guarantees and Error-Based Relaxation

This module formalizes Section III.B (`Safe_OMRAC.tex`, Eqs. `(27)`–`(39)` and Theorem `3`) and
Appendix A (`ExtendedDerivation1.tex`, Eqs. `(54)`–`(66)`) of Johannes Autenrieb and
Anuradha M. Annaswamy, *Safe and Stable Adaptive Control for a Class of Dynamic Systems*
(`arXiv:2309.05533v1`), under standard Lean axioms:

1. **Error-Based Relaxation (EBR) gain** (`ebrGain`): Gaussian error-dependent barrier relaxation
   $\gamma(e_h) = \gamma_0 e^{-(\varepsilon e_h)^2}$, establishing positivity, upper bound
   $\gamma(e_h) \le \gamma_0$, symmetry/monotonicity in $|e_h|$, continuity, and convergence to
   $\gamma_0$ as $e_h \to 0$.
2. **Time-varying linear-gain ZBF comparison lemma** (`nonneg_of_hasDerivAt_ge_neg_mul`):
   integrating-factor lower bound via `TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg`
   showing $\dot{\varphi}(t) \ge -\gamma(t)\varphi(t)$ and $\varphi(t_0) \ge 0$ imply
   $\varphi(t) \ge 0$ for all $t \ge t_0$.
3. **Barrier derivative decomposition and safety residual** (`omracRefVel`, `omracVelErr`,
   `omracBarrierErr`, `omrac_barrier_hasDerivAt`, `omrac_barrier_deriv_eq_ref_add_perturbation`,
   `omracSafetyResidual`, `omrac_barrier_deriv_ge_residual_bound`,
   `tendsto_omracSafetyResidual_zero`, `exists_tail_time_residual_le_of_pos_margin`): exact
   decomposition $\dot{h}_p = b_0(a_1 + \bar{e})$, residual lower bound
   $\dot{h}_p \ge -\gamma_t h(x_p) + \Delta - \bar{F}(t)$, asymptotic convergence
   $\lim_{t \to \infty} \bar{F}(t) = 0$ via compactness of closed balls in $\mathbb{R}^n$, and
   existence of a finite transient horizon $T \ge 0$ with $\bar{F}(t) \le \Delta$ for
   $t \ge t_0 + T$ whenever $\Delta > 0$.
4. **Closed-loop OMRAC safety and EBR synthesis** (`theorem_safe_basic_adaptive_controller`,
   `theorem_safe_basic_adaptive_controller_of_lipschitz`,
   `theorem_safe_basic_adaptive_controller_ebr`): positive invariance of the safe superlevel set
   $S = \{x \in \mathbb{R}^n \mid h(x) \ge 0\}$ along closed-loop adaptive trajectories and
   asymptotic convergence $\lim_{t \to \infty} e_h(t) = 0$.
5. **Non-vacuity benchmark witness** (`exists_safe_omrac_witness_fin2`): concrete `n = 2, m = 1`
   uncertain OMRAC system with nonlinear quadratic barrier $h(x) = 15 - \|x\|^2$, nontrivial
   gradient, active transient adaptation horizon $T = 5$, strict interior safety $h(x_p(t)) > 0$,
   and $\lim_{t \to \infty} e_h(t) = 0$.

## Main declarations

- `ebrGain`, `ebrGain_def`, `ebrGain_pos`, `ebrGain_nonneg`, `ebrGain_le`, `ebrGain_zero`,
  `ebrGain_antitone_abs`, `continuous_ebrGain`, `tendsto_ebrGain_at_zero`.
- `nonneg_of_hasDerivAt_ge_neg_mul`.
- `omracRefVel`, `omracVelErr`, `omracBarrierErr`, `omrac_plant_vel_eq`,
  `omrac_barrier_hasDerivAt`, `omrac_barrier_deriv_eq_ref_add_perturbation`,
  `omracSafetyResidual`, `omracSafetyResidual_nonneg`, `omracSafetyResidual_ebr_le`,
  `omrac_barrier_deriv_ge_residual_bound`, `omrac_tail_zbf_ineq`,
  `tendsto_omracSafetyResidual_zero`, `exists_tail_time_residual_le_of_pos_margin`.
- `theorem_safe_basic_adaptive_controller_timeVarying`,
  `theorem_safe_basic_adaptive_controller`,
  `theorem_safe_basic_adaptive_controller_of_lipschitz`,
  `theorem_safe_basic_adaptive_controller_ebr`.
- `exists_safe_omrac_witness_fin2`.

## Source correspondence

- `Safe_OMRAC.tex` (Section III.B):
  - Eqs. `(27)`–`(28)`:
    `omracRefVel`, `omrac_tail_zbf_ineq`.
  - Eqs. `(29)`–`(31)`: `omracVelErr`, `omrac_plant_vel_eq`,
    `omrac_barrier_hasDerivAt`, `omrac_barrier_deriv_eq_ref_add_perturbation`.
  - Eqs. `(32)`–`(36)`: `omracSafetyResidual`,
    `omrac_barrier_deriv_ge_residual_bound`, `tendsto_omracSafetyResidual_zero`,
    `exists_tail_time_residual_le_of_pos_margin`.
  - Eqs. `(37)`–`(38)` and Theorem `3`: `omracBarrierErr`,
    `theorem_safe_basic_adaptive_controller`,
    `theorem_safe_basic_adaptive_controller_of_lipschitz`.
  - Eq. `(39)`: `ebrGain`, `ebrGain_pos`, `ebrGain_le`,
    `ebrGain_zero`, `ebrGain_antitone_abs`, `continuous_ebrGain`, `tendsto_ebrGain_at_zero`,
    `theorem_safe_basic_adaptive_controller_ebr`.
- `ExtendedDerivation1.tex` (Appendix A):
  - Eqs. `(54)`–`(66)` (including `\label{hp_bo_a1_e}`): `omrac_plant_vel_eq`,
    `omrac_barrier_hasDerivAt`, `omrac_barrier_deriv_eq_ref_add_perturbation`,
    `omrac_barrier_deriv_ge_residual_bound`, `theorem_safe_basic_adaptive_controller`.

## Formalization Notes

None in the safety bounds, Theorem 3 sufficiency conditions, and error-based relaxation results
formalized in this module.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2309_05533

/-! ### 1. Error-Based Relaxation (EBR) Gain -/

section EBRGain

/-- Error-Based Relaxation (EBR) barrier gain `γ(e_h) = γ₀ * exp(-((ε * e_h) ^ 2))`. -/
def ebrGain (γ₀ ε e_h : ℝ) : ℝ :=
  γ₀ * Real.exp (-((ε * e_h) ^ 2))

/-- Definitional unfolding of `ebrGain`. -/
theorem ebrGain_def (γ₀ ε e_h : ℝ) :
    ebrGain γ₀ ε e_h = γ₀ * Real.exp (-((ε * e_h) ^ 2)) := rfl

/-- When `0 < γ₀`, `ebrGain γ₀ ε e_h` is strictly positive for all `ε` and `e_h`. -/
theorem ebrGain_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (ε e_h : ℝ) :
    0 < ebrGain γ₀ ε e_h :=
  mul_pos hγ₀ (Real.exp_pos _)

/-- When `0 ≤ γ₀`, `ebrGain γ₀ ε e_h` is nonnegative for all `ε` and `e_h`. -/
theorem ebrGain_nonneg {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (ε e_h : ℝ) :
    0 ≤ ebrGain γ₀ ε e_h :=
  mul_nonneg hγ₀ (Real.exp_pos _).le

/-- When `0 ≤ γ₀`, `ebrGain γ₀ ε e_h` is bounded above by the nominal gain `γ₀`. -/
theorem ebrGain_le {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (ε e_h : ℝ) :
    ebrGain γ₀ ε e_h ≤ γ₀ := by
  have hexp : Real.exp (-((ε * e_h) ^ 2)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg _))
  simpa only [ebrGain_def, mul_one] using mul_le_mul_of_nonneg_left hexp hγ₀

/-- At zero barrier error `e_h = 0`, `ebrGain γ₀ ε 0` recovers the nominal gain `γ₀`. -/
@[simp, grind =]
theorem ebrGain_zero (γ₀ ε : ℝ) :
    ebrGain γ₀ ε 0 = γ₀ := by
  simp [ebrGain]

/-- When `0 ≤ γ₀`, `ebrGain γ₀ ε` is antitone with respect to the barrier error magnitude
`|e_h|`. -/
theorem ebrGain_antitone_abs {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (ε : ℝ) {e₁ e₂ : ℝ} (he : |e₁| ≤ |e₂|) :
    ebrGain γ₀ ε e₂ ≤ ebrGain γ₀ ε e₁ := by
  have hmul : |ε * e₁| ≤ |ε * e₂| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg ε)
  have hsq : (ε * e₁) ^ 2 ≤ (ε * e₂) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmul 2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsq)) hγ₀

/-- `ebrGain γ₀ ε` is continuous on `ℝ`. -/
theorem continuous_ebrGain (γ₀ ε : ℝ) :
    Continuous (ebrGain γ₀ ε) :=
  continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).pow 2).neg)

/-- As `e_h → 0`, `ebrGain γ₀ ε e_h` converges to `γ₀`. -/
theorem tendsto_ebrGain_at_zero (γ₀ ε : ℝ) :
    Tendsto (ebrGain γ₀ ε) (𝓝 0) (𝓝 γ₀) := by
  simpa using (continuous_ebrGain γ₀ ε).tendsto 0

end EBRGain

/-! ### 2. Time-Varying Linear-Gain Comparison Lemma -/

section TimeVaryingComparison

/-- **Time-varying linear-gain comparison lemma**: if `φ` is continuous on `[t₀, ∞)`, `γ` is
continuous on `[t₀, ∞)`, `φ` has derivative `φ' t ≥ -γ t * φ t` for all `t ≥ t₀`, and
`0 ≤ φ t₀`, then `0 ≤ φ t` for all `t ≥ t₀`. -/
theorem nonneg_of_hasDerivAt_ge_neg_mul {t₀ : ℝ} {φ φ' γ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ici t₀))
    (hγ_cont : ContinuousOn γ (Set.Ici t₀))
    (hφ_deriv : ∀ t ≥ t₀, HasDerivAt φ (φ' t) t)
    (hineq : ∀ t ≥ t₀, -γ t * φ t ≤ φ' t)
    (hφ₀ : 0 ≤ φ t₀) :
    ∀ t ≥ t₀, 0 ≤ φ t := by
  intro t ht
  have hγ_icc : ContinuousOn γ (Set.Icc t₀ t) :=
    hγ_cont.mono Set.Icc_subset_Ici_self
  have hγ_uicc : ContinuousOn γ (Set.uIcc t₀ t) := by
    rwa [Set.uIcc_of_le ht]
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
    (hφ_cont.mono Set.Icc_subset_Ici_self)
    (hγ_icc.mono Set.Ioo_subset_Icc_self)
    hγ_uicc.intervalIntegrable
    (fun s hs ↦ hφ_deriv s hs.1.le)
    (fun s hs ↦ by linarith [hineq s hs.1.le])
  exact (mul_nonneg hφ₀ (Real.exp_pos _).le).trans hcmp

end TimeVaryingComparison

/-! ### 3. Barrier Derivative Decomposition and Safety Residual -/

section BarrierDecomposition

/-- Reference-model velocity vector `a₁(t) = A_m x_m(t) + B_m r_s(t)`. -/
def omracRefVel {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t)

/-- Definitional unfolding of `omracRefVel`. -/
theorem omracRefVel_def {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) :
    omracRefVel params traj t =
      params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t) := rfl

/-- Closed-loop velocity error vector `ē(t) = A_m e_x(t) + B_p Λ e_u(t)`. -/
def omracVelErr {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  params.A_m.toEuclideanLin (traj.stateError t) +
    (params.B_p * params.Λ).toEuclideanLin (traj.controlError t)

/-- Definitional unfolding of `omracVelErr`. -/
theorem omracVelErr_def {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) :
    omracVelErr params traj t =
      params.A_m.toEuclideanLin (traj.stateError t) +
        (params.B_p * params.Λ).toEuclideanLin (traj.controlError t) := rfl

/-- Barrier value discrepancy `e_h(t) = h(x_p(t)) - h(x_m(t))` between plant and reference model. -/
def omracBarrierErr {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (traj : OMRACTrajectory params t₀) (t : ℝ) : ℝ :=
  h (traj.x_p t) - h (traj.x_m t)

/-- Definitional unfolding of `omracBarrierErr`. -/
theorem omracBarrierErr_def {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (traj : OMRACTrajectory params t₀) (t : ℝ) :
    omracBarrierErr h traj t = h (traj.x_p t) - h (traj.x_m t) := rfl

/-- Algebraic identity expressing the closed-loop plant velocity
`A_p x_p(t) + B_p Λ (θ̂_x(t) x_p(t) + θ̂_r(t) r_s(t))` as `omracRefVel + omracVelErr`. -/
theorem omrac_plant_vel_eq {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) :
    params.A_p.toEuclideanLin (traj.x_p t) +
      (params.B_p * params.Λ).toEuclideanLin
        ((traj.θ_hat_x t).toEuclideanLin (traj.x_p t) +
          (traj.θ_hat_r t).toEuclideanLin (traj.r_s t)) =
    omracRefVel params traj t + omracVelErr params traj t := by
  have hmx : params.A_m = params.A_p + params.B_p * params.Λ * params.θ_x_star := params.hMatch_x
  have hmr : params.B_m = params.B_p * params.Λ * params.θ_r_star := params.hMatch_r
  ext i
  change (params.A_p.toEuclideanLin (traj.x_p t) +
      (params.B_p * params.Λ).toEuclideanLin
        ((traj.θ_hat_x t).toEuclideanLin (traj.x_p t) +
          (traj.θ_hat_r t).toEuclideanLin (traj.r_s t))) i =
    (params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t) +
      (params.A_m.toEuclideanLin (traj.x_p t - traj.x_m t) +
        (params.B_p * params.Λ).toEuclideanLin
          (((traj.θ_hat_x t).toEuclideanLin (traj.x_p t) +
              (traj.θ_hat_r t).toEuclideanLin (traj.r_s t)) -
            (params.θ_x_star.toEuclideanLin (traj.x_p t) +
              params.θ_r_star.toEuclideanLin (traj.r_s t))))) i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
    hmx, hmr, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec,
    Pi.add_apply, Pi.sub_apply]
  abel

/-- Chain-rule derivative of `s ↦ h (traj.x_p s)` at `t ≥ t₀` along the closed-loop OMRAC plant
trajectory. -/
theorem omrac_barrier_hasDerivAt {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (hh_diff : DifferentiableAt ℝ h (traj.x_p t)) (ht : t ≥ t₀) :
    HasDerivAt (fun s ↦ h (traj.x_p s))
      (fderiv ℝ h (traj.x_p t) (omracRefVel params traj t + omracVelErr params traj t)) t :=
  hh_diff.hasFDerivAt.comp_hasDerivAt t
    ((traj.hx_p_deriv t ht).congr_deriv (omrac_plant_vel_eq params traj t))

/-- Exact algebraic decomposition of `D h(x_p(t))(a₁(t) + ē(t))` into the reference-model Lie
derivative `D h(x_m(t))(a₁(t))` plus gradient and velocity error perturbations. -/
theorem omrac_barrier_deriv_eq_ref_add_perturbation {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    fderiv ℝ h (traj.x_p t) (omracRefVel params traj t + omracVelErr params traj t) =
      fderiv ℝ h (traj.x_m t) (omracRefVel params traj t) +
        fderiv ℝ h (traj.x_m t) (omracVelErr params traj t) +
        (fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t))
          (omracVelErr params traj t + omracRefVel params traj t) := by
  simp only [sub_apply, map_add]
  abel

/-- Safety residual `F̄(t)` bounding the mismatch between the plant barrier derivative and the
reference-model ZCBF condition. -/
def omracSafetyResidual {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ_t κ₁ κ₂ t : ℝ) : ℝ :=
  γ_t * κ₂ * ‖traj.stateError t‖ +
    ‖fderiv ℝ h (traj.x_m t)‖ * ‖omracVelErr params traj t‖ +
    κ₁ * ‖traj.stateError t‖ * (‖omracVelErr params traj t‖ + ‖omracRefVel params traj t‖)

/-- Definitional unfolding of `omracSafetyResidual`. -/
theorem omracSafetyResidual_def {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ_t κ₁ κ₂ t : ℝ) :
    omracSafetyResidual params traj h γ_t κ₁ κ₂ t =
      γ_t * κ₂ * ‖traj.stateError t‖ +
        ‖fderiv ℝ h (traj.x_m t)‖ * ‖omracVelErr params traj t‖ +
        κ₁ * ‖traj.stateError t‖ *
          (‖omracVelErr params traj t‖ + ‖omracRefVel params traj t‖) := rfl

/-- `omracSafetyResidual` is nonnegative whenever `0 ≤ γ_t`, `0 ≤ κ₁`, and `0 ≤ κ₂`. -/
theorem omracSafetyResidual_nonneg {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {γ_t κ₁ κ₂ : ℝ} (hγ : 0 ≤ γ_t) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (t : ℝ) :
    0 ≤ omracSafetyResidual params traj h γ_t κ₁ κ₂ t := by
  rw [omracSafetyResidual_def]
  have h1 : 0 ≤ γ_t * κ₂ * ‖traj.stateError t‖ := by positivity
  have h2 : 0 ≤ ‖fderiv ℝ h (traj.x_m t)‖ * ‖omracVelErr params traj t‖ := by positivity
  have h3 : 0 ≤ κ₁ * ‖traj.stateError t‖ *
      (‖omracVelErr params traj t‖ + ‖omracRefVel params traj t‖) := by positivity
  linarith

/-- Substituting the EBR gain `ebrGain γ₀ ε e_h` (`0 ≤ γ₀`) never increases `omracSafetyResidual`
relative to the constant gain `γ₀` when `0 ≤ κ₂`. -/
theorem omracSafetyResidual_ebr_le {n m : ℕ} (params : OMRACParams n m) {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {γ₀ κ₂ : ℝ} (hγ₀ : 0 ≤ γ₀) (hκ₂ : 0 ≤ κ₂) (ε κ₁ t : ℝ) :
    omracSafetyResidual params traj h (ebrGain γ₀ ε (omracBarrierErr h traj t)) κ₁ κ₂ t ≤
      omracSafetyResidual params traj h γ₀ κ₁ κ₂ t := by
  simp only [omracSafetyResidual_def]
  have hle := ebrGain_le hγ₀ ε (omracBarrierErr h traj t)
  have hmul : ebrGain γ₀ ε (omracBarrierErr h traj t) * κ₂ * ‖traj.stateError t‖ ≤
      γ₀ * κ₂ * ‖traj.stateError t‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hκ₂) (norm_nonneg _)
  linarith

/-- Pointwise residual lower bound on the plant barrier derivative `D h(x_p(t))(a₁(t) + ē(t))`. -/
theorem omrac_barrier_deriv_ge_residual_bound {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {γ_t Δ κ₁ κ₂ t : ℝ}
    (href_zcbf : -γ_t * h (traj.x_m t) + Δ ≤
      fderiv ℝ h (traj.x_m t) (omracRefVel params traj t))
    (hγ : 0 ≤ γ_t) (hκ₁ : 0 ≤ κ₁)
    (hgrad_lip : ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖)
    (hbar_lip : |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖) :
    -γ_t * h (traj.x_p t) + Δ - omracSafetyResidual params traj h γ_t κ₁ κ₂ t ≤
      fderiv ℝ h (traj.x_p t) (omracRefVel params traj t + omracVelErr params traj t) := by
  have h1 : |fderiv ℝ h (traj.x_m t) (omracVelErr params traj t)| ≤
      ‖fderiv ℝ h (traj.x_m t)‖ * ‖omracVelErr params traj t‖ := by
    simpa only [Real.norm_eq_abs] using
      (fderiv ℝ h (traj.x_m t)).le_opNorm (omracVelErr params traj t)
  have h2 : |(fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t))
      (omracVelErr params traj t + omracRefVel params traj t)| ≤
      κ₁ * ‖traj.stateError t‖ *
        (‖omracVelErr params traj t‖ + ‖omracRefVel params traj t‖) := by
    calc |(fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t))
            (omracVelErr params traj t + omracRefVel params traj t)|
      _ ≤ ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ *
            ‖omracVelErr params traj t + omracRefVel params traj t‖ := by
          simpa only [Real.norm_eq_abs] using
            (fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)).le_opNorm
              (omracVelErr params traj t + omracRefVel params traj t)
      _ ≤ (κ₁ * ‖traj.stateError t‖) *
            (‖omracVelErr params traj t‖ + ‖omracRefVel params traj t‖) :=
          mul_le_mul hgrad_lip (norm_add_le _ _) (norm_nonneg _)
            (mul_nonneg hκ₁ (norm_nonneg _))
  have hbar_diff : h (traj.x_m t) - κ₂ * ‖traj.stateError t‖ ≤ h (traj.x_p t) := by
    linarith [(abs_le.mp hbar_lip).1]
  have hγ_bar : -γ_t * h (traj.x_p t) - γ_t * κ₂ * ‖traj.stateError t‖ ≤
      -γ_t * h (traj.x_m t) := by
    have hmul := mul_le_mul_of_nonneg_left hbar_diff hγ
    rw [mul_sub, ← mul_assoc] at hmul
    simp only [neg_mul]
    linarith
  have h1_low := (abs_le.mp h1).1
  have h2_low := (abs_le.mp h2).1
  rw [omrac_barrier_deriv_eq_ref_add_perturbation, omracSafetyResidual_def]
  linarith

/-- Once `omracSafetyResidual` falls below `Δ`, the closed-loop plant barrier derivative satisfies
`-γ_t * h(x_p(t)) ≤ D h(x_p(t))(a₁(t) + ē(t))`. -/
theorem omrac_tail_zbf_ineq {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {γ_t Δ κ₁ κ₂ t : ℝ}
    (href_zcbf : -γ_t * h (traj.x_m t) + Δ ≤
      fderiv ℝ h (traj.x_m t) (omracRefVel params traj t))
    (hγ : 0 ≤ γ_t) (hκ₁ : 0 ≤ κ₁)
    (hgrad_lip : ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖)
    (hbar_lip : |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖)
    (hres_le : omracSafetyResidual params traj h γ_t κ₁ κ₂ t ≤ Δ) :
    -γ_t * h (traj.x_p t) ≤
      fderiv ℝ h (traj.x_p t) (omracRefVel params traj t + omracVelErr params traj t) := by
  have hbound := omrac_barrier_deriv_ge_residual_bound params traj href_zcbf hγ hκ₁
    hgrad_lip hbar_lip
  linarith

/-- For any $C^1$ barrier function `h` and any gain schedule `γ_fn : ℝ → ℝ` bounded on `[t₀, ∞)`,
the safety residual `omracSafetyResidual params traj h (γ_fn t) κ₁ κ₂ t` converges to `0` as
`t → ∞`. -/
theorem tendsto_omracSafetyResidual_zero {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {γ_fn : ℝ → ℝ} (hγ_bdd : ∃ M_γ : ℝ, ∀ t ≥ t₀, |γ_fn t| ≤ M_γ)
    (κ₁ κ₂ : ℝ) :
    Tendsto (fun t ↦ omracSafetyResidual params traj h (γ_fn t) κ₁ κ₂ t) atTop (𝓝 0) := by
  obtain ⟨_, ⟨M_xm, hxm_bdd⟩, _, _, _, hex_lim, heu_lim⟩ :=
    theorem_basic_adaptive_controller traj
  obtain ⟨M_r, hr_bdd⟩ := traj.hr_s_bdd
  obtain ⟨M_γ, hγ_bound⟩ := hγ_bdd
  let R_xm : ℝ := max M_xm 0
  have hfd_cont : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  obtain ⟨C_fd, hfd_bdd⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_xm).exists_bound_of_continuousOn
      hfd_cont.continuousOn
  let A_m_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.A_m
  let B_m_clm := params.B_m.toEuclideanLin.toContinuousLinearMap
  let BpΛ_clm := (params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap
  have hnorm_ex : Tendsto (fun t ↦ ‖traj.stateError t‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hex_lim
  have hvel_lim : Tendsto (omracVelErr params traj) atTop (𝓝 0) := by
    have hAm : Tendsto (fun t ↦ A_m_clm (traj.stateError t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (A_m_clm.continuous.tendsto 0).comp hex_lim
    have hBp : Tendsto (fun t ↦ BpΛ_clm (traj.controlError t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (BpΛ_clm.continuous.tendsto 0).comp heu_lim
    have hsum : Tendsto
        (fun t ↦ A_m_clm (traj.stateError t) + BpΛ_clm (traj.controlError t)) atTop (𝓝 0) := by
      simpa only [add_zero] using hAm.add hBp
    exact hsum
  have hnorm_vel : Tendsto (fun t ↦ ‖omracVelErr params traj t‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hvel_lim
  let M_ref : ℝ := ‖A_m_clm‖ * R_xm + ‖B_m_clm‖ * max M_r 0
  have href_bdd : ∀ t ≥ t₀, ‖omracRefVel params traj t‖ ≤ M_ref := fun t ht ↦ by
    have hxm_mem : ‖traj.x_m t‖ ≤ R_xm := (hxm_bdd t ht).trans (le_max_left _ _)
    have hr_mem : ‖traj.r_s t‖ ≤ max M_r 0 := (hr_bdd t ht).trans (le_max_left _ _)
    calc ‖omracRefVel params traj t‖
      _ ≤ ‖A_m_clm (traj.x_m t)‖ + ‖B_m_clm (traj.r_s t)‖ := norm_add_le _ _
      _ ≤ ‖A_m_clm‖ * ‖traj.x_m t‖ + ‖B_m_clm‖ * ‖traj.r_s t‖ :=
          add_le_add (A_m_clm.le_opNorm _) (B_m_clm.le_opNorm _)
      _ ≤ ‖A_m_clm‖ * R_xm + ‖B_m_clm‖ * max M_r 0 :=
          add_le_add (mul_le_mul_of_nonneg_left hxm_mem (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hr_mem (norm_nonneg _))
  have hterm1 : Tendsto (fun t ↦ γ_fn t * κ₂ * ‖traj.stateError t‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hnorm_ex.const_mul (max M_γ 0 * |κ₂|))
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hγt : |γ_fn t| ≤ max M_γ 0 := (hγ_bound t ht).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hγt (abs_nonneg κ₂)) (norm_nonneg _)
  have hterm2 : Tendsto
      (fun t ↦ ‖fderiv ℝ h (traj.x_m t)‖ * ‖omracVelErr params traj t‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hnorm_vel.const_mul (max C_fd 0))
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hxm_ball : traj.x_m t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_xm := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hxm_bdd t ht).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right ((hfd_bdd _ hxm_ball).trans (le_max_left _ _))
      (norm_nonneg _)
  have hterm3 : Tendsto
      (fun t ↦ κ₁ * ‖traj.stateError t‖ *
        (‖omracVelErr params traj t‖ + ‖omracRefVel params traj t‖)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hnorm_ex.const_mul (|κ₁| * (1 + M_ref)))
    filter_upwards [eventually_ge_atTop t₀, hnorm_vel.eventually (Iic_mem_nhds zero_lt_one)]
      with t ht hvel1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hsum : ‖omracVelErr params traj t‖ + ‖omracRefVel params traj t‖ ≤ 1 + M_ref :=
      add_le_add hvel1 (href_bdd t ht)
    calc |κ₁| * ‖traj.stateError t‖ *
            (‖omracVelErr params traj t‖ + ‖omracRefVel params traj t‖)
      _ ≤ |κ₁| * ‖traj.stateError t‖ * (1 + M_ref) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (abs_nonneg κ₁) (norm_nonneg _))
      _ = |κ₁| * (1 + M_ref) * ‖traj.stateError t‖ := by ring
  simpa only [omracSafetyResidual_def, add_zero] using (hterm1.add hterm2).add hterm3

/-- Whenever the safety buffer margin `Δ` is strictly positive, `h` is $C^1$, and `γ_fn` is
bounded on `[t₀, ∞)`, there exists a finite horizon `T ≥ 0` after which
`omracSafetyResidual params traj h (γ_fn t) κ₁ κ₂ t ≤ Δ` for all `t ≥ t₀ + T`. -/
theorem exists_tail_time_residual_le_of_pos_margin {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {γ_fn : ℝ → ℝ} (hγ_bdd : ∃ M_γ : ℝ, ∀ t ≥ t₀, |γ_fn t| ≤ M_γ)
    {Δ : ℝ} (hΔ : 0 < Δ) (κ₁ κ₂ : ℝ) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ t₀ + T, omracSafetyResidual params traj h (γ_fn t) κ₁ κ₂ t ≤ Δ := by
  have hlim := tendsto_omracSafetyResidual_zero params traj hh hγ_bdd κ₁ κ₂
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds hΔ))
  refine ⟨max (t₁ - t₀) 0, le_max_right _ _, fun t ht ↦ ht₁ t ?_⟩
  linarith [le_max_left (t₁ - t₀) 0]

end BarrierDecomposition

/-! ### 4. Closed-Loop Safety of OMRAC and Error-Based Relaxation -/

section SafetyTheorems

/-- Time-varying gain synthesis of closed-loop OMRAC safety: under a positive continuous gain
schedule `γ_fn : ℝ → ℝ`, trajectory Lipschitz bounds, the reference-model ZCBF condition, a
tail residual bound `F̄(t) ≤ Δ` on `[t₀ + T, ∞)`, and a transient margin `h(x_p(t)) ≥ h₀` with
`γ_fn(t) * h₀ ≥ F̄(t)` on `[t₀, t₀ + T]`, the plant trajectory remains in
`zeroSuperlevelSet Set.univ h` for all `t ≥ t₀` and `omracBarrierErr h traj` converges to `0`. -/
theorem theorem_safe_basic_adaptive_controller_timeVarying {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {γ_fn : ℝ → ℝ} (hγ_cont : ContinuousOn γ_fn (Set.Ici t₀))
    (hγ_pos : ∀ t ≥ t₀, 0 < γ_fn t)
    {Δ κ₁ κ₂ T : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hT : 0 ≤ T)
    (hgrad_lip : ∀ t ≥ t₀,
      ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖)
    (hbar_lip : ∀ t ≥ t₀, |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖)
    (href_zcbf : ∀ t ≥ t₀,
      -γ_fn t * h (traj.x_m t) + Δ ≤ fderiv ℝ h (traj.x_m t) (omracRefVel params traj t))
    (htail : ∀ t ≥ t₀ + T, omracSafetyResidual params traj h (γ_fn t) κ₁ κ₂ t ≤ Δ)
    (htrans : ∃ h₀ : ℝ,
      (∀ t ∈ Set.Icc t₀ (t₀ + T), h₀ ≤ h (traj.x_p t)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T),
        omracSafetyResidual params traj h (γ_fn t) κ₁ κ₂ t ≤ γ_fn t * h₀)) :
    (∀ t ≥ t₀, traj.x_p t ∈ zeroSuperlevelSet Set.univ h) ∧
      Tendsto (omracBarrierErr h traj) atTop (𝓝 0) := by
  obtain ⟨h₀, hh₀_le, hres_trans⟩ := htrans
  have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + T) := ⟨le_rfl, le_add_of_nonneg_right hT⟩
  have hres₀_nn : 0 ≤ omracSafetyResidual params traj h (γ_fn t₀) κ₁ κ₂ t₀ :=
    omracSafetyResidual_nonneg params traj h (hγ_pos t₀ le_rfl).le hκ₁ hκ₂ t₀
  have hh₀_nn : 0 ≤ h₀ :=
    nonneg_of_mul_nonneg_right (hres₀_nn.trans (hres_trans t₀ ht₀_mem)) (hγ_pos t₀ le_rfl)
  have hdiff : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hxp_cont : ContinuousOn traj.x_p (Set.Ici t₀) :=
    fun t ht ↦ (traj.hx_p_deriv t ht).continuousAt.continuousWithinAt
  have hsub_ici : Set.Ici (t₀ + T) ⊆ Set.Ici t₀ :=
    Set.Ici_subset_Ici.mpr (le_add_of_nonneg_right hT)
  have htail_nonneg : ∀ t ≥ t₀ + T, 0 ≤ h (traj.x_p t) :=
    nonneg_of_hasDerivAt_ge_neg_mul
      ((hdiff.continuous.comp_continuousOn hxp_cont).mono hsub_ici)
      (hγ_cont.mono hsub_ici)
      (fun t ht ↦ omrac_barrier_hasDerivAt params traj (hdiff (traj.x_p t)) (hsub_ici ht))
      (fun t ht ↦ omrac_tail_zbf_ineq params traj (href_zcbf t (hsub_ici ht))
        (hγ_pos t (hsub_ici ht)).le hκ₁ (hgrad_lip t (hsub_ici ht))
        (hbar_lip t (hsub_ici ht)) (htail t ht))
      (hh₀_nn.trans (hh₀_le (t₀ + T) ⟨le_add_of_nonneg_right hT, le_rfl⟩))
  have hsafe : ∀ t ≥ t₀, traj.x_p t ∈ zeroSuperlevelSet Set.univ h := by
    intro t ht
    refine ⟨trivial, ?_⟩
    rcases le_or_gt t (t₀ + T) with hle | hgt
    · exact hh₀_nn.trans (hh₀_le t ⟨ht, hle⟩)
    · exact htail_nonneg t hgt.le
  have hex_lim : Tendsto traj.stateError atTop (𝓝 0) :=
    (theorem_basic_adaptive_controller traj).2.2.2.2.2.1
  have herr_lim : Tendsto (omracBarrierErr h traj) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hex_lim).const_mul κ₂)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    simpa only [Real.norm_eq_abs, omracBarrierErr_def] using hbar_lip t ht
  exact ⟨hsafe, herr_lim⟩

/-- **Safety of the basic adaptive controller**: if `h` is $C^1$, `γ > 0`, `κ₁, κ₂ ≥ 0`, `T ≥ 0`,
the gradient and barrier Lipschitz bounds hold along the trajectory, the reference model satisfies
`-γ h(x_m(t)) + Δ ≤ D h(x_m(t))(a₁(t))` for `t ≥ t₀`, the safety residual satisfies
`F̄(t) ≤ Δ` for `t ≥ t₀ + T`, and `h(x_p(t)) ≥ h₀` with `γ h₀ ≥ F̄(t)` on `[t₀, t₀ + T]`, then
`x_p(t) ∈ zeroSuperlevelSet Set.univ h` for all `t ≥ t₀` and `lim_{t → ∞} e_h(t) = 0`. -/
theorem theorem_safe_basic_adaptive_controller {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {γ Δ κ₁ κ₂ T : ℝ}
    (hγ : 0 < γ) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hT : 0 ≤ T)
    (hgrad_lip : ∀ t ≥ t₀,
      ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖)
    (hbar_lip : ∀ t ≥ t₀, |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖)
    (href_zcbf : ∀ t ≥ t₀,
      -γ * h (traj.x_m t) + Δ ≤ fderiv ℝ h (traj.x_m t) (omracRefVel params traj t))
    (htail : ∀ t ≥ t₀ + T, omracSafetyResidual params traj h γ κ₁ κ₂ t ≤ Δ)
    (htrans : ∃ h₀ : ℝ,
      (∀ t ∈ Set.Icc t₀ (t₀ + T), h₀ ≤ h (traj.x_p t)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T), omracSafetyResidual params traj h γ κ₁ κ₂ t ≤ γ * h₀)) :
    (∀ t ≥ t₀, traj.x_p t ∈ zeroSuperlevelSet Set.univ h) ∧
      Tendsto (omracBarrierErr h traj) atTop (𝓝 0) :=
  theorem_safe_basic_adaptive_controller_timeVarying params traj hh
    continuousOn_const (fun _ _ ↦ hγ) hκ₁ hκ₂ hT hgrad_lip hbar_lip href_zcbf htail htrans

/-- Corollary of `theorem_safe_basic_adaptive_controller` when `fderiv ℝ h` and `h` satisfy global
`LipschitzWith` bounds with constants `K₁` and `K₂`. -/
theorem theorem_safe_basic_adaptive_controller_of_lipschitz {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {γ Δ T : ℝ} {K₁ K₂ : ℝ≥0}
    (hγ : 0 < γ) (hT : 0 ≤ T)
    (hgrad_lip : LipschitzWith K₁ (fderiv ℝ h))
    (hbar_lip : LipschitzWith K₂ h)
    (href_zcbf : ∀ t ≥ t₀,
      -γ * h (traj.x_m t) + Δ ≤ fderiv ℝ h (traj.x_m t) (omracRefVel params traj t))
    (htail : ∀ t ≥ t₀ + T, omracSafetyResidual params traj h γ (K₁ : ℝ) (K₂ : ℝ) t ≤ Δ)
    (htrans : ∃ h₀ : ℝ,
      (∀ t ∈ Set.Icc t₀ (t₀ + T), h₀ ≤ h (traj.x_p t)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T),
        omracSafetyResidual params traj h γ (K₁ : ℝ) (K₂ : ℝ) t ≤ γ * h₀)) :
    (∀ t ≥ t₀, traj.x_p t ∈ zeroSuperlevelSet Set.univ h) ∧
      Tendsto (omracBarrierErr h traj) atTop (𝓝 0) :=
  theorem_safe_basic_adaptive_controller params traj hh hγ K₁.coe_nonneg K₂.coe_nonneg hT
    (fun t _ ↦ by
      have h1 := hgrad_lip.dist_le_mul (traj.x_p t) (traj.x_m t)
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1)
    (fun t _ ↦ by
      have h2 := hbar_lip.dist_le_mul (traj.x_p t) (traj.x_m t)
      rw [Real.dist_eq, dist_eq_norm] at h2
      exact h2)
    href_zcbf htail htrans

/-- **Closed-loop OMRAC safety with Error-Based Relaxation (EBR)**: applying the time-varying
gain `γ_t = ebrGain γ₀ ε (omracBarrierErr h traj t)` with `0 < γ₀` preserves positive invariance
of `zeroSuperlevelSet Set.univ h` and drives `omracBarrierErr h traj` to `0`. -/
theorem theorem_safe_basic_adaptive_controller_ebr {n m : ℕ}
    (params : OMRACParams n m) {t₀ : ℝ} (traj : OMRACTrajectory params t₀)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {γ₀ ε Δ κ₁ κ₂ T : ℝ}
    (hγ₀ : 0 < γ₀) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hT : 0 ≤ T)
    (hgrad_lip : ∀ t ≥ t₀,
      ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖)
    (hbar_lip : ∀ t ≥ t₀, |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖)
    (href_zcbf : ∀ t ≥ t₀,
      -(ebrGain γ₀ ε (omracBarrierErr h traj t)) * h (traj.x_m t) + Δ ≤
        fderiv ℝ h (traj.x_m t) (omracRefVel params traj t))
    (htail : ∀ t ≥ t₀ + T,
      omracSafetyResidual params traj h (ebrGain γ₀ ε (omracBarrierErr h traj t)) κ₁ κ₂ t ≤ Δ)
    (htrans : ∃ h₀ : ℝ,
      (∀ t ∈ Set.Icc t₀ (t₀ + T), h₀ ≤ h (traj.x_p t)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T),
        omracSafetyResidual params traj h (ebrGain γ₀ ε (omracBarrierErr h traj t)) κ₁ κ₂ t ≤
          ebrGain γ₀ ε (omracBarrierErr h traj t) * h₀)) :
    (∀ t ≥ t₀, traj.x_p t ∈ zeroSuperlevelSet Set.univ h) ∧
      Tendsto (omracBarrierErr h traj) atTop (𝓝 0) := by
  have hdiff : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hxp_cont : ContinuousOn traj.x_p (Set.Ici t₀) :=
    fun t ht ↦ (traj.hx_p_deriv t ht).continuousAt.continuousWithinAt
  have hxm_cont : ContinuousOn traj.x_m (Set.Ici t₀) :=
    fun t ht ↦ (traj.hx_m_deriv t ht).continuousAt.continuousWithinAt
  have herr_cont : ContinuousOn (omracBarrierErr h traj) (Set.Ici t₀) :=
    ((hdiff.continuous.comp_continuousOn hxp_cont).sub
      (hdiff.continuous.comp_continuousOn hxm_cont))
  exact theorem_safe_basic_adaptive_controller_timeVarying params traj hh
    ((continuous_ebrGain γ₀ ε).comp_continuousOn herr_cont)
    (fun t _ ↦ ebrGain_pos hγ₀ ε _)
    hκ₁ hκ₂ hT hgrad_lip hbar_lip href_zcbf htail htrans

end SafetyTheorems

/-! ### 5. Non-Vacuity Benchmark Witness on `EuclideanSpace ℝ (Fin 2)` -/

section SafeOMRACWitness

/-- Non-degenerate two-dimensional single-input (`n = 2, m = 1`) safe OMRAC benchmark witness with
distinct plant and reference dynamics (`A_p ≠ A_m`), non-unit actuator effectiveness (`Λ ≠ 1`),
distinct plant and reference states (`x_p(t) ≠ x_m(t)`), nonlinear quadratic barrier
`h(x) = 15 - ‖x‖^2` with non-constant Fréchet derivative, active transient horizon `T = 5`,
strictly positive safety margin `0 < h(x_p(t))` for all `t ≥ 0`, and asymptotic barrier error
convergence `lim_{t → ∞} e_h(t) = 0`. -/
theorem exists_safe_omrac_witness_fin2 :
    ∃ (params : OMRACParams 2 1) (traj : OMRACTrajectory params 0)
      (h : EuclideanSpace ℝ (Fin 2) → ℝ) (γ Δ κ₁ κ₂ T : ℝ),
      params.A_p ≠ params.A_m ∧
      params.Λ ≠ 1 ∧
      (∀ t ≥ (0 : ℝ), traj.x_p t ≠ traj.x_m t) ∧
      ContDiff ℝ 1 h ∧
      (∃ x y : EuclideanSpace ℝ (Fin 2), fderiv ℝ h x ≠ fderiv ℝ h y) ∧
      0 < γ ∧ 0 ≤ Δ ∧ 0 ≤ κ₁ ∧ 0 ≤ κ₂ ∧ 0 ≤ T ∧
      (∀ t ≥ (0 : ℝ),
        ‖fderiv ℝ h (traj.x_p t) - fderiv ℝ h (traj.x_m t)‖ ≤ κ₁ * ‖traj.stateError t‖) ∧
      (∀ t ≥ (0 : ℝ), |h (traj.x_p t) - h (traj.x_m t)| ≤ κ₂ * ‖traj.stateError t‖) ∧
      (∀ t ≥ (0 : ℝ),
        -γ * h (traj.x_m t) + Δ ≤ fderiv ℝ h (traj.x_m t) (omracRefVel params traj t)) ∧
      (∀ t ≥ (0 : ℝ) + T, omracSafetyResidual params traj h γ κ₁ κ₂ t ≤ Δ) ∧
      (∃ h₀ : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) (0 + T), h₀ ≤ h (traj.x_p t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (0 + T), omracSafetyResidual params traj h γ κ₁ κ₂ t ≤ γ * h₀)) ∧
      (∀ t ≥ (0 : ℝ), 0 < h (traj.x_p t)) ∧
      (∀ t ≥ (0 : ℝ), traj.x_p t ∈ zeroSuperlevelSet Set.univ h) ∧
      Tendsto (omracBarrierErr h traj) atTop (𝓝 0) := by
  let A_p : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 2, -4]
  let B_p : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let diagΛ : Fin 1 → ℝ := ![2]
  let A_m : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
  let B_m : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let θ_x_star : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]
  let θ_r_star : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  have hΛ_pos : ∀ i : Fin 1, 0 < diagΛ i := fun i ↦ by rw [Subsingleton.elim i 0]; simp [diagΛ]
  have hAm_hurwitz : A_m.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    exact ⟨by simp [A_m, Matrix.trace, Fin.sum_univ_two]; norm_num,
      by simp [A_m, Matrix.det_fin_two]⟩
  have hBm_rank : B_m.rank = 1 := by
    have hker : LinearMap.ker B_m.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv; have hv1 := congrFun hv 1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, B_m,
        Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, Pi.zero_apply] at hv1
      ext i; rw [Subsingleton.elim i 0]; exact hv1
    have hsum := LinearMap.finrank_range_add_finrank_ker B_m.mulVecLin
    rw [hker, finrank_bot, add_zero] at hsum; simpa [Matrix.rank] using hsum
  have hMatch_x : A_m = A_p + B_p * Matrix.diagonal diagΛ * θ_x_star := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A_m, A_p, B_p, diagΛ, θ_x_star, Matrix.add_apply, Matrix.mul_apply,
        Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_one, Matrix.cons_val_zero] <;> norm_num
  have hMatch_r : B_m = B_p * Matrix.diagonal diagΛ * θ_r_star := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [B_m, B_p, diagΛ, θ_r_star, Matrix.mul_apply, Matrix.diagonal,
        Matrix.of_apply, Fin.sum_univ_one, Matrix.cons_val_zero] <;> norm_num
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  have hQ_posDef : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hLyap : A_mᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * A_m = -Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A_m, Q, Matrix.diagonal] <;> norm_num
  let Γ_x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let Γ_r : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![4]
  have hΓx_posDef : Γ_x.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΓr_posDef : Γ_r.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    rw [Subsingleton.elim i 0]; norm_num
  let params : OMRACParams 2 1 := ⟨A_p, B_p, diagΛ, hΛ_pos, A_m, hAm_hurwitz, B_m, hBm_rank,
    θ_x_star, θ_r_star, hMatch_x, hMatch_r, 1, Q, Matrix.PosDef.one, hQ_posDef, hLyap,
    Γ_x, hΓx_posDef, Γ_r, hΓr_posDef⟩
  let x_m_curve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[0, 1 - Real.exp (-2 * t)]
  let x_p_curve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[Real.exp (-t), 1 - Real.exp (-2 * t)]
  let e_2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  have hxm_deriv_raw : ∀ t : ℝ, HasDerivAt x_m_curve (!₂[0, 2 * Real.exp (-2 * t)]) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      refine ((hasDerivAt_const t (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (-2 * t)).comp t hlin)).congr_deriv ?_
      ring
    have hpi : HasDerivAt (fun s : ℝ ↦ ![(0 : ℝ), 1 - Real.exp (-2 * s)])
        ![0, 2 * Real.exp (-2 * t)] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const t 0
      · exact h1
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t (e_2.hasFDerivAt (𝕜 := ℝ)) hpi
  have hxp_deriv_raw : ∀ t : ℝ,
      HasDerivAt x_p_curve (!₂[-Real.exp (-t), 2 * Real.exp (-2 * t)]) t := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      (hasDerivAt_neg t).exp.congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      refine ((hasDerivAt_const t (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (-2 * t)).comp t hlin)).congr_deriv ?_
      ring
    have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.exp (-s), 1 - Real.exp (-2 * s)])
        ![-Real.exp (-t), 2 * Real.exp (-2 * t)] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact h0
      · exact h1
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t (e_2.hasFDerivAt (𝕜 := ℝ)) hpi
  let r_const : EuclideanSpace ℝ (Fin 1) := !₂[2]
  have hAm_xm : ∀ t : ℝ,
      params.A_m.toEuclideanLin (x_m_curve t) + params.B_m.toEuclideanLin r_const =
        !₂[0, 2 * Real.exp (-2 * t)] := fun t ↦ by
    ext i; fin_cases i
    · simp [params, A_m, B_m, x_m_curve, r_const, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    · simp [params, A_m, B_m, x_m_curve, r_const, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      ring
  have hAm_xp : ∀ t : ℝ,
      params.A_m.toEuclideanLin (x_p_curve t) + params.B_m.toEuclideanLin r_const =
        !₂[-Real.exp (-t), 2 * Real.exp (-2 * t)] := fun t ↦ by
    ext i; fin_cases i
    · simp [params, A_m, B_m, x_p_curve, r_const, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    · simp [params, A_m, B_m, x_p_curve, r_const, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      ring
  have hBpP_zero : ∀ t : ℝ,
      params.B_pᵀ *ᵥ (params.P *ᵥ (x_p_curve t - x_m_curve t).ofLp) = 0 := fun t ↦ by
    ext i; rw [Subsingleton.elim i 0]
    simp [params, B_p, x_p_curve, x_m_curve, Matrix.mulVec, dotProduct]
  have hvec_zero : ∀ {k : ℕ} (v : Fin k → ℝ),
      -Matrix.vecMulVec (0 : Fin 1 → ℝ) v = 0 := fun v ↦ by
    ext i j; simp
  let traj : OMRACTrajectory params 0 :=
    { x_p := x_p_curve, x_m := x_m_curve, θ_hat_x := fun _ ↦ θ_x_star,
      θ_hat_r := fun _ ↦ θ_r_star, r_s := fun _ ↦ r_const, r_s' := fun _ ↦ 0,
      hx_p_deriv := fun t _ ↦ by
        refine (hxp_deriv_raw t).congr_deriv ?_
        have hlin : params.A_p.toEuclideanLin (x_p_curve t) +
            (params.B_p * params.Λ).toEuclideanLin
              (θ_x_star.toEuclideanLin (x_p_curve t) + θ_r_star.toEuclideanLin r_const) =
            params.A_m.toEuclideanLin (x_p_curve t) + params.B_m.toEuclideanLin r_const := by
          ext i
          have hmx : params.A_m = params.A_p + params.B_p * params.Λ * params.θ_x_star :=
            params.hMatch_x
          have hmr : params.B_m = params.B_p * params.Λ * params.θ_r_star := params.hMatch_r
          change (params.A_p.toEuclideanLin (x_p_curve t) +
              (params.B_p * params.Λ).toEuclideanLin
                (θ_x_star.toEuclideanLin (x_p_curve t) +
                  θ_r_star.toEuclideanLin r_const)) i = _
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add, hmx, hmr,
            Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply]
          abel
        rw [hlin, hAm_xp t]
      hx_m_deriv := fun t _ ↦ (hxm_deriv_raw t).congr_deriv (hAm_xm t).symm
      hθ_x_deriv := fun t _ ↦ by
        rw [hBpP_zero t, hvec_zero]
        exact hasDerivAt_const t θ_x_star
      hθ_r_deriv := fun t _ ↦ by
        rw [hBpP_zero t, hvec_zero]
        exact hasDerivAt_const t θ_r_star
      hr_s_deriv := fun t _ ↦ hasDerivAt_const t r_const
      hr_s_bdd := ⟨‖r_const‖, fun _ _ ↦ le_rfl⟩
      hr_s'_bdd := ⟨0, fun _ _ ↦ by simp⟩ }
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 15 - ‖x‖ ^ 2
  have hh_contDiff : ContDiff ℝ 1 h := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hfd_eq : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ h x = -(2 • innerSL ℝ x) := fun x ↦
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (15 : ℝ)).fderiv
  have hfd_apply : ∀ x v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ h x v = -(2 * ⟪x, v⟫_ℝ) := fun x v ↦ by
    rw [hfd_eq, neg_apply, smul_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hfd_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ h x‖ ≤ 2 * ‖x‖ := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hfd_apply, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos two_pos]
    calc 2 * |⟪x, v⟫_ℝ|
      _ ≤ 2 * (‖x‖ * ‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) two_pos.le
      _ = 2 * ‖x‖ * ‖v‖ := by ring
  have hfd_lip : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ 2 * ‖x - y‖ := fun x y ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [sub_apply, hfd_apply, hfd_apply]
    have hlin : -(2 * ⟪x, v⟫_ℝ) - -(2 * ⟪y, v⟫_ℝ) = -(2 * ⟪x - y, v⟫_ℝ) := by
      rw [inner_sub_left]; ring
    rw [hlin, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos two_pos]
    calc 2 * |⟪x - y, v⟫_ℝ|
      _ ≤ 2 * (‖x - y‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x - y) v) two_pos.le
      _ = 2 * ‖x - y‖ * ‖v‖ := by ring
  have hfd_nontriv : ∃ x y : EuclideanSpace ℝ (Fin 2), fderiv ℝ h x ≠ fderiv ℝ h y := by
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    refine ⟨0, y, fun heq ↦ ?_⟩
    have hv := DFunLike.congr_fun heq y
    rw [hfd_apply, hfd_apply, inner_zero_left, mul_zero, neg_zero,
      real_inner_self_eq_norm_sq] at hv
    have hy0 : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg y])
    have h0 := congrFun (congrArg WithLp.ofLp hy0) 0
    simp [y] at h0
  have hxm_norm_sq : ∀ t : ℝ, ‖traj.x_m t‖ ^ 2 = (1 - Real.exp (-2 * t)) ^ 2 := fun t ↦ by
    change ‖x_m_curve t‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [x_m_curve]
  have hxp_norm_sq : ∀ t : ℝ,
      ‖traj.x_p t‖ ^ 2 = Real.exp (-2 * t) + (1 - Real.exp (-2 * t)) ^ 2 := fun t ↦ by
    change ‖x_p_curve t‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hexp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    simp [x_p_curve, hexp_sq]
  have hxm_norm_le : ∀ t ≥ (0 : ℝ), ‖traj.x_m t‖ ≤ 1 := fun t ht ↦ by
    have hs_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hs_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsq : ‖traj.x_m t‖ ^ 2 ≤ 1 := by
      rw [hxm_norm_sq]
      nlinarith
    nlinarith [norm_nonneg (traj.x_m t)]
  have hxp_norm_le : ∀ t ≥ (0 : ℝ), ‖traj.x_p t‖ ≤ 1 := fun t ht ↦ by
    have hs_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hs_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsq : ‖traj.x_p t‖ ^ 2 ≤ 1 := by
      rw [hxp_norm_sq]
      nlinarith
    nlinarith [norm_nonneg (traj.x_p t)]
  have herr_norm : ∀ t : ℝ, ‖traj.stateError t‖ = Real.exp (-t) := fun t ↦ by
    have hsq : ‖traj.stateError t‖ ^ 2 = Real.exp (-t) ^ 2 := by
      change ‖x_p_curve t - x_m_curve t‖ ^ 2 = _
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x_p_curve, x_m_curve]
    nlinarith [norm_nonneg (traj.stateError t), Real.exp_pos (-t)]
  have hceu_zero : ∀ t : ℝ, traj.controlError t = 0 := fun t ↦ by
    rw [traj.controlError_eq]
    have htx : traj.paramErrorX t = 0 := sub_self θ_x_star
    have htr : traj.paramErrorR t = 0 := sub_self θ_r_star
    rw [htx, htr]
    ext i; simp [Matrix.toEuclideanLin]
  have hvelErr_norm : ∀ t : ℝ, ‖omracVelErr params traj t‖ = Real.exp (-t) := fun t ↦ by
    have hvec : omracVelErr params traj t = !₂[-Real.exp (-t), 0] := by
      rw [omracVelErr_def, hceu_zero, map_zero, add_zero]
      ext i
      change (A_m.toEuclideanLin (x_p_curve t - x_m_curve t)) i = (!₂[-Real.exp (-t), 0]) i
      fin_cases i
      · simp [A_m, x_p_curve, x_m_curve, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      · simp [A_m, x_p_curve, x_m_curve, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hsq : ‖omracVelErr params traj t‖ ^ 2 = Real.exp (-t) ^ 2 := by
      rw [hvec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg (omracVelErr params traj t), Real.exp_pos (-t)]
  have hrefVel_eq : ∀ t : ℝ, omracRefVel params traj t = !₂[0, 2 * Real.exp (-2 * t)] :=
    fun t ↦ hAm_xm t
  have hrefVel_norm_le : ∀ t ≥ (0 : ℝ), ‖omracRefVel params traj t‖ ≤ 2 := fun t ht ↦ by
    have hs_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hs_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsq : ‖omracRefVel params traj t‖ ^ 2 ≤ 4 := by
      rw [hrefVel_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Matrix.cons_val_one, zero_add]
      nlinarith
    nlinarith [norm_nonneg (omracRefVel params traj t)]
  have hbar_lip : ∀ t ≥ (0 : ℝ),
      |h (traj.x_p t) - h (traj.x_m t)| ≤ 2 * ‖traj.stateError t‖ := fun t ht ↦ by
    have hdiff_eq : h (traj.x_p t) - h (traj.x_m t) =
        (‖traj.x_m t‖ - ‖traj.x_p t‖) * (‖traj.x_m t‖ + ‖traj.x_p t‖) := by
      dsimp only [h]; ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hsum_le : ‖traj.x_m t‖ + ‖traj.x_p t‖ ≤ 2 := by
      linarith [hxm_norm_le t ht, hxp_norm_le t ht]
    have hnorm_sub : |‖traj.x_m t‖ - ‖traj.x_p t‖| ≤ ‖traj.stateError t‖ := by
      change |‖x_m_curve t‖ - ‖x_p_curve t‖| ≤ ‖x_p_curve t - x_m_curve t‖
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    calc |‖traj.x_m t‖ - ‖traj.x_p t‖| * (‖traj.x_m t‖ + ‖traj.x_p t‖)
      _ ≤ ‖traj.stateError t‖ * 2 :=
          mul_le_mul hnorm_sub hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = 2 * ‖traj.stateError t‖ := by ring
  have href_zcbf : ∀ t ≥ (0 : ℝ),
      -(1 : ℝ) * h (traj.x_m t) + (1 / 2 : ℝ) ≤
        fderiv ℝ h (traj.x_m t) (omracRefVel params traj t) := fun t _ ↦ by
    rw [hrefVel_eq, hfd_apply]
    have hinner : ⟪traj.x_m t, (!₂[0, 2 * Real.exp (-2 * t)] : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
        (1 - Real.exp (-2 * t)) * (2 * Real.exp (-2 * t)) := by
      change ⟪x_m_curve t, (!₂[0, 2 * Real.exp (-2 * t)] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = _
      simp [x_m_curve, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have hhm : h (traj.x_m t) = 15 - (1 - Real.exp (-2 * t)) ^ 2 := by
      dsimp only [h]; rw [hxm_norm_sq]
    rw [hinner, hhm]
    set s : ℝ := Real.exp (-2 * t)
    nlinarith [sq_nonneg (s - (1 / 3 : ℝ))]
  have hres_le_exp : ∀ t ≥ (0 : ℝ),
      omracSafetyResidual params traj h 1 2 2 t ≤ 10 * Real.exp (-t) := fun t ht ↦ by
    rw [omracSafetyResidual_def, herr_norm, hvelErr_norm]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfd_xm : ‖fderiv ℝ h (traj.x_m t)‖ ≤ 2 := by
      linarith [hfd_norm (traj.x_m t), hxm_norm_le t ht]
    have href_t := hrefVel_norm_le t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    nlinarith
  have htail : ∀ t ≥ (0 : ℝ) + 5,
      omracSafetyResidual params traj h 1 2 2 t ≤ (1 / 2 : ℝ) := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h32 : (32 : ℝ) ≤ Real.exp 5 := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hprod_le : Real.exp (-t) * Real.exp 5 ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have h32_mul : Real.exp (-t) * 32 ≤ 1 := by
      nlinarith [Real.exp_pos (-t)]
    linarith [hres_le_exp t ht0]
  have hxp_gt_12 : ∀ t ≥ (0 : ℝ), (12 : ℝ) ≤ h (traj.x_p t) := fun t ht ↦ by
    dsimp only [h]
    nlinarith [hxp_norm_le t ht, norm_nonneg (traj.x_p t)]
  have htrans : ∃ h₀ : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (0 + 5), h₀ ≤ h (traj.x_p t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (0 + 5),
        omracSafetyResidual params traj h 1 2 2 t ≤ (1 : ℝ) * h₀) := by
    refine ⟨12, fun t ht ↦ hxp_gt_12 t ht.1, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    linarith [hres_le_exp t ht.1]
  obtain ⟨hsafe, herr_lim⟩ := theorem_safe_basic_adaptive_controller params traj hh_contDiff
    (γ := 1) (Δ := 1 / 2) (κ₁ := 2) (κ₂ := 2) (T := 5)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (fun t _ ↦ hfd_lip (traj.x_p t) (traj.x_m t))
    hbar_lip href_zcbf htail htrans
  refine ⟨params, traj, h, 1, 1 / 2, 2, 2, 5,
    fun heq ↦ by have h10 := congrFun (congrFun heq 1) 0; simp [params, A_p, A_m] at h10,
    fun heq ↦ by
      rw [OMRACParams.Λ_def] at heq
      have h00 := congrFun (congrFun heq 0) 0
      dsimp only [params] at h00
      simp [diagΛ] at h00,
    fun t _ heq ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      simp [traj, x_p_curve, x_m_curve] at h0,
    hh_contDiff, hfd_nontriv,
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t _ ↦ hfd_lip (traj.x_p t) (traj.x_m t),
    hbar_lip, href_zcbf, htail, htrans,
    fun t ht ↦ by linarith [hxp_gt_12 t ht], hsafe, herr_lim⟩

end SafeOMRACWitness

end Papers.arxiv_2309_05533
