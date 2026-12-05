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

public import Papers.arxiv_2309_05533.SaturationAndCBFQP

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Calibrated Closed-Loop Reference Model: Architecture, Lyapunov Function, and CBF-QP Filter

Formalization of the calibrated closed-loop reference model (CCRM) architecture, modified CBF-QP
safety filter, adaptive parameter laws, and quadratic-trace Lyapunov dissipation identity from
Section IV (`Safe_CCRM.tex`, Eqs. `(40)`–`(45)`) of Johannes Autenrieb and Anuradha M. Annaswamy,
*Safe and Stable Adaptive Control for a Class of Dynamic Systems* (`arXiv:2309.05533v1`), under
standard Lean axioms:

1. **CCRM closed-loop architecture and Lyapunov function** (`CCRMParams`, `CCRMParams.ofLyapunov`,
   `CCRMTrajectory`, `CCRMTrajectory.stateError_hasDerivAt`, `ccrmLyapunov`,
   `exists_pos_quadratic_le_ccrmLyapunov`, `ccrmLyapCoercivity`, `ccrmLyapCoercivity_pos`,
   `ccrmLyapCoercivity_mul_le`, `ccrmLyapunov_traj_hasDerivAt`, `ccrmLyapunov_traj_antitoneOn`,
   `ccrm_lyapunov_error_bound`): matched plant and calibrated reference dynamics under vector
   magnitude saturation, adaptive laws for `θ̂_x`, `θ̂_r`, and `Λ̂`, explicit spectral coercivity,
   and the exact Lyapunov dissipation identity $\dot{V} = -\frac{1}{2} e_x^T Q_0 e_x$.
2. **Modified CCRM CBF-QP safety filter** (`ccrmFilterDrift`, `IsCCRMCBFQPFeasible`,
   `IsCCRMCBFQPPrimalOpt`, `IsCCRMCBFQPKKT`, `isCCRMCBFQPPrimalOpt_iff_exists_isCCRMCBFQPKKT`,
   `existsUnique_ccrmCbfQP_of_feasible`, `zcbf_ineq_of_isCCRMCBFQPPrimalOpt`): feasibility, KKT
   characterization, and unique solvability of the saturated-error CBF-QP filter.

## Main declarations

- `CCRMParams`, `CCRMParams.Λ`, `CCRMParams.ofLyapunov`, `CCRMTrajectory`,
  `CCRMTrajectory.stateError`, `CCRMTrajectory.paramErrorX`, `CCRMTrajectory.paramErrorR`,
  `CCRMTrajectory.paramErrorΛ`, `CCRMTrajectory.controlInput`,
  `CCRMTrajectory.idealControlInput`, `CCRMTrajectory.controlError`,
  `CCRMTrajectory.satDisturbance`, `CCRMTrajectory.controlError_eq`,
  `CCRMTrajectory.stateError_hasDerivAt`.
- `ccrmLyapunov`, `exists_pos_quadratic_sum_le_ccrmLyapunov`,
  `exists_pos_quadratic_le_ccrmLyapunov`, `ccrmLyapCoercivity`, `ccrmLyapCoercivity_pos`,
  `ccrmLyapCoercivity_mul_le`, `ccrmLyapunov_nonneg`, `ccrmLyapunov_traj_hasDerivAt`,
  `ccrmLyapunov_traj_antitoneOn`, `ccrmLyapunov_traj_le`, `ccrm_lyapunov_error_bound`,
  `literal_ccrm_lambda_adaption_law_counterexample`.
- `inner_rect_toEuclideanLin`, `inner_toEuclideanLin_posDef_lower`,
  `hasDerivAt_half_inner_toEuclideanLin`, `lyap_quad_upper`, `norm_toEuclideanLin_le`.
- `ccrmFilterDrift`, `IsCCRMCBFQPFeasible`, `IsCCRMCBFQPPrimalOpt`, `IsCCRMCBFQPKKT`,
  `isCCRMCBFQPPrimalOpt_iff_norm_le`, `isCCRMCBFQPPrimalOpt_iff_exists_isCCRMCBFQPKKT`,
  `existsUnique_ccrmCbfQP_of_feasible`, `zcbf_ineq_of_isCCRMCBFQPPrimalOpt`.

## Source correspondence

- `Safe_CCRM.tex` (Section IV):
  - Eq. `(40)`: `CCRMTrajectory.hx_m_deriv`.
  - Eqs. `(41)`–`(43c)` (`\label{KKT_r_CCRM_1}`–`\label{KKT_r_CCRM_3}`): `ccrmFilterDrift`,
    `IsCCRMCBFQPFeasible`, `IsCCRMCBFQPPrimalOpt`, `IsCCRMCBFQPKKT`,
    `existsUnique_ccrmCbfQP_of_feasible`.
  - Eqs. `(44)`–`(45)`:
    `CCRMTrajectory.stateError_hasDerivAt`, `CCRMTrajectory.hΛ_hat_deriv`.
  - Unnumbered Lyapunov candidate: `ccrmLyapunov`,
    `ccrmLyapunov_traj_hasDerivAt`, `ccrmLyapunov_traj_antitoneOn`.

## Formalization Notes

1. **Matrix orientation in Eq. `(45)` of `Safe_CCRM.tex`
   (`arXiv:2309.05533v1`)**: Eq. `(45)` writes
   $\dot{\widehat{\Lambda}} = \Gamma_\Lambda \Delta u e_x^T P B_p$. Differentiating
   $\frac{1}{2}\mathrm{Tr}[\widetilde{\Lambda} \Gamma_\Lambda^{-1} \widetilde{\Lambda}^T]$
   cancels $+e_x^T P B_p \widetilde{\Lambda} \Delta u$ for general symmetric
   $\Gamma_\Lambda > 0$ under
   $\dot{\widehat{\Lambda}} = B_p^T P e_x \Delta u^T \Gamma_\Lambda$ (counterexample in
   `literal_ccrm_lambda_adaption_law_counterexample`, formalized in `CCRMTrajectory.hΛ_hat_deriv`,
   and verified in `ccrmLyapunov_traj_hasDerivAt`). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2309_05533

/-! ### 1. CCRM Parameters, Closed-Loop Trajectories, and Lyapunov Function -/

section CCRMArchitecture

/-- Parameters for the calibrated closed-loop reference model (CCRM) adaptive controller. -/
structure CCRMParams (n m : ℕ) where
  /-- Uncertain plant state matrix `A_p`. -/
  A_p : Matrix (Fin n) (Fin n) ℝ
  /-- Known plant input matrix `B_p`. -/
  B_p : Matrix (Fin n) (Fin m) ℝ
  /-- Positive diagonal entries of the unknown actuator effectiveness matrix `Λ`. -/
  diagΛ : Fin m → ℝ
  hΛ_pos : ∀ i : Fin m, 0 < diagΛ i
  /-- Hurwitz-stable reference-model state matrix `A_m`. -/
  A_m : Matrix (Fin n) (Fin n) ℝ
  hAm_hurwitz : A_m.IsHurwitzStable
  /-- Full-column-rank reference-model input matrix `B_m`. -/
  B_m : Matrix (Fin n) (Fin m) ℝ
  hBm_rank : B_m.rank = m
  /-- Closed-loop reference-model feedback gain `L` with `A_m - L` Hurwitz-stable. -/
  L : Matrix (Fin n) (Fin n) ℝ
  hAmL_hurwitz : (A_m - L).IsHurwitzStable
  /-- Ideal state-feedback matching gain `θ_x^*`. -/
  θ_x_star : Matrix (Fin m) (Fin n) ℝ
  /-- Ideal feedforward matching gain `θ_r^*`. -/
  θ_r_star : Matrix (Fin m) (Fin m) ℝ
  hMatch_x : A_m = A_p + B_p * Matrix.diagonal diagΛ * θ_x_star
  hMatch_r : B_m = B_p * Matrix.diagonal diagΛ * θ_r_star
  /-- Positive-definite Lyapunov solution `P` of `(A_m - L)ᵀ P + P (A_m - L) = -Q₀`. -/
  P : Matrix (Fin n) (Fin n) ℝ
  /-- Positive-definite Lyapunov dissipation matrix `Q₀`. -/
  Q₀ : Matrix (Fin n) (Fin n) ℝ
  hP_posDef : P.PosDef
  hQ₀_posDef : Q₀.PosDef
  hLyap : (A_m - L)ᵀ * P + P * (A_m - L) = -Q₀
  /-- Positive-definite adaptation gain matrix `Γ_x`. -/
  Γ_x : Matrix (Fin n) (Fin n) ℝ
  hΓx_posDef : Γ_x.PosDef
  /-- Positive-definite adaptation gain matrix `Γ_r`. -/
  Γ_r : Matrix (Fin m) (Fin m) ℝ
  hΓr_posDef : Γ_r.PosDef
  /-- Positive-definite saturation-effectiveness adaptation gain matrix `Γ_Λ`. -/
  Γ_Λ : Matrix (Fin m) (Fin m) ℝ
  hΓΛ_posDef : Γ_Λ.PosDef

/-- Diagonal actuator effectiveness matrix `Λ = diagonal diagΛ`. -/
def CCRMParams.Λ {n m : ℕ} (params : CCRMParams n m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal params.diagΛ

theorem CCRMParams.Λ_def {n m : ℕ} (params : CCRMParams n m) :
    params.Λ = Matrix.diagonal params.diagΛ := rfl

/-- Construct `CCRMParams` using `P = solveLyapunov (A_m - L) Q₀`. -/
def CCRMParams.ofLyapunov {n m : ℕ}
    (A_p : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (diagΛ : Fin m → ℝ) (hΛ_pos : ∀ i : Fin m, 0 < diagΛ i)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (hAm_hurwitz : A_m.IsHurwitzStable)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (hBm_rank : B_m.rank = m)
    (L : Matrix (Fin n) (Fin n) ℝ) (hAmL_hurwitz : (A_m - L).IsHurwitzStable)
    (θ_x_star : Matrix (Fin m) (Fin n) ℝ) (θ_r_star : Matrix (Fin m) (Fin m) ℝ)
    (hMatch_x : A_m = A_p + B_p * Matrix.diagonal diagΛ * θ_x_star)
    (hMatch_r : B_m = B_p * Matrix.diagonal diagΛ * θ_r_star)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀_posDef : Q₀.PosDef)
    (Γ_x : Matrix (Fin n) (Fin n) ℝ) (hΓx_posDef : Γ_x.PosDef)
    (Γ_r : Matrix (Fin m) (Fin m) ℝ) (hΓr_posDef : Γ_r.PosDef)
    (Γ_Λ : Matrix (Fin m) (Fin m) ℝ) (hΓΛ_posDef : Γ_Λ.PosDef) : CCRMParams n m :=
  ⟨A_p, B_p, diagΛ, hΛ_pos, A_m, hAm_hurwitz, B_m, hBm_rank, L, hAmL_hurwitz,
    θ_x_star, θ_r_star, hMatch_x, hMatch_r, solveLyapunov (A_m - L) Q₀, Q₀,
    solveLyapunov_posDef hAmL_hurwitz hQ₀_posDef, hQ₀_posDef,
    solveLyapunov_eq hAmL_hurwitz hQ₀_posDef, Γ_x, hΓx_posDef, Γ_r, hΓr_posDef, Γ_Λ, hΓΛ_posDef⟩

/-- Closed-loop trajectory on `[t₀, ∞)` for the magnitude-limited CCRM adaptive system. -/
structure CCRMTrajectory {n m : ℕ} (params : CCRMParams n m) (t₀ u₀ : ℝ) where
  hu₀ : 0 ≤ u₀
  /-- Plant state trajectory `x_p(t)`. -/
  x_p : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Calibrated reference-model state trajectory `x_m(t)`. -/
  x_m : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Adaptive state-feedback parameter trajectory `θ̂_x(t)`. -/
  θ_hat_x : ℝ → Matrix (Fin m) (Fin n) ℝ
  /-- Adaptive feedforward parameter trajectory `θ̂_r(t)`. -/
  θ_hat_r : ℝ → Matrix (Fin m) (Fin m) ℝ
  /-- Adaptive actuator effectiveness estimate `Λ̂(t)`. -/
  Λ_hat : ℝ → Matrix (Fin m) (Fin m) ℝ
  /-- Safety-filtered reference command `r_s(t)`. -/
  r_s : ℝ → EuclideanSpace ℝ (Fin m)
  /-- Time derivative `ṙ_s(t)` of the safety-filtered reference command. -/
  r_s' : ℝ → EuclideanSpace ℝ (Fin m)
  hx_p_deriv : ∀ t ≥ t₀, HasDerivAt x_p
    (params.A_p.toEuclideanLin (x_p t) + (params.B_p * params.Λ).toEuclideanLin
      (vecSat u₀ ((θ_hat_x t).toEuclideanLin (x_p t) + (θ_hat_r t).toEuclideanLin (r_s t)))) t
  hx_m_deriv : ∀ t ≥ t₀, HasDerivAt x_m
    (params.A_m.toEuclideanLin (x_m t) + params.B_m.toEuclideanLin (r_s t) +
      params.L.toEuclideanLin (x_p t - x_m t) + (params.B_p * Λ_hat t).toEuclideanLin
        (satResidual u₀ ((θ_hat_x t).toEuclideanLin (x_p t) + (θ_hat_r t).toEuclideanLin (r_s t))))
    t
  hθ_x_deriv : ∀ t ≥ t₀, HasDerivAt θ_hat_x (-Matrix.vecMulVec
    (params.B_pᵀ *ᵥ (params.P *ᵥ (x_p t - x_m t).ofLp)) (params.Γ_x *ᵥ (x_p t).ofLp)) t
  hθ_r_deriv : ∀ t ≥ t₀, HasDerivAt θ_hat_r (-Matrix.vecMulVec
    (params.B_pᵀ *ᵥ (params.P *ᵥ (x_p t - x_m t).ofLp)) (params.Γ_r *ᵥ (r_s t).ofLp)) t
  hΛ_hat_deriv : ∀ t ≥ t₀, HasDerivAt Λ_hat (Matrix.vecMulVec
    (params.B_pᵀ *ᵥ (params.P *ᵥ (x_p t - x_m t).ofLp)) (params.Γ_Λ *ᵥ (satResidual u₀
      ((θ_hat_x t).toEuclideanLin (x_p t) + (θ_hat_r t).toEuclideanLin (r_s t))).ofLp)) t
  hr_s_deriv : ∀ t ≥ t₀, HasDerivAt r_s (r_s' t) t
  hr_s_bdd : ∃ M_r : ℝ, ∀ t ≥ t₀, ‖r_s t‖ ≤ M_r
  hr_s'_bdd : ∃ M_dr : ℝ, ∀ t ≥ t₀, ‖r_s' t‖ ≤ M_dr

/-- State tracking error `e_x(t) = x_p(t) - x_m(t)`. -/
def CCRMTrajectory.stateError {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  traj.x_p t - traj.x_m t
/-- State-feedback parameter estimation error `θ̃_x(t) = θ̂_x(t) - θ_x^*`. -/
def CCRMTrajectory.paramErrorX {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  traj.θ_hat_x t - params.θ_x_star
/-- Feedforward parameter estimation error `θ̃_r(t) = θ̂_r(t) - θ_r^*`. -/
def CCRMTrajectory.paramErrorR {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  traj.θ_hat_r t - params.θ_r_star
/-- Actuator effectiveness estimation error `Λ̃(t) = Λ - Λ̂(t)`. -/
def CCRMTrajectory.paramErrorΛ {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  params.Λ - traj.Λ_hat t
/-- Adaptive control input `u(t) = θ̂_x(t) x_p(t) + θ̂_r(t) r_s(t)`. -/
def CCRMTrajectory.controlInput {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  (traj.θ_hat_x t).toEuclideanLin (traj.x_p t) + (traj.θ_hat_r t).toEuclideanLin (traj.r_s t)
/-- Ideal control input `u^*(t) = θ_x^* x_p(t) + θ_r^* r_s(t)`. -/
def CCRMTrajectory.idealControlInput {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  params.θ_x_star.toEuclideanLin (traj.x_p t) + params.θ_r_star.toEuclideanLin (traj.r_s t)
/-- Control input error `e_u(t) = u(t) - u^*(t)`. -/
def CCRMTrajectory.controlError {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  traj.controlInput t - traj.idealControlInput t
/-- Saturation disturbance `Δu(t) = R_{u₀}(u(t)) - u(t)`. -/
def CCRMTrajectory.satDisturbance {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  satResidual u₀ (traj.controlInput t)

theorem CCRMTrajectory.stateError_def {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) : traj.stateError t = traj.x_p t - traj.x_m t :=
  rfl
theorem CCRMTrajectory.paramErrorX_def {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    traj.paramErrorX t = traj.θ_hat_x t - params.θ_x_star := rfl
theorem CCRMTrajectory.paramErrorR_def {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    traj.paramErrorR t = traj.θ_hat_r t - params.θ_r_star := rfl
theorem CCRMTrajectory.paramErrorΛ_def {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    traj.paramErrorΛ t = params.Λ - traj.Λ_hat t := rfl
theorem CCRMTrajectory.controlInput_def {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    traj.controlInput t = (traj.θ_hat_x t).toEuclideanLin (traj.x_p t) +
      (traj.θ_hat_r t).toEuclideanLin (traj.r_s t) := rfl
theorem CCRMTrajectory.idealControlInput_def {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    traj.idealControlInput t = params.θ_x_star.toEuclideanLin (traj.x_p t) +
      params.θ_r_star.toEuclideanLin (traj.r_s t) := rfl
theorem CCRMTrajectory.controlError_def {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    traj.controlError t = traj.controlInput t - traj.idealControlInput t := rfl
theorem CCRMTrajectory.satDisturbance_def {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    traj.satDisturbance t = satResidual u₀ (traj.controlInput t) := rfl

/-- Control error decomposition `e_u(t) = θ̃_x(t) x_p(t) + θ̃_r(t) r_s(t)`. -/
theorem CCRMTrajectory.controlError_eq {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (t : ℝ) :
    traj.controlError t = (traj.paramErrorX t).toEuclideanLin (traj.x_p t) +
      (traj.paramErrorR t).toEuclideanLin (traj.r_s t) := by
  ext i; simp only [CCRMTrajectory.controlError, CCRMTrajectory.controlInput,
    CCRMTrajectory.idealControlInput, CCRMTrajectory.paramErrorX, CCRMTrajectory.paramErrorR,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
    Matrix.sub_mulVec, Pi.sub_apply, Pi.add_apply]; abel

/-- CCRM state error dynamics `ė_x(t) = (A_m - L) e_x(t) + B_p Λ e_u(t) + B_p Λ̃(t) Δu(t)`. -/
theorem CCRMTrajectory.stateError_hasDerivAt {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt traj.stateError ((params.A_m - params.L).toEuclideanLin (traj.stateError t) +
      (params.B_p * params.Λ).toEuclideanLin (traj.controlError t) +
      (params.B_p * traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t)) t := by
  refine ((traj.hx_p_deriv t ht).sub (traj.hx_m_deriv t ht)).congr_deriv ?_
  have hmx := params.hMatch_x; have hmr := params.hMatch_r
  have hsat : vecSat u₀ (traj.controlInput t) = traj.controlInput t + traj.satDisturbance t :=
    vecSat_eq_add_satResidual u₀ (traj.controlInput t)
  change (params.A_p.toEuclideanLin (traj.x_p t) +
      (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput t))) -
    (params.A_m.toEuclideanLin (traj.x_m t) + params.B_m.toEuclideanLin (traj.r_s t) +
      params.L.toEuclideanLin (traj.x_p t - traj.x_m t) +
      (params.B_p * traj.Λ_hat t).toEuclideanLin (traj.satDisturbance t)) = _
  rw [hsat]; ext i
  simp only [CCRMParams.Λ, CCRMTrajectory.stateError, CCRMTrajectory.controlError,
    CCRMTrajectory.controlInput, CCRMTrajectory.idealControlInput, CCRMTrajectory.paramErrorΛ,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_add, hmx, hmr,
    Matrix.sub_mulVec, Matrix.mul_sub, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec,
    Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply]; abel

/-- Quadratic-trace Lyapunov function `V(e_x, θ̃_x, θ̃_r, Λ̃)` for CCRM adaptive stability. -/
def ccrmLyapunov {n m : ℕ} (params : CCRMParams n m)
    (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
    (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) (Λ_tilde : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪e_x, params.P.toEuclideanLin e_x⟫_ℝ +
    (1 / 2 : ℝ) * (θ_tilde_x * params.Γ_x⁻¹ * θ_tilde_xᵀ * params.Λ).trace +
    (1 / 2 : ℝ) * (θ_tilde_r * params.Γ_r⁻¹ * θ_tilde_rᵀ * params.Λ).trace +
    (1 / 2 : ℝ) * (Λ_tilde * params.Γ_Λ⁻¹ * Λ_tildeᵀ).trace

theorem ccrmLyapunov_def {n m : ℕ} (params : CCRMParams n m)
    (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
    (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) (Λ_tilde : Matrix (Fin m) (Fin m) ℝ) :
    ccrmLyapunov params e_x θ_tilde_x θ_tilde_r Λ_tilde =
      (1 / 2 : ℝ) * ⟪e_x, params.P.toEuclideanLin e_x⟫_ℝ +
        (1 / 2 : ℝ) * (θ_tilde_x * params.Γ_x⁻¹ * θ_tilde_xᵀ * params.Λ).trace +
        (1 / 2 : ℝ) * (θ_tilde_r * params.Γ_r⁻¹ * θ_tilde_rᵀ * params.Λ).trace +
        (1 / 2 : ℝ) * (Λ_tilde * params.Γ_Λ⁻¹ * Λ_tildeᵀ).trace := rfl

private lemma isSymm_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian.eq

/-- Inner product identity `⟪x, M y⟫ = x ⬝ᵥ (M *ᵥ y)` in `EuclideanSpace`. -/
theorem inner_rect_toEuclideanLin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Coercive quadratic lower bound `μ ‖x‖ ^ 2 ≤ ⟪x, M x⟫` for positive-definite `M`. -/
theorem inner_toEuclideanLin_posDef_lower {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin k), μ * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  obtain ⟨μ, hμ, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hM
  refine ⟨μ, hμ, fun x ↦ ?_⟩
  rw [← (by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq] :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2), inner_rect_toEuclideanLin]
  exact hray x.ofLp

private lemma trace_mul_inv_mul_transpose_mul_diag_lower {k l : ℕ}
    {Γ : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef) {d : Fin l → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ Θ : Matrix (Fin l) (Fin k) ℝ,
      μ * (∑ i : Fin l, ∑ j : Fin k, Θ i j ^ 2) ≤ (Θ * Γ⁻¹ * Θᵀ * Matrix.diagonal d).trace := by
  obtain ⟨μΓ, hμΓ, hray⟩ := inner_toEuclideanLin_posDef_lower hΓ.inv
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  · have hne : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, Finset.mem_univ _⟩
    set dmin : ℝ := Finset.univ.inf' hne d
    refine ⟨dmin * μΓ, mul_pos ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hd i) hμΓ, fun Θ ↦ ?_⟩
    rw [show (Θ * Γ⁻¹ * Θᵀ * Matrix.diagonal d).trace = ∑ i : Fin l, (Θ * Γ⁻¹ * Θᵀ) i i * d i by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal], Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let row_i : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ Θ i j)
    have hrow_quad : (Θ * Γ⁻¹ * Θᵀ) i i = ⟪row_i, Γ⁻¹.toEuclideanLin row_i⟫_ℝ := by
      rw [inner_rect_toEuclideanLin]
      change ∑ j : Fin k, (∑ a : Fin k, Θ i a * Γ⁻¹ a j) * Θ i j =
        ∑ a : Fin k, Θ i a * ∑ j : Fin k, Γ⁻¹ a j * Θ i j
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hqi : μΓ * (∑ j : Fin k, Θ i j ^ 2) ≤ (Θ * Γ⁻¹ * Θᵀ) i i := by
      rw [← (EuclideanSpace.real_norm_sq_eq row_i), hrow_quad]; exact hray row_i
    calc dmin * μΓ * ∑ j : Fin k, Θ i j ^ 2 ≤ d i * (μΓ * ∑ j : Fin k, Θ i j ^ 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i))
            (mul_nonneg hμΓ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ ≤ (Θ * Γ⁻¹ * Θᵀ) i i * d i := by
          rw [mul_comm _ (d i)]; exact mul_le_mul_of_nonneg_left hqi (hd i).le

/-- Positive-definite quadratic-Frobenius lower bound on `ccrmLyapunov`. -/
theorem exists_pos_quadratic_sum_le_ccrmLyapunov {n m : ℕ} (params : CCRMParams n m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (e_x : EuclideanSpace ℝ (Fin n))
      (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ) (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ)
      (Λ_tilde : Matrix (Fin m) (Fin m) ℝ),
      c * (‖e_x‖ ^ 2 + (∑ i : Fin m, ∑ j : Fin n, θ_tilde_x i j ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, θ_tilde_r i j ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, Λ_tilde i j ^ 2)) ≤
        ccrmLyapunov params e_x θ_tilde_x θ_tilde_r Λ_tilde := by
  obtain ⟨μP, hμP, hP⟩ := inner_toEuclideanLin_posDef_lower params.hP_posDef
  obtain ⟨μX, hμX, hX⟩ := trace_mul_inv_mul_transpose_mul_diag_lower params.hΓx_posDef params.hΛ_pos
  obtain ⟨μR, hμR, hR⟩ := trace_mul_inv_mul_transpose_mul_diag_lower params.hΓr_posDef params.hΛ_pos
  obtain ⟨μΛ, hμΛ, hΛ⟩ := trace_mul_inv_mul_transpose_mul_diag_lower params.hΓΛ_posDef
    (fun _ : Fin m ↦ zero_lt_one)
  set μ : ℝ := min μP (min μX (min μR μΛ))
  refine ⟨μ / 2, half_pos (lt_min hμP (lt_min hμX (lt_min hμR hμΛ))), fun e_x θx θr Λt ↦ ?_⟩
  have hsn : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ), 0 ≤ ∑ i, ∑ j, M i j ^ 2 := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left μP (min μX (min μR μΛ)))
    (sq_nonneg ‖e_x‖)).trans (hP e_x)
  have h2 := (mul_le_mul_of_nonneg_right ((min_le_right μP (min μX (min μR μΛ))).trans
    (min_le_left μX (min μR μΛ))) (hsn θx)).trans (hX θx)
  have h3 := (mul_le_mul_of_nonneg_right ((min_le_right μP (min μX (min μR μΛ))).trans
    ((min_le_right μX (min μR μΛ)).trans (min_le_left μR μΛ))) (hsn θr)).trans (hR θr)
  have h4 : μ * (∑ i : Fin m, ∑ j : Fin m, Λt i j ^ 2) ≤ (Λt * params.Γ_Λ⁻¹ * Λtᵀ).trace := by
    have hraw := hΛ Λt; rw [Matrix.diagonal_one, Matrix.mul_one] at hraw
    exact (mul_le_mul_of_nonneg_right ((min_le_right μP (min μX (min μR μΛ))).trans
      ((min_le_right μX (min μR μΛ)).trans (min_le_right μR μΛ))) (hsn Λt)).trans hraw
  rw [ccrmLyapunov_def, CCRMParams.Λ_def]; linarith

private lemma matrix_norm_sq_le_sum_sq {l k : ℕ} (M : Matrix (Fin l) (Fin k) ℝ) :
    ‖M‖ ^ 2 ≤ ∑ i : Fin l, ∑ j : Fin k, M i j ^ 2 := by
  have hnorm : ‖M‖ ≤ Real.sqrt (∑ i : Fin l, ∑ j : Fin k, M i j ^ 2) := by
    rw [Matrix.norm_le_iff (Real.sqrt_nonneg _)]
    intro i j; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Positive-definite quadratic lower bound on `ccrmLyapunov` in terms of norms squared. -/
theorem exists_pos_quadratic_le_ccrmLyapunov {n m : ℕ} (params : CCRMParams n m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (e_x : EuclideanSpace ℝ (Fin n))
      (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ) (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ)
      (Λ_tilde : Matrix (Fin m) (Fin m) ℝ),
      c * (‖e_x‖ ^ 2 + ‖θ_tilde_x‖ ^ 2 + ‖θ_tilde_r‖ ^ 2 + ‖Λ_tilde‖ ^ 2) ≤
        ccrmLyapunov params e_x θ_tilde_x θ_tilde_r Λ_tilde := by
  obtain ⟨c, hc, hsum⟩ := exists_pos_quadratic_sum_le_ccrmLyapunov params
  refine ⟨c, hc, fun e_x θx θr Λt ↦ ?_⟩
  have hx := matrix_norm_sq_le_sum_sq θx; have hr := matrix_norm_sq_le_sum_sq θr
  have hΛ := matrix_norm_sq_le_sum_sq Λt
  exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans (hsum e_x θx θr Λt)

private lemma posDef_eigenvalues₀_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (i : Fin (Fintype.card (Fin k))) : 0 < hM.isHermitian.eigenvalues₀ i := by
  have heq : hM.isHermitian.eigenvalues₀ i =
      hM.isHermitian.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) i) := by
    simp [Matrix.IsHermitian.eigenvalues]
  rw [heq]; exact (hM.isHermitian.posDef_iff_eigenvalues_pos.mp hM) _

private lemma trace_mul_inv_mul_transpose_mul_diag_ge {k l : ℕ} [NeZero k] [NeZero l]
    {Γ : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef) {d : Fin l → ℝ} (hd : ∀ i, 0 < d i)
    (Θ : Matrix (Fin l) (Fin k) ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty d *
      hΓ.inv.isHermitian.eigenvalues₀ ⟨k - 1, by simp [Nat.sub_lt (NeZero.pos k) Nat.one_pos]⟩) *
      (∑ i : Fin l, ∑ j : Fin k, Θ i j ^ 2) ≤ (Θ * Γ⁻¹ * Θᵀ * Matrix.diagonal d).trace := by
  set μΓ : ℝ :=
    hΓ.inv.isHermitian.eigenvalues₀ ⟨k - 1, by simp [Nat.sub_lt (NeZero.pos k) Nat.one_pos]⟩
  have hμΓ : 0 < μΓ := posDef_eigenvalues₀_pos hΓ.inv _
  have hray : ∀ x : EuclideanSpace ℝ (Fin k), μΓ * ‖x‖ ^ 2 ≤ ⟪x, Γ⁻¹.toEuclideanLin x⟫_ℝ := by
    intro x
    have h := hΓ.inv.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x
    simp only [Fintype.card_fin] at h
    exact h
  set dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  rw [show (Θ * Γ⁻¹ * Θᵀ * Matrix.diagonal d).trace = ∑ i : Fin l, (Θ * Γ⁻¹ * Θᵀ) i i * d i by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal], Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let row_i : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ Θ i j)
  have hrow_quad : (Θ * Γ⁻¹ * Θᵀ) i i = ⟪row_i, Γ⁻¹.toEuclideanLin row_i⟫_ℝ := by
    rw [inner_rect_toEuclideanLin]
    change ∑ j : Fin k, (∑ a : Fin k, Θ i a * Γ⁻¹ a j) * Θ i j =
      ∑ a : Fin k, Θ i a * ∑ j : Fin k, Γ⁻¹ a j * Θ i j
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hqi : μΓ * (∑ j : Fin k, Θ i j ^ 2) ≤ (Θ * Γ⁻¹ * Θᵀ) i i := by
    rw [← (EuclideanSpace.real_norm_sq_eq row_i), hrow_quad]; exact hray row_i
  calc dmin * μΓ * ∑ j : Fin k, Θ i j ^ 2 ≤ d i * (μΓ * ∑ j : Fin k, Θ i j ^ 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i))
          (mul_nonneg hμΓ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ ≤ (Θ * Γ⁻¹ * Θᵀ) i i * d i := by
        rw [mul_comm _ (d i)]; exact mul_le_mul_of_nonneg_left hqi (hd i).le

/-- Explicit spectral coercivity constant for `ccrmLyapunov`, built from the minimum eigenvalues
of `P`, `Γ_x⁻¹`, `Γ_r⁻¹`, `Γ_Λ⁻¹` and the minimum diagonal entry `λ_min` of `Λ`. -/
def ccrmLyapCoercivity {n m : ℕ} [NeZero n] [NeZero m] (params : CCRMParams n m) : ℝ :=
  let hn : n - 1 < Fintype.card (Fin n) := by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]
  let hm : m - 1 < Fintype.card (Fin m) := by simp [Nat.sub_lt (NeZero.pos m) Nat.one_pos]
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty params.diagΛ
  let μP : ℝ := params.hP_posDef.isHermitian.eigenvalues₀ ⟨n - 1, hn⟩
  let μX : ℝ := lamMin * params.hΓx_posDef.inv.isHermitian.eigenvalues₀ ⟨n - 1, hn⟩
  let μR : ℝ := lamMin * params.hΓr_posDef.inv.isHermitian.eigenvalues₀ ⟨m - 1, hm⟩
  let μΛ : ℝ := params.hΓΛ_posDef.inv.isHermitian.eigenvalues₀ ⟨m - 1, hm⟩
  min μP (min μX (min μR μΛ)) / 2

/-- Definitional unfolding of `ccrmLyapCoercivity`. -/
theorem ccrmLyapCoercivity_def {n m : ℕ} [NeZero n] [NeZero m] (params : CCRMParams n m) :
    ccrmLyapCoercivity params =
      min (params.hP_posDef.isHermitian.eigenvalues₀
            ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩)
        (min (Finset.univ.inf' Finset.univ_nonempty params.diagΛ *
                params.hΓx_posDef.inv.isHermitian.eigenvalues₀
                  ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩)
          (min (Finset.univ.inf' Finset.univ_nonempty params.diagΛ *
                  params.hΓr_posDef.inv.isHermitian.eigenvalues₀
                    ⟨m - 1, by simp [Nat.sub_lt (NeZero.pos m) Nat.one_pos]⟩)
            (params.hΓΛ_posDef.inv.isHermitian.eigenvalues₀
              ⟨m - 1, by simp [Nat.sub_lt (NeZero.pos m) Nat.one_pos]⟩))) / 2 := rfl

/-- Positivity of the explicit spectral coercivity constant `ccrmLyapCoercivity`. -/
theorem ccrmLyapCoercivity_pos {n m : ℕ} [NeZero n] [NeZero m] (params : CCRMParams n m) :
    0 < ccrmLyapCoercivity params := by
  rw [ccrmLyapCoercivity_def]
  have hlam : 0 < Finset.univ.inf' Finset.univ_nonempty params.diagΛ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ params.hΛ_pos i
  have hP := posDef_eigenvalues₀_pos params.hP_posDef
    ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
  have hX := mul_pos hlam (posDef_eigenvalues₀_pos params.hΓx_posDef.inv
    ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩)
  have hR := mul_pos hlam (posDef_eigenvalues₀_pos params.hΓr_posDef.inv
    ⟨m - 1, by simp [Nat.sub_lt (NeZero.pos m) Nat.one_pos]⟩)
  have hΛ := posDef_eigenvalues₀_pos params.hΓΛ_posDef.inv
    ⟨m - 1, by simp [Nat.sub_lt (NeZero.pos m) Nat.one_pos]⟩
  exact half_pos (lt_min hP (lt_min hX (lt_min hR hΛ)))

/-- Quadratic-norm coercivity lower bound on `ccrmLyapunov` using `ccrmLyapCoercivity`. -/
theorem ccrmLyapCoercivity_mul_le {n m : ℕ} [NeZero n] [NeZero m] (params : CCRMParams n m)
    (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
    (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) (Λ_tilde : Matrix (Fin m) (Fin m) ℝ) :
    ccrmLyapCoercivity params *
      (‖e_x‖ ^ 2 + ‖θ_tilde_x‖ ^ 2 + ‖θ_tilde_r‖ ^ 2 + ‖Λ_tilde‖ ^ 2) ≤
      ccrmLyapunov params e_x θ_tilde_x θ_tilde_r Λ_tilde := by
  set lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty params.diagΛ
  set μP : ℝ := params.hP_posDef.isHermitian.eigenvalues₀
    ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
  set μX : ℝ := lamMin * params.hΓx_posDef.inv.isHermitian.eigenvalues₀
    ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
  set μR : ℝ := lamMin * params.hΓr_posDef.inv.isHermitian.eigenvalues₀
    ⟨m - 1, by simp [Nat.sub_lt (NeZero.pos m) Nat.one_pos]⟩
  set μΛ : ℝ := params.hΓΛ_posDef.inv.isHermitian.eigenvalues₀
    ⟨m - 1, by simp [Nat.sub_lt (NeZero.pos m) Nat.one_pos]⟩
  set μ : ℝ := min μP (min μX (min μR μΛ))
  have hP : μP * ‖e_x‖ ^ 2 ≤ ⟪e_x, params.P.toEuclideanLin e_x⟫_ℝ := by
    have h := params.hP_posDef.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e_x
    simp only [Fintype.card_fin] at h; exact h
  have hX := trace_mul_inv_mul_transpose_mul_diag_ge params.hΓx_posDef params.hΛ_pos θ_tilde_x
  have hR := trace_mul_inv_mul_transpose_mul_diag_ge params.hΓr_posDef params.hΛ_pos θ_tilde_r
  have hΛ : μΛ * (∑ i : Fin m, ∑ j : Fin m, Λ_tilde i j ^ 2) ≤
      (Λ_tilde * params.Γ_Λ⁻¹ * Λ_tildeᵀ).trace := by
    have hraw := trace_mul_inv_mul_transpose_mul_diag_ge params.hΓΛ_posDef
      (fun _ : Fin m ↦ zero_lt_one) Λ_tilde
    rw [Finset.inf'_const, one_mul, Matrix.diagonal_one, Matrix.mul_one] at hraw
    exact hraw
  have hsn : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ), 0 ≤ ∑ i, ∑ j, M i j ^ 2 := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left μP (min μX (min μR μΛ)))
    (sq_nonneg ‖e_x‖)).trans hP
  have h2 := (mul_le_mul_of_nonneg_right ((min_le_right μP (min μX (min μR μΛ))).trans
    (min_le_left μX (min μR μΛ))) (hsn θ_tilde_x)).trans hX
  have h3 := (mul_le_mul_of_nonneg_right ((min_le_right μP (min μX (min μR μΛ))).trans
    ((min_le_right μX (min μR μΛ)).trans (min_le_left μR μΛ))) (hsn θ_tilde_r)).trans hR
  have h4 := (mul_le_mul_of_nonneg_right ((min_le_right μP (min μX (min μR μΛ))).trans
    ((min_le_right μX (min μR μΛ)).trans (min_le_right μR μΛ))) (hsn Λ_tilde)).trans hΛ
  have hc_pos : 0 < μ / 2 := by
    simpa only [ccrmLyapCoercivity_def] using ccrmLyapCoercivity_pos params
  have hsum_le : (μ / 2) * (‖e_x‖ ^ 2 + (∑ i : Fin m, ∑ j : Fin n, θ_tilde_x i j ^ 2) +
      (∑ i : Fin m, ∑ j : Fin m, θ_tilde_r i j ^ 2) +
      (∑ i : Fin m, ∑ j : Fin m, Λ_tilde i j ^ 2)) ≤
      ccrmLyapunov params e_x θ_tilde_x θ_tilde_r Λ_tilde := by
    rw [ccrmLyapunov_def, CCRMParams.Λ_def]; linarith
  have hmx := matrix_norm_sq_le_sum_sq θ_tilde_x
  have hmr := matrix_norm_sq_le_sum_sq θ_tilde_r
  have hmΛ := matrix_norm_sq_le_sum_sq Λ_tilde
  rw [ccrmLyapCoercivity_def]
  exact (mul_le_mul_of_nonneg_left (by linarith) hc_pos.le).trans hsum_le

/-- Nonnegativity of `ccrmLyapunov`. -/
theorem ccrmLyapunov_nonneg {n m : ℕ} (params : CCRMParams n m)
    (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
    (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) (Λ_tilde : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ ccrmLyapunov params e_x θ_tilde_x θ_tilde_r Λ_tilde := by
  obtain ⟨c, hc, hle⟩ := exists_pos_quadratic_le_ccrmLyapunov params
  exact (mul_nonneg hc.le (by positivity)).trans (hle e_x θ_tilde_x θ_tilde_r Λ_tilde)

private def matEntryCLM {l k : ℕ} (i : Fin l) (j : Fin k) :
    Matrix (Fin l) (Fin k) ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  convert HasDerivAt.sum hf using 1; ext x; simp

private lemma hasDerivAt_half_trace_paramError {n m k : ℕ}
    {B_p : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {e_x : EuclideanSpace ℝ (Fin n)} {Γ : Matrix (Fin k) (Fin k) ℝ}
    {v : EuclideanSpace ℝ (Fin k)} {Θ : ℝ → Matrix (Fin m) (Fin k) ℝ}
    {Λ : Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (hΓ_pos : Γ.PosDef) (hΛ_symm : Λ.IsSymm) (hP_symm : P.IsSymm)
    (hΘ : HasDerivAt Θ (-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp)) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (Θ s * Γ⁻¹ * (Θ s)ᵀ * Λ).trace)
      (-⟪e_x, (P * B_p * Λ).toEuclideanLin ((Θ t).toEuclideanLin v)⟫_ℝ) t := by
  have hΓ_symm := isSymm_of_posDef hΓ_pos
  have hij : ∀ i j, HasDerivAt (fun s ↦ Θ s i j)
      ((-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp)) i j) t := fun i j ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t ((matEntryCLM i j).hasFDerivAt (𝕜 := ℝ)) hΘ
  have hsum := hasDerivAt_finset_sum Finset.univ fun i _ ↦
    hasDerivAt_finset_sum Finset.univ fun b _ ↦ hasDerivAt_finset_sum Finset.univ fun a _ ↦
      hasDerivAt_finset_sum Finset.univ fun j _ ↦
        (((hij i j).mul_const (Γ⁻¹ j a)).mul (hij b a)).mul_const (Λ b i)
  have htr_eq : ∀ A B : Matrix (Fin m) (Fin k) ℝ, (A * Γ⁻¹ * Bᵀ * Λ).trace =
      ∑ i : Fin m, ∑ b : Fin m, ∑ a : Fin k, ∑ j : Fin k, A i j * Γ⁻¹ j a * B b a * Λ b i := by
    intro A B; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
  have hsym_tr :
      (Θ t * Γ⁻¹ * (-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp))ᵀ * Λ).trace =
      ((-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp)) * Γ⁻¹ * (Θ t)ᵀ * Λ).trace := by
    rw [← Matrix.trace_transpose, Matrix.trace_mul_comm]
    simp [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hΓ_symm.eq, hΛ_symm.eq,
      Matrix.mul_assoc]
  rw [show (fun s ↦ (1 / 2 : ℝ) * (Θ s * Γ⁻¹ * (Θ s)ᵀ * Λ).trace) = _ from
    funext fun s ↦ by rw [htr_eq (Θ s) (Θ s)]]
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hlin : (1 / 2 : ℝ) * ∑ i : Fin m, ∑ b : Fin m, ∑ a : Fin k, ∑ j : Fin k,
      (((-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp)) i j * Γ⁻¹ j a) * Θ t b a +
        (Θ t i j * Γ⁻¹ j a) * (-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp)) b a) *
        Λ b i = (1 / 2 : ℝ) * (((-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp)) * Γ⁻¹ *
        (Θ t)ᵀ * Λ).trace +
        (Θ t * Γ⁻¹ * (-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp))ᵀ * Λ).trace) := by
    rw [htr_eq, htr_eq]; congr 1; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, hsym_tr]
  have hdetΓ : IsUnit Γ.det := isUnit_iff_ne_zero.mpr hΓ_pos.det_pos.ne'
  have hrow : Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp) * Γ⁻¹ =
      Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) v.ofLp := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hs : ∑ a : Fin k, (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) i * (Γ *ᵥ v.ofLp) a * Γ⁻¹ a j =
        (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) i * ∑ a : Fin k, (Γ *ᵥ v.ofLp) a * Γ⁻¹ a j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hs]; congr 1
    have hm : ∑ a : Fin k, (Γ *ᵥ v.ofLp) a * Γ⁻¹ a j = ((Γ *ᵥ v.ofLp) ᵥ* Γ⁻¹) j := rfl
    rw [hm, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hΓ_symm.eq,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetΓ, Matrix.one_mulVec]
  have htr_vec : ((-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp)) * Γ⁻¹ *
      (Θ t)ᵀ * Λ).trace = -⟪e_x, (P * B_p * Λ).toEuclideanLin ((Θ t).toEuclideanLin v)⟫_ℝ := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, hrow, Matrix.trace_neg,
      Matrix.mul_assoc _ (Θ t)ᵀ Λ]; congr 1
    have htr1 : (Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) v.ofLp * ((Θ t)ᵀ * Λ)).trace =
        v.ofLp ⬝ᵥ (((Θ t)ᵀ * Λ) *ᵥ (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp))) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have htrans : ((Θ t)ᵀ * Λ * (B_pᵀ * P))ᵀ = P * B_p * Λ * Θ t := by
      simp [Matrix.transpose_mul, hP_symm.eq, hΛ_symm.eq, Matrix.mul_assoc]
    rw [htr1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc ((Θ t)ᵀ * Λ) B_pᵀ P,
      Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, htrans,
      inner_rect_toEuclideanLin]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [htr_vec]; ring

/-- Derivative of the quadratic form `s ↦ (1 / 2) * ⟪x s, M (x s)⟫` for symmetric `M`. -/
theorem hasDerivAt_half_inner_toEuclideanLin {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) {x : ℝ → EuclideanSpace ℝ (Fin k)} {dx : EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hx : HasDerivAt x dx t) : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪x s, M.toEuclideanLin (x s)⟫_ℝ)
      ⟪x t, M.toEuclideanLin dx⟫_ℝ t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hinner := hx.inner ℝ (L.hasFDerivAt.comp_hasDerivAt t hx)
  have hsym : ⟪dx, L (x t)⟫_ℝ = ⟪x t, L dx⟫_ℝ := by
    change ⟪dx, M.toEuclideanLin (x t)⟫_ℝ = ⟪x t, M.toEuclideanLin dx⟫_ℝ
    rw [inner_rect_toEuclideanLin, inner_rect_toEuclideanLin,
      Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM.eq]
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  change (1 / 2 : ℝ) * (⟪x t, L dx⟫_ℝ + ⟪dx, L (x t)⟫_ℝ) = ⟪x t, L dx⟫_ℝ; rw [hsym]; ring

/-- Quadratic Lyapunov identity `⟪x, P (A x)⟫ = -(1 / 2) * ⟪x, Q x⟫` when `Aᵀ P + P A = -Q`. -/
theorem lyap_quad_upper {k : ℕ} {A P Q : Matrix (Fin k) (Fin k) ℝ}
    (hP_symm : P.IsSymm) (hLyap : Aᵀ * P + P * A = -Q) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪x, P.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ = -(1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ := by
  have hPA : ⟪x, P.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ = x.ofLp ⬝ᵥ ((P * A) *ᵥ x.ofLp) := by
    rw [inner_rect_toEuclideanLin]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hAP : x.ofLp ⬝ᵥ ((P * A) *ᵥ x.ofLp) = x.ofLp ⬝ᵥ ((Aᵀ * P) *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, hP_symm.eq]
  have hsum : x.ofLp ⬝ᵥ ((Aᵀ * P) *ᵥ x.ofLp) + x.ofLp ⬝ᵥ ((P * A) *ᵥ x.ofLp) =
      -⟪x, Q.toEuclideanLin x⟫_ℝ := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hLyap, Matrix.neg_mulVec,
      dotProduct_neg, inner_rect_toEuclideanLin]
  linarith

/-- Exact Lyapunov dissipation identity along any CCRM trajectory on `[t₀, ∞)`. -/
theorem ccrmLyapunov_traj_hasDerivAt {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt (fun s ↦ ccrmLyapunov params (traj.stateError s)
        (traj.paramErrorX s) (traj.paramErrorR s) (traj.paramErrorΛ s))
      (-(1 / 2 : ℝ) * ⟪traj.stateError t, params.Q₀.toEuclideanLin (traj.stateError t)⟫_ℝ) t := by
  have hP_symm := isSymm_of_posDef params.hP_posDef
  have hΛ_symm : params.Λ.IsSymm := Matrix.isSymm_diagonal params.diagΛ
  have h1_symm : (1 : Matrix (Fin m) (Fin m) ℝ).IsSymm := Matrix.isSymm_one
  have hd_ex := hasDerivAt_half_inner_toEuclideanLin hP_symm (traj.stateError_hasDerivAt ht)
  have hd_θx := hasDerivAt_half_trace_paramError params.hΓx_posDef hΛ_symm hP_symm
    ((traj.hθ_x_deriv t ht).sub_const params.θ_x_star)
  have hd_θr := hasDerivAt_half_trace_paramError params.hΓr_posDef hΛ_symm hP_symm
    ((traj.hθ_r_deriv t ht).sub_const params.θ_r_star)
  have hd_Λ : HasDerivAt (fun s ↦ (1 / 2 : ℝ) *
      (traj.paramErrorΛ s * params.Γ_Λ⁻¹ * (traj.paramErrorΛ s)ᵀ).trace)
      (-⟪traj.stateError t, (params.P * params.B_p * (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin
        ((traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t))⟫_ℝ) t := by
    rw [show (fun s ↦ (1 / 2 : ℝ) *
        (traj.paramErrorΛ s * params.Γ_Λ⁻¹ * (traj.paramErrorΛ s)ᵀ).trace) =
      fun s ↦ (1 / 2 : ℝ) * (traj.paramErrorΛ s * params.Γ_Λ⁻¹ * (traj.paramErrorΛ s)ᵀ *
        (1 : Matrix (Fin m) (Fin m) ℝ)).trace from funext fun s ↦ by rw [Matrix.mul_one]]
    exact hasDerivAt_half_trace_paramError params.hΓΛ_posDef h1_symm hP_symm
      ((traj.hΛ_hat_deriv t ht).const_sub params.Λ)
  refine (((hd_ex.add hd_θx).add hd_θr).add hd_Λ).congr_deriv ?_
  change ⟪traj.stateError t, params.P.toEuclideanLin
      ((params.A_m - params.L).toEuclideanLin (traj.stateError t) +
        (params.B_p * params.Λ).toEuclideanLin (traj.controlError t) +
        (params.B_p * traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t))⟫_ℝ +
    (-⟪traj.stateError t, (params.P * params.B_p * params.Λ).toEuclideanLin
      ((traj.paramErrorX t).toEuclideanLin (traj.x_p t))⟫_ℝ) +
    (-⟪traj.stateError t, (params.P * params.B_p * params.Λ).toEuclideanLin
      ((traj.paramErrorR t).toEuclideanLin (traj.r_s t))⟫_ℝ) +
    (-⟪traj.stateError t, (params.P * params.B_p * (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin
      ((traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t))⟫_ℝ) = _
  rw [map_add, map_add, inner_add_right, inner_add_right, traj.controlError_eq, map_add]
  have hcross_u : ⟪traj.stateError t, params.P.toEuclideanLin
      ((params.B_p * params.Λ).toEuclideanLin ((traj.paramErrorX t).toEuclideanLin (traj.x_p t)) +
        (params.B_p * params.Λ).toEuclideanLin
          ((traj.paramErrorR t).toEuclideanLin (traj.r_s t)))⟫_ℝ =
      ⟪traj.stateError t, (params.P * params.B_p * params.Λ).toEuclideanLin
        ((traj.paramErrorX t).toEuclideanLin (traj.x_p t))⟫_ℝ +
      ⟪traj.stateError t, (params.P * params.B_p * params.Λ).toEuclideanLin
        ((traj.paramErrorR t).toEuclideanLin (traj.r_s t))⟫_ℝ := by
    rw [map_add, inner_add_right]; congr 1 <;>
      · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
  have hcross_Λ : ⟪traj.stateError t, params.P.toEuclideanLin
      ((params.B_p * traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t))⟫_ℝ =
      ⟪traj.stateError t, (params.P * params.B_p * (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin
        ((traj.paramErrorΛ t).toEuclideanLin (traj.satDisturbance t))⟫_ℝ := by
    simp only [Matrix.mul_one, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [hcross_u, hcross_Λ, lyap_quad_upper hP_symm params.hLyap]; ring

/-- Antitonicity of `ccrmLyapunov` along any CCRM trajectory on `[t₀, ∞)`. -/
theorem ccrmLyapunov_traj_antitoneOn {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) :
    AntitoneOn (fun s ↦ ccrmLyapunov params (traj.stateError s)
      (traj.paramErrorX s) (traj.paramErrorR s) (traj.paramErrorΛ s)) (Set.Ici t₀) := by
  let V : ℝ → ℝ := fun s ↦ ccrmLyapunov params (traj.stateError s)
    (traj.paramErrorX s) (traj.paramErrorR s) (traj.paramErrorΛ s)
  exact (ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier (B := V t₀ + 1)
    (fun s hs ↦ (ccrmLyapunov_traj_hasDerivAt traj hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (ccrmLyapunov_traj_hasDerivAt traj hs).hasDerivWithinAt) (by linarith)
    fun s _ _ ↦ by
      have hq : 0 ≤ (traj.stateError s).ofLp ⬝ᵥ (params.Q₀ *ᵥ (traj.stateError s).ofLp) := by
        simpa using params.hQ₀_posDef.posSemidef.dotProduct_mulVec_nonneg (traj.stateError s).ofLp
      have hinner : 0 ≤ ⟪traj.stateError s, params.Q₀.toEuclideanLin (traj.stateError s)⟫_ℝ := by
        rwa [inner_rect_toEuclideanLin]
      linarith).2

/-- Lyapunov upper bound `V(t) ≤ V(t₀)` for all `t ≥ t₀`. -/
theorem ccrmLyapunov_traj_le {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) {t : ℝ} (ht : t ≥ t₀) :
    ccrmLyapunov params (traj.stateError t) (traj.paramErrorX t)
        (traj.paramErrorR t) (traj.paramErrorΛ t) ≤
      ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
        (traj.paramErrorR t₀) (traj.paramErrorΛ t₀) :=
  ccrmLyapunov_traj_antitoneOn traj le_rfl ht ht

end CCRMArchitecture

/-! ### 2. Modified CBF-QP Safety Filter -/

section CCRMCBFQP

/-- Calibrated CCRM reference-model drift `A_m x_m + L R_{e₀}(e_x) + B_p Λ̂ R_{Δu₀}(Δu)`. -/
def ccrmFilterDrift {n m : ℕ} (A_m L : Matrix (Fin n) (Fin n) ℝ)
    (B_p : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m)) (e₀ Δu₀ : ℝ) :
    EuclideanSpace ℝ (Fin n) := A_m.toEuclideanLin x_m + L.toEuclideanLin (vecSat e₀ e_x) +
    (B_p * Λ_hat).toEuclideanLin (vecSat Δu₀ Δu)

theorem ccrmFilterDrift_def {n m : ℕ} (A_m L : Matrix (Fin n) (Fin n) ℝ)
    (B_p : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m)) (e₀ Δu₀ : ℝ) :
    ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀ =
      A_m.toEuclideanLin x_m + L.toEuclideanLin (vecSat e₀ e_x) +
        (B_p * Λ_hat).toEuclideanLin (vecSat Δu₀ Δu) := rfl

/-- Primal feasibility for the modified CCRM CBF-QP safety filter. -/
def IsCCRMCBFQPFeasible {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m))
    (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ) (r : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAffineCBFQPFeasible (fderiv ℝ h x_m)
    (ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀) B_m (α (h x_m)) Δ r

theorem isCCRMCBFQPFeasible_def {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu : EuclideanSpace ℝ (Fin m))
    (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    IsCCRMCBFQPFeasible h A_m L B_p B_m Λ_hat x_m e_x Δu e₀ Δu₀ α Δ r =
      (-α (h x_m) + Δ ≤ fderiv ℝ h x_m
        (ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀ + B_m.toEuclideanLin r)) := rfl

@[simp, grind =]
theorem isCCRMCBFQPFeasible_iff {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {A_m L : Matrix (Fin n) (Fin n) ℝ} {B_p : Matrix (Fin n) (Fin m) ℝ}
    {B_m : Matrix (Fin n) (Fin m) ℝ} {Λ_hat : Matrix (Fin m) (Fin m) ℝ}
    {x_m e_x : EuclideanSpace ℝ (Fin n)} {Δu : EuclideanSpace ℝ (Fin m)}
    {e₀ Δu₀ : ℝ} {α : ℝ → ℝ} {Δ : ℝ} {r : EuclideanSpace ℝ (Fin m)} :
    IsCCRMCBFQPFeasible h A_m L B_p B_m Λ_hat x_m e_x Δu e₀ Δu₀ α Δ r ↔
      -α (h x_m) + Δ ≤ fderiv ℝ h x_m
        (ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀ + B_m.toEuclideanLin r) := Iff.rfl

/-- Primal optimality for the modified CCRM CBF-QP safety filter. -/
def IsCCRMCBFQPPrimalOpt {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu r_star : EuclideanSpace ℝ (Fin m))
    (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAffineCBFQPPrimalOpt (fderiv ℝ h x_m)
    (ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀) B_m r_star (α (h x_m)) Δ r_s

theorem isCCRMCBFQPPrimalOpt_def {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu r_star : EuclideanSpace ℝ (Fin m))
    (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) :
    IsCCRMCBFQPPrimalOpt h A_m L B_p B_m Λ_hat x_m e_x Δu r_star e₀ Δu₀ α Δ r_s =
      (IsCCRMCBFQPFeasible h A_m L B_p B_m Λ_hat x_m e_x Δu e₀ Δu₀ α Δ r_s ∧
        ∀ r : EuclideanSpace ℝ (Fin m),
          IsCCRMCBFQPFeasible h A_m L B_p B_m Λ_hat x_m e_x Δu e₀ Δu₀ α Δ r →
          ‖r_s - r_star‖ ^ 2 ≤ ‖r - r_star‖ ^ 2) := rfl

/-- Equivalence between modified CCRM CBF-QP primal optimality and Euclidean norm minimization. -/
theorem isCCRMCBFQPPrimalOpt_iff_norm_le {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu r_star : EuclideanSpace ℝ (Fin m))
    (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) :
    IsCCRMCBFQPPrimalOpt h A_m L B_p B_m Λ_hat x_m e_x Δu r_star e₀ Δu₀ α Δ r_s ↔
      IsCCRMCBFQPFeasible h A_m L B_p B_m Λ_hat x_m e_x Δu e₀ Δu₀ α Δ r_s ∧
        ∀ r : EuclideanSpace ℝ (Fin m),
          IsCCRMCBFQPFeasible h A_m L B_p B_m Λ_hat x_m e_x Δu e₀ Δu₀ α Δ r →
          ‖r_s - r_star‖ ≤ ‖r - r_star‖ := isAffineCBFQPPrimalOpt_iff_norm_le _ _ _ _ _ _ _

/-- First-order KKT optimality conditions for the modified CCRM CBF-QP safety filter. -/
def IsCCRMCBFQPKKT {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu r_star : EuclideanSpace ℝ (Fin m))
    (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : Prop :=
  IsAffineCBFQPKKT (fderiv ℝ h x_m)
    (ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀) B_m r_star (α (h x_m)) Δ r_s lam

theorem isCCRMCBFQPKKT_def {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu r_star : EuclideanSpace ℝ (Fin m))
    (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    IsCCRMCBFQPKKT h A_m L B_p B_m Λ_hat x_m e_x Δu r_star e₀ Δu₀ α Δ r_s lam =
      IsAffineCBFQPKKT (fderiv ℝ h x_m)
        (ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀) B_m r_star (α (h x_m)) Δ r_s lam := rfl

/-- Exact KKT characterization of modified CCRM CBF-QP primal optimality. -/
theorem isCCRMCBFQPPrimalOpt_iff_exists_isCCRMCBFQPKKT {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (A_m L : Matrix (Fin n) (Fin n) ℝ)
    (B_p : Matrix (Fin n) (Fin m) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (Λ_hat : Matrix (Fin m) (Fin m) ℝ) (x_m e_x : EuclideanSpace ℝ (Fin n))
    (Δu r_star : EuclideanSpace ℝ (Fin m)) (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ)
    (r_s : EuclideanSpace ℝ (Fin m)) :
    IsCCRMCBFQPPrimalOpt h A_m L B_p B_m Λ_hat x_m e_x Δu r_star e₀ Δu₀ α Δ r_s ↔
      ∃ lam : ℝ, IsCCRMCBFQPKKT h A_m L B_p B_m Λ_hat x_m e_x Δu r_star e₀ Δu₀ α Δ r_s lam :=
  isAffineCBFQPPrimalOpt_iff_exists_isAffineCBFQPKKT _ _ _ _ _ _ _

/-- Existence and uniqueness of the modified CCRM CBF-QP safety filter output `r_s`. -/
theorem existsUnique_ccrmCbfQP_of_feasible {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m L : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (Λ_hat : Matrix (Fin m) (Fin m) ℝ)
    (x_m e_x : EuclideanSpace ℝ (Fin n)) (Δu r_star : EuclideanSpace ℝ (Fin m))
    (e₀ Δu₀ : ℝ) (α : ℝ → ℝ) (Δ : ℝ) (hfeas : ∃ r₀ : EuclideanSpace ℝ (Fin m),
      IsCCRMCBFQPFeasible h A_m L B_p B_m Λ_hat x_m e_x Δu e₀ Δu₀ α Δ r₀) :
    ∃! r_s : EuclideanSpace ℝ (Fin m),
      IsCCRMCBFQPPrimalOpt h A_m L B_p B_m Λ_hat x_m e_x Δu r_star e₀ Δu₀ α Δ r_s :=
  existsUnique_affineCbfQP_of_feasible _ _ _ _ _ _ hfeas

/-- Any modified CCRM CBF-QP optimal solution `r_s` enforces the calibrated ZCBF inequality. -/
theorem zcbf_ineq_of_isCCRMCBFQPPrimalOpt {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {A_m L : Matrix (Fin n) (Fin n) ℝ} {B_p : Matrix (Fin n) (Fin m) ℝ}
    {B_m : Matrix (Fin n) (Fin m) ℝ} {Λ_hat : Matrix (Fin m) (Fin m) ℝ}
    {x_m e_x : EuclideanSpace ℝ (Fin n)} {Δu r_star : EuclideanSpace ℝ (Fin m)}
    {e₀ Δu₀ : ℝ} {α : ℝ → ℝ} {Δ : ℝ} {r_s : EuclideanSpace ℝ (Fin m)}
    (hopt : IsCCRMCBFQPPrimalOpt h A_m L B_p B_m Λ_hat x_m e_x Δu r_star e₀ Δu₀ α Δ r_s) :
    -α (h x_m) + Δ ≤ fderiv ℝ h x_m
      (ccrmFilterDrift A_m L B_p Λ_hat x_m e_x Δu e₀ Δu₀ + B_m.toEuclideanLin r_s) := hopt.1

end CCRMCBFQP

/-- Euclidean operator bound in terms of the entrywise matrix norm `‖M‖`. -/
theorem norm_toEuclideanLin_le {l k : ℕ} (M : Matrix (Fin l) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) : ‖M.toEuclideanLin v‖ ≤ (l * k : ℝ) * ‖M‖ * ‖v‖ := by
  have hw_le : ∀ w : EuclideanSpace ℝ (Fin l), ‖w‖ ≤ ∑ i : Fin l, |w i| := fun w ↦ by
    have hw : w = ∑ i : Fin l, w i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply]
    calc ‖w‖ = ‖∑ i : Fin l, w i • EuclideanSpace.single i (1 : ℝ)‖ := by nth_rw 1 [hw]
      _ ≤ ∑ i : Fin l, ‖w i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin l, |w i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one,
            mul_one]
  refine (hw_le (M.toEuclideanLin v)).trans ?_
  calc ∑ i : Fin l, |(M.toEuclideanLin v) i| = ∑ i : Fin l, |∑ j : Fin k, M i j * v j| := rfl
    _ ≤ ∑ i : Fin l, ∑ j : Fin k, |M i j * v j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin l, ∑ _j : Fin k, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul
            (by simpa [Real.norm_eq_abs] using M.norm_apply_le_norm (i := i) (j := j))
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j) (abs_nonneg _)
            (norm_nonneg _)
    _ = (l * k : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform error bounds on `e_x`, `θ̃_x`, `θ̃_r`, and `Λ̃` from Lyapunov monotonicity. -/
theorem ccrm_lyapunov_error_bound {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ c_V : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (hc_V : 0 < c_V)
    (hc_V_le : ∀ (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
      (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) (Λ_tilde : Matrix (Fin m) (Fin m) ℝ),
      c_V * (‖e_x‖ ^ 2 + ‖θ_tilde_x‖ ^ 2 + ‖θ_tilde_r‖ ^ 2 + ‖Λ_tilde‖ ^ 2) ≤
        ccrmLyapunov params e_x θ_tilde_x θ_tilde_r Λ_tilde) :
    let B_err := Real.sqrt (ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
      (traj.paramErrorR t₀) (traj.paramErrorΛ t₀) / c_V)
    0 ≤ B_err ∧ ∀ t ≥ t₀,
      ‖traj.stateError t‖ ≤ B_err ∧ ‖traj.paramErrorX t‖ ≤ B_err ∧
        ‖traj.paramErrorR t‖ ≤ B_err ∧ ‖traj.paramErrorΛ t‖ ≤ B_err := by
  dsimp only; refine ⟨Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have hlow := hc_V_le (traj.stateError t) (traj.paramErrorX t)
    (traj.paramErrorR t) (traj.paramErrorΛ t)
  have hle := ccrmLyapunov_traj_le traj ht
  have hsq : ∀ {r : ℝ}, r ^ 2 ≤ ccrmLyapunov params (traj.stateError t₀)
      (traj.paramErrorX t₀) (traj.paramErrorR t₀) (traj.paramErrorΛ t₀) / c_V →
      0 ≤ r → r ≤ Real.sqrt (ccrmLyapunov params (traj.stateError t₀)
        (traj.paramErrorX t₀) (traj.paramErrorR t₀) (traj.paramErrorΛ t₀) / c_V) :=
    fun hr hr0 ↦ by rw [← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt hr
  refine ⟨hsq ((le_div_iff₀' hc_V).mpr ?_) (norm_nonneg _),
    hsq ((le_div_iff₀' hc_V).mpr ?_) (norm_nonneg _),
    hsq ((le_div_iff₀' hc_V).mpr ?_) (norm_nonneg _),
    hsq ((le_div_iff₀' hc_V).mpr ?_) (norm_nonneg _)⟩ <;>
    nlinarith [sq_nonneg ‖traj.stateError t‖, sq_nonneg ‖traj.paramErrorX t‖,
      sq_nonneg ‖traj.paramErrorR t‖, sq_nonneg ‖traj.paramErrorΛ t‖]

/-- **Counterexample to the literal CCRM `Λ̂`-update orientation on `CCRMParams 2 2`**:
on a genuine two-dimensional two-input CCRM system with `Γ_Λ = I₂`, the literal orientation
`Λ̂̇ = Γ_Λ Δu e_xᵀ P B_p` (so `Λ̃̇ = -Λ̂̇`) fails to cancel `+e_xᵀ P B_p Λ̃ Δu` in `V̇` and yields a
strictly positive Lyapunov derivative (`8 > 0`), whereas `Λ̂̇ = B_pᵀ P e_x Δuᵀ Γ_Λ` restores the
exact dissipation identity `V̇ = -(1/2) ⟪e_x, Q₀ e_x⟫ = -2`. -/
theorem literal_ccrm_lambda_adaption_law_counterexample :
    ∃ (params : CCRMParams 2 2) (e_x Δu : EuclideanSpace ℝ (Fin 2))
      (Λ_tilde : Matrix (Fin 2) (Fin 2) ℝ),
      let dΛ_hat_lit := Matrix.vecMulVec (params.Γ_Λ *ᵥ Δu.ofLp)
        (params.B_pᵀ *ᵥ (params.P *ᵥ e_x.ofLp))
      let dΛ_hat_rep := Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ e_x.ofLp))
        (params.Γ_Λ *ᵥ Δu.ofLp)
      let e_x_dot := (params.A_m - params.L).toEuclideanLin e_x +
        (params.B_p * Λ_tilde).toEuclideanLin Δu
      let Vdot_lit := ⟪e_x, params.P.toEuclideanLin e_x_dot⟫_ℝ +
        ((-dΛ_hat_lit) * params.Γ_Λ⁻¹ * Λ_tildeᵀ).trace
      let Vdot_rep := ⟪e_x, params.P.toEuclideanLin e_x_dot⟫_ℝ +
        ((-dΛ_hat_rep) * params.Γ_Λ⁻¹ * Λ_tildeᵀ).trace
      0 < Vdot_lit ∧
        Vdot_rep = -(1 / 2 : ℝ) * ⟪e_x, params.Q₀.toEuclideanLin e_x⟫_ℝ := by
  have hAm_hur : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hAmL_eq : (-1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hAmL_hur : ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - 1).IsHurwitzStable := by
    rw [hAmL_eq, Matrix.isHurwitzStable_smul_one_iff]; norm_num
  have hBm_rk : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
    simp [Matrix.rank_one]
  have hMatch_x : (-1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num
  have hMatch_r : (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hQ₀_pos : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hLyap : ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - 1)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - 1) =
      -((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let params : CCRMParams 2 2 :=
    ⟨(-2 : ℝ) • 1, 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, -1, hAm_hur, 1, hBm_rk, 1, hAmL_hur,
      1, 1, hMatch_x, hMatch_r, 1, (4 : ℝ) • 1, Matrix.PosDef.one, hQ₀_pos, hLyap,
      1, Matrix.PosDef.one, 1, Matrix.PosDef.one, 1, Matrix.PosDef.one⟩
  refine ⟨params, !₂[1, 0], !₂[0, 1], !![0, 10; 0, 0], ?_, ?_⟩ <;>
    · dsimp only
      simp [params, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num

end Papers.arxiv_2309_05533
