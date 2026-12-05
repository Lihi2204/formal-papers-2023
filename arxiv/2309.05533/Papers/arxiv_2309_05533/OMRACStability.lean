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

import PaperLib.Analysis.ODE.HurwitzISS
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Open-Loop Reference Model Adaptive Control: Closed-Loop Architecture and Stability

This module formalizes Section II.B (`Problem_Formulation.tex`) and Section III.A (`Safe_OMRAC.tex`)
of Johannes Autenrieb and Anuradha M. Annaswamy, *Safe and Stable Adaptive Control for a Class of
Dynamic Systems* (`arXiv:2309.05533v1`), under standard Lean axioms:

1. **System and matching parameters** (`OMRACParams`, `OMRACParams.ofLyapunov`): uncertain linear
   plant $(A_p, B_p \Lambda)$ with positive diagonal $\Lambda$, Hurwitz open-loop reference model
   $(A_m, B_m)$ with full column rank $B_m$, matching matrices $(\theta_x^*, \theta_r^*)$,
   Lyapunov pair $(P, Q)$, and positive-definite adaptive gains $(\Gamma_x, \Gamma_r)$.
2. **Closed-loop OMRAC trajectories and error dynamics** (`OMRACTrajectory`,
   `OMRACTrajectory.controlError_eq`, `OMRACTrajectory.stateError_hasDerivAt`): coupled plant,
   reference model, adaptive controller $u = \widehat{\theta}_x x_p + \widehat{\theta}_r r_s$,
   parameter adaptation laws, and error dynamics
   $\dot{e}_x = A_m e_x + B_p \Lambda (\widetilde{\theta}_x x_p + \widetilde{\theta}_r r_s)$.
3. **Quadratic-trace Lyapunov function and global stability** (`omracLyapunov`,
   `exists_pos_quadratic_le_omracLyapunov`, `omracLyapunov_traj_hasDerivAt`,
   `omracLyapunov_traj_le`, `theorem_basic_adaptive_controller`): exact dissipation
   identity $\dot{V} = -\frac{1}{2} e_x^\top Q e_x \le 0$, global boundedness of $x_p, x_m,
   \widehat{\theta}_x, \widehat{\theta}_r, u$ for arbitrary initial conditions, and asymptotic
   convergence $\lim_{t \to \infty} e_x(t) = 0$ and $\lim_{t \to \infty} e_u(t) = 0$ via Barbalat's
   lemma and full column rank of $B_p \Lambda$.
4. **Non-vacuity benchmark witness** (`exists_omracTrajectory_witness_fin2`): concrete
   two-dimensional single-input (`n = 2, m = 1`) uncertain OMRAC system with $A_p \neq A_m$,
   $\Lambda \neq I$, nonzero matching parameters, strictly positive decaying Lyapunov energy, and
   non-zero tracking error $x_p(t) \neq x_m(t)$ satisfying `theorem_basic_adaptive_controller`.

## Main declarations

- `OMRACParams`, `OMRACParams.Λ`, `OMRACParams.ofLyapunov`.
- `OMRACTrajectory`, `OMRACTrajectory.stateError`, `OMRACTrajectory.paramErrorX`,
  `OMRACTrajectory.paramErrorR`, `OMRACTrajectory.controlInput`,
  `OMRACTrajectory.idealControlInput`, `OMRACTrajectory.controlError`,
  `OMRACTrajectory.controlError_eq`, `OMRACTrajectory.stateError_hasDerivAt`.
- `omracLyapunov`, `exists_pos_quadratic_sum_le_omracLyapunov`,
  `exists_pos_quadratic_le_omracLyapunov`, `omracLyapunov_nonneg`,
  `omracLyapunov_traj_hasDerivAt`, `omracLyapunov_traj_antitoneOn`, `omracLyapunov_traj_le`,
  `theorem_basic_adaptive_controller`, `exists_omracTrajectory_witness_fin2`,
  `literal_omrac_adaption_law_lyapunov_counterexample`.

## Source correspondence

- `Problem_Formulation.tex` (Section II.B):
  - Eq. `(12)`: `OMRACTrajectory.hx_p_deriv`.
- `Safe_OMRAC.tex` (Section III & Section III.A):
  - Eqs. `(14)` and `(18)`: `OMRACTrajectory.hx_m_deriv`.
  - Assumptions `1`–`2` and Eqs. `(19)`–`(20)`: `OMRACParams`.
  - Eqs. `(21)`–`(24)`: `OMRACTrajectory`,
    `OMRACTrajectory.controlInput`, `OMRACTrajectory.idealControlInput`,
    `OMRACTrajectory.controlError`.
  - Eqs. `(25)`–`(26)` and Theorem `2`: `omracLyapunov`,
    `OMRACTrajectory.stateError_hasDerivAt`, `omracLyapunov_traj_hasDerivAt`,
    `theorem_basic_adaptive_controller`.

## Formalization Notes

- In `Safe_OMRAC.tex` (`arXiv:2309.05533v1`), Eqs. `(22)`–`(23)`
  write $\dot{\widehat{\theta}}_x = -\Gamma_x x_p e_x^T P B_p$ and
  $\dot{\widehat{\theta}}_r = -\Gamma_r r e_x^T P B_p$. Because $\widehat{\theta}_x \in
  \mathbb{R}^{m \times n}$ (matching $u = \widehat{\theta}_x x_p + \widehat{\theta}_r r_s$ with
  $x_p \in \mathbb{R}^n$, $u \in \mathbb{R}^m$) and $\Gamma_x \in \mathbb{R}^{n \times n}$
  (matching $\mathrm{Tr}[\widetilde{\theta}_x \Gamma_x^{-1} \widetilde{\theta}_x^T \Lambda]$ in
  Eq. `(26)`), the product $-\Gamma_x x_p e_x^T P B_p$ has shape $n \times m$ rather than
  $m \times n$, and Eq. `(23)` writes $r$ in place of the filtered reference $r_s$. Using the
  transposed $m \times n$ and $m \times m$ orientation $-B_p^T P e_x x_p^T \Gamma_x$ and
  $-B_p^T P e_x r_s^T \Gamma_r$ restores exact dimensional consistency and Lyapunov derivative
  cancellation (counterexample in `literal_omrac_adaption_law_lyapunov_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2309_05533

/-! ### 1. OMRAC Parameters and Closed-Loop Trajectories -/

section OMRACArchitecture

/-- System, reference-model, matching, Lyapunov, and adaptation-gain parameters for the
open-loop reference model adaptive controller (OMRAC). -/
structure OMRACParams (n m : ℕ) where
  /-- Unknown plant state matrix `A_p ∈ ℝ^{n × n}`. -/
  A_p : Matrix (Fin n) (Fin n) ℝ
  /-- Known plant input matrix `B_p ∈ ℝ^{n × m}`. -/
  B_p : Matrix (Fin n) (Fin m) ℝ
  /-- Diagonal entries of the unknown positive-definite actuator effectiveness matrix `Λ`. -/
  diagΛ : Fin m → ℝ
  hΛ_pos : ∀ i : Fin m, 0 < diagΛ i
  /-- Hurwitz-stable reference model state matrix `A_m ∈ ℝ^{n × n}`. -/
  A_m : Matrix (Fin n) (Fin n) ℝ
  hAm_hurwitz : A_m.IsHurwitzStable
  /-- Full-column-rank reference model input matrix `B_m ∈ ℝ^{n × m}`. -/
  B_m : Matrix (Fin n) (Fin m) ℝ
  hBm_rank : B_m.rank = m
  /-- Ideal state-feedback matching gain matrix `θ_x^* ∈ ℝ^{m × n}`. -/
  θ_x_star : Matrix (Fin m) (Fin n) ℝ
  /-- Ideal feedforward matching gain matrix `θ_r^* ∈ ℝ^{m × m}`. -/
  θ_r_star : Matrix (Fin m) (Fin m) ℝ
  hMatch_x : A_m = A_p + B_p * Matrix.diagonal diagΛ * θ_x_star
  hMatch_r : B_m = B_p * Matrix.diagonal diagΛ * θ_r_star
  /-- Positive-definite symmetric Lyapunov matrix `P ∈ ℝ^{n × n}`. -/
  P : Matrix (Fin n) (Fin n) ℝ
  /-- Positive-definite Lyapunov dissipation matrix `Q ∈ ℝ^{n × n}`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  hP_posDef : P.PosDef
  hQ_posDef : Q.PosDef
  hLyap : A_mᵀ * P + P * A_m = -Q
  /-- Positive-definite state-feedback adaptation gain matrix `Γ_x ∈ ℝ^{n × n}`. -/
  Γ_x : Matrix (Fin n) (Fin n) ℝ
  hΓx_posDef : Γ_x.PosDef
  /-- Positive-definite feedforward adaptation gain matrix `Γ_r ∈ ℝ^{m × m}`. -/
  Γ_r : Matrix (Fin m) (Fin m) ℝ
  hΓr_posDef : Γ_r.PosDef

/-- The diagonal actuator effectiveness matrix `Λ = diagonal diagΛ`. -/
def OMRACParams.Λ {n m : ℕ} (params : OMRACParams n m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal params.diagΛ

/-- Definitional unfolding of `OMRACParams.Λ`. -/
theorem OMRACParams.Λ_def {n m : ℕ} (params : OMRACParams n m) :
    params.Λ = Matrix.diagonal params.diagΛ := rfl

/-- Construct `OMRACParams` automatically using `P = solveLyapunov A_m Q`. -/
def OMRACParams.ofLyapunov {n m : ℕ}
    (A_p : Matrix (Fin n) (Fin n) ℝ) (B_p : Matrix (Fin n) (Fin m) ℝ)
    (diagΛ : Fin m → ℝ) (hΛ_pos : ∀ i : Fin m, 0 < diagΛ i)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (hAm_hurwitz : A_m.IsHurwitzStable)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (hBm_rank : B_m.rank = m)
    (θ_x_star : Matrix (Fin m) (Fin n) ℝ) (θ_r_star : Matrix (Fin m) (Fin m) ℝ)
    (hMatch_x : A_m = A_p + B_p * Matrix.diagonal diagΛ * θ_x_star)
    (hMatch_r : B_m = B_p * Matrix.diagonal diagΛ * θ_r_star)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ_posDef : Q.PosDef)
    (Γ_x : Matrix (Fin n) (Fin n) ℝ) (hΓx_posDef : Γ_x.PosDef)
    (Γ_r : Matrix (Fin m) (Fin m) ℝ) (hΓr_posDef : Γ_r.PosDef) : OMRACParams n m :=
  ⟨A_p, B_p, diagΛ, hΛ_pos, A_m, hAm_hurwitz, B_m, hBm_rank, θ_x_star, θ_r_star,
    hMatch_x, hMatch_r, solveLyapunov A_m Q, Q, solveLyapunov_posDef hAm_hurwitz hQ_posDef,
    hQ_posDef, solveLyapunov_eq hAm_hurwitz hQ_posDef, Γ_x, hΓx_posDef, Γ_r, hΓr_posDef⟩

/-- Closed-loop trajectory on `[t₀, ∞)` for the unsaturated OMRAC adaptive system. -/
structure OMRACTrajectory {n m : ℕ} (params : OMRACParams n m) (t₀ : ℝ) where
  /-- Plant state trajectory `x_p : ℝ → ℝ^n`. -/
  x_p : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Open-loop reference model state trajectory `x_m : ℝ → ℝ^n`. -/
  x_m : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Adaptive state-feedback gain matrix trajectory `θ̂_x : ℝ → ℝ^{m × n}`. -/
  θ_hat_x : ℝ → Matrix (Fin m) (Fin n) ℝ
  /-- Adaptive feedforward gain matrix trajectory `θ̂_r : ℝ → ℝ^{m × m}`. -/
  θ_hat_r : ℝ → Matrix (Fin m) (Fin m) ℝ
  /-- Safety-filtered reference command `r_s : ℝ → ℝ^m`. -/
  r_s : ℝ → EuclideanSpace ℝ (Fin m)
  /-- Time derivative `ṙ_s : ℝ → ℝ^m` of the safety-filtered reference command. -/
  r_s' : ℝ → EuclideanSpace ℝ (Fin m)
  hx_p_deriv : ∀ t ≥ t₀, HasDerivAt x_p
    (params.A_p.toEuclideanLin (x_p t) +
      (params.B_p * params.Λ).toEuclideanLin
        ((θ_hat_x t).toEuclideanLin (x_p t) + (θ_hat_r t).toEuclideanLin (r_s t))) t
  hx_m_deriv : ∀ t ≥ t₀, HasDerivAt x_m
    (params.A_m.toEuclideanLin (x_m t) + params.B_m.toEuclideanLin (r_s t)) t
  hθ_x_deriv : ∀ t ≥ t₀, HasDerivAt θ_hat_x
    (-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (x_p t - x_m t).ofLp))
      (params.Γ_x *ᵥ (x_p t).ofLp)) t
  hθ_r_deriv : ∀ t ≥ t₀, HasDerivAt θ_hat_r
    (-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (x_p t - x_m t).ofLp))
      (params.Γ_r *ᵥ (r_s t).ofLp)) t
  hr_s_deriv : ∀ t ≥ t₀, HasDerivAt r_s (r_s' t) t
  hr_s_bdd : ∃ M_r : ℝ, ∀ t ≥ t₀, ‖r_s t‖ ≤ M_r
  hr_s'_bdd : ∃ M_dr : ℝ, ∀ t ≥ t₀, ‖r_s' t‖ ≤ M_dr

/-- State tracking error `e_x(t) = x_p(t) - x_m(t)`. -/
def OMRACTrajectory.stateError {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  traj.x_p t - traj.x_m t

/-- State-feedback parameter estimation error `θ̃_x(t) = θ̂_x(t) - θ_x^*`. -/
def OMRACTrajectory.paramErrorX {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  traj.θ_hat_x t - params.θ_x_star

/-- Feedforward parameter estimation error `θ̃_r(t) = θ̂_r(t) - θ_r^*`. -/
def OMRACTrajectory.paramErrorR {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  traj.θ_hat_r t - params.θ_r_star

/-- Adaptive control input `u(t) = θ̂_x(t) x_p(t) + θ̂_r(t) r_s(t)`. -/
def OMRACTrajectory.controlInput {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  (traj.θ_hat_x t).toEuclideanLin (traj.x_p t) + (traj.θ_hat_r t).toEuclideanLin (traj.r_s t)

/-- Ideal control input `u^*(t) = θ_x^* x_p(t) + θ_r^* r_s(t)`. -/
def OMRACTrajectory.idealControlInput {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  params.θ_x_star.toEuclideanLin (traj.x_p t) + params.θ_r_star.toEuclideanLin (traj.r_s t)

/-- Control input error `e_u(t) = u(t) - u^*(t)`. -/
def OMRACTrajectory.controlError {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  traj.controlInput t - traj.idealControlInput t

/-- Control error decomposition `e_u(t) = θ̃_x(t) x_p(t) + θ̃_r(t) r_s(t)`. -/
theorem OMRACTrajectory.controlError_eq {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) (t : ℝ) :
    traj.controlError t =
      (traj.paramErrorX t).toEuclideanLin (traj.x_p t) +
        (traj.paramErrorR t).toEuclideanLin (traj.r_s t) := by
  ext i
  simp only [OMRACTrajectory.controlError, OMRACTrajectory.controlInput,
    OMRACTrajectory.idealControlInput, OMRACTrajectory.paramErrorX,
    OMRACTrajectory.paramErrorR, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_sub, WithLp.ofLp_add, Matrix.sub_mulVec, Pi.sub_apply, Pi.add_apply]
  abel

/-- State error dynamics `ė_x(t) = A_m e_x(t) + B_p Λ e_u(t)` on `[t₀, ∞)`. -/
theorem OMRACTrajectory.stateError_hasDerivAt {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt traj.stateError
      (params.A_m.toEuclideanLin (traj.stateError t) +
        (params.B_p * params.Λ).toEuclideanLin (traj.controlError t)) t := by
  refine ((traj.hx_p_deriv t ht).sub (traj.hx_m_deriv t ht)).congr_deriv ?_
  have hmx : params.A_m = params.A_p + params.B_p * params.Λ * params.θ_x_star := params.hMatch_x
  have hmr : params.B_m = params.B_p * params.Λ * params.θ_r_star := params.hMatch_r
  ext i
  simp only [OMRACTrajectory.stateError, OMRACTrajectory.controlError,
    OMRACTrajectory.controlInput, OMRACTrajectory.idealControlInput, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_add, hmx, hmr,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec,
    Pi.sub_apply, Pi.add_apply]
  abel

end OMRACArchitecture

/-! ### 2. Quadratic-Trace Lyapunov Function and Global Adaptive Stability -/

section LyapunovAndStability

/-- Quadratic-trace Lyapunov function `V(e_x, θ̃_x, θ̃_r)` for OMRAC adaptive stability. -/
def omracLyapunov {n m : ℕ} (params : OMRACParams n m)
    (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
    (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪e_x, params.P.toEuclideanLin e_x⟫_ℝ +
    (1 / 2 : ℝ) * (θ_tilde_x * params.Γ_x⁻¹ * θ_tilde_xᵀ * params.Λ).trace +
    (1 / 2 : ℝ) * (θ_tilde_r * params.Γ_r⁻¹ * θ_tilde_rᵀ * params.Λ).trace

/-- Definitional unfolding of `omracLyapunov`. -/
theorem omracLyapunov_def {n m : ℕ} (params : OMRACParams n m)
    (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
    (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) :
    omracLyapunov params e_x θ_tilde_x θ_tilde_r =
      (1 / 2 : ℝ) * ⟪e_x, params.P.toEuclideanLin e_x⟫_ℝ +
        (1 / 2 : ℝ) * (θ_tilde_x * params.Γ_x⁻¹ * θ_tilde_xᵀ * params.Λ).trace +
        (1 / 2 : ℝ) * (θ_tilde_r * params.Γ_r⁻¹ * θ_tilde_rᵀ * params.Λ).trace := rfl

private lemma isSymm_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM.isHermitian.eq

private lemma inner_rect_toEuclideanLin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_posDef_lower {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin k),
      μ * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  obtain ⟨μ, hμ, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hM
  refine ⟨μ, hμ, fun x ↦ ?_⟩
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [← hnorm, inner_rect_toEuclideanLin]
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
    have htr : (Θ * Γ⁻¹ * Θᵀ * Matrix.diagonal d).trace =
        ∑ i : Fin l, (Θ * Γ⁻¹ * Θᵀ) i i * d i := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal]
    rw [htr, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let f : Fin k → ℝ := fun j ↦ Θ i j
    let row_i : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 f
    have hrow_norm : ‖row_i‖ ^ 2 = ∑ j : Fin k, Θ i j ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hrow_quad : (Θ * Γ⁻¹ * Θᵀ) i i = ⟪row_i, Γ⁻¹.toEuclideanLin row_i⟫_ℝ := by
      rw [inner_rect_toEuclideanLin]
      change ∑ j : Fin k, (∑ a : Fin k, f a * Γ⁻¹ a j) * f j =
        ∑ a : Fin k, f a * ∑ j : Fin k, Γ⁻¹ a j * f j
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hqi : μΓ * (∑ j : Fin k, Θ i j ^ 2) ≤ (Θ * Γ⁻¹ * Θᵀ) i i := by
      rw [← hrow_norm, hrow_quad]; exact hray row_i
    have hdi : dmin ≤ d i := Finset.inf'_le d (Finset.mem_univ i)
    calc dmin * μΓ * ∑ j : Fin k, Θ i j ^ 2
        = dmin * (μΓ * ∑ j : Fin k, Θ i j ^ 2) := by ring
      _ ≤ d i * (μΓ * ∑ j : Fin k, Θ i j ^ 2) :=
          mul_le_mul_of_nonneg_right hdi
            (mul_nonneg hμΓ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ ≤ d i * (Θ * Γ⁻¹ * Θᵀ) i i := mul_le_mul_of_nonneg_left hqi (hd i).le
      _ = (Θ * Γ⁻¹ * Θᵀ) i i * d i := mul_comm _ _

/-- Positive-definite quadratic-Frobenius lower bound on `omracLyapunov` in terms of entrywise
squared sums. -/
theorem exists_pos_quadratic_sum_le_omracLyapunov {n m : ℕ} (params : OMRACParams n m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (e_x : EuclideanSpace ℝ (Fin n))
      (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ) (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ),
      c * (‖e_x‖ ^ 2 + (∑ i : Fin m, ∑ j : Fin n, θ_tilde_x i j ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, θ_tilde_r i j ^ 2)) ≤
        omracLyapunov params e_x θ_tilde_x θ_tilde_r := by
  obtain ⟨μP, hμP, hP⟩ := inner_toEuclideanLin_posDef_lower params.hP_posDef
  obtain ⟨μX, hμX, hX⟩ := trace_mul_inv_mul_transpose_mul_diag_lower params.hΓx_posDef params.hΛ_pos
  obtain ⟨μR, hμR, hR⟩ := trace_mul_inv_mul_transpose_mul_diag_lower params.hΓr_posDef params.hΛ_pos
  set μ : ℝ := min μP (min μX μR)
  refine ⟨μ / 2, half_pos (lt_min hμP (lt_min hμX hμR)), fun e_x θ_tilde_x θ_tilde_r ↦ ?_⟩
  have h1 : μ * ‖e_x‖ ^ 2 ≤ ⟪e_x, params.P.toEuclideanLin e_x⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (min_le_left μP (min μX μR)) (sq_nonneg _)).trans (hP e_x)
  have hμ_le_X : μ ≤ μX := (min_le_right μP (min μX μR)).trans (min_le_left μX μR)
  have hμ_le_R : μ ≤ μR := (min_le_right μP (min μX μR)).trans (min_le_right μX μR)
  have h2 : μ * (∑ i : Fin m, ∑ j : Fin n, θ_tilde_x i j ^ 2) ≤
      (θ_tilde_x * params.Γ_x⁻¹ * θ_tilde_xᵀ * params.Λ).trace :=
    (mul_le_mul_of_nonneg_right hμ_le_X
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hX θ_tilde_x)
  have h3 : μ * (∑ i : Fin m, ∑ j : Fin m, θ_tilde_r i j ^ 2) ≤
      (θ_tilde_r * params.Γ_r⁻¹ * θ_tilde_rᵀ * params.Λ).trace :=
    (mul_le_mul_of_nonneg_right hμ_le_R
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hR θ_tilde_r)
  rw [omracLyapunov_def]; linarith

private lemma matrix_norm_sq_le_sum_sq {l k : ℕ} (M : Matrix (Fin l) (Fin k) ℝ) :
    ‖M‖ ^ 2 ≤ ∑ i : Fin l, ∑ j : Fin k, M i j ^ 2 := by
  have hnonneg : 0 ≤ Real.sqrt (∑ i : Fin l, ∑ j : Fin k, M i j ^ 2) := Real.sqrt_nonneg _
  have hnorm : ‖M‖ ≤ Real.sqrt (∑ i : Fin l, ∑ j : Fin k, M i j ^ 2) := by
    rw [Matrix.norm_le_iff hnonneg]
    intro i j; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  calc ‖M‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin l, ∑ j : Fin k, M i j ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ∑ i : Fin l, ∑ j : Fin k, M i j ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Positive-definite quadratic lower bound on `omracLyapunov` in terms of `‖e_x‖ ^ 2`,
`‖θ_tilde_x‖ ^ 2`, and `‖θ_tilde_r‖ ^ 2`. -/
theorem exists_pos_quadratic_le_omracLyapunov {n m : ℕ} (params : OMRACParams n m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (e_x : EuclideanSpace ℝ (Fin n))
      (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ) (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ),
      c * (‖e_x‖ ^ 2 + ‖θ_tilde_x‖ ^ 2 + ‖θ_tilde_r‖ ^ 2) ≤
        omracLyapunov params e_x θ_tilde_x θ_tilde_r := by
  obtain ⟨c, hc, hsum⟩ := exists_pos_quadratic_sum_le_omracLyapunov params
  refine ⟨c, hc, fun e_x θ_tilde_x θ_tilde_r ↦ ?_⟩
  have hx := matrix_norm_sq_le_sum_sq θ_tilde_x
  have hr := matrix_norm_sq_le_sum_sq θ_tilde_r
  exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans (hsum e_x θ_tilde_x θ_tilde_r)

/-- Nonnegativity of `omracLyapunov`. -/
theorem omracLyapunov_nonneg {n m : ℕ} (params : OMRACParams n m)
    (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
    (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ omracLyapunov params e_x θ_tilde_x θ_tilde_r := by
  obtain ⟨c, hc, hle⟩ := exists_pos_quadratic_le_omracLyapunov params
  exact (mul_nonneg hc.le (by positivity)).trans (hle e_x θ_tilde_x θ_tilde_r)

private def matEntryCLM {l k : ℕ} (i : Fin l) (j : Fin k) :
    Matrix (Fin l) (Fin k) ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  convert HasDerivAt.sum hf using 1
  ext x; simp

private lemma hasDerivAt_trace_mul_inv_mul_transpose_mul {l k : ℕ}
    {Θ : ℝ → Matrix (Fin l) (Fin k) ℝ} {dΘ : Matrix (Fin l) (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ} {Λ : Matrix (Fin l) (Fin l) ℝ} {t : ℝ}
    (hΘ : HasDerivAt Θ dΘ t) (hΓ : Γ.IsSymm) (hΛ : Λ.IsSymm) :
    HasDerivAt (fun s ↦ (Θ s * Γ⁻¹ * (Θ s)ᵀ * Λ).trace)
      (2 * (dΘ * Γ⁻¹ * (Θ t)ᵀ * Λ).trace) t := by
  have hij : ∀ i j, HasDerivAt (fun s ↦ Θ s i j) (dΘ i j) t := fun i j ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t ((matEntryCLM i j).hasFDerivAt (𝕜 := ℝ)) hΘ
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin l, ∑ b : Fin l, ∑ a : Fin k, ∑ j : Fin k,
        Θ s i j * Γ⁻¹ j a * Θ s b a * Λ b i)
      (∑ i : Fin l, ∑ b : Fin l, ∑ a : Fin k, ∑ j : Fin k,
        (dΘ i j * Γ⁻¹ j a * Θ t b a * Λ b i + Θ t i j * Γ⁻¹ j a * dΘ b a * Λ b i)) t := by
    refine hasDerivAt_finset_sum Finset.univ fun i _ ↦
      hasDerivAt_finset_sum Finset.univ fun b _ ↦
        hasDerivAt_finset_sum Finset.univ fun a _ ↦
          hasDerivAt_finset_sum Finset.univ fun j _ ↦ ?_
    have h1 : HasDerivAt (fun s ↦ Θ s i j * Γ⁻¹ j a) (dΘ i j * Γ⁻¹ j a) t :=
      (hij i j).mul_const (Γ⁻¹ j a)
    have h2 : HasDerivAt (fun s ↦ Θ s i j * Γ⁻¹ j a * Θ s b a)
        (dΘ i j * Γ⁻¹ j a * Θ t b a + Θ t i j * Γ⁻¹ j a * dΘ b a) t :=
      h1.mul (hij b a)
    exact (h2.mul_const (Λ b i)).congr_deriv (by ring)
  have htr_eq : ∀ A B : Matrix (Fin l) (Fin k) ℝ,
      (A * Γ⁻¹ * Bᵀ * Λ).trace =
        ∑ i : Fin l, ∑ b : Fin l, ∑ a : Fin k, ∑ j : Fin k, A i j * Γ⁻¹ j a * B b a * Λ b i := by
    intro A B
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
  have hsym_tr : (Θ t * Γ⁻¹ * dΘᵀ * Λ).trace = (dΘ * Γ⁻¹ * (Θ t)ᵀ * Λ).trace := by
    rw [← Matrix.trace_transpose, Matrix.trace_mul_comm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      hΓ.eq, hΛ.eq, Matrix.mul_assoc]
  have hfn : (fun s ↦ (Θ s * Γ⁻¹ * (Θ s)ᵀ * Λ).trace) =
      fun s ↦ ∑ i : Fin l, ∑ b : Fin l, ∑ a : Fin k, ∑ j : Fin k,
        Θ s i j * Γ⁻¹ j a * Θ s b a * Λ b i := funext fun s ↦ htr_eq (Θ s) (Θ s)
  rw [hfn]; refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib, ← htr_eq, hsym_tr]; ring

private lemma trace_vecMulVec_mul {m k : ℕ} (u : Fin m → ℝ) (v : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin m) ℝ) :
    (Matrix.vecMulVec u v * A).trace = v ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma trace_neg_vecMulVec_mul_inv_mul_transpose_mul {n m k : ℕ}
    (B_p : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (e_x : EuclideanSpace ℝ (Fin n)) (Γ : Matrix (Fin k) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) (Θ : Matrix (Fin m) (Fin k) ℝ)
    (Λ : Matrix (Fin m) (Fin m) ℝ)
    (hΓ_pos : Γ.PosDef) (hΓ_symm : Γ.IsSymm) (hΛ_symm : Λ.IsSymm) (hP_symm : P.IsSymm) :
    ((-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp)) * Γ⁻¹ * Θᵀ * Λ).trace =
      -⟪e_x, (P * B_p * Λ).toEuclideanLin (Θ.toEuclideanLin v)⟫_ℝ := by
  have hdetΓ : IsUnit Γ.det := isUnit_iff_ne_zero.mpr hΓ_pos.det_pos.ne'
  have hrow : Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ v.ofLp) * Γ⁻¹ =
      Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) v.ofLp := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hsum : ∑ a : Fin k, (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) i * (Γ *ᵥ v.ofLp) a * Γ⁻¹ a j =
        (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) i * ∑ a : Fin k, (Γ *ᵥ v.ofLp) a * Γ⁻¹ a j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum]; congr 1
    have hmul : ∑ a : Fin k, (Γ *ᵥ v.ofLp) a * Γ⁻¹ a j = ((Γ *ᵥ v.ofLp) ᵥ* Γ⁻¹) j := rfl
    rw [hmul, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hΓ_symm.eq,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetΓ, Matrix.one_mulVec]
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, hrow, Matrix.trace_neg,
    Matrix.mul_assoc _ Θᵀ Λ, trace_vecMulVec_mul]
  congr 1
  have htrans : (Θᵀ * Λ * (B_pᵀ * P))ᵀ = P * B_p * Λ * Θ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP_symm.eq, hΛ_symm.eq,
      Matrix.mul_assoc]
  have hdot : v.ofLp ⬝ᵥ ((Θᵀ * Λ) *ᵥ (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp))) =
      e_x.ofLp ⬝ᵥ ((P * B_p * Λ * Θ) *ᵥ v.ofLp) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Θᵀ * Λ) B_pᵀ P,
      Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, htrans]
  rw [hdot, inner_rect_toEuclideanLin]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma hasDerivAt_half_inner_toEuclideanLin {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) {x : ℝ → EuclideanSpace ℝ (Fin k)} {dx : EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪x s, M.toEuclideanLin (x s)⟫_ℝ)
      ⟪x t, M.toEuclideanLin dx⟫_ℝ t := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hLx : HasDerivAt (fun s ↦ L (x s)) (L dx) t := L.hasFDerivAt.comp_hasDerivAt t hx
  have hinner : HasDerivAt (fun s ↦ ⟪x s, L (x s)⟫_ℝ) (⟪x t, L dx⟫_ℝ + ⟪dx, L (x t)⟫_ℝ) t :=
    hx.inner ℝ hLx
  have hsym : ⟪dx, L (x t)⟫_ℝ = ⟪x t, L dx⟫_ℝ := by
    change ⟪dx, M.toEuclideanLin (x t)⟫_ℝ = ⟪x t, M.toEuclideanLin dx⟫_ℝ
    rw [inner_rect_toEuclideanLin, inner_rect_toEuclideanLin,
      Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM.eq]
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  change (1 / 2 : ℝ) * (⟪x t, L dx⟫_ℝ + ⟪dx, L (x t)⟫_ℝ) = ⟪x t, L dx⟫_ℝ
  rw [hsym]; ring

/-- Exact Lyapunov dissipation identity along any OMRAC trajectory on `[t₀, ∞)`:
`d/dt V(e_x(t), θ̃_x(t), θ̃_r(t)) = -(1/2) ⟪e_x(t), Q e_x(t)⟫`. -/
theorem omracLyapunov_traj_hasDerivAt {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt (fun s ↦ omracLyapunov params (traj.stateError s)
        (traj.paramErrorX s) (traj.paramErrorR s))
      (-(1 / 2 : ℝ) * ⟪traj.stateError t, params.Q.toEuclideanLin (traj.stateError t)⟫_ℝ) t := by
  have hP_symm := isSymm_of_posDef params.hP_posDef
  have hΓx_symm := isSymm_of_posDef params.hΓx_posDef
  have hΓr_symm := isSymm_of_posDef params.hΓr_posDef
  have hΛ_symm : params.Λ.IsSymm := Matrix.isSymm_diagonal params.diagΛ
  have hd_ex := hasDerivAt_half_inner_toEuclideanLin hP_symm (traj.stateError_hasDerivAt ht)
  have hd_θx : HasDerivAt (fun s ↦ (1 / 2 : ℝ) *
      (traj.paramErrorX s * params.Γ_x⁻¹ * (traj.paramErrorX s)ᵀ * params.Λ).trace)
      ((-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.x_p t - traj.x_m t).ofLp))
        (params.Γ_x *ᵥ (traj.x_p t).ofLp)) * params.Γ_x⁻¹ *
        (traj.paramErrorX t)ᵀ * params.Λ).trace t := by
    have hθx' : HasDerivAt traj.paramErrorX
        (-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.x_p t - traj.x_m t).ofLp))
          (params.Γ_x *ᵥ (traj.x_p t).ofLp)) t :=
      (traj.hθ_x_deriv t ht).sub_const params.θ_x_star
    exact ((hasDerivAt_trace_mul_inv_mul_transpose_mul hθx' hΓx_symm hΛ_symm).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)
  have hd_θr : HasDerivAt (fun s ↦ (1 / 2 : ℝ) *
      (traj.paramErrorR s * params.Γ_r⁻¹ * (traj.paramErrorR s)ᵀ * params.Λ).trace)
      ((-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.x_p t - traj.x_m t).ofLp))
        (params.Γ_r *ᵥ (traj.r_s t).ofLp)) * params.Γ_r⁻¹ *
        (traj.paramErrorR t)ᵀ * params.Λ).trace t := by
    have hθr' : HasDerivAt traj.paramErrorR
        (-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.x_p t - traj.x_m t).ofLp))
          (params.Γ_r *ᵥ (traj.r_s t).ofLp)) t :=
      (traj.hθ_r_deriv t ht).sub_const params.θ_r_star
    exact ((hasDerivAt_trace_mul_inv_mul_transpose_mul hθr' hΓr_symm hΛ_symm).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)
  refine ((hd_ex.add hd_θx).add hd_θr).congr_deriv ?_
  have htr_x := trace_neg_vecMulVec_mul_inv_mul_transpose_mul params.B_p params.P
    (traj.stateError t) params.Γ_x (traj.x_p t) (traj.paramErrorX t) params.Λ
    params.hΓx_posDef hΓx_symm hΛ_symm hP_symm
  have htr_r := trace_neg_vecMulVec_mul_inv_mul_transpose_mul params.B_p params.P
    (traj.stateError t) params.Γ_r (traj.r_s t) (traj.paramErrorR t) params.Λ
    params.hΓr_posDef hΓr_symm hΛ_symm hP_symm
  change ⟪traj.stateError t, params.P.toEuclideanLin
      (params.A_m.toEuclideanLin (traj.stateError t) +
        (params.B_p * params.Λ).toEuclideanLin (traj.controlError t))⟫_ℝ +
    ((-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.stateError t).ofLp))
      (params.Γ_x *ᵥ (traj.x_p t).ofLp)) * params.Γ_x⁻¹ *
      (traj.paramErrorX t)ᵀ * params.Λ).trace +
    ((-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.stateError t).ofLp))
      (params.Γ_r *ᵥ (traj.r_s t).ofLp)) * params.Γ_r⁻¹ *
      (traj.paramErrorR t)ᵀ * params.Λ).trace = _
  rw [htr_x, htr_r, map_add, inner_add_right, traj.controlError_eq, map_add]
  have hcross : ⟪traj.stateError t, params.P.toEuclideanLin
      ((params.B_p * params.Λ).toEuclideanLin ((traj.paramErrorX t).toEuclideanLin (traj.x_p t)) +
        (params.B_p * params.Λ).toEuclideanLin
          ((traj.paramErrorR t).toEuclideanLin (traj.r_s t)))⟫_ℝ =
      ⟪traj.stateError t, (params.P * params.B_p * params.Λ).toEuclideanLin
        ((traj.paramErrorX t).toEuclideanLin (traj.x_p t))⟫_ℝ +
      ⟪traj.stateError t, (params.P * params.B_p * params.Λ).toEuclideanLin
        ((traj.paramErrorR t).toEuclideanLin (traj.r_s t))⟫_ℝ := by
    rw [map_add, inner_add_right]
    congr 1 <;>
      · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
  have hlyap_quad : ⟪traj.stateError t, params.P.toEuclideanLin
      (params.A_m.toEuclideanLin (traj.stateError t))⟫_ℝ =
      -(1 / 2 : ℝ) * ⟪traj.stateError t, params.Q.toEuclideanLin (traj.stateError t)⟫_ℝ := by
    have hPA : ⟪traj.stateError t, params.P.toEuclideanLin
        (params.A_m.toEuclideanLin (traj.stateError t))⟫_ℝ =
        (traj.stateError t).ofLp ⬝ᵥ ((params.P * params.A_m) *ᵥ (traj.stateError t).ofLp) := by
      rw [inner_rect_toEuclideanLin]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hAP : (traj.stateError t).ofLp ⬝ᵥ ((params.P * params.A_m) *ᵥ (traj.stateError t).ofLp) =
        (traj.stateError t).ofLp ⬝ᵥ ((params.A_mᵀ * params.P) *ᵥ (traj.stateError t).ofLp) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
        Matrix.transpose_mul, hP_symm.eq]
    have hsum : (traj.stateError t).ofLp ⬝ᵥ ((params.A_mᵀ * params.P) *ᵥ (traj.stateError t).ofLp) +
        (traj.stateError t).ofLp ⬝ᵥ ((params.P * params.A_m) *ᵥ (traj.stateError t).ofLp) =
        -⟪traj.stateError t, params.Q.toEuclideanLin (traj.stateError t)⟫_ℝ := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, params.hLyap, Matrix.neg_mulVec,
        dotProduct_neg, inner_rect_toEuclideanLin]
    linarith
  rw [hcross, hlyap_quad]; ring

/-- Antitonicity of `omracLyapunov` along any OMRAC trajectory on `[t₀, ∞)`. -/
theorem omracLyapunov_traj_antitoneOn {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) :
    AntitoneOn (fun s ↦ omracLyapunov params (traj.stateError s)
      (traj.paramErrorX s) (traj.paramErrorR s)) (Set.Ici t₀) := by
  let V : ℝ → ℝ := fun s ↦ omracLyapunov params (traj.stateError s)
    (traj.paramErrorX s) (traj.paramErrorR s)
  let V' : ℝ → ℝ := fun s ↦
    -(1 / 2 : ℝ) * ⟪traj.stateError s, params.Q.toEuclideanLin (traj.stateError s)⟫_ℝ
  have hcont : ContinuousOn V (Set.Ici t₀) := fun s hs ↦
    (omracLyapunov_traj_hasDerivAt traj hs).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    (omracLyapunov_traj_hasDerivAt traj hs).hasDerivWithinAt
  exact (ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
    (B := V t₀ + 1) hcont hderiv (by linarith) fun s _ _ ↦ by
      have hq : 0 ≤ (traj.stateError s).ofLp ⬝ᵥ (params.Q *ᵥ (traj.stateError s).ofLp) := by
        simpa using params.hQ_posDef.posSemidef.dotProduct_mulVec_nonneg (traj.stateError s).ofLp
      have hinner : 0 ≤ ⟪traj.stateError s, params.Q.toEuclideanLin (traj.stateError s)⟫_ℝ := by
        rwa [inner_rect_toEuclideanLin]
      dsimp only [V']; linarith).2

/-- Lyapunov upper bound `V(t) ≤ V(t₀)` for all `t ≥ t₀`. -/
theorem omracLyapunov_traj_le {n m : ℕ} {params : OMRACParams n m} {t₀ : ℝ}
    (traj : OMRACTrajectory params t₀) {t : ℝ} (ht : t ≥ t₀) :
    omracLyapunov params (traj.stateError t) (traj.paramErrorX t) (traj.paramErrorR t) ≤
      omracLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀) (traj.paramErrorR t₀) :=
  omracLyapunov_traj_antitoneOn traj le_rfl ht ht

private lemma uniformContinuousOn_Ici_of_hasDerivAt_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {t₀ M : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t) (hM : 0 ≤ M) (hbdd : ∀ t ≥ t₀, ‖f' t‖ ≤ M) :
    UniformContinuousOn f (Set.Ici t₀) := by
  have hlip : ∀ s ∈ Set.Ici t₀, ∀ t ∈ Set.Ici t₀, ‖f t - f s‖ ≤ M * ‖t - s‖ := fun s hs t ht ↦
    (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hf r hr).hasDerivWithinAt) (fun r hr ↦ hbdd r hr) hs ht
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun t ht s hs hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖f t - f s‖ ≤ M * ‖t - s‖ := hlip s hs t ht
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM
    _ < (M + 1) * (ε / (M + 1)) := by
        have hpos : 0 < ε / (M + 1) := div_pos hε (by linarith); nlinarith
    _ = ε := mul_div_cancel₀ _ (by linarith)

private lemma norm_toEuclideanLin_le {l k : ℕ} (M : Matrix (Fin l) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    ‖M.toEuclideanLin v‖ ≤ (l * k : ℝ) * ‖M‖ * ‖v‖ := by
  have hw_le : ∀ w : EuclideanSpace ℝ (Fin l), ‖w‖ ≤ ∑ i : Fin l, |w i| := fun w ↦ by
    have hw : w = ∑ i : Fin l, w i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply]
    calc ‖w‖ = ‖∑ i : Fin l, w i • EuclideanSpace.single i (1 : ℝ)‖ := by nth_rw 1 [hw]
      _ ≤ ∑ i : Fin l, ‖w i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin l, |w i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single,
            norm_one, mul_one]
  refine (hw_le (M.toEuclideanLin v)).trans ?_
  calc ∑ i : Fin l, |(M.toEuclideanLin v) i|
      = ∑ i : Fin l, |∑ j : Fin k, M i j * v j| := rfl
    _ ≤ ∑ i : Fin l, ∑ j : Fin k, |M i j * v j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin l, ∑ _j : Fin k, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using M.norm_apply_le_norm (i := i) (j := j))
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j) (abs_nonneg _) (norm_nonneg _)
    _ = (l * k : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma norm_toEuclideanLin_mul_le {l k : ℕ} {M : Matrix (Fin l) (Fin k) ℝ}
    {v : EuclideanSpace ℝ (Fin k)} {cM cv : ℝ}
    (hcM : 0 ≤ cM) (hM : ‖M‖ ≤ cM) (hv : ‖v‖ ≤ cv) :
    ‖M.toEuclideanLin v‖ ≤ (l * k : ℝ) * cM * cv :=
  (norm_toEuclideanLin_le M v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hM (by positivity)) hv (norm_nonneg _) (by positivity))

private lemma norm_neg_vecMulVec_BpTP_le {n m k : ℕ}
    (B_p : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin k) (Fin k) ℝ) (e_x : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin k)) {ce cw : ℝ} (hce : 0 ≤ ce) (hcw : 0 ≤ cw)
    (he : ‖e_x‖ ≤ ce) (hw : ‖w‖ ≤ cw) :
    ‖-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ w.ofLp)‖ ≤
      (‖(B_pᵀ * P).toEuclideanLin.toContinuousLinearMap‖ * ce) *
        (‖Γ.toEuclideanLin.toContinuousLinearMap‖ * cw) := by
  let BpTP := (B_pᵀ * P).toEuclideanLin.toContinuousLinearMap
  let Γ_clm := Γ.toEuclideanLin.toContinuousLinearMap
  rw [norm_neg, Matrix.norm_le_iff (mul_nonneg (mul_nonneg (norm_nonneg _) hce)
    (mul_nonneg (norm_nonneg _) hcw))]
  intro i j; rw [Real.norm_eq_abs, Matrix.vecMulVec_apply, abs_mul]
  have hi : |(B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) i| ≤ ‖BpTP‖ * ce := by
    have heq : (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) i = (BpTP e_x) i := by
      simp [BpTP, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [heq, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans
      ((ContinuousLinearMap.le_opNorm BpTP e_x).trans
        (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
  have hj : |(Γ *ᵥ w.ofLp) j| ≤ ‖Γ_clm‖ * cw := by
    have heq : (Γ *ᵥ w.ofLp) j = (Γ_clm w) j := rfl
    rw [heq, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ j).trans
      ((ContinuousLinearMap.le_opNorm Γ_clm w).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
  exact mul_le_mul hi hj (abs_nonneg _) (mul_nonneg (norm_nonneg _) hce)

private lemma hasDerivAt_toEuclideanLin_apply {l k : ℕ}
    {M : ℝ → Matrix (Fin l) (Fin k) ℝ} {dM : Matrix (Fin l) (Fin k) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin k)} {dv : EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hM : HasDerivAt M dM t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ (M s).toEuclideanLin (v s))
      (dM.toEuclideanLin (v t) + (M t).toEuclideanLin dv) t := by
  let e_l : (Fin l → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (EuclideanSpace.equiv (Fin l) ℝ).symm.toContinuousLinearMap
  let e_k : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ) :=
    (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap
  have hcoord : ∀ i : Fin l, HasDerivAt (fun s ↦ ((M s).toEuclideanLin (v s)) i)
      ((dM.toEuclideanLin (v t) + (M t).toEuclideanLin dv) i) t := fun i ↦ by
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin k, M s i j * v s j)
        (∑ j : Fin k, (dM i j * v t j + M t i j * dv j)) t := by
      refine hasDerivAt_finset_sum Finset.univ fun j _ ↦ ?_
      have h1 : HasDerivAt (fun s ↦ M s i j) (dM i j) t :=
        HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t ((matEntryCLM i j).hasFDerivAt (𝕜 := ℝ)) hM
      have h2 : HasDerivAt (fun s ↦ v s j) (dv j) t :=
        HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t
          (((ContinuousLinearMap.proj j).comp e_k).hasFDerivAt (𝕜 := ℝ)) hv
      exact h1.mul h2
    refine hsum.congr_deriv ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_add_distrib]
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t (e_l.hasFDerivAt (𝕜 := ℝ)) (hasDerivAt_pi.mpr hcoord)

private lemma tendsto_of_antitoneOn_bddBelow {V : ℝ → ℝ} {t₀ B : ℝ}
    (hanti : AntitoneOn V (Set.Ici t₀)) (hbdd : ∀ t ≥ t₀, B ≤ V t) :
    ∃ L : ℝ, Tendsto V atTop (𝓝 L) := by
  have hne : (V '' Set.Ici t₀).Nonempty := ⟨V t₀, ⟨t₀, le_rfl, rfl⟩⟩
  have hbb : BddBelow (V '' Set.Ici t₀) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  refine ⟨sInf (V '' Set.Ici t₀), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  refine ⟨max T t₀, fun s hs ↦ ?_⟩
  have hs0 : t₀ ≤ s := (le_max_right T t₀).trans hs
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbb ⟨s, hs0, rfl⟩))]
  linarith [hanti hT0 hs0 ((le_max_left T t₀).trans hs)]

private lemma omrac_error_and_param_bounds {n m : ℕ}
    {params : OMRACParams n m} {t₀ : ℝ} (traj : OMRACTrajectory params t₀) :
    ∃ B_err : ℝ, 0 ≤ B_err ∧
      (∀ t ≥ t₀, ‖traj.stateError t‖ ≤ B_err) ∧
      (∀ t ≥ t₀, ‖traj.paramErrorX t‖ ≤ B_err) ∧
      (∀ t ≥ t₀, ‖traj.paramErrorR t‖ ≤ B_err) := by
  obtain ⟨c_V, hc_V, hV_low⟩ := exists_pos_quadratic_le_omracLyapunov params
  set V0 := omracLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀) (traj.paramErrorR t₀)
  set B_err := Real.sqrt (V0 / c_V)
  have hbound : ∀ {y : ℝ}, 0 ≤ y → c_V * y ^ 2 ≤ V0 → y ≤ B_err := fun {y} hy hcy ↦ by
    rw [← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt ((le_div_iff₀' hc_V).mpr hcy)
  refine ⟨B_err, Real.sqrt_nonneg _, fun t ht ↦ hbound (norm_nonneg _) ?_,
    fun t ht ↦ hbound (norm_nonneg _) ?_, fun t ht ↦ hbound (norm_nonneg _) ?_⟩
  · have hlow := hV_low (traj.stateError t) (traj.paramErrorX t) (traj.paramErrorR t)
    nlinarith [omracLyapunov_traj_le traj ht, sq_nonneg ‖traj.paramErrorX t‖,
      sq_nonneg ‖traj.paramErrorR t‖]
  · have hlow := hV_low (traj.stateError t) (traj.paramErrorX t) (traj.paramErrorR t)
    nlinarith [omracLyapunov_traj_le traj ht, sq_nonneg ‖traj.stateError t‖,
      sq_nonneg ‖traj.paramErrorR t‖]
  · have hlow := hV_low (traj.stateError t) (traj.paramErrorX t) (traj.paramErrorR t)
    nlinarith [omracLyapunov_traj_le traj ht, sq_nonneg ‖traj.stateError t‖,
      sq_nonneg ‖traj.paramErrorX t‖]

private lemma omrac_signal_bounds {n m : ℕ}
    {params : OMRACParams n m} {t₀ B_err M_r : ℝ} (traj : OMRACTrajectory params t₀)
    (hB_err : 0 ≤ B_err) (hMr_nn : 0 ≤ M_r)
    (hex : ∀ t ≥ t₀, ‖traj.stateError t‖ ≤ B_err)
    (hθtx : ∀ t ≥ t₀, ‖traj.paramErrorX t‖ ≤ B_err)
    (hθtr : ∀ t ≥ t₀, ‖traj.paramErrorR t‖ ≤ B_err)
    (hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ M_r) :
    ∃ M_xp M_xm M_θx M_θr M_u M_eu : ℝ, 0 ≤ M_xp ∧ 0 ≤ M_u ∧ 0 ≤ M_eu ∧
      (∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp) ∧ (∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm) ∧
      (∀ t ≥ t₀, ‖traj.θ_hat_x t‖ ≤ M_θx) ∧ (∀ t ≥ t₀, ‖traj.θ_hat_r t‖ ≤ M_θr) ∧
      (∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u) ∧ (∀ t ≥ t₀, ‖traj.controlError t‖ ≤ M_eu) := by
  let A_m_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.A_m
  let B_m_clm := params.B_m.toEuclideanLin.toContinuousLinearMap
  have hrs_cont : ContinuousOn traj.r_s (Set.Ici t₀) := fun t ht ↦
    (traj.hr_s_deriv t ht).continuousAt.continuousWithinAt
  have hxm_sol :
      ODE.IsLinearCaratheodorySolFrom A_m_clm (fun t ↦ B_m_clm (traj.r_s t)) t₀ traj.x_m :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t ht ↦ traj.hx_m_deriv t ht)
      (fun T hT ↦ (B_m_clm.continuous.comp_continuousOn
        (hrs_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT.le)
  obtain ⟨K_iss, α_iss, hK_iss, hα_iss, hiss⟩ := ODE.exists_iss_bound_Ici_of_isHurwitzStable
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff params.A_m).mpr params.hAm_hurwitz)
  set M_xm := K_iss * ‖traj.x_m t₀‖ + (K_iss / α_iss) * (‖B_m_clm‖ * M_r)
  have hxm_bdd : ∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm := fun t ht ↦ by
    have hb := hiss traj.x_m (fun s ↦ B_m_clm (traj.r_s s)) t₀ (‖B_m_clm‖ * M_r)
      hxm_sol (by positivity) (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦
        (ContinuousLinearMap.le_opNorm B_m_clm _).trans
          (mul_le_mul_of_nonneg_left (hMr s hs) (norm_nonneg _))) t ht
    have hexp_le : Real.exp (-α_iss * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    have hterm : K_iss * Real.exp (-α_iss * (t - t₀)) * ‖traj.x_m t₀‖ ≤ K_iss * ‖traj.x_m t₀‖ := by
      calc K_iss * Real.exp (-α_iss * (t - t₀)) * ‖traj.x_m t₀‖
          ≤ K_iss * 1 * ‖traj.x_m t₀‖ := by gcongr
        _ = K_iss * ‖traj.x_m t₀‖ := by ring
    dsimp only [M_xm]; linarith
  set M_xp := M_xm + B_err; set M_θx := B_err + ‖params.θ_x_star‖
  set M_θr := B_err + ‖params.θ_r_star‖
  set M_u := (m * n : ℝ) * M_θx * M_xp + (m * m : ℝ) * M_θr * M_r
  set M_eu := (m * n : ℝ) * B_err * M_xp + (m * m : ℝ) * B_err * M_r
  have hxp_bdd : ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp := fun t ht ↦ by
    have heq : traj.x_p t = traj.x_m t + traj.stateError t := by simp [OMRACTrajectory.stateError]
    rw [heq]; exact (norm_add_le _ _).trans (add_le_add (hxm_bdd t ht) (hex t ht))
  have hθx_bdd : ∀ t ≥ t₀, ‖traj.θ_hat_x t‖ ≤ M_θx := fun t ht ↦ by
    have heq : traj.θ_hat_x t = traj.paramErrorX t + params.θ_x_star := by
      simp [OMRACTrajectory.paramErrorX]
    rw [heq]; exact (norm_add_le _ _).trans (add_le_add_left (hθtx t ht) _)
  have hθr_bdd : ∀ t ≥ t₀, ‖traj.θ_hat_r t‖ ≤ M_θr := fun t ht ↦ by
    have heq : traj.θ_hat_r t = traj.paramErrorR t + params.θ_r_star := by
      simp [OMRACTrajectory.paramErrorR]
    rw [heq]; exact (norm_add_le _ _).trans (add_le_add_left (hθtr t ht) _)
  have hMxm_nn : 0 ≤ M_xm := add_nonneg (mul_nonneg hK_iss.le (norm_nonneg _)) (by positivity)
  have hMxp_nn : 0 ≤ M_xp := add_nonneg hMxm_nn hB_err
  have hMθx_nn : 0 ≤ M_θx := add_nonneg hB_err (norm_nonneg _)
  have hMθr_nn : 0 ≤ M_θr := add_nonneg hB_err (norm_nonneg _)
  refine ⟨M_xp, M_xm, M_θx, M_θr, M_u, M_eu, hMxp_nn, by positivity, by positivity,
    hxp_bdd, hxm_bdd, hθx_bdd, hθr_bdd, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add
      (norm_toEuclideanLin_mul_le hMθx_nn (hθx_bdd t ht) (hxp_bdd t ht))
      (norm_toEuclideanLin_mul_le hMθr_nn (hθr_bdd t ht) (hMr t ht)))
  · rw [traj.controlError_eq]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_toEuclideanLin_mul_le hB_err (hθtx t ht) (hxp_bdd t ht))
      (norm_toEuclideanLin_mul_le hB_err (hθtr t ht) (hMr t ht)))

private lemma omrac_stateError_tendsto_zero {n m : ℕ}
    {params : OMRACParams n m} {t₀ B_err M_eu : ℝ} (traj : OMRACTrajectory params t₀)
    (hB_err : 0 ≤ B_err) (hMeu : 0 ≤ M_eu)
    (hex : ∀ t ≥ t₀, ‖traj.stateError t‖ ≤ B_err)
    (heu : ∀ t ≥ t₀, ‖traj.controlError t‖ ≤ M_eu) :
    Tendsto traj.stateError atTop (𝓝 0) := by
  let A_m_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.A_m
  let BpΛ_clm := (params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap
  let Q_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.Q
  let V' : ℝ → ℝ := fun s ↦
    -((1 / 2 : ℝ) * ⟪traj.stateError s, params.Q.toEuclideanLin (traj.stateError s)⟫_ℝ)
  let V'' : ℝ → ℝ := fun s ↦
    -⟪traj.stateError s, Q_clm (A_m_clm (traj.stateError s) + BpΛ_clm (traj.controlError s))⟫_ℝ
  obtain ⟨L_V, hV_lim⟩ := tendsto_of_antitoneOn_bddBelow (omracLyapunov_traj_antitoneOn traj)
    (fun t _ ↦ omracLyapunov_nonneg params _ _ _)
  have hV'_deriv : ∀ t ≥ t₀, HasDerivAt V' (V'' t) t := fun t ht ↦
    (hasDerivAt_half_inner_toEuclideanLin (isSymm_of_posDef params.hQ_posDef)
      (traj.stateError_hasDerivAt ht)).neg.congr_deriv rfl
  have hV''_bdd : ∀ t ≥ t₀,
      ‖V'' t‖ ≤ B_err * (‖Q_clm‖ * (‖A_m_clm‖ * B_err + ‖BpΛ_clm‖ * M_eu)) := fun t ht ↦ by
    dsimp only [V'']; rw [norm_neg, Real.norm_eq_abs]
    have hdex := (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.le_opNorm A_m_clm _).trans
        (mul_le_mul_of_nonneg_left (hex t ht) (norm_nonneg _)))
      ((ContinuousLinearMap.le_opNorm BpΛ_clm _).trans
        (mul_le_mul_of_nonneg_left (heu t ht) (norm_nonneg _))))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hex t ht)
      ((ContinuousLinearMap.le_opNorm Q_clm _).trans
        (mul_le_mul_of_nonneg_left hdex (norm_nonneg _))) (norm_nonneg _) hB_err)
  have hV'_lim : Tendsto V' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (fun t ht ↦ (omracLyapunov_traj_hasDerivAt traj ht).continuousAt.continuousWithinAt)
      hV_lim (fun t ht ↦ ((omracLyapunov_traj_hasDerivAt traj ht).congr_deriv
        (by dsimp only [V']; ring)).hasDerivWithinAt (s := Set.Ici t))
      (uniformContinuousOn_Ici_of_hasDerivAt_bounded hV'_deriv (by positivity) hV''_bdd)
  obtain ⟨μ_Q, hμ_Q, hQ_ray⟩ := inner_toEuclideanLin_posDef_lower params.hQ_posDef
  have hex_sq_lim : Tendsto (fun t ↦ ‖traj.stateError t‖ ^ 2) atTop (𝓝 0) := by
    have hquad_lim : Tendsto (fun t ↦ (μ_Q / 2) * ‖traj.stateError t‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun t ↦ mul_nonneg (half_pos hμ_Q).le (sq_nonneg _))
        (fun t ↦ ?_) (by simpa using hV'_lim.neg)
      dsimp only [V']; have hray := hQ_ray (traj.stateError t); linarith
    have hlim1 :
        Tendsto (fun t ↦ (2 / μ_Q) * ((μ_Q / 2) * ‖traj.stateError t‖ ^ 2)) atTop (𝓝 0) := by
      simpa using hquad_lim.const_mul (2 / μ_Q)
    refine hlim1.congr fun t ↦ ?_
    have hmul : (2 / μ_Q) * (μ_Q / 2) = 1 := by field_simp [hμ_Q.ne']
    rw [← mul_assoc, hmul, one_mul]
  have hex_sqrt : Tendsto (fun t ↦ Real.sqrt (‖traj.stateError t‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hex_sq_lim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [Real.sqrt_zero] at hex_sqrt
  exact hex_sqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

private lemma omrac_controlError_tendsto_zero {n m : ℕ}
    {params : OMRACParams n m} {t₀ B_err M_xp M_u M_eu M_r M_dr : ℝ}
    (traj : OMRACTrajectory params t₀)
    (hB_err : 0 ≤ B_err) (hMxp : 0 ≤ M_xp) (hMeu : 0 ≤ M_eu) (hMr_nn : 0 ≤ M_r)
    (hex : ∀ t ≥ t₀, ‖traj.stateError t‖ ≤ B_err) (hxp : ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp)
    (hθtx : ∀ t ≥ t₀, ‖traj.paramErrorX t‖ ≤ B_err)
    (hθtr : ∀ t ≥ t₀, ‖traj.paramErrorR t‖ ≤ B_err)
    (hu : ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u) (heu : ∀ t ≥ t₀, ‖traj.controlError t‖ ≤ M_eu)
    (hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ M_r) (hMdr : ∀ t ≥ t₀, ‖traj.r_s' t‖ ≤ M_dr)
    (hex_lim : Tendsto traj.stateError atTop (𝓝 0)) :
    Tendsto traj.controlError atTop (𝓝 0) := by
  let A_m_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.A_m
  let A_p_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.A_p
  let BpΛ := params.B_p * params.Λ
  let BpΛ_clm := BpΛ.toEuclideanLin.toContinuousLinearMap
  let BpTP := (params.B_pᵀ * params.P).toEuclideanLin.toContinuousLinearMap
  let Γx_clm := params.Γ_x.toEuclideanLin.toContinuousLinearMap
  let Γr_clm := params.Γ_r.toEuclideanLin.toContinuousLinearMap
  let e_x' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    A_m_clm (traj.stateError t) + BpΛ_clm (traj.controlError t)
  set M_dxp := ‖A_p_clm‖ * M_xp + ‖BpΛ_clm‖ * M_u
  set M_dθx := (‖BpTP‖ * B_err) * (‖Γx_clm‖ * M_xp)
  set M_dθr := (‖BpTP‖ * B_err) * (‖Γr_clm‖ * M_r)
  have hMdxp_nn : 0 ≤ M_dxp := add_nonneg (mul_nonneg (norm_nonneg _) hMxp)
    (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hu t₀ le_rfl)))
  have hMdθx_nn : 0 ≤ M_dθx := mul_nonneg (mul_nonneg (norm_nonneg _) hB_err)
    (mul_nonneg (norm_nonneg _) hMxp)
  have hMdθr_nn : 0 ≤ M_dθr := mul_nonneg (mul_nonneg (norm_nonneg _) hB_err)
    (mul_nonneg (norm_nonneg _) hMr_nn)
  have hMdr_nn : 0 ≤ M_dr := (norm_nonneg _).trans (hMdr t₀ le_rfl)
  let x_p' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    A_p_clm (traj.x_p t) + BpΛ_clm (traj.controlInput t)
  let e_u' : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    ((-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.x_p t - traj.x_m t).ofLp))
      (params.Γ_x *ᵥ (traj.x_p t).ofLp)).toEuclideanLin (traj.x_p t) +
      (traj.paramErrorX t).toEuclideanLin (x_p' t)) +
    ((-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.x_p t - traj.x_m t).ofLp))
      (params.Γ_r *ᵥ (traj.r_s t).ofLp)).toEuclideanLin (traj.r_s t) +
      (traj.paramErrorR t).toEuclideanLin (traj.r_s' t))
  have heu_deriv : ∀ t ≥ t₀, HasDerivAt traj.controlError (e_u' t) t := fun t ht ↦ by
    have heq : traj.controlError = fun s ↦
        (traj.paramErrorX s).toEuclideanLin (traj.x_p s) +
          (traj.paramErrorR s).toEuclideanLin (traj.r_s s) := funext traj.controlError_eq
    rw [heq]
    exact (hasDerivAt_toEuclideanLin_apply ((traj.hθ_x_deriv t ht).sub_const params.θ_x_star)
      (traj.hx_p_deriv t ht)).add
      (hasDerivAt_toEuclideanLin_apply ((traj.hθ_r_deriv t ht).sub_const params.θ_r_star)
        (traj.hr_s_deriv t ht))
  have hdeu_bdd : ∀ t ≥ t₀, ‖e_u' t‖ ≤
      ((m * n : ℝ) * M_dθx * M_xp + (m * n : ℝ) * B_err * M_dxp) +
        ((m * m : ℝ) * M_dθr * M_r + (m * m : ℝ) * B_err * M_dr) := fun t ht ↦ by
    have hdθx := norm_neg_vecMulVec_BpTP_le params.B_p params.P params.Γ_x
      (traj.stateError t) (traj.x_p t) hB_err hMxp (hex t ht) (hxp t ht)
    have hdθr := norm_neg_vecMulVec_BpTP_le params.B_p params.P params.Γ_r
      (traj.stateError t) (traj.r_s t) hB_err hMr_nn (hex t ht) (hMr t ht)
    have hdxp : ‖x_p' t‖ ≤ M_dxp := (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.le_opNorm A_p_clm _).trans
        (mul_le_mul_of_nonneg_left (hxp t ht) (norm_nonneg _)))
      ((ContinuousLinearMap.le_opNorm BpΛ_clm _).trans
        (mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _))))
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        (norm_toEuclideanLin_mul_le hMdθx_nn hdθx (hxp t ht))
        (norm_toEuclideanLin_mul_le hB_err (hθtx t ht) hdxp)))
      ((norm_add_le _ _).trans (add_le_add
        (norm_toEuclideanLin_mul_le hMdθr_nn hdθr (hMr t ht))
        (norm_toEuclideanLin_mul_le hB_err (hθtr t ht) (hMdr t ht)))))
  have hex'_lim : Tendsto e_x' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (fun t ht ↦ (traj.stateError_hasDerivAt ht).continuousAt.continuousWithinAt)
      hex_lim (fun t ht ↦ (traj.stateError_hasDerivAt ht).hasDerivWithinAt)
      (uniformContinuousOn_Ici_of_hasDerivAt_bounded
        (fun t ht ↦ (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t
          (A_m_clm.hasFDerivAt (𝕜 := ℝ)) (traj.stateError_hasDerivAt ht)).add
          (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t
            (BpΛ_clm.hasFDerivAt (𝕜 := ℝ)) (heu_deriv t ht)))
        (by positivity) fun t ht ↦ (norm_add_le _ _).trans (add_le_add
          ((ContinuousLinearMap.le_opNorm A_m_clm _).trans (mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add
              ((ContinuousLinearMap.le_opNorm A_m_clm _).trans
                (mul_le_mul_of_nonneg_left (hex t ht) (norm_nonneg _)))
              ((ContinuousLinearMap.le_opNorm BpΛ_clm _).trans
                (mul_le_mul_of_nonneg_left (heu t ht) (norm_nonneg _))))) (norm_nonneg _)))
          ((ContinuousLinearMap.le_opNorm BpΛ_clm _).trans
            (mul_le_mul_of_nonneg_left (hdeu_bdd t ht) (norm_nonneg _)))))
  have hBpΛ_eu_lim : Tendsto (fun t ↦ BpΛ_clm (traj.controlError t)) atTop (𝓝 0) := by
    have heq : (fun t ↦ BpΛ_clm (traj.controlError t)) =
        fun t ↦ e_x' t - A_m_clm (traj.stateError t) :=
      funext fun t ↦ by dsimp only [e_x']; abel
    rw [heq]
    have hAm_lim : Tendsto (A_m_clm ∘ traj.stateError) atTop (𝓝 0) := by
      simpa using (A_m_clm.continuous.tendsto 0).comp hex_lim
    simpa using hex'_lim.sub hAm_lim
  have hBpΛ_rank : BpΛ.rank = m := by
    refine le_antisymm BpΛ.rank_le_width ?_
    calc m = params.B_m.rank := params.hBm_rank.symm
      _ = (BpΛ * params.θ_r_star).rank := by rw [params.hMatch_r]; rfl
      _ ≤ BpΛ.rank := Matrix.rank_mul_le_left _ _
  obtain ⟨μ_B, hμ_B, hB_ray⟩ :=
    inner_toEuclideanLin_posDef_lower (posDef_transpose_mul_self_of_rank_eq hBpΛ_rank)
  have heu_sq_lim : Tendsto (fun t ↦ ‖traj.controlError t‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_sq : Tendsto (fun t ↦ ‖BpΛ_clm (traj.controlError t)‖ ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t ↦ ‖BpΛ_clm (traj.controlError t)‖ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
        ((continuous_pow 2).tendsto (0 : ℝ)).comp
          (tendsto_zero_iff_norm_tendsto_zero.mp hBpΛ_eu_lim)
      simpa using hsq
    have hscaled : Tendsto (fun t ↦ μ_B * ‖traj.controlError t‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun t ↦ mul_nonneg hμ_B.le (sq_nonneg _)) (fun t ↦ ?_) hnorm_sq
      have hquad : ⟪traj.controlError t, (BpΛᵀ * BpΛ).toEuclideanLin (traj.controlError t)⟫_ℝ =
          ‖BpΛ_clm (traj.controlError t)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪traj.controlError t, (BpΛᵀ * BpΛ).toEuclideanLin (traj.controlError t)⟫_ℝ =
          ⟪BpΛ.toEuclideanLin (traj.controlError t), BpΛ.toEuclideanLin (traj.controlError t)⟫_ℝ
        rw [inner_rect_toEuclideanLin, inner_rect_toEuclideanLin,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rfl
      rw [← hquad]; exact hB_ray (traj.controlError t)
    have hlim1 : Tendsto (fun t ↦ μ_B⁻¹ * (μ_B * ‖traj.controlError t‖ ^ 2)) atTop (𝓝 0) := by
      simpa using hscaled.const_mul μ_B⁻¹
    refine hlim1.congr fun t ↦ ?_
    have hmul : μ_B⁻¹ * μ_B = 1 := inv_mul_cancel₀ hμ_B.ne'
    rw [← mul_assoc, hmul, one_mul]
  have heu_sqrt : Tendsto (fun t ↦ Real.sqrt (‖traj.controlError t‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp heu_sq_lim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [Real.sqrt_zero] at heu_sqrt
  exact heu_sqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Global stability and asymptotic error convergence for open-loop reference model adaptive
control**: For any closed-loop OMRAC trajectory on `[t₀, ∞)`, the plant state `x_p`, reference
state `x_m`, parameter estimates `θ̂_x`, `θ̂_r`, and control input `u` are globally bounded on
`[t₀, ∞)`, and both the state tracking error `e_x(t) = x_p(t) - x_m(t)` and the control error
`e_u(t) = u(t) - u^*(t)` converge to `0` as `t → ∞`. -/
theorem theorem_basic_adaptive_controller {n m : ℕ}
    {params : OMRACParams n m} {t₀ : ℝ} (traj : OMRACTrajectory params t₀) :
    (∃ M_xp : ℝ, ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp) ∧
    (∃ M_xm : ℝ, ∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm) ∧
    (∃ M_θx : ℝ, ∀ t ≥ t₀, ‖traj.θ_hat_x t‖ ≤ M_θx) ∧
    (∃ M_θr : ℝ, ∀ t ≥ t₀, ‖traj.θ_hat_r t‖ ≤ M_θr) ∧
    (∃ M_u : ℝ, ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u) ∧
    Tendsto traj.stateError atTop (𝓝 0) ∧
    Tendsto traj.controlError atTop (𝓝 0) := by
  obtain ⟨B_err, hB_err, hex, hθtx, hθtr⟩ := omrac_error_and_param_bounds traj
  obtain ⟨M_r_raw, hMr_raw⟩ := traj.hr_s_bdd
  obtain ⟨M_dr_raw, hMdr_raw⟩ := traj.hr_s'_bdd
  have hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ max M_r_raw 0 := fun t ht ↦
    (hMr_raw t ht).trans (le_max_left _ _)
  have hMdr : ∀ t ≥ t₀, ‖traj.r_s' t‖ ≤ max M_dr_raw 0 := fun t ht ↦
    (hMdr_raw t ht).trans (le_max_left _ _)
  obtain ⟨M_xp, M_xm, M_θx, M_θr, M_u, M_eu, hMxp, _, hMeu, hxp, hxm, hθx, hθr, hu, heu⟩ :=
    omrac_signal_bounds traj hB_err (le_max_right _ _) hex hθtx hθtr hMr
  have hex_lim := omrac_stateError_tendsto_zero traj hB_err hMeu hex heu
  have heu_lim := omrac_controlError_tendsto_zero traj hB_err hMxp hMeu (le_max_right _ _)
    hex hxp hθtx hθtr hu heu hMr hMdr hex_lim
  exact ⟨⟨M_xp, hxp⟩, ⟨M_xm, hxm⟩, ⟨M_θx, hθx⟩, ⟨M_θr, hθr⟩, ⟨M_u, hu⟩, hex_lim, heu_lim⟩

/-- Non-degenerate two-dimensional single-input (`n = 2, m = 1`) OMRAC benchmark witness with
distinct plant and reference dynamics (`A_p ≠ A_m`), non-unit actuator gain (`Λ ≠ 1`), nonzero
matching parameters (`θ_x^* ≠ 0`, `θ_r^* ≠ 1`), nonzero tracking error `x_p(t) ≠ x_m(t)` for all
`t ≥ 0`, strictly positive decaying Lyapunov energy, and convergence to zero. -/
theorem exists_omracTrajectory_witness_fin2 :
    ∃ (params : OMRACParams 2 1) (traj : OMRACTrajectory params 0),
      params.A_p ≠ params.A_m ∧
      params.Λ ≠ 1 ∧
      params.θ_x_star ≠ 0 ∧
      params.θ_r_star ≠ 1 ∧
      (∀ t ≥ (0 : ℝ), traj.x_p t ≠ traj.x_m t) ∧
      (∀ t ≥ (0 : ℝ), 0 < omracLyapunov params (traj.stateError t)
        (traj.paramErrorX t) (traj.paramErrorR t)) ∧
      (∃ M_xp : ℝ, ∀ t ≥ (0 : ℝ), ‖traj.x_p t‖ ≤ M_xp) ∧
      Tendsto traj.stateError atTop (𝓝 0) ∧
      Tendsto traj.controlError atTop (𝓝 0) := by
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
  obtain ⟨hxp, _, _, _, _, hex, heu⟩ := theorem_basic_adaptive_controller traj
  refine ⟨params, traj, ?_, ?_, ?_, ?_, ?_, ?_, hxp, hex, heu⟩
  · intro heq; have h10 := congrFun (congrFun heq 1) 0; simp [params, A_p, A_m] at h10
  · intro heq; have h00 := congrFun (congrFun heq 0) 0
    simp [params, OMRACParams.Λ, diagΛ] at h00
  · intro heq; have h00 := congrFun (congrFun heq 0) 0; simp [params, θ_x_star] at h00
  · intro heq; have h00 := congrFun (congrFun heq 0) 0; simp [params, θ_r_star] at h00
  · intro t _ heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simp [traj, x_p_curve, x_m_curve] at h0
  · intro t _
    have htx : traj.paramErrorX t = 0 := sub_self θ_x_star
    have htr : traj.paramErrorR t = 0 := sub_self θ_r_star
    rw [omracLyapunov_def, htx, htr]
    simp only [Matrix.zero_mul, Matrix.trace_zero, mul_zero, add_zero]
    have hinner : ⟪traj.stateError t, params.P.toEuclideanLin (traj.stateError t)⟫_ℝ =
        Real.exp (-t) ^ 2 := by
      rw [inner_rect_toEuclideanLin]
      simp [params, traj, OMRACTrajectory.stateError, x_p_curve, x_m_curve,
        dotProduct, Fin.sum_univ_two, sq]
    rw [hinner]
    exact mul_pos (by norm_num) (sq_pos_of_pos (Real.exp_pos (-t)))

/-- **Counterexample to the literal OMRAC parameter-update orientation on `OMRACParams 2 2`**:
on a genuine two-dimensional two-input OMRAC system with `Γ_x = I₂` and `Λ = I₂`, the literal
product `-Γ_x x_p e_xᵀ P B_p` fails to cancel the cross term in `V̇` and yields a strictly
positive Lyapunov time derivative (`9 > 0`), whereas the transposed `m × n` orientation
`-B_pᵀ P e_x x_pᵀ Γ_x` restores the exact dissipation identity `V̇ = -(1/2) ⟪e_x, Q e_x⟫ = -1`. -/
theorem literal_omrac_adaption_law_lyapunov_counterexample :
    ∃ (params : OMRACParams 2 2) (e_x x_p : EuclideanSpace ℝ (Fin 2))
      (θ_tilde_x : Matrix (Fin 2) (Fin 2) ℝ),
      let dθ_lit := -Matrix.vecMulVec (params.Γ_x *ᵥ x_p.ofLp)
        (params.B_pᵀ *ᵥ (params.P *ᵥ e_x.ofLp))
      let dθ_rep := -Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ e_x.ofLp))
        (params.Γ_x *ᵥ x_p.ofLp)
      let e_x_dot := params.A_m.toEuclideanLin e_x +
        (params.B_p * params.Λ).toEuclideanLin (θ_tilde_x.toEuclideanLin x_p)
      let Vdot_lit := ⟪e_x, params.P.toEuclideanLin e_x_dot⟫_ℝ +
        (dθ_lit * params.Γ_x⁻¹ * θ_tilde_xᵀ * params.Λ).trace
      let Vdot_rep := ⟪e_x, params.P.toEuclideanLin e_x_dot⟫_ℝ +
        (dθ_rep * params.Γ_x⁻¹ * θ_tilde_xᵀ * params.Λ).trace
      0 < Vdot_lit ∧
        Vdot_rep = -(1 / 2 : ℝ) * ⟪e_x, params.Q.toEuclideanLin e_x⟫_ℝ := by
  have hAm_hur : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStable := Matrix.isHurwitzStable_neg_one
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
  have hQ_pos : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hLyap : (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1 : Matrix (Fin 2) (Fin 2) ℝ) =
      -((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let params : OMRACParams 2 2 :=
    ⟨(-2 : ℝ) • 1, 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, -1, hAm_hur, 1, hBm_rk, 1, 1,
      hMatch_x, hMatch_r, 1, (2 : ℝ) • 1, Matrix.PosDef.one, hQ_pos, hLyap,
      1, Matrix.PosDef.one, 1, Matrix.PosDef.one⟩
  refine ⟨params, !₂[1, 0], !₂[0, 1], !![0, 10; 0, 0], ?_, ?_⟩
  · have hΛ1 : params.Λ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [params, OMRACParams.Λ, Matrix.diagonal]
    dsimp only
    rw [hΛ1, inner_rect_toEuclideanLin]
    simp [params, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hΛ1 : params.Λ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [params, OMRACParams.Λ, Matrix.diagonal]
    dsimp only
    rw [hΛ1, inner_rect_toEuclideanLin, inner_rect_toEuclideanLin]
    simp [params, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end LyapunovAndStability

end Papers.arxiv_2309_05533

end
