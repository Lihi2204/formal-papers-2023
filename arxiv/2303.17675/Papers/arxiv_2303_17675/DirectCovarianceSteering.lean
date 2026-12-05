module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Covariance Steering Control Design", arXiv:2303.17675 (v1),
   https://arxiv.org/abs/2303.17675v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.WillemsFundamentalLemma
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_17675.ProblemFormulation

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Direct Data-Driven Covariance Steering (`arXiv:2303.17675v1`, Section IV & IV-A)

Formalization of Section IV and Subsection IV-A of Joshua Pilipovsky and Panagiotis Tsiotras,
*Data-Driven Covariance Steering Control Design* (`arXiv:2303.17675v1`), developing the data-driven
feedback parameterization via Willems' fundamental lemma, the change of variables
$S_k = G_k \Sigma_k$, and the relaxed semidefinite program (SDP) with linear matrix inequality
(LMI) Schur-complement reformulation, convexity, relaxation bound, exactness under rank-one
tightness, and closed-loop terminal covariance inclusion.

## Main declarations

- `Papers.arxiv_2303_17675.hankelMatrix`, `Papers.arxiv_2303_17675.hankelWindow`,
  `Papers.arxiv_2303_17675.IsPersistentlyExciting`,
  `Papers.arxiv_2303_17675.IsLtiTrajectoryData`,
  `Papers.arxiv_2303_17675.corollary1_persistence_length_ge`,
  `Papers.arxiv_2303_17675.lemma1_willems_fundamental_lemma`,
  `Papers.arxiv_2303_17675.willems_fundamental_lemma_for_spec`,
  `Papers.arxiv_2303_17675.counterexample_remark3_length_not_sufficient`,
  `Papers.arxiv_2303_17675.hankelWindowNat_succ_eq_sys_mul`: Hankel matrix and persistence of
  excitation recalls, LTI trajectory data predicate, experiment-length necessary lower bound,
  Willems' fundamental lemma full-row-rank condition, counterexample refuting sufficiency of the
  experiment-length bound, and shifted Hankel window identity.
- `Papers.arxiv_2303_17675.GainParamEq`, `Papers.arxiv_2303_17675.GainParamEq.ctrl_eq`,
  `Papers.arxiv_2303_17675.GainParamEq.state_eq`,
  `Papers.arxiv_2303_17675.GainParamEq.closedLoop_eq`,
  `Papers.arxiv_2303_17675.covDynamics_eq_data_G`,
  `Papers.arxiv_2303_17675.covStageCost_eq_data_G`,
  `Papers.arxiv_2303_17675.problem2bFeasible_iff_exists_G`: data-based feedback gain
  parameterization $G_k$ and exact equivalence with `Problem2bFeasible`.
- `Papers.arxiv_2303_17675.covDynamics_eq_data_S`,
  `Papers.arxiv_2303_17675.covStageCost_eq_data_S`,
  `Papers.arxiv_2303_17675.Problem2bFeasible.posDef`,
  `Papers.arxiv_2303_17675.problem2bFeasible_iff_exists_S`,
  `Papers.arxiv_2303_17675.counterexample_eq16_missing_transpose`: change of variables
  $S_k = G_k \Sigma_k$, positive definiteness along feasible covariance trajectories, exact
  $S$-variable equivalence, and counterexample to the missing transpose in eq. (16).
- `Papers.arxiv_2303_17675.directCovSdpCost`,
  `Papers.arxiv_2303_17675.DirectCovSdpSchurInq`,
  `Papers.arxiv_2303_17675.DirectCovSdpLmi`,
  `Papers.arxiv_2303_17675.directCovSdpLmi_iff_schur`,
  `Papers.arxiv_2303_17675.DirectCovSdpFeasible`,
  `Papers.arxiv_2303_17675.DirectCovSdpLmiFeasible`,
  `Papers.arxiv_2303_17675.directCovSdpFeasible_iff_lmi_of_posDef`,
  `Papers.arxiv_2303_17675.IsDirectCovSdpOptimal`,
  `Papers.arxiv_2303_17675.directCovSdpOptVal`: relaxed direct covariance steering SDP,
  Schur-complement LMI equivalence, and optimal value.
- `Papers.arxiv_2303_17675.convex_directCovSdpLmiFeasible`,
  `Papers.arxiv_2303_17675.convex_directCovSdpFeasible`,
  `Papers.arxiv_2303_17675.directCovSdpCost_add`,
  `Papers.arxiv_2303_17675.directCovSdpCost_smul`,
  `Papers.arxiv_2303_17675.convexOn_directCovSdpCost`: convexity of the feasible sets and
  linearity/convexity of the SDP objective.
- `Papers.arxiv_2303_17675.problem2bFeasible_to_directCovSdp`,
  `Papers.arxiv_2303_17675.directCovSdpOptVal_le_problem2bOptVal`,
  `Papers.arxiv_2303_17675.directCovSdpFeasible_to_problem2b_of_exact`,
  `Papers.arxiv_2303_17675.directCovSdp_posSemidef_sub`,
  `Papers.arxiv_2303_17675.directCovSdp_covTrajectory_le`,
  `Papers.arxiv_2303_17675.directCovSdp_doubleIntegrator_witness`: relaxation soundness,
  lower bound $J_{\Sigma,\mathrm{SDP}}^* \le J_\Sigma^*$, exact recovery when
  $Y_k = S_k \Sigma_k^{-1} S_k^\top$, closed-loop covariance dominance
  $\tilde{\Sigma}_k \preceq \Sigma_k$, terminal covariance inclusion
  $\tilde{\Sigma}_N \preceq \Sigma_f$, and double-integrator witness.

## Source correspondence

Formalized from `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`,
compiled Section IV  and Subsection IV-A ,
omitting the `\begin{comment}` block at lines 328–335):
- Section IV, Definition 1,
  Definition 2, Corollary 1, Lemma 1,
  Remark 3, and eq. (9)–(12): `hankelMatrix`, `hankelWindow`,
  `IsPersistentlyExciting`, `IsLtiTrajectoryData`, `corollary1_persistence_length_ge`,
  `lemma1_willems_fundamental_lemma`, `willems_fundamental_lemma_for_spec`,
  `counterexample_remark3_length_not_sufficient`, `hankelWindowNat_succ_eq_sys_mul`.
- Subsection IV-A, eq. (13)–(15): `GainParamEq`, `GainParamEq.ctrl_eq`,
  `GainParamEq.state_eq`, `GainParamEq.closedLoop_eq`, `covDynamics_eq_data_G`,
  `covStageCost_eq_data_G`, `problem2bFeasible_iff_exists_G`.
- Subsection IV-A, eq. (16)–(17): `covDynamics_eq_data_S`,
  `covStageCost_eq_data_S`, `Problem2bFeasible.posDef`, `problem2bFeasible_iff_exists_S`,
  `counterexample_eq16_missing_transpose`.
- Subsection IV-A, eq. (18a)–(19):
  `directCovSdpCost`, `DirectCovSdpSchurInq`, `DirectCovSdpLmi`, `directCovSdpLmi_iff_schur`,
  `DirectCovSdpFeasible`, `DirectCovSdpLmiFeasible`, `directCovSdpFeasible_iff_lmi_of_posDef`,
  `IsDirectCovSdpOptimal`, `directCovSdpOptVal`, `convex_directCovSdpLmiFeasible`,
  `convex_directCovSdpFeasible`, `directCovSdpCost_add`, `directCovSdpCost_smul`,
  `convexOn_directCovSdpCost`, `problem2bFeasible_to_directCovSdp`,
  `directCovSdpOptVal_le_problem2bOptVal`, `directCovSdpFeasible_to_problem2b_of_exact`,
  `directCovSdp_posSemidef_sub`, `directCovSdp_covTrajectory_le`.

## Formalization Notes

- In `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`, Section IV,
  Remark 3 , line 249), the remark claims that to ensure the input signal
  $u_k \in \mathbb{R}^m$ is persistently exciting of order $n + 1$, it is *sufficient* to check
  that $T \ge (m + 1) n + m$. In fact this bound is only *necessary* (Corollary 1 with
  $\ell = n + 1$), not sufficient: on the controllable double integrator with $n = 2$, $m = 1$,
  and $T = 5 = (m + 1) n + m$, the zero input signal $u = 0$ generates a valid LTI trajectory yet
  is not persistently exciting of order $n + 1$
  (see `Papers.arxiv_2303_17675.counterexample_remark3_length_not_sufficient`).
- In `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`, Section IV-A,
  eq. (16) , line 297), the covariance recursion in the
  $S_k = G_k \Sigma_k$ variables omits the transpose on the right $S_k$ factor, writing
  $\Sigma_{k+1} = X_{1,T} S_k \Sigma_k^{-1} S_k X_{1,T}^\top$ instead of
  $\Sigma_{k+1} = X_{1,T} S_k \Sigma_k^{-1} S_k^\top X_{1,T}^\top$. Because
  $S_k \in \mathbb{R}^{T \times n}$ is generally rectangular ($T \ne n$) and even for $T = n$ need
  not be symmetric, the expression without the transpose fails both dimensionally when $T \ne n$
  and numerically when $T = n = 2$ with non-symmetric $S_k$
  (see `Papers.arxiv_2303_17675.counterexample_eq16_missing_transpose`).
-/

@[expose] public section

namespace Papers.arxiv_2303_17675

open scoped Matrix

/-! ### Section 1: Trajectory Data, Hankel Windows, and Willems' Fundamental Lemma -/

section TrajectoryAndWillems

/-- Block Hankel matrix $Z_{i,\ell,j} \in R^{\sigma\ell \times j}$ of a signal
$z : \mathbb{Z} \to p \to R$, recalling `Dynamics.hankelMatrix`. -/
abbrev hankelMatrix := @Dynamics.hankelMatrix

/-- Single-block-row Hankel window $Z_{i,j} = Z_{i,1,j}$ of a signal $z : \mathbb{Z} \to p \to R$,
recalling `Dynamics.hankelWindow`. -/
abbrev hankelWindow := @Dynamics.hankelWindow

/-- Persistence of excitation of order $\ell$ for a length-$T$ signal $z$, recalling
`Dynamics.IsPersistentlyExciting`. -/
abbrev IsPersistentlyExciting := @Dynamics.IsPersistentlyExciting

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Predicate asserting that an input–state pair `(u, x)` satisfies the discrete-time LTI dynamics
$x_{k+1} = A x_k + B u_k$ on time steps $0 \le k < T$. -/
def IsLtiTrajectoryData (sys : LtiSystem n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    Prop :=
  ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k

/-- Definitional unfolding of `IsLtiTrajectoryData`. -/
lemma isLtiTrajectoryData_def (sys : LtiSystem n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    IsLtiTrajectoryData sys u x T = (∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k) :=
  rfl

/-- Characterization of `IsLtiTrajectoryData`. -/
@[grind =]
lemma isLtiTrajectoryData_iff (sys : LtiSystem n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    IsLtiTrajectoryData sys u x T ↔ ∀ k < T, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k :=
  Iff.rfl

/-- Experiment-length necessary lower bound implied by persistence of excitation of order $\ell$:
any $\ell$-persistently exciting signal of dimension $|p|$ and duration $T$ satisfies
$(|p| + 1)\ell - 1 \le T$. -/
theorem corollary1_persistence_length_ge {p : Type*} [Fintype p] {z : ℕ → p → ℝ} {T ℓ : ℕ}
    (h : Dynamics.IsPersistentlyExciting z T ℓ) :
    (Fintype.card p + 1) * ℓ - 1 ≤ T :=
  h.length_ge

/-- Willems' fundamental lemma: when `(sys.A, sys.B)` is controllable, `(u, x)` is an LTI
trajectory of length `T`, and `u` is persistently exciting of order `card n + 1`, the stacked
input–state Hankel window has full row rank `card n + card m`. -/
theorem lemma1_willems_fundamental_lemma [DecidableEq n] {sys : LtiSystem n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1)) :
    (Matrix.fromRows (Dynamics.hankelWindowNat u 0 T) (Dynamics.hankelWindowNat x 0 T)).rank =
      Fintype.card n + Fintype.card m :=
  Dynamics.willems_fundamental_lemma_rank hCtrl hx hPE

/-- Willems' fundamental lemma and persistence-of-excitation experiment-length bound for an LTI
system: when `(A, B)` is controllable, `(u, x)` is an LTI trajectory of length `T`, and `u` is
persistently exciting of order `card n + 1`, the stacked input–state Hankel window has full row rank
`card n + card m` and `T ≥ (card m + 1) * card n + card m`. -/
theorem willems_fundamental_lemma_for_spec [DecidableEq n] {sys : LtiSystem n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1)) :
    (Matrix.fromRows (Dynamics.hankelWindowNat u 0 T) (Dynamics.hankelWindowNat x 0 T)).rank =
        Fintype.card n + Fintype.card m ∧
      (Fintype.card m + 1) * Fintype.card n + Fintype.card m ≤ T :=
  ⟨Dynamics.willems_fundamental_lemma_rank hCtrl hx hPE, hPE.length_ge_of_succ⟩

private lemma doubleIntegrator_controllable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 then 1 else (if j = 0 then 0 else 1)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 0 else 1
    Matrix.IsControllable A B := by
  intro A B
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro y
  let v : Fin 1 → ℝ := fun _ => 1
  have h0 : (A ^ 0 * B) *ᵥ v ∈ Matrix.reachableSubmodule A B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 0 v
  have h1 : (A ^ 1 * B) *ᵥ v ∈ Matrix.reachableSubmodule A B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 1 v
  have hsub := Submodule.sub_mem (Matrix.reachableSubmodule A B) h1 h0
  have he0 : (A ^ 1 * B) *ᵥ v - (A ^ 0 * B) *ᵥ v = Pi.single 0 (1 : ℝ) := by
    ext i
    fin_cases i <;>
      simp [A, B, v, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
  have he1 : (A ^ 0 * B) *ᵥ v = Pi.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;>
      simp [A, B, v, Matrix.mulVec, dotProduct]
  rw [he0] at hsub
  rw [he1] at h0
  have hy : y = y 0 • Pi.single (0 : Fin 2) (1 : ℝ) + y 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ (y 0) hsub) (Submodule.smul_mem _ (y 1) h0)

/-- Counterexample showing that the experiment-length inequality $T \ge (m + 1) n + m$ is not
sufficient for persistence of excitation of order $n + 1$: on the controllable discrete-time
double integrator (`n = 2`, `m = 1`, `T = 5`), the length bound holds while the zero input signal
generates a valid LTI trajectory that is not persistently exciting. -/
theorem counterexample_remark3_length_not_sufficient :
    ∃ (sys : LtiSystem (Fin 2) (Fin 1)) (u : ℕ → Fin 1 → ℝ) (x : ℕ → Fin 2 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      IsLtiTrajectoryData sys u x 5 ∧
      (Fintype.card (Fin 1) + 1) * Fintype.card (Fin 2) + Fintype.card (Fin 1) ≤ 5 ∧
      ¬ Dynamics.IsPersistentlyExciting u 5 (Fintype.card (Fin 2) + 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    if i = 0 then 1 else (if j = 0 then 0 else 1)
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 0 else 1
  let sys : LtiSystem (Fin 2) (Fin 1) := ⟨A, B⟩
  let u : ℕ → Fin 1 → ℝ := 0
  let x : ℕ → Fin 2 → ℝ := Matrix.controlTrajectory A B 0 u
  refine ⟨sys, u, x, doubleIntegrator_controllable,
    fun k _ => Matrix.controlTrajectory_succ A B 0 u k, by decide,
    Dynamics.not_isPersistentlyExciting_zero_signal 5 (Fintype.card (Fin 2) + 1) (by decide)⟩

/-- Shifted state Hankel window identity $X_{1,T} = A X_{0,T} + B U_{0,T}$ along any LTI
trajectory data of length `T`. -/
theorem hankelWindowNat_succ_eq_sys_mul {sys : LtiSystem n m} {u : ℕ → m → ℝ}
    {x : ℕ → n → ℝ} {T : ℕ} (hx : IsLtiTrajectoryData sys u x T) :
    Dynamics.hankelWindowNat x 1 T =
      sys.A * Dynamics.hankelWindowNat x 0 T + sys.B * Dynamics.hankelWindowNat u 0 T :=
  Dynamics.hankelWindowNat_succ_eq sys.A sys.B u x T hx

end TrajectoryAndWillems

/-! ### Section 2: Data-Based Feedback Gain Parameterization ($G_k$ Variables) -/

section GainParameterization

/-- Data-driven feedback gain parameterization relation
$\begin{bmatrix} K_k \\ I_n \end{bmatrix} = \begin{bmatrix} U_{0,T} \\ X_{0,T} \end{bmatrix} G_k$
linking a feedback gain $K_k \in \mathbb{R}^{m \times n}$ to a decision matrix
$G_k \in \mathbb{R}^{T \times n}$. -/
def GainParamEq {n m : Type*} [DecidableEq n] (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Kk : Matrix m n ℝ) (Gk : Matrix (Fin T) n ℝ) : Prop :=
  Matrix.fromRows Kk (1 : Matrix n n ℝ) =
    Matrix.fromRows (Dynamics.hankelWindowNat u 0 T) (Dynamics.hankelWindowNat x 0 T) * Gk

/-- Definitional unfolding of `GainParamEq`. -/
lemma gainParamEq_def {n m : Type*} [DecidableEq n] (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Kk : Matrix m n ℝ) (Gk : Matrix (Fin T) n ℝ) :
    GainParamEq u x T Kk Gk =
      (Matrix.fromRows Kk (1 : Matrix n n ℝ) =
        Matrix.fromRows (Dynamics.hankelWindowNat u 0 T) (Dynamics.hankelWindowNat x 0 T) * Gk) :=
  rfl

/-- Characterization of `GainParamEq`. -/
@[grind =]
lemma gainParamEq_iff {n m : Type*} [DecidableEq n] (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Kk : Matrix m n ℝ) (Gk : Matrix (Fin T) n ℝ) :
    GainParamEq u x T Kk Gk ↔
      Matrix.fromRows Kk (1 : Matrix n n ℝ) =
        Matrix.fromRows (Dynamics.hankelWindowNat u 0 T) (Dynamics.hankelWindowNat x 0 T) * Gk :=
  Iff.rfl

/-- Top block equation $U_{0,T} G_k = K_k$ extracted from `GainParamEq`. -/
theorem GainParamEq.ctrl_eq {n m : Type*} [DecidableEq n]
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    {Kk : Matrix m n ℝ} {Gk : Matrix (Fin T) n ℝ} (h : GainParamEq u x T Kk Gk) :
    Dynamics.hankelWindowNat u 0 T * Gk = Kk := by
  rw [gainParamEq_iff, Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at h
  exact h.1.symm

/-- Bottom block equation $X_{0,T} G_k = I_n$ extracted from `GainParamEq`. -/
theorem GainParamEq.state_eq {n m : Type*} [DecidableEq n]
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    {Kk : Matrix m n ℝ} {Gk : Matrix (Fin T) n ℝ} (h : GainParamEq u x T Kk Gk) :
    Dynamics.hankelWindowNat x 0 T * Gk = 1 := by
  rw [gainParamEq_iff, Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at h
  exact h.2.symm

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Closed-loop transition matrix representation $A + B K_k = X_{1,T} G_k$ along LTI trajectory
data. -/
theorem GainParamEq.closedLoop_eq {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    {Kk : Matrix m n ℝ} {Gk : Matrix (Fin T) n ℝ}
    (h : GainParamEq u x T Kk Gk) (hx : IsLtiTrajectoryData sys u x T) :
    sys.A + sys.B * Kk = Dynamics.hankelWindowNat x 1 T * Gk := by
  rw [hankelWindowNat_succ_eq_sys_mul hx, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    h.state_eq, h.ctrl_eq, Matrix.mul_one]

/-- Existence of a data parameterization matrix $G_k$ for any feedback gain $K_k$ under
controllability and persistence of excitation. -/
theorem exists_gainParamEq {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (Kk : Matrix m n ℝ) :
    ∃ Gk : Matrix (Fin T) n ℝ, GainParamEq u x T Kk Gk :=
  Dynamics.exists_stateFeedback_factorization hCtrl hx hPE Kk

/-- Data-driven covariance step identity in $G_k$ variables:
$(A + B K_k) \Sigma_k (A + B K_k)^\top = X_{1,T} G_k \Sigma_k G_k^\top X_{1,T}^\top$. -/
theorem covDynamics_eq_data_G {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) (G : ℕ → Matrix (Fin T) n ℝ) (k : ℕ)
    (hG : GainParamEq u x T (K k) (G k)) :
    (sys.A + sys.B * K k) * Sigma k * (sys.A + sys.B * K k)ᵀ =
      Dynamics.hankelWindowNat x 1 T * G k * Sigma k * (G k)ᵀ *
        (Dynamics.hankelWindowNat x 1 T)ᵀ := by
  rw [hG.closedLoop_eq hx, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Data-driven stage covariance cost identity in $G_k$ variables:
$\mathrm{tr}(Q_k \Sigma_k) + \mathrm{tr}(R_k K_k \Sigma_k K_k^\top) =
\mathrm{tr}(Q_k \Sigma_k) + \mathrm{tr}(R_k U_{0,T} G_k \Sigma_k G_k^\top U_{0,T}^\top)$. -/
theorem covStageCost_eq_data_G {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) (G : ℕ → Matrix (Fin T) n ℝ) (k : ℕ)
    (hG : GainParamEq u x T (K k) (G k)) :
    (Q k * Sigma k).trace + (R k * K k * Sigma k * (K k)ᵀ).trace =
      (Q k * Sigma k).trace +
        (R k * Dynamics.hankelWindowNat u 0 T * G k * Sigma k * (G k)ᵀ *
          (Dynamics.hankelWindowNat u 0 T)ᵀ).trace := by
  rw [← hG.ctrl_eq, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Exact equivalence between covariance-steering feasibility `Problem2bFeasible` and existence of
data-parameterized gain matrices $\{G_k\}$ under controllability and persistence of excitation. -/
theorem problem2bFeasible_iff_exists_G {sys : LtiSystem n m} (spec : CovarianceSteeringSpec n m)
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    Problem2bFeasible sys spec Sigma K ↔
      ∃ G : ℕ → Matrix (Fin T) n ℝ,
        Sigma 0 = spec.initCov ∧
        Sigma spec.horizon = spec.termCov ∧
        ∀ k < spec.horizon,
          GainParamEq u x T (K k) (G k) ∧
          Sigma (k + 1) =
            Dynamics.hankelWindowNat x 1 T * G k * Sigma k * (G k)ᵀ *
              (Dynamics.hankelWindowNat x 1 T)ᵀ := by
  rw [problem2bFeasible_iff]
  constructor
  · rintro ⟨h0, hN, hstep⟩
    have hex : ∀ k, ∃ Gk : Matrix (Fin T) n ℝ, GainParamEq u x T (K k) Gk :=
      fun k => exists_gainParamEq hCtrl hx hPE (K k)
    choose G hG using hex
    refine ⟨G, h0, hN, fun k hk => ⟨hG k, ?_⟩⟩
    rw [hstep k hk, covDynamics_eq_data_G hx Sigma K G k (hG k)]
  · rintro ⟨G, h0, hN, hstep⟩
    refine ⟨h0, hN, fun k hk => ?_⟩
    rw [(hstep k hk).2, covDynamics_eq_data_G hx Sigma K G k (hstep k hk).1]

end GainParameterization

/-! ### Section 3: Change of Variables ($S_k = G_k \Sigma_k$) and Positive Definiteness -/

section ChangeOfVariables

private lemma posDef_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) : IsUnit Sigmak.det :=
  (Matrix.isUnit_iff_isUnit_det Sigmak).mp hSigma.isUnit

private lemma posDef_transpose_eq {n : Type*}
    {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) : Sigmakᵀ = Sigmak := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSigma.isHermitian.eq

private lemma posDef_mul_inv_cancel_right {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    B * A * A⁻¹ = B :=
  Matrix.mul_nonsing_inv_cancel_right A B (posDef_isUnit_det hA)

private lemma posDef_inv_mul_cancel_right {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    B * A⁻¹ * A = B :=
  Matrix.nonsing_inv_mul_cancel_right A B (posDef_isUnit_det hA)

private lemma mul_inv_mul_transpose_mul_of_posDef {n p : Type*} [Fintype n] [DecidableEq n]
    {T : ℕ} {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef)
    (Gk : Matrix (Fin T) n ℝ) (M : Matrix (Fin T) p ℝ) :
    Gk * (Sigmak * (Sigmak⁻¹ * ((Gk * Sigmak)ᵀ * M))) = Gk * (Sigmak * (Gkᵀ * M)) := by
  rw [Matrix.transpose_mul, posDef_transpose_eq hSigma, Matrix.mul_assoc Sigmak Gkᵀ M,
    Matrix.nonsing_inv_mul_cancel_left Sigmak (Gkᵀ * M) (posDef_isUnit_det hSigma)]

private lemma gainParamEq_of_S_mul_inv {n m : Type*} [Fintype n] [DecidableEq n]
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    {Kk : Matrix m n ℝ} {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef)
    {Sk : Matrix (Fin T) n ℝ}
    (hu : Dynamics.hankelWindowNat u 0 T * Sk = Kk * Sigmak)
    (hx0 : Dynamics.hankelWindowNat x 0 T * Sk = Sigmak) :
    GainParamEq u x T Kk (Sk * Sigmak⁻¹) := by
  rw [gainParamEq_iff, Matrix.fromRows_mul, Matrix.fromRows_ext_iff]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, hu, posDef_mul_inv_cancel_right Kk hSigma]
  · rw [← Matrix.mul_assoc, hx0, Matrix.mul_nonsing_inv Sigmak (posDef_isUnit_det hSigma)]

/-- Data-driven covariance step identity in $S_k = G_k \Sigma_k$ variables for positive definite
$\Sigma_k$:
$(A + B K_k) \Sigma_k (A + B K_k)^\top = X_{1,T} S_k \Sigma_k^{-1} S_k^\top X_{1,T}^\top$. -/
theorem covDynamics_eq_data_S {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {sys : LtiSystem n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T)
    {Kk : Matrix m n ℝ} {Gk : Matrix (Fin T) n ℝ} (hG : GainParamEq u x T Kk Gk)
    {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) :
    let Sk := Gk * Sigmak
    (sys.A + sys.B * Kk) * Sigmak * (sys.A + sys.B * Kk)ᵀ =
      Dynamics.hankelWindowNat x 1 T * Sk * Sigmak⁻¹ * Skᵀ *
        (Dynamics.hankelWindowNat x 1 T)ᵀ := by
  intro Sk
  have hEq := covDynamics_eq_data_G hx (fun _ => Sigmak) (fun _ => Kk) (fun _ => Gk) 0 hG
  rw [hEq]
  simp only [Matrix.mul_assoc, Sk]
  rw [mul_inv_mul_transpose_mul_of_posDef hSigma Gk]

/-- Data-driven control stage cost identity in $S_k = G_k \Sigma_k$ variables for positive
definite $\Sigma_k$:
$\mathrm{tr}(R_k K_k \Sigma_k K_k^\top) =
\mathrm{tr}(R_k U_{0,T} S_k \Sigma_k^{-1} S_k^\top U_{0,T}^\top)$. -/
theorem covStageCost_eq_data_S {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (Rk : Matrix m m ℝ)
    {Kk : Matrix m n ℝ} {Gk : Matrix (Fin T) n ℝ} (hG : GainParamEq u x T Kk Gk)
    {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) :
    let Sk := Gk * Sigmak
    (Rk * Kk * Sigmak * Kkᵀ).trace =
      (Rk * Dynamics.hankelWindowNat u 0 T * Sk * Sigmak⁻¹ * Skᵀ *
        (Dynamics.hankelWindowNat u 0 T)ᵀ).trace := by
  intro Sk
  rw [← hG.ctrl_eq, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc, Sk]
  rw [mul_inv_mul_transpose_mul_of_posDef hSigma Gk]

/-- Counterexample on `Fin 2` with `T = 2` demonstrating that omitting the transpose on the right
factor $S_k$ in the $S_k = G_k \Sigma_k$ covariance recursion fails even along a controllable LTI
system trajectory with $\Sigma_k \succ 0$ and a valid feedback gain parameterization when $S_k$ is
non-symmetric. -/
theorem counterexample_eq16_missing_transpose :
    ∃ (sys : LtiSystem (Fin 2) (Fin 2)) (u : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → ℝ)
      (Sigma : Matrix (Fin 2) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
      (G : Matrix (Fin 2) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      IsLtiTrajectoryData sys u x 2 ∧
      Sigma.PosDef ∧
      GainParamEq u x 2 K G ∧
      S = G * Sigma ∧
      Sᵀ ≠ S ∧
      Dynamics.hankelWindowNat x 1 2 * S * Sigma⁻¹ * S *
          (Dynamics.hankelWindowNat x 1 2)ᵀ ≠
        Dynamics.hankelWindowNat x 1 2 * S * Sigma⁻¹ * Sᵀ *
          (Dynamics.hankelWindowNat x 1 2)ᵀ := by
  let sys : LtiSystem (Fin 2) (Fin 2) := ⟨1, 1⟩
  let u : ℕ → Fin 2 → ℝ := fun k i =>
    if k = 0 then (if i = 0 then 0 else 1) else (if i = 0 then -1 else 0)
  let x : ℕ → Fin 2 → ℝ := fun k i =>
    if k = 0 then (if i = 0 then 1 else 0)
    else if k = 1 then 1
    else (if i = 0 then 0 else 1)
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
  let K : Matrix (Fin 2) (Fin 2) ℝ := Dynamics.hankelWindowNat u 0 2 * G
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := G * Sigma
  refine ⟨sys, u, x, Sigma, K, G, S, ?_, ?_, Matrix.PosDef.one, ?_, rfl, ?_, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro y
    have h0 : (sys.A ^ 0 * sys.B) *ᵥ y ∈ Matrix.reachableSubmodule sys.A sys.B :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule sys.A sys.B 0 y
    simpa [sys] using h0
  · intro k hk
    interval_cases k <;> ext i <;> fin_cases i <;> simp [sys, x, u]
  · rw [gainParamEq_iff, Matrix.fromRows_mul, Matrix.fromRows_ext_iff]
    refine ⟨rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, G, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hSymm
    have h01 := congr_fun (congr_fun hSymm 0) 1
    simp [S, G, Sigma] at h01
  · intro hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp [Sigma, inv_one, S, G, x, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Every feasible covariance trajectory `Sigma` for `Problem2bFeasible` is positive definite at all
steps $0 \le k \le N$, since $\Sigma_k \succeq 0$ has non-increasing rank bounded above by
$\mathrm{rank}(\Sigma_N) = \mathrm{rank}(\Sigma_f) = n$. -/
theorem Problem2bFeasible.posDef {n m : Type*} [Fintype n] [Fintype m]
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h : Problem2bFeasible sys spec Sigma K) {k : ℕ} (hk : k ≤ spec.horizon) :
    (Sigma k).PosDef := by
  classical
  have hpsd : (Sigma k).PosSemidef := h.posSemidef hk
  have hrank_step : ∀ j < spec.horizon, (Sigma (j + 1)).rank ≤ (Sigma j).rank := by
    intro j hj
    rw [h.2.2 j hj]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrank_add : ∀ d, k + d ≤ spec.horizon → (Sigma (k + d)).rank ≤ (Sigma k).rank := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hkd
      exact (hrank_step (k + d) (by omega)).trans (ih (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hrank_term : (Sigma spec.horizon).rank ≤ (Sigma k).rank :=
    hd ▸ hrank_add d (hd ▸ le_rfl)
  have hterm_card : (Sigma spec.horizon).rank = Fintype.card n := by
    rw [h.2.1, Matrix.rank_eq_card_iff_mulVec_injective]
    exact spec.termCov_posDef.mulVec_injective
  have hrank_eq : (Sigma k).rank = Fintype.card n :=
    le_antisymm (Sigma k).rank_le_card_height (hterm_card ▸ hrank_term)
  rw [hpsd.posDef_iff_isUnit, ← Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.rank_eq_card_iff_mulVec_injective]
  exact hrank_eq

/-- Exact equivalence between covariance-steering feasibility `Problem2bFeasible` and the
$S_k = G_k \Sigma_k$ parameterization with positive definite covariances $\Sigma_k \succ 0$. -/
theorem problem2bFeasible_iff_exists_S {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {sys : LtiSystem n m} (spec : CovarianceSteeringSpec n m)
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (Sigma : ℕ → Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) :
    Problem2bFeasible sys spec Sigma K ↔
      (∀ k ≤ spec.horizon, (Sigma k).PosDef) ∧
      ∃ S : ℕ → Matrix (Fin T) n ℝ,
        Sigma 0 = spec.initCov ∧
        Sigma spec.horizon = spec.termCov ∧
        ∀ k < spec.horizon,
          Dynamics.hankelWindowNat u 0 T * S k = K k * Sigma k ∧
          Dynamics.hankelWindowNat x 0 T * S k = Sigma k ∧
          Sigma (k + 1) =
            Dynamics.hankelWindowNat x 1 T * S k * (Sigma k)⁻¹ * (S k)ᵀ *
              (Dynamics.hankelWindowNat x 1 T)ᵀ := by
  constructor
  · intro h2b
    have hPos : ∀ k ≤ spec.horizon, (Sigma k).PosDef := fun k hk => h2b.posDef hk
    obtain ⟨G, h0, hN, hstep⟩ := (problem2bFeasible_iff_exists_G spec hCtrl hx hPE Sigma K).mp h2b
    refine ⟨hPos, fun k => G k * Sigma k, h0, hN, fun k hk => ?_⟩
    obtain ⟨hGk, hDyn⟩ := hstep k hk
    have hPosk := hPos k hk.le
    refine ⟨?_, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, hGk.ctrl_eq]
    · rw [← Matrix.mul_assoc, hGk.state_eq, Matrix.one_mul]
    · rw [hDyn]
      simp only [Matrix.mul_assoc]
      rw [mul_inv_mul_transpose_mul_of_posDef hPosk (G k)]
  · rintro ⟨hPos, S, h0, hN, hstep⟩
    rw [problem2bFeasible_iff]
    refine ⟨h0, hN, fun k hk => ?_⟩
    obtain ⟨hu, hx0, hDyn⟩ := hstep k hk
    have hPosk := hPos k hk.le
    have hGk : GainParamEq u x T (K k) (S k * (Sigma k)⁻¹) :=
      gainParamEq_of_S_mul_inv hPosk hu hx0
    have hEq := covDynamics_eq_data_S hx hGk hPosk
    dsimp only at hEq
    rw [posDef_inv_mul_cancel_right (S k) hPosk] at hEq
    exact hDyn.trans hEq.symm

end ChangeOfVariables

/-! ### Section 4: Relaxed Direct Data-Driven SDP and Schur Complement LMI -/

section DirectCovarianceSdp

/-- Objective function of the relaxed direct data-driven covariance-steering SDP:
$\bar{J}_\Sigma(\Sigma, Y) = \sum_{k=0}^{N-1} \left(\mathrm{tr}(Q_k \Sigma_k) +
\mathrm{tr}(R_k U_{0,T} Y_k U_{0,T}^\top)\right)$. -/
def directCovSdpCost {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  ∑ k ∈ Finset.range spec.horizon,
    ((spec.stateWeight k * Sigma k).trace +
      (spec.ctrlWeight k * Dynamics.hankelWindowNat u 0 T * Y k *
        (Dynamics.hankelWindowNat u 0 T)ᵀ).trace)

/-- Definitional unfolding of `directCovSdpCost`. -/
lemma directCovSdpCost_def {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    directCovSdpCost spec u T Sigma Y =
      ∑ k ∈ Finset.range spec.horizon,
        ((spec.stateWeight k * Sigma k).trace +
          (spec.ctrlWeight k * Dynamics.hankelWindowNat u 0 T * Y k *
            (Dynamics.hankelWindowNat u 0 T)ᵀ).trace) :=
  rfl

/-- Zero-horizon evaluation of `directCovSdpCost`. -/
@[simp, grind =]
lemma directCovSdpCost_zero_horizon {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (hN : spec.horizon = 0) (u : ℕ → m → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    directCovSdpCost spec u T Sigma Y = 0 := by
  simp [directCovSdpCost_def, hN]

/-- Schur-complement inequality constraint $\Sigma_k \succ 0$ and
$Y_k - S_k \Sigma_k^{-1} S_k^\top \succeq 0$ for the relaxed direct data-driven covariance-steering
SDP. -/
def DirectCovSdpSchurInq {n : Type*} [Fintype n] [DecidableEq n] {T : ℕ}
    (Sigma : Matrix n n ℝ) (S : Matrix (Fin T) n ℝ)
    (Y : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  Sigma.PosDef ∧ (Y - S * Sigma⁻¹ * Sᵀ).PosSemidef

/-- Definitional unfolding of `DirectCovSdpSchurInq`. -/
lemma directCovSdpSchurInq_def {n : Type*} [Fintype n] [DecidableEq n] {T : ℕ}
    (Sigma : Matrix n n ℝ) (S : Matrix (Fin T) n ℝ) (Y : Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpSchurInq Sigma S Y = (Sigma.PosDef ∧ (Y - S * Sigma⁻¹ * Sᵀ).PosSemidef) :=
  rfl

/-- Characterization of `DirectCovSdpSchurInq`. -/
@[grind =]
lemma directCovSdpSchurInq_iff {n : Type*} [Fintype n] [DecidableEq n] {T : ℕ}
    (Sigma : Matrix n n ℝ) (S : Matrix (Fin T) n ℝ) (Y : Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpSchurInq Sigma S Y ↔ Sigma.PosDef ∧ (Y - S * Sigma⁻¹ * Sᵀ).PosSemidef :=
  Iff.rfl

/-- Block linear matrix inequality (LMI) constraint
$\begin{bmatrix} \Sigma_k & S_k^\top \\ S_k & Y_k \end{bmatrix} \succeq 0$ for the relaxed
direct data-driven covariance-steering SDP. -/
def DirectCovSdpLmi {n : Type*} {T : ℕ}
    (Sigma : Matrix n n ℝ) (S : Matrix (Fin T) n ℝ)
    (Y : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  (Matrix.fromBlocks Sigma Sᵀ S Y).PosSemidef

/-- Definitional unfolding of `DirectCovSdpLmi`. -/
lemma directCovSdpLmi_def {n : Type*} {T : ℕ}
    (Sigma : Matrix n n ℝ) (S : Matrix (Fin T) n ℝ) (Y : Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpLmi Sigma S Y = (Matrix.fromBlocks Sigma Sᵀ S Y).PosSemidef :=
  rfl

/-- Characterization of `DirectCovSdpLmi`. -/
@[grind =]
lemma directCovSdpLmi_iff {n : Type*} {T : ℕ}
    (Sigma : Matrix n n ℝ) (S : Matrix (Fin T) n ℝ) (Y : Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpLmi Sigma S Y ↔ (Matrix.fromBlocks Sigma Sᵀ S Y).PosSemidef :=
  Iff.rfl

/-- Schur-complement equivalence between the block LMI and the nonlinear matrix inequality
$Y - S \Sigma^{-1} S^\top \succeq 0$ whenever $\Sigma \succ 0$. -/
theorem directCovSdpLmi_iff_schur {n : Type*} [Fintype n] [DecidableEq n] {T : ℕ}
    {Sigma : Matrix n n ℝ} (hSigma : Sigma.PosDef)
    (S : Matrix (Fin T) n ℝ) (Y : Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpLmi Sigma S Y ↔ (Y - S * Sigma⁻¹ * Sᵀ).PosSemidef := by
  let instInv := hSigma.isUnit.invertible
  have hBH : (Sᵀ : Matrix n (Fin T) ℝ)ᴴ = S := by
    ext i j
    simp
  have hBlk : Matrix.fromBlocks Sigma Sᵀ S Y = Matrix.fromBlocks Sigma Sᵀ (Sᵀ)ᴴ Y := by
    rw [hBH]
  rw [directCovSdpLmi_iff, hBlk, Matrix.PosDef.fromBlocks₁₁ Sᵀ Y hSigma, hBH]

/-- Equivalence between `DirectCovSdpSchurInq` and simultaneous positive definiteness
$\Sigma \succ 0$ and block LMI feasibility `DirectCovSdpLmi`. -/
theorem directCovSdpSchurInq_iff_posDef_and_lmi {n : Type*} [Fintype n] [DecidableEq n] {T : ℕ}
    (Sigma : Matrix n n ℝ) (S : Matrix (Fin T) n ℝ) (Y : Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpSchurInq Sigma S Y ↔ Sigma.PosDef ∧ DirectCovSdpLmi Sigma S Y := by
  rw [directCovSdpSchurInq_iff]
  exact and_congr_right fun hSigma => (directCovSdpLmi_iff_schur hSigma S Y).symm

/-- Feasibility predicate for the relaxed direct data-driven covariance-steering SDP using the
Schur-complement inequality `DirectCovSdpSchurInq`. -/
def DirectCovSdpFeasible {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) : Prop :=
  Sigma 0 = spec.initCov ∧
    Sigma spec.horizon = spec.termCov ∧
    ∀ k < spec.horizon,
      DirectCovSdpSchurInq (Sigma k) (S k) (Y k) ∧
      Dynamics.hankelWindowNat x 1 T * Y k * (Dynamics.hankelWindowNat x 1 T)ᵀ = Sigma (k + 1) ∧
      Sigma k = Dynamics.hankelWindowNat x 0 T * S k

/-- Definitional unfolding of `DirectCovSdpFeasible`. -/
lemma directCovSdpFeasible_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpFeasible spec x T Sigma S Y =
      (Sigma 0 = spec.initCov ∧
        Sigma spec.horizon = spec.termCov ∧
        ∀ k < spec.horizon,
          DirectCovSdpSchurInq (Sigma k) (S k) (Y k) ∧
          Dynamics.hankelWindowNat x 1 T * Y k * (Dynamics.hankelWindowNat x 1 T)ᵀ =
            Sigma (k + 1) ∧
          Sigma k = Dynamics.hankelWindowNat x 0 T * S k) :=
  rfl

/-- Characterization of `DirectCovSdpFeasible`. -/
@[grind =]
lemma directCovSdpFeasible_iff {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpFeasible spec x T Sigma S Y ↔
      Sigma 0 = spec.initCov ∧
        Sigma spec.horizon = spec.termCov ∧
        ∀ k < spec.horizon,
          DirectCovSdpSchurInq (Sigma k) (S k) (Y k) ∧
          Dynamics.hankelWindowNat x 1 T * Y k * (Dynamics.hankelWindowNat x 1 T)ᵀ =
            Sigma (k + 1) ∧
          Sigma k = Dynamics.hankelWindowNat x 0 T * S k :=
  Iff.rfl

/-- Feasibility predicate for the relaxed direct data-driven covariance-steering SDP using the
block linear matrix inequality `DirectCovSdpLmi`. -/
def DirectCovSdpLmiFeasible {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) : Prop :=
  Sigma 0 = spec.initCov ∧
    Sigma spec.horizon = spec.termCov ∧
    ∀ k < spec.horizon,
      DirectCovSdpLmi (Sigma k) (S k) (Y k) ∧
      Dynamics.hankelWindowNat x 1 T * Y k * (Dynamics.hankelWindowNat x 1 T)ᵀ = Sigma (k + 1) ∧
      Sigma k = Dynamics.hankelWindowNat x 0 T * S k

/-- Definitional unfolding of `DirectCovSdpLmiFeasible`. -/
lemma directCovSdpLmiFeasible_def {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpLmiFeasible spec x T Sigma S Y =
      (Sigma 0 = spec.initCov ∧
        Sigma spec.horizon = spec.termCov ∧
        ∀ k < spec.horizon,
          DirectCovSdpLmi (Sigma k) (S k) (Y k) ∧
          Dynamics.hankelWindowNat x 1 T * Y k * (Dynamics.hankelWindowNat x 1 T)ᵀ =
            Sigma (k + 1) ∧
          Sigma k = Dynamics.hankelWindowNat x 0 T * S k) :=
  rfl

/-- Characterization of `DirectCovSdpLmiFeasible`. -/
@[grind =]
lemma directCovSdpLmiFeasible_iff {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    DirectCovSdpLmiFeasible spec x T Sigma S Y ↔
      Sigma 0 = spec.initCov ∧
        Sigma spec.horizon = spec.termCov ∧
        ∀ k < spec.horizon,
          DirectCovSdpLmi (Sigma k) (S k) (Y k) ∧
          Dynamics.hankelWindowNat x 1 T * Y k * (Dynamics.hankelWindowNat x 1 T)ᵀ =
            Sigma (k + 1) ∧
          Sigma k = Dynamics.hankelWindowNat x 0 T * S k :=
  Iff.rfl

/-- Every feasible point of `DirectCovSdpFeasible` satisfies `DirectCovSdpLmiFeasible`. -/
theorem DirectCovSdpFeasible.to_lmi {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {spec : CovarianceSteeringSpec n m} {x : ℕ → n → ℝ} {T : ℕ}
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ}
    {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (h : DirectCovSdpFeasible spec x T Sigma S Y) :
    DirectCovSdpLmiFeasible spec x T Sigma S Y := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨hSchur, hDyn, hState⟩ := h.2.2 k hk
  exact ⟨(directCovSdpSchurInq_iff_posDef_and_lmi _ _ _).mp hSchur |>.2, hDyn, hState⟩

/-- Positive definiteness $\Sigma_k \succ 0$ at all steps $0 \le k \le N$ along any feasible
solution of `DirectCovSdpFeasible`. -/
theorem DirectCovSdpFeasible.posDef {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {spec : CovarianceSteeringSpec n m} {x : ℕ → n → ℝ} {T : ℕ}
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ}
    {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (h : DirectCovSdpFeasible spec x T Sigma S Y) {k : ℕ} (hk : k ≤ spec.horizon) :
    (Sigma k).PosDef := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [h.2.1]
    exact spec.termCov_posDef
  · exact (h.2.2 k hk_lt).1.1

/-- Equivalence between `DirectCovSdpFeasible` and `DirectCovSdpLmiFeasible` whenever
$\Sigma_k \succ 0$ holds for all $0 \le k < N$. -/
theorem directCovSdpFeasible_iff_lmi_of_posDef {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ)
    (hPos : ∀ k < spec.horizon, (Sigma k).PosDef) :
    DirectCovSdpFeasible spec x T Sigma S Y ↔
      DirectCovSdpLmiFeasible spec x T Sigma S Y := by
  refine ⟨DirectCovSdpFeasible.to_lmi, fun h => ⟨h.1, h.2.1, fun k hk => ?_⟩⟩
  obtain ⟨hLmi, hDyn, hState⟩ := h.2.2 k hk
  exact ⟨(directCovSdpSchurInq_iff_posDef_and_lmi _ _ _).mpr ⟨hPos k hk, hLmi⟩, hDyn, hState⟩

/-- Optimality predicate for the relaxed direct data-driven covariance-steering SDP. -/
def IsDirectCovSdpOptimal {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) : Prop :=
  DirectCovSdpFeasible spec x T Sigma S Y ∧
    ∀ Sigma' S' Y', DirectCovSdpFeasible spec x T Sigma' S' Y' →
      directCovSdpCost spec u T Sigma Y ≤ directCovSdpCost spec u T Sigma' Y'

/-- Definitional unfolding of `IsDirectCovSdpOptimal`. -/
lemma isDirectCovSdpOptimal_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    IsDirectCovSdpOptimal spec u x T Sigma S Y =
      (DirectCovSdpFeasible spec x T Sigma S Y ∧
        ∀ Sigma' S' Y', DirectCovSdpFeasible spec x T Sigma' S' Y' →
          directCovSdpCost spec u T Sigma Y ≤ directCovSdpCost spec u T Sigma' Y') :=
  rfl

/-- Characterization of `IsDirectCovSdpOptimal`. -/
@[grind =]
lemma isDirectCovSdpOptimal_iff {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ)
    (Sigma : ℕ → Matrix n n ℝ) (S : ℕ → Matrix (Fin T) n ℝ)
    (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    IsDirectCovSdpOptimal spec u x T Sigma S Y ↔
      DirectCovSdpFeasible spec x T Sigma S Y ∧
        ∀ Sigma' S' Y', DirectCovSdpFeasible spec x T Sigma' S' Y' →
          directCovSdpCost spec u T Sigma Y ≤ directCovSdpCost spec u T Sigma' Y' :=
  Iff.rfl

/-- Optimal value $\bar{J}_\Sigma^*$ of the relaxed direct data-driven covariance-steering SDP. -/
noncomputable def directCovSdpOptVal {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y ∧
    c = directCovSdpCost spec u T Sigma Y }

/-- Definitional unfolding of `directCovSdpOptVal`. -/
lemma directCovSdpOptVal_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    directCovSdpOptVal spec u x T =
      sInf { c : ℝ | ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y ∧
        c = directCovSdpCost spec u T Sigma Y } :=
  rfl

/-! ### Section 5: Convexity, Relaxation Bound, Exactness, and Covariance Inclusion -/

private lemma posSemidef_smul {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {a : ℝ} (ha : 0 ≤ a) : (a • M).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simpa using congrArg (a * ·) (hM.isHermitian.apply i j)
  · simpa only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_nonneg ha (by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x)

private lemma posDef_convex_combo {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • A + b • B).PosDef := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [zero_smul, zero_add, hb1, one_smul]
    exact hB
  · exact (hA.smul ha_pos).add_posSemidef (posSemidef_smul hB.posSemidef hb)

private lemma fromBlocks_add {p q r s R : Type*} [Add R]
    (A₁ A₂ : Matrix p r R) (B₁ B₂ : Matrix p s R)
    (C₁ C₂ : Matrix q r R) (D₁ D₂ : Matrix q s R) :
    Matrix.fromBlocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) =
      Matrix.fromBlocks A₁ B₁ C₁ D₁ + Matrix.fromBlocks A₂ B₂ C₂ D₂ := by
  ext (i | i) (j | j) <;> rfl

private lemma fromBlocks_smul {p q r s α R : Type*} [SMul α R] (a : α)
    (A : Matrix p r R) (B : Matrix p s R) (C : Matrix q r R) (D : Matrix q s R) :
    Matrix.fromBlocks (a • A) (a • B) (a • C) (a • D) =
      a • Matrix.fromBlocks A B C D := by
  ext (i | i) (j | j) <;> rfl

open scoped MatrixOrder in
private lemma trace_mul_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hsqrt : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hsymm : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    have h : (CFC.sqrt B).IsHermitian := by simpa using (CFC.sqrt_nonneg B).1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hpos : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same (CFC.sqrt B)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm] at h
  calc
    0 ≤ (CFC.sqrt B * A * CFC.sqrt B).trace :=
      Finset.sum_nonneg fun i _ => by simpa using hpos.diag_nonneg
    _ = (A * (CFC.sqrt B * CFC.sqrt B)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt B) (A * CFC.sqrt B),
        ← Matrix.mul_assoc]
    _ = (A * B).trace := by rw [hsqrt]

/-- Convexity of the LMI-formulated feasible set `DirectCovSdpLmiFeasible`. -/
theorem convex_directCovSdpLmiFeasible {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ) :
    Convex ℝ
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        DirectCovSdpLmiFeasible spec x T p.1 p.2.1 p.2.2 } := by
  rw [convex_iff_add_mem]
  rintro ⟨Sigma₁, S₁, Y₁⟩ h₁ ⟨Sigma₂, S₂, Y₂⟩ h₂ a b ha hb hab
  obtain ⟨h1_0, h1_N, h1_step⟩ := h₁
  obtain ⟨h2_0, h2_N, h2_step⟩ := h₂
  dsimp only at h1_0 h1_N h1_step h2_0 h2_N h2_step
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · change a • Sigma₁ 0 + b • Sigma₂ 0 = spec.initCov
    rw [h1_0, h2_0, ← add_smul, hab, one_smul]
  · change a • Sigma₁ spec.horizon + b • Sigma₂ spec.horizon = spec.termCov
    rw [h1_N, h2_N, ← add_smul, hab, one_smul]
  · obtain ⟨h1_lmi, h1_dyn, h1_st⟩ := h1_step k hk
    obtain ⟨h2_lmi, h2_dyn, h2_st⟩ := h2_step k hk
    refine ⟨?_, ?_, ?_⟩
    · change DirectCovSdpLmi (a • Sigma₁ k + b • Sigma₂ k) (a • S₁ k + b • S₂ k)
        (a • Y₁ k + b • Y₂ k)
      rw [directCovSdpLmi_iff, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        fromBlocks_add, fromBlocks_smul, fromBlocks_smul]
      exact (posSemidef_smul h1_lmi ha).add (posSemidef_smul h2_lmi hb)
    · change Dynamics.hankelWindowNat x 1 T * (a • Y₁ k + b • Y₂ k) *
          (Dynamics.hankelWindowNat x 1 T)ᵀ =
        a • Sigma₁ (k + 1) + b • Sigma₂ (k + 1)
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, h1_dyn, h2_dyn]
    · change a • Sigma₁ k + b • Sigma₂ k =
        Dynamics.hankelWindowNat x 0 T * (a • S₁ k + b • S₂ k)
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, h1_st, h2_st]

/-- Convexity of the Schur-complement feasible set `DirectCovSdpFeasible`. -/
theorem convex_directCovSdpFeasible {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (x : ℕ → n → ℝ) (T : ℕ) :
    Convex ℝ
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        DirectCovSdpFeasible spec x T p.1 p.2.1 p.2.2 } := by
  have hLmi := convex_directCovSdpLmiFeasible spec x T
  have hPos : Convex ℝ
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        ∀ k < spec.horizon, (p.1 k).PosDef } := by
    rw [convex_iff_add_mem]
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab k hk
    exact posDef_convex_combo (hp₁ k hk) (hp₂ k hk) ha hb hab
  have heq :
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        DirectCovSdpFeasible spec x T p.1 p.2.1 p.2.2 } =
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        DirectCovSdpLmiFeasible spec x T p.1 p.2.1 p.2.2 } ∩
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        ∀ k < spec.horizon, (p.1 k).PosDef } := by
    ext ⟨Sigma, S, Y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine ⟨fun h => ⟨h.to_lmi, fun k hk => h.posDef hk.le⟩, fun ⟨hl, hp⟩ =>
      (directCovSdpFeasible_iff_lmi_of_posDef spec x T Sigma S Y hp).mpr hl⟩
  rw [heq]
  exact hLmi.inter hPos

/-- Additivity of `directCovSdpCost` in $(\Sigma, Y)$. -/
theorem directCovSdpCost_add {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (T : ℕ)
    (Sigma₁ Sigma₂ : ℕ → Matrix n n ℝ) (Y₁ Y₂ : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    directCovSdpCost spec u T (Sigma₁ + Sigma₂) (Y₁ + Y₂) =
      directCovSdpCost spec u T Sigma₁ Y₁ + directCovSdpCost spec u T Sigma₂ Y₂ := by
  simp only [directCovSdpCost_def, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `directCovSdpCost` in $(\Sigma, Y)$. -/
theorem directCovSdpCost_smul {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (T : ℕ) (a : ℝ)
    (Sigma : ℕ → Matrix n n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ) :
    directCovSdpCost spec u T (a • Sigma) (a • Y) =
      a * directCovSdpCost spec u T Sigma Y := by
  simp only [directCovSdpCost_def, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Convexity of the SDP objective `directCovSdpCost` on the product space of $(\Sigma, Y)$
trajectories. -/
theorem convexOn_directCovSdpCost {n m : Type*} [Fintype n] [Fintype m]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (T : ℕ) :
    ConvexOn ℝ Set.univ
      (fun p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) =>
        directCovSdpCost spec u T p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ _ => ?_⟩
  change directCovSdpCost spec u T (a • p₁.1 + b • p₂.1) (a • p₁.2 + b • p₂.2) ≤
    a * directCovSdpCost spec u T p₁.1 p₁.2 + b * directCovSdpCost spec u T p₂.1 p₂.2
  rw [directCovSdpCost_add, directCovSdpCost_smul, directCovSdpCost_smul]

/-- Convexity of the SDP objective restricted to the feasible set `DirectCovSdpFeasible`. -/
theorem convexOn_directCovSdpCost_feasible {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) (T : ℕ) :
    ConvexOn ℝ
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix (Fin T) n ℝ) × (ℕ → Matrix (Fin T) (Fin T) ℝ) |
        DirectCovSdpFeasible spec x T p.1 p.2.1 p.2.2 }
      (fun p => directCovSdpCost spec u T p.1 p.2.2) := by
  refine ⟨convex_directCovSdpFeasible spec x T, fun p₁ _ p₂ _ a b _ _ _ => ?_⟩
  change directCovSdpCost spec u T (a • p₁.1 + b • p₂.1) (a • p₁.2.2 + b • p₂.2.2) ≤
    a * directCovSdpCost spec u T p₁.1 p₁.2.2 + b * directCovSdpCost spec u T p₂.1 p₂.2.2
  rw [directCovSdpCost_add, directCovSdpCost_smul, directCovSdpCost_smul]

/-- Nonnegativity of `directCovSdpCost` along any feasible SDP trajectory. -/
theorem directCovSdpCost_nonneg_of_feasible {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {spec : CovarianceSteeringSpec n m} {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ}
    {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (h : DirectCovSdpFeasible spec x T Sigma S Y) :
    0 ≤ directCovSdpCost spec u T Sigma Y := by
  refine Finset.sum_nonneg fun k hk => add_nonneg ?_ ?_
  · have hklt : k < spec.horizon := Finset.mem_range.mp hk
    exact trace_mul_nonneg (spec.stateWeight_posSemidef k) (h.posDef hklt.le).posSemidef
  · have hklt : k < spec.horizon := Finset.mem_range.mp hk
    obtain ⟨⟨hPosk, hSchur⟩, _, _⟩ := h.2.2 k hklt
    have hQuad : (S k * (Sigma k)⁻¹ * (S k)ᵀ).PosSemidef := by
      have hInv := hPosk.inv.posSemidef
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hInv.mul_mul_conjTranspose_same (S k)
    have hYk : (Y k).PosSemidef := by
      have hsum := hSchur.add hQuad
      rwa [sub_add_cancel] at hsum
    have hUYO : (Dynamics.hankelWindowNat u 0 T * Y k *
        (Dynamics.hankelWindowNat u 0 T)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hYk.mul_mul_conjTranspose_same (Dynamics.hankelWindowNat u 0 T)
    simpa only [Matrix.mul_assoc] using
      trace_mul_nonneg (spec.ctrlWeight_posSemidef k) hUYO

/-- Relaxation soundness: under controllability and persistence of excitation, every feasible pair
$(\Sigma, K)$ for `Problem2bFeasible` lifts to a feasible triple $(\Sigma, S, Y)$ for both
`DirectCovSdpFeasible` and `DirectCovSdpLmiFeasible` achieving the exact same objective value. -/
theorem problem2bFeasible_to_directCovSdp {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h2b : Problem2bFeasible sys spec Sigma K) :
    ∃ (S : ℕ → Matrix (Fin T) n ℝ) (Y : ℕ → Matrix (Fin T) (Fin T) ℝ),
      DirectCovSdpFeasible spec x T Sigma S Y ∧
      DirectCovSdpLmiFeasible spec x T Sigma S Y ∧
      directCovSdpCost spec u T Sigma Y = covCost spec Sigma K := by
  obtain ⟨G, h0, hN, hstep⟩ := (problem2bFeasible_iff_exists_G spec hCtrl hx hPE Sigma K).mp h2b
  let S : ℕ → Matrix (Fin T) n ℝ := fun k => G k * Sigma k
  let Y : ℕ → Matrix (Fin T) (Fin T) ℝ := fun k => S k * (Sigma k)⁻¹ * (S k)ᵀ
  have hFeas : DirectCovSdpFeasible spec x T Sigma S Y := by
    refine ⟨h0, hN, fun k hk => ?_⟩
    obtain ⟨hGk, hDyn⟩ := hstep k hk
    have hPosk := h2b.posDef hk.le
    refine ⟨⟨hPosk, ?_⟩, ?_, ?_⟩
    · dsimp only [Y]
      rw [sub_self]
      exact Matrix.PosSemidef.zero
    · dsimp only [Y, S]
      rw [hDyn]
      simp only [Matrix.mul_assoc]
      rw [mul_inv_mul_transpose_mul_of_posDef hPosk (G k)]
    · dsimp only [S]
      rw [← Matrix.mul_assoc, hGk.state_eq, Matrix.one_mul]
  refine ⟨S, Y, hFeas, hFeas.to_lmi, ?_⟩
  rw [directCovSdpCost_def, covCost_def]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt : k < spec.horizon := Finset.mem_range.mp hk
  have hPosk := h2b.posDef hklt.le
  have hStage := covStageCost_eq_data_S (spec.ctrlWeight k) (hstep k hklt).1 hPosk
  rw [hStage]
  simp only [Matrix.mul_assoc, Y, S]

/-- Lower bound $\bar{J}_\Sigma^* \le J_\Sigma^*$: the optimal value of the relaxed direct
data-driven SDP bounds the optimal covariance-steering cost from below whenever `Problem2bFeasible`
is nonempty. -/
theorem directCovSdpOptVal_le_problem2bOptVal {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {sys : LtiSystem n m} (spec : CovarianceSteeringSpec n m)
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : IsLtiTrajectoryData sys u x T)
    (hPE : Dynamics.IsPersistentlyExciting u T (Fintype.card n + 1))
    (hne : ∃ Sigma K, Problem2bFeasible sys spec Sigma K) :
    directCovSdpOptVal spec u x T ≤ problem2bOptVal sys spec := by
  have hB_sdp : BddBelow { c : ℝ | ∃ Sigma S Y, DirectCovSdpFeasible spec x T Sigma S Y ∧
      c = directCovSdpCost spec u T Sigma Y } :=
    ⟨0, by rintro c ⟨Sigma, S, Y, h, rfl⟩; exact directCovSdpCost_nonneg_of_feasible h⟩
  obtain ⟨Sigma₀, K₀, h₀⟩ := hne
  have hne_2b : { c : ℝ | ∃ Sigma K, Problem2bFeasible sys spec Sigma K ∧
      c = covCost spec Sigma K }.Nonempty :=
    ⟨covCost spec Sigma₀ K₀, Sigma₀, K₀, h₀, rfl⟩
  rw [directCovSdpOptVal_def, problem2bOptVal_def]
  refine le_csInf hne_2b fun c ⟨Sigma, K, h2b, hc⟩ => ?_
  obtain ⟨S, Y, hSdp, _, hcost⟩ := problem2bFeasible_to_directCovSdp hCtrl hx hPE h2b
  exact csInf_le hB_sdp ⟨Sigma, S, Y, hSdp, hc.trans hcost.symm⟩

/-- Exactness when the SDP relaxation is tight: if $(\Sigma, S, Y)$ is feasible for
`DirectCovSdpFeasible` and satisfies $Y_k = S_k \Sigma_k^{-1} S_k^\top$ for all $k < N$, then the
recovered feedback gains $K_k = U_{0,T} S_k \Sigma_k^{-1}$ satisfy `Problem2bFeasible` with the
exact same cost. -/
theorem directCovSdpFeasible_to_problem2b_of_exact {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T)
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ}
    {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : DirectCovSdpFeasible spec x T Sigma S Y)
    (hExact : ∀ k < spec.horizon, Y k = S k * (Sigma k)⁻¹ * (S k)ᵀ) :
    let K : ℕ → Matrix m n ℝ := fun k => Dynamics.hankelWindowNat u 0 T * S k * (Sigma k)⁻¹
    Problem2bFeasible sys spec Sigma K ∧
      covCost spec Sigma K = directCovSdpCost spec u T Sigma Y := by
  intro K
  have hGain : ∀ k < spec.horizon, GainParamEq u x T (K k) (S k * (Sigma k)⁻¹) := by
    intro k hk
    obtain ⟨⟨hPosk, _⟩, _, hState⟩ := hFeas.2.2 k hk
    exact gainParamEq_of_S_mul_inv hPosk
      (posDef_inv_mul_cancel_right (Dynamics.hankelWindowNat u 0 T * S k) hPosk).symm hState.symm
  have h2b : Problem2bFeasible sys spec Sigma K := by
    rw [problem2bFeasible_iff]
    refine ⟨hFeas.1, hFeas.2.1, fun k hk => ?_⟩
    obtain ⟨⟨hPosk, _⟩, hDyn, _⟩ := hFeas.2.2 k hk
    have hEq := covDynamics_eq_data_S hx (hGain k hk) hPosk
    dsimp only at hEq
    rw [posDef_inv_mul_cancel_right (S k) hPosk] at hEq
    rw [← hDyn, hExact k hk, hEq]
    simp only [Matrix.mul_assoc]
  refine ⟨h2b, ?_⟩
  rw [covCost_def, directCovSdpCost_def]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt : k < spec.horizon := Finset.mem_range.mp hk
  have hPosk := hFeas.posDef hklt.le
  have hStage := covStageCost_eq_data_S (spec.ctrlWeight k) (hGain k hklt) hPosk
  dsimp only at hStage
  rw [posDef_inv_mul_cancel_right (S k) hPosk] at hStage
  rw [hStage, hExact k hklt]
  simp only [Matrix.mul_assoc]

/-- Stepwise positive-semidefinite covariance dominance along any feasible SDP solution: for
$K_k = U_{0,T} S_k \Sigma_k^{-1}$, the true closed-loop covariance trajectory $\tilde{\Sigma}_k$
satisfies $\Sigma_k - \tilde{\Sigma}_k \succeq 0$ for every $0 \le k \le N$. -/
theorem directCovSdp_posSemidef_sub {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T)
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ}
    {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : DirectCovSdpFeasible spec x T Sigma S Y) :
    let K : ℕ → Matrix m n ℝ := fun k => Dynamics.hankelWindowNat u 0 T * S k * (Sigma k)⁻¹
    ∀ k ≤ spec.horizon, (Sigma k - covTrajectory sys spec.initCov K k).PosSemidef := by
  intro K k hk
  induction k with
  | zero =>
    rw [covTrajectory_zero, hFeas.1, sub_self]
    exact Matrix.PosSemidef.zero
  | succ k ih =>
    have hklt : k < spec.horizon := Nat.lt_of_succ_le hk
    have ihk : (Sigma k - covTrajectory sys spec.initCov K k).PosSemidef := ih hklt.le
    obtain ⟨⟨hPosk, hSchur⟩, hDyn, hState⟩ := hFeas.2.2 k hklt
    have hInvSymm : ((Sigma k)⁻¹)ᵀ = (Sigma k)⁻¹ := posDef_transpose_eq hPosk.inv
    let Gk : Matrix (Fin T) n ℝ := S k * (Sigma k)⁻¹
    have hGk : GainParamEq u x T (K k) Gk :=
      gainParamEq_of_S_mul_inv hPosk
        (posDef_inv_mul_cancel_right (Dynamics.hankelWindowNat u 0 T * S k) hPosk).symm
        hState.symm
    have hCL : sys.A + sys.B * K k = Dynamics.hankelWindowNat x 1 T * Gk :=
      hGk.closedLoop_eq hx
    have hGSG : Gk * Sigma k * Gkᵀ = S k * (Sigma k)⁻¹ * (S k)ᵀ := by
      dsimp only [Gk]
      rw [posDef_inv_mul_cancel_right (S k) hPosk, Matrix.transpose_mul, hInvSymm, Matrix.mul_assoc]
    have hEq1 : (Y k - S k * (Sigma k)⁻¹ * (S k)ᵀ) +
        Gk * (Sigma k - covTrajectory sys spec.initCov K k) * Gkᴴ =
        Y k - Gk * covTrajectory sys spec.initCov K k * Gkᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← hGSG, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hMid : (Y k - Gk * covTrajectory sys spec.initCov K k * Gkᵀ).PosSemidef :=
      hEq1 ▸ hSchur.add (ihk.mul_mul_conjTranspose_same Gk)
    have hEq2 : Dynamics.hankelWindowNat x 1 T *
        (Y k - Gk * covTrajectory sys spec.initCov K k * Gkᵀ) *
        (Dynamics.hankelWindowNat x 1 T)ᴴ =
        Sigma (k + 1) - covTrajectory sys spec.initCov K (k + 1) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        hDyn, covTrajectory_succ, hCL, Matrix.transpose_mul (Dynamics.hankelWindowNat x 1 T) Gk]
      simp only [Matrix.mul_assoc]
    exact hEq2 ▸ hMid.mul_mul_conjTranspose_same (Dynamics.hankelWindowNat x 1 T)

/-- Terminal covariance inclusion $\Sigma_f - \tilde{\Sigma}_N \succeq 0$ (i.e.
$\tilde{\Sigma}_N \preceq \Sigma_f$) along any feasible solution of `DirectCovSdpFeasible`. -/
theorem directCovSdp_covTrajectory_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {sys : LtiSystem n m} {spec : CovarianceSteeringSpec n m}
    {u : ℕ → m → ℝ} {x : ℕ → n → ℝ} {T : ℕ}
    (hx : IsLtiTrajectoryData sys u x T)
    {Sigma : ℕ → Matrix n n ℝ} {S : ℕ → Matrix (Fin T) n ℝ}
    {Y : ℕ → Matrix (Fin T) (Fin T) ℝ}
    (hFeas : DirectCovSdpFeasible spec x T Sigma S Y) :
    let K : ℕ → Matrix m n ℝ := fun k => Dynamics.hankelWindowNat u 0 T * S k * (Sigma k)⁻¹
    (spec.termCov - covTrajectory sys spec.initCov K spec.horizon).PosSemidef := by
  intro K
  have hN := directCovSdp_posSemidef_sub hx hFeas spec.horizon le_rfl
  rwa [hFeas.2.1] at hN

end DirectCovarianceSdp

/-! ### Section 6: Non-Vacuity Double-Integrator Benchmark Witness -/

section BenchmarkWitness

private lemma doubleIntegrator_pe :
    let u : ℕ → Fin 1 → ℝ := fun k _ => if k = 2 then 1 else 0
    Dynamics.IsPersistentlyExciting u 5 (Fintype.card (Fin 2) + 1) := by
  intro u
  rw [Dynamics.isPersistentlyExciting_iff]
  refine ⟨by simp, ?_⟩
  have hinj : Function.Injective (Dynamics.hankelMatrixNat u 0 3 3).mulVec := by
    intro v₁ v₂ hv
    have hdiff : (Dynamics.hankelMatrixNat u 0 3 3) *ᵥ (v₁ - v₂) = 0 := by
      simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr hv
    have hv2 : (v₁ - v₂) 2 = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congr_fun hdiff ((0 : Fin 3), (0 : Fin 1))
    have hv1 : (v₁ - v₂) 1 = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congr_fun hdiff ((1 : Fin 3), (0 : Fin 1))
    have hv0 : (v₁ - v₂) 0 = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congr_fun hdiff ((2 : Fin 3), (0 : Fin 1))
    ext i
    fin_cases i
    · exact sub_eq_zero.mp hv0
    · exact sub_eq_zero.mp hv1
    · exact sub_eq_zero.mp hv2
  change (Dynamics.hankelMatrixNat u 0 3 3).rank = 3
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj

/-- Non-vacuity benchmark witness on the discrete-time double integrator: `IsLtiTrajectoryData`,
`Matrix.IsControllable`, `Dynamics.IsPersistentlyExciting`, `Problem2bFeasible`,
`DirectCovSdpFeasible`, `DirectCovSdpLmiFeasible`, and `directCovSdp_covTrajectory_le` are jointly
inhabited on a non-degenerate system with distinct initial and terminal covariances. -/
theorem directCovSdp_doubleIntegrator_witness :
    ∃ (sys : LtiSystem (Fin 2) (Fin 1)) (spec : CovarianceSteeringSpec (Fin 2) (Fin 1))
      (u : ℕ → Fin 1 → ℝ) (x : ℕ → Fin 2 → ℝ)
      (Sigma : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (K : ℕ → Matrix (Fin 1) (Fin 2) ℝ)
      (S : ℕ → Matrix (Fin 5) (Fin 2) ℝ) (Y : ℕ → Matrix (Fin 5) (Fin 5) ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      IsLtiTrajectoryData sys u x 5 ∧
      Dynamics.IsPersistentlyExciting u 5 (Fintype.card (Fin 2) + 1) ∧
      Problem2bFeasible sys spec Sigma K ∧
      DirectCovSdpFeasible spec x 5 Sigma S Y ∧
      DirectCovSdpLmiFeasible spec x 5 Sigma S Y ∧
      directCovSdpCost spec u 5 Sigma Y = covCost spec Sigma K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    if i = 0 then 1 else (if j = 0 then 0 else 1)
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 0 else 1
  let sys : LtiSystem (Fin 2) (Fin 1) := ⟨A, B⟩
  let u : ℕ → Fin 1 → ℝ := fun k _ => if k = 2 then 1 else 0
  let x : ℕ → Fin 2 → ℝ := Matrix.controlTrajectory A B 0 u
  have hCtrl : Matrix.IsControllable sys.A sys.B := doubleIntegrator_controllable
  have hPE : Dynamics.IsPersistentlyExciting u 5 (Fintype.card (Fin 2) + 1) :=
    doubleIntegrator_pe
  have hx : IsLtiTrajectoryData sys u x 5 := fun k _ => Matrix.controlTrajectory_succ A B 0 u k
  have hUnitA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = 1 := by simp [A, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one
  let Sigmaf : Matrix (Fin 2) (Fin 2) ℝ := A * 1 * Aᵀ
  have hSigmaf : Sigmaf.PosDef := by
    simpa only [Sigmaf, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hUnitA).mpr Matrix.PosDef.one
  let spec : CovarianceSteeringSpec (Fin 2) (Fin 1) :=
    { horizon := 1, initMean := 0, initCov := 1, initCov_posDef := Matrix.PosDef.one,
      termMean := 0, termCov := Sigmaf, termCov_posDef := hSigmaf,
      stateWeight := fun _ => 1, stateWeight_posSemidef := fun _ => Matrix.PosSemidef.one,
      ctrlWeight := fun _ => 1, ctrlWeight_posDef := fun _ => Matrix.PosDef.one }
  let K : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ => 0
  let Sigma : ℕ → Matrix (Fin 2) (Fin 2) ℝ := covTrajectory sys spec.initCov K
  have hTerm : Sigma spec.horizon = spec.termCov := by
    change (sys.A + sys.B * 0) * 1 * (sys.A + sys.B * 0)ᵀ = Sigmaf
    simp [sys, Sigmaf]
  have h2b : Problem2bFeasible sys spec Sigma K :=
    (problem2bFeasible_covTrajectory_iff sys spec K).mpr hTerm
  obtain ⟨S, Y, hSdp, hLmi, hCost⟩ := problem2bFeasible_to_directCovSdp hCtrl hx hPE h2b
  exact ⟨sys, spec, u, x, Sigma, K, S, Y, hCtrl, hx, hPE, h2b, hSdp, hLmi, hCost⟩

end BenchmarkWitness

end Papers.arxiv_2303_17675
