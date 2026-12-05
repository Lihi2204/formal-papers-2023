module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Cipriani, Alessandro Scagliotti,
   Tobias Wöhrer, "A minimax optimal control approach for robust neural ODEs", arXiv:2310.17584,
   https://arxiv.org/abs/2310.17584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17584.Model

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Discrete Shooting Method, Perturbation Weight Schemes, and Non-Vacuity Witness

Formalization of Section 4 of Cipriani, Scagliotti, and Wöhrer,
"A minimax optimal control approach for robust neural ODEs" (`arXiv:2310.17584`), together with
a concrete intended-domain non-vacuity witness for the minimax Pontryagin Maximum Principle:

1. **Discrete Shooting Method (`Algorithm 1`)**: uniform time grid
   `shootingTimeGrid`, forward Euler rollout `forwardEulerStep` / `forwardEulerTraj`, terminal
   covector `terminalAdjointWeights`, backward adjoint Euler rollout `backwardAdjointEulerStep` /
   `backwardAdjointTraj`, Sakawa–Shindo augmented Hamiltonian objective `augmentedShootingObj`
   and proximal shooting objective `proximalShootingObj` with existence of maximizers on compact
   control sets (`exists_isMaxOn_augmentedShootingObj`, `exists_isMaxOn_proximalShootingObj`),
   fixed-point Hamiltonian maximization (`isMaxOn_ensembleHamiltonian_of_proximal_fixedPoint`),
   and shooting sweep iteration (`shootingSweep`, `shootingIter`).
2. **Classification Neural ODE & Quadratic Loss (`Section 4.1`)**: componentwise `tanh` residual
   neural ODE dynamics `residualNeuralODEField` satisfying `IsRegularDynamics`, and quadratic
   separation loss `quadraticClassLoss` satisfying `IsAdmissibleTerminalCost`.
3. **Perturbation Weight Schemes (`Section 4.2`, `\eqref{eq:weights}`)**: simplex properties of
   `uniformWeights`, `gibbsWeights`, and `worstCaseWeights`, the two-sided LogSumExp
   approximation bound (`sup'_le_logSumExpTerminal`, `logSumExpTerminal_le_sup'_add`),
   exponential concentration of Gibbs weights on active maximizers as `c → +∞`
   (`tendsto_gibbsWeights_nonMax_zero`, `tendsto_sum_gibbsWeights_active_one`), and complementary
   slackness for `worstCaseWeights` (`worstCaseWeights_pos_imp_eq_sup'`).
4. **Intended-Domain Non-Vacuity Witness**: concrete non-degenerate neural ODE ensemble
   (`M = 2, N = 2, d = 2, m = 2, T = 1`) with distinct initial states, non-zero distinct
   perturbations, `tanh` dynamics, quadratic terminal loss, compact control ball `closedBall 0 1`,
   and constant zero control satisfying `IsAdmissibleProcess` and `IsMinimaxPMPExtremal`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_17584

/-! ### 1. Discrete Shooting Method (`Algorithm 1`) -/

section ShootingMethod

/-- Uniform time grid `t_n = n * (T / K)` for `n ∈ Fin (K + 1)` on `[0, T]`. -/
noncomputable def shootingTimeGrid (T : ℝ) (K : ℕ) (n : Fin (K + 1)) : ℝ :=
  (n : ℝ) * (T / (K : ℝ))

/-- Definitional unfolding of `shootingTimeGrid`. -/
theorem shootingTimeGrid_def (T : ℝ) (K : ℕ) (n : Fin (K + 1)) :
    shootingTimeGrid T K n = (n : ℝ) * (T / (K : ℝ)) := rfl

/-- Evaluation of `shootingTimeGrid`. -/
@[simp, grind =]
theorem shootingTimeGrid_apply (T : ℝ) (K : ℕ) (n : Fin (K + 1)) :
    shootingTimeGrid T K n = (n : ℝ) * (T / (K : ℝ)) := rfl

/-- Initial time node `t_0 = 0`. -/
theorem shootingTimeGrid_zero (T : ℝ) (K : ℕ) :
    shootingTimeGrid T K 0 = 0 := by
  simp [shootingTimeGrid]

/-- Terminal time node `t_K = T` when `0 < K`. -/
theorem shootingTimeGrid_last (T : ℝ) {K : ℕ} (hK : 0 < K) :
    shootingTimeGrid T K (Fin.last K) = T := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [shootingTimeGrid, div_eq_mul_inv, mul_left_comm, hK_ne]

/-- Every time node `t_n` lies in `[0, T]` when `0 ≤ T` and `0 < K`. -/
theorem shootingTimeGrid_mem_Icc {T : ℝ} (hT : 0 ≤ T) {K : ℕ} (hK : 0 < K) (n : Fin (K + 1)) :
    shootingTimeGrid T K n ∈ Set.Icc 0 T := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdt_nn : 0 ≤ T / (K : ℝ) := div_nonneg hT hK_pos.le
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hdt_nn, ?_⟩
  have hn_le : (n : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.isLt)
  calc (n : ℝ) * (T / (K : ℝ))
      ≤ (K : ℝ) * (T / (K : ℝ)) := mul_le_mul_of_nonneg_right hn_le hdt_nn
    _ = T := mul_div_cancel₀ T hK_pos.ne'

/-- Constant step size `t_{n+1} - t_n = T / K` along the shooting grid. -/
theorem shootingTimeGrid_succ_sub (T : ℝ) (K : ℕ) (n : Fin K) :
    shootingTimeGrid T K n.succ - shootingTimeGrid T K n.castSucc = T / (K : ℝ) := by
  simp only [shootingTimeGrid_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Single forward Euler step `X_{n+1} = X_n + Δt • ℱ(X_n, ω)` on `EnsembleState M N d`. -/
def forwardEulerStep {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (Δt : ℝ)
    (X : EnsembleState M N d) (ω : ControlVec m) : EnsembleState M N d :=
  X + Δt • ensembleField F X ω

/-- Definitional unfolding of `forwardEulerStep`. -/
theorem forwardEulerStep_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (Δt : ℝ)
    (X : EnsembleState M N d) (ω : ControlVec m) :
    forwardEulerStep F Δt X ω = X + Δt • ensembleField F X ω := rfl

/-- Coordinate evaluation of `forwardEulerStep`. -/
@[simp, grind =]
theorem forwardEulerStep_apply {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (Δt : ℝ)
    (X : EnsembleState M N d) (ω : ControlVec m) (i : Fin M) (j : Fin N) :
    forwardEulerStep F Δt X ω i j = X i j + Δt • F (X i j) ω := rfl

/-- Forward Euler discrete trajectory rollout `(X_0, ..., X_K)` with step `Δt = T / K`. -/
noncomputable def forwardEulerTraj {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (K : ℕ)
    (u : Fin (K + 1) → ControlVec m) (X₀ : EnsembleState M N d) :
    Fin (K + 1) → EnsembleState M N d :=
  fun n ↦ Nat.rec (motive := fun k ↦ k < K + 1 → EnsembleState M N d)
    (fun _ ↦ X₀)
    (fun k ih hk ↦ forwardEulerStep F (T / (K : ℝ)) (ih (Nat.lt_of_succ_lt hk))
      (u ⟨k, Nat.lt_of_succ_lt hk⟩))
    n.val n.isLt

/-- Definitional unfolding of `forwardEulerTraj`. -/
theorem forwardEulerTraj_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (K : ℕ)
    (u : Fin (K + 1) → ControlVec m) (X₀ : EnsembleState M N d) (n : Fin (K + 1)) :
    forwardEulerTraj F T K u X₀ n =
      Nat.rec (motive := fun k ↦ k < K + 1 → EnsembleState M N d)
        (fun _ ↦ X₀)
        (fun k ih hk ↦ forwardEulerStep F (T / (K : ℝ)) (ih (Nat.lt_of_succ_lt hk))
          (u ⟨k, Nat.lt_of_succ_lt hk⟩))
        n.val n.isLt := rfl

/-- Initial value `X_0` of `forwardEulerTraj`. -/
@[simp]
theorem forwardEulerTraj_zero {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (K : ℕ)
    (u : Fin (K + 1) → ControlVec m) (X₀ : EnsembleState M N d) :
    forwardEulerTraj F T K u X₀ 0 = X₀ := rfl

/-- Step recurrence `X_{n+1} = forwardEulerStep F (T / K) X_n u_n` of `forwardEulerTraj`. -/
@[simp]
theorem forwardEulerTraj_succ {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (K : ℕ)
    (u : Fin (K + 1) → ControlVec m) (X₀ : EnsembleState M N d) (n : Fin K) :
    forwardEulerTraj F T K u X₀ n.succ =
      forwardEulerStep F (T / (K : ℝ)) (forwardEulerTraj F T K u X₀ n.castSucc) (u n.castSucc) :=
  rfl

/-- Terminal adjoint covector `P_K i j = -((M : ℝ)⁻¹ * γ i j) • ∇g_i(X_K i j)`. -/
noncomputable def terminalAdjointWeights {M N d : ℕ}
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X_T : EnsembleState M N d) : EnsembleState M N d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
    -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_T i j)

/-- Definitional unfolding of `terminalAdjointWeights`. -/
theorem terminalAdjointWeights_def {M N d : ℕ}
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X_T : EnsembleState M N d) :
    terminalAdjointWeights γ g X_T =
      WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
        -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_T i j) := rfl

/-- Coordinate evaluation of `terminalAdjointWeights`. -/
@[simp, grind =]
theorem terminalAdjointWeights_apply {M N d : ℕ}
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X_T : EnsembleState M N d) (i : Fin M) (j : Fin N) :
    terminalAdjointWeights γ g X_T i j =
      -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_T i j) := rfl

/-- Single backward adjoint Euler step
`P_{n-1} i j = P_n i j + Δt • D_x F(X_n i j, ω_n)* (P_n i j)`. -/
noncomputable def backwardAdjointEulerStep {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (Δt : ℝ)
    (X_n P_n : EnsembleState M N d) (ω_n : ControlVec m) : EnsembleState M N d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
    P_n i j + Δt • (fderiv ℝ (fun z ↦ F z ω_n) (X_n i j)).adjoint (P_n i j)

/-- Definitional unfolding of `backwardAdjointEulerStep`. -/
theorem backwardAdjointEulerStep_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (Δt : ℝ)
    (X_n P_n : EnsembleState M N d) (ω_n : ControlVec m) :
    backwardAdjointEulerStep F Δt X_n P_n ω_n =
      WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
        P_n i j + Δt • (fderiv ℝ (fun z ↦ F z ω_n) (X_n i j)).adjoint (P_n i j) := rfl

/-- Coordinate evaluation of `backwardAdjointEulerStep`. -/
@[simp, grind =]
theorem backwardAdjointEulerStep_apply {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (Δt : ℝ)
    (X_n P_n : EnsembleState M N d) (ω_n : ControlVec m) (i : Fin M) (j : Fin N) :
    backwardAdjointEulerStep F Δt X_n P_n ω_n i j =
      P_n i j + Δt • (fderiv ℝ (fun z ↦ F z ω_n) (X_n i j)).adjoint (P_n i j) := rfl

/-- Backward adjoint Euler rollout `(P_0, ..., P_K)` from terminal condition `P_K`. -/
noncomputable def backwardAdjointTraj {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (K : ℕ)
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X : Fin (K + 1) → EnsembleState M N d) (u : Fin (K + 1) → ControlVec m) :
    Fin (K + 1) → EnsembleState M N d :=
  fun n ↦ Nat.rec (motive := fun r ↦ r ≤ K → EnsembleState M N d)
    (fun _ ↦ terminalAdjointWeights γ g (X (Fin.last K)))
    (fun r ih hr ↦
      let idx : Fin (K + 1) := ⟨K - r, Nat.lt_succ_of_le (Nat.sub_le K r)⟩
      backwardAdjointEulerStep F (T / (K : ℝ)) (X idx)
        (ih (Nat.le_of_succ_le hr)) (u idx))
    (K - n.val) (Nat.sub_le K n.val)

private lemma nat_rec_le_zero {K : ℕ} {α : Sort*} (base : 0 ≤ K → α)
    (step : ∀ r, (r ≤ K → α) → r + 1 ≤ K → α)
    (a : ℕ) (ha0 : a = 0) (ha : a ≤ K) :
    Nat.rec (motive := fun r ↦ r ≤ K → α) base step a ha =
      base (by rw [← ha0]; exact ha) := by
  subst ha0
  rfl

private lemma nat_rec_le_succ {K : ℕ} {α : Sort*} (base : 0 ≤ K → α)
    (step : ∀ r, (r ≤ K → α) → r + 1 ≤ K → α)
    (a b : ℕ) (hab : a = b + 1) (ha : a ≤ K) :
    Nat.rec (motive := fun r ↦ r ≤ K → α) base step a ha =
      step b (Nat.rec (motive := fun r ↦ r ≤ K → α) base step b)
        (by rw [← hab]; exact ha) := by
  subst hab
  rfl

/-- Terminal value `P_K` of `backwardAdjointTraj`. -/
@[simp]
theorem backwardAdjointTraj_last {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (K : ℕ)
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X : Fin (K + 1) → EnsembleState M N d) (u : Fin (K + 1) → ControlVec m) :
    backwardAdjointTraj F T K γ g X u (Fin.last K) =
      terminalAdjointWeights γ g (X (Fin.last K)) := by
  simp only [backwardAdjointTraj, Fin.val_last]
  exact nat_rec_le_zero _ _ (K - K) (Nat.sub_self K) _

/-- Backward recurrence `P_n = backwardAdjointEulerStep F (T / K) X_{n+1} P_{n+1} u_{n+1}`. -/
theorem backwardAdjointTraj_castSucc {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (K : ℕ)
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X : Fin (K + 1) → EnsembleState M N d) (u : Fin (K + 1) → ControlVec m)
    (n : Fin K) :
    backwardAdjointTraj F T K γ g X u n.castSucc =
      backwardAdjointEulerStep F (T / (K : ℝ)) (X n.succ)
        (backwardAdjointTraj F T K γ g X u n.succ) (u n.succ) := by
  have hn : n.val < K := n.isLt
  have hsub : K - n.val = (K - (n.val + 1)) + 1 := by omega
  have hidx : (⟨K - (K - (n.val + 1)),
      Nat.lt_succ_of_le (Nat.sub_le K (K - (n.val + 1)))⟩ : Fin (K + 1)) = n.succ := by
    ext
    simp only [Fin.val_succ]
    omega
  simp only [backwardAdjointTraj, Fin.val_castSucc, Fin.val_succ]
  rw [nat_rec_le_succ _ _ (K - n.val) (K - (n.val + 1)) hsub]
  simp only [hidx]
  rfl

/-- Sakawa–Shindo augmented Hamiltonian objective in Algorithm 1:
`H(X, P, ω) + (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2`. -/
noncomputable def augmentedShootingObj {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (τ : ℝ)
    (X P : EnsembleState M N d) (u_prev ω : ControlVec m) : ℝ :=
  ensembleHamiltonian F X P ω + (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2

/-- Definitional unfolding of `augmentedShootingObj`. -/
theorem augmentedShootingObj_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (τ : ℝ)
    (X P : EnsembleState M N d) (u_prev ω : ControlVec m) :
    augmentedShootingObj F τ X P u_prev ω =
      ensembleHamiltonian F X P ω + (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2 := rfl

/-- Evaluation of `augmentedShootingObj`. -/
@[simp, grind =]
theorem augmentedShootingObj_apply {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (τ : ℝ)
    (X P : EnsembleState M N d) (u_prev ω : ControlVec m) :
    augmentedShootingObj F τ X P u_prev ω =
      ensembleHamiltonian F X P ω + (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2 := rfl

/-- At `ω = u_prev`, `augmentedShootingObj` reduces to `ensembleHamiltonian`. -/
theorem augmentedShootingObj_self {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (τ : ℝ)
    (X P : EnsembleState M N d) (u_prev : ControlVec m) :
    augmentedShootingObj F τ X P u_prev u_prev = ensembleHamiltonian F X P u_prev := by
  simp [augmentedShootingObj]

/-- Proximal regularized Hamiltonian objective:
`H(X, P, ω) - (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2`. -/
noncomputable def proximalShootingObj {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (τ : ℝ)
    (X P : EnsembleState M N d) (u_prev ω : ControlVec m) : ℝ :=
  ensembleHamiltonian F X P ω - (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2

/-- Definitional unfolding of `proximalShootingObj`. -/
theorem proximalShootingObj_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (τ : ℝ)
    (X P : EnsembleState M N d) (u_prev ω : ControlVec m) :
    proximalShootingObj F τ X P u_prev ω =
      ensembleHamiltonian F X P ω - (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2 := rfl

/-- Evaluation of `proximalShootingObj`. -/
@[simp, grind =]
theorem proximalShootingObj_apply {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (τ : ℝ)
    (X P : EnsembleState M N d) (u_prev ω : ControlVec m) :
    proximalShootingObj F τ X P u_prev ω =
      ensembleHamiltonian F X P ω - (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2 := rfl

/-- At `ω = u_prev`, `proximalShootingObj` reduces to `ensembleHamiltonian`. -/
theorem proximalShootingObj_self {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (τ : ℝ)
    (X P : EnsembleState M N d) (u_prev : ControlVec m) :
    proximalShootingObj F τ X P u_prev u_prev = ensembleHamiltonian F X P u_prev := by
  simp [proximalShootingObj]

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_ensembleHamiltonian {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (X P : EnsembleState M N d) :
    Continuous (fun ω : ControlVec m ↦ ensembleHamiltonian F X P ω) := by
  simp_rw [ensembleHamiltonian_eq_sum]
  refine continuous_finset_sum_real Finset.univ fun i _ ↦
    continuous_finset_sum_real Finset.univ fun j _ ↦ ?_
  have hF_ij : Continuous (fun ω : ControlVec m ↦ F (X i j) ω) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  exact continuous_const.inner hF_ij

/-- Existence of a maximizer of `augmentedShootingObj` over any nonempty compact control set `U`. -/
theorem exists_isMaxOn_augmentedShootingObj {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (X P : EnsembleState M N d) (u_prev : ControlVec m) :
    ∃ ω_star ∈ U, IsMaxOn (augmentedShootingObj F τ X P u_prev) U ω_star := by
  have hcont : Continuous (augmentedShootingObj F τ X P u_prev) :=
    (continuous_ensembleHamiltonian hF X P).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  exact hU.exists_isMaxOn hU_ne hcont.continuousOn

/-- Existence of a maximizer of `proximalShootingObj` over any nonempty compact control set `U`. -/
theorem exists_isMaxOn_proximalShootingObj {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (X P : EnsembleState M N d) (u_prev : ControlVec m) :
    ∃ ω_star ∈ U, IsMaxOn (proximalShootingObj F τ X P u_prev) U ω_star := by
  have hcont : Continuous (proximalShootingObj F τ X P u_prev) :=
    (continuous_ensembleHamiltonian hF X P).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  exact hU.exists_isMaxOn hU_ne hcont.continuousOn

/-- If `u_next = u_prev` maximizes the Sakawa–Shindo objective `augmentedShootingObj` over `U`
with `τ > 0`, then `u_prev` maximizes `ensembleHamiltonian F X P` over `U`. -/
theorem isMaxOn_ensembleHamiltonian_of_augmented_fixedPoint {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) {U : Set (ControlVec m)}
    {τ : ℝ} (hτ : 0 < τ) (X P : EnsembleState M N d) {u_prev u_next : ControlVec m}
    (hfp : u_next = u_prev)
    (hmax : IsMaxOn (augmentedShootingObj F τ X P u_prev) U u_next) :
    IsMaxOn (ensembleHamiltonian F X P) U u_prev := by
  rw [hfp] at hmax
  intro ω hω
  have hle : augmentedShootingObj F τ X P u_prev ω ≤ augmentedShootingObj F τ X P u_prev u_prev :=
    hmax hω
  simp only [augmentedShootingObj_apply, sub_self, norm_zero] at hle
  have h0 : (1 / (2 * τ)) * (0 : ℝ) ^ 2 = 0 := by ring
  rw [h0, add_zero] at hle
  have hpen : 0 ≤ (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2 := by positivity
  exact (le_add_of_nonneg_right hpen).trans hle

/-- If `u_next = u_prev` maximizes `proximalShootingObj` over `U` with `τ < 0`, then `u_prev`
maximizes `ensembleHamiltonian F X P` over `U`. -/
theorem isMaxOn_ensembleHamiltonian_of_proximal_fixedPoint {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) {U : Set (ControlVec m)}
    {τ : ℝ} (hτ : τ < 0) (X P : EnsembleState M N d) {u_prev u_next : ControlVec m}
    (hfp : u_next = u_prev)
    (hmax : IsMaxOn (proximalShootingObj F τ X P u_prev) U u_next) :
    IsMaxOn (ensembleHamiltonian F X P) U u_prev := by
  rw [hfp] at hmax
  intro ω hω
  have hle : proximalShootingObj F τ X P u_prev ω ≤ proximalShootingObj F τ X P u_prev u_prev :=
    hmax hω
  simp only [proximalShootingObj_apply, sub_self, norm_zero] at hle
  have h0 : (1 / (2 * τ)) * (0 : ℝ) ^ 2 = 0 := by ring
  rw [h0, sub_zero] at hle
  have hneg : 1 / (2 * τ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
  have hpen : (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
  have h1 : ensembleHamiltonian F X P ω ≤
      ensembleHamiltonian F X P ω - (1 / (2 * τ)) * ‖ω - u_prev‖ ^ 2 := by
    nlinarith
  exact h1.trans hle

/-- Selected maximizer in `U` of `augmentedShootingObj` at a single time node. -/
noncomputable def shootingControlStep {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (X P : EnsembleState M N d) (u_prev : ControlVec m) : ControlVec m :=
  (exists_isMaxOn_augmentedShootingObj hF hU_ne hU τ X P u_prev).choose

/-- `shootingControlStep` lies in `U`. -/
theorem shootingControlStep_mem {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (X P : EnsembleState M N d) (u_prev : ControlVec m) :
    shootingControlStep hF hU_ne hU τ X P u_prev ∈ U :=
  (exists_isMaxOn_augmentedShootingObj hF hU_ne hU τ X P u_prev).choose_spec.1

/-- `shootingControlStep` maximizes `augmentedShootingObj` over `U`. -/
theorem isMaxOn_shootingControlStep {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (X P : EnsembleState M N d) (u_prev : ControlVec m) :
    IsMaxOn (augmentedShootingObj F τ X P u_prev) U
      (shootingControlStep hF hU_ne hU τ X P u_prev) :=
  (exists_isMaxOn_augmentedShootingObj hF hU_ne hU τ X P u_prev).choose_spec.2

/-- One full forward-backward discrete shooting sweep (lines 3–11 of Algorithm 1). -/
noncomputable def shootingSweep {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (T : ℝ) (K : ℕ) {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X₀ : EnsembleState M N d) (u : Fin (K + 1) → ControlVec m) :
    Fin (K + 1) → ControlVec m :=
  let X := forwardEulerTraj F T K u X₀
  let P := backwardAdjointTraj F T K γ g X u
  fun n ↦ shootingControlStep hF hU_ne hU τ (X n) (P n) (u n)

/-- Definitional unfolding of `shootingSweep`. -/
theorem shootingSweep_def {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (T : ℝ) (K : ℕ) {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X₀ : EnsembleState M N d) (u : Fin (K + 1) → ControlVec m) (n : Fin (K + 1)) :
    shootingSweep hF T K hU_ne hU τ γ g X₀ u n =
      shootingControlStep hF hU_ne hU τ
        (forwardEulerTraj F T K u X₀ n)
        (backwardAdjointTraj F T K γ g (forwardEulerTraj F T K u X₀) u n)
        (u n) := rfl

/-- Every node control produced by `shootingSweep` belongs to `U`. -/
theorem shootingSweep_mem {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (T : ℝ) (K : ℕ) {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X₀ : EnsembleState M N d) (u : Fin (K + 1) → ControlVec m) (n : Fin (K + 1)) :
    shootingSweep hF T K hU_ne hU τ γ g X₀ u n ∈ U :=
  shootingControlStep_mem hF hU_ne hU τ _ _ _

/-- `iter_max`-step discrete shooting iteration `u^{iter_max}` from initial control guess `u₀`. -/
noncomputable def shootingIter {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (T : ℝ) (K : ℕ) {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X₀ : EnsembleState M N d) (u₀ : Fin (K + 1) → ControlVec m)
    (iter_max : ℕ) : Fin (K + 1) → ControlVec m :=
  (shootingSweep hF T K hU_ne hU τ γ g X₀)^[iter_max] u₀

/-- Zero-iteration discrete shooting output equals `u₀`. -/
@[simp]
theorem shootingIter_zero {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (T : ℝ) (K : ℕ) {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X₀ : EnsembleState M N d) (u₀ : Fin (K + 1) → ControlVec m) :
    shootingIter hF T K hU_ne hU τ γ g X₀ u₀ 0 = u₀ := rfl

/-- Step relation for `shootingIter`. -/
@[simp]
theorem shootingIter_succ {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (T : ℝ) (K : ℕ) {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X₀ : EnsembleState M N d) (u₀ : Fin (K + 1) → ControlVec m) (k : ℕ) :
    shootingIter hF T K hU_ne hU τ γ g X₀ u₀ (k + 1) =
      shootingSweep hF T K hU_ne hU τ γ g X₀
        (shootingIter hF T K hU_ne hU τ γ g X₀ u₀ k) :=
  Function.iterate_succ_apply' _ k u₀

/-- For every `k ≥ 1`, all node controls of `shootingIter ... k` belong to `U`. -/
theorem shootingIter_succ_mem {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (T : ℝ) (K : ℕ) {U : Set (ControlVec m)} (hU_ne : U.Nonempty) (hU : IsCompact U)
    (τ : ℝ) (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X₀ : EnsembleState M N d) (u₀ : Fin (K + 1) → ControlVec m)
    (k : ℕ) (n : Fin (K + 1)) :
    shootingIter hF T K hU_ne hU τ γ g X₀ u₀ (k + 1) n ∈ U := by
  rw [shootingIter_succ]
  exact shootingSweep_mem hF T K hU_ne hU τ γ g X₀ _ n

end ShootingMethod

/-! ### 2. Classification Neural ODE & Quadratic Loss (`Section 4.1`) -/

section ClassificationNeuralODE

/-- Componentwise hyperbolic-tangent residual neural ODE vector field
`F(x, ω)_i = tanh((A x + B ω)_i)`. -/
noncomputable def residualNeuralODEField {d m : ℕ}
    (A : StateVec d →L[ℝ] StateVec d) (B : ControlVec m →L[ℝ] StateVec d)
    (x : StateVec d) (ω : ControlVec m) : StateVec d :=
  WithLp.toLp 2 fun i ↦ Real.tanh ((A x + B ω) i)

/-- Definitional unfolding of `residualNeuralODEField`. -/
theorem residualNeuralODEField_def {d m : ℕ}
    (A : StateVec d →L[ℝ] StateVec d) (B : ControlVec m →L[ℝ] StateVec d)
    (x : StateVec d) (ω : ControlVec m) :
    residualNeuralODEField A B x ω =
      WithLp.toLp 2 fun i ↦ Real.tanh ((A x + B ω) i) := rfl

/-- Coordinate evaluation of `residualNeuralODEField`. -/
@[simp, grind =]
theorem residualNeuralODEField_apply {d m : ℕ}
    (A : StateVec d →L[ℝ] StateVec d) (B : ControlVec m →L[ℝ] StateVec d)
    (x : StateVec d) (ω : ControlVec m) (i : Fin d) :
    residualNeuralODEField A B x ω i = Real.tanh ((A x + B ω) i) := rfl

/-- `residualNeuralODEField A B 0 0 = 0`. -/
@[simp]
theorem residualNeuralODEField_zero_zero {d m : ℕ}
    (A : StateVec d →L[ℝ] StateVec d) (B : ControlVec m →L[ℝ] StateVec d) :
    residualNeuralODEField A B 0 0 = 0 := by
  ext i
  simp

private lemma lipschitzWith_one_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt)
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, Real.deriv_tanh,
    abs_of_pos (by positivity)]
  have hcosh : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hsq : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  exact div_le_one_of_le₀ hsq (by positivity)

/-- Componentwise `tanh` residual neural ODE dynamics satisfy standing assumption `(A1)`
(`IsRegularDynamics`). -/
theorem isRegularDynamics_residualNeuralODEField {d m : ℕ}
    (A : StateVec d →L[ℝ] StateVec d) (B : ControlVec m →L[ℝ] StateVec d) :
    IsRegularDynamics (residualNeuralODEField A B) := by
  refine ⟨?_, fun ω ↦ ?_, ?_⟩
  · have hpi : Continuous (fun p : StateVec d × ControlVec m ↦
        fun i : Fin d ↦ Real.tanh ((A p.1 + B p.2) i)) :=
      continuous_pi fun i ↦ Real.continuous_tanh.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          ((A.continuous.comp continuous_fst).add (B.continuous.comp continuous_snd)))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp hpi
  · let proj : Fin d → StateVec d →L[ℝ] ℝ := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
    have hpi : ContDiff ℝ 2 (fun x : StateVec d ↦
        fun i : Fin d ↦ Real.tanh ((A x + B ω) i)) :=
      contDiff_pi.2 fun i ↦
        Real.contDiff_tanh.comp (((proj i).comp A).contDiff.add contDiff_const)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp hpi
  · refine ⟨‖A‖ + 1, by positivity, fun x y ω ↦ ?_⟩
    have hsq : ‖residualNeuralODEField A B x ω - residualNeuralODEField A B y ω‖ ^ 2 ≤
        ((‖A‖ + 1) * (‖ω‖ + 1) * ‖x - y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin d,
            ‖residualNeuralODEField A B x ω i - residualNeuralODEField A B y ω i‖ ^ 2
          ≤ ∑ i : Fin d, ‖(A (x - y)) i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hdiff : (A x + B ω) i - (A y + B ω) i = (A (x - y)) i := by
                simp [map_sub]
              have hlip_i := lipschitzWith_one_tanh.norm_sub_le ((A x + B ω) i) ((A y + B ω) i)
              simp only [NNReal.coe_one, one_mul, hdiff] at hlip_i
              exact sq_le_sq' (by linarith [norm_nonneg (residualNeuralODEField A B x ω i -
                residualNeuralODEField A B y ω i), norm_nonneg ((A (x - y)) i)]) hlip_i
        _ = ‖A (x - y)‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
        _ ≤ (‖A‖ * ‖x - y‖) ^ 2 := by
              have hnonnegA : 0 ≤ ‖A‖ * ‖x - y‖ := by positivity
              exact sq_le_sq' (by linarith [norm_nonneg (A (x - y))]) (A.le_opNorm (x - y))
        _ ≤ ((‖A‖ + 1) * (‖ω‖ + 1) * ‖x - y‖) ^ 2 := by
              have h1 : ‖A‖ ≤ (‖A‖ + 1) * (‖ω‖ + 1) := by
                nlinarith [norm_nonneg A, norm_nonneg ω]
              have hle : ‖A‖ * ‖x - y‖ ≤ (‖A‖ + 1) * (‖ω‖ + 1) * ‖x - y‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              have hnonneg1 : 0 ≤ ‖A‖ * ‖x - y‖ := by positivity
              have hnonneg2 : 0 ≤ (‖A‖ + 1) * (‖ω‖ + 1) * ‖x - y‖ := by positivity
              exact sq_le_sq' (by linarith) hle
    exact le_of_sq_le_sq hsq (by positivity)

/-- Quadratic classification terminal loss `g_i(x) = (1 / 2) * ‖x - y_target i‖ ^ 2`. -/
noncomputable def quadraticClassLoss {M d : ℕ}
    (y_target : Fin M → StateVec d) (i : Fin M) (x : StateVec d) : ℝ :=
  (1 / 2 : ℝ) * ‖x - y_target i‖ ^ 2

/-- Definitional unfolding of `quadraticClassLoss`. -/
theorem quadraticClassLoss_def {M d : ℕ}
    (y_target : Fin M → StateVec d) (i : Fin M) (x : StateVec d) :
    quadraticClassLoss y_target i x = (1 / 2 : ℝ) * ‖x - y_target i‖ ^ 2 := rfl

/-- Evaluation of `quadraticClassLoss`. -/
@[simp, grind =]
theorem quadraticClassLoss_apply {M d : ℕ}
    (y_target : Fin M → StateVec d) (i : Fin M) (x : StateVec d) :
    quadraticClassLoss y_target i x = (1 / 2 : ℝ) * ‖x - y_target i‖ ^ 2 := rfl

/-- Nonnegativity of `quadraticClassLoss`. -/
theorem quadraticClassLoss_nonneg {M d : ℕ}
    (y_target : Fin M → StateVec d) (i : Fin M) (x : StateVec d) :
    0 ≤ quadraticClassLoss y_target i x := by
  simp only [quadraticClassLoss_apply]
  positivity

/-- Exact gradient `∇g_i(x) = x - y_target i` of `quadraticClassLoss`. -/
@[simp]
theorem gradient_quadraticClassLoss {M d : ℕ}
    (y_target : Fin M → StateVec d) (i : Fin M) (x : StateVec d) :
    gradient (quadraticClassLoss y_target i) x = x - y_target i := by
  have hfun : quadraticClassLoss y_target i =
      (1 / 2 : ℝ) • fun z : StateVec d ↦ ‖z - y_target i‖ ^ 2 := by
    ext z
    simp [quadraticClassLoss_apply]
  rw [hfun, TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub]
  simp only [starRingEnd_apply, star_trivial, smul_smul]
  norm_num

/-- `quadraticClassLoss y_target` satisfies standing assumption `(A2)`
(`IsAdmissibleTerminalCost`). -/
theorem isAdmissibleTerminalCost_quadraticClassLoss {M d : ℕ}
    (y_target : Fin M → StateVec d) :
    IsAdmissibleTerminalCost (quadraticClassLoss y_target) := by
  intro i
  refine ⟨⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩, ?_,
    ⟨0, by rintro _ ⟨x, rfl⟩; exact quadraticClassLoss_nonneg y_target i x⟩⟩
  · simp only [quadraticClassLoss_apply, smul_eq_mul]
    have hcomb : (a • x + b • z) - y_target i = a • (x - y_target i) + b • (z - y_target i) := by
      calc (a • x + b • z) - y_target i
          = (a • x + b • z) - (a + b) • y_target i := by rw [hab, one_smul]
        _ = a • (x - y_target i) + b • (z - y_target i) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    set u := x - y_target i
    set v := z - y_target i
    rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]
    have hcs : 2 * inner ℝ u v ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have h0 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at h0
      linarith
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    have hmul : a * b * (2 * inner ℝ u v) ≤ a * b * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs hab_nonneg
    have ha_id : a * (1 - b) = a ^ 2 := by nlinarith
    have hb_id : b * (1 - a) = b ^ 2 := by nlinarith
    nlinarith
  · have hfun : quadraticClassLoss y_target i =
        fun x : StateVec d ↦ (1 / 2 : ℝ) * ‖x - y_target i‖ ^ 2 := rfl
    rw [hfun]
    exact ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)).const_smul (1 / 2 : ℝ)

end ClassificationNeuralODE

/-! ### 3. Perturbation Weight Schemes (`Section 4.2`, `\eqref{eq:weights}`) -/

section WeightSchemes

/-- Uniform perturbation weights `γ_i^j = 1 / N`. -/
noncomputable def uniformWeights {M : ℕ} (N : ℕ) : Fin M → Fin N → ℝ :=
  fun _ _ ↦ (N : ℝ)⁻¹

/-- Definitional unfolding of `uniformWeights`. -/
theorem uniformWeights_def {M : ℕ} (N : ℕ) (i : Fin M) (j : Fin N) :
    uniformWeights (M := M) N i j = (N : ℝ)⁻¹ := rfl

/-- Evaluation of `uniformWeights`. -/
@[simp, grind =]
theorem uniformWeights_apply {M : ℕ} (N : ℕ) (i : Fin M) (j : Fin N) :
    uniformWeights (M := M) N i j = (N : ℝ)⁻¹ := rfl

/-- Nonnegativity of `uniformWeights`. -/
theorem uniformWeights_nonneg {M : ℕ} (N : ℕ) (i : Fin M) (j : Fin N) :
    0 ≤ uniformWeights (M := M) N i j := by
  simp only [uniformWeights_apply]
  positivity

/-- Simplex normalization `∑_j uniformWeights N i j = 1` for `0 < N`. -/
theorem sum_uniformWeights {M N : ℕ} (hN : 0 < N) (i : Fin M) :
    ∑ j : Fin N, uniformWeights (M := M) N i j = 1 := by
  simp only [uniformWeights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Gibbs / Laplace-principle perturbation weights `\eqref{eq:weights}`:
`γ_i^j = exp(c g_i(X_i^j)) / ∑_k exp(c g_i(X_i^k))`. -/
noncomputable def gibbsWeights {M N d : ℕ}
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ)
    (i : Fin M) (j : Fin N) : ℝ :=
  Real.exp (c * g i (X i j)) / ∑ k : Fin N, Real.exp (c * g i (X i k))

/-- Definitional unfolding of `gibbsWeights`. -/
theorem gibbsWeights_def {M N d : ℕ}
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ)
    (i : Fin M) (j : Fin N) :
    gibbsWeights g X c i j =
      Real.exp (c * g i (X i j)) / ∑ k : Fin N, Real.exp (c * g i (X i k)) := rfl

/-- Evaluation of `gibbsWeights`. -/
@[simp, grind =]
theorem gibbsWeights_apply {M N d : ℕ}
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ)
    (i : Fin M) (j : Fin N) :
    gibbsWeights g X c i j =
      Real.exp (c * g i (X i j)) / ∑ k : Fin N, Real.exp (c * g i (X i k)) := rfl

/-- Nonnegativity of `gibbsWeights`. -/
theorem gibbsWeights_nonneg {M N d : ℕ}
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ)
    (i : Fin M) (j : Fin N) :
    0 ≤ gibbsWeights g X c i j :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- Strict positivity `0 < gibbsWeights g X c i j` when `N ≥ 1`. -/
theorem gibbsWeights_pos {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ)
    (i : Fin M) (j : Fin N) :
    0 < gibbsWeights g X c i j :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Simplex normalization `∑_j gibbsWeights g X c i j = 1` when `N ≥ 1`. -/
theorem sum_gibbsWeights {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ) (i : Fin M) :
    ∑ j : Fin N, gibbsWeights g X c i j = 1 := by
  simp only [gibbsWeights_apply, ← Finset.sum_div]
  have hden : 0 < ∑ k : Fin N, Real.exp (c * g i (X i k)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact div_self hden.ne'

/-- LogSumExp smooth terminal cost approximation
`LSE_c(g_i, X_i) = c⁻¹ * log (∑_j exp(c * g_i(X_i^j)))`. -/
noncomputable def logSumExpTerminal {M N d : ℕ}
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ) (i : Fin M) : ℝ :=
  c⁻¹ * Real.log (∑ j : Fin N, Real.exp (c * g i (X i j)))

/-- Definitional unfolding of `logSumExpTerminal`. -/
theorem logSumExpTerminal_def {M N d : ℕ}
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ) (i : Fin M) :
    logSumExpTerminal g X c i =
      c⁻¹ * Real.log (∑ j : Fin N, Real.exp (c * g i (X i j))) := rfl

/-- Evaluation of `logSumExpTerminal`. -/
@[simp, grind =]
theorem logSumExpTerminal_apply {M N d : ℕ}
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (c : ℝ) (i : Fin M) :
    logSumExpTerminal g X c i =
      c⁻¹ * Real.log (∑ j : Fin N, Real.exp (c * g i (X i j))) := rfl

/-- Lower LogSumExp bound `max_j g_i(X_i^j) ≤ logSumExpTerminal g X c i` for `0 < c`. -/
theorem sup'_le_logSumExpTerminal {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) {c : ℝ} (hc : 0 < c) (i : Fin M) :
    Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (X i j)) ≤
      logSumExpTerminal g X c i := by
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (X i j))
  rw [hj₀, logSumExpTerminal_apply]
  have hexp_le : Real.exp (c * g i (X i j₀)) ≤ ∑ j : Fin N, Real.exp (c * g i (X i j)) :=
    Finset.single_le_sum (f := fun j : Fin N ↦ Real.exp (c * g i (X i j)))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ j₀)
  have hlog_le : c * g i (X i j₀) ≤ Real.log (∑ j : Fin N, Real.exp (c * g i (X i j))) := by
    rw [← Real.log_exp (c * g i (X i j₀))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  calc g i (X i j₀)
      = c⁻¹ * (c * g i (X i j₀)) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * Real.log (∑ j : Fin N, Real.exp (c * g i (X i j))) :=
        mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hc.le)

/-- Upper LogSumExp bound
`logSumExpTerminal g X c i ≤ max_j g_i(X_i^j) + Real.log N / c` for `0 < c`. -/
theorem logSumExpTerminal_le_sup'_add {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) {c : ℝ} (hc : 0 < c) (i : Fin M) :
    logSumExpTerminal g X c i ≤
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (X i j)) +
        Real.log (N : ℝ) / c := by
  set m_star :=
    Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (X i j))
  have hsum_le : ∑ j : Fin N, Real.exp (c * g i (X i j)) ≤ (N : ℝ) * Real.exp (c * m_star) := by
    calc ∑ j : Fin N, Real.exp (c * g i (X i j))
        ≤ ∑ _j : Fin N, Real.exp (c * m_star) := by
            refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k : Fin N ↦ g i (X i k)) (Finset.mem_univ j)) hc.le
      _ = (N : ℝ) * Real.exp (c * m_star) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_pos : 0 < ∑ j : Fin N, Real.exp (c * g i (X i j)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog_le : Real.log (∑ j : Fin N, Real.exp (c * g i (X i j))) ≤
      Real.log (N : ℝ) + c * m_star := by
    calc Real.log (∑ j : Fin N, Real.exp (c * g i (X i j)))
        ≤ Real.log ((N : ℝ) * Real.exp (c * m_star)) := Real.log_le_log hsum_pos hsum_le
      _ = Real.log (N : ℝ) + Real.log (Real.exp (c * m_star)) :=
            Real.log_mul hN_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log (N : ℝ) + c * m_star := by rw [Real.log_exp]
  rw [logSumExpTerminal_apply]
  calc c⁻¹ * Real.log (∑ j : Fin N, Real.exp (c * g i (X i j)))
      ≤ c⁻¹ * (Real.log (N : ℝ) + c * m_star) :=
          mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hc.le)
    _ = m_star + Real.log (N : ℝ) / c := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, div_eq_mul_inv, mul_comm,
            add_comm]

/-- Any strictly suboptimal perturbation `j` has Gibbs weight `γ_i^j(c) → 0` as `c → +∞`. -/
theorem tendsto_gibbsWeights_nonMax_zero {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) (j : Fin N)
    (hlt : g i (X i j) <
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k))) :
    Tendsto (fun c ↦ gibbsWeights g X c i j) atTop (𝓝 0) := by
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k))
  set m_star :=
    Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k))
  have hneg : g i (X i j) - m_star < 0 := sub_neg.mpr hlt
  have hexp_tendsto : Tendsto (fun c : ℝ ↦ Real.exp (c * (g i (X i j) - m_star))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
    (Eventually.of_forall fun c ↦ gibbsWeights_nonneg g X c i j) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c _hc
  have hden : Real.exp (c * m_star) ≤ ∑ k : Fin N, Real.exp (c * g i (X i k)) := by
    rw [hj₀]
    exact Finset.single_le_sum (f := fun k : Fin N ↦ Real.exp (c * g i (X i k)))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ j₀)
  calc gibbsWeights g X c i j
      = Real.exp (c * g i (X i j)) / ∑ k : Fin N, Real.exp (c * g i (X i k)) := rfl
    _ ≤ Real.exp (c * g i (X i j)) / Real.exp (c * m_star) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hden
    _ = Real.exp (c * (g i (X i j) - m_star)) := by
          rw [← Real.exp_sub, mul_sub]

/-- Active maximizer index set `I_i(X) = {j ∈ Fin N | g_i(X_i^j) = max_k g_i(X_i^k)}`. -/
noncomputable def activeMaxSet {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦
    g i (X i j) =
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k))

/-- `activeMaxSet g X i` is nonempty whenever `N ≥ 1`. -/
theorem activeMaxSet_nonempty {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) :
    (activeMaxSet g X i).Nonempty := by
  obtain ⟨j₀, hj₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k))
  exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hmax.symm⟩⟩

private lemma tendsto_finset_sum_zero_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun c ↦ ∑ i ∈ s, f i c) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Total Gibbs weight on the active maximizer set `activeMaxSet g X i` converges to `1`
as `c → +∞`. -/
theorem tendsto_sum_gibbsWeights_active_one {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) :
    Tendsto (fun c ↦ ∑ j ∈ activeMaxSet g X i, gibbsWeights g X c i j) atTop (𝓝 1) := by
  set S := activeMaxSet g X i
  have hcomp : Tendsto (fun c ↦ ∑ j ∈ Finset.univ \ S, gibbsWeights g X c i j) atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero_atTop (Finset.univ \ S) fun j hj ↦ ?_
    have hj_not : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hne : g i (X i j) ≠
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k)) := by
      intro heq
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
    have hle : g i (X i j) ≤
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k)) :=
      Finset.le_sup' (fun k : Fin N ↦ g i (X i k)) (Finset.mem_univ j)
    exact tendsto_gibbsWeights_nonMax_zero g X i j (lt_of_le_of_ne hle hne)
  have heq : ∀ c : ℝ,
      (∑ j ∈ S, gibbsWeights g X c i j) =
        1 - ∑ j ∈ Finset.univ \ S, gibbsWeights g X c i j := by
    intro c
    have hpart := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
      (f := fun j ↦ gibbsWeights g X c i j)
    rw [sum_gibbsWeights] at hpart
    linarith
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub hcomp

/-- Worst-case robust weights: uniform distribution over the active maximizer set
`activeMaxSet g X i`. -/
noncomputable def worstCaseWeights {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) (j : Fin N) : ℝ :=
  if j ∈ activeMaxSet g X i then ((activeMaxSet g X i).card : ℝ)⁻¹ else 0

/-- Definitional unfolding of `worstCaseWeights`. -/
theorem worstCaseWeights_def {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) (j : Fin N) :
    worstCaseWeights g X i j =
      if j ∈ activeMaxSet g X i then ((activeMaxSet g X i).card : ℝ)⁻¹ else 0 := rfl

/-- Nonnegativity of `worstCaseWeights`. -/
theorem worstCaseWeights_nonneg {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) (j : Fin N) :
    0 ≤ worstCaseWeights g X i j := by
  simp only [worstCaseWeights_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Simplex normalization `∑_j worstCaseWeights g X i j = 1`. -/
theorem sum_worstCaseWeights {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) :
    ∑ j : Fin N, worstCaseWeights g X i j = 1 := by
  set S := activeMaxSet g X i
  have hcard : 0 < S.card := (activeMaxSet_nonempty g X i).card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  simp only [worstCaseWeights_def]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard_ne

/-- Complementary slackness for `worstCaseWeights`: positive weight implies achieving the
worst-case perturbation loss `max_k g_i(X_i^k)`. -/
theorem worstCaseWeights_pos_imp_eq_sup' {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) (i : Fin M) (j : Fin N)
    (hpos : 0 < worstCaseWeights g X i j) :
    g i (X i j) =
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k)) := by
  have hmem : j ∈ activeMaxSet g X i := by
    by_contra hnot
    simp [worstCaseWeights_def, hnot] at hpos
  exact (Finset.mem_filter.mp hmem).2

end WeightSchemes

/-! ### 4. Intended-Domain Non-Vacuity Witness (`M = 2, N = 2, d = 2, m = 2, T = 1`) -/

section NonVacuityWitness

/-- Two distinct nominal training points `x₀ 0 = (1, 0)` and `x₀ 1 = (-1, 0)` in `ℝ²`. -/
noncomputable def witnessInitialStates : Fin 2 → StateVec 2
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-1, 0]

/-- The two nominal training points `witnessInitialStates 0` and `witnessInitialStates 1` are
distinct. -/
theorem witnessInitialStates_ne : witnessInitialStates 0 ≠ witnessInitialStates 1 := by
  intro heq
  have h0 : witnessInitialStates 0 0 = witnessInitialStates 1 0 :=
    congrFun (congrArg WithLp.ofLp heq) 0
  simp [witnessInitialStates] at h0
  norm_num at h0

/-- Non-zero distinct initial perturbations `α i 0 = (1/4, 0)` and `α i 1 = (-1/4, 0)`. -/
noncomputable def witnessPerturbations : Fin 2 → Fin 2 → StateVec 2
  | _, ⟨0, _⟩ => WithLp.toLp 2 ![(1 / 4 : ℝ), 0]
  | _, ⟨1, _⟩ => WithLp.toLp 2 ![-(1 / 4 : ℝ), 0]

/-- For each sample `i`, the two perturbations `α i 0` and `α i 1` are distinct. -/
theorem witnessPerturbations_ne (i : Fin 2) :
    witnessPerturbations i 0 ≠ witnessPerturbations i 1 := by
  intro heq
  have h0 : witnessPerturbations i 0 0 = witnessPerturbations i 1 0 :=
    congrFun (congrArg WithLp.ofLp heq) 0
  simp [witnessPerturbations] at h0
  norm_num at h0

/-- Every perturbation `witnessPerturbations i j` is nonzero. -/
theorem witnessPerturbations_ne_zero (i j : Fin 2) :
    witnessPerturbations i j ≠ 0 := by
  fin_cases j <;> intro heq <;>
    have h0 : witnessPerturbations i _ 0 = (0 : StateVec 2) 0 :=
      congrFun (congrArg WithLp.ofLp heq) 0 <;>
    simp [witnessPerturbations] at h0

/-- Compact unit Euclidean ball `U = closedBall 0 1` in `ℝ²`. -/
noncomputable def witnessControlSet : Set (ControlVec 2) :=
  Metric.closedBall 0 1

/-- `witnessControlSet` is compact. -/
theorem isCompact_witnessControlSet : IsCompact witnessControlSet :=
  isCompact_closedBall 0 1

/-- `0 ∈ witnessControlSet`. -/
theorem zero_mem_witnessControlSet : (0 : ControlVec 2) ∈ witnessControlSet :=
  Metric.mem_closedBall_self zero_le_one

/-- Componentwise `tanh` neural ODE vector field `F(x, ω) = tanh(ω)` on `ℝ² × ℝ²`. -/
noncomputable def witnessDynamics : StateVec 2 → ControlVec 2 → StateVec 2 :=
  residualNeuralODEField 0 (ContinuousLinearMap.id ℝ (ControlVec 2))

/-- `witnessDynamics` satisfies standing regularity `(A1)`. -/
theorem isRegularDynamics_witnessDynamics : IsRegularDynamics witnessDynamics :=
  isRegularDynamics_residualNeuralODEField 0 (ContinuousLinearMap.id ℝ (ControlVec 2))

/-- Constant zero admissible control `ū(t) = 0` on `[0, 1]`. -/
noncomputable def witnessControl : AdmissibleControl 1 2 witnessControlSet where
  toLp := 0
  ae_mem := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1))] with t ht
    rw [ht]
    exact zero_mem_witnessControlSet

/-- Constant ensemble trajectory `X̄(t)_{i,j} = x₀(i) + α(i, j)` associated to `ū = 0`. -/
noncomputable def witnessTraj : ℝ → EnsembleState 2 2 2 :=
  fun _ ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
    witnessInitialStates i + witnessPerturbations i j

/-- Quadratic terminal loss `g_i(x) = (1 / 2) * ‖x - x₀(i)‖ ^ 2`. -/
noncomputable def witnessTerminalCost : Fin 2 → StateVec 2 → ℝ :=
  quadraticClassLoss witnessInitialStates

/-- `witnessTerminalCost` satisfies standing assumption `(A2)`. -/
theorem isAdmissibleTerminalCost_witnessTerminalCost :
    IsAdmissibleTerminalCost witnessTerminalCost :=
  isAdmissibleTerminalCost_quadraticClassLoss witnessInitialStates

/-- `(witnessControl, witnessTraj)` is a valid admissible process on `[0, 1]`. -/
theorem isAdmissibleProcess_witness :
    IsAdmissibleProcess witnessDynamics 1 witnessControlSet
      witnessInitialStates witnessPerturbations witnessControl witnessTraj := by
  refine ⟨continuousOn_const, fun t ht i j ↦ ?_⟩
  have hzero_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      witnessDynamics (witnessTraj s i j) (witnessControl.toLp s) = 0 := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1))] with s hs
    have hctrl : witnessControl.toLp s = 0 := hs
    rw [hctrl]
    ext r
    simp [witnessDynamics]
  have hsub : Set.uIoc 0 t ⊆ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.le, h2.trans ht.2⟩
    · exact ⟨ht.1.trans h1.le, h2.trans (ht.1.trans ht.2)⟩
  have hint0 : ∫ s in (0 : ℝ)..t,
      witnessDynamics (witnessTraj s i j) (witnessControl.toLp s) = 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict
      (ae_mono (Measure.restrict_mono hsub le_rfl) hzero_ae), intervalIntegral.integral_zero]
  have htraj_s : ∀ s : ℝ, witnessTraj s i j = witnessInitialStates i + witnessPerturbations i j :=
    fun _ ↦ rfl
  simp only [htraj_s] at hint0 ⊢
  rw [hint0, add_zero]

private noncomputable def witnessWeights : Fin 2 → Fin 2 → ℝ :=
  fun _ _ ↦ (1 / 2 : ℝ)

private noncomputable def witnessAdjoint : ℝ → EnsembleState 2 2 2 :=
  fun _ ↦ terminalAdjointWeights witnessWeights witnessTerminalCost (witnessTraj 1)

private lemma witness_terminal_loss_eq (i : Fin 2) (j : Fin 2) :
    witnessTerminalCost i (witnessTraj 1 i j) = (1 / 32 : ℝ) := by
  simp only [witnessTerminalCost, quadraticClassLoss_apply, witnessTraj,
    add_sub_cancel_left]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  fin_cases j <;> simp [witnessPerturbations] <;> norm_num

private lemma witness_adjoint_sum_zero (i : Fin 2) :
    witnessAdjoint 0 i 0 + witnessAdjoint 0 i 1 = 0 := by
  ext r
  simp only [witnessAdjoint, terminalAdjointWeights_apply, witnessWeights,
    witnessTerminalCost, gradient_quadraticClassLoss, witnessTraj, add_sub_cancel_left,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases r <;> simp [witnessPerturbations]

/-- Non-vacuity witness: `(witnessControl, witnessTraj)` satisfies the repaired minimax
Pontryagin Maximum Principle `IsMinimaxPMPExtremal` with active symmetric weights
`γ_i^j = 1 / 2` and nontrivial constant adjoint covector `P(t) ≠ 0`. -/
theorem isMinimaxPMPExtremal_witness :
    IsMinimaxPMPExtremal witnessDynamics 1 witnessControlSet witnessTerminalCost
      witnessControl witnessTraj := by
  refine ⟨witnessWeights, witnessAdjoint, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    simp only [witnessWeights]
    norm_num
  · intro _
    simp only [witnessWeights, Fin.sum_univ_two]
    norm_num
  · intro i j
    have hiff := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ witnessAdjoint t i j) (g := fun _ : ℝ ↦ (0 : StateVec 2))
      zero_le_one integrableOn_zero
    exact (hiff.mpr fun t _ ↦ by simp [witnessAdjoint]).1
  · intro _ _
    rfl
  · intro i j
    have hzero_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        fderiv ℝ (fun z ↦ witnessDynamics z (witnessControl.toLp t))
          (witnessTraj t i j) = 0 := by
      refine Eventually.of_forall fun t ↦ ?_
      have hconst : (fun z : StateVec 2 ↦ witnessDynamics z (witnessControl.toLp t)) =
          fun _ ↦ witnessDynamics 0 (witnessControl.toLp t) := by
        ext z r
        simp [witnessDynamics]
      rw [hconst]
      exact fderiv_const_apply (witnessDynamics 0 (witnessControl.toLp t))
    filter_upwards [hzero_ae] with t ht
    rw [ht, map_zero, zero_apply, neg_zero]
    exact hasDerivAt_const t (witnessAdjoint t i j)
  · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Set.Icc (0 : ℝ) 1))] with t ht ω _
    simp only [ensembleHamiltonian_eq_sum, Fin.sum_univ_two, witnessDynamics,
      residualNeuralODEField_def, zero_apply, zero_add, ContinuousLinearMap.id_apply]
    have hctrl : witnessControl.toLp t = 0 := ht
    rw [hctrl]
    simp only [PiLp.zero_apply, Real.tanh_zero]
    have hzero_vec : (WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : ℝ)) = (0 : StateVec 2) := rfl
    rw [hzero_vec]
    simp only [inner_zero_right, add_zero]
    have h0 : inner ℝ (witnessAdjoint t 0 0) (WithLp.toLp 2 fun r ↦ Real.tanh (ω r)) +
        inner ℝ (witnessAdjoint t 0 1) (WithLp.toLp 2 fun r ↦ Real.tanh (ω r)) = 0 := by
      rw [← inner_add_left]
      have hadj : witnessAdjoint t 0 0 + witnessAdjoint t 0 1 = 0 := witness_adjoint_sum_zero 0
      rw [hadj, inner_zero_left]
    have h1 : inner ℝ (witnessAdjoint t 1 0) (WithLp.toLp 2 fun r ↦ Real.tanh (ω r)) +
        inner ℝ (witnessAdjoint t 1 1) (WithLp.toLp 2 fun r ↦ Real.tanh (ω r)) = 0 := by
      rw [← inner_add_left]
      have hadj : witnessAdjoint t 1 0 + witnessAdjoint t 1 1 = 0 := witness_adjoint_sum_zero 1
      rw [hadj, inner_zero_left]
    linarith
  · intro i j _
    rw [witness_terminal_loss_eq i j]
    refine le_antisymm ?_ ?_
    · rw [← witness_terminal_loss_eq i j]
      exact Finset.le_sup' (fun k : Fin 2 ↦ witnessTerminalCost i (witnessTraj 1 i k))
        (Finset.mem_univ j)
    · refine Finset.sup'_le (Finset.univ_nonempty (α := Fin 2)) _ fun k _ ↦ ?_
      rw [witness_terminal_loss_eq i k]

end NonVacuityWitness

end Papers.arxiv_2310_17584

end
