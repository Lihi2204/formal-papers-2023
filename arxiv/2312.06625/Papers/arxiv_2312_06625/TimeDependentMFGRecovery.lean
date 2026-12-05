module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v1), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_06625.VectorOptimalRecovery

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Time-Dependent MFG Inverse Problem and Forward-Backward GP Recovery

This module formalizes the general continuous-time mean field game (MFG) inverse problem, the
mixed forward-backward time discretization scheme, the time-sliced reproducing kernel Hilbert
space (RKHS) optimal recovery formulation, the linear-operator factorization, the equivalent
compact and finite-dimensional Gram-matrix problems, and the existence of minimizers from
Section 4 (`\ref{secTimDep}`) of Guo, Mou, Yang, and Zhou, "Decoding Mean Field Games from
Population and Environment Observations By Gaussian Processes" (`arXiv:2312.06625v1`), under
standard Lean axioms.

## Main declarations

* `SolvesTimeDepMFG`, `HasUniqueTimeDepMFGSolution`: continuous-time MFG PDE system
  `\eqref{gtdmfgs}` and forward well-posedness (`Problem \ref{td_prob}`).
* `timeGridStep`, `timeGridPoint`, `SolvesTimeDiscretizedMFG`: uniform temporal grid and mixed
  forward-backward time-discretized MFG system `\eqref{tdgtdmfgs}`.
* `timeDepDataPenalty`, `timeDepOptObjective`, `IsTimeDepOptFeasible`,
  `solvesTimeDiscretizedMFG_to_optFeasible`: infinite-dimensional time-sliced RKHS optimal
  recovery problem `\eqref{OptTDGPProb}` and collocation feasibility of discrete solutions.
* `FactorsTimeDepViaLinearOps`, `TdIdxU`, `TdIdxM`, `TdIdxV`, `timeDepPhiU`, `timeDepPhiM`,
  `timeDepPhiV`, `timeDepNonlinearG`, `IsTimeDepCptFeasible`, `isTimeDepOptFeasible_iff_cpt`:
  linear-operator factorization (`Assumption \ref{hyp_tdpb}`) and compact latent formulation
  `\eqref{OptGPtdProb_Cpt}` / `\eqref{OptGPProb_Cpttltd}`.
* `timeDepFinObjective`, `timeDepOptObjective_dualInterpolant_eq`,
  `timeDepFinObjective_eval_le_timeDepOptObjective`: finite-dimensional Gram-matrix problem
  `\eqref{OptGPProb_tdCpttl_fin}` and exact equivalence under positive-definite slice Gram
  matrices.
* `exists_minimizer_timeDepFinObjective`, `exists_minimizer_timeDepOptObjective_representer`,
  `exists_minimizer_timeDepOptObjective_dualSubspace`: existence of finite-dimensional and
  infinite-dimensional optimal recovery minimizers (`main.tex` Section `\ref{subsec:tdgp}`), both
  under slice-wise positive definiteness and unconditionally via orthogonal projection onto
  `dualSubspace`.
* `witness_timeDepMFG_matern_existence`: non-degenerate instantiation on `Real.MaternRKHS`.

## Source correspondence

* Subsections `\ref{sub:tdprb}` and `\ref{subsec:tdgp}` (`arXiv:2312.06625v1`,
  `\eqref{gtdmfgs}`, `Problem \ref{td_prob}`, `\eqref{tdgtdmfgs}`, `\eqref{OptTDGPProb}`,
  `Assumption \ref{hyp_tdpb}`, `\eqref{OptGPtdProb_Cpt}`, `\eqref{OptGPProb_Cpttltd}`, and
  `\eqref{OptGPProb_tdCpttl_fin}`).

## Formalization Notes

* In `main.tex` line 732, the collection of RKHSs for `\boldsymbol{\mathcal{V}}` is written with
  index range `k = 1, \dots, N_T` (`\{\{\mathcal{V}_{i,k}\}_{k=1}^{N_T}\}_{i=1}^{N_v}`), whereas
  `\eqref{OptTDGPProb}` and `\eqref{OptGPProb_tdCpttl_fin}` sum over `k = 0, \dots, N_T`; we
  index `k : Fin (N_T + 1)` uniformly across `0, \dots, N_T`.
* In `main.tex` line 732, `\Sigma_k` is introduced in prose as the noise covariance matrix for
  `([\Psi_k, \boldsymbol{V}_k^*] - \boldsymbol{V}_k^o) \sim \mathcal{N}(0, \Sigma_k)` while line 738
  writes `|\Sigma_k^{-1}([\Psi_k, \boldsymbol{V}_k] - \boldsymbol{V}_k^o)|^2` in the objective,
  identifying `\Sigma_k` with the noise standard-deviation matrix
  `\mathrm{diag}(\gamma_{k,1}, \dots, \gamma_{k,N_v})`.
* In `main.tex` line 770 (`\eqref{OptGPtdProb_Cpt}`), the boundary constraint drops time subscripts
  `u_k, m_{k+1}, \boldsymbol{V}_k` inside `B(...)`; in line 785 (`\eqref{OptGPProb_Cpttltd}`),
  `[\Psi, \boldsymbol{V}_k]` drops the subscript `k` on `\Psi_k`; and in line 816
  (`\eqref{OptGPProb_tdCpttl_fin}`), the three RKHS quadratic-form sums omit the upper limit
  `N_T` in `\sum_{k=0}`. All three are restored consistently in the formalization.
-/

public section

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_06625

/-! ### 1. Continuous-Time and Forward-Backward Time-Discretized MFG Systems -/

section TimeDepSystems

section ContinuousSystem

variable {X : Type*} [TopologicalSpace X] {N_v dB : ℕ} (Ω : Set X) (T : ℝ)
  (P1_op P2_op : (ℝ → X → ℝ) → (ℝ → X → ℝ) → (ℝ → X → EuclideanSpace ℝ (Fin N_v)) → ℝ → X → ℝ)
  (B_op : (ℝ → X → ℝ) → (ℝ → X → ℝ) → (ℝ → X → EuclideanSpace ℝ (Fin N_v)) →
    ℝ → X → Fin dB → ℝ)

section SolvesDef

variable (φ_term μ_init : X → ℝ) (u m : ℝ → X → ℝ) (V : ℝ → X → EuclideanSpace ℝ (Fin N_v))

/-- General continuous-time mean field game system on `Ω ⊆ X` over `[0, T]` with interior
operators `P1_op`, `P2_op`, boundary operator `B_op`, terminal cost `φ_term`, and initial
density `μ_init`. -/
def SolvesTimeDepMFG : Prop :=
  0 < T ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ interior Ω, -deriv (fun s ↦ u s x) t + P1_op u m V t x = 0) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ interior Ω, deriv (fun s ↦ m s x) t + P2_op u m V t x = 0) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ frontier Ω, B_op u m V t x = 0) ∧
  (∀ x ∈ closure Ω, u T x = φ_term x ∧ m 0 x = μ_init x)

/-- Definitional equation for `SolvesTimeDepMFG`. -/
theorem SolvesTimeDepMFG_def :
    SolvesTimeDepMFG Ω T P1_op P2_op B_op φ_term μ_init u m V = (0 < T ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ interior Ω, -deriv (fun s ↦ u s x) t + P1_op u m V t x = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ interior Ω, deriv (fun s ↦ m s x) t + P2_op u m V t x = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ frontier Ω, B_op u m V t x = 0) ∧
      (∀ x ∈ closure Ω, u T x = φ_term x ∧ m 0 x = μ_init x)) := by rfl

@[simp]
theorem SolvesTimeDepMFG_iff :
    SolvesTimeDepMFG Ω T P1_op P2_op B_op φ_term μ_init u m V ↔ 0 < T ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ interior Ω, -deriv (fun s ↦ u s x) t + P1_op u m V t x = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ interior Ω, deriv (fun s ↦ m s x) t + P2_op u m V t x = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ frontier Ω, B_op u m V t x = 0) ∧
      (∀ x ∈ closure Ω, u T x = φ_term x ∧ m 0 x = μ_init x) := by exact Iff.rfl

end SolvesDef

/-- Well-posedness predicate for the forward time-dependent MFG system: given `V`, `φ_term`,
and `μ_init`, there exists a unique pair `(u, m)` in the admissible function class `S` solving
`SolvesTimeDepMFG`. -/
def HasUniqueTimeDepMFGSolution (S : Set ((ℝ → X → ℝ) × (ℝ → X → ℝ)))
    (V : ℝ → X → EuclideanSpace ℝ (Fin N_v)) (φ_term μ_init : X → ℝ) : Prop :=
  ∃! sol : (ℝ → X → ℝ) × (ℝ → X → ℝ),
    sol ∈ S ∧ SolvesTimeDepMFG Ω T P1_op P2_op B_op φ_term μ_init sol.1 sol.2 V

/-- Definitional equation for `HasUniqueTimeDepMFGSolution`. -/
theorem HasUniqueTimeDepMFGSolution_def (S : Set ((ℝ → X → ℝ) × (ℝ → X → ℝ)))
    (V : ℝ → X → EuclideanSpace ℝ (Fin N_v)) (φ_term μ_init : X → ℝ) :
    HasUniqueTimeDepMFGSolution Ω T P1_op P2_op B_op S V φ_term μ_init =
      (∃! sol : (ℝ → X → ℝ) × (ℝ → X → ℝ),
        sol ∈ S ∧ SolvesTimeDepMFG Ω T P1_op P2_op B_op φ_term μ_init sol.1 sol.2 V) := by rfl

end ContinuousSystem

/-- Uniform temporal step size `\Delta t = T / N_T` on `[0, T]`. -/
def timeGridStep (T : ℝ) (N_T : ℕ) : ℝ := T / (N_T : ℝ)

/-- Definitional equation for `timeGridStep`. -/
theorem timeGridStep_def (T : ℝ) (N_T : ℕ) : timeGridStep T N_T = T / (N_T : ℝ) := by rfl

/-- Strict positivity of `timeGridStep T N_T` when `0 < T` and `0 < N_T`. -/
theorem timeGridStep_pos {T : ℝ} {N_T : ℕ} (hT : 0 < T) (hN : 0 < N_T) :
    0 < timeGridStep T N_T := div_pos hT (Nat.cast_pos.mpr hN)

/-- Equidistant temporal grid point `t_k = k \Delta t` for `k \in \{0, \dots, N_T\}`. -/
def timeGridPoint (T : ℝ) (N_T : ℕ) (k : Fin (N_T + 1)) : ℝ := (k : ℝ) * timeGridStep T N_T

/-- Definitional equation for `timeGridPoint`. -/
theorem timeGridPoint_def (T : ℝ) (N_T : ℕ) (k : Fin (N_T + 1)) :
    timeGridPoint T N_T k = (k : ℝ) * timeGridStep T N_T := by rfl

@[simp]
theorem timeGridPoint_zero (T : ℝ) (N_T : ℕ) : timeGridPoint T N_T 0 = 0 := by
  simp [timeGridPoint_def]

@[simp]
theorem timeGridPoint_last (T : ℝ) {N_T : ℕ} (hN : 0 < N_T) :
    timeGridPoint T N_T (Fin.last N_T) = T := by
  rw [timeGridPoint_def, timeGridStep_def, Fin.val_last]
  exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')

theorem timeGridPoint_succ_sub_castSucc (T : ℝ) (N_T : ℕ) (k : Fin N_T) :
    timeGridPoint T N_T k.succ - timeGridPoint T N_T k.castSucc = timeGridStep T N_T := by
  simp only [timeGridPoint_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

section DiscretizedSystem

variable {X : Type*} [TopologicalSpace X] {N_v dB N_T : ℕ} (Ω : Set X) (T : ℝ)
  (P1_sp P2_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → ℝ)
  (B_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
  (φ_term μ_init : X → ℝ)
  (u m : Fin (N_T + 1) → X → ℝ) (V : Fin (N_T + 1) → X → EuclideanSpace ℝ (Fin N_v))

/-- Mixed forward-backward time-discretized MFG system on `Ω ⊆ X` with spatial operators
`P1_sp`, `P2_sp`, `B_sp`, terminal cost `φ_term`, and initial density `μ_init`. -/
def SolvesTimeDiscretizedMFG : Prop :=
  let Δt := timeGridStep T N_T
  0 < T ∧ 0 < N_T ∧
  (∀ (k : Fin N_T), ∀ x ∈ interior Ω,
    -(u k.succ x - u k.castSucc x) / Δt + P1_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
  (∀ (k : Fin N_T), ∀ x ∈ interior Ω,
    (m k.succ x - m k.castSucc x) / Δt + P2_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
  (∀ (k : Fin N_T), ∀ x ∈ frontier Ω, B_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
  (∀ x ∈ closure Ω, u (Fin.last N_T) x = φ_term x ∧ m 0 x = μ_init x)

/-- Definitional equation for `SolvesTimeDiscretizedMFG`. -/
theorem SolvesTimeDiscretizedMFG_def :
    SolvesTimeDiscretizedMFG Ω T P1_sp P2_sp B_sp φ_term μ_init u m V = (0 < T ∧ 0 < N_T ∧
      (∀ (k : Fin N_T), ∀ x ∈ interior Ω, -(u k.succ x - u k.castSucc x) / timeGridStep T N_T +
        P1_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
      (∀ (k : Fin N_T), ∀ x ∈ interior Ω, (m k.succ x - m k.castSucc x) / timeGridStep T N_T +
        P2_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
      (∀ (k : Fin N_T), ∀ x ∈ frontier Ω, B_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
      (∀ x ∈ closure Ω, u (Fin.last N_T) x = φ_term x ∧ m 0 x = μ_init x)) := by rfl

@[simp]
theorem SolvesTimeDiscretizedMFG_iff :
    SolvesTimeDiscretizedMFG Ω T P1_sp P2_sp B_sp φ_term μ_init u m V ↔ 0 < T ∧ 0 < N_T ∧
      (∀ (k : Fin N_T), ∀ x ∈ interior Ω, -(u k.succ x - u k.castSucc x) / timeGridStep T N_T +
        P1_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
      (∀ (k : Fin N_T), ∀ x ∈ interior Ω, (m k.succ x - m k.castSucc x) / timeGridStep T N_T +
        P2_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
      (∀ (k : Fin N_T), ∀ x ∈ frontier Ω, B_sp (u k.castSucc) (m k.succ) (V k.castSucc) x = 0) ∧
      (∀ x ∈ closure Ω, u (Fin.last N_T) x = φ_term x ∧ m 0 x = μ_init x) := by exact Iff.rfl

end DiscretizedSystem

end TimeDepSystems

/-! ### 2. Time-Sliced RKHS Optimal Recovery and Linear Factorization -/

section TimeDepOptimalRecovery

section TimeDepDataPenalty

variable {N_T N_m : ℕ} {ι_V_obs : Fin (N_T + 1) → Type*} [∀ k, Fintype (ι_V_obs k)]
  (γ_m : Fin (N_T + 1) → ℝ) (m_obs : Fin (N_T + 1) → Fin N_m → ℝ)
  (γ_V : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) (V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ)

/-- Finite-dimensional observation data-misfit penalty summed over all time slices
`k = 0, \dots, N_T`:
`\sum_{k=0}^{N_T} \gamma_k^{-2} |\boldsymbol{\rho}_k^{(2)} - \boldsymbol{m}_k^o|^2`
`+ \sum_{k=0}^{N_T} |\Sigma_k^{-1}(\boldsymbol{v}_k^{(2)} - \boldsymbol{V}_k^o)|^2`. -/
def timeDepDataPenalty (ρ₂ : Fin (N_T + 1) → Fin N_m → ℝ)
    (v₂ : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) : ℝ :=
  ∑ k : Fin (N_T + 1), (γ_m k ^ 2)⁻¹ * ∑ l : Fin N_m, (ρ₂ k l - m_obs k l) ^ 2 +
  ∑ k : Fin (N_T + 1), ∑ p : ι_V_obs k, ((γ_V k p)⁻¹ * (v₂ k p - V_obs k p)) ^ 2

/-- Definitional equation for `timeDepDataPenalty`. -/
theorem timeDepDataPenalty_def (ρ₂ : Fin (N_T + 1) → Fin N_m → ℝ)
    (v₂ : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) :
    timeDepDataPenalty γ_m m_obs γ_V V_obs ρ₂ v₂ =
      ∑ k : Fin (N_T + 1), (γ_m k ^ 2)⁻¹ * ∑ l : Fin N_m, (ρ₂ k l - m_obs k l) ^ 2 +
      ∑ k : Fin (N_T + 1), ∑ p : ι_V_obs k, ((γ_V k p)⁻¹ * (v₂ k p - V_obs k p)) ^ 2 := by rfl

/-- Unconditional nonnegativity of `timeDepDataPenalty`. -/
theorem timeDepDataPenalty_nonneg (ρ₂ : Fin (N_T + 1) → Fin N_m → ℝ)
    (v₂ : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) :
    0 ≤ timeDepDataPenalty γ_m m_obs γ_V V_obs ρ₂ v₂ := by
  rw [timeDepDataPenalty_def]
  exact add_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Continuity of `timeDepDataPenalty` in the finite-dimensional observation variables
`(ρ₂, v₂)`. -/
theorem continuous_timeDepDataPenalty :
    Continuous (fun p : (Fin (N_T + 1) → Fin N_m → ℝ) × ((k : Fin (N_T + 1)) → ι_V_obs k → ℝ) ↦
      timeDepDataPenalty γ_m m_obs γ_V V_obs p.1 p.2) := by
  simp only [timeDepDataPenalty_def]; fun_prop

end TimeDepDataPenalty

/-- Slicewise diagonal Frobenius-norm specialization of the `V`-misfit term for rectangular
observations `[\Psi_k, \boldsymbol{V}_k] - \boldsymbol{V}_k^o` with diagonal noise matrix
`\Sigma_k = \mathrm{diag}(\gamma_{k,1}, \dots, \gamma_{k,N_v})`. -/
theorem sum_timeDep_vecCols_weighted_sq_eq_frobenius {N_T N_v K_v : ℕ}
    (γ_V : Fin (N_T + 1) → Fin N_v → ℝ)
    (A B : Fin (N_T + 1) → Matrix (Fin N_v) (Fin K_v) ℝ) :
    (∑ k : Fin (N_T + 1), ∑ p : Fin K_v × Fin N_v,
        ((γ_V k p.2)⁻¹ * (vecCols (A k) p - vecCols (B k) p)) ^ 2) =
      ∑ k : Fin (N_T + 1), ∑ j : Fin N_v, ∑ i : Fin K_v,
        ((Matrix.diagonal (fun c ↦ (γ_V k c)⁻¹) * (A k - B k)) j i) ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diagonal_mul, vecCols_apply]

section TimeDepOptProblem

variable {X : Type*} {N_T N_v M_Ω M_bd N_m dB : ℕ}
  {U_slice : Fin (N_T + 1) → Type*} {M_slice : Fin (N_T + 1) → Type*}
  {V_slice : Fin (N_T + 1) → Fin N_v → Type*}
  {ι_V_obs : Fin (N_T + 1) → Type*} [∀ k, Fintype (ι_V_obs k)]
  [∀ k, NormedAddCommGroup (U_slice k)]
  [∀ k, NormedAddCommGroup (M_slice k)] [∀ k, InnerProductSpace ℝ (M_slice k)]
  [∀ k j, NormedAddCommGroup (V_slice k j)] [∀ k j, InnerProductSpace ℝ (V_slice k j)]

section OptObjective

variable (φ_m_obs : (k : Fin (N_T + 1)) → Fin N_m → (M_slice k →L[ℝ] ℝ))
  (γ_m : Fin (N_T + 1) → ℝ) (m_obs : Fin (N_T + 1) → Fin N_m → ℝ)
  (φ_V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (γ_V : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) (V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ)
  (u : ∀ k, U_slice k) (m : ∀ k, M_slice k) (V : ∀ k, DiagProductRKHS X (V_slice k))

/-- Objective function of the infinite-dimensional time-dependent MFG optimal recovery problem
over time-sliced RKHS tuples `(u_k, m_k, \boldsymbol{V}_k)_{k=0}^{N_T}`. -/
def timeDepOptObjective : ℝ :=
  ∑ k : Fin (N_T + 1), ‖u k‖ ^ 2 + ∑ k : Fin (N_T + 1), ‖m k‖ ^ 2 +
  ∑ k : Fin (N_T + 1), ‖V k‖ ^ 2 +
  timeDepDataPenalty γ_m m_obs γ_V V_obs
    (fun k ↦ dualEval (M_slice k) (φ_m_obs k) (m k))
    (fun k ↦ dualEval (DiagProductRKHS X (V_slice k)) (φ_V_obs k) (V k))

/-- Definitional equation for `timeDepOptObjective`. -/
theorem timeDepOptObjective_def :
    timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs u m V =
      ∑ k : Fin (N_T + 1), ‖u k‖ ^ 2 + ∑ k : Fin (N_T + 1), ‖m k‖ ^ 2 +
      ∑ k : Fin (N_T + 1), ‖V k‖ ^ 2 +
      timeDepDataPenalty γ_m m_obs γ_V V_obs
        (fun k ↦ dualEval (M_slice k) (φ_m_obs k) (m k))
        (fun k ↦ dualEval (DiagProductRKHS X (V_slice k)) (φ_V_obs k) (V k)) := by rfl

/-- Nonnegativity of `timeDepOptObjective`. -/
theorem timeDepOptObjective_nonneg :
    0 ≤ timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs u m V := by
  rw [timeDepOptObjective_def]
  have hu : 0 ≤ ∑ k : Fin (N_T + 1), ‖u k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm : 0 ≤ ∑ k : Fin (N_T + 1), ‖m k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV : 0 ≤ ∑ k : Fin (N_T + 1), ‖V k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [timeDepDataPenalty_nonneg γ_m m_obs γ_V V_obs
    (fun k ↦ dualEval (M_slice k) (φ_m_obs k) (m k))
    (fun k ↦ dualEval (DiagProductRKHS X (V_slice k)) (φ_V_obs k) (V k))]

end OptObjective

section OptFeasible

variable [∀ k, InnerProductSpace ℝ (U_slice k)] [∀ k, RKHS ℝ (U_slice k) X ℝ]
  [∀ k, RKHS ℝ (M_slice k) X ℝ] [∀ k j, RKHS ℝ (V_slice k j) X ℝ]

section FeasDef

variable (T : ℝ)
  (P1_sp P2_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → ℝ)
  (B_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
  (φ_term μ_init : X → ℝ) (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
  (u : ∀ k, U_slice k) (m : ∀ k, M_slice k) (V : ∀ k, DiagProductRKHS X (V_slice k))

/-- Collocation PDE, boundary, terminal, and initial feasibility constraint for the
time-discretized optimal recovery problem at interior nodes `x_int` and boundary nodes `x_bd`. -/
def IsTimeDepOptFeasible : Prop :=
  let Δt := timeGridStep T N_T
  (∀ (k : Fin N_T) (i : Fin M_Ω), -(u k.succ (x_int i) - u k.castSucc (x_int i)) / Δt +
    P1_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_int i) = 0) ∧
  (∀ (k : Fin N_T) (i : Fin M_Ω), (m k.succ (x_int i) - m k.castSucc (x_int i)) / Δt +
    P2_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_int i) = 0) ∧
  (∀ (k : Fin N_T) (j : Fin M_bd),
    B_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_bd j) = 0) ∧
  (∀ i : Fin M_Ω, u (Fin.last N_T) (x_int i) = φ_term (x_int i) ∧
    m 0 (x_int i) = μ_init (x_int i)) ∧
  (∀ j : Fin M_bd, u (Fin.last N_T) (x_bd j) = φ_term (x_bd j) ∧
    m 0 (x_bd j) = μ_init (x_bd j))

/-- Definitional equation for `IsTimeDepOptFeasible`. -/
theorem IsTimeDepOptFeasible_def :
    IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd u m V =
      ((∀ (k : Fin N_T) (i : Fin M_Ω),
        -(u k.succ (x_int i) - u k.castSucc (x_int i)) / timeGridStep T N_T +
          P1_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_int i) = 0) ∧
      (∀ (k : Fin N_T) (i : Fin M_Ω),
        (m k.succ (x_int i) - m k.castSucc (x_int i)) / timeGridStep T N_T +
          P2_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_int i) = 0) ∧
      (∀ (k : Fin N_T) (j : Fin M_bd),
        B_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_bd j) = 0) ∧
      (∀ i : Fin M_Ω, u (Fin.last N_T) (x_int i) = φ_term (x_int i) ∧
        m 0 (x_int i) = μ_init (x_int i)) ∧
      (∀ j : Fin M_bd, u (Fin.last N_T) (x_bd j) = φ_term (x_bd j) ∧
        m 0 (x_bd j) = μ_init (x_bd j))) := by rfl

@[simp]
theorem IsTimeDepOptFeasible_iff :
    IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd u m V ↔
      (∀ (k : Fin N_T) (i : Fin M_Ω),
        -(u k.succ (x_int i) - u k.castSucc (x_int i)) / timeGridStep T N_T +
          P1_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_int i) = 0) ∧
      (∀ (k : Fin N_T) (i : Fin M_Ω),
        (m k.succ (x_int i) - m k.castSucc (x_int i)) / timeGridStep T N_T +
          P2_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_int i) = 0) ∧
      (∀ (k : Fin N_T) (j : Fin M_bd),
        B_sp (⇑(u k.castSucc)) (⇑(m k.succ)) (⇑(V k.castSucc)) (x_bd j) = 0) ∧
      (∀ i : Fin M_Ω, u (Fin.last N_T) (x_int i) = φ_term (x_int i) ∧
        m 0 (x_int i) = μ_init (x_int i)) ∧
      (∀ j : Fin M_bd, u (Fin.last N_T) (x_bd j) = φ_term (x_bd j) ∧
        m 0 (x_bd j) = μ_init (x_bd j)) := by exact Iff.rfl

end FeasDef

/-- Any solution to `SolvesTimeDiscretizedMFG` on `Ω` whose slices belong to `U_slice`, `M_slice`,
and `DiagProductRKHS X (V_slice k)` satisfies `IsTimeDepOptFeasible` at any interior nodes
`x_int i ∈ interior Ω` and boundary nodes `x_bd j ∈ frontier Ω`. -/
theorem solvesTimeDiscretizedMFG_to_optFeasible [TopologicalSpace X] {Ω : Set X} {T : ℝ}
    {P1_sp P2_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → ℝ}
    {B_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ}
    {φ_term μ_init : X → ℝ} {x_int : Fin M_Ω → X} {x_bd : Fin M_bd → X}
    (hx_int : ∀ i, x_int i ∈ interior Ω) (hx_bd : ∀ j, x_bd j ∈ frontier Ω)
    {u : ∀ k, U_slice k} {m : ∀ k, M_slice k} {V : ∀ k, DiagProductRKHS X (V_slice k)}
    (hsol : SolvesTimeDiscretizedMFG Ω T P1_sp P2_sp B_sp φ_term μ_init
      (fun k ↦ ⇑(u k)) (fun k ↦ ⇑(m k)) (fun k ↦ ⇑(V k))) :
    IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd u m V := by
  rcases hsol with ⟨_, _, hP1, hP2, hB, hterm⟩
  exact ⟨fun k i ↦ hP1 k (x_int i) (hx_int i), fun k i ↦ hP2 k (x_int i) (hx_int i),
    fun k j ↦ hB k (x_bd j) (hx_bd j),
    fun i ↦ hterm (x_int i) (interior_subset.trans subset_closure (hx_int i)),
    fun j ↦ hterm (x_bd j) (frontier_subset_closure (hx_bd j))⟩

end OptFeasible

end TimeDepOptProblem

section TimeDepFactorization

/-- Functional index type for `u_k` in time-sliced optimal recovery:
`(\boldsymbol{\delta}^\Omega, \boldsymbol{\delta}^{\partial\Omega},`
`\widetilde{\boldsymbol{\phi}}_k^u)`. -/
abbrev TdIdxU (M_Ω M_bd k_uOm k_uBd : ℕ) : Type :=
  (Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))

/-- Functional index type for `m_k` in time-sliced optimal recovery:
`(\boldsymbol{\delta}^\Omega, \boldsymbol{\delta}^{\partial\Omega}, \boldsymbol{\phi}^o,`
`\widetilde{\boldsymbol{\phi}}_k^m)`. -/
abbrev TdIdxM (M_Ω M_bd N_m k_mOm k_mBd : ℕ) : Type :=
  ((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕ ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))

/-- Functional index type for `\boldsymbol{V}_k` in time-sliced optimal recovery:
`(\widetilde{\boldsymbol{\phi}}_k^{\boldsymbol{V}}, \Psi_k)`. -/
abbrev TdIdxV.{u} (M_Ω M_bd k_VOm k_VBd : ℕ) (ι_k : Type u) : Type u :=
  ((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_k

variable {X : Type*} {N_T N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd dB : ℕ}
  {U_slice : Fin (N_T + 1) → Type*} {M_slice : Fin (N_T + 1) → Type*}
  {V_slice : Fin (N_T + 1) → Fin N_v → Type*} {ι_V_obs : Fin (N_T + 1) → Type*}
  [∀ k, NormedAddCommGroup (U_slice k)] [∀ k, InnerProductSpace ℝ (U_slice k)]
  [∀ k, RKHS ℝ (U_slice k) X ℝ]
  [∀ k, NormedAddCommGroup (M_slice k)] [∀ k, InnerProductSpace ℝ (M_slice k)]
  [∀ k, RKHS ℝ (M_slice k) X ℝ]
  [∀ k j, NormedAddCommGroup (V_slice k j)] [∀ k j, InnerProductSpace ℝ (V_slice k j)]
  [∀ k j, RKHS ℝ (V_slice k j) X ℝ]

section FactorsDef

variable [TopologicalSpace X] (Ω : Set X)
  (P1_sp P2_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → ℝ)
  (B_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
  (L_uOm : (k : Fin (N_T + 1)) → X → Fin k_uOm → (U_slice k →L[ℝ] ℝ))
  (L_uBd : (k : Fin (N_T + 1)) → X → Fin k_uBd → (U_slice k →L[ℝ] ℝ))
  (L_mOm : (k : Fin (N_T + 1)) → X → Fin k_mOm → (M_slice k →L[ℝ] ℝ))
  (L_mBd : (k : Fin (N_T + 1)) → X → Fin k_mBd → (M_slice k →L[ℝ] ℝ))
  (L_VOm : (k : Fin (N_T + 1)) → X → Fin k_VOm → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (L_VBd : (k : Fin (N_T + 1)) → X → Fin k_VBd → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (P1_red P2_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → (Fin k_VOm → ℝ) → ℝ)
  (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))

/-- Linear-operator factorization predicate for the spatial operators `P1_sp`, `P2_sp`, `B_sp`
across every time slice `k : Fin (N_T + 1)`. -/
def FactorsTimeDepViaLinearOps : Prop :=
  Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × (Fin k_VOm → ℝ) ↦
    P1_red p.1 p.2.1 p.2.2) ∧
  Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × (Fin k_VOm → ℝ) ↦
    P2_red p.1 p.2.1 p.2.2) ∧
  Continuous (fun p : (Fin k_uBd → ℝ) × (Fin k_mBd → ℝ) × (Fin k_VBd → ℝ) ↦
    B_red p.1 p.2.1 p.2.2) ∧
  (∀ (ku km kV : Fin (N_T + 1)) (u : U_slice ku) (m : M_slice km)
      (V : DiagProductRKHS X (V_slice kV)), ∀ x ∈ interior Ω,
    P1_sp (⇑u) (⇑m) (⇑V) x =
      P1_red (fun a ↦ L_uOm ku x a u) (fun a ↦ L_mOm km x a m) (fun a ↦ L_VOm kV x a V)) ∧
  (∀ (ku km kV : Fin (N_T + 1)) (u : U_slice ku) (m : M_slice km)
      (V : DiagProductRKHS X (V_slice kV)), ∀ x ∈ interior Ω,
    P2_sp (⇑u) (⇑m) (⇑V) x =
      P2_red (fun a ↦ L_uOm ku x a u) (fun a ↦ L_mOm km x a m) (fun a ↦ L_VOm kV x a V)) ∧
  (∀ (ku km kV : Fin (N_T + 1)) (u : U_slice ku) (m : M_slice km)
      (V : DiagProductRKHS X (V_slice kV)), ∀ x ∈ frontier Ω,
    B_sp (⇑u) (⇑m) (⇑V) x =
      B_red (fun a ↦ L_uBd ku x a u) (fun a ↦ L_mBd km x a m) (fun a ↦ L_VBd kV x a V))

/-- Definitional equation for `FactorsTimeDepViaLinearOps`. -/
theorem FactorsTimeDepViaLinearOps_def :
    FactorsTimeDepViaLinearOps Ω P1_sp P2_sp B_sp L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
        P1_red P2_red B_red =
      (Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × (Fin k_VOm → ℝ) ↦
        P1_red p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × (Fin k_VOm → ℝ) ↦
        P2_red p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : (Fin k_uBd → ℝ) × (Fin k_mBd → ℝ) × (Fin k_VBd → ℝ) ↦
        B_red p.1 p.2.1 p.2.2) ∧
      (∀ (ku km kV : Fin (N_T + 1)) (u : U_slice ku) (m : M_slice km)
          (V : DiagProductRKHS X (V_slice kV)), ∀ x ∈ interior Ω,
        P1_sp (⇑u) (⇑m) (⇑V) x =
          P1_red (fun a ↦ L_uOm ku x a u) (fun a ↦ L_mOm km x a m) (fun a ↦ L_VOm kV x a V)) ∧
      (∀ (ku km kV : Fin (N_T + 1)) (u : U_slice ku) (m : M_slice km)
          (V : DiagProductRKHS X (V_slice kV)), ∀ x ∈ interior Ω,
        P2_sp (⇑u) (⇑m) (⇑V) x =
          P2_red (fun a ↦ L_uOm ku x a u) (fun a ↦ L_mOm km x a m) (fun a ↦ L_VOm kV x a V)) ∧
      (∀ (ku km kV : Fin (N_T + 1)) (u : U_slice ku) (m : M_slice km)
          (V : DiagProductRKHS X (V_slice kV)), ∀ x ∈ frontier Ω,
        B_sp (⇑u) (⇑m) (⇑V) x =
          B_red (fun a ↦ L_uBd ku x a u) (fun a ↦ L_mBd km x a m) (fun a ↦ L_VBd kV x a V))) := by
  rfl

end FactorsDef

section PhiUDefs

variable (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
  (L_uOm : (k : Fin (N_T + 1)) → X → Fin k_uOm → (U_slice k →L[ℝ] ℝ))
  (L_uBd : (k : Fin (N_T + 1)) → X → Fin k_uBd → (U_slice k →L[ℝ] ℝ)) (k : Fin (N_T + 1))

/-- Combined functional vector `\boldsymbol{\phi}_{u,k} = (\boldsymbol{\delta}^\Omega,`
`\boldsymbol{\delta}^{\partial\Omega}, \widetilde{\boldsymbol{\phi}}_k^u)` on `U_slice k`. -/
def timeDepPhiU : TdIdxU M_Ω M_bd k_uOm k_uBd → (U_slice k →L[ℝ] ℝ) :=
  Sum.elim (Sum.elim (fun i ↦ RKHS.eval (U_slice k) (x_int i))
      (fun j ↦ RKHS.eval (U_slice k) (x_bd j)))
    (Sum.elim (fun p ↦ L_uOm k (x_int p.1) p.2) (fun p ↦ L_uBd k (x_bd p.1) p.2))

/-- Definitional equation for `timeDepPhiU`. -/
theorem timeDepPhiU_def :
    timeDepPhiU x_int x_bd L_uOm L_uBd k =
      Sum.elim (Sum.elim (fun i ↦ RKHS.eval (U_slice k) (x_int i))
          (fun j ↦ RKHS.eval (U_slice k) (x_bd j)))
        (Sum.elim (fun p ↦ L_uOm k (x_int p.1) p.2) (fun p ↦ L_uBd k (x_bd p.1) p.2)) := by rfl

end PhiUDefs

section PhiMDefs

variable (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
  (φ_m_obs : (k : Fin (N_T + 1)) → Fin N_m → (M_slice k →L[ℝ] ℝ))
  (L_mOm : (k : Fin (N_T + 1)) → X → Fin k_mOm → (M_slice k →L[ℝ] ℝ))
  (L_mBd : (k : Fin (N_T + 1)) → X → Fin k_mBd → (M_slice k →L[ℝ] ℝ)) (k : Fin (N_T + 1))

/-- Combined functional vector `\boldsymbol{\phi}_{m,k} = (\boldsymbol{\delta}^\Omega,`
`\boldsymbol{\delta}^{\partial\Omega}, \boldsymbol{\phi}^o, \widetilde{\boldsymbol{\phi}}_k^m)`
on `M_slice k`. -/
def timeDepPhiM : TdIdxM M_Ω M_bd N_m k_mOm k_mBd → (M_slice k →L[ℝ] ℝ) :=
  Sum.elim (Sum.elim (Sum.elim (fun i ↦ RKHS.eval (M_slice k) (x_int i))
        (fun j ↦ RKHS.eval (M_slice k) (x_bd j))) (φ_m_obs k))
    (Sum.elim (fun p ↦ L_mOm k (x_int p.1) p.2) (fun p ↦ L_mBd k (x_bd p.1) p.2))

/-- Definitional equation for `timeDepPhiM`. -/
theorem timeDepPhiM_def :
    timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k =
      Sum.elim (Sum.elim (Sum.elim (fun i ↦ RKHS.eval (M_slice k) (x_int i))
            (fun j ↦ RKHS.eval (M_slice k) (x_bd j))) (φ_m_obs k))
        (Sum.elim (fun p ↦ L_mOm k (x_int p.1) p.2) (fun p ↦ L_mBd k (x_bd p.1) p.2)) := by rfl

end PhiMDefs

section PhiVDefs

variable (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
  (L_VOm : (k : Fin (N_T + 1)) → X → Fin k_VOm → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (L_VBd : (k : Fin (N_T + 1)) → X → Fin k_VBd → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (φ_V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (k : Fin (N_T + 1))

omit [∀ k j, RKHS ℝ (V_slice k j) X ℝ] in
/-- Combined functional vector `\boldsymbol{\phi}_{\boldsymbol{V}, k} =`
`(\widetilde{\boldsymbol{\phi}}_k^{\boldsymbol{V}}, \Psi_k)` on
`DiagProductRKHS X (V_slice k)`. -/
def timeDepPhiV :
    TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ) :=
  Sum.elim (Sum.elim (fun p ↦ L_VOm k (x_int p.1) p.2) (fun p ↦ L_VBd k (x_bd p.1) p.2))
    (φ_V_obs k)

omit [∀ k j, RKHS ℝ (V_slice k j) X ℝ] in
/-- Definitional equation for `timeDepPhiV`. -/
theorem timeDepPhiV_def :
    timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k =
      Sum.elim (Sum.elim (fun p ↦ L_VOm k (x_int p.1) p.2) (fun p ↦ L_VBd k (x_bd p.1) p.2))
        (φ_V_obs k) := by rfl

end PhiVDefs

/-- Extract interior point evaluations `z_k^{(1),\Omega}` from `z_k`. -/
def tdZ1Om (z_k : TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ) : Fin M_Ω → ℝ := fun i ↦ z_k (.inl (.inl i))

/-- Extract boundary point evaluations `z_k^{(1),\partial\Omega}` from `z_k`. -/
def tdZ1Bd (z_k : TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ) : Fin M_bd → ℝ := fun j ↦ z_k (.inl (.inr j))

/-- Extract differential-operator latent coordinates `z_k^{(2)}` from `z_k`. -/
def tdZ2 (z_k : TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ) :
    (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ := fun p ↦ z_k (.inr p)

/-- Extract interior point evaluations `\rho_k^{(1),\Omega}` from `\rho_k`. -/
def tdRho1Om (ρ_k : TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ) : Fin M_Ω → ℝ :=
  fun i ↦ ρ_k (.inl (.inl (.inl i)))

/-- Extract boundary point evaluations `\rho_k^{(1),\partial\Omega}` from `\rho_k`. -/
def tdRho1Bd (ρ_k : TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ) : Fin M_bd → ℝ :=
  fun j ↦ ρ_k (.inl (.inl (.inr j)))

/-- Extract observation latent coordinates `\rho_k^{(2)}` from `\rho_k`. -/
def tdRho2 (ρ_k : TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ) : Fin N_m → ℝ := fun l ↦ ρ_k (.inl (.inr l))

/-- Extract differential-operator latent coordinates `\rho_k^{(3)}` from `\rho_k`. -/
def tdRho3 (ρ_k : TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ) :
    (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ := fun p ↦ ρ_k (.inr p)

/-- Extract differential-operator latent coordinates `v_k^{(1)}` from `v_k`. -/
def tdV1 {ι_k : Type*} (v_k : TdIdxV M_Ω M_bd k_VOm k_VBd ι_k → ℝ) :
    (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ := fun p ↦ v_k (.inl p)

/-- Extract observation latent coordinates `v_k^{(2)}` from `v_k`. -/
def tdV2 {ι_k : Type*} (v_k : TdIdxV M_Ω M_bd k_VOm k_VBd ι_k → ℝ) : ι_k → ℝ := fun p ↦ v_k (.inr p)

section DualEvalProjs

variable (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
  (L_uOm : (k : Fin (N_T + 1)) → X → Fin k_uOm → (U_slice k →L[ℝ] ℝ))
  (L_uBd : (k : Fin (N_T + 1)) → X → Fin k_uBd → (U_slice k →L[ℝ] ℝ))
  (φ_m_obs : (k : Fin (N_T + 1)) → Fin N_m → (M_slice k →L[ℝ] ℝ))
  (L_mOm : (k : Fin (N_T + 1)) → X → Fin k_mOm → (M_slice k →L[ℝ] ℝ))
  (L_mBd : (k : Fin (N_T + 1)) → X → Fin k_mBd → (M_slice k →L[ℝ] ℝ))
  (L_VOm : (k : Fin (N_T + 1)) → X → Fin k_VOm → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (L_VBd : (k : Fin (N_T + 1)) → X → Fin k_VBd → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (φ_V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (k : Fin (N_T + 1)) (u_k : U_slice k) (m_k : M_slice k) (V_k : DiagProductRKHS X (V_slice k))

@[simp] theorem tdZ1Om_dualEval :
    tdZ1Om (dualEval (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) u_k) =
      fun i ↦ u_k (x_int i) := by ext i; simp [tdZ1Om, timeDepPhiU]

@[simp] theorem tdZ1Bd_dualEval :
    tdZ1Bd (dualEval (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) u_k) =
      fun j ↦ u_k (x_bd j) := by ext j; simp [tdZ1Bd, timeDepPhiU]

@[simp] theorem tdZ2_dualEval_inl (i : Fin M_Ω) (a : Fin k_uOm) :
    tdZ2 (dualEval (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) u_k) (.inl (i, a)) =
      L_uOm k (x_int i) a u_k := by simp [tdZ2, timeDepPhiU]

@[simp] theorem tdZ2_dualEval_inr (j : Fin M_bd) (a : Fin k_uBd) :
    tdZ2 (dualEval (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) u_k) (.inr (j, a)) =
      L_uBd k (x_bd j) a u_k := by simp [tdZ2, timeDepPhiU]

@[simp] theorem tdRho1Om_dualEval :
    tdRho1Om (dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) m_k) =
      fun i ↦ m_k (x_int i) := by ext i; simp [tdRho1Om, timeDepPhiM]

@[simp] theorem tdRho1Bd_dualEval :
    tdRho1Bd (dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) m_k) =
      fun j ↦ m_k (x_bd j) := by ext j; simp [tdRho1Bd, timeDepPhiM]

@[simp] theorem tdRho2_dualEval :
    tdRho2 (dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) m_k) =
      dualEval (M_slice k) (φ_m_obs k) m_k := by ext l; simp [tdRho2, timeDepPhiM]

@[simp] theorem tdRho3_dualEval_inl (i : Fin M_Ω) (a : Fin k_mOm) :
    tdRho3 (dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) m_k)
      (.inl (i, a)) = L_mOm k (x_int i) a m_k := by simp [tdRho3, timeDepPhiM]

@[simp] theorem tdRho3_dualEval_inr (j : Fin M_bd) (a : Fin k_mBd) :
    tdRho3 (dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) m_k)
      (.inr (j, a)) = L_mBd k (x_bd j) a m_k := by simp [tdRho3, timeDepPhiM]

omit [∀ k j, RKHS ℝ (V_slice k j) X ℝ] in
@[simp] theorem tdV1_dualEval_inl (i : Fin M_Ω) (a : Fin k_VOm) :
    tdV1 (dualEval (DiagProductRKHS X (V_slice k))
      (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) V_k) (.inl (i, a)) =
      L_VOm k (x_int i) a V_k := by simp [tdV1, timeDepPhiV]

omit [∀ k j, RKHS ℝ (V_slice k j) X ℝ] in
@[simp] theorem tdV1_dualEval_inr (j : Fin M_bd) (a : Fin k_VBd) :
    tdV1 (dualEval (DiagProductRKHS X (V_slice k))
      (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) V_k) (.inr (j, a)) =
      L_VBd k (x_bd j) a V_k := by simp [tdV1, timeDepPhiV]

omit [∀ k j, RKHS ℝ (V_slice k j) X ℝ] in
@[simp] theorem tdV2_dualEval :
    tdV2 (dualEval (DiagProductRKHS X (V_slice k))
      (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) V_k) =
      dualEval (DiagProductRKHS X (V_slice k)) (φ_V_obs k) V_k := by
  ext p; simp [tdV2, timeDepPhiV]

end DualEvalProjs

section NonlinearGDefs

variable (T : ℝ)
  (P1_red P2_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → (Fin k_VOm → ℝ) → ℝ)
  (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
  (φ_term μ_init : X → ℝ) (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
  (z : Fin (N_T + 1) → TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ)
  (ρ : Fin (N_T + 1) → TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ)
  (v : (k : Fin (N_T + 1)) → TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → ℝ)

/-- Nonlinear collocation residual map for the time-discretized optimal recovery problem. -/
def timeDepNonlinearG :
    (Fin N_T → Fin M_Ω → ℝ) × (Fin N_T → Fin M_Ω → ℝ) × (Fin N_T → Fin M_bd → Fin dB → ℝ) ×
      ((Fin M_Ω → ℝ) × (Fin M_Ω → ℝ)) × ((Fin M_bd → ℝ) × (Fin M_bd → ℝ)) :=
  let Δt := timeGridStep T N_T
  (fun k i ↦ -(tdZ1Om (z k.succ) i - tdZ1Om (z k.castSucc) i) / Δt +
      P1_red (fun a ↦ tdZ2 (z k.castSucc) (Sum.inl (i, a)))
        (fun a ↦ tdRho3 (ρ k.succ) (Sum.inl (i, a)))
        (fun a ↦ tdV1 (v k.castSucc) (Sum.inl (i, a))),
   fun k i ↦ (tdRho1Om (ρ k.succ) i - tdRho1Om (ρ k.castSucc) i) / Δt +
      P2_red (fun a ↦ tdZ2 (z k.castSucc) (Sum.inl (i, a)))
        (fun a ↦ tdRho3 (ρ k.succ) (Sum.inl (i, a)))
        (fun a ↦ tdV1 (v k.castSucc) (Sum.inl (i, a))),
   fun k j ↦ B_red (fun a ↦ tdZ2 (z k.castSucc) (Sum.inr (j, a)))
      (fun a ↦ tdRho3 (ρ k.succ) (Sum.inr (j, a)))
      (fun a ↦ tdV1 (v k.castSucc) (Sum.inr (j, a))),
   (fun i ↦ tdZ1Om (z (Fin.last N_T)) i - φ_term (x_int i),
    fun i ↦ tdRho1Om (ρ 0) i - μ_init (x_int i)),
   (fun j ↦ tdZ1Bd (z (Fin.last N_T)) j - φ_term (x_bd j),
    fun j ↦ tdRho1Bd (ρ 0) j - μ_init (x_bd j)))

/-- Definitional equation for `timeDepNonlinearG`. -/
theorem timeDepNonlinearG_def :
    timeDepNonlinearG T P1_red P2_red B_red φ_term μ_init x_int x_bd z ρ v =
      (fun k i ↦ -(tdZ1Om (z k.succ) i - tdZ1Om (z k.castSucc) i) / timeGridStep T N_T +
          P1_red (fun a ↦ tdZ2 (z k.castSucc) (Sum.inl (i, a)))
            (fun a ↦ tdRho3 (ρ k.succ) (Sum.inl (i, a)))
            (fun a ↦ tdV1 (v k.castSucc) (Sum.inl (i, a))),
       fun k i ↦ (tdRho1Om (ρ k.succ) i - tdRho1Om (ρ k.castSucc) i) / timeGridStep T N_T +
          P2_red (fun a ↦ tdZ2 (z k.castSucc) (Sum.inl (i, a)))
            (fun a ↦ tdRho3 (ρ k.succ) (Sum.inl (i, a)))
            (fun a ↦ tdV1 (v k.castSucc) (Sum.inl (i, a))),
       fun k j ↦ B_red (fun a ↦ tdZ2 (z k.castSucc) (Sum.inr (j, a)))
          (fun a ↦ tdRho3 (ρ k.succ) (Sum.inr (j, a)))
          (fun a ↦ tdV1 (v k.castSucc) (Sum.inr (j, a))),
       (fun i ↦ tdZ1Om (z (Fin.last N_T)) i - φ_term (x_int i),
        fun i ↦ tdRho1Om (ρ 0) i - μ_init (x_int i)),
       (fun j ↦ tdZ1Bd (z (Fin.last N_T)) j - φ_term (x_bd j),
        fun j ↦ tdRho1Bd (ρ 0) j - μ_init (x_bd j))) := by rfl

/-- Compact latent collocation feasibility
`G_{\mathrm{TD}}(\boldsymbol{z}, \boldsymbol{\rho}, \boldsymbol{v}) = 0`. -/
def IsTimeDepCptFeasible : Prop :=
  timeDepNonlinearG T P1_red P2_red B_red φ_term μ_init x_int x_bd z ρ v = 0

/-- Definitional equation for `IsTimeDepCptFeasible`. -/
theorem IsTimeDepCptFeasible_def :
    IsTimeDepCptFeasible T P1_red P2_red B_red φ_term μ_init x_int x_bd z ρ v =
      (timeDepNonlinearG T P1_red P2_red B_red φ_term μ_init x_int x_bd z ρ v = 0) := by rfl

end NonlinearGDefs

section NonlinearGCont

variable (T : ℝ)
  {P1_red P2_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → (Fin k_VOm → ℝ) → ℝ}
  {B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)}
  (hP1 : Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × (Fin k_VOm → ℝ) ↦
    P1_red p.1 p.2.1 p.2.2))
  (hP2 : Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × (Fin k_VOm → ℝ) ↦
    P2_red p.1 p.2.1 p.2.2))
  (hB : Continuous (fun p : (Fin k_uBd → ℝ) × (Fin k_mBd → ℝ) × (Fin k_VBd → ℝ) ↦
    B_red p.1 p.2.1 p.2.2))
  (φ_term μ_init : X → ℝ) (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)

include hP1 hP2 hB

/-- Continuity of `timeDepNonlinearG` from continuity of `P1_red`, `P2_red`, and `B_red`. -/
theorem continuous_timeDepNonlinearG :
    Continuous (fun p :
        (Fin (N_T + 1) → TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ) ×
        (Fin (N_T + 1) → TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ) ×
        ((k : Fin (N_T + 1)) → TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → ℝ) ↦
      timeDepNonlinearG (N_T := N_T) (k_uOm := k_uOm) (k_uBd := k_uBd) (k_mOm := k_mOm)
        (k_mBd := k_mBd) (k_VOm := k_VOm) (k_VBd := k_VBd) (dB := dB) (ι_V_obs := ι_V_obs)
        T P1_red P2_red B_red φ_term μ_init x_int x_bd p.1 p.2.1 p.2.2) := by
  simp only [timeDepNonlinearG_def, tdZ1Om, tdZ1Bd, tdZ2, tdRho1Om, tdRho1Bd, tdRho3, tdV1]
  refine Continuous.prodMk ?_
    (Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)))
  · refine continuous_pi fun _ ↦ continuous_pi fun _ ↦ Continuous.add (by fun_prop) ?_
    refine hP1.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) <;>
      exact continuous_pi fun _ ↦ by fun_prop
  · refine continuous_pi fun _ ↦ continuous_pi fun _ ↦ Continuous.add (by fun_prop) ?_
    refine hP2.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) <;>
      exact continuous_pi fun _ ↦ by fun_prop
  · refine continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_
    refine hB.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) <;>
      exact continuous_pi fun _ ↦ by fun_prop
  · exact Continuous.prodMk (continuous_pi fun _ ↦ by fun_prop) (continuous_pi fun _ ↦ by fun_prop)
  · exact Continuous.prodMk (continuous_pi fun _ ↦ by fun_prop) (continuous_pi fun _ ↦ by fun_prop)

/-- Closedness of the compact latent feasible set when `P1_red`, `P2_red`, and `B_red` are
continuous. -/
theorem isClosed_isTimeDepCptFeasible :
    IsClosed {p :
        (Fin (N_T + 1) → TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ) ×
        (Fin (N_T + 1) → TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ) ×
        ((k : Fin (N_T + 1)) → TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → ℝ) |
      IsTimeDepCptFeasible (N_T := N_T) (k_uOm := k_uOm) (k_uBd := k_uBd) (k_mOm := k_mOm)
        (k_mBd := k_mBd) (k_VOm := k_VOm) (k_VBd := k_VBd) (dB := dB) (ι_V_obs := ι_V_obs)
        T P1_red P2_red B_red φ_term μ_init x_int x_bd p.1 p.2.1 p.2.2} :=
  isClosed_singleton.preimage
    (continuous_timeDepNonlinearG (N_T := N_T) (k_uOm := k_uOm) (k_uBd := k_uBd)
      (k_mOm := k_mOm) (k_mBd := k_mBd) (k_VOm := k_VOm) (k_VBd := k_VBd) (dB := dB)
      (ι_V_obs := ι_V_obs) T hP1 hP2 hB φ_term μ_init x_int x_bd)

end NonlinearGCont

/-- Exact equivalence between `IsTimeDepOptFeasible` and compact `IsTimeDepCptFeasible`
under `FactorsTimeDepViaLinearOps`. -/
theorem isTimeDepOptFeasible_iff_cpt [TopologicalSpace X] {Ω : Set X} {T : ℝ}
    {P1_sp P2_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → ℝ}
    {B_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ}
    {L_uOm : (k : Fin (N_T + 1)) → X → Fin k_uOm → (U_slice k →L[ℝ] ℝ)}
    {L_uBd : (k : Fin (N_T + 1)) → X → Fin k_uBd → (U_slice k →L[ℝ] ℝ)}
    {L_mOm : (k : Fin (N_T + 1)) → X → Fin k_mOm → (M_slice k →L[ℝ] ℝ)}
    {L_mBd : (k : Fin (N_T + 1)) → X → Fin k_mBd → (M_slice k →L[ℝ] ℝ)}
    {L_VOm : (k : Fin (N_T + 1)) → X → Fin k_VOm → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ)}
    {L_VBd : (k : Fin (N_T + 1)) → X → Fin k_VBd → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ)}
    {P1_red P2_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → (Fin k_VOm → ℝ) → ℝ}
    {B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)}
    (hfac : FactorsTimeDepViaLinearOps Ω P1_sp P2_sp B_sp L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
      P1_red P2_red B_red)
    (φ_term μ_init : X → ℝ) {x_int : Fin M_Ω → X} {x_bd : Fin M_bd → X}
    (hx_int : ∀ i, x_int i ∈ interior Ω) (hx_bd : ∀ j, x_bd j ∈ frontier Ω)
    (φ_m_obs : (k : Fin (N_T + 1)) → Fin N_m → (M_slice k →L[ℝ] ℝ))
    (φ_V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
    (u : ∀ k, U_slice k) (m : ∀ k, M_slice k) (V : ∀ k, DiagProductRKHS X (V_slice k)) :
    IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd u m V ↔
      IsTimeDepCptFeasible T P1_red P2_red B_red φ_term μ_init x_int x_bd
        (fun k ↦ dualEval (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) (u k))
        (fun k ↦ dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) (m k))
        (fun k ↦ dualEval (DiagProductRKHS X (V_slice k))
          (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) (V k)) := by
  rw [IsTimeDepOptFeasible_iff, IsTimeDepCptFeasible_def, timeDepNonlinearG_def]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply,
    sub_eq_zero, tdZ1Om_dualEval, tdZ1Bd_dualEval, tdZ2_dualEval_inl, tdZ2_dualEval_inr,
    tdRho1Om_dualEval, tdRho1Bd_dualEval, tdRho3_dualEval_inl, tdRho3_dualEval_inr,
    tdV1_dualEval_inl, tdV1_dualEval_inr]
  rcases hfac with ⟨_, _, _, hP1, hP2, hB⟩
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨fun k i ↦ by
          simpa [hP1 k.castSucc k.succ k.castSucc _ _ _ _ (hx_int i)] using h1 k i,
        fun k i ↦ by
          simpa [hP2 k.castSucc k.succ k.castSucc _ _ _ _ (hx_int i)] using h2 k i,
        fun k j b ↦ by
          simpa [hB k.castSucc k.succ k.castSucc _ _ _ _ (hx_bd j)] using h3 k j b,
        ⟨fun i ↦ (h4 i).1, fun i ↦ (h4 i).2⟩, ⟨fun j ↦ (h5 j).1, fun j ↦ (h5 j).2⟩⟩,
    fun ⟨h1, h2, h3, ⟨h4a, h4b⟩, ⟨h5a, h5b⟩⟩ ↦
      ⟨fun k i ↦ by
          simpa [hP1 k.castSucc k.succ k.castSucc _ _ _ _ (hx_int i)] using h1 k i,
        fun k i ↦ by
          simpa [hP2 k.castSucc k.succ k.castSucc _ _ _ _ (hx_int i)] using h2 k i,
        fun k j b ↦ by
          simpa [hB k.castSucc k.succ k.castSucc _ _ _ _ (hx_bd j)] using h3 k j b,
        fun i ↦ ⟨h4a i, h4b i⟩, fun j ↦ ⟨h5a j, h5b j⟩⟩⟩

end TimeDepFactorization

section TimeDepFiniteDimReformulation

variable {X : Type*} {N_T N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd : ℕ}
  {U_slice : Fin (N_T + 1) → Type*} {M_slice : Fin (N_T + 1) → Type*}
  {V_slice : Fin (N_T + 1) → Fin N_v → Type*} {ι_V_obs : Fin (N_T + 1) → Type*}
  [∀ k, Fintype (ι_V_obs k)] [∀ k, DecidableEq (ι_V_obs k)]
  [∀ k, NormedAddCommGroup (U_slice k)] [∀ k, InnerProductSpace ℝ (U_slice k)]
  [∀ k, CompleteSpace (U_slice k)] [∀ k, RKHS ℝ (U_slice k) X ℝ]
  [∀ k, NormedAddCommGroup (M_slice k)] [∀ k, InnerProductSpace ℝ (M_slice k)]
  [∀ k, CompleteSpace (M_slice k)] [∀ k, RKHS ℝ (M_slice k) X ℝ]
  [∀ k j, NormedAddCommGroup (V_slice k j)] [∀ k j, InnerProductSpace ℝ (V_slice k j)]
  [∀ k j, CompleteSpace (V_slice k j)]
  (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
  (φ_m_obs : (k : Fin (N_T + 1)) → Fin N_m → (M_slice k →L[ℝ] ℝ))
  (L_uOm : (k : Fin (N_T + 1)) → X → Fin k_uOm → (U_slice k →L[ℝ] ℝ))
  (L_uBd : (k : Fin (N_T + 1)) → X → Fin k_uBd → (U_slice k →L[ℝ] ℝ))
  (L_mOm : (k : Fin (N_T + 1)) → X → Fin k_mOm → (M_slice k →L[ℝ] ℝ))
  (L_mBd : (k : Fin (N_T + 1)) → X → Fin k_mBd → (M_slice k →L[ℝ] ℝ))
  (L_VOm : (k : Fin (N_T + 1)) → X → Fin k_VOm → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (L_VBd : (k : Fin (N_T + 1)) → X → Fin k_VBd → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (φ_V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))

section FinObjDefs

variable (γ_m : Fin (N_T + 1) → ℝ) (m_obs : Fin (N_T + 1) → Fin N_m → ℝ)
  (γ_V : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) (V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ)
  (z : Fin (N_T + 1) → TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ)
  (ρ : Fin (N_T + 1) → TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ)
  (v : (k : Fin (N_T + 1)) → TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → ℝ)

/-- Finite-dimensional Gram-matrix objective function summed over `k = 0, \dots, N_T`. -/
def timeDepFinObjective : ℝ :=
  ∑ k : Fin (N_T + 1),
    z k ⬝ᵥ ((dualGram (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k))⁻¹ *ᵥ z k) +
  ∑ k : Fin (N_T + 1),
    ρ k ⬝ᵥ ((dualGram (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k))⁻¹ *ᵥ ρ k) +
  ∑ k : Fin (N_T + 1),
    v k ⬝ᵥ ((dualGram (DiagProductRKHS X (V_slice k))
      (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k))⁻¹ *ᵥ v k) +
  timeDepDataPenalty γ_m m_obs γ_V V_obs (fun k ↦ tdRho2 (ρ k)) (fun k ↦ tdV2 (v k))

/-- Definitional equation for `timeDepFinObjective`. -/
theorem timeDepFinObjective_def :
    timeDepFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ_m m_obs γ_V V_obs z ρ v =
      ∑ k : Fin (N_T + 1),
        z k ⬝ᵥ ((dualGram (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k))⁻¹ *ᵥ z k) +
      ∑ k : Fin (N_T + 1),
        ρ k ⬝ᵥ ((dualGram (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k))⁻¹ *ᵥ ρ k) +
      ∑ k : Fin (N_T + 1),
        v k ⬝ᵥ ((dualGram (DiagProductRKHS X (V_slice k))
          (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k))⁻¹ *ᵥ v k) +
      timeDepDataPenalty γ_m m_obs γ_V V_obs (fun k ↦ tdRho2 (ρ k)) (fun k ↦ tdV2 (v k)) := by rfl

end FinObjDefs

/-- Continuity of `timeDepFinObjective` in `(z, ρ, v)`. -/
theorem continuous_timeDepFinObjective
    (γ_m : Fin (N_T + 1) → ℝ) (m_obs : Fin (N_T + 1) → Fin N_m → ℝ)
    (γ_V : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) (V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) :
    Continuous (fun p :
        (Fin (N_T + 1) → TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ) ×
        (Fin (N_T + 1) → TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ) ×
        ((k : Fin (N_T + 1)) → TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → ℝ) ↦
      timeDepFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ_m m_obs γ_V V_obs p.1 p.2.1 p.2.2) := by
  simp only [timeDepFinObjective_def, timeDepDataPenalty_def, tdRho2, tdV2, dotProduct,
    Matrix.mulVec]
  fun_prop

section FinObjEquiv

variable (hGu : ∀ k, (dualGram (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k)).PosDef)
  (hGm : ∀ k, (dualGram (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k)).PosDef)
  (hGV : ∀ k, (dualGram (DiagProductRKHS X (V_slice k))
    (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k)).PosDef)
  (γ_m : Fin (N_T + 1) → ℝ) (m_obs : Fin (N_T + 1) → Fin N_m → ℝ)
  (γ_V : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) (V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ)

include hGu hGm hGV

/-- Exact objective agreement on slicewise representer interpolants `dualInterpolant` under
positive-definite slice Gram matrices. -/
theorem timeDepOptObjective_dualInterpolant_eq
    (z : Fin (N_T + 1) → TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ)
    (ρ : Fin (N_T + 1) → TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ)
    (v : (k : Fin (N_T + 1)) → TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → ℝ) :
    timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs
        (fun k ↦ dualInterpolant (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) (z k))
        (fun k ↦ dualInterpolant (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) (ρ k))
        (fun k ↦ dualInterpolant (DiagProductRKHS X (V_slice k))
          (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) (v k)) =
      timeDepFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ_m m_obs γ_V V_obs z ρ v := by
  rw [timeDepOptObjective_def, timeDepFinObjective_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦ norm_dualInterpolant_sq (hGu k) (z k))
    (Finset.sum_congr rfl fun k _ ↦ norm_dualInterpolant_sq (hGm k) (ρ k)))
    (Finset.sum_congr rfl fun k _ ↦ norm_dualInterpolant_sq (hGV k) (v k))) ?_
  congr 1
  · ext k
    rw [← tdRho2_dualEval x_int x_bd φ_m_obs L_mOm L_mBd k, dualEval_dualInterpolant (hGm k) (ρ k)]
  · ext k
    rw [← tdV2_dualEval x_int x_bd L_VOm L_VBd φ_V_obs k, dualEval_dualInterpolant (hGV k) (v k)]

/-- Lower bound comparing `timeDepFinObjective` at slicewise dual evaluations against
`timeDepOptObjective` under positive-definite slice Gram matrices. -/
theorem timeDepFinObjective_eval_le_timeDepOptObjective
    (u : ∀ k, U_slice k) (m : ∀ k, M_slice k) (V : ∀ k, DiagProductRKHS X (V_slice k)) :
    timeDepFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ_m m_obs γ_V V_obs
        (fun k ↦ dualEval (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) (u k))
        (fun k ↦ dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) (m k))
        (fun k ↦ dualEval (DiagProductRKHS X (V_slice k))
          (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) (V k)) ≤
      timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs u m V := by
  rw [timeDepFinObjective_def, timeDepOptObjective_def]
  simp only [tdRho2_dualEval, tdV2_dualEval]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl <;>
    exact Finset.sum_le_sum fun k _ ↦ by
      first
      | (rw [← norm_dualInterpolant_sq (hGu k)]; exact norm_dualInterpolant_sq_le (hGu k) _ rfl)
      | (rw [← norm_dualInterpolant_sq (hGm k)]; exact norm_dualInterpolant_sq_le (hGm k) _ rfl)
      | (rw [← norm_dualInterpolant_sq (hGV k)]; exact norm_dualInterpolant_sq_le (hGV k) _ rfl)

end FinObjEquiv

end TimeDepFiniteDimReformulation

end TimeDepOptimalRecovery

/-! ### 3. Existence of Minimizers for Time-Dependent Optimal Recovery -/

section TimeDepExistence

private lemma finset_sum_single_le_of_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) {B : ℝ} (hsum : ∑ i, f i ≤ B) (k : ι) : f k ≤ B :=
  (Finset.single_le_sum (fun i _ ↦ hf i) (Finset.mem_univ k)).trans hsum

private lemma three_add_le_of_nonneg {a b c B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c ≤ B) :
    a ≤ B ∧ b ≤ B ∧ c ≤ B := ⟨by linarith, by linarith, by linarith⟩

private lemma exists_pos_coercive_of_posDef {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ x : n → ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hne : Nonempty n
  · have : Nontrivial (n → ℝ) := Function.nontrivial
    have hcont : Continuous (fun x : n → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx₀_mem; norm_num at hx₀_mem
    refine ⟨x₀ ⬝ᵥ (A *ᵥ x₀), by simpa using hA.dotProduct_mulVec_pos hx₀_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : n → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
          inv_mul_cancel₀ hnx.ne']
      have hu_ge : x₀ ⬝ᵥ (A *ᵥ x₀) ≤ (‖x‖⁻¹) ^ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
        simpa [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]
          using hx₀_min hu_mem
      calc (x₀ ⬝ᵥ (A *ᵥ x₀)) * ‖x‖ ^ 2
          ≤ ((‖x‖⁻¹) ^ 2 * (x ⬝ᵥ (A *ᵥ x))) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hu_ge (sq_nonneg ‖x‖)
        _ = x ⬝ᵥ (A *ᵥ x) := by field_simp [hnx.ne']
  · exact ⟨1, zero_lt_one, fun x ↦ by
      have hx0 : x = 0 := funext fun i ↦ (hne ⟨i⟩).elim; subst hx0; simp⟩

private lemma norm_pi_le_sqrt_div_of_sum_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ k, SeminormedAddCommGroup (α k)] {f : ∀ k, α k} {q c : ι → ℝ} {c_min B : ℝ}
    (hc_pos : 0 < c_min) (hB : 0 ≤ B) (hc_le : ∀ k, c_min ≤ c k) (hq_nn : ∀ k, 0 ≤ q k)
    (hq_coerc : ∀ k, c k * ‖f k‖ ^ 2 ≤ q k) (hsum : ∑ k, q k ≤ B) :
    ‖f‖ ≤ Real.sqrt (B / c_min) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro k
  rw [Real.le_sqrt (norm_nonneg _) (div_nonneg hB hc_pos.le), le_div_iff₀' hc_pos]
  exact (mul_le_mul_of_nonneg_right (hc_le k) (sq_nonneg _)).trans
    ((hq_coerc k).trans (finset_sum_single_le_of_nonneg hq_nn hsum k))

private lemma norm_pi_le_sqrt_of_sum_sq_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ k, SeminormedAddCommGroup (α k)] {f : ∀ k, α k} {B : ℝ}
    (hB : 0 ≤ B) (hsum : ∑ k, ‖f k‖ ^ 2 ≤ B) : ‖f‖ ≤ Real.sqrt B := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun k ↦ (Real.le_sqrt (norm_nonneg _) hB).mpr
    (finset_sum_single_le_of_nonneg (fun _ ↦ sq_nonneg _) hsum k)

variable {X : Type*} {N_T N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd dB : ℕ}
  {U_slice : Fin (N_T + 1) → Type*} {M_slice : Fin (N_T + 1) → Type*}
  {V_slice : Fin (N_T + 1) → Fin N_v → Type*} {ι_V_obs : Fin (N_T + 1) → Type*}
  [∀ k, Fintype (ι_V_obs k)]
  [∀ k, NormedAddCommGroup (U_slice k)] [∀ k, InnerProductSpace ℝ (U_slice k)]
  [∀ k, CompleteSpace (U_slice k)] [∀ k, RKHS ℝ (U_slice k) X ℝ]
  [∀ k, NormedAddCommGroup (M_slice k)] [∀ k, InnerProductSpace ℝ (M_slice k)]
  [∀ k, CompleteSpace (M_slice k)] [∀ k, RKHS ℝ (M_slice k) X ℝ]
  [∀ k j, NormedAddCommGroup (V_slice k j)] [∀ k j, InnerProductSpace ℝ (V_slice k j)]
  [∀ k j, CompleteSpace (V_slice k j)] [∀ k j, RKHS ℝ (V_slice k j) X ℝ]
  [TopologicalSpace X] {Ω : Set X} {T : ℝ}
  {P1_sp P2_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → ℝ}
  {B_sp : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ}
  {L_uOm : (k : Fin (N_T + 1)) → X → Fin k_uOm → (U_slice k →L[ℝ] ℝ)}
  {L_uBd : (k : Fin (N_T + 1)) → X → Fin k_uBd → (U_slice k →L[ℝ] ℝ)}
  {L_mOm : (k : Fin (N_T + 1)) → X → Fin k_mOm → (M_slice k →L[ℝ] ℝ)}
  {L_mBd : (k : Fin (N_T + 1)) → X → Fin k_mBd → (M_slice k →L[ℝ] ℝ)}
  {L_VOm : (k : Fin (N_T + 1)) → X → Fin k_VOm → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ)}
  {L_VBd : (k : Fin (N_T + 1)) → X → Fin k_VBd → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ)}
  {P1_red P2_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → (Fin k_VOm → ℝ) → ℝ}
  {B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)}
  (hfac : FactorsTimeDepViaLinearOps Ω P1_sp P2_sp B_sp L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
    P1_red P2_red B_red)
  (φ_term μ_init : X → ℝ) {x_int : Fin M_Ω → X} {x_bd : Fin M_bd → X}
  (hx_int : ∀ i, x_int i ∈ interior Ω) (hx_bd : ∀ j, x_bd j ∈ frontier Ω)
  (φ_m_obs : (k : Fin (N_T + 1)) → Fin N_m → (M_slice k →L[ℝ] ℝ))
  (φ_V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → (DiagProductRKHS X (V_slice k) →L[ℝ] ℝ))
  (γ_m : Fin (N_T + 1) → ℝ) (m_obs : Fin (N_T + 1) → Fin N_m → ℝ)
  (γ_V : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ) (V_obs : (k : Fin (N_T + 1)) → ι_V_obs k → ℝ)
  {u_star : ∀ k, U_slice k} {m_star : ∀ k, M_slice k}
  {V_star : ∀ k, DiagProductRKHS X (V_slice k)}
  (hfeas : IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd
    u_star m_star V_star)

include hfac hx_int hx_bd hfeas

section WithPosDefGram

variable (hGu : ∀ k, (dualGram (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k)).PosDef)
  (hGm : ∀ k, (dualGram (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k)).PosDef)
  (hGV : ∀ k, (dualGram (DiagProductRKHS X (V_slice k))
    (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k)).PosDef)

include hGu hGm hGV

/-- Existence of a finite-dimensional minimizer
`(\boldsymbol{z}^*, \boldsymbol{\rho}^*, \boldsymbol{v}^*)` whenever every time slice has a
positive-definite dual Gram matrix and the discrete MFG collocation problem admits at least one
feasible RKHS tuple. -/
theorem exists_minimizer_timeDepFinObjective [∀ k, DecidableEq (ι_V_obs k)] :
    ∃ (z_opt : Fin (N_T + 1) → TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ)
      (ρ_opt : Fin (N_T + 1) → TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ)
      (v_opt : (k : Fin (N_T + 1)) → TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → ℝ),
      IsTimeDepCptFeasible T P1_red P2_red B_red φ_term μ_init x_int x_bd z_opt ρ_opt v_opt ∧
      ∀ z ρ v,
        IsTimeDepCptFeasible T P1_red P2_red B_red φ_term μ_init x_int x_bd z ρ v →
        timeDepFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
          γ_m m_obs γ_V V_obs z_opt ρ_opt v_opt ≤
        timeDepFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
          γ_m m_obs γ_V V_obs z ρ v := by
  let obj := fun p :
      (Fin (N_T + 1) → TdIdxU M_Ω M_bd k_uOm k_uBd → ℝ) ×
      (Fin (N_T + 1) → TdIdxM M_Ω M_bd N_m k_mOm k_mBd → ℝ) ×
      ((k : Fin (N_T + 1)) → TdIdxV M_Ω M_bd k_VOm k_VBd (ι_V_obs k) → ℝ) ↦
    timeDepFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
      γ_m m_obs γ_V V_obs p.1 p.2.1 p.2.2
  let p₀ :=
    (fun k ↦ dualEval (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) (u_star k),
     fun k ↦ dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) (m_star k),
     fun k ↦ dualEval (DiagProductRKHS X (V_slice k))
       (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) (V_star k))
  let F := {p | IsTimeDepCptFeasible T P1_red P2_red B_red φ_term μ_init x_int x_bd
    p.1 p.2.1 p.2.2 ∧ obj p ≤ obj p₀}
  have hp₀_mem : p₀ ∈ F :=
    ⟨(isTimeDepOptFeasible_iff_cpt hfac φ_term μ_init hx_int hx_bd φ_m_obs φ_V_obs
        u_star m_star V_star).mp hfeas, le_rfl⟩
  have hobj_cont : Continuous obj :=
    continuous_timeDepFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
      γ_m m_obs γ_V V_obs
  have hF_closed : IsClosed F :=
    (isClosed_isTimeDepCptFeasible T hfac.1 hfac.2.1 hfac.2.2.1 φ_term μ_init x_int x_bd).inter
      (isClosed_le hobj_cont continuous_const)
  choose cu hcu_pos hcu using fun k ↦ exists_pos_coercive_of_posDef (hGu k).inv
  choose cm hcm_pos hcm using fun k ↦ exists_pos_coercive_of_posDef (hGm k).inv
  choose cV hcV_pos hcV using fun k ↦ exists_pos_coercive_of_posDef (hGV k).inv
  have hF_bdd : Bornology.IsBounded F := by
    let B : ℝ := max 0 (obj p₀)
    have hB : 0 ≤ B := le_max_left _ _
    let c_min : ℝ := min (Finset.univ.inf' Finset.univ_nonempty cu)
      (min (Finset.univ.inf' Finset.univ_nonempty cm) (Finset.univ.inf' Finset.univ_nonempty cV))
    have hc_min_pos : 0 < c_min :=
      lt_min ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hcu_pos k)
        (lt_min ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hcm_pos k)
          ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hcV_pos k))
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (B / c_min), fun p hp ↦ ?_⟩
    have hp_le : obj p ≤ B := hp.2.trans (le_max_right _ _)
    let qu := fun k ↦ p.1 k ⬝ᵥ
      ((dualGram (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k))⁻¹ *ᵥ p.1 k)
    let qm := fun k ↦ p.2.1 k ⬝ᵥ
      ((dualGram (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k))⁻¹ *ᵥ p.2.1 k)
    let qV := fun k ↦ p.2.2 k ⬝ᵥ
      ((dualGram (DiagProductRKHS X (V_slice k))
        (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k))⁻¹ *ᵥ p.2.2 k)
    have hqu_nn : ∀ k, 0 ≤ qu k := fun k ↦
      le_trans (mul_nonneg (hcu_pos k).le (sq_nonneg _)) (hcu k (p.1 k))
    have hqm_nn : ∀ k, 0 ≤ qm k := fun k ↦
      le_trans (mul_nonneg (hcm_pos k).le (sq_nonneg _)) (hcm k (p.2.1 k))
    have hqV_nn : ∀ k, 0 ≤ qV k := fun k ↦
      le_trans (mul_nonneg (hcV_pos k).le (sq_nonneg _)) (hcV k (p.2.2 k))
    have hsum_le : (∑ k, qu k) + (∑ k, qm k) + (∑ k, qV k) ≤ B := by
      dsimp only [obj] at hp_le; rw [timeDepFinObjective_def] at hp_le
      exact le_of_add_le_of_nonneg_left hp_le (timeDepDataPenalty_nonneg _ _ _ _ _ _)
    obtain ⟨hsu_le, hsm_le, hsV_le⟩ := three_add_le_of_nonneg
      (Finset.sum_nonneg fun k _ ↦ hqu_nn k) (Finset.sum_nonneg fun k _ ↦ hqm_nn k)
      (Finset.sum_nonneg fun k _ ↦ hqV_nn k) hsum_le
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le (norm_pi_le_sqrt_div_of_sum_le hc_min_pos hB
        (fun k ↦ (min_le_left _ _).trans (Finset.inf'_le cu (Finset.mem_univ k)))
        hqu_nn (fun k ↦ hcu k (p.1 k)) hsu_le)
      (max_le (norm_pi_le_sqrt_div_of_sum_le hc_min_pos hB
          (fun k ↦ (min_le_right _ _).trans ((min_le_left _ _).trans
            (Finset.inf'_le cm (Finset.mem_univ k))))
          hqm_nn (fun k ↦ hcm k (p.2.1 k)) hsm_le)
        (norm_pi_le_sqrt_div_of_sum_le hc_min_pos hB
          (fun k ↦ (min_le_right _ _).trans ((min_le_right _ _).trans
            (Finset.inf'_le cV (Finset.mem_univ k))))
          hqV_nn (fun k ↦ hcV k (p.2.2 k)) hsV_le))
  obtain ⟨⟨z_opt, ρ_opt, v_opt⟩, hopt_mem, hopt_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hF_closed hF_bdd).exists_isMinOn ⟨p₀, hp₀_mem⟩
      hobj_cont.continuousOn
  refine ⟨z_opt, ρ_opt, v_opt, ?_⟩
  change IsTimeDepCptFeasible T P1_red P2_red B_red φ_term μ_init x_int x_bd z_opt ρ_opt v_opt ∧
    ∀ z ρ v, IsTimeDepCptFeasible T P1_red P2_red B_red φ_term μ_init x_int x_bd z ρ v →
      obj (z_opt, ρ_opt, v_opt) ≤ obj (z, ρ, v)
  refine ⟨hopt_mem.1, fun z ρ v hfeas_zrv ↦ ?_⟩
  by_cases hle : obj (z, ρ, v) ≤ obj p₀
  · exact hopt_min ⟨hfeas_zrv, hle⟩
  · push Not at hle; exact (hopt_mem.2).trans hle.le

/-- Existence of an infinite-dimensional optimal recovery minimizer `(u^*, m^*, \boldsymbol{V}^*)`
in explicit slicewise representer form under positive-definite slice Gram matrices. -/
theorem exists_minimizer_timeDepOptObjective_representer :
    ∃ (u_opt : ∀ k, U_slice k) (m_opt : ∀ k, M_slice k)
      (V_opt : ∀ k, DiagProductRKHS X (V_slice k)),
      IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd u_opt m_opt V_opt ∧
      ∀ (u : ∀ k, U_slice k) (m : ∀ k, M_slice k) (V : ∀ k, DiagProductRKHS X (V_slice k)),
        IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd u m V →
        timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs u_opt m_opt V_opt ≤
        timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs u m V := by
  classical
  obtain ⟨z_opt, ρ_opt, v_opt, hfeas_cpt, hmin_fin⟩ :=
    exists_minimizer_timeDepFinObjective hfac φ_term μ_init hx_int hx_bd φ_m_obs φ_V_obs
      γ_m m_obs γ_V V_obs hfeas hGu hGm hGV
  let u_opt := fun k ↦
    dualInterpolant (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) (z_opt k)
  let m_opt := fun k ↦
    dualInterpolant (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) (ρ_opt k)
  let V_opt := fun k ↦
    dualInterpolant (DiagProductRKHS X (V_slice k))
      (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) (v_opt k)
  have hfeas_opt : IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd
      u_opt m_opt V_opt := by
    rw [isTimeDepOptFeasible_iff_cpt hfac φ_term μ_init hx_int hx_bd φ_m_obs φ_V_obs]
    simpa only [u_opt, m_opt, V_opt, dualEval_dualInterpolant (hGu _),
      dualEval_dualInterpolant (hGm _), dualEval_dualInterpolant (hGV _)] using hfeas_cpt
  refine ⟨u_opt, m_opt, V_opt, hfeas_opt, fun u m V hfeas_umV ↦ ?_⟩
  rw [timeDepOptObjective_dualInterpolant_eq x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
    φ_V_obs hGu hGm hGV]
  exact (hmin_fin _ _ _
    ((isTimeDepOptFeasible_iff_cpt hfac φ_term μ_init hx_int hx_bd φ_m_obs φ_V_obs u m V).mp
      hfeas_umV)).trans
    (timeDepFinObjective_eval_le_timeDepOptObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd
      L_VOm L_VBd φ_V_obs hGu hGm hGV γ_m m_obs γ_V V_obs u m V)

end WithPosDefGram

section UnconditionalSubspaceExistence

/-- Unconditional existence of an optimal recovery minimizer `(u^*, m^*, \boldsymbol{V}^*)`
lying in the finite-dimensional Riesz-representer subspaces `dualSubspace` at each time slice,
without requiring positive definiteness of the dual Gram matrices. -/
theorem exists_minimizer_timeDepOptObjective_dualSubspace :
    ∃ (u_opt : ∀ k, U_slice k) (m_opt : ∀ k, M_slice k)
      (V_opt : ∀ k, DiagProductRKHS X (V_slice k)),
      (∀ k, u_opt k ∈ dualSubspace (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k)) ∧
      (∀ k, m_opt k ∈ dualSubspace (M_slice k)
        (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k)) ∧
      (∀ k, V_opt k ∈ dualSubspace (DiagProductRKHS X (V_slice k))
        (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k)) ∧
      IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd u_opt m_opt V_opt ∧
      ∀ (u : ∀ k, U_slice k) (m : ∀ k, M_slice k) (V : ∀ k, DiagProductRKHS X (V_slice k)),
        IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd u m V →
        timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs u_opt m_opt V_opt ≤
        timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs u m V := by
  let Su := fun k ↦ dualSubspace (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k)
  let Sm := fun k ↦ dualSubspace (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k)
  let SV := fun k ↦ dualSubspace (DiagProductRKHS X (V_slice k))
    (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k)
  let Sub := (∀ k, Su k) × (∀ k, Sm k) × (∀ k, SV k)
  let embed : Sub → (∀ k, U_slice k) × (∀ k, M_slice k) ×
      (∀ k, DiagProductRKHS X (V_slice k)) := fun p ↦
    (fun k ↦ (p.1 k : U_slice k), fun k ↦ (p.2.1 k : M_slice k),
      fun k ↦ (p.2.2 k : DiagProductRKHS X (V_slice k)))
  have hembed_cont : Continuous embed :=
    Continuous.prodMk
      (continuous_pi fun k ↦ continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst))
      (Continuous.prodMk
        (continuous_pi fun k ↦ continuous_subtype_val.comp
          ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))
        (continuous_pi fun k ↦ continuous_subtype_val.comp
          ((continuous_apply k).comp (continuous_snd.comp continuous_snd))))
  let evalMap := fun q : (∀ k, U_slice k) × (∀ k, M_slice k) ×
      (∀ k, DiagProductRKHS X (V_slice k)) ↦
    (fun k ↦ dualEval (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k) (q.1 k),
     fun k ↦ dualEval (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k) (q.2.1 k),
     fun k ↦ dualEval (DiagProductRKHS X (V_slice k))
       (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k) (q.2.2 k))
  have hevalMap_cont : Continuous evalMap := by simp only [evalMap, dualEval_def]; fun_prop
  let obj : Sub → ℝ := fun p ↦
    timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs
      (embed p).1 (embed p).2.1 (embed p).2.2
  have hobj_cont : Continuous obj := by
    have hfull : Continuous (fun q :
        (∀ k, U_slice k) × (∀ k, M_slice k) × (∀ k, DiagProductRKHS X (V_slice k)) ↦
        timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs q.1 q.2.1 q.2.2) := by
      simp only [timeDepOptObjective_def, timeDepDataPenalty_def, dualEval_apply]; fun_prop
    exact hfull.comp hembed_cont
  let proj : (∀ k, U_slice k) × (∀ k, M_slice k) × (∀ k, DiagProductRKHS X (V_slice k)) → Sub :=
    fun q ↦
      (fun k ↦ ⟨(Su k).starProjection (q.1 k), Submodule.starProjection_apply_mem _ _⟩,
       fun k ↦ ⟨(Sm k).starProjection (q.2.1 k), Submodule.starProjection_apply_mem _ _⟩,
       fun k ↦ ⟨(SV k).starProjection (q.2.2 k), Submodule.starProjection_apply_mem _ _⟩)
  have hproj_feas : ∀ q,
      IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd q.1 q.2.1 q.2.2 →
      IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd
        (embed (proj q)).1 (embed (proj q)).2.1 (embed (proj q)).2.2 := fun q hq ↦ by
    rw [isTimeDepOptFeasible_iff_cpt hfac φ_term μ_init hx_int hx_bd φ_m_obs φ_V_obs] at hq ⊢
    dsimp only [embed, proj, Su, Sm, SV]
    simpa only [dualEval_starProjection] using hq
  have hproj_le : ∀ q, obj (proj q) ≤
      timeDepOptObjective φ_m_obs γ_m m_obs φ_V_obs γ_V V_obs q.1 q.2.1 q.2.2 := fun q ↦ by
    dsimp only [obj, embed, proj]; rw [timeDepOptObjective_def, timeDepOptObjective_def]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (le_of_eq ?_)
    · exact Finset.sum_le_sum fun k _ ↦ norm_sq_le_of_dualEval_eq
        (Submodule.starProjection_apply_mem _ _) (dualEval_starProjection _ (q.1 k)) rfl
    · exact Finset.sum_le_sum fun k _ ↦ norm_sq_le_of_dualEval_eq
        (Submodule.starProjection_apply_mem _ _) (dualEval_starProjection _ (q.2.1 k)) rfl
    · exact Finset.sum_le_sum fun k _ ↦ norm_sq_le_of_dualEval_eq
        (Submodule.starProjection_apply_mem _ _) (dualEval_starProjection _ (q.2.2 k)) rfl
    · congr 1
      · ext k; rw [← tdRho2_dualEval x_int x_bd φ_m_obs L_mOm L_mBd k, dualEval_starProjection,
          tdRho2_dualEval]
      · ext k; rw [← tdV2_dualEval x_int x_bd L_VOm L_VBd φ_V_obs k, dualEval_starProjection,
          tdV2_dualEval]
  let p₀ : Sub := proj (u_star, m_star, V_star)
  let F : Set Sub := {p | IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd
    (embed p).1 (embed p).2.1 (embed p).2.2 ∧ obj p ≤ obj p₀}
  have hp₀_mem : p₀ ∈ F := ⟨hproj_feas (u_star, m_star, V_star) hfeas, le_rfl⟩
  have hF_closed : IsClosed F := by
    have hfeas_eq : {p : Sub | IsTimeDepOptFeasible T P1_sp P2_sp B_sp φ_term μ_init x_int x_bd
        (embed p).1 (embed p).2.1 (embed p).2.2} =
        (evalMap ∘ embed) ⁻¹' {q | IsTimeDepCptFeasible
          (N_T := N_T) (k_uOm := k_uOm) (k_uBd := k_uBd) (k_mOm := k_mOm) (k_mBd := k_mBd)
          (k_VOm := k_VOm) (k_VBd := k_VBd) (dB := dB) (ι_V_obs := ι_V_obs)
          T P1_red P2_red B_red φ_term μ_init x_int x_bd q.1 q.2.1 q.2.2} :=
      Set.ext fun p ↦ isTimeDepOptFeasible_iff_cpt hfac φ_term μ_init hx_int hx_bd φ_m_obs φ_V_obs
        (embed p).1 (embed p).2.1 (embed p).2.2
    exact (hfeas_eq ▸ (isClosed_isTimeDepCptFeasible T hfac.1 hfac.2.1 hfac.2.2.1 φ_term μ_init
      x_int x_bd).preimage (hevalMap_cont.comp hembed_cont)).inter
      (isClosed_le hobj_cont continuous_const)
  have hF_bdd : Bornology.IsBounded F := by
    let B : ℝ := max 0 (obj p₀)
    have hB : 0 ≤ B := le_max_left _ _
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt B, fun p hp ↦ ?_⟩
    have hp_le : obj p ≤ B := hp.2.trans (le_max_right _ _)
    have hsum_le : (∑ k : Fin (N_T + 1), ‖(embed p).1 k‖ ^ 2) +
        (∑ k : Fin (N_T + 1), ‖(embed p).2.1 k‖ ^ 2) +
        (∑ k : Fin (N_T + 1), ‖(embed p).2.2 k‖ ^ 2) ≤ B := by
      dsimp only [obj] at hp_le; rw [timeDepOptObjective_def] at hp_le
      exact le_of_add_le_of_nonneg_left hp_le (timeDepDataPenalty_nonneg _ _ _ _ _ _)
    obtain ⟨hsu, hsm, hsV⟩ := three_add_le_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (norm_pi_le_sqrt_of_sum_sq_le hB hsu)
      (max_le (norm_pi_le_sqrt_of_sum_sq_le hB hsm) (norm_pi_le_sqrt_of_sum_sq_le hB hsV))
  obtain ⟨p_opt, hp_opt_mem, hp_opt_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hF_closed hF_bdd).exists_isMinOn ⟨p₀, hp₀_mem⟩
      hobj_cont.continuousOn
  refine ⟨(embed p_opt).1, (embed p_opt).2.1, (embed p_opt).2.2,
    fun k ↦ (p_opt.1 k).2, fun k ↦ (p_opt.2.1 k).2, fun k ↦ (p_opt.2.2 k).2,
    hp_opt_mem.1, fun u m V hfeas_umV ↦ ?_⟩
  by_cases hle : obj (proj (u, m, V)) ≤ obj p₀
  · exact (hp_opt_min ⟨hproj_feas (u, m, V) hfeas_umV, hle⟩).trans (hproj_le (u, m, V))
  · push Not at hle; exact (hp_opt_mem.2).trans (hle.le.trans (hproj_le (u, m, V)))

end UnconditionalSubspaceExistence

end TimeDepExistence

/-! ### 4. Non-Vacuity Witness on `Real.MaternRKHS` -/

section TimeDepMaternWitness

/-- Non-degenerate intended-domain witness instantiating the forward-backward time-discretized
MFG system, positive-definite time-sliced dual Gram matrices, and existence of both
finite-dimensional and infinite-dimensional representer minimizers on `Real.MaternRKHS ℝ`. -/
theorem witness_timeDepMFG_matern_existence :
    let hν : (0 : ℝ) < 1 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := by norm_num
    let H₁ := Real.MaternRKHS ℝ hν ha
    let U_slice : Fin 2 → Type := fun _ ↦ H₁
    let M_slice : Fin 2 → Type := fun _ ↦ H₁
    let V_slice : Fin 2 → Fin 1 → Type := fun _ _ ↦ H₁
    let Ω : Set ℝ := Set.Ioo (-1 : ℝ) 1
    let x_int : Fin 1 → ℝ := fun _ ↦ 0
    let x_bd : Fin 0 → ℝ := Fin.elim0
    let φ_m_obs : (k : Fin 2) → Fin 1 → (M_slice k →L[ℝ] ℝ) :=
      fun _ _ ↦ RKHS.eval H₁ (1 / 2)
    let φ_V_obs : (k : Fin 2) → Fin 1 → (DiagProductRKHS ℝ (V_slice k) →L[ℝ] ℝ) :=
      fun k _ ↦ liftComponentFunctional (X := ℝ) (V_slice k) 0 (RKHS.eval H₁ 0)
    let L_uOm : (k : Fin 2) → ℝ → Fin 0 → (U_slice k →L[ℝ] ℝ) := fun _ _ ↦ Fin.elim0
    let L_uBd : (k : Fin 2) → ℝ → Fin 0 → (U_slice k →L[ℝ] ℝ) := fun _ _ ↦ Fin.elim0
    let L_mOm : (k : Fin 2) → ℝ → Fin 0 → (M_slice k →L[ℝ] ℝ) := fun _ _ ↦ Fin.elim0
    let L_mBd : (k : Fin 2) → ℝ → Fin 0 → (M_slice k →L[ℝ] ℝ) := fun _ _ ↦ Fin.elim0
    let L_VOm : (k : Fin 2) → ℝ → Fin 0 → (DiagProductRKHS ℝ (V_slice k) →L[ℝ] ℝ) :=
      fun _ _ ↦ Fin.elim0
    let L_VBd : (k : Fin 2) → ℝ → Fin 0 → (DiagProductRKHS ℝ (V_slice k) →L[ℝ] ℝ) :=
      fun _ _ ↦ Fin.elim0
    let m_star : ∀ k : Fin 2, M_slice k := fun _ ↦ Real.maternKerElem hν ha 0
    Nontrivial H₁ ∧
      (∀ k : Fin 2, (dualGram (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k)).PosDef) ∧
      (∀ k : Fin 2,
        (dualGram (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k)).PosDef) ∧
      (∀ k : Fin 2, (dualGram (DiagProductRKHS ℝ (V_slice k))
        (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k)).PosDef) ∧
      m_star 0 ≠ 0 ∧
      SolvesTimeDiscretizedMFG (N_v := 1) (dB := 0) (N_T := 1) Ω 1
        (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ Fin.elim0)
        0 (fun x ↦ Real.maternKerElem hν ha 0 x)
        (fun _ ↦ ⇑(0 : H₁)) (fun k ↦ ⇑(m_star k)) (fun _ ↦ ⇑(0 : DiagProductRKHS ℝ (V_slice 0))) ∧
      (∃ (u_opt : ∀ k : Fin 2, U_slice k) (m_opt : ∀ k : Fin 2, M_slice k)
          (V_opt : ∀ k : Fin 2, DiagProductRKHS ℝ (V_slice k)),
        IsTimeDepOptFeasible (N_T := 1) (N_v := 1) (M_Ω := 1) (M_bd := 0) (dB := 0)
          1 (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ Fin.elim0)
          0 (fun x ↦ Real.maternKerElem hν ha 0 x) x_int x_bd u_opt m_opt V_opt ∧
        ∀ (u : ∀ k : Fin 2, U_slice k) (m : ∀ k : Fin 2, M_slice k)
          (V : ∀ k : Fin 2, DiagProductRKHS ℝ (V_slice k)),
          IsTimeDepOptFeasible (N_T := 1) (N_v := 1) (M_Ω := 1) (M_bd := 0) (dB := 0)
            1 (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ Fin.elim0)
            0 (fun x ↦ Real.maternKerElem hν ha 0 x) x_int x_bd u m V →
          timeDepOptObjective φ_m_obs (fun _ ↦ 1) (fun _ _ ↦ 1)
            φ_V_obs (fun _ _ ↦ 1) (fun _ _ ↦ 0) u_opt m_opt V_opt ≤
          timeDepOptObjective φ_m_obs (fun _ ↦ 1) (fun _ _ ↦ 1)
            φ_V_obs (fun _ _ ↦ 1) (fun _ _ ↦ 0) u m V) := by
  intro hν ha H₁ U_slice M_slice V_slice Ω x_int x_bd φ_m_obs φ_V_obs
    L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd m_star
  have hm0_eval : (m_star 0) 0 = 1 := by
    dsimp only [m_star]; rw [Real.maternKerElem_apply, sub_zero, Real.maternCorrelation_zero]
  have hm0_ne : m_star 0 ≠ 0 := by
    intro h0; have : (m_star 0) 0 = 0 := by simp [h0]
    linarith
  have hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b : ℝ ↦ RKHS.kernel H₁ a b 1) := by
    have hker_eq : (fun a b : ℝ ↦ RKHS.kernel H₁ a b 1) = RadialBasis.maternC0Kernel 1 := by
      ext a b; dsimp only [H₁]
      rw [Real.kernel_maternRKHS_one hν ha, Real.maternCorrelation_one_half ha]
      simp [RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
    rw [hker_eq]; exact RadialBasis.isStrictlyPosDefKernel_maternC0Kernel ha
  have hGu : ∀ k : Fin 2,
      (dualGram (U_slice k) (timeDepPhiU x_int x_bd L_uOm L_uBd k)).PosDef := fun k ↦ by
    have hphi_eq : timeDepPhiU x_int x_bd L_uOm L_uBd k = fun _ ↦ RKHS.eval H₁ 0 := by
      ext idx; rcases idx with (i | j) | (⟨_, a⟩ | ⟨_, a⟩) <;> first | rfl | exact Fin.elim0 ‹_›
    have hinj : Function.Injective (fun _ : TdIdxU 1 0 0 0 ↦ (0 : ℝ)) := by
      intro idx₁ idx₂ _
      rcases idx₁ with (i₁ | j₁) | (⟨_, a₁⟩ | ⟨_, a₁⟩) <;>
        rcases idx₂ with (i₂ | j₂) | (⟨_, a₂⟩ | ⟨_, a₂⟩) <;>
        first | exact Fin.elim0 ‹_› | rw [Subsingleton.elim i₁ i₂]
    rw [hphi_eq]; change (dualGram H₁ (fun _ ↦ RKHS.eval H₁ 0)).PosDef; rw [dualGram_eval]
    exact RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H₁ hK_spd hinj
  have hGm : ∀ k : Fin 2,
      (dualGram (M_slice k) (timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k)).PosDef := fun k ↦ by
    let nodeM : TdIdxM 1 0 1 0 0 → ℝ :=
      Sum.elim (Sum.elim (Sum.elim (fun _ ↦ 0) Fin.elim0) (fun _ ↦ 1 / 2))
        (Sum.elim (fun p ↦ Fin.elim0 p.2) (fun p ↦ Fin.elim0 p.2))
    have hphi_eq : timeDepPhiM x_int x_bd φ_m_obs L_mOm L_mBd k =
        fun idx ↦ RKHS.eval H₁ (nodeM idx) := by
      ext idx
      rcases idx with ((i | j) | l) | (⟨_, a⟩ | ⟨_, a⟩) <;> first | rfl | exact Fin.elim0 ‹_›
    have hinj : Function.Injective nodeM := by
      intro idx₁ idx₂ heq
      rcases idx₁ with ((i₁ | j₁) | l₁) | (⟨_, a₁⟩ | ⟨_, a₁⟩) <;>
        rcases idx₂ with ((i₂ | j₂) | l₂) | (⟨_, a₂⟩ | ⟨_, a₂⟩) <;>
        first | exact Fin.elim0 ‹_› | simp [Subsingleton.elim i₁ i₂] |
          simp [Subsingleton.elim l₁ l₂] | (exfalso; norm_num [nodeM] at heq)
    rw [hphi_eq]; change (dualGram H₁ (fun idx ↦ RKHS.eval H₁ (nodeM idx))).PosDef
    rw [dualGram_eval]
    exact RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H₁ hK_spd hinj
  have hGV : ∀ k : Fin 2, (dualGram (DiagProductRKHS ℝ (V_slice k))
      (timeDepPhiV x_int x_bd L_VOm L_VBd φ_V_obs k)).PosDef := fun k ↦ by
    rw [posDef_dualGram_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro g hg idx
    rcases idx with (⟨_, a⟩ | ⟨_, a⟩) | r
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · fin_cases r
      have hgw := congrArg (fun ψ : DiagProductRKHS ℝ (V_slice k) →L[ℝ] ℝ ↦
        ψ ⟨PiLp.single 2 0 (m_star 0)⟩) hg
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_zero, Fin.sum_univ_one, Finset.sum_const_zero,
        add_zero, zero_add, timeDepPhiV, φ_V_obs, Sum.elim_inr, liftComponentFunctional_apply,
        PiLp.single_eq_same] at hgw
      rw [RKHS.eval_apply, hm0_eval, mul_one] at hgw
      exact hgw
  have hsol : SolvesTimeDiscretizedMFG (N_v := 1) (dB := 0) (N_T := 1) Ω 1
      (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ Fin.elim0)
      0 (fun x ↦ Real.maternKerElem hν ha 0 x)
      (fun _ ↦ ⇑(0 : H₁)) (fun k ↦ ⇑(m_star k))
      (fun _ ↦ ⇑(0 : DiagProductRKHS ℝ (V_slice 0))) := by
    rw [SolvesTimeDiscretizedMFG_iff]
    exact ⟨zero_lt_one, zero_lt_one, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by dsimp [m_star]; simp,
      fun _ _ _ ↦ funext fun b ↦ Fin.elim0 b, fun _ _ ↦ ⟨by simp, rfl⟩⟩
  have hx_int : ∀ i : Fin 1, x_int i ∈ interior Ω := fun _ ↦ by
    rw [isOpen_Ioo.interior_eq]; exact ⟨by norm_num, by norm_num⟩
  have hx_bd : ∀ j : Fin 0, x_bd j ∈ frontier Ω := fun j ↦ Fin.elim0 j
  have hfeas : IsTimeDepOptFeasible (N_T := 1) (N_v := 1) (M_Ω := 1) (M_bd := 0) (dB := 0)
      1 (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ Fin.elim0)
      0 (fun x ↦ Real.maternKerElem hν ha 0 x) x_int x_bd
      (fun _ ↦ (0 : H₁)) m_star (fun _ ↦ (0 : DiagProductRKHS ℝ (V_slice 0))) :=
    solvesTimeDiscretizedMFG_to_optFeasible hx_int hx_bd hsol
  have hfac : FactorsTimeDepViaLinearOps (N_T := 1) (N_v := 1)
      (k_uOm := 0) (k_uBd := 0) (k_mOm := 0) (k_mBd := 0) (k_VOm := 0) (k_VBd := 0) (dB := 0)
      Ω (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ Fin.elim0)
      L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ Fin.elim0) := by
    rw [FactorsTimeDepViaLinearOps_def]
    exact ⟨continuous_const, continuous_const, continuous_const,
      fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩
  obtain ⟨u_opt, m_opt, V_opt, hfeas_opt, hmin_opt⟩ :=
    exists_minimizer_timeDepOptObjective_representer hfac 0 (fun x ↦ Real.maternKerElem hν ha 0 x)
      hx_int hx_bd φ_m_obs φ_V_obs (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) hfeas
      hGu hGm hGV
  exact ⟨⟨⟨m_star 0, 0, hm0_ne⟩⟩, hGu, hGm, hGV, hm0_ne, hsol,
    ⟨u_opt, m_opt, V_opt, hfeas_opt, hmin_opt⟩⟩

end TimeDepMaternWitness

end Papers.arxiv_2312_06625

end
