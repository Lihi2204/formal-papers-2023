module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v2), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_06625.VectorOptimalRecovery
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

/-!
# Stationary MFG Inverse Problem, Optimal Recovery Reformulation, and Nugget Cholesky

This module formalizes the general stationary mean field game (MFG) system, the optimal recovery
problem over scalar and diagonal product reproducing kernel Hilbert spaces (RKHSs), the linear
operator factorization (`Assumption \ref{hyp_pb}`), the equivalent compact and finite-dimensional
reformulations, the penalty relaxation, and the block-diagonal nugget Cholesky regularization
(`Remark \ref{rmk1dnugget}`) from Sections 3.1–3.2 of Guo, Mou, Yang, and Zhou, "Decoding Mean
Field Games from Population and Environment Observations By Gaussian Processes"
(`arXiv:2312.06625v2`), under standard Lean axioms.

## Main declarations

* `SolvesStationaryMFG`: general stationary MFG system `\eqref{gsmfgs}` on `Ω` with interior
  operator `\boldsymbol{\mathcal{P}}`, boundary operator `\mathcal{B}`, and normalization
  integrals `\int_\Omega u = 0`, `\int_\Omega m = 1`.
* `stationaryDataPenalty`, `stationaryOptObjective`, `IsStationaryOptFeasible`: infinite-dimensional
  optimal recovery objective and collocation feasibility (`\eqref{OptGPProb}`).
* `FactorsViaLinearOps`, `stationaryPhiU`, `stationaryPhiM`, `stationaryPhiV`,
  `zPack`, `ρPack`, `ρPack_def`, `vPack`, `zPart1Om`, `zPart2`, `ρPart1Om`, `ρPart1Om_def`,
  `ρPart2`, `ρPart2_def`, `ρPart3`, `ρPart3_def`, `vPart1`, `vPart2`,
  `stationaryNonlinearG`, `IsStationaryCptFeasible`: linear-operator factorization
  (`Assumption \ref{hyp_pb}`) and compact reformulation `\eqref{OptGPProb_Cpt}`.
* `stationaryFinObjective`, `stationaryFinRelaxObjective`: finite-dimensional Gram-matrix optimal
  recovery `\eqref{OptGPProb_Cpttl_fin}` and penalty relaxation `\eqref{OptGPProb_Cpttl_f_relax}`,
  plus exact equivalence with `\eqref{OptGPProb}` under positive-definite Gram matrices.
* `posDef_dualGram_add_nugget`, `posDef_fromBlocks_zero`, `cholesky_dualGram_add_nugget`:
  nugget regularization and Cholesky factorization (`Remark \ref{rmk1dnugget}`).

## Source correspondence

* Subsections `\ref{sub:ProbSMFG}` and `\ref{sub:OptProb}` (`arXiv:2312.06625v2`,
  `\eqref{gsmfgs}`, `Problem \ref{st_prob}`, `\eqref{OptGPProb}`, `Assumption \ref{hyp_pb}`,
  `\eqref{OptGPProb_Cpt}`, `\eqref{OptGPProb_Cpttl}`, `\eqref{1drepre}`,
  `\eqref{OptGPProb_Cpttl_fin}`, `\eqref{OptGPProb_Cpttl_f_relax}`, and `Remark \ref{rmk1dnugget}`).

## Formalization Notes

* Equations `\eqref{1drepre}` and `\eqref{OptGPProb_Cpttl_fin}` omit explicit linear independence /
  positive definiteness hypotheses on the functional vectors `\boldsymbol{\phi}^u`,
  `\boldsymbol{\phi}^m`, and `\boldsymbol{\phi}^{\boldsymbol{V}}`; the finite-dimensional
  equivalence lemmas below state `(dualGram ...).PosDef` explicitly (while the existence
  module handles both the unconditional `dualSubspace` minimizer and a singular-Gram
  counterexample).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2312_06625

/-! ### 1. Stationary MFG System and Inverse Problem Formulation -/

section StationarySystem

/-- General stationary MFG system on `Ω` with interior differential operator `P_op`, boundary
operator `B_op`, and integral constraints `\int_Ω u = 0`, `\int_Ω m = 1`. -/
def SolvesStationaryMFG {X : Type*} [TopologicalSpace X] [MeasureSpace X] {N_v dP dB : ℕ}
    (Ω : Set X)
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (u m : X → ℝ) (Hbar : ℝ) (V : X → EuclideanSpace ℝ (Fin N_v)) : Prop :=
  (∀ x ∈ interior Ω, P_op u m Hbar V x = 0) ∧
  (∀ x ∈ frontier Ω, B_op u m V x = 0) ∧
  (∫ x in Ω, u x) = 0 ∧
  (∫ x in Ω, m x) = 1

/-- Definitional equation for `SolvesStationaryMFG`. -/
theorem SolvesStationaryMFG_def {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    {N_v dP dB : ℕ} (Ω : Set X)
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (u m : X → ℝ) (Hbar : ℝ) (V : X → EuclideanSpace ℝ (Fin N_v)) :
    SolvesStationaryMFG Ω P_op B_op u m Hbar V =
      ((∀ x ∈ interior Ω, P_op u m Hbar V x = 0) ∧
      (∀ x ∈ frontier Ω, B_op u m V x = 0) ∧
      (∫ x in Ω, u x) = 0 ∧
      (∫ x in Ω, m x) = 1) := by rfl

@[simp]
theorem SolvesStationaryMFG_iff {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    {N_v dP dB : ℕ} (Ω : Set X)
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (u m : X → ℝ) (Hbar : ℝ) (V : X → EuclideanSpace ℝ (Fin N_v)) :
    SolvesStationaryMFG Ω P_op B_op u m Hbar V ↔
      (∀ x ∈ interior Ω, P_op u m Hbar V x = 0) ∧
      (∀ x ∈ frontier Ω, B_op u m V x = 0) ∧
      (∫ x in Ω, u x) = 0 ∧
      (∫ x in Ω, m x) = 1 := by exact Iff.rfl

/-- Well-posedness predicate for the stationary MFG forward problem: given an environment
configuration `V`, there exists a unique triple `(u, m, Hbar)` in the admissible function class
`S` solving `SolvesStationaryMFG`. -/
def HasUniqueStationaryMFGSolution {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    {N_v dP dB : ℕ} (Ω : Set X)
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (S : Set ((X → ℝ) × (X → ℝ) × ℝ)) (V : X → EuclideanSpace ℝ (Fin N_v)) : Prop :=
  ∃! sol : (X → ℝ) × (X → ℝ) × ℝ,
    sol ∈ S ∧ SolvesStationaryMFG Ω P_op B_op sol.1 sol.2.1 sol.2.2 V

/-- Definitional equation for `HasUniqueStationaryMFGSolution`. -/
theorem HasUniqueStationaryMFGSolution_def {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    {N_v dP dB : ℕ} (Ω : Set X)
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (S : Set ((X → ℝ) × (X → ℝ) × ℝ)) (V : X → EuclideanSpace ℝ (Fin N_v)) :
    HasUniqueStationaryMFGSolution Ω P_op B_op S V =
      (∃! sol : (X → ℝ) × (X → ℝ) × ℝ,
        sol ∈ S ∧ SolvesStationaryMFG Ω P_op B_op sol.1 sol.2.1 sol.2.2 V) := by rfl

end StationarySystem

/-! ### 2. Optimal Recovery Objective, Linear Factorization, and Reformulations -/

section StationaryOptimalRecovery

/-- Shared finite-dimensional data-misfit and discretized integral-constraint penalty for
stationary MFG optimal recovery. -/
def stationaryDataPenalty {M_Ω N_m : ℕ} {ι_V_obs : Type*} [Fintype ι_V_obs]
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (z₁Ω ρ₁Ω : Fin M_Ω → ℝ) (ρ₂ : Fin N_m → ℝ) (Hbar : ℝ) (v₂ : ι_V_obs → ℝ) : ℝ :=
  Hbar ^ 2 +
  (γ ^ 2)⁻¹ * ∑ l : Fin N_m, (ρ₂ l - m_obs l) ^ 2 +
  ∑ p : ι_V_obs, ((γ_V p)⁻¹ * (v₂ p - V_obs p)) ^ 2 +
  β * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, z₁Ω i) ^ 2 +
  β * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, ρ₁Ω i - 1) ^ 2

/-- Definitional equation for `stationaryDataPenalty`. -/
theorem stationaryDataPenalty_def {M_Ω N_m : ℕ} {ι_V_obs : Type*} [Fintype ι_V_obs]
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (z₁Ω ρ₁Ω : Fin M_Ω → ℝ) (ρ₂ : Fin N_m → ℝ) (Hbar : ℝ) (v₂ : ι_V_obs → ℝ) :
    stationaryDataPenalty γ m_obs γ_V V_obs β z₁Ω ρ₁Ω ρ₂ Hbar v₂ =
      Hbar ^ 2 +
      (γ ^ 2)⁻¹ * ∑ l : Fin N_m, (ρ₂ l - m_obs l) ^ 2 +
      ∑ p : ι_V_obs, ((γ_V p)⁻¹ * (v₂ p - V_obs p)) ^ 2 +
      β * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, z₁Ω i) ^ 2 +
      β * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, ρ₁Ω i - 1) ^ 2 := by rfl

/-- Nonnegativity of `stationaryDataPenalty` whenever `0 ≤ β`. -/
theorem stationaryDataPenalty_nonneg {M_Ω N_m : ℕ} {ι_V_obs : Type*} [Fintype ι_V_obs]
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ)
    {β : ℝ} (hβ : 0 ≤ β)
    (z₁Ω ρ₁Ω : Fin M_Ω → ℝ) (ρ₂ : Fin N_m → ℝ) (Hbar : ℝ) (v₂ : ι_V_obs → ℝ) :
    0 ≤ stationaryDataPenalty γ m_obs γ_V V_obs β z₁Ω ρ₁Ω ρ₂ Hbar v₂ := by
  rw [stationaryDataPenalty_def]
  have h1 : 0 ≤ (γ ^ 2)⁻¹ * ∑ l : Fin N_m, (ρ₂ l - m_obs l) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg γ)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∑ p : ι_V_obs, ((γ_V p)⁻¹ * (v₂ p - V_obs p)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ β * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, z₁Ω i) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have h4 : 0 ≤ β * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, ρ₁Ω i - 1) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  linarith [sq_nonneg Hbar]

/-- Every quadratic component in `stationaryDataPenalty` bounds `Hbar ^ 2` whenever `0 ≤ β`. -/
theorem hbar_sq_le_stationaryDataPenalty {M_Ω N_m : ℕ} {ι_V_obs : Type*} [Fintype ι_V_obs]
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ)
    {β : ℝ} (hβ : 0 ≤ β)
    (z₁Ω ρ₁Ω : Fin M_Ω → ℝ) (ρ₂ : Fin N_m → ℝ) (Hbar : ℝ) (v₂ : ι_V_obs → ℝ) :
    Hbar ^ 2 ≤ stationaryDataPenalty γ m_obs γ_V V_obs β z₁Ω ρ₁Ω ρ₂ Hbar v₂ := by
  rw [stationaryDataPenalty_def]
  have h1 : 0 ≤ (γ ^ 2)⁻¹ * ∑ l : Fin N_m, (ρ₂ l - m_obs l) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg γ)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∑ p : ι_V_obs, ((γ_V p)⁻¹ * (v₂ p - V_obs p)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ β * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, z₁Ω i) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have h4 : 0 ≤ β * ((M_Ω : ℝ)⁻¹ * ∑ i : Fin M_Ω, ρ₁Ω i - 1) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  linarith

/-- Matrix Frobenius-norm specialization of the `V`-misfit term for rectangular observations
`[\Psi, \boldsymbol{V}] - \boldsymbol{V}^o` with diagonal noise matrix
`\Sigma = \mathrm{diag}(\gamma_1, \dots, \gamma_{N_v})`. -/
theorem sum_vecCols_weighted_sq_eq_frobenius {N_v K_v : ℕ} (γ_V : Fin N_v → ℝ)
    (A B : Matrix (Fin N_v) (Fin K_v) ℝ) :
    (∑ p : Fin K_v × Fin N_v, ((γ_V p.2)⁻¹ * (vecCols A p - vecCols B p)) ^ 2) =
      ∑ j : Fin N_v, ∑ i : Fin K_v,
        ((Matrix.diagonal (fun k ↦ (γ_V k)⁻¹) * (A - B)) j i) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diagonal_mul, vecCols_apply]

/-- Continuity of `stationaryDataPenalty` in the finite-dimensional latent variables
`(z₁Ω, ρ₁Ω, ρ₂, Hbar, v₂)`. -/
theorem continuous_stationaryDataPenalty {M_Ω N_m : ℕ} {ι_V_obs : Type*} [Fintype ι_V_obs]
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ) :
    Continuous (fun p : (Fin M_Ω → ℝ) × (Fin M_Ω → ℝ) × (Fin N_m → ℝ) × ℝ × (ι_V_obs → ℝ) ↦
      stationaryDataPenalty γ m_obs γ_V V_obs β p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  simp only [stationaryDataPenalty_def]
  fun_prop

section OptProblem

variable {X U M : Type*} {N_v M_Ω M_bd N_m dP dB : ℕ} {V_comp : Fin N_v → Type*}
  {ι_V_obs : Type*} [Fintype ι_V_obs]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [RKHS ℝ U X ℝ]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [RKHS ℝ M X ℝ]
  [∀ j, NormedAddCommGroup (V_comp j)] [∀ j, InnerProductSpace ℝ (V_comp j)]

/-- Objective function of the infinite-dimensional stationary MFG optimal recovery problem. -/
def stationaryOptObjective (x_int : Fin M_Ω → X) (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp) : ℝ :=
  ‖u‖ ^ 2 + ‖m‖ ^ 2 + ‖V‖ ^ 2 +
  stationaryDataPenalty γ m_obs γ_V V_obs β
    (fun i ↦ u (x_int i)) (fun i ↦ m (x_int i))
    (dualEval M φ_m_obs m) Hbar (dualEval (DiagProductRKHS X V_comp) φ_V_obs V)

/-- Definitional equation for `stationaryOptObjective`. -/
theorem stationaryOptObjective_def (x_int : Fin M_Ω → X) (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ)
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp) :
    stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β u m Hbar V =
      ‖u‖ ^ 2 + ‖m‖ ^ 2 + ‖V‖ ^ 2 +
      stationaryDataPenalty γ m_obs γ_V V_obs β
        (fun i ↦ u (x_int i)) (fun i ↦ m (x_int i))
        (dualEval M φ_m_obs m) Hbar (dualEval (DiagProductRKHS X V_comp) φ_V_obs V) := by rfl

section OptFeasible

variable [∀ j, RKHS ℝ (V_comp j) X ℝ]

/-- Collocation PDE feasibility constraint for stationary MFG optimal recovery. -/
def IsStationaryOptFeasible
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp) : Prop :=
  (∀ i : Fin M_Ω, P_op (⇑u) (⇑m) Hbar (⇑V) (x_int i) = 0) ∧
  (∀ j : Fin M_bd, B_op (⇑u) (⇑m) (⇑V) (x_bd j) = 0)

/-- Definitional equation for `IsStationaryOptFeasible`. -/
theorem IsStationaryOptFeasible_def
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp) :
    IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V =
      ((∀ i : Fin M_Ω, P_op (⇑u) (⇑m) Hbar (⇑V) (x_int i) = 0) ∧
      (∀ j : Fin M_bd, B_op (⇑u) (⇑m) (⇑V) (x_bd j) = 0)) := by rfl

@[simp]
theorem IsStationaryOptFeasible_iff
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp) :
    IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V ↔
      (∀ i : Fin M_Ω, P_op (⇑u) (⇑m) Hbar (⇑V) (x_int i) = 0) ∧
      (∀ j : Fin M_bd, B_op (⇑u) (⇑m) (⇑V) (x_bd j) = 0) := by exact Iff.rfl

/-- `SolvesStationaryMFG` on a domain `Ω` implies `IsStationaryOptFeasible` at any collocation
nodes lying in `interior Ω` and `frontier Ω`. -/
theorem solvesStationaryMFG_to_optFeasible [TopologicalSpace X] [MeasureSpace X]
    {Ω : Set X}
    {P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ}
    {B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ}
    {x_int : Fin M_Ω → X} {x_bd : Fin M_bd → X}
    (hx_int : ∀ i, x_int i ∈ interior Ω) (hx_bd : ∀ j, x_bd j ∈ frontier Ω)
    {u : U} {m : M} {Hbar : ℝ} {V : DiagProductRKHS X V_comp}
    (hsol : SolvesStationaryMFG Ω P_op B_op (⇑u) (⇑m) Hbar (⇑V)) :
    IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V :=
  ⟨fun i ↦ hsol.1 (x_int i) (hx_int i), fun j ↦ hsol.2.1 (x_bd j) (hx_bd j)⟩

end OptFeasible

end OptProblem

section Factorization

variable {X U M : Type*} {N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd dP dB : ℕ}
  {V_comp : Fin N_v → Type*} {ι_V_obs : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [RKHS ℝ U X ℝ]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [RKHS ℝ M X ℝ]
  [∀ j, NormedAddCommGroup (V_comp j)] [∀ j, InnerProductSpace ℝ (V_comp j)]
  [∀ j, RKHS ℝ (V_comp j) X ℝ]

/-- Linear-operator factorization predicate: `P_op` and `B_op` factor through pointwise bounded
linear functionals `L_uOm, L_uBd, L_mOm, L_mBd, L_VOm, L_VBd` and continuous nonlinear maps `P_red`
and `B_red`. -/
def FactorsViaLinearOps [TopologicalSpace X] (Ω : Set X)
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)) : Prop :=
  Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × ℝ × (Fin k_VOm → ℝ) ↦
    P_red p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
  Continuous (fun p : (Fin k_uBd → ℝ) × (Fin k_mBd → ℝ) × (Fin k_VBd → ℝ) ↦
    B_red p.1 p.2.1 p.2.2) ∧
  (∀ (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp), ∀ x ∈ interior Ω,
    P_op (⇑u) (⇑m) Hbar (⇑V) x =
      P_red (fun a ↦ L_uOm x a u) (fun a ↦ L_mOm x a m) Hbar (fun a ↦ L_VOm x a V)) ∧
  (∀ (u : U) (m : M) (V : DiagProductRKHS X V_comp), ∀ x ∈ frontier Ω,
    B_op (⇑u) (⇑m) (⇑V) x =
      B_red (fun a ↦ L_uBd x a u) (fun a ↦ L_mBd x a m) (fun a ↦ L_VBd x a V))

/-- Definitional equation for `FactorsViaLinearOps`. -/
theorem FactorsViaLinearOps_def [TopologicalSpace X] (Ω : Set X)
    (P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ)
    (B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ)
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)) :
    FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red =
      (Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × ℝ × (Fin k_VOm → ℝ) ↦
        P_red p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      Continuous (fun p : (Fin k_uBd → ℝ) × (Fin k_mBd → ℝ) × (Fin k_VBd → ℝ) ↦
        B_red p.1 p.2.1 p.2.2) ∧
      (∀ (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp), ∀ x ∈ interior Ω,
        P_op (⇑u) (⇑m) Hbar (⇑V) x =
          P_red (fun a ↦ L_uOm x a u) (fun a ↦ L_mOm x a m) Hbar (fun a ↦ L_VOm x a V)) ∧
      (∀ (u : U) (m : M) (V : DiagProductRKHS X V_comp), ∀ x ∈ frontier Ω,
        B_op (⇑u) (⇑m) (⇑V) x =
          B_red (fun a ↦ L_uBd x a u) (fun a ↦ L_mBd x a m) (fun a ↦ L_VBd x a V))) := by rfl

/-- Combined functional vector `\boldsymbol{\phi}^u = (\boldsymbol{\delta}^\Omega,`
`\boldsymbol{\delta}^{\partial\Omega}, \widetilde{\boldsymbol{\phi}}^u)` on `U`. -/
def stationaryPhiU (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ)) :
    ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → (U →L[ℝ] ℝ) :=
  Sum.elim
    (Sum.elim (fun i ↦ RKHS.eval U (x_int i)) (fun j ↦ RKHS.eval U (x_bd j)))
    (Sum.elim (fun p ↦ L_uOm (x_int p.1) p.2) (fun p ↦ L_uBd (x_bd p.1) p.2))

/-- Definitional equation for `stationaryPhiU`. -/
theorem stationaryPhiU_def (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ)) :
    stationaryPhiU x_int x_bd L_uOm L_uBd =
      Sum.elim
        (Sum.elim (fun i ↦ RKHS.eval U (x_int i)) (fun j ↦ RKHS.eval U (x_bd j)))
        (Sum.elim (fun p ↦ L_uOm (x_int p.1) p.2) (fun p ↦ L_uBd (x_bd p.1) p.2)) := by rfl

/-- Combined functional vector `\boldsymbol{\phi}^m = (\boldsymbol{\delta}^\Omega,`
`\boldsymbol{\delta}^{\partial\Omega}, \boldsymbol{\phi}^o, \widetilde{\boldsymbol{\phi}}^m)`
on `M`. -/
def stationaryPhiM (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)) :
    (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → (M →L[ℝ] ℝ) :=
  Sum.elim
    (Sum.elim
      (Sum.elim (fun i ↦ RKHS.eval M (x_int i)) (fun j ↦ RKHS.eval M (x_bd j)))
      φ_m_obs)
    (Sum.elim (fun p ↦ L_mOm (x_int p.1) p.2) (fun p ↦ L_mBd (x_bd p.1) p.2))

/-- Definitional equation for `stationaryPhiM`. -/
theorem stationaryPhiM_def (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)) :
    stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd =
      Sum.elim
        (Sum.elim
          (Sum.elim (fun i ↦ RKHS.eval M (x_int i)) (fun j ↦ RKHS.eval M (x_bd j)))
          φ_m_obs)
        (Sum.elim (fun p ↦ L_mOm (x_int p.1) p.2) (fun p ↦ L_mBd (x_bd p.1) p.2)) := by rfl

/-- Combined functional vector `\boldsymbol{\phi}^{\boldsymbol{V}} =`
`(\widetilde{\boldsymbol{\phi}}^{\boldsymbol{V}}, \Psi)` on `DiagProductRKHS X V_comp`. -/
def stationaryPhiV (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ)) :
    (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) →
      (DiagProductRKHS X V_comp →L[ℝ] ℝ) :=
  Sum.elim
    (Sum.elim (fun p ↦ L_VOm (x_int p.1) p.2) (fun p ↦ L_VBd (x_bd p.1) p.2))
    φ_V_obs

omit [∀ j, RKHS ℝ (V_comp j) X ℝ] in
/-- Definitional equation for `stationaryPhiV`. -/
theorem stationaryPhiV_def (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ)) :
    stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs =
      Sum.elim
        (Sum.elim (fun p ↦ L_VOm (x_int p.1) p.2) (fun p ↦ L_VBd (x_bd p.1) p.2))
        φ_V_obs := by rfl

/-- Pack latent coordinates `z = (z^{(1),\Omega}, z^{(1),\partial\Omega}, z^{(2)})`. -/
def zPack (z₁Om : Fin M_Ω → ℝ) (z₁Bd : Fin M_bd → ℝ)
    (z₂ : (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ) :
    ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ :=
  Sum.elim (Sum.elim z₁Om z₁Bd) z₂

/-- Definitional equation for `zPack`. -/
theorem zPack_def (z₁Om : Fin M_Ω → ℝ) (z₁Bd : Fin M_bd → ℝ)
    (z₂ : (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ) :
    zPack z₁Om z₁Bd z₂ = Sum.elim (Sum.elim z₁Om z₁Bd) z₂ := by rfl

/-- Pack latent coordinates
`\rho = (\rho^{(1),\Omega}, \rho^{(1),\partial\Omega}, \rho^{(2)}, \rho^{(3)})`. -/
def ρPack (ρ₁Om : Fin M_Ω → ℝ) (ρ₁Bd : Fin M_bd → ℝ) (ρ₂ : Fin N_m → ℝ)
    (ρ₃ : (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ) :
    (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ :=
  Sum.elim (Sum.elim (Sum.elim ρ₁Om ρ₁Bd) ρ₂) ρ₃

/-- Definitional equation for `ρPack`. -/
theorem ρPack_def (ρ₁Om : Fin M_Ω → ℝ) (ρ₁Bd : Fin M_bd → ℝ) (ρ₂ : Fin N_m → ℝ)
    (ρ₃ : (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ) :
    ρPack ρ₁Om ρ₁Bd ρ₂ ρ₃ = Sum.elim (Sum.elim (Sum.elim ρ₁Om ρ₁Bd) ρ₂) ρ₃ := by rfl

/-- Pack latent coordinates `v = (v^{(1)}, v^{(2)})`. -/
def vPack (v₁ : (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ)
    (v₂ : ι_V_obs → ℝ) :
    (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ :=
  Sum.elim v₁ v₂

/-- Definitional equation for `vPack`. -/
theorem vPack_def (v₁ : (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ)
    (v₂ : ι_V_obs → ℝ) :
    vPack v₁ v₂ = Sum.elim v₁ v₂ := by rfl

/-- Extract `z^{(1),\Omega}` from a packed `z`. -/
def zPart1Om (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕
    ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) : Fin M_Ω → ℝ :=
  fun i ↦ z (Sum.inl (Sum.inl i))

/-- Definitional equation for `zPart1Om`. -/
theorem zPart1Om_def (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕
    ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) :
    zPart1Om z = fun i ↦ z (Sum.inl (Sum.inl i)) := by rfl

@[simp]
theorem zPart1Om_apply (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕
    ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) (i : Fin M_Ω) :
    zPart1Om z i = z (Sum.inl (Sum.inl i)) := by rfl

/-- Extract `z^{(2)}` from a packed `z`. -/
def zPart2 (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕
    ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) :
    (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ :=
  fun p ↦ z (Sum.inr p)

/-- Definitional equation for `zPart2`. -/
theorem zPart2_def (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕
    ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ) :
    zPart2 z = fun p ↦ z (Sum.inr p) := by rfl

@[simp]
theorem zPart2_apply (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕
    ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (p : (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd)) :
    zPart2 z p = z (Sum.inr p) := by rfl

/-- Extract `\rho^{(1),\Omega}` from a packed `\rho`. -/
def ρPart1Om (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) : Fin M_Ω → ℝ :=
  fun i ↦ ρ (Sum.inl (Sum.inl (Sum.inl i)))

/-- Definitional equation for `ρPart1Om`. -/
theorem ρPart1Om_def (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) :
    ρPart1Om ρ = fun i ↦ ρ (Sum.inl (Sum.inl (Sum.inl i))) := by rfl

@[simp]
theorem ρPart1Om_apply (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) (i : Fin M_Ω) :
    ρPart1Om ρ i = ρ (Sum.inl (Sum.inl (Sum.inl i))) := by rfl

/-- Extract `\rho^{(2)}` from a packed `\rho`. -/
def ρPart2 (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) : Fin N_m → ℝ :=
  fun l ↦ ρ (Sum.inl (Sum.inr l))

/-- Definitional equation for `ρPart2`. -/
theorem ρPart2_def (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) :
    ρPart2 ρ = fun l ↦ ρ (Sum.inl (Sum.inr l)) := by rfl

@[simp]
theorem ρPart2_apply (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) (l : Fin N_m) :
    ρPart2 ρ l = ρ (Sum.inl (Sum.inr l)) := by rfl

/-- Extract `\rho^{(3)}` from a packed `\rho`. -/
def ρPart3 (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) :
    (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ :=
  fun p ↦ ρ (Sum.inr p)

/-- Definitional equation for `ρPart3`. -/
theorem ρPart3_def (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ) :
    ρPart3 ρ = fun p ↦ ρ (Sum.inr p) := by rfl

@[simp]
theorem ρPart3_apply (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
    ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (p : (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd)) :
    ρPart3 ρ p = ρ (Sum.inr p) := by rfl

/-- Extract `v^{(1)}` from a packed `v`. -/
def vPart1 (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ :=
  fun p ↦ v (Sum.inl p)

/-- Definitional equation for `vPart1`. -/
theorem vPart1_def (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    vPart1 v = fun p ↦ v (Sum.inl p) := by rfl

@[simp]
theorem vPart1_apply (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)
    (p : (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) :
    vPart1 v p = v (Sum.inl p) := by rfl

/-- Extract `v^{(2)}` from a packed `v`. -/
def vPart2 (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    ι_V_obs → ℝ :=
  fun p ↦ v (Sum.inr p)

/-- Definitional equation for `vPart2`. -/
theorem vPart2_def (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    vPart2 v = fun p ↦ v (Sum.inr p) := by rfl

@[simp]
theorem vPart2_apply (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ)
    (p : ι_V_obs) :
    vPart2 v p = v (Sum.inr p) := by rfl

@[simp]
theorem zPart1Om_dualEval (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ)) (u : U) :
    zPart1Om (dualEval U (stationaryPhiU x_int x_bd L_uOm L_uBd) u) = fun i ↦ u (x_int i) := by
  ext i; simp [zPart1Om, stationaryPhiU]

theorem zPart2_dualEval_inl (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ)) (u : U)
    (i : Fin M_Ω) (a : Fin k_uOm) :
    zPart2 (dualEval U (stationaryPhiU x_int x_bd L_uOm L_uBd) u) (Sum.inl (i, a)) =
      L_uOm (x_int i) a u := by
  simp [zPart2, stationaryPhiU]

theorem zPart2_dualEval_inr (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ)) (u : U)
    (j : Fin M_bd) (a : Fin k_uBd) :
    zPart2 (dualEval U (stationaryPhiU x_int x_bd L_uOm L_uBd) u) (Sum.inr (j, a)) =
      L_uBd (x_bd j) a u := by
  simp [zPart2, stationaryPhiU]

@[simp]
theorem ρPart1Om_dualEval (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)) (m : M) :
    ρPart1Om (dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m) =
      fun i ↦ m (x_int i) := by
  ext i; simp [ρPart1Om, stationaryPhiM]

@[simp]
theorem ρPart2_dualEval (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)) (m : M) :
    ρPart2 (dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m) =
      dualEval M φ_m_obs m := by
  ext l; simp [ρPart2, stationaryPhiM]

theorem ρPart3_dualEval_inl (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)) (m : M)
    (i : Fin M_Ω) (a : Fin k_mOm) :
    ρPart3 (dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m) (Sum.inl (i, a)) =
      L_mOm (x_int i) a m := by
  simp [ρPart3, stationaryPhiM]

theorem ρPart3_dualEval_inr (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)) (m : M)
    (j : Fin M_bd) (a : Fin k_mBd) :
    ρPart3 (dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m) (Sum.inr (j, a)) =
      L_mBd (x_bd j) a m := by
  simp [ρPart3, stationaryPhiM]

omit [∀ j, RKHS ℝ (V_comp j) X ℝ] in
theorem vPart1_dualEval_inl (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (V : DiagProductRKHS X V_comp) (i : Fin M_Ω) (a : Fin k_VOm) :
    vPart1 (dualEval (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) V) (Sum.inl (i, a)) =
      L_VOm (x_int i) a V := by
  simp [vPart1, stationaryPhiV]

omit [∀ j, RKHS ℝ (V_comp j) X ℝ] in
theorem vPart1_dualEval_inr (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (V : DiagProductRKHS X V_comp) (j : Fin M_bd) (a : Fin k_VBd) :
    vPart1 (dualEval (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) V) (Sum.inr (j, a)) =
      L_VBd (x_bd j) a V := by
  simp [vPart1, stationaryPhiV]

omit [∀ j, RKHS ℝ (V_comp j) X ℝ] in
@[simp]
theorem vPart2_dualEval (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (V : DiagProductRKHS X V_comp) :
    vPart2 (dualEval (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) V) =
      dualEval (DiagProductRKHS X V_comp) φ_V_obs V := by
  ext p; simp [vPart2, stationaryPhiV]

/-- Nonlinear collocation residual map `G(z^{(2)}, \rho^{(3)}, \overline{H}, v^{(1)})` evaluated
at the interior and boundary nodes. -/
def stationaryNonlinearG
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (z₂ : (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ)
    (ρ₃ : (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ)
    (Hbar : ℝ)
    (v₁ : (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ) :
    (Fin M_Ω → Fin dP → ℝ) × (Fin M_bd → Fin dB → ℝ) :=
  (fun i ↦ P_red (fun a ↦ z₂ (Sum.inl (i, a))) (fun a ↦ ρ₃ (Sum.inl (i, a))) Hbar
      (fun a ↦ v₁ (Sum.inl (i, a))),
   fun j ↦ B_red (fun a ↦ z₂ (Sum.inr (j, a))) (fun a ↦ ρ₃ (Sum.inr (j, a)))
      (fun a ↦ v₁ (Sum.inr (j, a))))

/-- Definitional equation for `stationaryNonlinearG`. -/
theorem stationaryNonlinearG_def
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (z₂ : (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ)
    (ρ₃ : (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ)
    (Hbar : ℝ)
    (v₁ : (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ) :
    stationaryNonlinearG P_red B_red z₂ ρ₃ Hbar v₁ =
      (fun i ↦ P_red (fun a ↦ z₂ (Sum.inl (i, a))) (fun a ↦ ρ₃ (Sum.inl (i, a))) Hbar
          (fun a ↦ v₁ (Sum.inl (i, a))),
       fun j ↦ B_red (fun a ↦ z₂ (Sum.inr (j, a))) (fun a ↦ ρ₃ (Sum.inr (j, a)))
          (fun a ↦ v₁ (Sum.inr (j, a)))) := by rfl

/-- Continuity of `stationaryNonlinearG` from continuity of `P_red` and `B_red`. -/
theorem continuous_stationaryNonlinearG
    {P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ)}
    {B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)}
    (hP : Continuous (fun p : (Fin k_uOm → ℝ) × (Fin k_mOm → ℝ) × ℝ × (Fin k_VOm → ℝ) ↦
      P_red p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hB : Continuous (fun p : (Fin k_uBd → ℝ) × (Fin k_mBd → ℝ) × (Fin k_VBd → ℝ) ↦
      B_red p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ) ×
        ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ) × ℝ ×
        ((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ) ↦
      stationaryNonlinearG P_red B_red p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [stationaryNonlinearG_def]
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i ↦ ?_
    exact hP.comp (Continuous.prodMk
      (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_fst)
      (Continuous.prodMk
        (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_fst.comp continuous_snd))
        (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
          (continuous_pi fun _ ↦ (continuous_apply _).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  · refine continuous_pi fun j ↦ ?_
    exact hB.comp (Continuous.prodMk
      (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_fst)
      (Continuous.prodMk
        (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_fst.comp continuous_snd))
        (continuous_pi fun _ ↦ (continuous_apply _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

/-- Compact collocation feasibility `G(z^{(2)}, \rho^{(3)}, \overline{H}, v^{(1)}) = 0`. -/
def IsStationaryCptFeasible
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (z₂ : (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ)
    (ρ₃ : (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ)
    (Hbar : ℝ)
    (v₁ : (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ) : Prop :=
  stationaryNonlinearG P_red B_red z₂ ρ₃ Hbar v₁ = 0

/-- Definitional equation for `IsStationaryCptFeasible`. -/
theorem IsStationaryCptFeasible_def
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (z₂ : (Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd) → ℝ)
    (ρ₃ : (Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd) → ℝ)
    (Hbar : ℝ)
    (v₁ : (Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd) → ℝ) :
    IsStationaryCptFeasible P_red B_red z₂ ρ₃ Hbar v₁ =
      (stationaryNonlinearG P_red B_red z₂ ρ₃ Hbar v₁ = 0) := by rfl

/-- Exact equivalence between `IsStationaryOptFeasible` and compact `IsStationaryCptFeasible`
under `FactorsViaLinearOps`. -/
theorem isStationaryOptFeasible_iff_cpt [TopologicalSpace X] {Ω : Set X}
    {P_op : (X → ℝ) → (X → ℝ) → ℝ → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dP → ℝ}
    {B_op : (X → ℝ) → (X → ℝ) → (X → EuclideanSpace ℝ (Fin N_v)) → X → Fin dB → ℝ}
    {L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)} {L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ)}
    {L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)} {L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ)}
    {L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ)}
    {L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ)}
    {P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ)}
    {B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ)}
    (hfac : FactorsViaLinearOps Ω P_op B_op L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd P_red B_red)
    {x_int : Fin M_Ω → X} {x_bd : Fin M_bd → X}
    (hx_int : ∀ i, x_int i ∈ interior Ω) (hx_bd : ∀ j, x_bd j ∈ frontier Ω)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp) :
    IsStationaryOptFeasible (V_comp := V_comp) P_op B_op x_int x_bd u m Hbar V ↔
      IsStationaryCptFeasible P_red B_red
        (zPart2 (dualEval U (stationaryPhiU x_int x_bd L_uOm L_uBd) u))
        (ρPart3 (dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m))
        Hbar
        (vPart1 (dualEval (DiagProductRKHS X V_comp)
          (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) V)) := by
  rw [IsStationaryOptFeasible_iff, IsStationaryCptFeasible_def, stationaryNonlinearG_def]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply,
    zPart2_dualEval_inl, zPart2_dualEval_inr, ρPart3_dualEval_inl, ρPart3_dualEval_inr,
    vPart1_dualEval_inl, vPart1_dualEval_inr]
  refine ⟨fun ⟨hP, hB⟩ ↦ ⟨fun i a ↦ ?_, fun j b ↦ ?_⟩,
    fun ⟨hP, hB⟩ ↦ ⟨fun i a ↦ ?_, fun j b ↦ ?_⟩⟩
  · have hi := hP i a
    rwa [hfac.2.2.1 u m Hbar V (x_int i) (hx_int i)] at hi
  · have hj := hB j b
    rwa [hfac.2.2.2 u m V (x_bd j) (hx_bd j)] at hj
  · rw [hfac.2.2.1 u m Hbar V (x_int i) (hx_int i)]
    exact hP i a
  · rw [hfac.2.2.2 u m V (x_bd j) (hx_bd j)]
    exact hB j b

end Factorization

section FiniteDimReformulation

variable {X U M : Type*} {N_v M_Ω M_bd N_m k_uOm k_uBd k_mOm k_mBd k_VOm k_VBd dP dB : ℕ}
  {V_comp : Fin N_v → Type*} {ι_V_obs : Type*} [Fintype ι_V_obs] [DecidableEq ι_V_obs]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [RKHS ℝ U X ℝ]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M X ℝ]
  [∀ j, NormedAddCommGroup (V_comp j)] [∀ j, InnerProductSpace ℝ (V_comp j)]

section WithCompleteV

variable [∀ j, CompleteSpace (V_comp j)]

/-- Finite-dimensional Gram-matrix objective function over
`(\boldsymbol{z}, \boldsymbol{\rho}, \overline{H}, \boldsymbol{v})`. -/
def stationaryFinObjective (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (Hbar : ℝ)
    (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) : ℝ :=
  z ⬝ᵥ ((dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd))⁻¹ *ᵥ z) +
  ρ ⬝ᵥ ((dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd))⁻¹ *ᵥ ρ) +
  v ⬝ᵥ ((dualGram (DiagProductRKHS X V_comp)
    (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs))⁻¹ *ᵥ v) +
  stationaryDataPenalty γ m_obs γ_V V_obs β (zPart1Om z) (ρPart1Om ρ) (ρPart2 ρ) Hbar (vPart2 v)

/-- Definitional equation for `stationaryFinObjective`. -/
theorem stationaryFinObjective_def (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (Hbar : ℝ)
    (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β z ρ Hbar v =
      z ⬝ᵥ ((dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd))⁻¹ *ᵥ z) +
      ρ ⬝ᵥ ((dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd))⁻¹ *ᵥ ρ) +
      v ⬝ᵥ ((dualGram (DiagProductRKHS X V_comp)
        (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs))⁻¹ *ᵥ v) +
      stationaryDataPenalty γ m_obs γ_V V_obs β
        (zPart1Om z) (ρPart1Om ρ) (ρPart2 ρ) Hbar (vPart2 v) := by rfl

/-- Exact objective agreement on representer interpolants `dualInterpolant` under positive-definite
Gram matrices. -/
theorem stationaryOptObjective_dualInterpolant_eq (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (hGu : (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef)
    (hGm : (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef)
    (hGV : (dualGram (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef)
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (Hbar : ℝ)
    (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β
        (dualInterpolant U (stationaryPhiU x_int x_bd L_uOm L_uBd) z)
        (dualInterpolant M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ρ) Hbar
        (dualInterpolant (DiagProductRKHS X V_comp)
          (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) v) =
      stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β z ρ Hbar v := by
  rw [stationaryOptObjective_def, stationaryFinObjective_def,
    norm_dualInterpolant_sq hGu z, norm_dualInterpolant_sq hGm ρ, norm_dualInterpolant_sq hGV v]
  have hz1 : (fun i ↦ (dualInterpolant U (stationaryPhiU x_int x_bd L_uOm L_uBd) z) (x_int i)) =
      zPart1Om z := by
    rw [← zPart1Om_dualEval x_int x_bd L_uOm L_uBd, dualEval_dualInterpolant hGu z]
  have hm1 : (fun i ↦ (dualInterpolant M
        (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ρ) (x_int i)) = ρPart1Om ρ := by
    rw [← ρPart1Om_dualEval x_int x_bd φ_m_obs L_mOm L_mBd, dualEval_dualInterpolant hGm ρ]
  have hm2 : dualEval M φ_m_obs
      (dualInterpolant M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) ρ) = ρPart2 ρ := by
    rw [← ρPart2_dualEval x_int x_bd φ_m_obs L_mOm L_mBd, dualEval_dualInterpolant hGm ρ]
  have hv2 : dualEval (DiagProductRKHS X V_comp) φ_V_obs
      (dualInterpolant (DiagProductRKHS X V_comp)
        (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) v) = vPart2 v := by
    rw [← vPart2_dualEval x_int x_bd L_VOm L_VBd φ_V_obs, dualEval_dualInterpolant hGV v]
  rw [hz1, hm1, hm2, hv2]

/-- Objective lower bound between arbitrary feasible `(u, m, Hbar, V)` and the finite-dimensional
Gram-matrix objective evaluated at its latent evaluations `(z, \rho, \overline{H}, v)` under
positive-definite Gram matrices. -/
theorem stationaryFinObjective_eval_le_stationaryOptObjective (x_int : Fin M_Ω → X)
    (x_bd : Fin M_bd → X) (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (hGu : (dualGram U (stationaryPhiU x_int x_bd L_uOm L_uBd)).PosDef)
    (hGm : (dualGram M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd)).PosDef)
    (hGV : (dualGram (DiagProductRKHS X V_comp)
      (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs)).PosDef)
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β : ℝ)
    (u : U) (m : M) (Hbar : ℝ) (V : DiagProductRKHS X V_comp) :
    stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β
        (dualEval U (stationaryPhiU x_int x_bd L_uOm L_uBd) u)
        (dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m)
        Hbar
        (dualEval (DiagProductRKHS X V_comp) (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) V) ≤
      stationaryOptObjective x_int φ_m_obs γ m_obs φ_V_obs γ_V V_obs β u m Hbar V := by
  rw [stationaryFinObjective_def, stationaryOptObjective_def]
  simp only [zPart1Om_dualEval, ρPart1Om_dualEval, ρPart2_dualEval, vPart2_dualEval]
  have h1 := norm_dualInterpolant_sq_le hGu
    (dualEval U (stationaryPhiU x_int x_bd L_uOm L_uBd) u) rfl
  have h2 := norm_dualInterpolant_sq_le hGm
    (dualEval M (stationaryPhiM x_int x_bd φ_m_obs L_mOm L_mBd) m) rfl
  have h3 := norm_dualInterpolant_sq_le hGV
    (dualEval (DiagProductRKHS X V_comp) (stationaryPhiV x_int x_bd L_VOm L_VBd φ_V_obs) V) rfl
  rw [norm_dualInterpolant_sq hGu] at h1
  rw [norm_dualInterpolant_sq hGm] at h2
  rw [norm_dualInterpolant_sq hGV] at h3
  linarith

/-- Penalty-relaxed finite-dimensional objective with quadratic PDE residual penalty parameter
`α`. -/
def stationaryFinRelaxObjective (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β α : ℝ)
    (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (Hbar : ℝ)
    (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) : ℝ :=
  stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
    γ m_obs γ_V V_obs β z ρ Hbar v +
  α * ((∑ i : Fin M_Ω, ∑ a : Fin dP,
        (stationaryNonlinearG P_red B_red (zPart2 z) (ρPart3 ρ) Hbar (vPart1 v)).1 i a ^ 2) +
      (∑ j : Fin M_bd, ∑ b : Fin dB,
        (stationaryNonlinearG P_red B_red (zPart2 z) (ρPart3 ρ) Hbar (vPart1 v)).2 j b ^ 2))

/-- Definitional equation for `stationaryFinRelaxObjective`. -/
theorem stationaryFinRelaxObjective_def (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β α : ℝ)
    (z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ)
    (ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ)
    (Hbar : ℝ)
    (v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ) :
    stationaryFinRelaxObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        P_red B_red γ m_obs γ_V V_obs β α z ρ Hbar v =
      stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β z ρ Hbar v +
      α * ((∑ i : Fin M_Ω, ∑ a : Fin dP,
            (stationaryNonlinearG P_red B_red (zPart2 z) (ρPart3 ρ) Hbar (vPart1 v)).1 i a ^ 2) +
          (∑ j : Fin M_bd, ∑ b : Fin dB,
            (stationaryNonlinearG P_red B_red (zPart2 z) (ρPart3 ρ) Hbar (vPart1 v)).2 j b ^ 2)) :=
  by rfl

/-- On the constraint set `IsStationaryCptFeasible`, the relaxed objective agrees with
`stationaryFinObjective`. -/
theorem stationaryFinRelaxObjective_eq_of_feasible (x_int : Fin M_Ω → X) (x_bd : Fin M_bd → X)
    (φ_m_obs : Fin N_m → (M →L[ℝ] ℝ))
    (L_uOm : X → Fin k_uOm → (U →L[ℝ] ℝ)) (L_uBd : X → Fin k_uBd → (U →L[ℝ] ℝ))
    (L_mOm : X → Fin k_mOm → (M →L[ℝ] ℝ)) (L_mBd : X → Fin k_mBd → (M →L[ℝ] ℝ))
    (L_VOm : X → Fin k_VOm → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (L_VBd : X → Fin k_VBd → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (φ_V_obs : ι_V_obs → (DiagProductRKHS X V_comp →L[ℝ] ℝ))
    (P_red : (Fin k_uOm → ℝ) → (Fin k_mOm → ℝ) → ℝ → (Fin k_VOm → ℝ) → (Fin dP → ℝ))
    (B_red : (Fin k_uBd → ℝ) → (Fin k_mBd → ℝ) → (Fin k_VBd → ℝ) → (Fin dB → ℝ))
    (γ : ℝ) (m_obs : Fin N_m → ℝ) (γ_V : ι_V_obs → ℝ) (V_obs : ι_V_obs → ℝ) (β α : ℝ)
    {z : ((Fin M_Ω ⊕ Fin M_bd) ⊕ ((Fin M_Ω × Fin k_uOm) ⊕ (Fin M_bd × Fin k_uBd))) → ℝ}
    {ρ : (((Fin M_Ω ⊕ Fin M_bd) ⊕ Fin N_m) ⊕
      ((Fin M_Ω × Fin k_mOm) ⊕ (Fin M_bd × Fin k_mBd))) → ℝ}
    {Hbar : ℝ}
    {v : (((Fin M_Ω × Fin k_VOm) ⊕ (Fin M_bd × Fin k_VBd)) ⊕ ι_V_obs) → ℝ}
    (hfeas : IsStationaryCptFeasible P_red B_red (zPart2 z) (ρPart3 ρ) Hbar (vPart1 v)) :
    stationaryFinRelaxObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        P_red B_red γ m_obs γ_V V_obs β α z ρ Hbar v =
      stationaryFinObjective x_int x_bd φ_m_obs L_uOm L_uBd L_mOm L_mBd L_VOm L_VBd φ_V_obs
        γ m_obs γ_V V_obs β z ρ Hbar v := by
  rw [IsStationaryCptFeasible_def] at hfeas
  simp [stationaryFinRelaxObjective_def, hfeas]

end WithCompleteV

end FiniteDimReformulation

end StationaryOptimalRecovery

/-! ### 3. Nugget Regularization and Cholesky Factorization (`Remark \ref{rmk1dnugget}`) -/

section NuggetCholesky

/-- Adding a positive multiple `η • R` of a positive-definite nugget matrix `R` to any dual Gram
matrix yields a strictly positive-definite regularized Gram matrix. -/
theorem posDef_dualGram_add_nugget {U ι : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U]
    (φ : ι → (U →L[ℝ] ℝ)) {R : Matrix ι ι ℝ} (hR : R.PosDef) {η : ℝ} (hη : 0 < η) :
    (dualGram U φ + η • R).PosDef := by
  rw [add_comm]
  exact (hR.smul hη).add_posSemidef (posSemidef_dualGram U φ)

/-- A two-block diagonal matrix `Matrix.fromBlocks R₁ 0 0 R₂` with positive-definite blocks on
finite index types is positive definite. -/
theorem posDef_fromBlocks_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {R₁ : Matrix ι₁ ι₁ ℝ} {R₂ : Matrix ι₂ ι₂ ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    (Matrix.fromBlocks R₁ 0 0 R₂).PosDef := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa using hR₁.isHermitian.apply i j
    · simp
    · simp
    · simpa using hR₂.isHermitian.apply i j
  · set x₁ : ι₁ → ℝ := fun i ↦ x (Sum.inl i)
    set x₂ : ι₂ → ℝ := fun j ↦ x (Sum.inr j)
    have hquad : star x ⬝ᵥ (Matrix.fromBlocks R₁ 0 0 R₂ *ᵥ x) =
        star x₁ ⬝ᵥ (R₁ *ᵥ x₁) + star x₂ ⬝ᵥ (R₂ *ᵥ x₂) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, star_trivial,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul]
      simp [x₁, x₂, Finset.mul_sum]
    rw [hquad]
    have hx_or : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext p
      rcases p with i | j
      · exact congrFun h.1 i
      · exact congrFun h.2 j
    rcases hx_or with h1 | h2
    · exact add_pos_of_pos_of_nonneg (hR₁.dotProduct_mulVec_pos h1)
        (hR₂.posSemidef.dotProduct_mulVec_nonneg x₂)
    · exact add_pos_of_nonneg_of_pos (hR₁.posSemidef.dotProduct_mulVec_nonneg x₁)
        (hR₂.dotProduct_mulVec_pos h2)

/-- Cholesky decomposition of the regularized Gram matrix `dualGram U φ + η • R` into a lower
triangular factor with positive diagonal entries. -/
theorem cholesky_dualGram_add_nugget {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {p : ℕ}
    (φ : Fin p → (U →L[ℝ] ℝ)) {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    {η : ℝ} (hη : 0 < η) :
    ∃ L : TauCeti.PosDiagLowerTriangular p, L.1 * L.1ᵀ = dualGram U φ + η • R := by
  have hpd := posDef_dualGram_add_nugget φ hR hη
  let A : TauCeti.PosDefMatrix p :=
    ⟨⟨dualGram U φ + η • R, Matrix.isHermitian_iff_isSelfAdjoint.mp hpd.isHermitian⟩, hpd⟩
  exact ⟨TauCeti.cholesky A, TauCeti.cholesky_mul_transpose A⟩

end NuggetCholesky

end Papers.arxiv_2312_06625

end
