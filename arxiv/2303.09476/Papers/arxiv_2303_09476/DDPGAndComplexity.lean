module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Shehab, Abdullateef Almohamad,
   Mohamed Elsayed, Ahmed Badawy, Tamer Khattab, Nizar Zorba, Mazen Hasna, Daniele Trinchero,
   "Terahertz Multiple Access: A Deep Reinforcement Learning Controlled Multihop IRS Topology",
   arXiv:2303.09476 (v1), https://arxiv.org/abs/2303.09476v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2303_09476.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# DDPG Phase-Control Formulation and Computational Complexity Analysis

Formalization of the Deep Deterministic Policy Gradient (DDPG) Markov decision process mapping,
actor/critic updates, soft target-network contraction, and computational complexity comparisons
between deep reinforcement learning (DRL), block solution, pseudo-inverse, and discretized
exhaustive search. All proofs use only the standard Lean axioms.

## Main declarations

* DDPG mapping and updates: `ddpgStateObj1`, `ddpgStateObj2`, `ddpgActionStep`,
  `ddpgPhaseMatrices`, `ddpgBellmanTarget`, `ddpgCriticLoss`, `ddpgSampledPolicyGradient`,
  `softTargetUpdate`, `norm_softTargetUpdate_sub_left`, and `norm_softTargetUpdate_sub_left_lt`.
* Complexity counts and dominance theorems: `drlHiddenPlusLayersComplexity`, `drlComplexity`,
  `pseudoInverseComplexity`, `blockSolutionComplexity`,
  `blockSolutionComplexity_eq_pseudoInverseComplexity_div`, `blockSolutionComplexity_of_dvd`,
  `exhaustiveSearchComplexity`, `blockSolutionComplexity_le_pseudoInverseComplexity`,
  `blockSolutionComplexity_lt_pseudoInverseComplexity`,
  `drlComplexity_lt_pseudoInverseComplexity`,
  `exists_drlComplexity_lt_pseudoInverseComplexity`,
  `exists_drlComplexity_lt_blockSolutionComplexity`,
  `pseudoInverseComplexity_lt_exhaustiveSearchComplexity`, and
  `pseudoInverseComplexity_lt_exhaustiveSearchComplexity_of_step`.
* Concrete benchmark checks: `paper_params_M18_values`, `paper_params_M18_chain`,
  `paper_params_M64_values`, `paper_params_M64_chain`, and `paper_params_M4_exhaustive_dom`.

## Source correspondence

* `main.tex` (`arXiv:2303.09476v1`):
  * Section V-A (`main.tex:766-873`): state vectors (`main.tex:776-784`),
    exploration action (`main.tex:797-799`), IRS phase matrices (`main.tex:830`), Bellman target
    (`main.tex:857`), critic MSE loss (`main.tex:860`), sampled policy gradient
    (`main.tex:863`), and soft target updates (`main.tex:867-869`).
  * Section V-B (`main.tex:875-909`) and
    Section VI (`main.tex:974, 1097, 1251`): complexity formulas (`main.tex:879, 883, 887, 892`)
    and concrete simulation configurations (`M = N = 4`, `M = N = 18`, `M = N = 64`, `Nblk = 6`,
    `S = 3`, `Ui = 128`, `n = 2`, `Uj = 128`, `Ξ = 72`, `K = 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09476

/-! ### 1. DDPG System Mapping, Updates, and Target Contraction -/

section DDPGMapping

/-- Three-dimensional DDPG state vector `[γ₁, γ₂, pRx]` for the first objective (maximizing
received power of the desired user). -/
@[nolint defsWithUnderscore]
def ddpgStateObj1 (γ₁ γ₂ pRx : ℝ) : Fin 3 → ℝ :=
  ![γ₁, γ₂, pRx]

/-- Definitional expansion of `ddpgStateObj1`. -/
theorem ddpgStateObj1_def (γ₁ γ₂ pRx : ℝ) :
    ddpgStateObj1 γ₁ γ₂ pRx = ![γ₁, γ₂, pRx] := by
  rfl

/-- First component of `ddpgStateObj1`. -/
@[simp]
theorem ddpgStateObj1_zero (γ₁ γ₂ pRx : ℝ) : ddpgStateObj1 γ₁ γ₂ pRx 0 = γ₁ := by
  rw [ddpgStateObj1_def]
  rfl

/-- Second component of `ddpgStateObj1`. -/
@[simp]
theorem ddpgStateObj1_one (γ₁ γ₂ pRx : ℝ) : ddpgStateObj1 γ₁ γ₂ pRx 1 = γ₂ := by
  rw [ddpgStateObj1_def]
  rfl

/-- Third component of `ddpgStateObj1`. -/
@[simp]
theorem ddpgStateObj1_two (γ₁ γ₂ pRx : ℝ) : ddpgStateObj1 γ₁ γ₂ pRx 2 = pRx := by
  rw [ddpgStateObj1_def]
  rfl

/-- Three-dimensional DDPG state vector `[γ₁, γ₂, rSum]` for the second objective (maximizing
multi-user sum rate). -/
@[nolint defsWithUnderscore]
def ddpgStateObj2 (γ₁ γ₂ rSum : ℝ) : Fin 3 → ℝ :=
  ![γ₁, γ₂, rSum]

/-- Definitional expansion of `ddpgStateObj2`. -/
theorem ddpgStateObj2_def (γ₁ γ₂ rSum : ℝ) :
    ddpgStateObj2 γ₁ γ₂ rSum = ![γ₁, γ₂, rSum] := by
  rfl

/-- First component of `ddpgStateObj2`. -/
@[simp]
theorem ddpgStateObj2_zero (γ₁ γ₂ rSum : ℝ) : ddpgStateObj2 γ₁ γ₂ rSum 0 = γ₁ := by
  rw [ddpgStateObj2_def]
  rfl

/-- Second component of `ddpgStateObj2`. -/
@[simp]
theorem ddpgStateObj2_one (γ₁ γ₂ rSum : ℝ) : ddpgStateObj2 γ₁ γ₂ rSum 1 = γ₂ := by
  rw [ddpgStateObj2_def]
  rfl

/-- Third component of `ddpgStateObj2`. -/
@[simp]
theorem ddpgStateObj2_two (γ₁ γ₂ rSum : ℝ) : ddpgStateObj2 γ₁ γ₂ rSum 2 = rSum := by
  rw [ddpgStateObj2_def]
  rfl

/-- Every coordinate of `ddpgStateObj1` built from nonnegative two-user received powers and positive
noise variance is nonnegative. -/
theorem ddpgStateObj1_nonneg_of_powers {P : Fin 2 → ℝ} (hP : ∀ i : Fin 2, 0 ≤ P i)
    {σsq : ℝ} (hσ : 0 < σsq) (i : Fin 3) :
    0 ≤ ddpgStateObj1 (userSINR P σsq 0) (userSINR P σsq 1) (P 0) i := by
  fin_cases i
  · simpa using userSINR_nonneg hP hσ 0
  · simpa using userSINR_nonneg hP hσ 1
  · simpa using hP 0

/-- Every coordinate of `ddpgStateObj2` built from nonnegative two-user received powers and positive
noise variance is nonnegative. -/
theorem ddpgStateObj2_nonneg_of_powers {P : Fin 2 → ℝ} (hP : ∀ i : Fin 2, 0 ≤ P i)
    {σsq : ℝ} (hσ : 0 < σsq) (i : Fin 3) :
    0 ≤ ddpgStateObj2 (userSINR P σsq 0) (userSINR P σsq 1) (sumRate P σsq) i := by
  fin_cases i
  · simpa using userSINR_nonneg hP hσ 0
  · simpa using userSINR_nonneg hP hσ 1
  · simpa using sumRate_nonneg hP hσ

/-- DDPG exploration action `a = μ + noise` combining deterministic actor output `μ` with
Ornstein–Uhlenbeck exploration noise across the `M + N` IRS phase shifts. -/
@[nolint defsWithUnderscore]
def ddpgActionStep {M N : ℕ} (μ : Fin M ⊕ Fin N → ℝ) (noise : Fin M ⊕ Fin N → ℝ) :
    Fin M ⊕ Fin N → ℝ :=
  fun i ↦ μ i + noise i

/-- Definitional expansion of `ddpgActionStep`. -/
theorem ddpgActionStep_def {M N : ℕ} (μ noise : Fin M ⊕ Fin N → ℝ) :
    ddpgActionStep μ noise = fun i ↦ μ i + noise i := by
  rfl

/-- Entrywise evaluation of `ddpgActionStep`. -/
@[simp]
theorem ddpgActionStep_apply {M N : ℕ} (μ noise : Fin M ⊕ Fin N → ℝ)
    (i : Fin M ⊕ Fin N) :
    ddpgActionStep μ noise i = μ i + noise i := by
  rfl

/-- Diagonal IRS phase-shift matrices `(Φ_M, Φ_N)` reshaped from a DDPG phase action vector. -/
@[nolint defsWithUnderscore]
def ddpgPhaseMatrices {M N : ℕ} (action : Fin M ⊕ Fin N → ℝ) :
    Matrix (Fin M) (Fin M) ℂ × Matrix (Fin N) (Fin N) ℂ :=
  (phaseShiftMatrix (fun m ↦ action (.inl m)), phaseShiftMatrix (fun n ↦ action (.inr n)))

/-- Definitional expansion of `ddpgPhaseMatrices`. -/
theorem ddpgPhaseMatrices_def {M N : ℕ} (action : Fin M ⊕ Fin N → ℝ) :
    ddpgPhaseMatrices action =
      (phaseShiftMatrix (fun m ↦ action (.inl m)), phaseShiftMatrix (fun n ↦ action (.inr n))) := by
  rfl

/-- First-IRS phase-shift matrix component of `ddpgPhaseMatrices`. -/
@[simp]
theorem ddpgPhaseMatrices_fst {M N : ℕ} (action : Fin M ⊕ Fin N → ℝ) :
    (ddpgPhaseMatrices action).1 = phaseShiftMatrix (fun m ↦ action (.inl m)) := by
  rw [ddpgPhaseMatrices_def]

/-- Second-IRS phase-shift matrix component of `ddpgPhaseMatrices`. -/
@[simp]
theorem ddpgPhaseMatrices_snd {M N : ℕ} (action : Fin M ⊕ Fin N → ℝ) :
    (ddpgPhaseMatrices action).2 = phaseShiftMatrix (fun n ↦ action (.inr n)) := by
  rw [ddpgPhaseMatrices_def]

/-- The diagonal phase vector of the first IRS matrix produced by `ddpgPhaseMatrices` satisfies
the constant-modulus constraint. -/
theorem ddpgPhaseMatrices_fst_diag_unitModulus {M N : ℕ} (action : Fin M ⊕ Fin N → ℝ) :
    IsUnitModulusReflection (fun m ↦ (ddpgPhaseMatrices action).1 m m) := by
  rw [isUnitModulusReflection_def]
  intro m
  rw [ddpgPhaseMatrices_fst, phaseShiftMatrix_diag,
    ← phaseShiftVec_apply (fun m' ↦ action (.inl m')) m]
  exact norm_sq_phaseShiftVec (fun m' ↦ action (.inl m')) m

/-- The diagonal phase vector of the second IRS matrix produced by `ddpgPhaseMatrices` satisfies
the constant-modulus constraint. -/
theorem ddpgPhaseMatrices_snd_diag_unitModulus {M N : ℕ} (action : Fin M ⊕ Fin N → ℝ) :
    IsUnitModulusReflection (fun n ↦ (ddpgPhaseMatrices action).2 n n) := by
  rw [isUnitModulusReflection_def]
  intro n
  rw [ddpgPhaseMatrices_snd, phaseShiftMatrix_diag,
    ← phaseShiftVec_apply (fun n' ↦ action (.inr n')) n]
  exact norm_sq_phaseShiftVec (fun n' ↦ action (.inr n')) n

/-- Bellman target `r + γ * qNext` for immediate reward `r`, discount factor `gamma`, and
target critic value `qNext`. -/
@[nolint defsWithUnderscore]
def ddpgBellmanTarget (r gamma qNext : ℝ) : ℝ :=
  r + gamma * qNext

/-- Definitional expansion of `ddpgBellmanTarget`. -/
theorem ddpgBellmanTarget_def (r gamma qNext : ℝ) :
    ddpgBellmanTarget r gamma qNext = r + gamma * qNext := by
  rfl

/-- Nonnegativity of `ddpgBellmanTarget` when reward, discount factor, and next Q-value are
nonnegative. -/
theorem ddpgBellmanTarget_nonneg {r gamma qNext : ℝ}
    (hr : 0 ≤ r) (hg : 0 ≤ gamma) (hq : 0 ≤ qNext) :
    0 ≤ ddpgBellmanTarget r gamma qNext := by
  rw [ddpgBellmanTarget_def]
  exact add_nonneg hr (mul_nonneg hg hq)

/-- Mean-squared-error critic loss `(∑ i, (qTarget i - qPred i) ^ 2) / B` over a mini-batch of
size `B`. -/
@[nolint defsWithUnderscore]
def ddpgCriticLoss {B : ℕ} (qTarget qPred : Fin B → ℝ) : ℝ :=
  (∑ i : Fin B, (qTarget i - qPred i) ^ 2) / B

/-- Definitional expansion of `ddpgCriticLoss`. -/
theorem ddpgCriticLoss_def {B : ℕ} (qTarget qPred : Fin B → ℝ) :
    ddpgCriticLoss qTarget qPred = (∑ i : Fin B, (qTarget i - qPred i) ^ 2) / B := by
  rfl

/-- The critic MSE loss is always nonnegative. -/
theorem ddpgCriticLoss_nonneg {B : ℕ} (qTarget qPred : Fin B → ℝ) :
    0 ≤ ddpgCriticLoss qTarget qPred := by
  rw [ddpgCriticLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg B)

/-- When `qTarget = qPred`, the critic MSE loss vanishes. -/
@[simp]
theorem ddpgCriticLoss_self {B : ℕ} (q : Fin B → ℝ) :
    ddpgCriticLoss q q = 0 := by
  rw [ddpgCriticLoss_def]
  simp

/-- On a nonempty mini-batch (`0 < B`), `ddpgCriticLoss` vanishes if and only if target and
predicted Q-values agree on every sample. -/
theorem ddpgCriticLoss_eq_zero_iff {B : ℕ} (hB : 0 < B) (qTarget qPred : Fin B → ℝ) :
    ddpgCriticLoss qTarget qPred = 0 ↔ ∀ i : Fin B, qTarget i = qPred i := by
  rw [ddpgCriticLoss_def]
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rw [div_eq_zero_iff, or_iff_left hBpos.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- Sampled DDPG policy gradient over a mini-batch of states `s : Fin B → S`, given critic `Q`
and actor `μ` at actor parameter `θ`. -/
@[nolint defsWithUnderscore]
def ddpgSampledPolicyGradient {S A Θ : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {B : ℕ} (Q : S → A → ℝ) (μ : S → Θ → A) (s : Fin B → S) (θ : Θ) : Θ →L[ℝ] ℝ :=
  ((B : ℝ)⁻¹) • ∑ i : Fin B, (fderiv ℝ (Q (s i)) (μ (s i) θ)).comp (fderiv ℝ (μ (s i)) θ)

/-- Definitional expansion of `ddpgSampledPolicyGradient`. -/
theorem ddpgSampledPolicyGradient_def {S A Θ : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {B : ℕ} (Q : S → A → ℝ) (μ : S → Θ → A) (s : Fin B → S) (θ : Θ) :
    ddpgSampledPolicyGradient Q μ s θ =
      ((B : ℝ)⁻¹) • ∑ i : Fin B, (fderiv ℝ (Q (s i)) (μ (s i) θ)).comp (fderiv ℝ (μ (s i)) θ) := by
  rfl

/-- By the chain rule and linearity of the Fréchet derivative, `ddpgSampledPolicyGradient` equals
the derivative of the mini-batch average critic objective `ϑ ↦ B⁻¹ * ∑ i, Q (s i) (μ (s i) ϑ)`. -/
theorem ddpgSampledPolicyGradient_eq_fderiv_avg {S A Θ : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {B : ℕ} (Q : S → A → ℝ) (μ : S → Θ → A) (s : Fin B → S) (θ : Θ)
    (hQ : ∀ i : Fin B, DifferentiableAt ℝ (Q (s i)) (μ (s i) θ))
    (hμ : ∀ i : Fin B, DifferentiableAt ℝ (μ (s i)) θ) :
    ddpgSampledPolicyGradient Q μ s θ =
      fderiv ℝ (fun ϑ ↦ (B : ℝ)⁻¹ * ∑ i : Fin B, Q (s i) (μ (s i) ϑ)) θ := by
  have hcomp : ∀ i : Fin B, DifferentiableAt ℝ (fun ϑ ↦ Q (s i) (μ (s i) ϑ)) θ :=
    fun i ↦ (hQ i).comp θ (hμ i)
  have hsumDiff : DifferentiableAt ℝ (fun ϑ ↦ ∑ i : Fin B, Q (s i) (μ (s i) ϑ)) θ :=
    DifferentiableAt.fun_sum fun i _ ↦ hcomp i
  have hsumFderiv :
      fderiv ℝ (fun ϑ ↦ ∑ i : Fin B, Q (s i) (μ (s i) ϑ)) θ =
        ∑ i : Fin B, fderiv ℝ (fun ϑ ↦ Q (s i) (μ (s i) ϑ)) θ :=
    fderiv_fun_sum fun i _ ↦ hcomp i
  rw [ddpgSampledPolicyGradient_def]
  have hsmul :
      fderiv ℝ (fun ϑ ↦ (B : ℝ)⁻¹ * ∑ i : Fin B, Q (s i) (μ (s i) ϑ)) θ =
        ((B : ℝ)⁻¹) • fderiv ℝ (fun ϑ ↦ ∑ i : Fin B, Q (s i) (μ (s i) ϑ)) θ :=
    fderiv_const_smul hsumDiff (B : ℝ)⁻¹
  rw [hsmul, hsumFderiv]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (fderiv_comp θ (hQ i) (hμ i)).symm

/-- Polyak (soft) target-network parameter update `τ • θ + (1 - τ) • θ'` interpolating online
parameters `θ` and target parameters `θ'`. -/
@[nolint defsWithUnderscore]
def softTargetUpdate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : ℝ) (θ θ' : V) : V :=
  τ • θ + (1 - τ) • θ'

/-- Definitional expansion of `softTargetUpdate`. -/
theorem softTargetUpdate_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : ℝ) (θ θ' : V) :
    softTargetUpdate τ θ θ' = τ • θ + (1 - τ) • θ' := by
  rfl

/-- Any parameter vector `θ` is a fixed point of `softTargetUpdate`. -/
@[simp]
theorem softTargetUpdate_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : ℝ) (θ : V) :
    softTargetUpdate τ θ θ = θ := by
  rw [softTargetUpdate_def, ← add_smul, add_sub_cancel, one_smul]

/-- With `τ = 0`, `softTargetUpdate` leaves `θ'` unchanged. -/
@[simp]
theorem softTargetUpdate_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ θ' : V) :
    softTargetUpdate 0 θ θ' = θ' := by
  rw [softTargetUpdate_def, zero_smul, zero_add, sub_zero, one_smul]

/-- With `τ = 1`, `softTargetUpdate` performs a hard target copy `θ`. -/
@[simp]
theorem softTargetUpdate_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ θ' : V) :
    softTargetUpdate 1 θ θ' = θ := by
  rw [softTargetUpdate_def, one_smul, sub_self, zero_smul, add_zero]

/-- Residual difference between the soft-updated target parameter and the online parameter `θ`. -/
theorem softTargetUpdate_sub_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : ℝ) (θ θ' : V) :
    softTargetUpdate τ θ θ' - θ = (1 - τ) • (θ' - θ) := by
  rw [softTargetUpdate_def, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
  abel

/-- Exact norm identity `‖softTargetUpdate τ θ θ' - θ‖ = |1 - τ| * ‖θ' - θ‖`. -/
theorem norm_softTargetUpdate_sub_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (θ θ' : V) :
    ‖softTargetUpdate τ θ θ' - θ‖ = |1 - τ| * ‖θ' - θ‖ := by
  rw [softTargetUpdate_sub_left, norm_smul, Real.norm_eq_abs]

/-- Non-expansiveness of `softTargetUpdate` toward `θ` for `0 ≤ τ ≤ 2`. -/
theorem norm_softTargetUpdate_sub_left_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ : ℝ} (h0 : 0 ≤ τ) (h2 : τ ≤ 2) (θ θ' : V) :
    ‖softTargetUpdate τ θ θ' - θ‖ ≤ ‖θ' - θ‖ := by
  rw [norm_softTargetUpdate_sub_left]
  have habs : |1 - τ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |1 - τ| * ‖θ' - θ‖ ≤ 1 * ‖θ' - θ‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = ‖θ' - θ‖ := one_mul _

/-- Strict contraction of `softTargetUpdate` toward `θ` whenever `0 < τ < 2` and `θ' ≠ θ`. -/
theorem norm_softTargetUpdate_sub_left_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ : ℝ} (h0 : 0 < τ) (h2 : τ < 2) {θ θ' : V} (hne : θ' ≠ θ) :
    ‖softTargetUpdate τ θ θ' - θ‖ < ‖θ' - θ‖ := by
  rw [norm_softTargetUpdate_sub_left]
  have habs : |1 - τ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hnorm : 0 < ‖θ' - θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  calc
    |1 - τ| * ‖θ' - θ‖ < 1 * ‖θ' - θ‖ := mul_lt_mul_of_pos_right habs hnorm
    _ = ‖θ' - θ‖ := one_mul _

end DDPGMapping

/-! ### 2. Computational Complexity Counts and Asymptotic Comparisons -/

section ComplexityAnalysis

/-- Forward-pass layer multiplication complexity `S * Ui + n * Ui * Uj + Uj * A` of an actor
multi-layer perceptron before the output action selection step. -/
@[nolint defsWithUnderscore]
def drlHiddenPlusLayersComplexity (S Ui n Uj A : ℕ) : ℕ :=
  S * Ui + n * Ui * Uj + Uj * A

/-- Definitional expansion of `drlHiddenPlusLayersComplexity`. -/
theorem drlHiddenPlusLayersComplexity_def (S Ui n Uj A : ℕ) :
    drlHiddenPlusLayersComplexity S Ui n Uj A = S * Ui + n * Ui * Uj + Uj * A := by
  rfl

/-- Total DRL actor forward-pass complexity `S * Ui + n * Ui * Uj + Uj * A + A` including linear
output action selection. -/
@[nolint defsWithUnderscore]
def drlComplexity (S Ui n Uj A : ℕ) : ℕ :=
  S * Ui + n * Ui * Uj + Uj * A + A

/-- Definitional expansion of `drlComplexity`. -/
theorem drlComplexity_def (S Ui n Uj A : ℕ) :
    drlComplexity S Ui n Uj A = S * Ui + n * Ui * Uj + Uj * A + A := by
  rfl

/-- Relation between `drlComplexity` and `drlHiddenPlusLayersComplexity`. -/
theorem drlComplexity_eq_add_action (S Ui n Uj A : ℕ) :
    drlComplexity S Ui n Uj A = drlHiddenPlusLayersComplexity S Ui n Uj A + A := by
  rfl

/-- Monotonicity between layer-only complexity and full DRL forward-pass complexity. -/
theorem drlHiddenPlusLayersComplexity_le_drlComplexity (S Ui n Uj A : ℕ) :
    drlHiddenPlusLayersComplexity S Ui n Uj A ≤ drlComplexity S Ui n Uj A := by
  rw [drlComplexity_eq_add_action]
  exact Nat.le_add_right _ _

/-- SVD pseudo-inverse complexity `(M * N) ^ 2 * (M + N)` for the `(M * N) × (M + N)` phase
linear system. -/
@[nolint defsWithUnderscore]
def pseudoInverseComplexity (M N : ℕ) : ℕ :=
  (M * N) ^ 2 * (M + N)

/-- Definitional expansion of `pseudoInverseComplexity`. -/
theorem pseudoInverseComplexity_def (M N : ℕ) :
    pseudoInverseComplexity M N = (M * N) ^ 2 * (M + N) := by
  rfl

/-- Block-solution SVD complexity `((M : ℝ) * N / Nblk ^ 2) ^ 2 * (((M : ℝ) + N) / Nblk)` with
block factor `Nblk`. -/
@[nolint defsWithUnderscore]
def blockSolutionComplexity (M N Nblk : ℕ) : ℝ :=
  ((M : ℝ) * (N : ℝ) / (Nblk : ℝ) ^ 2) ^ 2 * (((M : ℝ) + (N : ℝ)) / (Nblk : ℝ))

/-- Definitional expansion of `blockSolutionComplexity`. -/
theorem blockSolutionComplexity_def (M N Nblk : ℕ) :
    blockSolutionComplexity M N Nblk =
      ((M : ℝ) * (N : ℝ) / (Nblk : ℝ) ^ 2) ^ 2 * (((M : ℝ) + (N : ℝ)) / (Nblk : ℝ)) := by
  rfl

/-- Nonnegativity of `blockSolutionComplexity`. -/
theorem blockSolutionComplexity_nonneg (M N Nblk : ℕ) :
    0 ≤ blockSolutionComplexity M N Nblk := by
  rw [blockSolutionComplexity_def]
  positivity

/-- For `1 ≤ Nblk`, `blockSolutionComplexity M N Nblk` equals
`(pseudoInverseComplexity M N : ℝ) / Nblk ^ 5`. -/
theorem blockSolutionComplexity_eq_pseudoInverseComplexity_div {M N Nblk : ℕ}
    (hblk : 1 ≤ Nblk) :
    blockSolutionComplexity M N Nblk =
      (pseudoInverseComplexity M N : ℝ) / (Nblk : ℝ) ^ 5 := by
  rw [blockSolutionComplexity_def, pseudoInverseComplexity_def]
  have hNblk : (Nblk : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- When `Nblk ≥ 1` divides both `M` and `N`, `blockSolutionComplexity` agrees exactly with the
natural-number block SVD complexity count `(M * N / Nblk ^ 2) ^ 2 * ((M + N) / Nblk)`. -/
theorem blockSolutionComplexity_of_dvd {M N Nblk : ℕ} (hblk : 1 ≤ Nblk)
    (hdvdM : Nblk ∣ M) (hdvdN : Nblk ∣ N) :
    blockSolutionComplexity M N Nblk =
      (((M * N / Nblk ^ 2) ^ 2 * ((M + N) / Nblk) : ℕ) : ℝ) := by
  rcases hdvdM with ⟨v, rfl⟩
  rcases hdvdN with ⟨w, rfl⟩
  have hNpos : 0 < Nblk := hblk
  have hNsq : 0 < Nblk ^ 2 := Nat.pow_pos hNpos
  have hmul : Nblk * v * (Nblk * w) = Nblk ^ 2 * (v * w) := by ring
  have hadd : Nblk * v + Nblk * w = Nblk * (v + w) := by ring
  rw [hmul, hadd, Nat.mul_div_right _ hNsq, Nat.mul_div_right _ hNpos]
  rw [blockSolutionComplexity_def]
  have hNblk : (Nblk : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Discretized exhaustive-search complexity `K * (Ξ + 1) ^ (M + N)` for `K` users and `Ξ`
phase quantization intervals. -/
@[nolint defsWithUnderscore]
def exhaustiveSearchComplexity (K Ξ M N : ℕ) : ℕ :=
  K * (Ξ + 1) ^ (M + N)

/-- Definitional expansion of `exhaustiveSearchComplexity`. -/
theorem exhaustiveSearchComplexity_def (K Ξ M N : ℕ) :
    exhaustiveSearchComplexity K Ξ M N = K * (Ξ + 1) ^ (M + N) := by
  rfl

/-- For `1 ≤ Nblk`, block-solution complexity never exceeds pseudo-inverse complexity. -/
theorem blockSolutionComplexity_le_pseudoInverseComplexity {M N Nblk : ℕ} (hblk : 1 ≤ Nblk) :
    blockSolutionComplexity M N Nblk ≤ (pseudoInverseComplexity M N : ℝ) := by
  rw [blockSolutionComplexity_eq_pseudoInverseComplexity_div hblk]
  have h1 : (1 : ℝ) ≤ (Nblk : ℝ) ^ 5 :=
    one_le_pow₀ (show (1 : ℝ) ≤ (Nblk : ℝ) by exact_mod_cast hblk)
  exact div_le_self (Nat.cast_nonneg _) h1

/-- For nontrivial IRS sizes (`1 ≤ M`, `1 ≤ N`) and at least two blocks (`2 ≤ Nblk`), the block
solution has strictly lower complexity than the full pseudo-inverse. -/
theorem blockSolutionComplexity_lt_pseudoInverseComplexity
    {M N Nblk : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hblk : 2 ≤ Nblk) :
    blockSolutionComplexity M N Nblk < (pseudoInverseComplexity M N : ℝ) := by
  rw [blockSolutionComplexity_eq_pseudoInverseComplexity_div (by omega)]
  have hpos : (0 : ℝ) < (pseudoInverseComplexity M N : ℝ) := by
    rw [pseudoInverseComplexity_def]
    positivity
  have h1 : (1 : ℝ) < (Nblk : ℝ) ^ 5 :=
    one_lt_pow₀ (show (1 : ℝ) < (Nblk : ℝ) by exact_mod_cast (by omega : 1 < Nblk)) (by norm_num)
  exact div_lt_self hpos h1

/-- Explicit polynomial-dominance threshold showing `drlComplexity` is strictly smaller than
`pseudoInverseComplexity` once `(M * N) ^ 2` exceeds `S * Ui + n * Ui * Uj + Uj + 1`. -/
theorem drlComplexity_lt_pseudoInverseComplexity_of_sq_gt
    {S Ui n Uj M N : ℕ} (hMN : 0 < M + N)
    (hdom : S * Ui + n * Ui * Uj + Uj + 1 < (M * N) ^ 2) :
    drlComplexity S Ui n Uj (M + N) < pseudoInverseComplexity M N := by
  rw [drlComplexity_def, pseudoInverseComplexity_def]
  have hC : S * Ui + n * Ui * Uj ≤ (S * Ui + n * Ui * Uj) * (M + N) :=
    Nat.le_mul_of_pos_right _ hMN
  calc
    S * Ui + n * Ui * Uj + Uj * (M + N) + (M + N)
        ≤ (S * Ui + n * Ui * Uj) * (M + N) + Uj * (M + N) + (M + N) := by omega
    _ = (S * Ui + n * Ui * Uj + Uj + 1) * (M + N) := by ring
    _ < (M * N) ^ 2 * (M + N) := Nat.mul_lt_mul_of_pos_right hdom hMN

/-- Specialization of `drlComplexity_lt_pseudoInverseComplexity_of_sq_gt` to the `3`-dimensional
DDPG state space (`S = 3`, `A = M + N`). -/
theorem drlComplexity_lt_pseudoInverseComplexity
    {Ui n Uj M N : ℕ} (hMN : 0 < M + N)
    (hdom : 3 * Ui + n * Ui * Uj + Uj + 1 < (M * N) ^ 2) :
    drlComplexity 3 Ui n Uj (M + N) < pseudoInverseComplexity M N :=
  drlComplexity_lt_pseudoInverseComplexity_of_sq_gt hMN hdom

/-- Asymptotically in `M` and `N`, DRL actor complexity is strictly smaller than SVD
pseudo-inverse complexity. -/
theorem exists_drlComplexity_lt_pseudoInverseComplexity (S Ui n Uj : ℕ) :
    ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → N₀ ≤ N →
      drlComplexity S Ui n Uj (M + N) < pseudoInverseComplexity M N := by
  refine ⟨S * Ui + n * Ui * Uj + Uj + 2, fun M N hM hN ↦ ?_⟩
  have hMN : 0 < M + N := by omega
  have h2M : 2 ≤ M := by omega
  have h2N : 2 ≤ N := by omega
  have hmul : S * Ui + n * Ui * Uj + Uj + 2 ≤ M * N := by
    calc
      S * Ui + n * Ui * Uj + Uj + 2 ≤ M := hM
      _ ≤ M * 2 := by omega
      _ ≤ M * N := Nat.mul_le_mul_left M h2N
  have hsq : S * Ui + n * Ui * Uj + Uj + 1 < (M * N) ^ 2 := by
    have h4 : 2 ≤ M * N := by omega
    have hpow : M * N < (M * N) ^ 2 := by
      calc
        M * N < (M * N) * 2 := by omega
        _ ≤ (M * N) * (M * N) := Nat.mul_le_mul_left _ h4
        _ = (M * N) ^ 2 := by ring
    omega
  exact drlComplexity_lt_pseudoInverseComplexity_of_sq_gt hMN hsq

/-- Asymptotically in `M` and `N`, DRL actor complexity is also strictly smaller than
block-solution complexity for any fixed block factor `Nblk ≥ 1`. -/
theorem exists_drlComplexity_lt_blockSolutionComplexity (S Ui n Uj : ℕ)
    {Nblk : ℕ} (hblk : 1 ≤ Nblk) :
    ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → N₀ ≤ N →
      (drlComplexity S Ui n Uj (M + N) : ℝ) < blockSolutionComplexity M N Nblk := by
  let C : ℕ := S * Ui + n * Ui * Uj + Uj + 1
  refine ⟨Nblk ^ 5 * C + 2, fun M N hM hN ↦ ?_⟩
  have hMNpos : 0 < M + N := by omega
  have h2N : 2 ≤ N := by omega
  have hmul : Nblk ^ 5 * C + 2 ≤ M * N := by
    calc
      Nblk ^ 5 * C + 2 ≤ M := hM
      _ ≤ M * 2 := by omega
      _ ≤ M * N := Nat.mul_le_mul_left M h2N
  have hsq : Nblk ^ 5 * C < (M * N) ^ 2 := by
    have h2MN : 2 ≤ M * N := by omega
    have hpow : M * N < (M * N) ^ 2 := by
      calc
        M * N < (M * N) * 2 := by omega
        _ ≤ (M * N) * (M * N) := Nat.mul_le_mul_left _ h2MN
        _ = (M * N) ^ 2 := by ring
    omega
  have hdrl : drlComplexity S Ui n Uj (M + N) ≤ C * (M + N) := by
    rw [drlComplexity_def]
    have hC1 : S * Ui + n * Ui * Uj ≤ (S * Ui + n * Ui * Uj) * (M + N) :=
      Nat.le_mul_of_pos_right _ hMNpos
    calc
      S * Ui + n * Ui * Uj + Uj * (M + N) + (M + N)
          ≤ (S * Ui + n * Ui * Uj) * (M + N) + Uj * (M + N) + (M + N) := by omega
      _ = C * (M + N) := by dsimp [C]; ring
  have hdrlR : (drlComplexity S Ui n Uj (M + N) : ℝ) ≤ (C : ℝ) * ((M : ℝ) + N) := by
    exact_mod_cast hdrl
  have hblk5_pos : (0 : ℝ) < (Nblk : ℝ) ^ 5 := by positivity
  have hMN_R_pos : (0 : ℝ) < (M : ℝ) + N := by positivity
  have hsqR : (C : ℝ) * (Nblk : ℝ) ^ 5 < ((M : ℝ) * N) ^ 2 := by
    have hsq' : C * Nblk ^ 5 < (M * N) ^ 2 := by
      rw [mul_comm]
      exact hsq
    exact_mod_cast hsq'
  have hquot : (C : ℝ) < ((M : ℝ) * N) ^ 2 / (Nblk : ℝ) ^ 5 :=
    (lt_div_iff₀ hblk5_pos).mpr hsqR
  have hlt_blk :
      (C : ℝ) * ((M : ℝ) + N) < blockSolutionComplexity M N Nblk := by
    rw [blockSolutionComplexity_eq_pseudoInverseComplexity_div hblk, pseudoInverseComplexity_def]
    push_cast
    calc
      (C : ℝ) * ((M : ℝ) + N)
          < (((M : ℝ) * N) ^ 2 / (Nblk : ℝ) ^ 5) * ((M : ℝ) + N) :=
        mul_lt_mul_of_pos_right hquot hMN_R_pos
      _ = ((M : ℝ) * N) ^ 2 * ((M : ℝ) + N) / (Nblk : ℝ) ^ 5 := by ring
  exact lt_of_le_of_lt hdrlR hlt_blk

private theorem pow_five_lt_two_pow {S : ℕ} (hS : 23 ≤ S) : S ^ 5 < 2 ^ S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk := ih (by omega)
    have hstep : (k + 23 + 1) ^ 5 ≤ 2 * (k + 23) ^ 5 := by
      zify
      have hpoly :
          2 * ((k : ℤ) + 23) ^ 5 - ((k : ℤ) + 23 + 1) ^ 5 =
            (k : ℤ) ^ 5 + 110 * (k : ℤ) ^ 4 + 4820 * (k : ℤ) ^ 3 +
              105100 * (k : ℤ) ^ 2 + 1139530 * (k : ℤ) + 4910062 := by
        ring
      have hnonneg :
          0 ≤ (k : ℤ) ^ 5 + 110 * (k : ℤ) ^ 4 + 4820 * (k : ℤ) ^ 3 +
            105100 * (k : ℤ) ^ 2 + 1139530 * (k : ℤ) + 4910062 := by
        positivity
      linarith
    calc
      (k + 1 + 23) ^ 5 = (k + 23 + 1) ^ 5 := by ring
      _ ≤ 2 * (k + 23) ^ 5 := hstep
      _ < 2 * 2 ^ (k + 23) := Nat.mul_lt_mul_of_pos_left hk (by norm_num)
      _ = 2 ^ (k + 23 + 1) := by rw [← pow_succ']
      _ = 2 ^ (k + 1 + 23) := by rw [Nat.add_right_comm]

private theorem pow_five_lt_thirtyTwo_pow {S : ℕ} (hS : 1 ≤ S) : S ^ 5 < 32 ^ S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk := ih (by omega)
    have hstep : (k + 1 + 1) ^ 5 ≤ 32 * (k + 1) ^ 5 := by
      calc
        (k + 1 + 1) ^ 5 ≤ (2 * (k + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ = 32 * (k + 1) ^ 5 := by ring
    calc
      (k + 1 + 1) ^ 5 ≤ 32 * (k + 1) ^ 5 := hstep
      _ < 32 * 32 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hk (by norm_num)
      _ = 32 ^ (k + 1 + 1) := by rw [← pow_succ']

private theorem pseudoInverseComplexity_le_sum_pow_five (M N : ℕ) :
    pseudoInverseComplexity M N ≤ (M + N) ^ 5 := by
  rw [pseudoInverseComplexity_def]
  have hm : M ≤ M + N := Nat.le_add_right M N
  have hn : N ≤ M + N := Nat.le_add_left N M
  have hmul : M * N ≤ (M + N) ^ 2 := by
    calc
      M * N ≤ (M + N) * (M + N) := Nat.mul_le_mul hm hn
      _ = (M + N) ^ 2 := (sq _).symm
  have hsq : (M * N) ^ 2 ≤ (M + N) ^ 4 := by
    calc
      (M * N) ^ 2 ≤ ((M + N) ^ 2) ^ 2 := Nat.pow_le_pow_left hmul 2
      _ = (M + N) ^ 4 := by ring
  calc
    (M * N) ^ 2 * (M + N) ≤ (M + N) ^ 4 * (M + N) := Nat.mul_le_mul_right _ hsq
    _ = (M + N) ^ 5 := by ring

/-- Exponential exhaustive-search complexity strictly dominates polynomial pseudo-inverse
complexity for `1 ≤ K`, `1 ≤ Ξ`, and `23 ≤ M + N`. -/
theorem pseudoInverseComplexity_lt_exhaustiveSearchComplexity
    {K Ξ M N : ℕ} (hK : 1 ≤ K) (hΞ : 1 ≤ Ξ) (hMN : 23 ≤ M + N) :
    pseudoInverseComplexity M N < exhaustiveSearchComplexity K Ξ M N := by
  rw [exhaustiveSearchComplexity_def]
  have h1 := pseudoInverseComplexity_le_sum_pow_five M N
  have h2 := pow_five_lt_two_pow hMN
  have h3 : 2 ^ (M + N) ≤ (Ξ + 1) ^ (M + N) := Nat.pow_le_pow_left (by omega) _
  have h4 : (Ξ + 1) ^ (M + N) ≤ K * (Ξ + 1) ^ (M + N) := Nat.le_mul_of_pos_left _ hK
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_trans h3 h4))

/-- For phase quantization granularity `31 ≤ Ξ` (such as `Ξ = 72`), exhaustive search strictly
dominates pseudo-inverse complexity for every `M, N : ℕ`. -/
theorem pseudoInverseComplexity_lt_exhaustiveSearchComplexity_of_step
    {K Ξ : ℕ} (hK : 1 ≤ K) (hΞ : 31 ≤ Ξ) (M N : ℕ) :
    pseudoInverseComplexity M N < exhaustiveSearchComplexity K Ξ M N := by
  rw [exhaustiveSearchComplexity_def]
  by_cases hMN : M + N = 0
  · have hM0 : M = 0 := by omega
    have hN0 : N = 0 := by omega
    rw [pseudoInverseComplexity_def, hM0, hN0]
    simp
    omega
  · have hpos : 1 ≤ M + N := Nat.pos_of_ne_zero hMN
    have h1 := pseudoInverseComplexity_le_sum_pow_five M N
    have h2 := pow_five_lt_thirtyTwo_pow hpos
    have h3 : 32 ^ (M + N) ≤ (Ξ + 1) ^ (M + N) := Nat.pow_le_pow_left (by omega) _
    have h4 : (Ξ + 1) ^ (M + N) ≤ K * (Ξ + 1) ^ (M + N) := Nat.le_mul_of_pos_left _ hK
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_trans h3 h4))

/-- Asymptotically in `M + N`, pseudo-inverse complexity is strictly smaller than exhaustive-search
complexity for any `1 ≤ K` and `1 ≤ Ξ`. -/
theorem exists_pseudoInverseComplexity_lt_exhaustiveSearchComplexity
    {K Ξ : ℕ} (hK : 1 ≤ K) (hΞ : 1 ≤ Ξ) :
    ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M + N →
      pseudoInverseComplexity M N < exhaustiveSearchComplexity K Ξ M N :=
  ⟨23, fun _ _ hMN ↦ pseudoInverseComplexity_lt_exhaustiveSearchComplexity hK hΞ hMN⟩

/-! ### 3. Concrete Simulation-Parameter Complexity Benchmarks -/

/-- Exact complexity counts for the default `M = N = 18` DDPG actor (`S = 3`, `Ui = 128`, `n = 2`,
`Uj = 128`, `A = 36`) and pseudo-inverse benchmark. -/
theorem paper_params_M18_values :
    drlHiddenPlusLayersComplexity 3 128 2 128 36 = 37760 ∧
      drlComplexity 3 128 2 128 36 = 37796 ∧
      pseudoInverseComplexity 18 18 = 3779136 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [drlHiddenPlusLayersComplexity_def,
    drlComplexity_def, pseudoInverseComplexity_def]

/-- Strict complexity chain `DRL < PseudoInverse < ExhaustiveSearch` at the `M = N = 18`, `K = 2`,
`Ξ = 72` simulation parameters. -/
theorem paper_params_M18_chain :
    drlComplexity 3 128 2 128 36 < pseudoInverseComplexity 18 18 ∧
      pseudoInverseComplexity 18 18 < exhaustiveSearchComplexity 2 72 18 18 := by
  refine ⟨?_, ?_⟩
  · exact drlComplexity_lt_pseudoInverseComplexity (Ui := 128) (n := 2) (Uj := 128)
      (M := 18) (N := 18) (by norm_num) (by norm_num)
  · exact pseudoInverseComplexity_lt_exhaustiveSearchComplexity (K := 2) (Ξ := 72)
      (M := 18) (N := 18) (by norm_num) (by norm_num) (by norm_num)

/-- Exact complexity values for the `M = N = 64`, `Nblk = 6` comparison (`S = 3`, `Ui = 128`,
`n = 2`, `Uj = 128`, `A = 128`). -/
theorem paper_params_M64_values :
    drlComplexity 3 128 2 128 128 = 49664 ∧
      blockSolutionComplexity 64 64 6 = (67108864 : ℝ) / 243 ∧
      pseudoInverseComplexity 64 64 = 2147483648 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [drlComplexity_def, blockSolutionComplexity_def,
    pseudoInverseComplexity_def]

/-- Strict complexity chain `DRL < BlockSolution < PseudoInverse < ExhaustiveSearch` at
`M = N = 64`, `Nblk = 6`, `K = 2`, `Ξ = 72`. -/
theorem paper_params_M64_chain :
    (drlComplexity 3 128 2 128 128 : ℝ) < blockSolutionComplexity 64 64 6 ∧
      blockSolutionComplexity 64 64 6 < (pseudoInverseComplexity 64 64 : ℝ) ∧
      pseudoInverseComplexity 64 64 < exhaustiveSearchComplexity 2 72 64 64 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [drlComplexity_def, blockSolutionComplexity_def]
  · exact blockSolutionComplexity_lt_pseudoInverseComplexity (M := 64) (N := 64) (Nblk := 6)
      (by norm_num) (by norm_num) (by norm_num)
  · exact pseudoInverseComplexity_lt_exhaustiveSearchComplexity (K := 2) (Ξ := 72)
      (M := 64) (N := 64) (by norm_num) (by norm_num) (by norm_num)

/-- Even in the reduced `M = N = 4` setup (`K = 2`, `Ξ = 72`), exhaustive search already strictly
exceeds pseudo-inverse complexity. -/
theorem paper_params_M4_exhaustive_dom :
    pseudoInverseComplexity 4 4 < exhaustiveSearchComplexity 2 72 4 4 :=
  pseudoInverseComplexity_lt_exhaustiveSearchComplexity_of_step (K := 2) (Ξ := 72)
    (by norm_num) (by norm_num) 4 4

end ComplexityAnalysis

end Papers.arxiv_2303_09476
