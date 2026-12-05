module

/- Source paper attribution (adapted work):
Title: Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems
Authors: Josh A. Taylor, Alejandro D. Domínguez-García
Source: arXiv:2311.10880 (v1), https://arxiv.org/abs/2311.10880v1
Copyright: Copyright (c) 2023 Josh A. Taylor, Alejandro D. Domínguez-García
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2311_10880.ConvexConcave
public import Papers.arxiv_2311_10880.Formulation

import Mathlib.Algebra.Order.Star.Real

/-!
# Convex–Concave Procedure Iteration, Feasible Descent, and Step 1 Discrepancy

This module formalizes the CCP iteration (Steps 1–3) and penalty schedule from Section 4
(, lines 201–213) of Josh A. Taylor and Alejandro D. Domínguez-García,
*Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems*
(`arXiv:2311.10880v1`):

1. **Repaired CCP minorant and Step 1 SOCP**: `ccpSurrogateTerm`, `ccpSurrogateObj`
   (`ccpSurrogateObj_self`, `ccpSurrogateObj_le_p0DualObj`), penalty update schedule `ccpPenalty`
   (`ccpPenalty_pos`, `ccpPenalty_le_max`, `ccpPenalty_monotone`), penalized Step 1 objective
   `ccpStepObj`, and repaired Step 1 feasibility/optimality (`IsCcpStepFeasible`,
   `IsCcpStepOptimal`).
2. **Soundness, arbitrary-start slack feasibility, and monotone descent**: zero-slack Step 1
   feasibility implies repaired `P_2` feasibility (`isP2Feasible_of_isCcpStepFeasible_zero`),
   every `P_2`-feasible basepoint is zero-slack Step 1 feasible
   (`isCcpStepFeasible_self_zero_of_isP2Feasible`), slack `ξ ≥ 0` guarantees feasibility from
   arbitrary initial `(β⁰, θ⁰)` (`isCcpStepFeasible_always_inhabited`), and every optimal Step 1
   iterate achieves monotone feasible descent (`ccp_feasible_descent`).
3. **Compiled-source discrepancy on Section 4 Step 1**: `ccpPrintedObj`,
   `IsCcpStepFeasiblePrinted`, `IsCcpStepOptimalPrinted`, and `printed_ccp_step_counterexample`,
   proving that omitting `ccpConcavePart` in Step 1 (`AuxiliarySignalsECC.tex`, line 207) makes
   `θ = 0, ξ = 0` zero-slack globally optimal even when `0 ≤ δ_k` is enforced and `σ(0) = 0 < 1`.

## Main declarations

- `Papers.arxiv_2311_10880.ccpSurrogateTerm`, `ccpSurrogateObj`,
  `ccpSurrogateObj_self`, `ccpSurrogateObj_le_p0DualObj`.
- `Papers.arxiv_2311_10880.ccpPenalty`, `ccpPenalty_pos`, `ccpPenalty_le_max`,
  `ccpPenalty_monotone`, `ccpStepObj`, `IsCcpStepFeasible`, `IsCcpStepOptimal`.
- `Papers.arxiv_2311_10880.isP2Feasible_of_isCcpStepFeasible_zero`,
  `isCcpStepFeasible_self_zero_of_isP2Feasible`, `isCcpStepFeasible_always_inhabited`,
  `ccp_feasible_descent`.
- `Papers.arxiv_2311_10880.ccpPrintedObj`, `IsCcpStepFeasiblePrinted`,
  `IsCcpStepOptimalPrinted`, `printed_ccp_step_counterexample`.

## Source correspondence

Anchored to `AuxiliarySignalsECC.tex` (`arXiv:2311.10880v1`):

- , lines 201–213 (CCP parameters, Step 1 SOCP, Step 2 penalty update, slack `ξ`
  feasibility): `ccpSurrogateTerm`, `ccpSurrogateObj`, `ccpSurrogateObj_self`,
  `ccpSurrogateObj_le_p0DualObj`, `ccpPenalty`, `ccpPenalty_pos`, `ccpPenalty_le_max`,
  `ccpPenalty_monotone`, `ccpStepObj`, `IsCcpStepFeasible`, `IsCcpStepOptimal`,
  `isP2Feasible_of_isCcpStepFeasible_zero`, `isCcpStepFeasible_self_zero_of_isP2Feasible`,
  `isCcpStepFeasible_always_inhabited`, `ccp_feasible_descent`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2): line 207 of Section 4 omits the concave
quadratic term `ccpConcavePart` (`(1/4) [β_k; θ]ᵀ (Ψ_k - ψ_k I) [β_k; θ]`) from the right-hand
side of the Step 1 constraint, and inherits the missing `0 ≤ δ_k` from . Even with
`0 ≤ δ_k` restored, omitting `ccpConcavePart` breaks the minorization property so `θ = 0, ξ = 0`
can be zero-slack globally optimal for printed Step 1 when `θ = 0` is `P_1`-infeasible
(`printed_ccp_step_counterexample`). Restoring `ccpConcavePart` recovers `IsP2Feasible` at
`ξ = 0` and guarantees monotone feasible descent (`ccp_feasible_descent`).
-/

@[expose] public section

namespace Papers.arxiv_2311_10880

open Matrix Set

/-! ### CCP penalty schedule, repaired Step 1 SOCP, and feasible descent -/

section CcpAlgorithm

variable {D N : Type*} {M P R : Fin 2 → Type*}
  [Fintype D] [DecidableEq D] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (R k)]

/-- Repaired CCP single-mode minorant term
`ccpConcavePart Θ_k β_k θ + ccpLinearization Θ_k β_k^z θ^z β_k θ`. -/
noncomputable def ccpSurrogateTerm {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq m] [DecidableEq d] (Θ : Matrix m d ℝ) (βz : m → ℝ) (θz : d → ℝ)
    (β : m → ℝ) (θ : d → ℝ) : ℝ :=
  ccpConcavePart Θ β θ + ccpLinearization Θ βz θz β θ

/-- Definitional unfolding of `ccpSurrogateTerm`. -/
lemma ccpSurrogateTerm_def {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq m] [DecidableEq d] (Θ : Matrix m d ℝ) (βz : m → ℝ) (θz : d → ℝ)
    (β : m → ℝ) (θ : d → ℝ) :
    ccpSurrogateTerm Θ βz θz β θ =
      ccpConcavePart Θ β θ + ccpLinearization Θ βz θz β θ := rfl

/-- Repaired CCP dual lower-bound objective appearing on the right-hand side of the Step 1
inequality constraint:
`∑ k : Fin 2, (ccpSurrogateTerm (prob.Θ k) (βz k) θz (β k) θ - ε k ⬝ᵥ prob.b k - δ k)`. -/
noncomputable def ccpSurrogateObj (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (β : ∀ k : Fin 2, M k → ℝ) (θ : D → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin 2, (ccpSurrogateTerm (prob.Θ k) (βz k) θz (β k) θ - ε k ⬝ᵥ prob.b k - δ k)

/-- Definitional unfolding of `ccpSurrogateObj`. -/
lemma ccpSurrogateObj_def (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (β : ∀ k : Fin 2, M k → ℝ) (θ : D → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) :
    ccpSurrogateObj prob βz θz β θ ε δ =
      ∑ k : Fin 2, (ccpSurrogateTerm (prob.Θ k) (βz k) θz (β k) θ -
        ε k ⬝ᵥ prob.b k - δ k) := rfl

/-- At `(β, θ) = (βz, θz)`, `ccpSurrogateObj` equals `p0DualObj prob θz βz ε δ`. -/
@[simp, grind =]
theorem ccpSurrogateObj_self (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) :
    ccpSurrogateObj prob βz θz βz θz ε δ = p0DualObj prob θz βz ε δ := by
  rw [ccpSurrogateObj_def, p0DualObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ccpSurrogateTerm_def, ccpLinearization_self, ccpConcavePart_add_ccpConvexPart]

/-- Global minorization of `p0DualObj`:
`ccpSurrogateObj prob βz θz β θ ε δ ≤ p0DualObj prob θ β ε δ` for all `(β, θ, ε, δ)`. -/
theorem ccpSurrogateObj_le_p0DualObj (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (β : ∀ k : Fin 2, M k → ℝ) (θ : D → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) :
    ccpSurrogateObj prob βz θz β θ ε δ ≤ p0DualObj prob θ β ε δ := by
  rw [ccpSurrogateObj_def, p0DualObj_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [ccpSurrogateTerm_def]
  have hle := ccpLinearization_le_ccpConvexPart (prob.Θ k) (βz k) θz (β k) θ
  have hsum := ccpConcavePart_add_ccpConvexPart (prob.Θ k) (β k) θ
  linarith

/-- Penalty parameter sequence `γ^z` in Section 4 (`AuxiliarySignalsECC.tex`, lines 201, 210):
`γ^0 = γ₀`, `γ^{z+1} = min (ζ * γ^z) γ_max`. -/
def ccpPenalty (γ₀ γMax ζ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | z + 1 => min (ζ * ccpPenalty γ₀ γMax ζ z) γMax

@[simp, grind =]
lemma ccpPenalty_zero (γ₀ γMax ζ : ℝ) : ccpPenalty γ₀ γMax ζ 0 = γ₀ := rfl

@[simp, grind =]
lemma ccpPenalty_succ (γ₀ γMax ζ : ℝ) (z : ℕ) :
    ccpPenalty γ₀ γMax ζ (z + 1) = min (ζ * ccpPenalty γ₀ γMax ζ z) γMax := rfl

/-- Positivity of `ccpPenalty` whenever `0 < γ₀`, `γ₀ < γMax`, and `1 < ζ`. -/
theorem ccpPenalty_pos {γ₀ γMax ζ : ℝ} (h₀ : 0 < γ₀) (hMax : γ₀ < γMax) (hζ : 1 < ζ)
    (z : ℕ) : 0 < ccpPenalty γ₀ γMax ζ z := by
  induction z with
  | zero => exact h₀
  | succ z ih =>
    rw [ccpPenalty_succ]
    exact lt_min (mul_pos (zero_lt_one.trans hζ) ih) (h₀.trans hMax)

/-- Upper bound `ccpPenalty γ₀ γMax ζ z ≤ γMax` for all `z`. -/
theorem ccpPenalty_le_max {γ₀ γMax ζ : ℝ} (hMax : γ₀ ≤ γMax) (z : ℕ) :
    ccpPenalty γ₀ γMax ζ z ≤ γMax := by
  cases z with
  | zero => exact hMax
  | succ z => exact min_le_right _ _

/-- Monotonicity of the CCP penalty schedule `ccpPenalty γ₀ γMax ζ z ≤ ccpPenalty γ₀ γMax ζ (z + 1)`
under `0 < γ₀`, `γ₀ < γMax`, and `1 < ζ`. -/
theorem ccpPenalty_monotone {γ₀ γMax ζ : ℝ} (h₀ : 0 < γ₀) (hMax : γ₀ < γMax) (hζ : 1 < ζ)
    (z : ℕ) : ccpPenalty γ₀ γMax ζ z ≤ ccpPenalty γ₀ γMax ζ (z + 1) := by
  rw [ccpPenalty_succ]
  refine le_min ?_ (ccpPenalty_le_max hMax.le z)
  exact le_mul_of_one_le_left (ccpPenalty_pos h₀ hMax hζ z).le hζ.le

/-- Penalized Step 1 objective `θᵀ Q θ + γ * ξ` (`AuxiliarySignalsECC.tex`, line 205). -/
def ccpStepObj (Q : Matrix D D ℝ) (γ : ℝ) (θ : D → ℝ) (ξ : ℝ) : ℝ :=
  p1Obj Q θ + γ * ξ

omit [DecidableEq D] in
/-- Definitional unfolding of `ccpStepObj`. -/
lemma ccpStepObj_def (Q : Matrix D D ℝ) (γ : ℝ) (θ : D → ℝ) (ξ : ℝ) :
    ccpStepObj Q γ θ ξ = p1Obj Q θ + γ * ξ := rfl

omit [DecidableEq D] in
@[simp, grind =]
lemma ccpStepObj_zero_slack (Q : Matrix D D ℝ) (γ : ℝ) (θ : D → ℝ) :
    ccpStepObj Q γ θ 0 = p1Obj Q θ := by
  simp [ccpStepObj_def]

section StepPredicates

variable [∀ k, Fintype (P k)]

/-- Repaired Step 1 feasibility for the CCP subproblem around `(βz, θz)` (restoring both
`ccpConcavePart` in line 207 and `0 ≤ δ_k` in ). -/
def IsCcpStepFeasible (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (θ : D → ℝ) (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) (ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ 1 - ξ ≤ ccpSurrogateObj prob βz θz β θ ε δ ∧ IsP0DualFeasible prob α β ε δ

/-- Definitional unfolding of `IsCcpStepFeasible`. -/
lemma isCcpStepFeasible_def (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (θ : D → ℝ) (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) (ξ : ℝ) :
    IsCcpStepFeasible prob βz θz θ α β ε δ ξ =
      (0 ≤ ξ ∧ 1 - ξ ≤ ccpSurrogateObj prob βz θz β θ ε δ ∧
        IsP0DualFeasible prob α β ε δ) := rfl

/-- Characterization of `IsCcpStepFeasible`. -/
@[simp, grind =]
lemma isCcpStepFeasible_iff {prob : AuxSignalProblem D N M P R}
    {βz : ∀ k : Fin 2, M k → ℝ} {θz : D → ℝ}
    {θ : D → ℝ} {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} {ξ : ℝ} :
    IsCcpStepFeasible prob βz θz θ α β ε δ ξ ↔
      0 ≤ ξ ∧ 1 - ξ ≤ ccpSurrogateObj prob βz θz β θ ε δ ∧
        IsP0DualFeasible prob α β ε δ := Iff.rfl

/-- Repaired Step 1 optimality for the CCP subproblem with penalty parameter `γ`. -/
def IsCcpStepOptimal (prob : AuxSignalProblem D N M P R) (Q : Matrix D D ℝ) (γ : ℝ)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (θ : D → ℝ) (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) (ξ : ℝ) : Prop :=
  IsCcpStepFeasible prob βz θz θ α β ε δ ξ ∧
    ∀ θ' α' β' ε' δ' ξ', IsCcpStepFeasible prob βz θz θ' α' β' ε' δ' ξ' →
      ccpStepObj Q γ θ ξ ≤ ccpStepObj Q γ θ' ξ'

/-- Definitional unfolding of `IsCcpStepOptimal`. -/
lemma isCcpStepOptimal_def (prob : AuxSignalProblem D N M P R) (Q : Matrix D D ℝ) (γ : ℝ)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (θ : D → ℝ) (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) (ξ : ℝ) :
    IsCcpStepOptimal prob Q γ βz θz θ α β ε δ ξ =
      (IsCcpStepFeasible prob βz θz θ α β ε δ ξ ∧
        ∀ θ' α' β' ε' δ' ξ', IsCcpStepFeasible prob βz θz θ' α' β' ε' δ' ξ' →
          ccpStepObj Q γ θ ξ ≤ ccpStepObj Q γ θ' ξ') := rfl

/-- Characterization of `IsCcpStepOptimal`. -/
@[simp, grind =]
lemma isCcpStepOptimal_iff {prob : AuxSignalProblem D N M P R} {Q : Matrix D D ℝ} {γ : ℝ}
    {βz : ∀ k : Fin 2, M k → ℝ} {θz : D → ℝ}
    {θ : D → ℝ} {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} {ξ : ℝ} :
    IsCcpStepOptimal prob Q γ βz θz θ α β ε δ ξ ↔
      IsCcpStepFeasible prob βz θz θ α β ε δ ξ ∧
        ∀ θ' α' β' ε' δ' ξ', IsCcpStepFeasible prob βz θz θ' α' β' ε' δ' ξ' →
          ccpStepObj Q γ θ ξ ≤ ccpStepObj Q γ θ' ξ' := Iff.rfl

/-- Any zero-slack feasible point (`ξ = 0`) of repaired CCP Step 1 is feasible for repaired `P_2`,
and therefore guarantees `¬ IsJointlyModeFeasible prob θ` when `N` is finite. -/
theorem isP2Feasible_of_isCcpStepFeasible_zero {prob : AuxSignalProblem D N M P R}
    {βz : ∀ k : Fin 2, M k → ℝ} {θz θ : D → ℝ}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ}
    (hstep : IsCcpStepFeasible prob βz θz θ α β ε δ 0) :
    IsP2Feasible prob θ α β ε δ := by
  rw [isCcpStepFeasible_iff] at hstep
  rw [isP2Feasible_iff]
  refine ⟨?_, hstep.2.2⟩
  have hle := ccpSurrogateObj_le_p0DualObj prob βz θz β θ ε δ
  linarith [hstep.2.1]

/-- Any repaired `P_2`-feasible basepoint `(θz, αz, βz, εz, δz)` is automatically feasible with
zero slack (`ξ = 0`) for the repaired CCP Step 1 subproblem around `(βz, θz)`. -/
theorem isCcpStepFeasible_self_zero_of_isP2Feasible {prob : AuxSignalProblem D N M P R}
    {θz : D → ℝ} {αz : Fin 2 → ℝ} {βz : ∀ k : Fin 2, M k → ℝ}
    {εz : ∀ k : Fin 2, R k → ℝ} {δz : Fin 2 → ℝ}
    (hp2 : IsP2Feasible prob θz αz βz εz δz) :
    IsCcpStepFeasible prob βz θz θz αz βz εz δz 0 := by
  rw [isP2Feasible_iff] at hp2
  rw [isCcpStepFeasible_iff]
  refine ⟨le_rfl, ?_, hp2.2⟩
  rw [sub_zero, ccpSurrogateObj_self]
  exact hp2.1

/-- Slack feasibility (`AuxiliarySignalsECC.tex`, line 213): for arbitrary initial iterates
`(βz, θz)` (even infeasible ones), repaired CCP Step 1 is always feasible using `ξ ≥ 0`. -/
theorem isCcpStepFeasible_always_inhabited (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ) :
    ∃ θ α β ε δ ξ, IsCcpStepFeasible prob βz θz θ α β ε δ ξ := by
  let ξ : ℝ := max 0 (1 - ccpSurrogateObj prob βz θz 0 0 0 0)
  refine ⟨0, ![1 / 2, 1 / 2], 0, 0, 0, ξ, ?_⟩
  rw [isCcpStepFeasible_iff, isP0DualFeasible_iff]
  refine ⟨le_max_left _ _, ?_, fun k ↦ by fin_cases k <;> norm_num, fun _ _ ↦ le_rfl,
    fun _ ↦ le_rfl, by norm_num, by simp, fun k ↦ by simp⟩
  have hle : 1 - ccpSurrogateObj prob βz θz 0 0 0 0 ≤ ξ := le_max_right _ _
  linarith

/-- Feasible descent for repaired CCP (`AuxiliarySignalsECC.tex`, Section 4): starting from a
repaired `P_2`-feasible iterate `(θz, αz, βz, εz, δz)`, any optimal Step 1 iterate
`(θ, α, β, ε, δ, ξ)` improves the penalized cost (`ccpStepObj Q γ θ ξ ≤ p1Obj Q θz`), and if
`ξ = 0`, remains `P_2`-feasible with `p1Obj Q θ ≤ p1Obj Q θz`. -/
theorem ccp_feasible_descent {prob : AuxSignalProblem D N M P R} {Q : Matrix D D ℝ} {γ : ℝ}
    {θz : D → ℝ} {αz : Fin 2 → ℝ} {βz : ∀ k : Fin 2, M k → ℝ}
    {εz : ∀ k : Fin 2, R k → ℝ} {δz : Fin 2 → ℝ}
    {θ : D → ℝ} {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} {ξ : ℝ}
    (hp2z : IsP2Feasible prob θz αz βz εz δz)
    (hopt : IsCcpStepOptimal prob Q γ βz θz θ α β ε δ ξ) :
    ccpStepObj Q γ θ ξ ≤ p1Obj Q θz ∧
      (ξ = 0 → IsP2Feasible prob θ α β ε δ ∧ p1Obj Q θ ≤ p1Obj Q θz) := by
  rw [isCcpStepOptimal_iff] at hopt
  have hself := isCcpStepFeasible_self_zero_of_isP2Feasible hp2z
  have hle := hopt.2 θz αz βz εz δz 0 hself
  rw [ccpStepObj_zero_slack] at hle
  refine ⟨hle, fun hξ0 ↦ ?_⟩
  subst hξ0
  refine ⟨isP2Feasible_of_isCcpStepFeasible_zero hopt.1, ?_⟩
  simpa [ccpStepObj_zero_slack] using hle

end StepPredicates

end CcpAlgorithm

/-! ### Compiled-source discrepancy on Section 4 Step 1 (`AuxiliarySignalsECC.tex`, line 207) -/

section Erratum2Counterexample

variable {D N : Type*} {M P R : Fin 2 → Type*}
  [Fintype D] [DecidableEq D] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (P k)] [∀ k, Fintype (R k)]

/-- Literal printed CCP Step 1 RHS from `AuxiliarySignalsECC.tex`, line 207 (omitting
`ccpConcavePart`). -/
noncomputable def ccpPrintedObj (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (β : ∀ k : Fin 2, M k → ℝ) (θ : D → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin 2, (ccpLinearization (prob.Θ k) (βz k) θz (β k) θ - ε k ⬝ᵥ prob.b k - δ k)

omit [∀ k, Fintype (P k)] in
/-- Definitional unfolding of `ccpPrintedObj`. -/
lemma ccpPrintedObj_def (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (β : ∀ k : Fin 2, M k → ℝ) (θ : D → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) :
    ccpPrintedObj prob βz θz β θ ε δ =
      ∑ k : Fin 2,
        (ccpLinearization (prob.Θ k) (βz k) θz (β k) θ - ε k ⬝ᵥ prob.b k - δ k) := rfl

/-- Literal printed CCP Step 1 feasibility (with repaired `0 ≤ δ_k`, isolating the omission of
`ccpConcavePart` in line 207). -/
def IsCcpStepFeasiblePrinted (prob : AuxSignalProblem D N M P R)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (θ : D → ℝ) (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) (ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ 1 - ξ ≤ ccpPrintedObj prob βz θz β θ ε δ ∧ IsP0DualFeasible prob α β ε δ

/-- Characterization of `IsCcpStepFeasiblePrinted`. -/
@[simp, grind =]
lemma isCcpStepFeasiblePrinted_iff {prob : AuxSignalProblem D N M P R}
    {βz : ∀ k : Fin 2, M k → ℝ} {θz : D → ℝ}
    {θ : D → ℝ} {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} {ξ : ℝ} :
    IsCcpStepFeasiblePrinted prob βz θz θ α β ε δ ξ ↔
      0 ≤ ξ ∧ 1 - ξ ≤ ccpPrintedObj prob βz θz β θ ε δ ∧
        IsP0DualFeasible prob α β ε δ := Iff.rfl

/-- Literal printed CCP Step 1 optimality
(`AuxiliarySignalsECC.tex`, lines 205–208, with `0 ≤ δ_k`). -/
def IsCcpStepOptimalPrinted (prob : AuxSignalProblem D N M P R) (Q : Matrix D D ℝ) (γ : ℝ)
    (βz : ∀ k : Fin 2, M k → ℝ) (θz : D → ℝ)
    (θ : D → ℝ) (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) (ξ : ℝ) : Prop :=
  IsCcpStepFeasiblePrinted prob βz θz θ α β ε δ ξ ∧
    ∀ θ' α' β' ε' δ' ξ', IsCcpStepFeasiblePrinted prob βz θz θ' α' β' ε' δ' ξ' →
      ccpStepObj Q γ θ ξ ≤ ccpStepObj Q γ θ' ξ'

/-- Characterization of `IsCcpStepOptimalPrinted`. -/
@[simp, grind =]
lemma isCcpStepOptimalPrinted_iff {prob : AuxSignalProblem D N M P R} {Q : Matrix D D ℝ} {γ : ℝ}
    {βz : ∀ k : Fin 2, M k → ℝ} {θz : D → ℝ}
    {θ : D → ℝ} {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} {ξ : ℝ} :
    IsCcpStepOptimalPrinted prob Q γ βz θz θ α β ε δ ξ ↔
      IsCcpStepFeasiblePrinted prob βz θz θ α β ε δ ξ ∧
        ∀ θ' α' β' ε' δ' ξ', IsCcpStepFeasiblePrinted prob βz θz θ' α' β' ε' δ' ξ' →
          ccpStepObj Q γ θ ξ ≤ ccpStepObj Q γ θ' ξ' := Iff.rfl

private lemma ccpMaxEigenvalue_two_fin1 :
    ccpMaxEigenvalue (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ))) = 2 := by
  let Θ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 2)
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congrFun h0 (Sum.inl 0)
    simp [v] at h
  have hmul : ccpMatrix Θ *ᵥ v = (2 : ℝ) • v := by
    rw [ccpMatrix_mulVec]
    ext i
    cases i <;> simp [Θ, v, mulVec, dotProduct]
  have h2mem : (2 : ℝ) ∈ spectrum ℝ (ccpMatrix Θ) := by
    have hdet : ¬ IsUnit ((2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
        ccpMatrix Θ).det := by
      intro hunit
      have hmul_zero : ((2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
          ccpMatrix Θ) *ᵥ v = 0 := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, hmul, sub_self]
      exact hv_ne (eq_zero_of_mulVec_eq_zero hunit.ne_zero hmul_zero)
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hle2 : ∀ μ ∈ spectrum ℝ (ccpMatrix Θ), μ ≤ 2 := by
    intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ
    by_contra hgt
    push Not at hgt
    have hpsd2 : ((2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
        ccpMatrix Θ).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_one.smul
          (IsSelfAdjoint.of_nonneg (by norm_num))).sub (isHermitian_ccpMatrix Θ)) fun w ↦ ?_
      have hquad : star w ⬝ᵥ (((2 : ℝ) • 1 - ccpMatrix Θ) *ᵥ w) =
          2 * (w (Sum.inl 0) - w (Sum.inr 0)) ^ 2 := by
        simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
          ccpMatrix_apply₁₁, ccpMatrix_apply₁₂, ccpMatrix_apply₂₁, ccpMatrix_apply₂₂, Θ,
          Matrix.of_apply]
        ring
      rw [hquad]
      positivity
    have hpd1 : ((μ - 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).PosDef :=
      PosDef.one.smul (sub_pos.mpr hgt)
    have hpd : (μ • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - ccpMatrix Θ).PosDef := by
      rw [show μ • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - ccpMatrix Θ =
          (μ - 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) +
            ((2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - ccpMatrix Θ) from by
        rw [sub_smul, sub_add_sub_cancel]]
      exact hpd1.add_posSemidef hpsd2
    exact hμ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit)
  exact le_antisymm (hle2 _ (ccpMaxEigenvalue_mem_spectrum Θ))
    ((isGreatest_spectrum_ccpMaxEigenvalue Θ).2 h2mem)

/-- Counterexample demonstrating that omitting `ccpConcavePart` from Section 4 Step 1
(`AuxiliarySignalsECC.tex`, line 207) breaks soundness even with `0 ≤ δ_k` enforced:
for `D = N = M k = P k = Fin 1`, `R k = Empty`, `Θ₀ = [[2]]`, `Θ₁ = 0`, `X = 0`, `H = 1`, `Q = 1`,
`γ = 1`, and basepoint `(βz 0 = ![2], βz 1 = 0, θz = 0)`, `θ = 0` is `P_1`-infeasible
(`p1Obj Q ![1 / 2] = 1 / 4` is the true `P_1` minimum), yet `(θ = 0, ξ = 0)` is zero-slack
globally optimal for printed Step 1 with objective `0 < 1 / 4`. -/
theorem printed_ccp_step_counterexample :
    let prob : AuxSignalProblem (Fin 1) (Fin 1) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)
        (fun _ ↦ Empty) :=
      { Θ := fun k ↦ if k = 0 then Matrix.of (fun _ _ ↦ 2) else 0
        X := fun _ ↦ 0
        H := fun _ ↦ 1
        A := fun _ ↦ 0
        b := fun _ ↦ Empty.elim }
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let βz : Fin 2 → Fin 1 → ℝ := fun k ↦ if k = 0 then ![2] else 0
    Q.PosSemidef ∧
      (¬ IsP1Feasible prob 0) ∧
      (IsP1Optimal prob Q ![1 / 2]) ∧
      (∃ α β ε δ, IsCcpStepOptimalPrinted prob Q 1 βz 0 0 α β ε δ 0) ∧
      ccpStepObj Q 1 0 0 < p1Obj Q ![1 / 2] := by
  intro prob Q βz
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hnot0 : ¬ IsP1Feasible prob 0 := by
    rw [isP1Feasible_iff_not_isJointlyModeFeasible, not_not, isJointlyModeFeasible_iff]
    refine ⟨0, 0, fun k ↦ ?_⟩
    fin_cases k <;> exact ⟨by simp [prob], fun i ↦ isEmptyElim i, by simp⟩
  have hP1_iff (θ : Fin 1 → ℝ) : IsP1Feasible prob θ ↔ 1 ≤ 4 * θ 0 ^ 2 := by
    rw [isP1Feasible_iff_not_isJointlyModeFeasible, isJointlyModeFeasible_iff]
    constructor
    · intro hno
      by_contra hlt
      push Not at hlt
      apply hno
      refine ⟨0, fun k ↦ if k = 0 then WithLp.toLp 2 ((2 : ℝ) • θ) else 0, fun k ↦ ?_⟩
      fin_cases k
      · refine ⟨?_, fun i ↦ isEmptyElim i, ?_⟩
        · change prob.Θ 0 *ᵥ θ + prob.X 0 *ᵥ 0 = prob.H 0 *ᵥ ((2 : ℝ) • θ)
          simp only [prob, ↓reduceIte, zero_mulVec, add_zero, one_mulVec]
          ext i
          rw [Subsingleton.elim i 0]
          simp [mulVec, dotProduct]
        · have hnorm : ‖(WithLp.toLp 2 ((2 : ℝ) • θ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
              4 * θ 0 ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            change ∑ i : Fin 1, ‖(2 : ℝ) * θ i‖ ^ 2 = 4 * θ 0 ^ 2
            rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
            ring
          change ‖(WithLp.toLp 2 ((2 : ℝ) • θ) : EuclideanSpace ℝ (Fin 1))‖ < 1
          exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)
      · exact ⟨by simp [prob], fun i ↦ isEmptyElim i, by simp⟩
    · intro hge ⟨x, lam, hmode⟩
      have heq0 : (2 : ℝ) • θ = (lam 0).ofLp := by
        ext i
        fin_cases i
        have h0i := congrFun (hmode 0).1 0
        simp only [prob, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.zero_apply, Matrix.one_apply_eq, one_mul, add_zero, zero_mul] at h0i
        simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using h0i
      have hsq : ‖lam 0‖ ^ 2 < 1 := by
        simpa using pow_lt_pow_left₀ (hmode 0).2.2 (norm_nonneg _) two_ne_zero
      have hnorm_sq : ‖lam 0‖ ^ 2 = (lam 0).ofLp 0 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp
      have hval : (lam 0).ofLp 0 = 2 * θ 0 := by
        have := congrFun heq0.symm 0
        simpa using this
      rw [hnorm_sq, hval] at hsq
      linarith
  have hopt1 : IsP1Optimal prob Q ![1 / 2] := by
    rw [isP1Optimal_iff]
    refine ⟨(hP1_iff ![1 / 2]).mpr (by norm_num), fun θ' hθ' ↦ ?_⟩
    have h1 := (hP1_iff θ').mp hθ'
    simp only [p1Obj_def, Q, one_mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
    linarith
  let α : Fin 2 → ℝ := ![1, 0]
  let ε : ∀ k : Fin 2, Empty → ℝ := fun _ ↦ Empty.elim
  let δ : Fin 2 → ℝ := ![1, 0]
  have hlin0 : ccpLinearization (prob.Θ 0) (βz 0) 0 (βz 0) 0 = 2 := by
    rw [ccpLinearization_self, ccpConvexPart_def]
    have hθ0 : prob.Θ 0 = Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) := rfl
    rw [hθ0, ccpMaxEigenvalue_two_fin1]
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_ccpMatrix_mulVec]
    have hself : Sum.elim (βz 0) 0 ⬝ᵥ Sum.elim (βz 0) (0 : Fin 1 → ℝ) = 4 := by
      simp [βz, dotProduct, Fintype.sum_sum_type]
      norm_num
    have hzero : βz 0 ⬝ᵥ (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) *ᵥ (0 : Fin 1 → ℝ)) = 0 := by
      simp
    rw [hself, hzero]
    norm_num
  have hlin1 : ccpLinearization (prob.Θ 1) (βz 1) 0 (βz 1) 0 = 0 := by
    rw [ccpLinearization_self, ccpConvexPart_def]
    simp [βz, mulVec, dotProduct]
  have hprinted_opt : IsCcpStepOptimalPrinted prob Q 1 βz 0 0 α βz ε δ 0 := by
    rw [isCcpStepOptimalPrinted_iff, isCcpStepFeasiblePrinted_iff]
    refine ⟨⟨le_rfl, ?_, ?_⟩, fun θ' _ _ _ _ ξ' hfeas' ↦ ?_⟩
    · rw [ccpPrintedObj_def, Fin.sum_univ_two, hlin0, hlin1]
      simp [ε, δ]
      norm_num
    · rw [isP0DualFeasible_iff]
      refine ⟨fun k ↦ by fin_cases k <;> simp [α],
        fun k i ↦ isEmptyElim i,
        fun k ↦ by fin_cases k <;> simp [δ],
        by simp [α], by simp [prob, ε], fun k ↦ ?_⟩
      fin_cases k
      · change ‖WithLp.toLp 2 ((prob.H 0)ᵀ *ᵥ βz 0)‖ ^ 2 ≤ 4 * (1 : ℝ) * 1
        simp [prob, βz, PiLp.norm_sq_eq_of_L2]; norm_num
      · simp [prob, βz, α, δ]
    · rw [isCcpStepFeasiblePrinted_iff] at hfeas'
      rw [ccpStepObj_zero_slack, ccpStepObj_def, p1Obj_zero]
      exact add_nonneg (p1Obj_nonneg_of_posSemidef hQ θ') (mul_nonneg zero_le_one hfeas'.1)
  have hlt : ccpStepObj Q 1 0 0 < p1Obj Q ![1 / 2] := by
    rw [ccpStepObj_zero_slack, p1Obj_zero]
    simp [p1Obj_def, Q]
  exact ⟨hQ, hnot0, hopt1, ⟨α, βz, ε, δ, hprinted_opt⟩, hlt⟩

end Erratum2Counterexample

end Papers.arxiv_2311_10880
