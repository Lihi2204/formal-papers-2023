module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babooshka Shavazipour, Theodor J. Stewart,
   "A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive
   robust decision-making under deep uncertainty", arXiv:2312.11745,
   https://arxiv.org/abs/2312.11745, DOI: https://doi.org/10.1016/j.omega.2025.103405. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11745.MultiStageFramework
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-Stage Moving-Horizon Approach and Three-Stage Feasibility Equivalence

Formalization of Section 3.4, Appendix 7.1, and
Appendix 7.2 (`\label{app2}`, Example 7.1 `\label{exmp1}`) of Babooshka Shavazipour and Theodor J.
Stewart, *A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive
robust decision-making under deep uncertainty* (`arXiv:2312.11745`,
`main.tex`), verified in Lean with standard Lean axioms.

## Main declarations

- `ThreeStageLinearProgram`, `residualRhs₁`, `residualRhs₂`, `firstTwoStageObj`,
  `secondTwoStageObj`, `threeStageObj`, `IsFirstTwoStageFeasible`, `IsSecondTwoStageFeasible`,
  `IsThreeStageFeasible`, `IsMovingHorizonFeasible`,
  `isMovingHorizonFeasible_iff_isThreeStageFeasible`,
  `exists_isMovingHorizonFeasible_iff_exists_isThreeStageFeasible`.
- `threeStagePolicyEquiv`, `twoStagePolicyEquiv`, `toLinearMultiStageProgram`,
  `toLinearMultiStageProgram_isLinearFeasible_iff`, `isFirstTwoStageFeasible_iff_twoStageTruncate`,
  `secondTwoStageProgram`, `secondTwoStageProgram_isLinearFeasible_iff`,
  `secondTwoStageProgram_linearMetaObj_eq`, `snocPrefix`,
  `LinearMultiStageProgram.IsRollingTwoStageFeasible`,
  `LinearMultiStageProgram.isRollingTwoStageFeasible_iff_isLinearFeasible`,
  `ThreeStageLinearProgram.toLinearMultiStageProgram_isRollingTwoStageFeasible_iff`.
- `IsExmpFirstTwoStageFeasible`, `IsExmpSecondTwoStageFeasible`, `IsExmpThreeStageFeasible`,
  `isEfficient_exmpFirstTwoStage_one_zero`, `not_exists_exmpSecondTwoStageFeasible_one`,
  `exmpSimultaneous_iff_exmpThreeStageFeasible`, `isExmpThreeStageFeasible_inv_of_gt_six`,
  `isExmpThreeStageFeasible_one_eighth`, `exmp1Program`,
  `exmp1Program_twoStageOptimal_not_extendable`.

## Source correspondence

- `\label{eq:22s}`,
  `\label{eq:3svectorform}`: `ThreeStageLinearProgram`, `residualRhs₁`, `residualRhs₂`,
  `firstTwoStageObj`, `secondTwoStageObj`, `threeStageObj`, `IsFirstTwoStageFeasible`,
  `IsSecondTwoStageFeasible`, `IsThreeStageFeasible`, `toLinearMultiStageProgram`,
  `threeStagePolicyEquiv`, `twoStagePolicyEquiv`, `secondTwoStageProgram`,
  `secondTwoStageProgram_linearMetaObj_eq`.
- `\label{def3}`, `\label{proof22sin3s}`: `IsMovingHorizonFeasible`,
  `isMovingHorizonFeasible_iff_stageZero_and_forall_exists`,
  `isMovingHorizonFeasible_iff_forall_exists`, `isMovingHorizonFeasible_iff_isThreeStageFeasible`,
  `exists_isMovingHorizonFeasible_iff_exists_isThreeStageFeasible`, `IsRollingTwoStageFeasible`,
  `isRollingTwoStageFeasible_iff_isLinearFeasible`.
- `\label{app2}`, `\label{eq:1st3s}`:
  `IsExmpFirstTwoStageFeasible`, `IsExmpSecondTwoStageFeasible`, `IsExmpThreeStageFeasible`,
  `isExmpFirstTwoStageFeasible_one_zero`, `isEfficient_exmpFirstTwoStage_one_zero`,
  `not_exists_exmpSecondTwoStageFeasible_one`, `exmpSimultaneous_iff_exmpThreeStageFeasible`,
  `isExmpThreeStageFeasible_iff_reduced`, `isExmpThreeStageFeasible_inv_of_ge_six`,
  `isExmpThreeStageFeasible_inv_of_gt_six`, `isExmpThreeStageFeasible_one_eighth`, `exmp1Program`,
  `exmp1Program_twoStageOptimal_not_extendable`.

## Formalization Notes

- `\label{eq:22s}`: second-stage row indices print shifted offsets and scenario-indexed bounds
  `R_{k(1)}`, `R_{k(1).k(2)}`; `ThreeStageLinearProgram` uses uniform row counts `R₀, R₁, R₂`.
- `\label{eq:22svectorform}`: prints `c_{k(1)}^0` for `c_{k(1)}^1` (cf. `\label{eq:22s}`) and omits
  the cross-stage stage-`1` term in `\label{eq:3svectorform}`.
- `\label{def3}`, `\label{proof22sin3s}`: `x_under^0` is identified with stage-`0` of `X`, step
  `(1)` prints `x_bar^2_{k(1)}` for `x_bar^2_{k(1)k(2)}`, and `∀ k(1), ∀ k(2), ∃ X_under` is
  scenario-wise; `IsMovingHorizonFeasible` keeps non-anticipative `x₀, x₁Bar, x₂Bar` and matches
  the scenario-wise form under `[NeZero p₁]`.
- `\label{exmp1}`: `\label{eq:1st2s}`, `\label{eq:1st3s}` use `x^0 - x^1 ≤ 1` vs `x^1 ≤ 1 - x^{0*}`
  in `\label{eq:2nd2s}` (still equivalent to `\label{eq:1st3s}`); `"n = 1/8"` means `1/n = 1/8`.
-/

@[expose] public section

namespace Papers.arxiv_2312_11745

open Multiobjective

open scoped Matrix

/-! ### Matrix-vector three-stage and two-stage moving-horizon formulations -/

/-- Three-stage linear multi-scenario multi-objective program in matrix-vector form, with stage
scenario counts `p₁, p₂`, decision dimension `n`, objective count `m`, and stage constraint row
counts `R₀, R₁, R₂`. -/
@[ext]
structure ThreeStageLinearProgram (p₁ p₂ n m R₀ R₁ R₂ : ℕ) where
  /-- Stage-`0` constraint matrix `A⁰`. -/
  A₀ : Matrix (Fin R₀) (Fin n) ℝ
  /-- Stage-`0` constraint right-hand side `b⁰`. -/
  b₀ : Fin R₀ → ℝ
  /-- Stage-`1` constraint matrix `A^0_{k(1)}` acting on stage-`0` decisions. -/
  A₁₀ : Fin p₁ → Matrix (Fin R₁) (Fin n) ℝ
  /-- Stage-`1` constraint matrix `A^1_{k(1)}` acting on stage-`1` recourse decisions. -/
  A₁₁ : Fin p₁ → Matrix (Fin R₁) (Fin n) ℝ
  /-- Stage-`1` constraint right-hand side `b^1_{k(1)}`. -/
  b₁ : Fin p₁ → Fin R₁ → ℝ
  /-- Stage-`2` constraint matrix `A^0_{k(1)k(2)}` acting on stage-`0` decisions. -/
  A₂₀ : Fin p₁ → Fin p₂ → Matrix (Fin R₂) (Fin n) ℝ
  /-- Stage-`2` constraint matrix `A^1_{k(1)k(2)}` acting on stage-`1` decisions. -/
  A₂₁ : Fin p₁ → Fin p₂ → Matrix (Fin R₂) (Fin n) ℝ
  /-- Stage-`2` constraint matrix `A^2_{k(1)k(2)}` acting on stage-`2` decisions. -/
  A₂₂ : Fin p₁ → Fin p₂ → Matrix (Fin R₂) (Fin n) ℝ
  /-- Stage-`2` constraint right-hand side `b^2_{k(1)k(2)}`. -/
  b₂ : Fin p₁ → Fin p₂ → Fin R₂ → ℝ
  /-- Stage-`0` objective cost matrix `c⁰`. -/
  c₀ : Matrix (Fin m) (Fin n) ℝ
  /-- Stage-`1` objective cost matrix `c^0_{k(1)}` on stage-`0` decisions. -/
  c₁₀ : Fin p₁ → Matrix (Fin m) (Fin n) ℝ
  /-- Stage-`1` objective cost matrix `c^1_{k(1)}` on stage-`1` decisions. -/
  c₁₁ : Fin p₁ → Matrix (Fin m) (Fin n) ℝ
  /-- Stage-`2` objective cost matrix `c^0_{k(1)k(2)}` on stage-`0` decisions. -/
  c₂₀ : Fin p₁ → Fin p₂ → Matrix (Fin m) (Fin n) ℝ
  /-- Stage-`2` objective cost matrix `c^1_{k(1)k(2)}` on stage-`1` decisions. -/
  c₂₁ : Fin p₁ → Fin p₂ → Matrix (Fin m) (Fin n) ℝ
  /-- Stage-`2` objective cost matrix `c^2_{k(1)k(2)}` on stage-`2` decisions. -/
  c₂₂ : Fin p₁ → Fin p₂ → Matrix (Fin m) (Fin n) ℝ

namespace ThreeStageLinearProgram
section CoreDefs
variable {p₁ p₂ n m R₀ R₁ R₂ : ℕ} (P : ThreeStageLinearProgram p₁ p₂ n m R₀ R₁ R₂)

/-- Residual stage-`1` right-hand side `β^1_{k(1)} = b^1_{k(1)} - A^0_{k(1)} x^{0*}`. -/
def residualRhs₁ (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) : Fin R₁ → ℝ := P.b₁ k₁ - P.A₁₀ k₁ *ᵥ x₀Star
theorem residualRhs₁_def (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) :
    P.residualRhs₁ x₀Star k₁ = P.b₁ k₁ - P.A₁₀ k₁ *ᵥ x₀Star := rfl
@[simp, grind =] theorem residualRhs₁_apply (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) (r : Fin R₁) :
    P.residualRhs₁ x₀Star k₁ r = P.b₁ k₁ r - ∑ j : Fin n, P.A₁₀ k₁ r j * x₀Star j := rfl
/-- Residual stage-`2` right-hand side `β^2_{k(1)k(2)} = b^2_{k(1)k(2)} - A^0_{k(1)k(2)} x^{0*}`. -/
def residualRhs₂ (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) (k₂ : Fin p₂) : Fin R₂ → ℝ :=
  P.b₂ k₁ k₂ - P.A₂₀ k₁ k₂ *ᵥ x₀Star
theorem residualRhs₂_def (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) (k₂ : Fin p₂) :
    P.residualRhs₂ x₀Star k₁ k₂ = P.b₂ k₁ k₂ - P.A₂₀ k₁ k₂ *ᵥ x₀Star := rfl
@[simp, grind =] theorem residualRhs₂_apply (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) (k₂ : Fin p₂)
    (r : Fin R₂) : P.residualRhs₂ x₀Star k₁ k₂ r =
      P.b₂ k₁ k₂ r - ∑ j : Fin n, P.A₂₀ k₁ k₂ r j * x₀Star j := rfl
/-- First two-stage objective vector `c^0 x^0 + c^0_{k(1)} x^0 + c^1_{k(1)} x^1_{k(1)}`. -/
def firstTwoStageObj (k₁ : Fin p₁) (x₀ : Fin n → ℝ) (x₁ : Fin p₁ → Fin n → ℝ) : Fin m → ℝ :=
  P.c₀ *ᵥ x₀ + P.c₁₀ k₁ *ᵥ x₀ + P.c₁₁ k₁ *ᵥ x₁ k₁
theorem firstTwoStageObj_def (k₁ : Fin p₁) (x₀ : Fin n → ℝ) (x₁ : Fin p₁ → Fin n → ℝ) :
    P.firstTwoStageObj k₁ x₀ x₁ = P.c₀ *ᵥ x₀ + P.c₁₀ k₁ *ᵥ x₀ + P.c₁₁ k₁ *ᵥ x₁ k₁ := rfl
@[simp, grind =] theorem firstTwoStageObj_apply (k₁ : Fin p₁) (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (i : Fin m) : P.firstTwoStageObj k₁ x₀ x₁ i =
      (∑ j, P.c₀ i j * x₀ j) + (∑ j, P.c₁₀ k₁ i j * x₀ j) + ∑ j, P.c₁₁ k₁ i j * x₁ k₁ j := rfl
/-- Second two-stage objective vector `c^1_{k(1)} x^1_{k(1)} + c^2_{k(1)k(2)} x^2_{k(1)k(2)}`. -/
def secondTwoStageObj (k₁ : Fin p₁) (k₂ : Fin p₂) (x₁k : Fin n → ℝ)
    (x₂k : Fin p₂ → Fin n → ℝ) : Fin m → ℝ := P.c₁₁ k₁ *ᵥ x₁k + P.c₂₂ k₁ k₂ *ᵥ x₂k k₂
theorem secondTwoStageObj_def (k₁ : Fin p₁) (k₂ : Fin p₂) (x₁k : Fin n → ℝ)
    (x₂k : Fin p₂ → Fin n → ℝ) :
    P.secondTwoStageObj k₁ k₂ x₁k x₂k = P.c₁₁ k₁ *ᵥ x₁k + P.c₂₂ k₁ k₂ *ᵥ x₂k k₂ := rfl
@[simp, grind =] theorem secondTwoStageObj_apply (k₁ : Fin p₁) (k₂ : Fin p₂) (x₁k : Fin n → ℝ)
    (x₂k : Fin p₂ → Fin n → ℝ) (i : Fin m) : P.secondTwoStageObj k₁ k₂ x₁k x₂k i =
      (∑ j, P.c₁₁ k₁ i j * x₁k j) + ∑ j, P.c₂₂ k₁ k₂ i j * x₂k k₂ j := rfl
/-- Full three-stage objective vector along scenario path `(k₁, k₂)`. -/
def threeStageObj (k₁ : Fin p₁) (k₂ : Fin p₂) (x₀ : Fin n → ℝ) (x₁ : Fin p₁ → Fin n → ℝ)
    (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) : Fin m → ℝ :=
  P.c₀ *ᵥ x₀ + P.c₁₀ k₁ *ᵥ x₀ + P.c₁₁ k₁ *ᵥ x₁ k₁ + P.c₂₀ k₁ k₂ *ᵥ x₀ +
    P.c₂₁ k₁ k₂ *ᵥ x₁ k₁ + P.c₂₂ k₁ k₂ *ᵥ x₂ k₁ k₂
theorem threeStageObj_def (k₁ : Fin p₁) (k₂ : Fin p₂) (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) :
    P.threeStageObj k₁ k₂ x₀ x₁ x₂ = P.c₀ *ᵥ x₀ + P.c₁₀ k₁ *ᵥ x₀ + P.c₁₁ k₁ *ᵥ x₁ k₁ +
      P.c₂₀ k₁ k₂ *ᵥ x₀ + P.c₂₁ k₁ k₂ *ᵥ x₁ k₁ + P.c₂₂ k₁ k₂ *ᵥ x₂ k₁ k₂ := rfl
@[simp, grind =] theorem threeStageObj_apply (k₁ : Fin p₁) (k₂ : Fin p₂) (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) (i : Fin m) :
    P.threeStageObj k₁ k₂ x₀ x₁ x₂ i = (∑ j, P.c₀ i j * x₀ j) + (∑ j, P.c₁₀ k₁ i j * x₀ j) +
      (∑ j, P.c₁₁ k₁ i j * x₁ k₁ j) + (∑ j, P.c₂₀ k₁ k₂ i j * x₀ j) +
      (∑ j, P.c₂₁ k₁ k₂ i j * x₁ k₁ j) + ∑ j, P.c₂₂ k₁ k₂ i j * x₂ k₁ k₂ j := rfl
/-- Decomposition of `threeStageObj` into `firstTwoStageObj` plus stage-`2` cost terms. -/
theorem threeStageObj_eq_firstTwoStageObj_add (k₁ : Fin p₁) (k₂ : Fin p₂) (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) :
    P.threeStageObj k₁ k₂ x₀ x₁ x₂ = P.firstTwoStageObj k₁ x₀ x₁ +
      (P.c₂₀ k₁ k₂ *ᵥ x₀ + P.c₂₁ k₁ k₂ *ᵥ x₁ k₁ + P.c₂₂ k₁ k₂ *ᵥ x₂ k₁ k₂) := by
  ext i; simp only [threeStageObj_apply, firstTwoStageObj_apply, Pi.add_apply, Matrix.mulVec,
    dotProduct]; ring
/-- Feasibility of `(x₀, x₁)` for the first two-stage model extracted from `P`. -/
def IsFirstTwoStageFeasible (x₀ : Fin n → ℝ) (x₁ : Fin p₁ → Fin n → ℝ) : Prop :=
  P.A₀ *ᵥ x₀ ≤ P.b₀ ∧ (∀ k₁, P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁ k₁ ≤ P.b₁ k₁) ∧
    0 ≤ x₀ ∧ ∀ k₁, 0 ≤ x₁ k₁
theorem isFirstTwoStageFeasible_def (x₀ : Fin n → ℝ) (x₁ : Fin p₁ → Fin n → ℝ) :
    P.IsFirstTwoStageFeasible x₀ x₁ = (P.A₀ *ᵥ x₀ ≤ P.b₀ ∧
      (∀ k₁, P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁ k₁ ≤ P.b₁ k₁) ∧ 0 ≤ x₀ ∧ ∀ k₁, 0 ≤ x₁ k₁) := rfl
@[simp, grind =] theorem isFirstTwoStageFeasible_iff {x₀ : Fin n → ℝ} {x₁ : Fin p₁ → Fin n → ℝ} :
    P.IsFirstTwoStageFeasible x₀ x₁ ↔ P.A₀ *ᵥ x₀ ≤ P.b₀ ∧
      (∀ k₁, P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁ k₁ ≤ P.b₁ k₁) ∧ 0 ≤ x₀ ∧ ∀ k₁, 0 ≤ x₁ k₁ := Iff.rfl
/-- Feasibility of `(x₁k, x₂k)` for the second two-stage model under scenario `k₁` and fixed
stage-`0` commitment `x₀Star`. -/
def IsSecondTwoStageFeasible (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) (x₁k : Fin n → ℝ)
    (x₂k : Fin p₂ → Fin n → ℝ) : Prop := P.A₁₁ k₁ *ᵥ x₁k ≤ P.residualRhs₁ x₀Star k₁ ∧
  (∀ k₂, P.A₂₁ k₁ k₂ *ᵥ x₁k + P.A₂₂ k₁ k₂ *ᵥ x₂k k₂ ≤ P.residualRhs₂ x₀Star k₁ k₂) ∧
  0 ≤ x₁k ∧ ∀ k₂, 0 ≤ x₂k k₂
theorem isSecondTwoStageFeasible_def (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) (x₁k : Fin n → ℝ)
    (x₂k : Fin p₂ → Fin n → ℝ) : P.IsSecondTwoStageFeasible x₀Star k₁ x₁k x₂k =
      (P.A₁₁ k₁ *ᵥ x₁k ≤ P.residualRhs₁ x₀Star k₁ ∧ (∀ k₂, P.A₂₁ k₁ k₂ *ᵥ x₁k +
        P.A₂₂ k₁ k₂ *ᵥ x₂k k₂ ≤ P.residualRhs₂ x₀Star k₁ k₂) ∧ 0 ≤ x₁k ∧ ∀ k₂, 0 ≤ x₂k k₂) := rfl
@[simp, grind =] theorem isSecondTwoStageFeasible_iff {x₀Star : Fin n → ℝ} {k₁ : Fin p₁}
    {x₁k : Fin n → ℝ} {x₂k : Fin p₂ → Fin n → ℝ} :
    P.IsSecondTwoStageFeasible x₀Star k₁ x₁k x₂k ↔ P.A₁₁ k₁ *ᵥ x₁k ≤ P.residualRhs₁ x₀Star k₁ ∧
      (∀ k₂, P.A₂₁ k₁ k₂ *ᵥ x₁k + P.A₂₂ k₁ k₂ *ᵥ x₂k k₂ ≤ P.residualRhs₂ x₀Star k₁ k₂) ∧
      0 ≤ x₁k ∧ ∀ k₂, 0 ≤ x₂k k₂ := Iff.rfl
/-- Unshifted linear-inequality characterization of `IsSecondTwoStageFeasible`. -/
theorem isSecondTwoStageFeasible_iff_add {x₀Star : Fin n → ℝ} {k₁ : Fin p₁} {x₁k : Fin n → ℝ}
    {x₂k : Fin p₂ → Fin n → ℝ} : P.IsSecondTwoStageFeasible x₀Star k₁ x₁k x₂k ↔
      P.A₁₀ k₁ *ᵥ x₀Star + P.A₁₁ k₁ *ᵥ x₁k ≤ P.b₁ k₁ ∧
        (∀ k₂, P.A₂₀ k₁ k₂ *ᵥ x₀Star + P.A₂₁ k₁ k₂ *ᵥ x₁k + P.A₂₂ k₁ k₂ *ᵥ x₂k k₂ ≤
          P.b₂ k₁ k₂) ∧ 0 ≤ x₁k ∧ ∀ k₂, 0 ≤ x₂k k₂ := by
  simp only [isSecondTwoStageFeasible_iff, Pi.le_def, residualRhs₁_apply, residualRhs₂_apply,
    Pi.add_apply, Matrix.mulVec, dotProduct]
  refine and_congr (forall_congr' fun r ↦ le_sub_iff_add_le') (and_congr ?_ Iff.rfl)
  exact forall_congr' fun k₂ ↦ forall_congr' fun r ↦ by
    rw [le_sub_iff_add_le']; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Feasibility of `(x₀, x₁, x₂)` for the full three-stage linear program `P`. -/
def IsThreeStageFeasible (x₀ : Fin n → ℝ) (x₁ : Fin p₁ → Fin n → ℝ)
    (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) : Prop :=
  P.A₀ *ᵥ x₀ ≤ P.b₀ ∧ (∀ k₁, P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁ k₁ ≤ P.b₁ k₁) ∧
    (∀ k₁ k₂, P.A₂₀ k₁ k₂ *ᵥ x₀ + P.A₂₁ k₁ k₂ *ᵥ x₁ k₁ + P.A₂₂ k₁ k₂ *ᵥ x₂ k₁ k₂ ≤
      P.b₂ k₁ k₂) ∧ 0 ≤ x₀ ∧ (∀ k₁, 0 ≤ x₁ k₁) ∧ ∀ k₁ k₂, 0 ≤ x₂ k₁ k₂
theorem isThreeStageFeasible_def (x₀ : Fin n → ℝ) (x₁ : Fin p₁ → Fin n → ℝ)
    (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) : P.IsThreeStageFeasible x₀ x₁ x₂ =
      (P.A₀ *ᵥ x₀ ≤ P.b₀ ∧ (∀ k₁, P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁ k₁ ≤ P.b₁ k₁) ∧
      (∀ k₁ k₂, P.A₂₀ k₁ k₂ *ᵥ x₀ + P.A₂₁ k₁ k₂ *ᵥ x₁ k₁ + P.A₂₂ k₁ k₂ *ᵥ x₂ k₁ k₂ ≤
        P.b₂ k₁ k₂) ∧ 0 ≤ x₀ ∧ (∀ k₁, 0 ≤ x₁ k₁) ∧ ∀ k₁ k₂, 0 ≤ x₂ k₁ k₂) := rfl
@[simp, grind =] theorem isThreeStageFeasible_iff {x₀ : Fin n → ℝ} {x₁ : Fin p₁ → Fin n → ℝ}
    {x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ} : P.IsThreeStageFeasible x₀ x₁ x₂ ↔
      P.A₀ *ᵥ x₀ ≤ P.b₀ ∧ (∀ k₁, P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁ k₁ ≤ P.b₁ k₁) ∧
      (∀ k₁ k₂, P.A₂₀ k₁ k₂ *ᵥ x₀ + P.A₂₁ k₁ k₂ *ᵥ x₁ k₁ + P.A₂₂ k₁ k₂ *ᵥ x₂ k₁ k₂ ≤
        P.b₂ k₁ k₂) ∧ 0 ≤ x₀ ∧ (∀ k₁, 0 ≤ x₁ k₁) ∧ ∀ k₁ k₂, 0 ≤ x₂ k₁ k₂ := Iff.rfl
/-- Every three-stage feasible triple projects to a feasible solution of the first two-stage
model. -/
theorem isFirstTwoStageFeasible_of_isThreeStageFeasible {x₀ : Fin n → ℝ}
    {x₁ : Fin p₁ → Fin n → ℝ} {x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ}
    (h : P.IsThreeStageFeasible x₀ x₁ x₂) : P.IsFirstTwoStageFeasible x₀ x₁ :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
/-- Every three-stage feasible triple yields, for each `k₁ : Fin p₁`, a feasible solution of the
second two-stage model parameterized by `x₀`. -/
theorem isSecondTwoStageFeasible_of_isThreeStageFeasible {x₀ : Fin n → ℝ}
    {x₁ : Fin p₁ → Fin n → ℝ} {x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ}
    (h : P.IsThreeStageFeasible x₀ x₁ x₂) (k₁ : Fin p₁) :
    P.IsSecondTwoStageFeasible x₀ k₁ (x₁ k₁) (x₂ k₁) :=
  P.isSecondTwoStageFeasible_iff_add.mpr ⟨h.2.1 k₁, h.2.2.1 k₁, h.2.2.2.2.1 k₁, h.2.2.2.2.2 k₁⟩

/-! ### Moving-horizon feasibility and equivalence with three-stage feasibility -/

/-- Two-stage moving-horizon feasibility: there exists a first-stage contingency vector
`x₁Under` making `(x₀, x₁Under)` feasible for the first two-stage model, and for every `k₁`,
`(x₁Bar k₁, x₂Bar k₁)` is feasible for the second two-stage model parameterized by `x₀`. -/
def IsMovingHorizonFeasible (x₀ : Fin n → ℝ) (x₁Bar : Fin p₁ → Fin n → ℝ)
    (x₂Bar : Fin p₁ → Fin p₂ → Fin n → ℝ) : Prop :=
  (∃ x₁Under : Fin p₁ → Fin n → ℝ, P.IsFirstTwoStageFeasible x₀ x₁Under) ∧
    ∀ k₁, P.IsSecondTwoStageFeasible x₀ k₁ (x₁Bar k₁) (x₂Bar k₁)
theorem isMovingHorizonFeasible_def (x₀ : Fin n → ℝ) (x₁Bar : Fin p₁ → Fin n → ℝ)
    (x₂Bar : Fin p₁ → Fin p₂ → Fin n → ℝ) : P.IsMovingHorizonFeasible x₀ x₁Bar x₂Bar =
      ((∃ x₁Under : Fin p₁ → Fin n → ℝ, P.IsFirstTwoStageFeasible x₀ x₁Under) ∧
        ∀ k₁, P.IsSecondTwoStageFeasible x₀ k₁ (x₁Bar k₁) (x₂Bar k₁)) := rfl
@[simp, grind =] theorem isMovingHorizonFeasible_iff {x₀ : Fin n → ℝ}
    {x₁Bar : Fin p₁ → Fin n → ℝ} {x₂Bar : Fin p₁ → Fin p₂ → Fin n → ℝ} :
    P.IsMovingHorizonFeasible x₀ x₁Bar x₂Bar ↔
      (∃ x₁Under : Fin p₁ → Fin n → ℝ, P.IsFirstTwoStageFeasible x₀ x₁Under) ∧
        ∀ k₁, P.IsSecondTwoStageFeasible x₀ k₁ (x₁Bar k₁) (x₂Bar k₁) := Iff.rfl
/-- Unconditional equivalence between joint first-stage lookahead `∃ x₁Under` and scenario-wise
lookahead `∀ k₁, ∃ x₁k` alongside stage-`0` feasibility. -/
theorem isMovingHorizonFeasible_iff_stageZero_and_forall_exists {x₀ : Fin n → ℝ}
    {x₁Bar : Fin p₁ → Fin n → ℝ} {x₂Bar : Fin p₁ → Fin p₂ → Fin n → ℝ} :
    P.IsMovingHorizonFeasible x₀ x₁Bar x₂Bar ↔
      (P.A₀ *ᵥ x₀ ≤ P.b₀ ∧ 0 ≤ x₀ ∧ ∀ k₁ : Fin p₁, ∃ x₁k : Fin n → ℝ,
        P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁k ≤ P.b₁ k₁ ∧ 0 ≤ x₁k) ∧
      ∀ k₁, P.IsSecondTwoStageFeasible x₀ k₁ (x₁Bar k₁) (x₂Bar k₁) := by
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨x₁Under, h0, h1, hx0, hx1⟩; exact ⟨h0, hx0, fun k₁ ↦ ⟨x₁Under k₁, h1 k₁, hx1 k₁⟩⟩
  · rintro ⟨h0, hx0, hk⟩; classical
    exact ⟨fun k₁ ↦ Classical.choose (hk k₁), h0, fun k₁ ↦ (Classical.choose_spec (hk k₁)).1,
      hx0, fun k₁ ↦ (Classical.choose_spec (hk k₁)).2⟩
/-- When `[NeZero p₁]`, moving-horizon feasibility is equivalent to scenario-wise existence of a
feasible first two-stage pair `(x₀, x₁k)` together with second two-stage feasibility of
`(x₁Bar k₁, x₂Bar k₁)`. -/
theorem isMovingHorizonFeasible_iff_forall_exists [NeZero p₁] {x₀ : Fin n → ℝ}
    {x₁Bar : Fin p₁ → Fin n → ℝ} {x₂Bar : Fin p₁ → Fin p₂ → Fin n → ℝ} :
    P.IsMovingHorizonFeasible x₀ x₁Bar x₂Bar ↔
      (∀ k₁ : Fin p₁, ∃ x₁k : Fin n → ℝ, P.A₀ *ᵥ x₀ ≤ P.b₀ ∧
        P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁k ≤ P.b₁ k₁ ∧ 0 ≤ x₀ ∧ 0 ≤ x₁k) ∧
      ∀ k₁, P.IsSecondTwoStageFeasible x₀ k₁ (x₁Bar k₁) (x₂Bar k₁) := by
  rw [P.isMovingHorizonFeasible_iff_stageZero_and_forall_exists]
  refine and_congr ⟨fun ⟨h0, hx0, hk⟩ k₁ ↦ ?_, fun hk ↦ ?_⟩ Iff.rfl
  · obtain ⟨x₁k, h1k, hx1k⟩ := hk k₁; exact ⟨x₁k, h0, h1k, hx0, hx1k⟩
  · obtain ⟨_, h0, _, hx0, _⟩ := hk 0
    exact ⟨h0, hx0, fun k₁ ↦ by obtain ⟨x₁k, _, h1k, _, hx1k⟩ := hk k₁; exact ⟨x₁k, h1k, hx1k⟩⟩
/-- Pointwise equivalence of two-stage moving-horizon feasibility and three-stage feasibility. -/
theorem isMovingHorizonFeasible_iff_isThreeStageFeasible {x₀ : Fin n → ℝ}
    {x₁ : Fin p₁ → Fin n → ℝ} {x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ} :
    P.IsMovingHorizonFeasible x₀ x₁ x₂ ↔ P.IsThreeStageFeasible x₀ x₁ x₂ := by
  refine ⟨?_, fun h3 ↦ ⟨⟨x₁, P.isFirstTwoStageFeasible_of_isThreeStageFeasible h3⟩,
    P.isSecondTwoStageFeasible_of_isThreeStageFeasible h3⟩⟩
  rintro ⟨⟨_, h1_A0, _, h1_x0, _⟩, h2⟩
  have h2' : ∀ k₁, P.A₁₀ k₁ *ᵥ x₀ + P.A₁₁ k₁ *ᵥ x₁ k₁ ≤ P.b₁ k₁ ∧
      (∀ k₂, P.A₂₀ k₁ k₂ *ᵥ x₀ + P.A₂₁ k₁ k₂ *ᵥ x₁ k₁ + P.A₂₂ k₁ k₂ *ᵥ x₂ k₁ k₂ ≤ P.b₂ k₁ k₂) ∧
      0 ≤ x₁ k₁ ∧ ∀ k₂, 0 ≤ x₂ k₁ k₂ := fun k₁ ↦ P.isSecondTwoStageFeasible_iff_add.mp (h2 k₁)
  exact ⟨h1_A0, fun k₁ ↦ (h2' k₁).1, fun k₁ k₂ ↦ (h2' k₁).2.1 k₂, h1_x0,
    fun k₁ ↦ (h2' k₁).2.2.1, fun k₁ k₂ ↦ (h2' k₁).2.2.2 k₂⟩
/-- Model-level feasibility equivalence: the two-stage moving-horizon model is feasible if and
only if the corresponding three-stage linear model is feasible. -/
theorem exists_isMovingHorizonFeasible_iff_exists_isThreeStageFeasible :
    (∃ x₀ x₁ x₂, P.IsMovingHorizonFeasible x₀ x₁ x₂) ↔
      (∃ x₀ x₁ x₂, P.IsThreeStageFeasible x₀ x₁ x₂) := by
  simp only [P.isMovingHorizonFeasible_iff_isThreeStageFeasible]
end CoreDefs
end ThreeStageLinearProgram

/-! ### Equivalence bridge to `LinearMultiStageProgram` -/

section LinearBridge
/-- Unpacks a `3`-stage policy `MultiStagePolicy 3 ![p₁, p₂] n` into `(x₀, x₁, x₂)`. -/
def threeStagePolicyEquiv (p₁ p₂ n : ℕ) :
    MultiStagePolicy 3 ![p₁, p₂] n ≃
      (Fin n → ℝ) × (Fin p₁ → Fin n → ℝ) × (Fin p₁ → Fin p₂ → Fin n → ℝ) where
  toFun X := (X.init, fun k₁ ↦ X.recourse 0 fun s ↦ match s with | ⟨0, _⟩ => k₁,
    fun k₁ k₂ ↦ X.recourse 1 fun s ↦ match s with | ⟨0, _⟩ => k₁ | ⟨1, _⟩ => k₂)
  invFun q := ⟨q.1, fun t hist ↦
    match t with | ⟨0, _⟩ => q.2.1 (hist 0) | ⟨1, _⟩ => q.2.2 (hist 0) (hist 1)⟩
  left_inv X := by
    ext t hist j; · rfl
    rcases t with ⟨_ | _ | tv, hlt⟩
    · exact congrArg (fun h ↦ X.recourse 0 h j) (by funext s; fin_cases s; rfl)
    · exact congrArg (fun h ↦ X.recourse 1 h j) (by funext s; fin_cases s <;> rfl)
    · omega
  right_inv q := by rcases q with ⟨x₀, x₁, x₂⟩; rfl
@[simp] theorem threeStagePolicyEquiv_apply {p₁ p₂ n : ℕ} (X : MultiStagePolicy 3 ![p₁, p₂] n) :
    threeStagePolicyEquiv p₁ p₂ n X = (X.init,
      fun (k₁ : Fin p₁) ↦ X.recourse 0 fun s ↦ match s with | ⟨0, _⟩ => k₁,
      fun (k₁ : Fin p₁) (k₂ : Fin p₂) ↦
        X.recourse 1 fun s ↦ match s with | ⟨0, _⟩ => k₁ | ⟨1, _⟩ => k₂) := rfl
@[simp] theorem threeStagePolicyEquiv_symm_apply_init {p₁ p₂ n : ℕ} (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) :
    ((threeStagePolicyEquiv p₁ p₂ n).symm (x₀, x₁, x₂)).init = x₀ := rfl
@[simp] theorem threeStagePolicyEquiv_symm_apply_recourse_zero {p₁ p₂ n : ℕ} (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ)
    (hist : ScenarioPrefix ![p₁, p₂] 1 (by decide)) :
    ((threeStagePolicyEquiv p₁ p₂ n).symm (x₀, x₁, x₂)).recourse 0 hist =
      x₁ (Fin.cast (by rfl) (hist 0)) := rfl
@[simp] theorem threeStagePolicyEquiv_symm_apply_recourse_one {p₁ p₂ n : ℕ} (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ)
    (hist : ScenarioPrefix ![p₁, p₂] 2 (by decide)) :
    ((threeStagePolicyEquiv p₁ p₂ n).symm (x₀, x₁, x₂)).recourse 1 hist =
      x₂ (Fin.cast (by rfl) (hist 0)) (Fin.cast (by rfl) (hist 1)) := rfl
/-- Stage-`0` scenario count equality `twoStageScenarios (T := 3) hT ![p₁, p₂] s = p₁`. -/
theorem twoStageScenarios_three_eq (p₁ p₂ : ℕ) (hT : 2 ≤ 3) (s : Fin 1) :
    twoStageScenarios (T := 3) hT ![p₁, p₂] ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_refl 1)⟩ =
      p₁ := by fin_cases s; exact twoStageScenarios_apply hT (![p₁, p₂] : Fin 2 → ℕ) 0
/-- Equivalence unpacking a truncated two-stage policy into `(x₀, x₁)`. -/
def twoStagePolicyEquiv (p₁ p₂ n : ℕ) (hT : 2 ≤ 3 := by decide) :
    MultiStagePolicy 2 (twoStageScenarios (T := 3) hT ![p₁, p₂]) n ≃
      (Fin n → ℝ) × (Fin p₁ → Fin n → ℝ) where
  toFun Y := (Y.init, fun k₁ ↦
    Y.recourse 0 fun s ↦ Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT s).symm k₁)
  invFun q := ⟨q.1, fun _ hist ↦ q.2 (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (hist 0))⟩
  left_inv Y := by
    ext t hist j; · rfl
    rcases t with ⟨_ | tv, hlt⟩
    · exact congrArg (fun h ↦ Y.recourse 0 h j) (by
        funext s; fin_cases s; simp only [Fin.zero_eta, Fin.cast_cast, Fin.cast_eq_self])
    · omega
  right_inv q := by rcases q with ⟨x₀, x₁⟩; ext k₁ j <;> simp only [Fin.cast_cast, Fin.cast_eq_self]
@[simp] theorem twoStagePolicyEquiv_apply {p₁ p₂ n : ℕ} (hT : 2 ≤ 3)
    (Y : MultiStagePolicy 2 (twoStageScenarios (T := 3) hT ![p₁, p₂]) n) :
    twoStagePolicyEquiv p₁ p₂ n hT Y = (Y.init, fun k₁ ↦
      Y.recourse 0 fun s ↦ Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT s).symm k₁) := rfl
@[simp] theorem twoStagePolicyEquiv_symm_apply_init {p₁ p₂ n : ℕ} (hT : 2 ≤ 3) (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) : ((twoStagePolicyEquiv p₁ p₂ n hT).symm (x₀, x₁)).init = x₀ := rfl
@[simp] theorem twoStagePolicyEquiv_symm_apply_recourse {p₁ p₂ n : ℕ} (hT : 2 ≤ 3) (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ)
    (hist : ScenarioPrefix (twoStageScenarios (T := 3) hT ![p₁, p₂]) 1 (by decide)) :
    ((twoStagePolicyEquiv p₁ p₂ n hT).symm (x₀, x₁)).recourse 0 hist =
      x₁ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (hist 0)) := rfl

private lemma twoStage_isLinearFeasible_iff {q : Fin 1 → ℕ} {n m : ℕ} {R : Fin 2 → ℕ}
    (L : LinearMultiStageProgram 2 q n m R) (Y : MultiStagePolicy 2 q n) :
    L.IsLinearFeasible Y ↔
      (∀ r : Fin (R 0), (∑ j, L.constrMat 0 (fun s ↦ s.elim0) 0 r j * Y.init j) ≤
        L.constrRhs 0 (fun s ↦ s.elim0) r) ∧
      (∀ (hist : ScenarioPrefix q 1 (by decide)) (r : Fin (R 1)),
        (∑ j, L.constrMat 1 hist 0 r j * Y.init j) +
          (∑ j, L.constrMat 1 hist 1 r j * Y.recourse 0 hist j) ≤ L.constrRhs 1 hist r) ∧
      (∀ j, 0 ≤ Y.init j) ∧
      (∀ (hist : ScenarioPrefix q 1 (by decide)) j, 0 ≤ Y.recourse 0 hist j) := by
  have hc2 : ∀ {P : ∀ t : Fin 2, ScenarioPrefix q t.val (Nat.le_sub_one_of_lt t.isLt) →
      Fin (R t) → Prop}, (∀ t hist r, P t hist r) ↔
      (∀ (h : ScenarioPrefix q 0 (by decide)) (r : Fin (R 0)), P 0 h r) ∧
      (∀ (h : ScenarioPrefix q 1 (by decide)) (r : Fin (R 1)), P 1 h r) :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ t ↦ by fin_cases t <;> assumption⟩
  have hrec : (∀ (t : Fin 1) hist j, 0 ≤ Y.recourse t hist j) ↔
      ∀ (hist : ScenarioPrefix q 1 (by decide)) j, 0 ≤ Y.recourse 0 hist j :=
    ⟨fun h ↦ h 0, fun h t ↦ by fin_cases t; exact h⟩
  rw [LinearMultiStageProgram.isLinearFeasible_iff, hc2, hrec, and_assoc]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · refine ⟨fun h r ↦ ?_, fun h hist r ↦ ?_⟩
    · have h0 := h (fun s ↦ s.elim0) r; erw [Fin.sum_univ_one, prefixDecisionChain_zero] at h0
      exact h0
    · erw [Fin.sum_univ_one, prefixDecisionChain_zero]
      rw [show hist = (fun s ↦ s.elim0) from funext fun s ↦ s.elim0]; exact h r
  · refine forall₂_congr fun hist r ↦ ?_; erw [Fin.sum_univ_two, prefixDecisionChain_zero]
    rw [show prefixDecisionChain Y hist 1 = Y.recourse 0 hist from
      (prefixDecisionChain_succ Y hist (0 : Fin 1)).trans
        (congrArg (Y.recourse 0) (truncatePrefix_self hist))]

namespace ThreeStageLinearProgram
variable {p₁ p₂ n m R₀ R₁ R₂ : ℕ} (P : ThreeStageLinearProgram p₁ p₂ n m R₀ R₁ R₂)
/-- Embeds a `ThreeStageLinearProgram p₁ p₂ n m R₀ R₁ R₂` into `LinearMultiStageProgram`. -/
def toLinearMultiStageProgram : LinearMultiStageProgram 3 ![p₁, p₂] n m ![R₀, R₁, R₂] where
  costCoeff θ hist τ i j := match θ with
    | ⟨0, _⟩ => P.c₀ i j
    | ⟨1, _⟩ => match τ with | ⟨0, _⟩ => P.c₁₀ (hist 0) i j | ⟨1, _⟩ => P.c₁₁ (hist 0) i j
    | ⟨2, _⟩ => match τ with
      | ⟨0, _⟩ => P.c₂₀ (hist 0) (hist 1) i j | ⟨1, _⟩ => P.c₂₁ (hist 0) (hist 1) i j
      | ⟨2, _⟩ => P.c₂₂ (hist 0) (hist 1) i j
  constrMat t hist τ r j := match t with
    | ⟨0, _⟩ => P.A₀ r j
    | ⟨1, _⟩ => match τ with | ⟨0, _⟩ => P.A₁₀ (hist 0) r j | ⟨1, _⟩ => P.A₁₁ (hist 0) r j
    | ⟨2, _⟩ => match τ with
      | ⟨0, _⟩ => P.A₂₀ (hist 0) (hist 1) r j | ⟨1, _⟩ => P.A₂₁ (hist 0) (hist 1) r j
      | ⟨2, _⟩ => P.A₂₂ (hist 0) (hist 1) r j
  constrRhs t hist r := match t with
    | ⟨0, _⟩ => P.b₀ r | ⟨1, _⟩ => P.b₁ (hist 0) r | ⟨2, _⟩ => P.b₂ (hist 0) (hist 1) r

/-- Linear feasibility of `X` for `P.toLinearMultiStageProgram` is equivalent to three-stage
feasibility of `(x₀, x₁, x₂) = threeStagePolicyEquiv p₁ p₂ n X`. -/
theorem toLinearMultiStageProgram_isLinearFeasible_iff (X : MultiStagePolicy 3 ![p₁, p₂] n) :
    P.toLinearMultiStageProgram.IsLinearFeasible X ↔
      P.IsThreeStageFeasible (threeStagePolicyEquiv p₁ p₂ n X).1
        (threeStagePolicyEquiv p₁ p₂ n X).2.1 (threeStagePolicyEquiv p₁ p₂ n X).2.2 := by
  have hc3 : ∀ {P : ∀ t : Fin 3, ScenarioPrefix ![p₁, p₂] t.val (Nat.le_sub_one_of_lt t.isLt) →
      Fin (![R₀, R₁, R₂] t) → Prop}, (∀ t hist r, P t hist r) ↔
      (∀ (h : ScenarioPrefix ![p₁, p₂] 0 (by decide)) (r : Fin R₀), P 0 h r) ∧
      (∀ (h : ScenarioPrefix ![p₁, p₂] 1 (by decide)) (r : Fin R₁), P 1 h r) ∧
      (∀ (h : ScenarioPrefix ![p₁, p₂] 2 (by decide)) (r : Fin R₂), P 2 h r) :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ t ↦ by fin_cases t <;> assumption⟩
  have hrec3 : ∀ {P : ∀ t : Fin 2, ScenarioPrefix ![p₁, p₂] (t.val + 1)
      (Nat.succ_le_of_lt t.isLt) → Fin n → Prop}, (∀ t hist j, P t hist j) ↔
      (∀ (h : ScenarioPrefix ![p₁, p₂] 1 (by decide)) (j : Fin n), P 0 h j) ∧
      (∀ (h : ScenarioPrefix ![p₁, p₂] 2 (by decide)) (j : Fin n), P 1 h j) :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ t ↦ by fin_cases t <;> assumption⟩
  rw [LinearMultiStageProgram.isLinearFeasible_iff, isThreeStageFeasible_iff, hc3, hrec3]
  simp only [threeStagePolicyEquiv_apply, Pi.le_def, Pi.add_apply, Pi.zero_apply, Matrix.mulVec,
    dotProduct]
  have h1 : ∀ (h : ScenarioPrefix ![p₁, p₂] 1 (by decide)),
      h = fun s : Fin 1 ↦ match s with | ⟨0, _⟩ => h 0 := fun _ ↦ by funext s; fin_cases s; rfl
  have h2 : ∀ (h : ScenarioPrefix ![p₁, p₂] 2 (by decide)), h = fun s : Fin 2 ↦
      match s with | ⟨0, _⟩ => h 0 | ⟨1, _⟩ => h 1 := fun _ ↦ by funext s; fin_cases s <;> rfl
  constructor
  · rintro ⟨⟨hc0, hc1, hc2⟩, hi, hr0, hr1⟩
    refine ⟨fun r ↦ ?_, fun k₁ r ↦ ?_, fun k₁ k₂ r ↦ ?_, hi, fun _ j ↦ hr0 _ j, fun _ _ j ↦ hr1 _ j⟩
    · have h0 := hc0 (fun s ↦ s.elim0) r; erw [Fin.sum_univ_one, prefixDecisionChain_zero] at h0
      exact h0
    · let hk₁ : ScenarioPrefix ![p₁, p₂] 1 (by decide) := fun s ↦ match s with | ⟨0, _⟩ => k₁
      have hk := hc1 hk₁ r; erw [Fin.sum_univ_two, prefixDecisionChain_zero] at hk
      rw [show prefixDecisionChain X hk₁ 1 = X.recourse 0 hk₁ from
        (prefixDecisionChain_succ X hk₁ (0 : Fin 1)).trans
          (congrArg (X.recourse 0) (truncatePrefix_self hk₁))] at hk; exact hk
    · let hk₂ : ScenarioPrefix ![p₁, p₂] 2 (by decide) :=
        fun s ↦ match s with | ⟨0, _⟩ => k₁ | ⟨1, _⟩ => k₂
      have hk := hc2 hk₂ r; erw [Fin.sum_univ_three, prefixDecisionChain_zero] at hk
      erw [(prefixDecisionChain_succ X hk₂ (0 : Fin 2)).trans (congrArg (X.recourse 0) (h1 _)),
        (prefixDecisionChain_succ X hk₂ (1 : Fin 2)).trans
          (congrArg (X.recourse 1) (truncatePrefix_self hk₂))] at hk; exact hk
  · rintro ⟨hA0, hA1, hA2, hx0, hx1, hx2⟩
    refine ⟨⟨fun _ r ↦ ?_, fun hist r ↦ ?_, fun hist r ↦ ?_⟩, hx0,
      fun hist j ↦ by rw [h1 hist]; exact hx1 (hist 0) j,
      fun hist j ↦ by rw [h2 hist]; exact hx2 (hist 0) (hist 1) j⟩
    · erw [Fin.sum_univ_one, prefixDecisionChain_zero]; exact hA0 r
    · erw [Fin.sum_univ_two, prefixDecisionChain_zero]
      rw [show prefixDecisionChain X hist 1 = X.recourse 0 hist from
        (prefixDecisionChain_succ X hist (0 : Fin 1)).trans
          (congrArg (X.recourse 0) (truncatePrefix_self hist))]
      have hh := hA1 (hist 0) r; erw [← h1 hist] at hh; exact hh
    · erw [Fin.sum_univ_three, prefixDecisionChain_zero]
      erw [(prefixDecisionChain_succ X hist (0 : Fin 2)).trans (congrArg (X.recourse 0) (h1 _)),
        (prefixDecisionChain_succ X hist (1 : Fin 2)).trans
          (congrArg (X.recourse 1) (truncatePrefix_self hist)), h2 hist]
      exact hA2 (hist 0) (hist 1) r

/-- Three-stage feasibility of `(x₀, x₁, x₂)` is equivalent to linear feasibility of
`(threeStagePolicyEquiv p₁ p₂ n).symm (x₀, x₁, x₂)` for `P.toLinearMultiStageProgram`. -/
theorem isThreeStageFeasible_iff_toLinearMultiStageProgram (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) :
    P.IsThreeStageFeasible x₀ x₁ x₂ ↔ P.toLinearMultiStageProgram.IsLinearFeasible
      ((threeStagePolicyEquiv p₁ p₂ n).symm (x₀, x₁, x₂)) := by
  rw [P.toLinearMultiStageProgram_isLinearFeasible_iff,
    Equiv.apply_symm_apply (threeStagePolicyEquiv p₁ p₂ n)]

/-- Moving-horizon feasibility of `(x₀, x₁, x₂)` is equivalent to linear feasibility of the
corresponding `3`-stage policy in `P.toLinearMultiStageProgram`. -/
theorem isMovingHorizonFeasible_iff_toLinearMultiStageProgram (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) (x₂ : Fin p₁ → Fin p₂ → Fin n → ℝ) :
    P.IsMovingHorizonFeasible x₀ x₁ x₂ ↔ P.toLinearMultiStageProgram.IsLinearFeasible
      ((threeStagePolicyEquiv p₁ p₂ n).symm (x₀, x₁, x₂)) :=
  P.isMovingHorizonFeasible_iff_isThreeStageFeasible.trans
    (P.isThreeStageFeasible_iff_toLinearMultiStageProgram x₀ x₁ x₂)

private abbrev TruncPrefix (p₁ p₂ : ℕ) (hT : 2 ≤ 3) (len : ℕ) (hl : len ≤ 1) :=
  ScenarioPrefix (twoStageScenarios (T := 3) hT ![p₁, p₂]) len hl

/-- Linear feasibility of `Y` for the two-stage truncation of `P.toLinearMultiStageProgram`
is equivalent to `P.IsFirstTwoStageFeasible` on the unpacked components of `Y`. -/
theorem twoStageTruncate_toLinearMultiStageProgram_isLinearFeasible_iff (hT : 2 ≤ 3)
    (Y : MultiStagePolicy 2 (twoStageScenarios (T := 3) hT ![p₁, p₂]) n) :
    (P.toLinearMultiStageProgram.twoStageTruncate hT).IsLinearFeasible Y ↔
      P.IsFirstTwoStageFeasible (twoStagePolicyEquiv p₁ p₂ n hT Y).1
        (twoStagePolicyEquiv p₁ p₂ n hT Y).2 := by
  let L₂ := P.toLinearMultiStageProgram.twoStageTruncate hT
  change L₂.IsLinearFeasible Y ↔ _
  rw [twoStage_isLinearFeasible_iff, isFirstTwoStageFeasible_iff]
  simp only [twoStagePolicyEquiv_apply, Pi.le_def, Pi.add_apply, Pi.zero_apply, Matrix.mulVec,
    dotProduct]
  have hcan : ∀ (hist : TruncPrefix p₁ p₂ hT 1 (by decide)), hist = fun s ↦
      Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT s).symm
        (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (hist 0)) := fun hist ↦ by
    funext s; fin_cases s; simp only [Fin.zero_eta, Fin.cast_cast, Fin.cast_eq_self]
  constructor
  · rintro ⟨hc0, hc1, hx0, hx1⟩
    refine ⟨fun r ↦ ?_, fun k₁ r ↦ ?_, hx0, fun _ j ↦ hx1 _ j⟩
    · have h0 := hc0 r; erw [show L₂.constrMat 0 (fun s ↦ s.elim0) 0 r = P.A₀ (Fin.cast rfl r)
        from rfl, show L₂.constrRhs 0 (fun s ↦ s.elim0) r = P.b₀ (Fin.cast rfl r) from rfl] at h0
      exact h0
    · let h1 : TruncPrefix p₁ p₂ hT 1 (by decide) :=
        fun s ↦ Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT s).symm k₁
      have hc1' := hc1 h1 r
      erw [show L₂.constrMat 1 h1 0 r =
          P.A₁₀ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (h1 0)) (Fin.cast rfl r) from rfl,
        show L₂.constrMat 1 h1 1 r =
          P.A₁₁ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (h1 0)) (Fin.cast rfl r) from rfl,
        show L₂.constrRhs 1 h1 r =
          P.b₁ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (h1 0)) (Fin.cast rfl r) from rfl]
        at hc1'
      simp only [h1, Fin.cast_cast, Fin.cast_eq_self] at hc1'; exact hc1'
  · rintro ⟨hA0, hA1, hx0, hx1⟩
    refine ⟨fun r ↦ ?_, fun hist r ↦ ?_, hx0, fun hist j ↦ by rw [hcan hist]; exact hx1 _ j⟩
    · erw [show L₂.constrMat 0 (fun s ↦ s.elim0) 0 r = P.A₀ (Fin.cast rfl r) from rfl,
        show L₂.constrRhs 0 (fun s ↦ s.elim0) r = P.b₀ (Fin.cast rfl r) from rfl]; exact hA0 r
    · erw [show L₂.constrMat 1 hist 0 r = P.A₁₀ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0)
          (hist 0)) (Fin.cast rfl r) from rfl,
        show L₂.constrMat 1 hist 1 r = P.A₁₁ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0)
          (hist 0)) (Fin.cast rfl r) from rfl,
        show L₂.constrRhs 1 hist r = P.b₁ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0)
          (hist 0)) (Fin.cast rfl r) from rfl]
      rw [congrArg (Y.recourse 0) (hcan hist)]
      exact hA1 (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (hist 0)) (Fin.cast rfl r)

/-- First two-stage feasibility of `(x₀, x₁)` is equivalent to linear feasibility of
`(twoStagePolicyEquiv p₁ p₂ n hT).symm (x₀, x₁)` for
`P.toLinearMultiStageProgram.twoStageTruncate hT`. -/
theorem isFirstTwoStageFeasible_iff_twoStageTruncate (hT : 2 ≤ 3) (x₀ : Fin n → ℝ)
    (x₁ : Fin p₁ → Fin n → ℝ) : P.IsFirstTwoStageFeasible x₀ x₁ ↔
      (P.toLinearMultiStageProgram.twoStageTruncate hT).IsLinearFeasible
        ((twoStagePolicyEquiv p₁ p₂ n hT).symm (x₀, x₁)) := by
  rw [P.twoStageTruncate_toLinearMultiStageProgram_isLinearFeasible_iff hT,
    Equiv.apply_symm_apply (twoStagePolicyEquiv p₁ p₂ n hT)]

/-- Second two-stage linear program parameterized by stage-`0` commitment `x₀Star` and first-stage
scenario `k₁`, expressed as a `2`-stage `LinearMultiStageProgram`. -/
def secondTwoStageProgram (x₀Star : Fin n → ℝ) (k₁ : Fin p₁) :
    LinearMultiStageProgram 2 (fun _ ↦ p₂) n m ![R₁, R₂] where
  costCoeff θ hist τ i j := match θ with
    | ⟨0, _⟩ => P.c₁₁ k₁ i j
    | ⟨1, _⟩ => match τ with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => P.c₂₂ k₁ (hist 0) i j
  constrMat t hist τ r j := match t with
    | ⟨0, _⟩ => P.A₁₁ k₁ r j
    | ⟨1, _⟩ => match τ with | ⟨0, _⟩ => P.A₂₁ k₁ (hist 0) r j | ⟨1, _⟩ => P.A₂₂ k₁ (hist 0) r j
  constrRhs t hist r := match t with
    | ⟨0, _⟩ => P.residualRhs₁ x₀Star k₁ r | ⟨1, _⟩ => P.residualRhs₂ x₀Star k₁ (hist 0) r

/-- Linear feasibility of `Y` for `P.secondTwoStageProgram x₀Star k₁` matches
`P.IsSecondTwoStageFeasible x₀Star k₁`. -/
theorem secondTwoStageProgram_isLinearFeasible_iff (x₀Star : Fin n → ℝ) (k₁ : Fin p₁)
    (Y : MultiStagePolicy 2 (fun _ ↦ p₂) n) :
    (P.secondTwoStageProgram x₀Star k₁).IsLinearFeasible Y ↔
      P.IsSecondTwoStageFeasible x₀Star k₁ Y.init (fun k₂ ↦ Y.recourse 0 fun _ ↦ k₂) := by
  rw [twoStage_isLinearFeasible_iff, isSecondTwoStageFeasible_iff]
  simp only [secondTwoStageProgram, Pi.le_def, Pi.add_apply, Pi.zero_apply, Matrix.mulVec,
    dotProduct]
  have h1 : ∀ (hist : ScenarioPrefix (fun _ : Fin 1 ↦ p₂) 1 (by decide)),
      hist = fun _ ↦ hist 0 := fun _ ↦ by funext s; fin_cases s; rfl
  exact ⟨fun ⟨h0, h1', hx0, hx1⟩ ↦ ⟨h0, fun k₂ r ↦ h1' (fun _ ↦ k₂) r, hx0, fun _ j ↦ hx1 _ j⟩,
    fun ⟨hA1, hA2, hx1, hx2⟩ ↦ ⟨hA1, fun hist r ↦ by rw [h1 hist]; exact hA2 (hist 0) r, hx1,
      fun hist j ↦ by rw [h1 hist]; exact hx2 _ j⟩⟩

/-- Pathwise linear meta-objective of `P.toLinearMultiStageProgram` agrees with
`P.threeStageObj`. -/
theorem toLinearMultiStageProgram_linearMetaObj_eq (X : MultiStagePolicy 3 ![p₁, p₂] n)
    (i : Fin m) (π : ScenarioPath (p := ![p₁, p₂])) :
    P.toLinearMultiStageProgram.linearMetaObj X (i, π) =
      P.threeStageObj (π 0) (π 1) (threeStagePolicyEquiv p₁ p₂ n X).1
        (threeStagePolicyEquiv p₁ p₂ n X).2.1 (threeStagePolicyEquiv p₁ p₂ n X).2.2 i := by
  rw [LinearMultiStageProgram.linearMetaObj_apply]
  erw [Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [toLinearMultiStageProgram, threeStagePolicyEquiv_apply, truncatePath_apply]
  erw [metaDecision_of_val_eq_zero X π rfl, show metaDecision X π ⟨(1 : Fin 3).val, by decide⟩ =
      X.recourse 0 (fun s ↦ match s with | ⟨0, _⟩ => π 0) by
    change metaDecision X π ⟨(0 : Fin 2).val + 1, by decide⟩ = _; rw [metaDecision_mk_succ X π 0]
    congr 1; funext s; fin_cases s; rfl,
    show metaDecision X π ⟨(2 : Fin 3).val, by decide⟩ =
      X.recourse 1 (fun s ↦ match s with | ⟨0, _⟩ => π 0 | ⟨1, _⟩ => π 1) by
    change metaDecision X π ⟨(1 : Fin 2).val + 1, by decide⟩ = _; rw [metaDecision_mk_succ X π 1]
    congr 1; funext s; fin_cases s <;> rfl]
  simp only [← add_assoc]; rfl
/-- Pathwise linear meta-objective of `P.toLinearMultiStageProgram.twoStageTruncate` agrees with
`P.firstTwoStageObj`. -/
theorem twoStageTruncate_toLinearMultiStageProgram_linearMetaObj_eq (hT : 2 ≤ 3)
    (Y : MultiStagePolicy 2 (twoStageScenarios (T := 3) hT ![p₁, p₂]) n) (i : Fin m)
    (π₂ : ScenarioPath (twoStageScenarios (T := 3) hT ![p₁, p₂])) :
    (P.toLinearMultiStageProgram.twoStageTruncate hT).linearMetaObj Y (i, π₂) =
      P.firstTwoStageObj (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (π₂ 0))
        (twoStagePolicyEquiv p₁ p₂ n hT Y).1 (twoStagePolicyEquiv p₁ p₂ n hT Y).2 i := by
  let L₂ := P.toLinearMultiStageProgram.twoStageTruncate hT
  change L₂.linearMetaObj Y (i, π₂) = _
  rw [LinearMultiStageProgram.linearMetaObj_apply]
  erw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [twoStagePolicyEquiv_apply, firstTwoStageObj_apply]
  erw [show L₂.costCoeff 0 (truncatePath π₂ (0 : Fin 2).val (by decide)) 0 = P.c₀ from rfl,
    show L₂.costCoeff 1 (truncatePath π₂ (1 : Fin 2).val (by decide)) 0 =
      P.c₁₀ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (π₂ 0)) from rfl,
    show L₂.costCoeff 1 (truncatePath π₂ (1 : Fin 2).val (by decide)) 1 =
      P.c₁₁ (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (π₂ 0)) from rfl,
    metaDecision_of_val_eq_zero Y π₂ rfl,
    show metaDecision Y π₂ ⟨(1 : Fin 2).val, by decide⟩ = Y.recourse 0 (fun s ↦
        Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT s).symm
          (Fin.cast (twoStageScenarios_three_eq p₁ p₂ hT 0) (π₂ 0))) by
      change metaDecision Y π₂ ⟨(0 : Fin 1).val + 1, by decide⟩ = _
      rw [metaDecision_mk_succ Y π₂ 0]
      congr 1; funext s; fin_cases s; simp only [truncatePath_apply, Fin.zero_eta, Fin.cast_cast,
        Fin.cast_eq_self]]
  ring

/-- Pathwise linear meta-objective of `P.secondTwoStageProgram x₀Star k₁` agrees with
`P.secondTwoStageObj`. -/
theorem secondTwoStageProgram_linearMetaObj_eq (x₀Star : Fin n → ℝ) (k₁ : Fin p₁)
    (Y : MultiStagePolicy 2 (fun _ ↦ p₂) n) (i : Fin m)
    (π₂ : ScenarioPath (fun _ : Fin 1 ↦ p₂)) :
    (P.secondTwoStageProgram x₀Star k₁).linearMetaObj Y (i, π₂) =
      P.secondTwoStageObj k₁ (π₂ 0) Y.init (fun k₂ ↦ Y.recourse 0 fun _ ↦ k₂) i := by
  rw [LinearMultiStageProgram.linearMetaObj_apply]
  erw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [secondTwoStageObj_apply]
  have hc1 : (P.secondTwoStageProgram x₀Star k₁).costCoeff 0
      (truncatePath π₂ (0 : Fin 2).val (by decide)) 0 = P.c₁₁ k₁ := rfl
  have hc20 : (P.secondTwoStageProgram x₀Star k₁).costCoeff 1
      (truncatePath π₂ (1 : Fin 2).val (by decide)) 0 = 0 := rfl
  have hc21 : (P.secondTwoStageProgram x₀Star k₁).costCoeff 1
      (truncatePath π₂ (1 : Fin 2).val (by decide)) 1 = P.c₂₂ k₁ (π₂ 0) := rfl
  have hm0 : metaDecision Y π₂ ⟨(0 : Fin 2).val, by decide⟩ = Y.init :=
    metaDecision_of_val_eq_zero Y π₂ rfl
  have hm1 : metaDecision Y π₂ ⟨(1 : Fin 2).val, by decide⟩ = Y.recourse 0 (fun _ ↦ π₂ 0) := by
    change metaDecision Y π₂ ⟨(0 : Fin 1).val + 1, by decide⟩ = _
    rw [metaDecision_mk_succ Y π₂ 0]
    congr 1; funext s; fin_cases s; rfl
  erw [hc1, hc20, hc21, hm0, hm1]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]

end ThreeStageLinearProgram

end LinearBridge

/-! ### General `T`-stage rolling two-stage feasibility (`T ≥ 2`) -/

section RollingTwoStage
/-- Appends one scenario realization `kNext` at step `t` to a length-`t` prefix `hist`. -/
def snocPrefix {k : ℕ} {p : Fin k → ℕ} {t : ℕ} (ht1 : t + 1 ≤ k)
    (hist : ScenarioPrefix p t (Nat.le_of_succ_le ht1))
    (kNext : Fin (p ⟨t, ht1⟩)) : ScenarioPrefix p (t + 1) ht1 := fun s ↦
  if h : s.val < t then hist ⟨s.val, h⟩
  else Fin.cast (congrArg p (Fin.ext (by dsimp only; have := s.isLt; omega))) kNext
/-- Restricting `snocPrefix ht1 hist kNext` to any earlier index `s.castSucc` recovers `hist s`.
-/
theorem snocPrefix_castSucc {k : ℕ} {p : Fin k → ℕ} {t : ℕ} (ht1 : t + 1 ≤ k)
    (hist : ScenarioPrefix p t (Nat.le_of_succ_le ht1)) (kNext : Fin (p ⟨t, ht1⟩)) (s : Fin t) :
    snocPrefix ht1 hist kNext s.castSucc = hist s := by
  simp only [snocPrefix, Fin.val_castSucc, s.isLt, ↓reduceDIte, Fin.eta]
/-- The final entry `Fin.last t` of `snocPrefix ht1 hist kNext` equals `kNext`. -/
theorem snocPrefix_last {k : ℕ} {p : Fin k → ℕ} {t : ℕ} (ht1 : t + 1 ≤ k)
    (hist : ScenarioPrefix p t (Nat.le_of_succ_le ht1)) (kNext : Fin (p ⟨t, ht1⟩)) :
    snocPrefix ht1 hist kNext (Fin.last t) = kNext := by
  simp only [snocPrefix, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.cast_eq_self]
@[simp, grind =] theorem truncatePrefix_snocPrefix {k : ℕ} {p : Fin k → ℕ} {t : ℕ}
    (ht1 : t + 1 ≤ k) (hist : ScenarioPrefix p t (Nat.le_of_succ_le ht1))
    (kNext : Fin (p ⟨t, ht1⟩)) :
    truncatePrefix (snocPrefix ht1 hist kNext) t (Nat.le_succ t) = hist := by
  funext s; simp only [truncatePrefix_apply, snocPrefix, s.isLt, ↓reduceDIte, Fin.eta]
/-- Appending `hist ⟨t, _⟩` back onto `truncatePrefix hist t _` reconstructs `hist`. -/
theorem snocPrefix_truncatePrefix {k : ℕ} {p : Fin k → ℕ} {t : ℕ} (ht1 : t + 1 ≤ k)
    (hist : ScenarioPrefix p (t + 1) ht1) :
    snocPrefix ht1 (truncatePrefix hist t (Nat.le_succ t)) (hist ⟨t, Nat.lt_succ_self t⟩) =
      hist := by
  funext s; by_cases h : s.val < t
  · simp only [snocPrefix, h, ↓reduceDIte, truncatePrefix_apply, Fin.eta]
  · have hs : s = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (by dsimp only; have := s.isLt; omega)
    subst hs; exact snocPrefix_last ht1 _ _
@[simp, grind =] theorem prefixDecisionChain_snocPrefix_castSucc {T n : ℕ} {p : Fin (T - 1) → ℕ}
    (X : MultiStagePolicy T p n) {t : ℕ} (ht1 : t + 1 ≤ T - 1)
    (hist : ScenarioPrefix p t (Nat.le_of_succ_le ht1)) (kNext : Fin (p ⟨t, ht1⟩))
    (τ : Fin (t + 1)) :
    prefixDecisionChain X (snocPrefix ht1 hist kNext) τ.castSucc =
      prefixDecisionChain X hist τ := by
  rcases τ with ⟨_ | τv, hτ⟩
  · have h0 : (⟨0, hτ⟩ : Fin (t + 1)) = 0 := rfl
    rw [h0, Fin.castSucc_zero, prefixDecisionChain_zero, prefixDecisionChain_zero]
  · have htτ : τv + 1 ≤ t := by omega
    change prefixDecisionChain X (snocPrefix ht1 hist kNext) (⟨τv, by omega⟩ : Fin (t + 1)).succ =
      prefixDecisionChain X hist (⟨τv, by omega⟩ : Fin t).succ
    rw [prefixDecisionChain_succ, prefixDecisionChain_succ]; congr 1; funext s
    have hs : s.val < t := Nat.lt_of_lt_of_le s.isLt htτ
    simp only [truncatePrefix_apply, snocPrefix, hs, ↓reduceDIte]
@[simp, grind =] theorem prefixDecisionChain_snocPrefix_last {T n : ℕ} {p : Fin (T - 1) → ℕ}
    (X : MultiStagePolicy T p n) {t : ℕ} (ht1 : t + 1 ≤ T - 1)
    (hist : ScenarioPrefix p t (Nat.le_of_succ_le ht1)) (kNext : Fin (p ⟨t, ht1⟩)) :
    prefixDecisionChain X (snocPrefix ht1 hist kNext) (Fin.last (t + 1)) =
      X.recourse ⟨t, ht1⟩ (snocPrefix ht1 hist kNext) :=
  prefixDecisionChain_last_succ X ⟨t, ht1⟩ (snocPrefix ht1 hist kNext)
namespace LinearMultiStageProgram
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} {R : Fin T → ℕ}
/-- Stage-`t` linear constraint and non-negativity of `X`'s stage-`t` decision along prefix
`hist` at rolling step `t : Fin (T - 1)`. -/
def IsStageHeadFeasible (hT : 2 ≤ T) (L : LinearMultiStageProgram T p n m R)
    (X : MultiStagePolicy T p n) (t : Fin (T - 1))
    (hist : ScenarioPrefix p t.val (Nat.le_of_lt t.isLt)) : Prop :=
  (∀ r : Fin (R ⟨t.val, by omega⟩), (∑ τ : Fin (t.val + 1), ∑ j : Fin n,
    L.constrMat ⟨t.val, by omega⟩ hist τ r j * prefixDecisionChain X hist τ j) ≤
      L.constrRhs ⟨t.val, by omega⟩ hist r) ∧
  (∀ j : Fin n, 0 ≤ prefixDecisionChain X hist (Fin.last t.val) j)
/-- One-step lookahead recourse feasibility at rolling step `t : Fin (T - 1)` for a contingency
map `y : Fin (p t) → Fin n → ℝ` given `X`'s committed stage-`0`-through-`t` chain along `hist`. -/
def IsOneStepRecourseFeasible (hT : 2 ≤ T) (L : LinearMultiStageProgram T p n m R)
    (X : MultiStagePolicy T p n) (t : Fin (T - 1))
    (hist : ScenarioPrefix p t.val (Nat.le_of_lt t.isLt)) (y : Fin (p t) → Fin n → ℝ) : Prop :=
  ∀ k : Fin (p t), (∀ j : Fin n, 0 ≤ y k j) ∧ ∀ r : Fin (R ⟨t.val + 1, by omega⟩),
    (∑ τ : Fin (t.val + 1), ∑ j : Fin n, L.constrMat ⟨t.val + 1, by omega⟩
        (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) τ.castSucc r j *
        prefixDecisionChain X hist τ j) +
      (∑ j : Fin n, L.constrMat ⟨t.val + 1, by omega⟩
        (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) (Fin.last (t.val + 1)) r j * y k j) ≤
      L.constrRhs ⟨t.val + 1, by omega⟩ (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) r
/-- General `T`-stage rolling two-stage moving-horizon feasibility (`2 ≤ T`): at every rolling
step `t : Fin (T - 1)` and realized prefix `hist`, `X` satisfies stage-`t` constraints
(`IsStageHeadFeasible`), admits a feasible one-step lookahead `y` when `t.val + 1 < T - 1`, and
uses `X`'s actual stage-`(T - 1)` recourse when `t.val + 1 = T - 1`. -/
def IsRollingTwoStageFeasible (hT : 2 ≤ T) (L : LinearMultiStageProgram T p n m R)
    (X : MultiStagePolicy T p n) : Prop :=
  ∀ (t : Fin (T - 1)) (hist : ScenarioPrefix p t.val (Nat.le_of_lt t.isLt)),
    L.IsStageHeadFeasible hT X t hist ∧
      (t.val + 1 < T - 1 → ∃ y, L.IsOneStepRecourseFeasible hT X t hist y) ∧
      (t.val + 1 = T - 1 → L.IsOneStepRecourseFeasible hT X t hist
        (fun k ↦ X.recourse t (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k)))
theorem isRollingTwoStageFeasible_def (hT : 2 ≤ T) (L : LinearMultiStageProgram T p n m R)
    (X : MultiStagePolicy T p n) : L.IsRollingTwoStageFeasible hT X =
      (∀ (t : Fin (T - 1)) (hist : ScenarioPrefix p t.val (Nat.le_of_lt t.isLt)),
        L.IsStageHeadFeasible hT X t hist ∧
          (t.val + 1 < T - 1 → ∃ y, L.IsOneStepRecourseFeasible hT X t hist y) ∧
          (t.val + 1 = T - 1 → L.IsOneStepRecourseFeasible hT X t hist
            (fun k ↦ X.recourse t (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k)))) := rfl
@[simp, grind =] theorem isRollingTwoStageFeasible_iff (hT : 2 ≤ T)
    {L : LinearMultiStageProgram T p n m R} {X : MultiStagePolicy T p n} :
    L.IsRollingTwoStageFeasible hT X ↔
      ∀ (t : Fin (T - 1)) (hist : ScenarioPrefix p t.val (Nat.le_of_lt t.isLt)),
        L.IsStageHeadFeasible hT X t hist ∧
          (t.val + 1 < T - 1 → ∃ y, L.IsOneStepRecourseFeasible hT X t hist y) ∧
          (t.val + 1 = T - 1 → L.IsOneStepRecourseFeasible hT X t hist
            (fun k ↦ X.recourse t (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k))) := Iff.rfl
private lemma stageLast_sum_eq (L : LinearMultiStageProgram T p n m R) (X : MultiStagePolicy T p n)
    (t : Fin (T - 1)) (hist : ScenarioPrefix p t.val (Nat.le_of_lt t.isLt)) (k : Fin (p t))
    (r : Fin (R ⟨t.val + 1, by omega⟩)) :
    (∑ τ : Fin (t.val + 1 + 1), ∑ j : Fin n, L.constrMat ⟨t.val + 1, by omega⟩
        (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) τ r j *
        prefixDecisionChain X (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) τ j) =
      (∑ τ : Fin (t.val + 1), ∑ j : Fin n, L.constrMat ⟨t.val + 1, by omega⟩
          (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) τ.castSucc r j *
          prefixDecisionChain X hist τ j) +
      (∑ j : Fin n, L.constrMat ⟨t.val + 1, by omega⟩
          (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) (Fin.last (t.val + 1)) r j *
          X.recourse t (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) j) := by
  rw [Fin.sum_univ_castSucc]
  simp only [prefixDecisionChain_snocPrefix_castSucc, prefixDecisionChain_snocPrefix_last]
/-- General `T`-stage equivalence (`2 ≤ T`): policy `X` is feasible under the rolling two-stage
moving-horizon formulation if and only if `X` is feasible for the full `T`-stage linear program
`L`. -/
theorem isRollingTwoStageFeasible_iff_isLinearFeasible (hT : 2 ≤ T)
    (L : LinearMultiStageProgram T p n m R) (X : MultiStagePolicy T p n) :
    L.IsRollingTwoStageFeasible hT X ↔ L.IsLinearFeasible X := by
  rw [isRollingTwoStageFeasible_iff, isLinearFeasible_iff]
  constructor
  · intro hroll; refine ⟨fun t hist r ↦ ?_, fun j ↦ ?_, fun t hist j ↦ ?_⟩
    · by_cases ht : t.val < T - 1
      · exact (hroll ⟨t.val, ht⟩ hist).1.1 r
      · rcases t with ⟨tv, hlt⟩; have htv : tv = (T - 2) + 1 := by dsimp only at ht; omega
        subst htv; let tPrev : Fin (T - 1) := ⟨T - 2, by omega⟩
        have hstep := ((hroll tPrev (truncatePrefix hist tPrev.val (Nat.le_succ tPrev.val))).2.2
          (by simp only [tPrev]; omega) (hist ⟨tPrev.val, Nat.lt_succ_self tPrev.val⟩)).2 r
        rw [← stageLast_sum_eq] at hstep; rwa [snocPrefix_truncatePrefix] at hstep
    · have h0 := (hroll ⟨0, by omega⟩ (fun s ↦ s.elim0)).1.2 j
      simpa only [Fin.last_zero, prefixDecisionChain_zero] using h0
    · by_cases ht : t.val + 1 < T - 1
      · have hs := (hroll ⟨t.val + 1, ht⟩ hist).1.2 j
        change 0 ≤ prefixDecisionChain X hist (Fin.last (t.val + 1)) j at hs
        rwa [prefixDecisionChain_last_succ] at hs
      · have h0 := ((hroll t (truncatePrefix hist t.val (Nat.le_succ t.val))).2.2 (by omega)
          (hist ⟨t.val, Nat.lt_succ_self t.val⟩)).1 j
        dsimp only at h0; erw [snocPrefix_truncatePrefix] at h0; exact h0
  · rintro ⟨hc, hi, hr⟩ t hist
    have hstep : L.IsOneStepRecourseFeasible hT X t hist
        (fun k ↦ X.recourse t (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k)) := fun k ↦
      ⟨fun j ↦ hr t (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) j, fun r ↦ by
        rw [← stageLast_sum_eq]
        exact hc ⟨t.val + 1, by omega⟩ (snocPrefix (Nat.succ_le_of_lt t.isLt) hist k) r⟩
    refine ⟨⟨fun r ↦ hc ⟨t.val, by omega⟩ hist r, fun j ↦ ?_⟩, fun _ ↦ ⟨_, hstep⟩, fun _ ↦ hstep⟩
    rcases t with ⟨_ | tv, ht⟩
    · simpa only [Fin.last_zero, prefixDecisionChain_zero] using hi j
    · erw [prefixDecisionChain_last_succ X ⟨tv, by omega⟩ hist]; exact hr ⟨tv, by omega⟩ hist j
/-- Existential feasibility equivalence for arbitrary `T ≥ 2`: `L` admits a rolling two-stage
feasible policy if and only if `L` admits a `T`-stage feasible policy. -/
theorem exists_isRollingTwoStageFeasible_iff_exists_isLinearFeasible (hT : 2 ≤ T)
    (L : LinearMultiStageProgram T p n m R) :
    (∃ X, L.IsRollingTwoStageFeasible hT X) ↔ (∃ X, L.IsLinearFeasible X) := by
  simp only [L.isRollingTwoStageFeasible_iff_isLinearFeasible hT]
end LinearMultiStageProgram
/-- For `T = 3`, general rolling two-stage feasibility on `P.toLinearMultiStageProgram`
coincides with `P.IsMovingHorizonFeasible` on the unpacked components `(x₀, x₁, x₂)`. -/
theorem ThreeStageLinearProgram.toLinearMultiStageProgram_isRollingTwoStageFeasible_iff
    {p₁ p₂ n m R₀ R₁ R₂ : ℕ} (P : ThreeStageLinearProgram p₁ p₂ n m R₀ R₁ R₂)
    (X : MultiStagePolicy 3 ![p₁, p₂] n) :
    P.toLinearMultiStageProgram.IsRollingTwoStageFeasible (by decide : 2 ≤ 3) X ↔
      P.IsMovingHorizonFeasible (threeStagePolicyEquiv p₁ p₂ n X).1
        (threeStagePolicyEquiv p₁ p₂ n X).2.1 (threeStagePolicyEquiv p₁ p₂ n X).2.2 := by
  rw [LinearMultiStageProgram.isRollingTwoStageFeasible_iff_isLinearFeasible,
    P.toLinearMultiStageProgram_isLinearFeasible_iff,
    P.isMovingHorizonFeasible_iff_isThreeStageFeasible]
end RollingTwoStage

/-! ### Appendix 7.2: Illustrative counterexample -/

section IllustrativeExample

/-- First two-stage constraint region. -/
def IsExmpFirstTwoStageFeasible (x₀ x₁ : ℝ) : Prop := x₀ ≤ 1 ∧ x₀ - x₁ ≤ 1 ∧ 0 ≤ x₀ ∧ 0 ≤ x₁
theorem isExmpFirstTwoStageFeasible_def (x₀ x₁ : ℝ) :
    IsExmpFirstTwoStageFeasible x₀ x₁ = (x₀ ≤ 1 ∧ x₀ - x₁ ≤ 1 ∧ 0 ≤ x₀ ∧ 0 ≤ x₁) := rfl
@[simp, grind =] theorem isExmpFirstTwoStageFeasible_iff {x₀ x₁ : ℝ} :
    IsExmpFirstTwoStageFeasible x₀ x₁ ↔ x₀ ≤ 1 ∧ x₀ - x₁ ≤ 1 ∧ 0 ≤ x₀ ∧ 0 ≤ x₁ := Iff.rfl
/-- Second two-stage constraint region. -/
def IsExmpSecondTwoStageFeasible (x₀Star x₁ x₂ : ℝ) : Prop :=
  x₁ ≤ 1 - x₀Star ∧ x₁ + x₂ ≤ 1 / 2 - x₀Star ∧ 0 ≤ x₁ ∧ 0 ≤ x₂
theorem isExmpSecondTwoStageFeasible_def (x₀Star x₁ x₂ : ℝ) :
    IsExmpSecondTwoStageFeasible x₀Star x₁ x₂ =
      (x₁ ≤ 1 - x₀Star ∧ x₁ + x₂ ≤ 1 / 2 - x₀Star ∧ 0 ≤ x₁ ∧ 0 ≤ x₂) := rfl
@[simp, grind =] theorem isExmpSecondTwoStageFeasible_iff {x₀Star x₁ x₂ : ℝ} :
    IsExmpSecondTwoStageFeasible x₀Star x₁ x₂ ↔
      x₁ ≤ 1 - x₀Star ∧ x₁ + x₂ ≤ 1 / 2 - x₀Star ∧ 0 ≤ x₁ ∧ 0 ≤ x₂ := Iff.rfl
/-- Three-stage constraint region. -/
def IsExmpThreeStageFeasible (x₀ x₁ x₂ : ℝ) : Prop :=
  x₀ ≤ 1 ∧ x₀ - x₁ ≤ 1 ∧ x₀ + x₁ + x₂ ≤ 1 / 2 ∧ 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ 0 ≤ x₂
theorem isExmpThreeStageFeasible_def (x₀ x₁ x₂ : ℝ) : IsExmpThreeStageFeasible x₀ x₁ x₂ =
    (x₀ ≤ 1 ∧ x₀ - x₁ ≤ 1 ∧ x₀ + x₁ + x₂ ≤ 1 / 2 ∧ 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ 0 ≤ x₂) := rfl
@[simp, grind =] theorem isExmpThreeStageFeasible_iff {x₀ x₁ x₂ : ℝ} :
    IsExmpThreeStageFeasible x₀ x₁ x₂ ↔
      x₀ ≤ 1 ∧ x₀ - x₁ ≤ 1 ∧ x₀ + x₁ + x₂ ≤ 1 / 2 ∧ 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ 0 ≤ x₂ := Iff.rfl

/-- `(1, 0)` is feasible for the first two-stage constraint region. -/
theorem isExmpFirstTwoStageFeasible_one_zero : IsExmpFirstTwoStageFeasible 1 0 := by
  simp only [isExmpFirstTwoStageFeasible_iff]; norm_num
/-- Every feasible `(x₀, x₁)` of the first two-stage region achieves `x₀ - x₁ = 1` uniquely at
`(1, 0)`. -/
theorem exmpFirstTwoStage_sub_eq_one_iff {x₀ x₁ : ℝ} (h : IsExmpFirstTwoStageFeasible x₀ x₁) :
    x₀ - x₁ = 1 ↔ x₀ = 1 ∧ x₁ = 0 := by
  simp only [isExmpFirstTwoStageFeasible_iff] at h
  exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, by rintro ⟨rfl, rfl⟩; norm_num⟩
/-- `(1, 0)` is Pareto efficient on `\label{eq:1st2s}` under the witness objectives `(-x₀, x₁)`
and uniquely minimizes `-(x₀ - x₁)` (since the source states constraints `\label{eq:1st2s}` without
an explicit objective). -/
theorem isEfficient_exmpFirstTwoStage_one_zero :
    IsEfficient {q : ℝ × ℝ | IsExmpFirstTwoStageFeasible q.1 q.2} (fun q ↦ ![-q.1, q.2]) (1, 0) ∧
    IsEfficient {q : ℝ × ℝ | IsExmpFirstTwoStageFeasible q.1 q.2}
      (fun (q : ℝ × ℝ) (_ : Fin 1) ↦ -(q.1 - q.2)) (1, 0) := by
  have h10 : (1, 0) ∈ {q : ℝ × ℝ | IsExmpFirstTwoStageFeasible q.1 q.2} :=
    isExmpFirstTwoStageFeasible_one_zero
  refine ⟨isEfficient_of_forall_isMinOn h10 fun i q hq ↦ ?_,
    isEfficient_of_forall_isMinOn h10 fun _ q hq ↦ ?_⟩
  · change IsExmpFirstTwoStageFeasible q.1 q.2 at hq; fin_cases i
    · exact neg_le_neg hq.1
    · exact hq.2.2.2
  · change IsExmpFirstTwoStageFeasible q.1 q.2 at hq
    change -((1 : ℝ) - 0) ≤ -(q.1 - q.2); linarith [hq.2.1]
/-- Committing to `x₀Star = 1` from the first two-stage model renders the second two-stage
model infeasible. -/
theorem not_exists_exmpSecondTwoStageFeasible_one :
    ¬ ∃ x₁ x₂ : ℝ, IsExmpSecondTwoStageFeasible 1 x₁ x₂ := by
  rintro ⟨x₁, x₂, h1, h2, hx1, hx2⟩; linarith
/-- Simultaneous feasibility of the first and second two-stage models is equivalent to
three-stage feasibility. -/
theorem exmpSimultaneous_iff_exmpThreeStageFeasible (x₀ x₁ x₂ : ℝ) :
    ((∃ x₁Under, IsExmpFirstTwoStageFeasible x₀ x₁Under) ∧
      IsExmpSecondTwoStageFeasible x₀ x₁ x₂) ↔ IsExmpThreeStageFeasible x₀ x₁ x₂ := by
  simp only [isExmpFirstTwoStageFeasible_iff, isExmpSecondTwoStageFeasible_iff,
    isExmpThreeStageFeasible_iff]
  exact ⟨by rintro ⟨⟨_, h0, _, hx0, _⟩, _, hsum, hx1, hx2⟩; exact ⟨h0, by linarith, by linarith,
      hx0, hx1, hx2⟩,
    fun ⟨h0, h1, h2, hx0, hx1, hx2⟩ ↦ ⟨⟨x₁, h0, h1, hx0, hx1⟩, by linarith, by linarith, hx1, hx2⟩⟩
/-- Reduced characterization of the three-stage feasible region. -/
theorem isExmpThreeStageFeasible_iff_reduced (x₀ x₁ x₂ : ℝ) :
    IsExmpThreeStageFeasible x₀ x₁ x₂ ↔ 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ x₀ + x₁ + x₂ ≤ 1 / 2 := by
  simp only [isExmpThreeStageFeasible_iff]
  exact ⟨fun ⟨_, _, hsum, hx0, hx1, hx2⟩ ↦ ⟨hx0, hx1, hx2, hsum⟩,
    fun ⟨hx0, hx1, hx2, hsum⟩ ↦ ⟨by linarith, by linarith, hsum, hx0, hx1, hx2⟩⟩
/-- For every `n ≥ 6`, `(1 / n, 1 / n, 1 / n)` is three-stage feasible. -/
theorem isExmpThreeStageFeasible_inv_of_ge_six {n : ℝ} (hn : 6 ≤ n) :
    IsExmpThreeStageFeasible (1 / n) (1 / n) (1 / n) := by
  have hn_pos : 0 < n := by linarith
  have hinv_pos : 0 ≤ 1 / n := by positivity
  have hmul := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hn)
    (by norm_num : (0 : ℝ) ≤ 3)
  exact (isExmpThreeStageFeasible_iff_reduced _ _ _).mpr ⟨hinv_pos, hinv_pos, hinv_pos, by linarith⟩
/-- For every `n > 6`, `(1 / n, 1 / n, 1 / n)` is three-stage feasible. -/
theorem isExmpThreeStageFeasible_inv_of_gt_six {n : ℝ} (hn : 6 < n) :
    IsExmpThreeStageFeasible (1 / n) (1 / n) (1 / n) := isExmpThreeStageFeasible_inv_of_ge_six hn.le
/-- In particular (`n = 8`), `(1 / 8, 1 / 8, 1 / 8)` is three-stage feasible.
-/
theorem isExmpThreeStageFeasible_one_eighth :
    IsExmpThreeStageFeasible (1 / 8) (1 / 8) (1 / 8) :=
  isExmpThreeStageFeasible_inv_of_gt_six (by norm_num)
/-- Concrete `ThreeStageLinearProgram 1 1 1 1 1 1 1` realizing `\label{exmp1}` with witness
objective `-x₀ + x₁` so `(1, 0)` is the unique optimal solution of the first two-stage model. -/
noncomputable def exmp1Program : ThreeStageLinearProgram 1 1 1 1 1 1 1 where
  A₀ := Matrix.of (fun _ _ ↦ 1); b₀ := fun _ ↦ 1; A₁₀ := fun _ ↦ Matrix.of (fun _ _ ↦ 1)
  A₁₁ := fun _ ↦ Matrix.of (fun _ _ ↦ -1); b₁ := fun _ _ ↦ 1
  A₂₀ := fun _ _ ↦ Matrix.of (fun _ _ ↦ 1); A₂₁ := fun _ _ ↦ Matrix.of (fun _ _ ↦ 1)
  A₂₂ := fun _ _ ↦ Matrix.of (fun _ _ ↦ 1); b₂ := fun _ _ _ ↦ 1 / 2
  c₀ := Matrix.of (fun _ _ ↦ -1); c₁₀ := fun _ ↦ 0; c₁₁ := fun _ ↦ Matrix.of (fun _ _ ↦ 1)
  c₂₀ := fun _ _ ↦ 0; c₂₁ := fun _ _ ↦ 0; c₂₂ := fun _ _ ↦ 0
private lemma exmp1_mulVec_const (c x : ℝ) :
    (Matrix.of (fun _ _ : Fin 1 ↦ c) *ᵥ (fun _ : Fin 1 ↦ x)) 0 = c * x := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]

/-- First two-stage feasibility of `exmp1Program` matches `IsExmpFirstTwoStageFeasible`. -/
theorem exmp1Program_isFirstTwoStageFeasible_iff (x₀ x₁ : ℝ) :
    exmp1Program.IsFirstTwoStageFeasible (fun _ ↦ x₀) (fun _ _ ↦ x₁) ↔
      IsExmpFirstTwoStageFeasible x₀ x₁ := by
  simp only [ThreeStageLinearProgram.isFirstTwoStageFeasible_iff, isExmpFirstTwoStageFeasible_iff,
    Pi.le_def, Pi.add_apply, Pi.zero_apply, Fin.forall_fin_one, exmp1Program, exmp1_mulVec_const,
    one_mul, neg_one_mul]
  exact ⟨fun ⟨h0, _, hx0, hx1⟩ ↦ ⟨h0, by linarith, hx0, hx1⟩,
    fun ⟨h0, _, hx0, hx1⟩ ↦ ⟨h0, by linarith, hx0, hx1⟩⟩
/-- Second two-stage feasibility of `exmp1Program` matches `-x₁ ≤ 1 - x₀Star`,
`x₁ + x₂ ≤ 1 / 2 - x₀Star`, `0 ≤ x₁`, `0 ≤ x₂`. -/
theorem exmp1Program_isSecondTwoStageFeasible_iff (x₀Star x₁ x₂ : ℝ) :
    exmp1Program.IsSecondTwoStageFeasible (fun _ ↦ x₀Star) 0 (fun _ ↦ x₁) (fun _ _ ↦ x₂) ↔
      -x₁ ≤ 1 - x₀Star ∧ x₁ + x₂ ≤ 1 / 2 - x₀Star ∧ 0 ≤ x₁ ∧ 0 ≤ x₂ := by
  simp only [ThreeStageLinearProgram.isSecondTwoStageFeasible_iff, Pi.le_def, Pi.add_apply,
    Pi.zero_apply, ThreeStageLinearProgram.residualRhs₁_apply,
    ThreeStageLinearProgram.residualRhs₂_apply, Fin.sum_univ_one, Fin.forall_fin_one,
    exmp1Program, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, neg_one_mul]
/-- Any point feasible for `IsExmpSecondTwoStageFeasible` is feasible for `exmp1Program`'s second
two-stage subproblem. -/
theorem exmp1Program_isSecondTwoStageFeasible_of_exmp {x₀Star x₁ x₂ : ℝ}
    (h : IsExmpSecondTwoStageFeasible x₀Star x₁ x₂) :
    exmp1Program.IsSecondTwoStageFeasible (fun _ ↦ x₀Star) 0 (fun _ ↦ x₁) (fun _ _ ↦ x₂) :=
  (exmp1Program_isSecondTwoStageFeasible_iff x₀Star x₁ x₂).mpr
    ⟨by linarith [h.1, h.2.2.1], h.2.1, h.2.2.1, h.2.2.2⟩
/-- Committing to `x₀Star = 1` renders `exmp1Program`'s second two-stage subproblem infeasible. -/
theorem not_exists_exmp1Program_secondTwoStageFeasible_one :
    ¬ ∃ x₁ x₂, exmp1Program.IsSecondTwoStageFeasible (fun _ ↦ 1) 0 x₁ x₂ := by
  rintro ⟨x₁, x₂, h⟩
  have h' : -x₁ 0 ≤ 1 - 1 ∧ x₁ 0 + x₂ 0 0 ≤ 1 / 2 - 1 ∧ 0 ≤ x₁ 0 ∧ 0 ≤ x₂ 0 0 := by
    rw [← exmp1Program_isSecondTwoStageFeasible_iff]; convert h using 1
    · funext j; rw [Fin.eq_zero j]
    · funext k₂ j; rw [Fin.eq_zero k₂, Fin.eq_zero j]
  linarith
/-- Three-stage feasibility of `exmp1Program` matches `IsExmpThreeStageFeasible`. -/
theorem exmp1Program_isThreeStageFeasible_iff (x₀ x₁ x₂ : ℝ) :
    exmp1Program.IsThreeStageFeasible (fun _ ↦ x₀) (fun _ _ ↦ x₁) (fun _ _ _ ↦ x₂) ↔
      IsExmpThreeStageFeasible x₀ x₁ x₂ := by
  simp only [ThreeStageLinearProgram.isThreeStageFeasible_iff, isExmpThreeStageFeasible_iff,
    Pi.le_def, Pi.add_apply, Pi.zero_apply, Fin.forall_fin_one, exmp1Program, exmp1_mulVec_const,
    one_mul, neg_one_mul]
  exact ⟨fun ⟨h0, _, h2, hx0, hx1, hx2⟩ ↦ ⟨h0, by linarith, h2, hx0, hx1, hx2⟩,
    fun ⟨h0, _, h2, hx0, hx1, hx2⟩ ↦ ⟨h0, by linarith, h2, hx0, hx1, hx2⟩⟩
/-- Moving-horizon feasibility of `exmp1Program` matches `IsExmpThreeStageFeasible`. -/
theorem exmp1Program_isMovingHorizonFeasible_iff (x₀ x₁ x₂ : ℝ) :
    exmp1Program.IsMovingHorizonFeasible (fun _ ↦ x₀) (fun _ _ ↦ x₁) (fun _ _ _ ↦ x₂) ↔
      IsExmpThreeStageFeasible x₀ x₁ x₂ :=
  exmp1Program.isMovingHorizonFeasible_iff_isThreeStageFeasible.trans
    (exmp1Program_isThreeStageFeasible_iff x₀ x₁ x₂)
/-- Concrete non-extendability benchmark on `exmp1Program`: `(1, 0)` is feasible and Pareto
optimal for `exmp1Program.toLinearMultiStageProgram.twoStageTruncate`, yet admits no feasible
three-stage or moving-horizon extension, while `(1 / 8, 1 / 8, 1 / 8)` witnesses nonemptiness of
`exmp1Program.toLinearMultiStageProgram.linearFeasibleSet`. -/
theorem exmp1Program_twoStageOptimal_not_extendable :
    let L := exmp1Program.toLinearMultiStageProgram
    let X₂ := (twoStagePolicyEquiv 1 1 1 (by decide)).symm (fun _ ↦ 1, fun _ _ ↦ 0)
    let X₃ := (threeStagePolicyEquiv 1 1 1).symm
      (fun _ ↦ 1 / 8, fun _ _ ↦ 1 / 8, fun _ _ _ ↦ 1 / 8)
    L.IsLinearFeasible X₃ ∧ (L.twoStageTruncate (by decide : 2 ≤ 3)).IsLinearFeasible X₂ ∧
      (L.twoStageTruncate (by decide : 2 ≤ 3)).IsLinearParetoOptimal X₂ ∧
      (∀ X : MultiStagePolicy 3 ![1, 1] 1, X.init = X₂.init → ¬ L.IsLinearFeasible X) ∧
      (∀ x₁ x₂, ¬ exmp1Program.IsMovingHorizonFeasible X₂.init x₁ x₂) := by
  intro L X₂ X₃
  have hX₃ : L.IsLinearFeasible X₃ := by
    rw [← exmp1Program.isThreeStageFeasible_iff_toLinearMultiStageProgram]
    exact (exmp1Program_isThreeStageFeasible_iff _ _ _).mpr isExmpThreeStageFeasible_one_eighth
  have hX₂_feas : (L.twoStageTruncate (by decide : 2 ≤ 3)).IsLinearFeasible X₂ := by
    rw [← exmp1Program.isFirstTwoStageFeasible_iff_twoStageTruncate]
    exact (exmp1Program_isFirstTwoStageFeasible_iff 1 0).mpr isExmpFirstTwoStageFeasible_one_zero
  have hX₂_par : (L.twoStageTruncate (by decide : 2 ≤ 3)).IsLinearParetoOptimal X₂ := by
    refine isEfficient_of_forall_isMinOn hX₂_feas fun ⟨i, π₂⟩ Y hY ↦ ?_
    change (L.twoStageTruncate (by decide : 2 ≤ 3)).linearMetaObj X₂ (i, π₂) ≤
      (L.twoStageTruncate (by decide : 2 ≤ 3)).linearMetaObj Y (i, π₂)
    rw [exmp1Program.twoStageTruncate_toLinearMultiStageProgram_linearMetaObj_eq (by decide) X₂,
      exmp1Program.twoStageTruncate_toLinearMultiStageProgram_linearMetaObj_eq (by decide) Y,
      Fin.eq_zero i, Fin.eq_zero (Fin.cast (twoStageScenarios_three_eq 1 1 (by decide) 0) (π₂ 0))]
    simp only [ThreeStageLinearProgram.firstTwoStageObj_apply, exmp1Program, Fin.sum_univ_one,
      Matrix.of_apply, neg_one_mul, Matrix.zero_apply, zero_mul, add_zero, one_mul]
    have hY_ex : IsExmpFirstTwoStageFeasible ((twoStagePolicyEquiv 1 1 1 (by decide) Y).1 0)
        ((twoStagePolicyEquiv 1 1 1 (by decide) Y).2 0 0) := by
      have hY' := (exmp1Program.twoStageTruncate_toLinearMultiStageProgram_isLinearFeasible_iff
        (by decide : 2 ≤ 3) Y).mp hY
      rw [← exmp1Program_isFirstTwoStageFeasible_iff]
      convert hY' using 1
      · funext j; rw [Fin.eq_zero j]
      · funext k₁ j; rw [Fin.eq_zero k₁, Fin.eq_zero j]
    change -(1 : ℝ) + 0 ≤ _; linarith [hY_ex.1, hY_ex.2.2.2]
  have hno_mh : ∀ x₁ x₂, ¬ exmp1Program.IsMovingHorizonFeasible X₂.init x₁ x₂ := by
    intro x₁ x₂ hmh; rw [show X₂.init = fun _ ↦ 1 from rfl] at hmh
    exact not_exists_exmp1Program_secondTwoStageFeasible_one ⟨x₁ 0, x₂ 0, hmh.2 0⟩
  refine ⟨hX₃, hX₂_feas, hX₂_par, fun X hinit hX ↦ ?_, hno_mh⟩
  have hmh := exmp1Program.isMovingHorizonFeasible_iff_isThreeStageFeasible.mpr
    ((exmp1Program.toLinearMultiStageProgram_isLinearFeasible_iff X).mp hX)
  rw [show (threeStagePolicyEquiv 1 1 1 X).1 = X₂.init from hinit] at hmh
  exact hno_mh _ _ hmh
end IllustrativeExample
end Papers.arxiv_2312_11745
