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

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.EReal.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Static Auxiliary Signal Design Problem Formulation (`P_0`, `P_1`, and `P_2`)

This module formalizes the problem definitions and primal properties from Sections 2 and 3 of
Josh A. Taylor and Alejandro D. Domínguez-García, *Auxiliary Signal-Based Distance Protection in
Inverter-Dominated Power Systems* (`arXiv:2311.10880v1`):

1. **Static two-mode linear formulation**: `AuxSignalProblem` encoding the normal (`k = 0`) and
   faulty (`k = 1`) static linear equations `Θ_k *ᵥ θ + X_k *ᵥ x = H_k *ᵥ λ_k`, linear
   inequalities `A_k *ᵥ x ≤ b_k`, and Euclidean uncertainty norm bounds `‖λ_k‖ < 1`
   (`IsModeFeasible`, `IsJointlyModeFeasible`,
   `not_isModeFeasible_other_of_not_isJointlyModeFeasible`).
2. **Minimum-noise distinguishability program (`P_0`)**: `IsP0Feasible`, `p0OptVal` in `EReal`,
   `IsP0Optimal`, attainment whenever feasible (`exists_isP0Optimal_of_feasible`), binding of the
   quadratic norm constraint (`binding_of_isP0Optimal`), and the exact distinguishability
   equivalence `(1 : EReal) ≤ p0OptVal prob θ ↔ ¬ IsJointlyModeFeasible prob θ`
   (`one_le_p0OptVal_iff`).
3. **Minimum-cost auxiliary signal problem (`P_1`) and dual program (`P_2`)**: quadratic cost
   `p1Obj`, `IsP1Feasible`, `IsP1Optimal`, dual objective `p0DualObj`, repaired and printed dual
   feasibility predicates (`IsP0DualFeasible`, `IsP0DualFeasiblePrinted`, `IsP2Feasible`,
   `IsP2Optimal`, `IsP2FeasiblePrinted`, `IsP2OptimalPrinted`), and the hyperbolic/second-order
   cone representations (`isP0DualFeasible_hyperbolic_iff_rotatedSecondOrderCone`,
   `isP0DualFeasible_hyperbolic_iff_secondOrderCone`).

## Main declarations

- `Papers.arxiv_2311_10880.AuxSignalProblem`, `IsModeFeasible`, `IsJointlyModeFeasible`,
  `not_isModeFeasible_other_of_not_isJointlyModeFeasible`.
- `Papers.arxiv_2311_10880.IsP0Feasible`, `p0OptVal`, `IsP0Optimal`,
  `exists_isP0Optimal_of_feasible`, `binding_of_isP0Optimal`, `one_le_p0OptVal_iff`.
- `Papers.arxiv_2311_10880.p1Obj`, `IsP1Feasible`, `IsP1Optimal`.
- `Papers.arxiv_2311_10880.p0DualObj`, `IsP0DualFeasible`, `p0DualOptVal`,
  `IsP0StrongDuality`, `IsP2Feasible`, `IsP2Optimal`, `IsP0DualFeasiblePrinted`,
  `IsP2FeasiblePrinted`, `IsP2OptimalPrinted`.
- `Papers.arxiv_2311_10880.isP0DualFeasible_hyperbolic_iff_rotatedSecondOrderCone`,
  `isP0DualFeasible_hyperbolic_iff_secondOrderCone`.

## Source correspondence

Anchored to `AuxiliarySignalsECC.tex` (`arXiv:2311.10880v1`):

- , , , , :
  `AuxSignalProblem`, `IsModeFeasible`, `IsJointlyModeFeasible`,
  `not_isModeFeasible_other_of_not_isJointlyModeFeasible`.
- , , , ,
  : `IsP0Feasible`, `p0OptVal`, `IsP0Optimal`,
  `exists_isP0Optimal_of_feasible`, `binding_of_isP0Optimal`, `one_le_p0OptVal_iff`.
- , , , , ,
  : `p1Obj`, `IsP1Feasible`, `IsP1Optimal`, `p0DualObj`, `IsP0DualFeasible`,
  `p0DualOptVal`, `IsP2Feasible`, `IsP2Optimal`, `IsP0DualFeasiblePrinted`,
  `IsP2FeasiblePrinted`, `IsP2OptimalPrinted`,
  `isP0DualFeasible_hyperbolic_iff_rotatedSecondOrderCone`,
  `isP0DualFeasible_hyperbolic_iff_secondOrderCone`.

## Formalization Notes

See `README.md#formalization-notes` (Section 1): equation  in
omits `δ_k ≥ 0`. Both the repaired predicates (`IsP0DualFeasible`, `IsP2Feasible`,
`IsP2Optimal`) and the literal printed predicates (`IsP0DualFeasiblePrinted`,
`IsP2FeasiblePrinted`, `IsP2OptimalPrinted`) are defined here; the duality equivalence and
counterexample are proved in `Papers.arxiv_2311_10880.Duality`.
-/

@[expose] public section

namespace Papers.arxiv_2311_10880

open Matrix Set

/-! ### Two-mode linear static problem structure -/

/-- Static two-mode linear system with normal (`k = 0`) and faulty (`k = 1`) modes:
`Θ_k *ᵥ θ + X_k *ᵥ x = H_k *ᵥ λ_k` and `A_k *ᵥ x ≤ b_k`. -/
@[ext]
structure AuxSignalProblem (D N : Type*) (M P R : Fin 2 → Type*) where
  /-- Auxiliary signal matrix `Θ_k : Matrix (M k) D ℝ` for each mode `k`. -/
  Θ : ∀ k : Fin 2, Matrix (M k) D ℝ
  /-- System variable matrix `X_k : Matrix (M k) N ℝ` for each mode `k`. -/
  X : ∀ k : Fin 2, Matrix (M k) N ℝ
  /-- Uncertainty input matrix `H_k : Matrix (M k) (P k) ℝ` for each mode `k`. -/
  H : ∀ k : Fin 2, Matrix (M k) (P k) ℝ
  /-- Inequality constraint matrix `A_k : Matrix (R k) N ℝ` for each mode `k`. -/
  A : ∀ k : Fin 2, Matrix (R k) N ℝ
  /-- Inequality constraint right-hand side `b_k : R k → ℝ` for each mode `k`. -/
  b : ∀ k : Fin 2, R k → ℝ

private def fin2Pair {P : Fin 2 → Type*}
    (x₀ : EuclideanSpace ℝ (P 0)) (x₁ : EuclideanSpace ℝ (P 1)) :
    ∀ k : Fin 2, EuclideanSpace ℝ (P k)
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁

@[simp]
private lemma fin2Pair_zero {P : Fin 2 → Type*}
    (x₀ : EuclideanSpace ℝ (P 0)) (x₁ : EuclideanSpace ℝ (P 1)) :
    fin2Pair x₀ x₁ 0 = x₀ := rfl

@[simp]
private lemma fin2Pair_one {P : Fin 2 → Type*}
    (x₀ : EuclideanSpace ℝ (P 0)) (x₁ : EuclideanSpace ℝ (P 1)) :
    fin2Pair x₀ x₁ 1 = x₁ := rfl

/-! ### Section 2: Mode feasibility and distinguishability -/

section ModeFeasibility

variable {D N : Type*} {M P R : Fin 2 → Type*}
  [Fintype D] [Fintype N] [∀ k, Fintype (P k)]

/-- Mode-`k` consistency of auxiliary signal `θ` and known/measured vector `x` under bounded
Euclidean uncertainty `‖λ_k‖ < 1`. -/
def IsModeFeasible (prob : AuxSignalProblem D N M P R) (k : Fin 2)
    (θ : D → ℝ) (x : N → ℝ) : Prop :=
  ∃ lam : EuclideanSpace ℝ (P k),
    prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ lam.ofLp ∧
      prob.A k *ᵥ x ≤ prob.b k ∧ ‖lam‖ < 1

/-- Definitional unfolding of `IsModeFeasible`. -/
lemma isModeFeasible_def (prob : AuxSignalProblem D N M P R) (k : Fin 2)
    (θ : D → ℝ) (x : N → ℝ) :
    IsModeFeasible prob k θ x =
      (∃ lam : EuclideanSpace ℝ (P k),
        prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ lam.ofLp ∧
          prob.A k *ᵥ x ≤ prob.b k ∧ ‖lam‖ < 1) := rfl

/-- Characterization of `IsModeFeasible`. -/
@[simp, grind =]
lemma isModeFeasible_iff {prob : AuxSignalProblem D N M P R} {k : Fin 2}
    {θ : D → ℝ} {x : N → ℝ} :
    IsModeFeasible prob k θ x ↔
      ∃ lam : EuclideanSpace ℝ (P k),
        prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ lam.ofLp ∧
          prob.A k *ᵥ x ≤ prob.b k ∧ ‖lam‖ < 1 := Iff.rfl

/-- Indistinguishability predicate: there exists a single measured/system vector `x` that is
simultaneously consistent with both mode `0` and mode `1` under `‖λ_k‖ < 1`. -/
def IsJointlyModeFeasible (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) : Prop :=
  ∃ x : N → ℝ, IsModeFeasible prob 0 θ x ∧ IsModeFeasible prob 1 θ x

/-- Definitional unfolding of `IsJointlyModeFeasible`. -/
lemma isJointlyModeFeasible_def (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    IsJointlyModeFeasible prob θ =
      (∃ x : N → ℝ, IsModeFeasible prob 0 θ x ∧ IsModeFeasible prob 1 θ x) := rfl

/-- Characterization of `IsJointlyModeFeasible` as a pair of mode-`0` and mode-`1` uncertainty
vectors sharing the same `x`. -/
theorem isJointlyModeFeasible_iff {prob : AuxSignalProblem D N M P R} {θ : D → ℝ} :
    IsJointlyModeFeasible prob θ ↔
      ∃ (x : N → ℝ) (lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)),
        ∀ k : Fin 2,
          prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ (lam k).ofLp ∧
            prob.A k *ᵥ x ≤ prob.b k ∧ ‖lam k‖ < 1 := by
  refine ⟨fun ⟨x, ⟨lam₀, h0⟩, ⟨lam₁, h1⟩⟩ ↦ ⟨x, fin2Pair lam₀ lam₁, fun k ↦ ?_⟩,
    fun ⟨x, lam, h⟩ ↦ ⟨x, ⟨lam 0, h 0⟩, ⟨lam 1, h 1⟩⟩⟩
  fin_cases k
  · exact h0
  · exact h1

/-- When `θ` makes the two modes non-jointly-feasible (`¬ IsJointlyModeFeasible prob θ`), any
measurement `x` consistent with one mode is necessarily inconsistent with the other mode. -/
theorem not_isModeFeasible_other_of_not_isJointlyModeFeasible
    {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    (hdist : ¬ IsJointlyModeFeasible prob θ) {x : N → ℝ} {k : Fin 2}
    (hk : IsModeFeasible prob k θ x) : ¬ IsModeFeasible prob (1 - k) θ x := by
  intro hk'
  apply hdist
  fin_cases k
  · exact ⟨x, hk, hk'⟩
  · exact ⟨x, hk', hk⟩

end ModeFeasibility

/-! ### Section 3: Minimum-noise distinguishability problem `P_0` -/

section P0Program

variable {D N : Type*} {M P R : Fin 2 → Type*}
  [Fintype D] [Fintype N] [∀ k, Fintype (P k)]

/-- Feasibility predicate for `P_0(θ)`: `(x, ω, λ)` satisfies the linear system
constraints and squared Euclidean uncertainty bounds `‖λ_k‖ ^ 2 ≤ ω` for `k = 0, 1`. -/
def IsP0Feasible (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (x : N → ℝ) (ω : ℝ) (lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)) : Prop :=
  ∀ k : Fin 2,
    prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ (lam k).ofLp ∧
      prob.A k *ᵥ x ≤ prob.b k ∧ ‖lam k‖ ^ 2 ≤ ω

/-- Definitional unfolding of `IsP0Feasible`. -/
lemma isP0Feasible_def (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (x : N → ℝ) (ω : ℝ) (lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)) :
    IsP0Feasible prob θ x ω lam =
      (∀ k : Fin 2,
        prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ (lam k).ofLp ∧
          prob.A k *ᵥ x ≤ prob.b k ∧ ‖lam k‖ ^ 2 ≤ ω) := rfl

/-- Characterization of `IsP0Feasible`. -/
@[simp, grind =]
lemma isP0Feasible_iff {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {x : N → ℝ} {ω : ℝ} {lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)} :
    IsP0Feasible prob θ x ω lam ↔
      ∀ k : Fin 2,
        prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ (lam k).ofLp ∧
          prob.A k *ᵥ x ≤ prob.b k ∧ ‖lam k‖ ^ 2 ≤ ω := Iff.rfl

/-- Every feasible `(x, ω, λ)` for `P_0(θ)` has `0 ≤ ω`. -/
lemma IsP0Feasible.omega_nonneg {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {x : N → ℝ} {ω : ℝ} {lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)}
    (h : IsP0Feasible prob θ x ω lam) : 0 ≤ ω :=
  (sq_nonneg ‖lam 0‖).trans (h 0).2.2

/-- Optimal value `σ(θ)` of `P_0(θ)` in `EReal` (`⊤` when `P_0(θ)` is infeasible). -/
noncomputable def p0OptVal (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) : EReal :=
  sInf ((fun ω : ℝ ↦ (ω : EReal)) '' {ω | ∃ x lam, IsP0Feasible prob θ x ω lam})

/-- Definitional unfolding of `p0OptVal`. -/
lemma p0OptVal_def (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    p0OptVal prob θ =
      sInf ((fun ω : ℝ ↦ (ω : EReal)) '' {ω | ∃ x lam, IsP0Feasible prob θ x ω lam}) := rfl

/-- If `P_0(θ)` has no feasible points, `p0OptVal prob θ = ⊤`. -/
theorem p0OptVal_eq_top_of_empty {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    (h : ∀ x ω lam, ¬ IsP0Feasible prob θ x ω lam) : p0OptVal prob θ = ⊤ := by
  have hem : ((fun ω : ℝ ↦ (ω : EReal)) '' {ω | ∃ x lam, IsP0Feasible prob θ x ω lam}) = ∅ := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ω, ⟨x, lam, hfeas⟩, _⟩
    exact h x ω lam hfeas
  rw [p0OptVal_def, hem, sInf_empty]

/-- Universal lower bound characterization for `p0OptVal` in `EReal`. -/
theorem le_p0OptVal_iff {prob : AuxSignalProblem D N M P R} {θ : D → ℝ} {v : EReal} :
    v ≤ p0OptVal prob θ ↔
      ∀ x ω lam, IsP0Feasible prob θ x ω lam → v ≤ (ω : EReal) := by
  rw [p0OptVal_def, le_sInf_iff]
  refine ⟨fun h x ω lam hfeas ↦ h (ω : EReal) ⟨ω, ⟨x, lam, hfeas⟩, rfl⟩, ?_⟩
  rintro h _ ⟨ω, ⟨x, lam, hfeas⟩, rfl⟩
  exact h x ω lam hfeas

/-- Every `P_0(θ)`-feasible objective `ω` upper-bounds `p0OptVal prob θ`. -/
theorem p0OptVal_le_of_feasible {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {x : N → ℝ} {ω : ℝ} {lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)}
    (h : IsP0Feasible prob θ x ω lam) : p0OptVal prob θ ≤ (ω : EReal) :=
  sInf_le ⟨ω, ⟨x, lam, h⟩, rfl⟩

/-- The optimal value `σ(θ)` of `P_0(θ)` is always nonnegative (`0 ≤ p0OptVal prob θ`). -/
theorem zero_le_p0OptVal (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    (0 : EReal) ≤ p0OptVal prob θ :=
  le_p0OptVal_iff.mpr fun _ _ _ h ↦ EReal.coe_le_coe_iff.mpr h.omega_nonneg

/-- Optimality predicate for `(x, ω, λ)` in `P_0(θ)`. -/
def IsP0Optimal (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (x : N → ℝ) (ω : ℝ) (lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)) : Prop :=
  IsP0Feasible prob θ x ω lam ∧
    ∀ x' ω' lam', IsP0Feasible prob θ x' ω' lam' → ω ≤ ω'

/-- Definitional unfolding of `IsP0Optimal`. -/
lemma isP0Optimal_def (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (x : N → ℝ) (ω : ℝ) (lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)) :
    IsP0Optimal prob θ x ω lam =
      (IsP0Feasible prob θ x ω lam ∧
        ∀ x' ω' lam', IsP0Feasible prob θ x' ω' lam' → ω ≤ ω') := rfl

/-- Characterization of `IsP0Optimal`. -/
@[simp, grind =]
lemma isP0Optimal_iff {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {x : N → ℝ} {ω : ℝ} {lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)} :
    IsP0Optimal prob θ x ω lam ↔
      IsP0Feasible prob θ x ω lam ∧
        ∀ x' ω' lam', IsP0Feasible prob θ x' ω' lam' → ω ≤ ω' := Iff.rfl

/-- Characterization of `IsP0Optimal` in terms of `p0OptVal prob θ = (ω : EReal)`. -/
theorem isP0Optimal_iff_p0OptVal_eq {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {x : N → ℝ} {ω : ℝ} {lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)} :
    IsP0Optimal prob θ x ω lam ↔
      IsP0Feasible prob θ x ω lam ∧ p0OptVal prob θ = (ω : EReal) := by
  rw [isP0Optimal_iff]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, le_antisymm (p0OptVal_le_of_feasible hfeas)
    (le_p0OptVal_iff.mpr fun x' ω' lam' h' ↦ EReal.coe_le_coe_iff.mpr (hmin x' ω' lam' h'))⟩,
    fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun x' ω' lam' h' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ p0OptVal_le_of_feasible h')⟩⟩

/-- Binding property of `P_0` (, line 123): at every optimal solution
`(x, ω, λ)` of `P_0(θ)`, the squared norm constraint `‖λ_k‖ ^ 2 ≤ ω` binds for `k = 0` or
`k = 1`, i.e., `ω = max (‖λ_0‖ ^ 2) (‖λ_1‖ ^ 2)`. -/
theorem binding_of_isP0Optimal {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {x : N → ℝ} {ω : ℝ} {lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)}
    (hopt : IsP0Optimal prob θ x ω lam) :
    (‖lam 0‖ ^ 2 = ω ∨ ‖lam 1‖ ^ 2 = ω) ∧ ω = max (‖lam 0‖ ^ 2) (‖lam 1‖ ^ 2) := by
  let ω' : ℝ := max (‖lam 0‖ ^ 2) (‖lam 1‖ ^ 2)
  have hfeas' : IsP0Feasible prob θ x ω' lam := fun k ↦ by
    refine ⟨(hopt.1 k).1, (hopt.1 k).2.1, ?_⟩
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hle : ω ≤ ω' := hopt.2 x ω' lam hfeas'
  have hge : ω' ≤ ω := max_le (hopt.1 0).2.2 (hopt.1 1).2.2
  have heq : ω = ω' := le_antisymm hle hge
  refine ⟨?_, heq⟩
  rcases le_total (‖lam 0‖ ^ 2) (‖lam 1‖ ^ 2) with h01 | h10
  · right; exact (max_eq_right h01).symm.trans heq.symm
  · left; exact (max_eq_left h10).symm.trans heq.symm

/-- Exact distinguishability equivalence (, lines 125 and 153): `1 ≤ σ(θ)` holds
if and only if `θ` renders `(1)` jointly infeasible (`¬ IsJointlyModeFeasible prob θ`). -/
theorem one_le_p0OptVal_iff {prob : AuxSignalProblem D N M P R} {θ : D → ℝ} :
    (1 : EReal) ≤ p0OptVal prob θ ↔ ¬ IsJointlyModeFeasible prob θ := by
  rw [le_p0OptVal_iff, isJointlyModeFeasible_iff]
  refine ⟨fun h ⟨x, lam, hmode⟩ ↦ ?_, fun hno x ω lam hfeas ↦ ?_⟩
  · let ω : ℝ := max (‖lam 0‖ ^ 2) (‖lam 1‖ ^ 2)
    have hfeas : IsP0Feasible prob θ x ω lam := fun k ↦ by
      refine ⟨(hmode k).1, (hmode k).2.1, ?_⟩
      fin_cases k
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h1 : (1 : ℝ) ≤ ω := by exact_mod_cast h x ω lam hfeas
    have hlt0 : ‖lam 0‖ ^ 2 < 1 := by
      simpa using pow_lt_pow_left₀ (hmode 0).2.2 (norm_nonneg _) two_ne_zero
    have hlt1 : ‖lam 1‖ ^ 2 < 1 := by
      simpa using pow_lt_pow_left₀ (hmode 1).2.2 (norm_nonneg _) two_ne_zero
    linarith [max_lt hlt0 hlt1]
  · have h1le : (1 : ℝ) ≤ ω := by
      by_contra hlt
      push Not at hlt
      apply hno
      refine ⟨x, lam, fun k ↦ ⟨(hfeas k).1, (hfeas k).2.1, ?_⟩⟩
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith [(hfeas k).2.2])
    exact_mod_cast h1le

private abbrev XRowIdx (M R : Fin 2 → Type*) : Type _ :=
  (((k : Fin 2) × M k) ⊕ ((k : Fin 2) × M k)) ⊕ ((k : Fin 2) × R k)

private def xSysMat (prob : AuxSignalProblem D N M P R) :
    Matrix (XRowIdx M R) N ℝ :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl (Sum.inl ⟨k, i⟩) => prob.X k i j
    | Sum.inl (Sum.inr ⟨k, i⟩) => -prob.X k i j
    | Sum.inr ⟨k, i⟩ => prob.A k i j

private def xSysRhs (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (lam : EuclideanSpace ℝ (P 0) × EuclideanSpace ℝ (P 1))
    (r : XRowIdx M R) : ℝ :=
  match r with
  | Sum.inl (Sum.inl ⟨k, i⟩) =>
      (prob.H k *ᵥ (fin2Pair lam.1 lam.2 k).ofLp - prob.Θ k *ᵥ θ) i
  | Sum.inl (Sum.inr ⟨k, i⟩) =>
      (prob.Θ k *ᵥ θ - prob.H k *ᵥ (fin2Pair lam.1 lam.2 k).ofLp) i
  | Sum.inr ⟨k, i⟩ => prob.b k i

private lemma exists_x_affine_iff_mulVec_le (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (lam : EuclideanSpace ℝ (P 0) × EuclideanSpace ℝ (P 1)) :
    (∃ x : N → ℝ, ∀ k : Fin 2,
        prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ (fin2Pair lam.1 lam.2 k).ofLp ∧
        prob.A k *ᵥ x ≤ prob.b k) ↔
      ∃ x : N → ℝ, xSysMat prob *ᵥ x ≤ xSysRhs prob θ lam := by
  refine exists_congr fun x ↦ ⟨fun hx r ↦ ?_, fun hle k ↦ ?_⟩
  · rcases r with (⟨k, i⟩ | ⟨k, i⟩) | ⟨k, i⟩
    · have hrow := congrFun (hx k).1 i
      change (prob.X k *ᵥ x) i ≤
        (prob.H k *ᵥ (fin2Pair lam.1 lam.2 k).ofLp - prob.Θ k *ᵥ θ) i
      simp only [Pi.add_apply, Pi.sub_apply] at hrow ⊢
      linarith
    · have hrow := congrFun (hx k).1 i
      have hmx : (xSysMat prob *ᵥ x) (Sum.inl (Sum.inr ⟨k, i⟩)) = -(prob.X k *ᵥ x) i := by
        simp [xSysMat, mulVec, dotProduct, Finset.sum_neg_distrib]
      rw [hmx]
      change _ ≤ (prob.Θ k *ᵥ θ - prob.H k *ᵥ (fin2Pair lam.1 lam.2 k).ofLp) i
      simp only [Pi.add_apply, Pi.sub_apply] at hrow ⊢
      linarith
    · exact (hx k).2 i
  · refine ⟨funext fun i ↦ ?_, fun i ↦ hle (Sum.inr ⟨k, i⟩)⟩
    have h1 := hle (Sum.inl (Sum.inl ⟨k, i⟩))
    have h2 := hle (Sum.inl (Sum.inr ⟨k, i⟩))
    change (prob.X k *ᵥ x) i ≤
      (prob.H k *ᵥ (fin2Pair lam.1 lam.2 k).ofLp - prob.Θ k *ᵥ θ) i at h1
    have hx2 : (xSysMat prob *ᵥ x) (Sum.inl (Sum.inr ⟨k, i⟩)) = -(prob.X k *ᵥ x) i := by
      simp [xSysMat, mulVec, dotProduct, Finset.sum_neg_distrib]
    rw [hx2] at h2
    change -(prob.X k *ᵥ x) i ≤
      (prob.Θ k *ᵥ θ - prob.H k *ᵥ (fin2Pair lam.1 lam.2 k).ofLp) i at h2
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
    linarith

/-- Whenever `P_0(θ)` is feasible, its infimum `p0OptVal prob θ` is attained by some optimal
solution `(x*, ω*, λ*)`. -/
theorem exists_isP0Optimal_of_feasible
    [∀ k, Finite (M k)] [∀ k, Finite (R k)]
    {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    (hfeas : ∃ x ω lam, IsP0Feasible prob θ x ω lam) :
    ∃ x ω lam, IsP0Optimal prob θ x ω lam := by
  classical
  have : ∀ k, Fintype (M k) := fun k ↦ Fintype.ofFinite (M k)
  have : ∀ k, Fintype (R k) := fun k ↦ Fintype.ofFinite (R k)
  obtain ⟨x₀, ω₀, lam₀, h₀⟩ := hfeas
  let E := EuclideanSpace ℝ (P 0) × EuclideanSpace ℝ (P 1)
  let Λ : Set E :=
    {lam : E | ∃ x : N → ℝ, ∀ k : Fin 2,
      prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ (fin2Pair lam.1 lam.2 k).ofLp ∧
      prob.A k *ᵥ x ≤ prob.b k}
  have hΛ_eq : Λ = ⋂ w : {w : XRowIdx M R → ℝ // 0 ≤ w ∧ (xSysMat prob)ᵀ *ᵥ w = 0},
      {lam : E | 0 ≤ w.1 ⬝ᵥ xSysRhs prob θ lam} := by
    ext lam
    rw [Set.mem_iInter]
    change (∃ x : N → ℝ, ∀ k : Fin 2, _) ↔ _
    rw [exists_x_affine_iff_mulVec_le, Matrix.exists_mulVec_le_iff_not_exists_dual]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hno ⟨w, hw, hDw⟩ ↦ not_lt.mp fun hlt ↦ hno ⟨w, hw, hDw, hlt⟩,
      fun hall ⟨w, hw, hDw, hwd⟩ ↦ not_lt_of_ge (hall ⟨w, hw, hDw⟩) hwd⟩
  have hcont_rhs (r : XRowIdx M R) : Continuous (fun lam : E ↦ xSysRhs prob θ lam r) := by
    rcases r with (⟨k, i⟩ | ⟨k, i⟩) | ⟨k, i⟩
    · fin_cases k
      · exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((continuous_apply j).comp
            ((EuclideanSpace.equiv (P 0) ℝ).continuous.comp continuous_fst))).sub continuous_const
      · exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((continuous_apply j).comp
            ((EuclideanSpace.equiv (P 1) ℝ).continuous.comp continuous_snd))).sub continuous_const
    · fin_cases k
      · exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((continuous_apply j).comp
            ((EuclideanSpace.equiv (P 0) ℝ).continuous.comp continuous_fst)))
      · exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((continuous_apply j).comp
            ((EuclideanSpace.equiv (P 1) ℝ).continuous.comp continuous_snd)))
    · exact continuous_const
  have hΛ_closed : IsClosed Λ := by
    rw [hΛ_eq]
    exact isClosed_iInter fun w ↦ isClosed_le continuous_const
      (continuous_finsetSum _ fun r _ ↦ continuous_const.mul (hcont_rhs r))
  let Rbound : ℝ := Real.sqrt (max (‖lam₀ 0‖ ^ 2) (‖lam₀ 1‖ ^ 2) + 1)
  let S : Set E := Λ ∩ (Metric.closedBall 0 Rbound ×ˢ Metric.closedBall 0 Rbound)
  have hS_compact : IsCompact S :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (P 0)) Rbound).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (P 1)) Rbound)).inter_left hΛ_closed
  have hlam₀_mem : (lam₀ 0, lam₀ 1) ∈ S := by
    refine ⟨⟨x₀, fun k ↦ ?_⟩, ?_, ?_⟩
    · fin_cases k
      · exact ⟨(h₀ 0).1, (h₀ 0).2.1⟩
      · exact ⟨(h₀ 1).1, (h₀ 1).2.1⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le ((le_max_left _ _).trans (by linarith))
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans (by linarith))
  let obj : E → ℝ := fun lam ↦ max (‖lam.1‖ ^ 2) (‖lam.2‖ ^ 2)
  have hobj_cont : Continuous obj :=
    ((continuous_norm.comp continuous_fst).pow 2).max
      ((continuous_norm.comp continuous_snd).pow 2)
  obtain ⟨lamStar, hlamStarS, hmin⟩ :=
    hS_compact.exists_isMinOn ⟨(lam₀ 0, lam₀ 1), hlam₀_mem⟩ hobj_cont.continuousOn
  obtain ⟨xStar, hxStar⟩ := hlamStarS.1
  let ωStar : ℝ := obj lamStar
  let lamFn : ∀ k : Fin 2, EuclideanSpace ℝ (P k) := fin2Pair lamStar.1 lamStar.2
  have hStar_feas : IsP0Feasible prob θ xStar ωStar lamFn := fun k ↦ by
    fin_cases k
    · exact ⟨(hxStar 0).1, (hxStar 0).2, le_max_left _ _⟩
    · exact ⟨(hxStar 1).1, (hxStar 1).2, le_max_right _ _⟩
  refine ⟨xStar, ωStar, lamFn, hStar_feas, fun x' ω' lam' h' ↦ ?_⟩
  let lamPair' : E := (lam' 0, lam' 1)
  have hle_ω' : obj lamPair' ≤ ω' := max_le (h' 0).2.2 (h' 1).2.2
  by_cases hmemS : lamPair' ∈ S
  · exact (hmin hmemS).trans hle_ω'
  · have hnotBall : ¬ (‖lam' 0‖ ≤ Rbound ∧ ‖lam' 1‖ ≤ Rbound) := fun ⟨h0b, h1b⟩ ↦ by
      apply hmemS
      refine ⟨⟨x', fun k ↦ ?_⟩, ?_, ?_⟩
      · fin_cases k
        · exact ⟨(h' 0).1, (h' 0).2.1⟩
        · exact ⟨(h' 1).1, (h' 1).2.1⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using h0b
      · simpa [Metric.mem_closedBall, dist_zero_right] using h1b
    have hgt : obj (lam₀ 0, lam₀ 1) + 1 < obj lamPair' := by
      have hRb : (0 : ℝ) ≤ Rbound := Real.sqrt_nonneg _
      have hRsq : Rbound ^ 2 = obj (lam₀ 0, lam₀ 1) + 1 :=
        Real.sq_sqrt (by positivity)
      by_cases h0b : ‖lam' 0‖ ≤ Rbound
      · have h1gt : Rbound < ‖lam' 1‖ := lt_of_not_ge fun h1b ↦ hnotBall ⟨h0b, h1b⟩
        exact (hRsq ▸ pow_lt_pow_left₀ h1gt hRb two_ne_zero).trans_le (le_max_right _ _)
      · have h0gt : Rbound < ‖lam' 0‖ := lt_of_not_ge h0b
        exact (hRsq ▸ pow_lt_pow_left₀ h0gt hRb two_ne_zero).trans_le (le_max_left _ _)
    have hStar_le : obj lamStar ≤ obj (lam₀ 0, lam₀ 1) := hmin hlam₀_mem
    have hlt_pair : obj lamStar < obj lamPair' := hStar_le.trans_lt (by linarith [hgt])
    exact (hlt_pair.trans_le hle_ω').le

end P0Program

/-! ### Section 3: Auxiliary signal problems `P_1` and `P_2`, and SOC representations -/

section P1Program

variable {D N : Type*} {M P R : Fin 2 → Type*}

/-- Quadratic auxiliary signal cost `θᵀ * Q * θ` of `P_1` and `P_2`. -/
def p1Obj [Fintype D] (Q : Matrix D D ℝ) (θ : D → ℝ) : ℝ :=
  θ ⬝ᵥ (Q *ᵥ θ)

/-- Definitional unfolding of `p1Obj`. -/
lemma p1Obj_def [Fintype D] (Q : Matrix D D ℝ) (θ : D → ℝ) :
    p1Obj Q θ = θ ⬝ᵥ (Q *ᵥ θ) := rfl

/-- At `θ = 0`, the objective `p1Obj Q 0` equals `0`. -/
@[simp, grind =]
lemma p1Obj_zero [Fintype D] (Q : Matrix D D ℝ) : p1Obj Q 0 = 0 := by
  simp [p1Obj_def]

/-- When `Q` is positive semidefinite, `0 ≤ p1Obj Q θ` for all `θ`. -/
theorem p1Obj_nonneg_of_posSemidef [Fintype D] {Q : Matrix D D ℝ} (hQ : Q.PosSemidef)
    (θ : D → ℝ) : 0 ≤ p1Obj Q θ := by
  simpa [p1Obj_def] using hQ.dotProduct_mulVec_nonneg θ

/-- Dual objective of `P_0(θ)` appearing on the right-hand side of :
`∑ k : Fin 2, (β_kᵀ * Θ_k * θ - ε_kᵀ * b_k - δ_k)`. -/
def p0DualObj [Fintype D] [∀ k, Fintype (M k)] [∀ k, Fintype (R k)]
    (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (β : ∀ k : Fin 2, M k → ℝ) (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin 2, (β k ⬝ᵥ (prob.Θ k *ᵥ θ) - ε k ⬝ᵥ prob.b k - δ k)

/-- Definitional unfolding of `p0DualObj`. -/
lemma p0DualObj_def [Fintype D] [∀ k, Fintype (M k)] [∀ k, Fintype (R k)]
    (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (β : ∀ k : Fin 2, M k → ℝ) (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) :
    p0DualObj prob θ β ε δ =
      ∑ k : Fin 2, (β k ⬝ᵥ (prob.Θ k *ᵥ θ) - ε k ⬝ᵥ prob.b k - δ k) := rfl

section FeasibleP1

variable [Fintype D] [Fintype N] [∀ k, Fintype (P k)]

/-- Feasibility for `P_1`: `(1 : EReal) ≤ p0OptVal prob θ`. -/
def IsP1Feasible (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) : Prop :=
  (1 : EReal) ≤ p0OptVal prob θ

/-- Definitional unfolding of `IsP1Feasible`. -/
lemma isP1Feasible_def (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    IsP1Feasible prob θ = ((1 : EReal) ≤ p0OptVal prob θ) := rfl

/-- Characterization of `IsP1Feasible`. -/
@[simp, grind =]
lemma isP1Feasible_iff {prob : AuxSignalProblem D N M P R} {θ : D → ℝ} :
    IsP1Feasible prob θ ↔ (1 : EReal) ≤ p0OptVal prob θ := Iff.rfl

/-- Characterization of `IsP1Feasible` via non-joint-feasibility of `(1)`. -/
theorem isP1Feasible_iff_not_isJointlyModeFeasible
    {prob : AuxSignalProblem D N M P R} {θ : D → ℝ} :
    IsP1Feasible prob θ ↔ ¬ IsJointlyModeFeasible prob θ :=
  one_le_p0OptVal_iff

/-- Optimality for `P_1`: `θ` minimizes `θᵀ * Q * θ` subject to
`1 ≤ σ(θ)`. -/
def IsP1Optimal (prob : AuxSignalProblem D N M P R) (Q : Matrix D D ℝ) (θ : D → ℝ) : Prop :=
  IsP1Feasible prob θ ∧ ∀ θ', IsP1Feasible prob θ' → p1Obj Q θ ≤ p1Obj Q θ'

/-- Definitional unfolding of `IsP1Optimal`. -/
lemma isP1Optimal_def (prob : AuxSignalProblem D N M P R) (Q : Matrix D D ℝ) (θ : D → ℝ) :
    IsP1Optimal prob Q θ =
      (IsP1Feasible prob θ ∧ ∀ θ', IsP1Feasible prob θ' → p1Obj Q θ ≤ p1Obj Q θ') := rfl

/-- Characterization of `IsP1Optimal`. -/
@[simp, grind =]
lemma isP1Optimal_iff {prob : AuxSignalProblem D N M P R} {Q : Matrix D D ℝ} {θ : D → ℝ} :
    IsP1Optimal prob Q θ ↔
      IsP1Feasible prob θ ∧ ∀ θ', IsP1Feasible prob θ' → p1Obj Q θ ≤ p1Obj Q θ' := Iff.rfl

end FeasibleP1

end P1Program

section HyperbolicSOC

variable {D N : Type*} {M P R : Fin 2 → Type*} [∀ k, Fintype (M k)] [∀ k, Fintype (P k)]

/-- Rotated second-order cone representation (`ProperCone.rotatedSecondOrderCone`) of the
hyperbolic constraint  together with `0 ≤ α_k` and `0 ≤ δ_k`. -/
theorem isP0DualFeasible_hyperbolic_iff_rotatedSecondOrderCone
    {prob : AuxSignalProblem D N M P R}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ} {δ : Fin 2 → ℝ} (k : Fin 2) :
    (0 ≤ α k ∧ 0 ≤ δ k ∧ ‖WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)‖ ^ 2 ≤ 4 * α k * δ k) ↔
      WithLp.toLp 2 (WithLp.toLp 2 (2 * α k, δ k),
        WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)) ∈
          ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (P k)) := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  exact ⟨fun ⟨hα, hδ, hn⟩ ↦ ⟨by linarith, hδ, by linarith⟩,
    fun ⟨h2α, hδ, hn⟩ ↦ ⟨by linarith, hδ, by linarith⟩⟩

/-- Lorentz second-order cone representation (`ProperCone.secondOrderCone`) of the hyperbolic
constraint  via `ProperCone.rotatedSecondOrderEquiv` (Section 4, line 160). -/
theorem isP0DualFeasible_hyperbolic_iff_secondOrderCone
    {prob : AuxSignalProblem D N M P R}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ} {δ : Fin 2 → ℝ} (k : Fin 2) :
    (0 ≤ α k ∧ 0 ≤ δ k ∧ ‖WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)‖ ^ 2 ≤ 4 * α k * δ k) ↔
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (P k))
        (WithLp.toLp 2 (WithLp.toLp 2 (2 * α k, δ k),
          WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k))) ∈
          ProperCone.secondOrderCone
            (WithLp 2 (ℝ × EuclideanSpace ℝ (P k))) :=
  (isP0DualFeasible_hyperbolic_iff_rotatedSecondOrderCone k).trans
    ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff.symm

end HyperbolicSOC

section DualDefs

variable {D N : Type*} {M P R : Fin 2 → Type*}
  [∀ k, Fintype (M k)] [∀ k, Fintype (P k)] [∀ k, Fintype (R k)]

/-- Repaired dual feasibility constraints – for `P_0(θ)` (including
`0 ≤ δ k`, which is required when `α k = 0` in the epigraph of the dual quadratic term). -/
def IsP0DualFeasible (prob : AuxSignalProblem D N M P R)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : Prop :=
  (∀ k : Fin 2, 0 ≤ α k) ∧
    (∀ k : Fin 2, 0 ≤ ε k) ∧
    (∀ k : Fin 2, 0 ≤ δ k) ∧
    α 0 + α 1 = 1 ∧
    (∑ k : Fin 2, ((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k)) = 0 ∧
    (∀ k : Fin 2, ‖WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)‖ ^ 2 ≤ 4 * α k * δ k)

/-- Definitional unfolding of `IsP0DualFeasible`. -/
lemma isP0DualFeasible_def (prob : AuxSignalProblem D N M P R)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) :
    IsP0DualFeasible prob α β ε δ =
      ((∀ k : Fin 2, 0 ≤ α k) ∧
        (∀ k : Fin 2, 0 ≤ ε k) ∧
        (∀ k : Fin 2, 0 ≤ δ k) ∧
        α 0 + α 1 = 1 ∧
        (∑ k : Fin 2, ((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k)) = 0 ∧
        (∀ k : Fin 2, ‖WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)‖ ^ 2 ≤ 4 * α k * δ k)) := rfl

/-- Characterization of `IsP0DualFeasible`. -/
@[simp, grind =]
lemma isP0DualFeasible_iff {prob : AuxSignalProblem D N M P R}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} :
    IsP0DualFeasible prob α β ε δ ↔
      (∀ k : Fin 2, 0 ≤ α k) ∧
        (∀ k : Fin 2, 0 ≤ ε k) ∧
        (∀ k : Fin 2, 0 ≤ δ k) ∧
        α 0 + α 1 = 1 ∧
        (∑ k : Fin 2, ((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k)) = 0 ∧
        (∀ k : Fin 2, ‖WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)‖ ^ 2 ≤ 4 * α k * δ k) := Iff.rfl

/-- Literal printed dual feasibility – (omitting `0 ≤ δ_k`). -/
def IsP0DualFeasiblePrinted (prob : AuxSignalProblem D N M P R)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : Prop :=
  (∀ k : Fin 2, 0 ≤ α k) ∧
    (∀ k : Fin 2, 0 ≤ ε k) ∧
    α 0 + α 1 = 1 ∧
    (∑ k : Fin 2, ((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k)) = 0 ∧
    (∀ k : Fin 2, ‖WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)‖ ^ 2 ≤ 4 * α k * δ k)

/-- Characterization of `IsP0DualFeasiblePrinted`. -/
@[simp, grind =]
lemma isP0DualFeasiblePrinted_iff {prob : AuxSignalProblem D N M P R}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} :
    IsP0DualFeasiblePrinted prob α β ε δ ↔
      (∀ k : Fin 2, 0 ≤ α k) ∧
        (∀ k : Fin 2, 0 ≤ ε k) ∧
        α 0 + α 1 = 1 ∧
        (∑ k : Fin 2, ((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k)) = 0 ∧
        (∀ k : Fin 2, ‖WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)‖ ^ 2 ≤ 4 * α k * δ k) := Iff.rfl

end DualDefs

section DualPrograms

variable {D N : Type*} {M P R : Fin 2 → Type*}
  [Fintype D] [∀ k, Fintype (M k)] [∀ k, Fintype (P k)] [∀ k, Fintype (R k)]

/-- Dual optimal value of `P_0(θ)` in `EReal` (`⊥` if dual infeasible). -/
noncomputable def p0DualOptVal (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) ''
    {r | ∃ α β ε δ, IsP0DualFeasible prob α β ε δ ∧ r = p0DualObj prob θ β ε δ})

/-- Definitional unfolding of `p0DualOptVal`. -/
lemma p0DualOptVal_def (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    p0DualOptVal prob θ =
      sSup ((fun r : ℝ ↦ (r : EReal)) ''
        {r | ∃ α β ε δ, IsP0DualFeasible prob α β ε δ ∧ r = p0DualObj prob θ β ε δ}) := rfl

/-- Strong duality predicate for `P_0(θ)`: `p0DualOptVal prob θ = p0OptVal prob θ`. -/
def IsP0StrongDuality [Fintype N] (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) : Prop :=
  p0DualOptVal prob θ = p0OptVal prob θ

/-- Definitional unfolding of `IsP0StrongDuality`. -/
lemma isP0StrongDuality_def [Fintype N] (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    IsP0StrongDuality prob θ = (p0DualOptVal prob θ = p0OptVal prob θ) := rfl

/-- Characterization of `IsP0StrongDuality`. -/
@[simp, grind =]
lemma isP0StrongDuality_iff [Fintype N] {prob : AuxSignalProblem D N M P R} {θ : D → ℝ} :
    IsP0StrongDuality prob θ ↔ p0DualOptVal prob θ = p0OptVal prob θ := Iff.rfl

/-- Repaired feasibility predicate for `P_2` ( with `0 ≤ δ_k`). -/
def IsP2Feasible (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : Prop :=
  1 ≤ p0DualObj prob θ β ε δ ∧ IsP0DualFeasible prob α β ε δ

/-- Definitional unfolding of `IsP2Feasible`. -/
lemma isP2Feasible_def (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) :
    IsP2Feasible prob θ α β ε δ =
      (1 ≤ p0DualObj prob θ β ε δ ∧ IsP0DualFeasible prob α β ε δ) := rfl

/-- Characterization of `IsP2Feasible`. -/
@[simp, grind =]
lemma isP2Feasible_iff {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} :
    IsP2Feasible prob θ α β ε δ ↔
      1 ≤ p0DualObj prob θ β ε δ ∧ IsP0DualFeasible prob α β ε δ := Iff.rfl

/-- Repaired global optimality predicate for `P_2`. -/
def IsP2Optimal (prob : AuxSignalProblem D N M P R) (Q : Matrix D D ℝ) (θ : D → ℝ)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : Prop :=
  IsP2Feasible prob θ α β ε δ ∧
    ∀ θ' α' β' ε' δ', IsP2Feasible prob θ' α' β' ε' δ' → p1Obj Q θ ≤ p1Obj Q θ'

/-- Definitional unfolding of `IsP2Optimal`. -/
lemma isP2Optimal_def (prob : AuxSignalProblem D N M P R) (Q : Matrix D D ℝ) (θ : D → ℝ)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) :
    IsP2Optimal prob Q θ α β ε δ =
      (IsP2Feasible prob θ α β ε δ ∧
        ∀ θ' α' β' ε' δ', IsP2Feasible prob θ' α' β' ε' δ' →
          p1Obj Q θ ≤ p1Obj Q θ') := rfl

/-- Characterization of `IsP2Optimal`. -/
@[simp, grind =]
lemma isP2Optimal_iff {prob : AuxSignalProblem D N M P R} {Q : Matrix D D ℝ} {θ : D → ℝ}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} :
    IsP2Optimal prob Q θ α β ε δ ↔
      IsP2Feasible prob θ α β ε δ ∧
        ∀ θ' α' β' ε' δ', IsP2Feasible prob θ' α' β' ε' δ' →
          p1Obj Q θ ≤ p1Obj Q θ' := Iff.rfl

/-- Literal printed `P_2` feasibility  (omitting `0 ≤ δ_k`). -/
def IsP2FeasiblePrinted (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : Prop :=
  1 ≤ p0DualObj prob θ β ε δ ∧ IsP0DualFeasiblePrinted prob α β ε δ

/-- Characterization of `IsP2FeasiblePrinted`. -/
@[simp, grind =]
lemma isP2FeasiblePrinted_iff {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} :
    IsP2FeasiblePrinted prob θ α β ε δ ↔
      1 ≤ p0DualObj prob θ β ε δ ∧ IsP0DualFeasiblePrinted prob α β ε δ := Iff.rfl

/-- Literal printed `P_2` optimality  (omitting `0 ≤ δ_k`). -/
def IsP2OptimalPrinted (prob : AuxSignalProblem D N M P R) (Q : Matrix D D ℝ) (θ : D → ℝ)
    (α : Fin 2 → ℝ) (β : ∀ k : Fin 2, M k → ℝ)
    (ε : ∀ k : Fin 2, R k → ℝ) (δ : Fin 2 → ℝ) : Prop :=
  IsP2FeasiblePrinted prob θ α β ε δ ∧
    ∀ θ' α' β' ε' δ', IsP2FeasiblePrinted prob θ' α' β' ε' δ' → p1Obj Q θ ≤ p1Obj Q θ'

/-- Characterization of `IsP2OptimalPrinted`. -/
@[simp, grind =]
lemma isP2OptimalPrinted_iff {prob : AuxSignalProblem D N M P R} {Q : Matrix D D ℝ} {θ : D → ℝ}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ} :
    IsP2OptimalPrinted prob Q θ α β ε δ ↔
      IsP2FeasiblePrinted prob θ α β ε δ ∧
        ∀ θ' α' β' ε' δ', IsP2FeasiblePrinted prob θ' α' β' ε' δ' →
          p1Obj Q θ ≤ p1Obj Q θ' := Iff.rfl

end DualPrograms

end Papers.arxiv_2311_10880
