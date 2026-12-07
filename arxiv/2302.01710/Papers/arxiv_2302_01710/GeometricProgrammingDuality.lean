module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Mondal, Akshay Kumar Ojha, Sabyasachi
   Pani, "Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty
   Distributions", arXiv:2302.01710, https://arxiv.org/abs/2302.01710. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GeometricProgramming.Basic

import PaperLib.Optimization.GeometricProgramming.LogTransform
import PaperLib.Optimization.NonlinearProgramming.MFCQ
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FinCases

/-!
# Posynomial Geometric Programming Duality and Parametric Benchmark Solution

This module formalizes under standard Lean axioms the deterministic posynomial geometric
programming duality theory and the closed-form parametric solution of the three-variable benchmark
geometric program studied in Tapas Mondal, Akshay Kumar Ojha, and Sabyasachi Pani,
*Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty Distributions*
(`arXiv:2302.01710v2`):

1. **Posynomial dual geometric program**: constraint weight sums `gpDualConstraintSum`, dual
   feasibility `IsGPDualFeasible` (nonnegativity, normality, and exponent orthogonality), the
   Duffin–Peterson–Zener dual objective `gpDualObj` together with its grouped-factor identity,
   dual optimality `IsGPDualOpt`, and Slater strict feasibility `IsGPSlater`.
2. **Weak duality, Slater strong duality, and primal-dual log-linear equations**: exact
   orthogonality cancellation `gpDualObj_eq_eval_prod`, weighted AM-GM weak duality
   `gpDualObj_le_primalObj`, sufficiency of the log-linear primal-dual system
   `isPrimalOpt_and_isGPDualOpt_of_primalDualRel`, and Slater strong duality with complementary
   slackness and log-linear relations `exists_gpDualOpt_and_primalDualRel_of_isPrimalOpt` proved
   via log-space convexification and the Mangasarian–Fromovitz constraint qualification.
3. **Degree-of-difficulty counterexamples**: explicit posynomial geometric programs refuting both
   unconditional dimension-counting claims (`exists_gp_inconsistent_dual_of_ge` for $N \ge n + 1$
   and `exists_gp_consistent_dual_of_lt` for $N < n + 1$).
4. **Parametric three-variable benchmark geometric program**: `benchmarkGP`, Slater feasibility
   `isGPSlater_benchmarkGP`, unique dual feasibility `isGPDualFeasible_benchmarkGP_iff`, explicit
   optimal value `benchmarkOptVal` and primal vector `benchmarkPrimalSol`, global primal and dual
   optimality, uniqueness of the primal minimizer `isPrimalOpt_benchmarkGP_iff`, and strict
   monotonicity with respect to the constraint coefficient `β₁₁`.

## Main declarations

* `Papers.arxiv_2302_01710.gpDualConstraintSum`, `IsGPDualFeasible`, `gpDualObj`,
  `gpDualConstraintFactor_eq_prod`, `gpDualObj_eq_grouped_prod`, `IsGPDualOpt`, `IsGPSlater`.
* `Papers.arxiv_2302_01710.gpDualObj_eq_eval_prod`, `gpDualObj_le_primalObj`,
  `isPrimalOpt_and_isGPDualOpt_of_primalDualRel`,
  `exists_gpDualOpt_and_primalDualRel_of_isPrimalOpt`.
* `Papers.arxiv_2302_01710.inconsistentLinearDualGP`, `inconsistentDistinctDualGP`,
  `exists_gp_inconsistent_dual_of_ge`, `consistentSubdimGP`, `exists_gp_consistent_dual_of_lt`.
* `Papers.arxiv_2302_01710.benchmarkGP`, `isGPSlater_benchmarkGP`,
  `isGPDualFeasible_benchmarkGP_iff`, `benchmarkOptVal`, `benchmarkPrimalSol`,
  `isPrimalOpt_benchmarkPrimalSol`, `isGPDualOpt_benchmarkDualSol`,
  `benchmarkGP_obj_eval_benchmarkPrimalSol`, `gpDualObj_benchmarkGP`,
  `isPrimalOpt_benchmarkGP_iff`, `benchmarkOptVal_lt_of_lt_right`.

## Source correspondence

* `\label{eq.5}`, `\label{eq.6}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v2`):
  `gpDualConstraintSum`, `IsGPDualFeasible`, `gpDualObj`, `gpDualConstraintFactor_eq_prod`,
  `gpDualObj_eq_grouped_prod`, `IsGPDualOpt`, `IsGPSlater`.
* `\label{eq.7}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v2`):
  `gpDualObj_le_primalObj`, `exists_gpDualOpt_and_primalDualRel_of_isPrimalOpt`,
  `isPrimalOpt_and_isGPDualOpt_of_primalDualRel`.
* Section 4 Remark, lines 1015–1021 (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v2`):
  `exists_gp_inconsistent_dual_of_ge` and `exists_gp_consistent_dual_of_lt`.
* `\label{eq.8}`–`\label{eq.12}`, `\label{table.2}`
  (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v2`):
  `benchmarkGP`, `isGPDualFeasible_benchmarkGP_iff`, `benchmarkOptVal`, `benchmarkPrimalSol`,
  `isPrimalOpt_benchmarkPrimalSol`, `isGPDualOpt_benchmarkDualSol`, `isPrimalOpt_benchmarkGP_iff`,
  `benchmarkOptVal_lt_of_lt_right`.

## Formalization Notes

In `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v2`, Section 4 Remark, lines 1015–1021),
comparing the total number of monomial terms $N$ against $n + 1$ (where $n$ is the number of primal
variables) is stated unconditionally to guarantee dual feasibility when $N \ge n + 1$ and dual
inconsistency when $N < n + 1$:
* For $n = 1$ and $N = 2 \ge n + 1$, the unconstrained posynomial programs $\min_{x_0 > 0} (x_0 +
  x_0)$ (`inconsistentLinearDualGP`, inconsistent even as a real linear system without
  nonnegativity) and $\min_{x_0 > 0} (x_0 + x_0^2)$ (`inconsistentDistinctDualGP`, with distinct
  monomial exponents) admit no dual feasible vector (`exists_gp_inconsistent_dual_of_ge`).
* For $n = 2$ and $N = 2 < n + 1$, the constrained posynomial program $\min_{x > 0} x_0 x_1$
  subject to $x_0^{-1} x_1^{-1} \le 1$ (`consistentSubdimGP`) has linearly dependent exponent rows
  and admits an exact analytical primal-dual optimum (`exists_gp_consistent_dual_of_lt`).
Dual attainment and zero duality gap hold under primal attainment and Slater strict feasibility
(`exists_gpDualOpt_and_primalDualRel_of_isPrimalOpt`).
-/

public section

open Set BigOperators

namespace Papers.arxiv_2302_01710

/-! ### 1. Posynomial Dual Geometric Program -/

section DualConstraintSum

variable {ιIneq : Type*} {κIneq : ιIneq → Type*} [∀ k, Fintype (κIneq k)]

/-- Sum $\lambda_k = \sum_{i} \delta_{k, i}$ of the dual weights associated with the $k$-th
posynomial inequality constraint. -/
def gpDualConstraintSum (δ : (k : ιIneq) → κIneq k → ℝ) (k : ιIneq) : ℝ :=
  ∑ i : κIneq k, δ k i

/-- Definitional unfolding of `gpDualConstraintSum`. -/
theorem gpDualConstraintSum_def (δ : (k : ιIneq) → κIneq k → ℝ) :
    gpDualConstraintSum δ = fun k ↦ ∑ i : κIneq k, δ k i := by rfl

@[simp, grind =]
theorem gpDualConstraintSum_apply (δ : (k : ιIneq) → κIneq k → ℝ) (k : ιIneq) :
    gpDualConstraintSum δ k = ∑ i : κIneq k, δ k i := by rfl

/-- Nonnegativity of `gpDualConstraintSum δ k` when every component weight `δ k i` is
nonnegative. -/
theorem gpDualConstraintSum_nonneg {δ : (k : ιIneq) → κIneq k → ℝ} {k : ιIneq}
    (hδ : ∀ i, 0 ≤ δ k i) : 0 ≤ gpDualConstraintSum δ k :=
  Finset.sum_nonneg fun i _ ↦ hδ i

/-- For nonnegative dual weights `δ k`, `gpDualConstraintSum δ k = 0` iff every `δ k i = 0`. -/
theorem gpDualConstraintSum_eq_zero_iff {δ : (k : ιIneq) → κIneq k → ℝ} {k : ιIneq}
    (hδ : ∀ i, 0 ≤ δ k i) :
    gpDualConstraintSum δ k = 0 ↔ ∀ i, δ k i = 0 := by
  rw [gpDualConstraintSum_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hδ i]
  simp

end DualConstraintSum

section DualProgram

variable {ι κ₀ ιIneq : Type*} {κIneq : ιIneq → Type*}
variable [Fintype κ₀] [Fintype ιIneq] [∀ k, Fintype (κIneq k)]

/-- Dual feasibility of `(δ₀, δ)` for an inequality-constrained posynomial geometric program `G`:
componentwise nonnegativity `(∀ i, 0 ≤ δ₀ i) ∧ (∀ k i, 0 ≤ δ k i)`, the normality condition
`∑ i, δ₀ i = 1`, and the exponent orthogonality conditions for each primal coordinate `j : ι`. -/
def IsGPDualFeasible (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ) : Prop :=
  ((∀ i, 0 ≤ δ₀ i) ∧ (∀ k i, 0 ≤ δ k i)) ∧
    (∑ i : κ₀, δ₀ i = 1) ∧
    (∀ j : ι,
      (∑ i : κ₀, δ₀ i * (G.obj.terms i).exp j) +
        (∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j) = 0)

/-- Definitional unfolding of `IsGPDualFeasible`. -/
theorem isGPDualFeasible_def (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ) :
    IsGPDualFeasible G δ₀ δ =
      (((∀ i, 0 ≤ δ₀ i) ∧ (∀ k i, 0 ≤ δ k i)) ∧
        (∑ i : κ₀, δ₀ i = 1) ∧
        (∀ j : ι,
          (∑ i : κ₀, δ₀ i * (G.obj.terms i).exp j) +
            (∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j) = 0)) := by
  rfl

@[simp, grind =]
theorem isGPDualFeasible_iff (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ) :
    IsGPDualFeasible G δ₀ δ ↔
      ((∀ i, 0 ≤ δ₀ i) ∧ (∀ k i, 0 ≤ δ k i)) ∧
        (∑ i : κ₀, δ₀ i = 1) ∧
        (∀ j : ι,
          (∑ i : κ₀, δ₀ i * (G.obj.terms i).exp j) +
            (∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j) = 0) :=
  Iff.rfl

theorem IsGPDualFeasible.nonneg_obj {G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq}
    {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ} (h : IsGPDualFeasible G δ₀ δ) (i : κ₀) :
    0 ≤ δ₀ i := h.1.1 i

theorem IsGPDualFeasible.nonneg_ineq {G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq}
    {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ} (h : IsGPDualFeasible G δ₀ δ) (k : ιIneq)
    (i : κIneq k) : 0 ≤ δ k i := h.1.2 k i

theorem IsGPDualFeasible.sum_eq_one {G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq}
    {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ} (h : IsGPDualFeasible G δ₀ δ) :
    ∑ i : κ₀, δ₀ i = 1 := h.2.1

theorem IsGPDualFeasible.orthogonality {G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq}
    {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ} (h : IsGPDualFeasible G δ₀ δ) (j : ι) :
    (∑ i : κ₀, δ₀ i * (G.obj.terms i).exp j) +
      (∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j) = 0 := h.2.2 j

/-- Duffin–Peterson–Zener dual objective value of an inequality-constrained posynomial geometric
program `G` at dual weights `(δ₀, δ)`, using Lean's convention `(x : ℝ) ^ (0 : ℝ) = 1` for zero
weights. -/
noncomputable def gpDualObj (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ) : ℝ :=
  (∏ i : κ₀, ((G.obj.terms i).coeff / δ₀ i) ^ (δ₀ i)) *
    ∏ k : ιIneq,
      ((∏ i : κIneq k, (((G.ineqCon k).terms i).coeff / δ k i) ^ (δ k i)) *
        (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k))

/-- Definitional unfolding of `gpDualObj`. -/
theorem gpDualObj_def (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq) :
    gpDualObj G = fun δ₀ δ ↦
      (∏ i : κ₀, ((G.obj.terms i).coeff / δ₀ i) ^ (δ₀ i)) *
        ∏ k : ιIneq,
          ((∏ i : κIneq k, (((G.ineqCon k).terms i).coeff / δ k i) ^ (δ k i)) *
            (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k)) := by rfl

/-- Evaluation formula for `gpDualObj G δ₀ δ`. -/
theorem gpDualObj_apply (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ) :
    gpDualObj G δ₀ δ =
      (∏ i : κ₀, ((G.obj.terms i).coeff / δ₀ i) ^ (δ₀ i)) *
        ∏ k : ιIneq,
          ((∏ i : κIneq k, (((G.ineqCon k).terms i).coeff / δ k i) ^ (δ k i)) *
            (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k)) := by rfl

/-- **Grouped-factor identity for a single constraint**: whenever `0 ≤ c i` and `0 ≤ w i` for all
`i : κ`, `(∏ i, (c i / w i) ^ (w i)) * (∑ i, w i) ^ (∑ i, w i) =
∏ i, (c i * (∑ j, w j) / w i) ^ (w i)`. -/
theorem prod_div_rpow_mul_sum_rpow_eq {κ : Type*} [Fintype κ]
    (c w : κ → ℝ) (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) :
    (∏ i : κ, (c i / w i) ^ (w i)) * (∑ i : κ, w i) ^ (∑ i : κ, w i) =
      ∏ i : κ, (c i * (∑ j : κ, w j) / w i) ^ (w i) := by
  set lam : ℝ := ∑ j : κ, w j
  have hlam : 0 ≤ lam := Finset.sum_nonneg fun j _ ↦ hw j
  rw [Real.rpow_sum_of_nonneg hlam fun i _ ↦ hw i, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hw i) with hwi | hwi
  · rw [← hwi, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero, mul_one]
  · rw [← Real.mul_rpow (div_nonneg (hc i) hwi.le) hlam, div_mul_eq_mul_div]

omit [Fintype κ₀] [Fintype ιIneq] in
/-- Grouped-term identity for the $k$-th inequality constraint factor of `gpDualObj` when
`∀ i, 0 ≤ δ k i`. -/
theorem gpDualConstraintFactor_eq_prod
    (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    {δ : (k : ιIneq) → κIneq k → ℝ} (k : ιIneq) (hδ : ∀ i, 0 ≤ δ k i) :
    (∏ i : κIneq k, (((G.ineqCon k).terms i).coeff / δ k i) ^ (δ k i)) *
        (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k) =
      ∏ i : κIneq k,
        (((G.ineqCon k).terms i).coeff * gpDualConstraintSum δ k / δ k i) ^ (δ k i) :=
  prod_div_rpow_mul_sum_rpow_eq (fun i ↦ ((G.ineqCon k).terms i).coeff) (δ k)
    (fun i ↦ ((G.ineqCon k).terms i).coeff_pos.le) hδ

/-- Grouped-term representation of `gpDualObj G δ₀ δ` under normality `∑ i, δ₀ i = 1` and
constraint weight nonnegativity `∀ k i, 0 ≤ δ k i`, unifying the objective factor (where
`λ₀ = ∑ i, δ₀ i = 1`) and the grouped constraint factors. -/
theorem gpDualObj_eq_grouped_prod (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ}
    (hnorm : ∑ i : κ₀, δ₀ i = 1) (hδ : ∀ k i, 0 ≤ δ k i) :
    gpDualObj G δ₀ δ =
      (∏ i : κ₀, ((G.obj.terms i).coeff * (∑ j : κ₀, δ₀ j) / δ₀ i) ^ (δ₀ i)) *
        ∏ k : ιIneq, ∏ i : κIneq k,
          (((G.ineqCon k).terms i).coeff * gpDualConstraintSum δ k / δ k i) ^ (δ k i) := by
  rw [gpDualObj_apply, hnorm]
  simp only [mul_one]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ gpDualConstraintFactor_eq_prod G k (hδ k)

/-- Strict positivity of `gpDualObj G δ₀ δ` at any dual-feasible `(δ₀, δ)`: every zero weight gives
`(_ : ℝ) ^ (0 : ℝ) = 1 > 0` and every positive weight has a strictly positive base. -/
theorem IsGPDualFeasible.gpDualObj_pos {G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq}
    {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ}
    (h : IsGPDualFeasible G δ₀ δ) : 0 < gpDualObj G δ₀ δ := by
  rw [gpDualObj_apply]
  refine mul_pos (Finset.prod_pos fun i _ ↦ ?_) (Finset.prod_pos fun k _ ↦ mul_pos
    (Finset.prod_pos fun i _ ↦ ?_) ?_)
  · rcases eq_or_lt_of_le (h.nonneg_obj i) with hi | hi
    · rw [← hi, Real.rpow_zero]; exact zero_lt_one
    · exact Real.rpow_pos_of_pos (div_pos (G.obj.terms i).coeff_pos hi) _
  · rcases eq_or_lt_of_le (h.nonneg_ineq k i) with hki | hki
    · rw [← hki, Real.rpow_zero]; exact zero_lt_one
    · exact Real.rpow_pos_of_pos (div_pos ((G.ineqCon k).terms i).coeff_pos hki) _
  · rcases eq_or_lt_of_le (gpDualConstraintSum_nonneg (h.nonneg_ineq k)) with hk | hk
    · rw [← hk, Real.rpow_zero]; exact zero_lt_one
    · exact Real.rpow_pos_of_pos hk _

/-- Global dual optimality of `(δ₀, δ)` for an inequality-constrained posynomial geometric program
`G`: dual feasibility together with maximization of `gpDualObj G` over all dual-feasible pairs. -/
def IsGPDualOpt (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ) : Prop :=
  IsGPDualFeasible G δ₀ δ ∧
    ∀ δ₀' δ', IsGPDualFeasible G δ₀' δ' → gpDualObj G δ₀' δ' ≤ gpDualObj G δ₀ δ

/-- Definitional unfolding of `IsGPDualOpt`. -/
theorem isGPDualOpt_def (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ) :
    IsGPDualOpt G δ₀ δ =
      (IsGPDualFeasible G δ₀ δ ∧
        ∀ δ₀' δ', IsGPDualFeasible G δ₀' δ' → gpDualObj G δ₀' δ' ≤ gpDualObj G δ₀ δ) := by rfl

@[simp, grind =]
theorem isGPDualOpt_iff (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ) :
    IsGPDualOpt G δ₀ δ ↔
      IsGPDualFeasible G δ₀ δ ∧
        ∀ δ₀' δ', IsGPDualFeasible G δ₀' δ' → gpDualObj G δ₀' δ' ≤ gpDualObj G δ₀ δ :=
  Iff.rfl

end DualProgram

section SlaterCondition

variable {ι κ₀ ιIneq : Type*} {κIneq : ιIneq → Type*} [Fintype ι] [∀ k, Fintype (κIneq k)]

/-- Slater's strict feasibility condition (superconsistency) for an inequality-constrained
posynomial geometric program `G`: existence of `x ∈ Optimization.positiveOrthant ι` where every
posynomial inequality constraint is strictly less than `1`. -/
def IsGPSlater (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq) : Prop :=
  ∃ x ∈ Optimization.positiveOrthant ι, ∀ k : ιIneq, (G.ineqCon k).eval x < 1

/-- Definitional unfolding of `IsGPSlater`. -/
theorem isGPSlater_def (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq) :
    IsGPSlater G =
      (∃ x ∈ Optimization.positiveOrthant ι, ∀ k : ιIneq, (G.ineqCon k).eval x < 1) := by rfl

@[simp, grind =]
theorem isGPSlater_iff (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq) :
    IsGPSlater G ↔
      ∃ x ∈ Optimization.positiveOrthant ι, ∀ k : ιIneq, (G.ineqCon k).eval x < 1 :=
  Iff.rfl

/-- Every Slater-feasible geometric program admits a primal-feasible point. -/
theorem IsGPSlater.exists_isFeasible {G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq}
    (h : IsGPSlater G) : ∃ x, G.IsFeasible x := by
  obtain ⟨x, hx, hlt⟩ := h
  exact ⟨x, hx, fun i ↦ i.elim, fun k ↦ (hlt k).le⟩

end SlaterCondition

/-! ### 2. Weak Duality, Slater Strong Duality, and Primal-Dual Log-Linear Relationship -/

section DualityTheorems

private lemma monomial_eval_div_rpow {ι : Type*} [Fintype ι] (m : Optimization.Monomial ι)
    {x : ι → ℝ} (hx : x ∈ Optimization.positiveOrthant ι) {w : ℝ} (hw : 0 ≤ w) :
    (m.eval x / w) ^ w = (m.coeff / w) ^ w * ∏ j : ι, (x j) ^ (w * m.exp j) := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp
  · rw [Optimization.Monomial.eval_def, mul_div_right_comm,
      Real.mul_rpow (div_nonneg m.coeff_pos.le hw_pos.le)
        (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j).le _),
      ← Real.finsetProd_rpow Finset.univ _
        (fun j _ ↦ Real.rpow_nonneg (hx j).le _) w]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_mul (hx j).le, mul_comm]

private lemma prod_monomial_eval_div_rpow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : Optimization.Posynomial ι κ) {x : ι → ℝ} (hx : x ∈ Optimization.positiveOrthant ι)
    {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∏ i : κ, ((p.terms i).eval x / w i) ^ (w i) =
      (∏ i : κ, ((p.terms i).coeff / w i) ^ (w i)) *
        ∏ j : ι, (x j) ^ (∑ i : κ, w i * (p.terms i).exp j) := by
  calc
    ∏ i : κ, ((p.terms i).eval x / w i) ^ (w i)
      = ∏ i : κ, (((p.terms i).coeff / w i) ^ (w i) *
          ∏ j : ι, (x j) ^ (w i * (p.terms i).exp j)) :=
        Finset.prod_congr rfl fun i _ ↦ monomial_eval_div_rpow (p.terms i) hx (hw i)
    _ = (∏ i : κ, ((p.terms i).coeff / w i) ^ (w i)) *
          ∏ j : ι, ∏ i : κ, (x j) ^ (w i * (p.terms i).exp j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_comm]
    _ = (∏ i : κ, ((p.terms i).coeff / w i) ^ (w i)) *
          ∏ j : ι, (x j) ^ (∑ i : κ, w i * (p.terms i).exp j) := by
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_sum_of_pos (hx j) _ Finset.univ).symm

/-- **Exact orthogonality cancellation identity**: for every primal point `x` in the positive
orthant and every dual-feasible pair `(δ₀, δ)`, replacing each monomial coefficient
`(terms i).coeff` in `gpDualObj G δ₀ δ` by the evaluated monomial `(terms i).eval x` leaves the
product unchanged because all powers of `x j` cancel via exponent orthogonality. -/
theorem gpDualObj_eq_eval_prod {ι κ₀ ιIneq : Type*} {κIneq : ιIneq → Type*}
    [Fintype ι] [Fintype κ₀] [Fintype ιIneq] [∀ k, Fintype (κIneq k)]
    (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    {x : ι → ℝ} (hx : x ∈ Optimization.positiveOrthant ι)
    {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ} (hδ : IsGPDualFeasible G δ₀ δ) :
    gpDualObj G δ₀ δ =
      (∏ i : κ₀, ((G.obj.terms i).eval x / δ₀ i) ^ (δ₀ i)) *
        ∏ k : ιIneq,
          ((∏ i : κIneq k, (((G.ineqCon k).terms i).eval x / δ k i) ^ (δ k i)) *
            (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k)) := by
  have hobj := prod_monomial_eval_div_rpow G.obj hx hδ.nonneg_obj
  have hineq :
      (∏ k : ιIneq,
          ((∏ i : κIneq k, (((G.ineqCon k).terms i).eval x / δ k i) ^ (δ k i)) *
            (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k))) =
        (∏ k : ιIneq,
          ((∏ i : κIneq k, (((G.ineqCon k).terms i).coeff / δ k i) ^ (δ k i)) *
            (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k))) *
          ∏ j : ι, (x j) ^ (∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j) := by
    calc
      (∏ k : ιIneq,
          ((∏ i : κIneq k, (((G.ineqCon k).terms i).eval x / δ k i) ^ (δ k i)) *
            (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k)))
        = ∏ k : ιIneq,
            (((∏ i : κIneq k, (((G.ineqCon k).terms i).coeff / δ k i) ^ (δ k i)) *
                (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k)) *
              ∏ j : ι, (x j) ^ (∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [prod_monomial_eval_div_rpow (G.ineqCon k) hx (hδ.nonneg_ineq k)]
          ring
      _ = (∏ k : ιIneq,
            ((∏ i : κIneq k, (((G.ineqCon k).terms i).coeff / δ k i) ^ (δ k i)) *
              (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k))) *
            ∏ j : ι,
              (x j) ^ (∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_comm]
          congr 1
          exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_sum_of_pos (hx j) _ Finset.univ).symm
  rw [hobj, hineq]
  have hcancel :
      (∏ j : ι, (x j) ^ (∑ i : κ₀, δ₀ i * (G.obj.terms i).exp j)) *
        (∏ j : ι, (x j) ^ (∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j)) =
        1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [← Real.rpow_add (hx j), hδ.orthogonality j, Real.rpow_zero]
  calc
    gpDualObj G δ₀ δ
      = gpDualObj G δ₀ δ *
          ((∏ j : ι, (x j) ^ (∑ i : κ₀, δ₀ i * (G.obj.terms i).exp j)) *
            (∏ j : ι,
              (x j) ^ (∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j))) := by
        rw [hcancel, mul_one]
    _ = _ := by rw [gpDualObj_apply]; ring

section NonemptyDuality

variable {ι κ₀ ιIneq : Type*} {κIneq : ιIneq → Type*}
variable [Fintype ι] [Fintype κ₀] [Fintype ιIneq] [∀ k, Fintype (κIneq k)]
variable [Nonempty κ₀] [∀ k, Nonempty (κIneq k)]

/-- **Weak Duality for Posynomial Geometric Programming**: for every primal-feasible `x` and every
dual-feasible `(δ₀, δ)`, the dual objective value does not exceed the primal objective value:
`gpDualObj G δ₀ δ ≤ G.obj.eval x`. -/
theorem gpDualObj_le_primalObj (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    {x : ι → ℝ} {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ}
    (hx : G.IsFeasible x) (hδ : IsGPDualFeasible G δ₀ δ) :
    gpDualObj G δ₀ δ ≤ G.obj.eval x := by
  rw [gpDualObj_eq_eval_prod G hx.1 hδ]
  have hobj_le : ∏ i : κ₀, ((G.obj.terms i).eval x / δ₀ i) ^ (δ₀ i) ≤ G.obj.eval x := by
    calc
      ∏ i : κ₀, ((G.obj.terms i).eval x / δ₀ i) ^ (δ₀ i)
        ≤ ∑ i : κ₀, δ₀ i * ((G.obj.terms i).eval x / δ₀ i) :=
          Real.geom_mean_le_arith_mean_weighted Finset.univ δ₀
            (fun i ↦ (G.obj.terms i).eval x / δ₀ i)
            (fun i _ ↦ hδ.nonneg_obj i) hδ.sum_eq_one
            (fun i _ ↦ div_nonneg ((G.obj.terms i).eval_pos hx.1).le (hδ.nonneg_obj i))
      _ ≤ ∑ i : κ₀, (G.obj.terms i).eval x := Finset.sum_le_sum fun i _ ↦ by
          rcases eq_or_lt_of_le (hδ.nonneg_obj i) with hi | hi
          · rw [← hi, zero_mul]; exact ((G.obj.terms i).eval_pos hx.1).le
          · rw [mul_div_cancel₀ _ hi.ne']
      _ = G.obj.eval x := (G.obj.eval_def x).symm
  have hineq_nn_factor (k : ιIneq) :
      0 ≤ (∏ i : κIneq k, (((G.ineqCon k).terms i).eval x / δ k i) ^ (δ k i)) *
        (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k) :=
    mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg
        (div_nonneg (((G.ineqCon k).terms i).eval_pos hx.1).le (hδ.nonneg_ineq k i)) _)
      (Real.rpow_nonneg (gpDualConstraintSum_nonneg (hδ.nonneg_ineq k)) _)
  have hineq_le :
      ∏ k : ιIneq,
          ((∏ i : κIneq k, (((G.ineqCon k).terms i).eval x / δ k i) ^ (δ k i)) *
            (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun k _ ↦ hineq_nn_factor k) fun k _ ↦ ?_
    set lam : ℝ := gpDualConstraintSum δ k
    have hlam_nn : 0 ≤ lam := gpDualConstraintSum_nonneg (hδ.nonneg_ineq k)
    rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
    · have hzero : ∀ i, δ k i = 0 :=
        (gpDualConstraintSum_eq_zero_iff (hδ.nonneg_ineq k)).mp hlam0.symm
      simp [lam, hzero]
    · rw [show (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k) = lam ^ lam from rfl]
      have hgroup := prod_div_rpow_mul_sum_rpow_eq
        (fun i ↦ ((G.ineqCon k).terms i).eval x) (δ k)
        (fun i ↦ (((G.ineqCon k).terms i).eval_pos hx.1).le) (hδ.nonneg_ineq k)
      change (∏ i : κIneq k, (((G.ineqCon k).terms i).eval x / δ k i) ^ (δ k i)) * lam ^ lam =
        ∏ i : κIneq k, (((G.ineqCon k).terms i).eval x * lam / δ k i) ^ (δ k i) at hgroup
      rw [hgroup]
      have hterm_nn (i : κIneq k) :
          0 ≤ ((G.ineqCon k).terms i).eval x * lam / δ k i :=
        div_nonneg (mul_nonneg (((G.ineqCon k).terms i).eval_pos hx.1).le hlam_pos.le)
          (hδ.nonneg_ineq k i)
      have hexp :
          (∏ i : κIneq k, (((G.ineqCon k).terms i).eval x * lam / δ k i) ^ (δ k i)) =
            (∏ i : κIneq k,
              (((G.ineqCon k).terms i).eval x * lam / δ k i) ^ (δ k i / lam)) ^ lam := by
        rw [← Real.finsetProd_rpow Finset.univ _
          (fun i _ ↦ Real.rpow_nonneg (hterm_nn i) _) lam]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (hterm_nn i), div_mul_cancel₀ _ hlam_pos.ne']
      rw [hexp]
      have hinner_le :
          ∏ i : κIneq k, (((G.ineqCon k).terms i).eval x * lam / δ k i) ^ (δ k i / lam) ≤
            (G.ineqCon k).eval x := by
        calc
          ∏ i : κIneq k, (((G.ineqCon k).terms i).eval x * lam / δ k i) ^ (δ k i / lam)
            ≤ ∑ i : κIneq k, (δ k i / lam) * (((G.ineqCon k).terms i).eval x * lam / δ k i) :=
              Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i ↦ δ k i / lam)
                (fun i ↦ ((G.ineqCon k).terms i).eval x * lam / δ k i)
                (fun i _ ↦ div_nonneg (hδ.nonneg_ineq k i) hlam_pos.le)
                (by rw [← Finset.sum_div]; exact div_self hlam_pos.ne') (fun i _ ↦ hterm_nn i)
          _ ≤ ∑ i : κIneq k, ((G.ineqCon k).terms i).eval x := Finset.sum_le_sum fun i _ ↦ by
              rcases eq_or_lt_of_le (hδ.nonneg_ineq k i) with hki | hki
              · rw [← hki, zero_div, zero_mul]; exact (((G.ineqCon k).terms i).eval_pos hx.1).le
              · field_simp [hlam_pos.ne', hki.ne']; exact le_rfl
          _ = (G.ineqCon k).eval x := ((G.ineqCon k).eval_def x).symm
      have h1 := Real.rpow_le_rpow
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hterm_nn i) _) hinner_le hlam_pos.le
      have h2 := Real.rpow_le_rpow ((G.ineqCon k).eval_pos hx.1).le (hx.2.2 k) hlam_pos.le
      rw [Real.one_rpow] at h2
      exact h1.trans h2
  calc
    (∏ i : κ₀, ((G.obj.terms i).eval x / δ₀ i) ^ (δ₀ i)) *
        ∏ k : ιIneq,
          ((∏ i : κIneq k, (((G.ineqCon k).terms i).eval x / δ k i) ^ (δ k i)) *
            (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k))
      ≤ G.obj.eval x * 1 :=
        mul_le_mul hobj_le hineq_le (Finset.prod_nonneg fun k _ ↦ hineq_nn_factor k)
          (G.obj.eval_pos hx.1).le
    _ = G.obj.eval x := mul_one _

/-- **Zero-duality-gap optimality certificate**: if `x` is primal feasible, `(δ₀, δ)` is dual
feasible, and `G.obj.eval x = gpDualObj G δ₀ δ`, then `x` is primal optimal and `(δ₀, δ)` is dual
optimal. -/
theorem isPrimalOpt_and_isGPDualOpt_of_eq
    (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    {x : ι → ℝ} {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ}
    (hx : G.IsFeasible x) (hδ : IsGPDualFeasible G δ₀ δ)
    (heq : G.obj.eval x = gpDualObj G δ₀ δ) :
    G.IsPrimalOpt x ∧ IsGPDualOpt G δ₀ δ :=
  ⟨⟨hx, fun _ hx' ↦ heq ▸ gpDualObj_le_primalObj G hx' hδ⟩,
   ⟨hδ, fun _ _ hδ' ↦ heq.symm ▸ gpDualObj_le_primalObj G hx hδ'⟩⟩

private lemma monomial_eval_eq_coeff_mul_exp (m : Optimization.Monomial ι)
    {x : ι → ℝ} (hx : x ∈ Optimization.positiveOrthant ι) :
    m.eval x = m.coeff * Real.exp (∑ j : ι, m.exp j * Real.log (x j)) := by
  conv_lhs => rw [← Optimization.coordExp_coordLog hx, Optimization.Monomial.eval_coordExp]
  rw [Real.exp_add, Real.exp_log m.coeff_pos, mul_comm]; rfl

/-- **Converse Sufficiency of the Primal-Dual Log-Linear System**: if `x` is primal feasible,
`(δ₀, δ)` is dual feasible with positive objective weights and positive constraint weights on
every constraint with `0 < gpDualConstraintSum δ k`, and the objective and constraint log-linear
primal-dual equations hold, then `G.obj.eval x = gpDualObj G δ₀ δ`, `x` is primal optimal, and
`(δ₀, δ)` is dual optimal. -/
theorem isPrimalOpt_and_isGPDualOpt_of_primalDualRel
    (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    {x : ι → ℝ} {δ₀ : κ₀ → ℝ} {δ : (k : ιIneq) → κIneq k → ℝ}
    (hx : G.IsFeasible x) (hδ : IsGPDualFeasible G δ₀ δ) (hδ₀_pos : ∀ i, 0 < δ₀ i)
    (hδ_pos : ∀ k, 0 < gpDualConstraintSum δ k → ∀ i, 0 < δ k i)
    (hrel₀ : ∀ i : κ₀, ∑ j : ι, (G.obj.terms i).exp j * Real.log (x j) =
      Real.log (δ₀ i * G.obj.eval x / (G.obj.terms i).coeff))
    (hrel : ∀ k : ιIneq, 0 < gpDualConstraintSum δ k → ∀ i : κIneq k,
      ∑ j : ι, ((G.ineqCon k).terms i).exp j * Real.log (x j) =
        Real.log (δ k i / (gpDualConstraintSum δ k * ((G.ineqCon k).terms i).coeff))) :
    G.obj.eval x = gpDualObj G δ₀ δ ∧ G.IsPrimalOpt x ∧ IsGPDualOpt G δ₀ δ := by
  have hf_pos : 0 < G.obj.eval x := G.obj.eval_pos hx.1
  have hterm₀ (i : κ₀) : (G.obj.terms i).eval x / δ₀ i = G.obj.eval x := by
    rw [monomial_eval_eq_coeff_mul_exp (G.obj.terms i) hx.1, hrel₀ i,
      Real.exp_log (div_pos (mul_pos (hδ₀_pos i) hf_pos) (G.obj.terms i).coeff_pos)]
    field_simp [(G.obj.terms i).coeff_pos.ne', (hδ₀_pos i).ne']
  have hterm_ineq (k : ιIneq) (hk : 0 < gpDualConstraintSum δ k) (i : κIneq k) :
      ((G.ineqCon k).terms i).eval x / δ k i = (gpDualConstraintSum δ k)⁻¹ := by
    have hki_pos : 0 < δ k i := hδ_pos k hk i
    rw [monomial_eval_eq_coeff_mul_exp ((G.ineqCon k).terms i) hx.1, hrel k hk i,
      Real.exp_log (div_pos hki_pos (mul_pos hk ((G.ineqCon k).terms i).coeff_pos))]
    field_simp [((G.ineqCon k).terms i).coeff_pos.ne', hk.ne', hki_pos.ne']
  have heq : G.obj.eval x = gpDualObj G δ₀ δ := by
    rw [gpDualObj_eq_eval_prod G hx.1 hδ]
    have hprod₀ : ∏ i : κ₀, ((G.obj.terms i).eval x / δ₀ i) ^ (δ₀ i) = G.obj.eval x := by
      simp only [hterm₀]
      rw [← Real.rpow_sum_of_pos hf_pos δ₀ Finset.univ, hδ.sum_eq_one, Real.rpow_one]
    have hprod_k : ∏ k : ιIneq,
        ((∏ i : κIneq k, (((G.ineqCon k).terms i).eval x / δ k i) ^ (δ k i)) *
          (gpDualConstraintSum δ k) ^ (gpDualConstraintSum δ k)) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rcases eq_or_lt_of_le (gpDualConstraintSum_nonneg (hδ.nonneg_ineq k)) with hk0 | hk_pos
      · simp [(gpDualConstraintSum_eq_zero_iff (hδ.nonneg_ineq k)).mp hk0.symm]
      · simp only [hterm_ineq k hk_pos]
        rw [← Real.rpow_sum_of_pos (inv_pos.mpr hk_pos) (δ k) Finset.univ,
          ← gpDualConstraintSum_apply, ← Real.mul_rpow (inv_nonneg.mpr hk_pos.le) hk_pos.le,
          inv_mul_cancel₀ hk_pos.ne', Real.one_rpow]
    rw [hprod₀, hprod_k, mul_one]
  exact ⟨heq, isPrimalOpt_and_isGPDualOpt_of_eq G hx hδ heq⟩

/-- **Slater Strong Duality and Primal-Dual Log-Linear Relationship**: if `G` satisfies Slater's
strict feasibility condition `IsGPSlater G` and `x` is a primal optimal solution of `G`, then
there exist dual optimal weights `(δ₀, δ)` attaining zero duality gap `gpDualObj G δ₀ δ =
G.obj.eval x`, satisfying strict positivity on `δ₀` and on every active constraint block,
complementary slackness, and both objective and constraint log-linear primal-dual equations. -/
theorem exists_gpDualOpt_and_primalDualRel_of_isPrimalOpt
    (G : Optimization.GeometricProgram ι κ₀ PEmpty ιIneq κIneq)
    {x : ι → ℝ} (hx : G.IsPrimalOpt x) (hslater : IsGPSlater G) :
    ∃ (δ₀ : κ₀ → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ),
      IsGPDualOpt G δ₀ δ ∧ gpDualObj G δ₀ δ = G.obj.eval x ∧
      ((∀ i, 0 < δ₀ i) ∧ (∀ k, 0 < gpDualConstraintSum δ k → ∀ i, 0 < δ k i)) ∧
      (∀ k, gpDualConstraintSum δ k * ((G.ineqCon k).eval x - 1) = 0) ∧
      (∀ i : κ₀, ∑ j : ι, (G.obj.terms i).exp j * Real.log (x j) =
        Real.log (δ₀ i * G.obj.eval x / (G.obj.terms i).coeff)) ∧
      (∀ k : ιIneq, 0 < gpDualConstraintSum δ k → ∀ i : κIneq k,
        ∑ j : ι, ((G.ineqCon k).terms i).exp j * Real.log (x j) =
          Real.log (δ k i / (gpDualConstraintSum δ k * ((G.ineqCon k).terms i).coeff))) := by
  classical
  have hx_feas : G.IsFeasible x := hx.1
  have hx_pos : x ∈ Optimization.positiveOrthant ι := hx_feas.1
  let yStar : ι → ℝ := Optimization.coordLog x
  have hyStar_exp : Optimization.coordExp yStar = x := Optimization.coordExp_coordLog hx_pos
  have hy_opt : G.IsLogOpt yStar := by rw [← G.isPrimalOpt_coordExp_iff, hyStar_exp]; exact hx
  let P : Optimization.NonlinearProgram (ι → ℝ) PEmpty.{1} ιIneq :=
    { obj := Optimization.logTransform G.obj.eval
      eqCon := PEmpty.elim
      ineqCon := fun k y ↦ -Optimization.logTransform (G.ineqCon k).eval y }
  have hP_feas_iff (y : ι → ℝ) : P.IsFeasible y ↔ G.IsLogFeasible y := by
    simp only [Optimization.NonlinearProgram.isFeasible_iff,
      Optimization.GeometricProgram.isLogFeasible_iff, P, Optimization.logTransform_apply,
      neg_nonneg]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨fun i ↦ i.elim, h⟩, fun ⟨_, h⟩ ↦ ⟨fun i ↦ i.elim, h⟩⟩
  have hP_feas : P.IsFeasible yStar := (hP_feas_iff yStar).mpr hy_opt.1
  have hP_min : IsLocalMinOn P.obj P.feasibleSet yStar :=
    (show IsMinOn P.obj P.feasibleSet yStar from fun y hy ↦
      hy_opt.2 y ((hP_feas_iff y).mp hy)).isLocalMinOn
  have hP_ineq_fderiv (k : ιIneq) (y : ι → ℝ) :
      fderiv ℝ (P.ineqCon k) y = -fderiv ℝ (Optimization.logTransform (G.ineqCon k).eval) y :=
    (((G.ineqCon k).hasFDerivAt_log_eval_coordExp y).neg).fderiv.trans
      (by rw [((G.ineqCon k).hasFDerivAt_log_eval_coordExp y).fderiv])
  have hP_mfcq : P.HasMFCQ yStar := by
    obtain ⟨xs, hxs_pos, hxs_lt⟩ := hslater
    let ys : ι → ℝ := Optimization.coordLog xs
    have hys_exp : Optimization.coordExp ys = xs := Optimization.coordExp_coordLog hxs_pos
    refine ⟨linearIndependent_empty_type, ys - yStar, fun i ↦ i.elim, fun k hk ↦ ?_⟩
    have hk0 : Optimization.logTransform (G.ineqCon k).eval yStar = 0 := by
      have hk' : -Optimization.logTransform (G.ineqCon k).eval yStar = 0 := hk; linarith
    have hlin := (G.ineqCon k).logLinearization_le_log_eval_coordExp yStar (ys - yStar)
    rw [Optimization.logLinearization_def, hk0, zero_add, add_sub_cancel, hys_exp] at hlin
    have hlog_neg := Real.log_neg ((G.ineqCon k).eval_pos hxs_pos) (hxs_lt k)
    rw [hP_ineq_fderiv k yStar, _root_.neg_apply]; linarith
  obtain ⟨μ, lam, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hP_feas hP_min
    (G.obj.hasFDerivAt_log_eval_coordExp yStar).differentiableAt (fun i ↦ i.elim)
    (fun k ↦ ((G.ineqCon k).hasFDerivAt_log_eval_coordExp yStar).neg.differentiableAt) hP_mfcq
  let δ₀ : κ₀ → ℝ := fun i ↦ (G.obj.terms i).eval x / G.obj.eval x
  let δ : (k : ιIneq) → κIneq k → ℝ := fun k i ↦ lam k * ((G.ineqCon k).terms i).eval x
  have hf_pos : 0 < G.obj.eval x := G.obj.eval_pos hx_pos
  have hδ₀_pos (i : κ₀) : 0 < δ₀ i := div_pos ((G.obj.terms i).eval_pos hx_pos) hf_pos
  have hactive_eval (k : ιIneq) (hlam_ne : lam k ≠ 0) : (G.ineqCon k).eval x = 1 := by
    have hcs := hkkt.compl_slackness k
    simp only [P, Optimization.logTransform_apply, hyStar_exp, mul_neg, neg_eq_zero,
      mul_eq_zero] at hcs
    have hexp := congrArg Real.exp (hcs.resolve_left hlam_ne)
    rwa [Real.exp_log ((G.ineqCon k).eval_pos hx_pos), Real.exp_zero] at hexp
  have hsum_δ_eq_lam (k : ιIneq) : gpDualConstraintSum δ k = lam k := by
    rw [gpDualConstraintSum_apply]
    simp only [δ, ← Finset.mul_sum, ← Optimization.Posynomial.eval_def]
    by_cases hk : lam k = 0
    · simp [hk]
    · rw [hactive_eval k hk, mul_one]
  have hcs_primal (k : ιIneq) : gpDualConstraintSum δ k * ((G.ineqCon k).eval x - 1) = 0 := by
    rw [hsum_δ_eq_lam k]
    by_cases hk : lam k = 0
    · simp [hk]
    · rw [hactive_eval k hk, sub_self, mul_zero]
  have hδ_pos (k : ιIneq) (hk : 0 < gpDualConstraintSum δ k) (i : κIneq k) : 0 < δ k i := by
    rw [hsum_δ_eq_lam k] at hk; exact mul_pos hk (((G.ineqCon k).terms i).eval_pos hx_pos)
  have hδ_feas : IsGPDualFeasible G δ₀ δ := by
    refine ⟨⟨fun i ↦ (hδ₀_pos i).le,
        fun k i ↦ mul_nonneg (hkkt.2.1 k) (((G.ineqCon k).terms i).eval_pos hx_pos).le⟩,
      ?_, fun j ↦ ?_⟩
    · simp only [δ₀, ← Finset.sum_div, ← Optimization.Posynomial.eval_def]
      exact div_self hf_pos.ne'
    · have hstat := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hkkt.stationarity
      simp only [_root_.sub_apply, _root_.zero_apply, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, Fintype.sum_empty, sub_zero] at hstat
      have hdot_single (a : ι → ℝ) : a ⬝ᵥ (Pi.single j (1 : ℝ)) = a j := by
        simp [dotProduct, Pi.single_apply]
      have hfderiv_obj :
          fderiv ℝ P.obj yStar (Pi.single j 1) = ∑ i : κ₀, δ₀ i * (G.obj.terms i).exp j := by
        change fderiv ℝ (Optimization.logTransform G.obj.eval) yStar (Pi.single j 1) = _
        rw [G.obj.fderiv_log_eval_coordExp, hyStar_exp]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hdot_single]
      have hfderiv_ineq (k : ιIneq) :
          lam k * fderiv ℝ (P.ineqCon k) yStar (Pi.single j 1) =
            -(∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j) := by
        rw [hP_ineq_fderiv k yStar, _root_.neg_apply,
          (G.ineqCon k).fderiv_log_eval_coordExp, hyStar_exp, mul_neg, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdot_single]
        by_cases hk : lam k = 0
        · simp [δ, hk]
        · rw [hactive_eval k hk, div_one, ← mul_assoc]
      have hsum_ineq : (∑ k : ιIneq, lam k * fderiv ℝ (P.ineqCon k) yStar (Pi.single j 1)) =
          -(∑ k : ιIneq, ∑ i : κIneq k, δ k i * ((G.ineqCon k).terms i).exp j) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hfderiv_ineq k
      rw [hfderiv_obj, hsum_ineq, sub_neg_eq_add] at hstat; exact hstat
  have hrel₀ (i : κ₀) : ∑ j : ι, (G.obj.terms i).exp j * Real.log (x j) =
      Real.log (δ₀ i * G.obj.eval x / (G.obj.terms i).coeff) := by
    rw [div_mul_cancel₀ _ hf_pos.ne', monomial_eval_eq_coeff_mul_exp (G.obj.terms i) hx_pos,
      mul_div_cancel_left₀ _ (G.obj.terms i).coeff_pos.ne', Real.log_exp]
  have hrel (k : ιIneq) (hk : 0 < gpDualConstraintSum δ k) (i : κIneq k) :
      ∑ j : ι, ((G.ineqCon k).terms i).exp j * Real.log (x j) =
        Real.log (δ k i / (gpDualConstraintSum δ k * ((G.ineqCon k).terms i).coeff)) := by
    rw [hsum_δ_eq_lam k] at hk ⊢
    rw [show δ k i / (lam k * ((G.ineqCon k).terms i).coeff) =
        ((G.ineqCon k).terms i).eval x / ((G.ineqCon k).terms i).coeff from
        mul_div_mul_left _ _ hk.ne',
      monomial_eval_eq_coeff_mul_exp ((G.ineqCon k).terms i) hx_pos,
      mul_div_cancel_left₀ _ ((G.ineqCon k).terms i).coeff_pos.ne', Real.log_exp]
  obtain ⟨heq_val, -, hdual_opt⟩ :=
    isPrimalOpt_and_isGPDualOpt_of_primalDualRel G hx_feas hδ_feas hδ₀_pos hδ_pos hrel₀ hrel
  exact ⟨δ₀, δ, hdual_opt, heq_val.symm, ⟨hδ₀_pos, hδ_pos⟩, hcs_primal, hrel₀, hrel⟩

end NonemptyDuality

end DualityTheorems

/-! ### 3. Degree-of-Difficulty Counterexamples to Unconditional Dimension Counting -/

section DegreeOfDifficultyCounterexamples

/-- Vacuous `Fintype` instance on fibers over `PEmpty` for unconstrained geometric programs with
`κIneq = PEmpty.elim`. -/
scoped instance instFintypePEmptyElim.{u, v} (k : PEmpty.{v}) :
    Fintype (@PEmpty.elim (Type u) k) :=
  k.elim

/-- Unconstrained one-variable, two-term posynomial geometric program $\min_{x_0 > 0} (x_0 + x_0)$
with $n = 1$ primal variable and $N = 2 = n + 1$ monomial terms, whose dual normality and
orthogonality equations $\delta_{0, 0} + \delta_{0, 1} = 1$ and $\delta_{0, 0} + \delta_{0, 1} = 0$
have no real solution even before imposing nonnegativity. -/
def inconsistentLinearDualGP :
    Optimization.GeometricProgram (Fin 1) (Fin 2) PEmpty PEmpty PEmpty.elim where
  obj := ⟨fun _ ↦ ⟨1, zero_lt_one, ![1]⟩⟩
  eqCon := PEmpty.elim
  ineqCon := fun k ↦ k.elim

/-- Even without nonnegativity, the linear normality and orthogonality system of
`inconsistentLinearDualGP` has no solution in `Fin 2 → ℝ`. -/
theorem not_exists_linear_dual_inconsistentLinearDualGP :
    ¬ ∃ δ₀ : Fin 2 → ℝ,
      (∑ i : Fin 2, δ₀ i = 1) ∧
      (∀ j : Fin 1, ∑ i : Fin 2, δ₀ i * (inconsistentLinearDualGP.obj.terms i).exp j = 0) := by
  rintro ⟨δ₀, hnorm, horth⟩
  have h0 := horth 0
  simp [inconsistentLinearDualGP, Fin.sum_univ_two] at hnorm h0
  linarith

/-- Unconstrained one-variable, two-term posynomial geometric program
$\min_{x_0 > 0} (x_0 + x_0^2)$ with distinct monomial exponents ($n = 1$, $N = 2 = n + 1$), which
satisfies Slater's condition vacuously yet has no dual-feasible point because its primal objective
is strictly decreasing as $x_0 \downarrow 0$ and never attains its infimum. -/
def inconsistentDistinctDualGP :
    Optimization.GeometricProgram (Fin 1) (Fin 2) PEmpty PEmpty PEmpty.elim where
  obj := ⟨![⟨1, zero_lt_one, ![1]⟩, ⟨1, zero_lt_one, ![2]⟩]⟩
  eqCon := PEmpty.elim
  ineqCon := fun k ↦ k.elim

/-- `inconsistentDistinctDualGP` satisfies `IsGPSlater` vacuously while admitting no dual-feasible
vector `(δ₀, δ)`. -/
theorem isGPSlater_and_not_isGPDualFeasible_inconsistentDistinctDualGP :
    IsGPSlater inconsistentDistinctDualGP ∧
      ¬ ∃ δ₀ δ, IsGPDualFeasible inconsistentDistinctDualGP δ₀ δ := by
  refine ⟨⟨![1], fun i ↦ by fin_cases i; norm_num, fun k ↦ k.elim⟩, ?_⟩
  rintro ⟨δ₀, δ, ⟨⟨hδ₀, _⟩, hnorm, horth⟩⟩
  have h0 := horth 0
  have hnn1 : 0 ≤ δ₀ 1 := hδ₀ 1
  simp [inconsistentDistinctDualGP, Fin.sum_univ_two] at hnorm h0
  linarith

/-- **Counterexample to unconditional dual feasibility for $N \ge n + 1$**: there exists an
explicit posynomial geometric program on `Fin 1` ($n = 1$) with $N = 2 \ge n + 1$ total monomial
terms whose dual feasible set is empty. -/
theorem exists_gp_inconsistent_dual_of_ge :
    ∃ G : Optimization.GeometricProgram (Fin 1) (Fin 2) PEmpty PEmpty PEmpty.elim,
      ¬ ∃ δ₀ δ, IsGPDualFeasible G δ₀ δ := by
  refine ⟨inconsistentLinearDualGP, ?_⟩
  rintro ⟨δ₀, δ, ⟨_, hnorm, horth⟩⟩
  refine not_exists_linear_dual_inconsistentLinearDualGP ⟨δ₀, hnorm, fun j ↦ ?_⟩
  have hj := horth j
  simpa using hj

/-- Two-variable, two-term constrained posynomial geometric program ($n = 2$, $N = 1 + 1 = 2 <
n + 1 = 3$): minimize $x_0 x_1$ over $x_0, x_1 > 0$ subject to $x_0^{-1} x_1^{-1} \le 1$. -/
def consistentSubdimGP :
    Optimization.GeometricProgram (Fin 2) (Fin 1) PEmpty (Fin 1) (fun _ ↦ Fin 1) where
  obj := ⟨fun _ ↦ ⟨1, zero_lt_one, ![1, 1]⟩⟩
  eqCon := PEmpty.elim
  ineqCon := fun _ ↦ ⟨fun _ ↦ ⟨1, zero_lt_one, ![-1, -1]⟩⟩

/-- **Counterexample to unconditional dual inconsistency for $N < n + 1$**: there exists an
explicit two-variable posynomial geometric program ($n = 2$) with $N = 2 < n + 1 = 3$ total
monomial terms that admits an exact analytical primal optimal solution `![1, 1]` and an exact dual
optimal solution `(![1], fun _ ↦ ![1])` with common optimal value `1`. -/
theorem exists_gp_consistent_dual_of_lt :
    ∃ G : Optimization.GeometricProgram (Fin 2) (Fin 1) PEmpty (Fin 1) (fun _ ↦ Fin 1),
      G.IsPrimalOpt ![1, 1] ∧
        IsGPDualOpt G ![1] (fun _ ↦ ![1]) ∧
        gpDualObj G ![1] (fun _ ↦ ![1]) = 1 := by
  refine ⟨consistentSubdimGP, ?_⟩
  have hfeas : consistentSubdimGP.IsFeasible ![1, 1] := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun i ↦ i.elim, fun k ↦ ?_⟩
    fin_cases k
    simp [consistentSubdimGP, Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def,
      Fin.prod_univ_two]
  have hdual_feas : IsGPDualFeasible consistentSubdimGP ![1] (fun _ ↦ ![1]) := by
    refine ⟨⟨fun i ↦ by fin_cases i; norm_num, fun k i ↦ by fin_cases k; fin_cases i; norm_num⟩,
      by simp, fun j ↦ ?_⟩
    fin_cases j <;> simp [consistentSubdimGP]
  have hdual_val : gpDualObj consistentSubdimGP ![1] (fun _ ↦ ![1]) = 1 := by
    simp [gpDualObj_apply, consistentSubdimGP]
  have hprimal_val : consistentSubdimGP.obj.eval ![1, 1] = 1 := by
    simp [consistentSubdimGP, Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def,
      Fin.prod_univ_two]
  obtain ⟨hprimal_opt, hdual_opt⟩ := isPrimalOpt_and_isGPDualOpt_of_eq consistentSubdimGP
    hfeas hdual_feas (hprimal_val.trans hdual_val.symm)
  exact ⟨hprimal_opt, hdual_opt, hdual_val⟩

end DegreeOfDifficultyCounterexamples

/-! ### 4. Parametric Three-Variable Benchmark Geometric Program -/

section BenchmarkGP

/-- Parametric deterministic three-variable posynomial geometric program:
minimize $\beta_{10} x_0 x_1 + \beta_{20} x_1 x_2 + \beta_{30} x_0 x_2$ over $x_0, x_1, x_2 > 0$
subject to $\beta_{11} x_0^{-1} x_1^{-1} x_2^{-1} \le 1$. -/
def benchmarkGP (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ)
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    Optimization.GeometricProgram (Fin 3) (Fin 3) PEmpty (Fin 1) (fun _ ↦ Fin 1) where
  obj :=
    ⟨![⟨β₁₀, h₁₀, ![1, 1, 0]⟩,
       ⟨β₂₀, h₂₀, ![0, 1, 1]⟩,
       ⟨β₃₀, h₃₀, ![1, 0, 1]⟩]⟩
  eqCon := PEmpty.elim
  ineqCon := fun _ ↦ ⟨![⟨β₁₁, h₁₁, ![-1, -1, -1]⟩]⟩

/-- Definitional unfolding of `benchmarkGP`. -/
theorem benchmarkGP_def (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ)
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁ =
      { obj :=
          ⟨![⟨β₁₀, h₁₀, ![1, 1, 0]⟩,
             ⟨β₂₀, h₂₀, ![0, 1, 1]⟩,
             ⟨β₃₀, h₃₀, ![1, 0, 1]⟩]⟩
        eqCon := PEmpty.elim
        ineqCon := fun _ ↦ ⟨![⟨β₁₁, h₁₁, ![-1, -1, -1]⟩]⟩ } := by rfl

/-- Explicit primal evaluation of the objective of `benchmarkGP` on `Fin 3 → ℝ`. -/
@[simp, grind =]
theorem benchmarkGP_obj_eval (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ)
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) (x : Fin 3 → ℝ) :
    (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁).obj.eval x =
      β₁₀ * (x 0 * x 1) + β₂₀ * (x 1 * x 2) + β₃₀ * (x 0 * x 2) := by
  simp only [benchmarkGP, Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def,
    Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Real.rpow_one, Real.rpow_zero, mul_one, one_mul]

/-- Explicit primal evaluation of the inequality constraint of `benchmarkGP` on the positive
orthant. -/
theorem benchmarkGP_ineqCon_eval {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁)
    {x : Fin 3 → ℝ} (hx : x ∈ Optimization.positiveOrthant (Fin 3)) (k : Fin 1) :
    ((benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁).ineqCon k).eval x =
      β₁₁ / (x 0 * x 1 * x 2) := by
  fin_cases k
  simp only [benchmarkGP, Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  rw [Real.rpow_neg (hx 0).le, Real.rpow_neg (hx 1).le, Real.rpow_neg (hx 2).le,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]
  ring

/-- Characterization of primal feasibility for `benchmarkGP`: `x` lies in the positive orthant and
satisfies `β₁₁ ≤ x 0 * x 1 * x 2`. -/
theorem isFeasible_benchmarkGP_iff {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) {x : Fin 3 → ℝ} :
    (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁).IsFeasible x ↔
      x ∈ Optimization.positiveOrthant (Fin 3) ∧ β₁₁ ≤ x 0 * x 1 * x 2 := by
  rw [Optimization.GeometricProgram.isFeasible_iff]
  refine and_congr_right fun hx ↦ ?_
  have hprod_pos : 0 < x 0 * x 1 * x 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
  constructor
  · rintro ⟨_, hineq⟩
    have h0 := hineq 0
    rwa [benchmarkGP_ineqCon_eval h₁₀ h₂₀ h₃₀ h₁₁ hx 0, div_le_one hprod_pos] at h0
  · intro hle
    refine ⟨fun i ↦ i.elim, fun k ↦ ?_⟩
    rwa [benchmarkGP_ineqCon_eval h₁₀ h₂₀ h₃₀ h₁₁ hx k, div_le_one hprod_pos]

/-- `benchmarkGP` satisfies Slater's strict feasibility condition for all positive parameters
`(β₁₀, β₂₀, β₃₀, β₁₁)`. -/
theorem isGPSlater_benchmarkGP {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    IsGPSlater (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁) := by
  let s : ℝ := β₁₁ + 1
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  let x : Fin 3 → ℝ := ![s, 1, 1]
  have hx_pos : x ∈ Optimization.positiveOrthant (Fin 3) := fun j ↦ by
    fin_cases j <;> simp [x, hs_pos]
  refine ⟨x, hx_pos, fun k ↦ ?_⟩
  rw [benchmarkGP_ineqCon_eval h₁₀ h₂₀ h₃₀ h₁₁ hx_pos k]
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, mul_one]
  rw [div_lt_one hs_pos]
  dsimp only [s]; linarith

/-- **Unique Dual Solution of the Benchmark Geometric Program**: `(δ₀, δ)` is dual feasible for
`benchmarkGP` if and only if `δ₀ = ![1 / 3, 1 / 3, 1 / 3]` and `δ = fun _ ↦ ![2 / 3]`. -/
theorem isGPDualFeasible_benchmarkGP_iff {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁)
    {δ₀ : Fin 3 → ℝ} {δ : (k : Fin 1) → Fin 1 → ℝ} :
    IsGPDualFeasible (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁) δ₀ δ ↔
      δ₀ = ![1 / 3, 1 / 3, 1 / 3] ∧ δ = fun _ ↦ ![2 / 3] := by
  constructor
  · rintro ⟨_, hnorm, horth⟩
    have h0 := horth 0; have h1 := horth 1; have h2 := horth 2
    simp only [benchmarkGP, Fin.sum_univ_three, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      mul_one, mul_zero, mul_neg, add_zero, zero_add] at hnorm h0 h1 h2
    have hd4 : δ 0 0 = 2 / 3 := by linarith
    have hd0 : δ₀ 0 = 1 / 3 := by linarith
    have hd1 : δ₀ 1 = 1 / 3 := by linarith
    have hd2 : δ₀ 2 = 1 / 3 := by linarith
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · exact hd0
      · exact hd1
      · simpa [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] using hd2
    · ext k i; fin_cases k; fin_cases i; exact hd4
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail],
      fun k i ↦ by fin_cases k; fin_cases i; norm_num⟩, ?_, fun j ↦ ?_⟩
    · simp [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]; norm_num
    · fin_cases j <;>
        · simp [benchmarkGP, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead,
            Matrix.vecTail]
          norm_num

/-- Closed-form optimal objective value
$V^*(\beta_{10}, \beta_{20}, \beta_{30}, \beta_{11}) = 3 (\beta_{10} \beta_{20} \beta_{30})^{1/3}
\beta_{11}^{2/3}$ of `benchmarkGP`. -/
noncomputable def benchmarkOptVal (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ) : ℝ :=
  3 * (β₁₀ * β₂₀ * β₃₀) ^ (1 / 3 : ℝ) * β₁₁ ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `benchmarkOptVal`. -/
theorem benchmarkOptVal_def (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ) :
    benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ =
      3 * (β₁₀ * β₂₀ * β₃₀) ^ (1 / 3 : ℝ) * β₁₁ ^ (2 / 3 : ℝ) := by rfl

/-- Strict positivity of `benchmarkOptVal` for positive parameters. -/
theorem benchmarkOptVal_pos {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    0 < benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ :=
  mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (mul_pos h₁₀ h₂₀) h₃₀) _))
    (Real.rpow_pos_of_pos h₁₁ _)

/-- Cubic polynomial identity `(benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁) ^ 3 =
27 * (β₁₀ * β₂₀ * β₃₀) * β₁₁ ^ 2` for nonnegative parameters. -/
theorem benchmarkOptVal_pow_three {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 ≤ β₁₀) (h₂₀ : 0 ≤ β₂₀) (h₃₀ : 0 ≤ β₃₀) (h₁₁ : 0 ≤ β₁₁) :
    (benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁) ^ 3 = 27 * (β₁₀ * β₂₀ * β₃₀) * β₁₁ ^ 2 := by
  have hprod : 0 ≤ β₁₀ * β₂₀ * β₃₀ := mul_nonneg (mul_nonneg h₁₀ h₂₀) h₃₀
  rw [benchmarkOptVal_def, mul_pow, mul_pow]
  have hc1 : ((β₁₀ * β₂₀ * β₃₀) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = β₁₀ * β₂₀ * β₃₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod]; norm_num
  have hc2 : (β₁₁ ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = β₁₁ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h₁₁]; norm_num
  rw [hc1, hc2]; ring

/-- Closed-form primal optimal decision vector of `benchmarkGP`:
`![3 * β₁₁ * β₂₀ / V*, 3 * β₁₁ * β₃₀ / V*, 3 * β₁₁ * β₁₀ / V*]` where
`V* = benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁`. -/
noncomputable def benchmarkPrimalSol (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ) : Fin 3 → ℝ :=
  ![3 * β₁₁ * β₂₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁,
    3 * β₁₁ * β₃₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁,
    3 * β₁₁ * β₁₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁]

/-- Definitional unfolding of `benchmarkPrimalSol`. -/
theorem benchmarkPrimalSol_def (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ) :
    benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ =
      ![3 * β₁₁ * β₂₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁,
        3 * β₁₁ * β₃₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁,
        3 * β₁₁ * β₁₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁] := by rfl

@[simp, grind =]
theorem benchmarkPrimalSol_apply (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ) (i : Fin 3) :
    benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ i =
      (![3 * β₁₁ * β₂₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁,
         3 * β₁₁ * β₃₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁,
         3 * β₁₁ * β₁₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁] : Fin 3 → ℝ) i := by rfl

theorem benchmarkPrimalSol_zero (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ) :
    benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ 0 = 3 * β₁₁ * β₂₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ := by
  rfl

theorem benchmarkPrimalSol_one (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ) :
    benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ 1 = 3 * β₁₁ * β₃₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ := by
  rfl

theorem benchmarkPrimalSol_two (β₁₀ β₂₀ β₃₀ β₁₁ : ℝ) :
    benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ 2 = 3 * β₁₁ * β₁₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ := by
  rfl

/-- For positive parameters, `benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁` lies in the open positive
orthant. -/
theorem benchmarkPrimalSol_mem_positiveOrthant {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ ∈ Optimization.positiveOrthant (Fin 3) := by
  have hV : 0 < benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ := benchmarkOptVal_pos h₁₀ h₂₀ h₃₀ h₁₁
  intro j; fin_cases j
  · exact div_pos (mul_pos (mul_pos (by norm_num) h₁₁) h₂₀) hV
  · exact div_pos (mul_pos (mul_pos (by norm_num) h₁₁) h₃₀) hV
  · change 0 < 3 * β₁₁ * β₁₀ / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁
    exact div_pos (mul_pos (mul_pos (by norm_num) h₁₁) h₁₀) hV

/-- Product of the three coordinates of `benchmarkPrimalSol`: `x₀ * x₁ * x₂ = β₁₁`, showing that
the inequality constraint of `benchmarkGP` is active at `benchmarkPrimalSol`. -/
theorem benchmarkPrimalSol_prod_eq {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ 0 * benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ 1 *
      benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ 2 = β₁₁ := by
  have hV : benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ ≠ 0 := (benchmarkOptVal_pos h₁₀ h₂₀ h₃₀ h₁₁).ne'
  have hV3 := benchmarkOptVal_pow_three h₁₀.le h₂₀.le h₃₀.le h₁₁.le
  rw [benchmarkPrimalSol_zero, benchmarkPrimalSol_one, benchmarkPrimalSol_two]
  field_simp [hV]; linarith

/-- Primal feasibility of `benchmarkPrimalSol` for `benchmarkGP`. -/
theorem isFeasible_benchmarkPrimalSol {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁).IsFeasible
      (benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁) :=
  (isFeasible_benchmarkGP_iff h₁₀ h₂₀ h₃₀ h₁₁).mpr
    ⟨benchmarkPrimalSol_mem_positiveOrthant h₁₀ h₂₀ h₃₀ h₁₁,
      (benchmarkPrimalSol_prod_eq h₁₀ h₂₀ h₃₀ h₁₁).ge⟩

/-- Evaluating the primal objective of `benchmarkGP` at `benchmarkPrimalSol` yields
`benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁`. -/
theorem benchmarkGP_obj_eval_benchmarkPrimalSol {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁).obj.eval
      (benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁) = benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ := by
  have hV : benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ ≠ 0 := (benchmarkOptVal_pos h₁₀ h₂₀ h₃₀ h₁₁).ne'
  have hV3 := benchmarkOptVal_pow_three h₁₀.le h₂₀.le h₃₀.le h₁₁.le
  rw [benchmarkGP_obj_eval, benchmarkPrimalSol_zero, benchmarkPrimalSol_one,
    benchmarkPrimalSol_two]
  field_simp [hV]; linarith

/-- Evaluating the dual objective `gpDualObj` of `benchmarkGP` at the unique dual-feasible weights
`(![1 / 3, 1 / 3, 1 / 3], fun _ ↦ ![2 / 3])` yields `benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁`. -/
theorem gpDualObj_benchmarkGP {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    gpDualObj (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁)
      ![1 / 3, 1 / 3, 1 / 3] (fun _ ↦ ![2 / 3]) = benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ := by
  rw [gpDualObj_apply, benchmarkOptVal_def]
  simp only [benchmarkGP, Fin.prod_univ_three, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, gpDualConstraintSum_apply, Finset.sum_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  have h3 (b : ℝ) (hb : 0 ≤ b) :
      (b / (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) = (3 : ℝ) ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
    rw [show b / (1 / 3 : ℝ) = 3 * b by ring, Real.mul_rpow (by norm_num) hb]
  have h3cube : (3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hβprod : β₁₀ ^ (1 / 3 : ℝ) * β₂₀ ^ (1 / 3 : ℝ) * β₃₀ ^ (1 / 3 : ℝ) =
      (β₁₀ * β₂₀ * β₃₀) ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow h₁₀.le h₂₀.le, ← Real.mul_rpow (mul_nonneg h₁₀.le h₂₀.le) h₃₀.le]
  have hβ11 : (β₁₁ / (2 / 3 : ℝ)) ^ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ) =
      β₁₁ ^ (2 / 3 : ℝ) := by
    rw [← Real.mul_rpow (div_nonneg h₁₁.le (by norm_num)) (by norm_num),
      div_mul_cancel₀ _ (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  rw [h3 β₁₀ h₁₀.le, h3 β₂₀ h₂₀.le, h3 β₃₀ h₃₀.le, hβ11]
  calc
    (3 : ℝ) ^ (1 / 3 : ℝ) * β₁₀ ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 3 : ℝ) * β₂₀ ^ (1 / 3 : ℝ)) *
        ((3 : ℝ) ^ (1 / 3 : ℝ) * β₃₀ ^ (1 / 3 : ℝ)) * β₁₁ ^ (2 / 3 : ℝ)
      = ((3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) *
          (β₁₀ ^ (1 / 3 : ℝ) * β₂₀ ^ (1 / 3 : ℝ) * β₃₀ ^ (1 / 3 : ℝ)) *
          β₁₁ ^ (2 / 3 : ℝ) := by ring
    _ = 3 * (β₁₀ * β₂₀ * β₃₀) ^ (1 / 3 : ℝ) * β₁₁ ^ (2 / 3 : ℝ) := by rw [h3cube, hβprod]

/-- Dual optimality of `(![1 / 3, 1 / 3, 1 / 3], fun _ ↦ ![2 / 3])` for `benchmarkGP`. -/
theorem isGPDualOpt_benchmarkDualSol {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    IsGPDualOpt (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁)
      ![1 / 3, 1 / 3, 1 / 3] (fun _ ↦ ![2 / 3]) := by
  refine ⟨(isGPDualFeasible_benchmarkGP_iff h₁₀ h₂₀ h₃₀ h₁₁).mpr ⟨rfl, rfl⟩,
    fun δ₀' δ' hfeas ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (isGPDualFeasible_benchmarkGP_iff h₁₀ h₂₀ h₃₀ h₁₁).mp hfeas; exact le_rfl

/-- Primal optimality of `benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁` for `benchmarkGP`. -/
theorem isPrimalOpt_benchmarkPrimalSol {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) :
    (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁).IsPrimalOpt
      (benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁) :=
  (isPrimalOpt_and_isGPDualOpt_of_eq _ (isFeasible_benchmarkPrimalSol h₁₀ h₂₀ h₃₀ h₁₁)
    ((isGPDualFeasible_benchmarkGP_iff h₁₀ h₂₀ h₃₀ h₁₁).mpr ⟨rfl, rfl⟩)
    ((benchmarkGP_obj_eval_benchmarkPrimalSol h₁₀ h₂₀ h₃₀ h₁₁).trans
      (gpDualObj_benchmarkGP h₁₀ h₂₀ h₃₀ h₁₁).symm)).1

/-- **Uniqueness of the Primal Minimizer of `benchmarkGP`**: `x` is primal optimal for
`benchmarkGP` if and only if `x = benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁`. -/
theorem isPrimalOpt_benchmarkGP_iff {β₁₀ β₂₀ β₃₀ β₁₁ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) {x : Fin 3 → ℝ} :
    (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁).IsPrimalOpt x ↔
      x = benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ isPrimalOpt_benchmarkPrimalSol h₁₀ h₂₀ h₃₀ h₁₁⟩
  have hx_pos : x ∈ Optimization.positiveOrthant (Fin 3) := hx.1.1
  obtain ⟨δ₀, δ, hdual_opt, hval_eq, -, -, hrel₀, hrel⟩ :=
    exists_gpDualOpt_and_primalDualRel_of_isPrimalOpt
      (benchmarkGP β₁₀ β₂₀ β₃₀ β₁₁ h₁₀ h₂₀ h₃₀ h₁₁) hx (isGPSlater_benchmarkGP h₁₀ h₂₀ h₃₀ h₁₁)
  obtain ⟨rfl, rfl⟩ := (isGPDualFeasible_benchmarkGP_iff h₁₀ h₂₀ h₃₀ h₁₁).mp hdual_opt.1
  rw [hval_eq.symm.trans (gpDualObj_benchmarkGP h₁₀ h₂₀ h₃₀ h₁₁)] at hrel₀
  have hV_pos : 0 < benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ := benchmarkOptVal_pos h₁₀ h₂₀ h₃₀ h₁₁
  have hsum_pos : (0 : ℝ) < gpDualConstraintSum (fun _ : Fin 1 ↦ (![2 / 3] : Fin 1 → ℝ)) 0 := by
    simp
  have eq0 := hrel₀ 0; have eq1 := hrel₀ 1; have eq2 := hrel₀ 2
  have eqc := hrel 0 hsum_pos 0
  simp only [benchmarkGP, gpDualConstraintSum_apply, Fin.sum_univ_three, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, one_mul, zero_mul, neg_mul, add_zero, zero_add] at eq0 eq1 eq2 eqc
  have eqc' : Real.log (x 0) + Real.log (x 1) + Real.log (x 2) = Real.log β₁₁ := by
    rw [show (2 / 3 : ℝ) / (2 / 3 * β₁₁) = β₁₁⁻¹ by field_simp [h₁₁.ne'], Real.log_inv] at eqc
    linarith
  have hcoord (t b : ℝ) (ht : 0 < t) (hb : 0 < b)
      (hsub : Real.log t =
        Real.log β₁₁ - Real.log (1 / 3 * benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ / b)) :
      t = 3 * β₁₁ * b / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ := by
    have hlog : Real.log t = Real.log (3 * β₁₁ * b / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁) := by
      rw [hsub, ← Real.log_div h₁₁.ne' (div_pos (mul_pos (by norm_num) hV_pos) hb).ne']
      congr 1; field_simp [hb.ne', hV_pos.ne']
    have hexp := congrArg Real.exp hlog
    rwa [Real.exp_log ht,
      Real.exp_log (div_pos (mul_pos (mul_pos (by norm_num) h₁₁) hb) hV_pos)] at hexp
  have hx0 := hcoord (x 0) β₂₀ (hx_pos 0) h₂₀ (by linarith)
  have hx1 := hcoord (x 1) β₃₀ (hx_pos 1) h₃₀ (by linarith)
  have hx2 := hcoord (x 2) β₁₀ (hx_pos 2) h₁₀ (by linarith)
  ext j; fin_cases j
  · exact hx0
  · exact hx1
  · exact hx2.trans (benchmarkPrimalSol_two β₁₀ β₂₀ β₃₀ β₁₁).symm

/-- **Strict Monotonicity of `benchmarkOptVal` in the Constraint Coefficient `β₁₁`**: for positive
objective coefficients `(β₁₀, β₂₀, β₃₀)` and `0 < β₁₁ < β₁₁'`,
`benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ < benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁'`. -/
theorem benchmarkOptVal_lt_of_lt_right {β₁₀ β₂₀ β₃₀ β₁₁ β₁₁' : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) (h₁₁ : 0 < β₁₁) (hlt : β₁₁ < β₁₁') :
    benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ < benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁' := by
  rw [benchmarkOptVal_def, benchmarkOptVal_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h₁₁.le hlt (by norm_num))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (mul_pos h₁₀ h₂₀) h₃₀) _))

/-- `StrictMonoOn` formulation of strict monotonicity of `benchmarkOptVal β₁₀ β₂₀ β₃₀` on
`Set.Ioi 0`. -/
theorem strictMonoOn_benchmarkOptVal_right {β₁₀ β₂₀ β₃₀ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀) :
    StrictMonoOn (benchmarkOptVal β₁₀ β₂₀ β₃₀) (Set.Ioi 0) :=
  fun _ hb _ _ hlt ↦ benchmarkOptVal_lt_of_lt_right h₁₀ h₂₀ h₃₀ hb hlt

/-- Every coordinate of `benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁` is also strictly increasing in `β₁₁`
on `(0, ∞)` (scaling as `β₁₁ ^ (1 / 3)`). -/
theorem benchmarkPrimalSol_lt_of_lt_right {β₁₀ β₂₀ β₃₀ β₁₁ β₁₁' : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀)
    (h₁₁ : 0 < β₁₁) (hlt : β₁₁ < β₁₁') (j : Fin 3) :
    benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁ j < benchmarkPrimalSol β₁₀ β₂₀ β₃₀ β₁₁' j := by
  have hpow (b : ℝ) (hb : 0 < b) : b / b ^ (2 / 3 : ℝ) = b ^ (1 / 3 : ℝ) := by
    nth_rw 1 [← Real.rpow_one b]; rw [← Real.rpow_sub hb]; norm_num
  have hscale (c b : ℝ) (hb : 0 < b) :
      3 * b * c / benchmarkOptVal β₁₀ β₂₀ β₃₀ b =
        (c / (β₁₀ * β₂₀ * β₃₀) ^ (1 / 3 : ℝ)) * b ^ (1 / 3 : ℝ) := by
    rw [benchmarkOptVal_def, ← hpow b hb]
    field_simp [(Real.rpow_pos_of_pos (mul_pos (mul_pos h₁₀ h₂₀) h₃₀) _).ne',
      (Real.rpow_pos_of_pos hb _).ne']
  have hmono_coord (c : ℝ) (hc : 0 < c) :
      3 * β₁₁ * c / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁ <
        3 * β₁₁' * c / benchmarkOptVal β₁₀ β₂₀ β₃₀ β₁₁' := by
    rw [hscale c β₁₁ h₁₁, hscale c β₁₁' (h₁₁.trans hlt)]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h₁₁.le hlt (by norm_num))
      (div_pos hc (Real.rpow_pos_of_pos (mul_pos (mul_pos h₁₀ h₂₀) h₃₀) _))
  fin_cases j
  · exact hmono_coord β₂₀ h₂₀
  · exact hmono_coord β₃₀ h₃₀
  · exact hmono_coord β₁₀ h₁₀

end BenchmarkGP

end Papers.arxiv_2302_01710
