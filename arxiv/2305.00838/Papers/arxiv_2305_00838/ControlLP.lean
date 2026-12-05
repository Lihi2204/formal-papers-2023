module

/- Source paper attribution (adapted work):
   Adapted from: Stefanny Ramirez, Maaike Odijk, and Dario Bauso,
   "Cascading failures: dynamics, stability and control", arXiv:2305.00838 (v1),
   https://arxiv.org/abs/2305.00838. Copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied. -/

public import Mathlib.LinearAlgebra.Matrix.Vec
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2305_00838.Control

/-!
# Cascading Failures in Financial Networks: Linear-Programming Control Synthesis

This module formalizes Subsections 4.3 and 4.4 of Stefanny Ramirez, Maaike Odijk, and Dario Bauso,
*Cascading failures: dynamics, stability and control* (`arXiv:2305.00838v1`), covering
linear-programming synthesis of state-feedback gains `(LP1)` for closed-loop positivity and Schur
stability, and linear-programming / bipartite network-flow allocation of external-asset investments
`(LP2)`:

1. **Feedback control linear program and stability (Subsection 4.3)**: vectorized column-sum
   formulation (`printedLP1Delta`, `printedLP1ColVec`, `IsPrintedLP1Feasible`,
   `IsPrintedLP1Optimal`) alongside the row-scaled row-sum formulation (`repairedLP1Delta`,
   `repairedLP1RowVec`, `IsRepairedLP1Feasible`, `IsRepairedLP1Optimal`), entrywise
   characterization `isRepairedLP1Feasible_iff_entries`, closed-loop nonnegativity, zero diagonal,
   strict row-sum contraction, operator-norm contraction, `(1 - A)⁻¹` invertibility, and Schur
   stability (`closedLoopMatrix_properties_of_isRepairedLP1Feasible`,
   `closedLoopMatrix_properties_of_isRepairedLP1Optimal`), compact-polytope existence of an optimal
   feedback matrix (`exists_isRepairedLP1Feasible`, `exists_isRepairedLP1Optimal`), combined
   feedback-feedforward positive invariance and asymptotic equilibrium convergence
   (`tendsto_closedLoopTrajectory_of_constFeedforward_and_repairedLP1`), and concrete `Fin 2` and
   `Fin 3` counterexamples to the printed column-vectorized formulation.
2. **External-asset investment allocation (Subsection 4.4)**: demand clipping
   `clippedControlDemand` (`clippedControlDemand_nonneg`,
   `clippedControlDemand_of_mem_negIndexSet`, `clippedControlDemand_of_mem_posIndexSet`),
   vectorized linear program (`lp2AssetCapVec`, `lp2CompanyBudgetVec`, `lp2PriceDemandVec`,
   `lp2Objective`, `IsLP2Feasible`, `IsLP2Optimal`), exact equivalence with bipartite network-flow
   constraints (`isLP2Feasible_iff_networkFlow`, `sum_col_le_one_iff_sum_price_mul_le`), aggregate
   demand bound (`sum_demand_le_sum_prices_of_isLP2Feasible`), existence of optimal allocations
   (`exists_isLP2Optimal_of_exists_feasible`), and canonical diagonal asset allocation when `n = m`
   (`diagonalInvestmentChoices`, `isLP2Feasible_diagonalInvestmentChoices`,
   `exists_isLP2Optimal_of_demand_le_price`).

## Main declarations

- **Feedback linear programming `(LP1)` and closed-loop stabilization**:
  `FinancialNetwork.printedLP1Delta`, `FinancialNetwork.printedLP1ColVec`,
  `FinancialNetwork.lp1Gamma`, `FinancialNetwork.lp1Mu`, `FinancialNetwork.lp1Objective`,
  `FinancialNetwork.IsPrintedLP1Feasible`, `FinancialNetwork.IsPrintedLP1Optimal`,
  `FinancialNetwork.repairedLP1Delta`, `FinancialNetwork.repairedLP1RowVec`,
  `FinancialNetwork.IsRepairedLP1Feasible`, `FinancialNetwork.IsRepairedLP1Optimal`,
  `FinancialNetwork.isRepairedLP1Feasible_iff_entries`,
  `FinancialNetwork.closedLoopMatrix_properties_of_isRepairedLP1Feasible`,
  `FinancialNetwork.closedLoopMatrix_properties_of_isRepairedLP1Optimal`,
  `FinancialNetwork.exists_isRepairedLP1Feasible`,
  `FinancialNetwork.exists_isRepairedLP1Optimal`,
  `FinancialNetwork.tendsto_closedLoopTrajectory_of_constFeedforward_and_repairedLP1`,
  `FinancialNetwork.counterexample_thm6_printed_lp1_optimal_violates_contraction`,
  `FinancialNetwork.counterexample_thm6_printed_lp1_neg_entry`.
- **Investment-choice linear programming `(LP2)` and network flow**:
  `FinancialNetwork.clippedControlDemand`, `FinancialNetwork.clippedControlDemand_nonneg`,
  `FinancialNetwork.clippedControlDemand_of_mem_negIndexSet`,
  `FinancialNetwork.clippedControlDemand_of_mem_posIndexSet`,
  `FinancialNetwork.lp2AssetCapVec`, `FinancialNetwork.lp2CompanyBudgetVec`,
  `FinancialNetwork.lp2PriceDemandVec`, `FinancialNetwork.lp2Objective`,
  `FinancialNetwork.IsLP2Feasible`, `FinancialNetwork.IsLP2Optimal`,
  `FinancialNetwork.isLP2Feasible_iff_networkFlow`,
  `FinancialNetwork.sum_col_le_one_iff_sum_price_mul_le`,
  `FinancialNetwork.sum_demand_le_sum_prices_of_isLP2Feasible`,
  `FinancialNetwork.lp2Objective_eq_of_isLP2Feasible`,
  `FinancialNetwork.exists_isLP2Optimal_of_exists_feasible`,
  `FinancialNetwork.diagonalInvestmentChoices`,
  `FinancialNetwork.isLP2Feasible_diagonalInvestmentChoices`,
  `FinancialNetwork.exists_isLP2Optimal_of_demand_le_price`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2305.00838v1`), Section 4:
  - Subsection 4.3 (`\label{sec5.2.2}`, `\label{lp:LPk}`–`\label{LP4}`, Theorem 6
    `\label{trm:LPk}`,
    lines 742–815): `printedLP1Delta`, `printedLP1ColVec`, `lp1Gamma`, `lp1Mu`, `lp1Objective`,
    `IsPrintedLP1Feasible`, `IsPrintedLP1Optimal`, `repairedLP1Delta`, `repairedLP1RowVec`,
    `IsRepairedLP1Feasible`, `IsRepairedLP1Optimal`, `isRepairedLP1Feasible_iff_entries`,
    `closedLoopMatrix_properties_of_isRepairedLP1Feasible`,
    `closedLoopMatrix_properties_of_isRepairedLP1Optimal`, `exists_isRepairedLP1Feasible`,
    `exists_isRepairedLP1Optimal`,
    `tendsto_closedLoopTrajectory_of_constFeedforward_and_repairedLP1`,
    `counterexample_thm6_printed_lp1_optimal_violates_contraction`,
    `counterexample_thm6_printed_lp1_neg_entry`.
  - Subsection 4.4 (`\label{sec5.2.3}`, `\label{LP:Dp}`–`\label{LP:Dp4}`,
    lines 817–896): `clippedControlDemand`, `clippedControlDemand_nonneg`,
    `clippedControlDemand_of_mem_negIndexSet`, `clippedControlDemand_of_mem_posIndexSet`,
    `lp2AssetCapVec`, `lp2CompanyBudgetVec`, `lp2PriceDemandVec`, `lp2Objective`, `IsLP2Feasible`,
    `IsLP2Optimal`, `isLP2Feasible_iff_networkFlow`, `sum_col_le_one_iff_sum_price_mul_le`,
    `sum_demand_le_sum_prices_of_isLP2Feasible`, `lp2Objective_eq_of_isLP2Feasible`,
    `exists_isLP2Optimal_of_exists_feasible`, `diagonalInvestmentChoices`,
    `isLP2Feasible_diagonalInvestmentChoices`, `exists_isLP2Optimal_of_demand_le_price`.

## Formalization Notes

- **Subsection 4.3, `(LP1)` and Theorem 6 (`\label{trm:LPk}`, lines 749–808)**: Under the
  column-stacking convention $\tilde{k} = \mathrm{vec}(\tilde{K}) =
  [\tilde{K}_{\bullet 1}^T \ldots \tilde{K}_{\bullet n}^T]^T$ of line 749, the printed vector
  $\delta = [a_{\bullet 1}^T / \hat{c}_{11} \ldots a_{\bullet n}^T / \hat{c}_{nn}]^T$ divides
  $a_{il}$ by the column share $\hat{c}_{ll}$ instead of the row share $\hat{c}_{ii}$, and
  $\mathbf{e}_i = e_i \otimes \mathbf{1}_n$ in line 752 sums the $i$-th column of $\tilde{K}$
  rather than the $i$-th row used in the proof (lines 777–793) and Figure 3.
  Consequently, a feasible solution of printed `(LP1)` can produce $\tilde{a}_{01} < 0$
  (`counterexample_thm6_printed_lp1_neg_entry`), and the unique optimal solution on a two-company
  network can produce $\tilde{a}_{01} = 251 / 100 > 1$
  (`counterexample_thm6_printed_lp1_optimal_violates_contraction`). Replacing $\delta$ by
  `repairedLP1Delta` ($a_{il} / \hat{c}_{ii}$) and $\mathbf{e}_i$ by `repairedLP1RowVec`
  ($\mathbf{1}_n \otimes e_i$) restores all claims of Theorem 6
  (`closedLoopMatrix_properties_of_isRepairedLP1Feasible`). Minor typographical slips in line 782
  ($\tilde{k}_{il} \le a_{il} / \hat{c}_{ii}$ for $\tilde{k}_{il} \ge -a_{il} / \hat{c}_{ii}$)
  and Figure 3 line 807 ($\sum_l k_{il} \ge \mu_i$ for $\sum_l k_{il} \ge -\mu_i$) do not affect
  the repaired constraint inequalities.
- **Subsection 4.4, `(LP2)` notation (line 828)**: Formalization note: for $D \in \mathbb{R}^{n
  \times m}$ with $d = \mathrm{vec}(D) \in \mathbb{R}^{nm}$, the asset-capacity selector for asset
  $l \in \{1, \ldots, m\}$ in `(\ref{LP:Dp4})` selects the $l$-th column block of length $n$
  ($e_l \otimes \mathbf{1}_n$, formalized as `lp2AssetCapVec`), whereas line 828 writes the
  subscript/dimension as $\hat{\mathbf{e}}_i := e_i \otimes \mathbf{1}_m$.
-/

@[expose] public section

open Filter
open scoped Matrix Topology NNReal

namespace Papers.arxiv_2305_00838

namespace FinancialNetwork

/-! ### 1. Feedback control `(LP1)` and closed-loop positivity and Schur stability -/

/-- Printed `(LP1)` bound vector $\delta = [a_{\bullet 1}^T / \hat{c}_{11} \ldots
a_{\bullet n}^T / \hat{c}_{nn}]^T$ indexed on `Fin n × Fin n` matching `KTilde.vec`
(`q = (l, i)` corresponds to row `i`, column `l`). -/
noncomputable def printedLP1Delta {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    Fin n × Fin n → ℝ :=
  fun q ↦ structureMatrix C r q.2 q.1 / externalShare C q.1

theorem printedLP1Delta_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    printedLP1Delta C r = fun q ↦ structureMatrix C r q.2 q.1 / externalShare C q.1 := rfl

@[simp, grind =]
theorem printedLP1Delta_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (q : Fin n × Fin n) :
    printedLP1Delta C r q = structureMatrix C r q.2 q.1 / externalShare C q.1 := rfl

/-- Printed `(LP1)` selector vector $\mathbf{e}_i = e_i \otimes \mathbf{1}_n$ selecting the `i`-th
column block (`q.1 = i`) of `KTilde.vec`. -/
def printedLP1ColVec {n : ℕ} (i : Fin n) : Fin n × Fin n → ℝ :=
  fun q ↦ if q.1 = i then 1 else 0

theorem printedLP1ColVec_def {n : ℕ} (i : Fin n) :
    printedLP1ColVec i = fun q ↦ if q.1 = i then 1 else 0 := rfl

@[simp, grind =]
theorem printedLP1ColVec_apply {n : ℕ} (i : Fin n) (q : Fin n × Fin n) :
    printedLP1ColVec i q = if q.1 = i then 1 else 0 := rfl

/-- Upper row-sum margin $\gamma_i := \hat{c}_{ii}^{-1} (1 - \sum_l a^{(r)}_{il}) - \varepsilon$
for `(LP1)`. -/
noncomputable def lp1Gamma {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (i : Fin n) : ℝ :=
  (externalShare C i)⁻¹ * (1 - ∑ l : Fin n, structureMatrix C r i l) - ε

theorem lp1Gamma_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (i : Fin n) :
    lp1Gamma C r ε i =
      (externalShare C i)⁻¹ * (1 - ∑ l : Fin n, structureMatrix C r i l) - ε := rfl

/-- Lower row-sum bound parameter $\mu_i := \hat{c}_{ii}^{-1} \sum_l a^{(r)}_{il}$ for `(LP1)`. -/
noncomputable def lp1Mu {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (i : Fin n) : ℝ :=
  (externalShare C i)⁻¹ * ∑ l : Fin n, structureMatrix C r i l

theorem lp1Mu_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (i : Fin n) :
    lp1Mu C r i = (externalShare C i)⁻¹ * ∑ l : Fin n, structureMatrix C r i l := rfl

/-- Linear objective $-\mathbf{1}_{n^2}^T \mathrm{vec}(\tilde{K}) =
-\sum_q \tilde{K}.\mathrm{vec}\,q$ minimized by `(LP1)`. -/
def lp1Objective {n : ℕ} (KTilde : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -∑ q : Fin n × Fin n, KTilde.vec q

theorem lp1Objective_def {n : ℕ} (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    lp1Objective KTilde = -∑ q : Fin n × Fin n, KTilde.vec q := rfl

/-- Feasibility of `KTilde` for the printed column-vectorized linear program `(LP1)`. -/
def IsPrintedLP1Feasible {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ q : Fin n × Fin n, -KTilde.vec q ≤ printedLP1Delta C r q) ∧
    (∀ i : Fin n, printedLP1ColVec i ⬝ᵥ KTilde.vec ≤ lp1Gamma C r ε i) ∧
    (∀ i : Fin n, -(printedLP1ColVec i ⬝ᵥ KTilde.vec) ≤ lp1Mu C r i) ∧
    (∀ i : Fin n, KTilde i i = 0)

theorem isPrintedLP1Feasible_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    IsPrintedLP1Feasible C r ε KTilde ↔
      (∀ q : Fin n × Fin n, -KTilde.vec q ≤ printedLP1Delta C r q) ∧
        (∀ i : Fin n, printedLP1ColVec i ⬝ᵥ KTilde.vec ≤ lp1Gamma C r ε i) ∧
        (∀ i : Fin n, -(printedLP1ColVec i ⬝ᵥ KTilde.vec) ≤ lp1Mu C r i) ∧
        (∀ i : Fin n, KTilde i i = 0) := Iff.rfl

@[simp, grind =]
theorem isPrintedLP1Feasible_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {r : Orthant n}
    {ε : ℝ} {KTilde : Matrix (Fin n) (Fin n) ℝ} :
    IsPrintedLP1Feasible C r ε KTilde ↔
      (∀ q : Fin n × Fin n, -KTilde.vec q ≤ printedLP1Delta C r q) ∧
        (∀ i : Fin n, printedLP1ColVec i ⬝ᵥ KTilde.vec ≤ lp1Gamma C r ε i) ∧
        (∀ i : Fin n, -(printedLP1ColVec i ⬝ᵥ KTilde.vec) ≤ lp1Mu C r i) ∧
        (∀ i : Fin n, KTilde i i = 0) := Iff.rfl

/-- Optimality of `KTilde` for printed `(LP1)`. -/
def IsPrintedLP1Optimal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPrintedLP1Feasible C r ε KTilde ∧
    ∀ K' : Matrix (Fin n) (Fin n) ℝ,
      IsPrintedLP1Feasible C r ε K' → lp1Objective KTilde ≤ lp1Objective K'

theorem isPrintedLP1Optimal_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    IsPrintedLP1Optimal C r ε KTilde ↔
      IsPrintedLP1Feasible C r ε KTilde ∧
        ∀ K' : Matrix (Fin n) (Fin n) ℝ,
          IsPrintedLP1Feasible C r ε K' → lp1Objective KTilde ≤ lp1Objective K' := Iff.rfl

@[simp, grind =]
theorem isPrintedLP1Optimal_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {r : Orthant n}
    {ε : ℝ} {KTilde : Matrix (Fin n) (Fin n) ℝ} :
    IsPrintedLP1Optimal C r ε KTilde ↔
      IsPrintedLP1Feasible C r ε KTilde ∧
        ∀ K' : Matrix (Fin n) (Fin n) ℝ,
          IsPrintedLP1Feasible C r ε K' → lp1Objective KTilde ≤ lp1Objective K' := Iff.rfl

/-- Repaired `(LP1)` bound vector dividing each entry $a^{(r)}_{il}$ (`q = (l, i)`) by its row
external share $\hat{c}_{ii}$ (`externalShare C q.2`). -/
noncomputable def repairedLP1Delta {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    Fin n × Fin n → ℝ :=
  fun q ↦ structureMatrix C r q.2 q.1 / externalShare C q.2

theorem repairedLP1Delta_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    repairedLP1Delta C r = fun q ↦ structureMatrix C r q.2 q.1 / externalShare C q.2 := rfl

@[simp, grind =]
theorem repairedLP1Delta_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (q : Fin n × Fin n) :
    repairedLP1Delta C r q = structureMatrix C r q.2 q.1 / externalShare C q.2 := rfl

/-- Repaired `(LP1)` row-selector vector $\mathbf{1}_n \otimes e_i$ selecting the `i`-th row
entries (`q.2 = i`) of `KTilde.vec`. -/
def repairedLP1RowVec {n : ℕ} (i : Fin n) : Fin n × Fin n → ℝ :=
  fun q ↦ if q.2 = i then 1 else 0

theorem repairedLP1RowVec_def {n : ℕ} (i : Fin n) :
    repairedLP1RowVec i = fun q ↦ if q.2 = i then 1 else 0 := rfl

@[simp, grind =]
theorem repairedLP1RowVec_apply {n : ℕ} (i : Fin n) (q : Fin n × Fin n) :
    repairedLP1RowVec i q = if q.2 = i then 1 else 0 := rfl

/-- Feasibility of `KTilde` for repaired `(LP1)` (row-scaled entry lower bounds and row-sum
contraction bounds). -/
def IsRepairedLP1Feasible {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ q : Fin n × Fin n, -KTilde.vec q ≤ repairedLP1Delta C r q) ∧
    (∀ i : Fin n, repairedLP1RowVec i ⬝ᵥ KTilde.vec ≤ lp1Gamma C r ε i) ∧
    (∀ i : Fin n, -(repairedLP1RowVec i ⬝ᵥ KTilde.vec) ≤ lp1Mu C r i) ∧
    (∀ i : Fin n, KTilde i i = 0)

theorem isRepairedLP1Feasible_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    IsRepairedLP1Feasible C r ε KTilde ↔
      (∀ q : Fin n × Fin n, -KTilde.vec q ≤ repairedLP1Delta C r q) ∧
        (∀ i : Fin n, repairedLP1RowVec i ⬝ᵥ KTilde.vec ≤ lp1Gamma C r ε i) ∧
        (∀ i : Fin n, -(repairedLP1RowVec i ⬝ᵥ KTilde.vec) ≤ lp1Mu C r i) ∧
        (∀ i : Fin n, KTilde i i = 0) := Iff.rfl

@[simp, grind =]
theorem isRepairedLP1Feasible_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {r : Orthant n}
    {ε : ℝ} {KTilde : Matrix (Fin n) (Fin n) ℝ} :
    IsRepairedLP1Feasible C r ε KTilde ↔
      (∀ q : Fin n × Fin n, -KTilde.vec q ≤ repairedLP1Delta C r q) ∧
        (∀ i : Fin n, repairedLP1RowVec i ⬝ᵥ KTilde.vec ≤ lp1Gamma C r ε i) ∧
        (∀ i : Fin n, -(repairedLP1RowVec i ⬝ᵥ KTilde.vec) ≤ lp1Mu C r i) ∧
        (∀ i : Fin n, KTilde i i = 0) := Iff.rfl

/-- Optimality of `KTilde` for repaired `(LP1)`. -/
def IsRepairedLP1Optimal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRepairedLP1Feasible C r ε KTilde ∧
    ∀ K' : Matrix (Fin n) (Fin n) ℝ,
      IsRepairedLP1Feasible C r ε K' → lp1Objective KTilde ≤ lp1Objective K'

theorem isRepairedLP1Optimal_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) (ε : ℝ)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    IsRepairedLP1Optimal C r ε KTilde ↔
      IsRepairedLP1Feasible C r ε KTilde ∧
        ∀ K' : Matrix (Fin n) (Fin n) ℝ,
          IsRepairedLP1Feasible C r ε K' → lp1Objective KTilde ≤ lp1Objective K' := Iff.rfl

@[simp, grind =]
theorem isRepairedLP1Optimal_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {r : Orthant n}
    {ε : ℝ} {KTilde : Matrix (Fin n) (Fin n) ℝ} :
    IsRepairedLP1Optimal C r ε KTilde ↔
      IsRepairedLP1Feasible C r ε KTilde ∧
        ∀ K' : Matrix (Fin n) (Fin n) ℝ,
          IsRepairedLP1Feasible C r ε K' → lp1Objective KTilde ≤ lp1Objective K' := Iff.rfl

private lemma printedLP1ColVec_dotProduct_vec {n : ℕ} (i : Fin n)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    printedLP1ColVec i ⬝ᵥ KTilde.vec = ∑ rIdx : Fin n, KTilde rIdx i := by
  simp [dotProduct, Fintype.sum_prod_type]

private lemma repairedLP1RowVec_dotProduct_vec {n : ℕ} (i : Fin n)
    (KTilde : Matrix (Fin n) (Fin n) ℝ) :
    repairedLP1RowVec i ⬝ᵥ KTilde.vec = ∑ l : Fin n, KTilde i l := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

/-- Entrywise and row-sum characterization of `IsRepairedLP1Feasible`. -/
theorem isRepairedLP1Feasible_iff_entries {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {r : Orthant n}
    {ε : ℝ} {KTilde : Matrix (Fin n) (Fin n) ℝ} :
    IsRepairedLP1Feasible C r ε KTilde ↔
      (∀ i l : Fin n, -structureMatrix C r i l / externalShare C i ≤ KTilde i l) ∧
        (∀ i : Fin n, ∑ l : Fin n, KTilde i l ≤ lp1Gamma C r ε i) ∧
        (∀ i : Fin n, -lp1Mu C r i ≤ ∑ l : Fin n, KTilde i l) ∧
        (∀ i : Fin n, KTilde i i = 0) := by
  rw [isRepairedLP1Feasible_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · refine ⟨fun h i l ↦ ?_, fun h ⟨l, i⟩ ↦ ?_⟩
    · have hq := h (l, i)
      simp only [Matrix.vec, repairedLP1Delta_apply] at hq
      linarith [neg_div (externalShare C i) (structureMatrix C r i l)]
    · have hil := h i l
      simp only [Matrix.vec, repairedLP1Delta_apply]
      linarith [neg_div (externalShare C i) (structureMatrix C r i l)]
  · exact forall_congr' fun i ↦ by rw [repairedLP1RowVec_dotProduct_vec]
  · refine forall_congr' fun i ↦ ?_
    rw [repairedLP1RowVec_dotProduct_vec]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma opNorm_lt_one_and_schurStable_of_nonneg_rowSum_lt_one {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg)
    (hrow : ∀ i : Fin n, ∑ l : Fin n, M i l < 1) :
    (open scoped Matrix.Norms.Operator in ‖M‖) < 1 ∧
      IsUnit (1 - M) ∧
      M.IsSchurStable := by
  open scoped Matrix.Norms.Operator in
  have hnorm : ‖M‖ < 1 := by
    by_cases hne : Nonempty (Fin n)
    · rw [Matrix.linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset (Fin n)).sup fun i : Fin n ↦ ∑ l : Fin n, ‖M i l‖₊) <
          (1 : ℝ≥0) := by
        rw [Finset.sup_lt_iff zero_lt_one]
        intro i _
        rw [← NNReal.coe_lt_coe, NNReal.coe_one, NNReal.coe_sum]
        have hsum_eq : (∑ l : Fin n, (‖M i l‖₊ : ℝ)) = ∑ l : Fin n, M i l :=
          Finset.sum_congr rfl fun l _ ↦ by
            rw [coe_nnNorm, Real.norm_of_nonneg (hM i l)]
        rw [hsum_eq]
        exact hrow i
      exact_mod_cast hsup
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hne
      have h0 : M = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact zero_lt_one
  refine ⟨hnorm, Matrix.isUnit_one_sub_of_norm_lt_one hnorm, ?_⟩
  rw [Matrix.isSchurStable_iff]
  have hpow_tendsto : Tendsto (fun k : ℕ ↦ (‖M‖ ^ k) * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg M) hnorm).mul_const
      ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun k ↦ by rw [sub_zero]; exact norm_nonneg (M ^ k))
      (fun k ↦ by
        rw [sub_zero]
        cases k with
        | zero => simp
        | succ k =>
          calc ‖M ^ (k + 1)‖ = ‖M ^ (k + 1) * 1‖ := by rw [mul_one]
            _ ≤ ‖M ^ (k + 1)‖ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_mul_le _ _
            _ ≤ ‖M‖ ^ (k + 1) * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
                mul_le_mul_of_nonneg_right (norm_pow_le' M k.succ_pos) (norm_nonneg _))
      hpow_tendsto

/-- **Repaired closed-loop positivity and stability theorem**: for any cross-holding matrix `C`,
`0 < ε`, and any `KTilde` feasible for repaired `(LP1)`, the closed-loop matrix
`closedLoopMatrix C r KTilde` is entrywise nonnegative, has zero diagonal, satisfies the strict
off-diagonal row-sum stability condition `0 ≤ ∑_{l ≠ i} ã_{il} < 1`, has `L∞` operator norm `< 1`,
makes `1 - closedLoopMatrix C r KTilde` invertible, and is Schur stable. -/
theorem closedLoopMatrix_properties_of_isRepairedLP1Feasible {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) {r : Orthant n} {ε : ℝ}
    (hε : 0 < ε) {KTilde : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsRepairedLP1Feasible C r ε KTilde) :
    let A := closedLoopMatrix C r KTilde
    A.IsEntrywiseNonneg ∧
      (∀ i : Fin n, A i i = 0) ∧
      (∀ i : Fin n,
        0 ≤ ∑ l ∈ Finset.univ.erase i, A i l ∧ ∑ l ∈ Finset.univ.erase i, A i l < 1) ∧
      (open scoped Matrix.Norms.Operator in ‖A‖) < 1 ∧
      IsUnit (1 - A) ∧
      A.IsSchurStable := by
  intro A
  obtain ⟨hlow, hgam, -, hdiagK⟩ := isRepairedLP1Feasible_iff_entries.mp hfeas
  have hnonneg : A.IsEntrywiseNonneg := by
    intro i l
    have hci_pos : 0 < externalShare C i := hC.externalShare_pos i
    have hmul := mul_le_mul_of_nonneg_left (hlow i l) hci_pos.le
    have hcancel : externalShare C i * (-structureMatrix C r i l / externalShare C i) =
        -structureMatrix C r i l := mul_div_cancel₀ _ hci_pos.ne'
    rw [hcancel] at hmul
    have hval : A i l = structureMatrix C r i l + externalShare C i * KTilde i l :=
      closedLoopMatrix_apply C r KTilde i l
    linarith
  have hdiagA : ∀ i : Fin n, A i i = 0 := by
    intro i
    change closedLoopMatrix C r KTilde i i = 0
    rw [closedLoopMatrix_diag_apply hC, hdiagK i, mul_zero]
  have hrow_full : ∀ i : Fin n, ∑ l : Fin n, A i l < 1 := by
    intro i
    have hci_pos : 0 < externalShare C i := hC.externalShare_pos i
    have hsumA : (∑ l : Fin n, A i l) =
        (∑ l : Fin n, structureMatrix C r i l) + externalShare C i * ∑ l : Fin n, KTilde i l := by
      calc (∑ l : Fin n, A i l)
          = ∑ l : Fin n, (structureMatrix C r i l + externalShare C i * KTilde i l) :=
              Finset.sum_congr rfl fun l _ ↦ closedLoopMatrix_apply C r KTilde i l
        _ = (∑ l : Fin n, structureMatrix C r i l) +
              ∑ l : Fin n, externalShare C i * KTilde i l := Finset.sum_add_distrib
        _ = (∑ l : Fin n, structureMatrix C r i l) +
              externalShare C i * ∑ l : Fin n, KTilde i l := by rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left (hgam i) hci_pos.le
    rw [lp1Gamma_def, mul_sub, ← mul_assoc, mul_inv_cancel₀ hci_pos.ne', one_mul] at hmul
    have hcε : 0 < externalShare C i * ε := mul_pos hci_pos hε
    linarith
  have herase : ∀ i : Fin n,
      0 ≤ ∑ l ∈ Finset.univ.erase i, A i l ∧ ∑ l ∈ Finset.univ.erase i, A i l < 1 := by
    intro i
    have heq : (∑ l ∈ Finset.univ.erase i, A i l) = ∑ l : Fin n, A i l := by
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ A i l) (Finset.mem_univ i), hdiagA i,
        zero_add]
    exact ⟨Finset.sum_nonneg fun l _ ↦ hnonneg i l, heq.trans_lt (hrow_full i)⟩
  obtain ⟨hnorm, hunit, hschur⟩ :=
    opNorm_lt_one_and_schurStable_of_nonneg_rowSum_lt_one hnonneg hrow_full
  exact ⟨hnonneg, hdiagA, herase, hnorm, hunit, hschur⟩

/-- Corollary of `closedLoopMatrix_properties_of_isRepairedLP1Feasible` for any optimal solution
`IsRepairedLP1Optimal C r ε KTilde`. -/
theorem closedLoopMatrix_properties_of_isRepairedLP1Optimal {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) {r : Orthant n} {ε : ℝ}
    (hε : 0 < ε) {KTilde : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsRepairedLP1Optimal C r ε KTilde) :
    let A := closedLoopMatrix C r KTilde
    A.IsEntrywiseNonneg ∧
      (∀ i : Fin n, A i i = 0) ∧
      (∀ i : Fin n,
        0 ≤ ∑ l ∈ Finset.univ.erase i, A i l ∧ ∑ l ∈ Finset.univ.erase i, A i l < 1) ∧
      (open scoped Matrix.Norms.Operator in ‖A‖) < 1 ∧
      IsUnit (1 - A) ∧
      A.IsSchurStable :=
  closedLoopMatrix_properties_of_isRepairedLP1Feasible hC hε hopt.1

/-- Explicit baseline feasible matrix $\tilde{K}_0 = -\hat{C}^{-1} A^{(r)}$ for repaired `(LP1)`,
which cancels all cross-holding couplings (`closedLoopMatrix C r KTilde = 0`). -/
theorem exists_isRepairedLP1Feasible {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Orthant n) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ KTilde : Matrix (Fin n) (Fin n) ℝ, IsRepairedLP1Feasible C r ε KTilde := by
  let K₀ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i l ↦ -structureMatrix C r i l / externalShare C i
  refine ⟨K₀, isRepairedLP1Feasible_iff_entries.mpr
    ⟨fun i l ↦ le_rfl, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hsum : (∑ l : Fin n, K₀ i l) =
        -(externalShare C i)⁻¹ * ∑ l : Fin n, structureMatrix C r i l := by
      calc (∑ l : Fin n, K₀ i l)
          = ∑ l : Fin n, (-(externalShare C i)⁻¹) * structureMatrix C r i l :=
              Finset.sum_congr rfl fun l _ ↦ by dsimp [K₀]; ring
        _ = -(externalShare C i)⁻¹ * ∑ l : Fin n, structureMatrix C r i l := by
              rw [← Finset.mul_sum]
    rw [hsum, lp1Gamma_def]
    have hinv_ge : 1 ≤ (externalShare C i)⁻¹ :=
      (one_le_inv₀ (hC.externalShare_pos i)).mpr (hC.externalShare_le_one i)
    linarith [hε.2]
  · have hsum : (∑ l : Fin n, K₀ i l) = -lp1Mu C r i := by
      rw [lp1Mu_def]
      calc (∑ l : Fin n, K₀ i l)
          = ∑ l : Fin n, (-(externalShare C i)⁻¹) * structureMatrix C r i l :=
              Finset.sum_congr rfl fun l _ ↦ by dsimp [K₀]; ring
        _ = -((externalShare C i)⁻¹ * ∑ l : Fin n, structureMatrix C r i l) := by
              rw [← Finset.mul_sum, neg_mul]
    linarith [hsum]
  · simp [K₀, structureMatrix_diag_eq_zero hC r i]

/-- **Existence of an optimal feedback gain for repaired `(LP1)`**: for any cross-holding matrix
`C`, orthant `r`, and margin `ε ∈ (0, 1]`, the feasible set of repaired `(LP1)` is nonempty and
compact, so `lp1Objective` attains a global minimum on it. -/
theorem exists_isRepairedLP1Optimal {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Orthant n) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ KTilde : Matrix (Fin n) (Fin n) ℝ, IsRepairedLP1Optimal C r ε KTilde := by
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := {K | IsRepairedLP1Feasible C r ε K}
  obtain ⟨K₀, hK₀⟩ := exists_isRepairedLP1Feasible hC r hε
  have hne : S.Nonempty := ⟨K₀, hK₀⟩
  let L : Fin n → Fin n → ℝ := fun i l ↦ -structureMatrix C r i l / externalShare C i
  let U : Fin n → Fin n → ℝ := fun i l ↦
    lp1Gamma C r ε i - ∑ j ∈ Finset.univ.erase l, L i j
  have hsub_box : S ⊆ {K : Matrix (Fin n) (Fin n) ℝ | ∀ i l, K i l ∈ Set.Icc (L i l) (U i l)} := by
    intro K hK i l
    obtain ⟨hlow, hgam, -, -⟩ := isRepairedLP1Feasible_iff_entries.mp hK
    refine ⟨hlow i l, ?_⟩
    have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ K i j) (Finset.mem_univ l)).symm
    have herase : ∑ j ∈ Finset.univ.erase l, L i j ≤ ∑ j ∈ Finset.univ.erase l, K i j :=
      Finset.sum_le_sum fun j _ ↦ hlow i j
    have hup := hgam i
    dsimp only [U]
    linarith
  have hbox_compact : IsCompact
      {K : Matrix (Fin n) (Fin n) ℝ | ∀ i l, K i l ∈ Set.Icc (L i l) (U i l)} := by
    have hpi : IsCompact (Set.univ.pi fun i : Fin n ↦
        Set.univ.pi fun l : Fin n ↦ Set.Icc (L i l) (U i l)) :=
      isCompact_univ_pi fun i ↦ isCompact_univ_pi fun l ↦ isCompact_Icc
    have heq : (Set.univ.pi fun i : Fin n ↦
        Set.univ.pi fun l : Fin n ↦ Set.Icc (L i l) (U i l)) =
        {K : Matrix (Fin n) (Fin n) ℝ | ∀ i l, K i l ∈ Set.Icc (L i l) (U i l)} := by
      ext K
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
      exact Iff.rfl
    rwa [← heq]
  have hclosed : IsClosed S := by
    have hEq : S =
        (⋂ i : Fin n, ⋂ l : Fin n, {K : Matrix (Fin n) (Fin n) ℝ | L i l ≤ K i l}) ∩
        (⋂ i : Fin n, {K : Matrix (Fin n) (Fin n) ℝ |
          ∑ l : Fin n, K i l ≤ lp1Gamma C r ε i}) ∩
        (⋂ i : Fin n, {K : Matrix (Fin n) (Fin n) ℝ |
          -lp1Mu C r i ≤ ∑ l : Fin n, K i l}) ∩
        (⋂ i : Fin n, {K : Matrix (Fin n) (Fin n) ℝ | K i i = 0}) := by
      ext K
      simp only [S, Set.mem_ofPred_eq, isRepairedLP1Feasible_iff_entries, Set.mem_inter_iff,
        Set.mem_iInter, L]
      tauto
    have hc1 : IsClosed (⋂ i : Fin n, ⋂ l : Fin n,
        {K : Matrix (Fin n) (Fin n) ℝ | L i l ≤ K i l}) :=
      isClosed_iInter fun i ↦ isClosed_iInter fun l ↦ isClosed_le (by fun_prop) (by fun_prop)
    have hc2 : IsClosed (⋂ i : Fin n,
        {K : Matrix (Fin n) (Fin n) ℝ | ∑ l : Fin n, K i l ≤ lp1Gamma C r ε i}) :=
      isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop)
    have hc3 : IsClosed (⋂ i : Fin n,
        {K : Matrix (Fin n) (Fin n) ℝ | -lp1Mu C r i ≤ ∑ l : Fin n, K i l}) :=
      isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop)
    have hc4 : IsClosed (⋂ i : Fin n, {K : Matrix (Fin n) (Fin n) ℝ | K i i = 0}) :=
      isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)
    rw [hEq]
    exact ((hc1.inter hc2).inter hc3).inter hc4
  have hcompact : IsCompact S := hbox_compact.of_isClosed_subset hclosed hsub_box
  have hcont : Continuous (lp1Objective (n := n)) := by
    have h : lp1Objective (n := n) = fun K : Matrix (Fin n) (Fin n) ℝ ↦
        -∑ q : Fin n × Fin n, K q.2 q.1 := rfl
    rw [h]; fun_prop
  obtain ⟨KStar, hKStar_mem, hKStar_min⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  exact ⟨KStar, hKStar_mem, fun K' hK' ↦ isMinOn_iff.mp hKStar_min K' hK'⟩

/-- **Combined feedback-feedforward positive invariance and asymptotic equilibrium convergence**:
for any cross-holding matrix `C`, strictly positive margin vector `ξ`, `0 < ε`, and any feedback
gain `KTilde` feasible for repaired `(LP1)`, starting from any `X₀` with
`signMatrix r *ᵥ X₀ ∈ orthantSet r` under `constFeedforwardControl C vThreshold β r ξ`:
1. `signMatrix r *ᵥ X(t) ∈ orthantSet r` and `0 ≤ X(t)` for every `t : ℕ`;
2. `X(t)` converges as `t → ∞` to the unique closed-loop equilibrium
   `X* = (1 - closedLoopMatrix C r KTilde)⁻¹ *ᵥ (externalDiag C *ᵥ ξ) ≥ 0`. -/
theorem tendsto_closedLoopTrajectory_of_constFeedforward_and_repairedLP1 {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (vThreshold : Fin n → ℝ)
    (β : ℝ) {r : Orthant n} {ξ : Fin n → ℝ} (hξ : ∀ i, 0 < ξ i) {ε : ℝ} (hε : 0 < ε)
    {KTilde : Matrix (Fin n) (Fin n) ℝ} (hfeas : IsRepairedLP1Feasible C r ε KTilde)
    {X₀ : Fin n → ℝ} (hX₀ : signMatrix r *ᵥ X₀ ∈ orthantSet r) :
    let uBar := constFeedforwardControl C vThreshold β r ξ
    let A := closedLoopMatrix C r KTilde
    let b := externalDiag C *ᵥ ξ
    let X := closedLoopTrajectory C vThreshold β r uBar KTilde X₀
    let XStar := (1 - A)⁻¹ *ᵥ b
    (∀ t : ℕ, signMatrix r *ᵥ X t ∈ orthantSet r ∧ 0 ≤ X t) ∧
      0 ≤ XStar ∧
      A *ᵥ XStar + b = XStar ∧
      Tendsto X atTop (𝓝 XStar) := by
  intro uBar A b X XStar
  obtain ⟨hAnonneg, -, -, -, hunit, hschur⟩ :=
    closedLoopMatrix_properties_of_isRepairedLP1Feasible hC hε hfeas
  have hinv := fun t ↦
    closedLoopTrajectory_constFeedforwardControl_invariant hC vThreshold β hξ hAnonneg hX₀ t
  have hstep_b : ∀ t : ℕ, X (t + 1) = A *ᵥ X t + b := by
    intro t
    have hrec := (hinv t).2.2
    rwa [signMatrix_mul_externalDiag_mul_signMatrix] at hrec
  have hmul_inv : (1 - A) * (1 - A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hfixed_sub : (1 - A) *ᵥ XStar = b := by
    dsimp only [XStar]
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hfixed : A *ᵥ XStar + b = XStar := by
    have hsub : XStar - A *ᵥ XStar = b := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hfixed_sub
    ext i
    have hi := congr_fun hsub i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  have herr : ∀ t : ℕ, X t - XStar = (A ^ t) *ᵥ (X₀ - XStar) := by
    intro t
    induction t with
    | zero => simp [X]
    | succ t ih =>
      have hdiff : X (t + 1) - XStar = A *ᵥ (X t - XStar) := by
        calc X (t + 1) - XStar = (A *ᵥ X t + b) - (A *ᵥ XStar + b) :=
              congrArg₂ (· - ·) (hstep_b t) hfixed.symm
          _ = A *ᵥ X t - A *ᵥ XStar := by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
          _ = A *ᵥ (X t - XStar) := (Matrix.mulVec_sub A (X t) XStar).symm
      rw [hdiff, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hpow_zero : Tendsto (fun t : ℕ ↦ (A ^ t) *ᵥ (X₀ - XStar)) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ (X₀ - XStar)) :=
      continuous_id.matrix_mulVec continuous_const
    have hcomp := (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hschur)
    simpa [Function.comp_def, A] using hcomp
  have htendsto : Tendsto X atTop (𝓝 XStar) := by
    have hadd : Tendsto (fun t : ℕ ↦ (A ^ t) *ᵥ (X₀ - XStar) + XStar) atTop (𝓝 (0 + XStar)) :=
      hpow_zero.add tendsto_const_nhds
    rw [zero_add] at hadd
    exact hadd.congr fun t ↦ by rw [← herr t, sub_add_cancel]
  have hXStar_nonneg : 0 ≤ XStar := by
    intro i
    have hlim_i : Tendsto (fun t : ℕ ↦ X t i) atTop (𝓝 (XStar i)) :=
      (tendsto_pi_nhds.mp htendsto) i
    exact ge_of_tendsto hlim_i (Eventually.of_forall fun t ↦ (hinv t).2.1 i)
  exact ⟨fun t ↦ ⟨(hinv t).1, (hinv t).2.1⟩, hXStar_nonneg, hfixed, htendsto⟩

/-- **Counterexample to printed `(LP1)` contraction claim**: on `Fin 2` with cross-holdings
`C 0 1 = 1 / 2`, `C 1 0 = 1 / 10` (`externalShare C = ![9 / 10, 1 / 2]`), healthy orthant
`r = fun _ ↦ true`, and `ε = 1 / 10 > 0`, the matrix `KTilde*` (`k₀₀ = k₁₁ = 0`, `k₁₀ = 1 / 90`,
`k₀₁ = 161 / 90`) is globally optimal for printed `(LP1)` (`IsPrintedLP1Optimal C r ε KTilde*`),
yet `closedLoopMatrix C r KTilde* 0 1 = 251 / 100 > 1`, violating the row-sum contraction bound. -/
theorem counterexample_thm6_printed_lp1_optimal_violates_contraction :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (r : Orthant 2) (ε : ℝ)
      (KTilde : Matrix (Fin 2) (Fin 2) ℝ),
      IsCrossHoldingMatrix C ∧
      0 < ε ∧
      IsPrintedLP1Optimal C r ε KTilde ∧
      1 < closedLoopMatrix C r KTilde 0 1 ∧
      1 < ∑ l ∈ Finset.univ.erase (0 : Fin 2), closedLoopMatrix C r KTilde 0 l := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i l ↦ if i = 0 ∧ l = 1 then (1 / 2 : ℝ) else if i = 1 ∧ l = 0 then 1 / 10 else 0
  let r : Orthant 2 := fun _ ↦ true
  let ε : ℝ := 1 / 10
  let KTilde : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i l ↦
      if i = 0 ∧ l = 1 then (161 / 90 : ℝ) else if i = 1 ∧ l = 0 then 1 / 90 else 0
  have hc0 : externalShare C 0 = 9 / 10 := by
    norm_num [C, externalShare_def, Fin.sum_univ_two]
  have hc1 : externalShare C 1 = 1 / 2 := by
    norm_num [C, externalShare_def, Fin.sum_univ_two]
  have hC : IsCrossHoldingMatrix C := by
    refine ⟨fun i ↦ ?_, fun i l hil ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [C]
    · fin_cases i <;> fin_cases l <;> simp_all [C] <;> norm_num
    · fin_cases i
      · simp only [Fin.zero_eta]; linarith [hc0]
      · simp only [Fin.mk_one]; linarith [hc1]
  have ha00 : structureMatrix C r 0 0 = 0 := structureMatrix_diag_eq_zero hC r 0
  have ha11 : structureMatrix C r 1 1 = 0 := structureMatrix_diag_eq_zero hC r 1
  have ha01 : structureMatrix C r 0 1 = 9 / 10 := by
    rw [structureMatrix_apply hC, hc0, hc1]; simp [C, r, signDiag_def]
  have ha10 : structureMatrix C r 1 0 = 1 / 18 := by
    rw [structureMatrix_apply hC, hc1, hc0]; simp [C, r, signDiag_def]; norm_num
  have hgam0 : lp1Gamma C r ε 0 = 1 / 90 := by
    rw [lp1Gamma_def, hc0, Fin.sum_univ_two, ha00, ha01]; norm_num [ε]
  have hgam1 : lp1Gamma C r ε 1 = 161 / 90 := by
    rw [lp1Gamma_def, hc1, Fin.sum_univ_two, ha10, ha11]; norm_num [ε]
  have hmu0 : lp1Mu C r 0 = 1 := by
    rw [lp1Mu_def, hc0, Fin.sum_univ_two, ha00, ha01]; norm_num
  have hmu1 : lp1Mu C r 1 = 1 / 9 := by
    rw [lp1Mu_def, hc1, Fin.sum_univ_two, ha10, ha11]; norm_num
  have hfeas : IsPrintedLP1Feasible C r ε KTilde := by
    rw [isPrintedLP1Feasible_iff]
    refine ⟨fun ⟨l, i⟩ ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases l <;> fin_cases i <;>
        simp [Matrix.vec, printedLP1Delta_apply, KTilde, ha00, ha01, ha10, ha11, hc0, hc1] <;>
        norm_num
    · fin_cases i <;> rw [printedLP1ColVec_dotProduct_vec, Fin.sum_univ_two]
      · simp only [Fin.zero_eta, hgam0, KTilde]; norm_num
      · simp only [Fin.mk_one, hgam1, KTilde]; norm_num
    · fin_cases i <;> rw [printedLP1ColVec_dotProduct_vec, Fin.sum_univ_two]
      · simp only [Fin.zero_eta, hmu0, KTilde]; norm_num
      · simp only [Fin.mk_one, hmu1, KTilde]; norm_num
    · fin_cases i <;> simp [KTilde]
  have hobj_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      lp1Objective M = -(printedLP1ColVec 0 ⬝ᵥ M.vec + printedLP1ColVec 1 ⬝ᵥ M.vec) := by
    intro M
    rw [lp1Objective_def, printedLP1ColVec_dotProduct_vec, printedLP1ColVec_dotProduct_vec,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Matrix.vec]
  have hopt : IsPrintedLP1Optimal C r ε KTilde := by
    refine ⟨hfeas, fun K' hK' ↦ ?_⟩
    obtain ⟨-, hK'gam, -, -⟩ := isPrintedLP1Feasible_iff.mp hK'
    have hc0_le := hK'gam 0
    have hc1_le := hK'gam 1
    have hK_col0 : printedLP1ColVec 0 ⬝ᵥ KTilde.vec = lp1Gamma C r ε 0 := by
      rw [printedLP1ColVec_dotProduct_vec, Fin.sum_univ_two, hgam0]; simp [KTilde]
    have hK_col1 : printedLP1ColVec 1 ⬝ᵥ KTilde.vec = lp1Gamma C r ε 1 := by
      rw [printedLP1ColVec_dotProduct_vec, Fin.sum_univ_two, hgam1]; simp [KTilde]
    rw [hobj_eq KTilde, hobj_eq K', hK_col0, hK_col1]
    linarith
  have hA01 : closedLoopMatrix C r KTilde 0 1 = 251 / 100 := by
    rw [closedLoopMatrix_apply, ha01, hc0]; simp [KTilde]; norm_num
  have herase0 : (∑ l ∈ Finset.univ.erase (0 : Fin 2), closedLoopMatrix C r KTilde 0 l) =
      closedLoopMatrix C r KTilde 0 1 := by
    have hset : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [hset, Finset.sum_singleton]
  exact ⟨C, r, ε, KTilde, hC, by norm_num [ε], hopt, by linarith [hA01],
    by rw [herase0]; linarith [hA01]⟩

/-- **Counterexample to printed `(LP1)` entrywise nonnegativity**: on `Fin 3`, because
`printedLP1Delta` divides $a^{(r)}_{01}$ by the column external share $\hat{c}_{11}$ rather than
the row external share $\hat{c}_{00}$, there exist a cross-holding matrix `C` and a feasible
`KTilde` (`IsPrintedLP1Feasible C r ε KTilde`) for which `closedLoopMatrix C r KTilde 0 1 < 0`. -/
theorem counterexample_thm6_printed_lp1_neg_entry :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (r : Orthant 3) (ε : ℝ)
      (KTilde : Matrix (Fin 3) (Fin 3) ℝ),
      IsCrossHoldingMatrix C ∧
      0 < ε ∧
      IsPrintedLP1Feasible C r ε KTilde ∧
      closedLoopMatrix C r KTilde 0 1 < 0 := by
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i l ↦
      if i = 0 ∧ l = 1 then (1 / 2 : ℝ) else if i = 1 ∧ l = 0 then 1 / 10 else 0
  let r : Orthant 3 := fun _ ↦ true
  let ε : ℝ := 1 / 10
  let KTilde : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i l ↦
      if i = 0 ∧ l = 1 then (-9 / 5 : ℝ) else if i = 2 ∧ l = 1 then 9 / 5 else 0
  have hc0 : externalShare C 0 = 9 / 10 := by
    norm_num [C, externalShare_def, Fin.sum_univ_three]
  have hc1 : externalShare C 1 = 1 / 2 := by
    norm_num [C, externalShare_def, Fin.sum_univ_three]
  have hc2 : externalShare C 2 = 1 := by
    norm_num [C, externalShare_def, Fin.sum_univ_three]
  have hC : IsCrossHoldingMatrix C := by
    refine ⟨fun i ↦ ?_, fun i l hil ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [C]
    · fin_cases i <;> fin_cases l <;> simp_all [C] <;> norm_num
    · fin_cases i
      · simp only [Fin.zero_eta]; linarith [hc0]
      · simp only [Fin.mk_one]; linarith [hc1]
      · simp only [Fin.reduceFinMk]; linarith [hc2]
  have ha01 : structureMatrix C r 0 1 = 9 / 10 := by
    rw [structureMatrix_apply hC, hc0, hc1]; simp [C, r, signDiag_def]
  have ha10 : structureMatrix C r 1 0 = 1 / 18 := by
    rw [structureMatrix_apply hC, hc1, hc0]; simp [C, r, signDiag_def]; norm_num
  have ha00 : structureMatrix C r 0 0 = 0 := structureMatrix_diag_eq_zero hC r 0
  have ha11 : structureMatrix C r 1 1 = 0 := structureMatrix_diag_eq_zero hC r 1
  have ha22 : structureMatrix C r 2 2 = 0 := structureMatrix_diag_eq_zero hC r 2
  have ha02 : structureMatrix C r 0 2 = 0 := by rw [structureMatrix_apply hC]; simp [C]
  have ha12 : structureMatrix C r 1 2 = 0 := by rw [structureMatrix_apply hC]; simp [C]
  have ha20 : structureMatrix C r 2 0 = 0 := by rw [structureMatrix_apply hC]; simp [C]
  have ha21 : structureMatrix C r 2 1 = 0 := by rw [structureMatrix_apply hC]; simp [C]
  have hgam0 : lp1Gamma C r ε 0 = 1 / 90 := by
    rw [lp1Gamma_def, hc0, Fin.sum_univ_three, ha00, ha01, ha02]; norm_num [ε]
  have hgam1 : lp1Gamma C r ε 1 = 161 / 90 := by
    rw [lp1Gamma_def, hc1, Fin.sum_univ_three, ha10, ha11, ha12]; norm_num [ε]
  have hgam2 : lp1Gamma C r ε 2 = 9 / 10 := by
    rw [lp1Gamma_def, hc2, Fin.sum_univ_three, ha20, ha21, ha22]; norm_num [ε]
  have hmu0 : lp1Mu C r 0 = 1 := by
    rw [lp1Mu_def, hc0, Fin.sum_univ_three, ha00, ha01, ha02]; norm_num
  have hmu1 : lp1Mu C r 1 = 1 / 9 := by
    rw [lp1Mu_def, hc1, Fin.sum_univ_three, ha10, ha11, ha12]; norm_num
  have hmu2 : lp1Mu C r 2 = 0 := by
    rw [lp1Mu_def, hc2, Fin.sum_univ_three, ha20, ha21, ha22]; norm_num
  have hfeas : IsPrintedLP1Feasible C r ε KTilde := by
    rw [isPrintedLP1Feasible_iff]
    refine ⟨fun ⟨l, i⟩ ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases l <;> fin_cases i <;>
        simp [Matrix.vec, printedLP1Delta_apply, KTilde,
          ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, hc0, hc1, hc2] <;>
        norm_num
    · fin_cases i <;> rw [printedLP1ColVec_dotProduct_vec, Fin.sum_univ_three]
      · simp only [Fin.zero_eta, hgam0, KTilde]; norm_num
      · simp only [Fin.mk_one, hgam1, KTilde]; norm_num
      · simp only [Fin.reduceFinMk, hgam2, KTilde]; norm_num
    · fin_cases i <;> rw [printedLP1ColVec_dotProduct_vec, Fin.sum_univ_three]
      · simp only [Fin.zero_eta, hmu0, KTilde]; norm_num
      · simp only [Fin.mk_one, hmu1, KTilde]; norm_num
      · simp only [Fin.reduceFinMk, hmu2, KTilde]; norm_num
    · fin_cases i <;> simp [KTilde]
  have hneg : closedLoopMatrix C r KTilde 0 1 < 0 := by
    rw [closedLoopMatrix_apply, ha01, hc0]
    have hK01 : KTilde 0 1 = -9 / 5 := by simp [KTilde]
    rw [hK01]; norm_num
  exact ⟨C, r, ε, KTilde, hC, by norm_num [ε], hfeas, hneg⟩

/-! ### 2. Investment-choice linear programming `(LP2)` and bipartite network flow -/

/-- Nonnegative clipped external-investment demand $\max(0, \underline{u}^{(r)}_i + (K^{(r)} X)_i)$
for company `i`, imposing `u_i^{(1)} + u_i^{(2)} = 0` whenever the unclipped control law is
negative (such as for failed companies with negative control demand). -/
def clippedControlDemand {n : ℕ} (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max 0 (controlSignal uBar K X i)

theorem clippedControlDemand_def {n : ℕ} (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) :
    clippedControlDemand uBar K X = fun i ↦ max 0 (controlSignal uBar K X i) := rfl

@[simp, grind =]
theorem clippedControlDemand_apply {n : ℕ} (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (i : Fin n) :
    clippedControlDemand uBar K X i = max 0 (controlSignal uBar K X i) := rfl

/-- `clippedControlDemand` is coordinatewise nonnegative. -/
theorem clippedControlDemand_nonneg {n : ℕ} (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (i : Fin n) :
    0 ≤ clippedControlDemand uBar K X i :=
  le_max_left 0 _

/-- When `controlSignal uBar K X i ≤ 0`, `clippedControlDemand` sets the demand to `0`. -/
theorem clippedControlDemand_eq_zero_of_nonpos {n : ℕ} (uBar : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) {i : Fin n}
    (hnonpos : controlSignal uBar K X i ≤ 0) :
    clippedControlDemand uBar K X i = 0 :=
  max_eq_left hnonpos

/-- When `0 ≤ controlSignal uBar K X i`, `clippedControlDemand` preserves
`controlSignal uBar K X i`. -/
theorem clippedControlDemand_eq_self_of_nonneg {n : ℕ} (uBar : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) {i : Fin n}
    (hnonneg : 0 ≤ controlSignal uBar K X i) :
    clippedControlDemand uBar K X i = controlSignal uBar K X i :=
  max_eq_right hnonneg

/-- Orthant-aware demand clipping for `(LP2)` (Subsection 4.4 items (i)-(ii)): sets failed
companies (`i ∉ posIndexSet r`, i.e., `i ∈ negIndexSet r`) unconditionally to `0`, and clips
negative control demands for healthy companies (`i ∈ posIndexSet r`) to `0`. -/
def orthantClippedControlDemand {n : ℕ} (r : Orthant n) (uBar : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ posIndexSet r then max 0 (controlSignal uBar K X i) else 0

theorem orthantClippedControlDemand_def {n : ℕ} (r : Orthant n) (uBar : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) :
    orthantClippedControlDemand r uBar K X =
      fun i ↦ if i ∈ posIndexSet r then max 0 (controlSignal uBar K X i) else 0 := rfl

@[simp, grind =]
theorem orthantClippedControlDemand_apply {n : ℕ} (r : Orthant n) (uBar : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) (i : Fin n) :
    orthantClippedControlDemand r uBar K X i =
      if i ∈ posIndexSet r then max 0 (controlSignal uBar K X i) else 0 := rfl

/-- `orthantClippedControlDemand` is coordinatewise nonnegative. -/
theorem orthantClippedControlDemand_nonneg {n : ℕ} (r : Orthant n) (uBar : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) (i : Fin n) :
    0 ≤ orthantClippedControlDemand r uBar K X i := by
  by_cases hi : i ∈ posIndexSet r <;> simp [hi]

/-- Under Subsection 4.4(i), a failed company `i ∈ negIndexSet r` always receives zero external
investment demand in `orthantClippedControlDemand`. -/
theorem orthantClippedControlDemand_of_mem_negIndexSet {n : ℕ} {r : Orthant n} (uBar : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) {i : Fin n} (hi : i ∈ negIndexSet r) :
    orthantClippedControlDemand r uBar K X i = 0 := by
  simp [notMem_posIndexSet_iff.mpr hi]

/-- Under Subsection 4.4(ii), a healthy company `i ∈ posIndexSet r` with nonpositive control
demand receives zero demand in `orthantClippedControlDemand`. -/
theorem orthantClippedControlDemand_of_mem_posIndexSet_of_nonpos {n : ℕ} {r : Orthant n}
    (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) {i : Fin n}
    (hi : i ∈ posIndexSet r) (hnonpos : controlSignal uBar K X i ≤ 0) :
    orthantClippedControlDemand r uBar K X i = 0 := by
  simp only [orthantClippedControlDemand_apply, hi, ↓reduceIte, max_eq_left hnonpos]

/-- For a healthy company `i ∈ posIndexSet r` with nonnegative control demand,
`orthantClippedControlDemand` preserves `controlSignal uBar K X i`. -/
theorem orthantClippedControlDemand_of_mem_posIndexSet_of_nonneg {n : ℕ} {r : Orthant n}
    (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) {i : Fin n}
    (hi : i ∈ posIndexSet r) (hnonneg : 0 ≤ controlSignal uBar K X i) :
    orthantClippedControlDemand r uBar K X i = controlSignal uBar K X i := by
  simp only [orthantClippedControlDemand_apply, hi, ↓reduceIte, max_eq_right hnonneg]

/-- On healthy companies `i ∈ posIndexSet r`, `orthantClippedControlDemand` coincides with
`clippedControlDemand`. -/
theorem orthantClippedControlDemand_eq_clippedControlDemand_of_mem_posIndexSet {n : ℕ}
    {r : Orthant n} (uBar : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ)
    {i : Fin n} (hi : i ∈ posIndexSet r) :
    orthantClippedControlDemand r uBar K X i = clippedControlDemand uBar K X i := by
  simp [hi]

/-- Asset-capacity selector vector $e_l \otimes \mathbf{1}_n$ on `Fin m × Fin n` selecting column
`l` (`q.1 = l`) of `D.vec` for primitive asset `l : Fin m`. -/
def lp2AssetCapVec {n m : ℕ} (l : Fin m) : Fin m × Fin n → ℝ :=
  fun q ↦ if q.1 = l then 1 else 0

theorem lp2AssetCapVec_def {n m : ℕ} (l : Fin m) :
    lp2AssetCapVec (n := n) l = fun q ↦ if q.1 = l then 1 else 0 := rfl

@[simp, grind =]
theorem lp2AssetCapVec_apply {n m : ℕ} (l : Fin m) (q : Fin m × Fin n) :
    lp2AssetCapVec (n := n) l q = if q.1 = l then 1 else 0 := rfl

/-- Company share-budget selector vector $\tilde{\mathbf{e}}_i := \mathbf{1}_m \otimes e_i$ on
`Fin m × Fin n` selecting row `i` (`q.2 = i`) of `D.vec` for company `i : Fin n`. -/
def lp2CompanyShareCapVec {n m : ℕ} (i : Fin n) : Fin m × Fin n → ℝ :=
  fun q ↦ if q.2 = i then 1 else 0

theorem lp2CompanyShareCapVec_def {n m : ℕ} (i : Fin n) :
    lp2CompanyShareCapVec (m := m) i = fun q ↦ if q.2 = i then 1 else 0 := rfl

@[simp, grind =]
theorem lp2CompanyShareCapVec_apply {n m : ℕ} (i : Fin n) (q : Fin m × Fin n) :
    lp2CompanyShareCapVec (m := m) i q = if q.2 = i then 1 else 0 := rfl

/-- Company-budget price-weighted selector vector $\theta_i$ on `Fin m × Fin n` selecting row `i`
(`q.2 = i`) weighted by asset prices `p q.1`. -/
def lp2CompanyBudgetVec {n m : ℕ} (p : Fin m → ℝ) (i : Fin n) : Fin m × Fin n → ℝ :=
  fun q ↦ if q.2 = i then p q.1 else 0

theorem lp2CompanyBudgetVec_def {n m : ℕ} (p : Fin m → ℝ) (i : Fin n) :
    lp2CompanyBudgetVec p i = fun q ↦ if q.2 = i then p q.1 else 0 := rfl

@[simp, grind =]
theorem lp2CompanyBudgetVec_apply {n m : ℕ} (p : Fin m → ℝ) (i : Fin n) (q : Fin m × Fin n) :
    lp2CompanyBudgetVec p i q = if q.2 = i then p q.1 else 0 := rfl

/-- Linear objective $-\mathbf{1}_{nm}^T \mathrm{vec}(D) = -\sum_q D.\mathrm{vec}\,q$ minimized
by `(LP2)`. -/
def lp2Objective {n m : ℕ} (D : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  -∑ q : Fin m × Fin n, D.vec q

theorem lp2Objective_def {n m : ℕ} (D : Matrix (Fin n) (Fin m) ℝ) :
    lp2Objective D = -∑ q : Fin m × Fin n, D.vec q := rfl

/-- Feasibility of an asset-share matrix `D : Matrix (Fin n) (Fin m) ℝ` for `(LP2)`
(`\label{LP:Dp1}`–`\label{LP:Dp4}`):
- company investment demand matching `θ_i^T vec(D) = u_i`,
- company total share cap `(\tilde{e}_i)^T vec(D) ≤ 1` (at most 100% investment per company),
- nonnegativity `0 ≤ vec(D)`,
- per-asset total share cap `(e_l ⊗ 1_n)^T vec(D) ≤ 1`. -/
def IsLP2Feasible {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i : Fin n, lp2CompanyBudgetVec p i ⬝ᵥ D.vec = u i) ∧
    (∀ i : Fin n, lp2CompanyShareCapVec (m := m) i ⬝ᵥ D.vec ≤ 1) ∧
    (∀ q : Fin m × Fin n, 0 ≤ D.vec q) ∧
    (∀ l : Fin m, lp2AssetCapVec (n := n) l ⬝ᵥ D.vec ≤ 1)

theorem isLP2Feasible_def {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) :
    IsLP2Feasible p u D ↔
      (∀ i : Fin n, lp2CompanyBudgetVec p i ⬝ᵥ D.vec = u i) ∧
        (∀ i : Fin n, lp2CompanyShareCapVec (m := m) i ⬝ᵥ D.vec ≤ 1) ∧
        (∀ q : Fin m × Fin n, 0 ≤ D.vec q) ∧
        (∀ l : Fin m, lp2AssetCapVec (n := n) l ⬝ᵥ D.vec ≤ 1) := Iff.rfl

@[simp, grind =]
theorem isLP2Feasible_iff {n m : ℕ} {p : Fin m → ℝ} {u : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin m) ℝ} :
    IsLP2Feasible p u D ↔
      (∀ i : Fin n, lp2CompanyBudgetVec p i ⬝ᵥ D.vec = u i) ∧
        (∀ i : Fin n, lp2CompanyShareCapVec (m := m) i ⬝ᵥ D.vec ≤ 1) ∧
        (∀ q : Fin m × Fin n, 0 ≤ D.vec q) ∧
        (∀ l : Fin m, lp2AssetCapVec (n := n) l ⬝ᵥ D.vec ≤ 1) := Iff.rfl

/-- Optimality of `D` for `(LP2)` minimizing `lp2Objective` over `IsLP2Feasible p u`. -/
def IsLP2Optimal {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsLP2Feasible p u D ∧
    ∀ D' : Matrix (Fin n) (Fin m) ℝ, IsLP2Feasible p u D' → lp2Objective D ≤ lp2Objective D'

theorem isLP2Optimal_def {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) :
    IsLP2Optimal p u D ↔
      IsLP2Feasible p u D ∧
        ∀ D' : Matrix (Fin n) (Fin m) ℝ,
          IsLP2Feasible p u D' → lp2Objective D ≤ lp2Objective D' := Iff.rfl

@[simp, grind =]
theorem isLP2Optimal_iff {n m : ℕ} {p : Fin m → ℝ} {u : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin m) ℝ} :
    IsLP2Optimal p u D ↔
      IsLP2Feasible p u D ∧
        ∀ D' : Matrix (Fin n) (Fin m) ℝ,
          IsLP2Feasible p u D' → lp2Objective D ≤ lp2Objective D' := Iff.rfl

private lemma lp2CompanyBudgetVec_dotProduct_vec {n m : ℕ} (p : Fin m → ℝ) (i : Fin n)
    (D : Matrix (Fin n) (Fin m) ℝ) :
    lp2CompanyBudgetVec p i ⬝ᵥ D.vec = (D *ᵥ p) i := by
  rw [dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [Matrix.vec, mul_comm]

private lemma lp2CompanyShareCapVec_dotProduct_vec {n m : ℕ} (i : Fin n)
    (D : Matrix (Fin n) (Fin m) ℝ) :
    lp2CompanyShareCapVec (m := m) i ⬝ᵥ D.vec = ∑ l : Fin m, D i l := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [Matrix.vec]

private lemma lp2AssetCapVec_dotProduct_vec {n m : ℕ} (l : Fin m)
    (D : Matrix (Fin n) (Fin m) ℝ) :
    lp2AssetCapVec (n := n) l ⬝ᵥ D.vec = ∑ i : Fin n, D i l := by
  simp [dotProduct, Fintype.sum_prod_type, Matrix.vec]

/-- **Equivalence between vectorized `(LP2)` feasibility and bipartite network-flow constraints**:
`IsLP2Feasible p u D` holds if and only if `D *ᵥ p = u` (company inflow equals investment demand),
`∀ i, ∑ l, D i l ≤ 1` (each company's total share allocation does not exceed `1`),
`D.IsEntrywiseNonneg` (nonnegative edge shares), and `∀ l, ∑ i, D i l ≤ 1` (each asset's allocated
shares do not exceed `1`). -/
theorem isLP2Feasible_iff_networkFlow {n m : ℕ} {p : Fin m → ℝ} {u : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin m) ℝ} :
    IsLP2Feasible p u D ↔
      D *ᵥ p = u ∧ (∀ i : Fin n, ∑ l : Fin m, D i l ≤ 1) ∧ D.IsEntrywiseNonneg ∧
        ∀ l : Fin m, ∑ i : Fin n, D i l ≤ 1 := by
  rw [isLP2Feasible_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [funext_iff]
    exact forall_congr' fun i ↦ by rw [lp2CompanyBudgetVec_dotProduct_vec]
  · exact forall_congr' fun i ↦ by rw [lp2CompanyShareCapVec_dotProduct_vec]
  · exact ⟨fun h i l ↦ h (l, i), fun h ⟨l, i⟩ ↦ h i l⟩
  · exact forall_congr' fun l ↦ by rw [lp2AssetCapVec_dotProduct_vec]

/-- For strictly positive asset prices `p l > 0`, the unit share-sum cap `∑ i, D i l ≤ 1` is
equivalent to the monetary outflow capacity constraint `∑ i, p l * D i l ≤ p l` of the bipartite
network-flow graph. -/
theorem sum_col_le_one_iff_sum_price_mul_le {n m : ℕ} {p : Fin m → ℝ}
    {D : Matrix (Fin n) (Fin m) ℝ} {l : Fin m} (hp : 0 < p l) :
    (∑ i : Fin n, D i l ≤ 1) ↔ ∑ i : Fin n, p l * D i l ≤ p l := by
  rw [← Finset.mul_sum]
  exact ⟨fun h ↦ by simpa using mul_le_mul_of_nonneg_left h hp.le,
    fun h ↦ le_of_mul_le_mul_left (by simpa using h) hp⟩

/-- Necessary aggregate market-capitalization condition: if `p ≥ 0` and `IsLP2Feasible p u D`, then
the total control demand `∑ i, u i` cannot exceed total available external asset value `∑ l, p l`
(and every company demand `u i` is nonnegative). -/
theorem sum_demand_le_sum_prices_of_isLP2Feasible {n m : ℕ} {p : Fin m → ℝ} {u : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin m) ℝ} (hp : ∀ l, 0 ≤ p l) (hfeas : IsLP2Feasible p u D) :
    (∀ i : Fin n, 0 ≤ u i) ∧ ∑ i : Fin n, u i ≤ ∑ l : Fin m, p l := by
  obtain ⟨hDp, -, hnonneg, hcap⟩ := isLP2Feasible_iff_networkFlow.mp hfeas
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [← hDp]
    exact hnonneg.mulVec_nonneg hp i
  · calc ∑ i : Fin n, u i
        = ∑ i : Fin n, ∑ l : Fin m, D i l * p l := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← hDp, Matrix.mulVec, dotProduct]
      _ = ∑ l : Fin m, (∑ i : Fin n, D i l) * p l := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ l : Fin m, 1 * p l :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hcap l) (hp l)
      _ = ∑ l : Fin m, p l := by simp

/-- Whenever a feasible allocation exists for `(LP2)`, the feasible set `{D | IsLP2Feasible p u D}`
is a nonempty compact subset of `[0, 1]^{n × m}`, so an optimal allocation `IsLP2Optimal p u D*`
exists. -/
theorem exists_isLP2Optimal_of_exists_feasible {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → ℝ)
    (hfeas : ∃ D : Matrix (Fin n) (Fin m) ℝ, IsLP2Feasible p u D) :
    ∃ DStar : Matrix (Fin n) (Fin m) ℝ, IsLP2Optimal p u DStar := by
  let S : Set (Matrix (Fin n) (Fin m) ℝ) := {D | IsLP2Feasible p u D}
  have hsub_box : S ⊆ {D : Matrix (Fin n) (Fin m) ℝ | ∀ i l, D i l ∈ Set.Icc (0 : ℝ) 1} := by
    intro D hD i l
    obtain ⟨-, -, hnonneg, hcap⟩ := isLP2Feasible_iff_networkFlow.mp hD
    refine ⟨hnonneg i l, ?_⟩
    have hle : D i l ≤ ∑ k : Fin n, D k l :=
      Finset.single_le_sum (fun k _ ↦ hnonneg k l) (Finset.mem_univ i)
    exact hle.trans (hcap l)
  have hbox_compact : IsCompact
      {D : Matrix (Fin n) (Fin m) ℝ | ∀ i l, D i l ∈ Set.Icc (0 : ℝ) 1} := by
    have hpi : IsCompact (Set.univ.pi fun _ : Fin n ↦
        Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have heq : (Set.univ.pi fun _ : Fin n ↦
        Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) =
        {D : Matrix (Fin n) (Fin m) ℝ | ∀ i l, D i l ∈ Set.Icc (0 : ℝ) 1} := by
      ext D
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
      exact Iff.rfl
    rwa [← heq]
  have hclosed : IsClosed S := by
    have hEq : S =
        (⋂ i : Fin n, {D : Matrix (Fin n) (Fin m) ℝ | ∑ l : Fin m, D i l * p l = u i}) ∩
        (⋂ i : Fin n, {D : Matrix (Fin n) (Fin m) ℝ | ∑ l : Fin m, D i l ≤ 1}) ∩
        (⋂ i : Fin n, ⋂ l : Fin m, {D : Matrix (Fin n) (Fin m) ℝ | 0 ≤ D i l}) ∩
        (⋂ l : Fin m, {D : Matrix (Fin n) (Fin m) ℝ | ∑ i : Fin n, D i l ≤ 1}) := by
      ext D
      simp only [S, Set.mem_ofPred_eq, isLP2Feasible_iff_networkFlow, funext_iff, Matrix.mulVec,
        dotProduct, Matrix.isEntrywiseNonneg_iff, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    have hc1 : IsClosed
        (⋂ i : Fin n, {D : Matrix (Fin n) (Fin m) ℝ | ∑ l : Fin m, D i l * p l = u i}) :=
      isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)
    have hc2 : IsClosed
        (⋂ i : Fin n, {D : Matrix (Fin n) (Fin m) ℝ | ∑ l : Fin m, D i l ≤ 1}) :=
      isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop)
    have hc3 : IsClosed
        (⋂ i : Fin n, ⋂ l : Fin m, {D : Matrix (Fin n) (Fin m) ℝ | 0 ≤ D i l}) :=
      isClosed_iInter fun i ↦ isClosed_iInter fun l ↦ isClosed_le (by fun_prop) (by fun_prop)
    have hc4 : IsClosed
        (⋂ l : Fin m, {D : Matrix (Fin n) (Fin m) ℝ | ∑ i : Fin n, D i l ≤ 1}) :=
      isClosed_iInter fun l ↦ isClosed_le (by fun_prop) (by fun_prop)
    rw [hEq]
    exact ((hc1.inter hc2).inter hc3).inter hc4
  have hcompact : IsCompact S := hbox_compact.of_isClosed_subset hclosed hsub_box
  have hcont : Continuous (lp2Objective (n := n) (m := m)) := by
    have h : lp2Objective (n := n) (m := m) = fun D : Matrix (Fin n) (Fin m) ℝ ↦
        -∑ q : Fin m × Fin n, D q.2 q.1 := by
      ext D; simp [lp2Objective_def, Matrix.vec]
    rw [h]; fun_prop
  obtain ⟨DStar, hDStar_mem, hDStar_min⟩ := hcompact.exists_isMinOn hfeas hcont.continuousOn
  exact ⟨DStar, hDStar_mem, fun D' hD' ↦ isMinOn_iff.mp hDStar_min D' hD'⟩

/-- Canonical diagonal investment-choice matrix $D = \mathrm{diag}(u_1 / p_1, \ldots, u_n / p_n)$
when each company `i` is matched to a dedicated primitive asset `i` (`m = n`). -/
noncomputable def diagonalInvestmentChoices {n : ℕ} (p u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ u i / p i

theorem diagonalInvestmentChoices_def {n : ℕ} (p u : Fin n → ℝ) :
    diagonalInvestmentChoices p u = Matrix.diagonal fun i ↦ u i / p i := rfl

/-- When `m = n`, asset prices `p i > 0`, and `0 ≤ u i ≤ p i` for every `i`, the diagonal matrix
`diagonalInvestmentChoices p u` is entrywise nonnegative and feasible for `(LP2)`. -/
theorem isLP2Feasible_diagonalInvestmentChoices {n : ℕ} {p u : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hu_nonneg : ∀ i, 0 ≤ u i) (hu_le : ∀ i, u i ≤ p i) :
    IsLP2Feasible p u (diagonalInvestmentChoices p u) ∧
      (diagonalInvestmentChoices p u).IsEntrywiseNonneg := by
  have hnonneg : (diagonalInvestmentChoices p u).IsEntrywiseNonneg := by
    intro i l
    rw [diagonalInvestmentChoices_def]
    by_cases hil : i = l
    · subst hil; simp [div_nonneg (hu_nonneg i) (hp i).le]
    · simp [Matrix.diagonal_apply_ne _ hil]
  have hrow : ∀ i : Fin n, ∑ l : Fin n, diagonalInvestmentChoices p u i l ≤ 1 := by
    intro i
    rw [diagonalInvestmentChoices_def,
      Finset.sum_eq_single i (fun l _ hil ↦ Matrix.diagonal_apply_ne _ hil.symm) (by simp),
      Matrix.diagonal_apply_eq]
    exact (div_le_one (hp i)).mpr (hu_le i)
  have hcol : ∀ l : Fin n, ∑ i : Fin n, diagonalInvestmentChoices p u i l ≤ 1 := by
    intro l
    rw [diagonalInvestmentChoices_def,
      Finset.sum_eq_single l (fun i _ hil ↦ Matrix.diagonal_apply_ne _ hil) (by simp),
      Matrix.diagonal_apply_eq]
    exact (div_le_one (hp l)).mpr (hu_le l)
  have hDp : diagonalInvestmentChoices p u *ᵥ p = u := by
    ext i
    rw [diagonalInvestmentChoices_def, Matrix.mulVec_diagonal, div_mul_cancel₀ _ (hp i).ne']
  exact ⟨isLP2Feasible_iff_networkFlow.mpr ⟨hDp, hrow, hnonneg, hcol⟩, hnonneg⟩

/-- Sufficient condition for existence of an `(LP2)`-optimal investment-choice matrix when `m = n`:
if `0 < p i` and `0 ≤ u i ≤ p i` for all `i`, then an optimal allocation `IsLP2Optimal p u D*`
exists. -/
theorem exists_isLP2Optimal_of_demand_le_price {n : ℕ} {p u : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hu_nonneg : ∀ i, 0 ≤ u i) (hu_le : ∀ i, u i ≤ p i) :
    ∃ DStar : Matrix (Fin n) (Fin n) ℝ, IsLP2Optimal p u DStar :=
  exists_isLP2Optimal_of_exists_feasible p u
    ⟨diagonalInvestmentChoices p u,
      (isLP2Feasible_diagonalInvestmentChoices hp hu_nonneg hu_le).1⟩

end FinancialNetwork

end Papers.arxiv_2305_00838
