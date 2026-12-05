module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Yolanda Hinojosa, Victor
   Zavala, "The Waste-to-Biomethane Logistic Problem: A mathematical optimization approach",
   arXiv:2312.01995, https://arxiv.org/abs/2312.01995. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Waste-to-Biomethane Logistic Problem: MILP Model $(W2BLP)_0$

This module formalizes the mixed-integer linear programming (MILP) formulation $(W2BLP)_0$ for the
Waste-to-Biomethane Logistic Problem (Section 3 of Víctor Blanco, Yolanda Hinojosa, and Victor
Zavala, *The Waste-to-Biomethane Logistic Problem: A mathematical optimization approach*,
`arXiv:2312.01995`), together with multi-stage flow conservation identities and implied valid
inequalities.

The supply chain coordinates six finite sets of sites: waste sources (`N`), candidate
pre-treatment plants (`P₁`), candidate anaerobic digestion plants (`P₂`), candidate biomethane
liquefaction plants (`P₃`), gas pipeline network injection points (`I`), and external
customers (`C`).

## Main declarations

- `LogisticsNetwork`: problem parameters, conversion yields, demand/fertilizer shares, set-up
  costs, installation budget, and transportation costs, together with standing parameter bounds.
- `FullPlan`: binary facility/pipeline siting variables (`y₁`, `y₂`, `y₃`, `z`, `t`) and
  nonnegative continuous product flows (`x₁`, `x₂`, `x₃`, `xI`, `xN`, `xC`) for $(W2BLP)_0$.
- `LogisticsNetwork.totalWaste`, `LogisticsNetwork.setupCost`, `LogisticsNetwork.transportCost`:
  total waste supply, total facility and pipeline installation cost, and total transportation
  cost objective.
- `LogisticsNetwork.IsFeasible`, `LogisticsNetwork.IsOptimal`: full constraint system and
  global optimality predicate for $(W2BLP)_0$.
- `LogisticsNetwork.IsFeasible.total_dow_eq`,
  `LogisticsNetwork.IsFeasible.total_biomethane_eq`,
  `LogisticsNetwork.IsFeasible.total_fertilizer_eq`,
  `LogisticsNetwork.IsFeasible.total_lng_eq`: stage-to-stage flow conservation identities.
- `LogisticsNetwork.IsFeasible.gpn_injection_lower_bound`: implied minimum gas-network injection
  inequality $p q \delta \gamma_1 W \le \sum_{j \in P_2} \sum_{\ell \in I} x^I_{j\ell}$.
- `LogisticsNetwork.IsFeasible.sum_xI_row_le`: per-digester gas injection upper bound
  $\sum_{\ell \in I} x^I_{j\ell} \le p \delta \gamma_1 W$.

## Source correspondence

Compiled source `W2BLP_Arxiv.tex` (`arXiv:2312.01995`):

- `\label{sec:model}` (Section 3): `LogisticsNetwork`, `FullPlan`, `LogisticsNetwork.totalWaste`.
- `\label{of:transport}`: `LogisticsNetwork.transportCost`.
- `\label{con:setup}`: `LogisticsNetwork.setupCost` and `LogisticsNetwork.IsFeasible.setupCost_le`.
- `\label{flow:2}`, `\label{flow:4}`:
  `LogisticsNetwork.IsFeasible.flow_pt`, `flow_ad_biomethane`, `flow_ad_fertilizer`, `flow_bl`,
  and the aggregate conservation identities `total_dow_eq`, `total_biomethane_eq`,
  `total_fertilizer_eq`, `total_lng_eq`.
- `\label{flow:1}`,
  `\label{flow:6}`: demand, capacity, and sharing constraints in `LogisticsNetwork.IsFeasible`.
- `\label{flow:qq}`: `LogisticsNetwork.IsFeasible.gpn_injection_lower_bound`.
- `\label{con:x1-y1-2}`, `\label{con:x5-z2}`:
  big-$M$ capacity linking constraints in `LogisticsNetwork.IsFeasible`.
- `\label{con:z-y3}`, `\label{con:zp-y2}`: plant-pipeline compatibility
  constraints in `LogisticsNetwork.IsFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01995

open Optimization

section Definitions

/-- A Waste-to-Biomethane Logistic Problem network instance specifying finite site sets,
production and conversion parameters, demand and fertilizer shares, installation costs, total
installation budget, and unit transportation costs. -/
@[ext]
structure LogisticsNetwork (N P₁ P₂ P₃ I C : Type*)
    [Fintype N] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype I] [Fintype C] where
  /-- Waste produced at each waste source `i ∈ N`. -/
  w : N → ℝ
  /-- Proportion of waste transformed into dried organic waste (DOW) at PT plants. -/
  δ : ℝ
  /-- Proportion of DOW transformed into biomethane at AD plants. -/
  γ₁ : ℝ
  /-- Proportion of DOW transformed into digester-solid fertilizer at AD plants. -/
  γ₂ : ℝ
  /-- Proportion of biomethane transformed into liquefied natural gas (LNG) at BL plants. -/
  β : ℝ
  /-- LNG demand at each external customer `ℓ ∈ C`. -/
  D : C → ℝ
  /-- Minimum proportion of total waste collected and sent to PT plants. -/
  p : ℝ
  /-- Minimum proportion of total produced biomethane injected into the gas pipeline network. -/
  q : ℝ
  /-- Target proportion of total digester-solid fertilizer delivered to waste source `i ∈ N`. -/
  R : N → ℝ
  /-- Target proportion of total produced LNG delivered to external customer `ℓ ∈ C`. -/
  α : C → ℝ
  /-- Set-up cost for opening PT plant `j ∈ P₁`. -/
  f₁ : P₁ → ℝ
  /-- Set-up cost for opening AD plant `j ∈ P₂`. -/
  f₂ : P₂ → ℝ
  /-- Set-up cost for opening BL plant `j ∈ P₃`. -/
  f₃ : P₃ → ℝ
  /-- Set-up cost for installing a pipeline linking AD plant `j ∈ P₂` with BL plant `k ∈ P₃`. -/
  h : P₂ → P₃ → ℝ
  /-- Set-up cost for installing a pipeline linking AD plant `j ∈ P₂` with injection point
  `ℓ ∈ I`. -/
  g : P₂ → I → ℝ
  /-- Total budget available for installing plants and pipelines. -/
  B : ℝ
  /-- Unit transportation cost of waste from WS `i ∈ N` to PT plant `j ∈ P₁`. -/
  c₁ : N → P₁ → ℝ
  /-- Unit transportation cost of DOW from PT plant `j ∈ P₁` to AD plant `k ∈ P₂`. -/
  c₂ : P₁ → P₂ → ℝ
  /-- Unit transportation cost (non-positive profit) of LNG from BL plant `j ∈ P₃` to EC `ℓ ∈ C`. -/
  cC : P₃ → C → ℝ
  /-- Unit transportation cost of digester solid from AD plant `j ∈ P₂` to WS `i ∈ N`. -/
  cN : P₂ → N → ℝ
  /-- Waste production at every source is nonnegative. -/
  w_nonneg : ∀ i, 0 ≤ w i
  /-- Waste-to-DOW conversion rate is strictly positive. -/
  δ_pos : 0 < δ
  /-- Waste-to-DOW conversion rate is strictly less than `1`. -/
  δ_lt_one : δ < 1
  /-- DOW-to-biomethane conversion rate is strictly positive. -/
  γ₁_pos : 0 < γ₁
  /-- DOW-to-biomethane conversion rate is strictly less than `1`. -/
  γ₁_lt_one : γ₁ < 1
  /-- DOW-to-fertilizer conversion rate is strictly positive. -/
  γ₂_pos : 0 < γ₂
  /-- DOW-to-fertilizer conversion rate is strictly less than `1`. -/
  γ₂_lt_one : γ₂ < 1
  /-- Combined biomethane and fertilizer conversion rates are strictly less than `1`. -/
  γ_sum_lt_one : γ₁ + γ₂ < 1
  /-- Biomethane-to-LNG conversion rate is strictly positive. -/
  β_pos : 0 < β
  /-- Biomethane-to-LNG conversion rate is strictly less than `1`. -/
  β_lt_one : β < 1
  /-- Customer LNG demand is nonnegative. -/
  D_nonneg : ∀ ℓ, 0 ≤ D ℓ
  /-- Minimum waste collection proportion is strictly positive. -/
  p_pos : 0 < p
  /-- Minimum waste collection proportion is at most `1`. -/
  p_le_one : p ≤ 1
  /-- Minimum gas network injection proportion is strictly positive. -/
  q_pos : 0 < q
  /-- Minimum gas network injection proportion is at most `1`. -/
  q_le_one : q ≤ 1
  /-- Fertilizer delivery share at each WS is nonnegative. -/
  R_nonneg : ∀ i, 0 ≤ R i
  /-- Total fertilizer delivery share across all WS does not exceed `1`. -/
  sum_R_le_one : ∑ i, R i ≤ 1
  /-- LNG delivery share at each EC lies in `[0, 1]`. -/
  α_mem_Icc : ∀ ℓ, α ℓ ∈ Set.Icc (0 : ℝ) 1
  /-- LNG delivery shares across all EC sum to `1`. -/
  sum_α_eq_one : ∑ ℓ, α ℓ = 1
  /-- Pipeline set-up costs from AD plants to GPN injection points are nonnegative. -/
  g_nonneg : ∀ j ℓ, 0 ≤ g j ℓ
  /-- Waste transportation costs are nonnegative. -/
  c₁_nonneg : ∀ i j, 0 ≤ c₁ i j
  /-- DOW transportation costs are nonnegative. -/
  c₂_nonneg : ∀ j k, 0 ≤ c₂ j k
  /-- LNG unit transportation costs are non-positive (representing net delivery revenue). -/
  cC_nonpos : ∀ j ℓ, cC j ℓ ≤ 0
  /-- Digester-solid transportation costs are nonnegative. -/
  cN_nonneg : ∀ j i, 0 ≤ cN j i

/-- Decision variables for the full MILP formulation $(W2BLP)_0$, comprising binary siting
indicators `(y₁, y₂, y₃, z, t)` and continuous product flows `(x₁, x₂, x₃, xI, xN, xC)`. -/
@[ext]
structure FullPlan (N P₁ P₂ P₃ I C : Type*) where
  /-- Binary indicator for opening PT plant `j ∈ P₁`. -/
  y₁ : P₁ → ℝ
  /-- Binary indicator for opening AD plant `j ∈ P₂`. -/
  y₂ : P₂ → ℝ
  /-- Binary indicator for opening BL plant `j ∈ P₃`. -/
  y₃ : P₃ → ℝ
  /-- Binary indicator for building a pipeline between AD plant `j ∈ P₂` and BL plant `k ∈ P₃`. -/
  z : P₂ → P₃ → ℝ
  /-- Binary indicator for building a pipeline between AD plant `j ∈ P₂` and injection point
  `ℓ ∈ I`. -/
  t : P₂ → I → ℝ
  /-- Amount of waste delivered from WS `i ∈ N` to PT plant `j ∈ P₁`. -/
  x₁ : N → P₁ → ℝ
  /-- Amount of DOW delivered from PT plant `j ∈ P₁` to AD plant `k ∈ P₂`. -/
  x₂ : P₁ → P₂ → ℝ
  /-- Amount of biomethane delivered from AD plant `j ∈ P₂` to BL plant `k ∈ P₃`. -/
  x₃ : P₂ → P₃ → ℝ
  /-- Amount of biomethane delivered from AD plant `j ∈ P₂` to GPN injection point `ℓ ∈ I`. -/
  xI : P₂ → I → ℝ
  /-- Amount of digester solid delivered from AD plant `j ∈ P₂` to WS `i ∈ N`. -/
  xN : P₂ → N → ℝ
  /-- Amount of LNG delivered from BL plant `j ∈ P₃` to EC `ℓ ∈ C`. -/
  xC : P₃ → C → ℝ

variable {N P₁ P₂ P₃ I C : Type*}
variable [Fintype N] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype I] [Fintype C]

/-- Overall waste production `W = ∑_{i ∈ N} w_i` across all waste sources. -/
def LogisticsNetwork.totalWaste (net : LogisticsNetwork N P₁ P₂ P₃ I C) : ℝ :=
  ∑ i, net.w i

lemma LogisticsNetwork.totalWaste_def (net : LogisticsNetwork N P₁ P₂ P₃ I C) :
    net.totalWaste = ∑ i, net.w i :=
  rfl

/-- Overall waste production `W` is nonnegative. -/
theorem LogisticsNetwork.totalWaste_nonneg (net : LogisticsNetwork N P₁ P₂ P₃ I C) :
    0 ≤ net.totalWaste :=
  Finset.sum_nonneg fun i _ ↦ net.w_nonneg i

/-- Total installation (set-up) cost of opened plants and constructed pipelines in $(W2BLP)_0$. -/
def LogisticsNetwork.setupCost (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : FullPlan N P₁ P₂ P₃ I C) : ℝ :=
  ∑ j, net.f₁ j * sol.y₁ j + ∑ j, net.f₂ j * sol.y₂ j + ∑ j, net.f₃ j * sol.y₃ j +
    ∑ j, ∑ k, net.h j k * sol.z j k + ∑ j, ∑ ℓ, net.g j ℓ * sol.t j ℓ

lemma LogisticsNetwork.setupCost_def (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : FullPlan N P₁ P₂ P₃ I C) :
    net.setupCost sol =
      ∑ j, net.f₁ j * sol.y₁ j + ∑ j, net.f₂ j * sol.y₂ j + ∑ j, net.f₃ j * sol.y₃ j +
        ∑ j, ∑ k, net.h j k * sol.z j k + ∑ j, ∑ ℓ, net.g j ℓ * sol.t j ℓ :=
  rfl

/-- Total transportation cost objective \eqref{of:transport} of $(W2BLP)_0$. -/
def LogisticsNetwork.transportCost (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : FullPlan N P₁ P₂ P₃ I C) : ℝ :=
  ∑ i, ∑ j, net.c₁ i j * sol.x₁ i j + ∑ j, ∑ k, net.c₂ j k * sol.x₂ j k +
    ∑ j, ∑ i, net.cN j i * sol.xN j i + ∑ j, ∑ ℓ, net.cC j ℓ * sol.xC j ℓ

lemma LogisticsNetwork.transportCost_def (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : FullPlan N P₁ P₂ P₃ I C) :
    net.transportCost sol =
      ∑ i, ∑ j, net.c₁ i j * sol.x₁ i j + ∑ j, ∑ k, net.c₂ j k * sol.x₂ j k +
        ∑ j, ∑ i, net.cN j i * sol.xN j i + ∑ j, ∑ ℓ, net.cC j ℓ * sol.xC j ℓ :=
  rfl

/-- Feasibility of a decision plan `sol` for the full MILP model $(W2BLP)_0$, encoding all
constraints (2)–(10) and (12)–(20), binary integrality, and flow nonnegativity. Note that
`IsFeasible` (like `IsReducedFeasible` in `Reduction.lean`) retains eqs. (8) and (9) rather than
substituting eq. (11) as in the paper's line-415 constraint listing (deriving eqs. (11) and (23)
as theorems), and `IsReducedFeasible` retains the one-index form `t j ≤ y₂ j` of eq. (20) rather
than omitting it as in the line-462 listing. -/
def LogisticsNetwork.IsFeasible (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : FullPlan N P₁ P₂ P₃ I C) : Prop :=
  net.setupCost sol ≤ net.B ∧
  (∀ j, ∑ k, sol.x₂ j k = net.δ * ∑ i, sol.x₁ i j) ∧
  (∀ j, ∑ k, sol.x₃ j k + ∑ ℓ, sol.xI j ℓ = net.γ₁ * ∑ k, sol.x₂ k j) ∧
  (∀ j, ∑ i, sol.xN j i = net.γ₂ * ∑ k, sol.x₂ k j) ∧
  (∀ j, ∑ ℓ, sol.xC j ℓ = net.β * ∑ k, sol.x₃ k j) ∧
  (∀ i, ∑ j, sol.x₁ i j ≤ net.w i) ∧
  (net.p * net.totalWaste ≤ ∑ i, ∑ j, sol.x₁ i j) ∧
  (net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j ≤ ∑ j, ∑ ℓ, sol.xI j ℓ) ∧
  (∀ ℓ, ∑ j, sol.xC j ℓ ≤ net.D ℓ) ∧
  (∀ ℓ, ∑ k, sol.xC k ℓ = net.α ℓ * net.β * ∑ j, ∑ k, sol.x₃ j k) ∧
  (∀ i, ∑ j, sol.xN j i = net.R i * net.γ₂ * ∑ j, ∑ k, sol.x₂ j k) ∧
  (∀ j, ∑ i, sol.x₁ i j ≤ net.p * net.totalWaste * sol.y₁ j) ∧
  (∀ j, ∑ k, sol.x₂ k j ≤ net.p * net.δ * net.totalWaste * sol.y₂ j) ∧
  (∀ j k, sol.x₃ j k ≤ net.p * net.δ * net.γ₁ * net.totalWaste * sol.z j k) ∧
  (∀ j ℓ, sol.xI j ℓ ≤ net.p * net.δ * net.γ₁ * net.totalWaste * sol.t j ℓ) ∧
  (∀ j k, sol.z j k ≤ sol.y₃ k) ∧
  (∀ j k, sol.z j k ≤ sol.y₂ j) ∧
  (∀ j ℓ, sol.t j ℓ ≤ sol.y₂ j) ∧
  (∀ j, IsBinary (sol.y₁ j)) ∧
  (∀ j, IsBinary (sol.y₂ j)) ∧
  (∀ j, IsBinary (sol.y₃ j)) ∧
  (∀ j k, IsBinary (sol.z j k)) ∧
  (∀ j ℓ, IsBinary (sol.t j ℓ)) ∧
  (∀ i j, 0 ≤ sol.x₁ i j) ∧
  (∀ j k, 0 ≤ sol.x₂ j k) ∧
  (∀ j k, 0 ≤ sol.x₃ j k) ∧
  (∀ j ℓ, 0 ≤ sol.xI j ℓ) ∧
  (∀ j i, 0 ≤ sol.xN j i) ∧
  (∀ j ℓ, 0 ≤ sol.xC j ℓ)

lemma LogisticsNetwork.isFeasible_def (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : FullPlan N P₁ P₂ P₃ I C) :
    net.IsFeasible sol = (
      net.setupCost sol ≤ net.B ∧
      (∀ j, ∑ k, sol.x₂ j k = net.δ * ∑ i, sol.x₁ i j) ∧
      (∀ j, ∑ k, sol.x₃ j k + ∑ ℓ, sol.xI j ℓ = net.γ₁ * ∑ k, sol.x₂ k j) ∧
      (∀ j, ∑ i, sol.xN j i = net.γ₂ * ∑ k, sol.x₂ k j) ∧
      (∀ j, ∑ ℓ, sol.xC j ℓ = net.β * ∑ k, sol.x₃ k j) ∧
      (∀ i, ∑ j, sol.x₁ i j ≤ net.w i) ∧
      (net.p * net.totalWaste ≤ ∑ i, ∑ j, sol.x₁ i j) ∧
      (net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j ≤ ∑ j, ∑ ℓ, sol.xI j ℓ) ∧
      (∀ ℓ, ∑ j, sol.xC j ℓ ≤ net.D ℓ) ∧
      (∀ ℓ, ∑ k, sol.xC k ℓ = net.α ℓ * net.β * ∑ j, ∑ k, sol.x₃ j k) ∧
      (∀ i, ∑ j, sol.xN j i = net.R i * net.γ₂ * ∑ j, ∑ k, sol.x₂ j k) ∧
      (∀ j, ∑ i, sol.x₁ i j ≤ net.p * net.totalWaste * sol.y₁ j) ∧
      (∀ j, ∑ k, sol.x₂ k j ≤ net.p * net.δ * net.totalWaste * sol.y₂ j) ∧
      (∀ j k, sol.x₃ j k ≤ net.p * net.δ * net.γ₁ * net.totalWaste * sol.z j k) ∧
      (∀ j ℓ, sol.xI j ℓ ≤ net.p * net.δ * net.γ₁ * net.totalWaste * sol.t j ℓ) ∧
      (∀ j k, sol.z j k ≤ sol.y₃ k) ∧
      (∀ j k, sol.z j k ≤ sol.y₂ j) ∧
      (∀ j ℓ, sol.t j ℓ ≤ sol.y₂ j) ∧
      (∀ j, IsBinary (sol.y₁ j)) ∧
      (∀ j, IsBinary (sol.y₂ j)) ∧
      (∀ j, IsBinary (sol.y₃ j)) ∧
      (∀ j k, IsBinary (sol.z j k)) ∧
      (∀ j ℓ, IsBinary (sol.t j ℓ)) ∧
      (∀ i j, 0 ≤ sol.x₁ i j) ∧
      (∀ j k, 0 ≤ sol.x₂ j k) ∧
      (∀ j k, 0 ≤ sol.x₃ j k) ∧
      (∀ j ℓ, 0 ≤ sol.xI j ℓ) ∧
      (∀ j i, 0 ≤ sol.xN j i) ∧
      (∀ j ℓ, 0 ≤ sol.xC j ℓ)) :=
  rfl

/-- Global optimality of a decision plan `sol` for $(W2BLP)_0$: `sol` is feasible and achieves a
transportation cost no larger than that of any other feasible plan. -/
def LogisticsNetwork.IsOptimal (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : FullPlan N P₁ P₂ P₃ I C) : Prop :=
  net.IsFeasible sol ∧ ∀ sol', net.IsFeasible sol' → net.transportCost sol ≤ net.transportCost sol'

lemma LogisticsNetwork.isOptimal_def (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : FullPlan N P₁ P₂ P₃ I C) :
    net.IsOptimal sol =
      (net.IsFeasible sol ∧
        ∀ sol', net.IsFeasible sol' → net.transportCost sol ≤ net.transportCost sol') :=
  rfl

end Definitions

section FeasibilityProjections

variable {N P₁ P₂ P₃ I C : Type*}
variable [Fintype N] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype I] [Fintype C]
variable {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : FullPlan N P₁ P₂ P₃ I C}

lemma LogisticsNetwork.IsFeasible.setupCost_le (h : net.IsFeasible sol) :
    net.setupCost sol ≤ net.B :=
  h.1

lemma LogisticsNetwork.IsFeasible.flow_pt (h : net.IsFeasible sol) (j : P₁) :
    ∑ k, sol.x₂ j k = net.δ * ∑ i, sol.x₁ i j :=
  h.2.1 j

lemma LogisticsNetwork.IsFeasible.flow_ad_biomethane (h : net.IsFeasible sol) (j : P₂) :
    ∑ k, sol.x₃ j k + ∑ ℓ, sol.xI j ℓ = net.γ₁ * ∑ k, sol.x₂ k j :=
  h.2.2.1 j

lemma LogisticsNetwork.IsFeasible.flow_ad_fertilizer (h : net.IsFeasible sol) (j : P₂) :
    ∑ i, sol.xN j i = net.γ₂ * ∑ k, sol.x₂ k j :=
  h.2.2.2.1 j

lemma LogisticsNetwork.IsFeasible.flow_bl (h : net.IsFeasible sol) (j : P₃) :
    ∑ ℓ, sol.xC j ℓ = net.β * ∑ k, sol.x₃ k j :=
  h.2.2.2.2.1 j

lemma LogisticsNetwork.IsFeasible.ws_supply_le (h : net.IsFeasible sol) (i : N) :
    ∑ j, sol.x₁ i j ≤ net.w i :=
  h.2.2.2.2.2.1 i

lemma LogisticsNetwork.IsFeasible.ws_total_collected_ge (h : net.IsFeasible sol) :
    net.p * net.totalWaste ≤ ∑ i, ∑ j, sol.x₁ i j :=
  h.2.2.2.2.2.2.1

lemma LogisticsNetwork.IsFeasible.gpn_injection_share_ge (h : net.IsFeasible sol) :
    net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j ≤ ∑ j, ∑ ℓ, sol.xI j ℓ :=
  h.2.2.2.2.2.2.2.1

lemma LogisticsNetwork.IsFeasible.ec_demand_le (h : net.IsFeasible sol) (ℓ : C) :
    ∑ j, sol.xC j ℓ ≤ net.D ℓ :=
  h.2.2.2.2.2.2.2.2.1 ℓ

lemma LogisticsNetwork.IsFeasible.ec_share_eq (h : net.IsFeasible sol) (ℓ : C) :
    ∑ k, sol.xC k ℓ = net.α ℓ * net.β * ∑ j, ∑ k, sol.x₃ j k :=
  h.2.2.2.2.2.2.2.2.2.1 ℓ

lemma LogisticsNetwork.IsFeasible.ws_fertilizer_share_eq (h : net.IsFeasible sol) (i : N) :
    ∑ j, sol.xN j i = net.R i * net.γ₂ * ∑ j, ∑ k, sol.x₂ j k :=
  h.2.2.2.2.2.2.2.2.2.2.1 i

lemma LogisticsNetwork.IsFeasible.pt_capacity_le (h : net.IsFeasible sol) (j : P₁) :
    ∑ i, sol.x₁ i j ≤ net.p * net.totalWaste * sol.y₁ j :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 j

lemma LogisticsNetwork.IsFeasible.ad_capacity_le (h : net.IsFeasible sol) (j : P₂) :
    ∑ k, sol.x₂ k j ≤ net.p * net.δ * net.totalWaste * sol.y₂ j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 j

lemma LogisticsNetwork.IsFeasible.bl_link_capacity_le (h : net.IsFeasible sol) (j : P₂) (k : P₃) :
    sol.x₃ j k ≤ net.p * net.δ * net.γ₁ * net.totalWaste * sol.z j k :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j k

lemma LogisticsNetwork.IsFeasible.gpn_link_capacity_le (h : net.IsFeasible sol) (j : P₂) (ℓ : I) :
    sol.xI j ℓ ≤ net.p * net.δ * net.γ₁ * net.totalWaste * sol.t j ℓ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j ℓ

lemma LogisticsNetwork.IsFeasible.bl_link_open_bl (h : net.IsFeasible sol) (j : P₂) (k : P₃) :
    sol.z j k ≤ sol.y₃ k :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j k

lemma LogisticsNetwork.IsFeasible.bl_link_open_ad (h : net.IsFeasible sol) (j : P₂) (k : P₃) :
    sol.z j k ≤ sol.y₂ j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j k

lemma LogisticsNetwork.IsFeasible.gpn_link_open_ad (h : net.IsFeasible sol) (j : P₂) (ℓ : I) :
    sol.t j ℓ ≤ sol.y₂ j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j ℓ

lemma LogisticsNetwork.IsFeasible.y₁_binary (h : net.IsFeasible sol) (j : P₁) :
    IsBinary (sol.y₁ j) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j

lemma LogisticsNetwork.IsFeasible.y₂_binary (h : net.IsFeasible sol) (j : P₂) :
    IsBinary (sol.y₂ j) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j

lemma LogisticsNetwork.IsFeasible.y₃_binary (h : net.IsFeasible sol) (j : P₃) :
    IsBinary (sol.y₃ j) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j

lemma LogisticsNetwork.IsFeasible.z_binary (h : net.IsFeasible sol) (j : P₂) (k : P₃) :
    IsBinary (sol.z j k) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j k

lemma LogisticsNetwork.IsFeasible.t_binary (h : net.IsFeasible sol) (j : P₂) (ℓ : I) :
    IsBinary (sol.t j ℓ) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j ℓ

lemma LogisticsNetwork.IsFeasible.x₁_nonneg (h : net.IsFeasible sol) (i : N) (j : P₁) :
    0 ≤ sol.x₁ i j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j

lemma LogisticsNetwork.IsFeasible.x₂_nonneg (h : net.IsFeasible sol) (j : P₁) (k : P₂) :
    0 ≤ sol.x₂ j k :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j k

lemma LogisticsNetwork.IsFeasible.x₃_nonneg (h : net.IsFeasible sol) (j : P₂) (k : P₃) :
    0 ≤ sol.x₃ j k :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j k

lemma LogisticsNetwork.IsFeasible.xI_nonneg (h : net.IsFeasible sol) (j : P₂) (ℓ : I) :
    0 ≤ sol.xI j ℓ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j ℓ

lemma LogisticsNetwork.IsFeasible.xN_nonneg (h : net.IsFeasible sol) (j : P₂) (i : N) :
    0 ≤ sol.xN j i :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i

lemma LogisticsNetwork.IsFeasible.xC_nonneg (h : net.IsFeasible sol) (j : P₃) (ℓ : C) :
    0 ≤ sol.xC j ℓ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j ℓ

lemma LogisticsNetwork.IsOptimal.isFeasible (h : net.IsOptimal sol) : net.IsFeasible sol :=
  h.1

lemma LogisticsNetwork.IsOptimal.le_transportCost (h : net.IsOptimal sol)
    {sol' : FullPlan N P₁ P₂ P₃ I C} (h' : net.IsFeasible sol') :
    net.transportCost sol ≤ net.transportCost sol' :=
  h.2 sol' h'

end FeasibilityProjections

section FlowIdentities

variable {N P₁ P₂ P₃ I C : Type*}
variable [Fintype N] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype I] [Fintype C]
variable {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : FullPlan N P₁ P₂ P₃ I C}

/-- Aggregate dried organic waste shipped from pre-treatment plants to anaerobic digesters equals
`δ` times total collected waste. -/
theorem LogisticsNetwork.IsFeasible.total_dow_eq (h : net.IsFeasible sol) :
    ∑ j, ∑ k, sol.x₂ j k = net.δ * ∑ i, ∑ j, sol.x₁ i j := by
  calc
    ∑ j, ∑ k, sol.x₂ j k = ∑ j, net.δ * ∑ i, sol.x₁ i j := by
      refine Finset.sum_congr rfl fun j _ ↦ h.flow_pt j
    _ = net.δ * ∑ j, ∑ i, sol.x₁ i j := by rw [← Finset.mul_sum]
    _ = net.δ * ∑ i, ∑ j, sol.x₁ i j := by rw [Finset.sum_comm]

/-- Aggregate biomethane routed from anaerobic digesters to liquefaction plants and gas pipeline
injection points equals `δ * γ₁` times total collected waste. -/
theorem LogisticsNetwork.IsFeasible.total_biomethane_eq (h : net.IsFeasible sol) :
    ∑ j, ∑ k, sol.x₃ j k + ∑ j, ∑ ℓ, sol.xI j ℓ = net.δ * net.γ₁ * ∑ i, ∑ j, sol.x₁ i j := by
  have hsum : ∑ j, (∑ k, sol.x₃ j k + ∑ ℓ, sol.xI j ℓ) = net.γ₁ * ∑ j, ∑ k, sol.x₂ k j := by
    calc
      ∑ j, (∑ k, sol.x₃ j k + ∑ ℓ, sol.xI j ℓ) = ∑ j, net.γ₁ * ∑ k, sol.x₂ k j := by
        refine Finset.sum_congr rfl fun j _ ↦ h.flow_ad_biomethane j
      _ = net.γ₁ * ∑ j, ∑ k, sol.x₂ k j := by rw [← Finset.mul_sum]
  rw [Finset.sum_add_distrib] at hsum
  rw [hsum, Finset.sum_comm, h.total_dow_eq]
  ring

/-- Aggregate digester-solid fertilizer returned from anaerobic digesters to waste sources equals
`δ * γ₂` times total collected waste. -/
theorem LogisticsNetwork.IsFeasible.total_fertilizer_eq (h : net.IsFeasible sol) :
    ∑ j, ∑ i, sol.xN j i = net.δ * net.γ₂ * ∑ i, ∑ j, sol.x₁ i j := by
  have hsum : ∑ j, ∑ i, sol.xN j i = net.γ₂ * ∑ j, ∑ k, sol.x₂ k j := by
    calc
      ∑ j, ∑ i, sol.xN j i = ∑ j, net.γ₂ * ∑ k, sol.x₂ k j := by
        refine Finset.sum_congr rfl fun j _ ↦ h.flow_ad_fertilizer j
      _ = net.γ₂ * ∑ j, ∑ k, sol.x₂ k j := by rw [← Finset.mul_sum]
  rw [hsum, Finset.sum_comm, h.total_dow_eq]
  ring

/-- Aggregate liquefied natural gas delivered to external customers equals `β` times total
biomethane sent from anaerobic digesters to liquefaction plants. -/
theorem LogisticsNetwork.IsFeasible.total_lng_eq (h : net.IsFeasible sol) :
    ∑ j, ∑ ℓ, sol.xC j ℓ = net.β * ∑ j, ∑ k, sol.x₃ j k := by
  calc
    ∑ j, ∑ ℓ, sol.xC j ℓ = ∑ j, net.β * ∑ k, sol.x₃ k j := by
      refine Finset.sum_congr rfl fun j _ ↦ h.flow_bl j
    _ = net.β * ∑ j, ∑ k, sol.x₃ k j := by rw [← Finset.mul_sum]
    _ = net.β * ∑ j, ∑ k, sol.x₃ j k := by rw [Finset.sum_comm]

/-- Implied lower bound \eqref{flow:qq} on total biomethane injected into the gas pipeline network,
derived from \eqref{flow:2}, \eqref{flow:q2}, and \eqref{flow:q}. -/
theorem LogisticsNetwork.IsFeasible.gpn_injection_lower_bound (h : net.IsFeasible sol) :
    net.p * net.q * net.δ * net.γ₁ * net.totalWaste ≤ ∑ j, ∑ ℓ, sol.xI j ℓ := by
  have hq : 0 ≤ net.q * net.γ₁ * net.δ := by
    have hq0 := le_of_lt net.q_pos
    have hγ0 := le_of_lt net.γ₁_pos
    have hδ0 := le_of_lt net.δ_pos
    positivity
  have h1 : net.p * net.q * net.δ * net.γ₁ * net.totalWaste =
      (net.q * net.γ₁ * net.δ) * (net.p * net.totalWaste) := by ring
  have h2 : net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j =
      (net.q * net.γ₁ * net.δ) * ∑ i, ∑ j, sol.x₁ i j := by
    rw [h.total_dow_eq]
    ring
  calc
    net.p * net.q * net.δ * net.γ₁ * net.totalWaste
        = (net.q * net.γ₁ * net.δ) * (net.p * net.totalWaste) := h1
    _ ≤ (net.q * net.γ₁ * net.δ) * ∑ i, ∑ j, sol.x₁ i j :=
      mul_le_mul_of_nonneg_left h.ws_total_collected_ge hq
    _ = net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j := h2.symm
    _ ≤ ∑ j, ∑ ℓ, sol.xI j ℓ := h.gpn_injection_share_ge

/-- At each anaerobic digester `j ∈ P₂`, the total biomethane injected across all GPN injection
points is bounded above by `p * δ * γ₁ * W`. -/
theorem LogisticsNetwork.IsFeasible.sum_xI_row_le (h : net.IsFeasible sol) (j : P₂) :
    ∑ ℓ, sol.xI j ℓ ≤ net.p * net.δ * net.γ₁ * net.totalWaste := by
  have hx3 : 0 ≤ ∑ k, sol.x₃ j k := Finset.sum_nonneg fun k _ ↦ h.x₃_nonneg j k
  have hflow : ∑ ℓ, sol.xI j ℓ ≤ net.γ₁ * ∑ k, sol.x₂ k j := by
    linarith [h.flow_ad_biomethane j]
  have hy2 : sol.y₂ j ≤ 1 := (h.y₂_binary j).le_one
  have hW : 0 ≤ net.p * net.δ * net.totalWaste := by
    have hp := le_of_lt net.p_pos
    have hδ := le_of_lt net.δ_pos
    have htot := net.totalWaste_nonneg
    positivity
  have had : ∑ k, sol.x₂ k j ≤ net.p * net.δ * net.totalWaste := by
    calc
      ∑ k, sol.x₂ k j ≤ net.p * net.δ * net.totalWaste * sol.y₂ j := h.ad_capacity_le j
      _ ≤ net.p * net.δ * net.totalWaste * 1 := mul_le_mul_of_nonneg_left hy2 hW
      _ = net.p * net.δ * net.totalWaste := mul_one _
  calc
    ∑ ℓ, sol.xI j ℓ ≤ net.γ₁ * ∑ k, sol.x₂ k j := hflow
    _ ≤ net.γ₁ * (net.p * net.δ * net.totalWaste) :=
      mul_le_mul_of_nonneg_left had (le_of_lt net.γ₁_pos)
    _ = net.p * net.δ * net.γ₁ * net.totalWaste := by ring

end FlowIdentities

end Papers.arxiv_2312_01995
