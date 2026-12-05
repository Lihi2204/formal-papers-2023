module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Belyak, Steven A. Gabriel, Nikolay
   Khabarov, Fabricio Oliveira, "Renewable Energy Expansion under Taxes and Subsidies: A
   Transmission Operator's Perspective", arXiv:2302.10562v5, https://arxiv.org/abs/2302.10562v5,
   DOI: https://doi.org/10.1016/j.jclepro.2024.141955. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Market Parameters, Network Topology, Flows, and Welfare Objectives

Foundational structures, policy transformations, canonical transmission graph topology, flow
conservation identities, demand surplus, welfare objectives, and standing parameter predicates for
the bi-level transmission and generation capacity expansion model of Belyak, Gabriel, Khabarov,
and Oliveira (`arXiv:2302.10562v5`, published title *Renewable Energy Expansion under Taxes and
Subsidies: A Transmission Operator's Perspective*).

## Main declarations

- Core carriers: `MarketParams`, `TransmPlan`, `MarketVars`, `MarketDuals`.
- Policy transformations & line capacity: `lineTotalCap`, `applyVREIncentive`,
  `applyVREIncentivePct`, `applyVREIncentivePct_def`, `applyVREIncentivePct_eq`,
  `applyVREIncentivePct_vreInvCost`, `applyVREIncentivePct_zero`,
  `applyVREIncentivePct_const_ten`, `withCarbonTax`, `withBudgets`.
- Transmission topology: `installedLineGraph`, `expandedLineGraph`,
  `installedLineGraph_le_expandedLineGraph`, `expandedLineGraph_reachable_of_lt`,
  `eq_of_expandedLineGraph_reachable`, `eq_of_expandedLineGraph_connected`.
- Flow conservation & divergence: `netOutflow`, `netOutflow_eq_ite`, `sum_netOutflow_eq_zero`,
  `sum_mul_netOutflow_eq`.
- Demand, generation mix, and welfare objectives: `invDemandPrice`, `demandSurplus`,
  `demandSurplus_combo_ge`, `totalDemand`, `totalConvGen`, `totalVREGen`, `totalGen`, `vreShare`,
  `vreShare_nonneg`, `vreShare_le_one`, `vreShare_pos_iff`, `convGenOpCost`, `genCapCost`,
  `lowerWelfare`, `transmCost`, `centralWelfare`, `upperWelfare`,
  `centralWelfare_eq_lowerWelfare_sub_transmCost`, `upperWelfare_eq_centralWelfare`,
  `transmCost_smul_add`, `transmCost_nonneg`, `genCapCost_nonneg`.
- Standing predicates & preservation: `IsProbDist`, `HasPosProbs`, `HasPositiveHours`,
  `HasNonnegDemandSlope`, `HasPosDemandSlope`, `HasNonnegMarketCosts`, `HasNonnegInitCaps`,
  `HasSymmetricLines`, `HasUnitIntervalVREAvail`, `HasNonnegBudgets`,
  `HasNonnegMarketCosts.applyVREIncentivePct`.
- Sanity witnesses (`Fin 3`): `exists_netOutflow_witness_fin3`,
  `exists_connected_and_disconnected_lineGraph_fin3`, `exists_incentive_scaling_witness`.

## Source correspondence

- `main.tex` (`arXiv:2302.10562v5`):
  - Section 2.1 (`\label{section: centralised_market}`, ll. 271–327): `\eqref{slm: objective}`
    (`centralWelfare`, `convGenOpCost`, `genCapCost`, `transmCost`, `demandSurplus`), percentage
    VRE incentive $1 - {INC}_n / 100$ (`applyVREIncentivePct`, ll. 274, 282),
    `\eqref{slm: balance}` (`netOutflow`), and
    `\eqref{slm: lines_invest_primal_feas_1}`–`\eqref{slm: flow_primal_feas}`.
  - Section 2.2 (`\eqref{llm: objective}`, ll. 338–345): `lowerWelfare` and `applyVREIncentivePct`
    (l. 342).
  - Section 2.3 (`\eqref{ulm: objective}`, ll. 353–361): `upperWelfare` and `applyVREIncentivePct`
    (l. 357).
  - Appendix C (`\label{appendix: list of nomenclature}`, ll. 838–997): `General parameters`,
    `Primal variables`, `Indices and sets`, `Conventional generation parameters`, `VRE generation
    parameters`, `Dual variables`, and `Transmission parameters` tables.

## Formalization notes

In Section 2.3 (`\eqref{ulm: objective}`, l. 354), the quadratic demand term is written without
the `/ T_t` factor (`-\frac{1}{2} D^{slp}_{s,t,n} q_{s,t,n}^2` rather than
`-\frac{1}{2} D^{slp}_{s,t,n} q_{s,t,n}^2 / T_t` as in `\eqref{slm: objective}` and
`\eqref{llm: objective}`); `upperWelfare` uses the `/ params.hours t` scaling so
`upperWelfare_eq_centralWelfare` holds. In Appendix C, the `General parameters` table (l. 855)
writes the index order $D^{slp}_{s,n,t}$ rather than $D^{slp}_{s,t,n}$ used in the model
equations, and the `Dual variables` table (ll. 958–977) omits the multiplier `lamDemand` for the
non-negativity constraint $q_{s,t,n} \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2302_10562

/-! ### 1. Core Market Structures and Algebraic Instances -/

section CoreStructures

/-- All 20 exogenous parameters for the stochastic multi-period transmission and generation
capacity expansion problem over nodes `N`, scenarios `S`, conventional technologies `E`,
VRE technologies `R`, generation companies `I`, and `nT` time periods. -/
@[ext]
structure MarketParams (N S E R I : Type*) (nT : ℕ) where
  /-- Number of hours $T_t$ clustered in time period $t$. -/
  hours : Fin nT → ℝ
  /-- Probability weight $P_s$ of availability scenario $s$. -/
  prob : S → ℝ
  /-- Inverse-demand slope $D^{slp}_{s,t,n}$ (EUR/MWh$^2$). -/
  demandSlope : S → Fin nT → N → ℝ
  /-- Inverse-demand intercept $D^{int}_{s,t,n}$ (EUR/MWh). -/
  demandIntercept : S → Fin nT → N → ℝ
  /-- Generation capacity expansion budget $K^{g+}_i$ for producer $i$ (EUR). -/
  genBudget : I → ℝ
  /-- Annualized maintenance cost $M^e_{n,i}$ for conventional technology $e$ (EUR/MW). -/
  convMaintCost : N → I → E → ℝ
  /-- Variable operational cost $C^e_{n,i}$ for conventional technology $e$ (EUR/MWh). -/
  convOpCost : N → I → E → ℝ
  /-- Pre-installed conventional capacity $\overline{G}^e_{n,i}$ (MW). -/
  convInitCap : N → I → E → ℝ
  /-- Annualized investment cost $I^e_{n,i}$ for conventional capacity expansion (EUR/MW). -/
  convInvCost : N → I → E → ℝ
  /-- Maximum ramp-up rate $R^{up,e}_{n,i}$ for conventional technology $e$. -/
  rampUpRate : N → I → E → ℝ
  /-- Maximum ramp-down rate $R^{down,e}_{n,i}$ for conventional technology $e$. -/
  rampDownRate : N → I → E → ℝ
  /-- Carbon tax $D^e$ per MWh of conventional generation of type $e$ (EUR/MWh). -/
  carbonTax : E → ℝ
  /-- Annualized maintenance cost $M^r_{n,i}$ for VRE technology $r$ (EUR/MW). -/
  vreMaintCost : N → I → R → ℝ
  /-- Pre-installed VRE capacity $\overline{G}^r_{n,i}$ (MW). -/
  vreInitCap : N → I → R → ℝ
  /-- Annualized investment cost $I^r_{n,i}$ for VRE capacity expansion (EUR/MW). -/
  vreInvCost : N → I → R → ℝ
  /-- VRE availability factor $A^r_{s,t,n}$ in scenario $s$, period $t$, node $n$. -/
  vreAvail : S → Fin nT → N → R → ℝ
  /-- Pre-installed transmission capacity $\overline{L}_{n,m}$ from node $n$ to $m$ (MW). -/
  lineInitCap : N → N → ℝ
  /-- Annualized maintenance cost $M^l_{n,m}$ per MW on line $(n, m)$ (EUR/MW). -/
  lineMaintCost : N → N → ℝ
  /-- Annualized investment cost $I^l_{n,m}$ per MW added to line $(n, m)$ (EUR/MW). -/
  lineInvCost : N → N → ℝ
  /-- Total transmission capacity expansion budget $K^{L+}$ (EUR). -/
  transmBudget : ℝ

/-- Upper-level transmission capacity expansion decisions $l^+_{n,m}$ (MW) over nodes `N`. -/
@[ext]
structure TransmPlan (N : Type*) where
  /-- Capacity added $l^+_{n,m}$ to the transmission line connecting nodes $n$ and $m$ (MW). -/
  lineExp : N → N → ℝ

section TransmPlanAlgebra
variable {N : Type*} (u v : TransmPlan N) (n m : N)

/-- Pointwise zero transmission expansion plan. -/
instance : Zero (TransmPlan N) := ⟨⟨0⟩⟩
/-- Pointwise sum of two transmission expansion plans. -/
instance : Add (TransmPlan N) := ⟨fun u v ↦ ⟨u.lineExp + v.lineExp⟩⟩
/-- Pointwise negation of a transmission expansion plan. -/
instance : Neg (TransmPlan N) := ⟨fun u ↦ ⟨-u.lineExp⟩⟩
/-- Pointwise difference of two transmission expansion plans. -/
instance : Sub (TransmPlan N) := ⟨fun u v ↦ ⟨u.lineExp - v.lineExp⟩⟩
/-- Pointwise real scalar multiplication on transmission expansion plans. -/
instance : SMul ℝ (TransmPlan N) := ⟨fun c u ↦ ⟨c • u.lineExp⟩⟩

@[simp] theorem zero_lineExp : (0 : TransmPlan N).lineExp n m = 0 := rfl
@[simp] theorem add_lineExp : (u + v).lineExp n m = u.lineExp n m + v.lineExp n m := rfl
@[simp] theorem sub_lineExp : (u - v).lineExp n m = u.lineExp n m - v.lineExp n m := rfl
@[simp] theorem neg_lineExp : (-u).lineExp n m = -u.lineExp n m := rfl
@[simp] theorem smul_lineExp (c : ℝ) : (c • u).lineExp n m = c * u.lineExp n m := rfl

/-- Additive commutative group structure on `TransmPlan N`. -/
instance : AddCommGroup (TransmPlan N) where
  zero := 0; add := (· + ·); neg := (- ·); sub := (· - ·)
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc u v w := by ext n m; exact add_assoc _ _ _
  zero_add u := by ext n m; exact zero_add _
  add_zero u := by ext n m; exact add_zero _
  neg_add_cancel u := by ext n m; exact neg_add_cancel _
  add_comm u v := by ext n m; exact add_comm _ _
  sub_eq_add_neg u v := by ext n m; exact sub_eq_add_neg _ _

/-- Real vector space structure on `TransmPlan N`. -/
instance : Module ℝ (TransmPlan N) where
  one_smul u := by ext n m; exact one_smul ℝ _
  mul_smul a b u := by ext n m; exact mul_smul a b _
  smul_zero a := by ext n m; exact smul_zero a
  smul_add a u v := by ext n m; exact smul_add a _ _
  add_smul a b u := by ext n m; exact add_smul a b _
  zero_smul u := by ext n m; exact zero_smul ℝ _

end TransmPlanAlgebra

/-- Lower-level primal decision variables for generation, demand, flows, and capacity expansion. -/
@[ext]
structure MarketVars (N S E R I : Type*) (nT : ℕ) where
  /-- Conventional generation $g^e_{s,t,n,i}$ (MWh). -/
  convGen : S → Fin nT → N → I → E → ℝ
  /-- Variable renewable generation $g^r_{s,t,n,i}$ (MWh). -/
  vreGen : S → Fin nT → N → I → R → ℝ
  /-- Consumed electricity demand $q_{s,t,n}$ (MWh). -/
  demand : S → Fin nT → N → ℝ
  /-- Directed power flow $f_{s,t,n,m}$ from node $n$ to node $m$ (MWh). -/
  flow : S → Fin nT → N → N → ℝ
  /-- Added conventional generation capacity $\overline{g}^{e+}_{n,i}$ (MW). -/
  convExp : N → I → E → ℝ
  /-- Added VRE generation capacity $\overline{g}^{r+}_{n,i}$ (MW). -/
  vreExp : N → I → R → ℝ

section MarketVarsAlgebra
variable {N S E R I : Type*} {nT : ℕ}
variable (c : ℝ) (x y : MarketVars N S E R I nT)
variable (s : S) (t : Fin nT) (n m : N) (i : I) (e : E) (r : R)

/-- Pointwise zero lower-level primal variable vector. -/
instance : Zero (MarketVars N S E R I nT) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
/-- Pointwise sum of two lower-level primal variable vectors. -/
instance : Add (MarketVars N S E R I nT) :=
  ⟨fun x y ↦ ⟨x.convGen + y.convGen, x.vreGen + y.vreGen, x.demand + y.demand,
    x.flow + y.flow, x.convExp + y.convExp, x.vreExp + y.vreExp⟩⟩
/-- Pointwise negation of a lower-level primal variable vector. -/
instance : Neg (MarketVars N S E R I nT) :=
  ⟨fun x ↦ ⟨-x.convGen, -x.vreGen, -x.demand, -x.flow, -x.convExp, -x.vreExp⟩⟩
/-- Pointwise difference of two lower-level primal variable vectors. -/
instance : Sub (MarketVars N S E R I nT) :=
  ⟨fun x y ↦ ⟨x.convGen - y.convGen, x.vreGen - y.vreGen, x.demand - y.demand,
    x.flow - y.flow, x.convExp - y.convExp, x.vreExp - y.vreExp⟩⟩
/-- Pointwise real scalar multiplication on lower-level primal variable vectors. -/
instance : SMul ℝ (MarketVars N S E R I nT) :=
  ⟨fun c x ↦ ⟨c • x.convGen, c • x.vreGen, c • x.demand,
    c • x.flow, c • x.convExp, c • x.vreExp⟩⟩

@[simp] theorem zero_convGen : (0 : MarketVars N S E R I nT).convGen s t n i e = 0 := rfl
@[simp] theorem zero_vreGen : (0 : MarketVars N S E R I nT).vreGen s t n i r = 0 := rfl
@[simp] theorem zero_demand : (0 : MarketVars N S E R I nT).demand s t n = 0 := rfl
@[simp] theorem zero_flow : (0 : MarketVars N S E R I nT).flow s t n m = 0 := rfl
@[simp] theorem zero_convExp : (0 : MarketVars N S E R I nT).convExp n i e = 0 := rfl
@[simp] theorem zero_vreExp : (0 : MarketVars N S E R I nT).vreExp n i r = 0 := rfl
@[simp] theorem add_convGen :
    (x + y).convGen s t n i e = x.convGen s t n i e + y.convGen s t n i e := rfl
@[simp] theorem add_vreGen :
    (x + y).vreGen s t n i r = x.vreGen s t n i r + y.vreGen s t n i r := rfl
@[simp] theorem add_demand : (x + y).demand s t n = x.demand s t n + y.demand s t n := rfl
@[simp] theorem add_flow : (x + y).flow s t n m = x.flow s t n m + y.flow s t n m := rfl
@[simp] theorem add_convExp : (x + y).convExp n i e = x.convExp n i e + y.convExp n i e := rfl
@[simp] theorem add_vreExp : (x + y).vreExp n i r = x.vreExp n i r + y.vreExp n i r := rfl
@[simp] theorem sub_convGen :
    (x - y).convGen s t n i e = x.convGen s t n i e - y.convGen s t n i e := rfl
@[simp] theorem sub_vreGen :
    (x - y).vreGen s t n i r = x.vreGen s t n i r - y.vreGen s t n i r := rfl
@[simp] theorem sub_demand : (x - y).demand s t n = x.demand s t n - y.demand s t n := rfl
@[simp] theorem sub_flow : (x - y).flow s t n m = x.flow s t n m - y.flow s t n m := rfl
@[simp] theorem sub_convExp : (x - y).convExp n i e = x.convExp n i e - y.convExp n i e := rfl
@[simp] theorem sub_vreExp : (x - y).vreExp n i r = x.vreExp n i r - y.vreExp n i r := rfl
@[simp] theorem neg_convGen : (-x).convGen s t n i e = -x.convGen s t n i e := rfl
@[simp] theorem neg_vreGen : (-x).vreGen s t n i r = -x.vreGen s t n i r := rfl
@[simp] theorem neg_demand : (-x).demand s t n = -x.demand s t n := rfl
@[simp] theorem neg_flow : (-x).flow s t n m = -x.flow s t n m := rfl
@[simp] theorem neg_convExp : (-x).convExp n i e = -x.convExp n i e := rfl
@[simp] theorem neg_vreExp : (-x).vreExp n i r = -x.vreExp n i r := rfl
@[simp] theorem smul_convGen : (c • x).convGen s t n i e = c * x.convGen s t n i e := rfl
@[simp] theorem smul_vreGen : (c • x).vreGen s t n i r = c * x.vreGen s t n i r := rfl
@[simp] theorem smul_demand : (c • x).demand s t n = c * x.demand s t n := rfl
@[simp] theorem smul_flow : (c • x).flow s t n m = c * x.flow s t n m := rfl
@[simp] theorem smul_convExp : (c • x).convExp n i e = c * x.convExp n i e := rfl
@[simp] theorem smul_vreExp : (c • x).vreExp n i r = c * x.vreExp n i r := rfl

/-- Additive commutative group structure on `MarketVars N S E R I nT`. -/
instance : AddCommGroup (MarketVars N S E R I nT) where
  zero := 0; add := (· + ·); neg := (- ·); sub := (· - ·)
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _

/-- Real vector space structure on `MarketVars N S E R I nT`. -/
instance : Module ℝ (MarketVars N S E R I nT) where
  one_smul x := by ext <;> exact one_smul ℝ _
  mul_smul a b x := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a x y := by ext <;> exact smul_add a _ _
  add_smul a b x := by ext <;> exact add_smul a b _
  zero_smul x := by ext <;> exact zero_smul ℝ _

end MarketVarsAlgebra

/-- Lower-level KKT dual multipliers for power balance, budgets, capacity, ramping, flows, and
non-negativity constraints. -/
@[ext]
structure MarketDuals (N S E R I : Type*) (nT : ℕ) where
  /-- Shadow price $\theta_{s,t,n}$ on the nodal power balance equation. -/
  theta : S → Fin nT → N → ℝ
  /-- Multiplier $\beta^{g+}_i$ on the generation expansion budget for producer $i$. -/
  betaGenBudget : I → ℝ
  /-- Multiplier $\beta^r_{s,t,n,i}$ on the VRE generation capacity bound. -/
  betaVRECap : S → Fin nT → N → I → R → ℝ
  /-- Multiplier $\beta^e_{s,t,n,i}$ on the conventional generation capacity bound. -/
  betaConvCap : S → Fin nT → N → I → E → ℝ
  /-- Multiplier $\beta^{up,e}_{s,t,n,i}$ on the conventional ramp-up constraint. -/
  betaRampUp : S → Fin nT → N → I → E → ℝ
  /-- Multiplier $\beta^{down,e}_{s,t,n,i}$ on the conventional ramp-down constraint. -/
  betaRampDown : S → Fin nT → N → I → E → ℝ
  /-- Multiplier $\beta^{f_1}_{s,t,n,m}$ on the upper transmission flow bound. -/
  betaFlowUpper : S → Fin nT → N → N → ℝ
  /-- Multiplier $\beta^{f_2}_{s,t,n,m}$ on the lower transmission flow bound. -/
  betaFlowLower : S → Fin nT → N → N → ℝ
  /-- Multiplier $\lambda^f_{s,t,n,m}$ on the lower-triangular flow-zeroing equality ($m \le n$). -/
  lamFlowZero : S → Fin nT → N → N → ℝ
  /-- Multiplier $\lambda^{e+}_{n,i}$ on non-negativity of conventional capacity expansion. -/
  lamConvExp : N → I → E → ℝ
  /-- Multiplier $\lambda^{r+}_{n,i}$ on non-negativity of VRE capacity expansion. -/
  lamVREExp : N → I → R → ℝ
  /-- Multiplier on non-negativity of demand $q_{s,t,n} \ge 0$. -/
  lamDemand : S → Fin nT → N → ℝ
  /-- Multiplier $\lambda^e_{s,t,n,i}$ on non-negativity of conventional generation. -/
  lamConvGen : S → Fin nT → N → I → E → ℝ
  /-- Multiplier $\lambda^r_{s,t,n,i}$ on non-negativity of VRE generation. -/
  lamVREGen : S → Fin nT → N → I → R → ℝ

section MarketDualsZero
variable {N S E R I : Type*} {nT : ℕ} (s : S) (t : Fin nT) (n m : N) (i : I) (e : E) (r : R)

/-- Pointwise zero dual variable vector. -/
instance : Zero (MarketDuals N S E R I nT) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

@[simp] theorem zero_theta : (0 : MarketDuals N S E R I nT).theta s t n = 0 := rfl
@[simp] theorem zero_betaGenBudget : (0 : MarketDuals N S E R I nT).betaGenBudget i = 0 := rfl
@[simp] theorem zero_betaVRECap : (0 : MarketDuals N S E R I nT).betaVRECap s t n i r = 0 := rfl
@[simp] theorem zero_betaConvCap : (0 : MarketDuals N S E R I nT).betaConvCap s t n i e = 0 := rfl
@[simp] theorem zero_betaRampUp : (0 : MarketDuals N S E R I nT).betaRampUp s t n i e = 0 := rfl
@[simp] theorem zero_betaRampDown :
    (0 : MarketDuals N S E R I nT).betaRampDown s t n i e = 0 := rfl
@[simp] theorem zero_betaFlowUpper :
    (0 : MarketDuals N S E R I nT).betaFlowUpper s t n m = 0 := rfl
@[simp] theorem zero_betaFlowLower :
    (0 : MarketDuals N S E R I nT).betaFlowLower s t n m = 0 := rfl
@[simp] theorem zero_lamFlowZero : (0 : MarketDuals N S E R I nT).lamFlowZero s t n m = 0 := rfl
@[simp] theorem zero_lamConvExp : (0 : MarketDuals N S E R I nT).lamConvExp n i e = 0 := rfl
@[simp] theorem zero_lamVREExp : (0 : MarketDuals N S E R I nT).lamVREExp n i r = 0 := rfl
@[simp] theorem zero_lamDemand : (0 : MarketDuals N S E R I nT).lamDemand s t n = 0 := rfl
@[simp] theorem zero_lamConvGen : (0 : MarketDuals N S E R I nT).lamConvGen s t n i e = 0 := rfl
@[simp] theorem zero_lamVREGen : (0 : MarketDuals N S E R I nT).lamVREGen s t n i r = 0 := rfl

end MarketDualsZero
end CoreStructures

/-! ### 2. Policy Transformations and Line Capacities -/

section PolicyTransformations

variable {N S E R I : Type*} {nT : ℕ}

/-- Total transmission line capacity $\overline{L}_{n,m} + l^+_{n,m}$ under expansion plan `u`. -/
def lineTotalCap (params : MarketParams N S E R I nT) (u : TransmPlan N) (n m : N) : ℝ :=
  params.lineInitCap n m + u.lineExp n m

theorem lineTotalCap_def (params : MarketParams N S E R I nT) (u : TransmPlan N) (n m : N) :
    lineTotalCap params u n m = params.lineInitCap n m + u.lineExp n m := rfl

@[simp] theorem lineTotalCap_zero (params : MarketParams N S E R I nT) (n m : N) :
    lineTotalCap params 0 n m = params.lineInitCap n m := by simp [lineTotalCap_def]

/-- Apply nodal VRE investment incentive `δ : N → ℝ` (subsidizing a fraction `δ n` of the VRE
capacity investment cost $I^r_{n,i}$ at node `n`). -/
def applyVREIncentive (δ : N → ℝ) (params : MarketParams N S E R I nT) :
    MarketParams N S E R I nT :=
  { params with vreInvCost := fun n i r ↦ (1 - δ n) * params.vreInvCost n i r }

section VREIncentive
variable (δ : N → ℝ) (params : MarketParams N S E R I nT)
theorem applyVREIncentive_def : applyVREIncentive δ params =
    { params with vreInvCost := fun n i r ↦ (1 - δ n) * params.vreInvCost n i r } := rfl
@[simp] theorem applyVREIncentive_hours : (applyVREIncentive δ params).hours = params.hours := rfl
@[simp] theorem applyVREIncentive_prob : (applyVREIncentive δ params).prob = params.prob := rfl
@[simp] theorem applyVREIncentive_demandSlope :
    (applyVREIncentive δ params).demandSlope = params.demandSlope := rfl
@[simp] theorem applyVREIncentive_demandIntercept :
    (applyVREIncentive δ params).demandIntercept = params.demandIntercept := rfl
@[simp] theorem applyVREIncentive_genBudget :
    (applyVREIncentive δ params).genBudget = params.genBudget := rfl
@[simp] theorem applyVREIncentive_convMaintCost :
    (applyVREIncentive δ params).convMaintCost = params.convMaintCost := rfl
@[simp] theorem applyVREIncentive_convOpCost :
    (applyVREIncentive δ params).convOpCost = params.convOpCost := rfl
@[simp] theorem applyVREIncentive_convInitCap :
    (applyVREIncentive δ params).convInitCap = params.convInitCap := rfl
@[simp] theorem applyVREIncentive_convInvCost :
    (applyVREIncentive δ params).convInvCost = params.convInvCost := rfl
@[simp] theorem applyVREIncentive_rampUpRate :
    (applyVREIncentive δ params).rampUpRate = params.rampUpRate := rfl
@[simp] theorem applyVREIncentive_rampDownRate :
    (applyVREIncentive δ params).rampDownRate = params.rampDownRate := rfl
@[simp] theorem applyVREIncentive_carbonTax :
    (applyVREIncentive δ params).carbonTax = params.carbonTax := rfl
@[simp] theorem applyVREIncentive_vreMaintCost :
    (applyVREIncentive δ params).vreMaintCost = params.vreMaintCost := rfl
@[simp] theorem applyVREIncentive_vreInitCap :
    (applyVREIncentive δ params).vreInitCap = params.vreInitCap := rfl
@[simp] theorem applyVREIncentive_vreInvCost (n : N) (i : I) (r : R) :
    (applyVREIncentive δ params).vreInvCost n i r = (1 - δ n) * params.vreInvCost n i r := rfl
@[simp] theorem applyVREIncentive_vreAvail :
    (applyVREIncentive δ params).vreAvail = params.vreAvail := rfl
@[simp] theorem applyVREIncentive_lineInitCap :
    (applyVREIncentive δ params).lineInitCap = params.lineInitCap := rfl
@[simp] theorem applyVREIncentive_lineMaintCost :
    (applyVREIncentive δ params).lineMaintCost = params.lineMaintCost := rfl
@[simp] theorem applyVREIncentive_lineInvCost :
    (applyVREIncentive δ params).lineInvCost = params.lineInvCost := rfl
@[simp] theorem applyVREIncentive_transmBudget :
    (applyVREIncentive δ params).transmBudget = params.transmBudget := rfl
end VREIncentive

/-- Zero VRE incentive leaves `params` unchanged. -/
@[simp] theorem applyVREIncentive_zero (params : MarketParams N S E R I nT) :
    applyVREIncentive 0 params = params := by ext <;> simp

/-- A 100% VRE investment incentive reduces all VRE investment costs to zero. -/
theorem applyVREIncentive_const_one (params : MarketParams N S E R I nT) (n : N) (i : I) (r : R) :
    (applyVREIncentive (fun _ ↦ 1) params).vreInvCost n i r = 0 := by simp

/-- A 10% VRE investment incentive leaves 90% of the VRE investment cost to be paid. -/
theorem applyVREIncentive_const_ten_pct (params : MarketParams N S E R I nT)
    (n : N) (i : I) (r : R) :
    (applyVREIncentive (fun _ ↦ (1 / 10 : ℝ)) params).vreInvCost n i r =
      (9 / 10 : ℝ) * params.vreInvCost n i r := by
  rw [applyVREIncentive_vreInvCost]; norm_num

/-- Apply percentage nodal VRE investment incentive `incPct : N → ℝ` (subsidizing `INC_n / 100`
of the VRE capacity investment cost $I^r_{n,i}$ at node `n`, leaving factor `1 - incPct n / 100`).
-/
noncomputable def applyVREIncentivePct (incPct : N → ℝ) (params : MarketParams N S E R I nT) :
    MarketParams N S E R I nT :=
  applyVREIncentive (fun n ↦ incPct n / 100) params

theorem applyVREIncentivePct_def (incPct : N → ℝ) (params : MarketParams N S E R I nT) :
    applyVREIncentivePct incPct params =
      { params with vreInvCost := fun n i r ↦ (1 - incPct n / 100) * params.vreInvCost n i r } :=
  rfl

@[simp] theorem applyVREIncentivePct_eq (incPct : N → ℝ) (params : MarketParams N S E R I nT) :
    applyVREIncentivePct incPct params = applyVREIncentive (fun n ↦ incPct n / 100) params := rfl

theorem applyVREIncentivePct_vreInvCost (incPct : N → ℝ)
    (params : MarketParams N S E R I nT) (n : N) (i : I) (r : R) :
    (applyVREIncentivePct incPct params).vreInvCost n i r =
      (1 - incPct n / 100) * params.vreInvCost n i r := rfl

/-- Zero percentage VRE incentive leaves `params` unchanged. -/
theorem applyVREIncentivePct_zero (params : MarketParams N S E R I nT) :
    applyVREIncentivePct 0 params = params := by
  simp only [applyVREIncentivePct_eq, Pi.zero_apply, zero_div]
  exact applyVREIncentive_zero params

/-- A 10% VRE investment incentive leaves 90% of the VRE investment cost to be paid. -/
theorem applyVREIncentivePct_const_ten (params : MarketParams N S E R I nT)
    (n : N) (i : I) (r : R) :
    (applyVREIncentivePct (fun _ ↦ (10 : ℝ)) params).vreInvCost n i r =
      (9 / 10 : ℝ) * params.vreInvCost n i r := by
  rw [applyVREIncentivePct_vreInvCost]; norm_num

/-- Replace the carbon tax profile in `params` with `tax`. -/
def withCarbonTax (tax : E → ℝ) (params : MarketParams N S E R I nT) :
    MarketParams N S E R I nT :=
  { params with carbonTax := tax }

section CarbonTax
variable (tax : E → ℝ) (params : MarketParams N S E R I nT)
theorem withCarbonTax_def :
    withCarbonTax tax params = { params with carbonTax := tax } := rfl
@[simp] theorem withCarbonTax_hours : (withCarbonTax tax params).hours = params.hours := rfl
@[simp] theorem withCarbonTax_prob : (withCarbonTax tax params).prob = params.prob := rfl
@[simp] theorem withCarbonTax_demandSlope :
    (withCarbonTax tax params).demandSlope = params.demandSlope := rfl
@[simp] theorem withCarbonTax_demandIntercept :
    (withCarbonTax tax params).demandIntercept = params.demandIntercept := rfl
@[simp] theorem withCarbonTax_genBudget :
    (withCarbonTax tax params).genBudget = params.genBudget := rfl
@[simp] theorem withCarbonTax_convMaintCost :
    (withCarbonTax tax params).convMaintCost = params.convMaintCost := rfl
@[simp] theorem withCarbonTax_convOpCost :
    (withCarbonTax tax params).convOpCost = params.convOpCost := rfl
@[simp] theorem withCarbonTax_convInitCap :
    (withCarbonTax tax params).convInitCap = params.convInitCap := rfl
@[simp] theorem withCarbonTax_convInvCost :
    (withCarbonTax tax params).convInvCost = params.convInvCost := rfl
@[simp] theorem withCarbonTax_rampUpRate :
    (withCarbonTax tax params).rampUpRate = params.rampUpRate := rfl
@[simp] theorem withCarbonTax_rampDownRate :
    (withCarbonTax tax params).rampDownRate = params.rampDownRate := rfl
@[simp] theorem withCarbonTax_carbonTax : (withCarbonTax tax params).carbonTax = tax := rfl
@[simp] theorem withCarbonTax_vreMaintCost :
    (withCarbonTax tax params).vreMaintCost = params.vreMaintCost := rfl
@[simp] theorem withCarbonTax_vreInitCap :
    (withCarbonTax tax params).vreInitCap = params.vreInitCap := rfl
@[simp] theorem withCarbonTax_vreInvCost :
    (withCarbonTax tax params).vreInvCost = params.vreInvCost := rfl
@[simp] theorem withCarbonTax_vreAvail :
    (withCarbonTax tax params).vreAvail = params.vreAvail := rfl
@[simp] theorem withCarbonTax_lineInitCap :
    (withCarbonTax tax params).lineInitCap = params.lineInitCap := rfl
@[simp] theorem withCarbonTax_lineMaintCost :
    (withCarbonTax tax params).lineMaintCost = params.lineMaintCost := rfl
@[simp] theorem withCarbonTax_lineInvCost :
    (withCarbonTax tax params).lineInvCost = params.lineInvCost := rfl
@[simp] theorem withCarbonTax_transmBudget :
    (withCarbonTax tax params).transmBudget = params.transmBudget := rfl
end CarbonTax

/-- Replace the transmission budget `teb` and generation expansion budgets `geb` in `params`. -/
def withBudgets (teb : ℝ) (geb : I → ℝ) (params : MarketParams N S E R I nT) :
    MarketParams N S E R I nT :=
  { params with transmBudget := teb, genBudget := geb }

section Budgets
variable (teb : ℝ) (geb : I → ℝ) (params : MarketParams N S E R I nT)
theorem withBudgets_def :
    withBudgets teb geb params = { params with transmBudget := teb, genBudget := geb } := rfl
@[simp] theorem withBudgets_hours : (withBudgets teb geb params).hours = params.hours := rfl
@[simp] theorem withBudgets_prob : (withBudgets teb geb params).prob = params.prob := rfl
@[simp] theorem withBudgets_demandSlope :
    (withBudgets teb geb params).demandSlope = params.demandSlope := rfl
@[simp] theorem withBudgets_demandIntercept :
    (withBudgets teb geb params).demandIntercept = params.demandIntercept := rfl
@[simp] theorem withBudgets_genBudget : (withBudgets teb geb params).genBudget = geb := rfl
@[simp] theorem withBudgets_convMaintCost :
    (withBudgets teb geb params).convMaintCost = params.convMaintCost := rfl
@[simp] theorem withBudgets_convOpCost :
    (withBudgets teb geb params).convOpCost = params.convOpCost := rfl
@[simp] theorem withBudgets_convInitCap :
    (withBudgets teb geb params).convInitCap = params.convInitCap := rfl
@[simp] theorem withBudgets_convInvCost :
    (withBudgets teb geb params).convInvCost = params.convInvCost := rfl
@[simp] theorem withBudgets_rampUpRate :
    (withBudgets teb geb params).rampUpRate = params.rampUpRate := rfl
@[simp] theorem withBudgets_rampDownRate :
    (withBudgets teb geb params).rampDownRate = params.rampDownRate := rfl
@[simp] theorem withBudgets_carbonTax :
    (withBudgets teb geb params).carbonTax = params.carbonTax := rfl
@[simp] theorem withBudgets_vreMaintCost :
    (withBudgets teb geb params).vreMaintCost = params.vreMaintCost := rfl
@[simp] theorem withBudgets_vreInitCap :
    (withBudgets teb geb params).vreInitCap = params.vreInitCap := rfl
@[simp] theorem withBudgets_vreInvCost :
    (withBudgets teb geb params).vreInvCost = params.vreInvCost := rfl
@[simp] theorem withBudgets_vreAvail :
    (withBudgets teb geb params).vreAvail = params.vreAvail := rfl
@[simp] theorem withBudgets_lineInitCap :
    (withBudgets teb geb params).lineInitCap = params.lineInitCap := rfl
@[simp] theorem withBudgets_lineMaintCost :
    (withBudgets teb geb params).lineMaintCost = params.lineMaintCost := rfl
@[simp] theorem withBudgets_lineInvCost :
    (withBudgets teb geb params).lineInvCost = params.lineInvCost := rfl
@[simp] theorem withBudgets_transmBudget :
    (withBudgets teb geb params).transmBudget = teb := rfl
end Budgets

end PolicyTransformations

/-! ### 3. Canonical Transmission Network Topology -/

section LineTopology

variable {N S E R I : Type*} {nT : ℕ} [LinearOrder N] (params : MarketParams N S E R I nT)

/-- Undirected `SimpleGraph N` induced by pre-installed transmission lines with strictly positive
initial capacity `0 < params.lineInitCap n m` on ordered pairs `n < m`. -/
def installedLineGraph : SimpleGraph N :=
  SimpleGraph.fromRel (fun n m ↦ n < m ∧ 0 < params.lineInitCap n m)

theorem installedLineGraph_def : installedLineGraph params =
    SimpleGraph.fromRel (fun n m ↦ n < m ∧ 0 < params.lineInitCap n m) := rfl

@[simp] theorem installedLineGraph_adj (n m : N) :
    (installedLineGraph params).Adj n m ↔
      (n < m ∧ 0 < params.lineInitCap n m) ∨ (m < n ∧ 0 < params.lineInitCap m n) := by
  rw [installedLineGraph_def, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim (fun h1 ↦ h1.1.ne) (fun h2 ↦ h2.1.ne'), h⟩⟩

/-- Undirected `SimpleGraph N` induced by expanded transmission lines with strictly positive total
capacity `0 < lineTotalCap params u n m` on ordered pairs `n < m`. -/
def expandedLineGraph (u : TransmPlan N) : SimpleGraph N :=
  SimpleGraph.fromRel (fun n m ↦ n < m ∧ 0 < lineTotalCap params u n m)

theorem expandedLineGraph_def (u : TransmPlan N) : expandedLineGraph params u =
    SimpleGraph.fromRel (fun n m ↦ n < m ∧ 0 < lineTotalCap params u n m) := rfl

@[simp] theorem expandedLineGraph_adj (u : TransmPlan N) (n m : N) :
    (expandedLineGraph params u).Adj n m ↔
      (n < m ∧ 0 < lineTotalCap params u n m) ∨ (m < n ∧ 0 < lineTotalCap params u m n) := by
  rw [expandedLineGraph_def, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim (fun h1 ↦ h1.1.ne) (fun h2 ↦ h2.1.ne'), h⟩⟩

@[simp] theorem expandedLineGraph_zero :
    expandedLineGraph params 0 = installedLineGraph params := by
  ext n m; simp

/-- Nonnegative line expansion enlarges the active transmission graph. -/
theorem installedLineGraph_le_expandedLineGraph (u : TransmPlan N) (hu : ∀ n m, 0 ≤ u.lineExp n m) :
    installedLineGraph params ≤ expandedLineGraph params u := by
  intro n m hadj
  simp only [installedLineGraph_adj, expandedLineGraph_adj, lineTotalCap_def] at hadj ⊢
  rcases hadj with ⟨hlt, hcap⟩ | ⟨hlt, hcap⟩
  · exact Or.inl ⟨hlt, by linarith [hu n m]⟩
  · exact Or.inr ⟨hlt, by linarith [hu m n]⟩

/-- Two ordered nodes joined by a positively capacitated line are reachable in
`expandedLineGraph params u`. -/
theorem expandedLineGraph_reachable_of_lt (u : TransmPlan N) {n m : N} (hnm : n < m)
    (hcap : 0 < lineTotalCap params u n m) : (expandedLineGraph params u).Reachable n m :=
  SimpleGraph.Adj.reachable ((expandedLineGraph_adj params u n m).mpr (Or.inl ⟨hnm, hcap⟩))

/-- Any node function constant across every positively capacitated ordered edge `a < b` agrees at
any two nodes reachable in `expandedLineGraph params u`. -/
theorem eq_of_expandedLineGraph_reachable {β : Type*} (u : TransmPlan N) (θ : N → β)
    (hθ : ∀ a b, a < b → 0 < lineTotalCap params u a b → θ a = θ b)
    {n m : N} (hreach : (expandedLineGraph params u).Reachable n m) : θ n = θ m := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    rw [expandedLineGraph_adj] at hadj
    exact (hadj.elim (fun h ↦ hθ a b h.1 h.2) (fun h ↦ (hθ b a h.1 h.2).symm)).trans ih

/-- On a connected transmission network, any node function constant across every positively
capacitated ordered edge `a < b` is globally constant across all nodes. -/
theorem eq_of_expandedLineGraph_connected {β : Type*} (u : TransmPlan N)
    (hconn : (expandedLineGraph params u).Connected) (θ : N → β)
    (hθ : ∀ a b, a < b → 0 < lineTotalCap params u a b → θ a = θ b) (n m : N) : θ n = θ m :=
  eq_of_expandedLineGraph_reachable params u θ hθ (hconn.preconnected n m)

end LineTopology

/-! ### 4. Flow Conservation and Divergence Identities -/

section FlowIdentities

variable {N R : Type*} [Fintype N] [LinearOrder N] [Ring R]

/-- Net power outflow from node `n` under oriented flow matrix `f : N → N → R` supported on
upper-triangular pairs `n < m`: $\sum_{m > n} f_{n,m} - \sum_{m < n} f_{m,n}$. -/
def netOutflow (f : N → N → R) (n : N) : R :=
  (∑ m ∈ Finset.univ.filter (n < ·), f n m) - (∑ m ∈ Finset.univ.filter (· < n), f m n)

theorem netOutflow_def (f : N → N → R) (n : N) : netOutflow f n =
    (∑ m ∈ Finset.univ.filter (n < ·), f n m) - (∑ m ∈ Finset.univ.filter (· < n), f m n) := rfl

@[simp] theorem netOutflow_zero (n : N) : netOutflow (0 : N → N → R) n = 0 := by
  simp [netOutflow_def]
theorem netOutflow_add (f g : N → N → R) (n : N) :
    netOutflow (f + g) n = netOutflow f n + netOutflow g n := by
  simp only [netOutflow_def, Pi.add_apply, Finset.sum_add_distrib]; abel
theorem netOutflow_sub (f g : N → N → R) (n : N) :
    netOutflow (f - g) n = netOutflow f n - netOutflow g n := by
  simp only [netOutflow_def, Pi.sub_apply, Finset.sum_sub_distrib]; abel
theorem netOutflow_neg (f : N → N → R) (n : N) : netOutflow (-f) n = -netOutflow f n := by
  simp only [netOutflow_def, Pi.neg_apply, Finset.sum_neg_distrib]; abel
theorem netOutflow_smul {α : Type*} [DistribSMul α R] (c : α) (f : N → N → R) (n : N) :
    netOutflow (c • f) n = c • netOutflow f n := by
  simp only [netOutflow_def, Pi.smul_apply, ← Finset.smul_sum, smul_sub]

/-- Indicator-sum expansion of `netOutflow f n`. -/
theorem netOutflow_eq_ite (f : N → N → R) (n : N) : netOutflow f n =
    (∑ m : N, if n < m then f n m else 0) - (∑ m : N, if m < n then f m n else 0) := by
  simp only [netOutflow_def, Finset.sum_filter]

/-- Total net outflow across all nodes vanishes identically (discrete divergence theorem). -/
theorem sum_netOutflow_eq_zero (f : N → N → R) : ∑ n : N, netOutflow f n = 0 := by
  simp only [netOutflow_eq_ite, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun n m ↦ if m < n then f m n else 0)]
  exact sub_self _

/-- Discrete integration-by-parts (dual pairing) identity for nodal weights `θ` and `netOutflow`. -/
theorem sum_mul_netOutflow_eq (θ : N → R) (f : N → N → R) :
    ∑ n : N, θ n * netOutflow f n =
      ∑ n : N, ∑ m ∈ Finset.univ.filter (n < ·), (θ n - θ m) * f n m := by
  simp only [netOutflow_eq_ite, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun n m ↦ if m < n then θ n * f m n else 0)]
  simp only [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> simp [sub_mul]

end FlowIdentities

/-! ### 5. Demand Surplus, Prices, Generation Totals, and Welfare Objectives -/

noncomputable section Objectives

variable {N S E R I : Type*} {nT : ℕ}

/-- Linear inverse-demand price $D^{int}_{s,t,n} - D^{slp}_{s,t,n} (q / T_t)$ (EUR/MWh). -/
def invDemandPrice (params : MarketParams N S E R I nT) (s : S) (t : Fin nT) (n : N)
    (q : ℝ) : ℝ :=
  params.demandIntercept s t n - params.demandSlope s t n * (q / params.hours t)

theorem invDemandPrice_def (params : MarketParams N S E R I nT) (s : S) (t : Fin nT) (n : N)
    (q : ℝ) : invDemandPrice params s t n q =
    params.demandIntercept s t n - params.demandSlope s t n * (q / params.hours t) := rfl

/-- Gross consumer surplus $D^{int}_{s,t,n} q - \frac{1}{2} D^{slp}_{s,t,n} q^2 / T_t$. -/
def demandSurplus (params : MarketParams N S E R I nT) (s : S) (t : Fin nT) (n : N)
    (q : ℝ) : ℝ :=
  params.demandIntercept s t n * q -
    (1 / 2 : ℝ) * params.demandSlope s t n * (q ^ 2 / params.hours t)

theorem demandSurplus_def (params : MarketParams N S E R I nT) (s : S) (t : Fin nT) (n : N)
    (q : ℝ) : demandSurplus params s t n q = params.demandIntercept s t n * q -
    (1 / 2 : ℝ) * params.demandSlope s t n * (q ^ 2 / params.hours t) := rfl

@[simp] theorem demandSurplus_zero (params : MarketParams N S E R I nT) (s : S) (t : Fin nT)
    (n : N) : demandSurplus params s t n 0 = 0 := by simp [demandSurplus_def]

/-- Factored price-times-quantity representation of gross consumer surplus. -/
theorem demandSurplus_eq_mul (params : MarketParams N S E R I nT) (s : S) (t : Fin nT) (n : N)
    (q : ℝ) : demandSurplus params s t n q =
    (params.demandIntercept s t n -
      (1 / 2 : ℝ) * params.demandSlope s t n * (q / params.hours t)) * q := by
  rw [demandSurplus_def]; ring

/-- Concavity inequality for `demandSurplus` when `0 < params.hours t` and
`0 ≤ params.demandSlope s t n`. -/
theorem demandSurplus_combo_ge (params : MarketParams N S E R I nT) (s : S) (t : Fin nT) (n : N)
    (ht : 0 < params.hours t) (hslope : 0 ≤ params.demandSlope s t n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (q₁ q₂ : ℝ) :
    a * demandSurplus params s t n q₁ + b * demandSurplus params s t n q₂ ≤
      demandSurplus params s t n (a * q₁ + b * q₂) := by
  have hsq : a * q₁ ^ 2 + b * q₂ ^ 2 - (a * q₁ + b * q₂) ^ 2 = a * b * (q₁ - q₂) ^ 2 := by
    rw [← one_mul (a * q₁ ^ 2 + b * q₂ ^ 2), ← hab]; ring
  have hquad : 0 ≤ (1 / 2 : ℝ) * params.demandSlope s t n / params.hours t *
      (a * b * (q₁ - q₂) ^ 2) := by positivity
  have hdiff : demandSurplus params s t n (a * q₁ + b * q₂) -
      (a * demandSurplus params s t n q₁ + b * demandSurplus params s t n q₂) =
      (1 / 2 : ℝ) * params.demandSlope s t n / params.hours t *
        (a * q₁ ^ 2 + b * q₂ ^ 2 - (a * q₁ + b * q₂) ^ 2) := by
    simp only [demandSurplus_def]; ring
  linarith [hsq ▸ hdiff]

/-- Total electricity demand across all scenarios, time periods, and nodes (MWh). -/
def totalDemand [Fintype N] [Fintype S] (vars : MarketVars N S E R I nT) : ℝ :=
  ∑ s : S, ∑ t : Fin nT, ∑ n : N, vars.demand s t n

theorem totalDemand_def [Fintype N] [Fintype S] (vars : MarketVars N S E R I nT) :
    totalDemand vars = ∑ s : S, ∑ t : Fin nT, ∑ n : N, vars.demand s t n := rfl

/-- Total conventional generation across all scenarios, periods, nodes, companies, and types. -/
def totalConvGen [Fintype N] [Fintype S] [Fintype E] [Fintype I]
    (vars : MarketVars N S E R I nT) : ℝ :=
  ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, vars.convGen s t n i e

theorem totalConvGen_def [Fintype N] [Fintype S] [Fintype E] [Fintype I]
    (vars : MarketVars N S E R I nT) : totalConvGen vars =
    ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, vars.convGen s t n i e := rfl

/-- Total VRE generation across all scenarios, periods, nodes, companies, and VRE types. -/
def totalVREGen [Fintype N] [Fintype S] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) : ℝ :=
  ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R, vars.vreGen s t n i r

theorem totalVREGen_def [Fintype N] [Fintype S] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) : totalVREGen vars =
    ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R, vars.vreGen s t n i r := rfl

/-- Total electricity generation `totalConvGen vars + totalVREGen vars` (MWh). -/
def totalGen [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) : ℝ :=
  totalConvGen vars + totalVREGen vars

theorem totalGen_def [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) :
    totalGen vars = totalConvGen vars + totalVREGen vars := rfl

/-- VRE share `totalVREGen vars / totalGen vars` in the total generation mix. -/
def vreShare [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) : ℝ :=
  totalVREGen vars / totalGen vars

theorem vreShare_def [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) : vreShare vars = totalVREGen vars / totalGen vars := rfl

private lemma sum5_nonneg {A B C D F : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] (g : A → B → C → D → F → ℝ) (hg : ∀ a b c d f, 0 ≤ g a b c d f) :
    0 ≤ ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ f : F, g a b c d f :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦
    Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun f _ ↦ hg a b c d f

/-- VRE share is nonnegative when all conventional and VRE generations are nonnegative. -/
theorem vreShare_nonneg [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) (hconv : ∀ s t n i e, 0 ≤ vars.convGen s t n i e)
    (hvre : ∀ s t n i r, 0 ≤ vars.vreGen s t n i r) : 0 ≤ vreShare vars := by
  have h1 : 0 ≤ totalConvGen vars := sum5_nonneg vars.convGen hconv
  have h2 : 0 ≤ totalVREGen vars := sum5_nonneg vars.vreGen hvre
  rw [vreShare_def, totalGen_def]; positivity

/-- VRE share is at most `1` when all conventional and VRE generations are nonnegative. -/
theorem vreShare_le_one [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) (hconv : ∀ s t n i e, 0 ≤ vars.convGen s t n i e)
    (hvre : ∀ s t n i r, 0 ≤ vars.vreGen s t n i r) : vreShare vars ≤ 1 := by
  have h1 : 0 ≤ totalConvGen vars := sum5_nonneg vars.convGen hconv
  have h2 : 0 ≤ totalVREGen vars := sum5_nonneg vars.vreGen hvre
  rw [vreShare_def, totalGen_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left h1) (add_nonneg h1 h2)

/-- For nonnegative generation, `0 < vreShare vars` iff total VRE generation is positive. -/
theorem vreShare_pos_iff [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) (hconv : ∀ s t n i e, 0 ≤ vars.convGen s t n i e)
    (hvre : ∀ s t n i r, 0 ≤ vars.vreGen s t n i r) :
    0 < vreShare vars ↔ 0 < totalVREGen vars := by
  have h1 : 0 ≤ totalConvGen vars := sum5_nonneg vars.convGen hconv
  have h2 : 0 ≤ totalVREGen vars := sum5_nonneg vars.vreGen hvre
  rw [vreShare_def, totalGen_def]
  constructor
  · intro hpos; by_contra hle
    have hzero : totalVREGen vars = 0 := le_antisymm (not_lt.mp hle) h2
    simp [hzero] at hpos
  · intro hpos; exact div_pos hpos (add_pos_of_nonneg_of_pos h1 hpos)

/-- Expected conventional generation operational and carbon-tax cost. -/
def convGenOpCost [Fintype N] [Fintype S] [Fintype E] [Fintype I]
    (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) : ℝ :=
  ∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
    ∑ i : I, ∑ e : E, (params.convOpCost n i e + params.carbonTax e) * vars.convGen s t n i e

theorem convGenOpCost_def [Fintype N] [Fintype S] [Fintype E] [Fintype I]
    (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) :
    convGenOpCost params vars = ∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
      ∑ i : I, ∑ e : E, (params.convOpCost n i e + params.carbonTax e) * vars.convGen s t n i e :=
  rfl

/-- Total annualized generation maintenance and capacity expansion investment cost. -/
def genCapCost [Fintype N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) : ℝ :=
  ∑ n : N, ∑ i : I,
    ((∑ r : R, (params.vreMaintCost n i r * (params.vreInitCap n i r + vars.vreExp n i r) +
        params.vreInvCost n i r * vars.vreExp n i r)) +
     (∑ e : E, (params.convMaintCost n i e * (params.convInitCap n i e + vars.convExp n i e) +
        params.convInvCost n i e * vars.convExp n i e)))

theorem genCapCost_def [Fintype N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) :
    genCapCost params vars = ∑ n : N, ∑ i : I,
      ((∑ r : R, (params.vreMaintCost n i r * (params.vreInitCap n i r + vars.vreExp n i r) +
          params.vreInvCost n i r * vars.vreExp n i r)) +
       (∑ e : E, (params.convMaintCost n i e * (params.convInitCap n i e + vars.convExp n i e) +
          params.convInvCost n i e * vars.convExp n i e))) := rfl

/-- Lower-level social welfare objective (expected consumer surplus minus operational and generation
capacity costs). -/
def lowerWelfare [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) : ℝ :=
  (∑ n : N, ∑ t : Fin nT, ∑ s : S,
      params.prob s * demandSurplus params s t n (vars.demand s t n)) -
    convGenOpCost params vars - genCapCost params vars

theorem lowerWelfare_def [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) :
    lowerWelfare params vars = (∑ n : N, ∑ t : Fin nT, ∑ s : S,
      params.prob s * demandSurplus params s t n (vars.demand s t n)) -
      convGenOpCost params vars - genCapCost params vars := rfl

/-- Annualized transmission maintenance and expansion investment cost. -/
def transmCost [Fintype N] (params : MarketParams N S E R I nT) (u : TransmPlan N) : ℝ :=
  ∑ n : N, ∑ m : N,
    (params.lineMaintCost n m * (1 / 2 : ℝ) * (params.lineInitCap n m + u.lineExp n m) +
      (1 / 2 : ℝ) * params.lineInvCost n m * u.lineExp n m)

theorem transmCost_def [Fintype N] (params : MarketParams N S E R I nT) (u : TransmPlan N) :
    transmCost params u = ∑ n : N, ∑ m : N,
      (params.lineMaintCost n m * (1 / 2 : ℝ) * (params.lineInitCap n m + u.lineExp n m) +
        (1 / 2 : ℝ) * params.lineInvCost n m * u.lineExp n m) := rfl

/-- Centralized planning social welfare objective (node-wise expected surplus minus generation
operational, generation capacity, and transmission costs). -/
def centralWelfare [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) : ℝ :=
  ∑ n : N, ((∑ t : Fin nT, ∑ s : S, params.prob s *
      (demandSurplus params s t n (vars.demand s t n) - ∑ i : I, ∑ e : E,
        (params.convOpCost n i e + params.carbonTax e) * vars.convGen s t n i e)) -
    ∑ i : I, ((∑ r : R, (params.vreMaintCost n i r * (params.vreInitCap n i r + vars.vreExp n i r) +
        params.vreInvCost n i r * vars.vreExp n i r)) +
      (∑ e : E, (params.convMaintCost n i e * (params.convInitCap n i e + vars.convExp n i e) +
        params.convInvCost n i e * vars.convExp n i e))) -
    ∑ m : N, (params.lineMaintCost n m * (1 / 2 : ℝ) * (params.lineInitCap n m + u.lineExp n m) +
      (1 / 2 : ℝ) * params.lineInvCost n m * u.lineExp n m))

theorem centralWelfare_def [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    centralWelfare params u vars = ∑ n : N,
      ((∑ t : Fin nT, ∑ s : S, params.prob s * (demandSurplus params s t n (vars.demand s t n) -
          ∑ i : I, ∑ e : E,
            (params.convOpCost n i e + params.carbonTax e) * vars.convGen s t n i e)) -
        ∑ i : I, ((∑ r : R, (params.vreMaintCost n i r * (params.vreInitCap n i r +
            vars.vreExp n i r) + params.vreInvCost n i r * vars.vreExp n i r)) +
          (∑ e : E, (params.convMaintCost n i e * (params.convInitCap n i e + vars.convExp n i e) +
            params.convInvCost n i e * vars.convExp n i e))) -
        ∑ m : N, (params.lineMaintCost n m * (1 / 2 : ℝ) * (params.lineInitCap n m +
            u.lineExp n m) + (1 / 2 : ℝ) * params.lineInvCost n m * u.lineExp n m)) := rfl

/-- Repaired upper-level TSO social welfare objective (restoring `/ params.hours t` inside
`demandSurplus`). -/
def upperWelfare [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) : ℝ :=
  lowerWelfare params vars - transmCost params u

theorem upperWelfare_def [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    upperWelfare params u vars = lowerWelfare params vars - transmCost params u := rfl

/-- Centralized welfare decomposes as lower-level welfare minus transmission cost. -/
theorem centralWelfare_eq_lowerWelfare_sub_transmCost
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    centralWelfare params u vars = lowerWelfare params vars - transmCost params u := by
  simp only [centralWelfare_def, lowerWelfare_def, convGenOpCost_def, genCapCost_def,
    transmCost_def, mul_sub, Finset.sum_sub_distrib]

/-- The repaired upper-level objective agrees identically with `centralWelfare`. -/
theorem upperWelfare_eq_centralWelfare
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    upperWelfare params u vars = centralWelfare params u vars := by
  rw [upperWelfare_def, centralWelfare_eq_lowerWelfare_sub_transmCost]

/-- `transmCost` preserves affine combinations `a • u + b • v` with `a + b = 1`. -/
theorem transmCost_smul_add [Fintype N] (params : MarketParams N S E R I nT)
    {a b : ℝ} (hab : a + b = 1) (u v : TransmPlan N) :
    transmCost params (a • u + b • v) = a * transmCost params u + b * transmCost params v := by
  simp only [transmCost_def, add_lineExp, smul_lineExp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  calc params.lineMaintCost n m * (1 / 2 : ℝ) *
        (params.lineInitCap n m + (a * u.lineExp n m + b * v.lineExp n m)) +
      (1 / 2 : ℝ) * params.lineInvCost n m * (a * u.lineExp n m + b * v.lineExp n m)
      = params.lineMaintCost n m * (1 / 2 : ℝ) *
          ((a + b) * params.lineInitCap n m + (a * u.lineExp n m + b * v.lineExp n m)) +
        (1 / 2 : ℝ) * params.lineInvCost n m * (a * u.lineExp n m + b * v.lineExp n m) := by
          rw [hab, one_mul]
    _ = a * (params.lineMaintCost n m * (1 / 2 : ℝ) * (params.lineInitCap n m + u.lineExp n m) +
          (1 / 2 : ℝ) * params.lineInvCost n m * u.lineExp n m) +
        b * (params.lineMaintCost n m * (1 / 2 : ℝ) * (params.lineInitCap n m + v.lineExp n m) +
          (1 / 2 : ℝ) * params.lineInvCost n m * v.lineExp n m) := by ring

end Objectives

/-! ### 6. Standing Parameter Predicates and Policy Preservation -/

section ParameterPredicates

/-- Predicate asserting that `p : S → ℝ` is a finite probability distribution. -/
def IsProbDist {S : Type*} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ s : S, 0 ≤ p s) ∧ ∑ s : S, p s = 1
theorem isProbDist_def {S : Type*} [Fintype S] (p : S → ℝ) :
    IsProbDist p = ((∀ s : S, 0 ≤ p s) ∧ ∑ s : S, p s = 1) := rfl
@[simp, grind =] theorem isProbDist_iff {S : Type*} [Fintype S] (p : S → ℝ) :
    IsProbDist p ↔ (∀ s : S, 0 ≤ p s) ∧ ∑ s : S, p s = 1 := Iff.rfl
theorem IsProbDist.nonneg {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbDist p) (s : S) :
    0 ≤ p s := hp.1 s
theorem IsProbDist.sum_eq_one {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbDist p) :
    ∑ s : S, p s = 1 := hp.2
theorem IsProbDist.le_one {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbDist p) (s : S) :
    p s ≤ 1 :=
  (Finset.single_le_sum (fun x _ ↦ hp.1 x) (Finset.mem_univ s)).trans_eq hp.2

variable {N S E R I : Type*} {nT : ℕ} (params : MarketParams N S E R I nT)

/-- Every availability scenario `s` has strictly positive probability weight `0 < params.prob s`. -/
def HasPosProbs : Prop := ∀ s : S, 0 < params.prob s
theorem hasPosProbs_def : HasPosProbs params = ∀ s : S, 0 < params.prob s := rfl
@[simp, grind =] theorem hasPosProbs_iff :
    HasPosProbs params ↔ ∀ s : S, 0 < params.prob s := Iff.rfl
theorem HasPosProbs.pos {params : MarketParams N S E R I nT} (h : HasPosProbs params) (s : S) :
    0 < params.prob s := h s
theorem HasPosProbs.nonneg {params : MarketParams N S E R I nT} (h : HasPosProbs params) (s : S) :
    0 ≤ params.prob s := (h s).le
theorem HasPosProbs.ne_zero {params : MarketParams N S E R I nT} (h : HasPosProbs params) (s : S) :
    params.prob s ≠ 0 := (h s).ne'

/-- Every clustered time period `t` has strictly positive duration `0 < params.hours t`. -/
def HasPositiveHours : Prop := ∀ t : Fin nT, 0 < params.hours t
theorem hasPositiveHours_def : HasPositiveHours params = ∀ t : Fin nT, 0 < params.hours t := rfl
@[simp, grind =] theorem hasPositiveHours_iff :
    HasPositiveHours params ↔ ∀ t : Fin nT, 0 < params.hours t := Iff.rfl
theorem HasPositiveHours.pos {params : MarketParams N S E R I nT} (h : HasPositiveHours params)
    (t : Fin nT) : 0 < params.hours t := h t
theorem HasPositiveHours.nonneg {params : MarketParams N S E R I nT} (h : HasPositiveHours params)
    (t : Fin nT) : 0 ≤ params.hours t := (h t).le
theorem HasPositiveHours.ne_zero {params : MarketParams N S E R I nT} (h : HasPositiveHours params)
    (t : Fin nT) : params.hours t ≠ 0 := (h t).ne'

/-- Every inverse-demand slope is nonnegative. -/
def HasNonnegDemandSlope : Prop := ∀ s : S, ∀ t : Fin nT, ∀ n : N, 0 ≤ params.demandSlope s t n
theorem hasNonnegDemandSlope_def :
    HasNonnegDemandSlope params = ∀ s t n, 0 ≤ params.demandSlope s t n := rfl
@[simp, grind =] theorem hasNonnegDemandSlope_iff :
    HasNonnegDemandSlope params ↔ ∀ s t n, 0 ≤ params.demandSlope s t n := Iff.rfl
theorem HasNonnegDemandSlope.nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegDemandSlope params) (s : S) (t : Fin nT) (n : N) :
    0 ≤ params.demandSlope s t n := h s t n

/-- Every inverse-demand slope is strictly positive. -/
def HasPosDemandSlope : Prop := ∀ s : S, ∀ t : Fin nT, ∀ n : N, 0 < params.demandSlope s t n
theorem hasPosDemandSlope_def :
    HasPosDemandSlope params = ∀ s t n, 0 < params.demandSlope s t n := rfl
@[simp, grind =] theorem hasPosDemandSlope_iff :
    HasPosDemandSlope params ↔ ∀ s t n, 0 < params.demandSlope s t n := Iff.rfl
theorem HasPosDemandSlope.pos {params : MarketParams N S E R I nT} (h : HasPosDemandSlope params)
    (s : S) (t : Fin nT) (n : N) : 0 < params.demandSlope s t n := h s t n
theorem HasPosDemandSlope.hasNonnegDemandSlope {params : MarketParams N S E R I nT}
    (h : HasPosDemandSlope params) : HasNonnegDemandSlope params := fun s t n ↦ (h s t n).le

/-- All generation, carbon tax, and transmission maintenance/investment costs are nonnegative. -/
def HasNonnegMarketCosts : Prop :=
  (∀ n i e, 0 ≤ params.convMaintCost n i e) ∧ (∀ n i e, 0 ≤ params.convOpCost n i e) ∧
    (∀ n i e, 0 ≤ params.convInvCost n i e) ∧ (∀ e, 0 ≤ params.carbonTax e) ∧
    (∀ n i r, 0 ≤ params.vreMaintCost n i r) ∧ (∀ n i r, 0 ≤ params.vreInvCost n i r) ∧
    (∀ n m, 0 ≤ params.lineMaintCost n m) ∧ (∀ n m, 0 ≤ params.lineInvCost n m)
theorem hasNonnegMarketCosts_def : HasNonnegMarketCosts params =
    ((∀ n i e, 0 ≤ params.convMaintCost n i e) ∧ (∀ n i e, 0 ≤ params.convOpCost n i e) ∧
      (∀ n i e, 0 ≤ params.convInvCost n i e) ∧ (∀ e, 0 ≤ params.carbonTax e) ∧
      (∀ n i r, 0 ≤ params.vreMaintCost n i r) ∧ (∀ n i r, 0 ≤ params.vreInvCost n i r) ∧
      (∀ n m, 0 ≤ params.lineMaintCost n m) ∧ (∀ n m, 0 ≤ params.lineInvCost n m)) := rfl
@[simp, grind =] theorem hasNonnegMarketCosts_iff : HasNonnegMarketCosts params ↔
    ((∀ n i e, 0 ≤ params.convMaintCost n i e) ∧ (∀ n i e, 0 ≤ params.convOpCost n i e) ∧
      (∀ n i e, 0 ≤ params.convInvCost n i e) ∧ (∀ e, 0 ≤ params.carbonTax e) ∧
      (∀ n i r, 0 ≤ params.vreMaintCost n i r) ∧ (∀ n i r, 0 ≤ params.vreInvCost n i r) ∧
      (∀ n m, 0 ≤ params.lineMaintCost n m) ∧ (∀ n m, 0 ≤ params.lineInvCost n m)) := Iff.rfl
theorem HasNonnegMarketCosts.convMaintCost_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegMarketCosts params) (n : N) (i : I) (e : E) :
    0 ≤ params.convMaintCost n i e := h.1 n i e
theorem HasNonnegMarketCosts.convOpCost_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegMarketCosts params) (n : N) (i : I) (e : E) :
    0 ≤ params.convOpCost n i e := h.2.1 n i e
theorem HasNonnegMarketCosts.convInvCost_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegMarketCosts params) (n : N) (i : I) (e : E) :
    0 ≤ params.convInvCost n i e := h.2.2.1 n i e
theorem HasNonnegMarketCosts.carbonTax_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegMarketCosts params) (e : E) : 0 ≤ params.carbonTax e := h.2.2.2.1 e
theorem HasNonnegMarketCosts.vreMaintCost_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegMarketCosts params) (n : N) (i : I) (r : R) :
    0 ≤ params.vreMaintCost n i r := h.2.2.2.2.1 n i r
theorem HasNonnegMarketCosts.vreInvCost_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegMarketCosts params) (n : N) (i : I) (r : R) :
    0 ≤ params.vreInvCost n i r := h.2.2.2.2.2.1 n i r
theorem HasNonnegMarketCosts.lineMaintCost_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegMarketCosts params) (n m : N) : 0 ≤ params.lineMaintCost n m :=
  h.2.2.2.2.2.2.1 n m
theorem HasNonnegMarketCosts.lineInvCost_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegMarketCosts params) (n m : N) : 0 ≤ params.lineInvCost n m :=
  h.2.2.2.2.2.2.2 n m

/-- All pre-installed conventional, VRE, and transmission capacities are nonnegative. -/
def HasNonnegInitCaps : Prop :=
  (∀ n i e, 0 ≤ params.convInitCap n i e) ∧
    (∀ n i r, 0 ≤ params.vreInitCap n i r) ∧ (∀ n m, 0 ≤ params.lineInitCap n m)
theorem hasNonnegInitCaps_def : HasNonnegInitCaps params =
    ((∀ n i e, 0 ≤ params.convInitCap n i e) ∧ (∀ n i r, 0 ≤ params.vreInitCap n i r) ∧
      (∀ n m, 0 ≤ params.lineInitCap n m)) := rfl
@[simp, grind =] theorem hasNonnegInitCaps_iff : HasNonnegInitCaps params ↔
    ((∀ n i e, 0 ≤ params.convInitCap n i e) ∧ (∀ n i r, 0 ≤ params.vreInitCap n i r) ∧
      (∀ n m, 0 ≤ params.lineInitCap n m)) := Iff.rfl
theorem HasNonnegInitCaps.convInitCap_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegInitCaps params) (n : N) (i : I) (e : E) :
    0 ≤ params.convInitCap n i e := h.1 n i e
theorem HasNonnegInitCaps.vreInitCap_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegInitCaps params) (n : N) (i : I) (r : R) :
    0 ≤ params.vreInitCap n i r := h.2.1 n i r
theorem HasNonnegInitCaps.lineInitCap_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegInitCaps params) (n m : N) : 0 ≤ params.lineInitCap n m := h.2.2 n m

/-- Transmission initial capacities, maintenance costs, and investment costs are symmetric in
endpoint order `(n, m)`. -/
def HasSymmetricLines : Prop :=
  (∀ n m, params.lineInitCap n m = params.lineInitCap m n) ∧
    (∀ n m, params.lineMaintCost n m = params.lineMaintCost m n) ∧
    (∀ n m, params.lineInvCost n m = params.lineInvCost m n)
theorem hasSymmetricLines_def : HasSymmetricLines params =
    ((∀ n m, params.lineInitCap n m = params.lineInitCap m n) ∧
      (∀ n m, params.lineMaintCost n m = params.lineMaintCost m n) ∧
      (∀ n m, params.lineInvCost n m = params.lineInvCost m n)) := rfl
@[simp, grind =] theorem hasSymmetricLines_iff : HasSymmetricLines params ↔
    ((∀ n m, params.lineInitCap n m = params.lineInitCap m n) ∧
      (∀ n m, params.lineMaintCost n m = params.lineMaintCost m n) ∧
      (∀ n m, params.lineInvCost n m = params.lineInvCost m n)) := Iff.rfl
theorem HasSymmetricLines.lineInitCap_symm {params : MarketParams N S E R I nT}
    (h : HasSymmetricLines params) (n m : N) :
    params.lineInitCap n m = params.lineInitCap m n := h.1 n m
theorem HasSymmetricLines.lineMaintCost_symm {params : MarketParams N S E R I nT}
    (h : HasSymmetricLines params) (n m : N) :
    params.lineMaintCost n m = params.lineMaintCost m n := h.2.1 n m
theorem HasSymmetricLines.lineInvCost_symm {params : MarketParams N S E R I nT}
    (h : HasSymmetricLines params) (n m : N) :
    params.lineInvCost n m = params.lineInvCost m n := h.2.2 n m

/-- All VRE availability factors lie in `[0, 1]`. -/
def HasUnitIntervalVREAvail : Prop :=
  ∀ s : S, ∀ t : Fin nT, ∀ n : N, ∀ r : R, 0 ≤ params.vreAvail s t n r ∧ params.vreAvail s t n r ≤ 1
theorem hasUnitIntervalVREAvail_def : HasUnitIntervalVREAvail params =
    ∀ s t n r, 0 ≤ params.vreAvail s t n r ∧ params.vreAvail s t n r ≤ 1 := rfl
@[simp, grind =] theorem hasUnitIntervalVREAvail_iff : HasUnitIntervalVREAvail params ↔
    ∀ s t n r, 0 ≤ params.vreAvail s t n r ∧ params.vreAvail s t n r ≤ 1 := Iff.rfl
theorem HasUnitIntervalVREAvail.nonneg {params : MarketParams N S E R I nT}
    (h : HasUnitIntervalVREAvail params) (s : S) (t : Fin nT) (n : N) (r : R) :
    0 ≤ params.vreAvail s t n r := (h s t n r).1
theorem HasUnitIntervalVREAvail.le_one {params : MarketParams N S E R I nT}
    (h : HasUnitIntervalVREAvail params) (s : S) (t : Fin nT) (n : N) (r : R) :
    params.vreAvail s t n r ≤ 1 := (h s t n r).2

/-- Transmission and generation capacity expansion budgets are nonnegative. -/
def HasNonnegBudgets : Prop := 0 ≤ params.transmBudget ∧ ∀ i : I, 0 ≤ params.genBudget i
theorem hasNonnegBudgets_def :
    HasNonnegBudgets params = (0 ≤ params.transmBudget ∧ ∀ i : I, 0 ≤ params.genBudget i) := rfl
@[simp, grind =] theorem hasNonnegBudgets_iff :
    HasNonnegBudgets params ↔ (0 ≤ params.transmBudget ∧ ∀ i : I, 0 ≤ params.genBudget i) :=
  Iff.rfl
theorem HasNonnegBudgets.transmBudget_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegBudgets params) : 0 ≤ params.transmBudget := h.1
theorem HasNonnegBudgets.genBudget_nonneg {params : MarketParams N S E R I nT}
    (h : HasNonnegBudgets params) (i : I) : 0 ≤ params.genBudget i := h.2 i

/-- Nonnegativity of `transmCost` under nonnegative costs, initial capacities, and expansions. -/
theorem transmCost_nonneg [Fintype N] (u : TransmPlan N) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (hu : ∀ n m, 0 ≤ u.lineExp n m) :
    0 ≤ transmCost params u := by
  rw [transmCost_def]
  refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
  have hm := hcost.lineMaintCost_nonneg n m
  have hi := hcost.lineInvCost_nonneg n m
  have hc := hcap.lineInitCap_nonneg n m
  have he := hu n m
  positivity

/-- Nonnegativity of `genCapCost` under nonnegative costs, initial capacities, and expansions. -/
theorem genCapCost_nonneg [Fintype N] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (hconv : ∀ n i e, 0 ≤ vars.convExp n i e)
    (hvre : ∀ n i r, 0 ≤ vars.vreExp n i r) : 0 ≤ genCapCost params vars := by
  rw [genCapCost_def]
  refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun r _ ↦ ?_
    have hm := hcost.vreMaintCost_nonneg n i r
    have hi := hcost.vreInvCost_nonneg n i r
    have hc := hcap.vreInitCap_nonneg n i r
    have he := hvre n i r
    positivity
  · refine Finset.sum_nonneg fun e _ ↦ ?_
    have hm := hcost.convMaintCost_nonneg n i e
    have hi := hcost.convInvCost_nonneg n i e
    have hc := hcap.convInitCap_nonneg n i e
    have he := hconv n i e
    positivity

section Preservation

theorem isProbDist_applyVREIncentive [Fintype S] (δ : N → ℝ) :
    IsProbDist (applyVREIncentive δ params).prob ↔ IsProbDist params.prob := by simp
theorem hasPosProbs_applyVREIncentive (δ : N → ℝ) :
    HasPosProbs (applyVREIncentive δ params) ↔ HasPosProbs params := by simp
theorem hasPositiveHours_applyVREIncentive (δ : N → ℝ) :
    HasPositiveHours (applyVREIncentive δ params) ↔ HasPositiveHours params := by simp
theorem hasNonnegDemandSlope_applyVREIncentive (δ : N → ℝ) :
    HasNonnegDemandSlope (applyVREIncentive δ params) ↔ HasNonnegDemandSlope params := by simp
theorem hasPosDemandSlope_applyVREIncentive (δ : N → ℝ) :
    HasPosDemandSlope (applyVREIncentive δ params) ↔ HasPosDemandSlope params := by simp
theorem hasNonnegInitCaps_applyVREIncentive (δ : N → ℝ) :
    HasNonnegInitCaps (applyVREIncentive δ params) ↔ HasNonnegInitCaps params := by simp
theorem hasSymmetricLines_applyVREIncentive (δ : N → ℝ) :
    HasSymmetricLines (applyVREIncentive δ params) ↔ HasSymmetricLines params := by simp
theorem hasUnitIntervalVREAvail_applyVREIncentive (δ : N → ℝ) :
    HasUnitIntervalVREAvail (applyVREIncentive δ params) ↔ HasUnitIntervalVREAvail params := by simp
theorem hasNonnegBudgets_applyVREIncentive (δ : N → ℝ) :
    HasNonnegBudgets (applyVREIncentive δ params) ↔ HasNonnegBudgets params := by simp

/-- Applying a VRE incentive `δ` with `δ n ≤ 1` preserves `HasNonnegMarketCosts`. -/
theorem HasNonnegMarketCosts.applyVREIncentive {params : MarketParams N S E R I nT}
    (hcost : HasNonnegMarketCosts params) {δ : N → ℝ} (hδ : ∀ n, δ n ≤ 1) :
    HasNonnegMarketCosts (applyVREIncentive δ params) := by
  refine ⟨hcost.1, hcost.2.1, hcost.2.2.1, hcost.2.2.2.1, hcost.2.2.2.2.1, ?_,
    hcost.2.2.2.2.2.2.1, hcost.2.2.2.2.2.2.2⟩
  intro n i r; rw [applyVREIncentive_vreInvCost]
  exact mul_nonneg (sub_nonneg.mpr (hδ n)) (hcost.vreInvCost_nonneg n i r)

/-- Applying a percentage VRE incentive `incPct` with `incPct n ≤ 100` preserves
`HasNonnegMarketCosts`. -/
theorem HasNonnegMarketCosts.applyVREIncentivePct {params : MarketParams N S E R I nT}
    (hcost : HasNonnegMarketCosts params) {incPct : N → ℝ} (hinc : ∀ n, incPct n ≤ 100) :
    HasNonnegMarketCosts (applyVREIncentivePct incPct params) :=
  hcost.applyVREIncentive (fun n ↦ div_le_one_of_le₀ (hinc n) (by norm_num))

theorem isProbDist_withCarbonTax [Fintype S] (tax : E → ℝ) :
    IsProbDist (withCarbonTax tax params).prob ↔ IsProbDist params.prob := by simp
theorem hasPosProbs_withCarbonTax (tax : E → ℝ) :
    HasPosProbs (withCarbonTax tax params) ↔ HasPosProbs params := by simp
theorem hasPositiveHours_withCarbonTax (tax : E → ℝ) :
    HasPositiveHours (withCarbonTax tax params) ↔ HasPositiveHours params := by simp
theorem hasNonnegDemandSlope_withCarbonTax (tax : E → ℝ) :
    HasNonnegDemandSlope (withCarbonTax tax params) ↔ HasNonnegDemandSlope params := by simp
theorem hasPosDemandSlope_withCarbonTax (tax : E → ℝ) :
    HasPosDemandSlope (withCarbonTax tax params) ↔ HasPosDemandSlope params := by simp
theorem hasNonnegInitCaps_withCarbonTax (tax : E → ℝ) :
    HasNonnegInitCaps (withCarbonTax tax params) ↔ HasNonnegInitCaps params := by simp
theorem hasSymmetricLines_withCarbonTax (tax : E → ℝ) :
    HasSymmetricLines (withCarbonTax tax params) ↔ HasSymmetricLines params := by simp
theorem hasUnitIntervalVREAvail_withCarbonTax (tax : E → ℝ) :
    HasUnitIntervalVREAvail (withCarbonTax tax params) ↔ HasUnitIntervalVREAvail params := by simp
theorem hasNonnegBudgets_withCarbonTax (tax : E → ℝ) :
    HasNonnegBudgets (withCarbonTax tax params) ↔ HasNonnegBudgets params := by simp

/-- Updating the carbon tax to a nonnegative profile preserves `HasNonnegMarketCosts`. -/
theorem HasNonnegMarketCosts.withCarbonTax {params : MarketParams N S E R I nT}
    (hcost : HasNonnegMarketCosts params) {tax : E → ℝ} (htax : ∀ e, 0 ≤ tax e) :
    HasNonnegMarketCosts (withCarbonTax tax params) :=
  ⟨hcost.1, hcost.2.1, hcost.2.2.1, htax, hcost.2.2.2.2.1, hcost.2.2.2.2.2.1,
    hcost.2.2.2.2.2.2.1, hcost.2.2.2.2.2.2.2⟩

theorem isProbDist_withBudgets [Fintype S] (teb : ℝ) (geb : I → ℝ) :
    IsProbDist (withBudgets teb geb params).prob ↔ IsProbDist params.prob := by simp
theorem hasPosProbs_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasPosProbs (withBudgets teb geb params) ↔ HasPosProbs params := by simp
theorem hasPositiveHours_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasPositiveHours (withBudgets teb geb params) ↔ HasPositiveHours params := by simp
theorem hasNonnegDemandSlope_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasNonnegDemandSlope (withBudgets teb geb params) ↔ HasNonnegDemandSlope params := by simp
theorem hasPosDemandSlope_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasPosDemandSlope (withBudgets teb geb params) ↔ HasPosDemandSlope params := by simp
theorem hasNonnegMarketCosts_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasNonnegMarketCosts (withBudgets teb geb params) ↔ HasNonnegMarketCosts params := by simp
theorem hasNonnegInitCaps_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasNonnegInitCaps (withBudgets teb geb params) ↔ HasNonnegInitCaps params := by simp
theorem hasSymmetricLines_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasSymmetricLines (withBudgets teb geb params) ↔ HasSymmetricLines params := by simp
theorem hasUnitIntervalVREAvail_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasUnitIntervalVREAvail (withBudgets teb geb params) ↔ HasUnitIntervalVREAvail params := by simp

/-- Budget replacement satisfies `HasNonnegBudgets` iff both new budgets are nonnegative. -/
theorem hasNonnegBudgets_withBudgets (teb : ℝ) (geb : I → ℝ) :
    HasNonnegBudgets (withBudgets teb geb params) ↔ 0 ≤ teb ∧ ∀ i : I, 0 ≤ geb i := by simp

end Preservation
end ParameterPredicates

/-! ### 7. Concrete Three-Node Sanity Witnesses -/

section Witnesses

private noncomputable def sampleFin3Params (cap : Fin 3 → Fin 3 → ℝ) :
    MarketParams (Fin 3) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 2 where
  hours := fun _ ↦ 720
  prob := fun _ ↦ 1
  demandSlope := fun _ _ n ↦ if n = 2 then 3 / 400 else 1 / 25
  demandIntercept := fun _ _ n ↦ if n = 2 then 195 else 260
  genBudget := fun _ ↦ 1000000
  convMaintCost := fun _ _ _ ↦ 10
  convOpCost := fun _ _ _ ↦ 25
  convInitCap := fun _ _ _ ↦ 100
  convInvCost := fun _ _ _ ↦ 50
  rampUpRate := fun _ _ _ ↦ 1
  rampDownRate := fun _ _ _ ↦ 1
  carbonTax := fun _ ↦ 0
  vreMaintCost := fun _ _ _ ↦ 5
  vreInitCap := fun _ _ _ ↦ 50
  vreInvCost := fun _ _ _ ↦ 100
  vreAvail := fun _ _ n _ ↦ if n = 0 then 1 / 2 else if n = 1 then 7 / 10 else 3 / 10
  lineInitCap := cap
  lineMaintCost := fun _ _ ↦ 2
  lineInvCost := fun _ _ ↦ 20
  transmBudget := 100000

private lemma sampleFin3Params_hasNonnegMarketCosts (cap : Fin 3 → Fin 3 → ℝ) :
    HasNonnegMarketCosts (sampleFin3Params cap) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> norm_num [sampleFin3Params]

/-- Explicit nonzero flows on `Fin 3` verifying `sum_netOutflow_eq_zero` and
`sum_mul_netOutflow_eq`. -/
theorem exists_netOutflow_witness_fin3 :
    ∃ (f : Fin 3 → Fin 3 → ℝ) (θ : Fin 3 → ℝ),
      f 0 1 ≠ 0 ∧ f 1 2 ≠ 0 ∧
      netOutflow f 0 = 5 ∧ netOutflow f 1 = 2 ∧ netOutflow f 2 = -7 ∧
      ∑ n : Fin 3, netOutflow f n = 0 ∧
      ∑ n : Fin 3, θ n * netOutflow f n = 36 ∧
      ∑ n : Fin 3, ∑ m ∈ Finset.univ.filter (n < ·), (θ n - θ m) * f n m = 36 := by
  let f : Fin 3 → Fin 3 → ℝ := fun n m ↦
    if n = 0 ∧ m = 1 then 3 else if n = 0 ∧ m = 2 then 2 else if n = 1 ∧ m = 2 then 5 else 0
  let θ : Fin 3 → ℝ := fun n ↦ if n = 0 then 10 else if n = 1 then 7 else 4
  refine ⟨f, θ, by simp [f], by simp [f], ?_, ?_, ?_, sum_netOutflow_eq_zero f, ?_, ?_⟩
  · simp [netOutflow_eq_ite, Fin.sum_univ_three, f]; norm_num
  · simp [netOutflow_eq_ite, Fin.sum_univ_three, f]; norm_num
  · simp [netOutflow_eq_ite, Fin.sum_univ_three, f]; norm_num
  · rw [sum_mul_netOutflow_eq]
    simp only [Finset.sum_filter, Fin.sum_univ_three, f, θ]; norm_num
  · simp only [Finset.sum_filter, Fin.sum_univ_three, f, θ]; norm_num

/-- Concrete connected (`⊤`) and disconnected (`⊥`) `installedLineGraph` witnesses on `Fin 3`,
with joint inhabitation of all standing parameter predicates on the connected 3-node instance. -/
theorem exists_connected_and_disconnected_lineGraph_fin3 :
    ∃ (paramsConn paramsDisc : MarketParams (Fin 3) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 2),
      HasPosProbs paramsConn ∧ HasPositiveHours paramsConn ∧ HasPosDemandSlope paramsConn ∧
      HasNonnegMarketCosts paramsConn ∧ HasNonnegInitCaps paramsConn ∧
      HasSymmetricLines paramsConn ∧ HasUnitIntervalVREAvail paramsConn ∧
      HasNonnegBudgets paramsConn ∧ IsProbDist paramsConn.prob ∧
      installedLineGraph paramsConn = ⊤ ∧ (installedLineGraph paramsConn).Connected ∧
      HasSymmetricLines paramsDisc ∧ HasNonnegInitCaps paramsDisc ∧
      installedLineGraph paramsDisc = ⊥ ∧ ¬ (installedLineGraph paramsDisc).Connected := by
  let pConn := sampleFin3Params (fun n m ↦ if n = m then 0 else 1)
  let pDisc := sampleFin3Params (fun _ _ ↦ 0)
  refine ⟨pConn, pDisc, ?_, ?_, ?_, sampleFin3Params_hasNonnegMarketCosts _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; simp [pConn, sampleFin3Params]
  · intro t; simp [pConn, sampleFin3Params]
  · intro s t n; fin_cases n <;> simp [pConn, sampleFin3Params]
  · refine ⟨fun _ _ _ ↦ by norm_num [pConn, sampleFin3Params],
      fun _ _ _ ↦ by norm_num [pConn, sampleFin3Params], fun n m ↦ ?_⟩
    by_cases h : n = m <;> simp [pConn, sampleFin3Params, h]
  · refine ⟨fun n m ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    by_cases h : n = m <;> simp [pConn, sampleFin3Params, h, eq_comm]
  · intro s t n r; fin_cases n <;> simp [pConn, sampleFin3Params] <;> norm_num
  · exact ⟨by norm_num [pConn, sampleFin3Params], fun _ ↦ by norm_num [pConn, sampleFin3Params]⟩
  · exact ⟨fun _ ↦ by norm_num [pConn, sampleFin3Params], by simp [pConn, sampleFin3Params]⟩
  · ext n m
    simp only [installedLineGraph_adj, SimpleGraph.top_adj, pConn, sampleFin3Params]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1.ne) (fun h2 ↦ h2.1.ne'), fun hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, by simp [hlt.ne]⟩
    · exact Or.inr ⟨hgt, by simp [hgt.ne]⟩
  · refine ⟨fun n m ↦ ?_⟩
    rcases eq_or_ne n m with rfl | hne
    · exact SimpleGraph.Reachable.rfl
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact SimpleGraph.Adj.reachable ((installedLineGraph_adj pConn n m).mpr
          (Or.inl ⟨hlt, by simp [pConn, sampleFin3Params, hlt.ne]⟩))
      · exact SimpleGraph.Adj.reachable ((installedLineGraph_adj pConn n m).mpr
          (Or.inr ⟨hgt, by simp [pConn, sampleFin3Params, hgt.ne]⟩))
  · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · exact ⟨fun _ _ _ ↦ by norm_num [pDisc, sampleFin3Params],
      fun _ _ _ ↦ by norm_num [pDisc, sampleFin3Params], fun _ _ ↦ le_rfl⟩
  · ext n m; simp [pDisc, sampleFin3Params]
  · intro hconn
    have hbot : installedLineGraph pDisc = ⊥ := by ext n m; simp [pDisc, sampleFin3Params]
    have hreach : (installedLineGraph pDisc).Reachable 0 1 := hconn.preconnected 0 1
    rw [hbot] at hreach
    exact absurd (SimpleGraph.reachable_bot.mp hreach) (by decide)

/-- Concrete 10% and 100% VRE investment incentive scaling witnesses with positive base VRE
investment costs and `HasNonnegMarketCosts` preservation. -/
theorem exists_incentive_scaling_witness :
    ∃ (params : MarketParams (Fin 3) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 2),
      HasNonnegMarketCosts params ∧
      (∀ n i r, 0 < params.vreInvCost n i r) ∧
      (∀ n i r, (applyVREIncentive (fun _ ↦ (1 / 10 : ℝ)) params).vreInvCost n i r =
        (9 / 10 : ℝ) * params.vreInvCost n i r) ∧
      HasNonnegMarketCosts (applyVREIncentive (fun _ ↦ (1 / 10 : ℝ)) params) ∧
      (∀ n i r, (applyVREIncentive (fun _ ↦ (1 : ℝ)) params).vreInvCost n i r = 0) ∧
      HasNonnegMarketCosts (applyVREIncentive (fun _ ↦ (1 : ℝ)) params) := by
  let p := sampleFin3Params (fun _ _ ↦ 1)
  have hcost : HasNonnegMarketCosts p := sampleFin3Params_hasNonnegMarketCosts _
  refine ⟨p, hcost, fun _ _ _ ↦ by norm_num [p, sampleFin3Params],
    fun n i r ↦ applyVREIncentive_const_ten_pct p n i r,
    hcost.applyVREIncentive (fun _ ↦ by norm_num),
    fun n i r ↦ applyVREIncentive_const_one p n i r,
    hcost.applyVREIncentive (fun _ ↦ le_rfl)⟩

end Witnesses

end Papers.arxiv_2302_10562
