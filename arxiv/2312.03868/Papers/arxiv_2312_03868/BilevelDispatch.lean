module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Zhao, Vladimir Dvorkin, Stefanos
   Delikaraoglou, Alberto J. Lamadrid L., Audun Botterud, "Uncertainty-Informed Renewable Energy
   Scheduling: A Scalable Bilevel Framework", arXiv:2312.03868 (v1),
   https://arxiv.org/abs/2312.03868v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03868.MarketModel
public import PaperLib.Optimization.Benders.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilevel Dispatch, Benchmarks, and System Cost Ordering

This module formalizes Section III of Dongwei Zhao, Vladimir Dvorkin,
Stefanos Delikaraoglou, Alberto J. Lamadrid L., and Audun Botterud, "Uncertainty-Informed
Renewable Energy Scheduling: A Scalable Bilevel Framework" (`arXiv:2312.03868v1`):

1. **Bilevel Dispatch (`BiD`)**: upper-level VRES quantity bid
   selection `0 ≤ W_{k,t} ≤ \overline{W}_k` coupled to lower-level day-ahead optimality
   `IsDAOptimal P W xDA` and second-stage real-time feasibility `IsRTFeasible P xDA ω (y ω)`,
   formalized via `IsBiDFeasible`, `IsBiDUnconstrainedFeasible`, `bidFeasibleSet`, `bidObjImage`,
   `bidOptVal`, `IsBiDOptimal`, and `bddBelow_bidObjImage`.
2. **Myopic Dispatch (`MyD`, Section III-B1)**: expected-forecast VRES bidding
   `myopicBid P k t = \mathbb{E}_{\omega \in \Omega}[\widetilde{W}_{k,t,\omega}]` with sequential
   day-ahead and real-time market clearing (`IsMyDFeasible`, `mydFeasibleSet`, `mydObjImage`,
   `mydOptVal`, `IsMyDOptimal`), capacity bounds `myopicBid_bounds`, and embedding
   `IsMyDFeasible.to_isBiDFeasible`.
3. **Stochastic Dispatch (`StD`, Section III-B2)**: joint day-ahead and
   real-time co-optimization over `0 ≤ p_{k,t}^{\mathrm{W}} ≤ \overline{W}_k` (`IsStDFeasible`,
   `stdFeasibleSet`, `stdObjImage`, `stdOptVal`, `IsStDOptimal`) and embedding
   `IsBiDFeasible.to_isStDFeasible`.
4. **System cost ordering (`S^{\mathrm{MyD}} \ge S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}`)**:
   infimal cost inequalities `stdOptVal_le_bidOptVal`, `bidOptVal_le_mydOptVal`, and
   `proposition1_cost_sandwich`, together with pointwise and optimal-witness comparisons.
5. **Two-bus economic separation witness**: a concrete two-bus, single-line, single-period,
   two-scenario system with a slow-startup conventional unit
   (`exists_strict_myd_gt_bid_eq_std_twoBus` and `exists_strict_optimal_witnesses_twoBus`)
   satisfying `stdOptVal P = 751 / 10`, `bidOptVal P = 751 / 10`, and `mydOptVal P = 500`.

## Main declarations

- **Bilevel Dispatch (`BiD`)**: `IsBiDFeasible` (`isBiDFeasible_def`, `isBiDFeasible_iff`,
  `bid_bounds`, `da_optimal`, `da_feasible`, `rt_feasible`, `to_isBiDUnconstrainedFeasible`),
  `IsBiDUnconstrainedFeasible` (`isBiDUnconstrainedFeasible_def`, `isBiDUnconstrainedFeasible_iff`,
  `da_optimal`, `da_feasible`, `rt_feasible`), `bidFeasibleSet` (`_def`, `_apply`,
  `mem_bidFeasibleSet_iff`), `bidObjImage` (`_def`, `_apply`, `mem_bidObjImage_iff`),
  `bidOptVal` (`_def`, `_apply`), `IsBiDOptimal` (`isBiDOptimal_def`, `isBiDOptimal_iff`,
  `feasible`, `isMinOn`, `le_of_feasible`, `systemCost_eq_bidOptVal`), `bddBelow_bidObjImage`,
  `bidOptVal_le_of_isBiDFeasible`, `le_bidOptVal`.
- **Myopic Dispatch (`MyD`)**: `myopicBid` (`_def`, `_apply`, `myopicBid_bounds`),
  `IsMyDFeasible` (`isMyDFeasible_def`, `isMyDFeasible_iff`, `da_optimal`, `da_feasible`,
  `rt_optimal`, `rt_feasible`, `to_isBiDFeasible`), `mydFeasibleSet` (`_def`, `_apply`,
  `mem_mydFeasibleSet_iff`), `mydObjImage` (`_def`, `_apply`, `mem_mydObjImage_iff`),
  `mydOptVal` (`_def`, `_apply`), `IsMyDOptimal` (`isMyDOptimal_def`, `isMyDOptimal_iff`,
  `feasible`, `isMinOn`, `le_of_feasible`, `systemCost_eq_mydOptVal`), `bddBelow_mydObjImage`,
  `mydOptVal_le_of_isMyDFeasible`, `le_mydOptVal`.
- **Stochastic Dispatch (`StD`)**: `IsStDFeasible` (`isStDFeasible_def`, `isStDFeasible_iff`,
  `da_feasible`, `rt_feasible`), `IsBiDFeasible.to_isStDFeasible`,
  `IsMyDFeasible.to_isStDFeasible`, `stdFeasibleSet` (`_def`, `_apply`, `mem_stdFeasibleSet_iff`),
  `stdObjImage` (`_def`, `_apply`, `mem_stdObjImage_iff`), `stdOptVal` (`_def`, `_apply`),
  `IsStDOptimal` (`isStDOptimal_def`, `isStDOptimal_iff`, `feasible`, `isMinOn`, `le_of_feasible`,
  `systemCost_eq_stdOptVal`), `bddBelow_stdObjImage`, `stdOptVal_le_of_isStDFeasible`,
  `le_stdOptVal`.
- **System cost ordering**: `stdOptVal_le_bidOptVal`, `bidOptVal_le_mydOptVal`,
  `proposition1_cost_sandwich`, `stdOptVal_le_of_isBiDFeasible`, `bidOptVal_le_of_isMyDFeasible`,
  `stdOptVal_le_of_isMyDFeasible`, `IsStDOptimal.systemCost_le_of_isBiDFeasible`,
  `IsStDOptimal.systemCost_le_of_isBiDOptimal`, `IsBiDOptimal.systemCost_le_of_isMyDFeasible`,
  `IsBiDOptimal.systemCost_le_of_isMyDOptimal`, `proposition1_optimal_witness_sandwich`.
- **Non-vacuity & economic separation**: `exists_strict_myd_gt_bid_eq_std_twoBus`,
  `exists_strict_optimal_witnesses_twoBus`.

## Source correspondence

Corresponds to `main_revision_nocolor.tex` (`arXiv:2312.03868v1`):

- Section III-A: Bilevel Dispatch (`BiD`).
- Section III-B1: Myopic Dispatch (`MyD`) with expected VRES forecast bids.
- Section III-B2: Stochastic Dispatch (`StD`) and Proposition 1
  (`S^{\mathrm{MyD}} \ge S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}`).

## Formalization Notes

In `\eqref{prob:bilevel_clearing}`, the upper-level VRES bidding variable `\bm{W}` is written
without explicit box constraints `0 \le W_{k,t} \le \overline{W}_k` (whereas Section IV-B2 imposes
`0 \le W_{k,t}` and `\eqref{prob:StD}` restricts day-ahead VRES dispatch to
`\mathcal{X}^{\mathrm{DA}}(\overline{\bm{W}})`). Without `W_{k,t} \le \overline{W}_k`, the
lower-level inclusion `\mathcal{X}^{\mathrm{DA}}(\bm{W}) \subseteq
\mathcal{X}^{\mathrm{DA}}(\overline{\bm{W}})` invoked in the proof of Proposition 1
(`S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}`) does not hold. Accordingly, `IsBiDFeasible` enforces
`0 ≤ W k t ∧ W k t ≤ P.vresCap k`, while `IsBiDUnconstrainedFeasible` captures the literal
unconstrained formulation of `\eqref{prob:bilevel_clearing}`.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2312_03868

/-! ### 1. Bilevel Dispatch (`BiD`) -/

section BilevelDispatchSection

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

section BiDFeasible

variable [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- Repaired bilevel dispatch (`\mathrm{BiD}`) feasibility predicate: VRES quantity offers lie
within `[0, \overline{W}_k]`, `xDA` clears the day-ahead market optimally for `W`, and `y ω` is
real-time feasible in every scenario `ω`. -/
def IsBiDFeasible (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  (∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
    IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)

lemma isBiDFeasible_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    IsBiDFeasible P W xDA y =
      ((∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
        IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) := rfl

@[simp, grind =] lemma isBiDFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsBiDFeasible P W xDA y ↔
      ((∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
        IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) := Iff.rfl

/-- Literal unconstrained bilevel dispatch feasibility predicate without upper or lower box
bounds on the VRES quantity offer `W`. -/
def IsBiDUnconstrainedFeasible (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)

lemma isBiDUnconstrainedFeasible_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    IsBiDUnconstrainedFeasible P W xDA y =
      (IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) := rfl

@[simp, grind =] lemma isBiDUnconstrainedFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsBiDUnconstrainedFeasible P W xDA y ↔
      (IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) := Iff.rfl

/-- Bilevel dispatch feasible set of triples `(W, xDA, y)`. -/
def bidFeasibleSet (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Set ((VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon)) :=
  {z | IsBiDFeasible P z.1 z.2.1 z.2.2}

lemma bidFeasibleSet_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidFeasibleSet P = {z | IsBiDFeasible P z.1 z.2.1 z.2.2} := rfl

@[simp, grind =] lemma bidFeasibleSet_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidFeasibleSet P = {z | IsBiDFeasible P z.1 z.2.1 z.2.2} := rfl

lemma mem_bidFeasibleSet_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {z : (VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon)} :
    z ∈ bidFeasibleSet P ↔ IsBiDFeasible P z.1 z.2.1 z.2.2 := Iff.rfl

section Projections

variable {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
  {W : VresUnit → Fin horizon → ℝ}
  {xDA : DASchedule Bus ConvUnit VresUnit horizon}
  {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}

/-- VRES offer box bounds `0 ≤ W_{k,t} ≤ \overline{W}_k` for a bilevel-feasible triple. -/
theorem IsBiDFeasible.bid_bounds (h : IsBiDFeasible P W xDA y)
    (k : VresUnit) (t : Fin horizon) : 0 ≤ W k t ∧ W k t ≤ P.vresCap k :=
  h.1 k t

/-- Day-ahead optimality of `xDA` under VRES offer `W` for a bilevel-feasible triple. -/
theorem IsBiDFeasible.da_optimal (h : IsBiDFeasible P W xDA y) : IsDAOptimal P W xDA :=
  h.2.1

/-- Day-ahead feasibility of `xDA` under VRES offer `W` for a bilevel-feasible triple. -/
theorem IsBiDFeasible.da_feasible (h : IsBiDFeasible P W xDA y) : IsDAFeasible P W xDA :=
  h.2.1.feasible

/-- Scenario-wise real-time feasibility of `y ω` given `xDA` for a bilevel-feasible triple. -/
theorem IsBiDFeasible.rt_feasible (h : IsBiDFeasible P W xDA y) (ω : Scenario) :
    IsRTFeasible P xDA ω (y ω) :=
  h.2.2 ω

/-- Every box-constrained bilevel-feasible triple is unconstrained bilevel-feasible. -/
theorem IsBiDFeasible.to_isBiDUnconstrainedFeasible (h : IsBiDFeasible P W xDA y) :
    IsBiDUnconstrainedFeasible P W xDA y :=
  ⟨h.2.1, h.2.2⟩

/-- Day-ahead optimality for an unconstrained bilevel-feasible triple. -/
theorem IsBiDUnconstrainedFeasible.da_optimal (h : IsBiDUnconstrainedFeasible P W xDA y) :
    IsDAOptimal P W xDA :=
  h.1

/-- Day-ahead feasibility for an unconstrained bilevel-feasible triple. -/
theorem IsBiDUnconstrainedFeasible.da_feasible (h : IsBiDUnconstrainedFeasible P W xDA y) :
    IsDAFeasible P W xDA :=
  h.1.feasible

/-- Scenario-wise real-time feasibility for an unconstrained bilevel-feasible triple. -/
theorem IsBiDUnconstrainedFeasible.rt_feasible (h : IsBiDUnconstrainedFeasible P W xDA y)
    (ω : Scenario) : IsRTFeasible P xDA ω (y ω) :=
  h.2 ω

end Projections

end BiDFeasible

section BiDOpt

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
  [Fintype Scenario] [DecidableEq Bus]

/-- Set of expected system cost values attained by bilevel-feasible triples. -/
noncomputable def bidObjImage (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Set ℝ :=
  (fun z ↦ systemCost P z.2.1 z.2.2) '' bidFeasibleSet P

lemma bidObjImage_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidObjImage P = (fun z ↦ systemCost P z.2.1 z.2.2) '' bidFeasibleSet P := rfl

@[simp, grind =] lemma bidObjImage_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidObjImage P = (fun z ↦ systemCost P z.2.1 z.2.2) '' bidFeasibleSet P := rfl

lemma mem_bidObjImage_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} {r : ℝ} :
    r ∈ bidObjImage P ↔ ∃ W xDA y, IsBiDFeasible P W xDA y ∧ systemCost P xDA y = r := by
  constructor
  · rintro ⟨⟨W, xDA, y⟩, hz, rfl⟩
    exact ⟨W, xDA, y, hz, rfl⟩
  · rintro ⟨W, xDA, y, h, rfl⟩
    exact ⟨(W, xDA, y), h, rfl⟩

/-- Optimal expected system cost `S^{\mathrm{BiD}}` of the bilevel dispatch problem. -/
noncomputable def bidOptVal (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) : ℝ :=
  sInf (bidObjImage P)

lemma bidOptVal_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidOptVal P = sInf (bidObjImage P) := rfl

@[simp, grind =] lemma bidOptVal_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidOptVal P = sInf (bidObjImage P) := rfl

/-- Optimality predicate for bilevel dispatch (`\mathrm{BiD}`): `(W, xDA, y)` is bilevel-feasible
and minimizes `systemCost P` over `bidFeasibleSet P`. -/
def IsBiDOptimal (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsBiDFeasible P W xDA y ∧
    IsMinOn (fun z ↦ systemCost P z.2.1 z.2.2) (bidFeasibleSet P) (W, xDA, y)

lemma isBiDOptimal_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    IsBiDOptimal P W xDA y =
      (IsBiDFeasible P W xDA y ∧
        IsMinOn (fun z ↦ systemCost P z.2.1 z.2.2) (bidFeasibleSet P) (W, xDA, y)) := rfl

@[simp, grind =] lemma isBiDOptimal_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsBiDOptimal P W xDA y ↔
      (IsBiDFeasible P W xDA y ∧
        IsMinOn (fun z ↦ systemCost P z.2.1 z.2.2) (bidFeasibleSet P) (W, xDA, y)) := Iff.rfl

/-- Under physical market parameters and no-arbitrage costs, `bidObjImage P` is bounded below. -/
theorem bddBelow_bidObjImage (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow (bidObjImage P) := by
  refine (bddBelow_systemCost_bilevel P hPhys hCost).mono ?_
  rintro _ ⟨⟨W, xDA, y⟩, hBiD, rfl⟩
  exact ⟨(W, xDA, y), ⟨hBiD.da_feasible, hBiD.rt_feasible⟩, rfl⟩

/-- Any bilevel-feasible triple upper-bounds `bidOptVal P` when `bidObjImage P` is bounded
below. -/
theorem bidOptVal_le_of_isBiDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hBdd : BddBelow (bidObjImage P)) (hBiD : IsBiDFeasible P W xDA y) :
    bidOptVal P ≤ systemCost P xDA y :=
  csInf_le hBdd ⟨(W, xDA, y), hBiD, rfl⟩

/-- Any uniform lower bound on `systemCost P` over nonempty `bidFeasibleSet P` lower-bounds
`bidOptVal P`. -/
theorem le_bidOptVal {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} {m : ℝ}
    (hNe : (bidFeasibleSet P).Nonempty)
    (hLe : ∀ W xDA y, IsBiDFeasible P W xDA y → m ≤ systemCost P xDA y) :
    m ≤ bidOptVal P := by
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨⟨W, xDA, y⟩, hBiD, rfl⟩
  exact hLe W xDA y hBiD

/-- A bilevel-optimal triple is bilevel-feasible. -/
theorem IsBiDOptimal.feasible {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsBiDOptimal P W xDA y) : IsBiDFeasible P W xDA y :=
  h.1

/-- A bilevel-optimal triple minimizes `systemCost P` on `bidFeasibleSet P`. -/
theorem IsBiDOptimal.isMinOn {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsBiDOptimal P W xDA y) :
    IsMinOn (fun z ↦ systemCost P z.2.1 z.2.2) (bidFeasibleSet P) (W, xDA, y) :=
  h.2

/-- Any bilevel-feasible triple has expected system cost at least a bilevel-optimal triple. -/
theorem IsBiDOptimal.le_of_feasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W W' : VresUnit → Fin horizon → ℝ}
    {xDA xDA' : DASchedule Bus ConvUnit VresUnit horizon}
    {y y' : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsBiDOptimal P W xDA y) (h' : IsBiDFeasible P W' xDA' y') :
    systemCost P xDA y ≤ systemCost P xDA' y' :=
  isMinOn_iff.mp h.2 (W', xDA', y') h'

/-- The expected system cost of a bilevel-optimal triple equals `bidOptVal P`. -/
theorem IsBiDOptimal.systemCost_eq_bidOptVal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsBiDOptimal P W xDA y) :
    systemCost P xDA y = bidOptVal P :=
  (Optimization.sInf_eq_value_of_isMinOn h.2 h.1).symm

end BiDOpt

end BilevelDispatchSection

/-! ### 2. Myopic Dispatch (`MyD`) -/

section MyopicDispatchSection

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

section MyopicBid

variable [Fintype Scenario]

/-- Myopic day-ahead VRES quantity bid equal to the expected forecast realization
`\mathbb{E}_{\omega \in \Omega}[\widetilde{W}_{k,t,\omega}]`. -/
noncomputable def myopicBid (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (k : VresUnit) (t : Fin horizon) : ℝ :=
  Optimization.scenarioExpectation P.prob (fun ω ↦ P.rtVres k t ω)

lemma myopicBid_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (k : VresUnit) (t : Fin horizon) :
    myopicBid P k t = Optimization.scenarioExpectation P.prob (fun ω ↦ P.rtVres k t ω) := rfl

@[simp, grind =] lemma myopicBid_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (k : VresUnit) (t : Fin horizon) :
    myopicBid P k t = Optimization.scenarioExpectation P.prob (fun ω ↦ P.rtVres k t ω) := rfl

/-- Under physical market parameters, the expected-forecast VRES bid lies in
`[0, \overline{W}_k]`. -/
theorem myopicBid_bounds (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) (k : VresUnit) (t : Fin horizon) :
    0 ≤ myopicBid P k t ∧ myopicBid P k t ≤ P.vresCap k := by
  rw [myopicBid_apply]
  exact Optimization.scenarioExpectation_mem_convex
    (convex_Icc (0 : ℝ) (P.vresCap k)) hPhys.prob_weights
    fun ω ↦ ⟨hPhys.rtVres_nonneg k t ω, hPhys.rtVres_le_cap k t ω⟩

end MyopicBid

section MyDFeasibleAndOpt

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
  [Fintype Scenario] [DecidableEq Bus]

/-- Myopic dispatch (`\mathrm{MyD}`) feasibility predicate: `xDA` clears the day-ahead market
optimally under the expected-forecast VRES bid `myopicBid P`, and `y ω` clears the real-time
market optimally in every scenario `ω`. -/
def IsMyDFeasible (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsDAOptimal P (myopicBid P) xDA ∧ ∀ ω : Scenario, IsRTOptimal P xDA ω (y ω)

lemma isMyDFeasible_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    IsMyDFeasible P xDA y =
      (IsDAOptimal P (myopicBid P) xDA ∧ ∀ ω : Scenario, IsRTOptimal P xDA ω (y ω)) := rfl

@[simp, grind =] lemma isMyDFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsMyDFeasible P xDA y ↔
      (IsDAOptimal P (myopicBid P) xDA ∧ ∀ ω : Scenario, IsRTOptimal P xDA ω (y ω)) := Iff.rfl

/-- Myopic dispatch feasible set of pairs `(xDA, y)`. -/
def mydFeasibleSet (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Set (DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon)) :=
  {z | IsMyDFeasible P z.1 z.2}

lemma mydFeasibleSet_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    mydFeasibleSet P = {z | IsMyDFeasible P z.1 z.2} := rfl

@[simp, grind =] lemma mydFeasibleSet_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    mydFeasibleSet P = {z | IsMyDFeasible P z.1 z.2} := rfl

lemma mem_mydFeasibleSet_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {z : DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon)} :
    z ∈ mydFeasibleSet P ↔ IsMyDFeasible P z.1 z.2 := Iff.rfl

/-- Set of expected system cost values attained by myopic-dispatch feasible pairs. -/
noncomputable def mydObjImage (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Set ℝ :=
  (fun z ↦ systemCost P z.1 z.2) '' mydFeasibleSet P

lemma mydObjImage_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    mydObjImage P = (fun z ↦ systemCost P z.1 z.2) '' mydFeasibleSet P := rfl

@[simp, grind =] lemma mydObjImage_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    mydObjImage P = (fun z ↦ systemCost P z.1 z.2) '' mydFeasibleSet P := rfl

lemma mem_mydObjImage_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} {r : ℝ} :
    r ∈ mydObjImage P ↔ ∃ xDA y, IsMyDFeasible P xDA y ∧ systemCost P xDA y = r := by
  constructor
  · rintro ⟨⟨xDA, y⟩, hz, rfl⟩
    exact ⟨xDA, y, hz, rfl⟩
  · rintro ⟨xDA, y, h, rfl⟩
    exact ⟨(xDA, y), h, rfl⟩

/-- Optimal expected system cost `S^{\mathrm{MyD}}` of the myopic dispatch problem. -/
noncomputable def mydOptVal (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) : ℝ :=
  sInf (mydObjImage P)

lemma mydOptVal_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    mydOptVal P = sInf (mydObjImage P) := rfl

@[simp, grind =] lemma mydOptVal_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    mydOptVal P = sInf (mydObjImage P) := rfl

/-- Optimality predicate for myopic dispatch (`\mathrm{MyD}`): `(xDA, y)` is myopic-feasible and
minimizes `systemCost P` over `mydFeasibleSet P`. -/
def IsMyDOptimal (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsMyDFeasible P xDA y ∧
    IsMinOn (fun z ↦ systemCost P z.1 z.2) (mydFeasibleSet P) (xDA, y)

lemma isMyDOptimal_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    IsMyDOptimal P xDA y =
      (IsMyDFeasible P xDA y ∧
        IsMinOn (fun z ↦ systemCost P z.1 z.2) (mydFeasibleSet P) (xDA, y)) := rfl

@[simp, grind =] lemma isMyDOptimal_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsMyDOptimal P xDA y ↔
      (IsMyDFeasible P xDA y ∧
        IsMinOn (fun z ↦ systemCost P z.1 z.2) (mydFeasibleSet P) (xDA, y)) := Iff.rfl

section MyDProjections

variable {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
  {xDA : DASchedule Bus ConvUnit VresUnit horizon}
  {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}

/-- Day-ahead optimality of `xDA` under `myopicBid P` for a myopic-feasible pair. -/
theorem IsMyDFeasible.da_optimal (h : IsMyDFeasible P xDA y) :
    IsDAOptimal P (myopicBid P) xDA :=
  h.1

/-- Day-ahead feasibility of `xDA` under `myopicBid P` for a myopic-feasible pair. -/
theorem IsMyDFeasible.da_feasible (h : IsMyDFeasible P xDA y) :
    IsDAFeasible P (myopicBid P) xDA :=
  h.1.feasible

/-- Scenario-wise real-time optimality of `y ω` given `xDA` for a myopic-feasible pair. -/
theorem IsMyDFeasible.rt_optimal (h : IsMyDFeasible P xDA y) (ω : Scenario) :
    IsRTOptimal P xDA ω (y ω) :=
  h.2 ω

/-- Scenario-wise real-time feasibility of `y ω` given `xDA` for a myopic-feasible pair. -/
theorem IsMyDFeasible.rt_feasible (h : IsMyDFeasible P xDA y) (ω : Scenario) :
    IsRTFeasible P xDA ω (y ω) :=
  (h.2 ω).feasible

/-- Under physical market parameters, every myopic-feasible schedule `(xDA, y)` embeds into
bilevel dispatch with VRES bid `myopicBid P`. -/
theorem IsMyDFeasible.to_isBiDFeasible (h : IsMyDFeasible P xDA y) (hPhys : IsPhysicalMarket P) :
    IsBiDFeasible P (myopicBid P) xDA y :=
  ⟨myopicBid_bounds P hPhys, h.da_optimal, h.rt_feasible⟩

end MyDProjections

/-- Under physical market parameters and no-arbitrage costs, `mydObjImage P` is bounded below. -/
theorem bddBelow_mydObjImage (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow (mydObjImage P) :=
  ⟨0, by
    rintro _ ⟨⟨xDA, y⟩, hMyD, rfl⟩
    exact systemCost_nonneg hPhys hCost hMyD.da_feasible hMyD.rt_feasible⟩

/-- Any myopic-feasible pair upper-bounds `mydOptVal P` when `mydObjImage P` is bounded below. -/
theorem mydOptVal_le_of_isMyDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hBdd : BddBelow (mydObjImage P)) (hMyD : IsMyDFeasible P xDA y) :
    mydOptVal P ≤ systemCost P xDA y :=
  csInf_le hBdd ⟨(xDA, y), hMyD, rfl⟩

/-- Any uniform lower bound on `systemCost P` over nonempty `mydFeasibleSet P` lower-bounds
`mydOptVal P`. -/
theorem le_mydOptVal {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} {m : ℝ}
    (hNe : (mydFeasibleSet P).Nonempty)
    (hLe : ∀ xDA y, IsMyDFeasible P xDA y → m ≤ systemCost P xDA y) :
    m ≤ mydOptVal P := by
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨⟨xDA, y⟩, hMyD, rfl⟩
  exact hLe xDA y hMyD

/-- A myopic-optimal pair is myopic-feasible. -/
theorem IsMyDOptimal.feasible {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsMyDOptimal P xDA y) : IsMyDFeasible P xDA y :=
  h.1

/-- A myopic-optimal pair minimizes `systemCost P` on `mydFeasibleSet P`. -/
theorem IsMyDOptimal.isMinOn {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsMyDOptimal P xDA y) :
    IsMinOn (fun z ↦ systemCost P z.1 z.2) (mydFeasibleSet P) (xDA, y) :=
  h.2

/-- Any myopic-feasible pair has expected system cost at least a myopic-optimal pair. -/
theorem IsMyDOptimal.le_of_feasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA xDA' : DASchedule Bus ConvUnit VresUnit horizon}
    {y y' : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsMyDOptimal P xDA y) (h' : IsMyDFeasible P xDA' y') :
    systemCost P xDA y ≤ systemCost P xDA' y' :=
  isMinOn_iff.mp h.2 (xDA', y') h'

/-- The expected system cost of a myopic-optimal pair equals `mydOptVal P`. -/
theorem IsMyDOptimal.systemCost_eq_mydOptVal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsMyDOptimal P xDA y) :
    systemCost P xDA y = mydOptVal P :=
  (Optimization.sInf_eq_value_of_isMinOn h.2 h.1).symm

end MyDFeasibleAndOpt

end MyopicDispatchSection

/-! ### 3. Stochastic Dispatch (`StD`) -/

section StochasticDispatchSection

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

section StDFeasible

variable [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- Stochastic dispatch (`\mathrm{StD}`) feasibility predicate: joint day-ahead feasibility
under installed VRES capacity `P.vresCap` and scenario-wise real-time feasibility without
day-ahead optimality constraints. -/
def IsStDFeasible (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsDAFeasible P (fun k _ ↦ P.vresCap k) xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)

lemma isStDFeasible_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    IsStDFeasible P xDA y =
      (IsDAFeasible P (fun k _ ↦ P.vresCap k) xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) :=
  rfl

@[simp, grind =] lemma isStDFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsStDFeasible P xDA y ↔
      (IsDAFeasible P (fun k _ ↦ P.vresCap k) xDA ∧ ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) :=
  Iff.rfl

/-- Stochastic dispatch feasible set of pairs `(xDA, y)`. -/
def stdFeasibleSet (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Set (DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon)) :=
  {z | IsStDFeasible P z.1 z.2}

lemma stdFeasibleSet_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    stdFeasibleSet P = {z | IsStDFeasible P z.1 z.2} := rfl

@[simp, grind =] lemma stdFeasibleSet_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    stdFeasibleSet P = {z | IsStDFeasible P z.1 z.2} := rfl

lemma mem_stdFeasibleSet_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {z : DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon)} :
    z ∈ stdFeasibleSet P ↔ IsStDFeasible P z.1 z.2 := Iff.rfl

section StDProjections

variable {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
  {W : VresUnit → Fin horizon → ℝ}
  {xDA : DASchedule Bus ConvUnit VresUnit horizon}
  {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}

/-- Day-ahead feasibility of `xDA` under `P.vresCap` for a stochastic-dispatch feasible pair. -/
theorem IsStDFeasible.da_feasible (h : IsStDFeasible P xDA y) :
    IsDAFeasible P (fun k _ ↦ P.vresCap k) xDA :=
  h.1

/-- Scenario-wise real-time feasibility of `y ω` given `xDA` for a stochastic-dispatch feasible
pair. -/
theorem IsStDFeasible.rt_feasible (h : IsStDFeasible P xDA y) (ω : Scenario) :
    IsRTFeasible P xDA ω (y ω) :=
  h.2 ω

/-- Every bilevel-feasible triple `(W, xDA, y)` yields a stochastic-dispatch feasible pair
`(xDA, y)` by monotonicity of day-ahead feasibility in the VRES offer bound. -/
theorem IsBiDFeasible.to_isStDFeasible (h : IsBiDFeasible P W xDA y) :
    IsStDFeasible P xDA y :=
  ⟨h.da_feasible.mono_bid fun k t ↦ (h.bid_bounds k t).2, h.rt_feasible⟩

/-- Under physical market parameters, every myopic-feasible pair `(xDA, y)` is
stochastic-dispatch feasible. -/
theorem IsMyDFeasible.to_isStDFeasible [Fintype Bus] [Fintype Scenario]
    (h : IsMyDFeasible P xDA y) (hPhys : IsPhysicalMarket P) :
    IsStDFeasible P xDA y :=
  (h.to_isBiDFeasible hPhys).to_isStDFeasible

end StDProjections

end StDFeasible

section StDOpt

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
  [Fintype Scenario] [DecidableEq Bus]

/-- Set of expected system cost values attained by stochastic-dispatch feasible pairs. -/
noncomputable def stdObjImage (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Set ℝ :=
  (fun z ↦ systemCost P z.1 z.2) '' stdFeasibleSet P

lemma stdObjImage_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    stdObjImage P = (fun z ↦ systemCost P z.1 z.2) '' stdFeasibleSet P := rfl

@[simp, grind =] lemma stdObjImage_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    stdObjImage P = (fun z ↦ systemCost P z.1 z.2) '' stdFeasibleSet P := rfl

lemma mem_stdObjImage_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} {r : ℝ} :
    r ∈ stdObjImage P ↔ ∃ xDA y, IsStDFeasible P xDA y ∧ systemCost P xDA y = r := by
  constructor
  · rintro ⟨⟨xDA, y⟩, hz, rfl⟩
    exact ⟨xDA, y, hz, rfl⟩
  · rintro ⟨xDA, y, h, rfl⟩
    exact ⟨(xDA, y), h, rfl⟩

/-- Optimal expected system cost `S^{\mathrm{StD}}` of the stochastic dispatch problem. -/
noncomputable def stdOptVal (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) : ℝ :=
  sInf (stdObjImage P)

lemma stdOptVal_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    stdOptVal P = sInf (stdObjImage P) := rfl

@[simp, grind =] lemma stdOptVal_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    stdOptVal P = sInf (stdObjImage P) := rfl

/-- Optimality predicate for stochastic dispatch (`\mathrm{StD}`): `(xDA, y)` is
stochastic-dispatch feasible and minimizes `systemCost P` over `stdFeasibleSet P`. -/
def IsStDOptimal (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsStDFeasible P xDA y ∧
    IsMinOn (fun z ↦ systemCost P z.1 z.2) (stdFeasibleSet P) (xDA, y)

lemma isStDOptimal_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    IsStDOptimal P xDA y =
      (IsStDFeasible P xDA y ∧
        IsMinOn (fun z ↦ systemCost P z.1 z.2) (stdFeasibleSet P) (xDA, y)) := rfl

@[simp, grind =] lemma isStDOptimal_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsStDOptimal P xDA y ↔
      (IsStDFeasible P xDA y ∧
        IsMinOn (fun z ↦ systemCost P z.1 z.2) (stdFeasibleSet P) (xDA, y)) := Iff.rfl

/-- Under physical market parameters and no-arbitrage costs, `stdObjImage P` is bounded below. -/
theorem bddBelow_stdObjImage (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow (stdObjImage P) :=
  bddBelow_systemCost P (fun k _ ↦ P.vresCap k) hPhys hCost

/-- Any stochastic-dispatch feasible pair upper-bounds `stdOptVal P` when `stdObjImage P` is
bounded below. -/
theorem stdOptVal_le_of_isStDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hBdd : BddBelow (stdObjImage P)) (hStD : IsStDFeasible P xDA y) :
    stdOptVal P ≤ systemCost P xDA y :=
  csInf_le hBdd ⟨(xDA, y), hStD, rfl⟩

/-- Any uniform lower bound on `systemCost P` over nonempty `stdFeasibleSet P` lower-bounds
`stdOptVal P`. -/
theorem le_stdOptVal {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} {m : ℝ}
    (hNe : (stdFeasibleSet P).Nonempty)
    (hLe : ∀ xDA y, IsStDFeasible P xDA y → m ≤ systemCost P xDA y) :
    m ≤ stdOptVal P := by
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨⟨xDA, y⟩, hStD, rfl⟩
  exact hLe xDA y hStD

/-- A stochastic-dispatch optimal pair is stochastic-dispatch feasible. -/
theorem IsStDOptimal.feasible {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsStDOptimal P xDA y) : IsStDFeasible P xDA y :=
  h.1

/-- A stochastic-dispatch optimal pair minimizes `systemCost P` on `stdFeasibleSet P`. -/
theorem IsStDOptimal.isMinOn {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsStDOptimal P xDA y) :
    IsMinOn (fun z ↦ systemCost P z.1 z.2) (stdFeasibleSet P) (xDA, y) :=
  h.2

/-- Any stochastic-dispatch feasible pair has expected system cost at least an optimal pair. -/
theorem IsStDOptimal.le_of_feasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA xDA' : DASchedule Bus ConvUnit VresUnit horizon}
    {y y' : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsStDOptimal P xDA y) (h' : IsStDFeasible P xDA' y') :
    systemCost P xDA y ≤ systemCost P xDA' y' :=
  isMinOn_iff.mp h.2 (xDA', y') h'

/-- The expected system cost of a stochastic-dispatch optimal pair equals `stdOptVal P`. -/
theorem IsStDOptimal.systemCost_eq_stdOptVal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (h : IsStDOptimal P xDA y) :
    systemCost P xDA y = stdOptVal P :=
  (Optimization.sInf_eq_value_of_isMinOn h.2 h.1).symm

end StDOpt

end StochasticDispatchSection

/-! ### 4. System Cost Ordering (`S^{\mathrm{MyD}} \ge S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}`) -/

section CostOrdering

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
  [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
  [Fintype Scenario] [DecidableEq Bus]

/-- Stochastic dispatch lower-bounds bilevel dispatch in infimal expected system cost:
`S^{\mathrm{StD}} \le S^{\mathrm{BiD}}`. -/
theorem stdOptVal_le_bidOptVal
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hBiDNe : (bidFeasibleSet P).Nonempty) (hBdd : BddBelow (stdObjImage P)) :
    stdOptVal P ≤ bidOptVal P := by
  let proj : (VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) →
      DASchedule Bus ConvUnit VresUnit horizon ×
        (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) := fun z ↦ (z.2.1, z.2.2)
  have hSub : proj '' bidFeasibleSet P ⊆ stdFeasibleSet P := by
    rintro _ ⟨⟨W, xDA, y⟩, hBiD, rfl⟩
    exact hBiD.to_isStDFeasible
  have hImg : (fun z ↦ systemCost P z.1 z.2) '' (proj '' bidFeasibleSet P) = bidObjImage P := by
    ext r
    simp only [Set.mem_image, bidObjImage_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨proj z, ⟨z, hz, rfl⟩, rfl⟩
  rw [stdOptVal_apply, bidOptVal_apply, ← hImg]
  exact Optimization.csInf_le_csInf_of_relaxation hSub (hBiDNe.image proj) hBdd

/-- Bilevel dispatch lower-bounds myopic dispatch in infimal expected system cost:
`S^{\mathrm{BiD}} \le S^{\mathrm{MyD}}`. -/
theorem bidOptVal_le_mydOptVal
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) (hMyDNe : (mydFeasibleSet P).Nonempty)
    (hBdd : BddBelow (bidObjImage P)) :
    bidOptVal P ≤ mydOptVal P := by
  let embed : DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) →
      (VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
        (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :=
    fun z ↦ (myopicBid P, z.1, z.2)
  have hSub : embed '' mydFeasibleSet P ⊆ bidFeasibleSet P := by
    rintro _ ⟨⟨xDA, y⟩, hMyD, rfl⟩
    exact hMyD.to_isBiDFeasible hPhys
  have hImg :
      (fun z ↦ systemCost P z.2.1 z.2.2) '' (embed '' mydFeasibleSet P) = mydObjImage P := by
    ext r
    simp only [Set.mem_image, mydObjImage_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨embed z, ⟨z, hz, rfl⟩, rfl⟩
  rw [bidOptVal_apply, mydOptVal_apply, ← hImg]
  exact Optimization.csInf_le_csInf_of_relaxation hSub (hMyDNe.image embed) hBdd

/-- Infimal expected system cost sandwich across stochastic, bilevel, and myopic dispatch:
`S^{\mathrm{StD}} \le S^{\mathrm{BiD}} \le S^{\mathrm{MyD}}`. -/
theorem proposition1_cost_sandwich
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P)
    (hMyDNe : (mydFeasibleSet P).Nonempty) :
    stdOptVal P ≤ bidOptVal P ∧ bidOptVal P ≤ mydOptVal P := by
  have hBiDNe : (bidFeasibleSet P).Nonempty := by
    rcases hMyDNe with ⟨⟨xDA, y⟩, hMyD⟩
    exact ⟨(myopicBid P, xDA, y), hMyD.to_isBiDFeasible hPhys⟩
  exact ⟨stdOptVal_le_bidOptVal P hBiDNe (bddBelow_stdObjImage P hPhys hCost),
    bidOptVal_le_mydOptVal P hPhys hMyDNe (bddBelow_bidObjImage P hPhys hCost)⟩

/-- Any bilevel-feasible triple has expected system cost at least `stdOptVal P`. -/
theorem stdOptVal_le_of_isBiDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hBdd : BddBelow (stdObjImage P)) (hBiD : IsBiDFeasible P W xDA y) :
    stdOptVal P ≤ systemCost P xDA y :=
  stdOptVal_le_of_isStDFeasible hBdd hBiD.to_isStDFeasible

/-- Any myopic-feasible pair has expected system cost at least `bidOptVal P`. -/
theorem bidOptVal_le_of_isMyDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P) (hBdd : BddBelow (bidObjImage P))
    (hMyD : IsMyDFeasible P xDA y) :
    bidOptVal P ≤ systemCost P xDA y :=
  bidOptVal_le_of_isBiDFeasible hBdd (hMyD.to_isBiDFeasible hPhys)

/-- Any myopic-feasible pair has expected system cost at least `stdOptVal P`. -/
theorem stdOptVal_le_of_isMyDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P) (hBdd : BddBelow (stdObjImage P))
    (hMyD : IsMyDFeasible P xDA y) :
    stdOptVal P ≤ systemCost P xDA y :=
  stdOptVal_le_of_isStDFeasible hBdd (hMyD.to_isStDFeasible hPhys)

/-- A stochastic-dispatch optimal pair has expected system cost at most any bilevel-feasible
triple. -/
theorem IsStDOptimal.systemCost_le_of_isBiDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xStD : DASchedule Bus ConvUnit VresUnit horizon}
    {yStD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xBiD : DASchedule Bus ConvUnit VresUnit horizon}
    {yBiD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hStD : IsStDOptimal P xStD yStD) (hBiD : IsBiDFeasible P W xBiD yBiD) :
    systemCost P xStD yStD ≤ systemCost P xBiD yBiD :=
  hStD.le_of_feasible hBiD.to_isStDFeasible

/-- A stochastic-dispatch optimal pair has expected system cost at most any bilevel-optimal
triple. -/
theorem IsStDOptimal.systemCost_le_of_isBiDOptimal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xStD : DASchedule Bus ConvUnit VresUnit horizon}
    {yStD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xBiD : DASchedule Bus ConvUnit VresUnit horizon}
    {yBiD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hStD : IsStDOptimal P xStD yStD) (hBiD : IsBiDOptimal P W xBiD yBiD) :
    systemCost P xStD yStD ≤ systemCost P xBiD yBiD :=
  hStD.systemCost_le_of_isBiDFeasible hBiD.feasible

/-- Under physical market parameters, a bilevel-optimal triple has expected system cost at most
any myopic-feasible pair. -/
theorem IsBiDOptimal.systemCost_le_of_isMyDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xBiD : DASchedule Bus ConvUnit VresUnit horizon}
    {yBiD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {xMyD : DASchedule Bus ConvUnit VresUnit horizon}
    {yMyD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P)
    (hBiD : IsBiDOptimal P W xBiD yBiD) (hMyD : IsMyDFeasible P xMyD yMyD) :
    systemCost P xBiD yBiD ≤ systemCost P xMyD yMyD :=
  hBiD.le_of_feasible (hMyD.to_isBiDFeasible hPhys)

/-- Under physical market parameters, a bilevel-optimal triple has expected system cost at most
any myopic-optimal pair. -/
theorem IsBiDOptimal.systemCost_le_of_isMyDOptimal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xBiD : DASchedule Bus ConvUnit VresUnit horizon}
    {yBiD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {xMyD : DASchedule Bus ConvUnit VresUnit horizon}
    {yMyD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P)
    (hBiD : IsBiDOptimal P W xBiD yBiD) (hMyD : IsMyDOptimal P xMyD yMyD) :
    systemCost P xBiD yBiD ≤ systemCost P xMyD yMyD :=
  hBiD.systemCost_le_of_isMyDFeasible hPhys hMyD.feasible

/-- Optimal-witness expected system cost sandwich across stochastic, bilevel, and myopic
dispatch: `S^{\mathrm{StD}} \le S^{\mathrm{BiD}} \le S^{\mathrm{MyD}}`. -/
theorem proposition1_optimal_witness_sandwich
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xStD : DASchedule Bus ConvUnit VresUnit horizon}
    {yStD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xBiD : DASchedule Bus ConvUnit VresUnit horizon}
    {yBiD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {xMyD : DASchedule Bus ConvUnit VresUnit horizon}
    {yMyD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P)
    (hStD : IsStDOptimal P xStD yStD)
    (hBiD : IsBiDOptimal P W xBiD yBiD)
    (hMyD : IsMyDOptimal P xMyD yMyD) :
    systemCost P xStD yStD ≤ systemCost P xBiD yBiD ∧
      systemCost P xBiD yBiD ≤ systemCost P xMyD yMyD :=
  ⟨hStD.systemCost_le_of_isBiDOptimal hBiD, hBiD.systemCost_le_of_isMyDOptimal hPhys hMyD⟩

end CostOrdering

/-! ### 5. Non-Vacuity & Economic Separation Witness -/

section NonVacuitySeparationWitness

/-- Two-bus, single-line, single-period, two-scenario benchmark parameters with one slow-startup
conventional unit, one VRES unit, and uniform scenario weights. -/
private noncomputable def twoBusSepParams :
    MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 1 where
  fromBus _ := 0; toBus _ := 1; reactance _ := 1; lineCap _ := 50
  convBus _ := 0; isFastStart _ := false; vresBus _ := 0
  genCost _ := 10; noLoadCost _ := 1; startupCost _ := 0; shedCost := 100
  upDispatchCost _ := 15; downDispatchCost _ := 5
  daLoad n _ := if n = 0 then 10 else 0; rtLoad n _ _ := if n = 0 then 10 else 0
  maxGen _ := 100; minGen _ := 0; rampUp _ := 100; rampDown _ := 100
  rtVres _ _ ω := if ω = 0 then 20 else 0; vresCap _ := 20
  initGen _ := 0; initCommit _ := 0; prob := Optimization.uniformWeights (Fin 2)

/-- Myopic day-ahead schedule clearing all `10` MW of expected VRES and leaving the slow unit
uncommitted (`u = 0`). -/
private noncomputable def twoBusSepMyDDA : DASchedule (Fin 2) (Fin 1) (Fin 1) 1 where
  daAngle _ _ := 0; daStartup _ _ := 0; genPower _ _ := 0; vresPower _ _ := 10; daCommit _ _ := 0

/-- Myopic real-time recourse schedule: curtails `10` MW in scenario `0` and sheds `10` MW of
demand in scenario `1` because the slow unit cannot start in real time. -/
private noncomputable def twoBusSepMyDRT (ω : Fin 2) :
    RTSchedule (Fin 2) (Fin 1) (Fin 1) 1 where
  rtAngle _ _ := 0; rtStartup _ _ := 0
  loadShed n _ := if n = 0 ∧ ω = 1 then 10 else 0
  vresCurtail _ _ := if ω = 0 then 10 else 0
  upDispatch _ _ := 0; downDispatch _ _ := 0; rtCommit _ _ := 0

/-- Bilevel/stochastic optimal VRES offer `W = 0`, hedging against zero-wind scenario `1`. -/
private noncomputable def twoBusSepBiDW : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0

/-- Bilevel/stochastic optimal day-ahead schedule committing `u = 1 / 10` (`p^C = 10` MW) of the
slow unit. -/
private noncomputable def twoBusSepBiDDA : DASchedule (Fin 2) (Fin 1) (Fin 1) 1 where
  daAngle _ _ := 0; daStartup _ _ := 0; genPower _ _ := 10; vresPower _ _ := 0
  daCommit _ _ := 1 / 10

/-- Bilevel/stochastic optimal real-time recourse schedule: dispatches down `10` MW and curtails
`10` MW in scenario `0`, and serves all `10` MW of load without shedding in scenario `1`. -/
private noncomputable def twoBusSepBiDRT (ω : Fin 2) :
    RTSchedule (Fin 2) (Fin 1) (Fin 1) 1 where
  rtAngle _ _ := 0; rtStartup _ _ := 0; loadShed _ _ := 0
  vresCurtail _ _ := if ω = 0 then 10 else 0
  upDispatch _ _ := 0; downDispatch _ _ := if ω = 0 then 10 else 0
  rtCommit _ _ := 1 / 10

private lemma twoBusSepParams_isPhysicalMarket : IsPhysicalMarket twoBusSepParams := by
  rw [isPhysicalMarket_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Optimization.isProbWeights_uniformWeights (Fin 2)⟩
  all_goals intro _; (try intro _); (try intro _); simp only [twoBusSepParams]
  all_goals (try split_ifs) <;> norm_num

private lemma twoBusSepParams_hasNoArbitrageCosts : HasNoArbitrageCosts twoBusSepParams := by
  rw [hasNoArbitrageCosts_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try intro _); norm_num [twoBusSepParams]

private lemma myopicBid_twoBusSepParams (k : Fin 1) (t : Fin 1) :
    myopicBid twoBusSepParams k t = 10 := by
  rw [myopicBid_apply, Optimization.scenarioExpectation_apply, Fin.sum_univ_two]
  simp only [twoBusSepParams, Optimization.uniformWeights_apply, Fintype.card_fin, smul_eq_mul]
  norm_num

private lemma systemCost_twoBusSepParams (x : DASchedule (Fin 2) (Fin 1) (Fin 1) 1)
    (y : Fin 2 → RTSchedule (Fin 2) (Fin 1) (Fin 1) 1) :
    systemCost twoBusSepParams x y =
      (10 * x.genPower 0 0 + x.daCommit 0 0 * 1 + x.daStartup 0 0) +
        (1 / 2) * ((15 * (y 0).upDispatch 0 0 - 5 * (y 0).downDispatch 0 0 +
          1 * ((y 0).rtCommit 0 0 - x.daCommit 0 0) + (y 0).rtStartup 0 0) +
          (100 * (y 0).loadShed 0 0 + 100 * (y 0).loadShed 1 0)) +
        (1 / 2) * ((15 * (y 1).upDispatch 0 0 - 5 * (y 1).downDispatch 0 0 +
          1 * ((y 1).rtCommit 0 0 - x.daCommit 0 0) + (y 1).rtStartup 0 0) +
          (100 * (y 1).loadShed 0 0 + 100 * (y 1).loadShed 1 0)) := by
  rw [systemCost_apply, daCost_apply, Fin.sum_univ_two]
  simp only [rtCost_apply, Fin.sum_univ_one, Fin.sum_univ_two, twoBusSepParams,
    Optimization.uniformWeights_apply, Fintype.card_fin]
  norm_num
  ring

private lemma twoBusSepMyD_daOptimal :
    IsDAOptimal twoBusSepParams (myopicBid twoBusSepParams) twoBusSepMyDDA := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hPrevC : ∀ i t, prevValue twoBusSepParams.initCommit twoBusSepMyDDA.daCommit i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hPrevG : ∀ i t, prevValue twoBusSepParams.initGen twoBusSepMyDDA.genPower i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hDA : IsDAFeasible twoBusSepParams (myopicBid twoBusSepParams) twoBusSepMyDDA := by
    refine ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, fun _ _ ↦ ?_,
      fun k t ↦ by rw [myopicBid_twoBusSepParams]; simp [twoBusSepMyDDA],
      fun _ _ ↦ by simp [twoBusSepParams, twoBusSepMyDDA],
      fun _ _ ↦ by simp [twoBusSepMyDDA],
      fun i t ↦ by rw [hPrevC]; simp [twoBusSepParams, twoBusSepMyDDA],
      fun _ _ ↦ by simp [twoBusSepMyDDA],
      fun i t ↦ by rw [hPrevC, hPrevG]; simp [twoBusSepParams, twoBusSepMyDDA],
      fun i t ↦ by rw [hPrevG]; simp [twoBusSepParams, twoBusSepMyDDA]⟩
    · simp [twoBusSepParams, twoBusSepMyDDA, netOutflow_apply, lineFlow_apply]
    · simp [twoBusSepParams, twoBusSepMyDDA, netOutflow_apply, lineFlow_apply, h01.symm]
    · simp [twoBusSepParams, twoBusSepMyDDA, lineFlow_apply]
  refine ⟨hDA, fun x' hx' ↦ ?_⟩
  change daCost twoBusSepParams twoBusSepMyDDA ≤ daCost twoBusSepParams x'
  have hCost0 : daCost twoBusSepParams twoBusSepMyDDA = 0 := by
    rw [daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [twoBusSepParams, twoBusSepMyDDA]
  rw [hCost0]
  exact hx'.daCost_nonneg twoBusSepParams_isPhysicalMarket twoBusSepParams_hasNoArbitrageCosts

private lemma twoBusSepMyD_feasible :
    IsMyDFeasible twoBusSepParams twoBusSepMyDDA twoBusSepMyDRT := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨twoBusSepMyD_daOptimal, fun ω ↦ ?_⟩
  have hPrevC : ∀ i t,
      prevValue twoBusSepParams.initCommit (twoBusSepMyDRT ω).rtCommit i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hPrevG : ∀ i t,
      prevValue twoBusSepParams.initGen (rtTotalGen twoBusSepMyDDA (twoBusSepMyDRT ω)) i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hRT : IsRTFeasible twoBusSepParams twoBusSepMyDDA ω (twoBusSepMyDRT ω) := by
    refine ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩,
      fun _ _ ↦ by simp [twoBusSepParams, twoBusSepMyDRT, lineFlow_apply],
      fun _ _ ↦ by simp [twoBusSepParams, twoBusSepMyDDA, twoBusSepMyDRT],
      fun _ _ ↦ by simp [twoBusSepParams, twoBusSepMyDDA, twoBusSepMyDRT, rtTotalGen_apply],
      fun i t ↦ by
        rw [hPrevC]; simp [twoBusSepParams, twoBusSepMyDDA, twoBusSepMyDRT],
      fun i t ↦ by
        rw [hPrevC, hPrevG]
        simp [twoBusSepParams, twoBusSepMyDDA, twoBusSepMyDRT, rtTotalGen_apply],
      fun i t ↦ by
        rw [hPrevG]; simp [twoBusSepParams, twoBusSepMyDDA, twoBusSepMyDRT, rtTotalGen_apply],
      fun _ _ ↦ by simp [twoBusSepMyDRT],
      fun _ _ ↦ by simp [twoBusSepMyDRT],
      fun _ _ ↦ by simp [twoBusSepMyDRT],
      fun _ _ ↦ by
        simp only [twoBusSepParams, twoBusSepMyDRT]
        fin_cases ω <;> norm_num⟩
    · simp only [twoBusSepParams, twoBusSepMyDDA, twoBusSepMyDRT, rtTotalGen_apply,
        netOutflow_apply, lineFlow_apply, Fin.sum_univ_one]
      fin_cases ω <;> norm_num
    · simp [twoBusSepParams, twoBusSepMyDRT, netOutflow_apply, lineFlow_apply, h01.symm]
    · simp only [twoBusSepParams, twoBusSepMyDRT]
      fin_cases ω <;> norm_num
    · simp [twoBusSepParams, twoBusSepMyDRT, h01.symm]
  refine ⟨hRT, ?_⟩
  clear hPrevC hPrevG hRT
  revert ω
  refine Fin.forall_fin_two.mpr ⟨fun y' hy' ↦ ?_, fun y' hy' ↦ ?_⟩
  · change rtCost twoBusSepParams twoBusSepMyDDA (twoBusSepMyDRT 0) ≤
      rtCost twoBusSepParams twoBusSepMyDDA y'
    have hCommit : y'.rtCommit 0 0 = 0 := by
      simpa [twoBusSepMyDDA] using hy'.slowStart_eq (i := 0) (by simp [twoBusSepParams]) 0
    have hTotBnd := hy'.gen_bounds 0 0
    rw [hCommit, zero_mul, zero_mul, rtTotalGen_apply] at hTotBnd
    simp only [twoBusSepMyDDA] at hTotBnd
    have hDispEq : y'.upDispatch 0 0 = y'.downDispatch 0 0 := by linarith
    have hUpNonneg := hy'.upDispatch_nonneg 0 0
    have hStartNonneg := hy'.rtStartup_nonneg 0 0
    have hShed0Nonneg := (hy'.shed_bounds 0 0).1
    have hShed1Nonneg := (hy'.shed_bounds 1 0).1
    rw [rtCost_apply, rtCost_apply]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, twoBusSepParams, twoBusSepMyDDA,
      twoBusSepMyDRT, hCommit, h01, ↓reduceIte, and_false, sub_self, mul_zero, add_zero]
    linarith
  · change rtCost twoBusSepParams twoBusSepMyDDA (twoBusSepMyDRT 1) ≤
      rtCost twoBusSepParams twoBusSepMyDDA y'
    have hCommit : y'.rtCommit 0 0 = 0 := by
      simpa [twoBusSepMyDDA] using hy'.slowStart_eq (i := 0) (by simp [twoBusSepParams]) 0
    have hTotBnd := hy'.gen_bounds 0 0
    rw [hCommit, zero_mul, zero_mul, rtTotalGen_apply] at hTotBnd
    simp only [twoBusSepMyDDA] at hTotBnd
    have hDispEq : y'.upDispatch 0 0 = y'.downDispatch 0 0 := by linarith
    have hUpNonneg := hy'.upDispatch_nonneg 0 0
    have hStartNonneg := hy'.rtStartup_nonneg 0 0
    have hShed0Nonneg := (hy'.shed_bounds 0 0).1
    have hShed1Nonneg := (hy'.shed_bounds 1 0).1
    have hShed1Zero : y'.loadShed 1 0 = 0 := by
      have hB := hy'.shed_bounds 1 0
      simp only [twoBusSepParams, h01.symm, ↓reduceIte] at hB
      linarith
    have hCurtZero : y'.vresCurtail 0 0 = 0 := by
      have hB := hy'.curtail_bounds 0 0
      simp only [twoBusSepParams, h01.symm, ↓reduceIte] at hB
      linarith
    have hBal := hy'.sum_rtTotalGen_add_vres_eq_load 0
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, twoBusSepParams, h01.symm, ↓reduceIte,
      rtTotalGen_apply, twoBusSepMyDDA, hDispEq, sub_self, zero_add, hCurtZero,
      hShed1Zero] at hBal
    rw [rtCost_apply, rtCost_apply]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, twoBusSepParams, twoBusSepMyDDA,
      twoBusSepMyDRT, hCommit, h01.symm, ↓reduceIte, and_true, sub_self, mul_zero, add_zero]
    linarith

private lemma twoBusSepMyD_cost :
    systemCost twoBusSepParams twoBusSepMyDDA twoBusSepMyDRT = 500 := by
  rw [systemCost_twoBusSepParams]
  simp [twoBusSepMyDDA, twoBusSepMyDRT]
  norm_num

private lemma twoBusSepMyD_lower_bound
    {x : DASchedule (Fin 2) (Fin 1) (Fin 1) 1}
    {y : Fin 2 → RTSchedule (Fin 2) (Fin 1) (Fin 1) 1}
    (h : IsMyDFeasible twoBusSepParams x y) :
    500 ≤ systemCost twoBusSepParams x y := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hDALe : daCost twoBusSepParams x ≤ daCost twoBusSepParams twoBusSepMyDDA :=
    h.da_optimal.le_of_feasible twoBusSepMyD_daOptimal.feasible
  have hDACost0 : daCost twoBusSepParams twoBusSepMyDDA = 0 := by
    rw [daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [twoBusSepParams, twoBusSepMyDDA]
  rw [daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one, hDACost0] at hDALe
  simp only [twoBusSepParams] at hDALe
  have hGenNonneg : 0 ≤ x.genPower 0 0 := by
    have hB := (h.da_feasible.gen_bounds 0 0).1
    simp only [twoBusSepParams, mul_zero] at hB
    exact hB
  have hCommitNonneg : 0 ≤ x.daCommit 0 0 := (h.da_feasible.commit_bounds 0 0).1
  have hStartNonneg : 0 ≤ x.daStartup 0 0 := h.da_feasible.startup_nonneg 0 0
  have hCommitZero : x.daCommit 0 0 = 0 := by linarith
  have hGenZero : x.genPower 0 0 = 0 := by linarith
  have hDispEq : ∀ ω : Fin 2, (y ω).upDispatch 0 0 = (y ω).downDispatch 0 0 := fun ω ↦ by
    have hC : (y ω).rtCommit 0 0 = 0 := by
      simpa [hCommitZero] using
        (h.rt_feasible ω).slowStart_eq (i := 0) (by simp [twoBusSepParams]) 0
    have hB := (h.rt_feasible ω).gen_bounds 0 0
    rw [hC, zero_mul, zero_mul, rtTotalGen_apply, hGenZero, zero_add] at hB
    linarith
  have hRTCommit : ∀ ω : Fin 2, (y ω).rtCommit 0 0 = 0 := fun ω ↦ by
    simpa [hCommitZero] using (h.rt_feasible ω).slowStart_eq (i := 0) (by simp [twoBusSepParams]) 0
  have hShed1Zero : (y 1).loadShed 1 0 = 0 := by
    have hB := (h.rt_feasible 1).shed_bounds 1 0
    simp only [twoBusSepParams, h10, ↓reduceIte] at hB
    linarith
  have hCurt1Zero : (y 1).vresCurtail 0 0 = 0 := by
    have hB := (h.rt_feasible 1).curtail_bounds 0 0
    simp only [twoBusSepParams, h10, ↓reduceIte] at hB
    linarith
  have hBal1 := (h.rt_feasible 1).sum_rtTotalGen_add_vres_eq_load 0
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, twoBusSepParams, h10, ↓reduceIte,
    rtTotalGen_apply, hGenZero, hDispEq 1, zero_add, sub_self, hCurt1Zero, hShed1Zero] at hBal1
  have hShed10 : (y 1).loadShed 0 0 = 10 := by linarith
  rw [systemCost_twoBusSepParams, hGenZero, hCommitZero, hRTCommit 0, hRTCommit 1,
    hDispEq 0, hDispEq 1, hShed10, hShed1Zero]
  linarith [hStartNonneg, (h.rt_feasible 0).rtStartup_nonneg 0 0,
    (h.rt_feasible 1).rtStartup_nonneg 0 0, (h.rt_feasible 0).downDispatch_nonneg 0 0,
    (h.rt_feasible 1).downDispatch_nonneg 0 0, ((h.rt_feasible 0).shed_bounds 0 0).1,
    ((h.rt_feasible 0).shed_bounds 1 0).1]

private lemma twoBusSepMyD_optimal :
    IsMyDOptimal twoBusSepParams twoBusSepMyDDA twoBusSepMyDRT :=
  ⟨twoBusSepMyD_feasible, fun ⟨_, _⟩ hz ↦ by
    change systemCost twoBusSepParams twoBusSepMyDDA twoBusSepMyDRT ≤ systemCost twoBusSepParams _ _
    rw [twoBusSepMyD_cost]
    exact twoBusSepMyD_lower_bound hz⟩

private lemma twoBusSepBiD_feasible :
    IsBiDFeasible twoBusSepParams twoBusSepBiDW twoBusSepBiDDA twoBusSepBiDRT := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hPrevC : ∀ i t, prevValue twoBusSepParams.initCommit twoBusSepBiDDA.daCommit i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hPrevG : ∀ i t, prevValue twoBusSepParams.initGen twoBusSepBiDDA.genPower i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hDAFeas : IsDAFeasible twoBusSepParams twoBusSepBiDW twoBusSepBiDDA := by
    refine ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, fun _ _ ↦ ?_,
      fun _ _ ↦ by simp [twoBusSepBiDW, twoBusSepBiDDA],
      fun _ _ ↦ by simp [twoBusSepParams, twoBusSepBiDDA]; norm_num,
      fun _ _ ↦ by simp [twoBusSepBiDDA]; norm_num,
      fun i t ↦ by rw [hPrevC]; simp [twoBusSepParams, twoBusSepBiDDA],
      fun _ _ ↦ by simp [twoBusSepBiDDA],
      fun i t ↦ by rw [hPrevC, hPrevG]; simp [twoBusSepParams, twoBusSepBiDDA],
      fun i t ↦ by rw [hPrevG]; simp [twoBusSepParams, twoBusSepBiDDA]; norm_num⟩
    · simp [twoBusSepParams, twoBusSepBiDDA, netOutflow_apply, lineFlow_apply]
    · simp [twoBusSepParams, twoBusSepBiDDA, netOutflow_apply, lineFlow_apply, h01.symm]
    · simp [twoBusSepParams, twoBusSepBiDDA, lineFlow_apply]
  have hDAOpt : IsDAOptimal twoBusSepParams twoBusSepBiDW twoBusSepBiDDA := by
    refine ⟨hDAFeas, fun x' hx' ↦ ?_⟩
    change daCost twoBusSepParams twoBusSepBiDDA ≤ daCost twoBusSepParams x'
    have hVres : x'.vresPower 0 0 = 0 := by
      have hB := hx'.vres_bounds 0 0
      simp only [twoBusSepBiDW] at hB
      linarith
    have hBal := hx'.sum_gen_add_vres_eq_load 0
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, twoBusSepParams, h01.symm, ↓reduceIte,
      hVres, add_zero] at hBal
    have hGen10 : x'.genPower 0 0 = 10 := by linarith
    have hGenBnd := (hx'.gen_bounds 0 0).2
    simp only [twoBusSepParams, hGen10] at hGenBnd
    have hStartNonneg := hx'.startup_nonneg 0 0
    rw [daCost_apply, daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp only [twoBusSepParams, twoBusSepBiDDA, hGen10]
    linarith
  refine ⟨fun _ _ ↦ by simp [twoBusSepParams, twoBusSepBiDW], hDAOpt, fun ω ↦ ?_⟩
  have hPrevCRT : ∀ i t,
      prevValue twoBusSepParams.initCommit (twoBusSepBiDRT ω).rtCommit i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hPrevGRT : ∀ i t,
      prevValue twoBusSepParams.initGen (rtTotalGen twoBusSepBiDDA (twoBusSepBiDRT ω)) i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  refine ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩,
    Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩,
    fun _ _ ↦ by simp [twoBusSepParams, twoBusSepBiDRT, lineFlow_apply],
    fun _ _ ↦ by simp [twoBusSepParams, twoBusSepBiDDA, twoBusSepBiDRT],
    fun _ _ ↦ by
      simp only [twoBusSepParams, twoBusSepBiDDA, twoBusSepBiDRT, rtTotalGen_apply]
      fin_cases ω <;> constructor <;> norm_num,
    fun i t ↦ by rw [hPrevCRT]; simp [twoBusSepParams, twoBusSepBiDDA, twoBusSepBiDRT],
    fun i t ↦ by
      rw [hPrevCRT, hPrevGRT]
      simp only [twoBusSepParams, twoBusSepBiDDA, twoBusSepBiDRT, rtTotalGen_apply]
      fin_cases ω <;> norm_num,
    fun i t ↦ by
      rw [hPrevGRT]
      simp only [twoBusSepParams, twoBusSepBiDDA, twoBusSepBiDRT, rtTotalGen_apply]
      fin_cases ω <;> norm_num,
    fun _ _ ↦ by simp [twoBusSepBiDRT],
    fun _ _ ↦ by simp [twoBusSepBiDRT],
    fun _ _ ↦ by simp only [twoBusSepBiDRT]; fin_cases ω <;> norm_num,
    fun _ _ ↦ by simp only [twoBusSepParams, twoBusSepBiDRT]; fin_cases ω <;> norm_num⟩
  · simp only [twoBusSepParams, twoBusSepBiDDA, twoBusSepBiDRT, rtTotalGen_apply,
      netOutflow_apply, lineFlow_apply, Fin.sum_univ_one]
    fin_cases ω <;> norm_num
  · simp [twoBusSepParams, twoBusSepBiDRT, netOutflow_apply, lineFlow_apply, h01.symm]
  · simp [twoBusSepParams, twoBusSepBiDRT]
  · simp [twoBusSepParams, twoBusSepBiDRT, h01.symm]

private lemma twoBusSepBiD_cost :
    systemCost twoBusSepParams twoBusSepBiDDA twoBusSepBiDRT = 751 / 10 := by
  rw [systemCost_twoBusSepParams]
  simp [twoBusSepBiDDA, twoBusSepBiDRT]
  norm_num

private lemma twoBusSepStD_lower_bound
    {x : DASchedule (Fin 2) (Fin 1) (Fin 1) 1}
    {y : Fin 2 → RTSchedule (Fin 2) (Fin 1) (Fin 1) 1}
    (h : IsStDFeasible twoBusSepParams x y) :
    751 / 10 ≤ systemCost twoBusSepParams x y := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hCommit0 : (y 0).rtCommit 0 0 = x.daCommit 0 0 :=
    (h.rt_feasible 0).slowStart_eq (i := 0) (by simp [twoBusSepParams]) 0
  have hCommit1 : (y 1).rtCommit 0 0 = x.daCommit 0 0 :=
    (h.rt_feasible 1).slowStart_eq (i := 0) (by simp [twoBusSepParams]) 0
  have hg0 : 0 ≤ x.genPower 0 0 + (y 0).upDispatch 0 0 - (y 0).downDispatch 0 0 := by
    have hB := ((h.rt_feasible 0).gen_bounds 0 0).1
    rw [rtTotalGen_apply, twoBusSepParams] at hB
    simpa using hB
  have hg1_le : x.genPower 0 0 + (y 1).upDispatch 0 0 - (y 1).downDispatch 0 0 ≤
      x.daCommit 0 0 * 100 := by
    have hB := ((h.rt_feasible 1).gen_bounds 0 0).2
    rw [rtTotalGen_apply, hCommit1] at hB
    simpa [twoBusSepParams] using hB
  have hShed1Zero : (y 1).loadShed 1 0 = 0 := by
    have hB := (h.rt_feasible 1).shed_bounds 1 0
    simp only [twoBusSepParams, h10, ↓reduceIte] at hB
    linarith
  have hCurt1Zero : (y 1).vresCurtail 0 0 = 0 := by
    have hB := (h.rt_feasible 1).curtail_bounds 0 0
    simp only [twoBusSepParams, h10, ↓reduceIte] at hB
    linarith
  have hBal1 := (h.rt_feasible 1).sum_rtTotalGen_add_vres_eq_load 0
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, twoBusSepParams, h10, ↓reduceIte,
    rtTotalGen_apply, hCurt1Zero, hShed1Zero, sub_zero] at hBal1
  rw [systemCost_twoBusSepParams, hCommit0, hCommit1]
  linarith [h.da_feasible.startup_nonneg 0 0, (h.rt_feasible 0).rtStartup_nonneg 0 0,
    (h.rt_feasible 1).rtStartup_nonneg 0 0, (h.rt_feasible 0).upDispatch_nonneg 0 0,
    (h.rt_feasible 1).downDispatch_nonneg 0 0, ((h.rt_feasible 0).shed_bounds 0 0).1,
    ((h.rt_feasible 0).shed_bounds 1 0).1, ((h.rt_feasible 1).shed_bounds 0 0).1]

private lemma twoBusSepBiD_optimal :
    IsBiDOptimal twoBusSepParams twoBusSepBiDW twoBusSepBiDDA twoBusSepBiDRT :=
  ⟨twoBusSepBiD_feasible, fun ⟨_, _, _⟩ hz ↦ by
    change systemCost twoBusSepParams twoBusSepBiDDA twoBusSepBiDRT ≤ systemCost twoBusSepParams _ _
    rw [twoBusSepBiD_cost]
    exact twoBusSepStD_lower_bound hz.to_isStDFeasible⟩

private lemma twoBusSepStD_optimal :
    IsStDOptimal twoBusSepParams twoBusSepBiDDA twoBusSepBiDRT :=
  ⟨twoBusSepBiD_feasible.to_isStDFeasible, fun ⟨_, _⟩ hz ↦ by
    change systemCost twoBusSepParams twoBusSepBiDDA twoBusSepBiDRT ≤ systemCost twoBusSepParams _ _
    rw [twoBusSepBiD_cost]
    exact twoBusSepStD_lower_bound hz⟩

/-- Economic separation and non-vacuity witness on a two-bus, single-line, single-period,
two-scenario power system with a slow-startup conventional generator: stochastic and bilevel
dispatch both achieve `751 / 10`, whereas myopic dispatch incurs `500`, giving strict separation
`S^{\mathrm{StD}} = S^{\mathrm{BiD}} < S^{\mathrm{MyD}}`. -/
theorem exists_strict_myd_gt_bid_eq_std_twoBus :
    ∃ P : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 1,
      IsPhysicalMarket P ∧ HasNoArbitrageCosts P ∧
        (mydFeasibleSet P).Nonempty ∧ (bidFeasibleSet P).Nonempty ∧
        (stdFeasibleSet P).Nonempty ∧
        stdOptVal P = 751 / 10 ∧ bidOptVal P = 751 / 10 ∧ mydOptVal P = 500 ∧
        stdOptVal P ≤ bidOptVal P ∧ bidOptVal P < mydOptVal P := by
  refine ⟨twoBusSepParams, twoBusSepParams_isPhysicalMarket, twoBusSepParams_hasNoArbitrageCosts,
    ⟨(twoBusSepMyDDA, twoBusSepMyDRT), twoBusSepMyD_feasible⟩,
    ⟨(twoBusSepBiDW, twoBusSepBiDDA, twoBusSepBiDRT), twoBusSepBiD_feasible⟩,
    ⟨(twoBusSepBiDDA, twoBusSepBiDRT), twoBusSepBiD_feasible.to_isStDFeasible⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (twoBusSepStD_optimal.systemCost_eq_stdOptVal).symm.trans twoBusSepBiD_cost
  · exact (twoBusSepBiD_optimal.systemCost_eq_bidOptVal).symm.trans twoBusSepBiD_cost
  · exact (twoBusSepMyD_optimal.systemCost_eq_mydOptVal).symm.trans twoBusSepMyD_cost
  · rw [(twoBusSepStD_optimal.systemCost_eq_stdOptVal).symm.trans twoBusSepBiD_cost,
      (twoBusSepBiD_optimal.systemCost_eq_bidOptVal).symm.trans twoBusSepBiD_cost]
  · rw [(twoBusSepBiD_optimal.systemCost_eq_bidOptVal).symm.trans twoBusSepBiD_cost,
      (twoBusSepMyD_optimal.systemCost_eq_mydOptVal).symm.trans twoBusSepMyD_cost]
    norm_num

/-- Optimal-witness non-vacuity and strict separation on the two-bus slow-unit system, exhibiting
simultaneous optimal schedules for stochastic, bilevel, and myopic dispatch. -/
theorem exists_strict_optimal_witnesses_twoBus :
    ∃ (P : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 1)
      (xStD : DASchedule (Fin 2) (Fin 1) (Fin 1) 1)
      (yStD : Fin 2 → RTSchedule (Fin 2) (Fin 1) (Fin 1) 1)
      (W : Fin 1 → Fin 1 → ℝ)
      (xBiD : DASchedule (Fin 2) (Fin 1) (Fin 1) 1)
      (yBiD : Fin 2 → RTSchedule (Fin 2) (Fin 1) (Fin 1) 1)
      (xMyD : DASchedule (Fin 2) (Fin 1) (Fin 1) 1)
      (yMyD : Fin 2 → RTSchedule (Fin 2) (Fin 1) (Fin 1) 1),
      IsPhysicalMarket P ∧ HasNoArbitrageCosts P ∧
        IsStDOptimal P xStD yStD ∧ IsBiDOptimal P W xBiD yBiD ∧
        IsMyDOptimal P xMyD yMyD ∧
        systemCost P xStD yStD = 751 / 10 ∧ systemCost P xBiD yBiD = 751 / 10 ∧
        systemCost P xMyD yMyD = 500 ∧
        systemCost P xStD yStD ≤ systemCost P xBiD yBiD ∧
        systemCost P xBiD yBiD < systemCost P xMyD yMyD := by
  refine ⟨twoBusSepParams, twoBusSepBiDDA, twoBusSepBiDRT, twoBusSepBiDW,
    twoBusSepBiDDA, twoBusSepBiDRT, twoBusSepMyDDA, twoBusSepMyDRT,
    twoBusSepParams_isPhysicalMarket, twoBusSepParams_hasNoArbitrageCosts,
    twoBusSepStD_optimal, twoBusSepBiD_optimal, twoBusSepMyD_optimal,
    twoBusSepBiD_cost, twoBusSepBiD_cost, twoBusSepMyD_cost, ?_, ?_⟩
  · rw [twoBusSepBiD_cost]
  · rw [twoBusSepBiD_cost, twoBusSepMyD_cost]; norm_num

end NonVacuitySeparationWitness

end Papers.arxiv_2312_03868
