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

public import Papers.arxiv_2312_03868.BilevelDispatch
public import Papers.arxiv_2312_03868.DayAheadDuality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples and Sharp Repairs for Two-Settlement Bilevel VRES Scheduling

This module provides compiling Lean 4 counterexamples (on genuine power-system instances
satisfying `IsPhysicalMarket` and `HasNoArbitrageCosts`) and sharp mathematical repairs for the
three compiled-source discrepancies in `main_revision_nocolor.tex`
(`arXiv:2312.03868v1`):

1. **Unconstrained upper-level VRES quantity offer in Problem BiD** (`\label{prob:bilevel_clearing}`
   and Proposition 1, lines 415--423 and 467--474):
   - *Counterexample (`erratum_proposition1_unconstrained_bid_counterexample`)*: On the single-bus
     system `erratum1Params` (`daLoad = 20`, `rtLoad = 10`, `vresCap = 10`, `rtVres = 10`,
     `genCost = 10`, `downDispatchCost = 8`), leaving `W` unconstrained in Problem BiD permits an
     over-capacity day-ahead bid `W = 20 > 10 = \overline{W}`, yielding expected system cost `0`,
     whereas every stochastic-dispatch schedule (`W = \overline{W} = 10`) incurs system cost at
     least `20` (attained at `20`), violating `S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}`.
   - *Sharp repair (`proposition1_repaired_bid_ge_std`, `proposition1_repaired_cost_chain`)*:
     Enforcing the physical capacity cap `0 \le W_{k,t} \le \overline{W}_k` on upper-level VRES
     offers restores `S^{\mathrm{MyD}} \ge S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}`.

2. **Directed-line sending-end-only nodal balance and angle stationarity** (`\eqref{eq:dabalance}`,
   `\eqref{eq:rtbalance}`, `\eqref{eq:statz}`, lines 118, 307--309, 373--375, 521--522):
   - *Counterexample 2a (`erratum_directed_balance_infeasible_counterexample`)*: On a two-bus,
     one-directed-line (`0 \to 1`) system with generation at bus `0` and demand `10` at bus `1`,
     the literal sending-end-only balance `IsDALiteralBalanceFeasible` is infeasible because bus `1`
     has no outgoing lines, whereas the net-outflow balance `IsDAFeasible` is feasible.
   - *Counterexample 2b (`erratum_statz_strong_duality_counterexample`)*: On the same two-bus,
     one-directed-line (`0 \to 1`) system with demand `10` at bus `0` and `0` at bus `1`, the
     minimum primal day-ahead cost is `100`, yet every nonnegative dual `lam` satisfying the
     literal angle stationarity condition `IsLiteralAngleStationary` (`\eqref{eq:statz}`) has
     `literalDualObj P 0 lam \le 0`, falsifying strong duality `f^{\mathrm{DA}} = g^{\mathrm{DA}}`.
   - *Sharp repair (`IsAngleStationary`)*: Differentiating the net nodal outflow `netOutflow`
     yields the symmetric branch potential difference
     `\lambda_{\mathrm{from}(e),t}^b - \lambda_{\mathrm{to}(e),t}^b - \underline{\lambda}_{e,t}
     + \overline{\lambda}_{e,t}` in `IsAngleStationary`, restoring weak and strong duality.

3. **Omitted initial-state terms in the dual objective and un-truncated terminal `t + 1` multipliers
   in KKT stationarity** (`\eqref{eq:stata}`, `\eqref{eq:stat}`, `\eqref{eq:dualobj}`, lines 351,
   509--517, 531--534):
   - *Counterexample 3a (`erratum_dualobj_weak_duality_counterexample`)*: On a single-bus system
     with nonzero pre-horizon state `initGen = 10`, `initCommit = 1` and `daLoad = 15`, the
     minimum primal day-ahead cost is `150`, yet a nonnegative dual satisfying truncated KKT
     stationarity `IsTruncatedKKTStationary` achieves `literalDualObj P 0 lam = 170 > 150`,
     violating weak duality `g^{\mathrm{DA}}(\bm{\lambda}) \le f^{\mathrm{DA}}(\Phi^{\mathrm{DA}})`.
   - *Counterexample 3b (`erratum_terminal_dual_suboptimal_counterexample`)*: On a single-bus,
     two-generator system with zero initial states (`initGen = 0`, `initCommit = 0`), the minimum
     primal day-ahead cost is `100`, yet leaving the terminal `t + 1` multipliers
     `(\underline{\lambda}_{i,T}^{\mathrm{R}}, \overline{\lambda}_{i,T}^{\mathrm{R}},
     \lambda_{i,T}^{\mathrm{S}_1})` as free nonnegative variables at the final period `t = T - 1`
     allows a strictly suboptimal primal schedule (`daCost = 150 > 100`) to satisfy un-truncated
     KKT stationarity `IsLiteralKKTStationary` and `daCost P x = literalDualObj P 0 lam`.
   - *Sharp repair (`dualObj`, `IsKKTStationary`, `repaired_weak_duality`,
     `repaired_strong_duality_implies_optimal`, `repaired_kkt_complementary_implies_optimal`)*:
     Restoring the `t = 0` initial-state boundary terms in `dualObj` and truncating terminal
     `t + 1` multipliers to `0` via `nextValue` in `IsKKTStationary` restores general LP weak
     duality `dualObj P W lam \le daCost P x` and guarantees primal optimality `IsDAOptimal P W x`
     whenever strong duality (`daCost P x = dualObj P W lam`) or complementary slackness holds.

## Main declarations

- **Literal dual & KKT predicates**: `nextValueWithBoundary` (`_def`, `_apply`),
  `IsLiteralAngleStationary` (`isLiteralAngleStationary_def`, `isLiteralAngleStationary_iff`),
  `literalDualObj` (`_def`, `_apply`), `IsLiteralKKTStationary` (`isLiteralKKTStationary_def`,
  `isLiteralKKTStationary_iff`), `IsTruncatedKKTStationary` (`isTruncatedKKTStationary_def`,
  `isTruncatedKKTStationary_iff`).
- **Counterexamples**: `erratum1Params` (`_def`), `erratum1_physical`,
  `erratum_proposition1_unconstrained_bid_counterexample`,
  `erratum_directed_balance_infeasible_counterexample`,
  `erratum_statz_strong_duality_counterexample`,
  `erratum_dualobj_weak_duality_counterexample`,
  `erratum_terminal_dual_suboptimal_counterexample`.
- **Sharp repair theorems**: `proposition1_repaired_bid_ge_std`,
  `proposition1_repaired_cost_chain`, `repaired_weak_duality`,
  `repaired_strong_duality_implies_optimal`, `repaired_kkt_complementary_implies_optimal`.

## Source correspondence

Corresponds to `main_revision_nocolor.tex` (`arXiv:2312.03868v1`),
Sections II--IV (`\label{prob:DA}`,
Proposition 1, and `\label{prob:bilevel_new}`).

## Formalization Notes

All three items formalized in this module correspond to genuine mathematical discrepancies in the
compiled source `arXiv:2312.03868v1`, each witnessed on a non-degenerate power-system instance
satisfying `IsPhysicalMarket` and `HasNoArbitrageCosts`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03868

/-! ### 1. Literal and Repaired Dual, Stationarity, and Complementarity Definitions -/

section Definitions

/-- Forward time-shift value on `Fin horizon` returning an explicit terminal boundary value
`fNext a` when `t.val + 1 = horizon`. -/
def nextValueWithBoundary {α : Type*} {horizon : ℕ}
    (f : α → Fin horizon → ℝ) (fNext : α → ℝ) (a : α) (t : Fin horizon) : ℝ :=
  if h : t.val + 1 < horizon then f a ⟨t.val + 1, h⟩ else fNext a

lemma nextValueWithBoundary_def {α : Type*} {horizon : ℕ}
    (f : α → Fin horizon → ℝ) (fNext : α → ℝ) (a : α) (t : Fin horizon) :
    nextValueWithBoundary f fNext a t =
      if h : t.val + 1 < horizon then f a ⟨t.val + 1, h⟩ else fNext a := rfl

@[simp, grind =] lemma nextValueWithBoundary_apply {α : Type*} {horizon : ℕ}
    (f : α → Fin horizon → ℝ) (fNext : α → ℝ) (a : α) (t : Fin horizon) :
    nextValueWithBoundary f fNext a t =
      if h : t.val + 1 < horizon then f a ⟨t.val + 1, h⟩ else fNext a := rfl

lemma nextValueWithBoundary_zero {α : Type*} {horizon : ℕ}
    (f : α → Fin horizon → ℝ) (a : α) (t : Fin horizon) :
    nextValueWithBoundary f 0 a t = nextValue f a t := by
  rw [nextValueWithBoundary_apply, nextValue_apply]
  rfl

/-- Literal voltage-angle KKT stationarity condition obtained by differentiating the
sending-end-only nodal balance equation. -/
def IsLiteralAngleStationary {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop :=
  ∀ (n : Bus) (t : Fin horizon),
    (∑ e : Line, if P.fromBus e = n then
        (-lam.balance n t - lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) -
      (∑ e : Line, if P.toBus e = n then
        (-lam.balance (P.fromBus e) t - lam.lineLower e t + lam.lineUpper e t) / P.reactance e
      else 0) = 0

lemma isLiteralAngleStationary_def {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsLiteralAngleStationary P lam =
      (∀ (n : Bus) (t : Fin horizon),
        (∑ e : Line, if P.fromBus e = n then
            (-lam.balance n t - lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) -
          (∑ e : Line, if P.toBus e = n then
            (-lam.balance (P.fromBus e) t - lam.lineLower e t + lam.lineUpper e t) / P.reactance e
          else 0) = 0) := rfl

@[simp, grind =] lemma isLiteralAngleStationary_iff
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsLiteralAngleStationary P lam ↔
      (∀ (n : Bus) (t : Fin horizon),
        (∑ e : Line, if P.fromBus e = n then
            (-lam.balance n t - lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) -
          (∑ e : Line, if P.toBus e = n then
            (-lam.balance (P.fromBus e) t - lam.lineLower e t + lam.lineUpper e t) / P.reactance e
          else 0) = 0) := Iff.rfl

/-- Literal day-ahead dual objective function omitting the `t = 0` initial-state boundary terms
for `initGen` and `initCommit`. -/
noncomputable def literalDualObj {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : ℝ :=
  (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
    (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
    (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
    (∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t)

lemma literalDualObj_def {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    literalDualObj P W lam =
      (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
        (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
        (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
        (∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t) := rfl

@[simp, grind =] lemma literalDualObj_apply
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    literalDualObj P W lam =
      (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
        (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
        (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
        (∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t) := rfl

/-- Literal day-ahead KKT stationarity conditions with explicit terminal `t + 1` multipliers
`lamNextRDown`, `lamNextRUp`, and `lamNextS1` at `t = horizon - 1` and sending-end-only angle
stationarity `IsLiteralAngleStationary`. -/
structure IsLiteralKKTStationary {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (lamNextRDown lamNextRUp lamNextS1 : ConvUnit → ℝ) : Prop where
  /-- Stationarity with respect to conventional generation `p_{i,t}^{\mathrm{C}}`. -/
  stat_genPower : ∀ (i : ConvUnit) (t : Fin horizon),
    P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t -
      nextValueWithBoundary lam.rampUp lamNextRUp i t +
      nextValueWithBoundary lam.rampDown lamNextRDown i t +
      lam.rampUp i t - lam.rampDown i t = 0
  /-- Stationarity with respect to start-up cost `c_{i,t}^{\mathrm{DA}}`. -/
  stat_daStartup : ∀ (i : ConvUnit) (t : Fin horizon),
    1 - lam.startup1 i t - lam.startup2 i t = 0
  /-- Stationarity with respect to relaxed unit commitment `u_{i,t}^{\mathrm{DA}}`. -/
  stat_daCommit : ∀ (i : ConvUnit) (t : Fin horizon),
    P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
      P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
      P.rampUp i * lam.rampUp i t -
      P.rampDown i * nextValueWithBoundary lam.rampDown lamNextRDown i t +
      P.startupCost i * lam.startup1 i t -
      P.startupCost i * nextValueWithBoundary lam.startup1 lamNextS1 i t = 0
  /-- Stationarity with respect to VRES dispatch `p_{k,t}^{\mathrm{W}}`. -/
  stat_vresPower : ∀ (k : VresUnit) (t : Fin horizon),
    -lam.balance (P.vresBus k) t - lam.vresLower k t + lam.vresUpper k t = 0
  /-- Literal voltage-angle stationarity. -/
  stat_daAngle : IsLiteralAngleStationary P lam

@[simp, grind =] lemma isLiteralKKTStationary_iff
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    {lamNextRDown lamNextRUp lamNextS1 : ConvUnit → ℝ} :
    IsLiteralKKTStationary P lam lamNextRDown lamNextRUp lamNextS1 ↔
      ((∀ i t, P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t -
          nextValueWithBoundary lam.rampUp lamNextRUp i t +
          nextValueWithBoundary lam.rampDown lamNextRDown i t +
          lam.rampUp i t - lam.rampDown i t = 0) ∧
        (∀ i t, 1 - lam.startup1 i t - lam.startup2 i t = 0) ∧
        (∀ i t, P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
          P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
          P.rampUp i * lam.rampUp i t -
          P.rampDown i * nextValueWithBoundary lam.rampDown lamNextRDown i t +
          P.startupCost i * lam.startup1 i t -
          P.startupCost i * nextValueWithBoundary lam.startup1 lamNextS1 i t = 0) ∧
        (∀ k t, -lam.balance (P.vresBus k) t - lam.vresLower k t + lam.vresUpper k t = 0) ∧
        IsLiteralAngleStationary P lam) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

lemma isLiteralKKTStationary_def
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (lamNextRDown lamNextRUp lamNextS1 : ConvUnit → ℝ) :
    IsLiteralKKTStationary P lam lamNextRDown lamNextRUp lamNextS1 =
      ((∀ i t, P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t -
          nextValueWithBoundary lam.rampUp lamNextRUp i t +
          nextValueWithBoundary lam.rampDown lamNextRDown i t +
          lam.rampUp i t - lam.rampDown i t = 0) ∧
        (∀ i t, 1 - lam.startup1 i t - lam.startup2 i t = 0) ∧
        (∀ i t, P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
          P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
          P.rampUp i * lam.rampUp i t -
          P.rampDown i * nextValueWithBoundary lam.rampDown lamNextRDown i t +
          P.startupCost i * lam.startup1 i t -
          P.startupCost i * nextValueWithBoundary lam.startup1 lamNextS1 i t = 0) ∧
        (∀ k t, -lam.balance (P.vresBus k) t - lam.vresLower k t + lam.vresUpper k t = 0) ∧
        IsLiteralAngleStationary P lam) :=
  propext isLiteralKKTStationary_iff

/-- Literal day-ahead KKT stationarity truncated at `t = horizon - 1` (setting terminal `t + 1`
multipliers to `0`), while retaining `IsLiteralAngleStationary`. -/
def IsTruncatedKKTStationary {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop :=
  IsLiteralKKTStationary P lam 0 0 0

lemma isTruncatedKKTStationary_def {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsTruncatedKKTStationary P lam = IsLiteralKKTStationary P lam 0 0 0 := rfl

@[simp, grind =] lemma isTruncatedKKTStationary_iff
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsTruncatedKKTStationary P lam ↔ IsLiteralKKTStationary P lam 0 0 0 := Iff.rfl

end Definitions

/-! ### 2. Erratum 1: Unconstrained VRES Bid Counterexample and Sharp Repair -/

section Erratum1

/-- Single-bus, single-generator, single-VRES market parameters witnessing failure of
`S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}` when the upper-level VRES offer `W` is unconstrained. -/
noncomputable def erratum1Params : MarketParams (Fin 1) (Fin 0) (Fin 1) (Fin 1) (Fin 1) 1 where
  fromBus := Fin.elim0
  toBus := Fin.elim0
  reactance _ := 1
  lineCap _ := 100
  convBus _ := 0
  isFastStart _ := true
  vresBus _ := 0
  genCost _ := 10
  noLoadCost _ := 0
  startupCost _ := 0
  shedCost := 1000
  upDispatchCost _ := 10
  downDispatchCost _ := 8
  daLoad _ _ := 20
  rtLoad _ _ _ := 10
  maxGen _ := 100
  minGen _ := 0
  rampUp _ := 100
  rampDown _ := 100
  rtVres _ _ _ := 10
  vresCap _ := 10
  initGen _ := 0
  initCommit _ := 0
  prob := Optimization.uniformWeights (Fin 1)

lemma erratum1Params_def :
    erratum1Params =
      { fromBus := Fin.elim0, toBus := Fin.elim0, reactance := fun _ ↦ 1,
        lineCap := fun _ ↦ 100, convBus := fun _ ↦ 0, isFastStart := fun _ ↦ true,
        vresBus := fun _ ↦ 0, genCost := fun _ ↦ 10, noLoadCost := fun _ ↦ 0,
        startupCost := fun _ ↦ 0, shedCost := 1000, upDispatchCost := fun _ ↦ 10,
        downDispatchCost := fun _ ↦ 8, daLoad := fun _ _ ↦ 20, rtLoad := fun _ _ _ ↦ 10,
        maxGen := fun _ ↦ 100, minGen := fun _ ↦ 0, rampUp := fun _ ↦ 100,
        rampDown := fun _ ↦ 100, rtVres := fun _ _ _ ↦ 10, vresCap := fun _ ↦ 10,
        initGen := fun _ ↦ 0, initCommit := fun _ ↦ 0,
        prob := Optimization.uniformWeights (Fin 1) } := rfl

@[simp, grind =] lemma erratum1Params_apply :
    erratum1Params.vresCap 0 = 10 := rfl

/-- `erratum1Params` satisfies all physical regularity and no-arbitrage cost hypotheses. -/
theorem erratum1_physical :
    IsPhysicalMarket erratum1Params ∧ HasNoArbitrageCosts erratum1Params := by
  refine ⟨?_, ?_⟩
  · rw [isPhysicalMarket_iff]
    refine ⟨fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, Optimization.isProbWeights_uniformWeights (Fin 1)⟩
    all_goals intros; simp [erratum1Params]
  · rw [hasNoArbitrageCosts_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try intros); norm_num [erratum1Params]

private noncomputable def erratum1BiDSchedule : DASchedule (Fin 1) (Fin 1) (Fin 1) 1 where
  daAngle _ _ := 0
  daStartup _ _ := 0
  genPower _ _ := 0
  vresPower _ _ := 20
  daCommit _ _ := 0

private noncomputable def erratum1StDDA : DASchedule (Fin 1) (Fin 1) (Fin 1) 1 where
  daAngle _ _ := 0
  daStartup _ _ := 0
  genPower _ _ := 10
  vresPower _ _ := 10
  daCommit _ _ := 1

private noncomputable def erratum1StDRT : RTSchedule (Fin 1) (Fin 1) (Fin 1) 1 where
  rtAngle _ _ := 0
  rtStartup _ _ := 0
  loadShed _ _ := 0
  vresCurtail _ _ := 0
  upDispatch _ _ := 0
  downDispatch _ _ := 10
  rtCommit _ _ := 1

/-- Counterexample showing that leaving the upper-level VRES offer `W` unconstrained in Problem
BiD permits an over-capacity bid `W = 20 > 10 = \overline{W}` with expected system cost `0`,
whereas every stochastic-dispatch schedule (`W = \overline{W}`) has system cost at least `20`
(attained at `20`). -/
theorem erratum_proposition1_unconstrained_bid_counterexample :
    (∃ (W : Fin 1 → Fin 1 → ℝ) (xDA : DASchedule (Fin 1) (Fin 1) (Fin 1) 1)
        (y : Fin 1 → RTSchedule (Fin 1) (Fin 1) (Fin 1) 1),
      IsDAOptimal erratum1Params W xDA ∧
        (∀ ω, IsRTFeasible erratum1Params xDA ω (y ω)) ∧
        systemCost erratum1Params xDA y = 0) ∧
    (∀ (xStD : DASchedule (Fin 1) (Fin 1) (Fin 1) 1)
        (yStD : Fin 1 → RTSchedule (Fin 1) (Fin 1) (Fin 1) 1),
      IsDAFeasible erratum1Params (fun k _ ↦ erratum1Params.vresCap k) xStD →
        (∀ ω, IsRTFeasible erratum1Params xStD ω (yStD ω)) →
        20 ≤ systemCost erratum1Params xStD yStD) ∧
    (∃ (xStD : DASchedule (Fin 1) (Fin 1) (Fin 1) 1)
        (yStD : Fin 1 → RTSchedule (Fin 1) (Fin 1) (Fin 1) 1),
      IsDAFeasible erratum1Params (fun k _ ↦ erratum1Params.vresCap k) xStD ∧
        (∀ ω, IsRTFeasible erratum1Params xStD ω (yStD ω)) ∧
        systemCost erratum1Params xStD yStD = 20) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ 20, erratum1BiDSchedule, fun _ ↦ RTSchedule.zero, ?_, ?_, ?_⟩
    · refine ⟨?_, isMinOn_iff.mpr fun x' hx' ↦ ?_⟩
      · refine ⟨fun n t ↦ ?_, fun e ↦ Fin.elim0 e, fun _ _ ↦ by simp [erratum1BiDSchedule],
          fun _ _ ↦ by simp [erratum1Params, erratum1BiDSchedule],
          fun _ _ ↦ by simp [erratum1BiDSchedule],
          fun i t ↦ by
            rw [prevValue_apply]; split_ifs <;> simp [erratum1Params, erratum1BiDSchedule],
          fun _ _ ↦ by simp [erratum1BiDSchedule],
          fun i t ↦ by rw [prevValue_apply, prevValue_apply]; split_ifs <;>
            simp [erratum1Params, erratum1BiDSchedule],
          fun i t ↦ by
            rw [prevValue_apply]; split_ifs <;> simp [erratum1Params, erratum1BiDSchedule]⟩
        fin_cases n
        simp [erratum1Params, erratum1BiDSchedule, netOutflow_apply]
      · rw [daCost_apply, daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one,
          Fin.sum_univ_one, Fin.sum_univ_one]
        have hGen : 0 ≤ x'.genPower 0 0 := by
          have hg := (hx'.gen_bounds 0 0).1
          simp only [erratum1Params, mul_zero] at hg
          exact hg
        have hSu : 0 ≤ x'.daStartup 0 0 := hx'.startup_nonneg 0 0
        simp only [erratum1Params, erratum1BiDSchedule]
        linarith
    · intro ω
      refine ⟨fun n t ↦ ?_, fun _ _ ↦ by simp [erratum1Params], fun e ↦ Fin.elim0 e,
        fun _ _ ↦ by simp [erratum1Params, erratum1BiDSchedule],
        fun _ _ ↦ by simp [erratum1Params, erratum1BiDSchedule, rtTotalGen_apply],
        fun i t ↦ by rw [prevValue_apply]; split_ifs <;> simp [erratum1Params, erratum1BiDSchedule],
        fun i t ↦ by rw [prevValue_apply, prevValue_apply]; split_ifs <;>
          simp [erratum1Params, erratum1BiDSchedule, rtTotalGen_apply],
        fun i t ↦ by rw [prevValue_apply]; split_ifs <;>
          simp [erratum1Params, erratum1BiDSchedule, rtTotalGen_apply],
        fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
        fun _ _ ↦ by simp [erratum1Params]⟩
      fin_cases n
      simp [erratum1Params, erratum1BiDSchedule, rtTotalGen_apply, netOutflow_apply]
    · rw [systemCost_apply, daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      rw [rtCost_apply]
      simp [erratum1Params, erratum1BiDSchedule, Optimization.uniformWeights_apply]
  · intro xStD yStD hDA hRT
    have hDABal := hDA.balance 0 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
      netOutflow_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, erratum1Params] at hDABal
    have hVresLe : xStD.vresPower 0 0 ≤ 10 := (hDA.vres_bounds 0 0).2
    have hGenGe : 10 ≤ xStD.genPower 0 0 := by linarith
    have hRTBal := (hRT 0).balance 0 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
      rtTotalGen_apply, netOutflow_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      erratum1Params] at hRTBal
    have hUpNonneg : 0 ≤ (yStD 0).upDispatch 0 0 := (hRT 0).upDispatch_nonneg 0 0
    have hCurtNonneg : 0 ≤ (yStD 0).vresCurtail 0 0 := ((hRT 0).curtail_bounds 0 0).1
    have hShedNonneg : 0 ≤ (yStD 0).loadShed 0 0 := ((hRT 0).shed_bounds 0 0).1
    have hDASuNonneg : 0 ≤ xStD.daStartup 0 0 := hDA.startup_nonneg 0 0
    have hRTSuNonneg : 0 ≤ (yStD 0).rtStartup 0 0 := (hRT 0).rtStartup_nonneg 0 0
    rw [systemCost_apply, daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    rw [rtCost_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Optimization.uniformWeights_apply, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, erratum1Params]
    linarith
  · refine ⟨erratum1StDDA, fun _ ↦ erratum1StDRT, ?_, ?_, ?_⟩
    · refine ⟨fun n t ↦ ?_, fun e ↦ Fin.elim0 e,
        fun _ _ ↦ by simp [erratum1Params, erratum1StDDA],
        fun _ _ ↦ by simp [erratum1Params, erratum1StDDA]; norm_num,
        fun _ _ ↦ by simp [erratum1StDDA],
        fun i t ↦ by rw [prevValue_apply]; split_ifs <;> simp [erratum1Params, erratum1StDDA],
        fun _ _ ↦ by simp [erratum1StDDA],
        fun i t ↦ by rw [prevValue_apply, prevValue_apply]; split_ifs <;>
          simp [erratum1Params, erratum1StDDA],
        fun i t ↦ by rw [prevValue_apply]; split_ifs <;>
          simp [erratum1Params, erratum1StDDA]; norm_num⟩
      fin_cases n
      simp [erratum1Params, erratum1StDDA, netOutflow_apply]
      norm_num
    · intro ω
      refine ⟨fun n t ↦ ?_, fun _ _ ↦ by simp [erratum1Params, erratum1StDRT],
        fun e ↦ Fin.elim0 e,
        fun _ _ ↦ by simp [erratum1Params, erratum1StDDA, erratum1StDRT],
        fun _ _ ↦ by simp [erratum1Params, erratum1StDDA, erratum1StDRT, rtTotalGen_apply],
        fun i t ↦ by rw [prevValue_apply]; split_ifs <;>
          simp [erratum1Params, erratum1StDDA, erratum1StDRT],
        fun i t ↦ by rw [prevValue_apply, prevValue_apply]; split_ifs <;>
          simp [erratum1Params, erratum1StDDA, erratum1StDRT, rtTotalGen_apply],
        fun i t ↦ by rw [prevValue_apply]; split_ifs <;>
          simp [erratum1Params, erratum1StDDA, erratum1StDRT, rtTotalGen_apply],
        fun _ _ ↦ by simp [erratum1StDRT],
        fun _ _ ↦ by simp [erratum1StDRT],
        fun _ _ ↦ by simp [erratum1StDRT],
        fun _ _ ↦ by simp [erratum1Params, erratum1StDRT]⟩
      fin_cases n
      simp [erratum1Params, erratum1StDDA, erratum1StDRT, rtTotalGen_apply, netOutflow_apply]
    · rw [systemCost_apply, daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      rw [rtCost_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [erratum1Params, erratum1StDDA, erratum1StDRT, Optimization.uniformWeights_apply]
      norm_num

/-- Sharp repair of Proposition 1 (`S^{\mathrm{BiD}} \ge S^{\mathrm{StD}}`): once upper-level
VRES offers are constrained by `W k t ≤ P.vresCap k`, every bilevel-feasible schedule is
stochastic-dispatch feasible and has expected system cost at least the stochastic-dispatch
minimum. -/
theorem proposition1_repaired_bid_ge_std
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    [Fintype Scenario] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hCap : ∀ k t, W k t ≤ P.vresCap k)
    (hDA : IsDAOptimal P W xDA)
    (hRT : ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) :
    (IsDAFeasible P (fun k _ ↦ P.vresCap k) xDA ∧
        ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
      (∀ (xStD : DASchedule Bus ConvUnit VresUnit horizon)
          (yStD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon),
        IsMinOn (fun z : DASchedule Bus ConvUnit VresUnit horizon ×
            (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ↦ systemCost P z.1 z.2)
          {z | IsDAFeasible P (fun k _ ↦ P.vresCap k) z.1 ∧
            ∀ ω : Scenario, IsRTFeasible P z.1 ω (z.2 ω)}
          (xStD, yStD) →
        systemCost P xStD yStD ≤ systemCost P xDA y) := by
  have hStDFeas : IsDAFeasible P (fun k _ ↦ P.vresCap k) xDA ∧
      ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω) :=
    ⟨hDA.feasible.mono_bid hCap, hRT⟩
  exact ⟨hStDFeas, fun xStD yStD hMin ↦ isMinOn_iff.mp hMin (xDA, y) hStDFeas⟩

/-- Sharp repair of the full Proposition 1 cost chain
`S^{\mathrm{StD}} \le S^{\mathrm{BiD}} \le S^{\mathrm{MyD}}` when upper-level VRES offers are
bounded by `[0, \overline{W}_k]`. -/
theorem proposition1_repaired_cost_chain
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    [Fintype Scenario] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    (hPhys : IsPhysicalMarket P)
    {xMyD : DASchedule Bus ConvUnit VresUnit horizon}
    {yMyD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hMyD : IsDAOptimal P (myopicBid P) xMyD ∧
      ∀ ω : Scenario, IsRTFeasible P xMyD ω (yMyD ω))
    {WBiD : VresUnit → Fin horizon → ℝ}
    {xBiD : DASchedule Bus ConvUnit VresUnit horizon}
    {yBiD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hBiDCap : ∀ k t, 0 ≤ WBiD k t ∧ WBiD k t ≤ P.vresCap k)
    (hBiDFeas : IsDAOptimal P WBiD xBiD ∧
      ∀ ω : Scenario, IsRTFeasible P xBiD ω (yBiD ω))
    (hBiDMin : ∀ (W' : VresUnit → Fin horizon → ℝ)
        (x' : DASchedule Bus ConvUnit VresUnit horizon)
        (y' : Scenario → RTSchedule Bus ConvUnit VresUnit horizon),
      (∀ k t, 0 ≤ W' k t ∧ W' k t ≤ P.vresCap k) →
      IsDAOptimal P W' x' →
      (∀ ω : Scenario, IsRTFeasible P x' ω (y' ω)) →
      systemCost P xBiD yBiD ≤ systemCost P x' y')
    {xStD : DASchedule Bus ConvUnit VresUnit horizon}
    {yStD : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hStDMin : IsMinOn (fun z : DASchedule Bus ConvUnit VresUnit horizon ×
          (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ↦ systemCost P z.1 z.2)
        {z | IsDAFeasible P (fun k _ ↦ P.vresCap k) z.1 ∧
          ∀ ω : Scenario, IsRTFeasible P z.1 ω (z.2 ω)}
        (xStD, yStD)) :
    systemCost P xStD yStD ≤ systemCost P xBiD yBiD ∧
      systemCost P xBiD yBiD ≤ systemCost P xMyD yMyD := by
  have h1 := (proposition1_repaired_bid_ge_std (fun k t ↦ (hBiDCap k t).2)
    hBiDFeas.1 hBiDFeas.2).2 xStD yStD hStDMin
  have h2 := hBiDMin (myopicBid P) xMyD yMyD (myopicBid_bounds P hPhys) hMyD.1 hMyD.2
  exact ⟨h1, h2⟩

end Erratum1

/-! ### 3. Erratum 2: Directed-Line Nodal Balance and Angle-Stationarity Counterexamples -/

section Erratum2

private noncomputable def erratum2aParams :
    MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1) 1 where
  fromBus _ := 0
  toBus _ := 1
  reactance _ := 1
  lineCap _ := 100
  convBus _ := 0
  isFastStart _ := true
  vresBus := Fin.elim0
  genCost _ := 10
  noLoadCost _ := 0
  startupCost _ := 0
  shedCost := 1000
  upDispatchCost _ := 10
  downDispatchCost _ := 8
  daLoad n _ := if n = 0 then 0 else 10
  rtLoad n _ _ := if n = 0 then 0 else 10
  maxGen _ := 20
  minGen _ := 0
  rampUp _ := 20
  rampDown _ := 20
  rtVres := Fin.elim0
  vresCap := Fin.elim0
  initGen _ := 0
  initCommit _ := 0
  prob := Optimization.uniformWeights (Fin 1)

private noncomputable def erratum2aSchedule : DASchedule (Fin 2) (Fin 1) (Fin 0) 1 where
  daAngle n _ := if n = 0 then 10 else 0
  daStartup _ _ := 0
  genPower _ _ := 10
  vresPower := Fin.elim0
  daCommit _ _ := 1

/-- Counterexample 2a: on a two-bus, one-directed-line (`0 → 1`) system with demand `10` at bus
`1` and generation at bus `0`, the literal sending-end-only balance `IsDALiteralBalanceFeasible`
is infeasible because bus `1` has no outgoing lines, whereas the net-outflow balance
`IsDAFeasible` is feasible. -/
theorem erratum_directed_balance_infeasible_counterexample :
    ∃ (P : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1) 1),
      IsPhysicalMarket P ∧ HasNoArbitrageCosts P ∧
        (¬ ∃ x, IsDALiteralBalanceFeasible P 0 x) ∧ (∃ x, IsDAFeasible P 0 x) := by
  let P := erratum2aParams
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hPhys : IsPhysicalMarket P := by
    rw [isPhysicalMarket_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, ?_, ?_, ?_, ?_, Optimization.isProbWeights_uniformWeights (Fin 1)⟩
    all_goals intro _; (try intro _); (try intro _); simp only [P, erratum2aParams]
    all_goals (try split_ifs) <;> norm_num
  have hCost : HasNoArbitrageCosts P := by
    rw [hasNoArbitrageCosts_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try intros); norm_num [P, erratum2aParams]
  have hInfeas : ¬ ∃ x, IsDALiteralBalanceFeasible P 0 x := by
    rintro ⟨x, hx⟩
    have hBal := hx.balance 1 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      outOnlyFlow_apply, P, erratum2aParams, h01, h10, ↓reduceIte] at hBal
    norm_num at hBal
  have hFeas : ∃ x, IsDAFeasible P 0 x := by
    refine ⟨erratum2aSchedule, ?_, ?_, fun k ↦ Fin.elim0 k, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp [P, erratum2aParams, erratum2aSchedule, netOutflow_apply, lineFlow_apply, h10]
      · simp [P, erratum2aParams, erratum2aSchedule, netOutflow_apply, lineFlow_apply, h10]
    · intro _ _
      simp [P, erratum2aParams, erratum2aSchedule, lineFlow_apply, h10]
      norm_num
    · intro _ _
      simp [P, erratum2aParams, erratum2aSchedule]
      norm_num
    · intro _ _
      simp [erratum2aSchedule]
    · intro i t
      rw [prevValue_apply]
      split_ifs <;> simp [P, erratum2aParams, erratum2aSchedule]
    · intro _ _
      simp [erratum2aSchedule]
    · intro i t
      rw [prevValue_apply, prevValue_apply]
      split_ifs <;> simp [P, erratum2aParams, erratum2aSchedule]
    · intro i t
      rw [prevValue_apply]
      split_ifs <;> simp [P, erratum2aParams, erratum2aSchedule]
      norm_num
  exact ⟨P, hPhys, hCost, hInfeas, hFeas⟩

private noncomputable def erratum2bParams :
    MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1) 1 where
  fromBus _ := 0
  toBus _ := 1
  reactance _ := 1
  lineCap _ := 100
  convBus _ := 0
  isFastStart _ := true
  vresBus := Fin.elim0
  genCost _ := 10
  noLoadCost _ := 0
  startupCost _ := 0
  shedCost := 1000
  upDispatchCost _ := 10
  downDispatchCost _ := 8
  daLoad n _ := if n = 0 then 10 else 0
  rtLoad n _ _ := if n = 0 then 10 else 0
  maxGen _ := 20
  minGen _ := 0
  rampUp _ := 20
  rampDown _ := 20
  rtVres := Fin.elim0
  vresCap := Fin.elim0
  initGen _ := 0
  initCommit _ := 0
  prob := Optimization.uniformWeights (Fin 1)

private noncomputable def erratum2bSchedule : DASchedule (Fin 2) (Fin 1) (Fin 0) 1 where
  daAngle _ _ := 0
  daStartup _ _ := 0
  genPower _ _ := 10
  vresPower := Fin.elim0
  daCommit _ _ := 1

/-- Counterexample 2b: on a two-bus, one-directed-line (`0 → 1`) system with demand `10` at bus
`0` and `0` at bus `1`, the minimum day-ahead cost is `100`, yet every nonnegative dual `lam`
satisfying the literal angle stationarity condition `IsLiteralAngleStationary` has
`literalDualObj P 0 lam ≤ 0`, so `daCost P x = literalDualObj P 0 lam` has no solution. -/
theorem erratum_statz_strong_duality_counterexample :
    ∃ (P : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 0) (Fin 1) 1),
      IsPhysicalMarket P ∧ HasNoArbitrageCosts P ∧
        (∃ x, IsDAFeasible P 0 x ∧ daCost P x = 100) ∧
        (∀ x, IsDAFeasible P 0 x → 100 ≤ daCost P x) ∧
        (∀ lam : DADual (Fin 2) (Fin 1) (Fin 1) (Fin 0) 1,
          IsDADualNonneg lam → IsLiteralAngleStationary P lam →
          literalDualObj P 0 lam ≤ 0) := by
  let P := erratum2bParams
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hPhys : IsPhysicalMarket P := by
    rw [isPhysicalMarket_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, ?_, ?_, ?_, ?_, Optimization.isProbWeights_uniformWeights (Fin 1)⟩
    all_goals intro _; (try intro _); (try intro _); simp only [P, erratum2bParams]
    all_goals (try split_ifs) <;> norm_num
  have hCost : HasNoArbitrageCosts P := by
    rw [hasNoArbitrageCosts_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try intros); norm_num [P, erratum2bParams]
  have hAttain : ∃ x, IsDAFeasible P 0 x ∧ daCost P x = 100 := by
    refine ⟨erratum2bSchedule, ⟨?_, ?_, fun k ↦ Fin.elim0 k, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp [P, erratum2bParams, erratum2bSchedule, netOutflow_apply, lineFlow_apply]
      · simp [P, erratum2bParams, erratum2bSchedule, netOutflow_apply, lineFlow_apply, h10]
    · intro _ _
      simp [P, erratum2bParams, erratum2bSchedule, lineFlow_apply]
    · intro _ _
      simp [P, erratum2bParams, erratum2bSchedule]
      norm_num
    · intro _ _
      simp [erratum2bSchedule]
    · intro i t
      rw [prevValue_apply]
      split_ifs <;> simp [P, erratum2bParams, erratum2bSchedule]
    · intro _ _
      simp [erratum2bSchedule]
    · intro i t
      rw [prevValue_apply, prevValue_apply]
      split_ifs <;> simp [P, erratum2bParams, erratum2bSchedule]
    · intro i t
      rw [prevValue_apply]
      split_ifs <;> simp [P, erratum2bParams, erratum2bSchedule]
      norm_num
    · rw [daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [P, erratum2bParams, erratum2bSchedule]
      norm_num
  have hMin : ∀ x, IsDAFeasible P 0 x → 100 ≤ daCost P x := by
    intro x hx
    have hCons := hx.sum_gen_add_vres_eq_load 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_two, P, erratum2bParams,
      ↓reduceIte, h10] at hCons
    have hSu : 0 ≤ x.daStartup 0 0 := hx.startup_nonneg 0 0
    rw [daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [P, erratum2bParams]
    linarith
  have hDualLe : ∀ lam : DADual (Fin 2) (Fin 1) (Fin 1) (Fin 0) 1,
      IsDADualNonneg lam → IsLiteralAngleStationary P lam → literalDualObj P 0 lam ≤ 0 := by
    intro lam hNonneg hAngle
    have hA0 := hAngle 0 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
      P, erratum2bParams, h10, div_one] at hA0
    have hLineLo : 0 ≤ lam.lineLower 0 0 := hNonneg.lineLower_nonneg 0 0
    have hLineUp : 0 ≤ lam.lineUpper 0 0 := hNonneg.lineUpper_nonneg 0 0
    have hComUp : 0 ≤ lam.commitUpper 0 0 := hNonneg.commitUpper_nonneg 0 0
    rw [literalDualObj_apply]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty,
      ↓reduceIte, h10, P, erratum2bParams]
    linarith
  exact ⟨P, hPhys, hCost, hAttain, hMin, hDualLe⟩

end Erratum2

/-! ### 4. Erratum 3: Initial-State Dual Objective and Terminal Multiplier Counterexamples -/

section Erratum3

private noncomputable def erratum3aParams :
    MarketParams (Fin 1) (Fin 0) (Fin 1) (Fin 0) (Fin 1) 1 where
  fromBus := Fin.elim0
  toBus := Fin.elim0
  reactance _ := 1
  lineCap _ := 100
  convBus _ := 0
  isFastStart _ := true
  vresBus := Fin.elim0
  genCost _ := 10
  noLoadCost _ := 0
  startupCost _ := 0
  shedCost := 1000
  upDispatchCost _ := 10
  downDispatchCost _ := 8
  daLoad _ _ := 15
  rtLoad _ _ _ := 15
  maxGen _ := 20
  minGen _ := 0
  rampUp _ := 5
  rampDown _ := 5
  rtVres := Fin.elim0
  vresCap := Fin.elim0
  initGen _ := 10
  initCommit _ := 1
  prob := Optimization.uniformWeights (Fin 1)

private noncomputable def erratum3aSchedule : DASchedule (Fin 1) (Fin 1) (Fin 0) 1 where
  daAngle _ _ := 0
  daStartup _ _ := 0
  genPower _ _ := 15
  vresPower := Fin.elim0
  daCommit _ _ := 1

private noncomputable def erratum3aDual : DADual (Fin 1) (Fin 0) (Fin 1) (Fin 0) 1 where
  balance _ _ := 12
  lineLower := 0
  lineUpper := 0
  vresLower := Fin.elim0
  vresUpper := Fin.elim0
  genLower := 0
  genUpper := 0
  commitLower := 0
  commitUpper _ _ := 10
  startup1 _ _ := 1
  startup2 := 0
  rampDown := 0
  rampUp _ _ := 2

/-- Counterexample 3a: on a single-bus system with nonzero pre-horizon state `initGen = 10`,
`initCommit = 1` and `daLoad = 15`, the minimum day-ahead cost is `150`, yet a nonnegative dual
satisfying truncated KKT stationarity `IsTruncatedKKTStationary` attains
`literalDualObj P 0 lam = 170 > 150`, violating weak duality. -/
theorem erratum_dualobj_weak_duality_counterexample :
    ∃ (P : MarketParams (Fin 1) (Fin 0) (Fin 1) (Fin 0) (Fin 1) 1),
      IsPhysicalMarket P ∧ HasNoArbitrageCosts P ∧
        (∃ x, IsDAFeasible P 0 x ∧ daCost P x = 150) ∧
        (∀ x, IsDAFeasible P 0 x → 150 ≤ daCost P x) ∧
        (∃ lam : DADual (Fin 1) (Fin 0) (Fin 1) (Fin 0) 1,
          IsDADualNonneg lam ∧ IsTruncatedKKTStationary P lam ∧
          literalDualObj P 0 lam = 170) := by
  let P := erratum3aParams
  have hPhys : IsPhysicalMarket P := by
    rw [isPhysicalMarket_iff]
    refine ⟨fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, ?_, ?_, ?_, ?_, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, ?_, ?_, ?_, ?_,
      Optimization.isProbWeights_uniformWeights (Fin 1)⟩
    all_goals intros; norm_num [P, erratum3aParams]
  have hCost : HasNoArbitrageCosts P := by
    rw [hasNoArbitrageCosts_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try intros); norm_num [P, erratum3aParams]
  have hAttain : ∃ x, IsDAFeasible P 0 x ∧ daCost P x = 150 := by
    refine ⟨erratum3aSchedule, ⟨fun n t ↦ ?_, fun e ↦ Fin.elim0 e, fun k ↦ Fin.elim0 k,
      fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun i t ↦ ?_, fun _ _ ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_⟩, ?_⟩
    · fin_cases n
      simp [P, erratum3aParams, erratum3aSchedule, netOutflow_apply]
    · simp [P, erratum3aParams, erratum3aSchedule]
      norm_num
    · simp [erratum3aSchedule]
    · rw [prevValue_apply]; split_ifs <;> simp [P, erratum3aParams, erratum3aSchedule]
    · simp [erratum3aSchedule]
    · rw [prevValue_apply, prevValue_apply]
      split_ifs <;> simp [P, erratum3aParams, erratum3aSchedule]
      norm_num
    · rw [prevValue_apply]
      split_ifs <;> simp [P, erratum3aParams, erratum3aSchedule]
      norm_num
    · rw [daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [P, erratum3aParams, erratum3aSchedule]
      norm_num
  have hMin : ∀ x, IsDAFeasible P 0 x → 150 ≤ daCost P x := by
    intro x hx
    have hBal := hx.balance 0 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, ↓reduceIte, netOutflow_apply, sub_zero,
      P, erratum3aParams] at hBal
    have hSu : 0 ≤ x.daStartup 0 0 := hx.startup_nonneg 0 0
    rw [daCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [P, erratum3aParams]
    linarith
  have hDual : ∃ lam : DADual (Fin 1) (Fin 0) (Fin 1) (Fin 0) 1,
      IsDADualNonneg lam ∧ IsTruncatedKKTStationary P lam ∧ literalDualObj P 0 lam = 170 := by
    refine ⟨erratum3aDual, ?_, ?_, ?_⟩
    · refine ⟨fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, fun k ↦ Fin.elim0 k,
        fun k ↦ Fin.elim0 k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intros; simp [erratum3aDual]
    · rw [isTruncatedKKTStationary_iff]
      refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun k ↦ Fin.elim0 k, fun n t ↦ ?_⟩
      · fin_cases t
        simp [nextValueWithBoundary_apply, P, erratum3aParams, erratum3aDual]
        norm_num
      · simp [erratum3aDual]
      · fin_cases t
        simp [nextValueWithBoundary_apply, P, erratum3aParams, erratum3aDual]
        norm_num
      · simp
    · rw [literalDualObj_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [Finset.univ_eq_empty, P, erratum3aParams, erratum3aDual]
      norm_num
  exact ⟨P, hPhys, hCost, hAttain, hMin, hDual⟩

private noncomputable def erratum3bParams :
    MarketParams (Fin 1) (Fin 0) (Fin 2) (Fin 0) (Fin 1) 1 where
  fromBus := Fin.elim0
  toBus := Fin.elim0
  reactance _ := 1
  lineCap _ := 100
  convBus _ := 0
  isFastStart _ := true
  vresBus := Fin.elim0
  genCost i := if i = 0 then 5 else 10
  noLoadCost _ := 0
  startupCost i := if i = 0 then 100 else 0
  shedCost := 1000
  upDispatchCost i := if i = 0 then 5 else 10
  downDispatchCost i := if i = 0 then 5 else 10
  daLoad _ _ := 10
  rtLoad _ _ _ := 10
  maxGen _ := 10
  minGen _ := 0
  rampUp _ := 10
  rampDown _ := 5
  rtVres := Fin.elim0
  vresCap := Fin.elim0
  initGen _ := 0
  initCommit _ := 0
  prob := Optimization.uniformWeights (Fin 1)

private noncomputable def erratum3bOptSchedule : DASchedule (Fin 1) (Fin 2) (Fin 0) 1 where
  daAngle _ _ := 0
  daStartup _ _ := 0
  genPower i _ := if i = 0 then 0 else 10
  vresPower := Fin.elim0
  daCommit i _ := if i = 0 then 0 else 1

private noncomputable def erratum3bSubSchedule : DASchedule (Fin 1) (Fin 2) (Fin 0) 1 where
  daAngle _ _ := 0
  daStartup i _ := if i = 0 then 100 else 0
  genPower i _ := if i = 0 then 10 else 0
  vresPower := Fin.elim0
  daCommit _ _ := 1

private noncomputable def erratum3bDual : DADual (Fin 1) (Fin 0) (Fin 2) (Fin 0) 1 where
  balance _ _ := 20
  lineLower := 0
  lineUpper := 0
  vresLower := Fin.elim0
  vresUpper := Fin.elim0
  genLower := 0
  genUpper i _ := if i = 0 then 5 else 0
  commitLower := 0
  commitUpper i _ := if i = 0 then 0 else 50
  startup1 i _ := if i = 0 then 1 else 0
  startup2 i _ := if i = 0 then 0 else 1
  rampDown := 0
  rampUp := 0

/-- Counterexample 3b: on a single-bus, two-generator system with zero pre-horizon states, the
minimum day-ahead cost is `100` (attained by dispatching generator `1`), yet leaving the terminal
`t + 1` multipliers as free nonnegative variables at the final period `t = 0` allows the
strictly suboptimal schedule dispatching generator `0` (`daCost = 150 > 100`) to satisfy
un-truncated KKT stationarity and strong duality `daCost P x = literalDualObj P 0 lam`. -/
theorem erratum_terminal_dual_suboptimal_counterexample :
    ∃ (P : MarketParams (Fin 1) (Fin 0) (Fin 2) (Fin 0) (Fin 1) 1),
      IsPhysicalMarket P ∧ HasNoArbitrageCosts P ∧
        (∀ x, IsDAFeasible P 0 x → 100 ≤ daCost P x) ∧
        (∃ xOpt, IsDAFeasible P 0 xOpt ∧ daCost P xOpt = 100) ∧
        (∃ (xSub : DASchedule (Fin 1) (Fin 2) (Fin 0) 1)
            (lam : DADual (Fin 1) (Fin 0) (Fin 2) (Fin 0) 1)
            (lamNextRDown lamNextRUp lamNextS1 : Fin 2 → ℝ),
          IsDAFeasible P 0 xSub ∧ daCost P xSub = 150 ∧ IsDADualNonneg lam ∧
            (∀ i, 0 ≤ lamNextRDown i ∧ 0 ≤ lamNextRUp i ∧ 0 ≤ lamNextS1 i) ∧
            IsLiteralKKTStationary P lam lamNextRDown lamNextRUp lamNextS1 ∧
            daCost P xSub = literalDualObj P 0 lam) := by
  let P := erratum3bParams
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hPhys : IsPhysicalMarket P := by
    rw [isPhysicalMarket_iff]
    refine ⟨fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, ?_, ?_, ?_, ?_, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, ?_, ?_, ?_, ?_,
      Optimization.isProbWeights_uniformWeights (Fin 1)⟩
    all_goals intros; norm_num [P, erratum3bParams]
  have hCost : HasNoArbitrageCosts P := by
    rw [hasNoArbitrageCosts_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try intro i); simp only [P, erratum3bParams]; (try split_ifs) <;> norm_num
  have hMin : ∀ x, IsDAFeasible P 0 x → 100 ≤ daCost P x := by
    intro x hx
    have hBal := hx.balance 0 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_two, ↓reduceIte,
      netOutflow_apply, sub_zero, P, erratum3bParams] at hBal
    have hGen0Up : x.genPower 0 0 ≤ x.daCommit 0 0 * 10 := by
      have hg := (hx.gen_bounds 0 0).2
      simp only [P, erratum3bParams] at hg
      exact hg
    have hGen0Nonneg : 0 ≤ x.genPower 0 0 := by
      have hg := (hx.gen_bounds 0 0).1
      simp only [P, erratum3bParams, mul_zero] at hg
      exact hg
    have hSu0 : 100 * x.daCommit 0 0 ≤ x.daStartup 0 0 := by
      have hs := hx.startup_ge 0 0
      rw [prevValue_apply] at hs
      split_ifs at hs with h
      · omega
      · simp only [P, erratum3bParams, ↓reduceIte, sub_zero] at hs
        exact hs
    have hSu1 : 0 ≤ x.daStartup 1 0 := hx.startup_nonneg 1 0
    rw [daCost_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [↓reduceIte, h10, P, erratum3bParams]
    linarith
  have hOpt : ∃ xOpt, IsDAFeasible P 0 xOpt ∧ daCost P xOpt = 100 := by
    refine ⟨erratum3bOptSchedule, ⟨fun n t ↦ ?_, fun e ↦ Fin.elim0 e, fun k ↦ Fin.elim0 k,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · fin_cases n
      simp [P, erratum3bParams, erratum3bOptSchedule, netOutflow_apply]
    · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp [P, erratum3bParams, erratum3bOptSchedule]
      · simp [P, erratum3bParams, erratum3bOptSchedule, h10]
    · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp [erratum3bOptSchedule]
      · simp [erratum3bOptSchedule, h10]
    · intro i t
      rw [prevValue_apply]
      split_ifs with h
      · omega
      · fin_cases i <;> simp [P, erratum3bParams, erratum3bOptSchedule, h10]
    · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp [erratum3bOptSchedule]
      · simp [erratum3bOptSchedule]
    · intro i t
      rw [prevValue_apply, prevValue_apply]
      split_ifs with h
      · omega
      · fin_cases i <;> simp [P, erratum3bParams, erratum3bOptSchedule, h10]
    · intro i t
      rw [prevValue_apply]
      split_ifs with h
      · omega
      · fin_cases i <;> simp [P, erratum3bParams, erratum3bOptSchedule, h10]
    · rw [daCost_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [P, erratum3bParams, erratum3bOptSchedule, h10]
      norm_num
  have hSub : ∃ (xSub : DASchedule (Fin 1) (Fin 2) (Fin 0) 1)
      (lam : DADual (Fin 1) (Fin 0) (Fin 2) (Fin 0) 1)
      (lamNextRDown lamNextRUp lamNextS1 : Fin 2 → ℝ),
      IsDAFeasible P 0 xSub ∧ daCost P xSub = 150 ∧ IsDADualNonneg lam ∧
        (∀ i, 0 ≤ lamNextRDown i ∧ 0 ≤ lamNextRUp i ∧ 0 ≤ lamNextS1 i) ∧
        IsLiteralKKTStationary P lam lamNextRDown lamNextRUp lamNextS1 ∧
        daCost P xSub = literalDualObj P 0 lam := by
    let lamNextRDown : Fin 2 → ℝ := fun _ ↦ 10
    let lamNextRUp : Fin 2 → ℝ := fun _ ↦ 0
    let lamNextS1 : Fin 2 → ℝ := fun _ ↦ 0
    refine ⟨erratum3bSubSchedule, erratum3bDual, lamNextRDown, lamNextRUp, lamNextS1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun n t ↦ ?_, fun e ↦ Fin.elim0 e, fun k ↦ Fin.elim0 k,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases n
        simp [P, erratum3bParams, erratum3bSubSchedule, netOutflow_apply]
      · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · simp [P, erratum3bParams, erratum3bSubSchedule]
        · simp [P, erratum3bParams, erratum3bSubSchedule, h10]
      · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · simp [erratum3bSubSchedule]
        · simp [erratum3bSubSchedule]
      · intro i t
        rw [prevValue_apply]
        split_ifs with h
        · omega
        · fin_cases i <;> simp [P, erratum3bParams, erratum3bSubSchedule, h10]
      · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · simp [erratum3bSubSchedule]
        · simp [erratum3bSubSchedule, h10]
      · intro i t
        rw [prevValue_apply, prevValue_apply]
        split_ifs with h
        · omega
        · fin_cases i <;> simp [P, erratum3bParams, erratum3bSubSchedule, h10]
      · intro i t
        rw [prevValue_apply]
        split_ifs with h
        · omega
        · fin_cases i <;> simp [P, erratum3bParams, erratum3bSubSchedule, h10]
    · rw [daCost_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [P, erratum3bParams, erratum3bSubSchedule, h10]
      norm_num
    · refine ⟨fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, fun k ↦ Fin.elim0 k,
        fun k ↦ Fin.elim0 k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro i _; simp only [erratum3bDual]; (try split_ifs) <;> norm_num
    · intro i
      simp only [lamNextRDown, lamNextRUp, lamNextS1]
      norm_num
    · refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun k ↦ Fin.elim0 k, fun n t ↦ ?_⟩
      · fin_cases t
        fin_cases i <;>
          simp [nextValueWithBoundary_apply, P, erratum3bParams, erratum3bDual,
            lamNextRDown, lamNextRUp, h10]
        all_goals norm_num
      · fin_cases i <;> simp [erratum3bDual, h10]
      · fin_cases t
        fin_cases i <;>
          simp [nextValueWithBoundary_apply, P, erratum3bParams, erratum3bDual,
            lamNextRDown, lamNextS1, h10]
        all_goals norm_num
      · simp
    · rw [daCost_apply, literalDualObj_apply]
      simp [Fin.sum_univ_two, Finset.univ_eq_empty, P, erratum3bParams,
        erratum3bSubSchedule, erratum3bDual, h10]
      norm_num
  exact ⟨P, hPhys, hCost, hMin, hOpt, hSub⟩

end Erratum3

/-! ### 5. Sharp Repair of Weak Duality, Strong Duality, and KKT Optimality -/

section RepairedDuality

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

/-- Sharp repair of day-ahead LP weak duality: with net-outflow angle stationarity, terminal
`t + 1` multipliers truncated at `0` via `nextValue`, and initial-state boundary terms restored in
`dualObj`, every primal-feasible schedule `x` and dual-feasible KKT-stationary multiplier `lam`
satisfy `dualObj P W lam ≤ daCost P x`. -/
theorem repaired_weak_duality
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (hNonneg : IsDADualNonneg lam) (hStat : IsKKTStationary P lam) :
    dualObj P W lam ≤ daCost P x :=
  daWeakDuality hx hNonneg hStat

/-- Sharp repair of strong-duality sufficiency for day-ahead optimality: under the repaired
stationarity and dual objective, primal feasibility, dual nonnegativity, KKT stationarity, and
zero duality gap `daCost P x = dualObj P W lam` imply `IsDAOptimal P W x`. -/
theorem repaired_strong_duality_implies_optimal
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (hNonneg : IsDADualNonneg lam) (hStat : IsKKTStationary P lam)
    (hStrong : daCost P x = dualObj P W lam) :
    IsDAOptimal P W x :=
  daStrongDuality_implies_optimal hx hNonneg hStat hStrong

/-- Sharp repair of KKT sufficiency for day-ahead optimality: primal feasibility, dual
nonnegativity, repaired KKT stationarity, and complementary slackness imply zero duality gap
`daCost P x = dualObj P W lam` and day-ahead optimality `IsDAOptimal P W x`. -/
theorem repaired_kkt_complementary_implies_optimal
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (hNonneg : IsDADualNonneg lam) (hStat : IsKKTStationary P lam)
    (hSlack : IsDAComplementarySlack P W x lam) :
    daCost P x = dualObj P W lam ∧ IsDAOptimal P W x :=
  daKKTComplementary_implies_optimal hx hNonneg hStat hSlack

end RepairedDuality

end Papers.arxiv_2312_03868
