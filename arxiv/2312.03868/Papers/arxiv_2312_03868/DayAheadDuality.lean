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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Day-Ahead Market Dual, KKT Stationarity, Weak Duality, and Sufficiency

This module formalizes the dual problem, Karush--Kuhn--Tucker (KKT) stationarity and
complementary slackness conditions, weak duality, and optimality sufficiency theorems for the
day-ahead market-clearing LP:

1. **Dual feasibility, KKT stationarity, and complementary slackness**:
   - `IsDADualNonneg` (`isDADualNonneg_iff`, `isDADualNonneg_def`): nonnegativity of all
     day-ahead inequality multipliers (`\eqref{eq:duala}`).
   - `IsAngleStationary` (`isAngleStationary_def`, `isAngleStationary_iff`): net-outflow
     voltage-angle KKT stationarity with symmetric branch potential differences
     `\lambda_{\mathrm{from}(e),t}^b - \lambda_{\mathrm{to}(e),t}^b - \underline{\lambda}_{e,t}
     + \overline{\lambda}_{e,t}`.
   - `dualObj` (`dualObj_def`, `dualObj_apply`): day-ahead dual objective function including the
     `t = 0` initial-state boundary contributions of `P.initGen` and `P.initCommit`.
   - `IsKKTStationary` (`isKKTStationary_iff`, `isKKTStationary_def`): full first-order KKT
     stationarity (`\eqref{eq:stat}`) with terminal `t + 1` multipliers truncated at `0` via
     `nextValue`.
   - `IsDAComplementarySlack` (`isDAComplementarySlack_iff`, `isDAComplementarySlack_def`):
     coordinatewise complementary slackness for all twelve day-ahead inequality families.
2. **Weak duality, strong-duality sufficiency, and KKT sufficiency**:
   - `daWeakDuality`: `dualObj P W lam \le daCost P x` for any primal-feasible schedule `x` and
     nonnegative KKT-stationary dual `lam`.
   - `daStrongDuality_implies_optimal`: primal feasibility, dual nonnegativity, KKT stationarity,
     and `daCost P x = dualObj P W lam` imply `IsDAOptimal P W x`.
   - `daKKTComplementary_implies_optimal`: primal feasibility, dual nonnegativity, KKT
     stationarity, and complementary slackness imply `daCost P x = dualObj P W lam` and
     `IsDAOptimal P W x`.
   - `daStrongDuality_iff_complementarySlack`: equivalence between zero duality gap
     `daCost P x = dualObj P W lam` and complementary slackness `IsDAComplementarySlack P W x lam`.

## Main declarations

- `IsDADualNonneg` (`isDADualNonneg_iff`, `isDADualNonneg_def`)
- `IsAngleStationary` (`isAngleStationary_def`, `isAngleStationary_iff`)
- `dualObj` (`dualObj_def`, `dualObj_apply`)
- `IsKKTStationary` (`isKKTStationary_iff`, `isKKTStationary_def`)
- `IsDAComplementarySlack` (`isDAComplementarySlack_iff`, `isDAComplementarySlack_def`)
- `daWeakDuality`, `daStrongDuality_implies_optimal`, `daKKTComplementary_implies_optimal`
- `daStrongDuality_iff_complementarySlack`

## Source correspondence

Corresponds to `main_revision_nocolor.tex` (`arXiv:2312.03868v1`),
Section II-A and Section IV-A (`\eqref{eq:duala}`, `\eqref{eq:stat}`,
`\eqref{eq:strongdual}`, `\eqref{eq:dualobj}`).

## Formalization Notes

See `README.md#formalization-notes` (Items 2 and 3) and
`Papers/arxiv_2312_03868/ErrataCounterexamples.lean` for counterexamples to the un-repaired
sending-end-only angle stationarity (`\eqref{eq:statz}`), omitted initial-state terms in
`\eqref{eq:dualobj}`, and un-truncated terminal `t + 1` multipliers in `\eqref{eq:stat}`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03868

/-! ### 1. Day-Ahead Dual Feasibility, Stationarity, and Complementarity Definitions -/

section Definitions

/-- Dual nonnegativity predicate for all day-ahead dual multipliers except the unrestricted nodal
power balance multipliers `balance`. -/
structure IsDADualNonneg {Bus Line ConvUnit VresUnit : Type*} {horizon : ℕ}
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop where
  /-- Nonnegativity of lower transmission capacity multipliers. -/
  lineLower_nonneg : ∀ (e : Line) (t : Fin horizon), 0 ≤ lam.lineLower e t
  /-- Nonnegativity of upper transmission capacity multipliers. -/
  lineUpper_nonneg : ∀ (e : Line) (t : Fin horizon), 0 ≤ lam.lineUpper e t
  /-- Nonnegativity of lower VRES dispatch bound multipliers. -/
  vresLower_nonneg : ∀ (k : VresUnit) (t : Fin horizon), 0 ≤ lam.vresLower k t
  /-- Nonnegativity of upper VRES dispatch bound multipliers. -/
  vresUpper_nonneg : ∀ (k : VresUnit) (t : Fin horizon), 0 ≤ lam.vresUpper k t
  /-- Nonnegativity of lower conventional generation bound multipliers. -/
  genLower_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ lam.genLower i t
  /-- Nonnegativity of upper conventional generation bound multipliers. -/
  genUpper_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ lam.genUpper i t
  /-- Nonnegativity of lower commitment bound multipliers. -/
  commitLower_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ lam.commitLower i t
  /-- Nonnegativity of upper commitment bound multipliers. -/
  commitUpper_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ lam.commitUpper i t
  /-- Nonnegativity of start-up transition inequality multipliers. -/
  startup1_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ lam.startup1 i t
  /-- Nonnegativity of start-up nonnegativity multipliers. -/
  startup2_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ lam.startup2 i t
  /-- Nonnegativity of downward ramping limit multipliers. -/
  rampDown_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ lam.rampDown i t
  /-- Nonnegativity of upward ramping limit multipliers. -/
  rampUp_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ lam.rampUp i t

@[simp, grind =] lemma isDADualNonneg_iff {Bus Line ConvUnit VresUnit : Type*} {horizon : ℕ}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsDADualNonneg lam ↔
      ((∀ e t, 0 ≤ lam.lineLower e t) ∧ (∀ e t, 0 ≤ lam.lineUpper e t) ∧
        (∀ k t, 0 ≤ lam.vresLower k t) ∧ (∀ k t, 0 ≤ lam.vresUpper k t) ∧
        (∀ i t, 0 ≤ lam.genLower i t) ∧ (∀ i t, 0 ≤ lam.genUpper i t) ∧
        (∀ i t, 0 ≤ lam.commitLower i t) ∧ (∀ i t, 0 ≤ lam.commitUpper i t) ∧
        (∀ i t, 0 ≤ lam.startup1 i t) ∧ (∀ i t, 0 ≤ lam.startup2 i t) ∧
        (∀ i t, 0 ≤ lam.rampDown i t) ∧ (∀ i t, 0 ≤ lam.rampUp i t)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

lemma isDADualNonneg_def {Bus Line ConvUnit VresUnit : Type*} {horizon : ℕ}
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsDADualNonneg lam =
      ((∀ e t, 0 ≤ lam.lineLower e t) ∧ (∀ e t, 0 ≤ lam.lineUpper e t) ∧
        (∀ k t, 0 ≤ lam.vresLower k t) ∧ (∀ k t, 0 ≤ lam.vresUpper k t) ∧
        (∀ i t, 0 ≤ lam.genLower i t) ∧ (∀ i t, 0 ≤ lam.genUpper i t) ∧
        (∀ i t, 0 ≤ lam.commitLower i t) ∧ (∀ i t, 0 ≤ lam.commitUpper i t) ∧
        (∀ i t, 0 ≤ lam.startup1 i t) ∧ (∀ i t, 0 ≤ lam.startup2 i t) ∧
        (∀ i t, 0 ≤ lam.rampDown i t) ∧ (∀ i t, 0 ≤ lam.rampUp i t)) :=
  propext isDADualNonneg_iff

/-- Repaired voltage-angle KKT stationarity condition obtained by differentiating the net nodal
DC outflow `netOutflow`. -/
def IsAngleStationary {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop :=
  ∀ (n : Bus) (t : Fin horizon),
    (∑ e : Line, if P.fromBus e = n then
        (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
          lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) -
      (∑ e : Line, if P.toBus e = n then
        (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
          lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) = 0

lemma isAngleStationary_def {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsAngleStationary P lam =
      (∀ (n : Bus) (t : Fin horizon),
        (∑ e : Line, if P.fromBus e = n then
            (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
              lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) -
          (∑ e : Line, if P.toBus e = n then
            (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
              lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) = 0) := rfl

@[simp, grind =] lemma isAngleStationary_iff
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsAngleStationary P lam ↔
      (∀ (n : Bus) (t : Fin horizon),
        (∑ e : Line, if P.fromBus e = n then
            (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
              lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) -
          (∑ e : Line, if P.toBus e = n then
            (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
              lam.lineLower e t + lam.lineUpper e t) / P.reactance e else 0) = 0) := Iff.rfl

/-- Day-ahead dual objective function `g^{\mathrm{DA}}(\bm{\lambda})` including the `t = 0`
initial-state boundary contributions of `P.initGen` and `P.initCommit`. -/
noncomputable def dualObj {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : ℝ :=
  (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
    (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
    (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
    (∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t) +
    ∑ i : ConvUnit, ∑ t : Fin horizon,
      if t.val = 0 then
        (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
          (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) * P.initCommit i
      else 0

lemma dualObj_def {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    dualObj P W lam =
      (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
        (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
        (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
        (∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t) +
        ∑ i : ConvUnit, ∑ t : Fin horizon,
          if t.val = 0 then
            (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
              (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) *
                P.initCommit i
          else 0 := rfl

@[simp, grind =] lemma dualObj_apply {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    dualObj P W lam =
      (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
        (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
        (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
        (∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t) +
        ∑ i : ConvUnit, ∑ t : Fin horizon,
          if t.val = 0 then
            (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
              (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) *
                P.initCommit i
          else 0 := rfl

/-- Day-ahead KKT stationarity conditions truncating terminal `t + 1` multipliers at `0` via
`nextValue` and enforcing net-outflow voltage-angle stationarity `IsAngleStationary`. -/
structure IsKKTStationary {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop where
  /-- Stationarity with respect to conventional generation `p_{i,t}^{\mathrm{C}}`. -/
  stat_genPower : ∀ (i : ConvUnit) (t : Fin horizon),
    P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t -
      nextValue lam.rampUp i t + nextValue lam.rampDown i t +
      lam.rampUp i t - lam.rampDown i t = 0
  /-- Stationarity with respect to start-up cost `c_{i,t}^{\mathrm{DA}}`. -/
  stat_daStartup : ∀ (i : ConvUnit) (t : Fin horizon),
    1 - lam.startup1 i t - lam.startup2 i t = 0
  /-- Stationarity with respect to relaxed unit commitment `u_{i,t}^{\mathrm{DA}}`. -/
  stat_daCommit : ∀ (i : ConvUnit) (t : Fin horizon),
    P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
      P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
      P.rampUp i * lam.rampUp i t - P.rampDown i * nextValue lam.rampDown i t +
      P.startupCost i * lam.startup1 i t - P.startupCost i * nextValue lam.startup1 i t = 0
  /-- Stationarity with respect to VRES dispatch `p_{k,t}^{\mathrm{W}}`. -/
  stat_vresPower : ∀ (k : VresUnit) (t : Fin horizon),
    -lam.balance (P.vresBus k) t - lam.vresLower k t + lam.vresUpper k t = 0
  /-- Net-outflow voltage-angle stationarity. -/
  stat_daAngle : IsAngleStationary P lam

@[simp, grind =] lemma isKKTStationary_iff
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsKKTStationary P lam ↔
      ((∀ i t, P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t -
          nextValue lam.rampUp i t + nextValue lam.rampDown i t +
          lam.rampUp i t - lam.rampDown i t = 0) ∧
        (∀ i t, 1 - lam.startup1 i t - lam.startup2 i t = 0) ∧
        (∀ i t, P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
          P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
          P.rampUp i * lam.rampUp i t - P.rampDown i * nextValue lam.rampDown i t +
          P.startupCost i * lam.startup1 i t - P.startupCost i * nextValue lam.startup1 i t = 0) ∧
        (∀ k t, -lam.balance (P.vresBus k) t - lam.vresLower k t + lam.vresUpper k t = 0) ∧
        IsAngleStationary P lam) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

lemma isKKTStationary_def
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Line] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsKKTStationary P lam =
      ((∀ i t, P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t -
          nextValue lam.rampUp i t + nextValue lam.rampDown i t +
          lam.rampUp i t - lam.rampDown i t = 0) ∧
        (∀ i t, 1 - lam.startup1 i t - lam.startup2 i t = 0) ∧
        (∀ i t, P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
          P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
          P.rampUp i * lam.rampUp i t - P.rampDown i * nextValue lam.rampDown i t +
          P.startupCost i * lam.startup1 i t - P.startupCost i * nextValue lam.startup1 i t = 0) ∧
        (∀ k t, -lam.balance (P.vresBus k) t - lam.vresLower k t + lam.vresUpper k t = 0) ∧
        IsAngleStationary P lam) :=
  propext isKKTStationary_iff

/-- Complementary slackness conditions for the day-ahead market-clearing LP. -/
structure IsDAComplementarySlack {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop where
  /-- Lower line flow limit complementarity. -/
  lineLower_cs : ∀ (e : Line) (t : Fin horizon),
    lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) = 0
  /-- Upper line flow limit complementarity. -/
  lineUpper_cs : ∀ (e : Line) (t : Fin horizon),
    lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e) = 0
  /-- Lower VRES dispatch bound complementarity. -/
  vresLower_cs : ∀ (k : VresUnit) (t : Fin horizon),
    lam.vresLower k t * (-x.vresPower k t) = 0
  /-- Upper VRES dispatch bound complementarity. -/
  vresUpper_cs : ∀ (k : VresUnit) (t : Fin horizon),
    lam.vresUpper k t * (x.vresPower k t - W k t) = 0
  /-- Lower conventional generation bound complementarity. -/
  genLower_cs : ∀ (i : ConvUnit) (t : Fin horizon),
    lam.genLower i t * (x.daCommit i t * P.minGen i - x.genPower i t) = 0
  /-- Upper conventional generation bound complementarity. -/
  genUpper_cs : ∀ (i : ConvUnit) (t : Fin horizon),
    lam.genUpper i t * (x.genPower i t - x.daCommit i t * P.maxGen i) = 0
  /-- Lower commitment bound complementarity. -/
  commitLower_cs : ∀ (i : ConvUnit) (t : Fin horizon),
    lam.commitLower i t * (-x.daCommit i t) = 0
  /-- Upper commitment bound complementarity. -/
  commitUpper_cs : ∀ (i : ConvUnit) (t : Fin horizon),
    lam.commitUpper i t * (x.daCommit i t - 1) = 0
  /-- Start-up transition inequality complementarity. -/
  startup1_cs : ∀ (i : ConvUnit) (t : Fin horizon),
    lam.startup1 i t *
      (P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) -
        x.daStartup i t) = 0
  /-- Start-up nonnegativity complementarity. -/
  startup2_cs : ∀ (i : ConvUnit) (t : Fin horizon),
    lam.startup2 i t * (-x.daStartup i t) = 0
  /-- Downward ramping limit complementarity. -/
  rampDown_cs : ∀ (i : ConvUnit) (t : Fin horizon),
    lam.rampDown i t *
      (-prevValue P.initCommit x.daCommit i t * P.rampDown i -
        (x.genPower i t - prevValue P.initGen x.genPower i t)) = 0
  /-- Upward ramping limit complementarity. -/
  rampUp_cs : ∀ (i : ConvUnit) (t : Fin horizon),
    lam.rampUp i t *
      ((x.genPower i t - prevValue P.initGen x.genPower i t) - x.daCommit i t * P.rampUp i) = 0

@[simp, grind =] lemma isDAComplementarySlack_iff
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsDAComplementarySlack P W x lam ↔
      ((∀ e t, lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) = 0) ∧
        (∀ e t, lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e) = 0) ∧
        (∀ k t, lam.vresLower k t * (-x.vresPower k t) = 0) ∧
        (∀ k t, lam.vresUpper k t * (x.vresPower k t - W k t) = 0) ∧
        (∀ i t, lam.genLower i t * (x.daCommit i t * P.minGen i - x.genPower i t) = 0) ∧
        (∀ i t, lam.genUpper i t * (x.genPower i t - x.daCommit i t * P.maxGen i) = 0) ∧
        (∀ i t, lam.commitLower i t * (-x.daCommit i t) = 0) ∧
        (∀ i t, lam.commitUpper i t * (x.daCommit i t - 1) = 0) ∧
        (∀ i t, lam.startup1 i t *
          (P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) -
            x.daStartup i t) = 0) ∧
        (∀ i t, lam.startup2 i t * (-x.daStartup i t) = 0) ∧
        (∀ i t, lam.rampDown i t *
          (-prevValue P.initCommit x.daCommit i t * P.rampDown i -
            (x.genPower i t - prevValue P.initGen x.genPower i t)) = 0) ∧
        (∀ i t, lam.rampUp i t *
          ((x.genPower i t - prevValue P.initGen x.genPower i t) -
            x.daCommit i t * P.rampUp i) = 0)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

lemma isDAComplementarySlack_def
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsDAComplementarySlack P W x lam =
      ((∀ e t, lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) = 0) ∧
        (∀ e t, lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e) = 0) ∧
        (∀ k t, lam.vresLower k t * (-x.vresPower k t) = 0) ∧
        (∀ k t, lam.vresUpper k t * (x.vresPower k t - W k t) = 0) ∧
        (∀ i t, lam.genLower i t * (x.daCommit i t * P.minGen i - x.genPower i t) = 0) ∧
        (∀ i t, lam.genUpper i t * (x.genPower i t - x.daCommit i t * P.maxGen i) = 0) ∧
        (∀ i t, lam.commitLower i t * (-x.daCommit i t) = 0) ∧
        (∀ i t, lam.commitUpper i t * (x.daCommit i t - 1) = 0) ∧
        (∀ i t, lam.startup1 i t *
          (P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) -
            x.daStartup i t) = 0) ∧
        (∀ i t, lam.startup2 i t * (-x.daStartup i t) = 0) ∧
        (∀ i t, lam.rampDown i t *
          (-prevValue P.initCommit x.daCommit i t * P.rampDown i -
            (x.genPower i t - prevValue P.initGen x.genPower i t)) = 0) ∧
        (∀ i t, lam.rampUp i t *
          ((x.genPower i t - prevValue P.initGen x.genPower i t) -
            x.daCommit i t * P.rampUp i) = 0)) :=
  propext isDAComplementarySlack_iff

end Definitions

/-! ### 2. Weak Duality, Strong-Duality Sufficiency, and KKT Sufficiency -/

section WeakDualityAndSufficiency

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

private theorem sum_fin_comm {α : Type*} [Fintype α] (f : α → Fin horizon → ℝ) :
    (∑ t : Fin horizon, ∑ a : α, f a t) = ∑ a : α, ∑ t : Fin horizon, f a t :=
  Finset.sum_comm

private theorem sum_balance_mul_identity
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (x : DASchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) (t : Fin horizon) :
    ∑ n : Bus, lam.balance n t *
        ((∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
          (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
          P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t) =
      (∑ i : ConvUnit, lam.balance (P.convBus i) t * x.genPower i t) +
        (∑ k : VresUnit, lam.balance (P.vresBus k) t * x.vresPower k t) -
        (∑ n : Bus, lam.balance n t * P.daLoad n t) -
        ∑ e : Line, (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t) *
          lineFlow P.toPowerGrid x.daAngle e t := by
  have hConv :
      (∑ n : Bus, lam.balance n t *
          ∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) =
        ∑ i : ConvUnit, lam.balance (P.convBus i) t * x.genPower i t := by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hVres :
      (∑ n : Bus, lam.balance n t *
          ∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) =
        ∑ k : VresUnit, lam.balance (P.vresBus k) t * x.vresPower k t := by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hFlow := sum_mul_netOutflow P.toPowerGrid (fun n ↦ lam.balance n t) x.daAngle t
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hConv, hVres, hFlow]

private theorem sum_angle_stationarity_identity
    [Finite Bus] [Fintype Line] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hAngle : IsAngleStationary P lam) (δ : Bus → Fin horizon → ℝ) (t : Fin horizon) :
    ∑ e : Line, (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
        lam.lineLower e t + lam.lineUpper e t) * lineFlow P.toPowerGrid δ e t = 0 := by
  let : Fintype Bus := Fintype.ofFinite Bus
  let c : Line → ℝ := fun e ↦
    (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
      lam.lineLower e t + lam.lineUpper e t) / P.reactance e
  have hInc : ∀ proj : Line → Bus,
      (∑ n : Bus, δ n t * ∑ e : Line, if proj e = n then c e else 0) =
        ∑ e : Line, δ (proj e) t * c e := fun proj ↦ by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by simp
  have hNode : ∑ n : Bus, δ n t *
      ((∑ e : Line, if P.fromBus e = n then c e else 0) -
        (∑ e : Line, if P.toBus e = n then c e else 0)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by dsimp only [c]; rw [hAngle n t, mul_zero]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hInc P.fromBus, hInc P.toBus, ← Finset.sum_sub_distrib]
    at hNode
  refine Eq.trans (Finset.sum_congr rfl fun e _ ↦ ?_) hNode
  rw [lineFlow_apply]
  dsimp only [c]
  ring

private noncomputable def convUnitLagrangianTerm
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (x : DASchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (i : ConvUnit) (t : Fin horizon) : ℝ :=
  lam.genLower i t * (x.daCommit i t * P.minGen i - x.genPower i t) +
    lam.genUpper i t * (x.genPower i t - x.daCommit i t * P.maxGen i) +
    lam.commitLower i t * (-x.daCommit i t) +
    lam.commitUpper i t * (x.daCommit i t - 1) +
    lam.startup1 i t *
      (P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) -
        x.daStartup i t) +
    lam.startup2 i t * (-x.daStartup i t) +
    lam.rampDown i t *
      (-prevValue P.initCommit x.daCommit i t * P.rampDown i -
        (x.genPower i t - prevValue P.initGen x.genPower i t)) +
    lam.rampUp i t *
      ((x.genPower i t - prevValue P.initGen x.genPower i t) -
        x.daCommit i t * P.rampUp i)

private theorem sum_conv_lagrangian_identity
    [Fintype Line] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hStat : IsKKTStationary P lam)
    (x : DASchedule Bus ConvUnit VresUnit horizon) (i : ConvUnit) :
    ∑ t : Fin horizon,
      ((P.genCost i * x.genPower i t + x.daCommit i t * P.noLoadCost i + x.daStartup i t) -
        lam.balance (P.convBus i) t * x.genPower i t +
        convUnitLagrangianTerm P x lam i t) =
      -(∑ t : Fin horizon, lam.commitUpper i t) +
        ∑ t : Fin horizon,
          if t.val = 0 then
            (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
              (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) *
                P.initCommit i
          else 0 := by
  have hSuShift :
      ∑ t : Fin horizon,
          lam.startup1 i t * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) =
        (∑ t : Fin horizon, (lam.startup1 i t - nextValue lam.startup1 i t) * x.daCommit i t) -
          ∑ t : Fin horizon, if t.val = 0 then lam.startup1 i t * P.initCommit i else 0 :=
    sum_prevValue_sub_identity P.initCommit x.daCommit lam.startup1 i
  have hRdCommitShift :
      ∑ t : Fin horizon, lam.rampDown i t * prevValue P.initCommit x.daCommit i t =
        (∑ t : Fin horizon, nextValue lam.rampDown i t * x.daCommit i t) +
          ∑ t : Fin horizon, if t.val = 0 then lam.rampDown i t * P.initCommit i else 0 :=
    sum_prevValue_mul_identity P.initCommit x.daCommit lam.rampDown i
  have hRdGenShift :
      ∑ t : Fin horizon, lam.rampDown i t * (x.genPower i t - prevValue P.initGen x.genPower i t) =
        (∑ t : Fin horizon, (lam.rampDown i t - nextValue lam.rampDown i t) * x.genPower i t) -
          ∑ t : Fin horizon, if t.val = 0 then lam.rampDown i t * P.initGen i else 0 :=
    sum_prevValue_sub_identity P.initGen x.genPower lam.rampDown i
  have hRuGenShift :
      ∑ t : Fin horizon, lam.rampUp i t * (x.genPower i t - prevValue P.initGen x.genPower i t) =
        (∑ t : Fin horizon, (lam.rampUp i t - nextValue lam.rampUp i t) * x.genPower i t) -
          ∑ t : Fin horizon, if t.val = 0 then lam.rampUp i t * P.initGen i else 0 :=
    sum_prevValue_sub_identity P.initGen x.genPower lam.rampUp i
  have hDecomp :
      ∀ t : Fin horizon,
        (P.genCost i * x.genPower i t + x.daCommit i t * P.noLoadCost i + x.daStartup i t) -
          lam.balance (P.convBus i) t * x.genPower i t +
          convUnitLagrangianTerm P x lam i t =
        ((P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t) *
            x.genPower i t) +
          ((1 - lam.startup1 i t - lam.startup2 i t) * x.daStartup i t) +
          ((P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
            P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
            P.rampUp i * lam.rampUp i t) * x.daCommit i t) +
          P.startupCost i *
            (lam.startup1 i t * (x.daCommit i t - prevValue P.initCommit x.daCommit i t)) -
          P.rampDown i * (lam.rampDown i t * prevValue P.initCommit x.daCommit i t) -
          lam.rampDown i t * (x.genPower i t - prevValue P.initGen x.genPower i t) +
          lam.rampUp i t * (x.genPower i t - prevValue P.initGen x.genPower i t) -
          lam.commitUpper i t := fun t ↦ by
    dsimp only [convUnitLagrangianTerm]
    ring
  simp_rw [hDecomp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hSuShift, hRdCommitShift, hRdGenShift, hRuGenShift]
  have hStatGen :
      ∑ t : Fin horizon,
        (P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t -
          nextValue lam.rampUp i t + nextValue lam.rampDown i t +
          lam.rampUp i t - lam.rampDown i t) * x.genPower i t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hStat.stat_genPower i t, zero_mul]
  have hStatSu :
      ∑ t : Fin horizon, (1 - lam.startup1 i t - lam.startup2 i t) * x.daStartup i t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hStat.stat_daStartup i t, zero_mul]
  have hStatCom :
      ∑ t : Fin horizon,
        (P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
          P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
          P.rampUp i * lam.rampUp i t - P.rampDown i * nextValue lam.rampDown i t +
          P.startupCost i * lam.startup1 i t - P.startupCost i * nextValue lam.startup1 i t) *
          x.daCommit i t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hStat.stat_daCommit i t, zero_mul]
  have hBnd :
      P.startupCost i *
          (∑ t : Fin horizon, if t.val = 0 then lam.startup1 i t * P.initCommit i else 0) +
        P.rampDown i *
          (∑ t : Fin horizon, if t.val = 0 then lam.rampDown i t * P.initCommit i else 0) -
        (∑ t : Fin horizon, if t.val = 0 then lam.rampDown i t * P.initGen i else 0) +
        (∑ t : Fin horizon, if t.val = 0 then lam.rampUp i t * P.initGen i else 0) =
      -(∑ t : Fin horizon,
        if t.val = 0 then
          (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
            (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) *
              P.initCommit i
        else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> ring
  have hCollect :
      (∑ t : Fin horizon,
          (P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t) *
            x.genPower i t) +
        (∑ t : Fin horizon, (1 - lam.startup1 i t - lam.startup2 i t) * x.daStartup i t) +
        (∑ t : Fin horizon,
          (P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
            P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
            P.rampUp i * lam.rampUp i t) * x.daCommit i t) +
        P.startupCost i *
          (∑ t : Fin horizon, (lam.startup1 i t - nextValue lam.startup1 i t) * x.daCommit i t) -
        P.rampDown i * (∑ t : Fin horizon, nextValue lam.rampDown i t * x.daCommit i t) -
        (∑ t : Fin horizon, (lam.rampDown i t - nextValue lam.rampDown i t) * x.genPower i t) +
        (∑ t : Fin horizon, (lam.rampUp i t - nextValue lam.rampUp i t) * x.genPower i t) =
      (∑ t : Fin horizon,
          (P.genCost i - lam.balance (P.convBus i) t - lam.genLower i t + lam.genUpper i t -
            nextValue lam.rampUp i t + nextValue lam.rampDown i t +
            lam.rampUp i t - lam.rampDown i t) * x.genPower i t) +
        (∑ t : Fin horizon, (1 - lam.startup1 i t - lam.startup2 i t) * x.daStartup i t) +
        (∑ t : Fin horizon,
          (P.noLoadCost i + lam.commitUpper i t - lam.commitLower i t -
            P.maxGen i * lam.genUpper i t + P.minGen i * lam.genLower i t -
            P.rampUp i * lam.rampUp i t - P.rampDown i * nextValue lam.rampDown i t +
            P.startupCost i * lam.startup1 i t - P.startupCost i * nextValue lam.startup1 i t) *
            x.daCommit i t) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  linarith [hCollect, hStatGen, hStatSu, hStatCom, hBnd]

private noncomputable def daLagrangian
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : ℝ :=
  daCost P x -
    (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t *
      ((∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
        (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
        P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t)) +
    (∑ e : Line, ∑ t : Fin horizon,
      (lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) +
        lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e))) +
    (∑ k : VresUnit, ∑ t : Fin horizon,
      (lam.vresLower k t * (-x.vresPower k t) +
        lam.vresUpper k t * (x.vresPower k t - W k t))) +
    (∑ i : ConvUnit, ∑ t : Fin horizon, convUnitLagrangianTerm P x lam i t)

private theorem daLagrangian_eq_dualObj
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hStat : IsKKTStationary P lam)
    (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) :
    daLagrangian P W x lam = dualObj P W lam := by
  have hBalSum :
      (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t *
        ((∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
          (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
          P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t)) =
      (∑ i : ConvUnit, ∑ t : Fin horizon, lam.balance (P.convBus i) t * x.genPower i t) +
        (∑ k : VresUnit, ∑ t : Fin horizon, lam.balance (P.vresBus k) t * x.vresPower k t) -
        (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
        ∑ e : Line, ∑ t : Fin horizon, (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t) *
          lineFlow P.toPowerGrid x.daAngle e t := by
    calc
      ∑ n : Bus, ∑ t : Fin horizon, _
        = ∑ t : Fin horizon, ∑ n : Bus, lam.balance n t *
            ((∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
              (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
              P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t) := Finset.sum_comm
      _ = ∑ t : Fin horizon,
            ((∑ i : ConvUnit, lam.balance (P.convBus i) t * x.genPower i t) +
              (∑ k : VresUnit, lam.balance (P.vresBus k) t * x.vresPower k t) -
              (∑ n : Bus, lam.balance n t * P.daLoad n t) -
              ∑ e : Line, (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t) *
                lineFlow P.toPowerGrid x.daAngle e t) :=
          Finset.sum_congr rfl fun t _ ↦ sum_balance_mul_identity P x lam t
      _ = _ := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [sum_fin_comm (fun i t ↦ lam.balance (P.convBus i) t * x.genPower i t),
            sum_fin_comm (fun k t ↦ lam.balance (P.vresBus k) t * x.vresPower k t),
            sum_fin_comm (fun n t ↦ lam.balance n t * P.daLoad n t),
            sum_fin_comm (fun e t ↦
              (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t) *
                lineFlow P.toPowerGrid x.daAngle e t)]
  have hLine :
      (∑ e : Line, ∑ t : Fin horizon,
          (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t) *
            lineFlow P.toPowerGrid x.daAngle e t) +
        (∑ e : Line, ∑ t : Fin horizon,
          (lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) +
            lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e))) =
      -(∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) := by
    rw [← Finset.sum_add_distrib]
    have hSwap :
        (∑ e : Line, ∑ t : Fin horizon,
          ((lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
            lam.lineLower e t + lam.lineUpper e t) *
              lineFlow P.toPowerGrid x.daAngle e t)) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun t _ ↦
        sum_angle_stationarity_identity hStat.stat_daAngle x.daAngle t
    have hId :
        (∑ e : Line,
          ((∑ t : Fin horizon,
              (lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t) *
                lineFlow P.toPowerGrid x.daAngle e t) +
            (∑ t : Fin horizon,
              (lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) +
                lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e))))) =
        (∑ e : Line, ∑ t : Fin horizon,
          ((lam.balance (P.fromBus e) t - lam.balance (P.toBus e) t -
            lam.lineLower e t + lam.lineUpper e t) * lineFlow P.toPowerGrid x.daAngle e t)) -
        (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    linarith
  have hVres :
      -(∑ k : VresUnit, ∑ t : Fin horizon, lam.balance (P.vresBus k) t * x.vresPower k t) +
        (∑ k : VresUnit, ∑ t : Fin horizon,
          (lam.vresLower k t * (-x.vresPower k t) +
            lam.vresUpper k t * (x.vresPower k t - W k t))) =
      -(∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t) := by
    have hZero :
        ∑ k : VresUnit, ∑ t : Fin horizon,
          (-lam.balance (P.vresBus k) t - lam.vresLower k t + lam.vresUpper k t) *
            x.vresPower k t = 0 :=
      Finset.sum_eq_zero fun k _ ↦
        Finset.sum_eq_zero fun t _ ↦ by rw [hStat.stat_vresPower k t, zero_mul]
    have hId :
        -(∑ k : VresUnit, ∑ t : Fin horizon, lam.balance (P.vresBus k) t * x.vresPower k t) +
          (∑ k : VresUnit, ∑ t : Fin horizon,
            (lam.vresLower k t * (-x.vresPower k t) +
              lam.vresUpper k t * (x.vresPower k t - W k t))) =
        (∑ k : VresUnit, ∑ t : Fin horizon,
          (-lam.balance (P.vresBus k) t - lam.vresLower k t + lam.vresUpper k t) *
            x.vresPower k t) -
        (∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    linarith
  have hConv :
      daCost P x -
        (∑ i : ConvUnit, ∑ t : Fin horizon, lam.balance (P.convBus i) t * x.genPower i t) +
        (∑ i : ConvUnit, ∑ t : Fin horizon, convUnitLagrangianTerm P x lam i t) =
      -(∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) +
        ∑ i : ConvUnit, ∑ t : Fin horizon,
          if t.val = 0 then
            (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
              (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) *
                P.initCommit i
          else 0 := by
    rw [daCost_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact sum_conv_lagrangian_identity hStat x i
  dsimp only [daLagrangian]
  rw [dualObj_apply]
  linarith [hBalSum, hLine, hVres, hConv]

private theorem sum_balance_residual_eq_zero
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t *
      ((∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
        (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
        P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t)) = 0 :=
  Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun t _ ↦ by rw [hx.balance n t, mul_zero]

private theorem daLagrangian_le_daCost
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (hNonneg : IsDADualNonneg lam) :
    daLagrangian P W x lam ≤ daCost P x := by
  have hBalZero := sum_balance_residual_eq_zero hx lam
  have hLineLe :
      (∑ e : Line, ∑ t : Fin horizon,
        (lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) +
          lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e))) ≤ 0 := by
    refine Finset.sum_nonpos fun e _ ↦ Finset.sum_nonpos fun t _ ↦ add_nonpos ?_ ?_
    · exact mul_nonpos_of_nonneg_of_nonpos (hNonneg.lineLower_nonneg e t)
        (by linarith [(hx.line_bounds e t).1])
    · exact mul_nonpos_of_nonneg_of_nonpos (hNonneg.lineUpper_nonneg e t)
        (by linarith [(hx.line_bounds e t).2])
  have hVresLe :
      (∑ k : VresUnit, ∑ t : Fin horizon,
        (lam.vresLower k t * (-x.vresPower k t) +
          lam.vresUpper k t * (x.vresPower k t - W k t))) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun t _ ↦ add_nonpos ?_ ?_
    · exact mul_nonpos_of_nonneg_of_nonpos (hNonneg.vresLower_nonneg k t)
        (by linarith [(hx.vres_bounds k t).1])
    · exact mul_nonpos_of_nonneg_of_nonpos (hNonneg.vresUpper_nonneg k t)
        (by linarith [(hx.vres_bounds k t).2])
  have hConvLe :
      (∑ i : ConvUnit, ∑ t : Fin horizon, convUnitLagrangianTerm P x lam i t) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun t _ ↦ ?_
    dsimp only [convUnitLagrangianTerm]
    have t1 : lam.genLower i t * (x.daCommit i t * P.minGen i - x.genPower i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.genLower_nonneg i t)
        (by linarith [(hx.gen_bounds i t).1])
    have t2 : lam.genUpper i t * (x.genPower i t - x.daCommit i t * P.maxGen i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.genUpper_nonneg i t)
        (by linarith [(hx.gen_bounds i t).2])
    have t3 : lam.commitLower i t * (-x.daCommit i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.commitLower_nonneg i t)
        (by linarith [(hx.commit_bounds i t).1])
    have t4 : lam.commitUpper i t * (x.daCommit i t - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.commitUpper_nonneg i t)
        (by linarith [(hx.commit_bounds i t).2])
    have t5 : lam.startup1 i t *
        (P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) -
          x.daStartup i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.startup1_nonneg i t)
        (by linarith [hx.startup_ge i t])
    have t6 : lam.startup2 i t * (-x.daStartup i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.startup2_nonneg i t)
        (by linarith [hx.startup_nonneg i t])
    have t7 : lam.rampDown i t *
        (-prevValue P.initCommit x.daCommit i t * P.rampDown i -
          (x.genPower i t - prevValue P.initGen x.genPower i t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.rampDown_nonneg i t)
        (by linarith [hx.rampDown_ge i t])
    have t8 : lam.rampUp i t *
        ((x.genPower i t - prevValue P.initGen x.genPower i t) -
          x.daCommit i t * P.rampUp i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.rampUp_nonneg i t)
        (by linarith [hx.rampUp_le i t])
    linarith
  dsimp only [daLagrangian]
  linarith

/-- Day-ahead LP weak duality: for any primal-feasible schedule `x` and dual-feasible
KKT-stationary multiplier `lam`, `dualObj P W lam ≤ daCost P x`. -/
theorem daWeakDuality
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (hNonneg : IsDADualNonneg lam) (hStat : IsKKTStationary P lam) :
    dualObj P W lam ≤ daCost P x := by
  rw [← daLagrangian_eq_dualObj hStat W x]
  exact daLagrangian_le_daCost hx hNonneg

/-- Strong-duality sufficiency for day-ahead optimality: primal feasibility, dual nonnegativity,
KKT stationarity, and zero duality gap `daCost P x = dualObj P W lam` imply `IsDAOptimal P W x`. -/
theorem daStrongDuality_implies_optimal
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (hNonneg : IsDADualNonneg lam) (hStat : IsKKTStationary P lam)
    (hStrong : daCost P x = dualObj P W lam) :
    IsDAOptimal P W x :=
  ⟨hx, isMinOn_iff.mpr fun _ hx' ↦ hStrong.trans_le (daWeakDuality hx' hNonneg hStat)⟩

/-- KKT complementary-slackness sufficiency for day-ahead optimality: primal feasibility, dual
nonnegativity, KKT stationarity, and complementary slackness imply zero duality gap
`daCost P x = dualObj P W lam` and day-ahead optimality `IsDAOptimal P W x`. -/
theorem daKKTComplementary_implies_optimal
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (hNonneg : IsDADualNonneg lam) (hStat : IsKKTStationary P lam)
    (hSlack : IsDAComplementarySlack P W x lam) :
    daCost P x = dualObj P W lam ∧ IsDAOptimal P W x := by
  have hStrong : daCost P x = dualObj P W lam := by
    rw [← daLagrangian_eq_dualObj hStat W x]
    dsimp only [daLagrangian]
    have hBal := sum_balance_residual_eq_zero hx lam
    have hLine :
        (∑ e : Line, ∑ t : Fin horizon,
          (lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) +
            lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e))) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [hSlack.lineLower_cs e t, hSlack.lineUpper_cs e t, add_zero]
    have hVres :
        (∑ k : VresUnit, ∑ t : Fin horizon,
          (lam.vresLower k t * (-x.vresPower k t) +
            lam.vresUpper k t * (x.vresPower k t - W k t))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [hSlack.vresLower_cs k t, hSlack.vresUpper_cs k t, add_zero]
    have hConv :
        (∑ i : ConvUnit, ∑ t : Fin horizon, convUnitLagrangianTerm P x lam i t) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        dsimp only [convUnitLagrangianTerm]
        rw [hSlack.genLower_cs i t, hSlack.genUpper_cs i t, hSlack.commitLower_cs i t,
          hSlack.commitUpper_cs i t, hSlack.startup1_cs i t, hSlack.startup2_cs i t,
          hSlack.rampDown_cs i t, hSlack.rampUp_cs i t]
        ring
    linarith
  exact ⟨hStrong, daStrongDuality_implies_optimal hx hNonneg hStat hStrong⟩

/-- Equivalence between zero duality gap `daCost P x = dualObj P W lam` and complementary
slackness `IsDAComplementarySlack P W x lam` for primal-feasible `x` and nonnegative
KKT-stationary `lam`. -/
theorem daStrongDuality_iff_complementarySlack
    {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
    [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hx : IsDAFeasible P W x) (hNonneg : IsDADualNonneg lam) (hStat : IsKKTStationary P lam) :
    daCost P x = dualObj P W lam ↔ IsDAComplementarySlack P W x lam := by
  refine ⟨fun hEq ↦ ?_, fun hSlack ↦ (daKKTComplementary_implies_optimal hx hNonneg hStat hSlack).1⟩
  rw [← daLagrangian_eq_dualObj hStat W x] at hEq
  dsimp only [daLagrangian] at hEq
  have hBalZero := sum_balance_residual_eq_zero hx lam
  have hLineTermNonpos : ∀ e t,
      lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) +
        lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e) ≤ 0 := fun e t ↦
    add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hNonneg.lineLower_nonneg e t)
        (by linarith [(hx.line_bounds e t).1]))
      (mul_nonpos_of_nonneg_of_nonpos (hNonneg.lineUpper_nonneg e t)
        (by linarith [(hx.line_bounds e t).2]))
  have hVresTermNonpos : ∀ k t,
      lam.vresLower k t * (-x.vresPower k t) +
        lam.vresUpper k t * (x.vresPower k t - W k t) ≤ 0 := fun k t ↦
    add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hNonneg.vresLower_nonneg k t)
        (by linarith [(hx.vres_bounds k t).1]))
      (mul_nonpos_of_nonneg_of_nonpos (hNonneg.vresUpper_nonneg k t)
        (by linarith [(hx.vres_bounds k t).2]))
  have hConvTermNonpos : ∀ i t, convUnitLagrangianTerm P x lam i t ≤ 0 := fun i t ↦ by
    dsimp only [convUnitLagrangianTerm]
    have t1 : lam.genLower i t * (x.daCommit i t * P.minGen i - x.genPower i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.genLower_nonneg i t)
        (by linarith [(hx.gen_bounds i t).1])
    have t2 : lam.genUpper i t * (x.genPower i t - x.daCommit i t * P.maxGen i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.genUpper_nonneg i t)
        (by linarith [(hx.gen_bounds i t).2])
    have t3 : lam.commitLower i t * (-x.daCommit i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.commitLower_nonneg i t)
        (by linarith [(hx.commit_bounds i t).1])
    have t4 : lam.commitUpper i t * (x.daCommit i t - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.commitUpper_nonneg i t)
        (by linarith [(hx.commit_bounds i t).2])
    have t5 : lam.startup1 i t *
        (P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) -
          x.daStartup i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.startup1_nonneg i t)
        (by linarith [hx.startup_ge i t])
    have t6 : lam.startup2 i t * (-x.daStartup i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.startup2_nonneg i t)
        (by linarith [hx.startup_nonneg i t])
    have t7 : lam.rampDown i t *
        (-prevValue P.initCommit x.daCommit i t * P.rampDown i -
          (x.genPower i t - prevValue P.initGen x.genPower i t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.rampDown_nonneg i t)
        (by linarith [hx.rampDown_ge i t])
    have t8 : lam.rampUp i t *
        ((x.genPower i t - prevValue P.initGen x.genPower i t) -
          x.daCommit i t * P.rampUp i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.rampUp_nonneg i t)
        (by linarith [hx.rampUp_le i t])
    linarith
  have hLineLe :
      (∑ e : Line, ∑ t : Fin horizon,
        (lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) +
          lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e))) ≤ 0 :=
    Finset.sum_nonpos fun e _ ↦ Finset.sum_nonpos fun t _ ↦ hLineTermNonpos e t
  have hVresLe :
      (∑ k : VresUnit, ∑ t : Fin horizon,
        (lam.vresLower k t * (-x.vresPower k t) +
          lam.vresUpper k t * (x.vresPower k t - W k t))) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun t _ ↦ hVresTermNonpos k t
  have hConvLe : (∑ i : ConvUnit, ∑ t : Fin horizon, convUnitLagrangianTerm P x lam i t) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun t _ ↦ hConvTermNonpos i t
  have hLineZero :
      (∑ e : Line, ∑ t : Fin horizon,
        (lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) +
          lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e))) = 0 := by
    linarith
  have hVresZero :
      (∑ k : VresUnit, ∑ t : Fin horizon,
        (lam.vresLower k t * (-x.vresPower k t) +
          lam.vresUpper k t * (x.vresPower k t - W k t))) = 0 := by
    linarith
  have hConvZero :
      (∑ i : ConvUnit, ∑ t : Fin horizon, convUnitLagrangianTerm P x lam i t) = 0 := by
    linarith
  have hLineEach := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ ↦
    Finset.sum_nonpos fun t _ ↦ hLineTermNonpos e t)).mp hLineZero
  have hVresEach := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ ↦
    Finset.sum_nonpos fun t _ ↦ hVresTermNonpos k t)).mp hVresZero
  have hConvEach := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦
    Finset.sum_nonpos fun t _ ↦ hConvTermNonpos i t)).mp hConvZero
  refine ⟨fun e t ↦ ?_, fun e t ↦ ?_, fun k t ↦ ?_, fun k t ↦ ?_,
    fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
    fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_⟩
  · have ht := (Finset.sum_eq_zero_iff_of_nonpos (fun t _ ↦ hLineTermNonpos e t)).mp
      (hLineEach e (Finset.mem_univ e)) t (Finset.mem_univ t)
    have a1 : lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.lineLower_nonneg e t)
        (by linarith [(hx.line_bounds e t).1])
    have a2 : lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.lineUpper_nonneg e t)
        (by linarith [(hx.line_bounds e t).2])
    linarith
  · have ht := (Finset.sum_eq_zero_iff_of_nonpos (fun t _ ↦ hLineTermNonpos e t)).mp
      (hLineEach e (Finset.mem_univ e)) t (Finset.mem_univ t)
    have a1 : lam.lineLower e t * (-P.lineCap e - lineFlow P.toPowerGrid x.daAngle e t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.lineLower_nonneg e t)
        (by linarith [(hx.line_bounds e t).1])
    have a2 : lam.lineUpper e t * (lineFlow P.toPowerGrid x.daAngle e t - P.lineCap e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.lineUpper_nonneg e t)
        (by linarith [(hx.line_bounds e t).2])
    linarith
  · have ht := (Finset.sum_eq_zero_iff_of_nonpos (fun t _ ↦ hVresTermNonpos k t)).mp
      (hVresEach k (Finset.mem_univ k)) t (Finset.mem_univ t)
    have a1 : lam.vresLower k t * (-x.vresPower k t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.vresLower_nonneg k t)
        (by linarith [(hx.vres_bounds k t).1])
    have a2 : lam.vresUpper k t * (x.vresPower k t - W k t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.vresUpper_nonneg k t)
        (by linarith [(hx.vres_bounds k t).2])
    linarith
  · have ht := (Finset.sum_eq_zero_iff_of_nonpos (fun t _ ↦ hVresTermNonpos k t)).mp
      (hVresEach k (Finset.mem_univ k)) t (Finset.mem_univ t)
    have a1 : lam.vresLower k t * (-x.vresPower k t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.vresLower_nonneg k t)
        (by linarith [(hx.vres_bounds k t).1])
    have a2 : lam.vresUpper k t * (x.vresPower k t - W k t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.vresUpper_nonneg k t)
        (by linarith [(hx.vres_bounds k t).2])
    linarith
  all_goals
    have ht := (Finset.sum_eq_zero_iff_of_nonpos (fun t _ ↦ hConvTermNonpos i t)).mp
      (hConvEach i (Finset.mem_univ i)) t (Finset.mem_univ t)
    dsimp only [convUnitLagrangianTerm] at ht
    have t1 : lam.genLower i t * (x.daCommit i t * P.minGen i - x.genPower i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.genLower_nonneg i t)
        (by linarith [(hx.gen_bounds i t).1])
    have t2 : lam.genUpper i t * (x.genPower i t - x.daCommit i t * P.maxGen i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.genUpper_nonneg i t)
        (by linarith [(hx.gen_bounds i t).2])
    have t3 : lam.commitLower i t * (-x.daCommit i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.commitLower_nonneg i t)
        (by linarith [(hx.commit_bounds i t).1])
    have t4 : lam.commitUpper i t * (x.daCommit i t - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.commitUpper_nonneg i t)
        (by linarith [(hx.commit_bounds i t).2])
    have t5 : lam.startup1 i t *
        (P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) -
          x.daStartup i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.startup1_nonneg i t)
        (by linarith [hx.startup_ge i t])
    have t6 : lam.startup2 i t * (-x.daStartup i t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.startup2_nonneg i t)
        (by linarith [hx.startup_nonneg i t])
    have t7 : lam.rampDown i t *
        (-prevValue P.initCommit x.daCommit i t * P.rampDown i -
          (x.genPower i t - prevValue P.initGen x.genPower i t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.rampDown_nonneg i t)
        (by linarith [hx.rampDown_ge i t])
    have t8 : lam.rampUp i t *
        ((x.genPower i t - prevValue P.initGen x.genPower i t) -
          x.daCommit i t * P.rampUp i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hNonneg.rampUp_nonneg i t)
        (by linarith [hx.rampUp_le i t])
    linarith

end WeakDualityAndSufficiency

end Papers.arxiv_2312_03868
