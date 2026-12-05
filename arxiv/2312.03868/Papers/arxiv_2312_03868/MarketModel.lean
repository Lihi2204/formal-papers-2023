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

public import PaperLib.Optimization.StochasticProgramming.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Settlement Day-Ahead and Real-Time Electricity Market Clearing

This module formalizes the two-settlement unit commitment and DC optimal power flow (DCOPF)
electricity market-clearing models from Section II of Dongwei Zhao,
Vladimir Dvorkin, Stefanos Delikaraoglou, Alberto J. Lamadrid L., and Audun Botterud,
"Uncertainty-Informed Renewable Energy Scheduling: A Scalable Bilevel Framework"
(`arXiv:2312.03868v1`), together with the dual variables and discrete-time / network flow
identities used in the KKT and strong-duality reformulation of Section IV:

1. **Grid, parameters, schedules, and duals**: `PowerGrid`, `MarketParams`, `DASchedule`,
   `RTSchedule`, `DADual`, and zero constructors `DASchedule.zero`, `RTSchedule.zero`,
   `DADual.zero`.
2. **Time-stepping and DC power flow**: boundary-aware shifts `prevValue` and `nextValue`,
   summation-by-parts identities `sum_prevValue_mul_identity` and `sum_prevValue_sub_identity`,
   DC flow `lineFlow`, net outflow `netOutflow`, sending-only outflow `outOnlyFlow`,
   skew-symmetry `sum_mul_netOutflow`, and global conservation `sum_netOutflow_eq_zero`.
3. **Market parameter predicates**: `IsPhysicalMarket` and `HasNoArbitrageCosts`.
4. **Day-ahead & real-time markets and system cost**:
   objectives `daCost`, `rtCost`, `systemCost`, total real-time output `rtTotalGen`, net-balance
   feasibility `IsDAFeasible` / `IsRTFeasible`, literal sending-sum feasibility
   `IsDALiteralBalanceFeasible` / `IsRTLiteralBalanceFeasible`, optimality `IsDAOptimal` /
   `IsRTOptimal`, structural bounds, global power conservation, nonnegativity, lower boundedness,
   and the two-bus non-vacuity benchmark `exists_nontrivial_market_schedule`.

## Main declarations

- **Structures & zero constructors**: `PowerGrid`, `MarketParams`, `DASchedule` (`zero`,
  `zero_def`), `RTSchedule` (`zero`, `zero_def`), `DADual` (`zero`, `zero_def`).
- **Time-stepping & DC flow**: `prevValue` (`_def`, `_apply`, `_zero`, `_of_pos`, `_succ`),
  `nextValue` (`_def`, `_apply`, `_of_lt`, `_last`), `sum_prevValue_mul_identity`,
  `sum_prevValue_sub_identity`, `lineFlow` (`_def`, `_apply`, `_zero`), `netOutflow` (`_def`,
  `_apply`, `_zero`), `outOnlyFlow` (`_def`, `_apply`, `_zero`), `sum_mul_netOutflow`,
  `sum_netOutflow_eq_zero`.
- **Market parameter predicates**: `IsPhysicalMarket` (`isPhysicalMarket_def`,
  `isPhysicalMarket_iff`), `HasNoArbitrageCosts` (`hasNoArbitrageCosts_def`,
  `hasNoArbitrageCosts_iff`, `upDispatchCost_nonneg`, `downDispatchCost_le_upDispatchCost`).
- **Day-ahead market**: `daCost` (`_def`, `_apply`, `_zero`), `IsDAFeasible`
  (`isDAFeasible_def`, `isDAFeasible_iff`, `mono_bid`, `sum_gen_add_vres_eq_load`, `daCost_nonneg`),
  `IsDALiteralBalanceFeasible` (`isDALiteralBalanceFeasible_def`, `isDALiteralBalanceFeasible_iff`),
  `IsDAOptimal` (`isDAOptimal_def`, `isDAOptimal_iff`), `bddBelow_daCost_image`.
- **Real-time market & system cost**: `rtTotalGen` (`_def`, `_apply`, `_zero`),
  `rtCost` (`_def`, `_apply`, `_zero`), `IsRTFeasible` (`isRTFeasible_def`, `isRTFeasible_iff`,
  `fastStart_bounds`, `slowStart_eq`, `daCommit_le_rtCommit`, `rtCommit_bounds`,
  `sum_rtTotalGen_add_vres_eq_load`), `IsRTLiteralBalanceFeasible`
  (`isRTLiteralBalanceFeasible_def`, `isRTLiteralBalanceFeasible_iff`), `IsRTOptimal`
  (`isRTOptimal_def`, `isRTOptimal_iff`), `systemCost` (`_def`, `_apply`,
  `systemCost_eq_twoStageObjective`, `systemCost_eq_recourseObjective`), `daCost_add_rtCost_nonneg`,
  `systemCost_nonneg`, `bddBelow_rtCost_image`, `bddBelow_systemCost`,
  `bddBelow_systemCost_bilevel`, `exists_nontrivial_market_schedule`.

## Source correspondence

Corresponds to `main_revision_nocolor.tex` (`arXiv:2312.03868v1`):

- Section II: `\label{prob:DA}` (`\label{eq:dabalance}`--`\label{eq:darp_b}`)
  and `\label{prob:RT}` (`\label{eq:rtbalance}`--`\label{eq:rtw}`).
- Section III & Section IV: expected
  system cost objective in `\label{prob:bilevel_clearing}`, dual variables `DADual`, and KKT
  stationarity `\label{eq:stat}`.

## Formalization Notes

In `\eqref{eq:dabalance}` and `\eqref{eq:rtbalance}`, the printed nodal power balance subtracts
only the sending-end sum `\sum_{m:(n,m)\in\Lambda} (\delta_{n,t}-\delta_{m,t})/x_{n,m}` rather
than the net nodal outflow (sending minus receiving ends), whereas the KKT voltage-angle
stationarity condition `\eqref{eq:statz}` differentiates both sending `(n,m)\in\Lambda` and
receiving `(m,n)\in\Lambda` terms. Both the standard net-outflow formulation
(`IsDAFeasible`, `IsRTFeasible`, which satisfies global power conservation
`IsDAFeasible.sum_gen_add_vres_eq_load`) and the literal sending-sum formulation
(`IsDALiteralBalanceFeasible`, `IsRTLiteralBalanceFeasible`) are provided.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2312_03868

/-! ### 1. Grid, Market Parameters, Schedules, and Dual Variables -/

section Structures

/-- Power transmission network topology and unit-to-bus incidence for two-settlement DCOPF. -/
@[ext]
structure PowerGrid (Bus Line ConvUnit VresUnit : Type*) where
  /-- Sending bus of each transmission line `(n, m) ∈ Λ`. -/
  fromBus : Line → Bus
  /-- Receiving bus of each transmission line `(n, m) ∈ Λ`. -/
  toBus : Line → Bus
  /-- Series reactance `x_{n,m}` of each transmission line. -/
  reactance : Line → ℝ
  /-- Thermal power flow capacity `\overline{F}_{n,m}` of each transmission line. -/
  lineCap : Line → ℝ
  /-- Bus to which each conventional generator `i ∈ \mathcal{I}` is connected. -/
  convBus : ConvUnit → Bus
  /-- Fast-startup (`true`) vs. slow-startup (`false`) indicator for conventional unit `i`. -/
  isFastStart : ConvUnit → Bool
  /-- Bus to which each variable renewable energy source (VRES) `k ∈ \mathcal{K}` is connected. -/
  vresBus : VresUnit → Bus

/-- Cost, capacity, ramping, load, VRES realization, initial-state, and scenario probability
parameters for the two-settlement unit commitment market over `horizon` time slots. -/
@[ext]
structure MarketParams (Bus Line ConvUnit VresUnit Scenario : Type*) (horizon : ℕ) extends
    PowerGrid Bus Line ConvUnit VresUnit where
  /-- Marginal variable generation cost `C_i` of conventional unit `i`. -/
  genCost : ConvUnit → ℝ
  /-- No-load fixed operational cost `C_i^0` of conventional unit `i`. -/
  noLoadCost : ConvUnit → ℝ
  /-- Start-up cost `C_i^{\mathrm{SU}}` of conventional unit `i`. -/
  startupCost : ConvUnit → ℝ
  /-- Value of lost load (load-shedding penalty) `C^{\mathrm{sh}}`. -/
  shedCost : ℝ
  /-- Real-time upward re-dispatch cost `C_i^{\mathrm{U}}` of conventional unit `i`. -/
  upDispatchCost : ConvUnit → ℝ
  /-- Real-time downward re-dispatch cost `C_i^{\mathrm{D}}` of conventional unit `i`. -/
  downDispatchCost : ConvUnit → ℝ
  /-- Day-ahead forecast demand `L_{n,t}` at bus `n` and time `t`. -/
  daLoad : Bus → Fin horizon → ℝ
  /-- Real-time demand realization `L_{n,t,\omega}` at bus `n`, time `t`, and scenario `\omega`. -/
  rtLoad : Bus → Fin horizon → Scenario → ℝ
  /-- Maximum generation capacity `\overline{P}_i` of conventional unit `i`. -/
  maxGen : ConvUnit → ℝ
  /-- Minimum generation capacity `\underline{P}_i` of conventional unit `i`. -/
  minGen : ConvUnit → ℝ
  /-- Upward ramping limit `R_i^{\mathrm{U}}` of conventional unit `i`. -/
  rampUp : ConvUnit → ℝ
  /-- Downward ramping limit `R_i^{\mathrm{D}}` of conventional unit `i`. -/
  rampDown : ConvUnit → ℝ
  /-- Real-time VRES power realization `\widetilde{W}_{k,t,\omega}`. -/
  rtVres : VresUnit → Fin horizon → Scenario → ℝ
  /-- Installed power capacity `\overline{W}_k` of VRES unit `k`. -/
  vresCap : VresUnit → ℝ
  /-- Pre-horizon (`t = 0`) generation output `p_{i,0}^{\mathrm{C}}` of conventional unit `i`. -/
  initGen : ConvUnit → ℝ
  /-- Pre-horizon (`t = 0`) commitment status `u_{i,0}` of conventional unit `i`. -/
  initCommit : ConvUnit → ℝ
  /-- Scenario probability weight `\pi_\omega` for `\omega \in \Omega`. -/
  prob : Scenario → ℝ

/-- Day-ahead market decision variables `\Phi^{\mathrm{DA}}` over `horizon` time slots. -/
@[ext]
structure DASchedule (Bus ConvUnit VresUnit : Type*) (horizon : ℕ) where
  /-- Day-ahead voltage phase angle `\delta_{n,t}^{\mathrm{DA}}`. -/
  daAngle : Bus → Fin horizon → ℝ
  /-- Day-ahead start-up cost `c_{i,t}^{\mathrm{DA}}`. -/
  daStartup : ConvUnit → Fin horizon → ℝ
  /-- Day-ahead scheduled generation `p_{i,t}^{\mathrm{C}}`. -/
  genPower : ConvUnit → Fin horizon → ℝ
  /-- Day-ahead scheduled generation `p_{k,t}^{\mathrm{W}}`. -/
  vresPower : VresUnit → Fin horizon → ℝ
  /-- Day-ahead relaxed commitment status `u_{i,t}^{\mathrm{DA}}`. -/
  daCommit : ConvUnit → Fin horizon → ℝ

/-- Real-time recourse decision variables `\Phi_\omega^{\mathrm{RT}}` for a single scenario
`\omega \in \Omega` over `horizon` time slots. -/
@[ext]
structure RTSchedule (Bus ConvUnit VresUnit : Type*) (horizon : ℕ) where
  /-- Real-time voltage phase angle `\delta_{n,t,\omega}^{\mathrm{RT}}`. -/
  rtAngle : Bus → Fin horizon → ℝ
  /-- Real-time start-up cost `c_{i,t,\omega}^{\mathrm{RT}}`. -/
  rtStartup : ConvUnit → Fin horizon → ℝ
  /-- Real-time load shedding `l_{n,t,\omega}^{\mathrm{sh}}`. -/
  loadShed : Bus → Fin horizon → ℝ
  /-- Real-time VRES curtailment `p_{k,t,\omega}^{\mathrm{W,cr}}`. -/
  vresCurtail : VresUnit → Fin horizon → ℝ
  /-- Real-time upward re-dispatch `r_{i,t,\omega}^{\mathrm{U}}`. -/
  upDispatch : ConvUnit → Fin horizon → ℝ
  /-- Real-time downward re-dispatch `r_{i,t,\omega}^{\mathrm{D}}`. -/
  downDispatch : ConvUnit → Fin horizon → ℝ
  /-- Real-time relaxed commitment status `u_{i,t,\omega}^{\mathrm{RT}}`. -/
  rtCommit : ConvUnit → Fin horizon → ℝ

/-- Dual multipliers `\bm{\lambda}` associated with the day-ahead market-clearing constraints. -/
@[ext]
structure DADual (Bus Line ConvUnit VresUnit : Type*) (horizon : ℕ) where
  /-- Locational marginal price / nodal power balance multiplier `\lambda_{n,t}^b`. -/
  balance : Bus → Fin horizon → ℝ
  /-- Lower transmission capacity multiplier `\underline{\lambda}_{n,m,t}`. -/
  lineLower : Line → Fin horizon → ℝ
  /-- Upper transmission capacity multiplier `\overline{\lambda}_{n,m,t}`. -/
  lineUpper : Line → Fin horizon → ℝ
  /-- Lower VRES dispatch bound multiplier `\underline{\lambda}_{k,t}^{\mathrm{W}}`. -/
  vresLower : VresUnit → Fin horizon → ℝ
  /-- Upper VRES dispatch bound multiplier `\overline{\lambda}_{k,t}^{\mathrm{W}}`. -/
  vresUpper : VresUnit → Fin horizon → ℝ
  /-- Lower conventional generation bound multiplier `\underline{\lambda}_{i,t}^{\mathrm{C}}`. -/
  genLower : ConvUnit → Fin horizon → ℝ
  /-- Upper conventional generation bound multiplier `\overline{\lambda}_{i,t}^{\mathrm{C}}`. -/
  genUpper : ConvUnit → Fin horizon → ℝ
  /-- Lower unit commitment bound multiplier `\underline{\lambda}_{i,t}^{\mathrm{U}}`. -/
  commitLower : ConvUnit → Fin horizon → ℝ
  /-- Upper unit commitment bound multiplier `\overline{\lambda}_{i,t}^{\mathrm{U}}`. -/
  commitUpper : ConvUnit → Fin horizon → ℝ
  /-- Start-up transition inequality multiplier `\lambda_{i,t}^{\mathrm{S}_1}`. -/
  startup1 : ConvUnit → Fin horizon → ℝ
  /-- Start-up nonnegativity multiplier `\lambda_{i,t}^{\mathrm{S}_2}`. -/
  startup2 : ConvUnit → Fin horizon → ℝ
  /-- Downward ramping limit multiplier `\underline{\lambda}_{i,t}^{\mathrm{R}}`. -/
  rampDown : ConvUnit → Fin horizon → ℝ
  /-- Upward ramping limit multiplier `\overline{\lambda}_{i,t}^{\mathrm{R}}`. -/
  rampUp : ConvUnit → Fin horizon → ℝ

namespace DASchedule

variable {Bus ConvUnit VresUnit : Type*} {horizon : ℕ}

/-- Zero day-ahead schedule setting all variables to `0`. -/
def zero : DASchedule Bus ConvUnit VresUnit horizon where
  daAngle := 0; daStartup := 0; genPower := 0; vresPower := 0; daCommit := 0

local notation "ZDA" => (zero : DASchedule Bus ConvUnit VresUnit horizon)

lemma zero_def : ZDA = ⟨0, 0, 0, 0, 0⟩ := rfl
@[simp, grind =] lemma zero_daAngle : DASchedule.daAngle ZDA = 0 := rfl
@[simp, grind =] lemma zero_daStartup : DASchedule.daStartup ZDA = 0 := rfl
@[simp, grind =] lemma zero_genPower : DASchedule.genPower ZDA = 0 := rfl
@[simp, grind =] lemma zero_vresPower : DASchedule.vresPower ZDA = 0 := rfl
@[simp, grind =] lemma zero_daCommit : DASchedule.daCommit ZDA = 0 := rfl

end DASchedule

namespace RTSchedule

variable {Bus ConvUnit VresUnit : Type*} {horizon : ℕ}

/-- Zero real-time schedule setting all variables to `0`. -/
def zero : RTSchedule Bus ConvUnit VresUnit horizon where
  rtAngle := 0; rtStartup := 0; loadShed := 0; vresCurtail := 0
  upDispatch := 0; downDispatch := 0; rtCommit := 0

local notation "ZRT" => (zero : RTSchedule Bus ConvUnit VresUnit horizon)

lemma zero_def : ZRT = ⟨0, 0, 0, 0, 0, 0, 0⟩ := rfl
@[simp, grind =] lemma zero_rtAngle : RTSchedule.rtAngle ZRT = 0 := rfl
@[simp, grind =] lemma zero_rtStartup : RTSchedule.rtStartup ZRT = 0 := rfl
@[simp, grind =] lemma zero_loadShed : RTSchedule.loadShed ZRT = 0 := rfl
@[simp, grind =] lemma zero_vresCurtail : RTSchedule.vresCurtail ZRT = 0 := rfl
@[simp, grind =] lemma zero_upDispatch : RTSchedule.upDispatch ZRT = 0 := rfl
@[simp, grind =] lemma zero_downDispatch : RTSchedule.downDispatch ZRT = 0 := rfl
@[simp, grind =] lemma zero_rtCommit : RTSchedule.rtCommit ZRT = 0 := rfl

end RTSchedule

namespace DADual

variable {Bus Line ConvUnit VresUnit : Type*} {horizon : ℕ}

/-- Zero day-ahead dual vector setting all multipliers to `0`. -/
def zero : DADual Bus Line ConvUnit VresUnit horizon where
  balance := 0; lineLower := 0; lineUpper := 0; vresLower := 0; vresUpper := 0
  genLower := 0; genUpper := 0; commitLower := 0; commitUpper := 0
  startup1 := 0; startup2 := 0; rampDown := 0; rampUp := 0

local notation "ZDual" => (zero : DADual Bus Line ConvUnit VresUnit horizon)

lemma zero_def : ZDual = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
@[simp, grind =] lemma zero_balance : DADual.balance ZDual = 0 := rfl
@[simp, grind =] lemma zero_lineLower : DADual.lineLower ZDual = 0 := rfl
@[simp, grind =] lemma zero_lineUpper : DADual.lineUpper ZDual = 0 := rfl
@[simp, grind =] lemma zero_vresLower : DADual.vresLower ZDual = 0 := rfl
@[simp, grind =] lemma zero_vresUpper : DADual.vresUpper ZDual = 0 := rfl
@[simp, grind =] lemma zero_genLower : DADual.genLower ZDual = 0 := rfl
@[simp, grind =] lemma zero_genUpper : DADual.genUpper ZDual = 0 := rfl
@[simp, grind =] lemma zero_commitLower : DADual.commitLower ZDual = 0 := rfl
@[simp, grind =] lemma zero_commitUpper : DADual.commitUpper ZDual = 0 := rfl
@[simp, grind =] lemma zero_startup1 : DADual.startup1 ZDual = 0 := rfl
@[simp, grind =] lemma zero_startup2 : DADual.startup2 ZDual = 0 := rfl
@[simp, grind =] lemma zero_rampDown : DADual.rampDown ZDual = 0 := rfl
@[simp, grind =] lemma zero_rampUp : DADual.rampUp ZDual = 0 := rfl

end DADual

end Structures

/-! ### 2. Time-Stepping Operators and DC Power Flow -/

section TimeAndFlow

section Shifts

variable {α : Type*} {horizon : ℕ}

/-- Backward time-shift value `f_{a, t-1}` on `Fin horizon`, returning `init a` when `t.val = 0`. -/
def prevValue (init : α → ℝ) (f : α → Fin horizon → ℝ) (a : α) (t : Fin horizon) : ℝ :=
  if h : 0 < t.val then f a ⟨t.val - 1, by omega⟩ else init a

lemma prevValue_def (init : α → ℝ) (f : α → Fin horizon → ℝ) (a : α) (t : Fin horizon) :
    prevValue init f a t = if h : 0 < t.val then f a ⟨t.val - 1, by omega⟩ else init a := rfl
@[simp, grind =] lemma prevValue_apply (init : α → ℝ) (f : α → Fin horizon → ℝ)
    (a : α) (t : Fin horizon) :
    prevValue init f a t = if h : 0 < t.val then f a ⟨t.val - 1, by omega⟩ else init a := rfl

/-- At `t.val = 0`, `prevValue init f a t` evaluates to `init a`. -/
lemma prevValue_zero (init : α → ℝ) (f : α → Fin horizon → ℝ) (a : α)
    {t : Fin horizon} (ht : t.val = 0) : prevValue init f a t = init a := by
  rw [prevValue_apply]
  split_ifs with h
  · omega
  · rfl

/-- At `0 < t.val`, `prevValue init f a t` evaluates to `f a ⟨t.val - 1, _⟩`. -/
lemma prevValue_of_pos (init : α → ℝ) (f : α → Fin horizon → ℝ) (a : α)
    {t : Fin horizon} (ht : 0 < t.val) : prevValue init f a t = f a ⟨t.val - 1, by omega⟩ := by
  rw [prevValue_apply]; split_ifs; rfl

/-- At `k.succ : Fin (n + 1)`, `prevValue init f a k.succ` equals `f a k.castSucc`. -/
lemma prevValue_succ {n : ℕ} (init : α → ℝ) (f : α → Fin (n + 1) → ℝ)
    (a : α) (k : Fin n) : prevValue init f a k.succ = f a k.castSucc := by
  rw [prevValue_apply]; split_ifs with h
  · exact congrArg (f a) (Fin.ext (by simp))
  · exact False.elim (h (Nat.succ_pos k.val))

/-- Forward time-shift value `f_{a, t+1}` on `Fin horizon`, returning `0` at the terminal slot. -/
def nextValue (f : α → Fin horizon → ℝ) (a : α) (t : Fin horizon) : ℝ :=
  if h : t.val + 1 < horizon then f a ⟨t.val + 1, h⟩ else 0

lemma nextValue_def (f : α → Fin horizon → ℝ) (a : α) (t : Fin horizon) :
    nextValue f a t = if h : t.val + 1 < horizon then f a ⟨t.val + 1, h⟩ else 0 := rfl
@[simp, grind =] lemma nextValue_apply (f : α → Fin horizon → ℝ) (a : α) (t : Fin horizon) :
    nextValue f a t = if h : t.val + 1 < horizon then f a ⟨t.val + 1, h⟩ else 0 := rfl

/-- At `k.castSucc : Fin (n + 1)`, `nextValue f a k.castSucc` equals `f a k.succ`. -/
lemma nextValue_of_lt {n : ℕ} (f : α → Fin (n + 1) → ℝ) (a : α) (k : Fin n) :
    nextValue f a k.castSucc = f a k.succ := by
  rw [nextValue_apply]; split_ifs with h
  · exact congrArg (f a) (Fin.ext (by simp))
  · exact False.elim (h (Nat.succ_lt_succ k.isLt))

/-- At the terminal slot `Fin.last n`, `nextValue f a (Fin.last n)` vanishes. -/
lemma nextValue_last {n : ℕ} (f : α → Fin (n + 1) → ℝ) (a : α) :
    nextValue f a (Fin.last n) = 0 := by
  rw [nextValue_apply]
  split_ifs with h
  · simp at h
  · rfl

/-- Adjoint index-shift identity for `prevValue` and `nextValue` over `Fin horizon`. -/
theorem sum_prevValue_mul_identity (init : α → ℝ) (f g : α → Fin horizon → ℝ) (a : α) :
    ∑ t : Fin horizon, g a t * prevValue init f a t =
      (∑ t : Fin horizon, nextValue g a t * f a t) +
        ∑ t : Fin horizon, if t.val = 0 then g a t * init a else 0 := by
  cases horizon with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ, prevValue_zero init f a (by simp)]
    have hLhs : ∑ i : Fin n, g a i.succ * prevValue init f a i.succ =
        ∑ i : Fin n, g a i.succ * f a i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by rw [prevValue_succ]
    rw [hLhs, Fin.sum_univ_castSucc, nextValue_last, zero_mul, add_zero]
    have hRhs1 : ∑ i : Fin n, nextValue g a i.castSucc * f a i.castSucc =
        ∑ i : Fin n, g a i.succ * f a i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by rw [nextValue_of_lt]
    have hRhs2 : (∑ t : Fin (n + 1), if t.val = 0 then g a t * init a else 0) =
        g a 0 * init a := by rw [Fin.sum_univ_succ]; simp
    rw [hRhs1, hRhs2]; ring

/-- Summation-by-parts identity shifting first-order time differences `f a t - prevValue init f a t`
onto dual differences `g a t - nextValue g a t` plus the initial-state boundary term. -/
theorem sum_prevValue_sub_identity (init : α → ℝ) (f g : α → Fin horizon → ℝ) (a : α) :
    ∑ t : Fin horizon, g a t * (f a t - prevValue init f a t) =
      (∑ t : Fin horizon, (g a t - nextValue g a t) * f a t) -
        ∑ t : Fin horizon, if t.val = 0 then g a t * init a else 0 := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [sum_prevValue_mul_identity init f g a]; ring

end Shifts

section Flows

variable {Bus Line ConvUnit VresUnit : Type*} {horizon : ℕ}
  (G : PowerGrid Bus Line ConvUnit VresUnit)

/-- DC power flow `(\theta_{\mathrm{from}(e), t} - \theta_{\mathrm{to}(e), t}) / x_e`. -/
noncomputable def lineFlow (θ : Bus → Fin horizon → ℝ) (e : Line) (t : Fin horizon) : ℝ :=
  (θ (G.fromBus e) t - θ (G.toBus e) t) / G.reactance e

lemma lineFlow_def (θ : Bus → Fin horizon → ℝ) (e : Line) (t : Fin horizon) :
    lineFlow G θ e t = (θ (G.fromBus e) t - θ (G.toBus e) t) / G.reactance e := rfl
@[simp, grind =] lemma lineFlow_apply (θ : Bus → Fin horizon → ℝ) (e : Line) (t : Fin horizon) :
    lineFlow G θ e t = (θ (G.fromBus e) t - θ (G.toBus e) t) / G.reactance e := rfl

/-- Zero voltage angles induce zero DC line flow on every line. -/
lemma lineFlow_zero (e : Line) (t : Fin horizon) :
    lineFlow G (0 : Bus → Fin horizon → ℝ) e t = 0 := by simp [lineFlow_apply]

/-- Net DC power outflow from bus `n` at time `t` (sending minus receiving line flows). -/
noncomputable def netOutflow [Fintype Line] [DecidableEq Bus]
    (θ : Bus → Fin horizon → ℝ) (n : Bus) (t : Fin horizon) : ℝ :=
  (∑ e : Line, if G.fromBus e = n then lineFlow G θ e t else 0) -
    (∑ e : Line, if G.toBus e = n then lineFlow G θ e t else 0)

lemma netOutflow_def [Fintype Line] [DecidableEq Bus]
    (θ : Bus → Fin horizon → ℝ) (n : Bus) (t : Fin horizon) :
    netOutflow G θ n t = (∑ e : Line, if G.fromBus e = n then lineFlow G θ e t else 0) -
      (∑ e : Line, if G.toBus e = n then lineFlow G θ e t else 0) := rfl
@[simp, grind =] lemma netOutflow_apply [Fintype Line] [DecidableEq Bus]
    (θ : Bus → Fin horizon → ℝ) (n : Bus) (t : Fin horizon) :
    netOutflow G θ n t = (∑ e : Line, if G.fromBus e = n then lineFlow G θ e t else 0) -
      (∑ e : Line, if G.toBus e = n then lineFlow G θ e t else 0) := rfl

/-- Zero voltage angles induce zero net outflow at every bus. -/
lemma netOutflow_zero [Fintype Line] [DecidableEq Bus]
    (n : Bus) (t : Fin horizon) : netOutflow G (0 : Bus → Fin horizon → ℝ) n t = 0 := by
  simp [netOutflow_apply]

/-- Sending-end-only DC outflow `\sum_{e : \mathrm{from}(e) = n} f_{e,t}` from bus `n`. -/
noncomputable def outOnlyFlow [Fintype Line] [DecidableEq Bus]
    (θ : Bus → Fin horizon → ℝ) (n : Bus) (t : Fin horizon) : ℝ :=
  ∑ e : Line, if G.fromBus e = n then lineFlow G θ e t else 0

lemma outOnlyFlow_def [Fintype Line] [DecidableEq Bus]
    (θ : Bus → Fin horizon → ℝ) (n : Bus) (t : Fin horizon) :
    outOnlyFlow G θ n t = ∑ e : Line, if G.fromBus e = n then lineFlow G θ e t else 0 := rfl
@[simp, grind =] lemma outOnlyFlow_apply [Fintype Line] [DecidableEq Bus]
    (θ : Bus → Fin horizon → ℝ) (n : Bus) (t : Fin horizon) :
    outOnlyFlow G θ n t = ∑ e : Line, if G.fromBus e = n then lineFlow G θ e t else 0 := rfl

/-- Zero voltage angles induce zero sending-only outflow at every bus. -/
lemma outOnlyFlow_zero [Fintype Line] [DecidableEq Bus]
    (n : Bus) (t : Fin horizon) : outOnlyFlow G (0 : Bus → Fin horizon → ℝ) n t = 0 := by
  simp [outOnlyFlow_apply]

/-- Node-to-branch incidence adjoint identity: weighting nodal net outflows by bus potentials
`\mu_n` equals weighting branch flows by `\mu_{\mathrm{from}(e)} - \mu_{\mathrm{to}(e)}`. -/
theorem sum_mul_netOutflow [Fintype Bus] [Fintype Line] [DecidableEq Bus]
    (μ : Bus → ℝ) (θ : Bus → Fin horizon → ℝ) (t : Fin horizon) :
    ∑ n : Bus, μ n * netOutflow G θ n t =
      ∑ e : Line, (μ (G.fromBus e) - μ (G.toBus e)) * lineFlow G θ e t := by
  have hInc : ∀ proj : Line → Bus,
      (∑ n : Bus, μ n * ∑ e : Line, if proj e = n then lineFlow G θ e t else 0) =
        ∑ e : Line, μ (proj e) * lineFlow G θ e t := fun proj ↦ by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by simp
  simp_rw [netOutflow_apply, mul_sub, Finset.sum_sub_distrib, hInc G.fromBus, hInc G.toBus,
    sub_mul]
  rw [← Finset.sum_sub_distrib]

/-- Global flow conservation across the transmission network: nodal net outflows sum to `0`. -/
theorem sum_netOutflow_eq_zero [Fintype Bus] [Fintype Line] [DecidableEq Bus]
    (θ : Bus → Fin horizon → ℝ) (t : Fin horizon) : ∑ n : Bus, netOutflow G θ n t = 0 := by
  simpa using sum_mul_netOutflow G (fun _ ↦ (1 : ℝ)) θ t

end Flows

end TimeAndFlow

/-! ### 3. Physical Market and No-Arbitrage Cost Assumptions -/

section MarketPredicates

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
  (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)

/-- Physical parameter regularity predicate for a two-settlement electricity market. -/
structure IsPhysicalMarket [Fintype Scenario] : Prop where
  /-- Strictly positive line reactances. -/
  reactance_pos : ∀ e : Line, 0 < P.reactance e
  /-- Nonnegative transmission capacities. -/
  lineCap_nonneg : ∀ e : Line, 0 ≤ P.lineCap e
  /-- Nonnegative minimum conventional generation limits. -/
  minGen_nonneg : ∀ i : ConvUnit, 0 ≤ P.minGen i
  /-- Conventional minimum limits do not exceed maximum limits. -/
  minGen_le_maxGen : ∀ i : ConvUnit, P.minGen i ≤ P.maxGen i
  /-- Nonnegative upward ramping limits. -/
  rampUp_nonneg : ∀ i : ConvUnit, 0 ≤ P.rampUp i
  /-- Nonnegative downward ramping limits. -/
  rampDown_nonneg : ∀ i : ConvUnit, 0 ≤ P.rampDown i
  /-- Nonnegative installed VRES capacities. -/
  vresCap_nonneg : ∀ k : VresUnit, 0 ≤ P.vresCap k
  /-- Nonnegative real-time VRES realizations. -/
  rtVres_nonneg : ∀ (k : VresUnit) (t : Fin horizon) (ω : Scenario), 0 ≤ P.rtVres k t ω
  /-- Real-time VRES realizations bounded by installed capacity. -/
  rtVres_le_cap : ∀ (k : VresUnit) (t : Fin horizon) (ω : Scenario), P.rtVres k t ω ≤ P.vresCap k
  /-- Nonnegative day-ahead demand forecasts. -/
  daLoad_nonneg : ∀ (n : Bus) (t : Fin horizon), 0 ≤ P.daLoad n t
  /-- Nonnegative real-time demand realizations. -/
  rtLoad_nonneg : ∀ (n : Bus) (t : Fin horizon) (ω : Scenario), 0 ≤ P.rtLoad n t ω
  /-- Pre-horizon commitment status in `[0, 1]`. -/
  initCommit_bounds : ∀ i : ConvUnit, 0 ≤ P.initCommit i ∧ P.initCommit i ≤ 1
  /-- Pre-horizon generation output within initial commitment limits. -/
  initGen_bounds : ∀ i : ConvUnit,
    P.initCommit i * P.minGen i ≤ P.initGen i ∧ P.initGen i ≤ P.initCommit i * P.maxGen i
  /-- Normalized scenario probability weights. -/
  prob_weights : Optimization.IsProbWeights P.prob

@[simp, grind =] lemma isPhysicalMarket_iff [Fintype Scenario]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} :
    IsPhysicalMarket P ↔
      ((∀ e, 0 < P.reactance e) ∧ (∀ e, 0 ≤ P.lineCap e) ∧ (∀ i, 0 ≤ P.minGen i) ∧
        (∀ i, P.minGen i ≤ P.maxGen i) ∧ (∀ i, 0 ≤ P.rampUp i) ∧ (∀ i, 0 ≤ P.rampDown i) ∧
        (∀ k, 0 ≤ P.vresCap k) ∧ (∀ k t ω, 0 ≤ P.rtVres k t ω) ∧
        (∀ k t ω, P.rtVres k t ω ≤ P.vresCap k) ∧ (∀ n t, 0 ≤ P.daLoad n t) ∧
        (∀ n t ω, 0 ≤ P.rtLoad n t ω) ∧ (∀ i, 0 ≤ P.initCommit i ∧ P.initCommit i ≤ 1) ∧
        (∀ i, P.initCommit i * P.minGen i ≤ P.initGen i ∧
          P.initGen i ≤ P.initCommit i * P.maxGen i) ∧ Optimization.IsProbWeights P.prob) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

lemma isPhysicalMarket_def [Fintype Scenario] :
    IsPhysicalMarket P =
      ((∀ e, 0 < P.reactance e) ∧ (∀ e, 0 ≤ P.lineCap e) ∧ (∀ i, 0 ≤ P.minGen i) ∧
        (∀ i, P.minGen i ≤ P.maxGen i) ∧ (∀ i, 0 ≤ P.rampUp i) ∧ (∀ i, 0 ≤ P.rampDown i) ∧
        (∀ k, 0 ≤ P.vresCap k) ∧ (∀ k t ω, 0 ≤ P.rtVres k t ω) ∧
        (∀ k t ω, P.rtVres k t ω ≤ P.vresCap k) ∧ (∀ n t, 0 ≤ P.daLoad n t) ∧
        (∀ n t ω, 0 ≤ P.rtLoad n t ω) ∧ (∀ i, 0 ≤ P.initCommit i ∧ P.initCommit i ≤ 1) ∧
        (∀ i, P.initCommit i * P.minGen i ≤ P.initGen i ∧
          P.initGen i ≤ P.initCommit i * P.maxGen i) ∧ Optimization.IsProbWeights P.prob) :=
  propext isPhysicalMarket_iff

/-- No-arbitrage and nonnegativity condition on two-settlement market cost parameters: all
operational, start-up, and load-shedding costs are nonnegative, and `0 \le C_i^{\mathrm{D}} \le
C_i \le C_i^{\mathrm{U}}`. -/
structure HasNoArbitrageCosts : Prop where
  /-- Nonnegative marginal generation cost. -/
  genCost_nonneg : ∀ i : ConvUnit, 0 ≤ P.genCost i
  /-- Nonnegative no-load cost. -/
  noLoadCost_nonneg : ∀ i : ConvUnit, 0 ≤ P.noLoadCost i
  /-- Nonnegative start-up cost. -/
  startupCost_nonneg : ∀ i : ConvUnit, 0 ≤ P.startupCost i
  /-- Nonnegative value of lost load. -/
  shedCost_nonneg : 0 ≤ P.shedCost
  /-- Nonnegative downward re-dispatch cost. -/
  downDispatchCost_nonneg : ∀ i : ConvUnit, 0 ≤ P.downDispatchCost i
  /-- Downward re-dispatch cost does not exceed day-ahead marginal generation cost. -/
  downDispatchCost_le_genCost : ∀ i : ConvUnit, P.downDispatchCost i ≤ P.genCost i
  /-- Day-ahead marginal generation cost does not exceed upward re-dispatch cost. -/
  genCost_le_upDispatchCost : ∀ i : ConvUnit, P.genCost i ≤ P.upDispatchCost i

@[simp, grind =] lemma hasNoArbitrageCosts_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} :
    HasNoArbitrageCosts P ↔
      ((∀ i, 0 ≤ P.genCost i) ∧ (∀ i, 0 ≤ P.noLoadCost i) ∧ (∀ i, 0 ≤ P.startupCost i) ∧
        0 ≤ P.shedCost ∧ (∀ i, 0 ≤ P.downDispatchCost i) ∧
        (∀ i, P.downDispatchCost i ≤ P.genCost i) ∧ (∀ i, P.genCost i ≤ P.upDispatchCost i)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

lemma hasNoArbitrageCosts_def :
    HasNoArbitrageCosts P =
      ((∀ i, 0 ≤ P.genCost i) ∧ (∀ i, 0 ≤ P.noLoadCost i) ∧ (∀ i, 0 ≤ P.startupCost i) ∧
        0 ≤ P.shedCost ∧ (∀ i, 0 ≤ P.downDispatchCost i) ∧
        (∀ i, P.downDispatchCost i ≤ P.genCost i) ∧ (∀ i, P.genCost i ≤ P.upDispatchCost i)) :=
  propext hasNoArbitrageCosts_iff

/-- Upward re-dispatch cost is nonnegative under no-arbitrage costs. -/
theorem HasNoArbitrageCosts.upDispatchCost_nonneg
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    (h : HasNoArbitrageCosts P) (i : ConvUnit) : 0 ≤ P.upDispatchCost i :=
  (h.genCost_nonneg i).trans (h.genCost_le_upDispatchCost i)

/-- Downward re-dispatch cost does not exceed upward re-dispatch cost. -/
theorem HasNoArbitrageCosts.downDispatchCost_le_upDispatchCost
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    (h : HasNoArbitrageCosts P) (i : ConvUnit) : P.downDispatchCost i ≤ P.upDispatchCost i :=
  (h.downDispatchCost_le_genCost i).trans (h.genCost_le_upDispatchCost i)

end MarketPredicates

/-! ### 4. Day-Ahead Market Clearing -/

section DayAheadMarket

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}
  (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)

section DACost

variable [Fintype ConvUnit]

/-- Day-ahead dispatch cost `f^{\mathrm{DA}}(\Phi^{\mathrm{DA}})`. -/
noncomputable def daCost (x : DASchedule Bus ConvUnit VresUnit horizon) : ℝ :=
  ∑ i : ConvUnit, ∑ t : Fin horizon,
    (P.genCost i * x.genPower i t + x.daCommit i t * P.noLoadCost i + x.daStartup i t)

lemma daCost_def (x : DASchedule Bus ConvUnit VresUnit horizon) :
    daCost P x = ∑ i : ConvUnit, ∑ t : Fin horizon,
      (P.genCost i * x.genPower i t + x.daCommit i t * P.noLoadCost i + x.daStartup i t) := rfl
@[simp, grind =] lemma daCost_apply (x : DASchedule Bus ConvUnit VresUnit horizon) :
    daCost P x = ∑ i : ConvUnit, ∑ t : Fin horizon,
      (P.genCost i * x.genPower i t + x.daCommit i t * P.noLoadCost i + x.daStartup i t) := rfl

/-- The zero day-ahead schedule has zero cost. -/
lemma daCost_zero : daCost P DASchedule.zero = 0 := by simp [daCost_apply]

end DACost

section DAFeasible

variable [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- Day-ahead feasibility predicate `\Phi^{\mathrm{DA}} \in \mathcal{X}^{\mathrm{DA}}(\bm{W})`
parameterized by VRES quantity bid `W`, using net nodal DC outflow `netOutflow`. -/
structure IsDAFeasible (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) : Prop where
  /-- Day-ahead nodal power balance at bus `n` and time `t`. -/
  balance : ∀ (n : Bus) (t : Fin horizon),
    (∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
      (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
      P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t = 0
  /-- Day-ahead transmission capacity limits on line `e` at time `t`. -/
  line_bounds : ∀ (e : Line) (t : Fin horizon),
    -P.lineCap e ≤ lineFlow P.toPowerGrid x.daAngle e t ∧
      lineFlow P.toPowerGrid x.daAngle e t ≤ P.lineCap e
  /-- Day-ahead VRES dispatch bounds `0 \le p_{k,t}^{\mathrm{W}} \le W_{k,t}`. -/
  vres_bounds : ∀ (k : VresUnit) (t : Fin horizon), 0 ≤ x.vresPower k t ∧ x.vresPower k t ≤ W k t
  /-- Day-ahead conventional unit generation bounds coupled to commitment status. -/
  gen_bounds : ∀ (i : ConvUnit) (t : Fin horizon),
    x.daCommit i t * P.minGen i ≤ x.genPower i t ∧ x.genPower i t ≤ x.daCommit i t * P.maxGen i
  /-- Day-ahead relaxed unit commitment bounds `0 \le u_{i,t}^{\mathrm{DA}} \le 1`. -/
  commit_bounds : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ x.daCommit i t ∧ x.daCommit i t ≤ 1
  /-- Day-ahead start-up cost transition inequality. -/
  startup_ge : ∀ (i : ConvUnit) (t : Fin horizon),
    P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ≤ x.daStartup i t
  /-- Nonnegativity of day-ahead start-up cost `c_{i,t}^{\mathrm{DA}}`. -/
  startup_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ x.daStartup i t
  /-- Day-ahead downward ramping inequality. -/
  rampDown_ge : ∀ (i : ConvUnit) (t : Fin horizon),
    -prevValue P.initCommit x.daCommit i t * P.rampDown i ≤
      x.genPower i t - prevValue P.initGen x.genPower i t
  /-- Day-ahead upward ramping inequality. -/
  rampUp_le : ∀ (i : ConvUnit) (t : Fin horizon),
    x.genPower i t - prevValue P.initGen x.genPower i t ≤ x.daCommit i t * P.rampUp i

@[simp, grind =] lemma isDAFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ} {x : DASchedule Bus ConvUnit VresUnit horizon} :
    IsDAFeasible P W x ↔
      ((∀ n t, (∑ i, if P.convBus i = n then x.genPower i t else 0) +
        (∑ k, if P.vresBus k = n then x.vresPower k t else 0) -
        P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t = 0) ∧
        (∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid x.daAngle e t ∧
          lineFlow P.toPowerGrid x.daAngle e t ≤ P.lineCap e) ∧
        (∀ k t, 0 ≤ x.vresPower k t ∧ x.vresPower k t ≤ W k t) ∧
        (∀ i t, x.daCommit i t * P.minGen i ≤ x.genPower i t ∧
          x.genPower i t ≤ x.daCommit i t * P.maxGen i) ∧
        (∀ i t, 0 ≤ x.daCommit i t ∧ x.daCommit i t ≤ 1) ∧ (∀ i t, 0 ≤ x.daStartup i t) ∧
        (∀ i t, P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ≤
          x.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit x.daCommit i t * P.rampDown i ≤
          x.genPower i t - prevValue P.initGen x.genPower i t) ∧
        (∀ i t, x.genPower i t - prevValue P.initGen x.genPower i t ≤
          x.daCommit i t * P.rampUp i)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.7, h.6, h.8, h.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h7, h6, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

lemma isDAFeasible_def (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) :
    IsDAFeasible P W x =
      ((∀ n t, (∑ i, if P.convBus i = n then x.genPower i t else 0) +
        (∑ k, if P.vresBus k = n then x.vresPower k t else 0) -
        P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t = 0) ∧
        (∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid x.daAngle e t ∧
          lineFlow P.toPowerGrid x.daAngle e t ≤ P.lineCap e) ∧
        (∀ k t, 0 ≤ x.vresPower k t ∧ x.vresPower k t ≤ W k t) ∧
        (∀ i t, x.daCommit i t * P.minGen i ≤ x.genPower i t ∧
          x.genPower i t ≤ x.daCommit i t * P.maxGen i) ∧
        (∀ i t, 0 ≤ x.daCommit i t ∧ x.daCommit i t ≤ 1) ∧ (∀ i t, 0 ≤ x.daStartup i t) ∧
        (∀ i t, P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ≤
          x.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit x.daCommit i t * P.rampDown i ≤
          x.genPower i t - prevValue P.initGen x.genPower i t) ∧
        (∀ i t, x.genPower i t - prevValue P.initGen x.genPower i t ≤
          x.daCommit i t * P.rampUp i)) :=
  propext isDAFeasible_iff

/-- Literal day-ahead feasibility predicate using sending-end-only outflow `outOnlyFlow`. -/
structure IsDALiteralBalanceFeasible (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) : Prop where
  /-- Literal day-ahead nodal power balance using `outOnlyFlow`. -/
  balance : ∀ (n : Bus) (t : Fin horizon),
    (∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
      (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
      P.daLoad n t - outOnlyFlow P.toPowerGrid x.daAngle n t = 0
  /-- Literal day-ahead transmission capacity limits. -/
  line_bounds : ∀ (e : Line) (t : Fin horizon),
    -P.lineCap e ≤ lineFlow P.toPowerGrid x.daAngle e t ∧
      lineFlow P.toPowerGrid x.daAngle e t ≤ P.lineCap e
  /-- Literal day-ahead VRES dispatch bounds. -/
  vres_bounds : ∀ (k : VresUnit) (t : Fin horizon), 0 ≤ x.vresPower k t ∧ x.vresPower k t ≤ W k t
  /-- Literal day-ahead conventional unit generation bounds. -/
  gen_bounds : ∀ (i : ConvUnit) (t : Fin horizon),
    x.daCommit i t * P.minGen i ≤ x.genPower i t ∧ x.genPower i t ≤ x.daCommit i t * P.maxGen i
  /-- Literal day-ahead relaxed unit commitment bounds. -/
  commit_bounds : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ x.daCommit i t ∧ x.daCommit i t ≤ 1
  /-- Literal day-ahead start-up cost transition inequality. -/
  startup_ge : ∀ (i : ConvUnit) (t : Fin horizon),
    P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ≤ x.daStartup i t
  /-- Literal day-ahead start-up cost nonnegativity. -/
  startup_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ x.daStartup i t
  /-- Literal day-ahead downward ramping inequality. -/
  rampDown_ge : ∀ (i : ConvUnit) (t : Fin horizon),
    -prevValue P.initCommit x.daCommit i t * P.rampDown i ≤
      x.genPower i t - prevValue P.initGen x.genPower i t
  /-- Literal day-ahead upward ramping inequality. -/
  rampUp_le : ∀ (i : ConvUnit) (t : Fin horizon),
    x.genPower i t - prevValue P.initGen x.genPower i t ≤ x.daCommit i t * P.rampUp i

@[simp, grind =] lemma isDALiteralBalanceFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ} {x : DASchedule Bus ConvUnit VresUnit horizon} :
    IsDALiteralBalanceFeasible P W x ↔
      ((∀ n t, (∑ i, if P.convBus i = n then x.genPower i t else 0) +
        (∑ k, if P.vresBus k = n then x.vresPower k t else 0) -
        P.daLoad n t - outOnlyFlow P.toPowerGrid x.daAngle n t = 0) ∧
        (∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid x.daAngle e t ∧
          lineFlow P.toPowerGrid x.daAngle e t ≤ P.lineCap e) ∧
        (∀ k t, 0 ≤ x.vresPower k t ∧ x.vresPower k t ≤ W k t) ∧
        (∀ i t, x.daCommit i t * P.minGen i ≤ x.genPower i t ∧
          x.genPower i t ≤ x.daCommit i t * P.maxGen i) ∧
        (∀ i t, 0 ≤ x.daCommit i t ∧ x.daCommit i t ≤ 1) ∧ (∀ i t, 0 ≤ x.daStartup i t) ∧
        (∀ i t, P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ≤
          x.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit x.daCommit i t * P.rampDown i ≤
          x.genPower i t - prevValue P.initGen x.genPower i t) ∧
        (∀ i t, x.genPower i t - prevValue P.initGen x.genPower i t ≤
          x.daCommit i t * P.rampUp i)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.7, h.6, h.8, h.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h7, h6, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

lemma isDALiteralBalanceFeasible_def (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) :
    IsDALiteralBalanceFeasible P W x =
      ((∀ n t, (∑ i, if P.convBus i = n then x.genPower i t else 0) +
        (∑ k, if P.vresBus k = n then x.vresPower k t else 0) -
        P.daLoad n t - outOnlyFlow P.toPowerGrid x.daAngle n t = 0) ∧
        (∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid x.daAngle e t ∧
          lineFlow P.toPowerGrid x.daAngle e t ≤ P.lineCap e) ∧
        (∀ k t, 0 ≤ x.vresPower k t ∧ x.vresPower k t ≤ W k t) ∧
        (∀ i t, x.daCommit i t * P.minGen i ≤ x.genPower i t ∧
          x.genPower i t ≤ x.daCommit i t * P.maxGen i) ∧
        (∀ i t, 0 ≤ x.daCommit i t ∧ x.daCommit i t ≤ 1) ∧ (∀ i t, 0 ≤ x.daStartup i t) ∧
        (∀ i t, P.startupCost i * (x.daCommit i t - prevValue P.initCommit x.daCommit i t) ≤
          x.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit x.daCommit i t * P.rampDown i ≤
          x.genPower i t - prevValue P.initGen x.genPower i t) ∧
        (∀ i t, x.genPower i t - prevValue P.initGen x.genPower i t ≤
          x.daCommit i t * P.rampUp i)) :=
  propext isDALiteralBalanceFeasible_iff

/-- Day-ahead market optimality predicate: `x` is day-ahead feasible under VRES offer `W` and
minimizes `daCost P` over `{x' | IsDAFeasible P W x'}`. -/
def IsDAOptimal (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsDAFeasible P W x ∧ IsMinOn (daCost P) {x' | IsDAFeasible P W x'} x

lemma isDAOptimal_def (W : VresUnit → Fin horizon → ℝ)
    (x : DASchedule Bus ConvUnit VresUnit horizon) :
    IsDAOptimal P W x =
      (IsDAFeasible P W x ∧ IsMinOn (daCost P) {x' | IsDAFeasible P W x'} x) := rfl
@[simp, grind =] lemma isDAOptimal_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ} {x : DASchedule Bus ConvUnit VresUnit horizon} :
    IsDAOptimal P W x ↔
      (IsDAFeasible P W x ∧ IsMinOn (daCost P) {x' | IsDAFeasible P W x'} x) := Iff.rfl

end DAFeasible

section DALemmas

variable [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
  {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
  {W : VresUnit → Fin horizon → ℝ} {x : DASchedule Bus ConvUnit VresUnit horizon}

/-- Day-ahead feasibility is monotone in the VRES offer profile `W`. -/
theorem IsDAFeasible.mono_bid {W' : VresUnit → Fin horizon → ℝ}
    (hx : IsDAFeasible P W x) (hW : ∀ k t, W k t ≤ W' k t) : IsDAFeasible P W' x :=
  { hx with
    vres_bounds := fun k t ↦ ⟨(hx.vres_bounds k t).1, (hx.vres_bounds k t).2.trans (hW k t)⟩ }

/-- Global day-ahead power conservation: total scheduled conventional and VRES generation equals
total system load at every time slot `t`. -/
theorem IsDAFeasible.sum_gen_add_vres_eq_load [Fintype Bus] (hx : IsDAFeasible P W x)
    (t : Fin horizon) :
    (∑ i : ConvUnit, x.genPower i t) + (∑ k : VresUnit, x.vresPower k t) =
      ∑ n : Bus, P.daLoad n t := by
  have hSum : ∑ n : Bus, ((∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) +
      (∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) -
      P.daLoad n t - netOutflow P.toPowerGrid x.daAngle n t) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ hx.balance n t
  have hConv : (∑ n : Bus, ∑ i : ConvUnit, if P.convBus i = n then x.genPower i t else 0) =
      ∑ i : ConvUnit, x.genPower i t := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hVres : (∑ n : Bus, ∑ k : VresUnit, if P.vresBus k = n then x.vresPower k t else 0) =
      ∑ k : VresUnit, x.vresPower k t := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hFlow := sum_netOutflow_eq_zero P.toPowerGrid x.daAngle t
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hConv, hVres, hFlow] at hSum
  linarith

/-- Under physical market parameters and no-arbitrage costs, any day-ahead feasible schedule has
nonnegative dispatch cost. -/
theorem IsDAFeasible.daCost_nonneg [Fintype Scenario] (hx : IsDAFeasible P W x)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) : 0 ≤ daCost P x := by
  rw [daCost_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
  have hCommit : 0 ≤ x.daCommit i t := (hx.commit_bounds i t).1
  have hGenNonneg : 0 ≤ x.genPower i t :=
    (mul_nonneg hCommit (hPhys.minGen_nonneg i)).trans (hx.gen_bounds i t).1
  linarith [mul_nonneg (hCost.genCost_nonneg i) hGenNonneg,
    mul_nonneg hCommit (hCost.noLoadCost_nonneg i), hx.startup_nonneg i t]

/-- Under physical market parameters and no-arbitrage costs, the image of day-ahead costs over
the day-ahead feasible set is bounded below by `0`. -/
theorem bddBelow_daCost_image [Fintype Scenario]
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ) (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow (daCost P '' {x | IsDAFeasible P W x}) :=
  ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hx.daCost_nonneg hPhys hCost⟩

/-- A day-ahead optimal schedule is day-ahead feasible. -/
theorem IsDAOptimal.feasible (hx : IsDAOptimal P W x) : IsDAFeasible P W x := hx.1

/-- A day-ahead optimal schedule minimizes `daCost P` on the feasible set. -/
theorem IsDAOptimal.isMinOn (hx : IsDAOptimal P W x) :
    IsMinOn (daCost P) {x' | IsDAFeasible P W x'} x := hx.2

/-- Any day-ahead feasible schedule has cost at least that of an optimal schedule. -/
theorem IsDAOptimal.le_of_feasible {x' : DASchedule Bus ConvUnit VresUnit horizon}
    (hx : IsDAOptimal P W x) (hx' : IsDAFeasible P W x') : daCost P x ≤ daCost P x' := hx.2 hx'

/-- The cost of a day-ahead optimal schedule equals the infimal day-ahead cost. -/
theorem IsDAOptimal.daCost_eq_sInf (hx : IsDAOptimal P W x) :
    daCost P x = sInf (daCost P '' {x' | IsDAFeasible P W x'}) :=
  (Optimization.sInf_eq_value_of_isMinOn hx.2 hx.1).symm

end DALemmas

end DayAheadMarket

/-! ### 5. Real-Time Market Clearing and System Cost -/

section RealTimeMarket

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

/-- Total real-time conventional generation `p_{i,t}^{\mathrm{C}} + r_{i,t,\omega}^{\mathrm{U}} -
r_{i,t,\omega}^{\mathrm{D}}`. -/
noncomputable def rtTotalGen (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) (i : ConvUnit) (t : Fin horizon) : ℝ :=
  xDA.genPower i t + y.upDispatch i t - y.downDispatch i t

lemma rtTotalGen_def (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) (i : ConvUnit) (t : Fin horizon) :
    rtTotalGen xDA y i t = xDA.genPower i t + y.upDispatch i t - y.downDispatch i t := rfl
@[simp, grind =] lemma rtTotalGen_apply (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) (i : ConvUnit) (t : Fin horizon) :
    rtTotalGen xDA y i t = xDA.genPower i t + y.upDispatch i t - y.downDispatch i t := rfl

/-- Zero day-ahead and real-time schedules yield zero total real-time generation. -/
lemma rtTotalGen_zero (i : ConvUnit) (t : Fin horizon) :
    rtTotalGen (DASchedule.zero : DASchedule Bus ConvUnit VresUnit horizon)
      (RTSchedule.zero : RTSchedule Bus ConvUnit VresUnit horizon) i t = 0 := by
  simp [rtTotalGen_apply]

variable (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)

section RTCost

variable [Fintype Bus] [Fintype ConvUnit]

/-- Real-time re-dispatch cost `f_\omega^{\mathrm{RT}}(\Phi_\omega^{\mathrm{RT}},
\Phi^{\mathrm{DA}})`. -/
noncomputable def rtCost (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) : ℝ :=
  (∑ i : ConvUnit, ∑ t : Fin horizon,
    (P.upDispatchCost i * y.upDispatch i t - P.downDispatchCost i * y.downDispatch i t +
      P.noLoadCost i * (y.rtCommit i t - xDA.daCommit i t) + y.rtStartup i t)) +
    ∑ n : Bus, ∑ t : Fin horizon, P.shedCost * y.loadShed n t

lemma rtCost_def (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) :
    rtCost P xDA y =
      (∑ i : ConvUnit, ∑ t : Fin horizon,
        (P.upDispatchCost i * y.upDispatch i t - P.downDispatchCost i * y.downDispatch i t +
          P.noLoadCost i * (y.rtCommit i t - xDA.daCommit i t) + y.rtStartup i t)) +
        ∑ n : Bus, ∑ t : Fin horizon, P.shedCost * y.loadShed n t := rfl
@[simp, grind =] lemma rtCost_apply (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) :
    rtCost P xDA y =
      (∑ i : ConvUnit, ∑ t : Fin horizon,
        (P.upDispatchCost i * y.upDispatch i t - P.downDispatchCost i * y.downDispatch i t +
          P.noLoadCost i * (y.rtCommit i t - xDA.daCommit i t) + y.rtStartup i t)) +
        ∑ n : Bus, ∑ t : Fin horizon, P.shedCost * y.loadShed n t := rfl

/-- Zero day-ahead and real-time schedules incur zero real-time re-dispatch cost. -/
lemma rtCost_zero : rtCost P DASchedule.zero RTSchedule.zero = 0 := by
  simp [rtCost_apply]

end RTCost

section RTFeasible

variable [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- Real-time feasibility predicate `\Phi_\omega^{\mathrm{RT}} \in
\mathcal{X}_\omega^{\mathrm{RT}}(\Phi^{\mathrm{DA}})` in scenario `\omega` coupled to `xDA`. -/
structure IsRTFeasible (xDA : DASchedule Bus ConvUnit VresUnit horizon) (ω : Scenario)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) : Prop where
  /-- Real-time nodal power balance at bus `n` and time `t`. -/
  balance : ∀ (n : Bus) (t : Fin horizon),
    (∑ i : ConvUnit, if P.convBus i = n then rtTotalGen xDA y i t else 0) +
      (∑ k : VresUnit, if P.vresBus k = n then P.rtVres k t ω - y.vresCurtail k t else 0) -
      netOutflow P.toPowerGrid y.rtAngle n t = P.rtLoad n t ω - y.loadShed n t
  /-- Real-time load-shedding bounds `0 \le l_{n,t,\omega}^{\mathrm{sh}} \le L_{n,t,\omega}`. -/
  shed_bounds : ∀ (n : Bus) (t : Fin horizon),
    0 ≤ y.loadShed n t ∧ y.loadShed n t ≤ P.rtLoad n t ω
  /-- Real-time transmission capacity limits on line `e` at time `t`. -/
  line_bounds : ∀ (e : Line) (t : Fin horizon),
    -P.lineCap e ≤ lineFlow P.toPowerGrid y.rtAngle e t ∧
      lineFlow P.toPowerGrid y.rtAngle e t ≤ P.lineCap e
  /-- Fast-start and slow-start commitment coupling between day-ahead and real-time stages. -/
  commit_rule : ∀ (i : ConvUnit) (t : Fin horizon),
    (P.isFastStart i = true → xDA.daCommit i t ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1) ∧
      (P.isFastStart i = false → y.rtCommit i t = xDA.daCommit i t)
  /-- Real-time conventional generation capacity bounds. -/
  gen_bounds : ∀ (i : ConvUnit) (t : Fin horizon),
    y.rtCommit i t * P.minGen i ≤ rtTotalGen xDA y i t ∧
      rtTotalGen xDA y i t ≤ y.rtCommit i t * P.maxGen i
  /-- Real-time start-up cost transition inequality. -/
  startup_ge : ∀ (i : ConvUnit) (t : Fin horizon),
    P.startupCost i * (y.rtCommit i t - prevValue P.initCommit y.rtCommit i t) ≤
      y.rtStartup i t + xDA.daStartup i t
  /-- Real-time downward ramping inequality. -/
  rampDown_ge : ∀ (i : ConvUnit) (t : Fin horizon),
    -prevValue P.initCommit y.rtCommit i t * P.rampDown i ≤
      rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t
  /-- Real-time upward ramping inequality. -/
  rampUp_le : ∀ (i : ConvUnit) (t : Fin horizon),
    rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t ≤
      y.rtCommit i t * P.rampUp i
  /-- Nonnegativity of real-time start-up cost `c_{i,t,\omega}^{\mathrm{RT}}`. -/
  rtStartup_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ y.rtStartup i t
  /-- Nonnegativity of upward re-dispatch `r_{i,t,\omega}^{\mathrm{U}}`. -/
  upDispatch_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ y.upDispatch i t
  /-- Nonnegativity of downward re-dispatch `r_{i,t,\omega}^{\mathrm{D}}`. -/
  downDispatch_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ y.downDispatch i t
  /-- Real-time VRES curtailment bounds. -/
  curtail_bounds : ∀ (k : VresUnit) (t : Fin horizon),
    0 ≤ y.vresCurtail k t ∧ y.vresCurtail k t ≤ P.rtVres k t ω

@[simp, grind =] lemma isRTFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon} {ω : Scenario}
    {y : RTSchedule Bus ConvUnit VresUnit horizon} :
    IsRTFeasible P xDA ω y ↔
      ((∀ n t, (∑ i, if P.convBus i = n then rtTotalGen xDA y i t else 0) +
        (∑ k, if P.vresBus k = n then P.rtVres k t ω - y.vresCurtail k t else 0) -
        netOutflow P.toPowerGrid y.rtAngle n t = P.rtLoad n t ω - y.loadShed n t) ∧
        (∀ n t, 0 ≤ y.loadShed n t ∧ y.loadShed n t ≤ P.rtLoad n t ω) ∧
        (∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid y.rtAngle e t ∧
          lineFlow P.toPowerGrid y.rtAngle e t ≤ P.lineCap e) ∧
        (∀ i t, (P.isFastStart i = true → xDA.daCommit i t ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1) ∧
          (P.isFastStart i = false → y.rtCommit i t = xDA.daCommit i t)) ∧
        (∀ i t, y.rtCommit i t * P.minGen i ≤ rtTotalGen xDA y i t ∧
          rtTotalGen xDA y i t ≤ y.rtCommit i t * P.maxGen i) ∧
        (∀ i t, P.startupCost i * (y.rtCommit i t - prevValue P.initCommit y.rtCommit i t) ≤
          y.rtStartup i t + xDA.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit y.rtCommit i t * P.rampDown i ≤
          rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t) ∧
        (∀ i t, rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t ≤
          y.rtCommit i t * P.rampUp i) ∧
        (∀ i t, 0 ≤ y.rtStartup i t) ∧ (∀ i t, 0 ≤ y.upDispatch i t) ∧
        (∀ i t, 0 ≤ y.downDispatch i t) ∧
        (∀ k t, 0 ≤ y.vresCurtail k t ∧ y.vresCurtail k t ≤ P.rtVres k t ω)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

lemma isRTFeasible_def (xDA : DASchedule Bus ConvUnit VresUnit horizon) (ω : Scenario)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) :
    IsRTFeasible P xDA ω y =
      ((∀ n t, (∑ i, if P.convBus i = n then rtTotalGen xDA y i t else 0) +
        (∑ k, if P.vresBus k = n then P.rtVres k t ω - y.vresCurtail k t else 0) -
        netOutflow P.toPowerGrid y.rtAngle n t = P.rtLoad n t ω - y.loadShed n t) ∧
        (∀ n t, 0 ≤ y.loadShed n t ∧ y.loadShed n t ≤ P.rtLoad n t ω) ∧
        (∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid y.rtAngle e t ∧
          lineFlow P.toPowerGrid y.rtAngle e t ≤ P.lineCap e) ∧
        (∀ i t, (P.isFastStart i = true → xDA.daCommit i t ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1) ∧
          (P.isFastStart i = false → y.rtCommit i t = xDA.daCommit i t)) ∧
        (∀ i t, y.rtCommit i t * P.minGen i ≤ rtTotalGen xDA y i t ∧
          rtTotalGen xDA y i t ≤ y.rtCommit i t * P.maxGen i) ∧
        (∀ i t, P.startupCost i * (y.rtCommit i t - prevValue P.initCommit y.rtCommit i t) ≤
          y.rtStartup i t + xDA.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit y.rtCommit i t * P.rampDown i ≤
          rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t) ∧
        (∀ i t, rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t ≤
          y.rtCommit i t * P.rampUp i) ∧
        (∀ i t, 0 ≤ y.rtStartup i t) ∧ (∀ i t, 0 ≤ y.upDispatch i t) ∧
        (∀ i t, 0 ≤ y.downDispatch i t) ∧
        (∀ k t, 0 ≤ y.vresCurtail k t ∧ y.vresCurtail k t ≤ P.rtVres k t ω)) :=
  propext isRTFeasible_iff

/-- Literal real-time feasibility predicate using sending-end-only outflow `outOnlyFlow`. -/
structure IsRTLiteralBalanceFeasible (xDA : DASchedule Bus ConvUnit VresUnit horizon) (ω : Scenario)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) : Prop where
  /-- Literal real-time nodal power balance using `outOnlyFlow`. -/
  balance : ∀ (n : Bus) (t : Fin horizon),
    (∑ i : ConvUnit, if P.convBus i = n then rtTotalGen xDA y i t else 0) +
      (∑ k : VresUnit, if P.vresBus k = n then P.rtVres k t ω - y.vresCurtail k t else 0) -
      outOnlyFlow P.toPowerGrid y.rtAngle n t = P.rtLoad n t ω - y.loadShed n t
  /-- Literal real-time load-shedding bounds. -/
  shed_bounds : ∀ (n : Bus) (t : Fin horizon),
    0 ≤ y.loadShed n t ∧ y.loadShed n t ≤ P.rtLoad n t ω
  /-- Literal real-time transmission capacity limits. -/
  line_bounds : ∀ (e : Line) (t : Fin horizon),
    -P.lineCap e ≤ lineFlow P.toPowerGrid y.rtAngle e t ∧
      lineFlow P.toPowerGrid y.rtAngle e t ≤ P.lineCap e
  /-- Literal real-time fast-start and slow-start commitment coupling. -/
  commit_rule : ∀ (i : ConvUnit) (t : Fin horizon),
    (P.isFastStart i = true → xDA.daCommit i t ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1) ∧
      (P.isFastStart i = false → y.rtCommit i t = xDA.daCommit i t)
  /-- Literal real-time conventional generation capacity bounds. -/
  gen_bounds : ∀ (i : ConvUnit) (t : Fin horizon),
    y.rtCommit i t * P.minGen i ≤ rtTotalGen xDA y i t ∧
      rtTotalGen xDA y i t ≤ y.rtCommit i t * P.maxGen i
  /-- Literal real-time start-up cost transition inequality. -/
  startup_ge : ∀ (i : ConvUnit) (t : Fin horizon),
    P.startupCost i * (y.rtCommit i t - prevValue P.initCommit y.rtCommit i t) ≤
      y.rtStartup i t + xDA.daStartup i t
  /-- Literal real-time downward ramping inequality. -/
  rampDown_ge : ∀ (i : ConvUnit) (t : Fin horizon),
    -prevValue P.initCommit y.rtCommit i t * P.rampDown i ≤
      rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t
  /-- Literal real-time upward ramping inequality. -/
  rampUp_le : ∀ (i : ConvUnit) (t : Fin horizon),
    rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t ≤
      y.rtCommit i t * P.rampUp i
  /-- Literal real-time start-up cost nonnegativity. -/
  rtStartup_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ y.rtStartup i t
  /-- Literal real-time upward re-dispatch nonnegativity. -/
  upDispatch_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ y.upDispatch i t
  /-- Literal real-time downward re-dispatch nonnegativity. -/
  downDispatch_nonneg : ∀ (i : ConvUnit) (t : Fin horizon), 0 ≤ y.downDispatch i t
  /-- Literal real-time VRES curtailment bounds. -/
  curtail_bounds : ∀ (k : VresUnit) (t : Fin horizon),
    0 ≤ y.vresCurtail k t ∧ y.vresCurtail k t ≤ P.rtVres k t ω

@[simp, grind =] lemma isRTLiteralBalanceFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon} {ω : Scenario}
    {y : RTSchedule Bus ConvUnit VresUnit horizon} :
    IsRTLiteralBalanceFeasible P xDA ω y ↔
      ((∀ n t, (∑ i, if P.convBus i = n then rtTotalGen xDA y i t else 0) +
        (∑ k, if P.vresBus k = n then P.rtVres k t ω - y.vresCurtail k t else 0) -
        outOnlyFlow P.toPowerGrid y.rtAngle n t = P.rtLoad n t ω - y.loadShed n t) ∧
        (∀ n t, 0 ≤ y.loadShed n t ∧ y.loadShed n t ≤ P.rtLoad n t ω) ∧
        (∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid y.rtAngle e t ∧
          lineFlow P.toPowerGrid y.rtAngle e t ≤ P.lineCap e) ∧
        (∀ i t, (P.isFastStart i = true → xDA.daCommit i t ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1) ∧
          (P.isFastStart i = false → y.rtCommit i t = xDA.daCommit i t)) ∧
        (∀ i t, y.rtCommit i t * P.minGen i ≤ rtTotalGen xDA y i t ∧
          rtTotalGen xDA y i t ≤ y.rtCommit i t * P.maxGen i) ∧
        (∀ i t, P.startupCost i * (y.rtCommit i t - prevValue P.initCommit y.rtCommit i t) ≤
          y.rtStartup i t + xDA.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit y.rtCommit i t * P.rampDown i ≤
          rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t) ∧
        (∀ i t, rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t ≤
          y.rtCommit i t * P.rampUp i) ∧
        (∀ i t, 0 ≤ y.rtStartup i t) ∧ (∀ i t, 0 ≤ y.upDispatch i t) ∧
        (∀ i t, 0 ≤ y.downDispatch i t) ∧
        (∀ k t, 0 ≤ y.vresCurtail k t ∧ y.vresCurtail k t ≤ P.rtVres k t ω)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

lemma isRTLiteralBalanceFeasible_def (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (ω : Scenario) (y : RTSchedule Bus ConvUnit VresUnit horizon) :
    IsRTLiteralBalanceFeasible P xDA ω y =
      ((∀ n t, (∑ i, if P.convBus i = n then rtTotalGen xDA y i t else 0) +
        (∑ k, if P.vresBus k = n then P.rtVres k t ω - y.vresCurtail k t else 0) -
        outOnlyFlow P.toPowerGrid y.rtAngle n t = P.rtLoad n t ω - y.loadShed n t) ∧
        (∀ n t, 0 ≤ y.loadShed n t ∧ y.loadShed n t ≤ P.rtLoad n t ω) ∧
        (∀ e t, -P.lineCap e ≤ lineFlow P.toPowerGrid y.rtAngle e t ∧
          lineFlow P.toPowerGrid y.rtAngle e t ≤ P.lineCap e) ∧
        (∀ i t, (P.isFastStart i = true → xDA.daCommit i t ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1) ∧
          (P.isFastStart i = false → y.rtCommit i t = xDA.daCommit i t)) ∧
        (∀ i t, y.rtCommit i t * P.minGen i ≤ rtTotalGen xDA y i t ∧
          rtTotalGen xDA y i t ≤ y.rtCommit i t * P.maxGen i) ∧
        (∀ i t, P.startupCost i * (y.rtCommit i t - prevValue P.initCommit y.rtCommit i t) ≤
          y.rtStartup i t + xDA.daStartup i t) ∧
        (∀ i t, -prevValue P.initCommit y.rtCommit i t * P.rampDown i ≤
          rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t) ∧
        (∀ i t, rtTotalGen xDA y i t - prevValue P.initGen (rtTotalGen xDA y) i t ≤
          y.rtCommit i t * P.rampUp i) ∧
        (∀ i t, 0 ≤ y.rtStartup i t) ∧ (∀ i t, 0 ≤ y.upDispatch i t) ∧
        (∀ i t, 0 ≤ y.downDispatch i t) ∧
        (∀ k t, 0 ≤ y.vresCurtail k t ∧ y.vresCurtail k t ≤ P.rtVres k t ω)) :=
  propext isRTLiteralBalanceFeasible_iff

/-- Real-time market optimality predicate in scenario `\omega`: `y` is real-time feasible given
day-ahead schedule `xDA` and minimizes `rtCost P xDA` over `{y' | IsRTFeasible P xDA ω y'}`. -/
def IsRTOptimal [Fintype Bus] (xDA : DASchedule Bus ConvUnit VresUnit horizon) (ω : Scenario)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsRTFeasible P xDA ω y ∧ IsMinOn (rtCost P xDA) {y' | IsRTFeasible P xDA ω y'} y

lemma isRTOptimal_def [Fintype Bus] (xDA : DASchedule Bus ConvUnit VresUnit horizon) (ω : Scenario)
    (y : RTSchedule Bus ConvUnit VresUnit horizon) :
    IsRTOptimal P xDA ω y =
      (IsRTFeasible P xDA ω y ∧ IsMinOn (rtCost P xDA) {y' | IsRTFeasible P xDA ω y'} y) := rfl
@[simp, grind =] lemma isRTOptimal_iff [Fintype Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon} {ω : Scenario}
    {y : RTSchedule Bus ConvUnit VresUnit horizon} :
    IsRTOptimal P xDA ω y ↔
      (IsRTFeasible P xDA ω y ∧ IsMinOn (rtCost P xDA) {y' | IsRTFeasible P xDA ω y'} y) := Iff.rfl

end RTFeasible

section RTLemmas

variable [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
  {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
  {xDA : DASchedule Bus ConvUnit VresUnit horizon} {ω : Scenario}
  {y : RTSchedule Bus ConvUnit VresUnit horizon}

/-- Fast-startup unit commitment bounds `u_{i,t}^{\mathrm{DA}} \le u_{i,t,\omega}^{\mathrm{RT}}
\le 1` for `i \in \mathcal{I}^{\mathrm{FS}}`. -/
theorem IsRTFeasible.fastStart_bounds (hy : IsRTFeasible P xDA ω y)
    {i : ConvUnit} (hFS : P.isFastStart i = true) (t : Fin horizon) :
    xDA.daCommit i t ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1 := (hy.commit_rule i t).1 hFS

/-- Slow-startup unit commitment invariance `u_{i,t,\omega}^{\mathrm{RT}} = u_{i,t}^{\mathrm{DA}}`
for `i \in \mathcal{I}^{\mathrm{SL}}`. -/
theorem IsRTFeasible.slowStart_eq (hy : IsRTFeasible P xDA ω y)
    {i : ConvUnit} (hSL : P.isFastStart i = false) (t : Fin horizon) :
    y.rtCommit i t = xDA.daCommit i t := (hy.commit_rule i t).2 hSL

/-- Every conventional unit satisfies `u_{i,t}^{\mathrm{DA}} \le u_{i,t,\omega}^{\mathrm{RT}}`. -/
theorem IsRTFeasible.daCommit_le_rtCommit (hy : IsRTFeasible P xDA ω y)
    (i : ConvUnit) (t : Fin horizon) : xDA.daCommit i t ≤ y.rtCommit i t := by
  cases hFS : P.isFastStart i
  · exact (hy.slowStart_eq hFS t).ge
  · exact (hy.fastStart_bounds hFS t).1

/-- Whenever `xDA.daCommit i t \in [0, 1]`, real-time commitment `y.rtCommit i t` also lies in
`[0, 1]` for both fast-start and slow-start units. -/
theorem IsRTFeasible.rtCommit_bounds (hy : IsRTFeasible P xDA ω y) {i : ConvUnit} {t : Fin horizon}
    (hu : 0 ≤ xDA.daCommit i t ∧ xDA.daCommit i t ≤ 1) :
    0 ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1 := by
  cases hFS : P.isFastStart i
  · rw [hy.slowStart_eq hFS t]; exact hu
  · have h := hy.fastStart_bounds hFS t; exact ⟨hu.1.trans h.1, h.2⟩

/-- Global real-time power conservation: total real-time conventional and net VRES generation
equals total served load at every time slot `t`. -/
theorem IsRTFeasible.sum_rtTotalGen_add_vres_eq_load [Fintype Bus]
    (hy : IsRTFeasible P xDA ω y) (t : Fin horizon) :
    (∑ i : ConvUnit, rtTotalGen xDA y i t) +
      (∑ k : VresUnit, (P.rtVres k t ω - y.vresCurtail k t)) =
      ∑ n : Bus, (P.rtLoad n t ω - y.loadShed n t) := by
  have hSum : ∑ n : Bus, ((∑ i : ConvUnit, if P.convBus i = n then rtTotalGen xDA y i t else 0) +
      (∑ k : VresUnit, if P.vresBus k = n then P.rtVres k t ω - y.vresCurtail k t else 0) -
      netOutflow P.toPowerGrid y.rtAngle n t) =
      ∑ n : Bus, (P.rtLoad n t ω - y.loadShed n t) :=
    Finset.sum_congr rfl fun n _ ↦ hy.balance n t
  have hConv : (∑ n : Bus, ∑ i : ConvUnit, if P.convBus i = n then rtTotalGen xDA y i t else 0) =
      ∑ i : ConvUnit, rtTotalGen xDA y i t := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hVres : (∑ n : Bus,
      ∑ k : VresUnit, if P.vresBus k = n then P.rtVres k t ω - y.vresCurtail k t else 0) =
      ∑ k : VresUnit, (P.rtVres k t ω - y.vresCurtail k t) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hFlow := sum_netOutflow_eq_zero P.toPowerGrid y.rtAngle t
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hConv, hVres, hFlow, sub_zero] at hSum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact hSum

/-- Literal real-time fast-startup unit commitment bounds. -/
theorem IsRTLiteralBalanceFeasible.fastStart_bounds (hy : IsRTLiteralBalanceFeasible P xDA ω y)
    {i : ConvUnit} (hFS : P.isFastStart i = true) (t : Fin horizon) :
    xDA.daCommit i t ≤ y.rtCommit i t ∧ y.rtCommit i t ≤ 1 := (hy.commit_rule i t).1 hFS

/-- Literal real-time slow-startup unit commitment invariance. -/
theorem IsRTLiteralBalanceFeasible.slowStart_eq (hy : IsRTLiteralBalanceFeasible P xDA ω y)
    {i : ConvUnit} (hSL : P.isFastStart i = false) (t : Fin horizon) :
    y.rtCommit i t = xDA.daCommit i t := (hy.commit_rule i t).2 hSL

/-- A real-time optimal schedule is real-time feasible. -/
theorem IsRTOptimal.feasible [Fintype Bus] (hy : IsRTOptimal P xDA ω y) :
    IsRTFeasible P xDA ω y := hy.1

/-- A real-time optimal schedule minimizes `rtCost P xDA` on the scenario feasible set. -/
theorem IsRTOptimal.isMinOn [Fintype Bus] (hy : IsRTOptimal P xDA ω y) :
    IsMinOn (rtCost P xDA) {y' | IsRTFeasible P xDA ω y'} y := hy.2

/-- Any real-time feasible schedule in scenario `\omega` has cost at least an optimal one. -/
theorem IsRTOptimal.le_of_feasible [Fintype Bus] {y' : RTSchedule Bus ConvUnit VresUnit horizon}
    (hy : IsRTOptimal P xDA ω y) (hy' : IsRTFeasible P xDA ω y') :
    rtCost P xDA y ≤ rtCost P xDA y' := hy.2 hy'

/-- The cost of a real-time optimal schedule equals the infimal scenario re-dispatch cost. -/
theorem IsRTOptimal.rtCost_eq_sInf [Fintype Bus] (hy : IsRTOptimal P xDA ω y) :
    rtCost P xDA y = sInf (rtCost P xDA '' {y' | IsRTFeasible P xDA ω y'}) :=
  (Optimization.sInf_eq_value_of_isMinOn hy.2 hy.1).symm

end RTLemmas

section SystemCostSection

variable [Fintype Bus] [Fintype ConvUnit] [Fintype Scenario]

/-- Total expected two-stage system cost `f^{\mathrm{DA}}(\Phi^{\mathrm{DA}}) +
\mathbb{E}_{\omega \in \Omega}[f_\omega^{\mathrm{RT}}(\Phi_\omega^{\mathrm{RT}},
\Phi^{\mathrm{DA}})]`. -/
noncomputable def systemCost (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : ℝ :=
  daCost P xDA + ∑ ω : Scenario, P.prob ω * rtCost P xDA (y ω)

lemma systemCost_def (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    systemCost P xDA y = daCost P xDA + ∑ ω : Scenario, P.prob ω * rtCost P xDA (y ω) := rfl
@[simp, grind =] lemma systemCost_apply (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    systemCost P xDA y = daCost P xDA + ∑ ω : Scenario, P.prob ω * rtCost P xDA (y ω) := rfl

/-- `systemCost` coincides with `Optimization.twoStageObjective`. -/
theorem systemCost_eq_twoStageObjective (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    systemCost P xDA y =
      Optimization.twoStageObjective (daCost P) P.prob (fun ω x ↦ rtCost P x (y ω)) xDA := by
  rw [systemCost_apply, Optimization.twoStageObjective_apply]

/-- Under normalized probability weights `Optimization.IsProbWeights P.prob`, `systemCost` equals
the expected combined scenario cost `Optimization.recourseObjective`. -/
theorem systemCost_eq_recourseObjective (hProb : Optimization.IsProbWeights P.prob)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    systemCost P xDA y =
      Optimization.recourseObjective P.prob (fun ω x ↦ daCost P x + rtCost P x (y ω)) xDA := by
  rw [systemCost_eq_twoStageObjective, Optimization.twoStageObjective_eq_recourseObjective _ hProb]

variable [Fintype Line] [Fintype VresUnit] [DecidableEq Bus]

/-- Under physical market parameters and no-arbitrage costs, the combined day-ahead plus
real-time cost `daCost P xDA + rtCost P xDA y` is nonnegative for every jointly feasible pair. -/
theorem daCost_add_rtCost_nonneg
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon} {ω : Scenario}
    {y : RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P)
    (hDA : IsDAFeasible P W xDA) (hRT : IsRTFeasible P xDA ω y) :
    0 ≤ daCost P xDA + rtCost P xDA y := by
  rw [daCost_apply, rtCost_apply, ← add_assoc, ← Finset.sum_add_distrib]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun n _ ↦
    Finset.sum_nonneg fun t _ ↦ mul_nonneg hCost.shedCost_nonneg (hRT.shed_bounds n t).1)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have hCommitRT : 0 ≤ y.rtCommit i t := (hRT.rtCommit_bounds (hDA.commit_bounds i t)).1
  have hTotNonneg : 0 ≤ rtTotalGen xDA y i t :=
    (mul_nonneg hCommitRT (hPhys.minGen_nonneg i)).trans (hRT.gen_bounds i t).1
  have hAlg : (P.genCost i * xDA.genPower i t + xDA.daCommit i t * P.noLoadCost i +
        xDA.daStartup i t) + (P.upDispatchCost i * y.upDispatch i t -
        P.downDispatchCost i * y.downDispatch i t +
        P.noLoadCost i * (y.rtCommit i t - xDA.daCommit i t) + y.rtStartup i t) =
      P.genCost i * rtTotalGen xDA y i t + (P.upDispatchCost i - P.genCost i) * y.upDispatch i t +
        (P.genCost i - P.downDispatchCost i) * y.downDispatch i t +
        y.rtCommit i t * P.noLoadCost i + xDA.daStartup i t + y.rtStartup i t := by
    rw [rtTotalGen_apply]; ring
  linarith [mul_nonneg (hCost.genCost_nonneg i) hTotNonneg,
    mul_nonneg (sub_nonneg.mpr (hCost.genCost_le_upDispatchCost i)) (hRT.upDispatch_nonneg i t),
    mul_nonneg (sub_nonneg.mpr (hCost.downDispatchCost_le_genCost i)) (hRT.downDispatch_nonneg i t),
    mul_nonneg hCommitRT (hCost.noLoadCost_nonneg i), hDA.startup_nonneg i t,
    hRT.rtStartup_nonneg i t]

/-- Under physical market parameters and no-arbitrage costs, the expected system cost
`systemCost P xDA y` is nonnegative for every jointly feasible two-stage schedule. -/
theorem systemCost_nonneg
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P)
    (hDA : IsDAFeasible P W xDA) (hRT : ∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) :
    0 ≤ systemCost P xDA y := by
  rw [systemCost_eq_recourseObjective P hPhys.prob_weights, Optimization.recourseObjective_apply]
  exact Finset.sum_nonneg fun ω _ ↦
    mul_nonneg (hPhys.prob_weights.nonneg ω) (daCost_add_rtCost_nonneg hPhys hCost hDA (hRT ω))

/-- Under physical market parameters and no-arbitrage costs, the image of real-time re-dispatch
costs over the scenario feasible set is bounded below for any fixed day-ahead schedule `xDA`. -/
theorem bddBelow_rtCost_image (xDA : DASchedule Bus ConvUnit VresUnit horizon) (ω : Scenario)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow (rtCost P xDA '' {y | IsRTFeasible P xDA ω y}) := by
  refine ⟨∑ i : ConvUnit, ∑ t : Fin horizon,
    P.downDispatchCost i * (xDA.daCommit i t * P.minGen i - xDA.genPower i t), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [rtCost_apply, ← add_zero (∑ i : ConvUnit, ∑ t : Fin horizon, _)]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_)
    (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg hCost.shedCost_nonneg (hy.shed_bounds n t).1)
  have hCommitLe := hy.daCommit_le_rtCommit i t
  have hMinLe : xDA.daCommit i t * P.minGen i ≤ rtTotalGen xDA y i t :=
    (mul_le_mul_of_nonneg_right hCommitLe (hPhys.minGen_nonneg i)).trans (hy.gen_bounds i t).1
  have hDiffLe : xDA.daCommit i t * P.minGen i - xDA.genPower i t ≤
      y.upDispatch i t - y.downDispatch i t := by rw [rtTotalGen_apply] at hMinLe; linarith
  have hAlg : P.upDispatchCost i * y.upDispatch i t - P.downDispatchCost i * y.downDispatch i t +
        P.noLoadCost i * (y.rtCommit i t - xDA.daCommit i t) + y.rtStartup i t =
      P.downDispatchCost i * (y.upDispatch i t - y.downDispatch i t) +
        (P.upDispatchCost i - P.downDispatchCost i) * y.upDispatch i t +
        P.noLoadCost i * (y.rtCommit i t - xDA.daCommit i t) + y.rtStartup i t := by ring
  linarith [mul_le_mul_of_nonneg_left hDiffLe (hCost.downDispatchCost_nonneg i),
    mul_nonneg (sub_nonneg.mpr (hCost.downDispatchCost_le_upDispatchCost i))
      (hy.upDispatch_nonneg i t),
    mul_nonneg (hCost.noLoadCost_nonneg i) (sub_nonneg.mpr hCommitLe), hy.rtStartup_nonneg i t]

/-- Under physical market parameters and no-arbitrage costs, `systemCost P` is bounded below by
`0` on the jointly feasible two-stage schedule set for any fixed VRES offer `W`. -/
theorem bddBelow_systemCost (W : VresUnit → Fin horizon → ℝ)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow ((fun z : DASchedule Bus ConvUnit VresUnit horizon ×
        (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ↦ systemCost P z.1 z.2) ''
      {z | IsDAFeasible P W z.1 ∧ ∀ ω : Scenario, IsRTFeasible P z.1 ω (z.2 ω)}) :=
  ⟨0, by rintro _ ⟨⟨xDA, y⟩, ⟨hDA, hRT⟩, rfl⟩; exact systemCost_nonneg hPhys hCost hDA hRT⟩

/-- Under physical market parameters and no-arbitrage costs, `systemCost P` is bounded below by
`0` across all feasible `(W, xDA, y)` triples (including bilevel VRES offer adjustments). -/
theorem bddBelow_systemCost_bilevel (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow ((fun z : (VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
        (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ↦ systemCost P z.2.1 z.2.2) ''
      {z | IsDAFeasible P z.1 z.2.1 ∧ ∀ ω : Scenario, IsRTFeasible P z.2.1 ω (z.2.2 ω)}) :=
  ⟨0, by rintro _ ⟨⟨W, xDA, y⟩, ⟨hDA, hRT⟩, rfl⟩; exact systemCost_nonneg hPhys hCost hDA hRT⟩

end SystemCostSection

end RealTimeMarket

/-! ### 6. Non-Vacuity Benchmark Witness -/

section NonVacuityWitness

/-- Two-bus, single-line, two-period, two-scenario benchmark market parameters with a conventional
generator and VRES unit at bus `0`, inelastic demand at bus `1`, and uniform scenario weights. -/
private noncomputable def twoBusBenchmarkParams :
    MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 2 where
  fromBus _ := 0; toBus _ := 1; reactance _ := 1; lineCap _ := 5
  convBus _ := 0; isFastStart _ := true; vresBus _ := 0
  genCost _ := 10; noLoadCost _ := 2; startupCost _ := 5; shedCost := 100
  upDispatchCost _ := 15; downDispatchCost _ := 8
  daLoad n _ := if n = 1 then 3 else 0; rtLoad n _ _ := if n = 1 then 3 else 0
  maxGen _ := 5; minGen _ := 1; rampUp _ := 4; rampDown _ := 4
  rtVres _ _ ω := if ω = 0 then 2 else 1; vresCap _ := 3
  initGen _ := 1; initCommit _ := 1; prob := Optimization.uniformWeights (Fin 2)

private noncomputable def twoBusBenchmarkDA : DASchedule (Fin 2) (Fin 1) (Fin 1) 2 where
  daAngle n _ := if n = 0 then 3 else 0
  daStartup _ _ := 0; genPower _ _ := 1; vresPower _ _ := 2; daCommit _ _ := 1

private noncomputable def twoBusBenchmarkRT (ω : Fin 2) :
    RTSchedule (Fin 2) (Fin 1) (Fin 1) 2 where
  rtAngle n _ := if n = 0 then 3 else 0; rtStartup _ _ := 0; loadShed _ _ := 0; vresCurtail _ _ := 0
  upDispatch _ _ := if ω = 0 then 0 else 1; downDispatch _ _ := 0; rtCommit _ _ := 1

/-- Non-vacuity witness: on `twoBusBenchmarkParams`, `IsPhysicalMarket` and `HasNoArbitrageCosts`
are jointly satisfied alongside day-ahead and two-scenario real-time feasibility with nonzero
line transfer (`lineFlow = 3`) and strictly positive day-ahead and expected system costs. -/
theorem exists_nontrivial_market_schedule :
    ∃ (P : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 2)
      (W : Fin 1 → Fin 2 → ℝ) (xDA : DASchedule (Fin 2) (Fin 1) (Fin 1) 2)
      (y : Fin 2 → RTSchedule (Fin 2) (Fin 1) (Fin 1) 2),
      IsPhysicalMarket P ∧ HasNoArbitrageCosts P ∧ IsDAFeasible P W xDA ∧
        (∀ ω : Fin 2, IsRTFeasible P xDA ω (y ω)) ∧ 0 < daCost P xDA ∧ 0 < systemCost P xDA y := by
  let P := twoBusBenchmarkParams
  let W : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 2
  let xDA := twoBusBenchmarkDA
  let y := twoBusBenchmarkRT
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hPhys : IsPhysicalMarket P := by
    rw [isPhysicalMarket_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      Optimization.isProbWeights_uniformWeights (Fin 2)⟩
    all_goals intro _; (try intro _); (try intro _); simp only [P, twoBusBenchmarkParams]
    all_goals (try split_ifs) <;> norm_num
  have hCost : HasNoArbitrageCosts P := by
    rw [hasNoArbitrageCosts_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try intro _); norm_num [P, twoBusBenchmarkParams]
  have hPrevCommitDA : ∀ i t, prevValue P.initCommit xDA.daCommit i t = 1 :=
    fun i t ↦ by rw [prevValue_apply]; split_ifs <;> rfl
  have hPrevGenDA : ∀ i t, prevValue P.initGen xDA.genPower i t = 1 :=
    fun i t ↦ by rw [prevValue_apply]; split_ifs <;> rfl
  have hDA : IsDAFeasible P W xDA := by
    refine ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, fun _ _ ↦ ?_,
      fun _ _ ↦ by simp [W, xDA, twoBusBenchmarkDA],
      fun _ _ ↦ by simp [P, twoBusBenchmarkParams, xDA, twoBusBenchmarkDA],
      fun _ _ ↦ by simp [xDA, twoBusBenchmarkDA],
      fun i t ↦ by rw [hPrevCommitDA]; simp [xDA, twoBusBenchmarkDA],
      fun _ _ ↦ by simp [xDA, twoBusBenchmarkDA],
      fun i t ↦ by
        rw [hPrevCommitDA, hPrevGenDA]; simp [P, twoBusBenchmarkParams, xDA, twoBusBenchmarkDA],
      fun i t ↦ by rw [hPrevGenDA]; simp [P, twoBusBenchmarkParams, xDA, twoBusBenchmarkDA]⟩
    · simp [P, twoBusBenchmarkParams, xDA, twoBusBenchmarkDA, netOutflow_apply,
        lineFlow_apply, h01, h10]; norm_num
    · simp [P, twoBusBenchmarkParams, xDA, twoBusBenchmarkDA, netOutflow_apply,
        lineFlow_apply, h10]
    · simp [P, twoBusBenchmarkParams, xDA, twoBusBenchmarkDA, lineFlow_apply, h10]; norm_num
  have hRTBal : ∀ (ω n t : Fin 2),
      (∑ i : Fin 1, if P.convBus i = n then rtTotalGen xDA (y ω) i t else 0) +
        (∑ k : Fin 1, if P.vresBus k = n then P.rtVres k t ω - (y ω).vresCurtail k t else 0) -
        netOutflow P.toPowerGrid (y ω).rtAngle n t = P.rtLoad n t ω - (y ω).loadShed n t :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨
      fun _ ↦ by simp [P, twoBusBenchmarkParams, xDA, y, twoBusBenchmarkDA, twoBusBenchmarkRT,
        rtTotalGen_apply, netOutflow_apply, lineFlow_apply, h01, h10]; norm_num,
      fun _ ↦ by simp [P, twoBusBenchmarkParams, y, twoBusBenchmarkRT, netOutflow_apply,
        lineFlow_apply, h10]⟩, Fin.forall_fin_two.mpr ⟨
      fun _ ↦ by simp [P, twoBusBenchmarkParams, xDA, y, twoBusBenchmarkDA, twoBusBenchmarkRT,
        rtTotalGen_apply, netOutflow_apply, lineFlow_apply, h01, h10]; norm_num,
      fun _ ↦ by simp [P, twoBusBenchmarkParams, y, twoBusBenchmarkRT, netOutflow_apply,
        lineFlow_apply, h10]⟩⟩
  have hRT : ∀ ω : Fin 2, IsRTFeasible P xDA ω (y ω) := fun ω ↦ by
    have hPrevC : ∀ i t, prevValue P.initCommit (y ω).rtCommit i t = 1 :=
      fun i t ↦ by rw [prevValue_apply]; split_ifs <;> rfl
    have hTotBnd : ∀ i t, 1 ≤ rtTotalGen xDA (y ω) i t ∧ rtTotalGen xDA (y ω) i t ≤ 2 :=
      fun i t ↦ by
        simp only [rtTotalGen_apply, xDA, y, twoBusBenchmarkDA, twoBusBenchmarkRT]
        split_ifs <;> constructor <;> norm_num
    have hPrevGBnd : ∀ i t, 1 ≤ prevValue P.initGen (rtTotalGen xDA (y ω)) i t ∧
        prevValue P.initGen (rtTotalGen xDA (y ω)) i t ≤ 2 := fun i t ↦ by
      rw [prevValue_apply]; split_ifs
      · exact hTotBnd i _
      · simp only [P, twoBusBenchmarkParams]; constructor <;> norm_num
    refine ⟨hRTBal ω,
      Fin.forall_fin_two.mpr ⟨fun _ ↦ by simp [P, twoBusBenchmarkParams, y, twoBusBenchmarkRT, h01],
        fun _ ↦ by simp [P, twoBusBenchmarkParams, y, twoBusBenchmarkRT]⟩,
      fun _ _ ↦ by
        simp [P, twoBusBenchmarkParams, y, twoBusBenchmarkRT, lineFlow_apply, h10]; norm_num,
      fun _ _ ↦ by simp [P, twoBusBenchmarkParams, xDA, y, twoBusBenchmarkDA, twoBusBenchmarkRT],
      fun i t ↦ by
        change 1 * 1 ≤ rtTotalGen xDA (y ω) i t ∧ rtTotalGen xDA (y ω) i t ≤ 1 * 5
        constructor <;> linarith [(hTotBnd i t).1, (hTotBnd i t).2],
      fun i t ↦ by rw [hPrevC]; simp [xDA, y, twoBusBenchmarkDA, twoBusBenchmarkRT],
      fun i t ↦ by
        rw [hPrevC]; change -1 * 4 ≤ rtTotalGen xDA (y ω) i t -
          prevValue P.initGen (rtTotalGen xDA (y ω)) i t
        linarith [(hTotBnd i t).1, (hPrevGBnd i t).2],
      fun i t ↦ by
        change rtTotalGen xDA (y ω) i t - prevValue P.initGen (rtTotalGen xDA (y ω)) i t ≤ 1 * 4
        linarith [(hTotBnd i t).2, (hPrevGBnd i t).1],
      fun _ _ ↦ by simp [y, twoBusBenchmarkRT],
      fun _ _ ↦ by simp only [y, twoBusBenchmarkRT]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp [y, twoBusBenchmarkRT],
      fun _ _ ↦ by
        simp only [P, twoBusBenchmarkParams, y, twoBusBenchmarkRT]; split_ifs <;> norm_num⟩
  have hDACostPos : 0 < daCost P xDA := by
    rw [daCost_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [P, twoBusBenchmarkParams, xDA, twoBusBenchmarkDA]; norm_num
  have hSysCostPos : 0 < systemCost P xDA y := by
    rw [systemCost_apply]
    have hRTNonneg : ∀ ω : Fin 2, 0 ≤ rtCost P xDA (y ω) := Fin.forall_fin_two.mpr ⟨by
      simp [rtCost_apply, P, twoBusBenchmarkParams, xDA, y, twoBusBenchmarkDA,
        twoBusBenchmarkRT], by
      rw [rtCost_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [P, twoBusBenchmarkParams, xDA, y, twoBusBenchmarkDA, twoBusBenchmarkRT, h10]⟩
    have hExpNonneg : 0 ≤ ∑ ω : Fin 2, P.prob ω * rtCost P xDA (y ω) :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hPhys.prob_weights.nonneg ω) (hRTNonneg ω)
    linarith
  exact ⟨P, W, xDA, y, hPhys, hCost, hDA, hRT, hDACostPos, hSysCostPos⟩

end NonVacuityWitness

end Papers.arxiv_2312_03868
