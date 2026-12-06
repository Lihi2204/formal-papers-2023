module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Ding, Benjamin Hobbs, "Joint
   Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A
   Bayesian Optimization Approach", arXiv:2306.12644, https://arxiv.org/abs/2306.12644. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for the DRJCC Microgrid Coordination Game

Core mathematical structures, ambiguity sets, objective functionals, feasibility predicates,
KKT complementarity systems, Big-$M$ linearizations, and Bayesian optimization evaluation
definitions for the distributionally robust joint chance-constrained (DRJCC) Stackelberg game
coordinating renewable microgrids in day-ahead and real-time energy and reserve markets
(`arXiv:2306.12644`, formalized under standard Lean axioms).

## Main declarations

- **Market specification & standing assumptions**: `MarketSpec`, `IsWellPosedMarket`.
- **Decision, auxiliary, dual, and Bayesian optimization state records**:
  `ISODecision`, `MGDecision`, `CVaRAux`, `DROAux`, `MPECDuals`, `LinearDRODuals`,
  `BayesianOptState`.
- **Upper-level ISO problem & ambiguity set**: `ambiguitySet`, `isoObjective`, `dropSlack`,
  `mgInjection`, `lineFlow`, `IsPowerBalanced`, `IsReserveAdequate`, `IsThermalCapFeasible`,
  `IsThermalNonneg`, `IsLineLimitFeasible`, `IsISODeterministicFeasible`,
  `underDeliveredReserve`, `contractViolationFun`, `IsDRJCCCompliant`, `IsDRCCCompliant`,
  `epsIndRange`, `IsISOFeasible`, `IsCVaRAsWritten`, `IsCVaRRepaired`.
- **Lower-level microgrid DRO problem**: `mgPrimalComponents`, `mgPrimalPart`, `mgDROPenalty`,
  `mgObjComponents`, `mgObjectiveRepaired`, `IsMGLowerFeasible`, `IsMGPrimalOpt`,
  `IsM2ReformAsWritten`, `mgM2ReformObj`, `IsM2LinearDRO`, `mgLinearDROObj`.
- **MPEC KKT, Big-$M$ linearizations, and linearized objectives**: `IsCompPair`,
  `IsMPECKKTAsWritten`, `IsMPECKKTRepaired`, `IsMPECLinearDROKKT`, `IsMPECFeasibleRepaired`,
  `mpecObjectiveAsWritten`, `mpecObjectiveRepaired`, `mpecLinearDROObjective`,
  `IsMPECOptimalRepaired`, `bigMAsWritten`, `bigMExact`.
- **Bayesian optimization evaluation**: `empiricalJointViolationRate`, `boEvalFun`, `boGridStep`.

## Source correspondence

Corresponds to `root.tex` Section III (`Model formulation`:
subsections `A`–`D`) and Section IV (`Approximating the optimal solutions using Bayesian
optimization`), covering equations labeled `ambiguity set_2`, `objective1`, `power_balance`,
`reserve_balance`, `reserve_upper`, `non-negative`, `power_injection`, `line_limit_1`, `DRJCC`,
`DRCC`, `range`, `convex_constraint_1`–`convex_constraint_4`, `objective2`,
`lower_0`–`lower_4`, `power_balance_LL`, `solar_energy_bid`, `solar_reserve_bid`,
`ps`, `pex`, `rup`, `W`, `eta`, `csc1`–`csc8`, `bigm`, `objective3`, `evaluated_function`,
and `empirical_violation`.

## Formalization Notes

Both as-written and repaired predicates are provided for: (1) the CVaR dual-norm constraint
`convex_constraint_4` (`IsCVaRAsWritten` vs `IsCVaRRepaired`); (2) the lower-level DRO
reformulation `lower_0`–`lower_4` (`IsM2ReformAsWritten` vs `IsM2LinearDRO`); (3) the MPEC
KKT stationarity and complementarity conditions `ps`, `pex`, `csc7`, `csc8`
(`IsMPECKKTAsWritten` vs `IsMPECKKTRepaired`); (4) the Big-$M$ complementarity condition `bigm`
(`bigMAsWritten` vs `bigMExact`); and (5) the linearized MPEC objective `objective3`
(`mpecObjectiveAsWritten` vs `mpecObjectiveRepaired`).
-/

public section

namespace Papers.arxiv_2306_12644

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

/-! ### 1. Market specification and standing assumptions -/

/-- Specification of the DC transmission network, thermal generators, net loads, microgrids,
time horizon, cost and risk parameters, and empirical solar forecast error samples. -/
@[ext]
structure MarketSpec where
  /-- Number of network buses. -/
  nB : ℕ
  /-- Number of transmission lines. -/
  nLN : ℕ
  /-- Number of thermal generators. -/
  nK : ℕ
  /-- Number of passive net loads. -/
  nJ : ℕ
  /-- Number of renewable microgrids. -/
  nMG : ℕ
  /-- Number of market clearing time steps. -/
  nT : ℕ
  /-- Number of historical solar forecast error samples. -/
  nS : ℕ
  /-- Reduced bus susceptance matrix excluding the slack bus. -/
  Bbus : Matrix (Fin (nB - 1)) (Fin (nB - 1)) ℝ
  /-- Line flow susceptance matrix excluding the slack bus. -/
  Bline : Matrix (Fin nLN) (Fin (nB - 1)) ℝ
  /-- Bus-to-thermal-generator incidence matrix. -/
  Cg : Matrix (Fin nB) (Fin nK) ℝ
  /-- Bus-to-net-load incidence matrix. -/
  Cl : Matrix (Fin nB) (Fin nJ) ℝ
  /-- Bus-to-microgrid incidence matrix. -/
  Cmg : Matrix (Fin nB) (Fin nMG) ℝ
  /-- Microgrid quadratic battery degradation cost coefficient. -/
  mgCostquad : Fin nMG → ℝ
  /-- Microgrid reserve provision cost coefficient. -/
  mgCostRes : Fin nMG → ℝ
  /-- Thermal generator quadratic fuel cost coefficient. -/
  genCostQuad : Fin nK → ℝ
  /-- Thermal generator reserve provision cost coefficient. -/
  genCostRes : Fin nK → ℝ
  /-- Microgrid value of lost load (VoLL). -/
  voll : Fin nMG → ℝ
  /-- Thermal generator active power plus reserve capacity limit at each time step. -/
  genCap : Fin nT → Fin nK → ℝ
  /-- System passive net load at each time step. -/
  netLoad : Fin nT → Fin nJ → ℝ
  /-- Local net load of each microgrid at each time step. -/
  mgNetLoad : Fin nT → Fin nMG → ℝ
  /-- System reserve requirement at each time step. -/
  resReq : Fin nT → ℝ
  /-- Thermal flow limit on each transmission line. -/
  lineLimit : Fin nLN → ℝ
  /-- Magnitude of the microgrid lower power limit (charging bound). -/
  psMin : ℝ
  /-- Microgrid upper power limit (discharging/generation bound). -/
  psMax : ℝ
  /-- Maximum fraction of flexible microgrid generation available for reserve provision. -/
  gamma : ℝ
  /-- Maximum allowed under-delivered reserve energy per microgrid contract. -/
  rFupMax : ℝ
  /-- Length of the real-time market clearing interval. -/
  dt : ℝ
  /-- Radius of the 1-Wasserstein ambiguity ball. -/
  nu : ℝ
  /-- Joint contract violation probability budget. -/
  epsJot : ℝ
  /-- Empirical solar forecast error samples in `ℓ₁` space over the horizon. -/
  samples : Fin nS → PiLp 1 (fun _ : Fin nT ↦ ℝ)

/-- Standing well-posedness conditions on a `MarketSpec`: positive dimensions and clearing
interval, nonnegative Wasserstein radius and physical limits, valid joint violation budget
in `(0, 1)`, fraction `gamma ∈ [0, 1]`, strictly positive quadratic cost coefficients, and
nonsingular reduced bus susceptance matrix. -/
@[expose]
def IsWellPosedMarket (M : MarketSpec) : Prop :=
  0 < M.nB ∧ 0 < M.nMG ∧ 0 < M.nT ∧ 0 < M.nS ∧ 0 < M.dt ∧ 0 ≤ M.nu ∧
    M.epsJot ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ k, 0 < M.genCostQuad k) ∧ (∀ k, 0 ≤ M.genCostRes k) ∧
    (∀ i, 0 < M.mgCostquad i) ∧ (∀ i, 0 ≤ M.mgCostRes i) ∧ 0 ≤ M.psMin ∧ 0 ≤ M.psMax ∧
    M.gamma ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ M.rFupMax ∧ (∀ i, 0 ≤ M.voll i) ∧
    (∀ l, 0 ≤ M.lineLimit l) ∧ IsUnit M.Bbus

/-- Definitional unfolding of `IsWellPosedMarket`. -/
theorem isWellPosedMarket_def (M : MarketSpec) :
    IsWellPosedMarket M =
      (0 < M.nB ∧ 0 < M.nMG ∧ 0 < M.nT ∧ 0 < M.nS ∧ 0 < M.dt ∧ 0 ≤ M.nu ∧
        M.epsJot ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ k, 0 < M.genCostQuad k) ∧ (∀ k, 0 ≤ M.genCostRes k) ∧
        (∀ i, 0 < M.mgCostquad i) ∧ (∀ i, 0 ≤ M.mgCostRes i) ∧ 0 ≤ M.psMin ∧ 0 ≤ M.psMax ∧
        M.gamma ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ M.rFupMax ∧ (∀ i, 0 ≤ M.voll i) ∧
        (∀ l, 0 ≤ M.lineLimit l) ∧ IsUnit M.Bbus) :=
  rfl

/-- Equivalence characterization of `IsWellPosedMarket`. -/
@[grind =]
theorem isWellPosedMarket_iff (M : MarketSpec) :
    IsWellPosedMarket M ↔
      0 < M.nB ∧ 0 < M.nMG ∧ 0 < M.nT ∧ 0 < M.nS ∧ 0 < M.dt ∧ 0 ≤ M.nu ∧
        M.epsJot ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ k, 0 < M.genCostQuad k) ∧ (∀ k, 0 ≤ M.genCostRes k) ∧
        (∀ i, 0 < M.mgCostquad i) ∧ (∀ i, 0 ≤ M.mgCostRes i) ∧ 0 ≤ M.psMin ∧ 0 ≤ M.psMax ∧
        M.gamma ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ M.rFupMax ∧ (∀ i, 0 ≤ M.voll i) ∧
        (∀ l, 0 ≤ M.lineLimit l) ∧ IsUnit M.Bbus :=
  Iff.of_eq (isWellPosedMarket_def M)

/-! ### 2. Decision, auxiliary, dual, and Bayesian optimization state records -/

/-- Upper-level ISO market clearing decision variables. -/
@[ext]
structure ISODecision (nK nMG nT : ℕ) where
  /-- Thermal generator active power output at each time step and unit. -/
  Pg : Fin nT → Fin nK → ℝ
  /-- Thermal generator reserve capacity at each time step and unit. -/
  Rg : Fin nT → Fin nK → ℝ
  /-- Reserve bidding price for each microgrid. -/
  piR : Fin nMG → ℝ
  /-- Reserve bidding capacity for each microgrid and time step. -/
  Rup : Fin nMG → Fin nT → ℝ
  /-- Energy bidding price for each microgrid. -/
  piE : Fin nMG → ℝ
  /-- Energy exchange capacity for each microgrid and time step. -/
  Pex : Fin nMG → Fin nT → ℝ

/-- Lower-level microgrid dispatch and bidding decision variables. -/
@[ext]
structure MGDecision (nMG nT : ℕ) where
  /-- Flexible power generation of each microgrid at each time step. -/
  Ps : Fin nMG → Fin nT → ℝ
  /-- Reserve bidding price for each microgrid. -/
  piR : Fin nMG → ℝ
  /-- Reserve bidding capacity for each microgrid and time step. -/
  Rup : Fin nMG → Fin nT → ℝ
  /-- Energy bidding price for each microgrid. -/
  piE : Fin nMG → ℝ
  /-- Energy exchange capacity for each microgrid and time step. -/
  Pex : Fin nMG → Fin nT → ℝ

/-- Auxiliary variables for the upper-level CVaR reformulation of individual DRCCs. -/
@[ext]
structure CVaRAux (nMG nS : ℕ) where
  /-- Threshold auxiliary scalar per microgrid. -/
  etaU : Fin nMG → ℝ
  /-- Dual-norm epigraph variable per microgrid. -/
  lU : Fin nMG → ℝ
  /-- Samplewise hinge slack variable per microgrid and empirical sample. -/
  Wu : Fin nMG → Fin nS → ℝ

/-- Auxiliary variables for the lower-level microgrid DRO reformulation. -/
@[ext]
structure DROAux (nMG nS : ℕ) where
  /-- Dual-norm epigraph variable per microgrid. -/
  lL : Fin nMG → ℝ
  /-- Shift auxiliary scalar per microgrid. -/
  etaL : Fin nMG → ℝ
  /-- Samplewise epigraph slack variable per microgrid and empirical sample. -/
  WL : Fin nMG → Fin nS → ℝ

/-- Dual multipliers for the KKT reformulation of the lower-level microgrid program. -/
@[ext]
structure MPECDuals (nMG nT nS : ℕ) where
  /-- Dual multiplier for the first lower-level DRO sample epigraph inequality. -/
  muDro1 : Fin nMG → Fin nS → ℝ
  /-- Dual multiplier for nonnegativity of the lower-level DRO slack. -/
  muDro2 : Fin nMG → Fin nS → ℝ
  /-- Dual multiplier for the lower dual-norm bound constraint. -/
  muDro3 : Fin nMG → Fin nS → ℝ
  /-- Dual multiplier for the upper dual-norm bound constraint. -/
  muDro4 : Fin nMG → Fin nS → ℝ
  /-- Dual multiplier for the microgrid power balance equality. -/
  muPb : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid lower generation bound. -/
  muDnpl : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid upper generation bound. -/
  muUppl : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid reserve nonnegativity bound. -/
  muDnrl : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid reserve fraction upper bound. -/
  muUprl : Fin nMG → Fin nT → ℝ

/-- Dual multipliers for the repaired linear-DRO KKT system of the lower-level microgrid
program without spurious sample-matrix or free-shift variables. -/
@[ext]
structure LinearDRODuals (nMG nT : ℕ) where
  /-- Dual multiplier for the negative dual-norm component bound `-lL ≤ Δt R^{up} V`. -/
  muDroPos : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the positive dual-norm component bound `Δt R^{up} V ≤ lL`. -/
  muDroNeg : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid power balance equality. -/
  muPb : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid lower generation bound. -/
  muDnpl : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid upper generation bound. -/
  muUppl : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid reserve nonnegativity bound. -/
  muDnrl : Fin nMG → Fin nT → ℝ
  /-- Dual multiplier for the microgrid reserve fraction upper bound. -/
  muUprl : Fin nMG → Fin nT → ℝ

/-- State record for the outer Bayesian optimization loop over individual violation rates. -/
@[ext]
structure BayesianOptState (nMG nT nOS : ℕ) where
  /-- Observed pairs `(ε^{ind}, ε^e)` accumulated across iterations. -/
  history : List ((Fin nMG → ℝ) × ℝ)
  /-- Out-of-sample solar forecast error vectors used to evaluate empirical joint violations. -/
  osSamples : Fin nOS → PiLp 1 (fun _ : Fin nT ↦ ℝ)
  /-- Maximum number of Bayesian optimization iterations. -/
  nIT : ℕ
  /-- Number of discrete grid points for grid-search comparison. -/
  nSch : ℕ

/-! ### 3. Ambiguity set, upper-level ISO objective, and deterministic/chance constraints -/

/-- Empirical 1-Wasserstein ambiguity ball of radius `M.nu` centered at the empirical measure
of `M.samples` in `PiLp 1 (fun _ : Fin M.nT ↦ ℝ)`. -/
@[expose]
noncomputable def ambiguitySet (M : MarketSpec) :
    Set (Measure (PiLp 1 (fun _ : Fin M.nT ↦ ℝ))) :=
  ChanceConstrained.empiricalWassersteinBall 1 Set.univ M.samples M.nu

/-- Definitional unfolding of `ambiguitySet`. -/
theorem ambiguitySet_def (M : MarketSpec) :
    ambiguitySet M = ChanceConstrained.empiricalWassersteinBall 1 Set.univ M.samples M.nu :=
  rfl

/-- Membership characterization for `ambiguitySet`. -/
@[simp, grind =]
theorem mem_ambiguitySet_iff (M : MarketSpec) {P : Measure (PiLp 1 (fun _ : Fin M.nT ↦ ℝ))} :
    P ∈ ambiguitySet M ↔
      P ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ M.samples M.nu := by
  rw [ambiguitySet_def M]

/-- Upper-level ISO total dispatch and microgrid procurement cost objective. -/
@[expose]
def isoObjective (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) : ℝ :=
  (∑ t : Fin M.nT, ∑ k : Fin M.nK,
      (M.genCostQuad k * (M.dt * x.Pg t k) ^ 2 + M.dt * M.genCostRes k * x.Rg t k)) +
    ∑ t : Fin M.nT, ∑ i : Fin M.nMG, M.dt * (x.piR i * x.Rup i t - x.piE i * x.Pex i t)

/-- Definitional unfolding of `isoObjective`. -/
theorem isoObjective_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    isoObjective M x =
      (∑ t : Fin M.nT, ∑ k : Fin M.nK,
          (M.genCostQuad k * (M.dt * x.Pg t k) ^ 2 + M.dt * M.genCostRes k * x.Rg t k)) +
        ∑ t : Fin M.nT, ∑ i : Fin M.nMG,
          M.dt * (x.piR i * x.Rup i t - x.piE i * x.Pex i t) :=
  rfl

/-- Projection of a bus-indexed vector onto the `nB - 1` non-slack buses (treating index
`nB - 1` as the slack bus). -/
@[expose]
def dropSlack {nB : ℕ} (v : Fin nB → ℝ) : Fin (nB - 1) → ℝ :=
  fun b ↦ v ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le nB 1)⟩

/-- Definitional unfolding of `dropSlack`. -/
theorem dropSlack_def {nB : ℕ} (v : Fin nB → ℝ) :
    dropSlack v = fun b ↦ v ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le nB 1)⟩ :=
  rfl

/-- Coordinate evaluation of `dropSlack`. -/
@[simp, grind =]
theorem dropSlack_apply {nB : ℕ} (v : Fin nB → ℝ) (b : Fin (nB - 1)) :
    dropSlack v b = v ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le nB 1)⟩ :=
  rfl

/-- Net nodal power injection vector across all buses at time step `t`. -/
@[expose]
def mgInjection (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) (t : Fin M.nT) :
    Fin M.nB → ℝ :=
  M.Cg.mulVec (fun k ↦ x.Pg t k + x.Rg t k) -
    M.Cmg.mulVec (fun i ↦ x.Pex i t - x.Rup i t) -
    M.Cl.mulVec (M.netLoad t)

/-- Definitional unfolding of `mgInjection`. -/
theorem mgInjection_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) (t : Fin M.nT) :
    mgInjection M x t =
      M.Cg.mulVec (fun k ↦ x.Pg t k + x.Rg t k) -
        M.Cmg.mulVec (fun i ↦ x.Pex i t - x.Rup i t) -
        M.Cl.mulVec (M.netLoad t) :=
  rfl

/-- DC power flow vector across transmission lines at time step `t`. -/
@[expose]
noncomputable def lineFlow (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) (t : Fin M.nT) :
    Fin M.nLN → ℝ :=
  (M.Bline * M.Bbus⁻¹).mulVec (dropSlack (mgInjection M x t))

/-- Definitional unfolding of `lineFlow`. -/
theorem lineFlow_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) (t : Fin M.nT) :
    lineFlow M x t = (M.Bline * M.Bbus⁻¹).mulVec (dropSlack (mgInjection M x t)) :=
  rfl

/-- System-wide active power balance at every time step. -/
@[expose]
def IsPowerBalanced (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) : Prop :=
  ∀ t : Fin M.nT,
    (∑ k : Fin M.nK, x.Pg t k) + (∑ i : Fin M.nMG, x.Pex i t) = ∑ j : Fin M.nJ, M.netLoad t j

/-- Definitional unfolding of `IsPowerBalanced`. -/
theorem isPowerBalanced_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsPowerBalanced M x =
      ∀ t : Fin M.nT,
        (∑ k : Fin M.nK, x.Pg t k) + (∑ i : Fin M.nMG, x.Pex i t) =
          ∑ j : Fin M.nJ, M.netLoad t j :=
  rfl

/-- Equivalence characterization of `IsPowerBalanced`. -/
@[grind =]
theorem isPowerBalanced_iff (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsPowerBalanced M x ↔
      ∀ t : Fin M.nT,
        (∑ k : Fin M.nK, x.Pg t k) + (∑ i : Fin M.nMG, x.Pex i t) =
          ∑ j : Fin M.nJ, M.netLoad t j :=
  Iff.of_eq (isPowerBalanced_def M x)

/-- System-wide reserve adequacy at every time step. -/
@[expose]
def IsReserveAdequate (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) : Prop :=
  ∀ t : Fin M.nT, M.resReq t ≤ (∑ k : Fin M.nK, x.Rg t k) + (∑ i : Fin M.nMG, x.Rup i t)

/-- Definitional unfolding of `IsReserveAdequate`. -/
theorem isReserveAdequate_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsReserveAdequate M x =
      ∀ t : Fin M.nT, M.resReq t ≤ (∑ k : Fin M.nK, x.Rg t k) + (∑ i : Fin M.nMG, x.Rup i t) :=
  rfl

/-- Equivalence characterization of `IsReserveAdequate`. -/
@[grind =]
theorem isReserveAdequate_iff (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsReserveAdequate M x ↔
      ∀ t : Fin M.nT, M.resReq t ≤ (∑ k : Fin M.nK, x.Rg t k) + (∑ i : Fin M.nMG, x.Rup i t) :=
  Iff.of_eq (isReserveAdequate_def M x)

/-- Thermal generator combined energy and reserve capacity limit at every time step and unit. -/
@[expose]
def IsThermalCapFeasible (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) : Prop :=
  ∀ t : Fin M.nT, ∀ k : Fin M.nK, x.Pg t k + x.Rg t k ≤ M.genCap t k

/-- Definitional unfolding of `IsThermalCapFeasible`. -/
theorem isThermalCapFeasible_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsThermalCapFeasible M x =
      ∀ t : Fin M.nT, ∀ k : Fin M.nK, x.Pg t k + x.Rg t k ≤ M.genCap t k :=
  rfl

/-- Equivalence characterization of `IsThermalCapFeasible`. -/
@[grind =]
theorem isThermalCapFeasible_iff (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsThermalCapFeasible M x ↔
      ∀ t : Fin M.nT, ∀ k : Fin M.nK, x.Pg t k + x.Rg t k ≤ M.genCap t k :=
  Iff.of_eq (isThermalCapFeasible_def M x)

/-- Nonnegativity of thermal generator energy and reserve schedules. -/
@[expose]
def IsThermalNonneg {nK nMG nT : ℕ} (x : ISODecision nK nMG nT) : Prop :=
  (∀ t : Fin nT, ∀ k : Fin nK, 0 ≤ x.Pg t k) ∧ ∀ t : Fin nT, ∀ k : Fin nK, 0 ≤ x.Rg t k

/-- Definitional unfolding of `IsThermalNonneg`. -/
theorem isThermalNonneg_def {nK nMG nT : ℕ} (x : ISODecision nK nMG nT) :
    IsThermalNonneg x =
      ((∀ t : Fin nT, ∀ k : Fin nK, 0 ≤ x.Pg t k) ∧
        ∀ t : Fin nT, ∀ k : Fin nK, 0 ≤ x.Rg t k) :=
  rfl

/-- Equivalence characterization of `IsThermalNonneg`. -/
@[grind =]
theorem isThermalNonneg_iff {nK nMG nT : ℕ} (x : ISODecision nK nMG nT) :
    IsThermalNonneg x ↔
      (∀ t : Fin nT, ∀ k : Fin nK, 0 ≤ x.Pg t k) ∧
        ∀ t : Fin nT, ∀ k : Fin nK, 0 ≤ x.Rg t k :=
  Iff.of_eq (isThermalNonneg_def x)

/-- Transmission line thermal flow bounds across all lines and time steps. -/
@[expose]
def IsLineLimitFeasible (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) : Prop :=
  ∀ t : Fin M.nT, ∀ l : Fin M.nLN, |lineFlow M x t l| ≤ M.lineLimit l

/-- Definitional unfolding of `IsLineLimitFeasible`. -/
theorem isLineLimitFeasible_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsLineLimitFeasible M x = ∀ t : Fin M.nT, ∀ l : Fin M.nLN, |lineFlow M x t l| ≤ M.lineLimit l :=
  rfl

/-- Equivalence characterization of `IsLineLimitFeasible`. -/
@[grind =]
theorem isLineLimitFeasible_iff (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsLineLimitFeasible M x ↔
      ∀ t : Fin M.nT, ∀ l : Fin M.nLN, |lineFlow M x t l| ≤ M.lineLimit l :=
  Iff.of_eq (isLineLimitFeasible_def M x)

/-- Combined deterministic upper-level ISO constraints: power balance, reserve adequacy,
thermal capacity and nonnegativity, and DC transmission line limits. -/
@[expose]
def IsISODeterministicFeasible (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) : Prop :=
  IsPowerBalanced M x ∧ IsReserveAdequate M x ∧ IsThermalCapFeasible M x ∧
    IsThermalNonneg x ∧ IsLineLimitFeasible M x

/-- Definitional unfolding of `IsISODeterministicFeasible`. -/
theorem isISODeterministicFeasible_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsISODeterministicFeasible M x =
      (IsPowerBalanced M x ∧ IsReserveAdequate M x ∧ IsThermalCapFeasible M x ∧
        IsThermalNonneg x ∧ IsLineLimitFeasible M x) :=
  rfl

/-- Equivalence characterization of `IsISODeterministicFeasible`. -/
@[grind =]
theorem isISODeterministicFeasible_iff (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsISODeterministicFeasible M x ↔
      IsPowerBalanced M x ∧ IsReserveAdequate M x ∧ IsThermalCapFeasible M x ∧
        IsThermalNonneg x ∧ IsLineLimitFeasible M x :=
  Iff.of_eq (isISODeterministicFeasible_def M x)

/-- Under-delivered reserve energy of a microgrid under solar forecast error realization `ζ`. -/
@[expose]
def underDeliveredReserve (M : MarketSpec) (Rup_i : Fin M.nT → ℝ)
    (ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ)) : ℝ :=
  ∑ t : Fin M.nT, M.dt * ζ t * Rup_i t

/-- Definitional unfolding of `underDeliveredReserve`. -/
theorem underDeliveredReserve_def (M : MarketSpec) (Rup_i : Fin M.nT → ℝ)
    (ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ)) :
    underDeliveredReserve M Rup_i ζ = ∑ t : Fin M.nT, M.dt * ζ t * Rup_i t :=
  rfl

/-- Evaluation of `underDeliveredReserve`. -/
@[simp, grind =]
theorem underDeliveredReserve_apply (M : MarketSpec) (Rup_i : Fin M.nT → ℝ)
    (ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ)) :
    underDeliveredReserve M Rup_i ζ = ∑ t : Fin M.nT, M.dt * ζ t * Rup_i t :=
  rfl

/-- Contract violation residual `underDeliveredReserve M (R i) ζ - M.rFupMax` for microgrid `i`
under forecast error `ζ`. -/
@[expose]
def contractViolationFun (M : MarketSpec) :
    Fin M.nMG → (Fin M.nMG → Fin M.nT → ℝ) → PiLp 1 (fun _ : Fin M.nT ↦ ℝ) → ℝ :=
  fun i R ζ ↦ underDeliveredReserve M (R i) ζ - M.rFupMax

/-- Definitional unfolding of `contractViolationFun`. -/
theorem contractViolationFun_def (M : MarketSpec) :
    contractViolationFun M =
      fun i R ζ ↦ underDeliveredReserve M (R i) ζ - M.rFupMax :=
  rfl

/-- Pointwise evaluation of `contractViolationFun`. -/
@[simp, grind =]
theorem contractViolationFun_apply (M : MarketSpec) (i : Fin M.nMG)
    (R : Fin M.nMG → Fin M.nT → ℝ) (ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ)) :
    contractViolationFun M i R ζ = underDeliveredReserve M (R i) ζ - M.rFupMax :=
  rfl

/-- Distributionally robust joint chance-constraint compliance over the empirical 1-Wasserstein
ambiguity ball with joint violation budget `M.epsJot`. -/
@[expose]
def IsDRJCCCompliant (M : MarketSpec) (Rup : Fin M.nMG → Fin M.nT → ℝ) : Prop :=
  ChanceConstrained.IsDRJCCFeasible (ambiguitySet M) (contractViolationFun M) M.epsJot Rup

/-- Definitional unfolding of `IsDRJCCCompliant`. -/
theorem isDRJCCCompliant_def (M : MarketSpec) (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    IsDRJCCCompliant M Rup =
      ChanceConstrained.IsDRJCCFeasible (ambiguitySet M) (contractViolationFun M) M.epsJot Rup :=
  rfl

/-- Equivalence characterization of `IsDRJCCCompliant`. -/
@[grind =]
theorem isDRJCCCompliant_iff (M : MarketSpec) (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    IsDRJCCCompliant M Rup ↔
      ∀ P ∈ ambiguitySet M,
        1 - M.epsJot ≤
          P.real {ζ | ∀ i : Fin M.nMG, underDeliveredReserve M (Rup i) ζ ≤ M.rFupMax} := by
  simp only [isDRJCCCompliant_def M, ChanceConstrained.isDRJCCFeasible_iff,
    ChanceConstrained.isMeasureJCCFeasible_iff, ChanceConstrained.jointSatisfiedEvent_def,
    ChanceConstrained.jointSatisfied_iff, contractViolationFun_apply, sub_nonpos]

/-- Individual distributionally robust chance-constraint compliance for microgrid `i` at
individual violation budget `epsInd_i`. -/
@[expose]
def IsDRCCCompliant (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ) (epsInd_i : ℝ) :
    Prop :=
  ChanceConstrained.IsDRJCCFeasible (ambiguitySet M)
    (fun (_ : Fin 1) (R : Fin M.nT → ℝ) ζ ↦ contractViolationFun M i (fun _ ↦ R) ζ)
    epsInd_i Rup_i

/-- Definitional unfolding of `IsDRCCCompliant`. -/
theorem isDRCCCompliant_def (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ)
    (epsInd_i : ℝ) :
    IsDRCCCompliant M i Rup_i epsInd_i =
      ChanceConstrained.IsDRJCCFeasible (ambiguitySet M)
        (fun (_ : Fin 1) (R : Fin M.nT → ℝ) ζ ↦ contractViolationFun M i (fun _ ↦ R) ζ)
        epsInd_i Rup_i :=
  rfl

/-- Equivalence characterization of `IsDRCCCompliant`. -/
@[grind =]
theorem isDRCCCompliant_iff (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ)
    (epsInd_i : ℝ) :
    IsDRCCCompliant M i Rup_i epsInd_i ↔
      ∀ P ∈ ambiguitySet M,
        1 - epsInd_i ≤ P.real {ζ | underDeliveredReserve M Rup_i ζ ≤ M.rFupMax} := by
  simp only [isDRCCCompliant_def, ChanceConstrained.isDRJCCFeasible_iff,
    ChanceConstrained.isMeasureJCCFeasible_iff, ChanceConstrained.jointSatisfiedEvent_def,
    ChanceConstrained.jointSatisfied_iff, contractViolationFun_apply, sub_nonpos]
  exact forall₂_congr fun P _ ↦ by
    have heq : {ζ | ∀ (_ : Fin 1), underDeliveredReserve M Rup_i ζ ≤ M.rFupMax} =
        {ζ | underDeliveredReserve M Rup_i ζ ≤ M.rFupMax} := by
      ext ζ; simp
    rw [heq]

/-- Exploration interval `[epsJot / nMG, epsJot]` for individual contract violation rates. -/
@[expose]
noncomputable def epsIndRange (epsJot : ℝ) (nMG : ℕ) : Set ℝ :=
  Set.Icc (epsJot / (nMG : ℝ)) epsJot

/-- Definitional unfolding of `epsIndRange`. -/
theorem epsIndRange_def (epsJot : ℝ) (nMG : ℕ) :
    epsIndRange epsJot nMG = Set.Icc (epsJot / (nMG : ℝ)) epsJot :=
  rfl

/-- Membership characterization for `epsIndRange`. -/
@[grind =]
theorem mem_epsIndRange_iff {epsJot : ℝ} {nMG : ℕ} {eps : ℝ} :
    eps ∈ epsIndRange epsJot nMG ↔ epsJot / (nMG : ℝ) ≤ eps ∧ eps ≤ epsJot :=
  Iff.rfl

/-- Full upper-level ISO feasibility: deterministic network and dispatch constraints together with
DRJCC reserve compliance. -/
@[expose]
def IsISOFeasible (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) : Prop :=
  IsISODeterministicFeasible M x ∧ IsDRJCCCompliant M x.Rup

/-- Definitional unfolding of `IsISOFeasible`. -/
theorem isISOFeasible_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsISOFeasible M x = (IsISODeterministicFeasible M x ∧ IsDRJCCCompliant M x.Rup) :=
  rfl

/-- Equivalence characterization of `IsISOFeasible`. -/
@[grind =]
theorem isISOFeasible_iff (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) :
    IsISOFeasible M x ↔ IsISODeterministicFeasible M x ∧ IsDRJCCCompliant M x.Rup :=
  Iff.of_eq (isISOFeasible_def M x)

/-- As-written CVaR convex reformulation constraints from the source paper, using the
sample-dependent Euclidean norm `‖Δt s (R_i^{up})ᵀ‖ ≤ l_i^u`. -/
@[expose]
def IsCVaRAsWritten (M : MarketSpec) (Rup : Fin M.nMG → Fin M.nT → ℝ)
    (epsInd : Fin M.nMG → ℝ) (c : CVaRAux M.nMG M.nS) : Prop :=
  ∀ i : Fin M.nMG,
    0 ≤ -c.etaU i - (epsInd i)⁻¹ * (M.nu * c.lU i + (∑ s : Fin M.nS, c.Wu i s) / (M.nS : ℝ)) ∧
    (∀ s : Fin M.nS,
      0 ≤ c.Wu i s - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup i t) + M.rFupMax + c.etaU i) ∧
    (∀ s : Fin M.nS, 0 ≤ c.Wu i s) ∧
    ‖WithLp.toLp 2 (fun s : Fin M.nS ↦ M.dt * ∑ t : Fin M.nT, M.samples s t * Rup i t)‖ ≤ c.lU i

/-- Definitional unfolding of `IsCVaRAsWritten`. -/
theorem isCVaRAsWritten_def (M : MarketSpec) (Rup : Fin M.nMG → Fin M.nT → ℝ)
    (epsInd : Fin M.nMG → ℝ) (c : CVaRAux M.nMG M.nS) :
    IsCVaRAsWritten M Rup epsInd c =
      ∀ i : Fin M.nMG,
        0 ≤ -c.etaU i -
            (epsInd i)⁻¹ * (M.nu * c.lU i + (∑ s : Fin M.nS, c.Wu i s) / (M.nS : ℝ)) ∧
        (∀ s : Fin M.nS,
          0 ≤ c.Wu i s - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup i t) +
            M.rFupMax + c.etaU i) ∧
        (∀ s : Fin M.nS, 0 ≤ c.Wu i s) ∧
        ‖WithLp.toLp 2 (fun s : Fin M.nS ↦ M.dt * ∑ t : Fin M.nT, M.samples s t * Rup i t)‖ ≤
          c.lU i :=
  rfl

/-- Repaired CVaR convex reformulation of the individual DRCCs using the dual `ℓ∞` norm
`‖WithLp.toLp ⊤ (fun t ↦ M.dt * Rup i t)‖ ≤ c.lU i` conjugate to the `ℓ₁` Wasserstein metric. -/
@[expose]
def IsCVaRRepaired (M : MarketSpec) (Rup : Fin M.nMG → Fin M.nT → ℝ)
    (epsInd : Fin M.nMG → ℝ) (c : CVaRAux M.nMG M.nS) : Prop :=
  ∀ i : Fin M.nMG,
    0 ≤ -c.etaU i - (epsInd i)⁻¹ * (M.nu * c.lU i + (∑ s : Fin M.nS, c.Wu i s) / (M.nS : ℝ)) ∧
    (∀ s : Fin M.nS,
      0 ≤ c.Wu i s - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup i t) + M.rFupMax + c.etaU i) ∧
    (∀ s : Fin M.nS, 0 ≤ c.Wu i s) ∧
    ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup i t)‖ ≤ c.lU i

/-- Definitional unfolding of `IsCVaRRepaired`. -/
theorem isCVaRRepaired_def (M : MarketSpec) (Rup : Fin M.nMG → Fin M.nT → ℝ)
    (epsInd : Fin M.nMG → ℝ) (c : CVaRAux M.nMG M.nS) :
    IsCVaRRepaired M Rup epsInd c =
      ∀ i : Fin M.nMG,
        0 ≤ -c.etaU i -
            (epsInd i)⁻¹ * (M.nu * c.lU i + (∑ s : Fin M.nS, c.Wu i s) / (M.nS : ℝ)) ∧
        (∀ s : Fin M.nS,
          0 ≤ c.Wu i s - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup i t) +
            M.rFupMax + c.etaU i) ∧
        (∀ s : Fin M.nS, 0 ≤ c.Wu i s) ∧
        ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup i t)‖ ≤ c.lU i :=
  rfl

/-! ### 4. Lower-level microgrid DRO problem -/

/-- Deterministic first-stage part of microgrid `i`'s objective given prices and schedules. -/
@[expose]
def mgPrimalComponents (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) : ℝ :=
  ∑ t : Fin M.nT,
    (M.mgCostquad i * (M.dt * Ps_i t) ^ 2 + M.dt * M.mgCostRes i * Rup_i t +
      M.dt * piE_i * Pex_i t - M.dt * piR_i * Rup_i t)

/-- Definitional unfolding of `mgPrimalComponents`. -/
theorem mgPrimalComponents_def (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) :
    mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i =
      ∑ t : Fin M.nT,
        (M.mgCostquad i * (M.dt * Ps_i t) ^ 2 + M.dt * M.mgCostRes i * Rup_i t +
          M.dt * piE_i * Pex_i t - M.dt * piR_i * Rup_i t) :=
  rfl

/-- Deterministic first-stage part of microgrid `i`'s objective evaluated on `MGDecision`. -/
@[expose]
def mgPrimalPart (M : MarketSpec) (i : Fin M.nMG) (y : MGDecision M.nMG M.nT) : ℝ :=
  mgPrimalComponents M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i)

/-- Definitional unfolding of `mgPrimalPart`. -/
theorem mgPrimalPart_def (M : MarketSpec) (i : Fin M.nMG) (y : MGDecision M.nMG M.nT) :
    mgPrimalPart M i y =
      mgPrimalComponents M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) :=
  rfl

/-- Worst-case expected involuntary load-shedding penalty of microgrid `i` over the empirical
1-Wasserstein ambiguity ball. -/
@[expose]
noncomputable def mgDROPenalty (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ) : ℝ :=
  sSup ((fun P ↦ ∫ ζ, M.voll i * underDeliveredReserve M Rup_i ζ ∂P) '' ambiguitySet M)

/-- Definitional unfolding of `mgDROPenalty`. -/
theorem mgDROPenalty_def (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ) :
    mgDROPenalty M i Rup_i =
      sSup ((fun P ↦ ∫ ζ, M.voll i * underDeliveredReserve M Rup_i ζ ∂P) '' ambiguitySet M) :=
  rfl

/-- Repaired two-stage DRO objective of microgrid `i` given prices and dispatch schedules. -/
@[expose]
noncomputable def mgObjComponents (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) : ℝ :=
  mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i + mgDROPenalty M i Rup_i

/-- Definitional unfolding of `mgObjComponents`. -/
theorem mgObjComponents_def (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) :
    mgObjComponents M i piR_i piE_i Ps_i Pex_i Rup_i =
      mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i + mgDROPenalty M i Rup_i :=
  rfl

/-- Repaired two-stage DRO objective of microgrid `i` evaluated on `MGDecision`. -/
@[expose]
noncomputable def mgObjectiveRepaired (M : MarketSpec) (i : Fin M.nMG)
    (y : MGDecision M.nMG M.nT) : ℝ :=
  mgObjComponents M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i)

/-- Definitional unfolding of `mgObjectiveRepaired`. -/
theorem mgObjectiveRepaired_def (M : MarketSpec) (i : Fin M.nMG) (y : MGDecision M.nMG M.nT) :
    mgObjectiveRepaired M i y =
      mgPrimalPart M i y + mgDROPenalty M i (y.Rup i) :=
  rfl

/-- Lower-level primal feasibility for microgrid `i`: local power balance, flexible generation
limits, and reserve bidding bounds. -/
@[expose]
def IsMGLowerFeasible (M : MarketSpec) (i : Fin M.nMG)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) : Prop :=
  (∀ t : Fin M.nT, Pex_i t + Ps_i t = M.mgNetLoad t i) ∧
    (∀ t : Fin M.nT, -M.psMin ≤ Ps_i t ∧ Ps_i t ≤ M.psMax) ∧
    (∀ t : Fin M.nT, 0 ≤ Rup_i t ∧ Rup_i t ≤ M.gamma * Ps_i t)

/-- Definitional unfolding of `IsMGLowerFeasible`. -/
theorem isMGLowerFeasible_def (M : MarketSpec) (i : Fin M.nMG)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) :
    IsMGLowerFeasible M i Ps_i Pex_i Rup_i =
      ((∀ t : Fin M.nT, Pex_i t + Ps_i t = M.mgNetLoad t i) ∧
        (∀ t : Fin M.nT, -M.psMin ≤ Ps_i t ∧ Ps_i t ≤ M.psMax) ∧
        (∀ t : Fin M.nT, 0 ≤ Rup_i t ∧ Rup_i t ≤ M.gamma * Ps_i t)) :=
  rfl

/-- Equivalence characterization of `IsMGLowerFeasible`. -/
@[grind =]
theorem isMGLowerFeasible_iff (M : MarketSpec) (i : Fin M.nMG)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) :
    IsMGLowerFeasible M i Ps_i Pex_i Rup_i ↔
      (∀ t : Fin M.nT, Pex_i t + Ps_i t = M.mgNetLoad t i) ∧
        (∀ t : Fin M.nT, -M.psMin ≤ Ps_i t ∧ Ps_i t ≤ M.psMax) ∧
        (∀ t : Fin M.nT, 0 ≤ Rup_i t ∧ Rup_i t ≤ M.gamma * Ps_i t) :=
  Iff.of_eq (isMGLowerFeasible_def M i Ps_i Pex_i Rup_i)

/-- Primal optimality of microgrid `i`'s dispatch and reserve schedule given clearing prices
`(y.piR i, y.piE i)`. -/
@[expose]
def IsMGPrimalOpt (M : MarketSpec) (i : Fin M.nMG) (y : MGDecision M.nMG M.nT) : Prop :=
  IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧
    ∀ Ps' Pex' Rup', IsMGLowerFeasible M i Ps' Pex' Rup' →
      mgObjectiveRepaired M i y ≤ mgObjComponents M i (y.piR i) (y.piE i) Ps' Pex' Rup'

/-- Definitional unfolding of `IsMGPrimalOpt`. -/
theorem isMGPrimalOpt_def (M : MarketSpec) (i : Fin M.nMG) (y : MGDecision M.nMG M.nT) :
    IsMGPrimalOpt M i y =
      (IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧
        ∀ Ps' Pex' Rup', IsMGLowerFeasible M i Ps' Pex' Rup' →
          mgObjectiveRepaired M i y ≤ mgObjComponents M i (y.piR i) (y.piE i) Ps' Pex' Rup') :=
  rfl

/-- As-written auxiliary DRO constraints for microgrid `i` from the source paper, containing
the free shift variable `etaL i` and sample-dependent dual-norm inequalities. -/
@[expose]
def IsM2ReformAsWritten (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ)
    (d : DROAux M.nMG M.nS) : Prop :=
  (∀ s : Fin M.nS,
    0 ≤ d.WL i s - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i + d.etaL i) ∧
  (∀ s : Fin M.nS, 0 ≤ d.WL i s) ∧
  (∀ s : Fin M.nS, 0 ≤ M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i + d.lL i) ∧
  (∀ s : Fin M.nS, M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i - d.lL i ≤ 0)

/-- Definitional unfolding of `IsM2ReformAsWritten`. -/
theorem isM2ReformAsWritten_def (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ)
    (d : DROAux M.nMG M.nS) :
    IsM2ReformAsWritten M i Rup_i d =
      ((∀ s : Fin M.nS,
          0 ≤ d.WL i s - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i + d.etaL i) ∧
        (∀ s : Fin M.nS, 0 ≤ d.WL i s) ∧
        (∀ s : Fin M.nS,
          0 ≤ M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i + d.lL i) ∧
        (∀ s : Fin M.nS,
          M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i - d.lL i ≤ 0)) :=
  rfl

/-- As-written reformulated microgrid objective using auxiliary variables `lL_i` and `WL_i`. -/
@[expose]
noncomputable def mgM2ReformObj (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) (WL_i : Fin M.nS → ℝ) : ℝ :=
  mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i +
    (M.nu * lL_i + (∑ s : Fin M.nS, WL_i s) / (M.nS : ℝ))

/-- Definitional unfolding of `mgM2ReformObj`. -/
theorem mgM2ReformObj_def (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) (WL_i : Fin M.nS → ℝ) :
    mgM2ReformObj M i piR_i piE_i Ps_i Pex_i Rup_i lL_i WL_i =
      mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i +
        (M.nu * lL_i + (∑ s : Fin M.nS, WL_i s) / (M.nS : ℝ)) :=
  rfl

/-- Exact dual-norm constraint for the linear 1-Wasserstein DRO reformulation of microgrid `i`. -/
@[expose]
noncomputable def IsM2LinearDRO (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ)
    (lL_i : ℝ) : Prop :=
  ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i)‖ ≤ lL_i

/-- Definitional unfolding of `IsM2LinearDRO`. -/
theorem isM2LinearDRO_def (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    IsM2LinearDRO M i Rup_i lL_i =
      (‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i)‖ ≤ lL_i) :=
  rfl

/-- Equivalence characterization of `IsM2LinearDRO`. -/
@[simp, grind =]
theorem isM2LinearDRO_iff (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    IsM2LinearDRO M i Rup_i lL_i ↔
      ‖WithLp.toLp ⊤ (fun t : Fin M.nT ↦ M.dt * Rup_i t * M.voll i)‖ ≤ lL_i :=
  Iff.of_eq (isM2LinearDRO_def M i Rup_i lL_i)

/-- Exact linear-DRO reformulation objective for microgrid `i` under the empirical 1-Wasserstein
ambiguity ball. -/
@[expose]
noncomputable def mgLinearDROObj (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) : ℝ :=
  mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i + M.nu * lL_i +
    (M.nS : ℝ)⁻¹ * ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M Rup_i (M.samples s)

/-- Definitional unfolding of `mgLinearDROObj`. -/
theorem mgLinearDROObj_def (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    mgLinearDROObj M i piR_i piE_i Ps_i Pex_i Rup_i lL_i =
      mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i + M.nu * lL_i +
        (M.nS : ℝ)⁻¹ * ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M Rup_i (M.samples s) :=
  rfl

/-! ### 5. MPEC KKT conditions, Big-M linearizations, and linearized objectives -/

/-- Complementary slackness pair `0 ≤ a ⊥ b ≥ 0`, i.e., `0 ≤ a ∧ 0 ≤ b ∧ a * b = 0`. -/
@[expose]
def IsCompPair (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a * b = 0

/-- Definitional unfolding of `IsCompPair`. -/
theorem isCompPair_def (a b : ℝ) : IsCompPair a b = (0 ≤ a ∧ 0 ≤ b ∧ a * b = 0) :=
  rfl

/-- Equivalence characterization of `IsCompPair`. -/
@[grind =]
theorem isCompPair_iff (a b : ℝ) : IsCompPair a b ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 :=
  Iff.rfl

/-- As-written MPEC KKT stationarity, primal balance, and complementarity conditions for all
microgrids, matching the literal equations of the source paper (with `2 Δt m^s P^s`,
`π^e + μ^{pb} = 0`, and `μ^{dnpl}`/`μ^{uppl}` in the final two complementarity lines). -/
@[expose]
def IsMPECKKTAsWritten (M : MarketSpec) (y : MGDecision M.nMG M.nT) (d : DROAux M.nMG M.nS)
    (mu : MPECDuals M.nMG M.nT M.nS) : Prop :=
  ∀ i : Fin M.nMG,
    (∀ t : Fin M.nT,
      2 * M.dt * M.mgCostquad i * y.Ps i t + mu.muPb i t - mu.muDnpl i t + mu.muUppl i t -
        M.gamma * mu.muUprl i t = 0) ∧
    (∀ t : Fin M.nT, y.piE i + mu.muPb i t = 0) ∧
    (∀ t : Fin M.nT,
      M.dt * (M.mgCostRes i - y.piR i) +
        M.dt * M.voll i *
          (∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) -
        mu.muDnrl i t + mu.muUprl i t = 0) ∧
    (M.nu - ∑ s : Fin M.nS, mu.muDro3 i s - ∑ s : Fin M.nS, mu.muDro4 i s = 0) ∧
    (∀ s : Fin M.nS, (M.nS : ℝ)⁻¹ - mu.muDro1 i s - mu.muDro2 i s = 0) ∧
    (∑ s : Fin M.nS, mu.muDro1 i s = 0) ∧
    (∀ t : Fin M.nT, y.Pex i t + y.Ps i t = M.mgNetLoad t i) ∧
    (∀ s : Fin M.nS,
      IsCompPair (d.WL i s - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i +
        d.etaL i) (mu.muDro1 i s)) ∧
    (∀ s : Fin M.nS, IsCompPair (d.WL i s) (mu.muDro2 i s)) ∧
    (∀ s : Fin M.nS,
      IsCompPair (M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i + d.lL i)
        (mu.muDro3 i s)) ∧
    (∀ s : Fin M.nS,
      IsCompPair (d.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i)
        (mu.muDro4 i s)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.psMax - y.Ps i t) (mu.muUppl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.psMin + y.Ps i t) (mu.muDnpl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (y.Rup i t) (mu.muDnpl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.gamma * y.Ps i t - y.Rup i t) (mu.muUppl i t))

/-- Definitional unfolding of `IsMPECKKTAsWritten`. -/
theorem isMPECKKTAsWritten_def (M : MarketSpec) (y : MGDecision M.nMG M.nT)
    (d : DROAux M.nMG M.nS) (mu : MPECDuals M.nMG M.nT M.nS) :
    IsMPECKKTAsWritten M y d mu =
      ∀ i : Fin M.nMG,
        (∀ t : Fin M.nT,
          2 * M.dt * M.mgCostquad i * y.Ps i t + mu.muPb i t - mu.muDnpl i t + mu.muUppl i t -
            M.gamma * mu.muUprl i t = 0) ∧
        (∀ t : Fin M.nT, y.piE i + mu.muPb i t = 0) ∧
        (∀ t : Fin M.nT,
          M.dt * (M.mgCostRes i - y.piR i) +
            M.dt * M.voll i *
              (∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) -
            mu.muDnrl i t + mu.muUprl i t = 0) ∧
        (M.nu - ∑ s : Fin M.nS, mu.muDro3 i s - ∑ s : Fin M.nS, mu.muDro4 i s = 0) ∧
        (∀ s : Fin M.nS, (M.nS : ℝ)⁻¹ - mu.muDro1 i s - mu.muDro2 i s = 0) ∧
        (∑ s : Fin M.nS, mu.muDro1 i s = 0) ∧
        (∀ t : Fin M.nT, y.Pex i t + y.Ps i t = M.mgNetLoad t i) ∧
        (∀ s : Fin M.nS,
          IsCompPair (d.WL i s - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i +
            d.etaL i) (mu.muDro1 i s)) ∧
        (∀ s : Fin M.nS, IsCompPair (d.WL i s) (mu.muDro2 i s)) ∧
        (∀ s : Fin M.nS,
          IsCompPair (M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i + d.lL i)
            (mu.muDro3 i s)) ∧
        (∀ s : Fin M.nS,
          IsCompPair (d.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i)
            (mu.muDro4 i s)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.psMax - y.Ps i t) (mu.muUppl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.psMin + y.Ps i t) (mu.muDnpl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (y.Rup i t) (mu.muDnpl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.gamma * y.Ps i t - y.Rup i t) (mu.muUppl i t)) :=
  rfl

/-- Repaired MPEC KKT conditions for the reformulated lower-level microgrid program: fixes the
stationarity factors `2 (Δt)^2 m^s P^s` and `Δt π^e + μ^{pb} = 0`, and corrects the reserve
complementarity multipliers to `μ^{dnrl}` and `μ^{uprl}`. -/
@[expose]
def IsMPECKKTRepaired (M : MarketSpec) (y : MGDecision M.nMG M.nT) (d : DROAux M.nMG M.nS)
    (mu : MPECDuals M.nMG M.nT M.nS) : Prop :=
  ∀ i : Fin M.nMG,
    (∀ t : Fin M.nT,
      2 * M.dt ^ 2 * M.mgCostquad i * y.Ps i t + mu.muPb i t - mu.muDnpl i t + mu.muUppl i t -
        M.gamma * mu.muUprl i t = 0) ∧
    (∀ t : Fin M.nT, M.dt * y.piE i + mu.muPb i t = 0) ∧
    (∀ t : Fin M.nT,
      M.dt * (M.mgCostRes i - y.piR i) +
        M.dt * M.voll i *
          (∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) -
        mu.muDnrl i t + mu.muUprl i t = 0) ∧
    (M.nu - ∑ s : Fin M.nS, mu.muDro3 i s - ∑ s : Fin M.nS, mu.muDro4 i s = 0) ∧
    (∀ s : Fin M.nS, (M.nS : ℝ)⁻¹ - mu.muDro1 i s - mu.muDro2 i s = 0) ∧
    (∑ s : Fin M.nS, mu.muDro1 i s = 0) ∧
    (∀ t : Fin M.nT, y.Pex i t + y.Ps i t = M.mgNetLoad t i) ∧
    (∀ s : Fin M.nS,
      IsCompPair (d.WL i s - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i +
        d.etaL i) (mu.muDro1 i s)) ∧
    (∀ s : Fin M.nS, IsCompPair (d.WL i s) (mu.muDro2 i s)) ∧
    (∀ s : Fin M.nS,
      IsCompPair (M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i + d.lL i)
        (mu.muDro3 i s)) ∧
    (∀ s : Fin M.nS,
      IsCompPair (d.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i)
        (mu.muDro4 i s)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.psMax - y.Ps i t) (mu.muUppl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.psMin + y.Ps i t) (mu.muDnpl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (y.Rup i t) (mu.muDnrl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.gamma * y.Ps i t - y.Rup i t) (mu.muUprl i t))

/-- Definitional unfolding of `IsMPECKKTRepaired`. -/
theorem isMPECKKTRepaired_def (M : MarketSpec) (y : MGDecision M.nMG M.nT)
    (d : DROAux M.nMG M.nS) (mu : MPECDuals M.nMG M.nT M.nS) :
    IsMPECKKTRepaired M y d mu =
      ∀ i : Fin M.nMG,
        (∀ t : Fin M.nT,
          2 * M.dt ^ 2 * M.mgCostquad i * y.Ps i t + mu.muPb i t - mu.muDnpl i t + mu.muUppl i t -
            M.gamma * mu.muUprl i t = 0) ∧
        (∀ t : Fin M.nT, M.dt * y.piE i + mu.muPb i t = 0) ∧
        (∀ t : Fin M.nT,
          M.dt * (M.mgCostRes i - y.piR i) +
            M.dt * M.voll i *
              (∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) -
            mu.muDnrl i t + mu.muUprl i t = 0) ∧
        (M.nu - ∑ s : Fin M.nS, mu.muDro3 i s - ∑ s : Fin M.nS, mu.muDro4 i s = 0) ∧
        (∀ s : Fin M.nS, (M.nS : ℝ)⁻¹ - mu.muDro1 i s - mu.muDro2 i s = 0) ∧
        (∑ s : Fin M.nS, mu.muDro1 i s = 0) ∧
        (∀ t : Fin M.nT, y.Pex i t + y.Ps i t = M.mgNetLoad t i) ∧
        (∀ s : Fin M.nS,
          IsCompPair (d.WL i s - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i +
            d.etaL i) (mu.muDro1 i s)) ∧
        (∀ s : Fin M.nS, IsCompPair (d.WL i s) (mu.muDro2 i s)) ∧
        (∀ s : Fin M.nS,
          IsCompPair (M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i + d.lL i)
            (mu.muDro3 i s)) ∧
        (∀ s : Fin M.nS,
          IsCompPair (d.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i)
            (mu.muDro4 i s)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.psMax - y.Ps i t) (mu.muUppl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.psMin + y.Ps i t) (mu.muDnpl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (y.Rup i t) (mu.muDnrl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.gamma * y.Ps i t - y.Rup i t) (mu.muUprl i t)) :=
  rfl

/-- Exact KKT conditions for the repaired linear 1-Wasserstein DRO lower-level program
`IsM2LinearDRO` combined with `IsMGLowerFeasible`. -/
@[expose]
def IsMPECLinearDROKKT (M : MarketSpec) (y : MGDecision M.nMG M.nT) (lL : Fin M.nMG → ℝ)
    (mu : LinearDRODuals M.nMG M.nT) : Prop :=
  ∀ i : Fin M.nMG,
    (∀ t : Fin M.nT,
      2 * M.dt ^ 2 * M.mgCostquad i * y.Ps i t + mu.muPb i t - mu.muDnpl i t + mu.muUppl i t -
        M.gamma * mu.muUprl i t = 0) ∧
    (∀ t : Fin M.nT, M.dt * y.piE i + mu.muPb i t = 0) ∧
    (∀ t : Fin M.nT,
      M.dt * (M.mgCostRes i - y.piR i) +
        (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t) +
        M.dt * M.voll i * (mu.muDroNeg i t - mu.muDroPos i t) -
        mu.muDnrl i t + mu.muUprl i t = 0) ∧
    (M.nu - ∑ t : Fin M.nT, (mu.muDroPos i t + mu.muDroNeg i t) = 0) ∧
    (∀ t : Fin M.nT, y.Pex i t + y.Ps i t = M.mgNetLoad t i) ∧
    (0 ≤ lL i) ∧
    (∀ t : Fin M.nT, IsCompPair (lL i + M.dt * y.Rup i t * M.voll i) (mu.muDroPos i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (lL i - M.dt * y.Rup i t * M.voll i) (mu.muDroNeg i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.psMax - y.Ps i t) (mu.muUppl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.psMin + y.Ps i t) (mu.muDnpl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (y.Rup i t) (mu.muDnrl i t)) ∧
    (∀ t : Fin M.nT, IsCompPair (M.gamma * y.Ps i t - y.Rup i t) (mu.muUprl i t))

/-- Definitional unfolding of `IsMPECLinearDROKKT`. -/
theorem isMPECLinearDROKKT_def (M : MarketSpec) (y : MGDecision M.nMG M.nT) (lL : Fin M.nMG → ℝ)
    (mu : LinearDRODuals M.nMG M.nT) :
    IsMPECLinearDROKKT M y lL mu =
      ∀ i : Fin M.nMG,
        (∀ t : Fin M.nT,
          2 * M.dt ^ 2 * M.mgCostquad i * y.Ps i t + mu.muPb i t - mu.muDnpl i t + mu.muUppl i t -
            M.gamma * mu.muUprl i t = 0) ∧
        (∀ t : Fin M.nT, M.dt * y.piE i + mu.muPb i t = 0) ∧
        (∀ t : Fin M.nT,
          M.dt * (M.mgCostRes i - y.piR i) +
            (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t) +
            M.dt * M.voll i * (mu.muDroNeg i t - mu.muDroPos i t) -
            mu.muDnrl i t + mu.muUprl i t = 0) ∧
        (M.nu - ∑ t : Fin M.nT, (mu.muDroPos i t + mu.muDroNeg i t) = 0) ∧
        (∀ t : Fin M.nT, y.Pex i t + y.Ps i t = M.mgNetLoad t i) ∧
        (0 ≤ lL i) ∧
        (∀ t : Fin M.nT, IsCompPair (lL i + M.dt * y.Rup i t * M.voll i) (mu.muDroPos i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (lL i - M.dt * y.Rup i t * M.voll i) (mu.muDroNeg i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.psMax - y.Ps i t) (mu.muUppl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.psMin + y.Ps i t) (mu.muDnpl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (y.Rup i t) (mu.muDnrl i t)) ∧
        (∀ t : Fin M.nT, IsCompPair (M.gamma * y.Ps i t - y.Rup i t) (mu.muUprl i t)) :=
  rfl

/-- Full repaired MPEC single-level feasibility combining upper-level deterministic ISO
constraints, repaired CVaR constraints, coupling of ISO and microgrid bids, and repaired KKT
conditions. -/
@[expose]
def IsMPECFeasibleRepaired (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (x : ISODecision M.nK M.nMG M.nT) (y : MGDecision M.nMG M.nT)
    (c : CVaRAux M.nMG M.nS) (d : DROAux M.nMG M.nS) (mu : MPECDuals M.nMG M.nT M.nS) : Prop :=
  IsISODeterministicFeasible M x ∧
    IsCVaRRepaired M x.Rup epsInd c ∧
    y.piR = x.piR ∧ y.piE = x.piE ∧ y.Rup = x.Rup ∧ y.Pex = x.Pex ∧
    IsMPECKKTRepaired M y d mu

/-- Definitional unfolding of `IsMPECFeasibleRepaired`. -/
theorem isMPECFeasibleRepaired_def (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (x : ISODecision M.nK M.nMG M.nT) (y : MGDecision M.nMG M.nT)
    (c : CVaRAux M.nMG M.nS) (d : DROAux M.nMG M.nS) (mu : MPECDuals M.nMG M.nT M.nS) :
    IsMPECFeasibleRepaired M epsInd x y c d mu =
      (IsISODeterministicFeasible M x ∧
        IsCVaRRepaired M x.Rup epsInd c ∧
        y.piR = x.piR ∧ y.piE = x.piE ∧ y.Rup = x.Rup ∧ y.Pex = x.Pex ∧
        IsMPECKKTRepaired M y d mu) :=
  rfl

/-- As-written linearized MPEC objective from the source paper, containing the missing factor
of `2` on `m_i^s`, the `N_T`-fold repetition of the DRO term inside the time sum, the flipped sign
on `μ^{pb} P^{nl}`, and the extraneous `Δt` factors on dual terms. -/
@[expose]
noncomputable def mpecObjectiveAsWritten (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT)
    (y : MGDecision M.nMG M.nT) (d : DROAux M.nMG M.nS)
    (mu : MPECDuals M.nMG M.nT M.nS) : ℝ :=
  (∑ t : Fin M.nT, ∑ k : Fin M.nK,
      (M.genCostQuad k * (M.dt * x.Pg t k) ^ 2 + M.dt * M.genCostRes k * x.Rg t k)) +
    ∑ t : Fin M.nT, ∑ i : Fin M.nMG,
      (M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
        (M.nu * d.lL i + (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ)) -
        M.dt * mu.muPb i t * M.mgNetLoad t i +
        M.dt * mu.muUppl i t * M.psMax +
        M.dt * mu.muDnpl i t * M.psMin)

/-- Definitional unfolding of `mpecObjectiveAsWritten`. -/
theorem mpecObjectiveAsWritten_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT)
    (y : MGDecision M.nMG M.nT) (d : DROAux M.nMG M.nS)
    (mu : MPECDuals M.nMG M.nT M.nS) :
    mpecObjectiveAsWritten M x y d mu =
      (∑ t : Fin M.nT, ∑ k : Fin M.nK,
          (M.genCostQuad k * (M.dt * x.Pg t k) ^ 2 + M.dt * M.genCostRes k * x.Rg t k)) +
        ∑ t : Fin M.nT, ∑ i : Fin M.nMG,
          (M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
            (M.nu * d.lL i + (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ)) -
            M.dt * mu.muPb i t * M.mgNetLoad t i +
            M.dt * mu.muUppl i t * M.psMax +
            M.dt * mu.muDnpl i t * M.psMin) :=
  rfl

/-- Repaired linearized MPEC objective derived by exact strong duality and KKT complementarity:
includes factor `2` on `m_i^s (Δt P^s)^2`, single summation over `i` for the DRO term, `+` sign
on `μ^{pb} P^{nl}`, and unscaled dual terms matching `IsMPECKKTRepaired`. -/
@[expose]
noncomputable def mpecObjectiveRepaired (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT)
    (y : MGDecision M.nMG M.nT) (d : DROAux M.nMG M.nS)
    (mu : MPECDuals M.nMG M.nT M.nS) : ℝ :=
  (∑ t : Fin M.nT, ∑ k : Fin M.nK,
      (M.genCostQuad k * (M.dt * x.Pg t k) ^ 2 + M.dt * M.genCostRes k * x.Rg t k)) +
    (∑ t : Fin M.nT, ∑ i : Fin M.nMG,
      (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
        mu.muPb i t * M.mgNetLoad t i +
        mu.muUppl i t * M.psMax +
        mu.muDnpl i t * M.psMin)) +
    ∑ i : Fin M.nMG, (M.nu * d.lL i + (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ))

/-- Definitional unfolding of `mpecObjectiveRepaired`. -/
theorem mpecObjectiveRepaired_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT)
    (y : MGDecision M.nMG M.nT) (d : DROAux M.nMG M.nS)
    (mu : MPECDuals M.nMG M.nT M.nS) :
    mpecObjectiveRepaired M x y d mu =
      (∑ t : Fin M.nT, ∑ k : Fin M.nK,
          (M.genCostQuad k * (M.dt * x.Pg t k) ^ 2 + M.dt * M.genCostRes k * x.Rg t k)) +
        (∑ t : Fin M.nT, ∑ i : Fin M.nMG,
          (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
            mu.muPb i t * M.mgNetLoad t i +
            mu.muUppl i t * M.psMax +
            mu.muDnpl i t * M.psMin)) +
        ∑ i : Fin M.nMG, (M.nu * d.lL i + (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ)) :=
  rfl

/-- Exact linearized MPEC objective for the linear 1-Wasserstein DRO KKT system
`IsMPECLinearDROKKT`. -/
@[expose]
noncomputable def mpecLinearDROObjective (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT)
    (y : MGDecision M.nMG M.nT) (lL : Fin M.nMG → ℝ)
    (mu : LinearDRODuals M.nMG M.nT) : ℝ :=
  (∑ t : Fin M.nT, ∑ k : Fin M.nK,
      (M.genCostQuad k * (M.dt * x.Pg t k) ^ 2 + M.dt * M.genCostRes k * x.Rg t k)) +
    (∑ t : Fin M.nT, ∑ i : Fin M.nMG,
      (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
        mu.muPb i t * M.mgNetLoad t i +
        mu.muUppl i t * M.psMax +
        mu.muDnpl i t * M.psMin)) +
    ∑ i : Fin M.nMG,
      (M.nu * lL i +
        (M.nS : ℝ)⁻¹ * ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M (y.Rup i) (M.samples s))

/-- Definitional unfolding of `mpecLinearDROObjective`. -/
theorem mpecLinearDROObjective_def (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT)
    (y : MGDecision M.nMG M.nT) (lL : Fin M.nMG → ℝ)
    (mu : LinearDRODuals M.nMG M.nT) :
    mpecLinearDROObjective M x y lL mu =
      (∑ t : Fin M.nT, ∑ k : Fin M.nK,
          (M.genCostQuad k * (M.dt * x.Pg t k) ^ 2 + M.dt * M.genCostRes k * x.Rg t k)) +
        (∑ t : Fin M.nT, ∑ i : Fin M.nMG,
          (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
            mu.muPb i t * M.mgNetLoad t i +
            mu.muUppl i t * M.psMax +
            mu.muDnpl i t * M.psMin)) +
        ∑ i : Fin M.nMG,
          (M.nu * lL i +
            (M.nS : ℝ)⁻¹ *
              ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M (y.Rup i) (M.samples s)) :=
  rfl

/-- Global optimality of `(x, y, c, d, mu)` for the repaired single-level MPEC at fixed
individual risk budget `epsInd`. -/
@[expose]
def IsMPECOptimalRepaired (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (x : ISODecision M.nK M.nMG M.nT) (y : MGDecision M.nMG M.nT)
    (c : CVaRAux M.nMG M.nS) (d : DROAux M.nMG M.nS) (mu : MPECDuals M.nMG M.nT M.nS) : Prop :=
  IsMPECFeasibleRepaired M epsInd x y c d mu ∧
    ∀ x' y' c' d' mu', IsMPECFeasibleRepaired M epsInd x' y' c' d' mu' →
      mpecObjectiveRepaired M x y d mu ≤ mpecObjectiveRepaired M x' y' d' mu'

/-- Definitional unfolding of `IsMPECOptimalRepaired`. -/
theorem isMPECOptimalRepaired_def (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (x : ISODecision M.nK M.nMG M.nT) (y : MGDecision M.nMG M.nT)
    (c : CVaRAux M.nMG M.nS) (d : DROAux M.nMG M.nS) (mu : MPECDuals M.nMG M.nT M.nS) :
    IsMPECOptimalRepaired M epsInd x y c d mu =
      (IsMPECFeasibleRepaired M epsInd x y c d mu ∧
        ∀ x' y' c' d' mu', IsMPECFeasibleRepaired M epsInd x' y' c' d' mu' →
          mpecObjectiveRepaired M x y d mu ≤ mpecObjectiveRepaired M x' y' d' mu') :=
  rfl

/-- As-written Big-$M$ linearization of complementarity `0 ≤ a ⊥ b ≥ 0`, omitting the binary
integrality requirement on `u`. -/
@[expose]
def bigMAsWritten (a b bigM u : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a ≤ bigM * u ∧ b ≤ bigM * (1 - u)

/-- Definitional unfolding of `bigMAsWritten`. -/
theorem bigMAsWritten_def (a b bigM u : ℝ) :
    bigMAsWritten a b bigM u = (0 ≤ a ∧ 0 ≤ b ∧ a ≤ bigM * u ∧ b ≤ bigM * (1 - u)) :=
  rfl

/-- Equivalence characterization of `bigMAsWritten`. -/
@[grind =]
theorem bigMAsWritten_iff (a b bigM u : ℝ) :
    bigMAsWritten a b bigM u ↔ 0 ≤ a ∧ 0 ≤ b ∧ a ≤ bigM * u ∧ b ≤ bigM * (1 - u) :=
  Iff.rfl

/-- Exact Big-$M$ linearization of complementarity `0 ≤ a ⊥ b ≥ 0`, requiring `u ∈ {0, 1}` via
`Optimization.IsBinary u`. -/
@[expose]
def bigMExact (a b bigM u : ℝ) : Prop :=
  Optimization.IsBinary u ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ≤ bigM * u ∧ b ≤ bigM * (1 - u)

/-- Definitional unfolding of `bigMExact`. -/
theorem bigMExact_def (a b bigM u : ℝ) :
    bigMExact a b bigM u =
      (Optimization.IsBinary u ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ≤ bigM * u ∧ b ≤ bigM * (1 - u)) :=
  rfl

/-- Equivalence characterization of `bigMExact`. -/
@[grind =]
theorem bigMExact_iff (a b bigM u : ℝ) :
    bigMExact a b bigM u ↔
      Optimization.IsBinary u ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ≤ bigM * u ∧ b ≤ bigM * (1 - u) :=
  Iff.rfl

/-! ### 6. Bayesian optimization evaluation and grid-search spacing -/

/-- Out-of-sample empirical joint contract violation rate `ε^e` across `nOS` independent error
realizations, expressed via `ChanceConstrained.sampleJCCViolationRate`. -/
@[expose]
noncomputable def empiricalJointViolationRate (M : MarketSpec) {nOS : ℕ}
    (osSamples : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) : ℝ :=
  ChanceConstrained.sampleJCCViolationRate (contractViolationFun M) Rup osSamples

/-- Definitional unfolding of `empiricalJointViolationRate`. -/
theorem empiricalJointViolationRate_def (M : MarketSpec) {nOS : ℕ}
    (osSamples : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    empiricalJointViolationRate M osSamples Rup =
      ChanceConstrained.sampleJCCViolationRate (contractViolationFun M) Rup osSamples :=
  rfl

/-- Bayesian optimization evaluation objective `|epsEmp - epsJot|` measuring the deviation of
the empirical joint violation rate from the target joint risk budget. -/
@[expose]
def boEvalFun (epsEmp epsJot : ℝ) : ℝ :=
  |epsEmp - epsJot|

/-- Definitional unfolding of `boEvalFun`. -/
theorem boEvalFun_def (epsEmp epsJot : ℝ) : boEvalFun epsEmp epsJot = |epsEmp - epsJot| :=
  rfl

/-- Evaluation of `boEvalFun`. -/
@[simp, grind =]
theorem boEvalFun_apply (epsEmp epsJot : ℝ) : boEvalFun epsEmp epsJot = |epsEmp - epsJot| :=
  rfl

/-- Uniform step size `d = (nMG - 1) * epsJot / (nMG * (nSch - 1))` across `nSch` discrete
grid points on `[epsJot / nMG, epsJot]`. -/
@[expose]
noncomputable def boGridStep (epsJot : ℝ) (nMG nSch : ℕ) : ℝ :=
  ((nMG : ℝ) - 1) * epsJot / ((nMG : ℝ) * ((nSch : ℝ) - 1))

/-- Definitional unfolding of `boGridStep`. -/
theorem boGridStep_def (epsJot : ℝ) (nMG nSch : ℕ) :
    boGridStep epsJot nMG nSch = ((nMG : ℝ) - 1) * epsJot / ((nMG : ℝ) * ((nSch : ℝ) - 1)) :=
  rfl

end Papers.arxiv_2306_12644
