module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, A. V. Sangeetha, D. K. K.
   Vamsi, "A Study of Qualitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction: A Deterministic Approach", arXiv:2306.01427 (v1),
   https://arxiv.org/abs/2306.01427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Controlled Nine-Compartment Type-I Lepra Reaction Model and Trajectory Foundations

This module formalizes the deterministic nine-compartment controlled ordinary differential equation
model of *Mycobacterium leprae* infection, Type-I Lepra reaction cytokine pathways, and Multi-Drug
Therapy (MDT) interventions (Rifampin, Dapsone, and Clofazimine) from Nayak, Sangeetha, and Vamsi,
`arXiv:2306.01427v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_01427.State`, `Papers.arxiv_2306_01427.mkState`,
  `Papers.arxiv_2306_01427.Control`, `Papers.arxiv_2306_01427.mkControl`,
  `Papers.arxiv_2306_01427.rifampinControl`, `Papers.arxiv_2306_01427.dapsoneControl`,
  `Papers.arxiv_2306_01427.clofazimineControl`, `Papers.arxiv_2306_01427.controlOfDrugs`.
* `Papers.arxiv_2306_01427.LepraParams`, `Papers.arxiv_2306_01427.CostWeights`,
  `Papers.arxiv_2306_01427.stateRHS`, `Papers.arxiv_2306_01427.controlBox`,
  `Papers.arxiv_2306_01427.clampControl`, `Papers.arxiv_2306_01427.admissibleControls`,
  `Papers.arxiv_2306_01427.runningCost`, `Papers.arxiv_2306_01427.costFunctional`.
* `Papers.arxiv_2306_01427.IsStateTrajectory`,
  `Papers.arxiv_2306_01427.IsClassicalTrajectory`,
  `Papers.arxiv_2306_01427.IsNonnegPopTrajectory`,
  `Papers.arxiv_2306_01427.IsOptimalProcess`,
  `Papers.arxiv_2306_01427.IsStateConstrainedOptimalProcess`.
* `Papers.arxiv_2306_01427.eqOn_of_isStateTrajectory`,
  `Papers.arxiv_2306_01427.table1Params`, `Papers.arxiv_2306_01427.clinicalParams`,
  `Papers.arxiv_2306_01427.clinicalWeights`, `Papers.arxiv_2306_01427.validationInitState`,
  `Papers.arxiv_2306_01427.clinicalInitState`, `Papers.arxiv_2306_01427.doublingRate`,
  `Papers.arxiv_2306_01427.pos_initial_infection_rate_validation`.

## Source correspondence

* `arXiv:2306.01427v1`, Section 2 (`\label{sec11equ1}`–`\label{sec11equ9}`): `LepraParams`,
  `State`, `Control`, `stateRHS`.
* `arXiv:2306.01427v1`, Section 2 (`\label{opti}` and Eq. (11)): `controlBox`,
  `admissibleControls`, `CostWeights`, `runningCost`, `costFunctional`, `IsStateTrajectory`,
  `IsOptimalProcess`, `IsStateConstrainedOptimalProcess`.
* `arXiv:2306.01427v1`, Section 3: `validationInitState`,
  `pos_initial_infection_rate_validation`.
* `arXiv:2306.01427v1`, Section 5.2: `doublingRate`,
  `table1Params`, `clinicalParams`, `clinicalWeights`, `clinicalInitState`.

## Formalization Notes

* Minor typographical notes in `arXiv:2306.01427v1` prose/tables: the symbol glossary table in
  Section 2 omits a row for $I_{10}$; Section 5.2 lists `$Q_{I_{10}}=0.317$` at the end of the
  baseline list where `\label{Table:1}` gives $Q_{I_{10}} = 0.15$ and $Q_{I_{17}} = 0.317$
  (modeled with `qI10 = 0.15` and `qI17 = 0.317` in `clinicalParams`); and Section 5.2 writes
  `$(P, Q \text{ and } S)$` immediately before specifying $P = 1$, $Q = 1.99$, and $R = 7.1$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2306_01427

/-! ### State and control carriers and coordinate API -/

/-- Nine-dimensional Euclidean state vector `(S, I, B, I_γ, T_α, I_10, I_12, I_15, I_17)`. -/
abbrev State : Type := EuclideanSpace ℝ (Fin 9)

/-- Coordinate index `0` for susceptible Schwann cells $S$. -/
abbrev idxS : Fin 9 := 0
/-- Coordinate index `1` for infected Schwann cells $I$. -/
abbrev idxI : Fin 9 := 1
/-- Coordinate index `2` for *Mycobacterium leprae* bacterial load $B$. -/
abbrev idxB : Fin 9 := 2
/-- Coordinate index `3` for $\mathrm{IFN}\text{-}\gamma$ concentration $I_\gamma$. -/
abbrev idxIgamma : Fin 9 := 3
/-- Coordinate index `4` for $\mathrm{TNF}\text{-}\alpha$ concentration $T_\alpha$. -/
abbrev idxTalpha : Fin 9 := 4
/-- Coordinate index `5` for $\mathrm{IL}\text{-}10$ concentration $I_{10}$. -/
abbrev idxI10 : Fin 9 := 5
/-- Coordinate index `6` for $\mathrm{IL}\text{-}12$ concentration $I_{12}$. -/
abbrev idxI12 : Fin 9 := 6
/-- Coordinate index `7` for $\mathrm{IL}\text{-}15$ concentration $I_{15}$. -/
abbrev idxI15 : Fin 9 := 7
/-- Coordinate index `8` for $\mathrm{IL}\text{-}17$ concentration $I_{17}$. -/
abbrev idxI17 : Fin 9 := 8

theorem idxS_def : idxS = (0 : Fin 9) := rfl
theorem idxI_def : idxI = (1 : Fin 9) := rfl
theorem idxB_def : idxB = (2 : Fin 9) := rfl
theorem idxIgamma_def : idxIgamma = (3 : Fin 9) := rfl
theorem idxTalpha_def : idxTalpha = (4 : Fin 9) := rfl
theorem idxI10_def : idxI10 = (5 : Fin 9) := rfl
theorem idxI12_def : idxI12 = (6 : Fin 9) := rfl
theorem idxI15_def : idxI15 = (7 : Fin 9) := rfl
theorem idxI17_def : idxI17 = (8 : Fin 9) := rfl

/-- Constructs a nine-compartment state vector from its nine biological coordinates. -/
def mkState (s i b igam talp i10 i12 i15 i17 : ℝ) : State :=
  WithLp.toLp 2 ![s, i, b, igam, talp, i10, i12, i15, i17]

/-- Definitional unfolding of `mkState`. -/
theorem mkState_def (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 =
      WithLp.toLp 2 ![s, i, b, igam, talp, i10, i12, i15, i17] := rfl

@[simp, grind =] theorem mkState_idxS (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxS = s := rfl
@[simp, grind =] theorem mkState_idxI (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxI = i := rfl
@[simp, grind =] theorem mkState_idxB (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxB = b := rfl
@[simp, grind =] theorem mkState_idxIgamma (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxIgamma = igam := rfl
@[simp, grind =] theorem mkState_idxTalpha (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxTalpha = talp := rfl
@[simp, grind =] theorem mkState_idxI10 (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxI10 = i10 := rfl
@[simp, grind =] theorem mkState_idxI12 (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxI12 = i12 := rfl
@[simp, grind =] theorem mkState_idxI15 (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxI15 = i15 := rfl
@[simp, grind =] theorem mkState_idxI17 (s i b igam talp i10 i12 i15 i17 : ℝ) :
    mkState s i b igam talp i10 i12 i15 i17 idxI17 = i17 := rfl

/-- Coordinatewise extensionality for nine-compartment state vectors. -/
theorem state_ext {x y : State}
    (hS : x idxS = y idxS) (hI : x idxI = y idxI) (hB : x idxB = y idxB)
    (hIg : x idxIgamma = y idxIgamma) (hTa : x idxTalpha = y idxTalpha)
    (h10 : x idxI10 = y idxI10) (h12 : x idxI12 = y idxI12)
    (h15 : x idxI15 = y idxI15) (h17 : x idxI17 = y idxI17) : x = y := by
  ext j; fin_cases j <;> assumption

@[simp] theorem mkState_eta (x : State) :
    mkState (x idxS) (x idxI) (x idxB) (x idxIgamma) (x idxTalpha)
      (x idxI10) (x idxI12) (x idxI15) (x idxI17) = x :=
  state_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Eight-component Multi-Drug Therapy control vector `(D_11, ..., D_33)`. -/
abbrev Control : Type := Fin 8 → ℝ

/-- Control index `0` for Rifampin action $D_{11}$ on susceptible Schwann cells. -/
abbrev ctrlD11 : Fin 8 := 0
/-- Control index `1` for Rifampin action $D_{12}$ on infected Schwann cells. -/
abbrev ctrlD12 : Fin 8 := 1
/-- Control index `2` for Rifampin bactericidal action $D_{13}$ on bacterial load. -/
abbrev ctrlD13 : Fin 8 := 2
/-- Control index `3` for Dapsone action $D_{21}$ on susceptible Schwann cells. -/
abbrev ctrlD21 : Fin 8 := 3
/-- Control index `4` for Dapsone action $D_{22}$ on infected Schwann cells. -/
abbrev ctrlD22 : Fin 8 := 4
/-- Control index `5` for Dapsone bacteriostatic action $D_{23}$ on bacterial replication. -/
abbrev ctrlD23 : Fin 8 := 5
/-- Control index `6` for Clofazimine immunosuppressive action $D_{31}$ on susceptible cells. -/
abbrev ctrlD31 : Fin 8 := 6
/-- Control index `7` for Clofazimine DNA-binding inhibition $D_{33}$ on bacterial replication. -/
abbrev ctrlD33 : Fin 8 := 7

theorem ctrlD11_def : ctrlD11 = (0 : Fin 8) := rfl
theorem ctrlD12_def : ctrlD12 = (1 : Fin 8) := rfl
theorem ctrlD13_def : ctrlD13 = (2 : Fin 8) := rfl
theorem ctrlD21_def : ctrlD21 = (3 : Fin 8) := rfl
theorem ctrlD22_def : ctrlD22 = (4 : Fin 8) := rfl
theorem ctrlD23_def : ctrlD23 = (5 : Fin 8) := rfl
theorem ctrlD31_def : ctrlD31 = (6 : Fin 8) := rfl
theorem ctrlD33_def : ctrlD33 = (7 : Fin 8) := rfl

/-- Constructs an eight-component MDT control vector from `(D_11, ..., D_33)`. -/
def mkControl (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) : Control :=
  ![d11, d12, d13, d21, d22, d23, d31, d33]

/-- Definitional unfolding of `mkControl`. -/
theorem mkControl_def (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 =
      ![d11, d12, d13, d21, d22, d23, d31, d33] := rfl

@[simp, grind =] theorem mkControl_ctrlD11 (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 ctrlD11 = d11 := rfl
@[simp, grind =] theorem mkControl_ctrlD12 (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 ctrlD12 = d12 := rfl
@[simp, grind =] theorem mkControl_ctrlD13 (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 ctrlD13 = d13 := rfl
@[simp, grind =] theorem mkControl_ctrlD21 (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 ctrlD21 = d21 := rfl
@[simp, grind =] theorem mkControl_ctrlD22 (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 ctrlD22 = d22 := rfl
@[simp, grind =] theorem mkControl_ctrlD23 (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 ctrlD23 = d23 := rfl
@[simp, grind =] theorem mkControl_ctrlD31 (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 ctrlD31 = d31 := rfl
@[simp, grind =] theorem mkControl_ctrlD33 (d11 d12 d13 d21 d22 d23 d31 d33 : ℝ) :
    mkControl d11 d12 d13 d21 d22 d23 d31 d33 ctrlD33 = d33 := rfl

/-- Coordinatewise extensionality for eight-component MDT controls. -/
theorem control_ext {u v : Control}
    (h11 : u ctrlD11 = v ctrlD11) (h12 : u ctrlD12 = v ctrlD12)
    (h13 : u ctrlD13 = v ctrlD13) (h21 : u ctrlD21 = v ctrlD21)
    (h22 : u ctrlD22 = v ctrlD22) (h23 : u ctrlD23 = v ctrlD23)
    (h31 : u ctrlD31 = v ctrlD31) (h33 : u ctrlD33 = v ctrlD33) : u = v := by
  ext k; fin_cases k <;> assumption

@[simp] theorem mkControl_eta (u : Control) :
    mkControl (u ctrlD11) (u ctrlD12) (u ctrlD13) (u ctrlD21)
      (u ctrlD22) (u ctrlD23) (u ctrlD31) (u ctrlD33) = u :=
  control_ext rfl rfl rfl rfl rfl rfl rfl rfl

/-- Rifampin drug-control triple $D_1 = (D_{11}, D_{12}, D_{13})$. -/
def rifampinControl (u : Control) : Fin 3 → ℝ := ![u ctrlD11, u ctrlD12, u ctrlD13]

/-- Dapsone drug-control triple $D_2 = (D_{21}, D_{22}, D_{23})$. -/
def dapsoneControl (u : Control) : Fin 3 → ℝ := ![u ctrlD21, u ctrlD22, u ctrlD23]

/-- Clofazimine drug-control pair $D_3 = (D_{31}, D_{33})$. -/
def clofazimineControl (u : Control) : Fin 2 → ℝ := ![u ctrlD31, u ctrlD33]

/-- Reassembles an eight-component MDT control vector from `(D_1, D_2, D_3)`. -/
def controlOfDrugs (d1 d2 : Fin 3 → ℝ) (d3 : Fin 2 → ℝ) : Control :=
  mkControl (d1 0) (d1 1) (d1 2) (d2 0) (d2 1) (d2 2) (d3 0) (d3 1)

/-- Definitional unfolding of `rifampinControl`. -/
theorem rifampinControl_def (u : Control) :
    rifampinControl u = ![u ctrlD11, u ctrlD12, u ctrlD13] := rfl

/-- Definitional unfolding of `dapsoneControl`. -/
theorem dapsoneControl_def (u : Control) :
    dapsoneControl u = ![u ctrlD21, u ctrlD22, u ctrlD23] := rfl

/-- Definitional unfolding of `clofazimineControl`. -/
theorem clofazimineControl_def (u : Control) :
    clofazimineControl u = ![u ctrlD31, u ctrlD33] := rfl

/-- Definitional unfolding of `controlOfDrugs`. -/
theorem controlOfDrugs_def (d1 d2 : Fin 3 → ℝ) (d3 : Fin 2 → ℝ) :
    controlOfDrugs d1 d2 d3 =
      mkControl (d1 0) (d1 1) (d1 2) (d2 0) (d2 1) (d2 2) (d3 0) (d3 1) := rfl

@[simp, grind =] theorem controlOfDrugs_drugs (u : Control) :
    controlOfDrugs (rifampinControl u) (dapsoneControl u) (clofazimineControl u) = u :=
  mkControl_eta u

@[simp, grind =] theorem rifampinControl_controlOfDrugs (d1 d2 : Fin 3 → ℝ) (d3 : Fin 2 → ℝ) :
    rifampinControl (controlOfDrugs d1 d2 d3) = d1 := by ext j; fin_cases j <;> rfl

@[simp, grind =] theorem dapsoneControl_controlOfDrugs (d1 d2 : Fin 3 → ℝ) (d3 : Fin 2 → ℝ) :
    dapsoneControl (controlOfDrugs d1 d2 d3) = d2 := by ext j; fin_cases j <;> rfl

@[simp, grind =] theorem clofazimineControl_controlOfDrugs (d1 d2 : Fin 3 → ℝ) (d3 : Fin 2 → ℝ) :
    clofazimineControl (controlOfDrugs d1 d2 d3) = d3 := by ext j; fin_cases j <;> rfl

/-! ### Biological parameters and cost weights -/

/-- All 31 biological rate and baseline concentration parameters of the nine-compartment
Type-I Lepra reaction model. -/
@[ext]
structure LepraParams where
  /-- Natural recruitment rate $\omega$ of susceptible Schwann cells. -/
  omega : ℝ
  /-- Mass-action infection rate $\beta$ of Schwann cells by *M. leprae*. -/
  beta : ℝ
  /-- Cytokine-induced death rate $\gamma$ of susceptible Schwann cells. -/
  gamma : ℝ
  /-- Natural death rate $\mu_1$ of susceptible and infected Schwann cells. -/
  mu1 : ℝ
  /-- Cytokine-induced death rate $\delta$ of infected Schwann cells. -/
  delta : ℝ
  /-- Burst replication rate $\alpha$ of bacteria from infected Schwann cells. -/
  alpha : ℝ
  /-- Cytokine-mediated bacterial clearance rate $y$. -/
  y : ℝ
  /-- Natural death rate $\mu_2$ of *M. leprae*. -/
  mu2 : ℝ
  /-- Production rate $\alpha_{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$. -/
  alphaIgamma : ℝ
  /-- Inhibition rate $\delta^{I_\gamma}_{T_\alpha}$ of $\mathrm{IFN}\text{-}\gamma$ by
  $\mathrm{TNF}\text{-}\alpha$. -/
  deltaIgammaTalpha : ℝ
  /-- Inhibition rate $\delta^{I_\gamma}_{I_{12}}$ of $\mathrm{IFN}\text{-}\gamma$ by
  $\mathrm{IL}\text{-}12$. -/
  deltaIgammaI12 : ℝ
  /-- Inhibition rate $\delta^{I_\gamma}_{I_{15}}$ of $\mathrm{IFN}\text{-}\gamma$ by
  $\mathrm{IL}\text{-}15$. -/
  deltaIgammaI15 : ℝ
  /-- Inhibition rate $\delta^{I_\gamma}_{I_{17}}$ of $\mathrm{IFN}\text{-}\gamma$ by
  $\mathrm{IL}\text{-}17$. -/
  deltaIgammaI17 : ℝ
  /-- Natural decay rate $\mu_{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$. -/
  muIgamma : ℝ
  /-- Pre-infection baseline concentration $Q_{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$. -/
  qIgamma : ℝ
  /-- Production rate $\beta_{T_\alpha}$ of $\mathrm{TNF}\text{-}\alpha$. -/
  betaTalpha : ℝ
  /-- Natural decay rate $\mu_{T_\alpha}$ of $\mathrm{TNF}\text{-}\alpha$. -/
  muTalpha : ℝ
  /-- Pre-infection baseline concentration $Q_{T_\alpha}$ of $\mathrm{TNF}\text{-}\alpha$. -/
  qTalpha : ℝ
  /-- Production rate $\alpha_{I_{10}}$ of $\mathrm{IL}\text{-}10$. -/
  alphaI10 : ℝ
  /-- Inhibition rate $\delta^{I_{10}}_{I_\gamma}$ of $\mathrm{IL}\text{-}10$ by
  $\mathrm{IFN}\text{-}\gamma$. -/
  deltaI10Igamma : ℝ
  /-- Natural decay rate $\mu_{I_{10}}$ of $\mathrm{IL}\text{-}10$. -/
  muI10 : ℝ
  /-- Pre-infection baseline concentration $Q_{I_{10}}$ of $\mathrm{IL}\text{-}10$. -/
  qI10 : ℝ
  /-- Production rate $\beta_{I_{12}}$ of $\mathrm{IL}\text{-}12$. -/
  betaI12 : ℝ
  /-- Natural decay rate $\mu_{I_{12}}$ of $\mathrm{IL}\text{-}12$. -/
  muI12 : ℝ
  /-- Pre-infection baseline concentration $Q_{I_{12}}$ of $\mathrm{IL}\text{-}12$. -/
  qI12 : ℝ
  /-- Production rate $\beta_{I_{15}}$ of $\mathrm{IL}\text{-}15$. -/
  betaI15 : ℝ
  /-- Natural decay rate $\mu_{I_{15}}$ of $\mathrm{IL}\text{-}15$. -/
  muI15 : ℝ
  /-- Pre-infection baseline concentration $Q_{I_{15}}$ of $\mathrm{IL}\text{-}15$. -/
  qI15 : ℝ
  /-- Production rate $\beta_{I_{17}}$ of $\mathrm{IL}\text{-}17$. -/
  betaI17 : ℝ
  /-- Natural decay rate $\mu_{I_{17}}$ of $\mathrm{IL}\text{-}17$. -/
  muI17 : ℝ
  /-- Pre-infection baseline concentration $Q_{I_{17}}$ of $\mathrm{IL}\text{-}17$. -/
  qI17 : ℝ

namespace LepraParams

/-- Nonnegativity of the eight population rates `omega, beta, gamma, mu1, delta, alpha, y, mu2`. -/
def HasNonnegRates (p : LepraParams) : Prop :=
  0 ≤ p.omega ∧ 0 ≤ p.beta ∧ 0 ≤ p.gamma ∧ 0 ≤ p.mu1 ∧
    0 ≤ p.delta ∧ 0 ≤ p.alpha ∧ 0 ≤ p.y ∧ 0 ≤ p.mu2

/-- Definitional unfolding of `LepraParams.HasNonnegRates`. -/
theorem hasNonnegRates_def (p : LepraParams) :
    p.HasNonnegRates = (0 ≤ p.omega ∧ 0 ≤ p.beta ∧ 0 ≤ p.gamma ∧ 0 ≤ p.mu1 ∧
      0 ≤ p.delta ∧ 0 ≤ p.alpha ∧ 0 ≤ p.y ∧ 0 ≤ p.mu2) := rfl

@[simp, grind =] theorem hasNonnegRates_iff (p : LepraParams) :
    p.HasNonnegRates ↔ 0 ≤ p.omega ∧ 0 ≤ p.beta ∧ 0 ≤ p.gamma ∧ 0 ≤ p.mu1 ∧
      0 ≤ p.delta ∧ 0 ≤ p.alpha ∧ 0 ≤ p.y ∧ 0 ≤ p.mu2 := Iff.rfl

/-- Nonnegativity of all 31 biological parameters in `LepraParams`. -/
def HasNonnegParams (p : LepraParams) : Prop :=
  0 ≤ p.omega ∧ 0 ≤ p.beta ∧ 0 ≤ p.gamma ∧ 0 ≤ p.mu1 ∧
    0 ≤ p.delta ∧ 0 ≤ p.alpha ∧ 0 ≤ p.y ∧ 0 ≤ p.mu2 ∧
    0 ≤ p.alphaIgamma ∧ 0 ≤ p.deltaIgammaTalpha ∧ 0 ≤ p.deltaIgammaI12 ∧
    0 ≤ p.deltaIgammaI15 ∧ 0 ≤ p.deltaIgammaI17 ∧ 0 ≤ p.muIgamma ∧ 0 ≤ p.qIgamma ∧
    0 ≤ p.betaTalpha ∧ 0 ≤ p.muTalpha ∧ 0 ≤ p.qTalpha ∧
    0 ≤ p.alphaI10 ∧ 0 ≤ p.deltaI10Igamma ∧ 0 ≤ p.muI10 ∧ 0 ≤ p.qI10 ∧
    0 ≤ p.betaI12 ∧ 0 ≤ p.muI12 ∧ 0 ≤ p.qI12 ∧
    0 ≤ p.betaI15 ∧ 0 ≤ p.muI15 ∧ 0 ≤ p.qI15 ∧
    0 ≤ p.betaI17 ∧ 0 ≤ p.muI17 ∧ 0 ≤ p.qI17

/-- Definitional unfolding of `LepraParams.HasNonnegParams`. -/
theorem hasNonnegParams_def (p : LepraParams) :
    p.HasNonnegParams = (0 ≤ p.omega ∧ 0 ≤ p.beta ∧ 0 ≤ p.gamma ∧ 0 ≤ p.mu1 ∧
      0 ≤ p.delta ∧ 0 ≤ p.alpha ∧ 0 ≤ p.y ∧ 0 ≤ p.mu2 ∧
      0 ≤ p.alphaIgamma ∧ 0 ≤ p.deltaIgammaTalpha ∧ 0 ≤ p.deltaIgammaI12 ∧
      0 ≤ p.deltaIgammaI15 ∧ 0 ≤ p.deltaIgammaI17 ∧ 0 ≤ p.muIgamma ∧ 0 ≤ p.qIgamma ∧
      0 ≤ p.betaTalpha ∧ 0 ≤ p.muTalpha ∧ 0 ≤ p.qTalpha ∧
      0 ≤ p.alphaI10 ∧ 0 ≤ p.deltaI10Igamma ∧ 0 ≤ p.muI10 ∧ 0 ≤ p.qI10 ∧
      0 ≤ p.betaI12 ∧ 0 ≤ p.muI12 ∧ 0 ≤ p.qI12 ∧
      0 ≤ p.betaI15 ∧ 0 ≤ p.muI15 ∧ 0 ≤ p.qI15 ∧
      0 ≤ p.betaI17 ∧ 0 ≤ p.muI17 ∧ 0 ≤ p.qI17) := rfl

@[simp, grind =] theorem hasNonnegParams_iff (p : LepraParams) :
    p.HasNonnegParams ↔ 0 ≤ p.omega ∧ 0 ≤ p.beta ∧ 0 ≤ p.gamma ∧ 0 ≤ p.mu1 ∧
      0 ≤ p.delta ∧ 0 ≤ p.alpha ∧ 0 ≤ p.y ∧ 0 ≤ p.mu2 ∧
      0 ≤ p.alphaIgamma ∧ 0 ≤ p.deltaIgammaTalpha ∧ 0 ≤ p.deltaIgammaI12 ∧
      0 ≤ p.deltaIgammaI15 ∧ 0 ≤ p.deltaIgammaI17 ∧ 0 ≤ p.muIgamma ∧ 0 ≤ p.qIgamma ∧
      0 ≤ p.betaTalpha ∧ 0 ≤ p.muTalpha ∧ 0 ≤ p.qTalpha ∧
      0 ≤ p.alphaI10 ∧ 0 ≤ p.deltaI10Igamma ∧ 0 ≤ p.muI10 ∧ 0 ≤ p.qI10 ∧
      0 ≤ p.betaI12 ∧ 0 ≤ p.muI12 ∧ 0 ≤ p.qI12 ∧
      0 ≤ p.betaI15 ∧ 0 ≤ p.muI15 ∧ 0 ≤ p.qI15 ∧
      0 ≤ p.betaI17 ∧ 0 ≤ p.muI17 ∧ 0 ≤ p.qI17 := Iff.rfl

/-- Strict positivity of all 31 biological parameters in `LepraParams`. -/
def HasPosParams (p : LepraParams) : Prop :=
  0 < p.omega ∧ 0 < p.beta ∧ 0 < p.gamma ∧ 0 < p.mu1 ∧
    0 < p.delta ∧ 0 < p.alpha ∧ 0 < p.y ∧ 0 < p.mu2 ∧
    0 < p.alphaIgamma ∧ 0 < p.deltaIgammaTalpha ∧ 0 < p.deltaIgammaI12 ∧
    0 < p.deltaIgammaI15 ∧ 0 < p.deltaIgammaI17 ∧ 0 < p.muIgamma ∧ 0 < p.qIgamma ∧
    0 < p.betaTalpha ∧ 0 < p.muTalpha ∧ 0 < p.qTalpha ∧
    0 < p.alphaI10 ∧ 0 < p.deltaI10Igamma ∧ 0 < p.muI10 ∧ 0 < p.qI10 ∧
    0 < p.betaI12 ∧ 0 < p.muI12 ∧ 0 < p.qI12 ∧
    0 < p.betaI15 ∧ 0 < p.muI15 ∧ 0 < p.qI15 ∧
    0 < p.betaI17 ∧ 0 < p.muI17 ∧ 0 < p.qI17

/-- Definitional unfolding of `LepraParams.HasPosParams`. -/
theorem hasPosParams_def (p : LepraParams) :
    p.HasPosParams = (0 < p.omega ∧ 0 < p.beta ∧ 0 < p.gamma ∧ 0 < p.mu1 ∧
      0 < p.delta ∧ 0 < p.alpha ∧ 0 < p.y ∧ 0 < p.mu2 ∧
      0 < p.alphaIgamma ∧ 0 < p.deltaIgammaTalpha ∧ 0 < p.deltaIgammaI12 ∧
      0 < p.deltaIgammaI15 ∧ 0 < p.deltaIgammaI17 ∧ 0 < p.muIgamma ∧ 0 < p.qIgamma ∧
      0 < p.betaTalpha ∧ 0 < p.muTalpha ∧ 0 < p.qTalpha ∧
      0 < p.alphaI10 ∧ 0 < p.deltaI10Igamma ∧ 0 < p.muI10 ∧ 0 < p.qI10 ∧
      0 < p.betaI12 ∧ 0 < p.muI12 ∧ 0 < p.qI12 ∧
      0 < p.betaI15 ∧ 0 < p.muI15 ∧ 0 < p.qI15 ∧
      0 < p.betaI17 ∧ 0 < p.muI17 ∧ 0 < p.qI17) := rfl

@[simp, grind =] theorem hasPosParams_iff (p : LepraParams) :
    p.HasPosParams ↔ 0 < p.omega ∧ 0 < p.beta ∧ 0 < p.gamma ∧ 0 < p.mu1 ∧
      0 < p.delta ∧ 0 < p.alpha ∧ 0 < p.y ∧ 0 < p.mu2 ∧
      0 < p.alphaIgamma ∧ 0 < p.deltaIgammaTalpha ∧ 0 < p.deltaIgammaI12 ∧
      0 < p.deltaIgammaI15 ∧ 0 < p.deltaIgammaI17 ∧ 0 < p.muIgamma ∧ 0 < p.qIgamma ∧
      0 < p.betaTalpha ∧ 0 < p.muTalpha ∧ 0 < p.qTalpha ∧
      0 < p.alphaI10 ∧ 0 < p.deltaI10Igamma ∧ 0 < p.muI10 ∧ 0 < p.qI10 ∧
      0 < p.betaI12 ∧ 0 < p.muI12 ∧ 0 < p.qI12 ∧
      0 < p.betaI15 ∧ 0 < p.muI15 ∧ 0 < p.qI15 ∧
      0 < p.betaI17 ∧ 0 < p.muI17 ∧ 0 < p.qI17 := Iff.rfl

/-- Strict parameter positivity implies parameter nonnegativity. -/
theorem HasPosParams.hasNonnegParams {p : LepraParams} (hp : p.HasPosParams) :
    p.HasNonnegParams := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le, h9.le, h10.le,
    h11.le, h12.le, h13.le, h14.le, h15.le, h16.le, h17.le, h18.le, h19.le, h20.le,
    h21.le, h22.le, h23.le, h24.le, h25.le, h26.le, h27.le, h28.le, h29.le, h30.le, h31.le⟩

/-- Nonnegativity of all 31 parameters implies nonnegativity of the eight population rates. -/
theorem HasNonnegParams.hasNonnegRates {p : LepraParams} (hp : p.HasNonnegParams) :
    p.HasNonnegRates :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩

/-- Strict parameter positivity implies nonnegativity of the eight population rates. -/
theorem HasPosParams.hasNonnegRates {p : LepraParams} (hp : p.HasPosParams) :
    p.HasNonnegRates :=
  hp.hasNonnegParams.hasNonnegRates

end LepraParams

/-- Hazard-ratio penalty weights `(P, Q, R)` for Rifampin, Dapsone, and Clofazimine in the
optimal-control running cost. -/
@[ext]
structure CostWeights where
  /-- Penalty weight $P$ for Rifampin controls $(D_{11}, D_{12}, D_{13})$. -/
  pWeight : ℝ
  /-- Penalty weight $Q$ for Dapsone controls $(D_{21}, D_{22}, D_{23})$. -/
  qWeight : ℝ
  /-- Penalty weight $R$ for Clofazimine controls $(D_{31}, D_{33})$. -/
  rWeight : ℝ

namespace CostWeights

/-- Nonnegativity of all three drug penalty weights `(P, Q, R)`. -/
def HasNonneg (w : CostWeights) : Prop :=
  0 ≤ w.pWeight ∧ 0 ≤ w.qWeight ∧ 0 ≤ w.rWeight

/-- Definitional unfolding of `CostWeights.HasNonneg`. -/
theorem hasNonneg_def (w : CostWeights) :
    w.HasNonneg = (0 ≤ w.pWeight ∧ 0 ≤ w.qWeight ∧ 0 ≤ w.rWeight) := rfl

@[simp, grind =] theorem hasNonneg_iff (w : CostWeights) :
    w.HasNonneg ↔ 0 ≤ w.pWeight ∧ 0 ≤ w.qWeight ∧ 0 ≤ w.rWeight := Iff.rfl

/-- Strict positivity of all three drug penalty weights `(P, Q, R)`. -/
def HasPos (w : CostWeights) : Prop :=
  0 < w.pWeight ∧ 0 < w.qWeight ∧ 0 < w.rWeight

/-- Definitional unfolding of `CostWeights.HasPos`. -/
theorem hasPos_def (w : CostWeights) :
    w.HasPos = (0 < w.pWeight ∧ 0 < w.qWeight ∧ 0 < w.rWeight) := rfl

@[simp, grind =] theorem hasPos_iff (w : CostWeights) :
    w.HasPos ↔ 0 < w.pWeight ∧ 0 < w.qWeight ∧ 0 < w.rWeight := Iff.rfl

/-- Strictly positive drug penalty weights are nonnegative. -/
theorem HasPos.hasNonneg {w : CostWeights} (hw : w.HasPos) : w.HasNonneg :=
  ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩

end CostWeights

/-! ### Nine-compartment controlled vector field `stateRHS` -/

/-- Right-hand side vector field `f(x, u)` of the controlled nine-compartment Type-I Lepra reaction
system. -/
def stateRHS (p : LepraParams) (x : State) (u : Control) : State :=
  mkState
    (p.omega - p.beta * x idxS * x idxB - p.gamma * x idxS - p.mu1 * x idxS -
      u ctrlD11 * x idxS - u ctrlD21 * x idxS + u ctrlD31 * x idxS)
    (p.beta * x idxS * x idxB - p.delta * x idxI - p.mu1 * x idxI -
      u ctrlD12 * x idxI - u ctrlD22 * x idxI)
    ((p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * x idxI -
      p.y * x idxB - p.mu2 * x idxB - (u ctrlD13) ^ 2 * x idxB)
    (p.alphaIgamma * x idxI -
      (p.deltaIgammaTalpha * x idxTalpha + p.deltaIgammaI12 * x idxI12 +
        p.deltaIgammaI15 * x idxI15 + p.deltaIgammaI17 * x idxI17) * x idxI -
      p.muIgamma * (x idxIgamma - p.qIgamma))
    (p.betaTalpha * x idxIgamma * x idxI - p.muTalpha * (x idxTalpha - p.qTalpha))
    (p.alphaI10 * x idxI - p.deltaI10Igamma * x idxIgamma - p.muI10 * (x idxI10 - p.qI10))
    (p.betaI12 * x idxIgamma * x idxI - p.muI12 * (x idxI12 - p.qI12))
    (p.betaI15 * x idxIgamma * x idxI - p.muI15 * (x idxI15 - p.qI15))
    (p.betaI17 * x idxIgamma * x idxI - p.muI17 * (x idxI17 - p.qI17))

/-- Definitional unfolding of `stateRHS`. -/
theorem stateRHS_def (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u =
      mkState
        (p.omega - p.beta * x idxS * x idxB - p.gamma * x idxS - p.mu1 * x idxS -
          u ctrlD11 * x idxS - u ctrlD21 * x idxS + u ctrlD31 * x idxS)
        (p.beta * x idxS * x idxB - p.delta * x idxI - p.mu1 * x idxI -
          u ctrlD12 * x idxI - u ctrlD22 * x idxI)
        ((p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * x idxI -
          p.y * x idxB - p.mu2 * x idxB - (u ctrlD13) ^ 2 * x idxB)
        (p.alphaIgamma * x idxI -
          (p.deltaIgammaTalpha * x idxTalpha + p.deltaIgammaI12 * x idxI12 +
            p.deltaIgammaI15 * x idxI15 + p.deltaIgammaI17 * x idxI17) * x idxI -
          p.muIgamma * (x idxIgamma - p.qIgamma))
        (p.betaTalpha * x idxIgamma * x idxI - p.muTalpha * (x idxTalpha - p.qTalpha))
        (p.alphaI10 * x idxI - p.deltaI10Igamma * x idxIgamma - p.muI10 * (x idxI10 - p.qI10))
        (p.betaI12 * x idxIgamma * x idxI - p.muI12 * (x idxI12 - p.qI12))
        (p.betaI15 * x idxIgamma * x idxI - p.muI15 * (x idxI15 - p.qI15))
        (p.betaI17 * x idxIgamma * x idxI - p.muI17 * (x idxI17 - p.qI17)) := rfl

@[simp, grind =] theorem stateRHS_idxS (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxS = p.omega - p.beta * x idxS * x idxB - p.gamma * x idxS -
      p.mu1 * x idxS - u ctrlD11 * x idxS - u ctrlD21 * x idxS + u ctrlD31 * x idxS := rfl
@[simp, grind =] theorem stateRHS_idxI (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxI = p.beta * x idxS * x idxB - p.delta * x idxI - p.mu1 * x idxI -
      u ctrlD12 * x idxI - u ctrlD22 * x idxI := rfl
@[simp, grind =] theorem stateRHS_idxB (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxB = (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * x idxI -
      p.y * x idxB - p.mu2 * x idxB - (u ctrlD13) ^ 2 * x idxB := rfl
@[simp, grind =] theorem stateRHS_idxIgamma (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxIgamma = p.alphaIgamma * x idxI -
      (p.deltaIgammaTalpha * x idxTalpha + p.deltaIgammaI12 * x idxI12 +
        p.deltaIgammaI15 * x idxI15 + p.deltaIgammaI17 * x idxI17) * x idxI -
      p.muIgamma * (x idxIgamma - p.qIgamma) := rfl
@[simp, grind =] theorem stateRHS_idxTalpha (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxTalpha =
      p.betaTalpha * x idxIgamma * x idxI - p.muTalpha * (x idxTalpha - p.qTalpha) := rfl
@[simp, grind =] theorem stateRHS_idxI10 (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxI10 =
      p.alphaI10 * x idxI - p.deltaI10Igamma * x idxIgamma - p.muI10 * (x idxI10 - p.qI10) := rfl
@[simp, grind =] theorem stateRHS_idxI12 (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxI12 =
      p.betaI12 * x idxIgamma * x idxI - p.muI12 * (x idxI12 - p.qI12) := rfl
@[simp, grind =] theorem stateRHS_idxI15 (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxI15 =
      p.betaI15 * x idxIgamma * x idxI - p.muI15 * (x idxI15 - p.qI15) := rfl
@[simp, grind =] theorem stateRHS_idxI17 (p : LepraParams) (x : State) (u : Control) :
    stateRHS p x u idxI17 =
      p.betaI17 * x idxIgamma * x idxI - p.muI17 * (x idxI17 - p.qI17) := rfl

/-- Joint $C^\infty$ smoothness of `(x, u) ↦ stateRHS p x u` on `State × Control`. -/
theorem contDiff_stateRHS (p : LepraParams) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2) := by
  have heq : (fun q : State × Control ↦ stateRHS p q.1 q.2) =
      (EuclideanSpace.equiv (Fin 9) ℝ).symm ∘
        fun q : State × Control ↦ fun j : Fin 9 ↦ stateRHS p q.1 q.2 j := by
    ext q j; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 9) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  have hx (i : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ q.1 i) :=
    ((EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff :
      ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj i : State → ℝ)).comp contDiff_fst
  have hu (k : Fin 8) : ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ q.2 k) :=
    contDiff_pi.mp contDiff_snd k
  fin_cases j
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxS)
    simp only [stateRHS_idxS]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxI)
    simp only [stateRHS_idxI]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxB)
    simp only [stateRHS_idxB]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxIgamma)
    simp only [stateRHS_idxIgamma]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxTalpha)
    simp only [stateRHS_idxTalpha]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxI10)
    simp only [stateRHS_idxI10]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxI12)
    simp only [stateRHS_idxI12]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxI15)
    simp only [stateRHS_idxI15]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : State × Control ↦ stateRHS p q.1 q.2 idxI17)
    simp only [stateRHS_idxI17]; fun_prop

/-- Joint continuity of `(x, u) ↦ stateRHS p x u` on `State × Control`. -/
theorem continuous_stateRHS (p : LepraParams) :
    Continuous (fun q : State × Control ↦ stateRHS p q.1 q.2) :=
  (contDiff_stateRHS p).continuous

/-! ### Control box, coordinate clamping, admissible controls, and local Lipschitz bound -/

/-- Compact hyperrectangle `∏_k [0, dMax k]` of admissible instantaneous MDT drug dosages. -/
def controlBox (dMax : Control) : Set Control :=
  {u | ∀ k, u k ∈ Set.Icc 0 (dMax k)}

/-- Definitional unfolding of `controlBox`. -/
theorem controlBox_def (dMax : Control) :
    controlBox dMax = {u | ∀ k, u k ∈ Set.Icc 0 (dMax k)} := rfl

@[simp, grind =] theorem mem_controlBox_iff {dMax u : Control} :
    u ∈ controlBox dMax ↔ ∀ k, u k ∈ Set.Icc 0 (dMax k) := Iff.rfl

/-- Compactness of `controlBox dMax` in `Control`. -/
theorem isCompact_controlBox (dMax : Control) : IsCompact (controlBox dMax) := by
  have heq : controlBox dMax = Set.pi Set.univ (fun k ↦ Set.Icc 0 (dMax k)) := by
    ext u
    constructor
    · intro hu k _; exact hu k
    · intro hu k; exact hu k (Set.mem_univ k)
  exact heq ▸ isCompact_univ_pi fun k ↦ isCompact_Icc

/-- Convexity of `controlBox dMax` in `Control`. -/
theorem convex_controlBox (dMax : Control) : Convex ℝ (controlBox dMax) :=
  fun _ hx _ hy _ _ ha hb hab k ↦ convex_Icc 0 (dMax k) (hx k) (hy k) ha hb hab

/-- The zero control belongs to `controlBox dMax` whenever `0 ≤ dMax k` for every `k`. -/
theorem zero_mem_controlBox {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k) :
    (0 : Control) ∈ controlBox dMax :=
  fun k ↦ ⟨le_rfl, hdMax k⟩

/-- Uniform sup-norm bound `‖u‖ ≤ ‖dMax‖` for every `u ∈ controlBox dMax`. -/
theorem norm_le_of_mem_controlBox {dMax u : Control} (hu : u ∈ controlBox dMax) :
    ‖u‖ ≤ ‖dMax‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg dMax)).mpr fun k ↦ ?_
  have hk := hu k
  rw [Real.norm_eq_abs, abs_of_nonneg hk.1]
  exact hk.2.trans ((le_abs_self (dMax k)).trans (norm_le_pi_norm dMax k))

/-- Coordinatewise clamping `k ↦ max 0 (min (dMax k) (u k))` onto `[0, dMax k]`. -/
def clampControl (dMax : Control) (u : Control) : Control :=
  fun k ↦ max 0 (min (dMax k) (u k))

/-- Definitional unfolding of `clampControl`. -/
theorem clampControl_def (dMax : Control) (u : Control) :
    clampControl dMax u = fun k ↦ max 0 (min (dMax k) (u k)) := rfl

@[simp, grind =] theorem clampControl_apply (dMax : Control) (u : Control) (k : Fin 8) :
    clampControl dMax u k = max 0 (min (dMax k) (u k)) := rfl

/-- `clampControl dMax u` lies in `controlBox dMax` whenever `0 ≤ dMax k` for all `k`. -/
theorem clampControl_mem_controlBox {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k) (u : Control) :
    clampControl dMax u ∈ controlBox dMax :=
  fun k ↦ ⟨le_max_left _ _, max_le (hdMax k) (min_le_left _ _)⟩

/-- `clampControl dMax` fixes every control vector already in `controlBox dMax`. -/
theorem clampControl_eq_self_of_mem {dMax u : Control} (hu : u ∈ controlBox dMax) :
    clampControl dMax u = u := by
  ext k; rw [clampControl_apply, min_eq_right (hu k).2, max_eq_right (hu k).1]

/-- Continuity of `clampControl dMax : Control → Control`. -/
theorem continuous_clampControl (dMax : Control) : Continuous (clampControl dMax) :=
  continuous_pi fun k ↦ continuous_const.max (continuous_const.min (continuous_apply k))

/-- Uniform local Lipschitz bound for `stateRHS p · u` on `Metric.closedBall 0 R` across all
`u ∈ controlBox dMax`. -/
theorem exists_lipschitz_stateRHS_closedBall (p : LepraParams) (dMax : Control) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ controlBox dMax, ∀ x ∈ Metric.closedBall (0 : State) R,
      ∀ y ∈ Metric.closedBall (0 : State) R,
      ‖stateRHS p x u - stateRHS p y u‖ ≤ L * ‖x - y‖ := by
  let Df : State × Control → State →L[ℝ] State := fun q ↦
    (fderiv ℝ (fun z : State × Control ↦ stateRHS p z.1 z.2) q).comp
      (ContinuousLinearMap.inl ℝ State Control)
  have hDf_cont : Continuous Df :=
    ContinuousLinearMap.compL ℝ State (State × Control) State |>.flip
      (ContinuousLinearMap.inl ℝ State Control) |>.continuous.comp
      ((contDiff_stateRHS p).continuous_fderiv (by simp))
  have hcomp : IsCompact (Metric.closedBall (0 : State) R ×ˢ controlBox dMax) :=
    (isCompact_closedBall (0 : State) R).prod (isCompact_controlBox dMax)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hDf_cont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun u hu x hx y hy ↦ ?_⟩
  have hfderiv : ∀ z ∈ Metric.closedBall (0 : State) R,
      HasFDerivAt (fun w ↦ stateRHS p w u) (Df (z, u)) z := fun z _ ↦ by
    have h1 := ((contDiff_stateRHS p).differentiable (by simp) (z, u)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : State ↦ (w, u)) (ContinuousLinearMap.inl ℝ State Control) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const u z)
    exact h1.comp z h2
  exact (convex_closedBall (0 : State) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hfderiv z hz).hasFDerivWithinAt)
    (fun z hz ↦ (hM (z, u) ⟨hz, hu⟩).trans (le_max_left M 0)) hy hx

/-- Admissible measurable MDT control curves on `[0, T]` taking values in `controlBox dMax`
everywhere on `[0, T]`. -/
def admissibleControls (T : ℝ) (dMax : Control) : Set (ℝ → Control) :=
  {dCtrl | AEStronglyMeasurable dCtrl (volume.restrict (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, dCtrl t ∈ controlBox dMax}

/-- Definitional unfolding of `admissibleControls`. -/
theorem admissibleControls_def (T : ℝ) (dMax : Control) :
    admissibleControls T dMax =
      {dCtrl | AEStronglyMeasurable dCtrl (volume.restrict (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, dCtrl t ∈ controlBox dMax} := rfl

@[simp, grind =] theorem mem_admissibleControls_iff {T : ℝ} {dMax : Control} {dCtrl : ℝ → Control} :
    dCtrl ∈ admissibleControls T dMax ↔
      AEStronglyMeasurable dCtrl (volume.restrict (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, dCtrl t ∈ controlBox dMax := Iff.rfl

/-- The identically zero control curve belongs to `admissibleControls T dMax` whenever
`∀ k, 0 ≤ dMax k`. -/
theorem zero_mem_admissibleControls {T : ℝ} {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k) :
    (0 : ℝ → Control) ∈ admissibleControls T dMax :=
  ⟨aestronglyMeasurable_const, fun _ _ ↦ zero_mem_controlBox hdMax⟩

/-- Clamping a measurable control curve that lies almost everywhere in `controlBox dMax` produces
an element of `admissibleControls T dMax` agreeing with the original control almost everywhere on
`[0, T]`. -/
theorem clampControl_mem_admissibleControls_and_ae_eq {T : ℝ} {dMax : Control}
    {dCtrl : ℝ → Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (hmeas : AEStronglyMeasurable dCtrl (volume.restrict (Icc 0 T)))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), dCtrl t ∈ controlBox dMax) :
    (fun t ↦ clampControl dMax (dCtrl t)) ∈ admissibleControls T dMax ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), clampControl dMax (dCtrl t) = dCtrl t) :=
  ⟨⟨(continuous_clampControl dMax).comp_aestronglyMeasurable hmeas,
    fun t _ ↦ clampControl_mem_controlBox hdMax (dCtrl t)⟩,
    hae.mono fun _ ht ↦ clampControl_eq_self_of_mem ht⟩

/-! ### Running cost, Bolza/Lagrange cost functional, and trajectory predicates -/

/-- Instantaneous running cost (Lagrangian) `L(x, u)` penalizing infected cells, bacterial load,
and quadratic/cubic MDT drug dosages. -/
def runningCost (w : CostWeights) (x : State) (u : Control) : ℝ :=
  x idxI + x idxB +
    w.pWeight * ((u ctrlD11) ^ 2 + (u ctrlD12) ^ 2 + (u ctrlD13) ^ 3) +
    w.qWeight * ((u ctrlD21) ^ 2 + (u ctrlD22) ^ 2 + (u ctrlD23) ^ 3) +
    w.rWeight * ((u ctrlD31) ^ 2 + (u ctrlD33) ^ 2)

/-- Definitional unfolding of `runningCost`. -/
theorem runningCost_def (w : CostWeights) (x : State) (u : Control) :
    runningCost w x u = x idxI + x idxB +
      w.pWeight * ((u ctrlD11) ^ 2 + (u ctrlD12) ^ 2 + (u ctrlD13) ^ 3) +
      w.qWeight * ((u ctrlD21) ^ 2 + (u ctrlD22) ^ 2 + (u ctrlD23) ^ 3) +
      w.rWeight * ((u ctrlD31) ^ 2 + (u ctrlD33) ^ 2) := rfl

@[simp, grind =] theorem runningCost_apply (w : CostWeights) (x : State) (u : Control) :
    runningCost w x u = x idxI + x idxB +
      w.pWeight * ((u ctrlD11) ^ 2 + (u ctrlD12) ^ 2 + (u ctrlD13) ^ 3) +
      w.qWeight * ((u ctrlD21) ^ 2 + (u ctrlD22) ^ 2 + (u ctrlD23) ^ 3) +
      w.rWeight * ((u ctrlD31) ^ 2 + (u ctrlD33) ^ 2) := rfl

/-- Joint continuity of `(x, u) ↦ runningCost w x u` on `State × Control`. -/
theorem continuous_runningCost (w : CostWeights) :
    Continuous (fun q : State × Control ↦ runningCost w q.1 q.2) := by
  have hx (i : Fin 9) : Continuous (fun q : State × Control ↦ q.1 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_fst
  have hu (k : Fin 8) : Continuous (fun q : State × Control ↦ q.2 k) :=
    (continuous_apply k).comp continuous_snd
  simp only [runningCost_apply]; fun_prop

/-- Nonnegativity of `runningCost w x u` when `0 ≤ x idxI`, `0 ≤ x idxB`, `w.HasNonneg`, and
`u ∈ controlBox dMax`. -/
theorem runningCost_nonneg {w : CostWeights} {x : State} {u dMax : Control}
    (hI : 0 ≤ x idxI) (hB : 0 ≤ x idxB) (hw : w.HasNonneg) (hu : u ∈ controlBox dMax) :
    0 ≤ runningCost w x u := by
  rcases hw with ⟨hP, hQ, hR⟩
  have h13 : 0 ≤ (u ctrlD13) ^ 3 := pow_nonneg (hu ctrlD13).1 3
  have h23 : 0 ≤ (u ctrlD23) ^ 3 := pow_nonneg (hu ctrlD23).1 3
  rw [runningCost_apply]; positivity

/-- Total Lagrange cost functional `J_min` over `[0, T]`. -/
noncomputable def costFunctional (w : CostWeights) (T : ℝ)
    (xTraj : ℝ → State) (dCtrl : ℝ → Control) : ℝ :=
  ∫ t in (0 : ℝ)..T, runningCost w (xTraj t) (dCtrl t)

/-- Definitional unfolding of `costFunctional`. -/
theorem costFunctional_def (w : CostWeights) (T : ℝ)
    (xTraj : ℝ → State) (dCtrl : ℝ → Control) :
    costFunctional w T xTraj dCtrl = ∫ t in (0 : ℝ)..T, runningCost w (xTraj t) (dCtrl t) := rfl

/-- Integrability of `t ↦ runningCost w (xTraj t) (dCtrl t)` on `[0, T]` for continuous `xTraj`
and admissible `dCtrl`. -/
theorem integrableOn_runningCost {w : CostWeights} {T : ℝ} {dMax : Control}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) :
    IntegrableOn (fun t ↦ runningCost w (xTraj t) (dCtrl t)) (Icc 0 T) := by
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  have hK : IsCompact (Metric.closedBall (0 : State) (max Mx 0) ×ˢ controlBox dMax) :=
    (isCompact_closedBall (0 : State) (max Mx 0)).prod (isCompact_controlBox dMax)
  obtain ⟨ML, hML⟩ := hK.exists_bound_of_continuousOn (continuous_runningCost w).continuousOn
  refine (integrableOn_const (C := ML) (hs := measure_Icc_lt_top.ne)).mono'
    ((continuous_runningCost w).comp_aestronglyMeasurable
      ((hx.aestronglyMeasurable measurableSet_Icc).prodMk hu.1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hML (xTraj t, dCtrl t)
    ⟨by simpa using (hMx t ht).trans (le_max_left Mx 0), hu.2 t ht⟩

/-- Invariance of `costFunctional` under pointwise equality of `xTraj` on `[0, T]` and
almost-everywhere equality of `dCtrl` on `[0, T]` when `0 ≤ T`. -/
theorem costFunctional_congr_ae {w : CostWeights} {T : ℝ}
    {x1 x2 : ℝ → State} {u1 u2 : ℝ → Control} (hT : 0 ≤ T)
    (hx : EqOn x1 x2 (Icc 0 T)) (hu : ∀ᵐ t ∂volume.restrict (Icc 0 T), u1 t = u2 t) :
    costFunctional w T x1 u1 = costFunctional w T x2 u2 := by
  rw [costFunctional_def, costFunctional_def]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hT]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu] with t hut ht
  rw [hx (Ioc_subset_Icc_self ht), hut (Ioc_subset_Icc_self ht)]

/-- Carathéodory integral trajectory of the controlled Type-I Lepra reaction system on `[0, T]`
starting from `x0` under control `dCtrl`. -/
def IsStateTrajectory (p : LepraParams) (T : ℝ) (x0 : State)
    (dCtrl : ℝ → Control) (xTraj : ℝ → State) : Prop :=
  ContinuousOn xTraj (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, xTraj t = x0 + ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) (dCtrl s)

/-- Definitional unfolding of `IsStateTrajectory`. -/
theorem isStateTrajectory_def (p : LepraParams) (T : ℝ) (x0 : State)
    (dCtrl : ℝ → Control) (xTraj : ℝ → State) :
    IsStateTrajectory p T x0 dCtrl xTraj = (ContinuousOn xTraj (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, xTraj t = x0 + ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) (dCtrl s)) := rfl

@[simp, grind =] theorem isStateTrajectory_iff (p : LepraParams) (T : ℝ) (x0 : State)
    (dCtrl : ℝ → Control) (xTraj : ℝ → State) :
    IsStateTrajectory p T x0 dCtrl xTraj ↔ ContinuousOn xTraj (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, xTraj t = x0 + ∫ s in (0 : ℝ)..t, stateRHS p (xTraj s) (dCtrl s) := Iff.rfl

/-- Classical $C^1$ trajectory of the controlled Type-I Lepra reaction system on `[0, T]`. -/
def IsClassicalTrajectory (p : LepraParams) (T : ℝ) (x0 : State)
    (dCtrl : ℝ → Control) (xTraj : ℝ → State) : Prop :=
  ContDiffOn ℝ 1 xTraj (Icc 0 T) ∧ xTraj 0 = x0 ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt xTraj (stateRHS p (xTraj t) (dCtrl t)) (Icc 0 T) t

/-- Definitional unfolding of `IsClassicalTrajectory`. -/
theorem isClassicalTrajectory_def (p : LepraParams) (T : ℝ) (x0 : State)
    (dCtrl : ℝ → Control) (xTraj : ℝ → State) :
    IsClassicalTrajectory p T x0 dCtrl xTraj = (ContDiffOn ℝ 1 xTraj (Icc 0 T) ∧ xTraj 0 = x0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt xTraj (stateRHS p (xTraj t) (dCtrl t)) (Icc 0 T) t) := rfl

@[simp, grind =] theorem isClassicalTrajectory_iff (p : LepraParams) (T : ℝ) (x0 : State)
    (dCtrl : ℝ → Control) (xTraj : ℝ → State) :
    IsClassicalTrajectory p T x0 dCtrl xTraj ↔ ContDiffOn ℝ 1 xTraj (Icc 0 T) ∧ xTraj 0 = x0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt xTraj (stateRHS p (xTraj t) (dCtrl t)) (Icc 0 T) t :=
  Iff.rfl

/-- Forward nonnegativity of the three cell/bacterial population compartments `(S, I, B)` on
`[0, T]`. -/
def IsNonnegPopTrajectory (T : ℝ) (xTraj : ℝ → State) : Prop :=
  ∀ t ∈ Icc 0 T, 0 ≤ xTraj t idxS ∧ 0 ≤ xTraj t idxI ∧ 0 ≤ xTraj t idxB

/-- Definitional unfolding of `IsNonnegPopTrajectory`. -/
theorem isNonnegPopTrajectory_def (T : ℝ) (xTraj : ℝ → State) :
    IsNonnegPopTrajectory T xTraj =
      (∀ t ∈ Icc 0 T, 0 ≤ xTraj t idxS ∧ 0 ≤ xTraj t idxI ∧ 0 ≤ xTraj t idxB) := rfl

@[simp, grind =] theorem isNonnegPopTrajectory_iff (T : ℝ) (xTraj : ℝ → State) :
    IsNonnegPopTrajectory T xTraj ↔
      ∀ t ∈ Icc 0 T, 0 ≤ xTraj t idxS ∧ 0 ≤ xTraj t idxI ∧ 0 ≤ xTraj t idxB := Iff.rfl

/-- Unconstrained optimal state-control process minimizing `costFunctional w T` over all admissible
control-trajectory pairs on `[0, T]`. -/
def IsOptimalProcess (p : LepraParams) (w : CostWeights) (T : ℝ) (dMax : Control) (x0 : State)
    (xOpt : ℝ → State) (dOpt : ℝ → Control) : Prop :=
  dOpt ∈ admissibleControls T dMax ∧ IsStateTrajectory p T x0 dOpt xOpt ∧
    ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
      IsStateTrajectory p T x0 dCtrl xTraj →
      costFunctional w T xOpt dOpt ≤ costFunctional w T xTraj dCtrl

/-- Definitional unfolding of `IsOptimalProcess`. -/
theorem isOptimalProcess_def (p : LepraParams) (w : CostWeights) (T : ℝ) (dMax : Control)
    (x0 : State) (xOpt : ℝ → State) (dOpt : ℝ → Control) :
    IsOptimalProcess p w T dMax x0 xOpt dOpt =
      (dOpt ∈ admissibleControls T dMax ∧ IsStateTrajectory p T x0 dOpt xOpt ∧
        ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
          IsStateTrajectory p T x0 dCtrl xTraj →
          costFunctional w T xOpt dOpt ≤ costFunctional w T xTraj dCtrl) := rfl

@[simp, grind =] theorem isOptimalProcess_iff (p : LepraParams) (w : CostWeights) (T : ℝ)
    (dMax : Control) (x0 : State) (xOpt : ℝ → State) (dOpt : ℝ → Control) :
    IsOptimalProcess p w T dMax x0 xOpt dOpt ↔
      dOpt ∈ admissibleControls T dMax ∧ IsStateTrajectory p T x0 dOpt xOpt ∧
        ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
          IsStateTrajectory p T x0 dCtrl xTraj →
          costFunctional w T xOpt dOpt ≤ costFunctional w T xTraj dCtrl := Iff.rfl

/-- State-constrained optimal process minimizing `costFunctional w T` over all admissible
control-trajectory pairs satisfying `IsNonnegPopTrajectory T`. -/
def IsStateConstrainedOptimalProcess (p : LepraParams) (w : CostWeights) (T : ℝ) (dMax : Control)
    (x0 : State) (xOpt : ℝ → State) (dOpt : ℝ → Control) : Prop :=
  dOpt ∈ admissibleControls T dMax ∧ IsStateTrajectory p T x0 dOpt xOpt ∧
    IsNonnegPopTrajectory T xOpt ∧
    ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
      IsStateTrajectory p T x0 dCtrl xTraj → IsNonnegPopTrajectory T xTraj →
      costFunctional w T xOpt dOpt ≤ costFunctional w T xTraj dCtrl

/-- Definitional unfolding of `IsStateConstrainedOptimalProcess`. -/
theorem isStateConstrainedOptimalProcess_def (p : LepraParams) (w : CostWeights) (T : ℝ)
    (dMax : Control) (x0 : State) (xOpt : ℝ → State) (dOpt : ℝ → Control) :
    IsStateConstrainedOptimalProcess p w T dMax x0 xOpt dOpt =
      (dOpt ∈ admissibleControls T dMax ∧ IsStateTrajectory p T x0 dOpt xOpt ∧
        IsNonnegPopTrajectory T xOpt ∧
        ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
          IsStateTrajectory p T x0 dCtrl xTraj → IsNonnegPopTrajectory T xTraj →
          costFunctional w T xOpt dOpt ≤ costFunctional w T xTraj dCtrl) := rfl

@[simp, grind =] theorem isStateConstrainedOptimalProcess_iff (p : LepraParams) (w : CostWeights)
    (T : ℝ) (dMax : Control) (x0 : State) (xOpt : ℝ → State) (dOpt : ℝ → Control) :
    IsStateConstrainedOptimalProcess p w T dMax x0 xOpt dOpt ↔
      dOpt ∈ admissibleControls T dMax ∧ IsStateTrajectory p T x0 dOpt xOpt ∧
        IsNonnegPopTrajectory T xOpt ∧
        ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
          IsStateTrajectory p T x0 dCtrl xTraj → IsNonnegPopTrajectory T xTraj →
          costFunctional w T xOpt dOpt ≤ costFunctional w T xTraj dCtrl := Iff.rfl

/-! ### Trajectory characterizations, classical equivalence, and unconditional uniqueness -/

/-- Every Carathéodory trajectory on `[0, T]` (`0 ≤ T`) takes the prescribed initial value `x0` at
`t = 0`. -/
theorem IsStateTrajectory.initial {p : LepraParams} {T : ℝ} {x0 : State}
    {dCtrl : ℝ → Control} {xTraj : ℝ → State}
    (hx : IsStateTrajectory p T x0 dCtrl xTraj) (hT : 0 ≤ T) :
    xTraj 0 = x0 := by
  simpa only [intervalIntegral.integral_same, add_zero] using hx.2 0 ⟨le_rfl, hT⟩

private lemma integrableOn_stateRHS_of_ae_bound (p : LepraParams) {T C : ℝ}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hx : ContinuousOn xTraj (Icc 0 T))
    (hmeas : AEStronglyMeasurable dCtrl (volume.restrict (Icc 0 T)))
    (hbnd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖dCtrl t‖ ≤ C) :
    IntegrableOn (fun t ↦ stateRHS p (xTraj t) (dCtrl t)) (Icc 0 T) := by
  let F : State × Control → State := Function.uncurry (stateRHS p)
  have hF_cont : Continuous F := continuous_stateRHS p
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  have hK : IsCompact
      (Metric.closedBall (0 : State) (max Mx 0) ×ˢ Metric.closedBall (0 : Control) (max C 0)) :=
    (isCompact_closedBall (0 : State) (max Mx 0)).prod
      (isCompact_closedBall (0 : Control) (max C 0))
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hF_cont.continuousOn
  have hpair : AEStronglyMeasurable (fun t ↦ (xTraj t, dCtrl t)) (volume.restrict (Icc 0 T)) :=
    (hx.aestronglyMeasurable measurableSet_Icc).prodMk hmeas
  have hmeas_rhs : AEStronglyMeasurable (fun t ↦ F (xTraj t, dCtrl t))
      (volume.restrict (Icc 0 T)) :=
    hF_cont.comp_aestronglyMeasurable hpair
  have hconst : Integrable (fun _ : ℝ ↦ Mf) (volume.restrict (Icc 0 T)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  exact hconst.mono' hmeas_rhs (by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hbnd] with t ht hct
    have hx_mem : xTraj t ∈ Metric.closedBall (0 : State) (max Mx 0) :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hMx t ht).trans (le_max_left Mx 0))
    have hu_mem : dCtrl t ∈ Metric.closedBall (0 : Control) (max C 0) :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hct.trans (le_max_left C 0))
    exact hMf (xTraj t, dCtrl t) ⟨hx_mem, hu_mem⟩)

/-- Integrability of `t ↦ stateRHS p (xTraj t) (dCtrl t)` on `[0, T]` for continuous `xTraj` and
admissible `dCtrl`. -/
theorem integrableOn_stateRHS (p : LepraParams) {T : ℝ} {dMax : Control}
    {xTraj : ℝ → State} {dCtrl : ℝ → Control}
    (hx : ContinuousOn xTraj (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) :
    IntegrableOn (fun t ↦ stateRHS p (xTraj t) (dCtrl t)) (Icc 0 T) :=
  integrableOn_stateRHS_of_ae_bound p hx hu.1 <|
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ norm_le_of_mem_controlBox (hu.2 t ht)

/-- Equivalence between `IsStateTrajectory` and absolute continuity with initial value `x0` and
almost-everywhere derivative `stateRHS p (xTraj t) (dCtrl t)` on `[0, T]`. -/
theorem isStateTrajectory_iff_absolutelyContinuousOnInterval {p : LepraParams} {T : ℝ}
    {dMax : Control} {x0 : State} {dCtrl : ℝ → Control} {xTraj : ℝ → State}
    (hT : 0 ≤ T) (hu : dCtrl ∈ admissibleControls T dMax) :
    IsStateTrajectory p T x0 dCtrl xTraj ↔
      AbsolutelyContinuousOnInterval xTraj 0 T ∧ xTraj 0 = x0 ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt xTraj (stateRHS p (xTraj t) (dCtrl t)) t := by
  constructor
  · intro hx
    have hx0 : xTraj 0 = x0 := hx.initial hT
    have hac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := xTraj) hT (integrableOn_stateRHS p hx.1 hu)).mpr
      fun t ht ↦ by rw [hx0]; exact hx.2 t ht
    exact ⟨hac.1, hx0, hac.2⟩
  · rintro ⟨hac, hx0, hderiv⟩
    have hx_cont : ContinuousOn xTraj (Icc 0 T) := uIcc_of_le hT ▸ hac.continuousOn'
    have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := xTraj) hT (integrableOn_stateRHS p hx_cont hu)).mp ⟨hac, hderiv⟩
    exact ⟨hx_cont, fun t ht ↦ by rw [← hx0]; exact heq t ht⟩

/-- Invariance of `IsStateTrajectory` under almost-everywhere modification of the control curve on
`[0, T]`. -/
theorem IsStateTrajectory.congr_control_ae {p : LepraParams} {T : ℝ} {x0 : State}
    {u1 u2 : ℝ → Control} {xTraj : ℝ → State}
    (hx : IsStateTrajectory p T x0 u1 xTraj)
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), u1 t = u2 t) :
    IsStateTrajectory p T x0 u2 xTraj := by
  refine ⟨hx.1, fun t ht ↦ ?_⟩
  rw [hx.2 t ht]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht.1]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hst
  rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]

/-- For `0 < T` and continuous controls `dCtrl` on `[0, T]`, classical $C^1$ trajectories coincide
with Carathéodory state trajectories. -/
theorem isClassicalTrajectory_iff_isStateTrajectory {p : LepraParams} {T : ℝ}
    {x0 : State} {dCtrl : ℝ → Control} {xTraj : ℝ → State}
    (hT : 0 < T) (hu_cont : ContinuousOn dCtrl (Icc 0 T)) :
    IsClassicalTrajectory p T x0 dCtrl xTraj ↔
      IsStateTrajectory p T x0 dCtrl xTraj := by
  let F : State × Control → State := Function.uncurry (stateRHS p)
  have hF_cont : Continuous F := continuous_stateRHS p
  constructor
  · rintro ⟨hcd, hx0, hderiv⟩
    have hx_cont : ContinuousOn xTraj (Icc 0 T) := hcd.continuousOn
    have hcomp_cont : ContinuousOn (fun s ↦ (xTraj s, dCtrl s)) (Icc 0 T) :=
      hx_cont.prodMk hu_cont
    have hrhs_cont : ContinuousOn (fun s ↦ F (xTraj s, dCtrl s)) (Icc 0 T) :=
      hF_cont.comp_continuousOn' hcomp_cont
    refine ⟨hx_cont, fun t ht ↦ ?_⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [hx0]
    · have hint : IntervalIntegrable (fun s ↦ F (xTraj s, dCtrl s)) volume 0 t :=
        (hrhs_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht0.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le
        (hx_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        hint
      rw [hftc, hx0, add_sub_cancel]
  · rintro ⟨hx_cont, heq⟩
    have hx0 : xTraj 0 = x0 := by
      simpa only [intervalIntegral.integral_same, add_zero] using heq 0 ⟨le_rfl, hT.le⟩
    let gSub : Icc 0 T → State := fun s ↦ F (xTraj s, dCtrl s)
    have hpair_cont : Continuous (fun s : Icc 0 T ↦ (xTraj s, dCtrl s)) :=
      (hx_cont.comp_continuous continuous_subtype_val Subtype.prop).prodMk
        (hu_cont.comp_continuous continuous_subtype_val Subtype.prop)
    have hgSub_cont : Continuous gSub := hF_cont.comp hpair_cont
    let g : ℝ → State := IccExtend hT.le gSub
    have hg_cont : Continuous g := hgSub_cont.Icc_extend'
    let xF : ℝ → State := fun t ↦ x0 + ∫ s in (0 : ℝ)..t, g s
    have hF_eq : EqOn xTraj xF (Icc 0 T) := by
      intro t ht
      rw [heq t ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' : s ∈ Icc 0 T :=
        ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      exact (IccExtend_of_mem hT.le gSub hs').symm
    have hF_deriv : ∀ t : ℝ, HasDerivAt xF (g t) t := fun t ↦
      (intervalIntegral.integral_hasStrictDerivAt_right (hg_cont.intervalIntegrable 0 t)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt).hasDerivAt.const_add x0
    have hF_c1 : ContDiff ℝ 1 xF :=
      contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hF_deriv t).differentiableAt,
        by simpa only [funext fun t ↦ (hF_deriv t).deriv] using hg_cont⟩
    refine ⟨hF_c1.contDiffOn.congr hF_eq, hx0, fun t ht ↦ ?_⟩
    have hgt : g t = stateRHS p (xTraj t) (dCtrl t) := IccExtend_of_mem hT.le gSub ht
    exact (hgt ▸ (hF_deriv t).hasDerivWithinAt).congr hF_eq (hF_eq ht)

/-- **Unconditional uniqueness of Carathéodory trajectories on `[0, T]`:** for `0 ≤ T` and any
measurable control curve `dCtrl` that is almost-everywhere bounded on `[0, T]`, any two
`IsStateTrajectory p T x0 dCtrl` trajectories agree identically on `[0, T]`. -/
theorem eqOn_of_isStateTrajectory {p : LepraParams} {T C : ℝ} {x0 : State}
    {dCtrl : ℝ → Control} {x1 x2 : ℝ → State} (_hT : 0 ≤ T)
    (hmeas : AEStronglyMeasurable dCtrl (volume.restrict (Icc 0 T)))
    (hbnd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖dCtrl t‖ ≤ C)
    (hx1 : IsStateTrajectory p T x0 dCtrl x1)
    (hx2 : IsStateTrajectory p T x0 dCtrl x2) :
    EqOn x1 x2 (Icc 0 T) := by
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hx1.1
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hx2.1
  let R : ℝ := max (max M1 M2) 0
  let Df : State × Control → State →L[ℝ] State := fun q ↦
    (fderiv ℝ (fun z : State × Control ↦ stateRHS p z.1 z.2) q).comp
      (ContinuousLinearMap.inl ℝ State Control)
  have hDf_cont : Continuous Df :=
    ContinuousLinearMap.compL ℝ State (State × Control) State |>.flip
      (ContinuousLinearMap.inl ℝ State Control) |>.continuous.comp
      ((contDiff_stateRHS p).continuous_fderiv (by simp))
  have hK : IsCompact
      (Metric.closedBall (0 : State) R ×ˢ Metric.closedBall (0 : Control) (max C 0)) :=
    (isCompact_closedBall (0 : State) R).prod (isCompact_closedBall (0 : Control) (max C 0))
  obtain ⟨L0, hL0⟩ := hK.exists_bound_of_continuousOn hDf_cont.continuousOn
  let L : ℝ := max L0 0
  have hlip_pt : ∀ u : Control, ‖u‖ ≤ max C 0 →
      ∀ y ∈ Metric.closedBall (0 : State) R, ∀ z ∈ Metric.closedBall (0 : State) R,
      ‖stateRHS p y u - stateRHS p z u‖ ≤ L * ‖y - z‖ := by
    intro u hu y hy z hz
    have hfderiv : ∀ w ∈ Metric.closedBall (0 : State) R,
        HasFDerivAt (fun v ↦ stateRHS p v u) (Df (w, u)) w := fun w _ ↦ by
      have h1 := ((contDiff_stateRHS p).differentiable (by simp) (w, u)).hasFDerivAt
      have h2 : HasFDerivAt (fun v : State ↦ (v, u)) (ContinuousLinearMap.inl ℝ State Control) w :=
        (hasFDerivAt_id w).prodMk (hasFDerivAt_const u w)
      exact h1.comp w h2
    exact (convex_closedBall (0 : State) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hfderiv w hw).hasFDerivWithinAt)
      (fun w hw ↦ (hL0 (w, u) ⟨hw, by simpa using hu⟩).trans (le_max_left L0 0)) hz hy
  have hint1 := integrableOn_stateRHS_of_ae_bound p hx1.1 hmeas hbnd
  have hint2 := integrableOn_stateRHS_of_ae_bound p hx2.1 hmeas hbnd
  have hu_cont : ContinuousOn (fun t ↦ ‖x1 t - x2 t‖) (Icc 0 T) := (hx1.1.sub hx2.1).norm
  have hgron : ∀ t ∈ Icc 0 T,
      ‖x1 t - x2 t‖ ≤ 0 + ∫ s in (0 : ℝ)..t, L * ‖x1 s - x2 s‖ := by
    intro t ht
    rw [zero_add]
    have hi1 : IntervalIntegrable (fun s ↦ stateRHS p (x1 s) (dCtrl s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint1.mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable (fun s ↦ stateRHS p (x2 s) (dCtrl s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint2.mono_set (Icc_subset_Icc_right ht.2))
    have hdiff : x1 t - x2 t =
        ∫ s in (0 : ℝ)..t, (stateRHS p (x1 s) (dCtrl s) - stateRHS p (x2 s) (dCtrl s)) := by
      rw [hx1.2 t ht, hx2.2 t ht, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi1 hi2]
    rw [hdiff]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      (((hu_cont.const_mul L).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbnd] with s hs hst
    have hs' : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    refine hlip_pt (dCtrl s) ((hs hs').trans (le_max_left C 0)) (x1 s) ?_ (x2 s) ?_
    · simpa [R] using (hM1 s hs').trans ((le_max_left M1 M2).trans (le_max_left _ 0))
    · simpa [R] using (hM2 s hs').trans ((le_max_right M1 M2).trans (le_max_left _ 0))
  have hle0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (C := L) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ le_max_right L0 0) hgron
  intro t ht
  have h0 := hle0 t ht
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-! ### Concrete clinical parameters, doubling rate, and baseline rate positivity -/

/-- Literature-compiled parameter set from Table 1 of Nayak, Sangeetha, and Vamsi. -/
noncomputable def table1Params : LepraParams where
  omega := 0.0220
  beta := 3.4400
  gamma := 0.1795
  mu1 := 0.0018
  delta := 0.2681
  alpha := 0.0630
  y := 0.0003
  mu2 := 0.5700
  alphaIgamma := 0.0003
  deltaIgammaTalpha := 0.005540
  deltaIgammaI12 := 0.009030
  deltaIgammaI15 := 0.006250
  deltaIgammaI17 := 0.004990
  muIgamma := 2.1600
  qIgamma := 0.1000
  betaTalpha := 0.0040
  muTalpha := 1.1120
  qTalpha := 0.1400
  alphaI10 := 0.0440
  deltaI10Igamma := 0.001460
  muI10 := 16.000
  qI10 := 0.1500
  betaI12 := 0.0110
  muI12 := 1.8800
  qI12 := 1.1100
  betaI15 := 0.0250
  muI15 := 2.1600
  qI15 := 0.2000
  betaI17 := 0.0290
  muI17 := 2.3400
  qI17 := 0.3170

/-- Tuned clinical simulation parameter set used in the 100-day MDT optimal-control studies. -/
noncomputable def clinicalParams : LepraParams where
  omega := 20.9
  beta := 0.3
  gamma := 0.01795
  mu1 := 0.00018
  delta := 0.2681
  alpha := 0.2
  y := 0.3
  mu2 := 0.57
  alphaIgamma := 0.0003
  deltaIgammaTalpha := 0.00554
  deltaIgammaI12 := 0.00903
  deltaIgammaI15 := 0.00625
  deltaIgammaI17 := 0.00499
  muIgamma := 2.16
  qIgamma := 0.1
  betaTalpha := 0.004
  muTalpha := 1.112
  qTalpha := 0.14
  alphaI10 := 0.044
  deltaI10Igamma := 0.00146
  muI10 := 16
  qI10 := 0.15
  betaI12 := 0.011
  muI12 := 1.88
  qI12 := 1.11
  betaI15 := 0.025
  muI15 := 2.16
  qI15 := 0.2
  betaI17 := 0.029
  muI17 := 2.34
  qI17 := 0.317

/-- Hazard-ratio proportional drug penalty weights `(P = 1, Q = 1.99, R = 7.1)`. -/
noncomputable def clinicalWeights : CostWeights where
  pWeight := 1
  qWeight := 1.99
  rWeight := 7.1

/-- Initial state `(5200, 0, 40, 5, 5, 15, 12, 12, 10)` used for 14-day bacterial-doubling
model validation. -/
noncomputable def validationInitState : State :=
  mkState 5200 0 40 5 5 15 12 12 10

/-- Initial state `(520, 275, 250, 50, 50, 75, 125, 125, 100)` used in the 100-day clinical
simulations. -/
noncomputable def clinicalInitState : State :=
  mkState 520 275 250 50 50 75 125 125 100

theorem table1Params_def : table1Params =
    { omega := 0.0220, beta := 3.4400, gamma := 0.1795, mu1 := 0.0018, delta := 0.2681,
      alpha := 0.0630, y := 0.0003, mu2 := 0.5700, alphaIgamma := 0.0003,
      deltaIgammaTalpha := 0.005540, deltaIgammaI12 := 0.009030, deltaIgammaI15 := 0.006250,
      deltaIgammaI17 := 0.004990, muIgamma := 2.1600, qIgamma := 0.1000, betaTalpha := 0.0040,
      muTalpha := 1.1120, qTalpha := 0.1400, alphaI10 := 0.0440, deltaI10Igamma := 0.001460,
      muI10 := 16.000, qI10 := 0.1500, betaI12 := 0.0110, muI12 := 1.8800, qI12 := 1.1100,
      betaI15 := 0.0250, muI15 := 2.1600, qI15 := 0.2000, betaI17 := 0.0290, muI17 := 2.3400,
      qI17 := 0.3170 } := rfl

theorem clinicalParams_def : clinicalParams =
    { omega := 20.9, beta := 0.3, gamma := 0.01795, mu1 := 0.00018, delta := 0.2681,
      alpha := 0.2, y := 0.3, mu2 := 0.57, alphaIgamma := 0.0003,
      deltaIgammaTalpha := 0.00554, deltaIgammaI12 := 0.00903, deltaIgammaI15 := 0.00625,
      deltaIgammaI17 := 0.00499, muIgamma := 2.16, qIgamma := 0.1, betaTalpha := 0.004,
      muTalpha := 1.112, qTalpha := 0.14, alphaI10 := 0.044, deltaI10Igamma := 0.00146,
      muI10 := 16, qI10 := 0.15, betaI12 := 0.011, muI12 := 1.88, qI12 := 1.11,
      betaI15 := 0.025, muI15 := 2.16, qI15 := 0.2, betaI17 := 0.029, muI17 := 2.34,
      qI17 := 0.317 } := rfl

theorem clinicalWeights_def : clinicalWeights =
    { pWeight := 1, qWeight := 1.99, rWeight := 7.1 } := rfl

theorem validationInitState_def : validationInitState =
    mkState 5200 0 40 5 5 15 12 12 10 := rfl

theorem clinicalInitState_def : clinicalInitState =
    mkState 520 275 250 50 50 75 125 125 100 := rfl

/-- Strict positivity of all 31 parameters in `table1Params`. -/
theorem hasPosParams_table1Params : table1Params.HasPosParams := by
  simp only [LepraParams.hasPosParams_iff, table1Params]
  norm_num

/-- Strict positivity of all 31 parameters in `clinicalParams`. -/
theorem hasPosParams_clinicalParams : clinicalParams.HasPosParams := by
  simp only [LepraParams.hasPosParams_iff, clinicalParams]
  norm_num

/-- Strict positivity of all three penalty weights in `clinicalWeights`. -/
theorem hasPos_clinicalWeights : clinicalWeights.HasPos := by
  simp only [CostWeights.hasPos_iff, clinicalWeights]
  norm_num

/-- Coordinatewise nonnegativity of `validationInitState`. -/
theorem nonneg_validationInitState (j : Fin 9) : 0 ≤ validationInitState j := by
  fin_cases j <;> simp [validationInitState, mkState]

/-- Strict coordinatewise positivity of `clinicalInitState`. -/
theorem pos_clinicalInitState (j : Fin 9) : 0 < clinicalInitState j := by
  fin_cases j <;> simp [clinicalInitState, mkState]

/-- Exponential growth/decay rate `Real.log 2 / doublingTime` associated with a doubling time. -/
noncomputable def doublingRate (doublingTime : ℝ) : ℝ :=
  Real.log 2 / doublingTime

/-- Definitional unfolding of `doublingRate`. -/
theorem doublingRate_def (doublingTime : ℝ) :
    doublingRate doublingTime = Real.log 2 / doublingTime := rfl

@[simp, grind =] theorem doublingRate_apply (doublingTime : ℝ) :
    doublingRate doublingTime = Real.log 2 / doublingTime := rfl

/-- Strict positivity of `doublingRate τ` for `0 < τ`. -/
theorem doublingRate_pos {τ : ℝ} (hτ : 0 < τ) : 0 < doublingRate τ :=
  div_pos (Real.log_pos (by norm_num)) hτ

/-- Exact doubling identity `Real.exp (doublingRate τ * τ) = 2` for `0 < τ`. -/
theorem exp_doublingRate_mul {τ : ℝ} (hτ : 0 < τ) :
    Real.exp (doublingRate τ * τ) = 2 := by
  rw [doublingRate_apply, div_mul_cancel₀ _ hτ.ne', Real.exp_log (by norm_num)]

/-- At `validationInitState` (`S_0 = 5200, I_0 = 0, B_0 = 40`) under zero drug control, any
parameter set satisfying `p.HasPosParams` produces a strictly positive initial infection rate
`stateRHS p validationInitState 0 idxI > 0`. -/
theorem pos_initial_infection_rate_validation {p : LepraParams} (hp : p.HasPosParams) :
    0 < stateRHS p validationInitState 0 idxI := by
  have hβ : 0 < p.beta := hp.2.1
  simp only [stateRHS_idxI, validationInitState, mkState_idxS, mkState_idxI, mkState_idxB,
    Pi.zero_apply, mul_zero, sub_zero]
  linarith

end Papers.arxiv_2306_01427
