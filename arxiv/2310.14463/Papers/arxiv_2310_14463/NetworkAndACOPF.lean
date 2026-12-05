module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rasoul Narimani,
   Daniel K. Molzahn, Katherine R. Davis, and Mariesa L. Crow, "Tightening QC
   Relaxations of AC Optimal Power Flow through Improved Linear Convex Envelopes",
   arXiv:2310.14463, https://arxiv.org/abs/2310.14463. Original paper copyright (c)
   2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.PolarLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FinCases

/-!
# Power Network Model and Polar AC Optimal Power Flow (`arXiv:2310.14463`, Section II)

This module formalizes the power network carrier, polar AC Optimal Power Flow (AC OPF)
operating point, feasibility predicate, quadratic generation cost objective, polar-admittance
and complex-phasor reformulations, exact sending-end current-magnitude identity, and concrete
2-bus and cyclic 3-bus network feasibility witnesses for Narimani et al., Section II.

## Main declarations

- `PowerNetwork`, `ACOperatingPoint`: genuine graph-based bus/generator/branch network and polar
  operating-point carriers without bundled `Prop` fields.
- `PowerNetwork.IsWellFormed`, `acThetaDiff`, `acObjective`, `IsACPowerFlowBalance`,
  `IsACLineFlowEquations`, `IsACOPFFeasible`: Section II AC OPF formulation (`(1a)`–`(1l)`).
- `PowerNetwork.yMag_sq_eq`, `polar_pSend_eq`, `polar_qSend_eq`, `polar_pRecv_eq`,
  `polar_qRecv_eq`, `polar_send_complex_eq`, `polar_recv_complex_eq`, `ac_current_sq_eq`,
  `ac_polarLift_mem_rotatedSecondOrderCone`: exact trigonometric, complex phasor, current-squared
  (matching `(5l)`–`(5m)` at an AC point), and `ProperCone.rotatedSecondOrderCone` bridges.
- `exampleTwoBusInductiveNetwork`, `exampleTwoBusACPoint`, `exampleThreeBusNetwork`,
  `exampleThreeBusACPoint`: non-vacuity and infeasibility witnesses on genuine non-degenerate AC
  grids (including a cyclic 3-bus mesh).

## Source correspondence

- `main2.tex`, Section II (`\label{OPF overview}`,
  eqs. `(1a)`–`(1l)`): network parameters, generation limits, nodal power balance, polar branch
  power flows, thermal limits, and polar admittance / current-squared bridges (`(5l)`–`(5m)`,
  `(6)`).

## Formalization Notes

None in Section II (see `README.md#formalization-notes` for Section III–Appendix discrepancies).
-/

@[expose] public section

namespace Papers.arxiv_2310_14463

/-! ### Power network and AC operating-point carriers -/

section Carriers

/-- Balanced single-phase AC power network with finite bus type `Bus`, generator type `Gen`, and
directed $\Pi$-circuit branch type `Line`, recording loads, shunts, quadratic generation costs,
polar/rectangular branch admittances, and voltage/angle/thermal limits. -/
@[ext]
structure PowerNetwork (Bus Gen Line : Type*) where
  /-- Set of angle-reference buses $\mathcal{R}$. -/
  refBuses : Finset Bus
  /-- Nodal active power demand $P_i^d$. -/
  pd : Bus → ℝ
  /-- Nodal reactive power demand $Q_i^d$. -/
  qd : Bus → ℝ
  /-- Bus shunt conductance $g_{\mathrm{sh},i}$. -/
  gSh : Bus → ℝ
  /-- Bus shunt susceptance $b_{\mathrm{sh},i}$. -/
  bSh : Bus → ℝ
  /-- Lower voltage magnitude bound $\underline{V}_i$. -/
  vmin : Bus → ℝ
  /-- Upper voltage magnitude bound $\overline{V}_i$. -/
  vmax : Bus → ℝ
  /-- Bus at which each generator $k \in \mathcal{G}$ is connected. -/
  genBus : Gen → Bus
  /-- Quadratic generation cost coefficient $c_{2,k}$. -/
  c2 : Gen → ℝ
  /-- Linear generation cost coefficient $c_{1,k}$. -/
  c1 : Gen → ℝ
  /-- Constant generation cost coefficient $c_{0,k}$. -/
  c0 : Gen → ℝ
  /-- Lower active power generation limit $\underline{P}_k^g$. -/
  pgMin : Gen → ℝ
  /-- Upper active power generation limit $\overline{P}_k^g$. -/
  pgMax : Gen → ℝ
  /-- Lower reactive power generation limit $\underline{Q}_k^g$. -/
  qgMin : Gen → ℝ
  /-- Upper reactive power generation limit $\overline{Q}_k^g$. -/
  qgMax : Gen → ℝ
  /-- Sending terminal bus $l$ of branch $(l, m) \in \mathcal{L}$. -/
  fromBus : Line → Bus
  /-- Receiving terminal bus $m$ of branch $(l, m) \in \mathcal{L}$. -/
  toBus : Line → Bus
  /-- Series conductance $g_{lm}$. -/
  gLine : Line → ℝ
  /-- Series susceptance $b_{lm}$. -/
  bLine : Line → ℝ
  /-- Total line charging susceptance $b_{c,lm}$. -/
  bcLine : Line → ℝ
  /-- Polar series admittance magnitude $Y_{lm}$. -/
  yMag : Line → ℝ
  /-- Polar series admittance angle $\delta_{lm}$. -/
  delta : Line → ℝ
  /-- Apparent power flow thermal limit $\overline{S}_{lm}$. -/
  sMax : Line → ℝ
  /-- Lower voltage angle difference limit $\underline{\theta}_{lm}$. -/
  thetaMin : Line → ℝ
  /-- Upper voltage angle difference limit $\overline{\theta}_{lm}$. -/
  thetaMax : Line → ℝ

/-- Operating point in the polar AC Optimal Power Flow problem, storing generator dispatches,
bus voltage magnitudes and phase angles, and sending/receiving branch active/reactive flows. -/
@[ext]
structure ACOperatingPoint (Bus Gen Line : Type*) where
  /-- Active power generation $P_k^g$. -/
  pg : Gen → ℝ
  /-- Reactive power generation $Q_k^g$. -/
  qg : Gen → ℝ
  /-- Bus voltage magnitude $V_i$. -/
  v : Bus → ℝ
  /-- Bus voltage phase angle $\theta_i$. -/
  θ : Bus → ℝ
  /-- Active power flow $P_{lm}$ entering branch $(l,m)$ at the sending bus. -/
  pSend : Line → ℝ
  /-- Reactive power flow $Q_{lm}$ entering branch $(l,m)$ at the sending bus. -/
  qSend : Line → ℝ
  /-- Active power flow $P_{ml}$ entering branch $(l,m)$ at the receiving bus. -/
  pRecv : Line → ℝ
  /-- Reactive power flow $Q_{ml}$ entering branch $(l,m)$ at the receiving bus. -/
  qRecv : Line → ℝ

end Carriers

/-! ### Standing well-formedness and AC OPF feasibility predicates -/

section ACOPF

variable {Bus Gen Line : Type*}

/-- Standing physical and bound consistency assumptions for a `PowerNetwork`:
nonnegative consistent voltage bounds, consistent generation bounds, nonnegative convex
quadratic cost coefficients ($c_{2,k} \ge 0$), nonnegative apparent power limits, consistent angle
difference bounds, and polar-rectangular admittance consistency
$g_{lm} = Y_{lm}\cos\delta_{lm}$, $b_{lm} = Y_{lm}\sin\delta_{lm}$ with $Y_{lm} \ge 0$. -/
def PowerNetwork.IsWellFormed (net : PowerNetwork Bus Gen Line) : Prop :=
  (∀ i, 0 ≤ net.vmin i ∧ net.vmin i ≤ net.vmax i) ∧
  (∀ k, 0 ≤ net.c2 k ∧ net.pgMin k ≤ net.pgMax k ∧ net.qgMin k ≤ net.qgMax k) ∧
  (∀ e, 0 ≤ net.yMag e ∧
    net.gLine e = net.yMag e * Real.cos (net.delta e) ∧
    net.bLine e = net.yMag e * Real.sin (net.delta e) ∧
    0 ≤ net.sMax e ∧
    net.thetaMin e ≤ net.thetaMax e)

/-- Definitional equality for `PowerNetwork.IsWellFormed`. -/
lemma PowerNetwork.isWellFormed_def (net : PowerNetwork Bus Gen Line) :
    net.IsWellFormed =
      ((∀ i, 0 ≤ net.vmin i ∧ net.vmin i ≤ net.vmax i) ∧
      (∀ k, 0 ≤ net.c2 k ∧ net.pgMin k ≤ net.pgMax k ∧ net.qgMin k ≤ net.qgMax k) ∧
      (∀ e, 0 ≤ net.yMag e ∧
        net.gLine e = net.yMag e * Real.cos (net.delta e) ∧
        net.bLine e = net.yMag e * Real.sin (net.delta e) ∧
        0 ≤ net.sMax e ∧
        net.thetaMin e ≤ net.thetaMax e)) := rfl

/-- Voltage phase angle difference $\theta_{lm} = \theta_l - \theta_m$ across branch `e`. -/
def acThetaDiff (net : PowerNetwork Bus Gen Line) (pt : ACOperatingPoint Bus Gen Line)
    (e : Line) : ℝ :=
  pt.θ (net.fromBus e) - pt.θ (net.toBus e)

/-- Definitional equality for `acThetaDiff`. -/
lemma acThetaDiff_def (net : PowerNetwork Bus Gen Line) (pt : ACOperatingPoint Bus Gen Line)
    (e : Line) :
    acThetaDiff net pt e = pt.θ (net.fromBus e) - pt.θ (net.toBus e) := rfl

/-- Evaluation formula for `acThetaDiff`. -/
@[simp, grind =] lemma acThetaDiff_apply (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    acThetaDiff net pt e = pt.θ (net.fromBus e) - pt.θ (net.toBus e) := rfl

/-- Exact AC $\Pi$-model branch power flow equations (`(1h)`–`(1k)`) relating terminal flows to
polar voltage phasors across every branch $e = (l, m) \in \mathcal{L}$. -/
def IsACLineFlowEquations (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) : Prop :=
  ∀ e : Line,
    let l := net.fromBus e
    let m := net.toBus e
    let δθ := acThetaDiff net pt e
    pt.pSend e = net.gLine e * (pt.v l) ^ 2 -
      net.gLine e * pt.v l * pt.v m * Real.cos δθ -
      net.bLine e * pt.v l * pt.v m * Real.sin δθ ∧
    pt.qSend e = -(net.bLine e + net.bcLine e / 2) * (pt.v l) ^ 2 +
      net.bLine e * pt.v l * pt.v m * Real.cos δθ -
      net.gLine e * pt.v l * pt.v m * Real.sin δθ ∧
    pt.pRecv e = net.gLine e * (pt.v m) ^ 2 -
      net.gLine e * pt.v l * pt.v m * Real.cos δθ +
      net.bLine e * pt.v l * pt.v m * Real.sin δθ ∧
    pt.qRecv e = -(net.bLine e + net.bcLine e / 2) * (pt.v m) ^ 2 +
      net.bLine e * pt.v l * pt.v m * Real.cos δθ +
      net.gLine e * pt.v l * pt.v m * Real.sin δθ

/-- Definitional equality for `IsACLineFlowEquations`. -/
lemma isACLineFlowEquations_def (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsACLineFlowEquations net pt =
      (∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let δθ := acThetaDiff net pt e
        pt.pSend e = net.gLine e * (pt.v l) ^ 2 -
          net.gLine e * pt.v l * pt.v m * Real.cos δθ -
          net.bLine e * pt.v l * pt.v m * Real.sin δθ ∧
        pt.qSend e = -(net.bLine e + net.bcLine e / 2) * (pt.v l) ^ 2 +
          net.bLine e * pt.v l * pt.v m * Real.cos δθ -
          net.gLine e * pt.v l * pt.v m * Real.sin δθ ∧
        pt.pRecv e = net.gLine e * (pt.v m) ^ 2 -
          net.gLine e * pt.v l * pt.v m * Real.cos δθ +
          net.bLine e * pt.v l * pt.v m * Real.sin δθ ∧
        pt.qRecv e = -(net.bLine e + net.bcLine e / 2) * (pt.v m) ^ 2 +
          net.bLine e * pt.v l * pt.v m * Real.cos δθ +
          net.gLine e * pt.v l * pt.v m * Real.sin δθ) := rfl

/-- Logical equivalence unfolding `IsACLineFlowEquations`. -/
@[simp, grind =] lemma isACLineFlowEquations_iff (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsACLineFlowEquations net pt ↔
      ∀ e : Line,
        let l := net.fromBus e
        let m := net.toBus e
        let δθ := acThetaDiff net pt e
        pt.pSend e = net.gLine e * (pt.v l) ^ 2 -
          net.gLine e * pt.v l * pt.v m * Real.cos δθ -
          net.bLine e * pt.v l * pt.v m * Real.sin δθ ∧
        pt.qSend e = -(net.bLine e + net.bcLine e / 2) * (pt.v l) ^ 2 +
          net.bLine e * pt.v l * pt.v m * Real.cos δθ -
          net.gLine e * pt.v l * pt.v m * Real.sin δθ ∧
        pt.pRecv e = net.gLine e * (pt.v m) ^ 2 -
          net.gLine e * pt.v l * pt.v m * Real.cos δθ +
          net.bLine e * pt.v l * pt.v m * Real.sin δθ ∧
        pt.qRecv e = -(net.bLine e + net.bcLine e / 2) * (pt.v m) ^ 2 +
          net.bLine e * pt.v l * pt.v m * Real.cos δθ +
          net.gLine e * pt.v l * pt.v m * Real.sin δθ :=
  Iff.rfl

section GenSumOps

variable [Fintype Gen]

/-- Quadratic active-power generation cost objective $\sum_{k \in \mathcal{G}}
(c_{2,k} (P_k^g)^2 + c_{1,k} P_k^g + c_{0,k})$. -/
def acObjective (net : PowerNetwork Bus Gen Line) (pt : ACOperatingPoint Bus Gen Line) : ℝ :=
  ∑ k : Gen, (net.c2 k * (pt.pg k) ^ 2 + net.c1 k * pt.pg k + net.c0 k)

/-- Definitional equality for `acObjective`. -/
lemma acObjective_def (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) :
    acObjective net pt =
      ∑ k : Gen, (net.c2 k * (pt.pg k) ^ 2 + net.c1 k * pt.pg k + net.c0 k) := rfl

/-- Total generated active (or reactive) power injected at bus `i`. -/
def busGenSum [DecidableEq Bus] (net : PowerNetwork Bus Gen Line) (val : Gen → ℝ)
    (i : Bus) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ net.genBus k = i), val k

/-- Definitional equality for `busGenSum`. -/
lemma busGenSum_def [DecidableEq Bus] (net : PowerNetwork Bus Gen Line) (val : Gen → ℝ)
    (i : Bus) :
    busGenSum net val i =
      ∑ k ∈ Finset.univ.filter (fun k ↦ net.genBus k = i), val k := rfl

end GenSumOps

section LineSumOps

variable [DecidableEq Bus] [Fintype Line]

/-- Total sending-terminal flow on all branches originating at bus `i`. -/
def busSendSum (net : PowerNetwork Bus Gen Line) (flow : Line → ℝ) (i : Bus) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ net.fromBus e = i), flow e

/-- Definitional equality for `busSendSum`. -/
lemma busSendSum_def (net : PowerNetwork Bus Gen Line) (flow : Line → ℝ) (i : Bus) :
    busSendSum net flow i =
      ∑ e ∈ Finset.univ.filter (fun e ↦ net.fromBus e = i), flow e := rfl

/-- Total receiving-terminal flow on all branches terminating at bus `i`. -/
def busRecvSum (net : PowerNetwork Bus Gen Line) (flow : Line → ℝ) (i : Bus) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ net.toBus e = i), flow e

/-- Definitional equality for `busRecvSum`. -/
lemma busRecvSum_def (net : PowerNetwork Bus Gen Line) (flow : Line → ℝ) (i : Bus) :
    busRecvSum net flow i =
      ∑ e ∈ Finset.univ.filter (fun e ↦ net.toBus e = i), flow e := rfl

end LineSumOps

section FiniteOps

variable [DecidableEq Bus] [Fintype Gen] [Fintype Line]

/-- Nodal active and reactive power balance equations (`(1b)`–`(1c)`) at every bus
$i \in \mathcal{N}$. -/
def IsACPowerFlowBalance (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) : Prop :=
  ∀ i : Bus,
    busGenSum net pt.pg i - net.pd i =
      net.gSh i * (pt.v i) ^ 2 + busSendSum net pt.pSend i + busRecvSum net pt.pRecv i ∧
    busGenSum net pt.qg i - net.qd i =
      -net.bSh i * (pt.v i) ^ 2 + busSendSum net pt.qSend i + busRecvSum net pt.qRecv i

/-- Definitional equality for `IsACPowerFlowBalance`. -/
lemma isACPowerFlowBalance_def (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsACPowerFlowBalance net pt =
      (∀ i : Bus,
        busGenSum net pt.pg i - net.pd i =
          net.gSh i * (pt.v i) ^ 2 + busSendSum net pt.pSend i +
            busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - net.qd i =
          -net.bSh i * (pt.v i) ^ 2 + busSendSum net pt.qSend i +
            busRecvSum net pt.qRecv i) := rfl

/-- Logical equivalence unfolding `IsACPowerFlowBalance`. -/
@[simp, grind =] lemma isACPowerFlowBalance_iff (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsACPowerFlowBalance net pt ↔
      ∀ i : Bus,
        busGenSum net pt.pg i - net.pd i =
          net.gSh i * (pt.v i) ^ 2 + busSendSum net pt.pSend i +
            busRecvSum net pt.pRecv i ∧
        busGenSum net pt.qg i - net.qd i =
          -net.bSh i * (pt.v i) ^ 2 + busSendSum net pt.qSend i +
            busRecvSum net pt.qRecv i :=
  Iff.rfl

/-- Full polar AC OPF feasibility predicate (`(1b)`–`(1l)`): nodal power balance, angle reference,
generator capability bounds, bus voltage magnitude bounds, branch angle difference bounds,
AC branch flow equations, and both sending/receiving thermal apparent power limits. -/
def IsACOPFFeasible (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) : Prop :=
  IsACPowerFlowBalance net pt ∧
  (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
  (∀ k : Gen, net.pgMin k ≤ pt.pg k ∧ pt.pg k ≤ net.pgMax k ∧
    net.qgMin k ≤ pt.qg k ∧ pt.qg k ≤ net.qgMax k) ∧
  (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
  (∀ e : Line, net.thetaMin e ≤ acThetaDiff net pt e ∧ acThetaDiff net pt e ≤ net.thetaMax e) ∧
  IsACLineFlowEquations net pt ∧
  (∀ e : Line, (pt.pSend e) ^ 2 + (pt.qSend e) ^ 2 ≤ (net.sMax e) ^ 2 ∧
    (pt.pRecv e) ^ 2 + (pt.qRecv e) ^ 2 ≤ (net.sMax e) ^ 2)

/-- Definitional equality for `IsACOPFFeasible`. -/
lemma isACOPFFeasible_def (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsACOPFFeasible net pt =
      (IsACPowerFlowBalance net pt ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen, net.pgMin k ≤ pt.pg k ∧ pt.pg k ≤ net.pgMax k ∧
        net.qgMin k ≤ pt.qg k ∧ pt.qg k ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ acThetaDiff net pt e ∧
        acThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsACLineFlowEquations net pt ∧
      (∀ e : Line, (pt.pSend e) ^ 2 + (pt.qSend e) ^ 2 ≤ (net.sMax e) ^ 2 ∧
        (pt.pRecv e) ^ 2 + (pt.qRecv e) ^ 2 ≤ (net.sMax e) ^ 2)) := rfl

/-- Logical equivalence unfolding `IsACOPFFeasible`. -/
@[simp, grind =] lemma isACOPFFeasible_iff (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) :
    IsACOPFFeasible net pt ↔
      IsACPowerFlowBalance net pt ∧
      (∀ r ∈ net.refBuses, pt.θ r = 0) ∧
      (∀ k : Gen, net.pgMin k ≤ pt.pg k ∧ pt.pg k ≤ net.pgMax k ∧
        net.qgMin k ≤ pt.qg k ∧ pt.qg k ≤ net.qgMax k) ∧
      (∀ i : Bus, net.vmin i ≤ pt.v i ∧ pt.v i ≤ net.vmax i) ∧
      (∀ e : Line, net.thetaMin e ≤ acThetaDiff net pt e ∧
        acThetaDiff net pt e ≤ net.thetaMax e) ∧
      IsACLineFlowEquations net pt ∧
      (∀ e : Line, (pt.pSend e) ^ 2 + (pt.qSend e) ^ 2 ≤ (net.sMax e) ^ 2 ∧
        (pt.pRecv e) ^ 2 + (pt.qRecv e) ^ 2 ≤ (net.sMax e) ^ 2) :=
  Iff.rfl

end FiniteOps

end ACOPF

/-! ### Polar admittance bridge, complex power flow, and exact current-squared identity -/

section PolarAndCurrentBridge

variable {Bus Gen Line : Type*}

/-- Polar admittance magnitude squared equals the sum of squares of rectangular series conductance
and susceptance: $Y_{lm}^2 = g_{lm}^2 + b_{lm}^2$. -/
theorem PowerNetwork.yMag_sq_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    (e : Line) :
    net.yMag e ^ 2 = net.gLine e ^ 2 + net.bLine e ^ 2 := by
  obtain ⟨-, -, hline⟩ := hwf
  obtain ⟨_, hg, hb, -, -⟩ := hline e
  rw [hg, hb]
  have hcs := Real.cos_sq_add_sin_sq (net.delta e)
  calc
    net.yMag e ^ 2 =
        net.yMag e ^ 2 * (Real.cos (net.delta e) ^ 2 + Real.sin (net.delta e) ^ 2) := by
      rw [hcs, mul_one]
    _ = (net.yMag e * Real.cos (net.delta e)) ^ 2 +
        (net.yMag e * Real.sin (net.delta e)) ^ 2 := by
      ring

/-- Unrotated polar admittance formula for sending-end active power $P_{lm}$. -/
theorem polar_pSend_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    (vL vM θL θM : ℝ) (e : Line) :
    net.gLine e * vL ^ 2 - net.gLine e * vL * vM * Real.cos (θL - θM) -
        net.bLine e * vL * vM * Real.sin (θL - θM) =
      net.yMag e * Real.cos (net.delta e) * vL ^ 2 -
        net.yMag e * vL * vM * Real.cos (θL - θM - net.delta e) := by
  obtain ⟨-, -, hline⟩ := hwf
  obtain ⟨_, hg, hb, -, -⟩ := hline e
  rw [hg, hb, Real.cos_sub (θL - θM) (net.delta e)]
  ring

/-- Unrotated polar admittance formula for sending-end reactive power $Q_{lm}$. -/
theorem polar_qSend_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    (vL vM θL θM : ℝ) (e : Line) :
    -(net.bLine e + net.bcLine e / 2) * vL ^ 2 +
        net.bLine e * vL * vM * Real.cos (θL - θM) -
        net.gLine e * vL * vM * Real.sin (θL - θM) =
      -(net.yMag e * Real.sin (net.delta e) + net.bcLine e / 2) * vL ^ 2 -
        net.yMag e * vL * vM * Real.sin (θL - θM - net.delta e) := by
  obtain ⟨-, -, hline⟩ := hwf
  obtain ⟨_, hg, hb, -, -⟩ := hline e
  rw [hg, hb, Real.sin_sub (θL - θM) (net.delta e)]
  ring

/-- Unrotated polar admittance formula for receiving-end active power $P_{ml}$. -/
theorem polar_pRecv_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    (vL vM θL θM : ℝ) (e : Line) :
    net.gLine e * vM ^ 2 - net.gLine e * vL * vM * Real.cos (θL - θM) +
        net.bLine e * vL * vM * Real.sin (θL - θM) =
      net.yMag e * Real.cos (net.delta e) * vM ^ 2 -
        net.yMag e * vM * vL * Real.cos (θL - θM + net.delta e) := by
  obtain ⟨-, -, hline⟩ := hwf
  obtain ⟨_, hg, hb, -, -⟩ := hline e
  rw [hg, hb, Real.cos_add (θL - θM) (net.delta e)]
  ring

/-- Unrotated polar admittance formula for receiving-end reactive power $Q_{ml}$. -/
theorem polar_qRecv_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    (vL vM θL θM : ℝ) (e : Line) :
    -(net.bLine e + net.bcLine e / 2) * vM ^ 2 +
        net.bLine e * vL * vM * Real.cos (θL - θM) +
        net.gLine e * vL * vM * Real.sin (θL - θM) =
      -(net.yMag e * Real.sin (net.delta e) + net.bcLine e / 2) * vM ^ 2 +
        net.yMag e * vM * vL * Real.sin (θL - θM + net.delta e) := by
  obtain ⟨-, -, hline⟩ := hwf
  obtain ⟨_, hg, hb, -, -⟩ := hline e
  rw [hg, hb, Real.sin_add (θL - θM) (net.delta e)]
  ring

private lemma complex_exp_neg_ofReal_mul_I (x : ℝ) :
    Complex.exp (-(↑x * Complex.I)) = ↑(Real.cos x) - ↑(Real.sin x) * Complex.I := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [sub_eq_add_neg]

private lemma complex_exp_ofReal_mul_I (x : ℝ) :
    Complex.exp (↑x * Complex.I) = ↑(Real.cos x) + ↑(Real.sin x) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Complex phasor expression for the sending-end apparent power $P_{lm} + j Q_{lm}$ matching
`(6a)` at zero rotation angle $\psi = 0$. -/
theorem polar_send_complex_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    {pt : ACOperatingPoint Bus Gen Line} (hflow : IsACLineFlowEquations net pt) (e : Line) :
    let vL := pt.v (net.fromBus e)
    let vM := pt.v (net.toBus e)
    let θ := acThetaDiff net pt e
    (⟨pt.pSend e, pt.qSend e⟩ : ℂ) =
      (↑(net.yMag e) * Complex.exp (-(↑(net.delta e) * Complex.I)) +
          ↑(net.bcLine e / 2) * Complex.exp (-(↑(Real.pi / 2) * Complex.I))) * ↑(vL ^ 2) -
        ↑(net.yMag e * vL * vM) * Complex.exp (↑(θ - net.delta e) * Complex.I) := by
  dsimp only
  obtain ⟨hpS, hqS, -, -⟩ := hflow e
  have hp := polar_pSend_eq hwf (pt.v (net.fromBus e)) (pt.v (net.toBus e))
    (pt.θ (net.fromBus e)) (pt.θ (net.toBus e)) e
  have hq := polar_qSend_eq hwf (pt.v (net.fromBus e)) (pt.v (net.toBus e))
    (pt.θ (net.fromBus e)) (pt.θ (net.toBus e)) e
  rw [complex_exp_neg_ofReal_mul_I (net.delta e),
    complex_exp_neg_ofReal_mul_I (Real.pi / 2),
    complex_exp_ofReal_mul_I (acThetaDiff net pt e - net.delta e),
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  apply Complex.ext
  · simp only [hpS, acThetaDiff_apply, hp, Complex.sub_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [hqS, acThetaDiff_apply, hq, Complex.sub_im, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- Complex phasor expression for the receiving-end apparent power $P_{ml} + j Q_{ml}$ matching
`(6b)` at zero rotation angle $\psi = 0$. -/
theorem polar_recv_complex_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    {pt : ACOperatingPoint Bus Gen Line} (hflow : IsACLineFlowEquations net pt) (e : Line) :
    let vL := pt.v (net.fromBus e)
    let vM := pt.v (net.toBus e)
    let θ := acThetaDiff net pt e
    (⟨pt.pRecv e, pt.qRecv e⟩ : ℂ) =
      (↑(net.yMag e) * Complex.exp (-(↑(net.delta e) * Complex.I)) +
          ↑(net.bcLine e / 2) * Complex.exp (-(↑(Real.pi / 2) * Complex.I))) * ↑(vM ^ 2) -
        ↑(net.yMag e * vM * vL) * Complex.exp (-(↑(net.delta e + θ) * Complex.I)) := by
  dsimp only
  obtain ⟨-, -, hpR, hqR⟩ := hflow e
  have hp := polar_pRecv_eq hwf (pt.v (net.fromBus e)) (pt.v (net.toBus e))
    (pt.θ (net.fromBus e)) (pt.θ (net.toBus e)) e
  have hq := polar_qRecv_eq hwf (pt.v (net.fromBus e)) (pt.v (net.toBus e))
    (pt.θ (net.fromBus e)) (pt.θ (net.toBus e)) e
  have hcomm : net.delta e + acThetaDiff net pt e = acThetaDiff net pt e + net.delta e :=
    add_comm _ _
  rw [complex_exp_neg_ofReal_mul_I (net.delta e),
    complex_exp_neg_ofReal_mul_I (Real.pi / 2),
    complex_exp_neg_ofReal_mul_I (net.delta e + acThetaDiff net pt e),
    hcomm, Real.cos_pi_div_two, Real.sin_pi_div_two]
  apply Complex.ext
  · simp only [hpR, acThetaDiff_apply, hp, Complex.sub_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [hqR, acThetaDiff_apply, hq, Complex.sub_im, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- **Exact sending-end current-magnitude identity (`(5l)`–`(5m)` exactness at an unrelaxed AC
operating point)**: at every AC line flow solution, $P_{lm}^2 + Q_{lm}^2$ equals $V_l^2 \ell_{lm}$
identically. -/
theorem ac_current_sq_eq {net : PowerNetwork Bus Gen Line} (hwf : net.IsWellFormed)
    {pt : ACOperatingPoint Bus Gen Line} (hflow : IsACLineFlowEquations net pt) (e : Line) :
    let vL := pt.v (net.fromBus e)
    let vM := pt.v (net.toBus e)
    let c := vL * vM * Real.cos (acThetaDiff net pt e)
    let ell := (net.yMag e ^ 2 - net.bcLine e ^ 2 / 4) * vL ^ 2 + net.yMag e ^ 2 * vM ^ 2 -
      2 * net.yMag e ^ 2 * c - net.bcLine e * pt.qSend e
    pt.pSend e ^ 2 + pt.qSend e ^ 2 = vL ^ 2 * ell := by
  obtain ⟨hpS, hqS, -, -⟩ := hflow e
  have hy := net.yMag_sq_eq hwf e
  have hcs := Real.cos_sq_add_sin_sq (acThetaDiff net pt e)
  have hid :
      pt.pSend e ^ 2 + (pt.qSend e + net.bcLine e / 2 * pt.v (net.fromBus e) ^ 2) ^ 2 =
        (net.gLine e ^ 2 + net.bLine e ^ 2) * pt.v (net.fromBus e) ^ 2 *
          (pt.v (net.fromBus e) ^ 2 + pt.v (net.toBus e) ^ 2 -
            2 * (pt.v (net.fromBus e) * pt.v (net.toBus e) * Real.cos (acThetaDiff net pt e))) := by
    rw [hpS, hqS]
    calc
      (net.gLine e * pt.v (net.fromBus e) ^ 2 -
          net.gLine e * pt.v (net.fromBus e) * pt.v (net.toBus e) *
            Real.cos (acThetaDiff net pt e) -
          net.bLine e * pt.v (net.fromBus e) * pt.v (net.toBus e) *
            Real.sin (acThetaDiff net pt e)) ^ 2 +
        (-(net.bLine e + net.bcLine e / 2) * pt.v (net.fromBus e) ^ 2 +
          net.bLine e * pt.v (net.fromBus e) * pt.v (net.toBus e) *
            Real.cos (acThetaDiff net pt e) -
          net.gLine e * pt.v (net.fromBus e) * pt.v (net.toBus e) *
            Real.sin (acThetaDiff net pt e) +
          net.bcLine e / 2 * pt.v (net.fromBus e) ^ 2) ^ 2
        = (net.gLine e ^ 2 + net.bLine e ^ 2) * pt.v (net.fromBus e) ^ 2 *
            (pt.v (net.fromBus e) ^ 2 +
              pt.v (net.toBus e) ^ 2 *
                (Real.cos (acThetaDiff net pt e) ^ 2 + Real.sin (acThetaDiff net pt e) ^ 2) -
              2 * (pt.v (net.fromBus e) * pt.v (net.toBus e) *
                Real.cos (acThetaDiff net pt e))) := by ring
      _ = (net.gLine e ^ 2 + net.bLine e ^ 2) * pt.v (net.fromBus e) ^ 2 *
            (pt.v (net.fromBus e) ^ 2 + pt.v (net.toBus e) ^ 2 -
              2 * (pt.v (net.fromBus e) * pt.v (net.toBus e) *
                Real.cos (acThetaDiff net pt e))) := by rw [hcs, mul_one]
  rw [← hy] at hid
  linarith

/-- Polar-lifted branch tuple from `ACOperatingPoint` belongs to
`ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`, connecting AC OPF to
`PaperLib.Optimization.Conic.PolarLift` (accounting for Jabr's sign convention
`polarLiftSin vL vM θL θM = -(vL * vM * Real.sin (θL - θM))`). -/
theorem ac_polarLift_mem_rotatedSecondOrderCone (net : PowerNetwork Bus Gen Line)
    (pt : ACOperatingPoint Bus Gen Line) (e : Line) :
    ProperCone.polarLiftVec
        (ProperCone.polarLiftCos (pt.v (net.fromBus e)) (pt.v (net.toBus e))
          (pt.θ (net.fromBus e)) (pt.θ (net.toBus e)))
        (-ProperCone.polarLiftSin (pt.v (net.fromBus e)) (pt.v (net.toBus e))
          (pt.θ (net.fromBus e)) (pt.θ (net.toBus e)))
        (ProperCone.polarLiftDiag (pt.v (net.fromBus e)))
        (ProperCone.polarLiftDiag (pt.v (net.toBus e))) ∈
      ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff, neg_sq]
  exact ⟨ProperCone.polarLiftDiag_nonneg _, ProperCone.polarLiftDiag_nonneg _,
    (ProperCone.polarLiftCos_sq_add_polarLiftSin_sq _ _ _ _).le⟩

end PolarAndCurrentBridge

/-! ### Non-vacuity and infeasibility witnesses on genuine 2-bus and 3-bus AC grids -/

section Witnesses

/-- Two-bus network with lossy inductive admittance ($Y = 2$, $\delta = -\pi/3$, hence $g = 1$,
$b = -\sqrt{3}$) and non-zero charging susceptance $b_c = 1/5$, demonstrating non-vacuity of
`IsWellFormed` and `IsACOPFFeasible` with distinct bus voltages ($V_0 = 1, V_1 = 9/10$) and
non-zero phase difference ($\theta_0 = 0, \theta_1 = -\pi/6$). -/
noncomputable def exampleTwoBusInductiveNetwork : PowerNetwork (Fin 2) (Fin 1) (Fin 1) where
  refBuses := {0}
  pd := fun i ↦ if i = 0 then 0 else -(81 / 100 - 9 / 10 * Real.cos (Real.pi / 6) -
    Real.sqrt 3 * (9 / 10) * Real.sin (Real.pi / 6))
  qd := fun i ↦ if i = 0 then 0 else -(-(-(Real.sqrt 3) + 1 / 10) * (81 / 100) -
    Real.sqrt 3 * (9 / 10) * Real.cos (Real.pi / 6) + 9 / 10 * Real.sin (Real.pi / 6))
  gSh := fun _ ↦ 0
  bSh := fun _ ↦ 0
  vmin := fun _ ↦ 4 / 5
  vmax := fun _ ↦ 6 / 5
  genBus := fun _ ↦ 0
  c2 := fun _ ↦ 1
  c1 := fun _ ↦ 10
  c0 := fun _ ↦ 0
  pgMin := fun _ ↦ 0
  pgMax := fun _ ↦ 2
  qgMin := fun _ ↦ -2
  qgMax := fun _ ↦ 2
  fromBus := fun _ ↦ 0
  toBus := fun _ ↦ 1
  gLine := fun _ ↦ 2 * Real.cos (-(Real.pi / 3))
  bLine := fun _ ↦ 2 * Real.sin (-(Real.pi / 3))
  bcLine := fun _ ↦ 1 / 5
  yMag := fun _ ↦ 2
  delta := fun _ ↦ -(Real.pi / 3)
  sMax := fun _ ↦ 5
  thetaMin := fun _ ↦ -(Real.pi / 4)
  thetaMax := fun _ ↦ Real.pi / 4

/-- Exact feasible AC operating point for `exampleTwoBusInductiveNetwork` with `V₀ = 1`,
`V₁ = 9/10`, and `θ₁ = -π/6` (so `θ₀₁ = π/6 ≠ 0`). -/
noncomputable def exampleTwoBusACPoint : ACOperatingPoint (Fin 2) (Fin 1) (Fin 1) where
  pg := fun _ ↦ 1 - 9 / 10 * Real.cos (Real.pi / 6) +
    Real.sqrt 3 * (9 / 10) * Real.sin (Real.pi / 6)
  qg := fun _ ↦ -(-(Real.sqrt 3) + 1 / 10) * 1 -
    Real.sqrt 3 * (9 / 10) * Real.cos (Real.pi / 6) - 9 / 10 * Real.sin (Real.pi / 6)
  v := fun i ↦ if i = 0 then 1 else 9 / 10
  θ := fun i ↦ if i = 0 then 0 else -(Real.pi / 6)
  pSend := fun _ ↦ 1 - 9 / 10 * Real.cos (Real.pi / 6) +
    Real.sqrt 3 * (9 / 10) * Real.sin (Real.pi / 6)
  qSend := fun _ ↦ -(-(Real.sqrt 3) + 1 / 10) * 1 -
    Real.sqrt 3 * (9 / 10) * Real.cos (Real.pi / 6) - 9 / 10 * Real.sin (Real.pi / 6)
  pRecv := fun _ ↦ 81 / 100 - 9 / 10 * Real.cos (Real.pi / 6) -
    Real.sqrt 3 * (9 / 10) * Real.sin (Real.pi / 6)
  qRecv := fun _ ↦ -(-(Real.sqrt 3) + 1 / 10) * (81 / 100) -
    Real.sqrt 3 * (9 / 10) * Real.cos (Real.pi / 6) + 9 / 10 * Real.sin (Real.pi / 6)

/-- `exampleTwoBusInductiveNetwork` satisfies every standing well-formedness condition. -/
theorem exampleTwoBusInductiveNetwork_isWellFormed :
    exampleTwoBusInductiveNetwork.IsWellFormed := by
  refine ⟨fun _ ↦ by norm_num [exampleTwoBusInductiveNetwork],
    fun _ ↦ by norm_num [exampleTwoBusInductiveNetwork], fun _ ↦ ?_⟩
  refine ⟨by norm_num [exampleTwoBusInductiveNetwork], rfl, rfl,
    by norm_num [exampleTwoBusInductiveNetwork], ?_⟩
  dsimp [exampleTwoBusInductiveNetwork]
  linarith [Real.pi_pos]

/-- `exampleTwoBusACPoint` is a genuine non-degenerate AC OPF feasible solution of
`exampleTwoBusInductiveNetwork` (witnessing joint satisfiability of `IsWellFormed` and
`IsACOPFFeasible` with `V₀ ≠ V₁`, `θ₀₁ ≠ 0`, `g ≠ 0`, `b ≠ 0`, `bc ≠ 0`). -/
theorem exampleTwoBusACPoint_isACOPFFeasible :
    IsACOPFFeasible exampleTwoBusInductiveNetwork exampleTwoBusACPoint := by
  have hg : 2 * Real.cos (-(Real.pi / 3)) = 1 := by
    rw [Real.cos_neg, Real.cos_pi_div_three]; norm_num
  have hb : 2 * Real.sin (-(Real.pi / 3)) = -Real.sqrt 3 := by
    rw [Real.sin_neg, Real.sin_pi_div_three]; ring
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lo : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt3_hi : Real.sqrt 3 < 1.8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [busGenSum, busSendSum, busRecvSum, exampleTwoBusInductiveNetwork,
        exampleTwoBusACPoint]
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    rfl
  · intro k
    fin_cases k
    dsimp [exampleTwoBusInductiveNetwork, exampleTwoBusACPoint]
    rw [hcos, hsin]
    constructor <;> [nlinarith; constructor <;> [nlinarith; constructor <;> nlinarith]]
  · intro i
    fin_cases i <;> norm_num [exampleTwoBusInductiveNetwork, exampleTwoBusACPoint]
  · intro e
    fin_cases e
    simp only [acThetaDiff_apply, exampleTwoBusInductiveNetwork, exampleTwoBusACPoint]
    norm_num
    constructor <;> linarith [Real.pi_pos]
  · intro e
    fin_cases e
    simp only [acThetaDiff_apply]
    dsimp [exampleTwoBusInductiveNetwork, exampleTwoBusACPoint]
    rw [show (0 : ℝ) - -(Real.pi / 6) = Real.pi / 6 by ring, hg, hb, hcos, hsin]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro e
    fin_cases e
    dsimp [exampleTwoBusInductiveNetwork, exampleTwoBusACPoint]
    rw [hcos, hsin]
    constructor <;> nlinarith [hsq3]

/-- Cyclic 3-bus AC network on `Fin 3` (`0 → 1 → 2 → 0`) with identical series admittances
$Y = 1, \delta = -\pi/4$ and balanced nominal voltage $V_i = 1, \theta_i = 0$, verifying that
AC OPF feasibility covers non-radial cyclic mesh topologies. -/
noncomputable def exampleThreeBusNetwork : PowerNetwork (Fin 3) (Fin 3) (Fin 3) where
  refBuses := {0}
  pd := fun _ ↦ 0
  qd := fun _ ↦ 0
  gSh := fun _ ↦ 0
  bSh := fun _ ↦ 0
  vmin := fun _ ↦ 9 / 10
  vmax := fun _ ↦ 11 / 10
  genBus := id
  c2 := fun _ ↦ 1
  c1 := fun _ ↦ 1
  c0 := fun _ ↦ 0
  pgMin := fun _ ↦ -1
  pgMax := fun _ ↦ 1
  qgMin := fun _ ↦ -1
  qgMax := fun _ ↦ 1
  fromBus := id
  toBus := fun e ↦ e + 1
  gLine := fun _ ↦ Real.cos (-(Real.pi / 4))
  bLine := fun _ ↦ Real.sin (-(Real.pi / 4))
  bcLine := fun _ ↦ 0
  yMag := fun _ ↦ 1
  delta := fun _ ↦ -(Real.pi / 4)
  sMax := fun _ ↦ 1
  thetaMin := fun _ ↦ -(Real.pi / 4)
  thetaMax := fun _ ↦ Real.pi / 4

/-- Zero-flow flat-voltage feasible AC point for the cyclic 3-bus mesh `exampleThreeBusNetwork`.
-/
def exampleThreeBusACPoint : ACOperatingPoint (Fin 3) (Fin 3) (Fin 3) where
  pg := fun _ ↦ 0
  qg := fun _ ↦ 0
  v := fun _ ↦ 1
  θ := fun _ ↦ 0
  pSend := fun _ ↦ 0
  qSend := fun _ ↦ 0
  pRecv := fun _ ↦ 0
  qRecv := fun _ ↦ 0

/-- `exampleThreeBusNetwork` is well-formed and `exampleThreeBusACPoint` is AC OPF feasible on
this cyclic 3-bus network. -/
theorem exampleThreeBusNetwork_wellFormed_and_feasible :
    exampleThreeBusNetwork.IsWellFormed ∧
      IsACOPFFeasible exampleThreeBusNetwork exampleThreeBusACPoint := by
  refine ⟨⟨fun _ ↦ by norm_num [exampleThreeBusNetwork],
    fun _ ↦ by norm_num [exampleThreeBusNetwork],
    fun _ ↦ ⟨zero_le_one, by simp [exampleThreeBusNetwork], by simp [exampleThreeBusNetwork],
      zero_le_one, ?_⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [exampleThreeBusNetwork]; linarith [Real.pi_pos]
  · intro i
    fin_cases i <;> simp [busGenSum, busSendSum, busRecvSum, exampleThreeBusNetwork,
      exampleThreeBusACPoint]
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    rfl
  · intro _
    norm_num [exampleThreeBusNetwork, exampleThreeBusACPoint]
  · intro _
    norm_num [exampleThreeBusNetwork, exampleThreeBusACPoint]
  · intro e
    simp only [acThetaDiff_apply, exampleThreeBusNetwork, exampleThreeBusACPoint, sub_self]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · intro e
    simp [exampleThreeBusNetwork, exampleThreeBusACPoint]
  · intro _
    norm_num [exampleThreeBusNetwork, exampleThreeBusACPoint]

/-- Negative thermal-limit witness: tightening `sMax` on `exampleTwoBusInductiveNetwork` below the
sending apparent power renders `exampleTwoBusACPoint` infeasible. -/
theorem exampleTwoBusACPoint_infeasible_of_tight_sMax :
    let tightNet : PowerNetwork (Fin 2) (Fin 1) (Fin 1) :=
      { exampleTwoBusInductiveNetwork with sMax := fun _ ↦ 1 / 10 }
    ¬ IsACOPFFeasible tightNet exampleTwoBusACPoint := by
  intro tightNet hfeas
  have hlim := (hfeas.2.2.2.2.2.2 0).1
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hrt3_lo : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt3_hi : Real.sqrt 3 < 1.8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [tightNet, exampleTwoBusInductiveNetwork, exampleTwoBusACPoint] at hlim
  rw [hcos, hsin] at hlim
  nlinarith [sq_nonneg (exampleTwoBusACPoint.qSend 0)]

end Witnesses

end Papers.arxiv_2310_14463
