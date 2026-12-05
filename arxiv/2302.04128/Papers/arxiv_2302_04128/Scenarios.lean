module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant R. Hecht, Eleonora M. Botta,
   "Particle Swarm Optimization-Based Co-State Initialization for Low-Thrust Minimum-Fuel
   Trajectory Optimization", arXiv:2302.04128, https://arxiv.org/abs/2302.04128. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04128.PSO

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases

/-!
# Earth–Moon Transfer Scenarios, Multi-Extremum Co-States, and Non-Vacuity Witnesses

Formalizes the fixed-time CR3BP transfer specifications and admissibility bridges
(`TransferProblem`, `IsAdmissibleTransfer`), Earth–Moon benchmark Scenarios 1 and 2 (GTO to $L_1$
halo and $L_2$ halo to $L_1$ halo), Tables 3 and 5 co-state solutions with box and full-domain
memberships, the smooth rank-6 stalled stationary witness exhibiting Newton obstruction, the
2-particle Scenario 2 Hilbert-projected PSO descent trace, and a concrete CR3BP 14D ODE non-vacuity
witness at `sampleSwitchState` from Section 4 of Hecht and Botta (`arXiv:2302.04128`) in Lean with
standard axioms.

## Main declarations

- `TransferProblem`, `IsAdmissibleTransfer`, `IsAdmissibleTransfer.nonDimExhaustVel_pos`,
  `IsAdmissibleTransfer.nonDimThrust_pos`, `IsAdmissibleTransfer.nonDimTOF_pos`,
  `IsAdmissibleTransfer.initFullState_mem_cr3bpFullDomain`: fixed-time CR3BP low-thrust transfer
  specification, physical admissibility predicate, non-dimensionalization positivity bridges, and
  regular-domain embedding.
- `scenario1Problem`, `scenario1LamA` .. `scenario1LamF`, `scenario1Lams`, `scenario1FuelKg`,
  `scenario1Revs`, `scenario1FuelKg_B_lt`: Scenario 1 GTO-to-$L_1$ halo problem, Table 3 extremal
  co-states, box and full-domain memberships, and Trajectory B fuel minimality.
- `scenario2Problem`, `scenario2LamAlpha`, `scenario2LamBeta`, `scenario2LamGamma`,
  `scenario2Lams`, `scenario2FuelKg`, `scenario2FuelKg_alpha_lt`, `scenario2StalledPSO`,
  `scenario2StalledShot`: Scenario 2 $L_2$-to-$L_1$ halo problem, Table 5 extremal co-states,
  Trajectory $\alpha$ fuel minimality, and stalled single-shooting vectors.
- `rank6Jac`, `sampleRank6Residual`, `scenario2_stalled_residual_lt`,
  `fderiv_psoCost_sampleRank6Residual`, `isMinOn_psoCost_sampleRank6Residual`,
  `not_exists_newton_step_sampleRank6Residual`: $C^\infty$ rank-6 stationary witness exhibiting
  a nonzero global minimum of $J_{\mathrm{PSO}}$ where no Newton step exists.
- `sampleScenario2Residual`, `sampleScenario2SwarmCoeffs`, `sampleScenario2PSOTrajectory`,
  `sampleScenario2PSOBestVal_descent`: 2-particle Scenario 2 Hilbert-projected PSO trace exhibiting
  box clamping and strict objective descent.
- `sampleSwitchState_eq_initFullState`, `sampleSwitchState_ode_stm_saltation_shooting_witness`:
  concrete CR3BP 14D ODE non-vacuity witness instantiating `det_stm_eq_one_of_withThrottle`,
  `hasFDerivAt_switchedFlow_eq_saltation`, and `hasFDerivAt_psoCost_shooting` on compactly
  supported $C^\infty$ extensions of `fullODERHSWithThrottle earthMoonMu 1 30` at
  `sampleSwitchState`.

## Source correspondence

- Section 4 (`ms.tex:319-336`): `TransferProblem`, `IsAdmissibleTransfer`.
- Section 4.1 (`ms.tex:355-442`, Table 3): `scenario1Problem`, `scenario1LamA` ..
  `scenario1LamF`, `scenario1FuelKg`, `scenario1Revs`.
- Section 4.2 (`ms.tex:517-670`, Table 5): `scenario2Problem`, `scenario2LamAlpha`,
  `scenario2LamBeta`, `scenario2LamGamma`, `scenario2FuelKg`, `scenario2StalledPSO`,
  `scenario2StalledShot`, `sampleRank6Residual`, `sampleScenario2PSOTrajectory`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_04128

open PaperLib
open scoped ContDiff Interval Matrix RealInnerProductSpace Topology

noncomputable section

/-! ### Earth–Moon Transfer Scenarios 1 & 2, Tables 3 & 5 Co-States, and Rank-6 Witness -/

/-- Fixed-time CR3BP low-thrust orbital transfer specification. -/
@[ext] structure TransferProblem where
  /-- Non-dimensional CR3BP mass parameter $\mu = m_2 / (m_1 + m_2)$. -/
  mu : ℝ
  /-- Spacecraft initial mass $m_i$ in $\mathrm{kg}$. -/
  initMassKg : ℝ
  /-- Maximum available engine thrust $T_{\max}$ in $\mathrm{N}$. -/
  maxThrustN : ℝ
  /-- Propellant specific impulse $I_{sp}$ in $\mathrm{s}$. -/
  ispSec : ℝ
  /-- Fixed time of flight in days. -/
  tofDays : ℝ
  /-- Non-dimensional initial position vector $\mathbf{r}_i$. -/
  rInit : EuclideanSpace ℝ (Fin 3)
  /-- Non-dimensional initial velocity vector $\mathbf{v}_i$. -/
  vInit : EuclideanSpace ℝ (Fin 3)
  /-- Non-dimensional target final position vector $\mathbf{r}_f$. -/
  rFinal : EuclideanSpace ℝ (Fin 3)
  /-- Non-dimensional target final velocity vector $\mathbf{v}_f$. -/
  vFinal : EuclideanSpace ℝ (Fin 3)

/-- Physical and regularity admissibility predicate for a `TransferProblem`. -/
def IsAdmissibleTransfer (P : TransferProblem) : Prop :=
  P.mu ∈ Set.Ioo 0 1 ∧ 0 < P.initMassKg ∧ 0 < P.maxThrustN ∧ 0 < P.ispSec ∧
    0 < P.tofDays ∧ P.rInit ∈ cr3bpPosDomain P.mu ∧ P.rFinal ∈ cr3bpPosDomain P.mu

theorem isAdmissibleTransfer_def (P : TransferProblem) :
    IsAdmissibleTransfer P =
      (P.mu ∈ Set.Ioo 0 1 ∧ 0 < P.initMassKg ∧ 0 < P.maxThrustN ∧ 0 < P.ispSec ∧
        0 < P.tofDays ∧ P.rInit ∈ cr3bpPosDomain P.mu ∧ P.rFinal ∈ cr3bpPosDomain P.mu) := rfl

@[simp, grind =]
theorem isAdmissibleTransfer_iff {P : TransferProblem} :
    IsAdmissibleTransfer P ↔
      P.mu ∈ Set.Ioo 0 1 ∧ 0 < P.initMassKg ∧ 0 < P.maxThrustN ∧ 0 < P.ispSec ∧
        0 < P.tofDays ∧ P.rInit ∈ cr3bpPosDomain P.mu ∧ P.rFinal ∈ cr3bpPosDomain P.mu := Iff.rfl

theorem initFullState_mem_cr3bpFullDomain {μ : ℝ} {r_i v_i : EuclideanSpace ℝ (Fin 3)}
    {lam : EuclideanSpace ℝ (Fin 7)} (hr : r_i ∈ cr3bpPosDomain μ) (hlv : velPart lam ≠ 0) :
    initFullState r_i v_i lam ∈ cr3bpFullDomain μ := by
  rw [mem_cr3bpFullDomain_iff, mem_cr3bpStateDomain_iff, initFullState_def]
  simp only [statePart_packFullState, posPart_packState, massPart_packState,
    fullVelCostate_packFullState]
  exact ⟨⟨hr, zero_lt_one⟩, hlv⟩

theorem IsAdmissibleTransfer.nonDimExhaustVel_pos {P : TransferProblem}
    (hP : IsAdmissibleTransfer P) : 0 < nonDimExhaustVel P.ispSec :=
  _root_.Papers.arxiv_2302_04128.nonDimExhaustVel_pos hP.2.2.2.1

theorem IsAdmissibleTransfer.nonDimThrust_pos {P : TransferProblem}
    (hP : IsAdmissibleTransfer P) : 0 < nonDimThrust P.initMassKg P.maxThrustN :=
  _root_.Papers.arxiv_2302_04128.nonDimThrust_pos hP.2.1 hP.2.2.1

theorem IsAdmissibleTransfer.nonDimTOF_pos {P : TransferProblem}
    (hP : IsAdmissibleTransfer P) : 0 < nonDimTOF P.tofDays :=
  _root_.Papers.arxiv_2302_04128.nonDimTOF_pos hP.2.2.2.2.1

theorem IsAdmissibleTransfer.initFullState_mem_cr3bpFullDomain {P : TransferProblem}
    (hP : IsAdmissibleTransfer P) {lam : EuclideanSpace ℝ (Fin 7)} (hlv : velPart lam ≠ 0) :
    initFullState P.rInit P.vInit lam ∈ cr3bpFullDomain P.mu :=
  _root_.Papers.arxiv_2302_04128.initFullState_mem_cr3bpFullDomain hP.2.2.2.2.2.1 hlv

/-- Scenario 1: Earth–Moon GTO to $L_1$ halo orbit transfer (`mi = 1500` kg, `Tmax = 10` N,
`Isp = 3000` s, `TOF = 8.6404` days). -/
def scenario1Problem : TransferProblem where
  mu := earthMoonMu
  initMassKg := 1500
  maxThrustN := 10
  ispSec := 3000
  tofDays := 8.6404
  rInit := vec3 (-0.0194885115) (-0.0160334798) 0.0
  vInit := vec3 8.9188819237 (-4.0817936888) 0.0
  rFinal := vec3 0.8233851820 0.0 (-0.0222775563)
  vFinal := vec3 0.0 0.1341841703 0.0

theorem scenario1Problem_def :
    scenario1Problem =
      { mu := earthMoonMu, initMassKg := 1500, maxThrustN := 10, ispSec := 3000,
        tofDays := 8.6404,
        rInit := vec3 (-0.0194885115) (-0.0160334798) 0.0,
        vInit := vec3 8.9188819237 (-4.0817936888) 0.0,
        rFinal := vec3 0.8233851820 0.0 (-0.0222775563),
        vFinal := vec3 0.0 0.1341841703 0.0 } := rfl

theorem isAdmissibleTransfer_scenario1 : IsAdmissibleTransfer scenario1Problem := by
  rw [isAdmissibleTransfer_iff]
  refine ⟨earthMoonMu_mem_Ioo, by norm_num [scenario1Problem], by norm_num [scenario1Problem],
    by norm_num [scenario1Problem], by norm_num [scenario1Problem], ?_, ?_⟩
  · rw [mem_cr3bpPosDomain_ne]
    constructor <;> intro h
    · have h1 := congrArg (fun v => v 1) h
      simp [scenario1Problem] at h1
      norm_num at h1
    · have h1 := congrArg (fun v => v 1) h
      simp [scenario1Problem] at h1
      norm_num at h1
  · rw [mem_cr3bpPosDomain_ne]
    constructor <;> intro h
    · have h2 := congrArg (fun v => v 2) h
      simp [scenario1Problem] at h2
      norm_num at h2
    · have h2 := congrArg (fun v => v 2) h
      simp [scenario1Problem] at h2
      norm_num at h2

/-- Scenario 2: Earth–Moon $L_2$ halo to $L_1$ halo orbit transfer (`mi = 2000` kg,
`Tmax = 1.5` N, `Isp = 2000` s, `TOF = 12.7` days). -/
def scenario2Problem : TransferProblem where
  mu := earthMoonMu
  initMassKg := 2000
  maxThrustN := 1.5
  ispSec := 2000
  tofDays := 12.7
  rInit := vec3 1.1599795702248494 0.009720428035815552 (-0.12401864915284157)
  vInit := vec3 0.008477705130550553 (-0.20786307954141953) (-0.010841912833115475)
  rFinal := vec3 0.8484736688482315 0.00506488863463682 0.17343680487577373
  vFinal := vec3 0.005241131023638693 0.26343491250951045 (-0.008541420325316247)

theorem scenario2Problem_def :
    scenario2Problem =
      { mu := earthMoonMu, initMassKg := 2000, maxThrustN := 1.5, ispSec := 2000,
        tofDays := 12.7,
        rInit := vec3 1.1599795702248494 0.009720428035815552 (-0.12401864915284157),
        vInit := vec3 0.008477705130550553 (-0.20786307954141953) (-0.010841912833115475),
        rFinal := vec3 0.8484736688482315 0.00506488863463682 0.17343680487577373,
        vFinal := vec3 0.005241131023638693 0.26343491250951045 (-0.008541420325316247) } := rfl

theorem isAdmissibleTransfer_scenario2 : IsAdmissibleTransfer scenario2Problem := by
  rw [isAdmissibleTransfer_iff]
  refine ⟨earthMoonMu_mem_Ioo, by norm_num [scenario2Problem], by norm_num [scenario2Problem],
    by norm_num [scenario2Problem], by norm_num [scenario2Problem], ?_, ?_⟩
  · rw [mem_cr3bpPosDomain_ne]
    constructor <;> intro h
    · have h1 := congrArg (fun v => v 1) h
      simp [scenario2Problem] at h1
      norm_num at h1
    · have h1 := congrArg (fun v => v 1) h
      simp [scenario2Problem] at h1
      norm_num at h1
  · rw [mem_cr3bpPosDomain_ne]
    constructor <;> intro h
    · have h1 := congrArg (fun v => v 1) h
      simp [scenario2Problem] at h1
      norm_num at h1
    · have h1 := congrArg (fun v => v 1) h
      simp [scenario2Problem] at h1
      norm_num at h1

/-- Scenario 1 Trajectory A initial co-state vector. -/
def scenario1LamA : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 23.2524 50.6272 (-0.08489)) (vec3 (-0.1546) 0.0706 (-0.0002)) 0.1385

/-- Scenario 1 Trajectory B initial co-state vector. -/
def scenario1LamB : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 15.6850 33.0313 (-0.0938)) (vec3 (-0.1020) 0.0450 (-0.0002)) 0.1334

/-- Scenario 1 Trajectory C initial co-state vector. -/
def scenario1LamC : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 7.7397 14.5669 (-0.1239)) (vec3 (-0.0466) 0.0180 (-0.0001)) 0.1535

/-- Scenario 1 Trajectory D initial co-state vector. -/
def scenario1LamD : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 1.1404 (-0.6176) (-0.1535)) (vec3 (-0.0006) (-0.0042) (-0.0002)) 0.1935

/-- Scenario 1 Trajectory E initial co-state vector. -/
def scenario1LamE : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 (-9.4937) (-25.2095) (-0.2092)) (vec3 0.0738 (-0.0401) (-0.0002)) 0.2916

/-- Scenario 1 Trajectory F initial co-state vector. -/
def scenario1LamF : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 (-24.3124) (-60.4677) (-0.2883)) (vec3 0.1801 (-0.0928) (-0.0002)) 0.5613

theorem scenario1LamA_def : scenario1LamA =
    packState (vec3 23.2524 50.6272 (-0.08489)) (vec3 (-0.1546) 0.0706 (-0.0002)) 0.1385 := rfl
theorem scenario1LamB_def : scenario1LamB =
    packState (vec3 15.6850 33.0313 (-0.0938)) (vec3 (-0.1020) 0.0450 (-0.0002)) 0.1334 := rfl
theorem scenario1LamC_def : scenario1LamC =
    packState (vec3 7.7397 14.5669 (-0.1239)) (vec3 (-0.0466) 0.0180 (-0.0001)) 0.1535 := rfl
theorem scenario1LamD_def : scenario1LamD =
    packState (vec3 1.1404 (-0.6176) (-0.1535)) (vec3 (-0.0006) (-0.0042) (-0.0002)) 0.1935 := rfl
theorem scenario1LamE_def : scenario1LamE =
    packState (vec3 (-9.4937) (-25.2095) (-0.2092)) (vec3 0.0738 (-0.0401) (-0.0002)) 0.2916 := rfl
theorem scenario1LamF_def : scenario1LamF =
    packState (vec3 (-24.3124) (-60.4677) (-0.2883)) (vec3 0.1801 (-0.0928) (-0.0002)) 0.5613 :=
  rfl

/-- Indexed family of the six Scenario 1 extremal co-states (Trajectories A through F). -/
def scenario1Lams : Fin 6 → EuclideanSpace ℝ (Fin 7)
  | 0 => scenario1LamA
  | 1 => scenario1LamB
  | 2 => scenario1LamC
  | 3 => scenario1LamD
  | 4 => scenario1LamE
  | 5 => scenario1LamF

theorem scenario1Lams_def (k : Fin 6) :
    scenario1Lams k = match k with
      | 0 => scenario1LamA | 1 => scenario1LamB | 2 => scenario1LamC
      | 3 => scenario1LamD | 4 => scenario1LamE | 5 => scenario1LamF := by
  fin_cases k <;> rfl

/-- Propellant mass $\Delta m$ in $\mathrm{kg}$ for Scenario 1 Trajectories A through F. -/
def scenario1FuelKg : Fin 6 → ℝ
  | 0 => 140.0
  | 1 => 134.4
  | 2 => 139.1
  | 3 => 153.5
  | 4 => 178.5
  | 5 => 219.7

theorem scenario1FuelKg_def (k : Fin 6) :
    scenario1FuelKg k = match k with
      | 0 => 140.0 | 1 => 134.4 | 2 => 139.1
      | 3 => 153.5 | 4 => 178.5 | 5 => 219.7 := by
  fin_cases k <;> rfl

/-- Number of Earth revolutions for Scenario 1 Trajectories A through F. -/
def scenario1Revs : Fin 6 → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 9

theorem scenario1Revs_def (k : Fin 6) :
    scenario1Revs k = match k with
      | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 8 | 5 => 9 := by
  fin_cases k <;> rfl

theorem scenario1LamA_mem_coStateSearchBox : scenario1LamA ∈ coStateSearchBox := by
  rw [mem_coStateSearchBox_coords_iff, scenario1LamA_def]; norm_num
theorem scenario1LamB_mem_coStateSearchBox : scenario1LamB ∈ coStateSearchBox := by
  rw [mem_coStateSearchBox_coords_iff, scenario1LamB_def]; norm_num
theorem scenario1LamC_mem_coStateSearchBox : scenario1LamC ∈ coStateSearchBox := by
  rw [mem_coStateSearchBox_coords_iff, scenario1LamC_def]; norm_num
theorem scenario1LamD_mem_coStateSearchBox : scenario1LamD ∈ coStateSearchBox := by
  rw [mem_coStateSearchBox_coords_iff, scenario1LamD_def]; norm_num
theorem scenario1LamE_mem_coStateSearchBox : scenario1LamE ∈ coStateSearchBox := by
  rw [mem_coStateSearchBox_coords_iff, scenario1LamE_def]; norm_num
theorem scenario1LamF_mem_coStateSearchBox : scenario1LamF ∈ coStateSearchBox := by
  rw [mem_coStateSearchBox_coords_iff, scenario1LamF_def]; norm_num

theorem scenario1Lams_mem_coStateSearchBox (k : Fin 6) :
    scenario1Lams k ∈ coStateSearchBox := by
  fin_cases k
  · exact scenario1LamA_mem_coStateSearchBox
  · exact scenario1LamB_mem_coStateSearchBox
  · exact scenario1LamC_mem_coStateSearchBox
  · exact scenario1LamD_mem_coStateSearchBox
  · exact scenario1LamE_mem_coStateSearchBox
  · exact scenario1LamF_mem_coStateSearchBox

theorem scenario1LamA_notMem_coStateInitBox : scenario1LamA ∉ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario1LamA_def]
  intro h; norm_num at h

theorem scenario1LamF_notMem_coStateInitBox : scenario1LamF ∉ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario1LamF_def]
  intro h; norm_num at h

theorem scenario1LamB_mem_coStateInitBox : scenario1LamB ∈ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario1LamB_def]; norm_num
theorem scenario1LamC_mem_coStateInitBox : scenario1LamC ∈ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario1LamC_def]; norm_num
theorem scenario1LamD_mem_coStateInitBox : scenario1LamD ∈ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario1LamD_def]; norm_num
theorem scenario1LamE_mem_coStateInitBox : scenario1LamE ∈ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario1LamE_def]; norm_num

theorem scenario1Lams_initFullState_mem (k : Fin 6) :
    initFullState scenario1Problem.rInit scenario1Problem.vInit (scenario1Lams k) ∈
      cr3bpFullDomain earthMoonMu := by
  refine isAdmissibleTransfer_scenario1.initFullState_mem_cr3bpFullDomain fun h => ?_
  have h2 := congrArg (fun v => v 2) h
  fin_cases k <;> simp [scenario1Lams_def, scenario1LamA_def, scenario1LamB_def,
    scenario1LamC_def, scenario1LamD_def, scenario1LamE_def, scenario1LamF_def] at h2 <;>
    norm_num at h2

theorem scenario1LamA_initFullState_mem :
    initFullState scenario1Problem.rInit scenario1Problem.vInit scenario1LamA ∈
      cr3bpFullDomain earthMoonMu := scenario1Lams_initFullState_mem 0
theorem scenario1LamB_initFullState_mem :
    initFullState scenario1Problem.rInit scenario1Problem.vInit scenario1LamB ∈
      cr3bpFullDomain earthMoonMu := scenario1Lams_initFullState_mem 1
theorem scenario1LamC_initFullState_mem :
    initFullState scenario1Problem.rInit scenario1Problem.vInit scenario1LamC ∈
      cr3bpFullDomain earthMoonMu := scenario1Lams_initFullState_mem 2
theorem scenario1LamD_initFullState_mem :
    initFullState scenario1Problem.rInit scenario1Problem.vInit scenario1LamD ∈
      cr3bpFullDomain earthMoonMu := scenario1Lams_initFullState_mem 3
theorem scenario1LamE_initFullState_mem :
    initFullState scenario1Problem.rInit scenario1Problem.vInit scenario1LamE ∈
      cr3bpFullDomain earthMoonMu := scenario1Lams_initFullState_mem 4
theorem scenario1LamF_initFullState_mem :
    initFullState scenario1Problem.rInit scenario1Problem.vInit scenario1LamF ∈
      cr3bpFullDomain earthMoonMu := scenario1Lams_initFullState_mem 5

/-- Trajectory B (`134.4` kg) strictly minimizes propellant mass among Scenario 1 Trajectories
A through F. -/
theorem scenario1FuelKg_B_lt {k : Fin 6} (hk : k ≠ 1) :
    scenario1FuelKg 1 < scenario1FuelKg k := by
  fin_cases k
  · norm_num [scenario1FuelKg]
  · exact absurd rfl hk
  · norm_num [scenario1FuelKg]
  · norm_num [scenario1FuelKg]
  · norm_num [scenario1FuelKg]
  · norm_num [scenario1FuelKg]

/-- Scenario 2 Trajectory $\alpha$ initial co-state vector. -/
def scenario2LamAlpha : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 0.12603 (-0.07665) (-0.05635)) (vec3 0.03999 (-0.00518) (-0.06410)) 0.02236

/-- Scenario 2 Trajectory $\beta$ initial co-state vector. -/
def scenario2LamBeta : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 (-0.01486) 0.01215 (-0.07936)) (vec3 0.01015 0.04457 0.01256) 0.07632

/-- Scenario 2 Trajectory $\gamma$ initial co-state vector. -/
def scenario2LamGamma : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 (-0.02195) 0.00659 0.07490) (vec3 (-0.04314) 0.03615 0.03842) 0.03489

theorem scenario2LamAlpha_def : scenario2LamAlpha =
    packState (vec3 0.12603 (-0.07665) (-0.05635)) (vec3 0.03999 (-0.00518) (-0.06410)) 0.02236 :=
  rfl
theorem scenario2LamBeta_def : scenario2LamBeta =
    packState (vec3 (-0.01486) 0.01215 (-0.07936)) (vec3 0.01015 0.04457 0.01256) 0.07632 := rfl
theorem scenario2LamGamma_def : scenario2LamGamma =
    packState (vec3 (-0.02195) 0.00659 0.07490) (vec3 (-0.04314) 0.03615 0.03842) 0.03489 := rfl

/-- Indexed family of the three Scenario 2 extremal co-states ($\alpha, \beta, \gamma$). -/
def scenario2Lams : Fin 3 → EuclideanSpace ℝ (Fin 7)
  | 0 => scenario2LamAlpha
  | 1 => scenario2LamBeta
  | 2 => scenario2LamGamma

theorem scenario2Lams_def (k : Fin 3) :
    scenario2Lams k = match k with
      | 0 => scenario2LamAlpha | 1 => scenario2LamBeta | 2 => scenario2LamGamma := by
  fin_cases k <;> rfl

/-- Propellant mass $\Delta m$ in $\mathrm{kg}$ for Scenario 2 Trajectories $\alpha, \beta,
$\gamma$. -/
def scenario2FuelKg : Fin 3 → ℝ
  | 0 => 35.34
  | 1 => 81.28
  | 2 => 61.27

theorem scenario2FuelKg_def (k : Fin 3) :
    scenario2FuelKg k = match k with | 0 => 35.34 | 1 => 81.28 | 2 => 61.27 := by
  fin_cases k <;> rfl

theorem scenario2LamAlpha_mem_coStateInitBox : scenario2LamAlpha ∈ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario2LamAlpha_def]; norm_num
theorem scenario2LamBeta_mem_coStateInitBox : scenario2LamBeta ∈ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario2LamBeta_def]; norm_num
theorem scenario2LamGamma_mem_coStateInitBox : scenario2LamGamma ∈ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario2LamGamma_def]; norm_num

theorem scenario2Lams_mem_coStateInitBox (k : Fin 3) : scenario2Lams k ∈ coStateInitBox := by
  fin_cases k
  · exact scenario2LamAlpha_mem_coStateInitBox
  · exact scenario2LamBeta_mem_coStateInitBox
  · exact scenario2LamGamma_mem_coStateInitBox

theorem scenario2Lams_mem_coStateSearchBox (k : Fin 3) : scenario2Lams k ∈ coStateSearchBox :=
  coStateInitBox_subset_coStateSearchBox (scenario2Lams_mem_coStateInitBox k)

theorem scenario2Lams_initFullState_mem (k : Fin 3) :
    initFullState scenario2Problem.rInit scenario2Problem.vInit (scenario2Lams k) ∈
      cr3bpFullDomain earthMoonMu := by
  refine isAdmissibleTransfer_scenario2.initFullState_mem_cr3bpFullDomain fun h => ?_
  have h0 := congrArg (fun v => v 0) h
  fin_cases k <;> simp [scenario2Lams_def, scenario2LamAlpha_def, scenario2LamBeta_def,
    scenario2LamGamma_def] at h0 <;> norm_num at h0

theorem scenario2LamAlpha_initFullState_mem :
    initFullState scenario2Problem.rInit scenario2Problem.vInit scenario2LamAlpha ∈
      cr3bpFullDomain earthMoonMu := scenario2Lams_initFullState_mem 0
theorem scenario2LamBeta_initFullState_mem :
    initFullState scenario2Problem.rInit scenario2Problem.vInit scenario2LamBeta ∈
      cr3bpFullDomain earthMoonMu := scenario2Lams_initFullState_mem 1
theorem scenario2LamGamma_initFullState_mem :
    initFullState scenario2Problem.rInit scenario2Problem.vInit scenario2LamGamma ∈
      cr3bpFullDomain earthMoonMu := scenario2Lams_initFullState_mem 2

/-- Trajectory $\alpha$ (`35.34` kg) strictly minimizes propellant mass among Scenario 2
Trajectories $\alpha, \beta, \gamma$. -/
theorem scenario2FuelKg_alpha_lt {k : Fin 3} (hk : k ≠ 0) :
    scenario2FuelKg 0 < scenario2FuelKg k := by
  fin_cases k
  · exact absurd rfl hk
  · norm_num [scenario2FuelKg]
  · norm_num [scenario2FuelKg]

/-- Scenario 2 PSO-generated guess that stalled near a rank-6 local minimum. -/
def scenario2StalledPSO : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 (-0.75848) 0.28231 (-9.76567)) (vec3 (-1.27696) 2.08707 (-3.41462)) 4.57662

theorem scenario2StalledPSO_def : scenario2StalledPSO =
    packState (vec3 (-0.75848) 0.28231 (-9.76567))
      (vec3 (-1.27696) 2.08707 (-3.41462)) 4.57662 := rfl

/-- Scenario 2 co-state iterate at which single shooting stalled with rank-6 Jacobian. -/
def scenario2StalledShot : EuclideanSpace ℝ (Fin 7) :=
  packState (vec3 (-0.15992) (-0.23058) (-5.42275)) (vec3 (-0.57888) 0.97406 (-1.98589)) 2.11896

theorem scenario2StalledShot_def : scenario2StalledShot =
    packState (vec3 (-0.15992) (-0.23058) (-5.42275))
      (vec3 (-0.57888) 0.97406 (-1.98589)) 2.11896 := rfl

theorem scenario2StalledPSO_mem_coStateSearchBox : scenario2StalledPSO ∈ coStateSearchBox := by
  rw [mem_coStateSearchBox_coords_iff, scenario2StalledPSO_def]; norm_num

theorem scenario2StalledPSO_notMem_coStateInitBox : scenario2StalledPSO ∉ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario2StalledPSO_def]
  intro h; norm_num at h

theorem scenario2StalledShot_mem_coStateSearchBox : scenario2StalledShot ∈ coStateSearchBox := by
  rw [mem_coStateSearchBox_coords_iff, scenario2StalledShot_def]; norm_num

theorem scenario2StalledShot_notMem_coStateInitBox : scenario2StalledShot ∉ coStateInitBox := by
  rw [mem_coStateInitBox_coords_iff, scenario2StalledShot_def]
  intro h; norm_num at h

theorem scenario2StalledPSO_initFullState_mem :
    initFullState scenario2Problem.rInit scenario2Problem.vInit scenario2StalledPSO ∈
      cr3bpFullDomain earthMoonMu := by
  refine isAdmissibleTransfer_scenario2.initFullState_mem_cr3bpFullDomain fun h => ?_
  have h0 := congrArg (fun v => v 0) h
  simp [scenario2StalledPSO_def] at h0
  norm_num at h0

theorem scenario2StalledShot_initFullState_mem :
    initFullState scenario2Problem.rInit scenario2Problem.vInit scenario2StalledShot ∈
      cr3bpFullDomain earthMoonMu := by
  refine isAdmissibleTransfer_scenario2.initFullState_mem_cr3bpFullDomain fun h => ?_
  have h0 := congrArg (fun v => v 0) h
  simp [scenario2StalledShot_def] at h0
  norm_num at h0

/-- Diagonal rank-6 Jacobian $\mathrm{diag}(1, 1, 1, 1, 1, 1, 0)$ modeling the stalled
single-shooting Jacobian at `scenario2StalledShot`. -/
def rank6Jac : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.diagonal fun i : Fin 7 => if i = 6 then 0 else 1

theorem rank6Jac_def :
    rank6Jac = Matrix.diagonal fun i : Fin 7 => if i = 6 then 0 else 1 := rfl

/-- Smooth ($C^\infty$) residual map whose value at `scenario2StalledShot` has $\ell_\infty$ norm
$9.72 \times 10^{-3}$ and whose Jacobian has rank 6, creating a nonzero global minimum of
`psoCost ∘ sampleRank6Residual` where Newton's step fails to exist. -/
def sampleRank6Residual (lam : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  packState 0 0 (9.72e-3) + rank6Jac.toEuclideanLin (lam - scenario2StalledShot)

theorem sampleRank6Residual_def (lam : EuclideanSpace ℝ (Fin 7)) :
    sampleRank6Residual lam =
      packState 0 0 (9.72e-3) + rank6Jac.toEuclideanLin (lam - scenario2StalledShot) := rfl

theorem contDiff_sampleRank6Residual : ContDiff ℝ ∞ sampleRank6Residual :=
  contDiff_const.add
    (rank6Jac.toEuclideanLin.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))

theorem hasFDerivAt_sampleRank6Residual (lam : EuclideanSpace ℝ (Fin 7)) :
    HasFDerivAt sampleRank6Residual rank6Jac.toEuclideanLin.toContinuousLinearMap lam := by
  have heq : sampleRank6Residual = fun z =>
      packState 0 0 (9.72e-3) +
        rank6Jac.toEuclideanLin.toContinuousLinearMap (z - scenario2StalledShot) := by
    ext z i; rfl
  rw [heq]
  exact (rank6Jac.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp lam
    ((hasFDerivAt_id lam).sub_const scenario2StalledShot)).const_add _

theorem fderiv_sampleRank6Residual (lam : EuclideanSpace ℝ (Fin 7)) :
    fderiv ℝ sampleRank6Residual lam = rank6Jac.toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_sampleRank6Residual lam).fderiv

theorem sampleRank6Residual_at_stalled :
    sampleRank6Residual scenario2StalledShot = packState 0 0 (9.72e-3) := by
  simp [sampleRank6Residual_def]

theorem residualInfNorm_sampleRank6Residual :
    residualInfNorm (sampleRank6Residual scenario2StalledShot) = 9.72e-3 := by
  rw [sampleRank6Residual_at_stalled]
  apply le_antisymm
  · rw [residualInfNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
    fin_cases i <;> simp <;> norm_num
  · have h6 := abs_apply_le_residualInfNorm (packState 0 0 (9.72e-3)) 6
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9.72e-3)] using h6

/-- Stalled single shooting improves the $\ell_\infty$ residual norm below the initial PSO
guess residual bound $3.95 \times 10^{-2}$. -/
theorem scenario2_stalled_residual_lt :
    residualInfNorm (sampleRank6Residual scenario2StalledShot) < 3.95e-2 := by
  rw [residualInfNorm_sampleRank6Residual]
  norm_num

theorem not_isTPBVPConverged_sampleRank6Residual :
    ¬ isTPBVPConverged (sampleRank6Residual scenario2StalledShot) := by
  rw [isTPBVPConverged_iff, residualInfNorm_sampleRank6Residual, tpbvpConvergedTol_def]
  norm_num

theorem rank_fderiv_sampleRank6Residual :
    (matOfCLM (fderiv ℝ sampleRank6Residual scenario2StalledShot)).rank = 6 := by
  rw [fderiv_sampleRank6Residual, matOfCLM_toEuclideanLin, rank6Jac_def, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin 7 // (if i = (6 : Fin 7) then (0 : ℝ) else 1) ≠ 0} =
      Fintype.card {i : Fin 7 // i ≠ 6} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    split_ifs with h <;> simp [h]
  rw [hcard]
  decide

private lemma rank6Jac_transpose_mul_psoWeight :
    rank6Jacᵀ.toEuclideanLin
      (psoWeightMat.toEuclideanLin (sampleRank6Residual scenario2StalledShot)) = 0 := by
  rw [sampleRank6Residual_at_stalled]
  ext i
  change (rank6Jacᵀ *ᵥ (psoWeightMat.toEuclideanLin (packState 0 0 (9.72e-3))).ofLp) i = 0
  rw [rank6Jac_def, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
  rw [psoWeightMat_toEuclideanLin_apply]
  fin_cases i <;> simp

theorem fderiv_psoCost_sampleRank6Residual :
    fderiv ℝ (fun lam => psoCost (sampleRank6Residual lam)) scenario2StalledShot = 0 := by
  have hcomp := hasFDerivAt_psoCost_comp (hasFDerivAt_sampleRank6Residual scenario2StalledShot)
  rw [hcomp.fderiv, matOfCLM_toEuclideanLin, rank6Jac_transpose_mul_psoWeight, smul_zero, map_zero]

theorem isMinOn_psoCost_sampleRank6Residual :
    IsMinOn (fun lam => psoCost (sampleRank6Residual lam)) Set.univ scenario2StalledShot := by
  intro lam _
  change psoCost (sampleRank6Residual scenario2StalledShot) ≤ psoCost (sampleRank6Residual lam)
  have h6 : (sampleRank6Residual lam) 6 = 9.72e-3 := by
    rw [sampleRank6Residual_def]
    simp only [PiLp.add_apply, packState_apply_six]
    change (9.72e-3 : ℝ) + (rank6Jac *ᵥ (lam - scenario2StalledShot).ofLp) 6 = 9.72e-3
    rw [rank6Jac_def, Matrix.mulVec_diagonal]
    simp
  rw [sampleRank6Residual_at_stalled, psoCost_apply, psoCost_apply, h6]
  simp only [packState_apply_zero, packState_apply_one, packState_apply_two,
    packState_apply_three, packState_apply_four, packState_apply_five, packState_apply_six,
    PiLp.zero_apply]
  nlinarith [sq_nonneg (sampleRank6Residual lam 0), sq_nonneg (sampleRank6Residual lam 1),
    sq_nonneg (sampleRank6Residual lam 2), sq_nonneg (sampleRank6Residual lam 3),
    sq_nonneg (sampleRank6Residual lam 4), sq_nonneg (sampleRank6Residual lam 5)]

theorem psoCost_sampleRank6Residual_pos :
    0 < psoCost (sampleRank6Residual scenario2StalledShot) := by
  rw [psoCost_pos_iff, sampleRank6Residual_at_stalled]
  intro h
  have h6 := congrArg (fun v => v 6) h
  simp at h6
  norm_num at h6

theorem not_exists_newton_step_sampleRank6Residual :
    ∀ Δlam : EuclideanSpace ℝ (Fin 7),
      (matOfCLM (fderiv ℝ sampleRank6Residual scenario2StalledShot)).toEuclideanLin Δlam ≠
        -(sampleRank6Residual scenario2StalledShot) := by
  rw [fderiv_sampleRank6Residual, matOfCLM_toEuclideanLin]
  refine not_exists_newton_step_of_psoStationary_ne_zero ?_ ?_
  · rw [rank6Jac_transpose_mul_psoWeight, smul_zero]
  · rw [sampleRank6Residual_at_stalled]
    intro h
    have h6 := congrArg (fun v => v 6) h
    simp at h6
    norm_num at h6

/-! ### Two-Particle Scenario 2 Hilbert-Projected PSO Descent Witness -/

/-- Linearized residual centered at Scenario 2's optimal co-state `scenario2LamAlpha`. -/
def sampleScenario2Residual (lam : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  lam - scenario2LamAlpha

theorem sampleScenario2Residual_def (lam : EuclideanSpace ℝ (Fin 7)) :
    sampleScenario2Residual lam = lam - scenario2LamAlpha := rfl

/-- Constant admissible 2-particle PSO coefficient schedule for the Scenario 2 descent trace. -/
def sampleScenario2SwarmCoeffs : ParticleSwarm.SwarmCoeffs (Fin 2) where
  inertia _ := 1 / 2
  cognitive := 1
  social := 1
  cogRand _ _ := 1 / 2
  socRand _ _ := 1 / 2

theorem hasAdmissibleCoeffs_sampleScenario2SwarmCoeffs :
    ParticleSwarm.HasAdmissibleCoeffs sampleScenario2SwarmCoeffs := by
  rw [ParticleSwarm.hasAdmissibleCoeffs_iff]
  refine ⟨fun _ => by norm_num [sampleScenario2SwarmCoeffs],
    by norm_num [sampleScenario2SwarmCoeffs], by norm_num [sampleScenario2SwarmCoeffs],
    fun _ _ => by norm_num [sampleScenario2SwarmCoeffs],
    fun _ _ => by norm_num [sampleScenario2SwarmCoeffs]⟩

/-- Initial positions in `coStateInitBox` for the 2-particle Scenario 2 PSO trace. -/
def sampleScenario2InitPos : Fin 2 → EuclideanSpace ℝ (Fin 7)
  | 0 => packState (vec3 40 0 0) 0 1
  | 1 => packState (vec3 5 0 0) 0 1

/-- Initial velocities for the 2-particle Scenario 2 PSO trace; particle `0` exercises box clamping
onto `coStateSearchBox` while particle `1` descends strictly toward `scenario2LamAlpha`. -/
def sampleScenario2InitVel : Fin 2 → EuclideanSpace ℝ (Fin 7)
  | 0 => packState (vec3 200 0 0) 0 0
  | 1 => packState (vec3 (-10) 0 0) 0 0

theorem sampleScenario2InitPos_mem_coStateInitBox (i : Fin 2) :
    sampleScenario2InitPos i ∈ coStateInitBox := by
  fin_cases i <;>
    (rw [mem_coStateInitBox_coords_iff]; simp only [sampleScenario2InitPos]; norm_num)

theorem sampleScenario2InitPos_mem_coStateSearchBox (i : Fin 2) :
    sampleScenario2InitPos i ∈ coStateSearchBox :=
  coStateInitBox_subset_coStateSearchBox (sampleScenario2InitPos_mem_coStateInitBox i)

/-- Concrete 2-particle Scenario 2 Hilbert-projected PSO trajectory on `coStateSearchBox`. -/
def sampleScenario2PSOTrajectory (k : ℕ) :
    ParticleSwarm.SwarmState (Fin 2) (EuclideanSpace ℝ (Fin 7)) :=
  coStatePSOTrajectory sampleScenario2Residual sampleScenario2SwarmCoeffs
    sampleScenario2InitPos sampleScenario2InitVel k

theorem sampleScenario2PSOTrajectory_def (k : ℕ) :
    sampleScenario2PSOTrajectory k =
      coStatePSOTrajectory sampleScenario2Residual sampleScenario2SwarmCoeffs
        sampleScenario2InitPos sampleScenario2InitVel k := rfl

/-- Global-best PSO objective sequence along `sampleScenario2PSOTrajectory`. -/
def sampleScenario2PSOBestVal (k : ℕ) : ℝ :=
  coStatePSOBestVal sampleScenario2Residual sampleScenario2SwarmCoeffs
    sampleScenario2InitPos sampleScenario2InitVel k

theorem sampleScenario2PSOBestVal_def (k : ℕ) :
    sampleScenario2PSOBestVal k =
      coStatePSOBestVal sampleScenario2Residual sampleScenario2SwarmCoeffs
        sampleScenario2InitPos sampleScenario2InitVel k := rfl

theorem sampleScenario2PSOTrajectory_pos_mem (k : ℕ) (i : Fin 2) :
    (sampleScenario2PSOTrajectory k).pos i ∈ coStateSearchBox :=
  coStatePSOTrajectory_pos_mem sampleScenario2Residual sampleScenario2SwarmCoeffs
    sampleScenario2InitPos_mem_coStateSearchBox sampleScenario2InitVel k i

theorem sampleScenario2PSOTrajectory_gbest_mem (k : ℕ) :
    (sampleScenario2PSOTrajectory k).gbest ∈ coStateSearchBox :=
  coStatePSOTrajectory_gbest_mem sampleScenario2Residual sampleScenario2SwarmCoeffs
    sampleScenario2InitPos_mem_coStateSearchBox sampleScenario2InitVel k

private lemma sampleScenario2_cost_eval (a : ℝ) :
    psoCost (sampleScenario2Residual (packState (vec3 a 0 0) 0 1)) =
      10 * (a - 0.12603) ^ 2 + 10 * 0.07665 ^ 2 + 10 * 0.05635 ^ 2 +
        0.03999 ^ 2 + 0.00518 ^ 2 + 0.06410 ^ 2 + (1 - 0.02236) ^ 2 := by
  rw [sampleScenario2Residual_def, psoCost_apply, scenario2LamAlpha_def]
  simp only [PiLp.sub_apply, packState_apply_zero, packState_apply_one, packState_apply_two,
    packState_apply_three, packState_apply_four, packState_apply_five, packState_apply_six,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two, PiLp.zero_apply]
  ring

private lemma sampleScenario2_step0_bestIdx :
    ParticleSwarm.bestParticleIdx (fun lam => psoCost (sampleScenario2Residual lam))
      sampleScenario2InitPos = 1 := by
  have hlt : psoCost (sampleScenario2Residual (sampleScenario2InitPos 1)) <
      psoCost (sampleScenario2Residual (sampleScenario2InitPos 0)) := by
    simp only [sampleScenario2InitPos, sampleScenario2_cost_eval]
    norm_num
  refine ParticleSwarm.bestParticleIdx_eq_iff.mpr ⟨fun j => ?_, fun j hj => ?_⟩
  · fin_cases j
    · exact hlt.le
    · exact le_rfl
  · obtain rfl : j = 0 := Fin.ext (by omega)
    exact hlt

private lemma sampleScenario2_step1_pos_zero :
    (sampleScenario2PSOTrajectory 1).pos 0 = packState (vec3 100 0 0) 0 1 := by
  rw [sampleScenario2PSOTrajectory_def, coStatePSOTrajectory_def,
    ParticleSwarm.hilbertSwarmTrajectory_succ, ParticleSwarm.hilbertSwarmStep_def,
    ParticleSwarm.swarmStep_pos, ParticleSwarm.nextPos_def,
    ParticleSwarm.nextVel_apply, ParticleSwarm.hilbertSwarmTrajectory_zero,
    ParticleSwarm.swarmInit_pos, ParticleSwarm.swarmInit_vel, ParticleSwarm.swarmInit_pbest,
    ParticleSwarm.swarmInit_gbest, sampleScenario2_step0_bestIdx,
    hilbertProjection_coStateSearchBox_eq]
  ext i
  fin_cases i <;> simp [sampleScenario2SwarmCoeffs, sampleScenario2InitPos,
    sampleScenario2InitVel]; norm_num

private lemma sampleScenario2_step1_pos_one :
    (sampleScenario2PSOTrajectory 1).pos 1 = packState (vec3 0 0 0) 0 1 := by
  rw [sampleScenario2PSOTrajectory_def, coStatePSOTrajectory_def,
    ParticleSwarm.hilbertSwarmTrajectory_succ, ParticleSwarm.hilbertSwarmStep_def,
    ParticleSwarm.swarmStep_pos, ParticleSwarm.nextPos_def,
    ParticleSwarm.nextVel_apply, ParticleSwarm.hilbertSwarmTrajectory_zero,
    ParticleSwarm.swarmInit_pos, ParticleSwarm.swarmInit_vel, ParticleSwarm.swarmInit_pbest,
    ParticleSwarm.swarmInit_gbest, sampleScenario2_step0_bestIdx,
    hilbertProjection_coStateSearchBox_eq]
  ext i
  fin_cases i <;> simp [sampleScenario2SwarmCoeffs, sampleScenario2InitPos,
    sampleScenario2InitVel]; norm_num

/-- Non-trivial strict descent of the global-best PSO objective in the Scenario 2 2-particle
Hilbert-projected trajectory witness. -/
theorem sampleScenario2PSOBestVal_descent :
    sampleScenario2PSOBestVal 1 < sampleScenario2PSOBestVal 0 := by
  have h0 : sampleScenario2PSOBestVal 0 =
      psoCost (sampleScenario2Residual (packState (vec3 5 0 0) 0 1)) := by
    rw [sampleScenario2PSOBestVal_def, coStatePSOBestVal_def, coStatePSOTrajectory_def,
      ParticleSwarm.hilbertSwarmTrajectory_zero, ParticleSwarm.swarmInit_gbest,
      sampleScenario2_step0_bestIdx]
    rfl
  have h1_le : sampleScenario2PSOBestVal 1 ≤
      psoCost (sampleScenario2Residual ((sampleScenario2PSOTrajectory 1).pos 1)) := by
    rw [sampleScenario2PSOBestVal_def, coStatePSOBestVal_def, ← sampleScenario2PSOTrajectory_def]
    exact ParticleSwarm.f_swarmTrajectory_gbest_le_pos
      (fun lam => psoCost (sampleScenario2Residual lam))
      _ sampleScenario2SwarmCoeffs sampleScenario2InitPos sampleScenario2InitVel 1 1
  rw [sampleScenario2_step1_pos_one] at h1_le
  have hlt : psoCost (sampleScenario2Residual (packState (vec3 0 0 0) 0 1)) <
      psoCost (sampleScenario2Residual (packState (vec3 5 0 0) 0 1)) := by
    rw [sampleScenario2_cost_eval, sampleScenario2_cost_eval]
    norm_num
  linarith

/-! ### Concrete CR3BP 14D ODE Non-Vacuity Witness -/

/-- Exact identification of `sampleSwitchState` with an `initFullState` initial shooting
state-costate vector having unit mass. -/
theorem sampleSwitchState_eq_initFullState :
    sampleSwitchState =
      initFullState sampleRegularPos (vec3 0 (1 / 2) 0)
        (packState (vec3 1 0 0) (vec3 (1 / 60) 0 0) (1 / 2)) := rfl

/-- Joint CR3BP 14D ODE non-vacuity witness at `sampleSwitchState`: constructs compactly supported
$C^\infty$ extensions `(F₀, F₁)` of `fullODERHSWithThrottle earthMoonMu 1 30` for coast ($u^- = 0$)
and full thrust ($u^+ = 1$) near `sampleSwitchState` and simultaneously instantiates
`det_stm_eq_one_of_withThrottle`, `hasFDerivAt_switchedFlow_eq_saltation`, and
`hasFDerivAt_psoCost_shooting`. -/
theorem sampleSwitchState_ode_stm_saltation_shooting_witness :
    ∃ (W₀ : Set (EuclideanSpace ℝ (Fin 14)))
      (F₀ : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14))
      (W₁ : Set (EuclideanSpace ℝ (Fin 14)))
      (F₁ : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14))
      (δ : ℝ) (U : Set (EuclideanSpace ℝ (Fin 14)))
      (τ : EuclideanSpace ℝ (Fin 14) → ℝ),
      0 < δ ∧ δ ≤ 1 ∧ IsOpen W₀ ∧ sampleSwitchState ∈ W₀ ∧
      W₀ ⊆ cr3bpFullDomain earthMoonMu ∧ ContDiff ℝ ∞ F₀ ∧ HasCompactSupport F₀ ∧
      Set.EqOn F₀ (fullODERHSWithThrottle earthMoonMu 1 30 0) W₀ ∧
      (∀ s ∈ Set.Icc (1 - δ) (1 + δ),
        smoothFlow F₀ (1 - δ) (1 + δ) 1 sampleSwitchState s ∈ W₀) ∧
      (matOfCLM (fderiv ℝ
        (fun y => smoothFlow F₀ (1 - δ) (1 + δ) 1 y (1 + δ)) sampleSwitchState)).det = 1 ∧
      IsOpen W₁ ∧ sampleSwitchState ∈ W₁ ∧
      W₁ ⊆ cr3bpFullDomain earthMoonMu ∧ ContDiff ℝ ∞ F₁ ∧ HasCompactSupport F₁ ∧
      Set.EqOn F₁ (fullODERHSWithThrottle earthMoonMu 1 30 1) W₁ ∧
      IsOpen U ∧ sampleSwitchState ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ τ sampleSwitchState = 1 ∧
      (∀ y ∈ U, τ y ∈ Set.Ioo (0 : ℝ) 2) ∧
      (∀ y ∈ U, switchingFun 30
        (statePart (ODE.nonautFlow (fun _ => F₀) 0 2 1 y (τ y)))
        (costatePart (ODE.nonautFlow (fun _ => F₀) 0 2 1 y (τ y))) = 0) ∧
      matOfCLM (fderiv ℝ (fun y => ODE.nonautFlow (fun _ => F₁) 0 2 (τ y)
        (ODE.nonautFlow (fun _ => F₀) 0 2 1 y (τ y)) 2) sampleSwitchState) =
          matOfCLM (fderiv ℝ (fun z => ODE.nonautFlow (fun _ => F₁) 0 2 1 z 2)
            sampleSwitchState) *
            saltationMatrix earthMoonMu 1 30 0 1 sampleSwitchState *
            matOfCLM (fderiv ℝ (fun y => ODE.nonautFlow (fun _ => F₀) 0 2 1 y 1)
              sampleSwitchState) ∧
      (∀ r_f v_f : EuclideanSpace ℝ (Fin 3),
        HasFDerivAt
          (fun lam => psoCost (terminalResidual r_f v_f
            (smoothFlow F₀ (1 - δ) (1 + δ) 1
              (initFullState sampleRegularPos (vec3 0 (1 / 2) 0) lam) (1 + δ))))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))
            (2 • (shootingJacOfSTM (matOfCLM (fderiv ℝ
              (fun y => smoothFlow F₀ (1 - δ) (1 + δ) 1 y (1 + δ))
              sampleSwitchState)))ᵀ.toEuclideanLin
              (psoWeightMat.toEuclideanLin
                (terminalResidual r_f v_f
                  (smoothFlow F₀ (1 - δ) (1 + δ) 1 sampleSwitchState (1 + δ))))))
          (packState (vec3 1 0 0) (vec3 (1 / 60) 0 0) (1 / 2))) := by
  have hK_sub : ({sampleSwitchState} : Set (EuclideanSpace ℝ (Fin 14))) ⊆
      cr3bpFullDomain earthMoonMu :=
    Set.singleton_subset_iff.mpr sampleSwitchState_mem_cr3bpFullDomain
  obtain ⟨W₀, F₀, hW₀_open, hKW₀, hW₀_dom, hF₀_cd, hF₀_supp, hEq₀, L₀, hL₀⟩ :=
    exists_contDiff_compactSupport_extension (isOpen_cr3bpFullDomain earthMoonMu)
      isCompact_singleton hK_sub
      (contDiffOn_fullODERHSWithThrottle earthMoonMu 1 30 0 (by norm_num))
  obtain ⟨W₁, F₁, hW₁_open, hKW₁, hW₁_dom, hF₁_cd, hF₁_supp, hEq₁, L₁, hL₁⟩ :=
    exists_contDiff_compactSupport_extension (isOpen_cr3bpFullDomain earthMoonMu)
      isCompact_singleton hK_sub
      (contDiffOn_fullODERHSWithThrottle earthMoonMu 1 30 1 (by norm_num))
  have hF₀_lip : ∀ x y, ‖F₀ x - F₀ y‖ ≤ L₀ * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hF₀_cd.differentiable (by simp) z) (fun z _ => hL₀ z)
      (Set.mem_univ y) (Set.mem_univ x)
  have hF₀_cont02 : ContinuousOn (Function.uncurry fun _ : ℝ => F₀)
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.univ) :=
    (hF₀_cd.continuous.comp continuous_snd).continuousOn
  have h1_02 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by norm_num
  have h1_Ioo02 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
  let γ : ℝ → EuclideanSpace ℝ (Fin 14) := fun s => smoothFlow F₀ 0 2 1 sampleSwitchState s
  have hγ_cont : ContinuousOn γ (Set.Icc 0 2) :=
    ODE.continuousOn_nonautFlow h1_02 hF₀_cont02 (fun _ _ => hF₀_lip) sampleSwitchState
  have hγ_at : ContinuousAt γ 1 :=
    hγ_cont.continuousAt (Icc_mem_nhds h1_Ioo02.1 h1_Ioo02.2)
  have hγ_one : γ 1 = sampleSwitchState :=
    ODE.nonautFlow_init (fun _ => F₀) h1_02 sampleSwitchState
  have hW₀_mem : sampleSwitchState ∈ W₀ := hKW₀ rfl
  have hW₁_mem : sampleSwitchState ∈ W₁ := hKW₁ rfl
  have hpre : γ ⁻¹' W₀ ∈ 𝓝 (1 : ℝ) := by
    rw [← hγ_one] at hW₀_mem
    exact hγ_at.preimage_mem_nhds (hW₀_open.mem_nhds hW₀_mem)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hpre
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have h1_ab : (1 : ℝ) ∈ Set.Icc (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
  have h1pδ_ab : 1 + δ ∈ Set.Icc (1 - δ) (1 + δ) := ⟨by linarith, le_rfl⟩
  have hF₀_cont_ab : ContinuousOn (Function.uncurry fun _ : ℝ => F₀)
      (Set.Icc (1 - δ) (1 + δ) ×ˢ Set.univ) :=
    (hF₀_cd.continuous.comp continuous_snd).continuousOn
  have hflow_eq : ∀ s ∈ Set.Icc (1 - δ) (1 + δ),
      smoothFlow F₀ (1 - δ) (1 + δ) 1 sampleSwitchState s = γ s := fun s hs => by
    have hs_02 : s ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hglob1 := ODE.nonautFlowGlobal_eq_nonautFlow h1_ab hs hF₀_cont_ab
      (fun _ _ => hF₀_lip) sampleSwitchState
    have hglob2 := ODE.nonautFlowGlobal_eq_nonautFlow h1_02 hs_02 hF₀_cont02
      (fun _ _ => hF₀_lip) sampleSwitchState
    exact hglob1.symm.trans hglob2
  have hmem_W₀ : ∀ s ∈ Set.Icc (1 - δ) (1 + δ),
      smoothFlow F₀ (1 - δ) (1 + δ) 1 sampleSwitchState s ∈ W₀ := fun s hs => by
    rw [hflow_eq s hs]
    refine hε_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdet := det_stm_eq_one_of_withThrottle hF₀_cd hL₀ h1_ab h1pδ_ab hW₀_open hW₀_dom hEq₀
    hmem_W₀ (by norm_num)
  have hyn_eq : ODE.nonautFlow (fun _ => F₀) 0 2 1 sampleSwitchState 1 = sampleSwitchState :=
    ODE.nonautFlow_init (fun _ => F₀) h1_02 sampleSwitchState
  have hF₀_nhds : F₀ =ᶠ[𝓝 (ODE.nonautFlow (fun _ => F₀) 0 2 1 sampleSwitchState 1)]
      fullODERHSWithThrottle earthMoonMu 1 30 0 := by
    rw [hyn_eq]
    exact Filter.eventually_of_mem (hW₀_open.mem_nhds (hKW₀ rfl)) hEq₀
  have hF₁_nhds : F₁ =ᶠ[𝓝 (ODE.nonautFlow (fun _ => F₀) 0 2 1 sampleSwitchState 1)]
      fullODERHSWithThrottle earthMoonMu 1 30 1 := by
    rw [hyn_eq]
    exact Filter.eventually_of_mem (hW₁_open.mem_nhds (hKW₁ rfl)) hEq₁
  obtain ⟨U, τ, hU_open, hy_U, hτ_cd, hτ_at, hτ_Ioo, hτ_S, hsalt⟩ :=
    hasFDerivAt_switchedFlow_eq_saltation hF₀_cd hL₀ hF₁_cd hL₁ h1_02 h1_Ioo02
      (by simpa [hyn_eq] using sampleSwitchState_mem_cr3bpFullDomain) (by norm_num)
      (by simpa [hyn_eq] using switchingFun_sampleSwitchState)
      (by simpa [hyn_eq] using switchingDeriv_sampleSwitchState_ne_zero) hF₀_nhds hF₁_nhds
  rw [hyn_eq] at hsalt
  have hflow_cd : ContDiff ℝ ∞ (fun y => smoothFlow F₀ (1 - δ) (1 + δ) 1 y (1 + δ)) :=
    contDiff_smoothFlow hF₀_cd hL₀ h1_ab h1pδ_ab
  have hflow_fderiv :
      HasFDerivAt (fun y => smoothFlow F₀ (1 - δ) (1 + δ) 1 y (1 + δ))
        (fderiv ℝ (fun y => smoothFlow F₀ (1 - δ) (1 + δ) 1 y (1 + δ)) sampleSwitchState)
        (initFullState sampleRegularPos (vec3 0 (1 / 2) 0)
          (packState (vec3 1 0 0) (vec3 (1 / 60) 0 0) (1 / 2))) := by
    rw [← sampleSwitchState_eq_initFullState]
    exact (hflow_cd.differentiable (by simp) sampleSwitchState).hasFDerivAt
  refine ⟨W₀, F₀, W₁, F₁, δ, U, τ, hδ_pos, hδ_le_one, hW₀_open, hKW₀ rfl, hW₀_dom, hF₀_cd,
    hF₀_supp, hEq₀, hmem_W₀, hdet, hW₁_open, hKW₁ rfl, hW₁_dom, hF₁_cd, hF₁_supp, hEq₁,
    hU_open, hy_U, hτ_cd, hτ_at, hτ_Ioo, hτ_S, hsalt, fun r_f v_f => ?_⟩
  simpa only [← sampleSwitchState_eq_initFullState] using
    hasFDerivAt_psoCost_shooting (r_f := r_f) (v_f := v_f) hflow_fderiv

end

end Papers.arxiv_2302_04128
