module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyondo Josephine, Henry Kasumba,
   "Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities",
   arXiv:2306.00692, https://arxiv.org/abs/2306.00692, DOI:
   https://doi.org/10.1016/j.physa.2023.129387. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Model Formulation: Proportional Densities, Area Occupancy, and Pressure Laws

Formalization of the first half of Section 2 of Nanyondo Josephine
and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities*
(`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Physical traffic configuration (`TrafficGeometry`, `TrafficGeometry.IsPhysical`)** and exact
   instantiation on the simulation parameters (`tableOneGeometry`).
2. **Proportional densities and lateral area occupancy** (`\label{TotalDensity}`–`\label{Rhoc}`):
   motorcycle and car densities $\rho_m = \delta \rho$, $\rho_c = (1 - \delta) \rho$, mutual
   ratios, lateral footprint areas with $w_m = w_c / 3$, and the area-occupancy identity
   $AO = \rho_c \psi_c = \rho_m \psi_m$.
3. **Anticipation pressure laws** (`motoPressure`, `carPressure`): power-law pressures
   $p_i(\rho_i) = (\psi_i \rho_i)^{\gamma_i}$ and exact derivatives `hasDerivAt_motoPressure` and
   `hasDerivAt_carPressure` for $\rho_i > 0$.

## Main declarations

- `Papers.arxiv_2306_00692.TrafficGeometry`,
  `Papers.arxiv_2306_00692.TrafficGeometry.IsPhysical`,
  `Papers.arxiv_2306_00692.tableOneGeometry`,
  `Papers.arxiv_2306_00692.isPhysical_tableOneGeometry_of_mem_Ioo`.
- `Papers.arxiv_2306_00692.motoWidth`, `Papers.arxiv_2306_00692.carArea`,
  `Papers.arxiv_2306_00692.motoArea`, `Papers.arxiv_2306_00692.motoDensity`,
  `Papers.arxiv_2306_00692.carDensity`, `Papers.arxiv_2306_00692.areaOccupancy`,
  `Papers.arxiv_2306_00692.psiCar`, `Papers.arxiv_2306_00692.psiMoto`,
  `Papers.arxiv_2306_00692.areaOccupancy_eq_carDensity_mul_psiCar`,
  `Papers.arxiv_2306_00692.areaOccupancy_eq_motoDensity_mul_psiMoto`.
- `Papers.arxiv_2306_00692.motoPressure`, `Papers.arxiv_2306_00692.carPressure`,
  `Papers.arxiv_2306_00692.motoPressureDeriv`,
  `Papers.arxiv_2306_00692.carPressureDeriv`,
  `Papers.arxiv_2306_00692.hasDerivAt_motoPressure`,
  `Papers.arxiv_2306_00692.hasDerivAt_carPressure`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 2 and Table `\label{ParameterValues}`.

## Formalization Notes

None. (Line 198 of `Manu1ArXivSubmission.tex` refers in prose to $\gamma_m, \gamma_c$ as
relaxation times while Table `\label{ParameterValues}` and equations `\label{researchmodel1}` use
$\tau_m, \tau_c$ as relaxation times and $\gamma_m, \gamma_c$ as pressure exponents.)
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open Set

/-! ### 1. Traffic Configuration and `tableOneGeometry` Instance -/

/-- Geometric, kinematic, and relaxation parameters for the two-class (motorcycle and car)
non-lane-based Aw–Rascle traffic flow model. -/
@[ext]
structure TrafficGeometry where
  /-- Effective road width $W$ (m). -/
  roadWidth : ℝ
  /-- Width of a car $w_c$ (m), with motorcycle width $w_m = w_c / 3$. -/
  carWidth : ℝ
  /-- Length of a car $l_c$ (m). -/
  carLength : ℝ
  /-- Length of a motorcycle $l_m$ (m). -/
  motoLength : ℝ
  /-- Proportion $\delta \in (0, 1)$ of motorcycles in total traffic density. -/
  motoProp : ℝ
  /-- Maximum free-flow speed of motorcycles $v_{m\max}$ (m/s). -/
  maxSpeedMoto : ℝ
  /-- Maximum free-flow speed of cars $v_{c\max}$ (m/s). -/
  maxSpeedCar : ℝ
  /-- Maximum area occupancy of motorcycles $AO_m^{\max}$. -/
  maxAOMoto : ℝ
  /-- Maximum area occupancy of cars $AO_c^{\max}$. -/
  maxAOCar : ℝ
  /-- Relaxation time of motorcycles $\tau_m$ (s). -/
  tauMoto : ℝ
  /-- Relaxation time of cars $\tau_c$ (s). -/
  tauCar : ℝ
  /-- Anticipation pressure exponent of motorcycles $\gamma_m$. -/
  gammaMoto : ℝ
  /-- Anticipation pressure exponent of cars $\gamma_c$. -/
  gammaCar : ℝ

namespace TrafficGeometry

/-- Physical admissibility of a two-class traffic configuration: all dimensions, speeds,
maximum area occupancies, relaxation times, and pressure exponents are strictly positive, and
the motorcycle proportion satisfies $\delta \in (0, 1)$ (avoiding the singularities at $0$ and
$1$). -/
def IsPhysical (cfg : TrafficGeometry) : Prop :=
  0 < cfg.roadWidth ∧ 0 < cfg.carWidth ∧ 0 < cfg.carLength ∧ 0 < cfg.motoLength ∧
    0 < cfg.motoProp ∧ cfg.motoProp < 1 ∧
    0 < cfg.maxSpeedMoto ∧ 0 < cfg.maxSpeedCar ∧
    0 < cfg.maxAOMoto ∧ 0 < cfg.maxAOCar ∧
    0 < cfg.tauMoto ∧ 0 < cfg.tauCar ∧
    0 < cfg.gammaMoto ∧ 0 < cfg.gammaCar

theorem isPhysical_def (cfg : TrafficGeometry) :
    cfg.IsPhysical =
      (0 < cfg.roadWidth ∧ 0 < cfg.carWidth ∧ 0 < cfg.carLength ∧ 0 < cfg.motoLength ∧
        0 < cfg.motoProp ∧ cfg.motoProp < 1 ∧
        0 < cfg.maxSpeedMoto ∧ 0 < cfg.maxSpeedCar ∧
        0 < cfg.maxAOMoto ∧ 0 < cfg.maxAOCar ∧
        0 < cfg.tauMoto ∧ 0 < cfg.tauCar ∧
        0 < cfg.gammaMoto ∧ 0 < cfg.gammaCar) := rfl

@[simp, grind =]
theorem isPhysical_iff (cfg : TrafficGeometry) :
    cfg.IsPhysical ↔
      0 < cfg.roadWidth ∧ 0 < cfg.carWidth ∧ 0 < cfg.carLength ∧ 0 < cfg.motoLength ∧
        0 < cfg.motoProp ∧ cfg.motoProp < 1 ∧
        0 < cfg.maxSpeedMoto ∧ 0 < cfg.maxSpeedCar ∧
        0 < cfg.maxAOMoto ∧ 0 < cfg.maxAOCar ∧
        0 < cfg.tauMoto ∧ 0 < cfg.tauCar ∧
        0 < cfg.gammaMoto ∧ 0 < cfg.gammaCar := Iff.rfl

namespace IsPhysical

section Projections

variable {cfg : TrafficGeometry} (h : cfg.IsPhysical)
include h

theorem roadWidth_pos : 0 < cfg.roadWidth := h.1
theorem carWidth_pos : 0 < cfg.carWidth := h.2.1
theorem carLength_pos : 0 < cfg.carLength := h.2.2.1
theorem motoLength_pos : 0 < cfg.motoLength := h.2.2.2.1
theorem motoProp_pos : 0 < cfg.motoProp := h.2.2.2.2.1
theorem motoProp_lt_one : cfg.motoProp < 1 := h.2.2.2.2.2.1
theorem motoProp_ne_zero : cfg.motoProp ≠ 0 := (motoProp_pos h).ne'
theorem one_sub_motoProp_pos : 0 < 1 - cfg.motoProp := sub_pos.mpr (motoProp_lt_one h)
theorem one_sub_motoProp_ne_zero : 1 - cfg.motoProp ≠ 0 := (one_sub_motoProp_pos h).ne'
theorem roadWidth_ne_zero : cfg.roadWidth ≠ 0 := (roadWidth_pos h).ne'
theorem maxSpeedMoto_pos : 0 < cfg.maxSpeedMoto := h.2.2.2.2.2.2.1
theorem maxSpeedCar_pos : 0 < cfg.maxSpeedCar := h.2.2.2.2.2.2.2.1
theorem maxAOMoto_pos : 0 < cfg.maxAOMoto := h.2.2.2.2.2.2.2.2.1
theorem maxAOCar_pos : 0 < cfg.maxAOCar := h.2.2.2.2.2.2.2.2.2.1
theorem tauMoto_pos : 0 < cfg.tauMoto := h.2.2.2.2.2.2.2.2.2.2.1
theorem tauCar_pos : 0 < cfg.tauCar := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem gammaMoto_pos : 0 < cfg.gammaMoto := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem gammaCar_pos : 0 < cfg.gammaCar := h.2.2.2.2.2.2.2.2.2.2.2.2.2

end Projections

end IsPhysical

end TrafficGeometry

/-- Empirical traffic configuration parameterized by the motorcycle proportion $\delta \in (0, 1)$,
using road width $12\text{ m}$, car size $4\text{ m} \times 1.6\text{ m}$, motorcycle length
$1.8\text{ m}$, maximum speeds $(11, 13.8)\text{ m/s}$, maximum area occupancies $(0.85, 0.74)$,
relaxation times $(2\text{ s}, 2.5\text{ s})$, and pressure exponents $(2.23, 2.12)$. -/
def tableOneGeometry (delta : ℝ) : TrafficGeometry where
  roadWidth := 12
  carWidth := 1.6
  carLength := 4
  motoLength := 1.8
  motoProp := delta
  maxSpeedMoto := 11
  maxSpeedCar := 13.8
  maxAOMoto := 0.85
  maxAOCar := 0.74
  tauMoto := 2
  tauCar := 2.5
  gammaMoto := 2.23
  gammaCar := 2.12

theorem tableOneGeometry_def (delta : ℝ) :
    tableOneGeometry delta =
      { roadWidth := 12, carWidth := 1.6, carLength := 4, motoLength := 1.8, motoProp := delta,
        maxSpeedMoto := 11, maxSpeedCar := 13.8, maxAOMoto := 0.85, maxAOCar := 0.74,
        tauMoto := 2, tauCar := 2.5, gammaMoto := 2.23, gammaCar := 2.12 } := rfl

section TableOneGeometryAPI

variable (delta : ℝ)

@[simp, grind =]
theorem tableOneGeometry_roadWidth : (tableOneGeometry delta).roadWidth = 12 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_carWidth : (tableOneGeometry delta).carWidth = 1.6 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_carLength : (tableOneGeometry delta).carLength = 4 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_motoLength : (tableOneGeometry delta).motoLength = 1.8 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_motoProp : (tableOneGeometry delta).motoProp = delta := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_maxSpeedMoto : (tableOneGeometry delta).maxSpeedMoto = 11 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_maxSpeedCar : (tableOneGeometry delta).maxSpeedCar = 13.8 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_maxAOMoto : (tableOneGeometry delta).maxAOMoto = 0.85 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_maxAOCar : (tableOneGeometry delta).maxAOCar = 0.74 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_tauMoto : (tableOneGeometry delta).tauMoto = 2 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_tauCar : (tableOneGeometry delta).tauCar = 2.5 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_gammaMoto : (tableOneGeometry delta).gammaMoto = 2.23 := by
  rw [tableOneGeometry_def]

@[simp, grind =]
theorem tableOneGeometry_gammaCar : (tableOneGeometry delta).gammaCar = 2.12 := by
  rw [tableOneGeometry_def]

end TableOneGeometryAPI

/-- Physical admissibility of `tableOneGeometry delta` for any $\delta \in (0, 1)$. -/
theorem isPhysical_tableOneGeometry_of_mem_Ioo {delta : ℝ} (h0 : 0 < delta) (h1 : delta < 1) :
    (tableOneGeometry delta).IsPhysical := by
  rw [TrafficGeometry.isPhysical_iff, tableOneGeometry_def]
  norm_num [h0, h1]

/-- Non-vacuity witness: `tableOneGeometry (1 / 5)` ($\delta = 20\%$) is physically admissible. -/
theorem isPhysical_tableOneGeometry_fifth : (tableOneGeometry (1 / 5)).IsPhysical :=
  isPhysical_tableOneGeometry_of_mem_Ioo (by norm_num) (by norm_num)

/-- Non-vacuity witness: `tableOneGeometry (9 / 10)` ($\delta = 90\%$) is physically admissible. -/
theorem isPhysical_tableOneGeometry_nine_tenths : (tableOneGeometry (9 / 10)).IsPhysical :=
  isPhysical_tableOneGeometry_of_mem_Ioo (by norm_num) (by norm_num)

/-! ### 2. Proportional Densities and Area Occupancy -/

/-- Width of a motorcycle $w_m = \frac{1}{3} w_c$. -/
noncomputable def motoWidth (cfg : TrafficGeometry) : ℝ := cfg.carWidth / 3

/-- Lateral footprint area of a car $a_c = l_c w_c$. -/
def carArea (cfg : TrafficGeometry) : ℝ := cfg.carLength * cfg.carWidth

/-- Lateral footprint area of a motorcycle $a_m = l_m w_m = \frac{1}{3} l_m w_c$. -/
noncomputable def motoArea (cfg : TrafficGeometry) : ℝ := cfg.motoLength * motoWidth cfg

theorem motoWidth_def (cfg : TrafficGeometry) : motoWidth cfg = cfg.carWidth / 3 := rfl
theorem carArea_def (cfg : TrafficGeometry) : carArea cfg = cfg.carLength * cfg.carWidth := rfl
theorem motoArea_def (cfg : TrafficGeometry) :
    motoArea cfg = cfg.motoLength * motoWidth cfg := rfl

/-- Positivity of the car footprint area $a_c > 0$. -/
theorem carArea_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) : 0 < carArea cfg :=
  mul_pos h.carLength_pos h.carWidth_pos

/-- Positivity of the motorcycle footprint area $a_m > 0$. -/
theorem motoArea_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) : 0 < motoArea cfg :=
  mul_pos h.motoLength_pos (div_pos h.carWidth_pos (by norm_num))

/-- Motorcycle footprint area is strictly smaller than car footprint area whenever
$l_m < 3 l_c$ (in particular on `tableOneGeometry`, where $a_m = 0.96 < 6.4 = a_c$). -/
theorem motoArea_lt_carArea {cfg : TrafficGeometry} (hw : 0 < cfg.carWidth)
    (hl : cfg.motoLength < 3 * cfg.carLength) : motoArea cfg < carArea cfg := by
  rw [motoArea_def, motoWidth_def, carArea_def]
  have h1 : cfg.motoLength * (cfg.carWidth / 3) < (3 * cfg.carLength) * (cfg.carWidth / 3) :=
    mul_lt_mul_of_pos_right hl (div_pos hw (by norm_num))
  linarith

/-- Motorcycle density $\rho_m = \delta \rho$. -/
def motoDensity (cfg : TrafficGeometry) (ρ : ℝ) : ℝ := cfg.motoProp * ρ

/-- Car density $\rho_c = (1 - \delta) \rho$. -/
def carDensity (cfg : TrafficGeometry) (ρ : ℝ) : ℝ := (1 - cfg.motoProp) * ρ

theorem motoDensity_def (cfg : TrafficGeometry) (ρ : ℝ) :
    motoDensity cfg ρ = cfg.motoProp * ρ := rfl

theorem carDensity_def (cfg : TrafficGeometry) (ρ : ℝ) :
    carDensity cfg ρ = (1 - cfg.motoProp) * ρ := rfl

/-- Total density decomposition $\rho_m + \rho_c = \rho$. -/
@[simp, grind =]
theorem motoDensity_add_carDensity (cfg : TrafficGeometry) (ρ : ℝ) :
    motoDensity cfg ρ + carDensity cfg ρ = ρ := by
  rw [motoDensity_def, carDensity_def]; ring

/-- Mutual density identity $\rho_m = \frac{\delta \rho_c}{1 - \delta}$. -/
theorem motoDensity_eq_ratio_carDensity {cfg : TrafficGeometry} (h1 : cfg.motoProp ≠ 1) (ρ : ℝ) :
    motoDensity cfg ρ = cfg.motoProp * carDensity cfg ρ / (1 - cfg.motoProp) := by
  have hsub : 1 - cfg.motoProp ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [motoDensity_def, carDensity_def]
  field_simp [hsub]

/-- Mutual density identity $\rho_c = \frac{\rho_m (1 - \delta)}{\delta}$. -/
theorem carDensity_eq_ratio_motoDensity {cfg : TrafficGeometry} (h0 : cfg.motoProp ≠ 0) (ρ : ℝ) :
    carDensity cfg ρ = motoDensity cfg ρ * (1 - cfg.motoProp) / cfg.motoProp := by
  rw [motoDensity_def, carDensity_def]
  field_simp [h0]

/-- Area occupancy $AO = \frac{\rho_c a_c + \rho_m a_m}{W}$. -/
noncomputable def areaOccupancy (cfg : TrafficGeometry) (ρm ρc : ℝ) : ℝ :=
  (ρc * carArea cfg + ρm * motoArea cfg) / cfg.roadWidth

theorem areaOccupancy_def (cfg : TrafficGeometry) (ρm ρc : ℝ) :
    areaOccupancy cfg ρm ρc = (ρc * carArea cfg + ρm * motoArea cfg) / cfg.roadWidth := rfl

/-- Area occupancy expressed in total density $\rho$ and proportion $\delta$:
$AO = \frac{(1 - \delta) \rho a_c + \delta \rho a_m}{W}$. -/
theorem areaOccupancy_proportional (cfg : TrafficGeometry) (ρ : ℝ) :
    areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) =
      ((1 - cfg.motoProp) * ρ * carArea cfg + cfg.motoProp * ρ * motoArea cfg) /
        cfg.roadWidth := rfl

/-- Car proportional area-occupancy factor
$\psi_c = \frac{w_c}{W(1 - \delta)}\bigl((1 - \delta) l_c + \frac{1}{3} \delta l_m\bigr)$. -/
noncomputable def psiCar (cfg : TrafficGeometry) : ℝ :=
  cfg.carWidth / (cfg.roadWidth * (1 - cfg.motoProp)) *
    ((1 - cfg.motoProp) * cfg.carLength + (1 / 3 : ℝ) * cfg.motoProp * cfg.motoLength)

/-- Motorcycle proportional area-occupancy factor
$\psi_m = \frac{w_c \bigl(l_c (1 - \delta) + \frac{1}{3} \delta l_m\bigr)}{W \delta}$. -/
noncomputable def psiMoto (cfg : TrafficGeometry) : ℝ :=
  cfg.carWidth *
      (cfg.carLength * (1 - cfg.motoProp) + (1 / 3 : ℝ) * cfg.motoProp * cfg.motoLength) /
    (cfg.roadWidth * cfg.motoProp)

theorem psiCar_def (cfg : TrafficGeometry) :
    psiCar cfg = cfg.carWidth / (cfg.roadWidth * (1 - cfg.motoProp)) *
      ((1 - cfg.motoProp) * cfg.carLength + (1 / 3 : ℝ) * cfg.motoProp * cfg.motoLength) := rfl

theorem psiMoto_def (cfg : TrafficGeometry) :
    psiMoto cfg = cfg.carWidth *
      (cfg.carLength * (1 - cfg.motoProp) + (1 / 3 : ℝ) * cfg.motoProp * cfg.motoLength) /
      (cfg.roadWidth * cfg.motoProp) := rfl

/-- Positivity of $\psi_c$ for every physically admissible configuration. -/
theorem psiCar_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) : 0 < psiCar cfg := by
  rw [psiCar_def]
  have hw := h.roadWidth_pos
  have hcw := h.carWidth_pos
  have hcl := h.carLength_pos
  have hml := h.motoLength_pos
  have hd := h.motoProp_pos
  have hd1 := h.one_sub_motoProp_pos
  positivity

/-- Positivity of $\psi_m$ for every physically admissible configuration. -/
theorem psiMoto_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) : 0 < psiMoto cfg := by
  rw [psiMoto_def]
  have hw := h.roadWidth_pos
  have hcw := h.carWidth_pos
  have hcl := h.carLength_pos
  have hml := h.motoLength_pos
  have hd := h.motoProp_pos
  have hd1 := h.one_sub_motoProp_pos
  positivity

/-- Area occupancy factored through car density: $AO = \rho_c \psi_c$. -/
theorem areaOccupancy_eq_carDensity_mul_psiCar {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    (ρ : ℝ) :
    areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) = carDensity cfg ρ * psiCar cfg := by
  have hW := h.roadWidth_ne_zero
  have hd1 := h.one_sub_motoProp_ne_zero
  rw [areaOccupancy_def, carDensity_def, motoDensity_def, carArea_def, motoArea_def,
    motoWidth_def, psiCar_def]
  field_simp [hW, hd1]

/-- Area occupancy factored through motorcycle density: $AO = \rho_m \psi_m$. -/
theorem areaOccupancy_eq_motoDensity_mul_psiMoto {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    (ρ : ℝ) :
    areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) =
      motoDensity cfg ρ * psiMoto cfg := by
  have hW := h.roadWidth_ne_zero
  have hd0 := h.motoProp_ne_zero
  rw [areaOccupancy_def, carDensity_def, motoDensity_def, carArea_def, motoArea_def,
    motoWidth_def, psiMoto_def]
  field_simp [hW, hd0]

/-- Equivalence of the two proportional representations: $\rho_c \psi_c = \rho_m \psi_m$. -/
theorem carDensity_mul_psiCar_eq_motoDensity_mul_psiMoto {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (ρ : ℝ) :
    carDensity cfg ρ * psiCar cfg = motoDensity cfg ρ * psiMoto cfg :=
  (areaOccupancy_eq_carDensity_mul_psiCar h ρ).symm.trans
    (areaOccupancy_eq_motoDensity_mul_psiMoto h ρ)

/-- Exact values of $\psi_c$ and $\psi_m$ on `tableOneGeometry` at $\delta = 20\%$ ($1/5$). -/
theorem psi_tableOne_fifth :
    psiCar (tableOneGeometry (1 / 5)) = 83 / 150 ∧
      psiMoto (tableOneGeometry (1 / 5)) = 166 / 75 := by
  rw [psiCar_def, psiMoto_def, tableOneGeometry_def]
  dsimp only
  norm_num

/-- Exact values of $\psi_c$ and $\psi_m$ on `tableOneGeometry` at $\delta = 90\%$ ($9/10$). -/
theorem psi_tableOne_nine_tenths :
    psiCar (tableOneGeometry (9 / 10)) = 94 / 75 ∧
      psiMoto (tableOneGeometry (9 / 10)) = 94 / 675 := by
  rw [psiCar_def, psiMoto_def, tableOneGeometry_def]
  dsimp only
  norm_num

/-! ### 3. Anticipation Pressure Laws -/

/-- Motorcycle anticipation pressure $p_m(\rho_m) = (\psi_m \rho_m)^{\gamma_m}$. -/
noncomputable def motoPressure (cfg : TrafficGeometry) (ρm : ℝ) : ℝ :=
  (psiMoto cfg * ρm) ^ cfg.gammaMoto

/-- Car anticipation pressure $p_c(\rho_c) = (\psi_c \rho_c)^{\gamma_c}$. -/
noncomputable def carPressure (cfg : TrafficGeometry) (ρc : ℝ) : ℝ :=
  (psiCar cfg * ρc) ^ cfg.gammaCar

/-- Derivative $p_m'(\rho_m) = \gamma_m \psi_m^{\gamma_m} \rho_m^{\gamma_m - 1}$. -/
noncomputable def motoPressureDeriv (cfg : TrafficGeometry) (ρm : ℝ) : ℝ :=
  cfg.gammaMoto * psiMoto cfg ^ cfg.gammaMoto * ρm ^ (cfg.gammaMoto - 1)

/-- Derivative $p_c'(\rho_c) = \gamma_c \psi_c^{\gamma_c} \rho_c^{\gamma_c - 1}$. -/
noncomputable def carPressureDeriv (cfg : TrafficGeometry) (ρc : ℝ) : ℝ :=
  cfg.gammaCar * psiCar cfg ^ cfg.gammaCar * ρc ^ (cfg.gammaCar - 1)

theorem motoPressure_def (cfg : TrafficGeometry) (ρm : ℝ) :
    motoPressure cfg ρm = (psiMoto cfg * ρm) ^ cfg.gammaMoto := rfl

theorem carPressure_def (cfg : TrafficGeometry) (ρc : ℝ) :
    carPressure cfg ρc = (psiCar cfg * ρc) ^ cfg.gammaCar := rfl

theorem motoPressureDeriv_def (cfg : TrafficGeometry) (ρm : ℝ) :
    motoPressureDeriv cfg ρm =
      cfg.gammaMoto * psiMoto cfg ^ cfg.gammaMoto * ρm ^ (cfg.gammaMoto - 1) := rfl

theorem carPressureDeriv_def (cfg : TrafficGeometry) (ρc : ℝ) :
    carPressureDeriv cfg ρc =
      cfg.gammaCar * psiCar cfg ^ cfg.gammaCar * ρc ^ (cfg.gammaCar - 1) := rfl

/-- Positivity of $p_m(\rho_m)$ for $\rho_m > 0$ and physically admissible parameters. -/
theorem motoPressure_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρm : ℝ} (hρ : 0 < ρm) :
    0 < motoPressure cfg ρm :=
  Real.rpow_pos_of_pos (mul_pos (psiMoto_pos h) hρ) _

/-- Positivity of $p_c(\rho_c)$ for $\rho_c > 0$ and physically admissible parameters. -/
theorem carPressure_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρc : ℝ} (hρ : 0 < ρc) :
    0 < carPressure cfg ρc :=
  Real.rpow_pos_of_pos (mul_pos (psiCar_pos h) hρ) _

/-- Positivity of $p_m'(\rho_m)$ for $\rho_m > 0$ and physically admissible parameters. -/
theorem motoPressureDeriv_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρm : ℝ}
    (hρ : 0 < ρm) : 0 < motoPressureDeriv cfg ρm := by
  rw [motoPressureDeriv_def]
  exact mul_pos (mul_pos h.gammaMoto_pos (Real.rpow_pos_of_pos (psiMoto_pos h) _))
    (Real.rpow_pos_of_pos hρ _)

/-- Positivity of $p_c'(\rho_c)$ for $\rho_c > 0$ and physically admissible parameters. -/
theorem carPressureDeriv_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρc : ℝ}
    (hρ : 0 < ρc) : 0 < carPressureDeriv cfg ρc := by
  rw [carPressureDeriv_def]
  exact mul_pos (mul_pos h.gammaCar_pos (Real.rpow_pos_of_pos (psiCar_pos h) _))
    (Real.rpow_pos_of_pos hρ _)

/-- Multiplicative splitting $p_m(\rho_m) = \psi_m^{\gamma_m} \rho_m^{\gamma_m}$ for
$\rho_m \ge 0$. -/
theorem motoPressure_eq_mul_rpow {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρm : ℝ}
    (hρ : 0 ≤ ρm) :
    motoPressure cfg ρm = psiMoto cfg ^ cfg.gammaMoto * ρm ^ cfg.gammaMoto := by
  rw [motoPressure_def, Real.mul_rpow (psiMoto_pos h).le hρ]

/-- Multiplicative splitting $p_c(\rho_c) = \psi_c^{\gamma_c} \rho_c^{\gamma_c}$ for
$\rho_c \ge 0$. -/
theorem carPressure_eq_mul_rpow {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρc : ℝ}
    (hρ : 0 ≤ ρc) :
    carPressure cfg ρc = psiCar cfg ^ cfg.gammaCar * ρc ^ cfg.gammaCar := by
  rw [carPressure_def, Real.mul_rpow (psiCar_pos h).le hρ]

/-- Exact derivative $\rho_m \cdot p_m'(\rho_m) = \gamma_m p_m(\rho_m)$ for $\rho_m > 0$. -/
theorem motoPressureDeriv_eq_gamma_mul_div {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρm : ℝ}
    (hρ : 0 < ρm) :
    motoPressureDeriv cfg ρm = cfg.gammaMoto * motoPressure cfg ρm / ρm := by
  rw [motoPressureDeriv_def, motoPressure_eq_mul_rpow h hρ.le]
  have hpow : ρm ^ (cfg.gammaMoto - 1) = ρm ^ cfg.gammaMoto / ρm := by
    rw [Real.rpow_sub hρ, Real.rpow_one]
  rw [hpow]
  ring

/-- Exact derivative $\rho_c \cdot p_c'(\rho_c) = \gamma_c p_c(\rho_c)$ for $\rho_c > 0$. -/
theorem carPressureDeriv_eq_gamma_mul_div {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρc : ℝ}
    (hρ : 0 < ρc) :
    carPressureDeriv cfg ρc = cfg.gammaCar * carPressure cfg ρc / ρc := by
  rw [carPressureDeriv_def, carPressure_eq_mul_rpow h hρ.le]
  have hpow : ρc ^ (cfg.gammaCar - 1) = ρc ^ cfg.gammaCar / ρc := by
    rw [Real.rpow_sub hρ, Real.rpow_one]
  rw [hpow]
  ring

/-- Exact `HasDerivAt` for `motoPressure cfg` at every $\rho_m > 0$. -/
theorem hasDerivAt_motoPressure {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρm : ℝ}
    (hρ : 0 < ρm) :
    HasDerivAt (motoPressure cfg) (motoPressureDeriv cfg ρm) ρm := by
  have hψ := psiMoto_pos h
  have hlin : HasDerivAt (fun r : ℝ ↦ psiMoto cfg * r) (psiMoto cfg) ρm := by
    simpa using (hasDerivAt_id' ρm).const_mul (psiMoto cfg)
  have hrpow := hlin.rpow_const (p := cfg.gammaMoto) (Or.inl (mul_pos hψ hρ).ne')
  refine hrpow.congr_deriv ?_
  rw [motoPressureDeriv_def]
  have hsub : (psiMoto cfg * ρm) ^ (cfg.gammaMoto - 1) =
      (psiMoto cfg) ^ (cfg.gammaMoto - 1) * ρm ^ (cfg.gammaMoto - 1) :=
    Real.mul_rpow hψ.le hρ.le
  rw [hsub]
  have hψpow : psiMoto cfg ^ cfg.gammaMoto = psiMoto cfg * psiMoto cfg ^ (cfg.gammaMoto - 1) := by
    calc psiMoto cfg ^ cfg.gammaMoto
        = psiMoto cfg ^ (1 + (cfg.gammaMoto - 1)) := by congr 1; ring
      _ = psiMoto cfg ^ (1 : ℝ) * psiMoto cfg ^ (cfg.gammaMoto - 1) := Real.rpow_add hψ _ _
      _ = psiMoto cfg * psiMoto cfg ^ (cfg.gammaMoto - 1) := by rw [Real.rpow_one]
  rw [hψpow]
  ring

/-- Exact `HasDerivAt` for `carPressure cfg` at every $\rho_c > 0$. -/
theorem hasDerivAt_carPressure {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρc : ℝ}
    (hρ : 0 < ρc) :
    HasDerivAt (carPressure cfg) (carPressureDeriv cfg ρc) ρc := by
  have hψ := psiCar_pos h
  have hlin : HasDerivAt (fun r : ℝ ↦ psiCar cfg * r) (psiCar cfg) ρc := by
    simpa using (hasDerivAt_id' ρc).const_mul (psiCar cfg)
  have hrpow := hlin.rpow_const (p := cfg.gammaCar) (Or.inl (mul_pos hψ hρ).ne')
  refine hrpow.congr_deriv ?_
  rw [carPressureDeriv_def]
  have hsub : (psiCar cfg * ρc) ^ (cfg.gammaCar - 1) =
      (psiCar cfg) ^ (cfg.gammaCar - 1) * ρc ^ (cfg.gammaCar - 1) :=
    Real.mul_rpow hψ.le hρ.le
  rw [hsub]
  have hψpow : psiCar cfg ^ cfg.gammaCar = psiCar cfg * psiCar cfg ^ (cfg.gammaCar - 1) := by
    calc psiCar cfg ^ cfg.gammaCar
        = psiCar cfg ^ (1 + (cfg.gammaCar - 1)) := by congr 1; ring
      _ = psiCar cfg ^ (1 : ℝ) * psiCar cfg ^ (cfg.gammaCar - 1) := Real.rpow_add hψ _ _
      _ = psiCar cfg * psiCar cfg ^ (cfg.gammaCar - 1) := by rw [Real.rpow_one]
  rw [hψpow]
  ring

end Papers.arxiv_2306_00692
