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

public import Papers.arxiv_2306_00692.ModelFormulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Equilibrium Velocity and Area-Occupancy Derivatives

Formalization of the modified Greenshields equilibrium velocity formulation and area-occupancy
derivatives (first part of the equilibrium velocity analysis) from Nanyondo Josephine and Henry
Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities*
(`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Modified Greenshields equilibrium velocities** (`greenshieldsSpeed`, `motoEqSpeed`,
   `carEqSpeed`): piecewise linear cutoff velocity $v_{i\max}(1 - AO / AO_i^{\max})$ for
   $AO \le AO_i^{\max}$ and $0$ above jam occupancy, with nonnegativity, strict positivity below
   jam occupancy, upper bound, vanishing characterization, and antitonicity.
2. **Proportional-density and total-density formulations**: `psiMoto_eq_area`, `psiCar_eq_area`,
   `motoEqSpeed_eq_of_le`, `carEqSpeed_eq_of_le`, simulation-parameter specializations with
   $AO_m^{\max} = 0.85$ and $AO_c^{\max} = 0.74$, and total-density equilibrium velocities
   `motoEqSpeedTotal` and `carEqSpeedTotal`.
3. **Area-occupancy derivatives**: `motoEqSpeedAODeriv`, `carEqSpeedAODeriv`, exact `HasDerivAt`
   on $AO < AO_i^{\max}$ and `HasDerivWithinAt` on `Set.Iic`, and strict negativity under
   `TrafficGeometry.IsPhysical`.

## Main declarations

- `Papers.arxiv_2306_00692.greenshieldsSpeed`, `Papers.arxiv_2306_00692.motoEqSpeed`,
  `Papers.arxiv_2306_00692.carEqSpeed`.
- `Papers.arxiv_2306_00692.motoEqSpeed_eq_of_le`,
  `Papers.arxiv_2306_00692.carEqSpeed_eq_of_le`,
  `Papers.arxiv_2306_00692.motoEqSpeed_tableOne_eq_of_le`,
  `Papers.arxiv_2306_00692.carEqSpeed_tableOne_eq_of_le`.
- `Papers.arxiv_2306_00692.motoEqSpeedTotal`, `Papers.arxiv_2306_00692.carEqSpeedTotal`.
- `Papers.arxiv_2306_00692.motoEqSpeedAODeriv`, `Papers.arxiv_2306_00692.carEqSpeedAODeriv`,
  `Papers.arxiv_2306_00692.hasDerivAt_motoEqSpeed_of_lt`,
  `Papers.arxiv_2306_00692.hasDerivAt_carEqSpeed_of_lt`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 3 and Table
  `\label{ParameterValues}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

/-! ### 1. Modified Greenshields Equilibrium Velocities -/

/-- Modified Greenshields equilibrium speed $v_e(AO) = v_{\max}(1 - AO / AO^{\max})$ for
$AO \le AO^{\max}$ and $0$ otherwise. -/
noncomputable def greenshieldsSpeed (vMax maxAO ao : ℝ) : ℝ :=
  if ao ≤ maxAO then vMax * (1 - ao / maxAO) else 0

/-- Motorcycle equilibrium velocity $v_m^e(AO)$ with maximum speed $v_{m\max}$ and jam occupancy
$AO_m^{\max}$. -/
noncomputable def motoEqSpeed (cfg : TrafficGeometry) (ao : ℝ) : ℝ :=
  greenshieldsSpeed cfg.maxSpeedMoto cfg.maxAOMoto ao

/-- Car equilibrium velocity $v_c^e(AO)$ with maximum speed $v_{c\max}$ and jam occupancy
$AO_c^{\max}$. -/
noncomputable def carEqSpeed (cfg : TrafficGeometry) (ao : ℝ) : ℝ :=
  greenshieldsSpeed cfg.maxSpeedCar cfg.maxAOCar ao

theorem greenshieldsSpeed_def (vMax maxAO ao : ℝ) :
    greenshieldsSpeed vMax maxAO ao = if ao ≤ maxAO then vMax * (1 - ao / maxAO) else 0 := rfl

theorem motoEqSpeed_def (cfg : TrafficGeometry) (ao : ℝ) :
    motoEqSpeed cfg ao = greenshieldsSpeed cfg.maxSpeedMoto cfg.maxAOMoto ao := rfl

theorem carEqSpeed_def (cfg : TrafficGeometry) (ao : ℝ) :
    carEqSpeed cfg ao = greenshieldsSpeed cfg.maxSpeedCar cfg.maxAOCar ao := rfl

/-- Evaluation of `greenshieldsSpeed` below or at `maxAO`. -/
theorem greenshieldsSpeed_eq_of_le {vMax maxAO ao : ℝ} (h : ao ≤ maxAO) :
    greenshieldsSpeed vMax maxAO ao = vMax * (1 - ao / maxAO) := by
  rw [greenshieldsSpeed_def]
  simp [h]

/-- Evaluation of `greenshieldsSpeed` strictly above `maxAO`. -/
@[simp, grind =]
theorem greenshieldsSpeed_eq_zero_of_gt {vMax maxAO ao : ℝ} (h : maxAO < ao) :
    greenshieldsSpeed vMax maxAO ao = 0 := by
  rw [greenshieldsSpeed_def]
  simp [not_le_of_gt h]

/-- Value of `greenshieldsSpeed` at zero area occupancy when `0 < maxAO`. -/
@[simp, grind =]
theorem greenshieldsSpeed_zero (vMax : ℝ) {maxAO : ℝ} (hmax : 0 < maxAO) :
    greenshieldsSpeed vMax maxAO 0 = vMax := by
  rw [greenshieldsSpeed_eq_of_le hmax.le]
  simp

/-- Vanishing of `greenshieldsSpeed` at `ao = maxAO` when `maxAO ≠ 0`. -/
@[simp, grind =]
theorem greenshieldsSpeed_self (vMax : ℝ) {maxAO : ℝ} (hmax : maxAO ≠ 0) :
    greenshieldsSpeed vMax maxAO maxAO = 0 := by
  rw [greenshieldsSpeed_eq_of_le le_rfl, div_self hmax]
  ring

/-- Nonnegativity of `greenshieldsSpeed` for `0 ≤ vMax` and `0 < maxAO`. -/
theorem greenshieldsSpeed_nonneg {vMax maxAO ao : ℝ} (hv : 0 ≤ vMax) (hmax : 0 < maxAO) :
    0 ≤ greenshieldsSpeed vMax maxAO ao := by
  by_cases h : ao ≤ maxAO
  · rw [greenshieldsSpeed_eq_of_le h]
    have hdiv : ao / maxAO ≤ 1 := (div_le_one hmax).mpr h
    exact mul_nonneg hv (sub_nonneg.mpr hdiv)
  · rw [greenshieldsSpeed_eq_zero_of_gt (lt_of_not_ge h)]

/-- Strict positivity of `greenshieldsSpeed` when `0 < vMax`, `0 < maxAO`, and `ao < maxAO`. -/
theorem greenshieldsSpeed_pos {vMax maxAO ao : ℝ} (hv : 0 < vMax) (hmax : 0 < maxAO)
    (hao : ao < maxAO) : 0 < greenshieldsSpeed vMax maxAO ao := by
  rw [greenshieldsSpeed_eq_of_le hao.le]
  have hdiv : ao / maxAO < 1 := (div_lt_one hmax).mpr hao
  exact mul_pos hv (sub_pos.mpr hdiv)

/-- Upper bound `greenshieldsSpeed vMax maxAO ao ≤ vMax` on nonnegative occupancy `0 ≤ ao`. -/
theorem greenshieldsSpeed_le_max {vMax maxAO ao : ℝ} (hv : 0 ≤ vMax) (hmax : 0 < maxAO)
    (hao : 0 ≤ ao) : greenshieldsSpeed vMax maxAO ao ≤ vMax := by
  by_cases h : ao ≤ maxAO
  · rw [greenshieldsSpeed_eq_of_le h]
    have hdiv : 0 ≤ ao / maxAO := div_nonneg hao hmax.le
    calc vMax * (1 - ao / maxAO)
        ≤ vMax * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 hdiv) hv
      _ = vMax := mul_one vMax
  · rw [greenshieldsSpeed_eq_zero_of_gt (lt_of_not_ge h)]
    exact hv

/-- Vanishing characterization `greenshieldsSpeed vMax maxAO ao = 0 ↔ maxAO ≤ ao`. -/
theorem greenshieldsSpeed_eq_zero_iff {vMax maxAO ao : ℝ} (hv : 0 < vMax) (hmax : 0 < maxAO) :
    greenshieldsSpeed vMax maxAO ao = 0 ↔ maxAO ≤ ao := by
  constructor
  · intro hzero
    by_contra hlt
    exact (greenshieldsSpeed_pos hv hmax (lt_of_not_ge hlt)).ne' hzero
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact greenshieldsSpeed_self vMax hmax.ne'
    · exact greenshieldsSpeed_eq_zero_of_gt hgt

/-- Antitonicity of `greenshieldsSpeed` in area occupancy for `0 ≤ vMax` and `0 < maxAO`. -/
theorem greenshieldsSpeed_antitone {vMax maxAO ao₁ ao₂ : ℝ} (hv : 0 ≤ vMax) (hmax : 0 < maxAO)
    (hle : ao₁ ≤ ao₂) :
    greenshieldsSpeed vMax maxAO ao₂ ≤ greenshieldsSpeed vMax maxAO ao₁ := by
  by_cases h₂ : ao₂ ≤ maxAO
  · have h₁ : ao₁ ≤ maxAO := hle.trans h₂
    rw [greenshieldsSpeed_eq_of_le h₁, greenshieldsSpeed_eq_of_le h₂]
    have hdiv : ao₁ / maxAO ≤ ao₂ / maxAO := div_le_div_of_nonneg_right hle hmax.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) hv
  · rw [greenshieldsSpeed_eq_zero_of_gt (lt_of_not_ge h₂)]
    exact greenshieldsSpeed_nonneg hv hmax

theorem motoEqSpeed_of_le {cfg : TrafficGeometry} {ao : ℝ} (h : ao ≤ cfg.maxAOMoto) :
    motoEqSpeed cfg ao = cfg.maxSpeedMoto * (1 - ao / cfg.maxAOMoto) :=
  greenshieldsSpeed_eq_of_le h

theorem carEqSpeed_of_le {cfg : TrafficGeometry} {ao : ℝ} (h : ao ≤ cfg.maxAOCar) :
    carEqSpeed cfg ao = cfg.maxSpeedCar * (1 - ao / cfg.maxAOCar) :=
  greenshieldsSpeed_eq_of_le h

@[simp, grind =]
theorem motoEqSpeed_eq_zero_of_gt {cfg : TrafficGeometry} {ao : ℝ} (h : cfg.maxAOMoto < ao) :
    motoEqSpeed cfg ao = 0 :=
  greenshieldsSpeed_eq_zero_of_gt h

@[simp, grind =]
theorem carEqSpeed_eq_zero_of_gt {cfg : TrafficGeometry} {ao : ℝ} (h : cfg.maxAOCar < ao) :
    carEqSpeed cfg ao = 0 :=
  greenshieldsSpeed_eq_zero_of_gt h

@[grind =]
theorem motoEqSpeed_zero {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    motoEqSpeed cfg 0 = cfg.maxSpeedMoto :=
  greenshieldsSpeed_zero cfg.maxSpeedMoto h.maxAOMoto_pos

@[grind =]
theorem carEqSpeed_zero {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    carEqSpeed cfg 0 = cfg.maxSpeedCar :=
  greenshieldsSpeed_zero cfg.maxSpeedCar h.maxAOCar_pos

@[grind =]
theorem motoEqSpeed_maxAOMoto {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    motoEqSpeed cfg cfg.maxAOMoto = 0 :=
  greenshieldsSpeed_self cfg.maxSpeedMoto h.maxAOMoto_pos.ne'

@[grind =]
theorem carEqSpeed_maxAOCar {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    carEqSpeed cfg cfg.maxAOCar = 0 :=
  greenshieldsSpeed_self cfg.maxSpeedCar h.maxAOCar_pos.ne'

/-- Nonnegativity of motorcycle equilibrium speed for physical parameters. -/
theorem motoEqSpeed_nonneg {cfg : TrafficGeometry} (h : cfg.IsPhysical) (ao : ℝ) :
    0 ≤ motoEqSpeed cfg ao :=
  greenshieldsSpeed_nonneg h.maxSpeedMoto_pos.le h.maxAOMoto_pos

/-- Nonnegativity of car equilibrium speed for physical parameters. -/
theorem carEqSpeed_nonneg {cfg : TrafficGeometry} (h : cfg.IsPhysical) (ao : ℝ) :
    0 ≤ carEqSpeed cfg ao :=
  greenshieldsSpeed_nonneg h.maxSpeedCar_pos.le h.maxAOCar_pos

/-- Strict positivity of motorcycle equilibrium speed when `ao < cfg.maxAOMoto`. -/
theorem motoEqSpeed_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ao : ℝ}
    (hao : ao < cfg.maxAOMoto) : 0 < motoEqSpeed cfg ao :=
  greenshieldsSpeed_pos h.maxSpeedMoto_pos h.maxAOMoto_pos hao

/-- Strict positivity of car equilibrium speed when `ao < cfg.maxAOCar`. -/
theorem carEqSpeed_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ao : ℝ}
    (hao : ao < cfg.maxAOCar) : 0 < carEqSpeed cfg ao :=
  greenshieldsSpeed_pos h.maxSpeedCar_pos h.maxAOCar_pos hao

/-- Upper bound `motoEqSpeed cfg ao ≤ cfg.maxSpeedMoto` for `0 ≤ ao`. -/
theorem motoEqSpeed_le_max {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ao : ℝ} (hao : 0 ≤ ao) :
    motoEqSpeed cfg ao ≤ cfg.maxSpeedMoto :=
  greenshieldsSpeed_le_max h.maxSpeedMoto_pos.le h.maxAOMoto_pos hao

/-- Upper bound `carEqSpeed cfg ao ≤ cfg.maxSpeedCar` for `0 ≤ ao`. -/
theorem carEqSpeed_le_max {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ao : ℝ} (hao : 0 ≤ ao) :
    carEqSpeed cfg ao ≤ cfg.maxSpeedCar :=
  greenshieldsSpeed_le_max h.maxSpeedCar_pos.le h.maxAOCar_pos hao

/-- Vanishing characterization `motoEqSpeed cfg ao = 0 ↔ cfg.maxAOMoto ≤ ao`. -/
theorem motoEqSpeed_eq_zero_iff {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ao : ℝ} :
    motoEqSpeed cfg ao = 0 ↔ cfg.maxAOMoto ≤ ao :=
  greenshieldsSpeed_eq_zero_iff h.maxSpeedMoto_pos h.maxAOMoto_pos

/-- Vanishing characterization `carEqSpeed cfg ao = 0 ↔ cfg.maxAOCar ≤ ao`. -/
theorem carEqSpeed_eq_zero_iff {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ao : ℝ} :
    carEqSpeed cfg ao = 0 ↔ cfg.maxAOCar ≤ ao :=
  greenshieldsSpeed_eq_zero_iff h.maxSpeedCar_pos h.maxAOCar_pos

/-- Antitonicity of `motoEqSpeed` in area occupancy for physically admissible parameters. -/
theorem motoEqSpeed_antitone {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ao₁ ao₂ : ℝ}
    (hle : ao₁ ≤ ao₂) : motoEqSpeed cfg ao₂ ≤ motoEqSpeed cfg ao₁ :=
  greenshieldsSpeed_antitone h.maxSpeedMoto_pos.le h.maxAOMoto_pos hle

/-- Antitonicity of `carEqSpeed` in area occupancy for physically admissible parameters. -/
theorem carEqSpeed_antitone {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ao₁ ao₂ : ℝ}
    (hle : ao₁ ≤ ao₂) : carEqSpeed cfg ao₂ ≤ carEqSpeed cfg ao₁ :=
  greenshieldsSpeed_antitone h.maxSpeedCar_pos.le h.maxAOCar_pos hle

/-! ### 2. Proportional-Density and Total-Density Formulations -/

/-- Expression of $\psi_m$ in terms of footprint areas $a_c, a_m$, road width $W$, and $\delta$. -/
theorem psiMoto_eq_area (cfg : TrafficGeometry) :
    psiMoto cfg =
      (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
        (cfg.roadWidth * cfg.motoProp) := by
  rw [psiMoto_def, carArea_def, motoArea_def, motoWidth_def]
  ring

/-- Expression of $\psi_c$ in terms of footprint areas $a_c, a_m$, road width $W$, and
$1 - \delta$. -/
theorem psiCar_eq_area (cfg : TrafficGeometry) :
    psiCar cfg =
      (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
        (cfg.roadWidth * (1 - cfg.motoProp)) := by
  rw [psiCar_def, carArea_def, motoArea_def, motoWidth_def]
  ring

/-- Motorcycle equilibrium velocity expressed in proportional motorcycle density $\rho_m$ below
jam occupancy. -/
theorem motoEqSpeed_eq_of_le {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρm : ℝ}
    (hρ : psiMoto cfg * ρm ≤ cfg.maxAOMoto) :
    motoEqSpeed cfg (psiMoto cfg * ρm) =
      cfg.maxSpeedMoto *
        (1 - ρm * (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
          (cfg.maxAOMoto * cfg.roadWidth * cfg.motoProp)) := by
  rw [motoEqSpeed_of_le hρ, psiMoto_eq_area]
  have hW := h.roadWidth_ne_zero
  have hd := h.motoProp_ne_zero
  have hmax := h.maxAOMoto_pos.ne'
  field_simp [hW, hd, hmax]

/-- Car equilibrium velocity expressed in proportional car density $\rho_c$ below jam
occupancy. -/
theorem carEqSpeed_eq_of_le {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρc : ℝ}
    (hρ : psiCar cfg * ρc ≤ cfg.maxAOCar) :
    carEqSpeed cfg (psiCar cfg * ρc) =
      cfg.maxSpeedCar *
        (1 - ρc * (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
          (cfg.maxAOCar * cfg.roadWidth * (1 - cfg.motoProp))) := by
  rw [carEqSpeed_of_le hρ, psiCar_eq_area]
  have hW := h.roadWidth_ne_zero
  have hd1 := h.one_sub_motoProp_ne_zero
  have hmax := h.maxAOCar_pos.ne'
  field_simp [hW, hd1, hmax]

/-- Specialization of `motoEqSpeed_eq_of_le` to `tableOneGeometry` with $AO_m^{\max} = 0.85$. -/
theorem motoEqSpeed_tableOne_eq_of_le {δ ρm : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hρ : psiMoto (tableOneGeometry δ) * ρm ≤ 0.85) :
    motoEqSpeed (tableOneGeometry δ) (psiMoto (tableOneGeometry δ) * ρm) =
      (tableOneGeometry δ).maxSpeedMoto *
        (1 - ρm *
            (carArea (tableOneGeometry δ) * (1 - δ) + δ * motoArea (tableOneGeometry δ)) /
          (0.85 * (tableOneGeometry δ).roadWidth * δ)) := by
  have hphys := isPhysical_tableOneGeometry_of_mem_Ioo h0 h1
  have hmax : (tableOneGeometry δ).maxAOMoto = 0.85 := by rw [tableOneGeometry_def]
  have hprop : (tableOneGeometry δ).motoProp = δ := by rw [tableOneGeometry_def]
  have hρ' : psiMoto (tableOneGeometry δ) * ρm ≤ (tableOneGeometry δ).maxAOMoto := by
    rwa [hmax]
  simpa [hmax, hprop] using motoEqSpeed_eq_of_le hphys hρ'

/-- Specialization of `carEqSpeed_eq_of_le` to `tableOneGeometry` with $AO_c^{\max} = 0.74$. -/
theorem carEqSpeed_tableOne_eq_of_le {δ ρc : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hρ : psiCar (tableOneGeometry δ) * ρc ≤ 0.74) :
    carEqSpeed (tableOneGeometry δ) (psiCar (tableOneGeometry δ) * ρc) =
      (tableOneGeometry δ).maxSpeedCar *
        (1 - ρc *
            (carArea (tableOneGeometry δ) * (1 - δ) + δ * motoArea (tableOneGeometry δ)) /
          (0.74 * (tableOneGeometry δ).roadWidth * (1 - δ))) := by
  have hphys := isPhysical_tableOneGeometry_of_mem_Ioo h0 h1
  have hmax : (tableOneGeometry δ).maxAOCar = 0.74 := by rw [tableOneGeometry_def]
  have hprop : (tableOneGeometry δ).motoProp = δ := by rw [tableOneGeometry_def]
  have hρ' : psiCar (tableOneGeometry δ) * ρc ≤ (tableOneGeometry δ).maxAOCar := by
    rwa [hmax]
  simpa [hmax, hprop] using carEqSpeed_eq_of_le hphys hρ'

/-- Motorcycle equilibrium velocity evaluated as a function of total traffic density $\rho$. -/
noncomputable def motoEqSpeedTotal (cfg : TrafficGeometry) (ρ : ℝ) : ℝ :=
  motoEqSpeed cfg (areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ))

/-- Car equilibrium velocity evaluated as a function of total traffic density $\rho$. -/
noncomputable def carEqSpeedTotal (cfg : TrafficGeometry) (ρ : ℝ) : ℝ :=
  carEqSpeed cfg (areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ))

theorem motoEqSpeedTotal_def (cfg : TrafficGeometry) (ρ : ℝ) :
    motoEqSpeedTotal cfg ρ =
      motoEqSpeed cfg (areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ)) := rfl

theorem carEqSpeedTotal_def (cfg : TrafficGeometry) (ρ : ℝ) :
    carEqSpeedTotal cfg ρ =
      carEqSpeed cfg (areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ)) := rfl

/-- Equivalence between `motoEqSpeedTotal` and `motoEqSpeed cfg (psiMoto cfg * motoDensity cfg ρ)`
for physical configurations. -/
theorem motoEqSpeedTotal_eq_psiMoto {cfg : TrafficGeometry} (h : cfg.IsPhysical) (ρ : ℝ) :
    motoEqSpeedTotal cfg ρ = motoEqSpeed cfg (psiMoto cfg * motoDensity cfg ρ) := by
  rw [motoEqSpeedTotal_def, areaOccupancy_eq_motoDensity_mul_psiMoto h ρ, mul_comm]

/-- Equivalence between `carEqSpeedTotal` and `carEqSpeed cfg (psiCar cfg * carDensity cfg ρ)`
for physical configurations. -/
theorem carEqSpeedTotal_eq_psiCar {cfg : TrafficGeometry} (h : cfg.IsPhysical) (ρ : ℝ) :
    carEqSpeedTotal cfg ρ = carEqSpeed cfg (psiCar cfg * carDensity cfg ρ) := by
  rw [carEqSpeedTotal_def, areaOccupancy_eq_carDensity_mul_psiCar h ρ, mul_comm]

/-- Closed-form expression for `motoEqSpeedTotal` below motorcycle jam occupancy. -/
theorem motoEqSpeedTotal_eq_of_le {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ}
    (hρ : areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) ≤ cfg.maxAOMoto) :
    motoEqSpeedTotal cfg ρ =
      cfg.maxSpeedMoto *
        (1 - (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) * ρ /
          (cfg.maxAOMoto * cfg.roadWidth)) := by
  rw [motoEqSpeedTotal_def, motoEqSpeed_of_le hρ, areaOccupancy_proportional]
  have hW := h.roadWidth_ne_zero
  have hmax := h.maxAOMoto_pos.ne'
  field_simp [hW, hmax]

/-- Closed-form expression for `carEqSpeedTotal` below car jam occupancy. -/
theorem carEqSpeedTotal_eq_of_le {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ}
    (hρ : areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) ≤ cfg.maxAOCar) :
    carEqSpeedTotal cfg ρ =
      cfg.maxSpeedCar *
        (1 - (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) * ρ /
          (cfg.maxAOCar * cfg.roadWidth)) := by
  rw [carEqSpeedTotal_def, carEqSpeed_of_le hρ, areaOccupancy_proportional]
  have hW := h.roadWidth_ne_zero
  have hmax := h.maxAOCar_pos.ne'
  field_simp [hW, hmax]

@[simp, grind =]
theorem motoEqSpeedTotal_eq_zero_of_gt {cfg : TrafficGeometry} {ρ : ℝ}
    (h : cfg.maxAOMoto < areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ)) :
    motoEqSpeedTotal cfg ρ = 0 := by
  rw [motoEqSpeedTotal_def, motoEqSpeed_eq_zero_of_gt h]

@[simp, grind =]
theorem carEqSpeedTotal_eq_zero_of_gt {cfg : TrafficGeometry} {ρ : ℝ}
    (h : cfg.maxAOCar < areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ)) :
    carEqSpeedTotal cfg ρ = 0 := by
  rw [carEqSpeedTotal_def, carEqSpeed_eq_zero_of_gt h]

@[grind =]
theorem motoEqSpeedTotal_zero {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    motoEqSpeedTotal cfg 0 = cfg.maxSpeedMoto := by
  rw [motoEqSpeedTotal_def, areaOccupancy_proportional]
  simp [motoEqSpeed_zero h]

@[grind =]
theorem carEqSpeedTotal_zero {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    carEqSpeedTotal cfg 0 = cfg.maxSpeedCar := by
  rw [carEqSpeedTotal_def, areaOccupancy_proportional]
  simp [carEqSpeed_zero h]

/-- Nonnegativity of `motoEqSpeedTotal` for physical parameters. -/
theorem motoEqSpeedTotal_nonneg {cfg : TrafficGeometry} (h : cfg.IsPhysical) (ρ : ℝ) :
    0 ≤ motoEqSpeedTotal cfg ρ :=
  motoEqSpeed_nonneg h _

/-- Nonnegativity of `carEqSpeedTotal` for physical parameters. -/
theorem carEqSpeedTotal_nonneg {cfg : TrafficGeometry} (h : cfg.IsPhysical) (ρ : ℝ) :
    0 ≤ carEqSpeedTotal cfg ρ :=
  carEqSpeed_nonneg h _

/-- Strict positivity of `motoEqSpeedTotal` below motorcycle jam occupancy. -/
theorem motoEqSpeedTotal_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ}
    (hρ : areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) < cfg.maxAOMoto) :
    0 < motoEqSpeedTotal cfg ρ :=
  motoEqSpeed_pos h hρ

/-- Strict positivity of `carEqSpeedTotal` below car jam occupancy. -/
theorem carEqSpeedTotal_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ}
    (hρ : areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) < cfg.maxAOCar) :
    0 < carEqSpeedTotal cfg ρ :=
  carEqSpeed_pos h hρ

/-- Upper bound `motoEqSpeedTotal cfg ρ ≤ cfg.maxSpeedMoto` for `0 ≤ ρ`. -/
theorem motoEqSpeedTotal_le_max {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : motoEqSpeedTotal cfg ρ ≤ cfg.maxSpeedMoto := by
  rw [motoEqSpeedTotal_def]
  refine motoEqSpeed_le_max h ?_
  rw [areaOccupancy_proportional]
  have h1 := h.one_sub_motoProp_pos.le
  have hd := h.motoProp_pos.le
  have hc := (carArea_pos h).le
  have hm := (motoArea_pos h).le
  have hW := h.roadWidth_pos.le
  positivity

/-- Upper bound `carEqSpeedTotal cfg ρ ≤ cfg.maxSpeedCar` for `0 ≤ ρ`. -/
theorem carEqSpeedTotal_le_max {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : carEqSpeedTotal cfg ρ ≤ cfg.maxSpeedCar := by
  rw [carEqSpeedTotal_def]
  refine carEqSpeed_le_max h ?_
  rw [areaOccupancy_proportional]
  have h1 := h.one_sub_motoProp_pos.le
  have hd := h.motoProp_pos.le
  have hc := (carArea_pos h).le
  have hm := (motoArea_pos h).le
  have hW := h.roadWidth_pos.le
  positivity

/-! ### 3. Derivatives with respect to Area Occupancy -/

/-- Derivative of motorcycle equilibrium speed with respect to area occupancy:
$-v_{m\max} / AO_m^{\max}$. -/
noncomputable def motoEqSpeedAODeriv (cfg : TrafficGeometry) : ℝ :=
  -cfg.maxSpeedMoto / cfg.maxAOMoto

/-- Derivative of car equilibrium speed with respect to area occupancy:
$-v_{c\max} / AO_c^{\max}$. -/
noncomputable def carEqSpeedAODeriv (cfg : TrafficGeometry) : ℝ :=
  -cfg.maxSpeedCar / cfg.maxAOCar

theorem motoEqSpeedAODeriv_def (cfg : TrafficGeometry) :
    motoEqSpeedAODeriv cfg = -cfg.maxSpeedMoto / cfg.maxAOMoto := rfl

theorem carEqSpeedAODeriv_def (cfg : TrafficGeometry) :
    carEqSpeedAODeriv cfg = -cfg.maxSpeedCar / cfg.maxAOCar := rfl

private lemma hasDerivAt_greenshields_affine (vMax maxAO ao : ℝ) :
    HasDerivAt (fun x : ℝ ↦ vMax * (1 - x / maxAO)) (-vMax / maxAO) ao := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / maxAO) (0 - 1 / maxAO) ao :=
    (hasDerivAt_const ao 1).sub ((hasDerivAt_id' ao).div_const maxAO)
  refine (hlin.const_mul vMax).congr_deriv ?_
  ring

/-- Exact `HasDerivAt` for `greenshieldsSpeed vMax maxAO` on the open region `ao < maxAO`. -/
theorem hasDerivAt_greenshieldsSpeed_of_lt {vMax maxAO ao : ℝ} (hao : ao < maxAO) :
    HasDerivAt (greenshieldsSpeed vMax maxAO) (-vMax / maxAO) ao := by
  have hev : (fun x ↦ greenshieldsSpeed vMax maxAO x) =ᶠ[nhds ao]
      (fun x ↦ vMax * (1 - x / maxAO)) := by
    filter_upwards [isOpen_Iio.mem_nhds hao] with x hx
    exact greenshieldsSpeed_eq_of_le (le_of_lt hx)
  exact (hasDerivAt_greenshields_affine vMax maxAO ao).congr_of_eventuallyEq hev

/-- Exact `HasDerivWithinAt` for `greenshieldsSpeed vMax maxAO` on `Set.Iic maxAO`. -/
theorem hasDerivWithinAt_greenshieldsSpeed_Iic {vMax maxAO ao : ℝ} (hao : ao ≤ maxAO) :
    HasDerivWithinAt (greenshieldsSpeed vMax maxAO) (-vMax / maxAO) (Set.Iic maxAO) ao := by
  refine (hasDerivAt_greenshields_affine vMax maxAO ao).hasDerivWithinAt.congr ?_ ?_
  · intro x hx
    exact greenshieldsSpeed_eq_of_le hx
  · exact greenshieldsSpeed_eq_of_le hao

/-- Exact `HasDerivAt` for `motoEqSpeed cfg` on `ao < cfg.maxAOMoto`. -/
theorem hasDerivAt_motoEqSpeed_of_lt (cfg : TrafficGeometry) {ao : ℝ} (hao : ao < cfg.maxAOMoto) :
    HasDerivAt (motoEqSpeed cfg) (motoEqSpeedAODeriv cfg) ao := by
  have hfun : motoEqSpeed cfg = greenshieldsSpeed cfg.maxSpeedMoto cfg.maxAOMoto :=
    funext (motoEqSpeed_def cfg)
  rw [hfun, motoEqSpeedAODeriv_def]
  exact hasDerivAt_greenshieldsSpeed_of_lt hao

/-- Exact `HasDerivAt` for `carEqSpeed cfg` on `ao < cfg.maxAOCar`. -/
theorem hasDerivAt_carEqSpeed_of_lt (cfg : TrafficGeometry) {ao : ℝ} (hao : ao < cfg.maxAOCar) :
    HasDerivAt (carEqSpeed cfg) (carEqSpeedAODeriv cfg) ao := by
  have hfun : carEqSpeed cfg = greenshieldsSpeed cfg.maxSpeedCar cfg.maxAOCar :=
    funext (carEqSpeed_def cfg)
  rw [hfun, carEqSpeedAODeriv_def]
  exact hasDerivAt_greenshieldsSpeed_of_lt hao

/-- Exact `HasDerivWithinAt` for `motoEqSpeed cfg` on `Set.Iic cfg.maxAOMoto`. -/
theorem hasDerivWithinAt_motoEqSpeed_Iic (cfg : TrafficGeometry) {ao : ℝ}
    (hao : ao ≤ cfg.maxAOMoto) :
    HasDerivWithinAt (motoEqSpeed cfg) (motoEqSpeedAODeriv cfg) (Set.Iic cfg.maxAOMoto) ao := by
  have hfun : motoEqSpeed cfg = greenshieldsSpeed cfg.maxSpeedMoto cfg.maxAOMoto :=
    funext (motoEqSpeed_def cfg)
  rw [hfun, motoEqSpeedAODeriv_def]
  exact hasDerivWithinAt_greenshieldsSpeed_Iic hao

/-- Exact `HasDerivWithinAt` for `carEqSpeed cfg` on `Set.Iic cfg.maxAOCar`. -/
theorem hasDerivWithinAt_carEqSpeed_Iic (cfg : TrafficGeometry) {ao : ℝ}
    (hao : ao ≤ cfg.maxAOCar) :
    HasDerivWithinAt (carEqSpeed cfg) (carEqSpeedAODeriv cfg) (Set.Iic cfg.maxAOCar) ao := by
  have hfun : carEqSpeed cfg = greenshieldsSpeed cfg.maxSpeedCar cfg.maxAOCar :=
    funext (carEqSpeed_def cfg)
  rw [hfun, carEqSpeedAODeriv_def]
  exact hasDerivWithinAt_greenshieldsSpeed_Iic hao

/-- Strict negativity of `motoEqSpeedAODeriv` for every physically admissible configuration. -/
theorem motoEqSpeedAODeriv_neg {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    motoEqSpeedAODeriv cfg < 0 := by
  rw [motoEqSpeedAODeriv_def]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h.maxSpeedMoto_pos) h.maxAOMoto_pos

/-- Strict negativity of `carEqSpeedAODeriv` for every physically admissible configuration. -/
theorem carEqSpeedAODeriv_neg {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    carEqSpeedAODeriv cfg < 0 := by
  rw [carEqSpeedAODeriv_def]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h.maxSpeedCar_pos) h.maxAOCar_pos

end Papers.arxiv_2306_00692
