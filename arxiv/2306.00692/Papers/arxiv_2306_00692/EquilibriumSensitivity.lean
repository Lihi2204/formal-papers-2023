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

public import Papers.arxiv_2306_00692.EquilibriumVelocity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Equilibrium Velocity Sensitivity and Proportional-Density Derivatives

Formalization of the proportional-density and total-density derivative analysis in Section 3 and
Table `\label{ParameterValues}` of Nanyondo Josephine and Henry Kasumba, *Analysis of
Heterogeneous Vehicular Traffic: Using Proportional Densities* (`arXiv:2306.00692v1`,
`Manu1ArXivSubmission.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Motorcycle-proportion variation (`cfgWithMotoProp`)**: functional update of $\delta$ holding
   all geometric, kinematic, and relaxation parameters fixed, preserving `carArea`, `motoArea`,
   and `TrafficGeometry.IsPhysical` on $\delta \in (0, 1)$.
2. **Motorcycle-proportion derivatives and statement discrepancy**:
   exact derivatives `motoEqSpeedPropDeriv` and `carEqSpeedPropDeriv` with `HasDerivAt` and sign
   theorems, together with `paperClaimedCarEqSpeedPropDeriv` and counterexamples showing that
   `\label{dvecdRho2}` omits $AO_c^{\max} = 0.74$ from the denominator.
3. **Total-density derivatives**:
   `motoEqSpeedTotalDeriv` and `carEqSpeedTotalDeriv`, exact `HasDerivAt` below jam occupancy,
   strict negativity under `TrafficGeometry.IsPhysical`, and Table `\label{ParameterValues}`
   specializations.

## Main declarations

- `Papers.arxiv_2306_00692.cfgWithMotoProp`,
  `Papers.arxiv_2306_00692.isPhysical_cfgWithMotoProp`.
- `Papers.arxiv_2306_00692.motoEqSpeedPropDeriv`,
  `Papers.arxiv_2306_00692.hasDerivAt_motoEqSpeed_withMotoProp`,
  `Papers.arxiv_2306_00692.motoEqSpeedPropDeriv_pos`,
  `Papers.arxiv_2306_00692.motoEqSpeedPropDeriv_tableOne`.
- `Papers.arxiv_2306_00692.carEqSpeedPropDeriv`,
  `Papers.arxiv_2306_00692.hasDerivAt_carEqSpeed_withMotoProp`,
  `Papers.arxiv_2306_00692.carEqSpeedPropDeriv_neg`,
  `Papers.arxiv_2306_00692.carEqSpeedPropDeriv_tableOne`.
- `Papers.arxiv_2306_00692.paperClaimedCarEqSpeedPropDeriv`,
  `Papers.arxiv_2306_00692.carEqSpeedPropDeriv_ne_paperClaimed`,
  `Papers.arxiv_2306_00692.not_hasDerivAt_carEqSpeed_paperClaimed_tableOne`.
- `Papers.arxiv_2306_00692.motoEqSpeedTotalDeriv`,
  `Papers.arxiv_2306_00692.carEqSpeedTotalDeriv`,
  `Papers.arxiv_2306_00692.hasDerivAt_motoEqSpeedTotal`,
  `Papers.arxiv_2306_00692.hasDerivAt_carEqSpeedTotal`,
  `Papers.arxiv_2306_00692.motoEqSpeedTotalDeriv_neg`,
  `Papers.arxiv_2306_00692.carEqSpeedTotalDeriv_neg`,
  `Papers.arxiv_2306_00692.motoEqSpeedTotalDeriv_tableOne`,
  `Papers.arxiv_2306_00692.carEqSpeedTotalDeriv_tableOne`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 3 and Table
  `\label{ParameterValues}`.

## Formalization Notes

- **Statement discrepancy (`\label{dvecdRho2}`, line 298)**: differentiating
  `\label{vceExpressedFormRhoc2}` with respect to the motorcycle proportion $\delta$ at fixed car
  density $\rho_c$ yields $-\frac{a_m \rho_c v_{c\max}}{AO_c^{\max} W (1 - \delta)^2}$
  (`carEqSpeedPropDeriv`, with $AO_c^{\max} = 0.74$ in Table `\label{ParameterValues}`), whereas
  `\label{dvecdRho2}` prints $-\frac{a_m \rho_c v_{c\max}}{W (1 - \delta)^2}$
  (`paperClaimedCarEqSpeedPropDeriv`), omitting $AO_c^{\max}$ from the denominator. Whenever
  `cfg.IsPhysical`, `ρc ≠ 0`, and `cfg.maxAOCar ≠ 1`, the two expressions differ
  (`carEqSpeedPropDeriv_ne_paperClaimed`), and `not_hasDerivAt_carEqSpeed_paperClaimed_tableOne`
  refutes `\label{dvecdRho2}` on `tableOneGeometry (1 / 5)` at $\delta = 1 / 5$ and $\rho_c = 1$.
- **Minor cross-reference typo**: line 300 writes `(\ref{dvemdRho2})` in place of
  `(\ref{dvecdRho2})` when concluding that car equilibrium speed decreases as $\delta$ increases.
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

/-! ### 1. Motorcycle-Proportion Update API -/

/-- Update the motorcycle proportion $\delta$ of a `TrafficGeometry` while keeping all geometric,
kinematic, and relaxation parameters fixed. -/
def cfgWithMotoProp (cfg : TrafficGeometry) (δ : ℝ) : TrafficGeometry :=
  { cfg with motoProp := δ }

section CfgWithMotoPropAPI

variable (cfg : TrafficGeometry) (δ : ℝ)

theorem cfgWithMotoProp_def :
    cfgWithMotoProp cfg δ = { cfg with motoProp := δ } := rfl

@[simp, grind =]
theorem cfgWithMotoProp_roadWidth : (cfgWithMotoProp cfg δ).roadWidth = cfg.roadWidth := rfl

@[simp, grind =]
theorem cfgWithMotoProp_carWidth : (cfgWithMotoProp cfg δ).carWidth = cfg.carWidth := rfl

@[simp, grind =]
theorem cfgWithMotoProp_carLength : (cfgWithMotoProp cfg δ).carLength = cfg.carLength := rfl

@[simp, grind =]
theorem cfgWithMotoProp_motoLength : (cfgWithMotoProp cfg δ).motoLength = cfg.motoLength := rfl

@[simp, grind =]
theorem cfgWithMotoProp_motoProp : (cfgWithMotoProp cfg δ).motoProp = δ := rfl

@[simp, grind =]
theorem cfgWithMotoProp_maxSpeedMoto :
    (cfgWithMotoProp cfg δ).maxSpeedMoto = cfg.maxSpeedMoto := rfl

@[simp, grind =]
theorem cfgWithMotoProp_maxSpeedCar :
    (cfgWithMotoProp cfg δ).maxSpeedCar = cfg.maxSpeedCar := rfl

@[simp, grind =]
theorem cfgWithMotoProp_maxAOMoto : (cfgWithMotoProp cfg δ).maxAOMoto = cfg.maxAOMoto := rfl

@[simp, grind =]
theorem cfgWithMotoProp_maxAOCar : (cfgWithMotoProp cfg δ).maxAOCar = cfg.maxAOCar := rfl

@[simp, grind =]
theorem cfgWithMotoProp_tauMoto : (cfgWithMotoProp cfg δ).tauMoto = cfg.tauMoto := rfl

@[simp, grind =]
theorem cfgWithMotoProp_tauCar : (cfgWithMotoProp cfg δ).tauCar = cfg.tauCar := rfl

@[simp, grind =]
theorem cfgWithMotoProp_gammaMoto : (cfgWithMotoProp cfg δ).gammaMoto = cfg.gammaMoto := rfl

@[simp, grind =]
theorem cfgWithMotoProp_gammaCar : (cfgWithMotoProp cfg δ).gammaCar = cfg.gammaCar := rfl

@[simp, grind =]
theorem carArea_cfgWithMotoProp : carArea (cfgWithMotoProp cfg δ) = carArea cfg := by
  rw [carArea_def, carArea_def, cfgWithMotoProp_carLength, cfgWithMotoProp_carWidth]

@[simp, grind =]
theorem motoArea_cfgWithMotoProp : motoArea (cfgWithMotoProp cfg δ) = motoArea cfg := by
  rw [motoArea_def, motoWidth_def, motoArea_def, motoWidth_def,
    cfgWithMotoProp_motoLength, cfgWithMotoProp_carWidth]

@[simp, grind =]
theorem cfgWithMotoProp_tableOneGeometry (δ₀ δ : ℝ) :
    cfgWithMotoProp (tableOneGeometry δ₀) δ = tableOneGeometry δ := by
  rw [cfgWithMotoProp_def, tableOneGeometry_def, tableOneGeometry_def]

end CfgWithMotoPropAPI

/-- Physical admissibility of `cfgWithMotoProp cfg δ` for $\delta \in (0, 1)$. -/
theorem isPhysical_cfgWithMotoProp {cfg : TrafficGeometry} (h : cfg.IsPhysical) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ < 1) : (cfgWithMotoProp cfg δ).IsPhysical := by
  rw [TrafficGeometry.isPhysical_iff]
  exact ⟨h.roadWidth_pos, h.carWidth_pos, h.carLength_pos, h.motoLength_pos, h0, h1,
    h.maxSpeedMoto_pos, h.maxSpeedCar_pos, h.maxAOMoto_pos, h.maxAOCar_pos, h.tauMoto_pos,
    h.tauCar_pos, h.gammaMoto_pos, h.gammaCar_pos⟩

/-! ### 2. Derivatives with respect to Motorcycle Proportion $\delta$ and Statement Discrepancy -/

/-- Exact derivative of motorcycle equilibrium speed with respect to $\delta$ at fixed $\rho_m$:
$\frac{\rho_m a_c v_{m\max}}{AO_m^{\max} W \delta^2}$. -/
noncomputable def motoEqSpeedPropDeriv (cfg : TrafficGeometry) (ρm : ℝ) : ℝ :=
  ρm * carArea cfg * cfg.maxSpeedMoto / (cfg.maxAOMoto * cfg.roadWidth * cfg.motoProp ^ 2)

theorem motoEqSpeedPropDeriv_def (cfg : TrafficGeometry) (ρm : ℝ) :
    motoEqSpeedPropDeriv cfg ρm =
      ρm * carArea cfg * cfg.maxSpeedMoto /
        (cfg.maxAOMoto * cfg.roadWidth * cfg.motoProp ^ 2) := rfl

/-- Exact `HasDerivAt` for `motoEqSpeed` with respect to motorcycle proportion $\delta \in (0, 1)$
at fixed motorcycle density $\rho_m$. -/
theorem hasDerivAt_motoEqSpeed_withMotoProp {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    (ρm : ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hao : psiMoto (cfgWithMotoProp cfg δ) * ρm < cfg.maxAOMoto) :
    HasDerivAt
      (fun d ↦ motoEqSpeed (cfgWithMotoProp cfg d) (psiMoto (cfgWithMotoProp cfg d) * ρm))
      (motoEqSpeedPropDeriv (cfgWithMotoProp cfg δ) ρm) δ := by
  have hcont_psi : ContinuousAt (fun d ↦ psiMoto (cfgWithMotoProp cfg d) * ρm) δ := by
    have hnum : ContinuousAt
        (fun d ↦ cfg.carWidth *
          (cfg.carLength * (1 - d) + (1 / 3 : ℝ) * d * cfg.motoLength)) δ :=
      continuousAt_const.fun_mul
        ((continuousAt_const.fun_mul (continuousAt_const.fun_sub continuousAt_id)).fun_add
          ((continuousAt_const.fun_mul continuousAt_id).fun_mul continuousAt_const))
    have hden : ContinuousAt (fun d ↦ cfg.roadWidth * d) δ :=
      continuousAt_const.fun_mul continuousAt_id
    have hpsi : ContinuousAt (fun d ↦ psiMoto (cfgWithMotoProp cfg d)) δ := by
      simpa only [psiMoto_def, cfgWithMotoProp_carWidth, cfgWithMotoProp_carLength,
        cfgWithMotoProp_motoProp, cfgWithMotoProp_motoLength, cfgWithMotoProp_roadWidth,
        Pi.div_def] using hnum.div hden (mul_ne_zero h.roadWidth_ne_zero h0.ne')
    exact hpsi.fun_mul continuousAt_const
  have hev_ao : ∀ᶠ d in nhds δ, psiMoto (cfgWithMotoProp cfg d) * ρm < cfg.maxAOMoto :=
    hcont_psi.eventually (isOpen_Iio.mem_nhds hao)
  have hev_eq :
      (fun d ↦ motoEqSpeed (cfgWithMotoProp cfg d) (psiMoto (cfgWithMotoProp cfg d) * ρm))
        =ᶠ[nhds δ]
      (fun d ↦ cfg.maxSpeedMoto *
        (1 - ρm * (carArea cfg * d⁻¹ - carArea cfg + motoArea cfg) /
          (cfg.maxAOMoto * cfg.roadWidth))) := by
    filter_upwards [isOpen_Ioi.mem_nhds h0, isOpen_Iio.mem_nhds h1, hev_ao] with d hd0 hd1 hdao
    have hdphys : (cfgWithMotoProp cfg d).IsPhysical := isPhysical_cfgWithMotoProp h hd0 hd1
    have hle : psiMoto (cfgWithMotoProp cfg d) * ρm ≤ (cfgWithMotoProp cfg d).maxAOMoto := by
      rw [cfgWithMotoProp_maxAOMoto]
      exact hdao.le
    rw [motoEqSpeed_eq_of_le hdphys hle]
    simp only [cfgWithMotoProp_maxSpeedMoto, carArea_cfgWithMotoProp, cfgWithMotoProp_motoProp,
      motoArea_cfgWithMotoProp, cfgWithMotoProp_maxAOMoto, cfgWithMotoProp_roadWidth]
    have hdne : d ≠ 0 := hd0.ne'
    have hW : cfg.roadWidth ≠ 0 := h.roadWidth_ne_zero
    have hmax : cfg.maxAOMoto ≠ 0 := h.maxAOMoto_pos.ne'
    field_simp [hdne, hW, hmax]
  have hinv : HasDerivAt (fun d : ℝ ↦ d⁻¹) (-(δ ^ 2)⁻¹) δ := hasDerivAt_inv h0.ne'
  have hinner : HasDerivAt (fun d : ℝ ↦ carArea cfg * d⁻¹ - carArea cfg + motoArea cfg)
      (carArea cfg * -(δ ^ 2)⁻¹) δ := by
    simpa using ((hinv.const_mul (carArea cfg)).sub_const (carArea cfg)).add_const (motoArea cfg)
  have hfrac : HasDerivAt
      (fun d ↦ 1 - ρm * (carArea cfg * d⁻¹ - carArea cfg + motoArea cfg) /
        (cfg.maxAOMoto * cfg.roadWidth))
      (0 - ρm * (carArea cfg * -(δ ^ 2)⁻¹) / (cfg.maxAOMoto * cfg.roadWidth)) δ :=
    (hasDerivAt_const δ 1).fun_sub
      ((hinner.const_mul ρm).div_const (cfg.maxAOMoto * cfg.roadWidth))
  refine (hfrac.const_mul cfg.maxSpeedMoto).congr_of_eventuallyEq hev_eq |>.congr_deriv ?_
  rw [motoEqSpeedPropDeriv_def]
  simp only [carArea_cfgWithMotoProp, cfgWithMotoProp_maxSpeedMoto, cfgWithMotoProp_maxAOMoto,
    cfgWithMotoProp_roadWidth, cfgWithMotoProp_motoProp]
  have hδne : δ ≠ 0 := h0.ne'
  have hW : cfg.roadWidth ≠ 0 := h.roadWidth_ne_zero
  have hmax : cfg.maxAOMoto ≠ 0 := h.maxAOMoto_pos.ne'
  field_simp [hδne, hW, hmax]
  ring

/-- Strict positivity of `motoEqSpeedPropDeriv` when `0 < ρm` and `cfg.IsPhysical`. -/
theorem motoEqSpeedPropDeriv_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρm : ℝ}
    (hρ : 0 < ρm) : 0 < motoEqSpeedPropDeriv cfg ρm := by
  rw [motoEqSpeedPropDeriv_def]
  have hc := carArea_pos h
  have hv := h.maxSpeedMoto_pos
  have hmax := h.maxAOMoto_pos
  have hW := h.roadWidth_pos
  have hd := h.motoProp_pos
  positivity

/-- Specialization of `motoEqSpeedPropDeriv` to `tableOneGeometry` with $AO_m^{\max} = 0.85$. -/
theorem motoEqSpeedPropDeriv_tableOne (δ ρm : ℝ) :
    motoEqSpeedPropDeriv (tableOneGeometry δ) ρm =
      ρm * carArea (tableOneGeometry δ) * (tableOneGeometry δ).maxSpeedMoto /
        (0.85 * δ ^ 2 * (tableOneGeometry δ).roadWidth) := by
  rw [motoEqSpeedPropDeriv_def, tableOneGeometry_maxAOMoto, tableOneGeometry_motoProp]
  ring

/-- Exact derivative of car equilibrium speed with respect to $\delta$ at fixed $\rho_c$:
$-\frac{a_m \rho_c v_{c\max}}{AO_c^{\max} W (1 - \delta)^2}$. -/
noncomputable def carEqSpeedPropDeriv (cfg : TrafficGeometry) (ρc : ℝ) : ℝ :=
  -(motoArea cfg * ρc * cfg.maxSpeedCar) / (cfg.maxAOCar * cfg.roadWidth * (1 - cfg.motoProp) ^ 2)

theorem carEqSpeedPropDeriv_def (cfg : TrafficGeometry) (ρc : ℝ) :
    carEqSpeedPropDeriv cfg ρc =
      -(motoArea cfg * ρc * cfg.maxSpeedCar) /
        (cfg.maxAOCar * cfg.roadWidth * (1 - cfg.motoProp) ^ 2) := rfl

/-- Exact `HasDerivAt` for `carEqSpeed` with respect to motorcycle proportion $\delta \in (0, 1)$
at fixed car density $\rho_c$. -/
theorem hasDerivAt_carEqSpeed_withMotoProp {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    (ρc : ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hao : psiCar (cfgWithMotoProp cfg δ) * ρc < cfg.maxAOCar) :
    HasDerivAt
      (fun d ↦ carEqSpeed (cfgWithMotoProp cfg d) (psiCar (cfgWithMotoProp cfg d) * ρc))
      (carEqSpeedPropDeriv (cfgWithMotoProp cfg δ) ρc) δ := by
  have hδ1 : 1 - δ ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hcont_psi : ContinuousAt (fun d ↦ psiCar (cfgWithMotoProp cfg d) * ρc) δ := by
    have hnum : ContinuousAt
        (fun d ↦ (1 - d) * cfg.carLength + (1 / 3 : ℝ) * d * cfg.motoLength) δ :=
      ((continuousAt_const.fun_sub continuousAt_id).fun_mul continuousAt_const).fun_add
        ((continuousAt_const.fun_mul continuousAt_id).fun_mul continuousAt_const)
    have hden : ContinuousAt (fun d ↦ cfg.roadWidth * (1 - d)) δ :=
      continuousAt_const.fun_mul (continuousAt_const.fun_sub continuousAt_id)
    have hfrac : ContinuousAt (fun d ↦ cfg.carWidth / (cfg.roadWidth * (1 - d))) δ := by
      simpa only [Pi.div_def] using
        continuousAt_const.div hden (mul_ne_zero h.roadWidth_ne_zero hδ1)
    have hpsi : ContinuousAt (fun d ↦ psiCar (cfgWithMotoProp cfg d)) δ := by
      simp only [psiCar_def, cfgWithMotoProp_carWidth, cfgWithMotoProp_carLength,
        cfgWithMotoProp_motoProp, cfgWithMotoProp_motoLength, cfgWithMotoProp_roadWidth]
      exact hfrac.fun_mul hnum
    exact hpsi.fun_mul continuousAt_const
  have hev_ao : ∀ᶠ d in nhds δ, psiCar (cfgWithMotoProp cfg d) * ρc < cfg.maxAOCar :=
    hcont_psi.eventually (isOpen_Iio.mem_nhds hao)
  have hev_eq :
      (fun d ↦ carEqSpeed (cfgWithMotoProp cfg d) (psiCar (cfgWithMotoProp cfg d) * ρc))
        =ᶠ[nhds δ]
      (fun d ↦ cfg.maxSpeedCar *
        (1 - ρc * (carArea cfg - motoArea cfg + motoArea cfg * (1 - d)⁻¹) /
          (cfg.maxAOCar * cfg.roadWidth))) := by
    filter_upwards [isOpen_Ioi.mem_nhds h0, isOpen_Iio.mem_nhds h1, hev_ao] with d hd0 hd1 hdao
    have hdphys : (cfgWithMotoProp cfg d).IsPhysical := isPhysical_cfgWithMotoProp h hd0 hd1
    have hle : psiCar (cfgWithMotoProp cfg d) * ρc ≤ (cfgWithMotoProp cfg d).maxAOCar := by
      rw [cfgWithMotoProp_maxAOCar]
      exact hdao.le
    rw [carEqSpeed_eq_of_le hdphys hle]
    simp only [cfgWithMotoProp_maxSpeedCar, carArea_cfgWithMotoProp, cfgWithMotoProp_motoProp,
      motoArea_cfgWithMotoProp, cfgWithMotoProp_maxAOCar, cfgWithMotoProp_roadWidth]
    have hd1ne : 1 - d ≠ 0 := sub_ne_zero.mpr hd1.ne'
    have hW : cfg.roadWidth ≠ 0 := h.roadWidth_ne_zero
    have hmax : cfg.maxAOCar ≠ 0 := h.maxAOCar_pos.ne'
    field_simp [hd1ne, hW, hmax]
    ring
  have hsub : HasDerivAt (fun d : ℝ ↦ 1 - d) (-1) δ := by
    simpa using (hasDerivAt_const δ 1).fun_sub (hasDerivAt_id' δ)
  have hinv : HasDerivAt (fun d : ℝ ↦ (1 - d)⁻¹) (-(-1) / (1 - δ) ^ 2) δ := hsub.inv hδ1
  have hinner :
      HasDerivAt (fun d : ℝ ↦ carArea cfg - motoArea cfg + motoArea cfg * (1 - d)⁻¹)
        (motoArea cfg * (-(-1) / (1 - δ) ^ 2)) δ := by
    simpa using
      (hasDerivAt_const δ (carArea cfg - motoArea cfg)).fun_add (hinv.const_mul (motoArea cfg))
  have hfrac : HasDerivAt
      (fun d ↦ 1 - ρc * (carArea cfg - motoArea cfg + motoArea cfg * (1 - d)⁻¹) /
        (cfg.maxAOCar * cfg.roadWidth))
      (0 - ρc * (motoArea cfg * (-(-1) / (1 - δ) ^ 2)) / (cfg.maxAOCar * cfg.roadWidth)) δ :=
    (hasDerivAt_const δ 1).fun_sub
      ((hinner.const_mul ρc).div_const (cfg.maxAOCar * cfg.roadWidth))
  refine (hfrac.const_mul cfg.maxSpeedCar).congr_of_eventuallyEq hev_eq |>.congr_deriv ?_
  rw [carEqSpeedPropDeriv_def]
  simp only [motoArea_cfgWithMotoProp, cfgWithMotoProp_maxSpeedCar, cfgWithMotoProp_maxAOCar,
    cfgWithMotoProp_roadWidth, cfgWithMotoProp_motoProp]
  have hW : cfg.roadWidth ≠ 0 := h.roadWidth_ne_zero
  have hmax : cfg.maxAOCar ≠ 0 := h.maxAOCar_pos.ne'
  field_simp [hδ1, hW, hmax]
  ring

/-- Strict negativity of `carEqSpeedPropDeriv` when `0 < ρc` and `cfg.IsPhysical`. -/
theorem carEqSpeedPropDeriv_neg {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρc : ℝ}
    (hρ : 0 < ρc) : carEqSpeedPropDeriv cfg ρc < 0 := by
  rw [carEqSpeedPropDeriv_def]
  have hm := motoArea_pos h
  have hv := h.maxSpeedCar_pos
  have hmax := h.maxAOCar_pos
  have hW := h.roadWidth_pos
  have hd1 := h.one_sub_motoProp_pos
  have hnum : 0 < motoArea cfg * ρc * cfg.maxSpeedCar := mul_pos (mul_pos hm hρ) hv
  have hden : 0 < cfg.maxAOCar * cfg.roadWidth * (1 - cfg.motoProp) ^ 2 :=
    mul_pos (mul_pos hmax hW) (sq_pos_of_pos hd1)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- Specialization of `carEqSpeedPropDeriv` to `tableOneGeometry` with $AO_c^{\max} = 0.74$. -/
theorem carEqSpeedPropDeriv_tableOne (δ ρc : ℝ) :
    carEqSpeedPropDeriv (tableOneGeometry δ) ρc =
      -(motoArea (tableOneGeometry δ) * ρc * (tableOneGeometry δ).maxSpeedCar) /
        (0.74 * (tableOneGeometry δ).roadWidth * (1 - δ) ^ 2) := by
  rw [carEqSpeedPropDeriv_def, tableOneGeometry_maxAOCar, tableOneGeometry_motoProp]

/-- Printed car equilibrium speed derivative with respect to $\delta$ at fixed $\rho_c$,
$-\frac{a_m \rho_c v_{c\max}}{W (1 - \delta)^2}$, which omits $AO_c^{\max}$ from the
denominator. -/
noncomputable def paperClaimedCarEqSpeedPropDeriv (cfg : TrafficGeometry) (ρc : ℝ) : ℝ :=
  -(motoArea cfg * ρc * cfg.maxSpeedCar) / (cfg.roadWidth * (1 - cfg.motoProp) ^ 2)

theorem paperClaimedCarEqSpeedPropDeriv_def (cfg : TrafficGeometry) (ρc : ℝ) :
    paperClaimedCarEqSpeedPropDeriv cfg ρc =
      -(motoArea cfg * ρc * cfg.maxSpeedCar) / (cfg.roadWidth * (1 - cfg.motoProp) ^ 2) := rfl

/-- General discrepancy: whenever `cfg.IsPhysical`, `ρc ≠ 0`, and `cfg.maxAOCar ≠ 1`, the exact
derivative `carEqSpeedPropDeriv cfg ρc` differs from `paperClaimedCarEqSpeedPropDeriv cfg ρc`. -/
theorem carEqSpeedPropDeriv_ne_paperClaimed {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    {ρc : ℝ} (hρ : ρc ≠ 0) (hmax : cfg.maxAOCar ≠ 1) :
    carEqSpeedPropDeriv cfg ρc ≠ paperClaimedCarEqSpeedPropDeriv cfg ρc := by
  rw [carEqSpeedPropDeriv_def, paperClaimedCarEqSpeedPropDeriv_def]
  intro heq
  have hnum : motoArea cfg * ρc * cfg.maxSpeedCar ≠ 0 :=
    mul_ne_zero (mul_ne_zero (motoArea_pos h).ne' hρ) h.maxSpeedCar_pos.ne'
  have hden : cfg.roadWidth * (1 - cfg.motoProp) ^ 2 ≠ 0 :=
    mul_ne_zero h.roadWidth_ne_zero (pow_ne_zero 2 h.one_sub_motoProp_ne_zero)
  have haoc : cfg.maxAOCar ≠ 0 := h.maxAOCar_pos.ne'
  have hden2 : cfg.maxAOCar * cfg.roadWidth * (1 - cfg.motoProp) ^ 2 ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero haoc hden
  have hcross :
      -(motoArea cfg * ρc * cfg.maxSpeedCar) * (cfg.roadWidth * (1 - cfg.motoProp) ^ 2) =
      -(motoArea cfg * ρc * cfg.maxSpeedCar) *
        (cfg.maxAOCar * cfg.roadWidth * (1 - cfg.motoProp) ^ 2) :=
    (div_eq_div_iff hden2 hden).mp heq
  have hmul : -(motoArea cfg * ρc * cfg.maxSpeedCar) * (cfg.roadWidth * (1 - cfg.motoProp) ^ 2) *
      (1 - cfg.maxAOCar) = 0 := by linarith
  have h1 : 1 - cfg.maxAOCar = 0 := by
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exfalso
      rcases mul_eq_zero.mp h0 with h0' | h0'
      · exact hnum (neg_eq_zero.mp h0')
      · exact hden h0'
    · exact h0
  exact hmax (sub_eq_zero.mp h1).symm

/-- Concrete counterexample on `tableOneGeometry (1 / 5)` at $\delta = 1 / 5$ and $\rho_c = 1$
(where $\psi_c \rho_c = 83 / 150 < 0.74$) showing that `paperClaimedCarEqSpeedPropDeriv` is not
the derivative with respect to $\delta$. -/
theorem not_hasDerivAt_carEqSpeed_paperClaimed_tableOne :
    ¬ HasDerivAt
        (fun d ↦
          carEqSpeed (cfgWithMotoProp (tableOneGeometry (1 / 5)) d)
            (psiCar (cfgWithMotoProp (tableOneGeometry (1 / 5)) d) * 1))
        (paperClaimedCarEqSpeedPropDeriv (tableOneGeometry (1 / 5)) 1) (1 / 5) := by
  intro hclaim
  have hao : psiCar (cfgWithMotoProp (tableOneGeometry (1 / 5)) (1 / 5)) * 1 <
      (tableOneGeometry (1 / 5)).maxAOCar := by
    have hpsi : psiCar (tableOneGeometry (1 / 5)) = 83 / 150 := psi_tableOne_fifth.1
    rw [cfgWithMotoProp_tableOneGeometry, hpsi, tableOneGeometry_maxAOCar]
    norm_num
  have htrue := hasDerivAt_carEqSpeed_withMotoProp isPhysical_tableOneGeometry_fifth 1
    (by norm_num) (by norm_num) hao
  have heq : carEqSpeedPropDeriv (cfgWithMotoProp (tableOneGeometry (1 / 5)) (1 / 5)) 1 =
      paperClaimedCarEqSpeedPropDeriv (tableOneGeometry (1 / 5)) 1 :=
    htrue.unique hclaim
  rw [cfgWithMotoProp_tableOneGeometry] at heq
  have hne := carEqSpeedPropDeriv_ne_paperClaimed isPhysical_tableOneGeometry_fifth
    one_ne_zero (by rw [tableOneGeometry_maxAOCar]; norm_num)
  exact hne heq

/-! ### 3. Derivatives with respect to Total Density $\rho$ -/

/-- Derivative of motorcycle equilibrium speed with respect to total density $\rho$:
$-v_{m\max}\frac{a_c(1 - \delta) + \delta a_m}{AO_m^{\max} W}$. -/
noncomputable def motoEqSpeedTotalDeriv (cfg : TrafficGeometry) : ℝ :=
  -cfg.maxSpeedMoto *
    ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
      (cfg.maxAOMoto * cfg.roadWidth))

/-- Derivative of car equilibrium speed with respect to total density $\rho$:
$-v_{c\max}\frac{a_c(1 - \delta) + \delta a_m}{AO_c^{\max} W}$. -/
noncomputable def carEqSpeedTotalDeriv (cfg : TrafficGeometry) : ℝ :=
  -cfg.maxSpeedCar *
    ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
      (cfg.maxAOCar * cfg.roadWidth))

theorem motoEqSpeedTotalDeriv_def (cfg : TrafficGeometry) :
    motoEqSpeedTotalDeriv cfg =
      -cfg.maxSpeedMoto *
        ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
          (cfg.maxAOMoto * cfg.roadWidth)) := rfl

theorem carEqSpeedTotalDeriv_def (cfg : TrafficGeometry) :
    carEqSpeedTotalDeriv cfg =
      -cfg.maxSpeedCar *
        ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
          (cfg.maxAOCar * cfg.roadWidth)) := rfl

private lemma hasDerivAt_areaOccupancy_total (cfg : TrafficGeometry) (ρ : ℝ) :
    HasDerivAt (fun r ↦ areaOccupancy cfg (motoDensity cfg r) (carDensity cfg r))
      ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) / cfg.roadWidth) ρ := by
  have heq : (fun r ↦ areaOccupancy cfg (motoDensity cfg r) (carDensity cfg r)) =
      (fun r ↦ ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) /
        cfg.roadWidth) * r) := by
    ext r
    rw [areaOccupancy_proportional]
    ring
  rw [heq]
  simpa using (hasDerivAt_id' ρ).const_mul
    ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) / cfg.roadWidth)

/-- Exact `HasDerivAt` for `motoEqSpeedTotal cfg` below motorcycle jam occupancy. -/
theorem hasDerivAt_motoEqSpeedTotal {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ}
    (hao : areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) < cfg.maxAOMoto) :
    HasDerivAt (motoEqSpeedTotal cfg) (motoEqSpeedTotalDeriv cfg) ρ := by
  have hfun : motoEqSpeedTotal cfg =
      (fun r ↦ motoEqSpeed cfg (areaOccupancy cfg (motoDensity cfg r) (carDensity cfg r))) :=
    funext (motoEqSpeedTotal_def cfg)
  have houter := hasDerivAt_motoEqSpeed_of_lt cfg hao
  have hinner := hasDerivAt_areaOccupancy_total cfg ρ
  have hcomp : HasDerivAt (motoEqSpeedTotal cfg)
      (motoEqSpeedAODeriv cfg *
        ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) / cfg.roadWidth))
      ρ := by
    rw [hfun]
    exact houter.comp ρ hinner
  refine hcomp.congr_deriv ?_
  rw [motoEqSpeedAODeriv_def, motoEqSpeedTotalDeriv_def]
  have hW := h.roadWidth_ne_zero
  have hmax := h.maxAOMoto_pos.ne'
  field_simp [hW, hmax]

/-- Exact `HasDerivAt` for `carEqSpeedTotal cfg` below car jam occupancy. -/
theorem hasDerivAt_carEqSpeedTotal {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ}
    (hao : areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) < cfg.maxAOCar) :
    HasDerivAt (carEqSpeedTotal cfg) (carEqSpeedTotalDeriv cfg) ρ := by
  have hfun : carEqSpeedTotal cfg =
      (fun r ↦ carEqSpeed cfg (areaOccupancy cfg (motoDensity cfg r) (carDensity cfg r))) :=
    funext (carEqSpeedTotal_def cfg)
  have houter := hasDerivAt_carEqSpeed_of_lt cfg hao
  have hinner := hasDerivAt_areaOccupancy_total cfg ρ
  have hcomp : HasDerivAt (carEqSpeedTotal cfg)
      (carEqSpeedAODeriv cfg *
        ((carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) / cfg.roadWidth))
      ρ := by
    rw [hfun]
    exact houter.comp ρ hinner
  refine hcomp.congr_deriv ?_
  rw [carEqSpeedAODeriv_def, carEqSpeedTotalDeriv_def]
  have hW := h.roadWidth_ne_zero
  have hmax := h.maxAOCar_pos.ne'
  field_simp [hW, hmax]

/-- Strict negativity of `motoEqSpeedTotalDeriv` under `cfg.IsPhysical`. -/
theorem motoEqSpeedTotalDeriv_neg {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    motoEqSpeedTotalDeriv cfg < 0 := by
  rw [motoEqSpeedTotalDeriv_def]
  have harea : 0 < carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg := by
    have hc := carArea_pos h
    have hm := motoArea_pos h
    have hd1 := h.one_sub_motoProp_pos
    have hd := h.motoProp_pos
    positivity
  have hden : 0 < cfg.maxAOMoto * cfg.roadWidth := mul_pos h.maxAOMoto_pos h.roadWidth_pos
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.maxSpeedMoto_pos) (div_pos harea hden)

/-- Strict negativity of `carEqSpeedTotalDeriv` under `cfg.IsPhysical`. -/
theorem carEqSpeedTotalDeriv_neg {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    carEqSpeedTotalDeriv cfg < 0 := by
  rw [carEqSpeedTotalDeriv_def]
  have harea : 0 < carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg := by
    have hc := carArea_pos h
    have hm := motoArea_pos h
    have hd1 := h.one_sub_motoProp_pos
    have hd := h.motoProp_pos
    positivity
  have hden : 0 < cfg.maxAOCar * cfg.roadWidth := mul_pos h.maxAOCar_pos h.roadWidth_pos
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.maxSpeedCar_pos) (div_pos harea hden)

/-- Specialization of `motoEqSpeedTotalDeriv` to `tableOneGeometry` with $AO_m^{\max} = 0.85$. -/
theorem motoEqSpeedTotalDeriv_tableOne (δ : ℝ) :
    motoEqSpeedTotalDeriv (tableOneGeometry δ) =
      -(tableOneGeometry δ).maxSpeedMoto *
        ((carArea (tableOneGeometry δ) * (1 - δ) + δ * motoArea (tableOneGeometry δ)) /
          (0.85 * (tableOneGeometry δ).roadWidth)) := by
  rw [motoEqSpeedTotalDeriv_def, tableOneGeometry_maxAOMoto, tableOneGeometry_motoProp]

/-- Specialization of `carEqSpeedTotalDeriv` to `tableOneGeometry` with $AO_c^{\max} = 0.74$. -/
theorem carEqSpeedTotalDeriv_tableOne (δ : ℝ) :
    carEqSpeedTotalDeriv (tableOneGeometry δ) =
      -(tableOneGeometry δ).maxSpeedCar *
        ((carArea (tableOneGeometry δ) * (1 - δ) + δ * motoArea (tableOneGeometry δ)) /
          (0.74 * (tableOneGeometry δ).roadWidth)) := by
  rw [carEqSpeedTotalDeriv_def, tableOneGeometry_maxAOCar, tableOneGeometry_motoProp]

end Papers.arxiv_2306_00692
