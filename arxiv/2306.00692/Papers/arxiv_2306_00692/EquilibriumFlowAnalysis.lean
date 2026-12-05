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

public import Papers.arxiv_2306_00692.EquilibriumSensitivity

/-!
# Equilibrium Flow Analysis: Earlier Stopping, Jam Densities, and Density Regimes

Formalization of the qualitative equilibrium velocity and total-flow analysis in Section 3
(`\label{sec:EquilibriumVelocity}`, lines 260–332) and Table `\label{ParameterValues}` of
Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using
Proportional Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Earlier stopping of cars**: `carEqSpeed_eq_zero_and_motoEqSpeed_pos` and its empirical
   specialization `carEqSpeed_eq_zero_and_motoEqSpeed_pos_tableOne` on $0.74 \le AO < 0.85$.
2. **Jam densities and monotonicity in motorcycle proportion**: `motoJamDensity` and
   `carJamDensity`, area-occupancy evaluations and vanishing characterizations, earlier car jam
   density `carJamDensity_lt_motoJamDensity` and
   `carEqSpeedTotal_eq_zero_and_motoEqSpeedTotal_pos`, and strict monotonicity in
   $\delta \in (0, 1)$ whenever $a_m < a_c$ (`motoJamDensity_strictMono_motoProp`,
   `carJamDensity_strictMono_motoProp`).
3. **Total equilibrium flow and density-regime behavior**: `totalEqFlow`, nonnegativity, exact
   vanishing and positivity thresholds, general high-density dominance
   (`totalEqFlow_pos_of_lt_motoJamDensity_and_eq_zero`,
   `totalEqFlow_lt_of_motoJamDensity_le_of_lt`, `totalEqFlow_lt_of_motoProp_lt_highDensity`), and
   Table `\label{ParameterValues}` witnesses across the high-density ($\rho = 2$),
   intermediate-density ($\rho = 3 / 2$), and low-density ($\rho = 1 / 10$) regimes.

## Main declarations

- `Papers.arxiv_2306_00692.carEqSpeed_eq_zero_and_motoEqSpeed_pos`,
  `Papers.arxiv_2306_00692.carEqSpeed_eq_zero_and_motoEqSpeed_pos_tableOne`.
- `Papers.arxiv_2306_00692.motoJamDensity`, `Papers.arxiv_2306_00692.carJamDensity`,
  `Papers.arxiv_2306_00692.areaOccupancy_motoJamDensity`,
  `Papers.arxiv_2306_00692.areaOccupancy_carJamDensity`,
  `Papers.arxiv_2306_00692.motoEqSpeedTotal_eq_zero_iff_motoJamDensity_le`,
  `Papers.arxiv_2306_00692.carEqSpeedTotal_eq_zero_iff_carJamDensity_le`,
  `Papers.arxiv_2306_00692.carJamDensity_lt_motoJamDensity`,
  `Papers.arxiv_2306_00692.carEqSpeedTotal_eq_zero_and_motoEqSpeedTotal_pos`,
  `Papers.arxiv_2306_00692.motoJamDensity_strictMono_motoProp`,
  `Papers.arxiv_2306_00692.carJamDensity_strictMono_motoProp`,
  `Papers.arxiv_2306_00692.motoJamDensity_lt_tableOne`,
  `Papers.arxiv_2306_00692.carJamDensity_lt_tableOne`.
- `Papers.arxiv_2306_00692.totalEqFlow`, `Papers.arxiv_2306_00692.totalEqFlow_nonneg`,
  `Papers.arxiv_2306_00692.totalEqFlow_pos_of_lt_motoJamDensity_and_eq_zero`,
  `Papers.arxiv_2306_00692.totalEqFlow_lt_of_motoJamDensity_le_of_lt`,
  `Papers.arxiv_2306_00692.totalEqFlow_lt_of_motoProp_lt_highDensity`,
  `Papers.arxiv_2306_00692.exists_rho_totalEqFlow_eq_zero_and_pos_of_motoProp_lt`,
  `Papers.arxiv_2306_00692.totalEqFlow_tableOne_fifth_lt_nine_tenths_at_two`,
  `Papers.arxiv_2306_00692.totalEqFlow_tableOne_fifth_lt_nine_tenths_at_three_halves`,
  `Papers.arxiv_2306_00692.totalEqFlow_tableOne_nine_tenths_lt_fifth_at_tenth`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 3
  (`\label{sec:EquilibriumVelocity}`, lines 260–332, Figure `\label{EqmVelocityDensityrelation}`)
  and Table `\label{ParameterValues}` (lines 710–735).

## Formalization Notes

- **Density-regime scope of total-flow monotonicity (line 309)**: the prose following Figure
  `\label{TotalTrafficFlow}` concludes unconditionally that total vehicle flow increases with the
  motorcycle proportion $\delta$. Under the Table `\label{ParameterValues}` parameters, this holds
  in the intermediate-density and high-density regimes
  (`totalEqFlow_tableOne_fifth_lt_nine_tenths_at_three_halves` at $\rho = 3 / 2$ and
  `totalEqFlow_tableOne_fifth_lt_nine_tenths_at_two` at $\rho = 2$, and in full generality on the
  high-density dominance window in `totalEqFlow_lt_of_motoProp_lt_highDensity`), whereas at low
  density ($\rho = 1 / 10$) the larger car free-flow speed ($v_{c\max} = 13.8 > 11 = v_{m\max}$)
  reverses the inequality (`totalEqFlow_tableOne_nine_tenths_lt_fifth_at_tenth`).
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

/-! ### 1. Earlier Stopping of Cars in Area Occupancy -/

/-- Cars stop while motorcycles remain moving whenever `cfg.maxAOCar ≤ ao < cfg.maxAOMoto`. -/
theorem carEqSpeed_eq_zero_and_motoEqSpeed_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    {ao : ℝ} (hcar : cfg.maxAOCar ≤ ao) (hmoto : ao < cfg.maxAOMoto) :
    carEqSpeed cfg ao = 0 ∧ 0 < motoEqSpeed cfg ao :=
  ⟨(carEqSpeed_eq_zero_iff h).mpr hcar, motoEqSpeed_pos h hmoto⟩

/-- Empirical instantiation of earlier car stopping on `tableOneGeometry`: for
`0.74 ≤ ao < 0.85`, cars have zero equilibrium speed while motorcycles maintain positive
equilibrium speed. -/
theorem carEqSpeed_eq_zero_and_motoEqSpeed_pos_tableOne {δ ao : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hcar : 0.74 ≤ ao) (hmoto : ao < 0.85) :
    carEqSpeed (tableOneGeometry δ) ao = 0 ∧ 0 < motoEqSpeed (tableOneGeometry δ) ao := by
  have hphys := isPhysical_tableOneGeometry_of_mem_Ioo h0 h1
  have hc : (tableOneGeometry δ).maxAOCar = 0.74 := tableOneGeometry_maxAOCar δ
  have hm : (tableOneGeometry δ).maxAOMoto = 0.85 := tableOneGeometry_maxAOMoto δ
  exact carEqSpeed_eq_zero_and_motoEqSpeed_pos hphys (hc ▸ hcar) (hm ▸ hmoto)

/-! ### 2. Jam Densities and Monotonicity in Motorcycle Proportion -/

/-- Motorcycle jam total density
$\rho_{\mathrm{jam}, m} = \frac{AO_m^{\max} W}{a_c(1 - \delta) + \delta a_m}$, at which area
occupancy reaches $AO_m^{\max}$. -/
noncomputable def motoJamDensity (cfg : TrafficGeometry) : ℝ :=
  cfg.maxAOMoto * cfg.roadWidth /
    (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg)

/-- Car jam total density
$\rho_{\mathrm{jam}, c} = \frac{AO_c^{\max} W}{a_c(1 - \delta) + \delta a_m}$, at which area
occupancy reaches $AO_c^{\max}$. -/
noncomputable def carJamDensity (cfg : TrafficGeometry) : ℝ :=
  cfg.maxAOCar * cfg.roadWidth /
    (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg)

theorem motoJamDensity_def (cfg : TrafficGeometry) :
    motoJamDensity cfg =
      cfg.maxAOMoto * cfg.roadWidth /
        (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) := rfl

theorem carJamDensity_def (cfg : TrafficGeometry) :
    carJamDensity cfg =
      cfg.maxAOCar * cfg.roadWidth /
        (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) := rfl

private lemma effectiveArea_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    0 < carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg := by
  have hc := carArea_pos h
  have hm := motoArea_pos h
  have hd1 := h.one_sub_motoProp_pos
  have hd := h.motoProp_pos
  positivity

/-- Positivity of `motoJamDensity` for every physically admissible configuration. -/
theorem motoJamDensity_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    0 < motoJamDensity cfg := by
  rw [motoJamDensity_def]
  exact div_pos (mul_pos h.maxAOMoto_pos h.roadWidth_pos) (effectiveArea_pos h)

/-- Positivity of `carJamDensity` for every physically admissible configuration. -/
theorem carJamDensity_pos {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    0 < carJamDensity cfg := by
  rw [carJamDensity_def]
  exact div_pos (mul_pos h.maxAOCar_pos h.roadWidth_pos) (effectiveArea_pos h)

/-- Area occupancy evaluated at `motoJamDensity` equals `cfg.maxAOMoto`. -/
theorem areaOccupancy_motoJamDensity {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    areaOccupancy cfg (motoDensity cfg (motoJamDensity cfg))
      (carDensity cfg (motoJamDensity cfg)) = cfg.maxAOMoto := by
  have hnum : (1 - cfg.motoProp) * motoJamDensity cfg * carArea cfg +
      cfg.motoProp * motoJamDensity cfg * motoArea cfg = cfg.maxAOMoto * cfg.roadWidth := by
    calc (1 - cfg.motoProp) * motoJamDensity cfg * carArea cfg +
          cfg.motoProp * motoJamDensity cfg * motoArea cfg
        = motoJamDensity cfg *
            (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) := by ring
      _ = cfg.maxAOMoto * cfg.roadWidth := by
            rw [motoJamDensity_def, div_mul_cancel₀ _ (effectiveArea_pos h).ne']
  rw [areaOccupancy_proportional, hnum, mul_div_cancel_right₀ _ h.roadWidth_ne_zero]

/-- Area occupancy evaluated at `carJamDensity` equals `cfg.maxAOCar`. -/
theorem areaOccupancy_carJamDensity {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    areaOccupancy cfg (motoDensity cfg (carJamDensity cfg))
      (carDensity cfg (carJamDensity cfg)) = cfg.maxAOCar := by
  have hnum : (1 - cfg.motoProp) * carJamDensity cfg * carArea cfg +
      cfg.motoProp * carJamDensity cfg * motoArea cfg = cfg.maxAOCar * cfg.roadWidth := by
    calc (1 - cfg.motoProp) * carJamDensity cfg * carArea cfg +
          cfg.motoProp * carJamDensity cfg * motoArea cfg
        = carJamDensity cfg *
            (carArea cfg * (1 - cfg.motoProp) + cfg.motoProp * motoArea cfg) := by ring
      _ = cfg.maxAOCar * cfg.roadWidth := by
            rw [carJamDensity_def, div_mul_cancel₀ _ (effectiveArea_pos h).ne']
  rw [areaOccupancy_proportional, hnum, mul_div_cancel_right₀ _ h.roadWidth_ne_zero]

/-- Motorcycle equilibrium velocity vanishes at `motoJamDensity`. -/
@[grind =]
theorem motoEqSpeedTotal_motoJamDensity {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    motoEqSpeedTotal cfg (motoJamDensity cfg) = 0 := by
  rw [motoEqSpeedTotal_def, areaOccupancy_motoJamDensity h, motoEqSpeed_maxAOMoto h]

/-- Car equilibrium velocity vanishes at `carJamDensity`. -/
@[grind =]
theorem carEqSpeedTotal_carJamDensity {cfg : TrafficGeometry} (h : cfg.IsPhysical) :
    carEqSpeedTotal cfg (carJamDensity cfg) = 0 := by
  rw [carEqSpeedTotal_def, areaOccupancy_carJamDensity h, carEqSpeed_maxAOCar h]

/-- Stopping threshold equivalence for motorcycles:
`cfg.maxAOMoto ≤ areaOccupancy cfg ... ↔ motoJamDensity cfg ≤ ρ`. -/
theorem maxAOMoto_le_areaOccupancy_iff_motoJamDensity_le {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (ρ : ℝ) :
    cfg.maxAOMoto ≤ areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) ↔
      motoJamDensity cfg ≤ ρ := by
  rw [areaOccupancy_proportional, motoJamDensity_def]
  have hW := h.roadWidth_pos
  have hA := effectiveArea_pos h
  rw [le_div_iff₀ hW, div_le_iff₀ hA]
  constructor <;> intro hle <;> linarith

/-- Stopping threshold equivalence for cars:
`cfg.maxAOCar ≤ areaOccupancy cfg ... ↔ carJamDensity cfg ≤ ρ`. -/
theorem maxAOCar_le_areaOccupancy_iff_carJamDensity_le {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (ρ : ℝ) :
    cfg.maxAOCar ≤ areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ) ↔
      carJamDensity cfg ≤ ρ := by
  rw [areaOccupancy_proportional, carJamDensity_def]
  have hW := h.roadWidth_pos
  have hA := effectiveArea_pos h
  rw [le_div_iff₀ hW, div_le_iff₀ hA]
  constructor <;> intro hle <;> linarith

/-- Motorcycle equilibrium speed vanishes iff `motoJamDensity cfg ≤ ρ`. -/
theorem motoEqSpeedTotal_eq_zero_iff_motoJamDensity_le {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (ρ : ℝ) :
    motoEqSpeedTotal cfg ρ = 0 ↔ motoJamDensity cfg ≤ ρ := by
  rw [motoEqSpeedTotal_def, motoEqSpeed_eq_zero_iff h,
    maxAOMoto_le_areaOccupancy_iff_motoJamDensity_le h ρ]

/-- Car equilibrium speed vanishes iff `carJamDensity cfg ≤ ρ`. -/
theorem carEqSpeedTotal_eq_zero_iff_carJamDensity_le {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (ρ : ℝ) :
    carEqSpeedTotal cfg ρ = 0 ↔ carJamDensity cfg ≤ ρ := by
  rw [carEqSpeedTotal_def, carEqSpeed_eq_zero_iff h,
    maxAOCar_le_areaOccupancy_iff_carJamDensity_le h ρ]

/-- Strict positivity of motorcycle equilibrium speed iff `ρ < motoJamDensity cfg`. -/
theorem motoEqSpeedTotal_pos_iff_lt_motoJamDensity {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (ρ : ℝ) :
    0 < motoEqSpeedTotal cfg ρ ↔ ρ < motoJamDensity cfg := by
  rw [(motoEqSpeedTotal_nonneg h ρ).lt_iff_ne', ne_eq,
    motoEqSpeedTotal_eq_zero_iff_motoJamDensity_le h ρ, not_le]

/-- Strict positivity of car equilibrium speed iff `ρ < carJamDensity cfg`. -/
theorem carEqSpeedTotal_pos_iff_lt_carJamDensity {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (ρ : ℝ) :
    0 < carEqSpeedTotal cfg ρ ↔ ρ < carJamDensity cfg := by
  rw [(carEqSpeedTotal_nonneg h ρ).lt_iff_ne', ne_eq,
    carEqSpeedTotal_eq_zero_iff_carJamDensity_le h ρ, not_le]

/-- Ordering of jam densities whenever `cfg.maxAOCar ≤ cfg.maxAOMoto`. -/
theorem carJamDensity_le_motoJamDensity {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    (hle : cfg.maxAOCar ≤ cfg.maxAOMoto) : carJamDensity cfg ≤ motoJamDensity cfg := by
  rw [carJamDensity_def, motoJamDensity_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle h.roadWidth_pos.le)
    (effectiveArea_pos h).le

/-- Earlier car jam density whenever `cfg.maxAOCar < cfg.maxAOMoto`. -/
theorem carJamDensity_lt_motoJamDensity {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    (hlt : cfg.maxAOCar < cfg.maxAOMoto) : carJamDensity cfg < motoJamDensity cfg := by
  rw [carJamDensity_def, motoJamDensity_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt h.roadWidth_pos)
    (effectiveArea_pos h)

/-- Under the empirical occupancy bounds (`0.74 < 0.85`), car jam density is strictly below
motorcycle jam density for every $\delta \in (0, 1)$. -/
theorem carJamDensity_lt_motoJamDensity_tableOne {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    carJamDensity (tableOneGeometry δ) < motoJamDensity (tableOneGeometry δ) :=
  carJamDensity_lt_motoJamDensity (isPhysical_tableOneGeometry_of_mem_Ioo h0 h1)
    (by rw [tableOneGeometry_maxAOCar, tableOneGeometry_maxAOMoto]; norm_num)

/-- Total-density version of earlier stopping of cars: for
`carJamDensity cfg ≤ ρ < motoJamDensity cfg`, cars have stopped while motorcycles keep moving. -/
theorem carEqSpeedTotal_eq_zero_and_motoEqSpeedTotal_pos {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) {ρ : ℝ} (hcar : carJamDensity cfg ≤ ρ) (hmoto : ρ < motoJamDensity cfg) :
    carEqSpeedTotal cfg ρ = 0 ∧ 0 < motoEqSpeedTotal cfg ρ :=
  ⟨(carEqSpeedTotal_eq_zero_iff_carJamDensity_le h ρ).mpr hcar,
    (motoEqSpeedTotal_pos_iff_lt_motoJamDensity h ρ).mpr hmoto⟩

private lemma effectiveArea_strictAnti_motoProp {cfg : TrafficGeometry}
    (hm : motoArea cfg < carArea cfg) {δ₁ δ₂ : ℝ} (hδ : δ₁ < δ₂) :
    carArea (cfgWithMotoProp cfg δ₂) * (1 - (cfgWithMotoProp cfg δ₂).motoProp) +
      (cfgWithMotoProp cfg δ₂).motoProp * motoArea (cfgWithMotoProp cfg δ₂) <
    carArea (cfgWithMotoProp cfg δ₁) * (1 - (cfgWithMotoProp cfg δ₁).motoProp) +
      (cfgWithMotoProp cfg δ₁).motoProp * motoArea (cfgWithMotoProp cfg δ₁) := by
  simp only [carArea_cfgWithMotoProp, motoArea_cfgWithMotoProp, cfgWithMotoProp_motoProp]
  have hdiff : 0 < carArea cfg - motoArea cfg := sub_pos.mpr hm
  nlinarith

/-- Strict increase of motorcycle jam density in $\delta \in (0, 1)$ whenever
`motoArea cfg < carArea cfg`. -/
theorem motoJamDensity_strictMono_motoProp {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    (hm : motoArea cfg < carArea cfg) {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h12 : δ₁ < δ₂) (h1 : δ₂ < 1) :
    motoJamDensity (cfgWithMotoProp cfg δ₁) < motoJamDensity (cfgWithMotoProp cfg δ₂) := by
  have hp2 := isPhysical_cfgWithMotoProp h (h0.trans h12) h1
  rw [motoJamDensity_def, motoJamDensity_def]
  simp only [cfgWithMotoProp_maxAOMoto, cfgWithMotoProp_roadWidth]
  exact div_lt_div_of_pos_left (mul_pos h.maxAOMoto_pos h.roadWidth_pos)
    (effectiveArea_pos hp2) (effectiveArea_strictAnti_motoProp hm h12)

/-- Strict increase of car jam density in $\delta \in (0, 1)$ whenever
`motoArea cfg < carArea cfg`. -/
theorem carJamDensity_strictMono_motoProp {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    (hm : motoArea cfg < carArea cfg) {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h12 : δ₁ < δ₂) (h1 : δ₂ < 1) :
    carJamDensity (cfgWithMotoProp cfg δ₁) < carJamDensity (cfgWithMotoProp cfg δ₂) := by
  have hp2 := isPhysical_cfgWithMotoProp h (h0.trans h12) h1
  rw [carJamDensity_def, carJamDensity_def]
  simp only [cfgWithMotoProp_maxAOCar, cfgWithMotoProp_roadWidth]
  exact div_lt_div_of_pos_left (mul_pos h.maxAOCar_pos h.roadWidth_pos)
    (effectiveArea_pos hp2) (effectiveArea_strictAnti_motoProp hm h12)

/-- For `tableOneGeometry` (`motoArea = 0.96 < 6.4 = carArea`), motorcycle jam density strictly
increases with $\delta \in (0, 1)$. -/
theorem motoJamDensity_lt_tableOne {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h12 : δ₁ < δ₂) (h1 : δ₂ < 1) :
    motoJamDensity (tableOneGeometry δ₁) < motoJamDensity (tableOneGeometry δ₂) := by
  have hp1 := isPhysical_tableOneGeometry_of_mem_Ioo h0 (h12.trans h1)
  have hm : motoArea (tableOneGeometry δ₁) < carArea (tableOneGeometry δ₁) :=
    motoArea_lt_carArea hp1.carWidth_pos
      (by rw [tableOneGeometry_motoLength, tableOneGeometry_carLength]; norm_num)
  simpa [cfgWithMotoProp_tableOneGeometry] using
    motoJamDensity_strictMono_motoProp hp1 hm h0 h12 h1

/-- For `tableOneGeometry` (`motoArea = 0.96 < 6.4 = carArea`), car jam density strictly
increases with $\delta \in (0, 1)$. -/
theorem carJamDensity_lt_tableOne {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h12 : δ₁ < δ₂) (h1 : δ₂ < 1) :
    carJamDensity (tableOneGeometry δ₁) < carJamDensity (tableOneGeometry δ₂) := by
  have hp1 := isPhysical_tableOneGeometry_of_mem_Ioo h0 (h12.trans h1)
  have hm : motoArea (tableOneGeometry δ₁) < carArea (tableOneGeometry δ₁) :=
    motoArea_lt_carArea hp1.carWidth_pos
      (by rw [tableOneGeometry_motoLength, tableOneGeometry_carLength]; norm_num)
  simpa [cfgWithMotoProp_tableOneGeometry] using
    carJamDensity_strictMono_motoProp hp1 hm h0 h12 h1

/-! ### 3. Total Equilibrium Flow and Density-Regime Behavior -/

/-- Total equilibrium traffic flow $Q(\rho) = \rho_m v_m^e(\rho) + \rho_c v_c^e(\rho)$. -/
noncomputable def totalEqFlow (cfg : TrafficGeometry) (ρ : ℝ) : ℝ :=
  motoDensity cfg ρ * motoEqSpeedTotal cfg ρ + carDensity cfg ρ * carEqSpeedTotal cfg ρ

theorem totalEqFlow_def (cfg : TrafficGeometry) (ρ : ℝ) :
    totalEqFlow cfg ρ =
      motoDensity cfg ρ * motoEqSpeedTotal cfg ρ +
        carDensity cfg ρ * carEqSpeedTotal cfg ρ := rfl

/-- Total equilibrium flow vanishes at zero total density. -/
@[simp, grind =]
theorem totalEqFlow_zero (cfg : TrafficGeometry) : totalEqFlow cfg 0 = 0 := by
  rw [totalEqFlow_def, motoDensity_def, carDensity_def]
  ring

/-- Nonnegativity of `totalEqFlow` for nonnegative total density `0 ≤ ρ` and physical
parameters. -/
theorem totalEqFlow_nonneg {cfg : TrafficGeometry} (h : cfg.IsPhysical) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ totalEqFlow cfg ρ := by
  rw [totalEqFlow_def, motoDensity_def, carDensity_def]
  have hm := mul_nonneg (mul_nonneg h.motoProp_pos.le hρ) (motoEqSpeedTotal_nonneg h ρ)
  have hc := mul_nonneg (mul_nonneg h.one_sub_motoProp_pos.le hρ) (carEqSpeedTotal_nonneg h ρ)
  exact add_nonneg hm hc

/-- Total equilibrium flow vanishes whenever total density reaches or exceeds both motorcycle and
car jam densities. -/
theorem totalEqFlow_eq_zero_of_jamDensity_le {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    {ρ : ℝ} (hm : motoJamDensity cfg ≤ ρ) (hc : carJamDensity cfg ≤ ρ) :
    totalEqFlow cfg ρ = 0 := by
  rw [totalEqFlow_def, (motoEqSpeedTotal_eq_zero_iff_motoJamDensity_le h ρ).mpr hm,
    (carEqSpeedTotal_eq_zero_iff_carJamDensity_le h ρ).mpr hc]
  ring

/-- Total equilibrium flow is strictly positive whenever `0 < ρ < motoJamDensity cfg`. -/
theorem totalEqFlow_pos_of_lt_motoJamDensity {cfg : TrafficGeometry} (h : cfg.IsPhysical)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρm : ρ < motoJamDensity cfg) :
    0 < totalEqFlow cfg ρ := by
  rw [totalEqFlow_def, motoDensity_def, carDensity_def]
  have hm_pos : 0 < cfg.motoProp * ρ * motoEqSpeedTotal cfg ρ :=
    mul_pos (mul_pos h.motoProp_pos hρ0)
      ((motoEqSpeedTotal_pos_iff_lt_motoJamDensity h ρ).mpr hρm)
  have hc_nonneg : 0 ≤ (1 - cfg.motoProp) * ρ * carEqSpeedTotal cfg ρ :=
    mul_nonneg (mul_nonneg h.one_sub_motoProp_pos.le hρ0.le) (carEqSpeedTotal_nonneg h ρ)
  linarith

/-- High-density dominance characterization: when `ρ` exceeds both jam densities at proportion
`δ₁` while remaining below the motorcycle jam density at proportion `δ₂` (with `0 < ρ`), total
equilibrium flow vanishes at `δ₁` and is strictly positive at `δ₂`. -/
theorem totalEqFlow_pos_of_lt_motoJamDensity_and_eq_zero {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) {δ₁ δ₂ ρ : ℝ} (h0₁ : 0 < δ₁) (h1₁ : δ₁ < 1)
    (h0₂ : 0 < δ₂) (h1₂ : δ₂ < 1) (hρ0 : 0 < ρ)
    (hm₁ : motoJamDensity (cfgWithMotoProp cfg δ₁) ≤ ρ)
    (hc₁ : carJamDensity (cfgWithMotoProp cfg δ₁) ≤ ρ)
    (hm₂ : ρ < motoJamDensity (cfgWithMotoProp cfg δ₂)) :
    totalEqFlow (cfgWithMotoProp cfg δ₁) ρ = 0 ∧
      0 < totalEqFlow (cfgWithMotoProp cfg δ₂) ρ :=
  ⟨totalEqFlow_eq_zero_of_jamDensity_le (isPhysical_cfgWithMotoProp h h0₁ h1₁) hm₁ hc₁,
    totalEqFlow_pos_of_lt_motoJamDensity (isPhysical_cfgWithMotoProp h h0₂ h1₂) hρ0 hm₂⟩

/-- High-density strict total-flow dominance: when `0 < ρ` exceeds both jam densities at `δ₁`
while remaining strictly below `motoJamDensity` at `δ₂`, total equilibrium flow at `δ₁` is
strictly less than at `δ₂`. -/
theorem totalEqFlow_lt_of_motoJamDensity_le_of_lt {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) {δ₁ δ₂ ρ : ℝ} (h0₁ : 0 < δ₁) (h1₁ : δ₁ < 1)
    (h0₂ : 0 < δ₂) (h1₂ : δ₂ < 1) (hρ0 : 0 < ρ)
    (hm₁ : motoJamDensity (cfgWithMotoProp cfg δ₁) ≤ ρ)
    (hc₁ : carJamDensity (cfgWithMotoProp cfg δ₁) ≤ ρ)
    (hm₂ : ρ < motoJamDensity (cfgWithMotoProp cfg δ₂)) :
    totalEqFlow (cfgWithMotoProp cfg δ₁) ρ <
      totalEqFlow (cfgWithMotoProp cfg δ₂) ρ := by
  obtain ⟨hz, hp⟩ := totalEqFlow_pos_of_lt_motoJamDensity_and_eq_zero h h0₁ h1₁ h0₂ h1₂
    hρ0 hm₁ hc₁ hm₂
  linarith

/-- Whenever `cfg.maxAOCar ≤ cfg.maxAOMoto`, on the high-density window
`[motoJamDensity (cfgWithMotoProp cfg δ₁), motoJamDensity (cfgWithMotoProp cfg δ₂))` for
`δ₁ < δ₂` in `(0, 1)`, total equilibrium flow at `δ₂` strictly exceeds the zero flow at `δ₁`. -/
theorem totalEqFlow_lt_of_motoProp_lt_highDensity {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (hao : cfg.maxAOCar ≤ cfg.maxAOMoto) {δ₁ δ₂ ρ : ℝ}
    (h0 : 0 < δ₁) (h12 : δ₁ < δ₂) (h1 : δ₂ < 1)
    (hm₁ : motoJamDensity (cfgWithMotoProp cfg δ₁) ≤ ρ)
    (hm₂ : ρ < motoJamDensity (cfgWithMotoProp cfg δ₂)) :
    totalEqFlow (cfgWithMotoProp cfg δ₁) ρ <
      totalEqFlow (cfgWithMotoProp cfg δ₂) ρ := by
  have hp1 := isPhysical_cfgWithMotoProp h h0 (h12.trans h1)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (motoJamDensity_pos hp1) hm₁
  have hc₁ : carJamDensity (cfgWithMotoProp cfg δ₁) ≤ ρ := by
    have hao' : (cfgWithMotoProp cfg δ₁).maxAOCar ≤ (cfgWithMotoProp cfg δ₁).maxAOMoto := by
      simpa only [cfgWithMotoProp_maxAOCar, cfgWithMotoProp_maxAOMoto] using hao
    exact (carJamDensity_le_motoJamDensity hp1 hao').trans hm₁
  exact totalEqFlow_lt_of_motoJamDensity_le_of_lt h h0 (h12.trans h1) (h0.trans h12) h1
    hρ0 hm₁ hc₁ hm₂

/-- Whenever `motoArea cfg < carArea cfg` and `cfg.maxAOCar ≤ cfg.maxAOMoto`, any pair
`0 < δ₁ < δ₂ < 1` admits a positive density `ρ` where total equilibrium flow vanishes at `δ₁`
while remaining strictly positive at `δ₂`. -/
theorem exists_rho_totalEqFlow_eq_zero_and_pos_of_motoProp_lt {cfg : TrafficGeometry}
    (h : cfg.IsPhysical) (hm : motoArea cfg < carArea cfg)
    (hao : cfg.maxAOCar ≤ cfg.maxAOMoto) {δ₁ δ₂ : ℝ}
    (h0 : 0 < δ₁) (h12 : δ₁ < δ₂) (h1 : δ₂ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧
      totalEqFlow (cfgWithMotoProp cfg δ₁) ρ = 0 ∧
      0 < totalEqFlow (cfgWithMotoProp cfg δ₂) ρ := by
  have hp1 := isPhysical_cfgWithMotoProp h h0 (h12.trans h1)
  have hρ0 := motoJamDensity_pos hp1
  have hm₁ : motoJamDensity (cfgWithMotoProp cfg δ₁) ≤
      motoJamDensity (cfgWithMotoProp cfg δ₁) := le_rfl
  have hm₂ := motoJamDensity_strictMono_motoProp h hm h0 h12 h1
  have hc₁ : carJamDensity (cfgWithMotoProp cfg δ₁) ≤
      motoJamDensity (cfgWithMotoProp cfg δ₁) := by
    have hao' : (cfgWithMotoProp cfg δ₁).maxAOCar ≤ (cfgWithMotoProp cfg δ₁).maxAOMoto := by
      simpa only [cfgWithMotoProp_maxAOCar, cfgWithMotoProp_maxAOMoto] using hao
    exact carJamDensity_le_motoJamDensity hp1 hao'
  refine ⟨motoJamDensity (cfgWithMotoProp cfg δ₁), hρ0, ?_⟩
  exact totalEqFlow_pos_of_lt_motoJamDensity_and_eq_zero h h0 (h12.trans h1) (h0.trans h12) h1
    hρ0 hm₁ hc₁ hm₂

private lemma areaOccupancy_tableOne_fifth (ρ : ℝ) :
    areaOccupancy (tableOneGeometry (1 / 5))
      (motoDensity (tableOneGeometry (1 / 5)) ρ)
      (carDensity (tableOneGeometry (1 / 5)) ρ) = (166 / 375 : ℝ) * ρ := by
  rw [areaOccupancy_eq_carDensity_mul_psiCar isPhysical_tableOneGeometry_fifth ρ,
    carDensity_def, psi_tableOne_fifth.1, tableOneGeometry_motoProp]
  norm_num
  ring

private lemma areaOccupancy_tableOne_nine_tenths (ρ : ℝ) :
    areaOccupancy (tableOneGeometry (9 / 10))
      (motoDensity (tableOneGeometry (9 / 10)) ρ)
      (carDensity (tableOneGeometry (9 / 10)) ρ) = (47 / 375 : ℝ) * ρ := by
  rw [areaOccupancy_eq_carDensity_mul_psiCar isPhysical_tableOneGeometry_nine_tenths ρ,
    carDensity_def, psi_tableOne_nine_tenths.1, tableOneGeometry_motoProp]
  norm_num
  ring

private lemma totalEqFlow_tableOne_eq_of_le {δ ρ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hm : areaOccupancy (tableOneGeometry δ) (motoDensity (tableOneGeometry δ) ρ)
      (carDensity (tableOneGeometry δ) ρ) ≤ 0.85)
    (hc : areaOccupancy (tableOneGeometry δ) (motoDensity (tableOneGeometry δ) ρ)
      (carDensity (tableOneGeometry δ) ρ) ≤ 0.74) :
    totalEqFlow (tableOneGeometry δ) ρ =
      δ * ρ * (11 * (1 - (6.4 * (1 - δ) + δ * 0.96) * ρ / (0.85 * 12))) +
        (1 - δ) * ρ * (13.8 * (1 - (6.4 * (1 - δ) + δ * 0.96) * ρ / (0.74 * 12))) := by
  have hp := isPhysical_tableOneGeometry_of_mem_Ioo h0 h1
  have hm' : areaOccupancy (tableOneGeometry δ) (motoDensity (tableOneGeometry δ) ρ)
      (carDensity (tableOneGeometry δ) ρ) ≤ (tableOneGeometry δ).maxAOMoto := by
    rwa [tableOneGeometry_maxAOMoto]
  have hc' : areaOccupancy (tableOneGeometry δ) (motoDensity (tableOneGeometry δ) ρ)
      (carDensity (tableOneGeometry δ) ρ) ≤ (tableOneGeometry δ).maxAOCar := by
    rwa [tableOneGeometry_maxAOCar]
  rw [totalEqFlow_def, motoEqSpeedTotal_eq_of_le hp hm', carEqSpeedTotal_eq_of_le hp hc',
    motoDensity_def, carDensity_def, carArea_def, motoArea_def, motoWidth_def,
    tableOneGeometry_def]
  norm_num

/-- High-density total-flow witness on `tableOneGeometry` at $\rho = 2$: the 20% motorcycle
stream has already jammed to zero flow whereas the 90% motorcycle stream maintains positive
flow. -/
theorem totalEqFlow_tableOne_fifth_lt_nine_tenths_at_two :
    totalEqFlow (tableOneGeometry (1 / 5)) 2 < totalEqFlow (tableOneGeometry (9 / 10)) 2 := by
  have hphys := isPhysical_tableOneGeometry_fifth
  have hao : (tableOneGeometry (1 / 5)).maxAOCar ≤ (tableOneGeometry (1 / 5)).maxAOMoto := by
    rw [tableOneGeometry_maxAOCar, tableOneGeometry_maxAOMoto]; norm_num
  have hm₁ : motoJamDensity (cfgWithMotoProp (tableOneGeometry (1 / 5)) (1 / 5)) ≤ 2 := by
    rw [cfgWithMotoProp_tableOneGeometry, motoJamDensity_def, carArea_def, motoArea_def,
      motoWidth_def, tableOneGeometry_def]
    norm_num
  have hm₂ : 2 < motoJamDensity (cfgWithMotoProp (tableOneGeometry (1 / 5)) (9 / 10)) := by
    rw [cfgWithMotoProp_tableOneGeometry, motoJamDensity_def, carArea_def, motoArea_def,
      motoWidth_def, tableOneGeometry_def]
    norm_num
  have hlt := totalEqFlow_lt_of_motoProp_lt_highDensity hphys hao
    (by norm_num) (by norm_num) (by norm_num) hm₁ hm₂
  simpa only [cfgWithMotoProp_tableOneGeometry] using hlt

/-- Intermediate-density total-flow witness on `tableOneGeometry` at $\rho = 3 / 2$: both vehicle
classes are still moving at both proportions, and total flow is strictly larger at
$\delta = 9 / 10$. -/
theorem totalEqFlow_tableOne_fifth_lt_nine_tenths_at_three_halves :
    totalEqFlow (tableOneGeometry (1 / 5)) (3 / 2) <
      totalEqFlow (tableOneGeometry (9 / 10)) (3 / 2) := by
  have hm5 : areaOccupancy (tableOneGeometry (1 / 5))
      (motoDensity (tableOneGeometry (1 / 5)) (3 / 2))
      (carDensity (tableOneGeometry (1 / 5)) (3 / 2)) ≤ 0.85 := by
    rw [areaOccupancy_tableOne_fifth (3 / 2)]; norm_num
  have hc5 : areaOccupancy (tableOneGeometry (1 / 5))
      (motoDensity (tableOneGeometry (1 / 5)) (3 / 2))
      (carDensity (tableOneGeometry (1 / 5)) (3 / 2)) ≤ 0.74 := by
    rw [areaOccupancy_tableOne_fifth (3 / 2)]; norm_num
  have hm9 : areaOccupancy (tableOneGeometry (9 / 10))
      (motoDensity (tableOneGeometry (9 / 10)) (3 / 2))
      (carDensity (tableOneGeometry (9 / 10)) (3 / 2)) ≤ 0.85 := by
    rw [areaOccupancy_tableOne_nine_tenths (3 / 2)]; norm_num
  have hc9 : areaOccupancy (tableOneGeometry (9 / 10))
      (motoDensity (tableOneGeometry (9 / 10)) (3 / 2))
      (carDensity (tableOneGeometry (9 / 10)) (3 / 2)) ≤ 0.74 := by
    rw [areaOccupancy_tableOne_nine_tenths (3 / 2)]; norm_num
  rw [totalEqFlow_tableOne_eq_of_le (by norm_num) (by norm_num) hm5 hc5,
    totalEqFlow_tableOne_eq_of_le (by norm_num) (by norm_num) hm9 hc9]
  norm_num

/-- Low-density sharpness witness on `tableOneGeometry` at $\rho = 1 / 10$: because cars have
higher free-flow speed ($13.8\text{ m/s}$) than motorcycles ($11\text{ m/s}$), total equilibrium
flow at low density is strictly higher at $\delta = 1 / 5$ than at $\delta = 9 / 10$. -/
theorem totalEqFlow_tableOne_nine_tenths_lt_fifth_at_tenth :
    totalEqFlow (tableOneGeometry (9 / 10)) (1 / 10) <
      totalEqFlow (tableOneGeometry (1 / 5)) (1 / 10) := by
  have hm5 : areaOccupancy (tableOneGeometry (1 / 5))
      (motoDensity (tableOneGeometry (1 / 5)) (1 / 10))
      (carDensity (tableOneGeometry (1 / 5)) (1 / 10)) ≤ 0.85 := by
    rw [areaOccupancy_tableOne_fifth (1 / 10)]; norm_num
  have hc5 : areaOccupancy (tableOneGeometry (1 / 5))
      (motoDensity (tableOneGeometry (1 / 5)) (1 / 10))
      (carDensity (tableOneGeometry (1 / 5)) (1 / 10)) ≤ 0.74 := by
    rw [areaOccupancy_tableOne_fifth (1 / 10)]; norm_num
  have hm9 : areaOccupancy (tableOneGeometry (9 / 10))
      (motoDensity (tableOneGeometry (9 / 10)) (1 / 10))
      (carDensity (tableOneGeometry (9 / 10)) (1 / 10)) ≤ 0.85 := by
    rw [areaOccupancy_tableOne_nine_tenths (1 / 10)]; norm_num
  have hc9 : areaOccupancy (tableOneGeometry (9 / 10))
      (motoDensity (tableOneGeometry (9 / 10)) (1 / 10))
      (carDensity (tableOneGeometry (9 / 10)) (1 / 10)) ≤ 0.74 := by
    rw [areaOccupancy_tableOne_nine_tenths (1 / 10)]; norm_num
  rw [totalEqFlow_tableOne_eq_of_le (by norm_num) (by norm_num) hm5 hc5,
    totalEqFlow_tableOne_eq_of_le (by norm_num) (by norm_num) hm9 hc9]
  norm_num

end Papers.arxiv_2306_00692
