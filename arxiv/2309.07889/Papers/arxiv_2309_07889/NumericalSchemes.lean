module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07889.DLCM
public import Papers.arxiv_2309_07889.RadialPressure

/-!
# Numerical Methods, Effective Parameters, and Finite-Volume Upwind Scheme

Formalization of the Section 4 effective PDE parameters (`tab:PDE_parameters_numerical` and spatial
experiments) and Appendix B (`apx:numerical_methods`) numerical schemes from Erik Blom and Stefan
Engblom, *Morphological stability for in silico models of avascular tumors* (`arXiv:2309.07889`,
`main.tex` lines 1414–1440, 1759–1764, 1822–1831, and 2354–2508),
together with Erratum 3 on the printed finite-volume drift sign (`eq:FV_scheme`, line 2360).

## Main declarations

- **Degrading necrotic cell trajectory (`eq:degrading_cell_motion`)**:
  `Papers.«arxiv-2309.07889».degradingCellMotion`,
  `Papers.«arxiv-2309.07889».hasDerivAt_degradingCellMotion`,
  `Papers.«arxiv-2309.07889».degradingCellTau`, `Papers.«arxiv-2309.07889».degradingCellTau_pos`,
  `Papers.«arxiv-2309.07889».degradingCellMotion_at_tau`,
  `Papers.«arxiv-2309.07889».matchedDegradationRate`,
  `Papers.«arxiv-2309.07889».matchedDegradationRate_eq_inv_tau`,
  `Papers.«arxiv-2309.07889».matchedDegradationRate_pos`,
  `Papers.«arxiv-2309.07889».matchedDegradationRate_standard_pos`.
- **Initial exponential growth phase ODE**:
  `Papers.«arxiv-2309.07889».initialExponentialRadius`,
  `Papers.«arxiv-2309.07889».initialExponentialRadius_pos`,
  `Papers.«arxiv-2309.07889».hasDerivAt_initialExponentialRadius`,
  `Papers.«arxiv-2309.07889».initialExponentialRadius_nondim_frontVel`.
- **Finite-volume upwind advection scheme (`eq:FV_scheme`)**:
  `Papers.«arxiv-2309.07889».fvUpwindDensity`, `Papers.«arxiv-2309.07889».fvUpwindFlux`,
  `Papers.«arxiv-2309.07889».fvUpwindFlux_antisymm`, `Papers.«arxiv-2309.07889».fvDrift`,
  `Papers.«arxiv-2309.07889».fvDriftPrinted`, `Papers.«arxiv-2309.07889».fvStep`,
  `Papers.«arxiv-2309.07889».sum_voxelArea_mul_fvDrift_eq`,
  `Papers.«arxiv-2309.07889».sum_voxelArea_mul_fvStep_sub_eq`,
  `Papers.«arxiv-2309.07889».fvDrift_const_one_eq_zero`,
  `Papers.«arxiv-2309.07889».fvDrift_cfl_nonneg`,
  `Papers.«arxiv-2309.07889».fvStep_zero_noise_cfl_nonneg`.
- **Erratum 3 (`main.tex` line 2360, `eq:FV_scheme`)**:
  `Papers.«arxiv-2309.07889».erratum_3_const_density_drift_zero`,
  `Papers.«arxiv-2309.07889».erratum_3_printed_const_density_drift_mismatch`,
  `Papers.«arxiv-2309.07889».erratum_3_printed_uphill_negativity`,
  `Papers.«arxiv-2309.07889».erratum_3_repaired_cfl_nonneg`,
  `Papers.«arxiv-2309.07889».erratum_3_fv_scheme_counterexample`.
- **Effective parameter consistency (`tab:PDE_parameters_numerical`)**:
  `Papers.«arxiv-2309.07889».table41EffectivePdeParams`,
  `Papers.«arxiv-2309.07889».table41EffectivePdeParams_eq_standardTableParams`,
  `Papers.«arxiv-2309.07889».table41EffectivePdeParams_isPositive`,
  `Papers.«arxiv-2309.07889».variousSpatialParams`,
  `Papers.«arxiv-2309.07889».variousSpatialParams_isPositive`,
  `Papers.«arxiv-2309.07889».variousSpatialEffectivePdeParams`,
  `Papers.«arxiv-2309.07889».variousSpatialEffectivePdeParams_isPositive`,
  `Papers.«arxiv-2309.07889».table41DimEffectiveParams`,
  `Papers.«arxiv-2309.07889».table41DimEffectiveParams_isPositive`,
  `Papers.«arxiv-2309.07889».nondimParams_muDeath_effective`,
  `Papers.«arxiv-2309.07889».nondimParams_table41DimEffectiveParams`.

## Source correspondence

- `main.tex`:
  - `\label{tab:PDE_parameters_numerical}` (lines 1414–1440), lines 1761–1764, lines 1825–1830:
    `table41EffectivePdeParams`, `variousSpatialParams`, `variousSpatialEffectivePdeParams`.
  - `\label{apx:numerical_methods}`, `\label{eq:FV_scheme}` (lines 2354–2367): `fvUpwindDensity`,
    `fvUpwindFlux`, repaired `fvDrift`, printed `fvDriftPrinted`, `fvStep`,
    `sum_voxelArea_mul_fvDrift_eq`, `sum_voxelArea_mul_fvStep_sub_eq`,
    `fvDrift_const_one_eq_zero`, `fvDrift_cfl_nonneg`.
  - `\label{eq:degrading_cell_motion}` (lines 2454–2476): `degradingCellMotion`,
    `hasDerivAt_degradingCellMotion`, `degradingCellTau`, `degradingCellMotion_at_tau`,
    `matchedDegradationRate`, `matchedDegradationRate_eq_inv_tau`,
    `matchedDegradationRate_standard_pos`.
  - Initial exponential growth phase & effective parameter scaling (lines 2478–2507):
    `initialExponentialRadius`, `hasDerivAt_initialExponentialRadius`,
    `initialExponentialRadius_nondim_frontVel`, `nondimParams_muDeath_effective`,
    `nondimParams_table41DimEffectiveParams`.

## Formalization notes

3. `main.tex` line 2360 (`eq:FV_scheme`): the printed drift formula
   `F_i^n = -(1 / V_i) ∑ ((p_j^n - p_i^n) / h_{ij}) e_{ij} R_{ij}^n + Γ_i^n` has the wrong sign
   on the advective flux sum for `∂ρ/∂t + ∇·(v ρ) = Γ` under Darcy's law `v = -∇p`, effectively
   advecting density uphill (`+∇p`) rather than downhill (`-∇p`). On `lineFourGrid` with
   `lineFourPressure`, the printed drift fails constant-density compatibility (`100 ≠ 0` at voxel
   `1` vs `0` for `fvDrift`) and turns the empty lower-pressure voxel `2` strictly negative for
   every `Δt > 0` from `ρ = ![1, 1, 0, 0]` (`Γ = 0`), whereas the repaired `fvDrift` preserves
   nonnegativity for all `0 ≤ Δt ≤ 1 / 50`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

/-! ### 1. Degrading Necrotic Cell Trajectory (`eq:degrading_cell_motion`) -/

section DegradingCellMotion

/-- Radial position `r(t) = r_n exp(-μ_death t / 2)` of a degrading necrotic particle moving inward
toward the tumor center under Darcy's law (`eq:degrading_cell_motion`). -/
def degradingCellMotion (muDeath rn t : ℝ) : ℝ :=
  rn * Real.exp (-muDeath * t / 2)

theorem degradingCellMotion_def (muDeath rn t : ℝ) :
    degradingCellMotion muDeath rn t = rn * Real.exp (-muDeath * t / 2) :=
  rfl

@[simp]
theorem degradingCellMotion_zero (muDeath rn : ℝ) :
    degradingCellMotion muDeath rn 0 = rn := by
  simp [degradingCellMotion_def]

/-- `degradingCellMotion` satisfies Darcy's inward radial ODE `r'(t) = -p_n'(r(t))` in the
necrotic core. -/
theorem hasDerivAt_degradingCellMotion (muDeath rn t : ℝ) :
    HasDerivAt (degradingCellMotion muDeath rn)
      (-radialPressureNecroticDeriv muDeath (degradingCellMotion muDeath rn t)) t := by
  have harg : HasDerivAt (fun s ↦ -muDeath * s / 2) (-muDeath / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (-muDeath)).div_const 2
  refine (harg.exp.const_mul rn).congr_deriv ?_
  rw [radialPressureNecroticDeriv_def, degradingCellMotion_def]
  ring

/-- Expected inward transit time `τ = 2 log(1 / δ) / μ_death` for a necrotic cell to reach
fraction `δ` of the necrotic radius (`main.tex` lines 2465–2468). -/
def degradingCellTau (muDeath delta : ℝ) : ℝ :=
  2 * Real.log (1 / delta) / muDeath

theorem degradingCellTau_def (muDeath delta : ℝ) :
    degradingCellTau muDeath delta = 2 * Real.log (1 / delta) / muDeath :=
  rfl

/-- Strict positivity of `degradingCellTau` for `μ_death > 0` and `0 < δ < 1`. -/
theorem degradingCellTau_pos {muDeath delta : ℝ} (hmu : 0 < muDeath)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    0 < degradingCellTau muDeath delta := by
  rw [degradingCellTau_def]
  have hlog : 0 < Real.log (1 / delta) := Real.log_pos ((one_lt_div hdelta0).mpr hdelta1)
  positivity

/-- At `t = degradingCellTau μ_death δ`, `degradingCellMotion` reaches `δ * r_n` whenever
`μ_death ≠ 0` and `0 < δ`. -/
theorem degradingCellMotion_at_tau {muDeath delta : ℝ} (hmu : muDeath ≠ 0)
    (hdelta : 0 < delta) (rn : ℝ) :
    degradingCellMotion muDeath rn (degradingCellTau muDeath delta) = delta * rn := by
  rw [degradingCellMotion_def, degradingCellTau_def]
  have harg : -muDeath * (2 * Real.log (1 / delta) / muDeath) / 2 = Real.log delta := by
    rw [one_div, Real.log_inv]
    field_simp [hmu]
  rw [harg, Real.exp_log hdelta]
  ring

/-- Matched necrotic degradation rate `μ_deg = μ_death / (2 log(1 / δ))` (`main.tex` lines
2468–2473). -/
def matchedDegradationRate (muDeath delta : ℝ) : ℝ :=
  muDeath / (2 * Real.log (1 / delta))

theorem matchedDegradationRate_def (muDeath delta : ℝ) :
    matchedDegradationRate muDeath delta = muDeath / (2 * Real.log (1 / delta)) :=
  rfl

/-- `matchedDegradationRate` equals the reciprocal inward transit time `τ⁻¹`. -/
theorem matchedDegradationRate_eq_inv_tau (muDeath delta : ℝ) :
    matchedDegradationRate muDeath delta = (degradingCellTau muDeath delta)⁻¹ := by
  rw [matchedDegradationRate_def, degradingCellTau_def, inv_div]

/-- Strict positivity of `matchedDegradationRate` for `μ_death > 0` and `0 < δ < 1`. -/
theorem matchedDegradationRate_pos {muDeath delta : ℝ} (hmu : 0 < muDeath)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    0 < matchedDegradationRate muDeath delta := by
  rw [matchedDegradationRate_eq_inv_tau]
  exact inv_pos.mpr (degradingCellTau_pos hmu hdelta0 hdelta1)

/-- Positivity witness for the paper's standard choice `μ_death = 1/2`, `δ = 1/100`. -/
theorem matchedDegradationRate_standard_pos :
    0 < matchedDegradationRate (1 / 2) (1 / 100) :=
  matchedDegradationRate_pos (by norm_num) (by norm_num) (by norm_num)

end DegradingCellMotion

/-! ### 2. Initial Exponential Growth Phase ODE (`main.tex` line 2491) -/

section InitialExponentialGrowth

/-- Initial exponential growth trajectory `r_p(t) = r_0 exp(μ_prol t / 2)` when `r_n = r_q = 0`
(`main.tex` line 2491). -/
def initialExponentialRadius (muProl r0 t : ℝ) : ℝ :=
  r0 * Real.exp (muProl * t / 2)

theorem initialExponentialRadius_def (muProl r0 t : ℝ) :
    initialExponentialRadius muProl r0 t = r0 * Real.exp (muProl * t / 2) :=
  rfl

@[simp]
theorem initialExponentialRadius_zero (muProl r0 : ℝ) :
    initialExponentialRadius muProl r0 0 = r0 := by
  simp [initialExponentialRadius_def]

/-- Strict positivity of `initialExponentialRadius` for `0 < r_0`. -/
theorem initialExponentialRadius_pos (muProl : ℝ) {r0 : ℝ} (hr0 : 0 < r0) (t : ℝ) :
    0 < initialExponentialRadius muProl r0 t := by
  rw [initialExponentialRadius_def]
  exact mul_pos hr0 (Real.exp_pos _)

/-- `initialExponentialRadius` solves the linear exponential ODE `r'(t) = (μ_prol / 2) * r(t)`. -/
theorem hasDerivAt_initialExponentialRadius (muProl r0 t : ℝ) :
    HasDerivAt (initialExponentialRadius muProl r0)
      ((muProl / 2) * initialExponentialRadius muProl r0 t) t := by
  have harg : HasDerivAt (fun s ↦ muProl * s / 2) (muProl / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul muProl).div_const 2
  refine (harg.exp.const_mul r0).congr_deriv ?_
  rw [initialExponentialRadius_def]
  ring

/-- For `μ_prol = 1`, `initialExponentialRadius 1 r0` satisfies `r_p' = radialFrontVel μ_death 0 0`
(`eq:PDE_front_velocity` when `r_n = r_q = 0`). -/
theorem initialExponentialRadius_nondim_frontVel (muDeath r0 t : ℝ) :
    HasDerivAt (initialExponentialRadius 1 r0)
      (radialFrontVel muDeath 0 0 (initialExponentialRadius 1 r0 t)) t := by
  refine (hasDerivAt_initialExponentialRadius 1 r0 t).congr_deriv ?_
  rw [radialFrontVel_def]
  by_cases hr : initialExponentialRadius 1 r0 t = 0
  · simp [hr]
  · field_simp [hr]
    ring

end InitialExponentialGrowth

/-! ### 3. Finite-Volume Upwind Advection Scheme (`eq:FV_scheme`) -/

section UpwindDensity

/-- First-order upwind face density `R_{ij}^n` (`eq:FV_scheme`): equals `ρ_i` when `p_i - p_j ≥ 0`
and `ρ_j` when `p_i - p_j < 0`. -/
def fvUpwindDensity {V : Type*} (p rho : V → ℝ) (i j : V) : ℝ :=
  if 0 ≤ p i - p j then rho i else rho j

theorem fvUpwindDensity_def {V : Type*} (p rho : V → ℝ) (i j : V) :
    fvUpwindDensity p rho i j = if 0 ≤ p i - p j then rho i else rho j :=
  rfl

@[simp]
theorem fvUpwindDensity_const {V : Type*} (p : V → ℝ) (a : ℝ) (i j : V) :
    fvUpwindDensity p (fun _ ↦ a) i j = a := by
  simp [fvUpwindDensity_def]

theorem fvUpwindDensity_of_le {V : Type*} (p rho : V → ℝ) {i j : V} (h : p j ≤ p i) :
    fvUpwindDensity p rho i j = rho i := by
  simp [fvUpwindDensity_def, sub_nonneg.mpr h]

theorem fvUpwindDensity_of_lt {V : Type*} (p rho : V → ℝ) {i j : V} (h : p i < p j) :
    fvUpwindDensity p rho i j = rho j := by
  simp [fvUpwindDensity_def, not_le.mpr (sub_neg.mpr h)]

theorem fvUpwindDensity_nonneg {V : Type*} (p rho : V → ℝ) (hrho : ∀ k, 0 ≤ rho k) (i j : V) :
    0 ≤ fvUpwindDensity p rho i j := by
  rw [fvUpwindDensity_def]
  split_ifs <;> exact hrho _

end UpwindDensity

section FiniteVolume

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upwind advective Darcy flux `w_{ij} (p_i - p_j) R_{ij}^n` from voxel `i` to voxel `j`. -/
def fvUpwindFlux (G : VoxelGrid V) (p rho : V → ℝ) (i j : V) : ℝ :=
  G.conductance i j * (p i - p j) * fvUpwindDensity p rho i j

theorem fvUpwindFlux_def (G : VoxelGrid V) (p rho : V → ℝ) (i j : V) :
    fvUpwindFlux G p rho i j = G.conductance i j * (p i - p j) * fvUpwindDensity p rho i j :=
  rfl

@[simp]
theorem fvUpwindFlux_const_one (G : VoxelGrid V) (p : V → ℝ) (i j : V) :
    fvUpwindFlux G p (fun _ ↦ 1) i j = darcyFlux G p i j := by
  rw [fvUpwindFlux_def, fvUpwindDensity_const, mul_one, darcyFlux_def]

/-- Antisymmetry of the upwind flux on a positive mesh: `fvUpwindFlux G p ρ i j =
-fvUpwindFlux G p ρ j i`. -/
theorem fvUpwindFlux_antisymm {G : VoxelGrid V} (hG : IsPositiveMesh G)
    (p rho : V → ℝ) (i j : V) :
    fvUpwindFlux G p rho i j = -fvUpwindFlux G p rho j i := by
  rw [fvUpwindFlux_def, fvUpwindFlux_def, hG.conductance_symm i j]
  rcases lt_trichotomy (p i) (p j) with hlt | heq | hgt
  · rw [fvUpwindDensity_of_lt p rho hlt, fvUpwindDensity_of_le p rho hlt.le]
    ring
  · simp [heq]
  · rw [fvUpwindDensity_of_le p rho hgt.le, fvUpwindDensity_of_lt p rho hgt]
    ring

/-- Repaired deterministic finite-volume upwind drift
`(1 / V_i) ∑_j w_{ij} (p_j - p_i) R_{ij}^n + γ_i`, discretizing `-∇·(v ρ) + Γ` with `v = -∇p`. -/
def fvDrift (G : VoxelGrid V) (p rho gamma : V → ℝ) (i : V) : ℝ :=
  (1 / G.voxelArea i) * (∑ j : V, G.conductance i j * (p j - p i) * fvUpwindDensity p rho i j) +
    gamma i

theorem fvDrift_def (G : VoxelGrid V) (p rho gamma : V → ℝ) (i : V) :
    fvDrift G p rho gamma i =
      (1 / G.voxelArea i) *
        (∑ j : V, G.conductance i j * (p j - p i) * fvUpwindDensity p rho i j) + gamma i :=
  rfl

/-- Printed finite-volume drift from `eq:FV_scheme` (`main.tex` line 2360), with a negative sign
on the advective flux sum `-(1 / V_i) ∑_j w_{ij} (p_j - p_i) R_{ij}^n + γ_i`. -/
def fvDriftPrinted (G : VoxelGrid V) (p rho gamma : V → ℝ) (i : V) : ℝ :=
  -(1 / G.voxelArea i) * (∑ j : V, G.conductance i j * (p j - p i) * fvUpwindDensity p rho i j) +
    gamma i

theorem fvDriftPrinted_def (G : VoxelGrid V) (p rho gamma : V → ℝ) (i : V) :
    fvDriftPrinted G p rho gamma i =
      -(1 / G.voxelArea i) *
        (∑ j : V, G.conductance i j * (p j - p i) * fvUpwindDensity p rho i j) + gamma i :=
  rfl

/-- Explicit Euler / stochastic finite-volume step `ρ_i^{n+1} = ρ_i^n + Δt F_i^n + noise_i`
using the repaired drift `fvDrift`. -/
def fvStep (G : VoxelGrid V) (dt : ℝ) (p rho gamma noise : V → ℝ) (i : V) : ℝ :=
  rho i + dt * fvDrift G p rho gamma i + noise i

theorem fvStep_def (G : VoxelGrid V) (dt : ℝ) (p rho gamma noise : V → ℝ) (i : V) :
    fvStep G dt p rho gamma noise i = rho i + dt * fvDrift G p rho gamma i + noise i :=
  rfl

@[simp]
theorem fvStep_zero_noise (G : VoxelGrid V) (dt : ℝ) (p rho gamma : V → ℝ) (i : V) :
    fvStep G dt p rho gamma 0 i = rho i + dt * fvDrift G p rho gamma i := by
  simp [fvStep_def]

/-- Expresses `fvDrift` as negative net outgoing `fvUpwindFlux` per unit area plus `γ_i`. -/
theorem fvDrift_eq_neg_sum_flux (G : VoxelGrid V) (p rho gamma : V → ℝ) (i : V) :
    fvDrift G p rho gamma i =
      -(1 / G.voxelArea i) * (∑ j : V, fvUpwindFlux G p rho i j) + gamma i := by
  rw [fvDrift_def]
  have hsum : (∑ j : V, G.conductance i j * (p j - p i) * fvUpwindDensity p rho i j) =
      -(∑ j : V, fvUpwindFlux G p rho i j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fvUpwindFlux_def]
    ring
  rw [hsum]
  ring

/-- **Discrete mass balance**: under `IsPositiveMesh G`, global advective fluxes cancel so
`∑ i, V_i * fvDrift G p ρ γ i = ∑ i, V_i * γ_i` (exact conservation when `γ = 0`). -/
theorem sum_voxelArea_mul_fvDrift_eq {G : VoxelGrid V} (hG : IsPositiveMesh G)
    (p rho gamma : V → ℝ) :
    ∑ i : V, G.voxelArea i * fvDrift G p rho gamma i = ∑ i : V, G.voxelArea i * gamma i := by
  have hterm : ∀ i : V, G.voxelArea i * fvDrift G p rho gamma i =
      -(∑ j : V, fvUpwindFlux G p rho i j) + G.voxelArea i * gamma i := fun i ↦ by
    have hV : G.voxelArea i ≠ 0 := (hG.voxelArea_pos i).ne'
    rw [fvDrift_eq_neg_sum_flux]
    field_simp [hV]
  have hflux0 : ∑ i : V, ∑ j : V, fvUpwindFlux G p rho i j = 0 := by
    have hswap : ∑ i : V, ∑ j : V, fvUpwindFlux G p rho i j =
        -(∑ i : V, ∑ j : V, fvUpwindFlux G p rho i j) := by
      calc ∑ i : V, ∑ j : V, fvUpwindFlux G p rho i j
          = ∑ j : V, ∑ i : V, fvUpwindFlux G p rho i j := Finset.sum_comm
        _ = ∑ j : V, ∑ i : V, (-fvUpwindFlux G p rho j i) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            exact fvUpwindFlux_antisymm hG p rho i j
        _ = -(∑ j : V, ∑ i : V, fvUpwindFlux G p rho j i) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, hflux0, neg_zero, zero_add]

/-- Discrete mass balance over one `fvStep`: `∑ V_i ρ_i^{n+1} - ∑ V_i ρ_i^n = Δt ∑ V_i γ_i +
∑ V_i noise_i`. -/
theorem sum_voxelArea_mul_fvStep_sub_eq {G : VoxelGrid V} (hG : IsPositiveMesh G)
    (dt : ℝ) (p rho gamma noise : V → ℝ) :
    (∑ i : V, G.voxelArea i * fvStep G dt p rho gamma noise i) -
        (∑ i : V, G.voxelArea i * rho i) =
      dt * (∑ i : V, G.voxelArea i * gamma i) + ∑ i : V, G.voxelArea i * noise i := by
  have hstep : ∑ i : V, G.voxelArea i * fvStep G dt p rho gamma noise i =
      (∑ i : V, G.voxelArea i * rho i) +
        dt * (∑ i : V, G.voxelArea i * fvDrift G p rho gamma i) +
        ∑ i : V, G.voxelArea i * noise i := by
    simp only [fvStep_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))
  rw [hstep, sum_voxelArea_mul_fvDrift_eq hG]
  ring

/-- For constant unit density `ρ ≡ 1`, `fvDrift` equals `-(1 / V_i) (L p)_i + γ_i`. -/
theorem fvDrift_const_one (G : VoxelGrid V) (p gamma : V → ℝ) (i : V) :
    fvDrift G p (fun _ ↦ 1) gamma i =
      -(1 / G.voxelArea i) * G.discreteLaplacian p i + gamma i := by
  rw [fvDrift_eq_neg_sum_flux, discreteLaplacian_eq_sum_darcyFlux]
  simp only [fvUpwindFlux_const_one]

/-- For constant unit density `ρ ≡ 1`, the printed drift `fvDriftPrinted` evaluates to
`+(1 / V_i) (L p)_i + γ_i`. -/
theorem fvDriftPrinted_const_one (G : VoxelGrid V) (p gamma : V → ℝ) (i : V) :
    fvDriftPrinted G p (fun _ ↦ 1) gamma i =
      (1 / G.voxelArea i) * G.discreteLaplacian p i + gamma i := by
  rw [fvDriftPrinted_def, VoxelGrid.discreteLaplacian_def]
  have hsum : (∑ j : V, G.conductance i j * (p j - p i) * fvUpwindDensity p (fun _ ↦ 1) i j) =
      -(∑ j : V, G.conductance i j * (p i - p j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fvUpwindDensity_const]
    ring
  rw [hsum]
  ring

/-- **Constant-density equilibrium preservation**: if `ρ ≡ 1`, `V_i ≠ 0`, and
`(L p)_i = V_i * γ_i` (discretizing `-Δ p = Γ`), then `fvDrift G p (fun _ ↦ 1) γ i = 0`. -/
theorem fvDrift_const_one_eq_zero {G : VoxelGrid V} {p gamma : V → ℝ} {i : V}
    (hV : G.voxelArea i ≠ 0) (hpde : G.discreteLaplacian p i = G.voxelArea i * gamma i) :
    fvDrift G p (fun _ ↦ 1) gamma i = 0 := by
  rw [fvDrift_const_one, hpde]
  field_simp [hV]
  ring

/-- **Nonnegativity / CFL preservation**: assuming nonnegative conductances `0 ≤ w_{ij}`,
`0 < V_i`, `0 ≤ ρ`, `0 ≤ γ_i`, `0 ≤ Δt`, and the explicit CFL condition
`Δt ∑_j w_{ij} max(p_i - p_j, 0) ≤ V_i`, the deterministic update `ρ_i + Δt * fvDrift` stays
nonnegative. -/
theorem fvDrift_cfl_nonneg {G : VoxelGrid V} {dt : ℝ} {p rho gamma : V → ℝ} {i : V}
    (hcond : ∀ j, 0 ≤ G.conductance i j) (hV : 0 < G.voxelArea i)
    (hrho : ∀ j, 0 ≤ rho j) (hdt : 0 ≤ dt) (hgamma : 0 ≤ gamma i)
    (hcfl : dt * (∑ j : V, G.conductance i j * max (p i - p j) 0) ≤ G.voxelArea i) :
    0 ≤ rho i + dt * fvDrift G p rho gamma i := by
  have hterm : ∀ j : V,
      -(G.conductance i j * max (p i - p j) 0) * rho i ≤
        G.conductance i j * (p j - p i) * fvUpwindDensity p rho i j := fun j ↦ by
    by_cases hp : 0 ≤ p i - p j
    · rw [fvUpwindDensity_of_le p rho (sub_nonneg.mp hp), max_eq_left hp]
      linarith
    · have hp' : p i < p j := sub_neg.mp (not_le.mp hp)
      rw [fvUpwindDensity_of_lt p rho hp', max_eq_right (not_le.mp hp).le]
      simp only [mul_zero, neg_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (hcond j) (sub_nonneg.mpr hp'.le)) (hrho j)
  have hsum : -(∑ j : V, G.conductance i j * max (p i - p j) 0) * rho i ≤
      ∑ j : V, G.conductance i j * (p j - p i) * fvUpwindDensity p rho i j := by
    calc -(∑ j : V, G.conductance i j * max (p i - p j) 0) * rho i
        = ∑ j : V, -(G.conductance i j * max (p i - p j) 0) * rho i := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j : V, G.conductance i j * (p j - p i) * fvUpwindDensity p rho i j :=
          Finset.sum_le_sum fun j _ ↦ hterm j
  have hcoeff : 0 ≤ dt * (1 / G.voxelArea i) := by positivity
  have hadv := mul_le_mul_of_nonneg_left hsum hcoeff
  have hrem : 0 ≤ (1 - dt * (1 / G.voxelArea i) *
      (∑ j : V, G.conductance i j * max (p i - p j) 0)) * rho i := by
    have h1 : dt * (1 / G.voxelArea i) * (∑ j : V, G.conductance i j * max (p i - p j) 0) ≤ 1 := by
      rw [show dt * (1 / G.voxelArea i) * (∑ j : V, G.conductance i j * max (p i - p j) 0) =
        (dt * (∑ j : V, G.conductance i j * max (p i - p j) 0)) / G.voxelArea i by ring,
        div_le_one hV]
      exact hcfl
    exact mul_nonneg (sub_nonneg.mpr h1) (hrho i)
  have hsrc : 0 ≤ dt * gamma i := mul_nonneg hdt hgamma
  rw [fvDrift_def]
  linarith

/-- Nonnegativity of `fvStep` with zero noise under the explicit CFL condition. -/
theorem fvStep_zero_noise_cfl_nonneg {G : VoxelGrid V} {dt : ℝ} {p rho gamma : V → ℝ} {i : V}
    (hcond : ∀ j, 0 ≤ G.conductance i j) (hV : 0 < G.voxelArea i)
    (hrho : ∀ j, 0 ≤ rho j) (hdt : 0 ≤ dt) (hgamma : 0 ≤ gamma i)
    (hcfl : dt * (∑ j : V, G.conductance i j * max (p i - p j) 0) ≤ G.voxelArea i) :
    0 ≤ fvStep G dt p rho gamma 0 i := by
  rw [fvStep_zero_noise]
  exact fvDrift_cfl_nonneg hcond hV hrho hdt hgamma hcfl

end FiniteVolume

/-! ### 4. Source Erratum 3 (`main.tex` line 2360, `eq:FV_scheme`) -/

section Erratum3

/-- **Erratum 3, Part (a) (repaired compatibility)**: on `lineFourGrid` with `lineFourPressure`,
constant unit density `ρ ≡ 1` and pressure-matched source `Γ_i = s(u_i) / V_i` give zero
repaired drift at the doubly occupied voxel `1`. -/
theorem erratum_3_const_density_drift_zero :
    fvDrift lineFourGrid lineFourPressure (fun _ ↦ 1)
      (fun i ↦ (lineFourState i).pressureSource / lineFourGrid.voxelArea i) 1 = 0 := by
  have hlap : lineFourGrid.discreteLaplacian lineFourPressure 1 =
      (lineFourState 1).pressureSource :=
    isDiscretePressure_lineFour.1 1 (by simp)
  have hV : lineFourGrid.voxelArea 1 ≠ 0 := (isPositiveMesh_lineFourGrid.voxelArea_pos 1).ne'
  refine fvDrift_const_one_eq_zero hV ?_
  rw [hlap]
  field_simp [hV]

/-- **Erratum 3, Part (a) (printed compatibility violation)**: on `lineFourGrid` with
`lineFourPressure`, the printed formula `fvDriftPrinted` evaluates to `100 ≠ 0` at voxel `1`
for constant unit density `ρ ≡ 1` and `Γ_i = s(u_i) / V_i`. -/
theorem erratum_3_printed_const_density_drift_mismatch :
    fvDriftPrinted lineFourGrid lineFourPressure (fun _ ↦ 1)
        (fun i ↦ (lineFourState i).pressureSource / lineFourGrid.voxelArea i) 1 = 100 ∧
      fvDriftPrinted lineFourGrid lineFourPressure (fun _ ↦ 1)
        (fun i ↦ (lineFourState i).pressureSource / lineFourGrid.voxelArea i) 1 ≠ 0 := by
  have hlap : lineFourGrid.discreteLaplacian lineFourPressure 1 =
      (lineFourState 1).pressureSource :=
    isDiscretePressure_lineFour.1 1 (by simp)
  rw [fvDriftPrinted_const_one, hlap]
  simp only [lineFourGrid_voxelArea, lineFourState_one, CellState.pressureSource_doubly]
  norm_num

/-- **Erratum 3, Part (b) (printed uphill negativity)**: for `ρ = ![1, 1, 0, 0]` (`Γ = 0`) on
`lineFourGrid` with `lineFourPressure`, the printed scheme drives empty lower-pressure voxel `2`
strictly negative for every `Δt > 0`. -/
theorem erratum_3_printed_uphill_negativity :
    let rho : Fin 4 → ℝ := ![1, 1, 0, 0]
    ∀ {dt : ℝ}, 0 < dt →
      rho 2 + dt * fvDriftPrinted lineFourGrid lineFourPressure rho 0 2 < 0 := by
  intro rho dt hdt
  have hdrift : fvDriftPrinted lineFourGrid lineFourPressure rho 0 2 = -50 := by
    rw [fvDriftPrinted_def, Fin.sum_univ_four]
    simp only [rho, lineFourGrid_voxelArea, lineFourGrid_conductance, lineFourAdj_iff,
      lineFourPressure_zero, lineFourPressure_one, lineFourPressure_two, lineFourPressure_three,
      fvUpwindDensity_def, Pi.zero_apply]
    norm_num
  have hrho2 : rho 2 = 0 := by simp [rho]
  rw [hrho2, hdrift]
  linarith

/-- **Erratum 3, Part (b) (repaired CFL nonnegativity)**: for `ρ = ![1, 1, 0, 0]` (`Γ = 0`) on
`lineFourGrid` with `lineFourPressure`, the repaired drift preserves `0 ≤ ρ_i + Δt * fvDrift` for
all `i : Fin 4` across the full CFL range `0 ≤ Δt ≤ 1 / 50`. -/
theorem erratum_3_repaired_cfl_nonneg :
    let rho : Fin 4 → ℝ := ![1, 1, 0, 0]
    ∀ {dt : ℝ}, 0 ≤ dt → dt ≤ 1 / 50 → ∀ i : Fin 4,
      0 ≤ rho i + dt * fvDrift lineFourGrid lineFourPressure rho 0 i := by
  intro rho dt hdt0 hdt_cfl i
  have hrho : ∀ j : Fin 4, 0 ≤ rho j := fun j ↦ by
    fin_cases j <;> simp [rho]
  have hsum_le : ∑ j : Fin 4,
      lineFourGrid.conductance i j * max (lineFourPressure i - lineFourPressure j) 0 ≤ 1 := by
    fin_cases i <;>
    · rw [Fin.sum_univ_four]
      simp only [lineFourGrid_conductance, lineFourAdj_iff,
        lineFourPressure_zero, lineFourPressure_one, lineFourPressure_two, lineFourPressure_three]
      norm_num
  have hcfl : dt * (∑ j : Fin 4,
      lineFourGrid.conductance i j * max (lineFourPressure i - lineFourPressure j) 0) ≤
      lineFourGrid.voxelArea i := by
    rw [lineFourGrid_voxelArea]
    nlinarith
  exact fvDrift_cfl_nonneg (isPositiveMesh_lineFourGrid.conductance_nonneg i)
    (isPositiveMesh_lineFourGrid.voxelArea_pos i) hrho hdt0 le_rfl hcfl

/-- Combined Erratum 3 witness on the positive 4-voxel mesh `lineFourGrid` and discrete pressure
solution `lineFourPressure`, bundling both the constant-density compatibility failure and uphill
negativity under the printed formula `fvDriftPrinted` alongside positivity/compatibility for the
repaired `fvDrift`. -/
theorem erratum_3_fv_scheme_counterexample :
    IsPositiveMesh lineFourGrid ∧
      IsDiscretePressure lineFourGrid lineFourState lineFourPressure
        (fun _ ↦ 0) (fun _ ↦ 0) table41StdParams.sigma ∧
      fvDrift lineFourGrid lineFourPressure (fun _ ↦ 1)
        (fun i ↦ (lineFourState i).pressureSource / lineFourGrid.voxelArea i) 1 = 0 ∧
      fvDriftPrinted lineFourGrid lineFourPressure (fun _ ↦ 1)
        (fun i ↦ (lineFourState i).pressureSource / lineFourGrid.voxelArea i) 1 = 100 ∧
      (∀ {dt : ℝ}, 0 < dt →
        (![1, 1, 0, 0] : Fin 4 → ℝ) 2 +
          dt * fvDriftPrinted lineFourGrid lineFourPressure ![1, 1, 0, 0] 0 2 < 0) ∧
      (∀ {dt : ℝ}, 0 ≤ dt → dt ≤ 1 / 50 → ∀ i : Fin 4,
        0 ≤ (![1, 1, 0, 0] : Fin 4 → ℝ) i +
          dt * fvDrift lineFourGrid lineFourPressure ![1, 1, 0, 0] 0 i) :=
  ⟨isPositiveMesh_lineFourGrid, isDiscretePressure_lineFour,
    erratum_3_const_density_drift_zero,
    erratum_3_printed_const_density_drift_mismatch.1,
    fun hdt ↦ erratum_3_printed_uphill_negativity hdt,
    fun hdt0 hdt1 i ↦ erratum_3_repaired_cfl_nonneg hdt0 hdt1 i⟩

end Erratum3

/-! ### 5. Effective Parameter Consistency (`tab:PDE_parameters_numerical`) -/

section EffectiveParameters

/-- Standard effective dimensionless PDE parameters from Table 4.1
(`tab:PDE_parameters_numerical`, `main.tex` lines 1418–1439, 2494–2505) at `σ = 2 · 10⁻³`. -/
def table41EffectivePdeParams : TumorParams where
  d := 1
  dExt := 1
  lam := 23 / 20
  cOut := 1
  muProl := 1
  muDeath := 27 / 20
  kappaProl := 47 / 50
  kappaDeath := 93 / 100
  sigma := 1 / 500

@[simp] theorem table41EffectivePdeParams_d : table41EffectivePdeParams.d = 1 := rfl
@[simp] theorem table41EffectivePdeParams_dExt : table41EffectivePdeParams.dExt = 1 := rfl
@[simp] theorem table41EffectivePdeParams_lam : table41EffectivePdeParams.lam = 23 / 20 := rfl
@[simp] theorem table41EffectivePdeParams_cOut : table41EffectivePdeParams.cOut = 1 := rfl
@[simp] theorem table41EffectivePdeParams_muProl : table41EffectivePdeParams.muProl = 1 := rfl
@[simp] theorem table41EffectivePdeParams_muDeath :
    table41EffectivePdeParams.muDeath = 27 / 20 := rfl
@[simp] theorem table41EffectivePdeParams_kappaProl :
    table41EffectivePdeParams.kappaProl = 47 / 50 := rfl
@[simp] theorem table41EffectivePdeParams_kappaDeath :
    table41EffectivePdeParams.kappaDeath = 93 / 100 := rfl
@[simp] theorem table41EffectivePdeParams_sigma : table41EffectivePdeParams.sigma = 1 / 500 := rfl

/-- `table41EffectivePdeParams` coincides with `standardTableParams`. -/
theorem table41EffectivePdeParams_eq_standardTableParams :
    table41EffectivePdeParams = standardTableParams := by
  ext <;> simp

/-- `table41EffectivePdeParams` satisfies all positivity and threshold ordering constraints. -/
theorem table41EffectivePdeParams_isPositive : table41EffectivePdeParams.IsPositive := by
  rw [TumorParams.isPositive_iff]
  norm_num

/-- Effective dimensionless PDE parameters for the thinner proliferating-rim spatial experiments
(`main.tex` lines 1761–1764, 1825–1830, 2505–2507), parameterized by surface tension `σ`. -/
def variousSpatialParams (sigma : ℝ) : TumorParams where
  d := 1
  dExt := 1
  lam := 11 / 10
  cOut := 1
  muProl := 1
  muDeath := 1
  kappaProl := 47 / 50
  kappaDeath := 23 / 25
  sigma := sigma

@[simp] theorem variousSpatialParams_d (s : ℝ) : (variousSpatialParams s).d = 1 := rfl
@[simp] theorem variousSpatialParams_dExt (s : ℝ) : (variousSpatialParams s).dExt = 1 := rfl
@[simp] theorem variousSpatialParams_lam (s : ℝ) : (variousSpatialParams s).lam = 11 / 10 := rfl
@[simp] theorem variousSpatialParams_cOut (s : ℝ) : (variousSpatialParams s).cOut = 1 := rfl
@[simp] theorem variousSpatialParams_muProl (s : ℝ) : (variousSpatialParams s).muProl = 1 := rfl
@[simp] theorem variousSpatialParams_muDeath (s : ℝ) : (variousSpatialParams s).muDeath = 1 := rfl
@[simp] theorem variousSpatialParams_kappaProl (s : ℝ) :
    (variousSpatialParams s).kappaProl = 47 / 50 := rfl
@[simp] theorem variousSpatialParams_kappaDeath (s : ℝ) :
    (variousSpatialParams s).kappaDeath = 23 / 25 := rfl
@[simp] theorem variousSpatialParams_sigma (s : ℝ) : (variousSpatialParams s).sigma = s := rfl

/-- `variousSpatialParams σ` satisfies `TumorParams.IsPositive` whenever `0 ≤ σ`. -/
theorem variousSpatialParams_isPositive {s : ℝ} (hs : 0 ≤ s) :
    (variousSpatialParams s).IsPositive := by
  rw [TumorParams.isPositive_iff]
  simp only [variousSpatialParams_d, variousSpatialParams_dExt, variousSpatialParams_lam,
    variousSpatialParams_cOut, variousSpatialParams_muProl, variousSpatialParams_muDeath,
    variousSpatialParams_kappaProl, variousSpatialParams_kappaDeath, variousSpatialParams_sigma]
  norm_num [hs]

/-- Effective dimensionless PDE parameters for the thin-rim spatial experiment at `σ = 2 · 10⁻³`
(`main.tex` lines 1761–1764, 1825–1830). -/
def variousSpatialEffectivePdeParams : TumorParams :=
  variousSpatialParams (1 / 500)

theorem variousSpatialEffectivePdeParams_def :
    variousSpatialEffectivePdeParams = variousSpatialParams (1 / 500) :=
  rfl

/-- `variousSpatialEffectivePdeParams` satisfies `TumorParams.IsPositive`. -/
theorem variousSpatialEffectivePdeParams_isPositive :
    variousSpatialEffectivePdeParams.IsPositive :=
  variousSpatialParams_isPositive (by norm_num)

/-- Pre-nondimensionalized effective dimensional parameter bundle matching `μ_prol_bar = 10 / 27`
(`1 / 2.7`) and `μ_death = 1 / 2` (`main.tex` lines 2494–2496). -/
def table41DimEffectiveParams : TumorParams where
  d := 1
  dExt := 1
  lam := 23 / 20
  cOut := 1
  muProl := 10 / 27
  muDeath := 1 / 2
  kappaProl := 47 / 50
  kappaDeath := 93 / 100
  sigma := 1 / 1350

@[simp] theorem table41DimEffectiveParams_d : table41DimEffectiveParams.d = 1 := rfl
@[simp] theorem table41DimEffectiveParams_dExt : table41DimEffectiveParams.dExt = 1 := rfl
@[simp] theorem table41DimEffectiveParams_lam : table41DimEffectiveParams.lam = 23 / 20 := rfl
@[simp] theorem table41DimEffectiveParams_cOut : table41DimEffectiveParams.cOut = 1 := rfl
@[simp] theorem table41DimEffectiveParams_muProl :
    table41DimEffectiveParams.muProl = 10 / 27 := rfl
@[simp] theorem table41DimEffectiveParams_muDeath :
    table41DimEffectiveParams.muDeath = 1 / 2 := rfl
@[simp] theorem table41DimEffectiveParams_kappaProl :
    table41DimEffectiveParams.kappaProl = 47 / 50 := rfl
@[simp] theorem table41DimEffectiveParams_kappaDeath :
    table41DimEffectiveParams.kappaDeath = 93 / 100 := rfl
@[simp] theorem table41DimEffectiveParams_sigma :
    table41DimEffectiveParams.sigma = 1 / 1350 := rfl

/-- `table41DimEffectiveParams` satisfies `TumorParams.IsPositive`. -/
theorem table41DimEffectiveParams_isPositive : table41DimEffectiveParams.IsPositive := by
  rw [TumorParams.isPositive_iff]
  norm_num

/-- Effective proliferation scaling consistency (`main.tex` lines 2494–2496): if a dimensional
parameter set has `μ_prol = 10 / 27` (`1 / 2.7`) and `μ_death = 1 / 2`, nondimensionalizing via
`nondimParams` yields `μ_death = 27 / 20` (`1.35`). -/
theorem nondimParams_muDeath_effective {par : TumorParams}
    (hprol : par.muProl = 10 / 27) (hdeath : par.muDeath = 1 / 2) (R : ℝ) :
    (nondimParams par R).muDeath = 27 / 20 := by
  rw [nondimParams_muDeath, hprol, hdeath]
  norm_num

/-- Nondimensionalizing `table41DimEffectiveParams` at unit outer radius `R = 1` recovers
`table41EffectivePdeParams`. -/
theorem nondimParams_table41DimEffectiveParams :
    nondimParams table41DimEffectiveParams 1 = table41EffectivePdeParams := by
  ext <;> simp <;> norm_num

end EffectiveParameters

end Papers.arxiv_2309_07889

end
