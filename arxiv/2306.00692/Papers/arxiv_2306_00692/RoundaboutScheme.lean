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

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Papers.arxiv_2306_00692.EquilibriumVelocity
public import Papers.arxiv_2306_00692.WaveHyperbolicity
public import Papers.arxiv_2306_00692.RoeEntropySplitting

/-!
# Roundabout Numerical Setup, Periodic Conservation, and CFL Verification

Formalization of the numerical simulation setup, periodic roundabout initial conditions, discrete
mass conservation, and CFL stability verification for the 200 m circular road experiments of
Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using
Proportional Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Grid, time-step, and boundary-proportion degeneracy**: simulation domain parameters
   (`roundaboutRoadLength`, `roundaboutSpaceStep`, `roundaboutTimeStep`, `roundaboutSimTime`,
   `roundaboutCellCount`, `roundaboutStepCount`), exact mesh and time-horizon consistency
   identities, and boundary-proportion singularity witnesses at $\delta = 0$ and $\delta = 1$.
2. **Initial total density profiles**: piecewise freeway profile `freewayInitialTotalDensity` and
   three-regime congested profile `congestedInitialTotalDensity`, with exact branch evaluations,
   positivity, and uniform upper bounds.
3. **Periodic 40-cell roundabout initial conservative states**: `roundaboutInitialState`,
   `freewayInitialState`, and `congestedInitialState`, periodicity, membership in `arPosCone`,
   exact initial equilibrium speed positivity (`AO < 0.74`) on `tableOneGeometry` at
   $\delta = 1 / 5$ and $\delta = 9 / 10$, and vanishing of `arSource` at equilibrium initial
   states.
4. **Periodic 40-cell discrete mass conservation**: exact conservation of motorcycle and car mass
   over `Finset.Icc 0 39` under `arSplitUpdate` for both `arRoeWaveFlux` and the entropy-fixed
   centered matrix flux `roeCenteredMatrixFlux (arFlux cfg) (arEntropyRoeMatrix cfg ...)`.
5. **CFL stability verification**: equivalence `satisfiesCFLCondition_roundabout_iff`, uniform
   characteristic speed bound `abs_arEigenvalue_le_fourteen_of_tableOne_eq` for
   $\delta \in \{1 / 5, 9 / 10\}$ and $0 \le \rho \le 0.6$, and concrete CFL verification
   `SatisfiesCFLCondition roundaboutTimeStep roundaboutSpaceStep 14 (1 / 5)`.

## Main declarations

- `Papers.arxiv_2306_00692.roundaboutRoadLength`,
  `Papers.arxiv_2306_00692.roundaboutSpaceStep`,
  `Papers.arxiv_2306_00692.roundaboutTimeStep`,
  `Papers.arxiv_2306_00692.roundaboutSimTime`,
  `Papers.arxiv_2306_00692.roundaboutCellCount`,
  `Papers.arxiv_2306_00692.roundaboutStepCount`,
  `Papers.arxiv_2306_00692.not_isPhysical_tableOneGeometry_zero`,
  `Papers.arxiv_2306_00692.not_isPhysical_tableOneGeometry_one`.
- `Papers.arxiv_2306_00692.freewayInitialTotalDensity`,
  `Papers.arxiv_2306_00692.congestedInitialTotalDensity`,
  `Papers.arxiv_2306_00692.roundaboutInitialState`,
  `Papers.arxiv_2306_00692.freewayInitialState`,
  `Papers.arxiv_2306_00692.congestedInitialState`,
  `Papers.arxiv_2306_00692.roundaboutInitialState_periodic`,
  `Papers.arxiv_2306_00692.roundaboutInitialState_mem_arPosCone`,
  `Papers.arxiv_2306_00692.freewayInitialState_mem_arPosCone_tableOne`,
  `Papers.arxiv_2306_00692.congestedInitialState_mem_arPosCone_tableOne`.
- `Papers.arxiv_2306_00692.sum_Icc_arSplitUpdate_roundabout_freeway`,
  `Papers.arxiv_2306_00692.sum_Icc_arSplitUpdate_roundabout_congested`.
- `Papers.arxiv_2306_00692.satisfiesCFLCondition_roundabout_iff`,
  `Papers.arxiv_2306_00692.abs_arEigenvalue_le_fourteen_of_tableOne_eq`,
  `Papers.arxiv_2306_00692.satisfiesCFLCondition_roundabout_fourteen_fifth`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 6 (`Numerical results`,
  lines 707–1046) and Table `\label{ParameterValues}` (lines 710–735).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open NumericalAnalysis.FiniteVolume

/-! ### 1. Grid Parameters, Time Horizon, and Boundary-Proportion Singularity -/

/-- Length $L = 200\text{ m}$ of the periodic circular roundabout road. -/
def roundaboutRoadLength : ℝ := 200

/-- Spatial grid spacing $\Delta x = 5\text{ m}$ used in the roundabout simulations. -/
def roundaboutSpaceStep : ℝ := 5

/-- Time step $\Delta t = 0.05\text{ s}$ used in the explicit Roe roundabout simulations. -/
def roundaboutTimeStep : ℝ := 0.05

/-- Total simulation horizon $T = 60\text{ s}$ for the roundabout experiments. -/
def roundaboutSimTime : ℝ := 60

/-- Number of spatial cells $J = 40$ partitioning the $200\text{ m}$ circular road at width
$5\text{ m}$. -/
def roundaboutCellCount : ℕ := 40

/-- Number of time steps $N = 1200$ reaching $T = 60\text{ s}$ at step size $\Delta t = 0.05$. -/
def roundaboutStepCount : ℕ := 1200

theorem roundaboutRoadLength_def : roundaboutRoadLength = 200 := rfl
theorem roundaboutSpaceStep_def : roundaboutSpaceStep = 5 := rfl
theorem roundaboutTimeStep_def : roundaboutTimeStep = 0.05 := rfl
theorem roundaboutSimTime_def : roundaboutSimTime = 60 := rfl
theorem roundaboutCellCount_def : roundaboutCellCount = 40 := rfl
theorem roundaboutStepCount_def : roundaboutStepCount = 1200 := rfl

/-- Positivity of the roundabout road length. -/
theorem roundaboutRoadLength_pos : 0 < roundaboutRoadLength := by
  rw [roundaboutRoadLength_def]; norm_num

/-- Positivity of the spatial mesh step. -/
theorem roundaboutSpaceStep_pos : 0 < roundaboutSpaceStep := by
  rw [roundaboutSpaceStep_def]; norm_num

/-- Positivity of the simulation time step. -/
theorem roundaboutTimeStep_pos : 0 < roundaboutTimeStep := by
  rw [roundaboutTimeStep_def]; norm_num

/-- Positivity of the simulation horizon. -/
theorem roundaboutSimTime_pos : 0 < roundaboutSimTime := by
  rw [roundaboutSimTime_def]; norm_num

/-- Positivity of the roundabout cell count. -/
theorem roundaboutCellCount_pos : 0 < roundaboutCellCount := by
  rw [roundaboutCellCount_def]; norm_num

/-- Positivity of the simulation step count. -/
theorem roundaboutStepCount_pos : 0 < roundaboutStepCount := by
  rw [roundaboutStepCount_def]; norm_num

/-- Exact spatial mesh consistency identity $J\,\Delta x = L$ ($40 \times 5 = 200\text{ m}$). -/
theorem roundaboutCellCount_mul_spaceStep :
    (roundaboutCellCount : ℝ) * roundaboutSpaceStep = roundaboutRoadLength := by
  rw [roundaboutCellCount_def, roundaboutSpaceStep_def, roundaboutRoadLength_def]
  norm_num

/-- The cell center at index $J = 40$ coincides with the roundabout perimeter $L = 200\text{ m}$. -/
theorem cellCenter_roundaboutCellCount :
    cellCenter roundaboutSpaceStep (roundaboutCellCount : ℤ) = roundaboutRoadLength := by
  rw [cellCenter_def, Int.cast_natCast, roundaboutCellCount_mul_spaceStep]

/-- Exact time-horizon consistency identity $t_{1200} = 1200 \cdot 0.05 = 60\text{ s}$. -/
theorem timePoint_roundaboutTimeStep_stepCount :
    timePoint roundaboutTimeStep roundaboutStepCount = roundaboutSimTime := by
  rw [timePoint_def, roundaboutStepCount_def, roundaboutTimeStep_def, roundaboutSimTime_def]
  norm_num

/-- Exact discrete time indices corresponding to the simulation snapshots at $0\text{ s}$,
$1\text{ s}$, $20\text{ s}$, $40\text{ s}$, and $60\text{ s}$. -/
theorem timePoint_roundaboutCheckpoints :
    timePoint roundaboutTimeStep 0 = 0 ∧
      timePoint roundaboutTimeStep 20 = 1 ∧
      timePoint roundaboutTimeStep 400 = 20 ∧
      timePoint roundaboutTimeStep 800 = 40 ∧
      timePoint roundaboutTimeStep 1200 = 60 := by
  simp only [timePoint_def, roundaboutTimeStep_def]
  norm_num

/-- Boundary-proportion singularity at $\delta = 0$: `tableOneGeometry 0` fails physical
admissibility because the motorcycle proportion vanishes. -/
theorem not_isPhysical_tableOneGeometry_zero : ¬ (tableOneGeometry 0).IsPhysical := by
  intro h
  have hpos : (0 : ℝ) < (tableOneGeometry 0).motoProp := h.motoProp_pos
  rw [tableOneGeometry_motoProp] at hpos
  exact lt_irrefl 0 hpos

/-- Boundary-proportion singularity at $\delta = 1$: `tableOneGeometry 1` fails physical
admissibility because the car proportion $1 - \delta$ vanishes. -/
theorem not_isPhysical_tableOneGeometry_one : ¬ (tableOneGeometry 1).IsPhysical := by
  intro h
  have hlt : (tableOneGeometry 1).motoProp < 1 := h.motoProp_lt_one
  rw [tableOneGeometry_motoProp] at hlt
  exact lt_irrefl 1 hlt

/-- At $\delta = 0$, the denominator $W \delta$ of the motorcycle area-occupancy factor $\psi_m$
vanishes identically. -/
theorem psiMoto_denom_tableOne_zero :
    (tableOneGeometry 0).roadWidth * (tableOneGeometry 0).motoProp = 0 := by
  rw [tableOneGeometry_roadWidth, tableOneGeometry_motoProp]
  norm_num

/-- At $\delta = 1$, the denominator $W (1 - \delta)$ of the car area-occupancy factor $\psi_c$
vanishes identically. -/
theorem psiCar_denom_tableOne_one :
    (tableOneGeometry 1).roadWidth * (1 - (tableOneGeometry 1).motoProp) = 0 := by
  rw [tableOneGeometry_roadWidth, tableOneGeometry_motoProp]
  norm_num

/-- Totalized evaluation of `psiMoto` at the singular endpoint $\delta = 0$ collapses to zero. -/
theorem psiMoto_tableOne_zero : psiMoto (tableOneGeometry 0) = 0 := by
  rw [psiMoto_def, tableOneGeometry_motoProp]
  norm_num

/-- Totalized evaluation of `psiCar` at the singular endpoint $\delta = 1$ collapses to zero. -/
theorem psiCar_tableOne_one : psiCar (tableOneGeometry 1) = 0 := by
  rw [psiCar_def, tableOneGeometry_motoProp]
  norm_num

/-! ### 2. Initial Total Density Profiles -/

/-- Piecewise initial total traffic density $\rho_0(x)$ for the freeway roundabout scenario:
$0.1$ for $x < 100$ and $0.2$ for $x \ge 100$. -/
noncomputable def freewayInitialTotalDensity (x : ℝ) : ℝ :=
  if x < 100 then 0.1 else 0.2

theorem freewayInitialTotalDensity_def (x : ℝ) :
    freewayInitialTotalDensity x = if x < 100 then 0.1 else 0.2 := rfl

/-- Evaluation of `freewayInitialTotalDensity` on the upstream half $x < 100$. -/
theorem freewayInitialTotalDensity_eq_of_lt {x : ℝ} (hx : x < 100) :
    freewayInitialTotalDensity x = 0.1 := by
  rw [freewayInitialTotalDensity_def, ite_eq_left_iff]
  intro h
  exact absurd hx h

/-- Evaluation of `freewayInitialTotalDensity` on the downstream half $x \ge 100$. -/
theorem freewayInitialTotalDensity_eq_of_le {x : ℝ} (hx : 100 ≤ x) :
    freewayInitialTotalDensity x = 0.2 := by
  rw [freewayInitialTotalDensity_def, ite_eq_right_iff]
  intro h
  exact absurd h (not_lt_of_ge hx)

/-- Strict positivity of `freewayInitialTotalDensity` everywhere on $\mathbb{R}$. -/
theorem freewayInitialTotalDensity_pos (x : ℝ) : 0 < freewayInitialTotalDensity x := by
  rw [freewayInitialTotalDensity_def]
  split_ifs <;> norm_num

/-- Uniform upper bound `freewayInitialTotalDensity x ≤ 0.2` everywhere on $\mathbb{R}$. -/
theorem freewayInitialTotalDensity_le (x : ℝ) : freewayInitialTotalDensity x ≤ 0.2 := by
  rw [freewayInitialTotalDensity_def]
  split_ifs <;> norm_num

/-- Piecewise initial total traffic density $\rho_0(x)$ for the congested roundabout scenario:
$0.3$ for $x \le 130$, $0.6$ for $130 < x < 180$, and $0.1$ for $x \ge 180$. -/
noncomputable def congestedInitialTotalDensity (x : ℝ) : ℝ :=
  if x ≤ 130 then 0.3 else if x < 180 then 0.6 else 0.1

theorem congestedInitialTotalDensity_def (x : ℝ) :
    congestedInitialTotalDensity x =
      if x ≤ 130 then 0.3 else if x < 180 then 0.6 else 0.1 := rfl

/-- Evaluation of `congestedInitialTotalDensity` on the upstream region $x \le 130$. -/
theorem congestedInitialTotalDensity_eq_of_le {x : ℝ} (hx : x ≤ 130) :
    congestedInitialTotalDensity x = 0.3 := by
  rw [congestedInitialTotalDensity_def, ite_eq_left_iff]
  intro h
  exact absurd hx h

/-- Evaluation of `congestedInitialTotalDensity` on the congested platoon $130 < x < 180$. -/
theorem congestedInitialTotalDensity_eq_of_mem_Ioo {x : ℝ} (h1 : 130 < x) (h2 : x < 180) :
    congestedInitialTotalDensity x = 0.6 := by
  rw [congestedInitialTotalDensity_def]
  split_ifs <;> linarith

/-- Evaluation of `congestedInitialTotalDensity` on the downstream region $x \ge 180$. -/
theorem congestedInitialTotalDensity_eq_of_ge {x : ℝ} (hx : 180 ≤ x) :
    congestedInitialTotalDensity x = 0.1 := by
  rw [congestedInitialTotalDensity_def]
  split_ifs <;> linarith

/-- Strict positivity of `congestedInitialTotalDensity` everywhere on $\mathbb{R}$. -/
theorem congestedInitialTotalDensity_pos (x : ℝ) : 0 < congestedInitialTotalDensity x := by
  rw [congestedInitialTotalDensity_def]
  split_ifs <;> norm_num

/-- Uniform upper bound `congestedInitialTotalDensity x ≤ 0.6` everywhere on $\mathbb{R}$. -/
theorem congestedInitialTotalDensity_le (x : ℝ) : congestedInitialTotalDensity x ≤ 0.6 := by
  rw [congestedInitialTotalDensity_def]
  split_ifs <;> norm_num

/-! ### 3. Periodic Roundabout Initial States and Equilibrium Speed Positivity -/

/-- Periodic $J$-cell discrete conservative initial state on a roundabout of cell width `dx`,
evaluated at equilibrium velocities for a total density profile `ρ0`. -/
noncomputable def roundaboutInitialState (cfg : TrafficGeometry) (ρ0 : ℝ → ℝ) (dx : ℝ)
    (J : ℕ) (j : ℤ) : Fin 4 → ℝ :=
  primToCons cfg
    ![motoDensity cfg (ρ0 (cellCenter dx (j % (J : ℤ)))),
      motoEqSpeedTotal cfg (ρ0 (cellCenter dx (j % (J : ℤ)))),
      carDensity cfg (ρ0 (cellCenter dx (j % (J : ℤ)))),
      carEqSpeedTotal cfg (ρ0 (cellCenter dx (j % (J : ℤ))))]

theorem roundaboutInitialState_def (cfg : TrafficGeometry) (ρ0 : ℝ → ℝ) (dx : ℝ)
    (J : ℕ) (j : ℤ) :
    roundaboutInitialState cfg ρ0 dx J j =
      primToCons cfg
        ![motoDensity cfg (ρ0 (cellCenter dx (j % (J : ℤ)))),
          motoEqSpeedTotal cfg (ρ0 (cellCenter dx (j % (J : ℤ)))),
          carDensity cfg (ρ0 (cellCenter dx (j % (J : ℤ)))),
          carEqSpeedTotal cfg (ρ0 (cellCenter dx (j % (J : ℤ))))] := rfl

@[simp, grind =]
theorem roundaboutInitialState_zero (cfg : TrafficGeometry) (ρ0 : ℝ → ℝ) (dx : ℝ)
    (J : ℕ) (j : ℤ) :
    roundaboutInitialState cfg ρ0 dx J j 0 =
      motoDensity cfg (ρ0 (cellCenter dx (j % (J : ℤ)))) := rfl

@[simp, grind =]
theorem roundaboutInitialState_two (cfg : TrafficGeometry) (ρ0 : ℝ → ℝ) (dx : ℝ)
    (J : ℕ) (j : ℤ) :
    roundaboutInitialState cfg ρ0 dx J j 2 =
      carDensity cfg (ρ0 (cellCenter dx (j % (J : ℤ)))) := rfl

/-- Exact spatial $J$-periodicity of `roundaboutInitialState`. -/
theorem roundaboutInitialState_periodic (cfg : TrafficGeometry) (ρ0 : ℝ → ℝ) (dx : ℝ)
    (J : ℕ) (j : ℤ) :
    roundaboutInitialState cfg ρ0 dx J (j + (J : ℤ)) = roundaboutInitialState cfg ρ0 dx J j := by
  rw [roundaboutInitialState_def, roundaboutInitialState_def, Int.add_emod_right]

/-- Positive-density cone membership of `roundaboutInitialState` whenever `cfg` is physical and
the sampled initial total density is strictly positive. -/
theorem roundaboutInitialState_mem_arPosCone {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {ρ0 : ℝ → ℝ} (dx : ℝ) (J : ℕ) (j : ℤ)
    (hρ : 0 < ρ0 (cellCenter dx (j % (J : ℤ)))) :
    roundaboutInitialState cfg ρ0 dx J j ∈ arPosCone := by
  rw [mem_arPosCone_iff, roundaboutInitialState_zero, roundaboutInitialState_two,
    motoDensity_def, carDensity_def]
  exact ⟨mul_pos hcfg.motoProp_pos hρ, mul_pos hcfg.one_sub_motoProp_pos hρ⟩

/-- Relaxation source `arSource` vanishes identically on `roundaboutInitialState` whenever `cfg`
is physical and the sampled total density is strictly positive. -/
theorem arSource_roundaboutInitialState_eq_zero {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {ρ0 : ℝ → ℝ} (dx : ℝ) (J : ℕ) (j : ℤ)
    (hρ : 0 < ρ0 (cellCenter dx (j % (J : ℤ)))) :
    arSource cfg (motoEqSpeed cfg) (carEqSpeed cfg)
      (roundaboutInitialState cfg ρ0 dx J j) = 0 := by
  have hm : motoDensity cfg (ρ0 (cellCenter dx (j % (J : ℤ)))) ≠ 0 :=
    (mul_pos hcfg.motoProp_pos hρ).ne'
  have hc : carDensity cfg (ρ0 (cellCenter dx (j % (J : ℤ)))) ≠ 0 :=
    (mul_pos hcfg.one_sub_motoProp_pos hρ).ne'
  rw [roundaboutInitialState_def, arSource_primToCons (motoEqSpeed cfg) (carEqSpeed cfg) hm hc]
  ext i
  fin_cases i <;> simp [motoEqSpeedTotal_eq_psiMoto hcfg, carEqSpeedTotal_eq_psiCar hcfg]

/-- 40-cell periodic initial conservative state for the freeway roundabout experiment. -/
noncomputable def freewayInitialState (cfg : TrafficGeometry) (j : ℤ) : Fin 4 → ℝ :=
  roundaboutInitialState cfg freewayInitialTotalDensity roundaboutSpaceStep
    roundaboutCellCount j

/-- 40-cell periodic initial conservative state for the congested roundabout experiment. -/
noncomputable def congestedInitialState (cfg : TrafficGeometry) (j : ℤ) : Fin 4 → ℝ :=
  roundaboutInitialState cfg congestedInitialTotalDensity roundaboutSpaceStep
    roundaboutCellCount j

theorem freewayInitialState_def (cfg : TrafficGeometry) (j : ℤ) :
    freewayInitialState cfg j =
      roundaboutInitialState cfg freewayInitialTotalDensity roundaboutSpaceStep
        roundaboutCellCount j := rfl

theorem congestedInitialState_def (cfg : TrafficGeometry) (j : ℤ) :
    congestedInitialState cfg j =
      roundaboutInitialState cfg congestedInitialTotalDensity roundaboutSpaceStep
        roundaboutCellCount j := rfl

/-- Exact 40-cell spatial periodicity of `freewayInitialState`. -/
theorem freewayInitialState_periodic (cfg : TrafficGeometry) (j : ℤ) :
    freewayInitialState cfg (j + (roundaboutCellCount : ℤ)) = freewayInitialState cfg j :=
  roundaboutInitialState_periodic cfg freewayInitialTotalDensity roundaboutSpaceStep
    roundaboutCellCount j

/-- Exact 40-cell spatial periodicity of `congestedInitialState`. -/
theorem congestedInitialState_periodic (cfg : TrafficGeometry) (j : ℤ) :
    congestedInitialState cfg (j + (roundaboutCellCount : ℤ)) = congestedInitialState cfg j :=
  roundaboutInitialState_periodic cfg congestedInitialTotalDensity roundaboutSpaceStep
    roundaboutCellCount j

/-- Membership of `freewayInitialState (tableOneGeometry δ) j` in `arPosCone` for any
$\delta \in (0, 1)$. -/
theorem freewayInitialState_mem_arPosCone_tableOne {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (j : ℤ) : freewayInitialState (tableOneGeometry δ) j ∈ arPosCone :=
  roundaboutInitialState_mem_arPosCone (isPhysical_tableOneGeometry_of_mem_Ioo h0 h1)
    roundaboutSpaceStep roundaboutCellCount j (freewayInitialTotalDensity_pos _)

/-- Membership of `congestedInitialState (tableOneGeometry δ) j` in `arPosCone` for any
$\delta \in (0, 1)$. -/
theorem congestedInitialState_mem_arPosCone_tableOne {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (j : ℤ) : congestedInitialState (tableOneGeometry δ) j ∈ arPosCone :=
  roundaboutInitialState_mem_arPosCone (isPhysical_tableOneGeometry_of_mem_Ioo h0 h1)
    roundaboutSpaceStep roundaboutCellCount j (congestedInitialTotalDensity_pos _)

/-- Uniform area-occupancy upper bound on `tableOneGeometry`: for every $\delta \ge 0$ and every
total density $0 \le \rho \le 0.6$, the area occupancy satisfies $AO \le 0.32 < 0.74$. -/
theorem areaOccupancy_tableOne_le_of_le {δ ρ : ℝ} (h0 : 0 ≤ δ)
    (hρ0 : 0 ≤ ρ) (hρ6 : ρ ≤ 0.6) :
    areaOccupancy (tableOneGeometry δ) (motoDensity (tableOneGeometry δ) ρ)
      (carDensity (tableOneGeometry δ) ρ) ≤ 0.32 := by
  rw [areaOccupancy_proportional, carArea_def, motoArea_def, motoWidth_def, tableOneGeometry_def]
  dsimp only
  have h1d : (1 - δ) * ρ * (4 * 1.6) + δ * ρ * (1.8 * (1.6 / 3)) ≤ ρ * 6.4 := by
    have hcoeff : (1 - δ) * (4 * 1.6) + δ * (1.8 * (1.6 / 3)) ≤ 6.4 := by linarith
    calc (1 - δ) * ρ * (4 * 1.6) + δ * ρ * (1.8 * (1.6 / 3))
        = ρ * ((1 - δ) * (4 * 1.6) + δ * (1.8 * (1.6 / 3))) := by ring
      _ ≤ ρ * 6.4 := mul_le_mul_of_nonneg_left hcoeff hρ0
  have hbound : ρ * 6.4 ≤ 0.6 * 6.4 := by linarith
  linarith

/-- Strict area-occupancy bound $AO < 0.74$ on `tableOneGeometry` for every $\delta \ge 0$ and
every total density $0 \le \rho \le 0.6$. -/
theorem areaOccupancy_tableOne_lt_maxAOCar {δ ρ : ℝ} (h0 : 0 ≤ δ)
    (hρ0 : 0 ≤ ρ) (hρ6 : ρ ≤ 0.6) :
    areaOccupancy (tableOneGeometry δ) (motoDensity (tableOneGeometry δ) ρ)
      (carDensity (tableOneGeometry δ) ρ) < 0.74 :=
  (areaOccupancy_tableOne_le_of_le h0 hρ0 hρ6).trans_lt (by norm_num)

/-- Strict positivity of both motorcycle and car equilibrium velocities on `tableOneGeometry`
whenever $\delta \in (0, 1)$ and $0 \le \rho \le 0.6$ (covering all freeway and congested initial
states at $\delta = 1 / 5$ and $\delta = 9 / 10$). -/
theorem eqSpeedTotal_pos_tableOne_of_le {δ ρ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hρ0 : 0 ≤ ρ) (hρ6 : ρ ≤ 0.6) :
    0 < motoEqSpeedTotal (tableOneGeometry δ) ρ ∧
      0 < carEqSpeedTotal (tableOneGeometry δ) ρ := by
  have hphys := isPhysical_tableOneGeometry_of_mem_Ioo h0 h1
  have hao := areaOccupancy_tableOne_lt_maxAOCar h0.le hρ0 hρ6
  have hm : areaOccupancy (tableOneGeometry δ) (motoDensity (tableOneGeometry δ) ρ)
      (carDensity (tableOneGeometry δ) ρ) < (tableOneGeometry δ).maxAOMoto := by
    rw [tableOneGeometry_maxAOMoto]; linarith
  have hc : areaOccupancy (tableOneGeometry δ) (motoDensity (tableOneGeometry δ) ρ)
      (carDensity (tableOneGeometry δ) ρ) < (tableOneGeometry δ).maxAOCar := by
    rw [tableOneGeometry_maxAOCar]; exact hao
  exact ⟨motoEqSpeedTotal_pos hphys hm, carEqSpeedTotal_pos hphys hc⟩

/-- Initial equilibrium velocities are strictly positive everywhere along both the freeway and
congested roundabout profiles at $\delta = 1 / 5$ and $\delta = 9 / 10$. -/
theorem initialEqSpeedTotal_pos_tableOne {δ : ℝ} (hδ : δ = 1 / 5 ∨ δ = 9 / 10) (x : ℝ) :
    (0 < motoEqSpeedTotal (tableOneGeometry δ) (freewayInitialTotalDensity x) ∧
      0 < carEqSpeedTotal (tableOneGeometry δ) (freewayInitialTotalDensity x)) ∧
    (0 < motoEqSpeedTotal (tableOneGeometry δ) (congestedInitialTotalDensity x) ∧
      0 < carEqSpeedTotal (tableOneGeometry δ) (congestedInitialTotalDensity x)) := by
  have h01 : 0 < δ ∧ δ < 1 := by rcases hδ with rfl | rfl <;> norm_num
  refine ⟨eqSpeedTotal_pos_tableOne_of_le h01.1 h01.2
      (freewayInitialTotalDensity_pos x).le ((freewayInitialTotalDensity_le x).trans (by norm_num)),
    eqSpeedTotal_pos_tableOne_of_le h01.1 h01.2
      (congestedInitialTotalDensity_pos x).le (congestedInitialTotalDensity_le x)⟩

/-! ### 4. Periodic 40-Cell Discrete Mass Conservation -/

/-- Exact 40-cell periodic discrete mass conservation on the roundabout grid `Finset.Icc 0 39`
under `arSplitUpdate` for an arbitrary two-point numerical flux `numFlux`. -/
theorem sum_Icc_arSplitUpdate_roundabout_periodic (cfg : TrafficGeometry)
    (vEqMoto vEqCar : ℝ → ℝ) (dt dx : ℝ)
    (numFlux : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    {u : ℤ → Fin 4 → ℝ}
    (hper : ∀ k : ℤ, u (k + (roundaboutCellCount : ℤ)) = u k) :
    let F : ℤ → Fin 4 → ℝ := fun k ↦ numFlux (u k) (u (k + 1))
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg vEqMoto vEqCar dt dx u F j 0 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 0) ∧
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg vEqMoto vEqCar dt dx u F j 2 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 2) := by
  have hP : (1 : ℤ) ≤ (roundaboutCellCount : ℤ) := by
    rw [roundaboutCellCount_def]; norm_num
  have htop : (0 : ℤ) + (roundaboutCellCount : ℤ) - 1 = 39 := by
    rw [roundaboutCellCount_def]; norm_num
  simpa only [htop] using
    sum_Icc_arSplitUpdate_periodic cfg vEqMoto vEqCar dt dx numFlux hP hper 0

/-- Exact 40-cell discrete mass conservation for the freeway roundabout initial state under
`arSplitUpdate` with both the wave-strength Roe flux `arRoeWaveFlux` and the entropy-fixed
centered Roe matrix flux `roeCenteredMatrixFlux (arFlux cfg) (arEntropyRoeMatrix cfg ...)`. -/
theorem sum_Icc_arSplitUpdate_roundabout_freeway (cfg : TrafficGeometry) (dt dx : ℝ)
    (delta : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ) :
    let u := freewayInitialState cfg
    let Fwave : ℤ → Fin 4 → ℝ := fun k ↦ arRoeWaveFlux cfg (u k) (u (k + 1))
    let Fent : ℤ → Fin 4 → ℝ := fun k ↦
      roeCenteredMatrixFlux (arFlux cfg)
        (fun uL uR ↦ arEntropyRoeMatrix cfg uL uR (delta uL uR)) (u k) (u (k + 1))
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg (motoEqSpeed cfg) (carEqSpeed cfg) dt dx u Fwave j 0 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 0) ∧
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg (motoEqSpeed cfg) (carEqSpeed cfg) dt dx u Fwave j 2 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 2) ∧
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg (motoEqSpeed cfg) (carEqSpeed cfg) dt dx u Fent j 0 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 0) ∧
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg (motoEqSpeed cfg) (carEqSpeed cfg) dt dx u Fent j 2 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 2) := by
  have hper := freewayInitialState_periodic cfg
  have hw := sum_Icc_arSplitUpdate_roundabout_periodic cfg (motoEqSpeed cfg) (carEqSpeed cfg)
    dt dx (arRoeWaveFlux cfg) hper
  have he := sum_Icc_arSplitUpdate_roundabout_periodic cfg (motoEqSpeed cfg) (carEqSpeed cfg)
    dt dx (roeCenteredMatrixFlux (arFlux cfg)
      (fun uL uR ↦ arEntropyRoeMatrix cfg uL uR (delta uL uR))) hper
  exact ⟨hw.1, hw.2, he.1, he.2⟩

/-- Exact 40-cell discrete mass conservation for the congested roundabout initial state under
`arSplitUpdate` with both the wave-strength Roe flux `arRoeWaveFlux` and the entropy-fixed
centered Roe matrix flux `roeCenteredMatrixFlux (arFlux cfg) (arEntropyRoeMatrix cfg ...)`. -/
theorem sum_Icc_arSplitUpdate_roundabout_congested (cfg : TrafficGeometry) (dt dx : ℝ)
    (delta : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ) :
    let u := congestedInitialState cfg
    let Fwave : ℤ → Fin 4 → ℝ := fun k ↦ arRoeWaveFlux cfg (u k) (u (k + 1))
    let Fent : ℤ → Fin 4 → ℝ := fun k ↦
      roeCenteredMatrixFlux (arFlux cfg)
        (fun uL uR ↦ arEntropyRoeMatrix cfg uL uR (delta uL uR)) (u k) (u (k + 1))
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg (motoEqSpeed cfg) (carEqSpeed cfg) dt dx u Fwave j 0 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 0) ∧
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg (motoEqSpeed cfg) (carEqSpeed cfg) dt dx u Fwave j 2 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 2) ∧
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg (motoEqSpeed cfg) (carEqSpeed cfg) dt dx u Fent j 0 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 0) ∧
    (∑ j ∈ Finset.Icc (0 : ℤ) 39,
        arSplitUpdate cfg (motoEqSpeed cfg) (carEqSpeed cfg) dt dx u Fent j 2 =
      ∑ j ∈ Finset.Icc (0 : ℤ) 39, u j 2) := by
  have hper := congestedInitialState_periodic cfg
  have hw := sum_Icc_arSplitUpdate_roundabout_periodic cfg (motoEqSpeed cfg) (carEqSpeed cfg)
    dt dx (arRoeWaveFlux cfg) hper
  have he := sum_Icc_arSplitUpdate_roundabout_periodic cfg (motoEqSpeed cfg) (carEqSpeed cfg)
    dt dx (roeCenteredMatrixFlux (arFlux cfg)
      (fun uL uR ↦ arEntropyRoeMatrix cfg uL uR (delta uL uR))) hper
  exact ⟨hw.1, hw.2, he.1, he.2⟩

/-! ### 5. CFL Stability Condition and Characteristic Speed Bound -/

/-- Exact characterization of the roundabout CFL condition for $\Delta t = 0.05$ and
$\Delta x = 5$: `SatisfiesCFLCondition` holds iff $0 \le \text{maxSpeed}$, $0 < \nu \le 1$, and
$\text{maxSpeed} \le 100\,\nu$. -/
theorem satisfiesCFLCondition_roundabout_iff (maxSpeed ν : ℝ) :
    SatisfiesCFLCondition roundaboutTimeStep roundaboutSpaceStep maxSpeed ν ↔
      0 ≤ maxSpeed ∧ 0 < ν ∧ ν ≤ 1 ∧ maxSpeed ≤ 100 * ν := by
  rw [satisfiesCFLCondition_iff, roundaboutTimeStep_def, roundaboutSpaceStep_def]
  constructor
  · rintro ⟨_, _, hm, hν0, hν1, hmul⟩
    exact ⟨hm, hν0, hν1, by linarith⟩
  · rintro ⟨hm, hν0, hν1, hle⟩
    exact ⟨by norm_num, by norm_num, hm, hν0, hν1, by linarith⟩

private lemma rpow_le_self_of_nonneg_of_le_one {a p : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 1 ≤ p) : a ^ p ≤ a := by
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · have hpne : p ≠ 0 := by linarith
    simp [Real.zero_rpow hpne]
  · simpa using Real.rpow_le_rpow_of_exponent_ge hapos ha1 hp

/-- Uniform characteristic wave-speed bound $|\lambda_i| \le 14$ on `tableOneGeometry δ` for
$\delta \in (0, 1)$ and any equilibrium state at total density $0 \le \rho \le 0.6$. -/
theorem abs_arEigenvalue_le_fourteen_of_tableOne_eq_of_mem_Ioo {δ ρ : ℝ}
    (h0 : 0 < δ) (h1 : δ < 1) (hρ0 : 0 ≤ ρ) (hρ6 : ρ ≤ 0.6) :
    let cfg := tableOneGeometry δ
    let U := primToCons cfg
      ![motoDensity cfg ρ, motoEqSpeedTotal cfg ρ, carDensity cfg ρ, carEqSpeedTotal cfg ρ]
    ∀ i : Fin 4, |arEigenvalue cfg U i| ≤ 14 := by
  intro cfg U i
  rcases eq_or_lt_of_le hρ0 with rfl | hρpos
  · have hgm : cfg.gammaMoto ≠ 0 := by rw [tableOneGeometry_gammaMoto]; norm_num
    have hgc : cfg.gammaCar ≠ 0 := by rw [tableOneGeometry_gammaCar]; norm_num
    have hU0 : U 0 = 0 := by simp [U, motoDensity_def]
    have hU1 : U 1 = 0 := by simp [U, motoDensity_def]
    have hU2 : U 2 = 0 := by simp [U, carDensity_def]
    have hU3 : U 3 = 0 := by simp [U, carDensity_def]
    have hpm : motoPressure cfg 0 = 0 := by simp [motoPressure_def, Real.zero_rpow hgm]
    have hpc : carPressure cfg 0 = 0 := by simp [carPressure_def, Real.zero_rpow hgc]
    fin_cases i <;> simp [hU0, hU1, hU2, hU3, hpm, hpc]
  · have hphys : cfg.IsPhysical := isPhysical_tableOneGeometry_of_mem_Ioo h0 h1
    have hU0 : U 0 = motoDensity cfg ρ := rfl
    have hU2 : U 2 = carDensity cfg ρ := rfl
    have hm_pos : 0 < motoDensity cfg ρ := by
      rw [motoDensity_def]; exact mul_pos hphys.motoProp_pos hρpos
    have hc_pos : 0 < carDensity cfg ρ := by
      rw [carDensity_def]; exact mul_pos hphys.one_sub_motoProp_pos hρpos
    have hvm_eq : U 1 / U 0 - motoPressure cfg (U 0) = motoEqSpeedTotal cfg ρ := by
      rw [hU0]; simp only [U, primToCons_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_div_cancel_left₀ _ hm_pos.ne']
      ring
    have hvc_eq : U 3 / U 2 - carPressure cfg (U 2) = carEqSpeedTotal cfg ρ := by
      rw [hU2]; simp only [U, primToCons_three, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [mul_div_cancel_left₀ _ hc_pos.ne']
      ring
    let ao := areaOccupancy cfg (motoDensity cfg ρ) (carDensity cfg ρ)
    have hao_nonneg : 0 ≤ ao := by
      dsimp only [ao]
      rw [areaOccupancy_eq_motoDensity_mul_psiMoto hphys ρ]
      exact mul_nonneg hm_pos.le (psiMoto_pos hphys).le
    have hao_le : ao ≤ 0.32 := areaOccupancy_tableOne_le_of_le h0.le hρpos.le hρ6
    have hao_le1 : ao ≤ 1 := hao_le.trans (by norm_num)
    have hpm_eq : motoPressure cfg (U 0) = ao ^ (2.23 : ℝ) := by
      dsimp only [ao]
      rw [hU0, motoPressure_def, mul_comm (psiMoto cfg),
        ← areaOccupancy_eq_motoDensity_mul_psiMoto hphys ρ, tableOneGeometry_gammaMoto]
    have hpc_eq : carPressure cfg (U 2) = ao ^ (2.12 : ℝ) := by
      dsimp only [ao]
      rw [hU2, carPressure_def, mul_comm (psiCar cfg),
        ← areaOccupancy_eq_carDensity_mul_psiCar hphys ρ, tableOneGeometry_gammaCar]
    have hpm_nonneg : 0 ≤ motoPressure cfg (U 0) :=
      (motoPressure_pos hphys (by rwa [hU0])).le
    have hpc_nonneg : 0 ≤ carPressure cfg (U 2) :=
      (carPressure_pos hphys (by rwa [hU2])).le
    have hpm_le : motoPressure cfg (U 0) ≤ 0.32 := by
      rw [hpm_eq]
      exact (rpow_le_self_of_nonneg_of_le_one hao_nonneg hao_le1 (by norm_num)).trans hao_le
    have hpc_le : carPressure cfg (U 2) ≤ 0.32 := by
      rw [hpc_eq]
      exact (rpow_le_self_of_nonneg_of_le_one hao_nonneg hao_le1 (by norm_num)).trans hao_le
    have hm_ao_le : ao ≤ cfg.maxAOMoto := by
      rw [tableOneGeometry_maxAOMoto]; exact hao_le.trans (by norm_num)
    have hc_ao_le : ao ≤ cfg.maxAOCar := by
      rw [tableOneGeometry_maxAOCar]; exact hao_le.trans (by norm_num)
    have hvm_formula : motoEqSpeedTotal cfg ρ = 11 * (1 - ao / 0.85) := by
      rw [motoEqSpeedTotal_def, motoEqSpeed_of_le hm_ao_le, tableOneGeometry_maxSpeedMoto,
        tableOneGeometry_maxAOMoto]
    have hvc_formula : carEqSpeedTotal cfg ρ = 13.8 * (1 - ao / 0.74) := by
      rw [carEqSpeedTotal_def, carEqSpeed_of_le hc_ao_le, tableOneGeometry_maxSpeedCar,
        tableOneGeometry_maxAOCar]
    have hvm_lo : 6 ≤ motoEqSpeedTotal cfg ρ := by
      rw [hvm_formula]
      calc (6 : ℝ) ≤ 11 * (1 - 0.32 / 0.85) := by norm_num
        _ ≤ 11 * (1 - ao / 0.85) := by gcongr
    have hvm_hi : motoEqSpeedTotal cfg ρ ≤ 11 := by
      rw [hvm_formula]
      calc 11 * (1 - ao / 0.85) ≤ 11 * (1 - 0 / 0.85) := by gcongr
        _ = 11 := by norm_num
    have hvc_lo : 7 ≤ carEqSpeedTotal cfg ρ := by
      rw [hvc_formula]
      calc (7 : ℝ) ≤ 13.8 * (1 - 0.32 / 0.74) := by norm_num
        _ ≤ 13.8 * (1 - ao / 0.74) := by gcongr
    have hvc_hi : carEqSpeedTotal cfg ρ ≤ 13.8 := by
      rw [hvc_formula]
      calc 13.8 * (1 - ao / 0.74) ≤ 13.8 * (1 - 0 / 0.74) := by gcongr
        _ = 13.8 := by norm_num
    have hgm : cfg.gammaMoto = 2.23 := tableOneGeometry_gammaMoto δ
    have hgc : cfg.gammaCar = 2.12 := tableOneGeometry_gammaCar δ
    match i with
    | 0 => rw [arEigenvalue_zero, hvm_eq, abs_le]; constructor <;> linarith
    | 1 => rw [arEigenvalue_one, hvm_eq, hgm, abs_le]; constructor <;> linarith
    | 2 => rw [arEigenvalue_two, hvc_eq, abs_le]; constructor <;> linarith
    | 3 => rw [arEigenvalue_three, hvc_eq, hgc, abs_le]; constructor <;> linarith

/-- Characteristic speed bound $|\lambda_i| \le 14$ at equilibrium velocity on `tableOneGeometry`
for $\delta \in \{1 / 5, 9 / 10\}$ and any total density $0 \le \rho \le 0.6$. -/
theorem abs_arEigenvalue_le_fourteen_of_tableOne_eq {δ ρ : ℝ}
    (hδ : δ = 1 / 5 ∨ δ = 9 / 10) (hρ0 : 0 ≤ ρ) (hρ6 : ρ ≤ 0.6) :
    let cfg := tableOneGeometry δ
    let U := primToCons cfg
      ![motoDensity cfg ρ, motoEqSpeedTotal cfg ρ, carDensity cfg ρ, carEqSpeedTotal cfg ρ]
    ∀ i : Fin 4, |arEigenvalue cfg U i| ≤ 14 := by
  rcases hδ with rfl | rfl
  · exact abs_arEigenvalue_le_fourteen_of_tableOne_eq_of_mem_Ioo
      (by norm_num) (by norm_num) hρ0 hρ6
  · exact abs_arEigenvalue_le_fourteen_of_tableOne_eq_of_mem_Ioo
      (by norm_num) (by norm_num) hρ0 hρ6

/-- Characteristic speed bound $|\lambda_i| \le 14$ at every cell of `freewayInitialState` and
`congestedInitialState` on `tableOneGeometry` for $\delta \in \{1 / 5, 9 / 10\}$. -/
theorem abs_arEigenvalue_initialState_le_fourteen {δ : ℝ} (hδ : δ = 1 / 5 ∨ δ = 9 / 10) (j : ℤ)
    (i : Fin 4) :
    |arEigenvalue (tableOneGeometry δ) (freewayInitialState (tableOneGeometry δ) j) i| ≤ 14 ∧
      |arEigenvalue (tableOneGeometry δ) (congestedInitialState (tableOneGeometry δ) j) i| ≤ 14 :=
  ⟨abs_arEigenvalue_le_fourteen_of_tableOne_eq hδ
      (freewayInitialTotalDensity_pos _).le
      ((freewayInitialTotalDensity_le _).trans (by norm_num)) i,
    abs_arEigenvalue_le_fourteen_of_tableOne_eq hδ
      (congestedInitialTotalDensity_pos _).le (congestedInitialTotalDensity_le _) i⟩

/-- Concrete CFL verification for the roundabout simulation scheme ($\Delta t = 0.05$,
$\Delta x = 5$, characteristic speed bound $L = 14$, and Courant number $\nu = 1 / 5$, since
$0.05 \cdot 14 = 0.7 \le 1 = \frac{1}{5} \cdot 5$). -/
theorem satisfiesCFLCondition_roundabout_fourteen_fifth :
    SatisfiesCFLCondition roundaboutTimeStep roundaboutSpaceStep 14 (1 / 5) := by
  rw [satisfiesCFLCondition_roundabout_iff]
  norm_num

/-- Sharpness witness: exceeding the CFL speed limit $100 \nu$ violates `SatisfiesCFLCondition`
for the roundabout grid at $\nu = 1 / 5$. -/
theorem not_satisfiesCFLCondition_roundabout_twentyone_fifth :
    ¬ SatisfiesCFLCondition roundaboutTimeStep roundaboutSpaceStep 21 (1 / 5) := by
  rw [satisfiesCFLCondition_roundabout_iff]
  norm_num

end Papers.arxiv_2306_00692
