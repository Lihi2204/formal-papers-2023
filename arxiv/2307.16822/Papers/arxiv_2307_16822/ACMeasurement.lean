module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. De la Varga, S. Pineda,
   J. M. Morales, and Á. Porras, "Learning-based State Estimation in Distribution Systems with
   Limited Real-Time Measurements", arXiv:2307.16822 (2023-07-31),
   https://arxiv.org/abs/2307.16822. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# AC Distribution Network Measurement Model and Observability Scenarios

Formalization of the alternating-current (AC) polar power-flow measurement model, $\Pi$-model
branch-to-injection conservation laws, variable-coupling locality properties, underdetermined AC
weighted least-squares feasibility counterexample, and IEEE 33-bus measurement and variability
configurations.

## Main declarations

- **Distribution network and polar voltage state carriers**:
  `DistributionGrid`, `PolarState`, `flatProfile`, `phaseDiff`, `shiftAngle`, `complexVoltage`,
  `admittanceMatrix`.
- **AC measurement functions**: `measVoltageMag`, `measVoltageAngle`, `measActiveFlow`,
  `measReactiveFlow`, `measActiveInjection`, `measReactiveInjection`.
- **Complex-power identities, angle-shift invariance, flat profile, and $\Pi$-model conservation**:
  `complexInjection`, `complexInjection_re_eq_measActiveInjection`,
  `complexInjection_im_eq_measReactiveInjection`, `phaseDiff_shiftAngle`,
  `measActiveFlow_shiftAngle`, `measReactiveFlow_shiftAngle`, `measActiveInjection_shiftAngle`,
  `measReactiveInjection_shiftAngle`, `measVoltageMag_flatProfile`, `measVoltageAngle_flatProfile`,
  `measActiveFlow_flatProfile`, `measReactiveFlow_flatProfile`, `measActiveInjection_flatProfile`,
  `measReactiveInjection_flatProfile`, `IsPiModelDiagonal`,
  `sum_measActiveFlow_eq_measActiveInjection`, `sum_measReactiveFlow_eq_measReactiveInjection`.
- **Variable-coupling locality**: `measVoltageMag_eq_of_eq_at`, `measVoltageAngle_eq_of_eq_at`,
  `measActiveFlow_eq_of_eq_endpoints`, `measReactiveFlow_eq_of_eq_endpoints`,
  `measActiveInjection_eq_of_eq_admittance_nbrs`, `measReactiveInjection_eq_of_eq_admittance_nbrs`.
- **Underdetermined AC measurement non-surjectivity**: `threeBusGrid`,
  `threeBusGrid_isPiModelDiagonal`, `threeBusGrid_underdetermined_ac_infeasible`.
- **IEEE 33-bus measurement counts and operating-condition variability**: `MeasurementSetup`,
  `ieee33BaseSetup`, `ieee33HighPMUSetup`, `ieee33HighSCADASetup`, `ieee33BaseSetup_counts`,
  `ieee33HighPMUSetup_counts`, `ieee33HighSCADASetup_counts`, `VariabilityScenario`,
  `lowVariability`, `mediumVariabilityText`, `mediumVariabilityTable`, `highVariability`,
  `mediumVariability_angle_discrepancy`.

## Source correspondence

- Section III-A, Eqs. (14a)–(14f) (lines 269–306): `DistributionGrid`, `PolarState`,
  `flatProfile`, `measVoltageMag`, `measVoltageAngle`, `measActiveFlow`, `measReactiveFlow`,
  `measActiveInjection`, `measReactiveInjection`, variable-coupling locality lemmas, and
  `ieee33BaseSetup_counts`.
- Table III (lines 269, 440–451) and Table IV (lines 476–512): `VariabilityScenario`,
  `lowVariability`, `mediumVariabilityText`, `mediumVariabilityTable`, `highVariability`,
  `ieee33HighPMUSetup_counts`, and `ieee33HighSCADASetup_counts`.

## Formalization notes

- Underdetermined nonlinear AC measurement sets need not attain zero weighted least-squares
  residual when noisy measurements fall outside the image of $h^a$: formalized on a concrete 3-bus
  $\Pi$-model network in `threeBusGrid_underdetermined_ac_infeasible`.
- The medium-variability phase-angle half-width is stated as $\pm 15^\circ$ in the setup text
  (line 269) and as $\pm 15.5^\circ$ in Table III (line 447): recorded in
  `mediumVariabilityText`, `mediumVariabilityTable`, and `mediumVariability_angle_discrepancy`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16822

section Carriers

variable {Bus : Type*}

/-- An AC distribution network parameterized by its bus admittance real part (conductance $G$),
bus admittance imaginary part (susceptance $B$), and line shunt susceptance matrix $b^S$. -/
@[ext]
structure DistributionGrid (Bus : Type*) where
  /-- Real part $G_{ij}$ of the bus admittance matrix. -/
  conductance : Matrix Bus Bus ℝ
  /-- Imaginary part $B_{ij}$ of the bus admittance matrix. -/
  susceptance : Matrix Bus Bus ℝ
  /-- Total shunt susceptance $b_{ij}^S$ associated with branch $(i, j)$. -/
  shuntSusceptance : Matrix Bus Bus ℝ

/-- Polar-coordinate AC system state assigning a voltage magnitude $V_i$ and voltage phase angle
$\theta_i$ (in radians) to each bus $i$. -/
@[ext]
structure PolarState (Bus : Type*) where
  /-- Voltage magnitude $V_i$ at bus $i$. -/
  voltageMag : Bus → ℝ
  /-- Voltage phase angle $\theta_i$ at bus $i$. -/
  voltageAngle : Bus → ℝ

/-- The flat voltage profile with unit voltage magnitudes $V_i = 1$ and zero phase angles
$\theta_i = 0$ across all buses. -/
def flatProfile : PolarState Bus := ⟨fun _ ↦ 1, fun _ ↦ 0⟩

lemma flatProfile_def : (flatProfile : PolarState Bus) = ⟨fun _ ↦ 1, fun _ ↦ 0⟩ := rfl

@[simp, grind =]
lemma flatProfile_voltageMag (i : Bus) : (flatProfile : PolarState Bus).voltageMag i = 1 := rfl

@[simp, grind =]
lemma flatProfile_voltageAngle (i : Bus) : (flatProfile : PolarState Bus).voltageAngle i = 0 := rfl

/-- Phase angle difference $\theta_{ij} = \theta_i - \theta_j$ between buses $i$ and $j$. -/
def phaseDiff (x : PolarState Bus) (i j : Bus) : ℝ := x.voltageAngle i - x.voltageAngle j

lemma phaseDiff_def (x : PolarState Bus) (i j : Bus) :
    phaseDiff x i j = x.voltageAngle i - x.voltageAngle j := rfl

@[simp, grind =]
lemma phaseDiff_self (x : PolarState Bus) (i : Bus) : phaseDiff x i i = 0 := sub_self _

@[simp, grind =]
lemma phaseDiff_flatProfile (i j : Bus) : phaseDiff (flatProfile : PolarState Bus) i j = 0 := by
  simp [phaseDiff]

/-- Uniform global phase-angle shift adding $\delta$ to every bus voltage angle while preserving
all bus voltage magnitudes. -/
def shiftAngle (x : PolarState Bus) (δ : ℝ) : PolarState Bus :=
  ⟨x.voltageMag, fun i ↦ x.voltageAngle i + δ⟩

lemma shiftAngle_def (x : PolarState Bus) (δ : ℝ) :
    shiftAngle x δ = ⟨x.voltageMag, fun i ↦ x.voltageAngle i + δ⟩ := rfl

@[simp, grind =]
lemma shiftAngle_voltageMag (x : PolarState Bus) (δ : ℝ) (i : Bus) :
    (shiftAngle x δ).voltageMag i = x.voltageMag i := rfl

@[simp, grind =]
lemma shiftAngle_voltageAngle (x : PolarState Bus) (δ : ℝ) (i : Bus) :
    (shiftAngle x δ).voltageAngle i = x.voltageAngle i + δ := rfl

/-- Phase angle differences $\theta_{ij}$ are invariant under uniform global angle shifts. -/
@[simp, grind =]
theorem phaseDiff_shiftAngle (x : PolarState Bus) (δ : ℝ) (i j : Bus) :
    phaseDiff (shiftAngle x δ) i j = phaseDiff x i j := by
  simp [phaseDiff]

/-- Complex phasor voltage $V_i e^{\mathrm{i} \theta_i}$ at bus $i$. -/
noncomputable def complexVoltage (x : PolarState Bus) (i : Bus) : ℂ :=
  (x.voltageMag i : ℂ) * Complex.exp (Complex.I * (x.voltageAngle i : ℂ))

lemma complexVoltage_def (x : PolarState Bus) (i : Bus) :
    complexVoltage x i = (x.voltageMag i : ℂ) * Complex.exp (Complex.I * (x.voltageAngle i : ℂ)) :=
  rfl

/-- Complex bus admittance matrix $Y_{ij} = G_{ij} + \mathrm{i} B_{ij}$. -/
def admittanceMatrix (grid : DistributionGrid Bus) : Matrix Bus Bus ℂ :=
  Matrix.of fun i j ↦ ⟨grid.conductance i j, grid.susceptance i j⟩

lemma admittanceMatrix_def (grid : DistributionGrid Bus) :
    admittanceMatrix grid = Matrix.of fun i j ↦ ⟨grid.conductance i j, grid.susceptance i j⟩ :=
  rfl

@[simp, grind =]
lemma admittanceMatrix_apply (grid : DistributionGrid Bus) (i j : Bus) :
    admittanceMatrix grid i j = ⟨grid.conductance i j, grid.susceptance i j⟩ := rfl

@[simp, grind =]
lemma admittanceMatrix_re (grid : DistributionGrid Bus) (i j : Bus) :
    (admittanceMatrix grid i j).re = grid.conductance i j := rfl

@[simp, grind =]
lemma admittanceMatrix_im (grid : DistributionGrid Bus) (i j : Bus) :
    (admittanceMatrix grid i j).im = grid.susceptance i j := rfl

end Carriers

section Measurements

variable {Bus : Type*}

/-- Voltage magnitude measurement function $h_{V_i}(x) = V_i$. -/
def measVoltageMag (x : PolarState Bus) (i : Bus) : ℝ := x.voltageMag i

lemma measVoltageMag_def (x : PolarState Bus) (i : Bus) : measVoltageMag x i = x.voltageMag i := rfl

@[simp, grind =]
lemma measVoltageMag_apply (x : PolarState Bus) (i : Bus) :
    measVoltageMag x i = x.voltageMag i := rfl

/-- Voltage phase-angle measurement function $h_{\theta_i}(x) = \theta_i$. -/
def measVoltageAngle (x : PolarState Bus) (i : Bus) : ℝ := x.voltageAngle i

lemma measVoltageAngle_def (x : PolarState Bus) (i : Bus) :
    measVoltageAngle x i = x.voltageAngle i := rfl

@[simp, grind =]
lemma measVoltageAngle_apply (x : PolarState Bus) (i : Bus) :
    measVoltageAngle x i = x.voltageAngle i := rfl

/-- Active power flow measurement function on branch $(i, j)$:
$h_{P_{ij}}(x) = V_i V_j (G_{ij} \cos \theta_{ij} + B_{ij} \sin \theta_{ij}) - G_{ij} V_i^2$. -/
noncomputable def measActiveFlow (grid : DistributionGrid Bus) (x : PolarState Bus)
    (i j : Bus) : ℝ :=
  x.voltageMag i * x.voltageMag j *
      (grid.conductance i j * Real.cos (phaseDiff x i j) +
        grid.susceptance i j * Real.sin (phaseDiff x i j)) -
    grid.conductance i j * x.voltageMag i ^ 2

lemma measActiveFlow_def (grid : DistributionGrid Bus) (x : PolarState Bus) (i j : Bus) :
    measActiveFlow grid x i j =
      x.voltageMag i * x.voltageMag j *
          (grid.conductance i j * Real.cos (phaseDiff x i j) +
            grid.susceptance i j * Real.sin (phaseDiff x i j)) -
        grid.conductance i j * x.voltageMag i ^ 2 := rfl

@[simp, grind =]
lemma measActiveFlow_apply (grid : DistributionGrid Bus) (x : PolarState Bus) (i j : Bus) :
    measActiveFlow grid x i j =
      x.voltageMag i * x.voltageMag j *
          (grid.conductance i j * Real.cos (phaseDiff x i j) +
            grid.susceptance i j * Real.sin (phaseDiff x i j)) -
        grid.conductance i j * x.voltageMag i ^ 2 := rfl

/-- Reactive power flow measurement function on branch $(i, j)$:
$h_{Q_{ij}}(x) = V_i V_j (G_{ij} \sin \theta_{ij} - B_{ij} \cos \theta_{ij})
+ V_i^2 (B_{ij} - b_{ij}^S / 2)$. -/
noncomputable def measReactiveFlow (grid : DistributionGrid Bus) (x : PolarState Bus)
    (i j : Bus) : ℝ :=
  x.voltageMag i * x.voltageMag j *
      (grid.conductance i j * Real.sin (phaseDiff x i j) -
        grid.susceptance i j * Real.cos (phaseDiff x i j)) +
    x.voltageMag i ^ 2 * (grid.susceptance i j - grid.shuntSusceptance i j / 2)

lemma measReactiveFlow_def (grid : DistributionGrid Bus) (x : PolarState Bus) (i j : Bus) :
    measReactiveFlow grid x i j =
      x.voltageMag i * x.voltageMag j *
          (grid.conductance i j * Real.sin (phaseDiff x i j) -
            grid.susceptance i j * Real.cos (phaseDiff x i j)) +
        x.voltageMag i ^ 2 * (grid.susceptance i j - grid.shuntSusceptance i j / 2) := rfl

@[simp, grind =]
lemma measReactiveFlow_apply (grid : DistributionGrid Bus) (x : PolarState Bus) (i j : Bus) :
    measReactiveFlow grid x i j =
      x.voltageMag i * x.voltageMag j *
          (grid.conductance i j * Real.sin (phaseDiff x i j) -
            grid.susceptance i j * Real.cos (phaseDiff x i j)) +
        x.voltageMag i ^ 2 * (grid.susceptance i j - grid.shuntSusceptance i j / 2) := rfl

private lemma complexVoltage_mul_star_admittance_mul (grid : DistributionGrid Bus)
    (x : PolarState Bus) (i j : Bus) :
    (complexVoltage x i * star (admittanceMatrix grid i j * complexVoltage x j)).re =
      x.voltageMag i *
        (x.voltageMag j *
          (grid.conductance i j * Real.cos (phaseDiff x i j) +
            grid.susceptance i j * Real.sin (phaseDiff x i j))) ∧
    (complexVoltage x i * star (admittanceMatrix grid i j * complexVoltage x j)).im =
      x.voltageMag i *
        (x.voltageMag j *
          (grid.conductance i j * Real.sin (phaseDiff x i j) -
            grid.susceptance i j * Real.cos (phaseDiff x i j))) := by
  have hexp : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := fun θ ↦ by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  rw [complexVoltage_def, complexVoltage_def, hexp, hexp, admittanceMatrix_apply]
  simp only [star_mul', Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    phaseDiff_def, Real.cos_sub, Real.sin_sub]
  constructor <;>
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im]
      ring

section FiniteBus

variable [Fintype Bus]

/-- Active power injection measurement function at bus $i$:
$h_{P_i}(x) = V_i \sum_j V_j (G_{ij} \cos \theta_{ij} + B_{ij} \sin \theta_{ij})$. -/
noncomputable def measActiveInjection (grid : DistributionGrid Bus) (x : PolarState Bus)
    (i : Bus) : ℝ :=
  x.voltageMag i * ∑ j : Bus,
    x.voltageMag j *
      (grid.conductance i j * Real.cos (phaseDiff x i j) +
        grid.susceptance i j * Real.sin (phaseDiff x i j))

lemma measActiveInjection_def (grid : DistributionGrid Bus) (x : PolarState Bus) (i : Bus) :
    measActiveInjection grid x i =
      x.voltageMag i * ∑ j : Bus,
        x.voltageMag j *
          (grid.conductance i j * Real.cos (phaseDiff x i j) +
            grid.susceptance i j * Real.sin (phaseDiff x i j)) := rfl

@[simp, grind =]
lemma measActiveInjection_apply (grid : DistributionGrid Bus) (x : PolarState Bus) (i : Bus) :
    measActiveInjection grid x i =
      x.voltageMag i * ∑ j : Bus,
        x.voltageMag j *
          (grid.conductance i j * Real.cos (phaseDiff x i j) +
            grid.susceptance i j * Real.sin (phaseDiff x i j)) := rfl

/-- Reactive power injection measurement function at bus $i$:
$h_{Q_i}(x) = V_i \sum_j V_j (G_{ij} \sin \theta_{ij} - B_{ij} \cos \theta_{ij})$. -/
noncomputable def measReactiveInjection (grid : DistributionGrid Bus) (x : PolarState Bus)
    (i : Bus) : ℝ :=
  x.voltageMag i * ∑ j : Bus,
    x.voltageMag j *
      (grid.conductance i j * Real.sin (phaseDiff x i j) -
        grid.susceptance i j * Real.cos (phaseDiff x i j))

lemma measReactiveInjection_def (grid : DistributionGrid Bus) (x : PolarState Bus) (i : Bus) :
    measReactiveInjection grid x i =
      x.voltageMag i * ∑ j : Bus,
        x.voltageMag j *
          (grid.conductance i j * Real.sin (phaseDiff x i j) -
            grid.susceptance i j * Real.cos (phaseDiff x i j)) := rfl

@[simp, grind =]
lemma measReactiveInjection_apply (grid : DistributionGrid Bus) (x : PolarState Bus) (i : Bus) :
    measReactiveInjection grid x i =
      x.voltageMag i * ∑ j : Bus,
        x.voltageMag j *
          (grid.conductance i j * Real.sin (phaseDiff x i j) -
            grid.susceptance i j * Real.cos (phaseDiff x i j)) := rfl

/-- Complex apparent power injection $S_i = \mathbf{V}_i \overline{\sum_j Y_{ij} \mathbf{V}_j}$
at bus $i$. -/
noncomputable def complexInjection (grid : DistributionGrid Bus) (x : PolarState Bus)
    (i : Bus) : ℂ :=
  complexVoltage x i * star (∑ j : Bus, admittanceMatrix grid i j * complexVoltage x j)

lemma complexInjection_def (grid : DistributionGrid Bus) (x : PolarState Bus) (i : Bus) :
    complexInjection grid x i =
      complexVoltage x i * star (∑ j : Bus, admittanceMatrix grid i j * complexVoltage x j) :=
  rfl

/-- The real part of the complex power injection $S_i = \mathbf{V}_i \overline{(Y \mathbf{V})_i}$
equals the polar active power injection measurement function $h_{P_i}(x)$. -/
theorem complexInjection_re_eq_measActiveInjection (grid : DistributionGrid Bus)
    (x : PolarState Bus) (i : Bus) :
    (complexInjection grid x i).re = measActiveInjection grid x i := by
  rw [complexInjection_def, star_sum, Finset.mul_sum, Complex.re_sum, measActiveInjection_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (complexVoltage_mul_star_admittance_mul grid x i j).1

/-- The imaginary part of the complex power injection
$S_i = \mathbf{V}_i \overline{(Y \mathbf{V})_i}$ equals the polar reactive power injection
measurement function $h_{Q_i}(x)$. -/
theorem complexInjection_im_eq_measReactiveInjection (grid : DistributionGrid Bus)
    (x : PolarState Bus) (i : Bus) :
    (complexInjection grid x i).im = measReactiveInjection grid x i := by
  rw [complexInjection_def, star_sum, Finset.mul_sum, Complex.im_sum, measReactiveInjection_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (complexVoltage_mul_star_admittance_mul grid x i j).2

end FiniteBus

/-! ### Angle-shift invariance and flat-profile evaluations -/

/-- Active branch power flow is invariant under uniform global voltage phase shifts. -/
theorem measActiveFlow_shiftAngle (grid : DistributionGrid Bus) (x : PolarState Bus) (δ : ℝ)
    (i j : Bus) :
    measActiveFlow grid (shiftAngle x δ) i j = measActiveFlow grid x i j := by
  simp [measActiveFlow]

/-- Reactive branch power flow is invariant under uniform global voltage phase shifts. -/
theorem measReactiveFlow_shiftAngle (grid : DistributionGrid Bus) (x : PolarState Bus) (δ : ℝ)
    (i j : Bus) :
    measReactiveFlow grid (shiftAngle x δ) i j = measReactiveFlow grid x i j := by
  simp [measReactiveFlow]

/-- Active bus power injection is invariant under uniform global voltage phase shifts. -/
theorem measActiveInjection_shiftAngle [Fintype Bus] (grid : DistributionGrid Bus)
    (x : PolarState Bus) (δ : ℝ) (i : Bus) :
    measActiveInjection grid (shiftAngle x δ) i = measActiveInjection grid x i := by
  simp [measActiveInjection]

/-- Reactive bus power injection is invariant under uniform global voltage phase shifts. -/
theorem measReactiveInjection_shiftAngle [Fintype Bus] (grid : DistributionGrid Bus)
    (x : PolarState Bus) (δ : ℝ) (i : Bus) :
    measReactiveInjection grid (shiftAngle x δ) i = measReactiveInjection grid x i := by
  simp [measReactiveInjection]

/-- At the flat voltage profile, every voltage magnitude measurement equals $1$. -/
@[simp, grind =]
theorem measVoltageMag_flatProfile (i : Bus) :
    measVoltageMag (flatProfile : PolarState Bus) i = 1 := rfl

/-- At the flat voltage profile, every voltage phase-angle measurement equals $0$. -/
@[simp, grind =]
theorem measVoltageAngle_flatProfile (i : Bus) :
    measVoltageAngle (flatProfile : PolarState Bus) i = 0 := rfl

/-- At the flat voltage profile, every active branch power flow vanishes identically. -/
theorem measActiveFlow_flatProfile (grid : DistributionGrid Bus) (i j : Bus) :
    measActiveFlow grid flatProfile i j = 0 := by
  simp [measActiveFlow]

/-- At the flat voltage profile, reactive branch power flow reduces to $-b_{ij}^S / 2$. -/
theorem measReactiveFlow_flatProfile (grid : DistributionGrid Bus) (i j : Bus) :
    measReactiveFlow grid flatProfile i j = -grid.shuntSusceptance i j / 2 := by
  simp [measReactiveFlow]
  ring

/-- At the flat voltage profile, active power injection at bus $i$ equals the row conductance sum
$\sum_j G_{ij}$. -/
theorem measActiveInjection_flatProfile [Fintype Bus] (grid : DistributionGrid Bus) (i : Bus) :
    measActiveInjection grid flatProfile i = ∑ j : Bus, grid.conductance i j := by
  simp [measActiveInjection]

/-- At the flat voltage profile, reactive power injection at bus $i$ equals the negated row
susceptance sum $-\sum_j B_{ij}$. -/
theorem measReactiveInjection_flatProfile [Fintype Bus] (grid : DistributionGrid Bus) (i : Bus) :
    measReactiveInjection grid flatProfile i = -∑ j : Bus, grid.susceptance i j := by
  simp [measReactiveInjection, Finset.sum_neg_distrib]

/-! ### $\Pi$-model self-admittance relations and branch-to-injection summation -/

/-- Standard $\Pi$-model diagonal admittance law: $G_{ii} = -\sum_{j \ne i} G_{ij}$ and
$B_{ii} = \sum_{j \ne i} (-B_{ij} + b_{ij}^S / 2)$ at every bus $i$. -/
def IsPiModelDiagonal [Fintype Bus] [DecidableEq Bus] (grid : DistributionGrid Bus) : Prop :=
  (∀ i : Bus, grid.conductance i i = -∑ j ∈ Finset.univ.erase i, grid.conductance i j) ∧
    ∀ i : Bus, grid.susceptance i i =
      ∑ j ∈ Finset.univ.erase i, (-grid.susceptance i j + grid.shuntSusceptance i j / 2)

@[simp, grind =]
lemma isPiModelDiagonal_iff [Fintype Bus] [DecidableEq Bus] (grid : DistributionGrid Bus) :
    IsPiModelDiagonal grid ↔
      (∀ i : Bus, grid.conductance i i = -∑ j ∈ Finset.univ.erase i, grid.conductance i j) ∧
        ∀ i : Bus, grid.susceptance i i =
          ∑ j ∈ Finset.univ.erase i, (-grid.susceptance i j + grid.shuntSusceptance i j / 2) :=
  Iff.rfl

/-- Under the $\Pi$-model diagonal law, the sum of outgoing active branch flows from bus $i$ to all
other buses $j \ne i$ equals the active power injection at bus $i$. -/
theorem sum_measActiveFlow_eq_measActiveInjection [Fintype Bus] [DecidableEq Bus]
    {grid : DistributionGrid Bus} (hpi : IsPiModelDiagonal grid) (x : PolarState Bus) (i : Bus) :
    ∑ j ∈ Finset.univ.erase i, measActiveFlow grid x i j = measActiveInjection grid x i := by
  rw [measActiveInjection_def, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag :
      x.voltageMag i *
          (x.voltageMag i *
            (grid.conductance i i * Real.cos (phaseDiff x i i) +
              grid.susceptance i i * Real.sin (phaseDiff x i i))) =
        ∑ j ∈ Finset.univ.erase i, -(grid.conductance i j * x.voltageMag i ^ 2) := by
    simp only [phaseDiff_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, hpi.1 i,
      Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measActiveFlow_def]
  ring

/-- Under the $\Pi$-model diagonal law, the sum of outgoing reactive branch flows from bus $i$ to
all other buses $j \ne i$ equals the reactive power injection at bus $i$. -/
theorem sum_measReactiveFlow_eq_measReactiveInjection [Fintype Bus] [DecidableEq Bus]
    {grid : DistributionGrid Bus} (hpi : IsPiModelDiagonal grid) (x : PolarState Bus) (i : Bus) :
    ∑ j ∈ Finset.univ.erase i, measReactiveFlow grid x i j = measReactiveInjection grid x i := by
  rw [measReactiveInjection_def, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag :
      x.voltageMag i *
          (x.voltageMag i *
            (grid.conductance i i * Real.sin (phaseDiff x i i) -
              grid.susceptance i i * Real.cos (phaseDiff x i i))) =
        ∑ j ∈ Finset.univ.erase i,
          x.voltageMag i ^ 2 * (grid.susceptance i j - grid.shuntSusceptance i j / 2) := by
    simp only [phaseDiff_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_sub, hpi.2 i]
    have hmul :
        x.voltageMag i * (x.voltageMag i *
            -∑ j ∈ Finset.univ.erase i,
              (-grid.susceptance i j + grid.shuntSusceptance i j / 2)) =
          x.voltageMag i ^ 2 *
            (-∑ j ∈ Finset.univ.erase i,
              (-grid.susceptance i j + grid.shuntSusceptance i j / 2)) := by ring
    rw [hmul, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measReactiveFlow_def]
  ring

/-! ### Variable-coupling locality -/

/-- A bus voltage magnitude measurement $h_{V_i}(x)$ depends only on the voltage magnitude at bus
$i$. -/
theorem measVoltageMag_eq_of_eq_at {x y : PolarState Bus} {i : Bus}
    (hV : x.voltageMag i = y.voltageMag i) :
    measVoltageMag x i = measVoltageMag y i := hV

/-- A bus voltage phase-angle measurement $h_{\theta_i}(x)$ depends only on the phase angle at bus
$i$. -/
theorem measVoltageAngle_eq_of_eq_at {x y : PolarState Bus} {i : Bus}
    (hθ : x.voltageAngle i = y.voltageAngle i) :
    measVoltageAngle x i = measVoltageAngle y i := hθ

/-- Active power flow $h_{P_{ij}}(x)$ depends only on the four polar state variables at the branch
endpoints $i$ and $j$. -/
theorem measActiveFlow_eq_of_eq_endpoints (grid : DistributionGrid Bus) {x y : PolarState Bus}
    {i j : Bus} (hVi : x.voltageMag i = y.voltageMag i) (hVj : x.voltageMag j = y.voltageMag j)
    (hθi : x.voltageAngle i = y.voltageAngle i) (hθj : x.voltageAngle j = y.voltageAngle j) :
    measActiveFlow grid x i j = measActiveFlow grid y i j := by
  simp [measActiveFlow, phaseDiff, hVi, hVj, hθi, hθj]

/-- Reactive power flow $h_{Q_{ij}}(x)$ depends only on the four polar state variables at the
branch endpoints $i$ and $j$. -/
theorem measReactiveFlow_eq_of_eq_endpoints (grid : DistributionGrid Bus) {x y : PolarState Bus}
    {i j : Bus} (hVi : x.voltageMag i = y.voltageMag i) (hVj : x.voltageMag j = y.voltageMag j)
    (hθi : x.voltageAngle i = y.voltageAngle i) (hθj : x.voltageAngle j = y.voltageAngle j) :
    measReactiveFlow grid x i j = measReactiveFlow grid y i j := by
  simp [measReactiveFlow, phaseDiff, hVi, hVj, hθi, hθj]

/-- Active power injection $h_{P_i}(x)$ depends only on the state at bus $i$ together with the
states at buses $j$ coupled to $i$ by nonzero conductance or susceptance ($G_{ij} \ne 0$ or
$B_{ij} \ne 0$). -/
theorem measActiveInjection_eq_of_eq_admittance_nbrs [Fintype Bus] (grid : DistributionGrid Bus)
    {x y : PolarState Bus} {i : Bus} (hVi : x.voltageMag i = y.voltageMag i)
    (hθi : x.voltageAngle i = y.voltageAngle i)
    (hnbr : ∀ j : Bus, grid.conductance i j ≠ 0 ∨ grid.susceptance i j ≠ 0 →
      x.voltageMag j = y.voltageMag j ∧ x.voltageAngle j = y.voltageAngle j) :
    measActiveInjection grid x i = measActiveInjection grid y i := by
  rw [measActiveInjection_def, measActiveInjection_def, hVi]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hG : grid.conductance i j = 0
  · by_cases hB : grid.susceptance i j = 0
    · simp [hG, hB]
    · obtain ⟨hVj, hθj⟩ := hnbr j (Or.inr hB)
      simp [phaseDiff, hVj, hθi, hθj]
  · obtain ⟨hVj, hθj⟩ := hnbr j (Or.inl hG)
    simp [phaseDiff, hVj, hθi, hθj]

/-- Reactive power injection $h_{Q_i}(x)$ depends only on the state at bus $i$ together with the
states at buses $j$ coupled to $i$ by nonzero conductance or susceptance ($G_{ij} \ne 0$ or
$B_{ij} \ne 0$). -/
theorem measReactiveInjection_eq_of_eq_admittance_nbrs [Fintype Bus] (grid : DistributionGrid Bus)
    {x y : PolarState Bus} {i : Bus} (hVi : x.voltageMag i = y.voltageMag i)
    (hθi : x.voltageAngle i = y.voltageAngle i)
    (hnbr : ∀ j : Bus, grid.conductance i j ≠ 0 ∨ grid.susceptance i j ≠ 0 →
      x.voltageMag j = y.voltageMag j ∧ x.voltageAngle j = y.voltageAngle j) :
    measReactiveInjection grid x i = measReactiveInjection grid y i := by
  rw [measReactiveInjection_def, measReactiveInjection_def, hVi]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hG : grid.conductance i j = 0
  · by_cases hB : grid.susceptance i j = 0
    · simp [hG, hB]
    · obtain ⟨hVj, hθj⟩ := hnbr j (Or.inr hB)
      simp [phaseDiff, hVj, hθi, hθj]
  · obtain ⟨hVj, hθj⟩ := hnbr j (Or.inl hG)
    simp [phaseDiff, hVj, hθi, hθj]

end Measurements

section ThreeBusCounterexample

/-- Concrete 3-bus resistive $\Pi$-model radial distribution network with unit-conductance lines
connecting bus $0$ to bus $1$ and bus $1$ to bus $2$. -/
def threeBusGrid : DistributionGrid (Fin 3) where
  conductance := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1 | 2, 1 => -1 | 2, 2 => 1
    | _, _ => 0
  susceptance := 0
  shuntSusceptance := 0

/-- `threeBusGrid` satisfies the exact $\Pi$-model diagonal admittance relations at every bus. -/
theorem threeBusGrid_isPiModelDiagonal : IsPiModelDiagonal threeBusGrid := by
  constructor
  · intro i
    fin_cases i
    · simp [threeBusGrid, Fin.sum_univ_three, Finset.sum_erase_eq_sub]
    · simp [threeBusGrid, Fin.sum_univ_three, Finset.sum_erase_eq_sub]
      norm_num
    · simp [threeBusGrid, Fin.sum_univ_three, Finset.sum_erase_eq_sub]
  · intro i
    fin_cases i <;> simp [threeBusGrid]

/-- On `threeBusGrid` ($2 \times 3 - 1 = 5$ non-slack state variables), the $m_a = 3$ real-time
measurement map $(h_{V_0}(x), h_{V_1}(x), h_{P_{01}}(x))$ is non-surjective: for the target vector
$z^a = (1, 1, 4)$, no polar state $x$ satisfies $h^a(x) = z^a$, and the unit-weight least-squares
objective is bounded below by $1/16 > 0$ over all states $x$. -/
theorem threeBusGrid_underdetermined_ac_infeasible :
    (¬ ∃ x : PolarState (Fin 3),
        measVoltageMag x 0 = 1 ∧ measVoltageMag x 1 = 1 ∧
          measActiveFlow threeBusGrid x 0 1 = 4) ∧
      ∀ x : PolarState (Fin 3),
        1 / 16 ≤ (1 - measVoltageMag x 0) ^ 2 + (1 - measVoltageMag x 1) ^ 2 +
          (4 - measActiveFlow threeBusGrid x 0 1) ^ 2 := by
  have hflow : ∀ x : PolarState (Fin 3),
      measActiveFlow threeBusGrid x 0 1 =
        x.voltageMag 0 ^ 2 - x.voltageMag 0 * x.voltageMag 1 * Real.cos (phaseDiff x 0 1) := by
    intro x
    simp only [measActiveFlow, threeBusGrid, Matrix.of_apply, Matrix.zero_apply]
    ring
  have hbound : ∀ x : PolarState (Fin 3),
      1 / 16 ≤ (1 - measVoltageMag x 0) ^ 2 + (1 - measVoltageMag x 1) ^ 2 +
        (4 - measActiveFlow threeBusGrid x 0 1) ^ 2 := by
    intro x
    rw [measVoltageMag_apply, measVoltageMag_apply, hflow x]
    set v0 := x.voltageMag 0
    set v1 := x.voltageMag 1
    set c := Real.cos (phaseDiff x 0 1)
    by_cases hv0 : (1 / 4 : ℝ) ≤ |1 - v0|
    · have h1 : (1 / 4 : ℝ) ^ 2 ≤ |1 - v0| ^ 2 := pow_le_pow_left₀ (by norm_num) hv0 2
      rw [sq_abs] at h1
      nlinarith [sq_nonneg (1 - v1), sq_nonneg (4 - (v0 ^ 2 - v0 * v1 * c))]
    · by_cases hv1 : (1 / 4 : ℝ) ≤ |1 - v1|
      · have h1 : (1 / 4 : ℝ) ^ 2 ≤ |1 - v1| ^ 2 := pow_le_pow_left₀ (by norm_num) hv1 2
        rw [sq_abs] at h1
        nlinarith [sq_nonneg (1 - v0), sq_nonneg (4 - (v0 ^ 2 - v0 * v1 * c))]
      · push Not at hv0 hv1
        rw [abs_lt] at hv0 hv1
        have hc_ge : -1 ≤ c := Real.neg_one_le_cos (phaseDiff x 0 1)
        have hv01_nonneg : 0 ≤ v0 * v1 := mul_nonneg (by linarith) (by linarith)
        have hprod_le : -(v0 * v1 * c) ≤ v0 * v1 := by nlinarith
        have hres : (7 / 8 : ℝ) ≤ 4 - (v0 ^ 2 - v0 * v1 * c) := by
          nlinarith [sq_nonneg (v0 - 5 / 4), sq_nonneg (v1 - 5 / 4)]
        nlinarith [sq_nonneg (1 - v0), sq_nonneg (1 - v1)]
  refine ⟨fun ⟨x, hx0, hx1, hxP⟩ ↦ ?_, hbound⟩
  have hle := hbound x
  rw [hx0, hx1, hxP] at hle
  norm_num at hle

end ThreeBusCounterexample

section SetupAndVariability

/-- Sensor deployment counts for an AC distribution network with slack-bus angle reference:
bus count, line count, feeder terminal units (FTUs, each reporting $V$ and outgoing $P, Q$ flows),
SCADA power-injection units (reporting $P, Q$), $\mu$-PMUs (reporting $V, \theta$), and delayed
smart meters (reporting $P, Q$). -/
@[ext]
structure MeasurementSetup where
  /-- Number of buses in the distribution network. -/
  nBus : ℕ
  /-- Number of branches in the distribution network. -/
  nLine : ℕ
  /-- Number of real-time feeder terminal units (3 scalar measurements each). -/
  nFTU : ℕ
  /-- Number of real-time SCADA injection measurement locations (2 scalar measurements each). -/
  nSCADA : ℕ
  /-- Number of real-time $\mu$-PMU phasor measurement locations (2 scalar measurements each). -/
  nPMU : ℕ
  /-- Number of delayed smart meters (2 scalar measurements each). -/
  nSmartMeter : ℕ
  deriving DecidableEq

/-- Number of unknown real state variables $n = 2 N_{\mathrm{bus}} - 1$ when one reference bus
angle is fixed to zero (for $1 \le N_{\mathrm{bus}}$). -/
def MeasurementSetup.stateDim (s : MeasurementSetup) : ℕ := 2 * s.nBus - 1

/-- Number of real-time available scalar measurements
$m_a = 3 N_{\mathrm{FTU}} + 2 (N_{\mathrm{SCADA}} + N_{\mathrm{PMU}})$. -/
def MeasurementSetup.availMeasCount (s : MeasurementSetup) : ℕ :=
  3 * s.nFTU + 2 * (s.nSCADA + s.nPMU)

/-- Number of delayed scalar measurements $m_d = 2 N_{\mathrm{SM}}$. -/
def MeasurementSetup.delayedMeasCount (s : MeasurementSetup) : ℕ := 2 * s.nSmartMeter

/-- Total number of historical scalar measurements $m = m_a + m_d$. -/
def MeasurementSetup.totalMeasCount (s : MeasurementSetup) : ℕ :=
  s.availMeasCount + s.delayedMeasCount

@[simp, grind =]
lemma MeasurementSetup.stateDim_apply (s : MeasurementSetup) :
    s.stateDim = 2 * s.nBus - 1 := rfl

@[simp, grind =]
lemma MeasurementSetup.availMeasCount_apply (s : MeasurementSetup) :
    s.availMeasCount = 3 * s.nFTU + 2 * (s.nSCADA + s.nPMU) := rfl

@[simp, grind =]
lemma MeasurementSetup.delayedMeasCount_apply (s : MeasurementSetup) :
    s.delayedMeasCount = 2 * s.nSmartMeter := rfl

@[simp, grind =]
lemma MeasurementSetup.totalMeasCount_apply (s : MeasurementSetup) :
    s.totalMeasCount = s.availMeasCount + s.delayedMeasCount := rfl

/-- Base IEEE 33-bus test case sensor deployment: 33 buses, 37 lines, 1 substation FTU, 15 SCADA
power-injection nodes, 5 $\mu$-PMUs, and 18 delayed smart meters. -/
def ieee33BaseSetup : MeasurementSetup := ⟨33, 37, 1, 15, 5, 18⟩

/-- Alternative IEEE 33-bus deployment swapping PMU and SCADA counts (15 $\mu$-PMUs, 5 SCADA
nodes, 1 substation FTU, and 28 remaining smart-metered nodes). -/
def ieee33HighPMUSetup : MeasurementSetup := ⟨33, 37, 1, 5, 15, 28⟩

/-- Alternative IEEE 33-bus deployment with increased SCADA coverage (5 $\mu$-PMUs, 25 SCADA
nodes, 1 substation FTU, and 8 remaining smart-metered nodes). -/
def ieee33HighSCADASetup : MeasurementSetup := ⟨33, 37, 1, 25, 5, 8⟩

lemma ieee33BaseSetup_def : ieee33BaseSetup = ⟨33, 37, 1, 15, 5, 18⟩ := rfl
lemma ieee33HighPMUSetup_def : ieee33HighPMUSetup = ⟨33, 37, 1, 5, 15, 28⟩ := rfl
lemma ieee33HighSCADASetup_def : ieee33HighSCADASetup = ⟨33, 37, 1, 25, 5, 8⟩ := rfl

/-- Exact state dimension and measurement counts for the IEEE 33-bus base case: $n = 65$,
$m_a = 43$, $m_d = 36$, $m = 79$, confirming real-time underdeterminacy ($m_a < n$) and
retrospective redundancy ($n < m$). -/
theorem ieee33BaseSetup_counts :
    ieee33BaseSetup.stateDim = 65 ∧
      ieee33BaseSetup.availMeasCount = 43 ∧
      ieee33BaseSetup.delayedMeasCount = 36 ∧
      ieee33BaseSetup.totalMeasCount = 79 ∧
      ieee33BaseSetup.availMeasCount < ieee33BaseSetup.stateDim ∧
      ieee33BaseSetup.stateDim < ieee33BaseSetup.totalMeasCount := by
  decide

/-- Swapping to 15 $\mu$-PMUs and 5 SCADA devices preserves the real-time measurement count
$m_a = 43 < 65$. -/
theorem ieee33HighPMUSetup_counts :
    ieee33HighPMUSetup.stateDim = 65 ∧
      ieee33HighPMUSetup.availMeasCount = 43 ∧
      ieee33HighPMUSetup.availMeasCount = ieee33BaseSetup.availMeasCount ∧
      ieee33HighPMUSetup.availMeasCount < ieee33HighPMUSetup.stateDim := by
  decide

/-- Increasing SCADA coverage to 25 devices (with 5 $\mu$-PMUs and 1 FTU) yields
$m_a = 63 < 65$, so the system remains underdetermined in real time. -/
theorem ieee33HighSCADASetup_counts :
    ieee33HighSCADASetup.stateDim = 65 ∧
      ieee33HighSCADASetup.availMeasCount = 63 ∧
      ieee33HighSCADASetup.availMeasCount < ieee33HighSCADASetup.stateDim := by
  decide

/-- Operating-condition uniform sampling range specifying voltage magnitude bounds
$[V_{\min}, V_{\max}]$ (in per-unit) and symmetric voltage phase-angle half-width $\Theta$
(in degrees, representing $[-\Theta, +\Theta]$). -/
@[ext]
structure VariabilityScenario where
  /-- Lower bound on bus voltage magnitude in per-unit. -/
  voltageMin : ℝ
  /-- Upper bound on bus voltage magnitude in per-unit. -/
  voltageMax : ℝ
  /-- Symmetric half-width on bus voltage phase angle in degrees. -/
  angleHalfWidthDeg : ℝ

/-- Low-variability operating scenario: $V \in [0.975, 1.025]$ p.u. and
$\theta \in [-7.5^\circ, +7.5^\circ]$. -/
@[simps]
noncomputable def lowVariability : VariabilityScenario := ⟨0.975, 1.025, 7.5⟩

/-- Medium-variability operating scenario as stated in the simulation setup prose:
$V \in [0.95, 1.05]$ p.u. and $\theta \in [-15^\circ, +15^\circ]$. -/
@[simps]
noncomputable def mediumVariabilityText : VariabilityScenario := ⟨0.95, 1.05, 15⟩

/-- Medium-variability operating scenario as tabulated in the variability table:
$V \in [0.95, 1.05]$ p.u. and $\theta \in [-15.5^\circ, +15.5^\circ]$. -/
@[simps]
noncomputable def mediumVariabilityTable : VariabilityScenario := ⟨0.95, 1.05, 15.5⟩

/-- High-variability operating scenario: $V \in [0.925, 1.075]$ p.u. and
$\theta \in [-22.5^\circ, +22.5^\circ]$. -/
@[simps]
noncomputable def highVariability : VariabilityScenario := ⟨0.925, 1.075, 22.5⟩

/-- Strict nesting of voltage magnitude intervals across low, medium, and high variability
scenarios, together with the $0.5^\circ$ discrepancy between the prose ($\pm 15^\circ$) and
tabulated ($\pm 15.5^\circ$) medium-variability angle half-widths. -/
theorem mediumVariability_angle_discrepancy :
    mediumVariabilityText.voltageMin = mediumVariabilityTable.voltageMin ∧
      mediumVariabilityText.voltageMax = mediumVariabilityTable.voltageMax ∧
      mediumVariabilityText.angleHalfWidthDeg = 15 ∧
      mediumVariabilityTable.angleHalfWidthDeg = 15.5 ∧
      mediumVariabilityText.angleHalfWidthDeg ≠ mediumVariabilityTable.angleHalfWidthDeg ∧
      highVariability.voltageMin < mediumVariabilityTable.voltageMin ∧
      mediumVariabilityTable.voltageMin < lowVariability.voltageMin ∧
      lowVariability.voltageMax < mediumVariabilityTable.voltageMax ∧
      mediumVariabilityTable.voltageMax < highVariability.voltageMax ∧
      lowVariability.angleHalfWidthDeg < mediumVariabilityText.angleHalfWidthDeg ∧
      mediumVariabilityTable.angleHalfWidthDeg < highVariability.angleHalfWidthDeg := by
  simp only [lowVariability_voltageMin, lowVariability_voltageMax,
    lowVariability_angleHalfWidthDeg, mediumVariabilityText_voltageMin,
    mediumVariabilityText_voltageMax, mediumVariabilityText_angleHalfWidthDeg,
    mediumVariabilityTable_voltageMin, mediumVariabilityTable_voltageMax,
    mediumVariabilityTable_angleHalfWidthDeg, highVariability_voltageMin,
    highVariability_voltageMax, highVariability_angleHalfWidthDeg]
  norm_num

end SetupAndVariability

end Papers.arxiv_2307_16822
