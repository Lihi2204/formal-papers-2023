module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Franceschini, Claudia Zoccarato,
   Selena Baldan, Matteo Frigo, Massimiliano Ferronato, Carlo Janna, Giovanni Isotton, Pietro
   Teatini, "Unexpected fault activation due to underground gas storage in produced reservoirs.
   Part I: Mathematical model and mechanisms", arXiv:2308.02198,
   https://arxiv.org/abs/2308.02198. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multiphase Porous-Media Flow, Oedometric Uncoupling, and Fault Pressure Extension

Formalization of the multiphase compositional porous-media flow equations, poroelastic porosity
evolution, oedometric mass-balance uncoupling, finite-volume elemental conservation, and
zero-thickness fault pressure variation rules for underground gas storage (UGS) reservoirs in
`arXiv:2308.02198`:

1. **Multiphase saturation and mass-fraction constraints**: phase saturation simplex
   (`Papers.arxiv_2308_02198.IsPhaseSaturation`), two-phase liquid/gas saturation constructor on
   `Fin 2`
   (`Papers.arxiv_2308_02198.twoPhaseSaturation`), component mass fractions across fluid phases
   (`Papers.arxiv_2308_02198.IsMassFraction`), component bulk density
   (`Papers.arxiv_2308_02198.speciesBulkDensity`), and component mass flux
   (`Papers.arxiv_2308_02198.speciesFlux`), with nonnegativity, porosity linearity, and exact
   component
   summation identities.
2. **Multiphase Darcy's law and continuum species mass conservation**: phase Darcy velocity
   (`Papers.arxiv_2308_02198.darcyPhaseVelocity`) and mass flux
   (`Papers.arxiv_2308_02198.darcyPhaseFlux`),
   hydrostatic equilibrium characterization (`∇p_β = ρ_β g`) under `PosDef` permeability and
   `0 < μ`, hydraulic dissipation inequalities, 3D anisotropic permeability
   (`Papers.arxiv_2308_02198.anisotropicPerm3D`, `Papers.arxiv_2308_02198.rotliegendPerm3D`),
   Euclidean spatial
   gradient (`Papers.arxiv_2308_02198.spatialGrad`), and continuum species mass conservation
   (`Papers.arxiv_2308_02198.IsSpeciesMassBalance`) with summation to total fluid conservation.
3. **Averaged pore pressure, poroelastic porosity, and oedometric uncoupling**: saturation-averaged
   fluid pressure (`Papers.arxiv_2308_02198.avgFluidPressure`), Biot poroelastic porosity update
   (`Papers.arxiv_2308_02198.poroelasticPorosity`), Terzaghi vertical stress rate `dσ_z = α dp`,
   oedometric volumetric strain rate `∂_t ε_v = C_m α ∂_t p`, and porosity storage evolution via
   `Papers.arxiv_2308_02198.oedometricStorageCoeff`.
4. **Finite-volume conservation, fault pressure variations, and 3D Rotliegend witnesses**:
   skew-symmetric inter-cell flux cancellation
   (`Papers.arxiv_2308_02198.IsConservativeIntercellFlux`,
   `Papers.arxiv_2308_02198.IsFiniteVolumeMassBalance`), sealing
   (`Papers.arxiv_2308_02198.sealingFaultPressureVar`) and non-sealing
   (`Papers.arxiv_2308_02198.nonSealingFaultPressureVar`) fault pressure variations in `[-10, 0]`
   MPa, and
   3D Rotliegend witnesses (`Papers.arxiv_2308_02198.exists_rotliegend_hydrostatic_massBalance`,
   `Papers.arxiv_2308_02198.exists_rotliegend_nonhydrostatic_dissipation`).

## Main declarations

- Saturation & mass fractions: `Papers.arxiv_2308_02198.IsPhaseSaturation`,
  `Papers.arxiv_2308_02198.twoPhaseSaturation`, `Papers.arxiv_2308_02198.IsMassFraction`,
  `Papers.arxiv_2308_02198.speciesBulkDensity`,
  `Papers.arxiv_2308_02198.sum_speciesBulkDensity`,
  `Papers.arxiv_2308_02198.speciesFlux`, `Papers.arxiv_2308_02198.sum_speciesFlux`.
- Multiphase Darcy flow & species balance: `Papers.arxiv_2308_02198.darcyPhaseVelocity`,
  `Papers.arxiv_2308_02198.darcyPhaseFlux`,
  `Papers.arxiv_2308_02198.darcyPhaseFlux_eq_zero_iff`,
  `Papers.arxiv_2308_02198.inner_darcyPhaseVelocity_drivingForce_nonpos`,
  `Papers.arxiv_2308_02198.inner_darcyPhaseVelocity_drivingForce_neg`,
  `Papers.arxiv_2308_02198.anisotropicPerm3D`, `Papers.arxiv_2308_02198.rotliegendPerm3D`,
  `Papers.arxiv_2308_02198.posDef_rotliegendPerm3D`, `Papers.arxiv_2308_02198.spatialGrad`,
  `Papers.arxiv_2308_02198.IsSpeciesMassBalance`,
  `Papers.arxiv_2308_02198.isSpeciesMassBalance_sum`.
- Poroelasticity & oedometric uncoupling: `Papers.arxiv_2308_02198.avgFluidPressure`,
  `Papers.arxiv_2308_02198.poroelasticPorosity`,
  `Papers.arxiv_2308_02198.hasDerivAt_effectiveVerticalStress_of_terzaghi`,
  `Papers.arxiv_2308_02198.hasDerivAt_oedometricVolStrain`,
  `Papers.arxiv_2308_02198.hasDerivAt_oedometricVolStrain_of_terzaghi`,
  `Papers.arxiv_2308_02198.oedometricStorageCoeff`,
  `Papers.arxiv_2308_02198.hasDerivAt_poroelasticPorosity_oedometric`.
- Finite-volume & fault pressure rules: `Papers.arxiv_2308_02198.IsConservativeIntercellFlux`,
  `Papers.arxiv_2308_02198.sum_intercellFlux_eq_zero`,
  `Papers.arxiv_2308_02198.IsFiniteVolumeMassBalance`,
  `Papers.arxiv_2308_02198.deriv_totalCellMass_eq_sum_source`,
  `Papers.arxiv_2308_02198.sealingFaultPressureVar`,
  `Papers.arxiv_2308_02198.nonSealingFaultPressureVar`,
  `Papers.arxiv_2308_02198.nonSealingFaultPressureVar_mem_Icc_ugs`,
  `Papers.arxiv_2308_02198.exists_rotliegend_hydrostatic_massBalance`,
  `Papers.arxiv_2308_02198.exists_rotliegend_nonhydrostatic_dissipation`.

## Source correspondence

- `02_Model.tex` (Section 2.2, lines 247–344):
  - `\label{eq:mass_bal}`: `Papers.arxiv_2308_02198.IsSpeciesMassBalanceAt`,
    `Papers.arxiv_2308_02198.IsSpeciesMassBalance`,
    `Papers.arxiv_2308_02198.isSpeciesMassBalanceAt_sum`,
    `Papers.arxiv_2308_02198.isSpeciesMassBalance_sum`.
  - `\label{eq:dens_k}`: `Papers.arxiv_2308_02198.speciesBulkDensity`,
    `Papers.arxiv_2308_02198.speciesBulkDensity_nonneg`,
    `Papers.arxiv_2308_02198.speciesBulkDensity_add_porosity`,
    `Papers.arxiv_2308_02198.speciesBulkDensity_mul_porosity`.
  - `\label{eq:constrSx}`: `Papers.arxiv_2308_02198.IsPhaseSaturation`,
    `Papers.arxiv_2308_02198.twoPhaseSaturation`, `Papers.arxiv_2308_02198.IsMassFraction`,
    `Papers.arxiv_2308_02198.sum_speciesBulkDensity`, `Papers.arxiv_2308_02198.sum_speciesFlux`.
  - `\label{eq:Fkappa}`: `Papers.arxiv_2308_02198.speciesFlux`.
  - `\label{eq:Fbeta}`: `Papers.arxiv_2308_02198.darcyPhaseVelocity`,
  `Papers.arxiv_2308_02198.darcyPhaseFlux`,
    `Papers.arxiv_2308_02198.darcyPhaseVelocity_eq_zero_iff`,
    `Papers.arxiv_2308_02198.darcyPhaseFlux_eq_zero_iff`,
    `Papers.arxiv_2308_02198.inner_darcyPhaseVelocity_drivingForce_nonpos`,
    `Papers.arxiv_2308_02198.inner_darcyPhaseVelocity_drivingForce_neg`,
    `Papers.arxiv_2308_02198.spatialGrad`.
  - `\label{eq:phidef}`: `Papers.arxiv_2308_02198.poroelasticPorosity`,
    `Papers.arxiv_2308_02198.poroelasticPorosity_ref`,
    `Papers.arxiv_2308_02198.poroelasticPorosity_biot_one`,
    `Papers.arxiv_2308_02198.poroelasticPorosity_mono_pressure`.
  - `\label{eq:pfluid}`: `Papers.arxiv_2308_02198.avgFluidPressure`,
    `Papers.arxiv_2308_02198.avgFluidPressure_const`,
    `Papers.arxiv_2308_02198.avgFluidPressure_mem_Icc`.
  - `\label{eq:depsv}`: `Papers.arxiv_2308_02198.hasDerivAt_effectiveVerticalStress_of_terzaghi`,
    `Papers.arxiv_2308_02198.hasDerivAt_oedometricVolStrain`,
    `Papers.arxiv_2308_02198.hasDerivAt_oedometricVolStrain_of_terzaghi`,
    `Papers.arxiv_2308_02198.oedometricStorageCoeff`,
    `Papers.arxiv_2308_02198.hasDerivAt_poroelasticPorosity_oedometric`.
  - Finite-volume conservation and zero-thickness fault pressure variations (lines 329–344):
    `Papers.arxiv_2308_02198.IsConservativeIntercellFlux`,
    `Papers.arxiv_2308_02198.sum_intercellFlux_eq_zero`,
    `Papers.arxiv_2308_02198.IsFiniteVolumeMassBalance`,
    `Papers.arxiv_2308_02198.hasDerivAt_totalCellMass`,
    `Papers.arxiv_2308_02198.deriv_totalCellMass_eq_sum_source`,
    `Papers.arxiv_2308_02198.sealingFaultPressureVar`,
    `Papers.arxiv_2308_02198.nonSealingFaultPressureVar`.
- `03_NumRes.tex` (Section 4.1, lines 199–243):
  - Anisotropic Rotliegend permeability `k_h = 600` mD, `k_v = 300` mD (line 210):
    `Papers.arxiv_2308_02198.anisotropicPerm3D`, `Papers.arxiv_2308_02198.rotliegendPerm3D`,
    `Papers.arxiv_2308_02198.posDef_rotliegendPerm3D`,
    `Papers.arxiv_2308_02198.exists_rotliegend_hydrostatic_massBalance`,
    `Papers.arxiv_2308_02198.exists_rotliegend_nonhydrostatic_dissipation`.
  - Compartment pore-pressure perturbation enclosure `[-10, 0]` MPa (lines 227–235):
    `Papers.arxiv_2308_02198.sealingFaultPressureVar_mem_Icc_ugs`,
    `Papers.arxiv_2308_02198.nonSealingFaultPressureVar_mem_Icc_ugs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02198

open Matrix
open scoped InnerProductSpace

/-! ### 1. Multiphase Saturation and Component Mass-Fraction Constraints -/

section SaturationAndMassFraction

/-- Phase saturation constraint on a finite type of fluid phases `β`: every phase saturation is
nonnegative and the saturations sum to unity. -/
def IsPhaseSaturation {β : Type*} [Fintype β] (S : β → ℝ) : Prop :=
  (∀ b, 0 ≤ S b) ∧ ∑ b, S b = 1

theorem isPhaseSaturation_def {β : Type*} [Fintype β] (S : β → ℝ) :
    IsPhaseSaturation S = ((∀ b, 0 ≤ S b) ∧ ∑ b, S b = 1) := rfl

@[simp, grind =] theorem isPhaseSaturation_iff {β : Type*} [Fintype β] {S : β → ℝ} :
    IsPhaseSaturation S ↔ (∀ b, 0 ≤ S b) ∧ ∑ b, S b = 1 := Iff.rfl

/-- Every phase saturation in a valid saturation distribution is nonnegative. -/
theorem IsPhaseSaturation.nonneg {β : Type*} [Fintype β] {S : β → ℝ}
    (hS : IsPhaseSaturation S) (b : β) : 0 ≤ S b := hS.1 b

/-- Phase saturations sum to `1`. -/
theorem IsPhaseSaturation.sum_eq_one {β : Type*} [Fintype β] {S : β → ℝ}
    (hS : IsPhaseSaturation S) : ∑ b, S b = 1 := hS.2

/-- Every phase saturation lies in `[0, 1]`. -/
theorem IsPhaseSaturation.mem_Icc {β : Type*} [Fintype β] {S : β → ℝ}
    (hS : IsPhaseSaturation S) (b : β) : S b ∈ Set.Icc 0 1 :=
  ⟨hS.nonneg b, hS.sum_eq_one ▸ Finset.single_le_sum (fun b' _ ↦ hS.nonneg b') (Finset.mem_univ b)⟩

/-- Two-phase liquid/gas saturation on `Fin 2` with liquid saturation `sLiq` at `0` and gas
saturation `1 - sLiq` at `1`. -/
def twoPhaseSaturation (sLiq : ℝ) : Fin 2 → ℝ := ![sLiq, 1 - sLiq]

theorem twoPhaseSaturation_def (sLiq : ℝ) : twoPhaseSaturation sLiq = ![sLiq, 1 - sLiq] := rfl

@[simp, grind =] theorem twoPhaseSaturation_zero (sLiq : ℝ) :
    twoPhaseSaturation sLiq 0 = sLiq := rfl

@[simp, grind =] theorem twoPhaseSaturation_one (sLiq : ℝ) :
    twoPhaseSaturation sLiq 1 = 1 - sLiq := rfl

@[grind =] theorem sum_twoPhaseSaturation (sLiq : ℝ) :
    ∑ b : Fin 2, twoPhaseSaturation sLiq b = 1 := by
  rw [Fin.sum_univ_two, twoPhaseSaturation_zero, twoPhaseSaturation_one]; ring

/-- `twoPhaseSaturation sLiq` satisfies `IsPhaseSaturation` if and only if `sLiq ∈ [0, 1]`. -/
@[grind =] theorem isPhaseSaturation_twoPhaseSaturation_iff {sLiq : ℝ} :
    IsPhaseSaturation (twoPhaseSaturation sLiq) ↔ sLiq ∈ Set.Icc 0 1 := by
  simp only [isPhaseSaturation_iff, sum_twoPhaseSaturation, and_true, Fin.forall_fin_two,
    twoPhaseSaturation_zero, twoPhaseSaturation_one, Set.mem_Icc, sub_nonneg]

/-- Constructor for two-phase liquid/gas saturation from `sLiq ∈ [0, 1]`. -/
theorem isPhaseSaturation_twoPhaseSaturation {sLiq : ℝ} (hs : sLiq ∈ Set.Icc 0 1) :
    IsPhaseSaturation (twoPhaseSaturation sLiq) :=
  isPhaseSaturation_twoPhaseSaturation_iff.mpr hs

/-- Component mass-fraction constraint for fluid components `κ` across fluid phases `β`: all mass
fractions are nonnegative and sum to unity within every phase. -/
def IsMassFraction {β κ : Type*} [Fintype κ] (χ : β → κ → ℝ) : Prop :=
  (∀ b c, 0 ≤ χ b c) ∧ ∀ b, ∑ c, χ b c = 1

theorem isMassFraction_def {β κ : Type*} [Fintype κ] (χ : β → κ → ℝ) :
    IsMassFraction χ = ((∀ b c, 0 ≤ χ b c) ∧ ∀ b, ∑ c, χ b c = 1) := rfl

@[simp, grind =] theorem isMassFraction_iff {β κ : Type*} [Fintype κ] {χ : β → κ → ℝ} :
    IsMassFraction χ ↔ (∀ b c, 0 ≤ χ b c) ∧ ∀ b, ∑ c, χ b c = 1 := Iff.rfl

/-- Every component mass fraction in phase `b` is nonnegative. -/
theorem IsMassFraction.nonneg {β κ : Type*} [Fintype κ] {χ : β → κ → ℝ}
    (hχ : IsMassFraction χ) (b : β) (c : κ) : 0 ≤ χ b c := hχ.1 b c

/-- Component mass fractions within each phase `b` sum to `1`. -/
theorem IsMassFraction.sum_eq_one {β κ : Type*} [Fintype κ] {χ : β → κ → ℝ}
    (hχ : IsMassFraction χ) (b : β) : ∑ c, χ b c = 1 := hχ.2 b

/-- Every component mass fraction lies in `[0, 1]`. -/
theorem IsMassFraction.mem_Icc {β κ : Type*} [Fintype κ] {χ : β → κ → ℝ}
    (hχ : IsMassFraction χ) (b : β) (c : κ) : χ b c ∈ Set.Icc 0 1 :=
  IsPhaseSaturation.mem_Icc ⟨fun c' ↦ hχ.nonneg b c', hχ.sum_eq_one b⟩ c

/-- Mass of fluid component `c` per unit bulk rock volume, given porosity `ϕ`, phase saturations
`S`, phase densities `ρ`, and component mass fractions `χ`. -/
def speciesBulkDensity {β κ : Type*} [Fintype β]
    (ϕ : ℝ) (S ρ : β → ℝ) (χ : β → κ → ℝ) (c : κ) : ℝ :=
  ϕ * ∑ b, S b * ρ b * χ b c

theorem speciesBulkDensity_def {β κ : Type*} [Fintype β]
    (ϕ : ℝ) (S ρ : β → ℝ) (χ : β → κ → ℝ) (c : κ) :
    speciesBulkDensity ϕ S ρ χ c = ϕ * ∑ b, S b * ρ b * χ b c := rfl

@[simp, grind =] theorem speciesBulkDensity_zero_porosity {β κ : Type*} [Fintype β]
    (S ρ : β → ℝ) (χ : β → κ → ℝ) (c : κ) : speciesBulkDensity 0 S ρ χ c = 0 := by
  rw [speciesBulkDensity_def, zero_mul]

/-- Additivity of `speciesBulkDensity` in the rock porosity `ϕ`. -/
theorem speciesBulkDensity_add_porosity {β κ : Type*} [Fintype β]
    (ϕ₁ ϕ₂ : ℝ) (S ρ : β → ℝ) (χ : β → κ → ℝ) (c : κ) :
    speciesBulkDensity (ϕ₁ + ϕ₂) S ρ χ c =
      speciesBulkDensity ϕ₁ S ρ χ c + speciesBulkDensity ϕ₂ S ρ χ c := by
  rw [speciesBulkDensity_def, speciesBulkDensity_def, speciesBulkDensity_def, add_mul]

/-- Homogeneity of `speciesBulkDensity` in the rock porosity `ϕ`. -/
theorem speciesBulkDensity_mul_porosity {β κ : Type*} [Fintype β]
    (a ϕ : ℝ) (S ρ : β → ℝ) (χ : β → κ → ℝ) (c : κ) :
    speciesBulkDensity (a * ϕ) S ρ χ c = a * speciesBulkDensity ϕ S ρ χ c := by
  rw [speciesBulkDensity_def, speciesBulkDensity_def, mul_assoc]

/-- Nonnegativity of `speciesBulkDensity` under nonnegative porosity, saturations, phase densities,
and mass fractions. -/
theorem speciesBulkDensity_nonneg {β κ : Type*} [Fintype β]
    {ϕ : ℝ} {S ρ : β → ℝ} {χ : β → κ → ℝ}
    (hϕ : 0 ≤ ϕ) (hS : ∀ b, 0 ≤ S b) (hρ : ∀ b, 0 ≤ ρ b) (hχ : ∀ b c, 0 ≤ χ b c) (c : κ) :
    0 ≤ speciesBulkDensity ϕ S ρ χ c := by
  rw [speciesBulkDensity_def]
  exact mul_nonneg hϕ (Finset.sum_nonneg fun b _ ↦
    mul_nonneg (mul_nonneg (hS b) (hρ b)) (hχ b c))

/-- Summing `speciesBulkDensity` over all fluid components `κ` eliminates the mass fractions and
recovers the total fluid mass per unit bulk rock volume `ϕ * ∑ b, S b * ρ b`. -/
theorem sum_speciesBulkDensity {β κ : Type*} [Fintype β] [Fintype κ]
    (ϕ : ℝ) (S ρ : β → ℝ) {χ : β → κ → ℝ} (hχ : IsMassFraction χ) :
    ∑ c, speciesBulkDensity ϕ S ρ χ c = ϕ * ∑ b, S b * ρ b := by
  simp_rw [speciesBulkDensity_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.mul_sum, hχ.sum_eq_one b, mul_one]

/-- Mass flux vector of fluid component `c` summed across all fluid phases `β`. -/
def speciesFlux {β κ : Type*} [Fintype β] {d : ℕ}
    (χ : β → κ → ℝ) (F : β → EuclideanSpace ℝ (Fin d)) (c : κ) : EuclideanSpace ℝ (Fin d) :=
  ∑ b, χ b c • F b

theorem speciesFlux_def {β κ : Type*} [Fintype β] {d : ℕ}
    (χ : β → κ → ℝ) (F : β → EuclideanSpace ℝ (Fin d)) (c : κ) :
    speciesFlux χ F c = ∑ b, χ b c • F b := rfl

@[simp, grind =] theorem speciesFlux_apply {β κ : Type*} [Fintype β] {d : ℕ}
    (χ : β → κ → ℝ) (F : β → EuclideanSpace ℝ (Fin d)) (c : κ) (i : Fin d) :
    speciesFlux χ F c i = ∑ b, χ b c * F b i := by
  rw [speciesFlux_def]
  exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun b ↦ χ b c • F b) Finset.univ

@[simp, grind =] theorem speciesFlux_zero_right {β κ : Type*} [Fintype β] {d : ℕ}
    (χ : β → κ → ℝ) (c : κ) : speciesFlux χ (0 : β → EuclideanSpace ℝ (Fin d)) c = 0 := by
  simp [speciesFlux_def]

/-- Summing `speciesFlux` over all fluid components `κ` recovers the total phase mass flux
`∑ b, F b`. -/
theorem sum_speciesFlux {β κ : Type*} [Fintype β] [Fintype κ] {d : ℕ}
    {χ : β → κ → ℝ} (hχ : IsMassFraction χ) (F : β → EuclideanSpace ℝ (Fin d)) :
    ∑ c, speciesFlux χ F c = ∑ b, F b := by
  simp_rw [speciesFlux_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul, hχ.sum_eq_one b, one_smul]

end SaturationAndMassFraction

/-! ### 2. Multiphase Darcy's Law, Anisotropic Permeability, and Continuum Mass Balance -/

section DarcyAndMassBalance

private lemma inner_toEuclideanLin_self_eq_dotProduct {d : ℕ}
    (k : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ⟪k.toEuclideanLin w, w⟫_ℝ = w.ofLp ⬝ᵥ k *ᵥ w.ofLp := by
  rw [real_inner_comm]
  change ∑ i : Fin d, (k.mulVec w.ofLp) i * w.ofLp i = _
  rw [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_self_nonneg_of_posSemidef {d : ℕ}
    {k : Matrix (Fin d) (Fin d) ℝ} (hk : k.PosSemidef) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪k.toEuclideanLin w, w⟫_ℝ := by
  rw [inner_toEuclideanLin_self_eq_dotProduct]
  simpa only [star_trivial] using hk.dotProduct_mulVec_nonneg w.ofLp

private lemma inner_toEuclideanLin_self_pos_of_posDef {d : ℕ}
    {k : Matrix (Fin d) (Fin d) ℝ} (hk : k.PosDef)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) : 0 < ⟪k.toEuclideanLin w, w⟫_ℝ := by
  rw [inner_toEuclideanLin_self_eq_dotProduct]
  simpa only [star_trivial] using hk.dotProduct_mulVec_pos fun h ↦ hw (WithLp.ofLp_injective 2 h)

private lemma toEuclideanLin_eq_zero_iff_of_posDef {d : ℕ}
    {k : Matrix (Fin d) (Fin d) ℝ} (hk : k.PosDef) (w : EuclideanSpace ℝ (Fin d)) :
    k.toEuclideanLin w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hw ↦ by rw [hw, map_zero]⟩
  by_contra hw
  have hpos := inner_toEuclideanLin_self_pos_of_posDef hk hw
  rw [h0, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Multiphase Darcy volumetric velocity `-(kr / μ) • k (gradP - ρ • g)` for a fluid phase with
intrinsic permeability tensor `k`, relative permeability `kr`, dynamic viscosity `μ`, phase
pressure gradient `gradP`, phase density `ρ`, and gravitational acceleration vector `g`. -/
noncomputable def darcyPhaseVelocity {d : ℕ}
    (k : Matrix (Fin d) (Fin d) ℝ) (kr μ : ℝ)
    (gradP : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(kr / μ) • Matrix.toEuclideanLin k (gradP - ρ • g)

theorem darcyPhaseVelocity_def {d : ℕ}
    (k : Matrix (Fin d) (Fin d) ℝ) (kr μ : ℝ)
    (gradP : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    darcyPhaseVelocity k kr μ gradP ρ g =
      -(kr / μ) • Matrix.toEuclideanLin k (gradP - ρ • g) := rfl

@[simp, grind =] theorem darcyPhaseVelocity_zero_kr {d : ℕ}
    (k : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) (gradP : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (g : EuclideanSpace ℝ (Fin d)) : darcyPhaseVelocity k 0 μ gradP ρ g = 0 := by
  simp [darcyPhaseVelocity_def]
@[simp, grind =] theorem darcyPhaseVelocity_hydrostatic {d : ℕ}
    (k : Matrix (Fin d) (Fin d) ℝ) (kr μ ρ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    darcyPhaseVelocity k kr μ (ρ • g) ρ g = 0 := by simp [darcyPhaseVelocity_def]

/-- Multiphase Darcy mass flux `ρ • darcyPhaseVelocity k kr μ gradP ρ g` of a fluid phase. -/
noncomputable def darcyPhaseFlux {d : ℕ}
    (ρ : ℝ) (k : Matrix (Fin d) (Fin d) ℝ) (kr μ : ℝ)
    (gradP g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ρ • darcyPhaseVelocity k kr μ gradP ρ g
theorem darcyPhaseFlux_def {d : ℕ}
    (ρ : ℝ) (k : Matrix (Fin d) (Fin d) ℝ) (kr μ : ℝ) (gradP g : EuclideanSpace ℝ (Fin d)) :
    darcyPhaseFlux ρ k kr μ gradP g = ρ • darcyPhaseVelocity k kr μ gradP ρ g := rfl

/-- Expanded scalar-tensor form of `darcyPhaseFlux`. -/
theorem darcyPhaseFlux_eq_neg_smul {d : ℕ}
    (ρ : ℝ) (k : Matrix (Fin d) (Fin d) ℝ) (kr μ : ℝ) (gradP g : EuclideanSpace ℝ (Fin d)) :
    darcyPhaseFlux ρ k kr μ gradP g =
      -(ρ * (kr / μ)) • Matrix.toEuclideanLin k (gradP - ρ • g) := by
  rw [darcyPhaseFlux_def, darcyPhaseVelocity_def, smul_smul, mul_neg]

@[simp, grind =] theorem darcyPhaseFlux_zero_density {d : ℕ}
    (k : Matrix (Fin d) (Fin d) ℝ) (kr μ : ℝ) (gradP g : EuclideanSpace ℝ (Fin d)) :
    darcyPhaseFlux 0 k kr μ gradP g = 0 := by simp [darcyPhaseFlux_def]
@[simp, grind =] theorem darcyPhaseFlux_zero_kr {d : ℕ}
    (ρ : ℝ) (k : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) (gradP g : EuclideanSpace ℝ (Fin d)) :
    darcyPhaseFlux ρ k 0 μ gradP g = 0 := by simp [darcyPhaseFlux_def]
@[simp, grind =] theorem darcyPhaseFlux_hydrostatic {d : ℕ}
    (ρ : ℝ) (k : Matrix (Fin d) (Fin d) ℝ) (kr μ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    darcyPhaseFlux ρ k kr μ (ρ • g) g = 0 := by simp [darcyPhaseFlux_def]

/-- Hydrostatic equilibrium characterization for `darcyPhaseVelocity`: when `k` is positive
definite, `kr ≠ 0`, and `0 < μ`, the phase velocity vanishes if and only if `gradP = ρ • g`. -/
theorem darcyPhaseVelocity_eq_zero_iff {d : ℕ}
    {k : Matrix (Fin d) (Fin d) ℝ} {kr μ ρ : ℝ} {gradP g : EuclideanSpace ℝ (Fin d)}
    (hk : k.PosDef) (hkr : kr ≠ 0) (hμ : 0 < μ) :
    darcyPhaseVelocity k kr μ gradP ρ g = 0 ↔ gradP = ρ • g := by
  have hcoef : -(kr / μ) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hkr hμ.ne')
  rw [darcyPhaseVelocity_def, smul_eq_zero_iff_right hcoef,
    toEuclideanLin_eq_zero_iff_of_posDef hk, sub_eq_zero]

/-- Hydrostatic equilibrium characterization for `darcyPhaseFlux`: when `k` is positive definite,
`ρ ≠ 0`, `kr ≠ 0`, and `0 < μ`, the phase mass flux vanishes if and only if `gradP = ρ • g`. -/
theorem darcyPhaseFlux_eq_zero_iff {d : ℕ}
    {k : Matrix (Fin d) (Fin d) ℝ} {ρ kr μ : ℝ} {gradP g : EuclideanSpace ℝ (Fin d)}
    (hk : k.PosDef) (hρ : ρ ≠ 0) (hkr : kr ≠ 0) (hμ : 0 < μ) :
    darcyPhaseFlux ρ k kr μ gradP g = 0 ↔ gradP = ρ • g := by
  rw [darcyPhaseFlux_def, smul_eq_zero_iff_right hρ, darcyPhaseVelocity_eq_zero_iff hk hkr hμ]

/-- Darcy hydraulic dissipation inequality: for positive-semidefinite permeability `k`, `0 ≤ kr`,
and `0 < μ`, the phase velocity is obtuse to the driving force `gradP - ρ • g`. -/
theorem inner_darcyPhaseVelocity_drivingForce_nonpos {d : ℕ}
    {k : Matrix (Fin d) (Fin d) ℝ} {kr μ ρ : ℝ} {gradP g : EuclideanSpace ℝ (Fin d)}
    (hk : k.PosSemidef) (hkr : 0 ≤ kr) (hμ : 0 < μ) :
    ⟪darcyPhaseVelocity k kr μ gradP ρ g, gradP - ρ • g⟫_ℝ ≤ 0 := by
  rw [darcyPhaseVelocity_def, real_inner_smul_left]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hkr hμ.le))
    (inner_toEuclideanLin_self_nonneg_of_posSemidef hk (gradP - ρ • g))

/-- Strict Darcy hydraulic dissipation inequality: for positive-definite permeability `k`,
`0 < kr`, `0 < μ`, and non-hydrostatic driving force `gradP ≠ ρ • g`, the inner product of the
Darcy velocity with `gradP - ρ • g` is strictly negative. -/
theorem inner_darcyPhaseVelocity_drivingForce_neg {d : ℕ}
    {k : Matrix (Fin d) (Fin d) ℝ} {kr μ ρ : ℝ} {gradP g : EuclideanSpace ℝ (Fin d)}
    (hk : k.PosDef) (hkr : 0 < kr) (hμ : 0 < μ) (hne : gradP ≠ ρ • g) :
    ⟪darcyPhaseVelocity k kr μ gradP ρ g, gradP - ρ • g⟫_ℝ < 0 := by
  rw [darcyPhaseVelocity_def, real_inner_smul_left]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hkr hμ))
    (inner_toEuclideanLin_self_pos_of_posDef hk (sub_ne_zero.mpr hne))

/-- Anisotropic 3D diagonal permeability tensor `diag(kh, kh, kv)` with horizontal permeability
`kh` along axes `0, 1` and vertical permeability `kv` along axis `2`. -/
def anisotropicPerm3D (kh kv : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![kh, kh, kv]

theorem anisotropicPerm3D_def (kh kv : ℝ) :
    anisotropicPerm3D kh kv = Matrix.diagonal ![kh, kh, kv] := rfl

@[simp, grind =] theorem anisotropicPerm3D_zero_zero (kh kv : ℝ) :
    anisotropicPerm3D kh kv 0 0 = kh := rfl
@[simp, grind =] theorem anisotropicPerm3D_one_one (kh kv : ℝ) :
    anisotropicPerm3D kh kv 1 1 = kh := rfl
@[simp, grind =] theorem anisotropicPerm3D_two_two (kh kv : ℝ) :
    anisotropicPerm3D kh kv 2 2 = kv := rfl

/-- Symmetry of the 3D anisotropic diagonal permeability tensor. -/
theorem isSymm_anisotropicPerm3D (kh kv : ℝ) : (anisotropicPerm3D kh kv).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Positive semidefiniteness of `anisotropicPerm3D kh kv` when `0 ≤ kh` and `0 ≤ kv`. -/
theorem posSemidef_anisotropicPerm3D {kh kv : ℝ} (hkh : 0 ≤ kh) (hkv : 0 ≤ kv) :
    (anisotropicPerm3D kh kv).PosSemidef := by
  rw [anisotropicPerm3D_def, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ,
    Fin.forall_fin_two]
  exact ⟨hkh, hkh, hkv⟩

/-- Exact positive-definiteness characterization of `anisotropicPerm3D kh kv`. -/
@[simp, grind =]
theorem posDef_anisotropicPerm3D_iff {kh kv : ℝ} :
    (anisotropicPerm3D kh kv).PosDef ↔ 0 < kh ∧ 0 < kv := by
  rw [anisotropicPerm3D_def, Matrix.posDef_diagonal_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

/-- Positive definiteness of `anisotropicPerm3D kh kv` for `0 < kh` and `0 < kv`. -/
theorem posDef_anisotropicPerm3D {kh kv : ℝ} (hkh : 0 < kh) (hkv : 0 < kv) :
    (anisotropicPerm3D kh kv).PosDef :=
  posDef_anisotropicPerm3D_iff.mpr ⟨hkh, hkv⟩

/-- Characteristic Rotliegend UGS reservoir permeability tensor (`kh = 600` mD, `kv = 300` mD). -/
def rotliegendPerm3D : Matrix (Fin 3) (Fin 3) ℝ := anisotropicPerm3D 600 300

theorem rotliegendPerm3D_def : rotliegendPerm3D = anisotropicPerm3D 600 300 := rfl

/-- The Rotliegend reservoir permeability tensor `anisotropicPerm3D 600 300` is positive
definite. -/
theorem posDef_rotliegendPerm3D : rotliegendPerm3D.PosDef := by
  rw [rotliegendPerm3D_def]; exact posDef_anisotropicPerm3D (by norm_num) (by norm_num)

/-- Continuum Euclidean spatial gradient `∇p(x)` of a scalar field
`p : EuclideanSpace ℝ (Fin d) → ℝ`, identified with `fderiv ℝ p x` via the Euclidean Riesz map. -/
noncomputable def spatialGrad {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ p x)

theorem spatialGrad_def {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad p x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ p x) := rfl

/-- Riesz representation identity pairing `spatialGrad p x` with any direction `v`. -/
@[simp, grind =] theorem inner_spatialGrad {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪spatialGrad p x, v⟫_ℝ = fderiv ℝ p x v := InnerProductSpace.toDual_symm_apply

/-- Coordinate evaluation of `spatialGrad` along the standard orthonormal basis. -/
@[simp, grind =] theorem spatialGrad_apply {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spatialGrad p x i = fderiv ℝ p x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [← inner_spatialGrad p x (EuclideanSpace.single i (1 : ℝ)), PiLp.inner_apply,
    Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hji; simp [EuclideanSpace.single, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp] theorem spatialGrad_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun _ ↦ c) x = 0 := by
  rw [spatialGrad_def, (hasFDerivAt_const c x).fderiv, map_zero]

/-- The spatial gradient of an affine scalar field `y ↦ p₀ + ⟪a, y⟫` is identically `a`. -/
@[simp] theorem spatialGrad_affine {d : ℕ} (p₀ : ℝ) (a x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun y ↦ p₀ + ⟪a, y⟫_ℝ) x = a := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪a, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) a) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) a).hasFDerivAt
  have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ p₀ + ⟪a, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) a) x := by
    simpa only [zero_add] using (hasFDerivAt_const p₀ x).fun_add hlin
  rw [spatialGrad_def, haff.fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- Additivity of `spatialGrad` for scalar fields differentiable at `x`. -/
theorem spatialGrad_add {d : ℕ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp₁ : DifferentiableAt ℝ p₁ x) (hp₂ : DifferentiableAt ℝ p₂ x) :
    spatialGrad (fun y ↦ p₁ y + p₂ y) x = spatialGrad p₁ x + spatialGrad p₂ x := by
  rw [spatialGrad_def, spatialGrad_def, spatialGrad_def,
    (hp₁.hasFDerivAt.fun_add hp₂.hasFDerivAt).fderiv, map_add]

/-- Pointwise continuum species mass conservation at `(x, t)` for component bulk density `ρc`,
flux field `Fc`, and volumetric source `qs`. -/
def IsSpeciesMassBalanceAt {d : ℕ}
    (ρc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Fc : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (qs : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (ρc x) t ∧ DifferentiableAt ℝ (fun y ↦ Fc y t) x ∧
    deriv (ρc x) t + Elasticity.vectorDiv (fun y ↦ Fc y t) x = qs x t
theorem isSpeciesMassBalanceAt_def {d : ℕ}
    (ρc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Fc : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (qs : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsSpeciesMassBalanceAt ρc Fc qs x t =
      (DifferentiableAt ℝ (ρc x) t ∧ DifferentiableAt ℝ (fun y ↦ Fc y t) x ∧
        deriv (ρc x) t + Elasticity.vectorDiv (fun y ↦ Fc y t) x = qs x t) := rfl
@[simp, grind =] theorem isSpeciesMassBalanceAt_iff {d : ℕ}
    {ρc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Fc : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {qs : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    IsSpeciesMassBalanceAt ρc Fc qs x t ↔
      DifferentiableAt ℝ (ρc x) t ∧ DifferentiableAt ℝ (fun y ↦ Fc y t) x ∧
        deriv (ρc x) t + Elasticity.vectorDiv (fun y ↦ Fc y t) x = qs x t := Iff.rfl

/-- Continuum species mass conservation `∂_t ρ^κ + ∇ · F^κ = q_s^κ` across space-time. -/
def IsSpeciesMassBalance {d : ℕ}
    (ρc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Fc : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (qs : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ x t, IsSpeciesMassBalanceAt ρc Fc qs x t
theorem isSpeciesMassBalance_def {d : ℕ}
    (ρc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Fc : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (qs : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsSpeciesMassBalance ρc Fc qs = ∀ x t, IsSpeciesMassBalanceAt ρc Fc qs x t := rfl
@[simp, grind =] theorem isSpeciesMassBalance_iff {d : ℕ}
    {ρc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Fc : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {qs : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsSpeciesMassBalance ρc Fc qs ↔
      ∀ x t, DifferentiableAt ℝ (ρc x) t ∧ DifferentiableAt ℝ (fun y ↦ Fc y t) x ∧
        deriv (ρc x) t + Elasticity.vectorDiv (fun y ↦ Fc y t) x = qs x t := Iff.rfl

private lemma vectorDiv_sum_eq {κ : Type*} [Fintype κ] {d : ℕ}
    {v : κ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ∀ c, DifferentiableAt ℝ (v c) x) :
    Elasticity.vectorDiv (fun y ↦ ∑ c, v c y) x = ∑ c, Elasticity.vectorDiv (v c) x := by
  have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ c, v c y) x :=
    DifferentiableAt.fun_sum fun c _ ↦ hv c
  rw [Elasticity.vectorDiv_eq_sum_fderiv hsum_diff]
  have hcoord : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ (∑ c, v c y) i) x (EuclideanSpace.single i (1 : ℝ)) =
        ∑ c, fderiv ℝ (fun y ↦ v c y i) x (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have hfun : (fun y ↦ (∑ c, v c y) i) = fun y ↦ ∑ c, v c y i :=
      funext fun y ↦ map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun c ↦ v c y) Finset.univ
    rw [hfun]
    have hfderiv : HasFDerivAt (fun y ↦ ∑ c, v c y i)
        (∑ c, fderiv ℝ (fun y ↦ v c y i) x) x :=
      HasFDerivAt.fun_sum fun c _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          (hv c).hasFDerivAt).differentiableAt).hasFDerivAt
    rw [hfderiv.fderiv, sum_apply]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ (Elasticity.vectorDiv_eq_sum_fderiv (hv c)).symm

/-- Pointwise summation of species mass conservation across all fluid components `c : κ`. -/
theorem isSpeciesMassBalanceAt_sum {κ : Type*} [Fintype κ] {d : ℕ}
    {ρs : κ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Fs : κ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {qs : κ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : ∀ c, IsSpeciesMassBalanceAt (ρs c) (Fs c) (qs c) x t) :
    IsSpeciesMassBalanceAt
      (fun y τ ↦ ∑ c, ρs c y τ) (fun y τ ↦ ∑ c, Fs c y τ) (fun y τ ↦ ∑ c, qs c y τ) x t := by
  have hderiv : HasDerivAt (fun τ ↦ ∑ c, ρs c x τ) (∑ c, deriv (ρs c x) t) t :=
    HasDerivAt.fun_sum fun c _ ↦ (h c).1.hasDerivAt
  refine ⟨hderiv.differentiableAt, DifferentiableAt.fun_sum fun c _ ↦ (h c).2.1, ?_⟩
  rw [hderiv.deriv, vectorDiv_sum_eq (fun c ↦ (h c).2.1), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ (h c).2.2

/-- Global summation of species mass conservation: if every component `c : κ` satisfies
`IsSpeciesMassBalance`, then the total fluid bulk density `∑ c, ρs c x t` and total fluid flux
`∑ c, Fs c x t` satisfy `IsSpeciesMassBalance` with total source `∑ c, qs c x t`. -/
theorem isSpeciesMassBalance_sum {κ : Type*} [Fintype κ] {d : ℕ}
    {ρs : κ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Fs : κ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {qs : κ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (h : ∀ c, IsSpeciesMassBalance (ρs c) (Fs c) (qs c)) :
    IsSpeciesMassBalance
      (fun x t ↦ ∑ c, ρs c x t) (fun x t ↦ ∑ c, Fs c x t) (fun x t ↦ ∑ c, qs c x t) :=
  fun x t ↦ isSpeciesMassBalanceAt_sum fun c ↦ h c x t

end DarcyAndMassBalance

/-! ### 3. Averaged Fluid Pressure, Poroelastic Porosity, and Oedometric Uncoupling -/

section PoroelasticOedometric

/-- Saturation-averaged fluid pore pressure `∑ b, S b * p b` across fluid phases `β`. -/
def avgFluidPressure {β : Type*} [Fintype β] (S p : β → ℝ) : ℝ := ∑ b, S b * p b
theorem avgFluidPressure_def {β : Type*} [Fintype β] (S p : β → ℝ) :
    avgFluidPressure S p = ∑ b, S b * p b := rfl
@[simp, grind =] theorem avgFluidPressure_zero_right {β : Type*} [Fintype β] (S : β → ℝ) :
    avgFluidPressure S 0 = 0 := by simp [avgFluidPressure_def]

/-- Constant-pressure reproduction: when `S` satisfies `IsPhaseSaturation` and every phase has
pressure `p₀`, the saturation-averaged fluid pressure equals `p₀`. -/
theorem avgFluidPressure_const {β : Type*} [Fintype β]
    {S p : β → ℝ} {p₀ : ℝ} (hS : IsPhaseSaturation S) (hp : ∀ b, p b = p₀) :
    avgFluidPressure S p = p₀ := by
  rw [avgFluidPressure_def]
  have hcongr : ∑ b, S b * p b = ∑ b, S b * p₀ := Finset.sum_congr rfl fun b _ ↦ by rw [hp b]
  rw [hcongr, ← Finset.sum_mul, hS.sum_eq_one, one_mul]

/-- Interval enclosure for `avgFluidPressure`: if `S` satisfies `IsPhaseSaturation` and all phase
pressures lie in `[pMin, pMax]`, then `avgFluidPressure S p ∈ [pMin, pMax]`. -/
theorem avgFluidPressure_mem_Icc {β : Type*} [Fintype β]
    {S p : β → ℝ} {pMin pMax : ℝ}
    (hS : IsPhaseSaturation S) (hp : ∀ b, pMin ≤ p b ∧ p b ≤ pMax) :
    avgFluidPressure S p ∈ Set.Icc pMin pMax := by
  rw [avgFluidPressure_def, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · calc pMin = (∑ b, S b) * pMin := by rw [hS.sum_eq_one, one_mul]
      _ = ∑ b, S b * pMin := Finset.sum_mul _ _ _
      _ ≤ ∑ b, S b * p b := Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (hp b).1 (hS.nonneg b)
  · calc ∑ b, S b * p b ≤ ∑ b, S b * pMax := Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (hp b).2 (hS.nonneg b)
      _ = (∑ b, S b) * pMax := (Finset.sum_mul _ _ _).symm
      _ = pMax := by rw [hS.sum_eq_one, one_mul]

/-- Poroelastic rock porosity update `ϕ0 + α εv + ((α - ϕ0)(1 - α) / Kd)(p - p0)` in terms of
reference porosity `ϕ0`, Biot coefficient `α`, drained bulk modulus `Kd`, reference fluid pressure
`p0`, volumetric strain `εv`, and averaged pore pressure `p`. -/
noncomputable def poroelasticPorosity (ϕ0 α Kd p0 εv p : ℝ) : ℝ :=
  ϕ0 + α * εv + ((α - ϕ0) * (1 - α) / Kd) * (p - p0)
theorem poroelasticPorosity_def (ϕ0 α Kd p0 εv p : ℝ) :
    poroelasticPorosity ϕ0 α Kd p0 εv p =
      ϕ0 + α * εv + ((α - ϕ0) * (1 - α) / Kd) * (p - p0) := rfl

/-- Reference-state recovery `poroelasticPorosity ϕ0 α Kd p0 0 p0 = ϕ0`. -/
@[simp, grind =] theorem poroelasticPorosity_ref (ϕ0 α Kd p0 : ℝ) :
    poroelasticPorosity ϕ0 α Kd p0 0 p0 = ϕ0 := by rw [poroelasticPorosity_def]; ring

/-- Incompressible-grain Biot specialization (`α = 1`): `poroelasticPorosity` reduces to
`ϕ0 + εv`. -/
@[simp, grind =] theorem poroelasticPorosity_biot_one (ϕ0 Kd p0 εv p : ℝ) :
    poroelasticPorosity ϕ0 1 Kd p0 εv p = ϕ0 + εv := by rw [poroelasticPorosity_def]; ring

/-- Monotonicity of `poroelasticPorosity` in pore pressure `p` under `ϕ0 ≤ α ≤ 1` and `0 < Kd`. -/
theorem poroelasticPorosity_mono_pressure {ϕ0 α Kd p0 εv p₁ p₂ : ℝ}
    (hϕα : ϕ0 ≤ α) (hα1 : α ≤ 1) (hKd : 0 < Kd) (hp : p₁ ≤ p₂) :
    poroelasticPorosity ϕ0 α Kd p0 εv p₁ ≤ poroelasticPorosity ϕ0 α Kd p0 εv p₂ := by
  rw [poroelasticPorosity_def, poroelasticPorosity_def]
  have hcoef : 0 ≤ (α - ϕ0) * (1 - α) / Kd :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hϕα) (sub_nonneg.mpr hα1)) hKd.le
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hp p0) hcoef]

/-- Terzaghi–Biot vertical stress rate under constant total vertical stress: if total vertical
stress satisfies `σHatZ τ = σZ τ - α * p τ`, `HasDerivAt σHatZ 0 t`, and `HasDerivAt p dp t`, then
the effective vertical stress `σZ` has time derivative `α * dp` at `t`. -/
theorem hasDerivAt_effectiveVerticalStress_of_terzaghi
    {σHatZ σZ p : ℝ → ℝ} {α dp t : ℝ}
    (hTerz : ∀ τ, σHatZ τ = σZ τ - α * p τ) (hσHat : HasDerivAt σHatZ 0 t)
    (hp : HasDerivAt p dp t) : HasDerivAt σZ (α * dp) t := by
  have heq : σZ = fun τ ↦ σHatZ τ + α * p τ := funext fun τ ↦ by linarith [hTerz τ]
  rw [heq]
  simpa only [zero_add] using hσHat.fun_add (hp.const_mul α)

/-- Oedometric volumetric strain rate: under lateral confinement (`εX = 0`, `εY = 0`), volumetric
strain `εv τ = tr(diag(εX τ, εY τ, εZ τ))`, and uniaxial vertical strain rate
`HasDerivAt εZ (Cm * (α * dp)) t`, `εv` satisfies `HasDerivAt εv (Cm * α * dp) t`. -/
theorem hasDerivAt_oedometricVolStrain
    {εX εY εZ εv : ℝ → ℝ} {Cm α dp t : ℝ}
    (hεX : ∀ τ, εX τ = 0) (hεY : ∀ τ, εY τ = 0)
    (hεv : ∀ τ, εv τ = (Matrix.diagonal ![εX τ, εY τ, εZ τ]).trace)
    (hεZ : HasDerivAt εZ (Cm * (α * dp)) t) : HasDerivAt εv (Cm * α * dp) t := by
  have heq : εv = εZ := funext fun τ ↦ by
    rw [hεv τ, Matrix.trace_diagonal, Fin.sum_univ_three]; simp [hεX τ, hεY τ]
  rwa [heq, mul_assoc]

/-- End-to-end oedometric uncoupling from Terzaghi's vertical stress principle, constant total
vertical stress, lateral strain confinement, and vertical uniaxial compressibility
`εZ τ = εZ0 + Cm * (σZ τ - σZ0)`. -/
theorem hasDerivAt_oedometricVolStrain_of_terzaghi
    {σHatZ σZ p εX εY εZ εv : ℝ → ℝ} {α Cm εZ0 σZ0 dp t : ℝ}
    (hTerz : ∀ τ, σHatZ τ = σZ τ - α * p τ) (hσHat : HasDerivAt σHatZ 0 t)
    (hUniax : ∀ τ, εZ τ = εZ0 + Cm * (σZ τ - σZ0))
    (hεX : ∀ τ, εX τ = 0) (hεY : ∀ τ, εY τ = 0)
    (hεv : ∀ τ, εv τ = (Matrix.diagonal ![εX τ, εY τ, εZ τ]).trace)
    (hp : HasDerivAt p dp t) : HasDerivAt εv (Cm * α * dp) t := by
  have hσZ := hasDerivAt_effectiveVerticalStress_of_terzaghi hTerz hσHat hp
  have hεZ : HasDerivAt εZ (Cm * (α * dp)) t := by
    rw [show εZ = fun τ ↦ εZ0 + Cm * (σZ τ - σZ0) from funext hUniax]
    simpa only [zero_add] using (hasDerivAt_const t εZ0).fun_add ((hσZ.sub_const σZ0).const_mul Cm)
  exact hasDerivAt_oedometricVolStrain hεX hεY hεv hεZ

/-- Oedometric poroelastic porosity storage coefficient `α² Cm + (α - ϕ0)(1 - α) / Kd`. -/
noncomputable def oedometricStorageCoeff (ϕ0 α Kd Cm : ℝ) : ℝ :=
  α ^ 2 * Cm + (α - ϕ0) * (1 - α) / Kd

theorem oedometricStorageCoeff_def (ϕ0 α Kd Cm : ℝ) :
    oedometricStorageCoeff ϕ0 α Kd Cm = α ^ 2 * Cm + (α - ϕ0) * (1 - α) / Kd := rfl

/-- Single-fraction representation of `oedometricStorageCoeff` for `0 < Kd`. -/
theorem oedometricStorageCoeff_eq_div {ϕ0 α Kd Cm : ℝ} (hKd : 0 < Kd) :
    oedometricStorageCoeff ϕ0 α Kd Cm =
      (Kd * α ^ 2 * Cm + (α - ϕ0) * (1 - α)) / Kd := by
  rw [oedometricStorageCoeff_def, add_div, mul_assoc, mul_div_cancel_left₀ _ hKd.ne']

/-- For incompressible solid grains (`α = 1`), `oedometricStorageCoeff` reduces to `Cm`. -/
@[simp, grind =]
theorem oedometricStorageCoeff_biot_one (ϕ0 Kd Cm : ℝ) :
    oedometricStorageCoeff ϕ0 1 Kd Cm = Cm := by rw [oedometricStorageCoeff_def]; ring

/-- Nonnegativity of `oedometricStorageCoeff` when `ϕ0 ≤ α ≤ 1`, `0 ≤ Cm`, and `0 < Kd`. -/
theorem oedometricStorageCoeff_nonneg {ϕ0 α Kd Cm : ℝ}
    (hϕα : ϕ0 ≤ α) (hα1 : α ≤ 1) (hCm : 0 ≤ Cm) (hKd : 0 < Kd) :
    0 ≤ oedometricStorageCoeff ϕ0 α Kd Cm := by
  rw [oedometricStorageCoeff_def]
  exact add_nonneg (mul_nonneg (sq_nonneg α) hCm)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hϕα) (sub_nonneg.mpr hα1)) hKd.le)

/-- Strict positivity of `oedometricStorageCoeff` when `ϕ0 ≤ α ≤ 1`, `0 < α`, `0 < Cm`, and
`0 < Kd`. -/
theorem oedometricStorageCoeff_pos {ϕ0 α Kd Cm : ℝ}
    (hϕα : ϕ0 ≤ α) (hα1 : α ≤ 1) (hα0 : 0 < α) (hCm : 0 < Cm) (hKd : 0 < Kd) :
    0 < oedometricStorageCoeff ϕ0 α Kd Cm := by
  rw [oedometricStorageCoeff_def]
  exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hα0 2) hCm)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hϕα) (sub_nonneg.mpr hα1)) hKd.le)

/-- Oedometric porosity rate equation: combining `HasDerivAt εv (Cm * α * dp) t` and
`HasDerivAt p dp t` with `poroelasticPorosity` (`0 < Kd`) yields time derivative
`oedometricStorageCoeff ϕ0 α Kd Cm * dp`. -/
theorem hasDerivAt_poroelasticPorosity_oedometric
    {ϕ0 α Kd p0 Cm dp t : ℝ} {εv p : ℝ → ℝ}
    (hKd : 0 < Kd) (hεv : HasDerivAt εv (Cm * α * dp) t) (hp : HasDerivAt p dp t) :
    HasDerivAt (fun τ ↦ poroelasticPorosity ϕ0 α Kd p0 (εv τ) (p τ))
      (oedometricStorageCoeff ϕ0 α Kd Cm * dp) t := by
  have hterm1 : HasDerivAt (fun τ ↦ ϕ0 + α * εv τ) (α * (Cm * α * dp)) t := by
    simpa only [zero_add] using (hasDerivAt_const t ϕ0).fun_add (hεv.const_mul α)
  have hterm2 : HasDerivAt (fun τ ↦ ((α - ϕ0) * (1 - α) / Kd) * (p τ - p0))
      (((α - ϕ0) * (1 - α) / Kd) * dp) t :=
    (hp.sub_const p0).const_mul ((α - ϕ0) * (1 - α) / Kd)
  have hsum := hterm1.fun_add hterm2
  have hrate : α * (Cm * α * dp) + ((α - ϕ0) * (1 - α) / Kd) * dp =
      oedometricStorageCoeff ϕ0 α Kd Cm * dp := by
    rw [oedometricStorageCoeff_eq_div hKd]
    have hne : Kd ≠ 0 := hKd.ne'
    field_simp [hne]
  simpa only [poroelasticPorosity_def, hrate] using hsum

end PoroelasticOedometric

/-! ### 4. Finite-Volume Conservation, Zero-Thickness Fault Pressures, and 3D Witness -/

section FiniteVolumeAndFaultPressure

/-- Skew-symmetry of numerical inter-cell fluxes `flux e₁ e₂ = -flux e₂ e₁` across cell
interfaces in a finite-volume discretization. -/
def IsConservativeIntercellFlux {Cell : Type*} (flux : Cell → Cell → ℝ) : Prop :=
  ∀ e₁ e₂, flux e₁ e₂ = -flux e₂ e₁

theorem isConservativeIntercellFlux_def {Cell : Type*} (flux : Cell → Cell → ℝ) :
    IsConservativeIntercellFlux flux = ∀ e₁ e₂, flux e₁ e₂ = -flux e₂ e₁ := rfl

@[simp, grind =] theorem isConservativeIntercellFlux_iff {Cell : Type*} {flux : Cell → Cell → ℝ} :
    IsConservativeIntercellFlux flux ↔ ∀ e₁ e₂, flux e₁ e₂ = -flux e₂ e₁ := Iff.rfl

/-- Self-interface flux vanishes for any conservative inter-cell numerical flux. -/
theorem IsConservativeIntercellFlux.diag_eq_zero {Cell : Type*} {flux : Cell → Cell → ℝ}
    (hflux : IsConservativeIntercellFlux flux) (e : Cell) : flux e e = 0 := by
  linarith [hflux e e]

/-- Exact cancellation of total internal numerical fluxes summed over all pairs of cells in a
finite-volume mesh. -/
theorem sum_intercellFlux_eq_zero {Cell : Type*} [Fintype Cell]
    {flux : Cell → Cell → ℝ} (hflux : IsConservativeIntercellFlux flux) :
    ∑ e₁, ∑ e₂, flux e₁ e₂ = 0 := by
  have hneg : (∑ e₁, ∑ e₂, flux e₁ e₂) = -(∑ e₁, ∑ e₂, flux e₁ e₂) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e₂ _ ↦ hflux e₂ e₁
  linarith

/-- Elemental finite-volume mass conservation on a finite cell set `Cell` at instant `t`: every
cell mass `m e` is differentiable at `t` and satisfies `m_e'(t) + ∑_{e'} flux(e, e') = Q_e`. -/
def IsFiniteVolumeMassBalance {Cell : Type*} [Fintype Cell]
    (m : Cell → ℝ → ℝ) (flux : Cell → Cell → ℝ) (Q : Cell → ℝ) (t : ℝ) : Prop :=
  ∀ e, DifferentiableAt ℝ (m e) t ∧ deriv (m e) t + ∑ e', flux e e' = Q e

theorem isFiniteVolumeMassBalance_def {Cell : Type*} [Fintype Cell]
    (m : Cell → ℝ → ℝ) (flux : Cell → Cell → ℝ) (Q : Cell → ℝ) (t : ℝ) :
    IsFiniteVolumeMassBalance m flux Q t =
      ∀ e, DifferentiableAt ℝ (m e) t ∧ deriv (m e) t + ∑ e', flux e e' = Q e := rfl

@[simp, grind =] theorem isFiniteVolumeMassBalance_iff {Cell : Type*} [Fintype Cell]
    {m : Cell → ℝ → ℝ} {flux : Cell → Cell → ℝ} {Q : Cell → ℝ} {t : ℝ} :
    IsFiniteVolumeMassBalance m flux Q t ↔
      ∀ e, DifferentiableAt ℝ (m e) t ∧ deriv (m e) t + ∑ e', flux e e' = Q e := Iff.rfl

/-- Global finite-volume mass conservation (`HasDerivAt` form): elemental conservation together
with skew-symmetric inter-cell fluxes implies that the total mesh mass `∑ e, m e τ` evolves at
the exact external source rate `∑ e, Q e`. -/
theorem hasDerivAt_totalCellMass {Cell : Type*} [Fintype Cell]
    {m : Cell → ℝ → ℝ} {flux : Cell → Cell → ℝ} {Q : Cell → ℝ} {t : ℝ}
    (hflux : IsConservativeIntercellFlux flux) (hbal : IsFiniteVolumeMassBalance m flux Q t) :
    HasDerivAt (fun τ ↦ ∑ e, m e τ) (∑ e, Q e) t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ e, m e τ) (∑ e, deriv (m e) t) t :=
    HasDerivAt.fun_sum fun e _ ↦ (hbal e).1.hasDerivAt
  have hrate : ∑ e, deriv (m e) t = ∑ e, Q e := by
    have htot : ∑ e, (deriv (m e) t + ∑ e', flux e e') = ∑ e, Q e :=
      Finset.sum_congr rfl fun e _ ↦ (hbal e).2
    rw [Finset.sum_add_distrib, sum_intercellFlux_eq_zero hflux, add_zero] at htot
    exact htot
  rwa [hrate] at hsum

/-- Global finite-volume mass conservation (`deriv` form): the time derivative of total mesh mass
equals total external source `∑ e, Q e`. -/
theorem deriv_totalCellMass_eq_sum_source {Cell : Type*} [Fintype Cell]
    {m : Cell → ℝ → ℝ} {flux : Cell → Cell → ℝ} {Q : Cell → ℝ} {t : ℝ}
    (hflux : IsConservativeIntercellFlux flux) (hbal : IsFiniteVolumeMassBalance m flux Q t) :
    deriv (fun τ ↦ ∑ e, m e τ) t = ∑ e, Q e :=
  (hasDerivAt_totalCellMass hflux hbal).deriv

/-- Zero-thickness impermeable (sealing) fault pore-pressure variation `Δp_f = 0`. -/
def sealingFaultPressureVar : ℝ := 0
theorem sealingFaultPressureVar_def : sealingFaultPressureVar = 0 := rfl
@[simp, grind =] theorem sealingFaultPressureVar_eq_zero : sealingFaultPressureVar = 0 := rfl

/-- The sealing-fault pressure variation `0` lies inside the UGS operational perturbation range
`[-10, 0]` MPa. -/
theorem sealingFaultPressureVar_mem_Icc_ugs : sealingFaultPressureVar ∈ Set.Icc (-10) 0 := by
  rw [sealingFaultPressureVar_def, Set.mem_Icc]; norm_num

/-- Zero-thickness fully permeable (non-sealing) fault pore-pressure variation `(Δp1 + Δp2) / 2`
computed as the arithmetic mean of the adjacent side-cell pressure variations. -/
noncomputable def nonSealingFaultPressureVar (Δp1 Δp2 : ℝ) : ℝ := (Δp1 + Δp2) / 2
theorem nonSealingFaultPressureVar_def (Δp1 Δp2 : ℝ) :
    nonSealingFaultPressureVar Δp1 Δp2 = (Δp1 + Δp2) / 2 := rfl

/-- Symmetry of `nonSealingFaultPressureVar` under swapping the two side compartments. -/
theorem nonSealingFaultPressureVar_comm (Δp1 Δp2 : ℝ) :
    nonSealingFaultPressureVar Δp1 Δp2 = nonSealingFaultPressureVar Δp2 Δp1 := by
  rw [nonSealingFaultPressureVar_def, nonSealingFaultPressureVar_def, add_comm]

/-- Uniform compartment reproduction: when both side cells undergo the same pressure variation
`Δp`, the non-sealing fault experiences pressure variation `Δp`. -/
@[simp, grind =] theorem nonSealingFaultPressureVar_self (Δp : ℝ) :
    nonSealingFaultPressureVar Δp Δp = Δp := by rw [nonSealingFaultPressureVar_def]; ring

@[grind =] theorem nonSealingFaultPressureVar_zero_zero :
    nonSealingFaultPressureVar 0 0 = sealingFaultPressureVar := by
  rw [nonSealingFaultPressureVar_self, sealingFaultPressureVar_def]

/-- Order-sandwich bounds for `nonSealingFaultPressureVar` between `min Δp1 Δp2` and
`max Δp1 Δp2`. -/
theorem nonSealingFaultPressureVar_mem_Icc_min_max (Δp1 Δp2 : ℝ) :
    nonSealingFaultPressureVar Δp1 Δp2 ∈ Set.Icc (min Δp1 Δp2) (max Δp1 Δp2) := by
  rw [nonSealingFaultPressureVar_def, Set.mem_Icc]
  exact ⟨by linarith [min_le_left Δp1 Δp2, min_le_right Δp1 Δp2],
    by linarith [le_max_left Δp1 Δp2, le_max_right Δp1 Δp2]⟩

/-- General interval enclosure for `nonSealingFaultPressureVar` on `[pMin, pMax]`. -/
theorem nonSealingFaultPressureVar_mem_Icc {pMin pMax Δp1 Δp2 : ℝ}
    (h1 : Δp1 ∈ Set.Icc pMin pMax) (h2 : Δp2 ∈ Set.Icc pMin pMax) :
    nonSealingFaultPressureVar Δp1 Δp2 ∈ Set.Icc pMin pMax := by
  rw [nonSealingFaultPressureVar_def, Set.mem_Icc] at *
  constructor <;> linarith

/-- UGS production/injection cycle enclosure: whenever both adjacent reservoir compartments have
pore-pressure variations in `[-10, 0]` MPa, `nonSealingFaultPressureVar Δp1 Δp2` also lies in
`[-10, 0]` MPa. -/
theorem nonSealingFaultPressureVar_mem_Icc_ugs {Δp1 Δp2 : ℝ}
    (h1 : Δp1 ∈ Set.Icc (-10) 0) (h2 : Δp2 ∈ Set.Icc (-10) 0) :
    nonSealingFaultPressureVar Δp1 Δp2 ∈ Set.Icc (-10) 0 :=
  nonSealingFaultPressureVar_mem_Icc h1 h2

end FiniteVolumeAndFaultPressure

noncomputable section RotliegendWitnesses

private def rotSat : Fin 2 → ℝ := twoPhaseSaturation (2 / 5)
private def rotDens : Fin 2 → ℝ := ![1000, 150]
private def rotKr : Fin 2 → ℝ := ![1 / 3, 2 / 3]
private def rotVisc : Fin 2 → ℝ := ![1 / 1000, 2 / 100000]
private def rotPRef : Fin 2 → ℝ := ![20, 21]
private def rotChi : Fin 2 → Fin 2 → ℝ :=
  ![twoPhaseSaturation (99 / 100), twoPhaseSaturation (1 / 100)]
private def rotGrav : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, -(981 / 100)]
private noncomputable def rotPress (b : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) (_ : ℝ) : ℝ :=
  rotPRef b + ⟪rotDens b • rotGrav, x⟫_ℝ
private noncomputable def rotPhaseFlux (b : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  darcyPhaseFlux (rotDens b) rotliegendPerm3D (rotKr b) (rotVisc b)
    (spatialGrad (fun y ↦ rotPress b y t) x) rotGrav
private noncomputable def rotSpecDens (c : Fin 2) (_ : EuclideanSpace ℝ (Fin 3)) (_ : ℝ) : ℝ :=
  speciesBulkDensity (1 / 5) rotSat rotDens rotChi c
private noncomputable def rotSpecFlux (c : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  speciesFlux rotChi (fun b ↦ rotPhaseFlux b x t) c

/-- Concrete 3D (`d = 3`, `β = Fin 2`, `κ = Fin 2`) two-phase two-component hydrostatic Rotliegend
reservoir witness (`kh = 600`, `kv = 300`) simultaneously inhabiting `PosDef`,
`IsPhaseSaturation`, `IsMassFraction`, positive `speciesBulkDensity`, vanishing `darcyPhaseFlux`
under nonzero affine hydrostatic pressure gradients, and continuum `IsSpeciesMassBalance` with
zero source for every fluid component and for the total fluid mixture. -/
theorem exists_rotliegend_hydrostatic_massBalance :
    ∃ (S ρ kr μ pRef : Fin 2 → ℝ) (χ : Fin 2 → Fin 2 → ℝ) (ϕ : ℝ) (g : EuclideanSpace ℝ (Fin 3))
      (p ρs : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (Fs : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
      rotliegendPerm3D.PosDef ∧ IsPhaseSaturation S ∧ (∀ b, 0 < S b) ∧
      IsMassFraction χ ∧ 0 < ϕ ∧ g ≠ 0 ∧ (∀ b, 0 < ρ b ∧ 0 < kr b ∧ 0 < μ b) ∧
      (∀ b x t, spatialGrad (fun y ↦ p b y t) x = ρ b • g) ∧
      (∀ b x t, darcyPhaseFlux (ρ b) rotliegendPerm3D (kr b) (μ b)
        (spatialGrad (fun y ↦ p b y t) x) g = 0) ∧
      (∀ c x t, ρs c x t = speciesBulkDensity ϕ S ρ χ c ∧ 0 < ρs c x t) ∧
      (∀ c, IsSpeciesMassBalance (ρs c) (Fs c) (fun _ _ ↦ 0)) ∧
      IsSpeciesMassBalance (fun x t ↦ ∑ c, ρs c x t) (fun x t ↦ ∑ c, Fs c x t) (fun _ _ ↦ 0) ∧
      avgFluidPressure S pRef ∈ Set.Icc 20 21 := by
  have hS : IsPhaseSaturation rotSat :=
    isPhaseSaturation_twoPhaseSaturation ⟨by norm_num, by norm_num⟩
  have hSpos : ∀ b : Fin 2, 0 < rotSat b := by rw [Fin.forall_fin_two]; simp [rotSat]; norm_num
  have hχ : IsMassFraction rotChi := by
    rw [isMassFraction_iff]
    refine ⟨fun b c ↦ ?_, fun b ↦ ?_⟩
    · fin_cases b <;> fin_cases c <;> simp [rotChi] <;> norm_num
    · fin_cases b <;> simp [rotChi]
  have hg_ne : rotGrav ≠ 0 := fun hg0 ↦ by
    have h2 : rotGrav 2 = 0 := by rw [hg0]; rfl
    change (-(981 / 100) : ℝ) = 0 at h2; norm_num at h2
  have hgrad : ∀ b x t, spatialGrad (fun y ↦ rotPress b y t) x = rotDens b • rotGrav :=
    fun b x _ ↦ spatialGrad_affine (rotPRef b) (rotDens b • rotGrav) x
  have hFb : ∀ b x t, rotPhaseFlux b x t = 0 := fun b x t ↦ by
    rw [rotPhaseFlux, hgrad b x t, darcyPhaseFlux_hydrostatic]
  have hFs : ∀ c x t, rotSpecFlux c x t = 0 := fun c x t ↦ by
    rw [rotSpecFlux, show (fun b ↦ rotPhaseFlux b x t) = 0 from funext fun b ↦ hFb b x t,
      speciesFlux_zero_right]
  have hbal : ∀ c : Fin 2, IsSpeciesMassBalance (rotSpecDens c) (rotSpecFlux c) (fun _ _ ↦ 0) := by
    intro c x t
    have hρ0 : rotSpecDens c x = fun _ ↦ speciesBulkDensity (1 / 5) rotSat rotDens rotChi c := rfl
    have hF0 : (fun y ↦ rotSpecFlux c y t) = fun _ ↦ 0 := funext fun y ↦ hFs c y t
    refine ⟨by rw [hρ0]; exact differentiableAt_const _,
      by rw [hF0]; exact differentiableAt_const 0, ?_⟩
    rw [hρ0, hF0, deriv_const]
    have hdiv0 : Elasticity.vectorDiv (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        (0 : EuclideanSpace ℝ (Fin 3))) x = 0 := by
      rw [Elasticity.vectorDiv_eq_sum_fderiv (differentiableAt_const 0)]; simp
    rw [hdiv0, add_zero]
  refine ⟨rotSat, rotDens, rotKr, rotVisc, rotPRef, rotChi, 1 / 5, rotGrav, rotPress,
    rotSpecDens, rotSpecFlux, posDef_rotliegendPerm3D, hS, hSpos, hχ, by norm_num, hg_ne,
    ?_, hgrad, hFb, ?_, hbal, ?_, ?_⟩
  · intro b; fin_cases b <;> simp [rotDens, rotKr, rotVisc]
  · intro c _ _
    refine ⟨rfl, ?_⟩
    fin_cases c <;>
      simp [rotSpecDens, speciesBulkDensity_def, Fin.sum_univ_two, rotSat, rotDens, rotChi] <;>
      norm_num
  · rw [← show (fun (_ : EuclideanSpace ℝ (Fin 3)) (_ : ℝ) ↦ ∑ _ : Fin 2, (0 : ℝ)) =
        fun _ _ ↦ 0 by ext; simp]
    exact isSpeciesMassBalance_sum hbal
  · refine avgFluidPressure_mem_Icc hS fun b ↦ ?_
    fin_cases b <;> simp [rotPRef] <;> norm_num

/-- Non-hydrostatic 3D Rotliegend witness (`kh = 600`, `kv = 300`): under a vertical overpressure
gradient differing from `ρ • g`, `darcyPhaseFlux` is nonzero and Darcy hydraulic dissipation is
strictly negative. -/
theorem exists_rotliegend_nonhydrostatic_dissipation :
    ∃ (ρ kr μ : ℝ) (gradP g : EuclideanSpace ℝ (Fin 3)),
      0 < ρ ∧ 0 < kr ∧ 0 < μ ∧ gradP ≠ ρ • g ∧
      darcyPhaseFlux ρ rotliegendPerm3D kr μ gradP g ≠ 0 ∧
      ⟪darcyPhaseVelocity rotliegendPerm3D kr μ gradP ρ g, gradP - ρ • g⟫_ℝ < 0 := by
  let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -10]
  have hne : (0 : EuclideanSpace ℝ (Fin 3)) ≠ (150 : ℝ) • g := fun h ↦ by
    have h2 : (0 : EuclideanSpace ℝ (Fin 3)) 2 = ((150 : ℝ) • g) 2 := congrArg (fun v ↦ v 2) h
    change (0 : ℝ) = 150 * (-10) at h2; norm_num at h2
  refine ⟨150, 1 / 2, 1 / 50000, 0, g, by norm_num, by norm_num, by norm_num, hne,
    fun hflux ↦ hne ((darcyPhaseFlux_eq_zero_iff posDef_rotliegendPerm3D
      (by norm_num) (by norm_num) (by norm_num)).mp hflux),
    inner_darcyPhaseVelocity_drivingForce_neg posDef_rotliegendPerm3D (by norm_num) (by norm_num)
      hne⟩

end RotliegendWitnesses

end Papers.arxiv_2308_02198
