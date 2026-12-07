module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_05908.ClassicalFilament

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hydrodynamic Momentum, Canonical Ring Coordinates, and Galilei Casimirs

This module formalizes the hydrodynamic momentum integral, harmonic-oscillator internal coordinates,
the canonical coordinate bijection between geometric/hydrodynamic and particle-oscillator phase
space variables, the extended Galilei algebra $\widetilde{\mathcal{G}}_3$ Casimir invariants, and
the classical single-vortex Hamiltonian from Section 2 of S. V. Talalov, *"The turbulence
development at its initial stage: a scenario based on the idea of vortices decay"*,
`arXiv:2303.05908v3`, proved under standard Lean axioms.

## Main declarations

- **Hydrodynamic momentum integral**: `Papers.arxiv_2303_05908.filamentMomentum`,
  `Papers.arxiv_2303_05908.tildeP`,
  `Papers.arxiv_2303_05908.filamentMomentum_dimCircularFilament`,
  `Papers.arxiv_2303_05908.filamentMomentum_dimCircularFilament_eq_tildeP`,
  `Papers.arxiv_2303_05908.filamentMomentum_dimCircularFilament_at_time`.
- **Harmonic-oscillator variables and canonical coordinate bijection**:
  `Papers.arxiv_2303_05908.oscVarpi`, `Papers.arxiv_2303_05908.oscChi`,
  `Papers.arxiv_2303_05908.hasDerivAt_oscVarpi`, `Papers.arxiv_2303_05908.hasDerivAt_oscChi`,
  `Papers.arxiv_2303_05908.oscVarpi_sq_add_oscChi_sq`,
  `Papers.arxiv_2303_05908.physicalMomentum`,
  `Papers.arxiv_2303_05908.physicalMomentum_eq_couplingRatio_smul_tildeP`,
  `Papers.arxiv_2303_05908.pair_ne_zero_iff_sq_pos`,
  `Papers.arxiv_2303_05908.physicalMomentum_ne_zero`,
  `Papers.arxiv_2303_05908.canonicalVortexCoordEquiv`.
- **Extended Galilei Casimir invariants and classical Hamiltonian**:
  `Papers.arxiv_2303_05908.complexOscAmplitude`,
  `Papers.arxiv_2303_05908.normSq_complexOscAmplitude`,
  `Papers.arxiv_2303_05908.normSq_complexOscAmplitude_ring`,
  `Papers.arxiv_2303_05908.galileiCasimir1`, `Papers.arxiv_2303_05908.galileiCasimir2`,
  `Papers.arxiv_2303_05908.galileiCasimir3`, `Papers.arxiv_2303_05908.classicalInternalEnergy`,
  `Papers.arxiv_2303_05908.classicalVortexHamiltonian`,
  `Papers.arxiv_2303_05908.classicalVortexHamiltonian_eq`,
  `Papers.arxiv_2303_05908.stdVortexConstants`,
  `Papers.arxiv_2303_05908.isPhysicalConstants_stdVortexConstants`,
  `Papers.arxiv_2303_05908.stdVortexRing_witness`.

## Source correspondence

- `arXiv:2303.05908v3` (`Talalov_2023_revised2.tex`, Section 2):
  - Eqs. (3)–(5) (`Talalov_2023_revised2.tex:137-152`):
    `Papers.arxiv_2303_05908.filamentMomentum`, `Papers.arxiv_2303_05908.tildeP`,
    `Papers.arxiv_2303_05908.filamentMomentum_dimCircularFilament`.
  - Eqs. (6)–(7) (`Talalov_2023_revised2.tex:156-181`):
    `Papers.arxiv_2303_05908.oscVarpi`, `Papers.arxiv_2303_05908.oscChi`,
    `Papers.arxiv_2303_05908.hasDerivAt_oscVarpi`, `Papers.arxiv_2303_05908.hasDerivAt_oscChi`,
    `Papers.arxiv_2303_05908.oscVarpi_sq_add_oscChi_sq`,
    `Papers.arxiv_2303_05908.physicalMomentum`,
    `Papers.arxiv_2303_05908.physicalMomentum_eq_couplingRatio_smul_tildeP`,
    `Papers.arxiv_2303_05908.canonicalVortexCoordEquiv`.
  - Extended Galilei algebra $\widetilde{\mathcal{G}}_3$ Casimir invariants $C_1, C_2, C_3$,
    complex amplitude $b$, and classical Hamiltonian $H$ (`Talalov_2023_revised2.tex:190-204`):
    `Papers.arxiv_2303_05908.complexOscAmplitude`, `Papers.arxiv_2303_05908.galileiCasimir1`,
    `Papers.arxiv_2303_05908.galileiCasimir2`, `Papers.arxiv_2303_05908.galileiCasimir3`,
    `Papers.arxiv_2303_05908.classicalInternalEnergy`,
    `Papers.arxiv_2303_05908.classicalVortexHamiltonian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05908

open scoped Matrix

/-! ### Hydrodynamic Momentum Integral -/

section HydrodynamicMomentum

private lemma hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y ↦ ![f y, g y, h y]) ![f', g', h'] x := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i <;> simp [hf, hg, hh]

/-- Hydrodynamic momentum integral
$\tilde{\boldsymbol{p}} = \frac{\varrho_0 \Gamma}{2} \int_0^{2\pi}
(\boldsymbol{\gamma}(\xi) \times \boldsymbol{\gamma}'(\xi))\,\mathrm{d}\xi$. -/
noncomputable def filamentMomentum (ρ₀ Γ : ℝ) (γ : ℝ → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ (ρ₀ * Γ / 2) * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (γ ξ ⨯₃ deriv γ ξ) i

/-- Unfolding lemma for `filamentMomentum`. -/
lemma filamentMomentum_def (ρ₀ Γ : ℝ) (γ : ℝ → Fin 3 → ℝ) :
    filamentMomentum ρ₀ Γ γ =
      fun i ↦ (ρ₀ * Γ / 2) * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (γ ξ ⨯₃ deriv γ ξ) i := by rfl

@[simp] lemma filamentMomentum_apply (ρ₀ Γ : ℝ) (γ : ℝ → Fin 3 → ℝ) (i : Fin 3) :
    filamentMomentum ρ₀ Γ γ i =
      (ρ₀ * Γ / 2) * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (γ ξ ⨯₃ deriv γ ξ) i := by rfl

/-- Canonical hydrodynamic momentum vector
$\tilde{\boldsymbol{p}} = \pi \varrho_0 R^2 \Gamma \boldsymbol{e}$
for a circular vortex ring of radius $R$, circulation $\Gamma$, and unit symmetry axis
$\boldsymbol{e}$. -/
noncomputable def tildeP (ρ₀ R Γ : ℝ) (e : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.pi * ρ₀ * R ^ 2 * Γ) • e

/-- Unfolding lemma for `tildeP`. -/
lemma tildeP_def (ρ₀ R Γ : ℝ) (e : Fin 3 → ℝ) :
    tildeP ρ₀ R Γ e = (Real.pi * ρ₀ * R ^ 2 * Γ) • e := by rfl

private lemma integral_cos_add_const (φ : ℝ) :
    ∫ ξ in (0 : ℝ)..(2 * Real.pi), Real.cos (ξ + φ) = 0 := by
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ Real.sin (x + φ)) (Real.cos (ξ + φ)) ξ := fun ξ _ ↦ by
    simpa using ((hasDerivAt_id ξ).add_const φ).sin
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
  simp [add_comm (2 * Real.pi) φ, Real.sin_add_two_pi]

private lemma integral_sin_add_const (φ : ℝ) :
    ∫ ξ in (0 : ℝ)..(2 * Real.pi), Real.sin (ξ + φ) = 0 := by
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ -Real.cos (x + φ)) (Real.sin (ξ + φ)) ξ := fun ξ _ ↦ by
    simpa using ((hasDerivAt_id ξ).add_const φ).cos.fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
  simp [add_comm (2 * Real.pi) φ, Real.cos_add_two_pi]

private lemma deriv_circularRingSection (q : Fin 3 → ℝ) (R φ ξ : ℝ) :
    deriv (fun x ↦ ![q 0 + R * Real.cos (x + φ), q 1 + R * Real.sin (x + φ), q 2]) ξ =
      ![-R * Real.sin (ξ + φ), R * Real.cos (ξ + φ), 0] := by
  have hθ : HasDerivAt (fun x ↦ x + φ) 1 ξ := by simpa using (hasDerivAt_id ξ).add_const φ
  have h0 : HasDerivAt (fun x ↦ q 0 + R * Real.cos (x + φ)) (-R * Real.sin (ξ + φ)) ξ := by
    convert (hθ.cos.const_mul R).const_add (q 0) using 1; ring
  have h1 : HasDerivAt (fun x ↦ q 1 + R * Real.sin (x + φ)) (R * Real.cos (ξ + φ)) ξ := by
    convert (hθ.sin.const_mul R).const_add (q 1) using 1; ring
  exact (hasDerivAt_vec3 h0 h1 (hasDerivAt_const ξ (q 2))).deriv

/-- Evaluation of the hydrodynamic momentum integral on a circular vortex filament
$\xi \mapsto (q_x + R\cos(\xi + \phi),\, q_y + R\sin(\xi + \phi),\, q_z)$:
`filamentMomentum` equals $(\pi \varrho_0 R^2 \Gamma) \cdot \boldsymbol{e}_z$. -/
theorem filamentMomentum_dimCircularFilament (ρ₀ Γ : ℝ) (q : Fin 3 → ℝ) (R φ : ℝ) :
    filamentMomentum ρ₀ Γ
        (fun ξ ↦ ![q 0 + R * Real.cos (ξ + φ), q 1 + R * Real.sin (ξ + φ), q 2]) =
      (Real.pi * ρ₀ * R ^ 2 * Γ) • eZ := by
  let γ : ℝ → Fin 3 → ℝ := fun ξ ↦ ![q 0 + R * Real.cos (ξ + φ), q 1 + R * Real.sin (ξ + φ), q 2]
  have hcross0 : (fun ξ ↦ (γ ξ ⨯₃ deriv γ ξ) 0) = fun ξ ↦ (-q 2 * R) * Real.cos (ξ + φ) := by
    ext ξ; dsimp [γ]; rw [deriv_circularRingSection]; simp [cross_apply]; ring
  have hcross1 : (fun ξ ↦ (γ ξ ⨯₃ deriv γ ξ) 1) = fun ξ ↦ (-q 2 * R) * Real.sin (ξ + φ) := by
    ext ξ; dsimp [γ]; rw [deriv_circularRingSection]; simp [cross_apply]; ring
  have hcross2 : (fun ξ ↦ (γ ξ ⨯₃ deriv γ ξ) 2) =
      fun ξ ↦ (R ^ 2 + (q 0 * R) * Real.cos (ξ + φ)) + (q 1 * R) * Real.sin (ξ + φ) := by
    ext ξ; dsimp [γ]; rw [deriv_circularRingSection]
    simp only [cross_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq (ξ + φ)
    calc
      (q 0 + R * Real.cos (ξ + φ)) * (R * Real.cos (ξ + φ)) -
          (q 1 + R * Real.sin (ξ + φ)) * (-R * Real.sin (ξ + φ))
        = R ^ 2 * (Real.cos (ξ + φ) ^ 2 + Real.sin (ξ + φ) ^ 2) +
            (q 0 * R) * Real.cos (ξ + φ) + (q 1 * R) * Real.sin (ξ + φ) := by ring
      _ = (R ^ 2 + (q 0 * R) * Real.cos (ξ + φ)) + (q 1 * R) * Real.sin (ξ + φ) := by
        rw [hcs, mul_one]
  have hc_int : IntervalIntegrable (fun ξ ↦ Real.cos (ξ + φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hs_int : IntervalIntegrable (fun ξ ↦ Real.sin (ξ + φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, filamentMomentum_apply, Pi.smul_apply, smul_eq_mul,
      eZ_zero, mul_zero]
    rw [hcross0, intervalIntegral.integral_const_mul, integral_cos_add_const]; simp
  · simp only [Fin.mk_one, Fin.isValue, filamentMomentum_apply, Pi.smul_apply, smul_eq_mul,
      eZ_one, mul_zero]
    rw [hcross1, intervalIntegral.integral_const_mul, integral_sin_add_const]; simp
  · simp only [Fin.reduceFinMk, Fin.isValue, filamentMomentum_apply, Pi.smul_apply, smul_eq_mul,
      eZ_two, mul_one]
    rw [hcross2,
      intervalIntegral.integral_add
        (intervalIntegrable_const.add (hc_int.const_mul (q 0 * R)))
        (hs_int.const_mul (q 1 * R)),
      intervalIntegral.integral_add intervalIntegrable_const (hc_int.const_mul (q 0 * R))]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_cos_add_const, integral_sin_add_const,
      mul_zero, add_zero]
    ring

/-- Identification of `filamentMomentum` on the circular filament with `tildeP ρ₀ R Γ eZ`. -/
lemma filamentMomentum_dimCircularFilament_eq_tildeP (ρ₀ Γ : ℝ) (q : Fin 3 → ℝ) (R φ : ℝ) :
    filamentMomentum ρ₀ Γ
        (fun ξ ↦ ![q 0 + R * Real.cos (ξ + φ), q 1 + R * Real.sin (ξ + φ), q 2]) =
      tildeP ρ₀ R Γ eZ := by
  rw [tildeP_def, filamentMomentum_dimCircularFilament]

/-- Time-dependent version of `filamentMomentum_dimCircularFilament` for `dimCircularFilament`
parametrized by dimensionless angle $\xi = s / R$ when $R \neq 0$. -/
theorem filamentMomentum_dimCircularFilament_at_time (c : VortexFluidConstants) (Γ : ℝ)
    (q : Fin 3 → ℝ) {R : ℝ} (hR : R ≠ 0) (φ₀ t : ℝ) :
    filamentMomentum c.ρ₀ Γ (fun ξ ↦ dimCircularFilament c q R φ₀ t (R * ξ)) =
      (Real.pi * c.ρ₀ * R ^ 2 * Γ) • eZ := by
  have hcurve : (fun ξ ↦ dimCircularFilament c q R φ₀ t (R * ξ)) =
      fun ξ ↦ ![q 0 + R * Real.cos (ξ + (φ₀ + c.β₂ * (t / timeScale c))),
        q 1 + R * Real.sin (ξ + (φ₀ + c.β₂ * (t / timeScale c))),
        q 2 + R * c.β₁ * (t / timeScale c)] := by
    ext ξ
    rw [dimCircularFilament_eq c q hR φ₀ t (R * ξ), mul_div_cancel_left₀ _ hR, add_assoc]
  rw [hcurve]
  exact filamentMomentum_dimCircularFilament c.ρ₀ Γ
    ![q 0, q 1, q 2 + R * c.β₁ * (t / timeScale c)] R (φ₀ + c.β₂ * (t / timeScale c))

end HydrodynamicMomentum

/-! ### Harmonic-Oscillator Variables and Canonical Coordinate Bijection -/

section CanonicalCoordinates

/-- First harmonic-oscillator variable $\varpi = (R / R_0) \cos \phi$. -/
noncomputable def oscVarpi (R₀ R φ : ℝ) : ℝ := (R / R₀) * Real.cos φ

/-- Unfolding lemma for `oscVarpi`. -/
lemma oscVarpi_def (R₀ R φ : ℝ) : oscVarpi R₀ R φ = (R / R₀) * Real.cos φ := by rfl

/-- Second harmonic-oscillator variable $\chi = (R / R_0) \sin \phi$. -/
noncomputable def oscChi (R₀ R φ : ℝ) : ℝ := (R / R₀) * Real.sin φ

/-- Unfolding lemma for `oscChi`. -/
lemma oscChi_def (R₀ R φ : ℝ) : oscChi R₀ R φ = (R / R₀) * Real.sin φ := by rfl

/-- Harmonic-oscillator equation $\partial_\tau \varpi = -\beta_2 \chi$ along
$\phi(\tau) = \phi_0 + \beta_2 \tau$. -/
theorem hasDerivAt_oscVarpi (R₀ R φ₀ β₂ τ : ℝ) :
    HasDerivAt (fun s ↦ oscVarpi R₀ R (φ₀ + β₂ * s))
      (-β₂ * oscChi R₀ R (φ₀ + β₂ * τ)) τ := by
  have hφ : HasDerivAt (fun s ↦ φ₀ + β₂ * s) β₂ τ := by
    simpa using ((hasDerivAt_id τ).const_mul β₂).const_add φ₀
  have h : HasDerivAt (fun s ↦ (R / R₀) * Real.cos (φ₀ + β₂ * s))
      ((R / R₀) * (-Real.sin (φ₀ + β₂ * τ) * β₂)) τ :=
    hφ.cos.const_mul (R / R₀)
  have hfun : (fun s ↦ oscVarpi R₀ R (φ₀ + β₂ * s)) =
      fun s ↦ (R / R₀) * Real.cos (φ₀ + β₂ * s) := by
    ext s; rw [oscVarpi_def]
  rw [hfun]; convert h using 1; rw [oscChi_def]; ring

/-- Harmonic-oscillator equation $\partial_\tau \chi = \beta_2 \varpi$ along
$\phi(\tau) = \phi_0 + \beta_2 \tau$. -/
theorem hasDerivAt_oscChi (R₀ R φ₀ β₂ τ : ℝ) :
    HasDerivAt (fun s ↦ oscChi R₀ R (φ₀ + β₂ * s))
      (β₂ * oscVarpi R₀ R (φ₀ + β₂ * τ)) τ := by
  have hφ : HasDerivAt (fun s ↦ φ₀ + β₂ * s) β₂ τ := by
    simpa using ((hasDerivAt_id τ).const_mul β₂).const_add φ₀
  have h : HasDerivAt (fun s ↦ (R / R₀) * Real.sin (φ₀ + β₂ * s))
      ((R / R₀) * (Real.cos (φ₀ + β₂ * τ) * β₂)) τ :=
    hφ.sin.const_mul (R / R₀)
  have hfun : (fun s ↦ oscChi R₀ R (φ₀ + β₂ * s)) =
      fun s ↦ (R / R₀) * Real.sin (φ₀ + β₂ * s) := by
    ext s; rw [oscChi_def]
  rw [hfun]; convert h using 1; rw [oscVarpi_def]; ring

/-- Pythagorean identity $\varpi^2 + \chi^2 = (R / R_0)^2$. -/
@[simp] theorem oscVarpi_sq_add_oscChi_sq (R₀ R φ : ℝ) :
    oscVarpi R₀ R φ ^ 2 + oscChi R₀ R φ ^ 2 = (R / R₀) ^ 2 := by
  rw [oscVarpi_def, oscChi_def]
  calc
    ((R / R₀) * Real.cos φ) ^ 2 + ((R / R₀) * Real.sin φ) ^ 2
      = (R / R₀) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = (R / R₀) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Physical vortex ring momentum:
$\boldsymbol{p} = \pi \alpha_{\mathrm{ph}} \varrho_0 R_0^2 \Gamma (\varpi^2 + \chi^2)
\boldsymbol{e}$. -/
noncomputable def physicalMomentum (c : VortexFluidConstants) (Γ ϖ χ : ℝ)
    (e : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 * Γ * (ϖ ^ 2 + χ ^ 2)) • e

/-- Unfolding lemma for `physicalMomentum`. -/
lemma physicalMomentum_def (c : VortexFluidConstants) (Γ ϖ χ : ℝ) (e : Fin 3 → ℝ) :
    physicalMomentum c Γ ϖ χ e =
      (Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 * Γ * (ϖ ^ 2 + χ ^ 2)) • e := by rfl

/-- Relation $\boldsymbol{p} = \alpha_{\mathrm{ph}} \tilde{\boldsymbol{p}}$ between
`physicalMomentum` and `tildeP` on the circular vortex ring coordinates. -/
theorem physicalMomentum_eq_couplingRatio_smul_tildeP {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c) (R φ Γ : ℝ) (e : Fin 3 → ℝ) :
    physicalMomentum c Γ (oscVarpi c.R₀ R φ) (oscChi c.R₀ R φ) e =
      couplingRatio c • tildeP c.ρ₀ R Γ e := by
  rw [physicalMomentum_def, oscVarpi_sq_add_oscChi_sq, tildeP_def, smul_smul]
  congr 1
  have hR0 : c.R₀ ≠ 0 := hc.R0_pos.ne'
  field_simp

/-- Characterization of `(ϖ, χ) ≠ (0, 0)` by strict positivity `0 < ϖ ^ 2 + χ ^ 2`. -/
lemma pair_ne_zero_iff_sq_pos (ϖ χ : ℝ) :
    (ϖ, χ) ≠ (0, 0) ↔ 0 < ϖ ^ 2 + χ ^ 2 := by
  constructor
  · intro h
    by_contra hle
    have hle' : ϖ ^ 2 + χ ^ 2 ≤ 0 := not_lt.mp hle
    have h1 : ϖ ^ 2 = 0 := by nlinarith [sq_nonneg ϖ, sq_nonneg χ]
    have h2 : χ ^ 2 = 0 := by nlinarith [sq_nonneg ϖ, sq_nonneg χ]
    exact h (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
  · rintro hpos ⟨rfl, rfl⟩
    norm_num at hpos

private lemma cos_toIcoMod_two_pi (θ : ℝ) :
    Real.cos (toIcoMod Real.two_pi_pos 0 θ) = Real.cos θ := by
  rw [← Real.Angle.cos_coe, Real.Angle.coe_toIcoMod, Real.Angle.cos_coe]

private lemma sin_toIcoMod_two_pi (θ : ℝ) :
    Real.sin (toIcoMod Real.two_pi_pos 0 θ) = Real.sin θ := by
  rw [← Real.Angle.sin_coe, Real.Angle.coe_toIcoMod, Real.Angle.sin_coe]

/-- Nonvanishing of `physicalMomentum` for positive circulation $\Gamma > 0$,
nonzero oscillator coordinates $(\varpi, \chi) \neq (0, 0)$, and unit axis vector $\boldsymbol{e}$.
-/
lemma physicalMomentum_ne_zero {c : VortexFluidConstants} (hc : IsPhysicalConstants c)
    {Γ : ℝ} (hΓ : 0 < Γ) {ϖ χ : ℝ} (hvc : (ϖ, χ) ≠ (0, 0))
    {e : Fin 3 → ℝ} (he : ‖WithLp.toLp 2 e‖ = 1) :
    physicalMomentum c Γ ϖ χ e ≠ 0 := by
  intro hp
  have hnorm : ‖WithLp.toLp 2 (physicalMomentum c Γ ϖ χ e)‖ = 0 := by
    simp [hp]
  rw [physicalMomentum_def, WithLp.toLp_smul, norm_smul, he, mul_one,
    Real.norm_of_nonneg] at hnorm
  · have hpos :
        0 < Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 * Γ * (ϖ ^ 2 + χ ^ 2) :=
      mul_pos
        (mul_pos (mul_pos (mul_pos (mul_pos Real.pi_pos (couplingRatio_pos hc)) hc.rho_pos)
          (sq_pos_of_pos hc.R0_pos)) hΓ)
        ((pair_ne_zero_iff_sq_pos ϖ χ).mp hvc)
    linarith
  · exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (couplingRatio_pos hc).le)
        hc.rho_pos.le) (sq_nonneg c.R₀)) hΓ.le)
      (add_nonneg (sq_nonneg ϖ) (sq_nonneg χ))

/-- Explicit bijection `canonicalVortexCoordEquiv` between the geometric and hydrodynamic vortex
ring coordinates $(\boldsymbol{q}, R > 0, \phi \in [0, 2\pi), \Gamma > 0,
\boldsymbol{e} \in \mathbb{S}^2)$ and the canonical particle-oscillator coordinates
$(\boldsymbol{q}, \boldsymbol{p} \neq \boldsymbol{0}, (\varpi, \chi) \neq (0, 0))$. -/
noncomputable def canonicalVortexCoordEquiv {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c) :
    (Fin 3 → ℝ) × { R : ℝ // 0 < R } × Set.Ico (0 : ℝ) (2 * Real.pi) ×
      { Γ : ℝ // 0 < Γ } × { e : Fin 3 → ℝ // ‖WithLp.toLp 2 e‖ = 1 } ≃
      (Fin 3 → ℝ) × { p : Fin 3 → ℝ // p ≠ 0 } × { vc : ℝ × ℝ // vc ≠ (0, 0) } where
  toFun
    | (q, ⟨R, hR⟩, ⟨φ, _⟩, ⟨Γ, hΓ⟩, ⟨e, he⟩) =>
      let ϖ := oscVarpi c.R₀ R φ
      let χ := oscChi c.R₀ R φ
      have hvc : (ϖ, χ) ≠ (0, 0) := by
        rw [pair_ne_zero_iff_sq_pos, oscVarpi_sq_add_oscChi_sq]
        exact sq_pos_of_pos (div_pos hR hc.R0_pos)
      have hp : physicalMomentum c Γ ϖ χ e ≠ 0 :=
        physicalMomentum_ne_zero hc hΓ hvc he
      (q, ⟨physicalMomentum c Γ ϖ χ e, hp⟩, ⟨(ϖ, χ), hvc⟩)
  invFun
    | (q, ⟨p, hp⟩, ⟨(ϖ, χ), hvc⟩) =>
      let z : ℂ := ⟨ϖ, χ⟩
      have hz : z ≠ 0 := fun h ↦ hvc (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
      have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsq_pos : 0 < ϖ ^ 2 + χ ^ 2 := (pair_ne_zero_iff_sq_pos ϖ χ).mp hvc
      let R := c.R₀ * ‖z‖
      have hR : 0 < R := mul_pos hc.R0_pos hz_norm_pos
      let φ := toIcoMod Real.two_pi_pos 0 (Complex.arg z)
      have hφ : φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        toIcoMod_mem_Ico' Real.two_pi_pos (Complex.arg z)
      let pNorm := ‖WithLp.toLp 2 p‖
      have hp_lp : WithLp.toLp 2 p ≠ 0 := fun h ↦ hp (congrArg WithLp.ofLp h)
      have hpNorm : 0 < pNorm := norm_pos_iff.mpr hp_lp
      let denom := Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 * (ϖ ^ 2 + χ ^ 2)
      have hdenom : 0 < denom :=
        mul_pos (mul_pos (mul_pos (mul_pos Real.pi_pos (couplingRatio_pos hc)) hc.rho_pos)
          (sq_pos_of_pos hc.R0_pos)) hsq_pos
      let Γ := pNorm / denom
      have hΓ : 0 < Γ := div_pos hpNorm hdenom
      let e := pNorm⁻¹ • p
      have he : ‖WithLp.toLp 2 e‖ = 1 := by
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpNorm.le),
          inv_mul_cancel₀ hpNorm.ne']
      (q, ⟨R, hR⟩, ⟨φ, hφ⟩, ⟨Γ, hΓ⟩, ⟨e, he⟩)
  left_inv := by
    rintro ⟨q, ⟨R, hR⟩, ⟨φ, hφ⟩, ⟨Γ, hΓ⟩, ⟨e, he⟩⟩
    have hR0 : c.R₀ ≠ 0 := hc.R0_pos.ne'
    have hrr : 0 < R / c.R₀ := div_pos hR hc.R0_pos
    let z : ℂ := ⟨oscVarpi c.R₀ R φ, oscChi c.R₀ R φ⟩
    have hz_eq : z = ((R / c.R₀ : ℝ) : ℂ) * Complex.exp (φ * Complex.I) := by
      apply Complex.ext
      · simp [z, oscVarpi_def, Complex.exp_mul_I, ← Complex.ofReal_cos]
      · simp [z, oscChi_def, Complex.exp_mul_I, ← Complex.ofReal_sin]
    have hz_norm : ‖z‖ = R / c.R₀ := by
      rw [hz_eq, norm_mul, Complex.norm_of_nonneg hrr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hR_back : c.R₀ * ‖z‖ = R := by
      rw [hz_norm, mul_div_cancel₀ _ hR0]
    have harg_back : toIcoMod Real.two_pi_pos 0 (Complex.arg z) = φ := by
      rw [hz_eq, Complex.arg_real_mul _ hrr, Complex.arg_exp_mul_I,
        toIcoMod_toIocMod, toIcoMod_eq_self]
      simpa using hφ
    let K := Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 * Γ *
      (oscVarpi c.R₀ R φ ^ 2 + oscChi c.R₀ R φ ^ 2)
    have hK_pos : 0 < K := by
      dsimp only [K]
      rw [oscVarpi_sq_add_oscChi_sq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos Real.pi_pos (couplingRatio_pos hc))
        hc.rho_pos) (sq_pos_of_pos hc.R0_pos)) hΓ) (sq_pos_of_pos hrr)
    have hpNorm_eq : ‖WithLp.toLp 2 (physicalMomentum c Γ (oscVarpi c.R₀ R φ)
        (oscChi c.R₀ R φ) e)‖ = K := by
      rw [physicalMomentum_def, WithLp.toLp_smul, norm_smul, he, mul_one,
        Real.norm_of_nonneg hK_pos.le]
    have hΓ_back :
        ‖WithLp.toLp 2 (physicalMomentum c Γ (oscVarpi c.R₀ R φ) (oscChi c.R₀ R φ) e)‖ /
          (Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 *
            (oscVarpi c.R₀ R φ ^ 2 + oscChi c.R₀ R φ ^ 2)) = Γ := by
      rw [hpNorm_eq]
      dsimp only [K]
      have hsq_ne : oscVarpi c.R₀ R φ ^ 2 + oscChi c.R₀ R φ ^ 2 ≠ 0 := by
        rw [oscVarpi_sq_add_oscChi_sq]
        exact (sq_pos_of_pos hrr).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hα : couplingRatio c ≠ 0 := (couplingRatio_pos hc).ne'
      have hρ : c.ρ₀ ≠ 0 := hc.rho_pos.ne'
      field_simp
    have he_back :
        ‖WithLp.toLp 2 (physicalMomentum c Γ (oscVarpi c.R₀ R φ) (oscChi c.R₀ R φ) e)‖⁻¹ •
          physicalMomentum c Γ (oscVarpi c.R₀ R φ) (oscChi c.R₀ R φ) e = e := by
      rw [hpNorm_eq, physicalMomentum_def, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul]
    simp only [Prod.mk.injEq, Subtype.mk.injEq, true_and]
    exact ⟨hR_back, harg_back, hΓ_back, he_back⟩
  right_inv := by
    rintro ⟨q, ⟨p, hp⟩, ⟨⟨ϖ, χ⟩, hvc⟩⟩
    have hR0 : c.R₀ ≠ 0 := hc.R0_pos.ne'
    let z : ℂ := ⟨ϖ, χ⟩
    have hϖ : oscVarpi c.R₀ (c.R₀ * ‖z‖) (toIcoMod Real.two_pi_pos 0 (Complex.arg z)) = ϖ := by
      rw [oscVarpi_def, mul_div_cancel_left₀ _ hR0, cos_toIcoMod_two_pi, Complex.norm_mul_cos_arg]
    have hχ : oscChi c.R₀ (c.R₀ * ‖z‖) (toIcoMod Real.two_pi_pos 0 (Complex.arg z)) = χ := by
      rw [oscChi_def, mul_div_cancel_left₀ _ hR0, sin_toIcoMod_two_pi, Complex.norm_mul_sin_arg]
    have hp_back :
        physicalMomentum c
          (‖WithLp.toLp 2 p‖ / (Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 * (ϖ ^ 2 + χ ^ 2)))
          ϖ χ (‖WithLp.toLp 2 p‖⁻¹ • p) = p := by
      rw [physicalMomentum_def, smul_smul]
      have hsq_ne : ϖ ^ 2 + χ ^ 2 ≠ 0 := ((pair_ne_zero_iff_sq_pos ϖ χ).mp hvc).ne'
      have hp_lp : WithLp.toLp 2 p ≠ 0 := fun h ↦ hp (congrArg WithLp.ofLp h)
      have hpNorm : ‖WithLp.toLp 2 p‖ ≠ 0 := norm_ne_zero_iff.mpr hp_lp
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hα : couplingRatio c ≠ 0 := (couplingRatio_pos hc).ne'
      have hρ : c.ρ₀ ≠ 0 := hc.rho_pos.ne'
      have hscalar :
          Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 *
            (‖WithLp.toLp 2 p‖ /
              (Real.pi * couplingRatio c * c.ρ₀ * c.R₀ ^ 2 * (ϖ ^ 2 + χ ^ 2))) *
            (ϖ ^ 2 + χ ^ 2) * ‖WithLp.toLp 2 p‖⁻¹ = 1 := by
        field_simp
      rw [hscalar, one_smul]
    simp only [Prod.mk.injEq, Subtype.mk.injEq, true_and]
    refine ⟨?_, ⟨hϖ, hχ⟩⟩
    rw [hϖ, hχ]
    exact hp_back

@[simp] lemma canonicalVortexCoordEquiv_fst {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c)
    (x : (Fin 3 → ℝ) × { R : ℝ // 0 < R } × Set.Ico (0 : ℝ) (2 * Real.pi) ×
      { Γ : ℝ // 0 < Γ } × { e : Fin 3 → ℝ // ‖WithLp.toLp 2 e‖ = 1 }) :
    (canonicalVortexCoordEquiv hc x).1 = x.1 := by
  rcases x with ⟨q, ⟨R, hR⟩, ⟨φ, hφ⟩, ⟨Γ, hΓ⟩, ⟨e, he⟩⟩
  rfl

@[simp] lemma canonicalVortexCoordEquiv_momentum {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c)
    (x : (Fin 3 → ℝ) × { R : ℝ // 0 < R } × Set.Ico (0 : ℝ) (2 * Real.pi) ×
      { Γ : ℝ // 0 < Γ } × { e : Fin 3 → ℝ // ‖WithLp.toLp 2 e‖ = 1 }) :
    (canonicalVortexCoordEquiv hc x).2.1.1 =
      physicalMomentum c x.2.2.2.1.1 (oscVarpi c.R₀ x.2.1.1 x.2.2.1.1)
        (oscChi c.R₀ x.2.1.1 x.2.2.1.1) x.2.2.2.2.1 := by
  rcases x with ⟨q, ⟨R, hR⟩, ⟨φ, hφ⟩, ⟨Γ, hΓ⟩, ⟨e, he⟩⟩
  rfl

@[simp] lemma canonicalVortexCoordEquiv_osc {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c)
    (x : (Fin 3 → ℝ) × { R : ℝ // 0 < R } × Set.Ico (0 : ℝ) (2 * Real.pi) ×
      { Γ : ℝ // 0 < Γ } × { e : Fin 3 → ℝ // ‖WithLp.toLp 2 e‖ = 1 }) :
    (canonicalVortexCoordEquiv hc x).2.2.1 =
      (oscVarpi c.R₀ x.2.1.1 x.2.2.1.1, oscChi c.R₀ x.2.1.1 x.2.2.1.1) := by
  rcases x with ⟨q, ⟨R, hR⟩, ⟨φ, hφ⟩, ⟨Γ, hΓ⟩, ⟨e, he⟩⟩
  rfl

@[simp] lemma canonicalVortexCoordEquiv_symm_fst {c : VortexFluidConstants}
    (hc : IsPhysicalConstants c)
    (y : (Fin 3 → ℝ) × { p : Fin 3 → ℝ // p ≠ 0 } × { vc : ℝ × ℝ // vc ≠ (0, 0) }) :
    ((canonicalVortexCoordEquiv hc).symm y).1 = y.1 := by
  rcases y with ⟨q, ⟨p, hp⟩, ⟨⟨ϖ, χ⟩, hvc⟩⟩
  rfl

end CanonicalCoordinates

/-! ### Extended Galilei Casimir Invariants and Classical Hamiltonian -/

section GalileiAndHamiltonian

/-- Complex harmonic-oscillator amplitude $b = \frac{\chi + i \varpi}{\sqrt{2}}$. -/
noncomputable def complexOscAmplitude (ϖ χ : ℝ) : ℂ :=
  ((χ : ℂ) + Complex.I * (ϖ : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Unfolding lemma for `complexOscAmplitude`. -/
lemma complexOscAmplitude_def (ϖ χ : ℝ) :
    complexOscAmplitude ϖ χ = ((χ : ℂ) + Complex.I * (ϖ : ℂ)) / (Real.sqrt 2 : ℂ) := by rfl

/-- Squared modulus $|b|^2 = \frac{1}{2}(\chi^2 + \varpi^2)$ of `complexOscAmplitude`. -/
@[simp] theorem normSq_complexOscAmplitude (ϖ χ : ℝ) :
    Complex.normSq (complexOscAmplitude ϖ χ) = (1 / 2 : ℝ) * (χ ^ 2 + ϖ ^ 2) := by
  rw [complexOscAmplitude_def, Complex.normSq_div, Complex.normSq_ofReal]
  have hnum : Complex.normSq ((χ : ℂ) + Complex.I * (ϖ : ℂ)) = χ ^ 2 + ϖ ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hden : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hnum, hden]
  ring

/-- Squared modulus $|b|^2 = \frac{R^2}{2 R_0^2}$ on the circular vortex ring variables. -/
theorem normSq_complexOscAmplitude_ring (R₀ R φ : ℝ) :
    Complex.normSq (complexOscAmplitude (oscVarpi R₀ R φ) (oscChi R₀ R φ)) =
      R ^ 2 / (2 * R₀ ^ 2) := by
  rw [normSq_complexOscAmplitude, add_comm, oscVarpi_sq_add_oscChi_sq]
  ring

/-- First Casimir invariant $C_1 = \mu_0$ of the centrally extended Galilei Lie algebra
$\widetilde{\mathcal{G}}_3$. -/
def galileiCasimir1 (μ₀ : ℝ) : ℝ := μ₀

/-- Unfolding lemma for `galileiCasimir1`. -/
lemma galileiCasimir1_def (μ₀ : ℝ) : galileiCasimir1 μ₀ = μ₀ := by rfl

/-- Second Casimir invariant
$C_2 = \left(\boldsymbol{M} - \boldsymbol{P} \times \boldsymbol{B}\right)^2$
of the centrally extended Galilei Lie algebra $\widetilde{\mathcal{G}}_3$. -/
def galileiCasimir2 (M P B : Fin 3 → ℝ) : ℝ :=
  (M - P ⨯₃ B) ⬝ᵥ (M - P ⨯₃ B)

/-- Unfolding lemma for `galileiCasimir2`. -/
lemma galileiCasimir2_def (M P B : Fin 3 → ℝ) :
    galileiCasimir2 M P B = (M - P ⨯₃ B) ⬝ᵥ (M - P ⨯₃ B) := by rfl

/-- Coordinate expansion
$\sum_i (M_i - \sum_{j,k} \epsilon_{ijk} P_j B_k)^2$ of `galileiCasimir2`. -/
lemma galileiCasimir2_eq_sum_sq (M P B : Fin 3 → ℝ) :
    galileiCasimir2 M P B =
      (M 0 - (P 1 * B 2 - P 2 * B 1)) ^ 2 +
        (M 1 - (P 2 * B 0 - P 0 * B 2)) ^ 2 +
        (M 2 - (P 0 * B 1 - P 1 * B 0)) ^ 2 := by
  simp only [galileiCasimir2_def, dotProduct, Fin.sum_univ_three, Pi.sub_apply, cross_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Galilei boost invariance of `galileiCasimir2` under $(\boldsymbol{M}, \boldsymbol{B}) \mapsto
(\boldsymbol{M} + \boldsymbol{P} \times \boldsymbol{v}, \boldsymbol{B} + \boldsymbol{v})$. -/
lemma galileiCasimir2_boost_invariant (M P B v : Fin 3 → ℝ) :
    galileiCasimir2 (M + P ⨯₃ v) P (B + v) = galileiCasimir2 M P B := by
  rw [galileiCasimir2_def, galileiCasimir2_def, LinearMap.map_add]
  have hsub : (M + P ⨯₃ v) - (P ⨯₃ B + P ⨯₃ v) = M - P ⨯₃ B := by abel
  rw [hsub]

/-- Third Casimir invariant
$C_3 = H - \frac{\boldsymbol{P}^2}{2 \mu_0}$
of the centrally extended Galilei Lie algebra $\widetilde{\mathcal{G}}_3$, representing the
internal energy of the particle. -/
noncomputable def galileiCasimir3 (μ₀ H : ℝ) (P : Fin 3 → ℝ) : ℝ :=
  H - (P ⬝ᵥ P) / (2 * μ₀)

/-- Unfolding lemma for `galileiCasimir3`. -/
lemma galileiCasimir3_def (μ₀ H : ℝ) (P : Fin 3 → ℝ) :
    galileiCasimir3 μ₀ H P = H - (P ⬝ᵥ P) / (2 * μ₀) := by rfl

/-- Classical internal energy $C_3 = \beta_2 \mathcal{E}_0 |b|^2$ of a single vortex ring. -/
noncomputable def classicalInternalEnergy (c : VortexFluidConstants) (ϖ χ : ℝ) : ℝ :=
  c.β₂ * energyScale c * Complex.normSq (complexOscAmplitude ϖ χ)

/-- Unfolding lemma for `classicalInternalEnergy`. -/
lemma classicalInternalEnergy_def (c : VortexFluidConstants) (ϖ χ : ℝ) :
    classicalInternalEnergy c ϖ χ =
      c.β₂ * energyScale c * Complex.normSq (complexOscAmplitude ϖ χ) := by rfl

/-- Explicit real quadratic form $C_3 = \frac{1}{2} \beta_2 \mathcal{E}_0 (\chi^2 + \varpi^2)$
of `classicalInternalEnergy`. -/
lemma classicalInternalEnergy_eq (c : VortexFluidConstants) (ϖ χ : ℝ) :
    classicalInternalEnergy c ϖ χ = (1 / 2 : ℝ) * c.β₂ * energyScale c * (χ ^ 2 + ϖ ^ 2) := by
  rw [classicalInternalEnergy_def, normSq_complexOscAmplitude]
  ring

/-- Classical Hamiltonian
$H = \frac{\boldsymbol{p}^2}{2 \mu_0} + \beta_2 \mathcal{E}_0 |b|^2$
of a single circular vortex ring. -/
noncomputable def classicalVortexHamiltonian (c : VortexFluidConstants) (p : Fin 3 → ℝ)
    (ϖ χ : ℝ) : ℝ :=
  (p ⬝ᵥ p) / (2 * c.μ₀) + classicalInternalEnergy c ϖ χ

/-- Unfolding lemma for `classicalVortexHamiltonian`. -/
lemma classicalVortexHamiltonian_def (c : VortexFluidConstants) (p : Fin 3 → ℝ)
    (ϖ χ : ℝ) :
    classicalVortexHamiltonian c p ϖ χ =
      (p ⬝ᵥ p) / (2 * c.μ₀) + classicalInternalEnergy c ϖ χ := by rfl

/-- Expanded form of `classicalVortexHamiltonian` in terms of the Euclidean momentum norm
$|\boldsymbol{p}|^2$ and oscillator coordinates $(\varpi, \chi)$:
$H = \frac{|\boldsymbol{p}|^2}{2 \mu_0} + \frac{1}{2} \beta_2 \mathcal{E}_0 (\chi^2 + \varpi^2)$. -/
theorem classicalVortexHamiltonian_eq (c : VortexFluidConstants) (p : Fin 3 → ℝ) (ϖ χ : ℝ) :
    classicalVortexHamiltonian c p ϖ χ =
      ‖WithLp.toLp 2 p‖ ^ 2 / (2 * c.μ₀) +
        (1 / 2 : ℝ) * c.β₂ * energyScale c * (χ ^ 2 + ϖ ^ 2) := by
  rw [classicalVortexHamiltonian_def, VortexFilament.norm_sq_toLp_real, classicalInternalEnergy_eq]

/-- Consistency with the third extended Galilei Casimir invariant:
$C_3(\mu_0, H, \boldsymbol{p}) = \beta_2 \mathcal{E}_0 |b|^2$. -/
@[simp] theorem galileiCasimir3_classicalVortexHamiltonian (c : VortexFluidConstants)
    (p : Fin 3 → ℝ) (ϖ χ : ℝ) :
    galileiCasimir3 c.μ₀ (classicalVortexHamiltonian c p ϖ χ) p =
      classicalInternalEnergy c ϖ χ := by
  rw [galileiCasimir3_def, classicalVortexHamiltonian_def]
  ring

/-- Non-negativity of `classicalVortexHamiltonian` for physical constants. -/
lemma classicalVortexHamiltonian_nonneg {c : VortexFluidConstants} (hc : IsPhysicalConstants c)
    (p : Fin 3 → ℝ) (ϖ χ : ℝ) :
    0 ≤ classicalVortexHamiltonian c p ϖ χ := by
  rw [classicalVortexHamiltonian_eq]
  refine add_nonneg (div_nonneg (sq_nonneg _) (by linarith [hc.mu0_pos])) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.beta2_pos.le)
    (energyScale_pos hc).le) (add_nonneg (sq_nonneg χ) (sq_nonneg ϖ))

/-- Concrete non-vacuity witness `stdVortexConstants` with unit physical constants. -/
def stdVortexConstants : VortexFluidConstants :=
  { ρ₀ := 1, v₀ := 1, R₀ := 1, μ₀ := 1, β₁ := 1, β₂ := 1 }

@[simp] lemma stdVortexConstants_rho0 : stdVortexConstants.ρ₀ = 1 := by rfl
@[simp] lemma stdVortexConstants_v0 : stdVortexConstants.v₀ = 1 := by rfl
@[simp] lemma stdVortexConstants_R0 : stdVortexConstants.R₀ = 1 := by rfl
@[simp] lemma stdVortexConstants_mu0 : stdVortexConstants.μ₀ = 1 := by rfl
@[simp] lemma stdVortexConstants_beta1 : stdVortexConstants.β₁ = 1 := by rfl
@[simp] lemma stdVortexConstants_beta2 : stdVortexConstants.β₂ = 1 := by rfl

/-- `stdVortexConstants` satisfies `IsPhysicalConstants`. -/
lemma isPhysicalConstants_stdVortexConstants : IsPhysicalConstants stdVortexConstants := by
  rw [isPhysicalConstants_iff]
  norm_num

/-- Concrete intended-domain non-vacuity witness on `stdVortexConstants`:
evaluating `canonicalVortexCoordEquiv` at unit radius $R = 1$, zero phase $\phi = 0$,
unit circulation $\Gamma = 1$, and symmetry axis $\boldsymbol{e}_z$ yields physical momentum
$\boldsymbol{p} = \pi \boldsymbol{e}_z \neq \boldsymbol{0}$, oscillator coordinates
$(\varpi, \chi) = (1, 0) \neq (0, 0)$, and strictly positive classical Hamiltonian
$H = \frac{\pi^2}{2} + \frac{1}{2}$. -/
theorem stdVortexRing_witness :
    let hc := isPhysicalConstants_stdVortexConstants
    let hφ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos⟩
    let res := canonicalVortexCoordEquiv hc
      (0, ⟨1, zero_lt_one⟩, ⟨0, hφ⟩, ⟨1, zero_lt_one⟩, ⟨eZ, norm_toLp_eZ⟩)
    res.1 = 0 ∧ res.2.1.1 = Real.pi • eZ ∧ res.2.2.1 = (1, 0) ∧
      classicalVortexHamiltonian stdVortexConstants res.2.1.1 res.2.2.1.1 res.2.2.1.2 =
        Real.pi ^ 2 / 2 + 1 / 2 := by
  intro hc hφ res
  have hp_eq : physicalMomentum stdVortexConstants 1
      (oscVarpi stdVortexConstants.R₀ 1 0) (oscChi stdVortexConstants.R₀ 1 0) eZ =
      Real.pi • eZ := by
    rw [physicalMomentum_def, couplingRatio_def, refMass_def, oscVarpi_def, oscChi_def]
    simp
  have hvc_eq : (oscVarpi stdVortexConstants.R₀ 1 0, oscChi stdVortexConstants.R₀ 1 0) =
      (1, 0) := by
    rw [oscVarpi_def, oscChi_def]
    simp
  refine ⟨rfl, hp_eq, hvc_eq, ?_⟩
  rw [canonicalVortexCoordEquiv_momentum, canonicalVortexCoordEquiv_osc, hp_eq, hvc_eq,
    classicalVortexHamiltonian_eq, WithLp.toLp_smul, norm_smul, norm_toLp_eZ, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, energyScale_def]
  simp

end GalileiAndHamiltonian

end Papers.arxiv_2303_05908

end
