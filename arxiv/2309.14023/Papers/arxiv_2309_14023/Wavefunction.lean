module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Cioslowski, Oliver M. Brown, Tomasz
   Maciazek, "Natural orbitals and their occupation numbers for free anyons in the magnetic
   gauge", arXiv:2309.14023 (v1), https://arxiv.org/abs/2309.14023v1, DOI:
   https://doi.org/10.1103/PhysRevA.109.023316. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Anyon Magnetic-Gauge Ground-State Wavefunction and One-Particle Reduced Density Matrix

Formalization of the theoretical background and fermion magnetic-gauge
extension from Cioslowski, Brown, and Maciążek, *Natural orbitals and their occupation numbers for
free anyons in the magnetic gauge* (`arXiv:2309.14023v1`).

## Main declarations

* `Papers.arxiv_2309_14023.anyonGaugeFactor`: pairwise statistical gauge phase factor transforming
  a bosonic wavefunction into an abelian anyonic wavefunction with statistics parameter `α`.
* `Papers.arxiv_2309_14023.comCoord` and `Papers.arxiv_2309_14023.relCoord`: center-of-mass
  and relative coordinates `(Z, z)` for two particles in `ℂ`.
* `Papers.arxiv_2309_14023.magneticHamRadialAction`: radial action of the two-anyon harmonic
  magnetic-gauge Hamiltonian in atomic units (`ℏ = m = ω = 1`), together with the exact
  ground-state eigenvalue identity `magneticHamRadialAction_groundState` (`E₀(α) = 2 + α`).
* `Papers.arxiv_2309_14023.normConst`, `Papers.arxiv_2309_14023.groundStateBosonWavefunction`,
  and `Papers.arxiv_2309_14023.groundStateFermionWavefunction`: ground-state wavefunctions
  in the boson and fermion magnetic gauges, proved to have unit `L²(ℂ²)` norm.
* `Papers.arxiv_2309_14023.oneRDM` and `Papers.arxiv_2309_14023.isNaturalOrbital`: one-particle
  reduced density matrix, natural orbitals, natural occupation numbers, and the Löwdin–Shull
  homogeneous Fredholm reduction (`isNaturalOrbital_of_fredholm`).

## Source correspondence

* : `anyonGaugeFactor`, `anyonWavefunctionFromBoson`.
* : `comCoord`, `relCoord`, `magneticVectorPotential`,
  `magneticHamRadialAction`, `magneticHamRadialAction_groundState`.
* : `normConst`, `groundStateBosonWavefunction`,
  `integral_normSq_groundStateBosonWavefunction`.
* Unnumbered 1RDM & Fredholm equations in : `oneRDM`, `isNaturalOrbital`,
  `isFredholmEigenfunction`, `isNaturalOrbital_of_fredholm`.
* : `bosonGroundStateFredholm`.
* : `sectorOrbital`, `sectorOrbital_apply`.
* Unnumbered fermion-gauge wavefunction in Section 6: `groundStateFermionWavefunction`,
  `norm_groundStateFermionWavefunction`, `integral_normSq_groundStateFermionWavefunction`,
  `antisymGroundStateFermionWavefunction`.

## Formalization Notes

* Unnumbered vector potential in Section 2 (Eq. (7)): `A(z) = Φ (-Im z, Re z)` omits the
  Aharonov–Bohm point-flux `1 / |z|²` factor (`erratum_magneticVectorPotential_eigenEq`).
* Section 2 prose: `V_{external} = (z₁² + z₂²) / 2` should be `(|z₁|² + |z₂|²) / 2`
  (`erratum_harmonicPotential_complex_vs_modulus`).
* Unnumbered fermion-gauge wavefunction in Section 6: uses `e^{i θ₁₂}` (`θ₁₂ = arg z₁ - arg z₂`)
  instead of `(z₁ - z₂) / |z₁ - z₂|`, which is not antisymmetric under particle exchange
  (`erratum_fermionGauge_not_antisymmetric`).
-/

namespace Papers.arxiv_2309_14023

open scoped Real ComplexConjugate
open MeasureTheory Set

public section

/-- Center-of-mass coordinate `Z = (z₁ + z₂) / 2` for two particles in `ℂ`. -/
noncomputable def comCoord (z₁ z₂ : ℂ) : ℂ :=
  (z₁ + z₂) / 2

/-- Relative coordinate `z = z₁ - z₂` for two particles in `ℂ`. -/
def relCoord (z₁ z₂ : ℂ) : ℂ :=
  z₁ - z₂

@[simp]
theorem comCoord_apply (z₁ z₂ : ℂ) : comCoord z₁ z₂ = (z₁ + z₂) / 2 := by
  unfold comCoord; rfl

@[simp]
theorem relCoord_apply (z₁ z₂ : ℂ) : relCoord z₁ z₂ = z₁ - z₂ := by
  unfold relCoord; rfl

/-- Reconstruction of `(z₁, z₂)` from center-of-mass and relative coordinates `(Z, z)`. -/
theorem pair_eq_of_com_rel (z₁ z₂ : ℂ) :
    comCoord z₁ z₂ + relCoord z₁ z₂ / 2 = z₁ ∧ comCoord z₁ z₂ - relCoord z₁ z₂ / 2 = z₂ := by
  constructor <;> simp [comCoord, relCoord] <;> ring

/-- Parallelogram identity relating `‖z₁‖² + ‖z₂‖²` to `‖Z‖²` and `‖z‖²`. -/
theorem normSq_add_normSq_eq_com_rel (z₁ z₂ : ℂ) :
    ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = 2 * ‖comCoord z₁ z₂‖ ^ 2 + ‖relCoord z₁ z₂‖ ^ 2 / 2 := by
  simp only [comCoord_apply, relCoord_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
    Complex.normSq_ofNat, Complex.normSq_add, Complex.normSq_sub]
  norm_num
  ring

/-- Pairwise statistical phase factor `(zⱼ - zₖ)^α / ‖zⱼ - zₖ‖^α` for `zⱼ ≠ zₖ`. -/
noncomputable def anyonPairPhase (α : ℝ) (zⱼ zₖ : ℂ) : ℂ :=
  (zⱼ - zₖ) ^ (α : ℂ) / (‖zⱼ - zₖ‖ ^ α : ℝ)

@[simp]
theorem anyonPairPhase_apply (α : ℝ) (zⱼ zₖ : ℂ) :
    anyonPairPhase α zⱼ zₖ = (zⱼ - zₖ) ^ (α : ℂ) / (‖zⱼ - zₖ‖ ^ α : ℝ) := by
  unfold anyonPairPhase; rfl

/-- Total many-body statistical gauge factor `∏_{j < k} (zⱼ - zₖ)^α / ‖zⱼ - zₖ‖^α` for `N`
abelian anyons in `ℂ`. -/
noncomputable def anyonGaugeFactor {N : ℕ} (α : ℝ) (z : Fin N → ℂ) : ℂ :=
  ∏ j : Fin N, ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j < k), anyonPairPhase α (z j) (z k)

/-- Many-anyon wavefunction obtained from a symmetric bosonic wavefunction `Ψ_B` via the
singular gauge transformation with statistics parameter `α`. -/
noncomputable def anyonWavefunctionFromBoson {N : ℕ} (α : ℝ) (Ψ_B : (Fin N → ℂ) → ℂ)
    (z : Fin N → ℂ) : ℂ :=
  anyonGaugeFactor α z * Ψ_B z

/-- For two particles (`N = 2`), the gauge factor reduces to the single relative phase factor
`anyonPairPhase α (z 0) (z 1)`. -/
theorem anyonGaugeFactor_two (α : ℝ) (z : Fin 2 → ℂ) :
    anyonGaugeFactor α z = anyonPairPhase α (z 0) (z 1) := by
  have hf0 : Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) < k) = {1} := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) < k) = ∅ := by decide
  simp [anyonGaugeFactor, Fin.prod_univ_two, hf0, hf1]

/-- For `α = 0` (bosons), each pairwise gauge phase is `1`. -/
theorem anyonPairPhase_zero (zⱼ zₖ : ℂ) :
    anyonPairPhase 0 zⱼ zₖ = 1 := by
  simp [anyonPairPhase]

/-- For `α = 1` (fermions) and distinct positions, the pairwise phase is `(zⱼ - zₖ) / ‖zⱼ - zₖ‖`. -/
theorem anyonPairPhase_one (zⱼ zₖ : ℂ) :
    anyonPairPhase 1 zⱼ zₖ = (zⱼ - zₖ) / (‖zⱼ - zₖ‖ : ℂ) := by
  simp [anyonPairPhase]

/-- Magnetic vector potential `A(z) = Φ (-Im z, Re z)` in the relative coordinate `z = z₁ - z₂`
with flux `Φ` (in atomic units `e = ℏ = 1`, `Φ = α`). -/
noncomputable def magneticVectorPotential (Φ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (-Φ * z.im, Φ * z.re)

@[simp]
theorem magneticVectorPotential_apply (Φ : ℝ) (z : ℂ) :
    magneticVectorPotential Φ z = (-Φ * z.im, Φ * z.re) := by
  unfold magneticVectorPotential; rfl

/-- Norm squared of the magnetic vector potential satisfies `‖A(z)‖² = Φ² ‖z‖²`. -/
theorem normSq_magneticVectorPotential (Φ : ℝ) (z : ℂ) :
    (magneticVectorPotential Φ z).1 ^ 2 + (magneticVectorPotential Φ z).2 ^ 2 =
      Φ ^ 2 * ‖z‖ ^ 2 := by
  simp only [magneticVectorPotential_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Action of the two-anyon harmonic magnetic-gauge Hamiltonian (in atomic units `ℏ = m = ω = 1`)
on a factorized wavefunction `χ(Z) f(‖z‖)` depending on the center-of-mass coordinate `Z` and the
relative radius `ρ = ‖z‖ > 0`:
`(-1/4 Δ_Z + ‖Z‖²) χ(Z) · f(ρ) + χ(Z) · (-f''(ρ) - f'(ρ)/ρ + (α²/ρ² + ρ²/4) f(ρ))`. -/
noncomputable def magneticHamRadialAction (α : ℝ) (χ : ℂ → ℂ) (f : ℝ → ℝ) (Z : ℂ) (ρ : ℝ) : ℂ :=
  (-(1 / 4 : ℂ) * ((deriv (fun x : ℝ ↦ deriv (fun y : ℝ ↦ χ (⟨y, Z.im⟩)) x) Z.re) +
      (deriv (fun y : ℝ ↦ deriv (fun x : ℝ ↦ χ (⟨Z.re, x⟩)) y) Z.im)) +
      (‖Z‖ ^ 2 : ℝ) * χ Z) * (f ρ : ℂ) +
    χ Z * ((-deriv (deriv f) ρ - deriv f ρ / ρ + (α ^ 2 / ρ ^ 2 + ρ ^ 2 / 4) * f ρ : ℝ) : ℂ)

/-- Ground-state radial profile `ρ ↦ ρ^α exp(-ρ² / 4)` solves the relative harmonic magnetic-gauge
radial eigenvalue equation with energy `α + 1` for every `ρ > 0`. -/
theorem relativeRadialEigenEq_groundState (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let f : ℝ → ℝ := fun r ↦ r ^ α * Real.exp (-r ^ 2 / 4);
    -deriv (deriv f) ρ - deriv f ρ / ρ + (α ^ 2 / ρ ^ 2 + ρ ^ 2 / 4) * f ρ =
      (α + 1) * f ρ := by
  intro f
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hd1 : ∀ r : ℝ, 0 < r →
      HasDerivAt f ((α * r ^ (α - 1) - r ^ (α + 1) / 2) * Real.exp (-r ^ 2 / 4)) r := by
    intro r hr
    have hr_ne : r ≠ 0 := hr.ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * r ^ (α - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr_ne)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 4))
        (Real.exp (-r ^ 2 / 4) * (-2 * r / 4)) r := by
      have hpoly : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 4) (-2 * r / 4) r := by
        simpa [two_mul] using ((hasDerivAt_pow 2 r).neg.div_const 4)
      exact hpoly.exp
    convert h1.mul h2 using 1
    have hrpow : r ^ α * r = r ^ (α + 1) := by
      rw [Real.rpow_add hr, Real.rpow_one]
    calc
      (α * r ^ (α - 1) - r ^ (α + 1) / 2) * Real.exp (-r ^ 2 / 4)
        = (α * r ^ (α - 1) - r ^ α * r / 2) * Real.exp (-r ^ 2 / 4) := by rw [hrpow]
      _ = α * r ^ (α - 1) * Real.exp (-r ^ 2 / 4) +
            r ^ α * (Real.exp (-r ^ 2 / 4) * (-2 * r / 4)) := by ring
  have hderiv1 : deriv f =ᶠ[nhds ρ]
      fun r : ℝ ↦ (α * r ^ (α - 1) - r ^ (α + 1) / 2) * Real.exp (-r ^ 2 / 4) := by
    filter_upwards [eventually_gt_nhds hρ] with r hr
    exact (hd1 r hr).deriv
  have hd2_aux : HasDerivAt
      (fun r : ℝ ↦ (α * r ^ (α - 1) - r ^ (α + 1) / 2) * Real.exp (-r ^ 2 / 4))
      ((α * ((α - 1) * ρ ^ (α - 1 - 1)) - (α + 1) * ρ ^ (α + 1 - 1) / 2) *
          Real.exp (-ρ ^ 2 / 4) +
        (α * ρ ^ (α - 1) - ρ ^ (α + 1) / 2) * (Real.exp (-ρ ^ 2 / 4) * (-2 * ρ / 4))) ρ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (α - 1)) ((α - 1) * ρ ^ (α - 1 - 1)) ρ :=
      Real.hasDerivAt_rpow_const (Or.inl hρ_ne)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (α + 1)) ((α + 1) * ρ ^ (α + 1 - 1)) ρ :=
      Real.hasDerivAt_rpow_const (Or.inl hρ_ne)
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 4))
        (Real.exp (-ρ ^ 2 / 4) * (-2 * ρ / 4)) ρ := by
      have hpoly : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 4) (-2 * ρ / 4) ρ := by
        simpa [two_mul] using ((hasDerivAt_pow 2 ρ).neg.div_const 4)
      exact hpoly.exp
    exact ((h1.const_mul α).sub (h2.div_const 2)).mul h3
  have hd2 : deriv (deriv f) ρ =
      (α * ((α - 1) * ρ ^ (α - 1 - 1)) - (α + 1) * ρ ^ (α + 1 - 1) / 2) *
          Real.exp (-ρ ^ 2 / 4) +
        (α * ρ ^ (α - 1) - ρ ^ (α + 1) / 2) * (Real.exp (-ρ ^ 2 / 4) * (-2 * ρ / 4)) := by
    rw [hderiv1.deriv_eq]
    exact hd2_aux.deriv
  have hd1_val : deriv f ρ = (α * ρ ^ (α - 1) - ρ ^ (α + 1) / 2) * Real.exp (-ρ ^ 2 / 4) :=
    (hd1 ρ hρ).deriv
  have hr_m2 : ρ ^ (α - 1 - 1) = ρ ^ α / ρ ^ 2 := by
    have h1 : α - 1 - 1 = α - 2 := by ring
    rw [h1, Real.rpow_sub hρ, Real.rpow_two]
  have hr_m1 : ρ ^ (α - 1) = ρ ^ α / ρ := by
    rw [Real.rpow_sub hρ, Real.rpow_one]
  have hr_0 : ρ ^ (α + 1 - 1) = ρ ^ α := by
    have h1 : α + 1 - 1 = α := by ring
    rw [h1]
  have hr_p1 : ρ ^ (α + 1) = ρ ^ α * ρ := by
    rw [Real.rpow_add hρ, Real.rpow_one]
  rw [hd2, hd1_val]
  dsimp only [f]
  rw [hr_m2, hr_m1, hr_0, hr_p1]
  field_simp [hρ_ne]
  ring

/-- Center-of-mass Gaussian `Z ↦ exp(-‖Z‖²)` satisfies `(-1/4 Δ_Z + ‖Z‖²) χ(Z) = χ(Z)`. -/
theorem comGroundStateEigenEq (Z : ℂ) :
    let χ : ℂ → ℂ := fun W ↦ (Real.exp (-‖W‖ ^ 2) : ℂ);
    -(1 / 4 : ℂ) * ((deriv (fun x : ℝ ↦ deriv (fun y : ℝ ↦ χ (⟨y, Z.im⟩)) x) Z.re) +
      (deriv (fun y : ℝ ↦ deriv (fun x : ℝ ↦ χ (⟨Z.re, x⟩)) y) Z.im)) +
      (‖Z‖ ^ 2 : ℝ) * χ Z = χ Z := by
  intro χ
  have hnorm_re : ∀ x : ℝ, ‖(⟨x, Z.im⟩ : ℂ)‖ ^ 2 = x ^ 2 + Z.im ^ 2 := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hnorm_im : ∀ y : ℝ, ‖(⟨Z.re, y⟩ : ℂ)‖ ^ 2 = Z.re ^ 2 + y ^ 2 := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h_re_fn : (fun x : ℝ ↦ χ (⟨x, Z.im⟩)) =
      fun x : ℝ ↦ ((Real.exp (-(x ^ 2 + Z.im ^ 2)) : ℝ) : ℂ) := by
    ext x; dsimp only [χ]; rw [hnorm_re]
  have h_im_fn : (fun y : ℝ ↦ χ (⟨Z.re, y⟩)) =
      fun y : ℝ ↦ ((Real.exp (-(Z.re ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
    ext y; dsimp only [χ]; rw [hnorm_im]
  have h_d1_re : ∀ x : ℝ, deriv (fun y : ℝ ↦ ((Real.exp (-(y ^ 2 + Z.im ^ 2)) : ℝ) : ℂ)) x =
      (((-2 * x * Real.exp (-(x ^ 2 + Z.im ^ 2))) : ℝ) : ℂ) := by
    intro x
    have hpoly : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 + Z.im ^ 2)) (-2 * x) x := by
      convert ((hasDerivAt_pow 2 x).add_const (Z.im ^ 2)).neg using 1
      ring
    have hdc : HasDerivAt (fun y : ℝ ↦ ((Real.exp (-(y ^ 2 + Z.im ^ 2)) : ℝ) : ℂ))
        (((Real.exp (-(x ^ 2 + Z.im ^ 2)) * (-2 * x) : ℝ)) : ℂ) x :=
      hpoly.exp.ofReal_comp
    rw [hdc.deriv]
    push_cast
    ring
  have h_d2_re : deriv (fun x : ℝ ↦ deriv (fun y : ℝ ↦ χ (⟨y, Z.im⟩)) x) Z.re =
      ((((4 * Z.re ^ 2 - 2) * Real.exp (-(Z.re ^ 2 + Z.im ^ 2))) : ℝ) : ℂ) := by
    rw [h_re_fn]
    simp_rw [h_d1_re]
    have hd1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) Z.re := by
      simpa using (hasDerivAt_id Z.re).const_mul (-2 : ℝ)
    have hpoly : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 + Z.im ^ 2)) (-2 * Z.re) Z.re := by
      convert ((hasDerivAt_pow 2 Z.re).add_const (Z.im ^ 2)).neg using 1
      ring
    have hdc : HasDerivAt (fun x : ℝ ↦ (((-2 * x * Real.exp (-(x ^ 2 + Z.im ^ 2))) : ℝ) : ℂ))
        (((-2 * Real.exp (-(Z.re ^ 2 + Z.im ^ 2)) +
          (-2 * Z.re) * (Real.exp (-(Z.re ^ 2 + Z.im ^ 2)) * (-2 * Z.re)) : ℝ)) : ℂ) Z.re :=
      (hd1.mul hpoly.exp).ofReal_comp
    rw [hdc.deriv]
    push_cast
    ring
  have h_d1_im : ∀ y : ℝ, deriv (fun x : ℝ ↦ ((Real.exp (-(Z.re ^ 2 + x ^ 2)) : ℝ) : ℂ)) y =
      (((-2 * y * Real.exp (-(Z.re ^ 2 + y ^ 2))) : ℝ) : ℂ) := by
    intro y
    have hpoly : HasDerivAt (fun x : ℝ ↦ -(Z.re ^ 2 + x ^ 2)) (-2 * y) y := by
      convert ((hasDerivAt_pow 2 y).const_add (Z.re ^ 2)).neg using 1
      ring
    have hdc : HasDerivAt (fun x : ℝ ↦ ((Real.exp (-(Z.re ^ 2 + x ^ 2)) : ℝ) : ℂ))
        (((Real.exp (-(Z.re ^ 2 + y ^ 2)) * (-2 * y) : ℝ)) : ℂ) y :=
      hpoly.exp.ofReal_comp
    rw [hdc.deriv]
    push_cast
    ring
  have h_d2_im : deriv (fun y : ℝ ↦ deriv (fun x : ℝ ↦ χ (⟨Z.re, x⟩)) y) Z.im =
      ((((4 * Z.im ^ 2 - 2) * Real.exp (-(Z.re ^ 2 + Z.im ^ 2))) : ℝ) : ℂ) := by
    rw [h_im_fn]
    simp_rw [h_d1_im]
    have hd1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) Z.im := by
      simpa using (hasDerivAt_id Z.im).const_mul (-2 : ℝ)
    have hpoly : HasDerivAt (fun y : ℝ ↦ -(Z.re ^ 2 + y ^ 2)) (-2 * Z.im) Z.im := by
      convert ((hasDerivAt_pow 2 Z.im).const_add (Z.re ^ 2)).neg using 1
      ring
    have hdc : HasDerivAt (fun y : ℝ ↦ (((-2 * y * Real.exp (-(Z.re ^ 2 + y ^ 2))) : ℝ) : ℂ))
        (((-2 * Real.exp (-(Z.re ^ 2 + Z.im ^ 2)) +
          (-2 * Z.im) * (Real.exp (-(Z.re ^ 2 + Z.im ^ 2)) * (-2 * Z.im)) : ℝ)) : ℂ) Z.im :=
      (hd1.mul hpoly.exp).ofReal_comp
    rw [hdc.deriv]
    push_cast
    ring
  rw [h_d2_re, h_d2_im]
  have hZsq : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  dsimp only [χ]
  rw [hZsq]
  push_cast
  ring

/-- The product ground state `exp(-‖Z‖²) ρ^α exp(-ρ²/4)` is an exact eigenfunction of the
two-anyon harmonic magnetic-gauge Hamiltonian with ground-state energy `E₀(α) = 2 + α`. -/
theorem magneticHamRadialAction_groundState (α : ℝ) (Z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    let χ : ℂ → ℂ := fun W ↦ (Real.exp (-‖W‖ ^ 2) : ℂ);
    let f : ℝ → ℝ := fun r ↦ r ^ α * Real.exp (-r ^ 2 / 4);
    magneticHamRadialAction α χ f Z ρ = ((2 + α : ℝ) : ℂ) * (χ Z * (f ρ : ℂ)) := by
  intro χ f
  unfold magneticHamRadialAction
  have h1 := comGroundStateEigenEq Z
  have h2 := relativeRadialEigenEq_groundState α hρ
  dsimp only [χ, f] at h1 h2 ⊢
  rw [h1, h2]
  push_cast
  ring

/-- Normalization constant `𝒩_α = 1 / (π √(2^α Γ(α + 1)))` of the two-anyon ground state. -/
noncomputable def normConst (α : ℝ) : ℝ :=
  1 / (Real.pi * Real.sqrt ((2 : ℝ) ^ α * Real.Gamma (α + 1)))

@[simp]
theorem normConst_apply (α : ℝ) :
    normConst α = 1 / (Real.pi * Real.sqrt ((2 : ℝ) ^ α * Real.Gamma (α + 1))) := by
  unfold normConst; rfl

/-- Positivity of the normalization constant `𝒩_α` for all `α > -1`. -/
theorem normConst_pos {α : ℝ} (hα : -1 < α) : 0 < normConst α := by
  rw [normConst_apply]
  refine div_pos one_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr ?_))
  exact mul_pos (Real.rpow_pos_of_pos two_pos α) (Real.Gamma_pos_of_pos (by linarith))

/-- Square of the normalization constant `𝒩_α² = 1 / (π² 2^α Γ(α + 1))` for `α > -1`. -/
theorem normConst_sq {α : ℝ} (hα : -1 < α) :
    normConst α ^ 2 = 1 / (Real.pi ^ 2 * (2 : ℝ) ^ α * Real.Gamma (α + 1)) := by
  have hnonneg : 0 ≤ (2 : ℝ) ^ α * Real.Gamma (α + 1) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two α) (Real.Gamma_nonneg_of_nonneg (by linarith))
  rw [normConst_apply, div_pow, one_pow, mul_pow, Real.sq_sqrt hnonneg]
  ring

/-- Ground-state wavefunction of two free abelian anyons in a unit harmonic trap in the
boson magnetic gauge: `Ψ_B^{(α)}(z₁, z₂) = 𝒩_α ‖z₁ - z₂‖^α exp(-(‖z₁‖² + ‖z₂‖²) / 2)`. -/
noncomputable def groundStateBosonWavefunction (α : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (normConst α * ‖z₁ - z₂‖ ^ α * Real.exp (-(‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2) : ℝ)

@[simp]
theorem groundStateBosonWavefunction_apply (α : ℝ) (z₁ z₂ : ℂ) :
    groundStateBosonWavefunction α z₁ z₂ =
      (normConst α * ‖z₁ - z₂‖ ^ α * Real.exp (-(‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2) : ℝ) := by
  unfold groundStateBosonWavefunction; rfl

/-- Bosonic exchange symmetry `Ψ_B^{(α)}(z₂, z₁) = Ψ_B^{(α)}(z₁, z₂)`. -/
theorem groundStateBosonWavefunction_symm (α : ℝ) (z₁ z₂ : ℂ) :
    groundStateBosonWavefunction α z₂ z₁ = groundStateBosonWavefunction α z₁ z₂ := by
  simp only [groundStateBosonWavefunction_apply, norm_sub_rev]
  ring_nf

/-- Simultaneous rotational invariance `Ψ_B^{(α)}(e^{iφ} z₁, e^{iφ} z₂) = Ψ_B^{(α)}(z₁, z₂)`. -/
theorem groundStateBosonWavefunction_rot_inv (α φ : ℝ) (z₁ z₂ : ℂ) :
    groundStateBosonWavefunction α (Complex.exp (Complex.I * φ) * z₁)
      (Complex.exp (Complex.I * φ) * z₂) = groundStateBosonWavefunction α z₁ z₂ := by
  have hunit : ‖Complex.exp (Complex.I * φ)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hsub :
      ‖Complex.exp (Complex.I * φ) * z₁ - Complex.exp (Complex.I * φ) * z₂‖ = ‖z₁ - z₂‖ := by
    rw [← mul_sub, norm_mul, hunit, one_mul]
  simp [groundStateBosonWavefunction_apply, hsub, hunit]

/-- Product factorization of `Ψ_B^{(α)}` in center-of-mass and relative coordinates `(Z, z)`. -/
theorem groundStateBosonWavefunction_eq_com_rel (α : ℝ) (z₁ z₂ : ℂ) :
    groundStateBosonWavefunction α z₁ z₂ =
      ((normConst α * Real.exp (-‖comCoord z₁ z₂‖ ^ 2) *
        (‖relCoord z₁ z₂‖ ^ α * Real.exp (-‖relCoord z₁ z₂‖ ^ 2 / 4)) : ℝ) : ℂ) := by
  have hquad : -(‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2 =
      -‖comCoord z₁ z₂‖ ^ 2 + (-‖relCoord z₁ z₂‖ ^ 2 / 4) := by
    rw [normSq_add_normSq_eq_com_rel]
    ring
  simp only [groundStateBosonWavefunction_apply, relCoord_apply, hquad, Real.exp_add]
  congr 1
  ring

/-- Orthogonal center-of-mass / relative rotation
`(z₁, z₂) ↦ ((z₁ + z₂) / √2, (z₁ - z₂) / √2)` as a real linear isometry equivalence on
`WithLp 2 (ℂ × ℂ)`. -/
noncomputable def comRelOrthogonalEquiv : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) :=
  { toFun := fun p ↦ WithLp.toLp 2
      (((WithLp.ofLp p).1 + (WithLp.ofLp p).2) / (Real.sqrt 2 : ℂ),
       ((WithLp.ofLp p).1 - (WithLp.ofLp p).2) / (Real.sqrt 2 : ℂ))
    invFun := fun q ↦ WithLp.toLp 2
      (((WithLp.ofLp q).1 + (WithLp.ofLp q).2) / (Real.sqrt 2 : ℂ),
       ((WithLp.ofLp q).1 - (WithLp.ofLp q).2) / (Real.sqrt 2 : ℂ))
    map_add' := fun p q ↦ by
      apply WithLp.ofLp_injective
      ext <;> simp [add_div] <;> ring
    map_smul' := fun c p ↦ by
      apply WithLp.ofLp_injective
      ext <;> simp [Complex.real_smul] <;> ring
    left_inv := fun p ↦ by
      have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr two_pos
      have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
      apply WithLp.ofLp_injective
      ext
      · calc
          (((WithLp.ofLp p).1 + (WithLp.ofLp p).2) / (Real.sqrt 2 : ℂ) +
              ((WithLp.ofLp p).1 - (WithLp.ofLp p).2) / (Real.sqrt 2 : ℂ)) /
              (Real.sqrt 2 : ℂ)
            = (2 * (WithLp.ofLp p).1) / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
          _ = (WithLp.ofLp p).1 := by rw [hsq]; field_simp
      · calc
          (((WithLp.ofLp p).1 + (WithLp.ofLp p).2) / (Real.sqrt 2 : ℂ) -
              ((WithLp.ofLp p).1 - (WithLp.ofLp p).2) / (Real.sqrt 2 : ℂ)) /
              (Real.sqrt 2 : ℂ)
            = (2 * (WithLp.ofLp p).2) / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
          _ = (WithLp.ofLp p).2 := by rw [hsq]; field_simp
    right_inv := fun q ↦ by
      have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr two_pos
      have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
      apply WithLp.ofLp_injective
      ext
      · calc
          (((WithLp.ofLp q).1 + (WithLp.ofLp q).2) / (Real.sqrt 2 : ℂ) +
              ((WithLp.ofLp q).1 - (WithLp.ofLp q).2) / (Real.sqrt 2 : ℂ)) /
              (Real.sqrt 2 : ℂ)
            = (2 * (WithLp.ofLp q).1) / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
          _ = (WithLp.ofLp q).1 := by rw [hsq]; field_simp
      · calc
          (((WithLp.ofLp q).1 + (WithLp.ofLp q).2) / (Real.sqrt 2 : ℂ) -
              ((WithLp.ofLp q).1 - (WithLp.ofLp q).2) / (Real.sqrt 2 : ℂ)) /
              (Real.sqrt 2 : ℂ)
            = (2 * (WithLp.ofLp q).2) / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
          _ = (WithLp.ofLp q).2 := by rw [hsq]; field_simp
    norm_map' := fun p ↦ by
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      change ‖((WithLp.ofLp p).1 + (WithLp.ofLp p).2) / (Real.sqrt 2 : ℂ)‖ ^ 2 +
          ‖((WithLp.ofLp p).1 - (WithLp.ofLp p).2) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
        ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, hsq]
      have hpar : ‖(WithLp.ofLp p).1 + (WithLp.ofLp p).2‖ ^ 2 +
          ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2 =
          2 * (‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
        ring
      linarith }

/-- Volume-preserving equivalence `(z₁, z₂) ↦ ((z₁ + z₂) / √2, (z₁ - z₂) / √2)` on `ℂ × ℂ`. -/
theorem measurePreserving_orthogonalRot :
    MeasurePreserving
      (fun p : ℂ × ℂ ↦ ((p.1 + p.2) / (Real.sqrt 2 : ℂ), (p.1 - p.2) / (Real.sqrt 2 : ℂ)))
      volume volume := by
  have hcomp :
      (fun p : ℂ × ℂ ↦ ((p.1 + p.2) / (Real.sqrt 2 : ℂ), (p.1 - p.2) / (Real.sqrt 2 : ℂ))) =
        (@WithLp.ofLp 2 (ℂ × ℂ)) ∘ comRelOrthogonalEquiv ∘ (@WithLp.toLp 2 (ℂ × ℂ)) := by
    ext p <;> rfl
  rw [hcomp]
  exact (WithLp.volume_preserving_ofLp ℂ ℂ).comp
    (comRelOrthogonalEquiv.measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ))

/-- Exact `L²(ℂ²)` normalization `∬_{ℂ²} ‖Ψ_B^{(α)}(z₁, z₂)‖² dz₁ dz₂ = 1` for all `α > -1`. -/
theorem integral_normSq_groundStateBosonWavefunction {α : ℝ} (hα : -1 < α) :
    ∫ p : ℂ × ℂ, ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 = 1 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hnorm_eq : ∀ p : ℂ × ℂ, ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 =
      (normConst α ^ 2 * (2 : ℝ) ^ α) *
        ((‖(p.1 + p.2) / (Real.sqrt 2 : ℂ)‖ ^ (0 : ℝ) *
          Real.exp (-1 * ‖(p.1 + p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 : ℝ))) *
        (‖(p.1 - p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 * α) *
          Real.exp (-1 * ‖(p.1 - p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 : ℝ)))) := by
    intro p
    rw [groundStateBosonWavefunction_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hZ0 : ‖(p.1 + p.2) / (Real.sqrt 2 : ℂ)‖ ^ (0 : ℝ) = 1 := Real.rpow_zero _
    have hZ2 : ‖(p.1 + p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 : ℝ) =
        ‖p.1 + p.2‖ ^ 2 / 2 := by
      rw [Real.rpow_two, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, hsq]
    have hz2 : ‖(p.1 - p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 : ℝ) =
        ‖p.1 - p.2‖ ^ 2 / 2 := by
      rw [Real.rpow_two, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, hsq]
    have hzα : ‖p.1 - p.2‖ ^ (2 * α) =
        (2 : ℝ) ^ α * ‖(p.1 - p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 * α) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Real.div_rpow (norm_nonneg _) hs.le]
      have hr2 : Real.sqrt 2 ^ (2 * α) = (2 : ℝ) ^ α := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
        congr 1
        ring
      rw [hr2]
      have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
      field_simp [h2ne]
    have hsq_rpow : (‖p.1 - p.2‖ ^ α) ^ 2 = ‖p.1 - p.2‖ ^ (2 * α) := by
      rw [← Real.rpow_two (‖p.1 - p.2‖ ^ α), ← Real.rpow_mul (norm_nonneg _), mul_comm α 2]
    have hexp_split : Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) ^ 2 =
        Real.exp (-1 * (‖p.1 + p.2‖ ^ 2 / 2)) * Real.exp (-1 * (‖p.1 - p.2‖ ^ 2 / 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hpar : ‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 = 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
        ring
      linarith
    rw [hZ0, hZ2, hz2, mul_pow, mul_pow, hsq_rpow, hzα, hexp_split]
    ring
  simp_rw [hnorm_eq]
  have hchange :
      (∫ p : ℂ × ℂ, (normConst α ^ 2 * (2 : ℝ) ^ α) *
        ((‖(p.1 + p.2) / (Real.sqrt 2 : ℂ)‖ ^ (0 : ℝ) *
          Real.exp (-1 * ‖(p.1 + p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 : ℝ))) *
        (‖(p.1 - p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 * α) *
          Real.exp (-1 * ‖(p.1 - p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 : ℝ))))) =
      ∫ q : ℂ × ℂ, (normConst α ^ 2 * (2 : ℝ) ^ α) *
        ((‖q.1‖ ^ (0 : ℝ) * Real.exp (-1 * ‖q.1‖ ^ (2 : ℝ))) *
        (‖q.2‖ ^ (2 * α) * Real.exp (-1 * ‖q.2‖ ^ (2 : ℝ)))) := by
    let rot : (ℂ × ℂ) ≃ᵐ (ℂ × ℂ) :=
      (MeasurableEquiv.toLp 2 (ℂ × ℂ)).trans
        (comRelOrthogonalEquiv.toHomeomorph.toMeasurableEquiv.trans
          (MeasurableEquiv.toLp 2 (ℂ × ℂ)).symm)
    have hmp : MeasurePreserving rot volume volume := measurePreserving_orthogonalRot
    exact hmp.integral_comp'
      (fun q : ℂ × ℂ ↦ (normConst α ^ 2 * (2 : ℝ) ^ α) *
        ((‖q.1‖ ^ (0 : ℝ) * Real.exp (-1 * ‖q.1‖ ^ (2 : ℝ))) *
        (‖q.2‖ ^ (2 * α) * Real.exp (-1 * ‖q.2‖ ^ (2 : ℝ)))))
  rw [hchange, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul
      (fun x : ℂ ↦ ‖x‖ ^ (0 : ℝ) * Real.exp (-1 * ‖x‖ ^ (2 : ℝ)))
      (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * Real.exp (-1 * ‖y‖ ^ (2 : ℝ)))]
  have hZ_int := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hz_int := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * α) (b := 1)
    (by norm_num) (by linarith) (by norm_num)
  rw [hZ_int, hz_int, normConst_sq hα]
  have hZ_simp : (2 * Real.pi / 2) * (1 : ℝ) ^ (-(0 + 2) / (2 : ℝ)) *
      Real.Gamma ((0 + 2) / (2 : ℝ)) = Real.pi := by
    have h2 : ((0 + 2) / (2 : ℝ)) = 1 := by norm_num
    rw [Real.one_rpow, h2, Real.Gamma_one]
    ring
  have hz_simp : (2 * Real.pi / 2) * (1 : ℝ) ^ (-(2 * α + 2) / (2 : ℝ)) *
      Real.Gamma ((2 * α + 2) / (2 : ℝ)) = Real.pi * Real.Gamma (α + 1) := by
    have h2 : (2 * α + 2) / (2 : ℝ) = α + 1 := by ring
    rw [Real.one_rpow, h2]
    ring
  rw [hZ_simp, hz_simp]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
  have hG : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hpi, h2, hG]

/-- Ground-state wavefunction in the fermion magnetic gauge:
`Ψ_F^{(α)}(z₁, z₂) = 𝒩_α exp(i θ₁₂) ‖z₁ - z₂‖^α exp(-(‖z₁‖² + ‖z₂‖²) / 2)`, where
`θ₁₂ = arg z₁ - arg z₂`. -/
noncomputable def groundStateFermionWavefunction (α : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  Complex.exp (Complex.I * (Complex.arg z₁ - Complex.arg z₂)) *
    groundStateBosonWavefunction α z₁ z₂

@[simp]
theorem groundStateFermionWavefunction_apply (α : ℝ) (z₁ z₂ : ℂ) :
    groundStateFermionWavefunction α z₁ z₂ =
      Complex.exp (Complex.I * (Complex.arg z₁ - Complex.arg z₂)) *
        groundStateBosonWavefunction α z₁ z₂ := by
  unfold groundStateFermionWavefunction; rfl

/-- The fermion and boson magnetic-gauge ground states have identical modulus pointwise,
hence identical coalescence cusp order `‖z₁ - z₂‖^α` and unit `L²(ℂ²)` norm. -/
theorem norm_groundStateFermionWavefunction (α : ℝ) (z₁ z₂ : ℂ) :
    ‖groundStateFermionWavefunction α z₁ z₂‖ = ‖groundStateBosonWavefunction α z₁ z₂‖ := by
  have hunit : ‖Complex.exp (Complex.I * (Complex.arg z₁ - Complex.arg z₂))‖ = 1 := by
    have hcomm : Complex.I * ((Complex.arg z₁ : ℂ) - (Complex.arg z₂ : ℂ)) =
        (((Complex.arg z₁ - Complex.arg z₂ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hcomm, Complex.norm_exp_ofReal_mul_I]
  rw [groundStateFermionWavefunction_apply, norm_mul, hunit, one_mul]

/-- One-particle reduced density matrix (1RDM)
`γ(r, r') = ∫ r₂, Ψ(r, r₂) * conj (Ψ(r', r₂))` for a two-particle state `Ψ` on a measure space. -/
noncomputable def oneRDM {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Ψ : X → X → ℂ) (r r' : X) : ℂ :=
  ∫ r₂, Ψ r r₂ * starRingEnd ℂ (Ψ r' r₂) ∂μ

/-- A natural orbital `φ` with natural occupation number `ν` is an eigenfunction of the 1RDM
integral operator: `∫ r', γ(r, r') * φ(r') = ν * φ(r)`. -/
def isNaturalOrbital {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Ψ : X → X → ℂ) (φ : X → ℂ) (ν : ℂ) : Prop :=
  ∀ r : X, (∫ r', oneRDM μ Ψ r r' * φ r' ∂μ) = ν * φ r

/-- Homogeneous Fredholm integral equation of the second kind for a two-particle kernel `Ψ`:
`∫ r₂, Ψ(r₁, r₂) * φ(r₂) = σ * φ(r₁)`, with natural amplitude `σ`. -/
def isFredholmEigenfunction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Ψ : X → X → ℂ) (φ : X → ℂ) (σ : ℂ) : Prop :=
  ∀ r₁ : X, (∫ r₂, Ψ r₁ r₂ * φ r₂ ∂μ) = σ * φ r₁

/-- Löwdin–Shull theorem: if a real-valued symmetric two-particle wavefunction `Ψ` satisfies the
Fredholm eigenproblem with natural amplitude `σ`, then `φ` is a natural orbital of `Ψ` with
natural occupation number `ν = σ²`. -/
theorem isNaturalOrbital_of_fredholm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {Ψ : X → X → ℝ} {φ : X → ℂ} {σ : ℂ}
    (hsymm : ∀ r₁ r₂, Ψ r₁ r₂ = Ψ r₂ r₁)
    (hint : ∀ r, Integrable (fun p : X × X ↦ (Ψ r p.1 : ℂ) * ((Ψ p.1 p.2 : ℂ) * φ p.2))
      (μ.prod μ))
    (hfred : isFredholmEigenfunction μ (fun x y ↦ (Ψ x y : ℂ)) φ σ) :
    isNaturalOrbital μ (fun x y ↦ (Ψ x y : ℂ)) φ (σ ^ 2) := by
  intro r
  unfold oneRDM
  have hreal : ∀ r' r₂, (Ψ r r₂ : ℂ) * starRingEnd ℂ (Ψ r' r₂ : ℂ) =
      (Ψ r r₂ : ℂ) * (Ψ r₂ r' : ℂ) := by
    intro r' r₂
    rw [Complex.conj_ofReal, hsymm r' r₂]
  simp_rw [hreal]
  have hmul : ∀ r', (∫ r₂, (Ψ r r₂ : ℂ) * (Ψ r₂ r' : ℂ) ∂μ) * φ r' =
      ∫ r₂, (Ψ r r₂ : ℂ) * ((Ψ r₂ r' : ℂ) * φ r') ∂μ := by
    intro r'
    rw [← integral_mul_const]
    congr 1 with r₂
    ring
  simp_rw [hmul]
  rw [← integral_integral_swap (hint r)]
  have hinner : ∀ r₂, (∫ r', (Ψ r r₂ : ℂ) * ((Ψ r₂ r' : ℂ) * φ r') ∂μ) =
      (Ψ r r₂ : ℂ) * (σ * φ r₂) := by
    intro r₂
    rw [integral_const_mul, hfred r₂]
  simp_rw [hinner]
  have hpull : (∫ r₂, (Ψ r r₂ : ℂ) * (σ * φ r₂) ∂μ) =
      σ * ∫ r₂, (Ψ r r₂ : ℂ) * φ r₂ ∂μ := by
    rw [← integral_const_mul]
    congr 1 with r₂
    ring
  rw [hpull, hfred r]
  ring

/-- The two-dimensional Fredholm integral equation for the ground state of two free anyons in
the boson magnetic gauge. -/
def bosonGroundStateFredholm (α : ℝ) (φ : ℂ → ℂ) (σ : ℂ) : Prop :=
  isFredholmEigenfunction volume (groundStateBosonWavefunction α) φ σ

/-- Fixed-angular-momentum natural orbital `\phi_{nl}(z) = e^{i l \theta} \psi_{nl}(r) e^{-r^2 / 2}`
in angular momentum sector `l : ℤ`. -/
noncomputable def sectorOrbital (l : ℤ) (ψ : ℝ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * l * Complex.arg z) * ψ ‖z‖ * (Real.exp (-‖z‖ ^ 2 / 2) : ℝ)

@[simp]
theorem sectorOrbital_apply (l : ℤ) (ψ : ℝ → ℂ) (z : ℂ) :
    sectorOrbital l ψ z =
      Complex.exp (Complex.I * l * Complex.arg z) * ψ ‖z‖ * (Real.exp (-‖z‖ ^ 2 / 2) : ℝ) := by
  unfold sectorOrbital; rfl

/-- Exact `L²(ℂ²)` unit normalization of the fermion-gauge wavefunction `Ψ_F^{(α)}` for
`α > -1`. -/
theorem integral_normSq_groundStateFermionWavefunction {α : ℝ} (hα : -1 < α) :
    ∫ p : ℂ × ℂ, ‖groundStateFermionWavefunction α p.1 p.2‖ ^ 2 = 1 := by
  simp_rw [norm_groundStateFermionWavefunction]
  exact integral_normSq_groundStateBosonWavefunction hα

/-- Point-flux Aharonov–Bohm vector potential `A_AB(z) = Φ / |z|² (-Im z, Re z)` in the relative
coordinate `z = z₁ - z₂`, whose squared magnitude `Φ² / |z|²` produces the `α² / ρ²`
centrifugal term in the relative magnetic Hamiltonian. -/
noncomputable def aharonovBohmVectorPotential (Φ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (-Φ * z.im / ‖z‖ ^ 2, Φ * z.re / ‖z‖ ^ 2)

@[simp]
theorem aharonovBohmVectorPotential_apply (Φ : ℝ) (z : ℂ) :
    aharonovBohmVectorPotential Φ z = (-Φ * z.im / ‖z‖ ^ 2, Φ * z.re / ‖z‖ ^ 2) := by
  unfold aharonovBohmVectorPotential; rfl

/-- Squared norm of the point-flux vector potential satisfies `‖A_AB(z)‖² = Φ² / ‖z‖²` for
`z ≠ 0`. -/
theorem normSq_aharonovBohmVectorPotential (Φ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (aharonovBohmVectorPotential Φ z).1 ^ 2 + (aharonovBohmVectorPotential Φ z).2 ^ 2 =
      Φ ^ 2 / ‖z‖ ^ 2 := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [aharonovBohmVectorPotential_apply]
  field_simp [hzn]
  linear_combination -Φ ^ 2 * hsq

/-- Erratum verification for Section 2 (Eq. (7)): with the printed linear-in-`z` vector potential
`A(z) = α (-Im z, Re z)` (`‖A(z)‖² = α² ρ²`) in place of `A_AB(z)` (`‖A_AB(z)‖² = α² / ρ²`),
the ground-state profile `f(ρ) = ρ^α exp(-ρ² / 4)` fails the relative radial eigenvalue equation at
`ρ = 2` whenever `α ≠ 0`. -/
theorem erratum_magneticVectorPotential_eigenEq {α : ℝ} (hα : α ≠ 0) :
    let f : ℝ → ℝ := fun r ↦ r ^ α * Real.exp (-r ^ 2 / 4);
    -deriv (deriv f) 2 - deriv f 2 / 2 + (α ^ 2 * 2 ^ 2 + 2 ^ 2 / 4) * f 2 ≠
      (α + 1) * f 2 := by
  intro f
  have htrue := relativeRadialEigenEq_groundState α (by norm_num : (0 : ℝ) < 2)
  dsimp only [f] at htrue ⊢
  intro hbad
  have hdiff : (α ^ 2 * 2 ^ 2 - α ^ 2 / 2 ^ 2) * (2 ^ α * Real.exp (-2 ^ 2 / 4)) = 0 := by
    linarith
  have hpos : 0 < 2 ^ α * Real.exp (-2 ^ 2 / 4) :=
    mul_pos (Real.rpow_pos_of_pos two_pos α) (Real.exp_pos _)
  have hαsq : α ^ 2 * (15 / 4 : ℝ) = 0 := by
    have h1 := (mul_eq_zero.mp hdiff).resolve_right hpos.ne'
    linarith
  exact hα (sq_eq_zero_iff.mp (by linarith : α ^ 2 = 0))

/-- Antisymmetric fermion-gauge ground-state wavefunction obtained by replacing `e^{i(θ₁ - θ₂)}`
with the relative-coordinate fermionic phase `(z₁ - z₂) / ‖z₁ - z₂‖`. -/
noncomputable def antisymGroundStateFermionWavefunction (α : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ((z₁ - z₂) / (‖z₁ - z₂‖ : ℂ)) * groundStateBosonWavefunction α z₁ z₂

@[simp]
theorem antisymGroundStateFermionWavefunction_apply (α : ℝ) (z₁ z₂ : ℂ) :
    antisymGroundStateFermionWavefunction α z₁ z₂ =
      ((z₁ - z₂) / (‖z₁ - z₂‖ : ℂ)) * groundStateBosonWavefunction α z₁ z₂ := by
  unfold antisymGroundStateFermionWavefunction; rfl

/-- Particle-exchange antisymmetry of `antisymGroundStateFermionWavefunction`. -/
theorem antisymGroundStateFermionWavefunction_swap (α : ℝ) (z₁ z₂ : ℂ) :
    antisymGroundStateFermionWavefunction α z₂ z₁ =
      -antisymGroundStateFermionWavefunction α z₁ z₂ := by
  rw [antisymGroundStateFermionWavefunction_apply, antisymGroundStateFermionWavefunction_apply,
    groundStateBosonWavefunction_symm, norm_sub_rev]
  ring

/-- Modulus equality `‖antisymGroundStateFermionWavefunction α z₁ z₂‖ = ‖Ψ_B^{(α)}(z₁, z₂)‖` for
`z₁ ≠ z₂`. -/
theorem norm_antisymGroundStateFermionWavefunction (α : ℝ) {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    ‖antisymGroundStateFermionWavefunction α z₁ z₂‖ =
      ‖groundStateBosonWavefunction α z₁ z₂‖ := by
  have hn : ‖z₁ - z₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [antisymGroundStateFermionWavefunction_apply, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self hn, one_mul]

/-- Erratum verification for Section 6: literal `groundStateFermionWavefunction` using
`θ₁₂ = arg z₁ - arg z₂` is symmetric and nonvanishing at `(2, 1)`, hence fails fermionic exchange
antisymmetry `Ψ(z₂, z₁) = -Ψ(z₁, z₂)`. -/
theorem erratum_fermionGauge_not_antisymmetric {α : ℝ} (hα : -1 < α) :
    groundStateFermionWavefunction α 2 1 = groundStateFermionWavefunction α 1 2 ∧
      groundStateFermionWavefunction α 2 1 ≠ -groundStateFermionWavefunction α 1 2 := by
  have ha1 : Complex.arg (1 : ℂ) = 0 := by simp
  have ha2 : Complex.arg (2 : ℂ) = 0 := by simp
  have h1 : groundStateFermionWavefunction α 2 1 = groundStateBosonWavefunction α 2 1 := by
    rw [groundStateFermionWavefunction_apply, ha2, ha1, sub_self, mul_zero, Complex.exp_zero,
      one_mul]
  have h2 : groundStateFermionWavefunction α 1 2 = groundStateBosonWavefunction α 2 1 := by
    rw [groundStateFermionWavefunction_apply, ha1, ha2, sub_self, mul_zero, Complex.exp_zero,
      one_mul, groundStateBosonWavefunction_symm]
  rw [h1, h2]
  refine ⟨rfl, fun heq ↦ ?_⟩
  have hzero : groundStateBosonWavefunction α (2 : ℂ) (1 : ℂ) = 0 := by
    have hsum : (2 : ℂ) * groundStateBosonWavefunction α 2 1 = 0 := by
      calc (2 : ℂ) * groundStateBosonWavefunction α 2 1
          = groundStateBosonWavefunction α 2 1 + groundStateBosonWavefunction α 2 1 := by ring
        _ = groundStateBosonWavefunction α 2 1 + (-groundStateBosonWavefunction α 2 1) := by
          conv_rhs => rhs; rw [← heq]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  rw [groundStateBosonWavefunction_apply] at hzero
  have hreal : normConst α * ‖(2 : ℂ) - (1 : ℂ)‖ ^ α *
      Real.exp (-(‖(2 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) / 2) = 0 := Complex.ofReal_eq_zero.mp hzero
  have hpos : 0 < normConst α * ‖(2 : ℂ) - (1 : ℂ)‖ ^ α *
      Real.exp (-(‖(2 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) / 2) := by
    have hn := normConst_pos hα
    have hdiff : (0 : ℝ) < ‖(2 : ℂ) - (1 : ℂ)‖ := by norm_num
    exact mul_pos (mul_pos hn (Real.rpow_pos_of_pos hdiff α)) (Real.exp_pos _)
  linarith

/-- Erratum verification for Section 2 prose (`V_{external} = (z₁² + z₂²) / 2` in place of
`(‖z₁‖² + ‖z₂‖²) / 2`): for `z₁ = z₂ = 1 + i`, `(z₁² + z₂²) / 2 = 2 i ≠ 2 = (‖z₁‖² + ‖z₂‖²) / 2`,
so `(z₁² + z₂²) / 2` is complex-valued rather than the isotropic harmonic trap `(‖z₁‖² + ‖z₂‖²) / 2`
used in `magneticHamRadialAction`. -/
theorem erratum_harmonicPotential_complex_vs_modulus :
    (((1 + Complex.I) ^ 2 + (1 + Complex.I) ^ 2) / 2 : ℂ) ≠
      (((‖1 + Complex.I‖ ^ 2 + ‖1 + Complex.I‖ ^ 2) / 2 : ℝ) : ℂ) := by
  have hnorm : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  rw [hnorm]
  intro heq
  have him := congrArg Complex.im heq
  norm_num [sq, Complex.I_sq] at him

end

end Papers.arxiv_2309_14023
