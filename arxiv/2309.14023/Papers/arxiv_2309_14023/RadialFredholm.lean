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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2309_14023.Wavefunction

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Beta
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Angular-Momentum Sector Reduction, Chebyshev Expansion, and Cusp Asymptotics

Formalization of Section 3, Part 1 (, Eqs. `\eqref{eq:natorbform}`–
`\eqref{eq:I_asymp_cusp}`) from Cioslowski, Brown, and Maciążek, *Natural orbitals and their
occupation numbers for free anyons in the magnetic gauge* (`arXiv:2309.14023v1`).

## Source correspondence

* : `sectorOrbital_inner_eq_radial`.
* : `radialFredholmKernel`, `radialFredholmKernel_apply`,
  `radialFredholmEquation`, `bosonGroundStateFredholm_sectorOrbital_iff`.
* : `chebyshevRelDistCoeff`,
  `cos_natCast_mul_eq_sum_chebyshevRelDistCoeff`, `chebyshevRelDistCoeff_zero`,
  `chebyshevRelDistCoeff_zero_self`, `radialFredholmEquation_chebyshev`.
* , : `hypergeom2F1Real`,
  `hypergeomAngularGTilde`, `hypergeomAngularG`, `hypergeomAngularG_symm`,
  `hypergeomAngularG_smul`, `hypergeomAngularG_eq_two_mul_tilde`,
  `integral_rpow_cos_eq_pi_mul_hypergeomAngularG`.
* , : `hypergeomAngularGTilde_asymptotic`,
  `hypergeomAngularG_asymptotic`, `cuspCouplingConst`, `cuspCouplingConst_eq`,
  `cuspFredholmEquation`, `cuspCouplingConstTrue`, `cuspFredholmEquationTrue`.

## Formalization Notes

* ,  (Eqs. (20)–(21)): the prose claims only the
  first term `\tilde G_\beta` of `G_\beta` contributes to the `r_1 = r_2` cusp, whereas by Pfaff's
  transformation both terms are equal (`hypergeomAngularG_eq_two_mul_tilde`), giving true
  cusp coupling constant `2 \mathcal{B}(\alpha)` (`erratum_secondTerm_cusp_nonzero`).
-/

namespace Papers.arxiv_2309_14023

open scoped Real ComplexConjugate Asymptotics Topology
open MeasureTheory Set Filter

public section

/-! ### Fixed-`l` sector ansatz and radial inner product -/

/-- Two-dimensional `L²(ℂ)` inner product of two sector orbitals reduces to the weighted radial
integral and sector orthogonality `\delta_{l_1, l_2}`. -/
theorem sectorOrbital_inner_eq_radial (l₁ l₂ : ℤ) (ψ₁ ψ₂ : ℝ → ℝ) :
    (∫ z : ℂ, starRingEnd ℂ (sectorOrbital l₁ (fun r ↦ (ψ₁ r : ℂ)) z) *
        sectorOrbital l₂ (fun r ↦ (ψ₂ r : ℂ)) z) =
      if l₁ = l₂ then
        ((2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * ψ₁ r * ψ₂ r * Real.exp (-r ^ 2) : ℝ) : ℂ)
      else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 •
      (starRingEnd ℂ (sectorOrbital l₁ (fun r ↦ (ψ₁ r : ℂ)) (Complex.polarCoord.symm p)) *
        sectorOrbital l₂ (fun r ↦ (ψ₂ r : ℂ)) (Complex.polarCoord.symm p)))
      (fun p : ℝ × ℝ ↦ ((p.1 * ψ₁ p.1 * ψ₂ p.1 * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
        Complex.exp (((l₂ - l₁ : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro p hp
    have hp' := Complex.polarCoord.right_inv (by rw [Complex.polarCoord_target]; exact hp)
    rw [Complex.polarCoord_apply] at hp'
    simp only [sectorOrbital_apply, (Prod.mk.inj hp').1, (Prod.mk.inj hp').2, Complex.real_smul,
      map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_intCast]
    have ha : Complex.exp (-Complex.I * (l₁ : ℂ) * (p.2 : ℂ)) *
        Complex.exp (Complex.I * (l₂ : ℂ) * (p.2 : ℂ)) =
        Complex.exp (((l₂ - l₁ : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hr : Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.1 ^ 2 / 2) = Real.exp (-p.1 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (p.1 : ℂ) * ((Complex.exp (-Complex.I * (l₁ : ℂ) * (p.2 : ℂ)) * (ψ₁ p.1 : ℂ) *
            ((Real.exp (-p.1 ^ 2 / 2) : ℝ) : ℂ)) * (Complex.exp (Complex.I * (l₂ : ℂ) * (p.2 : ℂ)) *
            (ψ₂ p.1 : ℂ) * ((Real.exp (-p.1 ^ 2 / 2) : ℝ) : ℂ)))
        = (p.1 : ℂ) * (ψ₁ p.1 : ℂ) * (ψ₂ p.1 : ℂ) *
            ((Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.1 ^ 2 / 2) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (l₁ : ℂ) * (p.2 : ℂ)) *
              Complex.exp (Complex.I * (l₂ : ℂ) * (p.2 : ℂ))) := by push_cast; ring
      _ = _ := by rw [hr, ha]; push_cast; ring
  have hint_rad : (∫ x in Ioi (0 : ℝ), ((x * ψ₁ x * ψ₂ x * Real.exp (-x ^ 2) : ℝ) : ℂ)) =
      ((∫ x in Ioi (0 : ℝ), x * ψ₁ x * ψ₂ x * Real.exp (-x ^ 2) : ℝ) : ℂ) := integral_ofReal
  have hang : (∫ θ in Ioo (-Real.pi) Real.pi,
      Complex.exp (((l₂ - l₁ : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
      if l₂ - l₁ = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simpa [Complex.ofReal_mul] using TauCeti.integral_cexp_intCast_mul_mul_I (l₂ - l₁)
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (fun r : ℝ ↦ ((r * ψ₁ r * ψ₂ r * Real.exp (-r ^ 2) : ℝ) : ℂ))
      (fun θ : ℝ ↦ Complex.exp (((l₂ - l₁ : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      (Ioi 0) (Ioo (-Real.pi) Real.pi), hint_rad, hang]
  by_cases h : l₁ = l₂
  · subst h; simp only [sub_self, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  · simp [h, sub_ne_zero.mpr (Ne.symm h)]

/-! ### Fixed-`l` radial Fredholm integral equation -/

/-- Radial Fredholm integral kernel in angular momentum sector `l`. -/
noncomputable def radialFredholmKernel (α : ℝ) (l : ℤ) (r₁ r₂ : ℝ) : ℝ :=
  normConst α * r₂ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.cos (l * θ) * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2)) *
    Real.exp (-r₂ ^ 2)

@[simp]
theorem radialFredholmKernel_apply (α : ℝ) (l : ℤ) (r₁ r₂ : ℝ) :
    radialFredholmKernel α l r₁ r₂ =
      normConst α * r₂ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (l * θ) * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2)) *
        Real.exp (-r₂ ^ 2) := by
  unfold radialFredholmKernel; rfl

/-- Fixed-`l` radial homogeneous Fredholm equation of the second kind. -/
def radialFredholmEquation (α : ℝ) (l : ℤ) (ψ : ℝ → ℝ) (σ : ℝ) : Prop :=
  ∀ r₁ : ℝ, 0 < r₁ → normConst α * ∫ r₂ in Ioi (0 : ℝ),
    r₂ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos (l * θ) * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2)) *
      Real.exp (-r₂ ^ 2) * ψ r₂ = σ * ψ r₁

private lemma polar_distSq_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂) (θ : ℝ) :
    0 < r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ := by
  have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * r₁ * r₂) (Real.cos_le_one θ)
  have hsq : 0 < (r₁ - r₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); nlinarith

private lemma norm_sub_polarCoord_rpow (z₁ : ℂ) (p : ℝ × ℝ) (α : ℝ) :
    ‖z₁ - Complex.polarCoord.symm p‖ ^ α =
      (‖z₁‖ ^ 2 + p.1 ^ 2 - 2 * ‖z₁‖ * p.1 * Real.cos (Complex.arg z₁ - p.2)) ^ (α / 2) := by
  have hz₁ := (Complex.norm_mul_exp_arg_mul_I z₁).symm
  have hz₂ : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsq : ‖z₁ - Complex.polarCoord.symm p‖ ^ 2 =
      ‖z₁‖ ^ 2 + p.1 ^ 2 - 2 * ‖z₁‖ * p.1 * Real.cos (Complex.arg z₁ - p.2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; conv_lhs => rw [hz₁, hz₂]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, Real.cos_sub]
    linear_combination ‖z₁‖ ^ 2 * Real.sin_sq_add_cos_sq (Complex.arg z₁) +
      p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
  rw [← hsq, ← Real.rpow_natCast ‖z₁ - Complex.polarCoord.symm p‖ 2,
    ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, show (2 : ℝ) * (α / 2) = α by ring]

private lemma integral_rpow_cos_mul_cexp_neg (α : ℝ) (l : ℤ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ((r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2) : ℝ) *
        Complex.exp (-Complex.I * l * θ)) = ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (l * θ) * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2) : ℝ) : ℂ) := by
  let h : ℝ → ℝ := fun θ ↦ (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2)
  have hcont : Continuous h := (by fun_prop : Continuous fun θ : ℝ ↦
    r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ).rpow_const
    (fun θ ↦ Or.inl (polar_distSq_pos hr₁ hr₂ hne θ).ne')
  have hsin_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((l : ℝ) * θ) * h θ) = 0 := by
    have hrefl := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.sin ((l : ℝ) * θ) * h θ) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at hrefl
    have hodd : ∀ θ : ℝ, Real.sin ((l : ℝ) * (2 * Real.pi - θ)) * h (2 * Real.pi - θ) =
        -(Real.sin ((l : ℝ) * θ) * h θ) := fun θ ↦ by
      have hh : h (2 * Real.pi - θ) = h θ := by dsimp [h]; rw [Real.cos_two_pi_sub]
      rw [hh, show (l : ℝ) * (2 * Real.pi - θ) = -((l : ℝ) * θ) + (l : ℤ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_mul]
    simp_rw [hodd, intervalIntegral.integral_neg] at hrefl; linarith
  have hcC : IntervalIntegrable (fun θ ↦ ((Real.cos ((l : ℝ) * θ) * h θ : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := (Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((l : ℝ) * θ)).mul hcont)
      ).intervalIntegrable _ _
  have hsC : IntervalIntegrable (fun θ ↦ Complex.I * ((Real.sin ((l : ℝ) * θ) * h θ : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := (continuous_const.mul (Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.sin ((l : ℝ) * θ)).mul hcont))).intervalIntegrable _ _
  have hexp : (fun θ : ℝ ↦ ((h θ : ℂ) * Complex.exp (-Complex.I * l * θ))) = fun θ ↦
      ((Real.cos ((l : ℝ) * θ) * h θ : ℝ) : ℂ) -
        Complex.I * ((Real.sin ((l : ℝ) * θ) * h θ : ℝ) : ℂ) := by
    ext θ; rw [show -Complex.I * (l : ℂ) * (θ : ℂ) = (((-((l : ℝ) * θ) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), ((h θ : ℂ) * Complex.exp (-Complex.I * l * θ))) = _
  rw [hexp, intervalIntegral.integral_sub hcC hsC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin_zero]; simp [h]

/-- Equivalence between the two-dimensional ground-state Fredholm integral equation
`\eqref{eq:main}` on a sector orbital `\phi_{l, \psi}(z)` away from the origin (`z_1 \ne 0`) and
the one-dimensional radial Fredholm equation `\eqref{eq:fredholm_l}`. -/
theorem bosonGroundStateFredholm_sectorOrbital_iff {α : ℝ} {l : ℤ} {ψ : ℝ → ℝ} {σ : ℝ}
    (hint : ∀ z₁ : ℂ, z₁ ≠ 0 → IntegrableOn
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) *
        (groundStateBosonWavefunction α z₁ (Complex.polarCoord.symm p) *
          sectorOrbital l (fun r ↦ (ψ r : ℂ)) (Complex.polarCoord.symm p)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) :
    (∀ z₁ : ℂ, z₁ ≠ 0 → (∫ z₂ : ℂ, groundStateBosonWavefunction α z₁ z₂ *
          sectorOrbital l (fun r ↦ (ψ r : ℂ)) z₂) =
        (σ : ℂ) * sectorOrbital l (fun r ↦ (ψ r : ℂ)) z₁) ↔
      radialFredholmEquation α l ψ σ := by
  have hpoint : ∀ z₁ : ℂ, z₁ ≠ 0 →
      (∫ z₂ : ℂ, groundStateBosonWavefunction α z₁ z₂ * sectorOrbital l (fun r ↦ (ψ r : ℂ)) z₂) =
      Complex.exp (Complex.I * l * Complex.arg z₁) * ((Real.exp (-‖z₁‖ ^ 2 / 2) : ℝ) : ℂ) *
        ((normConst α * ∫ r₂ in Ioi (0 : ℝ), r₂ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos (l * θ) * (‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos θ) ^ (α / 2)) *
          Real.exp (-r₂ ^ 2) * ψ r₂ : ℝ) : ℂ) := by
    intro z₁ hz₁; rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    let pre : ℂ := Complex.exp (Complex.I * l * Complex.arg z₁) *
      ((Real.exp (-‖z₁‖ ^ 2 / 2) : ℝ) : ℂ)
    let F : ℝ × ℝ → ℂ := fun p ↦
      (pre * ((normConst α * p.1 * Real.exp (-p.1 ^ 2) * ψ p.1 : ℝ) : ℂ)) *
        (((‖z₁‖ ^ 2 + p.1 ^ 2 - 2 * ‖z₁‖ * p.1 *
          Real.cos (Complex.arg z₁ - p.2)) ^ (α / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * l * (Complex.arg z₁ - p.2))
    have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 •
          (groundStateBosonWavefunction α z₁ (Complex.polarCoord.symm p) *
            sectorOrbital l (fun r ↦ (ψ r : ℂ)) (Complex.polarCoord.symm p)))
        F (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
      intro p hp
      have hp' := Complex.polarCoord.right_inv (by rw [Complex.polarCoord_target]; exact hp)
      rw [Complex.polarCoord_apply] at hp'; simp_rw [Complex.real_smul]
      rw [groundStateBosonWavefunction_apply, sectorOrbital_apply, (Prod.mk.inj hp').1,
        (Prod.mk.inj hp').2, norm_sub_polarCoord_rpow z₁ p α]
      have hr : Real.exp (-(‖z₁‖ ^ 2 + p.1 ^ 2) / 2) * Real.exp (-p.1 ^ 2 / 2) =
          Real.exp (-‖z₁‖ ^ 2 / 2) * Real.exp (-p.1 ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have ha : Complex.exp (Complex.I * (l : ℂ) * (p.2 : ℂ)) =
          Complex.exp (Complex.I * (l : ℂ) * (Complex.arg z₁ : ℂ)) *
            Complex.exp (-Complex.I * (l : ℂ) * ((Complex.arg z₁ : ℂ) - (p.2 : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; ring
      dsimp only [F, pre]
      calc (p.1 : ℂ) * (((normConst α * (‖z₁‖ ^ 2 + p.1 ^ 2 - 2 * ‖z₁‖ * p.1 *
            Real.cos (Complex.arg z₁ - p.2)) ^ (α / 2) *
          Real.exp (-(‖z₁‖ ^ 2 + p.1 ^ 2) / 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (l : ℂ) * (p.2 : ℂ)) * (ψ p.1 : ℂ) *
            ((Real.exp (-p.1 ^ 2 / 2) : ℝ) : ℂ)))
        = (p.1 : ℂ) * (normConst α : ℂ) * (((‖z₁‖ ^ 2 + p.1 ^ 2 - 2 * ‖z₁‖ * p.1 *
            Real.cos (Complex.arg z₁ - p.2)) ^ (α / 2) : ℝ) : ℂ) * (ψ p.1 : ℂ) *
          ((Real.exp (-(‖z₁‖ ^ 2 + p.1 ^ 2) / 2) * Real.exp (-p.1 ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (l : ℂ) * (p.2 : ℂ)) := by push_cast; ring
      _ = _ := by rw [hr, ha]; push_cast; ring
    have hint_prod : IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
        (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod ℝ ℝ] using
        (hint z₁ hz₁).congr_fun hcongr (measurableSet_Ioi.prod measurableSet_Ioo)
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
      Measure.volume_eq_prod ℝ ℝ, setIntegral_prod F hint_prod]
    have hae : ∀ᵐ r₂ ∂volume.restrict (Ioi (0 : ℝ)),
        (∫ θ₂ in Ioo (-Real.pi) Real.pi, F (r₂, θ₂)) =
        pre * ((normConst α * (r₂ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos (l * θ) * (‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos θ) ^ (α / 2)) *
          Real.exp (-r₂ ^ 2) * ψ r₂) : ℝ) : ℂ) := by
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ r₂ ∂volume, r₂ ≠ ‖z₁‖),
        ae_restrict_mem measurableSet_Ioi] with r₂ hne hr₂
      dsimp only [F]; simp_rw [mul_assoc (pre * _), integral_const_mul]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      let g : ℝ → ℂ := fun θ ↦
        (((‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos θ) ^ (α / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * l * θ)
      have hsub := intervalIntegral.integral_comp_sub_left g (Complex.arg z₁)
        (a := -Real.pi) (b := Real.pi)
      have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
        dsimp [g]; rw [Real.cos_add_two_pi, show Complex.exp (-Complex.I * (l : ℂ) *
          ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ)) by
            rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-l, by push_cast; ring⟩]
      have hshift := hper.intervalIntegral_add_eq (Complex.arg z₁ - Real.pi) 0
      rw [show Complex.arg z₁ - Real.pi + 2 * Real.pi = Complex.arg z₁ + Real.pi by ring,
        zero_add] at hshift; rw [sub_neg_eq_add] at hsub
      rw [show (fun θ₂ : ℝ ↦
          (((‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos (Complex.arg z₁ - θ₂)) ^
            (α / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * l * (Complex.arg z₁ - θ₂))) =
        fun θ₂ : ℝ ↦ g (Complex.arg z₁ - θ₂) by ext θ₂; dsimp [g]; push_cast; ring,
        hsub, hshift, integral_rpow_cos_mul_cexp_neg α l (norm_pos_iff.mpr hz₁) hr₂ (Ne.symm hne)]
      push_cast; ring
    have hint_real : (∫ r₂ in Ioi (0 : ℝ), ((normConst α * (r₂ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (l * θ) * (‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos θ) ^ (α / 2)) *
        Real.exp (-r₂ ^ 2) * ψ r₂) : ℝ) : ℂ)) =
        ((∫ r₂ in Ioi (0 : ℝ), normConst α * (r₂ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos (l * θ) * (‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos θ) ^ (α / 2)) *
          Real.exp (-r₂ ^ 2) * ψ r₂) : ℝ) : ℂ) := integral_ofReal
    rw [integral_congr_ae hae, integral_const_mul, hint_real, integral_const_mul]
  constructor
  · intro h2d r₁ hr₁; have hz₁ : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hnorm : ‖(r₁ : ℂ)‖ = r₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₁.le]
    have h := h2d (r₁ : ℂ) hz₁
    rw [hpoint (r₁ : ℂ) hz₁, sectorOrbital_apply] at h; simp only [hnorm] at h
    rw [show (σ : ℂ) * (Complex.exp (Complex.I * l * Complex.arg (r₁ : ℂ)) * (ψ r₁ : ℂ) *
          ((Real.exp (-r₁ ^ 2 / 2) : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * l * Complex.arg (r₁ : ℂ)) *
          ((Real.exp (-r₁ ^ 2 / 2) : ℝ) : ℂ)) * ((σ * ψ r₁ : ℝ) : ℂ) by push_cast; ring] at h
    exact Complex.ofReal_inj.mp (mul_left_cancel₀
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')) h)
  · intro h1d z₁ hz₁
    rw [hpoint z₁ hz₁, h1d ‖z₁‖ (norm_pos_iff.mpr hz₁), sectorOrbital_apply]; push_cast; ring

/-! ### Chebyshev polynomial expansion -/

/-- Expansion coefficients `a_p^{(l)}(r_1, r_2)` (`0 \le p \le 2l`) expressing `\cos(l\theta)` as a
polynomial in `r_1^2 + r_2^2 - 2 r_1 r_2 \cos\theta`. -/
noncomputable def chebyshevRelDistCoeff (l p : ℕ) (r₁ r₂ : ℝ) : ℝ :=
  ((Polynomial.Chebyshev.T ℝ l).comp (Polynomial.C ((r₁ ^ 2 + r₂ ^ 2) / (2 * r₁ * r₂)) -
    Polynomial.C (1 / (2 * r₁ * r₂)) * Polynomial.X)).coeff p

@[simp]
theorem chebyshevRelDistCoeff_apply (l p : ℕ) (r₁ r₂ : ℝ) :
    chebyshevRelDistCoeff l p r₁ r₂ =
      ((Polynomial.Chebyshev.T ℝ l).comp (Polynomial.C ((r₁ ^ 2 + r₂ ^ 2) / (2 * r₁ * r₂)) -
        Polynomial.C (1 / (2 * r₁ * r₂)) * Polynomial.X)).coeff p := by
  unfold chebyshevRelDistCoeff; rfl

/-- Finite Chebyshev polynomial expansion of `\cos(l\theta)` in powers of
`r_1^2 + r_2^2 - 2 r_1 r_2 \cos\theta` for `r_1, r_2 > 0`. -/
theorem cos_natCast_mul_eq_sum_chebyshevRelDistCoeff (l : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (θ : ℝ) :
    Real.cos ((l : ℝ) * θ) = ∑ p ∈ Finset.range (2 * l + 1),
      chebyshevRelDistCoeff l p r₁ r₂ * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ p := by
  let q : Polynomial ℝ := Polynomial.C ((r₁ ^ 2 + r₂ ^ 2) / (2 * r₁ * r₂)) -
    Polynomial.C (1 / (2 * r₁ * r₂)) * Polynomial.X
  have hdeg_q : q.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by rw [Polynomial.natDegree_C]; exact zero_le_one)
      (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])))
  have hdeg_P : ((Polynomial.Chebyshev.T ℝ l).comp q).natDegree < 2 * l + 1 := by
    have h1 := (Polynomial.natDegree_comp_le (p := Polynomial.Chebyshev.T ℝ l) (q := q))
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast] at h1
    have h2 : l * q.natDegree ≤ l * 1 := Nat.mul_le_mul_left l hdeg_q; omega
  have heval_q : q.eval (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) = Real.cos θ := by
    simp only [q, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    field_simp [show 2 * r₁ * r₂ ≠ 0 by positivity]; ring
  rw [show Real.cos ((l : ℝ) * θ) =
      ((Polynomial.Chebyshev.T ℝ l).comp q).eval (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) by
      rw [Polynomial.eval_comp, heval_q]
      exact (Polynomial.Chebyshev.T_real_cos (n := (l : ℤ)) (θ := θ)).symm,
    Polynomial.eval_eq_sum_range' hdeg_P]; rfl

/-- Constant-term coefficient `a_0^{(l)}(r_1, r_2) = T_l((r_1^2 + r_2^2) / (2 r_1 r_2))`. -/
theorem chebyshevRelDistCoeff_zero (l : ℕ) (r₁ r₂ : ℝ) :
    chebyshevRelDistCoeff l 0 r₁ r₂ =
      (Polynomial.Chebyshev.T ℝ l).eval ((r₁ ^ 2 + r₂ ^ 2) / (2 * r₁ * r₂)) := by
  rw [chebyshevRelDistCoeff_apply, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp

/-- Diagonal evaluation `a_0^{(l)}(r_1, r_1) = T_l(1) = 1` for `r_1 > 0`. -/
theorem chebyshevRelDistCoeff_zero_self (l : ℕ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    chebyshevRelDistCoeff l 0 r₁ r₁ = 1 := by
  rw [chebyshevRelDistCoeff_zero, show (r₁ ^ 2 + r₁ ^ 2) / (2 * r₁ * r₁) = 1 by
    field_simp [hr₁.ne']; ring, Polynomial.Chebyshev.T_eval_one]

/-- Substitution of the finite Chebyshev expansion into the fixed-`l` radial Fredholm integral
equation. -/
theorem radialFredholmEquation_chebyshev {α : ℝ} (l : ℕ) {ψ : ℝ → ℝ} {σ : ℝ}
    (hint : ∀ r₁ : ℝ, 0 < r₁ → ∀ p ∈ Finset.range (2 * l + 1),
      IntegrableOn (fun r₂ : ℝ ↦ r₂ * chebyshevRelDistCoeff l p r₁ r₂ * Real.exp (-r₂ ^ 2) * ψ r₂ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2 + (p : ℝ)))) (Ioi (0 : ℝ))) :
    radialFredholmEquation α (l : ℤ) ψ σ ↔ ∀ r₁ : ℝ, 0 < r₁ →
      normConst α * ∑ p ∈ Finset.range (2 * l + 1), ∫ r₂ in Ioi (0 : ℝ),
        r₂ * chebyshevRelDistCoeff l p r₁ r₂ * Real.exp (-r₂ ^ 2) * ψ r₂ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2 + (p : ℝ))) = σ * ψ r₁ := by
  unfold radialFredholmEquation; refine forall₂_congr fun r₁ hr₁ ↦ ?_
  have hae : ∀ᵐ r₂ ∂volume.restrict (Ioi (0 : ℝ)),
      r₂ * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((l : ℤ) * θ) *
          (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2)) * Real.exp (-r₂ ^ 2) * ψ r₂ =
      ∑ p ∈ Finset.range (2 * l + 1),
        r₂ * chebyshevRelDistCoeff l p r₁ r₂ * Real.exp (-r₂ ^ 2) * ψ r₂ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2 + (p : ℝ))) := by
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ r₂ ∂volume, r₂ ≠ r₁),
      ae_restrict_mem measurableSet_Ioi] with r₂ hne hr₂
    have hpos := polar_distSq_pos hr₁ (hr₂ : 0 < r₂) hne.symm
    have hexp : ∀ θ : ℝ, Real.cos ((l : ℤ) * θ) *
        (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2) =
        ∑ p ∈ Finset.range (2 * l + 1), chebyshevRelDistCoeff l p r₁ r₂ *
          (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2 + (p : ℝ)) := fun θ ↦ by
      rw [Int.cast_natCast, cos_natCast_mul_eq_sum_chebyshevRelDistCoeff l hr₁ hr₂ θ,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_assoc, ← Real.rpow_natCast _ p, ← Real.rpow_add (hpos θ)]; congr 2; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum (f := fun p θ ↦ chebyshevRelDistCoeff l p r₁ r₂ *
      (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2 + (p : ℝ))) (fun p _ ↦
      (continuous_const.mul ((by fun_prop : Continuous fun θ : ℝ ↦
        r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ).rpow_const
        (fun θ ↦ Or.inl (hpos θ).ne'))).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [integral_congr_ae hae, integral_finsetSum _ (hint r₁ hr₁)]

/-! ### Hypergeometric evaluation of the relative-angle integral -/

/-- Real analytic continuation of `_2F_1(a, b; c; x)` to `x < 1` via Pfaff's transformation
`(1 - x)^{-b} _2F_1(c - a, b; c; x / (x - 1))` for `x < 0`. -/
noncomputable def hypergeom2F1Real (a b c x : ℝ) : ℝ :=
  if x < 0 then (1 - x) ^ (-b) * ordinaryHypergeometric (c - a) b c (x / (x - 1))
  else ordinaryHypergeometric a b c x

@[simp]
theorem hypergeom2F1Real_apply (a b c x : ℝ) :
    hypergeom2F1Real a b c x = if x < 0 then
      (1 - x) ^ (-b) * ordinaryHypergeometric (c - a) b c (x / (x - 1))
    else ordinaryHypergeometric a b c x := by
  unfold hypergeom2F1Real; rfl

/-- First hypergeometric term `\tilde G_\beta(r_1, r_2)` carrying the coalescence cusp around
`r_1 = r_2`. -/
noncomputable def hypergeomAngularGTilde (β r₁ r₂ : ℝ) : ℝ :=
  |r₁ - r₂| ^ β * hypergeom2F1Real (1 / 2) (-β / 2) 1 (-4 * r₁ * r₂ / (r₁ - r₂) ^ 2)

@[simp]
theorem hypergeomAngularGTilde_apply (β r₁ r₂ : ℝ) :
    hypergeomAngularGTilde β r₁ r₂ =
      |r₁ - r₂| ^ β * hypergeom2F1Real (1 / 2) (-β / 2) 1 (-4 * r₁ * r₂ / (r₁ - r₂) ^ 2) := by
  unfold hypergeomAngularGTilde; rfl

/-- Hypergeometric angular kernel `G_\beta(r_1, r_2)`. -/
noncomputable def hypergeomAngularG (β r₁ r₂ : ℝ) : ℝ :=
  hypergeomAngularGTilde β r₁ r₂ +
    (r₁ + r₂) ^ β * hypergeom2F1Real (1 / 2) (-β / 2) 1 (4 * r₁ * r₂ / (r₁ + r₂) ^ 2)

@[simp]
theorem hypergeomAngularG_apply (β r₁ r₂ : ℝ) :
    hypergeomAngularG β r₁ r₂ = hypergeomAngularGTilde β r₁ r₂ +
      (r₁ + r₂) ^ β * hypergeom2F1Real (1 / 2) (-β / 2) 1 (4 * r₁ * r₂ / (r₁ + r₂) ^ 2) := by
  unfold hypergeomAngularG; rfl

/-- Symmetry `G_\beta(r_1, r_2) = G_\beta(r_2, r_1)`. -/
theorem hypergeomAngularG_symm (β r₁ r₂ : ℝ) :
    hypergeomAngularG β r₁ r₂ = hypergeomAngularG β r₂ r₁ := by
  simp only [hypergeomAngularG_apply, hypergeomAngularGTilde_apply, abs_sub_comm]; ring_nf

/-- Positive homogeneity `G_\beta(c r_1, c r_2) = c^\beta G_\beta(r_1, r_2)` for `c > 0` and
`r_1, r_2 \ge 0`. -/
theorem hypergeomAngularG_smul {β r₁ r₂ c : ℝ} (hc : 0 < c) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    hypergeomAngularG β (c * r₁) (c * r₂) = c ^ β * hypergeomAngularG β r₁ r₂ := by
  have habs : |c * r₁ - c * r₂| ^ β = c ^ β * |r₁ - r₂| ^ β := by
    rw [show |c * r₁ - c * r₂| = c * |r₁ - r₂| by rw [← mul_sub, abs_mul, abs_of_pos hc],
      Real.mul_rpow hc.le (abs_nonneg _)]
  have hsum : (c * r₁ + c * r₂) ^ β = c ^ β * (r₁ + r₂) ^ β := by
    rw [show c * r₁ + c * r₂ = c * (r₁ + r₂) by ring, Real.mul_rpow hc.le (add_nonneg hr₁ hr₂)]
  have harg1 : -4 * (c * r₁) * (c * r₂) / (c * r₁ - c * r₂) ^ 2 = -4 * r₁ * r₂ / (r₁ - r₂) ^ 2 := by
    by_cases h : r₁ = r₂
    · simp [h]
    · field_simp [hc.ne', sub_ne_zero.mpr h]
  have harg2 : 4 * (c * r₁) * (c * r₂) / (c * r₁ + c * r₂) ^ 2 = 4 * r₁ * r₂ / (r₁ + r₂) ^ 2 := by
    by_cases h0 : r₁ + r₂ = 0
    · simp [show r₁ = 0 by linarith]
    · field_simp [hc.ne', h0]
  simp only [hypergeomAngularG_apply, hypergeomAngularGTilde_apply, habs, hsum, harg1, harg2]; ring

private lemma hypergeomAngularGTilde_eq_second {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hne : r₁ ≠ r₂) (β : ℝ) : hypergeomAngularGTilde β r₁ r₂ = (r₁ + r₂) ^ β *
      ordinaryHypergeometric (1 / 2 : ℝ) (-β / 2) 1 (4 * r₁ * r₂ / (r₁ + r₂) ^ 2) := by
  let zMinus : ℝ := -4 * r₁ * r₂ / (r₁ - r₂) ^ 2
  have hdiff_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  have hden2 : -(r₁ * r₂ * 2) - r₁ ^ 2 - r₂ ^ 2 ≠ 0 := by linarith [sq_pos_of_pos (add_pos hr₁ hr₂)]
  have hzMinus_neg : zMinus < 0 := div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_ne_zero hdiff_ne)
  have h1_sub : 1 - zMinus = (r₁ + r₂) ^ 2 / (r₁ - r₂) ^ 2 := by
    dsimp [zMinus]; field_simp [hdiff_ne]; ring
  have hpfaff : zMinus / (zMinus - 1) = 4 * r₁ * r₂ / (r₁ + r₂) ^ 2 := by
    dsimp [zMinus]; field_simp [hdiff_ne, hden2]
    rw [show -(4 * r₁ * r₂) - (r₁ - r₂) ^ 2 = -((r₁ + r₂) ^ 2) by ring, div_neg,
      div_self (pow_ne_zero 2 (by positivity)), neg_neg]
  rw [hypergeomAngularGTilde_apply, hypergeom2F1Real_apply,
    ite_eq_left_iff.mpr fun h ↦ (h hzMinus_neg).elim, h1_sub, hpfaff, neg_div, neg_neg,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.div_rpow (sq_nonneg _) (sq_nonneg _),
    ← Real.rpow_natCast (r₁ + r₂) 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num; ring, ← sq_abs (r₁ - r₂),
    ← Real.rpow_natCast |r₁ - r₂| 2, ← Real.rpow_mul (abs_nonneg _),
    show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num; ring]
  field_simp [(Real.rpow_pos_of_pos (abs_pos.mpr hdiff_ne) β).ne']

/-- Exact evaluation of the relative-angle integral in terms of `G_\beta(r_1, r_2)`. -/
theorem integral_rpow_cos_eq_pi_mul_hypergeomAngularG {r₁ r₂ β : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (β / 2)) =
      Real.pi * hypergeomAngularG β r₁ r₂ := by
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun θ : ℝ ↦ (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (β / 2)) volume a b := fun a b ↦
    ((by fun_prop : Continuous fun θ : ℝ ↦ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ).rpow_const
      (fun θ ↦ Or.inl (polar_distSq_pos hr₁ hr₂ hne θ).ne')).intervalIntegrable a b
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (β / 2)) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (β / 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 Real.pi) (hint Real.pi (2 * Real.pi))]
    have hrefl := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (β / 2))
      (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hrefl
    simp_rw [Real.cos_two_pi_sub] at hrefl; rw [← hrefl]; ring
  let zPlus : ℝ := 4 * r₁ * r₂ / (r₁ + r₂) ^ 2
  have hzPlus_pos : 0 < zPlus := by dsimp [zPlus]; positivity
  have hzPlus_lt_one : zPlus < 1 := by
    dsimp [zPlus]; rw [div_lt_one (by positivity)]
    have hsq : 0 < (r₁ - r₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); nlinarith
  have hpi_int : (∫ θ in (0 : ℝ)..Real.pi,
      (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (β / 2)) =
      Real.pi * ((r₁ + r₂) ^ β * ordinaryHypergeometric (1 / 2 : ℝ) (-β / 2) 1 zPlus) := by
    have hrefl := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (β / 2))
      Real.pi (a := 0) (b := Real.pi)
    rw [sub_zero, sub_self] at hrefl; rw [← hrefl]
    have hrew : ∀ θ : ℝ, (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (Real.pi - θ)) ^ (β / 2) =
        (r₁ + r₂) ^ β * (1 - zPlus * Real.sin (θ / 2) ^ 2) ^ (β / 2) := fun θ ↦ by
      have hcos : Real.cos (Real.pi - θ) = 2 * Real.sin (θ / 2) ^ 2 - 1 := by
        rw [Real.cos_pi_sub]; have h2 := Real.cos_two_mul (θ / 2)
        have hsq := Real.sin_sq_add_cos_sq (θ / 2)
        rw [mul_div_cancel₀ θ two_ne_zero] at h2; linarith
      have hid : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (Real.pi - θ) =
          (r₁ + r₂) ^ 2 * (1 - zPlus * Real.sin (θ / 2) ^ 2) := by
        rw [hcos]; dsimp [zPlus]; field_simp [show r₁ + r₂ ≠ 0 by positivity]; ring
      rw [hid, Real.mul_rpow (sq_nonneg _) (by have := Real.sin_sq_le_one (θ / 2); nlinarith),
        ← Real.rpow_natCast (r₁ + r₂) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num; ring]
    have hell := TauCeti.integral_one_sub_mul_sin_sq_rpow_neg_eq_ordinaryHypergeometric
      (a := -β / 2) (by rw [abs_of_pos hzPlus_pos]; exact hzPlus_lt_one)
    have hdiv := intervalIntegral.integral_comp_div
      (fun θ : ℝ ↦ (1 - zPlus * Real.sin θ ^ 2) ^ (β / 2)) two_ne_zero (a := 0) (b := Real.pi)
    rw [zero_div, smul_eq_mul] at hdiv; rw [show -(-β / 2) = β / 2 by ring] at hell
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    rw [hdiv, hell, ordinaryHypergeometric_symm]; ring
  rw [hsplit, hpi_int, hypergeomAngularG_apply, hypergeomAngularGTilde_eq_second hr₁ hr₂ hne β,
    hypergeom2F1Real_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hzPlus_pos.le h).elim]; ring

/-! ### Cusp expansion  and leading cusp equation  -/

private lemma beta_eq_gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

private lemma gamma_neg_half_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.Gamma (-β / 2) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ by
  cases m with
  | zero => norm_num at hm; linarith
  | succ k => push_cast at hm; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith

private lemma strictMonoOn_sin_half :
    StrictMonoOn (fun θ : ℝ ↦ Real.sin (θ / 2)) (Icc (0 : ℝ) Real.pi) := fun a ha b hb hab ↦ by
  have hpi := Real.pi_pos
  exact Real.strictMonoOn_sin
    (⟨by linarith [ha.1], by linarith [ha.2]⟩ : a / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (⟨by linarith [hb.1], by linarith [hb.2]⟩ : b / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (by linarith)

private lemma image_Ioo_pi_of_strictMono {φ : ℝ → ℝ} (M : ℝ)
    (hmono : StrictMonoOn φ (Icc 0 Real.pi)) (hcont : ContinuousOn φ (Icc 0 Real.pi))
    (h0 : φ 0 = 0) (h1 : φ Real.pi = M) : φ '' Ioo (0 : ℝ) Real.pi = Ioo (0 : ℝ) M := by
  refine Subset.antisymm (fun _ ⟨θ, hθ, hφ⟩ ↦ hφ ▸
    ⟨h0 ▸ hmono (left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self hθ) hθ.1,
     h1 ▸ hmono (Ioo_subset_Icc_self hθ) (right_mem_Icc.mpr Real.pi_pos.le) hθ.2⟩) (fun x hx ↦ ?_)
  have hivt := intermediate_value_Ioo Real.pi_pos.le hcont; rw [h0, h1] at hivt; exact hivt hx

private lemma integral_rpow_sin_half_sq {β : ℝ} (hβ : -1 < β) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.sin (θ / 2) ^ 2) ^ (β / 2)) =
      Real.sqrt Real.pi * Real.Gamma ((1 + β) / 2) / Real.Gamma (1 + β / 2) := by
  have hpi := Real.pi_pos; let φ : ℝ → ℝ := fun θ ↦ Real.sin (θ / 2) ^ 2
  have hmono : StrictMonoOn φ (Icc (0 : ℝ) Real.pi) := fun a ha b hb hab ↦ sq_lt_sq.mpr (by
    have hlt := strictMonoOn_sin_half ha hb hab
    rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [ha.1]) (by linarith [ha.2])),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hb.1]) (by linarith [hb.2]))])
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt φ (Real.sin (θ / 2) * Real.cos (θ / 2)) (Ioo (0 : ℝ) Real.pi) θ :=
    fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
      convert (h1.pow 2).hasDerivWithinAt using 1; ring
  have hsub : (∫ θ in (0 : ℝ)..Real.pi, (φ θ) ^ (β / 2)) =
      ∫ x in Ioo (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) * x ^ (β / 2) := by
    rw [← image_Ioo_pi_of_strictMono 1 hmono (by fun_prop) (by simp [φ]) (by simp [φ]),
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
        (hmono.injOn.mono Ioo_subset_Icc_self),
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
      (⟨by linarith [hθ.1], by linarith [hθ.2]⟩ : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    have hs_inv : (φ θ) ^ (-(1 / 2 : ℝ)) = (Real.sin (θ / 2))⁻¹ := by
      dsimp [φ]; rw [← Real.rpow_natCast (Real.sin (θ / 2)) 2, ← Real.rpow_mul hsin_pos.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hc_inv : (1 - φ θ) ^ (-(1 / 2 : ℝ)) = (Real.cos (θ / 2))⁻¹ := by
      rw [show 1 - φ θ = Real.cos (θ / 2) ^ 2 by
          dsimp [φ]; linarith [Real.sin_sq_add_cos_sq (θ / 2)],
        ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hcos_pos.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [smul_eq_mul, abs_of_pos (mul_pos hsin_pos hcos_pos), hs_inv, hc_inv]
    dsimp only [φ]; field_simp [hsin_pos.ne', hcos_pos.ne']
  have hcongr_beta : EqOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) * x ^ (β / 2))
      (fun x : ℝ ↦ x ^ ((1 + β) / 2 - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) (Ioo (0 : ℝ) 1) :=
    fun x hx ↦ by dsimp only; rw [mul_right_comm, ← Real.rpow_add hx.1,
      show -(1 / 2 : ℝ) + β / 2 = (1 + β) / 2 - 1 by ring,
      show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num]
  change (∫ θ in (0 : ℝ)..Real.pi, (φ θ) ^ (β / 2)) = _
  rw [hsub, setIntegral_congr_fun measurableSet_Ioo hcongr_beta,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow
      (a := (1 + β) / 2) (b := 1 / 2) (by linarith) (by norm_num),
    beta_eq_gamma_div (by linarith) (by norm_num), Real.Gamma_one_half_eq,
    show (1 + β) / 2 + 1 / 2 = 1 + β / 2 by ring, mul_comm (Real.Gamma ((1 + β) / 2))]

private lemma rpow_mul_taylor_bound {β r₁ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr₁ : 0 < r₁) :
    ∃ C > 0, ∀ r₂ ∈ Icc (r₁ / 2) (3 * r₁ / 2),
      |(r₁ * r₂) ^ (β / 2) - (r₁ ^ β - (β / 2) * r₁ ^ (β - 1) * (r₁ - r₂))| ≤
        C * (r₁ - r₂) ^ 2 := by
  let f : ℝ → ℝ := fun r ↦ r₁ ^ (β / 2) * r ^ (β / 2)
  let f' : ℝ → ℝ := fun r ↦ (β / 2) * r₁ ^ (β / 2) * r ^ (β / 2 - 1)
  let f'' : ℝ → ℝ := fun r ↦ (β / 2) * (β / 2 - 1) * r₁ ^ (β / 2) * r ^ (β / 2 - 2)
  let M : ℝ := |(β / 2) * (β / 2 - 1)| * r₁ ^ (β / 2) * (r₁ / 2) ^ (β / 2 - 2) + 1
  refine ⟨M, by positivity, fun r₂ hr₂ ↦ ?_⟩
  have hsub_seg : uIcc r₁ r₂ ⊆ Icc (r₁ / 2) (3 * r₁ / 2) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ hr₂
  have hb_diff : ∀ r ∈ uIcc r₁ r₂, ‖f' r - f' r₁‖ ≤ M * |r₁ - r₂| := fun r hr ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
      (fun x hx ↦ by
        have hd := (((Real.hasDerivAt_rpow_const (p := β / 2 - 1)
          (Or.inl (by linarith [hx.1] : x ≠ 0))).const_mul ((β / 2) * r₁ ^ (β / 2)))
          ).hasDerivWithinAt (s := Icc (r₁ / 2) (3 * r₁ / 2))
        convert hd using 1)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hr₁ _),
          abs_of_pos (Real.rpow_pos_of_pos (by linarith [hx.1]) _)]
        simp only [mul_assoc, mul_left_comm (r₁ ^ (β / 2))]
        rw [← mul_assoc, ← abs_mul, ← mul_assoc, show β / 2 - 1 - 1 = β / 2 - 2 by ring]
        have hmul := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos
            (by linarith : 0 < r₁ / 2) hx.1 (by linarith : β / 2 - 2 ≤ 0))
          (by positivity : 0 ≤ |(β / 2) * (β / 2 - 1)| * r₁ ^ (β / 2))
        dsimp [M]; linarith)
      (convex_Icc _ _) (⟨by linarith, by linarith⟩ : r₁ ∈ Icc (r₁ / 2) (3 * r₁ / 2))
      (hsub_seg hr)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm r r₁] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ M))
    rcases le_total r₁ r₂ with hle | hge
    · rw [uIcc_of_le hle] at hr; rw [abs_of_nonpos (by linarith [hr.1]),
        abs_of_nonpos (by linarith)]; linarith [hr.2]
    · rw [uIcc_of_ge hge] at hr; rw [abs_of_nonneg (by linarith [hr.2]),
        abs_of_nonneg (by linarith)]; linarith [hr.1]
  have hg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ by
      have hd1 : HasDerivWithinAt f (f' r) (Icc (r₁ / 2) (3 * r₁ / 2)) r := by
        have hd := (((Real.hasDerivAt_rpow_const (p := β / 2)
          (Or.inl (by linarith [(hsub_seg hr).1] : r ≠ 0))).const_mul (r₁ ^ (β / 2))
          ).hasDerivWithinAt (s := Icc (r₁ / 2) (3 * r₁ / 2)))
        convert hd using 1; dsimp [f']; ring
      exact ((hd1.mono hsub_seg).sub_const (f r₁)).sub
        (by simpa using ((hasDerivAt_id r).sub_const r₁).const_mul (f' r₁) :
          HasDerivAt (fun x : ℝ ↦ f' r₁ * (x - r₁)) (f' r₁) r).hasDerivWithinAt)
    hb_diff (convex_uIcc r₁ r₂) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, Pi.sub_apply, sub_self, mul_zero, sub_zero] at hg
  have hf1 : f r₁ = r₁ ^ β := by
    dsimp [f]; rw [← Real.rpow_add hr₁, show β / 2 + β / 2 = β by ring]
  have hfp1 : f' r₁ = (β / 2) * r₁ ^ (β - 1) := by
    dsimp [f']; rw [mul_assoc, ← Real.rpow_add hr₁, show β / 2 + (β / 2 - 1) = β - 1 by ring]
  have hf2 : f r₂ = (r₁ * r₂) ^ (β / 2) := by
    dsimp [f]; rw [Real.mul_rpow hr₁.le (by linarith [hr₂.1])]
  rw [hf1, hfp1, hf2, mul_assoc M, abs_sub_comm r₂ r₁, ← sq, sq_abs] at hg
  convert hg using 2; ring

private lemma rpow_one_add_sq_bounds {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) :
    0 ≤ (1 + x ^ 2) ^ (β / 2) - x ^ β ∧ (1 + x ^ 2) ^ (β / 2) - x ^ β ≤ 1 ∧
      (1 + x ^ 2) ^ (β / 2) - x ^ β ≤ (β / 2) * x ^ (β - 2) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx.ne'
  have hxβ : x ^ β = (x ^ 2) ^ (β / 2) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
      show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num; ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [hxβ]; exact sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  · have h := Real.rpow_add_le_add_rpow zero_le_one hx2.le (by positivity) (by linarith : β / 2 ≤ 1)
    rw [Real.one_rpow, ← hxβ] at h; linarith
  · have h_bern : ∀ u : ℝ, 0 ≤ u → (1 + u) ^ (β / 2) ≤ 1 + (β / 2) * u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | hupos
      · simp
      · let ψ : ℝ → ℝ := fun t ↦ 1 + (β / 2) * t - (1 + t) ^ (β / 2)
        have hd_open : ∀ t ∈ interior (Icc (0 : ℝ) u),
            HasDerivWithinAt ψ ((β / 2) * (1 - (1 + t) ^ (β / 2 - 1))) (interior (Icc 0 u)) t := by
          rw [interior_Icc]; intro t ht
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 + (β / 2) * s) (β / 2) t := by
            simpa using ((hasDerivAt_id t).const_mul (β / 2)).const_add 1
          have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (β / 2))
              ((β / 2) * (1 + t) ^ (β / 2 - 1)) t := by
            simpa using ((hasDerivAt_id t).const_add 1).rpow_const (p := β / 2)
              (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))
          exact (h1.sub h2).hasDerivWithinAt.congr_deriv (by ring)
        have hnn_open : ∀ t ∈ interior (Icc (0 : ℝ) u),
            0 ≤ (β / 2) * (1 - (1 + t) ^ (β / 2 - 1)) := by
          rw [interior_Icc]; intro t ht
          have hle := Real.rpow_le_rpow_of_nonpos zero_lt_one
            (by linarith [ht.1] : (1 : ℝ) ≤ 1 + t) (by linarith : β / 2 - 1 ≤ 0)
          rw [Real.one_rpow] at hle; exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
        have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
          (by fun_prop : ContinuousOn ψ (Icc 0 u)) hd_open hnn_open
        have h0 : ψ 0 = 0 := by simp [ψ]
        have hle := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
        dsimp [ψ] at h0 hle; linarith
    have hfac : (1 + x ^ 2) ^ (β / 2) = x ^ β * (1 + x ^ (-2 : ℝ)) ^ (β / 2) := by
      rw [hxβ, ← Real.mul_rpow hx2.le (by positivity), mul_add, mul_one,
        ← Real.rpow_natCast x 2, ← Real.rpow_add hx,
        show ((2 : ℕ) : ℝ) + (-2 : ℝ) = 0 by norm_num, Real.rpow_zero, add_comm]
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_left
      (h_bern (x ^ (-2 : ℝ)) (by positivity)) (Real.rpow_nonneg hx.le β)
    have hp : x ^ β * ((β / 2) * x ^ (-2 : ℝ)) = (β / 2) * x ^ (β - 2) := by
      rw [mul_left_comm, ← Real.rpow_add hx]; ring_nf
    linarith

private lemma integrableOn_rpow_one_add_sq_sub {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (β / 2) - x ^ β) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_,
    ((integrableOn_Ioi_rpow_of_lt (by linarith : β - 2 < -1) zero_lt_one).const_mul (β / 2)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨h1, h2, _⟩ := rpow_one_add_sq_bounds hβ0 hβ1 hx.1
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨h1, _, h3⟩ := rpow_one_add_sq_bounds hβ0 hβ1 (lt_trans zero_lt_one hx)
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]

private lemma integral_one_add_sq_rpow_sub_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∫ x in Ioi (0 : ℝ), ((1 + x ^ 2) ^ (β / 2) - x ^ β)) =
      Real.sqrt Real.pi * Real.Gamma (-(1 + β) / 2) / (2 * Real.Gamma (-β / 2)) := by
  let G : ℝ → ℝ := fun x ↦ x * ((1 + x ^ 2) ^ (β / 2) - x ^ β)
  let G' : ℝ → ℝ := fun x ↦
    (1 + β) * ((1 + x ^ 2) ^ (β / 2) - x ^ β) - β * (1 + x ^ 2) ^ (β / 2 - 1)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (G' x) x := fun x hx ↦ by
    have hxpos : 0 < x := hx; have hx2 : 0 < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ (β / 2))
        ((2 * x) * (β / 2) * (1 + x ^ 2) ^ (β / 2 - 1)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1).rpow_const (p := β / 2) (Or.inl hx2.ne')
    have h := (hasDerivAt_id x).mul
      (h1.sub (Real.hasDerivAt_rpow_const (p := β) (Or.inl hxpos.ne')))
    have hxp : x * (β * x ^ (β - 1)) = β * x ^ β := by
      rw [mul_left_comm, ← Real.rpow_one_add' hxpos.le (by linarith)]; ring_nf
    have hsplit : x ^ 2 * (1 + x ^ 2) ^ (β / 2 - 1) =
        (1 + x ^ 2) ^ (β / 2) - (1 + x ^ 2) ^ (β / 2 - 1) := by
      have hs : ((1 + x ^ 2) - 1) * (1 + x ^ 2) ^ (β / 2 - 1) =
          (1 + x ^ 2) ^ (β / 2) - (1 + x ^ 2) ^ (β / 2 - 1) := by
        rw [sub_mul, one_mul, ← Real.rpow_one_add' hx2.le (by linarith)]; ring_nf
      linarith
    have hsq : x * ((2 * x) * (β / 2) * (1 + x ^ 2) ^ (β / 2 - 1)) =
        β * (x ^ 2 * (1 + x ^ 2) ^ (β / 2 - 1)) := by ring
    exact h.congr_deriv
      (by dsimp [G']; rw [one_mul, mul_sub, hsq, hsplit, mul_sub, hxp]; ring)
  have hcont : Continuous G := continuous_id.mul (((by fun_prop : Continuous fun x : ℝ ↦
    1 + x ^ 2).rpow_const (fun _ ↦ Or.inl (by positivity))).sub
    (continuous_id.rpow_const (fun _ ↦ Or.inr hβ0.le)))
  have htendTop : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).const_mul (β / 2))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    obtain ⟨h1, _, h3⟩ := rpow_one_add_sq_bounds hβ0 hβ1 hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le h1)]
    calc x * ((1 + x ^ 2) ^ (β / 2) - x ^ β) ≤ x * ((β / 2) * x ^ (β - 2)) := by gcongr
      _ = (β / 2) * x ^ (β - 1) := by
        rw [mul_left_comm, ← Real.rpow_one_add' hx.le (by linarith)]; congr 2; ring
  have hint1 := integrableOn_rpow_one_add_sq_sub hβ0 hβ1
  have hint2 : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (β / 2 - 1)) (Ioi (0 : ℝ)) :=
    ((TauCeti.integrable_one_add_sq_rpow (s := 1 - β / 2) (by linarith)).integrableOn
      (s := Ioi (0 : ℝ))).congr_fun
      (fun x _ ↦ by rw [show -(1 - β / 2) = β / 2 - 1 by ring]) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv
    ((hint1.const_mul (1 + β)).sub (hint2.const_mul β)) htendTop
  simp only [G, zero_mul, sub_zero] at hftc
  rw [integral_sub (hint1.const_mul (1 + β)) (hint2.const_mul β),
    integral_const_mul, integral_const_mul] at hftc
  have hint2_eq : (∫ x in Ioi (0 : ℝ), (1 + x ^ 2) ^ (β / 2 - 1)) =
      Real.sqrt Real.pi * Real.Gamma ((1 - β) / 2) / (2 * Real.Gamma (1 - β / 2)) := by
    have h := TauCeti.integral_rpow_mul_one_add_sq_rpow (s := 1) (r := 2 - β)
      zero_lt_one (by linarith)
    simp only [sub_self, Real.rpow_zero, one_mul] at h
    rw [show (-(2 - β) / 2 : ℝ) = β / 2 - 1 by ring,
      show ((2 - β - 1) / 2 : ℝ) = (1 - β) / 2 by ring] at h
    rw [h, beta_eq_gamma_div (by norm_num) (by linarith), Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + (1 - β) / 2 = 1 - β / 2 by ring]; ring
  have hg1 := Real.Gamma_add_one (s := -(1 + β) / 2) (by linarith)
  have hg2 := Real.Gamma_add_one (s := -β / 2) (by linarith)
  rw [show -(1 + β) / 2 + 1 = (1 - β) / 2 by ring] at hg1
  rw [show -β / 2 + 1 = 1 - β / 2 by ring] at hg2
  rw [hint2_eq, hg1, hg2] at hftc
  have heq0 : (1 + β) * ((∫ x in Ioi (0 : ℝ), ((1 + x ^ 2) ^ (β / 2) - x ^ β)) -
      Real.sqrt Real.pi * Real.Gamma (-(1 + β) / 2) / (2 * Real.Gamma (-β / 2))) = 0 := by
    field_simp [hβ0.ne', (gamma_neg_half_ne_zero hβ0 hβ1)] at hftc ⊢; linarith
  rcases mul_eq_zero.mp heq0 with h0 | h0 <;> linarith

private lemma integrableOn_inv_sqrt_sub_div_sq {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun x : ℝ ↦ (Real.sqrt (1 - (x / M) ^ 2))⁻¹) (Ioo (0 : ℝ) M) := by
  let φ : ℝ → ℝ := fun t ↦ M * t
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) M := by
    ext y; simp only [mem_image, mem_Ioo, φ]
    exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨hy ▸ mul_pos hM ht.1, hy ▸ mul_lt_of_lt_one_right hM ht.2⟩,
      fun hy ↦ ⟨y / M, ⟨div_pos hy.1 hM, (div_lt_one hM).mpr hy.2⟩, mul_div_cancel₀ y hM.ne'⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ by simpa [φ] using ((hasDerivAt_id t).const_mul M).hasDerivWithinAt)
    (fun a _ b _ hab ↦ mul_left_cancel₀ hM.ne' hab)]
  have hbeta : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (Ioo 0 1) := by
    have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := 1 / 2)).mpr
      ⟨zero_lt_one, by norm_num⟩; norm_num at h; exact h
  refine (hbeta.const_mul |M|).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  dsimp [φ]
  rw [mul_div_cancel_left₀ _ hM.ne', abs_mul, abs_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2)
    (by nlinarith [ht.1, ht.2]) (by norm_num)) (abs_nonneg _)

private lemma integral_inv_sqrt_sub_div_sq {M : ℝ} (hM : 0 < M) :
    (∫ x in Ioo (0 : ℝ) M, (Real.sqrt (1 - (x / M) ^ 2))⁻¹) = Real.pi * M / 2 := by
  have h1 := intervalIntegral.integral_comp_div (fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2)) hM.ne'
    (a := 0) (b := M)
  rw [zero_div, div_self hM.ne', smul_eq_mul] at h1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le]
  simp_rw [← one_div]; rw [h1, TauCeti.integral_one_div_sqrt_one_sub_sq, Real.arcsin_one,
    Real.arcsin_zero, sub_zero]; ring

private lemma cusp_rescaled_integral_diff {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 2 < M) :
    |(∫ x in Ioo (0 : ℝ) M, ((1 + x ^ 2) ^ (β / 2) - x ^ β) / Real.sqrt (1 - (x / M) ^ 2)) -
      (∫ x in Ioi (0 : ℝ), ((1 + x ^ 2) ^ (β / 2) - x ^ β))| ≤
      (β / (2 * (1 - β)) + Real.pi / 2) * M ^ (β - 1) := by
  have hMpos : 0 < M := by linarith
  have hint_inf := integrableOn_rpow_one_add_sq_sub hβ0 hβ1
  have hint_Ioo := hint_inf.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) M ⊆ Ioi 0)
  have hint_IoiM := hint_inf.mono_set (Ioi_subset_Ioi hMpos.le)
  have hinv_sqrt_io := integrableOn_inv_sqrt_sub_div_sq hMpos
  have hint_M : IntegrableOn
      (fun x : ℝ ↦ ((1 + x ^ 2) ^ (β / 2) - x ^ β) / Real.sqrt (1 - (x / M) ^ 2))
      (Ioo (0 : ℝ) M) := by
    refine hinv_sqrt_io.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨h1', h2', _⟩ := rpow_one_add_sq_bounds hβ0 hβ1 hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h1' (Real.sqrt_nonneg _)), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) h2'
  have htail_nonneg : 0 ≤ ∫ x in Ioi M, ((1 + x ^ 2) ^ (β / 2) - x ^ β) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      (rpow_one_add_sq_bounds hβ0 hβ1 (lt_trans hMpos hx)).1
  have htail : (∫ x in Ioi M, ((1 + x ^ 2) ^ (β / 2) - x ^ β)) ≤
      (β / (2 * (1 - β))) * M ^ (β - 1) := by
    have hle := integral_mono_ae hint_IoiM
      ((integrableOn_Ioi_rpow_of_lt (by linarith : β - 2 < -1) hMpos).const_mul (β / 2))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact (rpow_one_add_sq_bounds hβ0 hβ1 (lt_trans hMpos hx)).2.2)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : β - 2 < -1) hMpos] at hle
    refine hle.trans_eq ?_; rw [show β - 2 + 1 = β - 1 by ring]
    field_simp [show 1 - β ≠ 0 by linarith, show β - 1 ≠ 0 by linarith]; linarith
  have hpt : ∀ x ∈ Ioo (0 : ℝ) M,
      0 ≤ ((1 + x ^ 2) ^ (β / 2) - x ^ β) / Real.sqrt (1 - (x / M) ^ 2) -
        ((1 + x ^ 2) ^ (β / 2) - x ^ β) ∧
      ((1 + x ^ 2) ^ (β / 2) - x ^ β) / Real.sqrt (1 - (x / M) ^ 2) -
        ((1 + x ^ 2) ^ (β / 2) - x ^ β) ≤
        M ^ (β - 2) * (Real.sqrt (1 - (x / M) ^ 2))⁻¹ := fun x hx ↦ by
    obtain ⟨h1', _, h3'⟩ := rpow_one_add_sq_bounds hβ0 hβ1 hx.1
    have h1x : 0 < 1 - (x / M) ^ 2 := by
      rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_of_pos (div_pos hx.1 hMpos)]
      exact (div_lt_one hMpos).mpr hx.2
    have hs_pos : 0 < Real.sqrt (1 - (x / M) ^ 2) := Real.sqrt_pos.mpr h1x
    have hs_le1 : Real.sqrt (1 - (x / M) ^ 2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
    have hsq := Real.sq_sqrt h1x.le
    have heq : ((1 + x ^ 2) ^ (β / 2) - x ^ β) / Real.sqrt (1 - (x / M) ^ 2) -
        ((1 + x ^ 2) ^ (β / 2) - x ^ β) = ((1 + x ^ 2) ^ (β / 2) - x ^ β) *
        (1 - Real.sqrt (1 - (x / M) ^ 2)) * (Real.sqrt (1 - (x / M) ^ 2))⁻¹ := by
      set s := Real.sqrt (1 - (x / M) ^ 2); have hs0 : s ≠ 0 := hs_pos.ne'
      field_simp [hs0]
    have hunif : ((1 + x ^ 2) ^ (β / 2) - x ^ β) * (x / M) ^ 2 ≤ M ^ (β - 2) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have hx2 : (x / M) ^ 2 ≤ (1 : ℝ) / M ^ 2 := by
          rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith [hx.1]) (sq_nonneg M)
        have hm2 : (1 : ℝ) / M ^ 2 ≤ M ^ (β - 2) := by
          rw [one_div, ← Real.rpow_natCast M 2, ← Real.rpow_neg hMpos.le, Nat.cast_ofNat]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        nlinarith [sq_nonneg (x / M)]
      · have hxp : x ^ (β - 2) * x ^ 2 = x ^ β := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx.1,
            Nat.cast_ofNat, show β - 2 + 2 = β by ring]
        calc ((1 + x ^ 2) ^ (β / 2) - x ^ β) * (x / M) ^ 2
            ≤ ((β / 2) * x ^ (β - 2)) * (x / M) ^ 2 := mul_le_mul_of_nonneg_right h3' (sq_nonneg _)
          _ = (β / 2) * (x ^ β / M ^ 2) := by rw [← hxp]; ring
          _ ≤ (1 : ℝ) * (M ^ β / M ^ 2) := mul_le_mul (by linarith)
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.1.le hx.2.le hβ0.le) (sq_nonneg M))
            (by positivity) zero_le_one
          _ = M ^ (β - 2) := by
            rw [one_mul, ← Real.rpow_natCast M 2, ← Real.rpow_sub hMpos, Nat.cast_ofNat]
    rw [heq]; refine ⟨by positivity, ?_⟩
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (by nlinarith : 1 - Real.sqrt (1 - (x / M) ^ 2) ≤ (x / M) ^ 2)
        h1').trans hunif) (inv_nonneg.mpr hs_pos.le)
  have hweight_lo : 0 ≤ (∫ x in Ioo (0 : ℝ) M, ((1 + x ^ 2) ^ (β / 2) - x ^ β) /
      Real.sqrt (1 - (x / M) ^ 2)) - ∫ x in Ioo (0 : ℝ) M, ((1 + x ^ 2) ^ (β / 2) - x ^ β) := by
    rw [← integral_sub hint_M hint_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦ (hpt x hx).1
  have hweight_hi : (∫ x in Ioo (0 : ℝ) M, ((1 + x ^ 2) ^ (β / 2) - x ^ β) /
      Real.sqrt (1 - (x / M) ^ 2)) - (∫ x in Ioo (0 : ℝ) M, ((1 + x ^ 2) ^ (β / 2) - x ^ β)) ≤
      (Real.pi / 2) * M ^ (β - 1) := by
    rw [← integral_sub hint_M hint_Ioo]
    have hle := integral_mono_ae (hint_M.sub hint_Ioo) (hinv_sqrt_io.const_mul (M ^ (β - 2)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact (hpt x hx).2)
    rw [integral_const_mul, integral_inv_sqrt_sub_div_sq hMpos] at hle
    refine hle.trans_eq ?_
    calc M ^ (β - 2) * (Real.pi * M / 2) = (Real.pi / 2) * (M ^ (β - 2) * M) := by ring
      _ = (Real.pi / 2) * M ^ (β - 1) := by rw [← Real.rpow_add_one hMpos.ne']; congr 2; ring
  have hsplit_inf : (∫ x in Ioi (0 : ℝ), ((1 + x ^ 2) ^ (β / 2) - x ^ β)) =
      (∫ x in Ioo (0 : ℝ) M, ((1 + x ^ 2) ^ (β / 2) - x ^ β)) +
        ∫ x in Ioi M, ((1 + x ^ 2) ^ (β / 2) - x ^ β) := by
    rw [← Ioc_union_Ioi_eq_Ioi hMpos.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_inf.mono_set Ioc_subset_Ioi_self) hint_IoiM, integral_Ioc_eq_integral_Ioo]
  have hrhs_pos : 0 ≤ (β / (2 * (1 - β)) + Real.pi / 2) * M ^ (β - 1) := by positivity
  rw [hsplit_inf, abs_le]; constructor <;> linarith

private lemma cusp_sub_integral_rescale {β δ A : ℝ} (hδ : δ ≠ 0) (hA : 0 < A) :
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      ((δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2) - (A * Real.sin (θ / 2) ^ 2) ^ (β / 2)) =
    (2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)) *
      ∫ x in Ioo (0 : ℝ) (Real.sqrt A / |δ|),
        ((1 + x ^ 2) ^ (β / 2) - x ^ β) / Real.sqrt (1 - (x / (Real.sqrt A / |δ|)) ^ 2) := by
  have hpi := Real.pi_pos; let M : ℝ := Real.sqrt A / |δ|
  have hM : 0 < M := div_pos (Real.sqrt_pos.mpr hA) (abs_pos.mpr hδ)
  let ψ : ℝ → ℝ := fun θ ↦ M * Real.sin (θ / 2)
  have hmono : StrictMonoOn ψ (Icc (0 : ℝ) Real.pi) := fun a ha b hb hab ↦
    mul_lt_mul_of_pos_left (strictMonoOn_sin_half ha hb hab) hM
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt ψ (M * (Real.cos (θ / 2) * (1 / 2))) (Ioo (0 : ℝ) Real.pi) θ :=
    fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
      exact (h1.const_mul M).hasDerivWithinAt
  rw [← image_Ioo_pi_of_strictMono M hmono (by fun_prop) (by simp [ψ]) (by simp [ψ]),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      (hmono.injOn.mono Ioo_subset_Icc_self), intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul (1 / Real.pi), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    (⟨by linarith [hθ.1], by linarith [hθ.2]⟩ : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
  have hcos_sq : 1 - (ψ θ / M) ^ 2 = Real.cos (θ / 2) ^ 2 := by
    dsimp [ψ]; rw [mul_div_cancel_left₀ _ hM.ne']; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < M * (Real.cos (θ / 2) * (1 / 2))),
    hcos_sq, Real.sqrt_sq hcos_pos.le]
  have hscale : (δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2) -
      (A * Real.sin (θ / 2) ^ 2) ^ (β / 2) =
      |δ| ^ β * ((1 + ψ θ ^ 2) ^ (β / 2) - ψ θ ^ β) := by
    have hA_eq : A * Real.sin (θ / 2) ^ 2 = |δ| ^ 2 * ψ θ ^ 2 := by
      dsimp [ψ, M]; rw [mul_pow, div_pow, Real.sq_sqrt hA.le]; field_simp [abs_ne_zero.mpr hδ]
    rw [← sq_abs δ, hA_eq, ← mul_one_add (|δ| ^ 2) (ψ θ ^ 2),
      Real.mul_rpow (sq_nonneg _) (by positivity), Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
      ← mul_sub, ← Real.rpow_natCast |δ| 2, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_natCast (ψ θ) 2, ← Real.rpow_mul (mul_nonneg hM.le
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))),
      Nat.cast_ofNat, show (2 : ℝ) * (β / 2) = β by ring]
  rw [hscale, Real.rpow_add (abs_pos.mpr hδ), Real.rpow_one]
  dsimp only [M]
  field_simp [hcos_pos.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hA).ne', abs_ne_zero.mpr hδ]

/-- Three-term asymptotic expansion of `\tilde G_\beta(r_1, r_2)` around `r_2 = r_1` for
`0 < \beta < 1`. -/
theorem hypergeomAngularGTilde_asymptotic {β r₁ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr₁ : 0 < r₁) :
    (fun r₂ : ℝ ↦ hypergeomAngularGTilde β r₁ r₂ -
      ((2 : ℝ) ^ β * Real.Gamma ((1 + β) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ β -
        β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ (β - 1) * (r₁ - r₂) +
        Real.Gamma (-(1 + β) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (-β / 2)) * (1 / r₁) * |r₁ - r₂| ^ (β + 1))) =O[
      nhdsWithin r₁ {r₁}ᶜ]
    fun r₂ : ℝ ↦ (r₁ - r₂) ^ 2 := by
  obtain ⟨Ct, hCt_pos, hCt⟩ := rpow_mul_taylor_bound hβ0 hβ1 hr₁
  let c0 : ℝ :=
    (2 : ℝ) ^ β * Real.Gamma ((1 + β) / 2) / (Real.sqrt Real.pi * Real.Gamma (1 + β / 2))
  let c1 : ℝ := Real.Gamma (-(1 + β) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (-β / 2))
  let I_inf : ℝ := ∫ x in Ioi (0 : ℝ), ((1 + x ^ 2) ^ (β / 2) - x ^ β)
  let C : ℝ := |c0| * Ct + (2 / Real.pi) *
    ((β / (2 * (1 - β)) + Real.pi / 2) * r₁ ^ (β - 2) + |I_inf| * (r₁ / 2) ^ β / r₁ ^ 2) + 1
  have hI_val : I_inf =
      Real.sqrt Real.pi * Real.Gamma (-(1 + β) / 2) / (2 * Real.Gamma (-β / 2)) :=
    integral_one_add_sq_rpow_sub_rpow hβ0 hβ1
  have hpi_sq : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have hsqrt_sq : Real.sqrt (Real.sqrt Real.pi ^ 2) = Real.sqrt Real.pi :=
    Real.sqrt_sq (Real.sqrt_nonneg Real.pi)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mpr
    (mem_of_superset (Ioo_mem_nhds (by linarith : r₁ / 2 < r₁) (by linarith : r₁ < 3 * r₁ / 2))
      fun r₂ hr hne ↦ (⟨hr, hne⟩ : r₂ ∈ Ioo (r₁ / 2) (3 * r₁ / 2) ∧ r₂ ≠ r₁))] with r₂ ⟨hr₂, hne⟩
  have hr₂_pos : 0 < r₂ := by linarith [hr₂.1]
  have hne' : r₁ ≠ r₂ := Ne.symm hne
  let δ : ℝ := r₁ - r₂; let A : ℝ := 4 * r₁ * r₂
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne'
  have hδ_abs : |δ| < r₁ / 2 := abs_lt.mpr ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_lo : 2 * r₁ ^ 2 < A := by dsimp [A]; nlinarith [hr₂.1]
  have htilde_int : hypergeomAngularGTilde β r₁ r₂ =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2) := by
    have h1 := integral_rpow_cos_eq_pi_mul_hypergeomAngularG (β := β) hr₁ hr₂_pos hne'
    have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (β / 2)) =
        2 * ∫ θ in (0 : ℝ)..Real.pi, (δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2) := by
      have hquad : ∀ θ : ℝ, r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ =
          δ ^ 2 + A * Real.sin (θ / 2) ^ 2 := fun θ ↦ by
        dsimp [δ, A]; have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
        linear_combination (-2 * r₁ * r₂) * h2 + (-4 * r₁ * r₂) * Real.sin_sq_add_cos_sq (θ / 2)
      simp_rw [hquad]
      have hint : ∀ a b : ℝ, IntervalIntegrable
          (fun θ : ℝ ↦ (δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2)) volume a b := fun a b ↦
        ((by fun_prop : Continuous fun θ : ℝ ↦ δ ^ 2 + A * Real.sin (θ / 2) ^ 2).rpow_const
          (fun θ ↦ Or.inl (by positivity))).intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 Real.pi) (hint Real.pi (2 * Real.pi))]
      have hrefl := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ (δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2))
        (2 * Real.pi) (a := 0) (b := Real.pi)
      rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hrefl
      simp_rw [show ∀ θ : ℝ, Real.sin ((2 * Real.pi - θ) / 2) ^ 2 = Real.sin (θ / 2) ^ 2 from
        fun θ ↦ by rw [show (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 by ring, Real.sin_pi_sub]]
        at hrefl
      rw [← hrefl]; ring
    rw [hsplit, hypergeomAngularG_apply, hypergeom2F1Real_apply, ite_eq_right_iff.mpr fun h ↦
        (not_lt.mpr (by positivity : (0 : ℝ) ≤ 4 * r₁ * r₂ / (r₁ + r₂) ^ 2) h).elim,
      ← hypergeomAngularGTilde_eq_second hr₁ hr₂_pos hne' β] at h1
    have h2pi : (2 * Real.pi) * hypergeomAngularGTilde β r₁ r₂ = (2 * Real.pi) *
        ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          (δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2)) := by
      field_simp [Real.pi_ne_zero]; linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2pi
  let J0 : ℝ := (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (A * Real.sin (θ / 2) ^ 2) ^ (β / 2)
  let J1 : ℝ := (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
    ((δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2) - (A * Real.sin (θ / 2) ^ 2) ^ (β / 2))
  have hint_A :
      IntervalIntegrable (fun θ : ℝ ↦ (A * Real.sin (θ / 2) ^ 2) ^ (β / 2)) volume 0 Real.pi := by
    rw [show (fun θ : ℝ ↦ (A * Real.sin (θ / 2) ^ 2) ^ (β / 2)) =
        fun θ : ℝ ↦ A ^ (β / 2) * (Real.sin (θ / 2) ^ 2) ^ (β / 2) by
      ext θ; exact Real.mul_rpow hA_pos.le (sq_nonneg _)]
    refine IntervalIntegrable.const_mul ((intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_) _
    filter_upwards with θ; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    exact Real.rpow_le_one (sq_nonneg _) (Real.sin_sq_le_one _) (by positivity)
  have hint_full : IntervalIntegrable
      (fun θ : ℝ ↦ (δ ^ 2 + A * Real.sin (θ / 2) ^ 2) ^ (β / 2)) volume 0 Real.pi :=
    ((by fun_prop : Continuous fun θ : ℝ ↦ δ ^ 2 + A * Real.sin (θ / 2) ^ 2).rpow_const
      (fun θ ↦ Or.inl (by positivity))).intervalIntegrable 0 Real.pi
  have hsplit_J : hypergeomAngularGTilde β r₁ r₂ = J0 + J1 := by
    rw [htilde_int]; dsimp [J0, J1]
    rw [← mul_add, ← intervalIntegral.integral_add hint_A (hint_full.sub hint_A)]
    congr 2 with θ; ring
  have hJ0_bound : |J0 - (c0 * r₁ ^ β -
      β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ (β - 1) * (r₁ - r₂))| ≤
      |c0| * Ct * (r₁ - r₂) ^ 2 := by
    have hJ0_eq : J0 = c0 * (r₁ * r₂) ^ (β / 2) := by
      dsimp [J0, c0, A]
      have hA4 : (4 * r₁ * r₂) ^ (β / 2) = (2 : ℝ) ^ β * (r₁ * r₂) ^ (β / 2) := by
        rw [show 4 * r₁ * r₂ = (2 : ℝ) ^ 2 * (r₁ * r₂) by ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul zero_le_two, show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num; ring]
      rw [show (fun θ : ℝ ↦ (4 * r₁ * r₂ * Real.sin (θ / 2) ^ 2) ^ (β / 2)) =
          fun θ : ℝ ↦ (4 * r₁ * r₂) ^ (β / 2) * (Real.sin (θ / 2) ^ 2) ^ (β / 2) by
          ext θ; exact Real.mul_rpow (by positivity) (sq_nonneg _),
        intervalIntegral.integral_const_mul, integral_rpow_sin_half_sq (by linarith),
        hA4, hpi_sq, hsqrt_sq]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + β / 2)).ne']
    have hc_rel : β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) = c0 * (β / 2) := by
      dsimp [c0]; rw [show (2 : ℝ) ^ β = (2 : ℝ) ^ (β - 1) * 2 by
        rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring]; ring
    rw [hJ0_eq, hc_rel, show c0 * (r₁ * r₂) ^ (β / 2) -
        (c0 * r₁ ^ β - c0 * (β / 2) * r₁ ^ (β - 1) * (r₁ - r₂)) =
        c0 * ((r₁ * r₂) ^ (β / 2) - (r₁ ^ β - (β / 2) * r₁ ^ (β - 1) * (r₁ - r₂))) by ring,
      abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (hCt r₂ (Ioo_subset_Icc_self hr₂)) (abs_nonneg c0)).trans_eq (by ring)
  have hJ1_bound : |J1 - c1 * (1 / r₁) * |δ| ^ (β + 1)| ≤ (C - |c0| * Ct - 1) * (r₁ - r₂) ^ 2 := by
    let M : ℝ := Real.sqrt A / |δ|
    have hs_gt : r₁ < Real.sqrt A := by
      rw [← Real.sqrt_sq hr₁.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg r₁) (by dsimp [A]; nlinarith [sq_pos_of_pos hr₁])
    have hM_gt : 2 < M := by dsimp [M]; rw [lt_div_iff₀ (abs_pos.mpr hδ_ne)]; linarith
    have hg_ne := gamma_neg_half_ne_zero hβ0 hβ1
    have hpref_rel : (2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)) * I_inf =
        c1 * (1 / Real.sqrt (r₁ * r₂)) * |δ| ^ (β + 1) := by
      rw [hI_val]; dsimp [c1, A]
      rw [show Real.sqrt (4 * r₁ * r₂) = 2 * Real.sqrt (r₁ * r₂) by
          rw [show 4 * r₁ * r₂ = 2 ^ 2 * (r₁ * r₂) by ring,
            Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two],
        hpi_sq, hsqrt_sq]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr (mul_pos hr₁ hr₂_pos)).ne', hg_ne]
    let I_M : ℝ := ∫ x in Ioo (0 : ℝ) M,
      ((1 + x ^ 2) ^ (β / 2) - x ^ β) / Real.sqrt (1 - (x / M) ^ 2)
    have hJ1_id : J1 - c1 * (1 / r₁) * |δ| ^ (β + 1) =
        (2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)) * (I_M - I_inf) +
          c1 * (1 / Real.sqrt (r₁ * r₂) - 1 / r₁) * |δ| ^ (β + 1) := by
      have hJ1_eq : J1 = (2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)) * I_M :=
        cusp_sub_integral_rescale hδ_ne hA_pos
      linarith [hJ1_eq, hpref_rel]
    have hM_bound : |δ| ^ (β + 1) * M ^ (β - 1) ≤ r₁ ^ (β - 1) * (r₁ - r₂) ^ 2 := by
      have hpow_le := Real.rpow_le_rpow_of_nonpos (div_pos hr₁ (abs_pos.mpr hδ_ne))
        (div_le_div_of_nonneg_right hs_gt.le (abs_nonneg _)) (z := β - 1) (by linarith)
      rw [Real.div_rpow hr₁.le (abs_nonneg _)] at hpow_le
      have hmul := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (abs_nonneg δ) (β + 1))
      have hδp : |δ| ^ (β + 1) * (r₁ ^ (β - 1) / |δ| ^ (β - 1)) = r₁ ^ (β - 1) * (r₁ - r₂) ^ 2 := by
        rw [mul_comm (|δ| ^ (β + 1)), div_mul_eq_mul_div, mul_div_assoc,
          ← Real.rpow_sub (abs_pos.mpr hδ_ne), show β + 1 - (β - 1) = (2 : ℕ) by ring,
          Real.rpow_natCast, sq_abs]
      linarith
    have hsqrt_diff : |1 / Real.sqrt (r₁ * r₂) - 1 / r₁| ≤ (2 / r₁ ^ 2) * |δ| := by
      have hsr_ge : r₁ / 2 ≤ Real.sqrt (r₁ * r₂) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ r₁ / 2)]
        exact Real.sqrt_le_sqrt (by nlinarith [hr₂.1])
      have hprod : 1 / Real.sqrt (r₁ * r₂) - 1 / r₁ =
          (r₁ - r₂) / (Real.sqrt (r₁ * r₂) * (r₁ + Real.sqrt (r₁ * r₂))) := by
        have h1 : r₁ ^ 2 - Real.sqrt (r₁ * r₂) ^ 2 = r₁ * (r₁ - r₂) := by
          rw [Real.sq_sqrt (mul_pos hr₁ hr₂_pos).le]; ring
        field_simp [(Real.sqrt_pos.mpr (mul_pos hr₁ hr₂_pos)).ne', hr₁.ne',
          (by positivity : r₁ + Real.sqrt (r₁ * r₂) ≠ 0)]; linarith
      rw [hprod, abs_div,
        abs_of_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos hr₁ hr₂_pos)) (by positivity)),
        div_le_iff₀ (by positivity)]
      have hden_ge : r₁ ^ 2 / 2 ≤ Real.sqrt (r₁ * r₂) * (r₁ + Real.sqrt (r₁ * r₂)) := by nlinarith
      calc |δ| = (2 / r₁ ^ 2) * |δ| * (r₁ ^ 2 / 2) := by field_simp [hr₁.ne']
        _ ≤ (2 / r₁ ^ 2) * |δ| * (Real.sqrt (r₁ * r₂) * (r₁ + Real.sqrt (r₁ * r₂))) := by gcongr
    have hδ_β : |δ| ^ (β + 2) ≤ (r₁ / 2) ^ β * (r₁ - r₂) ^ 2 := by
      rw [show β + 2 = β + (2 : ℕ) by norm_num, Real.rpow_add (abs_pos.mpr hδ_ne),
        Real.rpow_natCast, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hδ_abs.le hβ0.le) (sq_nonneg _)
    have hc1_eq : |c1| = |I_inf| / Real.pi := by
      have hc1_mul : I_inf = Real.pi * c1 := by
        rw [hI_val]; dsimp [c1]; rw [hpi_sq, hsqrt_sq]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hg_ne]
      rw [hc1_mul, abs_mul, abs_of_pos Real.pi_pos, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    have hI_diff := cusp_rescaled_integral_diff hβ0 hβ1 hM_gt
    have hpre_le :
        2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A) ≤ (2 / Real.pi) * (|δ| ^ (β + 1) / r₁) := by
      calc 2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A) ≤
            2 * |δ| ^ (β + 1) / (Real.pi * r₁) := by gcongr
        _ = (2 / Real.pi) * (|δ| ^ (β + 1) / r₁) := by ring
    have hterm_a : (2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)) * |I_M - I_inf| ≤
        (2 / Real.pi) * ((β / (2 * (1 - β)) + Real.pi / 2) * r₁ ^ (β - 2)) * (r₁ - r₂) ^ 2 := by
      have h1 : (2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)) * |I_M - I_inf| ≤
          ((2 / Real.pi) * (|δ| ^ (β + 1) / r₁)) *
            ((β / (2 * (1 - β)) + Real.pi / 2) * M ^ (β - 1)) := by gcongr
      have h2 : ((2 / Real.pi) * (|δ| ^ (β + 1) / r₁)) *
          ((β / (2 * (1 - β)) + Real.pi / 2) * M ^ (β - 1)) =
          (2 / (Real.pi * r₁)) * (β / (2 * (1 - β)) + Real.pi / 2) *
            (|δ| ^ (β + 1) * M ^ (β - 1)) := by ring
      calc (2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)) * |I_M - I_inf|
          ≤ (2 / (Real.pi * r₁)) * (β / (2 * (1 - β)) + Real.pi / 2) *
              (|δ| ^ (β + 1) * M ^ (β - 1)) := by linarith
        _ ≤ (2 / (Real.pi * r₁)) * (β / (2 * (1 - β)) + Real.pi / 2) *
              (r₁ ^ (β - 1) * (r₁ - r₂) ^ 2) := by gcongr
        _ = (2 / Real.pi) * ((β / (2 * (1 - β)) + Real.pi / 2) * (r₁ ^ (β - 1) / r₁)) *
              (r₁ - r₂) ^ 2 := by field_simp [Real.pi_ne_zero, hr₁.ne']
        _ = _ := by rw [show r₁ ^ (β - 1) / r₁ = r₁ ^ (β - 2) by
            rw [← Real.rpow_sub_one hr₁.ne']; congr 1; ring]
    have hterm_b : |c1| * |1 / Real.sqrt (r₁ * r₂) - 1 / r₁| * |δ| ^ (β + 1) ≤
        (2 / Real.pi) * (|I_inf| * (r₁ / 2) ^ β / r₁ ^ 2) * (r₁ - r₂) ^ 2 := by
      have h1 : |c1| * |1 / Real.sqrt (r₁ * r₂) - 1 / r₁| * |δ| ^ (β + 1) ≤
          (|I_inf| / Real.pi) * ((2 / r₁ ^ 2) * |δ|) * |δ| ^ (β + 1) := by rw [hc1_eq]; gcongr
      have hdp : |δ| * |δ| ^ (β + 1) = |δ| ^ (β + 2) := by
        rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith)]; congr 1; ring
      have h2 : (|I_inf| / Real.pi) * ((2 / r₁ ^ 2) * |δ|) * |δ| ^ (β + 1) =
          (2 / Real.pi) * (|I_inf| / r₁ ^ 2) * |δ| ^ (β + 2) := by rw [← hdp]; ring
      calc |c1| * |1 / Real.sqrt (r₁ * r₂) - 1 / r₁| * |δ| ^ (β + 1)
          ≤ (2 / Real.pi) * (|I_inf| / r₁ ^ 2) * |δ| ^ (β + 2) := by linarith
        _ ≤ (2 / Real.pi) * (|I_inf| / r₁ ^ 2) * ((r₁ / 2) ^ β * (r₁ - r₂) ^ 2) := by gcongr
        _ = (2 / Real.pi) * (|I_inf| * (r₁ / 2) ^ β / r₁ ^ 2) * (r₁ - r₂) ^ 2 := by ring
    rw [hJ1_id]
    have ht1 := abs_add_le ((2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)) * (I_M - I_inf))
      (c1 * (1 / Real.sqrt (r₁ * r₂) - 1 / r₁) * |δ| ^ (β + 1))
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * |δ| ^ (β + 1) / (Real.pi * Real.sqrt A)),
      abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hδ_ne) (β + 1))] at ht1
    have hC_sub : (C - |c0| * Ct - 1) * (r₁ - r₂) ^ 2 =
        (2 / Real.pi) * ((β / (2 * (1 - β)) + Real.pi / 2) * r₁ ^ (β - 2)) * (r₁ - r₂) ^ 2 +
        (2 / Real.pi) * (|I_inf| * (r₁ / 2) ^ β / r₁ ^ 2) * (r₁ - r₂) ^ 2 := by dsimp only [C]; ring
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (r₁ - r₂)), hsplit_J]
  have htri := abs_add_le (J0 - (c0 * r₁ ^ β - β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
      (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ (β - 1) * (r₁ - r₂)))
    (J1 - c1 * (1 / r₁) * |δ| ^ (β + 1))
  have hrearr : J0 + J1 - ((2 : ℝ) ^ β * Real.Gamma ((1 + β) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ β -
        β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ (β - 1) * (r₁ - r₂) +
        Real.Gamma (-(1 + β) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (-β / 2)) * (1 / r₁) * |r₁ - r₂| ^ (β + 1)) =
      (J0 - (c0 * r₁ ^ β - β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ (β - 1) * (r₁ - r₂))) +
      (J1 - c1 * (1 / r₁) * |δ| ^ (β + 1)) := by dsimp only [c0, c1, δ]; ring
  have hsq_nn : 0 ≤ (r₁ - r₂) ^ 2 := sq_nonneg _; rw [hrearr]; linarith

/-- Cusp coupling constant `\mathcal{B}(\alpha)`. -/
noncomputable def cuspCouplingConst (α : ℝ) : ℝ :=
  Real.sqrt (1 / ((2 : ℝ) ^ α * Real.pi * Real.Gamma (α + 1))) *
    (Real.Gamma (-(1 + α) / 2) / (2 * Real.Gamma (-α / 2)))

@[simp]
theorem cuspCouplingConst_apply (α : ℝ) :
    cuspCouplingConst α =
      Real.sqrt (1 / ((2 : ℝ) ^ α * Real.pi * Real.Gamma (α + 1))) *
        (Real.Gamma (-(1 + α) / 2) / (2 * Real.Gamma (-α / 2))) := by
  unfold cuspCouplingConst; rfl

/-- Exact algebraic relation between `\mathcal{B}(\alpha)` and the product of `\mathcal{N}_\alpha`,
`\pi`, and the third-term cusp coefficient from `\eqref{eq:I_asymp}` (`\alpha > -1`). -/
theorem cuspCouplingConst_eq {α : ℝ} (hα : -1 < α) :
    cuspCouplingConst α =
      normConst α * Real.pi *
        (Real.Gamma (-(1 + α) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (-α / 2))) := by
  have hpos : 0 < (2 : ℝ) ^ α * Real.Gamma (α + 1) :=
    mul_pos (Real.rpow_pos_of_pos two_pos α) (Real.Gamma_pos_of_pos (by linarith))
  have hsqrt_eq : Real.sqrt (1 / ((2 : ℝ) ^ α * Real.pi * Real.Gamma (α + 1))) =
      1 / (Real.sqrt ((2 : ℝ) ^ α * Real.Gamma (α + 1)) * Real.sqrt Real.pi) := by
    rw [show (2 : ℝ) ^ α * Real.pi * Real.Gamma (α + 1) =
        ((2 : ℝ) ^ α * Real.Gamma (α + 1)) * Real.pi by ring,
      Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_mul hpos.le]
  rw [cuspCouplingConst_apply, normConst_apply, hsqrt_eq]
  field_simp [(Real.sqrt_pos.mpr hpos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_ne_zero]

/-- Leading-order coalescence cusp integral equation with the printed
constant `\mathcal{B}(\alpha)`. -/
def cuspFredholmEquation (α : ℝ) (ψ : ℝ → ℝ) (σ : ℝ) : Prop :=
  ∀ r₁ : ℝ, 0 < r₁ →
    cuspCouplingConst α *
      ∫ r₂ in Ioi (0 : ℝ), r₂ * |r₁ - r₂| ^ (α + 1) * Real.exp (-r₂ ^ 2) * ψ r₂ =
        σ * r₁ * ψ r₁

/-- By Pfaff's transformation, the two hypergeometric summands of `G_\beta(r_1, r_2)` are
identically equal, so `G_\beta(r_1, r_2) = 2 \tilde G_\beta(r_1, r_2)` for all `r₁, r₂ > 0` with
`r₁ ≠ r₂`. -/
theorem hypergeomAngularG_eq_two_mul_tilde {β r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hne : r₁ ≠ r₂) :
    hypergeomAngularG β r₁ r₂ = 2 * hypergeomAngularGTilde β r₁ r₂ := by
  have hpos : ¬ 4 * r₁ * r₂ / (r₁ + r₂) ^ 2 < 0 := not_lt.mpr (by positivity)
  rw [hypergeomAngularG_apply, hypergeom2F1Real_apply, ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim),
    ← hypergeomAngularGTilde_eq_second hr₁ hr₂ hne β]
  ring

/-- True three-term asymptotic expansion of `G_\beta(r_1, r_2)` around `r_2 = r_1` for
`0 < \beta < 1`: because the second term in `\eqref{eq:I_beta}` equals `\tilde G_\beta(r_1, r_2)`,
both summands contribute equally to the `|r_1 - r_2|^{\beta + 1}` cusp, doubling the printed
coefficients of `\eqref{eq:I_asymp}`. -/
theorem hypergeomAngularG_asymptotic {β r₁ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr₁ : 0 < r₁) :
    (fun r₂ : ℝ ↦ hypergeomAngularG β r₁ r₂ -
      2 * ((2 : ℝ) ^ β * Real.Gamma ((1 + β) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ β -
        β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ (β - 1) * (r₁ - r₂) +
        Real.Gamma (-(1 + β) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (-β / 2)) * (1 / r₁) * |r₁ - r₂| ^ (β + 1))) =O[
      nhdsWithin r₁ {r₁}ᶜ]
    fun r₂ : ℝ ↦ (r₁ - r₂) ^ 2 := by
  have hbase := (hypergeomAngularGTilde_asymptotic hβ0 hβ1 hr₁).const_mul_left 2
  have hev : (fun r₂ : ℝ ↦ hypergeomAngularG β r₁ r₂ -
      2 * ((2 : ℝ) ^ β * Real.Gamma ((1 + β) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ β -
        β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ (β - 1) * (r₁ - r₂) +
        Real.Gamma (-(1 + β) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (-β / 2)) * (1 / r₁) * |r₁ - r₂| ^ (β + 1))) =ᶠ[
      nhdsWithin r₁ {r₁}ᶜ]
      (fun r₂ : ℝ ↦ 2 * (hypergeomAngularGTilde β r₁ r₂ -
        ((2 : ℝ) ^ β * Real.Gamma ((1 + β) / 2) /
            (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ β -
          β * (2 : ℝ) ^ (β - 1) * Real.Gamma ((1 + β) / 2) /
            (Real.sqrt Real.pi * Real.Gamma (1 + β / 2)) * r₁ ^ (β - 1) * (r₁ - r₂) +
          Real.Gamma (-(1 + β) / 2) /
            (2 * Real.sqrt Real.pi * Real.Gamma (-β / 2)) * (1 / r₁) * |r₁ - r₂| ^ (β + 1)))) := by
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds r₁ := Ioi_mem_nhds hr₁
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with r₂ hr₂ hne
    rw [hypergeomAngularG_eq_two_mul_tilde hr₁ hr₂ (Ne.symm hne)]
    ring
  exact hbase.congr' hev.symm EventuallyEq.rfl

/-- Erratum verification for Section 3:
the second summand of `G_\beta(r_1, r_2)` has nonzero cusp coefficient whenever `0 < \beta < 1`
(specifically, it equals `\tilde G_\beta(r_1, r_2)` identically and has the same nonzero
`|r_1 - r_2|^{\beta + 1}` cusp coefficient), refuting the assertion that only the first term
contributes to the `r_1 = r_2` cusp. -/
theorem erratum_secondTerm_cusp_nonzero {β r₁ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr₁ : 0 < r₁) :
    (∀ r₂ : ℝ, 0 < r₂ → r₁ ≠ r₂ →
      (r₁ + r₂) ^ β * hypergeom2F1Real (1 / 2) (-β / 2) 1 (4 * r₁ * r₂ / (r₁ + r₂) ^ 2) =
        hypergeomAngularGTilde β r₁ r₂) ∧
      Real.Gamma (-(1 + β) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (-β / 2)) * (1 / r₁) ≠ 0 := by
  refine ⟨fun r₂ hr₂ hne ↦ ?_, ?_⟩
  · have hpos : ¬ 4 * r₁ * r₂ / (r₁ + r₂) ^ 2 < 0 := not_lt.mpr (by positivity)
    rw [hypergeom2F1Real_apply, ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim),
      ← hypergeomAngularGTilde_eq_second hr₁ hr₂ hne β]
  · have hg1 : Real.Gamma (-(1 + β) / 2) ≠ 0 := by
      have hid := Real.Gamma_add_one (s := -(1 + β) / 2) (by linarith)
      have hpos : 0 < Real.Gamma (-(1 + β) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
      intro h0
      rw [h0, mul_zero] at hid
      exact hpos.ne' hid
    have hg2 : Real.Gamma (-β / 2) ≠ 0 := gamma_neg_half_ne_zero hβ0 hβ1
    exact mul_ne_zero
      (div_ne_zero hg1 (mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne')
        hg2))
      (one_div_ne_zero hr₁.ne')

/-- Corrected cusp coupling constant `2 \mathcal{B}(\alpha)` accounting for both equal terms in
`G_\alpha(r_1, r_2) = 2 \tilde G_\alpha(r_1, r_2)`. -/
noncomputable def cuspCouplingConstTrue (α : ℝ) : ℝ :=
  2 * cuspCouplingConst α

@[simp]
theorem cuspCouplingConstTrue_apply (α : ℝ) :
    cuspCouplingConstTrue α = 2 * cuspCouplingConst α := by
  unfold cuspCouplingConstTrue; rfl

/-- Corrected leading-order coalescence cusp integral equation using the true coupling constant
`2 \mathcal{B}(\alpha)`. -/
def cuspFredholmEquationTrue (α : ℝ) (ψ : ℝ → ℝ) (σ : ℝ) : Prop :=
  ∀ r₁ : ℝ, 0 < r₁ →
    cuspCouplingConstTrue α *
      ∫ r₂ in Ioi (0 : ℝ), r₂ * |r₁ - r₂| ^ (α + 1) * Real.exp (-r₂ ^ 2) * ψ r₂ =
        σ * r₁ * ψ r₁

end

end Papers.arxiv_2309_14023
