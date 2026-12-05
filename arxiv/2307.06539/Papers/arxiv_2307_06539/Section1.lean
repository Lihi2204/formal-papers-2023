module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cao, Xiao Chen, "Domain Wall Solution
   Arising in Abelian Higgs Model Subject to Born-Infeld Theory of Electrodynamics",
   arXiv:2307.06539 (v1), https://arxiv.org/abs/2307.06539v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2307_06539.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Bogomol'nyi Reduction, Virial Identity, and Domain-Wall Ansatz

Variational structure and self-dual reduction for the two-dimensional static Abelian Higgs model
coupled to Born-Infeld electrodynamics under the temporal gauge $A_0 = 0$: covariant-derivative
norm decomposition, Bogomol'nyi completion of squares for the Hamiltonian density, curl identity
for the gauge-invariant vorticity current, integrated Bogomol'nyi energy lower bound and equality
characterization, Derrick-Pohozaev virial identity via spatial rescaling, compression of the
Bogomol'nyi system, and equivalence of the one-dimensional domain-wall ansatz with the scalar
ordinary differential equation.

## Main declarations

- `complex_vorticity_im_zero`, `complex_vorticity_re_eq`, `norm_sq_add_norm_sq_eq`,
  `vorticityTerm`, `covDeriv_norm_sq_decomp`: real vorticity pairing
  $i(D_1\phi\overline{D_2\phi} - \overline{D_1\phi}D_2\phi)$ and covariant-derivative norm
  decomposition.
- `generalBornInfeldHamiltonian`, `bogomolnyiSquareDensity`,
  `generalBornInfeldHamiltonian_bogomolnyi_decomp`, `bornInfeldHamiltonian_bogomolnyi_decomp`:
  general and self-dual Bogomol'nyi square completions of the Hamiltonian density.
- `gaugeCurrent1`, `gaugeCurrent2`, `curl_star_mul_covDeriv`,
  `vorticityTerm_sub_fieldStrength_eq_curl`: pointwise curl identities expressing
  $i(D_1\phi\overline{D_2\phi} - \overline{D_1\phi}D_2\phi) - |\phi|^2 F_{12}$ as a divergence.
- `bogomolnyi_energy_lower_bound`, `bogomolnyi_energy_eq_iff_ae`,
  `bogomolnyi_energy_eq_iff_isBogomolnyiSystem`: integrated Bogomol'nyi energy lower bound on
  $\mathbb{R}^2$ and self-dual saturation criteria.
- `rescaledScalar`, `rescaledGauge`, `integral_rescaled_generalBornInfeldHamiltonian`,
  `hasDerivAt_rescaledMagneticPotential`, `hasDerivAt_rescaledMagneticPotential_one`,
  `derrick_pohozaev_virial_identity`: rescaled fields, rescaled energy formula, scale derivative,
  and Derrick-Pohozaev virial identity.
- `bogomolnyi_first_implies_second`, `isBogomolnyiSystem_iff_isCompressedBogomolnyi`: algebraic
  deduction of the radical normalization and equivalence of the full and compressed Bogomol'nyi
  systems.
- `domainWallGauge1`, `domainWallGauge2`, `domainWallScalar`, `isDomainWallODE_of_ansatz`,
  `isBogomolnyiSystem_domainWallAnsatz_iff`, `isBogomolnyiSystem_of_isDomainWallODE`:
  one-dimensional domain-wall ansatz reduction and two-dimensional self-dual reconstruction.

## Source correspondence

- `main.tex` (`arXiv:2307.06539v1`), Section 1:
  equations (1.2), (1.5)-(1.15), and (2.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06539

open Set Filter Topology MeasureTheory
open scoped NNReal

/-! ### 1. Covariant-Derivative Norm Decomposition and Vorticity Term -/

/-- The complex sesquilinear commutator $i(z_1 \overline{z_2} - \overline{z_1} z_2)$ has zero
imaginary part. -/
theorem complex_vorticity_im_zero (z₁ z₂ : ℂ) :
    (Complex.I * (z₁ * starRingEnd ℂ z₂ - starRingEnd ℂ z₁ * z₂)).im = 0 := by
  simp [Complex.mul_im, Complex.sub_re]

/-- The real part of $i(z_1 \overline{z_2} - \overline{z_1} z_2)$ equals
$-2\,\mathrm{Im}(z_1 \overline{z_2})$. -/
theorem complex_vorticity_re_eq (z₁ z₂ : ℂ) :
    (Complex.I * (z₁ * starRingEnd ℂ z₂ - starRingEnd ℂ z₁ * z₂)).re =
      -2 * (z₁ * starRingEnd ℂ z₂).im := by
  simp [Complex.mul_re, Complex.sub_im]
  ring

/-- Complex norm-square decomposition
$\|z_1\|^2 + \|z_2\|^2 = \|z_1 + \mathrm{sgn}\cdot i z_2\|^2
  + \mathrm{sgn}\cdot \mathrm{Re}(i(z_1\overline{z_2} - \overline{z_1}z_2))$
for $\mathrm{sgn}^2 = 1$. -/
theorem norm_sq_add_norm_sq_eq {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (z₁ z₂ : ℂ) :
    ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 =
      ‖z₁ + sgn * Complex.I * z₂‖ ^ 2 +
        sgn * (Complex.I * (z₁ * starRingEnd ℂ z₂ - starRingEnd ℂ z₁ * z₂)).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  linear_combination -(z₂.re ^ 2 + z₂.im ^ 2) * hsgn

/-- Real-valued vorticity pairing
$\mathrm{Re}\big(i(D_1\phi\,\overline{D_2\phi} - \overline{D_1\phi}\,D_2\phi)\big)$. -/
noncomputable def vorticityTerm (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (Complex.I * (covDeriv1 φ A₁ x * starRingEnd ℂ (covDeriv2 φ A₂ x) -
    starRingEnd ℂ (covDeriv1 φ A₁ x) * covDeriv2 φ A₂ x)).re

/-- Defining equality for `vorticityTerm`. -/
theorem vorticityTerm_def (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    vorticityTerm φ A₁ A₂ x =
      (Complex.I * (covDeriv1 φ A₁ x * starRingEnd ℂ (covDeriv2 φ A₂ x) -
        starRingEnd ℂ (covDeriv1 φ A₁ x) * covDeriv2 φ A₂ x)).re := by rfl

/-- Coercing `vorticityTerm` to `ℂ` recovers
$i(D_1\phi\,\overline{D_2\phi} - \overline{D_1\phi}\,D_2\phi)$. -/
theorem coe_vorticityTerm (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (vorticityTerm φ A₁ A₂ x : ℂ) =
      Complex.I * (covDeriv1 φ A₁ x * starRingEnd ℂ (covDeriv2 φ A₂ x) -
        starRingEnd ℂ (covDeriv1 φ A₁ x) * covDeriv2 φ A₂ x) := by
  exact Complex.ext rfl (complex_vorticity_im_zero _ _).symm

/-- Imaginary-part representation
$\mathrm{vorticityTerm}(x) = -2\,\mathrm{Im}(D_1\phi(x)\,\overline{D_2\phi(x)})$. -/
theorem vorticityTerm_eq_neg_two_im (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    vorticityTerm φ A₁ A₂ x =
      -2 * (covDeriv1 φ A₁ x * starRingEnd ℂ (covDeriv2 φ A₂ x)).im :=
  complex_vorticity_re_eq _ _

/-- Pointwise decomposition of the gauge-covariant kinetic density into a self-dual norm square
and the signed vorticity pairing for $\mathrm{sgn}^2 = 1$. -/
theorem covDeriv_norm_sq_decomp {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    ‖covDeriv1 φ A₁ x‖ ^ 2 + ‖covDeriv2 φ A₂ x‖ ^ 2 =
      ‖covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x‖ ^ 2 +
        sgn * vorticityTerm φ A₁ A₂ x :=
  norm_sq_add_norm_sq_eq hsgn (covDeriv1 φ A₁ x) (covDeriv2 φ A₂ x)

/-! ### 2. Bogomol'nyi Completion of Squares for the Hamiltonian Density -/

/-- Two-dimensional static Born-Infeld Abelian Higgs Hamiltonian density with general scalar
potential $V(|\phi|^2)$. -/
noncomputable def generalBornInfeldHamiltonian (β : ℝ) (V : ℝ → ℝ) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) - 1) / β +
    (1 / 2 : ℝ) * (‖covDeriv1 φ A₁ x‖ ^ 2 + ‖covDeriv2 φ A₂ x‖ ^ 2) +
    V (Complex.normSq (φ x))

/-- Defining equality for `generalBornInfeldHamiltonian`. -/
theorem generalBornInfeldHamiltonian_def (β : ℝ) (V : ℝ → ℝ) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    generalBornInfeldHamiltonian β V φ A₁ A₂ x =
      (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) - 1) / β +
        (1 / 2 : ℝ) * (‖covDeriv1 φ A₁ x‖ ^ 2 + ‖covDeriv2 φ A₂ x‖ ^ 2) +
        V (Complex.normSq (φ x)) := by rfl

/-- Specializing `generalBornInfeldHamiltonian` to `bornInfeldPotential β` recovers
`bornInfeldHamiltonian`. -/
theorem bornInfeldHamiltonian_eq_generalBornInfeldHamiltonian (β : ℝ) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    bornInfeldHamiltonian β φ A₁ A₂ x =
      generalBornInfeldHamiltonian β (bornInfeldPotential β) φ A₁ A₂ x := by
  rw [bornInfeldHamiltonian_def, generalBornInfeldHamiltonian_def]

/-- Sum of the three Bogomol'nyi square terms in the Hamiltonian decomposition. -/
noncomputable def bogomolnyiSquareDensity (β sgn : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) : ℝ :=
  (fieldStrength12 A₁ A₂ x +
      sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
        (Complex.normSq (φ x) - 1)) ^ 2 /
    (2 * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
  (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
      Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1) ^ 2 /
    (2 * β * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
  (1 / 2 : ℝ) * ‖covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x‖ ^ 2

/-- Defining equality for `bogomolnyiSquareDensity`. -/
theorem bogomolnyiSquareDensity_def (β sgn : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) :
    bogomolnyiSquareDensity β sgn φ A₁ A₂ x =
      (fieldStrength12 A₁ A₂ x +
          sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
            (Complex.normSq (φ x) - 1)) ^ 2 /
        (2 * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
      (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
          Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1) ^ 2 /
        (2 * β * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
      (1 / 2 : ℝ) * ‖covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x‖ ^ 2 := by rfl

/-- Bogomol'nyi completion of squares for the static Born-Infeld Hamiltonian density with an
arbitrary scalar potential $V(|\phi|^2)$. -/
theorem generalBornInfeldHamiltonian_bogomolnyi_decomp {β sgn : ℝ} (hβ : β ≠ 0)
    (hsgn : sgn ^ 2 = 1) (V : ℝ → ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hF : 0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)
    (hrad : 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x))) :
    generalBornInfeldHamiltonian β V φ A₁ A₂ x =
      (fieldStrength12 A₁ A₂ x +
          sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
            (Complex.normSq (φ x) - 1)) ^ 2 /
        (2 * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
      (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
          Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1) ^ 2 /
        (2 * β * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) -
      1 / β - (sgn / 2) * fieldStrength12 A₁ A₂ x * (Complex.normSq (φ x) - 1) +
      (1 / β) * Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) +
      (1 / 2 : ℝ) * ‖covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x‖ ^ 2 +
      (sgn / 2) * vorticityTerm φ A₁ A₂ x + V (Complex.normSq (φ x)) := by
  rw [generalBornInfeldHamiltonian_def, covDeriv_norm_sq_decomp hsgn φ A₁ A₂ x]
  set F := fieldStrength12 A₁ A₂ x
  set s := Complex.normSq (φ x)
  set S := Real.sqrt (1 + β * F ^ 2)
  set Q := Real.sqrt (bornInfeldFieldRadical β s)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hF).ne'
  have hS_sq : S ^ 2 = 1 + β * F ^ 2 := Real.sq_sqrt hF.le
  have hQ_sq : Q ^ 2 = 1 - (β / 4) * (s - 1) ^ 2 :=
    (Real.sq_sqrt hrad).trans (bornInfeldFieldRadical_def β s)
  have hnum : β * (F + sgn * (1 / 2 : ℝ) * S * (s - 1)) ^ 2 + (S * Q - 1) ^ 2 =
      2 * S ^ 2 + β * sgn * F * S * (s - 1) - 2 * S * Q := by
    calc β * (F + sgn * (1 / 2 : ℝ) * S * (s - 1)) ^ 2 + (S * Q - 1) ^ 2
      _ = (1 + β * F ^ 2) + β * sgn * F * S * (s - 1) +
          S ^ 2 * ((β / 4) * sgn ^ 2 * (s - 1) ^ 2 + Q ^ 2) - 2 * S * Q := by ring
      _ = 2 * S ^ 2 + β * sgn * F * S * (s - 1) - 2 * S * Q := by
          rw [← hS_sq, hsgn, hQ_sq]; ring
  have hmag : (S - 1) / β =
      (F + sgn * (1 / 2 : ℝ) * S * (s - 1)) ^ 2 / (2 * S) + (S * Q - 1) ^ 2 / (2 * β * S) -
        1 / β - (sgn / 2) * F * (s - 1) + (1 / β) * Q := by
    apply eq_of_sub_eq_zero
    field_simp [hβ, hS_ne]
    linear_combination -4 * hnum
  rw [hmag]
  ring

/-- Pointwise Bogomol'nyi completion of squares for the self-dual Hamiltonian density
`bornInfeldHamiltonian`. -/
theorem bornInfeldHamiltonian_bogomolnyi_decomp {β sgn : ℝ} (hβ : β ≠ 0) (hsgn : sgn ^ 2 = 1)
    (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hF : 0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)
    (hrad : 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x))) :
    bornInfeldHamiltonian β φ A₁ A₂ x =
      (fieldStrength12 A₁ A₂ x +
          sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
            (Complex.normSq (φ x) - 1)) ^ 2 /
        (2 * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
      (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
          Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1) ^ 2 /
        (2 * β * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
      (1 / 2 : ℝ) * ‖covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x‖ ^ 2 -
      (sgn / 2) * fieldStrength12 A₁ A₂ x * (Complex.normSq (φ x) - 1) +
      (sgn / 2) * vorticityTerm φ A₁ A₂ x := by
  rw [bornInfeldHamiltonian_eq_generalBornInfeldHamiltonian,
    generalBornInfeldHamiltonian_bogomolnyi_decomp hβ hsgn (bornInfeldPotential β) φ A₁ A₂ x
      hF hrad,
    bornInfeldPotential_def]
  ring

/-- Compact form of the self-dual Hamiltonian decomposition separating `bogomolnyiSquareDensity`,
the topological flux density, and the zero-mean vorticity-flux difference. -/
theorem bornInfeldHamiltonian_eq_bogomolnyiSquareDensity {β sgn : ℝ} (hβ : β ≠ 0)
    (hsgn : sgn ^ 2 = 1) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hF : 0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)
    (hrad : 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x))) :
    bornInfeldHamiltonian β φ A₁ A₂ x =
      bogomolnyiSquareDensity β sgn φ A₁ A₂ x + (sgn / 2) * fieldStrength12 A₁ A₂ x +
        (sgn / 2) * (vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) := by
  rw [bornInfeldHamiltonian_bogomolnyi_decomp hβ hsgn φ A₁ A₂ x hF hrad,
    bogomolnyiSquareDensity_def]
  ring

/-- For $\beta > 0$, the Bogomol'nyi square density is everywhere nonnegative. -/
theorem bogomolnyiSquareDensity_nonneg {β : ℝ} (hβ : 0 < β) (sgn : ℝ) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    0 ≤ bogomolnyiSquareDensity β sgn φ A₁ A₂ x := by
  rw [bogomolnyiSquareDensity_def]
  have hS : 0 < Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

/-- For $\beta > 0$, `bogomolnyiSquareDensity` vanishes at $x$ if and only if all three
first-order Bogomol'nyi equations hold at $x$. -/
theorem bogomolnyiSquareDensity_eq_zero_iff {β : ℝ} (hβ : 0 < β) (sgn : ℝ) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    bogomolnyiSquareDensity β sgn φ A₁ A₂ x = 0 ↔
      fieldStrength12 A₁ A₂ x +
          sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
            (Complex.normSq (φ x) - 1) = 0 ∧
        Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
            Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1 = 0 ∧
        covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x = 0 := by
  rw [bogomolnyiSquareDensity_def]
  set S := Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  set A := fieldStrength12 A₁ A₂ x + sgn * (1 / 2 : ℝ) * S * (Complex.normSq (φ x) - 1)
  set B := S * Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1
  set C := covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x
  have h1 : 0 ≤ A ^ 2 / (2 * S) := by positivity
  have h2 : 0 ≤ B ^ 2 / (2 * β * S) := by positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * ‖C‖ ^ 2 := by positivity
  refine ⟨fun hsum ↦ ⟨?_, ?_, ?_⟩, fun ⟨hA, hB, hC⟩ ↦ by simp [hA, hB, hC]⟩
  · exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith : A ^ 2 / (2 * S) = 0)).resolve_right
      (by positivity))
  · exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
      (by linarith : B ^ 2 / (2 * β * S) = 0)).resolve_right (by positivity))
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖C‖ ^ 2 = 0))

/-! ### 3. Curl Identity and Integrated Bogomol'nyi Energy Lower Bound -/

private lemma hasDerivAt_fst_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {x : ℝ × ℝ} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ g (t, x.2)) (fderiv ℝ g x (1, 0)) x.1 :=
  hg.hasFDerivAt.comp_hasDerivAt x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))

private lemma hasDerivAt_snd_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {x : ℝ × ℝ} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ g (x.1, t)) (fderiv ℝ g x (0, 1)) x.2 :=
  hg.hasFDerivAt.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))

/-- First component $J_1 = \mathrm{Im}(\overline{\phi} D_1 \phi)$ of the gauge-invariant current. -/
noncomputable def gaugeCurrent1 (φ : ℝ × ℝ → ℂ) (A₁ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (starRingEnd ℂ (φ x) * covDeriv1 φ A₁ x).im

/-- Defining equality for `gaugeCurrent1`. -/
theorem gaugeCurrent1_def (φ : ℝ × ℝ → ℂ) (A₁ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gaugeCurrent1 φ A₁ x = (starRingEnd ℂ (φ x) * covDeriv1 φ A₁ x).im := by rfl

/-- Second component $J_2 = \mathrm{Im}(\overline{\phi} D_2 \phi)$ of the gauge-invariant
current. -/
noncomputable def gaugeCurrent2 (φ : ℝ × ℝ → ℂ) (A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (starRingEnd ℂ (φ x) * covDeriv2 φ A₂ x).im

/-- Defining equality for `gaugeCurrent2`. -/
theorem gaugeCurrent2_def (φ : ℝ × ℝ → ℂ) (A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gaugeCurrent2 φ A₂ x = (starRingEnd ℂ (φ x) * covDeriv2 φ A₂ x).im := by rfl

private lemma hasDerivAt_star_mul_covDeriv2 {φ : ℝ × ℝ → ℂ} {A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₂ : ContDiff ℝ 1 A₂) (x : ℝ × ℝ) :
    HasDerivAt (fun t ↦ starRingEnd ℂ (φ (t, x.2)) * covDeriv2 φ A₂ (t, x.2))
      (starRingEnd ℂ (fderiv ℝ φ x (1, 0)) * covDeriv2 φ A₂ x +
        starRingEnd ℂ (φ x) *
          (fderiv ℝ (fderiv ℝ φ) x (1, 0) (0, 1) -
            Complex.I * ((fderiv ℝ A₂ x (1, 0) : ℂ) * φ x +
              (A₂ x : ℂ) * fderiv ℝ φ x (1, 0)))) x.1 := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hA₂_d : Differentiable ℝ A₂ := hA₂.differentiable (by simp)
  have hφ'_d : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hstar : HasDerivAt (fun t ↦ starRingEnd ℂ (φ (t, x.2)))
      (starRingEnd ℂ (fderiv ℝ φ x (1, 0))) x.1 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x.1
      (hasDerivAt_fst_slice (hφ_d x))
  have hmixed : HasDerivAt (fun t ↦ fderiv ℝ φ (t, x.2) (0, 1))
      (fderiv ℝ (fderiv ℝ φ) x (1, 0) (0, 1)) x.1 := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt.comp x
        (hφ'_d x).hasFDerivAt).comp_hasDerivAt x.1
        ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
  have hprod : HasDerivAt (fun t ↦ (A₂ (t, x.2) : ℂ) * φ (t, x.2))
      ((fderiv ℝ A₂ x (1, 0) : ℂ) * φ x + (A₂ x : ℂ) * fderiv ℝ φ x (1, 0)) x.1 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x.1 (hasDerivAt_fst_slice (hA₂_d x))).mul
      (hasDerivAt_fst_slice (hφ_d x))
  refine hstar.mul ((hmixed.sub (hprod.const_mul Complex.I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_))
  dsimp
  rw [covDeriv2_def, (hasDerivAt_snd_slice (hφ_d (t, x.2))).deriv]
  ring

private lemma hasDerivAt_star_mul_covDeriv1 {φ : ℝ × ℝ → ℂ} {A₁ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (x : ℝ × ℝ) :
    HasDerivAt (fun t ↦ starRingEnd ℂ (φ (x.1, t)) * covDeriv1 φ A₁ (x.1, t))
      (starRingEnd ℂ (fderiv ℝ φ x (0, 1)) * covDeriv1 φ A₁ x +
        starRingEnd ℂ (φ x) *
          (fderiv ℝ (fderiv ℝ φ) x (0, 1) (1, 0) -
            Complex.I * ((fderiv ℝ A₁ x (0, 1) : ℂ) * φ x +
              (A₁ x : ℂ) * fderiv ℝ φ x (0, 1)))) x.2 := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hA₁_d : Differentiable ℝ A₁ := hA₁.differentiable (by simp)
  have hφ'_d : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hstar : HasDerivAt (fun t ↦ starRingEnd ℂ (φ (x.1, t)))
      (starRingEnd ℂ (fderiv ℝ φ x (0, 1))) x.2 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x.2
      (hasDerivAt_snd_slice (hφ_d x))
  have hmixed : HasDerivAt (fun t ↦ fderiv ℝ φ (x.1, t) (1, 0))
      (fderiv ℝ (fderiv ℝ φ) x (0, 1) (1, 0)) x.2 := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt.comp x
        (hφ'_d x).hasFDerivAt).comp_hasDerivAt x.2
        ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
  have hprod : HasDerivAt (fun t ↦ (A₁ (x.1, t) : ℂ) * φ (x.1, t))
      ((fderiv ℝ A₁ x (0, 1) : ℂ) * φ x + (A₁ x : ℂ) * fderiv ℝ φ x (0, 1)) x.2 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x.2 (hasDerivAt_snd_slice (hA₁_d x))).mul
      (hasDerivAt_snd_slice (hφ_d x))
  refine hstar.mul ((hmixed.sub (hprod.const_mul Complex.I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_))
  dsimp
  rw [covDeriv1_def, (hasDerivAt_fst_slice (hφ_d (x.1, t))).deriv]
  ring

/-- Pointwise complex curl identity
$\partial_1(\overline{\phi} D_2\phi) - \partial_2(\overline{\phi} D_1\phi)
  = \overline{D_1\phi}\,D_2\phi - D_1\phi\,\overline{D_2\phi} - i |\phi|^2 F_{12}$
for $C^2$ scalar fields and $C^1$ gauge potentials. -/
theorem curl_star_mul_covDeriv {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (hA₂ : ContDiff ℝ 1 A₂) (x : ℝ × ℝ) :
    deriv (fun t ↦ starRingEnd ℂ (φ (t, x.2)) * covDeriv2 φ A₂ (t, x.2)) x.1 -
      deriv (fun t ↦ starRingEnd ℂ (φ (x.1, t)) * covDeriv1 φ A₁ (x.1, t)) x.2 =
      starRingEnd ℂ (covDeriv1 φ A₁ x) * covDeriv2 φ A₂ x -
        covDeriv1 φ A₁ x * starRingEnd ℂ (covDeriv2 φ A₂ x) -
        Complex.I * (Complex.normSq (φ x) : ℂ) * (fieldStrength12 A₁ A₂ x : ℂ) := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hA₁_d : Differentiable ℝ A₁ := hA₁.differentiable (by simp)
  have hA₂_d : Differentiable ℝ A₂ := hA₂.differentiable (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ φ) x (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ φ) x (0, 1) (1, 0) :=
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  rw [(hasDerivAt_star_mul_covDeriv2 hφ hA₂ x).deriv,
    (hasDerivAt_star_mul_covDeriv1 hφ hA₁ x).deriv, hsymm, covDeriv1_def, covDeriv2_def,
    fieldStrength12_def, (hasDerivAt_fst_slice (hφ_d x)).deriv,
    (hasDerivAt_snd_slice (hφ_d x)).deriv, (hasDerivAt_fst_slice (hA₂_d x)).deriv,
    (hasDerivAt_snd_slice (hA₁_d x)).deriv, ← Complex.mul_conj]
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring_nf

/-- Pointwise divergence identity expressing the integrand
$\mathrm{vorticityTerm}(x) - |\phi(x)|^2 F_{12}(x)$ as the two-dimensional curl
$\partial_1 J_2(x) - \partial_2 J_1(x)$ of the gauge-invariant current. -/
theorem vorticityTerm_sub_fieldStrength_eq_curl {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA₁ : ContDiff ℝ 1 A₁) (hA₂ : ContDiff ℝ 1 A₂) (x : ℝ × ℝ) :
    vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x =
      deriv (fun t ↦ gaugeCurrent2 φ A₂ (t, x.2)) x.1 -
        deriv (fun t ↦ gaugeCurrent1 φ A₁ (x.1, t)) x.2 := by
  have hd2 : HasDerivAt (fun t ↦ gaugeCurrent2 φ A₂ (t, x.2))
      (deriv (fun t ↦ starRingEnd ℂ (φ (t, x.2)) * covDeriv2 φ A₂ (t, x.2)) x.1).im x.1 := by
    have h := hasDerivAt_star_mul_covDeriv2 hφ hA₂ x
    rw [← h.deriv] at h
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x.1 h
  have hd1 : HasDerivAt (fun t ↦ gaugeCurrent1 φ A₁ (x.1, t))
      (deriv (fun t ↦ starRingEnd ℂ (φ (x.1, t)) * covDeriv1 φ A₁ (x.1, t)) x.2).im x.2 := by
    have h := hasDerivAt_star_mul_covDeriv1 hφ hA₁ x
    rw [← h.deriv] at h
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x.2 h
  rw [hd2.deriv, hd1.deriv, ← Complex.sub_im, curl_star_mul_covDeriv hφ hA₁ hA₂ x,
    vorticityTerm_def]
  simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]

private lemma integrable_bogomolnyiSquareDensity_of_integrable {β sgn : ℝ} (hβ : β ≠ 0)
    (hsgn : sgn ^ 2 = 1) {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hF_pos : ∀ x, 0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)
    (hrad : ∀ x, 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x)))
    (hH_int : Integrable (bornInfeldHamiltonian β φ A₁ A₂) volume)
    (hF_int : Integrable (fieldStrength12 A₁ A₂) volume)
    (hvort_int : Integrable
      (fun x ↦ vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) volume) :
    Integrable (bogomolnyiSquareDensity β sgn φ A₁ A₂) volume := by
  refine ((hH_int.sub (hF_int.const_mul (sgn / 2))).sub (hvort_int.const_mul (sgn / 2))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp
  rw [bornInfeldHamiltonian_eq_bogomolnyiSquareDensity hβ hsgn φ A₁ A₂ x (hF_pos x) (hrad x)]
  ring

/-- Integrated Bogomol'nyi energy decomposition on $\mathbb{R}^2$ under zero net vorticity-flux
boundary integral. -/
theorem integral_bornInfeldHamiltonian_eq {β sgn : ℝ} (hβ : β ≠ 0) (hsgn : sgn ^ 2 = 1)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hF_pos : ∀ x, 0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)
    (hrad : ∀ x, 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x)))
    (hH_int : Integrable (bornInfeldHamiltonian β φ A₁ A₂) volume)
    (hF_int : Integrable (fieldStrength12 A₁ A₂) volume)
    (hvort_int : Integrable
      (fun x ↦ vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) volume)
    (hvort_zero : ∫ x, (vorticityTerm φ A₁ A₂ x -
      Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) = 0) :
    ∫ x, bornInfeldHamiltonian β φ A₁ A₂ x =
      (∫ x, bogomolnyiSquareDensity β sgn φ A₁ A₂ x) +
        (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x := by
  have hB_int : Integrable (bogomolnyiSquareDensity β sgn φ A₁ A₂) volume :=
    integrable_bogomolnyiSquareDensity_of_integrable hβ hsgn hF_pos hrad hH_int hF_int hvort_int
  have hBF_int : Integrable (fun x ↦ bogomolnyiSquareDensity β sgn φ A₁ A₂ x +
      (sgn / 2) * fieldStrength12 A₁ A₂ x) volume :=
    hB_int.add (hF_int.const_mul (sgn / 2))
  simp_rw [fun x ↦ bornInfeldHamiltonian_eq_bogomolnyiSquareDensity hβ hsgn φ A₁ A₂ x
    (hF_pos x) (hrad x)]
  rw [integral_add hBF_int (hvort_int.const_mul (sgn / 2)),
    integral_add hB_int (hF_int.const_mul (sgn / 2)), integral_const_mul, integral_const_mul,
    hvort_zero, mul_zero, add_zero]

/-- Integrated Bogomol'nyi energy lower bound on $\mathbb{R}^2$ for $\beta > 0$ and
$\mathrm{sgn}^2 = 1$. -/
theorem bogomolnyi_energy_lower_bound {β sgn : ℝ} (hβ : 0 < β) (hsgn : sgn ^ 2 = 1)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hrad : ∀ x, 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x)))
    (hH_int : Integrable (bornInfeldHamiltonian β φ A₁ A₂) volume)
    (hF_int : Integrable (fieldStrength12 A₁ A₂) volume)
    (hvort_int : Integrable
      (fun x ↦ vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) volume)
    (hvort_zero : ∫ x, (vorticityTerm φ A₁ A₂ x -
      Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) = 0) :
    (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x ≤ ∫ x, bornInfeldHamiltonian β φ A₁ A₂ x := by
  rw [integral_bornInfeldHamiltonian_eq hβ.ne' hsgn (fun _ ↦ by positivity) hrad hH_int hF_int
    hvort_int hvort_zero]
  have hnn : 0 ≤ bogomolnyiSquareDensity β sgn φ A₁ A₂ :=
    bogomolnyiSquareDensity_nonneg hβ sgn φ A₁ A₂
  have hint_nn : 0 ≤ ∫ x, bogomolnyiSquareDensity β sgn φ A₁ A₂ x := integral_nonneg hnn
  linarith

/-- Saturation of the Bogomol'nyi energy lower bound on $\mathbb{R}^2$ holds if and only if the
first-order Bogomol'nyi equations hold almost everywhere with respect to Lebesgue measure. -/
theorem bogomolnyi_energy_eq_iff_ae {β sgn : ℝ} (hβ : 0 < β) (hsgn : sgn ^ 2 = 1)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hrad : ∀ x, 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x)))
    (hH_int : Integrable (bornInfeldHamiltonian β φ A₁ A₂) volume)
    (hF_int : Integrable (fieldStrength12 A₁ A₂) volume)
    (hvort_int : Integrable
      (fun x ↦ vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) volume)
    (hvort_zero : ∫ x, (vorticityTerm φ A₁ A₂ x -
      Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) = 0) :
    ∫ x, bornInfeldHamiltonian β φ A₁ A₂ x = (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x ↔
      ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)),
        fieldStrength12 A₁ A₂ x +
            sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
              (Complex.normSq (φ x) - 1) = 0 ∧
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
              Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1 = 0 ∧
          covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x = 0 := by
  have hF_pos : ∀ x, 0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2 := fun _ ↦ by positivity
  have hB_int : Integrable (bogomolnyiSquareDensity β sgn φ A₁ A₂) volume :=
    integrable_bogomolnyiSquareDensity_of_integrable hβ.ne' hsgn hF_pos hrad hH_int hF_int
      hvort_int
  rw [integral_bornInfeldHamiltonian_eq hβ.ne' hsgn hF_pos hrad hH_int hF_int hvort_int hvort_zero]
  have heq : ((∫ x, bogomolnyiSquareDensity β sgn φ A₁ A₂ x) +
      (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x = (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x) ↔
      ∫ x, bogomolnyiSquareDensity β sgn φ A₁ A₂ x = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, integral_eq_zero_iff_of_nonneg (bogomolnyiSquareDensity_nonneg hβ sgn φ A₁ A₂) hB_int]
  exact Filter.eventually_congr
    (Filter.Eventually.of_forall (bogomolnyiSquareDensity_eq_zero_iff hβ sgn φ A₁ A₂))

/-- For continuous fields and covariant derivatives, the Bogomol'nyi energy lower bound on
$\mathbb{R}^2$ is attained if and only if `IsBogomolnyiSystem β sgn φ A₁ A₂` holds everywhere. -/
theorem bogomolnyi_energy_eq_iff_isBogomolnyiSystem {β sgn : ℝ} (hβ : 0 < β) (hsgn : sgn ^ 2 = 1)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ_cont : Continuous φ) (hF_cont : Continuous (fieldStrength12 A₁ A₂))
    (hD1_cont : Continuous (covDeriv1 φ A₁)) (hD2_cont : Continuous (covDeriv2 φ A₂))
    (hrad : ∀ x, 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x)))
    (hH_int : Integrable (bornInfeldHamiltonian β φ A₁ A₂) volume)
    (hF_int : Integrable (fieldStrength12 A₁ A₂) volume)
    (hvort_int : Integrable
      (fun x ↦ vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) volume)
    (hvort_zero : ∫ x, (vorticityTerm φ A₁ A₂ x -
      Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) = 0) :
    ∫ x, bornInfeldHamiltonian β φ A₁ A₂ x = (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x ↔
      IsBogomolnyiSystem β sgn φ A₁ A₂ := by
  have hB_cont : Continuous (bogomolnyiSquareDensity β sgn φ A₁ A₂) := by
    have hS : ∀ x, 0 < Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) :=
      fun _ ↦ Real.sqrt_pos.mpr (by positivity)
    have hfn : bogomolnyiSquareDensity β sgn φ A₁ A₂ = fun x ↦
        (fieldStrength12 A₁ A₂ x +
            sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
              (Complex.normSq (φ x) - 1)) ^ 2 /
          (2 * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
        (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
            Real.sqrt (1 - (β / 4) * (Complex.normSq (φ x) - 1) ^ 2) - 1) ^ 2 /
          (2 * β * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)) +
        (1 / 2 : ℝ) * ‖covDeriv1 φ A₁ x + sgn * Complex.I * covDeriv2 φ A₂ x‖ ^ 2 := by
      ext x
      rw [bogomolnyiSquareDensity_def, bornInfeldFieldRadical_def]
    rw [hfn]
    fun_prop (disch := intro x; specialize hS x; positivity)
  rw [bogomolnyi_energy_eq_iff_ae hβ hsgn hrad hH_int hF_int hvort_int hvort_zero,
    isBogomolnyiSystem_def]
  refine ⟨fun hae x ↦ ?_, Filter.Eventually.of_forall⟩
  have hae_B : bogomolnyiSquareDensity β sgn φ A₁ A₂ =ᵐ[volume] 0 :=
    hae.mono fun y hy ↦ (bogomolnyiSquareDensity_eq_zero_iff hβ sgn φ A₁ A₂ y).mpr hy
  exact (bogomolnyiSquareDensity_eq_zero_iff hβ sgn φ A₁ A₂ x).mp
    (congrFun (MeasureTheory.Measure.eq_of_ae_eq hae_B hB_cont continuous_const) x)

/-- Specialization of `bogomolnyi_energy_eq_iff_isBogomolnyiSystem` to $C^1$ fields
$(\phi, A_1, A_2)$. -/
theorem bogomolnyi_energy_eq_iff_of_contDiff {β sgn : ℝ} (hβ : 0 < β) (hsgn : sgn ^ 2 = 1)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hA₁ : ContDiff ℝ 1 A₁) (hA₂ : ContDiff ℝ 1 A₂)
    (hrad : ∀ x, 0 ≤ bornInfeldFieldRadical β (Complex.normSq (φ x)))
    (hH_int : Integrable (bornInfeldHamiltonian β φ A₁ A₂) volume)
    (hF_int : Integrable (fieldStrength12 A₁ A₂) volume)
    (hvort_int : Integrable
      (fun x ↦ vorticityTerm φ A₁ A₂ x - Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) volume)
    (hvort_zero : ∫ x, (vorticityTerm φ A₁ A₂ x -
      Complex.normSq (φ x) * fieldStrength12 A₁ A₂ x) = 0) :
    ∫ x, bornInfeldHamiltonian β φ A₁ A₂ x = (sgn / 2) * ∫ x, fieldStrength12 A₁ A₂ x ↔
      IsBogomolnyiSystem β sgn φ A₁ A₂ := by
  have hφ_d : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hA₁_d : Differentiable ℝ A₁ := hA₁.differentiable one_ne_zero
  have hA₂_d : Differentiable ℝ A₂ := hA₂.differentiable one_ne_zero
  have hF_c : Continuous (fieldStrength12 A₁ A₂) := by
    have heq : fieldStrength12 A₁ A₂ = fun x ↦ fderiv ℝ A₂ x (1, 0) - fderiv ℝ A₁ x (0, 1) :=
      funext fun x ↦ by
        rw [fieldStrength12_def, (hasDerivAt_fst_slice (hA₂_d x)).deriv,
          (hasDerivAt_snd_slice (hA₁_d x)).deriv]
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      (hA₂.continuous_fderiv one_ne_zero)).sub
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hA₁.continuous_fderiv one_ne_zero))
  have hD1_c : Continuous (covDeriv1 φ A₁) := by
    have heq : covDeriv1 φ A₁ = fun x ↦ fderiv ℝ φ x (1, 0) - Complex.I * (A₁ x : ℂ) * φ x :=
      funext fun x ↦ by rw [covDeriv1_def, (hasDerivAt_fst_slice (hφ_d x)).deriv]
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hA₁.continuous)).mul hφ.continuous)
  have hD2_c : Continuous (covDeriv2 φ A₂) := by
    have heq : covDeriv2 φ A₂ = fun x ↦ fderiv ℝ φ x (0, 1) - Complex.I * (A₂ x : ℂ) * φ x :=
      funext fun x ↦ by rw [covDeriv2_def, (hasDerivAt_snd_slice (hφ_d x)).deriv]
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hA₂.continuous)).mul hφ.continuous)
  exact bogomolnyi_energy_eq_iff_isBogomolnyiSystem hβ hsgn hφ.continuous hF_c hD1_c hD2_c hrad
    hH_int hF_int hvort_int hvort_zero

/-! ### 4. Spatial Rescaling and Derrick-Pohozaev Virial Identity -/

private lemma deriv_comp_mul_left_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ → E) (t : ℝ) :
    deriv (fun s ↦ f (c * s)) t = c • deriv f (c * t) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hf : DifferentiableAt ℝ f (c * t)
    · simpa [Function.comp_def] using
        (hf.hasDerivAt.scomp t ((hasDerivAt_id t).const_mul c)).deriv
    · have hnf : ¬ DifferentiableAt ℝ (fun s ↦ f (c * s)) t := fun hg ↦ hf <| by
        have hcomp : f = (fun s ↦ f (c * s)) ∘ (fun u ↦ c⁻¹ * u) :=
          funext fun u ↦ by simp [mul_inv_cancel_left₀ hc]
        rw [hcomp]
        have heq : t = c⁻¹ * (c * t) := by field_simp [hc]
        rw [heq] at hg
        exact hg.comp (c * t) (differentiableAt_id.const_mul c⁻¹)
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf, smul_zero]

private lemma isAddHaarMeasure_volume_prod :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  have _ : Measure.IsAddLeftInvariant (volume : Measure (ℝ × ℝ)) :=
    ⟨fun g ↦ by
      rw [Measure.volume_eq_prod,
        show (fun x : ℝ × ℝ ↦ g + x) = Prod.map (g.1 + ·) (g.2 + ·) from rfl,
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        map_add_left_eq_self, map_add_left_eq_self]⟩
  exact {}

/-- Spatially rescaled complex scalar field $\phi^\lambda(x) = \phi(\lambda \cdot x)$. -/
def rescaledScalar (lam : ℝ) (φ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  φ (lam • x)

/-- Defining equality for `rescaledScalar`. -/
theorem rescaledScalar_def (lam : ℝ) (φ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    rescaledScalar lam φ x = φ (lam • x) := by rfl

@[simp]
theorem rescaledScalar_apply (lam : ℝ) (φ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    rescaledScalar lam φ x = φ (lam • x) := by rfl

/-- Spatially rescaled gauge potential $A_i^\lambda(x) = \lambda A_i(\lambda \cdot x)$. -/
def rescaledGauge (lam : ℝ) (A : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  lam * A (lam • x)

/-- Defining equality for `rescaledGauge`. -/
theorem rescaledGauge_def (lam : ℝ) (A : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    rescaledGauge lam A x = lam * A (lam • x) := by rfl

@[simp]
theorem rescaledGauge_apply (lam : ℝ) (A : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    rescaledGauge lam A x = lam * A (lam • x) := by rfl

/-- Scaling law $D_1 \phi^\lambda(x) = \lambda (D_1 \phi)(\lambda \cdot x)$. -/
theorem covDeriv1_rescaled (lam : ℝ) (φ : ℝ × ℝ → ℂ) (A₁ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    covDeriv1 (rescaledScalar lam φ) (rescaledGauge lam A₁) x =
      (lam : ℂ) * covDeriv1 φ A₁ (lam • x) := by
  rcases x with ⟨x₁, x₂⟩
  rw [covDeriv1_def, covDeriv1_def]
  simp only [rescaledScalar_apply, rescaledGauge_apply, Prod.smul_mk, smul_eq_mul,
    Complex.ofReal_mul]
  rw [deriv_comp_mul_left_real lam (fun s ↦ φ (s, lam * x₂)) x₁, Complex.real_smul]
  ring

/-- Scaling law $D_2 \phi^\lambda(x) = \lambda (D_2 \phi)(\lambda \cdot x)$. -/
theorem covDeriv2_rescaled (lam : ℝ) (φ : ℝ × ℝ → ℂ) (A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    covDeriv2 (rescaledScalar lam φ) (rescaledGauge lam A₂) x =
      (lam : ℂ) * covDeriv2 φ A₂ (lam • x) := by
  rcases x with ⟨x₁, x₂⟩
  rw [covDeriv2_def, covDeriv2_def]
  simp only [rescaledScalar_apply, rescaledGauge_apply, Prod.smul_mk, smul_eq_mul,
    Complex.ofReal_mul]
  rw [deriv_comp_mul_left_real lam (fun s ↦ φ (lam * x₁, s)) x₂, Complex.real_smul]
  ring

/-- Scaling law $F_{12}^\lambda(x) = \lambda^2 F_{12}(\lambda \cdot x)$. -/
theorem fieldStrength12_rescaled (lam : ℝ) (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fieldStrength12 (rescaledGauge lam A₁) (rescaledGauge lam A₂) x =
      lam ^ 2 * fieldStrength12 A₁ A₂ (lam • x) := by
  rcases x with ⟨x₁, x₂⟩
  rw [fieldStrength12_def, fieldStrength12_def]
  simp only [rescaledGauge_apply, Prod.smul_mk, smul_eq_mul]
  have hd1 : deriv (fun t ↦ lam * A₂ (lam * t, lam * x₂)) x₁ =
      lam * (lam * deriv (fun s ↦ A₂ (s, lam * x₂)) (lam * x₁)) := by
    rw [show (fun t ↦ lam * A₂ (lam * t, lam * x₂)) =
      fun t ↦ lam • A₂ (lam * t, lam * x₂) from rfl, deriv_fun_const_smul_field,
      deriv_comp_mul_left_real lam (fun s ↦ A₂ (s, lam * x₂)) x₁, smul_eq_mul, smul_eq_mul]
  have hd2 : deriv (fun t ↦ lam * A₁ (lam * x₁, lam * t)) x₂ =
      lam * (lam * deriv (fun s ↦ A₁ (lam * x₁, s)) (lam * x₂)) := by
    rw [show (fun t ↦ lam * A₁ (lam * x₁, lam * t)) =
      fun t ↦ lam • A₁ (lam * x₁, lam * t) from rfl, deriv_fun_const_smul_field,
      deriv_comp_mul_left_real lam (fun s ↦ A₁ (lam * x₁, s)) x₂, smul_eq_mul, smul_eq_mul]
  rw [hd1, hd2]
  ring

/-- Pointwise rescaled Hamiltonian density formula. -/
theorem generalBornInfeldHamiltonian_rescaled (β lam : ℝ) (V : ℝ → ℝ) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    generalBornInfeldHamiltonian β V (rescaledScalar lam φ)
        (rescaledGauge lam A₁) (rescaledGauge lam A₂) x =
      (Real.sqrt (1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ (lam • x)) ^ 2) - 1) / β +
        (lam ^ 2 / 2) * (‖covDeriv1 φ A₁ (lam • x)‖ ^ 2 + ‖covDeriv2 φ A₂ (lam • x)‖ ^ 2) +
        V (Complex.normSq (φ (lam • x))) := by
  rw [generalBornInfeldHamiltonian_def, fieldStrength12_rescaled, covDeriv1_rescaled,
    covDeriv2_rescaled, rescaledScalar_apply,
    show 1 + β * (lam ^ 2 * fieldStrength12 A₁ A₂ (lam • x)) ^ 2 =
      1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ (lam • x)) ^ 2 by ring]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Rescaled energy integral identity on $\mathbb{R}^2$ for $\lambda > 0$, showing scale
invariance of the covariant kinetic energy and explicit $\lambda$-dependence of the magnetic and
potential terms. -/
theorem integral_rescaled_generalBornInfeldHamiltonian {β lam : ℝ} (hlam : 0 < lam) (V : ℝ → ℝ)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hmp_int : Integrable (fun y ↦
      (Real.sqrt (1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
        V (Complex.normSq (φ y))) volume)
    (hkin_int : Integrable (fun y ↦ ‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2) volume) :
    ∫ x, generalBornInfeldHamiltonian β V (rescaledScalar lam φ)
        (rescaledGauge lam A₁) (rescaledGauge lam A₂) x =
      lam⁻¹ ^ 2 * (∫ y,
        ((Real.sqrt (1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
          V (Complex.normSq (φ y)))) +
      (1 / 2 : ℝ) * ∫ y, (‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_prod
  let f₁ : ℝ × ℝ → ℝ := fun y ↦
    (Real.sqrt (1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
      V (Complex.normSq (φ y))
  let f₂ : ℝ × ℝ → ℝ := fun y ↦ ‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2
  have heq : ∀ x, generalBornInfeldHamiltonian β V (rescaledScalar lam φ)
      (rescaledGauge lam A₁) (rescaledGauge lam A₂) x =
      f₁ (lam • x) + (lam ^ 2 / 2) * f₂ (lam • x) := fun x ↦ by
    dsimp [f₁, f₂]
    rw [generalBornInfeldHamiltonian_rescaled]
    ring
  simp_rw [heq]
  rw [integral_add (hmp_int.comp_smul hlam.ne') ((hkin_int.comp_smul hlam.ne').const_mul _),
    integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume f₁ lam (hR := hlam.le),
    Measure.integral_comp_smul_of_nonneg volume f₂ lam (hR := hlam.le)]
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  simp only [hfin, smul_eq_mul, inv_pow]
  have hcancel : lam ^ 2 / 2 * (lam ^ 2)⁻¹ = 1 / 2 := by
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]
  dsimp [f₁, f₂]
  linear_combination (∫ y, (‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2)) * hcancel

/-- Pointwise derivative at $\lambda > 0$ of the scale-dependent magnetic-potential integrand
$\lambda^{-2}\big(\frac{\sqrt{1 + \beta \lambda^4 F^2} - 1}{\beta} + V\big)$. -/
theorem hasDerivAt_rescaledMagneticPotential {β lam F V : ℝ} (hβ : β ≠ 0) (hlam : 0 < lam)
    (hpos : 0 < 1 + β * lam ^ 4 * F ^ 2) :
    HasDerivAt (fun r : ℝ ↦ r⁻¹ ^ 2 * ((Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β + V))
      (-2 * lam⁻¹ ^ 3 * ((Real.sqrt (1 + β * lam ^ 4 * F ^ 2) - 1) / β + V) +
        (2 * lam * F ^ 2) / Real.sqrt (1 + β * lam ^ 4 * F ^ 2)) lam := by
  have hne : lam ≠ 0 := hlam.ne'
  have hinv2 : HasDerivAt (fun r : ℝ ↦ r⁻¹ ^ 2) (-2 * lam⁻¹ ^ 3) lam := by
    refine ((hasDerivAt_inv hne).pow 2).congr_deriv ?_
    norm_num
    field_simp [hne]
  have hpow4 : HasDerivAt (fun r : ℝ ↦ 1 + β * r ^ 4 * F ^ 2) (4 * β * lam ^ 3 * F ^ 2) lam := by
    refine ((((hasDerivAt_pow 4 lam).const_mul β).mul_const (F ^ 2)).const_add 1).congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun r : ℝ ↦ (Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β + V)
      ((4 * β * lam ^ 3 * F ^ 2) / (2 * Real.sqrt (1 + β * lam ^ 4 * F ^ 2)) / β) lam := by
    simpa using (((hpow4.sqrt hpos.ne').sub_const 1).div_const β).add_const V
  refine (hinv2.mul hsqrt).congr_deriv ?_
  have hS_ne : Real.sqrt (1 + β * lam ^ 4 * F ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hβ, hS_ne, hne]
  ring

/-- Pointwise scale derivative specialized at $\lambda = 1$. -/
theorem hasDerivAt_rescaledMagneticPotential_one {β F V : ℝ} (hβ : β ≠ 0)
    (hpos : 0 < 1 + β * F ^ 2) :
    HasDerivAt (fun r : ℝ ↦ r⁻¹ ^ 2 * ((Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β + V))
      (-2 * ((Real.sqrt (1 + β * F ^ 2) - 1) / β + V) +
        (2 * F ^ 2) / Real.sqrt (1 + β * F ^ 2)) 1 := by
  simpa using hasDerivAt_rescaledMagneticPotential (V := V) hβ zero_lt_one (by simpa using hpos)

private lemma sqrt_one_add_mul_sub_one_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Real.sqrt (1 + c * t) - 1 ≤ max 1 c * (Real.sqrt (1 + t) - 1) := by
  have hS1 : 1 ≤ Real.sqrt (1 + t) := Real.le_sqrt_of_sq_le (by linarith)
  by_cases hc1 : c ≤ 1
  · have hle : Real.sqrt (1 + c * t) - 1 ≤ Real.sqrt (1 + t) - 1 :=
      sub_le_sub_right (Real.sqrt_le_sqrt (by nlinarith)) 1
    nlinarith [le_max_left 1 c]
  · push Not at hc1
    rw [max_eq_right hc1.le]
    suffices Real.sqrt (1 + c * t) ≤ 1 + c * (Real.sqrt (1 + t) - 1) by linarith
    refine Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
    have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg (Real.sqrt (1 + t) - 1))]

private lemma fieldStrength_sq_div_sqrt_le {β F : ℝ} (hβ : 0 < β) :
    F ^ 2 / Real.sqrt (1 + β * F ^ 2) ≤ 2 * ((Real.sqrt (1 + β * F ^ 2) - 1) / β) := by
  have hbf : 0 ≤ β * F ^ 2 := by positivity
  set S := Real.sqrt (1 + β * F ^ 2)
  have hS_ge : 1 ≤ S := Real.le_sqrt_of_sq_le (by linarith)
  have hS_sq : S ^ 2 = 1 + β * F ^ 2 := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ (by linarith : 0 < S)]
  have hprod : F ^ 2 ≤ (2 * (S - 1) * S) / β :=
    (le_div_iff₀' hβ).mpr (by nlinarith)
  linarith [show (2 * (S - 1) * S) / β = 2 * ((S - 1) / β) * S by ring]

private lemma rescaledMagneticPotential_deriv_bound {β r F V : ℝ} (hβ : 0 < β)
    (hr : r ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    |-2 * r⁻¹ ^ 3 * ((Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β + V) +
        (2 * r * F ^ 2) / Real.sqrt (1 + β * r ^ 4 * F ^ 2)| ≤
      120 * ((Real.sqrt (1 + β * F ^ 2) - 1) / β) + 16 * |V| := by
  rcases hr with ⟨hr_lo, hr_hi⟩
  have hr_pos : 0 < r := by linarith
  have hbf : 0 ≤ β * F ^ 2 := by positivity
  set B := (Real.sqrt (1 + β * F ^ 2) - 1) / β
  have hB_nn : 0 ≤ B := div_nonneg (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))) hβ.le
  have hr_inv3 : r⁻¹ ^ 3 ≤ 8 := by
    have h1 : r⁻¹ ≤ 2 := (inv_le_comm₀ hr_pos zero_lt_two).mpr (by linarith)
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) h1 3).trans_eq (by norm_num)
  have hr4_hi : max 1 (r ^ 4) ≤ 6 := by
    refine max_le (by norm_num) ?_
    have hr2 : r ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith
  have hmag_nn : 0 ≤ (Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β := by
    have hpos : 0 ≤ β * r ^ 4 * F ^ 2 := by positivity
    exact div_nonneg (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))) hβ.le
  have hmag_le : (Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β ≤ 6 * B := by
    have hle := sqrt_one_add_mul_sub_one_le (c := r ^ 4) (t := β * F ^ 2) (by positivity) hbf
    rw [show 1 + r ^ 4 * (β * F ^ 2) = 1 + β * r ^ 4 * F ^ 2 by ring] at hle
    calc (Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β
      _ ≤ max 1 (r ^ 4) * B :=
          (div_le_div_of_nonneg_right hle hβ.le).trans_eq (by dsimp [B]; ring)
      _ ≤ 6 * B := mul_le_mul_of_nonneg_right hr4_hi hB_nn
  have hsqrt_lo : (1 / 4 : ℝ) * Real.sqrt (1 + β * F ^ 2) ≤ Real.sqrt (1 + β * r ^ 4 * F ^ 2) := by
    have hr2 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
    have hr4_lo : (1 / 16 : ℝ) ≤ r ^ 4 := by nlinarith
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have hterm2_le : (2 * r * F ^ 2) / Real.sqrt (1 + β * r ^ 4 * F ^ 2) ≤ 24 * B := by
    have hS1_pos : 0 < Real.sqrt (1 + β * F ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have h1 : (2 * r * F ^ 2) / Real.sqrt (1 + β * r ^ 4 * F ^ 2) ≤
        (3 * F ^ 2) / ((1 / 4 : ℝ) * Real.sqrt (1 + β * F ^ 2)) :=
      div_le_div₀ (by positivity) (by nlinarith [sq_nonneg F]) (by positivity) hsqrt_lo
    linarith [fieldStrength_sq_div_sqrt_le (F := F) hβ,
      show (3 * F ^ 2) / ((1 / 4 : ℝ) * Real.sqrt (1 + β * F ^ 2)) =
        12 * (F ^ 2 / Real.sqrt (1 + β * F ^ 2)) by ring]
  have hsum_abs : |(Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β + V| ≤ 6 * B + |V| :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg hmag_nn]; linarith)
  have hterm1_le : |-2 * r⁻¹ ^ 3 * ((Real.sqrt (1 + β * r ^ 4 * F ^ 2) - 1) / β + V)| ≤
      96 * B + 16 * |V| := by
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ 3)]
    have hm := mul_le_mul hr_inv3 hsum_abs (abs_nonneg _) (by norm_num)
    linarith
  exact (abs_add_le _ _).trans
    (by rw [abs_of_nonneg (by positivity : 0 ≤ (2 * r * F ^ 2) / _)]; linarith)

/-- Differentiation under the integral sign at $\lambda = 1$ for the spatially rescaled static
energy functional on $\mathbb{R}^2$ when $\beta > 0$. -/
theorem hasDerivAt_rescaled_general_energy_one {β : ℝ} (hβ : 0 < β) (V : ℝ → ℝ)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hmag_int : Integrable
      (fun y ↦ (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β) volume)
    (hpot_int : Integrable (fun y ↦ V (Complex.normSq (φ y))) volume)
    (hkin_int : Integrable (fun y ↦ ‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2) volume) :
    Integrable (fun y ↦ (fieldStrength12 A₁ A₂ y) ^ 2 /
      Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2)) volume ∧
    HasDerivAt (fun lam ↦ ∫ x, generalBornInfeldHamiltonian β V (rescaledScalar lam φ)
        (rescaledGauge lam A₁) (rescaledGauge lam A₂) x)
      (-2 * (∫ y, ((Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
          V (Complex.normSq (φ y)))) +
        2 * ∫ y, (fieldStrength12 A₁ A₂ y) ^ 2 /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2)) 1 := by
  let B₁ : ℝ × ℝ → ℝ := fun y ↦ (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β
  have hFsq_meas : AEStronglyMeasurable (fun y ↦ (fieldStrength12 A₁ A₂ y) ^ 2) volume := by
    have heq : (fun y ↦ (fieldStrength12 A₁ A₂ y) ^ 2) = (fun t : ℝ ↦ t * (2 + β * t)) ∘ B₁ :=
      funext fun y ↦ by
        have hS : 1 + β * B₁ y = Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) := by
          dsimp [B₁]; field_simp [hβ.ne']; ring
        have hsq : (1 + β * B₁ y) ^ 2 = 1 + β * (fieldStrength12 A₁ A₂ y) ^ 2 := by
          rw [hS, Real.sq_sqrt (by positivity)]
        exact mul_left_cancel₀ hβ.ne' (by dsimp; linarith)
    rw [heq]
    exact (by fun_prop : Continuous (fun t : ℝ ↦ t * (2 + β * t))).comp_aestronglyMeasurable
      hmag_int.aestronglyMeasurable
  have hmag_lam_int : ∀ lam : ℝ,
      Integrable (fun y ↦ (Real.sqrt (1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β)
        volume := fun lam ↦ by
    have hmeas : AEStronglyMeasurable
        (fun y ↦ (Real.sqrt (1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β) volume :=
      (by fun_prop : Continuous (fun s : ℝ ↦ (Real.sqrt (1 + β * lam ^ 4 * s) - 1) / β))
        |>.comp_aestronglyMeasurable hFsq_meas
    refine (hmag_int.const_mul (max 1 (lam ^ 4))).mono' hmeas
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hbf : 0 ≤ β * lam ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2 := by positivity
    rw [Real.norm_of_nonneg
      (div_nonneg (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))) hβ.le)]
    have hle := sqrt_one_add_mul_sub_one_le (c := lam ^ 4)
      (t := β * (fieldStrength12 A₁ A₂ y) ^ 2) (by positivity) (by positivity)
    rw [show 1 + lam ^ 4 * (β * (fieldStrength12 A₁ A₂ y) ^ 2) =
        1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2 by ring] at hle
    exact (div_le_div_of_nonneg_right hle hβ.le).trans_eq (by ring)
  have hvir_int : Integrable (fun y ↦ (fieldStrength12 A₁ A₂ y) ^ 2 /
      Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2)) volume := by
    have hcont : Continuous (fun s : ℝ ↦ s / Real.sqrt (1 + β * max 0 s)) := by
      refine Continuous.div continuous_id (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul (continuous_const.max continuous_id))))
        (fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    have hmeas : AEStronglyMeasurable (fun y ↦ (fieldStrength12 A₁ A₂ y) ^ 2 /
        Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2)) volume := by
      have heq : (fun y ↦ (fieldStrength12 A₁ A₂ y) ^ 2 /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2)) =
          (fun s : ℝ ↦ s / Real.sqrt (1 + β * max 0 s)) ∘
            (fun y ↦ (fieldStrength12 A₁ A₂ y) ^ 2) :=
        funext fun y ↦ by dsimp; rw [max_eq_right (sq_nonneg _)]
      rw [heq]
      exact hcont.comp_aestronglyMeasurable hFsq_meas
    refine (hmag_int.const_mul 2).mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact fieldStrength_sq_div_sqrt_le hβ
  let G : ℝ → (ℝ × ℝ) → ℝ := fun r y ↦
    r⁻¹ ^ 2 * ((Real.sqrt (1 + β * r ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
      V (Complex.normSq (φ y)))
  let G' : ℝ → (ℝ × ℝ) → ℝ := fun r y ↦
    -2 * r⁻¹ ^ 3 * ((Real.sqrt (1 + β * r ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
      V (Complex.normSq (φ y))) +
      (2 * r * (fieldStrength12 A₁ A₂ y) ^ 2) /
        Real.sqrt (1 + β * r ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2)
  have hG_meas : ∀ᶠ r in 𝓝 (1 : ℝ), AEStronglyMeasurable (G r) volume :=
    Filter.Eventually.of_forall fun r ↦
      (((hmag_lam_int r).add hpot_int).const_mul (r⁻¹ ^ 2)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun y ↦ by simp only [G, Pi.add_apply])
  have hG1_int : Integrable (G 1) volume :=
    (hmag_int.add hpot_int).congr
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [G, Pi.add_apply, inv_one, one_pow, mul_one]; ring)
  have hmp1_int : Integrable (fun y ↦
      (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
        V (Complex.normSq (φ y))) volume :=
    hmag_int.add hpot_int
  have hG'1_meas : AEStronglyMeasurable (G' 1) volume :=
    ((hmp1_int.const_mul (-2)).add (hvir_int.const_mul 2)).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [G', Pi.add_apply, inv_one, one_pow, mul_one]; ring)
  have hbound_int : Integrable (fun y ↦ 120 * B₁ y + 16 * |V (Complex.normSq (φ y))|) volume :=
    (hmag_int.const_mul 120).add (hpot_int.norm.const_mul 16)
  obtain ⟨_, hderiv_G⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
    (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2))
    hG_meas hG1_int hG'1_meas
    (Filter.Eventually.of_forall fun y r hr ↦ rescaledMagneticPotential_deriv_bound hβ hr)
    hbound_int
    (Filter.Eventually.of_forall fun y r hr ↦
      hasDerivAt_rescaledMagneticPotential hβ.ne' (by linarith [hr.1]) (by positivity))
  have hG_int_eq :
      (fun lam ↦ ∫ x, generalBornInfeldHamiltonian β V (rescaledScalar lam φ)
          (rescaledGauge lam A₁) (rescaledGauge lam A₂) x) =ᶠ[𝓝 (1 : ℝ)]
        ((fun lam ↦ ∫ y, G lam y) +
          fun _ ↦ (1 / 2 : ℝ) * ∫ y, (‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2)) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with lam hlam
    simp only [Pi.add_apply]
    have hmp_lam : Integrable (fun y ↦
        (Real.sqrt (1 + β * lam ^ 4 * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
          V (Complex.normSq (φ y))) volume :=
      (hmag_lam_int lam).add hpot_int
    rw [integral_rescaled_generalBornInfeldHamiltonian hlam V hmp_lam hkin_int,
      ← integral_const_mul]
  have hG'1_int : ∫ y, G' 1 y =
      -2 * (∫ y, ((Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
          V (Complex.normSq (φ y)))) +
        2 * ∫ y, (fieldStrength12 A₁ A₂ y) ^ 2 /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) := by
    have heq : ∀ y, G' 1 y =
        -2 * ((Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β +
            V (Complex.normSq (φ y))) +
          2 * ((fieldStrength12 A₁ A₂ y) ^ 2 /
            Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2)) :=
      fun y ↦ by simp only [G', inv_one, one_pow, mul_one]; ring
    simp_rw [heq]
    rw [integral_add (hmp1_int.const_mul (-2)) (hvir_int.const_mul 2),
      integral_const_mul, integral_const_mul]
  refine ⟨hvir_int, ?_⟩
  have hderiv_sum :=
    (hderiv_G.add (hasDerivAt_const (1 : ℝ)
      ((1 / 2 : ℝ) * ∫ y, (‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2)))).congr_deriv
      (add_zero _)
  rw [← hG'1_int]
  exact hderiv_sum.congr_of_eventuallyEq hG_int_eq

/-- Derrick-Pohozaev virial identity on $\mathbb{R}^2$: stationarity of the rescaled energy
functional at $\lambda = 1$ holds if and only if the magnetic-potential energy equals
$\int_{\mathbb{R}^2} \frac{F_{12}^2}{\sqrt{1 + \beta F_{12}^2}}\,\mathrm{d}x$. -/
theorem derrick_pohozaev_virial_identity {β : ℝ} (hβ : 0 < β) (V : ℝ → ℝ)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hmag_int : Integrable
      (fun y ↦ (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β) volume)
    (hpot_int : Integrable (fun y ↦ V (Complex.normSq (φ y))) volume)
    (hkin_int : Integrable (fun y ↦ ‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2) volume) :
    deriv (fun lam ↦ ∫ x, generalBornInfeldHamiltonian β V (rescaledScalar lam φ)
        (rescaledGauge lam A₁) (rescaledGauge lam A₂) x) 1 = 0 ↔
      ∫ x, ((Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) - 1) / β +
          V (Complex.normSq (φ x))) =
        ∫ x, (fieldStrength12 A₁ A₂ x) ^ 2 /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) := by
  obtain ⟨_, hderiv⟩ := hasDerivAt_rescaled_general_energy_one hβ V hmag_int hpot_int hkin_int
  rw [hderiv.deriv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Derrick-Pohozaev virial identity specialized to `bornInfeldHamiltonian`. -/
theorem derrick_pohozaev_bornInfeld {β : ℝ} (hβ : 0 < β)
    {φ : ℝ × ℝ → ℂ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hmag_int : Integrable
      (fun y ↦ (Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ y) ^ 2) - 1) / β) volume)
    (hpot_int : Integrable (fun y ↦ bornInfeldPotential β (Complex.normSq (φ y))) volume)
    (hkin_int : Integrable (fun y ↦ ‖covDeriv1 φ A₁ y‖ ^ 2 + ‖covDeriv2 φ A₂ y‖ ^ 2) volume) :
    deriv (fun lam ↦ ∫ x, bornInfeldHamiltonian β (rescaledScalar lam φ)
        (rescaledGauge lam A₁) (rescaledGauge lam A₂) x) 1 = 0 ↔
      ∫ x, ((Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) - 1) / β +
          bornInfeldPotential β (Complex.normSq (φ x))) =
        ∫ x, (fieldStrength12 A₁ A₂ x) ^ 2 /
          Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) := by
  simp_rw [bornInfeldHamiltonian_eq_generalBornInfeldHamiltonian]
  exact derrick_pohozaev_virial_identity hβ (bornInfeldPotential β) hmag_int hpot_int hkin_int

/-! ### 5. Compression of the Bogomol'nyi System and Domain-Wall Ansatz -/

/-- For $\mathrm{sgn}^2 = 1$ and $1 + \beta F_{12}(x)^2 > 0$, the first Bogomol'nyi equation
implies $1 - \frac{\beta}{4}(|\phi(x)|^2 - 1)^2 = (1 + \beta F_{12}(x)^2)^{-1} > 0$, implies
the second Bogomol'nyi equation, and yields the compressed magnetic field formula. -/
theorem bogomolnyi_first_implies_second {β sgn : ℝ} (hsgn : sgn ^ 2 = 1) (φ : ℝ × ℝ → ℂ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (hF_pos : 0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)
    (h1 : fieldStrength12 A₁ A₂ x +
      sgn * (1 / 2 : ℝ) * Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
        (Complex.normSq (φ x) - 1) = 0) :
    bornInfeldFieldRadical β (Complex.normSq (φ x)) =
        (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2)⁻¹ ∧
      0 < bornInfeldFieldRadical β (Complex.normSq (φ x)) ∧
      Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) *
          Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))) - 1 = 0 ∧
      fieldStrength12 A₁ A₂ x =
        sgn * ((1 - Complex.normSq (φ x)) /
          (2 * Real.sqrt (bornInfeldFieldRadical β (Complex.normSq (φ x))))) := by
  set F := fieldStrength12 A₁ A₂ x
  set s := Complex.normSq (φ x)
  set A := 1 + β * F ^ 2
  set R := bornInfeldFieldRadical β s
  have hS_sq : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hF_pos.le
  have hF_eq : F = -sgn * (1 / 2 : ℝ) * Real.sqrt A * (s - 1) := by linarith
  have hF_sq : F ^ 2 = (1 / 4 : ℝ) * A * (s - 1) ^ 2 := by
    calc F ^ 2
      _ = sgn ^ 2 * (1 / 4 : ℝ) * (Real.sqrt A) ^ 2 * (s - 1) ^ 2 := by rw [hF_eq]; ring
      _ = (1 / 4 : ℝ) * A * (s - 1) ^ 2 := by rw [hsgn, hS_sq]; ring
  have hAR : A * R = 1 := by
    have hR_def : R = 1 - (β / 4) * (s - 1) ^ 2 := bornInfeldFieldRadical_def β s
    have hA_def : A = 1 + β * F ^ 2 := rfl
    calc A * R
      _ = A - β * ((1 / 4 : ℝ) * A * (s - 1) ^ 2) := by rw [hR_def]; ring
      _ = 1 := by rw [← hF_sq, hA_def]; ring
  have hR_inv : R = A⁻¹ := eq_inv_of_mul_eq_one_right hAR
  have hR_pos : 0 < R := hR_inv ▸ inv_pos.mpr hF_pos
  have hsqrt_prod : Real.sqrt A * Real.sqrt R = 1 := by
    rw [← Real.sqrt_mul hF_pos.le, hAR, Real.sqrt_one]
  have hcomp : F = sgn * ((1 - s) / (2 * Real.sqrt R)) := by
    rw [hF_eq, eq_inv_of_mul_eq_one_left hsqrt_prod]
    have hsqrtR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
    field_simp [hsqrtR_ne]
    ring
  exact ⟨hR_inv, hR_pos, sub_eq_zero.mpr hsqrt_prod, hcomp⟩

/-- Equivalence of the full first-order Bogomol'nyi system and the compressed Bogomol'nyi system
for $\mathrm{sgn}^2 = 1$ and arbitrary $\beta \in \mathbb{R}$. -/
theorem isBogomolnyiSystem_iff_isCompressedBogomolnyi {β sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ) :
    IsBogomolnyiSystem β sgn φ A₁ A₂ ↔ IsCompressedBogomolnyi β sgn φ A₁ A₂ := by
  rw [isBogomolnyiSystem_def, isCompressedBogomolnyi_def]
  refine forall_congr' fun x ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨hR_pos, hcomp, h3⟩ ↦ ?_⟩
  · have hprod := sub_eq_zero.mp h2
    have hF_pos : 0 < 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2 := by
      by_contra hle
      push Not at hle
      rw [Real.sqrt_eq_zero_of_nonpos hle, zero_mul] at hprod
      norm_num at hprod
    obtain ⟨_, hR_pos, _, hcomp⟩ := bogomolnyi_first_implies_second hsgn φ A₁ A₂ x hF_pos h1
    exact ⟨hR_pos, hcomp, h3⟩
  · set s := Complex.normSq (φ x)
    set R := bornInfeldFieldRadical β s
    have hsqrtR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
    have hF_sq : (fieldStrength12 A₁ A₂ x) ^ 2 = (s - 1) ^ 2 / (4 * R) := by
      calc (fieldStrength12 A₁ A₂ x) ^ 2
        _ = sgn ^ 2 * ((s - 1) ^ 2 / (4 * (Real.sqrt R) ^ 2)) := by rw [hcomp]; ring
        _ = (s - 1) ^ 2 / (4 * R) := by rw [hsgn, Real.sq_sqrt hR_pos.le, one_mul]
    have hA_eq : 1 + β * (fieldStrength12 A₁ A₂ x) ^ 2 = R⁻¹ := by
      rw [hF_sq]
      have hR_ne : R ≠ 0 := hR_pos.ne'
      have hR_val : R = 1 - (β / 4) * (s - 1) ^ 2 := bornInfeldFieldRadical_def β s
      field_simp [hR_ne]
      linear_combination 4 * hR_val
    have hsqrtA : Real.sqrt (1 + β * (fieldStrength12 A₁ A₂ x) ^ 2) = (Real.sqrt R)⁻¹ := by
      rw [hA_eq, Real.sqrt_inv]
    refine ⟨?_, by rw [hsqrtA, inv_mul_cancel₀ hsqrtR_ne, sub_self], h3⟩
    rw [hsqrtA, hcomp]
    field_simp [hsqrtR_ne]
    ring

/-- First gauge potential $A_1(x_1, x_2) = 0$ in the one-dimensional domain-wall ansatz. -/
def domainWallGauge1 : ℝ × ℝ → ℝ := fun _ ↦ 0

/-- Defining equality for `domainWallGauge1`. -/
theorem domainWallGauge1_def : domainWallGauge1 = fun _ ↦ 0 := by rfl

@[simp]
theorem domainWallGauge1_apply (x : ℝ × ℝ) : domainWallGauge1 x = 0 := by rfl

/-- Second gauge potential $A_2(x_1, x_2) = a(x_1)$ in the one-dimensional domain-wall ansatz. -/
def domainWallGauge2 (a : ℝ → ℝ) (x : ℝ × ℝ) : ℝ := a x.1

/-- Defining equality for `domainWallGauge2`. -/
theorem domainWallGauge2_def (a : ℝ → ℝ) (x : ℝ × ℝ) : domainWallGauge2 a x = a x.1 := by rfl

@[simp]
theorem domainWallGauge2_apply (a : ℝ → ℝ) (x : ℝ × ℝ) : domainWallGauge2 a x = a x.1 := by rfl

/-- Real-valued scalar field $\phi(x_1, x_2) = f(x_1)$ in the one-dimensional domain-wall
ansatz. -/
def domainWallScalar (f : ℝ → ℝ) (x : ℝ × ℝ) : ℂ := Complex.ofReal (f x.1)

/-- Defining equality for `domainWallScalar`. -/
theorem domainWallScalar_def (f : ℝ → ℝ) (x : ℝ × ℝ) :
    domainWallScalar f x = Complex.ofReal (f x.1) := by rfl

@[simp]
theorem domainWallScalar_apply (f : ℝ → ℝ) (x : ℝ × ℝ) :
    domainWallScalar f x = Complex.ofReal (f x.1) := by rfl

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ Complex.ofReal (f s)) t = Complex.ofReal (deriv f t) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun s ↦ Complex.ofReal (f s)) t :=
      fun hg ↦ hf (Complex.reCLM.differentiableAt.comp t hg)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf,
      Complex.ofReal_zero]

/-- Under the one-dimensional domain-wall ansatz, $F_{12}(x_1, x_2) = a'(x_1)$. -/
@[simp]
theorem fieldStrength12_domainWall (a : ℝ → ℝ) (x : ℝ × ℝ) :
    fieldStrength12 domainWallGauge1 (domainWallGauge2 a) x = deriv a x.1 := by
  simp [fieldStrength12_def]

/-- Under the one-dimensional domain-wall ansatz, $D_1\phi(x_1, x_2) = f'(x_1)$. -/
@[simp]
theorem covDeriv1_domainWall (f : ℝ → ℝ) (x : ℝ × ℝ) :
    covDeriv1 (domainWallScalar f) domainWallGauge1 x = Complex.ofReal (deriv f x.1) := by
  simp [covDeriv1_def, deriv_ofReal_comp]

/-- Under the one-dimensional domain-wall ansatz, $D_2\phi(x_1, x_2) = -i a(x_1) f(x_1)$. -/
@[simp]
theorem covDeriv2_domainWall (f a : ℝ → ℝ) (x : ℝ × ℝ) :
    covDeriv2 (domainWallScalar f) (domainWallGauge2 a) x =
      -Complex.I * Complex.ofReal (a x.1) * Complex.ofReal (f x.1) := by
  simp [covDeriv2_def]

/-- Reduction of the compressed Bogomol'nyi system under the positive one-dimensional domain-wall
ansatz $(A_1, A_2, \phi) = (0, a(x_1), f(x_1))$ ($f > 0$) to $a = -\mathrm{sgn}\, f' / f$ and the
domain-wall ordinary differential equation for $u = 2 \ln f$. -/
theorem isDomainWallODE_of_ansatz {β sgn : ℝ} (hsgn : sgn ^ 2 = 1) {f a : ℝ → ℝ}
    (hf_pos : ∀ t, 0 < f t) (hf_diff : Differentiable ℝ f) (ha_diff : Differentiable ℝ a)
    (hbog : IsCompressedBogomolnyi β sgn (domainWallScalar f) domainWallGauge1
      (domainWallGauge2 a)) :
    (∀ t, a t = -sgn * (deriv f t / f t)) ∧
      IsDomainWallODE β (fun t ↦ 2 * Real.log (f t)) := by
  rw [isCompressedBogomolnyi_def] at hbog
  let u : ℝ → ℝ := fun t ↦ 2 * Real.log (f t)
  have hexp_u : ∀ t, Real.exp (u t) = (f t) ^ 2 := fun t ↦ by
    dsimp [u]; rw [mul_comm, Real.exp_mul, Real.exp_log (hf_pos t), Real.rpow_two]
  have ha_eq : ∀ t, a t = -sgn * (deriv f t / f t) := fun t ↦ by
    obtain ⟨_, _, h3⟩ := hbog (t, 0)
    rw [covDeriv1_domainWall, covDeriv2_domainWall] at h3
    dsimp at h3
    have hre : deriv f t + sgn * a t * f t = 0 := by
      have him := congrArg Complex.re h3
      simp [Complex.mul_re, Complex.mul_im] at him
      linarith
    have hf_ne : f t ≠ 0 := (hf_pos t).ne'
    apply eq_of_sub_eq_zero
    field_simp [hf_ne]
    linear_combination sgn * hre - a t * f t * hsgn
  have hu_deriv : ∀ t, HasDerivAt u (-2 * sgn * a t) t := fun t ↦ by
    have hlog : HasDerivAt u (2 * (deriv f t / f t)) t := by
      simpa [mul_div_assoc] using ((hf_diff t).hasDerivAt.log (hf_pos t).ne').const_mul 2
    refine hlog.congr_deriv ?_
    rw [ha_eq t]
    linear_combination -2 * (deriv f t / f t) * hsgn
  have hderiv_u_eq : deriv u = fun t ↦ -2 * sgn * a t := funext fun t ↦ (hu_deriv t).deriv
  refine ⟨ha_eq, ?_⟩
  rw [isDomainWallODE_def]
  intro t
  obtain ⟨hR, hF, _⟩ := hbog (t, 0)
  have hnorm_sq : Complex.normSq (domainWallScalar f (t, 0)) = Real.exp (u t) := by
    rw [domainWallScalar_apply, Complex.normSq_ofReal, hexp_u t, sq]
  have hrad : 0 < bornInfeldRadical β (u t) := by rwa [← bornInfeldFieldRadical_exp, ← hnorm_sq]
  refine ⟨hrad, by rw [hderiv_u_eq]; exact hu_deriv t, ?_⟩
  rw [hderiv_u_eq]
  refine ((ha_diff t).hasDerivAt.const_mul (-2 * sgn)).congr_deriv ?_
  rw [fieldStrength12_domainWall, hnorm_sq, bornInfeldFieldRadical_exp] at hF
  dsimp at hF
  rw [hF, domainWallRHS_def]
  calc -2 * sgn * (sgn * ((1 - Real.exp (u t)) / (2 * Real.sqrt (bornInfeldRadical β (u t)))))
    _ = sgn ^ 2 * ((Real.exp (u t) - 1) / Real.sqrt (bornInfeldRadical β (u t))) := by ring
    _ = (Real.exp (u t) - 1) / Real.sqrt (bornInfeldRadical β (u t)) := by rw [hsgn, one_mul]

/-- Any global solution $u$ of `IsDomainWallODE β u` reconstructs via $f(x_1) = e^{u(x_1)/2}$
and $a(x_1) = -\frac{\mathrm{sgn}}{2} u'(x_1)$ a genuine two-dimensional solution of both
`IsCompressedBogomolnyi` and `IsBogomolnyiSystem`. -/
theorem isBogomolnyiSystem_of_isDomainWallODE {β sgn : ℝ} (hsgn : sgn ^ 2 = 1) {u : ℝ → ℝ}
    (hu : IsDomainWallODE β u) :
    let f : ℝ → ℝ := fun t ↦ Real.exp (u t / 2)
    let a : ℝ → ℝ := fun t ↦ -(sgn / 2) * deriv u t
    (∀ t, 0 < f t ∧ 2 * Real.log (f t) = u t ∧ a t = -sgn * (deriv f t / f t)) ∧
      IsCompressedBogomolnyi β sgn (domainWallScalar f) domainWallGauge1 (domainWallGauge2 a) ∧
      IsBogomolnyiSystem β sgn (domainWallScalar f) domainWallGauge1 (domainWallGauge2 a) := by
  intro f a
  rw [isDomainWallODE_def] at hu
  have hf_deriv : ∀ t, HasDerivAt f ((deriv u t / 2) * f t) t := fun t ↦ by
    simpa [f, mul_comm] using ((hu t).2.1.div_const 2).exp
  have hfa : ∀ t, 0 < f t ∧ 2 * Real.log (f t) = u t ∧ a t = -sgn * (deriv f t / f t) := fun t ↦ by
    have hf_pos : 0 < f t := Real.exp_pos (u t / 2)
    refine ⟨hf_pos, by dsimp [f]; rw [Real.log_exp]; ring, ?_⟩
    rw [(hf_deriv t).deriv]
    dsimp [a]
    have hf_ne : f t ≠ 0 := hf_pos.ne'
    field_simp [hf_ne]
  have hcomp : IsCompressedBogomolnyi β sgn (domainWallScalar f) domainWallGauge1
      (domainWallGauge2 a) := by
    rw [isCompressedBogomolnyi_def]
    intro x
    obtain ⟨hrad, _, hu''⟩ := hu x.1
    have hnorm_sq : Complex.normSq (domainWallScalar f x) = Real.exp (u x.1) := by
      rw [domainWallScalar_apply, Complex.normSq_ofReal]
      dsimp [f]; rw [← Real.exp_add, add_halves]
    refine ⟨by rwa [hnorm_sq, bornInfeldFieldRadical_exp], ?_, ?_⟩
    · rw [fieldStrength12_domainWall, (hu''.const_mul (-(sgn / 2))).deriv, hnorm_sq,
        bornInfeldFieldRadical_exp, domainWallRHS_def]
      ring
    · rw [covDeriv1_domainWall, covDeriv2_domainWall, (hf_deriv x.1).deriv]
      dsimp [a]
      calc Complex.ofReal (deriv u x.1 / 2 * f x.1) +
            (sgn : ℂ) * Complex.I *
              (-Complex.I * Complex.ofReal (-(sgn / 2) * deriv u x.1) * Complex.ofReal (f x.1))
        _ = (Complex.ofReal (1 - sgn ^ 2) / 2) * Complex.ofReal (deriv u x.1) *
              Complex.ofReal (f x.1) := by
            push_cast
            ring_nf
            simp only [Complex.I_sq]
            ring
        _ = 0 := by simp [hsgn]
  exact ⟨hfa, hcomp, (isBogomolnyiSystem_iff_isCompressedBogomolnyi hsgn _ _ _).mpr hcomp⟩

/-- For a twice-differentiable profile $u : \mathbb{R} \to \mathbb{R}$ and $\mathrm{sgn}^2 = 1$,
the domain-wall ansatz $f = e^{u/2}$, $a = -\frac{\mathrm{sgn}}{2} u'$ satisfies
`IsCompressedBogomolnyi` if and only if $u$ satisfies `IsDomainWallODE β u`. -/
theorem isCompressedBogomolnyi_domainWallAnsatz_iff {β sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {u : ℝ → ℝ} (hu_diff : Differentiable ℝ u) (hu'_diff : Differentiable ℝ (deriv u)) :
    IsCompressedBogomolnyi β sgn
        (domainWallScalar (fun t ↦ Real.exp (u t / 2)))
        domainWallGauge1
        (domainWallGauge2 (fun t ↦ -(sgn / 2) * deriv u t)) ↔
      IsDomainWallODE β u := by
  refine ⟨fun hbog ↦ ?_, fun hode ↦ (isBogomolnyiSystem_of_isDomainWallODE hsgn hode).2.1⟩
  obtain ⟨_, hode⟩ := isDomainWallODE_of_ansatz hsgn (fun _ ↦ Real.exp_pos _)
    (Real.differentiable_exp.comp (hu_diff.div_const 2)) (hu'_diff.const_mul _) hbog
  have heq : (fun t ↦ 2 * Real.log (Real.exp (u t / 2))) = u :=
    funext fun t ↦ by rw [Real.log_exp]; ring
  rwa [heq] at hode

/-- For a twice-differentiable profile $u : \mathbb{R} \to \mathbb{R}$ and $\mathrm{sgn}^2 = 1$,
the domain-wall ansatz $f = e^{u/2}$, $a = -\frac{\mathrm{sgn}}{2} u'$ satisfies
`IsBogomolnyiSystem` if and only if $u$ satisfies `IsDomainWallODE β u`. -/
theorem isBogomolnyiSystem_domainWallAnsatz_iff {β sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {u : ℝ → ℝ} (hu_diff : Differentiable ℝ u) (hu'_diff : Differentiable ℝ (deriv u)) :
    IsBogomolnyiSystem β sgn
        (domainWallScalar (fun t ↦ Real.exp (u t / 2)))
        domainWallGauge1
        (domainWallGauge2 (fun t ↦ -(sgn / 2) * deriv u t)) ↔
      IsDomainWallODE β u := by
  rw [isBogomolnyiSystem_iff_isCompressedBogomolnyi hsgn,
    isCompressedBogomolnyi_domainWallAnsatz_iff hsgn hu_diff hu'_diff]

end Papers.arxiv_2307_06539
