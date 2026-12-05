module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.KappaMinkowski

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\kappa$-Minkowski Circularly Polarized Plane Waves and Dispersion Relations

This module formalizes Section 3.2 and Section 4 of V. G. Kupriyanov,
M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».circularPlaneWavePotential`,
  `Papers.«arxiv-2304.04857».classicalElectricField_circularPlaneWave`,
  `Papers.«arxiv-2304.04857».classicalMagneticField_circularPlaneWave`, and
  `Papers.«arxiv-2304.04857».maxwellEOM_circularPlaneWave_eq_zero_iff`:
  Section 3.2.1 commutative circularly polarized plane waves $A^\pm_{\mathbf{cl}}$ in the Coulomb
  gauge (Eq. (3.8)), classical electric and magnetic fields
  $\vec{E}^\pm_{\mathbf{cl}}, \vec{B}^\pm_{\mathbf{cl}}$ (Eq. (3.10)), and equivalence
  with the classical dispersion relation $k_0^2 - k_3^2 = 0$ (Eq. (3.9)).
* `Papers.«arxiv-2304.04857».covFieldStrength_circularPlaneWave`,
  `Papers.«arxiv-2304.04857».deformedElectricField_circularPlaneWave`,
  `Papers.«arxiv-2304.04857».deformedMagneticField_circularPlaneWave`,
  `Papers.«arxiv-2304.04857».deformedElectricField_circularPlaneWave_eq_classical`, and
  `Papers.«arxiv-2304.04857».deformedMagneticField_circularPlaneWave_tendsto_classical`:
  Section 3.2.2 non-commutative circularly polarized plane waves $A^\pm$ (Eq. (3.11)),
  deformed electric and magnetic fields $\vec{E}^\pm, \vec{B}^\pm$ with longitudinal component
  $B_z^\pm = \pm\lambda\varepsilon^2 k_0$ (Eq. (3.16)), and their commutative limits as
  $\lambda \to 0$ (Eq. (3.17)).
* `Papers.«arxiv-2304.04857».kappaGenEOM_circularPlaneWave_zero`,
  `Papers.«arxiv-2304.04857».kappaGenEOM_circularPlaneWave_one`,
  `Papers.«arxiv-2304.04857».kappaGenEOM_circularPlaneWave_two`,
  `Papers.«arxiv-2304.04857».kappaGenEOM_circularPlaneWave_three`,
  `Papers.«arxiv-2304.04857».kappaGenEOM_circularPlaneWave_ne_zero_of_ne_neg_one_twelfth`,
  `Papers.«arxiv-2304.04857».kappaGenEOM_neg_one_twelfth_circularPlaneWave`,
  `Papers.«arxiv-2304.04857».kappaGenEOM_neg_one_twelfth_circularPlaneWave_eq_zero_iff`,
  `Papers.«arxiv-2304.04857».deformedDispersion_iff_energy_shift`, and
  `Papers.«arxiv-2304.04857».deformedDispersion_iff_div`:
  Explicit evaluation of $\mathcal{E}_G^{0,1,2,3}$ on the plane-wave Ansatz (Eq. (3.13)), proof
  that for $\alpha \neq -1/12$ the Ansatz fails when $\lambda, \varepsilon, k_0, k_3 \neq 0$,
  and proof that at $\alpha = -1/12$, $A^\pm$ solves $\mathcal{E}_G^a = 0$ if and only if the
  deformed dispersion relation $(1 - \lambda^2 \varepsilon^2) k_0^2 - k_3^2 = 0$ holds
  (Eqs. (3.14), (3.19), and (4.6)).
* `Papers.«arxiv-2304.04857».deformedElectricField_norm_eq`,
  `Papers.«arxiv-2304.04857».classicalElectricField_norm_eq`,
  `Papers.«arxiv-2304.04857».classicalMagneticField_norm_eq`,
  `Papers.«arxiv-2304.04857».deformedMagneticField_norm_eq`,
  `Papers.«arxiv-2304.04857».deformedMagneticField_norm_eq_deformedElectricField_norm`,
  `Papers.«arxiv-2304.04857».deformedMagneticField_longitudinal_ne_zero`,
  `Papers.«arxiv-2304.04857».deformedElectricField_dotProduct_deformedMagneticField_eq_zero`,
  `Papers.«arxiv-2304.04857».not_exists_nonOrthogonal_kappaCircularPlaneWave`,
  `Papers.«arxiv-2304.04857».deformedMagneticField_dotProduct_waveVector_ne_zero`, and
  `Papers.«arxiv-2304.04857».exists_kappaCircularPlaneWave_solution_orthogonal_nonTransverse`:
  Euclidean field-norm identities $|\vec{B}^\pm| = |\vec{E}^\pm| = |\vec{B}^\pm_{\mathbf{cl}}| =
  |\vec{E}^\pm_{\mathbf{cl}}| = |k_0 \varepsilon|$ (Eqs. (3.18)–(3.21)),
  non-transversality $\vec{B}^\pm \cdot \vec{k} \neq 0$, exact orthogonality
  $\vec{E}^\pm \cdot \vec{B}^\pm = 0$ (and its formal negation), and an explicit non-vacuity
  witness showing all four properties hold simultaneously for non-zero parameters.

## Source correspondence

* Section 3.2.1, Eqs. (3.8)–(3.10) (lines 624–648):
  `planeWavePhase`, `circularPlaneWavePotential`, `classicalElectricField_circularPlaneWave`,
  `classicalMagneticField_circularPlaneWave`, `maxwellEOM_circularPlaneWave_eq_zero_iff`
* Section 3.2.2, Eqs. (3.11)–(3.21) (lines 650–713) & Section 4
  (lines 751–770):
  `covFieldStrength_circularPlaneWave`, `deformedElectricField_circularPlaneWave`,
  `deformedMagneticField_circularPlaneWave`, `kappaGenEOM_circularPlaneWave_zero`..`three`,
  `kappaGenEOM_circularPlaneWave_ne_zero_of_ne_neg_one_twelfth`,
  `kappaGenEOM_neg_one_twelfth_circularPlaneWave_eq_zero_iff`,
  `deformedDispersion_iff_energy_shift`, `deformedDispersion_iff_div`,
  `deformedMagneticField_norm_eq_deformedElectricField_norm`,
  `deformedMagneticField_longitudinal_ne_zero`,
  `deformedElectricField_dotProduct_deformedMagneticField_eq_zero`,
  `not_exists_nonOrthogonal_kappaCircularPlaneWave`,
  `deformedMagneticField_dotProduct_waveVector_ne_zero`,
  `exists_kappaCircularPlaneWave_solution_orthogonal_nonTransverse`

## Formalization notes

In Section 3.2.2 (second bullet, line 696) and Section 4 (line 764) of `arXiv:2304.04857v2`, the
paper writes that because $B_z^\pm = \pm\lambda\varepsilon^2 k_0 \neq 0$, $\vec{B}^\pm$ is not
orthogonal to $\vec{E}^\pm$. In fact, since $E_z^\pm = 0$ and the transverse components of
$\vec{E}^\pm$ and $\vec{B}^\pm$ are mutually orthogonal, $\vec{E}^\pm \cdot \vec{B}^\pm = 0$
identically (`deformedElectricField_dotProduct_deformedMagneticField_eq_zero`, formally refuted
by `not_exists_nonOrthogonal_kappaCircularPlaneWave`); what fails in the non-commutative case
is transversality with respect to the propagation direction $\vec{k} = (0, 0, k_3)$, since
$\vec{B}^\pm \cdot \vec{k} = \pm\lambda\varepsilon^2 k_0 k_3 \neq 0$
(`deformedMagneticField_dotProduct_waveVector_ne_zero`).
See Papers/arxiv-2304.04857/README.md (## Formalization Notes).
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section KappaMinkowskiPlaneWaves

/-- The plane-wave phase $\phi(x) = k_0 x^0 - k_3 x^3$ for a wave travelling along the $x^3$-axis
(Eqs. (3.8) and (3.11), lines 627 and 654). -/
def planeWavePhase (k₀ k₃ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  k₀ * x 0 - k₃ * x 3

lemma planeWavePhase_def (k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    planeWavePhase k₀ k₃ x = k₀ * x 0 - k₃ * x 3 := by
  rw [planeWavePhase]

/-- The circularly polarized plane-wave gauge potential $A^\pm(x)$ in the Coulomb gauge
(Eqs. (3.8) and (3.11), lines 627 and 654):
$A_0^\pm = 0$, $A_1^\pm = \varepsilon \sin(k_0 x^0 - k_3 x^3)$,
$A_2^\pm = -s \varepsilon \cos(k_0 x^0 - k_3 x^3)$, $A_3^\pm = 0$, where $s = +1$ for $A^+$ and
$s = -1$ for $A^-$. -/
noncomputable def circularPlaneWavePotential (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0,
    ε * Real.sin (planeWavePhase k₀ k₃ x),
    -s * ε * Real.cos (planeWavePhase k₀ k₃ x),
    0]

lemma circularPlaneWavePotential_def (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    circularPlaneWavePotential s ε k₀ k₃ x =
      ![0,
        ε * Real.sin (planeWavePhase k₀ k₃ x),
        -s * ε * Real.cos (planeWavePhase k₀ k₃ x),
        0] := by
  rw [circularPlaneWavePotential]

@[simp]
lemma circularPlaneWavePotential_zero (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    circularPlaneWavePotential s ε k₀ k₃ x 0 = 0 := by
  rw [circularPlaneWavePotential_def]; rfl

@[simp]
lemma circularPlaneWavePotential_one (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    circularPlaneWavePotential s ε k₀ k₃ x 1 = ε * Real.sin (planeWavePhase k₀ k₃ x) := by
  rw [circularPlaneWavePotential_def]; rfl

@[simp]
lemma circularPlaneWavePotential_two (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    circularPlaneWavePotential s ε k₀ k₃ x 2 = -s * ε * Real.cos (planeWavePhase k₀ k₃ x) := by
  rw [circularPlaneWavePotential_def]; rfl

@[simp]
lemma circularPlaneWavePotential_three (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    circularPlaneWavePotential s ε k₀ k₃ x 3 = 0 := by
  rw [circularPlaneWavePotential_def]; rfl

/-- On the circularly polarized plane-wave potential $A^\pm$, $A_0^\pm = 0$ implies that
$\rho(A^\pm(x)) = \mathbb{1}$. -/
@[simp]
theorem kappaRho_circularPlaneWavePotential (lam s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    kappaRho lam (circularPlaneWavePotential s ε k₀ k₃ x) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappaRho_apply]

private lemma differentiableAt_planeWavePhase (k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (planeWavePhase k₀ k₃) x := by
  have hfn : planeWavePhase k₀ k₃ = fun y : Fin 4 → ℝ ↦ k₀ * y 0 - k₃ * y 3 := by
    ext y; exact planeWavePhase_def k₀ k₃ y
  rw [hfn]
  exact ((differentiableAt_const k₀).fun_mul (differentiableAt_coord 0 x)).fun_sub
    ((differentiableAt_const k₃).fun_mul (differentiableAt_coord 3 x))

private lemma partialDeriv_planeWavePhase (k₀ k₃ : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    partialDeriv i (planeWavePhase k₀ k₃) x =
      if i = 0 then k₀ else if i = 3 then -k₃ else 0 := by
  have hfn : planeWavePhase k₀ k₃ = fun y : Fin 4 → ℝ ↦ k₀ * y 0 - k₃ * y 3 := by
    ext y; exact planeWavePhase_def k₀ k₃ y
  have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ k₀ * y 0) x :=
    (differentiableAt_const k₀).fun_mul (differentiableAt_coord 0 x)
  have hd3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ k₃ * y 3) x :=
    (differentiableAt_const k₃).fun_mul (differentiableAt_coord 3 x)
  rw [hfn, Dynamics.partialDeriv_sub i hd0 hd3,
    partialDeriv_linear_coord 0 k₀ x i, partialDeriv_linear_coord 3 k₃ x i]
  fin_cases i <;> simp

private lemma partialDeriv_comp_planeWavePhase (f : ℝ → ℝ) (k₀ k₃ : ℝ) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ f (planeWavePhase k₀ k₃ x)) (i : Fin 4) :
    partialDeriv i (fun y ↦ f (planeWavePhase k₀ k₃ y)) x =
      deriv f (planeWavePhase k₀ k₃ x) *
        (if i = 0 then k₀ else if i = 3 then -k₃ else 0) := by
  have hcomp :=
    Dynamics.partialDeriv_comp_real i hf (differentiableAt_planeWavePhase k₀ k₃ x)
  change partialDeriv i (fun y ↦ f (planeWavePhase k₀ k₃ y)) x = _ at hcomp
  rw [hcomp, partialDeriv_planeWavePhase]

/-- Any two smooth functions of the plane-wave phase $\phi(x) = k_0 x^0 - k_3 x^3$ have vanishing
$\kappa$-Minkowski Lie-Poisson bracket $\{f(\phi), g(\phi)\} = 0$. -/
theorem liePoissonBracket_comp_planeWavePhase (lam k₀ k₃ : ℝ) (f g : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ f (planeWavePhase k₀ k₃ x))
    (hg : DifferentiableAt ℝ g (planeWavePhase k₀ k₃ x)) :
    liePoissonBracket (kappaStructureConstants lam)
      (fun y ↦ f (planeWavePhase k₀ k₃ y))
      (fun y ↦ g (planeWavePhase k₀ k₃ y)) x = 0 := by
  rw [liePoissonBracket_apply]
  simp_rw [partialDeriv_comp_planeWavePhase f k₀ k₃ x hf,
    partialDeriv_comp_planeWavePhase g k₀ k₃ x hg]
  simp [kappaStructureConstants_f, Fin.sum_univ_four]
  ring

private lemma partialDeriv_sin_planeWavePhase (c k₀ k₃ : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    partialDeriv i (fun y ↦ c * Real.sin (planeWavePhase k₀ k₃ y)) x =
      c * Real.cos (planeWavePhase k₀ k₃ x) *
        (if i = 0 then k₀ else if i = 3 then -k₃ else 0) := by
  rw [Dynamics.partialDeriv_const_mul,
    partialDeriv_comp_planeWavePhase Real.sin k₀ k₃ x
      Real.differentiable_sin.differentiableAt i,
    Real.deriv_sin, mul_assoc]

private lemma partialDeriv_cos_planeWavePhase (c k₀ k₃ : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    partialDeriv i (fun y ↦ c * Real.cos (planeWavePhase k₀ k₃ y)) x =
      -c * Real.sin (planeWavePhase k₀ k₃ x) *
        (if i = 0 then k₀ else if i = 3 then -k₃ else 0) := by
  rw [Dynamics.partialDeriv_const_mul,
    partialDeriv_comp_planeWavePhase Real.cos k₀ k₃ x
      Real.differentiable_cos.differentiableAt i,
    Real.deriv_cos]
  ring

private lemma partialDeriv_circularPlaneWavePotential (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ)
    (i a : Fin 4) :
    partialDeriv i (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y a) x =
      if a = 1 then
        ε * Real.cos (planeWavePhase k₀ k₃ x) *
          (if i = 0 then k₀ else if i = 3 then -k₃ else 0)
      else if a = 2 then
        s * ε * Real.sin (planeWavePhase k₀ k₃ x) *
          (if i = 0 then k₀ else if i = 3 then -k₃ else 0)
      else 0 := by
  fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · have hfn : (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y 0) = fun _ ↦ 0 := by
      ext y; exact circularPlaneWavePotential_zero s ε k₀ k₃ y
    rw [hfn, Dynamics.partialDeriv_const]
    simp
  · simp only [circularPlaneWavePotential_one, ↓reduceIte]
    rw [partialDeriv_sin_planeWavePhase]
  · simp only [circularPlaneWavePotential_two, Fin.reduceEq, ↓reduceIte]
    have h := partialDeriv_cos_planeWavePhase (-s * ε) k₀ k₃ x i
    simpa [neg_mul] using h
  · have hfn : (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y 3) = fun _ ↦ 0 := by
      ext y; exact circularPlaneWavePotential_three s ε k₀ k₃ y
    rw [hfn, Dynamics.partialDeriv_const]
    simp

/-- The classical field strength $F_{ab}$ of the circularly polarized plane wave $A^\pm$. -/
theorem classicalFieldStrength_circularPlaneWave (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    classicalFieldStrength (circularPlaneWavePotential s ε k₀ k₃) x =
      ![![0,
          ε * k₀ * Real.cos (planeWavePhase k₀ k₃ x),
          s * ε * k₀ * Real.sin (planeWavePhase k₀ k₃ x),
          0],
        ![-(ε * k₀ * Real.cos (planeWavePhase k₀ k₃ x)),
          0,
          0,
          ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x)],
        ![-(s * ε * k₀ * Real.sin (planeWavePhase k₀ k₃ x)),
          0,
          0,
          s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x)],
        ![0,
          -(ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x)),
          -(s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x)),
          0]] := by
  ext a b
  rw [classicalFieldStrength_def]
  simp_rw [partialDeriv_circularPlaneWavePotential]
  (fin_cases a <;> fin_cases b <;> simp); all_goals ring

/-- The classical electric field $\vec{E} = (F_{01}, F_{02}, F_{03})$ (Eq. (3.10),
line 639). -/
noncomputable def classicalElectricField (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    Fin 3 → ℝ :=
  ![classicalFieldStrength A x 0 1,
    classicalFieldStrength A x 0 2,
    classicalFieldStrength A x 0 3]

lemma classicalElectricField_def (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    classicalElectricField A x =
      ![classicalFieldStrength A x 0 1,
        classicalFieldStrength A x 0 2,
        classicalFieldStrength A x 0 3] := by
  rw [classicalElectricField]

/-- The classical magnetic field $\vec{B} = (F_{32}, F_{13}, F_{21})$ (Eq. (3.10),
line 640). -/
noncomputable def classicalMagneticField (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    Fin 3 → ℝ :=
  ![classicalFieldStrength A x 3 2,
    classicalFieldStrength A x 1 3,
    classicalFieldStrength A x 2 1]

lemma classicalMagneticField_def (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    classicalMagneticField A x =
      ![classicalFieldStrength A x 3 2,
        classicalFieldStrength A x 1 3,
        classicalFieldStrength A x 2 1] := by
  rw [classicalMagneticField]

/-- Explicit formula for the classical electric field $\vec{E}^\pm_{\mathbf{cl}}$ of the circularly
polarized plane wave (Eq. (3.10) first line, line 639). -/
theorem classicalElectricField_circularPlaneWave (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    classicalElectricField (circularPlaneWavePotential s ε k₀ k₃) x =
      ![ε * k₀ * Real.cos (planeWavePhase k₀ k₃ x),
        s * ε * k₀ * Real.sin (planeWavePhase k₀ k₃ x),
        0] := by
  ext i
  rw [classicalElectricField_def, classicalFieldStrength_circularPlaneWave]
  fin_cases i <;> simp

/-- Explicit formula for the classical magnetic field $\vec{B}^\pm_{\mathbf{cl}}$ of the circularly
polarized plane wave (Eq. (3.10) second line, line 640). -/
theorem classicalMagneticField_circularPlaneWave (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    classicalMagneticField (circularPlaneWavePotential s ε k₀ k₃) x =
      ![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
        ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
        0] := by
  ext i
  rw [classicalMagneticField_def, classicalFieldStrength_circularPlaneWave]
  fin_cases i <;> simp

private lemma classicalFieldStrengthUp_circularPlaneWave (s ε k₀ k₃ : ℝ) (y : Fin 4 → ℝ)
    (b c : Fin 4) :
    classicalFieldStrengthUp minkowskiMetric4 (circularPlaneWavePotential s ε k₀ k₃) y b c =
      minkowskiMetric4 b b * minkowskiMetric4 c c *
        classicalFieldStrength (circularPlaneWavePotential s ε k₀ k₃) y b c := by
  rw [classicalFieldStrengthUp_def,
    Fintype.sum_eq_single b (fun d' hd' ↦ by simp [minkowskiMetric4_offDiag hd'.symm]),
    Fintype.sum_eq_single c (fun e he ↦ by simp [minkowskiMetric4_offDiag he.symm])]

/-- Evaluation of the classical Maxwell operator
$\mathcal{E}_{\mathrm{Maxwell}}^a = \partial_b F^{ba}$ on the circularly polarized plane wave
$A^\pm_{\mathbf{cl}}$:
$\mathcal{E}_{\mathrm{Maxwell}}^a(A^\pm_{\mathbf{cl}}) =
(k_0^2 - k_3^2) A^{\pm, a}_{\mathbf{cl}}$. -/
theorem maxwellEOM_circularPlaneWave (s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) (a : Fin 4) :
    maxwellEOM minkowskiMetric4 (circularPlaneWavePotential s ε k₀ k₃) x a =
      (k₀ ^ 2 - k₃ ^ 2) * circularPlaneWavePotential s ε k₀ k₃ x a := by
  have hzero (b a' : Fin 4)
      (hc : ∀ y, classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a' = 0) :
      partialDeriv b (fun y ↦ classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a') x = 0 := by
    have hfn : (fun y ↦ classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a') = fun _ ↦ 0 := funext hc
    rw [hfn, Dynamics.partialDeriv_const]
  have hcos (b a' : Fin 4) (m : ℝ)
      (hc : ∀ y, classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a' =
        m * Real.cos (planeWavePhase k₀ k₃ y)) :
      partialDeriv b (fun y ↦ classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a') x =
        -m * Real.sin (planeWavePhase k₀ k₃ x) *
          (if b = 0 then k₀ else if b = 3 then -k₃ else 0) := by
    have hfn : (fun y ↦ classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a') =
        fun y ↦ m * Real.cos (planeWavePhase k₀ k₃ y) := funext hc
    rw [hfn, partialDeriv_cos_planeWavePhase]
  have hsin (b a' : Fin 4) (m : ℝ)
      (hc : ∀ y, classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a' =
        m * Real.sin (planeWavePhase k₀ k₃ y)) :
      partialDeriv b (fun y ↦ classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a') x =
        m * Real.cos (planeWavePhase k₀ k₃ x) *
          (if b = 0 then k₀ else if b = 3 then -k₃ else 0) := by
    have hfn : (fun y ↦ classicalFieldStrengthUp minkowskiMetric4
        (circularPlaneWavePotential s ε k₀ k₃) y b a') =
        fun y ↦ m * Real.sin (planeWavePhase k₀ k₃ y) := funext hc
    rw [hfn, partialDeriv_sin_planeWavePhase]
  rw [maxwellEOM_def, Fin.sum_univ_four]
  fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [hzero 0 0 (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hcos 1 0 (ε * k₀) (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hsin 2 0 (s * ε * k₀) (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hzero 3 0 (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      circularPlaneWavePotential_zero]
    simp
  · rw [hcos 0 1 (-(ε * k₀)) (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hzero 1 1 (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hzero 2 1 (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hcos 3 1 (-(ε * k₃)) (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      circularPlaneWavePotential_one]
    simp
    ring
  · rw [hsin 0 2 (-(s * ε * k₀)) (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hzero 1 2 (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hzero 2 2 (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hsin 3 2 (-(s * ε * k₃)) (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      circularPlaneWavePotential_two]
    simp
    ring
  · rw [hzero 0 3 (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hcos 1 3 (ε * k₃) (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hsin 2 3 (s * ε * k₃) (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      hzero 3 3 (fun y ↦ by
        rw [classicalFieldStrengthUp_circularPlaneWave, classicalFieldStrength_circularPlaneWave]
        simp [minkowskiMetric4_diag]),
      circularPlaneWavePotential_three]
    simp

/-- The circularly polarized plane wave $A^\pm_{\mathbf{cl}}$ with $\varepsilon \neq 0$ solves the
classical Maxwell equations $\partial_b F^{ba} = 0$ across spacetime if and only if the classical
dispersion relation $k_0^2 - k_3^2 = 0$ holds (Eq. (3.9), line 631; lines 629–632). -/
theorem maxwellEOM_circularPlaneWave_eq_zero_iff {s ε k₀ k₃ : ℝ} (hε : ε ≠ 0) :
    (∀ (x : Fin 4 → ℝ) (a : Fin 4),
      maxwellEOM minkowskiMetric4 (circularPlaneWavePotential s ε k₀ k₃) x a = 0) ↔
    k₀ ^ 2 - k₃ ^ 2 = 0 := by
  simp_rw [maxwellEOM_circularPlaneWave]
  constructor
  · intro h
    by_cases hk₀ : k₀ = 0
    · by_cases hk₃ : k₃ = 0
      · simp [hk₀, hk₃]
      · have hx := h ![0, 0, 0, -Real.pi / (2 * k₃)] 1
        have hphase : planeWavePhase k₀ k₃ ![0, 0, 0, -Real.pi / (2 * k₃)] = Real.pi / 2 := by
          rw [planeWavePhase_def]
          simp [hk₀]
          field_simp [hk₃]
        rw [circularPlaneWavePotential_one, hphase, Real.sin_pi_div_two, mul_one] at hx
        exact (mul_eq_zero.mp hx).resolve_right hε
    · have hx := h ![Real.pi / (2 * k₀), 0, 0, 0] 1
      have hphase : planeWavePhase k₀ k₃ ![Real.pi / (2 * k₀), 0, 0, 0] = Real.pi / 2 := by
        rw [planeWavePhase_def]
        simp
        field_simp [hk₀]
      rw [circularPlaneWavePotential_one, hphase, Real.sin_pi_div_two, mul_one] at hx
      exact (mul_eq_zero.mp hx).resolve_right hε
  · intro hk x a
    rw [hk, zero_mul]

/-- The deformed $\kappa$-Minkowski field strength $\mathcal{F}_{ab}$ evaluated on the circularly
polarized plane wave $A^\pm$ (Eqs. (3.11) and (3.16), lines 654 and
681–687). -/
theorem covFieldStrength_circularPlaneWave (lam s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
        (circularPlaneWavePotential s ε k₀ k₃) x =
      ![![0,
          ε * k₀ * Real.cos (planeWavePhase k₀ k₃ x),
          s * ε * k₀ * Real.sin (planeWavePhase k₀ k₃ x),
          0],
        ![-(ε * k₀ * Real.cos (planeWavePhase k₀ k₃ x)),
          0,
          -(s * lam * ε ^ 2 * k₀),
          ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x)],
        ![-(s * ε * k₀ * Real.sin (planeWavePhase k₀ k₃ x)),
          s * lam * ε ^ 2 * k₀,
          0,
          s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x)],
        ![0,
          -(ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x)),
          -(s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x)),
          0]] := by
  have hf1 (y : Fin 4 → ℝ) :
      DifferentiableAt ℝ (fun u : ℝ ↦ ε * Real.sin u) (planeWavePhase k₀ k₃ y) :=
    (differentiableAt_const ε).fun_mul Real.differentiable_sin.differentiableAt
  have hf2 (y : Fin 4 → ℝ) :
      DifferentiableAt ℝ (fun u : ℝ ↦ -s * ε * Real.cos u) (planeWavePhase k₀ k₃ y) :=
    (differentiableAt_const (-s * ε)).fun_mul Real.differentiable_cos.differentiableAt
  have hfn0 :
      (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y 0) = fun _ ↦ 0 :=
    funext (circularPlaneWavePotential_zero s ε k₀ k₃)
  have hfn1 :
      (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y 1) =
        fun y ↦ ε * Real.sin (planeWavePhase k₀ k₃ y) :=
    funext (circularPlaneWavePotential_one s ε k₀ k₃)
  have hfn2 :
      (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y 2) =
        fun y ↦ -s * ε * Real.cos (planeWavePhase k₀ k₃ y) :=
    funext (circularPlaneWavePotential_two s ε k₀ k₃)
  have hfn3 :
      (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y 3) = fun _ ↦ 0 :=
    funext (circularPlaneWavePotential_three s ε k₀ k₃)
  have hpb :
      ∀ c d' : Fin 4,
        liePoissonBracket (kappaStructureConstants lam)
          (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y c)
          (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y d') x = 0 := by
    intro c d'
    fin_cases c <;> fin_cases d' <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals try rw [hfn0]
    all_goals try rw [hfn1]
    all_goals try rw [hfn2]
    all_goals try rw [hfn3]
    all_goals try simp only [liePoissonBracket_const_left, liePoissonBracket_const_right]
    · exact liePoissonBracket_comp_planeWavePhase lam k₀ k₃
        (fun u ↦ ε * Real.sin u) (fun u ↦ ε * Real.sin u) x (hf1 x) (hf1 x)
    · exact liePoissonBracket_comp_planeWavePhase lam k₀ k₃
        (fun u ↦ ε * Real.sin u) (fun u ↦ -s * ε * Real.cos u) x (hf1 x) (hf2 x)
    · exact liePoissonBracket_comp_planeWavePhase lam k₀ k₃
        (fun u ↦ -s * ε * Real.cos u) (fun u ↦ ε * Real.sin u) x (hf2 x) (hf1 x)
    · exact liePoissonBracket_comp_planeWavePhase lam k₀ k₃
        (fun u ↦ -s * ε * Real.cos u) (fun u ↦ -s * ε * Real.cos u) x (hf2 x) (hf2 x)
  have htrig :
      Real.sin (planeWavePhase k₀ k₃ x) ^ 2 + Real.cos (planeWavePhase k₀ k₃ x) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (planeWavePhase k₀ k₃ x)
  have h12 :
      covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          (circularPlaneWavePotential s ε k₀ k₃) x 1 2 = -(s * lam * ε ^ 2 * k₀) := by
    calc
      covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          (circularPlaneWavePotential s ε k₀ k₃) x 1 2 =
        -(lam * ε ^ 2 * Real.sin (planeWavePhase k₀ k₃ x) ^ 2 * s * k₀) -
          lam * ε ^ 2 * s * k₀ * Real.cos (planeWavePhase k₀ k₃ x) ^ 2 := by
        rw [covFieldStrength_def]
        simp only [kappaRho_circularPlaneWavePotential, Matrix.one_apply, hpb, add_zero]
        simp_rw [partialDeriv_circularPlaneWavePotential]
        simp [kappaGamma_apply, Fin.sum_univ_four]
        ring
      _ = -(s * lam * ε ^ 2 * k₀) *
            (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 + Real.cos (planeWavePhase k₀ k₃ x) ^ 2) := by
        ring
      _ = -(s * lam * ε ^ 2 * k₀) := by rw [htrig, mul_one]
  have h21 :
      covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          (circularPlaneWavePotential s ε k₀ k₃) x 2 1 = s * lam * ε ^ 2 * k₀ := by
    calc
      covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          (circularPlaneWavePotential s ε k₀ k₃) x 2 1 =
        lam * s * ε ^ 2 * Real.cos (planeWavePhase k₀ k₃ x) ^ 2 * k₀ +
          lam * s * ε ^ 2 * k₀ * Real.sin (planeWavePhase k₀ k₃ x) ^ 2 := by
        rw [covFieldStrength_def]
        simp only [kappaRho_circularPlaneWavePotential, Matrix.one_apply, hpb, add_zero]
        simp_rw [partialDeriv_circularPlaneWavePotential]
        simp [kappaGamma_apply, Fin.sum_univ_four]
        ring
      _ = s * lam * ε ^ 2 * k₀ *
            (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 + Real.cos (planeWavePhase k₀ k₃ x) ^ 2) := by
        ring
      _ = s * lam * ε ^ 2 * k₀ := by rw [htrig, mul_one]
  ext a b
  fin_cases a <;> fin_cases b <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals try (exact h12)
  all_goals try (exact h21)
  all_goals
    rw [covFieldStrength_def]
    simp only [kappaRho_circularPlaneWavePotential, Matrix.one_apply, hpb, add_zero]
    simp_rw [partialDeriv_circularPlaneWavePotential]
  all_goals try (simp [kappaGamma_apply, Fin.sum_univ_four]; done)
  all_goals
    simp [kappaGamma_apply, Fin.sum_univ_four]
    ring

/-- The deformed electric field $\vec{E} := (\mathcal{F}_{01}, \mathcal{F}_{02}, \mathcal{F}_{03})$
(Eq. (3.15), line 681). -/
noncomputable def deformedElectricField (lam : ℝ) (A : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 0 1,
    covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 0 2,
    covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 0 3]

lemma deformedElectricField_def (lam : ℝ) (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    deformedElectricField lam A x =
      ![covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 0 1,
        covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 0 2,
        covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          A x 0 3] := by
  rw [deformedElectricField]

/-- The deformed magnetic field $\vec{B} := (\mathcal{F}_{32}, \mathcal{F}_{13}, \mathcal{F}_{21})$
(Eq. (3.15), line 681). -/
noncomputable def deformedMagneticField (lam : ℝ) (A : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 3 2,
    covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 1 3,
    covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 2 1]

lemma deformedMagneticField_def (lam : ℝ) (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    deformedMagneticField lam A x =
      ![covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 3 2,
        covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x 1 3,
        covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          A x 2 1] := by
  rw [deformedMagneticField]

/-- Explicit formula for the deformed electric field $\vec{E}^\pm$ of the circularly polarized plane
wave (Eq. (3.16) first line, line 685):
$\vec{E}^\pm = \varepsilon k_0 (\cos(k_0 x^0 - k_3 x^3), \pm\sin(k_0 x^0 - k_3 x^3), 0)$. -/
theorem deformedElectricField_circularPlaneWave (lam s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    deformedElectricField lam (circularPlaneWavePotential s ε k₀ k₃) x =
      ![ε * k₀ * Real.cos (planeWavePhase k₀ k₃ x),
        s * ε * k₀ * Real.sin (planeWavePhase k₀ k₃ x),
        0] := by
  ext i
  rw [deformedElectricField_def, covFieldStrength_circularPlaneWave]
  fin_cases i <;> simp

/-- Explicit formula for the deformed magnetic field $\vec{B}^\pm$ of the circularly polarized plane
wave (Eq. (3.16) second line, line 686):
$\vec{B}^\pm = (\mp \varepsilon k_3 \sin(k_0 x^0 - k_3 x^3),
\varepsilon k_3 \cos(k_0 x^0 - k_3 x^3), \pm \lambda \varepsilon^2 k_0)$, exhibiting a non-zero
longitudinal component $B_z^\pm = \pm \lambda \varepsilon^2 k_0$. -/
theorem deformedMagneticField_circularPlaneWave (lam s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x =
      ![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
        ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
        s * lam * ε ^ 2 * k₀] := by
  ext i
  rw [deformedMagneticField_def, covFieldStrength_circularPlaneWave]
  fin_cases i <;> simp

/-- Commutative limit $\lim_{\lambda \to 0} \vec{E}^\pm = \vec{E}^\pm_{\mathbf{cl}}$
(Eq. (3.17), line 690). -/
theorem deformedElectricField_circularPlaneWave_eq_classical (lam s ε k₀ k₃ : ℝ)
    (x : Fin 4 → ℝ) :
    deformedElectricField lam (circularPlaneWavePotential s ε k₀ k₃) x =
      classicalElectricField (circularPlaneWavePotential s ε k₀ k₃) x := by
  rw [deformedElectricField_circularPlaneWave, classicalElectricField_circularPlaneWave]

/-- Commutative limit $\lim_{\lambda \to 0} \vec{B}^\pm = \vec{B}^\pm_{\mathbf{cl}}$
(Eq. (3.17), line 690). -/
theorem deformedMagneticField_circularPlaneWave_tendsto_classical (s ε k₀ k₃ : ℝ)
    (x : Fin 4 → ℝ) (i : Fin 3) :
    Filter.Tendsto
      (fun lam ↦ deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x i)
      (nhds 0)
      (nhds (classicalMagneticField (circularPlaneWavePotential s ε k₀ k₃) x i)) := by
  have hfun :
      (fun lam ↦ deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x i) =
      fun lam ↦
        ![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
          ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
          s * lam * ε ^ 2 * k₀] i := by
    ext lam
    rw [deformedMagneticField_circularPlaneWave]
  rw [hfun, classicalMagneticField_circularPlaneWave]
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · change Filter.Tendsto (fun lam ↦ s * lam * ε ^ 2 * k₀) (nhds 0) (nhds 0)
    have h0 : (0 : ℝ) = s * 0 * ε ^ 2 * k₀ := by ring
    conv_rhs => rw [h0]
    exact ((tendsto_const_nhds.mul Filter.tendsto_id).mul tendsto_const_nhds).mul
      tendsto_const_nhds

/-- The raised deformed field strength $\mathcal{F}^{ab}$ on the circularly polarized plane wave
$A^\pm$. -/
theorem covFieldStrengthUp_circularPlaneWave (lam s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) (a b : Fin 4) :
    covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) x a b =
      minkowskiMetric4 a a * minkowskiMetric4 b b *
        covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          (circularPlaneWavePotential s ε k₀ k₃) x a b :=
  kappa_covFieldStrengthUp_apply lam (circularPlaneWavePotential s ε k₀ k₃) x a b

private lemma covDeriv_comp_planeWavePhase (lam s ε k₀ k₃ : ℝ) (f : ℝ → ℝ)
    (x : Fin 4 → ℝ) (hf : DifferentiableAt ℝ f (planeWavePhase k₀ k₃ x)) (c : Fin 4) :
    covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
        (circularPlaneWavePotential s ε k₀ k₃) c
        (fun y ↦ f (planeWavePhase k₀ k₃ y)) x =
      deriv f (planeWavePhase k₀ k₃ x) *
        (if c = 0 then k₀
         else if c = 1 then -lam * (ε * Real.sin (planeWavePhase k₀ k₃ x)) * k₀
         else if c = 2 then -lam * (-s * ε * Real.cos (planeWavePhase k₀ k₃ x)) * k₀
         else -k₃) := by
  have hpb :
      ∀ m : Fin 4,
        liePoissonBracket (kappaStructureConstants lam)
          (fun y ↦ circularPlaneWavePotential s ε k₀ k₃ y m)
          (fun y ↦ f (planeWavePhase k₀ k₃ y)) x = 0 := by
    intro m
    fin_cases m
    · simp [liePoissonBracket_const_left]
    · simpa using liePoissonBracket_comp_planeWavePhase lam k₀ k₃
        (fun u ↦ ε * Real.sin u) f x
        ((differentiableAt_const ε).fun_mul Real.differentiable_sin.differentiableAt) hf
    · simpa using liePoissonBracket_comp_planeWavePhase lam k₀ k₃
        (fun u ↦ -s * ε * Real.cos u) f x
        ((differentiableAt_const (-s * ε)).fun_mul Real.differentiable_cos.differentiableAt) hf
    · simp [liePoissonBracket_const_left]
  rw [covDeriv_def]
  simp_rw [kappaRho_circularPlaneWavePotential, Matrix.one_apply, hpb, add_zero,
    partialDeriv_comp_planeWavePhase f k₀ k₃ x hf]
  fin_cases c <;>
    simp [kappaGamma_apply, Fin.sum_univ_four] <;>
    ring

private lemma covDeriv_const_mul_cos_planeWavePhase (lam s ε k₀ k₃ m : ℝ)
    (x : Fin 4 → ℝ) (c : Fin 4) :
    covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
        (circularPlaneWavePotential s ε k₀ k₃) c
        (fun y ↦ m * Real.cos (planeWavePhase k₀ k₃ y)) x =
      -m * Real.sin (planeWavePhase k₀ k₃ x) *
        (if c = 0 then k₀
         else if c = 1 then -lam * (ε * Real.sin (planeWavePhase k₀ k₃ x)) * k₀
         else if c = 2 then -lam * (-s * ε * Real.cos (planeWavePhase k₀ k₃ x)) * k₀
         else -k₃) := by
  have hd : DifferentiableAt ℝ (fun u : ℝ ↦ m * Real.cos u) (planeWavePhase k₀ k₃ x) :=
    (differentiableAt_const m).fun_mul Real.differentiable_cos.differentiableAt
  have hderiv : deriv (fun u : ℝ ↦ m * Real.cos u) (planeWavePhase k₀ k₃ x) =
      -m * Real.sin (planeWavePhase k₀ k₃ x) := by
    rw [deriv_const_mul _ Real.differentiable_cos.differentiableAt, Real.deriv_cos]
    ring
  rw [covDeriv_comp_planeWavePhase lam s ε k₀ k₃ (fun u ↦ m * Real.cos u) x hd c, hderiv]

private lemma covDeriv_const_mul_sin_planeWavePhase (lam s ε k₀ k₃ m : ℝ)
    (x : Fin 4 → ℝ) (c : Fin 4) :
    covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
        (circularPlaneWavePotential s ε k₀ k₃) c
        (fun y ↦ m * Real.sin (planeWavePhase k₀ k₃ y)) x =
      m * Real.cos (planeWavePhase k₀ k₃ x) *
        (if c = 0 then k₀
         else if c = 1 then -lam * (ε * Real.sin (planeWavePhase k₀ k₃ x)) * k₀
         else if c = 2 then -lam * (-s * ε * Real.cos (planeWavePhase k₀ k₃ x)) * k₀
         else -k₃) := by
  have hd : DifferentiableAt ℝ (fun u : ℝ ↦ m * Real.sin u) (planeWavePhase k₀ k₃ x) :=
    (differentiableAt_const m).fun_mul Real.differentiable_sin.differentiableAt
  have hderiv : deriv (fun u : ℝ ↦ m * Real.sin u) (planeWavePhase k₀ k₃ x) =
      m * Real.cos (planeWavePhase k₀ k₃ x) := by
    rw [deriv_const_mul _ Real.differentiable_sin.differentiableAt, Real.deriv_sin]
  rw [covDeriv_comp_planeWavePhase lam s ε k₀ k₃ (fun u ↦ m * Real.sin u) x hd c, hderiv]

private lemma covDeriv_covFieldStrengthUp_circularPlaneWave (lam s ε k₀ k₃ : ℝ)
    (x : Fin 4 → ℝ) (c a : Fin 4) :
    covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
        (circularPlaneWavePotential s ε k₀ k₃) c
        (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
          (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c a) x =
      if c = 0 ∧ a = 1 then ε * k₀ ^ 2 * Real.sin (planeWavePhase k₀ k₃ x)
      else if c = 0 ∧ a = 2 then -(s * ε * k₀ ^ 2 * Real.cos (planeWavePhase k₀ k₃ x))
      else if c = 1 ∧ a = 0 then
        -(ε * k₀ ^ 2 * Real.sin (planeWavePhase k₀ k₃ x)) *
          (-lam * (ε * Real.sin (planeWavePhase k₀ k₃ x)))
      else if c = 1 ∧ a = 3 then
        -(ε * k₀ * k₃ * Real.sin (planeWavePhase k₀ k₃ x)) *
          (-lam * (ε * Real.sin (planeWavePhase k₀ k₃ x)))
      else if c = 2 ∧ a = 0 then
        (s * ε * k₀ ^ 2 * Real.cos (planeWavePhase k₀ k₃ x)) *
          (-lam * (-s * ε * Real.cos (planeWavePhase k₀ k₃ x)))
      else if c = 2 ∧ a = 3 then
        (s * ε * k₀ * k₃ * Real.cos (planeWavePhase k₀ k₃ x)) *
          (-lam * (-s * ε * Real.cos (planeWavePhase k₀ k₃ x)))
      else if c = 3 ∧ a = 1 then -(ε * k₃ ^ 2 * Real.sin (planeWavePhase k₀ k₃ x))
      else if c = 3 ∧ a = 2 then s * ε * k₃ ^ 2 * Real.cos (planeWavePhase k₀ k₃ x)
      else 0 := by
  have hconst (c' a' : Fin 4) (m : ℝ)
      (hc : ∀ y, covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a' = m) :
      covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          (circularPlaneWavePotential s ε k₀ k₃) c'
          (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
            (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a') x =
        0 := by
    have hfn :
        (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
          (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a') =
        fun _ ↦ m := funext hc
    rw [hfn, covDeriv_const]
  have hcos (c' a' : Fin 4) (m : ℝ)
      (hc : ∀ y, covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a' =
        m * Real.cos (planeWavePhase k₀ k₃ y)) :
      covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          (circularPlaneWavePotential s ε k₀ k₃) c'
          (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
            (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a') x =
        -m * Real.sin (planeWavePhase k₀ k₃ x) *
          (if c' = 0 then k₀
           else if c' = 1 then -lam * (ε * Real.sin (planeWavePhase k₀ k₃ x)) * k₀
           else if c' = 2 then -lam * (-s * ε * Real.cos (planeWavePhase k₀ k₃ x)) * k₀
           else -k₃) := by
    have hfn :
        (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
          (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a') =
        fun y ↦ m * Real.cos (planeWavePhase k₀ k₃ y) := funext hc
    rw [hfn, covDeriv_const_mul_cos_planeWavePhase]
  have hsin (c' a' : Fin 4) (m : ℝ)
      (hc : ∀ y, covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a' =
        m * Real.sin (planeWavePhase k₀ k₃ y)) :
      covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
          (circularPlaneWavePotential s ε k₀ k₃) c'
          (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
            (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a') x =
        m * Real.cos (planeWavePhase k₀ k₃ x) *
          (if c' = 0 then k₀
           else if c' = 1 then -lam * (ε * Real.sin (planeWavePhase k₀ k₃ x)) * k₀
           else if c' = 2 then -lam * (-s * ε * Real.cos (planeWavePhase k₀ k₃ x)) * k₀
           else -k₃) := by
    have hfn :
        (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
          (kappaGamma lam) (kappaRho lam) (circularPlaneWavePotential s ε k₀ k₃) y c' a') =
        fun y ↦ m * Real.sin (planeWavePhase k₀ k₃ y) := funext hc
    rw [hfn, covDeriv_const_mul_sin_planeWavePhase]
  fin_cases c <;> fin_cases a <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [hconst 0 0 0 (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
  · rw [hcos 0 1 (-(ε * k₀)) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
    ring
  · rw [hsin 0 2 (-(s * ε * k₀)) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
    ring
  · rw [hconst 0 3 0 (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
  · rw [hcos 1 0 (ε * k₀) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
    ring
  · rw [hconst 1 1 0 (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
  · rw [hconst 1 2 (-(s * lam * ε ^ 2 * k₀)) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
  · rw [hcos 1 3 (ε * k₃) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
    ring
  · rw [hsin 2 0 (s * ε * k₀) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
    ring
  · rw [hconst 2 1 (s * lam * ε ^ 2 * k₀) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
  · rw [hconst 2 2 0 (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
  · rw [hsin 2 3 (s * ε * k₃) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
    ring
  · rw [hconst 3 0 0 (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
  · rw [hcos 3 1 (-(ε * k₃)) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
    ring
  · rw [hsin 3 2 (-(s * ε * k₃)) (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp
    ring
  · rw [hconst 3 3 0 (fun y ↦ by
      rw [covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [minkowskiMetric4_diag])]
    simp

/-- Eq. (3.13) first line (lines 663–665): explicit evaluation of $\mathcal{E}_G^0$ on the
circularly polarized plane-wave Ansatz $A^\pm$:
$\mathcal{E}_G^0 = -\lambda\big[\big(2\lambda^2(1+3\alpha)\varepsilon^2 + 6\alpha - 1\big)k_0^2 +
(6\alpha + 2)k_3^2\big]\varepsilon^2$. -/
theorem kappaGenEOM_circularPlaneWave_zero (lam α s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (x : Fin 4 → ℝ) :
    kappaGenEOM lam α (circularPlaneWavePotential s ε k₀ k₃) x 0 =
      -lam *
        (((2 * lam ^ 2 * (1 + 3 * α) * ε ^ 2 + 6 * α - 1) * k₀ ^ 2 +
          (6 * α + 2) * k₃ ^ 2) * ε ^ 2) := by
  have htrig :
      Real.sin (planeWavePhase k₀ k₃ x) ^ 2 + Real.cos (planeWavePhase k₀ k₃ x) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (planeWavePhase k₀ k₃ x)
  calc
    kappaGenEOM lam α (circularPlaneWavePotential s ε k₀ k₃) x 0 =
        -lam *
          (((2 * lam ^ 2 * (1 + 3 * α) * ε ^ 2 * s ^ 2 +
              6 * α *
                (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 * s ^ 2 +
                  Real.cos (planeWavePhase k₀ k₃ x) ^ 2) -
              (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 +
                Real.cos (planeWavePhase k₀ k₃ x) ^ 2 * s ^ 2)) * k₀ ^ 2 +
            (6 * α + 2) *
              (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 * s ^ 2 +
                Real.cos (planeWavePhase k₀ k₃ x) ^ 2) * k₃ ^ 2) * ε ^ 2) := by
      rw [kappaGenEOM_def, genEOM_def, covEOM_def]
      simp_rw [fun c ↦ covDeriv_covFieldStrengthUp_circularPlaneWave lam s ε k₀ k₃ x c 0,
        covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [kappaStructureConstants_f, minkowskiMetric4_diag, Fin.sum_univ_four]
      ring
    _ = -lam *
        (((2 * lam ^ 2 * (1 + 3 * α) * ε ^ 2 + 6 * α - 1) * k₀ ^ 2 +
          (6 * α + 2) * k₃ ^ 2) * ε ^ 2) := by
      simp only [hs, mul_one, htrig]

/-- Eq. (3.13) second line for $a = 1$ (line 666):
$\mathcal{E}_G^1 =
A_1^\pm \big[\big(1 - 2\lambda^2(6\alpha + 1)\varepsilon^2\big)k_0^2 - k_3^2\big]$. -/
theorem kappaGenEOM_circularPlaneWave_one (lam α s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (x : Fin 4 → ℝ) :
    kappaGenEOM lam α (circularPlaneWavePotential s ε k₀ k₃) x 1 =
      circularPlaneWavePotential s ε k₀ k₃ x 1 *
        ((1 - 2 * lam ^ 2 * (6 * α + 1) * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2) := by
  calc
    kappaGenEOM lam α (circularPlaneWavePotential s ε k₀ k₃) x 1 =
        ε * Real.sin (planeWavePhase k₀ k₃ x) *
          ((1 - 2 * lam ^ 2 * (6 * α + 1) * ε ^ 2 * s ^ 2) * k₀ ^ 2 - k₃ ^ 2) := by
      rw [kappaGenEOM_def, genEOM_def, covEOM_def]
      simp_rw [fun c ↦ covDeriv_covFieldStrengthUp_circularPlaneWave lam s ε k₀ k₃ x c 1,
        covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [kappaStructureConstants_f, minkowskiMetric4_diag, Fin.sum_univ_four]
      ring
    _ = circularPlaneWavePotential s ε k₀ k₃ x 1 *
        ((1 - 2 * lam ^ 2 * (6 * α + 1) * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2) := by
      rw [circularPlaneWavePotential_one, hs, mul_one]

/-- Eq. (3.13) second line for $a = 2$ (line 666):
$\mathcal{E}_G^2 =
A_2^\pm \big[\big(1 - 2\lambda^2(6\alpha + 1)\varepsilon^2\big)k_0^2 - k_3^2\big]$. -/
theorem kappaGenEOM_circularPlaneWave_two (lam α s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    kappaGenEOM lam α (circularPlaneWavePotential s ε k₀ k₃) x 2 =
      circularPlaneWavePotential s ε k₀ k₃ x 2 *
        ((1 - 2 * lam ^ 2 * (6 * α + 1) * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2) := by
  rw [kappaGenEOM_def, genEOM_def, covEOM_def]
  simp_rw [fun c ↦ covDeriv_covFieldStrengthUp_circularPlaneWave lam s ε k₀ k₃ x c 2,
    covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
  simp [kappaStructureConstants_f, minkowskiMetric4_diag, Fin.sum_univ_four]
  ring

/-- Eq. (3.13) third line (lines 667–668):
$\mathcal{E}_G^3 = -(12\alpha + 1)\lambda \varepsilon^2 k_0 k_3$. -/
theorem kappaGenEOM_circularPlaneWave_three (lam α s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (x : Fin 4 → ℝ) :
    kappaGenEOM lam α (circularPlaneWavePotential s ε k₀ k₃) x 3 =
      -(12 * α + 1) * lam * ε ^ 2 * k₀ * k₃ := by
  have htrig :
      Real.sin (planeWavePhase k₀ k₃ x) ^ 2 + Real.cos (planeWavePhase k₀ k₃ x) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (planeWavePhase k₀ k₃ x)
  calc
    kappaGenEOM lam α (circularPlaneWavePotential s ε k₀ k₃) x 3 =
        -lam * ε ^ 2 * k₀ * k₃ *
          ((2 * s ^ 2 - 1) * Real.sin (planeWavePhase k₀ k₃ x) ^ 2 +
            (2 - s ^ 2) * Real.cos (planeWavePhase k₀ k₃ x) ^ 2 +
            12 * α *
              (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 * s ^ 2 +
                Real.cos (planeWavePhase k₀ k₃ x) ^ 2)) := by
      rw [kappaGenEOM_def, genEOM_def, covEOM_def]
      simp_rw [fun c ↦ covDeriv_covFieldStrengthUp_circularPlaneWave lam s ε k₀ k₃ x c 3,
        covFieldStrengthUp_circularPlaneWave, covFieldStrength_circularPlaneWave]
      simp [kappaStructureConstants_f, minkowskiMetric4_diag, Fin.sum_univ_four]
      ring
    _ = -(12 * α + 1) * lam * ε ^ 2 * k₀ * k₃ *
          (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 +
            Real.cos (planeWavePhase k₀ k₃ x) ^ 2) := by
      simp only [hs, mul_one]
      ring
    _ = -(12 * α + 1) * lam * ε ^ 2 * k₀ * k₃ := by
      rw [htrig, mul_one]

/-- When $\alpha \neq -1/12$ and $\lambda, \varepsilon, k_0, k_3 \neq 0$, the component
$\mathcal{E}_G^3$ in Eq. (3.13) (lines 667–668) does not vanish, so the plane-wave Ansatz
(3.11) does not solve $\mathcal{E}_G^a = 0$ (line 677). -/
theorem kappaGenEOM_circularPlaneWave_ne_zero_of_ne_neg_one_twelfth
    {lam α s ε k₀ k₃ : ℝ} (hs : s ^ 2 = 1) (hα : α ≠ -(1 / 12 : ℝ))
    (hlam : lam ≠ 0) (hε : ε ≠ 0) (hk₀ : k₀ ≠ 0) (hk₃ : k₃ ≠ 0) (x : Fin 4 → ℝ) :
    kappaGenEOM lam α (circularPlaneWavePotential s ε k₀ k₃) x 3 ≠ 0 := by
  rw [kappaGenEOM_circularPlaneWave_three lam α s ε k₀ k₃ hs x]
  have hα' : -(12 * α + 1) ≠ 0 := fun h0 ↦ hα (by linarith)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα' hlam) (pow_ne_zero 2 hε)) hk₀) hk₃

/-- At $\alpha = -1/12$, the circularly polarized plane-wave Ansatz (3.11) satisfies
$\mathcal{E}_G^3 = 0$ identically and $\mathcal{E}_G^a \propto (1 - \lambda^2 \varepsilon^2)k_0^2 -
k_3^2$ for $a = 0, 1, 2$ (lines 670–675). -/
theorem kappaGenEOM_neg_one_twelfth_circularPlaneWave (lam s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (x : Fin 4 → ℝ) :
    (fun a : Fin 4 ↦
      kappaGenEOM lam (-(1 / 12 : ℝ)) (circularPlaneWavePotential s ε k₀ k₃) x a) =
    ![(3 / 2 : ℝ) * lam * ε ^ 2 * ((1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2),
      circularPlaneWavePotential s ε k₀ k₃ x 1 * ((1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2),
      circularPlaneWavePotential s ε k₀ k₃ x 2 * ((1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2),
      0] := by
  ext a
  fin_cases a <;> dsimp
  · rw [kappaGenEOM_circularPlaneWave_zero lam (-(1 / 12 : ℝ)) s ε k₀ k₃ hs x]
    ring
  · rw [kappaGenEOM_circularPlaneWave_one lam (-(1 / 12 : ℝ)) s ε k₀ k₃ hs x]
    ring
  · rw [kappaGenEOM_circularPlaneWave_two lam (-(1 / 12 : ℝ)) s ε k₀ k₃ x]
    ring
  · rw [kappaGenEOM_circularPlaneWave_three lam (-(1 / 12 : ℝ)) s ε k₀ k₃ hs x]
    ring

/-- Eq. (3.14) (line 673; lines 670–675): at $\alpha = -1/12$, the circularly
polarized plane-wave potential $A^\pm$ with $\varepsilon \neq 0$ solves the $\kappa$-Minkowski
equations of motion $\mathcal{E}_G^a = 0$ if and only if the deformed dispersion relation
$(1 - \lambda^2 \varepsilon^2) k_0^2 - k_3^2 = 0$ holds. -/
theorem kappaGenEOM_neg_one_twelfth_circularPlaneWave_eq_zero_iff
    {lam s ε k₀ k₃ : ℝ} (hs : s ^ 2 = 1) (hε : ε ≠ 0) :
    (∀ (x : Fin 4 → ℝ) (a : Fin 4),
      kappaGenEOM lam (-(1 / 12 : ℝ)) (circularPlaneWavePotential s ε k₀ k₃) x a = 0) ↔
    (1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2 = 0 := by
  constructor
  · intro h
    by_cases hk₀ : k₀ = 0
    · by_cases hk₃ : k₃ = 0
      · simp [hk₀, hk₃]
      · have hx := h ![0, 0, 0, -Real.pi / (2 * k₃)] 1
        rw [kappaGenEOM_circularPlaneWave_one lam (-(1 / 12 : ℝ)) s ε k₀ k₃ hs] at hx
        have hphase : planeWavePhase k₀ k₃ ![0, 0, 0, -Real.pi / (2 * k₃)] = Real.pi / 2 := by
          rw [planeWavePhase_def]
          simp [hk₀]
          field_simp [hk₃]
        rw [circularPlaneWavePotential_one, hphase, Real.sin_pi_div_two, mul_one] at hx
        have hrel := (mul_eq_zero.mp hx).resolve_left hε
        linarith
    · have hx := h ![Real.pi / (2 * k₀), 0, 0, 0] 1
      rw [kappaGenEOM_circularPlaneWave_one lam (-(1 / 12 : ℝ)) s ε k₀ k₃ hs] at hx
      have hphase : planeWavePhase k₀ k₃ ![Real.pi / (2 * k₀), 0, 0, 0] = Real.pi / 2 := by
        rw [planeWavePhase_def]
        simp
        field_simp [hk₀]
      rw [circularPlaneWavePotential_one, hphase, Real.sin_pi_div_two, mul_one] at hx
      have hrel := (mul_eq_zero.mp hx).resolve_left hε
      linarith
  · intro hdisp x a
    have hvec := congr_fun
      (kappaGenEOM_neg_one_twelfth_circularPlaneWave lam s ε k₀ k₃ hs x) a
    rw [hvec, hdisp]
    fin_cases a <;> simp

/-- The Euclidean norm $|\vec{v}| = \sqrt{v_1^2 + v_2^2 + v_3^2}$ of a 3-vector
$\vec{v} \in \mathbb{R}^3$. -/
noncomputable def vec3Norm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (v i) ^ 2)

lemma vec3Norm_def (v : Fin 3 → ℝ) :
    vec3Norm v = Real.sqrt (∑ i : Fin 3, (v i) ^ 2) := by
  rw [vec3Norm]

/-- Eq. (3.18) (line 700): the Euclidean norm of the deformed electric field
$\vec{E}^\pm$ equals $|k_0 \varepsilon|$ and coincides with the norm of its classical counterpart
$\vec{E}^\pm_{\mathbf{cl}}$. -/
theorem deformedElectricField_norm_eq (lam s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (x : Fin 4 → ℝ) :
    vec3Norm (deformedElectricField lam (circularPlaneWavePotential s ε k₀ k₃) x) =
      |k₀ * ε| := by
  rw [vec3Norm_def, deformedElectricField_circularPlaneWave]
  have hsum :
      (∑ i : Fin 3,
        (![ε * k₀ * Real.cos (planeWavePhase k₀ k₃ x),
          s * ε * k₀ * Real.sin (planeWavePhase k₀ k₃ x),
          0] i) ^ 2) =
      (k₀ * ε) ^ 2 := by
    calc
      (∑ i : Fin 3,
          (![ε * k₀ * Real.cos (planeWavePhase k₀ k₃ x),
            s * ε * k₀ * Real.sin (planeWavePhase k₀ k₃ x),
            0] i) ^ 2) =
        (k₀ * ε) ^ 2 *
          (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 * s ^ 2 +
            Real.cos (planeWavePhase k₀ k₃ x) ^ 2) := by
          simp [Fin.sum_univ_three]
          ring
      _ = (k₀ * ε) ^ 2 := by
        rw [hs, mul_one, Real.sin_sq_add_cos_sq, mul_one]
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Eq. (3.19) (line 704): the deformed dispersion relation (3.14) is equivalent to
the field-amplitude energy shift $k_0^2 - k_3^2 = \lambda^2 \boldsymbol{\varepsilon}^2$, where
$\boldsymbol{\varepsilon} = |\vec{E}^\pm| = |k_0 \varepsilon|$. -/
theorem deformedDispersion_iff_energy_shift (lam s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (x : Fin 4 → ℝ) :
    (1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2 = 0 ↔
      k₀ ^ 2 - k₃ ^ 2 =
        lam ^ 2 *
          vec3Norm (deformedElectricField lam (circularPlaneWavePotential s ε k₀ k₃) x) ^ 2 := by
  rw [deformedElectricField_norm_eq lam s ε k₀ k₃ hs x, sq_abs]
  constructor <;> intro h <;> linarith

/-- Section 4, Eq. (4.6) (line 757): when $1 - \lambda^2 \varepsilon^2 \neq 0$, the deformed
dispersion relation (3.14) is equivalent to
$k_0^2 - \frac{k_3^2}{1 - \lambda^2 \varepsilon^2} = 0$. -/
theorem deformedDispersion_iff_div (lam ε k₀ k₃ : ℝ) (hreg : 1 - lam ^ 2 * ε ^ 2 ≠ 0) :
    (1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2 = 0 ↔
      k₀ ^ 2 - k₃ ^ 2 / (1 - lam ^ 2 * ε ^ 2) = 0 := by
  constructor <;> intro h
  · have hmul : k₀ ^ 2 * (1 - lam ^ 2 * ε ^ 2) = k₃ ^ 2 := by linarith
    rw [sub_eq_zero, eq_div_iff hreg]
    exact hmul
  · have h' : k₀ ^ 2 = k₃ ^ 2 / (1 - lam ^ 2 * ε ^ 2) := sub_eq_zero.mp h
    have hmul : k₀ ^ 2 * (1 - lam ^ 2 * ε ^ 2) = k₃ ^ 2 := (eq_div_iff hreg).mp h'
    linarith

/-- The Euclidean norm of the classical electric field $\vec{E}^\pm_{\mathbf{cl}}$ equals
$|k_0 \varepsilon|$. -/
theorem classicalElectricField_norm_eq (s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (x : Fin 4 → ℝ) :
    vec3Norm (classicalElectricField (circularPlaneWavePotential s ε k₀ k₃) x) =
      |k₀ * ε| := by
  rw [← deformedElectricField_circularPlaneWave_eq_classical 0 s ε k₀ k₃ x]
  exact deformedElectricField_norm_eq 0 s ε k₀ k₃ hs x

/-- On the classical dispersion shell $k_0^2 - k_3^2 = 0$ (Eq. (3.9)), the classical
magnetic field norm $|\vec{B}^\pm_{\mathbf{cl}}|$ equals $|k_0 \varepsilon|$. -/
theorem classicalMagneticField_norm_eq (s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (hdisp : k₀ ^ 2 - k₃ ^ 2 = 0) (x : Fin 4 → ℝ) :
    vec3Norm (classicalMagneticField (circularPlaneWavePotential s ε k₀ k₃) x) =
      |k₀ * ε| := by
  rw [vec3Norm_def, classicalMagneticField_circularPlaneWave s ε k₀ k₃ x]
  have hk : k₃ ^ 2 = k₀ ^ 2 := by linarith
  have hsum :
      (∑ i : Fin 3,
        (![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
          ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
          0] i) ^ 2) =
      (k₀ * ε) ^ 2 := by
    calc
      (∑ i : Fin 3,
          (![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
            ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
            0] i) ^ 2) =
        k₃ ^ 2 * ε ^ 2 *
          (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 * s ^ 2 +
            Real.cos (planeWavePhase k₀ k₃ x) ^ 2) := by
          simp [Fin.sum_univ_three]
          ring
      _ = (k₀ * ε) ^ 2 := by
        rw [hs, mul_one, Real.sin_sq_add_cos_sq, mul_one, hk]
        ring
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Eq. (3.20) (line 708): on the deformed dispersion shell
$(1 - \lambda^2 \varepsilon^2) k_0^2 - k_3^2 = 0$ (Eq. (3.14)), the Euclidean norm of
the deformed magnetic field $\vec{B}^\pm$ equals $|k_0 \varepsilon|$. -/
theorem deformedMagneticField_norm_eq (lam s ε k₀ k₃ : ℝ) (hs : s ^ 2 = 1)
    (hdisp : (1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2 = 0) (x : Fin 4 → ℝ) :
    vec3Norm (deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x) =
      |k₀ * ε| := by
  rw [vec3Norm_def, deformedMagneticField_circularPlaneWave lam s ε k₀ k₃ x]
  have hk : k₃ ^ 2 = (1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 := by linarith
  have hsum :
      (∑ i : Fin 3,
        (![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
          ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
          s * lam * ε ^ 2 * k₀] i) ^ 2) =
      (k₀ * ε) ^ 2 := by
    calc
      (∑ i : Fin 3,
          (![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
            ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
            s * lam * ε ^ 2 * k₀] i) ^ 2) =
        k₃ ^ 2 * ε ^ 2 *
          (Real.sin (planeWavePhase k₀ k₃ x) ^ 2 * s ^ 2 +
            Real.cos (planeWavePhase k₀ k₃ x) ^ 2) +
        s ^ 2 * lam ^ 2 * ε ^ 4 * k₀ ^ 2 := by
          simp [Fin.sum_univ_three]
          ring
      _ = (k₀ * ε) ^ 2 := by
        rw [hs, mul_one, Real.sin_sq_add_cos_sq, mul_one, one_mul, hk]
        ring
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Eq. (3.21) (line 712) and Section 4, Eq. (4.8) (line 766): on the deformed dispersion shell
$(1 - \lambda^2 \varepsilon^2) k_0^2 - k_3^2 = 0$, the Euclidean norms of the deformed magnetic and
electric fields are equal: $|\vec{B}^\pm| = |\vec{E}^\pm| = |k_0 \varepsilon|$. -/
theorem deformedMagneticField_norm_eq_deformedElectricField_norm (lam s ε k₀ k₃ : ℝ)
    (hs : s ^ 2 = 1) (hdisp : (1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2 = 0)
    (x : Fin 4 → ℝ) :
    vec3Norm (deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x) =
      vec3Norm (deformedElectricField lam (circularPlaneWavePotential s ε k₀ k₃) x) := by
  rw [deformedMagneticField_norm_eq lam s ε k₀ k₃ hs hdisp x,
    deformedElectricField_norm_eq lam s ε k₀ k₃ hs x]

/-- Although $|\vec{B}^\pm| = |\vec{E}^\pm|$, the deformed magnetic field $\vec{B}^\pm$ has a
non-zero longitudinal component $B_z^\pm = s \lambda \varepsilon^2 k_0$ whenever
$\lambda, \varepsilon, k_0 \neq 0$ (Section 3.2.2, bullet 2, line 696). -/
theorem deformedMagneticField_longitudinal_ne_zero {lam s ε k₀ k₃ : ℝ}
    (hs : s ^ 2 = 1) (hlam : lam ≠ 0) (hε : ε ≠ 0) (hk₀ : k₀ ≠ 0) (x : Fin 4 → ℝ) :
    deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x 2 ≠ 0 := by
  rw [deformedMagneticField_circularPlaneWave lam s ε k₀ k₃ x]
  change s * lam * ε ^ 2 * k₀ ≠ 0
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, sq, zero_mul] at hs
    norm_num at hs
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs_ne hlam) (pow_ne_zero 2 hε)) hk₀

/-- Section 3.2.2 (line 696) and Section 4 (line 764) of `arXiv:2304.04857v2` state that
$\vec{B}^\pm$ is not orthogonal to $\vec{E}^\pm$ because $B_z^\pm = s \lambda \varepsilon^2 k_0$
is non-zero; in fact, since $E_z^\pm = 0$ and the transverse components are orthogonal,
$\vec{E}^\pm \cdot \vec{B}^\pm = 0$ identically. -/
theorem deformedElectricField_dotProduct_deformedMagneticField_eq_zero
    (lam s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ) :
    deformedElectricField lam (circularPlaneWavePotential s ε k₀ k₃) x ⬝ᵥ
      deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x = 0 := by
  rw [deformedElectricField_circularPlaneWave, deformedMagneticField_circularPlaneWave,
    dotProduct, Fin.sum_univ_three]
  simp
  ring

/-- Formal refutation of the Section 3.2.2 (line 696) and Section 4 (line 764) remark
(`arXiv:2304.04857v2`): under all standing and local circular plane-wave hypotheses ($s^2 = 1$,
$\lambda, \varepsilon, k_0, k_3 \neq 0$, and the deformed dispersion shell), there exist no
parameters and spacetime point at which $\vec{E}^\pm$ and $\vec{B}^\pm$ fail to be orthogonal. -/
theorem not_exists_nonOrthogonal_kappaCircularPlaneWave :
    ¬ ∃ (lam s ε k₀ k₃ : ℝ) (x : Fin 4 → ℝ),
      s ^ 2 = 1 ∧ lam ≠ 0 ∧ ε ≠ 0 ∧ k₀ ≠ 0 ∧ k₃ ≠ 0 ∧
      (1 - lam ^ 2 * ε ^ 2) * k₀ ^ 2 - k₃ ^ 2 = 0 ∧
      deformedElectricField lam (circularPlaneWavePotential s ε k₀ k₃) x ⬝ᵥ
        deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x ≠ 0 := by
  rintro ⟨lam, s, ε, k₀, k₃, x, -, -, -, -, -, -, hne⟩
  exact hne (deformedElectricField_dotProduct_deformedMagneticField_eq_zero lam s ε k₀ k₃ x)

/-- What fails due to $B_z^\pm = s \lambda \varepsilon^2 k_0 \neq 0$ (Section 3.2.2, line 696, and
Section 4, line 764) is transversality with respect to the wave vector $\vec{k} = (0, 0, k_3)$:
$\vec{B}^\pm \cdot \vec{k} = s \lambda \varepsilon^2 k_0 k_3 \neq 0$ whenever
$\lambda, \varepsilon, k_0, k_3 \neq 0$. -/
theorem deformedMagneticField_dotProduct_waveVector_ne_zero
    {lam s ε k₀ k₃ : ℝ} (hs : s ^ 2 = 1) (hlam : lam ≠ 0) (hε : ε ≠ 0)
    (hk₀ : k₀ ≠ 0) (hk₃ : k₃ ≠ 0) (x : Fin 4 → ℝ) :
    deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x ⬝ᵥ
      ![0, 0, k₃] ≠ 0 := by
  rw [deformedMagneticField_circularPlaneWave, dotProduct, Fin.sum_univ_three]
  have hdot :
      ![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
          ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
          s * lam * ε ^ 2 * k₀] 0 * (![0, 0, k₃] : Fin 3 → ℝ) 0 +
        ![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
          ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
          s * lam * ε ^ 2 * k₀] 1 * (![0, 0, k₃] : Fin 3 → ℝ) 1 +
        ![-s * ε * k₃ * Real.sin (planeWavePhase k₀ k₃ x),
          ε * k₃ * Real.cos (planeWavePhase k₀ k₃ x),
          s * lam * ε ^ 2 * k₀] 2 * (![0, 0, k₃] : Fin 3 → ℝ) 2 =
      s * lam * ε ^ 2 * k₀ * k₃ := by
    simp
  rw [hdot]
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, sq, zero_mul] at hs
    norm_num at hs
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs_ne hlam) (pow_ne_zero 2 hε)) hk₀)
    hk₃

/-- Non-vacuity witness showing that the $\alpha = -1/12$ plane-wave equations of motion, exact
orthogonality $\vec{E}^\pm \cdot \vec{B}^\pm = 0$, non-zero longitudinal component
$B_z^\pm \neq 0$, and non-transversality $\vec{B}^\pm \cdot \vec{k} \neq 0$ hold simultaneously for
explicit non-zero parameters. -/
theorem exists_kappaCircularPlaneWave_solution_orthogonal_nonTransverse :
    ∃ (lam s ε k₀ k₃ : ℝ),
      lam ≠ 0 ∧ s ^ 2 = 1 ∧ ε ≠ 0 ∧ k₀ ≠ 0 ∧ k₃ ≠ 0 ∧
      (∀ (x : Fin 4 → ℝ) (a : Fin 4),
        kappaGenEOM lam (-(1 / 12 : ℝ))
          (circularPlaneWavePotential s ε k₀ k₃) x a = 0) ∧
      (∀ x : Fin 4 → ℝ,
        deformedElectricField lam (circularPlaneWavePotential s ε k₀ k₃) x ⬝ᵥ
          deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x = 0) ∧
      (∀ x : Fin 4 → ℝ,
        deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x 2 ≠ 0) ∧
      (∀ x : Fin 4 → ℝ,
        deformedMagneticField lam (circularPlaneWavePotential s ε k₀ k₃) x ⬝ᵥ
          ![0, 0, k₃] ≠ 0) := by
  have hlam : (1 : ℝ) ≠ 0 := by norm_num
  have hs : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hε : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hk₀ : (2 : ℝ) ≠ 0 := by norm_num
  have hk₃ : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hdisp : (1 - (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) * (2 : ℝ) ^ 2 - Real.sqrt 3 ^ 2 = 0 := by
    rw [hsq]
    norm_num
  refine ⟨1, 1, 1 / 2, 2, Real.sqrt 3, hlam, hs, hε, hk₀, hk₃, ?_, ?_, ?_, ?_⟩
  · exact (kappaGenEOM_neg_one_twelfth_circularPlaneWave_eq_zero_iff
      (lam := 1) (k₀ := 2) (k₃ := Real.sqrt 3) hs hε).mpr hdisp
  · exact deformedElectricField_dotProduct_deformedMagneticField_eq_zero
      1 1 (1 / 2) 2 (Real.sqrt 3)
  · exact deformedMagneticField_longitudinal_ne_zero (k₃ := Real.sqrt 3) hs hlam hε hk₀
  · exact deformedMagneticField_dotProduct_waveVector_ne_zero hs hlam hε hk₀ hk₃

end KappaMinkowskiPlaneWaves

end Papers.arxiv_2304_04857
