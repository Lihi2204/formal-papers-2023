/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang, "A
   Novel Stochastic Interacting Particle-Field Algorithm for 3D Parabolic-Parabolic Keller-Segel
   Chemotaxis System", arXiv:2309.13554, https://arxiv.org/abs/2309.13554, DOI:
   https://doi.org/10.1007/s10915-025-02816-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent
public import PaperLib.Analysis.PDE.CoulombEigenfunction.YukawaFourier
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Stochastic Interacting Particle-Field (SIPF) Algorithm and Cluster Geometry

Three-dimensional Yukawa Green's function and implicit-Euler concentration resolvent step,
truncated Fourier mode lattice and spectral multipliers, vanishing-relaxation ($\varepsilon \to 0$)
elliptic consistency limits, shifted collocation quadrature avoiding the Green's kernel pole,
Euler-Maruyama and operator-split particle updates, and regular tetrahedron multi-cluster
geometry.

## Main declarations

* `Papers.«arxiv-2309.13554».sipfBeta`, `Papers.«arxiv-2309.13554».sipfGreen3D`,
  `Papers.«arxiv-2309.13554».integral_cexp_neg_inner_mul_sipfGreen3D`: 3D screened Green's
  function $\mathcal{K}_{\varepsilon, \delta t}(x) = -e^{-\beta \|x\|} / (4\pi \|x\|)$ with
  $\beta = \sqrt{k^2 + \varepsilon / \delta t}$ and angular Fourier transform
  $-(\|\omega\|^2 + k^2 + \varepsilon / \delta t)^{-1}$.
* `Papers.«arxiv-2309.13554».IsImplicitEulerConcStep`,
  `Papers.«arxiv-2309.13554».isImplicitEulerConcStep_iff_screened_poisson`,
  `Papers.«arxiv-2309.13554».eq_sipfConcentrationStepExact_of_isImplicitEulerConcStep`,
  `Papers.«arxiv-2309.13554».sipfConcentrationStepExact_positive_mass_witness`,
  `Papers.«arxiv-2309.13554».sipfConcentrationStepExact`,
  `Papers.«arxiv-2309.13554».integral_cexp_neg_inner_mul_sipfConcentrationStepExact`: implicit-Euler
  screened Poisson PDE, whole-space bounded-$C^2$ Yukawa resolvent inversion, strictly positive-mass
  non-vacuity witness on $\mathbb{R}^3$, and derivation of the exact Fourier multiplier update.
* `Papers.«arxiv-2309.13554».sipfFreqSet`, `Papers.«arxiv-2309.13554».sipfFreqVec`,
  `Papers.«arxiv-2309.13554».sipfHistoryMultiplier`,
  `Papers.«arxiv-2309.13554».sipfSourceMultiplier`,
  `Papers.«arxiv-2309.13554».sipfEmpiricalFourier`,
  `Papers.«arxiv-2309.13554».sipfConcentrationStepFourier`,
  `Papers.«arxiv-2309.13554».sipfReconstructField`: discrete 3D Fourier mode lattice, spectral
  multipliers, empirical particle Fourier transform, spectral concentration update, $L^{-3}$
  periodic box spatial field reconstruction, and $\varepsilon \to 0^+$ elliptic consistency limits.
* `Papers.«arxiv-2309.13554».sipfGridPoint`, `Papers.«arxiv-2309.13554».sipfGridIndices`,
  `Papers.«arxiv-2309.13554».sipfSpatialShift`,
  `Papers.«arxiv-2309.13554».norm_shifted_sub_gridPoint_ge`,
  `Papers.«arxiv-2309.13554».differentiableAt_sipfGreen3D_shifted`: collocation quadrature grid,
  sub-cell spatial shift guaranteeing $\|X + \bar{X} - x_{j,m,l}\| \ge \frac{\sqrt{3} L}{2 H}$,
  and singularity avoidance for $\nabla \mathcal{K}_{\varepsilon, \delta t}$.
* `Papers.«arxiv-2309.13554».sipfDirectParticleDrift`,
  `Papers.«arxiv-2309.13554».sipfDirectParticleDrift_eq_explicit`,
  `Papers.«arxiv-2309.13554».sipfShiftedFieldDrift`,
  `Papers.«arxiv-2309.13554».sipfParticleStepEM`,
  `Papers.«arxiv-2309.13554».sipfParticleStepEM_eq_of_isImplicitEulerConcStep`,
  `Papers.«arxiv-2309.13554».sipfAlg2ParticleStep`,
  `Papers.«arxiv-2309.13554».sipfAlg3Step`: Euler-Maruyama and split particle-field position
  and spectral updates.
* `Papers.«arxiv-2309.13554».tetrahedronCenter`,
  `Papers.«arxiv-2309.13554».dist_tetrahedronCenter_eq_sqrt_three`,
  `Papers.«arxiv-2309.13554».disjoint_tetrahedron_balls`: pairwise distance $\sqrt{3}$ and
  disjointness of radius-$1/2$ balls centered at the four regular tetrahedron vertices.

## Source correspondence

* `arXiv:2309.13554` (`TDKS-JSC-Final.tex`): Section 3,
  Eqs. `\eqref{rho_particle}`-`\eqref{IPS_Cstep}` and lines 408-410 (lines 227-412), Algorithm 1
  (`\label{alg:SIPM-C}`, lines 305-320), Remark on vanishing $\varepsilon$ (lines 321-322),
  Eqs. `\eqref{OnestepX_EM}`, `\eqref{IPS_Xstep_full}`, and `\eqref{grid}`-`\eqref{eqn:sp_shft}`
  (lines 328-358), Algorithm 2 (`\label{alg:SIPM-rho}`, lines 362-383), Algorithm 3
  (`\label{alg:SIPM}`, lines 390-403), and Section 4.4 shifted/multi-cluster initial
  configurations (lines 684-718).

## Formalization notes

* Eq. (19) (line 243) writes $\mathcal{H} \subseteq \mathbb{N}^3$ instead of
  $\mathbb{Z}^3$; `sipfFreqSet_nat_misses_cosine` shows that no finite trigonometric sum over
  $\mathbb{N}$ can represent $\cos(2\pi x / L)$, whereas `sipfFreqSet` uses $\mathbb{Z}^3$.
* Algorithm 1 lines 315-317 (`\label{alg:SIPM-C}`) multiplies by $(-1)^{j+m+l}$ and subtracts $F$,
  which for $c_{n-1} = 0$ and $M > 0$ produces $-M / (k^2 + \varepsilon / \delta t) < 0$ at the
  zero mode instead of $+M / (k^2 + \varepsilon / \delta t) > 0$ from `\eqref{IPS_Cstep}` and
  lines 408-410 (`alg1_sign_discrepancy`).
* Algorithm 2 line 371 (`\label{alg:SIPM-rho}`) inverts $L / H$ to $H / L$ (with ceiling in place
  of floor) relative to `\eqref{eqn:sp_shft}`; at $L = 4, H = 8, X = 0$ this hits the grid point
  $x_{2,2,2} = (1, 1, 1)$ where $\mathcal{K}_{\varepsilon, \delta t}$ is non-differentiable
  (`alg2_spatialShift_typo_hits_grid`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13554

open CoulombEigenfunction Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### 3D Yukawa Green's Function and Exact Concentration Step -/

/-- Screening parameter $\beta = \sqrt{k^2 + \varepsilon / \delta t}$ of the implicit-Euler
chemical concentration resolvent. -/
def sipfBeta (k ε dt : ℝ) : ℝ := Real.sqrt (k ^ 2 + ε / dt)

/-- Defining formula for `sipfBeta`. -/
@[simp, grind =]
theorem sipfBeta_def (k ε dt : ℝ) : sipfBeta k ε dt = Real.sqrt (k ^ 2 + ε / dt) := by
  rw [sipfBeta]

/-- Nonnegativity of `sipfBeta`. -/
theorem sipfBeta_nonneg (k ε dt : ℝ) : 0 ≤ sipfBeta k ε dt := by
  rw [sipfBeta_def]; exact Real.sqrt_nonneg _

/-- Strict positivity of `sipfBeta` when $k^2 + \varepsilon / \delta t > 0$. -/
theorem sipfBeta_pos {k ε dt : ℝ} (hβ : 0 < k ^ 2 + ε / dt) : 0 < sipfBeta k ε dt := by
  rw [sipfBeta_def]; exact Real.sqrt_pos_of_pos hβ

/-- Square identity $\beta^2 = k^2 + \varepsilon / \delta t$ for nonnegative radicand. -/
theorem sipfBeta_sq {k ε dt : ℝ} (hβ : 0 ≤ k ^ 2 + ε / dt) :
    sipfBeta k ε dt ^ 2 = k ^ 2 + ε / dt := by
  rw [sipfBeta_def, Real.sq_sqrt hβ]

/-- Three-dimensional Green's function $\mathcal{K}_{\varepsilon, \delta t} = -G_\beta$ of the
screened elliptic operator $\Delta - k^2 - \varepsilon / \delta t$ on $\mathbb{R}^3$. -/
def sipfGreen3D (ε dt k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -yukawaKernel (sipfBeta k ε dt) x

/-- Unapplied function-form definition of `sipfGreen3D`. -/
theorem sipfGreen3D_def (ε dt k : ℝ) :
    sipfGreen3D ε dt k = fun x ↦ -yukawaKernel (sipfBeta k ε dt) x := by
  funext x; rw [sipfGreen3D]

/-- Pointwise evaluation of `sipfGreen3D` in terms of `yukawaKernel`. -/
@[simp, grind =]
theorem sipfGreen3D_eq_neg_yukawaKernel (ε dt k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sipfGreen3D ε dt k x = -yukawaKernel (sipfBeta k ε dt) x := by
  rw [sipfGreen3D]

/-- Closed-form 3D spatial expression $\mathcal{K}_{\varepsilon, \delta t}(x) =
-\frac{\exp(-\beta \|x\|)}{4 \pi \|x\|}$ for $x \neq 0$ and $k^2 + \varepsilon / \delta t > 0$. -/
theorem sipfGreen3D_apply {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    sipfGreen3D ε dt k x = -Real.exp (-sipfBeta k ε dt * ‖x‖) / (4 * Real.pi * ‖x‖) := by
  rw [sipfGreen3D_eq_neg_yukawaKernel, yukawaKernel_three (sipfBeta_pos hβ) hx, neg_div]

/-- Explicit 3D gradient assertion `HasGradientAt` for `sipfGreen3D` away from the origin. -/
theorem hasGradientAt_sipfGreen3D {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasGradientAt (sipfGreen3D ε dt k)
      (((1 + sipfBeta k ε dt * ‖x‖) * Real.exp (-sipfBeta k ε dt * ‖x‖) /
        (4 * Real.pi * ‖x‖ ^ 3)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, sipfGreen3D_def]
  refine (hasFDerivAt_yukawaKernel_three (sipfBeta_pos hβ) hx).neg.congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply]

/-- Explicit 3D spatial gradient of `sipfGreen3D` away from the origin. -/
theorem gradient_sipfGreen3D {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∇ (sipfGreen3D ε dt k) x =
      ((1 + sipfBeta k ε dt * ‖x‖) * Real.exp (-sipfBeta k ε dt * ‖x‖) /
        (4 * Real.pi * ‖x‖ ^ 3)) • x :=
  (hasGradientAt_sipfGreen3D hβ hx).gradient

/-- Norm of the 3D gradient of `sipfGreen3D` away from the origin. -/
theorem norm_gradient_sipfGreen3D {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖∇ (sipfGreen3D ε dt k) x‖ =
      (1 + sipfBeta k ε dt * ‖x‖) * Real.exp (-sipfBeta k ε dt * ‖x‖) /
        (4 * Real.pi * ‖x‖ ^ 2) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hβ0 : 0 ≤ sipfBeta k ε dt := sipfBeta_nonneg k ε dt
  have hnonneg : 0 ≤ (1 + sipfBeta k ε dt * ‖x‖) * Real.exp (-sipfBeta k ε dt * ‖x‖) /
      (4 * Real.pi * ‖x‖ ^ 3) := by positivity
  rw [gradient_sipfGreen3D hβ hx, norm_smul, Real.norm_of_nonneg hnonneg]
  field_simp [hx0.ne', pi_ne_zero]

/-- `sipfGreen3D` is not differentiable at the origin whenever $k^2 + \varepsilon / \delta t > 0$.
-/
theorem not_differentiableAt_sipfGreen3D_zero {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt) :
    ¬DifferentiableAt ℝ (sipfGreen3D ε dt k) 0 := by
  intro h
  have heq : yukawaKernel (sipfBeta k ε dt) = fun x ↦ -sipfGreen3D ε dt k x := by
    ext x; simp [sipfGreen3D_eq_neg_yukawaKernel]
  exact not_differentiableAt_yukawaKernel_three_zero (sipfBeta_pos hβ) (heq ▸ h.neg)

/-- Angular-frequency Fourier transform of `sipfGreen3D`:
$\int_{\mathbb{R}^3} e^{-i \langle x, \omega \rangle} \mathcal{K}_{\varepsilon, \delta t}(x)\, dx
= -(\|\omega\|^2 + k^2 + \varepsilon / \delta t)^{-1}$. -/
theorem integral_cexp_neg_inner_mul_sipfGreen3D {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (sipfGreen3D ε dt k x : ℂ) =
      -((‖ω‖ ^ 2 + k ^ 2 + ε / dt : ℝ)⁻¹ : ℂ) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (sipfGreen3D ε dt k x : ℂ)) =
      fun x ↦ -(Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
        (yukawaKernel (sipfBeta k ε dt) x : ℂ)) := by
    ext x; simp [sipfGreen3D_eq_neg_yukawaKernel]
  rw [heq, integral_neg, integral_cexp_neg_inner_mul_yukawaKernel (sipfBeta_pos hβ) ω,
    sipfBeta_sq hβ.le, add_assoc]

/-- Exact spatial implicit-Euler concentration update
$c_n = -\mathcal{K}_{\varepsilon, \delta t} \star ((\varepsilon / \delta t) c_{n-1} + \rho_n)$ on
$\mathbb{R}^3$. -/
def sipfConcentrationStepExact (ε dt k : ℝ)
    (cPrev ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  yukawaConv (sipfBeta k ε dt) (fun y ↦ (ε / dt) * cPrev y + ρ y)

/-- Unapplied definition of `sipfConcentrationStepExact`. -/
theorem sipfConcentrationStepExact_def (ε dt k : ℝ)
    (cPrev ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    sipfConcentrationStepExact ε dt k cPrev ρ =
      yukawaConv (sipfBeta k ε dt) (fun y ↦ (ε / dt) * cPrev y + ρ y) := by
  rw [sipfConcentrationStepExact]

/-- Pointwise evaluation of `sipfConcentrationStepExact`. -/
@[simp, grind =]
theorem sipfConcentrationStepExact_apply (ε dt k : ℝ)
    (cPrev ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sipfConcentrationStepExact ε dt k cPrev ρ x =
      yukawaConv (sipfBeta k ε dt) (fun y ↦ (ε / dt) * cPrev y + ρ y) x := by
  rw [sipfConcentrationStepExact]

/-- Convolution integral representation of `sipfConcentrationStepExact` via `-sipfGreen3D`. -/
theorem sipfConcentrationStepExact_eq_neg_green_conv (ε dt k : ℝ)
    (cPrev ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sipfConcentrationStepExact ε dt k cPrev ρ x =
      -∫ y : EuclideanSpace ℝ (Fin 3),
        sipfGreen3D ε dt k (x - y) * ((ε / dt) * cPrev y + ρ y) := by
  rw [sipfConcentrationStepExact_apply, yukawaConv_def, ← integral_neg]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [sipfGreen3D_eq_neg_yukawaKernel])

/-- Implicit-Euler time-stepping relation
$\varepsilon (c_n(x) - c_{n-1}(x)) / \delta t = \Delta c_n(x) - k^2 c_n(x) + \rho_n(x)$ for the
chemical concentration field on $\mathbb{R}^3$. -/
def IsImplicitEulerConcStep (ε dt k : ℝ)
    (cPrev ρ cNext : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ x, ε * (cNext x - cPrev x) / dt = Δ cNext x - k ^ 2 * cNext x + ρ x

/-- Defining characterization of `IsImplicitEulerConcStep`. -/
@[simp, grind =]
theorem isImplicitEulerConcStep_def (ε dt k : ℝ)
    (cPrev ρ cNext : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsImplicitEulerConcStep ε dt k cPrev ρ cNext ↔
      ∀ x, ε * (cNext x - cPrev x) / dt = Δ cNext x - k ^ 2 * cNext x + ρ x := by
  rw [IsImplicitEulerConcStep]

/-- For a nonzero time step $\delta t \neq 0$, `IsImplicitEulerConcStep` is equivalent to the
screened Poisson equation
$\Delta c_n(x) - (k^2 + \varepsilon / \delta t) c_n(x) =
-((\varepsilon / \delta t) c_{n-1}(x) + \rho_n(x))$. -/
theorem isImplicitEulerConcStep_iff_screened_poisson {ε dt k : ℝ} (hdt : dt ≠ 0)
    {cPrev ρ cNext : EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsImplicitEulerConcStep ε dt k cPrev ρ cNext ↔
      ∀ x, Δ cNext x - (k ^ 2 + ε / dt) * cNext x = -(ε / dt * cPrev x + ρ x) := by
  rw [isImplicitEulerConcStep_def]
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro hx
    have hx' : ε * (cNext x - cPrev x) = (Δ cNext x - k ^ 2 * cNext x + ρ x) * dt :=
      (div_eq_iff hdt).mp hx
    refine (mul_left_inj' hdt).mp ?_
    field_simp [hdt]
    linarith
  · intro hx
    have hx' : (Δ cNext x - (k ^ 2 + ε / dt) * cNext x) * dt =
        -(ε / dt * cPrev x + ρ x) * dt := congr_arg (· * dt) hx
    field_simp [hdt] at hx'
    exact (div_eq_iff hdt).mpr (by linarith)

/-- Exact Yukawa resolvent inversion for the implicit-Euler concentration step on all of
$\mathbb{R}^3$: any bounded $C^2$ solution `cNext` with bounded first and second Fréchet
derivatives solving `IsImplicitEulerConcStep` for $\delta t \neq 0$ and
$k^2 + \varepsilon / \delta t > 0$ equals `sipfConcentrationStepExact ε dt k cPrev ρ`. -/
theorem eq_sipfConcentrationStepExact_of_isImplicitEulerConcStep {ε dt k M₀ M₁ M₂ : ℝ}
    (hdt : dt ≠ 0) (hβ : 0 < k ^ 2 + ε / dt)
    {cPrev ρ cNext : EuclideanSpace ℝ (Fin 3) → ℝ} (hc : ContDiff ℝ 2 cNext)
    (hc₀ : ∀ y, ‖cNext y‖ ≤ M₀) (hc₁ : ∀ y, ‖fderiv ℝ cNext y‖ ≤ M₁)
    (hc₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ cNext) y‖ ≤ M₂)
    (hEuler : IsImplicitEulerConcStep ε dt k cPrev ρ cNext) :
    cNext = sipfConcentrationStepExact ε dt k cPrev ρ := by
  ext x
  have hfun : (fun y ↦ (ε / dt) * cPrev y + ρ y) =
      fun y ↦ -Δ cNext y + sipfBeta k ε dt ^ 2 • cNext y := by
    ext y
    have hy := (isImplicitEulerConcStep_iff_screened_poisson hdt).mp hEuler y
    rw [smul_eq_mul, sipfBeta_sq hβ.le]
    linarith
  rw [sipfConcentrationStepExact_apply, hfun,
    yukawaConv_neg_laplacian_add_of_bdd (sipfBeta_pos hβ) hc hc₀ hc₁ hc₂ x]

/-- Joint non-vacuity witness for `IsImplicitEulerConcStep` and
`eq_sipfConcentrationStepExact_of_isImplicitEulerConcStep` on a strictly positive-mass whole-space
physical configuration in $\mathbb{R}^3$: for every $\varepsilon \ge 0$, $\delta t > 0$, $k \ge 1$
(or any parameters with $\beta^2 = k^2 + \varepsilon / \delta t \ge 6$), and $M > 0$, taking
$c_{n-1} \equiv 0$, $c_n(x) = M (1 + \|x\|^2)^{-2} > 0$, and $\rho_n = (-\Delta + \beta^2) c_n > 0$
produces a strictly positive, globally supported bounded $C^2$ solution with positive total mass
$0 < \int_{\mathbb{R}^3} \rho_n = \pi^2 M \beta^2$ that satisfies every hypothesis and equals
`sipfConcentrationStepExact`. -/
theorem sipfConcentrationStepExact_positive_mass_witness {ε dt k M : ℝ} (hdt : 0 < dt)
    (hβ : 6 ≤ k ^ 2 + ε / dt) (hM : 0 < M) :
    let cPrev : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let cNext : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ M / (1 + ‖x‖ ^ 2) ^ 2
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ M * ((k ^ 2 + ε / dt) * (1 + ‖x‖ ^ 2) ^ 2 + 12 - 12 * ‖x‖ ^ 2) /
        (1 + ‖x‖ ^ 2) ^ 4
    (∀ x, 0 ≤ cPrev x) ∧ (∀ x, 0 < ρ x) ∧ (∀ x, 0 < cNext x) ∧
    (Integrable ρ volume ∧ 0 < ∫ x : EuclideanSpace ℝ (Fin 3), ρ x) ∧
    ContDiff ℝ 2 cNext ∧
    (∃ M₀ M₁ M₂ : ℝ, (∀ y, ‖cNext y‖ ≤ M₀) ∧ (∀ y, ‖fderiv ℝ cNext y‖ ≤ M₁) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ cNext) y‖ ≤ M₂)) ∧
    IsImplicitEulerConcStep ε dt k cPrev ρ cNext ∧
    cNext = sipfConcentrationStepExact ε dt k cPrev ρ := by
  dsimp only
  let β2 : ℝ := k ^ 2 + ε / dt
  let φ : ℝ → ℝ := fun s ↦ M / (1 + s) ^ 2
  let cPrev : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
  let cNext : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ M / (1 + ‖x‖ ^ 2) ^ 2
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ M * (β2 * (1 + ‖x‖ ^ 2) ^ 2 + 12 - 12 * ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ 4
  have hβ_pos : 0 < β2 := by linarith
  have h1pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < 1 + ‖x‖ ^ 2 := fun x ↦ by positivity
  have hc_cd : ContDiff ℝ 2 cNext :=
    contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2) fun x ↦
      pow_ne_zero 2 (h1pos x).ne'
  have hgrad_norm : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := fun x ↦ by
    have hg : ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
      simpa using TauCeti.gradient_mul_norm_sq_add (2 : ℝ) 0 x
    rw [hg, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
  have hΔ_sq : ∀ x : EuclideanSpace ℝ (Fin 3),
      Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = 6 := fun x ↦ by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num
  have hΔc : ∀ x : EuclideanSpace ℝ (Fin 3),
      Δ cNext x = M * (12 * ‖x‖ ^ 2 - 12) / (1 + ‖x‖ ^ 2) ^ 4 := fun x ↦ by
    have hcdφ : ContDiffAt ℝ 2 φ (‖x‖ ^ 2) :=
      contDiffAt_const.div ((contDiffAt_const.add contDiffAt_id).pow 2)
        (pow_ne_zero 2 (h1pos x).ne')
    have hφ' : deriv φ (‖x‖ ^ 2) = -2 * M / (1 + ‖x‖ ^ 2) ^ 3 := by
      have hd : HasDerivAt (fun s : ℝ ↦ M * ((1 + s) ^ 2)⁻¹)
          (-2 * M / (1 + ‖x‖ ^ 2) ^ 3) (‖x‖ ^ 2) := by
        have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + ‖x‖ ^ 2)) (‖x‖ ^ 2) := by
          simpa using ((hasDerivAt_id (‖x‖ ^ 2)).const_add (1 : ℝ)).fun_pow 2
        refine ((hpow.inv (pow_ne_zero 2 (h1pos x).ne')).const_mul M).congr_deriv ?_
        have hp : 1 + ‖x‖ ^ 2 ≠ 0 := (h1pos x).ne'
        field_simp [hp]
      simpa [φ, div_eq_mul_inv] using hd.deriv
    have hφ'' : deriv (deriv φ) (‖x‖ ^ 2) = 6 * M / (1 + ‖x‖ ^ 2) ^ 4 := by
      have hev : deriv φ =ᶠ[𝓝 (‖x‖ ^ 2)] fun s : ℝ ↦ -2 * M * ((1 + s) ^ 3)⁻¹ := by
        have hopen : ∀ s ∈ Ioi (-1 : ℝ), 0 < 1 + s := fun s hs ↦ by linarith [mem_Ioi.mp hs]
        filter_upwards [isOpen_Ioi.mem_nhds (by nlinarith [sq_nonneg ‖x‖] : (-1 : ℝ) < ‖x‖ ^ 2)]
          with s hs
        have hpos : 0 < 1 + s := hopen s hs
        have hpow : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ 2) (2 * (1 + s)) s := by
          simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).fun_pow 2
        have hd : HasDerivAt (fun u : ℝ ↦ M * ((1 + u) ^ 2)⁻¹)
            (-2 * M * ((1 + s) ^ 3)⁻¹) s := by
          refine ((hpow.inv (pow_ne_zero 2 hpos.ne')).const_mul M).congr_deriv ?_
          field_simp [hpos.ne']
        simpa [φ, div_eq_mul_inv] using hd.deriv
      have hd2 : HasDerivAt (fun s : ℝ ↦ -2 * M * ((1 + s) ^ 3)⁻¹)
          (6 * M / (1 + ‖x‖ ^ 2) ^ 4) (‖x‖ ^ 2) := by
        have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 3) (3 * (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
          simpa using ((hasDerivAt_id (‖x‖ ^ 2)).const_add (1 : ℝ)).fun_pow 3
        refine ((hpow.inv (pow_ne_zero 3 (h1pos x).ne')).const_mul (-2 * M)).congr_deriv ?_
        have hp : 1 + ‖x‖ ^ 2 ≠ 0 := (h1pos x).ne'
        field_simp [hp]; ring
      rw [hev.deriv_eq, hd2.deriv]
    have hcomp : cNext = φ ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2 := funext fun y ↦ rfl
    rw [hcomp, hcdφ.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)
      (contDiff_norm_sq (n := 2) ℝ).contDiffAt, hφ'', hφ', hgrad_norm, hΔ_sq]
    have hp : 1 + ‖x‖ ^ 2 ≠ 0 := (h1pos x).ne'
    field_simp [hp]; ring
  have hEuler : IsImplicitEulerConcStep ε dt k cPrev ρ cNext := by
    rw [isImplicitEulerConcStep_iff_screened_poisson hdt.ne']
    intro x
    rw [hΔc x]
    have hp : 1 + ‖x‖ ^ 2 ≠ 0 := (h1pos x).ne'
    dsimp only [cPrev, cNext, ρ, β2]
    field_simp [hp]
    ring
  have hρ_pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < ρ x := fun x ↦ by
    have hquad : 0 < β2 * (1 + ‖x‖ ^ 2) ^ 2 + 12 - 12 * ‖x‖ ^ 2 := by
      have hsq : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      nlinarith [hβ]
    exact div_pos (mul_pos hM hquad) (pow_pos (h1pos x) 4)
  have hc₀_bnd : ∀ y : EuclideanSpace ℝ (Fin 3), ‖cNext y‖ ≤ M := fun y ↦ by
    have hge1 : (1 : ℝ) ≤ (1 + ‖y‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    rw [Real.norm_of_nonneg (by dsimp [cNext]; positivity)]
    exact div_le_self hM.le hge1
  have hfderiv_c : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ cNext y = (-4 * M / (1 + ‖y‖ ^ 2) ^ 3) • innerSL ℝ y := fun y ↦ by
    have hp : 1 + ‖y‖ ^ 2 ≠ 0 := (h1pos y).ne'
    have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖z‖ ^ 2) ^ 2) _ y :=
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add (1 : ℝ)).pow 2
    have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) _ y :=
      (hasDerivAt_inv (pow_ne_zero 2 hp)).comp_hasFDerivAt y hpow
    have hcd : HasFDerivAt cNext ((-4 * M / (1 + ‖y‖ ^ 2) ^ 3) • innerSL ℝ y) y :=
      (hinv.const_mul M).congr_fderiv (by
        ext v
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          Nat.reduceSub, pow_one]
        field_simp [hp]; ring)
    exact hcd.fderiv
  have hc₁_bnd : ∀ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ cNext y‖ ≤ 4 * M := fun y ↦ by
    rw [hfderiv_c y, norm_smul, show (-4 * M / (1 + ‖y‖ ^ 2) ^ 3) =
        -(4 * M / (1 + ‖y‖ ^ 2) ^ 3) by ring, norm_neg, Real.norm_of_nonneg (by positivity)]
    have hnorm_in : ‖innerSL ℝ y‖ = ‖y‖ := innerSL_apply_norm ℝ y
    have hy_le : ‖y‖ ≤ (1 + ‖y‖ ^ 2) ^ 3 := by
      have h1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
      exact h1.trans (le_self_pow₀ (by linarith [sq_nonneg ‖y‖]) (by norm_num))
    rw [hnorm_in]
    calc (4 * M / (1 + ‖y‖ ^ 2) ^ 3) * ‖y‖
        = 4 * M * (‖y‖ / (1 + ‖y‖ ^ 2) ^ 3) := by ring
      _ ≤ 4 * M * 1 := mul_le_mul_of_nonneg_left ((div_le_one (pow_pos (h1pos y) 3)).mpr hy_le)
          (by positivity)
      _ = 4 * M := mul_one _
  have hc₂_bnd : ∀ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fderiv ℝ cNext) y‖ ≤ 28 * M := by
    intro y
    let g₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ -4 * M * ((1 + ‖z‖ ^ 2) ^ 3)⁻¹
    let inL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      ContinuousLinearMap.id ℝ _ ∘L (innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] _)
    have hinL_eq : ∀ z : EuclideanSpace ℝ (Fin 3), inL z = innerSL ℝ z := fun _ ↦ rfl
    have heq_fderiv : fderiv ℝ cNext = fun z ↦ g₁ z • inL z := funext fun z ↦ by
      rw [hfderiv_c z, hinL_eq z]; rfl
    have hp : 1 + ‖y‖ ^ 2 ≠ 0 := (h1pos y).ne'
    have hg₁ : HasFDerivAt g₁ ((24 * M / (1 + ‖y‖ ^ 2) ^ 4) • innerSL ℝ y) y := by
      have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖z‖ ^ 2) ^ 3) _ y :=
        ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add (1 : ℝ)).pow 3
      have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ((1 + ‖z‖ ^ 2) ^ 3)⁻¹) _ y :=
        (hasDerivAt_inv (pow_ne_zero 3 hp)).comp_hasFDerivAt y hpow
      refine (hinv.const_mul (-4 * M)).congr_fderiv (by
        ext v
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          Nat.reduceSub]
        field_simp [hp]; ring)
    have hg₂ : HasFDerivAt inL inL y := inL.hasFDerivAt
    have hsm := hg₁.smul hg₂
    have hfd2 : fderiv ℝ (fderiv ℝ cNext) y =
        ((24 * M / (1 + ‖y‖ ^ 2) ^ 4) • innerSL ℝ y).smulRight (innerSL ℝ y) +
          g₁ y • inL := by
      rw [heq_fderiv]
      exact hsm.fderiv.trans (add_comm _ _)
    rw [hfd2]
    refine (norm_add_le _ _).trans ?_
    have hnorm_in1 : ‖innerSL ℝ y‖ = ‖y‖ := innerSL_apply_norm ℝ y
    have hnorm_in2 : ‖inL‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, hinL_eq v, innerSL_apply_norm ℝ v]
    have hterm1 : ‖((24 * M / (1 + ‖y‖ ^ 2) ^ 4) • innerSL ℝ y).smulRight (innerSL ℝ y)‖ ≤
        24 * M := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        hnorm_in1]
      have hy2_le : ‖y‖ ^ 2 ≤ (1 + ‖y‖ ^ 2) ^ 4 := by
        have hp1 : 1 ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
        exact (by linarith : ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2).trans (le_self_pow₀ hp1 (by norm_num))
      calc (24 * M / (1 + ‖y‖ ^ 2) ^ 4) * ‖y‖ * ‖y‖
          = 24 * M * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ^ 4) := by ring
        _ ≤ 24 * M * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (pow_pos (h1pos y) 4)).mpr hy2_le) (by positivity)
        _ = 24 * M := mul_one _
    have hterm2 : ‖g₁ y • inL‖ ≤ 4 * M := by
      rw [norm_smul, show g₁ y = -(4 * M / (1 + ‖y‖ ^ 2) ^ 3) by dsimp [g₁]; ring, norm_neg,
        Real.norm_of_nonneg (by positivity)]
      have hge1 : (1 : ℝ) ≤ (1 + ‖y‖ ^ 2) ^ 3 := one_le_pow₀ (by linarith [sq_nonneg ‖y‖])
      calc (4 * M / (1 + ‖y‖ ^ 2) ^ 3) * ‖inL‖
          ≤ (4 * M / 1) * 1 := mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one
              hge1) hnorm_in2 (norm_nonneg _) (by positivity)
        _ = 4 * M := by ring
    linarith [hterm1, hterm2]
  have hρ_int : Integrable ρ volume := by
    have hcont : Continuous ρ := by
      dsimp only [ρ]
      exact (continuous_const.mul (((continuous_const.mul ((continuous_const.add
        (continuous_norm.pow 2)).pow 2)).add continuous_const).sub
        (continuous_const.mul (continuous_norm.pow 2)))).div
        ((continuous_const.add (continuous_norm.pow 2)).pow 4) fun x ↦
        pow_ne_zero 4 (h1pos x).ne'
    have hcomp_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator ρ x) volume := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    have htail_int : IntegrableOn ρ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ volume := by
      have hdom := ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin 3)) (mu := volume) (R := 1) zero_lt_one).mpr
        (by rw [finrank_euclideanSpace_fin]; norm_num : (-4 : ℝ) <
          -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))).const_mul (M * (β2 + 12))
      refine hdom.mono' (hcont.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
      have hx1 : 1 ≤ ‖x‖ := by
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
      rw [Real.norm_of_nonneg (hρ_pos x).le]
      have hnum_le : M * (β2 * (1 + ‖x‖ ^ 2) ^ 2 + 12 - 12 * ‖x‖ ^ 2) ≤
          M * (β2 + 12) * (1 + ‖x‖ ^ 2) ^ 2 := by
        have h12 : (12 : ℝ) ≤ 12 * (1 + ‖x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
        have h8 : 0 ≤ 12 * ‖x‖ ^ 2 := by positivity
        nlinarith
      have hdiv1 : ρ x ≤ M * (β2 + 12) / (1 + ‖x‖ ^ 2) ^ 2 := by
        have hdiv := div_le_div_of_nonneg_right hnum_le (pow_pos (h1pos x) 4).le
        refine hdiv.trans_eq ?_
        have hp : 1 + ‖x‖ ^ 2 ≠ 0 := (h1pos x).ne'
        field_simp [hp]
      have hpow_le : ‖x‖ ^ 4 ≤ (1 + ‖x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      calc ρ x ≤ M * (β2 + 12) / (1 + ‖x‖ ^ 2) ^ 2 := hdiv1
        _ ≤ M * (β2 + 12) / ‖x‖ ^ 4 := div_le_div_of_nonneg_left (by positivity)
            (pow_pos (by linarith) 4) hpow_le
        _ = M * (β2 + 12) * ‖x‖ ^ (-4 : ℝ) := by
            rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg x),
              Real.rpow_natCast, div_eq_mul_inv]
    have htail_ind : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ.indicator ρ x) volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet.compl).mpr htail_int
    refine (hcomp_int.add htail_ind).congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
    · simp [hx]
    · simp [hx]
  have hρ_pos_int : 0 < ∫ x : EuclideanSpace ℝ (Fin 3), ρ x := by
    have hcont : Continuous ρ := by
      dsimp only [ρ]
      exact (continuous_const.mul (((continuous_const.mul ((continuous_const.add
        (continuous_norm.pow 2)).pow 2)).add continuous_const).sub
        (continuous_const.mul (continuous_norm.pow 2)))).div
        ((continuous_const.add (continuous_norm.pow 2)).pow 4) fun x ↦
        pow_ne_zero 4 (h1pos x).ne'
    exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont hρ_int
      (fun x ↦ (hρ_pos x).le) (hρ_pos 0).ne'
  refine ⟨fun _ ↦ le_rfl, hρ_pos, fun x ↦ div_pos hM (pow_pos (h1pos x) 2),
    ⟨hρ_int, hρ_pos_int⟩, hc_cd, ⟨M, 4 * M, 28 * M, hc₀_bnd, hc₁_bnd, hc₂_bnd⟩, hEuler,
    eq_sipfConcentrationStepExact_of_isImplicitEulerConcStep hdt.ne' hβ_pos hc_cd
      hc₀_bnd hc₁_bnd hc₂_bnd hEuler⟩

private lemma integrable_cexp_neg_inner_mul {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f) (ω : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ)) := by
  have hchar : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg).mul
        continuous_const)
  refine hf.norm.mono' (hchar.aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  have hexp : -(⟪x, ω⟫_ℝ : ℂ) * Complex.I = ((-⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- Angular Fourier transform of `sipfConcentrationStepExact`, yielding the exact two-multiplier
spectral update rule for $\varepsilon > 0$ and $\delta t > 0$. -/
theorem integral_cexp_neg_inner_mul_sipfConcentrationStepExact {ε dt : ℝ} (hε : 0 < ε)
    (hdt : 0 < dt) (k : ℝ) {cPrev ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : Integrable cPrev) (hρ : Integrable ρ) (ω : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
          (sipfConcentrationStepExact ε dt k cPrev ρ x : ℂ) =
      ((1 + (‖ω‖ ^ 2 + k ^ 2) * (dt / ε) : ℝ)⁻¹ : ℂ) *
        (∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (cPrev x : ℂ)) +
      ((‖ω‖ ^ 2 + k ^ 2 + ε / dt : ℝ)⁻¹ : ℂ) *
        (∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (ρ x : ℂ)) := by
  have hβ : 0 < k ^ 2 + ε / dt := add_pos_of_nonneg_of_pos (sq_nonneg k) (div_pos hε hdt)
  have hg : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (ε / dt) * cPrev y + ρ y) :=
    (hc.const_mul (ε / dt)).add hρ
  rw [sipfConcentrationStepExact_def,
    integral_cexp_neg_inner_mul_yukawaConv (sipfBeta_pos hβ) hg ω, sipfBeta_sq hβ.le]
  have hsplit : (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (((ε / dt) * cPrev x + ρ x : ℝ) : ℂ)) =
      ((ε / dt : ℝ) : ℂ) * (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (cPrev x : ℂ)) +
      ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (ρ x : ℂ) := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (((ε / dt) * cPrev x + ρ x : ℝ) : ℂ)) =
        fun x ↦ ((ε / dt : ℝ) : ℂ) *
            (Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (cPrev x : ℂ)) +
          Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (ρ x : ℂ) := by
      ext x; push_cast; ring
    rw [hcongr, integral_add ((integrable_cexp_neg_inner_mul hc ω).const_mul _)
      (integrable_cexp_neg_inner_mul hρ ω), integral_const_mul]
  rw [hsplit, mul_add, ← mul_assoc, add_assoc]
  congr 2
  have hden1 : ‖ω‖ ^ 2 + (k ^ 2 + ε / dt) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖ω‖) hβ).ne'
  have hden2 : 1 + (‖ω‖ ^ 2 + k ^ 2) * (dt / ε) ≠ 0 := by
    have hnn : 0 ≤ (‖ω‖ ^ 2 + k ^ 2) * (dt / ε) :=
      mul_nonneg (add_nonneg (sq_nonneg ‖ω‖) (sq_nonneg k)) (div_pos hdt hε).le
    linarith
  have hreal : (‖ω‖ ^ 2 + (k ^ 2 + ε / dt))⁻¹ * (ε / dt) =
      (1 + (‖ω‖ ^ 2 + k ^ 2) * (dt / ε))⁻¹ := by
    field_simp [hε.ne', hdt.ne', hden1, hden2]; ring
  exact_mod_cast hreal

/-! ### Discrete Fourier Modes, Spectral Update, Vanishing-ε Limits, and Errata -/

/-- Three-dimensional integer frequency box
$\{-\lfloor H/2 \rfloor, \dots, \lfloor H/2 \rfloor\}^3$ in $\mathbb{Z}^3$. -/
def sipfFreqSet (H : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-((H / 2 : ℕ) : ℤ)) ((H / 2 : ℕ) : ℤ)

/-- Defining formula for `sipfFreqSet`. -/
theorem sipfFreqSet_def (H : ℕ) :
    sipfFreqSet H =
      Fintype.piFinset fun _ ↦ Finset.Icc (-((H / 2 : ℕ) : ℤ)) ((H / 2 : ℕ) : ℤ) := by
  rw [sipfFreqSet]

/-- Coordinatewise membership characterization of `sipfFreqSet`. -/
@[simp, grind =]
theorem mem_sipfFreqSet_iff (H : ℕ) (j : Fin 3 → ℤ) :
    j ∈ sipfFreqSet H ↔ ∀ a : Fin 3, -((H / 2 : ℕ) : ℤ) ≤ j a ∧ j a ≤ ((H / 2 : ℕ) : ℤ) := by
  rw [sipfFreqSet_def, Fintype.mem_piFinset]; simp

/-- Equivalence between `j ∈ sipfFreqSet H` and $|j_a| \le H / 2$ for every coordinate $a$. -/
theorem mem_sipfFreqSet_iff_abs_le (H : ℕ) (j : Fin 3 → ℤ) :
    j ∈ sipfFreqSet H ↔ ∀ a : Fin 3, |(j a : ℝ)| ≤ (H : ℝ) / 2 := by
  rw [mem_sipfFreqSet_iff]
  refine forall_congr' fun a ↦ ?_
  rw [abs_le]
  have h1 : (-((H / 2 : ℕ) : ℤ) ≤ j a ∧ j a ≤ ((H / 2 : ℕ) : ℤ)) ↔
      (-(H : ℤ) ≤ 2 * j a ∧ 2 * j a ≤ (H : ℤ)) := by omega
  have h2 : (-(H : ℤ) ≤ 2 * j a ∧ 2 * j a ≤ (H : ℤ)) ↔
      (-(H : ℝ) ≤ 2 * (j a : ℝ) ∧ 2 * (j a : ℝ) ≤ (H : ℝ)) := by norm_cast
  rw [h1, h2]
  constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Exact cardinality $(2 \lfloor H/2 \rfloor + 1)^3$ of `sipfFreqSet H`. -/
@[simp]
theorem card_sipfFreqSet (H : ℕ) :
    (sipfFreqSet H).card = (2 * (H / 2) + 1) ^ 3 := by
  rw [sipfFreqSet_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  congr 1; omega

/-- Angular wavevector $\omega_j = \frac{2 \pi}{L} (j_0, j_1, j_2) \in \mathbb{R}^3$ on
$[-L/2, L/2]^3$. -/
def sipfFreqVec (L : ℝ) (j : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  (2 * Real.pi / L) • (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun a ↦ (j a : ℝ))

/-- Defining formula for `sipfFreqVec`. -/
theorem sipfFreqVec_def (L : ℝ) (j : Fin 3 → ℤ) :
    sipfFreqVec L j =
      (2 * Real.pi / L) • (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun a ↦ (j a : ℝ)) := by
  rw [sipfFreqVec]

/-- Coordinate evaluation of `sipfFreqVec`. -/
@[simp, grind =]
theorem sipfFreqVec_apply (L : ℝ) (j : Fin 3 → ℤ) (a : Fin 3) :
    sipfFreqVec L j a = (2 * Real.pi / L) * (j a : ℝ) := by
  rw [sipfFreqVec]; rfl

/-- Squared Euclidean norm $\|\omega_j\|^2 = \sum_{a=0}^2 4 \pi^2 j_a^2 / L^2$. -/
theorem norm_sipfFreqVec_sq (L : ℝ) (j : Fin 3 → ℤ) :
    ‖sipfFreqVec L j‖ ^ 2 = ∑ a : Fin 3, 4 * Real.pi ^ 2 * (j a : ℝ) ^ 2 / L ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sipfFreqVec_apply]; ring

/-- Euclidean inner product $\langle x, \omega_j \rangle = \sum_{a=0}^2 2 \pi j_a x_a / L$. -/
theorem inner_sipfFreqVec (L : ℝ) (j : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, sipfFreqVec L j⟫_ℝ = ∑ a : Fin 3, 2 * Real.pi * (j a : ℝ) * x a / L := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    sipfFreqVec_apply]; ring

/-- Spectral history multiplier $(1 + (\|\omega\|^2 + k^2) (\delta t / \varepsilon))^{-1}$. -/
def sipfHistoryMultiplier (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + (‖ω‖ ^ 2 + k ^ 2) * (dt / ε))⁻¹

/-- Defining formula for `sipfHistoryMultiplier`. -/
@[simp, grind =]
theorem sipfHistoryMultiplier_def (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    sipfHistoryMultiplier ε dt k ω = (1 + (‖ω‖ ^ 2 + k ^ 2) * (dt / ε))⁻¹ := by
  rw [sipfHistoryMultiplier]

/-- Algebraic identity equating `sipfHistoryMultiplier` with
$\frac{\varepsilon}{\delta t (\|\omega\|^2 + k^2 + \varepsilon / \delta t)}$. -/
theorem sipfHistoryMultiplier_eq_div {ε dt : ℝ} (hε : ε ≠ 0) (hdt : dt ≠ 0) (k : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    sipfHistoryMultiplier ε dt k ω = ε / (dt * (‖ω‖ ^ 2 + k ^ 2 + ε / dt)) := by
  rw [sipfHistoryMultiplier_def]
  have hEq : dt * (‖ω‖ ^ 2 + k ^ 2 + ε / dt) = ε * (1 + (‖ω‖ ^ 2 + k ^ 2) * (dt / ε)) := by
    field_simp [hε, hdt]; ring
  rw [hEq, div_mul_eq_div_div, div_self hε, one_div]

/-- Spectral source multiplier $(\|\omega\|^2 + k^2 + \varepsilon / \delta t)^{-1}$. -/
def sipfSourceMultiplier (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (‖ω‖ ^ 2 + k ^ 2 + ε / dt)⁻¹

/-- Defining formula for `sipfSourceMultiplier`. -/
@[simp, grind =]
theorem sipfSourceMultiplier_def (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    sipfSourceMultiplier ε dt k ω = (‖ω‖ ^ 2 + k ^ 2 + ε / dt)⁻¹ := by
  rw [sipfSourceMultiplier]

/-- Empirical Fourier transform $\hat{\rho}(\omega) = \frac{M}{P} \sum_{p=1}^P e^{-i \langle X^p,
\omega \rangle}$ of a $P$-particle configuration of total mass $M$. -/
def sipfEmpiricalFourier (M : ℝ) {P : ℕ} (X : Fin P → EuclideanSpace ℝ (Fin 3))
    (ω : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((M / (P : ℝ) : ℝ) : ℂ) * ∑ p : Fin P, Complex.exp (-(⟪X p, ω⟫_ℝ : ℂ) * Complex.I)

/-- Defining formula for `sipfEmpiricalFourier`. -/
@[simp, grind =]
theorem sipfEmpiricalFourier_def (M : ℝ) {P : ℕ} (X : Fin P → EuclideanSpace ℝ (Fin 3))
    (ω : EuclideanSpace ℝ (Fin 3)) :
    sipfEmpiricalFourier M X ω =
      ((M / (P : ℝ) : ℝ) : ℂ) * ∑ p : Fin P, Complex.exp (-(⟪X p, ω⟫_ℝ : ℂ) * Complex.I) := by
  rw [sipfEmpiricalFourier]

/-- One-step spectral concentration update $\hat{c}_n(\omega) = A_c(\omega) \hat{c}_{n-1}(\omega)
+ B_c(\omega) \hat{\rho}_n(\omega)$ at wavevector $\omega$. -/
def sipfConcentrationStepFourier (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3))
    (cHatPrev ρHat : ℂ) : ℂ :=
  (sipfHistoryMultiplier ε dt k ω : ℂ) * cHatPrev +
    (sipfSourceMultiplier ε dt k ω : ℂ) * ρHat

/-- Defining formula for `sipfConcentrationStepFourier`. -/
@[simp, grind =]
theorem sipfConcentrationStepFourier_def (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3))
    (cHatPrev ρHat : ℂ) :
    sipfConcentrationStepFourier ε dt k ω cHatPrev ρHat =
      (sipfHistoryMultiplier ε dt k ω : ℂ) * cHatPrev +
        (sipfSourceMultiplier ε dt k ω : ℂ) * ρHat := by
  rw [sipfConcentrationStepFourier]

/-- Truncated 3D Fourier series
$\sum_{j \in \mathcal{H}} \alpha_j e^{i \langle x, \omega_j \rangle}$ on $[-L/2, L/2]^3$. -/
def sipfFourierSeries (L : ℝ) (H : ℕ) (α : (Fin 3 → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ j ∈ sipfFreqSet H, α j * Complex.exp ((⟪x, sipfFreqVec L j⟫_ℝ : ℂ) * Complex.I)

/-- Unapplied definition of `sipfFourierSeries`. -/
theorem sipfFourierSeries_def (L : ℝ) (H : ℕ) (α : (Fin 3 → ℤ) → ℂ) :
    sipfFourierSeries L H α = fun x ↦
      ∑ j ∈ sipfFreqSet H, α j * Complex.exp ((⟪x, sipfFreqVec L j⟫_ℝ : ℂ) * Complex.I) := by
  funext x; rw [sipfFourierSeries]

/-- Pointwise evaluation of `sipfFourierSeries`. -/
@[simp, grind =]
theorem sipfFourierSeries_apply (L : ℝ) (H : ℕ) (α : (Fin 3 → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sipfFourierSeries L H α x =
      ∑ j ∈ sipfFreqSet H, α j * Complex.exp ((⟪x, sipfFreqVec L j⟫_ℝ : ℂ) * Complex.I) := by
  rw [sipfFourierSeries]

/-- Evaluating `sipfFourierSeries` at $x - s$ equals modifying each coefficient $\alpha_j$ by the
phase factor $e^{-i \langle s, \omega_j \rangle}$. -/
theorem sipfFourierSeries_sub_eq (L : ℝ) (H : ℕ) (α : (Fin 3 → ℤ) → ℂ)
    (x s : EuclideanSpace ℝ (Fin 3)) :
    sipfFourierSeries L H α (x - s) =
      sipfFourierSeries L H
        (fun j ↦ α j * Complex.exp (-(⟪s, sipfFreqVec L j⟫_ℝ : ℂ) * Complex.I)) x := by
  simp only [sipfFourierSeries_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sub_left, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  ring_nf
  rw [← Complex.exp_neg]

/-- In the vanishing-relaxation limit $\varepsilon \to 0^+$, `sipfHistoryMultiplier` converges to
$0$ for every $\delta t > 0$, $k > 0$, and $\omega \in \mathbb{R}^3$. -/
theorem tendsto_sipfHistoryMultiplier_eps_zero {dt k : ℝ} (hdt : 0 < dt) (hk : 0 < k)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun ε ↦ sipfHistoryMultiplier ε dt k ω) (𝓝[>] 0) (𝓝 0) := by
  have hωk : 0 < ‖ω‖ ^ 2 + k ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg ‖ω‖) (sq_pos_of_pos hk)
  have hdiv : Tendsto (fun ε : ℝ ↦ dt * ε⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hdt tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun ε : ℝ ↦ (‖ω‖ ^ 2 + k ^ 2) * (dt / ε)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hωk hdiv
  have hinv : Tendsto (fun ε : ℝ ↦ (1 + (‖ω‖ ^ 2 + k ^ 2) * (dt / ε))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hmul)
  simpa [sipfHistoryMultiplier_def] using hinv

/-- In the vanishing-relaxation limit $\varepsilon \to 0^+$, `sipfSourceMultiplier` converges to
the elliptic Yukawa multiplier $(\|\omega\|^2 + k^2)^{-1}$ for $\delta t > 0$ and $k > 0$. -/
theorem tendsto_sipfSourceMultiplier_eps_zero {dt k : ℝ} (hdt : 0 < dt) (hk : 0 < k)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun ε ↦ sipfSourceMultiplier ε dt k ω) (𝓝[>] 0) (𝓝 ((‖ω‖ ^ 2 + k ^ 2)⁻¹)) := by
  have hωk : ‖ω‖ ^ 2 + k ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖ω‖) (sq_pos_of_pos hk)).ne'
  have hcont : ContinuousAt (fun ε : ℝ ↦ (‖ω‖ ^ 2 + k ^ 2 + ε / dt)⁻¹) 0 := by
    refine ContinuousAt.inv₀ ?_ (by simpa [zero_div] using hωk)
    fun_prop (disch := exact hdt.ne')
  have h0 : Tendsto (fun ε : ℝ ↦ (‖ω‖ ^ 2 + k ^ 2 + ε / dt)⁻¹) (𝓝 0)
      (𝓝 ((‖ω‖ ^ 2 + k ^ 2)⁻¹)) := by simpa [zero_div] using hcont.tendsto
  simpa [sipfSourceMultiplier_def] using h0.mono_left nhdsWithin_le_nhds

/-- In the vanishing-relaxation limit $\varepsilon \to 0^+$, `sipfConcentrationStepFourier`
converges to the stationary elliptic relation $(\|\omega\|^2 + k^2)^{-1} \hat{\rho}(\omega)$. -/
theorem tendsto_sipfConcentrationStepFourier_eps_zero {dt k : ℝ} (hdt : 0 < dt) (hk : 0 < k)
    (ω : EuclideanSpace ℝ (Fin 3)) (cHatPrev ρHat : ℂ) :
    Tendsto (fun ε ↦ sipfConcentrationStepFourier ε dt k ω cHatPrev ρHat) (𝓝[>] 0)
      (𝓝 (((‖ω‖ ^ 2 + k ^ 2 : ℝ)⁻¹ : ℂ) * ρHat)) := by
  have h1 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sipfHistoryMultiplier_eps_zero hdt hk ω)).mul_const cHatPrev)
  have h2 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sipfSourceMultiplier_eps_zero hdt hk ω)).mul_const ρHat)
  simpa [sipfConcentrationStepFourier_def] using h1.add h2

/-- In the vanishing-relaxation limit $\varepsilon \to 0^+$, `sipfGreen3D ε dt k x` converges to
`-yukawaKernel k x` for $k > 0$, $\delta t > 0$, and $x \neq 0$. -/
theorem tendsto_sipfGreen3D_eps_zero {dt k : ℝ} (hk : 0 < k) (hdt : 0 < dt)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Tendsto (fun ε ↦ sipfGreen3D ε dt k x) (𝓝[>] 0) (𝓝 (-yukawaKernel k x)) := by
  have hβ0 : Tendsto (fun ε : ℝ ↦ sipfBeta k ε dt) (𝓝[>] 0) (𝓝 k) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.sqrt (k ^ 2 + ε / dt)) := by fun_prop
    have h0 : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (k ^ 2 + ε / dt)) 0 := hc.continuousAt
    have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt (k ^ 2 + ε / dt)) (𝓝 0) (𝓝 k) := by
      simpa [zero_div, Real.sqrt_sq hk.le] using h0.tendsto
    simpa [sipfBeta_def] using hlim.mono_left nhdsWithin_le_nhds
  have hexp : Tendsto
      (fun ε : ℝ ↦ -Real.exp (-sipfBeta k ε dt * ‖x‖) / (4 * Real.pi * ‖x‖))
      (𝓝[>] 0) (𝓝 (-Real.exp (-k * ‖x‖) / (4 * Real.pi * ‖x‖))) :=
    (((Real.continuous_exp.continuousAt.tendsto.comp
      ((hβ0.neg).mul_const ‖x‖)).neg).div_const (4 * Real.pi * ‖x‖))
  rw [yukawaKernel_three hk hx, ← neg_div]
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (sipfGreen3D_apply (add_pos (sq_pos_of_pos hk) (div_pos hε hdt)) hx).symm

/-- Erratum counterexample for the nonnegative-integer frequency set typo: for any $L > 0$, no
finite trigonometric sum over $j \in \mathbb{N}$ can represent $\cos(2\pi x / L)$. -/
theorem sipfFreqSet_nat_misses_cosine {L : ℝ} (hL : 0 < L) (S : Finset ℕ) (c : ℕ → ℂ) :
    (fun x : ℝ ↦ ∑ j ∈ S, c j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * x / L)) ≠
      fun x : ℝ ↦ (Real.cos (2 * Real.pi * x / L) : ℂ) := by
  intro hEq
  let : Fact (0 < L) := ⟨hL⟩
  let fNat : AddCircle L → ℂ := fun z ↦ ∑ j ∈ S, c j * fourier (j : ℤ) z
  let fCos : AddCircle L → ℂ := fun z ↦
    (1 / 2 : ℂ) * fourier (1 : ℤ) z + (1 / 2 : ℂ) * fourier (-1 : ℤ) z
  have hf_eq : fNat = fCos := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hLhs : fNat (x : AddCircle L) =
        ∑ j ∈ S, c j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * x / L) := by
      simp only [fNat, fourier_coe_apply, Int.cast_natCast]
    have hRhs : fCos (x : AddCircle L) = (Real.cos (2 * Real.pi * x / L) : ℂ) := by
      simp only [fCos, fourier_coe_apply, Int.cast_one, Int.cast_neg]
      rw [Complex.ofReal_cos, Complex.cos]
      have ha1 : 2 * ↑Real.pi * Complex.I * 1 * ↑x / ↑L =
          ((2 * Real.pi * x / L : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have ha2 : 2 * ↑Real.pi * Complex.I * (-1) * ↑x / ↑L =
          -((2 * Real.pi * x / L : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha1, ha2]; ring
    rw [hLhs, congr_fun hEq x, hRhs]
  have hCoeffNat : fourierCoeff fNat (-1) = 0 := by
    have hint : ∀ j ∈ S, Integrable (fun z : AddCircle L ↦ c j * fourier (j : ℤ) z)
        AddCircle.haarAddCircle := fun j _ ↦
      (continuous_const.mul (fourier (j : ℤ)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum := congr_fun (fourierCoeff.sum S
      (fun j (z : AddCircle L) ↦ c j * fourier (j : ℤ) z) hint) (-1)
    have hfNat_sum : fNat = ∑ j ∈ S, fun z : AddCircle L ↦ c j * fourier (j : ℤ) z := by
      ext z; simp [fNat]
    rw [hfNat_sum, hsum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_eq_of_ne (by omega), mul_zero]
  have hCoeffCos : fourierCoeff fCos (-1) = (1 / 2 : ℂ) := by
    have hi1 : Integrable (fun z : AddCircle L ↦ (1 / 2 : ℂ) * fourier (1 : ℤ) z)
        AddCircle.haarAddCircle :=
      (continuous_const.mul (fourier (1 : ℤ)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun z : AddCircle L ↦ (1 / 2 : ℂ) * fourier (-1 : ℤ) z)
        AddCircle.haarAddCircle :=
      (continuous_const.mul (fourier (-1 : ℤ)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hadd := congr_fun (fourierCoeff.add hi1 hi2) (-1)
    have hfCos_add : fCos = (fun z : AddCircle L ↦ (1 / 2 : ℂ) * fourier (1 : ℤ) z) +
        fun z : AddCircle L ↦ (1 / 2 : ℂ) * fourier (-1 : ℤ) z := rfl
    rw [hfCos_add, hadd, Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul,
      fourierCoeff_fourier, fourierCoeff_fourier, Pi.single_eq_of_ne (by omega),
      Pi.single_eq_same]; ring
  rw [hf_eq] at hCoeffNat
  have hcontra : (0 : ℂ) = 1 / 2 := hCoeffNat.symm.trans hCoeffCos
  norm_num at hcontra

/-- Erratum counterexample for the sign discrepancy in the concentration pseudocode: when
$c_{n-1} = 0$, $P \ge 1$, $M > 0$, and $k^2 + \varepsilon / \delta t > 0$, the exact spectral
update at $\omega = 0$ equals $+M / (k^2 + \varepsilon / \delta t) > 0$, whereas subtracting
$F_{0,0,0}$ yields $-M / (k^2 + \varepsilon / \delta t) < 0$. -/
theorem alg1_sign_discrepancy {ε dt k M : ℝ} {P : ℕ} (hP : 0 < P) (hM : 0 < M)
    (hβ : 0 < k ^ 2 + ε / dt) (X : Fin P → EuclideanSpace ℝ (Fin 3)) :
    sipfConcentrationStepFourier ε dt k 0 0 (sipfEmpiricalFourier M X 0) =
        ((M / (k ^ 2 + ε / dt) : ℝ) : ℂ) ∧
      (0 : ℝ) - ((∑ _p : Fin P, (1 : ℝ)) * ((-1 : ℝ) ^ (0 : ℕ) / (0 + (k ^ 2 + ε / dt))) *
          (M / (P : ℝ))) = -(M / (k ^ 2 + ε / dt)) ∧
      0 < M / (k ^ 2 + ε / dt) ∧
      sipfConcentrationStepFourier ε dt k 0 0 (sipfEmpiricalFourier M X 0) ≠
        (((0 : ℝ) - ((∑ _p : Fin P, (1 : ℝ)) * ((-1 : ℝ) ^ (0 : ℕ) / (0 + (k ^ 2 + ε / dt))) *
          (M / (P : ℝ))) : ℝ) : ℂ) := by
  have hPr : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hPc : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hEmp : sipfEmpiricalFourier M X 0 = (M : ℂ) := by
    rw [sipfEmpiricalFourier_def]
    simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; field_simp [hPc]
  have hStep : sipfConcentrationStepFourier ε dt k 0 0 (sipfEmpiricalFourier M X 0) =
      ((M / (k ^ 2 + ε / dt) : ℝ) : ℂ) := by
    rw [sipfConcentrationStepFourier_def, hEmp, mul_zero, zero_add, sipfSourceMultiplier_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    push_cast; ring
  have hSub : (0 : ℝ) - ((∑ _p : Fin P, (1 : ℝ)) *
        ((-1 : ℝ) ^ (0 : ℕ) / (0 + (k ^ 2 + ε / dt))) * (M / (P : ℝ))) =
      -(M / (k ^ 2 + ε / dt)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      pow_zero, zero_add]
    field_simp [hPr, hβ.ne']; ring
  have hPos : 0 < M / (k ^ 2 + ε / dt) := div_pos hM hβ
  refine ⟨hStep, hSub, hPos, ?_⟩
  rw [hStep, hSub]
  intro hEq
  have hEqR : M / (k ^ 2 + ε / dt) = -(M / (k ^ 2 + ε / dt)) := Complex.ofReal_injective hEq
  linarith

/-! ### Collocation Quadrature Grid and Singularity-Avoiding Spatial Shift -/

/-- Standard collocation grid point $x_{j,m,l} = \frac{L}{H} (j, m, l) \in \mathbb{R}^3$. -/
def sipfGridPoint (L : ℝ) (H : ℕ) (k : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  (L / (H : ℝ)) • (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun a ↦ (k a : ℝ))

/-- Defining formula for `sipfGridPoint`. -/
theorem sipfGridPoint_def (L : ℝ) (H : ℕ) (k : Fin 3 → ℤ) :
    sipfGridPoint L H k =
      (L / (H : ℝ)) • (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun a ↦ (k a : ℝ)) := by
  rw [sipfGridPoint]

/-- Coordinate evaluation of `sipfGridPoint`. -/
@[simp, grind =]
theorem sipfGridPoint_apply (L : ℝ) (H : ℕ) (k : Fin 3 → ℤ) (a : Fin 3) :
    sipfGridPoint L H k a = (L / (H : ℝ)) * (k a : ℝ) := by
  rw [sipfGridPoint]; rfl

/-- Collocation index cube $\{-\lfloor H/2 \rfloor, \dots, \lfloor H/2 \rfloor - 1\}^3$ in
$\mathbb{Z}^3$. -/
def sipfGridIndices (H : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (-((H / 2 : ℕ) : ℤ)) ((H / 2 : ℕ) : ℤ)

/-- Defining formula for `sipfGridIndices`. -/
theorem sipfGridIndices_def (H : ℕ) :
    sipfGridIndices H =
      Fintype.piFinset fun _ ↦ Finset.Ico (-((H / 2 : ℕ) : ℤ)) ((H / 2 : ℕ) : ℤ) := by
  rw [sipfGridIndices]

/-- Coordinatewise membership characterization of `sipfGridIndices`. -/
@[simp, grind =]
theorem mem_sipfGridIndices_iff (H : ℕ) (k : Fin 3 → ℤ) :
    k ∈ sipfGridIndices H ↔ ∀ a : Fin 3, -((H / 2 : ℕ) : ℤ) ≤ k a ∧ k a < ((H / 2 : ℕ) : ℤ) := by
  rw [sipfGridIndices_def, Fintype.mem_piFinset]; simp

/-- Exact cardinality $(2 \lfloor H/2 \rfloor)^3$ of `sipfGridIndices H`. -/
@[simp]
theorem card_sipfGridIndices (H : ℕ) :
    (sipfGridIndices H).card = (2 * (H / 2)) ^ 3 := by
  rw [sipfGridIndices_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Ico]
  congr 1; omega

/-- For even resolution $H$, `sipfGridIndices H` has cardinality $H^3$. -/
theorem card_sipfGridIndices_of_even {H : ℕ} (hH : Even H) :
    (sipfGridIndices H).card = H ^ 3 := by
  rw [card_sipfGridIndices, Nat.two_mul_div_two_of_even hH]

/-- Sub-cell spatial shift $\bar{X}_a = \frac{L}{2 H} + \lfloor \frac{X_a}{L / H} \rfloor
\frac{L}{H} - X_a$ placing $X + \bar{X}$ at a cell center strictly away from all grid points. -/
def sipfSpatialShift (L : ℝ) (H : ℕ) (X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
    L / (2 * (H : ℝ)) + (⌊X a / (L / (H : ℝ))⌋ : ℝ) * (L / (H : ℝ)) - X a

/-- Defining formula for `sipfSpatialShift`. -/
theorem sipfSpatialShift_def (L : ℝ) (H : ℕ) (X : EuclideanSpace ℝ (Fin 3)) :
    sipfSpatialShift L H X =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
        L / (2 * (H : ℝ)) + (⌊X a / (L / (H : ℝ))⌋ : ℝ) * (L / (H : ℝ)) - X a := by
  rw [sipfSpatialShift]

/-- Coordinate evaluation of `sipfSpatialShift`. -/
@[simp, grind =]
theorem sipfSpatialShift_apply (L : ℝ) (H : ℕ) (X : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    sipfSpatialShift L H X a =
      L / (2 * (H : ℝ)) + (⌊X a / (L / (H : ℝ))⌋ : ℝ) * (L / (H : ℝ)) - X a := by
  rw [sipfSpatialShift]; rfl

/-- Each coordinate of `sipfSpatialShift L H X` has magnitude at most $L / (2 H)$. -/
theorem abs_sipfSpatialShift_apply_le {L : ℝ} {H : ℕ} (hL : 0 < L) (hH : 0 < H)
    (X : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    |sipfSpatialShift L H X a| ≤ L / (2 * (H : ℝ)) := by
  have hh : 0 < L / (H : ℝ) := div_pos hL (Nat.cast_pos.mpr hH)
  have hle : (⌊X a / (L / (H : ℝ))⌋ : ℝ) * (L / (H : ℝ)) ≤ X a :=
    (le_div_iff₀ hh).mp (Int.floor_le _)
  have hlt : X a < ((⌊X a / (L / (H : ℝ))⌋ : ℝ) + 1) * (L / (H : ℝ)) :=
    (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  rw [sipfSpatialShift_apply, abs_le, show L / (2 * (H : ℝ)) = (L / (H : ℝ)) / 2 by ring]
  constructor <;> linarith

/-- Every shifted particle-to-grid displacement $X + \bar{X} - x_k$ has Euclidean norm bounded
below by $\frac{\sqrt{3} L}{2 H}$ uniformly over all $X \in \mathbb{R}^3$ and $k \in \mathbb{Z}^3$.
-/
theorem norm_shifted_sub_gridPoint_ge {L : ℝ} {H : ℕ} (hL : 0 < L) (hH : 0 < H)
    (X : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℤ) :
    Real.sqrt 3 * L / (2 * (H : ℝ)) ≤
      ‖X + sipfSpatialShift L H X - sipfGridPoint L H k‖ := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hhalf : 0 < L / (2 * (H : ℝ)) := div_pos hL (mul_pos two_pos hHr)
  have hcoord : ∀ a : Fin 3,
      (L / (2 * (H : ℝ))) ^ 2 ≤
        ‖(X + sipfSpatialShift L H X - sipfGridPoint L H k) a‖ ^ 2 := fun a ↦ by
    let m : ℤ := ⌊X a / (L / (H : ℝ))⌋ - k a
    have hval : (X + sipfSpatialShift L H X - sipfGridPoint L H k) a =
        (L / (2 * (H : ℝ))) * ((2 * m + 1 : ℤ) : ℝ) := by
      simp only [PiLp.sub_apply, PiLp.add_apply, sipfSpatialShift_apply, sipfGridPoint_apply, m]
      push_cast; field_simp [hHr.ne']; ring
    have hm_abs : (1 : ℝ) ≤ |((2 * m + 1 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega : 2 * m + 1 ≠ 0)
    have habs : L / (2 * (H : ℝ)) ≤ |(X + sipfSpatialShift L H X - sipfGridPoint L H k) a| := by
      rw [hval, abs_mul, abs_of_pos hhalf]; nlinarith
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs ((X + sipfSpatialShift L H X - sipfGridPoint L H k) a)]
  have hsum : 3 * (L / (2 * (H : ℝ))) ^ 2 ≤
      ‖X + sipfSpatialShift L H X - sipfGridPoint L H k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      3 * (L / (2 * (H : ℝ))) ^ 2 = ∑ _a : Fin 3, (L / (2 * (H : ℝ))) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]
      _ ≤ ∑ a : Fin 3, ‖(X + sipfSpatialShift L H X - sipfGridPoint L H k) a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ hcoord a
  have hlhs_sq : (Real.sqrt 3 * L / (2 * (H : ℝ))) ^ 2 = 3 * (L / (2 * (H : ℝ))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  exact le_of_sq_le_sq (hlhs_sq ▸ hsum) (norm_nonneg _)

/-- The shifted collocation evaluation point $X + \bar{X} - x_k$ never vanishes for $L, H > 0$. -/
theorem shifted_sub_gridPoint_ne_zero {L : ℝ} {H : ℕ} (hL : 0 < L) (hH : 0 < H)
    (X : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℤ) :
    X + sipfSpatialShift L H X - sipfGridPoint L H k ≠ 0 := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hpos : 0 < Real.sqrt 3 * L / (2 * (H : ℝ)) := by positivity
  exact norm_pos_iff.mp (hpos.trans_le (norm_shifted_sub_gridPoint_ge hL hH X k))

/-- `sipfGreen3D` is Fréchet differentiable at every shifted collocation point whenever
$k^2 + \varepsilon / \delta t > 0$. -/
theorem differentiableAt_sipfGreen3D_shifted {L : ℝ} {H : ℕ} (hL : 0 < L) (hH : 0 < H)
    {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt) (X : EuclideanSpace ℝ (Fin 3)) (j : Fin 3 → ℤ) :
    DifferentiableAt ℝ (sipfGreen3D ε dt k)
      (X + sipfSpatialShift L H X - sipfGridPoint L H j) := by
  rw [sipfGreen3D_def]
  exact (hasFDerivAt_yukawaKernel_three (sipfBeta_pos hβ)
    (shifted_sub_gridPoint_ne_zero hL hH X j)).neg.differentiableAt

/-- Erratum counterexample for the inverted-step typo $H / (2 L) + \lceil X / (H / L) \rceil
(H / L) - X$: at $L = 4, H = 8, X = 0$, the grid index $(2, 2, 2)$ lies in `sipfGridIndices 8` and
the inverted shift lands on $x_{2,2,2} = (1, 1, 1)$, hitting the singularity $0$. -/
theorem alg2_spatialShift_typo_hits_grid {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt) :
    (fun _ : Fin 3 ↦ (2 : ℤ)) ∈ sipfGridIndices 8 ∧
      (0 : EuclideanSpace ℝ (Fin 3)) +
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun a ↦
            (8 : ℝ) / (2 * 4) +
              (⌈(0 : EuclideanSpace ℝ (Fin 3)) a / ((8 : ℝ) / 4)⌉ : ℝ) * ((8 : ℝ) / 4) -
              (0 : EuclideanSpace ℝ (Fin 3)) a) -
          sipfGridPoint 4 8 (fun _ ↦ 2) = 0 ∧
      ¬DifferentiableAt ℝ (sipfGreen3D ε dt k) 0 := by
  refine ⟨by rw [mem_sipfGridIndices_iff]; intro _; omega, ?_,
    not_differentiableAt_sipfGreen3D_zero hβ⟩
  ext a
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, WithLp.equiv_symm_apply,
    sipfGridPoint_apply, Int.cast_ofNat, Nat.cast_ofNat, zero_div, Int.ceil_zero, Int.cast_zero,
    zero_mul]
  norm_num

/-! ### Particle Euler-Maruyama and Operator-Split Updates -/

/-- Direct pairwise particle-particle chemotactic drift increment
$-\frac{\chi M \delta t}{P} \sum_{q \neq p} \nabla \mathcal{K}_{\varepsilon, \delta t}(X^p - X^q)$.
-/
def sipfDirectParticleDrift (ε dt k χ M : ℝ) {P : ℕ}
    (X : Fin P → EuclideanSpace ℝ (Fin 3)) (p : Fin P) : EuclideanSpace ℝ (Fin 3) :=
  -(χ * M * dt / (P : ℝ)) •
    ∑ q ∈ Finset.univ.erase p, ∇ (sipfGreen3D ε dt k) (X p - X q)

/-- Defining formula for `sipfDirectParticleDrift`. -/
@[simp, grind =]
theorem sipfDirectParticleDrift_def (ε dt k χ M : ℝ) {P : ℕ}
    (X : Fin P → EuclideanSpace ℝ (Fin 3)) (p : Fin P) :
    sipfDirectParticleDrift ε dt k χ M X p =
      -(χ * M * dt / (P : ℝ)) •
        ∑ q ∈ Finset.univ.erase p, ∇ (sipfGreen3D ε dt k) (X p - X q) := by
  rw [sipfDirectParticleDrift]

/-- Explicit closed-form evaluation of `sipfDirectParticleDrift` whenever particle `p` does not
coincide with any other particle `q ≠ p` and $k^2 + \varepsilon / \delta t > 0$. -/
theorem sipfDirectParticleDrift_eq_explicit {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt) (χ M : ℝ)
    {P : ℕ} {X : Fin P → EuclideanSpace ℝ (Fin 3)} {p : Fin P}
    (hne : ∀ q ∈ Finset.univ.erase p, X p ≠ X q) :
    sipfDirectParticleDrift ε dt k χ M X p =
      -(χ * M * dt / (P : ℝ)) •
        ∑ q ∈ Finset.univ.erase p,
          (((1 + sipfBeta k ε dt * ‖X p - X q‖) *
              Real.exp (-sipfBeta k ε dt * ‖X p - X q‖)) /
            (4 * Real.pi * ‖X p - X q‖ ^ 3)) • (X p - X q) := by
  rw [sipfDirectParticleDrift_def]
  congr 1
  exact Finset.sum_congr rfl fun q hq ↦ gradient_sipfGreen3D hβ (sub_ne_zero.mpr (hne q hq))

/-- Shifted-grid quadrature drift increment
$-\varepsilon \chi (L / H)^3 \sum_{r \in \mathcal{I}_H} c_{n-1}(x_r - \bar{X}) \nabla
\mathcal{K}_{\varepsilon, \delta t}(X + \bar{X} - x_r)$ from the history concentration field. -/
def sipfShiftedFieldDrift (L : ℝ) (H : ℕ) (ε dt k χ : ℝ)
    (cPrev : EuclideanSpace ℝ (Fin 3) → ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(ε * χ * (L / (H : ℝ)) ^ 3) •
    ∑ r ∈ sipfGridIndices H,
      cPrev (sipfGridPoint L H r - sipfSpatialShift L H X) •
        ∇ (sipfGreen3D ε dt k) (X + sipfSpatialShift L H X - sipfGridPoint L H r)

/-- Defining formula for `sipfShiftedFieldDrift`. -/
@[simp, grind =]
theorem sipfShiftedFieldDrift_def (L : ℝ) (H : ℕ) (ε dt k χ : ℝ)
    (cPrev : EuclideanSpace ℝ (Fin 3) → ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    sipfShiftedFieldDrift L H ε dt k χ cPrev X =
      -(ε * χ * (L / (H : ℝ)) ^ 3) •
        ∑ r ∈ sipfGridIndices H,
          cPrev (sipfGridPoint L H r - sipfSpatialShift L H X) •
            ∇ (sipfGreen3D ε dt k) (X + sipfSpatialShift L H X - sipfGridPoint L H r) := by
  rw [sipfShiftedFieldDrift]

/-- One-step Euler-Maruyama particle update
$X_{n+1}^p = X_n^p + \chi \delta t \nabla c(X_n^p) + \sqrt{2 \mu \delta t} \, N_n^p$. -/
def sipfParticleStepEM (μ χ dt : ℝ) (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + (χ * dt) • ∇ c x + Real.sqrt (2 * μ * dt) • ξ

/-- Defining formula for `sipfParticleStepEM`. -/
@[simp, grind =]
theorem sipfParticleStepEM_def (μ χ dt : ℝ) (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 3)) :
    sipfParticleStepEM μ χ dt c x ξ = x + (χ * dt) • ∇ c x + Real.sqrt (2 * μ * dt) • ξ := by
  rw [sipfParticleStepEM]

/-- Substituting the exact whole-space Yukawa resolvent inversion of `IsImplicitEulerConcStep`
into the one-step Euler-Maruyama particle update `sipfParticleStepEM`. -/
theorem sipfParticleStepEM_eq_of_isImplicitEulerConcStep (μ χ : ℝ) {ε dt k M₀ M₁ M₂ : ℝ}
    (hdt : dt ≠ 0) (hβ : 0 < k ^ 2 + ε / dt) {cPrev ρ cNext : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 2 cNext) (hc₀ : ∀ y, ‖cNext y‖ ≤ M₀)
    (hc₁ : ∀ y, ‖fderiv ℝ cNext y‖ ≤ M₁) (hc₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ cNext) y‖ ≤ M₂)
    (hEuler : IsImplicitEulerConcStep ε dt k cPrev ρ cNext)
    (x ξ : EuclideanSpace ℝ (Fin 3)) :
    sipfParticleStepEM μ χ dt cNext x ξ =
      x + (χ * dt) • ∇ (sipfConcentrationStepExact ε dt k cPrev ρ) x +
        Real.sqrt (2 * μ * dt) • ξ := by
  rw [eq_sipfConcentrationStepExact_of_isImplicitEulerConcStep hdt hβ hc hc₀ hc₁ hc₂ hEuler,
    sipfParticleStepEM_def]

/-- Operator-split SIPF particle update combining direct particle-particle interaction, shifted
collocation history-field quadrature, and Brownian increment $\sqrt{2 \mu \delta t}\, \xi^p$. -/
def sipfAlg2ParticleStep (L : ℝ) (H : ℕ) (μ χ ε dt k M : ℝ) {P : ℕ}
    (cPrev : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X ξ : Fin P → EuclideanSpace ℝ (Fin 3)) (p : Fin P) : EuclideanSpace ℝ (Fin 3) :=
  X p + sipfDirectParticleDrift ε dt k χ M X p +
    sipfShiftedFieldDrift L H ε dt k χ cPrev (X p) + Real.sqrt (2 * μ * dt) • ξ p

/-- Defining formula for `sipfAlg2ParticleStep`. -/
@[simp, grind =]
theorem sipfAlg2ParticleStep_def (L : ℝ) (H : ℕ) (μ χ ε dt k M : ℝ) {P : ℕ}
    (cPrev : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X ξ : Fin P → EuclideanSpace ℝ (Fin 3)) (p : Fin P) :
    sipfAlg2ParticleStep L H μ χ ε dt k M cPrev X ξ p =
      X p + sipfDirectParticleDrift ε dt k χ M X p +
        sipfShiftedFieldDrift L H ε dt k χ cPrev (X p) + Real.sqrt (2 * μ * dt) • ξ p := by
  rw [sipfAlg2ParticleStep]

/-- Reconstructed real chemical concentration field on $[-L/2, L/2]^3$ from unnormalized spectral
coefficients $\hat{c}_j$, normalized by the periodic box volume $L^{-3}$ so that the box
integral recovers $\mathrm{Re}\, \hat{c}_0$. -/
def sipfReconstructField (L : ℝ) (H : ℕ) (cHat : (Fin 3 → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (L ^ 3)⁻¹ * (sipfFourierSeries L H cHat x).re

/-- Unapplied function-form definition of `sipfReconstructField`. -/
theorem sipfReconstructField_def (L : ℝ) (H : ℕ) (cHat : (Fin 3 → ℤ) → ℂ) :
    sipfReconstructField L H cHat = fun x ↦ (L ^ 3)⁻¹ * (sipfFourierSeries L H cHat x).re := by
  funext x; rw [sipfReconstructField]

/-- Pointwise evaluation of `sipfReconstructField`. -/
@[simp, grind =]
theorem sipfReconstructField_apply (L : ℝ) (H : ℕ) (cHat : (Fin 3 → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sipfReconstructField L H cHat x = (L ^ 3)⁻¹ * (sipfFourierSeries L H cHat x).re := by
  rw [sipfReconstructField]

/-- Complete coupled SIPF recursion step updating `(X_{n-1}, cHat_{n-2}, cHat_{n-1})` to
`(X_n, cHat_n)`, reconstructing `c_{n-2}` via `sipfReconstructField` with the $L^{-3}$ box-volume
normalization matching `sipfConcentrationStepFourier`. -/
def sipfAlg3Step (L : ℝ) (H : ℕ) (μ χ ε dt k M : ℝ) {P : ℕ}
    (XPrev : Fin P → EuclideanSpace ℝ (Fin 3))
    (cHatPrev2 cHatPrev1 : (Fin 3 → ℤ) → ℂ)
    (ξ : Fin P → EuclideanSpace ℝ (Fin 3)) :
    (Fin P → EuclideanSpace ℝ (Fin 3)) × ((Fin 3 → ℤ) → ℂ) :=
  let XNext := sipfAlg2ParticleStep L H μ χ ε dt k M
    (sipfReconstructField L H cHatPrev2) XPrev ξ
  (XNext, fun j ↦
    sipfConcentrationStepFourier ε dt k (sipfFreqVec L j) (cHatPrev1 j)
      (sipfEmpiricalFourier M XNext (sipfFreqVec L j)))

/-- Defining formula for `sipfAlg3Step`. -/
@[simp, grind =]
theorem sipfAlg3Step_def (L : ℝ) (H : ℕ) (μ χ ε dt k M : ℝ) {P : ℕ}
    (XPrev : Fin P → EuclideanSpace ℝ (Fin 3))
    (cHatPrev2 cHatPrev1 : (Fin 3 → ℤ) → ℂ)
    (ξ : Fin P → EuclideanSpace ℝ (Fin 3)) :
    sipfAlg3Step L H μ χ ε dt k M XPrev cHatPrev2 cHatPrev1 ξ =
      (sipfAlg2ParticleStep L H μ χ ε dt k M
          (sipfReconstructField L H cHatPrev2) XPrev ξ,
        fun j ↦ sipfConcentrationStepFourier ε dt k (sipfFreqVec L j) (cHatPrev1 j)
          (sipfEmpiricalFourier M
            (sipfAlg2ParticleStep L H μ χ ε dt k M
              (sipfReconstructField L H cHatPrev2) XPrev ξ)
            (sipfFreqVec L j))) := by
  rw [sipfAlg3Step]

/-! ### Non-Radial Shifted Center and Regular Tetrahedron Cluster Geometry -/

/-- The off-grid concentration point $(1/6, 1/6, 1/6)$ on $[-4, 4]^3$ ($L = 8$) at resolution
$H = 24$ never coincides with any standard collocation grid point `sipfGridPoint 8 24 k`. -/
theorem shiftedCenter_ne_sipfGridPoint (k : Fin 3 → ℤ) :
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 / 6, 1 / 6, 1 / 6] ≠ sipfGridPoint 8 24 k := by
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, sipfGridPoint_apply,
    Nat.cast_ofNat] at h0
  have hz : (2 * k 0 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (k 0 : ℝ)) = 1)
  omega

/-- The four regular-tetrahedron cluster centers $(1, 0, 0)$, $(-1/2, \sqrt{3}/2, 0)$,
$(-1/2, -\sqrt{3}/2, 0)$, and $(0, 0, \sqrt{2})$ in $\mathbb{R}^3$. -/
def tetrahedronCenter (i : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (![![1, 0, 0], ![-1 / 2, Real.sqrt 3 / 2, 0],
       ![-1 / 2, -Real.sqrt 3 / 2, 0], ![0, 0, Real.sqrt 2]] i)

/-- Defining formula for `tetrahedronCenter`. -/
theorem tetrahedronCenter_def (i : Fin 4) :
    tetrahedronCenter i =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![![1, 0, 0], ![-1 / 2, Real.sqrt 3 / 2, 0],
           ![-1 / 2, -Real.sqrt 3 / 2, 0], ![0, 0, Real.sqrt 2]] i) := by
  rw [tetrahedronCenter]

/-- First regular-tetrahedron vertex $(1, 0, 0)$. -/
@[simp, grind =]
theorem tetrahedronCenter_zero :
    tetrahedronCenter 0 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0] := by
  rw [tetrahedronCenter]; rfl

/-- Second regular-tetrahedron vertex $(-1/2, \sqrt{3}/2, 0)$. -/
@[simp, grind =]
theorem tetrahedronCenter_one :
    tetrahedronCenter 1 =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-1 / 2, Real.sqrt 3 / 2, 0] := by
  rw [tetrahedronCenter]; rfl

/-- Third regular-tetrahedron vertex $(-1/2, -\sqrt{3}/2, 0)$. -/
@[simp, grind =]
theorem tetrahedronCenter_two :
    tetrahedronCenter 2 =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-1 / 2, -Real.sqrt 3 / 2, 0] := by
  rw [tetrahedronCenter]; rfl

/-- Fourth regular-tetrahedron vertex $(0, 0, \sqrt{2})$. -/
@[simp, grind =]
theorem tetrahedronCenter_three :
    tetrahedronCenter 3 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, Real.sqrt 2] := by
  rw [tetrahedronCenter]; rfl

/-- Every pair of distinct vertices of `tetrahedronCenter` has Euclidean distance $\sqrt{3}$,
confirming that the four cluster centers form a regular tetrahedron of edge length $\sqrt{3}$. -/
theorem dist_tetrahedronCenter_eq_sqrt_three {i j : Fin 4} (hij : i ≠ j) :
    dist (tetrahedronCenter i) (tetrahedronCenter j) = Real.sqrt 3 := by
  have hsq : dist (tetrahedronCenter i) (tetrahedronCenter j) ^ 2 = 3 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact False.elim (hij rfl)
      | (simp [tetrahedronCenter_def]; norm_num; done)
      | (simp [tetrahedronCenter_def, div_eq_mul_inv]; ring_nf; nlinarith [hs3])
  rw [← Real.sqrt_sq dist_nonneg, hsq]

/-- Closed balls of radius $1/2$ centered at distinct vertices of `tetrahedronCenter` are pairwise
disjoint. -/
theorem disjoint_tetrahedron_closedBalls {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (Metric.closedBall (tetrahedronCenter i) (1 / 2))
      (Metric.closedBall (tetrahedronCenter j) (1 / 2)) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [Metric.mem_closedBall] at hxi hxj
  have htri : dist (tetrahedronCenter i) (tetrahedronCenter j) ≤
      dist (tetrahedronCenter i) x + dist x (tetrahedronCenter j) := dist_triangle _ _ _
  rw [dist_comm (tetrahedronCenter i) x, dist_tetrahedronCenter_eq_sqrt_three hij] at htri
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith

/-- Open balls of radius $1/2$ centered at distinct vertices of `tetrahedronCenter` are pairwise
disjoint, ensuring the four initial organism clusters do not overlap. -/
theorem disjoint_tetrahedron_balls {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (Metric.ball (tetrahedronCenter i) (1 / 2))
      (Metric.ball (tetrahedronCenter j) (1 / 2)) :=
  (disjoint_tetrahedron_closedBalls hij).mono Metric.ball_subset_closedBall
    Metric.ball_subset_closedBall

end Papers.arxiv_2309_13554
