module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import PaperLib.Analysis.PDE.PhaseField.OptimalProfile
public import PaperLib.Analysis.PDE.PhaseField.TubularCalculus
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Cell Blebbing Diffuse-Interface and Sharp-Interface Models

Formalization of Section 2 ("Modelling") of Nöldner–Burger–Garcke (`arXiv:2302.04612v1`), defining
both the phase-field PDE model for cell blebbing with active/inactive linker dynamics and the
corresponding sharp-interface free-boundary PDE system in $\mathbb{R}^3$, together with proved
Gâteaux first-variation formulas and a non-degenerate curved-surface witness on concentric spheres.

## Main declarations

- **Diffuse-interface geometry and energies**: `pfUnitNormal`,
  `pfTangentProj`, `glChemPot`, `pfMeanCurv`,
  `glEnergyDensity`, `glEnergy`, `willmoreEnergy`,
  `surfEnergy`, `hookeanCouplingDensity`,
  `couplingIntCortex`, `couplingIntMembr`,
  `couplingEnergy`, `freeEnergy`, `kineticEnergy`,
  `totalEnergy`, together with `glEnergyDensity_nonneg`, `glEnergy_nonneg`,
  `willmoreEnergy_nonneg`, and `norm_pfUnitNormal_eq_one`.
- **Exact $L^2$-gradients and verified first variations**: `l2GradGL`,
  `l2GradWillmore`, `l2GradSurf`,
  `l2GradCouplingMembr`, `l2GradCouplingCortex`,
  `integral_euclideanDiv_eq_zero`, `integral_mul_euclideanLaplacian_eq`,
  `glEnergy_first_variation`, and `willmoreEnergy_first_variation`.
- **Phase-field PDE system and energy inequality**: `cauchyStress`,
  `convectiveAccel`, `momentumForceG`, `momentumForceH`,
  `momentumRHS`, `linkerReaction`,
  `IsPhaseFieldMomentumBalance`, `IsIncompressibleOn`,
  `IsPhaseFieldEvolution`, `IsSpeciesEvolution`, and
  `HasEnergyInequality`.
- **Sharp-interface PDE system**: `sharpCouplingIntCortex`,
  `sharpCouplingIntMembr`, `sharpWillmoreForce`,
  `sharpSurfaceTensionForce`, `sharpMembrJumpRHS`,
  `sharpCortexJumpRHS`, `IsSharpBulkNavierStokes`,
  `HasNoVelocityJump`, `IsNormalVelocityEvolution`, and
  `IsSharpSpeciesEvolution`.
- **Concentric-spheres intended-domain witness**: `concentricSpheres_tubes_disjoint`,
  `concentricSpheres_pfUnitNormal`, `concentricSpheres_glChemPot`,
  `concentricSpheres_glEnergyDensity`, and
  `concentricSpheres_willmoreForce_zero`.

## Source correspondence

All declarations correspond to `main_arxive.tex`, Section 2
(`\section{Modelling}`, L287–1343):
- Section 2.1 (`\subsection{Phase field model}`, L392–1175):
  - Diffuse normal, mean curvature, energies (L399–607): `pfUnitNormal`, `glChemPot`,
    `pfMeanCurv`, `glEnergyDensity`, `glEnergy`, `willmoreEnergy`, `surfEnergy`,
    `hookeanCouplingDensity`, `couplingIntCortex`, `couplingIntMembr`, `couplingEnergy`,
    `freeEnergy`, `kineticEnergy`, `totalEnergy`.
  - Phase-field PDE system `\label{equ:modelling:phase field:resulting PDEs}` (L611–853):
    - `\label{equ:modelling:phase field resulting PDEs:momentum balance}`: `cauchyStress`,
      `convectiveAccel`, `momentumForceG`, `momentumForceH`, `momentumRHS`,
      `IsPhaseFieldMomentumBalance`.
    - `\label{equ:modelling:phase field resulting PDEs:incompressibility}`: `IsIncompressibleOn`.
    - `\label{equ:modelling:phase field resulting PDEs:first interface evolution}` and
      `\label{equ:modelling:phase field:resulting PDEs:second interface evolution}`:
      `IsPhaseFieldEvolution`.
    - `\label{equ:modelling:phase field:resulting PDEs:reaction-diffusion of species one}` and
      `\label{equ:modelling:phase field:resulting PDEs:reaction-diffusion of species two}`:
      `linkerReaction`, `IsSpeciesEvolution`.
  - $L^2$-gradients (L869–957), including `\label{equ:modelling:grad mempf coupling energy}` and
    `\label{equ:modelling:grad cortpf coupling energy}`: `l2GradGL`, `l2GradWillmore`,
    `l2GradSurf`, `l2GradCouplingMembr`, `l2GradCouplingCortex`, `glEnergy_first_variation`,
    `willmoreEnergy_first_variation`.
  - Energy inequality `\label{equ:formal asymptotics:energy inequ:pre}` (L1108–1175):
    `HasEnergyInequality`.
- Section 2.2 (`\subsection{Sharp interface model}`, L1177–1343),
  `\label{equ:modelling:sharp interface system}`:
  - `\label{equ:modelling:sharp interface classical PDE model:momentum balance}` and
    `\label{equ:modelling:sharp interface classical PDE model:mass cons}`:
    `IsSharpBulkNavierStokes`.
  - `\label{equ:modelling:sharp interface classical PDE model:no jump if one}` and
    `\label{equ:modelling:sharp interface classical PDE model:no jump if two}`:
    `HasNoVelocityJump`.
  - `\label{equ:modelling:sharp interface classical PDE model:normal stress jump if one}` and
    `\label{equ:modelling:sharp interface classical PDE model:normal stress jump if two}`:
    `sharpCouplingIntCortex`, `sharpCouplingIntMembr`, `sharpWillmoreForce`,
    `sharpSurfaceTensionForce`, `sharpMembrJumpRHS`, `sharpCortexJumpRHS`.
  - `\label{equ:modelling:sharp interface classical PDE: HJE membr}` and
    `\label{equ:modelling:sharp interface classical PDE: HJE cortex}`:
    `IsNormalVelocityEvolution`.
  - `\label{equ:modelling:sharp interface classical PDE:species one evoluation}` (and inactive
    species, L1301–1342): `IsSharpSpeciesEvolution`.

## Formalization notes

- In Section 2.1 (L878–895), the displayed formulas for
  $\nabla_\varphi^{L^2} \mathcal{G}_\varepsilon$ and
  $\nabla_\varphi^{L^2} \mathcal{W}_\varepsilon$ omit the multiplicative surface-tension factor
  $\gamma$ and bending-rigidity factor $\beta$, although both factors are present in the energies
  (L424–462) and restored in Lemma 4.2.3 (L6325). Here `l2GradGL` retains `γ` and
  `l2GradWillmore` retains `β` so that `glEnergy_first_variation` and
  `willmoreEnergy_first_variation` hold with exact constants.
- In the energy inequality (L1111, L1114), the left-hand side writes $\frac{d}{dt}\mathcal{F}$
  omitting the kinetic-energy time derivative $\frac{d}{dt}(\frac{1}{2}\rho\|v\|_{L^2}^2)$ and
  the viscosity factor $\eta$ in the viscous dissipation term; `HasEnergyInequality` retains the
  viscosity factor `η` and the full `totalEnergy` time derivative matching the total energy at
  L599–607 and the viscous momentum balance at L614–632.
- In the sharp-interface stress jump (L1243–1282), $\nabla_{\Sigma} \partial_{\rho_a} C_\Gamma^0$
  denotes the tangential gradient along the cortex $\Sigma$; `sharpCortexJumpRHS` expresses this
  via `EuclideanGeometry.tangentialGrad`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Diffuse-interface geometric approximations and energy functionals -/

section DiffuseEnergies

/-- Diffuse unit normal approximation $\nu_\varphi(x) = \|\nabla\varphi(x)\|^{-1}\nabla\varphi(x)$
associated with a phase field $\varphi \colon \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def pfUnitNormal (φ : E3 → ℝ) (x : E3) : E3 := ‖gradient φ x‖⁻¹ • gradient φ x
theorem pfUnitNormal_def (φ : E3 → ℝ) (x : E3) :
    pfUnitNormal φ x = ‖gradient φ x‖⁻¹ • gradient φ x := rfl

/-- Wherever $\nabla\varphi(x) \ne 0$, `pfUnitNormal` has unit Euclidean norm. -/
theorem norm_pfUnitNormal_eq_one {φ : E3 → ℝ} {x : E3} (h : gradient φ x ≠ 0) :
    ‖pfUnitNormal φ x‖ = 1 := by
  rw [pfUnitNormal_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Tangential projection matrix $\mathbb{P}_{\nu_\varphi}(x) = I - \nu_\varphi(x) \otimes
\nu_\varphi(x)$ onto the level-set tangent plane of a phase field $\varphi$. -/
noncomputable def pfTangentProj (φ : E3 → ℝ) (x : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - EuclideanGeometry.outerProd (pfUnitNormal φ x) (pfUnitNormal φ x)
theorem pfTangentProj_def (φ : E3 → ℝ) (x : E3) :
    pfTangentProj φ x = 1 - EuclideanGeometry.outerProd (pfUnitNormal φ x) (pfUnitNormal φ x) := rfl

/-- The diffuse tangential projection matrix `pfTangentProj` is symmetric. -/
theorem pfTangentProj_isSymm (φ : E3 → ℝ) (x : E3) : (pfTangentProj φ x).IsSymm := by
  rw [Matrix.IsSymm, pfTangentProj_def, Matrix.transpose_sub, Matrix.transpose_one,
    EuclideanGeometry.outerProd_transpose]

/-- Matrix-vector action of `pfTangentProj`:
$\mathbb{P}_{\nu_\varphi}(x) w = w - \langle \nu_\varphi(x), w \rangle \nu_\varphi(x)$. -/
theorem matVecMul_pfTangentProj (φ : E3 → ℝ) (x w : E3) :
    EuclideanGeometry.matVecMul (pfTangentProj φ x) w =
      w - ⟪pfUnitNormal φ x, w⟫ • pfUnitNormal φ x := by
  rw [pfTangentProj_def, EuclideanGeometry.sub_matVecMul, EuclideanGeometry.matVecMul_one,
    EuclideanGeometry.matVecMul_outerProd]

/-- Ginzburg–Landau chemical potential
$\mu_\varepsilon(\varphi)(x) = -\varepsilon\Delta\varphi(x) + \varepsilon^{-1} W'(\varphi(x))$. -/
noncomputable def glChemPot (ε : ℝ) (φ : E3 → ℝ) (x : E3) : ℝ :=
  -ε * PhaseField.euclideanLaplacian φ x + ε⁻¹ * PhaseField.doubleWellDeriv (φ x)
theorem glChemPot_def (ε : ℝ) (φ : E3 → ℝ) (x : E3) :
    glChemPot ε φ x =
      -ε * PhaseField.euclideanLaplacian φ x + ε⁻¹ * PhaseField.doubleWellDeriv (φ x) := rfl

/-- Diffuse mean curvature approximation
$H_{\varphi_\varepsilon}(x) = \|\nabla\varphi(x)\|\,\mu_\varepsilon(\varphi)(x)$. -/
noncomputable def pfMeanCurv (ε : ℝ) (φ : E3 → ℝ) (x : E3) : ℝ := ‖gradient φ x‖ * glChemPot ε φ x
theorem pfMeanCurv_def (ε : ℝ) (φ : E3 → ℝ) (x : E3) :
    pfMeanCurv ε φ x = ‖gradient φ x‖ * glChemPot ε φ x := rfl

/-- Ginzburg–Landau energy density
$g_\varepsilon(\varphi)(x) = \frac{\varepsilon}{2}\|\nabla\varphi(x)\|^2 +
\varepsilon^{-1} W(\varphi(x))$. -/
noncomputable def glEnergyDensity (ε : ℝ) (φ : E3 → ℝ) (x : E3) : ℝ :=
  (ε / 2) * ‖gradient φ x‖ ^ 2 + ε⁻¹ * PhaseField.doubleWell (φ x)
theorem glEnergyDensity_def (ε : ℝ) (φ : E3 → ℝ) (x : E3) :
    glEnergyDensity ε φ x = (ε / 2) * ‖gradient φ x‖ ^ 2 + ε⁻¹ * PhaseField.doubleWell (φ x) := rfl

/-- For $\varepsilon > 0$, the Ginzburg–Landau energy density is pointwise nonnegative. -/
theorem glEnergyDensity_nonneg {ε : ℝ} (hε : 0 < ε) (φ : E3 → ℝ) (x : E3) :
    0 ≤ glEnergyDensity ε φ x := by
  rw [glEnergyDensity_def]
  have hW : 0 ≤ PhaseField.doubleWell (φ x) := PhaseField.doubleWell_nonneg (φ x)
  positivity

/-- Ginzburg–Landau surface energy
$\mathcal{G}_\varepsilon(\varphi) = \gamma \int_\Omega g_\varepsilon(\varphi)(x)\,dx$. -/
noncomputable def glEnergy (Ω : Set E3) (γ ε : ℝ) (φ : E3 → ℝ) : ℝ :=
  γ * ∫ x in Ω, glEnergyDensity ε φ x
theorem glEnergy_def (Ω : Set E3) (γ ε : ℝ) (φ : E3 → ℝ) :
    glEnergy Ω γ ε φ = γ * ∫ x in Ω, glEnergyDensity ε φ x := rfl

/-- For $\gamma \ge 0$ and $\varepsilon > 0$, the Ginzburg–Landau energy is nonnegative. -/
theorem glEnergy_nonneg (Ω : Set E3) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (φ : E3 → ℝ) :
    0 ≤ glEnergy Ω γ ε φ :=
  mul_nonneg hγ (integral_nonneg fun x ↦ glEnergyDensity_nonneg hε φ x)

/-- Phase-field Willmore bending energy (with spontaneous curvature $C_0 = 0$):
$\mathcal{W}_\varepsilon(\varphi) = \frac{\beta}{2\varepsilon} \int_\Omega
(\mu_\varepsilon(\varphi)(x))^2\,dx$. -/
noncomputable def willmoreEnergy (Ω : Set E3) (β ε : ℝ) (φ : E3 → ℝ) : ℝ :=
  (β / (2 * ε)) * ∫ x in Ω, (glChemPot ε φ x) ^ 2
theorem willmoreEnergy_def (Ω : Set E3) (β ε : ℝ) (φ : E3 → ℝ) :
    willmoreEnergy Ω β ε φ = (β / (2 * ε)) * ∫ x in Ω, (glChemPot ε φ x) ^ 2 := rfl

/-- For $\beta \ge 0$ and $\varepsilon > 0$, the phase-field Willmore energy is nonnegative. -/
theorem willmoreEnergy_nonneg (Ω : Set E3) {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (φ : E3 → ℝ) :
    0 ≤ willmoreEnergy Ω β ε φ :=
  mul_nonneg (by positivity) (integral_nonneg fun x ↦ sq_nonneg (glChemPot ε φ x))

/-- Combined phase-field surface energy
$\mathcal{S}_\varepsilon(\varphi) = \mathcal{W}_\varepsilon(\varphi) +
\mathcal{G}_\varepsilon(\varphi)$. -/
noncomputable def surfEnergy (Ω : Set E3) (β γ ε : ℝ) (φ : E3 → ℝ) : ℝ :=
  willmoreEnergy Ω β ε φ + glEnergy Ω γ ε φ
theorem surfEnergy_def (Ω : Set E3) (β γ ε : ℝ) (φ : E3 → ℝ) :
    surfEnergy Ω β γ ε φ = willmoreEnergy Ω β ε φ + glEnergy Ω γ ε φ := rfl

/-- For $\beta, \gamma \ge 0$ and $\varepsilon > 0$, the combined surface energy is nonnegative. -/
theorem surfEnergy_nonneg (Ω : Set E3) {β γ ε : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (φ : E3 → ℝ) : 0 ≤ surfEnergy Ω β γ ε φ :=
  add_nonneg (willmoreEnergy_nonneg Ω hβ hε φ) (glEnergy_nonneg Ω hγ hε φ)

/-- Generalized Hookean linker spring energy density
$c(x, y, r, \nu) = \frac{\xi}{2}\|x - y\|^2\,r\,\omega(x, y, \nu)$. -/
noncomputable def hookeanCouplingDensity (ξ : ℝ) (w : E3 → E3 → E3 → ℝ)
    (x y : E3) (r : ℝ) (ν : E3) : ℝ :=
  (ξ / 2) * ‖x - y‖ ^ 2 * r * w x y ν
theorem hookeanCouplingDensity_def (ξ : ℝ) (w : E3 → E3 → E3 → ℝ)
    (x y : E3) (r : ℝ) (ν : E3) :
    hookeanCouplingDensity ξ w x y r ν = (ξ / 2) * ‖x - y‖ ^ 2 * r * w x y ν := rfl

/-- Diffuse cortex coupling integral evaluated at a membrane point $y \in \mathbb{R}^3$:
$C_\psi(y) = \int_\Omega g_\varepsilon(\psi)(x)\,c(x, y, \rho_a(x), \nu_\psi(x))\,dx$. -/
noncomputable def couplingIntCortex (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (ψ ρa : E3 → ℝ) (y : E3) : ℝ :=
  ∫ x in Ω, glEnergyDensity ε ψ x * c x y (ρa x) (pfUnitNormal ψ x)
theorem couplingIntCortex_def (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (ψ ρa : E3 → ℝ) (y : E3) :
    couplingIntCortex Ω ε c ψ ρa y =
      ∫ x in Ω, glEnergyDensity ε ψ x * c x y (ρa x) (pfUnitNormal ψ x) := rfl

/-- Diffuse membrane coupling integral evaluated at a cortex point $x \in \mathbb{R}^3$:
$C_\phi(x) = \int_\Omega g_\varepsilon(\phi)(y)\,c(x, y, \rho_a(x), \nu_\psi(x))\,dy$. -/
noncomputable def couplingIntMembr (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) : ℝ :=
  ∫ y in Ω, glEnergyDensity ε φ y * c x y (ρa x) (pfUnitNormal ψ x)
theorem couplingIntMembr_def (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    couplingIntMembr Ω ε c φ ψ ρa x =
      ∫ y in Ω, glEnergyDensity ε φ y * c x y (ρa x) (pfUnitNormal ψ x) := rfl

/-- Phase-field membrane–cortex linker coupling energy
$\mathcal{C}_\varepsilon(\phi, \psi, \rho_a) =
\int_\Omega g_\varepsilon(\phi)(y)\,C_\psi(y)\,dy$. -/
noncomputable def couplingEnergy (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) : ℝ :=
  ∫ y in Ω, glEnergyDensity ε φ y * couplingIntCortex Ω ε c ψ ρa y
theorem couplingEnergy_def (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) :
    couplingEnergy Ω ε c φ ψ ρa =
      ∫ y in Ω, glEnergyDensity ε φ y * couplingIntCortex Ω ε c ψ ρa y := rfl

/-- Helmholtz free energy of the two-interface diffuse cell blebbing system:
$\mathcal{F}_\varepsilon(\phi, \psi, \rho_a) = \mathcal{S}_{\Gamma,\varepsilon}(\phi) +
\mathcal{S}_{\Sigma,\varepsilon}(\psi) + \mathcal{C}_\varepsilon(\phi, \psi, \rho_a)$. -/
noncomputable def freeEnergy (Ω : Set E3) (βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) : ℝ :=
  surfEnergy Ω βM γM ε φ + surfEnergy Ω βC γC ε ψ + couplingEnergy Ω ε c φ ψ ρa
theorem freeEnergy_def (Ω : Set E3) (βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) :
    freeEnergy Ω βM γM βC γC ε c φ ψ ρa =
      surfEnergy Ω βM γM ε φ + surfEnergy Ω βC γC ε ψ + couplingEnergy Ω ε c φ ψ ρa := rfl

/-- Fluid kinetic energy $\frac{1}{2} \int_\Omega \rho \|v(x)\|^2\,dx$. -/
noncomputable def kineticEnergy (Ω : Set E3) (ρ : ℝ) (v : E3 → E3) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ρ * ‖v x‖ ^ 2
theorem kineticEnergy_def (Ω : Set E3) (ρ : ℝ) (v : E3 → E3) :
    kineticEnergy Ω ρ v = (1 / 2 : ℝ) * ∫ x in Ω, ρ * ‖v x‖ ^ 2 := rfl

/-- For $\rho \ge 0$, the fluid kinetic energy is nonnegative. -/
theorem kineticEnergy_nonneg (Ω : Set E3) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : E3 → E3) :
    0 ≤ kineticEnergy Ω ρ v :=
  mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_nonneg hρ (sq_nonneg ‖v x‖))

/-- Total (inner) energy $U(v, \phi, \psi, \rho_a) =
\frac{1}{2}\int_\Omega \rho \|v\|^2\,dx + \mathcal{F}_\varepsilon(\phi, \psi, \rho_a)$. -/
noncomputable def totalEnergy (Ω : Set E3) (ρ βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (v : E3 → E3) (φ ψ ρa : E3 → ℝ) : ℝ :=
  kineticEnergy Ω ρ v + freeEnergy Ω βM γM βC γC ε c φ ψ ρa
theorem totalEnergy_def (Ω : Set E3) (ρ βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (v : E3 → E3) (φ ψ ρa : E3 → ℝ) :
    totalEnergy Ω ρ βM γM βC γC ε c v φ ψ ρa =
      kineticEnergy Ω ρ v + freeEnergy Ω βM γM βC γC ε c φ ψ ρa := rfl

end DiffuseEnergies

/-! ### 2. Exact $L^2$-gradients and verified first-variation identities -/

section L2Gradients

/-- Exact $L^2$-gradient of `glEnergy` with respect to $\varphi$:
$\nabla_\varphi^{L^2}\mathcal{G}_\varepsilon(\varphi)(x) = \gamma\,\mu_\varepsilon(\varphi)(x)$. -/
noncomputable def l2GradGL (γ ε : ℝ) (φ : E3 → ℝ) (x : E3) : ℝ := γ * glChemPot ε φ x
theorem l2GradGL_def (γ ε : ℝ) (φ : E3 → ℝ) (x : E3) :
    l2GradGL γ ε φ x = γ * glChemPot ε φ x := rfl

/-- Exact $L^2$-gradient of `willmoreEnergy` with respect to $\varphi$:
$\nabla_\varphi^{L^2}\mathcal{W}_\varepsilon(\varphi)(x) =
\beta\bigl(-\Delta(\mu_\varepsilon(\varphi))(x) +
\varepsilon^{-2}\mu_\varepsilon(\varphi)(x)\,W''(\varphi(x))\bigr)$. -/
noncomputable def l2GradWillmore (β ε : ℝ) (φ : E3 → ℝ) (x : E3) : ℝ :=
  β * (-PhaseField.euclideanLaplacian (glChemPot ε φ) x +
    (ε⁻¹) ^ 2 * glChemPot ε φ x * PhaseField.doubleWellDeriv2 (φ x))
theorem l2GradWillmore_def (β ε : ℝ) (φ : E3 → ℝ) (x : E3) :
    l2GradWillmore β ε φ x =
      β * (-PhaseField.euclideanLaplacian (glChemPot ε φ) x +
        (ε⁻¹) ^ 2 * glChemPot ε φ x * PhaseField.doubleWellDeriv2 (φ x)) := rfl

/-- Exact $L^2$-gradient of `surfEnergy` with respect to $\varphi$:
$\nabla_\varphi^{L^2}\mathcal{S}_\varepsilon(\varphi) =
\nabla_\varphi^{L^2}\mathcal{W}_\varepsilon(\varphi) +
\nabla_\varphi^{L^2}\mathcal{G}_\varepsilon(\varphi)$. -/
noncomputable def l2GradSurf (β γ ε : ℝ) (φ : E3 → ℝ) (x : E3) : ℝ :=
  l2GradWillmore β ε φ x + l2GradGL γ ε φ x
theorem l2GradSurf_def (β γ ε : ℝ) (φ : E3 → ℝ) (x : E3) :
    l2GradSurf β γ ε φ x = l2GradWillmore β ε φ x + l2GradGL γ ε φ x := rfl

/-- $L^2$-gradient of `couplingEnergy` with respect to the membrane phase field $\phi$
at $y \in \mathbb{R}^3$. -/
noncomputable def l2GradCouplingMembr (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (y : E3) : ℝ :=
  glChemPot ε φ y * couplingIntCortex Ω ε c ψ ρa y -
    ∫ x in Ω, ε * glEnergyDensity ε ψ x *
      ⟪gradient φ y, gradient (fun z ↦ c x z (ρa x) (pfUnitNormal ψ x)) y⟫
theorem l2GradCouplingMembr_def (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (y : E3) :
    l2GradCouplingMembr Ω ε c φ ψ ρa y =
      glChemPot ε φ y * couplingIntCortex Ω ε c ψ ρa y -
        ∫ x in Ω, ε * glEnergyDensity ε ψ x *
          ⟪gradient φ y, gradient (fun z ↦ c x z (ρa x) (pfUnitNormal ψ x)) y⟫ := rfl

/-- $L^2$-gradient of `couplingEnergy` with respect to the cortex phase field $\psi$
at $x \in \mathbb{R}^3$. -/
noncomputable def l2GradCouplingCortex (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) : ℝ :=
  glChemPot ε ψ x * couplingIntMembr Ω ε c φ ψ ρa x -
    (∫ y in Ω, ε * glEnergyDensity ε φ y *
      ⟪gradient (fun z ↦ c z y (ρa z) (pfUnitNormal ψ z)) x, gradient ψ x⟫) -
    ∫ y in Ω, glEnergyDensity ε φ y *
      EuclideanGeometry.euclideanDiv
        (fun z ↦ (glEnergyDensity ε ψ z * ‖gradient ψ z‖⁻¹) •
          EuclideanGeometry.matVecMul (pfTangentProj ψ z)
            (gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z))) x
theorem l2GradCouplingCortex_def (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    l2GradCouplingCortex Ω ε c φ ψ ρa x =
      glChemPot ε ψ x * couplingIntMembr Ω ε c φ ψ ρa x -
        (∫ y in Ω, ε * glEnergyDensity ε φ y *
          ⟪gradient (fun z ↦ c z y (ρa z) (pfUnitNormal ψ z)) x, gradient ψ x⟫) -
        ∫ y in Ω, glEnergyDensity ε φ y *
          EuclideanGeometry.euclideanDiv
            (fun z ↦ (glEnergyDensity ε ψ z * ‖gradient ψ z‖⁻¹) •
              EuclideanGeometry.matVecMul (pfTangentProj ψ z)
                (gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z))) x := rfl

private lemma euclideanDiv_eq_sum_fderiv_ofLp {F : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) :
    EuclideanGeometry.euclideanDiv F x =
      ∑ i : Fin 3,
        fderiv ℝ (fun u : Fin 3 → ℝ ↦ (F (WithLp.toLp 2 u)).ofLp) x.ofLp (Pi.single i 1) i := by
  let e : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ e (F (e.symm u))
  have hg_fd : HasFDerivAt g
      ((e : E3 →L[ℝ] (Fin 3 → ℝ)).comp ((fderiv ℝ F x).comp (e.symm : (Fin 3 → ℝ) →L[ℝ] E3)))
      x.ofLp :=
    e.hasFDerivAt.comp x.ofLp ((hF.hasFDerivAt.comp x.ofLp e.symm.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  rw [EuclideanGeometry.euclideanDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : HasFDerivAt (fun y : E3 ↦ F y i)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ F x)) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
  rw [hproj.fderiv, show (fun u : Fin 3 → ℝ ↦ (F (WithLp.toLp 2 u)).ofLp) = g from rfl,
    hg_fd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  have hsingle : (e.symm : (Fin 3 → ℝ) →L[ℝ] E3) (Pi.single i (1 : ℝ)) =
      EuclideanSpace.single i 1 := rfl
  rw [hsingle]; rfl

/-- Divergence theorem on $\mathbb{R}^3$ for a globally $C^1$, compactly supported vector field:
$\int_{\mathbb{R}^3} \mathrm{div}\,F(x)\,dx = 0$. -/
theorem integral_euclideanDiv_eq_zero {F : E3 → E3} (hF : ContDiff ℝ 1 F)
    (hsupp : HasCompactSupport F) :
    ∫ x : E3, EuclideanGeometry.euclideanDiv F x = 0 := by
  let e : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ (F (WithLp.toLp 2 u)).ofLp
  have hg_cd : ContDiff ℝ 1 g := e.contDiff.comp (hF.comp e.symm.contDiff)
  have hg_supp : HasCompactSupport g :=
    (hsupp.comp_homeomorph e.symm.toHomeomorph).comp_left (map_zero e)
  have hmp : MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hme : MeasurableEmbedding (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) :=
    e.toHomeomorph.measurableEmbedding
  have hcongr : (fun x : E3 ↦ EuclideanGeometry.euclideanDiv F x) =
      fun x : E3 ↦ ∑ i : Fin 3, fderiv ℝ g x.ofLp (Pi.single i 1) i :=
    funext fun x ↦ euclideanDiv_eq_sum_fderiv_ofLp (hF.differentiable one_ne_zero x)
  rw [hcongr, show (∫ x : E3, ∑ i : Fin 3, fderiv ℝ g x.ofLp (Pi.single i 1) i) =
      ∫ u : Fin 3 → ℝ, ∑ i : Fin 3, fderiv ℝ g u (Pi.single i 1) i from by
    simpa [Function.comp_def] using hmp.integral_comp hme
      (fun u : Fin 3 → ℝ ↦ ∑ i : Fin 3, fderiv ℝ g u (Pi.single i 1) i)]
  exact (MeasureTheory.integral_divergence_eq_zero hg_cd hg_supp).2

private lemma contDiff_gradient_of_contDiff_succ {n : ℕ} {f : E3 → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ (n : ℕ) (gradient f) :=
  ((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
    (hf.fderiv_right (by norm_cast))

private lemma contDiff_euclideanLaplacian_of_contDiff_two_add {n : ℕ} {f : E3 → ℝ}
    (hf : ContDiff ℝ (n + 2 : ℕ) f) : ContDiff ℝ (n : ℕ) (PhaseField.euclideanLaplacian f) := by
  have hgrad : ContDiff ℝ (n + 1 : ℕ) (gradient f) := contDiff_gradient_of_contDiff_succ hf
  rw [show PhaseField.euclideanLaplacian f = fun x ↦
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.single i 1) from
    funext fun x ↦ by rw [PhaseField.euclideanLaplacian_def, EuclideanGeometry.euclideanDiv_def]]
  refine ContDiff.sum fun i _ ↦ ?_
  have hcoord : ContDiff ℝ (n + 1 : ℕ) (fun y ↦ gradient f y i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hgrad
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hcoord.fderiv_right (by norm_cast))

private lemma hasCompactSupport_gradient {h : E3 → ℝ} (hsupp : HasCompactSupport h) :
    HasCompactSupport (gradient h) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])

private lemma hasCompactSupport_euclideanLaplacian {h : E3 → ℝ} (hsupp : HasCompactSupport h) :
    HasCompactSupport (PhaseField.euclideanLaplacian h) := by
  refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_gradient hsupp)
    fun x hx ↦ ?_
  by_contra hnot
  have h0 : PhaseField.euclideanLaplacian h x = 0 := by
    rw [PhaseField.euclideanLaplacian_def, EuclideanGeometry.euclideanDiv_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot_i : x ∉ tsupport (fun y ↦ gradient h y i) := fun hm ↦
      hnot (tsupport_comp_subset (g := fun v : E3 ↦ v i) rfl (gradient h) hm)
    simp [fderiv_of_notMem_tsupport ℝ hnot_i]
  exact hx h0

private lemma integrable_inner_gradient_of_hasCompactSupport {u h : E3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    Integrable (fun x : E3 ↦ ⟪gradient u x, gradient h x⟫) := by
  have hcont : Continuous (fun x : E3 ↦ ⟪gradient u x, gradient h x⟫) :=
    (contDiff_gradient_of_contDiff_succ hu).continuous.inner
      (contDiff_gradient_of_contDiff_succ (n := 0) hh).continuous
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_gradient hsupp) fun x hx ↦ ?_)
  by_contra hnot
  have h0 : gradient h x = 0 := image_eq_zero_of_notMem_tsupport hnot
  exact hx (by dsimp only; rw [h0, inner_zero_right])

private lemma integral_inner_gradient_eq_neg_integral_laplacian_mul {u h : E3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ x : E3, ⟪gradient u x, gradient h x⟫ =
      -∫ x : E3, PhaseField.euclideanLaplacian u x * h x := by
  have hgu : ContDiff ℝ 1 (gradient u) := contDiff_gradient_of_contDiff_succ hu
  have hdiv0 := integral_euclideanDiv_eq_zero (hh.smul hgu) hsupp.smul_right
  have hpt : ∀ x : E3, EuclideanGeometry.euclideanDiv (fun y ↦ h y • gradient u y) x =
      ⟪gradient u x, gradient h x⟫ + PhaseField.euclideanLaplacian u x * h x := fun x ↦ by
    rw [EuclideanGeometry.euclideanDiv_smul (hh.differentiable one_ne_zero x)
      (hgu.differentiable one_ne_zero x), ← PhaseField.euclideanLaplacian_def, real_inner_comm,
      mul_comm]
  have hint1 := integrable_inner_gradient_of_hasCompactSupport hu hh hsupp
  have hint2 : Integrable (fun x : E3 ↦ PhaseField.euclideanLaplacian u x * h x) :=
    ((contDiff_euclideanLaplacian_of_contDiff_two_add (n := 0) hu).continuous.mul
      hh.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hsum : (∫ x : E3, ⟪gradient u x, gradient h x⟫) +
      ∫ x : E3, PhaseField.euclideanLaplacian u x * h x = 0 := by
    rw [← integral_add hint1 hint2, ← integral_congr_ae (Eventually.of_forall hpt)]
    exact hdiv0
  exact eq_neg_of_add_eq_zero_left hsum

/-- **Green's second identity** on $\mathbb{R}^3$ for a $C^2$ function $u$ and a compactly supported
$C^2$ test function $h$:
$\int_{\mathbb{R}^3} u(x)\,\Delta h(x)\,dx = \int_{\mathbb{R}^3} (\Delta u)(x)\,h(x)\,dx$. -/
theorem integral_mul_euclideanLaplacian_eq {u h : E3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hh : ContDiff ℝ 2 h) (hsupp : HasCompactSupport h) :
    ∫ x : E3, u x * PhaseField.euclideanLaplacian h x =
      ∫ x : E3, PhaseField.euclideanLaplacian u x * h x := by
  have h1 := integral_inner_gradient_eq_neg_integral_laplacian_mul hu (hh.of_le one_le_two) hsupp
  have hgh : ContDiff ℝ 1 (gradient h) := contDiff_gradient_of_contDiff_succ hh
  have hdiv0 := integral_euclideanDiv_eq_zero ((hu.of_le one_le_two).smul hgh)
    (hasCompactSupport_gradient hsupp).smul_left
  have hpt : ∀ x : E3, EuclideanGeometry.euclideanDiv (fun y ↦ u y • gradient h y) x =
      ⟪gradient u x, gradient h x⟫ + u x * PhaseField.euclideanLaplacian h x := fun x ↦ by
    rw [EuclideanGeometry.euclideanDiv_smul ((hu.of_le one_le_two).differentiable one_ne_zero x)
      (hgh.differentiable one_ne_zero x), ← PhaseField.euclideanLaplacian_def]
  have hint1 := integrable_inner_gradient_of_hasCompactSupport hu (hh.of_le one_le_two) hsupp
  have hint2 : Integrable (fun x : E3 ↦ u x * PhaseField.euclideanLaplacian h x) :=
    (hu.continuous.mul (contDiff_euclideanLaplacian_of_contDiff_two_add (n := 0) hh).continuous
      |>.integrable_of_hasCompactSupport (hasCompactSupport_euclideanLaplacian hsupp).mul_left)
  have hsum : (∫ x : E3, ⟪gradient u x, gradient h x⟫) +
      ∫ x : E3, u x * PhaseField.euclideanLaplacian h x = 0 := by
    rw [← integral_add hint1 hint2, ← integral_congr_ae (Eventually.of_forall hpt)]
    exact hdiv0
  rw [h1, neg_add_eq_zero] at hsum
  exact hsum.symm

/-- **Verified Gâteaux first variation of the Ginzburg–Landau energy** on $\mathbb{R}^3$: for a
$C^2$ phase field $\varphi$ and a compactly supported $C^1$ test variation $h$,
$$\gamma \int_{\mathbb{R}^3} \bigl(\varepsilon\langle\nabla\varphi, \nabla h\rangle +
\varepsilon^{-1} W'(\varphi)\,h\bigr)\,dx =
\int_{\mathbb{R}^3} \nabla_\varphi^{L^2}\mathcal{G}_\varepsilon(\varphi)(x)\,h(x)\,dx.$$ -/
theorem glEnergy_first_variation {γ ε : ℝ} {φ h : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    γ * ∫ x : E3, (ε * ⟪gradient φ x, gradient h x⟫ +
        ε⁻¹ * PhaseField.doubleWellDeriv (φ x) * h x) =
      ∫ x : E3, l2GradGL γ ε φ x * h x := by
  have hint_grad : Integrable (fun x : E3 ↦ ε * ⟪gradient φ x, gradient h x⟫) :=
    (integrable_inner_gradient_of_hasCompactSupport hφ hh hsupp).const_mul ε
  have hint_pot : Integrable (fun x : E3 ↦ ε⁻¹ * PhaseField.doubleWellDeriv (φ x) * h x) :=
    ((continuous_const.mul ((PhaseField.contDiff_doubleWellDeriv (n := 0)).continuous.comp
      hφ.continuous)).mul hh.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hint_lap : Integrable (fun x : E3 ↦ (-ε) * (PhaseField.euclideanLaplacian φ x * h x)) :=
    (((contDiff_euclideanLaplacian_of_contDiff_two_add (n := 0) hφ).continuous.mul
      hh.continuous).integrable_of_hasCompactSupport hsupp.mul_left).const_mul (-ε)
  have hrew : (fun x : E3 ↦ l2GradGL γ ε φ x * h x) =
      fun x : E3 ↦ γ * ((-ε) * (PhaseField.euclideanLaplacian φ x * h x) +
        ε⁻¹ * PhaseField.doubleWellDeriv (φ x) * h x) :=
    funext fun x ↦ by rw [l2GradGL_def, glChemPot_def]; ring
  rw [hrew, integral_const_mul, integral_add hint_grad hint_pot, integral_add hint_lap hint_pot,
    integral_const_mul, integral_const_mul,
    integral_inner_gradient_eq_neg_integral_laplacian_mul hφ hh hsupp]
  ring

/-- **Verified Gâteaux first variation of the phase-field Willmore energy** on $\mathbb{R}^3$: for
$\varepsilon \ne 0$, a $C^4$ phase field $\varphi$, and a compactly supported $C^2$ test variation
$h$,
$$\int_{\mathbb{R}^3} \frac{\beta}{\varepsilon}\,\mu_\varepsilon(\varphi)(x)\,
\bigl(-\varepsilon\Delta h(x) + \varepsilon^{-1} W''(\varphi(x))\,h(x)\bigr)\,dx =
\int_{\mathbb{R}^3} \nabla_\varphi^{L^2}\mathcal{W}_\varepsilon(\varphi)(x)\,h(x)\,dx.$$ -/
theorem willmoreEnergy_first_variation {β ε : ℝ} (hε : ε ≠ 0) {φ h : E3 → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hh : ContDiff ℝ 2 h) (hsupp : HasCompactSupport h) :
    ∫ x : E3, (β / ε) * glChemPot ε φ x *
        (-ε * PhaseField.euclideanLaplacian h x +
          ε⁻¹ * PhaseField.doubleWellDeriv2 (φ x) * h x) =
      ∫ x : E3, l2GradWillmore β ε φ x * h x := by
  have hμ_cd : ContDiff ℝ 2 (glChemPot ε φ) := by
    rw [show glChemPot ε φ = fun x ↦
        (-ε) * PhaseField.euclideanLaplacian φ x + ε⁻¹ * PhaseField.doubleWellDeriv (φ x) from
      funext fun x ↦ glChemPot_def ε φ x]
    exact (contDiff_const.mul (contDiff_euclideanLaplacian_of_contDiff_two_add (n := 2) hφ)).add
      (contDiff_const.mul (PhaseField.contDiff_doubleWellDeriv.comp (hφ.of_le (by norm_num))))
  have hint_lhs1 : Integrable (fun x : E3 ↦
      (-β) * (glChemPot ε φ x * PhaseField.euclideanLaplacian h x)) :=
    ((hμ_cd.continuous.mul (contDiff_euclideanLaplacian_of_contDiff_two_add (n := 0) hh).continuous
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_euclideanLaplacian hsupp).mul_left).const_mul (-β))
  have hint_lhs2 : Integrable (fun x : E3 ↦
      (β * (ε⁻¹) ^ 2 * glChemPot ε φ x * PhaseField.doubleWellDeriv2 (φ x)) * h x) :=
    (((continuous_const.mul hμ_cd.continuous).mul
      ((PhaseField.contDiff_doubleWellDeriv2 (n := 0)).continuous.comp hφ.continuous)).mul
      hh.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hint_rhs1 : Integrable (fun x : E3 ↦
      (-β) * (PhaseField.euclideanLaplacian (glChemPot ε φ) x * h x)) :=
    (((contDiff_euclideanLaplacian_of_contDiff_two_add (n := 0) hμ_cd).continuous.mul
      hh.continuous).integrable_of_hasCompactSupport hsupp.mul_left).const_mul (-β)
  have hlhs_eq : (fun x : E3 ↦ (β / ε) * glChemPot ε φ x *
        (-ε * PhaseField.euclideanLaplacian h x +
          ε⁻¹ * PhaseField.doubleWellDeriv2 (φ x) * h x)) =
      fun x : E3 ↦ (-β) * (glChemPot ε φ x * PhaseField.euclideanLaplacian h x) +
        (β * (ε⁻¹) ^ 2 * glChemPot ε φ x * PhaseField.doubleWellDeriv2 (φ x)) * h x :=
    funext fun x ↦ by field_simp [hε]
  have hrhs_eq : (fun x : E3 ↦ l2GradWillmore β ε φ x * h x) =
      fun x : E3 ↦ (-β) * (PhaseField.euclideanLaplacian (glChemPot ε φ) x * h x) +
        (β * (ε⁻¹) ^ 2 * glChemPot ε φ x * PhaseField.doubleWellDeriv2 (φ x)) * h x :=
    funext fun x ↦ by rw [l2GradWillmore_def]; ring
  rw [hlhs_eq, hrhs_eq, integral_add hint_lhs1 hint_lhs2, integral_add hint_rhs1 hint_lhs2,
    integral_const_mul, integral_const_mul, integral_mul_euclideanLaplacian_eq hμ_cd hh hsupp]

end L2Gradients

/-! ### 3. Full phase-field PDE system and energy inequality -/

section PhaseFieldPDE

/-- Newtonian Cauchy stress tensor
$\mathbb{T}(\eta, v, p)(x) = \eta(\nabla v(x) + (\nabla v(x))^\top) - p(x) I$. -/
noncomputable def cauchyStress (η : ℝ) (v : E3 → E3) (p : E3 → ℝ) (x : E3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  η • (PhaseField.ambientJacobianMat v x + (PhaseField.ambientJacobianMat v x)ᵀ) -
    p x • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem cauchyStress_def (η : ℝ) (v : E3 → E3) (p : E3 → ℝ) (x : E3) :
    cauchyStress η v p x =
      η • (PhaseField.ambientJacobianMat v x + (PhaseField.ambientJacobianMat v x)ᵀ) -
        p x • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- The Newtonian Cauchy stress tensor `cauchyStress` is symmetric. -/
theorem cauchyStress_isSymm (η : ℝ) (v : E3 → E3) (p : E3 → ℝ) (x : E3) :
    (cauchyStress η v p x).IsSymm := by
  rw [Matrix.IsSymm, cauchyStress_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_smul,
    Matrix.transpose_one, add_comm]

/-- Material convective acceleration
$(\partial_t v + (v \cdot \nabla) v)(t, x) = \partial_t v(t, x) + (\nabla v(t, x))\,v(t, x)$. -/
noncomputable def convectiveAccel (v : ℝ → E3 → E3) (t : ℝ) (x : E3) : E3 :=
  deriv (fun s ↦ v s x) t +
    EuclideanGeometry.matVecMul (PhaseField.ambientJacobianMat (v t) x) (v t x)
theorem convectiveAccel_def (v : ℝ → E3 → E3) (t : ℝ) (x : E3) :
    convectiveAccel v t x =
      deriv (fun s ↦ v s x) t +
        EuclideanGeometry.matVecMul (PhaseField.ambientJacobianMat (v t) x) (v t x) := rfl

/-- Normal active-linker coupling force $G_\varepsilon$ in the phase-field momentum balance. -/
noncomputable def momentumForceG (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) : E3 :=
  (-(ρa x * pfMeanCurv ε ψ x *
    ∫ y in Ω, glEnergyDensity ε φ y *
      deriv (fun r ↦ c x y r (pfUnitNormal ψ x)) (ρa x))) • pfUnitNormal ψ x
theorem momentumForceG_def (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    momentumForceG Ω ε c φ ψ ρa x =
      (-(ρa x * pfMeanCurv ε ψ x *
        ∫ y in Ω, glEnergyDensity ε φ y *
          deriv (fun r ↦ c x y r (pfUnitNormal ψ x)) (ρa x))) • pfUnitNormal ψ x := rfl

/-- Tangential active-linker coupling force $H_\varepsilon$ in the phase-field momentum balance. -/
noncomputable def momentumForceH (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) : E3 :=
  -∫ y in Ω, (glEnergyDensity ε φ y * glEnergyDensity ε ψ x * ρa x) •
    EuclideanGeometry.matVecMul (pfTangentProj ψ x)
      (gradient (fun z ↦ deriv (fun r ↦ c z y r (pfUnitNormal ψ z)) (ρa z)) x)
theorem momentumForceH_def (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    momentumForceH Ω ε c φ ψ ρa x =
      -∫ y in Ω, (glEnergyDensity ε φ y * glEnergyDensity ε ψ x * ρa x) •
        EuclideanGeometry.matVecMul (pfTangentProj ψ x)
          (gradient (fun z ↦ deriv (fun r ↦ c z y r (pfUnitNormal ψ z)) (ρa z)) x) := rfl

/-- Complete capillary and linker forcing $K$ on the right-hand side of the phase-field
Navier–Stokes momentum balance. -/
noncomputable def momentumRHS (Ω : Set E3) (βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) : E3 :=
  (l2GradSurf βM γM ε φ x + l2GradCouplingMembr Ω ε c φ ψ ρa x) • gradient φ x +
    (l2GradSurf βC γC ε ψ x + l2GradCouplingCortex Ω ε c φ ψ ρa x) • gradient ψ x +
    momentumForceG Ω ε c φ ψ ρa x + momentumForceH Ω ε c φ ψ ρa x
theorem momentumRHS_def (Ω : Set E3) (βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    momentumRHS Ω βM γM βC γC ε c φ ψ ρa x =
      (l2GradSurf βM γM ε φ x + l2GradCouplingMembr Ω ε c φ ψ ρa x) • gradient φ x +
        (l2GradSurf βC γC ε ψ x + l2GradCouplingCortex Ω ε c φ ψ ρa x) • gradient ψ x +
        momentumForceG Ω ε c φ ψ ρa x + momentumForceH Ω ε c φ ψ ρa x := rfl

/-- Linker reconnection–disconnection reaction term
$\mathcal{R}(\rho_a, \rho_i)(x) = k\,\rho_i(x) - \rho_a(x)\,r(x)$. -/
def linkerReaction (k : ℝ) (r ρa ρi : E3 → ℝ) (x : E3) : ℝ := k * ρi x - ρa x * r x
theorem linkerReaction_def (k : ℝ) (r ρa ρi : E3 → ℝ) (x : E3) :
    linkerReaction k r ρa ρi x = k * ρi x - ρa x * r x := rfl

/-- Phase-field momentum balance equation on $\Omega$ at time $t$:
$\rho(\partial_t v + (v\cdot\nabla)v) - \mathrm{div}\,\mathbb{T}(\eta, v, p) = K$. -/
def IsPhaseFieldMomentumBalance (Ω : Set E3) (ρ η βM γM βC γC ε : ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) (v : ℝ → E3 → E3) (p φ ψ ρa : ℝ → E3 → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Ω,
    ρ • convectiveAccel v t x - PhaseField.matrixDiv (cauchyStress η (v t) (p t)) x =
      momentumRHS Ω βM γM βC γC ε c (φ t) (ψ t) (ρa t) x

@[simp, grind =]
theorem isPhaseFieldMomentumBalance_iff (Ω : Set E3) (ρ η βM γM βC γC ε : ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) (v : ℝ → E3 → E3) (p φ ψ ρa : ℝ → E3 → ℝ) (t : ℝ) :
    IsPhaseFieldMomentumBalance Ω ρ η βM γM βC γC ε c v p φ ψ ρa t ↔
      ∀ x ∈ Ω,
        ρ • convectiveAccel v t x - PhaseField.matrixDiv (cauchyStress η (v t) (p t)) x =
          momentumRHS Ω βM γM βC γC ε c (φ t) (ψ t) (ρa t) x := Iff.rfl

/-- Incompressibility condition $\mathrm{div}\,v(x) = 0$ for all $x \in U$. -/
def IsIncompressibleOn (U : Set E3) (v : E3 → E3) : Prop :=
  ∀ x ∈ U, EuclideanGeometry.euclideanDiv v x = 0

@[simp, grind =]
theorem isIncompressibleOn_iff (U : Set E3) (v : E3 → E3) :
    IsIncompressibleOn U v ↔ ∀ x ∈ U, EuclideanGeometry.euclideanDiv v x = 0 := Iff.rfl

/-- Phase-field Cahn–Hilliard–Willmore evolution equation on $\Omega$ at time $t$:
$\partial_t \varphi + v \cdot \nabla\varphi = \mathrm{div}(m(\varphi)\,\nabla\mu)$. -/
def IsPhaseFieldEvolution (Ω : Set E3) (m : ℝ → ℝ) (v : ℝ → E3 → E3)
    (φ : ℝ → E3 → ℝ) (l2Grad : E3 → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Ω,
    deriv (fun s ↦ φ s x) t + ⟪v t x, gradient (φ t) x⟫ =
      EuclideanGeometry.euclideanDiv (fun y ↦ m (φ t y) • gradient l2Grad y) x

@[simp, grind =]
theorem isPhaseFieldEvolution_iff (Ω : Set E3) (m : ℝ → ℝ) (v : ℝ → E3 → E3)
    (φ : ℝ → E3 → ℝ) (l2Grad : E3 → ℝ) (t : ℝ) :
    IsPhaseFieldEvolution Ω m v φ l2Grad t ↔
      ∀ x ∈ Ω,
        deriv (fun s ↦ φ s x) t + ⟪v t x, gradient (φ t) x⟫ =
          EuclideanGeometry.euclideanDiv (fun y ↦ m (φ t y) • gradient l2Grad y) x := Iff.rfl

/-- Diffuse-interface surface reaction–diffusion equation for a linker species density $u$ on the
diffuse cortex $\psi$ at time $t$ with diffusivity $D$ and reaction term $R$. -/
def IsSpeciesEvolution (Ω : Set E3) (ε D : ℝ) (v : ℝ → E3 → E3) (ψ u : ℝ → E3 → ℝ)
    (R : E3 → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Ω,
    glEnergyDensity ε (ψ t) x * deriv (fun s ↦ u s x) t -
        ⟪v t x, pfUnitNormal (ψ t) x⟫ * pfMeanCurv ε (ψ t) x * u t x -
        EuclideanGeometry.euclideanDiv
          (fun y ↦ (glEnergyDensity ε (ψ t) y * D) • gradient (u t) y) x +
        EuclideanGeometry.euclideanDiv
          (fun y ↦ (glEnergyDensity ε (ψ t) y * u t y) •
            EuclideanGeometry.matVecMul (pfTangentProj (ψ t) y) (v t y)) x =
      glEnergyDensity ε (ψ t) x * R x

@[simp, grind =]
theorem isSpeciesEvolution_iff (Ω : Set E3) (ε D : ℝ) (v : ℝ → E3 → E3) (ψ u : ℝ → E3 → ℝ)
    (R : E3 → ℝ) (t : ℝ) :
    IsSpeciesEvolution Ω ε D v ψ u R t ↔
      ∀ x ∈ Ω,
        glEnergyDensity ε (ψ t) x * deriv (fun s ↦ u s x) t -
            ⟪v t x, pfUnitNormal (ψ t) x⟫ * pfMeanCurv ε (ψ t) x * u t x -
            EuclideanGeometry.euclideanDiv
              (fun y ↦ (glEnergyDensity ε (ψ t) y * D) • gradient (u t) y) x +
            EuclideanGeometry.euclideanDiv
              (fun y ↦ (glEnergyDensity ε (ψ t) y * u t y) •
                EuclideanGeometry.matVecMul (pfTangentProj (ψ t) y) (v t y)) x =
          glEnergyDensity ε (ψ t) x * R x := Iff.rfl

/-- Energy dissipation inequality for the coupled phase-field cell-blebbing system at time $t$,
bounding $\frac{d}{dt} U(v, \phi, \psi, \rho_a)$ by viscous dissipation, mobility-weighted
chemical-potential gradient dissipation, and linker power production. -/
def HasEnergyInequality (Ω : Set E3) (ρ η βM γM βC γC ε : ℝ) (mM mC : ℝ → ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) (v : ℝ → E3 → E3) (φ ψ ρa : ℝ → E3 → ℝ) (t : ℝ) : Prop :=
  deriv (fun s ↦ totalEnergy Ω ρ βM γM βC γC ε c (v s) (φ s) (ψ s) (ρa s)) t ≤
    -(η * ∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, (PhaseField.ambientJacobianMat (v t) x i j) ^ 2) -
    (∫ x in Ω, mM (φ t x) *
      ‖gradient (fun y ↦ l2GradSurf βM γM ε (φ t) y +
        l2GradCouplingMembr Ω ε c (φ t) (ψ t) (ρa t) y) x‖ ^ 2) -
    (∫ x in Ω, mC (ψ t x) *
      ‖gradient (fun y ↦ l2GradSurf βC γC ε (ψ t) y +
        l2GradCouplingCortex Ω ε c (φ t) (ψ t) (ρa t) y) x‖ ^ 2) +
    (∫ y in Ω, glEnergyDensity ε (φ t) y *
      ∫ x in Ω, glEnergyDensity ε (ψ t) x *
        deriv (fun r ↦ c x y r (pfUnitNormal (ψ t) x)) (ρa t x) *
        deriv (fun s ↦ ρa s x) t) -
    (∫ x in Ω, pfMeanCurv ε (ψ t) x * ρa t x * ⟪v t x, pfUnitNormal (ψ t) x⟫ *
      ∫ y in Ω, glEnergyDensity ε (φ t) y *
        deriv (fun r ↦ c x y r (pfUnitNormal (ψ t) x)) (ρa t x)) -
    ∫ x in Ω, ∫ y in Ω, glEnergyDensity ε (φ t) y * glEnergyDensity ε (ψ t) x * ρa t x *
      ⟪gradient (fun z ↦ deriv (fun r ↦ c z y r (pfUnitNormal (ψ t) z)) (ρa t z)) x,
        EuclideanGeometry.matVecMul (pfTangentProj (ψ t) x) (v t x)⟫

@[simp, grind =]
theorem hasEnergyInequality_iff (Ω : Set E3) (ρ η βM γM βC γC ε : ℝ) (mM mC : ℝ → ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) (v : ℝ → E3 → E3) (φ ψ ρa : ℝ → E3 → ℝ) (t : ℝ) :
    HasEnergyInequality Ω ρ η βM γM βC γC ε mM mC c v φ ψ ρa t ↔
      deriv (fun s ↦ totalEnergy Ω ρ βM γM βC γC ε c (v s) (φ s) (ψ s) (ρa s)) t ≤
        -(η * ∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3,
            (PhaseField.ambientJacobianMat (v t) x i j) ^ 2) -
        (∫ x in Ω, mM (φ t x) *
          ‖gradient (fun y ↦ l2GradSurf βM γM ε (φ t) y +
            l2GradCouplingMembr Ω ε c (φ t) (ψ t) (ρa t) y) x‖ ^ 2) -
        (∫ x in Ω, mC (ψ t x) *
          ‖gradient (fun y ↦ l2GradSurf βC γC ε (ψ t) y +
            l2GradCouplingCortex Ω ε c (φ t) (ψ t) (ρa t) y) x‖ ^ 2) +
        (∫ y in Ω, glEnergyDensity ε (φ t) y *
          ∫ x in Ω, glEnergyDensity ε (ψ t) x *
            deriv (fun r ↦ c x y r (pfUnitNormal (ψ t) x)) (ρa t x) *
            deriv (fun s ↦ ρa s x) t) -
        (∫ x in Ω, pfMeanCurv ε (ψ t) x * ρa t x * ⟪v t x, pfUnitNormal (ψ t) x⟫ *
          ∫ y in Ω, glEnergyDensity ε (φ t) y *
            deriv (fun r ↦ c x y r (pfUnitNormal (ψ t) x)) (ρa t x)) -
        ∫ x in Ω, ∫ y in Ω, glEnergyDensity ε (φ t) y * glEnergyDensity ε (ψ t) x * ρa t x *
          ⟪gradient (fun z ↦ deriv (fun r ↦ c z y r (pfUnitNormal (ψ t) z)) (ρa t z)) x,
            EuclideanGeometry.matVecMul (pfTangentProj (ψ t) x) (v t x)⟫ := Iff.rfl

end PhaseFieldPDE

/-! ### 4. Full sharp-interface PDE system -/

section SharpInterfacePDE

/-- Sharp-interface cortex coupling integral evaluated at $y \in \Gamma$:
$C_\Sigma^0(y) = \int_\Sigma c(x, y, \rho_a(x), \nabla d_\Sigma(x))\,d\mathcal{H}^2(x)$. -/
noncomputable def sharpCouplingIntCortex (S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (y : E3) : ℝ :=
  ∫ x in S, c x y (ρa x) (gradient dC x) ∂(μHE[2] : Measure E3)
theorem sharpCouplingIntCortex_def (S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (y : E3) :
    sharpCouplingIntCortex S c dC ρa y =
      ∫ x in S, c x y (ρa x) (gradient dC x) ∂(μHE[2] : Measure E3) := rfl

/-- Sharp-interface membrane coupling integral evaluated at $x \in \Sigma$:
$C_\Gamma^0(x) = \int_\Gamma c(x, y, \rho_a(x), \nabla d_\Sigma(x))\,d\mathcal{H}^2(y)$. -/
noncomputable def sharpCouplingIntMembr (G : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (x : E3) : ℝ :=
  ∫ y in G, c x y (ρa x) (gradient dC x) ∂(μHE[2] : Measure E3)
theorem sharpCouplingIntMembr_def (G : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (x : E3) :
    sharpCouplingIntMembr G c dC ρa x =
      ∫ y in G, c x y (ρa x) (gradient dC x) ∂(μHE[2] : Measure E3) := rfl

/-- Sharp-interface Willmore bending force vector
$-C\bigl(2\Delta_S H + H(H^2 - 4K)\bigr)\nabla d$. -/
noncomputable def sharpWillmoreForce (C : ℝ) (d : E3 → ℝ) (x : E3) : E3 :=
  (-C * (2 * EuclideanGeometry.surfaceLaplacian d (PhaseField.extMeanCurv d) x +
    PhaseField.extMeanCurv d x *
      (PhaseField.extMeanCurv d x ^ 2 - 4 * PhaseField.extGaussCurv d x))) • gradient d x
theorem sharpWillmoreForce_def (C : ℝ) (d : E3 → ℝ) (x : E3) :
    sharpWillmoreForce C d x =
      (-C * (2 * EuclideanGeometry.surfaceLaplacian d (PhaseField.extMeanCurv d) x +
        PhaseField.extMeanCurv d x *
          (PhaseField.extMeanCurv d x ^ 2 - 4 * PhaseField.extGaussCurv d x))) •
        gradient d x := rfl

/-- Sharp-interface surface-tension (Young–Laplace) capillary force vector
$C_\gamma\,H\,\nabla d$. -/
noncomputable def sharpSurfaceTensionForce (Cγ : ℝ) (d : E3 → ℝ) (x : E3) : E3 :=
  (Cγ * PhaseField.extMeanCurv d x) • gradient d x
theorem sharpSurfaceTensionForce_def (Cγ : ℝ) (d : E3 → ℝ) (x : E3) :
    sharpSurfaceTensionForce Cγ d x = (Cγ * PhaseField.extMeanCurv d x) • gradient d x := rfl

/-- Right-hand side of the sharp-interface normal stress jump $-\llbracket \mathbb{T}\nu \rrbracket$
on the cell membrane $\Gamma$. -/
noncomputable def sharpMembrJumpRHS (CβM CγM : ℝ) (S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dM dC ρa : E3 → ℝ) (y : E3) : E3 :=
  sharpWillmoreForce CβM dM y + sharpSurfaceTensionForce CγM dM y -
    ⟪gradient (sharpCouplingIntCortex S c dC ρa) y, gradient dM y⟫ • gradient dM y +
    (PhaseField.extMeanCurv dM y * sharpCouplingIntCortex S c dC ρa y) • gradient dM y
theorem sharpMembrJumpRHS_def (CβM CγM : ℝ) (S : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dM dC ρa : E3 → ℝ) (y : E3) :
    sharpMembrJumpRHS CβM CγM S c dM dC ρa y =
      sharpWillmoreForce CβM dM y + sharpSurfaceTensionForce CγM dM y -
        ⟪gradient (sharpCouplingIntCortex S c dC ρa) y, gradient dM y⟫ • gradient dM y +
        (PhaseField.extMeanCurv dM y * sharpCouplingIntCortex S c dC ρa y) •
          gradient dM y := rfl

/-- Right-hand side of the sharp-interface normal stress jump $-\llbracket \mathbb{T}\nu \rrbracket$
on the cell cortex $\Sigma$, assembling bending, surface tension, and all five linker-coupling
normal and tangential contributions. -/
noncomputable def sharpCortexJumpRHS (CβC CγC : ℝ) (G : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (x : E3) : E3 :=
  let CM := sharpCouplingIntMembr G c dC ρa
  let dCMdρ : E3 → ℝ := fun z ↦
    ∫ y in G, deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂(μHE[2] : Measure E3)
  let gradνCM : E3 → E3 := fun z ↦
    ∫ y in G, gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂(μHE[2] : Measure E3)
  sharpWillmoreForce CβC dC x + sharpSurfaceTensionForce CγC dC x -
    ⟪gradient CM x, gradient dC x⟫ • gradient dC x +
    (PhaseField.extMeanCurv dC x * CM x) • gradient dC x -
    (dCMdρ x * PhaseField.extMeanCurv dC x * ρa x) • gradient dC x -
    ρa x • EuclideanGeometry.tangentialGrad dC dCMdρ x -
    EuclideanGeometry.tangentialDiv dC gradνCM x • gradient dC x -
    (PhaseField.extMeanCurv dC x * ⟪gradνCM x, gradient dC x⟫) • gradient dC x
theorem sharpCortexJumpRHS_def (CβC CγC : ℝ) (G : Set E3) (c : E3 → E3 → ℝ → E3 → ℝ)
    (dC ρa : E3 → ℝ) (x : E3) :
    sharpCortexJumpRHS CβC CγC G c dC ρa x =
      sharpWillmoreForce CβC dC x + sharpSurfaceTensionForce CγC dC x -
        ⟪gradient (sharpCouplingIntMembr G c dC ρa) x, gradient dC x⟫ • gradient dC x +
        (PhaseField.extMeanCurv dC x * sharpCouplingIntMembr G c dC ρa x) • gradient dC x -
        ((∫ y in G, deriv (fun r ↦ c x y r (gradient dC x)) (ρa x) ∂(μHE[2] : Measure E3)) *
          PhaseField.extMeanCurv dC x * ρa x) • gradient dC x -
        ρa x • EuclideanGeometry.tangentialGrad dC
          (fun z ↦ ∫ y in G,
            deriv (fun r ↦ c z y r (gradient dC z)) (ρa z) ∂(μHE[2] : Measure E3)) x -
        EuclideanGeometry.tangentialDiv dC
          (fun z ↦ ∫ y in G,
            gradient (fun ν ↦ c z y (ρa z) ν) (gradient dC z) ∂(μHE[2] : Measure E3)) x •
          gradient dC x -
        (PhaseField.extMeanCurv dC x *
          ⟪∫ y in G,
            gradient (fun ν ↦ c x y (ρa x) ν) (gradient dC x) ∂(μHE[2] : Measure E3),
            gradient dC x⟫) • gradient dC x := rfl

/-- Bulk incompressible Navier–Stokes system on $\Omega \setminus (\Gamma \cup \Sigma)$ at $t$. -/
def IsSharpBulkNavierStokes (Ω G S : Set E3) (ρ η : ℝ)
    (v : ℝ → E3 → E3) (p : ℝ → E3 → ℝ) (t : ℝ) : Prop :=
  (∀ x ∈ Ω \ (G ∪ S),
    ρ • convectiveAccel v t x - PhaseField.matrixDiv (cauchyStress η (v t) (p t)) x = 0) ∧
    IsIncompressibleOn (Ω \ (G ∪ S)) (v t)

@[simp, grind =]
theorem isSharpBulkNavierStokes_iff (Ω G S : Set E3) (ρ η : ℝ)
    (v : ℝ → E3 → E3) (p : ℝ → E3 → ℝ) (t : ℝ) :
    IsSharpBulkNavierStokes Ω G S ρ η v p t ↔
      (∀ x ∈ Ω \ (G ∪ S),
        ρ • convectiveAccel v t x - PhaseField.matrixDiv (cauchyStress η (v t) (p t)) x = 0) ∧
        IsIncompressibleOn (Ω \ (G ∪ S)) (v t) := Iff.rfl

/-- Zero velocity jump $\llbracket v \rrbracket_S = 0$ across a signed-distance hypersurface
$S = \{d = 0\}$, expressed via equality of one-sided normal-ray limits from $d > 0$ and $d < 0$. -/
def HasNoVelocityJump (S : Set E3) (d : E3 → ℝ) (v : E3 → E3) : Prop :=
  ∀ x ∈ S,
    Tendsto (fun s : ℝ ↦ v (EuclideanGeometry.normalRay d x s)) (𝓝[>] (0 : ℝ)) (𝓝 (v x)) ∧
    Tendsto (fun s : ℝ ↦ v (EuclideanGeometry.normalRay d x s)) (𝓝[<] (0 : ℝ)) (𝓝 (v x))

@[simp, grind =]
theorem hasNoVelocityJump_iff (S : Set E3) (d : E3 → ℝ) (v : E3 → E3) :
    HasNoVelocityJump S d v ↔
      ∀ x ∈ S,
        Tendsto (fun s : ℝ ↦ v (EuclideanGeometry.normalRay d x s)) (𝓝[>] (0 : ℝ)) (𝓝 (v x)) ∧
        Tendsto (fun s : ℝ ↦ v (EuclideanGeometry.normalRay d x s)) (𝓝[<] (0 : ℝ)) (𝓝 (v x)) :=
  Iff.rfl

/-- Kinematic normal-velocity evolution condition $\langle v, \nabla d \rangle = V_\nu$
(equivalently $\partial_t d + v \cdot \nabla d = 0$) on $S$ at time $t$. -/
def IsNormalVelocityEvolution (S : Set E3) (d : ℝ → E3 → ℝ) (v : ℝ → E3 → E3) (t : ℝ) : Prop :=
  ∀ x ∈ S, ⟪v t x, gradient (d t) x⟫ = PhaseField.normalVelocity d t x

@[simp, grind =]
theorem isNormalVelocityEvolution_iff (S : Set E3) (d : ℝ → E3 → ℝ) (v : ℝ → E3 → E3) (t : ℝ) :
    IsNormalVelocityEvolution S d v t ↔
      ∀ x ∈ S, ⟪v t x, gradient (d t) x⟫ = PhaseField.normalVelocity d t x := Iff.rfl

/-- Equivalence between `IsNormalVelocityEvolution` and the Hamilton–Jacobi level-set
transport equation $\partial_t d + \langle v, \nabla d \rangle = 0$. -/
theorem isNormalVelocityEvolution_iff_hamiltonJacobi (S : Set E3) (d : ℝ → E3 → ℝ)
    (v : ℝ → E3 → E3) (t : ℝ) :
    IsNormalVelocityEvolution S d v t ↔
      ∀ x ∈ S, deriv (fun s ↦ d s x) t + ⟪v t x, gradient (d t) x⟫ = 0 := by
  simp only [isNormalVelocityEvolution_iff, PhaseField.normalVelocity_def]
  refine forall₂_congr fun x _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sharp-interface surface reaction–diffusion equation for a linker species density $u$ on the
evolving cortex $\Sigma = \{d_\Sigma(t) = 0\}$ at time $t$. -/
def IsSharpSpeciesEvolution (S : Set E3) (D : ℝ) (dC : ℝ → E3 → ℝ)
    (v : ℝ → E3 → E3) (u : ℝ → E3 → ℝ) (R : E3 → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ S,
    deriv (fun s ↦ u s x) t -
        PhaseField.extMeanCurv (dC t) x * ⟪v t x, gradient (dC t) x⟫ * u t x -
        EuclideanGeometry.tangentialDiv (dC t) (fun y ↦ D • gradient (u t) y) x +
        EuclideanGeometry.tangentialDiv (dC t)
          (fun y ↦ u t y • EuclideanGeometry.matVecMul
            (EuclideanGeometry.tangentProjMatrix (dC t) y) (v t y)) x = R x

@[simp, grind =]
theorem isSharpSpeciesEvolution_iff (S : Set E3) (D : ℝ) (dC : ℝ → E3 → ℝ)
    (v : ℝ → E3 → E3) (u : ℝ → E3 → ℝ) (R : E3 → ℝ) (t : ℝ) :
    IsSharpSpeciesEvolution S D dC v u R t ↔
      ∀ x ∈ S,
        deriv (fun s ↦ u s x) t -
            PhaseField.extMeanCurv (dC t) x * ⟪v t x, gradient (dC t) x⟫ * u t x -
            EuclideanGeometry.tangentialDiv (dC t) (fun y ↦ D • gradient (u t) y) x +
            EuclideanGeometry.tangentialDiv (dC t)
              (fun y ↦ u t y • EuclideanGeometry.matVecMul
                (EuclideanGeometry.tangentProjMatrix (dC t) y) (v t y)) x = R x := Iff.rfl

end SharpInterfacePDE

/-! ### 5. Non-degenerate curved-surface intended-domain witness: concentric spheres -/

section ConcentricSpheresWitness

private lemma hasGradientAt_comp_hasDerivAt {g : ℝ → ℝ} {f : E3 → ℝ} {g' : ℝ} {f' x : E3}
    (hg : HasDerivAt g g' (f x)) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ g (f y)) (g' • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have hcomp : HasFDerivAt (fun y ↦ g (f y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp
        (InnerProductSpace.toDual ℝ E3 f')) x := hg.hasFDerivAt.comp x hf
  refine hcomp.congr_fderiv ?_
  ext v; simp [map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

/-- The open $(1/4)$-tubular neighborhoods of the concentric cortex sphere $S(0, 1)$ and membrane
sphere $S(0, 2)$ in $\mathbb{R}^3$ are disjoint. -/
theorem concentricSpheres_tubes_disjoint :
    Disjoint
      (EuclideanGeometry.openTube (EuclideanGeometry.sphereSignedDist (d := 3) 1) (1 / 4 : ℝ))
      (EuclideanGeometry.openTube (EuclideanGeometry.sphereSignedDist (d := 3) 2) (1 / 4 : ℝ)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  rw [EuclideanGeometry.mem_openTube_iff, EuclideanGeometry.sphereSignedDist_apply] at h1 h2
  linarith [abs_lt.mp h1, abs_lt.mp h2]

private lemma gradient_optimalProfile_comp_sphereSignedDist (R ε : ℝ) {x : E3} (hx : x ≠ 0) :
    gradient (fun y : E3 ↦ PhaseField.optimalProfile (EuclideanGeometry.sphereSignedDist R y / ε))
        x =
      (ε⁻¹ * PhaseField.optimalProfileDeriv (EuclideanGeometry.sphereSignedDist R x / ε)) •
        gradient (EuclideanGeometry.sphereSignedDist R) x := by
  have hd : HasGradientAt (EuclideanGeometry.sphereSignedDist R)
      (gradient (EuclideanGeometry.sphereSignedDist R) x) x := by
    rw [EuclideanGeometry.gradient_sphereSignedDist R hx]
    exact EuclideanGeometry.hasGradientAt_sphereSignedDist R hx
  have hdiv : HasDerivAt (fun r : ℝ ↦ r / ε) ε⁻¹ (EuclideanGeometry.sphereSignedDist R x) := by
    simpa using (hasDerivAt_id' (EuclideanGeometry.sphereSignedDist R x)).div_const ε
  have hg : HasDerivAt (fun r : ℝ ↦ PhaseField.optimalProfile (r / ε))
      (ε⁻¹ * PhaseField.optimalProfileDeriv (EuclideanGeometry.sphereSignedDist R x / ε))
      (EuclideanGeometry.sphereSignedDist R x) := by
    have hcomp := (PhaseField.hasDerivAt_optimalProfile
      (EuclideanGeometry.sphereSignedDist R x / ε)).comp (EuclideanGeometry.sphereSignedDist R x)
      hdiv
    exact hcomp.congr_deriv (mul_comm _ _)
  exact (hasGradientAt_comp_hasDerivAt hg hd).gradient

/-- For the concentric-sphere optimal-profile membrane phase field
$\phi_\varepsilon(x) = q((\|x\| - 2)/\varepsilon)$ with $\varepsilon > 0$ and $x \ne 0$, the diffuse
unit normal agrees identically with the exact outward radial unit normal $\nabla d_\Gamma(x) =
\|x\|^{-1} x$. -/
theorem concentricSpheres_pfUnitNormal {ε : ℝ} (hε : 0 < ε) {x : E3} (hx : x ≠ 0) :
    pfUnitNormal (fun y : E3 ↦
        PhaseField.optimalProfile (EuclideanGeometry.sphereSignedDist 2 y / ε)) x =
      gradient (EuclideanGeometry.sphereSignedDist 2) x ∧
    gradient (EuclideanGeometry.sphereSignedDist 2) x = ‖x‖⁻¹ • x := by
  have hgrad := gradient_optimalProfile_comp_sphereSignedDist 2 ε hx
  have hnorm_d : ‖gradient (EuclideanGeometry.sphereSignedDist 2) x‖ = 1 :=
    (EuclideanGeometry.isEikonalOn_sphereSignedDist 2).2 x hx
  have hc_pos : 0 < ε⁻¹ *
      PhaseField.optimalProfileDeriv (EuclideanGeometry.sphereSignedDist 2 x / ε) :=
    mul_pos (inv_pos.mpr hε) (PhaseField.optimalProfileDeriv_pos _)
  refine ⟨?_, EuclideanGeometry.gradient_sphereSignedDist 2 hx⟩
  rw [pfUnitNormal_def, hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hnorm_d, mul_one,
    smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]

/-- For the concentric-sphere optimal-profile phase field
$\phi_\varepsilon(x) = q((\|x\| - 2)/\varepsilon)$ with $\varepsilon > 0$ and $x \ne 0$, the
Ginzburg–Landau chemical potential evaluates exactly to $q'(d_\Gamma(x)/\varepsilon)\cdot
(-2 / \|x\|)$. -/
theorem concentricSpheres_glChemPot {ε : ℝ} (hε : 0 < ε) {x : E3} (hx : x ≠ 0) :
    glChemPot ε (fun y : E3 ↦
        PhaseField.optimalProfile (EuclideanGeometry.sphereSignedDist 2 y / ε)) x =
      PhaseField.optimalProfileDeriv (EuclideanGeometry.sphereSignedDist 2 x / ε) *
        (-2 / ‖x‖) := by
  let dM : E3 → ℝ := EuclideanGeometry.sphereSignedDist 2
  have hgrad_ev : gradient (fun y : E3 ↦ PhaseField.optimalProfile (dM y / ε)) =ᶠ[𝓝 x]
      fun y : E3 ↦ (ε⁻¹ * PhaseField.optimalProfileDeriv (dM y / ε)) • gradient dM y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact gradient_optimalProfile_comp_sphereSignedDist 2 ε hy
  have hgrad_d_diff : DifferentiableAt ℝ (gradient dM) x := by
    have hev : gradient dM =ᶠ[𝓝 x] fun y : E3 ↦ ‖y‖⁻¹ • y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact EuclideanGeometry.gradient_sphereSignedDist 2 hy
    exact (((differentiableAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
      differentiableAt_id).congr_of_eventuallyEq hev
  have hc_grad : HasGradientAt (fun y : E3 ↦ ε⁻¹ * PhaseField.optimalProfileDeriv (dM y / ε))
      (((ε⁻¹) ^ 2 * PhaseField.optimalProfileDeriv2 (dM x / ε)) • gradient dM x) x := by
    have hd : HasGradientAt dM (gradient dM x) x := by
      rw [EuclideanGeometry.gradient_sphereSignedDist 2 hx]
      exact EuclideanGeometry.hasGradientAt_sphereSignedDist 2 hx
    have hdiv : HasDerivAt (fun r : ℝ ↦ r / ε) ε⁻¹ (dM x) := by
      simpa using (hasDerivAt_id' (dM x)).div_const ε
    have hg : HasDerivAt (fun r : ℝ ↦ ε⁻¹ * PhaseField.optimalProfileDeriv (r / ε))
        ((ε⁻¹) ^ 2 * PhaseField.optimalProfileDeriv2 (dM x / ε)) (dM x) := by
      have hcomp := ((PhaseField.hasDerivAt_optimalProfileDeriv (dM x / ε)).comp (dM x)
        hdiv).const_mul ε⁻¹
      exact hcomp.congr_deriv (by ring)
    exact hasGradientAt_comp_hasDerivAt
      (g := fun r : ℝ ↦ ε⁻¹ * PhaseField.optimalProfileDeriv (r / ε)) hg hd
  have hdiv_ev : PhaseField.euclideanLaplacian
        (fun y : E3 ↦ PhaseField.optimalProfile (dM y / ε)) x =
      EuclideanGeometry.euclideanDiv
        (fun y : E3 ↦ (ε⁻¹ * PhaseField.optimalProfileDeriv (dM y / ε)) • gradient dM y) x := by
    rw [PhaseField.euclideanLaplacian_def, EuclideanGeometry.euclideanDiv_def,
      EuclideanGeometry.euclideanDiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (fun y ↦ gradient (fun z : E3 ↦ PhaseField.optimalProfile (dM z / ε)) y i) =ᶠ[𝓝 x]
        fun y ↦ ((ε⁻¹ * PhaseField.optimalProfileDeriv (dM y / ε)) • gradient dM y) i :=
      hgrad_ev.mono fun y hy ↦ congrArg (fun v : E3 ↦ v i) hy
    rw [hi.fderiv_eq]
  have hnorm_d : ‖gradient dM x‖ = 1 :=
    (EuclideanGeometry.isEikonalOn_sphereSignedDist 2).2 x hx
  have hlap : PhaseField.euclideanLaplacian
        (fun y : E3 ↦ PhaseField.optimalProfile (dM y / ε)) x =
      (ε⁻¹) ^ 2 * PhaseField.optimalProfileDeriv2 (dM x / ε) -
        ε⁻¹ * PhaseField.optimalProfileDeriv (dM x / ε) * (-2 / ‖x‖) := by
    rw [hdiv_ev, EuclideanGeometry.euclideanDiv_smul hc_grad.differentiableAt hgrad_d_diff,
      hc_grad.gradient, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_d, one_pow,
      mul_one, ← PhaseField.euclideanLaplacian_def,
      ← neg_neg (PhaseField.euclideanLaplacian dM x),
      ← PhaseField.extMeanCurv_eq_neg_euclideanLaplacian,
      PhaseField.extMeanCurv_sphereSignedDist 2 hx]
    ring
  rw [glChemPot_def, hlap, PhaseField.optimalProfile_ode]
  field_simp [hε.ne']; ring

/-- For the concentric-sphere optimal-profile phase field
$\phi_\varepsilon(x) = q((\|x\| - 2)/\varepsilon)$ with $\varepsilon > 0$ and $x \ne 0$, the
Ginzburg–Landau energy density satisfies exact pointwise equipartition
$g_\varepsilon(\phi_\varepsilon)(x) = \varepsilon^{-1} (q'(d_\Gamma(x)/\varepsilon))^2$. -/
theorem concentricSpheres_glEnergyDensity {ε : ℝ} (hε : 0 < ε) {x : E3} (hx : x ≠ 0) :
    glEnergyDensity ε (fun y : E3 ↦
        PhaseField.optimalProfile (EuclideanGeometry.sphereSignedDist 2 y / ε)) x =
      ε⁻¹ * PhaseField.optimalProfileDeriv (EuclideanGeometry.sphereSignedDist 2 x / ε) ^ 2 := by
  have hgrad := gradient_optimalProfile_comp_sphereSignedDist 2 ε hx
  have hnorm_d : ‖gradient (EuclideanGeometry.sphereSignedDist 2) x‖ = 1 :=
    (EuclideanGeometry.isEikonalOn_sphereSignedDist 2).2 x hx
  have hqp : 0 < PhaseField.optimalProfileDeriv (EuclideanGeometry.sphereSignedDist 2 x / ε) :=
    PhaseField.optimalProfileDeriv_pos _
  rw [glEnergyDensity_def, hgrad, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr hε) hqp), hnorm_d, mul_one,
    ← PhaseField.half_optimalProfileDeriv_sq_eq_doubleWell]
  field_simp [hε.ne']; ring

/-- On every sphere of radius $R > 0$ in $\mathbb{R}^3$ (at any $x \ne 0$), the extended mean
curvature $H = -2/\|x\|$ and Gaussian curvature $K = 1/\|x\|^2$ satisfy $\Delta_S H = 0$,
$H^2 - 4K = 0$, and hence the sharp-interface Willmore bending force vanishes identically. -/
theorem concentricSpheres_willmoreForce_zero (C R : ℝ) {x : E3} (hx : x ≠ 0) :
    sharpWillmoreForce C (EuclideanGeometry.sphereSignedDist R) x = 0 := by
  let d : E3 → ℝ := EuclideanGeometry.sphereSignedDist R
  have htan_ev : EuclideanGeometry.tangentialGrad d (PhaseField.extMeanCurv d) =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hH_y : PhaseField.extMeanCurv d =ᶠ[𝓝 y] fun z : E3 ↦ -2 / ‖z‖ := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact PhaseField.extMeanCurv_sphereSignedDist R hz
    have hnorm_grad : HasGradientAt (fun z : E3 ↦ ‖z‖) (‖y‖⁻¹ • y) y :=
      (EuclideanGeometry.hasGradientAt_sphereSignedDist 0 hy).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)
    have hdiv : HasDerivAt (fun r : ℝ ↦ -2 / r) (2 / ‖y‖ ^ 2) ‖y‖ := by
      convert (hasDerivAt_const ‖y‖ (-2 : ℝ)).fun_div (hasDerivAt_id' ‖y‖)
        (norm_ne_zero_iff.mpr hy) using 1; ring
    have hg_eq : gradient (PhaseField.extMeanCurv d) y = (2 / ‖y‖ ^ 2) • gradient d y := by
      rw [hH_y.gradient_eq, (hasGradientAt_comp_hasDerivAt hdiv hnorm_grad).gradient,
        EuclideanGeometry.gradient_sphereSignedDist R hy]
    have hnorm_d : ‖gradient d y‖ = 1 :=
      (EuclideanGeometry.isEikonalOn_sphereSignedDist R).2 y hy
    rw [EuclideanGeometry.tangentialGrad_def, hg_eq, EuclideanGeometry.matVecMul_smul,
      EuclideanGeometry.matVecMul_tangentProjMatrix_gradient_eq_zero hnorm_d, smul_zero]; rfl
  have hlap0 : EuclideanGeometry.surfaceLaplacian d (PhaseField.extMeanCurv d) x = 0 := by
    rw [EuclideanGeometry.surfaceLaplacian_def, EuclideanGeometry.euclideanDiv_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (fun y ↦ EuclideanGeometry.tangentialGrad d (PhaseField.extMeanCurv d) y i) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := htan_ev.mono fun y hy ↦ congrArg (fun v : E3 ↦ v i) hy
    rw [hi.fderiv_eq, fderiv_const_apply]; simp
  rw [sharpWillmoreForce_def, hlap0, PhaseField.extMeanCurv_sphereSignedDist R hx,
    PhaseField.extGaussCurv_sphereSignedDist R hx]
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hzero : 2 * (0 : ℝ) + -2 / ‖x‖ * ((-2 / ‖x‖) ^ 2 - 4 * (1 / ‖x‖ ^ 2)) = 0 := by
    field_simp [hne]; ring
  rw [hzero, mul_zero, zero_smul]

end ConcentricSpheresWitness

end Papers.arxiv_2302_04612
