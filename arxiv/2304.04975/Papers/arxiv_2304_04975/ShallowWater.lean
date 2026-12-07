module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v2), https://arxiv.org/abs/2304.04975v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ShallowWater
public import PaperLib.Analysis.RotationalWaterWaves.StreamFormulation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Nonlinear Shallow Water Equations on a Plane Sloping Beach

This module formalizes the one-dimensional nonlinear shallow water equations (SWE) on a plane
sloping beach from Section 2 of Rybkin, Pelinovsky, and Palmer (`arXiv:2304.04975v2`), together
with the total perturbed water depth, conservative divergence equivalence, bridge to the canonical
Saint-Venant operators in `PDE.ShallowWater`, dimensional scaling, moving shoreline trajectory and
kinematic shoreline velocity identity on open and closed time intervals, standard initial data, and
exact accelerating planar-slope wave witnesses.

## Main declarations

* `totalDepth`, `wetDomain`, `isOpen_wetDomain`: total perturbed water depth
  $H(x, t) = x + \eta(x, t)$ and the wet region $H(x, t) > 0$.
* `IsShallowWaterSolution`, `hasDerivAt_totalDepth_mul`, `curriedPartialX_totalDepth_mul`,
  `continuity_eq_iff_hasDerivAt`, `continuity_eq_iff_curriedPartialX`,
  `isShallowWaterSolution_iff_pdeShallowWater`, `IsShallowWaterSolution.pdeShallowWater`:
  dimensionless $1+1$ nonlinear shallow water system, equivalence with divergence form, and
  bridge to `PDE.ShallowWater`.
* `dimensionalX`, `dimensionalT`, `dimensionalEta`, `dimensionalU`,
  `IsDimensionalShallowWaterSolution`, `isDimensionalShallowWaterSolution_iff`: dimensional
  rescaling with typical depth $H_0 > 0$, beach slope $\alpha > 0$, and gravity $g > 0$.
* `IsShorelineTrajectory`, `shoreline_slope_relation`, `shoreline_velocity_eq_flow`,
  `shoreline_velocity_eq_flow_of_isOpen`, `shoreline_slope_relation_of_Icc`,
  `shoreline_velocity_eq_flow_of_Icc`: moving wet/dry shoreline $x_0(t) + \eta(x_0(t), t) = 0$
  and equality of shoreline velocity $x_0'(t)$ with flow velocity $u(x_0(t), t)$.
* `HasStandardInitialData`, `affineBeachEta`, `affineBeachU`, `affineBeachShoreline`,
  `isShallowWaterSolution_affineBeach`: standard initial conditions at $t = 0$ and exact
  accelerating planar-wave solutions.

## Source correspondence

* `RybkinetalAML2023.tex` (`arXiv:2304.04975v2`, Section 2):
  * `\label{Fig:1}`: `totalDepth`, `wetDomain`, `isOpen_wetDomain`.
  * `\label{SWE1}`: `IsShallowWaterSolution`, `hasDerivAt_totalDepth_mul`,
    `curriedPartialX_totalDepth_mul`, `continuity_eq_iff_hasDerivAt`,
    `continuity_eq_iff_curriedPartialX`, `IsShallowWaterSolution.hasDerivAt_flux`,
    `IsShallowWaterSolution.continuity_div`, `isShallowWaterSolution_iff_pdeShallowWater`.
  * Dimensional scaling (lines 153-159): `dimensionalX`, `dimensionalT`, `dimensionalEta`,
    `dimensionalU`, `IsDimensionalShallowWaterSolution`, `isDimensionalShallowWaterSolution_iff`.
  * `\label{shoreline}`: `IsShorelineTrajectory`, `shoreline_slope_relation`,
    `shoreline_velocity_eq_flow`, `shoreline_velocity_eq_flow_of_isOpen`,
    `shoreline_slope_relation_of_Icc`, `shoreline_velocity_eq_flow_of_Icc`.
  * `\label{IC1}`: `HasStandardInitialData`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2304_04975

open Filter Set
open scoped Topology

/-! ### Total Perturbed Water Depth and Wet Region -/

section TotalDepth

/-- Total perturbed water depth $H(x, t) = x + \eta(x, t)$ over an unperturbed plane sloping
beach of unit dimensionless slope, where $\eta(x, t)$ is the free-surface elevation over $z = 0$
and $x$ is directed offshore. -/
def totalDepth (η : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := x + η x t

/-- Function-level unfolding of `totalDepth`. -/
lemma totalDepth_def (η : ℝ → ℝ → ℝ) : totalDepth η = fun x t ↦ x + η x t := rfl

/-- Pointwise evaluation of `totalDepth`. -/
@[simp, grind =]
lemma totalDepth_apply (η : ℝ → ℝ → ℝ) (x t : ℝ) : totalDepth η x t = x + η x t := rfl

/-- Wet spacetime region $\{(x, t) \in \mathbb{R}^2 : x + \eta(x, t) > 0\}$ where the total
perturbed water depth is strictly positive. -/
def wetDomain (η : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < totalDepth η p.1 p.2}

/-- Definitional set formula for `wetDomain`. -/
lemma wetDomain_def (η : ℝ → ℝ → ℝ) : wetDomain η = {p | 0 < totalDepth η p.1 p.2} := rfl

/-- Membership characterization of `wetDomain`. -/
@[simp, grind =]
lemma mem_wetDomain_iff {η : ℝ → ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ wetDomain η ↔ 0 < p.1 + η p.1 p.2 := Iff.rfl

/-- When the free-surface elevation $\eta$ is jointly continuous on $\mathbb{R}^2$, the wet
region $\{x + \eta(x, t) > 0\}$ is open. -/
theorem isOpen_wetDomain {η : ℝ → ℝ → ℝ} (hη : Continuous (Function.uncurry η)) :
    IsOpen (wetDomain η) :=
  isOpen_lt continuous_const (continuous_fst.add hη)

end TotalDepth

/-! ### Dimensionless Nonlinear Shallow Water Equations -/

section ShallowWaterEquations

/-- Classical solution predicate for the dimensionless $1+1$ nonlinear shallow water system on
$\Omega \subseteq \mathbb{R}^2$: at every $(x, t) \in \Omega$, $\eta$ and $u$ admit spatial and
temporal partial derivatives and satisfy the continuity equation
$\partial_t \eta + (x + \eta)\partial_x u + (1 + \partial_x \eta) u = 0$ and the momentum
equation $\partial_t u + u \partial_x u + \partial_x \eta = 0$. -/
def IsShallowWaterSolution (η u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun x' ↦ η x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun t' ↦ η p.1 t') p.2 ∧
    DifferentiableAt ℝ (fun x' ↦ u x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun t' ↦ u p.1 t') p.2 ∧
    curriedPartialY η p.1 p.2 + (p.1 + η p.1 p.2) * curriedPartialX u p.1 p.2 +
      (1 + curriedPartialX η p.1 p.2) * u p.1 p.2 = 0 ∧
    curriedPartialY u p.1 p.2 + u p.1 p.2 * curriedPartialX u p.1 p.2 +
      curriedPartialX η p.1 p.2 = 0

/-- Definitional unfolding of `IsShallowWaterSolution`. -/
@[simp, grind =]
lemma isShallowWaterSolution_iff {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsShallowWaterSolution η u Ω ↔
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun x' ↦ η x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun t' ↦ η p.1 t') p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ u x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun t' ↦ u p.1 t') p.2 ∧
        curriedPartialY η p.1 p.2 + (p.1 + η p.1 p.2) * curriedPartialX u p.1 p.2 +
          (1 + curriedPartialX η p.1 p.2) * u p.1 p.2 = 0 ∧
        curriedPartialY u p.1 p.2 + u p.1 p.2 * curriedPartialX u p.1 p.2 +
          curriedPartialX η p.1 p.2 = 0 := Iff.rfl

/-- Spatial differentiability of $\eta(\cdot, t)$ at $(x, t) \in \Omega$ for a shallow water
solution. -/
theorem IsShallowWaterSolution.differentiableAt_eta_x {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun x' ↦ η x' p.2) p.1 := (h p hp).1

/-- Temporal differentiability of $\eta(x, \cdot)$ at $(x, t) \in \Omega$ for a shallow water
solution. -/
theorem IsShallowWaterSolution.differentiableAt_eta_t {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun t' ↦ η p.1 t') p.2 := (h p hp).2.1

/-- Spatial differentiability of $u(\cdot, t)$ at $(x, t) \in \Omega$ for a shallow water
solution. -/
theorem IsShallowWaterSolution.differentiableAt_u_x {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun x' ↦ u x' p.2) p.1 := (h p hp).2.2.1

/-- Temporal differentiability of $u(x, \cdot)$ at $(x, t) \in \Omega$ for a shallow water
solution. -/
theorem IsShallowWaterSolution.differentiableAt_u_t {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun t' ↦ u p.1 t') p.2 := (h p hp).2.2.2.1

/-- Expanded continuity equation $\partial_t \eta + (x + \eta)\partial_x u +
(1 + \partial_x \eta)u = 0$ at $(x, t) \in \Omega$. -/
theorem IsShallowWaterSolution.continuity {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    curriedPartialY η p.1 p.2 + (p.1 + η p.1 p.2) * curriedPartialX u p.1 p.2 +
      (1 + curriedPartialX η p.1 p.2) * u p.1 p.2 = 0 := (h p hp).2.2.2.2.1

/-- Nonlinear momentum equation $\partial_t u + u \partial_x u + \partial_x \eta = 0$ at
$(x, t) \in \Omega$. -/
theorem IsShallowWaterSolution.momentum {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    curriedPartialY u p.1 p.2 + u p.1 p.2 * curriedPartialX u p.1 p.2 +
      curriedPartialX η p.1 p.2 = 0 := (h p hp).2.2.2.2.2

/-- Restriction of a shallow water solution to a subset $\Omega' \subseteq \Omega$. -/
theorem IsShallowWaterSolution.mono {η u : ℝ → ℝ → ℝ} {Ω Ω' : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) (hsub : Ω' ⊆ Ω) :
    IsShallowWaterSolution η u Ω' := fun p hp ↦ h p (hsub hp)

/-- Product-rule spatial derivative of the mass flux $(x' + \eta(x', t)) u(x', t)$ at $x$. -/
theorem hasDerivAt_totalDepth_mul {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hηx : DifferentiableAt ℝ (fun x' ↦ η x' t) x)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x) :
    HasDerivAt (fun x' ↦ (x' + η x' t) * u x' t)
      ((x + η x t) * curriedPartialX u x t + (1 + curriedPartialX η x t) * u x t) x := by
  have hdepth : HasDerivAt (fun x' ↦ x' + η x' t) (1 + curriedPartialX η x t) x :=
    (hasDerivAt_id x).add hηx.hasDerivAt
  convert hdepth.mul hux.hasDerivAt using 1
  simp only [curriedPartialX_apply]; ring

/-- Spatial partial derivative $\partial_x [(x + \eta) u]$ expanded via the product rule. -/
theorem curriedPartialX_totalDepth_mul {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hηx : DifferentiableAt ℝ (fun x' ↦ η x' t) x)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x) :
    curriedPartialX (fun x' t' ↦ totalDepth η x' t' * u x' t') x t =
      (x + η x t) * curriedPartialX u x t + (1 + curriedPartialX η x t) * u x t :=
  (hasDerivAt_totalDepth_mul hηx hux).deriv

/-- Equivalence between the product-rule expanded continuity equation and the conservative
divergence derivative `HasDerivAt (fun x' ↦ (x' + η x' t) * u x' t) (-∂_t η(x, t)) x`. -/
theorem continuity_eq_iff_hasDerivAt {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hηx : DifferentiableAt ℝ (fun x' ↦ η x' t) x)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x) :
    curriedPartialY η x t + (x + η x t) * curriedPartialX u x t +
        (1 + curriedPartialX η x t) * u x t = 0 ↔
      HasDerivAt (fun x' ↦ (x' + η x' t) * u x' t) (-curriedPartialY η x t) x := by
  have hflux := hasDerivAt_totalDepth_mul hηx hux
  refine ⟨fun hcont ↦ ?_, fun hderiv ↦ by linarith [hflux.unique hderiv]⟩
  have hval : (x + η x t) * curriedPartialX u x t + (1 + curriedPartialX η x t) * u x t =
      -curriedPartialY η x t := by linarith
  rwa [hval] at hflux

/-- Equivalence between the expanded continuity equation and the conservative divergence form
$\partial_t \eta + \partial_x [(x + \eta) u] = 0$. -/
theorem continuity_eq_iff_curriedPartialX {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hηx : DifferentiableAt ℝ (fun x' ↦ η x' t) x)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x) :
    curriedPartialY η x t + (x + η x t) * curriedPartialX u x t +
        (1 + curriedPartialX η x t) * u x t = 0 ↔
      curriedPartialY η x t + curriedPartialX (fun x' t' ↦ (x' + η x' t') * u x' t') x t = 0 := by
  rw [curriedPartialX_apply (fun x' t' ↦ (x' + η x' t') * u x' t'),
    (hasDerivAt_totalDepth_mul hηx hux).deriv]
  constructor <;> intro h <;> linarith

/-- Conservative mass-flux derivative `HasDerivAt` along $x$ for a shallow water solution. -/
theorem IsShallowWaterSolution.hasDerivAt_flux {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasDerivAt (fun x' ↦ (x' + η x' p.2) * u x' p.2) (-curriedPartialY η p.1 p.2) p.1 :=
  (continuity_eq_iff_hasDerivAt (h.differentiableAt_eta_x hp) (h.differentiableAt_u_x hp)).mp
    (h.continuity hp)

/-- Conservative divergence continuity equation $\partial_t \eta + \partial_x [(x + \eta) u] = 0$
for a shallow water solution. -/
theorem IsShallowWaterSolution.continuity_div {η u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsShallowWaterSolution η u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    curriedPartialY η p.1 p.2 +
      curriedPartialX (fun x' t' ↦ (x' + η x' t') * u x' t') p.1 p.2 = 0 :=
  (continuity_eq_iff_curriedPartialX (h.differentiableAt_eta_x hp) (h.differentiableAt_u_x hp)).mp
    (h.continuity hp)

/-- Pointwise equivalence on `wetDomain η` between the shallow water equations in
`IsShallowWaterSolution` and the canonical conservative Saint-Venant balance laws in
`PDE.ShallowWater` with unit gravity $g = 1$, zero Manning friction $n = 0$, plane-beach
bathymetry $Z(x) = -x$, depth $h(t, x) = \mathrm{totalDepth}\ \eta\ x\ t$, and velocity
$u_{\mathrm{sw}}(t, x) = u(x, t)$. -/
theorem isShallowWaterSolution_iff_pdeShallowWater {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hwet : (x, t) ∈ wetDomain η)
    (hηx : DifferentiableAt ℝ (fun x' ↦ η x' t) x)
    (hηt : DifferentiableAt ℝ (fun t' ↦ η x t') t)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x)
    (hut : DifferentiableAt ℝ (fun t' ↦ u x t') t) :
    (curriedPartialY η x t + (x + η x t) * curriedPartialX u x t +
        (1 + curriedPartialX η x t) * u x t = 0 ∧
      curriedPartialY u x t + u x t * curriedPartialX u x t +
        curriedPartialX η x t = 0) ↔
      (deriv (fun s ↦ totalDepth η x s) t + deriv (fun y ↦ totalDepth η y t * u y t) x = 0 ∧
        deriv (fun s ↦ totalDepth η x s * u x s) t +
          deriv (fun y ↦ totalDepth η y t * u y t ^ 2 + (1 : ℝ) / 2 * totalDepth η y t ^ 2) x +
          1 * totalDepth η x t * deriv (fun y : ℝ ↦ -y) x = 0) := by
  let h : ℝ → ℝ → ℝ := fun s y ↦ totalDepth η y s
  let uSw : ℝ → ℝ → ℝ := fun s y ↦ u y s
  have hh_pos : 0 < h t x := hwet
  have hh_x : DifferentiableAt ℝ (h t) x := differentiableAt_id.add hηx
  have hh_x_deriv : deriv (h t) x = 1 + curriedPartialX η x t :=
    ((hasDerivAt_id x).add hηx.hasDerivAt).deriv
  have hh_t_deriv : deriv (fun s ↦ h s x) t = curriedPartialY η x t := by
    have hd := ((hasDerivAt_const t x).add hηt.hasDerivAt).deriv
    change deriv (fun s ↦ x + η x s) t = 0 + deriv (fun s ↦ η x s) t at hd
    simp only [h, totalDepth_apply, curriedPartialY_apply]
    linarith
  have hcont_iff :
      (curriedPartialY η x t + (x + η x t) * curriedPartialX u x t +
          (1 + curriedPartialX η x t) * u x t = 0) ↔
        (deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * uSw t y) x = 0) := by
    rw [PDE.ShallowWater.mass_continuity_eq_prim hh_x hux, hh_t_deriv, hh_x_deriv]
    simp only [h, uSw, totalDepth_apply, curriedPartialX_apply]
    constructor <;> intro hc <;> linarith
  have hmom_prim :
      curriedPartialY u x t + u x t * curriedPartialX u x t + curriedPartialX η x t =
        deriv (fun s ↦ uSw s x) t + uSw t x * deriv (uSw t) x +
          1 * (deriv (h t) x + deriv (fun y : ℝ ↦ -y) x) +
          1 * (0 : ℝ) ^ 2 / h t x ^ ((4 : ℝ) / 3) * |uSw t x| * uSw t x := by
    rw [hh_x_deriv, show deriv (fun y : ℝ ↦ -y) x = -1 by simp]
    simp only [uSw, curriedPartialY_apply, curriedPartialX_apply]; ring
  have hbal_eq : ∀ (hmass : deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * uSw t y) x = 0),
      deriv (fun s ↦ h s x * uSw s x) t +
          deriv (fun y ↦ h t y * uSw t y ^ 2 + (1 : ℝ) / 2 * h t y ^ 2) x +
          1 * h t x * deriv (fun y : ℝ ↦ -y) x =
        h t x * (curriedPartialY u x t + u x t * curriedPartialX u x t +
          curriedPartialX η x t) := by
    intro hmass
    have h0 := (PDE.ShallowWater.momentum_balance_eq_prim (g := 1) (n := 0)
      (Z := fun y ↦ -y) (Q := fun _ ↦ 0) hh_pos ((differentiableAt_const x).add hηt) hut hh_x hux
      differentiableAt_id.neg (differentiableAt_const 0) hmass (by simp)).2
    have hman0 : (1 : ℝ) * 0 ^ 2 / h t x ^ ((7 : ℝ) / 3) * |h t x * uSw t x| *
        (h t x * uSw t x) = 0 := by simp
    rwa [hman0, add_zero, ← hmom_prim] at h0
  refine ⟨fun ⟨hcont, hmom⟩ ↦ ⟨hcont_iff.mp hcont, by rw [hbal_eq (hcont_iff.mp hcont), hmom,
    mul_zero]⟩, fun ⟨hmass, hbal⟩ ↦ ⟨hcont_iff.mpr hmass,
    (mul_eq_zero.mp ((hbal_eq hmass).symm.trans hbal)).resolve_left hh_pos.ne'⟩⟩

/-- A shallow water solution on `wetDomain η` satisfies the conservative Saint-Venant mass
continuity and momentum balance equations in `PDE.ShallowWater` with unit gravity $g = 1$, zero
friction $n = 0$, and plane-beach bed $Z(x) = -x$. -/
theorem IsShallowWaterSolution.pdeShallowWater {η u : ℝ → ℝ → ℝ}
    (h : IsShallowWaterSolution η u (wetDomain η)) {x t : ℝ} (hwet : (x, t) ∈ wetDomain η) :
    deriv (fun s ↦ totalDepth η x s) t + deriv (fun y ↦ totalDepth η y t * u y t) x = 0 ∧
      deriv (fun s ↦ totalDepth η x s * u x s) t +
        deriv (fun y ↦ totalDepth η y t * u y t ^ 2 + (1 : ℝ) / 2 * totalDepth η y t ^ 2) x +
        1 * totalDepth η x t * deriv (fun y : ℝ ↦ -y) x = 0 :=
  (isShallowWaterSolution_iff_pdeShallowWater hwet (h.differentiableAt_eta_x hwet)
    (h.differentiableAt_eta_t hwet) (h.differentiableAt_u_x hwet)
    (h.differentiableAt_u_t hwet)).mp ⟨h.continuity hwet, h.momentum hwet⟩

end ShallowWaterEquations

/-! ### Dimensional Scaling Equivalence -/

section DimensionalScaling

/-- Dimensional offshore spatial coordinate $\widetilde{x} = (H_0 / \alpha) x$ for typical
height $H_0$ and beach slope $\alpha$. -/
def dimensionalX (H₀ α x : ℝ) : ℝ := (H₀ / α) * x

/-- Function-level unfolding of `dimensionalX`. -/
lemma dimensionalX_def (H₀ α : ℝ) : dimensionalX H₀ α = fun x ↦ (H₀ / α) * x := rfl

/-- Pointwise evaluation of `dimensionalX`. -/
@[simp, grind =]
lemma dimensionalX_apply (H₀ α x : ℝ) : dimensionalX H₀ α x = (H₀ / α) * x := rfl

/-- Dimensional time coordinate $\widetilde{t} = \sqrt{H_0 / g}\, t / \alpha$ for typical height
$H_0$, gravitational acceleration $g$, and beach slope $\alpha$. -/
def dimensionalT (H₀ g α t : ℝ) : ℝ := Real.sqrt (H₀ / g) * t / α

/-- Function-level unfolding of `dimensionalT`. -/
lemma dimensionalT_def (H₀ g α : ℝ) :
    dimensionalT H₀ g α = fun t ↦ Real.sqrt (H₀ / g) * t / α := rfl

/-- Pointwise evaluation of `dimensionalT`. -/
@[simp, grind =]
lemma dimensionalT_apply (H₀ g α t : ℝ) :
    dimensionalT H₀ g α t = Real.sqrt (H₀ / g) * t / α := rfl

/-- Dimensional free-surface elevation $\widetilde{\eta}(\widetilde{x}, \widetilde{t}) =
H_0 \eta((\alpha / H_0)\widetilde{x}, \alpha \sqrt{g / H_0}\,\widetilde{t})$. -/
def dimensionalEta (H₀ g α : ℝ) (η : ℝ → ℝ → ℝ) (xDim tDim : ℝ) : ℝ :=
  H₀ * η ((α / H₀) * xDim) (α * Real.sqrt (g / H₀) * tDim)

/-- Function-level unfolding of `dimensionalEta`. -/
lemma dimensionalEta_def (H₀ g α : ℝ) (η : ℝ → ℝ → ℝ) :
    dimensionalEta H₀ g α η =
      fun xDim tDim ↦ H₀ * η ((α / H₀) * xDim) (α * Real.sqrt (g / H₀) * tDim) := rfl

/-- Pointwise evaluation of `dimensionalEta`. -/
@[simp, grind =]
lemma dimensionalEta_apply (H₀ g α : ℝ) (η : ℝ → ℝ → ℝ) (xDim tDim : ℝ) :
    dimensionalEta H₀ g α η xDim tDim =
      H₀ * η ((α / H₀) * xDim) (α * Real.sqrt (g / H₀) * tDim) := rfl

/-- Dimensional depth-averaged flow velocity $\widetilde{u}(\widetilde{x}, \widetilde{t}) =
\sqrt{H_0 g}\, u((\alpha / H_0)\widetilde{x}, \alpha \sqrt{g / H_0}\,\widetilde{t})$. -/
def dimensionalU (H₀ g α : ℝ) (u : ℝ → ℝ → ℝ) (xDim tDim : ℝ) : ℝ :=
  Real.sqrt (H₀ * g) * u ((α / H₀) * xDim) (α * Real.sqrt (g / H₀) * tDim)

/-- Function-level unfolding of `dimensionalU`. -/
lemma dimensionalU_def (H₀ g α : ℝ) (u : ℝ → ℝ → ℝ) :
    dimensionalU H₀ g α u =
      fun xDim tDim ↦ Real.sqrt (H₀ * g) * u ((α / H₀) * xDim) (α * Real.sqrt (g / H₀) * tDim) :=
  rfl

/-- Pointwise evaluation of `dimensionalU`. -/
@[simp, grind =]
lemma dimensionalU_apply (H₀ g α : ℝ) (u : ℝ → ℝ → ℝ) (xDim tDim : ℝ) :
    dimensionalU H₀ g α u xDim tDim =
      Real.sqrt (H₀ * g) * u ((α / H₀) * xDim) (α * Real.sqrt (g / H₀) * tDim) := rfl

private lemma inv_dimensionalX_eq {H₀ α : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α) (x : ℝ) :
    (α / H₀) * dimensionalX H₀ α x = x := by
  dsimp [dimensionalX]; field_simp [hH₀.ne', hα.ne']

private lemma inv_dimensionalT_eq {H₀ g α : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α) (hg : 0 < g)
    (t : ℝ) :
    α * Real.sqrt (g / H₀) * dimensionalT H₀ g α t = t := by
  dsimp [dimensionalT]
  have hprod : Real.sqrt (g / H₀) * Real.sqrt (H₀ / g) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hg.le hH₀.le),
      show (g / H₀) * (H₀ / g) = 1 by field_simp [hH₀.ne', hg.ne'], Real.sqrt_one]
  calc α * Real.sqrt (g / H₀) * (Real.sqrt (H₀ / g) * t / α)
      = (α / α) * (Real.sqrt (g / H₀) * Real.sqrt (H₀ / g)) * t := by ring
    _ = t := by rw [div_self hα.ne', hprod]; ring

/-- Evaluation of `dimensionalEta` at $(\widetilde{x}, \widetilde{t})$ equals $H_0 \eta(x, t)$
for $H_0, \alpha, g > 0$. -/
theorem dimensionalEta_eval {H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α) (hg : 0 < g)
    (η : ℝ → ℝ → ℝ) (x t : ℝ) :
    dimensionalEta H₀ g α η (dimensionalX H₀ α x) (dimensionalT H₀ g α t) = H₀ * η x t := by
  rw [dimensionalEta_apply, inv_dimensionalX_eq hH₀ hα x, inv_dimensionalT_eq hH₀ hα hg t]

/-- Evaluation of `dimensionalU` at $(\widetilde{x}, \widetilde{t})$ equals $\sqrt{H_0 g}\, u(x, t)$
for $H_0, \alpha, g > 0$. -/
theorem dimensionalU_eval {H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α) (hg : 0 < g)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dimensionalU H₀ g α u (dimensionalX H₀ α x) (dimensionalT H₀ g α t) =
      Real.sqrt (H₀ * g) * u x t := by
  rw [dimensionalU_apply, inv_dimensionalX_eq hH₀ hα x, inv_dimensionalT_eq hH₀ hα hg t]

/-- Classical solution predicate for the dimensional $1+1$ nonlinear shallow water system on a
plane beach of slope $\alpha$ under gravitational acceleration $g$:
$\partial_{\widetilde{t}}\widetilde{\eta} + (\alpha\widetilde{x} + \widetilde{\eta})
\partial_{\widetilde{x}}\widetilde{u} + (\alpha + \partial_{\widetilde{x}}\widetilde{\eta})
\widetilde{u} = 0$ and $\partial_{\widetilde{t}}\widetilde{u} +
\widetilde{u}\partial_{\widetilde{x}}\widetilde{u} +
g\partial_{\widetilde{x}}\widetilde{\eta} = 0$. -/
def IsDimensionalShallowWaterSolution (α g : ℝ) (etaDim uDim : ℝ → ℝ → ℝ)
    (domainDim : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ domainDim,
    DifferentiableAt ℝ (fun x' ↦ etaDim x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun t' ↦ etaDim p.1 t') p.2 ∧
    DifferentiableAt ℝ (fun x' ↦ uDim x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun t' ↦ uDim p.1 t') p.2 ∧
    curriedPartialY etaDim p.1 p.2 + (α * p.1 + etaDim p.1 p.2) * curriedPartialX uDim p.1 p.2 +
      (α + curriedPartialX etaDim p.1 p.2) * uDim p.1 p.2 = 0 ∧
    curriedPartialY uDim p.1 p.2 + uDim p.1 p.2 * curriedPartialX uDim p.1 p.2 +
      g * curriedPartialX etaDim p.1 p.2 = 0

/-- Definitional unfolding of `IsDimensionalShallowWaterSolution`. -/
lemma isDimensionalShallowWaterSolution_def (α g : ℝ) (etaDim uDim : ℝ → ℝ → ℝ)
    (domainDim : Set (ℝ × ℝ)) :
    IsDimensionalShallowWaterSolution α g etaDim uDim domainDim ↔
      ∀ p ∈ domainDim,
        DifferentiableAt ℝ (fun x' ↦ etaDim x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun t' ↦ etaDim p.1 t') p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ uDim x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun t' ↦ uDim p.1 t') p.2 ∧
        curriedPartialY etaDim p.1 p.2 + (α * p.1 + etaDim p.1 p.2) * curriedPartialX uDim p.1 p.2 +
          (α + curriedPartialX etaDim p.1 p.2) * uDim p.1 p.2 = 0 ∧
        curriedPartialY uDim p.1 p.2 + uDim p.1 p.2 * curriedPartialX uDim p.1 p.2 +
          g * curriedPartialX etaDim p.1 p.2 = 0 := Iff.rfl

private lemma deriv_rescaled_slice {f : ℝ → ℝ} {c s xDim : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) :
    (DifferentiableAt ℝ (fun x' ↦ s * f (c * x')) xDim ↔ DifferentiableAt ℝ f (c * xDim)) ∧
      deriv (fun x' ↦ s * f (c * x')) xDim = s * c * deriv f (c * xDim) := by
  have hiff :
      DifferentiableAt ℝ (fun x' ↦ s * f (c * x')) xDim ↔ DifferentiableAt ℝ f (c * xDim) := by
    refine ⟨fun h ↦ ?_, fun hf ↦ (hf.comp xDim (differentiableAt_id.const_mul c)).const_mul s⟩
    have hc1 : DifferentiableAt ℝ (fun x' ↦ s * f (c * x')) ((c * xDim) / c) := by
      rwa [mul_div_cancel_left₀ xDim hc]
    have h1 := hc1.comp (c * xDim) (differentiableAt_id.div_const c)
    rw [show f = fun y ↦ s⁻¹ * (((fun x' ↦ s * f (c * x')) ∘ fun z ↦ z / c) y) from
      funext fun y ↦ by dsimp; rw [mul_div_cancel₀ _ hc, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]]
    exact h1.const_mul s⁻¹
  refine ⟨hiff, ?_⟩
  by_cases hf : DifferentiableAt ℝ f (c * xDim)
  · have hd := ((hf.hasDerivAt.comp xDim ((hasDerivAt_id xDim).const_mul c)).const_mul s).deriv
    change deriv (fun x' ↦ s * f (c * x')) xDim = s * (deriv f (c * xDim) * (c * 1)) at hd
    rw [hd]; ring
  · rw [deriv_zero_of_not_differentiableAt fun h ↦ hf (hiff.mp h),
      deriv_zero_of_not_differentiableAt hf]; ring

/-- Equivalence between dimensionless shallow water solutions on $\Omega$ and dimensional
shallow water solutions on the rescaled domain for $H_0 > 0$, $\alpha > 0$, and $g > 0$. -/
theorem isDimensionalShallowWaterSolution_iff {H₀ α g : ℝ} (hH₀ : 0 < H₀) (hα : 0 < α)
    (hg : 0 < g) (η u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsDimensionalShallowWaterSolution α g (dimensionalEta H₀ g α η) (dimensionalU H₀ g α u)
        ((fun p ↦ (dimensionalX H₀ α p.1, dimensionalT H₀ g α p.2)) '' Ω) ↔
      IsShallowWaterSolution η u Ω := by
  have hcx : α / H₀ ≠ 0 := div_ne_zero hα.ne' hH₀.ne'
  have hct : α * Real.sqrt (g / H₀) ≠ 0 :=
    mul_ne_zero hα.ne' (Real.sqrt_ne_zero'.mpr (div_pos hg hH₀))
  have hs_eta : H₀ ≠ 0 := hH₀.ne'
  have hs_u : Real.sqrt (H₀ * g) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos hH₀ hg)
  have h_sqrt1 : H₀ * Real.sqrt (g / H₀) = Real.sqrt (H₀ * g) := by
    calc H₀ * Real.sqrt (g / H₀) = Real.sqrt (H₀ ^ 2) * Real.sqrt (g / H₀) := by
          rw [Real.sqrt_sq hH₀.le]
      _ = Real.sqrt (H₀ ^ 2 * (g / H₀)) := by rw [← Real.sqrt_mul (sq_nonneg H₀)]
      _ = Real.sqrt (H₀ * g) := by congr 1; field_simp [hH₀.ne']
  have h_sqrt2 : Real.sqrt (H₀ * g) * (α / H₀) = α * Real.sqrt (g / H₀) := by
    rw [← h_sqrt1]; field_simp [hH₀.ne']
  have h_sqrt3 : Real.sqrt (H₀ * g) * (α * Real.sqrt (g / H₀)) = α * g := by
    calc Real.sqrt (H₀ * g) * (α * Real.sqrt (g / H₀))
        = α * (Real.sqrt (H₀ * g) * Real.sqrt (g / H₀)) := by ring
      _ = α * Real.sqrt ((H₀ * g) * (g / H₀)) := by
          rw [← Real.sqrt_mul (mul_pos hH₀ hg).le]
      _ = α * Real.sqrt (g ^ 2) := by congr 2; field_simp [hH₀.ne']
      _ = α * g := by rw [Real.sqrt_sq hg.le]
  rw [isDimensionalShallowWaterSolution_def, isShallowWaterSolution_iff, forall_mem_image]
  refine forall₂_congr fun p _ ↦ ?_
  set x := p.1; set t := p.2
  set xDim := dimensionalX H₀ α x; set tDim := dimensionalT H₀ g α t
  have hx_inv : (α / H₀) * xDim = x := inv_dimensionalX_eq hH₀ hα x
  have ht_inv : α * Real.sqrt (g / H₀) * tDim = t := inv_dimensionalT_eq hH₀ hα hg t
  have h_etax := deriv_rescaled_slice (f := fun x' ↦ η x' t) (xDim := xDim) hcx hs_eta
  have h_etat := deriv_rescaled_slice (f := fun t' ↦ η x t') (xDim := tDim) hct hs_eta
  have h_ux := deriv_rescaled_slice (f := fun x' ↦ u x' t) (xDim := xDim) hcx hs_u
  have h_ut := deriv_rescaled_slice (f := fun t' ↦ u x t') (xDim := tDim) hct hs_u
  rw [show (fun x' ↦ dimensionalEta H₀ g α η x' tDim) = fun x' ↦ H₀ * η ((α / H₀) * x') t from
      funext fun x' ↦ by simp only [dimensionalEta_apply, ht_inv],
    show (fun t' ↦ dimensionalEta H₀ g α η xDim t') =
      fun t' ↦ H₀ * η x (α * Real.sqrt (g / H₀) * t') from
      funext fun t' ↦ by simp only [dimensionalEta_apply, hx_inv],
    show (fun x' ↦ dimensionalU H₀ g α u x' tDim) =
      fun x' ↦ Real.sqrt (H₀ * g) * u ((α / H₀) * x') t from
      funext fun x' ↦ by simp only [dimensionalU_apply, ht_inv],
    show (fun t' ↦ dimensionalU H₀ g α u xDim t') =
      fun t' ↦ Real.sqrt (H₀ * g) * u x (α * Real.sqrt (g / H₀) * t') from
      funext fun t' ↦ by simp only [dimensionalU_apply, hx_inv]]
  simp only [curriedPartialX_apply, curriedPartialY_apply, h_etax.1, h_etat.1, h_ux.1, h_ut.1,
    h_etax.2, h_etat.2, h_ux.2, h_ut.2, hx_inv, ht_inv, dimensionalEta_apply, dimensionalU_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h_bed : α * xDim + H₀ * η x t = H₀ * (x + η x t) := by
    dsimp [xDim, dimensionalX]; field_simp [hα.ne']
  have h_deta_x : H₀ * (α / H₀) * deriv (fun x' ↦ η x' t) x =
      α * deriv (fun x' ↦ η x' t) x := by field_simp [hH₀.ne']
  rw [show H₀ * (α * Real.sqrt (g / H₀)) * deriv (fun t' ↦ η x t') t +
        (α * xDim + H₀ * η x t) *
          (Real.sqrt (H₀ * g) * (α / H₀) * deriv (fun x' ↦ u x' t) x) +
        (α + H₀ * (α / H₀) * deriv (fun x' ↦ η x' t) x) * (Real.sqrt (H₀ * g) * u x t) =
      (α * Real.sqrt (H₀ * g)) *
        (deriv (fun t' ↦ η x t') t + (x + η x t) * deriv (fun x' ↦ u x' t) x +
          (1 + deriv (fun x' ↦ η x' t) x) * u x t) from by
      rw [h_bed, h_deta_x, h_sqrt2]
      linear_combination deriv (fun t' ↦ η x t') t * α * h_sqrt1 +
        (x + η x t) * deriv (fun x' ↦ u x' t) x * α * h_sqrt1,
    show Real.sqrt (H₀ * g) * (α * Real.sqrt (g / H₀)) * deriv (fun t' ↦ u x t') t +
        (Real.sqrt (H₀ * g) * u x t) *
          (Real.sqrt (H₀ * g) * (α / H₀) * deriv (fun x' ↦ u x' t) x) +
        g * (H₀ * (α / H₀) * deriv (fun x' ↦ η x' t) x) =
      (α * g) *
        (deriv (fun t' ↦ u x t') t + u x t * deriv (fun x' ↦ u x' t) x +
          deriv (fun x' ↦ η x' t) x) from by
      rw [h_deta_x, h_sqrt2, h_sqrt3]
      linear_combination u x t * deriv (fun x' ↦ u x' t) x * h_sqrt3]
  simp [mul_ne_zero hα.ne' hs_u, mul_ne_zero hα.ne' hg.ne']

end DimensionalScaling

/-! ### Moving Shoreline Trajectory and Kinematic Velocity -/

section Shoreline

/-- Shoreline trajectory predicate: $x_0 : \mathbb{R} \to \mathbb{R}$ traces the wet/dry
boundary $x_0(t) + \eta(x_0(t), t) = 0$ on the time set $I \subseteq \mathbb{R}$. -/
def IsShorelineTrajectory (η : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, x₀ t + η (x₀ t) t = 0

/-- Definitional unfolding of `IsShorelineTrajectory`. -/
lemma isShorelineTrajectory_def (η : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) (I : Set ℝ) :
    IsShorelineTrajectory η x₀ I ↔ ∀ t ∈ I, x₀ t + η (x₀ t) t = 0 := Iff.rfl

/-- Characterization of a shoreline trajectory via vanishing total perturbed water depth
$H(x_0(t), t) = 0$. -/
@[simp, grind =]
lemma isShorelineTrajectory_iff_totalDepth_eq_zero (η : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) (I : Set ℝ) :
    IsShorelineTrajectory η x₀ I ↔ ∀ t ∈ I, totalDepth η (x₀ t) t = 0 := Iff.rfl

/-- Differentiating the shoreline equation $x_0(t) + \eta(x_0(t), t) = 0$ along a differentiable
trajectory in a neighborhood of $t$ yields $(1 + \partial_x \eta) x_0'(t) + \partial_t \eta = 0$. -/
theorem shoreline_slope_relation {η : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hI : I ∈ 𝓝 t) (hshore : IsShorelineTrajectory η x₀ I)
    (hx₀ : DifferentiableAt ℝ x₀ t)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x₀ t, t)) :
    (1 + curriedPartialX η (x₀ t) t) * deriv x₀ t + curriedPartialY η (x₀ t) t = 0 := by
  have hev : (fun t' ↦ x₀ t' + η (x₀ t') t') =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem hI hshore
  have hderiv_zero : deriv (fun t' ↦ x₀ t' + η (x₀ t') t') t = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hcomp : HasDerivAt (fun t' ↦ x₀ t' + η (x₀ t') t')
      (deriv x₀ t + (curriedPartialX η (x₀ t) t * deriv x₀ t + curriedPartialY η (x₀ t) t * 1)) t :=
    hx₀.hasDerivAt.add (WaterWave.hasDerivAt_curried_comp hη hx₀.hasDerivAt (hasDerivAt_id t))
  linarith [hcomp.deriv]

private lemma shoreline_velocity_eq_flow_of_slope {η u : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {t : ℝ}
    (hdepth0 : x₀ t + η (x₀ t) t = 0)
    (hslope : (1 + curriedPartialX η (x₀ t) t) * deriv x₀ t + curriedPartialY η (x₀ t) t = 0)
    (hcont : curriedPartialY η (x₀ t) t +
      (x₀ t + η (x₀ t) t) * curriedPartialX u (x₀ t) t +
      (1 + curriedPartialX η (x₀ t) t) * u (x₀ t) t = 0)
    (hnondeg : 1 + curriedPartialX η (x₀ t) t ≠ 0) :
    deriv x₀ t = u (x₀ t) t := by
  rw [hdepth0, zero_mul, add_zero] at hcont
  have hprod : (1 + curriedPartialX η (x₀ t) t) * (deriv x₀ t - u (x₀ t) t) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hnondeg)

/-- Kinematic shoreline velocity identity: along a differentiable shoreline trajectory
$x_0(t) + \eta(x_0(t), t) = 0$ satisfying the continuity equation with nondegenerate beach-plus-wave
slope $1 + \partial_x \eta(x_0(t), t) \ne 0$, the shoreline moves at the fluid velocity
$x_0'(t) = u(x_0(t), t)$. -/
theorem shoreline_velocity_eq_flow {η u : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hI : I ∈ 𝓝 t) (hshore : IsShorelineTrajectory η x₀ I)
    (hx₀ : DifferentiableAt ℝ x₀ t)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x₀ t, t))
    (hcont : curriedPartialY η (x₀ t) t +
      (x₀ t + η (x₀ t) t) * curriedPartialX u (x₀ t) t +
      (1 + curriedPartialX η (x₀ t) t) * u (x₀ t) t = 0)
    (hnondeg : 1 + curriedPartialX η (x₀ t) t ≠ 0) :
    deriv x₀ t = u (x₀ t) t :=
  shoreline_velocity_eq_flow_of_slope (hshore t (mem_of_mem_nhds hI))
    (shoreline_slope_relation hI hshore hx₀ hη) hcont hnondeg

/-- Kinematic shoreline velocity identity on an open time interval $I \ni t$. -/
theorem shoreline_velocity_eq_flow_of_isOpen {η u : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hI : IsOpen I) (ht : t ∈ I) (hshore : IsShorelineTrajectory η x₀ I)
    (hx₀ : DifferentiableAt ℝ x₀ t)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x₀ t, t))
    (hcont : curriedPartialY η (x₀ t) t +
      (x₀ t + η (x₀ t) t) * curriedPartialX u (x₀ t) t +
      (1 + curriedPartialX η (x₀ t) t) * u (x₀ t) t = 0)
    (hnondeg : 1 + curriedPartialX η (x₀ t) t ≠ 0) :
    deriv x₀ t = u (x₀ t) t :=
  shoreline_velocity_eq_flow (hI.mem_nhds ht) hshore hx₀ hη hcont hnondeg

/-- Differentiating the shoreline equation $x_0(t) + \eta(x_0(t), t) = 0$ on a closed interval
$[0, T_1]$ ($T_1 > 0$), including the endpoints $t = 0$ and $t = T_1$, yields
$(1 + \partial_x \eta) x_0'(t) + \partial_t \eta = 0$. -/
theorem shoreline_slope_relation_of_Icc {η : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {T₁ t : ℝ}
    (hT₁ : 0 < T₁) (ht : t ∈ Set.Icc 0 T₁) (hshore : IsShorelineTrajectory η x₀ (Set.Icc 0 T₁))
    (hx₀ : DifferentiableAt ℝ x₀ t)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x₀ t, t)) :
    (1 + curriedPartialX η (x₀ t) t) * deriv x₀ t + curriedPartialY η (x₀ t) t = 0 := by
  have hcomp : HasDerivAt (fun t' ↦ x₀ t' + η (x₀ t') t')
      (deriv x₀ t + (curriedPartialX η (x₀ t) t * deriv x₀ t + curriedPartialY η (x₀ t) t * 1)) t :=
    hx₀.hasDerivAt.add (WaterWave.hasDerivAt_curried_comp hη hx₀.hasDerivAt (hasDerivAt_id t))
  have hzero : HasDerivWithinAt (fun t' ↦ x₀ t' + η (x₀ t') t') 0 (Set.Icc 0 T₁) t :=
    (hasDerivWithinAt_const t (Set.Icc 0 T₁) (0 : ℝ)).congr
      (fun t' ht' ↦ hshore t' ht') (hshore t ht)
  have hdiff_on := (uniqueDiffOn_Icc hT₁) t ht
  have heq := (hcomp.hasDerivWithinAt.derivWithin hdiff_on).symm.trans (hzero.derivWithin hdiff_on)
  linarith

/-- Kinematic shoreline velocity identity on a closed time interval $[0, T_1]$ ($T_1 > 0$),
including the endpoints $t = 0$ and $t = T_1$: when $1 + \partial_x \eta(x_0(t), t) \ne 0$, the
shoreline moves at the fluid velocity $x_0'(t) = u(x_0(t), t)$. -/
theorem shoreline_velocity_eq_flow_of_Icc {η u : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {T₁ t : ℝ}
    (hT₁ : 0 < T₁) (ht : t ∈ Set.Icc 0 T₁) (hshore : IsShorelineTrajectory η x₀ (Set.Icc 0 T₁))
    (hx₀ : DifferentiableAt ℝ x₀ t)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x₀ t, t))
    (hcont : curriedPartialY η (x₀ t) t +
      (x₀ t + η (x₀ t) t) * curriedPartialX u (x₀ t) t +
      (1 + curriedPartialX η (x₀ t) t) * u (x₀ t) t = 0)
    (hnondeg : 1 + curriedPartialX η (x₀ t) t ≠ 0) :
    deriv x₀ t = u (x₀ t) t :=
  shoreline_velocity_eq_flow_of_slope (hshore t ht)
    (shoreline_slope_relation_of_Icc hT₁ ht hshore hx₀ hη) hcont hnondeg

end Shoreline

/-! ### Standard Initial Data and Exact Accelerating Wave Witness -/

section InitialDataAndWitness

/-- Standard initial data predicate at $t = 0$ on $I \subseteq \mathbb{R}$:
$\eta(x, 0) = \eta_0(x)$ and $u(x, 0) = u_0(x)$ for all $x \in I$. -/
def HasStandardInitialData (η u : ℝ → ℝ → ℝ) (η₀ u₀ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, η x 0 = η₀ x ∧ u x 0 = u₀ x

/-- Definitional unfolding of `HasStandardInitialData`. -/
@[simp, grind =]
lemma hasStandardInitialData_iff {η u : ℝ → ℝ → ℝ} {η₀ u₀ : ℝ → ℝ} {I : Set ℝ} :
    HasStandardInitialData η u η₀ u₀ I ↔ ∀ x ∈ I, η x 0 = η₀ x ∧ u x 0 = u₀ x := Iff.rfl

/-- Initial free-surface elevation $\eta(x, 0) = \eta_0(x)$ at $x \in I$. -/
theorem HasStandardInitialData.eta_zero {η u : ℝ → ℝ → ℝ} {η₀ u₀ : ℝ → ℝ} {I : Set ℝ}
    (h : HasStandardInitialData η u η₀ u₀ I) {x : ℝ} (hx : x ∈ I) : η x 0 = η₀ x := (h x hx).1

/-- Initial flow velocity $u(x, 0) = u_0(x)$ at $x \in I$. -/
theorem HasStandardInitialData.u_zero {η u : ℝ → ℝ → ℝ} {η₀ u₀ : ℝ → ℝ} {I : Set ℝ}
    (h : HasStandardInitialData η u η₀ u₀ I) {x : ℝ} (hx : x ∈ I) : u x 0 = u₀ x := (h x hx).2

/-- Restriction of standard initial data to a subset $I' \subseteq I$. -/
theorem HasStandardInitialData.mono {η u : ℝ → ℝ → ℝ} {η₀ u₀ : ℝ → ℝ} {I I' : Set ℝ}
    (h : HasStandardInitialData η u η₀ u₀ I) (hsub : I' ⊆ I) :
    HasStandardInitialData η u η₀ u₀ I' := fun x hx ↦ h x (hsub hx)

/-- Exact planar-slope elevation profile
$\eta(x, t) = a x + b_0 - (1 + a)(c_0 t - \frac{a}{2} t^2)$ solving the nonlinear shallow
water equations globally on $\mathbb{R}^2$. -/
def affineBeachEta (a b₀ c₀ x t : ℝ) : ℝ := a * x + b₀ - (1 + a) * (c₀ * t - a * t ^ 2 / 2)

/-- Exact spatially uniform accelerating velocity $u(x, t) = c_0 - a t$ paired with
`affineBeachEta`. -/
def affineBeachU (a c₀ _ t : ℝ) : ℝ := c₀ - a * t

/-- Exact parabolic shoreline run-up/run-down trajectory
$x_0(t) = c_0 t - \frac{a}{2} t^2 - b_0 / (1 + a)$ for `affineBeachEta`. -/
def affineBeachShoreline (a b₀ c₀ t : ℝ) : ℝ := c₀ * t - a * t ^ 2 / 2 - b₀ / (1 + a)

/-- The accelerating planar-slope profile `(affineBeachEta a b₀ c₀, affineBeachU a c₀)` is a
global classical solution of the nonlinear shallow water equations on $\mathbb{R}^2$. -/
theorem isShallowWaterSolution_affineBeach (a b₀ c₀ : ℝ) :
    IsShallowWaterSolution (affineBeachEta a b₀ c₀) (affineBeachU a c₀) Set.univ := by
  intro ⟨x, t⟩ _
  have hηx : HasDerivAt (fun x' ↦ affineBeachEta a b₀ c₀ x' t) a x := by
    convert ((hasDerivAt_id x).const_mul a).add_const (b₀ - (1 + a) * (c₀ * t - a * t ^ 2 / 2))
      using 1
    · funext x'; dsimp [affineBeachEta]; ring
    · ring
  have hηt : HasDerivAt (fun t' ↦ affineBeachEta a b₀ c₀ x t') (-(1 + a) * (c₀ - a * t)) t := by
    have h1 : HasDerivAt (fun t' ↦ c₀ * t' - a * t' ^ 2 / 2) (c₀ - a * t) t := by
      convert ((hasDerivAt_id t).const_mul c₀).sub
        (((hasDerivAt_pow 2 t).const_mul a).div_const 2) using 1
      · funext t'; dsimp
      · simp; ring
    convert (hasDerivAt_const t (a * x + b₀)).sub (h1.const_mul (1 + a)) using 1
    · funext t'; dsimp [affineBeachEta]
    · ring
  have hux : HasDerivAt (fun x' ↦ affineBeachU a c₀ x' t) 0 x :=
    hasDerivAt_const x (c₀ - a * t)
  have hut : HasDerivAt (fun t' ↦ affineBeachU a c₀ x t') (-a) t := by
    convert (hasDerivAt_const t c₀).sub ((hasDerivAt_id t).const_mul a) using 1
    · funext t'; dsimp [affineBeachU]
    · ring
  refine ⟨hηx.differentiableAt, hηt.differentiableAt, hux.differentiableAt,
    hut.differentiableAt, ?_, ?_⟩
  · simp only [curriedPartialX_apply, curriedPartialY_apply, hηx.deriv, hηt.deriv, hux.deriv]
    dsimp [affineBeachU]; ring
  · simp only [curriedPartialX_apply, curriedPartialY_apply, hηx.deriv, hux.deriv, hut.deriv]
    dsimp [affineBeachU]; ring

/-- For $1 + a \ne 0$, `affineBeachShoreline a b₀ c₀` is a global shoreline trajectory for
`affineBeachEta a b₀ c₀`. -/
theorem isShorelineTrajectory_affineBeach {a b₀ c₀ : ℝ} (ha : 1 + a ≠ 0) :
    IsShorelineTrajectory (affineBeachEta a b₀ c₀) (affineBeachShoreline a b₀ c₀) Set.univ := by
  intro t _
  dsimp [affineBeachEta, affineBeachShoreline]; field_simp [ha]; ring

/-- `affineBeachEta` and `affineBeachU` satisfy standard initial data $\eta_0(x) = a x + b_0$
and $u_0(x) = c_0$ at $t = 0$. -/
theorem hasStandardInitialData_affineBeach (a b₀ c₀ : ℝ) :
    HasStandardInitialData (affineBeachEta a b₀ c₀) (affineBeachU a c₀)
      (fun x ↦ a * x + b₀) (fun _ ↦ c₀) Set.univ := fun _ _ ↦ by
  dsimp [affineBeachEta, affineBeachU]; constructor <;> ring

end InitialDataAndWitness

end Papers.arxiv_2304_04975
