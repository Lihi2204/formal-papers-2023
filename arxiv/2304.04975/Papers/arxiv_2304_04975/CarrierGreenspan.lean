module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v1), https://arxiv.org/abs/2304.04975v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2304_04975.ShallowWater

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Carrier-Greenspan Hodograph Transformation and Linearization

This module formalizes the Carrier-Greenspan (CG) hodograph transformation from Section 2 of
Rybkin, Pelinovsky, and Palmer (`arXiv:2304.04975v1`), establishing forward/backward coordinate
inversion, the forward and inverse hodograph Jacobian determinants, equivalence between the
nonlinear shallow water system and the linear hyperbolic CG system, and reduction to the
cylindrical wave equation (including the $\tau = \lambda / 2$ time rescaling).

## Main declarations

* `cgPhysicalX`, `cgPhysicalT`, `cgPhysicalEta`, `cgPhysicalU`, `cgToPhysical`, `physicalToCG`,
  `IsCarrierGreenspanTransform`, `IsPhysicalCGTransform`, `cg_forward_of_backward`,
  `cg_backward_of_forward`, `cg_shoreline_at_sigma_zero`: Carrier-Greenspan hodograph coordinate
  transformations, round-trip inversion for $\sigma \ge 0$, and shoreline pinning at $\sigma = 0$.
* `cgJacobian`, `cgJacobian_eq`, `cgJacobian_eq_of_isLinearCGSystem`, `physicalToCGJacobian`,
  `physicalToCGJacobian_eq`, `physicalToCGJacobian_mul_cgJacobian`: forward and inverse hodograph
  Jacobian determinants $\det \frac{\partial(x, t)}{\partial(\sigma, \tau)}$ and
  $\det \frac{\partial(\sigma, \tau)}{\partial(x, t)}$, factored form, and product identity.
* `IsLinearCGSystem`, `IsCylindricalWaveSolution`, `cg_linear_system_at`, `cg_linear_system`,
  `cg_wave_equation_at`, `cg_wave_equation`, `carrier03_tau_scaling`: linearization of the shallow
  water equations under a nondegenerate CG hodograph, reduction to
  $\partial_\tau^2 \psi = \partial_\sigma^2 \psi + \sigma^{-1} \partial_\sigma \psi$, and
  equivalence under $\tau = \lambda / 2$.

## Source correspondence

* `RybkinetalAML2023.tex` (`arXiv:2304.04975v1`, Section 2):
  * `\label{CG}`: `cgPhysicalX`, `cgPhysicalT`, `cgPhysicalEta`, `cgPhysicalU`, `cgToPhysical`,
    `physicalToCG`, `IsCarrierGreenspanTransform`, `IsPhysicalCGTransform`,
    `cg_forward_of_backward`, `cg_backward_of_forward`, `cg_shoreline_at_sigma_zero`.
  * Linear CG system and `\label{wave eq}` (lines 199-204): `IsLinearCGSystem`,
    `IsCylindricalWaveSolution`, `cg_linear_system_at`, `cg_linear_system`,
    `cg_wave_equation_at`, `cg_wave_equation`, `carrier03_tau_scaling`.
  * Nondegeneracy Jacobian (line 240): `cgJacobian`, `cgJacobian_eq`,
    `cgJacobian_eq_of_isLinearCGSystem`, `physicalToCGJacobian`, `physicalToCGJacobian_eq`,
    `physicalToCGJacobian_mul_cgJacobian`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2304_04975

open Filter Set
open scoped ContDiff Topology

/-! ### Carrier-Greenspan Hodograph Maps and Round-Trip Inversion -/

section HodographTransform

/-- Physical spatial coordinate $x(\sigma, \tau) = \sigma^2 - \psi(\sigma, \tau) +
\frac{1}{2}\varphi(\sigma, \tau)^2$ recovered from CG potentials $(\varphi, \psi)$. -/
def cgPhysicalX (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  σ ^ 2 - ψ σ τ + φ σ τ ^ 2 / 2

@[simp, grind =]
lemma cgPhysicalX_apply (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    cgPhysicalX φ ψ σ τ = σ ^ 2 - ψ σ τ + φ σ τ ^ 2 / 2 := rfl

/-- Physical time coordinate $t(\sigma, \tau) = 2\tau + \varphi(\sigma, \tau)$ recovered from
the Carrier-Greenspan velocity potential $\varphi$. -/
def cgPhysicalT (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ := 2 * τ + φ σ τ

@[simp, grind =]
lemma cgPhysicalT_apply (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    cgPhysicalT φ σ τ = 2 * τ + φ σ τ := rfl

/-- Free-surface elevation $\eta_{\mathrm{CG}}(\sigma, \tau) = \psi(\sigma, \tau) -
\frac{1}{2}\varphi(\sigma, \tau)^2$ expressed in Carrier-Greenspan hodograph variables. -/
def cgPhysicalEta (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  ψ σ τ - φ σ τ ^ 2 / 2

@[simp, grind =]
lemma cgPhysicalEta_apply (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    cgPhysicalEta φ ψ σ τ = ψ σ τ - φ σ τ ^ 2 / 2 := rfl

/-- Depth-averaged flow velocity $u_{\mathrm{CG}}(\sigma, \tau) = \varphi(\sigma, \tau)$
expressed in Carrier-Greenspan hodograph variables. -/
def cgPhysicalU (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ := φ σ τ

@[simp, grind =]
lemma cgPhysicalU_apply (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : cgPhysicalU φ σ τ = φ σ τ := rfl

/-- Hodograph-to-physical coordinate map $(\sigma, \tau) \mapsto (x(\sigma, \tau), t(\sigma, \tau))$
associated with Carrier-Greenspan potentials $(\varphi, \psi)$. -/
def cgToPhysical (φ ψ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cgPhysicalX φ ψ p.1 p.2, cgPhysicalT φ p.1 p.2)

@[simp, grind =]
lemma cgToPhysical_apply (φ ψ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    cgToPhysical φ ψ p = (cgPhysicalX φ ψ p.1 p.2, cgPhysicalT φ p.1 p.2) := rfl

/-- Forward Carrier-Greenspan hodograph correspondence on $U \subseteq \mathbb{R}^2$: at every
$(\sigma, \tau) \in U$ with $(x, t) = (x(\sigma, \tau), t(\sigma, \tau))$, the physical fields
$(\eta, u)$ and hodograph potentials $(\varphi, \psi)$ satisfy $\varphi(\sigma, \tau) = u(x, t)$,
$\psi(\sigma, \tau) = \eta(x, t) + \frac{1}{2}u(x, t)^2$, $\sigma^2 = x + \eta(x, t)$, and
$\tau = \frac{1}{2}(t - u(x, t))$. -/
def IsCarrierGreenspanTransform (η u φ ψ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U,
    let x := cgPhysicalX φ ψ p.1 p.2
    let t := cgPhysicalT φ p.1 p.2
    φ p.1 p.2 = u x t ∧
    ψ p.1 p.2 = η x t + u x t ^ 2 / 2 ∧
    p.1 ^ 2 = x + η x t ∧
    p.2 = (t - u x t) / 2

/-- Physical-to-hodograph-to-physical round-trip inversion: on the wet/shoreline region
$x + \eta(x, t) \ge 0$, setting $\sigma = \sqrt{x + \eta(x, t)}$ and $\tau = (t - u(x, t))/2$
recovers $x(\sigma, \tau) = x$ and $t(\sigma, \tau) = t$. -/
theorem cg_forward_of_backward {η u φ ψ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hwet : 0 ≤ x + η x t)
    (hφ : φ (Real.sqrt (x + η x t)) ((t - u x t) / 2) = u x t)
    (hψ : ψ (Real.sqrt (x + η x t)) ((t - u x t) / 2) = η x t + u x t ^ 2 / 2) :
    let σ := Real.sqrt (x + η x t)
    let τ := (t - u x t) / 2
    0 ≤ σ ∧ σ ^ 2 = x + η x t ∧ cgPhysicalX φ ψ σ τ = x ∧ cgPhysicalT φ σ τ = t := by
  dsimp only
  have hsq : Real.sqrt (x + η x t) ^ 2 = x + η x t := Real.sq_sqrt hwet
  refine ⟨Real.sqrt_nonneg _, hsq, ?_, ?_⟩
  · simp only [cgPhysicalX_apply, hsq, hφ, hψ]; ring
  · simp only [cgPhysicalT_apply, hφ]; ring

/-- Hodograph-to-physical-to-hodograph round-trip inversion for $\sigma \ge 0$: mapping
$(\sigma, \tau)$ to $(x, t) = (x(\sigma, \tau), t(\sigma, \tau))$ and applying the forward
Carrier-Greenspan formulas recovers $\sqrt{x + \eta(x, t)} = \sigma$, $(t - u(x, t))/2 = \tau$,
and $\eta(x, t) = \psi(\sigma, \tau) - \frac{1}{2}\varphi(\sigma, \tau)^2$. -/
theorem cg_backward_of_forward {η u φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ} (hσ : 0 ≤ σ)
    (hφ : φ σ τ = u (cgPhysicalX φ ψ σ τ) (cgPhysicalT φ σ τ))
    (hψ : ψ σ τ = η (cgPhysicalX φ ψ σ τ) (cgPhysicalT φ σ τ) +
      u (cgPhysicalX φ ψ σ τ) (cgPhysicalT φ σ τ) ^ 2 / 2) :
    let x := cgPhysicalX φ ψ σ τ
    let t := cgPhysicalT φ σ τ
    0 ≤ x + η x t ∧ Real.sqrt (x + η x t) = σ ∧ (t - u x t) / 2 = τ ∧
      η x t = cgPhysicalEta φ ψ σ τ := by
  dsimp only
  have hψ' : ψ σ τ = η (cgPhysicalX φ ψ σ τ) (cgPhysicalT φ σ τ) + φ σ τ ^ 2 / 2 := by
    rwa [← hφ] at hψ
  have hdepth : cgPhysicalX φ ψ σ τ + η (cgPhysicalX φ ψ σ τ) (cgPhysicalT φ σ τ) = σ ^ 2 := by
    simp only [cgPhysicalX_apply] at hψ' ⊢; linarith [hψ']
  refine ⟨hdepth ▸ sq_nonneg σ, ?_, ?_, ?_⟩
  · rw [hdepth, Real.sqrt_sq hσ]
  · simp only [cgPhysicalT_apply] at hφ ⊢; linarith
  · simp only [cgPhysicalEta_apply]; linarith [hψ']

/-- Under the Carrier-Greenspan hodograph transformation, the moving shoreline
$x + \eta(x, t) = 0$ is fixed at $\sigma = 0$. -/
theorem cg_shoreline_at_sigma_zero {η u φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {τ : ℝ}
    (hcg : IsCarrierGreenspanTransform η u φ ψ U) (h0 : (0, τ) ∈ U) :
    totalDepth η (cgPhysicalX φ ψ 0 τ) (cgPhysicalT φ 0 τ) = 0 := by
  obtain ⟨_, _, hdepth, _⟩ := hcg (0, τ) h0
  simp only [totalDepth_apply]; linarith

/-- Physical-to-hodograph coordinate map
$(x, t) \mapsto (\sqrt{x + \eta(x, t)}, \frac{1}{2}(t - u(x, t)))$ associated with physical
fields $(\eta, u)$. -/
def physicalToCG (η u : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (q.1 + η q.1 q.2), (q.2 - u q.1 q.2) / 2)

@[simp, grind =]
lemma physicalToCG_apply (η u : ℝ → ℝ → ℝ) (q : ℝ × ℝ) :
    physicalToCG η u q = (Real.sqrt (q.1 + η q.1 q.2), (q.2 - u q.1 q.2) / 2) := rfl

/-- Physical-to-hodograph Carrier-Greenspan correspondence on $\Omega \subseteq \mathbb{R}^2$:
at every $(x, t) \in \Omega$, $x + \eta(x, t) \ge 0$ and setting $\sigma = \sqrt{x + \eta(x, t)}$
and $\tau = \frac{1}{2}(t - u(x, t))$ gives $\varphi(\sigma, \tau) = u(x, t)$ and
$\psi(\sigma, \tau) = \eta(x, t) + \frac{1}{2}u(x, t)^2$. -/
def IsPhysicalCGTransform (η u φ ψ : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ Ω,
    0 ≤ q.1 + η q.1 q.2 ∧
    let σ := Real.sqrt (q.1 + η q.1 q.2)
    let τ := (q.2 - u q.1 q.2) / 2
    φ σ τ = u q.1 q.2 ∧ ψ σ τ = η q.1 q.2 + u q.1 q.2 ^ 2 / 2

lemma isPhysicalCGTransform_iff {η u φ ψ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsPhysicalCGTransform η u φ ψ Ω ↔
      ∀ q ∈ Ω,
        0 ≤ q.1 + η q.1 q.2 ∧
        let σ := Real.sqrt (q.1 + η q.1 q.2)
        let τ := (q.2 - u q.1 q.2) / 2
        φ σ τ = u q.1 q.2 ∧ ψ σ τ = η q.1 q.2 + u q.1 q.2 ^ 2 / 2 := Iff.rfl

end HodographTransform

/-! ### Hodograph Jacobian Determinant -/

section HodographJacobian

/-- Jacobian determinant
$J(\sigma, \tau) = \partial_\sigma x \, \partial_\tau t - \partial_\tau x \, \partial_\sigma t$
of the Carrier-Greenspan map $(\sigma, \tau) \mapsto (x(\sigma, \tau), t(\sigma, \tau))$. -/
def cgJacobian (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  curriedPartialX (cgPhysicalX φ ψ) σ τ * curriedPartialY (cgPhysicalT φ) σ τ -
    curriedPartialY (cgPhysicalX φ ψ) σ τ * curriedPartialX (cgPhysicalT φ) σ τ

lemma cgJacobian_apply (φ ψ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    cgJacobian φ ψ σ τ =
      curriedPartialX (cgPhysicalX φ ψ) σ τ * curriedPartialY (cgPhysicalT φ) σ τ -
        curriedPartialY (cgPhysicalX φ ψ) σ τ * curriedPartialX (cgPhysicalT φ) σ τ := rfl

private lemma hasDerivAt_cgPhysicalX_sigma {φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ)) :
    HasDerivAt (fun σ' ↦ cgPhysicalX φ ψ σ' τ)
      (2 * σ - curriedPartialX ψ σ τ + φ σ τ * curriedPartialX φ σ τ) σ := by
  have hφσ := WaterWave.hasDerivAt_curriedPartialX hφ
  have hψσ := WaterWave.hasDerivAt_curriedPartialX hψ
  have hsq : HasDerivAt (fun σ' : ℝ ↦ σ' ^ 2) (2 * σ) σ :=
    (hasDerivAt_pow 2 σ).congr_deriv (by simp)
  have hφsq : HasDerivAt (fun σ' ↦ φ σ' τ ^ 2 / 2) (φ σ τ * curriedPartialX φ σ τ) σ := by
    convert (hφσ.mul hφσ).div_const 2 using 1
    · funext σ'; dsimp; ring
    · ring
  exact (hsq.sub hψσ).add hφsq

private lemma hasDerivAt_cgPhysicalX_tau {φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ)) :
    HasDerivAt (fun τ' ↦ cgPhysicalX φ ψ σ τ')
      (-curriedPartialY ψ σ τ + φ σ τ * curriedPartialY φ σ τ) τ := by
  have hφτ := WaterWave.hasDerivAt_curriedPartialY hφ
  have hψτ := WaterWave.hasDerivAt_curriedPartialY hψ
  have hφsq : HasDerivAt (fun τ' ↦ φ σ τ' ^ 2 / 2) (φ σ τ * curriedPartialY φ σ τ) τ := by
    convert (hφτ.mul hφτ).div_const 2 using 1
    · funext τ'; dsimp; ring
    · ring
  convert ((hasDerivAt_const τ (σ ^ 2)).sub hψτ).add hφsq using 1
  · funext τ'; dsimp [cgPhysicalX]
  · ring

private lemma hasDerivAt_cgPhysicalT_sigma {φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ)) :
    HasDerivAt (fun σ' ↦ cgPhysicalT φ σ' τ) (curriedPartialX φ σ τ) σ := by
  convert (hasDerivAt_const σ (2 * τ)).add (WaterWave.hasDerivAt_curriedPartialX hφ) using 1
  · funext σ'; dsimp [cgPhysicalT]
  · ring

private lemma hasDerivAt_cgPhysicalT_tau {φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ)) :
    HasDerivAt (fun τ' ↦ cgPhysicalT φ σ τ') (2 + curriedPartialY φ σ τ) τ := by
  convert ((hasDerivAt_id τ).const_mul 2).add (WaterWave.hasDerivAt_curriedPartialY hφ) using 1
  · funext τ'; dsimp [cgPhysicalT]
  · ring

/-- Partial derivatives of $x(\sigma, \tau)$ and $t(\sigma, \tau)$ for jointly differentiable
potentials $(\varphi, \psi)$. -/
theorem cgPhysical_partials {φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ)) :
    curriedPartialX (cgPhysicalX φ ψ) σ τ =
        2 * σ - curriedPartialX ψ σ τ + φ σ τ * curriedPartialX φ σ τ ∧
      curriedPartialY (cgPhysicalX φ ψ) σ τ =
        -curriedPartialY ψ σ τ + φ σ τ * curriedPartialY φ σ τ ∧
      curriedPartialX (cgPhysicalT φ) σ τ = curriedPartialX φ σ τ ∧
      curriedPartialY (cgPhysicalT φ) σ τ = 2 + curriedPartialY φ σ τ :=
  ⟨(hasDerivAt_cgPhysicalX_sigma hφ hψ).deriv, (hasDerivAt_cgPhysicalX_tau hφ hψ).deriv,
    (hasDerivAt_cgPhysicalT_sigma hφ).deriv, (hasDerivAt_cgPhysicalT_tau hφ).deriv⟩

/-- Expanded algebraic formula for the Carrier-Greenspan Jacobian determinant:
$J(\sigma, \tau) = (2\sigma - \partial_\sigma \psi)(2 + \partial_\tau \varphi) +
(2\varphi + \partial_\tau \psi)\partial_\sigma \varphi$. -/
theorem cgJacobian_eq {φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ)) :
    cgJacobian φ ψ σ τ =
      (2 * σ - curriedPartialX ψ σ τ) * (2 + curriedPartialY φ σ τ) +
        (2 * φ σ τ + curriedPartialY ψ σ τ) * curriedPartialX φ σ τ := by
  obtain ⟨hxσ, hxτ, htσ, htτ⟩ := cgPhysical_partials hφ hψ
  rw [cgJacobian_apply, hxσ, hxτ, htσ, htτ]; ring

/-- Physical-to-hodograph Jacobian determinant
$\det \frac{\partial(\sigma, \tau)}{\partial(x, t)} = \partial_x \sigma \, \partial_t \tau -
\partial_t \sigma \, \partial_x \tau$ of `physicalToCG η u`. -/
def physicalToCGJacobian (η u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  curriedPartialX (fun x' t' ↦ (physicalToCG η u (x', t')).1) x t *
      curriedPartialY (fun x' t' ↦ (physicalToCG η u (x', t')).2) x t -
    curriedPartialY (fun x' t' ↦ (physicalToCG η u (x', t')).1) x t *
      curriedPartialX (fun x' t' ↦ (physicalToCG η u (x', t')).2) x t

lemma physicalToCGJacobian_apply (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    physicalToCGJacobian η u x t =
      curriedPartialX (fun x' t' ↦ (physicalToCG η u (x', t')).1) x t *
          curriedPartialY (fun x' t' ↦ (physicalToCG η u (x', t')).2) x t -
        curriedPartialY (fun x' t' ↦ (physicalToCG η u (x', t')).1) x t *
          curriedPartialX (fun x' t' ↦ (physicalToCG η u (x', t')).2) x t := rfl

private lemma hasDerivAt_physicalToCG_sigma_x {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hwet : (x, t) ∈ wetDomain η) (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t)) :
    HasDerivAt (fun x' ↦ (physicalToCG η u (x', t)).1)
      ((1 + curriedPartialX η x t) / (2 * Real.sqrt (x + η x t))) x := by
  have hd := (hasDerivAt_id x).add (WaterWave.hasDerivAt_curriedPartialX hη)
  have hne : x + η x t ≠ 0 := ne_of_gt (mem_wetDomain_iff.mp hwet)
  exact ((Real.hasDerivAt_sqrt hne).comp x hd).congr_deriv (by ring)

private lemma hasDerivAt_physicalToCG_sigma_t {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hwet : (x, t) ∈ wetDomain η) (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t)) :
    HasDerivAt (fun t' ↦ (physicalToCG η u (x, t')).1)
      (curriedPartialY η x t / (2 * Real.sqrt (x + η x t))) t := by
  have hd := ((hasDerivAt_const t x).add (WaterWave.hasDerivAt_curriedPartialY hη)).congr_deriv
    (by ring)
  have hne : x + η x t ≠ 0 := ne_of_gt (mem_wetDomain_iff.mp hwet)
  exact ((Real.hasDerivAt_sqrt hne).comp t hd).congr_deriv (by ring)

private lemma hasDerivAt_physicalToCG_tau_x {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    HasDerivAt (fun x' ↦ (physicalToCG η u (x', t)).2) (-curriedPartialX u x t / 2) x :=
  (((hasDerivAt_const x t).sub (WaterWave.hasDerivAt_curriedPartialX hu)).div_const
    (2 : ℝ)).congr_deriv (by ring)

private lemma hasDerivAt_physicalToCG_tau_t {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    HasDerivAt (fun t' ↦ (physicalToCG η u (x, t')).2) ((1 - curriedPartialY u x t) / 2) t :=
  ((hasDerivAt_id t).sub (WaterWave.hasDerivAt_curriedPartialY hu)).div_const (2 : ℝ)

/-- Explicit formula for the physical-to-hodograph Jacobian determinant on `wetDomain η`:
$\det \frac{\partial(\sigma, \tau)}{\partial(x, t)} =
\frac{(1 + \partial_x \eta)(1 - \partial_t u) + \partial_t \eta \, \partial_x u}
{4\sqrt{x + \eta(x, t)}}$. -/
theorem physicalToCGJacobian_eq {η u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hwet : (x, t) ∈ wetDomain η)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    physicalToCGJacobian η u x t =
      ((1 + curriedPartialX η x t) * (1 - curriedPartialY u x t) +
          curriedPartialY η x t * curriedPartialX u x t) /
        (4 * Real.sqrt (x + η x t)) := by
  rw [physicalToCGJacobian_apply, curriedPartialX_apply, curriedPartialY_apply,
    curriedPartialY_apply, curriedPartialX_apply,
    (hasDerivAt_physicalToCG_sigma_x hwet hη).deriv,
    (hasDerivAt_physicalToCG_tau_t hu).deriv,
    (hasDerivAt_physicalToCG_sigma_t hwet hη).deriv,
    (hasDerivAt_physicalToCG_tau_x hu).deriv]
  ring

/-- Inverse-Jacobian identity: where the physical-to-hodograph correspondence holds on a
neighborhood of a wet point $(x, t)$, the product of forward and backward hodograph Jacobian
determinants equals $1$ (so $\det \frac{\partial(\sigma, \tau)}{\partial(x, t)} \ne 0$). -/
theorem physicalToCGJacobian_mul_cgJacobian {η u φ ψ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {x t : ℝ}
    (hΩ : Ω ∈ 𝓝 (x, t)) (hwet : (x, t) ∈ wetDomain η)
    (hphys : IsPhysicalCGTransform η u φ ψ Ω)
    (hη : DifferentiableAt ℝ (Function.uncurry η) (x, t))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (Real.sqrt (x + η x t), (t - u x t) / 2))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (Real.sqrt (x + η x t), (t - u x t) / 2)) :
    let σ := Real.sqrt (x + η x t)
    let τ := (t - u x t) / 2
    physicalToCGJacobian η u x t * cgJacobian φ ψ σ τ = 1 := by
  dsimp only
  set σ := Real.sqrt (x + η x t); set τ := (t - u x t) / 2
  set σf : ℝ → ℝ → ℝ := fun x' t' ↦ (physicalToCG η u (x', t')).1
  set τf : ℝ → ℝ → ℝ := fun x' t' ↦ (physicalToCG η u (x', t')).2
  have hcgX : DifferentiableAt ℝ (Function.uncurry (cgPhysicalX φ ψ)) (σ, τ) := by
    have hφ2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Function.uncurry φ p ^ 2 / 2) (σ, τ) := by
      simpa only [div_eq_mul_inv, Pi.pow_apply] using (hφ.pow 2).mul_const (2⁻¹ : ℝ)
    change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
      p.1 ^ 2 - Function.uncurry ψ p + Function.uncurry φ p ^ 2 / 2) (σ, τ)
    exact ((differentiableAt_fst.pow 2).sub hψ).add hφ2
  have hcgT : DifferentiableAt ℝ (Function.uncurry (cgPhysicalT φ)) (σ, τ) := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ 2 * p.2 + Function.uncurry φ p) (σ, τ)
    exact (differentiableAt_snd.const_mul 2).add hφ
  have hσx := hasDerivAt_physicalToCG_sigma_x (u := u) hwet hη
  have hσt := hasDerivAt_physicalToCG_sigma_t (u := u) hwet hη
  have hτx := hasDerivAt_physicalToCG_tau_x (η := η) hu
  have hτt := hasDerivAt_physicalToCG_tau_t (η := η) hu
  have hsx := (Continuous.prodMk_left t).continuousAt.eventually_mem hΩ
  have hst := (Continuous.prodMk_right x).continuousAt.eventually_mem hΩ
  have hevXx : (fun x' ↦ cgPhysicalX φ ψ (σf x' t) (τf x' t)) =ᶠ[𝓝 x] id :=
    hsx.mono fun x' h ↦ let ⟨w, a, b⟩ := hphys (x', t) h; (cg_forward_of_backward w a b).2.2.1
  have hevXt : (fun t' ↦ cgPhysicalX φ ψ (σf x t') (τf x t')) =ᶠ[𝓝 t] fun _ ↦ x :=
    hst.mono fun t' h ↦ let ⟨w, a, b⟩ := hphys (x, t') h; (cg_forward_of_backward w a b).2.2.1
  have hevTx : (fun x' ↦ cgPhysicalT φ (σf x' t) (τf x' t)) =ᶠ[𝓝 x] fun _ ↦ t :=
    hsx.mono fun x' h ↦ let ⟨w, a, b⟩ := hphys (x', t) h; (cg_forward_of_backward w a b).2.2.2
  have hevTt : (fun t' ↦ cgPhysicalT φ (σf x t') (τf x t')) =ᶠ[𝓝 t] id :=
    hst.mono fun t' h ↦ let ⟨w, a, b⟩ := hphys (x, t') h; (cg_forward_of_backward w a b).2.2.2
  set a11 := curriedPartialX (cgPhysicalX φ ψ) σ τ
  set a12 := curriedPartialY (cgPhysicalX φ ψ) σ τ
  set a21 := curriedPartialX (cgPhysicalT φ) σ τ
  set a22 := curriedPartialY (cgPhysicalT φ) σ τ
  set b11 := curriedPartialX σf x t; set b12 := curriedPartialY σf x t
  set b21 := curriedPartialX τf x t; set b22 := curriedPartialY τf x t
  have h11 : a11 * b11 + a12 * b21 = 1 := by
    have hd := (WaterWave.hasDerivAt_curried_comp hcgX hσx hτx).deriv
    rw [hevXx.deriv_eq, deriv_id, ← hσx.deriv, ← hτx.deriv] at hd; exact hd.symm
  have h12 : a11 * b12 + a12 * b22 = 0 := by
    have hd := (WaterWave.hasDerivAt_curried_comp hcgX hσt hτt).deriv
    rw [hevXt.deriv_eq, deriv_const, ← hσt.deriv, ← hτt.deriv] at hd; exact hd.symm
  have h21 : a21 * b11 + a22 * b21 = 0 := by
    have hd := (WaterWave.hasDerivAt_curried_comp hcgT hσx hτx).deriv
    rw [hevTx.deriv_eq, deriv_const, ← hσx.deriv, ← hτx.deriv] at hd; exact hd.symm
  have h22 : a21 * b12 + a22 * b22 = 1 := by
    have hd := (WaterWave.hasDerivAt_curried_comp hcgT hσt hτt).deriv
    rw [hevTt.deriv_eq, deriv_id, ← hσt.deriv, ← hτt.deriv] at hd; exact hd.symm
  rw [physicalToCGJacobian_apply, cgJacobian_apply]
  change (b11 * b22 - b12 * b21) * (a11 * a22 - a12 * a21) = 1
  calc (b11 * b22 - b12 * b21) * (a11 * a22 - a12 * a21)
      = (a11 * b11 + a12 * b21) * (a21 * b12 + a22 * b22) -
          (a11 * b12 + a12 * b22) * (a21 * b11 + a22 * b21) := by ring
    _ = 1 * 1 - 0 * 0 := by rw [h11, h22, h12, h21]
    _ = 1 := by norm_num

end HodographJacobian

/-! ### Linear Carrier-Greenspan System and Cylindrical Wave Equation -/

section LinearCGAndWave

/-- Linear hyperbolic Carrier-Greenspan system on $U \subseteq \mathbb{R}^2$:
$\partial_\sigma \psi = -\sigma \partial_\tau \varphi$ and
$\partial_\tau \psi = -\sigma \partial_\sigma \varphi - 2\varphi$. -/
def IsLinearCGSystem (φ ψ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U,
    curriedPartialX ψ p.1 p.2 = -p.1 * curriedPartialY φ p.1 p.2 ∧
    curriedPartialY ψ p.1 p.2 = -p.1 * curriedPartialX φ p.1 p.2 - 2 * φ p.1 p.2

/-- Factored Jacobian identity on solutions of the linear Carrier-Greenspan system:
$J(\sigma, \tau) = \sigma((2 + \partial_\tau \varphi)^2 - (\partial_\sigma \varphi)^2)$. -/
theorem cgJacobian_eq_of_isLinearCGSystem {φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hψσ : curriedPartialX ψ σ τ = -σ * curriedPartialY φ σ τ)
    (hψτ : curriedPartialY ψ σ τ = -σ * curriedPartialX φ σ τ - 2 * φ σ τ) :
    cgJacobian φ ψ σ τ =
      σ * ((2 + curriedPartialY φ σ τ) ^ 2 - (curriedPartialX φ σ τ) ^ 2) := by
  rw [cgJacobian_eq hφ hψ, hψσ, hψτ]; ring

/-- Cylindrical wave equation $\partial_\tau^2 \psi = \partial_\sigma^2 \psi +
\sigma^{-1} \partial_\sigma \psi$ on $U \subseteq \mathbb{R}^2$. -/
def IsCylindricalWaveSolution (ψ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U,
    curriedPartialYY ψ p.1 p.2 =
      curriedPartialXX ψ p.1 p.2 + p.1⁻¹ * curriedPartialX ψ p.1 p.2

/-- Pointwise reduction of the linear Carrier-Greenspan system to the cylindrical wave equation
$\partial_\tau^2 \psi = \partial_\sigma^2 \psi + \sigma^{-1} \partial_\sigma \psi$ for $C^2$
potentials away from $\sigma = 0$. -/
theorem cg_wave_equation_at {φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {σ τ : ℝ}
    (hU : U ∈ 𝓝 (σ, τ)) (hσ : σ ≠ 0)
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (σ, τ))
    (hsys : IsLinearCGSystem φ ψ U) :
    curriedPartialYY ψ σ τ =
      curriedPartialXX ψ σ τ + σ⁻¹ * curriedPartialX ψ σ τ := by
  have hev_ψσ : (fun σ' ↦ curriedPartialX ψ σ' τ) =ᶠ[𝓝 σ]
      fun σ' ↦ -σ' * curriedPartialY φ σ' τ := by
    filter_upwards [(Continuous.prodMk_left τ).continuousAt.eventually_mem hU] with σ' hmem
    exact (hsys (σ', τ) hmem).1
  have hev_ψτ : (fun τ' ↦ curriedPartialY ψ σ τ') =ᶠ[𝓝 τ]
      fun τ' ↦ -σ * curriedPartialX φ σ τ' - 2 * φ σ τ' := by
    filter_upwards [(Continuous.prodMk_right σ).continuousAt.eventually_mem hU] with τ' hmem
    exact (hsys (σ, τ') hmem).2
  have hφτ_diff : DifferentiableAt ℝ (fun σ' ↦ curriedPartialY φ σ' τ) σ :=
    WaterWave.differentiableAt_slice_left (WaterWave.differentiableAt_uncurry_curriedPartialY hφ)
  have hφσ_diff : DifferentiableAt ℝ (fun τ' ↦ curriedPartialX φ σ τ') τ :=
    WaterWave.differentiableAt_slice_right (WaterWave.differentiableAt_uncurry_curriedPartialX hφ)
  have hφ_diff : DifferentiableAt ℝ (fun τ' ↦ φ σ τ') τ :=
    WaterWave.differentiableAt_slice_right (hφ.differentiableAt two_ne_zero)
  have hd_ψσσ : curriedPartialXX ψ σ τ =
      -curriedPartialY φ σ τ - σ * curriedPartialXY φ σ τ := by
    have hd1 : HasDerivAt (fun σ' ↦ -σ' * curriedPartialY φ σ' τ)
        ((-1) * curriedPartialY φ σ τ + (-σ) * curriedPartialXY φ σ τ) σ :=
      ((hasDerivAt_id σ).neg).mul hφτ_diff.hasDerivAt
    rw [curriedPartialXX_apply, hev_ψσ.deriv_eq, hd1.deriv]; ring
  have hd_ψττ : curriedPartialYY ψ σ τ =
      -σ * curriedPartialYX φ σ τ - 2 * curriedPartialY φ σ τ := by
    have hd2 : HasDerivAt (fun τ' ↦ -σ * curriedPartialX φ σ τ' - 2 * φ σ τ')
        (-σ * curriedPartialYX φ σ τ - 2 * curriedPartialY φ σ τ) τ :=
      (hφσ_diff.hasDerivAt.const_mul (-σ)).sub (hφ_diff.hasDerivAt.const_mul 2)
    rw [curriedPartialYY_apply, hev_ψτ.deriv_eq, hd2.deriv]
  have hinv_term : σ⁻¹ * curriedPartialX ψ σ τ = -curriedPartialY φ σ τ := by
    rw [(hsys (σ, τ) (mem_of_mem_nhds hU)).1]; field_simp [hσ]
  rw [hd_ψττ, hd_ψσσ, hinv_term,
    WaterWave.curriedPartialXY_eq_curriedPartialYX_of_contDiffAt hφ]
  ring

/-- Global reduction on an open hodograph domain $U \subseteq \{\sigma > 0\}$: every $C^2$
solution $(\varphi, \psi)$ of `IsLinearCGSystem` satisfies `IsCylindricalWaveSolution ψ U`. -/
theorem cg_wave_equation {φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hσ : ∀ p ∈ U, 0 < p.1)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hsys : IsLinearCGSystem φ ψ U) :
    IsCylindricalWaveSolution ψ U :=
  fun p hp ↦ cg_wave_equation_at (hU.mem_nhds hp) (hσ p hp).ne' (hφ p hp) hsys

private lemma deriv_scale_half (c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    deriv (fun z ↦ c * f (z / 2)) y = (c / 2) * deriv f (y / 2) := by
  by_cases hc : c = 0
  · subst hc; simp
  have hiff : DifferentiableAt ℝ (fun z ↦ c * f (z / 2)) y ↔
      DifferentiableAt ℝ f (y / 2) := by
    refine ⟨fun h ↦ ?_, fun hf ↦ (hf.comp y (differentiableAt_id.div_const 2)).const_mul c⟩
    have h1 : DifferentiableAt ℝ (fun z ↦ c * f (z / 2)) (2 * (y / 2)) := by
      rwa [mul_div_cancel₀ y two_ne_zero]
    have h2 := (h1.comp (y / 2) (differentiableAt_id.const_mul 2)).const_mul c⁻¹
    convert h2 using 1
    funext w; dsimp
    rw [mul_div_cancel_left₀ _ two_ne_zero, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  by_cases hf : DifferentiableAt ℝ f (y / 2)
  · have hd := ((hf.hasDerivAt.comp y ((hasDerivAt_id y).div_const 2)).const_mul c).deriv
    change deriv (fun z ↦ c * f (z / 2)) y = c * (deriv f (y / 2) * (1 / 2)) at hd
    rw [hd]; ring
  · rw [deriv_zero_of_not_differentiableAt fun h ↦ hf (hiff.mp h),
      deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- Rescaling the delayed time $\tau = \lambda / 2$ maps the cylindrical wave equation
$\partial_\tau^2 \psi = \partial_\sigma^2 \psi + \sigma^{-1} \partial_\sigma \psi$ to
$4 \partial_\lambda^2 \widetilde{\psi} = \partial_\sigma^2 \widetilde{\psi} +
\sigma^{-1} \partial_\sigma \widetilde{\psi}$ for $\widetilde{\psi}(\sigma, \lambda) =
\psi(\sigma, \lambda / 2)$. -/
theorem carrier03_tau_scaling (ψ : ℝ → ℝ → ℝ) (σ lam : ℝ) :
    let ψTilde : ℝ → ℝ → ℝ := fun σ' lam' ↦ ψ σ' (lam' / 2)
    curriedPartialYY ψ σ (lam / 2) =
        curriedPartialXX ψ σ (lam / 2) + σ⁻¹ * curriedPartialX ψ σ (lam / 2) ↔
      4 * curriedPartialYY ψTilde σ lam =
        curriedPartialXX ψTilde σ lam + σ⁻¹ * curriedPartialX ψTilde σ lam := by
  dsimp only
  have hy1 : (fun lam' ↦ curriedPartialY (fun σ' lam'' ↦ ψ σ' (lam'' / 2)) σ lam') =
      fun lam' ↦ (1 / 2) * curriedPartialY ψ σ (lam' / 2) := by
    funext lam'
    have h := deriv_scale_half 1 (fun τ' ↦ ψ σ τ') lam'
    simp only [one_mul] at h
    rw [curriedPartialY_apply, curriedPartialY_apply, h]
  have hy2 : curriedPartialYY (fun σ' lam'' ↦ ψ σ' (lam'' / 2)) σ lam =
      (1 / 4) * curriedPartialYY ψ σ (lam / 2) := by
    rw [curriedPartialYY_apply, hy1, deriv_scale_half (1 / 2) (fun τ' ↦ curriedPartialY ψ σ τ') lam,
      curriedPartialYY_apply]
    ring
  have hx1 : curriedPartialX (fun σ' lam'' ↦ ψ σ' (lam'' / 2)) σ lam =
      curriedPartialX ψ σ (lam / 2) := rfl
  have hx2 : curriedPartialXX (fun σ' lam'' ↦ ψ σ' (lam'' / 2)) σ lam =
      curriedPartialXX ψ σ (lam / 2) := rfl
  rw [hy2, hx1, hx2]
  constructor <;> intro h <;> linarith

/-! ### Forward Carrier-Greenspan Linearization Theorem -/

/-- Cramer-rule derivative identities relating physical and hodograph partial derivatives along a
Carrier-Greenspan hodograph map. -/
theorem cg_cramer_identities {η u φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {σ τ : ℝ}
    (hU : U ∈ 𝓝 (σ, τ))
    (hcg : IsCarrierGreenspanTransform η u φ ψ U)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hη : DifferentiableAt ℝ (Function.uncurry η)
      (cgPhysicalX φ ψ σ τ, cgPhysicalT φ σ τ))
    (hu : DifferentiableAt ℝ (Function.uncurry u)
      (cgPhysicalX φ ψ σ τ, cgPhysicalT φ σ τ)) :
    let x := cgPhysicalX φ ψ σ τ
    let t := cgPhysicalT φ σ τ
    let J := cgJacobian φ ψ σ τ
    J * curriedPartialX u x t = 2 * curriedPartialX φ σ τ ∧
      J * curriedPartialY u x t =
        (2 * σ - curriedPartialX ψ σ τ) * curriedPartialY φ σ τ +
          curriedPartialY ψ σ τ * curriedPartialX φ σ τ ∧
      J * (1 + curriedPartialX η x t) = 2 * σ * (2 + curriedPartialY φ σ τ) ∧
      J * curriedPartialY η x t =
        2 * σ * (curriedPartialY ψ σ τ - u x t * curriedPartialY φ σ τ) := by
  dsimp only
  set x := cgPhysicalX φ ψ σ τ
  set t := cgPhysicalT φ σ τ
  have hslice_σ : ∀ᶠ σ' in 𝓝 σ, (σ', τ) ∈ U :=
    (Continuous.prodMk_left τ).continuousAt.eventually_mem hU
  have hslice_τ : ∀ᶠ τ' in 𝓝 τ, (σ, τ') ∈ U :=
    (Continuous.prodMk_right σ).continuousAt.eventually_mem hU
  have hev_uσ : (fun σ' ↦ u (cgPhysicalX φ ψ σ' τ) (cgPhysicalT φ σ' τ)) =ᶠ[𝓝 σ]
      fun σ' ↦ φ σ' τ := by
    filter_upwards [hslice_σ] with σ' hmem; exact (hcg (σ', τ) hmem).1.symm
  have hev_uτ : (fun τ' ↦ u (cgPhysicalX φ ψ σ τ') (cgPhysicalT φ σ τ')) =ᶠ[𝓝 τ]
      fun τ' ↦ φ σ τ' := by
    filter_upwards [hslice_τ] with τ' hmem; exact (hcg (σ, τ') hmem).1.symm
  have hev_dσ : (fun σ' ↦ cgPhysicalX φ ψ σ' τ +
      η (cgPhysicalX φ ψ σ' τ) (cgPhysicalT φ σ' τ)) =ᶠ[𝓝 σ] fun σ' ↦ σ' ^ 2 := by
    filter_upwards [hslice_σ] with σ' hmem; exact (hcg (σ', τ) hmem).2.2.1.symm
  have hev_dτ : (fun τ' ↦ cgPhysicalX φ ψ σ τ' +
      η (cgPhysicalX φ ψ σ τ') (cgPhysicalT φ σ τ')) =ᶠ[𝓝 τ] fun _ ↦ σ ^ 2 := by
    filter_upwards [hslice_τ] with τ' hmem; exact (hcg (σ, τ') hmem).2.2.1.symm
  have hxσ := hasDerivAt_cgPhysicalX_sigma hφ hψ
  have hxτ := hasDerivAt_cgPhysicalX_tau hφ hψ
  have htσ := hasDerivAt_cgPhysicalT_sigma hφ
  have htτ := hasDerivAt_cgPhysicalT_tau hφ
  have hcomp_uσ := WaterWave.hasDerivAt_curried_comp hu hxσ htσ
  have hcomp_uτ := WaterWave.hasDerivAt_curried_comp hu hxτ htτ
  have hcomp_ησ := WaterWave.hasDerivAt_curried_comp hη hxσ htσ
  have hcomp_ητ := WaterWave.hasDerivAt_curried_comp hη hxτ htτ
  have hφ_eq_u : φ σ τ = u x t := (hcg (σ, τ) (mem_of_mem_nhds hU)).1
  have h_uσ : curriedPartialX u x t * curriedPartialX (cgPhysicalX φ ψ) σ τ +
      curriedPartialY u x t * curriedPartialX (cgPhysicalT φ) σ τ = curriedPartialX φ σ τ := by
    have h1 := hcomp_uσ.deriv
    rw [hev_uσ.deriv_eq, ← curriedPartialX_apply] at h1
    rw [curriedPartialX_apply (cgPhysicalX φ ψ), curriedPartialX_apply (cgPhysicalT φ),
      hxσ.deriv, htσ.deriv]
    exact h1.symm
  have h_uτ : curriedPartialX u x t * curriedPartialY (cgPhysicalX φ ψ) σ τ +
      curriedPartialY u x t * curriedPartialY (cgPhysicalT φ) σ τ = curriedPartialY φ σ τ := by
    have h1 := hcomp_uτ.deriv
    rw [hev_uτ.deriv_eq, ← curriedPartialY_apply] at h1
    rw [curriedPartialY_apply (cgPhysicalX φ ψ), curriedPartialY_apply (cgPhysicalT φ),
      hxτ.deriv, htτ.deriv]
    exact h1.symm
  have h_dσ : (1 + curriedPartialX η x t) * curriedPartialX (cgPhysicalX φ ψ) σ τ +
      curriedPartialY η x t * curriedPartialX (cgPhysicalT φ) σ τ = 2 * σ := by
    have hd_sq : HasDerivAt (fun σ' : ℝ ↦ σ' ^ 2) (2 * σ) σ :=
      (hasDerivAt_pow 2 σ).congr_deriv (by simp)
    have hsum := (hxσ.add hcomp_ησ).deriv
    change deriv (fun σ' ↦ cgPhysicalX φ ψ σ' τ +
      η (cgPhysicalX φ ψ σ' τ) (cgPhysicalT φ σ' τ)) σ = _ at hsum
    rw [hev_dσ.deriv_eq, hd_sq.deriv] at hsum
    rw [curriedPartialX_apply (cgPhysicalX φ ψ), curriedPartialX_apply (cgPhysicalT φ),
      hxσ.deriv, htσ.deriv]
    linarith
  have h_dτ : (1 + curriedPartialX η x t) * curriedPartialY (cgPhysicalX φ ψ) σ τ +
      curriedPartialY η x t * curriedPartialY (cgPhysicalT φ) σ τ = 0 := by
    have hsum := (hxτ.add hcomp_ητ).deriv
    change deriv (fun τ' ↦ cgPhysicalX φ ψ σ τ' +
      η (cgPhysicalX φ ψ σ τ') (cgPhysicalT φ σ τ')) τ = _ at hsum
    rw [hev_dτ.deriv_eq, deriv_const] at hsum
    rw [curriedPartialY_apply (cgPhysicalX φ ψ), curriedPartialY_apply (cgPhysicalT φ),
      hxτ.deriv, htτ.deriv]
    linarith
  obtain ⟨pxσ, pxτ, ptσ, ptτ⟩ := cgPhysical_partials hφ hψ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : cgJacobian φ ψ σ τ * curriedPartialX u x t =
        curriedPartialY (cgPhysicalT φ) σ τ * curriedPartialX φ σ τ -
          curriedPartialX (cgPhysicalT φ) σ τ * curriedPartialY φ σ τ := by
      rw [cgJacobian_apply]
      linear_combination curriedPartialY (cgPhysicalT φ) σ τ * h_uσ -
        curriedPartialX (cgPhysicalT φ) σ τ * h_uτ
    rw [h1, ptσ, ptτ]; ring
  · have h2 : cgJacobian φ ψ σ τ * curriedPartialY u x t =
        curriedPartialX (cgPhysicalX φ ψ) σ τ * curriedPartialY φ σ τ -
          curriedPartialY (cgPhysicalX φ ψ) σ τ * curriedPartialX φ σ τ := by
      rw [cgJacobian_apply]
      linear_combination curriedPartialX (cgPhysicalX φ ψ) σ τ * h_uτ -
        curriedPartialY (cgPhysicalX φ ψ) σ τ * h_uσ
    rw [h2, pxσ, pxτ, hφ_eq_u]; ring
  · have h3 : cgJacobian φ ψ σ τ * (1 + curriedPartialX η x t) =
        curriedPartialY (cgPhysicalT φ) σ τ * (2 * σ) -
          curriedPartialX (cgPhysicalT φ) σ τ * 0 := by
      rw [cgJacobian_apply]
      linear_combination curriedPartialY (cgPhysicalT φ) σ τ * h_dσ -
        curriedPartialX (cgPhysicalT φ) σ τ * h_dτ
    rw [h3, ptτ]; ring
  · have h4 : cgJacobian φ ψ σ τ * curriedPartialY η x t =
        curriedPartialX (cgPhysicalX φ ψ) σ τ * 0 -
          curriedPartialY (cgPhysicalX φ ψ) σ τ * (2 * σ) := by
      rw [cgJacobian_apply]
      linear_combination curriedPartialX (cgPhysicalX φ ψ) σ τ * h_dτ -
        curriedPartialY (cgPhysicalX φ ψ) σ τ * h_dσ
    rw [h4, pxτ, hφ_eq_u]; ring

/-- Pointwise Carrier-Greenspan linearization theorem: if $(\eta, u)$ solves the nonlinear
shallow water equations on the wet region $x + \eta(x, t) > 0$ and $(\varphi, \psi)$ satisfies
the CG hodograph relations in a neighborhood of $(\sigma, \tau)$ with $\sigma > 0$ and
$J(\sigma, \tau) \ne 0$, then $(\varphi, \psi)$ solves the linear CG system at $(\sigma, \tau)$
and $J(\sigma, \tau) = \sigma((2 + \partial_\tau \varphi)^2 - (\partial_\sigma \varphi)^2) \ne 0$.
-/
theorem cg_linear_system_at {η u φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {σ τ : ℝ}
    (hU : U ∈ 𝓝 (σ, τ)) (hσ : 0 < σ)
    (hJ : cgJacobian φ ψ σ τ ≠ 0)
    (hcg : IsCarrierGreenspanTransform η u φ ψ U)
    (hswe : IsShallowWaterSolution η u (wetDomain η))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hη : DifferentiableAt ℝ (Function.uncurry η)
      (cgPhysicalX φ ψ σ τ, cgPhysicalT φ σ τ))
    (hu : DifferentiableAt ℝ (Function.uncurry u)
      (cgPhysicalX φ ψ σ τ, cgPhysicalT φ σ τ)) :
    curriedPartialX ψ σ τ = -σ * curriedPartialY φ σ τ ∧
      curriedPartialY ψ σ τ = -σ * curriedPartialX φ σ τ - 2 * φ σ τ ∧
      cgJacobian φ ψ σ τ =
        σ * ((2 + curriedPartialY φ σ τ) ^ 2 - (curriedPartialX φ σ τ) ^ 2) ∧
      cgJacobian φ ψ σ τ ≠ 0 := by
  set x := cgPhysicalX φ ψ σ τ
  set t := cgPhysicalT φ σ τ
  obtain ⟨hφ_eq_u, _, hdepth_eq, _⟩ := hcg (σ, τ) (mem_of_mem_nhds hU)
  have hwet : (x, t) ∈ wetDomain η := by
    rw [mem_wetDomain_iff, ← hdepth_eq]; exact sq_pos_of_pos hσ
  have hcont := hswe.continuity hwet
  have hmom := hswe.momentum hwet
  obtain ⟨hc1, hc2, hc3, hc4⟩ := cg_cramer_identities hU hcg hφ hψ hη hu
  have hJ_eq := cgJacobian_eq hφ hψ
  have h_eq1 : 2 * (curriedPartialX ψ σ τ + σ * curriedPartialY φ σ τ) = 0 := by
    have hmul : cgJacobian φ ψ σ τ *
        (curriedPartialY u x t + u x t * curriedPartialX u x t + curriedPartialX η x t) = 0 := by
      rw [hmom, mul_zero]
    have halg : cgJacobian φ ψ σ τ *
        (curriedPartialY u x t + u x t * curriedPartialX u x t + curriedPartialX η x t) =
        cgJacobian φ ψ σ τ * curriedPartialY u x t +
          u x t * (cgJacobian φ ψ σ τ * curriedPartialX u x t) +
          cgJacobian φ ψ σ τ * (1 + curriedPartialX η x t) - cgJacobian φ ψ σ τ := by ring
    rw [halg, hc2, hc1, hc3, hJ_eq, ← hφ_eq_u] at hmul; linarith
  have h_eq2 : 2 * σ * (curriedPartialY ψ σ τ + σ * curriedPartialX φ σ τ + 2 * φ σ τ) = 0 := by
    have hmul : cgJacobian φ ψ σ τ *
        (curriedPartialY η x t + (x + η x t) * curriedPartialX u x t +
          (1 + curriedPartialX η x t) * u x t) = 0 := by
      rw [hcont, mul_zero]
    have halg : cgJacobian φ ψ σ τ *
        (curriedPartialY η x t + (x + η x t) * curriedPartialX u x t +
          (1 + curriedPartialX η x t) * u x t) =
        cgJacobian φ ψ σ τ * curriedPartialY η x t +
          (x + η x t) * (cgJacobian φ ψ σ τ * curriedPartialX u x t) +
          u x t * (cgJacobian φ ψ σ τ * (1 + curriedPartialX η x t)) := by ring
    rw [halg, hc4, hc1, hc3, ← hdepth_eq, ← hφ_eq_u] at hmul; linarith
  have hψσ_sol : curriedPartialX ψ σ τ = -σ * curriedPartialY φ σ τ := by linarith
  have hψτ_sol : curriedPartialY ψ σ τ = -σ * curriedPartialX φ σ τ - 2 * φ σ τ := by
    have hlin2 : curriedPartialY ψ σ τ + σ * curriedPartialX φ σ τ + 2 * φ σ τ = 0 :=
      (mul_eq_zero.mp h_eq2).resolve_left (mul_ne_zero two_ne_zero hσ.ne')
    linarith
  exact ⟨hψσ_sol, hψτ_sol, cgJacobian_eq_of_isLinearCGSystem hφ hψ hψσ_sol hψτ_sol, hJ⟩

/-- Global Carrier-Greenspan linearization theorem on an open hodograph domain $U$: if
$(\eta, u)$ solves the shallow water equations on `wetDomain η` and $(\varphi, \psi)$ is a $C^2$
hodograph transform on $U$ with $\sigma > 0$ and nonvanishing Jacobian, then $(\varphi, \psi)$
solves `IsLinearCGSystem φ ψ U` and $\psi$ solves `IsCylindricalWaveSolution ψ U`. -/
theorem cg_linear_system {η u φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hσ : ∀ p ∈ U, 0 < p.1)
    (hJ : ∀ p ∈ U, cgJacobian φ ψ p.1 p.2 ≠ 0)
    (hcg : IsCarrierGreenspanTransform η u φ ψ U)
    (hswe : IsShallowWaterSolution η u (wetDomain η))
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hη : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry η) (cgToPhysical φ ψ p))
    (hu : ∀ p ∈ U, DifferentiableAt ℝ (Function.uncurry u) (cgToPhysical φ ψ p)) :
    IsLinearCGSystem φ ψ U ∧ IsCylindricalWaveSolution ψ U := by
  have hlin : IsLinearCGSystem φ ψ U := fun p hp ↦ by
    obtain ⟨h1, h2, _, _⟩ := cg_linear_system_at (hU.mem_nhds hp) (hσ p hp) (hJ p hp) hcg hswe
      ((hφ p hp).differentiableAt two_ne_zero) ((hψ p hp).differentiableAt two_ne_zero)
      (hη p hp) (hu p hp)
    exact ⟨h1, h2⟩
  exact ⟨hlin, cg_wave_equation hU hσ hφ hlin⟩

end LinearCGAndWave

end Papers.arxiv_2304_04975
