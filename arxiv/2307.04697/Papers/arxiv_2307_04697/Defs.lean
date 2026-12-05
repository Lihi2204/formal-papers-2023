module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.WeightedHistory.Basic
public import PaperLib.Analysis.Sobolev.IntervalElliptic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearPMap

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Core Constitutive Structures, Kernels, Spatial Spaces, and Phase Space

Core mathematical structures, constitutive relations, Gurtin–Pipkin memory kernel specification,
spatial Sobolev subspaces on $(0, \pi)$, weighted past-history space $\mathcal{V}$, six-component
energy phase space $\mathcal{H}$, and operator graph-domain carrier for the one-dimensional porous
thermoelastic system of Ahmima and Fareh (`arXiv:2307.04697`), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2307_04697.PorousMedium`: positive constitutive coefficients
  $(\rho, J, c, \mu, b, \alpha, \xi)$, nonzero coupling $\beta \neq 0$, and positive-definiteness
  inequality $b^2 < \mu \xi$, together with Schur-complement positivity and coercivity constants
  `PorousMedium.mechLowerConst` and `PorousMedium.mechUpperConst`.
* Section 1 constitutive laws and mean-oscillation mode: `stressTensor`, `equilibratedStress`,
  `equilibratedBodyForce`, `entropyDensity`, and `spatialMeanMode`.
* `Papers.arxiv_2307_04697.MemoryKernel`: memory kernel $(\kappa, \kappa', \delta)$ satisfying
  hypotheses `(h1)`–`(h4)`, together with `MemoryKernel.gZero`, `MemoryKernel.cKappa`,
  `MemoryKernel.fourierKappa`, `gammaG`, and `chiG`.
* Spatial and phase-space carriers: `domainZeroPi`, `L2ZeroPi`, `H1ZeroPi`, `H1ZeroMean`,
  `L2ZeroMean`, `DirichletH1`, `HistorySpace`, `EnergySpace`, `EnergyProd`, and `OperatorDomain`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 1 (`\eqref{aa}`, `\eqref{bb}`, `\eqref{A2}`, `(h1)`–`(h4)`): `PorousMedium`,
  `stressTensor`, `equilibratedStress`, `equilibratedBodyForce`, `entropyDensity`,
  `spatialMeanMode`, `MemoryKernel`, `MemoryKernel.gZero`.
* Section 2 (`\eqref{5}`, `\eqref{6}`): `domainZeroPi`, `L2ZeroPi`, `H1ZeroPi`, `H1ZeroMean`,
  `L2ZeroMean`, `DirichletH1`, `HistorySpace`, `EnergySpace`, `EnergyProd`.
* Section 3 (`\eqref{7}`, `\eqref{8}`, $c_\kappa$): `MemoryKernel.cKappa`, `OperatorDomain`.
* Sections 4–5 ($\gamma_g$, $\chi_g$, $\widehat{\kappa}(\lambda)$): `gammaG`, `chiG`,
  `MemoryKernel.fourierKappa`.

## Formalization Notes

* In Section 1 (`\eqref{A2}` and preceding display), subtracting the spatially constant harmonic
  oscillator mode from $\phi(x, t)$ on $(0, \pi)$ requires dividing the spatial integrals $I_0 =
  \int_0^\pi \phi_0(x)\,dx$ and $I_1 = \int_0^\pi \phi_1(x)\,dx$ by the interval length $\pi$ and
  multiplying the $\sin(\sqrt{\xi / J}\,t)$ term by $\sqrt{J / \xi}$ (rather than $\sqrt{\xi / J}$)
  so that $m(0) = I_0 / \pi$, $m'(0) = I_1 / \pi$, and $\int_0^\pi (\phi_0(x) - m(0))\,dx = 0$;
  `spatialMeanMode` records the normalized harmonic mode.
* In Section 2, the ambient product display writes $L^2(0, \pi)$ for the fourth component $\psi =
  \phi_t$, whereas homogeneous Neumann boundary conditions and surjectivity of $I + \mathcal{A}$
  require zero spatial mean; `EnergySpace.psi` has type `L2ZeroMean` ($L_*^2(0, \pi)$).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open scoped ENNReal InnerProductSpace Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Porous Thermoelastic Constitutive Medium and Section 1 Relations -/

/-- Constitutive medium parameters of the one-dimensional porous thermoelastic system with
Gurtin–Pipkin heat conduction: positive coefficients $\rho, J, c, \mu, b, \alpha, \xi$, nonzero
coupling $\beta \neq 0$, and positive-definiteness inequality $b^2 < \mu \xi$. -/
@[ext]
structure PorousMedium where
  /-- Mass density $\rho > 0$. -/
  ρ : ℝ
  /-- Product of mass density and equilibrated inertia $J > 0$. -/
  J : ℝ
  /-- Heat capacity $c > 0$. -/
  c : ℝ
  /-- Elastic stiffness $\mu > 0$. -/
  μ : ℝ
  /-- Elastic–porous coupling $b > 0$. -/
  b : ℝ
  /-- Porous diffusivity $\alpha > 0$. -/
  α : ℝ
  /-- Porous stiffness $\xi > 0$. -/
  ξ : ℝ
  /-- Porous–thermal coupling $\beta \neq 0$. -/
  β : ℝ
  /-- Strict positivity of $\rho$. -/
  hρ : 0 < ρ
  /-- Strict positivity of $J$. -/
  hJ : 0 < J
  /-- Strict positivity of $c$. -/
  hc : 0 < c
  /-- Strict positivity of $\mu$. -/
  hμ : 0 < μ
  /-- Strict positivity of $b$. -/
  hb : 0 < b
  /-- Strict positivity of $\alpha$. -/
  hα : 0 < α
  /-- Strict positivity of $\xi$. -/
  hξ : 0 < ξ
  /-- Nonvanishing of $\beta$. -/
  hβ : β ≠ 0
  /-- Coercivity inequality $b^2 < \mu \xi$ ensuring positive-definite mechanical energy. -/
  hμξ : b ^ 2 < μ * ξ

namespace PorousMedium

/-- Strict positivity of the Schur complement $\xi - b^2 / \mu$. -/
theorem xi_sub_sq_div_mu_pos (P : PorousMedium) : 0 < P.ξ - P.b ^ 2 / P.μ := by
  have h : P.b ^ 2 / P.μ < P.ξ := (div_lt_iff₀ P.hμ).2 (by simpa [mul_comm] using P.hμξ)
  linarith

/-- Strict positivity of the Schur complement $\mu - b^2 / \xi$. -/
theorem mu_sub_sq_div_xi_pos (P : PorousMedium) : 0 < P.μ - P.b ^ 2 / P.ξ := by
  have h : P.b ^ 2 / P.ξ < P.μ := (div_lt_iff₀ P.hξ).2 P.hμξ
  linarith

/-- Lower coercivity constant $\frac{1}{2} \min(\mu - b^2/\xi, \xi - b^2/\mu) > 0$ for the coupled
mechanical energy density. -/
def mechLowerConst (P : PorousMedium) : ℝ :=
  (1 / 2 : ℝ) * min (P.μ - P.b ^ 2 / P.ξ) (P.ξ - P.b ^ 2 / P.μ)

/-- Definitional formula for `PorousMedium.mechLowerConst`. -/
theorem mechLowerConst_def (P : PorousMedium) :
    P.mechLowerConst = (1 / 2 : ℝ) * min (P.μ - P.b ^ 2 / P.ξ) (P.ξ - P.b ^ 2 / P.μ) := by
  rfl

/-- Strict positivity of `PorousMedium.mechLowerConst`. -/
theorem mechLowerConst_pos (P : PorousMedium) : 0 < P.mechLowerConst := by
  rw [mechLowerConst_def]
  exact mul_pos (by norm_num) (lt_min P.mu_sub_sq_div_xi_pos P.xi_sub_sq_div_mu_pos)

/-- Upper bound constant $\max(\mu, \xi) + b > 0$ for the coupled mechanical energy density. -/
def mechUpperConst (P : PorousMedium) : ℝ := max P.μ P.ξ + P.b

/-- Definitional formula for `PorousMedium.mechUpperConst`. -/
theorem mechUpperConst_def (P : PorousMedium) : P.mechUpperConst = max P.μ P.ξ + P.b := by
  rfl

/-- Strict positivity of `PorousMedium.mechUpperConst`. -/
theorem mechUpperConst_pos (P : PorousMedium) : 0 < P.mechUpperConst := by
  rw [mechUpperConst_def]
  exact add_pos (lt_of_lt_of_le P.hμ (le_max_left _ _)) P.hb

end PorousMedium

/-- Linearized one-dimensional stress tensor $T = \mu u_x + b \varphi$. -/
def stressTensor (P : PorousMedium) (u_x φ : ℝ) : ℝ :=
  P.μ * u_x + P.b * φ

/-- Definitional formula for `stressTensor`. -/
theorem stressTensor_def (P : PorousMedium) (u_x φ : ℝ) :
    stressTensor P u_x φ = P.μ * u_x + P.b * φ := by
  rfl

@[simp]
theorem stressTensor_apply (P : PorousMedium) (u_x φ : ℝ) :
    stressTensor P u_x φ = P.μ * u_x + P.b * φ := by
  rfl

/-- Linearized one-dimensional equilibrated stress $H = \alpha \varphi_x - \beta \theta$. -/
def equilibratedStress (P : PorousMedium) (φ_x θ : ℝ) : ℝ :=
  P.α * φ_x - P.β * θ

/-- Definitional formula for `equilibratedStress`. -/
theorem equilibratedStress_def (P : PorousMedium) (φ_x θ : ℝ) :
    equilibratedStress P φ_x θ = P.α * φ_x - P.β * θ := by
  rfl

@[simp]
theorem equilibratedStress_apply (P : PorousMedium) (φ_x θ : ℝ) :
    equilibratedStress P φ_x θ = P.α * φ_x - P.β * θ := by
  rfl

/-- Linearized one-dimensional equilibrated body force $G = b u_x + \xi \varphi$. -/
def equilibratedBodyForce (P : PorousMedium) (u_x φ : ℝ) : ℝ :=
  P.b * u_x + P.ξ * φ

/-- Definitional formula for `equilibratedBodyForce`. -/
theorem equilibratedBodyForce_def (P : PorousMedium) (u_x φ : ℝ) :
    equilibratedBodyForce P u_x φ = P.b * u_x + P.ξ * φ := by
  rfl

@[simp]
theorem equilibratedBodyForce_apply (P : PorousMedium) (u_x φ : ℝ) :
    equilibratedBodyForce P u_x φ = P.b * u_x + P.ξ * φ := by
  rfl

/-- Linearized volumetric entropy density $\rho \eta = -c \theta - \beta \varphi_x$. -/
def entropyDensity (P : PorousMedium) (θ φ_x : ℝ) : ℝ :=
  -P.c * θ - P.β * φ_x

/-- Definitional formula for `entropyDensity`. -/
theorem entropyDensity_def (P : PorousMedium) (θ φ_x : ℝ) :
    entropyDensity P θ φ_x = -P.c * θ - P.β * φ_x := by
  rfl

@[simp]
theorem entropyDensity_apply (P : PorousMedium) (θ φ_x : ℝ) :
    entropyDensity P θ φ_x = -P.c * θ - P.β * φ_x := by
  rfl

/-- Spatial-mean harmonic oscillator mode
$m(t) = (I_0 / \pi) \cos(\sqrt{\xi / J}\,t) + (I_1 / \pi) \sqrt{J / \xi} \sin(\sqrt{\xi / J}\,t)$
subtracted from $\phi(x, t)$ on $(0, \pi)$ to enforce zero spatial mean. -/
def spatialMeanMode (P : PorousMedium) (I₀ I₁ t : ℝ) : ℝ :=
  (I₀ / Real.pi) * Real.cos (Real.sqrt (P.ξ / P.J) * t) +
    (I₁ / Real.pi) * Real.sqrt (P.J / P.ξ) * Real.sin (Real.sqrt (P.ξ / P.J) * t)

/-- Definitional formula for `spatialMeanMode`. -/
theorem spatialMeanMode_def (P : PorousMedium) (I₀ I₁ t : ℝ) :
    spatialMeanMode P I₀ I₁ t =
      (I₀ / Real.pi) * Real.cos (Real.sqrt (P.ξ / P.J) * t) +
        (I₁ / Real.pi) * Real.sqrt (P.J / P.ξ) * Real.sin (Real.sqrt (P.ξ / P.J) * t) := by
  rfl

@[simp]
theorem spatialMeanMode_zero (P : PorousMedium) (I₀ I₁ : ℝ) :
    spatialMeanMode P I₀ I₁ 0 = I₀ / Real.pi := by
  simp [spatialMeanMode_def]

/-! ### Section 2: Gurtin–Pipkin Memory Kernel and Stability Constants -/

/-- Gurtin–Pipkin memory kernel $\kappa : \mathbb{R} \to \mathbb{R}$ with derivative $\kappa'$
and exponential decay rate $\delta > 0$ satisfying hypotheses `(h1)`–`(h4)` on $[0, \infty)$. -/
@[ext]
structure MemoryKernel where
  /-- Memory kernel $\kappa(s) = -g'(s)$. -/
  κ : ℝ → ℝ
  /-- Derivative $\kappa'$ of the memory kernel on $(0, \infty)$. -/
  κ' : ℝ → ℝ
  /-- Exponential decay constant $\delta > 0$. -/
  δ : ℝ
  /-- Strict positivity of $\delta$. -/
  hδ : 0 < δ
  /-- Continuity of $\kappa$ on $[0, \infty)$. -/
  hcont : ContinuousOn κ (Ici 0)
  /-- Integrability of $\kappa$ on $(0, \infty)$. -/
  hint : IntegrableOn κ (Ioi 0) volume
  /-- Strict positivity of $\kappa$ on $[0, \infty)$. -/
  hpos : ∀ s ≥ 0, 0 < κ s
  /-- Pointwise differentiability of $\kappa$ with derivative $\kappa'$ on $(0, \infty)$. -/
  hderiv : ∀ s > 0, HasDerivAt κ (κ' s) s
  /-- Exponential differential inequality $\kappa'(s) \le -\delta \kappa(s)$ on $[0, \infty)$. -/
  hderiv_le : ∀ s ≥ 0, κ' s ≤ -δ * κ s

namespace MemoryKernel

/-- Total kernel mass $g(0) = \int_0^\infty \kappa(s)\,ds$. -/
def gZero (K : MemoryKernel) : ℝ :=
  ∫ s in Ioi 0, K.κ s

/-- Definitional formula for `MemoryKernel.gZero`. -/
theorem gZero_def (K : MemoryKernel) : K.gZero = ∫ s in Ioi 0, K.κ s := by
  rfl

/-- Resolvent ellipticity constant $c_\kappa = \int_0^\infty \kappa(s)(1 - e^{-s})\,ds$. -/
def cKappa (K : MemoryKernel) : ℝ :=
  ∫ s in Ioi 0, K.κ s * (1 - Real.exp (-s))

/-- Definitional formula for `MemoryKernel.cKappa`. -/
theorem cKappa_def (K : MemoryKernel) :
    K.cKappa = ∫ s in Ioi 0, K.κ s * (1 - Real.exp (-s)) := by
  rfl

/-- Half-line Fourier transform
$\widehat{\kappa}(\lambda) = \int_0^\infty \kappa(s) e^{-i \lambda s}\,ds$. -/
def fourierKappa (K : MemoryKernel) (lam : ℝ) : ℂ :=
  ∫ s in Ioi 0, (K.κ s : ℂ) * Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ)))

/-- Definitional formula for `MemoryKernel.fourierKappa`. -/
theorem fourierKappa_def (K : MemoryKernel) (lam : ℝ) :
    K.fourierKappa lam =
      ∫ s in Ioi 0, (K.κ s : ℂ) * Complex.exp (-((lam : ℂ) * Complex.I * (s : ℂ))) := by
  rfl

end MemoryKernel

/-- Thermal–mechanical wave-speed mismatch constant $\gamma_g = c \mu - \rho g(0)$. -/
def gammaG (P : PorousMedium) (K : MemoryKernel) : ℝ :=
  P.c * P.μ - P.ρ * K.gZero

/-- Definitional formula for `gammaG`. -/
theorem gammaG_def (P : PorousMedium) (K : MemoryKernel) :
    gammaG P K = P.c * P.μ - P.ρ * K.gZero := by
  rfl

/-- Stability number $\chi_g = \rho / \mu - J / \alpha + \rho \beta^2 / (\alpha \gamma_g)$. -/
def chiG (P : PorousMedium) (K : MemoryKernel) : ℝ :=
  P.ρ / P.μ - P.J / P.α + P.ρ * P.β ^ 2 / (P.α * gammaG P K)

/-- Definitional formula for `chiG`. -/
theorem chiG_def (P : PorousMedium) (K : MemoryKernel) :
    chiG P K = P.ρ / P.μ - P.J / P.α + P.ρ * P.β ^ 2 / (P.α * gammaG P K) := by
  rfl

/-! ### Section 3: Spatial Sobolev Spaces, History Space, Energy Space, and Operator Domain -/

/-- The spatial interval $(0, \pi)$ as an open subset of $\mathbb{R}$. -/
abbrev domainZeroPi : Opens ℝ := ⟨Ioo 0 Real.pi, isOpen_Ioo⟩

/-- Definitional formula for `domainZeroPi`. -/
theorem domainZeroPi_def : domainZeroPi = (⟨Ioo 0 Real.pi, isOpen_Ioo⟩ : Opens ℝ) := by
  rfl

/-- Scoped finite-measure instance for Lebesgue measure restricted to $(0, \pi)$. -/
scoped instance instIsFiniteMeasureDomainZeroPi :
    IsFiniteMeasure (volume.restrict (Ioo 0 Real.pi)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 Real.pi

/-- Square-integrable functions $L^2(0, \pi)$ on the spatial interval $(0, \pi)$. -/
abbrev L2ZeroPi := Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi))

/-- First-order Hilbert Sobolev space $H^1(0, \pi)$ on $(0, \pi)$. -/
abbrev H1ZeroPi := W1p volume domainZeroPi 2

/-- Closed subspace $H_*^1(0, \pi)$ of zero-mean $H^1(0, \pi)$ functions. -/
abbrev H1ZeroMean := zeroMeanH1Submodule 0 Real.pi

/-- Closed subspace $L_*^2(0, \pi)$ of zero-mean $L^2(0, \pi)$ functions. -/
abbrev L2ZeroMean := zeroMeanL2Submodule 0 Real.pi

/-- Homogeneous Dirichlet Sobolev space $H_0^1(0, \pi)$ equipped with the gradient inner product
$\langle u, v \rangle = \langle u_x, v_x \rangle_{L^2(0, \pi)}$. -/
@[ext]
structure DirichletH1 where
  /-- Underlying zero-boundary Sobolev element in `TauCeti.W1p0`. -/
  toW1p0 : W1p0 volume domainZeroPi 2

namespace DirichletH1

/-- Injectivity of `DirichletH1.toW1p0`. -/
theorem toW1p0_injective : Function.Injective DirichletH1.toW1p0 :=
  fun _ _ h ↦ DirichletH1.ext h

/-- Zero element of `DirichletH1`. -/
instance instZero : Zero DirichletH1 := ⟨⟨0⟩⟩
/-- Addition on `DirichletH1`. -/
instance instAdd : Add DirichletH1 := ⟨fun u v ↦ ⟨u.toW1p0 + v.toW1p0⟩⟩
/-- Negation on `DirichletH1`. -/
instance instNeg : Neg DirichletH1 := ⟨fun u ↦ ⟨-u.toW1p0⟩⟩
/-- Subtraction on `DirichletH1`. -/
instance instSub : Sub DirichletH1 := ⟨fun u v ↦ ⟨u.toW1p0 - v.toW1p0⟩⟩
/-- Real scalar multiplication on `DirichletH1`. -/
instance instSMulReal : SMul ℝ DirichletH1 := ⟨fun c u ↦ ⟨c • u.toW1p0⟩⟩
/-- Natural-number scalar multiplication on `DirichletH1`. -/
instance instSMulNat : SMul ℕ DirichletH1 := ⟨fun n u ↦ ⟨n • u.toW1p0⟩⟩
/-- Integer scalar multiplication on `DirichletH1`. -/
instance instSMulInt : SMul ℤ DirichletH1 := ⟨fun n u ↦ ⟨n • u.toW1p0⟩⟩

@[simp] theorem toW1p0_zero : (0 : DirichletH1).toW1p0 = 0 := by rfl
@[simp] theorem toW1p0_add (u v : DirichletH1) : (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := by rfl
@[simp] theorem toW1p0_neg (u : DirichletH1) : (-u).toW1p0 = -u.toW1p0 := by rfl
@[simp] theorem toW1p0_sub (u v : DirichletH1) : (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := by rfl
@[simp] theorem toW1p0_smul (c : ℝ) (u : DirichletH1) : (c • u).toW1p0 = c • u.toW1p0 := by rfl

/-- Additive commutative group structure on `DirichletH1`. -/
instance instAddCommGroup : AddCommGroup DirichletH1 :=
  fast_instance% toW1p0_injective.addCommGroup _ toW1p0_zero toW1p0_add toW1p0_neg toW1p0_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `DirichletH1`. -/
instance instModuleReal : Module ℝ DirichletH1 :=
  fast_instance% toW1p0_injective.module ℝ
    { toFun := toW1p0, map_zero' := toW1p0_zero, map_add' := toW1p0_add } toW1p0_smul

/-- Membership of `(u.toW1p0 : H1ZeroPi)` in `TauCeti.w1p0Submodule`. -/
theorem coe_toW1p0_mem_w1p0Submodule (u : DirichletH1) :
    (u.toW1p0 : H1ZeroPi) ∈ w1p0Submodule volume domainZeroPi 2 :=
  (ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.toW1p0.2

/-- Vanishing endpoint trace of any `u : DirichletH1` at $x = 0$ and $x = \pi$. -/
theorem intervalTraceL_eq_zero (u : DirichletH1) :
    W1p.intervalTraceL Real.pi_pos (u.toW1p0 : H1ZeroPi) = 0 :=
  W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule Real.pi_pos (coe_toW1p0_mem_w1p0Submodule u)

/-- Inner product core on `DirichletH1` given by the $L^2(0, \pi)$ pairing of weak gradients,
with definiteness proved via the one-dimensional Dirichlet Poincaré inequality. -/
abbrev innerCore : InnerProductSpace.Core ℝ DirichletH1 where
  inner u v := ⟪W1p.gradient (u.toW1p0 : H1ZeroPi), W1p.gradient (v.toW1p0 : H1ZeroPi)⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite u hu := by
    have hsq : ‖W1p.gradient (u.toW1p0 : H1ZeroPi)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hu
    have hgrad : W1p.gradient (u.toW1p0 : H1ZeroPi) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hpoinc := IntervalSobolev.norm_value_le_of_mem_w1p0Submodule_Ioo Real.pi_pos
      (coe_toW1p0_mem_w1p0Submodule u)
    rw [hgrad, norm_zero, mul_zero] at hpoinc
    have hval : W1p.value (u.toW1p0 : H1ZeroPi) = 0 := norm_le_zero_iff.mp hpoinc
    have h0 : (u.toW1p0 : H1ZeroPi) = 0 := by
      apply W1p.ext
      · rw [hval, ← W1p.valueL_apply, map_zero]
      · rw [hgrad, ← W1p.gradientL_apply, map_zero]
    exact DirichletH1.ext (Subtype.ext h0)
  add_left u v _ := by
    rw [toW1p0_add, Submodule.coe_add, W1p.gradient_add, inner_add_left]
  smul_left u _ c := by
    rw [toW1p0_smul, SetLike.val_smul, ← W1p.gradientL_apply, map_smul,
      W1p.gradientL_apply, real_inner_smul_left, conj_trivial]

/-- Normed additive commutative group structure on `DirichletH1` induced by the gradient norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup DirichletH1 :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `DirichletH1`. -/
instance instInnerProductSpace : InnerProductSpace ℝ DirichletH1 :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Definitional gradient formula for the inner product on `DirichletH1`. -/
theorem inner_def (u v : DirichletH1) :
    ⟪u, v⟫_ℝ = ⟪W1p.gradient (u.toW1p0 : H1ZeroPi), W1p.gradient (v.toW1p0 : H1ZeroPi)⟫_ℝ := by
  rfl

/-- Definitional gradient formula for the squared norm on `DirichletH1`. -/
theorem norm_sq_def (u : DirichletH1) :
    ‖u‖ ^ 2 = ‖W1p.gradient (u.toW1p0 : H1ZeroPi)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, inner_def, real_inner_self_eq_norm_sq]

end DirichletH1

/-- Weighted past-history Hilbert space $\mathcal{V} = L^2_\kappa((0, \infty); H_0^1(0, \pi))$. -/
abbrev HistorySpace (K : MemoryKernel) :=
  Lp DirichletH1 2 (weightedHistoryMeasure K.κ)

/-- Six-component phase-space vector $U = (u, v, \phi, \psi, \theta, \eta)$ in the porous
thermoelastic energy Hilbert space
$\mathcal{H} = H_0^1(0, \pi) \times L^2(0, \pi) \times H_*^1(0, \pi) \times L_*^2(0, \pi) \times
L^2(0, \pi) \times \mathcal{V}$. -/
@[ext]
structure EnergySpace (P : PorousMedium) (K : MemoryKernel) where
  /-- Elastic displacement $u \in H_0^1(0, \pi)$. -/
  u : DirichletH1
  /-- Elastic velocity $v = u_t \in L^2(0, \pi)$. -/
  v : L2ZeroPi
  /-- Zero-mean volume fraction (porosity) $\phi \in H_*^1(0, \pi)$. -/
  phi : H1ZeroMean
  /-- Zero-mean porosity velocity $\psi = \phi_t \in L_*^2(0, \pi)$. -/
  psi : L2ZeroMean
  /-- Temperature difference $\theta \in L^2(0, \pi)$. -/
  theta : L2ZeroPi
  /-- Past thermal displacement-gradient history $\eta \in \mathcal{V}$. -/
  eta : HistorySpace K

/-- Ambient unweighted $L^2$-product space underlying `EnergySpace P K`. -/
abbrev EnergyProd (K : MemoryKernel) :=
  WithLp 2 (DirichletH1 × L2ZeroPi × H1ZeroMean × L2ZeroMean × L2ZeroPi × HistorySpace K)

/-- Graph-normed domain space $D(A)$ of a linear partial map $A : H \to_{\mathrm{l.}} H$. -/
@[ext]
structure OperatorDomain {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H →ₗ.[ℝ] H) where
  /-- Underlying vector in the domain submodule $D(A)$. -/
  elem : A.domain

end Papers.arxiv_2307_04697

end
