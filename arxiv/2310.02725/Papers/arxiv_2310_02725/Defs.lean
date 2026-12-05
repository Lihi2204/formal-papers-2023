module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import PaperLib.Dynamics.PhaseReduction.PhaseLocking
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Definitions for the Phase-Isostable Oscillator Network Framework

Shared structures, canonical carriers, and foundational definitions for Nicks, Allen, and Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`).

All downstream modules in `Papers.«arxiv-2310.02725»` import this spine so that coupled network
vector fields, unaveraged and phase-averaged interaction functions, averaged phase-isostable
network equations, `1:1` phase-locked states, connectivity/Laplacian matrices, splay phases,
`2π`-Fourier coefficients (built on Mathlib's `fourierCoeffOn`), and planar Morris–Lecar neuron
models interoperate without duplication.

## Main declarations

- `Papers.«arxiv-2310.02725».coupledNetworkRHS`, `coupledNetworkRHS_zero_strength`:
  pairwise coupled oscillator network vector field $F(x_i) + \varepsilon \sum_j w_{ij} G(x_i, x_j)$.
- `Papers.«arxiv-2310.02725».InteractionFunctions`, `averagedKernel`,
  `interactionH1` .. `interactionH6`, `averagedInteractions`,
  `periodic_averagedKernel`, `phaseAverage_shift_eq_averagedKernel`,
  `diffusive_averagedInteractions_zero`: unaveraged and phase-averaged interaction functions
  $h_1, \ldots, h_6$ and $H_1, \ldots, H_6$ together with diffusive linear coupling identities.
- `Papers.«arxiv-2310.02725».unaveragedPhaseRHS`, `unaveragedIsoRHS`,
  `averagedPhaseRHS`, `averagedIsoRHS`, `averagedNetworkRHS`, `IsPhaseLockedState`:
  unaveraged and first-order averaged $O(\varepsilon^2)$ phase-isostable network equations,
  uniform phase-shift invariance, weak-coupling reduction to `Dynamics.averagedNetworkPhaseRHS`,
  and `1:1` phase-locked states.
- `Papers.«arxiv-2310.02725».rowSum`, `graphLaplacian`, `globalCoupling`, `splayPhase`:
  connectivity row sums, graph Laplacian $\mathcal{L}$, all-to-all coupling $w_{ij} = 1 / N$, and
  uniformly spaced splay phases $\Phi_i = 2\pi i / N$.
- `Papers.«arxiv-2310.02725».phaseFourierCoeff`, `phaseFourierCoeff_eq_integral`,
  `phaseFourierCoeff_zero`, `phaseFourierCoeff_zero_eq_phaseAverage`:
  complex Fourier coefficients on $[0, 2\pi]$ via `fourierCoeffOn Real.two_pi_pos`.
- `Papers.«arxiv-2310.02725».MorrisLecar.MorrisLecarNeuron`, `defaultNeuron`,
  `defaultNeuron_valid`: planar Morris–Lecar neuron biophysical parameters and near-homoclinic
  configuration.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{eq:fullnetwork}`, `\label{eq:uncoupled}`: `coupledNetworkRHS`,
  `coupledNetworkRHS_zero_strength`.
- `\label{eqs:hs}` (`\label{eq:h1}`, `\label{eq:h4}`, `\label{eq:h5}`, `\label{eq:h6}`),
  `\label{eq:Hk}`: `InteractionFunctions`, `averagedKernel`, `interactionH1` .. `interactionH6`,
  `averagedInteractions`, `diffusive_averagedInteractions_zero`.
- `\label{eqs:pinetwork1}` (`\label{eq:phase}`, `\label{eq:iso}`),
  `\label{eqs:piaveraged}` (`\label{eq:avphase}`, `\label{eq:aviso}`),
  `\label{eqs:phaselocked1}`: `unaveragedPhaseRHS`, `unaveragedIsoRHS`, `averagedPhaseRHS`,
  `averagedIsoRHS`, `averagedNetworkRHS`, `averagedPhaseRHS_zero_iso`, `IsPhaseLockedState`.
- `\label{sec:sync}`, `\label{sec:splay}`, `\label{eqs:lambda}`: `rowSum`, `graphLaplacian`,
  `globalCoupling`, `splayPhase`, `phaseFourierCoeff`.
- `\label{sec:AppendixE}` (`\label{eqs:ML}`): `MorrisLecar.MorrisLecarNeuron`,
  `MorrisLecar.defaultNeuron`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open Dynamics MeasureTheory
open scoped BigOperators RealInnerProductSpace Matrix

/-! ### Coupled oscillator network vector field -/

section CoupledNetwork

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Right-hand side $F(x_i) + \varepsilon \sum_{j=0}^{N-1} w_{ij} G(x_i, x_j)$ of a network of $N$
identical pairwise coupled oscillators with uncoupled vector field $F$, pairwise coupling function
$G$, coupling strength $\varepsilon$, and connectivity weights $w$. -/
def coupledNetworkRHS {N : ℕ} (F : E → E) (G : E → E → E) (ε : ℝ)
    (w : Fin N → Fin N → ℝ) (x : Fin N → E) (i : Fin N) : E :=
  F (x i) + ε • ∑ j : Fin N, w i j • G (x i) (x j)

theorem coupledNetworkRHS_def {N : ℕ} (F : E → E) (G : E → E → E) (ε : ℝ)
    (w : Fin N → Fin N → ℝ) (x : Fin N → E) (i : Fin N) :
    coupledNetworkRHS F G ε w x i = F (x i) + ε • ∑ j : Fin N, w i j • G (x i) (x j) :=
  rfl

/-- At zero coupling strength $\varepsilon = 0$, the coupled network vector field reduces to the
uncoupled single-node vector field $F(x_i)$. -/
@[simp]
theorem coupledNetworkRHS_zero_strength {N : ℕ} (F : E → E) (G : E → E → E)
    (w : Fin N → Fin N → ℝ) (x : Fin N → E) (i : Fin N) :
    coupledNetworkRHS F G 0 w x i = F (x i) := by
  simp only [coupledNetworkRHS_def, zero_smul, add_zero]

end CoupledNetwork

/-! ### Unaveraged and phase-averaged interaction functions -/

/-- Bundle of the six phase-averaged pairwise interaction functions
$H_1, \ldots, H_6 : \mathbb{R} \to \mathbb{R}$ governing the $O(\varepsilon^2)$ averaged
phase-isostable network equations. -/
@[ext]
structure InteractionFunctions where
  /-- First-order phase interaction function $H_1(\chi)$. -/
  H₁ : ℝ → ℝ
  /-- Self-isostable phase interaction function $H_2(\chi)$. -/
  H₂ : ℝ → ℝ
  /-- Neighbor-isostable phase interaction function $H_3(\chi)$. -/
  H₃ : ℝ → ℝ
  /-- Zero-isostable amplitude interaction function $H_4(\chi)$. -/
  H₄ : ℝ → ℝ
  /-- Self-isostable amplitude interaction function $H_5(\chi)$. -/
  H₅ : ℝ → ℝ
  /-- Neighbor-isostable amplitude interaction function $H_6(\chi)$. -/
  H₆ : ℝ → ℝ

/-- Phase-averaged kernel $H(\chi) = \frac{1}{2\pi} \int_0^{2\pi} h(u, u + \chi)\,\mathrm{d}u$
associated to a bivariate interaction kernel $h : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def averagedKernel (h : ℝ → ℝ → ℝ) (χ : ℝ) : ℝ :=
  phaseAverage (fun u ↦ h u (u + χ))

theorem averagedKernel_def (h : ℝ → ℝ → ℝ) (χ : ℝ) :
    averagedKernel h χ = phaseAverage (fun u ↦ h u (u + χ)) :=
  rfl

/-- If $h(u, \cdot)$ is $2\pi$-periodic in its second argument for every $u$, then
`averagedKernel h` is $2\pi$-periodic. -/
theorem periodic_averagedKernel {h : ℝ → ℝ → ℝ}
    (hh : ∀ u v, h u (v + 2 * Real.pi) = h u v) :
    Function.Periodic (averagedKernel h) (2 * Real.pi) := by
  intro χ
  rw [averagedKernel_def, averagedKernel_def]
  congr 1
  funext u
  rw [← add_assoc, hh u (u + χ)]

/-- Diagonal shift reduction for a jointly $2\pi$-periodic bivariate kernel:
`phaseAverage (fun u ↦ h (u + ϕᵢ) (u + ϕⱼ)) = averagedKernel h (ϕⱼ - ϕᵢ)`. -/
theorem phaseAverage_shift_eq_averagedKernel {h : ℝ → ℝ → ℝ}
    (hh : ∀ u v, h (u + 2 * Real.pi) (v + 2 * Real.pi) = h u v) (ϕᵢ ϕⱼ : ℝ) :
    phaseAverage (fun u ↦ h (u + ϕᵢ) (u + ϕⱼ)) = averagedKernel h (ϕⱼ - ϕᵢ) :=
  phaseAverage_bivariate_shift_eq hh ϕᵢ ϕⱼ

section UnaveragedKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First unaveraged interaction kernel
$h_1(\theta_i, \theta_j) =
  \langle Z^{(0)}(\theta_i), G(x^\gamma(\theta_i), x^\gamma(\theta_j)) \rangle$. -/
noncomputable def interactionH1 (Z₀ xγ : ℝ → E) (G : E → E → E) (θᵢ θⱼ : ℝ) : ℝ :=
  bivariateNetworkCoupling Z₀ xγ G θᵢ θⱼ

/-- Second unaveraged interaction kernel
$h_2(\theta_i, \theta_j) =
  \langle Z^{(0)}(\theta_i), J_1(\theta_i, \theta_j) g^{(1)}(\theta_i) \rangle +
  \langle Z^{(1)}(\theta_i), G(x^\gamma(\theta_i), x^\gamma(\theta_j)) \rangle$. -/
noncomputable def interactionH2 (Z₀ Z₁ g₁ xγ : ℝ → E) (G : E → E → E)
    (J₁ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) : ℝ :=
  ⟪Z₀ θᵢ, J₁ θᵢ θⱼ (g₁ θᵢ)⟫ + ⟪Z₁ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫

/-- Third unaveraged interaction kernel
$h_3(\theta_i, \theta_j) =
  \langle Z^{(0)}(\theta_i), J_2(\theta_i, \theta_j) g^{(1)}(\theta_j) \rangle$. -/
noncomputable def interactionH3 (Z₀ g₁ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) : ℝ :=
  ⟪Z₀ θᵢ, J₂ θᵢ θⱼ (g₁ θⱼ)⟫

/-- Fourth unaveraged interaction kernel
$h_4(\theta_i, \theta_j) =
  \langle I^{(0)}(\theta_i), G(x^\gamma(\theta_i), x^\gamma(\theta_j)) \rangle$. -/
noncomputable def interactionH4 (I₀ xγ : ℝ → E) (G : E → E → E) (θᵢ θⱼ : ℝ) : ℝ :=
  bivariateNetworkCoupling I₀ xγ G θᵢ θⱼ

/-- Fifth unaveraged interaction kernel
$h_5(\theta_i, \theta_j) =
  \langle I^{(0)}(\theta_i), J_1(\theta_i, \theta_j) g^{(1)}(\theta_i) \rangle +
  \langle I^{(1)}(\theta_i), G(x^\gamma(\theta_i), x^\gamma(\theta_j)) \rangle$. -/
noncomputable def interactionH5 (I₀ I₁ g₁ xγ : ℝ → E) (G : E → E → E)
    (J₁ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) : ℝ :=
  ⟪I₀ θᵢ, J₁ θᵢ θⱼ (g₁ θᵢ)⟫ + ⟪I₁ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫

/-- Sixth unaveraged interaction kernel
$h_6(\theta_i, \theta_j) =
  \langle I^{(0)}(\theta_i), J_2(\theta_i, \theta_j) g^{(1)}(\theta_j) \rangle$. -/
noncomputable def interactionH6 (I₀ g₁ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) : ℝ :=
  ⟪I₀ θᵢ, J₂ θᵢ θⱼ (g₁ θⱼ)⟫

theorem interactionH1_def (Z₀ xγ : ℝ → E) (G : E → E → E) (θᵢ θⱼ : ℝ) :
    interactionH1 Z₀ xγ G θᵢ θⱼ = ⟪Z₀ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫ :=
  rfl

theorem interactionH2_def (Z₀ Z₁ g₁ xγ : ℝ → E) (G : E → E → E)
    (J₁ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    interactionH2 Z₀ Z₁ g₁ xγ G J₁ θᵢ θⱼ =
      ⟪Z₀ θᵢ, J₁ θᵢ θⱼ (g₁ θᵢ)⟫ + ⟪Z₁ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫ :=
  rfl

theorem interactionH3_def (Z₀ g₁ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    interactionH3 Z₀ g₁ J₂ θᵢ θⱼ = ⟪Z₀ θᵢ, J₂ θᵢ θⱼ (g₁ θⱼ)⟫ :=
  rfl

theorem interactionH4_def (I₀ xγ : ℝ → E) (G : E → E → E) (θᵢ θⱼ : ℝ) :
    interactionH4 I₀ xγ G θᵢ θⱼ = ⟪I₀ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫ :=
  rfl

theorem interactionH5_def (I₀ I₁ g₁ xγ : ℝ → E) (G : E → E → E)
    (J₁ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    interactionH5 I₀ I₁ g₁ xγ G J₁ θᵢ θⱼ =
      ⟪I₀ θᵢ, J₁ θᵢ θⱼ (g₁ θᵢ)⟫ + ⟪I₁ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫ :=
  rfl

theorem interactionH6_def (I₀ g₁ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    interactionH6 I₀ g₁ J₂ θᵢ θⱼ = ⟪I₀ θᵢ, J₂ θᵢ θⱼ (g₁ θⱼ)⟫ :=
  rfl

/-- Bundle of the six phase-averaged interaction functions $H_1, \ldots, H_6$ constructed from
the limit cycle $x^\gamma$, Floquet eigenfunction $g^{(1)}$, PRC/IRC expansion terms
$(Z^{(0)}, Z^{(1)}, I^{(0)}, I^{(1)})$, coupling function $G$, and partial Jacobians $J_1, J_2$. -/
noncomputable def averagedInteractions (Z₀ Z₁ I₀ I₁ g₁ xγ : ℝ → E) (G : E → E → E)
    (J₁ J₂ : ℝ → ℝ → E →L[ℝ] E) : InteractionFunctions where
  H₁ := averagedKernel (interactionH1 Z₀ xγ G)
  H₂ := averagedKernel (interactionH2 Z₀ Z₁ g₁ xγ G J₁)
  H₃ := averagedKernel (interactionH3 Z₀ g₁ J₂)
  H₄ := averagedKernel (interactionH4 I₀ xγ G)
  H₅ := averagedKernel (interactionH5 I₀ I₁ g₁ xγ G J₁)
  H₆ := averagedKernel (interactionH6 I₀ g₁ J₂)

theorem averagedInteractions_H₁_eq_pairwisePhaseCoupling (Z₀ Z₁ I₀ I₁ g₁ xγ : ℝ → E)
    (G : E → E → E) (J₁ J₂ : ℝ → ℝ → E →L[ℝ] E) (χ : ℝ) :
    (averagedInteractions Z₀ Z₁ I₀ I₁ g₁ xγ G J₁ J₂).H₁ χ =
      pairwisePhaseCoupling Z₀ xγ G χ :=
  rfl

theorem averagedInteractions_H₄_eq_pairwisePhaseCoupling (Z₀ Z₁ I₀ I₁ g₁ xγ : ℝ → E)
    (G : E → E → E) (J₁ J₂ : ℝ → ℝ → E →L[ℝ] E) (χ : ℝ) :
    (averagedInteractions Z₀ Z₁ I₀ I₁ g₁ xγ G J₁ J₂).H₄ χ =
      pairwisePhaseCoupling I₀ xγ G χ :=
  rfl

/-- Diffusive linear coupling identities: when $G(x, y) = L(y - x)$ with partial Jacobians
$J_1 = -L$ and $J_2 = L$, the phase-averaged interaction functions satisfy
$H_1(0) = 0$, $H_4(0) = 0$, $H_2(0) = -H_3(0)$, and $H_5(0) = -H_6(0)$. -/
theorem diffusive_averagedInteractions_zero (Z₀ Z₁ I₀ I₁ g₁ xγ : ℝ → E) (L : E →L[ℝ] E) :
    let H := averagedInteractions Z₀ Z₁ I₀ I₁ g₁ xγ
      (fun x y ↦ L (y - x)) (fun _ _ ↦ -L) (fun _ _ ↦ L)
    H.H₁ 0 = 0 ∧ H.H₄ 0 = 0 ∧ H.H₂ 0 = -H.H₃ 0 ∧ H.H₅ 0 = -H.H₆ 0 := by
  dsimp only [averagedInteractions, averagedKernel, interactionH1, interactionH2, interactionH3,
    interactionH4, interactionH5, interactionH6]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [bivariateNetworkCoupling_def, add_zero, sub_self, map_zero, inner_zero_right,
      phaseAverage_const]
  · simp only [bivariateNetworkCoupling_def, add_zero, sub_self, map_zero, inner_zero_right,
      phaseAverage_const]
  · have hfun : (fun u ↦ ⟪Z₀ u, (-L) (g₁ u)⟫ + ⟪Z₁ u, L (xγ (u + 0) - xγ u)⟫) =
        fun u ↦ (-1 : ℝ) * ⟪Z₀ u, L (g₁ u)⟫ := by
      funext u
      simp only [add_zero, sub_self, map_zero, inner_zero_right,
        neg_apply, inner_neg_right, neg_one_mul]
    rw [hfun, phaseAverage_smul]
    simp only [add_zero, neg_one_mul]
  · have hfun : (fun u ↦ ⟪I₀ u, (-L) (g₁ u)⟫ + ⟪I₁ u, L (xγ (u + 0) - xγ u)⟫) =
        fun u ↦ (-1 : ℝ) * ⟪I₀ u, L (g₁ u)⟫ := by
      funext u
      simp only [add_zero, sub_self, map_zero, inner_zero_right,
        neg_apply, inner_neg_right, neg_one_mul]
    rw [hfun, phaseAverage_smul]
    simp only [add_zero, neg_one_mul]

end UnaveragedKernels

/-! ### Unaveraged and averaged phase-isostable network equations -/

section NetworkEquations

variable {N : ℕ}

/-- Unaveraged $O(\varepsilon^2)$ phase network equation right-hand side
$\omega + \varepsilon \sum_j w_{ij} [h_1(\theta_i, \theta_j)
  + \psi_i h_2(\theta_i, \theta_j) + \psi_j h_3(\theta_i, \theta_j)]$. -/
def unaveragedPhaseRHS (ω ε : ℝ) (w : Fin N → Fin N → ℝ)
    (h₁ h₂ h₃ : ℝ → ℝ → ℝ) (θ ψ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω + ε * ∑ j : Fin N, w i j * (h₁ (θ i) (θ j) + ψ i * h₂ (θ i) (θ j) + ψ j * h₃ (θ i) (θ j))

/-- Unaveraged $O(\varepsilon^2)$ isostable network equation right-hand side
$\kappa \psi_i + \varepsilon \sum_j w_{ij} [h_4(\theta_i, \theta_j)
  + \psi_i h_5(\theta_i, \theta_j) + \psi_j h_6(\theta_i, \theta_j)]$. -/
def unaveragedIsoRHS (κ ε : ℝ) (w : Fin N → Fin N → ℝ)
    (h₄ h₅ h₆ : ℝ → ℝ → ℝ) (θ ψ : Fin N → ℝ) (i : Fin N) : ℝ :=
  κ * ψ i +
    ε * ∑ j : Fin N, w i j * (h₄ (θ i) (θ j) + ψ i * h₅ (θ i) (θ j) + ψ j * h₆ (θ i) (θ j))

/-- Phase component $\omega + \varepsilon \sum_j w_{ij} [H_1(\theta_j - \theta_i)
+ \psi_i H_2(\theta_j - \theta_i) + \psi_j H_3(\theta_j - \theta_i)]$ of the averaged
$O(\varepsilon^2)$ phase-isostable network vector field. -/
def averagedPhaseRHS (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ : ℝ → ℝ) (θ ψ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω + ε * ∑ j : Fin N, w i j *
    (H₁ (θ j - θ i) + ψ i * H₂ (θ j - θ i) + ψ j * H₃ (θ j - θ i))

/-- Isostable component $\kappa \psi_i + \varepsilon \sum_j w_{ij} [H_4(\theta_j - \theta_i)
+ \psi_i H_5(\theta_j - \theta_i) + \psi_j H_6(\theta_j - \theta_i)]$ of the averaged
$O(\varepsilon^2)$ phase-isostable network vector field. -/
def averagedIsoRHS (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₄ H₅ H₆ : ℝ → ℝ) (θ ψ : Fin N → ℝ) (i : Fin N) : ℝ :=
  κ * ψ i + ε * ∑ j : Fin N, w i j *
    (H₄ (θ j - θ i) + ψ i * H₅ (θ j - θ i) + ψ j * H₆ (θ j - θ i))

/-- Combined averaged $O(\varepsilon^2)$ phase-isostable network vector field on
$(\mathrm{Fin}\,N \to \mathbb{R}) \times (\mathrm{Fin}\,N \to \mathbb{R})$. -/
def averagedNetworkRHS (ω κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (x : (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (averagedPhaseRHS ω ε w H₁ H₂ H₃ x.1 x.2, averagedIsoRHS κ ε w H₄ H₅ H₆ x.1 x.2)

theorem unaveragedPhaseRHS_def (ω ε : ℝ) (w : Fin N → Fin N → ℝ)
    (h₁ h₂ h₃ : ℝ → ℝ → ℝ) (θ ψ : Fin N → ℝ) (i : Fin N) :
    unaveragedPhaseRHS ω ε w h₁ h₂ h₃ θ ψ i =
      ω + ε * ∑ j : Fin N,
        w i j * (h₁ (θ i) (θ j) + ψ i * h₂ (θ i) (θ j) + ψ j * h₃ (θ i) (θ j)) :=
  rfl

theorem unaveragedIsoRHS_def (κ ε : ℝ) (w : Fin N → Fin N → ℝ)
    (h₄ h₅ h₆ : ℝ → ℝ → ℝ) (θ ψ : Fin N → ℝ) (i : Fin N) :
    unaveragedIsoRHS κ ε w h₄ h₅ h₆ θ ψ i =
      κ * ψ i + ε * ∑ j : Fin N,
        w i j * (h₄ (θ i) (θ j) + ψ i * h₅ (θ i) (θ j) + ψ j * h₆ (θ i) (θ j)) :=
  rfl

theorem averagedPhaseRHS_def (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ : ℝ → ℝ) (θ ψ : Fin N → ℝ) (i : Fin N) :
    averagedPhaseRHS ω ε w H₁ H₂ H₃ θ ψ i =
      ω + ε * ∑ j : Fin N, w i j *
        (H₁ (θ j - θ i) + ψ i * H₂ (θ j - θ i) + ψ j * H₃ (θ j - θ i)) :=
  rfl

theorem averagedIsoRHS_def (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₄ H₅ H₆ : ℝ → ℝ) (θ ψ : Fin N → ℝ) (i : Fin N) :
    averagedIsoRHS κ ε w H₄ H₅ H₆ θ ψ i =
      κ * ψ i + ε * ∑ j : Fin N, w i j *
        (H₄ (θ j - θ i) + ψ i * H₅ (θ j - θ i) + ψ j * H₆ (θ j - θ i)) :=
  rfl

theorem averagedNetworkRHS_def (ω κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (x : (Fin N → ℝ) × (Fin N → ℝ)) :
    averagedNetworkRHS ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ x =
      (averagedPhaseRHS ω ε w H₁ H₂ H₃ x.1 x.2, averagedIsoRHS κ ε w H₄ H₅ H₆ x.1 x.2) :=
  rfl

/-- Uniform phase translation leaves `averagedPhaseRHS` invariant. -/
@[simp]
theorem averagedPhaseRHS_add_const (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ : ℝ → ℝ) (θ ψ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    averagedPhaseRHS ω ε w H₁ H₂ H₃ (fun j ↦ θ j + c) ψ i =
      averagedPhaseRHS ω ε w H₁ H₂ H₃ θ ψ i := by
  simp only [averagedPhaseRHS_def, add_sub_add_right_eq_sub]

/-- Uniform phase translation leaves `averagedIsoRHS` invariant. -/
@[simp]
theorem averagedIsoRHS_add_const (κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₄ H₅ H₆ : ℝ → ℝ) (θ ψ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    averagedIsoRHS κ ε w H₄ H₅ H₆ (fun j ↦ θ j + c) ψ i =
      averagedIsoRHS κ ε w H₄ H₅ H₆ θ ψ i := by
  simp only [averagedIsoRHS_def, add_sub_add_right_eq_sub]

/-- Uniform phase translation leaves `averagedNetworkRHS` invariant. -/
@[simp]
theorem averagedNetworkRHS_add_const (ω κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (θ ψ : Fin N → ℝ) (c : ℝ) :
    averagedNetworkRHS ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ ((fun j ↦ θ j + c), ψ) =
      averagedNetworkRHS ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ (θ, ψ) := by
  ext i <;>
    simp only [averagedNetworkRHS_def, averagedPhaseRHS_add_const, averagedIsoRHS_add_const]

/-- Weak-coupling reduction: when all isostable coordinates vanish ($\psi \equiv 0$), the averaged
phase-isostable phase equation reduces to the first-order phase-reduced network equation
`Dynamics.averagedNetworkPhaseRHS` with coupling weights $\varepsilon w_{ij}$ and interaction
function $H_1$. -/
theorem averagedPhaseRHS_zero_iso (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ : ℝ → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    averagedPhaseRHS ω ε w H₁ H₂ H₃ θ (fun _ ↦ 0) i =
      averagedNetworkPhaseRHS ω (fun r s ↦ ε * w r s) H₁ θ i := by
  simp only [averagedPhaseRHS_def, averagedNetworkPhaseRHS_def, zero_mul, add_zero,
    Finset.mul_sum, mul_assoc]

/-- A `1:1` phase-locked state $(\Phi, \Psi, \Omega)$ of the averaged $O(\varepsilon^2)$
phase-isostable network equations. -/
def IsPhaseLockedState (ω κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (Ω : ℝ) : Prop :=
  (∀ i : Fin N, averagedPhaseRHS ω ε w H₁ H₂ H₃ Φ Ψ i = Ω) ∧
  (∀ i : Fin N, averagedIsoRHS κ ε w H₄ H₅ H₆ Φ Ψ i = 0)

theorem isPhaseLockedState_def (ω κ ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (Φ Ψ : Fin N → ℝ) (Ω : ℝ) :
    IsPhaseLockedState ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ Ω ↔
      (∀ i : Fin N, averagedPhaseRHS ω ε w H₁ H₂ H₃ Φ Ψ i = Ω) ∧
      (∀ i : Fin N, averagedIsoRHS κ ε w H₄ H₅ H₆ Φ Ψ i = 0) :=
  Iff.rfl

end NetworkEquations

/-! ### Connectivity matrices, graph Laplacian, and splay phases -/

section ConnectivityAndSplay

variable {N : ℕ}

/-- Row sum $c_i = \sum_j w_{ij}$ of the connectivity matrix $w$. -/
def rowSum (w : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, w i j

/-- Graph Laplacian $\mathcal{L}$ with entries
$\mathcal{L}_{ij} = -w_{ij} + \delta_{ij} \sum_k w_{ik}$. -/
def graphLaplacian (w : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ -w i j + if i = j then rowSum w i else 0

/-- All-to-all (global) coupling matrix $w_{ij} = 1 / N$. -/
noncomputable def globalCoupling (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ) / N

/-- Uniformly spaced splay phase $\Phi_i = 2\pi i / N$. -/
noncomputable def splayPhase (N : ℕ) (i : Fin N) : ℝ :=
  2 * Real.pi * (i : ℕ) / N

@[simp, grind =]
theorem rowSum_apply (w : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    rowSum w i = ∑ j : Fin N, w i j :=
  rfl

@[simp, grind =]
theorem graphLaplacian_apply (w : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    graphLaplacian w i j = -w i j + if i = j then rowSum w i else 0 :=
  rfl

@[simp, grind =]
theorem globalCoupling_apply (N : ℕ) (i j : Fin N) :
    globalCoupling N i j = (1 : ℝ) / N :=
  rfl

@[simp, grind =]
theorem splayPhase_apply (N : ℕ) (i : Fin N) :
    splayPhase N i = 2 * Real.pi * (i : ℕ) / N :=
  rfl

/-- Every row sum of `globalCoupling N` equals $1$ when $N \ge 1$. -/
theorem rowSum_globalCoupling {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    rowSum (globalCoupling N) i = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [rowSum_apply, globalCoupling_apply, hN0]

/-- Entries of the graph Laplacian of `globalCoupling N` for $N \ge 1$:
$\mathcal{L}_{ij} = \delta_{ij} - 1 / N$. -/
theorem graphLaplacian_globalCoupling_apply {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    graphLaplacian (globalCoupling N) i j = (if i = j then (1 : ℝ) else 0) - (1 : ℝ) / N := by
  rw [graphLaplacian_apply, globalCoupling_apply, rowSum_globalCoupling hN]
  ring

end ConnectivityAndSplay

/-! ### Canonical `2π`-Fourier coefficients via `fourierCoeffOn` -/

/-- Complex Fourier coefficient $(f)_n = \frac{1}{2\pi} \int_0^{2\pi} f(t) e^{-i n t}\,\mathrm{d}t$
of a real-valued function $f : \mathbb{R} \to \mathbb{R}$ on $[0, 2\pi]$, defined via Mathlib's
canonical `fourierCoeffOn`. -/
noncomputable def phaseFourierCoeff (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun t ↦ (f t : ℂ)) n

theorem phaseFourierCoeff_def (f : ℝ → ℝ) (n : ℤ) :
    phaseFourierCoeff f n = fourierCoeffOn Real.two_pi_pos (fun t ↦ (f t : ℂ)) n :=
  rfl

/-- Integral representation of `phaseFourierCoeff` on $[0, 2\pi]$:
$(f)_n = (2\pi)^{-1} \int_0^{2\pi} f(t) \exp(-i n t)\,\mathrm{d}t$. -/
theorem phaseFourierCoeff_eq_integral (f : ℝ → ℝ) (n : ℤ) :
    phaseFourierCoeff f n =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (f t : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) := by
  have : Fact (0 < 2 * Real.pi - 0) := ⟨sub_pos.mpr Real.two_pi_pos⟩
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [phaseFourierCoeff_def, fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [fourier_coe_apply]
  simp only [sub_zero, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_comm]
  congr 1
  congr 1
  field_simp [hpi]

/-- The $n = 0$ Fourier coefficient is the real $[0, 2\pi]$ average coerced to $\mathbb{C}$. -/
theorem phaseFourierCoeff_zero (f : ℝ → ℝ) :
    phaseFourierCoeff f 0 =
      (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t : ℝ) : ℂ) := by
  rw [phaseFourierCoeff_eq_integral]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- Compatibility with `Dynamics.phaseAverage`: the $n = 0$ Fourier coefficient equals
`(phaseAverage f : ℂ)`. -/
theorem phaseFourierCoeff_zero_eq_phaseAverage (f : ℝ → ℝ) :
    phaseFourierCoeff f 0 = (phaseAverage f : ℂ) := by
  rw [phaseFourierCoeff_zero, phaseAverage_def]

/-! ### Planar Morris–Lecar neuron configuration -/

namespace MorrisLecar

/-- Biophysical configuration of a planar Morris–Lecar neuron model. -/
@[ext]
structure MorrisLecarNeuron where
  /-- Membrane capacitance $C_m$. -/
  Cm : ℝ
  /-- Applied bias current $I_b$. -/
  Ib : ℝ
  /-- Leakage conductance $g_L$. -/
  gL : ℝ
  /-- Potassium conductance $g_K$. -/
  gK : ℝ
  /-- Calcium conductance $g_{\mathrm{Ca}}$. -/
  gCa : ℝ
  /-- Leakage reversal potential $E_L$. -/
  EL : ℝ
  /-- Potassium reversal potential $E_K$. -/
  EK : ℝ
  /-- Calcium reversal potential $E_{\mathrm{Ca}}$. -/
  ECa : ℝ
  /-- Half-activation voltage $V_1$ for calcium channels. -/
  V₁ : ℝ
  /-- Slope scale $V_2$ for calcium channel activation. -/
  V₂ : ℝ
  /-- Half-activation voltage $V_3$ for potassium channels. -/
  V₃ : ℝ
  /-- Slope scale $V_4$ for potassium channel activation. -/
  V₄ : ℝ
  /-- Potassium recovery rate scale $\phi$. -/
  φ : ℝ

/-- Near-homoclinic Morris–Lecar neuron configuration from Appendix E (`Ib = 0.075`). -/
def defaultNeuron : MorrisLecarNeuron where
  Cm := 1
  Ib := 0.075
  gL := 0.5
  gK := 2
  gCa := 1
  EL := -0.5
  EK := -0.7
  ECa := 1
  V₁ := -0.01
  V₂ := 0.15
  V₃ := 0.1
  V₄ := 0.145
  φ := 1.15

/-- The near-homoclinic configuration `defaultNeuron` satisfies all non-degeneracy and positivity
hypotheses (`Cm ≠ 0`, `φ ≠ 0`, `0 < V₂`, and `0 < V₄`). -/
theorem defaultNeuron_valid :
    defaultNeuron.Cm ≠ 0 ∧ defaultNeuron.φ ≠ 0 ∧
      0 < defaultNeuron.V₂ ∧ 0 < defaultNeuron.V₄ := by
  simp only [defaultNeuron]
  norm_num

end MorrisLecar

end Papers.arxiv_2310_02725
