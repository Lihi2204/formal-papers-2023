module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_03183.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# The Enskog Equation and Summational Invariants

This module formalizes the Enskog kinetic equation, the domain-adjusted pair correlation
function $g(t, \bm{X}, \bm{Y}) = g_2(t, \bm{X}, \bm{Y})\chi_D(\bm{X})\chi_D(\bm{Y})$, the
summational invariant functional equation `\eqref{eq:S1}`, the Lagrange multiplier variational
identities `\eqref{eq:variation}`–`\eqref{eq:var-pos}`, velocity integration recovering
`\eqref{eq:sum}`, and the velocity-space quadratic and spatial-jump characterizations of
Section 3 and Appendix A of Shigeru Takata and Aoto Takahashi, *Note on the summational
invariant and corresponding local Maxwellian for the Enskog equation* (`arXiv:2312.03183`,
`Note20231128.tex`).

## Main declarations

* `domainIndicator`: domain indicator function $\chi_D(\bm{X}) = \mathbf{1}_D(\bm{X})$.
* `domainCorr`, `domainCorr_symm`: domain-adjusted correlation function
  $g(t, \bm{X}, \bm{Y}) = g_2(t, \bm{X}, \bm{Y}) \chi_D(\bm{X}) \chi_D(\bm{Y})$ and its
  symmetry $g(t, \bm{X}, \bm{Y}) = g(t, \bm{Y}, \bm{X})$.
* `enskogGain`, `enskogLoss`, `enskogCollision`, `massDensity`, `SatisfiesEnskogEqOn`:
  the Enskog gain and loss collision integrals (`\eqref{eq:2.2}`, `\eqref{eq:2.3}`), net
  collision operator $J(f) = J^G(f) - J^L(f)$, macroscopic mass density
  $\rho = \int_{\mathbb{R}^3} f\,d\bm{\xi}$ (`\eqref{eq:density}`), and full kinetic PDE
  $\partial_t f + \bm{\xi} \cdot \nabla_{\bm{X}} f = J(f)$ on $D$ (`\eqref{eq:2.1}`).
* `IsSummationalInvariantOn`: summational invariant functional equation `\eqref{eq:S1}`:
  $\Psi(\bm{X} - \sigma\bm{\alpha}, \bm{\xi}_*') + \Psi(\bm{X}, \bm{\xi}') =
  \Psi(\bm{X} - \sigma\bm{\alpha}, \bm{\xi}_*) + \Psi(\bm{X}, \bm{\xi})$ for
  $\bm{X}, \bm{X} - \sigma\bm{\alpha} \in D$.
* `affineQuadInvariant`: canonical 8-parameter family
  $\Psi(\bm{X}, \bm{\xi}) = \langle \bm{\lambda} - \bm{X} \times \bm{\gamma}, \bm{\xi}\rangle +
  \mu \|\bm{\xi}\|^2 + \beta(\bm{X})$ (`\eqref{eq:sum}`).
* `isSummationalInvariantOn_affineQuad`: every `affineQuadInvariant` satisfies `\eqref{eq:S1}` on
  every spatial domain $D$.
* `lagrange_variational_identities`, `eq_affineQuadInvariant_of_hasFDerivAt_vel`: exact Fréchet
  derivative stationarity conditions `\eqref{eq:variation}` and `\eqref{eq:var-pos}` (with
  arbitrary $\beta(\bm{X})$) and velocity integration recovering `\eqref{eq:sum}`.
* `eq_vel_quadratic_of_isSummationalInvariantOn`: Appendix A / Cauchy--Boltzmann characterization
  showing that any velocity-differentiable summational invariant at an interior point $\bm{X}$
  has the quadratic form $\langle \bm{\lambda}(\bm{X}), \bm{\xi}\rangle +
  \mu(\bm{X})\|\bm{\xi}\|^2 + \beta(\bm{X})$.
* `spatial_jump_eq_of_isSummationalInvariantOn`: Appendix A spatial jump relations
  $\mu(\bm{X}) = \mu(\bm{X} - \sigma\bm{\alpha})$ and
  $\langle \bm{\lambda}(\bm{X}) - \bm{\lambda}(\bm{X} - \sigma\bm{\alpha}), \bm{\alpha}\rangle = 0$
  (`\eqref{eq:app}`).

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{MEE}`, `\label{eq:2.1}`–`\label{eq:2.3}` (lines 201–207): `enskogGain`, `enskogLoss`,
    `enskogCollision`, `SatisfiesEnskogEqOn`.
  - `\label{g-g2}`, `\label{eq:g_g2}` (lines 231–266): `domainIndicator`, `domainCorr`,
    `domainCorr_symm`.
  - `\label{eq:density}` (line 257): `massDensity`.
  - `\label{eq:S1}` (lines 283–288): `IsSummationalInvariantOn`,
    `isSummationalInvariantOn_log_iff_mul_eq`.
  - `\label{eq:variation}`, `\label{eq:var-pos}`
    (lines 330–368): `lagrange_variational_identities`,
    `eq_affineQuadInvariant_of_hasFDerivAt_vel`.
  - `\label{eq:sum}` (lines 363–366): `affineQuadInvariant`,
    `isSummationalInvariantOn_affineQuad`.
  - `\label{sec:app}`, `\label{eq:app}` (lines 1028–1044):
    `eq_vel_quadratic_of_isSummationalInvariantOn`,
    `spatial_jump_eq_of_isSummationalInvariantOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_03183

/-! ### Domain-adjusted correlation function and Enskog collision integrals -/

/-- Domain indicator $\chi_D(\bm{X}) = 1$ for $\bm{X} \in D$ and $0$ otherwise (`\eqref{g-g2}`). -/
def domainIndicator (D : Set Vec3) (X : Vec3) : ℝ :=
  D.indicator (fun _ ↦ (1 : ℝ)) X

/-- Definitional unfolding of `domainIndicator`. -/
theorem domainIndicator_def (D : Set Vec3) (X : Vec3) :
    domainIndicator D X = D.indicator (fun _ ↦ (1 : ℝ)) X := by rfl

@[simp] theorem domainIndicator_of_mem {D : Set Vec3} {X : Vec3} (hX : X ∈ D) :
    domainIndicator D X = 1 := by
  rw [domainIndicator_def]
  exact indicator_of_mem hX _

@[simp] theorem domainIndicator_of_notMem {D : Set Vec3} {X : Vec3} (hX : X ∉ D) :
    domainIndicator D X = 0 := by
  rw [domainIndicator_def]
  exact indicator_of_notMem hX _

/-- Domain-adjusted pair correlation function
$g(t, \bm{X}, \bm{Y}) = g_2(t, \bm{X}, \bm{Y}) \chi_D(\bm{X}) \chi_D(\bm{Y})$
(`\eqref{eq:g_g2}`). -/
def domainCorr (D : Set Vec3) (g₂ : Vec3 → Vec3 → ℝ) (X Y : Vec3) : ℝ :=
  g₂ X Y * domainIndicator D X * domainIndicator D Y

/-- Definitional unfolding of `domainCorr`. -/
theorem domainCorr_def (D : Set Vec3) (g₂ : Vec3 → Vec3 → ℝ) (X Y : Vec3) :
    domainCorr D g₂ X Y = g₂ X Y * domainIndicator D X * domainIndicator D Y := by rfl

theorem domainCorr_of_mem {D : Set Vec3} (g₂ : Vec3 → Vec3 → ℝ) {X Y : Vec3}
    (hX : X ∈ D) (hY : Y ∈ D) :
    domainCorr D g₂ X Y = g₂ X Y := by
  simp [domainCorr_def, hX, hY]

theorem domainCorr_eq_zero_of_notMem_left {D : Set Vec3} (g₂ : Vec3 → Vec3 → ℝ) {X Y : Vec3}
    (hX : X ∉ D) :
    domainCorr D g₂ X Y = 0 := by
  simp [domainCorr_def, hX]

theorem domainCorr_eq_zero_of_notMem_right {D : Set Vec3} (g₂ : Vec3 → Vec3 → ℝ) {X Y : Vec3}
    (hY : Y ∉ D) :
    domainCorr D g₂ X Y = 0 := by
  simp [domainCorr_def, hY]

/-- Symmetry $g(\bm{X}, \bm{Y}) = g(\bm{Y}, \bm{X})$ inherited from
$g_2(\bm{X}, \bm{Y}) = g_2(\bm{Y}, \bm{X})$. -/
theorem domainCorr_symm (D : Set Vec3) {g₂ : Vec3 → Vec3 → ℝ}
    (hg₂ : ∀ X Y : Vec3, g₂ X Y = g₂ Y X) (X Y : Vec3) :
    domainCorr D g₂ X Y = domainCorr D g₂ Y X := by
  rw [domainCorr_def, domainCorr_def, hg₂ X Y]
  ring

/-- Macroscopic mass density $\rho(\bm{X}) = \int_{\mathbb{R}^3} f(\bm{X}, \bm{\xi})\,d\bm{\xi}$
(`\eqref{eq:density}`). -/
def massDensity (f : Vec3 → Vec3 → ℝ) (X : Vec3) : ℝ :=
  ∫ ξ : Vec3, f X ξ

/-- Definitional unfolding of `massDensity`. -/
theorem massDensity_def (f : Vec3 → Vec3 → ℝ) (X : Vec3) :
    massDensity f X = ∫ ξ : Vec3, f X ξ := by rfl

/-- Enskog gain collision integral $J^G(f)(\bm{X}, \bm{\xi})$ (`\eqref{eq:2.2}`). -/
def enskogGain (σ m : ℝ) (g : Vec3 → Vec3 → ℝ) (f : Vec3 → Vec3 → ℝ) (X ξ : Vec3) : ℝ :=
  (σ ^ 2 / m) * ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1,
    g (X + σ • α.1) X * f (X + σ • α.1) (postVelStar α.1 ξ ξ_star) *
      f X (postVel α.1 ξ ξ_star) * relVelAlpha α.1 ξ ξ_star *
      heaviside (relVelAlpha α.1 ξ ξ_star) ∂sphereMeasure

/-- Enskog loss collision integral $J^L(f)(\bm{X}, \bm{\xi})$ (`\eqref{eq:2.3}`). -/
def enskogLoss (σ m : ℝ) (g : Vec3 → Vec3 → ℝ) (f : Vec3 → Vec3 → ℝ) (X ξ : Vec3) : ℝ :=
  (σ ^ 2 / m) * ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1,
    g (X - σ • α.1) X * f (X - σ • α.1) ξ_star * f X ξ *
      relVelAlpha α.1 ξ ξ_star * heaviside (relVelAlpha α.1 ξ ξ_star) ∂sphereMeasure

/-- Net Enskog collision operator $J(f) = J^G(f) - J^L(f)$ (`\eqref{eq:2.1}`). -/
def enskogCollision (σ m : ℝ) (g : Vec3 → Vec3 → ℝ) (f : Vec3 → Vec3 → ℝ) (X ξ : Vec3) : ℝ :=
  enskogGain σ m g f X ξ - enskogLoss σ m g f X ξ

theorem enskogGain_def (σ m : ℝ) (g : Vec3 → Vec3 → ℝ) (f : Vec3 → Vec3 → ℝ) (X ξ : Vec3) :
    enskogGain σ m g f X ξ =
      (σ ^ 2 / m) * ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1,
        g (X + σ • α.1) X * f (X + σ • α.1) (postVelStar α.1 ξ ξ_star) *
          f X (postVel α.1 ξ ξ_star) * relVelAlpha α.1 ξ ξ_star *
          heaviside (relVelAlpha α.1 ξ ξ_star) ∂sphereMeasure := by rfl

theorem enskogLoss_def (σ m : ℝ) (g : Vec3 → Vec3 → ℝ) (f : Vec3 → Vec3 → ℝ) (X ξ : Vec3) :
    enskogLoss σ m g f X ξ =
      (σ ^ 2 / m) * ∫ ξ_star : Vec3, ∫ α : Metric.sphere (0 : Vec3) 1,
        g (X - σ • α.1) X * f (X - σ • α.1) ξ_star * f X ξ *
          relVelAlpha α.1 ξ ξ_star * heaviside (relVelAlpha α.1 ξ ξ_star) ∂sphereMeasure := by rfl

theorem enskogCollision_def (σ m : ℝ) (g : Vec3 → Vec3 → ℝ) (f : Vec3 → Vec3 → ℝ) (X ξ : Vec3) :
    enskogCollision σ m g f X ξ = enskogGain σ m g f X ξ - enskogLoss σ m g f X ξ := by rfl

/-- Classical solution predicate for the Enskog equation (`\eqref{eq:2.1}`):
$\frac{\partial f}{\partial t} + \xi_i \frac{\partial f}{\partial X_i} = J(f)$ for all
$t \in \mathbb{R}$, $\bm{X} \in D$, and $\bm{\xi} \in \mathbb{R}^3$. -/
def SatisfiesEnskogEqOn (D : Set Vec3) (σ m : ℝ) (g : ℝ → Vec3 → Vec3 → ℝ)
    (f : ℝ → Vec3 → Vec3 → ℝ) : Prop :=
  ∀ (t : ℝ) (X : Vec3), X ∈ D → ∀ ξ : Vec3,
    ∃ (df_dt : ℝ) (df_dX : Vec3 →L[ℝ] ℝ),
      HasDerivAt (fun s ↦ f s X ξ) df_dt t ∧
      HasFDerivAt (fun Y ↦ f t Y ξ) df_dX X ∧
      df_dt + df_dX ξ = enskogCollision σ m (g t) (f t) X ξ

theorem satisfiesEnskogEqOn_def (D : Set Vec3) (σ m : ℝ) (g : ℝ → Vec3 → Vec3 → ℝ)
    (f : ℝ → Vec3 → Vec3 → ℝ) :
    SatisfiesEnskogEqOn D σ m g f =
      ∀ (t : ℝ) (X : Vec3), X ∈ D → ∀ ξ : Vec3,
        ∃ (df_dt : ℝ) (df_dX : Vec3 →L[ℝ] ℝ),
          HasDerivAt (fun s ↦ f s X ξ) df_dt t ∧
          HasFDerivAt (fun Y ↦ f t Y ξ) df_dX X ∧
          df_dt + df_dX ξ = enskogCollision σ m (g t) (f t) X ξ := by rfl

@[simp] theorem satisfiesEnskogEqOn_iff {D : Set Vec3} {σ m : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ}
    {f : ℝ → Vec3 → Vec3 → ℝ} :
    SatisfiesEnskogEqOn D σ m g f ↔
      ∀ (t : ℝ) (X : Vec3), X ∈ D → ∀ ξ : Vec3,
        ∃ (df_dt : ℝ) (df_dX : Vec3 →L[ℝ] ℝ),
          HasDerivAt (fun s ↦ f s X ξ) df_dt t ∧
          HasFDerivAt (fun Y ↦ f t Y ξ) df_dX X ∧
          df_dt + df_dX ξ = enskogCollision σ m (g t) (f t) X ξ := Iff.rfl

/-! ### Summational invariant functional equation (`\eqref{eq:S1}`) -/

/-- A function $\Psi : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$ (representing $\ln f$)
is a summational invariant on a spatial domain $D$ at molecular diameter $\sigma$ if
$\Psi(\bm{X} - \sigma\bm{\alpha}, \bm{\xi}_*') + \Psi(\bm{X}, \bm{\xi}') =
\Psi(\bm{X} - \sigma\bm{\alpha}, \bm{\xi}_*) + \Psi(\bm{X}, \bm{\xi})$
for all unit vectors $\bm{\alpha} \in S^2$, all $\bm{\xi}, \bm{\xi}_* \in \mathbb{R}^3$, and all
$\bm{X} \in D$ such that $\bm{X} - \sigma\bm{\alpha} \in D$ (`\eqref{eq:S1}`). -/
def IsSummationalInvariantOn (D : Set Vec3) (σ : ℝ) (Ψ : Vec3 → Vec3 → ℝ) : Prop :=
  ∀ (α : Metric.sphere (0 : Vec3) 1) (X ξ ξ_star : Vec3),
    X ∈ D → X - σ • α.1 ∈ D →
    Ψ (X - σ • α.1) (postVelStar α.1 ξ ξ_star) + Ψ X (postVel α.1 ξ ξ_star) =
      Ψ (X - σ • α.1) ξ_star + Ψ X ξ

theorem isSummationalInvariantOn_def (D : Set Vec3) (σ : ℝ) (Ψ : Vec3 → Vec3 → ℝ) :
    IsSummationalInvariantOn D σ Ψ =
      ∀ (α : Metric.sphere (0 : Vec3) 1) (X ξ ξ_star : Vec3),
        X ∈ D → X - σ • α.1 ∈ D →
        Ψ (X - σ • α.1) (postVelStar α.1 ξ ξ_star) + Ψ X (postVel α.1 ξ ξ_star) =
          Ψ (X - σ • α.1) ξ_star + Ψ X ξ := by rfl

@[simp] theorem isSummationalInvariantOn_iff {D : Set Vec3} {σ : ℝ} {Ψ : Vec3 → Vec3 → ℝ} :
    IsSummationalInvariantOn D σ Ψ ↔
      ∀ (α : Metric.sphere (0 : Vec3) 1) (X ξ ξ_star : Vec3),
        X ∈ D → X - σ • α.1 ∈ D →
        Ψ (X - σ • α.1) (postVelStar α.1 ξ ξ_star) + Ψ X (postVel α.1 ξ ξ_star) =
          Ψ (X - σ • α.1) ξ_star + Ψ X ξ := Iff.rfl

/-- Equivalence between the logarithmic summational invariant condition `\eqref{eq:S1}` on
$\ln f$ and pre/post-collisional product conservation for strictly positive distribution
functions $f > 0$. -/
theorem isSummationalInvariantOn_log_iff_mul_eq {D : Set Vec3} {σ : ℝ} {f : Vec3 → Vec3 → ℝ}
    (hf_pos : ∀ X ∈ D, ∀ ξ : Vec3, 0 < f X ξ) :
    IsSummationalInvariantOn D σ (fun X ξ ↦ Real.log (f X ξ)) ↔
      ∀ (α : Metric.sphere (0 : Vec3) 1) (X ξ ξ_star : Vec3),
        X ∈ D → X - σ • α.1 ∈ D →
        f (X - σ • α.1) (postVelStar α.1 ξ ξ_star) * f X (postVel α.1 ξ ξ_star) =
          f (X - σ • α.1) ξ_star * f X ξ := by
  constructor
  · intro h α X ξ ξ_star hX hXα
    have hlog := h α X ξ ξ_star hX hXα
    have hp1 := hf_pos _ hXα (postVelStar α.1 ξ ξ_star)
    have hp2 := hf_pos _ hX (postVel α.1 ξ ξ_star)
    have hp3 := hf_pos _ hXα ξ_star
    have hp4 := hf_pos _ hX ξ
    rw [← Real.log_mul hp1.ne' hp2.ne', ← Real.log_mul hp3.ne' hp4.ne'] at hlog
    exact Real.log_injOn_pos (mul_pos hp1 hp2) (mul_pos hp3 hp4) hlog
  · intro h α X ξ ξ_star hX hXα
    have hmul := h α X ξ ξ_star hX hXα
    have hp1 := hf_pos _ hXα (postVelStar α.1 ξ ξ_star)
    have hp2 := hf_pos _ hX (postVel α.1 ξ ξ_star)
    have hp3 := hf_pos _ hXα ξ_star
    have hp4 := hf_pos _ hX ξ
    rw [← Real.log_mul hp1.ne' hp2.ne', ← Real.log_mul hp3.ne' hp4.ne', hmul]

/-- Canonical Enskog summational invariant form (`\eqref{eq:sum}`):
$\Psi(\bm{X}, \bm{\xi}) = (\bm{\lambda} - \bm{X} \times \bm{\gamma}) \cdot \bm{\xi} +
\mu \|\bm{\xi}\|^2 + \beta(\bm{X})$. -/
def affineQuadInvariant (lam gam : Vec3) (μ : ℝ) (β : Vec3 → ℝ) (X ξ : Vec3) : ℝ :=
  ⟪lam - crossVec X gam, ξ⟫ + μ * ‖ξ‖ ^ 2 + β X

/-- Definitional unfolding of `affineQuadInvariant`. -/
theorem affineQuadInvariant_def (lam gam : Vec3) (μ : ℝ) (β : Vec3 → ℝ) (X ξ : Vec3) :
    affineQuadInvariant lam gam μ β X ξ =
      ⟪lam - crossVec X gam, ξ⟫ + μ * ‖ξ‖ ^ 2 + β X := by rfl

/-- Every function of the form `\eqref{eq:sum}` is a summational invariant on every spatial domain
$D$, even in the presence of arbitrary physical boundaries. -/
theorem isSummationalInvariantOn_affineQuad (D : Set Vec3) (σ : ℝ)
    (lam gam : Vec3) (μ : ℝ) (β : Vec3 → ℝ) :
    IsSummationalInvariantOn D σ (affineQuadInvariant lam gam μ β) := by
  intro α X ξ ξ_star _ _
  have hα : ‖α.1‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
  have hlin1 : ⟪lam - crossVec (X - σ • α.1) gam, postVelStar α.1 ξ ξ_star⟫ +
      ⟪lam - crossVec X gam, postVel α.1 ξ ξ_star⟫ =
      ⟪lam - crossVec (X - σ • α.1) gam, ξ_star⟫ + ⟪lam - crossVec X gam, ξ⟫ := by
    rw [postVelStar_def, postVel_def, inner_sub_right, inner_add_right,
      inner_smul_right, inner_smul_right]
    have hdiff : ⟪lam - crossVec X gam, α.1⟫ - ⟪lam - crossVec (X - σ • α.1) gam, α.1⟫ = 0 := by
      have hvec : (lam - crossVec X gam) - (lam - crossVec (X - σ • α.1) gam) =
          -(σ • crossVec α.1 gam) := by
        rw [crossVec_sub_left, crossVec_smul_left]
        abel
      rw [← inner_sub_left, hvec, inner_neg_left, inner_smul_left,
        real_inner_comm α.1 (crossVec α.1 gam), inner_self_crossVec]
      ring
    linarith [mul_eq_zero_of_right ⟪ξ_star - ξ, α.1⟫ hdiff]
  have hquad : μ * ‖postVelStar α.1 ξ ξ_star‖ ^ 2 + μ * ‖postVel α.1 ξ ξ_star‖ ^ 2 =
      μ * ‖ξ_star‖ ^ 2 + μ * ‖ξ‖ ^ 2 := by
    rw [← mul_add, ← mul_add, add_comm (‖postVelStar α.1 ξ ξ_star‖ ^ 2),
      norm_sq_postVel_add_norm_sq_postVelStar hα ξ ξ_star, add_comm (‖ξ_star‖ ^ 2)]
  simp only [affineQuadInvariant_def]
  linarith

/-! ### Lagrange multiplier variational identities (`\eqref{eq:variation}`, `\eqref{eq:var-pos}`) -/

private lemma hasFDerivAt_norm_sq_vec3 (v : Vec3) :
    HasFDerivAt (fun u : Vec3 ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
  convert TauCeti.hasFDerivAt_norm_sq_sub (0 : Vec3) v using 1
  · ext u
    rw [sub_zero]
  · ext w
    simp [two_smul]

/-- Exact Fréchet derivative stationarity of the Lagrangian of `\eqref{eq:S1}` with respect to the
four velocity variables $(\bm{\xi}, \bm{\xi}_*, \bm{\xi}', \bm{\xi}_*')$ (`\eqref{eq:variation}`)
and spatial position $\bm{X}$ (`\eqref{eq:var-pos}`) for $\Psi = \mathrm{affineQuadInvariant}$,
confirming that the integration constant $\beta(\bm{X})$ cancels identically and is arbitrary. -/
theorem lagrange_variational_identities (σ : ℝ) (lam gam : Vec3) (μ : ℝ) (β : Vec3 → ℝ)
    (X ξ ξ_star ξ' ξ'_star : Vec3) :
    (∀ h : Vec3,
      HasFDerivAt (fun v ↦ affineQuadInvariant lam gam μ β X v)
        (innerSL ℝ (lam + crossVec gam X + (2 * μ) • ξ)) ξ ∧
      HasFDerivAt (fun v ↦ affineQuadInvariant lam gam μ β (X - σ • h) v)
        (innerSL ℝ (lam + crossVec gam (X - σ • h) + (2 * μ) • ξ_star)) ξ_star ∧
      HasFDerivAt (fun v ↦ affineQuadInvariant lam gam μ β X v)
        (innerSL ℝ (lam + crossVec gam X + (2 * μ) • ξ')) ξ' ∧
      HasFDerivAt (fun v ↦ affineQuadInvariant lam gam μ β (X - σ • h) v)
        (innerSL ℝ (lam + crossVec gam (X - σ • h) + (2 * μ) • ξ'_star)) ξ'_star) ∧
    (∀ α : Vec3,
      HasFDerivAt
        (fun Y ↦ affineQuadInvariant lam gam μ β Y ξ +
          affineQuadInvariant lam gam μ β (Y - σ • α) ξ_star -
          affineQuadInvariant lam gam μ β Y ξ' -
          affineQuadInvariant lam gam μ β (Y - σ • α) ξ'_star)
        (innerSL ℝ (-crossVec gam (ξ + ξ_star - ξ' - ξ'_star))) X) := by
  refine ⟨fun h ↦ ?_, fun α ↦ ?_⟩
  · have hgrad (Y v : Vec3) :
        HasFDerivAt (fun u ↦ affineQuadInvariant lam gam μ β Y u)
          (innerSL ℝ (lam + crossVec gam Y + (2 * μ) • v)) v := by
      have h1 : HasFDerivAt (fun u ↦ ⟪lam - crossVec Y gam, u⟫)
          (innerSL ℝ (lam - crossVec Y gam)) v :=
        (innerSL ℝ (lam - crossVec Y gam)).hasFDerivAt
      have h2 : HasFDerivAt (fun u ↦ μ * ‖u‖ ^ 2)
          (μ • ((2 : ℝ) • innerSL ℝ v)) v :=
        (hasFDerivAt_norm_sq_vec3 v).const_mul μ
      have h3 : HasFDerivAt (fun _ : Vec3 ↦ β Y) (0 : Vec3 →L[ℝ] ℝ) v := hasFDerivAt_const _ _
      have htot := (h1.add h2).add h3
      convert htot using 1
      · ext u
        rfl
      · ext w
        simp only [add_apply, smul_apply, innerSL_apply_apply,
          smul_eq_mul, inner_add_left, inner_sub_left, inner_smul_left,
          conj_trivial, add_zero]
        have hanti : ⟪crossVec gam Y, w⟫ = -⟪crossVec Y gam, w⟫ := by
          rw [← crossVec_anticomm, inner_neg_left]
        linarith
    exact ⟨hgrad X ξ, hgrad (X - σ • h) ξ_star, hgrad X ξ', hgrad (X - σ • h) ξ'_star⟩
  · set Δξ : Vec3 := ξ + ξ_star - ξ' - ξ'_star
    set c_const : ℝ := ⟪lam, Δξ⟫ + σ * ⟪crossVec α gam, ξ_star - ξ'_star⟫ +
      μ * (‖ξ‖ ^ 2 + ‖ξ_star‖ ^ 2 - ‖ξ'‖ ^ 2 - ‖ξ'_star‖ ^ 2)
    have hfun :
        (fun Y ↦ affineQuadInvariant lam gam μ β Y ξ +
          affineQuadInvariant lam gam μ β (Y - σ • α) ξ_star -
          affineQuadInvariant lam gam μ β Y ξ' -
          affineQuadInvariant lam gam μ β (Y - σ • α) ξ'_star) =
        fun Y ↦ ⟪-crossVec gam Δξ, Y⟫ + c_const := by
      ext Y
      simp only [affineQuadInvariant_def, Δξ, c_const, inner_vec3_eq, crossVec_apply_zero,
        crossVec_apply_one, crossVec_apply_two, PiLp.sub_apply, PiLp.add_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact ((innerSL ℝ (-crossVec gam Δξ)).hasFDerivAt (x := X)).add_const c_const

/-- Integrating the velocity variational identity `\eqref{eq:variation}` with respect to $\bm{\xi}$
yields `\eqref{eq:sum}` (`affineQuadInvariant`) with integration constant
$\beta(\bm{X}) = \Psi(\bm{X}, 0)$. -/
theorem eq_affineQuadInvariant_of_hasFDerivAt_vel {Ψ : Vec3 → Vec3 → ℝ}
    {lam gam : Vec3} {μ : ℝ} {X : Vec3}
    (hvel : ∀ ξ : Vec3,
      HasFDerivAt (Ψ X) (innerSL ℝ (lam + crossVec gam X + (2 * μ) • ξ)) ξ) :
    ∀ ξ : Vec3, Ψ X ξ = affineQuadInvariant lam gam μ (fun Y ↦ Ψ Y 0) X ξ := by
  intro ξ
  have hconst :
      Ψ X ξ - affineQuadInvariant lam gam μ (fun Y ↦ Ψ Y 0) X ξ =
        Ψ X 0 - affineQuadInvariant lam gam μ (fun Y ↦ Ψ Y 0) X 0 := by
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun u ↦ Ψ X u - affineQuadInvariant lam gam μ (fun Y ↦ Ψ Y 0) X u)
      convex_univ ?_ (fun v _ ↦ ?_) (mem_univ ξ) (mem_univ 0)
    · intro v _
      have haff := ((lagrange_variational_identities 0 lam gam μ (fun Y ↦ Ψ Y 0) X v 0 0 0).1 0).1
      exact ((hvel v).sub haff).differentiableAt.differentiableWithinAt
    · rw [fderivWithin_univ]
      have haff := ((lagrange_variational_identities 0 lam gam μ (fun Y ↦ Ψ Y 0) X v 0 0 0).1 0).1
      have hd : HasFDerivAt
          (fun u ↦ Ψ X u - affineQuadInvariant lam gam μ (fun Y ↦ Ψ Y 0) X u)
          (0 : Vec3 →L[ℝ] ℝ) v := by
        convert (hvel v).sub haff using 1
        exact (sub_self _).symm
      exact hd.fderiv
  have h0 : affineQuadInvariant lam gam μ (fun Y ↦ Ψ Y 0) X 0 = Ψ X 0 := by
    simp [affineQuadInvariant_def]
  rw [h0, sub_self] at hconst
  exact sub_eq_zero.mp hconst

/-! ### Converse characterization of summational invariants (Section 3 & Appendix A) -/

private lemma eq_affine_of_grad_parallel {g : Vec3 → Vec3}
    (hpar : ∀ x y : Vec3, ∃ c : ℝ, g y - g x = c • (y - x)) :
    ∃ (lam : Vec3) (μ : ℝ), ∀ ξ : Vec3, g ξ = lam + (2 * μ) • ξ := by
  obtain ⟨c₁, hc₁⟩ := hpar 0 eX
  obtain ⟨c₂, hc₂⟩ := hpar 0 eY
  simp only [sub_zero] at hc₁ hc₂
  obtain ⟨d, hd⟩ := hpar eX eY
  have hc12 : c₁ = c₂ := by
    have hdiff : g eY - g eX = c₂ • eY - c₁ • eX := by
      rw [sub_eq_iff_eq_add.mp hc₂, sub_eq_iff_eq_add.mp hc₁]
      abel
    rw [hd] at hdiff
    have h0 := congrArg (fun v : Vec3 ↦ v 0) hdiff
    have h1 := congrArg (fun v : Vec3 ↦ v 1) hdiff
    simp only [PiLp.sub_apply, PiLp.smul_apply, eX_zero, eY_zero, eX_one, eY_one,
      smul_eq_mul] at h0 h1
    linarith
  refine ⟨g 0, c₁ / 2, fun ξ ↦ ?_⟩
  have h2μ : 2 * (c₁ / 2) = c₁ := by ring
  rw [h2μ]
  obtain ⟨k, hk⟩ := hpar 0 ξ
  simp only [sub_zero] at hk
  by_cases hξX : ∃ t : ℝ, ξ = t • eX
  · obtain ⟨t, rfl⟩ := hξX
    obtain ⟨m, hm⟩ := hpar eY (t • eX)
    have hdiff : g (t • eX) - g eY = k • (t • eX) - c₁ • eY := by
      rw [sub_eq_iff_eq_add.mp hk, sub_eq_iff_eq_add.mp hc₂, hc12]
      abel
    rw [hm] at hdiff
    have h1 := congrArg (fun v : Vec3 ↦ v 1) hdiff
    simp only [PiLp.sub_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul] at h1
    have hmc : m = c₁ := by linarith
    have h0 := congrArg (fun v : Vec3 ↦ v 0) hdiff
    simp only [hmc, PiLp.sub_apply, PiLp.smul_apply, eX_zero, eY_zero, smul_eq_mul] at h0
    have hkt : k * t = c₁ * t := by linarith
    have hkt_vec : k • (t • eX) = c₁ • (t • eX) := by
      rw [smul_smul, hkt, ← smul_smul]
    rw [sub_eq_iff_eq_add.mp hk, hkt_vec, add_comm]
  · obtain ⟨m, hm⟩ := hpar eX ξ
    have hdiff : g ξ - g eX = k • ξ - c₁ • eX := by
      rw [sub_eq_iff_eq_add.mp hk, sub_eq_iff_eq_add.mp hc₁]
      abel
    rw [hm] at hdiff
    have hlin : (k - m) • ξ = (c₁ - m) • eX := by
      ext i
      have hi := congrArg (fun v : Vec3 ↦ v i) hdiff
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hkm : k = m := by
      by_contra hne
      have hne0 : k - m ≠ 0 := sub_ne_zero.mpr hne
      refine hξX ⟨(c₁ - m) / (k - m), ?_⟩
      have h1 := congrArg (fun v : Vec3 ↦ (k - m)⁻¹ • v) hlin
      simp only [smul_smul, inv_mul_cancel₀ hne0, one_smul] at h1
      rw [h1, div_eq_inv_mul, mul_comm]
    have hcm : m = c₁ := by
      rw [hkm, sub_self, zero_smul] at hlin
      have h0 := congrArg (fun v : Vec3 ↦ v 0) hlin
      simp only [PiLp.zero_apply, PiLp.smul_apply, eX_zero, smul_eq_mul] at h0
      linarith
    rw [sub_eq_iff_eq_add.mp hk, hkm, hcm, add_comm]

/-- Velocity-space Cauchy--Boltzmann characterization (Appendix A, Eq. (30)): if
$\Psi(\bm{X}, \cdot)$ is differentiable on $\mathbb{R}^3$ and satisfies `\eqref{eq:S1}` across all
collision directions $\bm{\alpha} \in S^2$ at an interior point $\bm{X}$
($B(\bm{X}, \sigma) \subseteq D$), then $\Psi(\bm{X}, \bm{\xi}) =
\langle \bm{\lambda}(\bm{X}), \bm{\xi}\rangle + \mu(\bm{X})\|\bm{\xi}\|^2 + \beta(\bm{X})$. -/
theorem eq_vel_quadratic_of_isSummationalInvariantOn {D : Set Vec3} {σ : ℝ}
    {Ψ : Vec3 → Vec3 → ℝ} (hΨ : IsSummationalInvariantOn D σ Ψ)
    {X : Vec3} (hX : X ∈ D) (hball : ∀ α : Metric.sphere (0 : Vec3) 1, X - σ • α.1 ∈ D)
    {g : Vec3 → Vec3} (hg : ∀ ξ : Vec3, HasFDerivAt (Ψ X) (innerSL ℝ (g ξ)) ξ) :
    ∃ (lam : Vec3) (μ β : ℝ), ∀ ξ : Vec3,
      Ψ X ξ = ⟪lam, ξ⟫ + μ * ‖ξ‖ ^ 2 + β := by
  have horth : ∀ (α : Metric.sphere (0 : Vec3) 1) (ξ w : Vec3) (s : ℝ),
      ⟪w, α.1⟫ = 0 → ⟪g (ξ + s • α.1) - g ξ, w⟫ = 0 := by
    intro α ξ w s hw
    have hα : ‖α.1‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
    have hα2 : ⟪α.1, α.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hα, one_pow]
    set ξ_star : Vec3 := ξ + s • α.1
    have hshift : ∀ t : ℝ,
        Ψ X (ξ + s • α.1 + t • w) =
          Ψ X (ξ + t • w) + (Ψ (X - σ • α.1) ξ_star - Ψ (X - σ • α.1) (ξ_star - s • α.1)) := by
      intro t
      have hrel : relVelAlpha α.1 (ξ + t • w) ξ_star = s := by
        rw [relVelAlpha_def]
        have hsub : ξ_star - (ξ + t • w) = s • α.1 - t • w := by
          dsimp [ξ_star]
          abel
        rw [hsub, inner_sub_left, inner_smul_left, inner_smul_left, hα2, hw]
        simp
      have hpost : postVel α.1 (ξ + t • w) ξ_star = ξ + s • α.1 + t • w := by
        rw [postVel_def, ← relVelAlpha_def, hrel]
        abel
      have hpostStar : postVelStar α.1 (ξ + t • w) ξ_star = ξ_star - s • α.1 := by
        rw [postVelStar_def, ← relVelAlpha_def, hrel]
      have h1 := hΨ α X (ξ + t • w) ξ_star hX (hball α)
      rw [hpost, hpostStar] at h1
      linarith
    have hdir (u : Vec3) :
        HasDerivAt (fun t : ℝ ↦ Ψ X (u + t • w)) ⟪g u, w⟫ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add u
      have hg0 : HasFDerivAt (Ψ X) (innerSL ℝ (g u)) (u + (0 : ℝ) • w) := by
        simpa using hg u
      have hcomp : HasDerivAt (fun t : ℝ ↦ Ψ X (u + t • w)) ((innerSL ℝ (g u)) w) 0 :=
        hg0.comp_hasDerivAt (0 : ℝ) hline
      rwa [innerSL_apply_apply] at hcomp
    have hd1 : HasDerivAt (fun t : ℝ ↦ Ψ X (ξ + s • α.1 + t • w)) ⟪g (ξ + s • α.1), w⟫ 0 :=
      hdir (ξ + s • α.1)
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ Ψ X (ξ + t • w) +
          (Ψ (X - σ • α.1) ξ_star - Ψ (X - σ • α.1) (ξ_star - s • α.1)))
        ⟪g ξ, w⟫ 0 :=
      (hdir ξ).add_const _
    have hfun : (fun t : ℝ ↦ Ψ X (ξ + s • α.1 + t • w)) =
        (fun t : ℝ ↦ Ψ X (ξ + t • w) +
          (Ψ (X - σ • α.1) ξ_star - Ψ (X - σ • α.1) (ξ_star - s • α.1))) :=
      funext hshift
    rw [hfun] at hd1
    have heq := hd1.unique hd2
    rw [inner_sub_left, heq, sub_self]
  have hpar : ∀ x y : Vec3, ∃ c : ℝ, g y - g x = c • (y - x) := by
    intro x y
    by_cases hxy : y = x
    · exact ⟨0, by simp [hxy]⟩
    · have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
      obtain ⟨a_vec, ha_def⟩ : ∃ a_vec : Vec3, a_vec = ‖y - x‖⁻¹ • (y - x) := ⟨_, rfl⟩
      have ha_norm : ‖a_vec‖ = 1 := by
        rw [ha_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]
      set α : Metric.sphere (0 : Vec3) 1 := ⟨a_vec, by rwa [mem_sphere_zero_iff_norm]⟩
      have hy : y = x + ‖y - x‖ • a_vec := by
        rw [ha_def, smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel]
      set δ : Vec3 := g y - g x
      refine ⟨‖y - x‖⁻¹ * ⟪δ, a_vec⟫, ?_⟩
      have hα2 : ⟪a_vec, a_vec⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, ha_norm, one_pow]
      have hdiff_orth : ∀ w : Vec3, ⟪δ - ⟪δ, a_vec⟫ • a_vec, w⟫ = 0 := by
        intro w
        have hw_perp : ⟪w - ⟪w, a_vec⟫ • a_vec, a_vec⟫ = 0 := by
          rw [inner_sub_left, inner_smul_left, hα2]
          simp
        have hδ_perp : ⟪δ, w - ⟪w, a_vec⟫ • a_vec⟫ = 0 := by
          dsimp only [δ]
          rw [hy]
          exact horth α x (w - ⟪w, a_vec⟫ • a_vec) ‖y - x‖ hw_perp
        have hstep : ⟪δ - ⟪δ, a_vec⟫ • a_vec, w⟫ = ⟪δ, w - ⟪w, a_vec⟫ • a_vec⟫ := by
          rw [inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
            real_inner_comm a_vec w, conj_trivial, mul_comm]
        rw [hstep, hδ_perp]
      have hzero : δ - ⟪δ, a_vec⟫ • a_vec = 0 :=
        inner_self_eq_zero.mp (hdiff_orth (δ - ⟪δ, a_vec⟫ • a_vec))
      have hδ_eq : δ = ⟪δ, a_vec⟫ • a_vec := sub_eq_zero.mp hzero
      calc δ = ⟪δ, a_vec⟫ • a_vec := hδ_eq
        _ = ⟪δ, a_vec⟫ • (‖y - x‖⁻¹ • (y - x)) := by rw [← ha_def]
        _ = (‖y - x‖⁻¹ * ⟪δ, a_vec⟫) • (y - x) := by rw [smul_smul, mul_comm]
  obtain ⟨lam, μ, hgrad⟩ := eq_affine_of_grad_parallel hpar
  refine ⟨lam, μ, Ψ X 0, fun ξ ↦ ?_⟩
  have hvel : ∀ v : Vec3, HasFDerivAt (Ψ X) (innerSL ℝ (lam + crossVec 0 X + (2 * μ) • v)) v := by
    intro v
    simpa [crossVec_zero_left, hgrad v] using hg v
  simpa [affineQuadInvariant_def, crossVec_zero_right] using
    eq_affineQuadInvariant_of_hasFDerivAt_vel hvel ξ

/-- Spatial jump relations (Appendix A, Eq. (32) and `\eqref{eq:app}`): if $\Psi(\bm{Y}, \bm{\xi}) =
\langle \bm{\lambda}(\bm{Y}), \bm{\xi}\rangle + \mu(\bm{Y})\|\bm{\xi}\|^2 + \beta(\bm{Y})$
satisfies `\eqref{eq:S1}` at $\bm{X}$ and $\bm{X} - \sigma \bm{\alpha}$, then
$\mu(\bm{X}) = \mu(\bm{X} - \sigma \bm{\alpha})$ and
$\langle \bm{\lambda}(\bm{X}) - \bm{\lambda}(\bm{X} - \sigma \bm{\alpha}), \bm{\alpha}\rangle = 0$.
-/
theorem spatial_jump_eq_of_isSummationalInvariantOn {D : Set Vec3} {σ : ℝ}
    {Ψ : Vec3 → Vec3 → ℝ} (hΨ : IsSummationalInvariantOn D σ Ψ)
    {lam : Vec3 → Vec3} {μ β : Vec3 → ℝ}
    (hform : ∀ Y ξ : Vec3, Ψ Y ξ = ⟪lam Y, ξ⟫ + μ Y * ‖ξ‖ ^ 2 + β Y)
    {X : Vec3} (hX : X ∈ D) (α : Metric.sphere (0 : Vec3) 1) (hXα : X - σ • α.1 ∈ D) :
    μ X = μ (X - σ • α.1) ∧ ⟪lam X - lam (X - σ • α.1), α.1⟫ = 0 := by
  have hα : ‖α.1‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
  have hα2 : ⟪α.1, α.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hα, one_pow]
  have hp1 : postVel α.1 0 α.1 = α.1 := by rw [postVel_def, sub_zero, hα2, one_smul, zero_add]
  have hps1 : postVelStar α.1 0 α.1 = 0 := by
    rw [postVelStar_def, sub_zero, hα2, one_smul, sub_self]
  have hp2 : postVel α.1 (-α.1) 0 = 0 := by
    rw [postVel_def, sub_neg_eq_add, zero_add, hα2, one_smul, neg_add_cancel]
  have hps2 : postVelStar α.1 (-α.1) 0 = -α.1 := by
    rw [postVelStar_def, sub_neg_eq_add, zero_add, hα2, one_smul, zero_sub]
  have h1 := hΨ α X 0 α.1 hX hXα
  have h2 := hΨ α X (-α.1) 0 hX hXα
  rw [hp1, hps1] at h1
  rw [hp2, hps2] at h2
  simp only [hform, inner_zero_right, inner_neg_right, norm_zero, norm_neg, hα,
    one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, mul_one,
    zero_add] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [inner_sub_left]
  linarith

end Papers.arxiv_2312_03183
