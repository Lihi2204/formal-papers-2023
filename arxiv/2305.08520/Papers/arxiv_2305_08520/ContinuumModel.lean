module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Nepal, Magnus Ogren, Yosief
   Wondmagegne, Adrian Muntean, "Random walks and moving boundaries: Estimating the penetration
   of diffusants into dense rubbers", arXiv:2305.08520 (v1), https://arxiv.org/abs/2305.08520v1,
   DOI: https://doi.org/10.1016/j.probengmech.2023.103546. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuum Moving-Boundary Stefan-Kinetic Model and Nondimensionalization

This module formalizes the Section 2 continuum one-dimensional moving-boundary problem with a
kinetic interface condition, its dimensionless scaling, and exact dimensional-recovery
equivalences for Surendra Nepal, Magnus Ögren, Yosief Wondmagegne, and Adrian Muntean, *Random
walks and moving boundaries: Estimating the penetration of diffusants into dense rubbers*
(`arXiv:2305.08520v1`).

All interior and boundary partial derivatives are guarded by explicit `DifferentiableAt` and
`DifferentiableWithinAt` hypotheses on canonical real space-time carriers so that Mathlib's junk
value `deriv = 0` cannot be exploited.

## Main declarations

- **Domains, characteristic scales, and rescaling maps**:
  `Papers.arxiv_2305_08520.noncylindricalDomain`,
  `Papers.arxiv_2305_08520.dimensionlessTime`,
  `Papers.arxiv_2305_08520.biotNumber`,
  `Papers.arxiv_2305_08520.thieleModulus`,
  `Papers.arxiv_2305_08520.rescaleConc`,
  `Papers.arxiv_2305_08520.rescaleBoundary`,
  `Papers.arxiv_2305_08520.recoverConc`,
  `Papers.arxiv_2305_08520.recoverBoundary`,
  `Papers.arxiv_2305_08520.spaceTimeScaleEquiv`, and
  `Papers.arxiv_2305_08520.mem_noncylindricalDomain_iff_spaceTimeScaleEquiv`.
- **Guarded classical Stefan-kinetic solution predicates**:
  `Papers.arxiv_2305_08520.IsDimensionalStefanSolution`,
  `Papers.arxiv_2305_08520.IsDimensionlessStefanSolution`, and
  `Papers.arxiv_2305_08520.IsDirichletStefanSolution`.
- **Exact nondimensionalization and recovery equivalences**:
  `Papers.arxiv_2305_08520.isDimensionalStefanSolution_iff_isDimensionless`,
  `Papers.arxiv_2305_08520.isDimensionalStefanSolution_recover_iff_isDimensionless`, and
  `Papers.arxiv_2305_08520.isDimensionlessStefanSolution_iff_isDimensional_recover`.

## Source correspondence

- `Random_walk_method.tex` (`arXiv:2305.08520v1`):
  - `\label{modelequation}` (lines 95–130): `noncylindricalDomain` ($Q_s(T_f)$ and $Q_h(T)$),
    `dimensionlessTime` ($T = T_f D / x_{\mathrm{ref}}^2$), `biotNumber`
    ($\mathrm{Bi} = \beta x_{\mathrm{ref}} / D$), `thieleModulus`
    ($A_0 = x_{\mathrm{ref}} m_{\mathrm{ref}} a_0 / D$), `rescaleConc`, `rescaleBoundary`, and
    `spaceTimeScaleEquiv`.
  - `\label{4a11}`–`\label{4a16}` (lines 102–110): `IsDimensionalStefanSolution`.
  - `\label{4a17}`–`\label{4a22}` (lines 119–129): `IsDimensionlessStefanSolution` and
    `isDimensionalStefanSolution_iff_isDimensionless` (with explicit coordinate pullbacks
    $\tau \mapsto b(\tau x_{\mathrm{ref}}^2 / D)$, $\zeta \mapsto \sigma(\zeta x_{\mathrm{ref}})$,
    and $z \mapsto m_0(z x_{\mathrm{ref}}) / m_{\mathrm{ref}}$).
  - `\label{alg:cap}` (line 419): `recoverConc`, `recoverBoundary`, and
    `isDimensionlessStefanSolution_iff_isDimensional_recover`.
  - `\label{nonhomdirichlet}` (lines 428–465): `IsDirichletStefanSolution`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_08520

/-! ### Non-cylindrical domains, characteristic scales, and rescaling maps -/

section NoncylindricalDomainAndScales

/-- Open non-cylindrical space-time domain
$\{(t, x) \in \mathbb{R}^2 \mid t \in (0, T_f) \text{ and } x \in (0, s(t))\}$ bounded on the
right by a moving interface $x = s(t)$. -/
@[expose] def noncylindricalDomain (s : ℝ → ℝ) (Tf : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo 0 Tf ∧ p.2 ∈ Set.Ioo 0 (s p.1)}

theorem noncylindricalDomain_def (s : ℝ → ℝ) (Tf : ℝ) :
    noncylindricalDomain s Tf = {p | p.1 ∈ Set.Ioo 0 Tf ∧ p.2 ∈ Set.Ioo 0 (s p.1)} := rfl

@[simp, grind =]
theorem mem_noncylindricalDomain {s : ℝ → ℝ} {Tf : ℝ} {p : ℝ × ℝ} :
    p ∈ noncylindricalDomain s Tf ↔ p.1 ∈ Set.Ioo 0 Tf ∧ p.2 ∈ Set.Ioo 0 (s p.1) := Iff.rfl

/-- Dimensionless observation time $T = T_f D / x_{\mathrm{ref}}^2$. -/
@[expose] noncomputable def dimensionlessTime (Tf D xref : ℝ) : ℝ := Tf * D / xref ^ 2

theorem dimensionlessTime_def (Tf D xref : ℝ) :
    dimensionlessTime Tf D xref = Tf * D / xref ^ 2 := rfl

/-- Positivity of `dimensionlessTime` for positive physical time, diffusivity, and length scale. -/
theorem dimensionlessTime_pos {Tf D xref : ℝ} (hTf : 0 < Tf) (hD : 0 < D) (hx : 0 < xref) :
    0 < dimensionlessTime Tf D xref := by rw [dimensionlessTime_def]; positivity

/-- Mass-transfer Biot number $\mathrm{Bi} = \beta x_{\mathrm{ref}} / D$. -/
@[expose] noncomputable def biotNumber (β xref D : ℝ) : ℝ := β * xref / D

theorem biotNumber_def (β xref D : ℝ) : biotNumber β xref D = β * xref / D := rfl

/-- Positivity of `biotNumber` for positive mass-transfer rate, length scale, and diffusivity. -/
theorem biotNumber_pos {β xref D : ℝ} (hβ : 0 < β) (hx : 0 < xref) (hD : 0 < D) :
    0 < biotNumber β xref D := by rw [biotNumber_def]; positivity

/-- Thiele modulus $A_0 = x_{\mathrm{ref}} m_{\mathrm{ref}} a_0 / D$. -/
@[expose] noncomputable def thieleModulus (xref mref a₀ D : ℝ) : ℝ := xref * mref * a₀ / D

theorem thieleModulus_def (xref mref a₀ D : ℝ) :
    thieleModulus xref mref a₀ D = xref * mref * a₀ / D := rfl

/-- Positivity of `thieleModulus` for positive scales, kinetic coefficient, and diffusivity. -/
theorem thieleModulus_pos {xref mref a₀ D : ℝ} (hx : 0 < xref) (hm : 0 < mref)
    (ha : 0 < a₀) (hD : 0 < D) : 0 < thieleModulus xref mref a₀ D := by
  rw [thieleModulus_def]; positivity

/-- Nondimensionalization
$u(\tau, z) = m(\tau x_{\mathrm{ref}}^2 / D, z x_{\mathrm{ref}}) / m_{\mathrm{ref}}$ of $m$. -/
@[expose] noncomputable def rescaleConc (mref D xref : ℝ) (m : ℝ → ℝ → ℝ) (τ z : ℝ) : ℝ :=
  m (τ * xref ^ 2 / D) (z * xref) / mref

theorem rescaleConc_def (mref D xref : ℝ) (m : ℝ → ℝ → ℝ) (τ z : ℝ) :
    rescaleConc mref D xref m τ z = m (τ * xref ^ 2 / D) (z * xref) / mref := rfl

@[simp, grind =] theorem rescaleConc_apply (mref D xref : ℝ) (m : ℝ → ℝ → ℝ) (τ z : ℝ) :
    rescaleConc mref D xref m τ z = m (τ * xref ^ 2 / D) (z * xref) / mref := rfl

/-- Nondimensionalization $h(\tau) = s(\tau x_{\mathrm{ref}}^2 / D) / x_{\mathrm{ref}}$ of a
physical moving interface $s$. -/
@[expose] noncomputable def rescaleBoundary (D xref : ℝ) (s : ℝ → ℝ) (τ : ℝ) : ℝ :=
  s (τ * xref ^ 2 / D) / xref

theorem rescaleBoundary_def (D xref : ℝ) (s : ℝ → ℝ) (τ : ℝ) :
    rescaleBoundary D xref s τ = s (τ * xref ^ 2 / D) / xref := rfl

@[simp, grind =] theorem rescaleBoundary_apply (D xref : ℝ) (s : ℝ → ℝ) (τ : ℝ) :
    rescaleBoundary D xref s τ = s (τ * xref ^ 2 / D) / xref := rfl

/-- Dimensional concentration recovery
$m(t, x) = m_{\mathrm{ref}}\,u(t D / x_{\mathrm{ref}}^2, x / x_{\mathrm{ref}})$. -/
@[expose] noncomputable def recoverConc (mref D xref : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  mref * u (t * D / xref ^ 2) (x / xref)

theorem recoverConc_def (mref D xref : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    recoverConc mref D xref u t x = mref * u (t * D / xref ^ 2) (x / xref) := rfl

@[simp, grind =] theorem recoverConc_apply (mref D xref : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    recoverConc mref D xref u t x = mref * u (t * D / xref ^ 2) (x / xref) := rfl

/-- Dimensional moving-boundary recovery $s(t) = x_{\mathrm{ref}}\,h(t D / x_{\mathrm{ref}}^2)$. -/
@[expose] noncomputable def recoverBoundary (D xref : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  xref * h (t * D / xref ^ 2)

theorem recoverBoundary_def (D xref : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    recoverBoundary D xref h t = xref * h (t * D / xref ^ 2) := rfl

@[simp, grind =] theorem recoverBoundary_apply (D xref : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    recoverBoundary D xref h t = xref * h (t * D / xref ^ 2) := rfl

/-- Recovering a rescaled concentration profile restores the original dimensional field. -/
theorem recoverConc_rescaleConc {mref D xref : ℝ} (hm : 0 < mref) (hD : 0 < D) (hx : 0 < xref)
    (m : ℝ → ℝ → ℝ) : recoverConc mref D xref (rescaleConc mref D xref m) = m := by
  ext t x; have h1 : t * D / xref ^ 2 * xref ^ 2 / D = t := by field_simp [hD.ne', hx.ne']
  simp only [recoverConc_apply, rescaleConc_apply, h1, div_mul_cancel₀ x hx.ne']
  field_simp [hm.ne']

/-- Rescaling a recovered dimensional concentration profile restores the dimensionless field. -/
theorem rescaleConc_recoverConc {mref D xref : ℝ} (hm : 0 < mref) (hD : 0 < D) (hx : 0 < xref)
    (u : ℝ → ℝ → ℝ) : rescaleConc mref D xref (recoverConc mref D xref u) = u := by
  ext τ z; have h1 : τ * xref ^ 2 / D * D / xref ^ 2 = τ := by field_simp [hD.ne', hx.ne']
  simp only [rescaleConc_apply, recoverConc_apply, h1, mul_div_cancel_right₀ z hx.ne']
  field_simp [hm.ne']

/-- Recovering a rescaled interface restores the original dimensional moving boundary. -/
theorem recoverBoundary_rescaleBoundary {D xref : ℝ} (hD : 0 < D) (hx : 0 < xref)
    (s : ℝ → ℝ) : recoverBoundary D xref (rescaleBoundary D xref s) = s := by
  ext t; have h1 : t * D / xref ^ 2 * xref ^ 2 / D = t := by field_simp [hD.ne', hx.ne']
  simp only [recoverBoundary_apply, rescaleBoundary_apply, h1]; field_simp [hx.ne']

/-- Rescaling a recovered dimensional interface restores the dimensionless moving boundary. -/
theorem rescaleBoundary_recoverBoundary {D xref : ℝ} (hD : 0 < D) (hx : 0 < xref)
    (h : ℝ → ℝ) : rescaleBoundary D xref (recoverBoundary D xref h) = h := by
  ext τ; have h1 : τ * xref ^ 2 / D * D / xref ^ 2 = τ := by field_simp [hD.ne', hx.ne']
  simp only [rescaleBoundary_apply, recoverBoundary_apply, h1]; field_simp [hx.ne']

/-- Diffusive space-time coordinate equivalence
$(t, x) \mapsto (t D / x_{\mathrm{ref}}^2, x / x_{\mathrm{ref}})$ for $D > 0$ and
$x_{\mathrm{ref}} > 0$. -/
@[expose] noncomputable def spaceTimeScaleEquiv (D xref : ℝ) (hD : 0 < D) (hx : 0 < xref) :
    (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1 * D / xref ^ 2, p.2 / xref)
  invFun q := (q.1 * xref ^ 2 / D, q.2 * xref)
  left_inv p := by ext <;> dsimp <;> field_simp [hD.ne', hx.ne']
  right_inv q := by ext <;> dsimp <;> field_simp [hD.ne', hx.ne']

@[simp, grind =] theorem spaceTimeScaleEquiv_apply (D xref : ℝ) (hD : 0 < D) (hx : 0 < xref)
    (p : ℝ × ℝ) : spaceTimeScaleEquiv D xref hD hx p = (p.1 * D / xref ^ 2, p.2 / xref) := rfl

@[simp, grind =] theorem spaceTimeScaleEquiv_symm_apply (D xref : ℝ) (hD : 0 < D) (hx : 0 < xref)
    (q : ℝ × ℝ) : (spaceTimeScaleEquiv D xref hD hx).symm q = (q.1 * xref ^ 2 / D, q.2 * xref) :=
  rfl

/-- Exact bijection between the dimensional domain $Q_s(T_f)$ and the dimensionless domain
$Q_h(T)$ under `spaceTimeScaleEquiv`. -/
theorem mem_noncylindricalDomain_iff_spaceTimeScaleEquiv {D xref Tf : ℝ}
    (hD : 0 < D) (hx : 0 < xref) (s : ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ noncylindricalDomain s Tf ↔
      spaceTimeScaleEquiv D xref hD hx p ∈
        noncylindricalDomain (rescaleBoundary D xref s) (dimensionlessTime Tf D xref) := by
  have hx2 : 0 < xref ^ 2 := sq_pos_of_pos hx
  have ht_cancel : p.1 * D / xref ^ 2 * xref ^ 2 / D = p.1 := by field_simp [hD.ne', hx.ne']
  simp only [mem_noncylindricalDomain, spaceTimeScaleEquiv_apply, rescaleBoundary_apply,
    dimensionlessTime_def, ht_cancel, Set.mem_Ioo, div_pos_iff_of_pos_right hx2,
    div_lt_div_iff_of_pos_right hx2, mul_pos_iff_of_pos_right hD, mul_lt_mul_iff_left₀ hD,
    div_pos_iff_of_pos_right hx, div_lt_div_iff_of_pos_right hx]

end NoncylindricalDomainAndScales

/-! ### Guarded classical Stefan-kinetic solution predicates -/

section ClassicalSolutionPredicates

/-- Classical solution predicate for the dimensional one-phase Stefan-kinetic problem on
$Q_s(T_f)$: guarded diffusion $\partial_t m - D\,\partial_{xx} m = 0$, left Robin inflow
$-D\,\partial_x m(t, 0) = \beta (b(t) - H m(t, 0))$, right Stefan condition
$-D\,\partial_x m(t, s(t)) = s'(t) m(t, s(t))$, kinetic law
$s'(t) = a_0 (m(t, s(t)) - \sigma(s(t)))$, initial profile $m(0, \cdot) = m_0$, and front bounds
$0 < s_0 = s(0) < s(t) < \ell$. -/
@[expose] def IsDimensionalStefanSolution (D a₀ β H Tf s₀ ℓ : ℝ) (b σ m₀ : ℝ → ℝ)
    (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  (∀ p ∈ noncylindricalDomain s Tf, DifferentiableAt ℝ (fun t ↦ m t p.2) p.1 ∧
      DifferentiableAt ℝ (m p.1) p.2 ∧ DifferentiableAt ℝ (deriv (m p.1)) p.2 ∧
      deriv (fun t ↦ m t p.2) p.1 - D * deriv (deriv (m p.1)) p.2 = 0) ∧
    (∀ t ∈ Set.Ioo 0 Tf, DifferentiableAt ℝ s t ∧
      DifferentiableWithinAt ℝ (m t) (Set.Icc 0 (s t)) 0 ∧
      DifferentiableWithinAt ℝ (m t) (Set.Icc 0 (s t)) (s t)) ∧
    (∀ t ∈ Set.Ioo 0 Tf, -D * derivWithin (m t) (Set.Icc 0 (s t)) 0 = β * (b t - H * m t 0)) ∧
    (∀ t ∈ Set.Ioo 0 Tf,
      -D * derivWithin (m t) (Set.Icc 0 (s t)) (s t) = deriv s t * m t (s t)) ∧
    (∀ t ∈ Set.Ioo 0 Tf, deriv s t = a₀ * (m t (s t) - σ (s t))) ∧
    (∀ x ∈ Set.Icc 0 (s 0), m 0 x = m₀ x) ∧
    s 0 = s₀ ∧ 0 < s₀ ∧ (∀ t ∈ Set.Ioo 0 Tf, s₀ < s t ∧ s t < ℓ)

theorem isDimensionalStefanSolution_def (D a₀ β H Tf s₀ ℓ : ℝ) (b σ m₀ : ℝ → ℝ)
    (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : IsDimensionalStefanSolution D a₀ β H Tf s₀ ℓ b σ m₀ m s =
      ((∀ p ∈ noncylindricalDomain s Tf, DifferentiableAt ℝ (fun t ↦ m t p.2) p.1 ∧
          DifferentiableAt ℝ (m p.1) p.2 ∧ DifferentiableAt ℝ (deriv (m p.1)) p.2 ∧
          deriv (fun t ↦ m t p.2) p.1 - D * deriv (deriv (m p.1)) p.2 = 0) ∧
        (∀ t ∈ Set.Ioo 0 Tf, DifferentiableAt ℝ s t ∧
          DifferentiableWithinAt ℝ (m t) (Set.Icc 0 (s t)) 0 ∧
          DifferentiableWithinAt ℝ (m t) (Set.Icc 0 (s t)) (s t)) ∧
        (∀ t ∈ Set.Ioo 0 Tf, -D * derivWithin (m t) (Set.Icc 0 (s t)) 0 = β * (b t - H * m t 0)) ∧
        (∀ t ∈ Set.Ioo 0 Tf,
          -D * derivWithin (m t) (Set.Icc 0 (s t)) (s t) = deriv s t * m t (s t)) ∧
        (∀ t ∈ Set.Ioo 0 Tf, deriv s t = a₀ * (m t (s t) - σ (s t))) ∧
        (∀ x ∈ Set.Icc 0 (s 0), m 0 x = m₀ x) ∧
        s 0 = s₀ ∧ 0 < s₀ ∧ (∀ t ∈ Set.Ioo 0 Tf, s₀ < s t ∧ s t < ℓ)) := rfl

@[simp, grind =] theorem isDimensionalStefanSolution_iff {D a₀ β H Tf s₀ ℓ : ℝ} {b σ m₀ : ℝ → ℝ}
    {m : ℝ → ℝ → ℝ} {s : ℝ → ℝ} : IsDimensionalStefanSolution D a₀ β H Tf s₀ ℓ b σ m₀ m s ↔
      (∀ p ∈ noncylindricalDomain s Tf, DifferentiableAt ℝ (fun t ↦ m t p.2) p.1 ∧
          DifferentiableAt ℝ (m p.1) p.2 ∧ DifferentiableAt ℝ (deriv (m p.1)) p.2 ∧
          deriv (fun t ↦ m t p.2) p.1 - D * deriv (deriv (m p.1)) p.2 = 0) ∧
        (∀ t ∈ Set.Ioo 0 Tf, DifferentiableAt ℝ s t ∧
          DifferentiableWithinAt ℝ (m t) (Set.Icc 0 (s t)) 0 ∧
          DifferentiableWithinAt ℝ (m t) (Set.Icc 0 (s t)) (s t)) ∧
        (∀ t ∈ Set.Ioo 0 Tf, -D * derivWithin (m t) (Set.Icc 0 (s t)) 0 = β * (b t - H * m t 0)) ∧
        (∀ t ∈ Set.Ioo 0 Tf,
          -D * derivWithin (m t) (Set.Icc 0 (s t)) (s t) = deriv s t * m t (s t)) ∧
        (∀ t ∈ Set.Ioo 0 Tf, deriv s t = a₀ * (m t (s t) - σ (s t))) ∧
        (∀ x ∈ Set.Icc 0 (s 0), m 0 x = m₀ x) ∧
        s 0 = s₀ ∧ 0 < s₀ ∧ (∀ t ∈ Set.Ioo 0 Tf, s₀ < s t ∧ s t < ℓ) := Iff.rfl

/-- Classical solution predicate for the dimensionless one-phase Stefan problem with left Robin
inflow $-\partial_z u(\tau, 0) = \mathrm{Bi}\,(b(\tau) / m_{\mathrm{ref}} - H u(\tau, 0))$ and
kinetic moving-boundary law $h'(\tau) = A_0 (u(\tau, h(\tau)) - \sigma(h(\tau)) / m_{\mathrm{ref}})$
on $Q_h(T)$. -/
@[expose] def IsDimensionlessStefanSolution (Bi A₀ H mref T h₀ L : ℝ) (b σ u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
      DifferentiableAt ℝ (u p.1) p.2 ∧ DifferentiableAt ℝ (deriv (u p.1)) p.2 ∧
      deriv (fun τ ↦ u τ p.2) p.1 - deriv (deriv (u p.1)) p.2 = 0) ∧
    (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
      DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) 0 ∧
      DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (h τ)) ∧
    (∀ τ ∈ Set.Ioo 0 T, -derivWithin (u τ) (Set.Icc 0 (h τ)) 0 = Bi * (b τ / mref - H * u τ 0)) ∧
    (∀ τ ∈ Set.Ioo 0 T, -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
    (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (u τ (h τ) - σ (h τ) / mref)) ∧
    (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧
    h 0 = h₀ ∧ 0 < h₀ ∧ (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)

theorem isDimensionlessStefanSolution_def (Bi A₀ H mref T h₀ L : ℝ) (b σ u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h =
      ((∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
          DifferentiableAt ℝ (u p.1) p.2 ∧ DifferentiableAt ℝ (deriv (u p.1)) p.2 ∧
          deriv (fun τ ↦ u τ p.2) p.1 - deriv (deriv (u p.1)) p.2 = 0) ∧
        (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
          DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) 0 ∧
          DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (h τ)) ∧
        (∀ τ ∈ Set.Ioo 0 T,
          -derivWithin (u τ) (Set.Icc 0 (h τ)) 0 = Bi * (b τ / mref - H * u τ 0)) ∧
        (∀ τ ∈ Set.Ioo 0 T, -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
        (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (u τ (h τ) - σ (h τ) / mref)) ∧
        (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧
        h 0 = h₀ ∧ 0 < h₀ ∧ (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)) := rfl

@[simp, grind =] theorem isDimensionlessStefanSolution_iff {Bi A₀ H mref T h₀ L : ℝ}
    {b σ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} :
    IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h ↔
      (∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
          DifferentiableAt ℝ (u p.1) p.2 ∧ DifferentiableAt ℝ (deriv (u p.1)) p.2 ∧
          deriv (fun τ ↦ u τ p.2) p.1 - deriv (deriv (u p.1)) p.2 = 0) ∧
        (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
          DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) 0 ∧
          DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (h τ)) ∧
        (∀ τ ∈ Set.Ioo 0 T,
          -derivWithin (u τ) (Set.Icc 0 (h τ)) 0 = Bi * (b τ / mref - H * u τ 0)) ∧
        (∀ τ ∈ Set.Ioo 0 T, -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
        (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (u τ (h τ) - σ (h τ) / mref)) ∧
        (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧
        h 0 = h₀ ∧ 0 < h₀ ∧ (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L) := Iff.rfl

/-- Classical solution predicate for the dimensionless Stefan-kinetic system with constant
Dirichlet boundary condition $u(\tau, 0) = u_D$ at $z = 0$ and guarded endpoint spatial
differentiability within $[0, h(\tau)]$. -/
@[expose] def IsDirichletStefanSolution (uD A₀ mref T h₀ L : ℝ) (σ u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
      DifferentiableAt ℝ (u p.1) p.2 ∧ DifferentiableAt ℝ (deriv (u p.1)) p.2 ∧
      deriv (fun τ ↦ u τ p.2) p.1 - deriv (deriv (u p.1)) p.2 = 0) ∧
    (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
      DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) 0 ∧
      DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (h τ)) ∧
    (∀ τ ∈ Set.Ioo 0 T, u τ 0 = uD) ∧
    (∀ τ ∈ Set.Ioo 0 T, -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
    (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (u τ (h τ) - σ (h τ) / mref)) ∧
    (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧
    h 0 = h₀ ∧ 0 < h₀ ∧ (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)

theorem isDirichletStefanSolution_def (uD A₀ mref T h₀ L : ℝ) (σ u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : IsDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ u h =
      ((∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
          DifferentiableAt ℝ (u p.1) p.2 ∧ DifferentiableAt ℝ (deriv (u p.1)) p.2 ∧
          deriv (fun τ ↦ u τ p.2) p.1 - deriv (deriv (u p.1)) p.2 = 0) ∧
        (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
          DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) 0 ∧
          DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (h τ)) ∧
        (∀ τ ∈ Set.Ioo 0 T, u τ 0 = uD) ∧
        (∀ τ ∈ Set.Ioo 0 T, -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
        (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (u τ (h τ) - σ (h τ) / mref)) ∧
        (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧
        h 0 = h₀ ∧ 0 < h₀ ∧ (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)) := rfl

@[simp, grind =] theorem isDirichletStefanSolution_iff {uD A₀ mref T h₀ L : ℝ} {σ u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} : IsDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ u h ↔
      (∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
          DifferentiableAt ℝ (u p.1) p.2 ∧ DifferentiableAt ℝ (deriv (u p.1)) p.2 ∧
          deriv (fun τ ↦ u τ p.2) p.1 - deriv (deriv (u p.1)) p.2 = 0) ∧
        (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
          DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) 0 ∧
          DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (h τ)) ∧
        (∀ τ ∈ Set.Ioo 0 T, u τ 0 = uD) ∧
        (∀ τ ∈ Set.Ioo 0 T, -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
        (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (u τ (h τ) - σ (h τ) / mref)) ∧
        (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧
        h 0 = h₀ ∧ 0 < h₀ ∧ (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L) := Iff.rfl

end ClassicalSolutionPredicates

/-! ### Exact nondimensionalization and dimensional-recovery equivalences -/

section ScalingCalculusHelpers

private lemma differentiableAt_comp_mul_div {f : ℝ → ℝ} {y c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) :
    DifferentiableAt ℝ (fun r ↦ f (r * c) / k) y ↔ DifferentiableAt ℝ f (y * c) := by
  constructor
  · intro hg
    have hid : DifferentiableAt ℝ (fun x ↦ x / c) (y * c) := differentiableAt_id.div_const c
    have hg' : DifferentiableAt ℝ (fun r ↦ f (r * c) / k) (y * c / c) := by
      rwa [mul_div_cancel_right₀ y hc]
    refine ((hg'.comp (y * c) hid).const_mul k).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, div_mul_cancel₀ x hc, mul_div_cancel₀ _ hk]
  · exact fun hf ↦ (hf.comp y (differentiableAt_id.mul_const c)).div_const k

private lemma deriv_comp_mul_div (f : ℝ → ℝ) (y : ℝ) {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) :
    deriv (fun r ↦ f (r * c) / k) y = (c / k) * deriv f (y * c) := by
  by_cases hf : DifferentiableAt ℝ f (y * c)
  · have hid : HasDerivAt (fun r ↦ r * c) c y := by simpa using (hasDerivAt_id y).mul_const c
    have hcomp : HasDerivAt (fun r ↦ f (r * c) / k) (deriv f (y * c) * c / k) y :=
      (hf.hasDerivAt.comp y hid).div_const k
    rw [hcomp.deriv]; ring
  · have hg : ¬ DifferentiableAt ℝ (fun r ↦ f (r * c) / k) y :=
      fun h ↦ hf ((differentiableAt_comp_mul_div hc hk).mp h)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, mul_zero]

private lemma deriv2_comp_mul_div (f : ℝ → ℝ) (y : ℝ) {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) :
    deriv (deriv (fun r ↦ f (r * c) / k)) y = (c ^ 2 / k) * deriv (deriv f) (y * c) := by
  have hfun : deriv (fun r ↦ f (r * c) / k) = fun r ↦ deriv f (r * c) / (k / c) := by
    ext r; rw [deriv_comp_mul_div f r hc hk]; field_simp [hc, hk]
  rw [hfun, deriv_comp_mul_div (deriv f) y hc (div_ne_zero hk hc)]; field_simp [hc, hk]

private lemma differentiableAt_deriv_comp_mul_div {f : ℝ → ℝ} {y c k : ℝ}
    (hc : c ≠ 0) (hk : k ≠ 0) :
    DifferentiableAt ℝ (deriv (fun r ↦ f (r * c) / k)) y ↔
      DifferentiableAt ℝ (deriv f) (y * c) := by
  have hfun : deriv (fun r ↦ f (r * c) / k) = fun r ↦ deriv f (r * c) / (k / c) := by
    ext r; rw [deriv_comp_mul_div f r hc hk]; field_simp [hc, hk]
  rw [hfun]; exact differentiableAt_comp_mul_div hc (div_ne_zero hk hc)

private lemma differentiableWithinAt_Icc_comp_mul_div {f : ℝ → ℝ} {a c k z : ℝ}
    (hc : 0 < c) (hk : k ≠ 0) :
    DifferentiableWithinAt ℝ (fun y ↦ f (y * c) / k) (Set.Icc 0 (a / c)) z ↔
      DifferentiableWithinAt ℝ f (Set.Icc 0 a) (z * c) := by
  constructor
  · intro hg
    have hmaps : Set.MapsTo (fun x ↦ x / c) (Set.Icc 0 a) (Set.Icc 0 (a / c)) :=
      fun _ ⟨hx0, hxa⟩ ↦ ⟨div_nonneg hx0 hc.le, div_le_div_of_nonneg_right hxa hc.le⟩
    have hg' : DifferentiableWithinAt ℝ (fun y ↦ f (y * c) / k) (Set.Icc 0 (a / c))
        (z * c / c) := by rwa [mul_div_cancel_right₀ z hc.ne']
    refine ((hg'.comp (z * c) (differentiableAt_id.div_const c).differentiableWithinAt
      hmaps).const_mul k).congr (fun x _ ↦ ?_) ?_
    · simp only [Function.comp_apply, div_mul_cancel₀ x hc.ne', mul_div_cancel₀ _ hk]
    · simp only [Function.comp_apply, div_mul_cancel₀ (z * c) hc.ne', mul_div_cancel₀ _ hk]
  · intro hf
    have hmaps : Set.MapsTo (fun y ↦ y * c) (Set.Icc 0 (a / c)) (Set.Icc 0 a) :=
      fun _ ⟨hy0, hya⟩ ↦ ⟨mul_nonneg hy0 hc.le, (le_div_iff₀ hc).mp hya⟩
    exact (hf.comp z (differentiableAt_id.mul_const c).differentiableWithinAt hmaps).div_const k

private lemma derivWithin_Icc_comp_mul_div {f : ℝ → ℝ} {a c k z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : z ∈ Set.Icc 0 (a / c))
    (hf : DifferentiableWithinAt ℝ f (Set.Icc 0 a) (z * c)) :
    derivWithin (fun y ↦ f (y * c) / k) (Set.Icc 0 (a / c)) z =
      (c / k) * derivWithin f (Set.Icc 0 a) (z * c) := by
  have hmaps : Set.MapsTo (fun y ↦ y * c) (Set.Icc 0 (a / c)) (Set.Icc 0 a) :=
    fun _ ⟨hy0, hya⟩ ↦ ⟨mul_nonneg hy0 hc.le, (le_div_iff₀ hc).mp hya⟩
  have hid : HasDerivWithinAt (fun y ↦ y * c) c (Set.Icc 0 (a / c)) z := by
    simpa using (hasDerivWithinAt_id z (Set.Icc 0 (a / c))).mul_const c
  have hcomp : HasDerivWithinAt (fun y ↦ f (y * c) / k)
      (derivWithin f (Set.Icc 0 a) (z * c) * c / k) (Set.Icc 0 (a / c)) z :=
    (hf.hasDerivWithinAt.comp z hid hmaps).div_const k
  rw [hcomp.derivWithin (uniqueDiffOn_Icc (div_pos ha hc) z hz)]; ring

end ScalingCalculusHelpers

section NondimensionalizationEquivalence

private noncomputable def scaleConcAux (α γ μ : ℝ) (m : ℝ → ℝ → ℝ) (τ z : ℝ) : ℝ :=
  m (τ * α) (z * γ) / μ

private noncomputable def scaleBdryAux (α γ : ℝ) (s : ℝ → ℝ) (τ : ℝ) : ℝ := s (τ * α) / γ

private lemma isDimensionalStefanSolution_scale
    {D a₀ β H Tf s₀ ℓ α γ μ : ℝ} {b σ m₀ : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hD : 0 < D) (hα : 0 < α) (hγ : 0 < γ) (hμ : 0 < μ)
    (hsol : IsDimensionalStefanSolution D a₀ β H Tf s₀ ℓ b σ m₀ m s) :
    IsDimensionalStefanSolution (D * α / γ ^ 2) (a₀ * α * μ / γ) (β * α / γ) H
      (Tf / α) (s₀ / γ) (ℓ / γ) (fun τ ↦ b (τ * α) / μ) (fun ζ ↦ σ (ζ * γ) / μ)
      (fun z ↦ m₀ (z * γ) / μ) (scaleConcAux α γ μ m) (scaleBdryAux α γ s) := by
  obtain ⟨hpde, hreg, hrob, hstef, hkin, hinit, hs0, hs0_pos, hs_bounds⟩ := hsol
  have ht_mem : ∀ {τ : ℝ}, τ ∈ Set.Ioo 0 (Tf / α) → τ * α ∈ Set.Ioo 0 Tf :=
    fun ⟨h1, h2⟩ ↦ ⟨mul_pos h1 hα, (lt_div_iff₀ hα).mp h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [scaleBdryAux, hs0], div_pos hs0_pos hγ, ?_⟩
  · intro q ⟨hq1, hq2⟩
    have hp : (q.1 * α, q.2 * γ) ∈ noncylindricalDomain s Tf :=
      ⟨ht_mem hq1, mul_pos hq2.1 hγ, (lt_div_iff₀ hγ).mp hq2.2⟩
    obtain ⟨hmt, hmx, hmxx, hmpde⟩ := hpde _ hp
    refine ⟨(differentiableAt_comp_mul_div hα.ne' hμ.ne').mpr hmt,
      (differentiableAt_comp_mul_div hγ.ne' hμ.ne').mpr hmx,
      (differentiableAt_deriv_comp_mul_div hγ.ne' hμ.ne').mpr hmxx, ?_⟩
    change deriv (fun r ↦ m (r * α) (q.2 * γ) / μ) q.1 -
      D * α / γ ^ 2 * deriv (deriv fun r ↦ m (q.1 * α) (r * γ) / μ) q.2 = 0
    rw [deriv_comp_mul_div (fun t ↦ m t (q.2 * γ)) q.1 hα.ne' hμ.ne',
      deriv2_comp_mul_div (m (q.1 * α)) q.2 hγ.ne' hμ.ne', sub_eq_zero.mp hmpde]
    field_simp [hγ.ne', hμ.ne']; ring
  · intro τ hτ
    obtain ⟨hst, hm0, hms⟩ := hreg _ (ht_mem hτ)
    exact ⟨(differentiableAt_comp_mul_div hα.ne' hγ.ne').mpr hst,
      (differentiableWithinAt_Icc_comp_mul_div hγ hμ.ne').mpr (by simpa [zero_mul] using hm0),
      (differentiableWithinAt_Icc_comp_mul_div hγ hμ.ne').mpr
        (by simpa [scaleBdryAux, div_mul_cancel₀ _ hγ.ne'] using hms)⟩
  · intro τ hτ
    have ht := ht_mem hτ
    have hst_pos : 0 < s (τ * α) := hs0_pos.trans (hs_bounds _ ht).1
    have hdw0 := derivWithin_Icc_comp_mul_div (k := μ) hst_pos hγ
      (z := 0) ⟨le_rfl, (div_pos hst_pos hγ).le⟩ (by simpa [zero_mul] using (hreg _ ht).2.1)
    have hdm0 : derivWithin (m (τ * α)) (Set.Icc 0 (s (τ * α))) 0 =
        -(β * (b (τ * α) - H * m (τ * α) 0)) / D := by field_simp [hD.ne']; linarith [hrob _ ht]
    unfold scaleConcAux scaleBdryAux
    rw [hdw0, zero_mul, hdm0]; field_simp [hD.ne', hγ.ne', hμ.ne']
  · intro τ hτ
    have ht := ht_mem hτ
    have hst_pos : 0 < s (τ * α) := hs0_pos.trans (hs_bounds _ ht).1
    have hdwh := derivWithin_Icc_comp_mul_div (k := μ) hst_pos hγ
      (z := s (τ * α) / γ) ⟨(div_pos hst_pos hγ).le, le_rfl⟩
      (by simpa [div_mul_cancel₀ _ hγ.ne'] using (hreg _ ht).2.2)
    have hdh : deriv (scaleBdryAux α γ s) τ = (α / γ) * deriv s (τ * α) :=
      deriv_comp_mul_div s τ hα.ne' hγ.ne'
    have hdms : derivWithin (m (τ * α)) (Set.Icc 0 (s (τ * α))) (s (τ * α)) =
        -(deriv s (τ * α) * m (τ * α) (s (τ * α))) / D := by
      field_simp [hD.ne']; linarith [hstef _ ht]
    rw [hdh]; unfold scaleConcAux scaleBdryAux
    rw [hdwh, div_mul_cancel₀ _ hγ.ne', hdms]; field_simp [hD.ne', hγ.ne', hμ.ne']
  · intro τ hτ
    have hdh : deriv (scaleBdryAux α γ s) τ = (α / γ) * deriv s (τ * α) :=
      deriv_comp_mul_div s τ hα.ne' hγ.ne'
    rw [hdh, hkin _ (ht_mem hτ), scaleConcAux, scaleBdryAux, div_mul_cancel₀ _ hγ.ne']
    field_simp [hγ.ne', hμ.ne']
  · intro z hz
    simp only [scaleBdryAux, zero_mul] at hz
    simp [scaleConcAux, hinit _ ⟨mul_nonneg hz.1 hγ.le, (le_div_iff₀ hγ).mp hz.2⟩]
  · intro τ hτ
    obtain ⟨h1, h2⟩ := hs_bounds _ (ht_mem hτ)
    exact ⟨div_lt_div_of_pos_right h1 hγ, div_lt_div_of_pos_right h2 hγ⟩

/-- Exact equivalence between classical solutions $(m, s)$ of the dimensional Stefan-kinetic
system on $Q_s(T_f)$ and classical solutions $(u, h)$ of the dimensionless Stefan-kinetic system
on $Q_h(T)$ for $D > 0$, $x_{\mathrm{ref}} > 0$, and $m_{\mathrm{ref}} > 0$. -/
theorem isDimensionalStefanSolution_iff_isDimensionless
    {D a₀ β H Tf s₀ ℓ xref mref : ℝ} {b σ m₀ : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hD : 0 < D) (hx : 0 < xref) (hm : 0 < mref) :
    IsDimensionalStefanSolution D a₀ β H Tf s₀ ℓ b σ m₀ m s ↔
      IsDimensionlessStefanSolution (biotNumber β xref D)
        (thieleModulus xref mref a₀ D) H mref (dimensionlessTime Tf D xref)
        (s₀ / xref) (ℓ / xref) (fun τ ↦ b (τ * xref ^ 2 / D))
        (fun ζ ↦ σ (ζ * xref)) (fun z ↦ m₀ (z * xref) / mref)
        (rescaleConc mref D xref m) (rescaleBoundary D xref s) := by
  have hunit : ∀ {Bi A₀ T h₀ L : ℝ} {b' σ' u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ},
      IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b' σ' u₀ u h ↔
        IsDimensionalStefanSolution 1 A₀ Bi H T h₀ L
          (fun τ ↦ b' τ / mref) (fun ζ ↦ σ' ζ / mref) u₀ u h := by
    intros
    simp only [isDimensionlessStefanSolution_iff, isDimensionalStefanSolution_iff,
      one_mul, neg_one_mul]
  rw [hunit]
  have hx2 : 0 < xref ^ 2 := sq_pos_of_pos hx
  constructor
  · intro hsol
    convert isDimensionalStefanSolution_scale hD (div_pos hx2 hD) hx hm hsol using 1
    · field_simp [hD.ne', hx.ne']
    · rw [thieleModulus_def]; field_simp [hD.ne', hx.ne']
    · rw [biotNumber_def]; field_simp [hD.ne', hx.ne']
    · rw [dimensionlessTime_def]; field_simp [hD.ne', hx.ne']
    · ext τ; rw [mul_div_assoc]
    · ext τ z; simp only [rescaleConc_apply, scaleConcAux, mul_div_assoc]
    · ext τ; simp only [rescaleBoundary_apply, scaleBdryAux, mul_div_assoc]
  · intro hsol
    convert isDimensionalStefanSolution_scale zero_lt_one (div_pos hD hx2)
      (one_div_pos.mpr hx) (one_div_pos.mpr hm) hsol using 1
    · field_simp [hx.ne']
    · rw [thieleModulus_def]; field_simp [hD.ne', hx.ne', hm.ne']
    · rw [biotNumber_def]; field_simp [hD.ne', hx.ne']
    · rw [dimensionlessTime_def]; field_simp [hD.ne', hx.ne']
    · field_simp [hx.ne']
    · field_simp [hx.ne']
    · ext t; have ht : t * (D / xref ^ 2) * xref ^ 2 / D = t := by field_simp [hD.ne', hx.ne']
      rw [ht]; field_simp [hm.ne']
    · ext x; have hxx : x * (1 / xref) * xref = x := by field_simp [hx.ne']
      rw [hxx]; field_simp [hm.ne']
    · ext x; have hxx : x * (1 / xref) * xref = x := by field_simp [hx.ne']
      rw [hxx]; field_simp [hm.ne']
    · ext t x
      have ht : t * (D / xref ^ 2) * xref ^ 2 / D = t := by field_simp [hD.ne', hx.ne']
      have hxx : x * (1 / xref) * xref = x := by field_simp [hx.ne']
      simp only [scaleConcAux, rescaleConc_apply, ht, hxx]; field_simp [hm.ne']
    · ext t
      have ht : t * (D / xref ^ 2) * xref ^ 2 / D = t := by field_simp [hD.ne', hx.ne']
      simp only [scaleBdryAux, rescaleBoundary_apply, ht]; field_simp [hx.ne']

/-- Recovery form of nondimensionalization for dimensional parameters: `(recoverConc u,
recoverBoundary h)` solves the dimensional system iff `(u, h)` solves the dimensionless system. -/
theorem isDimensionalStefanSolution_recover_iff_isDimensionless
    {D a₀ β H Tf s₀ ℓ xref mref : ℝ} {b σ m₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hD : 0 < D) (hx : 0 < xref) (hm : 0 < mref) :
    IsDimensionalStefanSolution D a₀ β H Tf s₀ ℓ b σ m₀
        (recoverConc mref D xref u) (recoverBoundary D xref h) ↔
      IsDimensionlessStefanSolution (biotNumber β xref D)
        (thieleModulus xref mref a₀ D) H mref (dimensionlessTime Tf D xref)
        (s₀ / xref) (ℓ / xref) (fun τ ↦ b (τ * xref ^ 2 / D))
        (fun ζ ↦ σ (ζ * xref)) (fun z ↦ m₀ (z * xref) / mref) u h := by
  rw [isDimensionalStefanSolution_iff_isDimensionless hD hx hm,
    rescaleConc_recoverConc hm hD hx, rescaleBoundary_recoverBoundary hD hx]

/-- Inverse recovery equivalence starting from arbitrary dimensionless parameters
$(\mathrm{Bi}, A_0, H, m_{\mathrm{ref}}, T, h_0, L)$ via `recoverConc` and `recoverBoundary`. -/
theorem isDimensionlessStefanSolution_iff_isDimensional_recover
    {Bi A₀ H mref T h₀ L D xref : ℝ} {b σ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hD : 0 < D) (hx : 0 < xref) (hm : 0 < mref) :
    IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h ↔
      IsDimensionalStefanSolution D (A₀ * D / (xref * mref)) (Bi * D / xref) H
        (T * xref ^ 2 / D) (h₀ * xref) (L * xref)
        (fun t ↦ b (t * D / xref ^ 2)) (fun x ↦ σ (x / xref))
        (fun x ↦ mref * u₀ (x / xref))
        (recoverConc mref D xref u) (recoverBoundary D xref h) := by
  rw [isDimensionalStefanSolution_recover_iff_isDimensionless hD hx hm]
  congr! 1
  · rw [biotNumber_def]; field_simp [hD.ne', hx.ne']
  · rw [thieleModulus_def]; field_simp [hD.ne', hx.ne', hm.ne']
  · rw [dimensionlessTime_def]; field_simp [hD.ne', hx.ne']
  · exact (mul_div_cancel_right₀ h₀ hx.ne').symm
  · exact (mul_div_cancel_right₀ L hx.ne').symm
  · ext τ; congr 1; field_simp [hD.ne', hx.ne']
  · ext ζ; rw [mul_div_cancel_right₀ ζ hx.ne']
  · ext z; rw [mul_div_cancel_right₀ z hx.ne', mul_div_cancel_left₀ _ hm.ne']

end NondimensionalizationEquivalence

end Papers.arxiv_2305_08520
