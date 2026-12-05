module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Herbert Egger and Michael Mandlmayr,
"On implicit interpolation models for nonlinear anisotropic magnetic material behavior",
arXiv:2311.02380 (v1), https://arxiv.org/abs/2311.02380v1.
Original paper copyright (c) 2023 Herbert Egger and Michael Mandlmayr, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2311_02380/README.md.
-/

public import Papers.arxiv_2311_02380.ConjugateDuality
public import Papers.arxiv_2311_02380.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_2311_02380.Differentiability

/-!
# Implicit Magnetic Energy Model and Analytical Validation of Convex Conjugacy

Formalization of the dual implicit anisotropic magnetic energy contour model, transfer of
well-posedness, continuity, coercivity, symmetry, variable-exponent non-uniqueness,
differentiability, principal-axis second-derivative singularities for `1 < p < 2`, and contour and
functional convexity from the coenergy framework, closed-form analytical validation for linear
principal B--H curves, and exact Legendre--Fenchel conjugacy and constitutive equivalence for both
linear-axis and nonlinear proportional anisotropic magnetic materials in Egger and Mandlmayr
(`arXiv:2311.02380v1`).

## Main declarations

* **Implicit energy contour equations and energy functional**:
  * `MagneticAnisotropy.energyContourLHS`,
    `MagneticAnisotropy.energyContourLHS_eq_coenergyContourLHS`,
    `MagneticAnisotropy.energyVarContourLHS`, `MagneticAnisotropy.energyLinftyContourLHS`.
  * `MagneticAnisotropy.implicitEnergy`,
    `MagneticAnisotropy.implicitEnergy_eq_implicitCoenergy_invBHCurve`.
* **Well-posedness, basic properties, regularity, and convexity of `implicitEnergy`**:
  * `MagneticAnisotropy.existsUnique_pos_energyContourLHS_eq_one`,
    `MagneticAnisotropy.implicitEnergy_pos`,
    `MagneticAnisotropy.energyContourLHS_implicitEnergy`,
    `MagneticAnisotropy.implicitEnergy_eq_iff`,
    `MagneticAnisotropy.implicitEnergy_le_iff_energyContourLHS_le`,
    `MagneticAnisotropy.implicitEnergy_le_iff`,
    `MagneticAnisotropy.implicitEnergy_nonneg`,
    `MagneticAnisotropy.implicitEnergy_pos_iff`,
    `MagneticAnisotropy.implicitEnergy_eq_zero_iff`,
    `MagneticAnisotropy.exists_norm_sq_bounds_implicitEnergy`,
    `MagneticAnisotropy.tendsto_implicitEnergy_zero`,
    `MagneticAnisotropy.tendsto_implicitEnergy_norm_atTop`,
    `MagneticAnisotropy.tendsto_implicitEnergy_div_norm_atTop`,
    `MagneticAnisotropy.continuousOn_implicitEnergy_compl_zero`,
    `MagneticAnisotropy.continuous_implicitEnergy`,
    `MagneticAnisotropy.implicitEnergy_neg_fst`,
    `MagneticAnisotropy.implicitEnergy_neg_snd`,
    `MagneticAnisotropy.implicitEnergy_neg`,
    `MagneticAnisotropy.implicitEnergy_planarVec_zero`,
    `MagneticAnisotropy.implicitEnergy_zero_planarVec`.
  * `MagneticAnisotropy.existsUnique_pos_energyVarContourLHS_of_monotone`,
    `MagneticAnisotropy.exists_smooth_varExponent_energy_multiple_solutions`.
  * `MagneticAnisotropy.contDiff_one_implicitEnergy`,
    `MagneticAnisotropy.isAxisCollinear_fieldFromEnergy_implicitEnergy`,
    `MagneticAnisotropy.not_differentiableAt_implicitEnergy_one`,
    `MagneticAnisotropy.not_contDiff_one_implicitEnergy_one`,
    `MagneticAnisotropy.contDiffAt_two_implicitEnergy`,
    `MagneticAnisotropy.contDiffOn_two_implicitEnergy`,
    `MagneticAnisotropy.contDiffAt_top_implicitEnergy_of_axes_ne_zero`,
    `MagneticAnisotropy.tendsto_reluctivityMatrix_one_one_nhdsNE_axis`,
    `MagneticAnisotropy.tendsto_reluctivityMatrix_zero_zero_nhdsNE_axis`.
  * `MagneticAnisotropy.convex_energyVarSublevel`,
    `MagneticAnisotropy.convex_energyLinftySublevel`,
    `MagneticAnisotropy.convex_sublevel_implicitEnergy`,
    `MagneticAnisotropy.convexOn_implicitEnergy_slice_fst`,
    `MagneticAnisotropy.convexOn_implicitEnergy_slice_snd`,
    `MagneticAnisotropy.implicitEnergy_eq_axisEnergy_weightedLpNorm`,
    `MagneticAnisotropy.convexOn_implicitEnergy_of_proportional`.
* **Analytical validation, Legendre--Fenchel conjugacy, and nonlinear proportional duality**:
  * `MagneticAnisotropy.implicitCoenergy_linearBHCurve_eq_exampleCoenergy`,
    `MagneticAnisotropy.implicitEnergy_linearBHCurve_eq_exampleEnergy`,
    `MagneticAnisotropy.fenchelConjugate_implicitEnergy_linearBHCurve`,
    `MagneticAnisotropy.fenchelConjugate_implicitCoenergy_linearBHCurve`,
    `MagneticAnisotropy.fluxFromCoenergy_linearBHCurve_iff_fieldFromEnergy`,
    `MagneticAnisotropy.norm_fieldFromEnergy_linearBHCurve_two_le`,
    `MagneticAnisotropy.norm_fieldFromEnergy_linearBHCurve_two_eq_iff`,
    `MagneticAnisotropy.exists_hard_direction_implicitEnergy_linearBHCurve`,
    `MagneticAnisotropy.paper_example1_conjugate_duality`.
  * `MagneticAnisotropy.implicitCoenergy_eq_proportionalCoenergy`,
    `MagneticAnisotropy.implicitEnergy_eq_proportionalEnergy`,
    `MagneticAnisotropy.fenchelConjugate_implicitEnergy_of_proportional`,
    `MagneticAnisotropy.fenchelConjugate_implicitCoenergy_of_proportional`,
    `MagneticAnisotropy.fluxFromCoenergy_iff_fieldFromEnergy_of_proportional`,
    `MagneticAnisotropy.isAxisCollinear_fluxFromCoenergy_of_proportional`,
    `MagneticAnisotropy.isAxisCollinear_fieldFromEnergy_of_proportional`,
    `MagneticAnisotropy.saturating_anisotropic_duality_witness`.

## Source correspondence

* Section 1 (`\label{eq:1}`, `\label{eq:3}`, `\label{eq:4}`, `anisotropic.tex:70–76`): implicit
  energy contour equation, convex duality with the implicit coenergy model, and constitutive
  gradient laws.
* Sections 2.1, 2.3, 2.4, 2.5, and 2.6 (`\label{ass:1}`, `\label{lem:2}`, `\label{lem:3}`,
  `\label{lem:5}`, `\label{eq:special}`, `\label{wec:2.6}`, `anisotropic.tex:207–212, 288–303`):
  transfer of unique solvability, continuity, coercivity, symmetry, principal-axis reproduction,
  variable-exponent non-uniqueness, `C¹` and `C²` regularity, principal-axis second-derivative
  singularities for `1 < p < 2`, and sublevel and proportional convexity to the implicit energy
  model.
* Section 3 (`\label{eq:ex1}`, `\label{eq:ex1b}`, `anisotropic.tex:220–271`): closed-form linear
  principal-axis representations, quadratic versus off-axis hard-magnetization direction, concrete
  benchmark parameters `c₁ = 2`, `c₂ = 1`, `n = 13 / 3`, `p = 13 / 10`, and exact Legendre--Fenchel
  conjugacy and constitutive equivalence extending to the nonlinear proportional setting.

## Formalization notes

* Section 2.6 (`\label{wec:2.6}`, `anisotropic.tex:208`, `arXiv:2311.02380v1`) transfers the
  convexity assertions of Section 2.5 to the implicit energy model (`\label{eq:4}`); as in the
  coenergy setting, sublevel sets (`convex_energyVarSublevel`, `convex_energyLinftySublevel`,
  `convex_sublevel_implicitEnergy`) rather than exact level sets are convex.
* Section 3 (`\label{eq:ex1b}`, `anisotropic.tex:258`, `arXiv:2311.02380v1`) omits a closing
  parenthesis in `w(b_1, b_2) = \tfrac{1}{2} \|(c_1 b_1, c_2 b_2\|_p^2`, formalized via
  `exampleEnergy c₁ c₂ p b` (`implicitEnergy_linearBHCurve_eq_exampleEnergy`), and
  `anisotropic.tex:269` writes `h = \nabla_b w(h)` instead of `h = \nabla_b w(b)` when stating the
  constitutive equivalence with `b = \nabla_h w_*(h)`
  (`fluxFromCoenergy_linearBHCurve_iff_fieldFromEnergy`,
  `fluxFromCoenergy_iff_fieldFromEnergy_of_proportional`).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2311_02380

namespace MagneticAnisotropy

/-! ### 1. Implicit Energy Contour Equations and Energy Functional -/

section EnergyContourDefs

/-- Left-hand side `(|b 0| / invAxisEnergy b₁ w) ^ p + (|b 1| / invAxisEnergy b₂ w) ^ p` of the
constant-exponent implicit energy contour equation. -/
noncomputable def energyContourLHS (b₁ b₂ : ℝ → ℝ) (p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) : ℝ :=
  (|b 0| / invAxisEnergy b₁ w) ^ p + (|b 1| / invAxisEnergy b₂ w) ^ p

/-- Definitional equation for `energyContourLHS`. -/
theorem energyContourLHS_def (b₁ b₂ : ℝ → ℝ) (p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    energyContourLHS b₁ b₂ p b w =
      (|b 0| / invAxisEnergy b₁ w) ^ p + (|b 1| / invAxisEnergy b₂ w) ^ p := rfl

/-- Evaluation lemma for `energyContourLHS`. -/
@[simp, grind =]
theorem energyContourLHS_apply (b₁ b₂ : ℝ → ℝ) (p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    energyContourLHS b₁ b₂ p b w =
      (|b 0| / invAxisEnergy b₁ w) ^ p + (|b 1| / invAxisEnergy b₂ w) ^ p := rfl

/-- `energyContourLHS` for principal B--H curves `b₁, b₂` coincides with `coenergyContourLHS` for
their global inverses `invBHCurve b₁, invBHCurve b₂`. -/
theorem energyContourLHS_eq_coenergyContourLHS (b₁ b₂ : ℝ → ℝ) (p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    energyContourLHS b₁ b₂ p b w =
      coenergyContourLHS (invBHCurve b₁) (invBHCurve b₂) p b w := rfl

/-- Left-hand side `energyContourLHS b₁ b₂ (p w) b w` of the variable-exponent implicit energy
contour equation. -/
noncomputable def energyVarContourLHS (b₁ b₂ p : ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) : ℝ :=
  energyContourLHS b₁ b₂ (p w) b w

/-- Definitional equation for `energyVarContourLHS`. -/
theorem energyVarContourLHS_def (b₁ b₂ p : ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    energyVarContourLHS b₁ b₂ p b w = energyContourLHS b₁ b₂ (p w) b w := rfl

/-- Evaluation lemma for `energyVarContourLHS`. -/
@[simp, grind =]
theorem energyVarContourLHS_apply (b₁ b₂ p : ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    energyVarContourLHS b₁ b₂ p b w =
      (|b 0| / invAxisEnergy b₁ w) ^ p w + (|b 1| / invAxisEnergy b₂ w) ^ p w := rfl

private lemma energyVarContourLHS_eq_coenergyVarContourLHS (b₁ b₂ p : ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    energyVarContourLHS b₁ b₂ p b w =
      coenergyVarContourLHS (invBHCurve b₁) (invBHCurve b₂) p b w := rfl

/-- Left-hand side `max (|b 0| / invAxisEnergy b₁ w) (|b 1| / invAxisEnergy b₂ w)` of the `p = ∞`
implicit energy contour equation. -/
noncomputable def energyLinftyContourLHS (b₁ b₂ : ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) : ℝ :=
  max (|b 0| / invAxisEnergy b₁ w) (|b 1| / invAxisEnergy b₂ w)

/-- Definitional equation for `energyLinftyContourLHS`. -/
theorem energyLinftyContourLHS_def (b₁ b₂ : ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    energyLinftyContourLHS b₁ b₂ b w =
      max (|b 0| / invAxisEnergy b₁ w) (|b 1| / invAxisEnergy b₂ w) := rfl

/-- Evaluation lemma for `energyLinftyContourLHS`. -/
@[simp, grind =]
theorem energyLinftyContourLHS_apply (b₁ b₂ : ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    energyLinftyContourLHS b₁ b₂ b w =
      max (|b 0| / invAxisEnergy b₁ w) (|b 1| / invAxisEnergy b₂ w) := rfl

/-- Implicit planar magnetic energy functional `w(b)`, equal to `0` at `b = 0` and to the unique
positive root `w > 0` of `energyContourLHS b₁ b₂ p b w = 1` for `b ≠ 0`. -/
noncomputable def implicitEnergy (b₁ b₂ : ℝ → ℝ) (p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if b = 0 then 0
  else
    @dite _ (∃ w : ℝ, 0 < w ∧ energyContourLHS b₁ b₂ p b w = 1) (Classical.propDecidable _)
      (fun hex ↦ Classical.choose hex) (fun _ ↦ 0)

/-- Definitional equation for `implicitEnergy`. -/
theorem implicitEnergy_def (b₁ b₂ : ℝ → ℝ) (p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    implicitEnergy b₁ b₂ p b =
      if b = 0 then 0
      else
        @dite _ (∃ w : ℝ, 0 < w ∧ energyContourLHS b₁ b₂ p b w = 1) (Classical.propDecidable _)
          (fun hex ↦ Classical.choose hex) (fun _ ↦ 0) := rfl

/-- `implicitEnergy` vanishes at the origin. -/
@[simp]
theorem implicitEnergy_zero (b₁ b₂ : ℝ → ℝ) (p : ℝ) :
    implicitEnergy b₁ b₂ p 0 = 0 := by
  simp [implicitEnergy_def]

/-- `implicitEnergy b₁ b₂ p` coincides with the implicit coenergy functional built from the global
inverse principal curves `invBHCurve b₁` and `invBHCurve b₂`. -/
theorem implicitEnergy_eq_implicitCoenergy_invBHCurve (b₁ b₂ : ℝ → ℝ) (p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) :
    implicitEnergy b₁ b₂ p b = implicitCoenergy (invBHCurve b₁) (invBHCurve b₂) p b := rfl

end EnergyContourDefs

/-! ### 2. Well-Posedness, Basic Properties, Variable Exponents, and Convexity -/

section EnergyWellPosedness

/-- For principal B--H curves `b₁, b₂`, constant positive exponent `p > 0`, and any nonzero flux
`b ≠ 0`, the implicit energy contour equation `energyContourLHS b₁ b₂ p b w = 1` admits a unique
positive solution `w > 0`. -/
theorem existsUnique_pos_energyContourLHS_eq_one {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) :
    ∃! w : ℝ, 0 < w ∧ energyContourLHS b₁ b₂ p b w = 1 :=
  existsUnique_pos_coenergyContourLHS_eq_one hb₁.invBHCurve hb₂.invBHCurve hp hb

/-- For `b ≠ 0`, `implicitEnergy b₁ b₂ p b` is strictly positive. -/
theorem implicitEnergy_pos {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) :
    0 < implicitEnergy b₁ b₂ p b :=
  implicitCoenergy_pos hb₁.invBHCurve hb₂.invBHCurve hp hb

/-- For `b ≠ 0`, `implicitEnergy b₁ b₂ p b` satisfies the contour equation
`energyContourLHS b₁ b₂ p b (implicitEnergy b₁ b₂ p b) = 1`. -/
theorem energyContourLHS_implicitEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) :
    energyContourLHS b₁ b₂ p b (implicitEnergy b₁ b₂ p b) = 1 :=
  coenergyContourLHS_implicitCoenergy hb₁.invBHCurve hb₂.invBHCurve hp hb

/-- Characterization of `implicitEnergy b₁ b₂ p b` for `b ≠ 0` as the unique positive root of
`energyContourLHS b₁ b₂ p b w = 1`. -/
theorem implicitEnergy_eq_iff {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) {w : ℝ} :
    implicitEnergy b₁ b₂ p b = w ↔ 0 < w ∧ energyContourLHS b₁ b₂ p b w = 1 :=
  implicitCoenergy_eq_iff hb₁.invBHCurve hb₂.invBHCurve hp hb

/-- Sublevel comparison: for any `b` and `s > 0`, `implicitEnergy b₁ b₂ p b ≤ s` if and only if
`energyContourLHS b₁ b₂ p b s ≤ 1`. -/
theorem implicitEnergy_le_iff_energyContourLHS_le {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    (b : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    implicitEnergy b₁ b₂ p b ≤ s ↔ energyContourLHS b₁ b₂ p b s ≤ 1 :=
  implicitCoenergy_le_iff_coenergyContourLHS_le hb₁.invBHCurve hb₂.invBHCurve hp b hs

/-- Sublevel comparison for `implicitEnergy` in coordinate form for all `b` and `s > 0`. -/
theorem implicitEnergy_le_iff {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    (b : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    implicitEnergy b₁ b₂ p b ≤ s ↔
      (|b 0| / invAxisEnergy b₁ s) ^ p + (|b 1| / invAxisEnergy b₂ s) ^ p ≤ 1 :=
  implicitCoenergy_le_iff hb₁.invBHCurve hb₂.invBHCurve hp b hs

/-- `implicitEnergy b₁ b₂ p` is everywhere nonnegative. -/
theorem implicitEnergy_nonneg {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    (b : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ implicitEnergy b₁ b₂ p b :=
  implicitCoenergy_nonneg hb₁.invBHCurve hb₂.invBHCurve hp b

/-- `implicitEnergy b₁ b₂ p b` is strictly positive if and only if `b ≠ 0`. -/
theorem implicitEnergy_pos_iff {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    {b : EuclideanSpace ℝ (Fin 2)} :
    0 < implicitEnergy b₁ b₂ p b ↔ b ≠ 0 :=
  implicitCoenergy_pos_iff hb₁.invBHCurve hb₂.invBHCurve hp

/-- `implicitEnergy b₁ b₂ p b = 0` if and only if `b = 0`. -/
theorem implicitEnergy_eq_zero_iff {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    {b : EuclideanSpace ℝ (Fin 2)} :
    implicitEnergy b₁ b₂ p b = 0 ↔ b = 0 :=
  implicitCoenergy_eq_zero_iff hb₁.invBHCurve hb₂.invBHCurve hp

/-- Every constant-exponent implicit energy functional built from principal B--H curves admits
global two-sided quadratic Euclidean norm bounds `c₁ * ‖b‖² ≤ w(b) ≤ c₂ * ‖b‖²`. -/
theorem exists_norm_sq_bounds_implicitEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ b : EuclideanSpace ℝ (Fin 2),
        c₁ * ‖b‖ ^ 2 ≤ implicitEnergy b₁ b₂ p b ∧
          implicitEnergy b₁ b₂ p b ≤ c₂ * ‖b‖ ^ 2 :=
  exists_norm_sq_bounds_implicitCoenergy hb₁.invBHCurve hb₂.invBHCurve hp

/-- `implicitEnergy b₁ b₂ p b → 0` as `b → 0`. -/
theorem tendsto_implicitEnergy_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p) :
    Tendsto (implicitEnergy b₁ b₂ p) (nhds 0) (nhds 0) :=
  tendsto_implicitCoenergy_zero hb₁.invBHCurve hb₂.invBHCurve hp

/-- `implicitEnergy b₁ b₂ p b → +∞` as `‖b‖ → +∞`. -/
theorem tendsto_implicitEnergy_norm_atTop {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p) :
    Tendsto (implicitEnergy b₁ b₂ p) (comap norm atTop) atTop :=
  tendsto_implicitCoenergy_norm_atTop hb₁.invBHCurve hb₂.invBHCurve hp

/-- Superlinear coercivity: `implicitEnergy b₁ b₂ p b / ‖b‖ → +∞` as `‖b‖ → +∞`. -/
theorem tendsto_implicitEnergy_div_norm_atTop {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun b ↦ implicitEnergy b₁ b₂ p b / ‖b‖) (comap norm atTop) atTop :=
  tendsto_implicitCoenergy_div_norm_atTop hb₁.invBHCurve hb₂.invBHCurve hp

/-- `implicitEnergy b₁ b₂ p` is continuous on `ℝ² \ {0}`. -/
theorem continuousOn_implicitEnergy_compl_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p) :
    ContinuousOn (implicitEnergy b₁ b₂ p) {0}ᶜ :=
  continuousOn_implicitCoenergy_compl_zero hb₁.invBHCurve hb₂.invBHCurve hp

/-- `implicitEnergy b₁ b₂ p` is globally continuous on `ℝ²`. -/
theorem continuous_implicitEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p) :
    Continuous (implicitEnergy b₁ b₂ p) :=
  continuous_implicitCoenergy hb₁.invBHCurve hb₂.invBHCurve hp

/-- Coordinate reflection symmetry of `implicitEnergy` in the first component. -/
theorem implicitEnergy_neg_fst (b₁ b₂ : ℝ → ℝ) (p t₁ t₂ : ℝ) :
    implicitEnergy b₁ b₂ p (planarVec (-t₁) t₂) = implicitEnergy b₁ b₂ p (planarVec t₁ t₂) :=
  implicitCoenergy_neg_fst (invBHCurve b₁) (invBHCurve b₂) p t₁ t₂

/-- Coordinate reflection symmetry of `implicitEnergy` in the second component. -/
theorem implicitEnergy_neg_snd (b₁ b₂ : ℝ → ℝ) (p t₁ t₂ : ℝ) :
    implicitEnergy b₁ b₂ p (planarVec t₁ (-t₂)) = implicitEnergy b₁ b₂ p (planarVec t₁ t₂) :=
  implicitCoenergy_neg_snd (invBHCurve b₁) (invBHCurve b₂) p t₁ t₂

/-- Central symmetry `w(-b) = w(b)` of `implicitEnergy`. -/
theorem implicitEnergy_neg (b₁ b₂ : ℝ → ℝ) (p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    implicitEnergy b₁ b₂ p (-b) = implicitEnergy b₁ b₂ p b :=
  implicitCoenergy_neg (invBHCurve b₁) (invBHCurve b₂) p b

/-- Along the first principal axis, `implicitEnergy` exactly reproduces `axisEnergy b₁`. -/
theorem implicitEnergy_planarVec_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p) (t₁ : ℝ) :
    implicitEnergy b₁ b₂ p (planarVec t₁ 0) = axisEnergy b₁ t₁ := by
  rw [implicitEnergy_eq_implicitCoenergy_invBHCurve,
    implicitCoenergy_planarVec_zero hb₁.invBHCurve hb₂.invBHCurve hp, axisEnergy_def]

/-- Along the second principal axis, `implicitEnergy` exactly reproduces `axisEnergy b₂`. -/
theorem implicitEnergy_zero_planarVec {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p) (t₂ : ℝ) :
    implicitEnergy b₁ b₂ p (planarVec 0 t₂) = axisEnergy b₂ t₂ := by
  rw [implicitEnergy_eq_implicitCoenergy_invBHCurve,
    implicitCoenergy_zero_planarVec hb₁.invBHCurve hb₂.invBHCurve hp, axisEnergy_def]

end EnergyWellPosedness

section EnergyVariableExponentAndConvexity

/-- If the exponent profile `p` is continuous, nondecreasing, and uniformly bounded away from `0`
on `(0, ∞)`, then for every nonzero flux `b ≠ 0` the variable-exponent energy contour equation
`energyVarContourLHS b₁ b₂ p b w = 1` admits a unique positive root `w > 0`. -/
theorem existsUnique_pos_energyVarContourLHS_of_monotone {b₁ b₂ p : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    (hp_cont : ContinuousOn p (Set.Ioi 0)) (hp_mono : MonotoneOn p (Set.Ioi 0))
    (hp_pos : ∃ p₀ > 0, ∀ w > 0, p₀ ≤ p w)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) :
    ∃! w : ℝ, 0 < w ∧ energyVarContourLHS b₁ b₂ p b w = 1 :=
  existsUnique_pos_coenergyVarContourLHS_of_monotone
    hb₁.invBHCurve hb₂.invBHCurve hp_cont hp_mono hp_pos hb

/-- Smooth variable-exponent non-uniqueness for the implicit energy model: there exists a
smooth (`C^∞`) exponent profile `p : ℝ → ℝ` with `1 ≤ p w` everywhere such that for
`linearBHCurve 1` on both principal axes and `b = planarVec 1 1 ≠ 0`,
`energyVarContourLHS ... w = 1` has at least three distinct positive solutions
`0 < w₁ < w₂ < w₃`. -/
theorem exists_smooth_varExponent_energy_multiple_solutions :
    IsPrincipalBHCurve (linearBHCurve 1) ∧ planarVec 1 1 ≠ 0 ∧
      ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ w : ℝ, 1 ≤ p w) ∧
        ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧
          energyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) p (planarVec 1 1) w₁ = 1 ∧
          energyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) p (planarVec 1 1) w₂ = 1 ∧
          energyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) p (planarVec 1 1) w₃ = 1 := by
  obtain ⟨hb, hh, p, hp_smooth, hp_ge_one, w₁, w₂, w₃, hw₁, hw₁₂, hw₂₃, h1, h2, h3⟩ :=
    exists_smooth_varExponent_multiple_solutions
  have hinv : invBHCurve (linearBHCurve 1) = linearBHCurve 1 := by
    ext t
    rw [invBHCurve_linearBHCurve one_ne_zero, linearBHCurve_apply]
    ring
  have hconv (w : ℝ) :
      energyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) p (planarVec 1 1) w =
        coenergyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) p (planarVec 1 1) w := by
    rw [energyVarContourLHS_eq_coenergyVarContourLHS, hinv]
  exact ⟨hb, hh, p, hp_smooth, hp_ge_one, w₁, w₂, w₃, hw₁, hw₁₂, hw₂₃,
    (hconv w₁).trans h1, (hconv w₂).trans h2, (hconv w₃).trans h3⟩

/-- For any positive energy level `s > 0` with `1 ≤ p s`, the variable-exponent energy contour
sublevel set `{b | energyVarContourLHS b₁ b₂ p b s ≤ 1}` is convex. -/
theorem convex_energyVarSublevel {b₁ b₂ p : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {s : ℝ} (hs : 0 < s) (hp : 1 ≤ p s) :
    Convex ℝ {b : EuclideanSpace ℝ (Fin 2) | energyVarContourLHS b₁ b₂ p b s ≤ 1} :=
  convex_coenergyVarSublevel hb₁.invBHCurve hb₂.invBHCurve hs hp

/-- For any positive energy level `s > 0`, the `p = ∞` energy contour sublevel set
`{b | energyLinftyContourLHS b₁ b₂ b s ≤ 1}` is convex. -/
theorem convex_energyLinftySublevel {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {s : ℝ} (hs : 0 < s) :
    Convex ℝ {b : EuclideanSpace ℝ (Fin 2) | energyLinftyContourLHS b₁ b₂ b s ≤ 1} :=
  convex_coenergyLinftySublevel hb₁.invBHCurve hb₂.invBHCurve hs

/-- For constant exponent `1 ≤ p`, every sublevel set `{b | implicitEnergy b₁ b₂ p b ≤ s}` is
convex in `ℝ²`. -/
theorem convex_sublevel_implicitEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    Convex ℝ {b : EuclideanSpace ℝ (Fin 2) | implicitEnergy b₁ b₂ p b ≤ s} :=
  convex_sublevel_implicitCoenergy hb₁.invBHCurve hb₂.invBHCurve hp s

/-- For constant exponent `1 ≤ p`, restricting `implicitEnergy b₁ b₂ p` to the first principal axis
yields a convex function on `ℝ`. -/
theorem convexOn_implicitEnergy_slice_fst {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t₁ : ℝ ↦ implicitEnergy b₁ b₂ p (planarVec t₁ 0)) :=
  convexOn_implicitCoenergy_slice_fst hb₁.invBHCurve hb₂.invBHCurve hp

/-- For constant exponent `1 ≤ p`, restricting `implicitEnergy b₁ b₂ p` to the second principal
axis yields a convex function on `ℝ`. -/
theorem convexOn_implicitEnergy_slice_snd {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t₂ : ℝ ↦ implicitEnergy b₁ b₂ p (planarVec 0 t₂)) :=
  convexOn_implicitCoenergy_slice_snd hb₁.invBHCurve hb₂.invBHCurve hp

/-- When `invAxisEnergy b₁ w = mu * invAxisEnergy b₂ w` for all `w > 0` (`mu > 0`, `p > 0`),
`implicitEnergy b₁ b₂ p b` equals `axisEnergy b₂ (weightedLpNorm mu 1 p b)` everywhere. -/
theorem implicitEnergy_eq_axisEnergy_weightedLpNorm {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {p mu : ℝ} (hp : 0 < p) (hmu : 0 < mu)
    (hprop : ∀ w > 0, invAxisEnergy b₁ w = mu * invAxisEnergy b₂ w)
    (b : EuclideanSpace ℝ (Fin 2)) :
    implicitEnergy b₁ b₂ p b = axisEnergy b₂ (weightedLpNorm mu 1 p b) := by
  rw [implicitEnergy_eq_implicitCoenergy_invBHCurve, axisEnergy_def]
  exact implicitCoenergy_eq_axisCoenergy_weightedLpNorm hb₁.invBHCurve hb₂.invBHCurve hp hmu
    (fun w hw ↦ by simpa only [invAxisEnergy_def] using hprop w hw) b

/-- Global convexity of `implicitEnergy b₁ b₂ p` on `ℝ²` for constant exponent `1 ≤ p` when the
inverse principal-axis energies are proportional (`invAxisEnergy b₁ w = mu * invAxisEnergy b₂ w`
for all `w > 0` with `0 < mu`). -/
theorem convexOn_implicitEnergy_of_proportional {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {p mu : ℝ} (hp : 1 ≤ p) (hmu : 0 < mu)
    (hprop : ∀ w > 0, invAxisEnergy b₁ w = mu * invAxisEnergy b₂ w) :
    ConvexOn ℝ Set.univ (implicitEnergy b₁ b₂ p) := by
  rw [show implicitEnergy b₁ b₂ p = implicitCoenergy (invBHCurve b₁) (invBHCurve b₂) p from
    funext (implicitEnergy_eq_implicitCoenergy_invBHCurve b₁ b₂ p)]
  exact convexOn_implicitCoenergy_of_proportional hb₁.invBHCurve hb₂.invBHCurve hp hmu
    fun w hw ↦ by simpa only [invAxisEnergy_def] using hprop w hw

end EnergyVariableExponentAndConvexity

/-! ### 3. Closed-Form Linear-Axis Validation and Exact Legendre--Fenchel Conjugacy -/

section LinearAxisValidation

private lemma invAxisCoenergy_linearBHCurve_proportional {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) :
    ∀ w > 0, invAxisCoenergy (linearBHCurve c₁) w =
      (c₁ / c₂) * invAxisCoenergy (linearBHCurve c₂) w := by
  intro w hw
  rw [invAxisCoenergy_linearBHCurve hc₁ hw.le, invAxisCoenergy_linearBHCurve hc₂ hw.le]
  field_simp [hc₂.ne']

/-- For linear principal-axis B--H curves `linearBHCurve c₁` and `linearBHCurve c₂` (`c₁, c₂ > 0`)
and positive exponent `n > 0`, `implicitCoenergy` coincides everywhere with the closed-form weighted
$\ell^n$ coenergy `exampleCoenergy c₁ c₂ n`. -/
theorem implicitCoenergy_linearBHCurve_eq_exampleCoenergy {c₁ c₂ n : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 0 < n) (h : EuclideanSpace ℝ (Fin 2)) :
    implicitCoenergy (linearBHCurve c₁) (linearBHCurve c₂) n h = exampleCoenergy c₁ c₂ n h := by
  have hb₁ := isPrincipalBHCurve_linearBHCurve hc₁.ne'
  have hb₂ := isPrincipalBHCurve_linearBHCurve hc₂.ne'
  rw [implicitCoenergy_eq_axisCoenergy_weightedLpNorm hb₁ hb₂ hn (div_pos hc₁ hc₂)
      (invAxisCoenergy_linearBHCurve_proportional hc₁ hc₂) h,
    ← proportionalCoenergy_apply, proportionalCoenergy_linearBHCurve hc₁ hc₂ hn h]

/-- For linear principal-axis B--H curves `linearBHCurve c₁` and `linearBHCurve c₂` (`c₁, c₂ > 0`)
and positive exponent `p > 0`, `implicitEnergy` coincides everywhere with the closed-form weighted
$\ell^p$ energy `exampleEnergy c₁ c₂ p`. -/
theorem implicitEnergy_linearBHCurve_eq_exampleEnergy {c₁ c₂ p : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p) (b : EuclideanSpace ℝ (Fin 2)) :
    implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p b = exampleEnergy c₁ c₂ p b := by
  have hb₁ := isPrincipalBHCurve_linearBHCurve hc₁.ne'
  have hb₂ := isPrincipalBHCurve_linearBHCurve hc₂.ne'
  have hprop_en : ∀ w > 0, invAxisEnergy (linearBHCurve c₁) w =
      (c₁ / c₂)⁻¹ * invAxisEnergy (linearBHCurve c₂) w :=
    (proportional_invAxisCoenergy_iff_invAxisEnergy hb₁ hb₂ (div_pos hc₁ hc₂)).mp
      (invAxisCoenergy_linearBHCurve_proportional hc₁ hc₂)
  rw [implicitEnergy_eq_axisEnergy_weightedLpNorm hb₁ hb₂ hp (inv_pos.mpr (div_pos hc₁ hc₂))
      hprop_en b,
    ← proportionalEnergy_apply, proportionalEnergy_linearBHCurve hc₁ hc₂ hp b]

/-- For linear principal-axis B--H curves (`0 < c₁, c₂`) and conjugate exponents `1 < n`,
`p = n / (n - 1)`, the Legendre--Fenchel conjugate of `implicitEnergy (linearBHCurve c₁)
(linearBHCurve c₂) p` is `implicitCoenergy (linearBHCurve c₁) (linearBHCurve c₂) n`. -/
theorem fenchelConjugate_implicitEnergy_linearBHCurve {c₁ c₂ n p : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 < n) (hp : p = n / (n - 1))
    (h : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun b ↦ (implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p b : EReal)) h =
      (implicitCoenergy (linearBHCurve c₁) (linearBHCurve c₂) n h : EReal) := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp
  have hen : (fun b ↦ (implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p b : EReal)) =
      fun b ↦ (exampleEnergy c₁ c₂ p b : EReal) :=
    funext fun b ↦ by rw [implicitEnergy_linearBHCurve_eq_exampleEnergy hc₁ hc₂ hpq.symm.pos b]
  rw [hen, implicitCoenergy_linearBHCurve_eq_exampleCoenergy hc₁ hc₂ hpq.pos h]
  exact fenchelConjugate_exampleEnergy hc₁ hc₂ hn hp h

/-- For linear principal-axis B--H curves (`0 < c₁, c₂`) and conjugate exponents `1 < n`,
`p = n / (n - 1)`, the Legendre--Fenchel conjugate of `implicitCoenergy (linearBHCurve c₁)
(linearBHCurve c₂) n` is `implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p`. -/
theorem fenchelConjugate_implicitCoenergy_linearBHCurve {c₁ c₂ n p : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 < n) (hp : p = n / (n - 1))
    (b : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun h ↦ (implicitCoenergy (linearBHCurve c₁) (linearBHCurve c₂) n h : EReal)) b =
      (implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p b : EReal) := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp
  have hco : (fun h ↦ (implicitCoenergy (linearBHCurve c₁) (linearBHCurve c₂) n h : EReal)) =
      fun h ↦ (exampleCoenergy c₁ c₂ n h : EReal) :=
    funext fun h ↦ by rw [implicitCoenergy_linearBHCurve_eq_exampleCoenergy hc₁ hc₂ hpq.pos h]
  rw [hco, implicitEnergy_linearBHCurve_eq_exampleEnergy hc₁ hc₂ hpq.symm.pos b]
  exact fenchelConjugate_exampleCoenergy hc₁ hc₂ hn hp b

/-- Equivalence of the constitutive gradient relations `b = ∇_h w_*(h)` and `h = ∇_b w(b)` for the
implicit coenergy and energy functionals with linear principal B--H curves (`0 < c₁, c₂`) and
conjugate exponents `1 < n`, `p = n / (n - 1)`. -/
theorem fluxFromCoenergy_linearBHCurve_iff_fieldFromEnergy {c₁ c₂ n p : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 < n) (hp : p = n / (n - 1))
    {h b : EuclideanSpace ℝ (Fin 2)} :
    b = fluxFromCoenergy (implicitCoenergy (linearBHCurve c₁) (linearBHCurve c₂) n) h ↔
      h = fieldFromEnergy (implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p) b := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp
  rw [show implicitCoenergy (linearBHCurve c₁) (linearBHCurve c₂) n = exampleCoenergy c₁ c₂ n from
      funext (implicitCoenergy_linearBHCurve_eq_exampleCoenergy hc₁ hc₂ hpq.pos),
    show implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p = exampleEnergy c₁ c₂ p from
      funext (implicitEnergy_linearBHCurve_eq_exampleEnergy hc₁ hc₂ hpq.symm.pos),
    fluxFromCoenergy_apply, gradient_exampleCoenergy hc₁ hc₂ hn h,
    fieldFromEnergy_apply, gradient_exampleEnergy hc₁ hc₂ hpq.symm.lt b]
  exact eq_exampleDualFlux_iff hc₁ hc₂ hn hp h b

/-- In the quadratic linear-axis implicit energy model (`p = 2`, `0 < c₂ < c₁`), the magnetic field
norm for any unit magnetic flux vector `‖b‖ = 1` satisfies `‖∇ w(b)‖ ≤ c₁ ^ 2`. -/
theorem norm_fieldFromEnergy_linearBHCurve_two_le {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1) :
    ‖fieldFromEnergy (implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) 2) b‖ ≤ c₁ ^ 2 := by
  rw [show implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) 2 = exampleEnergy c₁ c₂ 2 from
      funext (implicitEnergy_linearBHCurve_eq_exampleEnergy (hc₂.trans hc) hc₂ zero_lt_two),
    fieldFromEnergy_apply]
  exact norm_gradient_exampleEnergy_two_le hc₂ hc hb

/-- In the quadratic linear-axis implicit energy model (`p = 2`, `0 < c₂ < c₁`), maximum magnetic
field strength `‖∇ w(b)‖ = c₁ ^ 2` on `‖b‖ = 1` occurs if and only if `b` lies along the transverse
principal axis `b 1 = 0`. -/
theorem norm_fieldFromEnergy_linearBHCurve_two_eq_iff {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1) :
    ‖fieldFromEnergy (implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) 2) b‖ = c₁ ^ 2 ↔
      b 1 = 0 := by
  rw [show implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) 2 = exampleEnergy c₁ c₂ 2 from
      funext (implicitEnergy_linearBHCurve_eq_exampleEnergy (hc₂.trans hc) hc₂ zero_lt_two),
    fieldFromEnergy_apply]
  exact norm_gradient_exampleEnergy_two_eq_iff hc₂ hc hb

/-- For linear principal B--H curves (`0 < c₁, c₂`), superquadratic coenergy exponent `2 < n`, and
conjugate energy exponent `p = n / (n - 1)`, there exists a unit magnetic flux vector `b` strictly
off both principal axes whose field strength `‖fieldFromEnergy (implicitEnergy ...) b‖` strictly
exceeds `max (c₁ ^ 2) (c₂ ^ 2)`. -/
theorem exists_hard_direction_implicitEnergy_linearBHCurve {c₁ c₂ n p : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 2 < n) (hp : p = n / (n - 1)) :
    ∃ b : EuclideanSpace ℝ (Fin 2), ‖b‖ = 1 ∧ b 0 ≠ 0 ∧ b 1 ≠ 0 ∧
      max (c₁ ^ 2) (c₂ ^ 2) <
        ‖fieldFromEnergy (implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p) b‖ := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent (one_lt_two.trans hn)).mpr hp
  obtain ⟨b, hb, hb0, hb1, hgt⟩ := exists_hard_direction_exampleEnergy hc₁ hc₂ hn hp
  refine ⟨b, hb, hb0, hb1, ?_⟩
  rwa [show implicitEnergy (linearBHCurve c₁) (linearBHCurve c₂) p = exampleEnergy c₁ c₂ p from
      funext (implicitEnergy_linearBHCurve_eq_exampleEnergy hc₁ hc₂ hpq.symm.pos),
    fieldFromEnergy_apply]

/-- Concrete numerical benchmark with `c₁ = 2`, `c₂ = 1`, `n = 13 / 3`, and `p = 13 / 10`:
conjugate exponent relation, mutual Legendre--Fenchel conjugacy of `implicitEnergy` and
`implicitCoenergy`, equivalence of the constitutive gradient laws `b = ∇ w_*(h) ↔ h = ∇ w(b)`, and
existence of an off-axis hard-magnetization direction with `‖∇ w(b)‖ > 4` on `‖b‖ = 1`. -/
theorem paper_example1_conjugate_duality :
    (13 / 3 : ℝ) / (13 / 3 - 1) = 13 / 10 ∧
      (∀ h : EuclideanSpace ℝ (Fin 2),
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun b ↦ (implicitEnergy (linearBHCurve 2) (linearBHCurve 1) (13 / 10) b : EReal)) h =
          (implicitCoenergy (linearBHCurve 2) (linearBHCurve 1) (13 / 3) h : EReal)) ∧
      (∀ b : EuclideanSpace ℝ (Fin 2),
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun h ↦ (implicitCoenergy (linearBHCurve 2) (linearBHCurve 1) (13 / 3) h : EReal)) b =
          (implicitEnergy (linearBHCurve 2) (linearBHCurve 1) (13 / 10) b : EReal)) ∧
      (∀ h b : EuclideanSpace ℝ (Fin 2),
        b = fluxFromCoenergy (implicitCoenergy (linearBHCurve 2) (linearBHCurve 1) (13 / 3)) h ↔
          h = fieldFromEnergy (implicitEnergy (linearBHCurve 2) (linearBHCurve 1) (13 / 10)) b) ∧
      (∃ b : EuclideanSpace ℝ (Fin 2), ‖b‖ = 1 ∧ b 0 ≠ 0 ∧ b 1 ≠ 0 ∧
        (4 : ℝ) <
          ‖fieldFromEnergy (implicitEnergy (linearBHCurve 2) (linearBHCurve 1) (13 / 10)) b‖) := by
  have hconj : (13 / 3 : ℝ) / (13 / 3 - 1) = 13 / 10 := by norm_num
  have hn1 : (1 : ℝ) < 13 / 3 := by norm_num
  obtain ⟨b, hb, hb0, hb1, hgt⟩ := exists_hard_direction_example1
  have hgt' :
      (4 : ℝ) <
        ‖fieldFromEnergy (implicitEnergy (linearBHCurve 2) (linearBHCurve 1) (13 / 10)) b‖ := by
    rwa [show implicitEnergy (linearBHCurve 2) (linearBHCurve 1) (13 / 10) =
        exampleEnergy 2 1 (13 / 10) from funext
          (implicitEnergy_linearBHCurve_eq_exampleEnergy zero_lt_two zero_lt_one (by norm_num)),
      fieldFromEnergy_apply]
  exact ⟨hconj,
    fenchelConjugate_implicitEnergy_linearBHCurve zero_lt_two zero_lt_one hn1 hconj.symm,
    fenchelConjugate_implicitCoenergy_linearBHCurve zero_lt_two zero_lt_one hn1 hconj.symm,
    fun h b ↦
      fluxFromCoenergy_linearBHCurve_iff_fieldFromEnergy zero_lt_two zero_lt_one hn1 hconj.symm,
    ⟨b, hb, hb0, hb1, hgt'⟩⟩

end LinearAxisValidation

/-! ### 4. Nonlinear Proportional Generalization and Saturating Material Witness -/

section NonlinearProportionalDuality

/-- When `invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w` for all `w > 0` (`lam > 0`, `n > 0`),
`implicitCoenergy b₁ b₂ n` equals `proportionalCoenergy b₂ lam n`. -/
theorem implicitCoenergy_eq_proportionalCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {lam n : ℝ} (hlam : 0 < lam) (hn : 0 < n)
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w) :
    implicitCoenergy b₁ b₂ n = proportionalCoenergy b₂ lam n := by
  ext h
  rw [proportionalCoenergy_apply]
  exact implicitCoenergy_eq_axisCoenergy_weightedLpNorm hb₁ hb₂ hn hlam hprop h

/-- When `invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w` for all `w > 0` (`lam > 0`, `p > 0`),
`implicitEnergy b₁ b₂ p` equals `proportionalEnergy b₂ lam p`. -/
theorem implicitEnergy_eq_proportionalEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w) :
    implicitEnergy b₁ b₂ p = proportionalEnergy b₂ lam p := by
  have hprop_en : ∀ w > 0, invAxisEnergy b₁ w = lam⁻¹ * invAxisEnergy b₂ w :=
    (proportional_invAxisCoenergy_iff_invAxisEnergy hb₁ hb₂ hlam).mp hprop
  ext b
  rw [proportionalEnergy_apply]
  exact implicitEnergy_eq_axisEnergy_weightedLpNorm hb₁ hb₂ hp (inv_pos.mpr hlam) hprop_en b

/-- Exact Legendre--Fenchel conjugacy `(implicitEnergy b₁ b₂ p)^* = implicitCoenergy b₁ b₂ n` for
nonlinear principal B--H curves with proportional inverse axis coenergies
`invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w` (`lam > 0`) and conjugate exponents `1 < n`,
`p = n / (n - 1)`. -/
theorem fenchelConjugate_implicitEnergy_of_proportional {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n) (hp : p = n / (n - 1))
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w)
    (h : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun b ↦ (implicitEnergy b₁ b₂ p b : EReal)) h =
      (implicitCoenergy b₁ b₂ n h : EReal) := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp
  rw [implicitEnergy_eq_proportionalEnergy hb₁ hb₂ hlam hpq.symm.pos hprop,
    implicitCoenergy_eq_proportionalCoenergy hb₁ hb₂ hlam hpq.pos hprop]
  exact fenchelConjugate_proportionalEnergy hb₂ hlam hn hp h

/-- Exact Legendre--Fenchel conjugacy `(implicitCoenergy b₁ b₂ n)^* = implicitEnergy b₁ b₂ p` for
nonlinear principal B--H curves with proportional inverse axis coenergies
`invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w` (`lam > 0`) and conjugate exponents `1 < n`,
`p = n / (n - 1)`. -/
theorem fenchelConjugate_implicitCoenergy_of_proportional {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n) (hp : p = n / (n - 1))
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w)
    (b : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun h ↦ (implicitCoenergy b₁ b₂ n h : EReal)) b =
      (implicitEnergy b₁ b₂ p b : EReal) := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp
  rw [implicitCoenergy_eq_proportionalCoenergy hb₁ hb₂ hlam hpq.pos hprop,
    implicitEnergy_eq_proportionalEnergy hb₁ hb₂ hlam hpq.symm.pos hprop]
  exact fenchelConjugate_proportionalCoenergy hb₂ hlam hn hp b

/-- Equivalence of the nonlinear constitutive gradient laws `b = ∇_h w_*(h)` and `h = ∇_b w(b)` for
`implicitCoenergy b₁ b₂ n` and `implicitEnergy b₁ b₂ p` when `invAxisCoenergy b₁ w = lam *
invAxisCoenergy b₂ w` (`lam > 0`) and `1 < n`, `p = n / (n - 1)`. -/
theorem fluxFromCoenergy_iff_fieldFromEnergy_of_proportional {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n) (hp : p = n / (n - 1))
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w)
    {h b : EuclideanSpace ℝ (Fin 2)} :
    b = fluxFromCoenergy (implicitCoenergy b₁ b₂ n) h ↔
      h = fieldFromEnergy (implicitEnergy b₁ b₂ p) b := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp
  rw [implicitCoenergy_eq_proportionalCoenergy hb₁ hb₂ hlam hpq.pos hprop,
    implicitEnergy_eq_proportionalEnergy hb₁ hb₂ hlam hpq.symm.pos hprop]
  exact fluxFromCoenergy_eq_iff_fieldFromEnergy_eq hb₂ hlam hn hp

/-- In the nonlinear proportional regime (`1 < n`), the constitutive flux map
`fluxFromCoenergy (implicitCoenergy b₁ b₂ n)` is collinear with the coordinate axes and reproduces
both principal B--H curves `b₁` and `b₂`. -/
theorem isAxisCollinear_fluxFromCoenergy_of_proportional {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {lam n : ℝ} (hlam : 0 < lam) (hn : 1 < n)
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w) :
    IsAxisCollinear (fluxFromCoenergy (implicitCoenergy b₁ b₂ n)) b₁ b₂ := by
  have hb₁_eq : b₁ = fun s ↦ lam⁻¹ * b₂ (lam⁻¹ * s) :=
    funext ((proportional_invAxisCoenergy_iff_eq_rescale hb₁ hb₂ hlam).mp hprop)
  rw [implicitCoenergy_eq_proportionalCoenergy hb₁ hb₂ hlam (zero_lt_one.trans hn) hprop,
    show fluxFromCoenergy (proportionalCoenergy b₂ lam n) = proportionalDualFlux b₂ lam n from
      funext (fluxFromCoenergy_proportionalCoenergy hb₂ hlam hn),
    hb₁_eq]
  exact isAxisCollinear_proportionalDualFlux hb₂ hlam (zero_lt_one.trans hn)

/-- In the nonlinear proportional regime (`1 < p`), the constitutive field map
`fieldFromEnergy (implicitEnergy b₁ b₂ p)` is collinear with the coordinate axes and reproduces the
inverse principal curves `invBHCurve b₁` and `invBHCurve b₂`. -/
theorem isAxisCollinear_fieldFromEnergy_of_proportional {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p)
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w) :
    IsAxisCollinear (fieldFromEnergy (implicitEnergy b₁ b₂ p))
      (invBHCurve b₁) (invBHCurve b₂) := by
  have hprop_en : ∀ w > 0, invAxisCoenergy (invBHCurve b₁) w =
      lam⁻¹ * invAxisCoenergy (invBHCurve b₂) w := by
    simpa only [invAxisEnergy_def] using
      (proportional_invAxisCoenergy_iff_invAxisEnergy hb₁ hb₂ hlam).mp hprop
  have hinv_eq : invBHCurve b₁ = fun t ↦ lam * invBHCurve b₂ (lam * t) := by
    simpa only [inv_inv] using
      funext ((proportional_invAxisCoenergy_iff_eq_rescale hb₁.invBHCurve hb₂.invBHCurve
        (inv_pos.mpr hlam)).mp hprop_en)
  rw [implicitEnergy_eq_proportionalEnergy hb₁ hb₂ hlam (zero_lt_one.trans hp) hprop,
    show fieldFromEnergy (proportionalEnergy b₂ lam p) = proportionalDualField b₂ lam p from
      funext (fieldFromEnergy_proportionalEnergy hb₂ hlam hp),
    hinv_eq]
  exact isAxisCollinear_proportionalDualField hb₂ hlam (zero_lt_one.trans hp)

/-- Joint intended-domain witness on genuinely nonlinear, anisotropic saturating principal B--H
curves `b₁(s) = 2⁻¹ * saturatingBHCurve 1 1 (2⁻¹ * s)` and `b₂ = saturatingBHCurve 1 1` with
`n = 13 / 3` and conjugate exponent `p = 13 / 10`, verifying non-constant differential
permeability (`deriv b₂ 0 ≠ deriv b₂ 1`), genuine anisotropy (`b₁ 1 ≠ b₂ 1`), global convexity of
both `implicitCoenergy` and `implicitEnergy`, mutual Legendre--Fenchel conjugacy, and equivalence
of the constitutive gradient laws `b = ∇_h w_*(h) ↔ h = ∇_b w(b)`. -/
theorem saturating_anisotropic_duality_witness :
    IsPrincipalBHCurve (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) ∧
      IsPrincipalBHCurve (saturatingBHCurve 1 1) ∧
      deriv (saturatingBHCurve 1 1) 0 ≠ deriv (saturatingBHCurve 1 1) 1 ∧
      (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * 1) ≠ saturatingBHCurve 1 1 1 ∧
      (∀ w > 0,
        invAxisCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) w =
          2 * invAxisCoenergy (saturatingBHCurve 1 1) w) ∧
      (∀ w > 0,
        invAxisEnergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) w =
          (2 : ℝ)⁻¹ * invAxisEnergy (saturatingBHCurve 1 1) w) ∧
      ConvexOn ℝ Set.univ
        (implicitCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
          (saturatingBHCurve 1 1) (13 / 3)) ∧
      ConvexOn ℝ Set.univ
        (implicitEnergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
          (saturatingBHCurve 1 1) (13 / 10)) ∧
      (∀ h : EuclideanSpace ℝ (Fin 2),
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun b ↦
            (implicitEnergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
              (saturatingBHCurve 1 1) (13 / 10) b : EReal)) h =
          (implicitCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
            (saturatingBHCurve 1 1) (13 / 3) h : EReal)) ∧
      (∀ b : EuclideanSpace ℝ (Fin 2),
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun h ↦
            (implicitCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
              (saturatingBHCurve 1 1) (13 / 3) h : EReal)) b =
          (implicitEnergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
            (saturatingBHCurve 1 1) (13 / 10) b : EReal)) ∧
      (∀ h b : EuclideanSpace ℝ (Fin 2),
        b = fluxFromCoenergy
            (implicitCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
              (saturatingBHCurve 1 1) (13 / 3)) h ↔
          h = fieldFromEnergy
            (implicitEnergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
              (saturatingBHCurve 1 1) (13 / 10)) b) := by
  have hb₂ : IsPrincipalBHCurve (saturatingBHCurve 1 1) :=
    isPrincipalBHCurve_saturatingBHCurve zero_lt_one zero_le_one
  have hb₁ : IsPrincipalBHCurve (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) :=
    hb₂.rescale zero_lt_two
  have hderiv_sat (s : ℝ) :
      deriv (saturatingBHCurve 1 1) s = 1 + 1 / (1 + s ^ 2) := by
    have hd : HasDerivAt (fun y : ℝ ↦ 1 * y + 1 * Real.arctan y)
        (1 * 1 + 1 * (1 / (1 + s ^ 2))) s :=
      ((hasDerivAt_id s).const_mul (1 : ℝ)).fun_add ((Real.hasDerivAt_arctan s).const_mul (1 : ℝ))
    rw [show saturatingBHCurve 1 1 = fun y : ℝ ↦ 1 * y + 1 * Real.arctan y from
      funext (saturatingBHCurve_def 1 1), hd.deriv]
    ring
  have hnonlin : deriv (saturatingBHCurve 1 1) 0 ≠ deriv (saturatingBHCurve 1 1) 1 := by
    rw [hderiv_sat 0, hderiv_sat 1]
    norm_num
  have haniso : (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * 1) ≠ saturatingBHCurve 1 1 1 := by
    rw [saturatingBHCurve_apply, saturatingBHCurve_apply]
    have hpos : 0 < Real.arctan ((2 : ℝ)⁻¹ * 1) := Real.arctan_pos.2 (by norm_num)
    have hlt : Real.arctan ((2 : ℝ)⁻¹ * 1) < Real.arctan 1 :=
      Real.arctan_strictMono (by norm_num)
    linarith
  have hprop : ∀ w > 0,
      invAxisCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) w =
        2 * invAxisCoenergy (saturatingBHCurve 1 1) w :=
    fun w _ ↦ invAxisCoenergy_rescale hb₂ zero_lt_two w
  have hprop_en : ∀ w > 0,
      invAxisEnergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) w =
        (2 : ℝ)⁻¹ * invAxisEnergy (saturatingBHCurve 1 1) w :=
    (proportional_invAxisCoenergy_iff_invAxisEnergy hb₁ hb₂ zero_lt_two).mp hprop
  have hn1 : (1 : ℝ) < 13 / 3 := by norm_num
  have hp_eq : (13 / 10 : ℝ) = (13 / 3) / (13 / 3 - 1) := by norm_num
  exact ⟨hb₁, hb₂, hnonlin, haniso, hprop, hprop_en,
    convexOn_implicitCoenergy_of_proportional hb₁ hb₂ hn1.le zero_lt_two hprop,
    convexOn_implicitEnergy_of_proportional hb₁ hb₂ (by norm_num) (by norm_num) hprop_en,
    fenchelConjugate_implicitEnergy_of_proportional hb₁ hb₂ zero_lt_two hn1 hp_eq hprop,
    fenchelConjugate_implicitCoenergy_of_proportional hb₁ hb₂ zero_lt_two hn1 hp_eq hprop,
    fun h b ↦
      fluxFromCoenergy_iff_fieldFromEnergy_of_proportional hb₁ hb₂ zero_lt_two hn1 hp_eq hprop⟩

end NonlinearProportionalDuality

/-! ### 5. Differentiability and Principal-Axis Singularities of `implicitEnergy` -/

section EnergyRegularityAndAxisSingularity

private lemma implicitEnergy_fun_eq (b₁ b₂ : ℝ → ℝ) (p : ℝ) :
    implicitEnergy b₁ b₂ p = implicitCoenergy (invBHCurve b₁) (invBHCurve b₂) p :=
  funext (implicitEnergy_eq_implicitCoenergy_invBHCurve b₁ b₂ p)

private lemma fieldFromEnergy_eq_fluxFromCoenergy (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fieldFromEnergy w = fluxFromCoenergy w := by
  ext b i
  rw [fieldFromEnergy_apply, fluxFromCoenergy_apply]

private lemma reluctivityMatrix_eq_permeabilityMatrix (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) :
    reluctivityMatrix w b = permeabilityMatrix w b := by
  rw [reluctivityMatrix_def, permeabilityMatrix_def, reluctivityOp_def, permeabilityOp_def,
    fieldFromEnergy_eq_fluxFromCoenergy]

/-- For principal B--H curves `b₁, b₂` and constant exponent `1 < p`, `implicitEnergy b₁ b₂ p`
is continuously differentiable (`C¹`) on `ℝ²`. -/
theorem contDiff_one_implicitEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (implicitEnergy b₁ b₂ p) := by
  rw [implicitEnergy_fun_eq]
  exact contDiff_one_implicitCoenergy hb₁.invBHCurve hb₂.invBHCurve hp

/-- For principal B--H curves `b₁, b₂` and constant exponent `1 < p`, the induced field law
`fieldFromEnergy (implicitEnergy b₁ b₂ p)` reproduces the inverse principal-axis H--B curves
`invBHCurve b₁` and `invBHCurve b₂` along the coordinate axes. -/
theorem isAxisCollinear_fieldFromEnergy_implicitEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 1 < p) :
    IsAxisCollinear (fieldFromEnergy (implicitEnergy b₁ b₂ p))
      (invBHCurve b₁) (invBHCurve b₂) := by
  rw [fieldFromEnergy_eq_fluxFromCoenergy, implicitEnergy_fun_eq]
  exact isAxisCollinear_fluxFromCoenergy_implicitCoenergy hb₁.invBHCurve hb₂.invBHCurve hp

/-- At the boundary exponent `p = 1`, `implicitEnergy b₁ b₂ 1` is not differentiable at the
principal-axis point `planarVec 1 0` for any principal B--H curves `b₁, b₂`. -/
theorem not_differentiableAt_implicitEnergy_one {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) :
    ¬ DifferentiableAt ℝ (implicitEnergy b₁ b₂ 1) (planarVec 1 0) := by
  rw [implicitEnergy_fun_eq]
  exact not_differentiableAt_implicitCoenergy_one hb₁.invBHCurve hb₂.invBHCurve

/-- At `p = 1`, `implicitEnergy b₁ b₂ 1` is not `C¹` on `ℝ²` for any principal B--H curves
`b₁, b₂`. -/
theorem not_contDiff_one_implicitEnergy_one {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) :
    ¬ ContDiff ℝ 1 (implicitEnergy b₁ b₂ 1) := by
  rw [implicitEnergy_fun_eq]
  exact not_contDiff_one_implicitCoenergy_one hb₁.invBHCurve hb₂.invBHCurve

/-- For principal B--H curves `b₁, b₂`, constant exponent `2 ≤ p`, and any nonzero flux `b ≠ 0`,
`implicitEnergy b₁ b₂ p` is twice continuously differentiable (`C²`) at `b`. -/
theorem contDiffAt_two_implicitEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 2 ≤ p)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) :
    ContDiffAt ℝ 2 (implicitEnergy b₁ b₂ p) b := by
  rw [implicitEnergy_fun_eq]
  exact contDiffAt_two_implicitCoenergy hb₁.invBHCurve hb₂.invBHCurve hp hb

/-- For principal B--H curves `b₁, b₂` and constant exponent `2 ≤ p`, `implicitEnergy b₁ b₂ p`
is twice continuously differentiable (`C²`) on `ℝ² \ {0}`. -/
theorem contDiffOn_two_implicitEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 2 ≤ p) :
    ContDiffOn ℝ 2 (implicitEnergy b₁ b₂ p) {0}ᶜ := by
  rw [implicitEnergy_fun_eq]
  exact contDiffOn_two_implicitCoenergy hb₁.invBHCurve hb₂.invBHCurve hp

/-- Off both principal axes (`b 0 ≠ 0` and `b 1 ≠ 0`), `implicitEnergy b₁ b₂ p` is smooth (`C^∞`)
for every positive exponent `0 < p`. -/
theorem contDiffAt_top_implicitEnergy_of_axes_ne_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {p : ℝ} (hp : 0 < p)
    {b : EuclideanSpace ℝ (Fin 2)} (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0) :
    ContDiffAt ℝ ∞ (implicitEnergy b₁ b₂ p) b := by
  rw [implicitEnergy_fun_eq]
  exact contDiffAt_top_implicitCoenergy_of_axes_ne_zero hb₁.invBHCurve hb₂.invBHCurve hp hb0 hb1

/-- In the physically relevant energy exponent regime `1 < p < 2`, for any nonzero first-axis
induction `t₁ ≠ 0`, the transverse differential reluctivity entry
`reluctivityMatrix (implicitEnergy b₁ b₂ p) (planarVec t₁ t₂) 1 1` diverges to `+∞` as `t₂ → 0`
(`t₂ ≠ 0`), exhibiting a second-derivative singularity at the principal axis. -/
theorem tendsto_reluctivityMatrix_one_one_nhdsNE_axis {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {t₁ : ℝ} (ht₁ : t₁ ≠ 0) :
    Tendsto (fun t₂ : ℝ ↦
        reluctivityMatrix (implicitEnergy b₁ b₂ p) (planarVec t₁ t₂) 1 1)
      (nhdsWithin 0 {0}ᶜ) atTop := by
  refine (tendsto_permeabilityMatrix_one_one_nhdsNE_axis
    hb₁.invBHCurve hb₂.invBHCurve hp1 hp2 ht₁).congr fun t₂ ↦ ?_
  rw [reluctivityMatrix_eq_permeabilityMatrix, implicitEnergy_fun_eq]

/-- In the physically relevant energy exponent regime `1 < p < 2`, for any nonzero second-axis
induction `t₂ ≠ 0`, the longitudinal differential reluctivity entry
`reluctivityMatrix (implicitEnergy b₁ b₂ p) (planarVec t₁ t₂) 0 0` diverges to `+∞` as `t₁ → 0`
(`t₁ ≠ 0`), exhibiting a second-derivative singularity at the principal axis. -/
theorem tendsto_reluctivityMatrix_zero_zero_nhdsNE_axis {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {t₂ : ℝ} (ht₂ : t₂ ≠ 0) :
    Tendsto (fun t₁ : ℝ ↦
        reluctivityMatrix (implicitEnergy b₁ b₂ p) (planarVec t₁ t₂) 0 0)
      (nhdsWithin 0 {0}ᶜ) atTop := by
  refine (tendsto_permeabilityMatrix_zero_zero_nhdsNE_axis
    hb₁.invBHCurve hb₂.invBHCurve hp1 hp2 ht₂).congr fun t₁ ↦ ?_
  rw [reluctivityMatrix_eq_permeabilityMatrix, implicitEnergy_fun_eq]

end EnergyRegularityAndAxisSingularity

end MagneticAnisotropy

end Papers.arxiv_2311_02380
