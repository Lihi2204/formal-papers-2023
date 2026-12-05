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
public import Papers.arxiv_2305_08520.ContinuumModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Landau Fixed-Domain Transformation, Total Mass Evolution, and Analytical Witnesses

This module formalizes the Landau fixed-domain coordinate transformation onto $(0, T) \times (0,
1)$,
the moving-boundary total diffusant mass balance laws, and smooth analytical non-vacuity
witnesses (both exponential traveling fronts for the Robin Stefan-kinetic system and error-function
similarity profiles for the Dirichlet Stefan-kinetic system) for Surendra Nepal, Magnus Ögren,
Yosief Wondmagegne, and Adrian Muntean, *Random walks and moving boundaries: Estimating the
penetration of diffusants into dense rubbers* (`arXiv:2305.08520v1`).

## Main declarations

- **Landau fixed-domain transformation and predicates**:
  `Papers.arxiv_2305_08520.landauProfile`,
  `Papers.arxiv_2305_08520.fromLandauProfile`,
  `Papers.arxiv_2305_08520.fromLandauProfile_landauProfile`,
  `Papers.arxiv_2305_08520.landauProfile_fromLandauProfile`,
  `Papers.arxiv_2305_08520.IsFixedDomainStefanSolution`,
  `Papers.arxiv_2305_08520.IsFixedDomainDirichletStefanSolution`,
  `Papers.arxiv_2305_08520.differentiableAt_uncurry_iff_landauProfile`,
  `Papers.arxiv_2305_08520.isDimensionlessStefanSolution_iff_isFixedDomainStefanSolution`,
  `Papers.arxiv_2305_08520.isDimensionlessStefanSolution_and_differentiable_iff_fixedDomain`,
  `Papers.arxiv_2305_08520.isFixedDomainStefanSolution_iff_isDimensionlessStefanSolution`,
  `Papers.arxiv_2305_08520.isDirichletStefanSolution_iff_isFixedDomainDirichletStefanSolution`,
  and
  `Papers.arxiv_2305_08520.isFixedDomainDirichletStefanSolution_iff_isDirichletStefanSolution`.
- **Total diffusant mass evolution**:
  `Papers.arxiv_2305_08520.totalMass`,
  `Papers.arxiv_2305_08520.hasDerivAt_totalMass_of_heat_stefan`,
  `Papers.arxiv_2305_08520.hasDerivAt_totalMass_of_isDirichletStefanSolution`,
  `Papers.arxiv_2305_08520.hasDerivAt_totalMass_flux_of_isDimensionlessStefanSolution`, and
  `Papers.arxiv_2305_08520.hasDerivAt_totalMass_of_isDimensionlessStefanSolution`.
- **Smooth analytical non-vacuity witnesses**:
  `Papers.arxiv_2305_08520.travelingFrontBoundary`,
  `Papers.arxiv_2305_08520.travelingFrontConc`,
  `Papers.arxiv_2305_08520.differentiable_uncurry_travelingFrontConc`,
  `Papers.arxiv_2305_08520.isDimensionlessStefanSolution_travelingFront`,
  `Papers.arxiv_2305_08520.hasDerivAt_totalMass_travelingFront`,
  `Papers.arxiv_2305_08520.travelingFront_joint_witness`,
  `Papers.arxiv_2305_08520.isDimensionalStefanSolution_recover_travelingFront`,
  `Papers.arxiv_2305_08520.dirichletSimilarityBoundary`,
  `Papers.arxiv_2305_08520.dirichletSimilarityConc`,
  `Papers.arxiv_2305_08520.isDirichletStefanSolution_similarity`, and
  `Papers.arxiv_2305_08520.dirichletStefan_joint_witness`.

## Source correspondence

- `Random_walk_method.tex` (`arXiv:2305.08520v1`):
  - Section 4 (`\label{simulation}`, line 425): `landauProfile`, `fromLandauProfile`,
    `IsFixedDomainStefanSolution`, `isDimensionlessStefanSolution_iff_isFixedDomainStefanSolution`,
    and `isFixedDomainStefanSolution_iff_isDimensionlessStefanSolution`.
  - Section 4 (`\label{simulation}`, line 425) and Section 4.1 (`\label{nonhomdirichlet}`,
    lines 428–431): `IsFixedDomainDirichletStefanSolution`,
    `isDirichletStefanSolution_iff_isFixedDomainDirichletStefanSolution`, and
    `isFixedDomainDirichletStefanSolution_iff_isDirichletStefanSolution`.
  - Section 4.1 (`\label{nonhomdirichlet}`, lines 454–457, Eq. (26)): `totalMass`,
    `hasDerivAt_totalMass_of_heat_stefan`, `hasDerivAt_totalMass_of_isDirichletStefanSolution`,
    `hasDerivAt_totalMass_flux_of_isDimensionlessStefanSolution`, and
    `hasDerivAt_totalMass_of_isDimensionlessStefanSolution`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_08520

section LocalScalingHelpers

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

end LocalScalingHelpers

/-! ### Landau fixed-domain transformation on `(0, T) × (0, 1)` -/

section LandauFixedDomainTransformation

/-- Landau fixed-domain profile $w(\tau, y) = u(\tau, y\,h(\tau))$ pulling $[0, h(\tau)]$ back to
$[0, 1]$. -/
@[expose] def landauProfile (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ y : ℝ) : ℝ := u τ (y * h τ)

theorem landauProfile_def (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ y : ℝ) :
    landauProfile u h τ y = u τ (y * h τ) := rfl

@[simp, grind =] theorem landauProfile_apply (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ y : ℝ) :
    landauProfile u h τ y = u τ (y * h τ) := rfl

/-- Inverse Landau profile $u(\tau, z) = w(\tau, z / h(\tau))$ pushing $[0, 1]$ forward to
$[0, h(\tau)]$. -/
@[expose] noncomputable def fromLandauProfile (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ z : ℝ) : ℝ :=
  w τ (z / h τ)

theorem fromLandauProfile_def (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ z : ℝ) :
    fromLandauProfile w h τ z = w τ (z / h τ) := rfl

@[simp, grind =] theorem fromLandauProfile_apply (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ z : ℝ) :
    fromLandauProfile w h τ z = w τ (z / h τ) := rfl

/-- Left inverse identity for `fromLandauProfile` and `landauProfile` when $h(\tau) \ne 0$. -/
theorem fromLandauProfile_landauProfile {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {τ : ℝ} (hh : h τ ≠ 0)
    (z : ℝ) : fromLandauProfile (landauProfile u h) h τ z = u τ z := by
  simp [fromLandauProfile_apply, landauProfile_apply, div_mul_cancel₀ z hh]

/-- Right inverse identity for `landauProfile` and `fromLandauProfile` when $h(\tau) \ne 0$. -/
theorem landauProfile_fromLandauProfile {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {τ : ℝ} (hh : h τ ≠ 0)
    (y : ℝ) : landauProfile (fromLandauProfile w h) h τ y = w τ y := by
  simp [landauProfile_apply, fromLandauProfile_apply, mul_div_cancel_right₀ y hh]

/-- Classical solution predicate for the Landau fixed-domain Stefan-kinetic system on
$(0, T) \times (0, 1)$ with left Robin inflow condition
$-\partial_y w(\tau, 0) / h(\tau) = \mathrm{Bi}\,(b(\tau) / m_{\mathrm{ref}} - H w(\tau, 0))$. -/
@[expose] def IsFixedDomainStefanSolution (Bi A₀ H mref T h₀ L : ℝ) (b σ u₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun s ↦ w s y) τ ∧
    DifferentiableAt ℝ (w τ) y ∧ DifferentiableAt ℝ (deriv (w τ)) y ∧
    deriv (fun s ↦ w s y) τ - (y * deriv h τ / h τ) * deriv (w τ) y -
      (1 / h τ ^ 2) * deriv (deriv (w τ)) y = 0) ∧
  (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧ DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 0 ∧
    DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 1) ∧
  (∀ τ ∈ Set.Ioo 0 T, -derivWithin (w τ) (Set.Icc 0 1) 0 / h τ = Bi * (b τ / mref - H * w τ 0)) ∧
  (∀ τ ∈ Set.Ioo 0 T, -derivWithin (w τ) (Set.Icc 0 1) 1 / h τ = deriv h τ * w τ 1) ∧
  (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (w τ 1 - σ (h τ) / mref)) ∧
  (∀ y ∈ Set.Icc 0 1, w 0 y = u₀ (y * h 0)) ∧ h 0 = h₀ ∧ 0 < h₀ ∧
  (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)

theorem isFixedDomainStefanSolution_def (Bi A₀ H mref T h₀ L : ℝ) (b σ u₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : IsFixedDomainStefanSolution Bi A₀ H mref T h₀ L b σ u₀ w h =
      ((∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun s ↦ w s y) τ ∧
        DifferentiableAt ℝ (w τ) y ∧ DifferentiableAt ℝ (deriv (w τ)) y ∧
        deriv (fun s ↦ w s y) τ - (y * deriv h τ / h τ) * deriv (w τ) y -
          (1 / h τ ^ 2) * deriv (deriv (w τ)) y = 0) ∧
      (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
        DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 0 ∧
        DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 1) ∧
      (∀ τ ∈ Set.Ioo 0 T,
        -derivWithin (w τ) (Set.Icc 0 1) 0 / h τ = Bi * (b τ / mref - H * w τ 0)) ∧
      (∀ τ ∈ Set.Ioo 0 T, -derivWithin (w τ) (Set.Icc 0 1) 1 / h τ = deriv h τ * w τ 1) ∧
      (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (w τ 1 - σ (h τ) / mref)) ∧
      (∀ y ∈ Set.Icc 0 1, w 0 y = u₀ (y * h 0)) ∧ h 0 = h₀ ∧ 0 < h₀ ∧
      (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)) := rfl

@[simp, grind =] theorem isFixedDomainStefanSolution_iff {Bi A₀ H mref T h₀ L : ℝ} {b σ u₀ : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ} : IsFixedDomainStefanSolution Bi A₀ H mref T h₀ L b σ u₀ w h ↔
      (∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun s ↦ w s y) τ ∧
        DifferentiableAt ℝ (w τ) y ∧ DifferentiableAt ℝ (deriv (w τ)) y ∧
        deriv (fun s ↦ w s y) τ - (y * deriv h τ / h τ) * deriv (w τ) y -
          (1 / h τ ^ 2) * deriv (deriv (w τ)) y = 0) ∧
      (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
        DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 0 ∧
        DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 1) ∧
      (∀ τ ∈ Set.Ioo 0 T,
        -derivWithin (w τ) (Set.Icc 0 1) 0 / h τ = Bi * (b τ / mref - H * w τ 0)) ∧
      (∀ τ ∈ Set.Ioo 0 T, -derivWithin (w τ) (Set.Icc 0 1) 1 / h τ = deriv h τ * w τ 1) ∧
      (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (w τ 1 - σ (h τ) / mref)) ∧
      (∀ y ∈ Set.Icc 0 1, w 0 y = u₀ (y * h 0)) ∧ h 0 = h₀ ∧ 0 < h₀ ∧
      (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L) := Iff.rfl

/-- Classical solution predicate for the Landau fixed-domain Stefan-kinetic system on
$(0, T) \times (0, 1)$ with left Dirichlet condition $w(\tau, 0) = u_D$. -/
@[expose] def IsFixedDomainDirichletStefanSolution (uD A₀ mref T h₀ L : ℝ) (σ u₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun s ↦ w s y) τ ∧
    DifferentiableAt ℝ (w τ) y ∧ DifferentiableAt ℝ (deriv (w τ)) y ∧
    deriv (fun s ↦ w s y) τ - (y * deriv h τ / h τ) * deriv (w τ) y -
      (1 / h τ ^ 2) * deriv (deriv (w τ)) y = 0) ∧
  (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧ DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 0 ∧
    DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 1) ∧
  (∀ τ ∈ Set.Ioo 0 T, w τ 0 = uD) ∧
  (∀ τ ∈ Set.Ioo 0 T, -derivWithin (w τ) (Set.Icc 0 1) 1 / h τ = deriv h τ * w τ 1) ∧
  (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (w τ 1 - σ (h τ) / mref)) ∧
  (∀ y ∈ Set.Icc 0 1, w 0 y = u₀ (y * h 0)) ∧ h 0 = h₀ ∧ 0 < h₀ ∧
  (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)

theorem isFixedDomainDirichletStefanSolution_def (uD A₀ mref T h₀ L : ℝ) (σ u₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    IsFixedDomainDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ w h =
      ((∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun s ↦ w s y) τ ∧
        DifferentiableAt ℝ (w τ) y ∧ DifferentiableAt ℝ (deriv (w τ)) y ∧
        deriv (fun s ↦ w s y) τ - (y * deriv h τ / h τ) * deriv (w τ) y -
          (1 / h τ ^ 2) * deriv (deriv (w τ)) y = 0) ∧
      (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
        DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 0 ∧
        DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 1) ∧
      (∀ τ ∈ Set.Ioo 0 T, w τ 0 = uD) ∧
      (∀ τ ∈ Set.Ioo 0 T, -derivWithin (w τ) (Set.Icc 0 1) 1 / h τ = deriv h τ * w τ 1) ∧
      (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (w τ 1 - σ (h τ) / mref)) ∧
      (∀ y ∈ Set.Icc 0 1, w 0 y = u₀ (y * h 0)) ∧ h 0 = h₀ ∧ 0 < h₀ ∧
      (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)) := rfl

@[simp, grind =] theorem isFixedDomainDirichletStefanSolution_iff {uD A₀ mref T h₀ L : ℝ}
    {σ u₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ} :
    IsFixedDomainDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ w h ↔
      (∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun s ↦ w s y) τ ∧
        DifferentiableAt ℝ (w τ) y ∧ DifferentiableAt ℝ (deriv (w τ)) y ∧
        deriv (fun s ↦ w s y) τ - (y * deriv h τ / h τ) * deriv (w τ) y -
          (1 / h τ ^ 2) * deriv (deriv (w τ)) y = 0) ∧
      (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧
        DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 0 ∧
        DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 1) ∧
      (∀ τ ∈ Set.Ioo 0 T, w τ 0 = uD) ∧
      (∀ τ ∈ Set.Ioo 0 T, -derivWithin (w τ) (Set.Icc 0 1) 1 / h τ = deriv h τ * w τ 1) ∧
      (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (w τ 1 - σ (h τ) / mref)) ∧
      (∀ y ∈ Set.Icc 0 1, w 0 y = u₀ (y * h 0)) ∧ h 0 = h₀ ∧ 0 < h₀ ∧
      (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L) := Iff.rfl

private lemma differentiableWithinAt_landauProfile_Icc {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {τ y : ℝ}
    (hh : 0 < h τ) :
    DifferentiableWithinAt ℝ (landauProfile u h τ) (Set.Icc 0 1) y ↔
      DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (y * h τ) := by
  have hs : landauProfile u h τ = fun r ↦ u τ (r * h τ) / 1 := by ext r; simp
  have hi : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (h τ / h τ) := by rw [div_self hh.ne']
  rw [hs, hi]; exact differentiableWithinAt_Icc_comp_mul_div hh one_ne_zero

private lemma derivWithin_landauProfile_Icc {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {τ y : ℝ}
    (hh : 0 < h τ) (hy : y ∈ Set.Icc 0 1)
    (hu : DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (y * h τ)) :
    derivWithin (landauProfile u h τ) (Set.Icc 0 1) y =
      h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (y * h τ) := by
  have hs : landauProfile u h τ = fun r ↦ u τ (r * h τ) / 1 := by ext r; simp
  have hi : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (h τ / h τ) := by rw [div_self hh.ne']
  rw [hs, hi]; simpa using derivWithin_Icc_comp_mul_div (k := 1) hh hh (hi ▸ hy) hu

private lemma hasDerivAt_landauProfile_time {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {τ y : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (τ, y * h τ)) (hh : DifferentiableAt ℝ h τ) :
    HasDerivAt (fun s ↦ landauProfile u h s y)
      (deriv (fun s ↦ u s (y * h τ)) τ + (y * deriv h τ) * deriv (u τ) (y * h τ)) τ := by
  have hswap_fn : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.2, q.1)) (y * h τ, τ) :=
    differentiableAt_snd.prodMk differentiableAt_fst
  have hswap : DifferentiableAt ℝ (Function.uncurry fun z s ↦ u s z) (y * h τ, τ) :=
    (hu.comp (y * h τ, τ) hswap_fn).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact hasDerivAt_comp_moving_interface_deriv (w := fun z s ↦ u s z)
    (s := fun s ↦ y * h s) hswap (hh.hasDerivAt.const_mul y)

private lemma differentiableAt_uncurry_fromLandauProfile {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {p : ℝ × ℝ} (hh_pos : 0 < h p.1) (hh_diff : DifferentiableAt ℝ h p.1)
    (hw : DifferentiableAt ℝ (Function.uncurry w) (p.1, p.2 / h p.1)) :
    DifferentiableAt ℝ (Function.uncurry (fromLandauProfile w h)) p := by
  have h1 : DifferentiableAt ℝ (Prod.fst : ℝ × ℝ → ℝ) p := differentiableAt_fst
  have hinv : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (h q.1)⁻¹) p :=
    (differentiableAt_inv hh_pos.ne').comp p (hh_diff.comp p h1)
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 / h q.1) p :=
    ((differentiableAt_snd (p := p)).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (div_eq_mul_inv q.2 (h q.1)).symm)
  exact (hw.comp p (h1.prodMk h2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma differentiableAt_uncurry_fromLandauProfile_on {T h₀ : ℝ} {w : ℝ → ℝ → ℝ}
    {h : ℝ → ℝ} (hh0_pos : 0 < h₀) (hh_gt : ∀ τ ∈ Set.Ioo 0 T, h₀ < h τ)
    (hh_diff : ∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ)
    (hw_diff : ∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1,
      DifferentiableAt ℝ (Function.uncurry w) (τ, y)) :
    ∀ p ∈ noncylindricalDomain h T,
      DifferentiableAt ℝ (Function.uncurry (fromLandauProfile w h)) p := fun p ⟨hp1, hp2⟩ ↦
  let hh_p := hh0_pos.trans (hh_gt p.1 hp1)
  differentiableAt_uncurry_fromLandauProfile hh_p (hh_diff p.1 hp1)
    (hw_diff p.1 hp1 _ ⟨div_pos hp2.1 hh_p, (div_lt_one hh_p).mpr hp2.2⟩)

/-- Equivalence of joint interior Fréchet differentiability between $u$ on $Q_h(T)$ and its Landau
profile $w(\tau, y) = u(\tau, y\,h(\tau))$ on $(0, T) \times (0, 1)$ when $h > 0$ is
differentiable on $(0, T)$. -/
theorem differentiableAt_uncurry_iff_landauProfile {T : ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hh_pos : ∀ τ ∈ Set.Ioo 0 T, 0 < h τ) (hh_diff : ∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ) :
    (∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p) ↔
      (∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1,
        DifferentiableAt ℝ (Function.uncurry (landauProfile u h)) (τ, y)) := by
  constructor
  · intro hu τ hτ y hy
    have hp : (τ, y * h τ) ∈ noncylindricalDomain h T :=
      ⟨hτ, mul_pos hy.1 (hh_pos τ hτ), by simpa using mul_lt_mul_of_pos_right hy.2 (hh_pos τ hτ)⟩
    have h1 : DifferentiableAt ℝ (Prod.fst : ℝ × ℝ → ℝ) (τ, y) := differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 * h q.1) (τ, y) :=
      (differentiableAt_snd (p := (τ, y))).mul ((hh_diff τ hτ).comp (τ, y) h1)
    exact ((hu _ hp).comp (τ, y) (h1.prodMk h2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  · intro hw p ⟨hp1, hp2⟩
    have hh_p : 0 < h p.1 := hh_pos p.1 hp1
    refine (differentiableAt_uncurry_fromLandauProfile hh_p (hh_diff p.1 hp1)
      (hw p.1 hp1 _ ⟨div_pos hp2.1 hh_p, (div_lt_one hh_p).mpr hp2.2⟩)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp1, trivial⟩] with q ⟨hq1, _⟩
    exact (fromLandauProfile_landauProfile (hh_pos q.1 hq1).ne' q.2).symm

private def movingStefanCore (A₀ mref T h₀ L : ℝ) (σ u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 ∧
    DifferentiableAt ℝ (u p.1) p.2 ∧ DifferentiableAt ℝ (deriv (u p.1)) p.2 ∧
    deriv (fun τ ↦ u τ p.2) p.1 - deriv (deriv (u p.1)) p.2 = 0) ∧
  (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧ DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) 0 ∧
    DifferentiableWithinAt ℝ (u τ) (Set.Icc 0 (h τ)) (h τ)) ∧
  (∀ τ ∈ Set.Ioo 0 T, -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
  (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (u τ (h τ) - σ (h τ) / mref)) ∧
  (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧ h 0 = h₀ ∧ 0 < h₀ ∧ (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧
    h τ < L)

private def fixedStefanCore (A₀ mref T h₀ L : ℝ) (σ u₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1, DifferentiableAt ℝ (fun s ↦ w s y) τ ∧
    DifferentiableAt ℝ (w τ) y ∧ DifferentiableAt ℝ (deriv (w τ)) y ∧
    deriv (fun s ↦ w s y) τ - (y * deriv h τ / h τ) * deriv (w τ) y -
      (1 / h τ ^ 2) * deriv (deriv (w τ)) y = 0) ∧
  (∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ h τ ∧ DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 0 ∧
    DifferentiableWithinAt ℝ (w τ) (Set.Icc 0 1) 1) ∧
  (∀ τ ∈ Set.Ioo 0 T, -derivWithin (w τ) (Set.Icc 0 1) 1 / h τ = deriv h τ * w τ 1) ∧
  (∀ τ ∈ Set.Ioo 0 T, deriv h τ = A₀ * (w τ 1 - σ (h τ) / mref)) ∧
  (∀ y ∈ Set.Icc 0 1, w 0 y = u₀ (y * h 0)) ∧ h 0 = h₀ ∧ 0 < h₀ ∧
  (∀ τ ∈ Set.Ioo 0 T, h₀ < h τ ∧ h τ < L)

private lemma movingStefanCore_iff_fixedStefanCore {A₀ mref T h₀ L : ℝ} {σ u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hu_diff : ∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p) :
    movingStefanCore A₀ mref T h₀ L σ u₀ u h ↔
      fixedStefanCore A₀ mref T h₀ L σ u₀ (landauProfile u h) h := by
  set w := landauProfile u h
  constructor
  · rintro ⟨hpde, hreg, hstef, hkin, hinit, hh0, hh0_pos, hh_bounds⟩
    refine ⟨?_, ?_, ?_, fun τ hτ ↦ by simpa [w] using hkin τ hτ, ?_, hh0, hh0_pos, hh_bounds⟩
    · intro τ hτ y hy
      have hh_pos : 0 < h τ := hh0_pos.trans (hh_bounds τ hτ).1
      have hp : (τ, y * h τ) ∈ noncylindricalDomain h T :=
        ⟨hτ, mul_pos hy.1 hh_pos, by simpa using mul_lt_mul_of_pos_right hy.2 hh_pos⟩
      obtain ⟨_, hux, huxx, hupde⟩ := hpde _ hp
      have hwt := hasDerivAt_landauProfile_time (hu_diff _ hp) (hreg τ hτ).1
      have hws : w τ = fun r ↦ u τ (r * h τ) / 1 := by ext r; simp [w]
      refine ⟨hwt.differentiableAt,
        by rw [hws, differentiableAt_comp_mul_div hh_pos.ne' one_ne_zero]; exact hux,
        by rw [hws, differentiableAt_deriv_comp_mul_div hh_pos.ne' one_ne_zero]; exact huxx, ?_⟩
      rw [hwt.deriv, hws, deriv_comp_mul_div (u τ) y hh_pos.ne' one_ne_zero,
        deriv2_comp_mul_div (u τ) y hh_pos.ne' one_ne_zero, div_one, div_one, sub_eq_zero.mp hupde]
      field_simp [hh_pos.ne']; ring
    · intro τ hτ
      obtain ⟨hdh, hu0, huh⟩ := hreg τ hτ
      have hh_pos : 0 < h τ := hh0_pos.trans (hh_bounds τ hτ).1
      exact ⟨hdh, (differentiableWithinAt_landauProfile_Icc hh_pos).mpr (by simpa using hu0),
        (differentiableWithinAt_landauProfile_Icc hh_pos).mpr (by simpa using huh)⟩
    · intro τ hτ
      have hh_pos : 0 < h τ := hh0_pos.trans (hh_bounds τ hτ).1
      rw [derivWithin_landauProfile_Icc hh_pos ⟨zero_le_one, le_rfl⟩
        (by simpa using (hreg τ hτ).2.2), one_mul, show w τ 1 = u τ (h τ) by simp [w]]
      field_simp [hh_pos.ne']; linarith [hstef τ hτ]
    · intro y hy
      have hh0_pos' : 0 < h 0 := by rwa [hh0]
      exact hinit (y * h 0)
        ⟨mul_nonneg hy.1 hh0_pos'.le, by simpa using mul_le_mul_of_nonneg_right hy.2 hh0_pos'.le⟩
  · rintro ⟨hpde, hreg, hstef, hkin, hinit, hh0, hh0_pos, hh_bounds⟩
    refine ⟨?_, ?_, ?_, fun τ hτ ↦ by simpa [w] using hkin τ hτ, ?_, hh0, hh0_pos, hh_bounds⟩
    · intro p ⟨hp1, hp2⟩
      have hh_pos : 0 < h p.1 := hh0_pos.trans (hh_bounds p.1 hp1).1
      set y := p.2 / h p.1
      have hy : y ∈ Set.Ioo 0 1 := ⟨div_pos hp2.1 hh_pos, (div_lt_one hh_pos).mpr hp2.2⟩
      have hyh : y * h p.1 = p.2 := div_mul_cancel₀ p.2 hh_pos.ne'
      obtain ⟨_, hwy, hwyy, hwpde⟩ := hpde p.1 hp1 y hy
      have hws : w p.1 = fun r ↦ u p.1 (r * h p.1) / 1 := by ext r; simp [w]
      have hux : DifferentiableAt ℝ (u p.1) p.2 := by
        rw [← hyh]; exact (differentiableAt_comp_mul_div hh_pos.ne' one_ne_zero).mp (by rwa [← hws])
      have huxx : DifferentiableAt ℝ (deriv (u p.1)) p.2 := by
        rw [← hyh]
        exact (differentiableAt_deriv_comp_mul_div hh_pos.ne' one_ne_zero).mp (by rwa [← hws])
      have hu_pt : DifferentiableAt ℝ (Function.uncurry u) (p.1, y * h p.1) := by
        simpa [hyh] using hu_diff p ⟨hp1, hp2⟩
      have hwt := hasDerivAt_landauProfile_time hu_pt (hreg p.1 hp1).1
      have hwt_eq : deriv (fun s ↦ w s y) p.1 =
          deriv (fun s ↦ u s p.2) p.1 + (y * deriv h p.1) * deriv (u p.1) p.2 := by
        simpa [w, hyh] using hwt.deriv
      rw [hwt_eq, hws, deriv_comp_mul_div (u p.1) y hh_pos.ne' one_ne_zero,
        deriv2_comp_mul_div (u p.1) y hh_pos.ne' one_ne_zero, div_one, div_one, hyh] at hwpde
      have h1 : y * deriv h p.1 / h p.1 * (h p.1 * deriv (u p.1) p.2) =
          y * deriv h p.1 * deriv (u p.1) p.2 := by field_simp [hh_pos.ne']
      have h2 : 1 / h p.1 ^ 2 * (h p.1 ^ 2 * deriv (deriv (u p.1)) p.2) =
          deriv (deriv (u p.1)) p.2 := by field_simp [hh_pos.ne']
      have hut : DifferentiableAt ℝ (fun τ ↦ u τ p.2) p.1 :=
        ((hu_diff p ⟨hp1, hp2⟩).comp p.1 (differentiableAt_id.prodMk
          (differentiableAt_const p.2))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact ⟨hut, hux, huxx, by linarith⟩
    · intro τ hτ
      obtain ⟨hdh, hw0, hw1⟩ := hreg τ hτ
      have hh_pos : 0 < h τ := hh0_pos.trans (hh_bounds τ hτ).1
      exact ⟨hdh, by simpa using (differentiableWithinAt_landauProfile_Icc hh_pos).mp hw0,
        by simpa using (differentiableWithinAt_landauProfile_Icc (y := 1) hh_pos).mp hw1⟩
    · intro τ hτ
      have hh_pos : 0 < h τ := hh0_pos.trans (hh_bounds τ hτ).1
      have huh := (differentiableWithinAt_landauProfile_Icc (y := 1) hh_pos).mp (hreg τ hτ).2.2
      have hst := hstef τ hτ
      rw [derivWithin_landauProfile_Icc hh_pos ⟨zero_le_one, le_rfl⟩ huh, one_mul,
        show w τ 1 = u τ (h τ) by simp [w]] at hst
      have hcancel : -(h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ)) / h τ =
          -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) := by field_simp [hh_pos.ne']
      linarith
    · intro z hz
      have hh0_pos' : 0 < h 0 := by rwa [hh0]
      simpa [w, div_mul_cancel₀ z hh0_pos'.ne'] using
        hinit (z / h 0) ⟨div_nonneg hz.1 hh0_pos'.le, (div_le_one hh0_pos').mpr hz.2⟩

private lemma fixedStefanCore_congr {A₀ mref T h₀ L : ℝ} {σ u₀ : ℝ → ℝ}
    {v₁ v₂ : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hv0 : ∀ y, v₁ 0 y = v₂ 0 y) (hvIoo : ∀ τ ∈ Set.Ioo 0 T, ∀ y, v₁ τ y = v₂ τ y)
    (hcore : fixedStefanCore A₀ mref T h₀ L σ u₀ v₁ h) :
    fixedStefanCore A₀ mref T h₀ L σ u₀ v₂ h := by
  obtain ⟨hpde, hreg, hstef, hkin, hinit, hh⟩ := hcore
  refine ⟨?_, fun τ hτ ↦ by simpa [funext (hvIoo τ hτ)] using hreg τ hτ,
    fun τ hτ ↦ by simpa [funext (hvIoo τ hτ)] using hstef τ hτ,
    fun τ hτ ↦ by simpa [hvIoo τ hτ 1] using hkin τ hτ,
    fun y hy ↦ by simpa [← hv0 y] using hinit y hy, hh⟩
  intro τ hτ y hy
  obtain ⟨hdvt, hdvy, hdvyy, hvpde⟩ := hpde τ hτ y hy
  have hev : (fun s ↦ v₁ s y) =ᶠ[nhds τ] (fun s ↦ v₂ s y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using hvIoo s hs y
  rw [← funext (hvIoo τ hτ), ← Filter.EventuallyEq.deriv_eq hev]
  exact ⟨hdvt.congr_of_eventuallyEq hev.symm, hdvy, hdvyy, hvpde⟩

/-- Under joint interior Fréchet differentiability of $u$ on $Q_h(T)$, $(u, h)$ solves the
dimensionless Robin Stefan-kinetic system iff `(landauProfile u h, h)` solves the fixed-domain
Stefan-kinetic system on $(0, T) \times (0, 1)$. -/
theorem isDimensionlessStefanSolution_iff_isFixedDomainStefanSolution
    {Bi A₀ H mref T h₀ L : ℝ} {b σ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hu_diff : ∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p) :
    IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h ↔
      IsFixedDomainStefanSolution Bi A₀ H mref T h₀ L b σ u₀ (landauProfile u h) h := by
  have hcore := movingStefanCore_iff_fixedStefanCore (A₀ := A₀) (mref := mref) (σ := σ) (u₀ := u₀)
    (h₀ := h₀) (L := L) hu_diff
  rw [isDimensionlessStefanSolution_iff, isFixedDomainStefanSolution_iff]
  constructor
  · rintro ⟨hpde, hreg, hrob, hstef, hkin, hinit, hh0, hh0_pos, hh_bounds⟩
    obtain ⟨hwpde, hwreg, hwstef, hwkin, hwinit, _⟩ :=
      hcore.mp ⟨hpde, hreg, hstef, hkin, hinit, hh0, hh0_pos, hh_bounds⟩
    refine ⟨hwpde, hwreg, ?_, hwstef, hwkin, hwinit, hh0, hh0_pos, hh_bounds⟩
    intro τ hτ
    have hh_pos : 0 < h τ := hh0_pos.trans (hh_bounds τ hτ).1
    rw [derivWithin_landauProfile_Icc hh_pos ⟨le_rfl, zero_le_one⟩
      (by simpa using (hreg τ hτ).2.1), landauProfile_apply, zero_mul]
    field_simp [hh_pos.ne']; linarith [hrob τ hτ]
  · rintro ⟨hwpde, hwreg, hwrob, hwstef, hwkin, hwinit, hh0, hh0_pos, hh_bounds⟩
    obtain ⟨hpde, hreg, hstef, hkin, hinit, _⟩ :=
      hcore.mpr ⟨hwpde, hwreg, hwstef, hwkin, hwinit, hh0, hh0_pos, hh_bounds⟩
    refine ⟨hpde, hreg, ?_, hstef, hkin, hinit, hh0, hh0_pos, hh_bounds⟩
    intro τ hτ
    have hh_pos : 0 < h τ := hh0_pos.trans (hh_bounds τ hτ).1
    have hrob_τ := hwrob τ hτ
    rw [derivWithin_landauProfile_Icc hh_pos ⟨le_rfl, zero_le_one⟩
      (by simpa using (hreg τ hτ).2.1), landauProfile_apply, zero_mul] at hrob_τ
    have hcancel : -(h τ * derivWithin (u τ) (Set.Icc 0 (h τ)) 0) / h τ =
        -derivWithin (u τ) (Set.Icc 0 (h τ)) 0 := by field_simp [hh_pos.ne']
    linarith

/-- Bundled equivalence pairing the classical Stefan-kinetic solution predicates and joint interior
Fréchet differentiability across the Landau transformation. -/
theorem isDimensionlessStefanSolution_and_differentiable_iff_fixedDomain
    {Bi A₀ H mref T h₀ L : ℝ} {b σ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} :
    (IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h ∧
        ∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p) ↔
      (IsFixedDomainStefanSolution Bi A₀ H mref T h₀ L b σ u₀ (landauProfile u h) h ∧
        ∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1,
          DifferentiableAt ℝ (Function.uncurry (landauProfile u h)) (τ, y)) := by
  constructor
  · rintro ⟨hsol, hu_diff⟩
    have hsol' := isDimensionlessStefanSolution_iff.mp hsol
    exact ⟨(isDimensionlessStefanSolution_iff_isFixedDomainStefanSolution hu_diff).mp hsol,
      (differentiableAt_uncurry_iff_landauProfile
        (fun τ hτ ↦ hsol'.2.2.2.2.2.2.2.1.trans (hsol'.2.2.2.2.2.2.2.2 τ hτ).1)
        (fun τ hτ ↦ (hsol'.2.1 τ hτ).1)).mp hu_diff⟩
  · rintro ⟨hwsol, hw_diff⟩
    have hwsol' := isFixedDomainStefanSolution_iff.mp hwsol
    have hu_diff := (differentiableAt_uncurry_iff_landauProfile
      (fun τ hτ ↦ hwsol'.2.2.2.2.2.2.2.1.trans (hwsol'.2.2.2.2.2.2.2.2 τ hτ).1)
      (fun τ hτ ↦ (hwsol'.2.1 τ hτ).1)).mpr hw_diff
    exact ⟨(isDimensionlessStefanSolution_iff_isFixedDomainStefanSolution hu_diff).mpr hwsol,
      hu_diff⟩

private lemma fixedStefanCore_iff_movingStefanCore_fromLandau {A₀ mref T h₀ L : ℝ}
    {σ u₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hw_diff : ∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1,
      DifferentiableAt ℝ (Function.uncurry w) (τ, y)) :
    fixedStefanCore A₀ mref T h₀ L σ u₀ w h ↔
      movingStefanCore A₀ mref T h₀ L σ u₀ (fromLandauProfile w h) h := by
  constructor
  · intro hcore
    obtain ⟨hh0, hh0_pos, hh_b⟩ := hcore.2.2.2.2.2
    have hu_diff := differentiableAt_uncurry_fromLandauProfile_on hh0_pos
      (fun τ hτ ↦ (hh_b τ hτ).1) (fun τ hτ ↦ (hcore.2.1 τ hτ).1) hw_diff
    have hh0_ne : h 0 ≠ 0 := by rw [hh0]; exact hh0_pos.ne'
    exact (movingStefanCore_iff_fixedStefanCore hu_diff).mpr
      (fixedStefanCore_congr (fun y ↦ (landauProfile_fromLandauProfile hh0_ne y).symm)
        (fun τ hτ y ↦
          (landauProfile_fromLandauProfile (hh0_pos.trans (hh_b τ hτ).1).ne' y).symm) hcore)
  · intro hmcore
    obtain ⟨hh0, hh0_pos, hh_b⟩ := hmcore.2.2.2.2.2
    have hu_diff := differentiableAt_uncurry_fromLandauProfile_on hh0_pos
      (fun τ hτ ↦ (hh_b τ hτ).1) (fun τ hτ ↦ (hmcore.2.1 τ hτ).1) hw_diff
    have hh0_ne : h 0 ≠ 0 := by rw [hh0]; exact hh0_pos.ne'
    exact fixedStefanCore_congr (fun y ↦ landauProfile_fromLandauProfile hh0_ne y)
      (fun τ hτ y ↦ landauProfile_fromLandauProfile (hh0_pos.trans (hh_b τ hτ).1).ne' y)
      ((movingStefanCore_iff_fixedStefanCore hu_diff).mp hmcore)

/-- Inverse Landau equivalence: under joint interior Fréchet differentiability of $w$ on
$(0, T) \times (0, 1)$, `(w, h)` solves `IsFixedDomainStefanSolution` iff
`(fromLandauProfile w h, h)` solves `IsDimensionlessStefanSolution`. -/
theorem isFixedDomainStefanSolution_iff_isDimensionlessStefanSolution
    {Bi A₀ H mref T h₀ L : ℝ} {b σ u₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hw_diff : ∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1,
      DifferentiableAt ℝ (Function.uncurry w) (τ, y)) :
    IsFixedDomainStefanSolution Bi A₀ H mref T h₀ L b σ u₀ w h ↔
      IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ (fromLandauProfile w h) h := by
  have hcore := fixedStefanCore_iff_movingStefanCore_fromLandau (A₀ := A₀) (mref := mref)
    (σ := σ) (u₀ := u₀) (h₀ := h₀) (L := L) (h := h) hw_diff
  rw [isFixedDomainStefanSolution_iff, isDimensionlessStefanSolution_iff]
  constructor
  · rintro ⟨hpde, hreg, hrob, hstef, hkin, hinit, hh⟩
    obtain ⟨cpde, creg, cstef, ckin, cinit, _⟩ := hcore.mp ⟨hpde, hreg, hstef, hkin, hinit, hh⟩
    refine ⟨cpde, creg, fun τ hτ ↦ ?_, cstef, ckin, cinit, hh⟩
    have hh_pos : 0 < h τ := hh.2.1.trans (hh.2.2 τ hτ).1
    have hrob' : -derivWithin (landauProfile (fromLandauProfile w h) h τ) (Set.Icc 0 1) 0 / h τ =
        Bi * (b τ / mref - H * fromLandauProfile w h τ 0) := by
      simpa [funext (landauProfile_fromLandauProfile hh_pos.ne'), zero_div] using hrob τ hτ
    rw [derivWithin_landauProfile_Icc hh_pos ⟨le_rfl, zero_le_one⟩
      (by simpa using (creg τ hτ).2.1), zero_mul] at hrob'
    have hc : -(h τ * derivWithin (fromLandauProfile w h τ) (Set.Icc 0 (h τ)) 0) / h τ =
        -derivWithin (fromLandauProfile w h τ) (Set.Icc 0 (h τ)) 0 := by field_simp [hh_pos.ne']
    linarith
  · rintro ⟨hpde, hreg, hrob, hstef, hkin, hinit, hh⟩
    obtain ⟨cpde, creg, cstef, ckin, cinit, _⟩ := hcore.mpr ⟨hpde, hreg, hstef, hkin, hinit, hh⟩
    refine ⟨cpde, creg, fun τ hτ ↦ ?_, cstef, ckin, cinit, hh⟩
    have hh_pos : 0 < h τ := hh.2.1.trans (hh.2.2 τ hτ).1
    have hdw := derivWithin_landauProfile_Icc (u := fromLandauProfile w h) hh_pos
      ⟨le_rfl, zero_le_one⟩ (by simpa using (hreg τ hτ).2.1)
    rw [funext (landauProfile_fromLandauProfile hh_pos.ne'), zero_mul] at hdw
    rw [hdw, ← show fromLandauProfile w h τ 0 = w τ 0 by simp [fromLandauProfile_apply]]
    field_simp [hh_pos.ne']; linarith [hrob τ hτ]

/-- Dirichlet counterpart of the Landau fixed-domain equivalence: under joint interior Fréchet
differentiability of $u$ on $Q_h(T)$, `(u, h)` solves `IsDirichletStefanSolution` iff
`(landauProfile u h, h)` solves `IsFixedDomainDirichletStefanSolution`. -/
theorem isDirichletStefanSolution_iff_isFixedDomainDirichletStefanSolution
    {uD A₀ mref T h₀ L : ℝ} {σ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hu_diff : ∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p) :
    IsDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ u h ↔
      IsFixedDomainDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ (landauProfile u h) h := by
  have hcore := movingStefanCore_iff_fixedStefanCore (A₀ := A₀) (mref := mref) (σ := σ) (u₀ := u₀)
    (h₀ := h₀) (L := L) hu_diff
  rw [isDirichletStefanSolution_iff, isFixedDomainDirichletStefanSolution_iff]
  constructor
  · rintro ⟨hpde, hreg, hdir, hstef, hkin, hinit, hh⟩
    obtain ⟨cpde, creg, cstef, ckin, cinit, _⟩ := hcore.mp ⟨hpde, hreg, hstef, hkin, hinit, hh⟩
    exact ⟨cpde, creg, fun τ hτ ↦ by simpa using hdir τ hτ, cstef, ckin, cinit, hh⟩
  · rintro ⟨hwpde, hwreg, hwdir, hwstef, hwkin, hwinit, hh⟩
    obtain ⟨cpde, creg, cstef, ckin, cinit, _⟩ :=
      hcore.mpr ⟨hwpde, hwreg, hwstef, hwkin, hwinit, hh⟩
    exact ⟨cpde, creg, fun τ hτ ↦ by simpa using hwdir τ hτ, cstef, ckin, cinit, hh⟩

/-- Inverse Landau equivalence for the Dirichlet Stefan-kinetic system via `fromLandauProfile`. -/
theorem isFixedDomainDirichletStefanSolution_iff_isDirichletStefanSolution
    {uD A₀ mref T h₀ L : ℝ} {σ u₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hw_diff : ∀ τ ∈ Set.Ioo 0 T, ∀ y ∈ Set.Ioo 0 1,
      DifferentiableAt ℝ (Function.uncurry w) (τ, y)) :
    IsFixedDomainDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ w h ↔
      IsDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ (fromLandauProfile w h) h := by
  have hcore := fixedStefanCore_iff_movingStefanCore_fromLandau (A₀ := A₀) (mref := mref)
    (σ := σ) (u₀ := u₀) (h₀ := h₀) (L := L) (h := h) hw_diff
  rw [isFixedDomainDirichletStefanSolution_iff, isDirichletStefanSolution_iff]
  constructor
  · rintro ⟨hpde, hreg, hdir, hstef, hkin, hinit, hh⟩
    obtain ⟨cpde, creg, cstef, ckin, cinit, _⟩ := hcore.mp ⟨hpde, hreg, hstef, hkin, hinit, hh⟩
    exact ⟨cpde, creg, fun τ hτ ↦ by simpa [fromLandauProfile_apply] using hdir τ hτ,
      cstef, ckin, cinit, hh⟩
  · rintro ⟨hpde, hreg, hdir, hstef, hkin, hinit, hh⟩
    obtain ⟨cpde, creg, cstef, ckin, cinit, _⟩ := hcore.mpr ⟨hpde, hreg, hstef, hkin, hinit, hh⟩
    exact ⟨cpde, creg, fun τ hτ ↦ by simpa [fromLandauProfile_apply] using hdir τ hτ,
      cstef, ckin, cinit, hh⟩

end LandauFixedDomainTransformation

/-! ### Total diffusant mass evolution -/

section TotalMassEvolution

/-- Total dimensionless diffusant mass $M(\tau) = \int_0^{h(\tau)} u(\tau, z)\,\mathrm{d}z$ inside
$(0, h(\tau))$ at time $\tau$. -/
@[expose] noncomputable def totalMass (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..(h τ), u τ z

theorem totalMass_def (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ : ℝ) :
    totalMass u h τ = ∫ z in (0 : ℝ)..(h τ), u τ z := rfl

@[simp, grind =] theorem totalMass_apply (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (τ : ℝ) :
    totalMass u h τ = ∫ z in (0 : ℝ)..(h τ), u τ z := rfl

/-- Moving-boundary mass-balance theorem: under local rectangle continuity of
$(z, \tau) \mapsto u(\tau, z)$ and $(z, \tau) \mapsto \partial_\tau u(\tau, z)$ on
$[0, B] \times [\tau_0 - \delta, \tau_0 + \delta]$ and spatial continuity of
$\partial_z u(\tau_0, \cdot)$ on $[0, h(\tau_0)]$, the interior heat equation and right Stefan law
imply $M'(\tau_0) = -\partial_z u(\tau_0, 0)$. -/
theorem hasDerivAt_totalMass_of_heat_stefan {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {B δ τ₀ : ℝ} (hδ : 0 < δ)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Set.Icc 0 B ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.1) p.2)
      (Set.Icc 0 B ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)))
    (hut_diff : ∀ z ∈ Set.Icc 0 B, ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ),
      DifferentiableAt ℝ (fun s ↦ u s z) τ)
    (hh_mem : ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ), h τ ∈ Set.Icc 0 B)
    (hh_diff : DifferentiableAt ℝ h τ₀)
    (hux_cont : ContinuousOn (derivWithin (u τ₀) (Set.Icc 0 (h τ₀))) (Set.Icc 0 (h τ₀)))
    (hu_pde : ∀ z ∈ Set.Ioo 0 (h τ₀), DifferentiableAt ℝ (deriv (u τ₀)) z ∧
      deriv (fun s ↦ u s z) τ₀ - deriv (deriv (u τ₀)) z = 0)
    (hu_stefan : -derivWithin (u τ₀) (Set.Icc 0 (h τ₀)) (h τ₀) = deriv h τ₀ * u τ₀ (h τ₀)) :
    HasDerivAt (totalMass u h) (-derivWithin (u τ₀) (Set.Icc 0 (h τ₀)) 0) τ₀ := by
  have hτ₀_mem : τ₀ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ) := ⟨by linarith, by linarith⟩
  have hhτ₀ : h τ₀ ∈ Set.Icc 0 B := hh_mem τ₀ hτ₀_mem
  have h0B : (0 : ℝ) ∈ Set.Icc 0 B := ⟨le_rfl, hhτ₀.1.trans hhτ₀.2⟩
  have hs_ev : ∀ᶠ τ in nhds τ₀, h τ ∈ Set.Icc 0 B := by
    filter_upwards [Icc_mem_nhds (by linarith : τ₀ - δ < τ₀) (by linarith : τ₀ < τ₀ + δ)]
      with τ hτ using hh_mem τ hτ
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (F := fun z τ ↦ u τ z) (Ft := fun z τ ↦ deriv (fun s ↦ u s z) τ) hδ hu_cont hut_cont
    (fun z hz τ hτ ↦ (hut_diff z hz τ hτ).hasDerivAt) h0B hs_ev hh_diff.hasDerivAt
  have hint_ut := intervalIntegral.intervalIntegrable_slice_left
    (F := fun z τ ↦ deriv (fun s ↦ u s z) τ) hut_cont h0B hhτ₀ hτ₀_mem
  have hftc : (∫ z in (0 : ℝ)..(h τ₀), deriv (fun s ↦ u s z) τ₀) =
      derivWithin (u τ₀) (Set.Icc 0 (h τ₀)) (h τ₀) - derivWithin (u τ₀) (Set.Icc 0 (h τ₀)) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hhτ₀.1 hux_cont ?_ hint_ut
    intro z hz
    obtain ⟨huzz, hpde_z⟩ := hu_pde z hz
    have hev : derivWithin (u τ₀) (Set.Icc 0 (h τ₀)) =ᶠ[nhds z] deriv (u τ₀) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hw.1 hw.2)
    exact (huzz.hasDerivAt.congr_of_eventuallyEq hev).congr_deriv (sub_eq_zero.mp hpde_z).symm
  exact hleib.congr_deriv (by rw [hftc]; linarith)

/-- Total-mass rate $M'(\tau_0) = -\partial_z u(\tau_0, 0)$ for any solution of
`IsDirichletStefanSolution` satisfying local space-time continuity at $\tau_0 \in (0, T)$. -/
theorem hasDerivAt_totalMass_of_isDirichletStefanSolution
    {uD A₀ mref T h₀ L B δ τ₀ : ℝ} {σ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hsol : IsDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ u h) (hτ₀ : τ₀ ∈ Set.Ioo 0 T)
    (hδ : 0 < δ)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Set.Icc 0 B ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.1) p.2)
      (Set.Icc 0 B ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)))
    (hut_diff : ∀ z ∈ Set.Icc 0 B, ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ),
      DifferentiableAt ℝ (fun s ↦ u s z) τ)
    (hh_mem : ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ), h τ ∈ Set.Icc 0 B)
    (hux_cont : ContinuousOn (derivWithin (u τ₀) (Set.Icc 0 (h τ₀))) (Set.Icc 0 (h τ₀))) :
    HasDerivAt (totalMass u h) (-derivWithin (u τ₀) (Set.Icc 0 (h τ₀)) 0) τ₀ := by
  rw [isDirichletStefanSolution_iff] at hsol
  exact hasDerivAt_totalMass_of_heat_stefan hδ hu_cont hut_cont hut_diff hh_mem (hsol.2.1 τ₀ hτ₀).1
    hux_cont (fun z hz ↦ ⟨(hsol.1 (τ₀, z) ⟨hτ₀, hz⟩).2.2.1, (hsol.1 (τ₀, z) ⟨hτ₀, hz⟩).2.2.2⟩)
    (hsol.2.2.2.1 τ₀ hτ₀)

/-- Boundary-flux form $M'(\tau_0) = -\partial_z u(\tau_0, 0)$ of the total-mass derivative for
any solution of `IsDimensionlessStefanSolution` at $\tau_0 \in (0, T)$. -/
theorem hasDerivAt_totalMass_flux_of_isDimensionlessStefanSolution
    {Bi A₀ H mref T h₀ L B δ τ₀ : ℝ} {b σ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hsol : IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h) (hτ₀ : τ₀ ∈ Set.Ioo 0 T)
    (hδ : 0 < δ)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Set.Icc 0 B ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.1) p.2)
      (Set.Icc 0 B ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)))
    (hut_diff : ∀ z ∈ Set.Icc 0 B, ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ),
      DifferentiableAt ℝ (fun s ↦ u s z) τ)
    (hh_mem : ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ), h τ ∈ Set.Icc 0 B)
    (hux_cont : ContinuousOn (derivWithin (u τ₀) (Set.Icc 0 (h τ₀))) (Set.Icc 0 (h τ₀))) :
    HasDerivAt (totalMass u h) (-derivWithin (u τ₀) (Set.Icc 0 (h τ₀)) 0) τ₀ := by
  rw [isDimensionlessStefanSolution_iff] at hsol
  exact hasDerivAt_totalMass_of_heat_stefan hδ hu_cont hut_cont hut_diff hh_mem (hsol.2.1 τ₀ hτ₀).1
    hux_cont (fun z hz ↦ ⟨(hsol.1 (τ₀, z) ⟨hτ₀, hz⟩).2.2.1, (hsol.1 (τ₀, z) ⟨hτ₀, hz⟩).2.2.2⟩)
    (hsol.2.2.2.1 τ₀ hτ₀)

/-- Robin inflow mass-balance law
$M'(\tau_0) = \mathrm{Bi}\,(b(\tau_0) / m_{\mathrm{ref}} - H\,u(\tau_0, 0))$ for any solution of
`IsDimensionlessStefanSolution` satisfying local space-time continuity at $\tau_0 \in (0, T)$. -/
theorem hasDerivAt_totalMass_of_isDimensionlessStefanSolution
    {Bi A₀ H mref T h₀ L B δ τ₀ : ℝ} {b σ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hsol : IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h) (hτ₀ : τ₀ ∈ Set.Ioo 0 T)
    (hδ : 0 < δ)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Set.Icc 0 B ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.1) p.2)
      (Set.Icc 0 B ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)))
    (hut_diff : ∀ z ∈ Set.Icc 0 B, ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ),
      DifferentiableAt ℝ (fun s ↦ u s z) τ)
    (hh_mem : ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ), h τ ∈ Set.Icc 0 B)
    (hux_cont : ContinuousOn (derivWithin (u τ₀) (Set.Icc 0 (h τ₀))) (Set.Icc 0 (h τ₀))) :
    HasDerivAt (totalMass u h) (Bi * (b τ₀ / mref - H * u τ₀ 0)) τ₀ := by
  have h1 := hasDerivAt_totalMass_flux_of_isDimensionlessStefanSolution hsol hτ₀ hδ hu_cont
    hut_cont hut_diff hh_mem hux_cont
  rw [isDimensionlessStefanSolution_iff] at hsol
  exact h1.congr_deriv (hsol.2.2.1 τ₀ hτ₀)

end TotalMassEvolution

/-! ### Smooth traveling-front joint non-vacuity witness -/

section TravelingFrontWitness

/-- Linearly advancing moving-front position $h(\tau) = h_0 + c \tau$. -/
@[expose] def travelingFrontBoundary (h₀ c τ : ℝ) : ℝ := h₀ + c * τ

theorem travelingFrontBoundary_def (h₀ c τ : ℝ) :
    travelingFrontBoundary h₀ c τ = h₀ + c * τ := rfl

@[simp, grind =] theorem travelingFrontBoundary_apply (h₀ c τ : ℝ) :
    travelingFrontBoundary h₀ c τ = h₀ + c * τ := rfl

/-- Exponential traveling-front concentration profile
$u(\tau, z) = C \exp(c (h_0 + c \tau - z))$ solving $\partial_\tau u - \partial_{zz} u = 0$. -/
@[expose] noncomputable def travelingFrontConc (C h₀ c τ z : ℝ) : ℝ :=
  C * Real.exp (c * (h₀ + c * τ - z))

theorem travelingFrontConc_def (C h₀ c τ z : ℝ) :
    travelingFrontConc C h₀ c τ z = C * Real.exp (c * (h₀ + c * τ - z)) := rfl

@[simp, grind =] theorem travelingFrontConc_apply (C h₀ c τ z : ℝ) :
    travelingFrontConc C h₀ c τ z = C * Real.exp (c * (h₀ + c * τ - z)) := rfl

private lemma hasDerivAt_travelingFrontBoundary (h₀ c τ : ℝ) :
    HasDerivAt (travelingFrontBoundary h₀ c) c τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c τ := by simpa using (hasDerivAt_id τ).const_mul c
  exact h1.const_add h₀

private lemma hasDerivAt_travelingFrontConc_time (C h₀ c τ z : ℝ) :
    HasDerivAt (fun s ↦ travelingFrontConc C h₀ c s z)
      (c ^ 2 * C * Real.exp (c * (h₀ + c * τ - z))) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c τ := by simpa using (hasDerivAt_id τ).const_mul c
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (h₀ + c * s - z)) (c ^ 2) τ := by
    simpa [sq] using ((h1.const_add h₀).sub_const z).const_mul c
  exact ((Real.hasDerivAt_exp _).comp τ hlin |>.const_mul C).congr_deriv (by ring)

private lemma hasDerivAt_travelingFrontConc_space (C h₀ c τ z : ℝ) :
    HasDerivAt (travelingFrontConc C h₀ c τ)
      (-c * C * Real.exp (c * (h₀ + c * τ - z))) z := by
  have h1 : HasDerivAt (fun y : ℝ ↦ h₀ + c * τ - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (h₀ + c * τ)
  have hlin : HasDerivAt (fun y : ℝ ↦ c * (h₀ + c * τ - y)) (-c) z := by
    simpa using h1.const_mul c
  exact ((Real.hasDerivAt_exp _).comp z hlin |>.const_mul C).congr_deriv (by ring)

private lemma hasDerivAt_deriv_travelingFrontConc_space (C h₀ c τ z : ℝ) :
    HasDerivAt (deriv (travelingFrontConc C h₀ c τ))
      (c ^ 2 * C * Real.exp (c * (h₀ + c * τ - z))) z := by
  have hfun : deriv (travelingFrontConc C h₀ c τ) =
      fun y ↦ -c * C * Real.exp (c * (h₀ + c * τ - y)) :=
    funext fun y ↦ (hasDerivAt_travelingFrontConc_space C h₀ c τ y).deriv
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ h₀ + c * τ - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (h₀ + c * τ)
  have hlin : HasDerivAt (fun y : ℝ ↦ c * (h₀ + c * τ - y)) (-c) z := by
    simpa using h1.const_mul c
  exact ((Real.hasDerivAt_exp _).comp z hlin |>.const_mul (-c * C)).congr_deriv (by ring)

/-- Global joint Fréchet differentiability of `travelingFrontConc` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem differentiable_uncurry_travelingFrontConc (C h₀ c : ℝ) :
    Differentiable ℝ (Function.uncurry (travelingFrontConc C h₀ c)) := by
  have harg : Differentiable ℝ (fun p : ℝ × ℝ ↦ c * (h₀ + c * p.1 - p.2)) :=
    (differentiable_const c).mul (((differentiable_const h₀).add
      ((differentiable_const c).mul differentiable_fst)).sub differentiable_snd)
  exact (differentiable_const C).mul (Real.differentiable_exp.comp harg)

/-- The analytical traveling-front pair `(travelingFrontConc, travelingFrontBoundary)` is an exact
classical solution of `IsDimensionlessStefanSolution` for any $\mathrm{Bi} > 0$, $A_0 > 0$,
$m_{\mathrm{ref}} > 0$, $h_0 > 0$, $c > 0$, and $h_0 + c T < L$. -/
theorem isDimensionlessStefanSolution_travelingFront
    {Bi A₀ H mref T h₀ L c σ₀ : ℝ} (hBi : 0 < Bi) (hA₀ : 0 < A₀) (hmref : 0 < mref)
    (hh₀ : 0 < h₀) (hc : 0 < c) (hL : h₀ + c * T < L) :
    let C := σ₀ / mref + c / A₀
    IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L
      (fun τ ↦ mref * (H + c / Bi) * C * Real.exp (c * (h₀ + c * τ)))
      (fun _ ↦ σ₀) (fun z ↦ C * Real.exp (c * (h₀ - z)))
      (travelingFrontConc C h₀ c) (travelingFrontBoundary h₀ c) := by
  intro C
  rw [isDimensionlessStefanSolution_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun z _ ↦ by simp [travelingFrontConc_apply], by simp, hh₀, ?_⟩
  · intro p _
    have ht := hasDerivAt_travelingFrontConc_time C h₀ c p.1 p.2
    have hz := hasDerivAt_travelingFrontConc_space C h₀ c p.1 p.2
    have hzz := hasDerivAt_deriv_travelingFrontConc_space C h₀ c p.1 p.2
    exact ⟨ht.differentiableAt, hz.differentiableAt, hzz.differentiableAt,
      by rw [ht.deriv, hzz.deriv, sub_self]⟩
  · intro τ _
    exact ⟨(hasDerivAt_travelingFrontBoundary h₀ c τ).differentiableAt,
      (hasDerivAt_travelingFrontConc_space C h₀ c τ 0).differentiableAt.differentiableWithinAt,
      (hasDerivAt_travelingFrontConc_space C h₀ c τ
        (travelingFrontBoundary h₀ c τ)).differentiableAt.differentiableWithinAt⟩
  · intro τ hτ
    have hh_pos : 0 < travelingFrontBoundary h₀ c τ := by
      simp only [travelingFrontBoundary_apply]; linarith [mul_pos hc hτ.1]
    have hdw0 : derivWithin (travelingFrontConc C h₀ c τ)
        (Set.Icc 0 (travelingFrontBoundary h₀ c τ)) 0 =
        -c * C * Real.exp (c * (h₀ + c * τ)) := by
      simpa [sub_zero] using (hasDerivAt_travelingFrontConc_space C h₀ c τ
        0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hh_pos 0 ⟨le_rfl, hh_pos.le⟩)
    rw [hdw0, travelingFrontConc_apply]; simp only [sub_zero]
    field_simp [hBi.ne', hmref.ne']; ring
  · intro τ hτ
    have hh_pos : 0 < travelingFrontBoundary h₀ c τ := by
      simp only [travelingFrontBoundary_apply]; linarith [mul_pos hc hτ.1]
    have hdwh : derivWithin (travelingFrontConc C h₀ c τ)
        (Set.Icc 0 (travelingFrontBoundary h₀ c τ)) (travelingFrontBoundary h₀ c τ) = -c * C := by
      simpa [travelingFrontBoundary_apply, sub_self, Real.exp_zero, mul_one] using
        (hasDerivAt_travelingFrontConc_space C h₀ c τ
          (travelingFrontBoundary h₀ c τ)).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hh_pos _ ⟨hh_pos.le, le_rfl⟩)
    rw [hdwh, (hasDerivAt_travelingFrontBoundary h₀ c τ).deriv, travelingFrontConc_apply,
      travelingFrontBoundary_apply, sub_self, mul_zero, Real.exp_zero, mul_one]; ring
  · intro τ _
    rw [(hasDerivAt_travelingFrontBoundary h₀ c τ).deriv, travelingFrontConc_apply,
      travelingFrontBoundary_apply, sub_self, mul_zero, Real.exp_zero, mul_one]
    dsimp only [C]; field_simp [hA₀.ne', hmref.ne']; ring
  · intro τ ⟨hτ0, hτT⟩
    simp only [travelingFrontBoundary_apply]
    exact ⟨by linarith [mul_pos hc hτ0], by linarith [mul_lt_mul_of_pos_left hτT hc]⟩

/-- The smooth traveling-front pair satisfies every local rectangle continuity and spatial
regularity hypothesis of `hasDerivAt_totalMass_of_isDimensionlessStefanSolution` at each
$\tau_0 \in (0, T)$, yielding
$M'(\tau_0) = \mathrm{Bi}\,(b(\tau_0) / m_{\mathrm{ref}} - H\,u(\tau_0, 0))$. -/
theorem hasDerivAt_totalMass_travelingFront
    {Bi A₀ H mref T h₀ L c σ₀ τ₀ : ℝ} (hBi : 0 < Bi) (hA₀ : 0 < A₀) (hmref : 0 < mref)
    (hh₀ : 0 < h₀) (hc : 0 < c) (hL : h₀ + c * T < L) (hτ₀ : τ₀ ∈ Set.Ioo 0 T) :
    let C := σ₀ / mref + c / A₀
    let b := fun τ ↦ mref * (H + c / Bi) * C * Real.exp (c * (h₀ + c * τ))
    HasDerivAt (totalMass (travelingFrontConc C h₀ c) (travelingFrontBoundary h₀ c))
      (Bi * (b τ₀ / mref - H * travelingFrontConc C h₀ c τ₀ 0)) τ₀ := by
  intro C b
  have hsol := isDimensionlessStefanSolution_travelingFront (H := H) (σ₀ := σ₀)
    hBi hA₀ hmref hh₀ hc hL
  have hsol' := isDimensionlessStefanSolution_iff.mp hsol
  set δ : ℝ := min (τ₀ / 2) ((T - τ₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hτ₀.1) (half_pos (sub_pos.mpr hτ₀.2))
  have hrect : ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ), τ ∈ Set.Ioo 0 T := fun τ ⟨h1, h2⟩ ↦
    ⟨by linarith [min_le_left (τ₀ / 2) ((T - τ₀) / 2), hτ₀.1],
     by linarith [min_le_right (τ₀ / 2) ((T - τ₀) / 2), hτ₀.2]⟩
  have hexp_cont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (c * (h₀ + c * p.2 - p.1))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.add (continuous_const.mul continuous_snd)).sub continuous_fst))
  have hut_cont : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun s ↦ travelingFrontConc C h₀ c s p.1) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ travelingFrontConc C h₀ c s p.1) p.2) =
        fun p ↦ (c ^ 2 * C) * Real.exp (c * (h₀ + c * p.2 - p.1)) :=
      funext fun p ↦ (hasDerivAt_travelingFrontConc_time C h₀ c p.2 p.1).deriv
    rw [heq]; exact continuous_const.mul hexp_cont
  have hhτ₀_pos : 0 < travelingFrontBoundary h₀ c τ₀ := hh₀.trans (hsol'.2.2.2.2.2.2.2.2 τ₀ hτ₀).1
  have hux_cont : ContinuousOn (derivWithin (travelingFrontConc C h₀ c τ₀)
      (Set.Icc 0 (travelingFrontBoundary h₀ c τ₀))) (Set.Icc 0 (travelingFrontBoundary h₀ c τ₀)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).continuousOn.congr fun z hz ↦
      (hasDerivAt_travelingFrontConc_space C h₀ c τ₀ z).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hhτ₀_pos z hz)
  exact hasDerivAt_totalMass_of_isDimensionlessStefanSolution hsol hτ₀ hδ
    (continuous_const.mul hexp_cont).continuousOn hut_cont.continuousOn
    (fun z _ τ _ ↦ (hasDerivAt_travelingFrontConc_time C h₀ c τ z).differentiableAt)
    (fun τ hτ ↦ ⟨(hh₀.trans (hsol'.2.2.2.2.2.2.2.2 τ (hrect τ hτ)).1).le,
      (hsol'.2.2.2.2.2.2.2.2 τ (hrect τ hτ)).2.le⟩) hux_cont

/-- Comprehensive intended-domain non-vacuity witness: for all positive physical/dimensionless
parameters $\mathrm{Bi}, A_0, H, m_{\mathrm{ref}}, T, h_0, c > 0$ with $h_0 + c T < L$ and
$\sigma_0 \ge 0$, the traveling front inhabits a nonempty domain $Q_h(T)$ with strictly positive
amplitude and boundary data, satisfies `IsDimensionlessStefanSolution`, joint Fréchet
differentiability, `IsFixedDomainStefanSolution` via `landauProfile`, and the total-mass rate
formula on $(0, T)$. -/
theorem travelingFront_joint_witness
    {Bi A₀ H mref T h₀ L c σ₀ : ℝ}
    (hBi : 0 < Bi) (hA₀ : 0 < A₀) (hH : 0 < H) (hmref : 0 < mref)
    (hT : 0 < T) (hh₀ : 0 < h₀) (hc : 0 < c) (hL : h₀ + c * T < L) (hσ₀ : 0 ≤ σ₀) :
    let C := σ₀ / mref + c / A₀
    let b := fun τ ↦ mref * (H + c / Bi) * C * Real.exp (c * (h₀ + c * τ))
    let σ := fun _ : ℝ ↦ σ₀
    let u₀ := fun z ↦ C * Real.exp (c * (h₀ - z))
    let u := travelingFrontConc C h₀ c
    let h := travelingFrontBoundary h₀ c
    0 < C ∧ (∀ τ, 0 < b τ) ∧ (T / 2, h₀ / 2) ∈ noncylindricalDomain h T ∧
      IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h ∧
      (∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p) ∧
      IsFixedDomainStefanSolution Bi A₀ H mref T h₀ L b σ u₀ (landauProfile u h) h ∧
      (∀ τ₀ ∈ Set.Ioo 0 T,
        HasDerivAt (totalMass u h) (Bi * (b τ₀ / mref - H * u τ₀ 0)) τ₀) := by
  intro C b σ u₀ u h
  have hC : 0 < C := add_pos_of_nonneg_of_pos (div_nonneg hσ₀ hmref.le) (div_pos hc hA₀)
  have hb_pos : ∀ τ, 0 < b τ := fun τ ↦ by
    dsimp only [b]
    have hHBi : 0 < H + c / Bi := add_pos hH (div_pos hc hBi)
    positivity
  have hmem : (T / 2, h₀ / 2) ∈ noncylindricalDomain h T := by
    simp only [mem_noncylindricalDomain, Set.mem_Ioo, h, travelingFrontBoundary_apply]
    exact ⟨⟨half_pos hT, half_lt_self hT⟩, half_pos hh₀,
      by linarith [half_lt_self hh₀, mul_pos hc (half_pos hT)]⟩
  have hsol : IsDimensionlessStefanSolution Bi A₀ H mref T h₀ L b σ u₀ u h :=
    isDimensionlessStefanSolution_travelingFront hBi hA₀ hmref hh₀ hc hL
  have hdiff : ∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p :=
    fun p _ ↦ (differentiable_uncurry_travelingFrontConc C h₀ c).differentiableAt
  exact ⟨hC, hb_pos, hmem, hsol, hdiff,
    (isDimensionlessStefanSolution_iff_isFixedDomainStefanSolution hdiff).mp hsol,
    fun τ₀ hτ₀ ↦ hasDerivAt_totalMass_travelingFront hBi hA₀ hmref hh₀ hc hL hτ₀⟩

/-- Dimensional traveling-front non-vacuity witness obtained via `recoverConc` and
`recoverBoundary` on a nonempty domain $Q_s(T_f)$. -/
theorem isDimensionalStefanSolution_recover_travelingFront
    {D a₀ β H Tf s₀ ℓ xref mref c σ₀ : ℝ}
    (hD : 0 < D) (ha₀ : 0 < a₀) (hβ : 0 < β) (hTf : 0 < Tf)
    (hs₀ : 0 < s₀) (hx : 0 < xref) (hm : 0 < mref) (hc : 0 < c)
    (hℓ : s₀ / xref + c * dimensionlessTime Tf D xref < ℓ / xref) :
    let Bi := biotNumber β xref D
    let A₀ := thieleModulus xref mref a₀ D
    let C := σ₀ / mref + c / A₀
    let m := recoverConc mref D xref (travelingFrontConc C (s₀ / xref) c)
    let s := recoverBoundary D xref (travelingFrontBoundary (s₀ / xref) c)
    (Tf / 2, s₀ / 2) ∈ noncylindricalDomain s Tf ∧
      IsDimensionalStefanSolution D a₀ β H Tf s₀ ℓ
        (fun t ↦ mref * (H + c / Bi) * C *
          Real.exp (c * (s₀ / xref + c * (t * D / xref ^ 2))))
        (fun _ ↦ σ₀) (fun x ↦ mref * (C * Real.exp (c * (s₀ / xref - x / xref)))) m s := by
  intro Bi A₀ C m s
  have hmem : (Tf / 2, s₀ / 2) ∈ noncylindricalDomain s Tf := by
    simp only [mem_noncylindricalDomain, Set.mem_Ioo, s, recoverBoundary_apply,
      travelingFrontBoundary_apply]
    have hmul : xref * (s₀ / xref + c * (Tf / 2 * D / xref ^ 2)) =
        s₀ + xref * (c * (Tf / 2 * D / xref ^ 2)) := by rw [mul_add, mul_div_cancel₀ s₀ hx.ne']
    have hpos : 0 < xref * (c * (Tf / 2 * D / xref ^ 2)) := by positivity
    exact ⟨⟨half_pos hTf, half_lt_self hTf⟩, half_pos hs₀, by linarith [half_lt_self hs₀]⟩
  refine ⟨hmem, ?_⟩
  rw [isDimensionalStefanSolution_recover_iff_isDimensionless hD hx hm]
  have hb : (fun τ ↦ mref * (H + c / Bi) * C *
      Real.exp (c * (s₀ / xref + c * (τ * xref ^ 2 / D * D / xref ^ 2)))) =
      fun τ ↦ mref * (H + c / Bi) * C * Real.exp (c * (s₀ / xref + c * τ)) := by
    ext τ; have h1 : τ * xref ^ 2 / D * D / xref ^ 2 = τ := by field_simp [hD.ne', hx.ne']
    rw [h1]
  have hu₀ : (fun z ↦ mref * (C * Real.exp (c * (s₀ / xref - z * xref / xref))) / mref) =
      fun z ↦ C * Real.exp (c * (s₀ / xref - z)) := by
    ext z; rw [mul_div_cancel_right₀ z hx.ne', mul_div_cancel_left₀ _ hm.ne']
  rw [hb, hu₀]
  exact isDimensionlessStefanSolution_travelingFront (biotNumber_pos hβ hx hD)
    (thieleModulus_pos hx hm ha₀ hD) hm (div_pos hs₀ hx) hc hℓ

end TravelingFrontWitness

/-! ### Smooth similarity joint non-vacuity witness for the Dirichlet Stefan-kinetic system -/

section DirichletSimilarityWitness

/-- Parabolic similarity front $h(\tau) = 2 \sqrt{\tau + (h_0 / 2)^2}$ starting at
$h(0) = h_0 > 0$. -/
@[expose] noncomputable def dirichletSimilarityBoundary (h₀ τ : ℝ) : ℝ :=
  2 * Real.sqrt (τ + (h₀ / 2) ^ 2)

theorem dirichletSimilarityBoundary_def (h₀ τ : ℝ) :
    dirichletSimilarityBoundary h₀ τ = 2 * Real.sqrt (τ + (h₀ / 2) ^ 2) := rfl

@[simp, grind =] theorem dirichletSimilarityBoundary_apply (h₀ τ : ℝ) :
    dirichletSimilarityBoundary h₀ τ = 2 * Real.sqrt (τ + (h₀ / 2) ^ 2) := rfl

/-- Error-function similarity concentration profile
$u(\tau, z) = u_D + B\,\mathrm{erf}(z / (2\sqrt{\tau + (h_0/2)^2}))$ solving
$\partial_\tau u - \partial_{zz} u = 0$ with $u(\tau, 0) = u_D$. -/
@[expose] noncomputable def dirichletSimilarityConc (uD B h₀ τ z : ℝ) : ℝ :=
  uD + B * TauCeti.Real.erf (z / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2)))

theorem dirichletSimilarityConc_def (uD B h₀ τ z : ℝ) :
    dirichletSimilarityConc uD B h₀ τ z =
      uD + B * TauCeti.Real.erf (z / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2))) := rfl

@[simp, grind =] theorem dirichletSimilarityConc_apply (uD B h₀ τ z : ℝ) :
    dirichletSimilarityConc uD B h₀ τ z =
      uD + B * TauCeti.Real.erf (z / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2))) := rfl

private lemma dirichletSimilarity_radicand_pos {h₀ τ : ℝ} (hh₀ : 0 < h₀) (hτ : 0 ≤ τ) :
    0 < τ + (h₀ / 2) ^ 2 := by have h1 : 0 < (h₀ / 2) ^ 2 := sq_pos_of_pos (half_pos hh₀); linarith

private lemma hasDerivAt_dirichletSimilarityBoundary {h₀ τ : ℝ} (hq : 0 < τ + (h₀ / 2) ^ 2) :
    HasDerivAt (dirichletSimilarityBoundary h₀) (1 / Real.sqrt (τ + (h₀ / 2) ^ 2)) τ := by
  have h2 := ((Real.hasDerivAt_sqrt hq.ne').comp τ ((hasDerivAt_id τ).add_const _)).const_mul 2
  have hs_ne : Real.sqrt (τ + (h₀ / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  refine h2.congr_deriv ?_; field_simp [hs_ne]

private lemma hasDerivAt_dirichletSimilarityConc_space (uD B h₀ τ z : ℝ)
    {hq : 0 < τ + (h₀ / 2) ^ 2} :
    HasDerivAt (dirichletSimilarityConc uD B h₀ τ)
      (B * Real.exp (-(z / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2))) ^ 2) /
        (Real.sqrt Real.pi * Real.sqrt (τ + (h₀ / 2) ^ 2))) z := by
  set s := Real.sqrt (τ + (h₀ / 2) ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have harg : HasDerivAt (fun y : ℝ ↦ y / (2 * s)) (1 / (2 * s)) z := by
    simpa using (hasDerivAt_id z).div_const (2 * s)
  have herf := (((TauCeti.Real.hasDerivAt_erf (z / (2 * s))).comp z harg).const_mul
    B).const_add uD |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine herf.congr_deriv ?_; field_simp [hs_ne, hpi_ne]

private lemma hasDerivAt_deriv_dirichletSimilarityConc_space (uD B h₀ τ z : ℝ)
    {hq : 0 < τ + (h₀ / 2) ^ 2} :
    HasDerivAt (deriv (dirichletSimilarityConc uD B h₀ τ))
      (-(B * z * Real.exp (-(z / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2))) ^ 2)) /
        (2 * Real.sqrt Real.pi * Real.sqrt (τ + (h₀ / 2) ^ 2) ^ 3)) z := by
  set s := Real.sqrt (τ + (h₀ / 2) ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfun : deriv (dirichletSimilarityConc uD B h₀ τ) =
      fun y ↦ B * Real.exp (-(y / (2 * s)) ^ 2) / (Real.sqrt Real.pi * s) :=
    funext fun y ↦ (hasDerivAt_dirichletSimilarityConc_space uD B h₀ τ y (hq := hq)).deriv
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ y / (2 * s)) (1 / (2 * s)) z := by
    simpa using (hasDerivAt_id z).div_const (2 * s)
  have harg : HasDerivAt (fun y : ℝ ↦ -(y / (2 * s)) ^ 2)
      (-(2 * (z / (2 * s)) ^ (2 - 1) * (1 / (2 * s)))) z :=
    (hlin.pow 2).neg
  have hexp :
      HasDerivAt (fun y : ℝ ↦ B * Real.exp (-(y / (2 * s)) ^ 2) / (Real.sqrt Real.pi * s))
        (B * (Real.exp (-(z / (2 * s)) ^ 2) * -(2 * (z / (2 * s)) ^ (2 - 1) * (1 / (2 * s)))) /
          (Real.sqrt Real.pi * s)) z :=
    (((Real.hasDerivAt_exp _).comp z harg).const_mul B).div_const (Real.sqrt Real.pi * s)
  refine hexp.congr_deriv ?_
  have hsub : (2 : ℕ) - 1 = 1 := rfl
  rw [hsub, pow_one]; field_simp [hs_ne, hpi_ne]

private lemma hasDerivAt_dirichletSimilarityConc_time (uD B h₀ τ z : ℝ)
    {hq : 0 < τ + (h₀ / 2) ^ 2} :
    HasDerivAt (fun r ↦ dirichletSimilarityConc uD B h₀ r z)
      (-(B * z * Real.exp (-(z / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2))) ^ 2)) /
        (2 * Real.sqrt Real.pi * Real.sqrt (τ + (h₀ / 2) ^ 2) ^ 3)) τ := by
  set s := Real.sqrt (τ + (h₀ / 2) ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hb : HasDerivAt (fun r : ℝ ↦ 2 * Real.sqrt (r + (h₀ / 2) ^ 2)) (1 / s) τ :=
    hasDerivAt_dirichletSimilarityBoundary hq
  have harg : HasDerivAt (fun r : ℝ ↦ z / (2 * Real.sqrt (r + (h₀ / 2) ^ 2)))
      (z * (-(1 / s) / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2)) ^ 2)) τ :=
    ((hb.inv (mul_ne_zero two_ne_zero hs_ne)).const_mul z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp [div_eq_mul_inv])
  have herf := (((TauCeti.Real.hasDerivAt_erf (z / (2 * s))).comp τ harg).const_mul
    B).const_add uD |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine herf.congr_deriv ?_; dsimp only [s]; field_simp [hs_ne, hpi_ne]

private lemma differentiableAt_uncurry_dirichletSimilarityConc {uD B h₀ : ℝ} (hh₀ : 0 < h₀)
    {p : ℝ × ℝ} (hp1 : 0 < p.1) :
    DifferentiableAt ℝ (Function.uncurry (dirichletSimilarityConc uD B h₀)) p := by
  have hq : 0 < p.1 + (h₀ / 2) ^ 2 := dirichletSimilarity_radicand_pos hh₀ hp1.le
  have hs_ne : 2 * Real.sqrt (p.1 + (h₀ / 2) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hq).ne'
  have hden : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 2 * Real.sqrt (q.1 + (h₀ / 2) ^ 2)) p :=
    ((Real.hasDerivAt_sqrt hq.ne').differentiableAt.comp p
      ((differentiableAt_fst (p := p)).add_const _)).const_mul 2
  have harg : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ q.2 / (2 * Real.sqrt (q.1 + (h₀ / 2) ^ 2))) p :=
    ((differentiableAt_snd (p := p)).mul (hden.inv hs_ne)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (div_eq_mul_inv _ _).symm)
  exact ((TauCeti.Real.differentiable_erf.differentiableAt.comp p harg).const_mul B).const_add uD

/-- The error-function similarity pair `(dirichletSimilarityConc, dirichletSimilarityBoundary)` is
an exact classical solution of `IsDirichletStefanSolution` for any $u_D > 0$, $A_0 > 0$,
$m_{\mathrm{ref}} > 0$, $T > 0$, $h_0 > 0$, and $L > 0$ with $h_0^2 + 4 T < L^2$. -/
theorem isDirichletStefanSolution_similarity
    {uD A₀ mref T h₀ L : ℝ} (huD : 0 < uD) (hA₀ : 0 < A₀) (hmref : 0 < mref)
    (hh₀ : 0 < h₀) (hL : 0 < L) (hLT : h₀ ^ 2 + 4 * T < L ^ 2) :
    let B := -uD / (TauCeti.Real.erf 1 + Real.exp (-1) / Real.sqrt Real.pi)
    IsDirichletStefanSolution uD A₀ mref T h₀ L
      (fun ζ ↦ mref * (uD + B * TauCeti.Real.erf 1 - 2 / (A₀ * ζ)))
      (fun z ↦ uD + B * TauCeti.Real.erf (z / h₀))
      (dirichletSimilarityConc uD B h₀) (dirichletSimilarityBoundary h₀) := by
  intro B
  have herf1 : 0 < TauCeti.Real.erf 1 := TauCeti.Real.erf_pos zero_lt_one
  have hD1_pos : 0 < TauCeti.Real.erf 1 + Real.exp (-1) / Real.sqrt Real.pi := by positivity
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [isDirichletStefanSolution_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hh₀, ?_⟩
  · intro p ⟨hp1, _⟩
    have hq := dirichletSimilarity_radicand_pos hh₀ hp1.1.le
    have ht := hasDerivAt_dirichletSimilarityConc_time uD B h₀ p.1 p.2 (hq := hq)
    have hz := hasDerivAt_dirichletSimilarityConc_space uD B h₀ p.1 p.2 (hq := hq)
    have hzz := hasDerivAt_deriv_dirichletSimilarityConc_space uD B h₀ p.1 p.2 (hq := hq)
    exact ⟨ht.differentiableAt, hz.differentiableAt, hzz.differentiableAt,
      by rw [ht.deriv, hzz.deriv, sub_self]⟩
  · intro τ ⟨hτ0, _⟩
    have hq := dirichletSimilarity_radicand_pos hh₀ hτ0.le
    exact ⟨(hasDerivAt_dirichletSimilarityBoundary hq).differentiableAt,
      (hasDerivAt_dirichletSimilarityConc_space uD B h₀ τ 0
        (hq := hq)).differentiableAt.differentiableWithinAt,
      (hasDerivAt_dirichletSimilarityConc_space uD B h₀ τ
        (dirichletSimilarityBoundary h₀ τ) (hq := hq)).differentiableAt.differentiableWithinAt⟩
  · intro τ _; simp [dirichletSimilarityConc_apply, TauCeti.Real.erf_zero]
  · intro τ ⟨hτ0, _⟩
    have hq := dirichletSimilarity_radicand_pos hh₀ hτ0.le
    set s := Real.sqrt (τ + (h₀ / 2) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
    have hh_pos : 0 < dirichletSimilarityBoundary h₀ τ := by
      simp only [dirichletSimilarityBoundary_apply]; positivity
    have hdiv : dirichletSimilarityBoundary h₀ τ / (2 * s) = 1 := by
      simp only [dirichletSimilarityBoundary_apply, s]; exact div_self (by positivity)
    have hdwh : derivWithin (dirichletSimilarityConc uD B h₀ τ)
        (Set.Icc 0 (dirichletSimilarityBoundary h₀ τ)) (dirichletSimilarityBoundary h₀ τ) =
        B * Real.exp (-1) / (Real.sqrt Real.pi * s) := by
      have h1 := (hasDerivAt_dirichletSimilarityConc_space uD B h₀ τ
        (dirichletSimilarityBoundary h₀ τ) (hq := hq)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hh_pos _ ⟨hh_pos.le, le_rfl⟩)
      rw [h1, hdiv, one_pow]
    rw [hdwh, (hasDerivAt_dirichletSimilarityBoundary hq).deriv, dirichletSimilarityConc_apply,
      show dirichletSimilarityBoundary h₀ τ / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2)) = 1 from hdiv]
    have hne : Real.exp (-1) + TauCeti.Real.erf 1 * Real.sqrt Real.pi ≠ 0 := by positivity
    dsimp only [B, s]; field_simp [hs_pos.ne', hpi_ne, hD1_pos.ne', hne]; ring
  · intro τ ⟨hτ0, _⟩
    have hq := dirichletSimilarity_radicand_pos hh₀ hτ0.le
    set s := Real.sqrt (τ + (h₀ / 2) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
    rw [(hasDerivAt_dirichletSimilarityBoundary hq).deriv, dirichletSimilarityConc_apply]
    have hdiv : dirichletSimilarityBoundary h₀ τ / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2)) = 1 := by
      simp only [dirichletSimilarityBoundary_apply]; exact div_self (by positivity)
    rw [hdiv]; simp only [dirichletSimilarityBoundary_apply]
    change 1 / s = A₀ * (uD + B * TauCeti.Real.erf 1 -
      mref * (uD + B * TauCeti.Real.erf 1 - 2 / (A₀ * (2 * s))) / mref)
    field_simp [hA₀.ne', hmref.ne', hs_pos.ne']; ring
  · intro z _
    simp only [dirichletSimilarityConc_apply, zero_add, Real.sqrt_sq (half_pos hh₀).le]
    rw [show 2 * (h₀ / 2) = h₀ by ring]
  · simp only [dirichletSimilarityBoundary_apply, zero_add, Real.sqrt_sq (half_pos hh₀).le]; ring
  · intro τ ⟨hτ0, hτT⟩
    simp only [dirichletSimilarityBoundary_apply]
    refine ⟨?_, ?_⟩
    · have hlt : h₀ / 2 < Real.sqrt (τ + (h₀ / 2) ^ 2) := by
        rw [← Real.sqrt_sq (half_pos hh₀).le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [Real.sq_sqrt (sq_nonneg (h₀ / 2))])
      linarith
    · have hsq_lt : (2 * Real.sqrt (τ + (h₀ / 2) ^ 2)) ^ 2 < L ^ 2 := by
        have hq := dirichletSimilarity_radicand_pos hh₀ hτ0.le
        calc (2 * Real.sqrt (τ + (h₀ / 2) ^ 2)) ^ 2
            = 4 * (Real.sqrt (τ + (h₀ / 2) ^ 2)) ^ 2 := by ring
          _ = 4 * (τ + (h₀ / 2) ^ 2) := by rw [Real.sq_sqrt hq.le]
          _ = h₀ ^ 2 + 4 * τ := by ring
          _ < h₀ ^ 2 + 4 * T := by linarith
          _ < L ^ 2 := hLT
      nlinarith [Real.sqrt_nonneg (τ + (h₀ / 2) ^ 2)]

/-- Comprehensive intended-domain non-vacuity witness for `IsDirichletStefanSolution` and
`IsFixedDomainDirichletStefanSolution`: for all $u_D, A_0, m_{\mathrm{ref}}, T, h_0, L > 0$ with
$h_0^2 + 4 T < L^2$, the error-function similarity profile inhabits a nonempty domain $Q_h(T)$ with
strictly positive front concentration $u(\tau, h(\tau)) > 0$, satisfies
`IsDirichletStefanSolution`, joint Fréchet differentiability,
`IsFixedDomainDirichletStefanSolution` via `landauProfile`, and the total-mass flux rate
$M'(\tau_0) = -\partial_z u(\tau_0, 0)$ on $(0, T)$. -/
theorem dirichletStefan_joint_witness
    {uD A₀ mref T h₀ L : ℝ} (huD : 0 < uD) (hA₀ : 0 < A₀) (hmref : 0 < mref)
    (hT : 0 < T) (hh₀ : 0 < h₀) (hL : 0 < L) (hLT : h₀ ^ 2 + 4 * T < L ^ 2) :
    let B := -uD / (TauCeti.Real.erf 1 + Real.exp (-1) / Real.sqrt Real.pi)
    let σ := fun ζ ↦ mref * (uD + B * TauCeti.Real.erf 1 - 2 / (A₀ * ζ))
    let u₀ := fun z ↦ uD + B * TauCeti.Real.erf (z / h₀)
    let u := dirichletSimilarityConc uD B h₀
    let h := dirichletSimilarityBoundary h₀
    (T / 2, h₀ / 2) ∈ noncylindricalDomain h T ∧
      (∀ τ ∈ Set.Ioo 0 T, 0 < u τ (h τ)) ∧
      IsDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ u h ∧
      (∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p) ∧
      IsFixedDomainDirichletStefanSolution uD A₀ mref T h₀ L σ u₀ (landauProfile u h) h ∧
      (∀ τ₀ ∈ Set.Ioo 0 T,
        HasDerivAt (totalMass u h) (-derivWithin (u τ₀) (Set.Icc 0 (h τ₀)) 0) τ₀) := by
  intro B σ u₀ u h
  have herf1 : 0 < TauCeti.Real.erf 1 := TauCeti.Real.erf_pos zero_lt_one
  have hD1_pos : 0 < TauCeti.Real.erf 1 + Real.exp (-1) / Real.sqrt Real.pi := by positivity
  have hsol := isDirichletStefanSolution_similarity huD hA₀ hmref hh₀ hL hLT
  have hsol' := isDirichletStefanSolution_iff.mp hsol
  have hmem : (T / 2, h₀ / 2) ∈ noncylindricalDomain h T := by
    simp only [mem_noncylindricalDomain, Set.mem_Ioo]
    exact ⟨⟨half_pos hT, half_lt_self hT⟩, half_pos hh₀,
      by linarith [half_lt_self hh₀, (hsol'.2.2.2.2.2.2.2.2 (T / 2) ⟨half_pos hT,
        half_lt_self hT⟩).1]⟩
  have hu_front_pos : ∀ τ ∈ Set.Ioo 0 T, 0 < u τ (h τ) := by
    intro τ ⟨hτ0, _⟩
    have hq := dirichletSimilarity_radicand_pos hh₀ hτ0.le
    have hdiv : h τ / (2 * Real.sqrt (τ + (h₀ / 2) ^ 2)) = 1 := by
      simp only [h, dirichletSimilarityBoundary_apply]; exact div_self (by positivity)
    simp only [u, dirichletSimilarityConc_apply, hdiv]
    have hne : TauCeti.Real.erf 1 * Real.sqrt Real.pi + Real.exp (-1) ≠ 0 := by positivity
    have heq : uD + B * TauCeti.Real.erf 1 =
        uD * (Real.exp (-1) / Real.sqrt Real.pi) /
          (TauCeti.Real.erf 1 + Real.exp (-1) / Real.sqrt Real.pi) := by
      dsimp only [B]; field_simp [hD1_pos.ne', hne]; ring
    rw [heq]; positivity
  have hdiff : ∀ p ∈ noncylindricalDomain h T, DifferentiableAt ℝ (Function.uncurry u) p :=
    fun p ⟨hp1, _⟩ ↦ differentiableAt_uncurry_dirichletSimilarityConc hh₀ hp1.1
  refine ⟨hmem, hu_front_pos, hsol, hdiff,
    (isDirichletStefanSolution_iff_isFixedDomainDirichletStefanSolution hdiff).mp hsol, ?_⟩
  intro τ₀ hτ₀
  set δ : ℝ := min (τ₀ / 2) ((T - τ₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hτ₀.1) (half_pos (sub_pos.mpr hτ₀.2))
  have hrect : ∀ τ ∈ Set.Icc (τ₀ - δ) (τ₀ + δ), τ ∈ Set.Ioo 0 T := fun τ ⟨h1, h2⟩ ↦
    ⟨by linarith [min_le_left (τ₀ / 2) ((T - τ₀) / 2), hτ₀.1],
     by linarith [min_le_right (τ₀ / 2) ((T - τ₀) / 2), hτ₀.2]⟩
  have hrad_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 + (h₀ / 2) ^ 2)
      (Set.Icc 0 L ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)) :=
        (continuous_snd.add continuous_const).continuousOn
  have hden_cont : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * Real.sqrt (p.2 + (h₀ / 2) ^ 2))
      (Set.Icc 0 L ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)) := continuousOn_const.mul hrad_cont.sqrt
  have hden_ne : ∀ p ∈ Set.Icc 0 L ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ),
      2 * Real.sqrt (p.2 + (h₀ / 2) ^ 2) ≠ 0 := fun p hp ↦
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr
      (dirichletSimilarity_radicand_pos hh₀ (hrect p.2 hp.2).1.le)).ne'
  have harg_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ p.1 / (2 * Real.sqrt (p.2 + (h₀ / 2) ^ 2)))
      (Set.Icc 0 L ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)) :=
        continuous_fst.continuousOn.div hden_cont hden_ne
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1)
      (Set.Icc 0 L ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)) :=
    continuousOn_const.add
      (continuousOn_const.mul (TauCeti.Real.continuous_erf.comp_continuousOn harg_cont))
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.1) p.2)
      (Set.Icc 0 L ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)) := by
    have hformula : ContinuousOn
        (fun p : ℝ × ℝ ↦ -(B * p.1 * Real.exp
          (-(p.1 / (2 * Real.sqrt (p.2 + (h₀ / 2) ^ 2))) ^ 2)) /
          (2 * Real.sqrt Real.pi * Real.sqrt (p.2 + (h₀ / 2) ^ 2) ^ 3))
        (Set.Icc 0 L ×ˢ Set.Icc (τ₀ - δ) (τ₀ + δ)) := by
      refine ((((continuousOn_const.mul continuous_fst.continuousOn).mul
        (Real.continuous_exp.comp_continuousOn (harg_cont.pow 2).neg)).neg).div
        (continuousOn_const.mul ((hrad_cont.sqrt).pow 3)) ?_)
      intro p hp
      have hs_pos : 0 < Real.sqrt (p.2 + (h₀ / 2) ^ 2) :=
        Real.sqrt_pos.mpr (dirichletSimilarity_radicand_pos hh₀ (hrect p.2 hp.2).1.le)
      positivity
    refine hformula.congr fun p hp ↦ ?_
    exact (hasDerivAt_dirichletSimilarityConc_time uD B h₀ p.2 p.1
      (hq := dirichletSimilarity_radicand_pos hh₀ (hrect p.2 hp.2).1.le)).deriv
  have hhτ₀_pos : 0 < h τ₀ := hh₀.trans (hsol'.2.2.2.2.2.2.2.2 τ₀ hτ₀).1
  have hux_cont : ContinuousOn (derivWithin (u τ₀) (Set.Icc 0 (h τ₀))) (Set.Icc 0 (h τ₀)) := by
    have hq := dirichletSimilarity_radicand_pos hh₀ hτ₀.1.le
    have harg_x : Continuous (fun z : ℝ ↦ z / (2 * Real.sqrt (τ₀ + (h₀ / 2) ^ 2))) :=
      continuous_id.div_const _
    have hux_f : Continuous (fun z : ℝ ↦
        B * Real.exp (-(z / (2 * Real.sqrt (τ₀ + (h₀ / 2) ^ 2))) ^ 2) /
          (Real.sqrt Real.pi * Real.sqrt (τ₀ + (h₀ / 2) ^ 2))) :=
      ((continuous_const.mul (Real.continuous_exp.comp (harg_x.pow 2).neg)).div_const _)
    refine hux_f.continuousOn.congr fun z hz ↦ ?_
    exact (hasDerivAt_dirichletSimilarityConc_space uD B h₀ τ₀ z
      (hq := hq)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hhτ₀_pos z hz)
  exact hasDerivAt_totalMass_of_isDirichletStefanSolution hsol hτ₀ hδ hu_cont hut_cont
    (fun z _ τ hτ ↦ (hasDerivAt_dirichletSimilarityConc_time uD B h₀ τ z
      (hq := dirichletSimilarity_radicand_pos hh₀ (hrect τ hτ).1.le)).differentiableAt)
    (fun τ hτ ↦ ⟨(hh₀.trans (hsol'.2.2.2.2.2.2.2.2 τ (hrect τ hτ)).1).le,
      (hsol'.2.2.2.2.2.2.2.2 τ (hrect τ hτ)).2.le⟩) hux_cont

end DirichletSimilarityWitness

end Papers.arxiv_2305_08520
