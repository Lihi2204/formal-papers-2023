module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Dessole, Marta Gatto,
Davide Poggiali, Francesca Tedeschi, "Exact sinogram: an analytical approach to
the Radon transform of phantoms", arXiv:2302.06283 (v1),
https://arxiv.org/abs/2302.06283v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06283/README.md. -/

public import PaperLib.Analysis.RadonTransform.CharacteristicChord
public import Papers.arxiv_2302_06283.Sinogram

/-!
# Analytical Radon Transform for Phantoms of Ellipses

This module formalizes the analytical Radon transform (exact sinogram) for single planar ellipse
phantoms from Section 2 of Monica Dessole, Marta Gatto, Davide Poggiali, and Francesca Tedeschi,
*Exact sinogram: an analytical approach to the Radon transform of phantoms* (`arXiv:2302.06283v1`,
`ArticoloJOSS.tex`):

1. **Six-parameter planar ellipses and piecewise constant attenuations**: the closed ellipse region
   `ellipseRegion`, the piecewise attenuation function `ellipseAttenuation` matching the paper's
   roto-translated inequality $\hat{x}^2 / a^2 + \hat{y}^2 / b^2 \le 1$, the closed-form formula
   `analyticalEllipseSinogram` matching `\eqref{eq:radon_ellipse}`, and the structured six-parameter
   phantom type `EllipsePhantom`.
2. **Line--ellipse intersections and chord-distance derivation**: explicit arc-length entry and exit
   parameters `ellipseSinogramEntryParam` and `ellipseSinogramExitParam` along the sinogram line
   $l_{t, \theta}$, the planar intersection points `ellipseSinogramEntryPoint` and
   `ellipseSinogramExitPoint`, exact chord-interval and empty-slice preimage characterizations, and
   the Euclidean entry-to-exit chord-distance formula.
3. **Exact analytical Radon transform and mass identities**: parameter-level and structured proofs
   that `radonSinogram` of an ellipse attenuation function equals `analyticalEllipseSinogram`
   (`radonSinogram_ellipseAttenuation`, `radonSinogram_ellipsePhantom`), the entry/exit Euclidean
   chord-distance identity `radonSinogram_ellipsePhantom_eq_mul_dist`, compact support, plane and
   unconditional line Lebesgue integrability, total mass identities $\delta \pi a b$, and sharpness
   of semi-axis positivity.

## Main declarations

- `Papers.arxiv_2302_06283.ellipseRegion`, `Papers.arxiv_2302_06283.ellipseAttenuation`,
  `Papers.arxiv_2302_06283.analyticalEllipseSinogram`,
  `Papers.arxiv_2302_06283.EllipsePhantom`: parameter-level and structured six-parameter planar
  ellipse regions, constant interior attenuations, and analytical sinograms.
- `Papers.arxiv_2302_06283.ellipseSinogramEntryParam`,
  `Papers.arxiv_2302_06283.ellipseSinogramExitParam`,
  `Papers.arxiv_2302_06283.ellipseSinogramEntryPoint`,
  `Papers.arxiv_2302_06283.ellipseSinogramExitPoint`,
  `Papers.arxiv_2302_06283.preimage_sinogramLinePoint_ellipseRegion_of_sq_le`,
  `Papers.arxiv_2302_06283.preimage_sinogramLinePoint_ellipseRegion_of_lt_sq`,
  `Papers.arxiv_2302_06283.ellipseSinogramEntryPoint_eq_one_of_sq_le`,
  `Papers.arxiv_2302_06283.ellipseSinogramExitPoint_eq_one_of_sq_le`,
  `Papers.arxiv_2302_06283.dist_ellipseSinogramExitPoint_entryPoint`: line--ellipse intersection
  points, exact boundary equations, chord parameter intervals, and Euclidean chord length.
- `Papers.arxiv_2302_06283.radonSinogram_ellipseAttenuation`,
  `Papers.arxiv_2302_06283.radonSinogram_ellipsePhantom`,
  `Papers.arxiv_2302_06283.radonSinogram_ellipsePhantom_eq_mul_dist`,
  `Papers.arxiv_2302_06283.integrable_ellipsePhantom_attenuation`,
  `Papers.arxiv_2302_06283.integrable_sinogramLinePoint_ellipsePhantom`,
  `Papers.arxiv_2302_06283.integral_radonSinogram_ellipsePhantom`: exact analytical Radon
  transform of an ellipse phantom, chord-distance representation, integrability, and area mass
  $\delta \pi a b$.

## Source correspondence

From `ArticoloJOSS.tex` (`arXiv:2302.06283v1`, Section 2):
- Lines 110--120 (`\begin{phm}[Phantom of ellipses]`, six-parameter ellipse and $f_\varepsilon$):
  `ellipseRegion`, `ellipseRegion_def`, `mem_ellipseRegion_iff`,
  `ellipseRegion_eq_preimage_planarCenteredEllipse`, `isClosed_ellipseRegion`,
  `measurableSet_ellipseRegion`, `isCompact_ellipseRegion`, `center_mem_ellipseRegion`,
  `volume_ellipseRegion`, `ellipseAttenuation`, `ellipseAttenuation_def`,
  `ellipseAttenuation_apply`, `ellipseAttenuation_of_le`, `ellipseAttenuation_of_gt`,
  `ellipseAttenuation_of_mem`, `ellipseAttenuation_of_notMem`,
  `ellipseAttenuation_eq_figureAttenuation`, `ellipseAttenuation_eq_indicator_planarRotoTranslate`,
  `hasCompactSupport_ellipseAttenuation`, `integrable_ellipseAttenuation`,
  `integral_ellipseAttenuation`, `EllipsePhantom`, `EllipsePhantom.region`,
  `EllipsePhantom.region_def`, `EllipsePhantom.region_eq`, `EllipsePhantom.mem_region_iff`,
  `EllipsePhantom.attenuation`, `EllipsePhantom.attenuation_def`,
  `EllipsePhantom.attenuation_apply`.
- Lines 121--128 (`\label{eq:radon_ellipse}`, line--ellipse intersections, chord distance, and
  analytical sinogram $Rf_\varepsilon(t, \theta)$): `analyticalEllipseSinogram`,
  `analyticalEllipseSinogram_def`, `analyticalEllipseSinogram_of_sq_le`,
  `analyticalEllipseSinogram_of_lt_sq`, `analyticalEllipseSinogram_eq_planarEllipseRadonProfile`,
  `EllipsePhantom.analyticalSinogram`, `EllipsePhantom.analyticalSinogram_def`,
  `EllipsePhantom.analyticalSinogram_apply`, `ellipseSinogramEntryParam`,
  `ellipseSinogramEntryParam_def`, `ellipseSinogramEntryParam_apply`, `ellipseSinogramExitParam`,
  `ellipseSinogramExitParam_def`, `ellipseSinogramExitParam_apply`, `ellipseSinogramEntryPoint`,
  `ellipseSinogramEntryPoint_def`, `ellipseSinogramEntryPoint_apply`, `ellipseSinogramExitPoint`,
  `ellipseSinogramExitPoint_def`, `ellipseSinogramExitPoint_apply`, `EllipsePhantom.entryParam`,
  `EllipsePhantom.entryParam_def`, `EllipsePhantom.entryParam_apply`, `EllipsePhantom.exitParam`,
  `EllipsePhantom.exitParam_def`, `EllipsePhantom.exitParam_apply`, `EllipsePhantom.entryPoint`,
  `EllipsePhantom.entryPoint_def`, `EllipsePhantom.entryPoint_apply`, `EllipsePhantom.exitPoint`,
  `EllipsePhantom.exitPoint_def`, `EllipsePhantom.exitPoint_apply`,
  `ellipseSinogramExitParam_sub_entryParam`, `ellipseSinogramEntryParam_le_exitParam`,
  `EllipsePhantom.exitParam_sub_entryParam`, `EllipsePhantom.entryParam_le_exitParam`,
  `preimage_sinogramLinePoint_ellipseRegion_of_sq_le`,
  `preimage_sinogramLinePoint_ellipseRegion_of_lt_sq`,
  `ellipseSinogramEntryPoint_mem_inter_of_sq_le`, `ellipseSinogramExitPoint_mem_inter_of_sq_le`,
  `ellipseSinogramEntryPoint_eq_one_of_sq_le`, `ellipseSinogramExitPoint_eq_one_of_sq_le`,
  `dist_ellipseSinogramExitPoint_entryPoint`, `EllipsePhantom.preimage_sinogramLinePoint_of_sq_le`,
  `EllipsePhantom.preimage_sinogramLinePoint_of_lt_sq`,
  `EllipsePhantom.entryPoint_mem_inter_of_sq_le`, `EllipsePhantom.exitPoint_mem_inter_of_sq_le`,
  `EllipsePhantom.entryPoint_eq_one_of_sq_le`, `EllipsePhantom.exitPoint_eq_one_of_sq_le`,
  `EllipsePhantom.dist_exitPoint_entryPoint`, `integrable_sinogramLinePoint_ellipseAttenuation`,
  `radonSinogram_ellipseAttenuation_eq_mul_dist`, `radonSinogram_ellipseAttenuation`,
  `radonSinogram_ellipseAttenuation_self`, `radonSinogram_ellipseAttenuation_neg_one_ne`,
  `isClosed_ellipsePhantom_region`, `measurableSet_ellipsePhantom_region`,
  `isCompact_ellipsePhantom_region`, `center_mem_ellipsePhantom_region`,
  `volume_ellipsePhantom_region`, `hasCompactSupport_ellipsePhantom_attenuation`,
  `integrable_ellipsePhantom_attenuation`, `integral_ellipsePhantom_attenuation`,
  `integrable_sinogramLinePoint_ellipsePhantom`, `radonSinogram_ellipsePhantom`,
  `radonSinogram_ellipsePhantom_eq_mul_dist`, `hasCompactSupport_radonSinogram_ellipsePhantom`,
  `integrable_radonSinogram_ellipsePhantom`, `integral_radonSinogram_ellipsePhantom`,
  `integral_analyticalSinogram_ellipsePhantom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06283

open MeasureTheory

section EllipsePhantomDefs

/-- Closed planar region
$\{(x, y) \in \mathbb{R} \times \mathbb{R} \mid \hat{x}^2 / a^2 + \hat{y}^2 / b^2 \le 1\}$
enclosed by the ellipse with semi-axes $a, b$, center $(x_0, y_0)$, and rotation angle $\varphi$
with respect to the $x$-axis. -/
noncomputable def ellipseRegion (a b x₀ y₀ φ : ℝ) : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ |
    rotoTranslatedX x₀ y₀ φ xy ^ 2 / a ^ 2 + rotoTranslatedY x₀ y₀ φ xy ^ 2 / b ^ 2 ≤ 1}
/-- Definitional unfolding of `Papers.arxiv_2302_06283.ellipseRegion`. -/
lemma ellipseRegion_def (a b x₀ y₀ φ : ℝ) :
    ellipseRegion a b x₀ y₀ φ =
      {xy : ℝ × ℝ |
        rotoTranslatedX x₀ y₀ φ xy ^ 2 / a ^ 2 + rotoTranslatedY x₀ y₀ φ xy ^ 2 / b ^ 2 ≤ 1} := rfl
/-- Membership characterization for `Papers.arxiv_2302_06283.ellipseRegion`. -/
@[simp, grind =] theorem mem_ellipseRegion_iff {a b x₀ y₀ φ : ℝ} {xy : ℝ × ℝ} :
    xy ∈ ellipseRegion a b x₀ y₀ φ ↔
      rotoTranslatedX x₀ y₀ φ xy ^ 2 / a ^ 2 + rotoTranslatedY x₀ y₀ φ xy ^ 2 / b ^ 2 ≤ 1 := Iff.rfl

/-- Identification of `ellipseRegion a b x₀ y₀ φ` as the preimage of
`MeasureTheory.planarCenteredEllipse a b` under `MeasureTheory.planarRotoTranslate x₀ y₀ φ`. -/
theorem ellipseRegion_eq_preimage_planarCenteredEllipse (a b x₀ y₀ φ : ℝ) :
    ellipseRegion a b x₀ y₀ φ = planarRotoTranslate x₀ y₀ φ ⁻¹' planarCenteredEllipse a b := by
  ext xy
  simp only [mem_ellipseRegion_iff, Set.mem_preimage, mem_planarCenteredEllipse_iff,
    ← rotoTranslatedPair_eq_planarRotoTranslate]

/-- Every planar ellipse region `ellipseRegion a b x₀ y₀ φ` is closed in
$\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_ellipseRegion (a b x₀ y₀ φ : ℝ) : IsClosed (ellipseRegion a b x₀ y₀ φ) := by
  rw [ellipseRegion_eq_preimage_planarCenteredEllipse]
  exact (isClosed_planarCenteredEllipse a b).preimage (continuous_planarRotoTranslate x₀ y₀ φ)

/-- Every planar ellipse region `ellipseRegion a b x₀ y₀ φ` is Borel measurable in
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_ellipseRegion (a b x₀ y₀ φ : ℝ) :
    MeasurableSet (ellipseRegion a b x₀ y₀ φ) :=
  (isClosed_ellipseRegion a b x₀ y₀ φ).measurableSet

/-- For $a > 0$ and $b > 0$, `ellipseRegion a b x₀ y₀ φ` is compact in
$\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_ellipseRegion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ φ : ℝ) :
    IsCompact (ellipseRegion a b x₀ y₀ φ) := by
  rw [ellipseRegion_eq_preimage_planarCenteredEllipse]
  exact (planarRotoTranslateHomeomorph x₀ y₀ φ).isCompact_preimage.mpr
    (isCompact_planarCenteredEllipse ha hb)

/-- The center $(x_0, y_0)$ belongs to `ellipseRegion a b x₀ y₀ φ` for all parameters
$a, b, x_0, y_0, \varphi \in \mathbb{R}$. -/
theorem center_mem_ellipseRegion (a b x₀ y₀ φ : ℝ) : (x₀, y₀) ∈ ellipseRegion a b x₀ y₀ φ := by
  rw [mem_ellipseRegion_iff, rotoTranslatedX_mk, rotoTranslatedY_mk]
  norm_num

/-- Two-dimensional Lebesgue volume $\mathrm{vol}(\mathrm{ellipseRegion}\;a\;b\;x_0\;y_0\;\varphi)
= \pi a b$ for $a > 0$ and $b > 0$. -/
theorem volume_ellipseRegion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ φ : ℝ) :
    volume (ellipseRegion a b x₀ y₀ φ) = ENNReal.ofReal (Real.pi * a * b) := by
  rw [ellipseRegion_eq_preimage_planarCenteredEllipse,
    (measurePreserving_planarRotoTranslate x₀ y₀ φ).measure_preimage
      (measurableSet_planarCenteredEllipse a b).nullMeasurableSet,
    volume_planarCenteredEllipse ha hb]

/-- Piecewise constant attenuation function $f_\varepsilon(x, y)$ of an ellipse phantom, taking
value $\delta$ when $\hat{x}^2 / a^2 + \hat{y}^2 / b^2 \le 1$ and $0$ otherwise. -/
noncomputable def ellipseAttenuation (a b x₀ y₀ φ δ : ℝ) (xy : ℝ × ℝ) : ℝ :=
  if rotoTranslatedX x₀ y₀ φ xy ^ 2 / a ^ 2 + rotoTranslatedY x₀ y₀ φ xy ^ 2 / b ^ 2 ≤ 1 then δ
  else 0
/-- Function-level unfolding of `Papers.arxiv_2302_06283.ellipseAttenuation`. -/
lemma ellipseAttenuation_def (a b x₀ y₀ φ δ : ℝ) :
    ellipseAttenuation a b x₀ y₀ φ δ = fun xy : ℝ × ℝ ↦
      if rotoTranslatedX x₀ y₀ φ xy ^ 2 / a ^ 2 +
          rotoTranslatedY x₀ y₀ φ xy ^ 2 / b ^ 2 ≤ 1 then δ else 0 := rfl
/-- Pointwise piecewise formula for `Papers.arxiv_2302_06283.ellipseAttenuation`. -/
@[grind =] theorem ellipseAttenuation_apply (a b x₀ y₀ φ δ : ℝ) (xy : ℝ × ℝ) :
    ellipseAttenuation a b x₀ y₀ φ δ xy =
      if rotoTranslatedX x₀ y₀ φ xy ^ 2 / a ^ 2 +
          rotoTranslatedY x₀ y₀ φ xy ^ 2 / b ^ 2 ≤ 1 then δ else 0 := rfl

/-- Inside the ellipse inequality $\hat{x}^2 / a^2 + \hat{y}^2 / b^2 \le 1$, `ellipseAttenuation`
evaluates to $\delta$. -/
theorem ellipseAttenuation_of_le {a b x₀ y₀ φ : ℝ} (δ : ℝ) {xy : ℝ × ℝ}
    (h : rotoTranslatedX x₀ y₀ φ xy ^ 2 / a ^ 2 + rotoTranslatedY x₀ y₀ φ xy ^ 2 / b ^ 2 ≤ 1) :
    ellipseAttenuation a b x₀ y₀ φ δ xy = δ := by
  rw [ellipseAttenuation_apply]
  simp only [h, ↓reduceIte]

/-- Outside the ellipse inequality ($1 < \hat{x}^2 / a^2 + \hat{y}^2 / b^2$), `ellipseAttenuation`
evaluates to $0$. -/
theorem ellipseAttenuation_of_gt {a b x₀ y₀ φ : ℝ} (δ : ℝ) {xy : ℝ × ℝ}
    (h : 1 < rotoTranslatedX x₀ y₀ φ xy ^ 2 / a ^ 2 + rotoTranslatedY x₀ y₀ φ xy ^ 2 / b ^ 2) :
    ellipseAttenuation a b x₀ y₀ φ δ xy = 0 := by
  rw [ellipseAttenuation_apply]
  simp only [not_le_of_gt h, ↓reduceIte]

/-- At any point $xy \in \mathrm{ellipseRegion}\;a\;b\;x_0\;y_0\;\varphi$, `ellipseAttenuation`
evaluates to $\delta$. -/
theorem ellipseAttenuation_of_mem {a b x₀ y₀ φ : ℝ} (δ : ℝ) {xy : ℝ × ℝ}
    (h : xy ∈ ellipseRegion a b x₀ y₀ φ) :
    ellipseAttenuation a b x₀ y₀ φ δ xy = δ :=
  ellipseAttenuation_of_le δ h

/-- At any point $xy \notin \mathrm{ellipseRegion}\;a\;b\;x_0\;y_0\;\varphi$, `ellipseAttenuation`
evaluates to $0$. -/
theorem ellipseAttenuation_of_notMem {a b x₀ y₀ φ : ℝ} (δ : ℝ) {xy : ℝ × ℝ}
    (h : xy ∉ ellipseRegion a b x₀ y₀ φ) :
    ellipseAttenuation a b x₀ y₀ φ δ xy = 0 := by
  rw [mem_ellipseRegion_iff] at h
  rw [ellipseAttenuation_apply]
  simp only [h, ↓reduceIte]

/-- Identification of `ellipseAttenuation` with `figureAttenuation` on `ellipseRegion`. -/
theorem ellipseAttenuation_eq_figureAttenuation (a b x₀ y₀ φ δ : ℝ) :
    ellipseAttenuation a b x₀ y₀ φ δ = figureAttenuation (ellipseRegion a b x₀ y₀ φ) δ := by
  ext xy
  by_cases h : xy ∈ ellipseRegion a b x₀ y₀ φ
  · rw [ellipseAttenuation_of_mem δ h, figureAttenuation_of_mem δ h]
  · rw [ellipseAttenuation_of_notMem δ h, figureAttenuation_of_notMem δ h]

/-- Representation of `ellipseAttenuation` as the centered-ellipse indicator composed with
`MeasureTheory.planarRotoTranslate`. -/
theorem ellipseAttenuation_eq_indicator_planarRotoTranslate (a b x₀ y₀ φ δ : ℝ) :
    ellipseAttenuation a b x₀ y₀ φ δ =
      fun xy ↦
        Set.indicator (planarCenteredEllipse a b) (fun _ ↦ δ) (planarRotoTranslate x₀ y₀ φ xy) := by
  rw [ellipseAttenuation_eq_figureAttenuation, figureAttenuation_def,
    ellipseRegion_eq_preimage_planarCenteredEllipse]
  rfl

/-- For $a > 0$ and $b > 0$, `ellipseAttenuation a b x₀ y₀ φ δ` has compact support on
$\mathbb{R} \times \mathbb{R}$. -/
theorem hasCompactSupport_ellipseAttenuation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ φ δ : ℝ) :
    HasCompactSupport (ellipseAttenuation a b x₀ y₀ φ δ) := by
  rw [ellipseAttenuation_eq_figureAttenuation, figureAttenuation_def]
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_ellipseRegion ha hb x₀ y₀ φ)
    Set.support_indicator_subset

/-- For $a > 0$ and $b > 0$, `ellipseAttenuation a b x₀ y₀ φ δ` is Lebesgue integrable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_ellipseAttenuation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ φ δ : ℝ) :
    Integrable (ellipseAttenuation a b x₀ y₀ φ δ) volume := by
  rw [ellipseAttenuation_eq_indicator_planarRotoTranslate, integrable_comp_planarRotoTranslate_iff]
  exact integrable_indicator_planarCenteredEllipse ha hb δ

/-- Two-dimensional planar integral $\iint_{\mathbb{R}^2} f_\varepsilon(x, y)\,dx\,dy =
\delta \pi a b$ for $a > 0$ and $b > 0$. -/
theorem integral_ellipseAttenuation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ φ δ : ℝ) :
    (∫ xy : ℝ × ℝ, ellipseAttenuation a b x₀ y₀ φ δ xy) = δ * Real.pi * a * b := by
  simp_rw [congr_fun (ellipseAttenuation_eq_indicator_planarRotoTranslate a b x₀ y₀ φ δ)]
  rw [integral_comp_planarRotoTranslate, integral_indicator_planarCenteredEllipse ha hb δ]

/-- Closed-form analytical sinogram formula $Rf_\varepsilon(t, \theta)$ of an ellipse with
semi-axes $a, b$, center $(x_0, y_0)$, rotation angle $\varphi$, and interior attenuation $\delta$,
evaluated at signed offset $t$ and projection angle $\theta$. -/
noncomputable def analyticalEllipseSinogram (a b x₀ y₀ φ δ t θ : ℝ) : ℝ :=
  if rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 then
    δ * (2 * a * b *
      Real.sqrt (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 -
        rotoTranslatedOffset x₀ y₀ t θ ^ 2) /
      (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2))
  else 0
/-- Definitional unfolding of `Papers.arxiv_2302_06283.analyticalEllipseSinogram`. -/
lemma analyticalEllipseSinogram_def (a b x₀ y₀ φ δ t θ : ℝ) :
    analyticalEllipseSinogram a b x₀ y₀ φ δ t θ =
      if rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
          b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
            a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 then
        δ * (2 * a * b *
          Real.sqrt (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
            a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 -
            rotoTranslatedOffset x₀ y₀ t θ ^ 2) /
          (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
            a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2))
      else 0 := rfl

/-- Evaluation of `analyticalEllipseSinogram` when $\hat{t}^2 \le b^2 \sin^2\hat{\theta} +
a^2 \cos^2\hat{\theta}$. -/
theorem analyticalEllipseSinogram_of_sq_le {a b x₀ y₀ φ δ t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    analyticalEllipseSinogram a b x₀ y₀ φ δ t θ =
      δ * (2 * a * b *
        Real.sqrt (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
          a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 -
          rotoTranslatedOffset x₀ y₀ t θ ^ 2) /
        (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
          a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2)) := by
  rw [analyticalEllipseSinogram_def]
  simp only [ht, ↓reduceIte]

/-- Vanishing of `analyticalEllipseSinogram` when $b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}
< \hat{t}^2$. -/
theorem analyticalEllipseSinogram_of_lt_sq {a b x₀ y₀ φ δ t θ : ℝ}
    (ht : b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 <
      rotoTranslatedOffset x₀ y₀ t θ ^ 2) :
    analyticalEllipseSinogram a b x₀ y₀ φ δ t θ = 0 := by
  rw [analyticalEllipseSinogram_def]
  simp only [not_le_of_gt ht, ↓reduceIte]

/-- Identification of `analyticalEllipseSinogram` with
`MeasureTheory.planarEllipseRadonProfile` evaluated at the roto-translated angle
$\hat{\theta} = \theta - \varphi$ and shifted offset
$\hat{t} = t - x_0\cos\theta - y_0\sin\theta$. -/
theorem analyticalEllipseSinogram_eq_planarEllipseRadonProfile (a b x₀ y₀ φ δ t θ : ℝ) :
    analyticalEllipseSinogram a b x₀ y₀ φ δ t θ =
      planarEllipseRadonProfile a b δ (rotoTranslatedAngle θ φ)
        (rotoTranslatedOffset x₀ y₀ t θ) := by
  rw [analyticalEllipseSinogram_def, planarEllipseRadonProfile_apply, planarEllipseDirSq_apply]

/-- Six-parameter planar ellipse phantom $\varepsilon = (a, b, x_0, y_0, \varphi, \delta)$ with
strictly positive semi-axes $a > 0$ and $b > 0$, center $(x_0, y_0)$, rotation angle $\varphi$ with
respect to the $x$-axis, and constant interior attenuation $\delta$. -/
@[ext]
structure EllipsePhantom where
  /-- First semi-axis $a$ of the ellipse along the local $\hat{x}$-axis. -/
  a : ℝ
  /-- Second semi-axis $b$ of the ellipse along the local $\hat{y}$-axis. -/
  b : ℝ
  /-- Horizontal coordinate $x_0$ of the ellipse center. -/
  x0 : ℝ
  /-- Vertical coordinate $y_0$ of the ellipse center. -/
  y0 : ℝ
  /-- Counterclockwise rotation angle $\varphi$ of the ellipse with respect to the $x$-axis. -/
  phi : ℝ
  /-- Constant attenuation value $\delta$ in the region inside the ellipse. -/
  delta : ℝ
  /-- Strict positivity $a > 0$ of the first semi-axis. -/
  a_pos : 0 < a
  /-- Strict positivity $b > 0$ of the second semi-axis. -/
  b_pos : 0 < b

/-- Closed planar ellipse region enclosed by `ε : EllipsePhantom`. -/
noncomputable def EllipsePhantom.region (ε : EllipsePhantom) : Set (ℝ × ℝ) :=
  ellipseRegion ε.a ε.b ε.x0 ε.y0 ε.phi
/-- Definitional unfolding of `Papers.arxiv_2302_06283.EllipsePhantom.region`. -/
lemma EllipsePhantom.region_def (ε : EllipsePhantom) :
    ε.region = ellipseRegion ε.a ε.b ε.x0 ε.y0 ε.phi := rfl
/-- Simp unfolding of `Papers.arxiv_2302_06283.EllipsePhantom.region` to
`Papers.arxiv_2302_06283.ellipseRegion`. -/
@[simp, grind =] theorem EllipsePhantom.region_eq (ε : EllipsePhantom) :
    ε.region = ellipseRegion ε.a ε.b ε.x0 ε.y0 ε.phi := rfl
/-- Membership characterization for `Papers.arxiv_2302_06283.EllipsePhantom.region`. -/
theorem EllipsePhantom.mem_region_iff {ε : EllipsePhantom} {xy : ℝ × ℝ} :
    xy ∈ ε.region ↔
      rotoTranslatedX ε.x0 ε.y0 ε.phi xy ^ 2 / ε.a ^ 2 +
        rotoTranslatedY ε.x0 ε.y0 ε.phi xy ^ 2 / ε.b ^ 2 ≤ 1 := Iff.rfl

/-- Planar attenuation function $f_\varepsilon : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ of
`ε : EllipsePhantom`. -/
noncomputable def EllipsePhantom.attenuation (ε : EllipsePhantom) : ℝ × ℝ → ℝ :=
  ellipseAttenuation ε.a ε.b ε.x0 ε.y0 ε.phi ε.delta
/-- Function-level unfolding of `Papers.arxiv_2302_06283.EllipsePhantom.attenuation`. -/
lemma EllipsePhantom.attenuation_def (ε : EllipsePhantom) :
    ε.attenuation = ellipseAttenuation ε.a ε.b ε.x0 ε.y0 ε.phi ε.delta := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.EllipsePhantom.attenuation`. -/
@[simp, grind =] theorem EllipsePhantom.attenuation_apply (ε : EllipsePhantom) (xy : ℝ × ℝ) :
    ε.attenuation xy = ellipseAttenuation ε.a ε.b ε.x0 ε.y0 ε.phi ε.delta xy := rfl

/-- Closed-form analytical sinogram $(t, \theta) \mapsto Rf_\varepsilon(t, \theta)$ of
`ε : EllipsePhantom`. -/
noncomputable def EllipsePhantom.analyticalSinogram (ε : EllipsePhantom) (t θ : ℝ) : ℝ :=
  analyticalEllipseSinogram ε.a ε.b ε.x0 ε.y0 ε.phi ε.delta t θ
/-- Function-level unfolding of
`Papers.arxiv_2302_06283.EllipsePhantom.analyticalSinogram`. -/
lemma EllipsePhantom.analyticalSinogram_def (ε : EllipsePhantom) :
    ε.analyticalSinogram = analyticalEllipseSinogram ε.a ε.b ε.x0 ε.y0 ε.phi ε.delta := rfl
/-- Pointwise evaluation of
`Papers.arxiv_2302_06283.EllipsePhantom.analyticalSinogram`. -/
@[simp, grind =] theorem EllipsePhantom.analyticalSinogram_apply (ε : EllipsePhantom) (t θ : ℝ) :
    ε.analyticalSinogram t θ = analyticalEllipseSinogram ε.a ε.b ε.x0 ε.y0 ε.phi ε.delta t θ := rfl

end EllipsePhantomDefs

section EllipseLineIntersections

/-- Shifted arc-length parameter along `sinogramLinePoint t θ` at which the sinogram line
$l_{t, \theta}$ enters `ellipseRegion a b x₀ y₀ φ`. -/
noncomputable def ellipseSinogramEntryParam (a b x₀ y₀ φ t θ : ℝ) : ℝ :=
  planarEllipseEntryParam a b (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) -
    x₀ * Real.sin θ + y₀ * Real.cos θ
/-- Function-level unfolding of `Papers.arxiv_2302_06283.ellipseSinogramEntryParam`. -/
lemma ellipseSinogramEntryParam_def (a b x₀ y₀ φ t : ℝ) :
    ellipseSinogramEntryParam a b x₀ y₀ φ t = fun θ : ℝ ↦
      planarEllipseEntryParam a b (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) -
        x₀ * Real.sin θ + y₀ * Real.cos θ := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.ellipseSinogramEntryParam`. -/
@[simp, grind =] theorem ellipseSinogramEntryParam_apply (a b x₀ y₀ φ t θ : ℝ) :
    ellipseSinogramEntryParam a b x₀ y₀ φ t θ =
      planarEllipseEntryParam a b (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) -
        x₀ * Real.sin θ + y₀ * Real.cos θ := rfl

/-- Shifted arc-length parameter along `sinogramLinePoint t θ` at which the sinogram line
$l_{t, \theta}$ exits `ellipseRegion a b x₀ y₀ φ`. -/
noncomputable def ellipseSinogramExitParam (a b x₀ y₀ φ t θ : ℝ) : ℝ :=
  planarEllipseExitParam a b (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) -
    x₀ * Real.sin θ + y₀ * Real.cos θ
/-- Function-level unfolding of `Papers.arxiv_2302_06283.ellipseSinogramExitParam`. -/
lemma ellipseSinogramExitParam_def (a b x₀ y₀ φ t : ℝ) :
    ellipseSinogramExitParam a b x₀ y₀ φ t = fun θ : ℝ ↦
      planarEllipseExitParam a b (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) -
        x₀ * Real.sin θ + y₀ * Real.cos θ := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.ellipseSinogramExitParam`. -/
@[simp, grind =] theorem ellipseSinogramExitParam_apply (a b x₀ y₀ φ t θ : ℝ) :
    ellipseSinogramExitParam a b x₀ y₀ φ t θ =
      planarEllipseExitParam a b (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) -
        x₀ * Real.sin θ + y₀ * Real.cos θ := rfl

/-- Planar entry intersection point of the sinogram line $l_{t, \theta}$ with
`ellipseRegion a b x₀ y₀ φ`. -/
noncomputable def ellipseSinogramEntryPoint (a b x₀ y₀ φ t θ : ℝ) : ℝ × ℝ :=
  sinogramLinePoint t θ (ellipseSinogramEntryParam a b x₀ y₀ φ t θ)
/-- Function-level unfolding of `Papers.arxiv_2302_06283.ellipseSinogramEntryPoint`. -/
lemma ellipseSinogramEntryPoint_def (a b x₀ y₀ φ t : ℝ) :
    ellipseSinogramEntryPoint a b x₀ y₀ φ t =
      fun θ : ℝ ↦ sinogramLinePoint t θ (ellipseSinogramEntryParam a b x₀ y₀ φ t θ) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.ellipseSinogramEntryPoint`. -/
@[grind =] theorem ellipseSinogramEntryPoint_apply (a b x₀ y₀ φ t θ : ℝ) :
    ellipseSinogramEntryPoint a b x₀ y₀ φ t θ =
      sinogramLinePoint t θ (ellipseSinogramEntryParam a b x₀ y₀ φ t θ) := rfl

/-- Planar exit intersection point of the sinogram line $l_{t, \theta}$ with
`ellipseRegion a b x₀ y₀ φ`. -/
noncomputable def ellipseSinogramExitPoint (a b x₀ y₀ φ t θ : ℝ) : ℝ × ℝ :=
  sinogramLinePoint t θ (ellipseSinogramExitParam a b x₀ y₀ φ t θ)
/-- Function-level unfolding of `Papers.arxiv_2302_06283.ellipseSinogramExitPoint`. -/
lemma ellipseSinogramExitPoint_def (a b x₀ y₀ φ t : ℝ) :
    ellipseSinogramExitPoint a b x₀ y₀ φ t =
      fun θ : ℝ ↦ sinogramLinePoint t θ (ellipseSinogramExitParam a b x₀ y₀ φ t θ) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.ellipseSinogramExitPoint`. -/
@[grind =] theorem ellipseSinogramExitPoint_apply (a b x₀ y₀ φ t θ : ℝ) :
    ellipseSinogramExitPoint a b x₀ y₀ φ t θ =
      sinogramLinePoint t θ (ellipseSinogramExitParam a b x₀ y₀ φ t θ) := rfl

/-- Entry arc-length parameter along `sinogramLinePoint t θ` for `ε : EllipsePhantom`. -/
noncomputable def EllipsePhantom.entryParam (ε : EllipsePhantom) (t θ : ℝ) : ℝ :=
  ellipseSinogramEntryParam ε.a ε.b ε.x0 ε.y0 ε.phi t θ
/-- Function-level unfolding of `Papers.arxiv_2302_06283.EllipsePhantom.entryParam`. -/
lemma EllipsePhantom.entryParam_def (ε : EllipsePhantom) :
    ε.entryParam = ellipseSinogramEntryParam ε.a ε.b ε.x0 ε.y0 ε.phi := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.EllipsePhantom.entryParam`. -/
@[simp, grind =] theorem EllipsePhantom.entryParam_apply (ε : EllipsePhantom) (t θ : ℝ) :
    ε.entryParam t θ = ellipseSinogramEntryParam ε.a ε.b ε.x0 ε.y0 ε.phi t θ := rfl

/-- Exit arc-length parameter along `sinogramLinePoint t θ` for `ε : EllipsePhantom`. -/
noncomputable def EllipsePhantom.exitParam (ε : EllipsePhantom) (t θ : ℝ) : ℝ :=
  ellipseSinogramExitParam ε.a ε.b ε.x0 ε.y0 ε.phi t θ
/-- Function-level unfolding of `Papers.arxiv_2302_06283.EllipsePhantom.exitParam`. -/
lemma EllipsePhantom.exitParam_def (ε : EllipsePhantom) :
    ε.exitParam = ellipseSinogramExitParam ε.a ε.b ε.x0 ε.y0 ε.phi := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.EllipsePhantom.exitParam`. -/
@[simp, grind =] theorem EllipsePhantom.exitParam_apply (ε : EllipsePhantom) (t θ : ℝ) :
    ε.exitParam t θ = ellipseSinogramExitParam ε.a ε.b ε.x0 ε.y0 ε.phi t θ := rfl

/-- Planar entry intersection point along $l_{t, \theta}$ for `ε : EllipsePhantom`. -/
noncomputable def EllipsePhantom.entryPoint (ε : EllipsePhantom) (t θ : ℝ) : ℝ × ℝ :=
  ellipseSinogramEntryPoint ε.a ε.b ε.x0 ε.y0 ε.phi t θ
/-- Function-level unfolding of `Papers.arxiv_2302_06283.EllipsePhantom.entryPoint`. -/
lemma EllipsePhantom.entryPoint_def (ε : EllipsePhantom) :
    ε.entryPoint = ellipseSinogramEntryPoint ε.a ε.b ε.x0 ε.y0 ε.phi := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.EllipsePhantom.entryPoint`. -/
@[simp, grind =] theorem EllipsePhantom.entryPoint_apply (ε : EllipsePhantom) (t θ : ℝ) :
    ε.entryPoint t θ = ellipseSinogramEntryPoint ε.a ε.b ε.x0 ε.y0 ε.phi t θ := rfl

/-- Planar exit intersection point along $l_{t, \theta}$ for `ε : EllipsePhantom`. -/
noncomputable def EllipsePhantom.exitPoint (ε : EllipsePhantom) (t θ : ℝ) : ℝ × ℝ :=
  ellipseSinogramExitPoint ε.a ε.b ε.x0 ε.y0 ε.phi t θ
/-- Function-level unfolding of `Papers.arxiv_2302_06283.EllipsePhantom.exitPoint`. -/
lemma EllipsePhantom.exitPoint_def (ε : EllipsePhantom) :
    ε.exitPoint = ellipseSinogramExitPoint ε.a ε.b ε.x0 ε.y0 ε.phi := rfl
/-- Pointwise evaluation of `Papers.arxiv_2302_06283.EllipsePhantom.exitPoint`. -/
@[simp, grind =] theorem EllipsePhantom.exitPoint_apply (ε : EllipsePhantom) (t θ : ℝ) :
    ε.exitPoint t θ = ellipseSinogramExitPoint ε.a ε.b ε.x0 ε.y0 ε.phi t θ := rfl

/-- Chord-parameter difference between `ellipseSinogramExitParam` and `ellipseSinogramEntryParam`
for $a > 0$, $b > 0$, and $\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem ellipseSinogramExitParam_sub_entryParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ y₀ φ t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    ellipseSinogramExitParam a b x₀ y₀ φ t θ - ellipseSinogramEntryParam a b x₀ y₀ φ t θ =
      2 * a * b *
        Real.sqrt (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
          a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 -
          rotoTranslatedOffset x₀ y₀ t θ ^ 2) /
        (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
          a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) := by
  have ht' : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      planarEllipseDirSq a b (rotoTranslatedAngle θ φ) := by
    rwa [planarEllipseDirSq_apply]
  have hsub :
      ellipseSinogramExitParam a b x₀ y₀ φ t θ - ellipseSinogramEntryParam a b x₀ y₀ φ t θ =
        planarEllipseExitParam a b (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) -
          planarEllipseEntryParam a b (rotoTranslatedAngle θ φ)
            (rotoTranslatedOffset x₀ y₀ t θ) := by
    rw [ellipseSinogramExitParam_apply, ellipseSinogramEntryParam_apply]
    ring
  rw [hsub, planarEllipseExitParam_sub_planarEllipseEntryParam ha hb ht', planarEllipseDirSq_apply]

/-- Ordering `ellipseSinogramEntryParam ≤ ellipseSinogramExitParam` for $a > 0$ and $b > 0$. -/
theorem ellipseSinogramEntryParam_le_exitParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x₀ y₀ φ t θ : ℝ) :
    ellipseSinogramEntryParam a b x₀ y₀ φ t θ ≤ ellipseSinogramExitParam a b x₀ y₀ φ t θ := by
  have h := planarEllipseEntryParam_le_planarEllipseExitParam ha hb
    (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ)
  rw [ellipseSinogramEntryParam_apply, ellipseSinogramExitParam_apply]
  linarith

/-- Chord-parameter difference `ε.exitParam t θ - ε.entryParam t θ` for `ε : EllipsePhantom` when
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem EllipsePhantom.exitParam_sub_entryParam (ε : EllipsePhantom) {t θ : ℝ}
    (ht : rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2 ≤
      ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :
    ε.exitParam t θ - ε.entryParam t θ =
      2 * ε.a * ε.b *
        Real.sqrt (ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
          ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2 -
          rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2) /
        (ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
          ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :=
  ellipseSinogramExitParam_sub_entryParam ε.a_pos ε.b_pos ht

/-- Ordering `ε.entryParam t θ ≤ ε.exitParam t θ` for `ε : EllipsePhantom`. -/
theorem EllipsePhantom.entryParam_le_exitParam (ε : EllipsePhantom) (t θ : ℝ) :
    ε.entryParam t θ ≤ ε.exitParam t θ :=
  ellipseSinogramEntryParam_le_exitParam ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi t θ

private lemma mem_ellipseRegion_sinogramLinePoint_iff (a b x₀ y₀ φ t θ s : ℝ) :
    sinogramLinePoint t θ s ∈ ellipseRegion a b x₀ y₀ φ ↔
      planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ)
          (s + x₀ * Real.sin θ - y₀ * Real.cos θ) ∈
        planarCenteredEllipse a b := by
  rw [ellipseRegion_eq_preimage_planarCenteredEllipse, Set.mem_preimage,
    ← rotoTranslatedPair_eq_planarRotoTranslate, rotoTranslatedPair_sinogramLinePoint,
    sinogramLinePoint_eq_planarRadonLinePoint]

/-- Exact chord parameter interval of `sinogramLinePoint t θ` inside `ellipseRegion a b x₀ y₀ φ`
when $a > 0$, $b > 0$, and $\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem preimage_sinogramLinePoint_ellipseRegion_of_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ y₀ φ t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    {s : ℝ | sinogramLinePoint t θ s ∈ ellipseRegion a b x₀ y₀ φ} =
      Set.Icc (ellipseSinogramEntryParam a b x₀ y₀ φ t θ)
        (ellipseSinogramExitParam a b x₀ y₀ φ t θ) := by
  have ht' : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      planarEllipseDirSq a b (rotoTranslatedAngle θ φ) := by
    rwa [planarEllipseDirSq_apply]
  have hpre := preimage_planarRadonLinePoint_planarCenteredEllipse_of_sq_le ha hb ht'
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [mem_ellipseRegion_sinogramLinePoint_iff]
  change s + x₀ * Real.sin θ - y₀ * Real.cos θ ∈
      {u : ℝ | planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) u ∈
        planarCenteredEllipse a b} ↔ _
  rw [hpre, Set.mem_Icc, ellipseSinogramEntryParam_apply, ellipseSinogramExitParam_apply]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Empty intersection of `sinogramLinePoint t θ` with `ellipseRegion a b x₀ y₀ φ` when $a > 0$,
$b > 0$, and $b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta} < \hat{t}^2$. -/
theorem preimage_sinogramLinePoint_ellipseRegion_of_lt_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ y₀ φ t θ : ℝ}
    (ht : b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 <
      rotoTranslatedOffset x₀ y₀ t θ ^ 2) :
    {s : ℝ | sinogramLinePoint t θ s ∈ ellipseRegion a b x₀ y₀ φ} = ∅ := by
  have ht' : planarEllipseDirSq a b (rotoTranslatedAngle θ φ) <
      rotoTranslatedOffset x₀ y₀ t θ ^ 2 := by
    rwa [planarEllipseDirSq_apply]
  have hpre := preimage_planarRadonLinePoint_planarCenteredEllipse_of_lt_sq ha hb ht'
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [mem_ellipseRegion_sinogramLinePoint_iff]
  change s + x₀ * Real.sin θ - y₀ * Real.cos θ ∉
    {u : ℝ | planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) u ∈
      planarCenteredEllipse a b}
  rw [hpre]
  exact Set.notMem_empty _

/-- When $\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$ with $a > 0$ and $b > 0$,
`ellipseSinogramEntryPoint` lies in the intersection of `ellipseRegion a b x₀ y₀ φ` and
`sinogramLine t θ`. -/
theorem ellipseSinogramEntryPoint_mem_inter_of_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ y₀ φ t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    ellipseSinogramEntryPoint a b x₀ y₀ φ t θ ∈
      ellipseRegion a b x₀ y₀ φ ∩ sinogramLine t θ := by
  rw [ellipseSinogramEntryPoint_apply]
  refine ⟨?_, sinogramLinePoint_mem_sinogramLine t θ _⟩
  change ellipseSinogramEntryParam a b x₀ y₀ φ t θ ∈
    {s : ℝ | sinogramLinePoint t θ s ∈ ellipseRegion a b x₀ y₀ φ}
  rw [preimage_sinogramLinePoint_ellipseRegion_of_sq_le ha hb ht]
  exact ⟨le_rfl, ellipseSinogramEntryParam_le_exitParam ha hb x₀ y₀ φ t θ⟩

/-- When $\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$ with $a > 0$ and $b > 0$,
`ellipseSinogramExitPoint` lies in the intersection of `ellipseRegion a b x₀ y₀ φ` and
`sinogramLine t θ`. -/
theorem ellipseSinogramExitPoint_mem_inter_of_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ y₀ φ t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    ellipseSinogramExitPoint a b x₀ y₀ φ t θ ∈
      ellipseRegion a b x₀ y₀ φ ∩ sinogramLine t θ := by
  rw [ellipseSinogramExitPoint_apply]
  refine ⟨?_, sinogramLinePoint_mem_sinogramLine t θ _⟩
  change ellipseSinogramExitParam a b x₀ y₀ φ t θ ∈
    {s : ℝ | sinogramLinePoint t θ s ∈ ellipseRegion a b x₀ y₀ φ}
  rw [preimage_sinogramLinePoint_ellipseRegion_of_sq_le ha hb ht]
  exact ⟨ellipseSinogramEntryParam_le_exitParam ha hb x₀ y₀ φ t θ, le_rfl⟩

private lemma rotoTranslated_quad_sinogramLinePoint_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x₀ y₀ φ t θ u : ℝ)
    (hu :
      (planarEllipseDirSq a b (rotoTranslatedAngle θ φ) * u +
          rotoTranslatedOffset x₀ y₀ t θ * (a ^ 2 - b ^ 2) *
            Real.sin (rotoTranslatedAngle θ φ) * Real.cos (rotoTranslatedAngle θ φ)) ^ 2 =
        a ^ 2 * b ^ 2 *
          (planarEllipseDirSq a b (rotoTranslatedAngle θ φ) -
            rotoTranslatedOffset x₀ y₀ t θ ^ 2)) :
    rotoTranslatedX x₀ y₀ φ
        (sinogramLinePoint t θ (u - x₀ * Real.sin θ + y₀ * Real.cos θ)) ^ 2 / a ^ 2 +
      rotoTranslatedY x₀ y₀ φ
        (sinogramLinePoint t θ (u - x₀ * Real.sin θ + y₀ * Real.cos θ)) ^ 2 / b ^ 2 = 1 := by
  set θ' : ℝ := rotoTranslatedAngle θ φ
  set p : ℝ := rotoTranslatedOffset x₀ y₀ t θ
  have hpair := rotoTranslatedPair_sinogramLinePoint x₀ y₀ φ t θ
    (u - x₀ * Real.sin θ + y₀ * Real.cos θ)
  have harg : (u - x₀ * Real.sin θ + y₀ * Real.cos θ) + x₀ * Real.sin θ - y₀ * Real.cos θ = u := by
    ring
  rw [harg] at hpair
  have hx :
      rotoTranslatedX x₀ y₀ φ (sinogramLinePoint t θ (u - x₀ * Real.sin θ + y₀ * Real.cos θ)) =
        p * Real.cos θ' - u * Real.sin θ' :=
    (congrArg Prod.fst hpair).trans (sinogramLinePoint_fst p θ' u)
  have hy :
      rotoTranslatedY x₀ y₀ φ (sinogramLinePoint t θ (u - x₀ * Real.sin θ + y₀ * Real.cos θ)) =
        p * Real.sin θ' + u * Real.cos θ' :=
    (congrArg Prod.snd hpair).trans (sinogramLinePoint_snd p θ' u)
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hab2 : a ^ 2 * b ^ 2 ≠ 0 := mul_ne_zero ha2 hb2
  have hD : planarEllipseDirSq a b θ' ≠ 0 := (planarEllipseDirSq_pos ha hb θ').ne'
  have hmul :
      planarEllipseDirSq a b θ' *
          (b ^ 2 * (p * Real.cos θ' - u * Real.sin θ') ^ 2 +
            a ^ 2 * (p * Real.sin θ' + u * Real.cos θ') ^ 2 - a ^ 2 * b ^ 2) = 0 := by
    rw [planarEllipseDirSq_mul_quad_sub_eq]
    exact sub_eq_zero.mpr hu
  have hzero :
      b ^ 2 * (p * Real.cos θ' - u * Real.sin θ') ^ 2 +
        a ^ 2 * (p * Real.sin θ' + u * Real.cos θ') ^ 2 - a ^ 2 * b ^ 2 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hD
  rw [hx, hy, div_add_div _ _ ha2 hb2, div_eq_one_iff_eq hab2]
  linear_combination hzero

/-- Exact ellipse boundary equation $\hat{x}^2 / a^2 + \hat{y}^2 / b^2 = 1$ at
`ellipseSinogramEntryPoint` when $a > 0$, $b > 0$, and
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem ellipseSinogramEntryPoint_eq_one_of_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ y₀ φ t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    rotoTranslatedX x₀ y₀ φ (ellipseSinogramEntryPoint a b x₀ y₀ φ t θ) ^ 2 / a ^ 2 +
      rotoTranslatedY x₀ y₀ φ (ellipseSinogramEntryPoint a b x₀ y₀ φ t θ) ^ 2 / b ^ 2 = 1 := by
  rw [ellipseSinogramEntryPoint_apply, ellipseSinogramEntryParam_apply]
  refine rotoTranslated_quad_sinogramLinePoint_eq_one ha hb x₀ y₀ φ t θ _ ?_
  set θ' : ℝ := rotoTranslatedAngle θ φ
  set p : ℝ := rotoTranslatedOffset x₀ y₀ t θ
  have ht' : p ^ 2 ≤ planarEllipseDirSq a b θ' := by
    rw [planarEllipseDirSq_apply]
    exact ht
  have hD : planarEllipseDirSq a b θ' ≠ 0 := (planarEllipseDirSq_pos ha hb θ').ne'
  rw [planarEllipseEntryParam_apply]
  have hlin :
      planarEllipseDirSq a b θ' *
          ((p * Real.sin θ' * Real.cos θ' * (b ^ 2 - a ^ 2) -
              a * b * Real.sqrt (planarEllipseDirSq a b θ' - p ^ 2)) /
            planarEllipseDirSq a b θ') +
        p * (a ^ 2 - b ^ 2) * Real.sin θ' * Real.cos θ' =
        -(a * b * Real.sqrt (planarEllipseDirSq a b θ' - p ^ 2)) := by
    rw [mul_div_cancel₀ _ hD]
    ring
  rw [hlin, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht')]

/-- Exact ellipse boundary equation $\hat{x}^2 / a^2 + \hat{y}^2 / b^2 = 1$ at
`ellipseSinogramExitPoint` when $a > 0$, $b > 0$, and
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem ellipseSinogramExitPoint_eq_one_of_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ y₀ φ t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    rotoTranslatedX x₀ y₀ φ (ellipseSinogramExitPoint a b x₀ y₀ φ t θ) ^ 2 / a ^ 2 +
      rotoTranslatedY x₀ y₀ φ (ellipseSinogramExitPoint a b x₀ y₀ φ t θ) ^ 2 / b ^ 2 = 1 := by
  rw [ellipseSinogramExitPoint_apply, ellipseSinogramExitParam_apply]
  refine rotoTranslated_quad_sinogramLinePoint_eq_one ha hb x₀ y₀ φ t θ _ ?_
  set θ' : ℝ := rotoTranslatedAngle θ φ
  set p : ℝ := rotoTranslatedOffset x₀ y₀ t θ
  have ht' : p ^ 2 ≤ planarEllipseDirSq a b θ' := by
    rw [planarEllipseDirSq_apply]
    exact ht
  have hD : planarEllipseDirSq a b θ' ≠ 0 := (planarEllipseDirSq_pos ha hb θ').ne'
  rw [planarEllipseExitParam_apply]
  have hlin :
      planarEllipseDirSq a b θ' *
          ((p * Real.sin θ' * Real.cos θ' * (b ^ 2 - a ^ 2) +
              a * b * Real.sqrt (planarEllipseDirSq a b θ' - p ^ 2)) /
            planarEllipseDirSq a b θ') +
        p * (a ^ 2 - b ^ 2) * Real.sin θ' * Real.cos θ' =
        a * b * Real.sqrt (planarEllipseDirSq a b θ' - p ^ 2) := by
    rw [mul_div_cancel₀ _ hD]
    ring
  rw [hlin, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht')]

/-- Euclidean chord distance between `ellipseSinogramExitPoint` and `ellipseSinogramEntryPoint` in
`EuclideanSpace ℝ (Fin 2)` for $a > 0$, $b > 0$, and
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem dist_ellipseSinogramExitPoint_entryPoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ y₀ φ t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    dist (planarEuclideanEquiv (ellipseSinogramExitPoint a b x₀ y₀ φ t θ))
      (planarEuclideanEquiv (ellipseSinogramEntryPoint a b x₀ y₀ φ t θ)) =
      2 * a * b *
        Real.sqrt (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
          a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2 -
          rotoTranslatedOffset x₀ y₀ t θ ^ 2) /
        (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
          a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) := by
  rw [ellipseSinogramExitPoint_apply, ellipseSinogramEntryPoint_apply,
    dist_sinogramLinePoint_of_le (ellipseSinogramEntryParam_le_exitParam ha hb x₀ y₀ φ t θ) t θ,
    ellipseSinogramExitParam_sub_entryParam ha hb ht]

/-- Exact chord parameter interval of `sinogramLinePoint t θ` inside `ε.region` for
`ε : EllipsePhantom` when $\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem EllipsePhantom.preimage_sinogramLinePoint_of_sq_le (ε : EllipsePhantom) {t θ : ℝ}
    (ht : rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2 ≤
      ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :
    {s : ℝ | sinogramLinePoint t θ s ∈ ε.region} =
      Set.Icc (ε.entryParam t θ) (ε.exitParam t θ) :=
  preimage_sinogramLinePoint_ellipseRegion_of_sq_le ε.a_pos ε.b_pos ht

/-- Empty intersection of `sinogramLinePoint t θ` with `ε.region` for `ε : EllipsePhantom` when
$b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta} < \hat{t}^2$. -/
theorem EllipsePhantom.preimage_sinogramLinePoint_of_lt_sq (ε : EllipsePhantom) {t θ : ℝ}
    (ht : ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2 <
      rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2) :
    {s : ℝ | sinogramLinePoint t θ s ∈ ε.region} = ∅ :=
  preimage_sinogramLinePoint_ellipseRegion_of_lt_sq ε.a_pos ε.b_pos ht

/-- For `ε : EllipsePhantom`, `ε.entryPoint t θ` belongs to `ε.region ∩ sinogramLine t θ` when
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem EllipsePhantom.entryPoint_mem_inter_of_sq_le (ε : EllipsePhantom) {t θ : ℝ}
    (ht : rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2 ≤
      ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :
    ε.entryPoint t θ ∈ ε.region ∩ sinogramLine t θ :=
  ellipseSinogramEntryPoint_mem_inter_of_sq_le ε.a_pos ε.b_pos ht

/-- For `ε : EllipsePhantom`, `ε.exitPoint t θ` belongs to `ε.region ∩ sinogramLine t θ` when
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem EllipsePhantom.exitPoint_mem_inter_of_sq_le (ε : EllipsePhantom) {t θ : ℝ}
    (ht : rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2 ≤
      ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :
    ε.exitPoint t θ ∈ ε.region ∩ sinogramLine t θ :=
  ellipseSinogramExitPoint_mem_inter_of_sq_le ε.a_pos ε.b_pos ht

/-- Exact ellipse boundary equation $\hat{x}^2 / a^2 + \hat{y}^2 / b^2 = 1$ at
`ε.entryPoint t θ` for `ε : EllipsePhantom` when
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem EllipsePhantom.entryPoint_eq_one_of_sq_le (ε : EllipsePhantom) {t θ : ℝ}
    (ht : rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2 ≤
      ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :
    rotoTranslatedX ε.x0 ε.y0 ε.phi (ε.entryPoint t θ) ^ 2 / ε.a ^ 2 +
      rotoTranslatedY ε.x0 ε.y0 ε.phi (ε.entryPoint t θ) ^ 2 / ε.b ^ 2 = 1 :=
  ellipseSinogramEntryPoint_eq_one_of_sq_le ε.a_pos ε.b_pos ht

/-- Exact ellipse boundary equation $\hat{x}^2 / a^2 + \hat{y}^2 / b^2 = 1$ at
`ε.exitPoint t θ` for `ε : EllipsePhantom` when
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem EllipsePhantom.exitPoint_eq_one_of_sq_le (ε : EllipsePhantom) {t θ : ℝ}
    (ht : rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2 ≤
      ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :
    rotoTranslatedX ε.x0 ε.y0 ε.phi (ε.exitPoint t θ) ^ 2 / ε.a ^ 2 +
      rotoTranslatedY ε.x0 ε.y0 ε.phi (ε.exitPoint t θ) ^ 2 / ε.b ^ 2 = 1 :=
  ellipseSinogramExitPoint_eq_one_of_sq_le ε.a_pos ε.b_pos ht

/-- Euclidean chord distance between `ε.exitPoint t θ` and `ε.entryPoint t θ` in
`EuclideanSpace ℝ (Fin 2)` for `ε : EllipsePhantom` when
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem EllipsePhantom.dist_exitPoint_entryPoint (ε : EllipsePhantom) {t θ : ℝ}
    (ht : rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2 ≤
      ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :
    dist (planarEuclideanEquiv (ε.exitPoint t θ)) (planarEuclideanEquiv (ε.entryPoint t θ)) =
      2 * ε.a * ε.b *
        Real.sqrt (ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
          ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2 -
          rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2) /
        (ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
          ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :=
  dist_ellipseSinogramExitPoint_entryPoint ε.a_pos ε.b_pos ht

end EllipseLineIntersections

section AnalyticalEllipseSinogram

/-- Unconditional Lebesgue integrability of `ellipseAttenuation` along every sinogram line
$l_{t, \theta}$ for $a > 0$ and $b > 0$. -/
theorem integrable_sinogramLinePoint_ellipseAttenuation {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x₀ y₀ φ δ t θ : ℝ) :
    Integrable (fun s : ℝ ↦ ellipseAttenuation a b x₀ y₀ φ δ (sinogramLinePoint t θ s)) volume := by
  rw [ellipseAttenuation_eq_figureAttenuation]
  rcases le_or_gt (rotoTranslatedOffset x₀ y₀ t θ ^ 2)
      (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) with ht | ht
  · exact integrable_sinogramLinePoint_figureAttenuation_of_preimage_eq_Icc δ
      (preimage_sinogramLinePoint_ellipseRegion_of_sq_le ha hb ht)
  · exact integrable_sinogramLinePoint_figureAttenuation_of_preimage_eq_empty δ
      (preimage_sinogramLinePoint_ellipseRegion_of_lt_sq ha hb ht)

/-- Euclidean entry/exit chord-distance representation of `radonSinogram` for `ellipseAttenuation`
when $a > 0$, $b > 0$, and $\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem radonSinogram_ellipseAttenuation_eq_mul_dist {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x₀ y₀ φ δ : ℝ) {t θ : ℝ}
    (ht : rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤
      b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) :
    radonSinogram (ellipseAttenuation a b x₀ y₀ φ δ) t θ =
      δ * dist (planarEuclideanEquiv (ellipseSinogramExitPoint a b x₀ y₀ φ t θ))
        (planarEuclideanEquiv (ellipseSinogramEntryPoint a b x₀ y₀ φ t θ)) := by
  rw [ellipseAttenuation_eq_figureAttenuation, ellipseSinogramExitPoint_apply,
    ellipseSinogramEntryPoint_apply]
  exact radonSinogram_figureAttenuation_of_preimage_eq_Icc_dist δ
    (preimage_sinogramLinePoint_ellipseRegion_of_sq_le ha hb ht)
    (ellipseSinogramEntryParam_le_exitParam ha hb x₀ y₀ φ t θ)

/-- Exact analytical Radon transform (sinogram) of the piecewise ellipse attenuation function
`ellipseAttenuation a b x₀ y₀ φ δ` for $a > 0$ and $b > 0$. -/
theorem radonSinogram_ellipseAttenuation {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x₀ y₀ φ δ t θ : ℝ) :
    radonSinogram (ellipseAttenuation a b x₀ y₀ φ δ) t θ =
      analyticalEllipseSinogram a b x₀ y₀ φ δ t θ := by
  rcases le_or_gt (rotoTranslatedOffset x₀ y₀ t θ ^ 2)
      (b ^ 2 * Real.sin (rotoTranslatedAngle θ φ) ^ 2 +
        a ^ 2 * Real.cos (rotoTranslatedAngle θ φ) ^ 2) with ht | ht
  · rw [radonSinogram_ellipseAttenuation_eq_mul_dist ha hb x₀ y₀ φ δ ht,
      dist_ellipseSinogramExitPoint_entryPoint ha hb ht,
      analyticalEllipseSinogram_of_sq_le ht]
  · rw [ellipseAttenuation_eq_figureAttenuation,
      radonSinogram_figureAttenuation_of_preimage_eq_empty δ
        (preimage_sinogramLinePoint_ellipseRegion_of_lt_sq ha hb ht),
      analyticalEllipseSinogram_of_lt_sq ht]

/-- Disk specialization ($b = a > 0$) of `radonSinogram_ellipseAttenuation`: independent of the
rotation angle $\varphi$, the sinogram equals $2\delta\sqrt{a^2 - \hat{t}^2}$ for $\hat{t}^2 \le
a^2$ and $0$ otherwise. -/
theorem radonSinogram_ellipseAttenuation_self {a : ℝ} (ha : 0 < a) (x₀ y₀ φ δ t θ : ℝ) :
    radonSinogram (ellipseAttenuation a a x₀ y₀ φ δ) t θ =
      if rotoTranslatedOffset x₀ y₀ t θ ^ 2 ≤ a ^ 2 then
        2 * δ * Real.sqrt (a ^ 2 - rotoTranslatedOffset x₀ y₀ t θ ^ 2)
      else 0 := by
  rw [radonSinogram_ellipseAttenuation ha ha x₀ y₀ φ δ t θ,
    analyticalEllipseSinogram_eq_planarEllipseRadonProfile,
    planarEllipseRadonProfile_self ha]

/-- Sharpness counterexample showing that strict semi-axis positivity $a > 0$ cannot be dropped in
`radonSinogram_ellipseAttenuation`: at $a = -1 < 0$, $b = 1$, $x_0 = y_0 = \varphi = 0$,
$\delta = 1$, and $(t, \theta) = (0, 0)$, the Radon sinogram equals $2$ whereas
`analyticalEllipseSinogram` evaluates to $-2$. -/
theorem radonSinogram_ellipseAttenuation_neg_one_ne :
    radonSinogram (ellipseAttenuation (-1) 1 0 0 0 1) 0 0 ≠
      analyticalEllipseSinogram (-1) 1 0 0 0 1 0 0 := by
  have hatt :
      ellipseAttenuation (-1) 1 0 0 0 1 =
        Set.indicator (planarCenteredEllipse (-1) 1) (fun _ ↦ (1 : ℝ)) := by
    rw [ellipseAttenuation_eq_indicator_planarRotoTranslate]
    ext xy
    rw [planarRotoTranslate_zero_zero_zero]
  rw [hatt, radonSinogram_eq_planarRadonTransform,
    analyticalEllipseSinogram_eq_planarEllipseRadonProfile,
    rotoTranslatedAngle_apply, rotoTranslatedOffset_apply]
  simpa only [sub_zero, zero_mul] using
    planarRadonTransform_indicator_planarCenteredEllipse_neg_one_ne

/-- Closedness of `ε.region` in $\mathbb{R} \times \mathbb{R}$ for `ε : EllipsePhantom`. -/
theorem isClosed_ellipsePhantom_region (ε : EllipsePhantom) : IsClosed ε.region :=
  isClosed_ellipseRegion ε.a ε.b ε.x0 ε.y0 ε.phi

/-- Borel measurability of `ε.region` in $\mathbb{R} \times \mathbb{R}$ for `ε : EllipsePhantom`. -/
theorem measurableSet_ellipsePhantom_region (ε : EllipsePhantom) : MeasurableSet ε.region :=
  measurableSet_ellipseRegion ε.a ε.b ε.x0 ε.y0 ε.phi

/-- Compactness of `ε.region` in $\mathbb{R} \times \mathbb{R}$ for `ε : EllipsePhantom`. -/
theorem isCompact_ellipsePhantom_region (ε : EllipsePhantom) : IsCompact ε.region :=
  isCompact_ellipseRegion ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi

/-- Membership of the center `(ε.x0, ε.y0)` in `ε.region` for `ε : EllipsePhantom`. -/
theorem center_mem_ellipsePhantom_region (ε : EllipsePhantom) : (ε.x0, ε.y0) ∈ ε.region :=
  center_mem_ellipseRegion ε.a ε.b ε.x0 ε.y0 ε.phi

/-- Two-dimensional Lebesgue volume $\mathrm{vol}(\varepsilon.\mathrm{region}) = \pi a b$ for
`ε : EllipsePhantom`. -/
theorem volume_ellipsePhantom_region (ε : EllipsePhantom) :
    volume ε.region = ENNReal.ofReal (Real.pi * ε.a * ε.b) :=
  volume_ellipseRegion ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi

/-- Compact support of the planar attenuation function `ε.attenuation` for `ε : EllipsePhantom`. -/
theorem hasCompactSupport_ellipsePhantom_attenuation (ε : EllipsePhantom) :
    HasCompactSupport ε.attenuation :=
  hasCompactSupport_ellipseAttenuation ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi ε.delta

/-- Two-dimensional Lebesgue integrability of `ε.attenuation` on $\mathbb{R} \times \mathbb{R}$ for
`ε : EllipsePhantom`. -/
theorem integrable_ellipsePhantom_attenuation (ε : EllipsePhantom) :
    Integrable ε.attenuation volume :=
  integrable_ellipseAttenuation ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi ε.delta

/-- Total planar attenuation integral $\iint_{\mathbb{R}^2} \varepsilon.\mathrm{attenuation} =
\delta \pi a b$ for `ε : EllipsePhantom`. -/
theorem integral_ellipsePhantom_attenuation (ε : EllipsePhantom) :
    (∫ xy : ℝ × ℝ, ε.attenuation xy) = ε.delta * Real.pi * ε.a * ε.b :=
  integral_ellipseAttenuation ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi ε.delta

/-- Unconditional Lebesgue integrability of `ε.attenuation` along every sinogram line
$l_{t, \theta}$ for `ε : EllipsePhantom`. -/
theorem integrable_sinogramLinePoint_ellipsePhantom (ε : EllipsePhantom) (t θ : ℝ) :
    Integrable (fun s : ℝ ↦ ε.attenuation (sinogramLinePoint t θ s)) volume :=
  integrable_sinogramLinePoint_ellipseAttenuation ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi ε.delta t θ

/-- Exact analytical Radon transform (sinogram) theorem for a structured six-parameter
`EllipsePhantom`: `radonSinogram ε.attenuation t θ = ε.analyticalSinogram t θ` for all
$t, \theta \in \mathbb{R}$. -/
theorem radonSinogram_ellipsePhantom (ε : EllipsePhantom) (t θ : ℝ) :
    radonSinogram ε.attenuation t θ = ε.analyticalSinogram t θ :=
  radonSinogram_ellipseAttenuation ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi ε.delta t θ

/-- Euclidean entry/exit chord-distance formula for the Radon sinogram of `ε : EllipsePhantom` when
$\hat{t}^2 \le b^2 \sin^2\hat{\theta} + a^2 \cos^2\hat{\theta}$. -/
theorem radonSinogram_ellipsePhantom_eq_mul_dist (ε : EllipsePhantom) {t θ : ℝ}
    (ht : rotoTranslatedOffset ε.x0 ε.y0 t θ ^ 2 ≤
      ε.b ^ 2 * Real.sin (rotoTranslatedAngle θ ε.phi) ^ 2 +
        ε.a ^ 2 * Real.cos (rotoTranslatedAngle θ ε.phi) ^ 2) :
    radonSinogram ε.attenuation t θ =
      ε.delta * dist (planarEuclideanEquiv (ε.exitPoint t θ))
        (planarEuclideanEquiv (ε.entryPoint t θ)) :=
  radonSinogram_ellipseAttenuation_eq_mul_dist ε.a_pos ε.b_pos ε.x0 ε.y0 ε.phi ε.delta ht

/-- Compact support of the sinogram profile $t \mapsto Rf_\varepsilon(t, \theta)$ on $\mathbb{R}$
for `ε : EllipsePhantom`. -/
theorem hasCompactSupport_radonSinogram_ellipsePhantom (ε : EllipsePhantom) (θ : ℝ) :
    HasCompactSupport (fun t : ℝ ↦ radonSinogram ε.attenuation t θ) :=
  hasCompactSupport_radonSinogram (hasCompactSupport_ellipsePhantom_attenuation ε) θ

/-- Lebesgue integrability of the sinogram profile $t \mapsto Rf_\varepsilon(t, \theta)$ on
$\mathbb{R}$ for `ε : EllipsePhantom`. -/
theorem integrable_radonSinogram_ellipsePhantom (ε : EllipsePhantom) (θ : ℝ) :
    Integrable (fun t : ℝ ↦ radonSinogram ε.attenuation t θ) volume :=
  integrable_radonSinogram (integrable_ellipsePhantom_attenuation ε) θ

/-- Total sinogram projection mass $\int_{\mathbb{R}} Rf_\varepsilon(t, \theta)\,dt =
\delta \pi a b$ at every angle $\theta \in \mathbb{R}$ for `ε : EllipsePhantom`. -/
theorem integral_radonSinogram_ellipsePhantom (ε : EllipsePhantom) (θ : ℝ) :
    (∫ t : ℝ, radonSinogram ε.attenuation t θ) = ε.delta * Real.pi * ε.a * ε.b := by
  rw [integral_radonSinogram (integrable_ellipsePhantom_attenuation ε) θ,
    integral_ellipsePhantom_attenuation]

/-- Integrating the closed-form formula `ε.analyticalSinogram t θ` over $t \in \mathbb{R}$ recovers
$\delta \pi a b$ at every angle $\theta \in \mathbb{R}$. -/
theorem integral_analyticalSinogram_ellipsePhantom (ε : EllipsePhantom) (θ : ℝ) :
    (∫ t : ℝ, ε.analyticalSinogram t θ) = ε.delta * Real.pi * ε.a * ε.b := by
  simp_rw [← radonSinogram_ellipsePhantom]
  exact integral_radonSinogram_ellipsePhantom ε θ

end AnalyticalEllipseSinogram

end Papers.arxiv_2302_06283
