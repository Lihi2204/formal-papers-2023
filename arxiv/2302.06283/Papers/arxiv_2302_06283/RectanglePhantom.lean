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

public import PaperLib.Analysis.RadonTransform.RectangleChord
public import Papers.arxiv_2302_06283.Sinogram

/-!
# Orthogonal Infinite Bands and Analytical Sinogram of Rotated Rectangles

This module formalizes rotated orthogonal infinite bands and the analytical Radon transform
(exact sinogram) of planar rectangle phantoms from Sections 1 and 2 of Monica Dessole, Marta Gatto,
Davide Poggiali, and Francesca Tedeschi, *Exact sinogram: an analytical approach to the Radon
transform of phantoms* (`arXiv:2302.06283v1`, `ArticoloJOSS.tex`):

1. **Rotated orthogonal infinite bands and 6-parameter rectangles**:
   `rotatedVerticalBand`, `rotatedHorizontalBand`, `rectangleRegion`, `rectangleAttenuation`, and
   `RectanglePhantom` (parametrized by center $(x_0, y_0)$, side widths $w_1 > 0, w_2 > 0$,
   counterclockwise rotation angle $\varphi$, and attenuation value $\delta$).
2. **Band-crossing entry/exit points and chord-distance sinograms**:
   `rectangleEntryParam`, `rectangleExitParam`, `rectangleEntryPoint`, `rectangleExitPoint`, and
   `analyticalRectangleSinogram`, proving that `radonSinogram` equals $\delta$ times the Euclidean
   distance between the exit and entry points across all $(t, \theta) \in \mathbb{R}^2$
   (`radonSinogram_rectanglePhantom_eq_mul_dist`), matches `analyticalRectangleSinogram`, and
   specializes to explicit piecewise trigonometric formulas at generic and axis-aligned angles as
   well as agreeing with open rotated rectangles off axis-aligned directions.
3. **Compactness, area, multi-rectangle superposition, and non-degenerate witness**:
   compactness, `HasCompactSupport`, 2D Lebesgue area $\delta w_1 w_2$, unconditional line
   integrability, total sinogram mass conservation, multi-rectangle superposition
   `multiRectangleAttenuation` with overlap additivity, and `sampleRotatedRectanglePhantom`.

## Main declarations

- `Papers.arxiv_2302_06283.rotatedVerticalBand`,
  `Papers.arxiv_2302_06283.rotatedHorizontalBand`, `Papers.arxiv_2302_06283.rectangleRegion`,
  `Papers.arxiv_2302_06283.rectangleAttenuation`,
  `Papers.arxiv_2302_06283.RectanglePhantom`: rotated orthogonal coordinate bands, closed
  rectangle regions, piecewise constant attenuations, and bundled 6-parameter rectangle phantoms.
- `Papers.arxiv_2302_06283.preimage_sinogramLinePoint_rotatedVerticalBand_of_sin_ne_zero`,
  `Papers.arxiv_2302_06283.preimage_sinogramLinePoint_rotatedHorizontalBand_of_cos_ne_zero`,
  `Papers.arxiv_2302_06283.preimage_sinogramLinePoint_rectangleRegion_of_ne_zero`,
  `Papers.arxiv_2302_06283.rectangleEntryParam`, `Papers.arxiv_2302_06283.rectangleExitParam`,
  `Papers.arxiv_2302_06283.rectangleEntryPoint`, `Papers.arxiv_2302_06283.rectangleExitPoint`,
  `Papers.arxiv_2302_06283.analyticalRectangleSinogram`,
  `Papers.arxiv_2302_06283.radonSinogram_rectanglePhantom_eq_mul_dist`,
  `Papers.arxiv_2302_06283.radonSinogram_rectanglePhantom`,
  `Papers.arxiv_2302_06283.radonSinogram_rectanglePhantom_of_ne_zero`: rotated-band crossing
  intervals, band-crossing entry/exit points, Euclidean chord-distance sinogram identity, and
  closed-form trigonometric evaluations.
- `Papers.arxiv_2302_06283.multiRectangleAttenuation`,
  `Papers.arxiv_2302_06283.multiRectangleAnalyticalSinogram`,
  `Papers.arxiv_2302_06283.radonSinogram_multiRectangleAttenuation`,
  `Papers.arxiv_2302_06283.sampleRotatedRectanglePhantom`: multi-rectangle superposition,
  overlap additivity, and non-square rotated off-center witness.

## Source correspondence

From `ArticoloJOSS.tex` (`arXiv:2302.06283v1`, Sections 1--2):
- Lines 93, 106, 131--132 (rotated orthogonal infinite bands and rectangle phantoms):
  `rotatedVerticalBand`, `rotatedVerticalBand_def`, `mem_rotatedVerticalBand_iff`,
  `rotatedHorizontalBand`, `rotatedHorizontalBand_def`, `mem_rotatedHorizontalBand_iff`,
  `rectangleRegion`, `rectangleRegion_def`, `mem_rectangleRegion_iff`,
  `rectangleRegion_eq_inter_bands`, `rectangleRegion_eq_preimage_planarCenteredRect`,
  `rectangleAttenuation`, `rectangleAttenuation_def`, `rectangleAttenuation_apply`,
  `rectangleAttenuation_eq_comp_planarRotoTranslate`, `RectanglePhantom`,
  `RectanglePhantom.verticalBand`, `RectanglePhantom.verticalBand_def`,
  `RectanglePhantom.horizontalBand`, `RectanglePhantom.horizontalBand_def`,
  `RectanglePhantom.region`, `RectanglePhantom.region_def`,
  `RectanglePhantom.region_eq_inter_bands`, `RectanglePhantom.attenuation`,
  `RectanglePhantom.attenuation_def`.
- Line 142 (band-crossing entry and exit points and chord-distance sinogram):
  `rectangleEntryParam`, `rectangleEntryParam_def`, `rectangleExitParam`,
  `rectangleExitParam_def`, `rectangleEntryPoint`, `rectangleEntryPoint_def`,
  `rectangleExitPoint`, `rectangleExitPoint_def`, `analyticalRectangleSinogram`,
  `analyticalRectangleSinogram_def`, `RectanglePhantom.entryParam`,
  `RectanglePhantom.entryParam_def`, `RectanglePhantom.exitParam`, `RectanglePhantom.exitParam_def`,
  `RectanglePhantom.entryPoint`, `RectanglePhantom.entryPoint_def`, `RectanglePhantom.exitPoint`,
  `RectanglePhantom.exitPoint_def`, `RectanglePhantom.analyticalSinogram`,
  `RectanglePhantom.analyticalSinogram_def`,
  `preimage_sinogramLinePoint_rotatedVerticalBand_of_sin_ne_zero`,
  `preimage_sinogramLinePoint_rotatedHorizontalBand_of_cos_ne_zero`,
  `preimage_sinogramLinePoint_rectangleRegion_of_ne_zero`,
  `rectangleEntryParam_le_rectangleExitParam`,
  `RectanglePhantom.entryParam_le_exitParam`, `rectangleExitParam_sub_rectangleEntryParam`,
  `preimage_sinogramLinePoint_rectangleRegion_of_nonempty`,
  `RectanglePhantom.preimage_sinogramLinePoint_region_of_nonempty`, `rectangleEntryPoint_mem_inter`,
  `rectangleExitPoint_mem_inter`, `RectanglePhantom.entryPoint_mem_inter`,
  `RectanglePhantom.exitPoint_mem_inter`, `rectangleEntryParam_eq_exitParam_of_preimage_eq_empty`,
  `rectangleEntryPoint_eq_exitPoint_of_preimage_eq_empty`,
  `RectanglePhantom.entryPoint_eq_exitPoint_of_preimage_eq_empty`,
  `radonSinogram_rectangleAttenuation`, `dist_rectangleExitPoint_entryPoint`,
  `radonSinogram_rectanglePhantom`, `radonSinogram_rectanglePhantom_eq_mul_dist`,
  `radonSinogram_rectanglePhantom_of_ne_zero`, `radonSinogram_rectanglePhantom_of_sin_eq_zero`,
  `radonSinogram_rectanglePhantom_of_cos_eq_zero`, `openRectangleRegion`,
  `openRectangleRegion_def`, `openRectangleRegion_eq_preimage_planarCenteredOpenRect`,
  `radonSinogram_openRectangleRegion_eq_rectanglePhantom`.
- Lines 93, 96, 144 (compact support, area, integrability, mass conservation, and multi-rectangle
  superposition with overlap additivity): `isCompact_rectangleRegion`,
  `measurableSet_rectangleRegion`, `hasCompactSupport_rectangleAttenuation`,
  `integrable_rectangleAttenuation`, `integral_rectangleAttenuation`,
  `integral_rectanglePhantom_attenuation`, `volume_rectangleRegion`,
  `integrable_sinogramLinePoint_rectangleAttenuation`, `integral_radonSinogram_rectanglePhantom`,
  `multiRectangleAttenuation`, `multiRectangleAttenuation_def`, `multiRectangleAnalyticalSinogram`,
  `multiRectangleAnalyticalSinogram_def`, `radonSinogram_multiRectangleAttenuation`,
  `multiRectangleAttenuation_pair_mem_inter`, `sampleRotatedRectanglePhantom`,
  `sampleRotatedRectanglePhantom_width_ne_and_integral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06283

open MeasureTheory

section BandAndRectangleDefinitions

/-- Rotated vertical infinite band
$\{(x, y) \in \mathbb{R} \times \mathbb{R} : |\hat{x}(x, y)| \le w_1 / 2\}$ of width $w_1$
centered at $(x_0, y_0)$ and rotated counterclockwise by $\varphi$. -/
noncomputable def rotatedVerticalBand (x₀ y₀ φ w₁ : ℝ) : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ | |rotoTranslatedX x₀ y₀ φ xy| ≤ w₁ / 2}

/-- Definitional unfolding of `Papers.arxiv_2302_06283.rotatedVerticalBand`. -/
lemma rotatedVerticalBand_def (x₀ y₀ φ w₁ : ℝ) :
    rotatedVerticalBand x₀ y₀ φ w₁ =
      {xy : ℝ × ℝ | |rotoTranslatedX x₀ y₀ φ xy| ≤ w₁ / 2} := rfl

/-- Membership characterization for `Papers.arxiv_2302_06283.rotatedVerticalBand`. -/
@[simp, grind =]
theorem mem_rotatedVerticalBand_iff {x₀ y₀ φ w₁ : ℝ} {xy : ℝ × ℝ} :
    xy ∈ rotatedVerticalBand x₀ y₀ φ w₁ ↔ |rotoTranslatedX x₀ y₀ φ xy| ≤ w₁ / 2 := Iff.rfl

/-- Rotated horizontal infinite band
$\{(x, y) \in \mathbb{R} \times \mathbb{R} : |\hat{y}(x, y)| \le w_2 / 2\}$ of width $w_2$
centered at $(x_0, y_0)$ and rotated counterclockwise by $\varphi$. -/
noncomputable def rotatedHorizontalBand (x₀ y₀ φ w₂ : ℝ) : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ | |rotoTranslatedY x₀ y₀ φ xy| ≤ w₂ / 2}

/-- Definitional unfolding of `Papers.arxiv_2302_06283.rotatedHorizontalBand`. -/
lemma rotatedHorizontalBand_def (x₀ y₀ φ w₂ : ℝ) :
    rotatedHorizontalBand x₀ y₀ φ w₂ =
      {xy : ℝ × ℝ | |rotoTranslatedY x₀ y₀ φ xy| ≤ w₂ / 2} := rfl

/-- Membership characterization for `Papers.arxiv_2302_06283.rotatedHorizontalBand`. -/
@[simp, grind =]
theorem mem_rotatedHorizontalBand_iff {x₀ y₀ φ w₂ : ℝ} {xy : ℝ × ℝ} :
    xy ∈ rotatedHorizontalBand x₀ y₀ φ w₂ ↔ |rotoTranslatedY x₀ y₀ φ xy| ≤ w₂ / 2 := Iff.rfl

/-- Closed rotated planar rectangle of side widths $w_1, w_2$ centered at $(x_0, y_0)$ and rotated
counterclockwise by $\varphi$, defined as the intersection of `rotatedVerticalBand` and
`rotatedHorizontalBand`. -/
noncomputable def rectangleRegion (x₀ y₀ w₁ w₂ φ : ℝ) : Set (ℝ × ℝ) :=
  rotatedVerticalBand x₀ y₀ φ w₁ ∩ rotatedHorizontalBand x₀ y₀ φ w₂

/-- Definitional unfolding of `Papers.arxiv_2302_06283.rectangleRegion`. -/
lemma rectangleRegion_def (x₀ y₀ w₁ w₂ φ : ℝ) :
    rectangleRegion x₀ y₀ w₁ w₂ φ =
      rotatedVerticalBand x₀ y₀ φ w₁ ∩ rotatedHorizontalBand x₀ y₀ φ w₂ := rfl

/-- Membership characterization for `Papers.arxiv_2302_06283.rectangleRegion`. -/
@[simp, grind =]
theorem mem_rectangleRegion_iff {x₀ y₀ w₁ w₂ φ : ℝ} {xy : ℝ × ℝ} :
    xy ∈ rectangleRegion x₀ y₀ w₁ w₂ φ ↔
      |rotoTranslatedX x₀ y₀ φ xy| ≤ w₁ / 2 ∧ |rotoTranslatedY x₀ y₀ φ xy| ≤ w₂ / 2 :=
  Iff.rfl

/-- Band-intersection decomposition of `Papers.arxiv_2302_06283.rectangleRegion`. -/
theorem rectangleRegion_eq_inter_bands (x₀ y₀ w₁ w₂ φ : ℝ) :
    rectangleRegion x₀ y₀ w₁ w₂ φ =
      rotatedVerticalBand x₀ y₀ φ w₁ ∩ rotatedHorizontalBand x₀ y₀ φ w₂ := rfl

/-- Preimage identification of `Papers.arxiv_2302_06283.rectangleRegion` with
`MeasureTheory.planarCenteredRect (w₁ / 2) (w₂ / 2)` under `MeasureTheory.planarRotoTranslate`. -/
theorem rectangleRegion_eq_preimage_planarCenteredRect (x₀ y₀ w₁ w₂ φ : ℝ) :
    rectangleRegion x₀ y₀ w₁ w₂ φ =
      planarRotoTranslate x₀ y₀ φ ⁻¹' planarCenteredRect (w₁ / 2) (w₂ / 2) := by
  ext xy
  simp only [mem_rectangleRegion_iff, Set.mem_preimage, mem_planarCenteredRect_iff,
    ← rotoTranslatedPair_eq_planarRotoTranslate]

/-- Constant attenuation function taking value $\delta$ on `rectangleRegion x₀ y₀ w₁ w₂ φ` and $0$
outside. -/
noncomputable def rectangleAttenuation (x₀ y₀ w₁ w₂ φ δ : ℝ) : ℝ × ℝ → ℝ :=
  figureAttenuation (rectangleRegion x₀ y₀ w₁ w₂ φ) δ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.rectangleAttenuation`. -/
lemma rectangleAttenuation_def (x₀ y₀ w₁ w₂ φ δ : ℝ) :
    rectangleAttenuation x₀ y₀ w₁ w₂ φ δ =
      figureAttenuation (rectangleRegion x₀ y₀ w₁ w₂ φ) δ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_06283.rectangleAttenuation`. -/
theorem rectangleAttenuation_apply (x₀ y₀ w₁ w₂ φ δ : ℝ) (xy : ℝ × ℝ) :
    rectangleAttenuation x₀ y₀ w₁ w₂ φ δ xy =
      figureAttenuation (rectangleRegion x₀ y₀ w₁ w₂ φ) δ xy := rfl

/-- Roto-translated precomposition form of `Papers.arxiv_2302_06283.rectangleAttenuation`. -/
theorem rectangleAttenuation_eq_comp_planarRotoTranslate (x₀ y₀ w₁ w₂ φ δ : ℝ) :
    rectangleAttenuation x₀ y₀ w₁ w₂ φ δ =
      fun xy ↦ Set.indicator (planarCenteredRect (w₁ / 2) (w₂ / 2)) (fun _ ↦ δ)
        (planarRotoTranslate x₀ y₀ φ xy) := by
  ext xy
  rw [rectangleAttenuation_def, figureAttenuation_def,
    rectangleRegion_eq_preimage_planarCenteredRect]
  rfl

/-- Closed rotated planar rectangle phantom determined by center $(x_0, y_0)$, side widths
`widthX > 0` and `widthY > 0`, counterclockwise rotation angle $\varphi$, and attenuation $\delta$.
-/
@[ext]
structure RectanglePhantom where
  /-- First coordinate $x_0$ of the rectangle center. -/
  x0 : ℝ
  /-- Second coordinate $y_0$ of the rectangle center. -/
  y0 : ℝ
  /-- Width $w_1$ along the local rotated $x$-axis. -/
  widthX : ℝ
  /-- Width $w_2$ along the local rotated $y$-axis. -/
  widthY : ℝ
  /-- Counterclockwise rotation angle $\varphi$ from the horizontal. -/
  phi : ℝ
  /-- Constant attenuation value $\delta$ inside the rectangle. -/
  delta : ℝ
  /-- Positivity of the first side width. -/
  widthX_pos : 0 < widthX
  /-- Positivity of the second side width. -/
  widthY_pos : 0 < widthY

namespace RectanglePhantom

/-- Rotated vertical infinite band associated with a `RectanglePhantom`. -/
noncomputable def verticalBand (R : RectanglePhantom) : Set (ℝ × ℝ) :=
  rotatedVerticalBand R.x0 R.y0 R.phi R.widthX

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.verticalBand`. -/
lemma verticalBand_def (R : RectanglePhantom) :
    R.verticalBand = rotatedVerticalBand R.x0 R.y0 R.phi R.widthX := rfl

/-- Rotated horizontal infinite band associated with a `RectanglePhantom`. -/
noncomputable def horizontalBand (R : RectanglePhantom) : Set (ℝ × ℝ) :=
  rotatedHorizontalBand R.x0 R.y0 R.phi R.widthY

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.horizontalBand`. -/
lemma horizontalBand_def (R : RectanglePhantom) :
    R.horizontalBand = rotatedHorizontalBand R.x0 R.y0 R.phi R.widthY := rfl

/-- Closed planar rectangle region associated with a `RectanglePhantom`. -/
noncomputable def region (R : RectanglePhantom) : Set (ℝ × ℝ) :=
  rectangleRegion R.x0 R.y0 R.widthX R.widthY R.phi

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.region`. -/
lemma region_def (R : RectanglePhantom) :
    R.region = rectangleRegion R.x0 R.y0 R.widthX R.widthY R.phi := rfl

/-- Decomposition of `R.region` as the intersection of `R.verticalBand` and
`R.horizontalBand`. -/
theorem region_eq_inter_bands (R : RectanglePhantom) :
    R.region = R.verticalBand ∩ R.horizontalBand := rfl

/-- Attenuation function associated with a `RectanglePhantom`. -/
noncomputable def attenuation (R : RectanglePhantom) : ℝ × ℝ → ℝ :=
  rectangleAttenuation R.x0 R.y0 R.widthX R.widthY R.phi R.delta

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.attenuation`. -/
lemma attenuation_def (R : RectanglePhantom) :
    R.attenuation = rectangleAttenuation R.x0 R.y0 R.widthX R.widthY R.phi R.delta := rfl

end RectanglePhantom

end BandAndRectangleDefinitions

section RectangleEntryExitAndSinogram

/-- Arc-length entry parameter along `sinogramLinePoint t θ` at which $l_{t, \theta}$ enters
`rectangleRegion x₀ y₀ w₁ w₂ φ` (shifted by $-x_0\sin\theta + y_0\cos\theta$ relative to the
local centered-rectangle entry parameter). -/
noncomputable def rectangleEntryParam (x₀ y₀ w₁ w₂ φ t θ : ℝ) : ℝ :=
  planarRectEntryParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
      (rotoTranslatedOffset x₀ y₀ t θ) -
    x₀ * Real.sin θ + y₀ * Real.cos θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.rectangleEntryParam`. -/
lemma rectangleEntryParam_def (x₀ y₀ w₁ w₂ φ t θ : ℝ) :
    rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ =
      planarRectEntryParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
          (rotoTranslatedOffset x₀ y₀ t θ) -
        x₀ * Real.sin θ + y₀ * Real.cos θ := rfl

/-- Arc-length exit parameter along `sinogramLinePoint t θ` at which $l_{t, \theta}$ exits
`rectangleRegion x₀ y₀ w₁ w₂ φ` (shifted by $-x_0\sin\theta + y_0\cos\theta$ relative to the
local centered-rectangle exit parameter). -/
noncomputable def rectangleExitParam (x₀ y₀ w₁ w₂ φ t θ : ℝ) : ℝ :=
  planarRectExitParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
      (rotoTranslatedOffset x₀ y₀ t θ) -
    x₀ * Real.sin θ + y₀ * Real.cos θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.rectangleExitParam`. -/
lemma rectangleExitParam_def (x₀ y₀ w₁ w₂ φ t θ : ℝ) :
    rectangleExitParam x₀ y₀ w₁ w₂ φ t θ =
      planarRectExitParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
          (rotoTranslatedOffset x₀ y₀ t θ) -
        x₀ * Real.sin θ + y₀ * Real.cos θ := rfl

/-- Planar entry point along `sinogramLinePoint t θ` for `rectangleRegion x₀ y₀ w₁ w₂ φ`. -/
noncomputable def rectangleEntryPoint (x₀ y₀ w₁ w₂ φ t θ : ℝ) : ℝ × ℝ :=
  sinogramLinePoint t θ (rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ)

/-- Definitional unfolding of `Papers.arxiv_2302_06283.rectangleEntryPoint`. -/
lemma rectangleEntryPoint_def (x₀ y₀ w₁ w₂ φ t θ : ℝ) :
    rectangleEntryPoint x₀ y₀ w₁ w₂ φ t θ =
      sinogramLinePoint t θ (rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ) := rfl

/-- Planar exit point along `sinogramLinePoint t θ` for `rectangleRegion x₀ y₀ w₁ w₂ φ`. -/
noncomputable def rectangleExitPoint (x₀ y₀ w₁ w₂ φ t θ : ℝ) : ℝ × ℝ :=
  sinogramLinePoint t θ (rectangleExitParam x₀ y₀ w₁ w₂ φ t θ)

/-- Definitional unfolding of `Papers.arxiv_2302_06283.rectangleExitPoint`. -/
lemma rectangleExitPoint_def (x₀ y₀ w₁ w₂ φ t θ : ℝ) :
    rectangleExitPoint x₀ y₀ w₁ w₂ φ t θ =
      sinogramLinePoint t θ (rectangleExitParam x₀ y₀ w₁ w₂ φ t θ) := rfl

/-- Closed-form analytical sinogram of a rotated rectangle of side widths $w_1, w_2$ centered at
$(x_0, y_0)$, rotated by $\varphi$, with attenuation $\delta$. -/
noncomputable def analyticalRectangleSinogram (x₀ y₀ w₁ w₂ φ δ t θ : ℝ) : ℝ :=
  δ *
    (planarRectExitParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
        (rotoTranslatedOffset x₀ y₀ t θ) -
      planarRectEntryParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
        (rotoTranslatedOffset x₀ y₀ t θ))

/-- Definitional unfolding of `Papers.arxiv_2302_06283.analyticalRectangleSinogram`. -/
lemma analyticalRectangleSinogram_def (x₀ y₀ w₁ w₂ φ δ t θ : ℝ) :
    analyticalRectangleSinogram x₀ y₀ w₁ w₂ φ δ t θ =
      δ *
        (planarRectExitParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
            (rotoTranslatedOffset x₀ y₀ t θ) -
          planarRectEntryParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
            (rotoTranslatedOffset x₀ y₀ t θ)) := rfl

namespace RectanglePhantom

/-- Arc-length entry parameter along `sinogramLinePoint t θ` for a `RectanglePhantom`. -/
noncomputable def entryParam (R : RectanglePhantom) (t θ : ℝ) : ℝ :=
  rectangleEntryParam R.x0 R.y0 R.widthX R.widthY R.phi t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.entryParam`. -/
lemma entryParam_def (R : RectanglePhantom) (t θ : ℝ) :
    R.entryParam t θ = rectangleEntryParam R.x0 R.y0 R.widthX R.widthY R.phi t θ := rfl

/-- Arc-length exit parameter along `sinogramLinePoint t θ` for a `RectanglePhantom`. -/
noncomputable def exitParam (R : RectanglePhantom) (t θ : ℝ) : ℝ :=
  rectangleExitParam R.x0 R.y0 R.widthX R.widthY R.phi t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.exitParam`. -/
lemma exitParam_def (R : RectanglePhantom) (t θ : ℝ) :
    R.exitParam t θ = rectangleExitParam R.x0 R.y0 R.widthX R.widthY R.phi t θ := rfl

/-- Planar entry point along `sinogramLinePoint t θ` for a `RectanglePhantom`. -/
noncomputable def entryPoint (R : RectanglePhantom) (t θ : ℝ) : ℝ × ℝ :=
  rectangleEntryPoint R.x0 R.y0 R.widthX R.widthY R.phi t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.entryPoint`. -/
lemma entryPoint_def (R : RectanglePhantom) (t θ : ℝ) :
    R.entryPoint t θ = rectangleEntryPoint R.x0 R.y0 R.widthX R.widthY R.phi t θ := rfl

/-- Planar exit point along `sinogramLinePoint t θ` for a `RectanglePhantom`. -/
noncomputable def exitPoint (R : RectanglePhantom) (t θ : ℝ) : ℝ × ℝ :=
  rectangleExitPoint R.x0 R.y0 R.widthX R.widthY R.phi t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.exitPoint`. -/
lemma exitPoint_def (R : RectanglePhantom) (t θ : ℝ) :
    R.exitPoint t θ = rectangleExitPoint R.x0 R.y0 R.widthX R.widthY R.phi t θ := rfl

/-- Closed-form analytical sinogram of a `RectanglePhantom`. -/
noncomputable def analyticalSinogram (R : RectanglePhantom) (t θ : ℝ) : ℝ :=
  analyticalRectangleSinogram R.x0 R.y0 R.widthX R.widthY R.phi R.delta t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.RectanglePhantom.analyticalSinogram`. -/
lemma analyticalSinogram_def (R : RectanglePhantom) (t θ : ℝ) :
    R.analyticalSinogram t θ =
      analyticalRectangleSinogram R.x0 R.y0 R.widthX R.widthY R.phi R.delta t θ := rfl

end RectanglePhantom

private lemma mem_rotatedVerticalBand_sinogramLinePoint_iff (x₀ y₀ φ w₁ t θ s : ℝ) :
    sinogramLinePoint t θ s ∈ rotatedVerticalBand x₀ y₀ φ w₁ ↔
      planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ)
        (s + x₀ * Real.sin θ - y₀ * Real.cos θ) ∈ planarVerticalBand (w₁ / 2) := by
  rw [mem_rotatedVerticalBand_iff, mem_planarVerticalBand_iff]
  have hfst := congrArg Prod.fst (rotoTranslatedPair_sinogramLinePoint x₀ y₀ φ t θ s)
  dsimp only at hfst
  rw [hfst, sinogramLinePoint_eq_planarRadonLinePoint]

private lemma mem_rotatedHorizontalBand_sinogramLinePoint_iff (x₀ y₀ φ w₂ t θ s : ℝ) :
    sinogramLinePoint t θ s ∈ rotatedHorizontalBand x₀ y₀ φ w₂ ↔
      planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ)
        (s + x₀ * Real.sin θ - y₀ * Real.cos θ) ∈ planarHorizontalBand (w₂ / 2) := by
  rw [mem_rotatedHorizontalBand_iff, mem_planarHorizontalBand_iff]
  have hsnd := congrArg Prod.snd (rotoTranslatedPair_sinogramLinePoint x₀ y₀ φ t θ s)
  dsimp only at hsnd
  rw [hsnd, sinogramLinePoint_eq_planarRadonLinePoint]

private lemma preimage_sinogramLinePoint_rotatedVerticalBand_eq_image (x₀ y₀ φ w₁ t θ : ℝ) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rotatedVerticalBand x₀ y₀ φ w₁} =
      (fun u : ℝ ↦ u - x₀ * Real.sin θ + y₀ * Real.cos θ) ''
        {u : ℝ |
          planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) u ∈
            planarVerticalBand (w₁ / 2)} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_rotatedVerticalBand_sinogramLinePoint_iff]
  constructor
  · intro hs
    exact ⟨s + x₀ * Real.sin θ - y₀ * Real.cos θ, hs, by ring⟩
  · rintro ⟨u, hu, rfl⟩
    have hshift :
        u - x₀ * Real.sin θ + y₀ * Real.cos θ + x₀ * Real.sin θ - y₀ * Real.cos θ = u := by
      ring
    rwa [hshift]

private lemma preimage_sinogramLinePoint_rotatedHorizontalBand_eq_image (x₀ y₀ φ w₂ t θ : ℝ) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rotatedHorizontalBand x₀ y₀ φ w₂} =
      (fun u : ℝ ↦ u - x₀ * Real.sin θ + y₀ * Real.cos θ) ''
        {u : ℝ |
          planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) u ∈
            planarHorizontalBand (w₂ / 2)} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_rotatedHorizontalBand_sinogramLinePoint_iff]
  constructor
  · intro hs
    exact ⟨s + x₀ * Real.sin θ - y₀ * Real.cos θ, hs, by ring⟩
  · rintro ⟨u, hu, rfl⟩
    have hshift :
        u - x₀ * Real.sin θ + y₀ * Real.cos θ + x₀ * Real.sin θ - y₀ * Real.cos θ = u := by
      ring
    rwa [hshift]

/-- Exact line-parameter interval where `sinogramLinePoint t θ` crosses the rotated vertical
infinite band `rotatedVerticalBand x₀ y₀ φ w₁` when $\sin(\theta - \varphi) \ne 0$. -/
theorem preimage_sinogramLinePoint_rotatedVerticalBand_of_sin_ne_zero {x₀ y₀ φ w₁ t θ : ℝ}
    (hsin : Real.sin (rotoTranslatedAngle θ φ) ≠ 0) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rotatedVerticalBand x₀ y₀ φ w₁} =
      Set.Icc
        (rotoTranslatedOffset x₀ y₀ t θ * Real.cos (rotoTranslatedAngle θ φ) /
            Real.sin (rotoTranslatedAngle θ φ) -
          (w₁ / 2) / |Real.sin (rotoTranslatedAngle θ φ)| -
          x₀ * Real.sin θ + y₀ * Real.cos θ)
        (rotoTranslatedOffset x₀ y₀ t θ * Real.cos (rotoTranslatedAngle θ φ) /
            Real.sin (rotoTranslatedAngle θ φ) +
          (w₁ / 2) / |Real.sin (rotoTranslatedAngle θ φ)| -
          x₀ * Real.sin θ + y₀ * Real.cos θ) := by
  rw [preimage_sinogramLinePoint_rotatedVerticalBand_eq_image,
    preimage_planarRadonLinePoint_planarVerticalBand_of_sin_ne_zero hsin]
  ext s
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hs1, hs2⟩
    refine ⟨s + x₀ * Real.sin θ - y₀ * Real.cos θ, ⟨by linarith, by linarith⟩, by ring⟩

/-- Exact line-parameter interval where `sinogramLinePoint t θ` crosses the rotated horizontal
infinite band `rotatedHorizontalBand x₀ y₀ φ w₂` when $\cos(\theta - \varphi) \ne 0$. -/
theorem preimage_sinogramLinePoint_rotatedHorizontalBand_of_cos_ne_zero {x₀ y₀ φ w₂ t θ : ℝ}
    (hcos : Real.cos (rotoTranslatedAngle θ φ) ≠ 0) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rotatedHorizontalBand x₀ y₀ φ w₂} =
      Set.Icc
        (-rotoTranslatedOffset x₀ y₀ t θ * Real.sin (rotoTranslatedAngle θ φ) /
            Real.cos (rotoTranslatedAngle θ φ) -
          (w₂ / 2) / |Real.cos (rotoTranslatedAngle θ φ)| -
          x₀ * Real.sin θ + y₀ * Real.cos θ)
        (-rotoTranslatedOffset x₀ y₀ t θ * Real.sin (rotoTranslatedAngle θ φ) /
            Real.cos (rotoTranslatedAngle θ φ) +
          (w₂ / 2) / |Real.cos (rotoTranslatedAngle θ φ)| -
          x₀ * Real.sin θ + y₀ * Real.cos θ) := by
  rw [preimage_sinogramLinePoint_rotatedHorizontalBand_eq_image,
    preimage_planarRadonLinePoint_planarHorizontalBand_of_cos_ne_zero hcos]
  ext s
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hs1, hs2⟩
    refine ⟨s + x₀ * Real.sin θ - y₀ * Real.cos θ, ⟨by linarith, by linarith⟩, by ring⟩

/-- Exact line-parameter intersection interval where `sinogramLinePoint t θ` crosses
`rectangleRegion x₀ y₀ w₁ w₂ φ` at oblique angles $\sin(\theta - \varphi) \ne 0$ and
$\cos(\theta - \varphi) \ne 0$, obtained by intersecting the vertical and horizontal band-crossing
intervals via `max` for entry and `min` for exit. -/
theorem preimage_sinogramLinePoint_rectangleRegion_of_ne_zero {x₀ y₀ w₁ w₂ φ t θ : ℝ}
    (hsin : Real.sin (rotoTranslatedAngle θ φ) ≠ 0)
    (hcos : Real.cos (rotoTranslatedAngle θ φ) ≠ 0) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ} =
      Set.Icc
        (max
          (rotoTranslatedOffset x₀ y₀ t θ * Real.cos (rotoTranslatedAngle θ φ) /
              Real.sin (rotoTranslatedAngle θ φ) -
            (w₁ / 2) / |Real.sin (rotoTranslatedAngle θ φ)| -
            x₀ * Real.sin θ + y₀ * Real.cos θ)
          (-rotoTranslatedOffset x₀ y₀ t θ * Real.sin (rotoTranslatedAngle θ φ) /
              Real.cos (rotoTranslatedAngle θ φ) -
            (w₂ / 2) / |Real.cos (rotoTranslatedAngle θ φ)| -
            x₀ * Real.sin θ + y₀ * Real.cos θ))
        (min
          (rotoTranslatedOffset x₀ y₀ t θ * Real.cos (rotoTranslatedAngle θ φ) /
              Real.sin (rotoTranslatedAngle θ φ) +
            (w₁ / 2) / |Real.sin (rotoTranslatedAngle θ φ)| -
            x₀ * Real.sin θ + y₀ * Real.cos θ)
          (-rotoTranslatedOffset x₀ y₀ t θ * Real.sin (rotoTranslatedAngle θ φ) /
              Real.cos (rotoTranslatedAngle θ φ) +
            (w₂ / 2) / |Real.cos (rotoTranslatedAngle θ φ)| -
            x₀ * Real.sin θ + y₀ * Real.cos θ)) := by
  change {s : ℝ | sinogramLinePoint t θ s ∈ rotatedVerticalBand x₀ y₀ φ w₁} ∩
      {s : ℝ | sinogramLinePoint t θ s ∈ rotatedHorizontalBand x₀ y₀ φ w₂} = _
  rw [preimage_sinogramLinePoint_rotatedVerticalBand_of_sin_ne_zero hsin,
    preimage_sinogramLinePoint_rotatedHorizontalBand_of_cos_ne_zero hcos,
    Set.Icc_inter_Icc]

private lemma mem_rectangleRegion_sinogramLinePoint_iff (x₀ y₀ w₁ w₂ φ t θ s : ℝ) :
    sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ ↔
      planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ)
        (s + x₀ * Real.sin θ - y₀ * Real.cos θ) ∈ planarCenteredRect (w₁ / 2) (w₂ / 2) := by
  rw [rectangleRegion_eq_preimage_planarCenteredRect, Set.mem_preimage,
    sinogramLinePoint_eq_planarRadonLinePoint, planarRotoTranslate_planarRadonLinePoint,
    rotoTranslatedAngle_apply, rotoTranslatedOffset_apply]

private lemma preimage_sinogramLinePoint_rectangleRegion_eq_image (x₀ y₀ w₁ w₂ φ t θ : ℝ) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ} =
      (fun u : ℝ ↦ u - x₀ * Real.sin θ + y₀ * Real.cos θ) ''
        {u : ℝ |
          planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) u ∈
            planarCenteredRect (w₁ / 2) (w₂ / 2)} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_rectangleRegion_sinogramLinePoint_iff]
  constructor
  · intro hs
    refine ⟨s + x₀ * Real.sin θ - y₀ * Real.cos θ, hs, ?_⟩
    ring
  · rintro ⟨u, hu, rfl⟩
    have hshift :
        u - x₀ * Real.sin θ + y₀ * Real.cos θ + x₀ * Real.sin θ - y₀ * Real.cos θ = u := by
      ring
    rwa [hshift]

private lemma preimage_sinogramLinePoint_rectangleRegion_nonempty_iff (x₀ y₀ w₁ w₂ φ t θ : ℝ) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ}.Nonempty ↔
      {u : ℝ |
        planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) u ∈
          planarCenteredRect (w₁ / 2) (w₂ / 2)}.Nonempty := by
  rw [preimage_sinogramLinePoint_rectangleRegion_eq_image]
  exact Set.image_nonempty

private lemma preimage_sinogramLinePoint_rectangleRegion_eq_empty_iff (x₀ y₀ w₁ w₂ φ t θ : ℝ) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ} = ∅ ↔
      {u : ℝ |
        planarRadonLinePoint (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) u ∈
          planarCenteredRect (w₁ / 2) (w₂ / 2)} = ∅ := by
  rw [preimage_sinogramLinePoint_rectangleRegion_eq_image]
  exact Set.image_eq_empty

/-- Chord-parameter ordering `rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ ≤
rectangleExitParam x₀ y₀ w₁ w₂ φ t θ` for $w_1 \ge 0$ and $w_2 \ge 0$. -/
theorem rectangleEntryParam_le_rectangleExitParam {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (x₀ y₀ φ t θ : ℝ) :
    rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ ≤ rectangleExitParam x₀ y₀ w₁ w₂ φ t θ := by
  rw [rectangleEntryParam_def, rectangleExitParam_def]
  have hle := planarRectEntryParam_le_planarRectExitParam (by linarith : 0 ≤ w₁ / 2)
    (by linarith : 0 ≤ w₂ / 2) (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ)
  linarith

/-- Chord-parameter ordering `R.entryParam t θ ≤ R.exitParam t θ` for a `RectanglePhantom`. -/
theorem RectanglePhantom.entryParam_le_exitParam (R : RectanglePhantom) (t θ : ℝ) :
    R.entryParam t θ ≤ R.exitParam t θ :=
  rectangleEntryParam_le_rectangleExitParam R.widthX_pos.le R.widthY_pos.le R.x0 R.y0 R.phi t θ

/-- Difference of local centered-rectangle exit and entry parameters in
`analyticalRectangleSinogram` agrees with `rectangleExitParam - rectangleEntryParam`. -/
theorem rectangleExitParam_sub_rectangleEntryParam (x₀ y₀ w₁ w₂ φ t θ : ℝ) :
    rectangleExitParam x₀ y₀ w₁ w₂ φ t θ - rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ =
      planarRectExitParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
          (rotoTranslatedOffset x₀ y₀ t θ) -
        planarRectEntryParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
          (rotoTranslatedOffset x₀ y₀ t θ) := by
  rw [rectangleExitParam_def, rectangleEntryParam_def]
  ring

/-- Whenever the line slice $\{s \in \mathbb{R} : \mathrm{sinogramLinePoint}\;t\;\theta\;s \in
\mathrm{rectangleRegion}\;x_0\;y_0\;w_1\;w_2\;\varphi\}$ is nonempty, it equals the closed
interval $[\mathrm{rectangleEntryParam}, \mathrm{rectangleExitParam}]$. -/
theorem preimage_sinogramLinePoint_rectangleRegion_of_nonempty {x₀ y₀ w₁ w₂ φ t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ}.Nonempty) :
    {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ} =
      Set.Icc (rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ) (rectangleExitParam x₀ y₀ w₁ w₂ φ t θ) := by
  have hne' := (preimage_sinogramLinePoint_rectangleRegion_nonempty_iff x₀ y₀ w₁ w₂ φ t θ).mp hne
  rw [preimage_sinogramLinePoint_rectangleRegion_eq_image,
    preimage_planarRadonLinePoint_planarCenteredRect_of_nonempty hne']
  ext s
  simp only [Set.mem_image, Set.mem_Icc, rectangleEntryParam_def, rectangleExitParam_def]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hs1, hs2⟩
    refine ⟨s + x₀ * Real.sin θ - y₀ * Real.cos θ, ⟨by linarith, by linarith⟩, by ring⟩

/-- Whenever a sinogram line intersects `R.region`, the line-parameter preimage equals
`Set.Icc (R.entryParam t θ) (R.exitParam t θ)`. -/
theorem RectanglePhantom.preimage_sinogramLinePoint_region_of_nonempty (R : RectanglePhantom)
    {t θ : ℝ} (hne : {s : ℝ | sinogramLinePoint t θ s ∈ R.region}.Nonempty) :
    {s : ℝ | sinogramLinePoint t θ s ∈ R.region} =
      Set.Icc (R.entryParam t θ) (R.exitParam t θ) :=
  preimage_sinogramLinePoint_rectangleRegion_of_nonempty hne

/-- When `sinogramLine t θ` intersects `rectangleRegion x₀ y₀ w₁ w₂ φ`, the entry point lies in
`rectangleRegion x₀ y₀ w₁ w₂ φ ∩ sinogramLine t θ`. -/
theorem rectangleEntryPoint_mem_inter {x₀ y₀ w₁ w₂ φ t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ}.Nonempty) :
    rectangleEntryPoint x₀ y₀ w₁ w₂ φ t θ ∈
      rectangleRegion x₀ y₀ w₁ w₂ φ ∩ sinogramLine t θ := by
  rcases hne with ⟨s₀, hs₀⟩
  have hs₀' : |rotoTranslatedX x₀ y₀ φ (sinogramLinePoint t θ s₀)| ≤ w₁ / 2 ∧
      |rotoTranslatedY x₀ y₀ φ (sinogramLinePoint t θ s₀)| ≤ w₂ / 2 := hs₀
  have hw₁ : 0 ≤ w₁ := by linarith [abs_nonneg (rotoTranslatedX x₀ y₀ φ (sinogramLinePoint t θ s₀))]
  have hw₂ : 0 ≤ w₂ := by linarith [abs_nonneg (rotoTranslatedY x₀ y₀ φ (sinogramLinePoint t θ s₀))]
  refine ⟨?_, sinogramLinePoint_mem_sinogramLine t θ _⟩
  change rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ ∈
    {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ}
  rw [preimage_sinogramLinePoint_rectangleRegion_of_nonempty ⟨s₀, hs₀⟩]
  exact ⟨le_rfl, rectangleEntryParam_le_rectangleExitParam hw₁ hw₂ x₀ y₀ φ t θ⟩

/-- When `sinogramLine t θ` intersects `rectangleRegion x₀ y₀ w₁ w₂ φ`, the exit point lies in
`rectangleRegion x₀ y₀ w₁ w₂ φ ∩ sinogramLine t θ`. -/
theorem rectangleExitPoint_mem_inter {x₀ y₀ w₁ w₂ φ t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ}.Nonempty) :
    rectangleExitPoint x₀ y₀ w₁ w₂ φ t θ ∈
      rectangleRegion x₀ y₀ w₁ w₂ φ ∩ sinogramLine t θ := by
  rcases hne with ⟨s₀, hs₀⟩
  have hs₀' : |rotoTranslatedX x₀ y₀ φ (sinogramLinePoint t θ s₀)| ≤ w₁ / 2 ∧
      |rotoTranslatedY x₀ y₀ φ (sinogramLinePoint t θ s₀)| ≤ w₂ / 2 := hs₀
  have hw₁ : 0 ≤ w₁ := by linarith [abs_nonneg (rotoTranslatedX x₀ y₀ φ (sinogramLinePoint t θ s₀))]
  have hw₂ : 0 ≤ w₂ := by linarith [abs_nonneg (rotoTranslatedY x₀ y₀ φ (sinogramLinePoint t θ s₀))]
  refine ⟨?_, sinogramLinePoint_mem_sinogramLine t θ _⟩
  change rectangleExitParam x₀ y₀ w₁ w₂ φ t θ ∈
    {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ}
  rw [preimage_sinogramLinePoint_rectangleRegion_of_nonempty ⟨s₀, hs₀⟩]
  exact ⟨rectangleEntryParam_le_rectangleExitParam hw₁ hw₂ x₀ y₀ φ t θ, le_rfl⟩

/-- When `sinogramLine t θ` intersects `R.region`, `R.entryPoint t θ` lies in
`R.region ∩ sinogramLine t θ`. -/
theorem RectanglePhantom.entryPoint_mem_inter (R : RectanglePhantom) {t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ R.region}.Nonempty) :
    R.entryPoint t θ ∈ R.region ∩ sinogramLine t θ :=
  rectangleEntryPoint_mem_inter hne

/-- When `sinogramLine t θ` intersects `R.region`, `R.exitPoint t θ` lies in
`R.region ∩ sinogramLine t θ`. -/
theorem RectanglePhantom.exitPoint_mem_inter (R : RectanglePhantom) {t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ R.region}.Nonempty) :
    R.exitPoint t θ ∈ R.region ∩ sinogramLine t θ :=
  rectangleExitPoint_mem_inter hne

/-- When `sinogramLine t θ` misses `rectangleRegion x₀ y₀ w₁ w₂ φ` ($w_1 \ge 0$, $w_2 \ge 0$), the
entry and exit parameters agree (and hence the entry and exit points coincide). -/
theorem rectangleEntryParam_eq_exitParam_of_preimage_eq_empty {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) {x₀ y₀ φ t θ : ℝ}
    (hemp : {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ} = ∅) :
    rectangleEntryParam x₀ y₀ w₁ w₂ φ t θ = rectangleExitParam x₀ y₀ w₁ w₂ φ t θ := by
  have hemp' := (preimage_sinogramLinePoint_rectangleRegion_eq_empty_iff x₀ y₀ w₁ w₂ φ t θ).mp hemp
  rcases planarRectParams_eq_zero_of_preimage_eq_empty (by linarith : 0 ≤ w₁ / 2)
    (by linarith : 0 ≤ w₂ / 2) hemp' with ⟨h1, h2⟩
  rw [rectangleEntryParam_def, rectangleExitParam_def, h1, h2]

/-- When `sinogramLine t θ` misses `rectangleRegion x₀ y₀ w₁ w₂ φ` ($w_1 \ge 0$, $w_2 \ge 0$), the
entry and exit points coincide (`rectangleEntryPoint = rectangleExitPoint`). -/
theorem rectangleEntryPoint_eq_exitPoint_of_preimage_eq_empty {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) {x₀ y₀ φ t θ : ℝ}
    (hemp : {s : ℝ | sinogramLinePoint t θ s ∈ rectangleRegion x₀ y₀ w₁ w₂ φ} = ∅) :
    rectangleEntryPoint x₀ y₀ w₁ w₂ φ t θ = rectangleExitPoint x₀ y₀ w₁ w₂ φ t θ := by
  rw [rectangleEntryPoint_def, rectangleExitPoint_def,
    rectangleEntryParam_eq_exitParam_of_preimage_eq_empty hw₁ hw₂ hemp]

/-- When `sinogramLine t θ` misses `R.region`, `R.entryPoint t θ = R.exitPoint t θ`. -/
theorem RectanglePhantom.entryPoint_eq_exitPoint_of_preimage_eq_empty (R : RectanglePhantom)
    {t θ : ℝ} (hemp : {s : ℝ | sinogramLinePoint t θ s ∈ R.region} = ∅) :
    R.entryPoint t θ = R.exitPoint t θ :=
  rectangleEntryPoint_eq_exitPoint_of_preimage_eq_empty R.widthX_pos.le R.widthY_pos.le hemp

/-- Parameter-level analytical sinogram evaluation for a rotated rectangle of side widths
$w_1 \ge 0$, $w_2 \ge 0$. -/
theorem radonSinogram_rectangleAttenuation {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (x₀ y₀ φ δ t θ : ℝ) :
    radonSinogram (rectangleAttenuation x₀ y₀ w₁ w₂ φ δ) t θ =
      analyticalRectangleSinogram x₀ y₀ w₁ w₂ φ δ t θ := by
  rw [rectangleAttenuation_eq_comp_planarRotoTranslate, radonSinogram_eq_planarRadonTransform]
  have hcomp :
      planarRadonTransform
          (fun xy : ℝ × ℝ ↦
            Set.indicator (planarCenteredRect (w₁ / 2) (w₂ / 2)) (fun _ ↦ δ)
              (planarRotoTranslate x₀ y₀ φ xy))
          θ t =
        planarRadonTransform
          (Set.indicator (planarCenteredRect (w₁ / 2) (w₂ / 2)) (fun _ ↦ δ))
          (rotoTranslatedAngle θ φ) (rotoTranslatedOffset x₀ y₀ t θ) :=
    planarRadonTransform_comp_planarRotoTranslate _ x₀ y₀ φ θ t
  rw [hcomp,
    planarRadonTransform_indicator_planarCenteredRect (by linarith : 0 ≤ w₁ / 2)
      (by linarith : 0 ≤ w₂ / 2),
    analyticalRectangleSinogram_def]

/-- Euclidean distance between `rectangleExitPoint` and `rectangleEntryPoint` equals the local
chord length `planarRectExitParam - planarRectEntryParam` for $w_1 \ge 0$ and $w_2 \ge 0$. -/
theorem dist_rectangleExitPoint_entryPoint {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (x₀ y₀ φ t θ : ℝ) :
    dist (planarEuclideanEquiv (rectangleExitPoint x₀ y₀ w₁ w₂ φ t θ))
        (planarEuclideanEquiv (rectangleEntryPoint x₀ y₀ w₁ w₂ φ t θ)) =
      planarRectExitParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
          (rotoTranslatedOffset x₀ y₀ t θ) -
        planarRectEntryParam (w₁ / 2) (w₂ / 2) (rotoTranslatedAngle θ φ)
          (rotoTranslatedOffset x₀ y₀ t θ) := by
  rw [rectangleExitPoint_def, rectangleEntryPoint_def,
    dist_sinogramLinePoint_of_le (rectangleEntryParam_le_rectangleExitParam hw₁ hw₂ x₀ y₀ φ t θ),
    rectangleExitParam_sub_rectangleEntryParam]

/-- Closed-form analytical sinogram theorem for a `RectanglePhantom`. -/
theorem radonSinogram_rectanglePhantom (R : RectanglePhantom) (t θ : ℝ) :
    radonSinogram R.attenuation t θ = R.analyticalSinogram t θ :=
  radonSinogram_rectangleAttenuation R.widthX_pos.le R.widthY_pos.le R.x0 R.y0 R.phi R.delta t θ

/-- Entry–exit Euclidean chord-distance sinogram theorem for a `RectanglePhantom`: for every
$(t, \theta) \in \mathbb{R}^2$, `radonSinogram R.attenuation t θ` equals `R.delta` times the
Euclidean distance between `R.exitPoint t θ` and `R.entryPoint t θ`. -/
theorem radonSinogram_rectanglePhantom_eq_mul_dist (R : RectanglePhantom) (t θ : ℝ) :
    radonSinogram R.attenuation t θ =
      R.delta *
        dist (planarEuclideanEquiv (R.exitPoint t θ))
          (planarEuclideanEquiv (R.entryPoint t θ)) := by
  rw [radonSinogram_rectanglePhantom, RectanglePhantom.analyticalSinogram_def,
    analyticalRectangleSinogram_def, RectanglePhantom.exitPoint_def,
    RectanglePhantom.entryPoint_def,
    dist_rectangleExitPoint_entryPoint R.widthX_pos.le R.widthY_pos.le]

/-- Generic-angle explicit trigonometric formula for `radonSinogram R.attenuation t θ` when
$\sin(\theta - R.\varphi) \ne 0$ and $\cos(\theta - R.\varphi) \ne 0$. -/
theorem radonSinogram_rectanglePhantom_of_ne_zero (R : RectanglePhantom) {t θ : ℝ}
    (hsin : Real.sin (θ - R.phi) ≠ 0) (hcos : Real.cos (θ - R.phi) ≠ 0) :
    radonSinogram R.attenuation t θ =
      R.delta * max 0
        (min (min (R.widthX / |Real.sin (θ - R.phi)|) (R.widthY / |Real.cos (θ - R.phi)|))
          (((R.widthX / 2) * |Real.cos (θ - R.phi)| + (R.widthY / 2) * |Real.sin (θ - R.phi)| -
              |t - R.x0 * Real.cos θ - R.y0 * Real.sin θ|) /
            (|Real.sin (θ - R.phi)| * |Real.cos (θ - R.phi)|))) := by
  rw [radonSinogram_rectanglePhantom, RectanglePhantom.analyticalSinogram_def,
    analyticalRectangleSinogram_def, rotoTranslatedAngle_apply, rotoTranslatedOffset_apply,
    planarRectExitParam_sub_planarRectEntryParam_of_ne_zero hsin hcos]
  have hwX : 2 * (R.widthX / 2) = R.widthX := by ring
  have hwY : 2 * (R.widthY / 2) = R.widthY := by ring
  rw [hwX, hwY]

/-- Axis-aligned formula for `radonSinogram R.attenuation t θ` when
$\sin(\theta - R.\varphi) = 0$. -/
theorem radonSinogram_rectanglePhantom_of_sin_eq_zero (R : RectanglePhantom) {t θ : ℝ}
    (hsin : Real.sin (θ - R.phi) = 0) :
    radonSinogram R.attenuation t θ =
      if |t - R.x0 * Real.cos θ - R.y0 * Real.sin θ| ≤ R.widthX / 2 then R.delta * R.widthY
      else 0 := by
  rw [radonSinogram_rectanglePhantom, RectanglePhantom.analyticalSinogram_def,
    analyticalRectangleSinogram_def, planarRectEntryParam_def, planarRectExitParam_def,
    rotoTranslatedAngle_apply, rotoTranslatedOffset_apply]
  simp only [hsin, ↓reduceIte]
  split_ifs <;> ring

/-- Axis-aligned formula for `radonSinogram R.attenuation t θ` when
$\cos(\theta - R.\varphi) = 0$. -/
theorem radonSinogram_rectanglePhantom_of_cos_eq_zero (R : RectanglePhantom) {t θ : ℝ}
    (hcos : Real.cos (θ - R.phi) = 0) :
    radonSinogram R.attenuation t θ =
      if |t - R.x0 * Real.cos θ - R.y0 * Real.sin θ| ≤ R.widthY / 2 then R.delta * R.widthX
      else 0 := by
  have hsin : Real.sin (θ - R.phi) ≠ 0 := by
    intro h
    have hsq := Real.cos_sq_add_sin_sq (θ - R.phi)
    rw [hcos, h] at hsq
    norm_num at hsq
  rw [radonSinogram_rectanglePhantom, RectanglePhantom.analyticalSinogram_def,
    analyticalRectangleSinogram_def, planarRectEntryParam_def, planarRectExitParam_def,
    rotoTranslatedAngle_apply, rotoTranslatedOffset_apply]
  simp only [hsin, hcos, ↓reduceIte]
  split_ifs <;> ring

/-- Open rotated planar rectangle
$\{(x, y) : |\hat{x}(x, y)| < w_1 / 2 \land |\hat{y}(x, y)| < w_2 / 2\}$. -/
noncomputable def openRectangleRegion (x₀ y₀ w₁ w₂ φ : ℝ) : Set (ℝ × ℝ) :=
  {xy : ℝ × ℝ | |rotoTranslatedX x₀ y₀ φ xy| < w₁ / 2 ∧ |rotoTranslatedY x₀ y₀ φ xy| < w₂ / 2}

/-- Definitional unfolding of `Papers.arxiv_2302_06283.openRectangleRegion`. -/
lemma openRectangleRegion_def (x₀ y₀ w₁ w₂ φ : ℝ) :
    openRectangleRegion x₀ y₀ w₁ w₂ φ =
      {xy : ℝ × ℝ | |rotoTranslatedX x₀ y₀ φ xy| < w₁ / 2 ∧
        |rotoTranslatedY x₀ y₀ φ xy| < w₂ / 2} :=
  rfl

/-- Preimage identification of `Papers.arxiv_2302_06283.openRectangleRegion` with
`MeasureTheory.planarCenteredOpenRect (w₁ / 2) (w₂ / 2)`. -/
theorem openRectangleRegion_eq_preimage_planarCenteredOpenRect (x₀ y₀ w₁ w₂ φ : ℝ) :
    openRectangleRegion x₀ y₀ w₁ w₂ φ =
      planarRotoTranslate x₀ y₀ φ ⁻¹' planarCenteredOpenRect (w₁ / 2) (w₂ / 2) := by
  ext xy
  simp only [openRectangleRegion_def, Set.mem_ofPred_eq, Set.mem_preimage,
    mem_planarCenteredOpenRect_iff, ← rotoTranslatedPair_eq_planarRotoTranslate]

/-- Open-rectangle sinogram agreement for a `RectanglePhantom` at all non-axis-aligned angles
$\sin(\theta - R.\varphi) \ne 0$ and $\cos(\theta - R.\varphi) \ne 0$. -/
theorem radonSinogram_openRectangleRegion_eq_rectanglePhantom (R : RectanglePhantom) {t θ : ℝ}
    (hsin : Real.sin (θ - R.phi) ≠ 0) (hcos : Real.cos (θ - R.phi) ≠ 0) :
    radonSinogram
        (figureAttenuation (openRectangleRegion R.x0 R.y0 R.widthX R.widthY R.phi) R.delta) t θ =
      radonSinogram R.attenuation t θ := by
  rw [radonSinogram_eq_planarRadonTransform, radonSinogram_eq_planarRadonTransform,
    RectanglePhantom.attenuation_def, rectangleAttenuation_def,
    openRectangleRegion_eq_preimage_planarCenteredOpenRect,
    rectangleRegion_eq_preimage_planarCenteredRect]
  simp_rw [figureAttenuation_def]
  rw [planarRadonTransform_indicator_preimage_planarRotoTranslate,
    planarRadonTransform_indicator_preimage_planarRotoTranslate]
  exact planarRadonTransform_indicator_planarCenteredOpenRect hsin hcos (R.widthX / 2)
    (R.widthY / 2) R.delta _

end RectangleEntryExitAndSinogram

section RectangleRegularityAndSuperposition

/-- Compactness of `rectangleRegion x₀ y₀ w₁ w₂ φ` in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_rectangleRegion (x₀ y₀ w₁ w₂ φ : ℝ) :
    IsCompact (rectangleRegion x₀ y₀ w₁ w₂ φ) := by
  rw [rectangleRegion_eq_preimage_planarCenteredRect,
    ← (planarRotoTranslateHomeomorph x₀ y₀ φ).isCompact_image]
  have himg :
      planarRotoTranslateHomeomorph x₀ y₀ φ ''
          (planarRotoTranslate x₀ y₀ φ ⁻¹' planarCenteredRect (w₁ / 2) (w₂ / 2)) =
        planarCenteredRect (w₁ / 2) (w₂ / 2) :=
    (planarRotoTranslateHomeomorph x₀ y₀ φ).surjective.image_preimage _
  rw [himg]
  exact isCompact_planarCenteredRect (w₁ / 2) (w₂ / 2)

/-- Borel measurability of `rectangleRegion x₀ y₀ w₁ w₂ φ` in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_rectangleRegion (x₀ y₀ w₁ w₂ φ : ℝ) :
    MeasurableSet (rectangleRegion x₀ y₀ w₁ w₂ φ) :=
  (isCompact_rectangleRegion x₀ y₀ w₁ w₂ φ).isClosed.measurableSet

/-- Compact support of `rectangleAttenuation x₀ y₀ w₁ w₂ φ δ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem hasCompactSupport_rectangleAttenuation (x₀ y₀ w₁ w₂ φ δ : ℝ) :
    HasCompactSupport (rectangleAttenuation x₀ y₀ w₁ w₂ φ δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_rectangleRegion x₀ y₀ w₁ w₂ φ)
    Set.support_indicator_subset

/-- Two-dimensional Lebesgue integrability of `rectangleAttenuation x₀ y₀ w₁ w₂ φ δ` for
$w_1 \ge 0$ and $w_2 \ge 0$. -/
theorem integrable_rectangleAttenuation {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (x₀ y₀ φ δ : ℝ) :
    Integrable (rectangleAttenuation x₀ y₀ w₁ w₂ φ δ) volume := by
  rw [rectangleAttenuation_eq_comp_planarRotoTranslate,
    integrable_comp_planarRotoTranslate_iff
      (Set.indicator (planarCenteredRect (w₁ / 2) (w₂ / 2)) (fun _ ↦ δ)) x₀ y₀ φ]
  exact integrable_indicator_planarCenteredRect (by linarith : 0 ≤ w₁ / 2)
    (by linarith : 0 ≤ w₂ / 2) δ

/-- Two-dimensional Lebesgue integral $\int_{\mathbb{R} \times \mathbb{R}}
\mathrm{rectangleAttenuation} = \delta w_1 w_2$ for $w_1 \ge 0$ and $w_2 \ge 0$. -/
theorem integral_rectangleAttenuation {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (x₀ y₀ φ δ : ℝ) :
    (∫ xy : ℝ × ℝ, rectangleAttenuation x₀ y₀ w₁ w₂ φ δ xy) = δ * w₁ * w₂ := by
  rw [rectangleAttenuation_eq_comp_planarRotoTranslate,
    integral_comp_planarRotoTranslate
      (Set.indicator (planarCenteredRect (w₁ / 2) (w₂ / 2)) (fun _ ↦ δ)) x₀ y₀ φ,
    integral_indicator_planarCenteredRect (by linarith : 0 ≤ w₁ / 2)
      (by linarith : 0 ≤ w₂ / 2) δ]
  ring

/-- Two-dimensional Lebesgue integral $\int_{\mathbb{R} \times \mathbb{R}} R.\mathrm{attenuation}
= R.\delta \cdot R.\mathrm{widthX} \cdot R.\mathrm{widthY}$ for a `RectanglePhantom`. -/
theorem integral_rectanglePhantom_attenuation (R : RectanglePhantom) :
    (∫ xy : ℝ × ℝ, R.attenuation xy) = R.delta * R.widthX * R.widthY :=
  integral_rectangleAttenuation R.widthX_pos.le R.widthY_pos.le R.x0 R.y0 R.phi R.delta

/-- Two-dimensional Lebesgue volume $\mathrm{vol}(\mathrm{rectangleRegion}\;x_0\;y_0\;w_1\;w_2\;
\varphi) = w_1 w_2$ for $w_1 \ge 0$ and $w_2 \ge 0$. -/
theorem volume_rectangleRegion {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (x₀ y₀ φ : ℝ) :
    volume (rectangleRegion x₀ y₀ w₁ w₂ φ) = ENNReal.ofReal (w₁ * w₂) := by
  rw [rectangleRegion_eq_preimage_planarCenteredRect,
    (measurePreserving_planarRotoTranslate x₀ y₀ φ).measure_preimage
      (measurableSet_planarCenteredRect (w₁ / 2) (w₂ / 2)).nullMeasurableSet,
    volume_planarCenteredRect (by linarith : 0 ≤ w₁ / 2) (by linarith : 0 ≤ w₂ / 2)]
  congr 1
  ring

/-- Unconditional line integrability of `rectangleAttenuation x₀ y₀ w₁ w₂ φ δ` along
`sinogramLinePoint t θ` for $w_1 \ge 0$ and $w_2 \ge 0$. -/
theorem integrable_sinogramLinePoint_rectangleAttenuation {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (x₀ y₀ φ δ t θ : ℝ) :
    Integrable (fun s : ℝ ↦ rectangleAttenuation x₀ y₀ w₁ w₂ φ δ (sinogramLinePoint t θ s))
      volume := by
  rw [rectangleAttenuation_eq_comp_planarRotoTranslate]
  change Integrable
    (fun s : ℝ ↦
      Set.indicator (planarCenteredRect (w₁ / 2) (w₂ / 2)) (fun _ ↦ δ)
        (rotoTranslatedX x₀ y₀ φ (sinogramLinePoint t θ s),
          rotoTranslatedY x₀ y₀ φ (sinogramLinePoint t θ s)))
    volume
  rw [integrable_sinogramLinePoint_rotoTranslated_iff
    (Set.indicator (planarCenteredRect (w₁ / 2) (w₂ / 2)) (fun _ ↦ δ)) x₀ y₀ φ t θ]
  simp_rw [sinogramLinePoint_eq_planarRadonLinePoint]
  exact integrable_planarRadonLinePoint_indicator_planarCenteredRect
    (by linarith : 0 ≤ w₁ / 2) (by linarith : 0 ≤ w₂ / 2) δ _ _

/-- Total sinogram mass conservation for a `RectanglePhantom`:
$\int_{\mathbb{R}} R(\mathrm{attenuation})(t, \theta)\,dt = R.\delta \cdot R.\mathrm{widthX}
\cdot R.\mathrm{widthY}$. -/
theorem integral_radonSinogram_rectanglePhantom (R : RectanglePhantom) (θ : ℝ) :
    (∫ t : ℝ, radonSinogram R.attenuation t θ) = R.delta * R.widthX * R.widthY := by
  rw [RectanglePhantom.attenuation_def,
    integral_radonSinogram
      (integrable_rectangleAttenuation R.widthX_pos.le R.widthY_pos.le R.x0 R.y0 R.phi R.delta) θ]
  exact integral_rectangleAttenuation R.widthX_pos.le R.widthY_pos.le R.x0 R.y0 R.phi R.delta

/-- Superposed attenuation function of a finite list of `RectanglePhantom`s. -/
noncomputable def multiRectangleAttenuation (rs : List RectanglePhantom) (xy : ℝ × ℝ) : ℝ :=
  (rs.map (fun R ↦ R.attenuation xy)).sum

/-- Definitional unfolding of `Papers.arxiv_2302_06283.multiRectangleAttenuation`. -/
lemma multiRectangleAttenuation_def (rs : List RectanglePhantom) (xy : ℝ × ℝ) :
    multiRectangleAttenuation rs xy = (rs.map (fun R ↦ R.attenuation xy)).sum := rfl

/-- Superposed closed-form analytical sinogram of a finite list of `RectanglePhantom`s. -/
noncomputable def multiRectangleAnalyticalSinogram
    (rs : List RectanglePhantom) (t θ : ℝ) : ℝ :=
  (rs.map (fun R ↦ R.analyticalSinogram t θ)).sum

/-- Definitional unfolding of `Papers.arxiv_2302_06283.multiRectangleAnalyticalSinogram`. -/
lemma multiRectangleAnalyticalSinogram_def (rs : List RectanglePhantom) (t θ : ℝ) :
    multiRectangleAnalyticalSinogram rs t θ =
      (rs.map (fun R ↦ R.analyticalSinogram t θ)).sum := rfl

/-- Exact multi-rectangle sinogram superposition theorem: for any list of `RectanglePhantom`s and
all $(t, \theta) \in \mathbb{R}^2$, `radonSinogram (multiRectangleAttenuation rs) t θ` equals the
sum of the individual analytical rectangle sinograms. -/
theorem radonSinogram_multiRectangleAttenuation (rs : List RectanglePhantom) (t θ : ℝ) :
    radonSinogram (multiRectangleAttenuation rs) t θ =
      multiRectangleAnalyticalSinogram rs t θ := by
  have hint : ∀ R ∈ rs,
      Integrable (fun s : ℝ ↦ R.attenuation (sinogramLinePoint t θ s)) volume :=
    fun R _ ↦ integrable_sinogramLinePoint_rectangleAttenuation
      R.widthX_pos.le R.widthY_pos.le R.x0 R.y0 R.phi R.delta t θ
  have hfun : multiRectangleAttenuation rs = fun xy ↦ (rs.map (fun R ↦ R.attenuation xy)).sum :=
    rfl
  rw [hfun, radonSinogram_list_map_sum rs (fun R xy ↦ R.attenuation xy) t θ hint,
    multiRectangleAnalyticalSinogram_def]
  congr 1
  exact List.map_congr_left fun R _ ↦ radonSinogram_rectanglePhantom R t θ

/-- Overlap additivity for a pair of `RectanglePhantom`s: at any point
$xy \in R_1.\mathrm{region} \cap R_2.\mathrm{region}$, the superposed attenuation equals
$R_1.\delta + R_2.\delta$. -/
theorem multiRectangleAttenuation_pair_mem_inter (R₁ R₂ : RectanglePhantom) {xy : ℝ × ℝ}
    (h : xy ∈ R₁.region ∩ R₂.region) :
    multiRectangleAttenuation [R₁, R₂] xy = R₁.delta + R₂.delta := by
  have h₁ : R₁.attenuation xy = R₁.delta := figureAttenuation_of_mem R₁.delta h.1
  have h₂ : R₂.attenuation xy = R₂.delta := figureAttenuation_of_mem R₂.delta h.2
  simp [multiRectangleAttenuation_def, h₁, h₂]

end RectangleRegularityAndSuperposition

section RectangleWitness

/-- Concrete rotated off-center non-square `RectanglePhantom` witness with center $(-1, 1)$, side
widths $w_1 = 4$, $w_2 = 2$, rotation $\pi / 3$, and attenuation $3 / 2$. -/
noncomputable def sampleRotatedRectanglePhantom : RectanglePhantom where
  x0 := -1
  y0 := 1
  widthX := 4
  widthY := 2
  phi := Real.pi / 3
  delta := 3 / 2
  widthX_pos := by norm_num
  widthY_pos := by norm_num

/-- Non-square asymmetry (`widthX ≠ widthY`) and exact area mass of
`sampleRotatedRectanglePhantom`. -/
theorem sampleRotatedRectanglePhantom_width_ne_and_integral :
    sampleRotatedRectanglePhantom.widthX ≠ sampleRotatedRectanglePhantom.widthY ∧
      (∫ xy : ℝ × ℝ, sampleRotatedRectanglePhantom.attenuation xy) = 12 := by
  refine ⟨by norm_num [sampleRotatedRectanglePhantom], ?_⟩
  rw [integral_rectanglePhantom_attenuation]
  simp [sampleRotatedRectanglePhantom]
  norm_num

end RectangleWitness

end Papers.arxiv_2302_06283
