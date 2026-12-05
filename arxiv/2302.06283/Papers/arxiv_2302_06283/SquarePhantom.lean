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

public import Papers.arxiv_2302_06283.RectanglePhantom

/-!
# Analytical Sinogram of Five-Parameter Rotated Square Phantoms

This module formalizes the analytical Radon transform (exact sinogram) of 5-parameter rotated
square phantoms and multi-square superpositions from Section 2 (`\begin{phm}[Phantom of squares]`)
of Monica Dessole, Marta Gatto, Davide Poggiali, and Francesca Tedeschi, *Exact sinogram: an
analytical approach to the Radon transform of phantoms* (`arXiv:2302.06283v1`,
`ArticoloJOSS.tex`):

1. **Five-parameter rotated squares via orthogonal infinite bands**:
   `squareRegion`, `squareAttenuation`, `SquarePhantom` (parametrized by center $(x_0, y_0)$, side
   length $w > 0$, counterclockwise rotation angle $\varphi$, and attenuation value $\delta$), and
   the canonical embedding `SquarePhantom.toRectanglePhantom`.
2. **Band-crossing entry/exit points and chord-distance sinogram**:
   `squareEntryParam`, `squareExitParam`, `squareEntryPoint`, `squareExitPoint`, and
   `analyticalSquareSinogram`, proving that `radonSinogram S.attenuation t θ` equals `S.delta` times
   the Euclidean distance between `S.exitPoint t θ` and `S.entryPoint t θ` across all $(t, \theta)
   \in \mathbb{R}^2$ (`radonSinogram_squarePhantom_eq_mul_dist`), matches
   `S.analyticalSinogram t θ`, specializes to explicit generic and axis-aligned trigonometric
   formulas, and agrees with `openSquareRegion` off axis-aligned directions.
3. **Compactness, area, multi-square superposition, and overlapping witnesses**:
   compactness, `HasCompactSupport`, 2D Lebesgue integral $\delta w^2$, unconditional line
   integrability, total sinogram mass conservation, `multiSquareAttenuation` and
   `radonSinogram_multiSquareAttenuation` with overlap additivity, and concrete single and
   overlapping square phantom witnesses (`sampleRotatedSquarePhantom`,
   `sampleOverlappingSquarePhantoms`).

## Main declarations

- `Papers.arxiv_2302_06283.squareRegion`, `Papers.arxiv_2302_06283.squareAttenuation`,
  `Papers.arxiv_2302_06283.SquarePhantom`,
  `Papers.arxiv_2302_06283.SquarePhantom.toRectanglePhantom`: closed rotated square regions as
  orthogonal band intersections, constant attenuations, and 5-parameter square phantoms.
- `Papers.arxiv_2302_06283.SquarePhantom` band-crossing theorems
  (`preimage_sinogramLinePoint_verticalBand_of_sin_ne_zero`,
  `preimage_sinogramLinePoint_horizontalBand_of_cos_ne_zero`,
  `preimage_sinogramLinePoint_region_of_ne_zero`),
  `Papers.arxiv_2302_06283.squareEntryParam`, `Papers.arxiv_2302_06283.squareExitParam`,
  `Papers.arxiv_2302_06283.squareEntryPoint`, `Papers.arxiv_2302_06283.squareExitPoint`,
  `Papers.arxiv_2302_06283.analyticalSquareSinogram`,
  `Papers.arxiv_2302_06283.radonSinogram_squarePhantom_eq_mul_dist`,
  `Papers.arxiv_2302_06283.radonSinogram_squarePhantom`,
  `Papers.arxiv_2302_06283.radonSinogram_squarePhantom_of_ne_zero`: square band-crossing
  intervals, band-crossing entry/exit points, Euclidean chord-distance sinogram identity, and
  closed-form trigonometric evaluations.
- `Papers.arxiv_2302_06283.multiSquareAttenuation`,
  `Papers.arxiv_2302_06283.multiSquareAnalyticalSinogram`,
  `Papers.arxiv_2302_06283.radonSinogram_multiSquareAttenuation`,
  `Papers.arxiv_2302_06283.sampleRotatedSquarePhantom`,
  `Papers.arxiv_2302_06283.sampleOverlappingSquarePhantoms`: multi-square superposition, overlap
  additivity, and non-degenerate witnesses.

## Source correspondence

From `ArticoloJOSS.tex` (`arXiv:2302.06283v1`, Section 2):
- Lines 131--132 (`\begin{phm}[Phantom of squares]`, 5-parameter rotated square as intersection of
  vertical and horizontal bands): `squareRegion`, `squareRegion_def`,
  `squareRegion_eq_rectangleRegion`, `squareRegion_eq_inter_bands`, `mem_squareRegion_iff`,
  `squareRegion_eq_preimage_planarCenteredRect`, `squareAttenuation`, `squareAttenuation_def`,
  `squareAttenuation_eq_rectangleAttenuation`, `squareAttenuation_apply`, `SquarePhantom`,
  `SquarePhantom.toRectanglePhantom`, `SquarePhantom.toRectanglePhantom_def`,
  `SquarePhantom.verticalBand`, `SquarePhantom.verticalBand_def`, `SquarePhantom.horizontalBand`,
  `SquarePhantom.horizontalBand_def`, `SquarePhantom.region`, `SquarePhantom.region_def`,
  `SquarePhantom.region_eq_inter_bands`, `SquarePhantom.attenuation`,
  `SquarePhantom.attenuation_def`, `SquarePhantom.toRectanglePhantom_region`,
  `SquarePhantom.toRectanglePhantom_attenuation`.
- Line 142 (band-crossing entry and exit points and chord-distance sinogram):
  `squareEntryParam`, `squareEntryParam_def`, `squareExitParam`, `squareExitParam_def`,
  `squareEntryPoint`, `squareEntryPoint_def`, `squareExitPoint`, `squareExitPoint_def`,
  `analyticalSquareSinogram`, `analyticalSquareSinogram_def`, `SquarePhantom.entryParam`,
  `SquarePhantom.entryParam_def`, `SquarePhantom.exitParam`, `SquarePhantom.exitParam_def`,
  `SquarePhantom.entryPoint`, `SquarePhantom.entryPoint_def`, `SquarePhantom.exitPoint`,
  `SquarePhantom.exitPoint_def`, `SquarePhantom.analyticalSinogram`,
  `SquarePhantom.analyticalSinogram_def`, `SquarePhantom.toRectanglePhantom_entryParam`,
  `SquarePhantom.toRectanglePhantom_exitParam`, `SquarePhantom.toRectanglePhantom_entryPoint`,
  `SquarePhantom.toRectanglePhantom_exitPoint`,
  `SquarePhantom.toRectanglePhantom_analyticalSinogram`,
  `SquarePhantom.preimage_sinogramLinePoint_verticalBand_of_sin_ne_zero`,
  `SquarePhantom.preimage_sinogramLinePoint_horizontalBand_of_cos_ne_zero`,
  `SquarePhantom.preimage_sinogramLinePoint_region_of_ne_zero`,
  `squareEntryParam_le_squareExitParam`,
  `SquarePhantom.entryParam_le_exitParam`, `squareExitParam_sub_squareEntryParam`,
  `preimage_sinogramLinePoint_squareRegion_of_nonempty`,
  `SquarePhantom.preimage_sinogramLinePoint_region_of_nonempty`, `squareEntryPoint_mem_inter`,
  `squareExitPoint_mem_inter`, `SquarePhantom.entryPoint_mem_inter`,
  `SquarePhantom.exitPoint_mem_inter`, `squareEntryPoint_eq_exitPoint_of_preimage_eq_empty`,
  `SquarePhantom.entryPoint_eq_exitPoint_of_preimage_eq_empty`, `radonSinogram_squareAttenuation`,
  `radonSinogram_squarePhantom`, `radonSinogram_squarePhantom_eq_mul_dist`,
  `radonSinogram_squarePhantom_of_ne_zero`, `radonSinogram_squarePhantom_of_sin_eq_zero`,
  `radonSinogram_squarePhantom_of_cos_eq_zero`, `openSquareRegion`, `openSquareRegion_def`,
  `radonSinogram_openSquareRegion_eq_squarePhantom`.
- Lines 93, 96, 144 (compact support, area, integrability, mass conservation, and multi-square
  superposition with overlap additivity): `isCompact_squareRegion`, `measurableSet_squareRegion`,
  `hasCompactSupport_squareAttenuation`, `integrable_squareAttenuation`,
  `integral_squareAttenuation`, `integral_squarePhantom_attenuation`, `volume_squareRegion`,
  `integrable_sinogramLinePoint_squareAttenuation`, `integral_radonSinogram_squarePhantom`,
  `multiSquareAttenuation`, `multiSquareAttenuation_def`, `multiSquareAnalyticalSinogram`,
  `multiSquareAnalyticalSinogram_def`, `radonSinogram_multiSquareAttenuation`,
  `multiSquareAttenuation_pair_mem_inter`, `sampleRotatedSquarePhantom`,
  `sampleRotatedSquarePhantom_integral`, `sampleSecondSquarePhantom`,
  `sampleOverlappingSquarePhantoms`, `sampleOverlappingSquarePhantoms_overlap_nonempty`,
  `sampleOverlappingSquarePhantoms_overlap_attenuation`,
  `sampleOverlappingSquarePhantoms_sinogram_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06283

open MeasureTheory

section SquarePhantomDefinitions

/-- Closed rotated planar square of side length $w$ centered at $(x_0, y_0)$ and rotated
counterclockwise by $\varphi$, defined as the intersection of two orthogonal rotated bands of
width $w$. -/
noncomputable def squareRegion (x₀ y₀ w φ : ℝ) : Set (ℝ × ℝ) :=
  rotatedVerticalBand x₀ y₀ φ w ∩ rotatedHorizontalBand x₀ y₀ φ w

/-- Definitional unfolding of `Papers.arxiv_2302_06283.squareRegion`. -/
lemma squareRegion_def (x₀ y₀ w φ : ℝ) :
    squareRegion x₀ y₀ w φ =
      rotatedVerticalBand x₀ y₀ φ w ∩ rotatedHorizontalBand x₀ y₀ φ w := rfl

/-- Identification of `Papers.arxiv_2302_06283.squareRegion` with
`Papers.arxiv_2302_06283.rectangleRegion` at equal side widths $w_1 = w_2 = w$. -/
theorem squareRegion_eq_rectangleRegion (x₀ y₀ w φ : ℝ) :
    squareRegion x₀ y₀ w φ = rectangleRegion x₀ y₀ w w φ := rfl

/-- Band-intersection decomposition of `Papers.arxiv_2302_06283.squareRegion`. -/
theorem squareRegion_eq_inter_bands (x₀ y₀ w φ : ℝ) :
    squareRegion x₀ y₀ w φ =
      rotatedVerticalBand x₀ y₀ φ w ∩ rotatedHorizontalBand x₀ y₀ φ w := rfl

/-- Membership characterization for `Papers.arxiv_2302_06283.squareRegion`. -/
@[simp, grind =]
theorem mem_squareRegion_iff {x₀ y₀ w φ : ℝ} {xy : ℝ × ℝ} :
    xy ∈ squareRegion x₀ y₀ w φ ↔
      |rotoTranslatedX x₀ y₀ φ xy| ≤ w / 2 ∧ |rotoTranslatedY x₀ y₀ φ xy| ≤ w / 2 := Iff.rfl

/-- Preimage identification of `Papers.arxiv_2302_06283.squareRegion` with
`MeasureTheory.planarCenteredRect (w / 2) (w / 2)` under `MeasureTheory.planarRotoTranslate`. -/
theorem squareRegion_eq_preimage_planarCenteredRect (x₀ y₀ w φ : ℝ) :
    squareRegion x₀ y₀ w φ =
      planarRotoTranslate x₀ y₀ φ ⁻¹' planarCenteredRect (w / 2) (w / 2) :=
  rectangleRegion_eq_preimage_planarCenteredRect x₀ y₀ w w φ

/-- Constant attenuation function taking value $\delta$ on `squareRegion x₀ y₀ w φ` and $0$ outside.
-/
noncomputable def squareAttenuation (x₀ y₀ w φ δ : ℝ) : ℝ × ℝ → ℝ :=
  figureAttenuation (squareRegion x₀ y₀ w φ) δ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.squareAttenuation`. -/
lemma squareAttenuation_def (x₀ y₀ w φ δ : ℝ) :
    squareAttenuation x₀ y₀ w φ δ = figureAttenuation (squareRegion x₀ y₀ w φ) δ := rfl

/-- Identification of `Papers.arxiv_2302_06283.squareAttenuation` with
`Papers.arxiv_2302_06283.rectangleAttenuation` at equal side widths $w_1 = w_2 = w$. -/
theorem squareAttenuation_eq_rectangleAttenuation (x₀ y₀ w φ δ : ℝ) :
    squareAttenuation x₀ y₀ w φ δ = rectangleAttenuation x₀ y₀ w w φ δ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_06283.squareAttenuation`. -/
theorem squareAttenuation_apply (x₀ y₀ w φ δ : ℝ) (xy : ℝ × ℝ) :
    squareAttenuation x₀ y₀ w φ δ xy = figureAttenuation (squareRegion x₀ y₀ w φ) δ xy := rfl

/-- Five-parameter rotated planar square phantom determined by center $(x_0, y_0)$, side length
`width > 0`, counterclockwise rotation angle $\varphi$, and attenuation $\delta$. -/
@[ext]
structure SquarePhantom where
  /-- First coordinate $x_0$ of the square center. -/
  x0 : ℝ
  /-- Second coordinate $y_0$ of the square center. -/
  y0 : ℝ
  /-- Side length $w$ of the square. -/
  width : ℝ
  /-- Counterclockwise rotation angle $\varphi$ from the horizontal. -/
  phi : ℝ
  /-- Constant attenuation value $\delta$ inside the square. -/
  delta : ℝ
  /-- Positivity of the side length. -/
  width_pos : 0 < width

namespace SquarePhantom

/-- Canonical embedding of a 5-parameter `SquarePhantom` into `RectanglePhantom` with equal side
widths `widthX = widthY = width`. -/
def toRectanglePhantom (S : SquarePhantom) : RectanglePhantom where
  x0 := S.x0
  y0 := S.y0
  widthX := S.width
  widthY := S.width
  phi := S.phi
  delta := S.delta
  widthX_pos := S.width_pos
  widthY_pos := S.width_pos

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.toRectanglePhantom`. -/
lemma toRectanglePhantom_def (S : SquarePhantom) :
    S.toRectanglePhantom =
      { x0 := S.x0
        y0 := S.y0
        widthX := S.width
        widthY := S.width
        phi := S.phi
        delta := S.delta
        widthX_pos := S.width_pos
        widthY_pos := S.width_pos } := rfl

/-- Rotated vertical infinite band associated with a `SquarePhantom`. -/
noncomputable def verticalBand (S : SquarePhantom) : Set (ℝ × ℝ) :=
  rotatedVerticalBand S.x0 S.y0 S.phi S.width

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.verticalBand`. -/
lemma verticalBand_def (S : SquarePhantom) :
    S.verticalBand = rotatedVerticalBand S.x0 S.y0 S.phi S.width := rfl

/-- Rotated horizontal infinite band associated with a `SquarePhantom`. -/
noncomputable def horizontalBand (S : SquarePhantom) : Set (ℝ × ℝ) :=
  rotatedHorizontalBand S.x0 S.y0 S.phi S.width

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.horizontalBand`. -/
lemma horizontalBand_def (S : SquarePhantom) :
    S.horizontalBand = rotatedHorizontalBand S.x0 S.y0 S.phi S.width := rfl

/-- Closed planar square region associated with a `SquarePhantom`. -/
noncomputable def region (S : SquarePhantom) : Set (ℝ × ℝ) :=
  squareRegion S.x0 S.y0 S.width S.phi

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.region`. -/
lemma region_def (S : SquarePhantom) :
    S.region = squareRegion S.x0 S.y0 S.width S.phi := rfl

/-- Decomposition of `S.region` as the intersection of `S.verticalBand` and `S.horizontalBand`. -/
theorem region_eq_inter_bands (S : SquarePhantom) :
    S.region = S.verticalBand ∩ S.horizontalBand := rfl

/-- Attenuation function associated with a `SquarePhantom`. -/
noncomputable def attenuation (S : SquarePhantom) : ℝ × ℝ → ℝ :=
  squareAttenuation S.x0 S.y0 S.width S.phi S.delta

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.attenuation`. -/
lemma attenuation_def (S : SquarePhantom) :
    S.attenuation = squareAttenuation S.x0 S.y0 S.width S.phi S.delta := rfl

/-- Agreement between `S.toRectanglePhantom.region` and `S.region`. -/
@[simp, grind =]
theorem toRectanglePhantom_region (S : SquarePhantom) :
    S.toRectanglePhantom.region = S.region := rfl

/-- Agreement between `S.toRectanglePhantom.attenuation` and `S.attenuation`. -/
@[simp, grind =]
theorem toRectanglePhantom_attenuation (S : SquarePhantom) :
    S.toRectanglePhantom.attenuation = S.attenuation := rfl

end SquarePhantom

end SquarePhantomDefinitions

section SquareEntryExitAndSinogram

/-- Arc-length entry parameter along `sinogramLinePoint t θ` for `squareRegion x₀ y₀ w φ`. -/
noncomputable def squareEntryParam (x₀ y₀ w φ t θ : ℝ) : ℝ :=
  rectangleEntryParam x₀ y₀ w w φ t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.squareEntryParam`. -/
lemma squareEntryParam_def (x₀ y₀ w φ t θ : ℝ) :
    squareEntryParam x₀ y₀ w φ t θ = rectangleEntryParam x₀ y₀ w w φ t θ := rfl

/-- Arc-length exit parameter along `sinogramLinePoint t θ` for `squareRegion x₀ y₀ w φ`. -/
noncomputable def squareExitParam (x₀ y₀ w φ t θ : ℝ) : ℝ :=
  rectangleExitParam x₀ y₀ w w φ t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.squareExitParam`. -/
lemma squareExitParam_def (x₀ y₀ w φ t θ : ℝ) :
    squareExitParam x₀ y₀ w φ t θ = rectangleExitParam x₀ y₀ w w φ t θ := rfl

/-- Planar entry point along `sinogramLinePoint t θ` for `squareRegion x₀ y₀ w φ`. -/
noncomputable def squareEntryPoint (x₀ y₀ w φ t θ : ℝ) : ℝ × ℝ :=
  sinogramLinePoint t θ (squareEntryParam x₀ y₀ w φ t θ)

/-- Definitional unfolding of `Papers.arxiv_2302_06283.squareEntryPoint`. -/
lemma squareEntryPoint_def (x₀ y₀ w φ t θ : ℝ) :
    squareEntryPoint x₀ y₀ w φ t θ =
      sinogramLinePoint t θ (squareEntryParam x₀ y₀ w φ t θ) := rfl

/-- Planar exit point along `sinogramLinePoint t θ` for `squareRegion x₀ y₀ w φ`. -/
noncomputable def squareExitPoint (x₀ y₀ w φ t θ : ℝ) : ℝ × ℝ :=
  sinogramLinePoint t θ (squareExitParam x₀ y₀ w φ t θ)

/-- Definitional unfolding of `Papers.arxiv_2302_06283.squareExitPoint`. -/
lemma squareExitPoint_def (x₀ y₀ w φ t θ : ℝ) :
    squareExitPoint x₀ y₀ w φ t θ =
      sinogramLinePoint t θ (squareExitParam x₀ y₀ w φ t θ) := rfl

/-- Closed-form analytical sinogram of a rotated square of side length $w$ centered at $(x_0, y_0)$,
rotated by $\varphi$, with attenuation $\delta$. -/
noncomputable def analyticalSquareSinogram (x₀ y₀ w φ δ t θ : ℝ) : ℝ :=
  analyticalRectangleSinogram x₀ y₀ w w φ δ t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.analyticalSquareSinogram`. -/
lemma analyticalSquareSinogram_def (x₀ y₀ w φ δ t θ : ℝ) :
    analyticalSquareSinogram x₀ y₀ w φ δ t θ =
      analyticalRectangleSinogram x₀ y₀ w w φ δ t θ := rfl

namespace SquarePhantom

/-- Arc-length entry parameter along `sinogramLinePoint t θ` for a `SquarePhantom`. -/
noncomputable def entryParam (S : SquarePhantom) (t θ : ℝ) : ℝ :=
  squareEntryParam S.x0 S.y0 S.width S.phi t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.entryParam`. -/
lemma entryParam_def (S : SquarePhantom) (t θ : ℝ) :
    S.entryParam t θ = squareEntryParam S.x0 S.y0 S.width S.phi t θ := rfl

/-- Arc-length exit parameter along `sinogramLinePoint t θ` for a `SquarePhantom`. -/
noncomputable def exitParam (S : SquarePhantom) (t θ : ℝ) : ℝ :=
  squareExitParam S.x0 S.y0 S.width S.phi t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.exitParam`. -/
lemma exitParam_def (S : SquarePhantom) (t θ : ℝ) :
    S.exitParam t θ = squareExitParam S.x0 S.y0 S.width S.phi t θ := rfl

/-- Planar entry point along `sinogramLinePoint t θ` for a `SquarePhantom`. -/
noncomputable def entryPoint (S : SquarePhantom) (t θ : ℝ) : ℝ × ℝ :=
  squareEntryPoint S.x0 S.y0 S.width S.phi t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.entryPoint`. -/
lemma entryPoint_def (S : SquarePhantom) (t θ : ℝ) :
    S.entryPoint t θ = squareEntryPoint S.x0 S.y0 S.width S.phi t θ := rfl

/-- Planar exit point along `sinogramLinePoint t θ` for a `SquarePhantom`. -/
noncomputable def exitPoint (S : SquarePhantom) (t θ : ℝ) : ℝ × ℝ :=
  squareExitPoint S.x0 S.y0 S.width S.phi t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.exitPoint`. -/
lemma exitPoint_def (S : SquarePhantom) (t θ : ℝ) :
    S.exitPoint t θ = squareExitPoint S.x0 S.y0 S.width S.phi t θ := rfl

/-- Closed-form analytical sinogram of a `SquarePhantom`. -/
noncomputable def analyticalSinogram (S : SquarePhantom) (t θ : ℝ) : ℝ :=
  analyticalSquareSinogram S.x0 S.y0 S.width S.phi S.delta t θ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.SquarePhantom.analyticalSinogram`. -/
lemma analyticalSinogram_def (S : SquarePhantom) (t θ : ℝ) :
    S.analyticalSinogram t θ =
      analyticalSquareSinogram S.x0 S.y0 S.width S.phi S.delta t θ := rfl

/-- Agreement between `S.toRectanglePhantom.entryParam` and `S.entryParam`. -/
@[simp, grind =]
theorem toRectanglePhantom_entryParam (S : SquarePhantom) (t θ : ℝ) :
    S.toRectanglePhantom.entryParam t θ = S.entryParam t θ := rfl

/-- Agreement between `S.toRectanglePhantom.exitParam` and `S.exitParam`. -/
@[simp, grind =]
theorem toRectanglePhantom_exitParam (S : SquarePhantom) (t θ : ℝ) :
    S.toRectanglePhantom.exitParam t θ = S.exitParam t θ := rfl

/-- Agreement between `S.toRectanglePhantom.entryPoint` and `S.entryPoint`. -/
@[simp, grind =]
theorem toRectanglePhantom_entryPoint (S : SquarePhantom) (t θ : ℝ) :
    S.toRectanglePhantom.entryPoint t θ = S.entryPoint t θ := rfl

/-- Agreement between `S.toRectanglePhantom.exitPoint` and `S.exitPoint`. -/
@[simp, grind =]
theorem toRectanglePhantom_exitPoint (S : SquarePhantom) (t θ : ℝ) :
    S.toRectanglePhantom.exitPoint t θ = S.exitPoint t θ := rfl

/-- Agreement between `S.toRectanglePhantom.analyticalSinogram` and `S.analyticalSinogram`. -/
@[simp, grind =]
theorem toRectanglePhantom_analyticalSinogram (S : SquarePhantom) (t θ : ℝ) :
    S.toRectanglePhantom.analyticalSinogram t θ = S.analyticalSinogram t θ := rfl

/-- Exact line-parameter interval where `sinogramLinePoint t θ` crosses `S.verticalBand` when
$\sin(\theta - S.\varphi) \ne 0$. -/
theorem preimage_sinogramLinePoint_verticalBand_of_sin_ne_zero
    (S : SquarePhantom) {t θ : ℝ} (hsin : Real.sin (rotoTranslatedAngle θ S.phi) ≠ 0) :
    {s : ℝ | sinogramLinePoint t θ s ∈ S.verticalBand} =
      Set.Icc
        (rotoTranslatedOffset S.x0 S.y0 t θ * Real.cos (rotoTranslatedAngle θ S.phi) /
            Real.sin (rotoTranslatedAngle θ S.phi) -
          (S.width / 2) / |Real.sin (rotoTranslatedAngle θ S.phi)| -
          S.x0 * Real.sin θ + S.y0 * Real.cos θ)
        (rotoTranslatedOffset S.x0 S.y0 t θ * Real.cos (rotoTranslatedAngle θ S.phi) /
            Real.sin (rotoTranslatedAngle θ S.phi) +
          (S.width / 2) / |Real.sin (rotoTranslatedAngle θ S.phi)| -
          S.x0 * Real.sin θ + S.y0 * Real.cos θ) :=
  preimage_sinogramLinePoint_rotatedVerticalBand_of_sin_ne_zero hsin

/-- Exact line-parameter interval where `sinogramLinePoint t θ` crosses `S.horizontalBand` when
$\cos(\theta - S.\varphi) \ne 0$. -/
theorem preimage_sinogramLinePoint_horizontalBand_of_cos_ne_zero
    (S : SquarePhantom) {t θ : ℝ} (hcos : Real.cos (rotoTranslatedAngle θ S.phi) ≠ 0) :
    {s : ℝ | sinogramLinePoint t θ s ∈ S.horizontalBand} =
      Set.Icc
        (-rotoTranslatedOffset S.x0 S.y0 t θ * Real.sin (rotoTranslatedAngle θ S.phi) /
            Real.cos (rotoTranslatedAngle θ S.phi) -
          (S.width / 2) / |Real.cos (rotoTranslatedAngle θ S.phi)| -
          S.x0 * Real.sin θ + S.y0 * Real.cos θ)
        (-rotoTranslatedOffset S.x0 S.y0 t θ * Real.sin (rotoTranslatedAngle θ S.phi) /
            Real.cos (rotoTranslatedAngle θ S.phi) +
          (S.width / 2) / |Real.cos (rotoTranslatedAngle θ S.phi)| -
          S.x0 * Real.sin θ + S.y0 * Real.cos θ) :=
  preimage_sinogramLinePoint_rotatedHorizontalBand_of_cos_ne_zero hcos

/-- Exact line-parameter intersection interval where `sinogramLinePoint t θ` crosses `S.region` at
oblique angles $\sin(\theta - S.\varphi) \ne 0$ and $\cos(\theta - S.\varphi) \ne 0$, obtained by
intersecting the vertical and horizontal band-crossing intervals via `max` for entry and `min`
for exit. -/
theorem preimage_sinogramLinePoint_region_of_ne_zero
    (S : SquarePhantom) {t θ : ℝ} (hsin : Real.sin (rotoTranslatedAngle θ S.phi) ≠ 0)
    (hcos : Real.cos (rotoTranslatedAngle θ S.phi) ≠ 0) :
    {s : ℝ | sinogramLinePoint t θ s ∈ S.region} =
      Set.Icc
        (max
          (rotoTranslatedOffset S.x0 S.y0 t θ * Real.cos (rotoTranslatedAngle θ S.phi) /
              Real.sin (rotoTranslatedAngle θ S.phi) -
            (S.width / 2) / |Real.sin (rotoTranslatedAngle θ S.phi)| -
            S.x0 * Real.sin θ + S.y0 * Real.cos θ)
          (-rotoTranslatedOffset S.x0 S.y0 t θ * Real.sin (rotoTranslatedAngle θ S.phi) /
              Real.cos (rotoTranslatedAngle θ S.phi) -
            (S.width / 2) / |Real.cos (rotoTranslatedAngle θ S.phi)| -
            S.x0 * Real.sin θ + S.y0 * Real.cos θ))
        (min
          (rotoTranslatedOffset S.x0 S.y0 t θ * Real.cos (rotoTranslatedAngle θ S.phi) /
              Real.sin (rotoTranslatedAngle θ S.phi) +
            (S.width / 2) / |Real.sin (rotoTranslatedAngle θ S.phi)| -
            S.x0 * Real.sin θ + S.y0 * Real.cos θ)
          (-rotoTranslatedOffset S.x0 S.y0 t θ * Real.sin (rotoTranslatedAngle θ S.phi) /
              Real.cos (rotoTranslatedAngle θ S.phi) +
            (S.width / 2) / |Real.cos (rotoTranslatedAngle θ S.phi)| -
            S.x0 * Real.sin θ + S.y0 * Real.cos θ)) :=
  preimage_sinogramLinePoint_rectangleRegion_of_ne_zero hsin hcos

end SquarePhantom

/-- Chord-parameter ordering `squareEntryParam x₀ y₀ w φ t θ ≤ squareExitParam x₀ y₀ w φ t θ` for
$w \ge 0$. -/
theorem squareEntryParam_le_squareExitParam {w : ℝ} (hw : 0 ≤ w) (x₀ y₀ φ t θ : ℝ) :
    squareEntryParam x₀ y₀ w φ t θ ≤ squareExitParam x₀ y₀ w φ t θ :=
  rectangleEntryParam_le_rectangleExitParam hw hw x₀ y₀ φ t θ

/-- Chord-parameter ordering `S.entryParam t θ ≤ S.exitParam t θ` for a `SquarePhantom`. -/
theorem SquarePhantom.entryParam_le_exitParam (S : SquarePhantom) (t θ : ℝ) :
    S.entryParam t θ ≤ S.exitParam t θ :=
  squareEntryParam_le_squareExitParam S.width_pos.le S.x0 S.y0 S.phi t θ

/-- Difference of square exit and entry parameters equals
`rectangleExitParam - rectangleEntryParam`. -/
theorem squareExitParam_sub_squareEntryParam (x₀ y₀ w φ t θ : ℝ) :
    squareExitParam x₀ y₀ w φ t θ - squareEntryParam x₀ y₀ w φ t θ =
      planarRectExitParam (w / 2) (w / 2) (rotoTranslatedAngle θ φ)
          (rotoTranslatedOffset x₀ y₀ t θ) -
        planarRectEntryParam (w / 2) (w / 2) (rotoTranslatedAngle θ φ)
          (rotoTranslatedOffset x₀ y₀ t θ) :=
  rectangleExitParam_sub_rectangleEntryParam x₀ y₀ w w φ t θ

/-- Whenever the line slice $\{s \in \mathbb{R} : \mathrm{sinogramLinePoint}\;t\;\theta\;s \in
\mathrm{squareRegion}\;x_0\;y_0\;w\;\varphi\}$ is nonempty, it equals the closed interval
$[\mathrm{squareEntryParam}, \mathrm{squareExitParam}]$. -/
theorem preimage_sinogramLinePoint_squareRegion_of_nonempty {x₀ y₀ w φ t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ squareRegion x₀ y₀ w φ}.Nonempty) :
    {s : ℝ | sinogramLinePoint t θ s ∈ squareRegion x₀ y₀ w φ} =
      Set.Icc (squareEntryParam x₀ y₀ w φ t θ) (squareExitParam x₀ y₀ w φ t θ) :=
  preimage_sinogramLinePoint_rectangleRegion_of_nonempty hne

/-- Whenever a sinogram line intersects `S.region`, the line-parameter preimage equals
`Set.Icc (S.entryParam t θ) (S.exitParam t θ)`. -/
theorem SquarePhantom.preimage_sinogramLinePoint_region_of_nonempty (S : SquarePhantom) {t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ S.region}.Nonempty) :
    {s : ℝ | sinogramLinePoint t θ s ∈ S.region} =
      Set.Icc (S.entryParam t θ) (S.exitParam t θ) :=
  preimage_sinogramLinePoint_squareRegion_of_nonempty hne

/-- When `sinogramLine t θ` intersects `squareRegion x₀ y₀ w φ`, the entry point lies in
`squareRegion x₀ y₀ w φ ∩ sinogramLine t θ`. -/
theorem squareEntryPoint_mem_inter {x₀ y₀ w φ t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ squareRegion x₀ y₀ w φ}.Nonempty) :
    squareEntryPoint x₀ y₀ w φ t θ ∈ squareRegion x₀ y₀ w φ ∩ sinogramLine t θ :=
  rectangleEntryPoint_mem_inter hne

/-- When `sinogramLine t θ` intersects `squareRegion x₀ y₀ w φ`, the exit point lies in
`squareRegion x₀ y₀ w φ ∩ sinogramLine t θ`. -/
theorem squareExitPoint_mem_inter {x₀ y₀ w φ t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ squareRegion x₀ y₀ w φ}.Nonempty) :
    squareExitPoint x₀ y₀ w φ t θ ∈ squareRegion x₀ y₀ w φ ∩ sinogramLine t θ :=
  rectangleExitPoint_mem_inter hne

/-- When `sinogramLine t θ` intersects `S.region`, `S.entryPoint t θ` lies in
`S.region ∩ sinogramLine t θ`. -/
theorem SquarePhantom.entryPoint_mem_inter (S : SquarePhantom) {t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ S.region}.Nonempty) :
    S.entryPoint t θ ∈ S.region ∩ sinogramLine t θ :=
  squareEntryPoint_mem_inter hne

/-- When `sinogramLine t θ` intersects `S.region`, `S.exitPoint t θ` lies in
`S.region ∩ sinogramLine t θ`. -/
theorem SquarePhantom.exitPoint_mem_inter (S : SquarePhantom) {t θ : ℝ}
    (hne : {s : ℝ | sinogramLinePoint t θ s ∈ S.region}.Nonempty) :
    S.exitPoint t θ ∈ S.region ∩ sinogramLine t θ :=
  squareExitPoint_mem_inter hne

/-- When `sinogramLine t θ` misses `squareRegion x₀ y₀ w φ` ($w \ge 0$), the entry and exit
points coincide (`squareEntryPoint = squareExitPoint`). -/
theorem squareEntryPoint_eq_exitPoint_of_preimage_eq_empty {w : ℝ} (hw : 0 ≤ w) {x₀ y₀ φ t θ : ℝ}
    (hemp : {s : ℝ | sinogramLinePoint t θ s ∈ squareRegion x₀ y₀ w φ} = ∅) :
    squareEntryPoint x₀ y₀ w φ t θ = squareExitPoint x₀ y₀ w φ t θ :=
  rectangleEntryPoint_eq_exitPoint_of_preimage_eq_empty hw hw hemp

/-- When `sinogramLine t θ` misses `S.region`, `S.entryPoint t θ = S.exitPoint t θ`. -/
theorem SquarePhantom.entryPoint_eq_exitPoint_of_preimage_eq_empty (S : SquarePhantom) {t θ : ℝ}
    (hemp : {s : ℝ | sinogramLinePoint t θ s ∈ S.region} = ∅) :
    S.entryPoint t θ = S.exitPoint t θ :=
  squareEntryPoint_eq_exitPoint_of_preimage_eq_empty S.width_pos.le hemp

/-- Parameter-level analytical sinogram evaluation for a rotated square of side length $w \ge 0$. -/
theorem radonSinogram_squareAttenuation {w : ℝ} (hw : 0 ≤ w) (x₀ y₀ φ δ t θ : ℝ) :
    radonSinogram (squareAttenuation x₀ y₀ w φ δ) t θ =
      analyticalSquareSinogram x₀ y₀ w φ δ t θ :=
  radonSinogram_rectangleAttenuation hw hw x₀ y₀ φ δ t θ

/-- Closed-form analytical sinogram theorem for a 5-parameter `SquarePhantom`. -/
theorem radonSinogram_squarePhantom (S : SquarePhantom) (t θ : ℝ) :
    radonSinogram S.attenuation t θ = S.analyticalSinogram t θ :=
  radonSinogram_squareAttenuation S.width_pos.le S.x0 S.y0 S.phi S.delta t θ

/-- Entry–exit Euclidean chord-distance sinogram theorem for a 5-parameter `SquarePhantom`: for
every $(t, \theta) \in \mathbb{R}^2$, `radonSinogram S.attenuation t θ` equals `S.delta` times the
Euclidean distance between `S.exitPoint t θ` and `S.entryPoint t θ`. -/
theorem radonSinogram_squarePhantom_eq_mul_dist (S : SquarePhantom) (t θ : ℝ) :
    radonSinogram S.attenuation t θ =
      S.delta *
        dist (planarEuclideanEquiv (S.exitPoint t θ))
          (planarEuclideanEquiv (S.entryPoint t θ)) := by
  exact radonSinogram_rectanglePhantom_eq_mul_dist S.toRectanglePhantom t θ

/-- Generic-angle explicit trigonometric formula for `radonSinogram S.attenuation t θ` when
$\sin(\theta - S.\varphi) \ne 0$ and $\cos(\theta - S.\varphi) \ne 0$. -/
theorem radonSinogram_squarePhantom_of_ne_zero (S : SquarePhantom) {t θ : ℝ}
    (hsin : Real.sin (θ - S.phi) ≠ 0) (hcos : Real.cos (θ - S.phi) ≠ 0) :
    radonSinogram S.attenuation t θ =
      S.delta * max 0
        (min (min (S.width / |Real.sin (θ - S.phi)|) (S.width / |Real.cos (θ - S.phi)|))
          (((S.width / 2) * |Real.cos (θ - S.phi)| + (S.width / 2) * |Real.sin (θ - S.phi)| -
              |t - S.x0 * Real.cos θ - S.y0 * Real.sin θ|) /
            (|Real.sin (θ - S.phi)| * |Real.cos (θ - S.phi)|))) :=
  radonSinogram_rectanglePhantom_of_ne_zero S.toRectanglePhantom hsin hcos

/-- Axis-aligned formula for `radonSinogram S.attenuation t θ` when
$\sin(\theta - S.\varphi) = 0$. -/
theorem radonSinogram_squarePhantom_of_sin_eq_zero (S : SquarePhantom) {t θ : ℝ}
    (hsin : Real.sin (θ - S.phi) = 0) :
    radonSinogram S.attenuation t θ =
      if |t - S.x0 * Real.cos θ - S.y0 * Real.sin θ| ≤ S.width / 2 then S.delta * S.width else 0 :=
  radonSinogram_rectanglePhantom_of_sin_eq_zero S.toRectanglePhantom hsin

/-- Axis-aligned formula for `radonSinogram S.attenuation t θ` when
$\cos(\theta - S.\varphi) = 0$. -/
theorem radonSinogram_squarePhantom_of_cos_eq_zero (S : SquarePhantom) {t θ : ℝ}
    (hcos : Real.cos (θ - S.phi) = 0) :
    radonSinogram S.attenuation t θ =
      if |t - S.x0 * Real.cos θ - S.y0 * Real.sin θ| ≤ S.width / 2 then S.delta * S.width
      else 0 :=
  radonSinogram_rectanglePhantom_of_cos_eq_zero S.toRectanglePhantom hcos

/-- Open rotated planar square
$\{(x, y) : |\hat{x}(x, y)| < w / 2 \land |\hat{y}(x, y)| < w / 2\}$. -/
noncomputable def openSquareRegion (x₀ y₀ w φ : ℝ) : Set (ℝ × ℝ) :=
  openRectangleRegion x₀ y₀ w w φ

/-- Definitional unfolding of `Papers.arxiv_2302_06283.openSquareRegion`. -/
lemma openSquareRegion_def (x₀ y₀ w φ : ℝ) :
    openSquareRegion x₀ y₀ w φ = openRectangleRegion x₀ y₀ w w φ := rfl

/-- Open-square sinogram agreement for a `SquarePhantom` at all non-axis-aligned angles
$\sin(\theta - S.\varphi) \ne 0$ and $\cos(\theta - S.\varphi) \ne 0$. -/
theorem radonSinogram_openSquareRegion_eq_squarePhantom (S : SquarePhantom) {t θ : ℝ}
    (hsin : Real.sin (θ - S.phi) ≠ 0) (hcos : Real.cos (θ - S.phi) ≠ 0) :
    radonSinogram
        (figureAttenuation (openSquareRegion S.x0 S.y0 S.width S.phi) S.delta) t θ =
      radonSinogram S.attenuation t θ :=
  radonSinogram_openRectangleRegion_eq_rectanglePhantom S.toRectanglePhantom hsin hcos

end SquareEntryExitAndSinogram

section SquareRegularityAndSuperposition

/-- Compactness of `squareRegion x₀ y₀ w φ` in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_squareRegion (x₀ y₀ w φ : ℝ) : IsCompact (squareRegion x₀ y₀ w φ) :=
  isCompact_rectangleRegion x₀ y₀ w w φ

/-- Borel measurability of `squareRegion x₀ y₀ w φ` in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_squareRegion (x₀ y₀ w φ : ℝ) :
    MeasurableSet (squareRegion x₀ y₀ w φ) :=
  measurableSet_rectangleRegion x₀ y₀ w w φ

/-- Compact support of `squareAttenuation x₀ y₀ w φ δ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem hasCompactSupport_squareAttenuation (x₀ y₀ w φ δ : ℝ) :
    HasCompactSupport (squareAttenuation x₀ y₀ w φ δ) :=
  hasCompactSupport_rectangleAttenuation x₀ y₀ w w φ δ

/-- Two-dimensional Lebesgue integrability of `squareAttenuation x₀ y₀ w φ δ` for $w \ge 0$. -/
theorem integrable_squareAttenuation {w : ℝ} (hw : 0 ≤ w) (x₀ y₀ φ δ : ℝ) :
    Integrable (squareAttenuation x₀ y₀ w φ δ) volume :=
  integrable_rectangleAttenuation hw hw x₀ y₀ φ δ

/-- Two-dimensional Lebesgue integral $\int_{\mathbb{R} \times \mathbb{R}}
\mathrm{squareAttenuation} = \delta w^2$ for $w \ge 0$. -/
theorem integral_squareAttenuation {w : ℝ} (hw : 0 ≤ w) (x₀ y₀ φ δ : ℝ) :
    (∫ xy : ℝ × ℝ, squareAttenuation x₀ y₀ w φ δ xy) = δ * w ^ 2 := by
  rw [squareAttenuation_eq_rectangleAttenuation, integral_rectangleAttenuation hw hw]
  ring

/-- Two-dimensional Lebesgue integral $\int_{\mathbb{R} \times \mathbb{R}} S.\mathrm{attenuation}
= S.\delta \cdot S.\mathrm{width}^2$ for a `SquarePhantom`. -/
theorem integral_squarePhantom_attenuation (S : SquarePhantom) :
    (∫ xy : ℝ × ℝ, S.attenuation xy) = S.delta * S.width ^ 2 :=
  integral_squareAttenuation S.width_pos.le S.x0 S.y0 S.phi S.delta

/-- Two-dimensional Lebesgue volume $\mathrm{vol}(\mathrm{squareRegion}\;x_0\;y_0\;w\;\varphi) =
w^2$ for $w \ge 0$. -/
theorem volume_squareRegion {w : ℝ} (hw : 0 ≤ w) (x₀ y₀ φ : ℝ) :
    volume (squareRegion x₀ y₀ w φ) = ENNReal.ofReal (w ^ 2) := by
  rw [squareRegion_eq_rectangleRegion, volume_rectangleRegion hw hw, sq]

/-- Unconditional line integrability of `squareAttenuation x₀ y₀ w φ δ` along
`sinogramLinePoint t θ` for $w \ge 0$. -/
theorem integrable_sinogramLinePoint_squareAttenuation {w : ℝ} (hw : 0 ≤ w)
    (x₀ y₀ φ δ t θ : ℝ) :
    Integrable (fun s : ℝ ↦ squareAttenuation x₀ y₀ w φ δ (sinogramLinePoint t θ s)) volume :=
  integrable_sinogramLinePoint_rectangleAttenuation hw hw x₀ y₀ φ δ t θ

/-- Total sinogram mass conservation for a `SquarePhantom`:
$\int_{\mathbb{R}} R(\mathrm{attenuation})(t, \theta)\,dt = S.\delta \cdot S.\mathrm{width}^2$.
-/
theorem integral_radonSinogram_squarePhantom (S : SquarePhantom) (θ : ℝ) :
    (∫ t : ℝ, radonSinogram S.attenuation t θ) = S.delta * S.width ^ 2 := by
  rw [SquarePhantom.attenuation_def,
    integral_radonSinogram
      (integrable_squareAttenuation S.width_pos.le S.x0 S.y0 S.phi S.delta) θ]
  exact integral_squareAttenuation S.width_pos.le S.x0 S.y0 S.phi S.delta

/-- Superposed attenuation function of a finite list of `SquarePhantom`s. -/
noncomputable def multiSquareAttenuation (ss : List SquarePhantom) (xy : ℝ × ℝ) : ℝ :=
  (ss.map (fun S ↦ S.attenuation xy)).sum

/-- Definitional unfolding of `Papers.arxiv_2302_06283.multiSquareAttenuation`. -/
lemma multiSquareAttenuation_def (ss : List SquarePhantom) (xy : ℝ × ℝ) :
    multiSquareAttenuation ss xy = (ss.map (fun S ↦ S.attenuation xy)).sum := rfl

/-- Superposed closed-form analytical sinogram of a finite list of `SquarePhantom`s. -/
noncomputable def multiSquareAnalyticalSinogram (ss : List SquarePhantom) (t θ : ℝ) : ℝ :=
  (ss.map (fun S ↦ S.analyticalSinogram t θ)).sum

/-- Definitional unfolding of `Papers.arxiv_2302_06283.multiSquareAnalyticalSinogram`. -/
lemma multiSquareAnalyticalSinogram_def (ss : List SquarePhantom) (t θ : ℝ) :
    multiSquareAnalyticalSinogram ss t θ =
      (ss.map (fun S ↦ S.analyticalSinogram t θ)).sum := rfl

/-- Exact multi-square sinogram superposition theorem: for any list of `SquarePhantom`s and all
$(t, \theta) \in \mathbb{R}^2$, `radonSinogram (multiSquareAttenuation ss) t θ` equals the sum of
the individual analytical square sinograms. -/
theorem radonSinogram_multiSquareAttenuation (ss : List SquarePhantom) (t θ : ℝ) :
    radonSinogram (multiSquareAttenuation ss) t θ = multiSquareAnalyticalSinogram ss t θ := by
  have hmap :
      multiSquareAttenuation ss =
        multiRectangleAttenuation (ss.map SquarePhantom.toRectanglePhantom) := by
    ext xy
    simp only [multiSquareAttenuation_def, multiRectangleAttenuation_def, List.map_map]
    rfl
  have hana :
      multiSquareAnalyticalSinogram ss t θ =
        multiRectangleAnalyticalSinogram (ss.map SquarePhantom.toRectanglePhantom) t θ := by
    simp only [multiSquareAnalyticalSinogram_def, multiRectangleAnalyticalSinogram_def,
      List.map_map]
    rfl
  rw [hmap, hana]
  exact radonSinogram_multiRectangleAttenuation (ss.map SquarePhantom.toRectanglePhantom) t θ

/-- Overlap additivity for a pair of `SquarePhantom`s: at any point
$xy \in S_1.\mathrm{region} \cap S_2.\mathrm{region}$, the superposed attenuation equals
$S_1.\delta + S_2.\delta$. -/
theorem multiSquareAttenuation_pair_mem_inter (S₁ S₂ : SquarePhantom) {xy : ℝ × ℝ}
    (h : xy ∈ S₁.region ∩ S₂.region) :
    multiSquareAttenuation [S₁, S₂] xy = S₁.delta + S₂.delta :=
  multiRectangleAttenuation_pair_mem_inter S₁.toRectanglePhantom S₂.toRectanglePhantom h

end SquareRegularityAndSuperposition

section SquareWitnesses

/-- Concrete rotated off-center `SquarePhantom` witness with center $(1, 1/2)$, side length $2$,
counterclockwise rotation $\pi / 4$, and attenuation $1$. -/
noncomputable def sampleRotatedSquarePhantom : SquarePhantom where
  x0 := 1
  y0 := 1 / 2
  width := 2
  phi := Real.pi / 4
  delta := 1
  width_pos := by norm_num

/-- Non-degeneracy and exact area mass of `sampleRotatedSquarePhantom`. -/
theorem sampleRotatedSquarePhantom_integral :
    (∫ xy : ℝ × ℝ, sampleRotatedSquarePhantom.attenuation xy) = 4 := by
  rw [integral_squarePhantom_attenuation]
  simp [sampleRotatedSquarePhantom]
  norm_num

/-- Concrete second `SquarePhantom` overlapping `sampleRotatedSquarePhantom` at $(1, 1/2)$,
with center $(3/2, 1/2)$, side length $2$, rotation $0$, and attenuation $3/4$. -/
noncomputable def sampleSecondSquarePhantom : SquarePhantom where
  x0 := 3 / 2
  y0 := 1 / 2
  width := 2
  phi := 0
  delta := 3 / 4
  width_pos := by norm_num

/-- Concrete list of two overlapping `SquarePhantom`s. -/
noncomputable def sampleOverlappingSquarePhantoms : List SquarePhantom :=
  [sampleRotatedSquarePhantom, sampleSecondSquarePhantom]

/-- The two squares in `sampleOverlappingSquarePhantoms` have nonempty overlap containing the
center $(1, 1/2)$ of `sampleRotatedSquarePhantom`. -/
theorem sampleOverlappingSquarePhantoms_overlap_nonempty :
    (1, 1 / 2) ∈ sampleRotatedSquarePhantom.region ∩ sampleSecondSquarePhantom.region := by
  refine ⟨?_, ?_⟩
  · simp [SquarePhantom.region_def, sampleRotatedSquarePhantom]
  · simp [SquarePhantom.region_def, sampleSecondSquarePhantom]
    norm_num

/-- On the overlap at $(1, 1/2)$, `multiSquareAttenuation sampleOverlappingSquarePhantoms` equals
the sum $1 + 3/4 = 7/4$ of the individual attenuations. -/
theorem sampleOverlappingSquarePhantoms_overlap_attenuation :
    multiSquareAttenuation sampleOverlappingSquarePhantoms (1, 1 / 2) = 7 / 4 := by
  rw [sampleOverlappingSquarePhantoms,
    multiSquareAttenuation_pair_mem_inter sampleRotatedSquarePhantom sampleSecondSquarePhantom
      sampleOverlappingSquarePhantoms_overlap_nonempty]
  norm_num [sampleRotatedSquarePhantom, sampleSecondSquarePhantom]

/-- Along the central ray at $\theta = \pi / 4$ passing through $(1, 1/2)$ ($t = \cos(\pi/4) +
\frac{1}{2}\sin(\pi/4)$), the superposed sinogram of `sampleOverlappingSquarePhantoms` is
strictly positive. -/
theorem sampleOverlappingSquarePhantoms_sinogram_pos :
    0 <
      radonSinogram (multiSquareAttenuation sampleOverlappingSquarePhantoms)
        (Real.cos (Real.pi / 4) + (1 / 2 : ℝ) * Real.sin (Real.pi / 4)) (Real.pi / 4) := by
  set t₀ : ℝ := Real.cos (Real.pi / 4) + (1 / 2 : ℝ) * Real.sin (Real.pi / 4)
  set θ₀ : ℝ := Real.pi / 4
  rw [radonSinogram_multiSquareAttenuation, sampleOverlappingSquarePhantoms,
    multiSquareAnalyticalSinogram_def, List.map_cons, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_cons, List.sum_nil, add_zero]
  have h1 : sampleRotatedSquarePhantom.analyticalSinogram t₀ θ₀ = 2 := by
    rw [← radonSinogram_squarePhantom,
      radonSinogram_squarePhantom_of_sin_eq_zero sampleRotatedSquarePhantom
        (by simp [θ₀, sampleRotatedSquarePhantom])]
    have hoff :
        t₀ - sampleRotatedSquarePhantom.x0 * Real.cos θ₀ -
            sampleRotatedSquarePhantom.y0 * Real.sin θ₀ =
          0 := by
      dsimp only [t₀, sampleRotatedSquarePhantom]
      ring
    rw [hoff]
    simp [sampleRotatedSquarePhantom]
  have h2_nonneg : 0 ≤ sampleSecondSquarePhantom.analyticalSinogram t₀ θ₀ := by
    rw [SquarePhantom.analyticalSinogram_def, analyticalSquareSinogram_def,
      analyticalRectangleSinogram_def]
    refine mul_nonneg (by norm_num [sampleSecondSquarePhantom]) ?_
    exact sub_nonneg.mpr (planarRectEntryParam_le_planarRectExitParam
      (by norm_num [sampleSecondSquarePhantom]) (by norm_num [sampleSecondSquarePhantom]) _ _)
  linarith

end SquareWitnesses

end Papers.arxiv_2302_06283
