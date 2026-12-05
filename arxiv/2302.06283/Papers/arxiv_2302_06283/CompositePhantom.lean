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

public import Papers.arxiv_2302_06283.EllipsePhantom
public import Papers.arxiv_2302_06283.SquarePhantom

/-!
# Analytical Sinogram Superposition for Mixed-Figure Composite Phantoms

This module formalizes composite planar phantoms obtained as arbitrary finite combinations of
ellipses, squares, and rectangles from Sections 1 and 2 of Monica Dessole, Marta Gatto, Davide
Poggiali, and Francesca Tedeschi, *Exact sinogram: an analytical approach to the Radon transform of
phantoms* (`arXiv:2302.06283v1`, `ArticoloJOSS.tex`):

1. **Unified planar phantom figure sum type (`PlanarPhantomFigure`)**: bundles the three geometric
   figure classes (`EllipsePhantom`, `SquarePhantom`, and `RectanglePhantom`) with unified region,
   constant interior attenuation `delta`, piecewise attenuation function `attenuation` (identified
   with `figureAttenuation`), closed-form `analyticalSinogram`, and mass `weightedArea`, together
   with single-figure compactness, compact support, plane and unconditional line Lebesgue
   integrability, and exact analytical sinogram evaluation.
2. **Mixed-figure composite phantoms and overlap additivity**: finite-list superpositions
   `compositePhantomAttenuation` and `compositePhantomAnalyticalSinogram`, pairwise overlap
   additivity across arbitrary figure classes, `Finset`-indexed overlap additivity and sinogram
   superposition, unconditional compact support and plane/line integrability, the mixed-figure
   analytical sinogram theorem `radonSinogram_compositePhantomAttenuation`, and planar/sinogram
   mass conservation.
3. **Concrete three-class overlapping phantom witness**: `sampleMixedCompositePhantom`, combining a
   non-circular rotated off-center ellipse, a rotated off-center square, and a non-square rotated
   off-center rectangle sharing the origin $(0, 0)$ as a common interior point, with nonempty
   triple intersection, exact additive overlap attenuation, and strictly positive exact analytical
   sinogram at $(0, 0)$.

## Main declarations

- `Papers.arxiv_2302_06283.PlanarPhantomFigure`,
  `Papers.arxiv_2302_06283.PlanarPhantomFigure.region`,
  `Papers.arxiv_2302_06283.PlanarPhantomFigure.delta`,
  `Papers.arxiv_2302_06283.PlanarPhantomFigure.attenuation`,
  `Papers.arxiv_2302_06283.PlanarPhantomFigure.analyticalSinogram`,
  `Papers.arxiv_2302_06283.PlanarPhantomFigure.weightedArea`: unified sum type over ellipses,
  squares, and rectangles with geometric and analytical projections.
- `Papers.arxiv_2302_06283.isCompact_planarPhantomFigure_region`,
  `Papers.arxiv_2302_06283.hasCompactSupport_planarPhantomFigure_attenuation`,
  `Papers.arxiv_2302_06283.integrable_planarPhantomFigure_attenuation`,
  `Papers.arxiv_2302_06283.integral_planarPhantomFigure_attenuation`,
  `Papers.arxiv_2302_06283.integrable_sinogramLinePoint_planarPhantomFigure`,
  `Papers.arxiv_2302_06283.radonSinogram_planarPhantomFigure`: single-figure regularity, mass
  identity, and exact analytical Radon transform across all three figure classes.
- `Papers.arxiv_2302_06283.compositePhantomAttenuation`,
  `Papers.arxiv_2302_06283.compositePhantomAnalyticalSinogram`,
  `Papers.arxiv_2302_06283.compositePhantomAttenuation_pair_of_mem_inter`,
  `Papers.arxiv_2302_06283.finset_planarPhantomFigure_attenuation_apply`,
  `Papers.arxiv_2302_06283.radonSinogram_finset_planarPhantomFigure`,
  `Papers.arxiv_2302_06283.radonSinogram_compositePhantomAttenuation`,
  `Papers.arxiv_2302_06283.integral_compositePhantomAttenuation`,
  `Papers.arxiv_2302_06283.integral_radonSinogram_compositePhantomAttenuation`: mixed-figure
  overlap additivity, unconditional analytical sinogram superposition, and total mass conservation.
- `Papers.arxiv_2302_06283.sampleCompositeEllipse`,
  `Papers.arxiv_2302_06283.sampleCompositeSquare`,
  `Papers.arxiv_2302_06283.sampleCompositeRectangle`,
  `Papers.arxiv_2302_06283.sampleMixedCompositePhantom`,
  `Papers.arxiv_2302_06283.origin_mem_interior_sampleMixedCompositePhantom`,
  `Papers.arxiv_2302_06283.sampleMixedCompositePhantom_triple_inter_nonempty`,
  `Papers.arxiv_2302_06283.compositePhantomAttenuation_sampleMixedCompositePhantom_origin`,
  `Papers.arxiv_2302_06283.radonSinogram_sampleMixedCompositePhantom_zero`,
  `Papers.arxiv_2302_06283.radonSinogram_sampleMixedCompositePhantom_zero_pos`: concrete
  three-class composite phantom witness with common interior point, additive overlap attenuation,
  and strictly positive closed-form sinogram.

## Source correspondence

From `ArticoloJOSS.tex` (`arXiv:2302.06283v1`, Sections 1--2):
- Lines 93, 104, 106 (phantoms as collections of geometric figures combining ellipses, squares, or
  rectangles, each with constant interior attenuation): `PlanarPhantomFigure`,
  `PlanarPhantomFigure.region`, `PlanarPhantomFigure.region_def`,
  `PlanarPhantomFigure.region_ellipse`, `PlanarPhantomFigure.region_square`,
  `PlanarPhantomFigure.region_rectangle`, `PlanarPhantomFigure.delta`,
  `PlanarPhantomFigure.delta_def`, `PlanarPhantomFigure.delta_ellipse`,
  `PlanarPhantomFigure.delta_square`, `PlanarPhantomFigure.delta_rectangle`,
  `PlanarPhantomFigure.attenuation`, `PlanarPhantomFigure.attenuation_def`,
  `PlanarPhantomFigure.attenuation_ellipse`, `PlanarPhantomFigure.attenuation_square`,
  `PlanarPhantomFigure.attenuation_rectangle`,
  `PlanarPhantomFigure.attenuation_eq_figureAttenuation`,
  `PlanarPhantomFigure.attenuation_of_mem`, `PlanarPhantomFigure.attenuation_of_notMem`,
  `PlanarPhantomFigure.analyticalSinogram`, `PlanarPhantomFigure.analyticalSinogram_def`,
  `PlanarPhantomFigure.analyticalSinogram_ellipse`,
  `PlanarPhantomFigure.analyticalSinogram_square`,
  `PlanarPhantomFigure.analyticalSinogram_rectangle`, `PlanarPhantomFigure.weightedArea`,
  `PlanarPhantomFigure.weightedArea_def`, `PlanarPhantomFigure.weightedArea_ellipse`,
  `PlanarPhantomFigure.weightedArea_square`, `PlanarPhantomFigure.weightedArea_rectangle`,
  `isCompact_planarPhantomFigure_region`, `hasCompactSupport_planarPhantomFigure_attenuation`,
  `integrable_planarPhantomFigure_attenuation`, `integral_planarPhantomFigure_attenuation`,
  `integrable_sinogramLinePoint_planarPhantomFigure`, `radonSinogram_planarPhantomFigure`.
- Line 144 (additive attenuation on overlapping planar figures and Radon linearity yielding the
  analytical sinogram of any combination of ellipses, squares, and rectangles):
  `compositePhantomAttenuation`, `compositePhantomAttenuation_def`,
  `compositePhantomAttenuation_eq_sum`, `compositePhantomAttenuation_nil`,
  `compositePhantomAttenuation_cons`, `compositePhantomAttenuation_append`,
  `compositePhantomAnalyticalSinogram`, `compositePhantomAnalyticalSinogram_def`,
  `compositePhantomAnalyticalSinogram_nil`, `compositePhantomAnalyticalSinogram_cons`,
  `compositePhantomAnalyticalSinogram_append`,
  `compositePhantomAttenuation_pair_of_mem_inter`,
  `compositePhantomAttenuation_pair_of_mem_diff_left`,
  `compositePhantomAttenuation_pair_of_mem_diff_right`,
  `compositePhantomAttenuation_pair_of_notMem_union`,
  `finset_planarPhantomFigure_attenuation_apply`, `radonSinogram_finset_planarPhantomFigure`,
  `radonSinogram_fun_finset_planarPhantomFigure`,
  `hasCompactSupport_compositePhantomAttenuation`, `integrable_compositePhantomAttenuation`,
  `integrable_sinogramLinePoint_compositePhantomAttenuation`,
  `radonSinogram_compositePhantomAttenuation`, `integral_compositePhantomAttenuation`,
  `integral_radonSinogram_compositePhantomAttenuation`, `sampleCompositeEllipse`,
  `sampleCompositeEllipse_def`, `sampleCompositeSquare`, `sampleCompositeSquare_def`,
  `sampleCompositeRectangle`, `sampleCompositeRectangle_def`, `sampleMixedCompositePhantom`,
  `sampleMixedCompositePhantom_def`, `sampleMixedCompositePhantom_nondegenerate`,
  `origin_mem_interior_sampleMixedCompositePhantom`,
  `sampleMixedCompositePhantom_triple_inter_nonempty`,
  `compositePhantomAttenuation_sampleMixedCompositePhantom_origin`,
  `radonSinogram_sampleMixedCompositePhantom_zero`,
  `radonSinogram_sampleMixedCompositePhantom_zero_pos`,
  `integral_radonSinogram_sampleMixedCompositePhantom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06283

open MeasureTheory

section PlanarPhantomFigure

/-- Unified sum type representing a single planar phantom figure belonging to one of the three
geometric classes admitting closed-form analytical Radon transforms: rotated ellipses, rotated
squares, and rotated rectangles. -/
inductive PlanarPhantomFigure : Type
  /-- Six-parameter rotated planar ellipse figure. -/
  | ellipse (fig : EllipsePhantom)
  /-- Five-parameter rotated planar square figure. -/
  | square (fig : SquarePhantom)
  /-- Six-parameter rotated planar rectangle figure. -/
  | rectangle (fig : RectanglePhantom)

namespace PlanarPhantomFigure

/-- Closed planar subset $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ occupied by a
`PlanarPhantomFigure`. -/
noncomputable def region : PlanarPhantomFigure → Set (ℝ × ℝ)
  | .ellipse ε => ε.region
  | .square S => S.region
  | .rectangle R => R.region

/-- Definitional unfolding of `Papers.arxiv_2302_06283.PlanarPhantomFigure.region`. -/
lemma region_def (F : PlanarPhantomFigure) :
    F.region =
      match F with
      | .ellipse ε => ε.region
      | .square S => S.region
      | .rectangle R => R.region := rfl

/-- Region of an ellipse constructor `PlanarPhantomFigure.ellipse ε`. -/
@[simp, grind =]
theorem region_ellipse (ε : EllipsePhantom) : (ellipse ε).region = ε.region := rfl

/-- Region of a square constructor `PlanarPhantomFigure.square S`. -/
@[simp, grind =]
theorem region_square (S : SquarePhantom) : (square S).region = S.region := rfl

/-- Region of a rectangle constructor `PlanarPhantomFigure.rectangle R`. -/
@[simp, grind =]
theorem region_rectangle (R : RectanglePhantom) : (rectangle R).region = R.region := rfl

/-- Constant interior attenuation value $\delta \in \mathbb{R}$ of a `PlanarPhantomFigure`. -/
def delta : PlanarPhantomFigure → ℝ
  | .ellipse ε => ε.delta
  | .square S => S.delta
  | .rectangle R => R.delta

/-- Definitional unfolding of `Papers.arxiv_2302_06283.PlanarPhantomFigure.delta`. -/
lemma delta_def (F : PlanarPhantomFigure) :
    F.delta =
      match F with
      | .ellipse ε => ε.delta
      | .square S => S.delta
      | .rectangle R => R.delta := rfl

/-- Interior attenuation value of `PlanarPhantomFigure.ellipse ε`. -/
@[simp, grind =]
theorem delta_ellipse (ε : EllipsePhantom) : (ellipse ε).delta = ε.delta := rfl

/-- Interior attenuation value of `PlanarPhantomFigure.square S`. -/
@[simp, grind =]
theorem delta_square (S : SquarePhantom) : (square S).delta = S.delta := rfl

/-- Interior attenuation value of `PlanarPhantomFigure.rectangle R`. -/
@[simp, grind =]
theorem delta_rectangle (R : RectanglePhantom) : (rectangle R).delta = R.delta := rfl

/-- Piecewise constant planar attenuation function $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$
associated with a `PlanarPhantomFigure`. -/
noncomputable def attenuation : PlanarPhantomFigure → ℝ × ℝ → ℝ
  | .ellipse ε => ε.attenuation
  | .square S => S.attenuation
  | .rectangle R => R.attenuation

/-- Definitional unfolding of
`Papers.arxiv_2302_06283.PlanarPhantomFigure.attenuation`. -/
lemma attenuation_def (F : PlanarPhantomFigure) :
    F.attenuation =
      match F with
      | .ellipse ε => ε.attenuation
      | .square S => S.attenuation
      | .rectangle R => R.attenuation := rfl

/-- Attenuation function of `PlanarPhantomFigure.ellipse ε`. -/
@[simp, grind =]
theorem attenuation_ellipse (ε : EllipsePhantom) : (ellipse ε).attenuation = ε.attenuation := rfl

/-- Attenuation function of `PlanarPhantomFigure.square S`. -/
@[simp, grind =]
theorem attenuation_square (S : SquarePhantom) : (square S).attenuation = S.attenuation := rfl

/-- Attenuation function of `PlanarPhantomFigure.rectangle R`. -/
@[simp, grind =]
theorem attenuation_rectangle (R : RectanglePhantom) :
    (rectangle R).attenuation = R.attenuation := rfl

/-- Identification of `F.attenuation` with `figureAttenuation F.region F.delta` across all three
figure classes. -/
theorem attenuation_eq_figureAttenuation (F : PlanarPhantomFigure) :
    F.attenuation = figureAttenuation F.region F.delta := by
  cases F with
  | ellipse ε =>
    rw [attenuation_ellipse, region_ellipse, delta_ellipse, EllipsePhantom.attenuation_def,
      EllipsePhantom.region_eq, ellipseAttenuation_eq_figureAttenuation]
  | square S =>
    rw [attenuation_square, region_square, delta_square, SquarePhantom.attenuation_def,
      SquarePhantom.region_def, squareAttenuation_def]
  | rectangle R =>
    rw [attenuation_rectangle, region_rectangle, delta_rectangle, RectanglePhantom.attenuation_def,
      RectanglePhantom.region_def, rectangleAttenuation_def]

/-- Inside `F.region`, `F.attenuation` evaluates to `F.delta`. -/
theorem attenuation_of_mem (F : PlanarPhantomFigure) {xy : ℝ × ℝ} (h : xy ∈ F.region) :
    F.attenuation xy = F.delta := by
  rw [F.attenuation_eq_figureAttenuation, figureAttenuation_of_mem F.delta h]

/-- Outside `F.region`, `F.attenuation` evaluates to $0$. -/
theorem attenuation_of_notMem (F : PlanarPhantomFigure) {xy : ℝ × ℝ} (h : xy ∉ F.region) :
    F.attenuation xy = 0 := by
  rw [F.attenuation_eq_figureAttenuation, figureAttenuation_of_notMem F.delta h]

/-- Closed-form analytical sinogram $(t, \theta) \mapsto Rf_F(t, \theta)$ of a
`PlanarPhantomFigure`. -/
noncomputable def analyticalSinogram : PlanarPhantomFigure → ℝ → ℝ → ℝ
  | .ellipse ε => ε.analyticalSinogram
  | .square S => S.analyticalSinogram
  | .rectangle R => R.analyticalSinogram

/-- Definitional unfolding of
`Papers.arxiv_2302_06283.PlanarPhantomFigure.analyticalSinogram`. -/
lemma analyticalSinogram_def (F : PlanarPhantomFigure) :
    F.analyticalSinogram =
      match F with
      | .ellipse ε => ε.analyticalSinogram
      | .square S => S.analyticalSinogram
      | .rectangle R => R.analyticalSinogram := rfl

/-- Closed-form analytical sinogram of `PlanarPhantomFigure.ellipse ε`. -/
@[simp, grind =]
theorem analyticalSinogram_ellipse (ε : EllipsePhantom) :
    (ellipse ε).analyticalSinogram = ε.analyticalSinogram := rfl

/-- Closed-form analytical sinogram of `PlanarPhantomFigure.square S`. -/
@[simp, grind =]
theorem analyticalSinogram_square (S : SquarePhantom) :
    (square S).analyticalSinogram = S.analyticalSinogram := rfl

/-- Closed-form analytical sinogram of `PlanarPhantomFigure.rectangle R`. -/
@[simp, grind =]
theorem analyticalSinogram_rectangle (R : RectanglePhantom) :
    (rectangle R).analyticalSinogram = R.analyticalSinogram := rfl

/-- Attenuation-weighted area ($\delta \pi a b$ for an ellipse, $\delta w^2$ for a square, and
$\delta w_1 w_2$ for a rectangle) of a `PlanarPhantomFigure`. -/
noncomputable def weightedArea : PlanarPhantomFigure → ℝ
  | .ellipse ε => ε.delta * Real.pi * ε.a * ε.b
  | .square S => S.delta * S.width ^ 2
  | .rectangle R => R.delta * R.widthX * R.widthY

/-- Definitional unfolding of
`Papers.arxiv_2302_06283.PlanarPhantomFigure.weightedArea`. -/
lemma weightedArea_def (F : PlanarPhantomFigure) :
    F.weightedArea =
      match F with
      | .ellipse ε => ε.delta * Real.pi * ε.a * ε.b
      | .square S => S.delta * S.width ^ 2
      | .rectangle R => R.delta * R.widthX * R.widthY := rfl

/-- Weighted area $\delta \pi a b$ of `PlanarPhantomFigure.ellipse ε`. -/
@[simp, grind =]
theorem weightedArea_ellipse (ε : EllipsePhantom) :
    (ellipse ε).weightedArea = ε.delta * Real.pi * ε.a * ε.b := rfl

/-- Weighted area $\delta w^2$ of `PlanarPhantomFigure.square S`. -/
@[simp, grind =]
theorem weightedArea_square (S : SquarePhantom) :
    (square S).weightedArea = S.delta * S.width ^ 2 := rfl

/-- Weighted area $\delta w_1 w_2$ of `PlanarPhantomFigure.rectangle R`. -/
@[simp, grind =]
theorem weightedArea_rectangle (R : RectanglePhantom) :
    (rectangle R).weightedArea = R.delta * R.widthX * R.widthY := rfl

end PlanarPhantomFigure

/-- Every `PlanarPhantomFigure` occupies a compact region in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_planarPhantomFigure_region (F : PlanarPhantomFigure) : IsCompact F.region := by
  cases F with
  | ellipse ε => exact isCompact_ellipsePhantom_region ε
  | square S =>
    rw [PlanarPhantomFigure.region_square, SquarePhantom.region_def]
    exact isCompact_squareRegion S.x0 S.y0 S.width S.phi
  | rectangle R =>
    rw [PlanarPhantomFigure.region_rectangle, RectanglePhantom.region_def]
    exact isCompact_rectangleRegion R.x0 R.y0 R.widthX R.widthY R.phi

/-- Compact support of `F.attenuation` on $\mathbb{R} \times \mathbb{R}$ for every
`F : PlanarPhantomFigure`. -/
theorem hasCompactSupport_planarPhantomFigure_attenuation (F : PlanarPhantomFigure) :
    HasCompactSupport F.attenuation := by
  cases F with
  | ellipse ε => exact hasCompactSupport_ellipsePhantom_attenuation ε
  | square S =>
    rw [PlanarPhantomFigure.attenuation_square, SquarePhantom.attenuation_def]
    exact hasCompactSupport_squareAttenuation S.x0 S.y0 S.width S.phi S.delta
  | rectangle R =>
    rw [PlanarPhantomFigure.attenuation_rectangle, RectanglePhantom.attenuation_def]
    exact hasCompactSupport_rectangleAttenuation R.x0 R.y0 R.widthX R.widthY R.phi R.delta

/-- Two-dimensional Lebesgue integrability of `F.attenuation` on $\mathbb{R} \times \mathbb{R}$ for
every `F : PlanarPhantomFigure`. -/
theorem integrable_planarPhantomFigure_attenuation (F : PlanarPhantomFigure) :
    Integrable F.attenuation volume := by
  cases F with
  | ellipse ε => exact integrable_ellipsePhantom_attenuation ε
  | square S =>
    rw [PlanarPhantomFigure.attenuation_square, SquarePhantom.attenuation_def]
    exact integrable_squareAttenuation S.width_pos.le S.x0 S.y0 S.phi S.delta
  | rectangle R =>
    rw [PlanarPhantomFigure.attenuation_rectangle, RectanglePhantom.attenuation_def]
    exact integrable_rectangleAttenuation R.widthX_pos.le R.widthY_pos.le
      R.x0 R.y0 R.phi R.delta

/-- Two-dimensional planar integral $\iint_{\mathbb{R}^2} F.\mathrm{attenuation} =
F.\mathrm{weightedArea}$ for every `F : PlanarPhantomFigure`. -/
theorem integral_planarPhantomFigure_attenuation (F : PlanarPhantomFigure) :
    (∫ xy : ℝ × ℝ, F.attenuation xy) = F.weightedArea := by
  cases F with
  | ellipse ε => exact integral_ellipsePhantom_attenuation ε
  | square S => exact integral_squarePhantom_attenuation S
  | rectangle R => exact integral_rectanglePhantom_attenuation R

/-- Unconditional Lebesgue integrability of `F.attenuation` along every sinogram line
$s \mapsto (t\cos\theta - s\sin\theta,\; t\sin\theta + s\cos\theta)$ for `F : PlanarPhantomFigure`.
-/
theorem integrable_sinogramLinePoint_planarPhantomFigure (F : PlanarPhantomFigure) (t θ : ℝ) :
    Integrable
      (fun s : ℝ ↦ F.attenuation (t * Real.cos θ - s * Real.sin θ, t * Real.sin θ + s * Real.cos θ))
      volume := by
  cases F with
  | ellipse ε =>
    simpa only [PlanarPhantomFigure.attenuation_ellipse, ← sinogramLinePoint_eq] using
      integrable_sinogramLinePoint_ellipsePhantom ε t θ
  | square S =>
    simpa only [PlanarPhantomFigure.attenuation_square, SquarePhantom.attenuation_def,
      ← sinogramLinePoint_eq] using
      integrable_sinogramLinePoint_squareAttenuation S.width_pos.le S.x0 S.y0 S.phi S.delta t θ
  | rectangle R =>
    simpa only [PlanarPhantomFigure.attenuation_rectangle, RectanglePhantom.attenuation_def,
      ← sinogramLinePoint_eq] using
      integrable_sinogramLinePoint_rectangleAttenuation R.widthX_pos.le R.widthY_pos.le
        R.x0 R.y0 R.phi R.delta t θ

/-- Unified exact analytical Radon transform theorem for any single `PlanarPhantomFigure`:
`radonSinogram F.attenuation t θ = F.analyticalSinogram t θ` for all $t, \theta \in \mathbb{R}$. -/
theorem radonSinogram_planarPhantomFigure (F : PlanarPhantomFigure) (t θ : ℝ) :
    radonSinogram F.attenuation t θ = F.analyticalSinogram t θ := by
  cases F with
  | ellipse ε => exact radonSinogram_ellipsePhantom ε t θ
  | square S => exact radonSinogram_squarePhantom S t θ
  | rectangle R => exact radonSinogram_rectanglePhantom R t θ

end PlanarPhantomFigure

section CompositePhantomSuperposition

/-- Combined planar attenuation function of a finite list of mixed `PlanarPhantomFigure`s, defined
as the pointwise sum of their individual attenuation functions. -/
noncomputable def compositePhantomAttenuation
    (fs : List PlanarPhantomFigure) (xy : ℝ × ℝ) : ℝ :=
  (fs.map PlanarPhantomFigure.attenuation).sum xy

/-- Pointwise definitional unfolding of
`Papers.arxiv_2302_06283.compositePhantomAttenuation`. -/
lemma compositePhantomAttenuation_def (fs : List PlanarPhantomFigure) (xy : ℝ × ℝ) :
    compositePhantomAttenuation fs xy = (fs.map PlanarPhantomFigure.attenuation).sum xy := rfl

/-- Function-level unfolding of
`Papers.arxiv_2302_06283.compositePhantomAttenuation`. -/
theorem compositePhantomAttenuation_eq_sum (fs : List PlanarPhantomFigure) :
    compositePhantomAttenuation fs = (fs.map PlanarPhantomFigure.attenuation).sum := rfl

/-- The empty list of figures induces identically zero attenuation. -/
@[simp, grind =]
theorem compositePhantomAttenuation_nil (xy : ℝ × ℝ) :
    compositePhantomAttenuation [] xy = 0 := rfl

/-- Cons-cell recursion for `Papers.arxiv_2302_06283.compositePhantomAttenuation`. -/
@[simp, grind =]
theorem compositePhantomAttenuation_cons (F : PlanarPhantomFigure)
    (fs : List PlanarPhantomFigure) (xy : ℝ × ℝ) :
    compositePhantomAttenuation (F :: fs) xy =
      F.attenuation xy + compositePhantomAttenuation fs xy := rfl

/-- List concatenation additivity for
`Papers.arxiv_2302_06283.compositePhantomAttenuation`. -/
theorem compositePhantomAttenuation_append (fs₁ fs₂ : List PlanarPhantomFigure) (xy : ℝ × ℝ) :
    compositePhantomAttenuation (fs₁ ++ fs₂) xy =
      compositePhantomAttenuation fs₁ xy + compositePhantomAttenuation fs₂ xy := by
  induction fs₁ with
  | nil => simp
  | cons F fs₁ ih =>
    simp only [List.cons_append, compositePhantomAttenuation_cons, ih]
    ring

/-- Closed-form analytical sinogram of a finite list of mixed `PlanarPhantomFigure`s, defined as
the sum of their individual closed-form analytical sinograms at $(t, \theta)$. -/
noncomputable def compositePhantomAnalyticalSinogram
    (fs : List PlanarPhantomFigure) (t θ : ℝ) : ℝ :=
  (fs.map fun F ↦ F.analyticalSinogram t θ).sum

/-- Definitional unfolding of
`Papers.arxiv_2302_06283.compositePhantomAnalyticalSinogram`. -/
lemma compositePhantomAnalyticalSinogram_def (fs : List PlanarPhantomFigure) (t θ : ℝ) :
    compositePhantomAnalyticalSinogram fs t θ =
      (fs.map fun F ↦ F.analyticalSinogram t θ).sum := rfl

/-- The empty composite phantom has identically zero analytical sinogram. -/
@[simp, grind =]
theorem compositePhantomAnalyticalSinogram_nil (t θ : ℝ) :
    compositePhantomAnalyticalSinogram [] t θ = 0 := rfl

/-- Cons-cell recursion for
`Papers.arxiv_2302_06283.compositePhantomAnalyticalSinogram`. -/
@[simp, grind =]
theorem compositePhantomAnalyticalSinogram_cons (F : PlanarPhantomFigure)
    (fs : List PlanarPhantomFigure) (t θ : ℝ) :
    compositePhantomAnalyticalSinogram (F :: fs) t θ =
      F.analyticalSinogram t θ + compositePhantomAnalyticalSinogram fs t θ := rfl

/-- List concatenation additivity for
`Papers.arxiv_2302_06283.compositePhantomAnalyticalSinogram`. -/
theorem compositePhantomAnalyticalSinogram_append
    (fs₁ fs₂ : List PlanarPhantomFigure) (t θ : ℝ) :
    compositePhantomAnalyticalSinogram (fs₁ ++ fs₂) t θ =
      compositePhantomAnalyticalSinogram fs₁ t θ + compositePhantomAnalyticalSinogram fs₂ t θ := by
  rw [compositePhantomAnalyticalSinogram_def, compositePhantomAnalyticalSinogram_def,
    compositePhantomAnalyticalSinogram_def, List.map_append, List.sum_append]

/-- Pairwise overlap additivity across arbitrary figure classes: at any planar point
$xy \in F_1.\mathrm{region} \cap F_2.\mathrm{region}$ where two figures overlap, the combined
attenuation `compositePhantomAttenuation [F₁, F₂] xy` equals $F_1.\mathrm{delta} +
F_2.\mathrm{delta}$. -/
theorem compositePhantomAttenuation_pair_of_mem_inter (F₁ F₂ : PlanarPhantomFigure) {xy : ℝ × ℝ}
    (h : xy ∈ F₁.region ∩ F₂.region) :
    compositePhantomAttenuation [F₁, F₂] xy = F₁.delta + F₂.delta := by
  simp only [compositePhantomAttenuation_cons, compositePhantomAttenuation_nil, add_zero,
    F₁.attenuation_of_mem h.1, F₂.attenuation_of_mem h.2]

/-- On $F_1.\mathrm{region} \setminus F_2.\mathrm{region}$, the two-figure composite attenuation
evaluates to $F_1.\mathrm{delta}$. -/
theorem compositePhantomAttenuation_pair_of_mem_diff_left (F₁ F₂ : PlanarPhantomFigure)
    {xy : ℝ × ℝ} (h : xy ∈ F₁.region \ F₂.region) :
    compositePhantomAttenuation [F₁, F₂] xy = F₁.delta := by
  simp only [compositePhantomAttenuation_cons, compositePhantomAttenuation_nil, add_zero,
    F₁.attenuation_of_mem h.1, F₂.attenuation_of_notMem h.2]

/-- On $F_2.\mathrm{region} \setminus F_1.\mathrm{region}$, the two-figure composite attenuation
evaluates to $F_2.\mathrm{delta}$. -/
theorem compositePhantomAttenuation_pair_of_mem_diff_right (F₁ F₂ : PlanarPhantomFigure)
    {xy : ℝ × ℝ} (h : xy ∈ F₂.region \ F₁.region) :
    compositePhantomAttenuation [F₁, F₂] xy = F₂.delta := by
  simp only [compositePhantomAttenuation_cons, compositePhantomAttenuation_nil, add_zero,
    F₁.attenuation_of_notMem h.2, F₂.attenuation_of_mem h.1, zero_add]

/-- Outside $F_1.\mathrm{region} \cup F_2.\mathrm{region}$, the two-figure composite attenuation
vanishes. -/
theorem compositePhantomAttenuation_pair_of_notMem_union (F₁ F₂ : PlanarPhantomFigure)
    {xy : ℝ × ℝ} (h : xy ∉ F₁.region ∪ F₂.region) :
    compositePhantomAttenuation [F₁, F₂] xy = 0 := by
  have h₁ : xy ∉ F₁.region := fun hm ↦ h (Set.mem_union_left _ hm)
  have h₂ : xy ∉ F₂.region := fun hm ↦ h (Set.mem_union_right _ hm)
  simp only [compositePhantomAttenuation_cons, compositePhantomAttenuation_nil, add_zero,
    F₁.attenuation_of_notMem h₁, F₂.attenuation_of_notMem h₂]

/-- `Finset`-indexed overlap additivity for arbitrary mixed planar figures: at any point
$xy \in \mathbb{R} \times \mathbb{R}$, the total attenuation equals the sum of `(F i).delta` over
all indices $i \in s$ whose figure region contains $xy$. -/
theorem finset_planarPhantomFigure_attenuation_apply {ι : Type*} (s : Finset ι)
    (F : ι → PlanarPhantomFigure) (xy : ℝ × ℝ)
    [DecidablePred fun i ↦ xy ∈ (F i).region] :
    (∑ i ∈ s, (F i).attenuation xy) = ∑ i ∈ s with xy ∈ (F i).region, (F i).delta := by
  rw [← Finset.sum_apply xy s (fun i ↦ (F i).attenuation)]
  simp_rw [(F _).attenuation_eq_figureAttenuation]
  exact figureAttenuation_finset_sum_apply s (fun i ↦ (F i).region) (fun i ↦ (F i).delta) xy

/-- Unconditional `Finset`-indexed sinogram superposition on function-space sums of mixed
`PlanarPhantomFigure`s. -/
theorem radonSinogram_finset_planarPhantomFigure {ι : Type*} (s : Finset ι)
    (F : ι → PlanarPhantomFigure) (t θ : ℝ) :
    radonSinogram (∑ i ∈ s, (F i).attenuation) t θ =
      ∑ i ∈ s, (F i).analyticalSinogram t θ := by
  rw [radonSinogram_finset_sum s t θ (fun i _ ↦ by
    simpa only [sinogramLinePoint_eq] using
      integrable_sinogramLinePoint_planarPhantomFigure (F i) t θ)]
  exact Finset.sum_congr rfl fun i _ ↦ radonSinogram_planarPhantomFigure (F i) t θ

/-- Unconditional pointwise `Finset`-indexed sinogram superposition for mixed
`PlanarPhantomFigure`s. -/
theorem radonSinogram_fun_finset_planarPhantomFigure {ι : Type*} (s : Finset ι)
    (F : ι → PlanarPhantomFigure) (t θ : ℝ) :
    radonSinogram (fun xy ↦ ∑ i ∈ s, (F i).attenuation xy) t θ =
      ∑ i ∈ s, (F i).analyticalSinogram t θ := by
  rw [radonSinogram_fun_finset_sum s t θ (fun i _ ↦ by
    simpa only [sinogramLinePoint_eq] using
      integrable_sinogramLinePoint_planarPhantomFigure (F i) t θ)]
  exact Finset.sum_congr rfl fun i _ ↦ radonSinogram_planarPhantomFigure (F i) t θ

/-- Every composite phantom attenuation `compositePhantomAttenuation fs` has compact support on
$\mathbb{R} \times \mathbb{R}$. -/
theorem hasCompactSupport_compositePhantomAttenuation (fs : List PlanarPhantomFigure) :
    HasCompactSupport (compositePhantomAttenuation fs) := by
  induction fs with
  | nil =>
    change HasCompactSupport (0 : ℝ × ℝ → ℝ)
    exact HasCompactSupport.zero
  | cons F fs ih =>
    change HasCompactSupport (F.attenuation + compositePhantomAttenuation fs)
    exact (hasCompactSupport_planarPhantomFigure_attenuation F).add ih

/-- Every composite phantom attenuation `compositePhantomAttenuation fs` is Lebesgue integrable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_compositePhantomAttenuation (fs : List PlanarPhantomFigure) :
    Integrable (compositePhantomAttenuation fs) volume := by
  induction fs with
  | nil =>
    change Integrable (0 : ℝ × ℝ → ℝ) volume
    exact integrable_zero (ℝ × ℝ) ℝ volume
  | cons F fs ih =>
    change Integrable (F.attenuation + compositePhantomAttenuation fs) volume
    exact (integrable_planarPhantomFigure_attenuation F).add ih

/-- Unconditional line integrability of `compositePhantomAttenuation fs` along every sinogram line
$s \mapsto (t\cos\theta - s\sin\theta,\; t\sin\theta + s\cos\theta)$. -/
theorem integrable_sinogramLinePoint_compositePhantomAttenuation (fs : List PlanarPhantomFigure)
    (t θ : ℝ) :
    Integrable
      (fun s : ℝ ↦
        compositePhantomAttenuation fs
          (t * Real.cos θ - s * Real.sin θ, t * Real.sin θ + s * Real.cos θ))
      volume := by
  rw [compositePhantomAttenuation_eq_sum]
  simpa only [sinogramLinePoint_eq] using
    integrable_sinogramLinePoint_list_sum (fs.map PlanarPhantomFigure.attenuation) t θ fun f hf ↦ by
      rw [List.mem_map] at hf
      rcases hf with ⟨F, _, rfl⟩
      simpa only [sinogramLinePoint_eq] using
        integrable_sinogramLinePoint_planarPhantomFigure F t θ

/-- Mixed-figure analytical sinogram superposition theorem: for any finite list `fs` combining
ellipses, squares, and rectangles, `radonSinogram (compositePhantomAttenuation fs) t θ` equals the
sum `compositePhantomAnalyticalSinogram fs t θ` of their individual closed-form analytical
sinograms at $(t, \theta)$, unconditionally for all $t, \theta \in \mathbb{R}$. -/
theorem radonSinogram_compositePhantomAttenuation (fs : List PlanarPhantomFigure) (t θ : ℝ) :
    radonSinogram (compositePhantomAttenuation fs) t θ =
      compositePhantomAnalyticalSinogram fs t θ := by
  rw [compositePhantomAttenuation_eq_sum,
    radonSinogram_list_sum (fs.map PlanarPhantomFigure.attenuation) t θ, List.map_map,
    compositePhantomAnalyticalSinogram_def]
  · congr 1
    exact List.map_congr_left fun F _ ↦ radonSinogram_planarPhantomFigure F t θ
  · intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨F, _, rfl⟩
    simpa only [sinogramLinePoint_eq] using
      integrable_sinogramLinePoint_planarPhantomFigure F t θ

/-- Total planar integral of `compositePhantomAttenuation fs` equals the sum of weighted areas
`(fs.map PlanarPhantomFigure.weightedArea).sum`. -/
theorem integral_compositePhantomAttenuation (fs : List PlanarPhantomFigure) :
    (∫ xy : ℝ × ℝ, compositePhantomAttenuation fs xy) =
      (fs.map PlanarPhantomFigure.weightedArea).sum := by
  induction fs with
  | nil => simp
  | cons F fs ih =>
    simp only [compositePhantomAttenuation_cons, List.map_cons, List.sum_cons]
    rw [integral_add (integrable_planarPhantomFigure_attenuation F)
      (integrable_compositePhantomAttenuation fs), integral_planarPhantomFigure_attenuation F, ih]

/-- Total sinogram projection mass conservation for `compositePhantomAttenuation fs` at every angle
$\theta \in \mathbb{R}$. -/
theorem integral_radonSinogram_compositePhantomAttenuation
    (fs : List PlanarPhantomFigure) (θ : ℝ) :
    (∫ t : ℝ, radonSinogram (compositePhantomAttenuation fs) t θ) =
      (fs.map PlanarPhantomFigure.weightedArea).sum := by
  rw [integral_radonSinogram (integrable_compositePhantomAttenuation fs) θ,
    integral_compositePhantomAttenuation]

end CompositePhantomSuperposition

section MixedThreeClassWitness

/-- Non-circular rotated off-center `EllipsePhantom` component of `sampleMixedCompositePhantom`,
with semi-axes $a = 2$, $b = 1$, center $(1/2, -1/3)$, rotation angle $\pi / 6$, and attenuation
$\delta = 1$. -/
noncomputable def sampleCompositeEllipse : EllipsePhantom where
  a := 2
  b := 1
  x0 := 1 / 2
  y0 := -1 / 3
  phi := Real.pi / 6
  delta := 1
  a_pos := by norm_num
  b_pos := by norm_num

/-- Definitional unfolding of `Papers.arxiv_2302_06283.sampleCompositeEllipse`. -/
lemma sampleCompositeEllipse_def :
    sampleCompositeEllipse =
      ⟨2, 1, 1 / 2, -1 / 3, Real.pi / 6, 1, by norm_num, by norm_num⟩ := rfl

/-- Rotated off-center `SquarePhantom` component of `sampleMixedCompositePhantom`, with center
$(1/4, 1/5)$, side length $w = 2$, rotation angle $\pi / 4$, and attenuation $\delta = 2$. -/
noncomputable def sampleCompositeSquare : SquarePhantom where
  x0 := 1 / 4
  y0 := 1 / 5
  width := 2
  phi := Real.pi / 4
  delta := 2
  width_pos := by norm_num

/-- Definitional unfolding of `Papers.arxiv_2302_06283.sampleCompositeSquare`. -/
lemma sampleCompositeSquare_def :
    sampleCompositeSquare = ⟨1 / 4, 1 / 5, 2, Real.pi / 4, 2, by norm_num⟩ := rfl

/-- Non-square rotated off-center `RectanglePhantom` component of `sampleMixedCompositePhantom`,
with center $(-1/4, 1/6)$, side widths $w_1 = 4$, $w_2 = 2$, rotation angle $\pi / 3$, and
attenuation $\delta = 3$. -/
noncomputable def sampleCompositeRectangle : RectanglePhantom where
  x0 := -1 / 4
  y0 := 1 / 6
  widthX := 4
  widthY := 2
  phi := Real.pi / 3
  delta := 3
  widthX_pos := by norm_num
  widthY_pos := by norm_num

/-- Definitional unfolding of `Papers.arxiv_2302_06283.sampleCompositeRectangle`. -/
lemma sampleCompositeRectangle_def :
    sampleCompositeRectangle =
      ⟨-1 / 4, 1 / 6, 4, 2, Real.pi / 3, 3, by norm_num, by norm_num⟩ := rfl

/-- Concrete mixed three-class composite phantom combining a non-circular rotated ellipse, a
rotated square, and a non-square rotated rectangle overlapping on a neighborhood of $(0, 0)$. -/
noncomputable def sampleMixedCompositePhantom : List PlanarPhantomFigure :=
  [.ellipse sampleCompositeEllipse, .square sampleCompositeSquare,
    .rectangle sampleCompositeRectangle]

/-- Definitional unfolding of `Papers.arxiv_2302_06283.sampleMixedCompositePhantom`. -/
lemma sampleMixedCompositePhantom_def :
    sampleMixedCompositePhantom =
      [.ellipse sampleCompositeEllipse, .square sampleCompositeSquare,
        .rectangle sampleCompositeRectangle] := rfl

/-- Non-degeneracy of the three components of `sampleMixedCompositePhantom`: the ellipse is
non-circular ($a \ne b$), the rectangle is non-square ($\mathrm{widthX} \ne \mathrm{widthY}$), and
all three rotation angles are nonzero. -/
theorem sampleMixedCompositePhantom_nondegenerate :
    sampleCompositeEllipse.a ≠ sampleCompositeEllipse.b ∧
      sampleCompositeRectangle.widthX ≠ sampleCompositeRectangle.widthY ∧
      sampleCompositeEllipse.phi ≠ 0 ∧
      sampleCompositeSquare.phi ≠ 0 ∧
      sampleCompositeRectangle.phi ≠ 0 := by
  rw [sampleCompositeEllipse_def, sampleCompositeSquare_def, sampleCompositeRectangle_def]
  refine ⟨by norm_num, by norm_num, div_ne_zero Real.pi_ne_zero (by norm_num),
    div_ne_zero Real.pi_ne_zero (by norm_num), div_ne_zero Real.pi_ne_zero (by norm_num)⟩

private lemma rotoTranslated_sq_sum (x₀ y₀ φ x y : ℝ) :
    rotoTranslatedX x₀ y₀ φ (x, y) ^ 2 + rotoTranslatedY x₀ y₀ φ (x, y) ^ 2 =
      (x - x₀) ^ 2 + (y - y₀) ^ 2 := by
  rw [rotoTranslatedX_mk, rotoTranslatedY_mk]
  linear_combination ((x - x₀) ^ 2 + (y - y₀) ^ 2) * Real.cos_sq_add_sin_sq φ

private lemma continuous_rotoTranslatedX (x₀ y₀ φ : ℝ) :
    Continuous (rotoTranslatedX x₀ y₀ φ) := by
  rw [rotoTranslatedX_def]
  fun_prop

private lemma continuous_rotoTranslatedY (x₀ y₀ φ : ℝ) :
    Continuous (rotoTranslatedY x₀ y₀ φ) := by
  rw [rotoTranslatedY_def]
  fun_prop

private lemma mem_interior_ellipseRegion_of_sq_lt {a b x₀ y₀ φ x y : ℝ}
    (ha : 1 ≤ a ^ 2) (hb : 1 ≤ b ^ 2) (hxy : (x - x₀) ^ 2 + (y - y₀) ^ 2 < 1) :
    (x, y) ∈ interior (ellipseRegion a b x₀ y₀ φ) := by
  have hcontX := continuous_rotoTranslatedX x₀ y₀ φ
  have hcontY := continuous_rotoTranslatedY x₀ y₀ φ
  refine mem_interior.mpr
    ⟨{pq | rotoTranslatedX x₀ y₀ φ pq ^ 2 / a ^ 2 + rotoTranslatedY x₀ y₀ φ pq ^ 2 / b ^ 2 < 1},
      fun _ hpq ↦ mem_ellipseRegion_iff.mpr (le_of_lt hpq),
      isOpen_lt (((hcontX.pow 2).div_const _).add ((hcontY.pow 2).div_const _)) continuous_const,
      ?_⟩
  change rotoTranslatedX x₀ y₀ φ (x, y) ^ 2 / a ^ 2 +
    rotoTranslatedY x₀ y₀ φ (x, y) ^ 2 / b ^ 2 < 1
  have hnorm := rotoTranslated_sq_sum x₀ y₀ φ x y
  have hx : rotoTranslatedX x₀ y₀ φ (x, y) ^ 2 / a ^ 2 ≤ rotoTranslatedX x₀ y₀ φ (x, y) ^ 2 :=
    div_le_self (sq_nonneg _) ha
  have hy : rotoTranslatedY x₀ y₀ φ (x, y) ^ 2 / b ^ 2 ≤ rotoTranslatedY x₀ y₀ φ (x, y) ^ 2 :=
    div_le_self (sq_nonneg _) hb
  linarith

private lemma mem_interior_rectangleRegion_of_sq_lt {x₀ y₀ w₁ w₂ φ x y : ℝ}
    (hw₁ : 0 < w₁ / 2) (hw₂ : 0 < w₂ / 2)
    (hx_lt : (x - x₀) ^ 2 + (y - y₀) ^ 2 < (w₁ / 2) ^ 2)
    (hy_lt : (x - x₀) ^ 2 + (y - y₀) ^ 2 < (w₂ / 2) ^ 2) :
    (x, y) ∈ interior (rectangleRegion x₀ y₀ w₁ w₂ φ) := by
  have hcontX := continuous_rotoTranslatedX x₀ y₀ φ
  have hcontY := continuous_rotoTranslatedY x₀ y₀ φ
  refine mem_interior.mpr
    ⟨{pq | |rotoTranslatedX x₀ y₀ φ pq| < w₁ / 2 ∧ |rotoTranslatedY x₀ y₀ φ pq| < w₂ / 2},
      fun _ ⟨h₁, h₂⟩ ↦ mem_rectangleRegion_iff.mpr ⟨le_of_lt h₁, le_of_lt h₂⟩,
      (isOpen_lt hcontX.abs continuous_const).inter (isOpen_lt hcontY.abs continuous_const), ?_⟩
  have hnorm := rotoTranslated_sq_sum x₀ y₀ φ x y
  have hx_sq : rotoTranslatedX x₀ y₀ φ (x, y) ^ 2 < (w₁ / 2) ^ 2 := by
    linarith [sq_nonneg (rotoTranslatedY x₀ y₀ φ (x, y))]
  have hy_sq : rotoTranslatedY x₀ y₀ φ (x, y) ^ 2 < (w₂ / 2) ^ 2 := by
    linarith [sq_nonneg (rotoTranslatedX x₀ y₀ φ (x, y))]
  exact ⟨(sq_lt_sq.mp hx_sq).trans_eq (abs_of_pos hw₁),
    (sq_lt_sq.mp hy_sq).trans_eq (abs_of_pos hw₂)⟩

/-- The origin $(0, 0)$ is a common interior point of the ellipse, square, and rectangle regions
comprising `sampleMixedCompositePhantom`. -/
theorem origin_mem_interior_sampleMixedCompositePhantom :
    (0, 0) ∈ interior sampleCompositeEllipse.region ∧
      (0, 0) ∈ interior sampleCompositeSquare.region ∧
      (0, 0) ∈ interior sampleCompositeRectangle.region := by
  refine ⟨?_, ?_, ?_⟩
  · rw [EllipsePhantom.region_eq, sampleCompositeEllipse_def]
    exact mem_interior_ellipseRegion_of_sq_lt (by norm_num) (by norm_num) (by norm_num)
  · rw [SquarePhantom.region_def, squareRegion_eq_rectangleRegion, sampleCompositeSquare_def]
    exact mem_interior_rectangleRegion_of_sq_lt (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [RectanglePhantom.region_def, sampleCompositeRectangle_def]
    exact mem_interior_rectangleRegion_of_sq_lt (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

private lemma origin_mem_triple_inter_sampleMixedCompositePhantom :
    (0, 0) ∈ sampleCompositeEllipse.region ∩ sampleCompositeSquare.region ∩
      sampleCompositeRectangle.region := by
  rcases origin_mem_interior_sampleMixedCompositePhantom with ⟨h₁, h₂, h₃⟩
  exact ⟨⟨interior_subset h₁, interior_subset h₂⟩, interior_subset h₃⟩

/-- Nonempty triple intersection of the ellipse, square, and rectangle regions in
`sampleMixedCompositePhantom`. -/
theorem sampleMixedCompositePhantom_triple_inter_nonempty :
    (sampleCompositeEllipse.region ∩ sampleCompositeSquare.region ∩
      sampleCompositeRectangle.region).Nonempty :=
  ⟨(0, 0), origin_mem_triple_inter_sampleMixedCompositePhantom⟩

/-- Exact additive overlap attenuation of `sampleMixedCompositePhantom` at the common interior
point $(0, 0)$: `compositePhantomAttenuation sampleMixedCompositePhantom (0, 0) = 6`
($= 1 + 2 + 3$). -/
theorem compositePhantomAttenuation_sampleMixedCompositePhantom_origin :
    compositePhantomAttenuation sampleMixedCompositePhantom (0, 0) = 6 := by
  rcases origin_mem_triple_inter_sampleMixedCompositePhantom with ⟨⟨hE, hS⟩, hR⟩
  have hE' : (PlanarPhantomFigure.ellipse sampleCompositeEllipse).attenuation (0, 0) = 1 := by
    rw [(PlanarPhantomFigure.ellipse sampleCompositeEllipse).attenuation_of_mem hE,
      PlanarPhantomFigure.delta_ellipse, sampleCompositeEllipse_def]
  have hS' : (PlanarPhantomFigure.square sampleCompositeSquare).attenuation (0, 0) = 2 := by
    rw [(PlanarPhantomFigure.square sampleCompositeSquare).attenuation_of_mem hS,
      PlanarPhantomFigure.delta_square, sampleCompositeSquare_def]
  have hR' : (PlanarPhantomFigure.rectangle sampleCompositeRectangle).attenuation (0, 0) = 3 := by
    rw [(PlanarPhantomFigure.rectangle sampleCompositeRectangle).attenuation_of_mem hR,
      PlanarPhantomFigure.delta_rectangle, sampleCompositeRectangle_def]
  rw [sampleMixedCompositePhantom_def, compositePhantomAttenuation_cons,
    compositePhantomAttenuation_cons, compositePhantomAttenuation_cons,
    compositePhantomAttenuation_nil, hE', hS', hR']
  norm_num

private lemma analyticalSinogram_sampleCompositeEllipse_zero :
    sampleCompositeEllipse.analyticalSinogram 0 0 = 16 * Real.sqrt 3 / 13 := by
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hang : (0 : ℝ) - Real.pi / 6 = -(Real.pi / 6) := zero_sub _
  have ht :
      rotoTranslatedOffset sampleCompositeEllipse.x0 sampleCompositeEllipse.y0 0 0 ^ 2 ≤
        sampleCompositeEllipse.b ^ 2 *
            Real.sin (rotoTranslatedAngle 0 sampleCompositeEllipse.phi) ^ 2 +
          sampleCompositeEllipse.a ^ 2 *
            Real.cos (rotoTranslatedAngle 0 sampleCompositeEllipse.phi) ^ 2 := by
    rw [sampleCompositeEllipse_def, rotoTranslatedOffset_apply, rotoTranslatedAngle_apply]
    dsimp only
    rw [hang, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_six, Real.cos_pi_div_six, hsq3]
    norm_num
  rw [EllipsePhantom.analyticalSinogram_apply, analyticalEllipseSinogram_of_sq_le ht,
    sampleCompositeEllipse_def, rotoTranslatedOffset_apply, rotoTranslatedAngle_apply]
  dsimp only
  rw [hang, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg,
    Real.sin_pi_div_six, Real.cos_pi_div_six, hsq3]
  have hrad :
      (1 ^ 2 * (-(1 / 2)) ^ 2 + 2 ^ 2 * (3 / 4) -
          (0 - 1 / 2 * 1 - -1 / 3 * 0) ^ 2 : ℝ) = 3 := by norm_num
  rw [hrad]
  ring

private lemma analyticalSinogram_sampleCompositeSquare_zero :
    sampleCompositeSquare.analyticalSinogram 0 0 = 4 * Real.sqrt 2 - 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt_one : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsin : Real.sin (0 - sampleCompositeSquare.phi) ≠ 0 := by
    rw [sampleCompositeSquare_def]
    dsimp only
    rw [zero_sub, Real.sin_neg, Real.sin_pi_div_four]
    linarith
  have hcos : Real.cos (0 - sampleCompositeSquare.phi) ≠ 0 := by
    rw [sampleCompositeSquare_def]
    dsimp only
    rw [zero_sub, Real.cos_neg, Real.cos_pi_div_four]
    linarith
  rw [← radonSinogram_squarePhantom,
    radonSinogram_squarePhantom_of_ne_zero sampleCompositeSquare hsin hcos,
    sampleCompositeSquare_def]
  dsimp only
  rw [zero_sub, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.cos_zero, Real.sin_zero, abs_neg, abs_of_pos (div_pos hs2_pos two_pos)]
  have hprod : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hsq
  have hdiv : (2 : ℝ) / (Real.sqrt 2 / 2) = 2 * Real.sqrt 2 := by
    have hne : Real.sqrt 2 / 2 ≠ 0 := by linarith
    rw [div_eq_iff hne]
    linear_combination -4 * hprod
  have hoff : |(0 : ℝ) - 1 / 4 * 1 - 1 / 5 * 0| = 1 / 4 := by norm_num
  rw [hprod, hdiv, hoff, min_self]
  have hthird :
      (2 / 2 * (Real.sqrt 2 / 2) + 2 / 2 * (Real.sqrt 2 / 2) - 1 / 4) / (1 / 2 : ℝ) =
        2 * Real.sqrt 2 - 1 / 2 := by ring
  rw [hthird, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private lemma analyticalSinogram_sampleCompositeRectangle_zero :
    sampleCompositeRectangle.analyticalSinogram 0 0 = 3 * Real.sqrt 3 + 6 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_lt_two : Real.sqrt 3 < 2 := by nlinarith
  have hthree_lt : 3 < 2 * Real.sqrt 3 := by nlinarith
  have hsin : Real.sin (0 - sampleCompositeRectangle.phi) ≠ 0 := by
    rw [sampleCompositeRectangle_def]
    dsimp only
    rw [zero_sub, Real.sin_neg, Real.sin_pi_div_three]
    linarith
  have hcos : Real.cos (0 - sampleCompositeRectangle.phi) ≠ 0 := by
    rw [sampleCompositeRectangle_def]
    dsimp only
    rw [zero_sub, Real.cos_neg, Real.cos_pi_div_three]
    norm_num
  rw [← radonSinogram_rectanglePhantom,
    radonSinogram_rectanglePhantom_of_ne_zero sampleCompositeRectangle hsin hcos,
    sampleCompositeRectangle_def]
  dsimp only
  rw [zero_sub, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_three, Real.cos_pi_div_three,
    Real.cos_zero, Real.sin_zero, abs_neg, abs_of_pos (div_pos hs3_pos two_pos),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hdivX : (4 : ℝ) / (Real.sqrt 3 / 2) = 8 * Real.sqrt 3 / 3 := by
    have hne : Real.sqrt 3 / 2 ≠ 0 := by linarith
    rw [div_eq_iff hne]
    linear_combination -(4 / 3 : ℝ) * hsq3
  have hdivY : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
  have hoff : |(0 : ℝ) - -1 / 4 * 1 - 1 / 6 * 0| = 1 / 4 := by norm_num
  have hthird :
      (4 / 2 * (1 / 2) + 2 / 2 * (Real.sqrt 3 / 2) - 1 / 4) /
          (Real.sqrt 3 / 2 * (1 / 2)) = Real.sqrt 3 + 2 := by
    have hne : Real.sqrt 3 / 2 * (1 / 2) ≠ 0 := by linarith
    rw [div_eq_iff hne]
    linear_combination -(1 / 4 : ℝ) * hsq3
  have hmin1 : min (8 * Real.sqrt 3 / 3) 4 = 4 := min_eq_right (by linarith)
  rw [hdivX, hdivY, hoff, hthird, hmin1, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- Exact closed-form evaluation of the Radon sinogram of `sampleMixedCompositePhantom` at
$(t, \theta) = (0, 0)$: the mixed three-class sinogram equals
$55\sqrt{3}/13 + 4\sqrt{2} + 5$. -/
theorem radonSinogram_sampleMixedCompositePhantom_zero :
    radonSinogram (compositePhantomAttenuation sampleMixedCompositePhantom) 0 0 =
      55 * Real.sqrt 3 / 13 + 4 * Real.sqrt 2 + 5 := by
  rw [radonSinogram_compositePhantomAttenuation, sampleMixedCompositePhantom_def,
    compositePhantomAnalyticalSinogram_cons, compositePhantomAnalyticalSinogram_cons,
    compositePhantomAnalyticalSinogram_cons, compositePhantomAnalyticalSinogram_nil,
    PlanarPhantomFigure.analyticalSinogram_ellipse, PlanarPhantomFigure.analyticalSinogram_square,
    PlanarPhantomFigure.analyticalSinogram_rectangle,
    analyticalSinogram_sampleCompositeEllipse_zero,
    analyticalSinogram_sampleCompositeSquare_zero,
    analyticalSinogram_sampleCompositeRectangle_zero]
  ring

/-- Strict positivity of the exact analytical Radon sinogram of `sampleMixedCompositePhantom` at
$(t, \theta) = (0, 0)$. -/
theorem radonSinogram_sampleMixedCompositePhantom_zero_pos :
    0 < radonSinogram (compositePhantomAttenuation sampleMixedCompositePhantom) 0 0 := by
  rw [radonSinogram_sampleMixedCompositePhantom_zero]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Total sinogram projection integral of `sampleMixedCompositePhantom` at every angle
$\theta \in \mathbb{R}$, equal to $2\pi + 32$ ($= 2\pi + 8 + 24$). -/
theorem integral_radonSinogram_sampleMixedCompositePhantom (θ : ℝ) :
    (∫ t : ℝ, radonSinogram (compositePhantomAttenuation sampleMixedCompositePhantom) t θ) =
      2 * Real.pi + 32 := by
  rw [integral_radonSinogram_compositePhantomAttenuation, sampleMixedCompositePhantom_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    PlanarPhantomFigure.weightedArea_ellipse, PlanarPhantomFigure.weightedArea_square,
    PlanarPhantomFigure.weightedArea_rectangle, sampleCompositeEllipse_def,
    sampleCompositeSquare_def, sampleCompositeRectangle_def]
  ring

end MixedThreeClassWitness

end Papers.arxiv_2302_06283
