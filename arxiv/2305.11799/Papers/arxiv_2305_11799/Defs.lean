module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v1), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import PaperLib.Analysis.Spectral.NeumannSpectrum.ConvexCounting
public import PaperLib.Analysis.Spectral.NeumannSpectrum.IntervalRectangle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Measure.Haar.Hausdorff

import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Core Definitions, Conjecture 1.1, and Parallelograms for `arXiv:2305.11799`

Canonical definitions, geometric carriers, and spectral/metric formulas for Corentin Léna and
Jonathan Rohleder, *"Estimates for the lowest Neumann eigenvalues of parallelograms and domains of
constant width"* (`arXiv:2305.11799v1`), formulated on `EuclideanSpace ℝ (Fin 2)` and the
variational Neumann Laplacian `TauCeti.PDE.neumannEigenvalue` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.E2`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2305_11799.mu1`, `mu2`, `mu3`: the first three variational Neumann eigenvalues
  `μ₁(Ω) = neumannEigenvalue Ω 0`, `μ₂(Ω) = neumannEigenvalue Ω 1`,
  `μ₃(Ω) = neumannEigenvalue Ω 2`.
* `Papers.arxiv_2305_11799.planarArea`, `planarPerimeter`: Euclidean area `|Ω|` and perimeter
  `L(Ω) = μHE[1](∂Ω)`.
* `Papers.arxiv_2305_11799.Conjecture1`: the Laugesen–Siudeja isoperimetric conjecture
  `L(Ω)^2 μ₂(Ω) ≤ 16 π^2` for bounded convex planar domains, with equality iff `Ω` is isometric to
  a square or an equilateral triangle.
* `Papers.arxiv_2305_11799.Parallelogram`: planar parallelograms spanned by two linearly
  independent vectors `v₁, v₂ ∈ E2`, with side lengths, angle, area, perimeter, open domain
  `toOpens`, Rellich compactness, area/perimeter identities, and exact rectangle eigenvalues.

## Source correspondence

Corresponds to Section 1 (`\label{conj}`, `main.tex:267-308`) and Section 3 parallelogram geometry
(`main.tex:443-460`) of `main.tex` (`arXiv:2305.11799v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Section 1: Planar Spectral and Geometric Quantities -/

section PlanarQuantities

/-- The two-dimensional Euclidean plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The first variational Neumann eigenvalue `μ₁(Ω) = neumannEigenvalue Ω 0` (`= 0` on nonempty
finite-volume open sets). -/
def mu1 (Ω : Opens E2) : ℝ := TauCeti.PDE.neumannEigenvalue Ω 0
/-- Definitional unfolding of `mu1`. -/
theorem mu1_def (Ω : Opens E2) : mu1 Ω = TauCeti.PDE.neumannEigenvalue Ω 0 := by exact rfl
@[simp] theorem mu1_apply (Ω : Opens E2) : mu1 Ω = TauCeti.PDE.neumannEigenvalue Ω 0 := by exact rfl

/-- The second variational Neumann eigenvalue `μ₂(Ω) = neumannEigenvalue Ω 1`, i.e., the first
non-trivial Neumann eigenvalue on a bounded connected Lipschitz domain. -/
def mu2 (Ω : Opens E2) : ℝ := TauCeti.PDE.neumannEigenvalue Ω 1
/-- Definitional unfolding of `mu2`. -/
theorem mu2_def (Ω : Opens E2) : mu2 Ω = TauCeti.PDE.neumannEigenvalue Ω 1 := by exact rfl
@[simp] theorem mu2_apply (Ω : Opens E2) : mu2 Ω = TauCeti.PDE.neumannEigenvalue Ω 1 := by exact rfl

/-- The third variational Neumann eigenvalue `μ₃(Ω) = neumannEigenvalue Ω 2`, i.e., the second
non-trivial Neumann eigenvalue on a bounded connected Lipschitz domain. -/
def mu3 (Ω : Opens E2) : ℝ := TauCeti.PDE.neumannEigenvalue Ω 2
/-- Definitional unfolding of `mu3`. -/
theorem mu3_def (Ω : Opens E2) : mu3 Ω = TauCeti.PDE.neumannEigenvalue Ω 2 := by exact rfl
@[simp] theorem mu3_apply (Ω : Opens E2) : mu3 Ω = TauCeti.PDE.neumannEigenvalue Ω 2 := by exact rfl

/-- The planar Lebesgue area `|Ω| = volume.real Ω` of an open subset `Ω ⊆ E2`. -/
def planarArea (Ω : Opens E2) : ℝ := volume.real (Ω : Set E2)
/-- Definitional unfolding of `planarArea`. -/
theorem planarArea_def (Ω : Opens E2) : planarArea Ω = volume.real (Ω : Set E2) := by exact rfl
@[simp] theorem planarArea_apply (Ω : Opens E2) : planarArea Ω = volume.real (Ω : Set E2) := by
  exact rfl

/-- The planar perimeter `L(Ω) = (μHE[1] (frontier Ω)).toReal` of an open subset `Ω ⊆ E2`. -/
def planarPerimeter (Ω : Opens E2) : ℝ := NeumannSpectrum.planarPerimeter (Ω : Set E2)
/-- Definitional unfolding of `planarPerimeter`. -/
theorem planarPerimeter_def (Ω : Opens E2) :
    planarPerimeter Ω = (Measure.euclideanHausdorffMeasure 1 (frontier (Ω : Set E2))).toReal := by
  exact rfl
@[simp] theorem planarPerimeter_apply (Ω : Opens E2) :
    planarPerimeter Ω = (Measure.euclideanHausdorffMeasure 1 (frontier (Ω : Set E2))).toReal := by
  exact rfl

/-- The open axis-aligned square `(0, ℓ)² ⊆ E2`. -/
def squareOpen (ℓ : ℝ) : Opens E2 := NeumannSpectrum.rectangleOpen 0 ℓ 0 ℓ
/-- Coercion of `squareOpen ℓ` to a subset of `E2`. -/
theorem squareOpen_def (ℓ : ℝ) :
    (squareOpen ℓ : Set E2) = { x : E2 | 0 < x 0 ∧ x 0 < ℓ ∧ 0 < x 1 ∧ x 1 < ℓ } :=
  NeumannSpectrum.coe_rectangleOpen 0 ℓ 0 ℓ
@[simp] theorem mem_squareOpen_iff (ℓ : ℝ) (x : E2) :
    x ∈ squareOpen ℓ ↔ 0 < x 0 ∧ x 0 < ℓ ∧ 0 < x 1 ∧ x 1 < ℓ :=
  NeumannSpectrum.mem_rectangleOpen_iff 0 ℓ 0 ℓ x

/-- The open unit square `Q = (0, 1)² ⊆ E2`. -/
abbrev unitSquareOpen : Opens E2 := squareOpen 1

/-- Convexity of the open unit square `(0, 1)²`. -/
theorem convex_unitSquareOpen : Convex ℝ (unitSquareOpen : Set E2) := by
  rw [squareOpen_def]; intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
      by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩

/-- Boundedness of the open unit square `(0, 1)²`. -/
theorem isBounded_unitSquareOpen : IsBounded (unitSquareOpen : Set E2) := by
  rw [isBounded_iff_forall_norm_le, squareOpen_def]; refine ⟨2, fun x hx ↦ ?_⟩
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- The open equilateral triangle with vertices `(0, 0)`, `(ℓ, 0)`, and `(ℓ / 2, ℓ √3 / 2)`. -/
def equilateralTriangleOpen (ℓ : ℝ) : Opens E2 := NeumannSpectrum.equilateralTriangleOpen ℓ
/-- Coercion of `equilateralTriangleOpen ℓ` to a subset of `E2`. -/
theorem equilateralTriangleOpen_def (ℓ : ℝ) :
    (equilateralTriangleOpen ℓ : Set E2) =
      { x : E2 | 0 < x 1 ∧ x 1 < Real.sqrt 3 * x 0 ∧ x 1 < Real.sqrt 3 * (ℓ - x 0) } := by
  ext x; exact NeumannSpectrum.mem_equilateralTriangleOpen_iff ℓ x
@[simp] theorem mem_equilateralTriangleOpen_iff (ℓ : ℝ) (x : E2) :
    x ∈ equilateralTriangleOpen ℓ ↔
      0 < x 1 ∧ x 1 < Real.sqrt 3 * x 0 ∧ x 1 < Real.sqrt 3 * (ℓ - x 0) :=
  NeumannSpectrum.mem_equilateralTriangleOpen_iff ℓ x

/-- `IsPlanarSquare Ω` holds if `Ω` is congruent via an affine isometry of `E2` to `(0, ℓ)²`
for some `ℓ > 0`. -/
def IsPlanarSquare (Ω : Opens E2) : Prop := NeumannSpectrum.IsPlanarSquare Ω
/-- Definitional unfolding of `IsPlanarSquare`. -/
theorem isPlanarSquare_def (Ω : Opens E2) :
    IsPlanarSquare Ω = (∃ (ℓ : ℝ) (e : E2 ≃ᵃⁱ[ℝ] E2),
      0 < ℓ ∧ TauCeti.PDE.mapOpen e (NeumannSpectrum.rectangleOpen 0 ℓ 0 ℓ) = Ω) := by exact rfl
@[simp] theorem isPlanarSquare_iff (Ω : Opens E2) :
    IsPlanarSquare Ω ↔ ∃ (ℓ : ℝ) (e : E2 ≃ᵃⁱ[ℝ] E2),
      0 < ℓ ∧ TauCeti.PDE.mapOpen e (NeumannSpectrum.rectangleOpen 0 ℓ 0 ℓ) = Ω := by
  exact Iff.rfl

/-- `IsPlanarEquilateralTriangle Ω` holds if `Ω` is congruent via an affine isometry of `E2`
to `equilateralTriangleOpen ℓ` for some `ℓ > 0`. -/
def IsPlanarEquilateralTriangle (Ω : Opens E2) : Prop :=
  NeumannSpectrum.IsPlanarEquilateralTriangle Ω
/-- Definitional unfolding of `IsPlanarEquilateralTriangle`. -/
theorem isPlanarEquilateralTriangle_def (Ω : Opens E2) :
    IsPlanarEquilateralTriangle Ω = (∃ (ℓ : ℝ) (e : E2 ≃ᵃⁱ[ℝ] E2),
      0 < ℓ ∧ TauCeti.PDE.mapOpen e (NeumannSpectrum.equilateralTriangleOpen ℓ) = Ω) := by
  exact rfl
@[simp] theorem isPlanarEquilateralTriangle_iff (Ω : Opens E2) :
    IsPlanarEquilateralTriangle Ω ↔ ∃ (ℓ : ℝ) (e : E2 ≃ᵃⁱ[ℝ] E2),
      0 < ℓ ∧ TauCeti.PDE.mapOpen e (NeumannSpectrum.equilateralTriangleOpen ℓ) = Ω := by
  exact Iff.rfl

/-- **Conjecture 1.1** (Laugesen–Siudeja conjecture): for every nonempty bounded open convex set
`Ω ⊆ E2`, `L(Ω)² μ₂(Ω) ≤ 16 π²`, with equality if and only if `Ω` is isometric to a square or an
equilateral triangle. -/
def Conjecture1 : Prop :=
  ∀ (Ω : Opens E2), (Ω : Set E2).Nonempty → IsBounded (Ω : Set E2) → Convex ℝ (Ω : Set E2) →
    planarPerimeter Ω ^ 2 * mu2 Ω ≤ 16 * Real.pi ^ 2 ∧
      (planarPerimeter Ω ^ 2 * mu2 Ω = 16 * Real.pi ^ 2 ↔
        IsPlanarSquare Ω ∨ IsPlanarEquilateralTriangle Ω)
/-- Definitional unfolding of `Conjecture1`. -/
theorem conjecture1_def : Conjecture1 =
    (∀ (Ω : Opens E2), (Ω : Set E2).Nonempty → IsBounded (Ω : Set E2) → Convex ℝ (Ω : Set E2) →
      planarPerimeter Ω ^ 2 * mu2 Ω ≤ 16 * Real.pi ^ 2 ∧
        (planarPerimeter Ω ^ 2 * mu2 Ω = 16 * Real.pi ^ 2 ↔
          IsPlanarSquare Ω ∨ IsPlanarEquilateralTriangle Ω)) := by exact rfl
@[simp] theorem conjecture1_iff : Conjecture1 ↔
    ∀ (Ω : Opens E2), (Ω : Set E2).Nonempty → IsBounded (Ω : Set E2) → Convex ℝ (Ω : Set E2) →
      planarPerimeter Ω ^ 2 * mu2 Ω ≤ 16 * Real.pi ^ 2 ∧
        (planarPerimeter Ω ^ 2 * mu2 Ω = 16 * Real.pi ^ 2 ↔
          IsPlanarSquare Ω ∨ IsPlanarEquilateralTriangle Ω) := by exact Iff.rfl

/-- Equivalence between `Conjecture1` and `NeumannSpectrum.LaugesenSiudejaConjecture`. -/
theorem conjecture1_iff_laugesenSiudejaConjecture :
    Conjecture1 ↔ NeumannSpectrum.LaugesenSiudejaConjecture :=
  Iff.rfl

/-- Every planar square attains the conjectured extremal value `L(Ω)² μ₂(Ω) = 16 π²`. -/
theorem planarPerimeter_sq_mul_mu2_of_isPlanarSquare {Ω : Opens E2} (hsq : IsPlanarSquare Ω) :
    planarPerimeter Ω ^ 2 * mu2 Ω = 16 * Real.pi ^ 2 :=
  NeumannSpectrum.planarPerimeter_sq_mul_neumannEigenvalue_one_of_isPlanarSquare hsq

end PlanarQuantities

/-! ### Section 2: Arc-Length Helpers for `C¹` Planar Curves -/

section CurveLengthHelper

/-- The 1-dimensional Euclidean Hausdorff measure of a `C¹` injective curve `γ : [0, ℓ] → E2`
equals `ENNReal.ofReal (∫ t in (0 : ℝ)..ℓ, ‖deriv γ t‖)`. -/
theorem euclideanHausdorffMeasure_image_Icc_eq {ℓ : ℝ} (hℓ : 0 < ℓ) {γ : ℝ → E2}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 ℓ)) (hinj : InjOn γ (Ioo 0 ℓ)) :
    Measure.euclideanHausdorffMeasure 1 (γ '' Icc 0 ℓ) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..ℓ, ‖deriv γ t‖) := by
  have hvar : Measure.euclideanHausdorffMeasure 1 (γ '' Icc 0 ℓ) = eVariationOn γ (Icc 0 ℓ) :=
    (hγ.continuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image hinj).symm
  have hdiff : ∀ t ∈ Ioo (min (0 : ℝ) ℓ) (max (0 : ℝ) ℓ) \ ({0, ℓ} : Set ℝ),
      HasDerivAt γ (deriv γ t) t := fun t ht ↦ by
    rw [min_eq_left hℓ.le, max_eq_right hℓ.le] at ht
    exact ((hγ.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1.1 ht.1.2)).hasDerivAt
  have hint_within : IntervalIntegrable (derivWithin γ (Icc 0 ℓ)) volume 0 ℓ :=
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl).intervalIntegrable_of_Icc hℓ.le
  have hae_deriv : ∀ᵐ t ∂volume.restrict (uIoc 0 ℓ), derivWithin γ (Icc 0 ℓ) t = deriv γ t := by
    rw [uIoc_of_le hℓ.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne ℓ)] with
      t ht htl
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htl))
  have hAC : AbsolutelyContinuousOnInterval γ 0 ℓ :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by simpa [uIcc_of_le hℓ.le] using hγ.continuousOn) ((toFinite ({0, ℓ} : Set ℝ)).countable)
      hdiff (hint_within.congr_ae hae_deriv)
  have hfin : eVariationOn γ (Icc 0 ℓ) ≠ ⊤ := by
    have hb := hAC.boundedVariationOn'; rw [uIcc_of_le hℓ.le, BoundedVariationOn] at hb; exact hb
  have hint_eq := hAC.integral_norm_deriv_eq_eVariationOn_toReal hℓ.le
  rw [uIcc_of_le hℓ.le] at hint_eq; rw [hvar, hint_eq, ENNReal.ofReal_toReal hfin]

/-- Additivity of 1-dimensional Euclidean Hausdorff measure over four curve segments whose pairs
are disjoint and whose two unions intersect in at most four points. -/
theorem euclideanHausdorffMeasure_union_four {A₁ A₂ B₁ B₂ : Set E2}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    (hA₂ : MeasurableSet A₂) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    {p₁ p₂ p₃ p₄ : E2} (hinter : (A₁ ∪ A₂) ∩ (B₁ ∪ B₂) ⊆ {p₁, p₂, p₃, p₄}) :
    Measure.euclideanHausdorffMeasure 1 ((A₁ ∪ A₂) ∪ (B₁ ∪ B₂)) =
      Measure.euclideanHausdorffMeasure 1 A₁ + Measure.euclideanHausdorffMeasure 1 A₂ +
        (Measure.euclideanHausdorffMeasure 1 B₁ + Measure.euclideanHausdorffMeasure 1 B₂) := by
  have hnull_pt (p : E2) : Measure.euclideanHausdorffMeasure 1 ({p} : Set E2) = 0 := by
    have := Measure.nullSingletonClass_hausdorff E2 zero_lt_one
    rw [Measure.euclideanHausdorffMeasure_one]; exact (toFinite {p}).measure_zero _
  have hnull : Measure.euclideanHausdorffMeasure 1 ((A₁ ∪ A₂) ∩ (B₁ ∪ B₂)) = 0 :=
    measure_mono_null hinter (measure_union_null (hnull_pt _) (measure_union_null (hnull_pt _)
      (measure_union_null (hnull_pt _) (hnull_pt _))))
  have hadd := measure_union_add_inter (μ := Measure.euclideanHausdorffMeasure 1)
    (A₁ ∪ A₂) (hB₁.union hB₂)
  rw [hnull, add_zero] at hadd
  rw [hadd, measure_union hA hA₂, measure_union hB hB₂]

end CurveLengthHelper

/-! ### Section 3: Parallelograms and Geometric / Spectral API -/

section Parallelograms

/-- A planar parallelogram `P = origin + (0, 1) v₁ + (0, 1) v₂ ⊆ E2` spanned by two linearly
independent vectors `v₁, v₂ ∈ E2`. -/
structure Parallelogram where
  /-- Base vertex of the parallelogram in `ℝ²`. -/
  origin : E2
  /-- First spanning edge vector. -/
  v₁ : E2
  /-- Second spanning edge vector. -/
  v₂ : E2
  /-- Non-vanishing determinant ensuring linear independence of `v₁` and `v₂`. -/
  det_ne_zero : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0

/-- First side length `ℓ₁ = ‖v₁‖` of a parallelogram. -/
def Parallelogram.side1 (P : Parallelogram) : ℝ := ‖P.v₁‖
/-- Definitional unfolding of `Parallelogram.side1`. -/
theorem Parallelogram.side1_def (P : Parallelogram) : P.side1 = ‖P.v₁‖ := by exact rfl
@[simp] theorem Parallelogram.side1_apply (P : Parallelogram) : P.side1 = ‖P.v₁‖ := by exact rfl

/-- Second side length `ℓ₂ = ‖v₂‖` of a parallelogram. -/
def Parallelogram.side2 (P : Parallelogram) : ℝ := ‖P.v₂‖
/-- Definitional unfolding of `Parallelogram.side2`. -/
theorem Parallelogram.side2_def (P : Parallelogram) : P.side2 = ‖P.v₂‖ := by exact rfl
@[simp] theorem Parallelogram.side2_apply (P : Parallelogram) : P.side2 = ‖P.v₂‖ := by exact rfl

/-- Interior angle `φ = InnerProductGeometry.angle v₁ v₂ ∈ [0, π]` between `v₁` and `v₂`. -/
def Parallelogram.angle (P : Parallelogram) : ℝ := InnerProductGeometry.angle P.v₁ P.v₂
/-- Definitional unfolding of `Parallelogram.angle`. -/
theorem Parallelogram.angle_def (P : Parallelogram) :
    P.angle = InnerProductGeometry.angle P.v₁ P.v₂ := by exact rfl
@[simp] theorem Parallelogram.angle_apply (P : Parallelogram) :
    P.angle = InnerProductGeometry.angle P.v₁ P.v₂ := by exact rfl

/-- Area `|P| = |v₁₀ v₂₁ - v₁₁ v₂₀|` of a parallelogram. -/
def Parallelogram.area (P : Parallelogram) : ℝ := |P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0|
/-- Definitional unfolding of `Parallelogram.area`. -/
theorem Parallelogram.area_def (P : Parallelogram) :
    P.area = |P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0| := by exact rfl
@[simp] theorem Parallelogram.area_apply (P : Parallelogram) :
    P.area = |P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0| := by exact rfl

/-- Perimeter `L(P) = 2 (ℓ₁ + ℓ₂)` of a parallelogram. -/
def Parallelogram.perimeter (P : Parallelogram) : ℝ := 2 * (P.side1 + P.side2)
/-- Definitional unfolding of `Parallelogram.perimeter`. -/
theorem Parallelogram.perimeter_def (P : Parallelogram) :
    P.perimeter = 2 * (P.side1 + P.side2) := by exact rfl
@[simp] theorem Parallelogram.perimeter_apply (P : Parallelogram) :
    P.perimeter = 2 * (P.side1 + P.side2) := by exact rfl

/-- Underlying open set `{ origin + s v₁ + t v₂ | 0 < s < 1, 0 < t < 1 } ⊆ E2`. -/
def Parallelogram.set (P : Parallelogram) : Set E2 :=
  { x : E2 | ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ x = P.origin + s • P.v₁ + t • P.v₂ }
/-- Definitional unfolding of `Parallelogram.set`. -/
theorem Parallelogram.set_def (P : Parallelogram) : P.set = { x : E2 | ∃ s t : ℝ,
    0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ x = P.origin + s • P.v₁ + t • P.v₂ } := by exact rfl
@[simp] theorem Parallelogram.mem_set_iff (P : Parallelogram) (x : E2) : x ∈ P.set ↔ ∃ s t : ℝ,
    0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ x = P.origin + s • P.v₁ + t • P.v₂ := by exact Iff.rfl

/-- `P.IsRectangle` holds when `v₁` and `v₂` are orthogonal (`⟪v₁, v₂⟫ = 0`). -/
def Parallelogram.IsRectangle (P : Parallelogram) : Prop := ⟪P.v₁, P.v₂⟫_ℝ = 0
/-- Definitional unfolding of `Parallelogram.IsRectangle`. -/
theorem Parallelogram.isRectangle_def (P : Parallelogram) :
    P.IsRectangle = (⟪P.v₁, P.v₂⟫_ℝ = 0) := by exact rfl
@[simp] theorem Parallelogram.isRectangle_iff (P : Parallelogram) :
    P.IsRectangle ↔ ⟪P.v₁, P.v₂⟫_ℝ = 0 := by exact Iff.rfl

/-- `P.IsRhombus` holds when `P.side1 = P.side2`. -/
def Parallelogram.IsRhombus (P : Parallelogram) : Prop := P.side1 = P.side2
/-- Definitional unfolding of `Parallelogram.IsRhombus`. -/
theorem Parallelogram.isRhombus_def (P : Parallelogram) :
    P.IsRhombus = (P.side1 = P.side2) := by exact rfl
@[simp] theorem Parallelogram.isRhombus_iff (P : Parallelogram) :
    P.IsRhombus ↔ P.side1 = P.side2 := by exact Iff.rfl

/-- `P.IsSquare` holds when `P` is both a rectangle and a rhombus. -/
def Parallelogram.IsSquare (P : Parallelogram) : Prop := P.IsRectangle ∧ P.IsRhombus
/-- Definitional unfolding of `Parallelogram.IsSquare`. -/
theorem Parallelogram.isSquare_def (P : Parallelogram) :
    P.IsSquare = (P.IsRectangle ∧ P.IsRhombus) := by exact rfl
@[simp] theorem Parallelogram.isSquare_iff (P : Parallelogram) :
    P.IsSquare ↔ P.IsRectangle ∧ P.IsRhombus := by exact Iff.rfl

/-- Non-vanishing of the first spanning vector `v₁`. -/
theorem Parallelogram.v₁_ne_zero (P : Parallelogram) : P.v₁ ≠ 0 := fun h0 ↦ by
  apply P.det_ne_zero; simp [h0]
/-- Non-vanishing of the second spanning vector `v₂`. -/
theorem Parallelogram.v₂_ne_zero (P : Parallelogram) : P.v₂ ≠ 0 := fun h0 ↦ by
  apply P.det_ne_zero; simp [h0]
/-- Strict positivity `0 < P.area` of the parallelogram area. -/
theorem Parallelogram.area_pos (P : Parallelogram) : 0 < P.area := by
  rw [Parallelogram.area_apply]; exact abs_pos.mpr P.det_ne_zero
/-- Strict positivity `0 < P.side1` of the first side length. -/
theorem Parallelogram.side1_pos (P : Parallelogram) : 0 < P.side1 := by
  rw [Parallelogram.side1_apply]; exact norm_pos_iff.mpr P.v₁_ne_zero
/-- Strict positivity `0 < P.side2` of the second side length. -/
theorem Parallelogram.side2_pos (P : Parallelogram) : 0 < P.side2 := by
  rw [Parallelogram.side2_apply]; exact norm_pos_iff.mpr P.v₂_ne_zero
/-- Strict positivity `0 < P.perimeter` of the parallelogram perimeter. -/
theorem Parallelogram.perimeter_pos (P : Parallelogram) : 0 < P.perimeter := by
  rw [Parallelogram.perimeter_apply]; linarith [P.side1_pos, P.side2_pos]

/-- Inner product identity `⟪v₁, v₂⟫ = ℓ₁ ℓ₂ cos φ`. -/
theorem Parallelogram.inner_eq_mul_cos_angle (P : Parallelogram) :
    ⟪P.v₁, P.v₂⟫_ℝ = P.side1 * P.side2 * Real.cos P.angle := by
  rw [Parallelogram.angle_apply, Parallelogram.side1_apply, Parallelogram.side2_apply,
    InnerProductGeometry.cos_angle]
  have h1 : ‖P.v₁‖ ≠ 0 := P.side1_pos.ne'; have h2 : ‖P.v₂‖ ≠ 0 := P.side2_pos.ne'; field_simp

/-- Characterization `P.IsRectangle ↔ cos φ = 0` of rectangles by the interior angle. -/
theorem Parallelogram.isRectangle_iff_cos_angle_eq_zero (P : Parallelogram) :
    P.IsRectangle ↔ Real.cos P.angle = 0 := by
  rw [Parallelogram.isRectangle_iff, P.inner_eq_mul_cos_angle, Parallelogram.side1_apply,
    Parallelogram.side2_apply, mul_eq_zero, mul_eq_zero]
  simp [P.v₁_ne_zero, P.v₂_ne_zero]

/-- Area identity `|P| = ℓ₁ ℓ₂ sin φ`. -/
theorem Parallelogram.area_eq_mul_sin_angle (P : Parallelogram) :
    P.area = P.side1 * P.side2 * Real.sin P.angle := by
  have hsin_nn : 0 ≤ Real.sin P.angle :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  refine (sq_eq_sq₀ P.area_pos.le
    (mul_nonneg (mul_nonneg P.side1_pos.le P.side2_pos.le) hsin_nn)).mp ?_
  have hsq_sin : (P.side1 * P.side2 * Real.sin P.angle) ^ 2 =
      P.side1 ^ 2 * P.side2 ^ 2 - (P.side1 * P.side2 * Real.cos P.angle) ^ 2 := by
    calc (P.side1 * P.side2 * Real.sin P.angle) ^ 2
        = P.side1 ^ 2 * P.side2 ^ 2 * (Real.sin P.angle ^ 2 + Real.cos P.angle ^ 2) -
            (P.side1 * P.side2 * Real.cos P.angle) ^ 2 := by ring
      _ = P.side1 ^ 2 * P.side2 ^ 2 - (P.side1 * P.side2 * Real.cos P.angle) ^ 2 := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsq_sin, ← P.inner_eq_mul_cos_angle, Parallelogram.area_apply, Parallelogram.side1_apply,
    Parallelogram.side2_apply, sq_abs]
  have hn1 : ‖P.v₁‖ ^ 2 = P.v₁ 0 ^ 2 + P.v₁ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hn2 : ‖P.v₂‖ ^ 2 = P.v₂ 0 ^ 2 + P.v₂ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hin : ⟪P.v₁, P.v₂⟫_ℝ = P.v₁ 0 * P.v₂ 0 + P.v₁ 1 * P.v₂ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  rw [hn1, hn2, hin]; ring

private def Parallelogram.linEquiv (P : Parallelogram) : E2 ≃ₗ[ℝ] E2 :=
  let D : ℝ := P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0
  { toFun := fun x ↦ x 0 • P.v₁ + x 1 • P.v₂
    invFun := fun y ↦ !₂[D⁻¹ * (P.v₂ 1 * y 0 - P.v₂ 0 * y 1), D⁻¹ * (-P.v₁ 1 * y 0 + P.v₁ 0 * y 1)]
    map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
    map_smul' := fun c x ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    left_inv := fun x ↦ by
      have hD := P.det_ne_zero; ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, D]; field_simp [hD]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, D]; field_simp [hD]; ring
    right_inv := fun y ↦ by
      have hD := P.det_ne_zero; ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, D]; field_simp [hD]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, D]; field_simp [hD]; ring }

private def Parallelogram.homeomorph (P : Parallelogram) : E2 ≃ₜ E2 :=
  (P.linEquiv.toContinuousLinearEquiv.toHomeomorph).trans (Homeomorph.addLeft P.origin)

private theorem Parallelogram.homeomorph_apply (P : Parallelogram) (x : E2) :
    P.homeomorph x = P.origin + (x 0 • P.v₁ + x 1 • P.v₂) := by exact rfl

private theorem Parallelogram.set_eq_image_unitSquare (P : Parallelogram) :
    P.set = P.homeomorph '' (unitSquareOpen : Set E2) := by
  rw [squareOpen_def]; ext z
  simp only [Parallelogram.mem_set_iff, mem_image, mem_ofPred_eq, Parallelogram.homeomorph_apply]
  constructor
  · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    refine ⟨!₂[s, t], ⟨by simpa using hs0, by simpa using hs1, by simpa using ht0,
      by simpa using ht1⟩, ?_⟩; simp [add_assoc]
  · rintro ⟨x, ⟨hx0, hx0', hx1, hx1'⟩, rfl⟩
    exact ⟨x 0, x 1, hx0, hx0', hx1, hx1', by simp [add_assoc]⟩

/-- Openness of `P.set` in `E2`. -/
theorem Parallelogram.isOpen_set (P : Parallelogram) : IsOpen P.set := by
  rw [P.set_eq_image_unitSquare]; exact P.homeomorph.isOpenMap _ unitSquareOpen.isOpen

/-- Convexity of `P.set` as an affine image of the unit square. -/
theorem Parallelogram.convex_set (P : Parallelogram) : Convex ℝ P.set := by
  rw [P.set_eq_image_unitSquare]
  let A : E2 →ᵃ[ℝ] E2 := P.linEquiv.toLinearMap.toAffineMap + AffineMap.const ℝ E2 P.origin
  have hA : (A : E2 → E2) = P.homeomorph := by
    ext x i; change (P.linEquiv x + P.origin).ofLp i = (P.origin + P.linEquiv x).ofLp i
    rw [add_comm]
  rw [← hA]; exact convex_unitSquareOpen.affine_image A

/-- Non-emptiness of `P.set`. -/
theorem Parallelogram.nonempty_set (P : Parallelogram) : P.set.Nonempty :=
  ⟨P.origin + (1 / 2 : ℝ) • P.v₁ + (1 / 2 : ℝ) • P.v₂,
    1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Boundedness of `P.set`. -/
theorem Parallelogram.isBounded_set (P : Parallelogram) : IsBounded P.set := by
  rw [isBounded_iff_forall_norm_le]; refine ⟨‖P.origin‖ + P.side1 + P.side2, ?_⟩
  rintro x ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
  calc ‖P.origin + s • P.v₁ + t • P.v₂‖
      ≤ ‖P.origin + s • P.v₁‖ + ‖t • P.v₂‖ := norm_add_le _ _
    _ ≤ ‖P.origin‖ + ‖s • P.v₁‖ + ‖t • P.v₂‖ := by linarith [norm_add_le P.origin (s • P.v₁)]
    _ = ‖P.origin‖ + |s| * P.side1 + |t| * P.side2 := by
        simp [norm_smul, Parallelogram.side1_apply, Parallelogram.side2_apply]
    _ ≤ ‖P.origin‖ + 1 * P.side1 + 1 * P.side2 := by
        rw [abs_of_pos hs0, abs_of_pos ht0]; nlinarith [P.side1_pos, P.side2_pos]
    _ = ‖P.origin‖ + P.side1 + P.side2 := by ring

/-- The parallelogram `P` viewed as an open subset `P.toOpens : Opens E2`. -/
def Parallelogram.toOpens (P : Parallelogram) : Opens E2 := ⟨P.set, P.isOpen_set⟩
/-- Definitional unfolding of `Parallelogram.toOpens`. -/
theorem Parallelogram.toOpens_def (P : Parallelogram) : (P.toOpens : Set E2) = P.set := by exact rfl
@[simp] theorem Parallelogram.coe_toOpens (P : Parallelogram) : (P.toOpens : Set E2) = P.set := by
  exact rfl

/-- Rellich–Kondrachov compactness of `W^{1,2}(P) ↪ L²(P)` for every parallelogram `P`. -/
theorem Parallelogram.isCompactOperator_valueL (P : Parallelogram) :
    IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := P.toOpens) (p := 2)) :=
  TauCeti.PDE.isCompactOperator_valueL_of_convex (by omega) P.convex_set P.isBounded_set

/-- The planar area of a parallelogram `P` equals `P.area = |v₁₀ v₂₁ - v₁₁ v₂₀|`. -/
theorem Parallelogram.planarArea_toOpens (P : Parallelogram) :
    planarArea P.toOpens = P.area := by
  rw [planarArea_apply, Parallelogram.coe_toOpens, P.set_eq_image_unitSquare]
  have hhomeo : (P.homeomorph : E2 → E2) =
      (fun y : E2 ↦ P.origin + y) ∘ P.linEquiv.toLinearMap := by ext x; rfl
  rw [hhomeo, Set.image_comp]
  have htrans : volume ((fun y : E2 ↦ P.origin + y) '' (P.linEquiv.toLinearMap ''
      (unitSquareOpen : Set E2))) =
      volume (P.linEquiv.toLinearMap '' (unitSquareOpen : Set E2)) := by simp [add_comm]
  rw [Measure.real, htrans, Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det P.linEquiv.toLinearMap = P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0 := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hlin_app (x : E2) : P.linEquiv x = x 0 • P.v₁ + x 1 • P.v₂ := by
      have h := Parallelogram.homeomorph_apply P x
      dsimp only [Parallelogram.homeomorph] at h
      exact add_left_cancel (a := P.origin) h
    have hb0 : P.linEquiv.toLinearMap (b 0) = P.v₁ := by
      change P.linEquiv (b 0) = P.v₁; simp [b, hlin_app, EuclideanSpace.basisFun_apply]
    have hb1 : P.linEquiv.toLinearMap (b 1) = P.v₂ := by
      change P.linEquiv (b 1) = P.v₂; simp [b, hlin_app, EuclideanSpace.basisFun_apply]
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      b.coe_toBasis, hb0, hb1]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    ring
  have hvolQ : volume (unitSquareOpen : Set E2) = 1 := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 2)
    have hpre : (unitSquareOpen : Set E2) =
        WithLp.ofLp ⁻¹' Set.pi univ (fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) := by
      rw [squareOpen_def]; ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two, mem_Ioo]; tauto
    rw [hpre,
      hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
      volume_pi_pi]; simp
  rw [hdet, hvolQ, mul_one, ENNReal.toReal_ofReal (abs_nonneg _), Parallelogram.area_apply]

/-- The planar perimeter of a parallelogram `P` equals `P.perimeter = 2 (‖v₁‖ + ‖v₂‖)`. -/
theorem Parallelogram.planarPerimeter_toOpens (P : Parallelogram) :
    planarPerimeter P.toOpens = P.perimeter := by
  rw [planarPerimeter_apply, Parallelogram.coe_toOpens, P.set_eq_image_unitSquare,
    ← P.homeomorph.image_frontier]
  let E₁ : Set E2 := { x : E2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0 }
  let E₂ : Set E2 := { x : E2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 1 }
  let E₃ : Set E2 := { x : E2 | x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1 }
  let E₄ : Set E2 := { x : E2 | x 0 = 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 }
  have hfront : frontier (unitSquareOpen : Set E2) = (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
    have hcl : closure (unitSquareOpen : Set E2) =
        { x : E2 | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 } := by
      refine subset_antisymm ?_ ?_
      · have h0 : Continuous fun x : E2 ↦ x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
        have h1 : Continuous fun x : E2 ↦ x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
        have hcl_set : IsClosed { x : E2 | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 } :=
          (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
            ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))
        exact hcl_set.closure_subset_iff.mpr fun x hx ↦ by
          rw [squareOpen_def] at hx; exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
      · intro x hx
        let γ : ℝ → E2 := fun t ↦ (1 - t) • x + t • !₂[(1 / 2 : ℝ), 1 / 2]
        have h0_mem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
        have hsub : γ '' Ioo (0 : ℝ) 1 ⊆ (unitSquareOpen : Set E2) := by
          rintro _ ⟨t, ht, rfl⟩; rw [squareOpen_def]
          simp only [γ, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by nlinarith [hx.1, ht.1, ht.2], by nlinarith [hx.2.1, ht.1, ht.2],
            by nlinarith [hx.2.2.1, ht.1, ht.2], by nlinarith [hx.2.2.2, ht.1, ht.2]⟩
        have hx0 : γ 0 = x := by simp [γ]
        exact hx0 ▸ closure_mono hsub
          (image_closure_subset_closure_image (by fun_prop : Continuous γ) ⟨0, h0_mem, rfl⟩)
    rw [unitSquareOpen.isOpen.frontier_eq, hcl, squareOpen_def]; ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_Icc, E₁, E₂, E₃, E₄]
    constructor
    · rintro ⟨⟨hx0, hx0', hx1, hx1'⟩, hnot⟩
      by_cases h0 : x 0 = 0
      · exact Or.inr (Or.inl ⟨h0, hx1, hx1'⟩)
      · by_cases h0' : x 0 = 1
        · exact Or.inr (Or.inr ⟨h0', hx1, hx1'⟩)
        · by_cases h1 : x 1 = 0
          · exact Or.inl (Or.inl ⟨⟨hx0, hx0'⟩, h1⟩)
          · by_cases h1' : x 1 = 1
            · exact Or.inl (Or.inr ⟨⟨hx0, hx0'⟩, h1'⟩)
            · exact (hnot ⟨lt_of_le_of_ne hx0 (Ne.symm h0), lt_of_le_of_ne hx0' h0',
                lt_of_le_of_ne hx1 (Ne.symm h1), lt_of_le_of_ne hx1' h1'⟩).elim
    · rintro ((⟨⟨hx0, hx0'⟩, h1⟩ | ⟨⟨hx0, hx0'⟩, h1⟩) | (⟨h0, hx1, hx1'⟩ | ⟨h0, hx1, hx1'⟩))
      · exact ⟨⟨hx0, hx0', by linarith, by linarith⟩, fun h ↦ by linarith [h.2.2.1]⟩
      · exact ⟨⟨hx0, hx0', by linarith, by linarith⟩, fun h ↦ by linarith [h.2.2.2]⟩
      · exact ⟨⟨by linarith, by linarith, hx1, hx1'⟩, fun h ↦ by linarith [h.1]⟩
      · exact ⟨⟨by linarith, by linarith, hx1, hx1'⟩, fun h ↦ by linarith [h.2.1]⟩
  rw [hfront, image_union, image_union, image_union]
  have hseg (p v : E2) (hv : v ≠ 0) :
      Measure.euclideanHausdorffMeasure 1 ((fun t : ℝ ↦ p + t • v) '' Icc 0 1) =
        ENNReal.ofReal ‖v‖ := by
    let γ : ℝ → E2 := fun t ↦ p + t • v
    have hinj : InjOn γ (Ioo 0 1) := fun s _ t _ hst ↦ by
      have hsub : (s - t) • v = 0 := by rw [sub_smul, add_left_cancel hst, sub_self]
      exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp fun hv0 ↦ (hv hv0).elim
    have hder : ∀ t : ℝ, deriv γ t = v := fun t ↦ by
      have hd : HasDerivAt γ ((1 : ℝ) • v) t := ((hasDerivAt_id t).smul_const v).const_add p
      simpa using hd.deriv
    rw [euclideanHausdorffMeasure_image_Icc_eq zero_lt_one (by fun_prop) hinj]; simp [hder]
  have himg_h (y₀ : ℝ) : P.homeomorph '' { x : E2 | x 0 ∈ Icc 0 1 ∧ x 1 = y₀ } =
      (fun t : ℝ ↦ (P.origin + y₀ • P.v₂) + t • P.v₁) '' Icc 0 1 := by
    ext z; simp only [mem_image, mem_ofPred_eq, Parallelogram.homeomorph_apply]
    exact ⟨by rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨x 0, hx0, by simp [hx1]; abel⟩,
      by rintro ⟨t, ht, rfl⟩; exact ⟨!₂[t, y₀], ⟨by simpa using ht, rfl⟩, by simp; abel⟩⟩
  have himg_v (x₀ : ℝ) : P.homeomorph '' { x : E2 | x 0 = x₀ ∧ x 1 ∈ Icc 0 1 } =
      (fun t : ℝ ↦ (P.origin + x₀ • P.v₁) + t • P.v₂) '' Icc 0 1 := by
    ext z; simp only [mem_image, mem_ofPred_eq, Parallelogram.homeomorph_apply]
    exact ⟨by rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨x 1, hx1, by simp [hx0]; abel⟩,
      by rintro ⟨t, ht, rfl⟩; exact ⟨!₂[x₀, t], ⟨rfl, by simpa using ht⟩, by simp; abel⟩⟩
  have hmeas_seg (p v : E2) : MeasurableSet ((fun t : ℝ ↦ p + t • v) '' Icc 0 1) :=
    (isCompact_Icc.image (by fun_prop)).measurableSet
  have h1234 := euclideanHausdorffMeasure_union_four
    (Set.disjoint_image_of_injective P.homeomorph.injective
      (Set.disjoint_left.mpr fun x (h1 : x ∈ E₁) (h2 : x ∈ E₂) ↦ by
        change x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0 at h1
        change x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 1 at h2
        linarith [h1.2, h2.2]))
    (Set.disjoint_image_of_injective P.homeomorph.injective
      (Set.disjoint_left.mpr fun x (h1 : x ∈ E₃) (h2 : x ∈ E₄) ↦ by
        change x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1 at h1
        change x 0 = 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 at h2
        linarith [h1.1, h2.1]))
    (himg_h 1 ▸ hmeas_seg _ _) (himg_v 0 ▸ hmeas_seg _ _) (himg_v 1 ▸ hmeas_seg _ _)
    (p₁ := P.homeomorph !₂[0, 0]) (p₂ := P.homeomorph !₂[1, 0])
    (p₃ := P.homeomorph !₂[0, 1]) (p₄ := P.homeomorph !₂[1, 1]) (by
      rw [← Set.image_union, ← Set.image_union, ← Set.image_inter P.homeomorph.injective,
        ← Set.image_singleton, ← Set.image_insert_eq, ← Set.image_insert_eq, ← Set.image_insert_eq]
      refine image_mono fun x ⟨h12x, h34x⟩ ↦ ?_
      have h12' : (x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0) ∨ (x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 1) := h12x
      have h34' : (x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1) ∨ (x 0 = 1 ∧ x 1 ∈ Icc (0 : ℝ) 1) := h34x
      rcases h34' with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rcases h12' with ⟨_, h1⟩ | ⟨_, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1])
  rw [h1234, himg_h 0, himg_h 1, himg_v 0, himg_v 1,
    hseg _ P.v₁ P.v₁_ne_zero, hseg _ P.v₁ P.v₁_ne_zero,
    hseg _ P.v₂ P.v₂_ne_zero, hseg _ P.v₂ P.v₂_ne_zero,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity), Parallelogram.perimeter_apply,
    Parallelogram.side1_apply, Parallelogram.side2_apply]
  ring

private theorem Parallelogram.exists_mapOpen_rectangleOpen {P : Parallelogram}
    (hrect : P.IsRectangle) :
    ∃ e : E2 ≃ᵃⁱ[ℝ] E2,
      TauCeti.PDE.mapOpen e (NeumannSpectrum.rectangleOpen 0 P.side1 0 P.side2) = P.toOpens := by
  rw [Parallelogram.isRectangle_iff] at hrect
  let ℓ₁ : ℝ := P.side1; let ℓ₂ : ℝ := P.side2
  have hℓ₁ : 0 < ℓ₁ := P.side1_pos; have hℓ₂ : 0 < ℓ₂ := P.side2_pos
  let u₁ : E2 := ℓ₁⁻¹ • P.v₁; let u₂ : E2 := ℓ₂⁻¹ • P.v₂
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ₁.le)]
    change ℓ₁⁻¹ * P.side1 = 1; exact inv_mul_cancel₀ hℓ₁.ne'
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ₂.le)]
    change ℓ₂⁻¹ * P.side2 = 1; exact inv_mul_cancel₀ hℓ₂.ne'
  have hu_orth : ⟪u₁, u₂⟫_ℝ = 0 := by simp [u₁, u₂, inner_smul_left, inner_smul_right, hrect]
  have hu_orth' : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_orth
  let f : E2 →ₗ[ℝ] E2 :=
    { toFun := fun x ↦ x 0 • u₁ + x 1 • u₂
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hf_norm : ∀ x : E2, ‖f x‖ = ‖x‖ := by
    intro x; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq (f x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ⟪x 0 • u₁ + x 1 • u₂, x 0 • u₁ + x 1 • u₂⟫_ℝ = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    rw [hu_orth, hu_orth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu₁_norm, hu₂_norm]
    simp only [one_pow, mul_one, mul_zero, zero_add, Real.norm_eq_abs, sq_abs]
    ring
  let e : E2 ≃ᵃⁱ[ℝ] E2 :=
    ((f.isometryOfInner fun x y ↦ by
      have hsq1 : ‖f (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 := by rw [hf_norm]
      rw [map_add, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
        inner_add_right, inner_add_right, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (f x) (f y), real_inner_comm x y, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hf_norm x, hf_norm y] at hsq1
      linarith).toLinearIsometryEquiv rfl).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ E2 P.origin)
  refine ⟨e, ?_⟩; ext z
  rw [TauCeti.PDE.coe_mapOpen, Parallelogram.coe_toOpens, NeumannSpectrum.coe_rectangleOpen]
  simp only [Parallelogram.mem_set_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx0, hx0', hx1, hx1'⟩, rfl⟩
    refine ⟨ℓ₁⁻¹ * x 0, ℓ₂⁻¹ * x 1, mul_pos (inv_pos.mpr hℓ₁) hx0,
      by rw [inv_mul_lt_iff₀ hℓ₁, mul_one]; exact hx0',
      mul_pos (inv_pos.mpr hℓ₂) hx1,
      by rw [inv_mul_lt_iff₀ hℓ₂, mul_one]; exact hx1', ?_⟩
    change P.origin + (x 0 • u₁ + x 1 • u₂) =
      P.origin + (ℓ₁⁻¹ * x 0) • P.v₁ + (ℓ₂⁻¹ * x 1) • P.v₂
    have hxu1 : x 0 • u₁ = (ℓ₁⁻¹ * x 0) • P.v₁ := by simp [u₁, mul_comm ℓ₁⁻¹ (x 0), mul_smul]
    have hxu2 : x 1 • u₂ = (ℓ₂⁻¹ * x 1) • P.v₂ := by simp [u₂, mul_comm ℓ₂⁻¹ (x 1), mul_smul]
    rw [hxu1, hxu2, add_assoc]
  · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    refine ⟨!₂[ℓ₁ * s, ℓ₂ * t], ⟨mul_pos hℓ₁ hs0, ?_, mul_pos hℓ₂ ht0, ?_⟩, ?_⟩
    · dsimp only [ℓ₁]; simp only [Matrix.cons_val_zero]; nlinarith
    · dsimp only [ℓ₂]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith
    · change P.origin + ((ℓ₁ * s) • u₁ + (ℓ₂ * t) • u₂) = P.origin + s • P.v₁ + t • P.v₂
      have hsu : (ℓ₁ * s) • u₁ = s • P.v₁ := by simp [u₁, mul_comm ℓ₁ s, smul_smul, hℓ₁.ne']
      have htu : (ℓ₂ * t) • u₂ = t • P.v₂ := by simp [u₂, mul_comm ℓ₂ t, smul_smul, hℓ₂.ne']
      rw [hsu, htu, add_assoc]

/-- Every square parallelogram `P` satisfies `IsPlanarSquare P.toOpens`. -/
theorem Parallelogram.isPlanarSquare_toOpens_of_isSquare {P : Parallelogram}
    (hsq : P.IsSquare) : IsPlanarSquare P.toOpens := by
  obtain ⟨hrect, hrhomb⟩ := hsq
  obtain ⟨e, he⟩ := P.exists_mapOpen_rectangleOpen hrect
  refine ⟨P.side1, e, P.side1_pos, ?_⟩
  rw [← (Parallelogram.isRhombus_iff P).mp hrhomb] at he
  exact he

private theorem neumannEigenvalue_rectangleOpen_swap (a b : ℝ) (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue (NeumannSpectrum.rectangleOpen 0 a 0 b) k =
      TauCeti.PDE.neumannEigenvalue (NeumannSpectrum.rectangleOpen 0 b 0 a) k := by
  let swap : E2 ≃ₗᵢ[ℝ] E2 :=
    { toFun := fun x ↦ !₂[x 1, x 0]
      invFun := fun x ↦ !₂[x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun x ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
          add_comm]
        rfl }
  have hrect : NeumannSpectrum.rectangleOpen 0 a 0 b =
      TauCeti.PDE.mapOpen swap.toAffineIsometryEquiv (NeumannSpectrum.rectangleOpen 0 b 0 a) := by
    ext z
    simp only [TauCeti.PDE.coe_mapOpen, NeumannSpectrum.mem_rectangleOpen_iff, mem_image,
      SetLike.mem_coe, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    constructor
    · rintro ⟨hz0, hz0', hz1, hz1'⟩
      refine ⟨!₂[z 1, z 0], ⟨hz1, hz1', hz0, hz0'⟩, ?_⟩
      apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
    · rintro ⟨y, ⟨hy0, hy0', hy1, hy1'⟩, rfl⟩
      exact ⟨hy1, hy1', hy0, hy0'⟩
  rw [hrect, TauCeti.PDE.neumannEigenvalue_mapOpen]

/-- Second variational Neumann eigenvalue `μ₂(P) = π² / (max ℓ₁ ℓ₂)²` of a rectangle `P`. -/
theorem Parallelogram.mu2_toOpens_of_isRectangle {P : Parallelogram} (hrect : P.IsRectangle) :
    mu2 P.toOpens = Real.pi ^ 2 / (max P.side1 P.side2) ^ 2 := by
  obtain ⟨e, he⟩ := P.exists_mapOpen_rectangleOpen hrect
  rw [mu2_apply, ← he, TauCeti.PDE.neumannEigenvalue_mapOpen]
  rcases le_total P.side1 P.side2 with hle | hle
  · rw [max_eq_right hle,
      NeumannSpectrum.neumannEigenvalue_rectangleOpen_one P.side1_pos P.side2_pos (by linarith),
      sub_zero]
  · rw [max_eq_left hle, neumannEigenvalue_rectangleOpen_swap,
      NeumannSpectrum.neumannEigenvalue_rectangleOpen_one P.side2_pos P.side1_pos (by linarith),
      sub_zero]

/-- Third variational Neumann eigenvalue
`μ₃(P) = min (π² / (min ℓ₁ ℓ₂)²) (4 π² / (max ℓ₁ ℓ₂)²)` of a rectangle `P`. -/
theorem Parallelogram.mu3_toOpens_of_isRectangle {P : Parallelogram} (hrect : P.IsRectangle) :
    mu3 P.toOpens =
      min (Real.pi ^ 2 / (min P.side1 P.side2) ^ 2)
        (4 * Real.pi ^ 2 / (max P.side1 P.side2) ^ 2) := by
  obtain ⟨e, he⟩ := P.exists_mapOpen_rectangleOpen hrect
  rw [mu3_apply, ← he, TauCeti.PDE.neumannEigenvalue_mapOpen]
  rcases le_total P.side1 P.side2 with hle | hle
  · rw [min_eq_left hle, max_eq_right hle,
      NeumannSpectrum.neumannEigenvalue_rectangleOpen_two P.side1_pos P.side2_pos (by linarith),
      sub_zero, sub_zero]
  · rw [min_eq_right hle, max_eq_left hle, neumannEigenvalue_rectangleOpen_swap,
      NeumannSpectrum.neumannEigenvalue_rectangleOpen_two P.side2_pos P.side1_pos (by linarith),
      sub_zero, sub_zero]

/-- Second variational Neumann eigenvalue `μ₂(P) = π² / ℓ₁²` of a square `P`. -/
theorem Parallelogram.mu2_toOpens_of_isSquare {P : Parallelogram} (hsq : P.IsSquare) :
    mu2 P.toOpens = Real.pi ^ 2 / P.side1 ^ 2 := by
  rw [P.mu2_toOpens_of_isRectangle hsq.1, (Parallelogram.isRhombus_iff P).mp hsq.2, max_self]

/-- Third variational Neumann eigenvalue `μ₃(P) = π² / ℓ₁²` of a square `P`. -/
theorem Parallelogram.mu3_toOpens_of_isSquare {P : Parallelogram} (hsq : P.IsSquare) :
    mu3 P.toOpens = Real.pi ^ 2 / P.side1 ^ 2 := by
  simp only [P.mu3_toOpens_of_isRectangle hsq.1, (Parallelogram.isRhombus_iff P).mp hsq.2,
    min_self, max_self]
  have hpos : 0 < Real.pi ^ 2 / P.side2 ^ 2 :=
    div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos P.side2_pos)
  exact min_eq_left (by
    calc Real.pi ^ 2 / P.side2 ^ 2 ≤ 4 * (Real.pi ^ 2 / P.side2 ^ 2) := by linarith
      _ = 4 * Real.pi ^ 2 / P.side2 ^ 2 := by ring)

end Parallelograms

end Papers.arxiv_2305_11799
