module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v2, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Papers.arxiv_2301_12543.CatSuspension
public import Papers.arxiv_2301_12543.Defs
public import Papers.arxiv_2301_12543.FlowLieDeriv
public import Papers.arxiv_2301_12543.MetricCalculus
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.VectorField.AddCircle
import TauCeti.Geometry.Manifold.VectorField.Related
import TauCeti.Topology.Circle.AddCircle

/-!
# Smooth Manifold Counterexamples to Unconditional Integrability and Involutivity Claims

Smooth Riemannian manifold counterexamples documenting the hypotheses needed for Lemma 4.3,
Propositions 4.4, 4.5, and 6.3 of Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v2`
(`lyapunov.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12543.CauchyCylinder`, `Papers.arxiv_2301_12543.cauchyCylinderMeasure`,
  `Papers.arxiv_2301_12543.cauchyShearField`, `Papers.arxiv_2301_12543.cauchySinScalar`,
  `Papers.arxiv_2301_12543.not_integrable_flowScalarLieDeriv_cauchySinScalar`: smooth connected
  two-dimensional Riemannian cylinder with a probability measure preserved by a complete smooth
  flow and a bounded smooth scalar field whose flow Lie derivative is not integrable (Lemma 4.3).
* `Papers.arxiv_2301_12543.catNonzeroDomain`, `Papers.arxiv_2301_12543.catOscPotential`,
  `Papers.arxiv_2301_12543.catGaugeCounterField`,
  `Papers.arxiv_2301_12543.not_integrable_of_hasFlowLieDerivAt_catGaugeCounterField`: smooth
  covariant Lyapunov field on a full-measure open invariant domain of compact `CatSuspension` with
  nondegenerate Lyapunov exponent `catLyapunovExp > 0` and integrable log-norm whose PDE scalar
  coefficient is not integrable (Propositions 4.4, 4.5, and 6.3).

## Source correspondence

* Section 4, Lemma 4.3 (`\label{lemma:lie}`, lines 682–692 of `arXiv:2301.12543v2`).
* Section 4, Propositions 4.4–4.5 (`\label{prop:1}`, lines 728–819 of
  `arXiv:2301.12543v2`), and Section 6, Proposition 6.3 (`\label{prop:alt:def2}`, lines 1220–1240
  of `arXiv:2301.12543v2`).

## Formalization notes

See `Papers/arxiv_2301_12543/README.md` (`## Formalization Notes`) for the corresponding statements
in `arXiv:2301.12543v2` that omit integrability hypotheses,
`Papers/arxiv_2301_12543/MetricConverseCounterexamples.lean` for the Proposition 6.2 and Proposition
7.1 counterexamples, and `Papers/arxiv_2301_12543/FoliationMeasureCounterexamples.lean` for the
Proposition 7.2–7.3 measure-positivity and linear-independence counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Smooth trigonometric functions and flat Riemannian metric on `UnitAddCircle` -/

/-- Smooth sine function `θ ↦ sin(2π θ)` on `UnitAddCircle`. -/
def unitCircleSin (θ : UnitAddCircle) : ℝ := (AddCircle.toCircle θ : ℂ).im

/-- Definitional formula for `unitCircleSin`. -/
theorem unitCircleSin_def (θ : UnitAddCircle) :
    unitCircleSin θ = (AddCircle.toCircle θ : ℂ).im := by rfl

/-- Evaluation of `unitCircleSin` on a real representative. -/
@[simp, grind =]
theorem unitCircleSin_coe (t : ℝ) :
    unitCircleSin (t : UnitAddCircle) = Real.sin (2 * Real.pi * t) := by
  simp [unitCircleSin, div_one, AddCircle.im_toCircle_coe]

/-- Smooth cosine function `θ ↦ cos(2π θ)` on `UnitAddCircle`. -/
def unitCircleCos (θ : UnitAddCircle) : ℝ := (AddCircle.toCircle θ : ℂ).re

/-- Definitional formula for `unitCircleCos`. -/
theorem unitCircleCos_def (θ : UnitAddCircle) :
    unitCircleCos θ = (AddCircle.toCircle θ : ℂ).re := by rfl

/-- Evaluation of `unitCircleCos` on a real representative. -/
@[simp, grind =]
theorem unitCircleCos_coe (t : ℝ) :
    unitCircleCos (t : UnitAddCircle) = Real.cos (2 * Real.pi * t) := by
  simp [unitCircleCos, div_one, AddCircle.re_toCircle_coe]

@[simp, grind =]
theorem unitCircleSin_zero : unitCircleSin 0 = 0 := by
  simpa using unitCircleSin_coe 0

@[simp, grind =]
theorem unitCircleCos_zero : unitCircleCos 0 = 1 := by
  simpa using unitCircleCos_coe 0

/-- Pythagorean identity on `UnitAddCircle`. -/
theorem unitCircleCos_sq_add_sin_sq (θ : UnitAddCircle) :
    unitCircleCos θ ^ 2 + unitCircleSin θ ^ 2 = 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [unitCircleCos_coe, unitCircleSin_coe]
  exact Real.cos_sq_add_sin_sq (2 * Real.pi * t)

/-- Bound `|unitCircleSin θ| ≤ 1` for all `θ : UnitAddCircle`. -/
theorem abs_unitCircleSin_le_one (θ : UnitAddCircle) : |unitCircleSin θ| ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [unitCircleSin_coe]
  exact Real.abs_sin_le_one _

/-- Bound `|unitCircleCos θ| ≤ 1` for all `θ : UnitAddCircle`. -/
theorem abs_unitCircleCos_le_one (θ : UnitAddCircle) : |unitCircleCos θ| ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [unitCircleCos_coe]
  exact Real.abs_cos_le_one _

/-- Smoothness of `unitCircleSin` on `UnitAddCircle`. -/
theorem contMDiff_unitCircleSin : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ unitCircleSin := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (p := (1 : ℝ)) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl, contMDiff_iff_contDiff]
  have heq : unitCircleSin ∘ ((↑) : ℝ → UnitAddCircle) = fun t : ℝ ↦ Real.sin (2 * Real.pi * t) :=
    funext unitCircleSin_coe
  rw [heq]
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- Smoothness of `unitCircleCos` on `UnitAddCircle`. -/
theorem contMDiff_unitCircleCos : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ unitCircleCos := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (p := (1 : ℝ)) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl, contMDiff_iff_contDiff]
  have heq : unitCircleCos ∘ ((↑) : ℝ → UnitAddCircle) = fun t : ℝ ↦ Real.cos (2 * Real.pi * t) :=
    funext unitCircleCos_coe
  rw [heq]
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private def realTanEquiv {X : Type*} [TopologicalSpace X] [ChartedSpace ℝ X] (x : X) :
    TangentSpace 𝓘(ℝ) x ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.refl ℝ ℝ

private def realLineMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t) :=
  { riemannianMetricVectorSpace ℝ with
    contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le (by simp) }

private lemma realLineMetric_inner (t : ℝ) (u v : TangentSpace 𝓘(ℝ) t) :
    realLineMetric.inner t u v = realTanEquiv t u * realTanEquiv t v := by
  change (realTanEquiv t v) * (realTanEquiv t u) = realTanEquiv t u * realTanEquiv t v
  exact mul_comm _ _

/-- Standard flat smooth Riemannian metric on `UnitAddCircle`. -/
def unitCircleMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun θ : UnitAddCircle ↦ TangentSpace 𝓘(ℝ) θ) :=
  realLineMetric.descend (AddCircle.isLocalDiffeomorph_coe (p := (1 : ℝ)) (∞ + 1))
    QuotientAddGroup.mk_surjective <| by
    intro x x' v w v' w' _ hv hw
    rw [AddCircle.mfderiv_coe, AddCircle.mfderiv_coe] at hv hw
    have hv' : realTanEquiv x v = realTanEquiv x' v' := hv
    have hw' : realTanEquiv x w = realTanEquiv x' w' := hw
    rw [realLineMetric_inner, realLineMetric_inner, hv', hw']

/-- Evaluation of `unitCircleMetric.inner` in the standard coordinate trivialization. -/
theorem unitCircleMetric_inner (θ : UnitAddCircle) (u v : TangentSpace 𝓘(ℝ) θ) :
    unitCircleMetric.inner θ u v =
      (ContinuousLinearEquiv.refl ℝ ℝ : TangentSpace 𝓘(ℝ) θ ≃L[ℝ] ℝ) u *
        (ContinuousLinearEquiv.refl ℝ ℝ : TangentSpace 𝓘(ℝ) θ ≃L[ℝ] ℝ) v := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let u₀ : TangentSpace 𝓘(ℝ) t := u
  let v₀ : TangentSpace 𝓘(ℝ) t := v
  have hu : mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → UnitAddCircle) t u₀ = u := by
    rw [AddCircle.mfderiv_coe]; rfl
  have hv : mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → UnitAddCircle) t v₀ = v := by
    rw [AddCircle.mfderiv_coe]; rfl
  conv_lhs => rw [← hu, ← hv]
  rw [unitCircleMetric, ContMDiffRiemannianMetric.descend_inner_mfderiv, realLineMetric_inner]
  rfl

/-! ### 1. Counterexample to Lemma 4.3 on the Cauchy cylinder -/

/-- Smooth boundaryless model with corners `𝓘(ℝ).prod 𝓘(ℝ)` for `ℝ × UnitAddCircle`. -/
abbrev CylinderModel : ModelWithCorners ℝ (ℝ × ℝ) (ModelProd ℝ ℝ) := 𝓘(ℝ).prod 𝓘(ℝ)

/-- Standard flat product Riemannian metric on `ℝ × UnitAddCircle`. -/
def cauchyCylinderMetric :
    ContMDiffRiemannianMetric CylinderModel ∞ (ℝ × ℝ)
      (fun p : ℝ × UnitAddCircle ↦ TangentSpace CylinderModel p) :=
  realLineMetric.prodTangentSpace unitCircleMetric

/-- Smooth connected two-dimensional Riemannian cylinder `ℝ × UnitAddCircle`. -/
abbrev CauchyCylinder : Type := TauCeti.WithMetric cauchyCylinderMetric

/-- Connectedness of `CauchyCylinder`. -/
theorem cauchyCylinder_connectedSpace : ConnectedSpace CauchyCylinder :=
  (TauCeti.WithMetric.homeomorph cauchyCylinderMetric).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph cauchyCylinderMetric).symm.continuous

/-- Scoped connectedness instance on `CauchyCylinder`. -/
scoped instance instConnectedSpaceCauchyCylinder : ConnectedSpace CauchyCylinder :=
  cauchyCylinder_connectedSpace

/-- Hausdorff property of `CauchyCylinder`. -/
theorem cauchyCylinder_t2Space : T2Space CauchyCylinder :=
  (TauCeti.WithMetric.homeomorph cauchyCylinderMetric).symm.t2Space

/-- Scoped Hausdorff instance on `CauchyCylinder`. -/
scoped instance instT2SpaceCauchyCylinder : T2Space CauchyCylinder := cauchyCylinder_t2Space

/-- Cauchy probability density `(π * (1 + r ^ 2))⁻¹` on `ℝ`. -/
def cauchyDensity (r : ℝ) : ENNReal :=
  ENNReal.ofReal ((Real.pi * (1 + r ^ 2))⁻¹)

/-- Definitional formula for `cauchyDensity`. -/
theorem cauchyDensity_def (r : ℝ) :
    cauchyDensity r = ENNReal.ofReal ((Real.pi * (1 + r ^ 2))⁻¹) := by rfl

private lemma cauchyDensity_pos (r : ℝ) : 0 < (Real.pi * (1 + r ^ 2))⁻¹ :=
  inv_pos.mpr (mul_pos Real.pi_pos (by positivity))

private lemma measurable_cauchyDensity : Measurable cauchyDensity := by
  unfold cauchyDensity
  fun_prop

/-- Cauchy probability measure on `ℝ` with density `(π * (1 + r ^ 2))⁻¹`. -/
def cauchyRealMeasure : Measure ℝ := volume.withDensity cauchyDensity

/-- Definitional formula for `cauchyRealMeasure`. -/
theorem cauchyRealMeasure_def : cauchyRealMeasure = volume.withDensity cauchyDensity := by rfl

/-- `cauchyRealMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_cauchyRealMeasure : IsProbabilityMeasure cauchyRealMeasure := by
  refine ⟨?_⟩
  rw [cauchyRealMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_inv : Integrable (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) volume := by
    by_contra h
    have h0 := integral_univ_inv_one_add_sq
    rw [integral_undef h] at h0
    exact Real.pi_ne_zero h0.symm
  have hint : Integrable (fun r : ℝ ↦ (Real.pi * (1 + r ^ 2))⁻¹) volume :=
    (hint_inv.const_mul Real.pi⁻¹).congr (Eventually.of_forall fun r ↦ by dsimp; rw [mul_inv])
  have hlin := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun r ↦ (cauchyDensity_pos r).le)
  change (∫⁻ r : ℝ, ENNReal.ofReal ((Real.pi * (1 + r ^ 2))⁻¹)) = 1
  rw [← hlin, show (fun r : ℝ ↦ (Real.pi * (1 + r ^ 2))⁻¹) =
      fun r : ℝ ↦ Real.pi⁻¹ * (1 + r ^ 2)⁻¹ from funext fun _ ↦ mul_inv _ _,
    integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero,
    ENNReal.ofReal_one]

/-- Scoped probability-measure instance for `cauchyRealMeasure`. -/
scoped instance instIsProbabilityMeasureCauchyRealMeasure :
    IsProbabilityMeasure cauchyRealMeasure := isProbabilityMeasure_cauchyRealMeasure

/-- Positivity of `cauchyRealMeasure` on nonempty open subsets of `ℝ`. -/
theorem isOpenPosMeasure_cauchyRealMeasure : cauchyRealMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [cauchyRealMeasure_def, withDensity_apply _ hU.measurableSet]
  intro hzero
  have hae : ∀ᵐ r ∂volume.restrict U, cauchyDensity r = 0 :=
    (lintegral_eq_zero_iff measurable_cauchyDensity).mp hzero
  have hvol0 : volume.restrict U {r : ℝ | cauchyDensity r ≠ 0} = 0 := ae_iff.mp hae
  have hall : {r : ℝ | cauchyDensity r ≠ 0} = univ :=
    eq_univ_iff_forall.mpr fun r ↦ (ENNReal.ofReal_pos.mpr (cauchyDensity_pos r)).ne'
  rw [hall, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hvol0
  exact hU.measure_ne_zero volume hne hvol0

/-- Product probability measure `cauchyRealMeasure × haarAddCircle` on `ℝ × UnitAddCircle`. -/
def cauchyBaseMeasure : Measure (ℝ × UnitAddCircle) :=
  cauchyRealMeasure.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))

private instance : IsProbabilityMeasure cauchyBaseMeasure := by
  unfold cauchyBaseMeasure
  infer_instance

/-- Smooth positive probability measure on `CauchyCylinder`. -/
def cauchyCylinderMeasure : Measure CauchyCylinder :=
  Measure.map (TauCeti.WithMetric.toWithMetric cauchyCylinderMetric) cauchyBaseMeasure

/-- Definitional formula for `cauchyCylinderMeasure`. -/
theorem cauchyCylinderMeasure_def :
    cauchyCylinderMeasure =
      Measure.map (TauCeti.WithMetric.toWithMetric cauchyCylinderMetric) cauchyBaseMeasure := by
  rfl

/-- `cauchyCylinderMeasure` is a probability measure on `CauchyCylinder`. -/
theorem isProbabilityMeasure_cauchyCylinderMeasure :
    IsProbabilityMeasure cauchyCylinderMeasure :=
  ⟨by rw [cauchyCylinderMeasure_def, Measure.map_apply
        (TauCeti.WithMetric.continuous_toWithMetric (g := cauchyCylinderMetric)).measurable
        MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Scoped probability-measure instance for `cauchyCylinderMeasure`. -/
scoped instance instIsProbabilityMeasureCauchyCylinderMeasure :
    IsProbabilityMeasure cauchyCylinderMeasure := isProbabilityMeasure_cauchyCylinderMeasure

/-- Positivity of `cauchyCylinderMeasure` on nonempty open subsets of `CauchyCylinder`. -/
theorem isOpenPosMeasure_cauchyCylinderMeasure : cauchyCylinderMeasure.IsOpenPosMeasure := by
  have : cauchyRealMeasure.IsOpenPosMeasure := isOpenPosMeasure_cauchyRealMeasure
  have : cauchyBaseMeasure.IsOpenPosMeasure := by unfold cauchyBaseMeasure; infer_instance
  refine ⟨fun U hU ⟨z, hz⟩ ↦ ?_⟩
  rw [cauchyCylinderMeasure_def, Measure.map_apply
    (TauCeti.WithMetric.continuous_toWithMetric (g := cauchyCylinderMetric)).measurable
    hU.measurableSet]
  exact (hU.preimage (TauCeti.WithMetric.continuous_toWithMetric
    (g := cauchyCylinderMetric))).measure_ne_zero cauchyBaseMeasure
    ⟨z.ofWithMetric, by simpa [TauCeti.WithMetric.toWithMetric_ofWithMetric] using hz⟩

private def cauchyShearBaseField (p : ℝ × UnitAddCircle) : TangentSpace CylinderModel p :=
  (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0, p.1 ^ 2 • AddCircle.timeVectorField 1 p.2)

private lemma contMDiff_cauchyShearBaseField :
    ContMDiff CylinderModel CylinderModel.tangent ∞ (T% cauchyShearBaseField) := by
  let proj : ℝ × ℝ → ℝ × UnitAddCircle := Prod.map (id : ℝ → ℝ) ((↑) : ℝ → UnitAddCircle)
  have hcov : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) CylinderModel ∞ proj := by
    dsimp [proj]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      (AddCircle.isLocalDiffeomorph_coe (p := (1 : ℝ)) ∞)
  let V : (w : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) w :=
    fun w ↦ (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm (0, w.1 ^ 2)
  have hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent ∞ (T% V) :=
    (contMDiff_vectorSpace_iff_contDiff (V := V)).2
      (contDiff_const.prodMk (contDiff_fst.pow 2))
  intro p₀
  obtain ⟨w₀, rfl⟩ : ∃ w₀, proj w₀ = p₀ :=
    (surjective_id.prodMap QuotientAddGroup.mk_surjective) p₀
  have hloc := hcov w₀
  set s := hloc.localInverse
  have hcomp : ContMDiffAt CylinderModel CylinderModel.tangent ∞
      (tangentMap 𝓘(ℝ, ℝ × ℝ) CylinderModel proj ∘ (T% V) ∘ s) (proj w₀) :=
    (hcov.contMDiff.contMDiff_tangentMap (by simp)).contMDiffAt.comp _
      ((hV (s _)).comp _ hloc.contMDiffAt_localInverse)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [s.open_source.mem_nhds hloc.localInverse_mem_source] with p hp
  have hps := hloc.localInverse_right_inv hp
  set w := s p
  have hmfd : mfderiv 𝓘(ℝ, ℝ × ℝ) CylinderModel proj w (V w) = cauchyShearBaseField (proj w) := by
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) CylinderModel proj w
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
      dsimp [proj]
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      refine ((hasMFDerivAt_id (I := 𝓘(ℝ)) w.1).prodMap
        (AddCircle.hasMFDerivAt_coe (p := (1 : ℝ)) w.2)).congr_mfderiv ?_
      rw [mfderiv_id, AddCircle.mfderiv_coe]; ext <;> rfl
    apply (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) :
      TangentSpace CylinderModel (proj w) ≃L[ℝ] ℝ × ℝ).injective
    rw [hd.mfderiv]
    dsimp [V, cauchyShearBaseField, proj, Prod.map]
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply, AddCircle.timeVectorField_apply]
    ext
    · rfl
    · change w.1 ^ 2 = w.1 ^ 2 * 1
      ring
  change TotalSpace.mk' _ p (cauchyShearBaseField p) =
    TotalSpace.mk' _ (proj w) (mfderiv 𝓘(ℝ, ℝ × ℝ) CylinderModel proj w (V w))
  rw [hmfd]
  exact congrArg (fun q ↦ (⟨q, cauchyShearBaseField q⟩ :
    TangentBundle CylinderModel (ℝ × UnitAddCircle))) hps.symm

/-- Smooth rotational shear vector field `F(r, θ) = (0, r ^ 2)` on `CauchyCylinder`. -/
def cauchyShearField : (z : CauchyCylinder) → TangentSpace CylinderModel z :=
  withMetricVectorField cauchyCylinderMetric cauchyShearBaseField

/-- Smoothness of `cauchyShearField` on `CauchyCylinder`. -/
theorem contMDiff_cauchyShearField :
    ContMDiff CylinderModel CylinderModel.tangent ∞ (T% cauchyShearField) := by
  let toM := TauCeti.WithMetric.toWithMetric cauchyCylinderMetric
  let ofM : CauchyCylinder → ℝ × UnitAddCircle :=
    TauCeti.WithMetric.ofWithMetric (g := cauchyCylinderMetric)
  have hto : ContMDiff CylinderModel CylinderModel ∞ toM :=
    TauCeti.WithMetric.contMDiff_toWithMetric (g := cauchyCylinderMetric)
  have hof : ContMDiff CylinderModel CylinderModel ∞ ofM :=
    TauCeti.WithMetric.contMDiff_ofWithMetric (g := cauchyCylinderMetric)
  have hcomp : ContMDiff CylinderModel CylinderModel.tangent ∞
      (tangentMap CylinderModel CylinderModel toM ∘ (T% cauchyShearBaseField) ∘ ofM) :=
    (hto.contMDiff_tangentMap (by simp)).comp (contMDiff_cauchyShearBaseField.comp hof)
  exact hcomp.congr fun z ↦ by
    have hz := TauCeti.WithMetric.toWithMetric_ofWithMetric (g := cauchyCylinderMetric) z
    dsimp only [Function.comp_apply, tangentMap, toM, ofM]
    change (⟨z, cauchyShearField z⟩ : TangentBundle CylinderModel CauchyCylinder) =
      ⟨TauCeti.WithMetric.toWithMetric cauchyCylinderMetric z.ofWithMetric,
        mfderiv CylinderModel CylinderModel
          (TauCeti.WithMetric.toWithMetric cauchyCylinderMetric) z.ofWithMetric
          (cauchyShearBaseField z.ofWithMetric)⟩
    conv_lhs => rw [← hz]
    congr 1
    rw [cauchyShearField, withMetricVectorField_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric]

private def cauchyShearCurve (t : ℝ) (z : CauchyCylinder) : CauchyCylinder :=
  TauCeti.WithMetric.toWithMetric cauchyCylinderMetric
    (z.ofWithMetric.1, z.ofWithMetric.2 + ((z.ofWithMetric.1 ^ 2 * t : ℝ) : UnitAddCircle))

private lemma isMIntegralCurve_cauchyShearCurve (z : CauchyCylinder) :
    IsMIntegralCurve (fun t ↦ cauchyShearCurve t z) cauchyShearField := by
  intro t
  set r := z.ofWithMetric.1
  set θ := z.ofWithMetric.2
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ r) t (0 : TangentSpace 𝓘(ℝ) t →L[ℝ] ℝ) :=
    hasMFDerivAt_const r t
  have hderiv : HasDerivAt (fun s : ℝ ↦ r ^ 2 * s) (r ^ 2) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (r ^ 2)
  have h2 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ θ + ((r ^ 2 * s : ℝ) : UnitAddCircle)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (r ^ 2)) :=
    AddCircle.hasMFDerivAt_add_coe_comp hderiv θ
  have hprod := h1.prodMk h2
  refine ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := cauchyCylinderMetric) _).comp t
    hprod).congr_mfderiv (ContinuousLinearMap.ext fun a ↦ ?_)
  let ez : TangentSpace CylinderModel (cauchyShearCurve t z) ≃L[ℝ] ℝ × ℝ :=
    ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  let eb : TangentSpace CylinderModel (cauchyShearCurve t z).ofWithMetric ≃L[ℝ] ℝ × ℝ :=
    ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  apply ez.injective
  have hval : ez (cauchyShearField (cauchyShearCurve t z)) = (0, r ^ 2) := by
    rw [cauchyShearField, withMetricVectorField_apply]
    have hto : ez (mfderiv CylinderModel CylinderModel
        (TauCeti.WithMetric.toWithMetric cauchyCylinderMetric)
        (cauchyShearCurve t z).ofWithMetric
        (cauchyShearBaseField (cauchyShearCurve t z).ofWithMetric)) =
        eb (cauchyShearBaseField (cauchyShearCurve t z).ofWithMetric) := by
      rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply]; rfl
    rw [hto]
    dsimp [cauchyShearCurve, cauchyShearBaseField, eb]
    rw [TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply, AddCircle.timeVectorField_apply]
    ext
    · rfl
    · change z.ofWithMetric.1 ^ 2 * 1 = r ^ 2
      simp [r]
  let r1 : TangentSpace 𝓘(ℝ) t ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  change (0, r1 a * r ^ 2) = r1 a • ez (cauchyShearField (cauchyShearCurve t z))
  rw [hval]
  ext <;> dsimp
  ring

/-- Completeness of `cauchyShearField` on `CauchyCylinder`. -/
theorem isCompleteVectorField_cauchyShearField : IsCompleteVectorField cauchyShearField :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun z ↦
    ⟨fun t ↦ cauchyShearCurve t z,
      by simp [cauchyShearCurve, TauCeti.WithMetric.toWithMetric_ofWithMetric],
      isMIntegralCurve_cauchyShearCurve z⟩

/-- Explicit global flow of `cauchyShearField` on `CauchyCylinder`. -/
theorem flowOf_cauchyShearField_apply (t : ℝ) (z : CauchyCylinder) :
    TauCeti.flowOf cauchyShearField t z =
      TauCeti.WithMetric.toWithMetric cauchyCylinderMetric
        (z.ofWithMetric.1,
          z.ofWithMetric.2 + ((z.ofWithMetric.1 ^ 2 * t : ℝ) : UnitAddCircle)) := by
  have hf := TauCeti.flowOf_eq_of_isMIntegralCurve
    (contMDiff_cauchyShearField.of_le (by simp)) (isMIntegralCurve_cauchyShearCurve z) t
  simpa [cauchyShearCurve, TauCeti.WithMetric.toWithMetric_ofWithMetric] using hf

/-- Measure preservation of `TauCeti.flowOf cauchyShearField t` for `cauchyCylinderMeasure`. -/
theorem measurePreserving_flowOf_cauchyShearField (t : ℝ) :
    MeasurePreserving (TauCeti.flowOf cauchyShearField t)
      cauchyCylinderMeasure cauchyCylinderMeasure := by
  let g : ℝ → UnitAddCircle → UnitAddCircle :=
    fun r θ ↦ θ + ((r ^ 2 * t : ℝ) : UnitAddCircle)
  let S : ℝ × UnitAddCircle → ℝ × UnitAddCircle := fun p ↦ (p.1, g p.1 p.2)
  have hcoe_cont : Continuous ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.contMDiff_coe (p := (1 : ℝ)) 0).continuous
  have hg_meas : Measurable (uncurry g) :=
    measurable_snd.add (hcoe_cont.comp ((continuous_fst.pow 2).mul continuous_const)).measurable
  have hS_meas : Measurable S := measurable_fst.prodMk hg_meas
  have hS_mp : MeasurePreserving S cauchyBaseMeasure cauchyBaseMeasure := by
    unfold cauchyBaseMeasure
    refine MeasurePreserving.skew_product (MeasurePreserving.id cauchyRealMeasure) hg_meas
      (Eventually.of_forall fun r ↦ ?_)
    exact (measurePreserving_add_right (AddCircle.haarAddCircle (T := (1 : ℝ)))
      ((r ^ 2 * t : ℝ) : UnitAddCircle)).map_eq
  have hmeas_flow : Measurable (TauCeti.flowOf cauchyShearField t) :=
    (contMDiff_flowOf (contMDiff_cauchyShearField.of_le (by simp))
      isCompleteVectorField_cauchyShearField t).continuous.measurable
  refine ⟨hmeas_flow, ?_⟩
  rw [cauchyCylinderMeasure_def, Measure.map_map hmeas_flow
    (TauCeti.WithMetric.continuous_toWithMetric (g := cauchyCylinderMetric)).measurable]
  have hcomm : TauCeti.flowOf cauchyShearField t ∘
      TauCeti.WithMetric.toWithMetric cauchyCylinderMetric =
      TauCeti.WithMetric.toWithMetric cauchyCylinderMetric ∘ S := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, flowOf_cauchyShearField_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric]
  rw [hcomm, ← Measure.map_map
    (TauCeti.WithMetric.continuous_toWithMetric (g := cauchyCylinderMetric)).measurable hS_meas,
    hS_mp.map_eq]

/-- Smooth bounded scalar field `c(r, θ) = sin(2π θ)` on `CauchyCylinder`. -/
def cauchySinScalar (z : CauchyCylinder) : ℝ := unitCircleSin z.ofWithMetric.2

/-- Definitional formula for `cauchySinScalar`. -/
theorem cauchySinScalar_def (z : CauchyCylinder) :
    cauchySinScalar z = unitCircleSin z.ofWithMetric.2 := by rfl

/-- Smoothness of `cauchySinScalar` on `CauchyCylinder`. -/
theorem contMDiff_cauchySinScalar : ContMDiff CylinderModel 𝓘(ℝ) ∞ cauchySinScalar :=
  contMDiff_unitCircleSin.comp (contMDiff_snd.comp TauCeti.WithMetric.contMDiff_ofWithMetric)

/-- Integrability of `cauchySinScalar` with respect to `cauchyCylinderMeasure`. -/
theorem integrable_cauchySinScalar : Integrable cauchySinScalar cauchyCylinderMeasure :=
  Integrable.of_bound contMDiff_cauchySinScalar.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, cauchySinScalar_def]
      exact abs_unitCircleSin_le_one _)

/-- Pointwise flow Lie derivative of `cauchySinScalar` along `cauchyShearField`. -/
theorem flowScalarLieDeriv_cauchySinScalar (z : CauchyCylinder) :
    flowScalarLieDeriv cauchyShearField cauchySinScalar z =
      2 * Real.pi * z.ofWithMetric.1 ^ 2 * unitCircleCos z.ofWithMetric.2 := by
  set r := z.ofWithMetric.1
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective z.ofWithMetric.2
  rw [← hu, unitCircleCos_coe]
  refine HasFlowScalarLieDerivAt.flowScalarLieDeriv_eq ?_
  rw [hasFlowScalarLieDerivAt_iff]
  have heq : (fun t : ℝ ↦ cauchySinScalar (TauCeti.flowOf cauchyShearField t z)) =
      fun t : ℝ ↦ Real.sin (2 * Real.pi * (u + r ^ 2 * t)) := by
    funext t
    rw [flowOf_cauchyShearField_apply, cauchySinScalar_def,
      TauCeti.WithMetric.ofWithMetric_toWithMetric, ← hu, ← QuotientAddGroup.mk_add,
      unitCircleSin_coe]
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (u + r ^ 2 * t)) (2 * Real.pi * r ^ 2) 0 := by
    simpa [mul_assoc, mul_one] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (r ^ 2)).const_add u).const_mul (2 * Real.pi)
  simpa [mul_zero, add_zero, mul_comm (Real.cos _), mul_assoc] using hd.sin

/-- Noncompact smooth counterexample: `cauchySinScalar` is smooth and
`cauchyCylinderMeasure`-integrable under a complete smooth measure-preserving flow, yet its flow
Lie derivative `flowScalarLieDeriv cauchyShearField cauchySinScalar` is not integrable. -/
theorem not_integrable_flowScalarLieDeriv_cauchySinScalar :
    ¬ Integrable (flowScalarLieDeriv cauchyShearField cauchySinScalar) cauchyCylinderMeasure := by
  intro hint
  have hmp_to : MeasurePreserving (TauCeti.WithMetric.toWithMetric cauchyCylinderMetric)
      cauchyBaseMeasure cauchyCylinderMeasure :=
    ⟨(TauCeti.WithMetric.continuous_toWithMetric (g := cauchyCylinderMetric)).measurable, rfl⟩
  have hint_base : Integrable
      (fun p : ℝ × UnitAddCircle ↦ 2 * Real.pi * p.1 ^ 2 * unitCircleCos p.2) cauchyBaseMeasure :=
    (hmp_to.integrable_comp_of_integrable hint).congr (Eventually.of_forall fun p ↦ by
      rw [Function.comp_apply, flowScalarLieDeriv_cauchySinScalar,
        TauCeti.WithMetric.ofWithMetric_toWithMetric])
  have hfin := hint_base.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  unfold cauchyBaseMeasure at hfin
  have hmeas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (2 * Real.pi * r ^ 2)) := by fun_prop
  have hmeas_c : Measurable (fun θ : UnitAddCircle ↦ ENNReal.ofReal |unitCircleCos θ|) :=
    ENNReal.measurable_ofReal.comp contMDiff_unitCircleCos.continuous.abs.measurable
  have hmeas_prod : AEMeasurable
      (fun p : ℝ × UnitAddCircle ↦ ‖2 * Real.pi * p.1 ^ 2 * unitCircleCos p.2‖ₑ)
      (cauchyRealMeasure.prod (AddCircle.haarAddCircle (T := (1 : ℝ)))) := by
    have heq : (fun p : ℝ × UnitAddCircle ↦ ‖2 * Real.pi * p.1 ^ 2 * unitCircleCos p.2‖ₑ) =
        fun p ↦ ENNReal.ofReal (2 * Real.pi * p.1 ^ 2) * ENNReal.ofReal |unitCircleCos p.2| := by
      funext p
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (by positivity),
        ENNReal.ofReal_mul (by positivity)]
    rw [heq]
    exact ((hmeas_r.comp measurable_fst).mul (hmeas_c.comp measurable_snd)).aemeasurable
  rw [lintegral_prod _ hmeas_prod] at hfin
  have hprod_eq : (∫⁻ r : ℝ, ∫⁻ θ : UnitAddCircle,
      ‖2 * Real.pi * r ^ 2 * unitCircleCos θ‖ₑ ∂AddCircle.haarAddCircle (T := (1 : ℝ))
        ∂cauchyRealMeasure) =
      (∫⁻ r : ℝ, ENNReal.ofReal (2 * Real.pi * r ^ 2) ∂cauchyRealMeasure) *
        (∫⁻ θ : UnitAddCircle, ENNReal.ofReal |unitCircleCos θ|
          ∂AddCircle.haarAddCircle (T := (1 : ℝ))) := by
    have hinner (r : ℝ) : (∫⁻ θ : UnitAddCircle, ‖2 * Real.pi * r ^ 2 * unitCircleCos θ‖ₑ
          ∂AddCircle.haarAddCircle (T := (1 : ℝ))) =
        ENNReal.ofReal (2 * Real.pi * r ^ 2) *
          (∫⁻ θ : UnitAddCircle, ENNReal.ofReal |unitCircleCos θ|
            ∂AddCircle.haarAddCircle (T := (1 : ℝ))) := by
      have hr0 : 0 ≤ 2 * Real.pi * r ^ 2 := by positivity
      have heqθ (θ : UnitAddCircle) : ‖2 * Real.pi * r ^ 2 * unitCircleCos θ‖ₑ =
          ENNReal.ofReal (2 * Real.pi * r ^ 2) * ENNReal.ofReal |unitCircleCos θ| := by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hr0, ENNReal.ofReal_mul hr0]
      simp_rw [heqθ]
      exact lintegral_const_mul _ hmeas_c
    simp_rw [hinner]
    exact lintegral_mul_const _ hmeas_r
  rw [hprod_eq] at hfin
  have hcos_pos : 0 < ∫⁻ θ : UnitAddCircle, ENNReal.ofReal |unitCircleCos θ|
      ∂AddCircle.haarAddCircle (T := (1 : ℝ)) := by
    let U : Set UnitAddCircle := {θ | (1 / 2 : ℝ) < |unitCircleCos θ|}
    have hU_open : IsOpen U := isOpen_lt continuous_const contMDiff_unitCircleCos.continuous.abs
    have h0U : (0 : UnitAddCircle) ∈ U := by
      change (1 / 2 : ℝ) < |unitCircleCos 0|
      rw [unitCircleCos_zero, abs_one]
      norm_num
    have hμU : 0 < AddCircle.haarAddCircle (T := (1 : ℝ)) U :=
      hU_open.measure_pos (AddCircle.haarAddCircle (T := (1 : ℝ))) ⟨0, h0U⟩
    calc (0 : ENNReal)
        < ENNReal.ofReal (1 / 2 : ℝ) * AddCircle.haarAddCircle (T := (1 : ℝ)) U :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hμU.ne'
      _ = ∫⁻ _ in U, ENNReal.ofReal (1 / 2 : ℝ) ∂AddCircle.haarAddCircle (T := (1 : ℝ)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ θ in U, ENNReal.ofReal |unitCircleCos θ| ∂AddCircle.haarAddCircle (T := (1 : ℝ)) :=
          setLIntegral_mono hmeas_c fun θ hθ ↦ ENNReal.ofReal_le_ofReal (le_of_lt hθ)
      _ ≤ ∫⁻ θ, ENNReal.ofReal |unitCircleCos θ| ∂AddCircle.haarAddCircle (T := (1 : ℝ)) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  have hr_top : (∫⁻ r : ℝ, ENNReal.ofReal (2 * Real.pi * r ^ 2) ∂cauchyRealMeasure) = ⊤ := by
    rw [eq_top_iff, cauchyRealMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      measurable_cauchyDensity hmeas_r]
    calc (⊤ : ENNReal)
        = volume (Ici (1 : ℝ)) := Real.volume_Ici.symm
      _ = ∫⁻ _ in Ici (1 : ℝ), 1 ∂volume := (setLIntegral_one (Ici (1 : ℝ))).symm
      _ ≤ ∫⁻ r in Ici (1 : ℝ), (cauchyDensity * fun r ↦ ENNReal.ofReal (2 * Real.pi * r ^ 2)) r
            ∂volume := by
          refine setLIntegral_mono (measurable_cauchyDensity.mul hmeas_r) fun r (hr : 1 ≤ r) ↦ ?_
          dsimp [cauchyDensity]
          rw [← ENNReal.ofReal_mul (cauchyDensity_pos r).le, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 < Real.pi * (1 + r ^ 2) := mul_pos Real.pi_pos (by positivity)
          have hr2 : 1 ≤ r ^ 2 := by nlinarith
          rw [inv_mul_eq_div, one_le_div h1]
          nlinarith [Real.pi_pos]
      _ ≤ ∫⁻ r, (cauchyDensity * fun r ↦ ENNReal.ofReal (2 * Real.pi * r ^ 2)) r ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  rw [hr_top, ENNReal.top_mul hcos_pos.ne'] at hfin
  exact lt_irrefl ⊤ hfin

/-! ### 2. Counterexample to Propositions 4.4, 4.5, 6.3, and `\label{eq:foliation_ci}` -/

/-- Open full-measure flow-invariant domain `CatSuspension \ catZeroOrbitSet`. -/
def catNonzeroDomain : Set CatSuspension := catZeroOrbitSetᶜ

/-- Definitional formula for `catNonzeroDomain`. -/
theorem catNonzeroDomain_def : catNonzeroDomain = catZeroOrbitSetᶜ := by rfl

/-- Set-difference form `univ \ catZeroOrbitSet` of `catNonzeroDomain`. -/
theorem catNonzeroDomain_eq_univ_sdiff : catNonzeroDomain = univ \ catZeroOrbitSet :=
  compl_eq_univ_sdiff catZeroOrbitSet

@[simp, grind =]
theorem mem_catNonzeroDomain_iff (z : CatSuspension) :
    z ∈ catNonzeroDomain ↔ z ∉ catZeroOrbitSet := Iff.rfl

/-- Openness of `catNonzeroDomain` in `CatSuspension`. -/
theorem isOpen_catNonzeroDomain : IsOpen catNonzeroDomain :=
  isClosed_catZeroOrbitSet.isOpen_compl

/-- Invariance of `catNonzeroDomain` under `TauCeti.flowOf catVectorField`. -/
theorem isFlowInvariant_catNonzeroDomain : IsFlowInvariant catVectorField catNonzeroDomain :=
  IsFlowInvariant.compl (contMDiff_catVectorField.of_le (by simp))
    isCompleteVectorField_catVectorField
    (isFlowInvariant_iff.mpr fun _ hz s ↦ flowOf_catVectorField_mem_catZeroOrbitSet hz s)

/-- Null complement `catMeasure catNonzeroDomainᶜ = 0`. -/
@[simp, grind =]
theorem catMeasure_compl_catNonzeroDomain : catMeasure catNonzeroDomainᶜ = 0 := by
  rw [catNonzeroDomain_def, compl_compl, catMeasure_catZeroOrbitSet]

/-- Full-measure property `catMeasure catNonzeroDomain = catMeasure univ`. -/
theorem catMeasure_catNonzeroDomain : catMeasure catNonzeroDomain = catMeasure univ := by
  rw [catNonzeroDomain_def, measure_compl isClosed_catZeroOrbitSet.measurableSet
    (by simp [catMeasure_catZeroOrbitSet]), catMeasure_catZeroOrbitSet, tsub_zero]

/-- At every point `z : CatSuspension`, `catUnstableField z` is a covariant Lyapunov vector with
exponent `catLyapunovExp`. -/
theorem isCovariantLyapunovVector_catUnstableField (z : CatSuspension) :
    IsCovariantLyapunovVector CatModel catVectorField z (catUnstableField z) catLyapunovExp := by
  have hne : catUnstableField z ≠ 0 := by
    intro h0
    have hn := norm_catUnstableField z
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hnorm (s : ℝ) :
      ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z (catUnstableField z)‖ =
        Real.exp (catLyapunovExp * s) := by
    rw [mfderiv_flowOf_catVectorField_catUnstableField, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_catUnstableField, mul_one]
  refine isCovariantLyapunovVector_iff.mpr ⟨hne, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hnorm s, Real.log_exp, mul_div_cancel_right₀ _ hs.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
    rw [hnorm s, Real.log_exp, mul_div_cancel_right₀ _ hs.ne]

private lemma catTangent_eq_frame_sum (z : CatSuspension) (v : TangentSpace CatModel z) :
    v = inner ℝ (catVectorField z) v • catVectorField z +
      inner ℝ (catUnstableField z) v • catUnstableField z +
      inner ℝ (catStableField z) v • catStableField z := by
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace CatModel z) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (orthonormal_catGlobalFrame z) (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace CatModel z) := by
        rw [Fintype.card_fin, finrank_tangentSpace_catSuspension]
      have htop := (orthonormal_catGlobalFrame z).linearIndependent.span_eq_top_of_card_eq_finrank
        hcard
      rw [htop, Submodule.top_orthogonal_eq_bot])
  have hrep := (b.sum_repr' v).symm
  rw [Fin.sum_univ_three] at hrep
  have hb0 : b 0 = catVectorField z := by simp [b]
  have hb1 : b 1 = catUnstableField z := by simp [b]
  have hb2 : b 2 = catStableField z := by simp [b]
  rw [hb0, hb1, hb2] at hrep
  exact hrep

private lemma norm_sq_catFrame_comb (y : CatSuspension) (a x1 x2 : ℝ) :
    ‖a • catVectorField y + x1 • catUnstableField y + x2 • catStableField y‖ ^ 2 =
      a ^ 2 + x1 ^ 2 + x2 ^ 2 := by
  let e0 := catVectorField y
  let e1 := catUnstableField y
  let e2 := catStableField y
  have h00 : ⟪e0, e0⟫ = 1 := inner_catVectorField_self y
  have h11 : ⟪e1, e1⟫ = 1 := inner_catUnstableField_self y
  have h22 : ⟪e2, e2⟫ = 1 := inner_catStableField_self y
  have h01 : ⟪e0, e1⟫ = 0 := inner_catVectorField_catUnstableField y
  have h10 : ⟪e1, e0⟫ = 0 := inner_catUnstableField_catVectorField y
  have h02 : ⟪e0, e2⟫ = 0 := inner_catVectorField_catStableField y
  have h20 : ⟪e2, e0⟫ = 0 := inner_catStableField_catVectorField y
  have h12 : ⟪e1, e2⟫ = 0 := inner_catUnstableField_catStableField y
  have h21 : ⟪e2, e1⟫ = 0 := inner_catStableField_catUnstableField y
  rw [← real_inner_self_eq_norm_sq]
  change ⟪a • e0 + x1 • e1 + x2 • e2, a • e0 + x1 • e1 + x2 • e2⟫ = a ^ 2 + x1 ^ 2 + x2 ^ 2
  rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    h00, h11, h22, h01, h10, h02, h20, h12, h21]
  ring

private lemma eq_zero_of_sq_add_sq_le_zero {a c : ℝ} (h : a ^ 2 + c ^ 2 ≤ 0) : a = 0 ∧ c = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg c], by nlinarith [sq_nonneg a, sq_nonneg c]⟩

private lemma catCLV_eq_smul_unstable (z : CatSuspension) (v : TangentSpace CatModel z)
    (hv : IsCovariantLyapunovVector CatModel catVectorField z v catLyapunovExp) :
    ∃ b : ℝ, v = b • catUnstableField z := by
  have hv_eq := catTangent_eq_frame_sum z v
  generalize ha_eq : inner ℝ (catVectorField z) v = a at hv_eq
  generalize hb_eq : inner ℝ (catUnstableField z) v = b at hv_eq
  generalize hc_eq : inner ℝ (catStableField z) v = c at hv_eq
  have hac : a ^ 2 + c ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let m := Real.sqrt (a ^ 2 + c ^ 2)
    have hm_pos : 0 < m := Real.sqrt_pos.mpr hpos
    have hle_ev : ∀ᶠ s : ℝ in atBot,
        Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ / s ≤
          Real.log m / s := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
      let y := TauCeti.flowOf catVectorField s z
      have hws : mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v =
          a • catVectorField y +
          (b * Real.exp (catLyapunovExp * s)) • catUnstableField y +
          (c * Real.exp (-catLyapunovExp * s)) • catStableField y := by
        dsimp [y]
        conv_lhs => rw [hv_eq]
        simp [map_add, map_smul, smul_smul]
      have hsq : ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ ^ 2 =
          a ^ 2 + (b * Real.exp (catLyapunovExp * s)) ^ 2 +
            (c * Real.exp (-catLyapunovExp * s)) ^ 2 := by
        rw [hws]; exact norm_sq_catFrame_comb y a _ _
      have hexp_ge : 1 ≤ Real.exp (-catLyapunovExp * s) ^ 2 := by
        have hnonneg : 0 ≤ -catLyapunovExp * s :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr catLyapunovExp_pos.le) hs.le
        have h1 : 1 ≤ Real.exp (-catLyapunovExp * s) := Real.one_le_exp hnonneg
        nlinarith
      have hmsq : m ^ 2 ≤
          ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ ^ 2 := by
        rw [Real.sq_sqrt hpos.le, hsq, mul_pow]
        have hcsq : c ^ 2 ≤ c ^ 2 * Real.exp (-catLyapunovExp * s) ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg c) hexp_ge
        nlinarith [sq_nonneg (b * Real.exp (catLyapunovExp * s))]
      have hm_le : m ≤ ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ := by
        have habs := sq_le_sq.mp hmsq
        rwa [abs_of_pos hm_pos, abs_of_nonneg (norm_nonneg _)] at habs
      exact div_le_div_of_nonpos_of_le hs.le (Real.log_le_log hm_pos hm_le)
    have hlim0 : Tendsto (fun s : ℝ ↦ Real.log m / s) atBot (𝓝 0) :=
      squeeze_zero_norm (fun s ↦ by rw [Real.norm_eq_abs, abs_div])
        ((tendsto_const_nhds (x := |Real.log m|)).div_atTop tendsto_abs_atBot_atTop)
    exact (lt_of_le_of_lt (le_of_tendsto_of_tendsto hv.tendsto_atBot hlim0 hle_ev)
      catLyapunovExp_pos).false
  obtain ⟨ha0, hc0⟩ := eq_zero_of_sq_add_sq_le_zero hac
  exact ⟨b, by rw [hv_eq, ha0, hc0, zero_smul, zero_smul, zero_add, add_zero]⟩

/-- `catLyapunovExp` is a nondegenerate Lyapunov exponent on all of `CatSuspension`. -/
theorem isNondegenerateLyapunovExponentOn_catVectorField_univ :
    IsNondegenerateLyapunovExponentOn CatModel catVectorField univ catLyapunovExp := by
  refine isNondegenerateLyapunovExponentOn_iff.mpr
    ⟨fun z _ ↦ ⟨catUnstableField z, isCovariantLyapunovVector_catUnstableField z⟩,
      fun z _ u w hu hw ↦ ?_⟩
  obtain ⟨c₁, rfl⟩ := catCLV_eq_smul_unstable z u hu
  obtain ⟨c₂, rfl⟩ := catCLV_eq_smul_unstable z w hw
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hu.ne_zero (by simp [h0])
  exact ⟨c₂ * c₁⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc₁, mul_one]⟩

/-- `catLyapunovExp` is a nondegenerate Lyapunov exponent on `catNonzeroDomain`. -/
theorem isNondegenerateLyapunovExponentOn_catNonzeroDomain :
    IsNondegenerateLyapunovExponentOn CatModel catVectorField catNonzeroDomain catLyapunovExp :=
  isNondegenerateLyapunovExponentOn_catVectorField_univ.mono (subset_univ _)

private def torusZeroDist (p : CatTorus) : ℝ :=
  (1 - unitCircleCos p.1) + (1 - unitCircleCos p.2)

private lemma contMDiff_torusZeroDist : ContMDiff CatTorusModel 𝓘(ℝ) ∞ torusZeroDist :=
  (contMDiff_const.sub (contMDiff_unitCircleCos.comp contMDiff_fst)).add
    (contMDiff_const.sub (contMDiff_unitCircleCos.comp contMDiff_snd))

private lemma unitCircleCos_eq_one_iff (θ : UnitAddCircle) : unitCircleCos θ = 1 ↔ θ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact unitCircleCos_zero⟩
  have hsq := unitCircleCos_sq_add_sin_sq θ
  rw [h, one_pow] at hsq
  have hsin0 : unitCircleSin θ = 0 := sq_eq_zero_iff.mp (by linarith)
  rcases (AddCircle.im_toCircle_eq_zero_iff (T := (1 : ℝ)) one_ne_zero).mp hsin0 with rfl | hhalf
  · rfl
  · rw [hhalf, unitCircleCos_coe] at h
    have hpi : 2 * Real.pi * ((1 : ℝ) / 2) = Real.pi := by ring
    rw [hpi, Real.cos_pi] at h
    norm_num at h

private lemma torusZeroDist_eq_zero_iff (p : CatTorus) : torusZeroDist p = 0 ↔ p = (0, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [torusZeroDist]⟩
  have h1 : 0 ≤ 1 - unitCircleCos p.1 := by linarith [(abs_le.mp (abs_unitCircleCos_le_one p.1)).2]
  have h2 : 0 ≤ 1 - unitCircleCos p.2 := by linarith [(abs_le.mp (abs_unitCircleCos_le_one p.2)).2]
  have hc1 : unitCircleCos p.1 = 1 := by dsimp [torusZeroDist] at h; linarith
  have hc2 : unitCircleCos p.2 = 1 := by dsimp [torusZeroDist] at h; linarith
  exact Prod.ext ((unitCircleCos_eq_one_iff p.1).mp hc1) ((unitCircleCos_eq_one_iff p.2).mp hc2)

private lemma one_sub_cos_two_pi (u : ℝ) :
    1 - Real.cos (2 * Real.pi * u) = 2 * Real.sin (Real.pi * u) ^ 2 := by
  have hcos := Real.cos_two_mul' (Real.pi * u)
  have hpyth := Real.cos_sq_add_sin_sq (Real.pi * u)
  rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, hcos]
  linarith

private lemma torusZeroDist_coe_le (x y : ℝ) :
    torusZeroDist ((x : UnitAddCircle), (y : UnitAddCircle)) ≤
      2 * Real.pi ^ 2 * (x ^ 2 + y ^ 2) := by
  have hterm (u : ℝ) : 1 - Real.cos (2 * Real.pi * u) ≤ 2 * Real.pi ^ 2 * u ^ 2 := by
    rw [one_sub_cos_two_pi]
    have hsin : Real.sin (Real.pi * u) ^ 2 ≤ (Real.pi * u) ^ 2 :=
      sq_le_sq.mpr (Real.abs_sin_le_abs (x := Real.pi * u))
    linarith
  dsimp [torusZeroDist]
  rw [unitCircleCos_coe, unitCircleCos_coe]
  linarith [hterm x, hterm y]

private def catTimeBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def catOscSlice (t : ℝ) (p : CatTorus) : ℝ :=
  catTimeBump t * Real.sin (t * (torusZeroDist p)⁻¹ ^ 2)

private def catOscCover (q : ℝ × CatTorus) : ℝ :=
  catOscSlice (Int.fract q.1) ((catDiffeo ^ ⌊q.1⌋) q.2)

private lemma catOscCover_deck {q q' : ℝ × CatTorus} (hq : uncurry catMk q = uncurry catMk q') :
    catOscCover q = catOscCover q' := by
  obtain ⟨k, htk, hpk⟩ := catMk_eq_catMk_iff.mp hq
  dsimp [catOscCover]
  have hpow : (catDiffeo ^ ⌊q'.1 + (k : ℝ)⌋) ((catDiffeo ^ (-k)) q'.2) =
      (catDiffeo ^ ⌊q'.1⌋) q'.2 := by
    rw [Int.floor_add_intCast, zpow_add, Diffeomorph.mul_apply,
      ← Diffeomorph.mul_apply (catDiffeo ^ k), ← zpow_add, add_neg_cancel, zpow_zero,
      Diffeomorph.one_apply]
  rw [htk, hpk, Int.fract_add_intCast, hpow]

/-- Bounded smooth-on-`catNonzeroDomain` time-oscillating gauge potential on `CatSuspension`. -/
def catOscPotential (z : CatSuspension) : ℝ :=
  catOscCover (surjInv uncurry_catMk_surjective z)

private lemma catOscPotential_catMk (t : ℝ) (p : CatTorus) :
    catOscPotential (catMk t p) =
      catTimeBump (Int.fract t) * Real.sin (Int.fract t *
        (torusZeroDist ((catDiffeo ^ ⌊t⌋) p))⁻¹ ^ 2) :=
  catOscCover_deck (q' := (t, p)) (surjInv_eq uncurry_catMk_surjective (catMk t p))

/-- Global bound `|catOscPotential z| ≤ 1` on `CatSuspension`. -/
theorem abs_catOscPotential_le_one (z : CatSuspension) : |catOscPotential z| ≤ 1 := by
  obtain ⟨⟨t, p⟩, rfl⟩ := uncurry_catMk_surjective z
  change |catOscPotential (catMk t p)| ≤ 1
  rw [catOscPotential_catMk, abs_mul, abs_of_nonneg catTimeBump.nonneg]
  calc (catTimeBump (Int.fract t) : ℝ) *
        |Real.sin (Int.fract t * (torusZeroDist ((catDiffeo ^ ⌊t⌋) p))⁻¹ ^ 2)|
      ≤ 1 * 1 := mul_le_mul catTimeBump.le_one (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Smoothness of `catOscPotential` on the open invariant domain `catNonzeroDomain`. -/
theorem contMDiffOn_catOscPotential :
    ContMDiffOn CatModel 𝓘(ℝ) ∞ catOscPotential catNonzeroDomain := by
  intro z hz
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨⟨t₀, p₀⟩, rfl⟩ := uncurry_catMk_surjective z
  have hp₀ : p₀ ≠ (0, 0) := by
    simpa [catMk_mem_catZeroOrbitSet_iff] using hz
  rw [← (isLocalDiffeomorph_uncurry_catMk (t₀, p₀)).contMDiffAt_comp_iff le_rfl]
  have hcomp_eq : catOscPotential ∘ uncurry catMk = catOscCover :=
    funext fun ⟨t, p⟩ ↦ catOscPotential_catMk t p
  rw [hcomp_eq]
  by_cases hmid : Int.fract t₀ ∈ Ioo (1 / 8 : ℝ) (7 / 8)
  · set k := ⌊t₀⌋
    have ht₀_mem : t₀ ∈ Ioo ((k : ℝ) + 1 / 8) ((k : ℝ) + 7 / 8) := by
      have hfr := Int.fract_add_floor t₀
      exact ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
    let g : ℝ × CatTorus → ℝ := fun q ↦
      catTimeBump (q.1 - k) *
        Real.sin ((q.1 - k) * (torusZeroDist ((catDiffeo ^ k) q.2))⁻¹ ^ 2)
    have hpk_ne : torusZeroDist ((catDiffeo ^ k) p₀) ≠ 0 := by
      intro h0
      have hzero := (torusZeroDist_eq_zero_iff _).mp h0
      apply hp₀
      have hinv := congrArg (catDiffeo ^ (-k)) hzero
      rwa [← Diffeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Diffeomorph.one_apply,
        catDiffeo_zpow_zero] at hinv
    have htime : ContMDiff CatModel 𝓘(ℝ) ∞ (fun q : ℝ × CatTorus ↦ q.1 - (k : ℝ)) :=
      contMDiff_fst.sub contMDiff_const
    have hdist : ContMDiff CatModel 𝓘(ℝ) ∞
        (fun q : ℝ × CatTorus ↦ torusZeroDist ((catDiffeo ^ k) q.2)) :=
      contMDiff_torusZeroDist.comp ((catDiffeo ^ k).contMDiff.comp contMDiff_snd)
    have hinv_at : ContMDiffAt CatModel 𝓘(ℝ) ∞
        (fun q : ℝ × CatTorus ↦ (torusZeroDist ((catDiffeo ^ k) q.2))⁻¹ ^ 2) (t₀, p₀) :=
      ((hdist (t₀, p₀)).inv₀ hpk_ne).pow 2
    have hg_at : ContMDiffAt CatModel 𝓘(ℝ) ∞ g (t₀, p₀) :=
      ((catTimeBump.contDiff.contMDiff.comp htime) (t₀, p₀)).mul
        ((Real.contDiff_sin.contMDiff _).comp (t₀, p₀) ((htime (t₀, p₀)).mul hinv_at))
    refine hg_at.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀_mem, mem_univ p₀⟩] with q hq
    have hfl : ⌊q.1⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hfr : Int.fract q.1 = q.1 - k := by rw [Int.fract, hfl]
    dsimp [catOscCover, catOscSlice, g]
    rw [hfl, hfr]
  · have hex : ∃ m : ℤ, t₀ ∈ Ioo ((m : ℝ) - 1 / 4) ((m : ℝ) + 1 / 4) := by
      have hfr0 := Int.fract_nonneg t₀
      have hfr1 := Int.fract_lt_one t₀
      have hsum := Int.fract_add_floor t₀
      by_cases hle : Int.fract t₀ ≤ 1 / 8
      · exact ⟨⌊t₀⌋, by linarith, by linarith⟩
      · have hge : 7 / 8 ≤ Int.fract t₀ := by
          by_contra hlt; exact hmid ⟨by linarith, by linarith⟩
        exact ⟨⌊t₀⌋ + 1, by push_cast; linarith, by push_cast; linarith⟩
    obtain ⟨m, hm⟩ := hex
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hm, mem_univ p₀⟩] with q hq
    dsimp [catOscCover, catOscSlice]
    suffices h0 : catTimeBump (Int.fract q.1) = 0 by rw [h0, zero_mul]
    apply catTimeBump.zero_of_le_dist
    change (1 / 4 : ℝ) ≤ |Int.fract q.1 - 1 / 2|
    rcases le_or_gt (m : ℝ) q.1 with hmq | hmq
    · have hfl : ⌊q.1⌋ = m := Int.floor_eq_iff.mpr ⟨hmq, by linarith [hq.1.2]⟩
      have hfr : Int.fract q.1 = q.1 - m := by rw [Int.fract, hfl]
      rw [abs_of_nonpos (by linarith [hq.1.2, hfr])]
      linarith [hq.1.2, hfr]
    · have hfl : ⌊q.1⌋ = m - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hq.1.1], by push_cast; linarith⟩
      have hfr : Int.fract q.1 = q.1 - m + 1 := by rw [Int.fract, hfl]; push_cast; ring
      rw [abs_of_nonneg (by linarith [hq.1.1, hfr])]
      linarith [hq.1.1, hfr]

/-- Integrability of `catOscPotential` with respect to `catMeasure`. -/
theorem integrable_catOscPotential : Integrable catOscPotential catMeasure := by
  have hae_mem : ∀ᵐ z ∂catMeasure, z ∈ catNonzeroDomain :=
    ae_iff.mpr (by simp [catNonzeroDomain])
  have haesm : AEStronglyMeasurable catOscPotential catMeasure := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_mem]
    exact contMDiffOn_catOscPotential.continuousOn.aestronglyMeasurable
      isOpen_catNonzeroDomain.measurableSet
  exact Integrable.of_bound haesm 1 (Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs]; exact abs_catOscPotential_le_one z)

private lemma flowScalarLieDeriv_catOscPotential_core {t : ℝ} (ht : t ∈ Ioo (3 / 8 : ℝ) (5 / 8))
    {p : CatTorus} :
    flowScalarLieDeriv catVectorField catOscPotential (catMk t p) =
      (torusZeroDist p)⁻¹ ^ 2 * Real.cos (t * (torusZeroDist p)⁻¹ ^ 2) := by
  refine HasFlowScalarLieDerivAt.flowScalarLieDeriv_eq ?_
  rw [hasFlowScalarLieDerivAt_iff]
  set freq := (torusZeroDist p)⁻¹ ^ 2
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sin ((t + s) * freq)) (freq * Real.cos (t * freq)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (t + s) * freq) freq 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).mul_const freq
    simpa [add_zero, mul_comm] using hlin.sin
  refine hd.congr_of_eventuallyEq ?_
  have hnhds : Ioo (3 / 8 - t) (5 / 8 - t) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  filter_upwards [hnhds] with s hs
  rw [flowOf_catVectorField_catMk, catOscPotential_catMk]
  have hts0 : 0 ≤ t + s := by linarith [ht.1, hs.1]
  have hts1 : t + s < 1 := by linarith [ht.2, hs.2]
  have hfl : ⌊t + s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hts0, by simpa using hts1⟩
  have hfr : Int.fract (t + s) = t + s := Int.fract_eq_self.mpr ⟨hts0, hts1⟩
  have hbmp : catTimeBump (t + s) = 1 := by
    apply catTimeBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, show catTimeBump.rIn = 1 / 8 from rfl]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hfl, hfr, zpow_zero, Diffeomorph.one_apply, hbmp, one_mul]

private lemma lintegral_cos_sq_lower {freq : ℝ} (hfreq : 16 ≤ freq) :
    ENNReal.ofReal (freq / 16) ≤
      ∫⁻ t in Ioo (3 / 8 : ℝ) (5 / 8), ENNReal.ofReal (freq * |Real.cos (t * freq)|) ∂volume := by
  have hfreq_pos : 0 < freq := by linarith
  let F : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * freq * t) / (4 * freq)
  let f : ℝ → ℝ := fun t ↦ Real.cos (t * freq) ^ 2
  have hderiv (t : ℝ) : HasDerivAt F (f t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * freq * s) / (4 * freq))
        (Real.cos (2 * freq * t) / 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * freq * s) (2 * freq) t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * freq)
      refine (hlin.sin.div_const (4 * freq)).congr_deriv ?_
      field_simp [hfreq_pos.ne']
      ring
    refine (h1.add h2).congr_deriv ?_
    dsimp [f]
    have hdouble : Real.cos (2 * (t * freq)) = 2 * Real.cos (t * freq) ^ 2 - 1 :=
      Real.cos_two_mul (t * freq)
    rw [show 2 * freq * t = 2 * (t * freq) by ring, hdouble]
    ring
  have hint_f : IntervalIntegrable f volume (3 / 8) (5 / 8) :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const) |>.pow 2).intervalIntegrable _ _
  have hftc : (∫ t in (3 / 8 : ℝ)..(5 / 8), f t) = F (5 / 8) - F (3 / 8) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_f
  have hdiff : (1 / 16 : ℝ) ≤ F (5 / 8) - F (3 / 8) := by
    dsimp [F]
    have hs1 := Real.abs_sin_le_one (2 * freq * (5 / 8))
    have hs2 := Real.abs_sin_le_one (2 * freq * (3 / 8))
    have hbd : |(Real.sin (2 * freq * (5 / 8)) - Real.sin (2 * freq * (3 / 8))) / (4 * freq)| ≤
        1 / 32 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * freq), div_le_iff₀ (by positivity)]
      have hsub : |Real.sin (2 * freq * (5 / 8)) - Real.sin (2 * freq * (3 / 8))| ≤ 2 := by
        linarith [abs_sub (Real.sin (2 * freq * (5 / 8))) (Real.sin (2 * freq * (3 / 8)))]
      linarith
    have hlo := (abs_le.mp hbd).1
    have hrew : (5 / 8 : ℝ) / 2 + Real.sin (2 * freq * (5 / 8)) / (4 * freq) -
        ((3 / 8 : ℝ) / 2 + Real.sin (2 * freq * (3 / 8)) / (4 * freq)) =
        1 / 8 + (Real.sin (2 * freq * (5 / 8)) - Real.sin (2 * freq * (3 / 8))) / (4 * freq) := by
      ring
    linarith
  have hint_set : IntegrableOn (fun t : ℝ ↦ freq * f t) (Ioo (3 / 8 : ℝ) (5 / 8)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hint_f.const_mul freq)).mono_set Ioo_subset_Ioc_self
  have hval : freq / 16 ≤ ∫ t in Ioo (3 / 8 : ℝ) (5 / 8), freq * f t := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8),
      intervalIntegral.integral_const_mul, hftc]
    nlinarith
  have hlin := ofReal_integral_eq_lintegral_ofReal hint_set
    (Eventually.of_forall fun t ↦ mul_nonneg hfreq_pos.le (sq_nonneg _))
  calc ENNReal.ofReal (freq / 16)
      ≤ ENNReal.ofReal (∫ t in Ioo (3 / 8 : ℝ) (5 / 8), freq * f t) :=
        ENNReal.ofReal_le_ofReal hval
    _ = ∫⁻ t in Ioo (3 / 8 : ℝ) (5 / 8), ENNReal.ofReal (freq * f t) ∂volume := hlin
    _ ≤ ∫⁻ t in Ioo (3 / 8 : ℝ) (5 / 8), ENNReal.ofReal (freq * |Real.cos (t * freq)|) ∂volume := by
        refine setLIntegral_mono (by fun_prop) fun t _ ↦ ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left ?_ hfreq_pos.le
        dsimp [f]
        have hc := Real.abs_cos_le_one (t * freq)
        have hsq : |Real.cos (t * freq)| ^ 2 ≤ |Real.cos (t * freq)| * 1 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        rwa [sq_abs, mul_one] at hsq

/-- Non-integrability of `flowScalarLieDeriv catVectorField catOscPotential` under `catMeasure`. -/
theorem not_integrable_flowScalarLieDeriv_catOscPotential :
    ¬ Integrable (flowScalarLieDeriv catVectorField catOscPotential) catMeasure := by
  intro hint
  let μIco := volume.restrict (Ico (0 : ℝ) 1)
  let μIoc := volume.restrict (Ioc (0 : ℝ) (0 + 1))
  have hhaar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle (T := (1 : ℝ)) := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have hmp_c : MeasurePreserving ((↑) : ℝ → UnitAddCircle) μIoc
      (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    hhaar ▸ UnitAddCircle.measurePreserving_mk 0
  have hmp_torus : MeasurePreserving
      (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle))
      (μIoc.prod μIoc) catTorusMeasure := by
    rw [catTorusMeasure_def]; exact hmp_c.prod hmp_c
  let proj3 : ℝ × (ℝ × ℝ) → CatSuspension :=
    uncurry catMk ∘ Prod.map (id : ℝ → ℝ)
      (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle))
  have hmp3 : MeasurePreserving proj3 (μIco.prod (μIoc.prod μIoc)) catMeasure := by
    rw [catMeasure_def]
    exact (MeasurePreserving.mk continuous_uncurry_catMk.measurable rfl).comp
      ((MeasurePreserving.id μIco).prod hmp_torus)
  have hint3 : Integrable
      (fun w : ℝ × (ℝ × ℝ) ↦ flowScalarLieDeriv catVectorField catOscPotential (proj3 w))
      (μIco.prod (μIoc.prod μIoc)) :=
    hmp3.integrable_comp_of_integrable hint
  let Tset : Set ℝ := Ioo (3 / 8 : ℝ) (5 / 8)
  let Qset : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)
  have hle_meas : (volume.restrict Tset).prod (volume.restrict Qset) ≤
      μIco.prod (μIoc.prod μIoc) := by
    have hT_sub : Tset ⊆ Ico (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hQ1_sub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioc (0 : ℝ) (0 + 1) :=
      fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    have hT : volume.restrict Tset ≤ μIco := Measure.restrict_mono hT_sub le_rfl
    have hQ1 : volume.restrict (Ioo (0 : ℝ) (1 / 2)) ≤ μIoc := Measure.restrict_mono hQ1_sub le_rfl
    have hQ : volume.restrict Qset ≤ μIoc.prod μIoc := by
      dsimp [Qset]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Measure.prod_mono hQ1 hQ1
    exact Measure.prod_mono hT hQ
  have hint_box := hint3.mono_measure hle_meas
  let g : ℝ × (ℝ × ℝ) → ℝ := fun w ↦
    (torusZeroDist ((w.2.1 : UnitAddCircle), (w.2.2 : UnitAddCircle)))⁻¹ ^ 2 *
      Real.cos (w.1 * (torusZeroDist ((w.2.1 : UnitAddCircle), (w.2.2 : UnitAddCircle)))⁻¹ ^ 2)
  have hfin := hint_box.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  let S (n : ℕ) : Set (ℝ × ℝ) :=
    Ioo ((1 / 2 : ℝ) ^ (n + 5)) ((1 / 2 : ℝ) ^ (n + 4)) ×ˢ
      Ioo ((1 / 2 : ℝ) ^ (n + 5)) ((1 / 2 : ℝ) ^ (n + 4))
  have hS_sub (n : ℕ) : S n ⊆ Qset := by
    intro p hp
    have hpow_le : (1 / 2 : ℝ) ^ (n + 4) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (show 1 ≤ n + 4 by omega)
    exact ⟨⟨lt_trans (by positivity) hp.1.1, hp.1.2.trans_le hpow_le⟩,
      ⟨lt_trans (by positivity) hp.2.1, hp.2.2.trans_le hpow_le⟩⟩
  have hS_disj : Pairwise (Disjoint on fun n : ℕ ↦ Tset ×ˢ S n) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro w hw_m hw_n
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : (1 / 2 : ℝ) ^ (n + 4) ≤ (1 / 2 : ℝ) ^ (m + 5) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hw_m.2.1.1, hw_n.2.1.2]
    · have hle : (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ (n + 5) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hw_n.2.1.1, hw_m.2.1.2]
  have hmeas_S (n : ℕ) : MeasurableSet (Tset ×ˢ S n) :=
    isOpen_Ioo.measurableSet.prod (isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet)
  have hg_meas : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ ‖g w‖ₑ) := by
    have htd : Continuous (fun p : ℝ × ℝ ↦
        torusZeroDist ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))) :=
      contMDiff_torusZeroDist.continuous.comp
        (((AddCircle.contMDiff_coe (p := (1 : ℝ)) 0).continuous.comp continuous_fst).prodMk
          ((AddCircle.contMDiff_coe (p := (1 : ℝ)) 0).continuous.comp continuous_snd))
    have hg_m : Measurable g :=
      (((htd.measurable.comp measurable_snd).inv).pow_const 2).mul
        (Real.continuous_cos.measurable.comp
          (measurable_fst.mul (((htd.measurable.comp measurable_snd).inv).pow_const 2)))
    exact hg_m.eNorm
  have hslice (n : ℕ) : ENNReal.ofReal (1 / 1024 : ℝ) ≤
      ∫⁻ w in Tset ×ˢ S n,
        ‖flowScalarLieDeriv catVectorField catOscPotential (proj3 w)‖ₑ
          ∂((volume.restrict Tset).prod (volume.restrict Qset)) := by
    have hrestr_eq : ((volume.restrict Tset).prod (volume.restrict Qset)).restrict (Tset ×ˢ S n) =
        (volume.restrict Tset).prod (volume.restrict (S n)) := by
      rw [← Measure.prod_restrict, Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_self,
        Measure.restrict_restrict (isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet),
        inter_eq_self_of_subset_left (hS_sub n)]
    rw [hrestr_eq]
    have heq_on : ∀ w ∈ Tset ×ˢ S n,
        ‖flowScalarLieDeriv catVectorField catOscPotential (proj3 w)‖ₑ = ‖g w‖ₑ := by
      intro w hw
      change ‖flowScalarLieDeriv catVectorField catOscPotential
        (catMk w.1 (w.2.1, w.2.2))‖ₑ = ‖g w‖ₑ
      rw [flowScalarLieDeriv_catOscPotential_core hw.1]
    have hcongr : ∫⁻ w, ‖flowScalarLieDeriv catVectorField catOscPotential (proj3 w)‖ₑ
          ∂((volume.restrict Tset).prod (volume.restrict (S n))) =
        ∫⁻ w, ‖g w‖ₑ ∂((volume.restrict Tset).prod (volume.restrict (S n))) := by
      rw [Measure.prod_restrict]
      exact setLIntegral_congr_fun (hmeas_S n) fun w hw ↦ heq_on w hw
    rw [hcongr, lintegral_prod_symm _ hg_meas.aemeasurable]
    have hp_bound : ∀ p ∈ S n, ENNReal.ofReal ((16 : ℝ) ^ n) ≤
        ∫⁻ t in Tset, ‖g (t, p)‖ₑ ∂volume := by
      intro p hp
      set freq := (torusZeroDist ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)))⁻¹ ^ 2
      have htd_pos : 0 < torusZeroDist ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)) := by
        have hx_mem : p.1 ∈ Ioo (0 : ℝ) (1 / 2) := (hS_sub n hp).1
        have hsin_pos : 0 < Real.sin (Real.pi * p.1) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx_mem.1)
            (by nlinarith [Real.pi_pos, hx_mem.2])
        have h2 := (abs_le.mp (abs_unitCircleCos_le_one (p.2 : UnitAddCircle))).2
        dsimp [torusZeroDist]
        rw [unitCircleCos_coe, one_sub_cos_two_pi]
        nlinarith [sq_pos_of_pos hsin_pos]
      have htd_le : torusZeroDist ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)) ≤
          (1 / 4 : ℝ) ^ (n + 1) := by
        have hq := torusZeroDist_coe_le p.1 p.2
        have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 4) := by positivity
        have hpow5_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 5) := by positivity
        have hx2 : p.1 ^ 2 ≤ ((1 / 2 : ℝ) ^ (n + 4)) ^ 2 :=
          pow_le_pow_left₀ (lt_trans hpow5_pos hp.1.1).le hp.1.2.le 2
        have hy2 : p.2 ^ 2 ≤ ((1 / 2 : ℝ) ^ (n + 4)) ^ 2 :=
          pow_le_pow_left₀ (lt_trans hpow5_pos hp.2.1).le hp.2.2.le 2
        have hpi2 : 2 * Real.pi ^ 2 ≤ 32 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
        have hpow_eq : (32 : ℝ) * (2 * ((1 / 2 : ℝ) ^ (n + 4)) ^ 2) = (1 / 4 : ℝ) ^ (n + 1) := by
          have h1 : ((1 / 2 : ℝ) ^ (n + 4)) ^ 2 = (1 / 4 : ℝ) ^ (n + 4) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h1, show n + 4 = (n + 1) + 3 by omega, pow_add]
          ring
        calc torusZeroDist ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))
            ≤ 2 * Real.pi ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := hq
          _ ≤ 32 * (2 * ((1 / 2 : ℝ) ^ (n + 4)) ^ 2) := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
          _ = (1 / 4 : ℝ) ^ (n + 1) := hpow_eq
      have hfreq_ge : (16 : ℝ) ^ (n + 1) ≤ freq := by
        have hinv : (4 : ℝ) ^ (n + 1) ≤
            (torusZeroDist ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)))⁻¹ := by
          have := inv_anti₀ htd_pos htd_le
          simpa [inv_pow] using this
        have hsq := pow_le_pow_left₀ (by positivity) hinv 2
        have h16 : ((4 : ℝ) ^ (n + 1)) ^ 2 = (16 : ℝ) ^ (n + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rwa [h16] at hsq
      have hfreq16 : 16 ≤ freq := by
        have h1 : (16 : ℝ) ≤ (16 : ℝ) ^ (n + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (show 1 ≤ n + 1 by omega)
        linarith
      have hfreq_div : (16 : ℝ) ^ n ≤ freq / 16 := by
        rw [pow_succ (16 : ℝ) n] at hfreq_ge; linarith
      calc ENNReal.ofReal ((16 : ℝ) ^ n)
          ≤ ENNReal.ofReal (freq / 16) := ENNReal.ofReal_le_ofReal hfreq_div
        _ ≤ ∫⁻ t in Tset, ENNReal.ofReal (freq * |Real.cos (t * freq)|) ∂volume :=
            lintegral_cos_sq_lower hfreq16
        _ = ∫⁻ t in Tset, ‖g (t, p)‖ₑ ∂volume := by
            refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun t _ ↦ ?_
            dsimp [g, freq]
            rw [Real.eNorm_eq_ofReal_abs, abs_mul,
              abs_of_nonneg (sq_nonneg (torusZeroDist _ : ℝ)⁻¹)]
    have hvol_S : volume (S n) = ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 5)) ^ 2) := by
      dsimp [S]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      have hsub : (1 / 2 : ℝ) ^ (n + 4) - (1 / 2 : ℝ) ^ (n + 5) = (1 / 2 : ℝ) ^ (n + 5) := by
        rw [pow_succ (1 / 2 : ℝ) (n + 4)]; ring
      rw [hsub, ← ENNReal.ofReal_mul (by positivity), sq]
    calc ENNReal.ofReal (1 / 1024 : ℝ)
        ≤ ENNReal.ofReal ((16 : ℝ) ^ n * ((1 / 2 : ℝ) ^ (n + 5)) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : ((1 / 2 : ℝ) ^ (n + 5)) ^ 2 = (1 / 4 : ℝ) ^ (n + 5) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4]
          have hsimp : (16 : ℝ) ^ n * (1 / 4 : ℝ) ^ (n + 5) = (1 / 1024 : ℝ) * (4 : ℝ) ^ n := by
            have h16 : (16 : ℝ) ^ n = (4 : ℝ) ^ n * (4 : ℝ) ^ n := by
              rw [show (16 : ℝ) ^ n = ((4 : ℝ) * 4) ^ n by norm_num, mul_pow]
            have h14 : (1 / 4 : ℝ) ^ (n + 5) = (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ n := by
              rw [pow_add]; norm_num; ring
            have hcan : (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = 1 := by
              rw [← mul_pow]; norm_num
            rw [h16, h14]
            linear_combination (1 / 1024 : ℝ) * (4 : ℝ) ^ n * hcan
          rw [hsimp]
          have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          linarith
      _ = ENNReal.ofReal ((16 : ℝ) ^ n) * volume (S n) := by
          rw [hvol_S, ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ _ in S n, ENNReal.ofReal ((16 : ℝ) ^ n) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ p in S n, (∫⁻ t in Tset, ‖g (t, p)‖ₑ ∂volume) ∂volume :=
          setLIntegral_mono' (isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet) hp_bound
  have htsum : (∑' _ : ℕ, ENNReal.ofReal (1 / 1024 : ℝ)) ≤
      ∫⁻ w, ‖flowScalarLieDeriv catVectorField catOscPotential (proj3 w)‖ₑ
        ∂((volume.restrict Tset).prod (volume.restrict Qset)) := by
    calc (∑' _ : ℕ, ENNReal.ofReal (1 / 1024 : ℝ))
        ≤ ∑' n : ℕ, ∫⁻ w in Tset ×ˢ S n,
            ‖flowScalarLieDeriv catVectorField catOscPotential (proj3 w)‖ₑ
              ∂((volume.restrict Tset).prod (volume.restrict Qset)) :=
          tsum_le_tsum hslice
      _ = ∫⁻ w in ⋃ n : ℕ, Tset ×ˢ S n,
            ‖flowScalarLieDeriv catVectorField catOscPotential (proj3 w)‖ₑ
              ∂((volume.restrict Tset).prod (volume.restrict Qset)) :=
          (lintegral_iUnion hmeas_S hS_disj _).symm
      _ ≤ ∫⁻ w, ‖flowScalarLieDeriv catVectorField catOscPotential (proj3 w)‖ₑ
            ∂((volume.restrict Tset).prod (volume.restrict Qset)) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne', top_le_iff]
    at htsum
  rw [htsum] at hfin
  exact lt_irrefl ⊤ hfin

/-- Smooth gauge-rescaled covariant Lyapunov field `exp(catOscPotential z) • catUnstableField z` on
`CatSuspension`. -/
def catGaugeCounterField (z : CatSuspension) : TangentSpace CatModel z :=
  Real.exp (catOscPotential z) • catUnstableField z

/-- Definitional formula for `catGaugeCounterField`. -/
theorem catGaugeCounterField_def (z : CatSuspension) :
    catGaugeCounterField z = Real.exp (catOscPotential z) • catUnstableField z := by rfl

/-- Norm of `catGaugeCounterField z` equals `exp(catOscPotential z)` on `CatSuspension`. -/
@[simp, grind =]
theorem norm_catGaugeCounterField (z : CatSuspension) :
    ‖catGaugeCounterField z‖ = Real.exp (catOscPotential z) := by
  rw [catGaugeCounterField_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_catUnstableField, mul_one]

/-- Smoothness of `catGaugeCounterField` on `catNonzeroDomain`. -/
theorem contMDiffOn_catGaugeCounterField :
    ContMDiffOn CatModel CatModel.tangent ∞ (T% catGaugeCounterField) catNonzeroDomain :=
  (Real.contDiff_exp.contMDiff.comp_contMDiffOn contMDiffOn_catOscPotential).smul_section
    contMDiff_catUnstableField.contMDiffOn

/-- `catGaugeCounterField` is a covariant Lyapunov field on `catNonzeroDomain` with nondegenerate
exponent `catLyapunovExp > 0`. -/
theorem isCovariantLyapunovField_catGaugeCounterField :
    IsCovariantLyapunovField CatModel catVectorField catNonzeroDomain
      catGaugeCounterField catLyapunovExp := by
  let _ : IsManifold CatModel (1 + 1) CatSuspension := IsManifold.of_le (n := ∞) (by simp)
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_catNonzeroDomain, contMDiffOn_catGaugeCounterField.continuousOn, ?_,
      fun z _ ↦ (isCovariantLyapunovVector_catUnstableField z).smul (Real.exp_ne_zero _)⟩
  exact contDiff_norm_flowOf_of_contMDiffOn (contMDiff_catVectorField.of_le (by simp))
    isCompleteVectorField_catVectorField isFlowInvariant_catNonzeroDomain isOpen_catNonzeroDomain
    subset_rfl (contMDiffOn_catGaugeCounterField.of_le (by simp)) fun z _ ↦ by
      intro h0
      have hn := norm_catGaugeCounterField z
      rw [h0, norm_zero] at hn
      exact (Real.exp_pos _).ne hn

/-- Integrability of `z ↦ Real.log ‖catGaugeCounterField z‖` under `catMeasure`. -/
theorem integrable_log_norm_catGaugeCounterField :
    Integrable (fun z : CatSuspension ↦ Real.log ‖catGaugeCounterField z‖) catMeasure := by
  simpa [norm_catGaugeCounterField, Real.log_exp] using integrable_catOscPotential

/-- Explicit flow Lie derivative of `catGaugeCounterField` at every `z ∈ catNonzeroDomain`. -/
theorem hasFlowLieDerivAt_catGaugeCounterField {z : CatSuspension} (hz : z ∈ catNonzeroDomain) :
    HasFlowLieDerivAt CatModel catVectorField catGaugeCounterField z
      (-(catLyapunovExp - flowScalarLieDeriv catVectorField catOscPotential z) •
        catGaugeCounterField z) := by
  have hu : HasFlowLieDerivAt CatModel catVectorField catUnstableField z
      (-catLyapunovExp • catUnstableField z) := by
    rw [← mlieBracket_catVectorField_catUnstableField]
    exact hasFlowLieDerivAt_mlieBracket (contMDiff_catVectorField.of_le (by simp))
      ((contMDiff_catUnstableField z).mdifferentiableAt (by simp))
  have hφ_at : ContMDiffAt CatModel 𝓘(ℝ) 1 catOscPotential z :=
    (contMDiffOn_catOscPotential.of_le (by simp)).contMDiffAt
      (isOpen_catNonzeroDomain.mem_nhds hz)
  have hflow_at : ContMDiffAt 𝓘(ℝ) CatModel 1 (fun t : ℝ ↦ TauCeti.flowOf catVectorField t z) 0 :=
    TauCeti.contMDiffAt_flowOf_comp le_rfl (contMDiff_catVectorField.of_le (by simp))
      contMDiffAt_id contMDiffAt_const (isCompleteVectorField_catVectorField.mem_flowDomain 0 z)
  have hcomp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1
      (catOscPotential ∘ fun t : ℝ ↦ TauCeti.flowOf catVectorField t z) 0 :=
    (by rw [TauCeti.flowOf_zero]; exact hφ_at :
      ContMDiffAt CatModel 𝓘(ℝ) 1 catOscPotential (TauCeti.flowOf catVectorField 0 z)).comp 0
        hflow_at
  have hφ_diff : DifferentiableAt ℝ (fun t : ℝ ↦ catOscPotential
      (TauCeti.flowOf catVectorField t z)) 0 :=
    (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt one_ne_zero
  exact hasFlowLieDerivAt_exp_smul_gauge (b := fun _ ↦ catLyapunovExp) hu hφ_diff

/-- Compact counterexample on `CatSuspension` over the full-measure proper open domain
`catNonzeroDomain`: `ln ‖catGaugeCounterField‖` is bounded and integrable, yet every scalar field
`b` satisfying `(𝓛_F v)_z = -b(z) v(z)` on `catNonzeroDomain` fails to be
`catMeasure`-integrable. -/
theorem not_integrable_of_hasFlowLieDerivAt_catGaugeCounterField {b : CatSuspension → ℝ}
    (hb : ∀ z ∈ catNonzeroDomain,
      HasFlowLieDerivAt CatModel catVectorField catGaugeCounterField z
        (-b z • catGaugeCounterField z)) :
    ¬ Integrable b catMeasure := by
  intro hint_b
  have hne (z : CatSuspension) : catGaugeCounterField z ≠ 0 := by
    intro h0
    have hn := norm_catGaugeCounterField z
    rw [h0, norm_zero] at hn
    exact (Real.exp_pos _).ne hn
  have hpt : ∀ z ∈ catNonzeroDomain,
      catLyapunovExp - b z = flowScalarLieDeriv catVectorField catOscPotential z := by
    intro z hz
    have heq := (hb z hz).unique (hasFlowLieDerivAt_catGaugeCounterField hz)
    have hsc : -b z = -(catLyapunovExp - flowScalarLieDeriv catVectorField catOscPotential z) :=
      smul_left_injective ℝ (hne z) heq
    linarith
  have hae_mem : ∀ᵐ z ∂catMeasure, z ∈ catNonzeroDomain :=
    ae_iff.mpr (by simp [catNonzeroDomain])
  have hae : (fun z ↦ catLyapunovExp - b z) =ᵐ[catMeasure]
      flowScalarLieDeriv catVectorField catOscPotential :=
    hae_mem.mono fun z hz ↦ hpt z hz
  exact not_integrable_flowScalarLieDeriv_catOscPotential
    (((integrable_const catLyapunovExp).sub hint_b).congr hae)

end Papers.arxiv_2301_12543
