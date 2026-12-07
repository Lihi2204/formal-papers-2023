module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12543.Counterexamples
public import Papers.arxiv_2301_12543.NormalizedField
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Involutive

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Counterexamples for Metric-Integral and Direct Foliation Hypotheses

Smooth Riemannian manifold counterexamples documenting the missing hypotheses of Propositions 6.2
and 7.1 of Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v3`
(`lyapunov.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12543.CatNonzeroConf`, `Papers.arxiv_2301_12543.catConfMeasure`,
  `Papers.arxiv_2301_12543.catConfField`, `Papers.arxiv_2301_12543.catConfUnstableField`,
  `Papers.arxiv_2301_12543.not_integrable_metricLieDeriv_div_catConfUnstableField`,
  `Papers.arxiv_2301_12543.integral_metricLieDeriv_div_catConfUnstableField_ne`: noncompact
  conformally rescaled domain where the Rayleigh quotient of Proposition 6.2 fails to be integrable
  and its Bochner integral differs from `catLyapunovExp`.
* `Papers.arxiv_2301_12543.Euc3`, `Papers.arxiv_2301_12543.degExpField`,
  `Papers.arxiv_2301_12543.degExpCLF`, `Papers.arxiv_2301_12543.degExpDistribution`,
  `Papers.arxiv_2301_12543.not_isInvolutiveDistribution_degExpDistribution`,
  `Papers.arxiv_2301_12543.not_forall_exists_integralManifold_degExpDistribution`: smooth
  complete flow on `ℝ³` with a smooth degenerate covariant Lyapunov field spanning a
  non-involutive rank-two distribution admitting no foliation or integral manifolds.

## Source correspondence

* Section 6, Proposition 6.2 (Eq. (46), lines 1209–1222 of
  `arXiv:2301.12543v3`).
* Section 7, Proposition 7.1 (lines 1413–1421 of
  `arXiv:2301.12543v3`).

## Formalization notes

See `Papers/arxiv_2301_12543/README.md` (`## Formalization Notes`) for the omitted integrability
hypothesis on noncompact manifolds in Proposition 6.2 and the omitted nondegeneracy hypothesis in
Proposition 7.1 of `arXiv:2301.12543v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology
open scoped Papers.arxiv_2301_12543

/-! ### 1. Counterexample A — Prop 6.2 noncompact integrability failure -/

section CounterexampleA

local instance instIsManifoldCatSuspensionOneMetric : IsManifold CatModel 1 CatSuspension :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Open invariant full-measure domain `catNonzeroDomain` as a `TopologicalSpace.Opens`. -/
def catNonzeroOpen : TopologicalSpace.Opens CatSuspension :=
  ⟨catNonzeroDomain, isOpen_catNonzeroDomain⟩

local instance instIsManifoldCatNonzeroOpenOne : IsManifold CatModel 1 catNonzeroOpen :=
  IsManifold.of_le (n := ∞) (by simp)

private lemma contMDiff_catConfFactor :
    ContMDiff CatModel 𝓘(ℝ) ∞ (fun z : catNonzeroOpen ↦ Real.exp (2 * catOscPotential z.1)) :=
  Real.contDiff_exp.contMDiff.comp
    (contMDiff_const.mul (contMDiffOn_catOscPotential.comp_contMDiff contMDiff_subtype_val
      fun z ↦ z.2))

/-- Conformally rescaled smooth Riemannian metric `exp(2 * catOscPotential) • g` on
`catNonzeroOpen`. -/
def catConfMetric :
    Bundle.ContMDiffRiemannianMetric CatModel ∞ (ℝ × (ℝ × ℝ))
      (fun z : catNonzeroOpen ↦ TangentSpace CatModel z) :=
  (TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := CatModel) (n := ∞) catNonzeroOpen).rescale
    (fun z ↦ Real.exp (2 * catOscPotential z.1)) contMDiff_catConfFactor (fun _ ↦ Real.exp_pos _)

/-- Noncompact smooth Riemannian manifold `(catNonzeroOpen, catConfMetric)`. -/
abbrev CatNonzeroConf : Type := TauCeti.WithMetric catConfMetric

/-- Hausdorff separation on `CatNonzeroConf`. -/
theorem catNonzeroConf_t2Space : T2Space CatNonzeroConf :=
  (TauCeti.WithMetric.homeomorph catConfMetric).symm.t2Space

/-- Scoped Hausdorff instance on `CatNonzeroConf`. -/
scoped instance instT2SpaceCatNonzeroConf : T2Space CatNonzeroConf := catNonzeroConf_t2Space

/-- Boundaryless manifold structure on `CatNonzeroConf`. -/
theorem catNonzeroConf_boundaryless : BoundarylessManifold CatModel CatNonzeroConf := by
  have _ : BoundarylessManifold CatModel catNonzeroOpen :=
    ((TauCeti.SmoothEmbedding.ofOpens (I := CatModel) (n := ∞)
      catNonzeroOpen).isLocalDiffeomorph (by simp) (by simp)).boundarylessManifold (by simp)
  exact (TauCeti.WithMetric.diffeomorph catConfMetric ∞).symm.boundarylessManifold (by simp)

/-- Scoped boundaryless instance on `CatNonzeroConf`. -/
scoped instance instBoundarylessManifoldCatNonzeroConf :
    BoundarylessManifold CatModel CatNonzeroConf :=
  catNonzeroConf_boundaryless

/-- Scoped `C^1` manifold instance on `CatNonzeroConf`. -/
scoped instance instIsManifoldCatNonzeroConfOne : IsManifold CatModel 1 CatNonzeroConf :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Scoped `C^2` manifold instance on `CatNonzeroConf`. -/
scoped instance instIsManifoldCatNonzeroConfTwo : IsManifold CatModel 2 CatNonzeroConf :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Scoped `C^(minSmoothness ℝ 2)` manifold instance on `CatNonzeroConf`. -/
scoped instance instIsManifoldCatNonzeroConfMinSmoothness :
    IsManifold CatModel (minSmoothness ℝ 2) CatNonzeroConf :=
  IsManifold.of_le (n := ∞) (by simp)

/-- `CatNonzeroConf` is noncompact: `catNonzeroOpen` is proper, open, and nonempty in connected
Hausdorff `CatSuspension`, so it cannot be compact. -/
theorem not_compactSpace_catNonzeroConf : ¬ CompactSpace CatNonzeroConf := by
  intro hcomp
  have hcomp_open : CompactSpace catNonzeroOpen :=
    (TauCeti.WithMetric.homeomorph catConfMetric).symm.isClosedEmbedding.compactSpace
  have hclosed : IsClosed catNonzeroDomain :=
    (isCompact_iff_compactSpace.mpr hcomp_open).isClosed
  have hclopen : IsClopen catNonzeroDomain := ⟨hclosed, isOpen_catNonzeroDomain⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · have hmem : catMk 0 ((1 / 2 : ℝ), 0) ∈ catNonzeroDomain := by
      rw [mem_catNonzeroDomain_iff, catMk_mem_catZeroOrbitSet_iff]
      intro h0
      have hc := congrArg (fun p : CatTorus ↦ unitCircleCos p.1) h0
      simp only [unitCircleCos_coe, unitCircleCos_zero,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi] at hc
      norm_num at hc
    rw [hemp] at hmem
    exact hmem
  · have hmem : catMk 0 (0, 0) ∈ catZeroOrbitSet :=
      (catMk_mem_catZeroOrbitSet_iff 0 (0, 0)).mpr rfl
    have hnot : catMk 0 (0, 0) ∈ catNonzeroDomain := huniv ▸ mem_univ _
    rw [mem_catNonzeroDomain_iff] at hnot
    exact hnot hmem

/-- Open smooth inclusion `CatNonzeroConf → CatSuspension`. -/
def catConfInc : CatNonzeroConf → CatSuspension := fun z ↦ (z.ofWithMetric : CatSuspension)

/-- Definitional formula for `catConfInc`. -/
theorem catConfInc_def (z : CatNonzeroConf) :
    catConfInc z = (z.ofWithMetric : CatSuspension) := by rfl

/-- `catConfInc` is an open embedding into `CatSuspension`. -/
theorem isOpenEmbedding_catConfInc : Topology.IsOpenEmbedding catConfInc := by
  rw [show catConfInc = Subtype.val ∘ ⇑(TauCeti.WithMetric.homeomorph catConfMetric) by
    funext z; simp [catConfInc]]
  exact isOpen_catNonzeroDomain.isOpenEmbedding_subtypeVal.comp
    (TauCeti.WithMetric.homeomorph catConfMetric).isOpenEmbedding

/-- `catConfInc` is a measurable embedding into `CatSuspension`. -/
theorem measurableEmbedding_catConfInc : MeasurableEmbedding catConfInc :=
  isOpenEmbedding_catConfInc.measurableEmbedding

/-- Smoothness of `catConfInc : CatNonzeroConf → CatSuspension`. -/
theorem contMDiff_catConfInc : ContMDiff CatModel CatModel ∞ catConfInc :=
  contMDiff_subtype_val.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := catConfMetric))

/-- `catConfInc` is a smooth local diffeomorphism onto `catNonzeroDomain`. -/
theorem isLocalDiffeomorph_catConfInc : IsLocalDiffeomorph CatModel CatModel ∞ catConfInc := by
  have hval : IsLocalDiffeomorph CatModel CatModel ∞
      (Subtype.val : catNonzeroOpen → CatSuspension) := by
    rw [← TauCeti.SmoothEmbedding.coe_ofOpens (I := CatModel) (n := ∞) catNonzeroOpen]
    exact (TauCeti.SmoothEmbedding.ofOpens (I := CatModel) (n := ∞)
      catNonzeroOpen).isLocalDiffeomorph (by simp) (by simp)
  have hof : IsLocalDiffeomorph CatModel CatModel ∞
      (TauCeti.WithMetric.ofWithMetric : CatNonzeroConf → catNonzeroOpen) := by
    rw [← TauCeti.WithMetric.coe_diffeomorph (g := catConfMetric) ∞]
    exact (TauCeti.WithMetric.diffeomorph catConfMetric ∞).isLocalDiffeomorph
  intro z
  exact (hof z).comp _ _ (hval z.ofWithMetric)

/-- Differential of `catConfInc` at `z : CatNonzeroConf`. -/
theorem mfderiv_catConfInc (z : CatNonzeroConf) :
    mfderiv CatModel CatModel catConfInc z =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel)
        z.ofWithMetric).toContinuousLinearMap := by
  have h1 : MDifferentiableAt CatModel CatModel (Subtype.val : catNonzeroOpen → CatSuspension)
      z.ofWithMetric := contMDiff_subtype_val.mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt CatModel CatModel
      (TauCeti.WithMetric.ofWithMetric : CatNonzeroConf → catNonzeroOpen) z :=
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := catConfMetric) z).mdifferentiableAt
  ext v
  change mfderiv CatModel CatModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) z v = _
  rw [mfderiv_comp_apply z h1 h2 v, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.Manifold.mfderiv_subtype_val]
  rfl

private lemma mfderiv_catConfInc_injective (z : CatNonzeroConf) :
    Injective (mfderiv CatModel CatModel catConfInc z) := by
  rw [mfderiv_catConfInc]
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) z.ofWithMetric).injective

private lemma range_catConfInc : range catConfInc = catNonzeroDomain := by
  ext x
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.ofWithMetric.2, fun hx ↦ ?_⟩
  exact ⟨TauCeti.WithMetric.toWithMetric catConfMetric ⟨x, hx⟩, rfl⟩

/-- Pullback probability measure `Measure.comap catConfInc catMeasure` on `CatNonzeroConf`. -/
def catConfMeasure : Measure CatNonzeroConf :=
  Measure.comap catConfInc catMeasure

/-- `catConfInc` pushes `catConfMeasure` forward to `catMeasure`. -/
theorem measurePreserving_catConfInc :
    MeasurePreserving catConfInc catConfMeasure catMeasure := by
  refine ⟨measurableEmbedding_catConfInc.measurable, ?_⟩
  rw [catConfMeasure, measurableEmbedding_catConfInc.map_comap, range_catConfInc]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr catMeasure_compl_catNonzeroDomain)

/-- `catConfMeasure` is a probability measure on `CatNonzeroConf`. -/
theorem isProbabilityMeasure_catConfMeasure : IsProbabilityMeasure catConfMeasure :=
  ⟨by
    have h1 := measurePreserving_catConfInc.measure_preimage MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ, catMeasure_univ] using h1⟩

/-- Scoped probability-measure instance for `catConfMeasure`. -/
scoped instance instIsProbabilityMeasureCatConfMeasure : IsProbabilityMeasure catConfMeasure :=
  isProbabilityMeasure_catConfMeasure

/-- `catConfMeasure` assigns positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_catConfMeasure : catConfMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [catConfMeasure, measurableEmbedding_catConfInc.comap_apply]
  exact (isOpenEmbedding_catConfInc.isOpenMap U hU).measure_ne_zero catMeasure (hne.image _)

private def catConfPullbackField (V : (x : CatSuspension) → TangentSpace CatModel x)
    (z : CatNonzeroConf) : TangentSpace CatModel z :=
  mfderiv CatModel CatModel (TauCeti.WithMetric.toWithMetric catConfMetric) z.ofWithMetric
    ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) z.ofWithMetric).symm
      (V (catConfInc z)))

private lemma mfderiv_catConfInc_catConfPullbackField
    (V : (x : CatSuspension) → TangentSpace CatModel x) (z : CatNonzeroConf) :
    mfderiv CatModel CatModel catConfInc z (catConfPullbackField V z) = V (catConfInc z) := by
  rw [mfderiv_catConfInc, catConfPullbackField, TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel)
    z.ofWithMetric).apply_symm_apply _

private lemma contMDiff_catConfPullbackField
    {V : (x : CatSuspension) → TangentSpace CatModel x}
    (hV : ContMDiff CatModel CatModel.tangent ∞ (T% V)) :
    ContMDiff CatModel CatModel.tangent ∞ (T% (catConfPullbackField V)) := by
  intro z₀
  have hinj : (mfderiv CatModel CatModel catConfInc z₀).HasLeftInverse := by
    rw [mfderiv_catConfInc]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel)
      z₀.ofWithMetric).hasLeftInverse
  refine ContMDiffAt.vectorField_of_mfderiv (contMDiff_catConfInc z₀) (by simp) hinj ?_
  have hcomp :
      (fun z : CatNonzeroConf ↦ (⟨catConfInc z,
        mfderiv CatModel CatModel catConfInc z (catConfPullbackField V z)⟩ :
          TangentBundle CatModel CatSuspension)) = (T% V) ∘ catConfInc := by
    funext z
    dsimp only [Function.comp_apply]
    rw [mfderiv_catConfInc_catConfPullbackField]
  rw [hcomp]
  exact (hV (catConfInc z₀)).comp z₀ (contMDiff_catConfInc z₀)

/-- Smooth suspension vector field pulled back to `CatNonzeroConf`. -/
def catConfField : (z : CatNonzeroConf) → TangentSpace CatModel z :=
  catConfPullbackField catVectorField

/-- Smooth unstable covariant Lyapunov field pulled back to `CatNonzeroConf`. -/
def catConfUnstableField : (z : CatNonzeroConf) → TangentSpace CatModel z :=
  catConfPullbackField catUnstableField

/-- Smoothness of `catConfField` on `CatNonzeroConf`. -/
theorem contMDiff_catConfField : ContMDiff CatModel CatModel.tangent ∞ (T% catConfField) :=
  contMDiff_catConfPullbackField contMDiff_catVectorField

/-- Smoothness of `catConfUnstableField` on `CatNonzeroConf`. -/
theorem contMDiff_catConfUnstableField :
    ContMDiff CatModel CatModel.tangent ∞ (T% catConfUnstableField) :=
  contMDiff_catConfPullbackField contMDiff_catUnstableField

private def catConfOrbit (z : CatNonzeroConf) (t : ℝ) : CatNonzeroConf :=
  TauCeti.WithMetric.toWithMetric catConfMetric
    ⟨TauCeti.flowOf catVectorField t (catConfInc z),
      isFlowInvariant_iff.mp isFlowInvariant_catNonzeroDomain _ z.ofWithMetric.2 t⟩

private lemma isMIntegralCurve_catConfOrbit (z : CatNonzeroConf) :
    IsMIntegralCurve (catConfOrbit z) catConfField := by
  have hcomp_eq : catConfInc ∘ catConfOrbit z =
      fun t : ℝ ↦ TauCeti.flowOf catVectorField t (catConfInc z) := funext fun _ ↦ rfl
  have hflow_mdiff : ContMDiff 𝓘(ℝ) CatModel ∞
      (fun t : ℝ ↦ TauCeti.flowOf catVectorField t (catConfInc z)) := fun t ↦
    TauCeti.contMDiffAt_flowOf_comp (n := (⊤ : ℕ∞)) le_top contMDiff_catVectorField
      contMDiffAt_id contMDiffAt_const (isCompleteVectorField_catVectorField.mem_flowDomain t _)
  have hcont : Continuous (catConfOrbit z) := by
    rw [isOpenEmbedding_catConfInc.isInducing.continuous_iff, hcomp_eq]
    exact hflow_mdiff.continuous
  have hmdiff : ContMDiff 𝓘(ℝ) CatModel ∞ (catConfOrbit z) :=
    ContMDiff.of_comp_isLocalDiffeomorph isLocalDiffeomorph_catConfInc hcont
      (hcomp_eq ▸ hflow_mdiff)
  intro t
  refine ((hmdiff t).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
    (ContinuousLinearMap.ext fun a ↦ mfderiv_catConfInc_injective (catConfOrbit z t) ?_)
  have h1 := mfderiv_comp_apply t
    ((contMDiff_catConfInc (catConfOrbit z t)).mdifferentiableAt (by simp))
    ((hmdiff t).mdifferentiableAt (by simp)) a
  have hdom : {s | (s, catConfInc z) ∈ TauCeti.flowDomain catVectorField} ∈ 𝓝 t := by
    rw [show {s | (s, catConfInc z) ∈ TauCeti.flowDomain catVectorField} = univ from
      eq_univ_iff_forall.mpr fun s ↦ isCompleteVectorField_catVectorField.mem_flowDomain s _]
    exact Filter.univ_mem
  have hflow_curve :=
    ((TauCeti.isMIntegralCurveOn_flowOf (contMDiff_catVectorField.of_le (by simp))
      (catConfInc z)).isMIntegralCurveAt hdom).hasMFDerivAt
  have hval : mfderiv 𝓘(ℝ) CatModel (catConfInc ∘ catConfOrbit z) t a =
      (NormedSpace.fromTangentSpace t a) •
        catVectorField (TauCeti.flowOf catVectorField t (catConfInc z)) := by
    have hfun := DFunLike.congr_fun hflow_curve.mfderiv a
    have hcomp_deriv : mfderiv 𝓘(ℝ) CatModel (catConfInc ∘ catConfOrbit z) t a =
        mfderiv 𝓘(ℝ) CatModel (fun s ↦ TauCeti.flowOf catVectorField s (catConfInc z)) t a :=
      congrArg (fun f : ℝ → CatSuspension ↦ mfderiv 𝓘(ℝ) CatModel f t a) hcomp_eq
    rw [hcomp_deriv, hfun]
    change (1 : ℝ →L[ℝ] ℝ).smulRight
      (catVectorField (TauCeti.flowOf catVectorField t (catConfInc z)))
      (NormedSpace.fromTangentSpace t a) = _
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  have hrhs : mfderiv CatModel CatModel catConfInc (catConfOrbit z t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (catConfField (catConfOrbit z t))) a) =
      (NormedSpace.fromTangentSpace t a) •
        catVectorField (TauCeti.flowOf catVectorField t (catConfInc z)) := by
    change mfderiv CatModel CatModel catConfInc (catConfOrbit z t)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (catConfField (catConfOrbit z t))
        (NormedSpace.fromTangentSpace t a)) = _
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, map_smul,
      catConfField, mfderiv_catConfInc_catConfPullbackField]
    rfl
  exact h1.symm.trans (hval.trans hrhs.symm)

/-- Completeness of `catConfField` on `CatNonzeroConf`. -/
theorem isCompleteVectorField_catConfField : TauCeti.IsCompleteVectorField catConfField :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun z ↦
    ⟨catConfOrbit z, by
      apply isOpenEmbedding_catConfInc.injective
      change TauCeti.flowOf catVectorField 0 (catConfInc z) = catConfInc z
      exact TauCeti.flowOf_zero _ _, isMIntegralCurve_catConfOrbit z⟩

/-- `catConfInc` intertwines the flows of `catConfField` and `catVectorField`. -/
theorem catConfInc_flowOf (t : ℝ) (z : CatNonzeroConf) :
    catConfInc (TauCeti.flowOf catConfField t z) =
      TauCeti.flowOf catVectorField t (catConfInc z) := by
  have hf := TauCeti.flowOf_eq_of_isMIntegralCurve (contMDiff_catConfField.of_le (by simp))
    (isMIntegralCurve_catConfOrbit z) t
  change TauCeti.flowOf catConfField t (catConfOrbit z 0) = catConfOrbit z t at hf
  have hz0 : catConfOrbit z 0 = z := by
    apply isOpenEmbedding_catConfInc.injective
    change TauCeti.flowOf catVectorField 0 (catConfInc z) = catConfInc z
    exact TauCeti.flowOf_zero catVectorField (catConfInc z)
  rw [hz0] at hf
  rw [hf]
  rfl

/-- Measure preservation of `TauCeti.flowOf catConfField t` for `catConfMeasure`. -/
theorem measurePreserving_flowOf_catConfField (t : ℝ) :
    MeasurePreserving (TauCeti.flowOf catConfField t) catConfMeasure catConfMeasure := by
  have hmeas : Measurable (TauCeti.flowOf catConfField t) :=
    (contMDiff_flowOf (contMDiff_catConfField.of_le (by simp))
      isCompleteVectorField_catConfField t).continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, catConfMeasure, measurableEmbedding_catConfInc.comap_apply,
    measurableEmbedding_catConfInc.comap_apply]
  have him : catConfInc '' (TauCeti.flowOf catConfField t ⁻¹' s) =
      TauCeti.flowOf catVectorField t ⁻¹' (catConfInc '' s) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨TauCeti.flowOf catConfField t y, hy, catConfInc_flowOf t y⟩
    · rintro ⟨a, ha, hfa⟩
      have hx_dom : x ∈ catNonzeroDomain := by
        have ha_dom : TauCeti.flowOf catVectorField t x ∈ catNonzeroDomain :=
          hfa ▸ a.ofWithMetric.2
        exact (isFlowInvariant_catNonzeroDomain.mem_flowOf_iff
          (contMDiff_catVectorField.of_le (by simp)) isCompleteVectorField_catVectorField x t).mp
          ha_dom
      obtain ⟨y, rfl⟩ := range_catConfInc.symm ▸ hx_dom
      refine ⟨y, ?_, rfl⟩
      have hinj := isOpenEmbedding_catConfInc.injective
      change TauCeti.flowOf catConfField t y ∈ s
      rwa [← hinj (hfa.trans (catConfInc_flowOf t y).symm)]
  rw [him]
  exact (measurePreserving_flowOf_catVectorField t).measure_preimage
    (measurableEmbedding_catConfInc.measurableSet_image.mpr hs).nullMeasurableSet

/-- Ergodicity of the flow of `catConfField` with respect to `catConfMeasure`. -/
theorem isErgodicSemiflow_flowOf_catConfField :
    MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf catConfField) catConfMeasure := by
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hinv
  let B : Set CatSuspension := catConfInc '' A
  have hB_meas : MeasurableSet B := measurableEmbedding_catConfInc.measurableSet_image.mpr hA
  have hB_inv : ∀ t : ℝ, 0 ≤ t → TauCeti.flowOf catVectorField t ⁻¹' B = B := by
    intro t ht
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with ⟨a, ha, hfa⟩
      have hx_dom : x ∈ catNonzeroDomain := by
        have ha_dom : TauCeti.flowOf catVectorField t x ∈ catNonzeroDomain :=
          hfa ▸ a.ofWithMetric.2
        exact (isFlowInvariant_catNonzeroDomain.mem_flowOf_iff
          (contMDiff_catVectorField.of_le (by simp)) isCompleteVectorField_catVectorField x t).mp
          ha_dom
      obtain ⟨y, rfl⟩ := range_catConfInc.symm ▸ hx_dom
      refine ⟨y, ?_, rfl⟩
      have hy_pre : y ∈ TauCeti.flowOf catConfField t ⁻¹' A := by
        change TauCeti.flowOf catConfField t y ∈ A
        rwa [← isOpenEmbedding_catConfInc.injective (hfa.trans (catConfInc_flowOf t y).symm)]
      rwa [hinv t ht] at hy_pre
    · rcases hx with ⟨y, hy, rfl⟩
      rw [mem_preimage, ← catConfInc_flowOf t y]
      refine ⟨TauCeti.flowOf catConfField t y, ?_, rfl⟩
      change y ∈ TauCeti.flowOf catConfField t ⁻¹' A
      rwa [hinv t ht]
  rcases (MeasureTheory.isErgodicSemiflow_iff.mp isErgodicSemiflow_flowOf_catVectorField)
      hB_meas hB_inv with h0 | h0c
  · left
    rw [catConfMeasure, measurableEmbedding_catConfInc.comap_apply]
    exact h0
  · right
    rw [catConfMeasure, measurableEmbedding_catConfInc.comap_apply]
    have hsub : catConfInc '' Aᶜ ⊆ Bᶜ := by
      rintro x ⟨y, hy, rfl⟩ ⟨a, ha, hya⟩
      exact hy (isOpenEmbedding_catConfInc.injective hya ▸ ha)
    exact measure_mono_null hsub h0c

private lemma norm_catNonzeroConf (z : CatNonzeroConf) (u : TangentSpace CatModel z) :
    ‖u‖ = Real.exp (catOscPotential (catConfInc z)) *
      ‖mfderiv CatModel CatModel catConfInc z u‖ := by
  have hsub : mfderiv CatModel CatModel catConfInc z u =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) z.ofWithMetric
        (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric z u) := by
    rw [mfderiv_catConfInc, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  have hnorm_sub : ‖TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) z.ofWithMetric
      (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric z u)‖ =
      ‖mfderiv CatModel CatModel catConfInc z u‖ := by
    dsimp only [catConfInc]
    exact congrArg norm hsub.symm
  have hresc : ‖u‖ ^ 2 = Real.exp (2 * catOscPotential (catConfInc z)) *
      (TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := CatModel) (n := ∞)
        catNonzeroOpen).inner z.ofWithMetric
        (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric z u)
        (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric z u) := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def]
    dsimp only [catConfMetric]
    exact Bundle.ContMDiffRiemannianMetric.rescale_inner _ _ _ _ z.ofWithMetric _ _
  have hopen : (TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := CatModel) (n := ∞)
      catNonzeroOpen).inner z.ofWithMetric
      (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric z u)
      (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric z u) =
      ‖mfderiv CatModel CatModel catConfInc z u‖ ^ 2 := by
    rw [TauCeti.Manifold.contMDiffRiemannianMetricOpen_inner]
    change inner ℝ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) z.ofWithMetric
        (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric z u))
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) z.ofWithMetric
        (mfderiv CatModel CatModel TauCeti.WithMetric.ofWithMetric z u)) =
      ‖mfderiv CatModel CatModel catConfInc z u‖ ^ 2
    rw [real_inner_self_eq_norm_sq, hnorm_sub]
  have hexp_sq : Real.exp (2 * catOscPotential (catConfInc z)) =
      Real.exp (catOscPotential (catConfInc z)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hsq : ‖u‖ ^ 2 = (Real.exp (catOscPotential (catConfInc z)) *
      ‖mfderiv CatModel CatModel catConfInc z u‖) ^ 2 := by
    rw [hresc, hopen, hexp_sq, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg u)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp hsq

/-- Pointwise norm `‖catConfUnstableField z‖ = exp(catOscPotential (catConfInc z))` bounded in
`[exp (-1), exp 1]`. -/
@[simp]
theorem norm_catConfUnstableField (z : CatNonzeroConf) :
    ‖catConfUnstableField z‖ = Real.exp (catOscPotential (catConfInc z)) := by
  rw [norm_catNonzeroConf, catConfUnstableField, mfderiv_catConfInc_catConfPullbackField,
    norm_catUnstableField, mul_one]

private lemma isCovariantLyapunovVector_catConfInc_iff {z : CatNonzeroConf}
    {v : TangentSpace CatModel z} {lam : ℝ} :
    IsCovariantLyapunovVector CatModel catConfField z v lam ↔
      IsCovariantLyapunovVector CatModel catVectorField (catConfInc z)
        (mfderiv CatModel CatModel catConfInc z v) lam := by
  have hne_iff : v ≠ 0 ↔ mfderiv CatModel CatModel catConfInc z v ≠ 0 := by
    constructor
    · intro hv h0
      exact hv (mfderiv_catConfInc_injective z
        (h0.trans (mfderiv CatModel CatModel catConfInc z).map_zero.symm))
    · intro hv h0; apply hv; rw [h0, map_zero]
  have hmfd (t : ℝ) :
      mfderiv CatModel CatModel catConfInc (TauCeti.flowOf catConfField t z)
          (mfderiv CatModel CatModel (TauCeti.flowOf catConfField t) z v) =
        mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) (catConfInc z)
          (mfderiv CatModel CatModel catConfInc z v) := by
    have hcomp_eq : catConfInc ∘ TauCeti.flowOf catConfField t =
        TauCeti.flowOf catVectorField t ∘ catConfInc := funext (catConfInc_flowOf t)
    have hd_conf : MDifferentiableAt CatModel CatModel (TauCeti.flowOf catConfField t) z :=
      (mdifferentiable_flowOf (contMDiff_catConfField.of_le (by simp))
        isCompleteVectorField_catConfField t z)
    have hd_cat : MDifferentiableAt CatModel CatModel (TauCeti.flowOf catVectorField t)
        (catConfInc z) :=
      (mdifferentiable_flowOf (contMDiff_catVectorField.of_le (by simp))
        isCompleteVectorField_catVectorField t (catConfInc z))
    have hinc1 : MDifferentiableAt CatModel CatModel catConfInc (TauCeti.flowOf catConfField t z) :=
      (contMDiff_catConfInc _).mdifferentiableAt (by simp)
    have hinc2 : MDifferentiableAt CatModel CatModel catConfInc z :=
      (contMDiff_catConfInc _).mdifferentiableAt (by simp)
    have hc1 := mfderiv_comp_apply z hinc1 hd_conf v
    have hc2 := mfderiv_comp_apply z hd_cat hinc2 v
    rw [hcomp_eq] at hc1
    exact hc1.symm.trans hc2
  have hnorm_eq (t : ℝ) :
      ‖mfderiv CatModel CatModel catConfInc (TauCeti.flowOf catConfField t z)
          (mfderiv CatModel CatModel (TauCeti.flowOf catConfField t) z v)‖ =
        ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) (catConfInc z)
          (mfderiv CatModel CatModel catConfInc z v)‖ := by
    have htmp := hmfd t
    revert htmp
    generalize hp : TauCeti.flowOf catVectorField t (catConfInc z) = p
    rw [← catConfInc_flowOf t z] at hp
    subst hp
    exact congrArg norm
  have hdiff (hv : v ≠ 0) (t : ℝ) :
      Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catConfField t) z v‖ / t -
        Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) (catConfInc z)
          (mfderiv CatModel CatModel catConfInc z v)‖ / t =
        catOscPotential (catConfInc (TauCeti.flowOf catConfField t z)) / t := by
    have hmv : mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) (catConfInc z)
        (mfderiv CatModel CatModel catConfInc z v) ≠ 0 :=
      (mfderiv_flowOf_eq_zero_iff (contMDiff_catVectorField.of_le (by simp))
        isCompleteVectorField_catVectorField t (catConfInc z) _).not.mpr (hne_iff.mp hv)
    rw [norm_catNonzeroConf, hnorm_eq t,
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hmv), Real.log_exp, add_div,
      add_sub_cancel_right]
  have hsub_eq (hv : v ≠ 0) (t : ℝ) :
      Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catConfField t) z v‖ / t -
        catOscPotential (catConfInc (TauCeti.flowOf catConfField t z)) / t =
        Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) (catConfInc z)
          (mfderiv CatModel CatModel catConfInc z v)‖ / t :=
    sub_eq_iff_eq_add.mpr ((eq_add_of_sub_eq (hdiff hv t)).trans (add_comm _ _))
  have hadd_eq (hv : v ≠ 0) (t : ℝ) :
      Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField t) (catConfInc z)
          (mfderiv CatModel CatModel catConfInc z v)‖ / t +
        catOscPotential (catConfInc (TauCeti.flowOf catConfField t z)) / t =
        Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catConfField t) z v‖ / t :=
    ((eq_add_of_sub_eq (hdiff hv t)).trans (add_comm _ _)).symm
  have herr {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop) :
      Tendsto (fun t : ℝ ↦ catOscPotential (catConfInc (TauCeti.flowOf catConfField t z)) / t)
        l (𝓝 0) :=
    squeeze_zero_norm (fun t ↦ by
        rw [Real.norm_eq_abs, abs_div]
        exact div_le_div_of_nonneg_right (abs_catOscPotential_le_one _) (abs_nonneg t))
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hl)
  have hsub_tendsto {f g h : ℝ → ℝ} {l : Filter ℝ}
      (hf : Tendsto f l (𝓝 lam)) (hg : Tendsto g l (𝓝 0)) (heq : ∀ t, f t - g t = h t) :
      Tendsto h l (𝓝 lam) := by
    have hs := hf.sub hg
    rw [sub_zero] at hs
    exact hs.congr heq
  have hadd_tendsto {f g h : ℝ → ℝ} {l : Filter ℝ}
      (hf : Tendsto f l (𝓝 lam)) (hg : Tendsto g l (𝓝 0)) (heq : ∀ t, f t + g t = h t) :
      Tendsto h l (𝓝 lam) := by
    have ha := hf.add hg
    rw [add_zero] at ha
    exact ha.congr heq
  rw [isCovariantLyapunovVector_iff, isCovariantLyapunovVector_iff, hne_iff]
  refine ⟨fun ⟨hv, htop, hbot⟩ ↦ ⟨hv, ?_, ?_⟩, fun ⟨hv, htop, hbot⟩ ↦ ⟨hv, ?_, ?_⟩⟩
  · exact hsub_tendsto htop (herr tendsto_abs_atTop_atTop) (hsub_eq (hne_iff.mpr hv))
  · exact hsub_tendsto hbot (herr tendsto_abs_atBot_atTop) (hsub_eq (hne_iff.mpr hv))
  · exact hadd_tendsto htop (herr tendsto_abs_atTop_atTop) (hadd_eq (hne_iff.mpr hv))
  · exact hadd_tendsto hbot (herr tendsto_abs_atBot_atTop) (hadd_eq (hne_iff.mpr hv))

/-- `catConfUnstableField` is a smooth covariant Lyapunov field on `CatNonzeroConf` with
Lyapunov exponent `catLyapunovExp`. -/
theorem isCovariantLyapunovField_catConfUnstableField :
    IsCovariantLyapunovField CatModel catConfField univ catConfUnstableField catLyapunovExp := by
  have _ : IsManifold CatModel (1 + 1) CatNonzeroConf := IsManifold.of_le (n := ∞) (by simp)
  have hne (z : CatNonzeroConf) : catConfUnstableField z ≠ 0 := fun h0 ↦ by
    have hn := norm_catConfUnstableField z
    have hzero : ‖(0 : TangentSpace CatModel z)‖ = 0 := norm_zero
    rw [h0, hzero] at hn
    exact (Real.exp_pos _).ne hn
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ _, contMDiff_catConfUnstableField.continuous.continuousOn, ?_,
      fun z _ ↦ ?_⟩
  · exact contDiff_norm_flowOf_of_contMDiffOn (contMDiff_catConfField.of_le (by simp))
      isCompleteVectorField_catConfField (isFlowInvariant_univ _) isOpen_univ (subset_univ _)
      (contMDiff_catConfUnstableField.contMDiffOn.of_le (by simp)) (fun z _ ↦ hne z)
  · rw [isCovariantLyapunovVector_catConfInc_iff, catConfUnstableField,
      mfderiv_catConfInc_catConfPullbackField]
    exact isCovariantLyapunovVector_catUnstableField (catConfInc z)

/-- `catLyapunovExp` is a nondegenerate Lyapunov exponent of `catConfField` on `CatNonzeroConf`. -/
theorem isNondegenerateLyapunovExponentOn_catConfField :
    IsNondegenerateLyapunovExponentOn CatModel catConfField univ catLyapunovExp := by
  refine isNondegenerateLyapunovExponentOn_iff.mpr
    ⟨fun z _ ↦ ⟨catConfUnstableField z,
      isCovariantLyapunovField_catConfUnstableField.isCovariantLyapunovVector (mem_univ z)⟩,
      fun z _ u w hu hw ↦ ?_⟩
  rw [isCovariantLyapunovVector_catConfInc_iff] at hu hw
  obtain ⟨c, hc⟩ := (isNondegenerateLyapunovExponentOn_iff.mp
    isNondegenerateLyapunovExponentOn_catVectorField_univ).2 (catConfInc z) (mem_univ _) _ _ hu hw
  exact ⟨c, mfderiv_catConfInc_injective z (by rw [hc, map_smul])⟩

/-- Noncompact conformal counterexample: on `CatNonzeroConf`, `catConfUnstableField` is a
nondegenerate covariant Lyapunov field for a complete smooth ergodic probability-preserving flow,
yet its metric Lie-derivative Rayleigh quotient is not `catConfMeasure`-integrable. -/
theorem not_integrable_metricLieDeriv_div_catConfUnstableField :
    ¬ Integrable (fun z : CatNonzeroConf ↦
      metricLieDeriv CatModel catConfField z (catConfUnstableField z) (catConfUnstableField z) /
        (2 * ‖catConfUnstableField z‖ ^ 2)) catConfMeasure := by
  intro hint
  have hrel_F (z : CatNonzeroConf) :
      mfderiv CatModel CatModel catConfInc z (catConfField z) = catVectorField (catConfInc z) :=
    mfderiv_catConfInc_catConfPullbackField catVectorField z
  have hrel_U (z : CatNonzeroConf) :
      mfderiv CatModel CatModel catConfInc z (catConfUnstableField z) =
        catUnstableField (catConfInc z) :=
    mfderiv_catConfInc_catConfPullbackField catUnstableField z
  have hbr (z : CatNonzeroConf) :
      VectorField.mlieBracket CatModel catConfField catConfUnstableField z =
        -catLyapunovExp • catConfUnstableField z := by
    apply mfderiv_catConfInc_injective z
    have hnat := TauCeti.mfderiv_mlieBracket_of_eventually_related (n := ∞)
      (contMDiff_catConfInc z) (by simp)
      ((contMDiff_catConfField z).mdifferentiableAt (by simp))
      ((contMDiff_catConfUnstableField z).mdifferentiableAt (by simp))
      ((contMDiff_catVectorField (catConfInc z)).mdifferentiableAt (by simp))
      ((contMDiff_catUnstableField (catConfInc z)).mdifferentiableAt (by simp))
      (Eventually.of_forall hrel_F) (Eventually.of_forall hrel_U)
    rw [hnat, mlieBracket_catVectorField_catUnstableField, map_smul, hrel_U]
  have hlie_u (z : CatNonzeroConf) :
      HasFlowLieDerivAt CatModel catConfField catConfUnstableField z
        (-catLyapunovExp • catConfUnstableField z) := by
    rw [← hbr z]
    exact hasFlowLieDerivAt_mlieBracket (contMDiff_catConfField.of_le (by simp))
      ((contMDiff_catConfUnstableField z).mdifferentiableAt (by simp))
  have hnorm_eq :
      normalizeVectorField catConfUnstableField =
        fun z : CatNonzeroConf ↦
          Real.exp (-catOscPotential (catConfInc z)) • catConfUnstableField z := by
    funext z
    rw [normalizeVectorField_apply, norm_catConfUnstableField, Real.exp_neg]
  have hpt (z : CatNonzeroConf) :
      metricLieDeriv CatModel catConfField z (catConfUnstableField z) (catConfUnstableField z) /
          (2 * ‖catConfUnstableField z‖ ^ 2) =
        catLyapunovExp + flowScalarLieDeriv catVectorField catOscPotential (catConfInc z) := by
    have hφ_at : ContMDiffAt CatModel 𝓘(ℝ) 1 catOscPotential (catConfInc z) :=
      (contMDiffOn_catOscPotential.of_le (by simp)).contMDiffAt
        (isOpen_catNonzeroDomain.mem_nhds z.ofWithMetric.2)
    have hflow_at : ContMDiffAt 𝓘(ℝ) CatModel 1
        (fun t : ℝ ↦ TauCeti.flowOf catVectorField t (catConfInc z)) 0 :=
      TauCeti.contMDiffAt_flowOf_comp le_rfl (contMDiff_catVectorField.of_le (by simp))
        contMDiffAt_id contMDiffAt_const
        (isCompleteVectorField_catVectorField.mem_flowDomain 0 _)
    have hosc_diff : DifferentiableAt ℝ
        (fun t : ℝ ↦ catOscPotential (TauCeti.flowOf catVectorField t (catConfInc z))) 0 := by
      have hc := (by rw [TauCeti.flowOf_zero]; exact hφ_at :
        ContMDiffAt CatModel 𝓘(ℝ) 1 catOscPotential
          (TauCeti.flowOf catVectorField 0 (catConfInc z))).comp 0 hflow_at
      exact (contMDiffAt_iff_contDiffAt.mp hc).differentiableAt one_ne_zero
    have hneg_diff : DifferentiableAt ℝ
        (fun t : ℝ ↦ -catOscPotential (catConfInc (TauCeti.flowOf catConfField t z))) 0 := by
      have hfn : (fun t : ℝ ↦ -catOscPotential (catConfInc (TauCeti.flowOf catConfField t z))) =
          fun t : ℝ ↦ -(catOscPotential (TauCeti.flowOf catVectorField t (catConfInc z))) :=
        funext fun t ↦ by rw [catConfInc_flowOf]
      rw [hfn]
      exact hosc_diff.neg
    have hgauge := hasFlowLieDerivAt_exp_smul_gauge (b := fun _ ↦ catLyapunovExp)
      (φ := fun y : CatNonzeroConf ↦ -catOscPotential (catConfInc y)) (hlie_u z) hneg_diff
    have hscal : flowScalarLieDeriv catConfField
        (fun y : CatNonzeroConf ↦ -catOscPotential (catConfInc y)) z =
        -flowScalarLieDeriv catVectorField catOscPotential (catConfInc z) := by
      rw [flowScalarLieDeriv_apply, flowScalarLieDeriv_apply]
      simp_rw [catConfInc_flowOf]
      exact deriv.neg
    have hnorm_z := congrFun hnorm_eq z
    rw [← hnorm_eq, ← hnorm_z, hscal, sub_neg_eq_add] at hgauge
    have hclf := eq_clfExponentField_of_hasFlowLieDerivAt
      (b := fun y : CatNonzeroConf ↦
        catLyapunovExp + flowScalarLieDeriv catVectorField catOscPotential (catConfInc y))
      contMDiff_catConfField isCompleteVectorField_catConfField
      isCovariantLyapunovField_catConfUnstableField.normalizeVectorField
      isNondegenerateLyapunovExponentOn_catConfField (mem_univ z) hgauge
    rw [← clfExponentField_normalizeVectorField_eq_metricLieDeriv_div contMDiff_catConfField
      isCompleteVectorField_catConfField isCovariantLyapunovField_catConfUnstableField
      isNondegenerateLyapunovExponentOn_catConfField (mem_univ z), hclf]
  have hint_comp : Integrable
      (fun z : CatNonzeroConf ↦ flowScalarLieDeriv catVectorField catOscPotential (catConfInc z))
      catConfMeasure := by
    have hsub : Integrable (fun z : CatNonzeroConf ↦
        (catLyapunovExp + flowScalarLieDeriv catVectorField catOscPotential (catConfInc z)) -
          catLyapunovExp) catConfMeasure :=
      (hint.congr (Eventually.of_forall hpt)).sub (integrable_const catLyapunovExp)
    simpa only [add_sub_cancel_left] using hsub
  have haesm_osc : AEStronglyMeasurable
      (flowScalarLieDeriv catVectorField catOscPotential) catMeasure := by
    have hae_mem : ∀ᵐ x ∂catMeasure, x ∈ catNonzeroDomain :=
      ae_iff.mpr catMeasure_compl_catNonzeroDomain
    have hcont_on : ContinuousOn (flowScalarLieDeriv catVectorField catOscPotential)
        catNonzeroDomain := by
      have _ : IsManifold CatModel 1 CatSuspension := IsManifold.of_le (n := ∞) (by simp)
      have htmap : ContinuousOn (fun x : CatSuspension ↦
          tangentMap CatModel 𝓘(ℝ) catOscPotential ⟨x, catVectorField x⟩) catNonzeroDomain := by
        intro x hx
        have hosc_at : ContMDiffAt CatModel 𝓘(ℝ) 1 catOscPotential x :=
          (contMDiffOn_catOscPotential.of_le (by simp)).contMDiffAt
            (isOpen_catNonzeroDomain.mem_nhds hx)
        have ht_at : ContinuousAt (tangentMap CatModel 𝓘(ℝ) catOscPotential)
            ⟨x, catVectorField x⟩ :=
          hosc_at.continuousAt_tangentMap (x₀ := ⟨x, catVectorField x⟩) le_rfl
        have hsec_at : ContinuousAt (T% catVectorField) x :=
          contMDiff_catVectorField.continuous.continuousAt
        exact (ht_at.comp (x := x) hsec_at).continuousWithinAt
      refine ((continuous_snd.comp
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous).comp_continuousOn
        htmap).congr fun x hx ↦ ?_
      rw [Function.comp_apply, tangentBundleModelSpaceHomeomorph_coe, tangentMap,
        flowScalarLieDeriv_eq_mvfderiv (contMDiff_catVectorField.of_le (by simp))
          ((contMDiffOn_catOscPotential.of_le (by simp)).mdifferentiableOn one_ne_zero x hx
            |>.mdifferentiableAt (isOpen_catNonzeroDomain.mem_nhds hx))]
      rfl
    rw [← Measure.restrict_eq_self_of_ae_mem hae_mem]
    exact hcont_on.aestronglyMeasurable isOpen_catNonzeroDomain.measurableSet
  have hint_osc : Integrable (flowScalarLieDeriv catVectorField catOscPotential) catMeasure := by
    rw [← measurePreserving_catConfInc.map_eq]
    rw [integrable_map_measure (measurePreserving_catConfInc.map_eq.symm ▸ haesm_osc)
      measurableEmbedding_catConfInc.measurable.aemeasurable]
    exact hint_comp
  exact not_integrable_flowScalarLieDeriv_catOscPotential hint_osc

/-- Failure of the Rayleigh-quotient Lyapunov-exponent integral identity on noncompact
`CatNonzeroConf` under Lean's totalized Bochner integral (`0 ≠ catLyapunovExp`). -/
theorem integral_metricLieDeriv_div_catConfUnstableField_ne :
    ((catConfMeasure.real univ)⁻¹ * ∫ z : CatNonzeroConf,
      metricLieDeriv CatModel catConfField z (catConfUnstableField z) (catConfUnstableField z) /
        (2 * ‖catConfUnstableField z‖ ^ 2) ∂catConfMeasure) ≠ catLyapunovExp := by
  rw [integral_undef not_integrable_metricLieDeriv_div_catConfUnstableField, mul_zero]
  exact catLyapunovExp_ne_zero.symm

/-- Noncompact Prop 4.4 counterexample: even for the unit-norm CLF
`normalizeVectorField catConfUnstableField` (whose log-norm and its Lie derivative vanish
identically), `clfExponentField` fails `catConfMeasure`-integrability on `CatNonzeroConf`. -/
theorem not_integrable_clfExponentField_normalize_catConfUnstableField :
    ¬ Integrable (clfExponentField CatModel catConfField
      (normalizeVectorField catConfUnstableField)) catConfMeasure := by
  have heq : clfExponentField CatModel catConfField
      (normalizeVectorField catConfUnstableField) =
      fun z : CatNonzeroConf ↦
        metricLieDeriv CatModel catConfField z (catConfUnstableField z) (catConfUnstableField z) /
          (2 * ‖catConfUnstableField z‖ ^ 2) :=
    funext fun z ↦ clfExponentField_normalizeVectorField_eq_metricLieDeriv_div
      contMDiff_catConfField isCompleteVectorField_catConfField
      isCovariantLyapunovField_catConfUnstableField
      isNondegenerateLyapunovExponentOn_catConfField (mem_univ z)
  exact heq ▸ not_integrable_metricLieDeriv_div_catConfUnstableField

/-- Failure of the Prop 4.4 phase-space average formula on noncompact `CatNonzeroConf` when
`clfExponentField` of the normalized CLF is not integrable (`0 ≠ catLyapunovExp`). -/
theorem average_clfExponentField_normalize_catConfUnstableField_ne :
    (⨍ z : CatNonzeroConf,
      clfExponentField CatModel catConfField
        (normalizeVectorField catConfUnstableField) z ∂catConfMeasure) ≠ catLyapunovExp := by
  rw [average_eq, integral_undef not_integrable_clfExponentField_normalize_catConfUnstableField,
    smul_zero]
  exact catLyapunovExp_ne_zero.symm

end CounterexampleA

/-! ### 2. Counterexample B — Prop 7.1 missing nondegeneracy -/

section CounterexampleB

/-- Three-dimensional Euclidean space `ℝ³` with standard inner product. -/
abbrev Euc3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Smooth boundaryless model with corners `𝓘(ℝ, Euc3)`. -/
abbrev Euc3Model : ModelWithCorners ℝ Euc3 Euc3 := 𝓘(ℝ, Euc3)

/-- Smooth complete expanding vector field `F(x₀, x₁, x₂) = (1, x₁, x₂)` on `ℝ³`. -/
def degExpField : (x : Euc3) → TangentSpace Euc3Model x :=
  fun x ↦ WithLp.toLp 2 ![1, x 1, x 2]

/-- Smooth unit covariant Lyapunov field `v(x₀, x₁, x₂) = (0, cos x₀, sin x₀)` with exponent `1`
that is linearly independent of `degExpField` everywhere. -/
def degExpCLF : (x : Euc3) → TangentSpace Euc3Model x :=
  fun x ↦ WithLp.toLp 2 ![0, Real.cos (x 0), Real.sin (x 0)]

/-- Smoothness of `degExpField` on `Euc3`. -/
theorem contMDiff_degExpField : ContMDiff Euc3Model Euc3Model.tangent ∞ (T% degExpField) := by
  refine (contMDiff_vectorSpace_iff_contDiff (V := degExpField)).2 ?_
  have hpi : ContDiff ℝ ∞ (fun x : Euc3 ↦ (![1, x 1, x 2] : Fin 3 → ℝ)) :=
    contDiff_pi.2 fun i ↦ by
      fin_cases i
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi

/-- Smoothness of `degExpCLF` on `Euc3`. -/
theorem contMDiff_degExpCLF : ContMDiff Euc3Model Euc3Model.tangent ∞ (T% degExpCLF) := by
  refine (contMDiff_vectorSpace_iff_contDiff (V := degExpCLF)).2 ?_
  have hpi : ContDiff ℝ ∞ (fun x : Euc3 ↦ (![0, Real.cos (x 0), Real.sin (x 0)] : Fin 3 → ℝ)) :=
    contDiff_pi.2 fun i ↦ by
      fin_cases i
      · exact contDiff_const
      · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
      · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi

private def degExpCurve (x : Euc3) (t : ℝ) : Euc3 :=
  WithLp.toLp 2 ![x 0 + t, Real.exp t * x 1, Real.exp t * x 2]

private lemma isMIntegralCurve_degExpCurve (x : Euc3) :
    IsMIntegralCurve (degExpCurve x) degExpField := by
  intro t
  let e : (Fin 3 → ℝ) ≃L[ℝ] Euc3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hd_pi : HasFDerivAt (fun s : ℝ ↦ (![x 0 + s, Real.exp s * x 1, Real.exp s * x 2] :
      Fin 3 → ℝ)) (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => ContinuousLinearMap.id ℝ ℝ
        | 1 => (Real.exp t * x 1) • ContinuousLinearMap.id ℝ ℝ
        | 2 => (Real.exp t * x 2) • ContinuousLinearMap.id ℝ ℝ) t := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact ((hasDerivAt_id t).const_add (x.ofLp 0)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun r ↦ by simp)
    · exact ((Real.hasDerivAt_exp t).mul_const (x.ofLp 1)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun r ↦ by simp [smul_eq_mul, mul_comm])
    · exact ((Real.hasDerivAt_exp t).mul_const (x.ofLp 2)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun r ↦ by simp [smul_eq_mul, mul_comm])
  have hd_f : HasFDerivAt (degExpCurve x)
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => ContinuousLinearMap.id ℝ ℝ
        | 1 => (Real.exp t * x 1) • ContinuousLinearMap.id ℝ ℝ
        | 2 => (Real.exp t * x 2) • ContinuousLinearMap.id ℝ ℝ)) t :=
    e.hasFDerivAt.comp t hd_pi
  have hd : HasDerivAt (degExpCurve x) (degExpField (degExpCurve x t)) t := by
    refine hd_f.hasDerivAt.congr_deriv ?_
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [e, degExpCurve, degExpField]
  exact hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt

/-- Completeness of `degExpField` on `Euc3`. -/
theorem isCompleteVectorField_degExpField :
    TauCeti.IsCompleteVectorField (I := Euc3Model) degExpField :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨degExpCurve x, PiLp.ext fun i ↦ by fin_cases i <;> simp [degExpCurve],
      isMIntegralCurve_degExpCurve x⟩

/-- Explicit global flow `φ_t(x) = (x₀ + t, e^t x₁, e^t x₂)` of `degExpField`. -/
theorem flowOf_degExpField (t : ℝ) (x : Euc3) :
    TauCeti.flowOf (I := Euc3Model) degExpField t x =
      WithLp.toLp 2 ![x 0 + t, Real.exp t * x 1, Real.exp t * x 2] := by
  have hf := TauCeti.flowOf_eq_of_isMIntegralCurve (contMDiff_degExpField.of_le (by simp))
    (isMIntegralCurve_degExpCurve x) t
  have hx0 : degExpCurve x 0 = x := PiLp.ext fun i ↦ by fin_cases i <;> simp [degExpCurve]
  rwa [hx0] at hf

private lemma norm_sq_euc3 (v : Euc3) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 + (v.ofLp 2) ^ 2 := by
  rw [norm_euclideanSpace_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]

/-- Explicit linearized flow `d(φ_t)_x v = (v₀, e^t v₁, e^t v₂)` of `degExpField`. -/
@[simp]
theorem mfderiv_flowOf_degExpField (t : ℝ) (x : Euc3) (v : TangentSpace Euc3Model x) :
    mfderiv Euc3Model Euc3Model (TauCeti.flowOf (I := Euc3Model) degExpField t) x v =
      (NormedSpace.fromTangentSpace _).symm (WithLp.toLp 2
        ![(NormedSpace.fromTangentSpace x v).ofLp 0,
          Real.exp t * (NormedSpace.fromTangentSpace x v).ofLp 1,
          Real.exp t * (NormedSpace.fromTangentSpace x v).ofLp 2]) := by
  let L : Euc3 →L[ℝ] Euc3 := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp 0, Real.exp t * w.ofLp 1, Real.exp t * w.ofLp 2]
      map_add' := fun u w ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [PiLp.add_apply, mul_add]
      map_smul' := fun c w ↦ PiLp.ext fun i ↦ by
        fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring }
  have hflow_eq : TauCeti.flowOf (I := Euc3Model) degExpField t =
      fun y : Euc3 ↦ WithLp.toLp 2 ![t, 0, 0] + L y := by
    funext y
    rw [flowOf_degExpField]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [L, PiLp.add_apply, add_comm]
  have hd : HasMFDerivAt Euc3Model Euc3Model
      (TauCeti.flowOf (I := Euc3Model) degExpField t) x L := by
    rw [hflow_eq]
    exact hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasFDerivAt_const _ x).add L.hasFDerivAt).congr_fderiv (zero_add L))
  rw [hd.mfderiv]
  rfl

@[simp]
private lemma norm_degExpCLF (x : Euc3) : ‖degExpCLF x‖ = 1 := by
  rw [norm_tangentSpace_vectorSpace]
  change ‖(WithLp.toLp 2 ![0, Real.cos (x.ofLp 0), Real.sin (x.ofLp 0)] : Euc3)‖ = 1
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_euc3]
  change (0 : ℝ) ^ 2 + Real.cos (x.ofLp 0) ^ 2 + Real.sin (x.ofLp 0) ^ 2 = 1
  rw [zero_pow two_ne_zero, zero_add, Real.cos_sq_add_sin_sq]

/-- `degExpCLF` is a smooth covariant Lyapunov field on `Euc3` with exponent `1`. -/
theorem isCovariantLyapunovField_degExpCLF :
    IsCovariantLyapunovField Euc3Model degExpField univ degExpCLF 1 := by
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ _, contMDiff_degExpCLF.continuous.continuousOn, fun x _ ↦ ?_,
      fun x _ ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ ‖degExpCLF (TauCeti.flowOf (I := Euc3Model) degExpField t x)‖) =
      fun _ ↦ (1 : ℝ) from funext fun t ↦ norm_degExpCLF _]
    exact contDiff_const
  · have hne : degExpCLF x ≠ 0 := fun h0 ↦ by
      have hn := norm_degExpCLF x; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hnorm (t : ℝ) :
        ‖mfderiv Euc3Model Euc3Model (TauCeti.flowOf (I := Euc3Model) degExpField t) x
          (degExpCLF x)‖ = Real.exp t := by
      rw [mfderiv_flowOf_degExpField, norm_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply]
      change ‖(WithLp.toLp 2 ![0, Real.exp t * Real.cos (x.ofLp 0),
        Real.exp t * Real.sin (x.ofLp 0)] : Euc3)‖ = Real.exp t
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos t).le, norm_sq_euc3]
      change (0 : ℝ) ^ 2 + (Real.exp t * Real.cos (x.ofLp 0)) ^ 2 +
        (Real.exp t * Real.sin (x.ofLp 0)) ^ 2 = Real.exp t ^ 2
      have hsq : Real.cos (x.ofLp 0) ^ 2 + Real.sin (x.ofLp 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      calc (0 : ℝ) ^ 2 + (Real.exp t * Real.cos (x.ofLp 0)) ^ 2 +
            (Real.exp t * Real.sin (x.ofLp 0)) ^ 2
          = Real.exp t ^ 2 * (Real.cos (x.ofLp 0) ^ 2 + Real.sin (x.ofLp 0) ^ 2) := by ring
        _ = Real.exp t ^ 2 := by rw [hsq, mul_one]
    refine isCovariantLyapunovVector_iff.mpr ⟨hne, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [hnorm t, Real.log_exp, div_self ht.ne']
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      rw [hnorm t, Real.log_exp, div_self ht.ne]

/-- At every point `x : Euc3`, `degExpField x` and `degExpCLF x` are linearly independent. -/
theorem linearIndependent_degExpField_degExpCLF (x : Euc3) :
    LinearIndependent ℝ ![degExpField x, degExpCLF x] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : c 0 • degExpField x + c 1 • degExpCLF x = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by
    have hsum' := congrArg (NormedSpace.fromTangentSpace x) hsum
    rw [map_add, map_smul, map_smul, map_zero] at hsum'
    have h0 := congrArg (fun v : Euc3 ↦ v.ofLp 0) hsum'
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at h0
    change c 0 • (1 : ℝ) + c 1 • (0 : ℝ) = 0 at h0
    simpa using h0
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hsum
    have hn : ‖c 1 • degExpCLF x‖ = 0 := by rw [hsum, norm_zero]
    rw [norm_smul, norm_degExpCLF, mul_one, Real.norm_eq_abs, abs_eq_zero] at hn
    exact hn
  fin_cases i <;> assumption

/-- The Lyapunov exponent `1` of `degExpField` is degenerate on `Euc3`. -/
theorem not_isNondegenerateLyapunovExponentOn_degExpField :
    ¬ IsNondegenerateLyapunovExponentOn Euc3Model degExpField univ 1 := by
  intro hnd
  let u : TangentSpace Euc3Model (0 : Euc3) :=
    (NormedSpace.fromTangentSpace (0 : Euc3)).symm (WithLp.toLp 2 ![0, 1, 0])
  let w : TangentSpace Euc3Model (0 : Euc3) :=
    (NormedSpace.fromTangentSpace (0 : Euc3)).symm (WithLp.toLp 2 ![0, 0, 1])
  have hu_clv : IsCovariantLyapunovVector Euc3Model degExpField 0 u 1 := by
    have hne : u ≠ 0 := fun h0 ↦ by
      have hu0 := congrArg (NormedSpace.fromTangentSpace (0 : Euc3)) h0
      rw [map_zero] at hu0
      have h1 := congrArg (fun z : Euc3 ↦ z.ofLp 1) hu0
      change (1 : ℝ) = 0 at h1
      norm_num at h1
    have hnorm (t : ℝ) :
        ‖mfderiv Euc3Model Euc3Model (TauCeti.flowOf (I := Euc3Model) degExpField t) 0 u‖ =
          Real.exp t := by
      rw [mfderiv_flowOf_degExpField, norm_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      change ‖(WithLp.toLp 2 ![0, Real.exp t * 1, Real.exp t * 0] : Euc3)‖ = Real.exp t
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos t).le, norm_sq_euc3]
      change (0 : ℝ) ^ 2 + (Real.exp t * 1) ^ 2 + (Real.exp t * 0) ^ 2 = Real.exp t ^ 2
      ring
    exact isCovariantLyapunovVector_iff.mpr ⟨hne,
      tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ by
        dsimp only; rw [hnorm t, Real.log_exp, div_self ht.ne']),
      tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun t ht ↦ by
        dsimp only; rw [hnorm t, Real.log_exp, div_self ht.ne])⟩
  have hw_clv : IsCovariantLyapunovVector Euc3Model degExpField 0 w 1 := by
    have hne : w ≠ 0 := fun h0 ↦ by
      have hw0 := congrArg (NormedSpace.fromTangentSpace (0 : Euc3)) h0
      rw [map_zero] at hw0
      have h2 := congrArg (fun z : Euc3 ↦ z.ofLp 2) hw0
      change (1 : ℝ) = 0 at h2
      norm_num at h2
    have hnorm (t : ℝ) :
        ‖mfderiv Euc3Model Euc3Model (TauCeti.flowOf (I := Euc3Model) degExpField t) 0 w‖ =
          Real.exp t := by
      rw [mfderiv_flowOf_degExpField, norm_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      change ‖(WithLp.toLp 2 ![0, Real.exp t * 0, Real.exp t * 1] : Euc3)‖ = Real.exp t
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos t).le, norm_sq_euc3]
      change (0 : ℝ) ^ 2 + (Real.exp t * 0) ^ 2 + (Real.exp t * 1) ^ 2 = Real.exp t ^ 2
      ring
    exact isCovariantLyapunovVector_iff.mpr ⟨hne,
      tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ by
        dsimp only; rw [hnorm t, Real.log_exp, div_self ht.ne']),
      tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun t ht ↦ by
        dsimp only; rw [hnorm t, Real.log_exp, div_self ht.ne])⟩
  obtain ⟨c, hc⟩ := (isNondegenerateLyapunovExponentOn_iff.mp hnd).2 0 (mem_univ _) u w
    hu_clv hw_clv
  have hcw := congrArg (NormedSpace.fromTangentSpace (0 : Euc3)) hc
  rw [map_smul] at hcw
  have h2 := congrArg (fun z : Euc3 ↦ z.ofLp 2) hcw
  rw [PiLp.smul_apply] at h2
  change (1 : ℝ) = c • (0 : ℝ) at h2
  norm_num at h2

/-- Smooth rank-two distribution spanned by `degExpField` and `degExpCLF` on `Euc3`. -/
def degExpDistribution (x : Euc3) : Submodule ℝ (TangentSpace Euc3Model x) :=
  Submodule.span ℝ (range ![degExpField x, degExpCLF x])

/-- `degExpDistribution` is a smooth rank-two distribution on `Euc3`. -/
theorem isContMDiffDistribution_degExpDistribution :
    TauCeti.IsContMDiffDistribution Euc3Model ∞ 2 degExpDistribution := by
  refine TauCeti.IsDistributionFrameOn.isContMDiffDistribution
      (X := ![degExpField, degExpCLF]) ⟨fun i ↦ ?_, fun {x} _ ↦ ?_, fun {x} _ ↦ ?_⟩
  · fin_cases i
    · exact contMDiff_degExpField.contMDiffOn
    · exact contMDiff_degExpCLF.contMDiffOn
  · have hvec : (fun i : Fin 2 ↦ ![degExpField, degExpCLF] i x) =
        ![degExpField x, degExpCLF x] := by
      funext i; fin_cases i <;> rfl
    rw [hvec]
    exact linearIndependent_degExpField_degExpCLF x
  · have hvec : (fun i : Fin 2 ↦ ![degExpField, degExpCLF] i x) =
        ![degExpField x, degExpCLF x] := by
      funext i; fin_cases i <;> rfl
    rw [hvec, degExpDistribution]

/-- Explicit failure of involutivity: `[degExpField, degExpCLF]_x ∉ degExpDistribution x` at every
point `x : Euc3`. -/
theorem mlieBracket_degExpField_degExpCLF_not_mem (x : Euc3) :
    VectorField.mlieBracket Euc3Model degExpField degExpCLF x ∉ degExpDistribution x := by
  let F₀ : Euc3 → Euc3 := fun y ↦ WithLp.toLp 2 ![1, y.ofLp 1, y.ofLp 2]
  let V₀ : Euc3 → Euc3 := fun y ↦ WithLp.toLp 2 ![0, Real.cos (y.ofLp 0), Real.sin (y.ofLp 0)]
  let LF : Euc3 →L[ℝ] Euc3 := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![0, w.ofLp 1, w.ofLp 2]
      map_add' := fun u w ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [PiLp.add_apply]
      map_smul' := fun c w ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [PiLp.smul_apply] }
  have hf_F : HasFDerivAt F₀ LF x := by
    have hEq : F₀ = fun y ↦ WithLp.toLp 2 ![1, 0, 0] + LF y := by
      funext y
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;> simp [F₀, LF, PiLp.add_apply]
    rw [hEq]
    exact ((hasFDerivAt_const _ x).add LF.hasFDerivAt).congr_fderiv (zero_add LF)
  let LV : Euc3 →L[ℝ] Euc3 := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        WithLp.toLp 2 ![0, -Real.sin (x.ofLp 0) * w.ofLp 0, Real.cos (x.ofLp 0) * w.ofLp 0]
      map_add' := fun u w ↦ PiLp.ext fun i ↦ by
        fin_cases i <;> simp [PiLp.add_apply, mul_add]
      map_smul' := fun c w ↦ PiLp.ext fun i ↦ by
        fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring }
  have hf_V : HasFDerivAt V₀ LV x := by
    let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    let Lpi : Fin 3 → (Euc3 →L[ℝ] ℝ)
      | 0 => 0
      | 1 => (-Real.sin (x.ofLp 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
      | 2 => (Real.cos (x.ofLp 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    have hpi : HasFDerivAt
        (fun y : Euc3 ↦ (![0, Real.cos (y.ofLp 0), Real.sin (y.ofLp 0)] : Fin 3 → ℝ))
        (ContinuousLinearMap.pi Lpi) x := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact hasFDerivAt_const _ x
      · exact (Real.hasDerivAt_cos (x.ofLp 0)).comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
      · exact (Real.hasDerivAt_sin (x.ofLp 0)).comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    refine (e.hasFDerivAt.comp x hpi).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_)
    fin_cases i <;> simp [e, LV, Lpi]
  have hbr : VectorField.mlieBracket Euc3Model degExpField degExpCLF x =
      WithLp.toLp 2 ![0, -Real.sin (x 0) - Real.cos (x 0), Real.cos (x 0) - Real.sin (x 0)] := by
    rw [VectorField.mlieBracket_eq_lieBracket]
    change VectorField.lieBracket ℝ F₀ V₀ x = _
    rw [← VectorField.lieBracketWithin_univ, VectorField.lieBracketWithin_eq]
    dsimp only
    rw [fderivWithin_univ, fderivWithin_univ, hf_F.fderiv, hf_V.fderiv]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [F₀, V₀, LF, LV, sub_eq_add_neg]
  intro hmem
  have hspan : range ![degExpField x, degExpCLF x] = {degExpField x, degExpCLF x} := by
    ext v
    refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rw [degExpDistribution, hspan, Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  rw [hbr] at hab
  have hab' := congrArg (NormedSpace.fromTangentSpace x) hab
  rw [map_add, map_smul, map_smul] at hab'
  have h0 : a = 0 := by
    have hc := congrArg (fun v : Euc3 ↦ v.ofLp 0) hab'
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at hc
    change a • (1 : ℝ) + b • (0 : ℝ) = (0 : ℝ) at hc
    simpa using hc
  have h1 : a * x.ofLp 1 + b * Real.cos (x.ofLp 0) =
      -Real.sin (x.ofLp 0) - Real.cos (x.ofLp 0) := by
    have hc := congrArg (fun v : Euc3 ↦ v.ofLp 1) hab'
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at hc
    change a • x.ofLp 1 + b • Real.cos (x.ofLp 0) =
      -Real.sin (x.ofLp 0) - Real.cos (x.ofLp 0) at hc
    simpa [smul_eq_mul] using hc
  have h2 : a * x.ofLp 2 + b * Real.sin (x.ofLp 0) =
      Real.cos (x.ofLp 0) - Real.sin (x.ofLp 0) := by
    have hc := congrArg (fun v : Euc3 ↦ v.ofLp 2) hab'
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at hc
    change a • x.ofLp 2 + b • Real.sin (x.ofLp 0) =
      Real.cos (x.ofLp 0) - Real.sin (x.ofLp 0) at hc
    simpa [smul_eq_mul] using hc
  have hc1 : (b + 1) * Real.cos (x.ofLp 0) = -Real.sin (x.ofLp 0) := by
    rw [h0, zero_mul, zero_add] at h1; linarith
  have hc2 : (b + 1) * Real.sin (x.ofLp 0) = Real.cos (x.ofLp 0) := by
    rw [h0, zero_mul, zero_add] at h2; linarith
  have hkill := Real.cos_sq_add_sin_sq (x.ofLp 0)
  have hzero : Real.sin (x.ofLp 0) * ((b + 1) * Real.cos (x.ofLp 0)) -
      Real.cos (x.ofLp 0) * ((b + 1) * Real.sin (x.ofLp 0)) = 0 := by ring
  rw [hc1, hc2] at hzero
  nlinarith

/-- Non-involutivity of `degExpDistribution` on `Euc3`. -/
theorem not_isInvolutiveDistribution_degExpDistribution :
    ¬ TauCeti.IsInvolutiveDistribution Euc3Model degExpDistribution := by
  intro hinv
  have hmem := (TauCeti.isInvolutiveDistribution_iff.mp hinv) isOpen_univ
    (contMDiff_degExpField.mdifferentiable (by simp)).mdifferentiableOn
    (contMDiff_degExpCLF.mdifferentiable (by simp)).mdifferentiableOn
    (fun x _ ↦ Submodule.subset_span ⟨0, rfl⟩)
    (fun x _ ↦ Submodule.subset_span ⟨1, rfl⟩) (0 : Euc3) (mem_univ _)
  exact mlieBracket_degExpField_degExpCLF_not_mem 0 hmem

/-- Degenerate-exponent counterexample on `Euc3`: no `C^m` foliation of `Euc3` can have tangent
distribution equal to `degExpDistribution`. -/
theorem isEmpty_foliation_degExpDistribution (m : ℕ∞ω) :
    IsEmpty {Φ : TauCeti.Foliation Euc3Model m Euc3 2 //
      ∀ x, Φ.distribution x = degExpDistribution x} := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ not_isInvolutiveDistribution_degExpDistribution ?_⟩
  have hinv := Φ.isInvolutiveDistribution
  rwa [show Φ.distribution = degExpDistribution from funext hΦ] at hinv

/-- No family of `C^m` (`2 ≤ m`) integral manifolds of `degExpDistribution` can cover `Euc3`. -/
theorem not_forall_exists_integralManifold_degExpDistribution (m : ℕ∞ω) (hm : 2 ≤ m) :
    ¬ (∀ x : Euc3, ∃ N : TauCeti.IntegralManifold (I := Euc3Model) m degExpDistribution 2,
      x ∈ range N.map) := fun h ↦ by
  have hinv : TauCeti.IsInvolutiveDistribution Euc3Model degExpDistribution :=
    TauCeti.IsContMDiffDistribution.isInvolutiveDistribution_of_forall_exists_integralManifold
      isContMDiffDistribution_degExpDistribution (n := (∞ : ℕ∞ω)) (hn := by simp) hm h
  exact not_isInvolutiveDistribution_degExpDistribution hinv

end CounterexampleB

end Papers.arxiv_2301_12543
