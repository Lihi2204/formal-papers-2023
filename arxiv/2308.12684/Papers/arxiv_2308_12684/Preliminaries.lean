module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Papers.arxiv_2308_12684.AngleLifts
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic

import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Preliminaries on Distributions Along Curves, Parallel Transport, and Angle Lifts

This module develops the differential-geometric infrastructure used in the study of curves,
moving frames, Darboux curvatures, and parallel rotations on a Riemannian manifold $(M, g)$:

1. **Smoothness and periodicity of sections along curves** (`IsSmoothSectionAlong`,
   `IsPeriodicAlong`): closure under vector-space operations, smooth scalar multiplication,
   pointwise inner products, curve velocities, and Levi–Civita covariant differentiation along
   the curve (`alongCurve (leviCivitaConnection I M)`).
2. **Distributions along curves, projections, and induced connection** (`IsDistributionAlong`,
   `orthDistribution`, `tangentialProj`, `normalProj`, `inducedCovDeriv`,
   `IsParallelInDistributionOn`, `IsParallelInDistribution`): orthogonal splitting, metric
   compatibility of the induced connection, uniqueness on preconnected sets, and the explicit
   projection and ODE characterization for the orthogonal complement `orthoComplSpan` of a smooth
   pointwise-orthonormal tuple along `γ`.
3. **Angle lifts** (`cos_eq_and_sin_eq_iff`, `exists_smooth_angle_lift_of_sq_add_sq_eq_one`,
   `exists_continuousOn_Icc_angle_lift_of_sq_add_sq_eq_one`,
   `exists_int_sub_eq_two_mul_int_mul_pi_of_continuousOn`,
   `eq_of_continuousOn_Icc_cos_ne_zero_of_sub_eq_two_mul_int_mul_pi`): imported from
   `Papers.arxiv_2308_12684.AngleLifts`.

## Main declarations

* `IsSmoothSectionAlong`, `IsPeriodicAlong`: smoothness and periodicity predicates for tangent
  fields along curves in `M`.
* `IsDistributionAlong`, `orthDistribution`: rank-`r` smooth distributions along a curve and their
  orthogonal complements.
* `tangentialProj`, `normalProj`: tangential and normal orthogonal projections onto a distribution
  along a curve.
* `inducedCovDeriv`, `IsParallelInDistributionOn`, `IsParallelInDistribution`: the induced
  connection on a distribution along a curve, metric compatibility, and uniqueness of parallel
  sections.
* `orthoSpan`, `orthoComplSpan`: the span of a pointwise orthonormal tuple and its orthogonal
  complement distribution.

## Source correspondence

* `\label{Preliminaries}` (`arXiv:2308.12684`, Section 2):
  `IsDistributionAlong`, `orthDistribution`, `isCompl_orthDistribution`,
  `IsDistributionAlong.orth`, `tangentialProj`, `normalProj`, `tangentialProj_add_normalProj`,
  `inducedCovDeriv`, `IsParallelInDistributionOn`, `IsParallelInDistribution`, `orthoComplSpan`.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_12684

/-! ### 1. Smoothness and periodicity of sections along a curve -/

section SmoothSections

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- A tangent field `X` along a curve `γ : ℝ → M` is smooth if its total-space lift
`t ↦ ⟨γ t, X t⟩` into `TM` is `C^∞`. -/
def IsSmoothSectionAlong (γ : ℝ → M) (X : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X t))

theorem isSmoothSectionAlong_def (γ : ℝ → M) (X : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsSmoothSectionAlong I γ X ↔
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X t)) :=
  Iff.rfl

/-- Unpacking `IsSmoothSectionAlong` as a `ContMDiff` map into the tangent bundle. -/
theorem IsSmoothSectionAlong.contMDiff {γ : ℝ → M} {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X t)) :=
  hX

/-- A smooth section along `γ` forces `γ` itself to be smooth. -/
theorem IsSmoothSectionAlong.contMDiff_base {γ : ℝ → M} {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
  (Bundle.contMDiff_proj (TangentSpace I : M → Type _) (IB := I) (n := ∞)).comp hX

/-- A smooth section along `γ` has differentiable coordinate readings in every canonical
tangent-bundle trivialization containing `γ t`. -/
theorem IsSmoothSectionAlong.differentiableAt_sectionCoord {γ : ℝ → M}
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsSmoothSectionAlong I γ X) (t : ℝ) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ X (γ t)) t :=
  TauCeti.Manifold.differentiableAt_sectionCoord γ X (hX.contMDiff.mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

/-- The zero tangent field along a smooth curve is smooth. -/
@[simp]
theorem isSmoothSectionAlong_zero {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    IsSmoothSectionAlong I γ (fun _ ↦ 0) :=
  (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp hγ

/-- The sum of two smooth sections along `γ` is smooth. -/
theorem IsSmoothSectionAlong.add {γ : ℝ → M} {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) (hY : IsSmoothSectionAlong I γ Y) :
    IsSmoothSectionAlong I γ (fun t ↦ X t + Y t) :=
  hX.contMDiff.add_sectionAlong hY.contMDiff

/-- Multiplying a smooth section along `γ` by a smooth scalar function is smooth. -/
theorem IsSmoothSectionAlong.smul {γ : ℝ → M} {f : ℝ → ℝ} {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hf : ContDiff ℝ ∞ f) (hX : IsSmoothSectionAlong I γ X) :
    IsSmoothSectionAlong I γ (fun t ↦ f t • X t) :=
  hf.contMDiff.smul_totalSpace hX.contMDiff

/-- The negation of a smooth section along `γ` is smooth. -/
theorem IsSmoothSectionAlong.neg {γ : ℝ → M} {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) :
    IsSmoothSectionAlong I γ (fun t ↦ -X t) := by
  simpa only [neg_one_smul] using hX.smul (contDiff_const (c := (-1 : ℝ)))

/-- The difference of two smooth sections along `γ` is smooth. -/
theorem IsSmoothSectionAlong.sub {γ : ℝ → M} {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) (hY : IsSmoothSectionAlong I γ Y) :
    IsSmoothSectionAlong I γ (fun t ↦ X t - Y t) :=
  hX.contMDiff.sub_sectionAlong hY.contMDiff

/-- Reparametrizing a smooth section along `γ` by a `C^∞` map `φ : ℝ → ℝ` yields a smooth
section along `γ ∘ φ`. -/
theorem IsSmoothSectionAlong.comp {γ : ℝ → M} {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothSectionAlong I (γ ∘ φ) (fun s ↦ X (φ s)) :=
  ContMDiff.comp hX.contMDiff hφ.contMDiff

/-- A finite sum of smooth sections along a smooth curve `γ` is smooth. -/
theorem isSmoothSectionAlong_finset_sum {ι : Type*} (s : Finset ι) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (U : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (hU : ∀ i ∈ s, IsSmoothSectionAlong I γ (U i)) :
    IsSmoothSectionAlong I γ (fun t ↦ ∑ i ∈ s, U i t) :=
  ContMDiff.sum_sectionAlong s U hγ fun i hi ↦ (hU i hi).contMDiff

/-- The velocity field `curveVelocity I γ` of a smooth curve `γ` is a smooth section along `γ`. -/
theorem isSmoothSectionAlong_curveVelocity {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    IsSmoothSectionAlong I γ (curveVelocity I γ) := by
  rw [isSmoothSectionAlong_def, ← contMDiffOn_univ]
  have h : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (curveVelocityLift I γ) univ := by
    simpa only [curveVelocityLiftWithin_univ] using
      hγ.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := ∞) le_rfl uniqueMDiffOn_univ
  exact h.congr fun t _ ↦ (curveVelocityLift_apply γ t).symm

section Riemannian

variable
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The pointwise inner product of two smooth sections along `γ` is `C^∞`. -/
theorem IsSmoothSectionAlong.contDiff_inner {γ : ℝ → M}
    {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) (hY : IsSmoothSectionAlong I γ Y) :
    ContDiff ℝ ∞ (fun t ↦ ⟪X t, Y t⟫_ℝ) := by
  rw [← contMDiff_iff_contDiff]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
    hX.contMDiff hY.contMDiff

/-- The Levi–Civita covariant derivative along `γ` of a smooth section is smooth along `γ`. -/
theorem IsSmoothSectionAlong.alongCurve_leviCivita [FiniteDimensional ℝ E] {γ : ℝ → M}
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsSmoothSectionAlong I γ X) :
    IsSmoothSectionAlong I γ (alongCurve (leviCivitaConnection I M) γ X) := by
  have h1 : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have h2 : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I)
  have hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ (leviCivitaConnection I M).toFun
      (trivializationAt E (TangentSpace I) x).baseSet := fun x ↦
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)
  exact CovariantDerivative.contMDiff_alongCurve (leviCivitaConnection I M) γ X hcov
    (by simpa using hX.contMDiff)

end Riemannian

end SmoothSections

section PeriodicSections

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A tangent field `X` along `γ : ℝ → M` is `ℓ`-periodic along `γ` if its total-space lift
`t ↦ ⟨γ t, X t⟩` is `ℓ`-periodic as a map `ℝ → TM`. -/
def IsPeriodicAlong (γ : ℝ → M) (ℓ : ℝ) (X : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  Function.Periodic (fun t ↦ TotalSpace.mk' E (γ t) (X t)) ℓ

theorem isPeriodicAlong_def (γ : ℝ → M) (ℓ : ℝ) (X : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsPeriodicAlong I γ ℓ X ↔
      Function.Periodic (fun t ↦ TotalSpace.mk' E (γ t) (X t)) ℓ :=
  Iff.rfl

/-- An `ℓ`-periodic section along `γ` forces `γ` itself to be `ℓ`-periodic. -/
theorem IsPeriodicAlong.periodic_base {γ : ℝ → M} {ℓ : ℝ}
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsPeriodicAlong I γ ℓ X) :
    Function.Periodic γ ℓ := fun t ↦
  congrArg TotalSpace.proj (hX t)

/-- Characterization of `IsPeriodicAlong` via `tangentSpaceCast`: `γ` is `ℓ`-periodic and
`tangentSpaceCast I (γ (t + ℓ)) (γ t) (X (t + ℓ)) = X t` for every `t`. -/
theorem isPeriodicAlong_iff_tangentSpaceCast {γ : ℝ → M} {ℓ : ℝ}
    {X : ∀ t : ℝ, TangentSpace I (γ t)} :
    IsPeriodicAlong I γ ℓ X ↔
      Function.Periodic γ ℓ ∧
        ∀ t, tangentSpaceCast I (γ (t + ℓ)) (γ t) (X (t + ℓ)) = X t := by
  constructor
  · intro hX
    refine ⟨hX.periodic_base, fun t ↦ ?_⟩
    have ht := hX t
    have hproj : γ (t + ℓ) = γ t := hX.periodic_base t
    have h2 : HEq (X (t + ℓ)) (X t) := (TotalSpace.ext_iff.mp ht).2
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast hproj (X (t + ℓ))).trans h2)
  · rintro ⟨hγ, hcast⟩ t
    refine TotalSpace.ext (hγ t) ?_
    exact (TauCeti.heq_tangentSpaceCast (hγ t) (X (t + ℓ))).symm.trans (heq_of_eq (hcast t))

/-- Reading `X (t + ℓ)` via `tangentSpaceCast` for a periodic section along `γ`. -/
theorem IsPeriodicAlong.tangentSpaceCast_eq {γ : ℝ → M} {ℓ : ℝ}
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsPeriodicAlong I γ ℓ X) (t : ℝ) :
    tangentSpaceCast I (γ (t + ℓ)) (γ t) (X (t + ℓ)) = X t :=
  (isPeriodicAlong_iff_tangentSpaceCast.mp hX).2 t

/-- Constructing `IsPeriodicAlong` from base periodicity and `tangentSpaceCast` equality. -/
theorem isPeriodicAlong_of_tangentSpaceCast {γ : ℝ → M} {ℓ : ℝ}
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hγ : Function.Periodic γ ℓ)
    (hcast : ∀ t, tangentSpaceCast I (γ (t + ℓ)) (γ t) (X (t + ℓ)) = X t) :
    IsPeriodicAlong I γ ℓ X :=
  isPeriodicAlong_iff_tangentSpaceCast.mpr ⟨hγ, hcast⟩

/-- The zero section along an `ℓ`-periodic curve is `ℓ`-periodic. -/
theorem isPeriodicAlong_zero {γ : ℝ → M} {ℓ : ℝ} (hγ : Function.Periodic γ ℓ) :
    IsPeriodicAlong I γ ℓ (fun _ ↦ 0) :=
  isPeriodicAlong_of_tangentSpaceCast hγ fun _ ↦ map_zero _

/-- The zero section along `γ` is `ℓ`-periodic if and only if `γ` is `ℓ`-periodic. -/
@[simp]
theorem isPeriodicAlong_zero_iff {γ : ℝ → M} {ℓ : ℝ} :
    IsPeriodicAlong I γ ℓ (fun _ ↦ 0) ↔ Function.Periodic γ ℓ :=
  ⟨IsPeriodicAlong.periodic_base, isPeriodicAlong_zero⟩

/-- The sum of two `ℓ`-periodic sections along `γ` is `ℓ`-periodic. -/
theorem IsPeriodicAlong.add {γ : ℝ → M} {ℓ : ℝ} {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsPeriodicAlong I γ ℓ X) (hY : IsPeriodicAlong I γ ℓ Y) :
    IsPeriodicAlong I γ ℓ (fun t ↦ X t + Y t) :=
  isPeriodicAlong_of_tangentSpaceCast hX.periodic_base fun t ↦ by
    rw [map_add, hX.tangentSpaceCast_eq, hY.tangentSpaceCast_eq]

/-- Scaling an `ℓ`-periodic section along `γ` by an `ℓ`-periodic scalar function preserves
periodicity. -/
theorem IsPeriodicAlong.smul {γ : ℝ → M} {ℓ : ℝ} {f : ℝ → ℝ}
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hf : Function.Periodic f ℓ)
    (hX : IsPeriodicAlong I γ ℓ X) :
    IsPeriodicAlong I γ ℓ (fun t ↦ f t • X t) :=
  isPeriodicAlong_of_tangentSpaceCast hX.periodic_base fun t ↦ by
    rw [map_smul, hf t, hX.tangentSpaceCast_eq]

/-- Negating an `ℓ`-periodic section along `γ` preserves periodicity. -/
theorem IsPeriodicAlong.neg {γ : ℝ → M} {ℓ : ℝ} {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsPeriodicAlong I γ ℓ X) :
    IsPeriodicAlong I γ ℓ (fun t ↦ -X t) :=
  isPeriodicAlong_of_tangentSpaceCast hX.periodic_base fun t ↦ by
    rw [map_neg, hX.tangentSpaceCast_eq]

/-- The difference of two `ℓ`-periodic sections along `γ` is `ℓ`-periodic. -/
theorem IsPeriodicAlong.sub {γ : ℝ → M} {ℓ : ℝ} {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsPeriodicAlong I γ ℓ X) (hY : IsPeriodicAlong I γ ℓ Y) :
    IsPeriodicAlong I γ ℓ (fun t ↦ X t - Y t) :=
  isPeriodicAlong_of_tangentSpaceCast hX.periodic_base fun t ↦ by
    rw [map_sub, hX.tangentSpaceCast_eq, hY.tangentSpaceCast_eq]

/-- A finite sum of `ℓ`-periodic sections along an `ℓ`-periodic curve is `ℓ`-periodic. -/
theorem isPeriodicAlong_finset_sum {ι : Type*} (s : Finset ι) {γ : ℝ → M} {ℓ : ℝ}
    (hγ : Function.Periodic γ ℓ) (U : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (hU : ∀ i ∈ s, IsPeriodicAlong I γ ℓ (U i)) :
    IsPeriodicAlong I γ ℓ (fun t ↦ ∑ i ∈ s, U i t) :=
  isPeriodicAlong_of_tangentSpaceCast hγ fun t ↦ by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hU i hi).tangentSpaceCast_eq t

/-- The velocity of a smooth `ℓ`-periodic curve is `ℓ`-periodic along `γ`. -/
theorem isPeriodicAlong_curveVelocity {γ : ℝ → M} {ℓ : ℝ}
    (_hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hper : Function.Periodic γ ℓ) :
    IsPeriodicAlong I γ ℓ (curveVelocity I γ) := by
  refine isPeriodicAlong_of_tangentSpaceCast hper fun t ↦ ?_
  have hvel := hper.curveVelocity_add (I := I) (t := t)
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (hper t) _).trans (heq_of_eq hvel))

section RiemannianPeriodic

variable [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The pointwise inner product of two `ℓ`-periodic sections along `γ` is `ℓ`-periodic. -/
theorem IsPeriodicAlong.periodic_inner {γ : ℝ → M} {ℓ : ℝ}
    {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsPeriodicAlong I γ ℓ X) (hY : IsPeriodicAlong I γ ℓ Y) :
    Function.Periodic (fun t ↦ ⟪X t, Y t⟫_ℝ) ℓ := fun t ↦ by
  obtain ⟨g, -, hg⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
      (E := fun x : M ↦ TangentSpace I x)
  have hXeq := hX t
  have hYeq := hY t
  change TotalSpace.mk' E (γ (t + ℓ)) (X (t + ℓ)) = TotalSpace.mk' E (γ t) (X t) at hXeq
  change TotalSpace.mk' E (γ (t + ℓ)) (Y (t + ℓ)) = TotalSpace.mk' E (γ t) (Y t) at hYeq
  let evalPair : TangentBundle I M → TangentBundle I M → ℝ := fun p q ↦
    g p.proj p.2 (tangentSpaceCast I q.proj p.proj q.2)
  have heq_eval : evalPair (TotalSpace.mk' E (γ (t + ℓ)) (X (t + ℓ)))
      (TotalSpace.mk' E (γ (t + ℓ)) (Y (t + ℓ))) =
      evalPair (TotalSpace.mk' E (γ t) (X t)) (TotalSpace.mk' E (γ t) (Y t)) := by
    rw [hXeq, hYeq]
  have hid : ∀ (x : M) (v : TangentSpace I x), tangentSpaceCast I x x v = v := fun x v ↦
    eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v)
  simpa only [evalPair, hg, TotalSpace.mk', hid] using heq_eval

/-- The Levi–Civita covariant derivative along `γ` of a smooth `ℓ`-periodic section is
`ℓ`-periodic along `γ`. -/
theorem IsPeriodicAlong.alongCurve_leviCivita [FiniteDimensional ℝ E] {γ : ℝ → M} {ℓ : ℝ}
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsSmoothSectionAlong I γ X)
    (hper : IsPeriodicAlong I γ ℓ X) :
    IsPeriodicAlong I γ ℓ (alongCurve (leviCivitaConnection I M) γ X) := by
  have hγ := hX.contMDiff_base
  have hγper := hper.periodic_base
  refine isPeriodicAlong_of_tangentSpaceCast hγper fun t ↦ ?_
  have hφ : DifferentiableAt ℝ (fun r : ℝ ↦ r + ℓ) t := differentiableAt_id.add_const ℓ
  have hγd : DifferentiableAt ℝ (extChartAt I (γ (t + ℓ)) ∘ γ) (t + ℓ) :=
    ((mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ (t + ℓ)))).comp (t + ℓ)
      (hγ.mdifferentiable (by simp) (t + ℓ))).differentiableAt
  have hXd : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ X (γ (t + ℓ))) (t + ℓ) :=
    hX.differentiableAt_sectionCoord (t + ℓ)
  have hcomp := alongCurve_comp (leviCivitaConnection I M) γ X (fun r ↦ r + ℓ) hφ hγd hXd
  rw [show deriv (fun r : ℝ ↦ r + ℓ) t = 1 from
    ((hasDerivAt_id t).add_const ℓ).deriv, one_smul] at hcomp
  have hsame : ∀ s, TotalSpace.mk' E ((γ ∘ fun r ↦ r + ℓ) s) (X (s + ℓ)) =
      TotalSpace.mk' E (γ s) (X s) := fun s ↦ hper s
  have hsc : sectionCoord ℝ (F := E) (γ ∘ fun r ↦ r + ℓ) (fun r ↦ X (r + ℓ)) (γ t) =
      sectionCoord ℝ (F := E) γ X (γ t) := funext fun s ↦ by
    rw [sectionCoord_apply, sectionCoord_apply]
    exact congrArg (fun z : TangentBundle I M ↦
      (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ z.proj z.2) (hsame s)
  have hchart : extChartAt I (γ t) ∘ (γ ∘ fun r ↦ r + ℓ) = extChartAt I (γ t) ∘ γ :=
    funext fun s ↦ congrArg (extChartAt I (γ t)) (hγper s)
  have hpt : (γ ∘ fun r ↦ r + ℓ) t = γ t := hγper t
  have haux : ∀ (q : M) (hq : q = γ t),
      HEq (TotalSpace.mk' E q ((trivializationAt E (TangentSpace I) q).symmL ℝ q
        (derivWithin (sectionCoord ℝ (F := E) (γ ∘ fun r ↦ r + ℓ) (fun r ↦ X (r + ℓ)) q) univ t +
          christoffelMap (Module.finBasis ℝ E)
            ((leviCivitaConnection I M).isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) q).baseSet)) q
            (sectionCoord ℝ (F := E) (γ ∘ fun r ↦ r + ℓ) (fun r ↦ X (r + ℓ)) q t)
            (derivWithin (extChartAt I q ∘ (γ ∘ fun r ↦ r + ℓ)) univ t))))
        (TotalSpace.mk' E (γ t) (alongCurve (leviCivitaConnection I M) γ X t)) := by
    intro q hq
    subst hq
    rw [hsc, hchart, alongCurve_apply, alongCurveInChartWithin_apply]
  have htot : TotalSpace.mk' E (γ (t + ℓ))
      (alongCurve (leviCivitaConnection I M) γ X (t + ℓ)) =
      TotalSpace.mk' E (γ t) (alongCurve (leviCivitaConnection I M) γ X t) := by
    rw [← hcomp]
    refine eq_of_heq ?_
    change HEq (TotalSpace.mk' E ((γ ∘ fun r ↦ r + ℓ) t)
        (alongCurve (leviCivitaConnection I M) (γ ∘ fun r ↦ r + ℓ) (fun r ↦ X (r + ℓ)) t))
      (TotalSpace.mk' E (γ t) (alongCurve (leviCivitaConnection I M) γ X t))
    simpa only [alongCurve_apply, alongCurveInChartWithin_apply] using
      haux ((γ ∘ fun r ↦ r + ℓ) t) hpt
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast hpt _).trans (TotalSpace.ext_iff.mp htot).2)

end RiemannianPeriodic

end PeriodicSections

/-! ### 2. Distributions along a curve, projections, and induced connection -/

section Distributions

section BasicDistributions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section SmoothDistDef

variable [IsManifold I ∞ M]

variable (I) in
/-- A rank-`r` smooth distribution along a curve `γ : ℝ → M` is a family of `r`-dimensional
subspaces `D t ≤ T_{γ t} M` whose fibrewise orthogonal projections preserve smooth sections along
`γ`. -/
def IsDistributionAlong (γ : ℝ → M) (r : ℕ)
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))) : Prop :=
  (∀ t, Module.finrank ℝ (D t) = r) ∧
    ∀ X, IsSmoothSectionAlong I γ X →
      IsSmoothSectionAlong I γ (fun t ↦ ↑((D t).starProjection (X t)))

theorem isDistributionAlong_def (γ : ℝ → M) (r : ℕ)
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))) :
    IsDistributionAlong I γ r D ↔
      (∀ t, Module.finrank ℝ (D t) = r) ∧
        ∀ X, IsSmoothSectionAlong I γ X →
          IsSmoothSectionAlong I γ (fun t ↦ ↑((D t).starProjection (X t))) :=
  Iff.rfl

/-- The rank of a distribution along a curve at every parameter. -/
theorem IsDistributionAlong.finrank_eq {γ : ℝ → M} {r : ℕ}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))}
    (hD : IsDistributionAlong I γ r D) (t : ℝ) : Module.finrank ℝ (D t) = r :=
  hD.1 t

/-- The rank of a distribution along a curve is at most the dimension of the manifold. -/
theorem IsDistributionAlong.rank_le {γ : ℝ → M} {r : ℕ}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))}
    (hD : IsDistributionAlong I γ r D) : r ≤ Module.finrank ℝ E := by
  have hle := Submodule.finrank_le (D 0)
  rw [IsDistributionAlong.finrank_eq hD 0, TauCeti.finrank_tangentSpace (I := I) (γ 0)] at hle
  exact hle

end SmoothDistDef

section DistributionOperations

omit [FiniteDimensional ℝ E] in
/-- The fibrewise orthogonal complement distribution `D^⊥` along a curve. -/
def orthDistribution {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))) :
    ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)) :=
  fun t ↦ (D t)ᗮ

omit [FiniteDimensional ℝ E] in
theorem orthDistribution_def {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (t : ℝ) : orthDistribution D t = (D t)ᗮ := by
  rfl

/-- Tangential projection $\pi_{\mathcal{D}} X = X^v$ onto a distribution `D` along `γ`. -/
def tangentialProj {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I (γ t) :=
  (D t).starProjection (X t)

theorem tangentialProj_def {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj D X t = (D t).starProjection (X t) := by
  rfl

/-- Normal projection $\pi^\perp_{\mathcal{D}} X = X^h$ onto `D^⊥` along `γ`. -/
def normalProj {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I (γ t) :=
  (orthDistribution D t).starProjection (X t)

theorem normalProj_def {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    normalProj D X t = (orthDistribution D t).starProjection (X t) := by
  rfl

@[simp]
theorem tangentialProj_zero {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (t : ℝ) : tangentialProj D (fun _ ↦ 0) t = 0 := by
  rw [tangentialProj_def, map_zero]

@[simp]
theorem tangentialProj_add {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj D (fun s ↦ X s + Y s) t = tangentialProj D X t + tangentialProj D Y t := by
  rw [tangentialProj_def, tangentialProj_def, tangentialProj_def, map_add]

@[simp]
theorem tangentialProj_neg {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj D (fun s ↦ -X s) t = -tangentialProj D X t := by
  rw [tangentialProj_def, tangentialProj_def, map_neg]

@[simp]
theorem tangentialProj_sub {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj D (fun s ↦ X s - Y s) t = tangentialProj D X t - tangentialProj D Y t := by
  rw [tangentialProj_def, tangentialProj_def, tangentialProj_def, map_sub]

@[simp]
theorem tangentialProj_smul {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (f : ℝ → ℝ) (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj D (fun s ↦ f s • X s) t = f t • tangentialProj D X t := by
  rw [tangentialProj_def, tangentialProj_def, map_smul]

@[simp]
theorem tangentialProj_mem {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj D X t ∈ D t :=
  (D t).starProjection_apply_mem (X t)

@[simp]
theorem normalProj_mem {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    normalProj D X t ∈ orthDistribution D t :=
  (orthDistribution D t).starProjection_apply_mem (X t)

/-- The ambient tangent space at `γ t` splits as `D t ⊕ (D t)^⊥`. -/
theorem isCompl_orthDistribution {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))) (t : ℝ) :
    IsCompl (D t) (orthDistribution D t) := by
  rw [orthDistribution_def]
  exact (D t).isCompl_orthogonal

/-- Orthogonal splitting `X^v + X^h = X` of a tangent field along `γ`. -/
@[simp]
theorem tangentialProj_add_normalProj {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj D X t + normalProj D X t = X t := by
  rw [tangentialProj_def, normalProj_def, orthDistribution_def]
  exact (D t).starProjection_add_starProjection_orthogonal (X t)

theorem normalProj_eq_sub_tangentialProj {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    normalProj D X t = X t - tangentialProj D X t := by
  rw [normalProj_def, tangentialProj_def, orthDistribution_def]
  exact (D t).starProjection_orthogonal_val (X t)

@[simp]
theorem tangentialProj_tangentialProj {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj D (tangentialProj D X) t = tangentialProj D X t := by
  rw [tangentialProj_def]
  exact (D t).starProjection_eq_self_iff.mpr (tangentialProj_mem D X t)

@[simp]
theorem normalProj_normalProj {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    normalProj D (normalProj D X) t = normalProj D X t := by
  rw [normalProj_def]
  exact (orthDistribution D t).starProjection_eq_self_iff.mpr (normalProj_mem D X t)

theorem tangentialProj_eq_self_of_mem {γ : ℝ → M}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))} {X : ∀ t : ℝ, TangentSpace I (γ t)}
    {t : ℝ} (hX : X t ∈ D t) : tangentialProj D X t = X t := by
  rw [tangentialProj_def]
  exact (D t).starProjection_eq_self_iff.mpr hX

theorem tangentialProj_eq_zero_of_mem_orth {γ : ℝ → M}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))} {X : ∀ t : ℝ, TangentSpace I (γ t)}
    {t : ℝ} (hX : X t ∈ orthDistribution D t) : tangentialProj D X t = 0 := by
  rw [tangentialProj_def, ← Submodule.coe_orthogonalProjectionOnto_apply]
  rw [orthDistribution_def] at hX
  exact congrArg Subtype.val ((D t).orthogonalProjectionOnto_apply_of_mem_orthogonal hX)

theorem inner_tangentialProj_left {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    ⟪tangentialProj D X t, Y t⟫_ℝ = ⟪X t, tangentialProj D Y t⟫_ℝ := by
  rw [tangentialProj_def, tangentialProj_def]
  exact (D t).inner_starProjection_left_eq_right (X t) (Y t)

theorem inner_tangentialProj_eq_self_of_mem {γ : ℝ → M}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))} {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    {t : ℝ} (hY : Y t ∈ D t) :
    ⟪tangentialProj D X t, Y t⟫_ℝ = ⟪X t, Y t⟫_ℝ := by
  rw [inner_tangentialProj_left, tangentialProj_eq_self_of_mem hY]

@[simp]
theorem inner_tangentialProj_normalProj {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    ⟪tangentialProj D X t, normalProj D Y t⟫_ℝ = 0 := by
  have h1 := tangentialProj_mem D X t
  have h2 := normalProj_mem D Y t
  rw [orthDistribution_def] at h2
  exact Submodule.inner_right_of_mem_orthogonal h1 h2

end DistributionOperations

section InducedConnection

variable [IsManifold I ∞ M]

/-- Smoothness preservation for tangential projection along a smooth distribution. -/
theorem IsDistributionAlong.smooth_tangentialProj {γ : ℝ → M} {r : ℕ}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))}
    (hD : IsDistributionAlong I γ r D) {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) :
    IsSmoothSectionAlong I γ (tangentialProj D X) :=
  hD.2 X hX

/-- Smoothness preservation for normal projection along a smooth distribution. -/
theorem IsDistributionAlong.smooth_normalProj {γ : ℝ → M} {r : ℕ}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))}
    (hD : IsDistributionAlong I γ r D) {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) :
    IsSmoothSectionAlong I γ (normalProj D X) := by
  have heq : normalProj D X = fun t ↦ X t - tangentialProj D X t :=
    funext (normalProj_eq_sub_tangentialProj D X)
  rw [heq]
  exact hX.sub (IsDistributionAlong.smooth_tangentialProj hD hX)

/-- The orthogonal complement of a rank-`r` smooth distribution along `γ` is a rank-`m - r`
smooth distribution along `γ`. -/
theorem IsDistributionAlong.orth {γ : ℝ → M} {r : ℕ}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))}
    (hD : IsDistributionAlong I γ r D) :
    IsDistributionAlong I γ (Module.finrank ℝ E - r) (orthDistribution D) := by
  refine ⟨fun t ↦ ?_, fun X hX ↦ IsDistributionAlong.smooth_normalProj hD hX⟩
  have hsum := (D t).finrank_add_finrank_orthogonal
  rw [IsDistributionAlong.finrank_eq hD t, TauCeti.finrank_tangentSpace (I := I) (γ t)] at hsum
  rw [orthDistribution_def]
  omega

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The induced covariant derivative on a distribution `D` along `γ`:
`(D_t^{\mathcal{D}} X)(t) := \pi_{\mathcal{D}} (D_t X)(t)`. -/
def inducedCovDeriv {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I (γ t) :=
  tangentialProj D (alongCurve (leviCivitaConnection I M) γ X) t

theorem inducedCovDeriv_def {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    inducedCovDeriv I D X t =
      tangentialProj D (alongCurve (leviCivitaConnection I M) γ X) t := by
  rfl

variable (I) in
/-- A section `X` along `γ` is parallel in `D` on a parameter set `s` if `X t ∈ D t` and
`inducedCovDeriv I D X t = 0` for all `t ∈ s`. -/
def IsParallelInDistributionOn {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (s : Set ℝ) (X : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  (∀ t ∈ s, X t ∈ D t) ∧ ∀ t ∈ s, inducedCovDeriv I D X t = 0

theorem isParallelInDistributionOn_def {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))) (s : Set ℝ)
    (X : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsParallelInDistributionOn I D s X ↔
      (∀ t ∈ s, X t ∈ D t) ∧ ∀ t ∈ s, inducedCovDeriv I D X t = 0 :=
  Iff.rfl

variable (I) in
/-- A section `X` along `γ` is globally parallel in `D` if `X t ∈ D t` and
`inducedCovDeriv I D X t = 0` for all `t : ℝ`. -/
def IsParallelInDistribution {γ : ℝ → M} (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  (∀ t, X t ∈ D t) ∧ ∀ t, inducedCovDeriv I D X t = 0

theorem isParallelInDistribution_def {γ : ℝ → M}
    (D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsParallelInDistribution I D X ↔
      (∀ t, X t ∈ D t) ∧ ∀ t, inducedCovDeriv I D X t = 0 :=
  Iff.rfl

/-- Smoothness of `inducedCovDeriv` for a smooth distribution along `γ`. -/
theorem IsDistributionAlong.smooth_inducedCovDeriv {γ : ℝ → M} {r : ℕ}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))}
    (hD : IsDistributionAlong I γ r D) {X : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) :
    IsSmoothSectionAlong I γ (inducedCovDeriv I D X) :=
  IsDistributionAlong.smooth_tangentialProj hD hX.alongCurve_leviCivita

/-- **Metric compatibility of the induced connection**: for smooth sections `X, Y` taking values in
`D`, `d/dt ⟪X t, Y t⟫ = ⟪D_t^{\mathcal{D}} X, Y⟫ + ⟪X, D_t^{\mathcal{D}} Y⟫`. -/
theorem hasDerivAt_inner_inducedCovDeriv {γ : ℝ → M}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))}
    {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) (hY : IsSmoothSectionAlong I γ Y)
    (hXD : ∀ t, X t ∈ D t) (hYD : ∀ t, Y t ∈ D t) (t : ℝ) :
    HasDerivAt (fun s ↦ ⟪X s, Y s⟫_ℝ)
      (⟪inducedCovDeriv I D X t, Y t⟫_ℝ + ⟪X t, inducedCovDeriv I D Y t⟫_ℝ) t := by
  have hγ := hX.contMDiff_base.mdifferentiable (by simp) t
  have hd := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
    hγ (hX.differentiableAt_sectionCoord t) (hY.differentiableAt_sectionCoord t)
  refine hd.congr_deriv (congrArg₂ (· + ·) ?_ ?_)
  · rw [inducedCovDeriv_def, inner_tangentialProj_eq_self_of_mem (hYD t)]
  · calc
      ⟪X t, alongCurve (leviCivitaConnection I M) γ Y t⟫_ℝ
          = ⟪alongCurve (leviCivitaConnection I M) γ Y t, X t⟫_ℝ := real_inner_comm _ _
      _ = ⟪tangentialProj D (alongCurve (leviCivitaConnection I M) γ Y) t, X t⟫_ℝ :=
          (inner_tangentialProj_eq_self_of_mem (hXD t)).symm
      _ = ⟪X t, inducedCovDeriv I D Y t⟫_ℝ := by rw [inducedCovDeriv_def, real_inner_comm]

/-- Inner products of smooth sections that are `D`-parallel on a preconnected set `s` are
constant on `s`. -/
theorem inner_eq_of_isParallelInDistributionOn {γ : ℝ → M}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))} {s : Set ℝ}
    (hs : IsPreconnected s) {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) (hY : IsSmoothSectionAlong I γ Y)
    (hXp : IsParallelInDistributionOn I D s X)
    (hYp : IsParallelInDistributionOn I D s Y)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ⟪X a, Y a⟫_ℝ = ⟪X b, Y b⟫_ℝ := by
  have hderiv (t : ℝ) (ht : t ∈ s) :
      HasDerivWithinAt (fun r ↦ ⟪X r, Y r⟫_ℝ) 0 s t := by
    have hγ := hX.contMDiff_base.mdifferentiable (by simp) t
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivAt_inner_alongCurve
        hγ (hX.differentiableAt_sectionCoord t) (hY.differentiableAt_sectionCoord t)
    have h1 : ⟪alongCurve (leviCivitaConnection I M) γ X t, Y t⟫_ℝ = 0 := by
      rw [← inner_tangentialProj_eq_self_of_mem (hYp.1 t ht), ← inducedCovDeriv_def,
        hXp.2 t ht, inner_zero_left]
    have h2 : ⟪X t, alongCurve (leviCivitaConnection I M) γ Y t⟫_ℝ = 0 := by
      rw [real_inner_comm, ← inner_tangentialProj_eq_self_of_mem (hXp.1 t ht),
        ← inducedCovDeriv_def, hYp.2 t ht, inner_zero_left]
    rw [h1, h2, add_zero] at hd
    exact hd.hasDerivWithinAt
  have hconv : Convex ℝ s := Real.convex_iff_isPreconnected.mpr hs
  have h0 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (C := 0)
    (fun _ _ ↦ by simp) ha hb
  simpa [sub_eq_zero, eq_comm] using h0

/-- **Uniqueness of parallel sections in `D`**: two smooth sections parallel in `D` on a
preconnected set `s` that agree at one point `a ∈ s` agree on all of `s`. -/
theorem eqOn_of_isParallelInDistributionOn {γ : ℝ → M}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))} {s : Set ℝ}
    (hs : IsPreconnected s) {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) (hY : IsSmoothSectionAlong I γ Y)
    (hXp : IsParallelInDistributionOn I D s X)
    (hYp : IsParallelInDistributionOn I D s Y)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hinit : X a = Y a) :
    X b = Y b := by
  have hXX := inner_eq_of_isParallelInDistributionOn hs hX hX hXp hXp hb ha
  have hXY := inner_eq_of_isParallelInDistributionOn hs hX hY hXp hYp hb ha
  have hYX := inner_eq_of_isParallelInDistributionOn hs hY hX hYp hXp hb ha
  have hYY := inner_eq_of_isParallelInDistributionOn hs hY hY hYp hYp hb ha
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hXX, hXY, hYX, hYY, hinit]
  ring

/-- Global uniqueness for smooth sections parallel in `D` on all of `ℝ`. -/
theorem eq_of_isParallelInDistribution {γ : ℝ → M}
    {D : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))}
    {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX : IsSmoothSectionAlong I γ X) (hY : IsSmoothSectionAlong I γ Y)
    (hXp : IsParallelInDistribution I D X)
    (hYp : IsParallelInDistribution I D Y)
    {a : ℝ} (hinit : X a = Y a) (t : ℝ) :
    X t = Y t :=
  eqOn_of_isParallelInDistributionOn isPreconnected_univ hX hY
    ⟨fun s _ ↦ hXp.1 s, fun s _ ↦ hXp.2 s⟩
    ⟨fun s _ ↦ hYp.1 s, fun s _ ↦ hYp.2 s⟩
    (mem_univ a) (mem_univ t) hinit

end InducedConnection

/-! ### Orthogonal complement of a smooth pointwise-orthonormal tuple -/

section OrthoComplSpan

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The span of a tuple `U : Fin k → ∀ t, TangentSpace I (γ t)` at each parameter `t`. -/
def orthoSpan {k : ℕ} {γ : ℝ → M} (U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) :
    ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)) :=
  fun t ↦ Submodule.span ℝ (Set.range fun i ↦ U i t)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem orthoSpan_def {k : ℕ} {γ : ℝ → M} (U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    orthoSpan U t = Submodule.span ℝ (Set.range fun i ↦ U i t) := by
  rfl

omit [FiniteDimensional ℝ E] in
/-- The orthogonal-complement distribution `(span U)^⊥` along `γ`. -/
def orthoComplSpan {k : ℕ} {γ : ℝ → M} (U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) :
    ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)) :=
  orthDistribution (orthoSpan U)

omit [FiniteDimensional ℝ E] in
theorem orthoComplSpan_def {k : ℕ} {γ : ℝ → M} (U : Fin k → ∀ t : ℝ, TangentSpace I (γ t))
    (t : ℝ) : orthoComplSpan U t = (orthoSpan U t)ᗮ := by
  rw [orthoComplSpan, orthDistribution_def]

omit [FiniteDimensional ℝ E] in
@[simp]
theorem mem_orthoComplSpan_iff {k : ℕ} {γ : ℝ → M}
    (U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) {t : ℝ} {v : TangentSpace I (γ t)} :
    v ∈ orthoComplSpan U t ↔ ∀ i, ⟪U i t, v⟫_ℝ = 0 := by
  rw [orthoComplSpan_def, orthoSpan_def]
  exact (Submodule.mem_orthogonalBilin_span (B := innerₛₗ ℝ)).trans Set.forall_mem_range

/-- Explicit projection formula onto `(span U)^⊥` when `U · t` is orthonormal:
`\pi_{(span U)^\perp} X(t) = X(t) - \sum_i \langle X(t), U_i(t)\rangle U_i(t)`. -/
theorem tangentialProj_orthoComplSpan {k : ℕ} {γ : ℝ → M}
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hU : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj (orthoComplSpan U) X t =
      X t - ∑ i : Fin k, ⟪X t, U i t⟫_ℝ • U i t := by
  rw [tangentialProj_def]
  refine (orthoComplSpan U t).eq_starProjection_of_mem_orthogonal'
    (z := ∑ i : Fin k, ⟪X t, U i t⟫_ℝ • U i t) ?_ ?_ ?_
  · rw [mem_orthoComplSpan_iff]
    intro i
    rw [inner_sub_right, inner_sum]
    simp only [real_inner_smul_right, orthonormal_iff_ite.mp (hU t), mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, real_inner_comm, sub_self]
  · rw [orthoComplSpan_def, Submodule.orthogonal_orthogonal, orthoSpan_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · abel

/-- Explicit projection formula onto `span U` when `U · t` is orthonormal. -/
theorem tangentialProj_orthoSpan {k : ℕ} {γ : ℝ → M}
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hU : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj (orthoSpan U) X t = ∑ i : Fin k, ⟪X t, U i t⟫_ℝ • U i t := by
  have h1 := tangentialProj_add_normalProj (orthoSpan U) X t
  have h2 := tangentialProj_orthoComplSpan hU X t
  rw [normalProj_def] at h1
  change tangentialProj (orthoSpan U) X t + tangentialProj (orthoComplSpan U) X t = X t at h1
  rw [h2] at h1
  have h3 := sub_eq_iff_eq_add.mpr h1.symm
  rw [sub_eq_add_neg, neg_sub, add_comm] at h3
  have h4 := congrArg (fun v ↦ v - X t) h3
  simpa using h4.symm

section SmoothOrthoCompl

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smoothness of `tangentialProj (orthoComplSpan U) X` for smooth `U` and `X`. -/
theorem isSmoothSectionAlong_tangentialProj_orthoComplSpan {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsSmoothSectionAlong I γ X) :
    IsSmoothSectionAlong I γ (tangentialProj (orthoComplSpan U) X) := by
  have heq : tangentialProj (orthoComplSpan U) X =
      fun t ↦ X t - ∑ i : Fin k, ⟪X t, U i t⟫_ℝ • U i t :=
    funext (tangentialProj_orthoComplSpan hUo X)
  rw [heq]
  refine hX.sub (isSmoothSectionAlong_finset_sum Finset.univ hγ _ fun i _ ↦ ?_)
  exact (hUs i).smul (hX.contDiff_inner (hUs i))

/-- Periodicity of `tangentialProj (orthoComplSpan U) X` for `ℓ`-periodic `U` and `X`. -/
theorem isPeriodicAlong_tangentialProj_orthoComplSpan {k : ℕ} {γ : ℝ → M} {ℓ : ℝ}
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUp : ∀ i, IsPeriodicAlong I γ ℓ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsPeriodicAlong I γ ℓ X) :
    IsPeriodicAlong I γ ℓ (tangentialProj (orthoComplSpan U) X) := by
  have heq : tangentialProj (orthoComplSpan U) X =
      fun t ↦ X t - ∑ i : Fin k, ⟪X t, U i t⟫_ℝ • U i t :=
    funext (tangentialProj_orthoComplSpan hUo X)
  rw [heq]
  refine hX.sub (isPeriodicAlong_finset_sum Finset.univ hX.periodic_base _ fun i _ ↦ ?_)
  exact (hUp i).smul (hX.periodic_inner (hUp i))

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The dimension of a pointwise-orthonormal `k`-tuple is at most `finrank ℝ E`. -/
theorem rank_le_of_orthonormal {k : ℕ} {γ : ℝ → M}
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t)) :
    k ≤ Module.finrank ℝ E := by
  have hcard : Module.finrank ℝ (orthoSpan U 0) = k := by
    rw [orthoSpan_def, finrank_span_eq_card (hUo 0).linearIndependent, Fintype.card_fin]
  have hle := Submodule.finrank_le (orthoSpan U 0)
  rw [hcard, TauCeti.finrank_tangentSpace (I := I) (γ 0)] at hle
  exact hle

/-- The span of a smooth pointwise-orthonormal tuple is a smooth rank-`k` distribution along `γ`. -/
theorem isDistributionAlong_orthoSpan {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t)) :
    IsDistributionAlong I γ k (orthoSpan U) := by
  refine ⟨fun t ↦ ?_, fun X hX ↦ ?_⟩
  · rw [orthoSpan_def, finrank_span_eq_card (hUo t).linearIndependent, Fintype.card_fin]
  · change IsSmoothSectionAlong I γ (tangentialProj (orthoSpan U) X)
    have heq : tangentialProj (orthoSpan U) X =
        fun t ↦ ∑ i : Fin k, ⟪X t, U i t⟫_ℝ • U i t :=
      funext (tangentialProj_orthoSpan hUo X)
    rw [heq]
    exact isSmoothSectionAlong_finset_sum Finset.univ hγ _ fun i _ ↦
      (hUs i).smul (hX.contDiff_inner (hUs i))

/-- The orthogonal complement of a smooth pointwise-orthonormal `k`-tuple is a smooth
rank-`(m - k)` distribution along `γ`. -/
theorem isDistributionAlong_orthoComplSpan {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t)) :
    IsDistributionAlong I γ (Module.finrank ℝ E - k) (orthoComplSpan U) :=
  (isDistributionAlong_orthoSpan hγ hUs hUo).orth

/-- **ODE characterization of parallel transport in `(span U)^⊥`**: for a smooth section `X`
lying in `(span U)^⊥`, `D_t^{(span U)^\perp} X = 0` at `t` if and only if
`D_t X + \sum_i \langle X, D_t U_i \rangle U_i = 0` at `t`. -/
theorem inducedCovDeriv_orthoComplSpan_eq_zero_iff {k : ℕ} {γ : ℝ → M}
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsSmoothSectionAlong I γ X)
    (hXU : ∀ t, X t ∈ orthoComplSpan U t) (t : ℝ) :
    inducedCovDeriv I (orthoComplSpan U) X t = 0 ↔
      alongCurve (leviCivitaConnection I M) γ X t +
        ∑ i : Fin k, ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0 := by
  have hγd := hX.contMDiff_base.mdifferentiable (by simp) t
  have hderiv (i : Fin k) :
      ⟪alongCurve (leviCivitaConnection I M) γ X t, U i t⟫_ℝ =
        -⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ := by
    have h0 : (fun s ↦ ⟪X s, U i s⟫_ℝ) = fun _ ↦ 0 := funext fun s ↦ by
      rw [real_inner_comm]
      exact (mem_orthoComplSpan_iff U).mp (hXU s) i
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivAt_inner_alongCurve hγd (hX.differentiableAt_sectionCoord t)
        ((hUs i).differentiableAt_sectionCoord t)
    have hconst : HasDerivAt (fun s ↦ ⟪X s, U i s⟫_ℝ) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
    exact eq_neg_of_add_eq_zero_left (hd.unique hconst)
  rw [inducedCovDeriv_def, tangentialProj_orthoComplSpan hUo]
  have hsum :
      alongCurve (leviCivitaConnection I M) γ X t -
          ∑ i : Fin k, ⟪alongCurve (leviCivitaConnection I M) γ X t, U i t⟫_ℝ • U i t =
        alongCurve (leviCivitaConnection I M) γ X t +
          ∑ i : Fin k, ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hderiv i, neg_smul, neg_neg]
  rw [hsum]

end SmoothOrthoCompl

end OrthoComplSpan

end BasicDistributions

end Distributions

end Papers.arxiv_2308_12684
