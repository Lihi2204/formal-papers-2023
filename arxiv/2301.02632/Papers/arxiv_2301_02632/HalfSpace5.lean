module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mobin Ahmad, Gazala, Mohd Bila, "A note on
   $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons", arXiv:2301.02632 (v1),
   https://arxiv.org/abs/2301.02632. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Five-Dimensional Open Half-Space Manifold Coordinates

This module sets up the smooth manifold `halfSpace5 = {(x_1, …, x_5) ∈ ℝ^5 : x_5 > 0}` (indexed
`0..4` as `0 < x 4`), provides smooth section constructors via `TauCeti.Manifold`, defines the flat
coordinate covariant derivative `flatConn5` on `halfSpace5`, and proves its torsion-freeness and
vanishing curvature on constant vector fields.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Set Topology VectorField
open scoped ContDiff Manifold TauCeti

namespace Papers.arxiv_2301_02632

/-- Five-dimensional Euclidean model space `ℝ^5`. -/
abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- The 5-dimensional open half-space `M^5 = {(x_1, …, x_5) ∈ ℝ^5 : x_5 > 0}` (0-indexed as
`0 < x 4`). -/
def halfSpace5 : TopologicalSpace.Opens E5 where
  carrier := {x : E5 | 0 < x 4}
  is_open' := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).continuous

/-- Canonical basepoint `(0, 0, 0, 0, 1) ∈ halfSpace5`. -/
def basePoint5 : halfSpace5 :=
  ⟨EuclideanSpace.single 4 1, by simp [halfSpace5]⟩

@[simp]
theorem basePoint5_val : (basePoint5 : E5) = EuclideanSpace.single 4 1 := by
  simp [basePoint5]

instance : Nonempty halfSpace5 := ⟨basePoint5⟩

private lemma convex_halfSpace5 : Convex ℝ (halfSpace5 : Set E5) := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y) 4
  have hx' : 0 < x 4 := hx
  have hy' : 0 < y 4 := hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy'
  · linarith [mul_pos ha' hx', mul_nonneg hb hy'.le]

instance : PreconnectedSpace halfSpace5 :=
  Subtype.preconnectedSpace (Convex.isPreconnected convex_halfSpace5)

private lemma chartAt_halfSpace5_symm (x : halfSpace5) {z : E5} (hz : z ∈ halfSpace5) :
    (chartAt E5 x).symm z = ⟨z, hz⟩ := by
  let p : halfSpace5 := ⟨z, hz⟩
  have hval : (chartAt E5 x) p = z := rfl
  have hsrc : p ∈ (chartAt E5 x).source := by simp [TopologicalSpace.Opens.chartAt_eq]
  calc (chartAt E5 x).symm z
      = (chartAt E5 x).symm ((chartAt E5 x) p) := by rw [hval]
    _ = p := (chartAt E5 x).left_inv hsrc

/-- The tangent bundle transition map on `halfSpace5` is the identity. -/
theorem tangentCoordChange_halfSpace5 (x y : halfSpace5) :
    tangentCoordChange (𝓡 5) x y y = ContinuousLinearMap.id ℝ E5 := by
  ext v
  have heq : ((extChartAt (𝓡 5) y).toFun ∘ (extChartAt (𝓡 5) x).symm) =ᶠ[
      𝓝 (extChartAt (𝓡 5) x y)] id := by
    filter_upwards [halfSpace5.isOpen.mem_nhds y.2] with z hz
    change (chartAt E5 y) ((chartAt E5 x).symm z) = z
    rw [chartAt_halfSpace5_symm x hz]
    rfl
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    heq.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

private lemma fderivWithin_halfSpace5_apply (x y z : halfSpace5) (v : E5) :
    fderivWithin ℝ ((extChartAt (𝓡 5) y).toFun ∘ (extChartAt (𝓡 5) x).symm)
      (range (𝓡 5)) (extChartAt (𝓡 5) x z) v = v := by
  have heq : ((extChartAt (𝓡 5) y).toFun ∘ (extChartAt (𝓡 5) x).symm) =ᶠ[
      𝓝 (extChartAt (𝓡 5) x z)] id := by
    filter_upwards [halfSpace5.isOpen.mem_nhds z.2] with w hw
    change (chartAt E5 y) ((chartAt E5 x).symm w) = w
    rw [chartAt_halfSpace5_symm x hw]
    rfl
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ,
    heq.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

private lemma trivializationAt_halfSpace5_continuousLinearMapAt (x y : halfSpace5)
    (v : TangentSpace (𝓡 5) y) :
    (trivializationAt E5 (TangentSpace (𝓡 5)) x).continuousLinearMapAt ℝ y v =
      tangentSpaceCastModel (𝓡 5) y v := by
  have hy : y ∈ (chartAt E5 x).source := by simp [TopologicalSpace.Opens.chartAt_eq]
  have hc := DFunLike.congr_fun
    (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := 𝓡 5) hy) v
  rw [tangentBundleCore_coordChange_achart] at hc
  exact hc.trans (fderivWithin_halfSpace5_apply y x y (tangentSpaceCastModel (𝓡 5) y v))

private lemma trivializationAt_halfSpace5_symmL (x y : halfSpace5) (v : E5) :
    (trivializationAt E5 (TangentSpace (𝓡 5)) x).symmL ℝ y v =
      (tangentSpaceCastModel (𝓡 5) y).symm v := by
  have hy : y ∈ (chartAt E5 x).source := by simp [TopologicalSpace.Opens.chartAt_eq]
  have hc := DFunLike.congr_fun
    (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡 5) hy) v
  rw [tangentBundleCore_coordChange_achart] at hc
  exact hc.trans (congrArg (tangentSpaceCastModel (𝓡 5) y).symm
    (fderivWithin_halfSpace5_apply x y y v))

private lemma trivializationAt_halfSpace5_snd (x y : halfSpace5)
    (v : TangentSpace (𝓡 5) y) :
    (trivializationAt E5 (TangentSpace (𝓡 5)) x ⟨y, v⟩).2 =
      tangentSpaceCastModel (𝓡 5) y v := by
  rw [TangentBundle.trivializationAt_apply]
  exact fderivWithin_halfSpace5_apply y x y (tangentSpaceCastModel (𝓡 5) y v)

/-- Smooth vector fields on `halfSpace5` induced by `ContDiff ℝ ∞` maps `E5 → E5`. -/
theorem contMDiff_tangentSection_of_contDiff {f : E5 → E5} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓡 5) (𝓡 5).tangent ∞
      (T% (fun y : halfSpace5 ↦ (tangentSpaceCastModel (𝓡 5) y).symm (f y.1))) := by
  intro x
  rw [contMDiffAt_section_iff]
  have hcomp : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (fun y : halfSpace5 ↦ f y.1) x :=
    (contMDiff_iff_contDiff.mpr hf x.1).comp x
      (contMDiff_subtype_val (I := 𝓡 5) (U := halfSpace5) x)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  exact (trivializationAt_halfSpace5_snd x y _).trans
    ((tangentSpaceCastModel (𝓡 5) y).apply_symm_apply (f y.1))

/-- Smooth `1`-forms on `halfSpace5` induced by `ContDiff ℝ ∞` maps `E5 → (E5 →L[ℝ] ℝ)`. -/
theorem contMDiff_dualSection_of_contDiff {f : E5 → (E5 →L[ℝ] ℝ)} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓡 5) ((𝓡 5).prod 𝓘(ℝ, E5 →L[ℝ] ℝ)) ∞
      (fun y : halfSpace5 ↦ TotalSpace.mk' (E5 →L[ℝ] ℝ)
        (E := fun z : halfSpace5 ↦ TangentSpace (𝓡 5) z →L[ℝ] ℝ) y
        ((f y.1).comp (tangentSpaceCastModel (𝓡 5) y).toContinuousLinearMap)) := by
  intro x
  rw [contMDiffAt_section_iff]
  have hcomp : ContMDiffAt (𝓡 5) 𝓘(ℝ, E5 →L[ℝ] ℝ) ∞ (fun y : halfSpace5 ↦ f y.1) x :=
    (contMDiff_iff_contDiff.mpr hf x.1).comp x
      (contMDiff_subtype_val (I := 𝓡 5) (U := halfSpace5) x)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  have hy : y ∈ (trivializationAt ℝ (fun _ : halfSpace5 ↦ ℝ) x).baseSet := by simp
  ext v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, trivializationAt_halfSpace5_symmL,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    Trivialization.continuousLinearMapAt_apply]
  simp

/-- Smooth `(1, 1)`-tensor fields on `halfSpace5` induced by `ContDiff ℝ ∞` maps
`E5 → (E5 →L[ℝ] E5)`. -/
theorem contMDiff_endSection_of_contDiff {f : E5 → (E5 →L[ℝ] E5)} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓡 5) ((𝓡 5).prod 𝓘(ℝ, E5 →L[ℝ] E5)) ∞
      (fun y : halfSpace5 ↦ TotalSpace.mk' (E5 →L[ℝ] E5)
        (E := fun z : halfSpace5 ↦ TangentSpace (𝓡 5) z →L[ℝ] TangentSpace (𝓡 5) z) y
        ((tangentSpaceCastModel (𝓡 5) y).symm.toContinuousLinearMap.comp
          ((f y.1).comp (tangentSpaceCastModel (𝓡 5) y).toContinuousLinearMap))) := by
  intro x
  rw [contMDiffAt_section_iff]
  have hcomp : ContMDiffAt (𝓡 5) 𝓘(ℝ, E5 →L[ℝ] E5) ∞ (fun y : halfSpace5 ↦ f y.1) x :=
    (contMDiff_iff_contDiff.mpr hf x.1).comp x
      (contMDiff_subtype_val (I := 𝓡 5) (U := halfSpace5) x)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  ext v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, trivializationAt_halfSpace5_continuousLinearMapAt,
    trivializationAt_halfSpace5_symmL, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

private def ambientBilin5 (f : E5 → (E5 →L[ℝ] E5 →L[ℝ] ℝ)) (z : E5) :
    TangentSpace (𝓡 5) z →L[ℝ] TangentSpace (𝓡 5) z →L[ℝ] ℝ :=
  (((f z).comp (tangentSpaceCastModel (𝓡 5) z).toContinuousLinearMap).flip.comp
    (tangentSpaceCastModel (𝓡 5) z).toContinuousLinearMap).flip

/-- Smooth bilinear forms on `halfSpace5` induced by `ContDiff ℝ ∞` maps
`E5 → (E5 →L[ℝ] E5 →L[ℝ] ℝ)`. -/
def contMDiffBilinSectionOfContDiff {f : E5 → (E5 →L[ℝ] E5 →L[ℝ] ℝ)}
    (hf : ContDiff ℝ ∞ f) :
    Cₛ^∞⟮𝓡 5; E5 →L[ℝ] E5 →L[ℝ] ℝ,
      fun z : halfSpace5 ↦ TangentSpace (𝓡 5) z →L[ℝ] TangentSpace (𝓡 5) z →L[ℝ] ℝ⟯ :=
  ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilin5 f) halfSpace5, by
    intro x
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear (I := 𝓡 5) ?_
    rw [contMDiffAt_section_iff]
    have hcomp : ContMDiffAt (𝓡 5) 𝓘(ℝ, E5 →L[ℝ] E5 →L[ℝ] ℝ) ∞ f x.1 :=
      contMDiff_iff_contDiff.mpr hf x.1
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    ext u v
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivialization.continuousLinearMapAt_apply, ambientBilin5]
    rfl⟩

/-- Pointwise evaluation of `contMDiffBilinSectionOfContDiff`. -/
@[simp]
theorem contMDiffBilinSectionOfContDiff_apply {f : E5 → (E5 →L[ℝ] E5 →L[ℝ] ℝ)}
    (hf : ContDiff ℝ ∞ f) (y : halfSpace5) (u v : TangentSpace (𝓡 5) y) :
    contMDiffBilinSectionOfContDiff hf y u v =
      f y.1 (tangentSpaceCastModel (𝓡 5) y u) (tangentSpaceCastModel (𝓡 5) y v) := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilin5 f) halfSpace5 y u v = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- Manifold directional derivative on `halfSpace5` from Euclidean Fréchet derivative. -/
theorem mvfderiv_halfSpace5_of_fderiv {φ : E5 → ℝ} {x : halfSpace5} {φ' : E5 →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ φ' x.1) (v : TangentSpace (𝓡 5) x) :
    mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ φ y.1) x v =
      φ' (tangentSpaceCastModel (𝓡 5) x v) := by
  have hφ_mdiff : MDifferentiableAt (𝓡 5) 𝓘(ℝ) φ x.1 :=
    hφ.differentiableAt.mdifferentiableAt
  have hsub_mdiff : MDifferentiableAt (𝓡 5) (𝓡 5) (Subtype.val : halfSpace5 → E5) x :=
    (contMDiff_subtype_val (I := 𝓡 5) (U := halfSpace5)).mdifferentiableAt one_ne_zero
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv (𝓡 5) 𝓘(ℝ) (φ ∘ (Subtype.val : halfSpace5 → E5)) x v = _
  rw [mfderiv_comp_apply x hφ_mdiff hsub_mdiff v, TauCeti.Manifold.mfderiv_subtype_val,
    mfderiv_eq_fderiv, hφ.fderiv]
  simp only [ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

private lemma mdifferentiableAt_cast_section {X : Π y : halfSpace5, TangentSpace (𝓡 5) y}
    {x : halfSpace5} (hX : MDifferentiableAt (𝓡 5) (𝓡 5).tangent (T% X) x) :
    MDifferentiableAt (𝓡 5) (𝓡 5)
      (fun y : halfSpace5 ↦ tangentSpaceCastModel (𝓡 5) y (X y)) x := by
  rw [mdifferentiableAt_section] at hX
  refine hX.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  exact (trivializationAt_halfSpace5_snd x y (X y)).symm

/-- The flat coordinate covariant derivative on `halfSpace5`. -/
@[expose] def flatConn5 :
    CovariantDerivative (𝓡 5) E5 (fun x : halfSpace5 ↦ TangentSpace (𝓡 5) x) where
  toFun Y x :=
    (tangentSpaceCastModel (𝓡 5) x).symm.toContinuousLinearMap.comp
      (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ tangentSpaceCastModel (𝓡 5) y (Y y)) x)
  isCovariantDerivativeOnUniv :=
    { add := fun {X Y x} hX hY _ ↦ by
        have hXc := mdifferentiableAt_cast_section hX
        have hYc := mdifferentiableAt_cast_section hY
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, add_apply,
          Pi.add_apply, map_add]
        rw [mvfderiv_fun_add hXc hYc, add_apply, map_add]
      leibniz := fun {X g x} hX hg _ ↦ by
        have hXc := mdifferentiableAt_cast_section hX
        have hsmul : (fun y : halfSpace5 ↦ tangentSpaceCastModel (𝓡 5) y ((g • X) y)) =
            fun y : halfSpace5 ↦ g y • tangentSpaceCastModel (𝓡 5) y (X y) :=
          funext fun y ↦ map_smul (tangentSpaceCastModel (𝓡 5) y) (g y) (X y)
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, add_apply,
          smul_apply, ContinuousLinearMap.smulRight_apply]
        rw [hsmul, mvfderiv_fun_smul hg hXc, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_smul]
        abel }

/-- Evaluation of `flatConn5` on a vector field `Y` at `x` along `v`. -/
@[simp]
theorem flatConn5_apply (Y : Π x : halfSpace5, TangentSpace (𝓡 5) x) (x : halfSpace5)
    (v : TangentSpace (𝓡 5) x) :
    flatConn5 Y x v =
      (tangentSpaceCastModel (𝓡 5) x).symm
        (mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ tangentSpaceCastModel (𝓡 5) y (Y y)) x v) := rfl

/-- Constant vector fields on `halfSpace5` are parallel under `flatConn5`. -/
theorem flatConn5_const (v : E5) (x : halfSpace5) :
    flatConn5 (fun y : halfSpace5 ↦ (tangentSpaceCastModel (𝓡 5) y).symm v) x = 0 := by
  ext u
  rw [flatConn5_apply, zero_apply]
  have hfun : (fun y : halfSpace5 ↦
      tangentSpaceCastModel (𝓡 5) y ((tangentSpaceCastModel (𝓡 5) y).symm v)) = fun _ ↦ v := rfl
  rw [hfun, mvfderiv_const, zero_apply, map_zero]

/-- `flatConn5` is torsion-free. -/
theorem isTorsionFree_flatConn5 : flatConn5.IsTorsionFree := by
  rw [isTorsionFree_iff]
  intro X Y x hX hY
  apply (tangentSpaceCastModel (𝓡 5) x).injective
  have hval (y : halfSpace5) (v : TangentSpace (𝓡 5) y) :
      mvfderiv (𝓡 5) (Subtype.val : halfSpace5 → E5) y v = tangentSpaceCastModel (𝓡 5) y v :=
    TauCeti.Manifold.mvfderiv_subtype_val_apply y v
  rw [map_sub, flatConn5_apply, flatConn5_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hbr := mvfderiv_mlieBracket (I := 𝓡 5)
    (contMDiff_subtype_val (I := 𝓡 5) (U := halfSpace5)).contMDiffAt le_top hX hY
  simp only [hval] at hbr
  exact hbr.symm

/-- The curvature operator of `flatConn5` vanishes on constant vector fields. -/
theorem curvatureOperator_flatConn5_const (u w z : E5) (x : halfSpace5) :
    flatConn5.curvatureOperator
      (fun y : halfSpace5 ↦ (tangentSpaceCastModel (𝓡 5) y).symm u)
      (fun y : halfSpace5 ↦ (tangentSpaceCastModel (𝓡 5) y).symm w)
      (fun y : halfSpace5 ↦ (tangentSpaceCastModel (𝓡 5) y).symm z) x = 0 := by
  let C (a : E5) : Π y : halfSpace5, TangentSpace (𝓡 5) y :=
    fun y ↦ (tangentSpaceCastModel (𝓡 5) y).symm a
  have hpar (a : E5) : flatConn5 (C a) = 0 := funext (flatConn5_const a)
  have h0 : (fun y : halfSpace5 ↦ (0 : TangentSpace (𝓡 5) y)) = C 0 := by
    funext y; simp [C]
  change flatConn5.curvatureOperator (C u) (C w) (C z) x = 0
  rw [curvatureOperator_apply, hpar z]
  simp only [Pi.zero_apply, zero_apply, sub_zero]
  rw [h0, hpar 0]
  simp

/-- Differentiability and directional derivative of coordinate components of a vector field on
`halfSpace5`. -/
theorem mdifferentiableAt_coord_halfSpace5 {X : Π y : halfSpace5, TangentSpace (𝓡 5) y}
    {x : halfSpace5} (hX : MDifferentiableAt (𝓡 5) (𝓡 5).tangent (T% X) x) (i : Fin 5) :
    MDifferentiableAt (𝓡 5) 𝓘(ℝ)
        (fun y : halfSpace5 ↦ tangentSpaceCastModel (𝓡 5) y (X y) i) x ∧
      ∀ v : TangentSpace (𝓡 5) x,
        mvfderiv (𝓡 5) (fun y : halfSpace5 ↦ tangentSpaceCastModel (𝓡 5) y (X y) i) x v =
          tangentSpaceCastModel (𝓡 5) x (flatConn5 X x v) i := by
  have hXc := mdifferentiableAt_cast_section hX
  let pi : E5 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hpi : ContMDiffAt (𝓡 5) 𝓘(ℝ) ∞ pi (tangentSpaceCastModel (𝓡 5) x (X x)) :=
    pi.contDiff.contMDiff.contMDiffAt
  refine ⟨(hpi.mdifferentiableAt (by simp)).comp x hXc, fun v ↦ ?_⟩
  exact pi.mvfderiv_comp_apply hXc v

end Papers.arxiv_2301_02632

end
