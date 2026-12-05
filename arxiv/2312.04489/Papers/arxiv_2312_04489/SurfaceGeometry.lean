module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, José A.
   Álvarez-García, "Surfaces associated with first-order ODEs", arXiv:2312.04489,
   https://arxiv.org/abs/2312.04489. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.MatrixMetric
public import Papers.arxiv_2312_04489.Preliminaries
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VariationField
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Realization
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Surface Geometry, Matrix Riemannian Metrics, and Jacobi Fields

This module develops the Riemannian geometry of two-dimensional surfaces and matrix-valued
Riemannian metrics on open subsets of `ℝ²` for `Papers/arxiv-2312.04489`, under standard Lean
axioms.

## Main declarations

* `posDef_matrix_fin_two`, `openMatrixRiemannianMetric`, `instT2SpaceWithMetric`,
  `liftScalar`, `liftVecField`, `liftCurve`: smooth matrix-valued Riemannian metrics on open
  domains `U : TopologicalSpace.Opens Plane` and transport to `TauCeti.WithMetric g`.
* `gaussianCurvature`, `IsGlobalOrthonormalFrame`, `dualCoframe1`, `dualCoframe2`,
  `T12_1`, `T12_2`, `connectionOneForm12`, `covDerivVec`, `covDerivVec_components`,
  `alongCurve_components`, `gaussianCurvature_eq_mextDeriv_connectionOneForm12`: moving-frame
  computations, Koszul connection coefficients, and the Gauss equation on any smooth surface.
* `IsPregeodesicCurveOn`, `IsPregeodesicVecField`, `IsGeodesicVecField`,
  `isGeodesicVecField_iff_integralCurves`, `integralCurves_pregeodesic_imp_isPregeodesicVecField`,
  `exists_geodesic_reparametrization_of_isPregeodesicCurveOn`: geodesics, pregeodesics, and
  arc-length reparametrization.
* `isJacobiFieldOn_iff_gaussianCurvature`, `isJacobiFieldOn_of_variationField`,
  `exists_geodesicVariation_of_isJacobiFieldOn`, `IsRelativeJacobiField`,
  `isRelativeJacobiField_iff`, `IsTrivialRelativeJacobiField`: Jacobi fields, geodesic
  variations, and relative Jacobi fields.

## Source correspondence

* Section 2.2 (`arXiv:2312.04489v4`): Riemannian metric decomposition (4), connection 1-form (5),
  covariant derivative component formulas (6)-(7), Gauss equation (8), pregeodesics and geodesic
  vector fields, Jacobi equation (9), geodesic variations, and relative Jacobi fields (Definition
  2.4, Remark 2.5, equation (10)).
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2312_04489

/-! ### Matrix Riemannian Metrics on Open Submanifolds of `ℝ²` and `WithMetric` Transport -/
section MatrixMetricOpen

/-- A symmetric real `2 × 2` matrix `![![a, b], ![b, c]]` with `a > 0` and determinant
`a * c - b ^ 2 > 0` is positive definite. -/
theorem posDef_matrix_fin_two {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (Matrix.of ![![a, b], ![b, c]]).PosDef := by
  rw [TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
  have hsum :
      (∑ i : Fin 2, ∑ j : Fin 2, (Matrix.of ![![a, b], ![b, c]]) i j * v i * v j) =
        (1 / a) * ((a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2) := by
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [ha.ne']; ring
  rw [hsum]; refine mul_pos (one_div_pos.mpr ha) ?_
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
    have h1 : 0 < (a * v 0 + b * v 1) ^ 2 := by
      rw [hv1, mul_zero, add_zero]; exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hv0)
    linarith [mul_nonneg hdet.le (sq_nonneg (v 1))]
  · have h2 : 0 < (a * c - b ^ 2) * v 1 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hv1)
    linarith [sq_nonneg (a * v 0 + b * v 1)]

/-- The smooth Riemannian metric on an open submanifold `U : Opens Plane` induced by a smooth
positive-definite `2 × 2` matrix field `gMat : U → Matrix (Fin 2) (Fin 2) ℝ`. -/
def openMatrixRiemannianMetric {U : Opens Plane}
    (gMat : U → Matrix (Fin 2) (Fin 2) ℝ)
    (hg_smooth : ∀ i j, ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ gMat p i j))
    (hg_pos : ∀ p : U, (gMat p).PosDef) :
    ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p) where
  inner p :=
    let e := tangentSpaceCastModel I2 p
    e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
      (TauCeti.Manifold.matrixBilinearForm (gMat p))
  symm p _ _ := TauCeti.Manifold.matrixBilinearForm_symm (hg_pos p).isHermitian _ _
  pos p v hv := by
    have hv' : tangentSpaceCastModel I2 p v ≠ 0 :=
      fun h0 ↦ hv ((tangentSpaceCastModel I2 p).injective (by simpa using h0))
    change 0 < TauCeti.Manifold.matrixBilinearForm (gMat p)
      (tangentSpaceCastModel I2 p v) (tangentSpaceCastModel I2 p v)
    rw [TauCeti.Manifold.matrixBilinearForm_apply]
    exact ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (gMat p)).1
      (hg_pos p)).2 (tangentSpaceCastModel I2 p v) hv'
  isVonNBounded p := by
    have hE : Bornology.IsVonNBounded ℝ
        {v : Plane | TauCeti.Manifold.matrixBilinearForm (gMat p) v v < 1} :=
      (TauCeti.Manifold.matrixBilinearForm (gMat p)).isVonNBounded_setOf_lt_one_of_pos
        fun v hv ↦ by
          rw [TauCeti.Manifold.matrixBilinearForm_apply]
          exact ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (gMat p)).1
            (hg_pos p)).2 v hv
    refine (hE.image (tangentSpaceCastModel I2 p).symm.toContinuousLinearMap).subset ?_
    intro v hv; exact ⟨tangentSpaceCastModel I2 p v, hv, by simp⟩
  contMDiff p₀ := by
    rw [Bundle.contMDiffAt_section_iff]
    have hbilin : ContMDiffAt I2 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) ∞
        (fun p : U ↦ TauCeti.Manifold.matrixBilinearForm (gMat p)) p₀ := by
      have heq : (fun p : U ↦ TauCeti.Manifold.matrixBilinearForm (gMat p)) =
          fun p : U ↦ ∑ i : Fin 2, ∑ j : Fin 2,
            gMat p i j • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j) :=
        funext fun p ↦ TauCeti.Manifold.matrixBilinearForm_def (gMat p)
      rw [heq]; exact ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦
        (hg_smooth i j p₀).smul contMDiffAt_const
    refine hbilin.congr_of_eventuallyEq ?_
    filter_upwards
      [(trivializationAt Plane (TangentSpace I2 : U → Type _) p₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt Plane (TangentSpace I2 : U → Type _) p₀),
       TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
         (I := I2) p₀] with p hp hsymm
    ext v w; dsimp only
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := p₀) (x := p) hp]
    have hcc (z : Plane) : tangentCoordChange I2 p₀ p p z = z := by
      have hz := hsymm z
      rw [TangentBundle.symmL_model_space] at hz
      have hsymm_eq : (trivializationAt Plane (TangentSpace I2 : U → Type _) p₀).symmL ℝ p =
          (tangentBundleCore I2 U).coordChange (achart Plane p₀) (achart Plane p) p :=
        TangentBundle.symmL_trivializationAt_eq_core (by simpa using hp)
      have hcoord : (tangentBundleCore I2 U).coordChange (achart Plane p₀) (achart Plane p) p =
          tangentCoordChange I2 p₀ p p := by
        rw [tangentBundleCore_coordChange_achart, tangentCoordChange_def]
      rw [hsymm_eq, hcoord, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz
      change (tangentCoordChange I2 p₀ p p) z = (1 : Plane →L[ℝ] Plane) z at hz
      exact hz.trans (by simp)
    change TauCeti.Manifold.matrixBilinearForm (gMat p)
        (tangentCoordChange I2 p₀ p p v) (tangentCoordChange I2 p₀ p p w) =
      TauCeti.Manifold.matrixBilinearForm (gMat p) v w
    rw [hcc v, hcc w]

theorem openMatrixRiemannianMetric_def {U : Opens Plane}
    (gMat : U → Matrix (Fin 2) (Fin 2) ℝ)
    (hg_smooth : ∀ i j, ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ gMat p i j))
    (hg_pos : ∀ p : U, (gMat p).PosDef) (p : U) :
    (openMatrixRiemannianMetric gMat hg_smooth hg_pos).inner p =
      let e := tangentSpaceCastModel I2 p
      e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
        (TauCeti.Manifold.matrixBilinearForm (gMat p)) := by rw [openMatrixRiemannianMetric]

theorem openMatrixRiemannianMetric_inner_eq_matrixBilinearForm {U : Opens Plane}
    (gMat : U → Matrix (Fin 2) (Fin 2) ℝ)
    (hg_smooth : ∀ i j, ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ gMat p i j))
    (hg_pos : ∀ p : U, (gMat p).PosDef) (p : U) (v w : TangentSpace I2 p) :
    (openMatrixRiemannianMetric gMat hg_smooth hg_pos).inner p v w =
      TauCeti.Manifold.matrixBilinearForm (gMat p)
        (tangentSpaceCastModel I2 p v) (tangentSpaceCastModel I2 p w) := by
  rw [openMatrixRiemannianMetric_def]; rfl

@[simp, grind =]
theorem openMatrixRiemannianMetric_inner {U : Opens Plane}
    (gMat : U → Matrix (Fin 2) (Fin 2) ℝ)
    (hg_smooth : ∀ i j, ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ gMat p i j))
    (hg_pos : ∀ p : U, (gMat p).PosDef) (p : U) (v w : TangentSpace I2 p) :
    (openMatrixRiemannianMetric gMat hg_smooth hg_pos).inner p v w =
      ∑ i : Fin 2, ∑ j : Fin 2,
        gMat p i j * (tangentSpaceCastModel I2 p v) i * (tangentSpaceCastModel I2 p w) j := by
  rw [openMatrixRiemannianMetric_inner_eq_matrixBilinearForm,
    TauCeti.Manifold.matrixBilinearForm_apply]

/-- `TauCeti.WithMetric g` is Hausdorff whenever the underlying manifold `M` is Hausdorff. -/
scoped instance instT2SpaceWithMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    T2Space (TauCeti.WithMetric g) :=
  (TauCeti.WithMetric.homeomorph g).isEmbedding.t2Space

/-- Any manifold charted on `Plane` has tangent-space dimension `2` at every point. -/
theorem finrank_tangentSpace_plane_eq_two {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    (p : S) : Module.finrank ℝ (TangentSpace I2 p) = 2 := by
  rw [TauCeti.finrank_tangentSpace]; exact finrank_euclideanSpace_fin

section WithMetricTransport
variable {U : Opens Plane}
  (g : ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p))

/-- Transport a scalar function `f : U → ℝ` to `TauCeti.WithMetric g`. -/
@[expose] def liftScalar (f : U → ℝ) : TauCeti.WithMetric g → ℝ :=
  f ∘ TauCeti.WithMetric.ofWithMetric

theorem liftScalar_def (f : U → ℝ) : liftScalar g f = f ∘ TauCeti.WithMetric.ofWithMetric := rfl

@[simp, grind =]
theorem liftScalar_apply (f : U → ℝ) (p : TauCeti.WithMetric g) :
    liftScalar g f p = f p.ofWithMetric := rfl

theorem contMDiff_liftScalar {f : U → ℝ} {k : ℕ∞ω} (hf : ContMDiff I2 𝓘(ℝ) k f) :
    ContMDiff I2 𝓘(ℝ) k (liftScalar g f) := hf.comp TauCeti.WithMetric.contMDiff_ofWithMetric

theorem contMDiffAt_liftScalar {f : U → ℝ} {k : ℕ∞ω} {p : TauCeti.WithMetric g}
    (hf : ContMDiffAt I2 𝓘(ℝ) k f p.ofWithMetric) : ContMDiffAt I2 𝓘(ℝ) k (liftScalar g f) p :=
  hf.comp p TauCeti.WithMetric.contMDiff_ofWithMetric.contMDiffAt

/-- Transport a vector field `X` on `U` to `TauCeti.WithMetric g`. -/
@[expose] def liftVecField (X : Π p : U, TangentSpace I2 p) :
    Π p : TauCeti.WithMetric g, TangentSpace I2 p :=
  fun p ↦ mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric g) p.ofWithMetric (X p.ofWithMetric)

theorem liftVecField_def (X : Π p : U, TangentSpace I2 p) :
    liftVecField g X = fun p ↦
      mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric g) p.ofWithMetric (X p.ofWithMetric) := rfl

@[simp, grind =]
theorem liftVecField_apply (X : Π p : U, TangentSpace I2 p) (p : TauCeti.WithMetric g) :
    liftVecField g X p =
      mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric g) p.ofWithMetric (X p.ofWithMetric) := rfl

theorem mfderiv_ofWithMetric_liftVecField (X : Π p : U, TangentSpace I2 p)
    (p : TauCeti.WithMetric g) :
    mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U) p
        (liftVecField g X p) = X p.ofWithMetric := by
  rw [liftVecField_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply]

theorem liftVecField_eq_mpullback (X : Π p : U, TangentSpace I2 p) :
    liftVecField g X =
      VectorField.mpullback I2 I2
        (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U) X := by
  funext p
  let e : TangentSpace I2 p ≃L[ℝ] TangentSpace I2 p.ofWithMetric :=
    ContinuousLinearEquiv.equivOfInverse
      (mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U) p)
      (mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric g) p.ofWithMetric)
      (fun v ↦ by rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply,
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply])
      (fun v ↦ by rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
        TauCeti.WithMetric.mfderiv_toWithMetric_apply])
  rw [VectorField.mpullback_apply,
    show mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U) p =
      e.toContinuousLinearMap from rfl,
    ContinuousLinearMap.inverse_equiv]
  rfl

theorem contMDiff_liftVecField {X : Π p : U, TangentSpace I2 p} {k : ℕ∞ω}
    (hX : ContMDiff I2 I2.tangent k (fun p : U ↦ (X p : TangentBundle I2 U))) :
    ContMDiff I2 I2.tangent k (fun p : TauCeti.WithMetric g ↦
      (liftVecField g X p : TangentBundle I2 (TauCeti.WithMetric g))) := by
  rw [liftVecField_eq_mpullback]
  refine hX.mpullback_vectorField TauCeti.WithMetric.contMDiff_ofWithMetric (fun p ↦ ?_) le_rfl
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
  exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace I2 p), rfl⟩

theorem contMDiffAt_liftVecField {X : Π p : U, TangentSpace I2 p} {k : ℕ∞ω}
    {p : TauCeti.WithMetric g}
    (hX : ContMDiffAt I2 I2.tangent k (fun q : U ↦ (X q : TangentBundle I2 U)) p.ofWithMetric) :
    ContMDiffAt I2 I2.tangent k (fun q : TauCeti.WithMetric g ↦
      (liftVecField g X q : TangentBundle I2 (TauCeti.WithMetric g))) p := by
  rw [liftVecField_eq_mpullback]
  refine hX.mpullback_vectorField_preimage
    TauCeti.WithMetric.contMDiff_ofWithMetric.contMDiffAt ?_ le_rfl
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
  exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace I2 p), rfl⟩

theorem inner_liftVecField (X Y : Π p : U, TangentSpace I2 p) (p : TauCeti.WithMetric g) :
    ⟪liftVecField g X p, liftVecField g Y p⟫_ℝ =
      g.inner p.ofWithMetric (X p.ofWithMetric) (Y p.ofWithMetric) := by
  rw [TauCeti.WithMetric.inner_def, mfderiv_ofWithMetric_liftVecField,
    mfderiv_ofWithMetric_liftVecField]

theorem norm_liftVecField (X : Π p : U, TangentSpace I2 p) (p : TauCeti.WithMetric g) :
    ‖liftVecField g X p‖ =
      √(g.inner p.ofWithMetric (X p.ofWithMetric) (X p.ofWithMetric)) := by
  rw [norm_eq_sqrt_real_inner, inner_liftVecField]

theorem mlieBracket_liftVecField {X Y : Π p : U, TangentSpace I2 p} {p : TauCeti.WithMetric g}
    (hX : MDifferentiableAt I2 I2.tangent (fun q : U ↦ (X q : TangentBundle I2 U)) p.ofWithMetric)
    (hY : MDifferentiableAt I2 I2.tangent (fun q : U ↦ (Y q : TangentBundle I2 U)) p.ofWithMetric) :
    mlieBracket I2 (liftVecField g X) (liftVecField g Y) p =
      liftVecField g (mlieBracket I2 X Y) p := by
  rw [liftVecField_eq_mpullback g X, liftVecField_eq_mpullback g Y,
    liftVecField_eq_mpullback g (mlieBracket I2 X Y)]
  exact (VectorField.mpullback_mlieBracket (I := I2) (I' := I2) (n := 2) hX hY
    TauCeti.WithMetric.contMDiff_ofWithMetric.contMDiffAt (by simp)).symm

theorem mvfderiv_liftScalar_liftVecField (f : U → ℝ) (X : Π p : U, TangentSpace I2 p)
    (p : TauCeti.WithMetric g) :
    mvfderiv I2 (liftScalar g f) p (liftVecField g X p) =
      mvfderiv I2 f p.ofWithMetric (X p.ofWithMetric) := by
  rw [liftScalar_def, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    mfderiv_ofWithMetric_liftVecField]

@[simp]
theorem dirDeriv_liftScalar_liftVecField (f : U → ℝ) (X : Π p : U, TangentSpace I2 p)
    (p : TauCeti.WithMetric g) :
    dirDeriv (liftVecField g X) (liftScalar g f) p = dirDeriv X f p.ofWithMetric :=
  mvfderiv_liftScalar_liftVecField g f X p

/-- Transport a curve `γ : ℝ → U` to `TauCeti.WithMetric g`. -/
@[expose] def liftCurve (γ : ℝ → U) : ℝ → TauCeti.WithMetric g :=
  TauCeti.WithMetric.toWithMetric g ∘ γ

theorem liftCurve_def (γ : ℝ → U) : liftCurve g γ = TauCeti.WithMetric.toWithMetric g ∘ γ := rfl

@[simp, grind =]
theorem liftCurve_apply (γ : ℝ → U) (t : ℝ) :
    liftCurve g γ t = TauCeti.WithMetric.toWithMetric g (γ t) := rfl

theorem contMDiffOn_liftCurve {γ : ℝ → U} {s : Set ℝ} {k : ℕ∞ω}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I2 k γ s) : ContMDiffOn 𝓘(ℝ, ℝ) I2 k (liftCurve g γ) s :=
  TauCeti.WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hγ

theorem curveVelocity_liftCurve {γ : ℝ → U} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I2 γ t) :
    TauCeti.Manifold.curveVelocity I2 (liftCurve g γ) t =
      mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric g) (γ t)
        (TauCeti.Manifold.curveVelocity I2 γ t) := by
  rw [liftCurve_def, TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply,
    mfderiv_comp t (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt hγ]; rfl

theorem curveVelocityWithin_liftCurve {γ : ℝ → U} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I2 γ s t) :
    TauCeti.Manifold.curveVelocityWithin I2 (liftCurve g γ) s t =
      mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric g) (γ t)
        (TauCeti.Manifold.curveVelocityWithin I2 γ s t) :=
  TauCeti.Manifold.curveVelocityWithin_map
    (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt hs hγ

end WithMetricTransport
end MatrixMetricOpen

/-! ### Gaussian Curvature and Moving Frames on Smooth Surfaces -/

section SurfaceCurvatureAndFrames

variable (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S]
  [IsManifold I2 ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I2 x)]
  [IsContMDiffRiemannianBundle I2 ∞ Plane (fun x : S ↦ TangentSpace I2 x)]

/-- The Gaussian curvature `K(p)` of a smooth surface `S`, defined as half the scalar curvature
of its Levi-Civita connection. -/
@[expose] def gaussianCurvature [T2Space S] (p : S) : ℝ :=
  (CovariantDerivative.leviCivitaConnection I2 S).scalarCurvature p / 2

theorem gaussianCurvature_def [T2Space S] (p : S) :
    gaussianCurvature S p =
      (CovariantDerivative.leviCivitaConnection I2 S).scalarCurvature p / 2 := rfl

/-- On any smooth surface, the curvature tensor of the Levi-Civita connection is determined by the
Gaussian curvature via `R(w, u)v = K(p) (⟨u, v⟩ w - ⟨w, v⟩ u)`. -/
theorem curvatureTensor_eq_gaussianCurvature_smul [T2Space S] (p : S)
    (w u v : TangentSpace I2 p) :
    (CovariantDerivative.leviCivitaConnection I2 S).curvatureTensor p w u v =
      gaussianCurvature S p • (⟪u, v⟫_ℝ • w - ⟪w, v⟫_ℝ • u) := by
  rw [gaussianCurvature_def]
  exact (leviCivitaConnection I2 S).curvatureTensor_eq_scalarCurvature_div_two_smul
    (isMetricCompatible_leviCivitaConnection I2) (finrank_tangentSpace_plane_eq_two p) w u v

/-- Every tangent two-plane at `p : S` has sectional curvature equal to `gaussianCurvature S p`. -/
theorem hasSectionalCurvatureAt_gaussianCurvature [T2Space S] (p : S) :
    (CovariantDerivative.leviCivitaConnection I2 S).HasSectionalCurvatureAt
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I2) p
      (gaussianCurvature S p) := by
  rw [gaussianCurvature_def]
  exact (leviCivitaConnection I2 S).hasSectionalCurvatureAt_scalarCurvature_div_two
    (isMetricCompatible_leviCivitaConnection I2) (finrank_tangentSpace_plane_eq_two p)

/-- On an orthonormal basis `{v₁, v₂}` of `T_p S`, the Gaussian curvature equals
`⟨R(v₁, v₂)v₂, v₁⟩`. -/
theorem gaussianCurvature_eq_inner_curvatureTensor_orthonormal [T2Space S] (p : S)
    {v₁ v₂ : TangentSpace I2 p} (hv : Orthonormal ℝ ![v₁, v₂]) :
    gaussianCurvature S p =
      ⟪(CovariantDerivative.leviCivitaConnection I2 S).curvatureTensor p v₁ v₂ v₂, v₁⟫_ℝ := by
  rw [curvatureTensor_eq_gaussianCurvature_smul S p v₁ v₂ v₂]
  have h11 : ⟪v₁, v₁⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one (hv.1 0)
  have h12 : ⟪v₁, v₂⟫_ℝ = 0 := hv.2 (by decide : (0 : Fin 2) ≠ 1)
  have h22 : ⟪v₂, v₂⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one (hv.1 1)
  rw [h22, h12, one_smul, zero_smul, sub_zero, real_inner_smul_left, h11, mul_one]

variable {S}

/-- A global smooth orthonormal frame `{e₁, e₂}` on a surface `S`. -/
structure IsGlobalOrthonormalFrame (e₁ e₂ : Π p : S, TangentSpace I2 p) : Prop where
  smooth_fst : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (e₁ p : TangentBundle I2 S))
  smooth_snd : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (e₂ p : TangentBundle I2 S))
  orthonormal : ∀ p : S, Orthonormal ℝ ![e₁ p, e₂ p]

private lemma contMDiff_innerSL_section {X : Π p : S, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S))) :
    ContMDiff I2 (I2.prod 𝓘(ℝ, Plane →L[ℝ] ℝ)) ∞
      (fun p : S ↦ TotalSpace.mk' (Plane →L[ℝ] ℝ)
        (E := fun q : S ↦ TangentSpace I2 q →L[ℝ] ℝ) p (innerSL ℝ (X p))) := by
  obtain ⟨g, hg, heq⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (IB := I2) (n := ∞) (F := Plane) (E := fun q : S ↦ TangentSpace I2 q)
  have hmetric (q : S) : g q = innerSL ℝ := by ext u w; exact (heq q u w).symm
  intro p; simpa only [hmetric] using ContMDiffAt.clm_bundle_apply (hg p) (hX p)

private lemma isSmoothForm_dualCoframe {X : Π p : S, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S))) :
    TauCeti.IsSmoothForm I2 ∞ (fun p : S ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I2 p) ℝ (0 : Fin 1)
        (innerSL ℝ (X p))) :=
  (TauCeti.isSmoothForm_ofSubsingleton_iff).mpr (contMDiff_innerSL_section hX)

/-- The covariant derivative `∇_X Y` of vector fields `X, Y` on `S`. -/
@[expose] def covDerivVec (X Y : Π p : S, TangentSpace I2 p) : Π p : S, TangentSpace I2 p :=
  fun p ↦ CovariantDerivative.leviCivitaConnection I2 S Y p (X p)

theorem covDerivVec_def (X Y : Π p : S, TangentSpace I2 p) :
    covDerivVec X Y = fun p ↦ CovariantDerivative.leviCivitaConnection I2 S Y p (X p) := rfl

@[simp, grind =]
theorem covDerivVec_apply (X Y : Π p : S, TangentSpace I2 p) (p : S) :
    covDerivVec X Y p = CovariantDerivative.leviCivitaConnection I2 S Y p (X p) := rfl

section FrameComputations
variable {e₁ e₂ : Π p : S, TangentSpace I2 p} (hF : IsGlobalOrthonormalFrame e₁ e₂)
include hF

/-- The first dual coframe 1-form `ω₁` associated to `e₁`, satisfying `ω₁(v) = ⟨v, e₁⟩`. -/
def dualCoframe1 : TauCeti.SmoothForm I2 S ℝ 1 :=
  ⟨fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I2 p) ℝ (0 : Fin 1)
      (innerSL ℝ (e₁ p)), (isSmoothForm_dualCoframe hF.smooth_fst).mem_smoothBundleForms⟩

/-- The second dual coframe 1-form `ω₂` associated to `e₂`, satisfying `ω₂(v) = ⟨v, e₂⟩`. -/
def dualCoframe2 : TauCeti.SmoothForm I2 S ℝ 1 :=
  ⟨fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I2 p) ℝ (0 : Fin 1)
      (innerSL ℝ (e₂ p)), (isSmoothForm_dualCoframe hF.smooth_snd).mem_smoothBundleForms⟩

theorem dualCoframe1_def (p : S) (v : Fin 1 → TangentSpace I2 p) :
    (dualCoframe1 hF).1 p v = ⟪e₁ p, v 0⟫_ℝ := by rw [dualCoframe1]; rfl

theorem dualCoframe2_def (p : S) (v : Fin 1 → TangentSpace I2 p) :
    (dualCoframe2 hF).1 p v = ⟪e₂ p, v 0⟫_ℝ := by rw [dualCoframe2]; rfl

@[simp, grind =]
theorem dualCoframe1_apply (p : S) (v : TangentSpace I2 p) :
    (dualCoframe1 hF).1 p ![v] = ⟪v, e₁ p⟫_ℝ := by rw [dualCoframe1_def, real_inner_comm]; rfl

@[simp, grind =]
theorem dualCoframe2_apply (p : S) (v : TangentSpace I2 p) :
    (dualCoframe2 hF).1 p ![v] = ⟪v, e₂ p⟫_ℝ := by rw [dualCoframe2_def, real_inner_comm]; rfl

omit [IsContMDiffRiemannianBundle I2 ∞ Plane (fun x : S ↦ TangentSpace I2 x)] in
/-- Expansion of any tangent vector `v : TangentSpace I2 p` in the orthonormal frame `{e₁, e₂}`. -/
theorem frame_repr (p : S) (v : TangentSpace I2 p) :
    v = ⟪v, e₁ p⟫_ℝ • e₁ p + ⟪v, e₂ p⟫_ℝ • e₂ p := by
  let _ : FiniteDimensional ℝ (TangentSpace I2 p) :=
    VectorBundle.finiteDimensional ℝ Plane (TangentSpace I2) p
  let b0 := basisOfOrthonormalOfCardEqFinrank (hF.orthonormal p)
    (by rw [finrank_tangentSpace_plane_eq_two p, Fintype.card_fin])
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I2 p) :=
    b0.toOrthonormalBasis (by simpa [b0] using hF.orthonormal p)
  have hrep := (b.sum_repr' v).symm; rw [Fin.sum_univ_two] at hrep
  have hb0 : b 0 = e₁ p := by
    change (b0.toOrthonormalBasis _ : Fin 2 → TangentSpace I2 p) 0 = e₁ p
    rw [Module.Basis.coe_toOrthonormalBasis]; simp [b0]
  have hb1 : b 1 = e₂ p := by
    change (b0.toOrthonormalBasis _ : Fin 2 → TangentSpace I2 p) 1 = e₂ p
    rw [Module.Basis.coe_toOrthonormalBasis]; simp [b0]
  simpa only [hb0, hb1, real_inner_comm] using hrep

/-- Decomposition of the Riemannian metric in the dual coframe:
`g = ω₁ ⊗ ω₁ + ω₂ ⊗ ω₂`. -/
theorem inner_eq_dualCoframe (p : S) (v w : TangentSpace I2 p) :
    ⟪v, w⟫_ℝ =
      (dualCoframe1 hF).1 p ![v] * (dualCoframe1 hF).1 p ![w] +
        (dualCoframe2 hF).1 p ![v] * (dualCoframe2 hF).1 p ![w] := by
  conv_lhs => rw [frame_repr hF p v]
  simp only [inner_add_left, real_inner_smul_left, dualCoframe1_apply, dualCoframe2_apply,
    real_inner_comm (e₁ p) w, real_inner_comm (e₂ p) w]

/-- First structure coefficient `T¹₁₂ = dω₁(e₁, e₂)`. -/
@[expose] def T12_1 (p : S) : ℝ := TauCeti.mextDeriv (dualCoframe1 hF).1 p ![e₁ p, e₂ p]

/-- Second structure coefficient `T²₁₂ = dω₂(e₁, e₂)`. -/
@[expose] def T12_2 (p : S) : ℝ := TauCeti.mextDeriv (dualCoframe2 hF).1 p ![e₁ p, e₂ p]

theorem T12_1_def (p : S) :
    T12_1 hF p = TauCeti.mextDeriv (dualCoframe1 hF).1 p ![e₁ p, e₂ p] := rfl

theorem T12_2_def (p : S) :
    T12_2 hF p = TauCeti.mextDeriv (dualCoframe2 hF).1 p ![e₁ p, e₂ p] := rfl

theorem T12_1_eq_neg_inner_mlieBracket (p : S) :
    T12_1 hF p = -⟪mlieBracket I2 e₁ e₂ p, e₁ p⟫_ℝ := by
  rw [T12_1_def, TauCeti.SmoothForm.mextDeriv_apply_one
    (hF.smooth_fst.mdifferentiable (by simp) p) (hF.smooth_snd.mdifferentiable (by simp) p)]
  have h12 : (fun q : S ↦ (dualCoframe1 hF).1 q ![e₂ q]) = fun _ ↦ (0 : ℝ) := funext fun q ↦ by
    rw [dualCoframe1_apply]; exact (hF.orthonormal q).2 (by decide : (1 : Fin 2) ≠ 0)
  have h11 : (fun q : S ↦ (dualCoframe1 hF).1 q ![e₁ q]) = fun _ ↦ (1 : ℝ) := funext fun q ↦ by
    rw [dualCoframe1_apply]; exact inner_self_eq_one_of_norm_eq_one ((hF.orthonormal q).1 0)
  rw [h12, h11, mvfderiv_const (c := (0 : ℝ)), mvfderiv_const (c := (1 : ℝ))]
  simp [dualCoframe1_apply]

theorem T12_2_eq_neg_inner_mlieBracket (p : S) :
    T12_2 hF p = -⟪mlieBracket I2 e₁ e₂ p, e₂ p⟫_ℝ := by
  rw [T12_2_def, TauCeti.SmoothForm.mextDeriv_apply_one
    (hF.smooth_fst.mdifferentiable (by simp) p) (hF.smooth_snd.mdifferentiable (by simp) p)]
  have h22 : (fun q : S ↦ (dualCoframe2 hF).1 q ![e₂ q]) = fun _ ↦ (1 : ℝ) := funext fun q ↦ by
    rw [dualCoframe2_apply]; exact inner_self_eq_one_of_norm_eq_one ((hF.orthonormal q).1 1)
  have h21 : (fun q : S ↦ (dualCoframe2 hF).1 q ![e₁ q]) = fun _ ↦ (0 : ℝ) := funext fun q ↦ by
    rw [dualCoframe2_apply]; exact (hF.orthonormal q).2 (by decide : (0 : Fin 2) ≠ 1)
  rw [h22, h21, mvfderiv_const (c := (1 : ℝ)), mvfderiv_const (c := (0 : ℝ))]
  simp [dualCoframe2_apply]

theorem mlieBracket_orthonormalFrame_eq (p : S) :
    mlieBracket I2 e₁ e₂ p = -(T12_1 hF p • e₁ p + T12_2 hF p • e₂ p) := by
  rw [frame_repr hF p (mlieBracket I2 e₁ e₂ p), T12_1_eq_neg_inner_mlieBracket,
    T12_2_eq_neg_inner_mlieBracket]; module

theorem contMDiff_T12_1 : ContMDiff I2 𝓘(ℝ) ∞ (T12_1 hF) := by
  rw [show T12_1 hF = fun p : S ↦ -⟪mlieBracket I2 e₁ e₂ p, e₁ p⟫_ℝ from
    funext (T12_1_eq_neg_inner_mlieBracket hF)]
  exact ((VectorField.contMDiff_mlieBracket hF.smooth_fst hF.smooth_snd).inner_bundle
    hF.smooth_fst).neg

theorem contMDiff_T12_2 : ContMDiff I2 𝓘(ℝ) ∞ (T12_2 hF) := by
  rw [show T12_2 hF = fun p : S ↦ -⟪mlieBracket I2 e₁ e₂ p, e₂ p⟫_ℝ from
    funext (T12_2_eq_neg_inner_mlieBracket hF)]
  exact ((VectorField.contMDiff_mlieBracket hF.smooth_fst hF.smooth_snd).inner_bundle
    hF.smooth_snd).neg

private lemma isSmoothForm_connectionOneForm12 :
    TauCeti.IsSmoothForm I2 ∞ (fun p : S ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I2 p) ℝ (0 : Fin 1)
        ((innerSL ℝ (e₁ p)).comp ((leviCivitaConnection I2 S) e₂ p))) := by
  rw [TauCeti.isSmoothForm_ofSubsingleton_iff]
  have h1 := contMDiff_innerSL_section hF.smooth_fst
  have h2 : ContMDiff I2 (I2.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun p : S ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : S ↦ TangentSpace I2 q →L[ℝ] TangentSpace I2 q) p
        ((leviCivitaConnection I2 S) e₂ p)) :=
    contMDiffOn_univ.mp ((ContMDiffCovariantDerivative.contMDiff
      (cov := leviCivitaConnection I2 S) (k := ∞)).contMDiff hF.smooth_snd.contMDiffOn)
  intro p
  have hp1 := h1 p; have hp2 := h2 p
  rw [contMDiffAt_hom_bundle] at hp1 hp2 ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  let Lcomp : (Plane →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ Plane Plane ℝ
  have hc := (Lcomp.contDiff.comp_contMDiffAt hp1.2).clm_apply hp2.2
  refine hc.congr_of_eventuallyEq ?_
  let e := trivializationAt Plane (TangentSpace I2) p
  filter_upwards [e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt Plane (TangentSpace I2) p)] with q hq
  ext v
  simp only [Function.comp_apply, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Lcomp, ContinuousLinearMap.compL_apply]
  have hhid : e.symmL ℝ q (e.continuousLinearMapAt ℝ q
      ((leviCivitaConnection I2 S) e₂ q (e.symmL ℝ q v))) =
      (leviCivitaConnection I2 S) e₂ q (e.symmL ℝ q v) := e.symmL_continuousLinearMapAt hq _
  rw [hhid]

/-- The connection 1-form `Θ¹₂`, given by `Θ¹₂(v) = ⟨∇_v e₂, e₁⟩`. -/
def connectionOneForm12 : TauCeti.SmoothForm I2 S ℝ 1 :=
  ⟨fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I2 p) ℝ (0 : Fin 1)
      ((innerSL ℝ (e₁ p)).comp ((leviCivitaConnection I2 S) e₂ p)),
    (isSmoothForm_connectionOneForm12 hF).mem_smoothBundleForms⟩

theorem connectionOneForm12_def (p : S) (v : Fin 1 → TangentSpace I2 p) :
    (connectionOneForm12 hF).1 p v = ⟪e₁ p, (leviCivitaConnection I2 S) e₂ p (v 0)⟫_ℝ := by
  rw [connectionOneForm12]; rfl

@[simp, grind =]
theorem connectionOneForm12_apply (p : S) (v : TangentSpace I2 p) :
    (connectionOneForm12 hF).1 p ![v] = ⟪(leviCivitaConnection I2 S) e₂ p v, e₁ p⟫_ℝ := by
  rw [connectionOneForm12_def, real_inner_comm]; rfl

omit hF e₁ e₂ in
/-- Metric compatibility forces `⟨∇_v X, X⟩ = 0` for any unit-length smooth vector field `X`. -/
theorem inner_cov_unit_self_eq_zero {X : Π p : S, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S)))
    (hunit : ∀ p : S, ‖X p‖ = 1) (p : S) (v : TangentSpace I2 p) :
    ⟪(leviCivitaConnection I2 S) X p v, X p⟫_ℝ = 0 := by
  have hmp := (isMetricCompatible_leviCivitaConnection (I := I2) (M := S)).mvfderiv_inner_eq
    (fun _ ↦ v) (hX.mdifferentiable (by simp) p) (hX.mdifferentiable (by simp) p)
  have hconst : (fun q : S ↦ ⟪X q, X q⟫_ℝ) = fun _ ↦ 1 :=
    funext fun q ↦ by rw [real_inner_self_eq_norm_sq, hunit q, one_pow]
  rw [hconst, mvfderiv_const, zero_apply] at hmp; dsimp only at hmp
  have hcomm : ⟪X p, (leviCivitaConnection I2 S) X p v⟫_ℝ =
      ⟪(leviCivitaConnection I2 S) X p v, X p⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at hmp; linarith

/-- Metric compatibility gives `⟨∇_v e₁, e₂⟩ = -⟨∇_v e₂, e₁⟩`. -/
theorem inner_cov_orthonormal_antisymm (p : S) (v : TangentSpace I2 p) :
    ⟪(leviCivitaConnection I2 S) e₁ p v, e₂ p⟫_ℝ =
      -⟪(leviCivitaConnection I2 S) e₂ p v, e₁ p⟫_ℝ := by
  have hmp := (isMetricCompatible_leviCivitaConnection (I := I2) (M := S)).mvfderiv_inner_eq
    (fun _ ↦ v) (hF.smooth_fst.mdifferentiable (by simp) p)
    (hF.smooth_snd.mdifferentiable (by simp) p)
  have hconst : (fun q : S ↦ ⟪e₁ q, e₂ q⟫_ℝ) = fun _ ↦ 0 :=
    funext fun q ↦ (hF.orthonormal q).2 (by decide : (0 : Fin 2) ≠ 1)
  rw [hconst, mvfderiv_const, zero_apply] at hmp; dsimp only at hmp
  have hcomm : ⟪e₁ p, (leviCivitaConnection I2 S) e₂ p v⟫_ℝ =
      ⟪(leviCivitaConnection I2 S) e₂ p v, e₁ p⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at hmp; linarith

/-- On `e₁` and `e₂`, the Koszul formula computes `Θ¹₂(e₁) = -T¹₁₂` and `Θ¹₂(e₂) = -T²₁₂`. -/
theorem connectionOneForm12_eq (p : S) (v : TangentSpace I2 p) :
    (connectionOneForm12 hF).1 p ![v] =
      -T12_1 hF p * (dualCoframe1 hF).1 p ![v] - T12_2 hF p * (dualCoframe2 hF).1 p ![v] := by
  have he₁ : (connectionOneForm12 hF).1 p ![e₁ p] = -T12_1 hF p := by
    rw [connectionOneForm12_apply, T12_1_eq_neg_inner_mlieBracket]
    have hkos := two_inner_leviCivitaConnection_eq_koszul (I := I2) (M := S)
      (hF.smooth_fst.mdifferentiable (by simp) p) (hF.smooth_snd.mdifferentiable (by simp) p)
      (hF.smooth_fst.mdifferentiable (by simp) p)
    rw [TauCeti.Manifold.koszul_apply] at hkos
    have h12 : (fun q : S ↦ ⟪e₂ q, e₁ q⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
      funext fun q ↦ (hF.orthonormal q).2 (by decide : (1 : Fin 2) ≠ 0)
    have h11 : (fun q : S ↦ ⟪e₁ q, e₁ q⟫_ℝ) = fun _ ↦ (1 : ℝ) :=
      funext fun q ↦ inner_self_eq_one_of_norm_eq_one ((hF.orthonormal q).1 0)
    have h21 : (fun q : S ↦ ⟪e₁ q, e₂ q⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
      funext fun q ↦ (hF.orthonormal q).2 (by decide : (0 : Fin 2) ≠ 1)
    rw [h12, h11, h21] at hkos
    simp only [mvfderiv_const, zero_apply, mlieBracket_self, Pi.zero_apply,
      inner_zero_left, sub_zero, add_zero, zero_add] at hkos
    rw [mlieBracket_swap_apply (V := e₂) (W := e₁), inner_neg_left] at hkos; linarith
  have he₂ : (connectionOneForm12 hF).1 p ![e₂ p] = -T12_2 hF p := by
    rw [connectionOneForm12_apply, T12_2_eq_neg_inner_mlieBracket]
    have hkos := two_inner_leviCivitaConnection_eq_koszul (I := I2) (M := S)
      (hF.smooth_snd.mdifferentiable (by simp) p) (hF.smooth_snd.mdifferentiable (by simp) p)
      (hF.smooth_fst.mdifferentiable (by simp) p)
    rw [TauCeti.Manifold.koszul_apply] at hkos
    have h21 : (fun q : S ↦ ⟪e₂ q, e₁ q⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
      funext fun q ↦ (hF.orthonormal q).2 (by decide : (1 : Fin 2) ≠ 0)
    have h12 : (fun q : S ↦ ⟪e₁ q, e₂ q⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
      funext fun q ↦ (hF.orthonormal q).2 (by decide : (0 : Fin 2) ≠ 1)
    have h22 : (fun q : S ↦ ⟪e₂ q, e₂ q⟫_ℝ) = fun _ ↦ (1 : ℝ) :=
      funext fun q ↦ inner_self_eq_one_of_norm_eq_one ((hF.orthonormal q).1 1)
    rw [h21, h12, h22] at hkos
    simp only [mvfderiv_const, zero_apply, mlieBracket_self, Pi.zero_apply,
      inner_zero_left, zero_add, sub_zero] at hkos
    rw [mlieBracket_swap_apply (V := e₂) (W := e₁), inner_neg_left] at hkos; linarith
  have hlin : (connectionOneForm12 hF).1 p ![v] =
      ⟪v, e₁ p⟫_ℝ * (connectionOneForm12 hF).1 p ![e₁ p] +
        ⟪v, e₂ p⟫_ℝ * (connectionOneForm12 hF).1 p ![e₂ p] := by
    conv_lhs => rw [frame_repr hF p v]
    simp only [connectionOneForm12_apply, map_add, map_smul, inner_add_left, real_inner_smul_left]
  rw [hlin, he₁, he₂, dualCoframe1_apply, dualCoframe2_apply]; ring

private lemma inner_cov_snd_fst (p : S) (v : TangentSpace I2 p) :
    ⟪(leviCivitaConnection I2 S) e₂ p v, e₁ p⟫_ℝ =
      -(T12_1 hF p * ⟪v, e₁ p⟫_ℝ + T12_2 hF p * ⟪v, e₂ p⟫_ℝ) := by
  have h := connectionOneForm12_eq hF p v
  rw [connectionOneForm12_apply, dualCoframe1_apply, dualCoframe2_apply] at h; linarith

private lemma inner_cov_fst_snd (p : S) (v : TangentSpace I2 p) :
    ⟪(leviCivitaConnection I2 S) e₁ p v, e₂ p⟫_ℝ =
      T12_1 hF p * ⟪v, e₁ p⟫_ℝ + T12_2 hF p * ⟪v, e₂ p⟫_ℝ := by
  rw [inner_cov_orthonormal_antisymm hF p v, inner_cov_snd_fst hF]; ring

/-- Koszul component formulas for `∇_X Y` in the global orthonormal frame `{e₁, e₂}`:
for `X = x₁ e₁ + x₂ e₂` and `Y = y₁ e₁ + y₂ e₂`,
`⟨∇_X Y, e₁⟩ = X(y₁) - (T¹₁₂ x₁ + T²₁₂ x₂) y₂` and
`⟨∇_X Y, e₂⟩ = X(y₂) + (T¹₁₂ x₁ + T²₁₂ x₂) y₁`. -/
theorem covDerivVec_components {X Y : Π p : S, TangentSpace I2 p}
    (_hX : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S)))
    (hY : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (Y p : TangentBundle I2 S))) (p : S) :
    let x₁ : S → ℝ := fun q ↦ ⟪X q, e₁ q⟫_ℝ
    let x₂ : S → ℝ := fun q ↦ ⟪X q, e₂ q⟫_ℝ
    let y₁ : S → ℝ := fun q ↦ ⟪Y q, e₁ q⟫_ℝ
    let y₂ : S → ℝ := fun q ↦ ⟪Y q, e₂ q⟫_ℝ
    ⟪covDerivVec X Y p, e₁ p⟫_ℝ =
      mvfderiv I2 y₁ p (X p) - (T12_1 hF p * x₁ p + T12_2 hF p * x₂ p) * y₂ p ∧
    ⟪covDerivVec X Y p, e₂ p⟫_ℝ =
      mvfderiv I2 y₂ p (X p) + (T12_1 hF p * x₁ p + T12_2 hF p * x₂ p) * y₁ p := by
  intro x₁ x₂ y₁ y₂
  have hy₁ : ContMDiff I2 𝓘(ℝ) ∞ y₁ := hY.inner_bundle hF.smooth_fst
  have hy₂ : ContMDiff I2 𝓘(ℝ) ∞ y₂ := hY.inner_bundle hF.smooth_snd
  have hY_eq : Y = fun q ↦ y₁ q • e₁ q + y₂ q • e₂ q := funext fun q ↦ frame_repr hF q (Y q)
  have hcov_add : (leviCivitaConnection I2 S) (fun q ↦ y₁ q • e₁ q + y₂ q • e₂ q) p (X p) =
      (leviCivitaConnection I2 S) (fun q ↦ y₁ q • e₁ q) p (X p) +
        (leviCivitaConnection I2 S) (fun q ↦ y₂ q • e₂ q) p (X p) :=
    congrArg (fun L : TangentSpace I2 p →L[ℝ] TangentSpace I2 p ↦ L (X p))
      ((leviCivitaConnection I2 S).isCovariantDerivativeOnUniv.add
        ((hy₁.smul_section hF.smooth_fst).mdifferentiable (by simp) p)
        ((hy₂.smul_section hF.smooth_snd).mdifferentiable (by simp) p))
  have hcov_smul1 : (leviCivitaConnection I2 S) (fun q ↦ y₁ q • e₁ q) p (X p) =
      mvfderiv I2 y₁ p (X p) • e₁ p + y₁ p • (leviCivitaConnection I2 S) e₁ p (X p) := by
    have hl := congrArg (fun L : TangentSpace I2 p →L[ℝ] TangentSpace I2 p ↦ L (X p))
      ((leviCivitaConnection I2 S).isCovariantDerivativeOnUniv.leibniz
        (hF.smooth_fst.mdifferentiable (by simp) p) (hy₁.mdifferentiable (by simp) p))
    change (leviCivitaConnection I2 S) (fun q ↦ y₁ q • e₁ q) p (X p) =
      y₁ p • (leviCivitaConnection I2 S) e₁ p (X p) + mvfderiv I2 y₁ p (X p) • e₁ p at hl
    rw [hl, add_comm]
  have hcov_smul2 : (leviCivitaConnection I2 S) (fun q ↦ y₂ q • e₂ q) p (X p) =
      mvfderiv I2 y₂ p (X p) • e₂ p + y₂ p • (leviCivitaConnection I2 S) e₂ p (X p) := by
    have hl := congrArg (fun L : TangentSpace I2 p →L[ℝ] TangentSpace I2 p ↦ L (X p))
      ((leviCivitaConnection I2 S).isCovariantDerivativeOnUniv.leibniz
        (hF.smooth_snd.mdifferentiable (by simp) p) (hy₂.mdifferentiable (by simp) p))
    change (leviCivitaConnection I2 S) (fun q ↦ y₂ q • e₂ q) p (X p) =
      y₂ p • (leviCivitaConnection I2 S) e₂ p (X p) + mvfderiv I2 y₂ p (X p) • e₂ p at hl
    rw [hl, add_comm]
  have h11 : ⟪e₁ p, e₁ p⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one ((hF.orthonormal p).1 0)
  have h22 : ⟪e₂ p, e₂ p⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one ((hF.orthonormal p).1 1)
  have h12 : ⟪e₁ p, e₂ p⟫_ℝ = 0 := (hF.orthonormal p).2 (by decide : (0 : Fin 2) ≠ 1)
  have h21 : ⟪e₂ p, e₁ p⟫_ℝ = 0 := (hF.orthonormal p).2 (by decide : (1 : Fin 2) ≠ 0)
  have hc11 := inner_cov_unit_self_eq_zero hF.smooth_fst (fun q ↦ (hF.orthonormal q).1 0) p (X p)
  have hc22 := inner_cov_unit_self_eq_zero hF.smooth_snd (fun q ↦ (hF.orthonormal q).1 1) p (X p)
  rw [covDerivVec_apply, hY_eq, hcov_add, hcov_smul1, hcov_smul2]
  constructor
  · simp only [inner_add_left, real_inner_smul_left, h11, h21, hc11, inner_cov_snd_fst hF]; ring
  · simp only [inner_add_left, real_inner_smul_left, h12, h22, hc22, inner_cov_fst_snd hF]; ring

/-- Koszul component formulas for the covariant derivative along a smooth curve `γ : ℝ → S` on an
open set `I`: for `γ'(t) = x₁(t) e₁ + x₂(t) e₂` and `Y(t) = y₁(t) e₁ + y₂(t) e₂`,
`⟨D_t Y(t), e₁(γ t)⟩ = y₁'(t) - (T¹₁₂(γ t) x₁(t) + T²₁₂(γ t) x₂(t)) y₂(t)` and
`⟨D_t Y(t), e₂(γ t)⟩ = y₂'(t) + (T¹₁₂(γ t) x₁(t) + T²₁₂(γ t) x₂(t)) y₁(t)`. -/
theorem alongCurve_components {γ : ℝ → S} {I : Set ℝ} (hI : IsOpen I)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ γ I)
    {Y : ∀ t : ℝ, TangentSpace I2 (γ t)}
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I2.tangent ∞ (fun t ↦ TotalSpace.mk' Plane (γ t) (Y t)) I)
    {t : ℝ} (ht : t ∈ I) :
    let x₁ : ℝ → ℝ := fun r ↦ ⟪TauCeti.Manifold.curveVelocity I2 γ r, e₁ (γ r)⟫_ℝ
    let x₂ : ℝ → ℝ := fun r ↦ ⟪TauCeti.Manifold.curveVelocity I2 γ r, e₂ (γ r)⟫_ℝ
    let y₁ : ℝ → ℝ := fun r ↦ ⟪Y r, e₁ (γ r)⟫_ℝ
    let y₂ : ℝ → ℝ := fun r ↦ ⟪Y r, e₂ (γ r)⟫_ℝ
    ⟪alongCurve (leviCivitaConnection I2 S) γ Y t, e₁ (γ t)⟫_ℝ =
      deriv y₁ t - (T12_1 hF (γ t) * x₁ t + T12_2 hF (γ t) * x₂ t) * y₂ t ∧
    ⟪alongCurve (leviCivitaConnection I2 S) γ Y t, e₂ (γ t)⟫_ℝ =
      deriv y₂ t + (T12_1 hF (γ t) * x₁ t + T12_2 hF (γ t) * x₂ t) * y₁ t := by
  intro x₁ x₂ y₁ y₂
  let cov := leviCivitaConnection I2 S
  have hγ_at := (hγ.contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
  have hY_at := hY.contMDiffAt (hI.mem_nhds ht)
  have he₁_c : ContMDiffAt 𝓘(ℝ, ℝ) I2.tangent ∞
      (fun r ↦ TotalSpace.mk' Plane (γ r) (e₁ (γ r))) t :=
    (hF.smooth_fst (γ t)).comp t (hγ.contMDiffAt (hI.mem_nhds ht))
  have he₂_c : ContMDiffAt 𝓘(ℝ, ℝ) I2.tangent ∞
      (fun r ↦ TotalSpace.mk' Plane (γ r) (e₂ (γ r))) t :=
    (hF.smooth_snd (γ t)).comp t (hγ.contMDiffAt (hI.mem_nhds ht))
  have hy₁_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ y₁ t := hY_at.inner_bundle he₁_c
  have hy₂_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ y₂ t := hY_at.inner_bundle he₂_c
  have hY_eq : Y = fun r ↦ y₁ r • e₁ (γ r) + y₂ r • e₂ (γ r) :=
    funext fun r ↦ frame_repr hF (γ r) (Y r)
  have hbase := FiberBundle.mem_baseSet_trivializationAt Plane (TangentSpace I2) (γ t)
  have hsc₁ : DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ γ
      (fun r ↦ e₁ (γ r)) (γ t) : ℝ → Plane) t :=
    TauCeti.Manifold.differentiableAt_sectionCoord γ _ (he₁_c.mdifferentiableAt (by simp)) hbase
  have hsc₂ : DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ γ
      (fun r ↦ e₂ (γ r)) (γ t) : ℝ → Plane) t :=
    TauCeti.Manifold.differentiableAt_sectionCoord γ _ (he₂_c.mdifferentiableAt (by simp)) hbase
  have hsc_sm₁ : DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ γ
      (fun r ↦ y₁ r • e₁ (γ r)) (γ t) : ℝ → Plane) t := by
    have heq : (TauCeti.Manifold.sectionCoord ℝ γ (fun r ↦ y₁ r • e₁ (γ r)) (γ t) : ℝ → Plane) =
        fun r ↦ y₁ r • TauCeti.Manifold.sectionCoord ℝ γ (fun r ↦ e₁ (γ r)) (γ t) r :=
      funext fun r ↦ by
        rw [TauCeti.Manifold.sectionCoord_apply, TauCeti.Manifold.sectionCoord_apply, map_smul]
    rw [heq]
    exact (hy₁_at.mdifferentiableAt (by simp)).differentiableAt.smul hsc₁
  have hsc_sm₂ : DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ γ
      (fun r ↦ y₂ r • e₂ (γ r)) (γ t) : ℝ → Plane) t := by
    have heq : (TauCeti.Manifold.sectionCoord ℝ γ (fun r ↦ y₂ r • e₂ (γ r)) (γ t) : ℝ → Plane) =
        fun r ↦ y₂ r • TauCeti.Manifold.sectionCoord ℝ γ (fun r ↦ e₂ (γ r)) (γ t) r :=
      funext fun r ↦ by
        rw [TauCeti.Manifold.sectionCoord_apply, TauCeti.Manifold.sectionCoord_apply, map_smul]
    rw [heq]
    exact (hy₂_at.mdifferentiableAt (by simp)).differentiableAt.smul hsc₂
  have hD_add := alongCurve_add cov γ (fun r ↦ y₁ r • e₁ (γ r)) (fun r ↦ y₂ r • e₂ (γ r))
    hsc_sm₁ hsc_sm₂
  have hD_smul1 := alongCurve_smul cov γ (fun r ↦ e₁ (γ r)) y₁
    (hy₁_at.mdifferentiableAt (by simp)).differentiableAt hsc₁
  have hD_smul2 := alongCurve_smul cov γ (fun r ↦ e₂ (γ r)) y₂
    (hy₂_at.mdifferentiableAt (by simp)).differentiableAt hsc₂
  have hp1 := alongCurve_pullback cov γ e₁ (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_at)
    (hF.smooth_fst.mdifferentiable (by simp) (γ t))
  have hp2 := alongCurve_pullback cov γ e₂ (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_at)
    (hF.smooth_snd.mdifferentiable (by simp) (γ t))
  have h11 : ⟪e₁ (γ t), e₁ (γ t)⟫_ℝ = 1 :=
    inner_self_eq_one_of_norm_eq_one ((hF.orthonormal (γ t)).1 0)
  have h22 : ⟪e₂ (γ t), e₂ (γ t)⟫_ℝ = 1 :=
    inner_self_eq_one_of_norm_eq_one ((hF.orthonormal (γ t)).1 1)
  have h12 : ⟪e₁ (γ t), e₂ (γ t)⟫_ℝ = 0 := (hF.orthonormal (γ t)).2 (by decide : (0 : Fin 2) ≠ 1)
  have h21 : ⟪e₂ (γ t), e₁ (γ t)⟫_ℝ = 0 := (hF.orthonormal (γ t)).2 (by decide : (1 : Fin 2) ≠ 0)
  have hc11 : ⟪cov e₁ (γ t) (TauCeti.Manifold.curveVelocity I2 γ t), e₁ (γ t)⟫_ℝ = 0 :=
    inner_cov_unit_self_eq_zero hF.smooth_fst (fun q ↦ (hF.orthonormal q).1 0) (γ t)
      (TauCeti.Manifold.curveVelocity I2 γ t)
  have hc22 : ⟪cov e₂ (γ t) (TauCeti.Manifold.curveVelocity I2 γ t), e₂ (γ t)⟫_ℝ = 0 :=
    inner_cov_unit_self_eq_zero hF.smooth_snd (fun q ↦ (hF.orthonormal q).1 1) (γ t)
      (TauCeti.Manifold.curveVelocity I2 γ t)
  have hc21 : ⟪cov e₂ (γ t) (TauCeti.Manifold.curveVelocity I2 γ t), e₁ (γ t)⟫_ℝ =
      -(T12_1 hF (γ t) * x₁ t + T12_2 hF (γ t) * x₂ t) :=
    inner_cov_snd_fst hF (γ t) (TauCeti.Manifold.curveVelocity I2 γ t)
  have hc12 : ⟪cov e₁ (γ t) (TauCeti.Manifold.curveVelocity I2 γ t), e₂ (γ t)⟫_ℝ =
      T12_1 hF (γ t) * x₁ t + T12_2 hF (γ t) * x₂ t :=
    inner_cov_fst_snd hF (γ t) (TauCeti.Manifold.curveVelocity I2 γ t)
  rw [hY_eq, hD_add, hD_smul1, hD_smul2, hp1, hp2]
  constructor
  · simp only [inner_add_left, real_inner_smul_left, h11, h21, hc11, hc21]; ring
  · simp only [inner_add_left, real_inner_smul_left, h12, h22, hc22, hc12]; ring

/-- **Gauss equation**: the Gaussian curvature equals `dΘ¹₂(e₁, e₂)` for any global smooth
orthonormal frame `{e₁, e₂}`. -/
theorem gaussianCurvature_eq_mextDeriv_connectionOneForm12 [T2Space S] (p : S) :
    gaussianCurvature S p =
      TauCeti.mextDeriv (connectionOneForm12 hF).1 p ![e₁ p, e₂ p] := by
  let cov := leviCivitaConnection I2 S
  rw [gaussianCurvature_eq_inner_curvatureTensor_orthonormal S p (hF.orthonormal p),
    cov.curvatureTensor_apply p hF.smooth_fst hF.smooth_snd hF.smooth_snd,
    CovariantDerivative.curvatureOperator_apply,
    TauCeti.SmoothForm.mextDeriv_apply_one
      (hF.smooth_fst.mdifferentiable (by simp) p) (hF.smooth_snd.mdifferentiable (by simp) p)]
  have horth_cov (v w : TangentSpace I2 p) : ⟪cov e₂ p v, cov e₁ p w⟫_ℝ = 0 := by
    have h2 : cov e₂ p v = ⟪cov e₂ p v, e₁ p⟫_ℝ • e₁ p := by
      have hr := frame_repr hF p (cov e₂ p v)
      rwa [inner_cov_unit_self_eq_zero hF.smooth_snd
        (fun q ↦ (hF.orthonormal q).1 1) p v, zero_smul, add_zero] at hr
    have h1 : cov e₁ p w = ⟪cov e₁ p w, e₂ p⟫_ℝ • e₂ p := by
      have hr := frame_repr hF p (cov e₁ p w)
      rwa [inner_cov_unit_self_eq_zero hF.smooth_fst
        (fun q ↦ (hF.orthonormal q).1 0) p w, zero_smul, zero_add] at hr
    have h12 : ⟪e₁ p, e₂ p⟫_ℝ = 0 := (hF.orthonormal p).2 (by decide : (0 : Fin 2) ≠ 1)
    rw [h2, h1, real_inner_smul_left, real_inner_smul_right, h12]; ring
  have h1 : mvfderiv I2 (fun q ↦ (connectionOneForm12 hF).1 q ![e₂ q]) p (e₁ p) =
      ⟪cov (fun q ↦ cov e₂ q (e₂ q)) p (e₁ p), e₁ p⟫_ℝ := by
    rw [show (fun q ↦ (connectionOneForm12 hF).1 q ![e₂ q]) =
      fun q ↦ ⟪cov e₂ q (e₂ q), e₁ q⟫_ℝ from funext fun q ↦ connectionOneForm12_apply hF q (e₂ q)]
    have hcov22 := CovariantDerivative.contMDiff_apply cov hF.smooth_snd hF.smooth_snd
    have hmp := (isMetricCompatible_leviCivitaConnection (I := I2) (M := S)).mvfderiv_inner_eq e₁
      (hcov22.mdifferentiable (by simp) p) (hF.smooth_fst.mdifferentiable (by simp) p)
    dsimp only at hmp; rw [hmp, horth_cov (e₂ p) (e₁ p), add_zero]
  have h2 : mvfderiv I2 (fun q ↦ (connectionOneForm12 hF).1 q ![e₁ q]) p (e₂ p) =
      ⟪cov (fun q ↦ cov e₂ q (e₁ q)) p (e₂ p), e₁ p⟫_ℝ := by
    rw [show (fun q ↦ (connectionOneForm12 hF).1 q ![e₁ q]) =
      fun q ↦ ⟪cov e₂ q (e₁ q), e₁ q⟫_ℝ from funext fun q ↦ connectionOneForm12_apply hF q (e₁ q)]
    have hcov21 := CovariantDerivative.contMDiff_apply cov hF.smooth_fst hF.smooth_snd
    have hmp := (isMetricCompatible_leviCivitaConnection (I := I2) (M := S)).mvfderiv_inner_eq e₂
      (hcov21.mdifferentiable (by simp) p) (hF.smooth_fst.mdifferentiable (by simp) p)
    dsimp only at hmp; rw [hmp, horth_cov (e₁ p) (e₂ p), add_zero]
  rw [h1, h2, connectionOneForm12_apply, inner_sub_left, inner_sub_left]

end FrameComputations

/-- Counterexample showing that reversing the off-diagonal sign in the expansion of `i_X Θ`
differs from the Koszul component formula `covDerivVec_components`. On `ℝ²` with metric
`[[1 + u², -u], [-u, 1]]` and global orthonormal frame `e₁ = ∂_x + u ∂_u`, `e₂ = ∂_u` (where
`T¹₁₂ = 0`, `T²₁₂ = 1`), `⟨∇_{e₂} e₂, e₁⟩ = -1`, whereas the sign-reversed formula evaluates
to `+1`. -/
theorem flippedCovDerivDisplay_ne_covDerivVec_witness :
    let gMat : (⊤ : Opens Plane) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun p ↦ Matrix.of ![![1 + (coordU p.1) ^ 2, -coordU p.1], ![-coordU p.1, 1]]
    have hg_sm : ∀ i j, ContMDiff I2 𝓘(ℝ) ∞ (fun p : (⊤ : Opens Plane) ↦ gMat p i j) := by
      intro i j; fin_cases i <;> fin_cases j
      · exact contMDiff_const.add ((contMDiff_coordU (⊤ : Opens Plane)).pow 2)
      · exact (contMDiff_coordU (⊤ : Opens Plane)).neg
      · exact (contMDiff_coordU (⊤ : Opens Plane)).neg
      · exact contMDiff_const
    have hg_pos : ∀ p : (⊤ : Opens Plane), (gMat p).PosDef := fun p ↦
      posDef_matrix_fin_two (by positivity) (by nlinarith)
    let g := openMatrixRiemannianMetric gMat hg_sm hg_pos
    let S := TauCeti.WithMetric g
    let e₁₀ : Π p : (⊤ : Opens Plane), TangentSpace I2 p :=
      fun p ↦ partialXField (⊤ : Opens Plane) p + coordU p.1 • partialUField (⊤ : Opens Plane) p
    let e₂₀ : Π p : (⊤ : Opens Plane), TangentSpace I2 p := partialUField (⊤ : Opens Plane)
    let e₁ : Π p : S, TangentSpace I2 p := liftVecField g e₁₀
    let e₂ : Π p : S, TangentSpace I2 p := liftVecField g e₂₀
    ∃ (hF : IsGlobalOrthonormalFrame e₁ e₂) (p : S),
      let x₁ : S → ℝ := fun q ↦ ⟪e₂ q, e₁ q⟫_ℝ
      let x₂ : S → ℝ := fun q ↦ ⟪e₂ q, e₂ q⟫_ℝ
      let y₂ : S → ℝ := fun q ↦ ⟪e₂ q, e₂ q⟫_ℝ
      ⟪covDerivVec e₂ e₂ p, e₁ p⟫_ℝ = -1 ∧
      mvfderiv I2 (fun q ↦ ⟪e₂ q, e₁ q⟫_ℝ) p (e₂ p) +
        (T12_1 hF p * x₁ p + T12_2 hF p * x₂ p) * y₂ p = 1 := by
  intro gMat hg_sm hg_pos g S e₁₀ e₂₀ e₁ e₂
  have he₁₀_sm : ContMDiff I2 I2.tangent ∞
      (fun p : (⊤ : Opens Plane) ↦ (e₁₀ p : TangentBundle I2 (⊤ : Opens Plane))) :=
    (contMDiff_partialXField (⊤ : Opens Plane)).add_section
      ((contMDiff_coordU (⊤ : Opens Plane)).smul_section
        (contMDiff_partialUField (⊤ : Opens Plane)))
  have he₂₀_sm := contMDiff_partialUField (⊤ : Opens Plane)
  have hF : IsGlobalOrthonormalFrame e₁ e₂ := by
    refine ⟨contMDiff_liftVecField g he₁₀_sm, contMDiff_liftVecField g he₂₀_sm, fun p ↦ ?_⟩
    have h11 : ⟪e₁ p, e₁ p⟫_ℝ = 1 := by
      rw [inner_liftVecField, openMatrixRiemannianMetric_inner]
      simp only [Fin.sum_univ_two, gMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, e₁₀, map_add, map_smul, partialXField_apply, partialUField_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisX_zero, basisX_one, basisU_zero,
        basisU_one, mul_zero, add_zero, zero_add, mul_one]; ring
    have h22 : ⟪e₂ p, e₂ p⟫_ℝ = 1 := by
      rw [inner_liftVecField, openMatrixRiemannianMetric_inner]
      simp only [Fin.sum_univ_two, gMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, e₂₀, partialUField_apply, basisU_zero, basisU_one]; ring
    have h12 : ⟪e₁ p, e₂ p⟫_ℝ = 0 := by
      rw [inner_liftVecField, openMatrixRiemannianMetric_inner]
      simp only [Fin.sum_univ_two, gMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, e₁₀, e₂₀, map_add, map_smul, partialXField_apply,
        partialUField_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisX_zero,
        basisX_one, basisU_zero, basisU_one, mul_zero, add_zero, zero_add, mul_one]; ring
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact h11
    · exact h12
    · exact (real_inner_comm _ _).trans h12
    · exact h22
  let p₀ : (⊤ : Opens Plane) := ⟨0, trivial⟩
  let p : S := TauCeti.WithMetric.toWithMetric g p₀
  refine ⟨hF, p, ?_⟩
  have hbr0 : mlieBracket I2 e₁₀ e₂₀ p₀ = -e₂₀ p₀ := by
    have hbr_zero : mlieBracket I2 (partialXField (⊤ : Opens Plane))
        (partialUField (⊤ : Opens Plane)) p₀ = 0 :=
      mlieBracket_constField_open (⊤ : Opens Plane) basisX basisU p₀
    have hbr_u_zero : mlieBracket I2 (partialUField (⊤ : Opens Plane))
        (partialUField (⊤ : Opens Plane)) p₀ = 0 := by simp
    have hsm := VectorField.mlieBracket_smul_left (I := I2)
      ((contMDiff_coordU (⊤ : Opens Plane)).mdifferentiable (by simp) p₀)
      ((contMDiff_partialUField (⊤ : Opens Plane)).mdifferentiable (by simp) p₀)
      (W := partialUField (⊤ : Opens Plane))
    have hadd := VectorField.mlieBracket_add_left (I := I2)
      ((contMDiff_partialXField (⊤ : Opens Plane)).mdifferentiable (by simp) p₀)
      (((contMDiff_coordU (⊤ : Opens Plane)).smul_section
        (contMDiff_partialUField (⊤ : Opens Plane))).mdifferentiable (by simp) p₀)
      (W := partialUField (⊤ : Opens Plane))
    have hdir : mvfderiv I2 (fun q : (⊤ : Opens Plane) ↦ coordU q.1) p₀
        (partialUField (⊤ : Opens Plane) p₀) = 1 :=
      (dirDeriv_coordU (partialUField (⊤ : Opens Plane)) p₀).trans (by simp)
    change mlieBracket I2 (partialXField (⊤ : Opens Plane) +
        (fun q : (⊤ : Opens Plane) ↦ coordU q.1) • partialUField (⊤ : Opens Plane))
      (partialUField (⊤ : Opens Plane)) p₀ = -partialUField (⊤ : Opens Plane) p₀
    rw [hadd, hbr_zero, zero_add, hsm, hbr_u_zero, smul_zero, add_zero, hdir, neg_smul, one_smul]
  have hbr : mlieBracket I2 e₁ e₂ p = -e₂ p := by
    change mlieBracket I2 (liftVecField g e₁₀) (liftVecField g e₂₀) p = -liftVecField g e₂₀ p
    rw [mlieBracket_liftVecField g (he₁₀_sm.mdifferentiable (by simp) p₀)
      (he₂₀_sm.mdifferentiable (by simp) p₀)]
    change liftVecField g (mlieBracket I2 e₁₀ e₂₀) p = -liftVecField g e₂₀ p
    rw [liftVecField_apply, hbr0, map_neg]; rfl
  have hT1 : T12_1 hF p = 0 := by
    rw [T12_1_eq_neg_inner_mlieBracket, hbr, inner_neg_left]
    have hor : ⟪e₂ p, e₁ p⟫_ℝ = 0 := (hF.orthonormal p).2 (by decide : (1 : Fin 2) ≠ 0)
    rw [hor, neg_zero, neg_zero]
  have hT2 : T12_2 hF p = 1 := by
    rw [T12_2_eq_neg_inner_mlieBracket, hbr, inner_neg_left]
    have hor : ⟪e₂ p, e₂ p⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one ((hF.orthonormal p).1 1)
    rw [hor, neg_neg]
  have hcomp := (covDerivVec_components hF hF.smooth_snd hF.smooth_snd p).1
  have hx1_const : (fun q : S ↦ ⟪e₂ q, e₁ q⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    funext fun q ↦ (hF.orthonormal q).2 (by decide : (1 : Fin 2) ≠ 0)
  have hx1p : ⟪e₂ p, e₁ p⟫_ℝ = 0 := congrFun hx1_const p
  have hx2p : ⟪e₂ p, e₂ p⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one ((hF.orthonormal p).1 1)
  have hderiv0 : mvfderiv I2 (fun q : S ↦ ⟪e₂ q, e₁ q⟫_ℝ) p (e₂ p) = 0 := by
    rw [hx1_const, mvfderiv_const (c := (0 : ℝ)), zero_apply]
  dsimp only at hcomp ⊢
  rw [hderiv0, hT1, hT2, hx1p, hx2p] at hcomp ⊢
  exact ⟨by linarith, by ring⟩

end SurfaceCurvatureAndFrames

/-! ### Geodesics, Pregeodesics, and Vector Fields (§2.2) -/

section GeodesicsAndPregeodesics

variable (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S]
  [IsManifold I2 ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I2 x)]
  [IsContMDiffRiemannianBundle I2 ∞ Plane (fun x : S ↦ TangentSpace I2 x)]

/-- A smooth curve `γ : ℝ → S` on an open parameter set `I` is a pregeodesic if
`∇_{γ'(t)} γ'(t) = σ(t) γ'(t)` for some smooth scalar function `σ` on `I`. -/
structure IsPregeodesicCurveOn (γ : ℝ → S) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ γ I
  proportional : ∃ σ : ℝ → ℝ, ContDiffOn ℝ ∞ σ I ∧ ∀ t ∈ I,
    CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I2 S) γ t =
      σ t • TauCeti.Manifold.curveVelocity I2 γ t

variable {S}

theorem isPregeodesicCurveOn_iff (γ : ℝ → S) (I : Set ℝ) :
    IsPregeodesicCurveOn S γ I ↔
      IsOpen I ∧ ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ γ I ∧
      ∃ σ : ℝ → ℝ, ContDiffOn ℝ ∞ σ I ∧ ∀ t ∈ I,
        CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I2 S) γ t =
          σ t • TauCeti.Manifold.curveVelocity I2 γ t :=
  ⟨fun h ↦ ⟨h.isOpen, h.contMDiffOn, h.proportional⟩, fun ⟨ho, hc, hp⟩ ↦ ⟨ho, hc, hp⟩⟩

/-- Every geodesic on an open parameter set `I` is a pregeodesic on `I`. -/
theorem isPregeodesicCurveOn_of_isGeodesicCurveOn {γ : ℝ → S} {I : Set ℝ}
    (hI : IsOpen I) (hγ : TauCeti.Manifold.IsGeodesicCurveOn I2 γ I) :
    IsPregeodesicCurveOn S γ I where
  isOpen := hI
  contMDiffOn := hγ.contMDiffOn_infty
  proportional := ⟨0, contDiffOn_const, fun t ht ↦ by
    have hz := (TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen (I := I2) hI).1 hγ
    rw [hz.2 t ht, Pi.zero_apply, zero_smul]⟩

/-- On an open parameter set `I`, a curve `γ` is a geodesic if and only if it is a smooth
curve with zero covariant acceleration on `I`. -/
theorem isGeodesicCurveOn_iff_isPregeodesicCurveOn_zero {γ : ℝ → S} {I : Set ℝ} (hI : IsOpen I) :
    TauCeti.Manifold.IsGeodesicCurveOn I2 γ I ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ γ I ∧ ∀ t ∈ I,
        CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I2 S) γ t = 0 :=
  ⟨fun h ↦ ⟨h.contMDiffOn_infty, ((TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen hI).1 h).2⟩,
   fun ⟨hsm, hacc⟩ ↦
    (TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen hI).2 ⟨hsm.of_le (by simp), hacc⟩⟩

variable (S)

/-- A smooth vector field `X` on `S` is a pregeodesic vector field if `∇_X X = σ X` for some
smooth function `σ : S → ℝ`. -/
structure IsPregeodesicVecField (X : Π p : S, TangentSpace I2 p) : Prop where
  smooth : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S))
  proportional : ∃ σ : S → ℝ, ContMDiff I2 𝓘(ℝ) ∞ σ ∧
    ∀ p : S, CovariantDerivative.leviCivitaConnection I2 S X p (X p) = σ p • X p

/-- A smooth vector field `X` on `S` is a geodesic vector field if `∇_X X = 0`. -/
structure IsGeodesicVecField (X : Π p : S, TangentSpace I2 p) : Prop where
  smooth : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S))
  covDeriv_self_eq_zero :
    ∀ p : S, CovariantDerivative.leviCivitaConnection I2 S X p (X p) = 0

variable {S}

theorem isPregeodesicVecField_iff (X : Π p : S, TangentSpace I2 p) :
    IsPregeodesicVecField S X ↔
      ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S)) ∧
      ∃ σ : S → ℝ, ContMDiff I2 𝓘(ℝ) ∞ σ ∧
        ∀ p : S, CovariantDerivative.leviCivitaConnection I2 S X p (X p) = σ p • X p :=
  ⟨fun h ↦ ⟨h.smooth, h.proportional⟩, fun ⟨hs, hp⟩ ↦ ⟨hs, hp⟩⟩

theorem isGeodesicVecField_iff (X : Π p : S, TangentSpace I2 p) :
    IsGeodesicVecField S X ↔
      ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S)) ∧
      ∀ p : S, CovariantDerivative.leviCivitaConnection I2 S X p (X p) = 0 :=
  ⟨fun h ↦ ⟨h.smooth, h.covDeriv_self_eq_zero⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, hc⟩⟩

theorem IsGeodesicVecField.isPregeodesicVecField {X : Π p : S, TangentSpace I2 p}
    (hX : IsGeodesicVecField S X) : IsPregeodesicVecField S X where
  smooth := hX.smooth
  proportional := ⟨0, contMDiff_const, fun p ↦ by
    rw [hX.covDeriv_self_eq_zero p, Pi.zero_apply, zero_smul]⟩

omit [RiemannianBundle (fun x : S ↦ TangentSpace I2 x)]
  [IsContMDiffRiemannianBundle I2 ∞ Plane (fun x : S ↦ TangentSpace I2 x)] in
private lemma contMDiffOn_of_isMIntegralCurveOn_open {X : Π p : S, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S)))
    {γ : ℝ → S} {I : Set ℝ} (hI : IsOpen I) (hγ : IsMIntegralCurveOn γ X I) :
    ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ γ I := by
  rw [contMDiffOn_infty]; intro n
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) I2 (n + 1 : ℕ) γ I := by
    let _ : IsManifold I2 (n + 1 : ℕ) S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    exact TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn n hI.uniqueDiffOn hγ
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (fun t _ ↦ (hX.of_le (by exact_mod_cast le_top)).contMDiffAt)
  exact h1.of_le (by exact_mod_cast Nat.le_succ n)

omit [IsManifold I2 ∞ S] [RiemannianBundle (fun x : S ↦ TangentSpace I2 x)]
  [IsContMDiffRiemannianBundle I2 ∞ Plane (fun x : S ↦ TangentSpace I2 x)] in
private lemma curveVelocity_of_isMIntegralCurveOn_open {X : Π p : S, TangentSpace I2 p}
    {γ : ℝ → S} {I : Set ℝ} (hI : IsOpen I) (hγ : IsMIntegralCurveOn γ X I) {t : ℝ} (ht : t ∈ I) :
    TauCeti.Manifold.curveVelocity I2 γ t = X (γ t) := by
  rw [TauCeti.Manifold.curveVelocity_apply, ((hγ t ht).hasMFDerivAt (hI.mem_nhds ht)).mfderiv]
  exact one_smul ℝ (X (γ t))

private lemma acceleration_of_isMIntegralCurveOn_open {X : Π p : S, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S)))
    {γ : ℝ → S} {I : Set ℝ} (hI : IsOpen I) (hγ : IsMIntegralCurveOn γ X I) {t : ℝ} (ht : t ∈ I) :
    CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I2 S) γ t =
      CovariantDerivative.leviCivitaConnection I2 S X (γ t) (X (γ t)) := by
  have hγ_sm := contMDiffOn_of_isMIntegralCurveOn_open hX hI hγ
  have hγ_at := (hγ_sm.contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
  have hvel : TauCeti.Manifold.curveVelocity I2 γ =ᶠ[𝓝 t] fun r ↦ X (γ r) :=
    Filter.eventually_of_mem (hI.mem_nhds ht) fun r hr ↦
      curveVelocity_of_isMIntegralCurveOn_open hI hγ hr
  rw [CovariantDerivative.acceleration_def,
    CovariantDerivative.alongCurve_congr (leviCivitaConnection I2 S) γ _ hvel,
    CovariantDerivative.alongCurve_pullback (leviCivitaConnection I2 S) γ X
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_at) (hX.mdifferentiable (by simp) (γ t)),
    curveVelocity_of_isMIntegralCurveOn_open hI hγ ht]

/-- Every integral curve of a geodesic vector field on an open set is a geodesic. -/
theorem IsGeodesicVecField.integralCurve_isGeodesic {X : Π p : S, TangentSpace I2 p}
    (hX : IsGeodesicVecField S X) {γ : ℝ → S} {I : Set ℝ} (hI : IsOpen I)
    (hγ : IsMIntegralCurveOn γ X I) : TauCeti.Manifold.IsGeodesicCurveOn I2 γ I := by
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen hI]
  refine ⟨(contMDiffOn_of_isMIntegralCurveOn_open hX.smooth hI hγ).of_le (by simp), fun t ht ↦ ?_⟩
  rw [acceleration_of_isMIntegralCurveOn_open hX.smooth hI hγ ht, hX.covDeriv_self_eq_zero]

/-- A smooth vector field is a geodesic vector field if and only if all of its integral curves on
open sets are geodesics. -/
theorem isGeodesicVecField_iff_integralCurves {X : Π p : S, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S))) :
    IsGeodesicVecField S X ↔
      ∀ (γ : ℝ → S) (I : Set ℝ), IsOpen I → IsMIntegralCurveOn γ X I →
        TauCeti.Manifold.IsGeodesicCurveOn I2 γ I := by
  refine ⟨fun h γ I hI hγ ↦ h.integralCurve_isGeodesic hI hγ, fun h ↦ ⟨hX, fun p ↦ ?_⟩⟩
  obtain ⟨γ, hγ0, hγ_at⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ)
    ((hX p).of_le (by simp) : ContMDiffAt I2 I2.tangent (1 : ℕ) _ p)
  obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ_at
  obtain ⟨I, hIs, hI_open, h0I⟩ := mem_nhds_iff.mp hs
  have hγI : IsMIntegralCurveOn γ X I := fun t ht ↦ (hγs t (hIs ht)).mono hIs
  have hacc0 := ((TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen hI_open).1
    (h γ I hI_open hγI)).2 0 h0I
  rw [acceleration_of_isMIntegralCurveOn_open hX hI_open hγI h0I, hγ0] at hacc0; exact hacc0

/-- Every integral curve of a pregeodesic vector field on an open set is a pregeodesic. -/
theorem IsPregeodesicVecField.integralCurve_isPregeodesic {X : Π p : S, TangentSpace I2 p}
    (hX : IsPregeodesicVecField S X) {γ : ℝ → S} {I : Set ℝ} (hI : IsOpen I)
    (hγ : IsMIntegralCurveOn γ X I) : IsPregeodesicCurveOn S γ I := by
  have hγ_sm := contMDiffOn_of_isMIntegralCurveOn_open hX.smooth hI hγ
  obtain ⟨σ, hσ_sm, hσ_eq⟩ := hX.proportional
  refine ⟨hI, hγ_sm, σ ∘ γ, contMDiffOn_iff_contDiffOn.mp (hσ_sm.comp_contMDiffOn hγ_sm),
    fun t ht ↦ ?_⟩
  rw [acceleration_of_isMIntegralCurveOn_open hX.smooth hI hγ ht, hσ_eq (γ t),
    Function.comp_apply, curveVelocity_of_isMIntegralCurveOn_open hI hγ ht]

/-- If a smooth nonvanishing vector field `X` has the property that every integral curve on an open
set is a pregeodesic, then `X` is a pregeodesic vector field. -/
theorem integralCurves_pregeodesic_imp_isPregeodesicVecField {X : Π p : S, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (X p : TangentBundle I2 S)))
    (hX_ne : ∀ p : S, X p ≠ 0)
    (h : ∀ (γ : ℝ → S) (I : Set ℝ), IsOpen I → IsMIntegralCurveOn γ X I →
      IsPregeodesicCurveOn S γ I) : IsPregeodesicVecField S X := by
  let cov := leviCivitaConnection I2 S
  have hcovX := CovariantDerivative.contMDiff_apply cov hX hX
  let σ : S → ℝ := fun p ↦ ⟪cov X p (X p), X p⟫_ℝ / ⟪X p, X p⟫_ℝ
  have hσ_sm : ContMDiff I2 𝓘(ℝ) ∞ σ :=
    (hcovX.inner_bundle hX).div₀ (hX.inner_bundle hX) fun p ↦ inner_self_ne_zero.mpr (hX_ne p)
  refine ⟨hX, σ, hσ_sm, fun p ↦ ?_⟩
  obtain ⟨γ, hγ0, hγ_at⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ)
    ((hX p).of_le (by simp) : ContMDiffAt I2 I2.tangent (1 : ℕ) _ p)
  obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ_at
  obtain ⟨I, hIs, hI_open, h0I⟩ := mem_nhds_iff.mp hs
  have hγI : IsMIntegralCurveOn γ X I := fun t ht ↦ (hγs t (hIs ht)).mono hIs
  obtain ⟨_, _, c, _, hc⟩ := h γ I hI_open hγI
  have hacc0 := hc 0 h0I
  rw [acceleration_of_isMIntegralCurveOn_open hX hI_open hγI h0I,
    curveVelocity_of_isMIntegralCurveOn_open hI_open hγI h0I, hγ0] at hacc0
  have hc_eq : c 0 = σ p := by
    have hinner := congrArg (fun w : TangentSpace I2 p ↦ ⟪w, X p⟫_ℝ) hacc0
    rw [real_inner_smul_left] at hinner
    have hne : ⟪X p, X p⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr (hX_ne p)
    dsimp only [σ]; rw [hinner]; field_simp [hne]
  rw [hacc0, hc_eq]

/-- **Arc-length reparametrization of a regular pregeodesic**: any regular smooth pregeodesic `γ`
on a compact interval `[a, b] ⊆ I` (`a < b`) can be reparametrized by a strictly increasing smooth
reparametrization `ψ : ℝ → ℝ` onto `[a, b]` so that `γ ∘ ψ` is a unit-speed geodesic on
`(0, L)`, where `L = ∫ r in a..b, ‖γ'(r)‖`. -/
theorem exists_geodesic_reparametrization_of_isPregeodesicCurveOn
    {γ : ℝ → S} {I : Set ℝ} (hγ : IsPregeodesicCurveOn S γ I)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hreg : ∀ t ∈ Icc a b, TauCeti.Manifold.curveVelocity I2 γ t ≠ 0) :
    let L : ℝ := ∫ r in a..b, ‖TauCeti.Manifold.curveVelocity I2 γ r‖
    ∃ ψ : ℝ → ℝ,
      0 < L ∧ StrictMono ψ ∧
      (∀ t ∈ Icc a b, ψ (∫ r in a..t, ‖TauCeti.Manifold.curveVelocity I2 γ r‖) = t) ∧
      (∀ s ∈ Icc 0 L, ψ s ∈ Icc a b) ∧ (γ ∘ ψ) 0 = γ a ∧ (γ ∘ ψ) L = γ b ∧
      TauCeti.Manifold.IsGeodesicCurveOn I2 (γ ∘ ψ) (Ioo 0 L) ∧
      ∀ s ∈ Ioo 0 L, ‖TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) s‖ = 1 := by
  intro L
  let v : ℝ → ℝ := fun r ↦ ‖TauCeti.Manifold.curveVelocity I2 γ r‖
  have hv_sq_sm : ContDiffOn ℝ ∞ (fun t ↦ ⟪TauCeti.Manifold.curveVelocity I2 γ t,
      TauCeti.Manifold.curveVelocity I2 γ t⟫_ℝ) I := by
    have hinner := hγ.contMDiffOn.contDiffOn_inner_mfderiv (m := ∞) (by simp) hγ.isOpen 1 1
    simpa only [TauCeti.Manifold.curveVelocity_apply] using hinner
  have hv_pos : ∀ r ∈ Icc a b, 0 < v r := fun r hr ↦ norm_pos_iff.2 (hreg r hr)
  have hv_contDiffAt : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ v r := fun r hr ↦ by
    have hsq_pos : 0 < ⟪TauCeti.Manifold.curveVelocity I2 γ r,
        TauCeti.Manifold.curveVelocity I2 γ r⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (hv_pos r hr)
    refine ((hv_sq_sm.contDiffAt (hγ.isOpen.mem_nhds (hsub hr))).sqrt
      hsq_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    exact (norm_eq_sqrt_real_inner (TauCeti.Manifold.curveVelocity I2 γ t)).symm
  have hv_cont : ContinuousOn v (Icc a b) :=
    fun r hr ↦ (hv_contDiffAt r hr).continuousAt.continuousWithinAt
  obtain ⟨ψ, hψ_mono, hψ_C1, hψ_left, hψ_right⟩ :=
    TauCeti.exists_contDiff_inverse_intervalIntegral hab.le hv_cont hv_pos
  have hψa : ψ 0 = a := by simpa using hψ_left a (left_mem_Icc.2 hab.le)
  have hψb : ψ L = b := hψ_left b (right_mem_Icc.2 hab.le)
  have hL : 0 < L := hψ_mono.lt_iff_lt.1 (by rw [hψa, hψb]; exact hab)
  have hψ_deriv_C1 : ContDiffOn ℝ 1 (derivWithin ψ (Ioo 0 L)) (Ioo 0 L) := by
    have hderiv_eq : EqOn (derivWithin ψ (Ioo 0 L)) (fun s ↦ (v (ψ s))⁻¹) (Ioo 0 L) := fun s hs ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioo hs, (hψ_right s (Ioo_subset_Icc_self hs)).2.2.deriv]
    refine ContDiffOn.congr (fun s hs ↦ ?_) hderiv_eq
    have hmem := (hψ_right s (Ioo_subset_Icc_self hs)).1
    exact (((hv_contDiffAt (ψ s) hmem).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp s
      hψ_C1.contDiffAt |>.inv (hv_pos (ψ s) hmem).ne').contDiffWithinAt
  have hψ_C2_Ioo : ContDiffOn ℝ 2 ψ (Ioo 0 L) := by
    rw [show (2 : ℕ∞ω) = ((1 : ℕ) + 1 : ℕ∞ω) from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioo 0 L)]
    exact ⟨(hψ_C1.differentiable one_ne_zero).differentiableOn, by simp, hψ_deriv_C1⟩
  have hmaps : MapsTo ψ (Ioo 0 L) I := fun s hs ↦ hsub (hψ_right s (Ioo_subset_Icc_self hs)).1
  have hcomp_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I2 2 (γ ∘ ψ) (Ioo 0 L) :=
    (hγ.contMDiffOn.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).comp
      (contMDiffOn_iff_contDiffOn.2 hψ_C2_Ioo) hmaps
  have hunit : ∀ s ∈ Ioo 0 L, ‖TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) s‖ = 1 := fun s hs ↦ by
    have hmem := (hψ_right s (Ioo_subset_Icc_self hs)).1
    have hγd := (hγ.contMDiffOn.contMDiffAt
      (hγ.isOpen.mem_nhds (hsub hmem))).mdifferentiableAt (by simp)
    rw [TauCeti.Manifold.curveVelocity_comp (hψ_right s (Ioo_subset_Icc_self hs)).2.2 hγd,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hv_pos (ψ s) hmem))]
    exact inv_mul_cancel₀ (hv_pos (ψ s) hmem).ne'
  obtain ⟨σ, _, hσ_acc⟩ := hγ.proportional
  refine ⟨ψ, hL, hψ_mono, hψ_left, fun s hs ↦ (hψ_right s hs).1,
    by rw [Function.comp_apply, hψa], by rw [Function.comp_apply, hψb], ?_, hunit⟩
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo]
  refine ⟨hcomp_C2, fun s hs ↦ ?_⟩
  have hmem := (hψ_right s (Ioo_subset_Icc_self hs)).1
  have hV := TauCeti.Manifold.differentiableWithinAt_sectionCoord_curveVelocityWithin γ
    hγ.isOpen.uniqueDiffOn (hγ.contMDiffOn.of_le (by norm_num)) (hmaps hs)
    (FiberBundle.mem_baseSet_trivializationAt Plane (TangentSpace I2) (γ (ψ s)))
  have hacc_comp := CovariantDerivative.accelerationWithin_comp (leviCivitaConnection I2 S)
    γ (uniqueDiffOn_Ioo 0 L) hs (hψ_C1.differentiable one_ne_zero).differentiableOn
    ((hψ_deriv_C1.differentiableOn one_ne_zero) s hs) hmaps
    (hγ.contMDiffOn.mdifferentiableOn (by simp)) hV
  rw [CovariantDerivative.accelerationWithin_of_mem_nhds _ _ (isOpen_Ioo.mem_nhds hs),
    CovariantDerivative.accelerationWithin_of_mem_nhds _ _ (hγ.isOpen.mem_nhds (hmaps hs)),
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hγ.isOpen.mem_nhds (hmaps hs)),
    hσ_acc (ψ s) (hmaps hs), smul_smul, ← add_smul] at hacc_comp
  have hderiv_unit : HasDerivAt
      (fun r ↦ ⟪TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) r,
        TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) r⟫_ℝ)
      (2 * ⟪CovariantDerivative.acceleration (leviCivitaConnection I2 S) (γ ∘ ψ) s,
        TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) s⟫_ℝ) s := by
    have hγψ_at := hcomp_C2.contMDiffAt (isOpen_Ioo.mem_nhds hs)
    have hVψ := TauCeti.Manifold.differentiableAt_sectionCoord_curveVelocity (γ ∘ ψ)
      hcomp_C2 isOpen_Ioo hs
    have hp := (isMetricCompatible_leviCivitaConnection (I := I2)
      (M := S)).hasDerivAt_inner_alongCurve (hγψ_at.mdifferentiableAt (by norm_num)) hVψ hVψ
    refine hp.congr_deriv ?_
    rw [← CovariantDerivative.acceleration_def,
      real_inner_comm (TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) s), two_mul]
  have hconst_one :
      (fun r ↦ ⟪TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) r,
        TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) r⟫_ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq, hunit r hr, one_pow]
  have horth : ⟪CovariantDerivative.acceleration (leviCivitaConnection I2 S) (γ ∘ ψ) s,
      TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) s⟫_ℝ = 0 := by
    have h0 : 2 * ⟪CovariantDerivative.acceleration (leviCivitaConnection I2 S) (γ ∘ ψ) s,
        TauCeti.Manifold.curveVelocity I2 (γ ∘ ψ) s⟫_ℝ = 0 := by
      rw [← hderiv_unit.deriv, hconst_one.deriv_eq, deriv_const]
    linarith
  have hvel_comp := TauCeti.Manifold.curveVelocity_comp
    (hψ_right s (Ioo_subset_Icc_self hs)).2.2
    ((hγ.contMDiffOn.contMDiffAt (hγ.isOpen.mem_nhds (hmaps hs))).mdifferentiableAt (by simp))
  rw [hacc_comp, hvel_comp, real_inner_smul_left, real_inner_smul_right] at horth
  have hinv_ne : (v (ψ s))⁻¹ ≠ 0 := inv_ne_zero (hv_pos (ψ s) hmem).ne'
  have hsq_ne : ⟪TauCeti.Manifold.curveVelocity I2 γ (ψ s),
      TauCeti.Manifold.curveVelocity I2 γ (ψ s)⟫_ℝ ≠ 0 :=
    inner_self_ne_zero.mpr (hreg (ψ s) hmem)
  have hc0 : derivWithin (derivWithin ψ (Ioo 0 L)) (Ioo 0 L) s +
      derivWithin ψ (Ioo 0 L) s ^ 2 * σ (ψ s) = 0 := by
    rcases mul_eq_zero.mp horth with hc | hprod
    · exact hc
    · rcases mul_eq_zero.mp hprod with hd | hsq
      · exact absurd hd hinv_ne
      · exact absurd hsq hsq_ne
  rw [hacc_comp, hc0, zero_smul]

end GeodesicsAndPregeodesics

/-! ### Jacobi Fields, Geodesic Variations, and Relative Jacobi Fields (§2.2) -/

section JacobiAndRelativeJacobi

variable {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S] [T2Space S]
  [IsManifold I2 ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I2 x)]
  [IsContMDiffRiemannianBundle I2 ∞ Plane (fun x : S ↦ TangentSpace I2 x)]

/-- On a surface `S`, a `C²` tangent field `J` along a unit-speed geodesic `γ` on `I` is a
Jacobi field if and only if `D_t² J + K(γ(t)) (J - ⟨J, γ'⟩ γ') = 0` on `I`. -/
theorem isJacobiFieldOn_iff_gaussianCurvature {γ : ℝ → S} {J : ∀ t : ℝ, TangentSpace I2 (γ t)}
    {I : Set ℝ} (hγ : TauCeti.Manifold.IsGeodesicCurveOn I2 γ I)
    (hunit : ∀ t ∈ I, ‖TauCeti.Manifold.curveVelocityWithin I2 γ I t‖ = 1) :
    TauCeti.Manifold.IsJacobiFieldOn I2 γ J I ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I2.tangent 2 (fun t ↦ TotalSpace.mk' Plane (γ t) (J t)) I ∧
      ∀ t ∈ I,
        CovariantDerivative.alongCurveWithin (CovariantDerivative.leviCivitaConnection I2 S)
          γ (CovariantDerivative.alongCurveWithin
            (CovariantDerivative.leviCivitaConnection I2 S) γ J I) I t +
          gaussianCurvature S (γ t) •
            (J t - ⟪J t, TauCeti.Manifold.curveVelocityWithin I2 γ I t⟫_ℝ •
              TauCeti.Manifold.curveVelocityWithin I2 γ I t) = 0 := by
  rw [TauCeti.Manifold.isJacobiFieldOn_iff]
  have hterm (t : ℝ) (ht : t ∈ I) :
      (leviCivitaConnection I2 S).curvatureTensor (γ t) (J t)
          (TauCeti.Manifold.curveVelocityWithin I2 γ I t)
          (TauCeti.Manifold.curveVelocityWithin I2 γ I t) =
        gaussianCurvature S (γ t) • (J t - ⟪J t, TauCeti.Manifold.curveVelocityWithin I2 γ I t⟫_ℝ •
          TauCeti.Manifold.curveVelocityWithin I2 γ I t) := by
    have hnorm : ⟪TauCeti.Manifold.curveVelocityWithin I2 γ I t,
        TauCeti.Manifold.curveVelocityWithin I2 γ I t⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hunit t ht, one_pow]
    rw [curvatureTensor_eq_gaussianCurvature_smul, hnorm, one_smul]
  refine ⟨fun ⟨_, hJ, heq⟩ ↦ ⟨hJ, fun t ht ↦ ?_⟩, fun ⟨hJ, heq⟩ ↦ ⟨hγ, hJ, fun t ht ↦ ?_⟩⟩
  · have ht' := heq t ht; rwa [hterm t ht] at ht'
  · rw [hterm t ht]; exact heq t ht

/-- Open-interval form of `isJacobiFieldOn_iff_gaussianCurvature` using unrestricted
`alongCurve` and `curveVelocity`. -/
theorem isJacobiFieldOn_iff_gaussianCurvature_of_isOpen {γ : ℝ → S}
    {J : ∀ t : ℝ, TangentSpace I2 (γ t)} {I : Set ℝ} (hI : IsOpen I)
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn I2 γ I)
    (hunit : ∀ t ∈ I, ‖TauCeti.Manifold.curveVelocity I2 γ t‖ = 1) :
    TauCeti.Manifold.IsJacobiFieldOn I2 γ J I ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I2.tangent 2 (fun t ↦ TotalSpace.mk' Plane (γ t) (J t)) I ∧
      ∀ t ∈ I,
        CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I2 S)
          γ (CovariantDerivative.alongCurve
            (CovariantDerivative.leviCivitaConnection I2 S) γ J) t +
          gaussianCurvature S (γ t) •
            (J t - ⟪J t, TauCeti.Manifold.curveVelocity I2 γ t⟫_ℝ •
              TauCeti.Manifold.curveVelocity I2 γ t) = 0 := by
  have hunit' : ∀ t ∈ I, ‖TauCeti.Manifold.curveVelocityWithin I2 γ I t‖ = 1 := fun t ht ↦ by
    rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hI.mem_nhds ht)]; exact hunit t ht
  rw [isJacobiFieldOn_iff_gaussianCurvature hγ hunit']
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have hinner : ∀ᶠ r in 𝓝 t, alongCurveWithin (leviCivitaConnection I2 S) γ J I r =
      alongCurve (leviCivitaConnection I2 S) γ J r :=
    Filter.eventually_of_mem (hI.mem_nhds ht) fun r hr ↦
      alongCurveWithin_of_mem_nhds _ _ _ (hI.mem_nhds hr)
  rw [alongCurveWithin_of_mem_nhds _ _ _ (hI.mem_nhds ht),
    alongCurve_congr _ _ _ hinner,
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hI.mem_nhds ht)]

/-- The variation field of a smooth variation through geodesics on an open set `I` is a Jacobi
field along the central geodesic. -/
theorem isJacobiFieldOn_of_variationField {Γ : ℝ → ℝ → S} {I : Set ℝ} (hI : IsOpen I)
    (hΓ : ∀ t ∈ I, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I2 3 (fun z : ℝ × ℝ ↦ Γ z.1 z.2) (0, t))
    (hgeod : ∀ t ∈ I, ∀ᶠ q in 𝓝 0,
      CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I2 S)
        (Γ q) t = 0) :
    TauCeti.Manifold.IsJacobiFieldOn I2 (Γ 0) (TauCeti.Manifold.variationField I2 Γ) I :=
  TauCeti.Manifold.isJacobiFieldOn_variationField hI hΓ hgeod

/-- Every Jacobi field along a maximal geodesic on a preconnected set `s` containing `0` is
realized around every compact subset `K ⊆ s` as the variation field of a smooth variation through
geodesics. -/
theorem exists_geodesicVariation_of_isJacobiFieldOn
    {p : S} {v : TangentSpace I2 p} {s K : Set ℝ}
    {J : ∀ t : ℝ, TangentSpace I2 (TauCeti.Manifold.maximalGeodesic I2 S p v t)}
    (hJ : TauCeti.Manifold.IsJacobiFieldOn I2 (TauCeti.Manifold.maximalGeodesic I2 S p v) J s)
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hsub : s ⊆ TauCeti.Manifold.geodesicInterval I2 S p v)
    (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ (Γ : ℝ → ℝ → S) (U V : Set ℝ),
      IsOpen U ∧ IsOpen V ∧ (0 : ℝ) ∈ U ∧ K ⊆ V ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I2 ∞ (fun z : ℝ × ℝ ↦ Γ z.1 z.2) (U ×ˢ V) ∧
      (∀ q ∈ U, TauCeti.Manifold.IsGeodesicCurveOn I2 (Γ q) V) ∧
      Γ 0 = TauCeti.Manifold.maximalGeodesic I2 S p v ∧
      (∀ t ∈ s, TauCeti.Manifold.variationField I2 Γ t = J t) :=
  hJ.exists_geodesicVariation_of_isCompact hs h0 hsub hK hKs

variable (S)

/-- A smooth vector field `J` on `S` is a Jacobi vector field relative to a unit-length geodesic
vector field `X` if its restriction to every integral curve `γ` of `X` on an open set is a Jacobi
field along `γ`. -/
structure IsRelativeJacobiField (X J : Π p : S, TangentSpace I2 p) : Prop where
  geodesic_vec : IsGeodesicVecField S X
  unit_norm : ∀ p : S, ‖X p‖ = 1
  smooth_field : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (J p : TangentBundle I2 S))
  along_integralCurve : ∀ (γ : ℝ → S) (I : Set ℝ), IsOpen I → IsMIntegralCurveOn γ X I →
    TauCeti.Manifold.IsJacobiFieldOn I2 γ (fun t ↦ J (γ t)) I

variable {S}

theorem isRelativeJacobiField_def_iff (X J : Π p : S, TangentSpace I2 p) :
    IsRelativeJacobiField S X J ↔
      IsGeodesicVecField S X ∧ (∀ p : S, ‖X p‖ = 1) ∧
      ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (J p : TangentBundle I2 S)) ∧
      ∀ (γ : ℝ → S) (I : Set ℝ), IsOpen I → IsMIntegralCurveOn γ X I →
        TauCeti.Manifold.IsJacobiFieldOn I2 γ (fun t ↦ J (γ t)) I :=
  ⟨fun h ↦ ⟨h.geodesic_vec, h.unit_norm, h.smooth_field, h.along_integralCurve⟩,
   fun ⟨hg, hu, hs, ha⟩ ↦ ⟨hg, hu, hs, ha⟩⟩

/-- **Characterization of relative Jacobi fields**: for a unit-length geodesic vector field `X` and
a smooth vector field `J`, `J` is a Jacobi vector field relative to `X` if and only if
`∇_X ∇_X J + K (J - ⟨J, X⟩ X) = 0` everywhere on `S`. -/
theorem isRelativeJacobiField_iff {X J : Π p : S, TangentSpace I2 p}
    (hX : IsGeodesicVecField S X) (hunit : ∀ p : S, ‖X p‖ = 1)
    (hJ : ContMDiff I2 I2.tangent ∞ (fun p : S ↦ (J p : TangentBundle I2 S))) :
    IsRelativeJacobiField S X J ↔
      ∀ p : S,
        CovariantDerivative.leviCivitaConnection I2 S
            (fun q ↦ CovariantDerivative.leviCivitaConnection I2 S J q (X q)) p (X p) +
          gaussianCurvature S p • (J p - ⟪J p, X p⟫_ℝ • X p) = 0 := by
  let cov := leviCivitaConnection I2 S
  have hXJ := CovariantDerivative.contMDiff_apply cov hX.smooth hJ
  have halong (γ : ℝ → S) (I : Set ℝ) (hI : IsOpen I) (hγ : IsMIntegralCurveOn γ X I)
      {t : ℝ} (ht : t ∈ I) :
      alongCurve cov γ (alongCurve cov γ (fun r ↦ J (γ r))) t =
        cov (fun q ↦ cov J q (X q)) (γ t) (X (γ t)) := by
    have hγ_sm := contMDiffOn_of_isMIntegralCurveOn_open hX.smooth hI hγ
    have h1 : ∀ᶠ r in 𝓝 t, alongCurve cov γ (fun u ↦ J (γ u)) r = cov J (γ r) (X (γ r)) :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun r hr ↦ by
        have hγ_at := (hγ_sm.contMDiffAt (hI.mem_nhds hr)).mdifferentiableAt (by simp)
        rw [alongCurve_pullback cov γ J (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_at)
          (hJ.mdifferentiable (by simp) (γ r)), curveVelocity_of_isMIntegralCurveOn_open hI hγ hr]
    have hγ_at := (hγ_sm.contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
    rw [alongCurve_congr cov γ _ h1,
      alongCurve_pullback cov γ (fun q ↦ cov J q (X q))
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_at) (hXJ.mdifferentiable (by simp) (γ t)),
      curveVelocity_of_isMIntegralCurveOn_open hI hγ ht]
  constructor
  · intro hrel p
    obtain ⟨γ, hγ0, hγ_at⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ)
      ((hX.smooth p).of_le (by simp) : ContMDiffAt I2 I2.tangent (1 : ℕ) _ p)
    obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ_at
    obtain ⟨I, hIs, hI_open, h0I⟩ := mem_nhds_iff.mp hs
    have hγI : IsMIntegralCurveOn γ X I := fun t ht ↦ (hγs t (hIs ht)).mono hIs
    have hunit_γ : ∀ t ∈ I, ‖TauCeti.Manifold.curveVelocity I2 γ t‖ = 1 := fun t ht ↦ by
      rw [curveVelocity_of_isMIntegralCurveOn_open hI_open hγI ht, hunit (γ t)]
    have h0 := ((isJacobiFieldOn_iff_gaussianCurvature_of_isOpen hI_open
      (hX.integralCurve_isGeodesic hI_open hγI) hunit_γ).1
      (hrel.along_integralCurve γ I hI_open hγI)).2 0 h0I
    rwa [halong γ I hI_open hγI h0I,
      curveVelocity_of_isMIntegralCurveOn_open hI_open hγI h0I, hγ0] at h0
  · intro hpde
    refine ⟨hX, hunit, hJ, fun γ I hI hγ ↦ ?_⟩
    have hγ_sm := contMDiffOn_of_isMIntegralCurveOn_open hX.smooth hI hγ
    have hunit_γ : ∀ t ∈ I, ‖TauCeti.Manifold.curveVelocity I2 γ t‖ = 1 := fun t ht ↦ by
      rw [curveVelocity_of_isMIntegralCurveOn_open hI hγ ht, hunit (γ t)]
    rw [isJacobiFieldOn_iff_gaussianCurvature_of_isOpen hI
      (hX.integralCurve_isGeodesic hI hγ) hunit_γ]
    refine ⟨(hJ.comp_contMDiffOn hγ_sm).of_le (by simp), fun t ht ↦ ?_⟩
    rw [halong γ I hI hγ ht, curveVelocity_of_isMIntegralCurveOn_open hI hγ ht]; exact hpde (γ t)

variable (S)

/-- A vector field `J` is a trivial Jacobi vector field relative to `X` if `J = c • X` for some
constant `c : ℝ`. -/
def IsTrivialRelativeJacobiField (X J : Π p : S, TangentSpace I2 p) : Prop :=
  ∃ c : ℝ, J = fun p ↦ c • X p

variable {S}

omit [T2Space S] [IsManifold I2 ∞ S] [RiemannianBundle (fun x : S ↦ TangentSpace I2 x)]
  [IsContMDiffRiemannianBundle I2 ∞ Plane (fun x : S ↦ TangentSpace I2 x)] in
theorem isTrivialRelativeJacobiField_iff (X J : Π p : S, TangentSpace I2 p) :
    IsTrivialRelativeJacobiField S X J ↔ ∃ c : ℝ, J = fun p ↦ c • X p := Iff.rfl

/-- Every constant multiple of a unit-length geodesic vector field `X` is a Jacobi vector field
relative to `X`. -/
theorem IsTrivialRelativeJacobiField.isRelativeJacobiField {X J : Π p : S, TangentSpace I2 p}
    (hX : IsGeodesicVecField S X) (hunit : ∀ p : S, ‖X p‖ = 1)
    (hJ : IsTrivialRelativeJacobiField S X J) : IsRelativeJacobiField S X J := by
  obtain ⟨c, rfl⟩ := hJ
  have hcX_sm : ContMDiff I2 I2.tangent ∞
      (fun p : S ↦ ((c • X p : TangentSpace I2 p) : TangentBundle I2 S)) :=
    contMDiff_const.smul_section hX.smooth
  rw [isRelativeJacobiField_iff hX hunit hcX_sm]; intro p
  have hcov0 : (fun q : S ↦ (leviCivitaConnection I2 S) (fun r ↦ c • X r) q (X q)) = 0 := by
    funext q
    have hs := (leviCivitaConnection I2 S).isCovariantDerivativeOnUniv.smul_const
      c (hX.smooth.mdifferentiable (by simp) q)
    have hs' := congrArg (fun L : TangentSpace I2 q →L[ℝ] TangentSpace I2 q ↦ L (X q)) hs
    simp only [smul_apply, hX.covDeriv_self_eq_zero q, smul_zero] at hs'; exact hs'
  rw [hcov0, (leviCivitaConnection I2 S).zero]; simp only [Pi.zero_apply, zero_apply, zero_add]
  have hnorm : ⟪X p, X p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hunit p, one_pow]
  rw [real_inner_smul_left, hnorm, mul_one, sub_self, smul_zero]

end JacobiAndRelativeJacobi
end Papers.arxiv_2312_04489
end
