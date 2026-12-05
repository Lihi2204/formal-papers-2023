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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2308_12684.ThreeDimCurves
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import TauCeti.Topology.VectorBundle.Orientation.Basic

/-!
# Non-Orientable 4-Manifold Counterexample to the Closed-Curve Converse of Theorem 1.3

This module constructs an explicit counterexample showing that the closed-curve converse of
Theorem 1.3 and the rotated-normal / co-oriented realization in the proof of
Theorem 1.8 of Matteo Raffaelli, *Total torsion of three-dimensional lines of
curvature* (`arXiv:2308.12684`), require orientability of the ambient Riemannian manifold when
$\dim M \ge 4$:

1. **Flat non-orientable 4-manifold $M_4$**: `NonOrientableFlatFourManifold` is the smooth mapping
   torus of the orientation-reversing reflection
   $(y, z, w) \mapsto (y, z, -w)$ on $\mathbb{R}^3$, equipped with the descended flat product
   Riemannian metric (`isLocalRiemannianIsometry_coverMap`,
   `not_orientable_nonOrientableFlatFourManifold`, `finrank_nonOrientableFlatFourModel`).
2. **Closed three-dimensional helix with total torsion $2\pi$**: `helix4` is a smooth,
   unit-speed, $2$-periodic, three-dimensional curve in $M_4$ with constant curvature
   $\sqrt{3}\pi > 0$, constant torsion $\tau \equiv \pi$, $2$-periodic torsion witness
   `helix4TorsionWitness`, and total torsion $\int_0^2 \tau(t)\,dt = 2\pi$, while the parallel
   fourth frame vector `helix4FourthAxis` reverses sign after one period
   (`helix4FourthAxis_add_two`).
3. **Obstruction and one-sided realization**: the companion module
   `Papers.arxiv_2308_12684.NonOrientableObstruction` proves
   `not_exists_orientable_hypersurface_wellPositioned_lineOfCurvature_helix4` (no orientable
   immersed hypersurface contains `helix4` as a closed well-positioned line of curvature) and
   `not_exists_orientedHypersurface_closed_helix4` (no two-sided `OrientedHypersurface` contains a
   closed lift of `helix4`), while constructing the one-sided orientable hypersurface
   `exists_orientable_hypersurface_lineOfCurvature_helix4` satisfying Theorem 1.8.

## Main declarations

* `F3`, `reflection3DLinear`, `reflection3D`, `I4`, `NonOrientableFlatFourManifold`,
  `nonOrientableCoverMap`: the flat non-orientable 4-manifold $M_4$ and its Riemannian covering map.
* `finrank_nonOrientableFlatFourModel`, `not_orientable_nonOrientableFlatFourManifold`,
  `isLocalRiemannianIsometry_coverMap`: dimension 4, non-orientability, and local isometry of the
  covering projection.
* `helix4Lift`, `helix4`, `helix4TorsionWitness`, `helix4FourthAxis`: the closed three-dimensional
  helix and its adapted frame fields in $M_4$.
* `periodic_helix4`, `isUnitSpeedCurve_helix4`, `hasNonvanishingCurvature_helix4`,
  `isThreeDimensionalCurveWith_helix4`, `isPeriodicAlong_helix4TorsionWitness`,
  `frenetCurveTorsion_helix4`, `totalTorsion_helix4`, `helix4FourthAxis_add_two`: geometric
  invariants and anti-periodicity of the fourth axis.

## Source correspondence

* `\label{mainCOR}` and `\label{mainTHM}` (`arXiv:2308.12684`, Theorems 1.3 and 1.8):
  `NonOrientableFlatFourManifold`, `helix4` (with the Theorem 1.3 obstruction and one-sided
  Theorem 1.8 realization proved in `NonOrientableObstruction.lean`).

## Formalization notes

* **Ambient orientability for closed well-positioned / co-oriented realizations in $\dim M \ge 4$
  (`arXiv:2308.12684`, Theorems 1.3 and 1.8, Section 5)**: Theorem 1.3 states the closed-curve
  converse without requiring the ambient manifold $M$ to be orientable. In dimension $4$,
  `NonOrientableFlatFourManifold` and `helix4` satisfy every stated hypothesis of Theorem 1.3 yet
  admit no orientable immersed hypersurface realizing `helix4` as a closed well-positioned line of
  curvature (and no two-sided orientable hypersurface at all), while still admitting the one-sided
  orientable hypersurface realization of Theorem 1.8 (proved in `NonOrientableObstruction.lean`).
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2308_12684

/-! ### Part 1: The flat non-orientable 4-manifold $M_4$ -/

section FlatNonOrientableFourManifold

/-- Three-dimensional Euclidean fibre $\mathbb{R}^3$. -/
abbrev F3 := EuclideanSpace ℝ (Fin 3)

/-- The model with corners $\mathcal{I}(\mathbb{R}) \times \mathcal{I}(\mathbb{R}, \mathbb{R}^3)$
for the flat non-orientable 4-manifold $M_4$. -/
abbrev I4 : ModelWithCorners ℝ (ℝ × F3) (ModelProd ℝ F3) :=
  𝓘(ℝ).prod 𝓘(ℝ, F3)

/-- Linear reflection $(y, z, w) \mapsto (y, z, -w)$ on $\mathbb{R}^3$. -/
private def reflection3DLinearEquiv : F3 ≃ₗ[ℝ] F3 where
  toFun v := WithLp.toLp 2 fun i : Fin 3 ↦ if i = 2 then -(v.ofLp i) else v.ofLp i
  invFun v := WithLp.toLp 2 fun i : Fin 3 ↦ if i = 2 then -(v.ofLp i) else v.ofLp i
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- The orthogonal reflection $(y, z, w) \mapsto (y, z, -w)$ as a linear isometry equivalence of
$\mathbb{R}^3$. -/
def reflection3DLinear : F3 ≃ₗᵢ[ℝ] F3 :=
  reflection3DLinearEquiv.isometryOfInner fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, reflection3DLinearEquiv]

theorem reflection3DLinear_apply (v : F3) (i : Fin 3) :
    (reflection3DLinear v).ofLp i = if i = 2 then -(v.ofLp i) else v.ofLp i := by
  rfl

theorem reflection3DLinear_symm : reflection3DLinear.symm = reflection3DLinear := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [reflection3DLinear_apply]

theorem det_reflection3DLinear : LinearMap.det (reflection3DLinear : F3 →ₗ[ℝ] F3) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (reflection3DLinear : F3 →ₗ[ℝ] F3) =
      Matrix.diagonal ![(1 : ℝ), 1, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, EuclideanSpace.basisFun_apply, reflection3DLinear_apply]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

/-- The smooth involution $(y, z, w) \mapsto (y, z, -w)$ on $\mathbb{R}^3$. -/
def reflection3D : F3 ≃ₘ⟮𝓘(ℝ, F3), 𝓘(ℝ, F3)⟯ F3 :=
  reflection3DLinear.toContinuousLinearEquiv.toDiffeomorph

theorem reflection3D_apply (v : F3) : reflection3D v = reflection3DLinear v := by
  rfl

private lemma reflection3D_mul_self : reflection3D * reflection3D = 1 := by
  apply Diffeomorph.ext
  intro v
  ext i
  change (reflection3D (reflection3D v)).ofLp i = v.ofLp i
  simp only [reflection3D_apply]
  fin_cases i <;> simp [reflection3DLinear_apply]

private lemma reflection3D_zpow_eq_one_or (m : ℤ) :
    reflection3D ^ m = 1 ∨ reflection3D ^ m = reflection3D := by
  have hsq : reflection3D ^ (2 : ℤ) = 1 := by
    rw [zpow_two, reflection3D_mul_self]
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have h2k : k + k = 2 * k := by ring
    rw [h2k, zpow_mul, hsq, one_zpow]
  · right
    rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]

private def prodMetric4 :
    Bundle.ContMDiffRiemannianMetric I4 ∞ (ℝ × F3) (fun p : ℝ × F3 ↦ TangentSpace I4 p) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

private lemma prodMetric4_inner (p : ℝ × F3) (v w : TangentSpace I4 p) :
    prodMetric4.inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [prodMetric4, Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  exact inner_tangentSpace_prod p v w

private def coverMetric4 :
    Bundle.ContMDiffRiemannianMetric I4 ∞ (ℝ × F3)
      (fun z : SmoothMappingTorus.Cover reflection3D ↦ TangentSpace I4 z) :=
  prodMetric4.pullback (SmoothMappingTorus.Cover.ofProd reflection3D).symm
    (SmoothMappingTorus.Cover.contMDiff_ofProd_symm reflection3D (∞ + 1))
    (fun z ↦ by
      obtain ⟨e, he⟩ :=
        (SmoothMappingTorus.Cover.ofProdDiffeomorph reflection3D ∞).symm.isInvertible_mfderiv
          (by simp) (x := z)
      rw [← SmoothMappingTorus.Cover.coe_ofProdDiffeomorph_symm reflection3D ∞, ← he]
      exact e.injective)

private lemma mdifferentiableAt_add_const_real (c x : ℝ) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s + c) x :=
  ((hasDerivAt_id x).add_const c).differentiableAt.mdifferentiableAt

private lemma coverMetric4_invariant (k : Multiplicative ℤ)
    (z : SmoothMappingTorus.Cover reflection3D) (v w : TangentSpace I4 z) :
    coverMetric4.inner (k • z) (mfderiv I4 I4 (k • ·) z v) (mfderiv I4 I4 (k • ·) z w) =
      coverMetric4.inner z v w := by
  let ψ := SmoothMappingTorus.Cover.ofProd reflection3D
  let g₂ : F3 ≃ₘ⟮𝓘(ℝ, F3), 𝓘(ℝ, F3)⟯ F3 := reflection3D ^ (-k.toAdd)
  let f : ℝ × F3 → ℝ × F3 :=
    Prod.map (fun s : ℝ ↦ s + (k.toAdd : ℝ)) g₂
  have hcomp : ψ.symm ∘ (k • ·) = f ∘ ψ.symm := funext fun y ↦ by
    exact SmoothMappingTorus.Cover.ofProd_symm_smul reflection3D k y
  have hψ_diff : MDifferentiableAt I4 I4 ψ.symm (k • z) :=
    (SmoothMappingTorus.Cover.contMDiff_ofProd_symm reflection3D ∞).mdifferentiableAt (by simp)
  have hψz_diff : MDifferentiableAt I4 I4 ψ.symm z :=
    (SmoothMappingTorus.Cover.contMDiff_ofProd_symm reflection3D ∞).mdifferentiableAt (by simp)
  have hsmul_diff : MDifferentiableAt I4 I4 (k • ·) z :=
    (contMDiff_const_smul (I := I4) (n := ∞) k).mdifferentiableAt (by simp)
  have hf_diff : MDifferentiableAt I4 I4 f (ψ.symm z) :=
    (mdifferentiableAt_add_const_real (k.toAdd : ℝ) (ψ.symm z).1).prodMap
      (g₂.contMDiff.mdifferentiableAt (by simp))
  have hstep (u : TangentSpace I4 z) :
      mfderiv I4 I4 ψ.symm (k • z) (mfderiv I4 I4 (k • ·) z u) =
        mfderiv I4 I4 f (ψ.symm z) (mfderiv I4 I4 ψ.symm z u) := by
    have h1 := mfderiv_comp_apply z hψ_diff hsmul_diff u
    have h2 := mfderiv_comp_apply z hf_diff hψz_diff u
    rw [← h1, hcomp, h2]
  rw [coverMetric4, Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.pullback_inner, hstep v, hstep w]
  set p := ψ.symm z
  set u₁ := mfderiv I4 I4 ψ.symm z v
  set u₂ := mfderiv I4 I4 ψ.symm z w
  have hpt : (SmoothMappingTorus.Cover.ofProd reflection3D).symm (k • z) = f p :=
    congrFun hcomp z
  have hf_iso (a b : TangentSpace I4 p) :
      prodMetric4.inner (f p) (mfderiv I4 I4 f p a) (mfderiv I4 I4 f p b) =
        prodMetric4.inner p a b := by
    have h1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s + (k.toAdd : ℝ)) p.1 :=
      mdifferentiableAt_add_const_real (k.toAdd : ℝ) p.1
    have h2 : MDifferentiableAt 𝓘(ℝ, F3) 𝓘(ℝ, F3) g₂ p.2 :=
      g₂.contMDiff.mdifferentiableAt (by simp)
    have hmf (u : TangentSpace I4 p) :
        tangentSpaceProdEquiv (f p) (mfderiv I4 I4 f p u) =
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s + (k.toAdd : ℝ)) p.1 (tangentSpaceProdEquiv p u).1,
           mfderiv 𝓘(ℝ, F3) 𝓘(ℝ, F3) g₂ p.2 (tangentSpaceProdEquiv p u).2) := by
      have hprod := mfderiv_prodMap_apply h1 h2 (tangentSpaceProdEquiv p u)
      rw [ContinuousLinearEquiv.symm_apply_apply] at hprod
      change tangentSpaceProdEquiv (p.1 + (k.toAdd : ℝ), g₂ p.2) (mfderiv I4 I4 f p u) = _
      rw [hprod, ContinuousLinearEquiv.apply_symm_apply]
    have hmf1 (r : TangentSpace 𝓘(ℝ) p.1) :
        NormedSpace.fromTangentSpace (p.1 + (k.toAdd : ℝ))
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s + (k.toAdd : ℝ)) p.1 r) =
          NormedSpace.fromTangentSpace p.1 r := by
      rw [mfderiv_eq_fderiv]
      have hd : HasFDerivAt (fun s : ℝ ↦ s + (k.toAdd : ℝ))
          (ContinuousLinearMap.id ℝ ℝ) p.1 :=
        (hasFDerivAt_id p.1).add_const (k.toAdd : ℝ)
      simp [hd.fderiv]
    have hmf2_inner (x y : TangentSpace 𝓘(ℝ, F3) p.2) :
        inner ℝ (mfderiv 𝓘(ℝ, F3) 𝓘(ℝ, F3) g₂ p.2 x)
          (mfderiv 𝓘(ℝ, F3) 𝓘(ℝ, F3) g₂ p.2 y) = inner ℝ x y := by
      dsimp only [g₂]
      rcases reflection3D_zpow_eq_one_or (-k.toAdd) with hpow | hpow
      · rw [hpow]
        have hcoe : (⇑(1 : F3 ≃ₘ⟮𝓘(ℝ, F3), 𝓘(ℝ, F3)⟯ F3) : F3 → F3) = id := rfl
        rw [hcoe, mfderiv_id]
        rfl
      · rw [hpow]
        have hcoe : (⇑reflection3D : F3 → F3) =
            ⇑reflection3DLinear.toContinuousLinearEquiv.toContinuousLinearMap :=
          funext reflection3D_apply
        rw [hcoe, mfderiv_eq_fderiv,
          reflection3DLinear.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv]
        exact reflection3DLinear.inner_map_map
          (NormedSpace.fromTangentSpace p.2 x) (NormedSpace.fromTangentSpace p.2 y)
    rw [prodMetric4_inner, prodMetric4_inner, hmf a, hmf b]
    dsimp only
    have h1_inner :
        inner ℝ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s + (k.toAdd : ℝ)) p.1
            (tangentSpaceProdEquiv p a).1)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s + (k.toAdd : ℝ)) p.1
            (tangentSpaceProdEquiv p b).1) =
          inner ℝ (tangentSpaceProdEquiv p a).1 (tangentSpaceProdEquiv p b).1 := by
      have ha := hmf1 (tangentSpaceProdEquiv p a).1
      have hb := hmf1 (tangentSpaceProdEquiv p b).1
      simp only [NormedSpace.fromTangentSpace_apply] at ha hb
      change inner ℝ _ _ = _
      rw [ha, hb]
      rfl
    rw [h1_inner, hmf2_inner]
  have hcongr : ∀ {q₁ q₂ : ℝ × F3} (_ : q₁ = q₂)
      (v₁ : TangentSpace I4 q₁) (w₁ : TangentSpace I4 q₁)
      (v₂ : TangentSpace I4 q₂) (w₂ : TangentSpace I4 q₂),
      v₁ ≍ v₂ → w₁ ≍ w₂ → prodMetric4.inner q₁ v₁ w₁ = prodMetric4.inner q₂ v₂ w₂ := by
    rintro q _ rfl v₁ w₁ _ _ rfl rfl
    rfl
  exact (hcongr hpt _ _ _ _ HEq.rfl HEq.rfl).trans (hf_iso u₁ u₂)

/-- The descended flat Riemannian metric on `NonOrientableFlatFourManifold`. -/
def nonOrientableFlatFourMetric :
    Bundle.ContMDiffRiemannianMetric I4 ∞ (ℝ × F3)
      (fun x : SmoothMappingTorus reflection3D ↦ TangentSpace I4 x) :=
  coverMetric4.quotient coverMetric4_invariant

/-- The flat non-orientable 4-manifold $M_4 = (\mathbb{R} \times \mathbb{R}^3)/\sim$ obtained as
the smooth mapping torus of the reflection $(y, z, w) \mapsto (y, z, -w)$. -/
@[expose] def NonOrientableFlatFourManifold : Type :=
  SmoothMappingTorus reflection3D

instance instTopologicalSpaceNonOrientableFlatFourManifold :
    TopologicalSpace NonOrientableFlatFourManifold :=
  inferInstanceAs (TopologicalSpace (SmoothMappingTorus reflection3D))

instance instT2SpaceNonOrientableFlatFourManifold :
    T2Space NonOrientableFlatFourManifold :=
  inferInstanceAs (T2Space (SmoothMappingTorus reflection3D))

instance instChartedSpaceNonOrientableFlatFourManifold :
    ChartedSpace (ModelProd ℝ F3) NonOrientableFlatFourManifold :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ F3) (SmoothMappingTorus reflection3D))

instance instIsManifoldNonOrientableFlatFourManifold :
    IsManifold I4 ∞ NonOrientableFlatFourManifold :=
  inferInstanceAs (IsManifold I4 ∞ (SmoothMappingTorus reflection3D))

instance instRiemannianBundleNonOrientableFlatFourManifold :
    RiemannianBundle (fun x : NonOrientableFlatFourManifold ↦ TangentSpace I4 x) :=
  ⟨nonOrientableFlatFourMetric.toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundleNonOrientableFlatFourManifold :
    IsContMDiffRiemannianBundle I4 ∞ (ℝ × F3)
      (fun x : NonOrientableFlatFourManifold ↦ TangentSpace I4 x) :=
  ⟨nonOrientableFlatFourMetric.inner, nonOrientableFlatFourMetric.contMDiff, fun _ _ _ ↦ rfl⟩

/-- The Riemannian covering projection $\pi : \mathbb{R} \times \mathbb{R}^3 \to M_4$. -/
def nonOrientableCoverMap : ℝ × F3 → NonOrientableFlatFourManifold :=
  Function.uncurry (SmoothMappingTorus.mk reflection3D)

theorem finrank_nonOrientableFlatFourModel : Module.finrank ℝ (ℝ × F3) = 4 := by
  simp [F3, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace]

/-- The flat mapping torus $M_4$ is non-orientable because its monodromy reflection has
determinant $-1 < 0$. -/
theorem not_orientable_nonOrientableFlatFourManifold :
    ¬ Orientable I4 NonOrientableFlatFourManifold := by
  let oF3 : TauCeti.Manifold.Orientation 𝓘(ℝ, F3) F3 (Fin 3) :=
    TauCeti.Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
      (by simp [F3])
  have hrev : TauCeti.Manifold.Orientation.IsOrientationReversingAt oF3 oF3 reflection3D (0 : F3) :=
    TauCeti.Manifold.Orientation.isOrientationReversingAt_of_det_neg oF3
      reflection3DLinear.toContinuousLinearEquiv
      (by simp [det_reflection3DLinear]) 0
  exact SmoothMappingTorus.not_orientable_of_isOrientationReversingAt reflection3D oF3 hrev

/-- The covering projection $\pi : \mathbb{R} \times \mathbb{R}^3 \to M_4$ is a local Riemannian
isometry from the flat product metric on $\mathbb{R} \times \mathbb{R}^3$ to $M_4$. -/
theorem isLocalRiemannianIsometry_coverMap :
    IsLocalRiemannianIsometry I4 I4 nonOrientableCoverMap where
  contMDiff := SmoothMappingTorus.contMDiff_uncurry_mk reflection3D
  isInvertible_mfderiv p :=
    (SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk reflection3D).isInvertible_mfderiv (by simp) p
  inner_mfderiv p v w := by
    let ψ := SmoothMappingTorus.Cover.ofProd reflection3D
    let q : SmoothMappingTorus.Cover reflection3D → SmoothMappingTorus reflection3D :=
      Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (SmoothMappingTorus.Cover reflection3D))
    have hcomp : nonOrientableCoverMap = q ∘ ψ := funext fun ⟨s, x⟩ ↦
      SmoothMappingTorus.mk_def reflection3D s x
    have hq_diff : MDifferentiableAt I4 I4 q (ψ p) :=
      (TauCeti.isLocalDiffeomorph_quotientMk (I := I4) (n := ∞)
        (G := Multiplicative ℤ) (M := SmoothMappingTorus.Cover reflection3D)
        (ψ p)).contMDiffAt.mdifferentiableAt (by simp)
    have hψ_diff : MDifferentiableAt I4 I4 ψ p :=
      (SmoothMappingTorus.Cover.contMDiff_ofProd reflection3D ∞).mdifferentiableAt (by simp)
    have hψs_diff : MDifferentiableAt I4 I4 ψ.symm (ψ p) :=
      (SmoothMappingTorus.Cover.contMDiff_ofProd_symm reflection3D ∞).mdifferentiableAt (by simp)
    have hstep (u : TangentSpace I4 p) :
        mfderiv I4 I4 nonOrientableCoverMap p u = mfderiv I4 I4 q (ψ p) (mfderiv I4 I4 ψ p u) := by
      rw [hcomp]
      exact mfderiv_comp_apply p hq_diff hψ_diff u
    have hinv (u : TangentSpace I4 p) :
        mfderiv I4 I4 ψ.symm (ψ p) (mfderiv I4 I4 ψ p u) = u := by
      have h1 := mfderiv_comp_apply p hψs_diff hψ_diff u
      have hid : ψ.symm ∘ ψ = id := funext ψ.symm_apply_apply
      rw [← h1, hid, mfderiv_id]
      rfl
    have hR : ⟪v, w⟫_ℝ = prodMetric4.inner p v w :=
      (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner p v w).symm
    have hL : ⟪mfderiv I4 I4 nonOrientableCoverMap p v,
        mfderiv I4 I4 nonOrientableCoverMap p w⟫_ℝ =
        nonOrientableFlatFourMetric.inner (nonOrientableCoverMap p)
          (mfderiv I4 I4 nonOrientableCoverMap p v)
          (mfderiv I4 I4 nonOrientableCoverMap p w) := rfl
    rw [hL, hR, hstep v, hstep w]
    have hpt : nonOrientableCoverMap p = q (ψ p) := congrFun hcomp p
    rw [hpt, nonOrientableFlatFourMetric, Bundle.ContMDiffRiemannianMetric.quotient_inner_mfderiv,
      coverMetric4, Bundle.ContMDiffRiemannianMetric.pullback_inner]
    have hcongr : ∀ {q₁ q₂ : ℝ × F3} (_ : q₁ = q₂)
        (v₁ : TangentSpace I4 q₁) (w₁ : TangentSpace I4 q₁)
        (v₂ : TangentSpace I4 q₂) (w₂ : TangentSpace I4 q₂),
        v₁ ≍ v₂ → w₁ ≍ w₂ → prodMetric4.inner q₁ v₁ w₁ = prodMetric4.inner q₂ v₂ w₂ := by
      rintro q _ rfl v₁ w₁ _ _ rfl rfl
      rfl
    exact hcongr (ψ.symm_apply_apply p) _ _ v w (heq_of_eq (hinv v)) (heq_of_eq (hinv w))

end FlatNonOrientableFourManifold

/-! ### Part 2: Closed three-dimensional helix $\gamma$ in $M_4$ with $\int_0^2 \tau = 2\pi$ -/

section HelixInFlatFourManifold

/-- Lifted helix $\tilde{\gamma} : \mathbb{R} \to \mathbb{R} \times \mathbb{R}^3$ lying in the
fixed hyperplane $\{w = 0\}$ of `reflection3D`. -/
def helix4Lift (t : ℝ) : ℝ × F3 :=
  (t / 2, WithLp.toLp 2 ![Real.sqrt 3 / (4 * Real.pi) * Real.cos (2 * Real.pi * t),
    Real.sqrt 3 / (4 * Real.pi) * Real.sin (2 * Real.pi * t), 0])

/-- The closed helix $\gamma = \pi \circ \tilde{\gamma} : \mathbb{R} \to M_4$. -/
def helix4 (t : ℝ) : NonOrientableFlatFourManifold :=
  nonOrientableCoverMap (helix4Lift t)

private def helix4VelLift (t : ℝ) : ℝ × F3 :=
  (1 / 2, WithLp.toLp 2 ![-(Real.sqrt 3 / 2) * Real.sin (2 * Real.pi * t),
    Real.sqrt 3 / 2 * Real.cos (2 * Real.pi * t), 0])

private def helix4NormalLift (t : ℝ) : ℝ × F3 :=
  (0, WithLp.toLp 2 ![-Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t), 0])

private def helix4BinormalLift (t : ℝ) : ℝ × F3 :=
  (-(Real.sqrt 3 / 2), WithLp.toLp 2 ![-(1 / 2) * Real.sin (2 * Real.pi * t),
    1 / 2 * Real.cos (2 * Real.pi * t), 0])

private def helix4FourthLift : ℝ × F3 :=
  (0, WithLp.toLp 2 ![0, 0, 1])

private def mkTangent4Equiv (p : ℝ × F3) : (ℝ × F3) ≃L[ℝ] TangentSpace I4 p :=
  ((NormedSpace.fromTangentSpace p.1).symm.prodCongr
    (NormedSpace.fromTangentSpace p.2).symm).trans (tangentSpaceProdEquiv p).symm

private lemma mkTangent4Equiv_apply_eq (p v : ℝ × F3) :
    (mkTangent4Equiv p v : ℝ × F3) = v := by
  simp only [mkTangent4Equiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply,
    tangentSpaceProdEquiv_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  exact Prod.mk.eta

private lemma inner_mkTangent4Equiv (p u v : ℝ × F3) :
    inner ℝ (mkTangent4Equiv p u) (mkTangent4Equiv p v) = u.1 * v.1 + inner ℝ u.2 v.2 := by
  rw [inner_tangentSpace_prod]
  simp only [mkTangent4Equiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.prodCongr_apply]
  change inner ℝ u.1 v.1 + inner ℝ u.2 v.2 = _
  rw [mul_comm u.1 v.1]
  rfl

private def pushHelixLift (v : ℝ → ℝ × F3) (t : ℝ) : TangentSpace I4 (helix4 t) :=
  mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
    (mkTangent4Equiv (helix4Lift t) (v t))

/-- The $2$-periodic torsion witness $W(P)$ along `helix4`. -/
def helix4TorsionWitness (t : ℝ) : TangentSpace I4 (helix4 t) :=
  pushHelixLift helix4BinormalLift t

/-- The parallel unit fourth frame vector along `helix4`, which reverses sign after period $2$. -/
def helix4FourthAxis (t : ℝ) : TangentSpace I4 (helix4 t) :=
  pushHelixLift (fun _ ↦ helix4FourthLift) t

private abbrev E4Prod := WithLp 2 (ℝ × F3)

private def ofLp4Equiv : E4Prod ≃L[ℝ] (ℝ × F3) :=
  (WithLp.linearEquiv 2 ℝ (ℝ × F3)).toContinuousLinearEquiv

private lemma mfderiv_ofLp4Equiv (x : E4Prod) :
    mfderiv 𝓘(ℝ, E4Prod) I4 ofLp4Equiv x =
      ((NormedSpace.fromTangentSpace x).trans
        (ofLp4Equiv.trans (mkTangent4Equiv (ofLp4Equiv x)))).toContinuousLinearMap := by
  let f₁ : E4Prod →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ F3).comp ofLp4Equiv.toContinuousLinearMap
  let f₂ : E4Prod →L[ℝ] F3 := (ContinuousLinearMap.snd ℝ ℝ F3).comp ofLp4Equiv.toContinuousLinearMap
  have h1 : MDifferentiableAt 𝓘(ℝ, E4Prod) 𝓘(ℝ) f₁ x :=
    (f₁.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E4Prod) 𝓘(ℝ, F3) f₂ x :=
    (f₂.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have heq : (⇑ofLp4Equiv : E4Prod → ℝ × F3) = fun z ↦ (f₁ z, f₂ z) := rfl
  ext v
  have hprod := congrArg (fun L ↦ L v) (mfderiv_prodMk h1 h2)
  rw [heq]
  have h1v : mfderiv 𝓘(ℝ, E4Prod) 𝓘(ℝ) f₁ x v =
      (NormedSpace.fromTangentSpace (f₁ x)).symm (f₁ (NormedSpace.fromTangentSpace x v)) := by
    rw [mfderiv_eq_fderiv, f₁.hasFDerivAt.fderiv]
    rfl
  have h2v : mfderiv 𝓘(ℝ, E4Prod) 𝓘(ℝ, F3) f₂ x v =
      (NormedSpace.fromTangentSpace (f₂ x)).symm (f₂ (NormedSpace.fromTangentSpace x v)) := by
    rw [mfderiv_eq_fderiv, f₂.hasFDerivAt.fderiv]
    rfl
  change (mfderiv 𝓘(ℝ, E4Prod) I4 (fun z ↦ (f₁ z, f₂ z)) x v : ℝ × F3) = _
  rw [hprod]
  change (mfderiv 𝓘(ℝ, E4Prod) 𝓘(ℝ) f₁ x v, mfderiv 𝓘(ℝ, E4Prod) 𝓘(ℝ, F3) f₂ x v) = _
  rw [h1v, h2v]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    mkTangent4Equiv_apply_eq, NormedSpace.fromTangentSpace_symm_apply]
  rfl

private lemma isLocalRiemannianIsometry_ofLp4 :
    IsLocalRiemannianIsometry 𝓘(ℝ, E4Prod) I4 ofLp4Equiv where
  contMDiff := by
    have h1 : ContMDiff 𝓘(ℝ, E4Prod) 𝓘(ℝ) ∞ (fun z : E4Prod ↦ (ofLp4Equiv z).1) :=
      ((ContinuousLinearMap.fst ℝ ℝ F3).comp ofLp4Equiv.toContinuousLinearMap).contDiff.contMDiff
    have h2 : ContMDiff 𝓘(ℝ, E4Prod) 𝓘(ℝ, F3) ∞ (fun z : E4Prod ↦ (ofLp4Equiv z).2) :=
      ((ContinuousLinearMap.snd ℝ ℝ F3).comp ofLp4Equiv.toContinuousLinearMap).contDiff.contMDiff
    exact h1.prodMk h2
  isInvertible_mfderiv x := by
    rw [mfderiv_ofLp4Equiv x]
    exact ⟨_, rfl⟩
  inner_mfderiv x v w := by
    rw [mfderiv_ofLp4Equiv x]
    set v' : E4Prod := NormedSpace.fromTangentSpace x v
    set w' : E4Prod := NormedSpace.fromTangentSpace x w
    change inner ℝ (mkTangent4Equiv (ofLp4Equiv x) (ofLp4Equiv v'))
        (mkTangent4Equiv (ofLp4Equiv x) (ofLp4Equiv w')) = inner ℝ v' w'
    rw [inner_mkTangent4Equiv, WithLp.prod_inner_apply]
    change v'.ofLp.1 * w'.ofLp.1 + inner ℝ v'.ofLp.2 w'.ofLp.2 =
      w'.ofLp.1 * v'.ofLp.1 + inner ℝ v'.ofLp.2 w'.ofLp.2
    ring

private lemma isLocalRiemannianIsometry_coverMap_comp_ofLp4 :
    IsLocalRiemannianIsometry 𝓘(ℝ, E4Prod) I4 (nonOrientableCoverMap ∘ ofLp4Equiv) :=
  isLocalRiemannianIsometry_coverMap.comp isLocalRiemannianIsometry_ofLp4

private lemma contDiff_mkProd3 {a b c d : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ((a t, WithLp.toLp 2 ![b t, c t, d t]) : ℝ × F3)) := by
  refine ha.prodMk ?_
  have hpi : ContDiff ℝ ∞ (fun t : ℝ ↦ ![b t, c t, d t]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hb
    · exact hc
    · exact hd
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp hpi

private lemma hasDerivAt_mkProd3 {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s : ℝ ↦ ((a s, WithLp.toLp 2 ![b s, c s, d s]) : ℝ × F3))
      (a', WithLp.toLp 2 ![b', c', d']) t := by
  let e0 : F3 := EuclideanSpace.single 0 1
  let e1 : F3 := EuclideanSpace.single 1 1
  let e2 : F3 := EuclideanSpace.single 2 1
  have hvec (x y z : ℝ) : (WithLp.toLp 2 ![x, y, z] : F3) = x • e0 + y • e1 + z • e2 := by
    ext i
    fin_cases i <;> simp [e0, e1, e2, EuclideanSpace.single]
  have h2 : HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![b s, c s, d s] : F3))
      (WithLp.toLp 2 ![b', c', d']) t := by
    have hfun : (fun s : ℝ ↦ (WithLp.toLp 2 ![b s, c s, d s] : F3)) =
        fun s ↦ b s • e0 + c s • e1 + d s • e2 := funext fun s ↦ hvec (b s) (c s) (d s)
    rw [hfun, hvec b' c' d']
    exact ((hb.smul_const e0).add (hc.smul_const e1)).add (hd.smul_const e2)
  exact ha.prodMk h2

private lemma inner_prod3 (p : ℝ × F3) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    inner ℝ (mkTangent4Equiv p (a₁, WithLp.toLp 2 ![b₁, c₁, d₁]))
      (mkTangent4Equiv p (a₂, WithLp.toLp 2 ![b₂, c₂, d₂])) =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + d₁ * d₂ := by
  rw [inner_mkTangent4Equiv, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private lemma contDiff_helix4Lift : ContDiff ℝ ∞ helix4Lift :=
  contDiff_mkProd3 (contDiff_id.div_const 2)
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    contDiff_const

private lemma contMDiff_helix4Lift : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ helix4Lift :=
  (contDiff_fst.comp contDiff_helix4Lift).contMDiff.prodMk
    (contDiff_snd.comp contDiff_helix4Lift).contMDiff

private lemma contMDiff_helix4 : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ helix4 :=
  isLocalRiemannianIsometry_coverMap.contMDiff.comp contMDiff_helix4Lift

private lemma isSmoothSectionAlong_pushHelixLift {v : ℝ → ℝ × F3} (hv : ContDiff ℝ ∞ v) :
    IsSmoothSectionAlong I4 helix4 (pushHelixLift v) := by
  rw [isSmoothSectionAlong_def]
  let γE : ℝ → E4Prod := fun s ↦ WithLp.toLp 2 (helix4Lift s)
  let vE : ℝ → E4Prod := fun s ↦ WithLp.toLp 2 (v s)
  have hγE : ContDiff ℝ ∞ γE := ofLp4Equiv.symm.contDiff.comp contDiff_helix4Lift
  have hvE : ContDiff ℝ ∞ vE := ofLp4Equiv.symm.contDiff.comp hv
  have hlift : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E4Prod).tangent ∞
      (fun t ↦ TotalSpace.mk' E4Prod (γE t)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (γE t)).symm (vE t))) := by
    intro t₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨hγE.contMDiff.contMDiffAt, ?_⟩
    simpa only [trivializationAt_model_space_apply, NormedSpace.fromTangentSpace_symm_apply] using
      hvE.contMDiff.contMDiffAt
  have hcomp := (isLocalRiemannianIsometry_coverMap_comp_ofLp4.contMDiff.contMDiff_tangentMap
    (by simp)).comp hlift
  have heq : (tangentMap 𝓘(ℝ, E4Prod) I4 (nonOrientableCoverMap ∘ ofLp4Equiv) ∘
      fun t ↦ TotalSpace.mk' E4Prod (γE t)
        ((NormedSpace.fromTangentSpace (γE t)).symm (vE t))) =
      fun t ↦ TotalSpace.mk' (ℝ × F3) (helix4 t) (pushHelixLift v t) := by
    funext t
    have h1 := mfderiv_comp_apply (γE t)
      (isLocalRiemannianIsometry_coverMap.mdifferentiableAt (helix4Lift t))
      (isLocalRiemannianIsometry_ofLp4.mdifferentiableAt (γE t))
      ((NormedSpace.fromTangentSpace (γE t)).symm (vE t))
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv 𝓘(ℝ, E4Prod) I4 (nonOrientableCoverMap ∘ ofLp4Equiv) (γE t)
        ((NormedSpace.fromTangentSpace (γE t)).symm (vE t)) = pushHelixLift v t
    rw [h1, mfderiv_ofLp4Equiv (γE t)]
    rfl
  rw [← heq]
  exact hcomp

private lemma inner_pushHelixLift (u v : ℝ → ℝ × F3) (t : ℝ) :
    ⟪pushHelixLift u t, pushHelixLift v t⟫_ℝ =
      inner ℝ (mkTangent4Equiv (helix4Lift t) (u t))
        (mkTangent4Equiv (helix4Lift t) (v t)) :=
  isLocalRiemannianIsometry_coverMap.inner_mfderiv (helix4Lift t) _ _

private lemma norm_pushHelixLift (u : ℝ → ℝ × F3) (t : ℝ) :
    ‖pushHelixLift u t‖ = Real.sqrt (⟪pushHelixLift u t, pushHelixLift u t⟫_ℝ) := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma pushHelixLift_add (u v : ℝ → ℝ × F3) (t : ℝ) :
    pushHelixLift (fun s ↦ u s + v s) t = pushHelixLift u t + pushHelixLift v t := by
  change mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
      (mkTangent4Equiv (helix4Lift t) (u t + v t)) = _
  rw [map_add, map_add]
  rfl

private lemma pushHelixLift_smul (c : ℝ → ℝ) (v : ℝ → ℝ × F3) (t : ℝ) :
    pushHelixLift (fun s ↦ c s • v s) t = c t • pushHelixLift v t := by
  change mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
      (mkTangent4Equiv (helix4Lift t) (c t • v t)) = _
  rw [map_smul, map_smul]
  rfl

private lemma pushHelixLift_zero (t : ℝ) :
    pushHelixLift (fun _ ↦ (0 : ℝ × F3)) t = 0 := by
  change mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
      (mkTangent4Equiv (helix4Lift t) 0) = 0
  rw [map_zero, map_zero]

private lemma alongCurve_pushHelixLift {v v' : ℝ → ℝ × F3}
    (hv : ∀ s, HasDerivAt v (v' s) s) (t : ℝ) :
    alongCurve (leviCivitaConnection I4 NonOrientableFlatFourManifold)
      helix4 (pushHelixLift v) t = pushHelixLift v' t := by
  let γE : ℝ → E4Prod := fun s ↦ WithLp.toLp 2 (helix4Lift s)
  let VE : ∀ s : ℝ, TangentSpace 𝓘(ℝ, E4Prod) (γE s) :=
    fun s ↦ (NormedSpace.fromTangentSpace (γE s)).symm (WithLp.toLp 2 (v s))
  have hγE_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E4Prod) γE t :=
    (ofLp4Equiv.symm.contDiff.comp contDiff_helix4Lift).contMDiff.mdifferentiableAt (by simp)
  have hVE_deriv : HasDerivAt (fun s ↦ (WithLp.toLp 2 (v s) : E4Prod))
      (WithLp.toLp 2 (v' t)) t :=
    ofLp4Equiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hv t)
  have hVE_coord :
      sectionCoord ℝ (F := E4Prod) γE VE (γE t) = fun s ↦ WithLp.toLp 2 (v s) := by
    funext s
    rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
    exact NormedSpace.fromTangentSpace_symm_apply (γE s) (WithLp.toLp 2 (v s))
  have hVE_diff : DifferentiableAt ℝ (sectionCoord ℝ (F := E4Prod) γE VE (γE t)) t := by
    rw [hVE_coord]
    exact hVE_deriv.differentiableAt
  have hflat : alongCurve (leviCivitaConnection 𝓘(ℝ, E4Prod) E4Prod) γE VE t =
      (NormedSpace.fromTangentSpace (γE t)).symm (WithLp.toLp 2 (v' t)) := by
    rw [alongCurve_apply, alongCurveInChartWithin_apply,
      TauCeti.Manifold.christoffelMap_leviCivita_model_space]
    simp only [zero_apply, add_zero, derivWithin_univ, hVE_coord, hVE_deriv.deriv]
    rw [TangentBundle.symmL_model_space]
    exact (NormedSpace.fromTangentSpace_symm_apply (γE t) (WithLp.toLp 2 (v' t))).symm
  have hpush (s : ℝ) (w : ℝ × F3) :
      mfderiv 𝓘(ℝ, E4Prod) I4 (nonOrientableCoverMap ∘ ofLp4Equiv) (γE s)
        ((NormedSpace.fromTangentSpace (γE s)).symm (WithLp.toLp 2 w)) =
        mfderiv I4 I4 nonOrientableCoverMap (helix4Lift s)
          (mkTangent4Equiv (helix4Lift s) w) := by
    have h1 := mfderiv_comp_apply (γE s)
      (isLocalRiemannianIsometry_coverMap.mdifferentiableAt (helix4Lift s))
      (isLocalRiemannianIsometry_ofLp4.mdifferentiableAt (γE s))
      ((NormedSpace.fromTangentSpace (γE s)).symm (WithLp.toLp 2 w))
    rw [h1, mfderiv_ofLp4Equiv (γE s)]
    rfl
  have hiso := isLocalRiemannianIsometry_coverMap_comp_ofLp4.mfderiv_alongCurve hγE_diff hVE_diff
  have hsec_eq : (fun r ↦ mfderiv 𝓘(ℝ, E4Prod) I4 (nonOrientableCoverMap ∘ ofLp4Equiv)
      (γE r) (VE r)) = pushHelixLift v := funext fun r ↦ hpush r (v r)
  rw [hflat, hpush t (v' t), hsec_eq] at hiso
  exact hiso.symm

private lemma hasDerivAt_cos_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
  have h2π : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h2π
  convert hd using 1
  ring

private lemma hasDerivAt_sin_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
  have h2π : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h2π
  convert hd using 1
  ring

private lemma hasDerivAt_helix4Lift (t : ℝ) :
    HasDerivAt helix4Lift (helix4VelLift t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt 3 / (4 * Real.pi) * Real.cos (2 * Real.pi * s))
      (-(Real.sqrt 3 / 2) * Real.sin (2 * Real.pi * t)) t := by
    have hd := (hasDerivAt_cos_two_pi t).const_mul (Real.sqrt 3 / (4 * Real.pi))
    convert hd using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.sqrt 3 / (4 * Real.pi) * Real.sin (2 * Real.pi * s))
      (Real.sqrt 3 / 2 * Real.cos (2 * Real.pi * t)) t := by
    have hd := (hasDerivAt_sin_two_pi t).const_mul (Real.sqrt 3 / (4 * Real.pi))
    convert hd using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  exact hasDerivAt_mkProd3 h1 h2 h3 (hasDerivAt_const t 0)

private lemma hasDerivAt_helix4VelLift (t : ℝ) :
    HasDerivAt helix4VelLift ((Real.sqrt 3 * Real.pi) • helix4NormalLift t) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ -(Real.sqrt 3 / 2) * Real.sin (2 * Real.pi * s))
      (Real.sqrt 3 * Real.pi * -Real.cos (2 * Real.pi * t)) t := by
    have hd := (hasDerivAt_sin_two_pi t).const_mul (-(Real.sqrt 3 / 2))
    convert hd using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.sqrt 3 / 2 * Real.cos (2 * Real.pi * s))
      (Real.sqrt 3 * Real.pi * -Real.sin (2 * Real.pi * t)) t := by
    have hd := (hasDerivAt_cos_two_pi t).const_mul (Real.sqrt 3 / 2)
    convert hd using 1
    ring
  have hraw : HasDerivAt helix4VelLift
      (0, WithLp.toLp 2 ![Real.sqrt 3 * Real.pi * -Real.cos (2 * Real.pi * t),
        Real.sqrt 3 * Real.pi * -Real.sin (2 * Real.pi * t), 0]) t :=
    hasDerivAt_mkProd3 (hasDerivAt_const t (1 / 2)) h2 h3 (hasDerivAt_const t 0)
  refine hraw.congr_deriv ?_
  ext
  · simp [helix4NormalLift]
  · rename_i i
    fin_cases i <;> simp [helix4NormalLift]

private lemma hasDerivAt_helix4NormalLift (t : ℝ) :
    HasDerivAt helix4NormalLift
      (-(Real.sqrt 3 * Real.pi) • helix4VelLift t - Real.pi • helix4BinormalLift t) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ -Real.cos (2 * Real.pi * s))
      (2 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
    have hd := (hasDerivAt_cos_two_pi t).neg
    convert hd using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ ↦ -Real.sin (2 * Real.pi * s))
      (-(2 * Real.pi * Real.cos (2 * Real.pi * t))) t :=
    (hasDerivAt_sin_two_pi t).neg
  have hraw : HasDerivAt helix4NormalLift
      (0, WithLp.toLp 2 ![2 * Real.pi * Real.sin (2 * Real.pi * t),
        -(2 * Real.pi * Real.cos (2 * Real.pi * t)), 0]) t :=
    hasDerivAt_mkProd3 (hasDerivAt_const t 0) h2 h3 (hasDerivAt_const t 0)
  refine hraw.congr_deriv ?_
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext
  · simp [helix4VelLift, helix4BinormalLift]
    ring
  · rename_i i
    fin_cases i <;> simp [helix4VelLift, helix4BinormalLift]
    · linear_combination -(Real.pi * Real.sin (2 * Real.pi * t) / 2) * hsq3
    · linear_combination (Real.pi * Real.cos (2 * Real.pi * t) / 2) * hsq3

private lemma hasDerivAt_helix4BinormalLift (t : ℝ) :
    HasDerivAt helix4BinormalLift (Real.pi • helix4NormalLift t) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ -(1 / 2) * Real.sin (2 * Real.pi * s))
      (Real.pi * -Real.cos (2 * Real.pi * t)) t := by
    have hd := (hasDerivAt_sin_two_pi t).const_mul (-(1 / 2 : ℝ))
    convert hd using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ ↦ 1 / 2 * Real.cos (2 * Real.pi * s))
      (Real.pi * -Real.sin (2 * Real.pi * t)) t := by
    have hd := (hasDerivAt_cos_two_pi t).const_mul (1 / 2 : ℝ)
    convert hd using 1
    ring
  have hraw : HasDerivAt helix4BinormalLift
      (0, WithLp.toLp 2 ![Real.pi * -Real.cos (2 * Real.pi * t),
        Real.pi * -Real.sin (2 * Real.pi * t), 0]) t :=
    hasDerivAt_mkProd3 (hasDerivAt_const t (-(Real.sqrt 3 / 2))) h2 h3 (hasDerivAt_const t 0)
  refine hraw.congr_deriv ?_
  ext
  · simp [helix4NormalLift]
  · rename_i i
    fin_cases i <;> simp [helix4NormalLift]

private lemma curveVelocity_helix4 (t : ℝ) :
    curveVelocity I4 helix4 t = pushHelixLift helix4VelLift t := by
  let γE : ℝ → E4Prod := fun s ↦ WithLp.toLp 2 (helix4Lift s)
  have hγE_hd : HasDerivAt γE (WithLp.toLp 2 (helix4VelLift t)) t :=
    ofLp4Equiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_helix4Lift t)
  have h1 : curveVelocity I4 ((nonOrientableCoverMap ∘ ofLp4Equiv) ∘ γE) t =
      mfderiv 𝓘(ℝ, E4Prod) I4 (nonOrientableCoverMap ∘ ofLp4Equiv) (γE t)
        (curveVelocity 𝓘(ℝ, E4Prod) γE t) := by
    have htm := tangentMap_curveVelocityLift
      (hf := isLocalRiemannianIsometry_coverMap_comp_ofLp4.mdifferentiableAt (γE t))
      (hγ := hγE_hd.differentiableAt.mdifferentiableAt)
    have h2 : (curveVelocityLift I4 ((nonOrientableCoverMap ∘ ofLp4Equiv) ∘ γE) t).2 =
        (tangentMap 𝓘(ℝ, E4Prod) I4 (nonOrientableCoverMap ∘ ofLp4Equiv)
          (curveVelocityLift 𝓘(ℝ, E4Prod) γE t)).2 :=
      eq_of_heq (TotalSpace.ext_iff.mp htm.symm).2
    rw [curveVelocityLift_snd] at h2
    rw [h2, curveVelocityLift_apply]
    rfl
  have hvelE : curveVelocity 𝓘(ℝ, E4Prod) γE t =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γE t)).symm (WithLp.toLp 2 (helix4VelLift t)) := by
    rw [curveVelocity_eq_deriv, hγE_hd.deriv]
    rfl
  have hcomp := mfderiv_comp_apply (γE t)
    (isLocalRiemannianIsometry_coverMap.mdifferentiableAt (helix4Lift t))
    (isLocalRiemannianIsometry_ofLp4.mdifferentiableAt (γE t))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (γE t)).symm (WithLp.toLp 2 (helix4VelLift t)))
  rw [show helix4 = (nonOrientableCoverMap ∘ ofLp4Equiv) ∘ γE from rfl, h1, hvelE, hcomp,
    mfderiv_ofLp4Equiv (γE t)]
  rfl

private lemma cos_sin_two_pi_add_two (t : ℝ) :
    Real.cos (2 * Real.pi * (t + 2)) = Real.cos (2 * Real.pi * t) ∧
      Real.sin (2 * Real.pi * (t + 2)) = Real.sin (2 * Real.pi * t) := by
  have h : 2 * Real.pi * (t + 2) = 2 * Real.pi * t + 2 * Real.pi + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]
  exact ⟨rfl, rfl⟩

private lemma helix4Lift_add_two (t : ℝ) :
    helix4Lift (t + 2) = ((helix4Lift t).1 + 1, (helix4Lift t).2) := by
  obtain ⟨hcos, hsin⟩ := cos_sin_two_pi_add_two t
  ext
  · simp only [helix4Lift]; ring
  · rename_i i
    fin_cases i <;> simp [helix4Lift, hcos, hsin]

private lemma reflection3D_helix4Lift_snd (t : ℝ) :
    reflection3D (helix4Lift t).2 = (helix4Lift t).2 := by
  ext i
  fin_cases i <;> simp [reflection3D_apply, reflection3DLinear_apply, helix4Lift]

/-- The helix `helix4` is $2$-periodic in $M_4$. -/
theorem periodic_helix4 : Function.Periodic helix4 2 := fun t ↦ by
  change SmoothMappingTorus.mk reflection3D (helix4Lift (t + 2)).1 (helix4Lift (t + 2)).2 =
    SmoothMappingTorus.mk reflection3D (helix4Lift t).1 (helix4Lift t).2
  rw [helix4Lift_add_two t, SmoothMappingTorus.mk_add_one, reflection3D_helix4Lift_snd t]

/-- The helix `helix4` is parametrized by arc length. -/
theorem isUnitSpeedCurve_helix4 : IsUnitSpeedCurve I4 helix4 := by
  refine (isUnitSpeedCurve_def helix4).mpr ⟨contMDiff_helix4, fun t ↦ ?_⟩
  rw [curveVelocity_helix4, norm_pushHelixLift, inner_pushHelixLift]
  have hsq : inner ℝ (mkTangent4Equiv (helix4Lift t) (helix4VelLift t))
      (mkTangent4Equiv (helix4Lift t) (helix4VelLift t)) = 1 := by
    rw [helix4VelLift, inner_prod3]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    nlinarith [hsq3, hsc]
  rw [hsq, Real.sqrt_one]

private lemma alongCurve_curveVelocity_helix4 (t : ℝ) :
    alongCurve (leviCivitaConnection I4 NonOrientableFlatFourManifold) helix4
      (curveVelocity I4 helix4) t =
      (Real.sqrt 3 * Real.pi) • pushHelixLift helix4NormalLift t := by
  have hfun : curveVelocity I4 helix4 = pushHelixLift helix4VelLift :=
    funext curveVelocity_helix4
  rw [hfun, alongCurve_pushHelixLift hasDerivAt_helix4VelLift t, pushHelixLift_smul]

/-- The ambient curvature of `helix4` is identically $\sqrt{3}\pi$. -/
theorem ambientCurvature_helix4 (t : ℝ) :
    ambientCurvature I4 helix4 t = Real.sqrt 3 * Real.pi := by
  rw [ambientCurvature_def, alongCurve_curveVelocity_helix4, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos)]
  have hnorm : ‖pushHelixLift helix4NormalLift t‖ = 1 := by
    rw [norm_pushHelixLift, inner_pushHelixLift]
    have hsq : inner ℝ (mkTangent4Equiv (helix4Lift t) (helix4NormalLift t))
        (mkTangent4Equiv (helix4Lift t) (helix4NormalLift t)) = 1 := by
      rw [helix4NormalLift, inner_prod3]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    rw [hsq, Real.sqrt_one]
  rw [hnorm, mul_one]

/-- The helix `helix4` has everywhere nonvanishing curvature. -/
theorem hasNonvanishingCurvature_helix4 : HasNonvanishingCurvature I4 helix4 :=
  (hasNonvanishingCurvature_def helix4).mpr ⟨isUnitSpeedCurve_helix4, fun t ↦ by
    rw [ambientCurvature_helix4]
    exact (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos).ne'⟩

private lemma frenetPrincipalNormal_helix4 (t : ℝ) :
    frenetPrincipalNormal I4 helix4 t = pushHelixLift helix4NormalLift t := by
  rw [frenetPrincipalNormal_def, ambientCurvature_helix4, alongCurve_curveVelocity_helix4,
    smul_smul, inv_mul_cancel₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos).ne',
    one_smul]

private lemma helix4_frame_inner (t : ℝ) :
    ‖helix4TorsionWitness t‖ = 1 ∧ ‖helix4FourthAxis t‖ = 1 ∧
    ⟪curveVelocity I4 helix4 t, helix4TorsionWitness t⟫_ℝ = 0 ∧
    ⟪frenetPrincipalNormal I4 helix4 t, helix4TorsionWitness t⟫_ℝ = 0 ∧
    ⟪curveVelocity I4 helix4 t, helix4FourthAxis t⟫_ℝ = 0 ∧
    ⟪frenetPrincipalNormal I4 helix4 t, helix4FourthAxis t⟫_ℝ = 0 ∧
    ⟪helix4TorsionWitness t, helix4FourthAxis t⟫_ℝ = 0 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [helix4TorsionWitness, norm_pushHelixLift, inner_pushHelixLift]
    have h1 : inner ℝ (mkTangent4Equiv (helix4Lift t) (helix4BinormalLift t))
        (mkTangent4Equiv (helix4Lift t) (helix4BinormalLift t)) = 1 := by
      rw [helix4BinormalLift, inner_prod3]
      nlinarith [hsq3, hsc]
    rw [h1, Real.sqrt_one]
  · rw [helix4FourthAxis, norm_pushHelixLift, inner_pushHelixLift]
    have h1 : inner ℝ (mkTangent4Equiv (helix4Lift t) helix4FourthLift)
        (mkTangent4Equiv (helix4Lift t) helix4FourthLift) = 1 := by
      rw [helix4FourthLift, inner_prod3]
      norm_num
    rw [h1, Real.sqrt_one]
  · rw [curveVelocity_helix4, helix4TorsionWitness, inner_pushHelixLift,
      helix4VelLift, helix4BinormalLift, inner_prod3]
    linear_combination (Real.sqrt 3 / 4) * hsc
  · rw [frenetPrincipalNormal_helix4, helix4TorsionWitness, inner_pushHelixLift,
      helix4NormalLift, helix4BinormalLift, inner_prod3]
    ring
  · rw [curveVelocity_helix4, helix4FourthAxis, inner_pushHelixLift,
      helix4VelLift, helix4FourthLift, inner_prod3]
    ring
  · rw [frenetPrincipalNormal_helix4, helix4FourthAxis, inner_pushHelixLift,
      helix4NormalLift, helix4FourthLift, inner_prod3]
    ring
  · rw [helix4TorsionWitness, helix4FourthAxis, inner_pushHelixLift,
      helix4BinormalLift, helix4FourthLift, inner_prod3]
    ring

/-- The parallel fourth axis `helix4FourthAxis` is a smooth section along `helix4`. -/
theorem isSmoothSectionAlong_helix4FourthAxis :
    IsSmoothSectionAlong I4 helix4 helix4FourthAxis :=
  isSmoothSectionAlong_pushHelixLift contDiff_const

/-- The parallel fourth axis `helix4FourthAxis` has unit length at every parameter. -/
theorem norm_helix4FourthAxis (t : ℝ) : ‖helix4FourthAxis t‖ = 1 :=
  (helix4_frame_inner t).2.1

/-- The parallel fourth axis `helix4FourthAxis` is orthogonal to the curve velocity of `helix4`. -/
theorem inner_curveVelocity_helix4FourthAxis (t : ℝ) :
    ⟪curveVelocity I4 helix4 t, helix4FourthAxis t⟫_ℝ = 0 :=
  (helix4_frame_inner t).2.2.2.2.1

/-- The parallel fourth axis `helix4FourthAxis` is orthogonal to the principal normal of
`helix4`. -/
theorem inner_frenetPrincipalNormal_helix4FourthAxis (t : ℝ) :
    ⟪frenetPrincipalNormal I4 helix4 t, helix4FourthAxis t⟫_ℝ = 0 :=
  (helix4_frame_inner t).2.2.2.2.2.1

/-- The parallel fourth axis `helix4FourthAxis` is orthogonal to the torsion witness of
`helix4`. -/
theorem inner_helix4TorsionWitness_helix4FourthAxis (t : ℝ) :
    ⟪helix4TorsionWitness t, helix4FourthAxis t⟫_ℝ = 0 :=
  (helix4_frame_inner t).2.2.2.2.2.2

private lemma isSmoothSectionAlong_helix4TorsionWitness :
    IsSmoothSectionAlong I4 helix4 helix4TorsionWitness :=
  isSmoothSectionAlong_pushHelixLift <|
    contDiff_mkProd3 contDiff_const
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
      contDiff_const

private lemma alongCurve_frenetPrincipalNormal_helix4 (t : ℝ) :
    alongCurve (leviCivitaConnection I4 NonOrientableFlatFourManifold) helix4
      (frenetPrincipalNormal I4 helix4) t =
      -(Real.sqrt 3 * Real.pi) • curveVelocity I4 helix4 t -
        Real.pi • helix4TorsionWitness t := by
  have hfun : frenetPrincipalNormal I4 helix4 = pushHelixLift helix4NormalLift :=
    funext frenetPrincipalNormal_helix4
  rw [hfun, alongCurve_pushHelixLift hasDerivAt_helix4NormalLift t,
    curveVelocity_helix4, helix4TorsionWitness]
  change mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
      (mkTangent4Equiv (helix4Lift t)
        (-(Real.sqrt 3 * Real.pi) • helix4VelLift t - Real.pi • helix4BinormalLift t)) =
    -(Real.sqrt 3 * Real.pi) • mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
        (mkTangent4Equiv (helix4Lift t) (helix4VelLift t)) -
      Real.pi • mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
        (mkTangent4Equiv (helix4Lift t) (helix4BinormalLift t))
  rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]

private lemma alongCurve_helix4TorsionWitness (t : ℝ) :
    alongCurve (leviCivitaConnection I4 NonOrientableFlatFourManifold) helix4
      helix4TorsionWitness t = Real.pi • frenetPrincipalNormal I4 helix4 t := by
  rw [show helix4TorsionWitness = pushHelixLift helix4BinormalLift from rfl,
    alongCurve_pushHelixLift hasDerivAt_helix4BinormalLift t, pushHelixLift_smul,
    frenetPrincipalNormal_helix4]

/-- The fourth frame vector `helix4FourthAxis` is parallel along `helix4`. -/
theorem alongCurve_helix4FourthAxis (t : ℝ) :
    alongCurve (leviCivitaConnection I4 NonOrientableFlatFourManifold) helix4
      helix4FourthAxis t = 0 := by
  rw [show helix4FourthAxis = pushHelixLift (fun _ ↦ helix4FourthLift) from rfl,
    alongCurve_pushHelixLift (fun s ↦ hasDerivAt_const s helix4FourthLift) t,
    pushHelixLift_zero]

private lemma geodesicTorsionVec_frenetPrincipalNormal_helix4 (t : ℝ) :
    geodesicTorsionVec I4 helix4 (frenetPrincipalNormal I4 helix4) t =
      Real.pi • helix4TorsionWitness t := by
  have hP := hasNonvanishingCurvature_helix4.isUnitNormalAlong_frenetPrincipalNormal
  rw [geodesicTorsionVec_def, tangentialProj_horDistribution isUnitSpeedCurve_helix4 hP,
    alongCurve_frenetPrincipalNormal_helix4]
  have hfr := helix4_frame_inner t
  have hEP : ⟪curveVelocity I4 helix4 t, frenetPrincipalNormal I4 helix4 t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hP.inner_curveVelocity t
  have hWE : ⟪helix4TorsionWitness t, curveVelocity I4 helix4 t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hfr.2.2.1
  have hWP : ⟪helix4TorsionWitness t, frenetPrincipalNormal I4 helix4 t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hfr.2.2.2.1
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    isUnitSpeedCurve_helix4.norm_curveVelocity t, one_pow, mul_one, hWE, hEP, hWP]
  simp only [mul_zero, sub_zero, zero_smul, neg_smul]
  abel

/-- The helix `helix4` is a Frenet curve with torsion witness `helix4TorsionWitness`. -/
theorem isFrenetCurveWith_helix4 : IsFrenetCurveWith I4 helix4 helix4TorsionWitness := by
  rw [isFrenetCurveWith_def, isTorsionDefiningWith_def]
  refine ⟨hasNonvanishingCurvature_helix4, isSmoothSectionAlong_helix4TorsionWitness,
    fun t ↦ (helix4_frame_inner t).1,
    fun t ↦ (mem_horDistribution_iff).mpr
      ⟨(helix4_frame_inner t).2.2.1, (helix4_frame_inner t).2.2.2.1⟩,
    fun t ↦ ⟨Real.pi, geodesicTorsionVec_frenetPrincipalNormal_helix4 t⟩⟩

/-- The first torsion of `helix4` with respect to `helix4TorsionWitness` is identically $\pi$. -/
theorem frenetCurveTorsion_helix4 (t : ℝ) :
    frenetCurveTorsion I4 helix4 helix4TorsionWitness t = Real.pi := by
  rw [frenetCurveTorsion_def, geodesicTorsion_def,
    geodesicTorsionVec_frenetPrincipalNormal_helix4 t, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (helix4_frame_inner t).1, one_pow, mul_one]

/-- The helix `helix4` is a three-dimensional curve in $M_4$ (Definition 6.1). -/
theorem isThreeDimensionalCurveWith_helix4 :
    IsThreeDimensionalCurveWith I4 helix4 helix4TorsionWitness := by
  rw [isThreeDimensionalCurveWith_iff_isParallelInDistribution, isParallelInDistribution_def]
  refine ⟨isFrenetCurveWith_helix4,
    fun t ↦ (mem_horDistribution_iff).mpr
      ⟨(helix4_frame_inner t).2.2.1, (helix4_frame_inner t).2.2.2.1⟩,
    fun t ↦ ?_⟩
  have hP := hasNonvanishingCurvature_helix4.isUnitNormalAlong_frenetPrincipalNormal
  rw [inducedCovDeriv_def, tangentialProj_horDistribution isUnitSpeedCurve_helix4 hP,
    alongCurve_helix4TorsionWitness t, real_inner_smul_left, hP.inner_curveVelocity t,
    mul_zero, zero_smul, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hP.norm_eq_one t, one_pow, mul_one, sub_self]

/-- The total torsion of `helix4` over one period $[0, 2]$ equals $2\pi$. -/
theorem totalTorsion_helix4 :
    ∫ t in (0 : ℝ)..2, frenetCurveTorsion I4 helix4 helix4TorsionWitness t =
      2 * (1 : ℝ) * Real.pi := by
  rw [intervalIntegral.integral_congr fun t _ ↦ frenetCurveTorsion_helix4 t,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma tangentMap_coverMap_shift (s : ℝ) (x : F3) (a : ℝ) (u : F3) :
    TotalSpace.mk' (ℝ × F3) (nonOrientableCoverMap (s + 1, x))
      (mfderiv I4 I4 nonOrientableCoverMap (s + 1, x)
        (mkTangent4Equiv (s + 1, x) (a, u))) =
    TotalSpace.mk' (ℝ × F3) (nonOrientableCoverMap (s, reflection3D x))
      (mfderiv I4 I4 nonOrientableCoverMap (s, reflection3D x)
        (mkTangent4Equiv (s, reflection3D x) (a, reflection3DLinear u))) := by
  let T : ℝ × F3 → ℝ × F3 := Prod.map (· + (1 : ℝ)) id
  let R : ℝ × F3 → ℝ × F3 := Prod.map id reflection3D
  have hTR : nonOrientableCoverMap ∘ T = nonOrientableCoverMap ∘ R := funext fun ⟨r, y⟩ ↦
    SmoothMappingTorus.mk_add_one reflection3D r y
  have hT_diff : MDifferentiableAt I4 I4 T (s, x) :=
    (mdifferentiableAt_add_const_real 1 s).prodMap mdifferentiableAt_id
  have hR_diff : MDifferentiableAt I4 I4 R (s, x) :=
    mdifferentiableAt_id.prodMap (reflection3D.contMDiff.mdifferentiableAt (by simp))
  have hT_mf : mfderiv I4 I4 T (s, x) (mkTangent4Equiv (s, x) (a, u)) =
      mkTangent4Equiv (s + 1, x) (a, u) := by
    have hprod := mfderiv_prodMap_apply (p := (s, x))
      (mdifferentiableAt_add_const_real 1 s)
      (mdifferentiableAt_id (I := 𝓘(ℝ, F3)) (x := x))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm a,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (· + (1 : ℝ)) s
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm a) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s + 1)).symm a := by
      have hf : fderiv ℝ (fun r : ℝ ↦ r + (1 : ℝ)) s = ContinuousLinearMap.id ℝ ℝ :=
        ((hasFDerivAt_id s).add_const (1 : ℝ)).fderiv
      rw [mfderiv_eq_fderiv, hf]
      simp
    have h2 : mfderiv 𝓘(ℝ, F3) 𝓘(ℝ, F3) id x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u := by
      rw [mfderiv_id]
      rfl
    change mfderiv I4 I4 (Prod.map (· + (1 : ℝ)) id) (s, x)
        ((tangentSpaceProdEquiv (s, x)).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm a,
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) = _
    rw [hprod, h1, h2]
    rfl
  have hR_mf : mfderiv I4 I4 R (s, x) (mkTangent4Equiv (s, x) (a, u)) =
      mkTangent4Equiv (s, reflection3D x) (a, reflection3DLinear u) := by
    have hprod := mfderiv_prodMap_apply (p := (s, x))
      (mdifferentiableAt_id (I := 𝓘(ℝ)) (x := s))
      (reflection3D.contMDiff.mdifferentiableAt (by simp) (x := x))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm a,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ) id s
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm a) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm a := by
      rw [mfderiv_id]
      rfl
    have h2 : mfderiv 𝓘(ℝ, F3) 𝓘(ℝ, F3) reflection3D x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (reflection3D x)).symm (reflection3DLinear u) := by
      have hcoe : (⇑reflection3D : F3 → F3) =
          ⇑reflection3DLinear.toContinuousLinearEquiv.toContinuousLinearMap :=
        funext reflection3D_apply
      rw [hcoe, mfderiv_eq_fderiv,
        reflection3DLinear.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv]
      rfl
    change mfderiv I4 I4 (Prod.map id reflection3D) (s, x)
        ((tangentSpaceProdEquiv (s, x)).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm a,
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) = _
    rw [hprod, h1, h2]
    rfl
  let z : TangentBundle I4 (ℝ × F3) :=
    TotalSpace.mk' (ℝ × F3) (s, x) (mkTangent4Equiv (s, x) (a, u))
  have htm := congrArg (fun f ↦ tangentMap I4 I4 f z) hTR
  rw [tangentMap_comp_at z (isLocalRiemannianIsometry_coverMap.mdifferentiableAt (T (s, x)))
      hT_diff,
    tangentMap_comp_at z (isLocalRiemannianIsometry_coverMap.mdifferentiableAt (R (s, x)))
      hR_diff] at htm
  have hTz : tangentMap I4 I4 T z = TotalSpace.mk' (ℝ × F3) (s + 1, x)
      (mkTangent4Equiv (s + 1, x) (a, u)) := TotalSpace.ext rfl (heq_of_eq hT_mf)
  have hRz : tangentMap I4 I4 R z = TotalSpace.mk' (ℝ × F3) (s, reflection3D x)
      (mkTangent4Equiv (s, reflection3D x) (a, reflection3DLinear u)) :=
    TotalSpace.ext rfl (heq_of_eq hR_mf)
  rw [hTz, hRz] at htm
  exact htm

/-- The torsion witness `helix4TorsionWitness` is $2$-periodic along `helix4`. -/
theorem isPeriodicAlong_helix4TorsionWitness :
    IsPeriodicAlong I4 helix4 2 helix4TorsionWitness := by
  rw [isPeriodicAlong_def]
  intro t
  obtain ⟨hcos, hsin⟩ := cos_sin_two_pi_add_two t
  have hbin : helix4BinormalLift (t + 2) = helix4BinormalLift t := by
    ext
    · simp only [helix4BinormalLift]
    · rename_i i; fin_cases i <;> simp [helix4BinormalLift, hcos, hsin]
  have href_w : reflection3DLinear (helix4BinormalLift t).2 = (helix4BinormalLift t).2 := by
    ext i; fin_cases i <;> simp [reflection3DLinear_apply, helix4BinormalLift]
  have hshift := tangentMap_coverMap_shift (helix4Lift t).1 (helix4Lift t).2
    (helix4BinormalLift t).1 (helix4BinormalLift t).2
  rw [reflection3D_helix4Lift_snd t, href_w] at hshift
  change TotalSpace.mk' (ℝ × F3) (nonOrientableCoverMap (helix4Lift (t + 2)))
      (mfderiv I4 I4 nonOrientableCoverMap (helix4Lift (t + 2))
        (mkTangent4Equiv (helix4Lift (t + 2)) (helix4BinormalLift (t + 2)))) =
    TotalSpace.mk' (ℝ × F3) (nonOrientableCoverMap (helix4Lift t))
      (mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
        (mkTangent4Equiv (helix4Lift t) (helix4BinormalLift t)))
  rw [helix4Lift_add_two t, hbin]
  exact hshift

/-- The parallel fourth frame vector `helix4FourthAxis` is anti-periodic of period $2$ along
`helix4`. -/
theorem helix4FourthAxis_add_two (t : ℝ) :
    tangentSpaceCast I4 (helix4 (t + 2)) (helix4 t) (helix4FourthAxis (t + 2)) =
      -helix4FourthAxis t := by
  have href_v : reflection3DLinear helix4FourthLift.2 = -helix4FourthLift.2 := by
    ext i; fin_cases i <;> simp [reflection3DLinear_apply, helix4FourthLift]
  have hshift := tangentMap_coverMap_shift (helix4Lift t).1 (helix4Lift t).2
    helix4FourthLift.1 helix4FourthLift.2
  rw [reflection3D_helix4Lift_snd t, href_v] at hshift
  have hpair : (helix4FourthLift.1, -helix4FourthLift.2) = -helix4FourthLift := by
    ext
    · simp [helix4FourthLift]
    · rename_i i; fin_cases i <;> simp [helix4FourthLift]
  rw [hpair, map_neg, map_neg] at hshift
  have htot : TotalSpace.mk' (ℝ × F3) (helix4 (t + 2)) (helix4FourthAxis (t + 2)) =
      TotalSpace.mk' (ℝ × F3) (helix4 t) (-helix4FourthAxis t) := by
    change TotalSpace.mk' (ℝ × F3) (nonOrientableCoverMap (helix4Lift (t + 2)))
        (mfderiv I4 I4 nonOrientableCoverMap (helix4Lift (t + 2))
          (mkTangent4Equiv (helix4Lift (t + 2)) helix4FourthLift)) =
      TotalSpace.mk' (ℝ × F3) (nonOrientableCoverMap (helix4Lift t))
        (-(mfderiv I4 I4 nonOrientableCoverMap (helix4Lift t)
          (mkTangent4Equiv (helix4Lift t) helix4FourthLift)))
    rw [helix4Lift_add_two t]
    exact hshift
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (periodic_helix4 t)
    (helix4FourthAxis (t + 2))).trans (TotalSpace.ext_iff.mp htot).2)

end HelixInFlatFourManifold

end Papers.arxiv_2308_12684
