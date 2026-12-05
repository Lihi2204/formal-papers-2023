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

public import Papers.arxiv_2308_12684.TubularHypersurface
public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.Orientation.Basic

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Quotient.Descent
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Closed Mapping-Torus Tubular Hypersurfaces and Parallel-Frame Holonomy

This module provides the periodic parallel-frame holonomy computation and the descent of an
equivariant normal exponential tube to an orientable open neighborhood of the zero section in a
smooth mapping torus (`TauCeti.SmoothMappingTorus`), used in the closed-curve converse of
Theorem 1.8 (`\label{mainTHM}`, Section 5 of `arXiv:2308.12684`).

## Main declarations

* `holonomy_of_parallel_frame`: a globally parallel orthonormal frame of `(span U)^⊥` along an
  `ℓ`-periodic curve transforms over one period by a constant orthogonal holonomy matrix.
* `exists_holonomy_linearIsometryEquiv`: constructs the orthogonal holonomy linear isometry
  equivalence `Φ` of determinant `±1` for a parallel orthonormal frame of `(span U)^⊥`.
* `exists_holonomy_linearIsometryEquiv_det_one`: on an orientable Riemannian manifold, the
  parallel-frame holonomy along a closed curve with `ℓ`-periodic complementary frame `U` has
  determinant `+1`.
* `exists_closed_mappingTorus_hypersurface`: an equivariant normal exponential tube around an
  `ℓ`-periodic curve with orientation-preserving orthogonal holonomy `Φ` descends to an orientable
  open neighborhood `Ω` of the zero section in `SmoothMappingTorus φ`, yielding a genuine closed
  `ImmersedHypersurfaceAlong` with `ℓ`-periodic lift `curveIn`.
* `exists_holonomy_split_of_det_neg_one`: splits an orthogonal map `Φ` on `ℝ^r` of determinant
  `-1` along a unit `(-1)`-eigenvector `u₀` and an orthonormal frame `u_tail` of `u₀^⊥` on which
  `Φ` acts with determinant `+1`.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_12684

section HolonomyMatrixHelpers

private theorem toMatrix_transpose_mul_self {r : ℕ}
    (Φ : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) :
    let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
    let A := LinearMap.toMatrix b b Φ.toLinearMap
    A.transpose * A = 1 := by
  intro b A
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hentry (k l : Fin r) : A k l = (Φ (EuclideanSpace.basisFun (Fin r) ℝ l)) k := by
    change (LinearMap.toMatrix b b Φ.toLinearMap) k l = _
    rw [LinearMap.toMatrix_apply]
    simp [b]
  have hsum : (∑ k : Fin r, A.transpose i k * A k j) =
      ⟪Φ (EuclideanSpace.basisFun (Fin r) ℝ i),
        Φ (EuclideanSpace.basisFun (Fin r) ℝ j)⟫_ℝ := by
    simp_rw [Matrix.transpose_apply, hentry]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hsum, Φ.inner_map_map]
  have horth := (EuclideanSpace.basisFun (Fin r) ℝ).orthonormal
  rw [orthonormal_iff_ite] at horth
  exact horth i j

private theorem det_linearIsometryEquiv_eq_one_or_neg_one {r : ℕ}
    (Φ : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) :
    LinearMap.det Φ.toLinearMap = 1 ∨ LinearMap.det Φ.toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  let A := LinearMap.toMatrix b b Φ.toLinearMap
  have hAA : A.transpose * A = 1 := toMatrix_transpose_mul_self Φ
  have hdet_sq : (LinearMap.det Φ.toLinearMap) ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hAA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, LinearMap.det_toMatrix] at h1
    simpa [sq] using h1
  exact sq_eq_one_iff.mp hdet_sq

end HolonomyMatrixHelpers

section ClosedTubeDescent

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Holonomy equivariance of parallel frames in `(span U)^⊥`**: if `γ` and an orthonormal frame
`U` of rank `k` are `ℓ`-periodic, and `F` is a globally parallel orthonormal frame of `(span U)^⊥`,
then `tangentSpaceCast (F i (t + ℓ))` is a constant orthogonal combination of `F j t`, determined by
the holonomy matrix `A i j = ⟪tangentSpaceCast (F i ℓ), F j 0⟫`. -/
theorem holonomy_of_parallel_frame {k : ℕ} {γ : ℝ → M} {ℓ : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ ℓ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (hUp : ∀ i, IsPeriodicAlong I γ ℓ (U i))
    {F : Fin (Module.finrank ℝ E - k) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hFs : ∀ j, IsSmoothSectionAlong I γ (F j))
    (hFo : ∀ t, Orthonormal ℝ (fun j ↦ F j t))
    (hFp : ∀ j, IsParallelInDistribution I (orthoComplSpan U) (F j)) :
    let r := Module.finrank ℝ E - k
    let A : Fin r → Fin r → ℝ :=
      fun i j ↦ ⟪tangentSpaceCast I (γ (0 + ℓ)) (γ 0) (F i (0 + ℓ)), F j 0⟫_ℝ
    ∀ (i : Fin r) (t : ℝ),
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (F i (t + ℓ)) = ∑ j : Fin r, A i j • F j t := by
  intro r A i t
  let G : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦
    tangentSpaceCast I (γ (s + ℓ)) (γ s) (F i (s + ℓ))
  let H_comb : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦ ∑ j : Fin r, A i j • F j s
  have hG_eq_tot (s : ℝ) : TotalSpace.mk' E (γ s) (G s) =
      TotalSpace.mk' E (γ (s + ℓ)) (F i (s + ℓ)) :=
    (TotalSpace.ext (hγp s) (TauCeti.heq_tangentSpaceCast (hγp s) (F i (s + ℓ))).symm).symm
  have hGs : IsSmoothSectionAlong I γ G := by
    rw [isSmoothSectionAlong_def]
    have hfun : (fun s ↦ TotalSpace.mk' E (γ s) (G s)) =
        fun s ↦ TotalSpace.mk' E (γ (s + ℓ)) (F i (s + ℓ)) := funext hG_eq_tot
    rw [hfun]
    exact (hFs i).contMDiff.comp (contDiff_id.add contDiff_const).contMDiff
  have hG_mem (s : ℝ) : G s ∈ orthoComplSpan U s := by
    rw [mem_orthoComplSpan_iff]
    intro a
    have hUa : U a s = tangentSpaceCast I (γ (s + ℓ)) (γ s) (U a (s + ℓ)) :=
      ((hUp a).tangentSpaceCast_eq s).symm
    have hF_orth : ⟪U a (s + ℓ), F i (s + ℓ)⟫_ℝ = 0 :=
      (mem_orthoComplSpan_iff U).mp
        (((isParallelInDistribution_def (orthoComplSpan U) (F i)).mp (hFp i)).1 (s + ℓ)) a
    have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p) (u₂ : TangentSpace I q)
        (v₁ : TangentSpace I p) (v₂ : TangentSpace I q),
        HEq u₁ u₂ → HEq v₁ v₂ → ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ := by
      rintro p q rfl u₁ u₂ v₁ v₂ hu hv; cases eq_of_heq hu; cases eq_of_heq hv; rfl
    rw [hUa]
    exact (hsub (γ s) (γ (s + ℓ)) (hγp s).symm _ _ _ _
      (TauCeti.heq_tangentSpaceCast (hγp s) (U a (s + ℓ))).symm
      (TauCeti.heq_tangentSpaceCast (hγp s) (F i (s + ℓ))).symm).trans hF_orth
  have hDG (s : ℝ) :
      alongCurve (leviCivitaConnection I M) γ G s =
        tangentSpaceCast I (γ (s + ℓ)) (γ s)
          (alongCurve (leviCivitaConnection I M) γ (F i) (s + ℓ)) := by
    have hφ : DifferentiableAt ℝ (fun x : ℝ ↦ x + ℓ) s := differentiableAt_id.add_const ℓ
    have hγd : DifferentiableAt ℝ (extChartAt I (γ (s + ℓ)) ∘ γ) (s + ℓ) :=
      ((mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ (s + ℓ)))).comp (s + ℓ)
        (hγ.mdifferentiable (by simp) (s + ℓ))).differentiableAt
    have hcomp := alongCurve_comp (leviCivitaConnection I M) γ (F i) (fun x ↦ x + ℓ)
      hφ hγd ((hFs i).differentiableAt_sectionCoord (s + ℓ))
    rw [show deriv (fun x : ℝ ↦ x + ℓ) s = 1 from ((hasDerivAt_id s).add_const ℓ).deriv,
      one_smul] at hcomp
    have hsc : sectionCoord ℝ (F := E) (γ ∘ fun x ↦ x + ℓ) (fun x ↦ F i (x + ℓ)) (γ s) =
        sectionCoord ℝ (F := E) γ G (γ s) := funext fun x ↦ by
      rw [sectionCoord_apply, sectionCoord_apply]
      exact congrArg (fun z : TangentBundle I M ↦
        (trivializationAt E (TangentSpace I) (γ s)).continuousLinearMapAt ℝ z.proj z.2)
        (hG_eq_tot x).symm
    have hchart : extChartAt I (γ s) ∘ (γ ∘ fun x ↦ x + ℓ) = extChartAt I (γ s) ∘ γ :=
      funext fun x ↦ congrArg (extChartAt I (γ s)) (hγp x)
    have hpt : (γ ∘ fun x ↦ x + ℓ) s = γ s := hγp s
    have haux : ∀ (q : M) (hq : q = γ s),
        HEq (TotalSpace.mk' E q ((trivializationAt E (TangentSpace I) q).symmL ℝ q
          (derivWithin
            (sectionCoord ℝ (F := E) (γ ∘ fun x ↦ x + ℓ) (fun x ↦ F i (x + ℓ)) q) univ s +
            christoffelMap (Module.finBasis ℝ E)
              ((leviCivitaConnection I M).isCovariantDerivativeOn
                (s := (trivializationAt E (TangentSpace I) q).baseSet)) q
              (sectionCoord ℝ (F := E) (γ ∘ fun x ↦ x + ℓ) (fun x ↦ F i (x + ℓ)) q s)
              (derivWithin (extChartAt I q ∘ (γ ∘ fun x ↦ x + ℓ)) univ s))))
          (TotalSpace.mk' E (γ s) (alongCurve (leviCivitaConnection I M) γ G s)) := by
      intro q hq; subst hq; rw [hsc, hchart, alongCurve_apply, alongCurveInChartWithin_apply]
    have htot : TotalSpace.mk' E (γ (s + ℓ))
        (alongCurve (leviCivitaConnection I M) γ (F i) (s + ℓ)) =
        TotalSpace.mk' E (γ s) (alongCurve (leviCivitaConnection I M) γ G s) := by
      rw [← hcomp]
      refine eq_of_heq ?_
      change HEq (TotalSpace.mk' E ((γ ∘ fun x ↦ x + ℓ) s)
          (alongCurve (leviCivitaConnection I M) (γ ∘ fun x ↦ x + ℓ) (fun x ↦ F i (x + ℓ)) s))
        (TotalSpace.mk' E (γ s) (alongCurve (leviCivitaConnection I M) γ G s))
      simpa only [alongCurve_apply, alongCurveInChartWithin_apply] using
        haux ((γ ∘ fun x ↦ x + ℓ) s) hpt
    exact (eq_of_heq ((TauCeti.heq_tangentSpaceCast hpt _).trans
      (TotalSpace.ext_iff.mp htot).2)).symm
  have hG_par : IsParallelInDistribution I (orthoComplSpan U) G := by
    rw [isParallelInDistribution_def]
    refine ⟨hG_mem, fun s ↦ ?_⟩
    rw [inducedCovDeriv_def, tangentialProj_orthoComplSpan hUo]
    have hpar_s := ((isParallelInDistribution_def (orthoComplSpan U) (F i)).mp (hFp i)).2 (s + ℓ)
    rw [inducedCovDeriv_def, tangentialProj_orthoComplSpan hUo] at hpar_s
    have hcast := congrArg (tangentSpaceCast I (γ (s + ℓ)) (γ s)) hpar_s
    rw [map_zero, map_sub, map_sum, ← hDG s] at hcast
    refine (congrArg (fun v ↦ alongCurve (leviCivitaConnection I M) γ G s - v) ?_).trans hcast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, (hUp a).tangentSpaceCast_eq s]
    congr 1
    have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p) (u₂ : TangentSpace I q)
        (v₁ : TangentSpace I p) (v₂ : TangentSpace I q),
        HEq u₁ u₂ → HEq v₁ v₂ → ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ := by
      rintro p q rfl u₁ u₂ v₁ v₂ hu hv; cases eq_of_heq hu; cases eq_of_heq hv; rfl
    exact hsub (γ s) (γ (s + ℓ)) (hγp s).symm _ _ _ _
      (by rw [hDG s]; exact (TauCeti.heq_tangentSpaceCast (I := I) (hγp s) _).symm)
      (by
        rw [← (hUp a).tangentSpaceCast_eq s]
        exact (TauCeti.heq_tangentSpaceCast (I := I) (hγp s) (U a (s + ℓ))).symm)
  have hH_s : IsSmoothSectionAlong I γ H_comb :=
    isSmoothSectionAlong_finset_sum Finset.univ hγ (fun j s ↦ A i j • F j s)
      fun j _ ↦ (hFs j).smul contDiff_const
  have hH_par : IsParallelInDistribution I (orthoComplSpan U) H_comb := by
    rw [isParallelInDistribution_def]
    refine ⟨fun s ↦ (orthoComplSpan U s).sum_mem fun j _ ↦ (orthoComplSpan U s).smul_mem _
      (((isParallelInDistribution_def (orthoComplSpan U) (F j)).mp (hFp j)).1 s), fun s ↦ ?_⟩
    rw [inducedCovDeriv_def, tangentialProj_def]
    have hsum_d := alongCurve_sum (leviCivitaConnection I M) γ Finset.univ
      (fun j x ↦ A i j • F j x) fun j _ ↦
        ((hFs j).smul contDiff_const).differentiableAt_sectionCoord s
    change (orthoComplSpan U s).starProjection
      (alongCurve (leviCivitaConnection I M) γ (fun x ↦ ∑ j : Fin r, A i j • F j x) s) = 0
    rw [hsum_d, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [alongCurve_const_smul, map_smul, ← tangentialProj_def, ← inducedCovDeriv_def,
      ((isParallelInDistribution_def (orthoComplSpan U) (F j)).mp (hFp j)).2 s, smul_zero]
  have h0_eq : G 0 = H_comb 0 := by
    have hdim : Module.finrank ℝ (orthoComplSpan U 0) = r :=
      (isDistributionAlong_orthoComplSpan hγ hUs hUo).finrank_eq 0
    let Fsub : Fin r → orthoComplSpan U 0 := fun j ↦
      ⟨F j 0, ((isParallelInDistribution_def (orthoComplSpan U) (F j)).mp (hFp j)).1 0⟩
    have hFsub_o : Orthonormal ℝ Fsub := by
      rw [orthonormal_iff_ite]
      intro a b
      exact orthonormal_iff_ite.mp (hFo 0) a b
    let b : OrthonormalBasis (Fin r) ℝ (orthoComplSpan U 0) :=
      OrthonormalBasis.mk hFsub_o
        (hFsub_o.linearIndependent.span_eq_top_of_card_eq_finrank'
          (by rw [Fintype.card_fin, hdim])).ge
    have hrep := b.sum_repr ⟨G 0, hG_mem 0⟩
    have hval := congrArg Subtype.val hrep
    rw [Submodule.coe_sum] at hval
    refine hval.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Submodule.coe_smul, OrthonormalBasis.repr_apply_apply]
    simp [b, Fsub, A, G, real_inner_comm]
  exact eq_of_isParallelInDistribution hGs hH_s hG_par hH_par h0_eq t

/-- **Orthogonal holonomy along a closed curve**: if `γ` and an orthonormal frame `U` of rank `k`
are `ℓ`-periodic, and `F` is a globally parallel orthonormal frame of `(span U)^⊥`, then the
holonomy along one period is represented by a linear isometry equivalence
`Φ : EuclideanSpace ℝ (Fin (m - k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m - k))` of determinant `±1`. -/
theorem exists_holonomy_linearIsometryEquiv {k : ℕ} {γ : ℝ → M} {ℓ : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ ℓ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (hUp : ∀ i, IsPeriodicAlong I γ ℓ (U i))
    {F : Fin (Module.finrank ℝ E - k) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hFs : ∀ j, IsSmoothSectionAlong I γ (F j))
    (hFo : ∀ t, Orthonormal ℝ (fun j ↦ F j t))
    (hFp : ∀ j, IsParallelInDistribution I (orthoComplSpan U) (F j)) :
    let r := Module.finrank ℝ E - k
    ∃ Φ : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r),
      (LinearMap.det Φ.toLinearMap = 1 ∨ LinearMap.det Φ.toLinearMap = -1) ∧
      ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin r)),
        tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j : Fin r, u j • F j (t + ℓ)) =
          ∑ j : Fin r, (Φ u) j • F j t := by
  intro r
  let F0_sub : Fin r → orthoComplSpan U 0 := fun j ↦
    ⟨F j 0, ((isParallelInDistribution_def (orthoComplSpan U) (F j)).mp (hFp j)).1 0⟩
  have hF0_o : Orthonormal ℝ F0_sub :=
    orthonormal_iff_ite.mpr fun a b ↦ orthonormal_iff_ite.mp (hFo 0) a b
  let F0 : OrthonormalBasis (Fin r) ℝ (orthoComplSpan U 0) :=
    OrthonormalBasis.mk hF0_o
      (hF0_o.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin,
          (isDistributionAlong_orthoComplSpan hγ hUs hUo).finrank_eq 0])).ge
  let Fℓ_sub : Fin r → orthoComplSpan U (0 + ℓ) := fun j ↦
    ⟨F j (0 + ℓ), ((isParallelInDistribution_def (orthoComplSpan U) (F j)).mp (hFp j)).1 (0 + ℓ)⟩
  have hFℓ_o : Orthonormal ℝ Fℓ_sub :=
    orthonormal_iff_ite.mpr fun a b ↦ orthonormal_iff_ite.mp (hFo (0 + ℓ)) a b
  let Fℓ : OrthonormalBasis (Fin r) ℝ (orthoComplSpan U (0 + ℓ)) :=
    OrthonormalBasis.mk hFℓ_o
      (hFℓ_o.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin,
          (isDistributionAlong_orthoComplSpan hγ hUs hUo).finrank_eq (0 + ℓ)])).ge
  let castSub : orthoComplSpan U (0 + ℓ) ≃ₗᵢ[ℝ] orthoComplSpan U 0 :=
    { toLinearEquiv :=
        { toFun := fun v ↦ ⟨tangentSpaceCast I (γ (0 + ℓ)) (γ 0) v.1, by
            rw [mem_orthoComplSpan_iff]
            intro a
            have hUa := ((hUp a).tangentSpaceCast_eq 0).symm
            have hv := (mem_orthoComplSpan_iff U).mp v.2 a
            have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p)
                (u₂ : TangentSpace I q) (v₁ : TangentSpace I p) (v₂ : TangentSpace I q),
                HEq u₁ u₂ → HEq v₁ v₂ → ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ := by
              rintro p q rfl u₁ u₂ v₁ v₂ hu hv; cases eq_of_heq hu; cases eq_of_heq hv; rfl
            rw [hUa]
            exact (hsub (γ 0) (γ (0 + ℓ)) (hγp 0).symm _ _ _ _
              (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0) (U a (0 + ℓ))).symm
              (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0) v.1).symm).trans hv⟩
          invFun := fun v ↦ ⟨tangentSpaceCast I (γ 0) (γ (0 + ℓ)) v.1, by
            rw [mem_orthoComplSpan_iff]
            intro a
            have hUa := (hUp a).tangentSpaceCast_eq 0
            have hv := (mem_orthoComplSpan_iff U).mp v.2 a
            have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p)
                (u₂ : TangentSpace I q) (v₁ : TangentSpace I p) (v₂ : TangentSpace I q),
                HEq u₁ u₂ → HEq v₁ v₂ → ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ := by
              rintro p q rfl u₁ u₂ v₁ v₂ hu hv; cases eq_of_heq hu; cases eq_of_heq hv; rfl
            have h1 : HEq (U a (0 + ℓ)) (U a 0) :=
              (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0) (U a (0 + ℓ))).trans (heq_of_eq hUa)
            exact (hsub (γ (0 + ℓ)) (γ 0) (hγp 0) _ _ _ _ h1
              (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0).symm v.1).symm).trans hv⟩
          left_inv := fun v ↦ Subtype.ext <| eq_of_heq <|
            (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0).symm _).trans
              (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0) v.1)
          right_inv := fun v ↦ Subtype.ext <| eq_of_heq <|
            (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0) _).trans
              (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0).symm v.1)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      norm_map' := fun v ↦ by
        change ‖tangentSpaceCast I (γ (0 + ℓ)) (γ 0) v.1‖ = ‖v.1‖
        have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p) (u₂ : TangentSpace I q),
            HEq u₁ u₂ → ‖u₁‖ = ‖u₂‖ := by
          rintro p q rfl u₁ u₂ hu; cases eq_of_heq hu; rfl
        exact hsub (γ 0) (γ (0 + ℓ)) (hγp 0).symm _ _
          (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0) v.1).symm }
  let Φ : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((EuclideanSpace.basisFun (Fin r) ℝ).equiv Fℓ (Equiv.refl _)).trans (castSub.trans F0.repr)
  have hΦ_entry (b j : Fin r) :
      (Φ (EuclideanSpace.basisFun (Fin r) ℝ b)) j =
        ⟪tangentSpaceCast I (γ (0 + ℓ)) (γ 0) (F b (0 + ℓ)), F j 0⟫_ℝ := by
    have heq1 : ((EuclideanSpace.basisFun (Fin r) ℝ).equiv Fℓ (Equiv.refl _))
        (EuclideanSpace.basisFun (Fin r) ℝ b) = Fℓ b :=
      OrthonormalBasis.equiv_apply_basis _ _ _ b
    dsimp only [Φ]
    rw [LinearIsometryEquiv.trans_apply, heq1, LinearIsometryEquiv.trans_apply,
      OrthonormalBasis.repr_apply_apply]
    change ⟪(F0 j : TangentSpace I (γ 0)), tangentSpaceCast I (γ (0 + ℓ)) (γ 0) (Fℓ b).1⟫_ℝ = _
    rw [real_inner_comm]
    simp [F0, F0_sub, Fℓ, Fℓ_sub]
  refine ⟨Φ, det_linearIsometryEquiv_eq_one_or_neg_one Φ, fun t u ↦ ?_⟩
  rw [map_sum]
  have hterm (b : Fin r) :
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (u b • F b (t + ℓ)) =
        ∑ j : Fin r, (u b * (Φ (EuclideanSpace.basisFun (Fin r) ℝ b)) j) • F j t := by
    rw [map_smul, holonomy_of_parallel_frame hγ hγp hUs hUo hUp hFs hFo hFp b t, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, hΦ_entry b j]
  calc ∑ b : Fin r, tangentSpaceCast I (γ (t + ℓ)) (γ t) (u b • F b (t + ℓ))
      = ∑ b : Fin r, ∑ j : Fin r, (u b * (Φ (EuclideanSpace.basisFun (Fin r) ℝ b)) j) • F j t :=
        Finset.sum_congr rfl fun b _ ↦ hterm b
    _ = ∑ j : Fin r, (∑ b : Fin r, u b * (Φ (EuclideanSpace.basisFun (Fin r) ℝ b)) j) • F j t := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
    _ = ∑ j : Fin r, (Φ u) j • F j t := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hu : u = ∑ b : Fin r, u b • EuclideanSpace.basisFun (Fin r) ℝ b := by
          have := (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr u
          simpa [EuclideanSpace.basisFun_repr] using this.symm
        conv_rhs => rw [hu]
        rw [map_sum]
        simp only [map_smul, Finset.sum_apply, WithLp.ofLp_sum,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- **Orientation-preserving holonomy on an orientable manifold**: if `M` carries an orientation
`o`, `γ` and an orthonormal frame `U` of rank `k` are `ℓ`-periodic, and `F` is a globally parallel
orthonormal frame of `(span U)^⊥`, then the holonomy linear isometry of `ℝ^(m - k)` acting by
`tangentSpaceCast (F b ℓ) = ∑ j, (Φ e_b)_j F j 0` has determinant `+1`. -/
theorem exists_holonomy_linearIsometryEquiv_det_one {k : ℕ} {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ ℓ)
    (o : Manifold.Orientation I M (Fin (Module.finrank ℝ E)))
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (hUp : ∀ i, IsPeriodicAlong I γ ℓ (U i))
    {F : Fin (Module.finrank ℝ E - k) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hFs : ∀ j, IsSmoothSectionAlong I γ (F j))
    (hFo : ∀ t, Orthonormal ℝ (fun j ↦ F j t))
    (hFp : ∀ j, IsParallelInDistribution I (orthoComplSpan U) (F j)) :
    let r := Module.finrank ℝ E - k
    ∃ Φ : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r),
      LinearMap.det Φ.toLinearMap = 1 ∧
      ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin r)),
        tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j : Fin r, u j • F j (t + ℓ)) =
          ∑ j : Fin r, (Φ u) j • F j t := by
  intro r
  obtain ⟨Φ, _, hΦ_hol⟩ :=
    exists_holonomy_linearIsometryEquiv hγ hγp hUs hUo hUp hFs hFo hFp
  let m := Module.finrank ℝ E
  have hk_le : k ≤ m := rank_le_of_orthonormal hUo
  have hkr : k + r = m := by omega
  let eSum : Fin k ⊕ Fin r ≃ Fin m := finSumFinEquiv.trans (finCongr hkr)
  let B : ∀ t : ℝ, Fin m → TangentSpace I (γ t) := fun t i ↦
    Sum.elim (fun a ↦ U a t) (fun b ↦ F b t) (eSum.symm i)
  have hBs (i : Fin m) : IsSmoothSectionAlong I γ (fun t ↦ B t i) := by
    cases h : eSum.symm i with
    | inl a => simpa [B, h] using hUs a
    | inr b => simpa [B, h] using hFs b
  have hBo (t : ℝ) : Orthonormal ℝ (B t) := by
    rw [orthonormal_iff_ite]
    intro i j
    cases hi : eSum.symm i with
    | inl a =>
      cases hj : eSum.symm j with
      | inl a' =>
        have hEq : i = j ↔ a = a' := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h; exact eSum.symm.injective (hi.trans hj.symm)
        simpa [B, hi, hj, hEq] using orthonormal_iff_ite.mp (hUo t) a a'
      | inr b' =>
        have hne : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; exact absurd hj (by simp)
        have h0 := (mem_orthoComplSpan_iff U).mp
          (((isParallelInDistribution_def (orthoComplSpan U) (F b')).mp (hFp b')).1 t) a
        simp [B, hi, hj, h0, hne]
    | inr b =>
      cases hj : eSum.symm j with
      | inl a' =>
        have hne : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; exact absurd hj (by simp)
        have h0 := (mem_orthoComplSpan_iff U).mp
          (((isParallelInDistribution_def (orthoComplSpan U) (F b)).mp (hFp b)).1 t) a'
        rw [real_inner_comm] at h0
        simp [B, hi, hj, h0, hne]
      | inr b' =>
        have hEq : i = j ↔ b = b' := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h; subst h; exact eSum.symm.injective (hi.trans hj.symm)
        simpa [B, hi, hj, hEq] using orthonormal_iff_ite.mp (hFo t) b b'
  let Bt (t : ℝ) : OrthonormalBasis (Fin m) ℝ (TangentSpace I (γ t)) :=
    OrthonormalBasis.mk (hBo t)
      ((hBo t).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ t)])).ge
  let f : ℝ → ℝ := fun t ↦ riemannianVolumeForm o (γ t) (B t)
  have hf_cont : Continuous f := by
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hvol := (isSmoothForm_riemannianVolumeForm (n := (∞ : ℕ∞ω)) o).contMDiff.comp
      (hγ.of_le (by simp))
    have heval := ContMDiff.continuousAlternatingMap_bundle_apply
      (F₁ := E) (F₂ := ℝ) (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ)
      (b := γ) (v := fun i t ↦ B t i) hvol (fun i ↦ (hBs i).contMDiff.of_le (by simp))
    rw [continuous_iff_continuousAt]
    intro t
    have hc := ((contMDiffAt_totalSpace_iff.mp (heval t)).2).continuousAt
    simpa [f] using hc
  have hf_abs (t : ℝ) : |f t| = 1 := by
    have hbt : (Bt t : Fin m → TangentSpace I (γ t)) = B t := by ext i; simp [Bt]
    simpa only [f, ← hbt] using abs_riemannianVolumeForm_apply_orthonormal o (γ t) (Bt t)
  have hf_eq : f (0 + ℓ) = f 0 := by
    by_contra hne
    have h0 := (abs_eq (zero_le_one' ℝ)).mp (hf_abs 0)
    have h1 := (abs_eq (zero_le_one' ℝ)).mp (hf_abs (0 + ℓ))
    have hle : (0 : ℝ) ≤ 0 + ℓ := by linarith
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact hne (h1.trans h0.symm)
    · have h0mem : (0 : ℝ) ∈ Icc (f (0 + ℓ)) (f 0) := ⟨by linarith, by linarith⟩
      obtain ⟨t, _, hft⟩ := intermediate_value_Icc' hle hf_cont.continuousOn h0mem
      have := hf_abs t; rw [hft, abs_zero] at this; norm_num at this
    · have h0mem : (0 : ℝ) ∈ Icc (f 0) (f (0 + ℓ)) := ⟨by linarith, by linarith⟩
      obtain ⟨t, _, hft⟩ := intermediate_value_Icc hle hf_cont.continuousOn h0mem
      have := hf_abs t; rw [hft, abs_zero] at this; norm_num at this
    · exact hne (h1.trans h0.symm)
  let castT : TangentSpace I (γ (0 + ℓ)) ≃ₗᵢ[ℝ] TangentSpace I (γ 0) :=
    { toLinearEquiv := tangentSpaceCast I (γ (0 + ℓ)) (γ 0)
      norm_map' := fun v ↦ by
        have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p) (u₂ : TangentSpace I q),
            HEq u₁ u₂ → ‖u₁‖ = ‖u₂‖ := by
          rintro p q rfl u₁ u₂ hu; cases eq_of_heq hu; rfl
        exact hsub (γ 0) (γ (0 + ℓ)) (hγp 0).symm _ _
          (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0) v).symm }
  let L_all : TangentSpace I (γ 0) ≃ₗ[ℝ] TangentSpace I (γ 0) :=
    (Bt 0).toBasis.equiv ((Bt (0 + ℓ)).toBasis.map castT.toLinearEquiv) (Equiv.refl _)
  have hL_basis (i : Fin m) : L_all ((Bt 0).toBasis i) = castT (B (0 + ℓ) i) := by
    have h1 := (Bt 0).toBasis.equiv_apply (e := Equiv.refl _)
      (b' := (Bt (0 + ℓ)).toBasis.map castT.toLinearEquiv) i
    simpa [L_all, Bt] using h1
  have hL_apply (i : Fin m) : L_all (B 0 i) = castT (B (0 + ℓ) i) := by
    have h1 : B 0 i = (Bt 0).toBasis i := by simp [Bt]
    rw [h1]
    exact hL_basis i
  have hvol_eq : riemannianVolumeForm o (γ 0) (fun i ↦ L_all (B 0 i)) =
      riemannianVolumeForm o (γ 0) (B 0) := by
    have hcast_vol : riemannianVolumeForm o (γ 0) (fun i ↦ castT (B (0 + ℓ) i)) = f (0 + ℓ) := by
      have hsub : ∀ (p q : M) (hpq : p = q) (v₁ : Fin m → TangentSpace I p)
          (v₂ : Fin m → TangentSpace I q),
          (∀ i, HEq (v₁ i) (v₂ i)) →
          riemannianVolumeForm o p v₁ = riemannianVolumeForm o q v₂ := by
        rintro p q rfl v₁ v₂ hv
        have : v₁ = v₂ := funext fun i ↦ eq_of_heq (hv i)
        rw [this]
      exact hsub (γ 0) (γ (0 + ℓ)) (hγp 0).symm _ _ fun i ↦
        (TauCeti.heq_tangentSpaceCast (I := I) (hγp 0) (B (0 + ℓ) i)).symm
    simp_rw [hL_apply]
    exact hcast_vol.trans hf_eq
  have hdet_all : LinearMap.det L_all.toLinearMap = 1 := by
    let ω0 : AlternatingMap ℝ (TangentSpace I (γ 0)) ℝ (Fin m) :=
      (riemannianVolumeForm o (γ 0)).toAlternatingMap
    have hmap := congrArg (fun α ↦ α (B 0))
      (AlternatingMap.compLinearMap_eq_det_smul (Bt 0).toBasis ω0 L_all.toLinearMap)
    have hne0 : riemannianVolumeForm o (γ 0) (B 0) ≠ 0 := fun h0 ↦ by
      have := hf_abs 0; dsimp only [f] at this; rw [h0, abs_zero] at this; norm_num at this
    change riemannianVolumeForm o (γ 0) (fun i ↦ L_all (B 0 i)) =
      LinearMap.det L_all.toLinearMap * riemannianVolumeForm o (γ 0) (B 0) at hmap
    rw [hvol_eq] at hmap
    exact mul_right_cancel₀ hne0 (hmap.symm.trans (one_mul _).symm)
  let bProd : Module.Basis (Fin k ⊕ Fin r) ℝ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin r)) :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  let eProd : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin r)) ≃ₗ[ℝ]
      TangentSpace I (γ 0) :=
    bProd.equiv ((Bt 0).toBasis.reindex eSum.symm) (Equiv.refl _)
  have heProd_inl (a : Fin k) :
      eProd (EuclideanSpace.basisFun (Fin k) ℝ a, 0) = U a 0 := by
    have h0 : (EuclideanSpace.basisFun (Fin k) ℝ a, (0 : EuclideanSpace ℝ (Fin r))) =
        bProd (Sum.inl a) := by
      simp [bProd, Module.Basis.prod_apply]
    rw [h0]
    simp [eProd, Bt, B]
  have heProd_inr (b : Fin r) :
      eProd (0, EuclideanSpace.basisFun (Fin r) ℝ b) = F b 0 := by
    have h0 : ((0 : EuclideanSpace ℝ (Fin k)), EuclideanSpace.basisFun (Fin r) ℝ b) =
        bProd (Sum.inr b) := by
      simp [bProd, Module.Basis.prod_apply]
    rw [h0]
    simp [eProd, Bt, B]
  have hconj : L_all.toLinearMap =
      eProd.toLinearMap ∘ₗ (LinearMap.id.prodMap Φ.toLinearMap) ∘ₗ eProd.symm.toLinearMap := by
    apply (Bt 0).toBasis.ext
    intro i
    cases hi : eSum.symm i with
    | inl a =>
      have hBt_i : (Bt 0).toBasis i = U a 0 := by simp [Bt, B, hi]
      have hLHS : L_all.toLinearMap ((Bt 0).toBasis i) = U a 0 := by
        change L_all ((Bt 0).toBasis i) = U a 0
        rw [hL_basis i]
        simpa [castT, B, hi] using (hUp a).tangentSpaceCast_eq 0
      have hsymm : eProd.symm ((Bt 0).toBasis i) =
          (EuclideanSpace.basisFun (Fin k) ℝ a, 0) := by
        apply eProd.injective
        rw [eProd.apply_symm_apply, hBt_i, heProd_inl a]
      rw [hLHS, LinearMap.comp_apply, LinearMap.comp_apply]
      change U a 0 = eProd ((LinearMap.id.prodMap Φ.toLinearMap) (eProd.symm ((Bt 0).toBasis i)))
      rw [hsymm, LinearMap.prodMap_apply, LinearMap.id_apply, map_zero, heProd_inl a]
    | inr b =>
      have hBt_i : (Bt 0).toBasis i = F b 0 := by simp [Bt, B, hi]
      have hLHS : L_all.toLinearMap ((Bt 0).toBasis i) =
          tangentSpaceCast I (γ (0 + ℓ)) (γ 0) (F b (0 + ℓ)) := by
        change L_all ((Bt 0).toBasis i) = _
        rw [hL_basis i]
        simp [castT, B, hi]
      have hsymm : eProd.symm ((Bt 0).toBasis i) =
          (0, EuclideanSpace.basisFun (Fin r) ℝ b) := by
        apply eProd.injective
        rw [eProd.apply_symm_apply, hBt_i, heProd_inr b]
      rw [hLHS, LinearMap.comp_apply, LinearMap.comp_apply]
      change tangentSpaceCast I (γ (0 + ℓ)) (γ 0) (F b (0 + ℓ)) =
        eProd ((LinearMap.id.prodMap Φ.toLinearMap) (eProd.symm ((Bt 0).toBasis i)))
      rw [hsymm, LinearMap.prodMap_apply, LinearMap.id_apply]
      have hexp : ∀ y : EuclideanSpace ℝ (Fin r),
          eProd (0, y) = ∑ j : Fin r, y j • F j 0 := fun y ↦ by
        have hy : y = ∑ j : Fin r, y j • EuclideanSpace.basisFun (Fin r) ℝ j := by
          have := (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr y
          simpa [EuclideanSpace.basisFun_repr] using this.symm
        conv_lhs => rw [hy]
        rw [show ((0 : EuclideanSpace ℝ (Fin k)),
              ∑ j : Fin r, y j • EuclideanSpace.basisFun (Fin r) ℝ j) =
            ∑ j : Fin r, y j • ((0 : EuclideanSpace ℝ (Fin k)),
              EuclideanSpace.basisFun (Fin r) ℝ j) by
          ext <;> simp [Prod.fst_sum, Prod.snd_sum]]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, heProd_inr j]
      rw [hexp]
      have hb_sum : (∑ j : Fin r, (EuclideanSpace.basisFun (Fin r) ℝ b) j • F j (0 + ℓ)) =
          F b (0 + ℓ) := by
        rw [Finset.sum_eq_single b]
        · rw [EuclideanSpace.basisFun_apply]
          simp
        · intro j _ hjb
          rw [EuclideanSpace.basisFun_apply]
          simp [hjb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [← hb_sum]
      exact hΦ_hol 0 (EuclideanSpace.basisFun (Fin r) ℝ b)
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul] at hdet_all
  exact ⟨Φ, hdet_all, hΦ_hol⟩

section BoundarylessClosedTube

variable [I.Boundaryless] [T2Space M]

/-- **Descent of an equivariant normal exponential tube to an orientable open subset of a smooth
mapping torus**: given a smooth `ℓ`-periodic curve `γ` (`ℓ > 0`), a smooth `ℓ`-periodic unit
normal `N`, a smooth orthonormal frame `V` of `horDistribution I γ N`, and an orientation-preserving
linear isometry `Φ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)` satisfying
`tangentSpaceCast (∑ u_j V_j(t + ℓ)) = ∑ (Φ u)_j V_j(t)`, there exists an orientable open subset
`Ω` of `SmoothMappingTorus Φ.toContinuousLinearEquiv.toDiffeomorph` and an
`ImmersedHypersurfaceAlong` on `Ω` whose lifting curve `curveIn` is `ℓ`-periodic, with unit
normal `N`. -/
theorem exists_closed_mappingTorus_hypersurface
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ) (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {V : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hVs : ∀ j, IsSmoothSectionAlong I γ (V j))
    (hVo : ∀ t, Orthonormal ℝ (fun j ↦ V j t))
    (hVH : ∀ t j, V j t ∈ horDistribution I γ N t)
    (hm : 2 ≤ Module.finrank ℝ E)
    (Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)))
    (hΦ_det : LinearMap.det Φ.toLinearMap = 1)
    (hV_hol : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))),
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j, u j • V j (t + ℓ)) =
        ∑ j, (Φ u) j • V j t) :
    let k := Module.finrank ℝ E - 2
    let φ : EuclideanSpace ℝ (Fin k) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k) :=
      Φ.toContinuousLinearEquiv.toDiffeomorph
    ∃ (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ σ.unitNormalAlong = N := by
  intro k φ
  let σ₀ : TubeCoord k → M := fun p ↦ normalExpTube I M γ V (ℓ * p.1, p.2)
  have hσ₀_step (s : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
      σ₀ (s + 1, u) = σ₀ (s, Φ u) := by
    change normalExpTube I M γ V (ℓ * (s + 1), u) = normalExpTube I M γ V (ℓ * s, Φ u)
    have harg : ℓ * (s + 1) = ℓ * s + ℓ := by ring
    rw [harg]
    exact normalExpTube_eq_of_tangentSpaceCast (hγp (ℓ * s)) (hV_hol (ℓ * s) u)
  have hσ₀_zpow (n : ℤ) (s : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
      σ₀ (s + n, (φ ^ (-n)) u) = σ₀ (s, u) := by
    have hinv_step (r : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
        σ₀ (r + 1, (φ ^ (-1 : ℤ)) v) = σ₀ (r, v) := by
      rw [hσ₀_step r ((φ ^ (-1 : ℤ)) v)]
      congr 1
      refine Prod.ext rfl ?_
      exact Φ.apply_symm_apply v
    have hneg_step (r : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
        σ₀ (r - 1, φ v) = σ₀ (r, v) := by
      have h := hσ₀_step (r - 1) v
      rw [sub_add_cancel] at h
      exact h.symm
    induction n using Int.induction_on generalizing s u with
    | zero => simp
    | succ m ih =>
      have h1 : s + ((m : ℤ) + 1 : ℤ) = (s + (m : ℤ)) + 1 := by push_cast; ring
      have h2 : (φ ^ (-((m : ℤ) + 1 : ℤ))) u = (φ ^ (-1 : ℤ)) ((φ ^ (-(m : ℤ))) u) := by
        rw [neg_add, add_comm, zpow_add, Diffeomorph.mul_apply]
      rw [h1, h2, hinv_step, ih]
    | pred m ih =>
      have h1 : s + ((-(m : ℤ) - 1 : ℤ) : ℝ) = (s + ((-(m : ℤ) : ℤ) : ℝ)) - 1 := by push_cast; ring
      have h2 : (φ ^ (-(-(m : ℤ) - 1 : ℤ))) u = φ ((φ ^ (-(-(m : ℤ)))) u) := by
        have : -(-(m : ℤ) - 1) = 1 + (m : ℤ) := by ring
        rw [this, zpow_add, zpow_one, Diffeomorph.mul_apply]
        simp
      rw [h1, h2, hneg_step, ih]
  obtain ⟨W_open, hW0, σ_open, hσ_open_fun, _, _⟩ :=
    exists_immersedHypersurfaceAlong_normalExpTube hγ hN hVs hVo hVH hm
  have htube_ball : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) ℓ, ∀ u : EuclideanSpace ℝ (Fin k),
      ‖u‖ < δ → (t, u) ∈ W_open := by
    have hcomp : IsCompact ((Icc (0 : ℝ) ℓ) ×ˢ ({(0 : EuclideanSpace ℝ (Fin k))} : Set _)) :=
      isCompact_Icc.prod isCompact_singleton
    have hsub : (Icc (0 : ℝ) ℓ) ×ˢ ({(0 : EuclideanSpace ℝ (Fin k))} : Set _) ⊆ W_open := by
      rintro ⟨t, u⟩ ⟨_, hu⟩
      have hu0 : u = 0 := mem_singleton_iff.mp hu
      rw [hu0]
      exact hW0 t
    obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open W_open.isOpen hsub
    refine ⟨δ, hδ, fun t ht u hu ↦ hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨(t, 0), ⟨ht, mem_singleton 0⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    simpa [dist_zero_right] using hu
  obtain ⟨δ, hδ, hball_sub⟩ := htube_ball
  let Ω_set : Set (SmoothMappingTorus φ) :=
    Function.uncurry (SmoothMappingTorus.mk φ) ''
      (univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ)
  have hΩ_open : IsOpen Ω_set :=
    (SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk φ).isOpenMap _
      (isOpen_univ.prod Metric.isOpen_ball)
  let Ω : TopologicalSpace.Opens (SmoothMappingTorus φ) := ⟨Ω_set, hΩ_open⟩
  have hΩ_mem (s : ℝ) {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ < δ) :
      SmoothMappingTorus.mk φ s u ∈ Ω :=
    ⟨(s, u), ⟨mem_univ s, by simpa [Metric.mem_ball, dist_zero_right] using hu⟩, rfl⟩
  let oF : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) (Fin k) :=
    Manifold.Orientation.model (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.orientation (by simp)
  have hφ_pres (x : EuclideanSpace ℝ (Fin k)) :
      Manifold.Orientation.IsOrientationPreservingAt oF oF φ x :=
    Manifold.Orientation.isOrientationPreservingAt_of_det_pos oF Φ.toContinuousLinearEquiv
      (by
        change 0 < LinearMap.det Φ.toLinearMap
        rw [hΦ_det]
        exact zero_lt_one) x
  have hMT_orient : Orientable (tubeModel k) (SmoothMappingTorus φ) := by
    let oMT := SmoothMappingTorus.orientation φ oF hφ_pres
    have hdim_mt : Module.finrank ℝ (TubeCoord k) = 1 + k := finrank_tubeCoord k
    exact ⟨⟨oMT.reindex (finCongr hdim_mt.symm)⟩⟩
  have hΩ_orient : Orientable (tubeModel k) Ω := by
    obtain ⟨⟨oMT⟩⟩ := hMT_orient
    exact ⟨⟨oMT.restrict Ω⟩⟩
  let f_cover : SmoothMappingTorus.Cover φ → M :=
    fun z ↦ σ₀ ((SmoothMappingTorus.Cover.ofProd φ).symm z)
  have hf_inv (n : Multiplicative ℤ) (z : SmoothMappingTorus.Cover φ) :
      f_cover (n • z) = f_cover z := by
    dsimp only [f_cover]
    rw [SmoothMappingTorus.Cover.ofProd_symm_smul]
    exact hσ₀_zpow n.toAdd _ _
  let f_desc : SmoothMappingTorus φ → M := MulAction.orbitRelQuotientLift f_cover hf_inv
  have hf_desc_mk (s : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
      f_desc (SmoothMappingTorus.mk φ s u) = σ₀ (s, u) := by
    rw [SmoothMappingTorus.mk_def]
    exact (MulAction.orbitRelQuotientLift_mk _).trans
      (by simp [f_cover])
  have hσ₀_smooth_ball : ∀ s : ℝ, ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ,
      ContMDiffAt (tubeModel k) I ∞ σ₀ (s, u) ∧
        Function.Injective (mfderiv (tubeModel k) I σ₀ (s, u)) := by
    intro s u hu
    let m : ℤ := ⌊s⌋
    let s' : ℝ := s - (m : ℝ)
    let u' : EuclideanSpace ℝ (Fin k) := (φ ^ m) u
    have hs'_Icc : ℓ * s' ∈ Icc (0 : ℝ) ℓ := by
      have h0 : 0 ≤ s' := sub_nonneg.mpr (Int.floor_le s)
      have h1 : s' ≤ 1 := by linarith [Int.lt_floor_add_one s]
      exact ⟨mul_nonneg hℓ.le h0, by nlinarith⟩
    have hu'_norm : ‖u'‖ < δ := by
      have hnorm : ∀ n : ℤ, ∀ v : EuclideanSpace ℝ (Fin k), ‖(φ ^ n) v‖ = ‖v‖ := by
        intro n
        induction n using Int.induction_on with
        | zero => intro v; simp
        | succ a ih =>
          intro v
          have : (φ ^ ((a : ℤ) + 1)) v = φ ((φ ^ (a : ℤ)) v) := by
            rw [add_comm, zpow_add, zpow_one, Diffeomorph.mul_apply]
          rw [this]
          exact (Φ.norm_map _).trans (ih v)
        | pred a ih =>
          intro v
          have : (φ ^ (-(a : ℤ) - 1)) v = φ.symm ((φ ^ (-(a : ℤ))) v) := by
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Diffeomorph.mul_apply]
            rfl
          rw [this]
          exact (Φ.symm.norm_map _).trans (ih v)
      rw [hnorm m u]
      simpa [Metric.mem_ball, dist_zero_right] using hu
    have hmemW : (ℓ * s', u') ∈ W_open := hball_sub (ℓ * s') hs'_Icc u' hu'_norm
    let T_map : TubeCoord k → TubeCoord k := fun p ↦ (ℓ * (p.1 - (m : ℝ)), (φ ^ m) p.2)
    let T_inv : TubeCoord k → TubeCoord k := fun p ↦ (p.1 / ℓ + (m : ℝ), (φ ^ (-m)) p.2)
    let T_diffeo : TubeCoord k ≃ₘ⟮tubeModel k, tubeModel k⟯ TubeCoord k :=
      { toFun := T_map
        invFun := T_inv
        left_inv := fun p ↦ by
          refine Prod.ext ?_ ?_
          · dsimp [T_map, T_inv]; field_simp [hℓ.ne']; ring
          · change (φ ^ (-m)) ((φ ^ m) p.2) = p.2
            rw [← Diffeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        right_inv := fun p ↦ by
          refine Prod.ext ?_ ?_
          · dsimp [T_map, T_inv]; field_simp [hℓ.ne']; ring
          · change (φ ^ m) ((φ ^ (-m)) p.2) = p.2
            rw [← Diffeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
        contMDiff_toFun :=
          ((contMDiff_const.mul (contMDiff_fst.sub contMDiff_const)).prodMk
            ((φ ^ m).contMDiff.comp contMDiff_snd))
        contMDiff_invFun :=
          (((contMDiff_fst.div_const ℓ).add contMDiff_const).prodMk
            ((φ ^ (-m)).contMDiff.comp contMDiff_snd)) }
    have hσ₀_eq : σ₀ = (normalExpTube I M γ V) ∘ T_diffeo := funext fun p ↦ by
      have h1 : σ₀ p = σ₀ (p.1 - (m : ℝ) + (m : ℝ), (φ ^ (-m)) ((φ ^ m) p.2)) := by
        congr 1
        refine Prod.ext (by ring) ?_
        change p.2 = (φ ^ (-m)) ((φ ^ m) p.2)
        rw [← Diffeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
      rw [h1, hσ₀_zpow m (p.1 - (m : ℝ)) ((φ ^ m) p.2)]
      rfl
    have hσ_open_at : ContMDiffAt (tubeModel k) I ∞ (normalExpTube I M γ V) (T_diffeo (s, u)) := by
      have hsub_val := isLocalDiffeomorph_subtype_val (I := tubeModel k) (n := ∞) (U := W_open)
        ⟨T_diffeo (s, u), hmemW⟩
      have hsm_comp : ContMDiffAt (tubeModel k) I ∞
          ((normalExpTube I M γ V) ∘ (Subtype.val : W_open → TubeCoord k))
          ⟨T_diffeo (s, u), hmemW⟩ := by
        rw [← hσ_open_fun]
        exact σ_open.contMDiff_toFun.contMDiffAt
      exact (hsub_val.contMDiffAt_comp_iff le_rfl).mp hsm_comp
    have hinj_open : Function.Injective (mfderiv (tubeModel k) I (normalExpTube I M γ V)
        (T_diffeo (s, u))) := by
      let yW : W_open := ⟨T_diffeo (s, u), hmemW⟩
      have hsub_val := isLocalDiffeomorph_subtype_val (I := tubeModel k) (n := ∞) (U := W_open) yW
      have hinj_c : Function.Injective (mfderiv (tubeModel k) I
          ((normalExpTube I M γ V) ∘ (Subtype.val : W_open → TubeCoord k)) yW) := by
        rw [← hσ_open_fun]
        exact σ_open.injective_mfderiv yW
      have hcomp_d := mfderiv_comp (I := tubeModel k) (I' := tubeModel k) (I'' := I) yW
        (hσ_open_at.mdifferentiableAt (by simp))
        (hsub_val.contMDiffAt.mdifferentiableAt (by simp))
      obtain ⟨e, he⟩ := hsub_val.isInvertible_mfderiv (by simp)
      intro v₁ v₂ hv
      have h1 : mfderiv (tubeModel k) I
          ((normalExpTube I M γ V) ∘ (Subtype.val : W_open → TubeCoord k)) yW (e.symm v₁) =
          mfderiv (tubeModel k) I
          ((normalExpTube I M γ V) ∘ (Subtype.val : W_open → TubeCoord k)) yW (e.symm v₂) := by
        rw [hcomp_d]
        change mfderiv (tubeModel k) I (normalExpTube I M γ V) (T_diffeo (s, u))
            (mfderiv (tubeModel k) (tubeModel k) Subtype.val yW (e.symm v₁)) =
          mfderiv (tubeModel k) I (normalExpTube I M γ V) (T_diffeo (s, u))
            (mfderiv (tubeModel k) (tubeModel k) Subtype.val yW (e.symm v₂))
        rw [← he]
        simpa using hv
      exact e.symm.injective (hinj_c h1)
    refine ⟨?_, ?_⟩
    · rw [hσ₀_eq]
      exact hσ_open_at.comp (s, u) T_diffeo.contMDiff.contMDiffAt
    · rw [hσ₀_eq, mfderiv_comp (s, u) (hσ_open_at.mdifferentiableAt (by simp))
        (T_diffeo.contMDiff.mdifferentiable (by simp) (s, u))]
      obtain ⟨e, he⟩ := T_diffeo.isInvertible_mfderiv (x := (s, u)) (by simp)
      exact hinj_open.comp (he ▸ e.injective)
  have hf_desc_at (x : Ω) :
      ContMDiffAt (tubeModel k) I ∞ f_desc x.1 ∧
        Function.Injective (mfderiv (tubeModel k) I f_desc x.1) := by
    obtain ⟨⟨s, u⟩, ⟨_, hu⟩, hx⟩ := x.2
    have hmk : SmoothMappingTorus.mk φ s u = x.1 := hx
    have hq_ld := SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞) φ (s, u)
    have hcomp_eq : f_desc ∘ Function.uncurry (SmoothMappingTorus.mk φ) = σ₀ :=
      funext fun p ↦ hf_desc_mk p.1 p.2
    obtain ⟨hsm_s, hinj_s⟩ := hσ₀_smooth_ball s u hu
    have hsm_x : ContMDiffAt (tubeModel k) I ∞ f_desc (SmoothMappingTorus.mk φ s u) := by
      apply (hq_ld.contMDiffAt_comp_iff le_rfl).mp
      rwa [hcomp_eq]
    have hinj_x : Function.Injective (mfderiv (tubeModel k) I f_desc
        (SmoothMappingTorus.mk φ s u)) := by
      have hmf := mfderiv_comp (s, u) (hsm_x.mdifferentiableAt (by simp))
        (hq_ld.contMDiffAt.mdifferentiableAt (by simp))
      obtain ⟨e, he⟩ := hq_ld.isInvertible_mfderiv (by simp)
      intro v₁ v₂ hv
      have h1 : mfderiv (tubeModel k) I (f_desc ∘ Function.uncurry (SmoothMappingTorus.mk φ))
          (s, u) (e.symm v₁) =
          mfderiv (tubeModel k) I (f_desc ∘ Function.uncurry (SmoothMappingTorus.mk φ))
          (s, u) (e.symm v₂) := by
        have he1 : e (e.symm v₁) = v₁ := e.apply_symm_apply v₁
        have he2 : e (e.symm v₂) = v₂ := e.apply_symm_apply v₂
        rw [hmf]
        change mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s u)
            (mfderiv (tubeModel k) (tubeModel k) (Function.uncurry (SmoothMappingTorus.mk φ))
              (s, u) (e.symm v₁)) =
          mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s u)
            (mfderiv (tubeModel k) (tubeModel k) (Function.uncurry (SmoothMappingTorus.mk φ))
              (s, u) (e.symm v₂))
        rw [← he]
        change mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s u) (e (e.symm v₁)) =
          mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s u) (e (e.symm v₂))
        rw [he1, he2]
        exact hv
      rw [hcomp_eq] at h1
      exact e.symm.injective (hinj_s h1)
    exact ⟨hmk ▸ hsm_x, hmk ▸ hinj_x⟩
  have hfΩ_smooth :
      ContMDiff (tubeModel k) I ∞ (f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) :=
    fun x ↦ (hf_desc_at x).1.comp x contMDiff_subtype_val.contMDiffAt
  have hfΩ_inj (x : Ω) :
      Function.Injective (mfderiv (tubeModel k) I
        (f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) x) := by
    have hld := isLocalDiffeomorph_subtype_val (I := tubeModel k) (n := ∞) (U := Ω) x
    rw [mfderiv_comp x ((hf_desc_at x).1.mdifferentiableAt (by simp))
      (hld.contMDiffAt.mdifferentiableAt (by simp))]
    obtain ⟨e, he⟩ := hld.isInvertible_mfderiv (by simp)
    exact (hf_desc_at x).2.comp (he ▸ e.injective)
  let curveIn : ℝ → Ω := fun t ↦
    ⟨SmoothMappingTorus.mk φ (t / ℓ) 0, hΩ_mem (t / ℓ) (by simp [hδ])⟩
  have hcurveIn_smooth : ContMDiff 𝓘(ℝ, ℝ) (tubeModel k) ∞ curveIn :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff Ω curveIn).mp <|
      (SmoothMappingTorus.contMDiff_uncurry_mk (n := ∞) φ).comp
        ((contMDiff_id.div_const ℓ).prodMk contMDiff_const)
  have hcurveIn_per : Function.Periodic curveIn ℓ := fun t ↦ Subtype.ext <| by
    dsimp only [curveIn]
    have hdiv : (t + ℓ) / ℓ = t / ℓ + 1 := by field_simp [hℓ.ne']
    rw [hdiv, SmoothMappingTorus.mk_add_one]
    congr 1
    exact map_zero Φ
  have hcomp_curve : (f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) ∘ curveIn = γ :=
    funext fun t ↦ by
      change f_desc (SmoothMappingTorus.mk φ (t / ℓ) 0) = γ t
      rw [hf_desc_mk]
      change normalExpTube I M γ V (ℓ * (t / ℓ), 0) = γ t
      rw [mul_div_cancel₀ t hℓ.ne', normalExpTube_zero]
  have hdim : Module.finrank ℝ (TubeCoord k) + 1 = Module.finrank ℝ E := by
    rw [finrank_tubeCoord k]
    omega
  refine ⟨Ω, hΩ_orient,
    { toFun := f_desc ∘ Subtype.val
      contMDiff_toFun := hfΩ_smooth
      injective_mfderiv := hfΩ_inj
      finrank_add_one := hdim
      curveIn := curveIn
      contMDiff_curveIn := hcurveIn_smooth
      comp_curveIn := hcomp_curve
      unitNormalAlong := N
      smooth_unitNormalAlong := hN.smooth
      norm_unitNormalAlong := hN.norm_eq_one
      inner_unitNormalAlong_mfderiv := fun t v ↦ ?_ },
    hcurveIn_per, rfl⟩
  let x : Ω := curveIn t
  let s₀ : ℝ := t / ℓ
  have hld_sub := isLocalDiffeomorph_subtype_val (I := tubeModel k) (n := ∞) (U := Ω) x
  have hld_mk := SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞) φ (s₀, 0)
  obtain ⟨e_mk, he_mk⟩ := hld_mk.isInvertible_mfderiv (by simp)
  let w_mt : TangentSpace (tubeModel k) (SmoothMappingTorus.mk φ s₀ 0) :=
    mfderiv (tubeModel k) (tubeModel k) (Subtype.val : Ω → SmoothMappingTorus φ) x v
  let w_cov : TubeCoord k := e_mk.symm w_mt
  have hcomp_sub :
      mfderiv (tubeModel k) I (f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) x v =
        mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s₀ 0) w_mt := by
    have hc := mfderiv_comp x ((hf_desc_at x).1.mdifferentiableAt (by simp))
      (hld_sub.contMDiffAt.mdifferentiableAt (by simp))
    exact congrArg (fun L ↦ L v) hc
  have hcomp_mk :
      mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s₀ 0) w_mt =
        mfderiv (tubeModel k) I σ₀ (s₀, 0) w_cov := by
    have hcomp_eq : f_desc ∘ Function.uncurry (SmoothMappingTorus.mk φ) = σ₀ :=
      funext fun p ↦ hf_desc_mk p.1 p.2
    have hc := mfderiv_comp (s₀, (0 : EuclideanSpace ℝ (Fin k)))
      ((hf_desc_at x).1.mdifferentiableAt (by simp))
      (hld_mk.contMDiffAt.mdifferentiableAt (by simp))
    have hv_eq := congrArg (fun L ↦ L w_cov) hc
    have hv1 : mfderiv (tubeModel k) I (f_desc ∘ Function.uncurry (SmoothMappingTorus.mk φ))
        (s₀, 0) w_cov =
        mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s₀ 0) w_mt := by
      have he_mt : e_mk (e_mk.symm w_mt) = w_mt := e_mk.apply_symm_apply w_mt
      rw [hv_eq]
      change mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s₀ 0)
          (mfderiv (tubeModel k) (tubeModel k) (Function.uncurry (SmoothMappingTorus.mk φ))
            (s₀, 0) w_cov) = _
      rw [← he_mk]
      change mfderiv (tubeModel k) I f_desc (SmoothMappingTorus.mk φ s₀ 0)
          (e_mk (e_mk.symm w_mt)) = _
      rw [he_mt]
    rw [← hv1, hcomp_eq]
  let scale : TubeCoord k → TubeCoord k := fun p ↦ (ℓ * p.1, p.2)
  have hscale_md : MDifferentiableAt (tubeModel k) (tubeModel k) scale (s₀, 0) :=
    ((contMDiff_const (n := ∞).mul (contMDiff_fst (n := ∞))).prodMk
      (contMDiff_snd (n := ∞))).mdifferentiable (by simp) (s₀, 0)
  have hσ_md : MDifferentiableAt (tubeModel k) I (normalExpTube I M γ V) (t, 0) :=
    ((contMDiffOn_normalExpTube hγ.contMDiff hVs (t, 0) (zero_mem_expTubeDomain γ V t)).contMDiffAt
      ((isOpen_expTubeDomain hγ.contMDiff hVs).mem_nhds
        (zero_mem_expTubeDomain γ V t))).mdifferentiableAt (by simp)
  have hscale_pt : scale (s₀, 0) = (t, 0) := by
    ext
    · exact mul_div_cancel₀ t hℓ.ne'
    · rfl
  let δ : TubeCoord k := (ℓ * w_cov.1, w_cov.2)
  have hcomp_scale :
      HEq (mfderiv (tubeModel k) I σ₀ (s₀, 0) w_cov)
        (mfderiv (tubeModel k) I (normalExpTube I M γ V) (t, 0) δ) := by
    have hσ₀_eq : σ₀ = (normalExpTube I M γ V) ∘ scale := rfl
    have hc := mfderiv_comp (s₀, (0 : EuclideanSpace ℝ (Fin k))) (hscale_pt.symm ▸ hσ_md) hscale_md
    have hscale_hd : HasMFDerivAt (tubeModel k) (tubeModel k) scale (s₀, 0)
        ((ℓ • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).prod
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k)))) :=
      (((hasFDerivAt_fst (𝕜 := ℝ)).const_mul ℓ).prodMk (hasFDerivAt_snd (𝕜 := ℝ))).hasMFDerivAt
    have hsc_apply : mfderiv (tubeModel k) (tubeModel k) scale (s₀, 0) w_cov = δ := by
      rw [hscale_hd.mfderiv]
      change ((ℓ • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k)))) w_cov = δ
      ext
      · simp [δ]
      · simp [δ]
    have hval1 : mfderiv (tubeModel k) I σ₀ (s₀, 0) w_cov =
        mfderiv (tubeModel k) I (normalExpTube I M γ V) (scale (s₀, 0)) δ := by
      rw [hσ₀_eq, hc]
      change mfderiv (tubeModel k) I (normalExpTube I M γ V) (scale (s₀, 0))
        (mfderiv (tubeModel k) (tubeModel k) scale (s₀, 0) w_cov) = _
      rw [hsc_apply]
    have hcast : ∀ (p : TubeCoord k), p = (t, (0 : EuclideanSpace ℝ (Fin k))) →
        HEq (mfderiv (tubeModel k) I (normalExpTube I M γ V) p δ)
          (mfderiv (tubeModel k) I (normalExpTube I M γ V) (t, 0) δ) := by
      rintro p rfl; exact HEq.rfl
    exact (heq_of_eq hval1).trans (hcast _ hscale_pt)
  have hpt_x : (f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) x = γ t :=
    congrFun hcomp_curve t
  have hval_cast :
      tangentSpaceCast I ((f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) x) (γ t)
        (mfderiv (tubeModel k) I (f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) x v) =
        δ.1 • curveVelocity I γ t + ∑ j : Fin k, δ.2 j • V j t := by
    have hheq :
        HEq (mfderiv (tubeModel k) I (f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) x v)
          (δ.1 • curveVelocity I γ t + ∑ j : Fin k, δ.2 j • V j t) := by
      rw [hcomp_sub, hcomp_mk]
      exact hcomp_scale.trans (heq_of_eq (mfderiv_normalExpTube_apply_zero hγ.contMDiff hVs t δ))
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast hpt_x _).trans hheq)
  change ⟪N t, tangentSpaceCast I ((f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) x) (γ t)
      (mfderiv (tubeModel k) I (f_desc ∘ (Subtype.val : Ω → SmoothMappingTorus φ)) x v)⟫_ℝ = 0
  rw [hval_cast, inner_add_right, real_inner_smul_right, inner_sum,
    hN.inner_curveVelocity t, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [real_inner_smul_right, ((mem_horDistribution_iff).mp (hVH t j)).2, mul_zero]

end BoundarylessClosedTube

end ClosedTubeDescent

section HolonomySplit

/-- **Splitting an orientation-reversing orthogonal holonomy**: if a linear isometry equivalence
`Φ : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)` has determinant `-1`, then `1 ≤ r`
and there exist a unit `(-1)`-eigenvector `u₀` of `Φ` and an orthonormal basis `u_tail` of `u₀^⊥`
on which `Φ` acts by a linear isometry equivalence `Ψ` of determinant `+1`. -/
theorem exists_holonomy_split_of_det_neg_one {r : ℕ}
    (Φ : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (hdet : LinearMap.det Φ.toLinearMap = -1) :
    1 ≤ r ∧
    ∃ (u₀ : EuclideanSpace ℝ (Fin r))
      (u_tail : Fin (r - 1) → EuclideanSpace ℝ (Fin r))
      (Ψ : EuclideanSpace ℝ (Fin (r - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r - 1))),
      ‖u₀‖ = 1 ∧
      (∀ j, ‖u_tail j‖ = 1) ∧
      (∀ j, ⟪u₀, u_tail j⟫_ℝ = 0) ∧
      Orthonormal ℝ u_tail ∧
      Φ u₀ = -u₀ ∧
      (∀ v : EuclideanSpace ℝ (Fin (r - 1)),
        Φ (∑ j : Fin (r - 1), v j • u_tail j) = ∑ i : Fin (r - 1), (Ψ v) i • u_tail i) ∧
      LinearMap.det Ψ.toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  have hr_pos : 1 ≤ r := by
    by_contra hr
    have : IsEmpty (Fin r) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    have h1 : LinearMap.det Φ.toLinearMap = 1 := by
      rw [← LinearMap.det_toMatrix b Φ.toLinearMap]
      exact Matrix.det_isEmpty
    rw [h1] at hdet
    norm_num at hdet
  let A := LinearMap.toMatrix b b Φ.toLinearMap
  have hAA : A.transpose * A = 1 := toMatrix_transpose_mul_self Φ
  have hAdet : A.det = -1 := by
    rw [← hdet]
    exact LinearMap.det_toMatrix b Φ.toLinearMap
  have hA_eq : A.transpose * (A + 1) = (A + 1).transpose := by
    rw [Matrix.mul_add, Matrix.mul_one, hAA, Matrix.transpose_add, Matrix.transpose_one, add_comm]
  have hdet_add_mat : (A + 1).det = 0 := by
    have h1 := congrArg Matrix.det hA_eq
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, hAdet] at h1
    linarith
  have hdet_add : LinearMap.det (Φ.toLinearMap + LinearMap.id) = 0 := by
    rw [← LinearMap.det_toMatrix b (Φ.toLinearMap + LinearMap.id), map_add,
      LinearMap.toMatrix_id b]
    exact hdet_add_mat
  have hker_ne : LinearMap.ker (Φ.toLinearMap + LinearMap.id) ≠ ⊥ := by
    intro hker
    have hunit : IsUnit (Φ.toLinearMap + LinearMap.id) :=
      (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
    have hunit_det : IsUnit (LinearMap.det (Φ.toLinearMap + LinearMap.id)) :=
      (LinearMap.isUnit_iff_isUnit_det _).mp hunit
    rw [hdet_add] at hunit_det
    exact not_isUnit_zero hunit_det
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_neg : Φ w = -w := by
    have hadd : Φ w + w = 0 := hw_mem
    exact eq_neg_of_add_eq_zero_left hadd
  let u₀ : EuclideanSpace ℝ (Fin r) := ‖w‖⁻¹ • w
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
  have hΦ_u₀ : Φ u₀ = -u₀ := by
    change Φ (‖w‖⁻¹ • w) = -(‖w‖⁻¹ • w)
    rw [map_smul, hw_neg, smul_neg]
  let S_span : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ {u₀}
  let S_perp : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := S_spanᗮ
  have hdim_span : Module.finrank ℝ S_span = 1 := finrank_span_singleton hu₀_ne
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal S_span
  have hdim_E : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  have hdim_perp : Module.finrank ℝ S_perp = r - 1 := by
    change Module.finrank ℝ S_spanᗮ = r - 1
    omega
  let b_tail : OrthonormalBasis (Fin (r - 1)) ℝ S_perp :=
    (stdOrthonormalBasis ℝ S_perp).reindex (finCongr hdim_perp)
  let u_tail : Fin (r - 1) → EuclideanSpace ℝ (Fin r) :=
    fun j ↦ (b_tail j : EuclideanSpace ℝ (Fin r))
  have hu_tail_orth_u₀ (j : Fin (r - 1)) : ⟪u₀, u_tail j⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal S_span (u_tail j)).mp (b_tail j).2 u₀
      (Submodule.subset_span (Set.mem_singleton u₀))
  have hu_tail_ortho : Orthonormal ℝ u_tail :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      simpa [u_tail] using orthonormal_iff_ite.mp b_tail.orthonormal i j
  have hu_tail_norm (j : Fin (r - 1)) : ‖u_tail j‖ = 1 := hu_tail_ortho.1 j
  have hΦ_mem {v : EuclideanSpace ℝ (Fin r)} (hv : v ∈ S_perp) : Φ v ∈ S_perp := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [real_inner_smul_left]
    have h0 : ⟪u₀, Φ v⟫_ℝ = 0 := by
      calc ⟪u₀, Φ v⟫_ℝ = ⟪-Φ u₀, Φ v⟫_ℝ := by rw [hΦ_u₀, neg_neg]
        _ = -⟪Φ u₀, Φ v⟫_ℝ := inner_neg_left _ _
        _ = -⟪u₀, v⟫_ℝ := by rw [Φ.inner_map_map]
        _ = 0 := by
          rw [(Submodule.mem_orthogonal S_span v).mp hv u₀
            (Submodule.subset_span (Set.mem_singleton u₀)), neg_zero]
    rw [h0, mul_zero]
  have hΦ_symm_mem {v : EuclideanSpace ℝ (Fin r)} (hv : v ∈ S_perp) : Φ.symm v ∈ S_perp := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [real_inner_smul_left]
    have h0 : ⟪u₀, Φ.symm v⟫_ℝ = 0 := by
      calc ⟪u₀, Φ.symm v⟫_ℝ = ⟪Φ u₀, Φ (Φ.symm v)⟫_ℝ := (Φ.inner_map_map u₀ (Φ.symm v)).symm
        _ = ⟪-u₀, v⟫_ℝ := by rw [hΦ_u₀, Φ.apply_symm_apply]
        _ = -⟪u₀, v⟫_ℝ := inner_neg_left _ _
        _ = 0 := by
          rw [(Submodule.mem_orthogonal S_span v).mp hv u₀
            (Submodule.subset_span (Set.mem_singleton u₀)), neg_zero]
    rw [h0, mul_zero]
  let Φ_perp : S_perp ≃ₗᵢ[ℝ] S_perp :=
    { toLinearEquiv :=
        { toFun := fun v ↦ ⟨Φ v.1, hΦ_mem v.2⟩
          invFun := fun v ↦ ⟨Φ.symm v.1, hΦ_symm_mem v.2⟩
          left_inv := fun v ↦ Subtype.ext (Φ.symm_apply_apply v.1)
          right_inv := fun v ↦ Subtype.ext (Φ.apply_symm_apply v.1)
          map_add' := fun u v ↦ Subtype.ext (Φ.map_add u.1 v.1)
          map_smul' := fun c u ↦ Subtype.ext (Φ.map_smul c u.1) }
      norm_map' := fun v ↦ Φ.norm_map v.1 }
  let Ψ : EuclideanSpace ℝ (Fin (r - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r - 1)) :=
    b_tail.repr.symm.trans (Φ_perp.trans b_tail.repr)
  have hrepr_symm (v : EuclideanSpace ℝ (Fin (r - 1))) :
      b_tail.repr.symm v = ∑ j : Fin (r - 1), v j • b_tail j := by
    simpa [LinearIsometryEquiv.apply_symm_apply] using
      (b_tail.sum_repr (b_tail.repr.symm v)).symm
  have hΨ_act (v : EuclideanSpace ℝ (Fin (r - 1))) :
      Φ (∑ j : Fin (r - 1), v j • u_tail j) = ∑ i : Fin (r - 1), (Ψ v) i • u_tail i := by
    have hLHS : (∑ j : Fin (r - 1), v j • u_tail j) =
        (b_tail.repr.symm v : EuclideanSpace ℝ (Fin r)) := by
      rw [hrepr_symm v, Submodule.coe_sum]
      rfl
    have hRHS : (∑ i : Fin (r - 1), (Ψ v) i • u_tail i) =
        (Φ_perp (b_tail.repr.symm v) : EuclideanSpace ℝ (Fin r)) := by
      have hsum : (∑ i : Fin (r - 1), (Ψ v) i • b_tail i) = Φ_perp (b_tail.repr.symm v) := by
        simpa [Ψ] using b_tail.sum_repr (Φ_perp (b_tail.repr.symm v))
      rw [← hsum, Submodule.coe_sum]
      rfl
    rw [hLHS, hRHS]
    rfl
  let u_full : Fin 1 ⊕ Fin (r - 1) → EuclideanSpace ℝ (Fin r) :=
    Sum.elim (fun _ ↦ u₀) u_tail
  have hu_full_o : Orthonormal ℝ u_full := by
    rw [orthonormal_iff_ite]
    rintro (a | i) (a' | j)
    · have ha : a = a' := Subsingleton.elim a a'
      subst ha
      simp [u_full, hu₀_norm]
    · simp [u_full, hu_tail_orth_u₀ j]
    · simp [u_full, real_inner_comm, hu_tail_orth_u₀ i]
    · have hij : (Sum.inr i : Fin 1 ⊕ Fin (r - 1)) = Sum.inr j ↔ i = j :=
        Sum.inr_injective.eq_iff
      simpa [u_full, hij] using orthonormal_iff_ite.mp hu_tail_ortho i j
  have hcard_full : Fintype.card (Fin 1 ⊕ Fin (r - 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim_E]
    omega
  let b_full : OrthonormalBasis (Fin 1 ⊕ Fin (r - 1)) ℝ (EuclideanSpace ℝ (Fin r)) :=
    OrthonormalBasis.mk hu_full_o
      (hu_full_o.linearIndependent.span_eq_top_of_card_eq_finrank' hcard_full).ge
  let bProd : Module.Basis (Fin 1 ⊕ Fin (r - 1)) ℝ (ℝ × EuclideanSpace ℝ (Fin (r - 1))) :=
    (Module.Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin (r - 1)) ℝ).toBasis
  let e : (ℝ × EuclideanSpace ℝ (Fin (r - 1))) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    bProd.equiv b_full.toBasis (Equiv.refl _)
  have he_inl : e (1, 0) = u₀ := by
    have h0 : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (r - 1)))) = bProd (Sum.inl 0) := by
      simp [bProd, Module.Basis.prod_apply]
    rw [h0]
    simp [e, b_full, u_full]
  have he_inr (j : Fin (r - 1)) :
      e (0, EuclideanSpace.basisFun (Fin (r - 1)) ℝ j) = u_tail j := by
    have h0 : ((0 : ℝ), EuclideanSpace.basisFun (Fin (r - 1)) ℝ j) = bProd (Sum.inr j) := by
      simp [bProd, Module.Basis.prod_apply]
    rw [h0]
    simp [e, b_full, u_full]
  have he_inr_vec (y : EuclideanSpace ℝ (Fin (r - 1))) :
      e (0, y) = ∑ j : Fin (r - 1), y j • u_tail j := by
    have hy : y = ∑ j : Fin (r - 1), y j • EuclideanSpace.basisFun (Fin (r - 1)) ℝ j := by
      have := (EuclideanSpace.basisFun (Fin (r - 1)) ℝ).sum_repr y
      simpa [EuclideanSpace.basisFun_repr] using this.symm
    conv_lhs => rw [hy]
    rw [show ((0 : ℝ), ∑ j : Fin (r - 1), y j • EuclideanSpace.basisFun (Fin (r - 1)) ℝ j) =
        ∑ j : Fin (r - 1), y j • ((0 : ℝ), EuclideanSpace.basisFun (Fin (r - 1)) ℝ j) by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, he_inr j]
  have hΦ_conj : Φ.toLinearMap =
      e.toLinearMap ∘ₗ
        ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap Ψ.toLinearMap) ∘ₗ e.symm.toLinearMap := by
    apply b_full.toBasis.ext
    rintro (a | j)
    · have hb_a : b_full.toBasis (Sum.inl a) = u₀ := by simp [b_full, u_full]
      have hsymm : e.symm u₀ = (1, 0) := by
        apply e.injective
        rw [e.apply_symm_apply, he_inl]
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      change Φ (b_full.toBasis (Sum.inl a)) =
        e (((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap Ψ.toLinearMap)
          (e.symm (b_full.toBasis (Sum.inl a))))
      rw [hb_a, hsymm, LinearMap.prodMap_apply, LinearMap.neg_apply, LinearMap.id_apply,
        map_zero,
        show ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin (r - 1)))) = -((1 : ℝ), 0) by ext <;> simp,
        map_neg, he_inl, hΦ_u₀]
    · have hb_j : b_full.toBasis (Sum.inr j) = u_tail j := by simp [b_full, u_full]
      have hsymm : e.symm (u_tail j) =
          (0, EuclideanSpace.basisFun (Fin (r - 1)) ℝ j) := by
        apply e.injective
        rw [e.apply_symm_apply, he_inr j]
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      change Φ (b_full.toBasis (Sum.inr j)) =
        e (((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap Ψ.toLinearMap)
          (e.symm (b_full.toBasis (Sum.inr j))))
      rw [hb_j, hsymm, LinearMap.prodMap_apply, LinearMap.neg_apply, LinearMap.id_apply, neg_zero,
        he_inr_vec]
      change Φ (u_tail j) =
        ∑ i : Fin (r - 1), (Ψ (EuclideanSpace.basisFun (Fin (r - 1)) ℝ j)) i • u_tail i
      rw [← hΨ_act (EuclideanSpace.basisFun (Fin (r - 1)) ℝ j)]
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [EuclideanSpace.basisFun_apply]; simp
      · intro i _ hij; rw [EuclideanSpace.basisFun_apply]; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have hΨ_det : LinearMap.det Ψ.toLinearMap = 1 := by
    have hdet_conj := congrArg LinearMap.det hΦ_conj
    rw [LinearMap.det_conj, LinearMap.det_prodMap, hdet] at hdet_conj
    have hdet_neg : LinearMap.det (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) = -1 := by
      rw [show (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) = (-1 : ℝ) • LinearMap.id by ext; simp,
        LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
    rw [hdet_neg] at hdet_conj
    linarith
  exact ⟨hr_pos, u₀, u_tail, Ψ, hu₀_norm, hu_tail_norm, hu_tail_orth_u₀, hu_tail_ortho,
    hΦ_u₀, hΨ_act, hΨ_det⟩

end HolonomySplit

end Papers.arxiv_2308_12684
