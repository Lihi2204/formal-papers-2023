module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09660.BoundaryElimination
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.GlobalInterpolation

/-!
# Global HCT Macro-Element Mesh, Conforming Subspaces, and Edge-Compatible Gluing

This module constructs the global Hsieh–Clough–Tocher (HCT) macro-triangulation
$\mathcal{T}_h^{\mathrm{HCT}}$ and the global conforming $C^0(\overline{\Omega}) \cap H^1_0(\Omega)$
HCT finite element space on any $(\sigma, Q)$-conforming planar triangulation
`hmesh : IsConformingMesh Ω mesh σ Q` (`arXiv:2309.09660`, Sections 1–2):

1. **Global HCT macro-triangulation**: `globalHctMesh`, `isConformingMesh_globalHctMesh`, and
   `simplexMeshDiam_globalHctMesh_le`.
2. **Global homogeneous-Dirichlet HCT space and embeddings**: `globalHctZeroSpace`,
   `globalHctZeroToW1p`, `globalHctZeroToW1p0` (injective into $W^{1,2}_0(\Omega)$), and
   `globalHctZeroToL2` (isometric into $L^2(\Omega)$).
3. **Elementwise restriction and Lagrange inclusion**: `globalHctZeroRestrict` restricting global
   HCT functions to `hctLocalSpace K k`, `pressureGradInner_globalHctZero_eq_sum`, and the
   canonical inclusion `lagrangeZeroToGlobalHctZero` from standard $P_k$ Lagrange finite elements
   into `globalHctZeroSpace`.
4. **Vertex-fan and edge-compatible gluing (`globalHctZeroOfLocalFamily`)**: any family of local
   HCT functions vanishing on boundary facets and agreeing `μHE[1]`-a.e. across shared interior
   edges agrees identically at every shared point (including interior and boundary fan vertices)
   and glues into a unique global element of `globalHctZeroSpace`.

## Main declarations

* `globalHctMesh`, `isConformingMesh_globalHctMesh`, `simplexMeshDiam_globalHctMesh_le`.
* `globalHctZeroSpace`, `globalHctZeroToW1p`, `globalHctZeroToW1p0`,
  `globalHctZeroToW1p0_injective`, `globalHctZeroToL2`, `norm_globalHctZeroToL2`.
* `globalHctZeroRestrict`, `pressureGradInner_globalHctZero_eq_sum`,
  `lagrangeZeroToGlobalHctZero`, `globalHctZeroToW1p0_lagrangeZeroToGlobalHctZero`.
* `eqOn_closedInterior_of_ae_shared_facets`, `globalHctZeroOfLocalFamily`,
  `globalHctZeroRestrict_globalHctZeroOfLocalFamily`.

## Source correspondence

`main.tex` (`arXiv:2309.09660`): `\label{V-h}`, `\label{V-k}`,
`\label{l-e}`, and `\label{p-p}`.
-/

public section

namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace FiniteElement
open scoped ContDiff ENNReal Gradient InnerProductSpace Polynomial RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2

/-! ### 1. Global HCT Macro-Mesh and Conforming Finite Element Space -/

section GlobalHctSpace

/-- Global Hsieh–Clough–Tocher (HCT) macro-triangulation subdividing every `K ∈ mesh` into
three subtriangles `hctSubTriangle K i` (`i : Fin 3`). -/
noncomputable abbrev globalHctMesh (mesh : Finset Tri2) : Finset Tri2 :=
  hctRefinedMesh mesh

/-- A `(σ, Q)`-conforming planar triangulation refines to a `(5 * σ, 5 * σ * Q / 2)`-conforming
global HCT macro-triangulation. -/
theorem isConformingMesh_globalHctMesh {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    IsConformingMesh Ω (globalHctMesh mesh) (5 * σ) (5 * σ * Q / 2) :=
  isConformingMesh_hctRefinedMesh hmesh

/-- The HCT macro-refinement does not increase the maximum element diameter. -/
theorem simplexMeshDiam_globalHctMesh_le (mesh : Finset Tri2) :
    simplexMeshDiam (globalHctMesh mesh) ≤ simplexMeshDiam mesh :=
  simplexMeshDiam_hctRefinedMesh_le mesh

/-- Global $C^0(\overline{\Omega}) \cap H^1_0(\Omega)$ HCT macro-element space of degree `k`. -/
noncomputable def globalHctZeroSpace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Submodule ℝ (ConformingScalarFE (isConformingMesh_globalHctMesh hmesh) k) :=
  zeroOnFacetsScalarSubmodule (isConformingMesh_globalHctMesh hmesh) k
    (boundaryMeshFacets Ω (globalHctMesh mesh))

instance instFiniteDimensionalGlobalHctZeroSpace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    FiniteDimensional ℝ (globalHctZeroSpace hmesh k) := by
  let _ : FiniteDimensional ℝ (ConformingScalarFE (isConformingMesh_globalHctMesh hmesh) k) :=
    ConformingFE.instFiniteDimensionalScalar
  exact Submodule.finiteDimensional_of_le le_top

@[simp, grind =]
theorem mem_globalHctZeroSpace_iff {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {v : ConformingScalarFE (isConformingMesh_globalHctMesh hmesh) k} :
    v ∈ globalHctZeroSpace hmesh k ↔
      ∀ b ∈ boundaryMeshFacets Ω (globalHctMesh mesh), ∀ x ∈ simplexFace b.1 b.2, v x = 0 := by
  rfl

theorem globalHctZeroSpace_eq_zero_on_frontier {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (v : globalHctZeroSpace hmesh k)
    {x : Vec2} (hx : x ∈ frontier Ω) : v.1 x = 0 := by
  rw [(isConformingMesh_globalHctMesh hmesh).frontier_eq] at hx
  rcases mem_iUnion₂.mp hx with ⟨T, hT, h⟩
  rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
  exact v.2 (T, i) (mem_boundaryMeshFacets_iff.mpr ⟨hT, hsub⟩) x hxF

/-- Canonical embedding `globalHctZeroSpace hmesh k →ₗ[ℝ] W^{1,2}(Ω)`. -/
noncomputable def globalHctZeroToW1p {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    globalHctZeroSpace hmesh k →ₗ[ℝ] TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  (scalarFEToW1p (isConformingMesh_globalHctMesh hmesh)).comp (globalHctZeroSpace hmesh k).subtype

theorem globalHctZeroToW1p_apply {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (v : globalHctZeroSpace hmesh k) :
    globalHctZeroToW1p hmesh k v = scalarFEToW1p (isConformingMesh_globalHctMesh hmesh) v.1 := by
  rfl

theorem globalHctZeroToW1p_mem_w1p0Submodule {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (v : globalHctZeroSpace hmesh k) :
    globalHctZeroToW1p hmesh k v ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 := by
  rw [globalHctZeroToW1p_apply]
  exact scalarFEToW1p_mem_w1p0Submodule (isConformingMesh_globalHctMesh hmesh) fun _ hx ↦
    globalHctZeroSpace_eq_zero_on_frontier hmesh v hx

/-- Canonical embedding `globalHctZeroSpace hmesh k →ₗ[ℝ] W^{1,2}_0(Ω)`. -/
noncomputable def globalHctZeroToW1p0 {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    globalHctZeroSpace hmesh k →ₗ[ℝ] TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 where
  toFun v := ⟨globalHctZeroToW1p hmesh k v, globalHctZeroToW1p_mem_w1p0Submodule hmesh k v⟩
  map_add' v₁ v₂ := Subtype.ext (map_add (globalHctZeroToW1p hmesh k) v₁ v₂)
  map_smul' c v := Subtype.ext (map_smul (globalHctZeroToW1p hmesh k) c v)

theorem coe_globalHctZeroToW1p0 {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (v : globalHctZeroSpace hmesh k) :
    ((globalHctZeroToW1p0 hmesh k v : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2) :
      TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = globalHctZeroToW1p hmesh k v := by
  rfl

theorem globalHctZeroToW1p_injective {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Function.Injective (globalHctZeroToW1p hmesh k) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hval : (v.1 : Vec2 → ℝ) =ᵐ[volume.restrict Ω] 0 :=
    (value_scalarFEToW1p_ae (isConformingMesh_globalHctMesh hmesh) v.1).symm.trans (by
      rw [← globalHctZeroToW1p_apply, hv, ← TauCeti.W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _)
  have hcont : ContinuousOn (v.1 : Vec2 → ℝ) Ω :=
    v.1.continuousOn_closure.mono subset_closure
  exact Subtype.ext (ConformingFE.ext_iff_eqOn_domain.mpr fun x hx ↦
    Measure.eqOn_open_of_ae_eq hval hmesh.isOpen hcont continuousOn_const hx)

theorem globalHctZeroToW1p0_injective {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Function.Injective (globalHctZeroToW1p0 hmesh k) := fun _ _ h ↦
  globalHctZeroToW1p_injective hmesh k (congrArg Subtype.val h)

theorem inner_gradient_globalHctZeroToW1p {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u v : globalHctZeroSpace hmesh k) :
    ⟪TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k u),
      TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k v)⟫ =
      pressureGradInner (isConformingMesh_globalHctMesh hmesh) k u.1 v.1 := by
  rw [L2.inner_def, pressureGradInner_def, globalHctZeroToW1p_apply, globalHctZeroToW1p_apply]
  refine integral_congr_ae ?_
  filter_upwards [gradient_scalarFEToW1p_ae (isConformingMesh_globalHctMesh hmesh) u.1,
    gradient_scalarFEToW1p_ae (isConformingMesh_globalHctMesh hmesh) v.1] with x hu hv
  rw [hu, hv]

/-- Isometric `L^2(Ω)` embedding `globalHctZeroSpace hmesh k →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω)`. -/
noncomputable def globalHctZeroToL2 {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    globalHctZeroSpace hmesh k →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (TauCeti.W1p.valueL (mu := volume) (Omega := ⟨Ω, hmesh.isOpen⟩) (p := 2)).toLinearMap.comp
    (globalHctZeroToW1p hmesh k)

theorem globalHctZeroToL2_apply {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (v : globalHctZeroSpace hmesh k) :
    globalHctZeroToL2 hmesh k v = TauCeti.W1p.value (globalHctZeroToW1p hmesh k v) := by
  exact TauCeti.W1p.valueL_apply _

theorem coeFn_globalHctZeroToL2_ae {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (v : globalHctZeroSpace hmesh k) :
    (globalHctZeroToL2 hmesh k v : Vec2 → ℝ) =ᵐ[volume.restrict Ω] v.1 := by
  rw [globalHctZeroToL2_apply]
  exact value_scalarFEToW1p_ae (isConformingMesh_globalHctMesh hmesh) v.1

theorem inner_globalHctZeroToL2 {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u v : globalHctZeroSpace hmesh k) :
    ⟪globalHctZeroToL2 hmesh k u, globalHctZeroToL2 hmesh k v⟫ = ⟪u.1, v.1⟫ := by
  rw [L2.inner_def, ConformingFE.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_globalHctZeroToL2_ae hmesh k u,
    coeFn_globalHctZeroToL2_ae hmesh k v] with x hu hv
  rw [hu, hv]

@[simp, grind =]
theorem norm_globalHctZeroToL2 {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (v : globalHctZeroSpace hmesh k) :
    ‖globalHctZeroToL2 hmesh k v‖ = ‖v.1‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_globalHctZeroToL2]

end GlobalHctSpace

/-! ### 2. Elementwise HCT Restriction and Standard Lagrange Inclusion -/

section ElementRestrictionAndLagrangeInclusion

/-- Restriction of a global HCT function `v ∈ globalHctZeroSpace hmesh k` to `K ∈ mesh` as an
element of `hctLocalSpace K k`. -/
noncomputable def globalHctZeroRestrict {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh) :
    globalHctZeroSpace hmesh k →ₗ[ℝ] hctLocalSpace K k where
  toFun v :=
    mkHctLocal K k v.1 (v.1.continuousOn_closure.mono (hmesh.closedInterior_subset_closure hK))
      fun i ↦
        have hTi : hctSubTriangle K i ∈ globalHctMesh mesh :=
          mem_hctRefinedMesh_iff.mpr ⟨K, hK, i, rfl⟩
        let p := localPolyRep hTi (ConformingFE.toSubmoduleLM v.1)
        ⟨p.1, p.2, fun _ hx ↦ eqOn_localPolyRep hTi (ConformingFE.toSubmoduleLM v.1) hx⟩
  map_add' v₁ v₂ := ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx
    simp [mkHctLocal_apply _ _ _ _ _ hx]
  map_smul' c v := ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    rw [closure_interior_closedInterior K] at hx
    simp [mkHctLocal_apply _ _ _ _ _ hx]

@[simp, grind =]
theorem globalHctZeroRestrict_apply {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh)
    (v : globalHctZeroSpace hmesh k) {x : Vec2} (hx : x ∈ K.closedInterior) :
    globalHctZeroRestrict hmesh k K hK v x = v.1 x := by
  simp [globalHctZeroRestrict, mkHctLocal_apply _ _ _ _ _ hx]

theorem hctLocalToW1p_globalHctZeroRestrict {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh)
    (v : globalHctZeroSpace hmesh k) :
    hctLocalToW1p K k (globalHctZeroRestrict hmesh k K hK v) =
      TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
        (hmesh.interior_subset hK) (globalHctZeroToW1p hmesh k v) := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hae1 := value_hctLocalToW1p_ae K k (globalHctZeroRestrict hmesh k K hK v)
  have hae2 := TauCeti.W1p.value_restrictL_ae (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
    (hmesh.interior_subset hK) (globalHctZeroToW1p hmesh k v)
  have hae3 := ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset hK)
    (value_scalarFEToW1p_ae (isConformingMesh_globalHctMesh hmesh) v.1)
  filter_upwards [hae1, hae2, hae3, ae_restrict_mem (hctOpen K).isOpen.measurableSet]
    with x h1 h2 h3 hx
  rw [h1, globalHctZeroRestrict_apply hmesh k K hK v (interior_subset hx), h2,
    globalHctZeroToW1p_apply]
  exact h3.symm

theorem inner_gradient_restrictL_globalHctZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh)
    (u v : globalHctZeroSpace hmesh k) :
    ⟪TauCeti.W1p.gradient
        (TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK) (globalHctZeroToW1p hmesh k u)),
      TauCeti.W1p.gradient
        (TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK) (globalHctZeroToW1p hmesh k v))⟫ =
      pressureGradInner (isConformingMesh_hctMesh K) k
        (globalHctZeroRestrict hmesh k K hK u) (globalHctZeroRestrict hmesh k K hK v) := by
  rw [← hctLocalToW1p_globalHctZeroRestrict, ← hctLocalToW1p_globalHctZeroRestrict,
    inner_gradient_hctLocalToW1p]

theorem pressureGradInner_globalHctZero_eq_sum {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u v : globalHctZeroSpace hmesh k) :
    pressureGradInner (isConformingMesh_globalHctMesh hmesh) k u.1 v.1 =
      ∑ K ∈ mesh.attach, pressureGradInner (isConformingMesh_hctMesh K.1) k
        (globalHctZeroRestrict hmesh k K.1 K.2 u)
        (globalHctZeroRestrict hmesh k K.1 K.2 v) := by
  have hint : IntegrableOn (fun x ↦ ⟪ConformingFE.grad u.1 x, ConformingFE.grad v.1 x⟫)
      Ω volume :=
    ((memLp_piecewiseGrad (isConformingMesh_globalHctMesh hmesh)
      (ConformingFE.toSubmoduleLM u.1)).norm.integrable_mul
      (memLp_piecewiseGrad (isConformingMesh_globalHctMesh hmesh)
        (ConformingFE.toSubmoduleLM v.1)).norm).mono'
      ((memLp_piecewiseGrad (isConformingMesh_globalHctMesh hmesh)
        (ConformingFE.toSubmoduleLM u.1)).aestronglyMeasurable.inner
        (memLp_piecewiseGrad (isConformingMesh_globalHctMesh hmesh)
          (ConformingFE.toSubmoduleLM v.1)).aestronglyMeasurable)
      (.of_forall fun _ ↦ norm_inner_le_norm _ _)
  rw [pressureGradInner_def, hmesh.setIntegral_eq_sum_closedInterior hint, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← inner_gradient_restrictL_globalHctZero hmesh k K.1 K.2 u v, L2.inner_def]
  have hset :
      ∫ x in K.1.closedInterior, ⟪ConformingFE.grad u.1 x, ConformingFE.grad v.1 x⟫ =
        ∫ x in (hctOpen K.1 : Set Vec2), ⟪ConformingFE.grad u.1 x, ConformingFE.grad v.1 x⟫ := by
    rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior K.1)]
    rfl
  rw [hset]
  refine integral_congr_ae ?_
  have hg1 := TauCeti.W1p.gradient_restrictL_ae (U := hctOpen K.1) (Omega := ⟨Ω, hmesh.isOpen⟩)
    (hmesh.interior_subset K.2) (globalHctZeroToW1p hmesh k u)
  have hg2 := TauCeti.W1p.gradient_restrictL_ae (U := hctOpen K.1) (Omega := ⟨Ω, hmesh.isOpen⟩)
    (hmesh.interior_subset K.2) (globalHctZeroToW1p hmesh k v)
  have hs1 := ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset K.2)
    (gradient_scalarFEToW1p_ae (isConformingMesh_globalHctMesh hmesh) u.1)
  have hs2 := ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset K.2)
    (gradient_scalarFEToW1p_ae (isConformingMesh_globalHctMesh hmesh) v.1)
  filter_upwards [hg1, hg2, hs1, hs2] with x h1 h2 h3 h4
  rw [h1, h2, globalHctZeroToW1p_apply, globalHctZeroToW1p_apply]
  exact congrArg₂ (⟪·, ·⟫) h3.symm h4.symm

/-- Standard conforming $P_k$ Lagrange finite element space
$S_h^k(\mathcal{T}_h) \cap H^1_0(\Omega)$. -/
noncomputable abbrev lagrangeZeroSpace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :=
  zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)

/-- Canonical inclusion of standard $P_k$ Lagrange finite elements into `globalHctZeroSpace`. -/
noncomputable def lagrangeZeroToGlobalHctZero {Ω : Set Vec2} {mesh : Finset Tri2}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    lagrangeZeroSpace hmesh k →ₗ[ℝ] globalHctZeroSpace hmesh k where
  toFun p :=
    ⟨{ toFun := p.1
       mem_submodule' := by
         rw [mem_lagrangeSimplexSubmodule_iff]
         refine ⟨p.1.continuousOn_closure, fun T hT ↦ ?_⟩
         obtain ⟨K, hK, i, rfl⟩ := mem_hctRefinedMesh_iff.mp hT
         let q := localPolyRep hK (ConformingFE.toSubmoduleLM p.1)
         exact ⟨q.1, q.2, fun _ hx ↦
           eqOn_localPolyRep hK (ConformingFE.toSubmoduleLM p.1)
             (hctSubTriangle_closedInterior_subset K i hx)⟩
       eq_zero_of_notMem' := fun _ hx ↦ p.1.apply_eq_zero_of_notMem_closure hx },
     fun b hb x hx ↦ by
       have hxfr : x ∈ frontier Ω := (mem_boundaryMeshFacets_iff.mp hb).2 hx
       rw [hmesh.frontier_eq] at hxfr
       rcases mem_iUnion₂.mp hxfr with ⟨K, hK, h⟩
       rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
       exact p.2 (K, i) (mem_boundaryMeshFacets_iff.mpr ⟨hK, hsub⟩) x hxF⟩
  map_add' _ _ := Subtype.ext (ConformingFE.ext_iff_eqOn_closure.mpr fun _ _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (ConformingFE.ext_iff_eqOn_closure.mpr fun _ _ ↦ rfl)

@[simp, grind =]
theorem lagrangeZeroToGlobalHctZero_apply {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (p : lagrangeZeroSpace hmesh k) (x : Vec2) :
    (lagrangeZeroToGlobalHctZero hmesh k p).1 x = p.1 x := by
  rfl

theorem globalHctZeroRestrict_lagrangeZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh)
    (p : lagrangeZeroSpace hmesh k) :
    globalHctZeroRestrict hmesh k K hK (lagrangeZeroToGlobalHctZero hmesh k p) =
      polyToHctLocal K k (localPolyRep hK (ConformingFE.toSubmoduleLM p.1)) := by
  apply ConformingFE.ext_iff_eqOn_closure.mpr
  intro x hx
  rw [closure_interior_closedInterior K] at hx
  rw [globalHctZeroRestrict_apply hmesh k K hK _ hx,
    lagrangeZeroToGlobalHctZero_apply, polyToHctLocal_apply K k _ hx]
  exact eqOn_localPolyRep hK (ConformingFE.toSubmoduleLM p.1) hx

theorem globalHctZeroToW1p_lagrangeZeroToGlobalHctZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (p : lagrangeZeroSpace hmesh k) :
    globalHctZeroToW1p hmesh k (lagrangeZeroToGlobalHctZero hmesh k p) =
      scalarFEToW1p hmesh p.1 := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_scalarFEToW1p_ae (isConformingMesh_globalHctMesh hmesh)
      (lagrangeZeroToGlobalHctZero hmesh k p).1,
    value_scalarFEToW1p_ae hmesh p.1] with x h1 h2
  exact h1.trans h2.symm

theorem globalHctZeroToW1p0_lagrangeZeroToGlobalHctZero {Ω : Set Vec2} {mesh : Finset Tri2}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (p : lagrangeZeroSpace hmesh k) :
    globalHctZeroToW1p0 hmesh k (lagrangeZeroToGlobalHctZero hmesh k p) =
      ⟨scalarFEToW1p hmesh p.1, scalarFEToW1p_mem_w1p0Submodule hmesh fun _ hx ↦ by
        rw [hmesh.frontier_eq] at hx
        rcases mem_iUnion₂.mp hx with ⟨K, hK, h⟩
        rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
        exact p.2 (K, i) (mem_boundaryMeshFacets_iff.mpr ⟨hK, hsub⟩) _ hxF⟩ :=
  Subtype.ext (globalHctZeroToW1p_lagrangeZeroToGlobalHctZero hmesh k p)

end ElementRestrictionAndLagrangeInclusion

/-! ### 3. Vertex-Fan and Shared-Point Gluing of Compatible Local HCT Functions -/

section GluingLocalHctFamilies

private lemma continuousOn_biUnion_closed {ι : Type*} (s : Finset ι) (C : ι → Set Vec2)
    (hC : ∀ i ∈ s, IsClosed (C i)) (f : Vec2 → ℝ) (hf : ∀ i ∈ s, ContinuousOn f (C i)) :
    ContinuousOn f (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hU : (⋃ i ∈ insert a s, C i) = C a ∪ ⋃ i ∈ s, C i := by ext x; simp
    rw [hU]
    exact (hf a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (hC a (Finset.mem_insert_self a s))
      (isClosed_biUnion_finset fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))

private lemma eq_of_mem_interior_closedInterior {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T₁ T₂ : Tri2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh)
    {x : Vec2} (hx₁ : x ∈ interior T₁.closedInterior) (hx₂ : x ∈ T₂.closedInterior) : T₁ = T₂ := by
  by_contra hne
  rw [← closure_interior_closedInterior T₂] at hx₂
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
  obtain ⟨z, hz2, hzB⟩ := Metric.mem_closure_iff.mp hx₂ r hr
  exact Set.disjoint_left.mp (hmesh.disjoint_interior hT₁ hT₂ hne)
    (hball (Metric.mem_ball_comm.mp hzB)) hz2

private lemma eq_of_mem_two_simplexFaces (S : Tri2) {i j : Fin 3} (hij : i ≠ j)
    {x y : Vec2} (hx : x ∈ simplexFace S i ∩ simplexFace S j)
    (hy : y ∈ simplexFace S i ∩ simplexFace S j) : x = y := by
  have hpoint : ∀ z ∈ simplexFace S i ∩ simplexFace S j, ∀ m : Fin 3, m ≠ i → m ≠ j →
      z = S.points m := by
    intro z ⟨hzi, hzj⟩ m hmi hmj
    have hxi : barycentricCoord S i z = 0 := hzi.2
    have hxj : barycentricCoord S j z = 0 := hzj.2
    have hsum := sum_barycentricCoord S z
    have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, m} := by
      ext n; fin_cases i <;> fin_cases j <;> fin_cases m <;> fin_cases n <;> simp_all
    rw [huniv, Finset.sum_insert (by simp [hij, hmi.symm]), Finset.sum_insert (by simp [hmj.symm]),
      Finset.sum_singleton, hxi, hxj, zero_add, zero_add] at hsum
    have hcomb := (simplexAffineBasis S).affineCombination_coord_eq_self z
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis S).sum_coord_apply_eq_one z), huniv,
      Finset.sum_insert (by simp [hij, hmi.symm]), Finset.sum_insert (by simp [hmj.symm]),
      Finset.sum_singleton] at hcomb
    simp only [simplexAffineBasis_apply, ← barycentricCoord_def] at hcomb
    rw [hxi, hxj, zero_smul, zero_smul, zero_add, zero_add, hsum, one_smul] at hcomb
    exact hcomb.symm
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact (hpoint x hx 2 (by decide) (by decide)).trans
      (hpoint y hy 2 (by decide) (by decide)).symm
  · exact (hpoint x hx 1 (by decide) (by decide)).trans
      (hpoint y hy 1 (by decide) (by decide)).symm
  · exact (hpoint x hx 2 (by decide) (by decide)).trans
      (hpoint y hy 2 (by decide) (by decide)).symm
  · exact (hpoint x hx 0 (by decide) (by decide)).trans
      (hpoint y hy 0 (by decide) (by decide)).symm
  · exact (hpoint x hx 1 (by decide) (by decide)).trans
      (hpoint y hy 1 (by decide) (by decide)).symm
  · exact (hpoint x hx 0 (by decide) (by decide)).trans
      (hpoint y hy 0 (by decide) (by decide)).symm

private lemma eq_or_eq_of_mem_openFace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T₁ T₃ S : Tri2}
    (hT₁ : T₁ ∈ mesh) (hT₃ : T₃ ∈ mesh) (hS : S ∈ mesh) {i₁ i₃ : Fin 3}
    (hface : simplexFace T₁ i₁ = simplexFace T₃ i₃)
    (hnorm : simplexOutwardNormal T₃ i₃ = -simplexOutwardNormal T₁ i₁)
    {x : Vec2} (hx : x ∈ openSimplexFace T₁ i₁) (hxS : x ∈ S.closedInterior) :
    S = T₁ ∨ S = T₃ := by
  by_contra hne; push Not at hne
  have hx₃ : x ∈ openSimplexFace T₃ i₃ := mem_openSimplexFace_of_simplexFace_eq hface hx
  obtain ⟨δ₁, hδ₁, _, hb₁, _⟩ := exists_ball_interior_of_mem_openSimplexFace T₁ i₁ hx
  obtain ⟨δ₃, hδ₃, _, hb₃, _⟩ := exists_ball_interior_of_mem_openSimplexFace T₃ i₃ hx₃
  let δ := min δ₁ δ₃
  have hδ : 0 < δ := lt_min hδ₁ hδ₃
  have hthr₁ : ⟪x, simplexOutwardNormal T₁ i₁⟫ = simplexFacetThreshold T₁ i₁ :=
    (openSimplexFace_eq_openPolyhedronFacet T₁ i₁ ▸ hx).2.1
  have hthr₃ : ⟪x, simplexOutwardNormal T₃ i₃⟫ = simplexFacetThreshold T₃ i₃ :=
    (openSimplexFace_eq_openPolyhedronFacet T₃ i₃ ▸ hx₃).2.1
  have hthr_neg : simplexFacetThreshold T₃ i₃ = -simplexFacetThreshold T₁ i₁ := by
    rw [← hthr₃, hnorm, inner_neg_right, hthr₁]
  have hball_sub : Metric.ball x δ ⊆ T₁.closedInterior ∪ T₃.closedInterior := fun w hw ↦ by
    by_cases hside : ⟪w, simplexOutwardNormal T₁ i₁⟫ ≤ simplexFacetThreshold T₁ i₁
    · exact Or.inl (hb₁ w ((Metric.ball_subset_ball (min_le_left _ _)) hw) hside)
    · have hw₃ : ⟪w, simplexOutwardNormal T₃ i₃⟫ ≤ simplexFacetThreshold T₃ i₃ := by
        rw [hnorm, inner_neg_right, hthr_neg]; linarith
      exact Or.inr (hb₃ w ((Metric.ball_subset_ball (min_le_right _ _)) hw) hw₃)
  let U : Set Vec2 := Metric.ball x δ ∩ interior S.closedInterior
  have hU_open : IsOpen U := isOpen_ball.inter isOpen_interior
  have hU_ne : U.Nonempty := by
    rw [← closure_interior_closedInterior S] at hxS
    obtain ⟨w, hwS, hwB⟩ := Metric.mem_closure_iff.mp hxS δ hδ
    exact ⟨w, Metric.mem_ball_comm.mp hwB, hwS⟩
  have hU_sub_fr : U ⊆ frontier T₁.closedInterior ∪ frontier T₃.closedInterior :=
    fun w ⟨hwB, hwS⟩ ↦ by
      have hnot₁ : w ∉ interior T₁.closedInterior :=
        Set.disjoint_right.mp (hmesh.disjoint_interior hT₁ hS hne.1.symm) hwS
      have hnot₃ : w ∉ interior T₃.closedInterior :=
        Set.disjoint_right.mp (hmesh.disjoint_interior hT₃ hS hne.2.symm) hwS
      rcases hball_sub hwB with hw₁ | hw₃
      · exact Or.inl ((isClosed_closedInterior T₁).frontier_eq ▸ ⟨hw₁, hnot₁⟩)
      · exact Or.inr ((isClosed_closedInterior T₃).frontier_eq ▸ ⟨hw₃, hnot₃⟩)
  exact (hU_open.measure_pos volume hU_ne).ne'
    (measure_mono_null hU_sub_fr
      (measure_union_null (volume_frontier_closedInterior_eq_zero T₁)
        (volume_frontier_closedInterior_eq_zero T₃)))

private lemma fan_walk_eq_at_point {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (fLoc : ∀ K : Tri2, K ∈ mesh → Vec2 → ℝ)
    (hbdry : ∀ K (hK : K ∈ mesh) (i : Fin 3), simplexFace K i ⊆ frontier Ω →
      ∀ x ∈ simplexFace K i, fLoc K hK x = 0)
    (hadj : ∀ K₁ (hK₁ : K₁ ∈ mesh) K₂ (hK₂ : K₂ ∈ mesh) (i₁ i₂ : Fin 3),
      simplexFace K₁ i₁ = simplexFace K₂ i₂ →
        ∀ x ∈ simplexFace K₁ i₁, fLoc K₁ hK₁ x = fLoc K₂ hK₂ x)
    {v : Vec2} {T : Tri2} (hT : T ∈ mesh) (hvT : v ∈ T.closedInterior)
    {c : ℝ} (hc : fLoc T hT v = c) (hc_ne : c ≠ 0) :
    v ∈ Ω ∧ ∀ S (hS : S ∈ mesh), v ∈ S.closedInterior → fLoc S hS v = c := by
  classical
  let Good : Finset Tri2 := mesh.filter fun S ↦ ∃ (hS : S ∈ mesh), v ∈ S.closedInterior ∧
    fLoc S hS v = c
  have hT_good : T ∈ Good := Finset.mem_filter.mpr ⟨hT, hT, hvT, hc⟩
  have hGood_no_bd : ∀ S ∈ Good, ∀ i : Fin 3, v ∈ simplexFace S i →
      ¬ simplexFace S i ⊆ frontier Ω := by
    intro S hS i hvi hbd
    obtain ⟨hS_m, _, hSc⟩ := (Finset.mem_filter.mp hS).2
    exact hc_ne (hSc.symm.trans (hbdry S hS_m i hbd v hvi))
  have hGood_partner : ∀ S ∈ Good, ∀ i : Fin 3, v ∈ simplexFace S i →
      ∃ S' ∈ Good, ∃ i' : Fin 3, simplexFace S i = simplexFace S' i' ∧
        simplexOutwardNormal S' i' = -simplexOutwardNormal S i := by
    intro S hS i hvi
    obtain ⟨hS_m, _, hSc⟩ := (Finset.mem_filter.mp hS).2
    rcases hmesh.facet_dichotomy hS_m i with hbd | ⟨_, S', hS', i', hface, hnorm⟩
    · exact ((hGood_no_bd S hS i hvi) hbd).elim
    · have hvS' : v ∈ S'.closedInterior := (hface ▸ hvi).1
      have hS'c : fLoc S' hS' v = c := (hadj S hS_m S' hS' i i' hface v hvi).symm.trans hSc
      exact ⟨S', Finset.mem_filter.mpr ⟨hS', hS', hvS', hS'c⟩, i', hface, hnorm⟩
  let BadFaces : Finset (Tri2 × Fin 3) :=
    (Good ×ˢ Finset.univ).filter fun p ↦ p.1 ∈ Good ∧ v ∉ simplexFace p.1 p.2
  let BadClosed : Set Vec2 := ⋃ p ∈ BadFaces, simplexFace p.1 p.2
  have hBad_closed : IsClosed BadClosed :=
    isClosed_biUnion_finset fun p _ ↦ isClosed_simplexFace p.1 p.2
  have hv_nBad : v ∉ BadClosed := by
    simp only [BadClosed, mem_iUnion, exists_prop, BadFaces, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true]
    rintro ⟨p, ⟨_, _, hv_not⟩, hv_in⟩; exact hv_not hv_in
  obtain ⟨r, hr, hball_miss⟩ := Metric.isOpen_iff.mp hBad_closed.isOpen_compl v hv_nBad
  let W : Set Vec2 := ⋃ S ∈ Good, S.closedInterior
  have hW_closed : IsClosed W := isClosed_biUnion_finset fun S _ ↦ isClosed_closedInterior S
  let Bstar : Set Vec2 := Metric.ball v r \ {v}
  have hconn := isPreconnected_ball_diff_singleton v (r := r)
  have hW_open_Bstar : ∀ z ∈ W ∩ Bstar, ∃ δ > 0, Metric.ball z δ ⊆ W := by
    intro z ⟨hzW, hzB⟩
    obtain ⟨S, hS, hzS⟩ := mem_iUnion₂.mp hzW
    by_cases hz_int : z ∈ interior S.closedInterior
    · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
      exact ⟨δ, hδ, hb.trans (interior_subset.trans (subset_biUnion_of_mem hS))⟩
    · have hz_fr : z ∈ frontier S.closedInterior :=
        (isClosed_closedInterior S).frontier_eq ▸ ⟨hzS, hz_int⟩
      rw [frontier_closedInterior_eq_iUnion_simplexFace] at hz_fr
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hz_fr
      have hvi : v ∈ simplexFace S i := by
        by_contra hv_not
        exact hball_miss hzB.1 (mem_iUnion₂.mpr ⟨(S, i),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, Finset.mem_univ i⟩, hS, hv_not⟩,
          hzi⟩)
      have hz_open_i : z ∈ openSimplexFace S i := by
        by_contra hz_not
        have hbar_zero : ∃ j : Fin 3, j ≠ i ∧ barycentricCoord S j z = 0 := by
          by_contra hall; push Not at hall
          exact hz_not ⟨hzi.2, fun j hj ↦ lt_of_le_of_ne
            ((mem_closedInterior_iff_barycentricCoord_nonneg S z).mp hzi.1 j)
            (Ne.symm (hall j hj))⟩
        obtain ⟨j, hji, hzj⟩ := hbar_zero
        have hvj_not : v ∉ simplexFace S j := fun hvj ↦
          hzB.2 (eq_of_mem_two_simplexFaces S hji.symm ⟨hzi, ⟨hzi.1, hzj⟩⟩ ⟨hvi, hvj⟩)
        exact hball_miss hzB.1 (mem_iUnion₂.mpr ⟨(S, j),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, Finset.mem_univ j⟩, hS, hvj_not⟩,
          ⟨hzi.1, hzj⟩⟩)
      obtain ⟨S', hS', i', hface, hnorm⟩ := hGood_partner S hS i hvi
      have hz_open_i' : z ∈ openSimplexFace S' i' :=
        mem_openSimplexFace_of_simplexFace_eq hface hz_open_i
      obtain ⟨δ₁, hδ₁, _, hb₁, _⟩ := exists_ball_interior_of_mem_openSimplexFace S i hz_open_i
      obtain ⟨δ₂, hδ₂, _, hb₂, _⟩ := exists_ball_interior_of_mem_openSimplexFace S' i' hz_open_i'
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
      have hthr_eq : ⟪z, simplexOutwardNormal S i⟫ = simplexFacetThreshold S i :=
        (openSimplexFace_eq_openPolyhedronFacet S i ▸ hz_open_i).2.1
      have hthr_eq' : ⟪z, simplexOutwardNormal S' i'⟫ = simplexFacetThreshold S' i' :=
        (openSimplexFace_eq_openPolyhedronFacet S' i' ▸ hz_open_i').2.1
      by_cases hside : ⟪w, simplexOutwardNormal S i⟫ ≤ simplexFacetThreshold S i
      · exact mem_biUnion hS (hb₁ w ((Metric.ball_subset_ball (min_le_left _ _)) hw) hside)
      · have hw_other : ⟪w, simplexOutwardNormal S' i'⟫ ≤ simplexFacetThreshold S' i' := by
          have : ⟪z, simplexOutwardNormal S' i'⟫ = -⟪z, simplexOutwardNormal S i⟫ := by
            rw [hnorm, inner_neg_right]
          have : ⟪w, simplexOutwardNormal S' i'⟫ = -⟪w, simplexOutwardNormal S i⟫ := by
            rw [hnorm, inner_neg_right]
          linarith
        exact mem_biUnion hS' (hb₂ w ((Metric.ball_subset_ball (min_le_right _ _)) hw) hw_other)
  have hsub_W : Bstar ⊆ W := by
    have hnonempty_W : (W ∩ Bstar).Nonempty := by
      obtain ⟨y₀, hy₀⟩ := nonempty_interior_closedInterior T
      obtain ⟨y₁, hy₁, hy₁_ne⟩ : ∃ y₁ ∈ interior T.closedInterior, y₁ ≠ v := by
        by_cases h0v : y₀ = v
        · subst h0v
          obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
          let e0 : Vec2 := EuclideanSpace.single (0 : Fin 2) 1
          have he0 : ‖e0‖ = 1 := by simp [e0]
          refine ⟨y₀ + (δ / 2) • e0, hb ?_, fun h ↦ ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity), he0, mul_one]
            exact half_lt_self hδ
          · have hsm : (δ / 2) • e0 = 0 := add_eq_left.mp h
            have he0_zero : e0 = 0 := (smul_eq_zero.mp hsm).resolve_left (by positivity)
            have : ‖e0‖ = 0 := by rw [he0_zero, norm_zero]
            linarith
        · exact ⟨y₀, hy₀, h0v⟩
      have htend : Tendsto (fun n : ℕ ↦ v + (1 / (n + 1 : ℝ)) • (y₁ - v)) atTop (𝓝 v) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (tendsto_const_nhds (x := v)).add
          (h0.smul (tendsto_const_nhds (x := y₁ - v)))
      obtain ⟨n, _, hnB⟩ := ((Filter.eventually_ge_atTop 1).and
        (htend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))).exists
      have hnpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hnle : (1 / (n + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hmem_int := (T.convexHull_eq_closedInterior ▸
        convex_convexHull ℝ (Set.range T.points)).add_smul_sub_mem_interior hvT hy₁
        ⟨hnpos, hnle⟩
      have hpt : v + (1 / (n + 1 : ℝ)) • (y₁ - v) ∈ interior T.closedInterior := by
        simpa only [vadd_eq_add, vsub_eq_sub] using hmem_int
      have hne_v : v + (1 / (n + 1 : ℝ)) • (y₁ - v) ≠ v := fun heq ↦ by
        have h0 : (1 / (n + 1 : ℝ)) • (y₁ - v) = 0 := add_eq_left.mp heq
        have h1 : y₁ - v = 0 := (smul_eq_zero.mp h0).resolve_left (by positivity)
        exact hy₁_ne (sub_eq_zero.mp h1)
      exact ⟨_, mem_biUnion hT_good (interior_subset hpt), hnB, hne_v⟩
    have hcl_W : IsClosed ((Subtype.val : Bstar → Vec2) ⁻¹' W) :=
      hW_closed.preimage continuous_subtype_val
    have hop_W : IsOpen ((Subtype.val : Bstar → Vec2) ⁻¹' W) := by
      rw [isOpen_iff_mem_nhds]
      intro ⟨z, hzB⟩ hzW
      obtain ⟨δ, hδ, hb⟩ := hW_open_Bstar z ⟨hzW, hzB⟩
      exact Filter.mem_of_superset
        (continuousAt_subtype_val.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))
        fun ⟨w, _⟩ hw ↦ hb hw
    have huniv : ((Subtype.val : Bstar → Vec2) ⁻¹' W) = univ := by
      have : PreconnectedSpace Bstar := isPreconnected_iff_preconnectedSpace.mp hconn
      rcases isClopen_iff.mp ⟨hcl_W, hop_W⟩ with hempty | huniv
      · obtain ⟨z, hzW, hzB⟩ := hnonempty_W
        have : (⟨z, hzB⟩ : Bstar) ∈ (∅ : Set Bstar) := hempty ▸ hzW
        exact this.elim
      · exact huniv
    intro z hzB
    have hz_pre : (⟨z, hzB⟩ : Bstar) ∈ (Subtype.val : Bstar → Vec2) ⁻¹' W :=
      huniv ▸ mem_univ _
    exact hz_pre
  have hball_cl : Metric.ball v r ⊆ closure Ω := by
    intro z hz
    have hzW : z ∈ W := by
      by_cases hzv : z = v
      · subst hzv; exact mem_biUnion hT_good hvT
      · exact hsub_W ⟨hz, hzv⟩
    obtain ⟨S, hS, hzS⟩ := mem_iUnion₂.mp hzW
    exact hmesh.closedInterior_subset_closure (Finset.mem_filter.mp hS).1 hzS
  have hv_int_cl : v ∈ interior (closure Ω) :=
    mem_interior.mpr ⟨Metric.ball v r, hball_cl, isOpen_ball, Metric.mem_ball_self hr⟩
  have hvΩ : v ∈ Ω := by rwa [hmesh.interior_closure] at hv_int_cl
  refine ⟨hvΩ, fun S hS hvS ↦ ?_⟩
  by_cases hv_int : v ∈ interior S.closedInterior
  · have hST : S = T := eq_of_mem_interior_closedInterior hmesh hS hT hv_int hvT
    subst hST; exact hc
  · rw [← closure_interior_closedInterior S] at hvS
    obtain ⟨z, hzS, hzB⟩ := Metric.mem_closure_iff.mp hvS r hr
    have hzv : z ≠ v := fun h ↦ hv_int (h ▸ hzS)
    have hzW : z ∈ W := hsub_W ⟨Metric.mem_ball_comm.mp hzB, hzv⟩
    obtain ⟨S₀, hS₀, hzS₀⟩ := mem_iUnion₂.mp hzW
    obtain ⟨hS₀_m, _, hS₀_c⟩ := (Finset.mem_filter.mp hS₀).2
    have hSeq : S = S₀ := eq_of_mem_interior_closedInterior hmesh hS hS₀_m hzS hzS₀
    subst hSeq
    exact hS₀_c

/-- **Shared-point agreement of boundary-zero, edge-compatible local functions**: if `fLoc` is
continuous on every `K.closedInterior`, vanishes on every boundary facet, and agrees across every
shared interior facet `simplexFace K₁ i₁ = simplexFace K₂ i₂`, then `fLoc` vanishes at every point
of `frontier Ω` and agrees at every shared point `x ∈ K₁.closedInterior ∩ K₂.closedInterior`. -/
theorem eqOn_closedInterior_of_ae_shared_facets {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (fLoc : ∀ K : Tri2, K ∈ mesh → Vec2 → ℝ)
    (hcont : ∀ K (hK : K ∈ mesh), ContinuousOn (fLoc K hK) K.closedInterior)
    (hbdry : ∀ K (hK : K ∈ mesh) (i : Fin 3), simplexFace K i ⊆ frontier Ω →
      (fLoc K hK) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K i)] 0)
    (hadj : ∀ K₁ (hK₁ : K₁ ∈ mesh) K₂ (hK₂ : K₂ ∈ mesh) (i₁ i₂ : Fin 3),
      simplexFace K₁ i₁ = simplexFace K₂ i₂ →
        (fLoc K₁ hK₁) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)] (fLoc K₂ hK₂)) :
    (∀ K (hK : K ∈ mesh) {x : Vec2}, x ∈ K.closedInterior → x ∈ frontier Ω → fLoc K hK x = 0) ∧
    (∀ K₁ (hK₁ : K₁ ∈ mesh) K₂ (hK₂ : K₂ ∈ mesh) {x : Vec2},
      x ∈ K₁.closedInterior → x ∈ K₂.closedInterior → fLoc K₁ hK₁ x = fLoc K₂ hK₂ x) := by
  have hbdry_pt : ∀ K (hK : K ∈ mesh) (i : Fin 3), simplexFace K i ⊆ frontier Ω →
      ∀ x ∈ simplexFace K i, fLoc K hK x = 0 := fun K hK i hsub x hx ↦
    eq_zero_of_continuousOn_simplexFace_ae_eq_zero K i
      ((hcont K hK).mono fun _ h ↦ (mem_simplexFace_iff.mp h).1) (hbdry K hK i hsub) x hx
  have hadj_pt : ∀ K₁ (hK₁ : K₁ ∈ mesh) K₂ (hK₂ : K₂ ∈ mesh) (i₁ i₂ : Fin 3),
      simplexFace K₁ i₁ = simplexFace K₂ i₂ → ∀ x ∈ simplexFace K₁ i₁,
        fLoc K₁ hK₁ x = fLoc K₂ hK₂ x := by
    intro K₁ hK₁ K₂ hK₂ i₁ i₂ hface x hx
    have hdiff_cont : ContinuousOn (fun y ↦ fLoc K₁ hK₁ y - fLoc K₂ hK₂ y) (simplexFace K₁ i₁) :=
      ((hcont K₁ hK₁).mono fun _ h ↦ (mem_simplexFace_iff.mp h).1).sub
        (hface ▸ (hcont K₂ hK₂).mono fun _ h ↦ (mem_simplexFace_iff.mp h).1)
    have hdiff_ae : (fun y ↦ fLoc K₁ hK₁ y - fLoc K₂ hK₂ y) =ᵐ[
        (μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)] 0 :=
      (hadj K₁ hK₁ K₂ hK₂ i₁ i₂ hface).mono fun y hy ↦ sub_eq_zero.mpr hy
    exact sub_eq_zero.mp (eq_zero_of_continuousOn_simplexFace_ae_eq_zero K₁ i₁ hdiff_cont
      hdiff_ae x hx)
  refine ⟨fun K hK x hxK hxfr ↦ ?_, fun K₁ hK₁ K₂ hK₂ x hx₁ hx₂ ↦ ?_⟩
  · by_contra hne
    have hΩ := (fan_walk_eq_at_point hmesh fLoc hbdry_pt hadj_pt hK hxK rfl hne).1
    exact (hmesh.isOpen.frontier_eq ▸ hxfr).2 hΩ
  · by_cases hc0 : fLoc K₁ hK₁ x = 0
    · by_contra hne
      have hne' : fLoc K₂ hK₂ x ≠ 0 := fun h0 ↦ hne (hc0.trans h0.symm)
      have h2 := (fan_walk_eq_at_point hmesh fLoc hbdry_pt hadj_pt hK₂ hx₂ rfl hne').2 K₁ hK₁ hx₁
      exact hne' (h2.symm.trans hc0)
    · exact ((fan_walk_eq_at_point hmesh fLoc hbdry_pt hadj_pt hK₁ hx₁ rfl hc0).2
        K₂ hK₂ hx₂).symm

/-- Glue a boundary-zero, edge-compatible family of local HCT functions `(vLoc K hK)_{K ∈ mesh}`
into a global element of `globalHctZeroSpace hmesh k`. -/
noncomputable def globalHctZeroOfLocalFamily {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (vLoc : ∀ K : Tri2, K ∈ mesh → hctLocalSpace K k)
    (hbdry : ∀ K (hK : K ∈ mesh) (i : Fin 3), simplexFace K i ⊆ frontier Ω →
      (vLoc K hK : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K i)] 0)
    (hadj : ∀ K₁ (hK₁ : K₁ ∈ mesh) K₂ (hK₂ : K₂ ∈ mesh) (i₁ i₂ : Fin 3),
      simplexFace K₁ i₁ = simplexFace K₂ i₂ →
        (vLoc K₁ hK₁ : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)]
          (vLoc K₂ hK₂ : Vec2 → ℝ)) :
    globalHctZeroSpace hmesh k :=
  have hagree := eqOn_closedInterior_of_ae_shared_facets hmesh
    (fun K hK ↦ (vLoc K hK : Vec2 → ℝ))
    (fun K hK ↦ by
      simpa only [closure_interior_closedInterior K] using (vLoc K hK).continuousOn_closure)
    hbdry hadj
  let g : Vec2 → ℝ := fun x ↦
    @dite ℝ (x ∈ ⋃ K ∈ mesh, K.closedInterior) (Classical.dec _)
      (fun hx ↦
        let K := Classical.choose (mem_iUnion₂.mp hx)
        have hK : K ∈ mesh := (Classical.choose_spec (mem_iUnion₂.mp hx)).1
        vLoc K hK x)
      (fun _ ↦ 0)
  have hg_eqOn : ∀ K (hK : K ∈ mesh), EqOn g (vLoc K hK : Vec2 → ℝ) K.closedInterior := by
    intro K hK x hxK
    have hx : x ∈ ⋃ S ∈ mesh, S.closedInterior := mem_biUnion hK hxK
    dsimp only [g]
    rw [dite_eq_left hx]
    let S := Classical.choose (mem_iUnion₂.mp hx)
    have hS : S ∈ mesh := (Classical.choose_spec (mem_iUnion₂.mp hx)).1
    have hxS : x ∈ S.closedInterior := (Classical.choose_spec (mem_iUnion₂.mp hx)).2
    exact hagree.2 S hS K hK hxS hxK
  let vFE : ConformingScalarFE (isConformingMesh_globalHctMesh hmesh) k :=
    { toFun := g
      mem_submodule' := by
        rw [mem_lagrangeSimplexSubmodule_iff]
        refine ⟨?_, fun T hT ↦ ?_⟩
        · rw [← hmesh.iUnion_closedInterior]
          refine continuousOn_biUnion_closed mesh (fun K ↦ K.closedInterior)
            (fun K _ ↦ isClosed_closedInterior K) g fun K hK ↦ ?_
          have hc : ContinuousOn (vLoc K hK : Vec2 → ℝ) K.closedInterior := by
            simpa only [closure_interior_closedInterior K] using (vLoc K hK).continuousOn_closure
          exact hc.congr fun _ hx ↦ hg_eqOn K hK hx
        · obtain ⟨K, hK, i, rfl⟩ := mem_hctRefinedMesh_iff.mp hT
          have hTi : hctSubTriangle K i ∈ hctMesh K := mem_hctMesh_iff.mpr ⟨i, rfl⟩
          let p := localPolyRep hTi (ConformingFE.toSubmoduleLM (vLoc K hK))
          exact ⟨p.1, p.2, fun x hx ↦
            (hg_eqOn K hK (hctSubTriangle_closedInterior_subset K i hx)).trans
              (eqOn_localPolyRep hTi (ConformingFE.toSubmoduleLM (vLoc K hK)) hx)⟩
      eq_zero_of_notMem' := fun x hx ↦ by
        rw [← hmesh.iUnion_closedInterior] at hx
        dsimp only [g]
        exact dite_eq_right hx }
  ⟨vFE, fun b hb x hx ↦ by
    have hxfr : x ∈ frontier Ω := (mem_boundaryMeshFacets_iff.mp hb).2 hx
    rcases mem_hctRefinedMesh_iff.mp (mem_boundaryMeshFacets_iff.mp hb).1 with ⟨K, hK, i, hTi⟩
    have hxK : x ∈ K.closedInterior :=
      hctSubTriangle_closedInterior_subset K i (hTi ▸ (mem_simplexFace_iff.mp hx).1)
    change g x = 0
    exact (hg_eqOn K hK hxK).trans (hagree.1 K hK hxK hxfr)⟩

theorem globalHctZeroRestrict_globalHctZeroOfLocalFamily {Ω : Set Vec2} {mesh : Finset Tri2}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (vLoc : ∀ K : Tri2, K ∈ mesh → hctLocalSpace K k)
    (hbdry : ∀ K (hK : K ∈ mesh) (i : Fin 3), simplexFace K i ⊆ frontier Ω →
      (vLoc K hK : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K i)] 0)
    (hadj : ∀ K₁ (hK₁ : K₁ ∈ mesh) K₂ (hK₂ : K₂ ∈ mesh) (i₁ i₂ : Fin 3),
      simplexFace K₁ i₁ = simplexFace K₂ i₂ →
        (vLoc K₁ hK₁ : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)]
          (vLoc K₂ hK₂ : Vec2 → ℝ))
    (K : Tri2) (hK : K ∈ mesh) :
    globalHctZeroRestrict hmesh k K hK
      (globalHctZeroOfLocalFamily hmesh k vLoc hbdry hadj) = vLoc K hK := by
  apply ConformingFE.ext_iff_eqOn_closure.mpr
  intro x hx
  rw [closure_interior_closedInterior K] at hx
  rw [globalHctZeroRestrict_apply hmesh k K hK _ hx]
  have hagree := eqOn_closedInterior_of_ae_shared_facets hmesh
    (fun S hS ↦ (vLoc S hS : Vec2 → ℝ))
    (fun S hS ↦ by
      simpa only [closure_interior_closedInterior S] using (vLoc S hS).continuousOn_closure)
    hbdry hadj
  have hxU : x ∈ ⋃ S ∈ mesh, S.closedInterior := mem_biUnion hK hx
  change (@dite ℝ (x ∈ ⋃ S ∈ mesh, S.closedInterior) (Classical.dec _)
    (fun hxu ↦ vLoc (Classical.choose (mem_iUnion₂.mp hxu))
      (Classical.choose_spec (mem_iUnion₂.mp hxu)).1 x)
    (fun _ ↦ 0)) = vLoc K hK x
  rw [dite_eq_left hxU]
  let S := Classical.choose (mem_iUnion₂.mp hxU)
  have hS : S ∈ mesh := (Classical.choose_spec (mem_iUnion₂.mp hxU)).1
  have hxS : x ∈ S.closedInterior := (Classical.choose_spec (mem_iUnion₂.mp hxU)).2
  exact hagree.2 S hS K hK hxS hx

end GluingLocalHctFamilies

end Papers.arxiv_2309_09660

end
