module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity and
   deformation of generalized sphere packings on 3-dimensional manifolds with boundary",
   arXiv:2309.01205, https://arxiv.org/abs/2309.01205. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01205.IdealTriangulation
public import Papers.arxiv_2309_01205.Jacobian

/-!
# Global Rigidity of Generalized Sphere Packing Metrics on Ideal 3-Manifold Triangulations

This module formalizes the global admissible space, combinatorial Ricci and scalar curvatures,
discrete Gauss–Bonnet formula, negative-definite global curvature Jacobian, strictly convex energy
potential, global rigidity theorem, and smooth open-embedding / local inverse ball properties for
generalized sphere packing metrics on ideally triangulated compact 3-dimensional manifolds with
boundary from Sections 1–4 of Xu Xu and Chao Zheng, *Rigidity and deformation of generalized sphere
packings on 3-dimensional manifolds with boundary*
(`tangential_sphere_packing.tex`).

## Main declarations

- `Papers.arxiv_2309_01205.IsGeneralizedSpherePackingMetric`,
  `Papers.arxiv_2309_01205.isGeneralizedSpherePackingMetric_iff`,
  `Papers.arxiv_2309_01205.admissibleSpace`, `Papers.arxiv_2309_01205.mem_admissibleSpace_iff`,
  `Papers.arxiv_2309_01205.isGeneralizedSpherePackingMetric_iff_forall_pos`,
  `Papers.arxiv_2309_01205.admissibleSpace_eq_posOrthant`,
  `Papers.arxiv_2309_01205.admissibleSpace_nonempty`,
  `Papers.arxiv_2309_01205.isOpen_admissibleSpace`,
  `Papers.arxiv_2309_01205.convex_admissibleSpace`,
  `Papers.arxiv_2309_01205.contractibleSpace_tetraAdmissibleSpace`,
  `Papers.arxiv_2309_01205.simplyConnectedSpace_tetraAdmissibleSpace`,
  `Papers.arxiv_2309_01205.contractibleSpace_admissibleSpace`,
  `Papers.arxiv_2309_01205.simplyConnectedSpace_admissibleSpace`: global generalized sphere
  packing metrics and openness, convexity, contractibility, and simple connectivity of $\Omega$.
- `Papers.arxiv_2309_01205.dihedralAngleOnTetra`,
  `Papers.arxiv_2309_01205.dihedralAngleOnTetra_eq_spDihedralAngle`,
  `Papers.arxiv_2309_01205.vertexTriangleAreaOnTetra`,
  `Papers.arxiv_2309_01205.vertexTriangleAreaOnTetra_eq_spVertexTriangleArea`,
  `Papers.arxiv_2309_01205.vertexTriangleAreaOnTetra_eq_sum_spVertexTriangleArea`,
  `Papers.arxiv_2309_01205.edgeRicciCurvature`, `Papers.arxiv_2309_01205.boundaryArea`,
  `Papers.arxiv_2309_01205.scalarCurvature`,
  `Papers.arxiv_2309_01205.scalarCurvature_eq_two_pi_eulerChar_add_area`,
  `Papers.arxiv_2309_01205.contDiffOn_scalarCurvature`: order-independent tetrahedral angles and
  areas, combinatorial curvatures, discrete Gauss–Bonnet, and $C^\infty$ smoothness on $\Omega$.
- `Papers.arxiv_2309_01205.curvatureJacobian`,
  `Papers.arxiv_2309_01205.curvatureJacobian_apply_diag`,
  `Papers.arxiv_2309_01205.curvatureJacobian_apply_of_ne`,
  `Papers.arxiv_2309_01205.hasFDerivAt_scalarCurvature`,
  `Papers.arxiv_2309_01205.curvatureJacobian_isSymm`,
  `Papers.arxiv_2309_01205.neg_curvatureJacobian_posDef`,
  `Papers.arxiv_2309_01205.contDiffOn_curvatureJacobian_apply`: global curvature Jacobian
  $\Lambda = (\partial K_i / \partial r_j)$, symmetry, and negative definiteness on $\Omega$.
- `Papers.arxiv_2309_01205.energyPotential`, `Papers.arxiv_2309_01205.contDiffOn_energyPotential`,
  `Papers.arxiv_2309_01205.hasFDerivAt_energyPotential`,
  `Papers.arxiv_2309_01205.strictConvexOn_energyPotential`,
  `Papers.arxiv_2309_01205.scalarCurvature_injOn_admissibleSpace`,
  `Papers.arxiv_2309_01205.eq_of_scalarCurvature_eq`,
  `Papers.arxiv_2309_01205.smooth_openEmbedding_scalarCurvature`,
  `Papers.arxiv_2309_01205.isOpen_image_scalarCurvature`,
  `Papers.arxiv_2309_01205.isOpenEmbedding_scalarCurvature`,
  `Papers.arxiv_2309_01205.exists_ball_scalarCurvature_preimage_lt`,
  `Papers.arxiv_2309_01205.exists_ball_curvature_preimage_lt`: energy potential $G$, strict
  convexity, global rigidity, smooth open embedding, and preimage ball control.
- `Papers.arxiv_2309_01205.isGeneralizedSpherePackingMetric_const_one_standardFourSimplexBoundary`,
  `Papers.arxiv_2309_01205.not_isGeneralizedSpherePackingMetric_zero_standardFourSimplexBoundary`,
  `Papers.arxiv_2309_01205.scalarCurvature_standardFourSimplexBoundary_const_one`,
  `Papers.arxiv_2309_01205.scalarCurvature_standardFourSimplexBoundary_const_one_ne_const_two`,
  `Papers.arxiv_2309_01205.neg_curvatureJacobian_standardFourSimplexBoundary_const_one_posDef`:
  concrete `[Nontrivial]` witnesses on $\partial\Delta^4$ (`Fin 5`).

## Source correspondence

Read against `tangential_sphere_packing.tex`:
- `\label{Def: GSP metric}`: `IsGeneralizedSpherePackingMetric`, `admissibleSpace`.
- `\label{Thm: AS connected}`: `contractibleSpace_tetraAdmissibleSpace`,
  `simplyConnectedSpace_tetraAdmissibleSpace`.
- `\label{Cor: AS connected}`: `isGeneralizedSpherePackingMetric_iff_forall_pos`,
  `admissibleSpace_eq_posOrthant`, `admissibleSpace_nonempty`, `isOpen_admissibleSpace`,
  `convex_admissibleSpace`, `contractibleSpace_admissibleSpace`,
  `simplyConnectedSpace_admissibleSpace`.
- `\label{Def: CSC}`: `dihedralAngleOnTetra`, `vertexTriangleAreaOnTetra`, `edgeRicciCurvature`,
  `boundaryArea`, `scalarCurvature`, `scalarCurvature_eq_two_pi_eulerChar_add_area`,
  `contDiffOn_scalarCurvature`.
- `\label{Cor: matrix 1}`: `curvatureJacobian`, `hasFDerivAt_scalarCurvature`,
  `curvatureJacobian_isSymm`, `neg_curvatureJacobian_posDef`.
- `\label{section 4}` and `\label{Thm: result 1}`: `energyPotential`,
  `contDiffOn_energyPotential`, `hasFDerivAt_energyPotential`, `strictConvexOn_energyPotential`,
  `scalarCurvature_injOn_admissibleSpace`, `eq_of_scalarCurvature_eq`,
  `smooth_openEmbedding_scalarCurvature`, `isOpen_image_scalarCurvature`,
  `isOpenEmbedding_scalarCurvature`, `exists_ball_curvature_preimage_lt`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2309_01205

/-! ### 1. Generalized Sphere Packing Metrics and Admissible Space -/

/-- Contractibility of the single-tetrahedron admissible space `tetraAdmissibleSpace`. -/
theorem contractibleSpace_tetraAdmissibleSpace : ContractibleSpace tetraAdmissibleSpace :=
  convex_tetraAdmissibleSpace.contractibleSpace
    ⟨fun _ ↦ 1, tetraAdmissibleSpace_eq_posOrthant ▸ fun _ ↦ one_pos⟩

/-- Simple connectivity of the single-tetrahedron admissible space `tetraAdmissibleSpace`. -/
theorem simplyConnectedSpace_tetraAdmissibleSpace : SimplyConnectedSpace tetraAdmissibleSpace :=
  @SimplyConnectedSpace.ofContractible _ _ contractibleSpace_tetraAdmissibleSpace

section AdmissibleSpace

variable {V : Type*} [Fintype V]

/-- A **generalized sphere packing metric** on a finite-vertex abstract simplicial complex `K` is a
strictly positive radius assignment `r : V → ℝ` whose pairwise sums `r a + r b` determine a genuine
non-degenerate hyper-ideal tetrahedron on every `σ ∈ tetrahedra K`. -/
def IsGeneralizedSpherePackingMetric (K : AbstractSimplicialComplex V) (r : V → ℝ) : Prop :=
  (∀ i : V, 0 < r i) ∧ ∀ σ ∈ tetrahedra K, IsHyperidealTetrahedron (fun a b : σ ↦ r a.1 + r b.1)

/-- Definitional unfolding of `IsGeneralizedSpherePackingMetric`. -/
theorem isGeneralizedSpherePackingMetric_def (K : AbstractSimplicialComplex V) (r : V → ℝ) :
    IsGeneralizedSpherePackingMetric K r ↔
      (∀ i : V, 0 < r i) ∧
        ∀ σ ∈ tetrahedra K, IsHyperidealTetrahedron (fun a b : σ ↦ r a.1 + r b.1) := Iff.rfl

/-- Characterization of `IsGeneralizedSpherePackingMetric K r`. -/
@[simp, grind =]
theorem isGeneralizedSpherePackingMetric_iff {K : AbstractSimplicialComplex V} {r : V → ℝ} :
    IsGeneralizedSpherePackingMetric K r ↔
      (∀ i : V, 0 < r i) ∧
        ∀ σ ∈ tetrahedra K, IsHyperidealTetrahedron (fun a b : σ ↦ r a.1 + r b.1) := Iff.rfl

/-- The **admissible space** $\Omega(K)$ of generalized sphere packing metrics on `K`. -/
def admissibleSpace (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  {r | IsGeneralizedSpherePackingMetric K r}

/-- Definitional equation for `admissibleSpace`. -/
theorem admissibleSpace_def (K : AbstractSimplicialComplex V) :
    admissibleSpace K = {r | IsGeneralizedSpherePackingMetric K r} := rfl

/-- Membership characterization for `admissibleSpace K`. -/
@[simp, grind =]
theorem mem_admissibleSpace_iff {K : AbstractSimplicialComplex V} {r : V → ℝ} :
    r ∈ admissibleSpace K ↔ IsGeneralizedSpherePackingMetric K r := Iff.rfl

/-- Every strictly positive radius assignment `r : V → ℝ` automatically satisfies the hyper-ideal
non-degeneracy condition on every tetrahedron of `K`. -/
theorem isGeneralizedSpherePackingMetric_iff_forall_pos
    {K : AbstractSimplicialComplex V} {r : V → ℝ} :
    IsGeneralizedSpherePackingMetric K r ↔ ∀ i : V, 0 < r i := by
  rw [isGeneralizedSpherePackingMetric_iff]
  refine ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, fun σ hσ ↦ ?_⟩⟩
  have hcard : Fintype.card σ = 4 := (Fintype.card_coe σ).trans (mem_tetrahedra_iff.mp hσ).2
  exact isHyperidealTetrahedron_spherePacking hcard fun a ↦ hr a.1

/-- **Characterization of the global admissible space**: `admissibleSpace K` equals the positive
orthant `{r : V → ℝ | ∀ i, 0 < r i}`. -/
theorem admissibleSpace_eq_posOrthant (K : AbstractSimplicialComplex V) :
    admissibleSpace K = {r : V → ℝ | ∀ i, 0 < r i} := by
  ext r
  rw [mem_admissibleSpace_iff, isGeneralizedSpherePackingMetric_iff_forall_pos, Set.mem_ofPred_eq]

/-- Every positive constant vector belongs to `admissibleSpace K`. -/
theorem const_mem_admissibleSpace (K : AbstractSimplicialComplex V) {c : ℝ} (hc : 0 < c) :
    (fun _ : V ↦ c) ∈ admissibleSpace K := by
  rw [admissibleSpace_eq_posOrthant]; exact fun _ ↦ hc

/-- The unit radius vector `fun _ ↦ 1` belongs to `admissibleSpace K`. -/
theorem const_one_mem_admissibleSpace (K : AbstractSimplicialComplex V) :
    (fun _ : V ↦ (1 : ℝ)) ∈ admissibleSpace K :=
  const_mem_admissibleSpace K one_pos

/-- The admissible space `admissibleSpace K` is nonempty. -/
theorem admissibleSpace_nonempty (K : AbstractSimplicialComplex V) :
    (admissibleSpace K).Nonempty :=
  ⟨fun _ ↦ 1, const_one_mem_admissibleSpace K⟩

/-- Openness of `admissibleSpace K` in `V → ℝ`. -/
theorem isOpen_admissibleSpace (K : AbstractSimplicialComplex V) :
    IsOpen (admissibleSpace K) := by
  rw [admissibleSpace_eq_posOrthant,
    show {r : V → ℝ | ∀ i, 0 < r i} = ⋂ i : V, (fun r : V → ℝ ↦ r i) ⁻¹' Set.Ioi 0 by ext r; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- Convexity of `admissibleSpace K` in `V → ℝ`. -/
theorem convex_admissibleSpace (K : AbstractSimplicialComplex V) :
    Convex ℝ (admissibleSpace K) := by
  rw [admissibleSpace_eq_posOrthant]
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; rw [hab, zero_smul, zero_add, one_smul]; exact hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

/-- Contractibility of the global admissible space `admissibleSpace K`. -/
theorem contractibleSpace_admissibleSpace (K : AbstractSimplicialComplex V) :
    ContractibleSpace (admissibleSpace K) :=
  (convex_admissibleSpace K).contractibleSpace (admissibleSpace_nonempty K)

/-- Simple connectivity of the global admissible space `admissibleSpace K`. -/
theorem simplyConnectedSpace_admissibleSpace (K : AbstractSimplicialComplex V) :
    SimplyConnectedSpace (admissibleSpace K) :=
  @SimplyConnectedSpace.ofContractible _ _ (contractibleSpace_admissibleSpace K)

end AdmissibleSpace

/-! ### 2. Tetrahedral Dihedral Angles, Combinatorial Curvatures, and Discrete Gauss–Bonnet -/

section TetraAnglesAndArea

variable {V : Type*} [DecidableEq V]

private lemma half_sum_pair_of_symm {s : Finset V} {k h : V}
    (hs : s = {k, h}) (hkh : k ≠ h) {F : V → V → ℝ} (hF : ∀ x y, F x y = F y x) :
    (1 / 2 : ℝ) * (∑ x ∈ s, ∑ y ∈ s.erase x, F x y) = F k h := by
  have herase_k : ({k, h} : Finset V).erase k = {h} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr hkh)
  have herase_h : ({k, h} : Finset V).erase h = {k} := by
    rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hkh.symm)]
  rw [hs, Finset.sum_pair hkh, herase_k, herase_h, Finset.sum_singleton, Finset.sum_singleton,
    hF h k]
  ring

private lemma erase_triple_first {j k h : V} (hjk : j ≠ k) (hjh : j ≠ h) :
    ({j, k, h} : Finset V).erase j = {k, h} :=
  Finset.erase_insert (by simp [hjk, hjh])

private lemma triple_swap_12 (j k h : V) : ({j, k, h} : Finset V) = {k, j, h} := by
  ext x; simp [or_left_comm]

private lemma triple_cycle_3 (j k h : V) : ({j, k, h} : Finset V) = {h, j, k} := by
  ext x; simp; tauto

private lemma sixth_sum_triple_of_symm {τ : Finset V} {j k h : V}
    (hτ : τ = {j, k, h}) (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h)
    {G : V → V → V → ℝ} (hG12 : ∀ x y z, G x y z = G y x z)
    (hG23 : ∀ x y z, G x y z = G x z y) :
    (1 / 6 : ℝ) * (∑ a ∈ τ, ∑ b ∈ τ.erase a, ∑ c ∈ (τ.erase a).erase b, G a b c) = G j k h := by
  have hj_not : j ∉ ({k, h} : Finset V) := by simp [hjk, hjh]
  have ej : ({j, k, h} : Finset V).erase j = {k, h} := erase_triple_first hjk hjh
  have ek : ({j, k, h} : Finset V).erase k = {j, h} := by
    rw [triple_swap_12, erase_triple_first hjk.symm hkh]
  have eh : ({j, k, h} : Finset V).erase h = {j, k} := by
    rw [triple_cycle_3, erase_triple_first hjh.symm hkh.symm]
  have sj : (∑ b ∈ ({k, h} : Finset V), ∑ c ∈ ({k, h} : Finset V).erase b, G j b c) =
      2 * G j k h := by
    linarith [half_sum_pair_of_symm (s := {k, h}) rfl hkh (F := fun b c ↦ G j b c)
      (fun x y ↦ hG23 j x y)]
  have sk : (∑ b ∈ ({j, h} : Finset V), ∑ c ∈ ({j, h} : Finset V).erase b, G k b c) =
      2 * G j k h := by
    have h2 := half_sum_pair_of_symm (s := {j, h}) rfl hjh (F := fun b c ↦ G k b c)
      (fun x y ↦ hG23 k x y)
    rw [hG12 k j h] at h2; linarith
  have sh : (∑ b ∈ ({j, k} : Finset V), ∑ c ∈ ({j, k} : Finset V).erase b, G h b c) =
      2 * G j k h := by
    have h2 := half_sum_pair_of_symm (s := {j, k}) rfl hjk (F := fun b c ↦ G h b c)
      (fun x y ↦ hG23 h x y)
    rw [hG12 h j k, hG23 j h k] at h2; linarith
  rw [hτ, Finset.sum_insert hj_not, Finset.sum_pair hkh, ej, ek, eh, sj, sk, sh]
  ring

/-- Order-independent **dihedral angle** $\beta_{\sigma, i, j}$ along edge `{i, j}` inside a
4-vertex simplex `σ` for sphere-packing radii `r : V → ℝ`. -/
noncomputable def dihedralAngleOnTetra (r : V → ℝ) (σ : Finset V) (i j : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ (σ.erase i).erase j, ∑ h ∈ ((σ.erase i).erase j).erase k,
    spDihedralAngle (r i) (r j) (r k) (r h)

/-- Definitional equation for `dihedralAngleOnTetra`. -/
theorem dihedralAngleOnTetra_def (r : V → ℝ) (σ : Finset V) (i j : V) :
    dihedralAngleOnTetra r σ i j =
      (1 / 2 : ℝ) * ∑ k ∈ (σ.erase i).erase j, ∑ h ∈ ((σ.erase i).erase j).erase k,
        spDihedralAngle (r i) (r j) (r k) (r h) := rfl

private lemma dihedralAngleOnTetra_eq_of_erase_eq_pair (r : V → ℝ)
    {σ : Finset V} {i j k h : V} (herase : (σ.erase i).erase j = {k, h}) (hkh : k ≠ h) :
    dihedralAngleOnTetra r σ i j = spDihedralAngle (r i) (r j) (r k) (r h) := by
  rw [dihedralAngleOnTetra_def]
  exact half_sum_pair_of_symm herase hkh fun x y ↦ spDihedralAngle_comm_back (r i) (r j) (r x) (r y)

/-- On `σ = {i, j, k, h}` with `i, j, k, h` pairwise distinct, `dihedralAngleOnTetra r σ i j`
equals `spDihedralAngle (r i) (r j) (r k) (r h)`. -/
theorem dihedralAngleOnTetra_eq_spDihedralAngle (r : V → ℝ) {σ : Finset V} {i j k h : V}
    (hσ : σ = {i, j, k, h}) (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h)
    (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    dihedralAngleOnTetra r σ i j = spDihedralAngle (r i) (r j) (r k) (r h) := by
  refine dihedralAngleOnTetra_eq_of_erase_eq_pair r ?_ hkh
  rw [hσ, Finset.erase_insert (by simp [hij, hik, hih]), erase_triple_first hjk hjh]

/-- Order-independent **hyperbolic area** $\mathrm{Area}(\triangle_{\sigma, i}) =
\pi - \sum_{j \in \sigma \setminus \{i\}} \beta_{\sigma, i, j}$ of the vertex triangle at `i`. -/
noncomputable def vertexTriangleAreaOnTetra (r : V → ℝ) (σ : Finset V) (i : V) : ℝ :=
  Real.pi - ∑ j ∈ σ.erase i, dihedralAngleOnTetra r σ i j

/-- Definitional equation for `vertexTriangleAreaOnTetra`. -/
theorem vertexTriangleAreaOnTetra_def (r : V → ℝ) (σ : Finset V) (i : V) :
    vertexTriangleAreaOnTetra r σ i = Real.pi - ∑ j ∈ σ.erase i, dihedralAngleOnTetra r σ i j :=
  rfl

private lemma vertexTriangleAreaOnTetra_eq_of_erase_eq_triple (r : V → ℝ) {σ : Finset V}
    {i j k h : V} (herase : σ.erase i = {j, k, h}) (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    vertexTriangleAreaOnTetra r σ i = spVertexTriangleArea (r i) (r j) (r k) (r h) := by
  have hj_not : j ∉ ({k, h} : Finset V) := by simp [hjk, hjh]
  have dj := dihedralAngleOnTetra_eq_of_erase_eq_pair r
    (by rw [herase, erase_triple_first hjk hjh]) hkh
  have dk := dihedralAngleOnTetra_eq_of_erase_eq_pair r
    (by rw [herase, triple_swap_12, erase_triple_first hjk.symm hkh]) hjh
  have dh := dihedralAngleOnTetra_eq_of_erase_eq_pair r
    (by rw [herase, triple_cycle_3, erase_triple_first hjh.symm hkh.symm]) hjk
  rw [vertexTriangleAreaOnTetra_def, herase, Finset.sum_insert hj_not, Finset.sum_pair hkh,
    dj, dk, dh, spVertexTriangleArea_def, add_assoc]

/-- On `σ = {i, j, k, h}` with `i, j, k, h` pairwise distinct, `vertexTriangleAreaOnTetra r σ i`
equals `spVertexTriangleArea (r i) (r j) (r k) (r h)`. -/
theorem vertexTriangleAreaOnTetra_eq_spVertexTriangleArea (r : V → ℝ) {σ : Finset V} {i j k h : V}
    (hσ : σ = {i, j, k, h}) (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h)
    (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    vertexTriangleAreaOnTetra r σ i = spVertexTriangleArea (r i) (r j) (r k) (r h) :=
  vertexTriangleAreaOnTetra_eq_of_erase_eq_triple r
    (by rw [hσ, Finset.erase_insert (by simp [hij, hik, hih])]) hjk hjh hkh

/-- Symmetrized sum representation of `vertexTriangleAreaOnTetra` over all 6 orderings of the
three remaining vertices of a 4-vertex simplex `σ` containing `i`. -/
theorem vertexTriangleAreaOnTetra_eq_sum_spVertexTriangleArea (r : V → ℝ) {σ : Finset V} {i : V}
    (hcard : σ.card = 4) (hi : i ∈ σ) :
    vertexTriangleAreaOnTetra r σ i =
      (1 / 6 : ℝ) * ∑ j ∈ σ.erase i, ∑ k ∈ (σ.erase i).erase j,
        ∑ h ∈ ((σ.erase i).erase j).erase k,
          spVertexTriangleArea (r i) (r j) (r k) (r h) := by
  obtain ⟨j, k, h, hjk, hjh, hkh, herase⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem hi, hcard])
  rw [vertexTriangleAreaOnTetra_eq_of_erase_eq_triple r herase hjk hjh hkh]
  symm
  exact sixth_sum_triple_of_symm herase hjk hjh hkh
    (fun x y z ↦ spVertexTriangleArea_comm_23 (r i) (r x) (r y) (r z))
    (fun x y z ↦ spVertexTriangleArea_comm_34 (r i) (r x) (r y) (r z))

end TetraAnglesAndArea

section CombinatorialCurvature

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **combinatorial Ricci curvature** $K_{ij} = 2\pi - \sum_{\sigma \ni i, j}
\beta_{\sigma, i, j}$ along edge `{i, j}` in a finite-vertex simplicial complex `K`. -/
noncomputable def edgeRicciCurvature (K : AbstractSimplicialComplex V) (r : V → ℝ) (i j : V) : ℝ :=
  2 * Real.pi -
    ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ), dihedralAngleOnTetra r σ i j

/-- Definitional equation for `edgeRicciCurvature`. -/
theorem edgeRicciCurvature_def (K : AbstractSimplicialComplex V) (r : V → ℝ) (i j : V) :
    edgeRicciCurvature K r i j =
      2 * Real.pi -
        ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ), dihedralAngleOnTetra r σ i j := rfl

/-- The **boundary component hyperbolic area** $\mathrm{Area}(\Sigma_i) =
\sum_{\sigma \ni i} \mathrm{Area}(\triangle_{\sigma, i})$ at hyper-ideal vertex `i`. -/
noncomputable def boundaryArea (K : AbstractSimplicialComplex V) (r : V → ℝ) (i : V) : ℝ :=
  ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), vertexTriangleAreaOnTetra r σ i

/-- Definitional equation for `boundaryArea`. -/
theorem boundaryArea_def (K : AbstractSimplicialComplex V) (r : V → ℝ) (i : V) :
    boundaryArea K r i =
      ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), vertexTriangleAreaOnTetra r σ i := rfl

/-- Strict positivity of `boundaryArea K r i` on an ideal 3-manifold triangulation `K` for
`r ∈ admissibleSpace K`. -/
theorem boundaryArea_pos (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {r : V → ℝ} (hr : r ∈ admissibleSpace K) (i : V) : 0 < boundaryArea K r i := by
  have hpos := isGeneralizedSpherePackingMetric_iff_forall_pos.mp (mem_admissibleSpace_iff.mp hr)
  obtain ⟨σ₀, hσ₀, hi₀⟩ := exists_mem_tetrahedra_of_vertex K i
  rw [boundaryArea_def]
  refine Finset.sum_pos (fun σ hσ ↦ ?_) ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hi₀⟩⟩
  obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
  obtain ⟨j, k, h, hjk, hjh, hkh, herase⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem hiσ, (mem_tetrahedra_iff.mp hσt).2])
  rw [vertexTriangleAreaOnTetra_eq_of_erase_eq_triple r herase hjk hjh hkh]
  exact spVertexTriangleArea_pos (hpos i) (hpos j) (hpos k) (hpos h)

/-- The **combinatorial scalar curvature** $K_i = \sum_{j \in V_i} K_{ij}$ at vertex `i` of `K`. -/
noncomputable def scalarCurvature (K : AbstractSimplicialComplex V) (r : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ boundaryVertices K i, edgeRicciCurvature K r i j

/-- Definitional equation for `scalarCurvature`. -/
theorem scalarCurvature_def (K : AbstractSimplicialComplex V) (r : V → ℝ) (i : V) :
    scalarCurvature K r i = ∑ j ∈ boundaryVertices K i, edgeRicciCurvature K r i j := rfl

/-- **Discrete Gauss–Bonnet formula for combinatorial scalar curvature**: on an ideal 3-manifold
triangulation `K`, $K_i(r) = 2\pi \chi(\Sigma_i) + \mathrm{Area}(\Sigma_i)(r)$. -/
theorem scalarCurvature_eq_two_pi_eulerChar_add_area
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (r : V → ℝ) (i : V) :
    scalarCurvature K r i = 2 * Real.pi * (boundaryEulerChar K i : ℝ) + boundaryArea K r i := by
  simp only [scalarCurvature_def, edgeRicciCurvature_def, boundaryArea_def,
    vertexTriangleAreaOnTetra_def]
  exact discrete_gauss_bonnet_identity K (dihedralAngleOnTetra r) i

/-- **$C^\infty$ smoothness of `scalarCurvature K` on `admissibleSpace K`**. -/
theorem contDiffOn_scalarCurvature
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    ContDiffOn ℝ (⊤ : ℕ∞) (scalarCurvature K) (admissibleSpace K) := by
  rw [contDiffOn_pi]
  intro i r hr
  have hpos := isGeneralizedSpherePackingMetric_iff_forall_pos.mp (mem_admissibleSpace_iff.mp hr)
  have hc (v : V) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : V → ℝ ↦ z v) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v).contDiff.contDiffAt
  have heq : (fun z : V → ℝ ↦ scalarCurvature K z i) =
      fun z : V → ℝ ↦ 2 * Real.pi * (boundaryEulerChar K i : ℝ) +
        ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
          (1 / 6 : ℝ) * ∑ j ∈ σ.erase i, ∑ k ∈ (σ.erase i).erase j,
            ∑ h ∈ ((σ.erase i).erase j).erase k,
              spVertexTriangleArea (z i) (z j) (z k) (z h) := by
    ext z
    rw [scalarCurvature_eq_two_pi_eulerChar_add_area, boundaryArea_def]
    refine congrArg _ (Finset.sum_congr rfl fun σ hσ ↦ ?_)
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    exact vertexTriangleAreaOnTetra_eq_sum_spVertexTriangleArea z (mem_tetrahedra_iff.mp hσt).2 hiσ
  rw [heq]
  refine (contDiffAt_const.add ?_).contDiffWithinAt
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul ?_
  refine ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun h _ ↦ ?_
  exact contDiffAt_spVertexTriangleArea_comp (hc i) (hc j) (hc k) (hc h)
    (hpos i) (hpos j) (hpos k) (hpos h)

end CombinatorialCurvature

/-! ### 3. Global Curvature Jacobian: Symmetry and Negative Definiteness -/

section TetraJacobianHelpers

private lemma spAreaPartialOffDiag_comm_back (ri rj rk rh : ℝ) :
    spAreaPartialOffDiag ri rj rk rh = spAreaPartialOffDiag ri rj rh rk := by
  rw [spAreaPartialOffDiag_def, spAreaPartialOffDiag_def, tetraQ2_comm_34,
    show polyO (Real.tanh ri) (Real.tanh rj) (Real.tanh rk) (Real.tanh rh) =
      polyO (Real.tanh ri) (Real.tanh rj) (Real.tanh rh) (Real.tanh rk) by
      rw [polyO_def, polyO_def]; ring]
  ring

private lemma spAreaPartialDiag_comm_23 (ri rj rk rh : ℝ) :
    spAreaPartialDiag ri rj rk rh = spAreaPartialDiag ri rk rj rh := by
  rw [spAreaPartialDiag_def, spAreaPartialDiag_def, tetraQ2_comm_23 ri rk rj rh,
    polyH_comm_34 (Real.tanh ri) (Real.tanh rh) (Real.tanh rk) (Real.tanh rj),
    show ri + rk + rj = ri + rj + rk by ring]
  ring

private lemma spAreaPartialDiag_comm_34 (ri rj rk rh : ℝ) :
    spAreaPartialDiag ri rj rk rh = spAreaPartialDiag ri rj rh rk := by
  rw [spAreaPartialDiag_def, spAreaPartialDiag_def, tetraQ2_comm_34 ri rj rk rh,
    polyH_comm_34 (Real.tanh ri) (Real.tanh rj) (Real.tanh rh) (Real.tanh rk),
    show ri + rh + rk = ri + rk + rh by ring]
  ring

variable {V : Type*} [DecidableEq V]

private noncomputable def tetraJacobianEntry (r : V → ℝ) (σ : Finset V) (i j : V) : ℝ :=
  if i = j then
    if i ∈ σ then
      (1 / 6 : ℝ) * ∑ a ∈ σ.erase i, ∑ b ∈ (σ.erase i).erase a,
        ∑ c ∈ ((σ.erase i).erase a).erase b, spAreaPartialDiag (r i) (r a) (r b) (r c)
    else 0
  else
    if i ∈ σ ∧ j ∈ σ then
      (1 / 2 : ℝ) * ∑ k ∈ (σ.erase i).erase j, ∑ h ∈ ((σ.erase i).erase j).erase k,
        spAreaPartialOffDiag (r i) (r j) (r k) (r h)
    else 0

private lemma tetraJacobianEntry_of_notMem (r : V → ℝ) {σ : Finset V} {i j : V}
    (hi : i ∈ σ) (hj : j ∉ σ) : tetraJacobianEntry r σ i j = 0 := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  simp [tetraJacobianEntry, hij, hj]

private lemma tetraJacobianEntry_eval_triple (r : V → ℝ) {σ : Finset V} {i a b c : V}
    (hi : i ∈ σ) (herase : σ.erase i = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tetraJacobianEntry r σ i i = spAreaPartialDiag (r i) (r a) (r b) (r c) ∧
      tetraJacobianEntry r σ i a = spAreaPartialOffDiag (r i) (r a) (r b) (r c) ∧
      tetraJacobianEntry r σ i b = spAreaPartialOffDiag (r i) (r b) (r a) (r c) ∧
      tetraJacobianEntry r σ i c = spAreaPartialOffDiag (r i) (r c) (r a) (r b) := by
  have hmem_erase (x : V) (hx : x ∈ ({a, b, c} : Finset V)) : i ≠ x ∧ x ∈ σ := by
    rw [← herase] at hx
    exact ⟨(Finset.mem_erase.mp hx).1.symm, (Finset.mem_erase.mp hx).2⟩
  obtain ⟨hia, haσ⟩ := hmem_erase a (by simp)
  obtain ⟨hib, hbσ⟩ := hmem_erase b (by simp)
  obtain ⟨hic, hcσ⟩ := hmem_erase c (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [tetraJacobianEntry, ↓reduceIte, hi]
    exact sixth_sum_triple_of_symm herase hab hac hbc
      (fun x y z ↦ spAreaPartialDiag_comm_23 (r i) (r x) (r y) (r z))
      (fun x y z ↦ spAreaPartialDiag_comm_34 (r i) (r x) (r y) (r z))
  · simp only [tetraJacobianEntry, hia, ↓reduceIte, hi, haσ, and_self]
    exact half_sum_pair_of_symm (by rw [herase, erase_triple_first hab hac]) hbc
      fun x y ↦ spAreaPartialOffDiag_comm_back (r i) (r a) (r x) (r y)
  · simp only [tetraJacobianEntry, hib, ↓reduceIte, hi, hbσ, and_self]
    exact half_sum_pair_of_symm (by rw [herase, triple_swap_12, erase_triple_first hab.symm hbc])
      hac fun x y ↦ spAreaPartialOffDiag_comm_back (r i) (r b) (r x) (r y)
  · simp only [tetraJacobianEntry, hic, ↓reduceIte, hi, hcσ, and_self]
    exact half_sum_pair_of_symm
      (by rw [herase, triple_cycle_3, erase_triple_first hac.symm hbc.symm]) hab
      fun x y ↦ spAreaPartialOffDiag_comm_back (r i) (r c) (r x) (r y)

end TetraJacobianHelpers

section CurvatureJacobian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **global curvature Jacobian matrix** $\Lambda(r) = (\partial K_i / \partial r_j)$ of a
simplicial complex `K` at radius assignment `r : V → ℝ`. -/
noncomputable def curvatureJacobian (K : AbstractSimplicialComplex V) (r : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (1 / 6 : ℝ) * ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
        ∑ a ∈ σ.erase i, ∑ b ∈ (σ.erase i).erase a, ∑ c ∈ ((σ.erase i).erase a).erase b,
          spAreaPartialDiag (r i) (r a) (r b) (r c)
    else
      (1 / 2 : ℝ) * ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ),
        ∑ k ∈ (σ.erase i).erase j, ∑ h ∈ ((σ.erase i).erase j).erase k,
          spAreaPartialOffDiag (r i) (r j) (r k) (r h)

/-- Definitional equation for `curvatureJacobian`. -/
theorem curvatureJacobian_def (K : AbstractSimplicialComplex V) (r : V → ℝ) :
    curvatureJacobian K r = Matrix.of fun i j ↦
      if i = j then
        (1 / 6 : ℝ) * ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
          ∑ a ∈ σ.erase i, ∑ b ∈ (σ.erase i).erase a, ∑ c ∈ ((σ.erase i).erase a).erase b,
            spAreaPartialDiag (r i) (r a) (r b) (r c)
      else
        (1 / 2 : ℝ) * ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ),
          ∑ k ∈ (σ.erase i).erase j, ∑ h ∈ ((σ.erase i).erase j).erase k,
            spAreaPartialOffDiag (r i) (r j) (r k) (r h) := rfl

/-- Diagonal entry formula for `curvatureJacobian K r`. -/
@[simp, grind =]
theorem curvatureJacobian_apply_diag (K : AbstractSimplicialComplex V) (r : V → ℝ) (i : V) :
    curvatureJacobian K r i i =
      (1 / 6 : ℝ) * ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
        ∑ a ∈ σ.erase i, ∑ b ∈ (σ.erase i).erase a, ∑ c ∈ ((σ.erase i).erase a).erase b,
          spAreaPartialDiag (r i) (r a) (r b) (r c) := by
  simp [curvatureJacobian_def]

/-- Off-diagonal entry formula for `curvatureJacobian K r` when `i ≠ j`. -/
theorem curvatureJacobian_apply_of_ne (K : AbstractSimplicialComplex V) (r : V → ℝ)
    {i j : V} (hij : i ≠ j) :
    curvatureJacobian K r i j =
      (1 / 2 : ℝ) * ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ),
        ∑ k ∈ (σ.erase i).erase j, ∑ h ∈ ((σ.erase i).erase j).erase k,
          spAreaPartialOffDiag (r i) (r j) (r k) (r h) := by
  simp [curvatureJacobian_def, hij]

private lemma curvatureJacobian_eq_sum_tetraJacobianEntry
    (K : AbstractSimplicialComplex V) (r : V → ℝ) (i j : V) :
    curvatureJacobian K r i j =
      ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), tetraJacobianEntry r σ i j := by
  by_cases hij : i = j
  · subst hij
    rw [curvatureJacobian_apply_diag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ hσ ↦ by simp [tetraJacobianEntry, (Finset.mem_filter.mp hσ).2]
  · rw [curvatureJacobian_apply_of_ne K r hij, Finset.mul_sum]
    have hfilt : (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ) =
        ((tetrahedra K).filter (fun σ ↦ i ∈ σ)).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ) := by
      ext σ; simp only [Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [tetraJacobianEntry, hij]

/-- **Fréchet derivative of `scalarCurvature K`**: on an ideal 3-manifold triangulation `K`, at
every `r ∈ admissibleSpace K` the Fréchet derivative of `scalarCurvature K` is multiplication by
`curvatureJacobian K r`. -/
theorem hasFDerivAt_scalarCurvature
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {r : V → ℝ} (hr : r ∈ admissibleSpace K) :
    HasFDerivAt (scalarCurvature K) (curvatureJacobian K r).mulVecLin.toContinuousLinearMap r := by
  have hpos := isGeneralizedSpherePackingMetric_iff_forall_pos.mp (mem_admissibleSpace_iff.mp hr)
  have hp (v : V) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v).hasFDerivAt (x := r)
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have heq : (fun z : V → ℝ ↦ scalarCurvature K z i) =
      fun z : V → ℝ ↦ 2 * Real.pi * (boundaryEulerChar K i : ℝ) +
        ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ), vertexTriangleAreaOnTetra z σ i := by
    ext z; rw [scalarCurvature_eq_two_pi_eulerChar_add_area, boundaryArea_def]
  rw [heq]
  have hterm : ∀ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
      HasFDerivAt (fun z : V → ℝ ↦ vertexTriangleAreaOnTetra z σ i)
        (∑ j : V, tetraJacobianEntry r σ i j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r := by
    intro σ hσ
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨a, b, c, hab, hac, hbc, herase⟩ := Finset.card_eq_three.mp
      (by rw [Finset.card_erase_of_mem hiσ, (mem_tetrahedra_iff.mp hσt).2])
    rw [show (fun z : V → ℝ ↦ vertexTriangleAreaOnTetra z σ i) =
      fun z : V → ℝ ↦ spVertexTriangleArea (z i) (z a) (z b) (z c) from
      funext fun z ↦ vertexTriangleAreaOnTetra_eq_of_erase_eq_triple z herase hab hac hbc]
    obtain ⟨hii, hia, hib, hic⟩ := tetraJacobianEntry_eval_triple r hiσ herase hab hac hbc
    refine (hasFDerivAt_spVertexTriangleArea_comp (hp i) (hp a) (hp b) (hp c)
      (hpos i) (hpos a) (hpos b) (hpos c)).congr_fderiv ?_
    ext v
    have hsum_σ : (∑ j : V, tetraJacobianEntry r σ i j * v j) =
        ∑ j ∈ insert i {a, b, c}, tetraJacobianEntry r σ i j * v j := by
      rw [← herase, Finset.insert_erase hiσ]
      symm
      refine Finset.sum_subset (Finset.subset_univ σ) fun j _ hjσ ↦ ?_
      rw [tetraJacobianEntry_of_notMem r hiσ hjσ, zero_mul]
    have hi_not : i ∉ ({a, b, c} : Finset V) := by rw [← herase]; exact Finset.notMem_erase i σ
    have ha_not : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      FunLike.coe_sum, Finset.sum_apply]
    rw [hsum_σ, Finset.sum_insert hi_not, Finset.sum_insert ha_not, Finset.sum_pair hbc,
      hii, hia, hib, hic]
    ring
  refine ((HasFDerivAt.fun_sum hterm).const_add _).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← curvatureJacobian_eq_sum_tetraJacobianEntry]

/-- **Symmetry of `curvatureJacobian K r`**: $\Lambda(r)^T = \Lambda(r)$ for every `r : V → ℝ`. -/
theorem curvatureJacobian_isSymm (K : AbstractSimplicialComplex V) (r : V → ℝ) :
    (curvatureJacobian K r).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [curvatureJacobian_apply_of_ne K r (Ne.symm hij), curvatureJacobian_apply_of_ne K r hij]
    congr 1
    rw [show (tetrahedra K).filter (fun σ ↦ j ∈ σ ∧ i ∈ σ) =
      (tetrahedra K).filter (fun σ ↦ i ∈ σ ∧ j ∈ σ) by ext σ; simp [and_comm]]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.erase_right_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    exact spAreaPartialOffDiag_comm_front (r j) (r i) (r k) (r h)

/-- **Negative definiteness of the global curvature Jacobian**: on an ideal 3-manifold
triangulation `K`, `-curvatureJacobian K r` is positive definite for every
`r ∈ admissibleSpace K`. -/
theorem neg_curvatureJacobian_posDef
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {r : V → ℝ} (hr : r ∈ admissibleSpace K) :
    (-curvatureJacobian K r).PosDef := by
  have hpos := isGeneralizedSpherePackingMetric_iff_forall_pos.mp (mem_admissibleSpace_iff.mp hr)
  refine neg_posDef_of_isSymm_strictNegDiagDominant (curvatureJacobian_isSymm K r) ?_ ?_ ?_
  · intro i
    obtain ⟨σ₀, hσ₀, hi₀⟩ := exists_mem_tetrahedra_of_vertex K i
    have hdom_eq : (∑ j ∈ Finset.univ.erase i, curvatureJacobian K r i j) -
        curvatureJacobian K r i i =
        ∑ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
          ((∑ j ∈ Finset.univ.erase i, tetraJacobianEntry r σ i j) -
            tetraJacobianEntry r σ i i) := by
      simp_rw [curvatureJacobian_eq_sum_tetraJacobianEntry]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    rw [hdom_eq]
    refine Finset.sum_pos (fun σ hσ ↦ ?_) ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hi₀⟩⟩
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨a, b, c, hab, hac, hbc, herase⟩ := Finset.card_eq_three.mp
      (by rw [Finset.card_erase_of_mem hiσ, (mem_tetrahedra_iff.mp hσt).2])
    obtain ⟨hii, hia, hib, hic⟩ := tetraJacobianEntry_eval_triple r hiσ herase hab hac hbc
    have hsub_sum : (∑ j ∈ Finset.univ.erase i, tetraJacobianEntry r σ i j) =
        ∑ j ∈ σ.erase i, tetraJacobianEntry r σ i j := by
      symm
      refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ σ)) ?_
      intro j hj hnot
      have hjσ : j ∉ σ := fun hmem ↦ hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hmem⟩)
      exact tetraJacobianEntry_of_notMem r hiσ hjσ
    have ha_not : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    rw [hsub_sum, herase, Finset.sum_insert ha_not, Finset.sum_pair hbc, hii, hia, hib, hic,
      ← add_assoc]
    exact spAreaPartialOffDiag_sum_sub_diag_pos (hpos i) (hpos a) (hpos b) (hpos c)
  · intro i j hij
    rw [curvatureJacobian_apply_of_ne K r hij]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun σ _ ↦ ?_)
    refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun h _ ↦ ?_
    exact (spAreaPartialOffDiag_neg (hpos i) (hpos j) (hpos k) (hpos h)).le
  · intro i
    obtain ⟨σ₀, hσ₀, hi₀⟩ := exists_mem_tetrahedra_of_vertex K i
    rw [curvatureJacobian_eq_sum_tetraJacobianEntry]
    refine Finset.sum_neg (fun σ hσ ↦ ?_) ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hi₀⟩⟩
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨a, b, c, hab, hac, hbc, herase⟩ := Finset.card_eq_three.mp
      (by rw [Finset.card_erase_of_mem hiσ, (mem_tetrahedra_iff.mp hσt).2])
    rw [(tetraJacobianEntry_eval_triple r hiσ herase hab hac hbc).1]
    exact spAreaPartialDiag_neg (hpos i) (hpos a) (hpos b) (hpos c)

/-- Every matrix entry `r ↦ curvatureJacobian K r i j` is $C^\infty$ on `admissibleSpace K`. -/
theorem contDiffOn_curvatureJacobian_apply
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] (i j : V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ curvatureJacobian K r i j) (admissibleSpace K) := by
  have hfd_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (scalarCurvature K)) (admissibleSpace K) :=
    fun r hr ↦ (((contDiffOn_scalarCurvature K).contDiffAt
      ((isOpen_admissibleSpace K).mem_nhds hr)).fderiv_right (m := (⊤ : ℕ∞))
      (by simp)).contDiffWithinAt
  let evalEntry : ((V → ℝ) →L[ℝ] (V → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (V → ℝ) (Pi.single j 1))
  refine (evalEntry.contDiff.comp_contDiffOn hfd_smooth).congr fun r hr ↦ ?_
  have hfd := (hasFDerivAt_scalarCurvature K hr).fderiv
  simp [evalEntry, hfd]

end CurvatureJacobian

/-! ### 4. Energy Potential, Global Rigidity, and Smooth Open Embedding -/

section GlobalRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **line-integral energy potential** $G(r) = -\int_{r_0}^r \sum_{i \in V} K_i(z)\,dz_i$ on
`V → ℝ` integrated along segments from the unit basepoint `r₀ = (1, …, 1)`. -/
noncomputable def energyPotential (K : AbstractSimplicialComplex V) (r : V → ℝ) : ℝ :=
  lineIntegralPotential (fun z ↦ -scalarCurvature K z) (fun _ ↦ 1) r

/-- Definitional equation for `energyPotential`. -/
theorem energyPotential_def (K : AbstractSimplicialComplex V) (r : V → ℝ) :
    energyPotential K r = lineIntegralPotential (fun z ↦ -scalarCurvature K z) (fun _ ↦ 1) r := rfl

/-- `energyPotential K` vanishes at the unit basepoint `fun _ ↦ 1`. -/
@[simp, grind =]
theorem energyPotential_const_one (K : AbstractSimplicialComplex V) :
    energyPotential K (fun _ ↦ 1) = 0 := by
  rw [energyPotential_def, lineIntegralPotential_self]

/-- **$C^\infty$ smoothness of `energyPotential K`** on `admissibleSpace K`. -/
theorem contDiffOn_energyPotential
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    ContDiffOn ℝ (⊤ : ℕ∞) (energyPotential K) (admissibleSpace K) := by
  rw [funext (energyPotential_def K)]
  exact contDiffOn_lineIntegralPotential (isOpen_admissibleSpace K) (convex_admissibleSpace K)
    (const_one_mem_admissibleSpace K) (contDiffOn_scalarCurvature K).neg

private lemma hasFDerivAt_neg_scalarCurvature
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {r : V → ℝ} (hr : r ∈ admissibleSpace K) :
    HasFDerivAt (fun z ↦ -scalarCurvature K z)
      (-curvatureJacobian K r).mulVecLin.toContinuousLinearMap r := by
  refine (hasFDerivAt_scalarCurvature K hr).neg.congr_fderiv ?_
  ext v i; simp

/-- **Fréchet derivative of `energyPotential K`**: at every `r ∈ admissibleSpace K`,
`∇G(r) = -K(r)` via `coordLinearForm (-scalarCurvature K r)`. -/
theorem hasFDerivAt_energyPotential
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {r : V → ℝ} (hr : r ∈ admissibleSpace K) :
    HasFDerivAt (energyPotential K) (coordLinearForm (-scalarCurvature K r)) r := by
  rw [funext (energyPotential_def K)]
  exact hasFDerivAt_lineIntegralPotential (isOpen_admissibleSpace K) (convex_admissibleSpace K)
    (const_one_mem_admissibleSpace K) ((contDiffOn_scalarCurvature K).neg.of_le (by simp))
    (fun z hz ↦ ⟨(curvatureJacobian_isSymm K z).neg, hasFDerivAt_neg_scalarCurvature K hz⟩) hr

/-- **Strict convexity of `energyPotential K`** on `admissibleSpace K`. -/
theorem strictConvexOn_energyPotential
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    StrictConvexOn ℝ (admissibleSpace K) (energyPotential K) :=
  strictConvexOn_of_matrix_hessian_posDef (convex_admissibleSpace K)
    (fun _ hx ↦ hasFDerivAt_energyPotential K hx)
    (fun _ hx ↦ hasFDerivAt_neg_scalarCurvature K hx)
    (fun _ hx ↦ neg_curvatureJacobian_posDef K hx)

/-- **Injectivity of `scalarCurvature K` on `admissibleSpace K`**. -/
theorem scalarCurvature_injOn_admissibleSpace
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    Set.InjOn (scalarCurvature K) (admissibleSpace K) := by
  have hinj_neg : Set.InjOn (fun z ↦ -scalarCurvature K z) (admissibleSpace K) :=
    strictConvexOn_coordGrad_injOn (convex_admissibleSpace K) (strictConvexOn_energyPotential K)
      fun _ hx ↦ hasFDerivAt_energyPotential K hx
  exact fun _ hr₁ _ hr₂ hK ↦ hinj_neg hr₁ hr₂ (congrArg Neg.neg hK)

/-- **Global rigidity of generalized sphere packing metrics**: on an ideal 3-manifold
triangulation `K`, any generalized sphere packing metric is uniquely determined by its
combinatorial scalar curvature. -/
theorem eq_of_scalarCurvature_eq
    {K : AbstractSimplicialComplex V} [IsIdealThreeManifoldTriangulation K]
    {r₁ r₂ : V → ℝ} (hr₁ : IsGeneralizedSpherePackingMetric K r₁)
    (hr₂ : IsGeneralizedSpherePackingMetric K r₂)
    (hK : scalarCurvature K r₁ = scalarCurvature K r₂) : r₁ = r₂ :=
  scalarCurvature_injOn_admissibleSpace K
    (mem_admissibleSpace_iff.mpr hr₁) (mem_admissibleSpace_iff.mpr hr₂) hK

private noncomputable def curvatureJacobianEquiv
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    (r : V → ℝ) : (V → ℝ) ≃L[ℝ] (V → ℝ) := by
  classical
  exact if hr : r ∈ admissibleSpace K then
    (LinearEquiv.ofInjectiveEndo (curvatureJacobian K r).mulVecLin
      (bijective_mulVec_of_neg_posDef
        (neg_curvatureJacobian_posDef K hr)).1).toContinuousLinearEquiv
  else
    ContinuousLinearEquiv.refl ℝ (V → ℝ)

private lemma hasFDerivAt_scalarCurvature_equiv
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {r : V → ℝ} (hr : r ∈ admissibleSpace K) :
    HasFDerivAt (scalarCurvature K)
      (curvatureJacobianEquiv K r : (V → ℝ) →L[ℝ] (V → ℝ)) r := by
  refine (hasFDerivAt_scalarCurvature K hr).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [curvatureJacobianEquiv, hr, ↓reduceDIte]
  rfl

/-- **Smooth open embedding of `scalarCurvature K`**: on an ideal 3-manifold triangulation `K`,
the image `scalarCurvature K '' admissibleSpace K` is open, the restriction
`(admissibleSpace K).domRestrict (scalarCurvature K)` is an open embedding, and `scalarCurvature K`
admits a $C^\infty$ inverse on its image. -/
theorem smooth_openEmbedding_scalarCurvature
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    IsOpen (scalarCurvature K '' admissibleSpace K) ∧
      Topology.IsOpenEmbedding ((admissibleSpace K).domRestrict (scalarCurvature K)) ∧
      ∃ KInv : (V → ℝ) → (V → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) KInv (scalarCurvature K '' admissibleSpace K) ∧
        (∀ r ∈ admissibleSpace K, KInv (scalarCurvature K r) = r) ∧
        (∀ y ∈ scalarCurvature K '' admissibleSpace K,
          KInv y ∈ admissibleSpace K ∧ scalarCurvature K (KInv y) = y) :=
  smooth_openEmbedding_of_injOn_bijective_fderiv
    (isOpen_admissibleSpace K) (contDiffOn_scalarCurvature K)
    (scalarCurvature_injOn_admissibleSpace K)
    fun _ hr ↦ hasFDerivAt_scalarCurvature_equiv K hr

/-- Openness of the attainable scalar curvature image `scalarCurvature K '' admissibleSpace K`. -/
theorem isOpen_image_scalarCurvature
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    IsOpen (scalarCurvature K '' admissibleSpace K) :=
  (smooth_openEmbedding_scalarCurvature K).1

/-- `(admissibleSpace K).domRestrict (scalarCurvature K)` is a topological open embedding. -/
theorem isOpenEmbedding_scalarCurvature
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K] :
    Topology.IsOpenEmbedding ((admissibleSpace K).domRestrict (scalarCurvature K)) :=
  (smooth_openEmbedding_scalarCurvature K).2.1

/-- **Local preimage ball control for `scalarCurvature K` (sup-norm form)**: for any
`rbar ∈ admissibleSpace K` and `ε > 0`, there exists `δ > 0` such that any `r ∈ admissibleSpace K`
with `‖scalarCurvature K r - scalarCurvature K rbar‖ < δ` satisfies `‖r - rbar‖ < ε`. -/
theorem exists_ball_scalarCurvature_preimage_lt
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {rbar : V → ℝ} (hrbar : rbar ∈ admissibleSpace K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ admissibleSpace K,
      ‖scalarCurvature K r - scalarCurvature K rbar‖ < δ → ‖r - rbar‖ < ε :=
  exists_ball_image_preimage_lt (isOpen_admissibleSpace K) (contDiffOn_scalarCurvature K)
    (scalarCurvature_injOn_admissibleSpace K)
    (fun _ hr ↦ hasFDerivAt_scalarCurvature_equiv K hr) hrbar hε

/-- **Local preimage ball control for `scalarCurvature K` (Euclidean $L^2$-norm form)**: for any
`rbar ∈ admissibleSpace K` and `ε > 0`, there exists `δ > 0` such that any `r ∈ admissibleSpace K`
with `‖WithLp.toLp 2 (scalarCurvature K r) - WithLp.toLp 2 (scalarCurvature K rbar)‖ < δ`
satisfies `‖WithLp.toLp 2 r - WithLp.toLp 2 rbar‖ < ε`. -/
theorem exists_ball_curvature_preimage_lt
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {rbar : V → ℝ} (hrbar : rbar ∈ admissibleSpace K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ admissibleSpace K,
      ‖WithLp.toLp 2 (scalarCurvature K r) - WithLp.toLp 2 (scalarCurvature K rbar)‖ < δ →
        ‖WithLp.toLp 2 r - WithLp.toLp 2 rbar‖ < ε := by
  let e : EuclideanSpace ℝ V ≃L[ℝ] (V → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).toContinuousLinearEquiv
  obtain ⟨ε₁, hε₁, htoLp⟩ :=
    Metric.continuousAt_iff.mp (e.symm.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨δ₁, hδ₁, hpre⟩ := exists_ball_scalarCurvature_preimage_lt K hrbar hε₁
  obtain ⟨δ, hδ, hofLp⟩ :=
    Metric.continuousAt_iff.mp (e.continuous.continuousAt (x := 0)) δ₁ hδ₁
  refine ⟨δ, hδ, fun r hr hlt ↦ ?_⟩
  have h1 := hofLp (show dist (WithLp.toLp 2 (scalarCurvature K r - scalarCurvature K rbar)) 0 < δ
    by simpa only [dist_zero_right, WithLp.toLp_sub] using hlt)
  rw [map_zero, dist_zero_right] at h1
  have hr_sup : ‖r - rbar‖ < ε₁ := hpre r hr (by simpa [e] using h1)
  have h2 := htoLp (show dist (r - rbar) 0 < ε₁ by simpa only [dist_zero_right] using hr_sup)
  rw [map_zero, dist_zero_right] at h2
  simpa [e, WithLp.toLp_sub] using h2

/-- Evaluation of `boundaryArea` at a positive constant radius vector `fun _ ↦ M` on any
simplicial complex `K` on a finite vertex type. -/
theorem boundaryArea_const
    (K : AbstractSimplicialComplex V) {M : ℝ} (hM : 0 < M) (i : V) :
    boundaryArea K (fun _ ↦ M) i = (vertexTetraDegree K i : ℝ) * areaLowerBoundSharp M := by
  rw [boundaryArea_def]
  have hterm : ∀ σ ∈ (tetrahedra K).filter (fun σ ↦ i ∈ σ),
      vertexTriangleAreaOnTetra (fun _ ↦ M) σ i = areaLowerBoundSharp M := fun σ hσ ↦ by
    obtain ⟨hσt, hiσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨j, k, h, hjk, hjh, hkh, herase⟩ := Finset.card_eq_three.mp
      (by rw [Finset.card_erase_of_mem hiσ, (mem_tetrahedra_iff.mp hσt).2])
    rw [vertexTriangleAreaOnTetra_eq_of_erase_eq_triple (fun _ ↦ M) herase hjk hjh hkh,
      spVertexTriangleArea_const_eq hM]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← vertexTetraDegree_def]

/-- Evaluation of `scalarCurvature` at a positive constant radius vector `fun _ ↦ M` on any ideal
3-manifold triangulation `K`. -/
theorem scalarCurvature_const
    (K : AbstractSimplicialComplex V) [IsIdealThreeManifoldTriangulation K]
    {M : ℝ} (hM : 0 < M) (i : V) :
    scalarCurvature K (fun _ ↦ M) i =
      2 * Real.pi * (boundaryEulerChar K i : ℝ) +
        (vertexTetraDegree K i : ℝ) * areaLowerBoundSharp M := by
  rw [scalarCurvature_eq_two_pi_eulerChar_add_area, boundaryArea_const K hM i]

end GlobalRigidity

/-! ### 5. Concrete `[Nontrivial]` Witnesses on $\partial\Delta^4$ (`Fin 5`) -/

section Witnesses

/-- Positive witness: `fun _ : Fin 5 ↦ (1 : ℝ)` is a generalized sphere packing metric on
$\partial\Delta^4$. -/
theorem isGeneralizedSpherePackingMetric_const_one_standardFourSimplexBoundary :
    IsGeneralizedSpherePackingMetric
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) (fun _ : Fin 5 ↦ (1 : ℝ)) :=
  isGeneralizedSpherePackingMetric_iff_forall_pos.mpr fun _ ↦ one_pos

/-- Negative witness: `fun _ : Fin 5 ↦ (0 : ℝ)` is not a generalized sphere packing metric on
$\partial\Delta^4$. -/
theorem not_isGeneralizedSpherePackingMetric_zero_standardFourSimplexBoundary :
    ¬ IsGeneralizedSpherePackingMetric
      (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) (fun _ : Fin 5 ↦ (0 : ℝ)) :=
  fun h ↦ (lt_irrefl (0 : ℝ)) (h.1 0)

/-- At unit radii `fun _ ↦ 1` on $\partial\Delta^4$, the combinatorial scalar curvature at every
vertex `i : Fin 5` equals `4 * π + 4 * areaLowerBoundSharp 1`. -/
theorem scalarCurvature_standardFourSimplexBoundary_const_one (i : Fin 5) :
    scalarCurvature (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) (fun _ ↦ 1) i =
      4 * Real.pi + 4 * areaLowerBoundSharp 1 := by
  rw [scalarCurvature_const _ one_pos i, boundaryEulerChar_standardFourSimplexBoundary i,
    vertexTetraDegree_standardFourSimplexBoundary i]
  push_cast; ring

/-- Non-constancy witness on $\partial\Delta^4$: unit radii and radius-2 radii produce distinct
combinatorial scalar curvature vectors. -/
theorem scalarCurvature_standardFourSimplexBoundary_const_one_ne_const_two :
    scalarCurvature (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) (fun _ ↦ 1) ≠
      scalarCurvature (AbstractSimplicialComplex.standardSuccSimplexBoundary 3) (fun _ ↦ 2) := by
  intro heq
  have hr_eq := eq_of_scalarCurvature_eq
    isGeneralizedSpherePackingMetric_const_one_standardFourSimplexBoundary
    (isGeneralizedSpherePackingMetric_iff_forall_pos.mpr fun _ ↦ zero_lt_two) heq
  have h0 := congrFun hr_eq 0
  norm_num at h0

/-- Active positive-definiteness witness on $\partial\Delta^4$: `-curvatureJacobian` at unit radii
`fun _ ↦ 1` is positive definite. -/
theorem neg_curvatureJacobian_standardFourSimplexBoundary_const_one_posDef :
    (-curvatureJacobian (AbstractSimplicialComplex.standardSuccSimplexBoundary 3)
      (fun _ ↦ 1)).PosDef :=
  neg_curvatureJacobian_posDef _ (const_one_mem_admissibleSpace _)

end Witnesses

end Papers.arxiv_2309_01205
