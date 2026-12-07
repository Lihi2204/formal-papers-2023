/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu, "Two
   Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and
   Energy Stable", arXiv:2303.14216v1, https://arxiv.org/abs/2303.14216v1, DOI:
   https://doi.org/10.1007/s10915-024-02642-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import Papers.arxiv_2303_14216.DelaunayEdges2D

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Piecewise Constant Space $Q_h$ and Lowest-Order Raviart–Thomas Space $\mathbf{V}_h$

Piecewise constant pressure/potential space $Q_h$ and lowest-order $H(\mathrm{div})$-conforming
Raviart–Thomas velocity space $\mathbf{V}_h$ with global interior-edge flux isomorphism on 2D
conforming simplicial meshes (`SimplicialMesh`) for Arjun Vijaywargiya and
Guosheng Fu, *Two Finite Element Approaches for the Porous Medium Equation that are Positivity
Preserving and Energy Stable* (`arXiv:2303.14216v1`, `main.tex`).

## Main declarations

- **Piecewise constant space $Q_h$**: `p0ElemVal`,
  `SimplicialMesh.p0Space`, `SimplicialMesh.p0Basis`,
  `SimplicialMesh.p0NodalEquiv`, `SimplicialMesh.oneP0`,
  `SimplicialMesh.oneP0_mem_p0Space`.
- **Local & global Raviart–Thomas space $\mathbf{V}_h$**: `localRT0Basis`,
  `localRT0Trace`,
  `mem_localRT0_iff_exists_mvPoly_mem_localRTSpace`,
  `SimplicialMesh.edgeNormalFlux`, `SimplicialMesh.edgeFlux`,
  `SimplicialMesh.rt0Space`, `SimplicialMesh.rt0Basis`,
  `SimplicialMesh.rt0FluxEquiv`.

## Source correspondence

- `main.tex`, Section 3 (lines 489–550, Eqs. (28), (30)):
  piecewise constant scalar space $Q_h$, lowest-order Raviart–Thomas velocity
  space $\mathbf{V}_h$ with homogeneous normal boundary condition $\mathbf{v} \cdot \mathbf{n} = 0$
  on $\partial\Omega$, local basis functions, and global interior-edge flux degrees of freedom.

## Formalization notes

- **`main.tex:572` (dropped edge length factor in $\varphi_E$)**: the source defines
  $\varphi_E(\boldsymbol{\alpha}) := \boldsymbol{\alpha} \cdot \mathbf{n}_E$ without the edge
  length $|E|$. Here `edgeNormalFlux` and `edgeFlux` include the edge-length factor $|E|$ so that
  the basis normalization matches `localRT0Basis` and the mass-lumped quadrature scaling.
-/

public section

namespace Papers.arxiv_2303_14216

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

/-! ### 1. Piecewise Constant Space $Q_h$ -/

section P0Space

/-- Element-constant evaluation of a scalar field `q` at the barycenter `K.centroid`. -/
noncomputable def p0ElemVal (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ := q K.centroid

/-- Definitional unfolding of `p0ElemVal`. -/
theorem p0ElemVal_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2) → ℝ) : p0ElemVal K q = q K.centroid := by rfl

/-- `p0ElemVal K` vanishes on `0`. -/
@[simp] theorem p0ElemVal_zero (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    p0ElemVal K 0 = 0 := by rfl

/-- `p0ElemVal K` distributes over addition. -/
@[simp] theorem p0ElemVal_add (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (q₁ q₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    p0ElemVal K (q₁ + q₂) = p0ElemVal K q₁ + p0ElemVal K q₂ := by rfl

/-- `p0ElemVal K` distributes over subtraction. -/
@[simp] theorem p0ElemVal_sub (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (q₁ q₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    p0ElemVal K (q₁ - q₂) = p0ElemVal K q₁ - p0ElemVal K q₂ := by rfl

/-- `p0ElemVal K` commutes with scalar multiplication. -/
@[simp] theorem p0ElemVal_smul (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) → ℝ) :
    p0ElemVal K (c • q) = c * p0ElemVal K q := by rfl

/-- `p0ElemVal K` preserves constant functions. -/
@[simp] theorem p0ElemVal_const (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ) :
    p0ElemVal K (fun _ ↦ c) = c := by rfl

/-- The centroid `K.centroid` of any nondegenerate triangle lies in `interior K.closedSimplex`. -/
theorem triangle_centroid_mem_interior_closedSimplex
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    K.centroid ∈ interior K.closedSimplex := by
  rw [mem_interior_closedSimplex_iff_barycentricAffine_pos]
  intro i
  have hw := Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ
    (Finset.univ_nonempty (α := Fin 3))
  rw [Affine.Simplex.centroid, Finset.univ.centroid_def (k := ℝ),
    Finset.map_affineCombination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin,
    Function.comp_apply, Affine.Simplex.barycentricAffine_points, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

namespace SimplicialMesh

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Discontinuous piecewise constant finite element space on a 2D mesh, consisting of functions
constant on each `interior K.closedSimplex` (`K ∈ mesh.elems`) and vanishing outside element
interiors. -/
def p0Space (mesh : SimplicialMesh Ω) : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {q |
    (∀ x, (∀ K ∈ mesh.elems, x ∉ interior K.closedSimplex) → q x = 0) ∧
    ∀ K ∈ mesh.elems, ∃ c : ℝ, ∀ x ∈ interior K.closedSimplex, q x = c}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩
  add_mem' {q₁ q₂} h₁ h₂ :=
    ⟨fun x hx ↦ by simp [h₁.1 x hx, h₂.1 x hx], fun K hK ↦ by
      obtain ⟨c₁, hc₁⟩ := h₁.2 K hK; obtain ⟨c₂, hc₂⟩ := h₂.2 K hK
      exact ⟨c₁ + c₂, fun x hx ↦ by simp [hc₁ x hx, hc₂ x hx]⟩⟩
  smul_mem' r {q} hq :=
    ⟨fun x hx ↦ by simp [hq.1 x hx], fun K hK ↦ by
      obtain ⟨c, hc⟩ := hq.2 K hK
      exact ⟨r * c, fun x hx ↦ by simp [hc x hx]⟩⟩

/-- Membership characterization for `SimplicialMesh.p0Space`. -/
theorem mem_p0Space_iff (mesh : SimplicialMesh Ω) (q : EuclideanSpace ℝ (Fin 2) → ℝ) :
    q ∈ mesh.p0Space ↔
      (∀ x, (∀ K ∈ mesh.elems, x ∉ interior K.closedSimplex) → q x = 0) ∧
      ∀ K ∈ mesh.elems, ∃ c : ℝ, ∀ x ∈ interior K.closedSimplex, q x = c := by rfl

/-- On `interior K.closedSimplex` (`K ∈ mesh.elems`), any `q ∈ mesh.p0Space` equals
`p0ElemVal K q`. -/
theorem eq_p0ElemVal_of_mem_p0Space (mesh : SimplicialMesh Ω)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : q ∈ mesh.p0Space)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior K.closedSimplex) :
    q x = p0ElemVal K q := by
  obtain ⟨c, hc⟩ := hq.2 K hK
  rw [hc x hx, p0ElemVal_def, hc K.centroid (triangle_centroid_mem_interior_closedSimplex K)]

/-- Element indicator basis function supported on `interior K₀.closedSimplex` when
`K₀ ∈ mesh.elems`. -/
noncomputable def p0Basis (mesh : SimplicialMesh Ω)
    (K₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  let _ := Classical.decPred (· ∈ mesh.elems)
  if K₀ ∈ mesh.elems then Set.indicator (interior K₀.closedSimplex) (fun _ ↦ 1) else 0

/-- Definitional unfolding of `SimplicialMesh.p0Basis`. -/
theorem p0Basis_def (mesh : SimplicialMesh Ω)
    (K₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    mesh.p0Basis K₀ =
      let _ := Classical.decPred (· ∈ mesh.elems)
      if K₀ ∈ mesh.elems then Set.indicator (interior K₀.closedSimplex) (fun _ ↦ 1) else 0 := by rfl

/-- On `interior K₀.closedSimplex` (`K₀ ∈ mesh.elems`), `mesh.p0Basis K₀` evaluates to `1`. -/
@[simp, grind =]
theorem p0Basis_apply_of_mem (mesh : SimplicialMesh Ω)
    {K₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK₀ : K₀ ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior K₀.closedSimplex) :
    mesh.p0Basis K₀ x = 1 := by
  classical
  rw [mesh.p0Basis_def]; simp only [hK₀, ↓reduceIte, Set.indicator_of_mem hx]

/-- Outside `interior K₀.closedSimplex`, `mesh.p0Basis K₀` evaluates to `0`. -/
@[simp, grind =]
theorem p0Basis_apply_of_notMem (mesh : SimplicialMesh Ω)
    (K₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ interior K₀.closedSimplex) :
    mesh.p0Basis K₀ x = 0 := by
  classical
  rw [mesh.p0Basis_def]; split_ifs
  · exact Set.indicator_of_notMem hx _
  · rfl

/-- Every `mesh.p0Basis K₀` belongs to `mesh.p0Space`. -/
theorem p0Basis_mem_p0Space (mesh : SimplicialMesh Ω)
    (K₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    mesh.p0Basis K₀ ∈ mesh.p0Space := by
  classical
  by_cases hK₀ : K₀ ∈ mesh.elems
  · refine ⟨fun x hx ↦ mesh.p0Basis_apply_of_notMem K₀ (hx K₀ hK₀), fun K hK ↦ ?_⟩
    by_cases hKK₀ : K = K₀
    · subst hKK₀; exact ⟨1, fun x hx ↦ mesh.p0Basis_apply_of_mem hK hx⟩
    · refine ⟨0, fun x hx ↦ mesh.p0Basis_apply_of_notMem K₀ ?_⟩
      exact (mesh.disjoint_interiors K hK K₀ hK₀ hKK₀).notMem_of_mem_left hx
  · rw [show mesh.p0Basis K₀ = 0 by rw [p0Basis_def]; simp [hK₀]]; exact mesh.p0Space.zero_mem

/-- Evaluation of `p0ElemVal K` on its own element basis function `mesh.p0Basis K`. -/
@[simp]
theorem p0ElemVal_p0Basis_self (mesh : SimplicialMesh Ω)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems) :
    p0ElemVal K (mesh.p0Basis K) = 1 := by
  rw [p0ElemVal_def]
  exact mesh.p0Basis_apply_of_mem hK (triangle_centroid_mem_interior_closedSimplex K)

/-- Evaluation of `p0ElemVal K` on a distinct element basis function `mesh.p0Basis K₀`. -/
@[simp]
theorem p0ElemVal_p0Basis_of_ne (mesh : SimplicialMesh Ω)
    {K K₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK : K ∈ mesh.elems) (hK₀ : K₀ ∈ mesh.elems) (hne : K ≠ K₀) :
    p0ElemVal K (mesh.p0Basis K₀) = 0 := by
  rw [p0ElemVal_def]
  exact mesh.p0Basis_apply_of_notMem K₀
    ((mesh.disjoint_interiors K hK K₀ hK₀ hne).notMem_of_mem_left
      (triangle_centroid_mem_interior_closedSimplex K))

/-- Every `q ∈ mesh.p0Space` decomposes as `∑ K ∈ mesh.elems, p0ElemVal K q • mesh.p0Basis K`. -/
theorem eq_sum_p0Basis_of_mem_p0Space (mesh : SimplicialMesh Ω)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : q ∈ mesh.p0Space) :
    q = ∑ K ∈ mesh.elems, p0ElemVal K q • mesh.p0Basis K := by
  ext x; rw [Finset.sum_apply]
  by_cases hx : ∃ K ∈ mesh.elems, x ∈ interior K.closedSimplex
  · obtain ⟨K, hK, hxK⟩ := hx
    rw [mesh.eq_p0ElemVal_of_mem_p0Space hq hK hxK, Finset.sum_eq_single K]
    · simp [mesh.p0Basis_apply_of_mem hK hxK]
    · intro K' hK' hne
      simp [mesh.p0Basis_apply_of_notMem K'
        ((mesh.disjoint_interiors K hK K' hK' hne.symm).notMem_of_mem_left hxK)]
    · intro hnot; exact absurd hK hnot
  · push Not at hx; rw [hq.1 x hx]
    exact (Finset.sum_eq_zero fun K hK ↦ by
      simp [mesh.p0Basis_apply_of_notMem K (hx K hK)]).symm

/-- Canonical linear isomorphism between `mesh.p0Space` and element value vectors
`mesh.elems → ℝ`. -/
noncomputable def p0NodalEquiv (mesh : SimplicialMesh Ω) :
    mesh.p0Space ≃ₗ[ℝ] (mesh.elems → ℝ) where
  toFun q K := p0ElemVal K.1 q.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ K : mesh.elems, c K • mesh.p0Basis K.1,
    Submodule.sum_mem _ fun K _ ↦ Submodule.smul_mem _ _ (mesh.p0Basis_mem_p0Space K.1)⟩
  left_inv q := by
    ext x; dsimp only
    rw [Finset.sum_coe_sort mesh.elems fun K ↦ p0ElemVal K q.1 • mesh.p0Basis K,
      ← mesh.eq_sum_p0Basis_of_mem_p0Space q.2]
  right_inv c := by
    ext K₀; dsimp only
    simp only [p0ElemVal_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single K₀]
    · rw [mesh.p0Basis_apply_of_mem K₀.2 (triangle_centroid_mem_interior_closedSimplex K₀.1),
        mul_one]
    · intro K _ hKK₀
      have hne : K₀.1 ≠ K.1 := fun h ↦ hKK₀ (Subtype.ext h.symm)
      rw [mesh.p0Basis_apply_of_notMem K.1
        ((mesh.disjoint_interiors K₀.1 K₀.2 K.1 K.2 hne).notMem_of_mem_left
          (triangle_centroid_mem_interior_closedSimplex K₀.1)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ K₀) h

/-- Evaluation of `mesh.p0NodalEquiv` at an element `K`. -/
@[simp, grind =]
theorem p0NodalEquiv_apply (mesh : SimplicialMesh Ω) (q : mesh.p0Space) (K : mesh.elems) :
    mesh.p0NodalEquiv q K = p0ElemVal K.1 q.1 := by rfl

/-- Evaluation of `mesh.p0NodalEquiv.symm` as a linear combination of `mesh.p0Basis`. -/
theorem p0NodalEquiv_symm_apply (mesh : SimplicialMesh Ω) (c : mesh.elems → ℝ) :
    (mesh.p0NodalEquiv.symm c : EuclideanSpace ℝ (Fin 2) → ℝ) =
      ∑ K : mesh.elems, c K • mesh.p0Basis K.1 := by rfl

/-- Constant-one piecewise constant function, equal to `1` on element interiors and `0` outside. -/
noncomputable def oneP0 (mesh : SimplicialMesh Ω) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  Set.indicator (⋃ K ∈ mesh.elems, interior K.closedSimplex) (fun _ ↦ 1)

/-- Definitional unfolding of `SimplicialMesh.oneP0`. -/
theorem oneP0_def (mesh : SimplicialMesh Ω) :
    mesh.oneP0 = Set.indicator (⋃ K ∈ mesh.elems, interior K.closedSimplex) (fun _ ↦ 1) := by rfl

/-- On any element interior `interior K.closedSimplex` (`K ∈ mesh.elems`), `mesh.oneP0` equals `1`.
-/
theorem oneP0_apply_of_mem (mesh : SimplicialMesh Ω)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior K.closedSimplex) :
    mesh.oneP0 x = 1 := by
  rw [mesh.oneP0_def]; exact Set.indicator_of_mem (Set.mem_biUnion hK hx) _

/-- `mesh.oneP0` belongs to `mesh.p0Space`. -/
theorem oneP0_mem_p0Space (mesh : SimplicialMesh Ω) : mesh.oneP0 ∈ mesh.p0Space :=
  ⟨fun x hx ↦ Set.indicator_of_notMem (by simpa using hx) _,
   fun K hK ↦ ⟨1, fun x hx ↦ mesh.oneP0_apply_of_mem hK hx⟩⟩

/-- On every element `K ∈ mesh.elems`, `p0ElemVal K mesh.oneP0 = 1`. -/
@[simp, grind =]
theorem p0ElemVal_oneP0 (mesh : SimplicialMesh Ω)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems) :
    p0ElemVal K mesh.oneP0 = 1 :=
  mesh.oneP0_apply_of_mem hK (triangle_centroid_mem_interior_closedSimplex K)

/-- `mesh.oneP0` equals the sum of all element indicator basis functions `mesh.p0Basis K`. -/
theorem oneP0_eq_sum_p0Basis (mesh : SimplicialMesh Ω) :
    mesh.oneP0 = ∑ K ∈ mesh.elems, mesh.p0Basis K := by
  conv_lhs => rw [mesh.eq_sum_p0Basis_of_mem_p0Space mesh.oneP0_mem_p0Space]
  exact Finset.sum_congr rfl fun K hK ↦ by rw [mesh.p0ElemVal_oneP0 hK, one_smul]

end SimplicialMesh

end P0Space

/-! ### 2. Lowest-Order Raviart–Thomas Space $\mathbf{V}_h$ -/

section RT0SpaceSection

/-- Local lowest-order Raviart–Thomas basis function on triangle `K` associated with the facet
opposite vertex `i : Fin 3`, given by `ψ_i^K(x) = (2 |K|)⁻¹ (x - p_i)`. -/
noncomputable def localRT0Basis (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (2 * K.volume)) • (x - K.points i)

/-- Definitional unfolding of `localRT0Basis`. -/
theorem localRT0Basis_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Basis K i x = (1 / (2 * K.volume)) • (x - K.points i) := by rfl

/-- Normal trace orthogonality: for `j ≠ i` and any point `x` on the affine span of face `j`,
`⟪localRT0Basis K i x, outwardNormal K j⟫ = 0`. -/
theorem inner_localRT0Basis_outwardNormal_eq_zero
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j : Fin 3} (hij : j ≠ i) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ affineSpan ℝ (Set.range (K.faceOpposite j).points)) :
    ⟪localRT0Basis K i x, outwardNormal K j⟫ = 0 := by
  have hi_mem : K.points i ∈ affineSpan ℝ (Set.range (K.faceOpposite j).points) := by
    refine subset_affineSpan ℝ _ ?_
    rw [Affine.Simplex.range_faceOpposite_points]
    exact ⟨i, hij.symm, rfl⟩
  rw [localRT0Basis_def, real_inner_smul_left, real_inner_comm,
    inner_outwardNormal_sub_eq_zero_of_mem_faceOpposite K j hx hi_mem, mul_zero]

/-- Unit normal flux of `localRT0Basis K i` across its own opposite face `i`: for any point `x` on
the affine span of face `i`, `|E_i| * ⟪localRT0Basis K i x, outwardNormal K i⟫ = 1`. -/
theorem edgeLength_mul_inner_localRT0Basis_outwardNormal
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ affineSpan ℝ (Set.range (K.faceOpposite i).points)) :
    edgeLength (oppEdge K i) * ⟪localRT0Basis K i x, outwardNormal K i⟫ = 1 := by
  have hzero : ⟪K.barycentricGrad i, x - K.points i⟫ = -1 := by
    have haff : K.barycentricAffine i x = 0 := by
      have hdir : x - K.altitudeFoot i ∈
          (affineSpan ℝ (Set.range (K.faceOpposite i).points)).direction :=
        AffineSubspace.vsub_mem_direction hx (K.altitudeFoot_mem_affineSpan_faceOpposite i)
      have horth : K.barycentricGrad i ∈
          (affineSpan ℝ (Set.range (K.faceOpposite i).points)).directionᗮ := by
        rw [K.barycentricGrad_def]
        exact Submodule.smul_mem _ _
          (EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _)
      rw [K.barycentricAffine_apply, vsub_eq_sub]
      exact Submodule.inner_left_of_mem_orthogonal hdir horth
    have h1 : ⟪K.barycentricGrad i, x - K.altitudeFoot i⟫ = K.barycentricAffine i x := by
      rw [K.barycentricAffine_apply, vsub_eq_sub]
    have h2 : ⟪K.barycentricGrad i, K.points i - K.altitudeFoot i⟫ =
        K.barycentricAffine i (K.points i) := by
      rw [K.barycentricAffine_apply, vsub_eq_sub]
    rw [show x - K.points i = (x - K.altitudeFoot i) - (K.points i - K.altitudeFoot i) by abel,
      inner_sub_right, h1, h2, haff, K.barycentricAffine_points i i]
    simp
  have hzero' : ⟪x - K.points i, K.barycentricGrad i⟫ = -1 := by rw [real_inner_comm, hzero]
  rw [localRT0Basis_def, real_inner_smul_left, outwardNormal_def, real_inner_smul_right,
    hzero', edgeLength_oppEdge_eq_faceOpposite_volume,
    K.norm_barycentricGrad_eq_faceOpposite_volume_div i]
  have hfv : (K.faceOpposite i).volume ≠ 0 := (K.faceOpposite i).volume_pos.ne'
  have hkv : K.volume ≠ 0 := K.volume_pos.ne'
  push_cast; field_simp

private lemma mvPoly_eq_C_of_totalDegree_le_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ 0) : f = MvPolynomial.C (f.coeff 0) := by
  ext s
  by_cases hs : s = 0
  · subst hs; simp
  · simp only [MvPolynomial.coeff_C, Ne.symm hs, ↓reduceIte]
    by_contra hne
    have hmem : s ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : s.sum (fun _ e ↦ e) ≤ 0 := (Finset.le_sup hmem).trans hf
    have hsup : s.support = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle' : s i ≤ s.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    exact hs (Finsupp.support_eq_empty.mp hsup)

/-- **Polynomial bridge to `RaviartThomas.lean`:** affine radial maps `x ↦ a + b • x` on `ℝ²`
coincide with evaluations of vector polynomials in `FiniteElement.localRTSpace 2 0`. -/
theorem mem_localRT0_iff_exists_mvPoly_mem_localRTSpace
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (∃ (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ), ∀ x, f x = a + b • x) ↔
      ∃ p ∈ FiniteElement.localRTSpace 2 0,
        ∀ x, f x = WithLp.toLp 2 (fun i : Fin 2 ↦ MvPolynomial.eval x.ofLp (p i)) := by
  constructor
  · rintro ⟨a, b, hf⟩
    let p₀ : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i ↦ MvPolynomial.C (a.ofLp i)
    let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.C b
    refine ⟨p₀ + FiniteElement.polyMulX q, FiniteElement.mem_localRTSpace_iff.mpr
      ⟨p₀, FiniteElement.mem_localBDMSpace_iff.mpr fun i ↦ by simp [p₀], q,
        MvPolynomial.isHomogeneous_C _ _, rfl⟩, fun x ↦ ?_⟩
    rw [hf x]; ext i; simp [p₀, q, FiniteElement.polyMulX_apply]
  · rintro ⟨v, hv, hf⟩
    obtain ⟨p₀, hp₀, q, hq, rfl⟩ := FiniteElement.mem_localRTSpace_iff.mp hv
    have hp₀_C : ∀ i : Fin 2, p₀ i = MvPolynomial.C ((p₀ i).coeff 0) := fun i ↦
      mvPoly_eq_C_of_totalDegree_le_zero (FiniteElement.mem_localBDMSpace_iff.mp hp₀ i)
    have hq_deg : q.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun s hs ↦ ?_; by_contra hlt
      have hdeg : s.degree ≠ 0 := by change s.sum (fun _ e ↦ e) ≠ 0; omega
      exact (MvPolynomial.mem_support_iff.mp hs) (hq.coeff_eq_zero hdeg)
    have hq_C : q = MvPolynomial.C (q.coeff 0) := mvPoly_eq_C_of_totalDegree_le_zero hq_deg
    refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ (p₀ i).coeff 0), q.coeff 0, fun x ↦ ?_⟩
    rw [hf x]; ext i
    simp only [Pi.add_apply, FiniteElement.polyMulX_apply, map_add, map_mul, MvPolynomial.eval_X,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    conv_lhs => rw [hp₀_C i, hq_C]
    simp

private noncomputable def rt0ProbePt₁ (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • K.points 0 + (1 / 4 : ℝ) • K.points 1 + (1 / 4 : ℝ) • K.points 2

private noncomputable def rt0ProbePt₂ (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 4 : ℝ) • K.points 0 + (1 / 2 : ℝ) • K.points 1 + (1 / 4 : ℝ) • K.points 2

private lemma rt0ProbePt_mem_interior (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    rt0ProbePt₁ K ∈ interior K.closedSimplex ∧ rt0ProbePt₂ K ∈ interior K.closedSimplex := by
  have helper : ∀ w : Fin 3 → ℝ, (∀ i, 0 < w i) → ∑ i : Fin 3, w i = 1 →
      (w 0 • K.points 0 + w 1 • K.points 1 + w 2 • K.points 2) ∈ interior K.closedSimplex := by
    intro w hwpos hw1
    rw [mem_interior_closedSimplex_iff_barycentricAffine_pos]
    have hcomb : w 0 • K.points 0 + w 1 • K.points 1 + w 2 • K.points 2 =
        Finset.univ.affineCombination ℝ K.points w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
    intro i
    rw [hcomb, Finset.map_affineCombination _ _ _ hw1,
      Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp only [Function.comp_apply, Affine.Simplex.barycentricAffine_points, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hwpos i
  refine ⟨helper ![(1 / 2 : ℝ), 1 / 4, 1 / 4] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num),
    helper ![(1 / 4 : ℝ), 1 / 2, 1 / 4] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num)⟩

private lemma rt0ProbePt_sub_ne_zero (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    rt0ProbePt₁ K - rt0ProbePt₂ K ≠ 0 := by
  have hsub : rt0ProbePt₁ K - rt0ProbePt₂ K = (1 / 4 : ℝ) • (K.points 0 - K.points 1) := by
    dsimp only [rt0ProbePt₁, rt0ProbePt₂]; module
  rw [hsub]
  exact smul_ne_zero (by norm_num)
    (sub_ne_zero.mpr (K.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)))

/-- Linearly recovered local `RT_0` trace operator on triangle `K` evaluating a vector field `v`
at any point `x` via two interior barycentric probe points. -/
noncomputable def localRT0Trace (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let p₁ := (1 / 2 : ℝ) • K.points 0 + (1 / 4 : ℝ) • K.points 1 + (1 / 4 : ℝ) • K.points 2
  let p₂ := (1 / 4 : ℝ) • K.points 0 + (1 / 2 : ℝ) • K.points 1 + (1 / 4 : ℝ) • K.points 2
  v p₁ + (⟪v p₁ - v p₂, p₁ - p₂⟫ / ‖p₁ - p₂‖ ^ 2) • (x - p₁)

/-- Definitional unfolding of `localRT0Trace`. -/
theorem localRT0Trace_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Trace K v x =
      let p₁ := (1 / 2 : ℝ) • K.points 0 + (1 / 4 : ℝ) • K.points 1 + (1 / 4 : ℝ) • K.points 2
      let p₂ := (1 / 4 : ℝ) • K.points 0 + (1 / 2 : ℝ) • K.points 1 + (1 / 4 : ℝ) • K.points 2
      v p₁ + (⟪v p₁ - v p₂, p₁ - p₂⟫ / ‖p₁ - p₂‖ ^ 2) • (x - p₁) := by rfl

private lemma localRT0Trace_eq_probe (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Trace K v x = v (rt0ProbePt₁ K) +
      (⟪v (rt0ProbePt₁ K) - v (rt0ProbePt₂ K), rt0ProbePt₁ K - rt0ProbePt₂ K⟫ /
        ‖rt0ProbePt₁ K - rt0ProbePt₂ K‖ ^ 2) • (x - rt0ProbePt₁ K) := by rfl

private lemma localRT0Trace_add (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Trace K (u + v) x = localRT0Trace K u x + localRT0Trace K v x := by
  simp only [localRT0Trace_eq_probe, Pi.add_apply,
    show (u (rt0ProbePt₁ K) + v (rt0ProbePt₁ K)) - (u (rt0ProbePt₂ K) + v (rt0ProbePt₂ K)) =
      (u (rt0ProbePt₁ K) - u (rt0ProbePt₂ K)) + (v (rt0ProbePt₁ K) - v (rt0ProbePt₂ K)) by abel,
    inner_add_left, add_div, add_smul]
  abel

private lemma localRT0Trace_smul (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Trace K (c • v) x = c • localRT0Trace K v x := by
  simp only [localRT0Trace_eq_probe, Pi.smul_apply, ← smul_sub,
    real_inner_smul_left, mul_div_assoc, smul_smul, smul_add]

private lemma localRT0Trace_eq_of_eqOn (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {a : EuclideanSpace ℝ (Fin 2)} {b : ℝ}
    (hv : ∀ x ∈ interior K.closedSimplex, v x = a + b • x)
    (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Trace K v x = a + b • x := by
  obtain ⟨h1, h2⟩ := rt0ProbePt_mem_interior K
  have hv1 : v (rt0ProbePt₁ K) = a + b • rt0ProbePt₁ K := hv _ h1
  have hv2 : v (rt0ProbePt₂ K) = a + b • rt0ProbePt₂ K := hv _ h2
  have hdiv : ⟪v (rt0ProbePt₁ K) - v (rt0ProbePt₂ K), rt0ProbePt₁ K - rt0ProbePt₂ K⟫ /
      ‖rt0ProbePt₁ K - rt0ProbePt₂ K‖ ^ 2 = b := by
    rw [hv1, hv2, show a + b • rt0ProbePt₁ K - (a + b • rt0ProbePt₂ K) =
        b • (rt0ProbePt₁ K - rt0ProbePt₂ K) by module,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hne : ‖rt0ProbePt₁ K - rt0ProbePt₂ K‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (rt0ProbePt_sub_ne_zero K)
    field_simp
  rw [localRT0Trace_eq_probe, hdiv, hv1]; module

private lemma localRT0Trace_const (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Trace K (fun _ ↦ c) x = c := by
  simpa using localRT0Trace_eq_of_eqOn K (v := fun _ ↦ c) (a := c) (b := 0) (fun _ _ ↦ by simp) x

private lemma localRT0Trace_localRT0Basis (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    localRT0Trace K (localRT0Basis K i) x = localRT0Basis K i x := by
  rw [localRT0Trace_eq_of_eqOn K (v := localRT0Basis K i)
    (a := -((1 / (2 * K.volume)) • K.points i)) (b := 1 / (2 * K.volume))
    (fun y _ ↦ by rw [localRT0Basis_def]; module) x, localRT0Basis_def]
  module

namespace SimplicialMesh

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Normalized normal flux $|E| (\mathbf{v}|_K \cdot \mathbf{n}_K)|_E$ of a locally affine radial
vector field `v` across edge `e` from triangle `K`. -/
noncomputable def edgeNormalFlux (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  edgeLength e * ⟪localRT0Trace K v (edgeMidpoint e), mesh.edgeOutwardNormal K e⟫

/-- Definitional unfolding of `SimplicialMesh.edgeNormalFlux`. -/
theorem edgeNormalFlux_def (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeNormalFlux K e v =
      edgeLength e * ⟪localRT0Trace K v (edgeMidpoint e), mesh.edgeOutwardNormal K e⟫ := by rfl

/-- `mesh.edgeNormalFlux K e` vanishes on `0`. -/
@[simp] theorem edgeNormalFlux_zero (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeNormalFlux K e 0 = 0 := by
  rw [mesh.edgeNormalFlux_def, show localRT0Trace K 0 (edgeMidpoint e) = 0 from
    localRT0Trace_const K 0 (edgeMidpoint e), inner_zero_left, mul_zero]

/-- `mesh.edgeNormalFlux K e` is additive in the vector field. -/
@[simp] theorem edgeNormalFlux_add (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeNormalFlux K e (u + v) = mesh.edgeNormalFlux K e u + mesh.edgeNormalFlux K e v := by
  rw [mesh.edgeNormalFlux_def, mesh.edgeNormalFlux_def, mesh.edgeNormalFlux_def, localRT0Trace_add,
    inner_add_left, mul_add]

/-- `mesh.edgeNormalFlux K e` commutes with scalar multiplication. -/
@[simp] theorem edgeNormalFlux_smul (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeNormalFlux K e (c • v) = c * mesh.edgeNormalFlux K e v := by
  rw [mesh.edgeNormalFlux_def, mesh.edgeNormalFlux_def, localRT0Trace_smul, real_inner_smul_left]
  ring

/-- `mesh.edgeNormalFlux K e` negates under negation. -/
@[simp] theorem edgeNormalFlux_neg (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeNormalFlux K e (-v) = -mesh.edgeNormalFlux K e v := by
  simpa using mesh.edgeNormalFlux_smul K e (-1) v

/-- `mesh.edgeNormalFlux K e` distributes over subtraction. -/
@[simp] theorem edgeNormalFlux_sub (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeNormalFlux K e (u - v) = mesh.edgeNormalFlux K e u - mesh.edgeNormalFlux K e v := by
  rw [sub_eq_add_neg, mesh.edgeNormalFlux_add, mesh.edgeNormalFlux_neg, ← sub_eq_add_neg]

/-- Outside `elemEdges K`, `mesh.edgeNormalFlux K e v = 0`. -/
theorem edgeNormalFlux_eq_zero_of_notMem (mesh : SimplicialMesh Ω)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∉ elemEdges K)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeNormalFlux K e v = 0 := by
  rw [edgeNormalFlux_def, mesh.edgeOutwardNormal_eq_zero_of_notMem he, inner_zero_right, mul_zero]

/-- On a constant vector field `fun _ ↦ c`, `edgeNormalFlux` equals
`edgeLength e * ⟪c, mesh.edgeOutwardNormal K e⟫`. -/
@[simp]
theorem edgeNormalFlux_const (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeNormalFlux K e (fun _ ↦ c) = edgeLength e * ⟪c, mesh.edgeOutwardNormal K e⟫ := by
  rw [mesh.edgeNormalFlux_def, localRT0Trace_const]

/-- Kronecker delta property of `edgeNormalFlux` on `localRT0Basis K i`. -/
@[simp]
theorem edgeNormalFlux_localRT0Basis (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeNormalFlux K e (localRT0Basis K i) = if e = oppEdge K i then 1 else 0 := by
  classical
  rw [edgeNormalFlux_def, localRT0Trace_localRT0Basis]
  by_cases he : e ∈ elemEdges K
  · obtain ⟨j, rfl⟩ := (mem_elemEdges_iff K e).mp he
    rw [mesh.edgeOutwardNormal_oppEdge]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]
      exact edgeLength_mul_inner_localRT0Basis_outwardNormal K j
        (edgeMidpoint_mem_affineSpan_faceOpposite K j)
    · have hne : oppEdge K j ≠ oppEdge K i := (oppEdge_injective K).ne hji
      simp [hne, inner_localRT0Basis_outwardNormal_eq_zero K hji
        (edgeMidpoint_mem_affineSpan_faceOpposite K j)]
  · have hne : e ≠ oppEdge K i := fun h ↦ he (h ▸ oppEdge_mem_elemEdges K i)
    simp [hne, mesh.edgeOutwardNormal_eq_zero_of_notMem he]

/-- If `u` and `v` agree on `interior K.closedSimplex`, they have the same `edgeNormalFlux` on `K`.
-/
theorem edgeNormalFlux_congr_interior (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (huv : Set.EqOn u v (interior K.closedSimplex)) :
    mesh.edgeNormalFlux K e u = mesh.edgeNormalFlux K e v := by
  obtain ⟨h1, h2⟩ := rt0ProbePt_mem_interior K
  simp only [edgeNormalFlux_def, localRT0Trace_eq_probe, huv h1, huv h2]

private lemma eq_zero_of_rt0_flux_zero
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {a : EuclideanSpace ℝ (Fin 2)} {b : ℝ}
    (hflux : ∀ i : Fin 3,
      edgeLength (oppEdge K i) * ⟪a + b • edgeMidpoint (oppEdge K i), outwardNormal K i⟫ = 0) :
    a = 0 ∧ b = 0 := by
  have hsum : ∑ i : Fin 3,
      edgeLength (oppEdge K i) * ⟪a + b • edgeMidpoint (oppEdge K i), outwardNormal K i⟫ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hflux i
  have hdiv : ∑ i : Fin 3,
      edgeLength (oppEdge K i) * ⟪a + b • edgeMidpoint (oppEdge K i), outwardNormal K i⟫ =
      2 * K.volume * b := by
    have hsplit : ∀ i : Fin 3,
        edgeLength (oppEdge K i) * ⟪a + b • edgeMidpoint (oppEdge K i), outwardNormal K i⟫ =
          ⟪a, edgeLength (oppEdge K i) • outwardNormal K i⟫ +
            b * (edgeLength (oppEdge K i) *
              ⟪edgeMidpoint (oppEdge K i), outwardNormal K i⟫) := fun i ↦ by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← inner_sum, sum_edgeLength_smul_outwardNormal,
      inner_zero_right, zero_add, ← Finset.mul_sum,
      sum_edgeLength_mul_inner_edgeMidpoint_outwardNormal]
    ring
  have hb : b = 0 := by
    rw [hdiv] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero K.volume_pos.ne')
  have ha_perp : ∀ i : Fin 3, ⟪K.barycentricGrad i, a⟫ = 0 := fun i ↦ by
    have hi := hflux i; rw [hb, zero_smul, add_zero] at hi
    have hL := (edgeLength_pos_of_mem_elemEdges (oppEdge_mem_elemEdges K i)).ne'
    have h0 : ⟪a, outwardNormal K i⟫ = 0 := (mul_eq_zero.mp hi).resolve_left hL
    rw [barycentricGrad_eq_neg_norm_smul_outwardNormal, neg_smul, inner_neg_left,
      real_inner_smul_left, real_inner_comm, h0, mul_zero, neg_zero]
  have ha : a = 0 := by
    have h1 : K.points 0 + a = ∑ i : Fin 3, K.barycentricAffine i (K.points 0 + a) • K.points i :=
      (eq_sum_barycentricAffine_smul K (K.points 0 + a)).symm
    have hcoord : ∀ i : Fin 3, K.barycentricAffine i (K.points 0 + a) =
        K.barycentricAffine i (K.points 0) := fun i ↦ by
      rw [K.barycentricAffine_apply, K.barycentricAffine_apply, vsub_eq_sub, vsub_eq_sub,
        show K.points 0 + a - K.altitudeFoot i = (K.points 0 - K.altitudeFoot i) + a by abel,
        inner_add_right, ha_perp i, add_zero]
    simp_rw [hcoord, eq_sum_barycentricAffine_smul K (K.points 0)] at h1
    have hsub := congrArg (· - K.points 0) h1
    simpa using hsub
  exact ⟨ha, hb⟩

/-- Local `RT_0` expansion on `interior K.closedSimplex`: any affine radial field `a + b • x`
equals `∑ i : Fin 3, flux_i • localRT0Basis K i x`. -/
theorem eq_sum_localRT0Basis_of_rt0 (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    a + b • x = ∑ i : Fin 3,
      mesh.edgeNormalFlux K (oppEdge K i) (fun y ↦ a + b • y) • localRT0Basis K i x := by
  let fl (i : Fin 3) := mesh.edgeNormalFlux K (oppEdge K i) (fun z ↦ a + b • z)
  let g (y : EuclideanSpace ℝ (Fin 2)) := ∑ i : Fin 3, fl i • localRT0Basis K i y
  let a' := ∑ i : Fin 3, fl i • -((1 / (2 * K.volume)) • K.points i)
  let b' := ∑ i : Fin 3, fl i * (1 / (2 * K.volume))
  have hg_form : ∀ y, g y = a' + b' • y := fun y ↦ by
    simp only [g, a', b', localRT0Basis_def, smul_sub, smul_neg, smul_smul,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_smul]
    abel
  have hdiff : a - a' = 0 ∧ b - b' = 0 := by
    refine eq_zero_of_rt0_flux_zero K fun j ↦ ?_
    have hfl : mesh.edgeNormalFlux K (oppEdge K j) g = fl j := by
      have hg_fun : g = ∑ i : Fin 3, fl i • localRT0Basis K i := by ext y; simp [g]
      rw [hg_fun]
      have hlin : ∀ s : Finset (Fin 3),
          mesh.edgeNormalFlux K (oppEdge K j) (∑ i ∈ s, fl i • localRT0Basis K i) =
          ∑ i ∈ s, fl i * mesh.edgeNormalFlux K (oppEdge K j) (localRT0Basis K i) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, mesh.edgeNormalFlux_add,
            mesh.edgeNormalFlux_smul, ih]
      rw [hlin Finset.univ]
      simp_rw [mesh.edgeNormalFlux_localRT0Basis, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [(oppEdge_injective K).ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hfg : mesh.edgeNormalFlux K (oppEdge K j) (fun y ↦ (a - a') + (b - b') • y) = 0 := by
      rw [show (fun y ↦ (a - a') + (b - b') • y) = (fun y ↦ a + b • y) - g from by
        funext y; rw [Pi.sub_apply, hg_form y]; module, mesh.edgeNormalFlux_sub, hfl, sub_self]
    rw [edgeNormalFlux_def, localRT0Trace_eq_of_eqOn K (v := fun y ↦ (a - a') + (b - b') • y)
        (a := a - a') (b := b - b') (fun _ _ ↦ rfl), edgeOutwardNormal_oppEdge] at hfg
    exact hfg
  have haa' : a = a' := sub_eq_zero.mp hdiff.1
  have hbb' : b = b' := sub_eq_zero.mp hdiff.2
  calc a + b • x = a' + b' • x := by rw [haa', hbb']
    _ = g x := (hg_form x).symm

/-- Global $H(\mathrm{div})$-conforming lowest-order Raviart–Thomas space with homogeneous normal
boundary condition on boundary edges. -/
def rt0Space (mesh : SimplicialMesh Ω) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  carrier := {v |
    (∀ x, (∀ K ∈ mesh.elems, x ∉ interior K.closedSimplex) → v x = 0) ∧
    (∀ K ∈ mesh.elems, ∃ (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      ∀ x ∈ interior K.closedSimplex, v x = a + b • x) ∧
    (∀ e ∈ mesh.interiorEdges, ∀ K₁ ∈ mesh.edgeElems e, ∀ K₂ ∈ mesh.edgeElems e,
      K₁ ≠ K₂ → mesh.edgeNormalFlux K₁ e v + mesh.edgeNormalFlux K₂ e v = 0) ∧
    (∀ e ∈ mesh.boundaryEdges, ∀ K ∈ mesh.edgeElems e, mesh.edgeNormalFlux K e v = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨0, 0, fun _ _ ↦ by simp⟩,
    fun _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  add_mem' {u v} hu hv := by
    refine ⟨fun x hx ↦ by simp [hu.1 x hx, hv.1 x hx], fun K hK ↦ ?_,
      fun e he K₁ hK₁ K₂ hK₂ hne ↦ ?_, fun e he K hK ↦ ?_⟩
    · obtain ⟨a₁, b₁, ha₁⟩ := hu.2.1 K hK; obtain ⟨a₂, b₂, ha₂⟩ := hv.2.1 K hK
      exact ⟨a₁ + a₂, b₁ + b₂, fun x hx ↦ by rw [Pi.add_apply, ha₁ x hx, ha₂ x hx]; module⟩
    · rw [mesh.edgeNormalFlux_add, mesh.edgeNormalFlux_add]
      linarith [hu.2.2.1 e he K₁ hK₁ K₂ hK₂ hne, hv.2.2.1 e he K₁ hK₁ K₂ hK₂ hne]
    · rw [mesh.edgeNormalFlux_add, hu.2.2.2 e he K hK, hv.2.2.2 e he K hK, add_zero]
  smul_mem' c {v} hv := by
    refine ⟨fun x hx ↦ by simp [hv.1 x hx], fun K hK ↦ ?_,
      fun e he K₁ hK₁ K₂ hK₂ hne ↦ ?_, fun e he K hK ↦ ?_⟩
    · obtain ⟨a, b, ha⟩ := hv.2.1 K hK
      exact ⟨c • a, c * b, fun x hx ↦ by rw [Pi.smul_apply, ha x hx]; module⟩
    · rw [mesh.edgeNormalFlux_smul, mesh.edgeNormalFlux_smul, ← mul_add,
        hv.2.2.1 e he K₁ hK₁ K₂ hK₂ hne, mul_zero]
    · rw [mesh.edgeNormalFlux_smul, hv.2.2.2 e he K hK, mul_zero]

/-- Membership characterization for `SimplicialMesh.rt0Space`. -/
theorem mem_rt0Space_iff (mesh : SimplicialMesh Ω)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    v ∈ mesh.rt0Space ↔
      (∀ x, (∀ K ∈ mesh.elems, x ∉ interior K.closedSimplex) → v x = 0) ∧
      (∀ K ∈ mesh.elems, ∃ (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
        ∀ x ∈ interior K.closedSimplex, v x = a + b • x) ∧
      (∀ e ∈ mesh.interiorEdges, ∀ K₁ ∈ mesh.edgeElems e, ∀ K₂ ∈ mesh.edgeElems e,
        K₁ ≠ K₂ → mesh.edgeNormalFlux K₁ e v + mesh.edgeNormalFlux K₂ e v = 0) ∧
      (∀ e ∈ mesh.boundaryEdges, ∀ K ∈ mesh.edgeElems e, mesh.edgeNormalFlux K e v = 0) :=
  by rfl

/-- Canonical length-weighted normal flux $|E| (\mathbf{v} \cdot \mathbf{n}_E)|_E$ using the
canonical orientation element `mesh.edgeOrientElem e`. -/
noncomputable def edgeFlux (mesh : SimplicialMesh Ω)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let _ := Classical.decPred (· ∈ mesh.edges)
  if e ∈ mesh.edges then mesh.edgeNormalFlux (mesh.edgeOrientElem e) e v else 0

/-- Definitional unfolding of `SimplicialMesh.edgeFlux`. -/
theorem edgeFlux_def (mesh : SimplicialMesh Ω) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeFlux e v =
      let _ := Classical.decPred (· ∈ mesh.edges)
      if e ∈ mesh.edges then mesh.edgeNormalFlux (mesh.edgeOrientElem e) e v else 0 := by rfl

/-- `mesh.edgeFlux e` vanishes on `0`. -/
@[simp] theorem edgeFlux_zero (mesh : SimplicialMesh Ω) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeFlux e 0 = 0 := by
  classical
  rw [mesh.edgeFlux_def]; split_ifs <;> simp

/-- `mesh.edgeFlux e` is additive in the vector field. -/
@[simp] theorem edgeFlux_add (mesh : SimplicialMesh Ω) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeFlux e (u + v) = mesh.edgeFlux e u + mesh.edgeFlux e v := by
  classical
  rw [mesh.edgeFlux_def, mesh.edgeFlux_def, mesh.edgeFlux_def]; split_ifs <;> simp

/-- `mesh.edgeFlux e` commutes with scalar multiplication. -/
@[simp] theorem edgeFlux_smul (mesh : SimplicialMesh Ω) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.edgeFlux e (c • v) = c * mesh.edgeFlux e v := by
  classical
  rw [mesh.edgeFlux_def, mesh.edgeFlux_def]; split_ifs <;> simp

/-- For any `v ∈ mesh.rt0Space` and boundary edge `e ∈ mesh.boundaryEdges`, `mesh.edgeFlux e v = 0`.
-/
theorem edgeFlux_eq_zero_of_mem_boundaryEdges (mesh : SimplicialMesh Ω)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : v ∈ mesh.rt0Space)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.boundaryEdges) :
    mesh.edgeFlux e v = 0 := by
  classical
  have hed : e ∈ mesh.edges := mesh.boundaryEdges_subset he
  rw [edgeFlux_def]; simp only [hed, ↓reduceIte]
  exact hv.2.2.2 e he _ (mesh.edgeOrientElem_mem_edgeElems hed)

/-- For any `v ∈ mesh.rt0Space`, `e ∈ mesh.edges`, and `K ∈ mesh.edgeElems e`,
`mesh.edgeNormalFlux K e v = mesh.edgeRelSign K e * mesh.edgeFlux e v`. -/
theorem edgeNormalFlux_eq_edgeRelSign_mul_edgeFlux (mesh : SimplicialMesh Ω)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : v ∈ mesh.rt0Space)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.edges)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.edgeElems e) :
    mesh.edgeNormalFlux K e v = mesh.edgeRelSign K e * mesh.edgeFlux e v := by
  classical
  rw [edgeFlux_def]; simp only [he, ↓reduceIte]
  by_cases hKo : K = mesh.edgeOrientElem e
  · rw [hKo, mesh.edgeRelSign_edgeOrientElem, one_mul]
  · have hKo_mem := mesh.edgeOrientElem_mem_edgeElems he
    have he_int : e ∈ mesh.interiorEdges := by
      rw [mesh.edges_eq_interiorEdges_union_boundaryEdges, Finset.mem_union] at he
      rcases he with hi | hb
      · exact hi
      · exfalso; rw [mem_boundaryEdges_iff] at hb
        obtain ⟨K₀, hK₀⟩ := Finset.card_eq_one.mp hb.2
        have h1 : K = K₀ := by rw [hK₀, Finset.mem_singleton] at hK; exact hK
        have h2 : mesh.edgeOrientElem e = K₀ := by
          rw [hK₀, Finset.mem_singleton] at hKo_mem; exact hKo_mem
        exact hKo (h1.trans h2.symm)
    have hsum := hv.2.2.1 e he_int K hK (mesh.edgeOrientElem e) hKo_mem hKo
    have hsign : mesh.edgeRelSign K e = -1 := by simp [edgeRelSign_def, hKo]
    rw [hsign]; linarith

/-- Global lowest-order Raviart–Thomas basis function associated with an edge `e₀`, oriented
coherently with `mesh.unitEdgeNormal e₀`. -/
noncomputable def rt0Basis (mesh : SimplicialMesh Ω)
    (e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := by
  classical
  exact fun x ↦
    ∑ K ∈ mesh.elems,
      if x ∈ interior K.closedSimplex then
        ∑ i : Fin 3, if oppEdge K i = e₀ then mesh.edgeRelSign K e₀ • localRT0Basis K i x else 0
      else 0

/-- Definitional unfolding of `SimplicialMesh.rt0Basis`. -/
theorem rt0Basis_def (mesh : SimplicialMesh Ω)
    (e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    mesh.rt0Basis e₀ x = by
      classical
      exact ∑ K ∈ mesh.elems,
        if x ∈ interior K.closedSimplex then
          ∑ i : Fin 3, if oppEdge K i = e₀ then mesh.edgeRelSign K e₀ • localRT0Basis K i x else 0
        else 0 := by rfl

/-- Outside element interiors, `mesh.rt0Basis e₀` vanishes. -/
theorem rt0Basis_apply_of_notMem_interiors (mesh : SimplicialMesh Ω)
    (e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ K ∈ mesh.elems, x ∉ interior K.closedSimplex) :
    mesh.rt0Basis e₀ x = 0 := by
  classical
  rw [mesh.rt0Basis_def]
  exact Finset.sum_eq_zero fun K hK ↦ by simp [hx K hK]

/-- On `interior K.closedSimplex` (`K ∈ mesh.elems`), `mesh.rt0Basis e₀` reduces to the single
element contribution on `K`. -/
theorem rt0Basis_apply_of_mem_interior (mesh : SimplicialMesh Ω)
    (e₀ : Sym2 (EuclideanSpace ℝ (Fin 2)))
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior K.closedSimplex) :
    mesh.rt0Basis e₀ x =
      let _ := Classical.decEq (Sym2 (EuclideanSpace ℝ (Fin 2)))
      ∑ i : Fin 3, if oppEdge K i = e₀ then mesh.edgeRelSign K e₀ • localRT0Basis K i x else 0 := by
  classical
  rw [rt0Basis_def, Finset.sum_eq_single K]
  · simp only [hx, ↓reduceIte]; convert rfl
  · intro K' hK' hne
    have hnot := (mesh.disjoint_interiors K hK K' hK' hne.symm).notMem_of_mem_left hx
    simp [hnot]
  · intro hnot; exact absurd hK hnot

/-- Element normal flux of `mesh.rt0Basis e₀` across edge `e` of `K ∈ mesh.elems`. -/
@[simp]
theorem edgeNormalFlux_rt0Basis (mesh : SimplicialMesh Ω)
    (e₀ : Sym2 (EuclideanSpace ℝ (Fin 2)))
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeNormalFlux K e (mesh.rt0Basis e₀) =
      if e = e₀ ∧ e ∈ elemEdges K then mesh.edgeRelSign K e₀ else 0 := by
  classical
  have hcongr : Set.EqOn (mesh.rt0Basis e₀)
      (∑ i : Fin 3,
        (if oppEdge K i = e₀ then mesh.edgeRelSign K e₀ else 0) • localRT0Basis K i)
      (interior K.closedSimplex) := by
    intro x hx; rw [mesh.rt0Basis_apply_of_mem_interior e₀ hK hx]
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  rw [mesh.edgeNormalFlux_congr_interior K e hcongr]
  have hlin : ∀ s : Finset (Fin 3),
      mesh.edgeNormalFlux K e
        (∑ i ∈ s, (if oppEdge K i = e₀ then mesh.edgeRelSign K e₀ else 0) •
          localRT0Basis K i) =
      ∑ i ∈ s, (if oppEdge K i = e₀ then mesh.edgeRelSign K e₀ else 0) *
        mesh.edgeNormalFlux K e (localRT0Basis K i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, mesh.edgeNormalFlux_add,
        mesh.edgeNormalFlux_smul, ih]
  rw [hlin Finset.univ]
  simp_rw [mesh.edgeNormalFlux_localRT0Basis]
  by_cases hcond : e = e₀ ∧ e ∈ elemEdges K
  · rcases hcond with ⟨rfl, heK⟩
    obtain ⟨i₀, rfl⟩ := (mem_elemEdges_iff K e).mp heK
    simp only [heK, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hii₀; simp [(oppEdge_injective K).ne hii₀]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd ⟨h2.trans h1, h2 ▸ oppEdge_mem_elemEdges K i⟩ hcond
    · simp
    · simp
    · simp

/-- For every interior edge `e₀ ∈ mesh.interiorEdges`, `mesh.rt0Basis e₀` belongs to
`mesh.rt0Space`. -/
theorem rt0Basis_mem_rt0Space (mesh : SimplicialMesh Ω)
    {e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))} (he₀ : e₀ ∈ mesh.interiorEdges) :
    mesh.rt0Basis e₀ ∈ mesh.rt0Space := by
  classical
  refine ⟨fun x hx ↦ mesh.rt0Basis_apply_of_notMem_interiors e₀ hx, fun K hK ↦ ?_,
    fun e he K₁ hK₁ K₂ hK₂ hne ↦ ?_, fun e he K hK ↦ ?_⟩
  · by_cases heK : e₀ ∈ elemEdges K
    · obtain ⟨i₀, hi₀⟩ := (mem_elemEdges_iff K e₀).mp heK
      let c := mesh.edgeRelSign K e₀ / (2 * K.volume)
      refine ⟨-(c • K.points i₀), c, fun x hx ↦ ?_⟩
      rw [mesh.rt0Basis_apply_of_mem_interior e₀ hK hx, Finset.sum_eq_single i₀]
      · simp only [hi₀, ↓reduceIte, localRT0Basis_def, smul_smul, smul_sub, c]
        rw [mul_one_div]; module
      · intro i _ hii₀
        have hneq : oppEdge K i ≠ e₀ := fun h ↦ hii₀ ((oppEdge_injective K) (h.trans hi₀.symm))
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · refine ⟨0, 0, fun x hx ↦ ?_⟩
      rw [mesh.rt0Basis_apply_of_mem_interior e₀ hK hx, zero_smul, add_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hneq : oppEdge K i ≠ e₀ := fun h ↦ heK (h ▸ oppEdge_mem_elemEdges K i)
        simp [hneq]
  · obtain ⟨hK₁m, heK₁⟩ := (mesh.mem_edgeElems_iff e K₁).mp hK₁
    obtain ⟨hK₂m, heK₂⟩ := (mesh.mem_edgeElems_iff e K₂).mp hK₂
    rw [mesh.edgeNormalFlux_rt0Basis e₀ hK₁m e, mesh.edgeNormalFlux_rt0Basis e₀ hK₂m e]
    by_cases hee₀ : e = e₀
    · subst hee₀
      simp only [heK₁, heK₂, and_self, ↓reduceIte]
      rw [mesh.edgeRelSign_eq_neg_of_ne hK₁ hK₂ hne, add_neg_cancel]
    · simp [hee₀]
  · obtain ⟨hKm, _⟩ := (mesh.mem_edgeElems_iff e K).mp hK
    have hne : e ≠ e₀ := fun h ↦
      (Finset.disjoint_left.mp mesh.disjoint_interiorEdges_boundaryEdges) he₀ (h ▸ he)
    simp [mesh.edgeNormalFlux_rt0Basis e₀ hKm e, hne]

/-- Kronecker delta property of `edgeFlux` on `rt0Basis` over `mesh.interiorEdges`. -/
@[simp]
theorem edgeFlux_rt0Basis (mesh : SimplicialMesh Ω)
    {e e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ mesh.interiorEdges) (he₀ : e₀ ∈ mesh.interiorEdges) :
    mesh.edgeFlux e (mesh.rt0Basis e₀) = if e = e₀ then 1 else 0 := by
  classical
  have hed : e ∈ mesh.edges := mesh.interiorEdges_subset he
  have hKo := mesh.edgeOrientElem_mem_edgeElems hed
  obtain ⟨hKm, heK⟩ := (mesh.mem_edgeElems_iff e _).mp hKo
  rw [edgeFlux_def]; simp only [hed, ↓reduceIte, mesh.edgeNormalFlux_rt0Basis e₀ hKm e]
  by_cases hee₀ : e = e₀
  · subst hee₀; simp [heK]
  · simp [hee₀]

/-- Every `v ∈ mesh.rt0Space` decomposes uniquely in the interior-edge basis
`∑ e ∈ mesh.interiorEdges, mesh.edgeFlux e v • mesh.rt0Basis e`. -/
theorem eq_sum_rt0Basis_of_mem_rt0Space (mesh : SimplicialMesh Ω)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : v ∈ mesh.rt0Space) :
    v = ∑ e ∈ mesh.interiorEdges, mesh.edgeFlux e v • mesh.rt0Basis e := by
  classical
  funext x; rw [Finset.sum_apply]
  by_cases hx : ∃ K ∈ mesh.elems, x ∈ interior K.closedSimplex
  · obtain ⟨K, hK, hxK⟩ := hx
    obtain ⟨a, b, hab⟩ := hv.2.1 K hK
    have hfl : ∀ i : Fin 3,
        mesh.edgeNormalFlux K (oppEdge K i) (fun y ↦ a + b • y) =
          mesh.edgeNormalFlux K (oppEdge K i) v := fun i ↦
      mesh.edgeNormalFlux_congr_interior K (oppEdge K i) (fun y hy ↦ (hab y hy).symm)
    rw [hab x hxK, mesh.eq_sum_localRT0Basis_of_rt0 K a b x]
    simp_rw [hfl]
    have hsum_elem :
        (∑ i : Fin 3, mesh.edgeNormalFlux K (oppEdge K i) v • localRT0Basis K i x) =
          ∑ e ∈ elemEdges K, if e ∈ mesh.interiorEdges then
            (mesh.edgeFlux e v * mesh.edgeRelSign K e) •
              (∑ i : Fin 3, if oppEdge K i = e then localRT0Basis K i x else 0) else 0 := by
      refine Finset.sum_bij (fun i _ ↦ oppEdge K i)
        (fun i _ ↦ oppEdge_mem_elemEdges K i)
        (fun i _ j _ h ↦ oppEdge_injective K h)
        (fun e he ↦ by
          obtain ⟨i, hi⟩ := (mem_elemEdges_iff K e).mp he
          exact ⟨i, Finset.mem_univ i, hi⟩)
        (fun i _ ↦ ?_)
      have he_mem := mesh.elemEdges_subset_edges hK (oppEdge_mem_elemEdges K i)
      have hKi : K ∈ mesh.edgeElems (oppEdge K i) :=
        (mesh.mem_edgeElems_iff _ K).mpr ⟨hK, oppEdge_mem_elemEdges K i⟩
      have hinner :
          (∑ j : Fin 3, if oppEdge K j = oppEdge K i then localRT0Basis K j x else 0) =
            localRT0Basis K i x := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [(oppEdge_injective K).ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hinner]
      by_cases hint : oppEdge K i ∈ mesh.interiorEdges
      · simp only [hint, ↓reduceIte,
          mesh.edgeNormalFlux_eq_edgeRelSign_mul_edgeFlux hv he_mem hKi, mul_comm]
      · have hbdry : oppEdge K i ∈ mesh.boundaryEdges := by
          rw [mesh.edges_eq_interiorEdges_union_boundaryEdges, Finset.mem_union] at he_mem
          exact he_mem.resolve_left hint
        simp only [hint, ↓reduceIte, hv.2.2.2 _ hbdry K hKi, zero_smul]
    have hbasis_eval : ∀ e ∈ mesh.interiorEdges,
        (mesh.edgeFlux e v • mesh.rt0Basis e) x =
          if e ∈ elemEdges K then (mesh.edgeFlux e v * mesh.edgeRelSign K e) •
            (∑ i : Fin 3, if oppEdge K i = e then localRT0Basis K i x else 0) else 0 := by
      intro e _
      rw [Pi.smul_apply, mesh.rt0Basis_apply_of_mem_interior e hK hxK]
      by_cases heK : e ∈ elemEdges K
      · simp only [heK, ↓reduceIte, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [smul_smul]
      · simp only [heK, ↓reduceIte]
        rw [smul_eq_zero]; right
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hneq : oppEdge K i ≠ e := fun h ↦ heK (h ▸ oppEdge_mem_elemEdges K i)
          simp [hneq]
    rw [hsum_elem, Finset.sum_congr rfl hbasis_eval, ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1; ext e; simp [and_comm]
  · push Not at hx
    rw [hv.1 x hx]
    exact (Finset.sum_eq_zero fun e _ ↦ by
      simp [mesh.rt0Basis_apply_of_notMem_interiors e hx]).symm

/-- Canonical linear isomorphism between `mesh.rt0Space` and interior-edge flux vectors
`mesh.interiorEdges → ℝ`. -/
noncomputable def rt0FluxEquiv (mesh : SimplicialMesh Ω) :
    mesh.rt0Space ≃ₗ[ℝ] (mesh.interiorEdges → ℝ) where
  toFun v e := mesh.edgeFlux e.1 v.1
  map_add' u v := by ext e; exact mesh.edgeFlux_add e.1 u.1 v.1
  map_smul' c v := by ext e; exact mesh.edgeFlux_smul e.1 c v.1
  invFun c := ⟨∑ e : mesh.interiorEdges, c e • mesh.rt0Basis e.1,
    Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (mesh.rt0Basis_mem_rt0Space e.2)⟩
  left_inv v := by
    ext x; dsimp only
    rw [Finset.sum_coe_sort mesh.interiorEdges fun e ↦ mesh.edgeFlux e v.1 • mesh.rt0Basis e,
      ← mesh.eq_sum_rt0Basis_of_mem_rt0Space v.2]
  right_inv c := by
    classical
    ext e₀; dsimp only
    have hcoe : (∑ e : mesh.interiorEdges, c e • mesh.rt0Basis e.1) =
        ∑ e ∈ mesh.interiorEdges,
          (if h : e ∈ mesh.interiorEdges then c ⟨e, h⟩ else 0) • mesh.rt0Basis e := by
      rw [← Finset.sum_coe_sort mesh.interiorEdges
        (fun e ↦ (if h : e ∈ mesh.interiorEdges then c ⟨e, h⟩ else 0) • mesh.rt0Basis e)]
      refine Fintype.sum_congr _ _ fun e ↦ by simp [e.2]
    have hlin : ∀ s : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))),
        mesh.edgeFlux e₀.1
          (∑ e ∈ s, (if h : e ∈ mesh.interiorEdges then c ⟨e, h⟩ else 0) • mesh.rt0Basis e) =
        ∑ e ∈ s, (if h : e ∈ mesh.interiorEdges then c ⟨e, h⟩ else 0) *
          mesh.edgeFlux e₀.1 (mesh.rt0Basis e) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert e s he ih =>
        rw [Finset.sum_insert he, Finset.sum_insert he, mesh.edgeFlux_add,
          mesh.edgeFlux_smul, ih]
    rw [hcoe, hlin mesh.interiorEdges, Finset.sum_eq_single e₀.1]
    · simp [e₀.2, mesh.edgeFlux_rt0Basis e₀.2 e₀.2]
    · intro e he hee₀; simp [he, mesh.edgeFlux_rt0Basis e₀.2 he, hee₀.symm]
    · intro h; exact absurd e₀.2 h

/-- Evaluation of `mesh.rt0FluxEquiv` at an interior edge `e`. -/
@[simp, grind =]
theorem rt0FluxEquiv_apply (mesh : SimplicialMesh Ω) (v : mesh.rt0Space)
    (e : mesh.interiorEdges) :
    mesh.rt0FluxEquiv v e = mesh.edgeFlux e.1 v.1 := by rfl

/-- Evaluation of `mesh.rt0FluxEquiv.symm` as a linear combination of `mesh.rt0Basis`. -/
theorem rt0FluxEquiv_symm_apply (mesh : SimplicialMesh Ω) (c : mesh.interiorEdges → ℝ) :
    (mesh.rt0FluxEquiv.symm c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      ∑ e : mesh.interiorEdges, c e • mesh.rt0Basis e.1 := by rfl

/-- The interior-edge flux of `mesh.rt0FluxEquiv.symm c` recovers `c`. -/
@[simp]
theorem edgeFlux_rt0FluxEquiv_symm (mesh : SimplicialMesh Ω)
    (c : mesh.interiorEdges → ℝ) (e : mesh.interiorEdges) :
    mesh.edgeFlux e.1 (mesh.rt0FluxEquiv.symm c :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = c e := by
  simpa only [rt0FluxEquiv_apply] using congrFun (mesh.rt0FluxEquiv.apply_symm_apply c) e

end SimplicialMesh

end RT0SpaceSection

end Papers.arxiv_2303_14216
