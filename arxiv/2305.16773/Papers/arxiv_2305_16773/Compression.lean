module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Operators
public import Papers.arxiv_2305_16773.Connectivity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Operator Compression and Block-Triangular Spectral Decomposition

Operator compressions to vertex subsets on weighted Hilbert spaces, correspondence with induced
subdigraph adjacency and Laplacian operators on closed-in/closed-out subsets (sources and sinks),
block-triangular matrix decomposition, and spectral decomposition of `L⁺` and `L⁻`
(`arXiv:2305.16773v1`, Section 3: `\label{def:compression}`, `\label{prop:compression_on_SF}`
and remark).
-/

public section

namespace Papers.arxiv_2305_16773

open Finset

namespace WeightedL2

variable {X : Type*} {m : X → ℝ} {hm : ∀ x : X, 0 < m x}

private theorem sum_eq_sum_subtype {α : Type*} [AddCommMonoid α] [Fintype X] (U : Set X)
    [Fintype U] (f : ∀ x : X, x ∈ U → α) (g : X → α)
    (hgU : ∀ (x : X) (hx : x ∈ U), g x = f x hx) (hg0 : ∀ x ∉ U, g x = 0) :
    ∑ x : X, g x = ∑ u : U, f u.1 u.2 := by
  classical
  rw [show ∑ x : X, g x = ∑ x ∈ univ.filter (· ∈ U), g x from by
    rw [sum_filter]; exact sum_congr rfl fun x _ ↦ by split_ifs with hx <;> [rfl; exact hg0 x hx]]
  exact sum_bij (fun x hx ↦ ⟨x, (mem_filter.mp hx).2⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u _ ↦ ⟨u.1, mem_filter.mpr ⟨mem_univ _, u.2⟩, Subtype.ext rfl⟩)
    (fun x hx ↦ hgU x (mem_filter.mp hx).2)

/-- Restriction linear map `ℓ₂(X, m) →ₗ[ℂ] ℓ₂(U, m|_U)`. -/
def restrict (m : X → ℝ) (hm : ∀ x : X, 0 < m x) (U : Set X) :
    WeightedL2 m hm →ₗ[ℂ] WeightedL2 (fun u : U ↦ m u.1) (fun u ↦ hm u.1) where
  toFun φ := ⟨fun u ↦ φ u.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_def (m : X → ℝ) (hm : ∀ x : X, 0 < m x) (U : Set X) :
    restrict m hm U = ⟨⟨fun φ ↦ ⟨fun u ↦ φ u.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := by rw [restrict]

@[simp] theorem restrict_apply (m : X → ℝ) (hm : ∀ x : X, 0 < m x) (U : Set X)
    (φ : WeightedL2 m hm) (u : U) : restrict m hm U φ u = φ u.1 := by rw [restrict]; rfl

/-- Natural zero-extension linear isometry `ι_U : ℓ₂(U, m|_U) →ₗᵢ[ℂ] ℓ₂(X, m)`
(Definition `def:compression`). -/
noncomputable def subspaceEmbed (m : X → ℝ) (hm : ∀ x : X, 0 < m x) (U : Set X)
    [Fintype X] [Fintype U] :
    WeightedL2 (fun u : U ↦ m u.1) (fun u ↦ hm u.1) →ₗᵢ[ℂ] WeightedL2 m hm where
  toFun φ := by classical exact ⟨fun x ↦ if hx : x ∈ U then φ ⟨x, hx⟩ else 0⟩
  map_add' φ ψ := by
    classical
    ext x; simp only [add_apply, coe_mk]; split_ifs <;> simp
  map_smul' c φ := by
    classical
    ext x; simp only [smul_apply, coe_mk, RingHom.id_apply]; split_ifs <;> simp
  norm_map' φ := by
    classical
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum, norm_sq_eq_sum]
    exact sum_eq_sum_subtype U (fun x hx ↦ ‖φ ⟨x, hx⟩‖ ^ 2 * m x) _
      (fun x hx ↦ by simp [hx]) (fun x hx ↦ by simp [hx])

theorem subspaceEmbed_apply (U : Set X) [Fintype X] [Fintype U] [DecidablePred (· ∈ U)]
    (φ : WeightedL2 (fun u : U ↦ m u.1) (fun u ↦ hm u.1)) (x : X) :
    subspaceEmbed m hm U φ x = if hx : x ∈ U then φ ⟨x, hx⟩ else 0 := by
  dsimp [subspaceEmbed]; split_ifs <;> rfl

@[simp] theorem subspaceEmbed_apply_mem {U : Set X} [Fintype X] [Fintype U]
    (φ : WeightedL2 (fun u : U ↦ m u.1) (fun u ↦ hm u.1)) {x : X} (hx : x ∈ U) :
    subspaceEmbed m hm U φ x = φ ⟨x, hx⟩ := by dsimp [subspaceEmbed]; split_ifs; rfl

@[simp] theorem subspaceEmbed_apply_not_mem {U : Set X} [Fintype X] [Fintype U]
    (φ : WeightedL2 (fun u : U ↦ m u.1) (fun u ↦ hm u.1)) {x : X} (hx : x ∉ U) :
    subspaceEmbed m hm U φ x = 0 := by dsimp [subspaceEmbed]; split_ifs; rfl

theorem subspaceEmbed_adjoint_eq_restrict {U : Set X} [Fintype X] [Fintype U] :
    LinearMap.adjoint (subspaceEmbed m hm U).toLinearMap = restrict m hm U := by
  classical
  refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  rw [LinearMap.adjoint_inner_right, inner_eq_sum, inner_eq_sum]
  exact sum_eq_sum_subtype U (fun x hx ↦ starRingEnd ℂ (ψ ⟨x, hx⟩) * φ x * (m x : ℂ)) _
    (fun x hx ↦ by simp [hx]) (fun x hx ↦ by simp [hx])

@[simp] theorem subspaceEmbed_adjoint_apply {U : Set X} [Fintype X] [Fintype U]
    (φ : WeightedL2 m hm) (u : U) :
    (LinearMap.adjoint (subspaceEmbed m hm U).toLinearMap φ) u = φ u.1 := by
  rw [subspaceEmbed_adjoint_eq_restrict, restrict_apply]

theorem subspaceEmbed_adjoint_comp_self {U : Set X} [Fintype X] [Fintype U] :
    LinearMap.adjoint (subspaceEmbed m hm U).toLinearMap ∘ₗ
        (subspaceEmbed m hm U).toLinearMap = LinearMap.id := by ext φ u; simp

@[simp] theorem subspaceEmbed_delta {U : Set X} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U] (u : U) :
    subspaceEmbed m hm U (delta (m := fun x : U ↦ m x.1) (hm := fun x ↦ hm x.1) u) =
      delta (m := m) (hm := hm) u.1 := by
  classical
  ext x; rw [delta_apply]
  by_cases hx : x ∈ U
  · rw [subspaceEmbed_apply_mem _ hx, delta_apply]; split_ifs <;> simp_all [Subtype.ext_iff]
  · rw [subspaceEmbed_apply_not_mem _ hx, eq_comm, ite_eq_right_iff]
    exact fun h ↦ (hx (h ▸ u.2)).elim

/-- Compression `K_U = ι_U^* ∘ K ∘ ι_U` of a linear operator `K : ℓ₂(X, m) →ₗ[ℂ] ℓ₂(X, m)` to
a subset `U : Set X` (Definition `def:compression`). -/
noncomputable def compress (m : X → ℝ) (hm : ∀ x : X, 0 < m x) (U : Set X)
    [Fintype X] [Fintype U] (K : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm) :
    WeightedL2 (fun u : U ↦ m u.1) (fun u ↦ hm u.1) →ₗ[ℂ]
      WeightedL2 (fun u : U ↦ m u.1) (fun u ↦ hm u.1) :=
  LinearMap.adjoint (subspaceEmbed m hm U).toLinearMap ∘ₗ K ∘ₗ
    (subspaceEmbed m hm U).toLinearMap

theorem compress_def (m : X → ℝ) (hm : ∀ x : X, 0 < m x) (U : Set X)
    [Fintype X] [Fintype U] (K : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm) :
    compress m hm U K = LinearMap.adjoint (subspaceEmbed m hm U).toLinearMap ∘ₗ K ∘ₗ
      (subspaceEmbed m hm U).toLinearMap := by rw [compress]

@[simp] theorem compress_apply (m : X → ℝ) (hm : ∀ x : X, 0 < m x) (U : Set X)
    [Fintype X] [Fintype U] (K : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm)
    (φ : WeightedL2 (fun u : U ↦ m u.1) (fun u ↦ hm u.1)) (u : U) :
    compress m hm U K φ u = K (subspaceEmbed m hm U φ) u.1 := by rw [compress_def]; simp

@[simp] theorem compress_sub [Fintype X] (U : Set X) [Fintype U]
    (K₁ K₂ : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm) :
    compress m hm U (K₁ - K₂) = compress m hm U K₁ - compress m hm U K₂ := by ext φ u; simp

theorem adjoint_compress [Fintype X] (U : Set X) [Fintype U]
    (K : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm) :
    LinearMap.adjoint (compress m hm U K) = compress m hm U (LinearMap.adjoint K) := by
  rw [compress_def, LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
    LinearMap.comp_assoc, compress_def]

/-- In the canonical orthonormal basis `{δ_x}`, the matrix of `K_U` is the `U × U` principal
submatrix of the matrix of `K` (Definition `def:compression`). -/
theorem toMatrix_onb_compress [Fintype X] [DecidableEq X] (U : Set X)
    [Fintype U] [DecidableEq U] (K : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm) :
    LinearMap.toMatrix (onb (m := fun u : U ↦ m u.1) (hm := fun u ↦ hm u.1)).toBasis
        (onb (m := fun u : U ↦ m u.1) (hm := fun u ↦ hm u.1)).toBasis (compress m hm U K) =
      (LinearMap.toMatrix (onb (m := m) (hm := hm)).toBasis
        (onb (m := m) (hm := hm)).toBasis K).submatrix Subtype.val Subtype.val := by
  ext v w; rw [Matrix.submatrix_apply, toMatrix_onb_apply, toMatrix_onb_apply, compress_apply,
    subspaceEmbed_delta]

theorem charpoly_compress_eq_of_eq [Fintype X] (K : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm)
    {U₁ U₂ : Set X} [inst₁ : Fintype U₁] [inst₂ : Fintype U₂] (h : U₁ = U₂) :
    (compress m hm U₁ K).charpoly = (compress m hm U₂ K).charpoly := by
  subst h; cases Subsingleton.elim inst₁ inst₂; rfl

theorem spectrum_compress_eq_of_eq [Fintype X] (K : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm)
    {U₁ U₂ : Set X} [inst₁ : Fintype U₁] [inst₂ : Fintype U₂] (h : U₁ = U₂) :
    spectrum ℂ (compress m hm U₁ K) = spectrum ℂ (compress m hm U₂ K) := by
  subst h; cases Subsingleton.elim inst₁ inst₂; rfl

end WeightedL2

namespace WeightedDigraph

section InduceEquivAndCompression

variable {V A : Type*}

/-- Canonical unitary identification `(G.induce U).vertexSpace ≃ₗᵢ[ℂ] ℓ₂(U, m|_U)`. -/
noncomputable def induceVertexEquiv (G : WeightedDigraph V A) (U : Set V) [Fintype U] :
    (G.induce U).vertexSpace ≃ₗᵢ[ℂ]
      WeightedL2 (fun u : U ↦ G.mV u.1) (fun u ↦ G.mV_pos u.1) :=
  { toFun := fun φ ↦ ⟨φ.toFun⟩, invFun := fun φ ↦ ⟨φ.toFun⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    norm_map' := fun φ ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WeightedL2.norm_sq_eq_sum,
        WeightedL2.norm_sq_eq_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        change ‖φ u‖ ^ 2 * G.mV u.1 = ‖φ u‖ ^ 2 * (G.induce U).mV u; rw [induce_mV] }

@[simp] theorem induceVertexEquiv_apply (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    (φ : (G.induce U).vertexSpace) (u : U) :
    G.induceVertexEquiv U φ u = φ u := by rw [induceVertexEquiv]; rfl

@[simp] theorem induceVertexEquiv_symm_apply (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    (φ : WeightedL2 (fun u : U ↦ G.mV u.1) (fun u ↦ G.mV_pos u.1)) (u : U) :
    (G.induceVertexEquiv U).symm φ u = φ u := by rw [induceVertexEquiv]; rfl

private theorem adjoint_induceVertexEquiv (G : WeightedDigraph V A) (U : Set V) [Fintype U] :
    LinearMap.adjoint (G.induceVertexEquiv U).toLinearMap =
      (G.induceVertexEquiv U).symm.toLinearMap := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_; rw [LinearMap.adjoint_inner_right]
  change inner ℂ (G.induceVertexEquiv U x) y = inner ℂ x ((G.induceVertexEquiv U).symm y)
  rw [← (G.induceVertexEquiv U).inner_map_map x ((G.induceVertexEquiv U).symm y),
    LinearIsometryEquiv.apply_symm_apply]

variable [Fintype V] [Fintype A]

/-- Remark after Proposition `prop:compression_on_SF`: for *any* subset `U ⊆ V`, compressing
`A⁺` to `U` yields the in-adjacency operator of `G_U`. -/
theorem compress_adjInOp_eq_induce (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}] :
    WeightedL2.compress G.mV G.mV_pos U G.adjInOp =
      (G.induceVertexEquiv U).toLinearMap ∘ₗ (G.induce U).adjInOp ∘ₗ
        (G.induceVertexEquiv U).symm.toLinearMap := by
  classical
  ext φ v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    induceVertexEquiv_apply, WeightedL2.compress_apply, adjInOp_apply, induce_mV]
  congr 1
  rw [show ∑ a ∈ G.graph.inEdges v.1,
      WeightedL2.subspaceEmbed G.mV G.mV_pos U φ (G.graph.src a) * (G.mA a : ℂ) =
      ∑ a ∈ (G.graph.inEdges v.1).filter (G.graph.src · ∈ U),
        WeightedL2.subspaceEmbed G.mV G.mV_pos U φ (G.graph.src a) * (G.mA a : ℂ) from by
    rw [sum_filter]; exact sum_congr rfl fun a _ ↦ by
      by_cases ha : G.graph.src a ∈ U <;> simp [ha]]
  refine sum_bij (fun a ha ↦ ⟨a, (mem_filter.mp ha).2,
      ((G.graph.mem_inEdges v.1 a).mp (mem_filter.mp ha).1).symm ▸ v.2⟩)
    (fun a ha ↦ ((G.induce U).graph.mem_inEdges v _).mpr <| Subtype.ext <|
      (induce_tgt G U _).trans ((G.graph.mem_inEdges v.1 a).mp (mem_filter.mp ha).1))
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun a ha ↦ ⟨a.1, mem_filter.mpr ⟨(G.graph.mem_inEdges v.1 a.1).mpr
      ((induce_tgt G U a).symm.trans (congrArg Subtype.val
        (((G.induce U).graph.mem_inEdges v a).mp ha))), a.2.1⟩, Subtype.ext rfl⟩) fun a ha ↦ ?_
  rw [WeightedL2.subspaceEmbed_apply_mem _ (mem_filter.mp ha).2, induceVertexEquiv_symm_apply,
    induce_mA]
  congr 2; exact Subtype.ext (by rw [induce_src])

/-- Remark after Proposition `prop:compression_on_SF`: for *any* subset `U ⊆ V`, compressing
`A⁻` to `U` yields the out-adjacency operator of `G_U`. -/
theorem compress_adjOutOp_eq_induce (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}] :
    WeightedL2.compress G.mV G.mV_pos U G.adjOutOp =
      (G.induceVertexEquiv U).toLinearMap ∘ₗ (G.induce U).adjOutOp ∘ₗ
        (G.induceVertexEquiv U).symm.toLinearMap := by
  have hs : LinearMap.adjoint (G.induceVertexEquiv U).symm.toLinearMap =
      (G.induceVertexEquiv U).toLinearMap := by
    rw [← adjoint_induceVertexEquiv, LinearMap.adjoint_adjoint]
  have h := congrArg LinearMap.adjoint (G.compress_adjInOp_eq_induce U)
  rwa [WeightedL2.adjoint_compress, adjoint_adjInOp, LinearMap.adjoint_comp,
    LinearMap.adjoint_comp, adjoint_induceVertexEquiv, adjoint_adjInOp, hs,
    LinearMap.comp_assoc] at h

omit [Fintype V] in
private theorem sum_inEdges_induce_of_closed_in [DecidableEq V] {U : Set V} [DecidableEq U]
    (G : WeightedDigraph V A) [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}]
    (hU : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U) (v : U) (f : A → ℂ) :
    ∑ a ∈ (G.induce U).graph.inEdges v, f a.1 = ∑ a ∈ G.graph.inEdges v.1, f a :=
  sum_bij (fun a _ ↦ a.1)
    (fun a ha ↦ (G.graph.mem_inEdges v.1 a.1).mpr <| (induce_tgt G U a).symm.trans
      (congrArg Subtype.val (((G.induce U).graph.mem_inEdges v a).mp ha)))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ let ht := (G.graph.mem_inEdges v.1 a).mp ha; ⟨⟨a, hU a (ht ▸ v.2), ht ▸ v.2⟩,
      ((G.induce U).graph.mem_inEdges v _).mpr (Subtype.ext ((induce_tgt G U _).trans ht)),
      rfl⟩) fun _ _ ↦ rfl

omit [Fintype V] in
private theorem sum_outEdges_induce_of_closed_out [DecidableEq V] {U : Set V} [DecidableEq U]
    (G : WeightedDigraph V A) [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}]
    (hU : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U) (v : U) (f : A → ℂ) :
    ∑ a ∈ (G.induce U).graph.outEdges v, f a.1 = ∑ a ∈ G.graph.outEdges v.1, f a :=
  sum_bij (fun a _ ↦ a.1)
    (fun a ha ↦ (G.graph.mem_outEdges v.1 a.1).mpr <| (induce_src G U a).symm.trans
      (congrArg Subtype.val (((G.induce U).graph.mem_outEdges v a).mp ha)))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ let hs := (G.graph.mem_outEdges v.1 a).mp ha; ⟨⟨a, hs ▸ v.2, hU a (hs ▸ v.2)⟩,
      ((G.induce U).graph.mem_outEdges v _).mpr (Subtype.ext ((induce_src G U _).trans hs)),
      rfl⟩) fun _ _ ↦ rfl

theorem compress_degInOp_eq_induce_of_closed_in (G : WeightedDigraph V A) (U : Set V)
    [Fintype U] [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}]
    (hU : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U) :
    WeightedL2.compress G.mV G.mV_pos U G.degInOp =
      (G.induceVertexEquiv U).toLinearMap ∘ₗ (G.induce U).degInOp ∘ₗ
        (G.induceVertexEquiv U).symm.toLinearMap := by
  classical
  ext φ v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    induceVertexEquiv_apply, WeightedL2.compress_apply, degInOp_apply,
    WeightedL2.subspaceEmbed_apply_mem _ v.2, induceVertexEquiv_symm_apply, relIn_def,
    arcMeasure_def, induce_mV]
  push_cast; simp_rw [induce_mA, sum_inEdges_induce_of_closed_in G hU v (fun a ↦ (G.mA a : ℂ))]

theorem compress_degOutOp_eq_induce_of_closed_out (G : WeightedDigraph V A) (U : Set V)
    [Fintype U] [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}]
    (hU : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U) :
    WeightedL2.compress G.mV G.mV_pos U G.degOutOp =
      (G.induceVertexEquiv U).toLinearMap ∘ₗ (G.induce U).degOutOp ∘ₗ
        (G.induceVertexEquiv U).symm.toLinearMap := by
  classical
  ext φ v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    induceVertexEquiv_apply, WeightedL2.compress_apply, degOutOp_apply,
    WeightedL2.subspaceEmbed_apply_mem _ v.2, induceVertexEquiv_symm_apply, relOut_def,
    arcMeasure_def, induce_mV]
  push_cast; simp_rw [induce_mA, sum_outEdges_induce_of_closed_out G hU v (fun a ↦ (G.mA a : ℂ))]

/-- Proposition `prop:compression_on_SF` (in-Laplacian): if `U` has no incoming arcs from `Uᶜ`,
then compressing `L⁺` to `U` yields the in-Laplacian of `G_U`. -/
theorem compress_lapIn_eq_induce (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}]
    (hU : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U) :
    WeightedL2.compress G.mV G.mV_pos U G.lapIn =
      (G.induceVertexEquiv U).toLinearMap ∘ₗ (G.induce U).lapIn ∘ₗ
        (G.induceVertexEquiv U).symm.toLinearMap := by
  rw [lapIn_eq_degInOp_sub_adjInOp, WeightedL2.compress_sub,
    compress_degInOp_eq_induce_of_closed_in G U hU, compress_adjInOp_eq_induce,
    lapIn_eq_degInOp_sub_adjInOp, LinearMap.sub_comp, LinearMap.comp_sub]

/-- Proposition `prop:compression_on_SF` (out-Laplacian): if `U` has no outgoing arcs to `Uᶜ`,
then compressing `L⁻` to `U` yields the out-Laplacian of `G_U`. -/
theorem compress_lapOut_eq_induce (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}]
    (hU : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U) :
    WeightedL2.compress G.mV G.mV_pos U G.lapOut =
      (G.induceVertexEquiv U).toLinearMap ∘ₗ (G.induce U).lapOut ∘ₗ
        (G.induceVertexEquiv U).symm.toLinearMap := by
  rw [lapOut_eq_degOutOp_sub_adjOutOp, WeightedL2.compress_sub,
    compress_degOutOp_eq_induce_of_closed_out G U hU, compress_adjOutOp_eq_induce,
    lapOut_eq_degOutOp_sub_adjOutOp, LinearMap.sub_comp, LinearMap.comp_sub]

/-- Proposition `prop:compression_on_SF` specialized to a source SCC `F`. -/
theorem IsSourceSCC.compress_lapIn_eq_induce {G : WeightedDigraph V A} {F : Set V}
    (hF : G.IsSourceSCC F) [Fintype F]
    [Fintype {a : A // G.graph.src a ∈ F ∧ G.graph.tgt a ∈ F}] :
    WeightedL2.compress G.mV G.mV_pos F G.lapIn =
      (G.induceVertexEquiv F).toLinearMap ∘ₗ (G.induce F).lapIn ∘ₗ
        (G.induceVertexEquiv F).symm.toLinearMap :=
  WeightedDigraph.compress_lapIn_eq_induce G F (isSourceSCC_iff.mp hF).2

/-- Proposition `prop:compression_on_SF` specialized to a sink SCC `S`. -/
theorem IsSinkSCC.compress_lapOut_eq_induce {G : WeightedDigraph V A} {S : Set V}
    (hS : G.IsSinkSCC S) [Fintype S]
    [Fintype {a : A // G.graph.src a ∈ S ∧ G.graph.tgt a ∈ S}] :
    WeightedL2.compress G.mV G.mV_pos S G.lapOut =
      (G.induceVertexEquiv S).toLinearMap ∘ₗ (G.induce S).lapOut ∘ₗ
        (G.induceVertexEquiv S).symm.toLinearMap :=
  WeightedDigraph.compress_lapOut_eq_induce G S (isSinkSCC_iff.mp hS).2

end InduceEquivAndCompression

section ClosedInOutInvariance

variable {V A : Type*} [Fintype V] [Fintype A]

/-- If `U` is closed under incoming arcs, then `L⁺` leaves `ℓ₂(Uᶜ, m)` invariant, intertwining
`ι_{Uᶜ}` with `L⁺_{Uᶜ}`. -/
theorem lapIn_subspaceEmbed_compl_of_closed_in (G : WeightedDigraph V A) (U : Set V)
    [Fintype (Uᶜ : Set V)] (hU : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U) :
    G.lapIn ∘ₗ (WeightedL2.subspaceEmbed G.mV G.mV_pos Uᶜ).toLinearMap =
      (WeightedL2.subspaceEmbed G.mV G.mV_pos Uᶜ).toLinearMap ∘ₗ
        WeightedL2.compress G.mV G.mV_pos Uᶜ G.lapIn := by
  classical
  ext φ v
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
  by_cases hv : v ∈ U
  · have hv' : v ∉ (Uᶜ : Set V) := not_not.mpr hv
    rw [WeightedL2.subspaceEmbed_apply_not_mem _ hv', prop_lapIn_exp]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun a ha ↦ ?_)
    rw [WeightedL2.subspaceEmbed_apply_not_mem _ hv',
      WeightedL2.subspaceEmbed_apply_not_mem (U := Uᶜ) _
        (not_not.mpr (hU a (((G.graph.mem_inEdges v a).mp ha) ▸ hv))), sub_self, zero_mul]
  · rw [WeightedL2.subspaceEmbed_apply_mem _ hv, WeightedL2.compress_apply]

/-- Dual invariance: if `U` is closed under outgoing arcs, then `L⁻` leaves `ℓ₂(Uᶜ, m)`
invariant, intertwining `ι_{Uᶜ}` with `L⁻_{Uᶜ}`. -/
theorem lapOut_subspaceEmbed_compl_of_closed_out (G : WeightedDigraph V A) (U : Set V)
    [Fintype (Uᶜ : Set V)] (hU : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U) :
    G.lapOut ∘ₗ (WeightedL2.subspaceEmbed G.mV G.mV_pos Uᶜ).toLinearMap =
      (WeightedL2.subspaceEmbed G.mV G.mV_pos Uᶜ).toLinearMap ∘ₗ
        WeightedL2.compress G.mV G.mV_pos Uᶜ G.lapOut := by
  classical
  ext φ v
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
  by_cases hv : v ∈ U
  · have hv' : v ∉ (Uᶜ : Set V) := not_not.mpr hv
    rw [WeightedL2.subspaceEmbed_apply_not_mem _ hv', prop_lapOut_exp]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun a ha ↦ ?_)
    rw [WeightedL2.subspaceEmbed_apply_not_mem _ hv',
      WeightedL2.subspaceEmbed_apply_not_mem (U := Uᶜ) _
        (not_not.mpr (hU a (((G.graph.mem_outEdges v a).mp ha) ▸ hv))), sub_self, zero_mul]
  · rw [WeightedL2.subspaceEmbed_apply_mem _ hv, WeightedL2.compress_apply]

omit [Fintype V] [Fintype A] in
theorem closed_in_sourceUnion (G : WeightedDigraph V A) (a : A)
    (ha : G.graph.tgt a ∈ G.sourceUnion) : G.graph.src a ∈ G.sourceUnion := by
  obtain ⟨F, hF, hmem⟩ := mem_sourceUnion.mp ha
  exact mem_sourceUnion.mpr ⟨F, hF, (isSourceSCC_iff.mp hF).2 a hmem⟩

omit [Fintype V] [Fintype A] in
theorem closed_out_sinkUnion (G : WeightedDigraph V A) (a : A)
    (ha : G.graph.src a ∈ G.sinkUnion) : G.graph.tgt a ∈ G.sinkUnion := by
  obtain ⟨S, hS, hmem⟩ := mem_sinkUnion.mp ha
  exact mem_sinkUnion.mpr ⟨S, hS, (isSinkSCC_iff.mp hS).2 a hmem⟩

theorem lapIn_subspaceEmbed_compl_sourceUnion (G : WeightedDigraph V A)
    [Fintype (G.sourceUnionᶜ : Set V)] :
    G.lapIn ∘ₗ (WeightedL2.subspaceEmbed G.mV G.mV_pos G.sourceUnionᶜ).toLinearMap =
      (WeightedL2.subspaceEmbed G.mV G.mV_pos G.sourceUnionᶜ).toLinearMap ∘ₗ
        WeightedL2.compress G.mV G.mV_pos G.sourceUnionᶜ G.lapIn :=
  G.lapIn_subspaceEmbed_compl_of_closed_in G.sourceUnion G.closed_in_sourceUnion

theorem lapOut_subspaceEmbed_compl_sinkUnion (G : WeightedDigraph V A)
    [Fintype (G.sinkUnionᶜ : Set V)] :
    G.lapOut ∘ₗ (WeightedL2.subspaceEmbed G.mV G.mV_pos G.sinkUnionᶜ).toLinearMap =
      (WeightedL2.subspaceEmbed G.mV G.mV_pos G.sinkUnionᶜ).toLinearMap ∘ₗ
        WeightedL2.compress G.mV G.mV_pos G.sinkUnionᶜ G.lapOut :=
  G.lapOut_subspaceEmbed_compl_of_closed_out G.sinkUnion G.closed_out_sinkUnion

/-- Restriction identity for `WeightedL2.restrict` on closed-in subsets `U`. -/
theorem lapIn_restrict_of_closed_in (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}]
    (hU : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U) (φ : G.vertexSpace) (v : U) :
    (G.induce U).lapIn
        ((G.induceVertexEquiv U).symm (WeightedL2.restrict G.mV G.mV_pos U φ)) v =
      G.lapIn φ v.1 := by
  classical
  rw [prop_lapIn_exp, prop_lapIn_exp, induce_mV]; congr 1
  simp_rw [induceVertexEquiv_symm_apply, WeightedL2.restrict_apply, induce_src, induce_mA]
  exact sum_inEdges_induce_of_closed_in G hU v fun a ↦ (φ v.1 - φ (G.graph.src a)) * (G.mA a : ℂ)

/-- Dual restriction identity for `WeightedL2.restrict` on closed-out subsets `U`. -/
theorem lapOut_restrict_of_closed_out (G : WeightedDigraph V A) (U : Set V) [Fintype U]
    [Fintype {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}]
    (hU : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U) (φ : G.vertexSpace) (v : U) :
    (G.induce U).lapOut
        ((G.induceVertexEquiv U).symm (WeightedL2.restrict G.mV G.mV_pos U φ)) v =
      G.lapOut φ v.1 := by
  classical
  rw [prop_lapOut_exp, prop_lapOut_exp, induce_mV]; congr 1
  simp_rw [induceVertexEquiv_symm_apply, WeightedL2.restrict_apply, induce_tgt, induce_mA]
  exact sum_outEdges_induce_of_closed_out G hU v fun a ↦
    (φ v.1 - φ (G.graph.tgt a)) * (G.mA a : ℂ)

/-- Off-diagonal block vanishing for `lapInMatrix` on a closed-in subset `U`: `v ∈ U`, `w ∉ U`
implies `G.lapInMatrix v w = 0`. -/
theorem lapInMatrix_eq_zero_of_closed_in [DecidableEq V] (G : WeightedDigraph V A) (U : Set V)
    (hU : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U) {v w : V}
    (hv : v ∈ U) (hw : w ∉ U) : G.lapInMatrix v w = 0 := by
  have hempty : G.inArcs {w} {v} = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
    rw [mem_inArcs, Set.mem_singleton_iff, Set.mem_singleton_iff] at ha
    exact hw (ha.1 ▸ hU a (ha.2 ▸ hv))
  rw [lapInMatrix_apply]; split_ifs with h
  · exact (hw (h ▸ hv)).elim
  · simp [hempty, arcMeasure_def]

/-- Dual off-diagonal block vanishing for `lapOutMatrix` on a closed-out subset `U`: `v ∈ U`,
`w ∉ U` implies `G.lapOutMatrix v w = 0`. -/
theorem lapOutMatrix_eq_zero_of_closed_out [DecidableEq V] (G : WeightedDigraph V A) (U : Set V)
    (hU : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U) {v w : V}
    (hv : v ∈ U) (hw : w ∉ U) : G.lapOutMatrix v w = 0 := by
  rw [← lapInMatrix_reverse]; exact G.reverse.lapInMatrix_eq_zero_of_closed_in U
    (fun a ha ↦ reverse_src G a ▸ hU a (reverse_tgt G a ▸ ha)) hv hw

theorem IsSourceSCC.lapInMatrix_eq_zero [DecidableEq V] {G : WeightedDigraph V A} {F : Set V}
    (hF : G.IsSourceSCC F) {v w : V} (hv : v ∈ F) (hw : w ∉ F) : G.lapInMatrix v w = 0 :=
  G.lapInMatrix_eq_zero_of_closed_in F (isSourceSCC_iff.mp hF).2 hv hw

theorem IsSinkSCC.lapOutMatrix_eq_zero [DecidableEq V] {G : WeightedDigraph V A} {S : Set V}
    (hS : G.IsSinkSCC S) {v w : V} (hv : v ∈ S) (hw : w ∉ S) : G.lapOutMatrix v w = 0 :=
  G.lapOutMatrix_eq_zero_of_closed_out S (isSinkSCC_iff.mp hS).2 hv hw

end ClosedInOutInvariance

section BlockTriangularSpectrum

private theorem lapIn_reverse_induce_charpoly {V A : Type*} (G : WeightedDigraph V A) (S : Set V)
    [Fintype S] [Fintype {a : A // G.reverse.graph.src a ∈ S ∧ G.reverse.graph.tgt a ∈ S}]
    [Fintype {a : A // G.graph.src a ∈ S ∧ G.graph.tgt a ∈ S}] :
    (G.reverse.induce S).lapIn.charpoly = (G.induce S).lapOut.charpoly := by
  classical
  let eV : (G.induce S).vertexSpace ≃ₗ[ℂ] (G.reverse.induce S).vertexSpace :=
    { toFun := fun φ ↦ ⟨φ.toFun⟩, invFun := fun φ ↦ ⟨φ.toFun⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hconj : eV.conj (G.induce S).lapOut = (G.reverse.induce S).lapIn := by
    ext φ v; change (G.induce S).lapOut (eV.symm φ) v = (G.reverse.induce S).lapIn φ v
    rw [prop_lapOut_exp, prop_lapIn_exp, induce_mV, induce_mV, reverse_mV]; congr 1
    refine sum_bij (fun a _ ↦ ⟨a.1, (reverse_src G a.1).symm ▸ a.2.2,
        (reverse_tgt G a.1).symm ▸ a.2.1⟩)
      (fun a ha ↦ ((G.reverse.induce S).graph.mem_inEdges v _).mpr <| Subtype.ext <| by
        rw [induce_tgt, reverse_tgt, ← induce_src G S a]
        exact congrArg Subtype.val (((G.induce S).graph.mem_outEdges v a).mp ha))
      (fun _ _ _ _ h ↦ Subtype.ext <| congrArg
        (Subtype.val : {a : A // G.reverse.graph.src a ∈ S ∧ G.reverse.graph.tgt a ∈ S} → A) h)
      (fun b hb ↦ ⟨⟨b.1, (reverse_tgt G b.1) ▸ b.2.2, (reverse_src G b.1) ▸ b.2.1⟩,
        ((G.induce S).graph.mem_outEdges v _).mpr <| Subtype.ext <| by
          rw [induce_src, ← reverse_tgt G b.1, ← induce_tgt G.reverse S b]
          exact congrArg Subtype.val (((G.reverse.induce S).graph.mem_inEdges v b).mp hb),
        Subtype.ext rfl⟩) fun a _ ↦ ?_
    have hsrc : (eV.symm φ) ((G.induce S).graph.tgt a) = φ ((G.reverse.induce S).graph.src
        ⟨a.1, (reverse_src G a.1).symm ▸ a.2.2, (reverse_tgt G a.1).symm ▸ a.2.1⟩) :=
      congrArg φ (Subtype.ext (by rw [induce_tgt, induce_src, reverse_src]))
    dsimp [eV]; rw [induce_mA, induce_mA, reverse_mA]
    exact congrArg (· * (G.mA a.1 : ℂ)) (congrArg (φ v - ·) hsrc)
  rw [← hconj, LinearEquiv.charpoly_conj]

variable {V A : Type*} [Fintype V] [Fintype A]

private theorem charpoly_eq_one_of_isEmpty {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Subsingleton M] (f : Module.End ℂ M) : f.charpoly = 1 := by
  rw [← LinearMap.charpoly_toMatrix f (Module.Basis.empty (ι := Empty) (R := ℂ) (M := M))]
  exact Matrix.charpoly_isEmpty

private noncomputable def sourceEquiv (G : WeightedDigraph V A)
    [Fintype {F : Set V // G.IsSourceSCC F}] :
    {F : Set V // G.IsSourceSCC F} ≃ Fin (Fintype.card {F : Set V // G.IsSourceSCC F}) :=
  Fintype.equivFin _

private noncomputable def sourceBlockIndex (G : WeightedDigraph V A)
    [Fintype {F : Set V // G.IsSourceSCC F}] (v : V) :
    Fin (Fintype.card {F : Set V // G.IsSourceSCC F} + 1) := by
  classical exact if h : ∃ F : {F : Set V // G.IsSourceSCC F}, v ∈ F.1 then
    (G.sourceEquiv h.choose).succ else 0

omit [Fintype V] [Fintype A] in
private theorem sourceBlockIndex_eq_succ_iff (G : WeightedDigraph V A)
    [Fintype {F : Set V // G.IsSourceSCC F}] (v : V) (F : {F : Set V // G.IsSourceSCC F}) :
    G.sourceBlockIndex v = (G.sourceEquiv F).succ ↔ v ∈ F.1 := by
  classical
  rw [sourceBlockIndex]; split_ifs with h
  · rw [Fin.succ_inj, (G.sourceEquiv).apply_eq_iff_eq]
    refine ⟨fun heq ↦ heq ▸ h.choose_spec, fun hv ↦ by_contra fun hne ↦ Set.disjoint_left.mp
      (h.choose.2.disjoint_of_ne F.2 (fun heq ↦ hne (Subtype.ext heq))) h.choose_spec hv⟩
  · exact ⟨fun heq ↦ (Fin.succ_ne_zero _ heq.symm).elim, fun hv ↦ (h ⟨F, hv⟩).elim⟩

omit [Fintype V] [Fintype A] in
private theorem sourceBlockIndex_eq_zero_iff (G : WeightedDigraph V A)
    [Fintype {F : Set V // G.IsSourceSCC F}] (v : V) :
    G.sourceBlockIndex v = 0 ↔ v ∈ G.sourceUnionᶜ := by
  classical
  rw [sourceBlockIndex]; split_ifs with h
  · exact ⟨fun heq ↦ (Fin.succ_ne_zero _ heq).elim,
      fun hv ↦ (hv (mem_sourceUnion.mpr ⟨h.choose.1, h.choose.2, h.choose_spec⟩)).elim⟩
  · exact ⟨fun _ hv ↦ let ⟨F, hF, hvF⟩ := mem_sourceUnion.mp hv; h ⟨⟨F, hF⟩, hvF⟩, fun _ ↦ rfl⟩

/-- Unconditional characteristic-polynomial factorization of the in-Laplacian `L⁺` across all
source SCCs and their complement (Proposition `prop:spec_par`). -/
theorem charpoly_lapIn_eq_compress_mul_prod_sources (G : WeightedDigraph V A)
    [∀ U : Set V, DecidablePred (· ∈ U)] [Fintype {F : Set V // G.IsSourceSCC F}] :
    G.lapIn.charpoly =
      (WeightedL2.compress G.mV G.mV_pos G.sourceUnionᶜ G.lapIn).charpoly *
        ∏ F : {F : Set V // G.IsSourceSCC F}, (G.induce F.1).lapIn.charpoly := by
  classical
  have htri : G.lapInMatrix.BlockTriangular G.sourceBlockIndex := by
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ (G.sourceBlockIndex i) with hx | ⟨k, hx⟩
    · rw [hx] at hij; exact absurd hij (Fin.not_lt_zero _)
    · let F := (G.sourceEquiv).symm k
      have hFx : G.sourceBlockIndex i = (G.sourceEquiv F).succ := by simpa [F] using hx
      exact F.2.lapInMatrix_eq_zero ((G.sourceBlockIndex_eq_succ_iff i F).mp hFx) fun hjmem ↦ by
        rw [hFx, (G.sourceBlockIndex_eq_succ_iff j F).mpr hjmem] at hij; exact lt_irrefl _ hij
  rw [← LinearMap.charpoly_toMatrix G.lapIn WeightedL2.onb.toBasis, ← lapInMatrix_def,
    htri.charpoly]
  have hblock : ∀ k (U : Set V) [Fintype U] (_ : ∀ v, G.sourceBlockIndex v = k ↔ v ∈ U),
      (G.lapInMatrix.toSquareBlock G.sourceBlockIndex k).charpoly =
        (WeightedL2.compress G.mV G.mV_pos U G.lapIn).charpoly := fun k U _ hk ↦ by
    let e := Equiv.subtypeEquivRight hk
    have hr : (G.lapInMatrix.toSquareBlock G.sourceBlockIndex k).reindex e e =
        G.lapInMatrix.submatrix Subtype.val Subtype.val := by ext u w; rfl
    rw [← Matrix.charpoly_reindex e, hr, lapInMatrix_def, ← WeightedL2.toMatrix_onb_compress,
      LinearMap.charpoly_toMatrix]
  have hsucc : ∀ F : {F : Set V // G.IsSourceSCC F},
      (G.lapInMatrix.toSquareBlock G.sourceBlockIndex (G.sourceEquiv F).succ).charpoly =
        (G.induce F.1).lapIn.charpoly := fun F ↦ by
    rw [hblock _ F.1 (G.sourceBlockIndex_eq_succ_iff · F), F.2.compress_lapIn_eq_induce]
    exact LinearEquiv.charpoly_conj (G.induceVertexEquiv F.1).toLinearEquiv (G.induce F.1).lapIn
  have himg_eq : ∀ (inst : DecidableEq (Fin (Fintype.card {F : Set V // G.IsSourceSCC F} + 1))),
      @image _ _ inst G.sourceBlockIndex univ =
        (if ∃ v : V, G.sourceBlockIndex v = 0 then {0} else ∅) ∪
          univ.image fun F ↦ (G.sourceEquiv F).succ := fun inst ↦ by
    ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨k, rfl⟩
    · split_ifs with h <;> simp [h]
    · simp only [mem_union, mem_image, mem_univ, true_and, Fin.succ_inj]
      refine ⟨fun _ ↦ Or.inr ⟨(G.sourceEquiv).symm k, (G.sourceEquiv).apply_symm_apply k⟩, ?_⟩
      rintro (h0 | ⟨F, hF⟩)
      · split_ifs at h0 <;> simp at h0
      · obtain ⟨v, hv⟩ := F.2.nonempty
        exact ⟨v, by rw [(G.sourceBlockIndex_eq_succ_iff v F).mpr hv, hF]⟩
  have hinj : ∀ F₁ ∈ univ, ∀ F₂ ∈ univ, (G.sourceEquiv F₁).succ = (G.sourceEquiv F₂).succ →
      F₁ = F₂ := fun _ _ _ _ h ↦ (G.sourceEquiv).injective (Fin.succ_inj.mp h)
  rw [himg_eq _]
  by_cases h0 : ∃ v : V, G.sourceBlockIndex v = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, singleton_union, prod_insert (by simp),
      hblock 0 G.sourceUnionᶜ G.sourceBlockIndex_eq_zero_iff, prod_image hinj]
    congr 1; exact prod_congr rfl fun F _ ↦ hsucc F
  · have hsub : Subsingleton
        (WeightedL2 (fun u : (G.sourceUnionᶜ : Set V) ↦ G.mV u.1) (fun u ↦ G.mV_pos u.1)) :=
      ⟨fun φ ψ ↦ by ext ⟨v, hv⟩; exact absurd ⟨v, (G.sourceBlockIndex_eq_zero_iff v).mpr hv⟩ h0⟩
    rw [@charpoly_eq_one_of_isEmpty _ _ _ hsub _, one_mul,
      ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, empty_union, prod_image hinj]
    exact prod_congr rfl fun F _ ↦ hsucc F

/-- Unconditional characteristic-polynomial factorization of the out-Laplacian `L⁻` across all
sink SCCs and their complement (Proposition `prop:spec_par`). -/
theorem charpoly_lapOut_eq_compress_mul_prod_sinks (G : WeightedDigraph V A)
    [∀ U : Set V, DecidablePred (· ∈ U)] [Fintype {S : Set V // G.IsSinkSCC S}] :
    G.lapOut.charpoly =
      (WeightedL2.compress G.mV G.mV_pos G.sinkUnionᶜ G.lapOut).charpoly *
        ∏ S : {S : Set V // G.IsSinkSCC S}, (G.induce S.1).lapOut.charpoly := by
  classical
  have hrev := G.reverse.charpoly_lapIn_eq_compress_mul_prod_sources
  have hconj : G.reverse.lapIn.charpoly = G.lapOut.charpoly := by
    rw [← G.lapIn_reverse_conj]
    exact (LinearEquiv.charpoly_conj G.reverseVertexEquiv.symm.toLinearEquiv G.reverse.lapIn).symm
  have hcompl : (WeightedL2.compress G.reverse.mV G.reverse.mV_pos G.reverse.sourceUnionᶜ
      G.reverse.lapIn).charpoly =
      (WeightedL2.compress G.mV G.mV_pos G.sinkUnionᶜ G.lapOut).charpoly := by
    let e : WeightedL2 (fun u : (G.sinkUnionᶜ : Set V) ↦ G.mV u.1) (fun u ↦ G.mV_pos u.1) ≃ₗ[ℂ]
        WeightedL2 (fun u : (G.sinkUnionᶜ : Set V) ↦ G.reverse.mV u.1)
          (fun u ↦ G.reverse.mV_pos u.1) :=
      { toFun := fun φ ↦ ⟨φ.toFun⟩, invFun := fun φ ↦ ⟨φ.toFun⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcomp : e.conj (WeightedL2.compress G.mV G.mV_pos G.sinkUnionᶜ G.lapOut) =
        WeightedL2.compress G.reverse.mV G.reverse.mV_pos G.sinkUnionᶜ G.reverse.lapIn := by
      ext φ u; change WeightedL2.compress G.mV G.mV_pos G.sinkUnionᶜ G.lapOut (e.symm φ) u = _
      rw [WeightedL2.compress_apply, WeightedL2.compress_apply]
      have hsub : G.reverseVertexEquiv
          (WeightedL2.subspaceEmbed G.mV G.mV_pos G.sinkUnionᶜ (e.symm φ)) =
          WeightedL2.subspaceEmbed G.reverse.mV G.reverse.mV_pos G.sinkUnionᶜ φ := by
        ext v; by_cases hv : v ∈ (G.sinkUnionᶜ : Set V) <;> simp [hv]; rfl
      rw [← hsub]; simpa using (congrArg (fun f : G.vertexSpace →ₗ[ℂ] G.reverse.vertexSpace ↦
        f (WeightedL2.subspaceEmbed G.mV G.mV_pos G.sinkUnionᶜ (e.symm φ)) u.1)
        G.lapIn_reverse_comp).symm
    rw [WeightedL2.charpoly_compress_eq_of_eq G.reverse.lapIn
      (congrArg compl G.sourceUnion_reverse), ← hcomp, LinearEquiv.charpoly_conj]
  have hprod :
      ∏ S : {S : Set V // G.reverse.IsSourceSCC S}, (G.reverse.induce S.1).lapIn.charpoly =
        ∏ S : {S : Set V // G.IsSinkSCC S}, (G.induce S.1).lapOut.charpoly :=
    (prod_equiv (Equiv.subtypeEquivRight fun _ ↦ isSourceSCC_reverse_iff.symm)
      (by simp) fun S _ ↦ (lapIn_reverse_induce_charpoly G S.1).symm).symm
  rw [hconj, hcompl, hprod] at hrev; exact hrev

/-- Unconditional spectral decomposition of `L⁺` across all source SCCs and `G.sourceUnionᶜ`. -/
theorem spectrum_lapIn_eq_iUnion_sources_union_compl (G : WeightedDigraph V A)
    [∀ U : Set V, DecidablePred (· ∈ U)] :
    spectrum ℂ G.lapIn =
      (⋃ F : {F : Set V // G.IsSourceSCC F}, spectrum ℂ (G.induce F.1).lapIn) ∪
        spectrum ℂ (WeightedL2.compress G.mV G.mV_pos G.sourceUnionᶜ G.lapIn) := by
  classical
  ext μ
  simp only [Module.End.mem_spectrum_iff_isRoot_charpoly, Set.mem_union, Set.mem_iUnion,
    G.charpoly_lapIn_eq_compress_mul_prod_sources, Polynomial.IsRoot, Polynomial.eval_mul,
    Polynomial.eval_prod, mul_eq_zero, prod_eq_zero_iff, mem_univ, true_and, or_comm]

/-- Unconditional spectral decomposition of `L⁻` across all sink SCCs and `G.sinkUnionᶜ`. -/
theorem spectrum_lapOut_eq_iUnion_sinks_union_compl (G : WeightedDigraph V A)
    [∀ U : Set V, DecidablePred (· ∈ U)] :
    spectrum ℂ G.lapOut =
      (⋃ S : {S : Set V // G.IsSinkSCC S}, spectrum ℂ (G.induce S.1).lapOut) ∪
        spectrum ℂ (WeightedL2.compress G.mV G.mV_pos G.sinkUnionᶜ G.lapOut) := by
  classical
  ext μ
  simp only [Module.End.mem_spectrum_iff_isRoot_charpoly, Set.mem_union, Set.mem_iUnion,
    G.charpoly_lapOut_eq_compress_mul_prod_sinks, Polynomial.IsRoot, Polynomial.eval_mul,
    Polynomial.eval_prod, mul_eq_zero, prod_eq_zero_iff, mem_univ, true_and, or_comm]

/-- Proposition `prop:spec_par` (i): if no source coincides with a sink, the spectrum of `L⁺`
is the union of the spectra of `(G_F).lapIn` over all sources and `compress (T ∪ S) L⁺`. -/
theorem prop_spec_par_lapIn (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S)
    [∀ U : Set V, DecidablePred (· ∈ U)] :
    spectrum ℂ G.lapIn =
      (⋃ F : {F : Set V // G.IsSourceSCC F}, spectrum ℂ (G.induce F.1).lapIn) ∪
        spectrum ℂ (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sinkUnion) G.lapIn) := by
  rw [G.spectrum_lapIn_eq_iUnion_sources_union_compl]; congr 1
  exact WeightedL2.spectrum_compress_eq_of_eq G.lapIn (G.compl_sourceUnion_eq_of_disjoint hdisj)

/-- Proposition `prop:spec_par` (ii): if no source coincides with a sink, the spectrum of `L⁻`
is the union of the spectra of `(G_S).lapOut` over all sinks and `compress (T ∪ F) L⁻`. -/
theorem prop_spec_par_lapOut (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S)
    [∀ U : Set V, DecidablePred (· ∈ U)] :
    spectrum ℂ G.lapOut =
      (⋃ S : {S : Set V // G.IsSinkSCC S}, spectrum ℂ (G.induce S.1).lapOut) ∪
        spectrum ℂ (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sourceUnion) G.lapOut) := by
  rw [G.spectrum_lapOut_eq_iUnion_sinks_union_compl]; congr 1
  exact WeightedL2.spectrum_compress_eq_of_eq G.lapOut (G.compl_sinkUnion_eq_of_disjoint hdisj)

/-- Characteristic-polynomial factorization of `L⁺` across all source SCCs and `T ∪ S` when no
source coincides with a sink (Proposition `prop:spec_par`). -/
theorem charpoly_lapIn_eq_compress_stream_union_sinkUnion_mul_prod_sources
    (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S)
    [∀ U : Set V, DecidablePred (· ∈ U)] [Fintype {F : Set V // G.IsSourceSCC F}] :
    G.lapIn.charpoly =
      (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sinkUnion) G.lapIn).charpoly *
        ∏ F : {F : Set V // G.IsSourceSCC F}, (G.induce F.1).lapIn.charpoly := by
  rw [G.charpoly_lapIn_eq_compress_mul_prod_sources,
    WeightedL2.charpoly_compress_eq_of_eq G.lapIn (G.compl_sourceUnion_eq_of_disjoint hdisj)]

/-- Characteristic-polynomial factorization of `L⁻` across all sink SCCs and `T ∪ F` when no
source coincides with a sink (Proposition `prop:spec_par`). -/
theorem charpoly_lapOut_eq_compress_stream_union_sourceUnion_mul_prod_sinks
    (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S)
    [∀ U : Set V, DecidablePred (· ∈ U)] [Fintype {S : Set V // G.IsSinkSCC S}] :
    G.lapOut.charpoly =
      (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sourceUnion) G.lapOut).charpoly *
        ∏ S : {S : Set V // G.IsSinkSCC S}, (G.induce S.1).lapOut.charpoly := by
  rw [G.charpoly_lapOut_eq_compress_mul_prod_sinks,
    WeightedL2.charpoly_compress_eq_of_eq G.lapOut (G.compl_sinkUnion_eq_of_disjoint hdisj)]

/-- Unconditional eigenvalue-multiset decomposition (with algebraic multiplicities) of `L⁺` across
all source SCCs and `G.sourceUnionᶜ`. -/
theorem roots_charpoly_lapIn_eq_compress_add_sum_sources (G : WeightedDigraph V A)
    [∀ U : Set V, DecidablePred (· ∈ U)] [Fintype {F : Set V // G.IsSourceSCC F}] :
    G.lapIn.charpoly.roots =
      (WeightedL2.compress G.mV G.mV_pos G.sourceUnionᶜ G.lapIn).charpoly.roots +
        ∑ F : {F : Set V // G.IsSourceSCC F}, (G.induce F.1).lapIn.charpoly.roots := by
  have hprod_ne : (∏ F : {F : Set V // G.IsSourceSCC F}, (G.induce F.1).lapIn.charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun F _ ↦ (LinearMap.charpoly_monic _).ne_zero
  have hmul_ne : (WeightedL2.compress G.mV G.mV_pos G.sourceUnionᶜ G.lapIn).charpoly *
      ∏ F : {F : Set V // G.IsSourceSCC F}, (G.induce F.1).lapIn.charpoly ≠ 0 :=
    mul_ne_zero (LinearMap.charpoly_monic _).ne_zero hprod_ne
  rw [G.charpoly_lapIn_eq_compress_mul_prod_sources, Polynomial.roots_mul hmul_ne,
    Polynomial.roots_prod _ _ hprod_ne]
  rfl

/-- Unconditional eigenvalue-multiset decomposition (with algebraic multiplicities) of `L⁻` across
all sink SCCs and `G.sinkUnionᶜ`. -/
theorem roots_charpoly_lapOut_eq_compress_add_sum_sinks (G : WeightedDigraph V A)
    [∀ U : Set V, DecidablePred (· ∈ U)] [Fintype {S : Set V // G.IsSinkSCC S}] :
    G.lapOut.charpoly.roots =
      (WeightedL2.compress G.mV G.mV_pos G.sinkUnionᶜ G.lapOut).charpoly.roots +
        ∑ S : {S : Set V // G.IsSinkSCC S}, (G.induce S.1).lapOut.charpoly.roots := by
  have hprod_ne : (∏ S : {S : Set V // G.IsSinkSCC S}, (G.induce S.1).lapOut.charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun S _ ↦ (LinearMap.charpoly_monic _).ne_zero
  have hmul_ne : (WeightedL2.compress G.mV G.mV_pos G.sinkUnionᶜ G.lapOut).charpoly *
      ∏ S : {S : Set V // G.IsSinkSCC S}, (G.induce S.1).lapOut.charpoly ≠ 0 :=
    mul_ne_zero (LinearMap.charpoly_monic _).ne_zero hprod_ne
  rw [G.charpoly_lapOut_eq_compress_mul_prod_sinks, Polynomial.roots_mul hmul_ne,
    Polynomial.roots_prod _ _ hprod_ne]
  rfl

/-- Proposition `prop:spec_par` (i) with algebraic multiplicities: if no source coincides with a
sink, the eigenvalue multiset of `L⁺` is the sum of the eigenvalue multisets of `(G_F).lapIn`
over all sources and `compress (T ∪ S) L⁺`. -/
theorem prop_spec_par_roots_lapIn (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S)
    [∀ U : Set V, DecidablePred (· ∈ U)] [Fintype {F : Set V // G.IsSourceSCC F}] :
    G.lapIn.charpoly.roots =
      (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sinkUnion) G.lapIn).charpoly.roots +
        ∑ F : {F : Set V // G.IsSourceSCC F}, (G.induce F.1).lapIn.charpoly.roots := by
  rw [G.roots_charpoly_lapIn_eq_compress_add_sum_sources,
    WeightedL2.charpoly_compress_eq_of_eq G.lapIn (G.compl_sourceUnion_eq_of_disjoint hdisj)]

/-- Proposition `prop:spec_par` (ii) with algebraic multiplicities: if no source coincides with a
sink, the eigenvalue multiset of `L⁻` is the sum of the eigenvalue multisets of `(G_S).lapOut`
over all sinks and `compress (T ∪ F) L⁻`. -/
theorem prop_spec_par_roots_lapOut (G : WeightedDigraph V A)
    (hdisj : ∀ F S : Set V, G.IsSourceSCC F → G.IsSinkSCC S → F ≠ S)
    [∀ U : Set V, DecidablePred (· ∈ U)] [Fintype {S : Set V // G.IsSinkSCC S}] :
    G.lapOut.charpoly.roots =
      (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sourceUnion) G.lapOut).charpoly.roots +
        ∑ S : {S : Set V // G.IsSinkSCC S}, (G.induce S.1).lapOut.charpoly.roots := by
  rw [G.roots_charpoly_lapOut_eq_compress_add_sum_sinks,
    WeightedL2.charpoly_compress_eq_of_eq G.lapOut (G.compl_sinkUnion_eq_of_disjoint hdisj)]

end BlockTriangularSpectrum

end WeightedDigraph

end Papers.arxiv_2305_16773
