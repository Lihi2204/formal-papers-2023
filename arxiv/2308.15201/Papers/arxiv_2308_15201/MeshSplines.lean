module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15201.RsdAlgorithm
public import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Global $C^1$ RSD Splines over Conformal Planar Triangulations

Formalization of Definition 3.17 (the local RSD operator $\mathfrak{F}^{\bm{\Pi}}$ and the global
$C^1(\mathbf{D})$ spline assembly over a conformal planar triangulation) from Section 3 of
L. L. Stachó (`arXiv:2308.15201`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Local mesh germs and edge directions: `meshGerm`, `meshEdgeDirs`, `meshEdgeDirs_eq_of_S3`,
  `isNotParallel_sub_sym2_iff`, `forall_isNotParallel_sym2_iff`,
  `forall_isNotParallel_triEdges_of_exists`, `isTransversalEdgeDirs_meshEdgeDirs`,
  `isTransversalEdgeDirs_meshEdgeDirs_iff`.
- Local RSD pieces and shared-edge/vertex compatibility: `rsdMeshPiece`, `rsdMeshPiece_isC1On`,
  `rsdMeshPiece_vertex`, `c1FDeriv_rsdMeshPiece_vertex`, `rsdMeshPiece_eq_on_shared_vertex`,
  `c1FDeriv_rsdMeshPiece_eq_on_shared_vertex`, `rsdMeshPiece_eq_on_shared_edge`,
  `c1FDeriv_rsdMeshPiece_eq_on_shared_edge`, `rsdMeshPiece_eq_on_inter`,
  `c1FDeriv_rsdMeshPiece_eq_on_inter`.
- Global $C^1$ RSD mesh spline: `rsdMeshSpline`, `rsdMeshSpline_eq_piece`,
  `rsdMeshSpline_isC1On`, `rsdMeshSpline_isC1On_of_isRsdRule`, `c1FDeriv_rsdMeshSpline_eq_piece`,
  `rsdMeshSpline_vertex_eq`, `c1FDeriv_rsdMeshSpline_vertex_eq`,
  `rsdMeshSpline_eq_basicTriInterp_on_edge`, `rsdMeshSpline_edgePoint`,
  `rsdMeshSpline_const_on_edge`, `rsdMeshSpline_add`, `rsdMeshSpline_smul`, `rsdMeshSpline_zero`,
  `rsdMeshSpline_congr`.
- Non-vacuity benchmark witness on `SimplexSpline.stdSquareTriangulation`:
  `stdSquareTransversalDir`, `forall_isNotParallel_stdSquareTriangulation`,
  `rsdMeshSpline_stdSquare_isC1On`, `rsdMeshSpline_stdSquare_vertices`, `benchmarkQuadVal`,
  `benchmarkQuadGrad`, `rsdMeshSpline_benchmark_diag_midpoint`.

## Source correspondence & errata

- `main.tex` (Section 3, Definition 3.17, lines `1286–1345`).
- Source discrepancies: None for Definition 3.17.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. Mesh Vertex Germs and Edge Directions -/

section MeshGermsAndDirs

/-- Local first-order Hermite germ on triangle `T m` extracted from vertex values `val` and
vertex gradient functionals `grad`. -/
noncomputable def meshGerm {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (m : ι) : FirstOrderGerm where
  tri := T m
  val k := val ((T m).points k)
  grad k := grad ((T m).points k)

/-- Definitional unfolding of `meshGerm`. -/
theorem meshGerm_def {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (m : ι) :
    meshGerm T val grad m =
      ⟨T m, fun k ↦ val ((T m).points k), fun k ↦ grad ((T m).points k)⟩ := rfl

/-- Underlying triangle of `meshGerm T val grad m`. -/
@[simp, grind =]
theorem meshGerm_tri {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (m : ι) : (meshGerm T val grad m).tri = T m := rfl

/-- Vertex value evaluation of `meshGerm T val grad m`. -/
@[simp, grind =]
theorem meshGerm_val {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (m : ι) (k : Fin 3) : (meshGerm T val grad m).val k = val ((T m).points k) := rfl

/-- Vertex gradient evaluation of `meshGerm T val grad m`. -/
@[simp, grind =]
theorem meshGerm_grad {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (m : ι) (k : Fin 3) : (meshGerm T val grad m).grad k = grad ((T m).points k) := rfl

/-- Agreement with `FirstOrderGerm.ofC1On` when data comes from `c1FDeriv`. -/
theorem meshGerm_ofC1On {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ι) :
    meshGerm T f (c1FDeriv Ω f) m = FirstOrderGerm.ofC1On (T m) Ω f := rfl

/-- Agreement with `FirstOrderGerm.ofFunction` when data comes from `fderiv`. -/
theorem meshGerm_ofFunction {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ι) :
    meshGerm T f (fderiv ℝ f) m = FirstOrderGerm.ofFunction (T m) f := rfl

/-- `meshGerm` depends only on the values of `val` and `grad` on `SimplexSpline.triVertexSet (T m)`.
-/
theorem meshGerm_congr {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {val₁ val₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad₁ grad₂ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    {m : ι} (hv : EqOn val₁ val₂ (SimplexSpline.triVertexSet (T m)))
    (hg : EqOn grad₁ grad₂ (SimplexSpline.triVertexSet (T m))) :
    meshGerm T val₁ grad₁ m = meshGerm T val₂ grad₂ m :=
  FirstOrderGerm.ext rfl
    (funext fun k ↦ hv (SimplexSpline.point_mem_triVertexSet (T m) k))
    (funext fun k ↦ hg (SimplexSpline.point_mem_triVertexSet (T m) k))

/-- Local edge directions on triangle `T m`, assigning to vertex index `k` the vector
`u s((T m).points (k + 1), (T m).points (k + 2))` associated with the edge opposite vertex `k`. -/
noncomputable def meshEdgeDirs {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  u s((T m).points (k + 1), (T m).points (k + 2))

/-- Definitional unfolding of `meshEdgeDirs`. -/
theorem meshEdgeDirs_def {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) (m : ι) :
    meshEdgeDirs T u m = fun k ↦ u s((T m).points (k + 1), (T m).points (k + 2)) := rfl

/-- Pointwise evaluation of `meshEdgeDirs T u m`. -/
@[simp, grind =]
theorem meshEdgeDirs_apply {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) (m : ι) (k : Fin 3) :
    meshEdgeDirs T u m k = u s((T m).points (k + 1), (T m).points (k + 2)) := rfl

/-- For any `(i, j, k) ∈ S3`, `meshEdgeDirs T u m k` equals `u s((T m).points i, (T m).points j)`.
-/
theorem meshEdgeDirs_eq_of_S3 {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) {i j k : Fin 3} (hijk : (i, j, k) ∈ S3) :
    meshEdgeDirs T u m k = u s((T m).points i, (T m).points j) := by
  rw [meshEdgeDirs_apply]
  rw [mem_S3_iff] at hijk
  rcases hijk with ⟨hij, hjk, hik⟩
  have hcase : (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [Sym2.eq_swap]

/-- `meshEdgeDirs` depends only on `u` restricted to `SimplexSpline.triEdgeSet (T m)`. -/
theorem meshEdgeDirs_congr {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u₁ u₂ : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)} {m : ι}
    (hu : EqOn u₁ u₂ (SimplexSpline.triEdgeSet (T m))) :
    meshEdgeDirs T u₁ m = meshEdgeDirs T u₂ m := by
  funext k
  have hmem : s((T m).points (k + 1), (T m).points (k + 2)) ∈ SimplexSpline.triEdgeSet (T m) :=
    SimplexSpline.edge_mem_triEdgeSet_of_ne (T m) (by fin_cases k <;> decide)
  rw [meshEdgeDirs_apply, meshEdgeDirs_apply, hu hmem]

/-- Symmetry of non-parallelism across unordered `Sym2` edge representations. -/
theorem isNotParallel_sub_sym2_iff (w : EuclideanSpace ℝ (Fin 2))
    {a b p q : EuclideanSpace ℝ (Fin 2)} (h : s(a, b) = s(p, q)) :
    IsNotParallel w (a - b) ↔ IsNotParallel w (p - q) := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [← neg_sub a b, isNotParallel_neg_right]

/-- Checking edge transversality for an unordered edge `e = s(a, b)` reduces to a single endpoint
ordering. -/
theorem forall_isNotParallel_sym2_iff
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    (∀ a b : EuclideanSpace ℝ (Fin 2), e = s(a, b) → IsNotParallel (u e) (a - b)) ↔
      (∃ a b : EuclideanSpace ℝ (Fin 2), e = s(a, b) ∧ IsNotParallel (u e) (a - b)) := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e
    exact ⟨a, b, rfl, h a b rfl⟩
  · rintro ⟨p, q, rfl, hpq⟩ a b heq
    exact (isNotParallel_sub_sym2_iff (u s(p, q)) heq.symm).mpr hpq

/-- Equivalence between edge-indexed and endpoint-indexed transversality on `SimplexSpline.triEdges
T`. -/
theorem forall_isNotParallel_triEdges_iff {ι : Type*} [Fintype ι]
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) :
    (∀ e ∈ SimplexSpline.triEdges T, ∀ a b : EuclideanSpace ℝ (Fin 2),
      e = s(a, b) → IsNotParallel (u e) (a - b)) ↔
    (∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b)) :=
  ⟨fun h a b hab ↦ h s(a, b) hab a b rfl, fun h _ he a b heq ↦ heq ▸ h a b (heq ▸ he)⟩

/-- Verifying a single orientation per unordered edge in `SimplexSpline.triEdges T` suffices for
full edge transversality. -/
theorem forall_isNotParallel_triEdges_of_exists {ι : Type*} [Fintype ι]
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (h : ∀ e ∈ SimplexSpline.triEdges T, ∃ a b : EuclideanSpace ℝ (Fin 2),
      e = s(a, b) ∧ IsNotParallel (u e) (a - b)) :
    ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b) :=
  (forall_isNotParallel_triEdges_iff T u).mp fun e he ↦
    (forall_isNotParallel_sym2_iff u e).mpr (h e he)

/-- Edge transversality on each triangle edge set yields `IsTransversalEdgeDirs` on every triangle
without requiring `[Fintype ι]`. -/
theorem isTransversalEdgeDirs_meshEdgeDirs_of_triEdgeSet {ι : Type*}
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ m : ι, ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdgeSet (T m) → IsNotParallel (u s(a, b)) (a - b))
    (m : ι) :
    IsTransversalEdgeDirs (T m) (meshEdgeDirs T u m) := fun k ↦ by
  rw [meshEdgeDirs_apply]
  exact hu m _ _ (SimplexSpline.edge_mem_triEdgeSet_of_ne (T m) (by fin_cases k <;> decide))

/-- Edge transversality on `SimplexSpline.triEdges T` yields `IsTransversalEdgeDirs` on every
triangle. -/
theorem isTransversalEdgeDirs_meshEdgeDirs {ι : Type*} [Fintype ι]
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b))
    (m : ι) :
    IsTransversalEdgeDirs (T m) (meshEdgeDirs T u m) :=
  isTransversalEdgeDirs_meshEdgeDirs_of_triEdgeSet T u
    (fun m a b hab ↦ hu a b ((SimplexSpline.mem_triEdges_iff T).mpr ⟨m, hab⟩)) m

/-- Equivalence between triangle-wise `IsTransversalEdgeDirs` and mesh edge transversality on
`SimplexSpline.triEdges T`. -/
theorem isTransversalEdgeDirs_meshEdgeDirs_iff {ι : Type*} [Fintype ι]
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) :
    (∀ m : ι, IsTransversalEdgeDirs (T m) (meshEdgeDirs T u m)) ↔
      ∀ a b : EuclideanSpace ℝ (Fin 2),
        s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b) := by
  refine ⟨fun h a b hab ↦ ?_, isTransversalEdgeDirs_meshEdgeDirs T u⟩
  obtain ⟨m, hm⟩ := (SimplexSpline.mem_triEdges_iff T).mp hab
  obtain ⟨i, hi⟩ := (SimplexSpline.mem_triEdgeSet_iff_exists (T m)).mp hm
  let k : Fin 3 := i + 2
  have hk1 : k + 1 = i := by fin_cases i <;> rfl
  have hk2 : k + 2 = i + 1 := by fin_cases i <;> rfl
  have heq : s((T m).points (k + 1), (T m).points (k + 2)) = s(a, b) := by
    rw [hk1, hk2, hi]
  have hnp := h m k
  rw [meshEdgeDirs_apply, heq] at hnp
  exact (isNotParallel_sub_sym2_iff (u s(a, b)) heq).mp hnp

end MeshGermsAndDirs

/-! ### 2. Local RSD Mesh Pieces and Shared-Edge/Vertex Compatibility -/

section LocalPiecesAndGluing

private lemma exists_S3_of_mem_triEdgeSet
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)} (h : s(a, b) ∈ SimplexSpline.triEdgeSet T) :
    ∃ i j k : Fin 3, (i, j, k) ∈ S3 ∧ T.points i = a ∧ T.points j = b := by
  obtain ⟨m, hm⟩ := (SimplexSpline.mem_triEdgeSet_iff_exists T).mp h
  rw [Sym2.eq_iff] at hm
  rcases hm with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ⟨m, m + 1, m + 2, by fin_cases m <;> decide, ha, hb⟩
  · exact ⟨m + 1, m, m + 2, by fin_cases m <;> decide, ha, hb⟩

/-- Local RSD interpolant piece on triangle `T m` generated by vertex data `(val, grad)` and
mesh edge directions `u`. -/
noncomputable def rsdMeshPiece {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  rsdInterp ψ₀ ψ₁ χ₀ χ₁ (meshGerm T val grad m) (meshEdgeDirs T u m)

/-- Definitional unfolding of `rsdMeshPiece`. -/
theorem rsdMeshPiece_def {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ (meshGerm T val grad m) (meshEdgeDirs T u m) := rfl

/-- Pointwise evaluation of `rsdMeshPiece`. -/
theorem rsdMeshPiece_apply {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m x =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ (meshGerm T val grad m) (meshEdgeDirs T u m) x := rfl

/-- Regularity of each local piece `rsdMeshPiece`: it belongs to $C^1(\Delta(T_m))$. -/
theorem rsdMeshPiece_isC1On {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) :
    IsC1On (T m).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m) :=
  rsdInterp_isC1On hrule.isAdmissibleShapePair.isC1OnReal_left
    hrule.isAdmissibleShapePair.isC1OnReal_right hrule.unitSimplex3_subset
    hrule.unitSimplex3Interior_subset_interior hrule.isC1On_left hrule.isC1On_right
    (meshGerm T val grad m) (meshEdgeDirs T u m)

/-- Vertex value interpolation on triangle `T m` at indexed vertex `(T m).points k`. -/
theorem rsdMeshPiece_point {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) (k : Fin 3) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m ((T m).points k) = val ((T m).points k) :=
  rsdInterp_vertex hrule (meshGerm T val grad m) (meshEdgeDirs T u m) k

/-- Vertex gradient interpolation on triangle `T m` at indexed vertex `(T m).points k`. -/
theorem c1FDeriv_rsdMeshPiece_point {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) (k : Fin 3) :
    c1FDeriv (T m).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m)
      ((T m).points k) = grad ((T m).points k) :=
  c1FDeriv_rsdInterp_vertex hrule (meshGerm T val grad m) (meshEdgeDirs T u m) k

/-- Vertex value interpolation on triangle `T m` at any `v ∈ SimplexSpline.triVertexSet (T m)`. -/
theorem rsdMeshPiece_vertex {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ SimplexSpline.triVertexSet (T m)) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m v = val v := by
  obtain ⟨k, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (T m)).mp hv
  exact rsdMeshPiece_point hrule T val grad u m k

/-- Vertex gradient interpolation on triangle `T m` at any `v ∈ SimplexSpline.triVertexSet (T m)`.
-/
theorem c1FDeriv_rsdMeshPiece_vertex {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ SimplexSpline.triVertexSet (T m)) :
    c1FDeriv (T m).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m) v = grad v := by
  obtain ⟨k, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (T m)).mp hv
  exact c1FDeriv_rsdMeshPiece_point hrule T val grad u m k

/-- Edge coincidence of `rsdMeshPiece` with `basicTriInterp` along any edge of `T m`. -/
theorem rsdMeshPiece_eq_basicTriInterp_on_edge {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) {i j : Fin 3} (hij : i ≠ j) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (T m).faceSet {i, j}) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m x =
      basicTriInterp ψ₀ ψ₁ (meshGerm T val grad m) x :=
  rsdInterp_eq_basicTriInterp_on_edge hrule (meshGerm T val grad m) (meshEdgeDirs T u m) hij hx

/-- Dependence of `rsdMeshPiece` only on vertex values/gradients and edge directions of `T m`. -/
theorem rsdMeshPiece_congr {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {val₁ val₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad₁ grad₂ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    {u₁ u₂ : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)}
    {m : ι} (hv : EqOn val₁ val₂ (SimplexSpline.triVertexSet (T m)))
    (hg : EqOn grad₁ grad₂ (SimplexSpline.triVertexSet (T m)))
    (hu : EqOn u₁ u₂ (SimplexSpline.triEdgeSet (T m))) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val₁ grad₁ u₁ m =
      rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val₂ grad₂ u₂ m := by
  rw [rsdMeshPiece_def, rsdMeshPiece_def, meshGerm_congr T hv hg, meshEdgeDirs_congr T hu]

/-- Additivity of `rsdMeshPiece` in the Hermite data `(val, grad)`. -/
theorem rsdMeshPiece_add {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val₁ val₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad₁ grad₂ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T (val₁ + val₂) (grad₁ + grad₂) u m x =
      rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val₁ grad₁ u m x +
        rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val₂ grad₂ u m x := by
  simp only [rsdMeshPiece_apply, rsdInterp_apply, basicTriInterp_def, rsdCorrection_def,
    sum_s3_def, rsdTerm_def, meshGerm_tri, meshGerm_val, meshGerm_grad, Pi.add_apply,
    add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `rsdMeshPiece` in the Hermite data `(val, grad)`. -/
theorem rsdMeshPiece_smul {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T (c • val) (c • grad) u m x =
      c * rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m x := by
  simp only [rsdMeshPiece_apply, rsdInterp_apply, basicTriInterp_def, rsdCorrection_def,
    sum_s3_def, rsdTerm_def, meshGerm_tri, meshGerm_val, meshGerm_grad, Pi.smul_apply,
    smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
    (Finset.sum_congr rfl fun t _ ↦ by ring)

/-- Vanishing of `rsdMeshPiece` for zero Hermite data. -/
@[simp]
theorem rsdMeshPiece_zero {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T 0 0 u m x = 0 := by
  have h := rsdMeshPiece_smul ψ₀ ψ₁ χ₀ χ₁ T 0 0 0 u m x
  simpa using h

/-- Shared-vertex agreement of local piece values. -/
theorem rsdMeshPiece_eq_on_shared_vertex {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    {m₁ m₂ : ι} {v : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : v ∈ SimplexSpline.triVertexSet (T m₁))
    (hv₂ : v ∈ SimplexSpline.triVertexSet (T m₂)) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₁ v =
      rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₂ v :=
  (rsdMeshPiece_vertex hrule T val grad u m₁ hv₁).trans
    (rsdMeshPiece_vertex hrule T val grad u m₂ hv₂).symm

/-- Shared-vertex agreement of local piece Fréchet derivatives `c1FDeriv`. -/
theorem c1FDeriv_rsdMeshPiece_eq_on_shared_vertex {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    {m₁ m₂ : ι} {v : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : v ∈ SimplexSpline.triVertexSet (T m₁))
    (hv₂ : v ∈ SimplexSpline.triVertexSet (T m₂)) :
    c1FDeriv (T m₁).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₁) v =
      c1FDeriv (T m₂).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₂) v :=
  (c1FDeriv_rsdMeshPiece_vertex hrule T val grad u m₁ hv₁).trans
    (c1FDeriv_rsdMeshPiece_vertex hrule T val grad u m₂ hv₂).symm

/-- Shared-edge agreement of local piece values along `segment ℝ a b`, handling both edge
orientations cleanly. -/
theorem rsdMeshPiece_eq_on_shared_edge {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    {m₁ m₂ : ι} {a b : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(a, b) ∈ SimplexSpline.triEdgeSet (T m₁))
    (he₂ : s(a, b) ∈ SimplexSpline.triEdgeSet (T m₂))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ a b) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₁ x =
      rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₂ x := by
  obtain ⟨i₁, j₁, k₁, hijk₁, hpi₁, hpj₁⟩ := exists_S3_of_mem_triEdgeSet he₁
  obtain ⟨i₂, j₂, k₂, hijk₂, hpi₂, hpj₂⟩ := exists_S3_of_mem_triEdgeSet he₂
  obtain ⟨hij₁, -, -⟩ := mem_S3_iff.mp hijk₁
  obtain ⟨hij₂, -, -⟩ := mem_S3_iff.mp hijk₂
  have hface₁ : (T m₁).faceSet {i₁, j₁} = segment ℝ a b := by
    rw [Affine.Simplex.faceSet_def, Finset.coe_pair, Set.image_pair, convexHull_pair, hpi₁, hpj₁]
  have hface₂ : (T m₂).faceSet {i₂, j₂} = segment ℝ a b := by
    rw [Affine.Simplex.faceSet_def, Finset.coe_pair, Set.image_pair, convexHull_pair, hpi₂, hpj₂]
  obtain ⟨t, _, hxt⟩ := (mem_faceSet_pair_iff_exists_edgePoint (T m₁) i₁ j₁ x).mp (hface₁ ▸ hx)
  have hedge_pt : edgePoint (T m₁) i₁ j₁ t = edgePoint (T m₂) i₂ j₂ t := by
    simp only [edgePoint_def, hpi₁, hpj₁, hpi₂, hpj₂]
  rw [rsdMeshPiece_eq_basicTriInterp_on_edge hrule T val grad u m₁ hij₁ (hface₁ ▸ hx),
    rsdMeshPiece_eq_basicTriInterp_on_edge hrule T val grad u m₂ hij₂ (hface₂ ▸ hx),
    hxt]
  conv_rhs => rw [hedge_pt]
  exact basicTriInterp_edgePoint_congr hrule.isAdmissibleShapePair
    (meshGerm T val grad m₁) (meshGerm T val grad m₂) hij₁ hij₂
    (hpi₁.trans hpi₂.symm) (hpj₁.trans hpj₂.symm)
    (by simp [hpi₁, hpi₂]) (by simp [hpj₁, hpj₂])
    (by simp [hpi₁, hpi₂]) (by simp [hpj₁, hpj₂]) t

/-- Shared-edge agreement of local piece extended Fréchet derivatives `c1FDeriv` along
`segment ℝ a b`. -/
theorem c1FDeriv_rsdMeshPiece_eq_on_shared_edge {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    {m₁ m₂ : ι}
    (hu₁ : IsTransversalEdgeDirs (T m₁) (meshEdgeDirs T u m₁))
    (hu₂ : IsTransversalEdgeDirs (T m₂) (meshEdgeDirs T u m₂))
    {a b : EuclideanSpace ℝ (Fin 2)}
    (he₁ : s(a, b) ∈ SimplexSpline.triEdgeSet (T m₁))
    (he₂ : s(a, b) ∈ SimplexSpline.triEdgeSet (T m₂))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ a b) :
    c1FDeriv (T m₁).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₁) x =
      c1FDeriv (T m₂).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₂) x := by
  obtain ⟨i₁, j₁, k₁, hijk₁, hpi₁, hpj₁⟩ := exists_S3_of_mem_triEdgeSet he₁
  obtain ⟨i₂, j₂, k₂, hijk₂, hpi₂, hpj₂⟩ := exists_S3_of_mem_triEdgeSet he₂
  obtain ⟨hij₁, hjk₁, hik₁⟩ := mem_S3_iff.mp hijk₁
  have hface₁ : (T m₁).faceSet {i₁, j₁} = segment ℝ a b := by
    rw [Affine.Simplex.faceSet_def, Finset.coe_pair, Set.image_pair, convexHull_pair, hpi₁, hpj₁]
  have hface₂ : (T m₂).faceSet {i₂, j₂} = segment ℝ a b := by
    rw [Affine.Simplex.faceSet_def, Finset.coe_pair, Set.image_pair, convexHull_pair, hpi₂, hpj₂]
  obtain ⟨t, ht, hxt⟩ := (mem_faceSet_pair_iff_exists_edgePoint (T m₁) i₁ j₁ x).mp (hface₁ ▸ hx)
  let F₁ := rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₁
  let F₂ := rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₂
  have hF₁ : IsC1On (T m₁).closedSimplex F₁ := rsdMeshPiece_isC1On hrule T val grad u m₁
  have hF₂ : IsC1On (T m₂).closedSimplex F₂ := rsdMeshPiece_isC1On hrule T val grad u m₂
  refine hu₁.ext_edge_and_dir hij₁ hjk₁ hik₁ ?_ ?_
  · let γ : ℝ → EuclideanSpace ℝ (Fin 2) := edgePoint (T m₁) i₁ j₁
    have hγ_eq₂ : γ = edgePoint (T m₂) i₂ j₂ := funext fun s ↦ by
      simp only [γ, edgePoint_def, hpi₁, hpj₁, hpi₂, hpj₂]
    have hγ_d : HasDerivWithinAt γ ((T m₁).points i₁ - (T m₁).points j₁) (Set.Icc 0 1) t := by
      rw [show γ = fun s ↦ (T m₁).points j₁ + s • ((T m₁).points i₁ - (T m₁).points j₁) from
        funext fun s ↦ by rw [show γ s = edgePoint (T m₁) i₁ j₁ s from rfl, edgePoint_def]; module]
      simpa using (((hasDerivAt_id t).smul_const ((T m₁).points i₁ - (T m₁).points j₁)).const_add
        ((T m₁).points j₁)).hasDerivWithinAt
    have hγ_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ segment ℝ a b := fun s hs ↦
      hface₁ ▸ edgePoint_mem_faceSet (T m₁) i₁ j₁ hs
    have hfd₁ : HasFDerivWithinAt F₁ (c1FDeriv (T m₁).closedSimplex F₁ x)
        (T m₁).closedSimplex (γ t) := by
      change HasFDerivWithinAt F₁ (c1FDeriv (T m₁).closedSimplex F₁ x)
        (T m₁).closedSimplex (edgePoint (T m₁) i₁ j₁ t)
      rw [← hxt]
      exact hasFDerivWithinAt_c1FDeriv_of_convex (T m₁).convex_closedSimplex hF₁
        ((T m₁).faceSet_subset_closedSimplex {i₁, j₁} (hface₁ ▸ hx))
    have hd₁ : HasDerivWithinAt (F₁ ∘ γ)
        (c1FDeriv (T m₁).closedSimplex F₁ x ((T m₁).points i₁ - (T m₁).points j₁))
        (Set.Icc 0 1) t :=
      hfd₁.comp_hasDerivWithinAt t hγ_d fun s hs ↦
        (T m₁).faceSet_subset_closedSimplex {i₁, j₁} (hface₁ ▸ hγ_seg s hs)
    have hfd₂ : HasFDerivWithinAt F₂ (c1FDeriv (T m₂).closedSimplex F₂ x)
        (T m₂).closedSimplex (γ t) := by
      change HasFDerivWithinAt F₂ (c1FDeriv (T m₂).closedSimplex F₂ x)
        (T m₂).closedSimplex (edgePoint (T m₁) i₁ j₁ t)
      rw [← hxt]
      exact hasFDerivWithinAt_c1FDeriv_of_convex (T m₂).convex_closedSimplex hF₂
        ((T m₂).faceSet_subset_closedSimplex {i₂, j₂} (hface₂ ▸ hx))
    have hd₂ : HasDerivWithinAt (F₂ ∘ γ)
        (c1FDeriv (T m₂).closedSimplex F₂ x ((T m₁).points i₁ - (T m₁).points j₁))
        (Set.Icc 0 1) t :=
      hfd₂.comp_hasDerivWithinAt t hγ_d fun s hs ↦ by
        rw [hγ_eq₂]; exact edgePoint_mem_closedSimplex (T m₂) i₂ j₂ hs
    have hd₂' : HasDerivWithinAt (F₂ ∘ γ)
        (c1FDeriv (T m₁).closedSimplex F₁ x ((T m₁).points i₁ - (T m₁).points j₁))
        (Set.Icc 0 1) t :=
      hd₁.congr (fun s hs ↦ (rsdMeshPiece_eq_on_shared_edge hrule T val grad u he₁ he₂
        (hγ_seg s hs)).symm)
        (by
          simpa only [Function.comp_apply, show γ t = x from hxt.symm] using
            (rsdMeshPiece_eq_on_shared_edge hrule T val grad u he₁ he₂ hx).symm)
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Icc zero_lt_one t ht).eq hd₂' hd₂)
  · have hdir₁ : meshEdgeDirs T u m₁ k₁ = u s(a, b) := by
      rw [meshEdgeDirs_eq_of_S3 T u m₁ hijk₁, hpi₁, hpj₁]
    have hdir₂ : meshEdgeDirs T u m₂ k₂ = u s(a, b) := by
      rw [meshEdgeDirs_eq_of_S3 T u m₂ hijk₂, hpi₂, hpj₂]
    have hmod₁ := (isRsdMod_iff ψ₀ ψ₁ (meshGerm T val grad m₁) (meshEdgeDirs T u m₁)
      (rsdCorrection χ₀ χ₁ (meshGerm T val grad m₁) (meshEdgeDirs T u m₁))).mp
        (isRsdMod_rsdCorrection hrule (meshGerm T val grad m₁) hu₁)
    have hmod₂ := (isRsdMod_iff ψ₀ ψ₁ (meshGerm T val grad m₂) (meshEdgeDirs T u m₂)
      (rsdCorrection χ₀ χ₁ (meshGerm T val grad m₂) (meshEdgeDirs T u m₂))).mp
        (isRsdMod_rsdCorrection hrule (meshGerm T val grad m₂) hu₂)
    have h1 := hmod₁.2 i₁ j₁ k₁ hijk₁ x (hface₁ ▸ hx)
    have h2 := hmod₂.2 i₂ j₂ k₂ hijk₂ x (hface₂ ▸ hx)
    simp only [meshGerm_tri, meshGerm_grad] at h1 h2
    rw [← rsdInterp_def, ← rsdMeshPiece_def] at h1 h2
    have h_eq : edgePoint (T m₁) i₁ j₁ t = edgePoint (T m₂) i₂ j₂ t := by
      simp only [edgePoint_def, hpi₁, hpj₁, hpi₂, hpj₂]
    rw [h1, hdir₁, ← hdir₂, h2, hdir₂, hxt,
      baryWeight_edgePoint_left (T m₁) hij₁ t, baryWeight_edgePoint_right (T m₁) hij₁ t, h_eq,
      baryWeight_edgePoint_left (T m₂) (mem_S3_iff.mp hijk₂).1 t,
      baryWeight_edgePoint_right (T m₂) (mem_S3_iff.mp hijk₂).1 t, hpi₁, hpj₁, hpi₂, hpj₂]

/-- Pairwise intersection agreement of local piece values on a conformal triangulation. -/
theorem rsdMeshPiece_eq_on_inter {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m₁ m₂ : ι) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (T m₁).closedSimplex ∩ (T m₂).closedSimplex) :
    rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₁ x =
      rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₂ x := by
  by_cases hm : m₁ = m₂
  · subst hm; rfl
  · rcases hconf m₁ m₂ hm with hemp | ⟨v, hv₁, hv₂, hv⟩ | ⟨a, b, hab₁, hab₂, hab⟩
    · rw [hemp] at hx; exact False.elim hx
    · obtain rfl : x = v := Set.mem_singleton_iff.mp (hv ▸ hx)
      exact rsdMeshPiece_eq_on_shared_vertex hrule T val grad u hv₁ hv₂
    · exact rsdMeshPiece_eq_on_shared_edge hrule T val grad u hab₁ hab₂ (hab ▸ hx)

/-- Pairwise intersection agreement of `c1FDeriv` of local pieces on a conformal triangulation. -/
theorem c1FDeriv_rsdMeshPiece_eq_on_inter {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ m : ι, IsTransversalEdgeDirs (T m) (meshEdgeDirs T u m))
    (m₁ m₂ : ι) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (T m₁).closedSimplex ∩ (T m₂).closedSimplex) :
    c1FDeriv (T m₁).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₁) x =
      c1FDeriv (T m₂).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m₂) x := by
  by_cases hm : m₁ = m₂
  · subst hm; rfl
  · rcases hconf m₁ m₂ hm with hemp | ⟨v, hv₁, hv₂, hv⟩ | ⟨a, b, hab₁, hab₂, hab⟩
    · rw [hemp] at hx; exact False.elim hx
    · obtain rfl : x = v := Set.mem_singleton_iff.mp (hv ▸ hx)
      exact c1FDeriv_rsdMeshPiece_eq_on_shared_vertex hrule T val grad u hv₁ hv₂
    · exact c1FDeriv_rsdMeshPiece_eq_on_shared_edge hrule T val grad u (hu m₁) (hu m₂)
        hab₁ hab₂ (hab ▸ hx)

end LocalPiecesAndGluing

/-! ### 3. Global $C^1$ RSD Mesh Spline -/

section GlobalMeshSpline

/-- Global piecewise RSD spline over the domain `SimplexSpline.triDomain T`, assembled from local
pieces `rsdMeshPiece` on each triangle `T m` and extended by `0` outside `triDomain T`. -/
noncomputable def rsdMeshSpline {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @dite ℝ (x ∈ SimplexSpline.triDomain T) (Classical.propDecidable _)
    (fun hx ↦ rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u
      (Classical.choose ((SimplexSpline.mem_triDomain_iff T).mp hx)) x)
    (fun _ ↦ 0)

/-- Outside `SimplexSpline.triDomain T`, `rsdMeshSpline` evaluates to `0`. -/
theorem rsdMeshSpline_eq_zero_of_notMem {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ SimplexSpline.triDomain T) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u x = 0 := by
  rw [rsdMeshSpline]
  split_ifs
  rfl

/-- On every closed triangle `(T m).closedSimplex` of a conformal triangulation, `rsdMeshSpline`
agrees with `rsdMeshPiece ... m`. -/
theorem rsdMeshSpline_eq_piece {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (T m).closedSimplex) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u x =
      rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m x := by
  have hxD : x ∈ SimplexSpline.triDomain T := (SimplexSpline.mem_triDomain_iff T).mpr ⟨m, hx⟩
  rw [rsdMeshSpline]
  split_ifs
  exact rsdMeshPiece_eq_on_inter hrule hconf val grad u _ m
    ⟨Classical.choose_spec ((SimplexSpline.mem_triDomain_iff T).mp hxD), hx⟩

/-- Piece agreement of `rsdMeshSpline` under domain-free `IsRsdRule`. -/
theorem rsdMeshSpline_eq_piece_of_isRsdRule {ι : Type*}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRule ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (T m).closedSimplex) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u x =
      rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m x := by
  obtain ⟨Ω, hΩ⟩ := (isRsdRule_def ψ₀ ψ₁ χ₀ χ₁).mp hrule
  exact rsdMeshSpline_eq_piece hΩ hconf val grad u m hx

/-- Global $C^1$ regularity of `rsdMeshSpline` over a finite conformal triangulation given
triangle-wise transversal edge directions. -/
theorem rsdMeshSpline_isC1On_of_transversal {ι : Type*} [Finite ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ m : ι, IsTransversalEdgeDirs (T m) (meshEdgeDirs T u m)) :
    IsC1On (SimplexSpline.triDomain T) (rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u) :=
  isC1On_triDomain_of_pieces T _ (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u)
    (fun m ↦ rsdMeshPiece_isC1On hrule T val grad u m)
    (fun m _ hx ↦ rsdMeshSpline_eq_piece hrule hconf val grad u m hx)
    (fun m₁ m₂ _ hx ↦ c1FDeriv_rsdMeshPiece_eq_on_inter hrule hconf val grad u hu m₁ m₂ hx)

/-- Global $C^1$ regularity of `rsdMeshSpline` over a finite conformal planar triangulation under
edge-transversality on `SimplexSpline.triEdges T`. -/
theorem rsdMeshSpline_isC1On {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b)) :
    IsC1On (SimplexSpline.triDomain T) (rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u) :=
  rsdMeshSpline_isC1On_of_transversal hrule hconf val grad u
    (isTransversalEdgeDirs_meshEdgeDirs T u hu)

/-- Global $C^1$ regularity of `rsdMeshSpline` from domain-free `IsRsdRule`. -/
theorem rsdMeshSpline_isC1On_of_isRsdRule {ι : Type*} [Fintype ι]
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRule ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b)) :
    IsC1On (SimplexSpline.triDomain T) (rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u) := by
  obtain ⟨Ω, hΩ⟩ := (isRsdRule_def ψ₀ ψ₁ χ₀ χ₁).mp hrule
  exact rsdMeshSpline_isC1On hΩ hconf val grad u hu

/-- On every closed triangle `(T m).closedSimplex`, `c1FDeriv` of `rsdMeshSpline` matches
`c1FDeriv` of the local piece `rsdMeshPiece ... m`. -/
theorem c1FDeriv_rsdMeshSpline_eq_piece_of_transversal {ι : Type*} [Finite ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ m : ι, IsTransversalEdgeDirs (T m) (meshEdgeDirs T u m))
    (m : ι) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (T m).closedSimplex) :
    c1FDeriv (SimplexSpline.triDomain T) (rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u) x =
      c1FDeriv (T m).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m) x :=
  c1FDeriv_triDomain_of_pieces T _ (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u)
    (fun k ↦ rsdMeshPiece_isC1On hrule T val grad u k)
    (fun k _ hy ↦ rsdMeshSpline_eq_piece hrule hconf val grad u k hy)
    (fun m₁ m₂ _ hy ↦ c1FDeriv_rsdMeshPiece_eq_on_inter hrule hconf val grad u hu m₁ m₂ hy)
    m hx

/-- On every closed triangle `(T m).closedSimplex`, `c1FDeriv` of `rsdMeshSpline` matches
`c1FDeriv` of `rsdMeshPiece ... m` under mesh edge transversality. -/
theorem c1FDeriv_rsdMeshSpline_eq_piece {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b))
    (m : ι) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (T m).closedSimplex) :
    c1FDeriv (SimplexSpline.triDomain T) (rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u) x =
      c1FDeriv (T m).closedSimplex (rsdMeshPiece ψ₀ ψ₁ χ₀ χ₁ T val grad u m) x :=
  c1FDeriv_rsdMeshSpline_eq_piece_of_transversal hrule hconf val grad u
    (isTransversalEdgeDirs_meshEdgeDirs T u hu) m hx

/-- Vertex value interpolation of `rsdMeshSpline` at every vertex `v ∈ SimplexSpline.triVertices T`.
-/
theorem rsdMeshSpline_vertex_eq {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ SimplexSpline.triVertices T) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u v = val v := by
  obtain ⟨m, hm⟩ := (SimplexSpline.mem_triVertices_iff T).mp hv
  obtain ⟨k, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (T m)).mp hm
  rw [rsdMeshSpline_eq_piece hrule hconf val grad u m (point_mem_closedSimplex (T m) k),
    rsdMeshPiece_point hrule T val grad u m k]

/-- Vertex value interpolation of `rsdMeshSpline` from domain-free `IsRsdRule`. -/
theorem rsdMeshSpline_vertex_eq_of_isRsdRule {ι : Type*} [Fintype ι]
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRule ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ SimplexSpline.triVertices T) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u v = val v := by
  obtain ⟨Ω, hΩ⟩ := (isRsdRule_def ψ₀ ψ₁ χ₀ χ₁).mp hrule
  exact rsdMeshSpline_vertex_eq hΩ hconf val grad u hv

/-- Vertex gradient interpolation of `rsdMeshSpline` at every vertex
`v ∈ SimplexSpline.triVertices T`. -/
theorem c1FDeriv_rsdMeshSpline_vertex_eq {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ SimplexSpline.triVertices T) :
    c1FDeriv (SimplexSpline.triDomain T) (rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u) v = grad v := by
  obtain ⟨m, hm⟩ := (SimplexSpline.mem_triVertices_iff T).mp hv
  obtain ⟨k, rfl⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (T m)).mp hm
  rw [c1FDeriv_rsdMeshSpline_eq_piece hrule hconf val grad u hu m (point_mem_closedSimplex (T m) k),
    c1FDeriv_rsdMeshPiece_point hrule T val grad u m k]

/-- Vertex gradient interpolation of `rsdMeshSpline` from domain-free `IsRsdRule`. -/
theorem c1FDeriv_rsdMeshSpline_vertex_eq_of_isRsdRule {ι : Type*} [Fintype ι]
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRule ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges T → IsNotParallel (u s(a, b)) (a - b))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ SimplexSpline.triVertices T) :
    c1FDeriv (SimplexSpline.triDomain T) (rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u) v = grad v := by
  obtain ⟨Ω, hΩ⟩ := (isRsdRule_def ψ₀ ψ₁ χ₀ χ₁).mp hrule
  exact c1FDeriv_rsdMeshSpline_vertex_eq hΩ hconf val grad u hu hv

/-- Edge restriction formula: on every edge `(T m).faceSet {i, j}` (`i ≠ j`), `rsdMeshSpline`
agrees with `basicTriInterp ψ₀ ψ₁ (meshGerm T val grad m)`. -/
theorem rsdMeshSpline_eq_basicTriInterp_on_edge {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) {i j : Fin 3} (hij : i ≠ j) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (T m).faceSet {i, j}) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u x =
      basicTriInterp ψ₀ ψ₁ (meshGerm T val grad m) x := by
  rw [rsdMeshSpline_eq_piece hrule hconf val grad u m
    ((T m).faceSet_subset_closedSimplex {i, j} hx)]
  exact rsdMeshPiece_eq_basicTriInterp_on_edge hrule T val grad u m hij hx

/-- Explicit edge parameterization formula for `rsdMeshSpline` at `edgePoint (T m) i j t`
(`t ∈ [0, 1]`). -/
theorem rsdMeshSpline_edgePoint {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (m : ι) {i j k : Fin 3} (hijk : (i, j, k) ∈ S3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u (edgePoint (T m) i j t) =
      ψ₀ t * val ((T m).points i) +
        ψ₁ t * (1 - t) * grad ((T m).points i) ((T m).points j - (T m).points i) +
        ψ₀ (1 - t) * val ((T m).points j) +
        ψ₁ (1 - t) * t * grad ((T m).points j) ((T m).points i - (T m).points j) := by
  obtain ⟨hij, hjk, hik⟩ := mem_S3_iff.mp hijk
  rw [rsdMeshSpline_eq_basicTriInterp_on_edge hrule hconf val grad u m hij
      (edgePoint_mem_faceSet (T m) i j ht)]
  have heq := basicTriInterp_edgePoint hrule.isAdmissibleShapePair (meshGerm T val grad m)
    hij hjk hik t
  simp only [meshGerm_tri, meshGerm_val, meshGerm_grad] at heq
  exact heq

/-- Along mesh edges, `rsdMeshSpline` reproduces constant data `c` whenever `ψ₀ t + ψ₀ (1 - t) = 1`
on `[0, 1]` (for example `ψ₀ = PhiShape`). -/
theorem rsdMeshSpline_const_on_edge {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (hsum : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₀ t + ψ₀ (1 - t) = 1)
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hconf : SimplexSpline.IsConformalTriangulation T)
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (m : ι) {i j : Fin 3} (hij : i ≠ j) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (T m).faceSet {i, j}) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T (fun _ ↦ c) 0 u x = c := by
  obtain ⟨k, hjk, hik⟩ := by
    have : ∃ k : Fin 3, j ≠ k ∧ i ≠ k := by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    exact this
  obtain ⟨t, ht, rfl⟩ := (mem_faceSet_pair_iff_exists_edgePoint (T m) i j x).mp hx
  rw [rsdMeshSpline_edgePoint hrule hconf _ 0 u m (mem_S3_iff.mpr ⟨hij, hjk, hik⟩) ht]
  simp only [Pi.zero_apply, zero_apply, mul_zero, add_zero]
  rw [← add_mul, hsum t ht, one_mul]

/-- `rsdMeshSpline` depends only on `val` and `grad` on `SimplexSpline.triVertices T` and `u` on
`SimplexSpline.triEdges T`. -/
theorem rsdMeshSpline_congr {ι : Type*} [Fintype ι] (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {val₁ val₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad₁ grad₂ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    {u₁ u₂ : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)}
    (hv : EqOn val₁ val₂ (SimplexSpline.triVertices T))
    (hg : EqOn grad₁ grad₂ (SimplexSpline.triVertices T))
    (hu : EqOn u₁ u₂ (SimplexSpline.triEdges T)) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val₁ grad₁ u₁ = rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val₂ grad₂ u₂ := by
  ext x
  rw [rsdMeshSpline, rsdMeshSpline]
  split_ifs with hx
  · let m := Classical.choose ((SimplexSpline.mem_triDomain_iff T).mp hx)
    have hvm : EqOn val₁ val₂ (SimplexSpline.triVertexSet (T m)) := fun v h ↦
      hv ((SimplexSpline.mem_triVertices_iff T).mpr ⟨m, h⟩)
    have hgm : EqOn grad₁ grad₂ (SimplexSpline.triVertexSet (T m)) := fun v h ↦
      hg ((SimplexSpline.mem_triVertices_iff T).mpr ⟨m, h⟩)
    have hum : EqOn u₁ u₂ (SimplexSpline.triEdgeSet (T m)) := fun e h ↦
      hu ((SimplexSpline.mem_triEdges_iff T).mpr ⟨m, h⟩)
    rw [rsdMeshPiece_congr ψ₀ ψ₁ χ₀ χ₁ T hvm hgm hum]
  · rfl

/-- Additivity of `rsdMeshSpline` in `(val, grad)` everywhere on $\mathbb{R}^2$. -/
theorem rsdMeshSpline_add {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (val₁ val₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad₁ grad₂ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T (val₁ + val₂) (grad₁ + grad₂) u x =
      rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val₁ grad₁ u x +
        rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val₂ grad₂ u x := by
  rw [rsdMeshSpline, rsdMeshSpline, rsdMeshSpline]
  split_ifs with hx
  · exact rsdMeshPiece_add ψ₀ ψ₁ χ₀ χ₁ T val₁ val₂ grad₁ grad₂ u _ x
  · simp

/-- Scalar homogeneity of `rsdMeshSpline` in `(val, grad)` everywhere on $\mathbb{R}^2$. -/
theorem rsdMeshSpline_smul {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T (c • val) (c • grad) u x =
      c * rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T val grad u x := by
  rw [rsdMeshSpline, rsdMeshSpline]
  split_ifs with hx
  · exact rsdMeshPiece_smul ψ₀ ψ₁ χ₀ χ₁ T c val grad u _ x
  · simp

/-- Vanishing of `rsdMeshSpline` for zero Hermite data. -/
@[simp]
theorem rsdMeshSpline_zero {ι : Type*} (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    rsdMeshSpline ψ₀ ψ₁ χ₀ χ₁ T 0 0 u x = 0 := by
  have h := rsdMeshSpline_smul ψ₀ ψ₁ χ₀ χ₁ T 0 0 0 u x
  simpa using h

end GlobalMeshSpline

/-! ### 4. Non-Vacuity Benchmark Witness on `SimplexSpline.stdSquareTriangulation` -/

section BenchmarkWitness

/-- Constant transversal edge-direction vector `(1, 2)` for `SimplexSpline.stdSquareTriangulation`,
non-parallel to all five edge vectors `(1,0), (0,1), (1,1), (-1,0), (0,-1)`. -/
noncomputable def stdSquareTransversalDir :
    Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ vec2 1 2

/-- Definitional unfolding of `stdSquareTransversalDir`. -/
theorem stdSquareTransversalDir_def (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    stdSquareTransversalDir e = vec2 1 2 := rfl

private lemma triEdges_stdSquareTriangulation_eq :
    SimplexSpline.triEdges SimplexSpline.stdSquareTriangulation =
      {s(vec2 0 0, vec2 1 0), s(vec2 1 0, vec2 1 1), s(vec2 1 1, vec2 0 0),
        s(vec2 1 1, vec2 0 1), s(vec2 0 1, vec2 0 0)} := by
  have h00 : (SimplexSpline.stdSquareTriangulation 0).points 0 = vec2 0 0 := rfl
  have h01 : (SimplexSpline.stdSquareTriangulation 0).points 1 = vec2 1 0 := rfl
  have h02 : (SimplexSpline.stdSquareTriangulation 0).points 2 = vec2 1 1 := rfl
  have h10 : (SimplexSpline.stdSquareTriangulation 1).points 0 = vec2 0 0 := rfl
  have h11 : (SimplexSpline.stdSquareTriangulation 1).points 1 = vec2 1 1 := rfl
  have h12 : (SimplexSpline.stdSquareTriangulation 1).points 2 = vec2 0 1 := rfl
  ext e
  simp only [SimplexSpline.mem_triEdges_iff, Fin.exists_fin_two, SimplexSpline.mem_triEdgeSet_iff,
    Finset.mem_insert, Finset.mem_singleton, h00, h01, h02, h10, h11, h12]
  have hsw : (e = s(vec2 0 0, vec2 1 1)) ↔ (e = s(vec2 1 1, vec2 0 0)) := by rw [Sym2.eq_swap]
  tauto

private lemma triVertices_stdSquareTriangulation_eq :
    SimplexSpline.triVertices SimplexSpline.stdSquareTriangulation =
      {vec2 0 0, vec2 1 0, vec2 1 1, vec2 0 1} := by
  have h00 : (SimplexSpline.stdSquareTriangulation 0).points 0 = vec2 0 0 := rfl
  have h01 : (SimplexSpline.stdSquareTriangulation 0).points 1 = vec2 1 0 := rfl
  have h02 : (SimplexSpline.stdSquareTriangulation 0).points 2 = vec2 1 1 := rfl
  have h10 : (SimplexSpline.stdSquareTriangulation 1).points 0 = vec2 0 0 := rfl
  have h11 : (SimplexSpline.stdSquareTriangulation 1).points 1 = vec2 1 1 := rfl
  have h12 : (SimplexSpline.stdSquareTriangulation 1).points 2 = vec2 0 1 := rfl
  ext v
  simp only [SimplexSpline.mem_triVertices_iff, Fin.exists_fin_two,
    SimplexSpline.mem_triVertexSet_iff, Finset.mem_insert, Finset.mem_singleton,
    h00, h01, h02, h10, h11, h12]
  tauto

/-- `stdSquareTransversalDir` is non-parallel to every edge of
`SimplexSpline.stdSquareTriangulation`. -/
theorem forall_isNotParallel_stdSquareTriangulation :
    ∀ a b : EuclideanSpace ℝ (Fin 2),
      s(a, b) ∈ SimplexSpline.triEdges SimplexSpline.stdSquareTriangulation →
      IsNotParallel (stdSquareTransversalDir s(a, b)) (a - b) := by
  refine forall_isNotParallel_triEdges_of_exists SimplexSpline.stdSquareTriangulation
    stdSquareTransversalDir fun e he ↦ ?_
  rw [triEdges_stdSquareTriangulation_eq] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · refine ⟨vec2 0 0, vec2 1 0, rfl, ?_⟩
    rw [stdSquareTransversalDir_def, isNotParallel_iff_det2_ne_zero, det2_eq]; norm_num
  · refine ⟨vec2 1 0, vec2 1 1, rfl, ?_⟩
    rw [stdSquareTransversalDir_def, isNotParallel_iff_det2_ne_zero, det2_eq]; norm_num
  · refine ⟨vec2 1 1, vec2 0 0, rfl, ?_⟩
    rw [stdSquareTransversalDir_def, isNotParallel_iff_det2_ne_zero, det2_eq]; norm_num
  · refine ⟨vec2 1 1, vec2 0 1, rfl, ?_⟩
    rw [stdSquareTransversalDir_def, isNotParallel_iff_det2_ne_zero, det2_eq]; norm_num
  · refine ⟨vec2 0 1, vec2 0 0, rfl, ?_⟩
    rw [stdSquareTransversalDir_def, isNotParallel_iff_det2_ne_zero, det2_eq]; norm_num

/-- Non-vacuity benchmark on `SimplexSpline.stdSquareTriangulation`: for arbitrary vertex Hermite
data `(val, grad)`, the assembled spline using `[PhiShape, ThetaShape, chiEx315a₀, chiEx315a₁]`
and `stdSquareTransversalDir` is $C^1$ on `[0, 1]^2`. -/
theorem rsdMeshSpline_stdSquare_isC1On
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :
    IsC1On (SimplexSpline.triDomain SimplexSpline.stdSquareTriangulation)
      (rsdMeshSpline PhiShape ThetaShape chiEx315a₀ chiEx315a₁
        SimplexSpline.stdSquareTriangulation val grad stdSquareTransversalDir) :=
  rsdMeshSpline_isC1On isRsdRuleOn_ex315a
    SimplexSpline.isConformalTriangulation_stdSquareTriangulation val grad
    stdSquareTransversalDir forall_isNotParallel_stdSquareTriangulation

/-- Exact vertex value and gradient interpolation at all four corners of
`SimplexSpline.stdSquareTriangulation`. -/
theorem rsdMeshSpline_stdSquare_vertices
    (val : EuclideanSpace ℝ (Fin 2) → ℝ)
    (grad : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :
    let F := rsdMeshSpline PhiShape ThetaShape chiEx315a₀ chiEx315a₁
      SimplexSpline.stdSquareTriangulation val grad stdSquareTransversalDir
    let D := SimplexSpline.triDomain SimplexSpline.stdSquareTriangulation
    (F (vec2 0 0) = val (vec2 0 0) ∧ c1FDeriv D F (vec2 0 0) = grad (vec2 0 0)) ∧
    (F (vec2 1 0) = val (vec2 1 0) ∧ c1FDeriv D F (vec2 1 0) = grad (vec2 1 0)) ∧
    (F (vec2 1 1) = val (vec2 1 1) ∧ c1FDeriv D F (vec2 1 1) = grad (vec2 1 1)) ∧
    (F (vec2 0 1) = val (vec2 0 1) ∧ c1FDeriv D F (vec2 0 1) = grad (vec2 0 1)) := by
  have hv : ∀ v ∈ ({vec2 0 0, vec2 1 0, vec2 1 1, vec2 0 1} : Finset (EuclideanSpace ℝ (Fin 2))),
      rsdMeshSpline PhiShape ThetaShape chiEx315a₀ chiEx315a₁
        SimplexSpline.stdSquareTriangulation val grad stdSquareTransversalDir v = val v ∧
      c1FDeriv (SimplexSpline.triDomain SimplexSpline.stdSquareTriangulation)
        (rsdMeshSpline PhiShape ThetaShape chiEx315a₀ chiEx315a₁
          SimplexSpline.stdSquareTriangulation val grad stdSquareTransversalDir) v = grad v := by
    intro v hv
    rw [← triVertices_stdSquareTriangulation_eq] at hv
    exact ⟨rsdMeshSpline_vertex_eq isRsdRuleOn_ex315a
        SimplexSpline.isConformalTriangulation_stdSquareTriangulation val grad
        stdSquareTransversalDir hv,
      c1FDeriv_rsdMeshSpline_vertex_eq isRsdRuleOn_ex315a
        SimplexSpline.isConformalTriangulation_stdSquareTriangulation val grad
        stdSquareTransversalDir forall_isNotParallel_stdSquareTriangulation hv⟩
  refine ⟨hv (vec2 0 0) (by simp), hv (vec2 1 0) (by simp), hv (vec2 1 1) (by simp),
    hv (vec2 0 1) (by simp)⟩

/-- Smooth quadratic benchmark function $f(x_0, x_1) = x_0^2 + x_0 x_1 + x_1$ on $\mathbb{R}^2$. -/
noncomputable def benchmarkQuadVal (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 + x 0 * x 1 + x 1

/-- Exact Fréchet derivative $(2 x_0 + x_1) dx_0 + (x_0 + 1) dx_1$ of `benchmarkQuadVal`. -/
noncomputable def benchmarkQuadGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (2 * x 0 + x 1) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0) +
    (x 0 + 1) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- `benchmarkQuadGrad` is the global Fréchet derivative of `benchmarkQuadVal`. -/
theorem hasFDerivAt_benchmarkQuadVal (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt benchmarkQuadVal (benchmarkQuadGrad x) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : benchmarkQuadVal = fun y ↦ p0 y ^ 2 + p0 y * p1 y + p1 y := rfl
  rw [hfun]
  have hp0 : HasFDerivAt p0 p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt p1 p1 x := p1.hasFDerivAt
  refine (((hp0.pow 2).add (hp0.mul hp1)).add hp1).congr_fderiv ?_
  ext v
  simp only [benchmarkQuadGrad, p0, p1, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  ring

/-- Concrete non-constant witness on `SimplexSpline.stdSquareTriangulation`: $C^1$ regularity,
exact corner values `(0, 1, 3, 1)`, and exact evaluation at the shared diagonal midpoint
`(1/2, 1/2)`. -/
theorem rsdMeshSpline_benchmark_diag_midpoint :
    let F := rsdMeshSpline PhiShape ThetaShape chiEx315a₀ chiEx315a₁
      SimplexSpline.stdSquareTriangulation benchmarkQuadVal benchmarkQuadGrad
      stdSquareTransversalDir
    IsC1On (SimplexSpline.triDomain SimplexSpline.stdSquareTriangulation) F ∧
    F (vec2 0 0) = 0 ∧ F (vec2 1 0) = 1 ∧ F (vec2 1 1) = 3 ∧ F (vec2 0 1) = 1 ∧
    F (vec2 (1 / 2) (1 / 2)) = 7 / 8 := by
  have hC1 := rsdMeshSpline_stdSquare_isC1On benchmarkQuadVal benchmarkQuadGrad
  have hv := rsdMeshSpline_stdSquare_vertices benchmarkQuadVal benchmarkQuadGrad
  have hp2 : (SimplexSpline.stdSquareTriangulation 0).points 2 = vec2 1 1 := rfl
  have hp0 : (SimplexSpline.stdSquareTriangulation 0).points 0 = vec2 0 0 := rfl
  have hmid_pt : edgePoint (SimplexSpline.stdSquareTriangulation 0) 2 0 (1 / 2) =
      vec2 (1 / 2) (1 / 2) := by
    apply vec2_ext
    · simp [edgePoint_def, hp2, hp0]
    · simp [edgePoint_def, hp2, hp0]
  have hmid : rsdMeshSpline PhiShape ThetaShape chiEx315a₀ chiEx315a₁
      SimplexSpline.stdSquareTriangulation benchmarkQuadVal benchmarkQuadGrad
      stdSquareTransversalDir (vec2 (1 / 2) (1 / 2)) = 7 / 8 := by
    rw [← hmid_pt, rsdMeshSpline_edgePoint isRsdRuleOn_ex315a
      SimplexSpline.isConformalTriangulation_stdSquareTriangulation benchmarkQuadVal
      benchmarkQuadGrad stdSquareTransversalDir 0 (by decide : ((2 : Fin 3), 0, 1) ∈ S3)
      ⟨by norm_num, by norm_num⟩]
    rw [hp2, hp0]
    simp only [benchmarkQuadVal, benchmarkQuadGrad, add_apply, smul_apply, smul_eq_mul,
      PiLp.proj_apply, vec2_sub, vec2_apply_zero, vec2_apply_one, PhiShape_def, ThetaShape_def]
    norm_num
  refine ⟨hC1, ?_, ?_, ?_, ?_, hmid⟩
  · have h := hv.1.1; simp only [benchmarkQuadVal, vec2_apply_zero, vec2_apply_one] at h
    linarith
  · have h := hv.2.1.1; simp only [benchmarkQuadVal, vec2_apply_zero, vec2_apply_one] at h
    linarith
  · have h := hv.2.2.1.1; simp only [benchmarkQuadVal, vec2_apply_zero, vec2_apply_one] at h
    linarith
  · have h := hv.2.2.2.1; simp only [benchmarkQuadVal, vec2_apply_zero, vec2_apply_one] at h
    linarith

end BenchmarkWitness

end Papers.arxiv_2308_15201
