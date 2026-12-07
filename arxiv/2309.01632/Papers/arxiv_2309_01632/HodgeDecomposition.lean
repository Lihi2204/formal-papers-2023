module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01632.CellComplex
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Hodge Laplacians and Discrete Hodge Decomposition

This module formalizes the combinatorial Hodge Laplacians, the orthogonal Hodge decomposition,
Moore–Penrose pseudoinverse projection formulas, eigenvector spanning properties, least-squares
characterization of harmonic residuals, monotonicity under cell addition, and orientation
invariance from Section 2 (`sec:background`, `main.tex:191-210`) of Josef Hoppe and Michael T.
Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes* (`arXiv:2309.01632`).

## Main definitions

- `CellComplex2.hodgeLaplacian1Low`, `CellComplex2.hodgeLaplacian1Up`,
  `CellComplex2.hodgeLaplacian1`, `CellComplex2.hodgeLaplacian2`: combinatorial Hodge Laplacians.
- `CellComplex2.gradSubspace`, `CellComplex2.curlSubspace`, `CellComplex2.harmSubspace`: the
  three orthogonal Hodge subspaces of `ℝ^E`.
- `CellComplex2.gradProj`, `CellComplex2.curlProj`, `CellComplex2.harmProj`: orthogonal
  projections onto the gradient, curl, and harmonic subspaces.

## Main results

- `CellComplex2.hodge_decomposition`: `f = grad f + curl f + harm f` with pairwise orthogonality
  and `CellComplex2.norm_sq_hodge_decomposition`.
- `CellComplex2.gradProj_eq_moorePenrose`, `CellComplex2.curlProj_eq_moorePenrose`,
  `CellComplex2.harmProj_eq_moorePenrose`: Moore–Penrose formulas (`main.tex:209`).
- `CellComplex2.exists_hodge_eigenbases`: spectral spanning of the three subspaces
  (`main.tex:206-207`).
- `CellComplex2.norm_harmProj_sq_le`, `CellComplex2.exists_coeff_norm_harmProj_sq_eq`,
  `CellComplex2.norm_harmProj_sq_eq_sInf`: least-squares characterization (`main.tex:228-235`).
- `CellComplex2.norm_harmProj_le_of_subset` and `CellComplex2.norm_harmProj_reorient`.
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators InnerProductSpace Matrix

section ProjectionHelpers

private lemma eq_starProjection_of_mem_of_sub_mem_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {y p : E}
    (hp : p ∈ K) (horth : y - p ∈ Kᗮ) :
    p = K.starProjection y := by
  have h1 : p - K.starProjection y ∈ K :=
    Submodule.sub_mem _ hp (Submodule.starProjection_apply_mem K y)
  have h2 : p - K.starProjection y ∈ Kᗮ := by
    have hs : y - K.starProjection y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have hsub := Submodule.sub_mem _ hs horth
    simpa [sub_sub_sub_cancel_left] using hsub
  have h0 : ⟪p - K.starProjection y, p - K.starProjection y⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal h1 h2
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma starProjection_eq_zero_of_mem_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {y : E} (hy : y ∈ Kᗮ) :
    K.starProjection y = 0 :=
  (eq_starProjection_of_mem_of_sub_mem_orthogonal K (Submodule.zero_mem K)
    (by simpa using hy)).symm

end ProjectionHelpers

namespace CellComplex2

variable {V : Type*} {G : SimpleGraph V} {O : EdgeOrientation G}

/-- The lower 1-Hodge Laplacian `L₁^{low} = B₁ᵀ B₁` (`main.tex:207`). -/
noncomputable def hodgeLaplacian1Low [Fintype V] (O : EdgeOrientation G) :
    Matrix G.edgeSet G.edgeSet ℝ :=
  (boundaryMatrix1 O)ᵀ * boundaryMatrix1 O

/-- The upper 1-Hodge Laplacian `L₁^{up} = B₂ B₂ᵀ` (`main.tex:207`). -/
noncomputable def hodgeLaplacian1Up (C : CellComplex2 G O) :
    Matrix G.edgeSet G.edgeSet ℝ :=
  C.boundaryMatrix2 * C.boundaryMatrix2ᵀ

/-- The 1-st combinatorial Hodge Laplacian `L₁ = B₁ᵀ B₁ + B₂ B₂ᵀ` (`main.tex:193-195`). -/
noncomputable def hodgeLaplacian1 [Fintype V] (C : CellComplex2 G O) :
    Matrix G.edgeSet G.edgeSet ℝ :=
  hodgeLaplacian1Low O + C.hodgeLaplacian1Up

/-- The 2-nd combinatorial Hodge Laplacian `L₂ = B₂ᵀ B₂` (`main.tex:194`). -/
noncomputable def hodgeLaplacian2 [Fintype G.edgeSet] (C : CellComplex2 G O) :
    Matrix (Fin C.cells.length) (Fin C.cells.length) ℝ :=
  C.boundaryMatrix2ᵀ * C.boundaryMatrix2

/-- The curl subspace `Im(B₂) ⊆ ℝ^E` (`main.tex:200, 207`). -/
noncomputable def curlSubspace (C : CellComplex2 G O) :
    Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
  LinearMap.range C.boundaryLin2

/-- Membership characterization for `curlSubspace`. -/
theorem mem_curlSubspace_iff (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    f ∈ C.curlSubspace ↔ ∃ ξ, C.boundaryLin2 ξ = f := by rfl

section HodgeDecomposition

variable [Fintype V] [Fintype G.edgeSet]

/-- The gradient subspace `Im(B₁ᵀ) ⊆ ℝ^E` (`main.tex:200, 207`). -/
noncomputable def gradSubspace (O : EdgeOrientation G) :
    Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
  LinearMap.range (boundaryLin1 O).adjoint

/-- The lower Hodge Laplacian linear map `L₁^{low} = B₁ᵀ B₁` on `ℝ^E`. -/
noncomputable def hodgeLaplacian1LowLin (O : EdgeOrientation G) :
    EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet :=
  (boundaryLin1 O).adjoint.comp (boundaryLin1 O)

/-- The upper Hodge Laplacian linear map `L₁^{up} = B₂ B₂ᵀ` on `ℝ^E`. -/
noncomputable def hodgeLaplacian1UpLin (C : CellComplex2 G O) :
    EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet :=
  C.boundaryLin2.comp C.boundaryLin2.adjoint

/-- The 1-st Hodge Laplacian linear map `L₁ = B₁ᵀ B₁ + B₂ B₂ᵀ` on `ℝ^E`. -/
noncomputable def hodgeLaplacian1Lin (C : CellComplex2 G O) :
    EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet :=
  hodgeLaplacian1LowLin O + C.hodgeLaplacian1UpLin

/-- The matrix `hodgeLaplacian1` induces `hodgeLaplacian1Lin`. -/
theorem toEuclideanLin_hodgeLaplacian1 [DecidableEq G.edgeSet] (C : CellComplex2 G O) :
    C.hodgeLaplacian1.toEuclideanLin = C.hodgeLaplacian1Lin := by
  classical
  have h1 : (boundaryMatrix1 O)ᵀ.toEuclideanLin = (boundaryLin1 O).adjoint := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (boundaryMatrix1 O)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← boundaryLin1_eq_toEuclideanLin O] at h
    exact h
  have h2 : C.boundaryMatrix2ᵀ.toEuclideanLin = C.boundaryLin2.adjoint := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint C.boundaryMatrix2
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← C.boundaryLin2_eq_toEuclideanLin] at h
    exact h
  rw [hodgeLaplacian1, map_add, hodgeLaplacian1Low, hodgeLaplacian1Up,
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, h1, h2,
    ← boundaryLin1_eq_toEuclideanLin O, ← C.boundaryLin2_eq_toEuclideanLin]
  rfl

/-- The harmonic subspace `ker(L₁) ⊆ ℝ^E` (`main.tex:200`). -/
noncomputable def harmSubspace (C : CellComplex2 G O) :
    Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
  LinearMap.ker C.hodgeLaplacian1Lin

/-- `L₁^{low}` is symmetric. -/
theorem isSymmetric_hodgeLaplacian1LowLin (O : EdgeOrientation G) :
    (hodgeLaplacian1LowLin O).IsSymmetric := by
  intro x y
  simp only [hodgeLaplacian1LowLin, LinearMap.comp_apply,
    LinearMap.adjoint_inner_left (boundaryLin1 O), LinearMap.adjoint_inner_right]

/-- `L₁^{up}` is symmetric. -/
theorem isSymmetric_hodgeLaplacian1UpLin (C : CellComplex2 G O) :
    C.hodgeLaplacian1UpLin.IsSymmetric := by
  intro x y
  change ⟪C.boundaryLin2 (C.boundaryLin2.adjoint x), y⟫_ℝ =
    ⟪x, C.boundaryLin2 (C.boundaryLin2.adjoint y)⟫_ℝ
  rw [← LinearMap.adjoint_inner_right C.boundaryLin2, LinearMap.adjoint_inner_left]

/-- `L₁` is symmetric. -/
theorem isSymmetric_hodgeLaplacian1Lin (C : CellComplex2 G O) :
    C.hodgeLaplacian1Lin.IsSymmetric :=
  (isSymmetric_hodgeLaplacian1LowLin O).add C.isSymmetric_hodgeLaplacian1UpLin

/-- Quadratic form of the Hodge Laplacian: `⟪x, L₁ x⟫ = ‖B₁ x‖² + ‖B₂ᵀ x‖²`. -/
theorem inner_hodgeLaplacian1Lin_self (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    ⟪f, C.hodgeLaplacian1Lin f⟫_ℝ = ‖boundaryLin1 O f‖ ^ 2 + ‖C.boundaryLin2.adjoint f‖ ^ 2 := by
  simp only [hodgeLaplacian1Lin, hodgeLaplacian1LowLin, hodgeLaplacian1UpLin,
    LinearMap.add_apply, LinearMap.comp_apply, inner_add_right]
  rw [LinearMap.adjoint_inner_right (boundaryLin1 O),
    ← LinearMap.adjoint_inner_left C.boundaryLin2,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The harmonic subspace is `ker(B₁) ∩ ker(B₂ᵀ)`. -/
theorem mem_harmSubspace_iff (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    f ∈ C.harmSubspace ↔ boundaryLin1 O f = 0 ∧ C.boundaryLin2.adjoint f = 0 := by
  constructor
  · intro hf
    have hq : ‖boundaryLin1 O f‖ ^ 2 + ‖C.boundaryLin2.adjoint f‖ ^ 2 = 0 := by
      rw [← C.inner_hodgeLaplacian1Lin_self f, LinearMap.mem_ker.mp hf, inner_zero_right]
    have h1 : ‖boundaryLin1 O f‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖C.boundaryLin2.adjoint f‖]
    have h2 : ‖C.boundaryLin2.adjoint f‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖boundaryLin1 O f‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨h1, h2⟩
    rw [harmSubspace, LinearMap.mem_ker, hodgeLaplacian1Lin, hodgeLaplacian1LowLin,
      hodgeLaplacian1UpLin, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      h1, h2, map_zero, map_zero, add_zero]

/-- Gradient flows are orthogonal to curl flows: `Im(B₁ᵀ) ⊥ Im(B₂)`. -/
theorem gradSubspace_orthogonal_curlSubspace (C : CellComplex2 G O) :
    gradSubspace O ⟂ C.curlSubspace := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro x ⟨ϕ, rfl⟩ y ⟨η, rfl⟩
  rw [LinearMap.adjoint_inner_left]
  have h0 : boundaryLin1 O (C.boundaryLin2 η) = 0 :=
    LinearMap.congr_fun C.boundaryLin1_comp_boundaryLin2 η
  rw [h0, inner_zero_right]

/-- The harmonic subspace is the orthogonal complement of `Im(B₁ᵀ) ⊔ Im(B₂)`. -/
theorem harmSubspace_eq_orthogonal (C : CellComplex2 G O) :
    C.harmSubspace = (gradSubspace O ⊔ C.curlSubspace)ᗮ := by
  ext f
  rw [C.mem_harmSubspace_iff, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨h1, h2⟩ g hg
    rcases Submodule.mem_sup.mp hg with ⟨x, ⟨ϕ, rfl⟩, y, ⟨η, rfl⟩, rfl⟩
    rw [inner_add_left, LinearMap.adjoint_inner_left, h1, inner_zero_right, zero_add,
      ← LinearMap.adjoint_inner_right, h2, inner_zero_right]
  · intro hf
    constructor
    · refine ext_inner_left ℝ fun ϕ ↦ ?_
      rw [inner_zero_right, ← LinearMap.adjoint_inner_left]
      exact hf _ (Submodule.mem_sup_left ⟨ϕ, rfl⟩)
    · refine ext_inner_left ℝ fun η ↦ ?_
      rw [inner_zero_right, LinearMap.adjoint_inner_right]
      exact hf _ (Submodule.mem_sup_right ⟨η, rfl⟩)

/-- A flow is gradient-free (`B₁ f = 0`) iff it is orthogonal to `Im(B₁ᵀ)`. -/
theorem mem_ker_boundaryLin1_iff_mem_gradSubspace_orthogonal (O : EdgeOrientation G)
    (f : EuclideanSpace ℝ G.edgeSet) :
    boundaryLin1 O f = 0 ↔ f ∈ (gradSubspace O)ᗮ := by
  rw [Submodule.mem_orthogonal]
  constructor
  · rintro h1 g ⟨ϕ, rfl⟩
    rw [LinearMap.adjoint_inner_left, h1, inner_zero_right]
  · intro hf
    refine ext_inner_left ℝ fun ϕ ↦ ?_
    rw [inner_zero_right, ← LinearMap.adjoint_inner_left]
    exact hf _ ⟨ϕ, rfl⟩

/-- The gradient projection `grad_𝒞(f)` onto `Im(B₁ᵀ)` (`main.tex:209`). -/
noncomputable def gradProj (O : EdgeOrientation G) :
    EuclideanSpace ℝ G.edgeSet →L[ℝ] EuclideanSpace ℝ G.edgeSet :=
  (gradSubspace O).starProjection

/-- The curl projection `curl_𝒞(f)` onto `Im(B₂)` (`main.tex:209`). -/
noncomputable def curlProj (C : CellComplex2 G O) :
    EuclideanSpace ℝ G.edgeSet →L[ℝ] EuclideanSpace ℝ G.edgeSet :=
  C.curlSubspace.starProjection

/-- The harmonic projection `harm_𝒞(f)` onto `ker(L₁)` (`main.tex:209`). -/
noncomputable def harmProj (C : CellComplex2 G O) :
    EuclideanSpace ℝ G.edgeSet →L[ℝ] EuclideanSpace ℝ G.edgeSet :=
  C.harmSubspace.starProjection

/-- The harmonic projection of any flow lies in the harmonic subspace. -/
theorem harmProj_mem_harmSubspace (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    C.harmProj f ∈ C.harmSubspace :=
  Submodule.starProjection_apply_mem C.harmSubspace f

/-- **Discrete Hodge Decomposition (`main.tex:199-201`)**: every edge flow splits uniquely as
`f = grad_𝒞(f) + curl_𝒞(f) + harm_𝒞(f)`. -/
theorem hodge_decomposition (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    f = gradProj O f + C.curlProj f + C.harmProj f := by
  have h1 : gradProj O f + C.curlProj f ∈ gradSubspace O ⊔ C.curlSubspace :=
    Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ f))
      (Submodule.mem_sup_right (Submodule.starProjection_apply_mem _ f))
  have h2 : f - (gradProj O f + C.curlProj f) ∈ C.harmSubspace := by
    rw [C.harmSubspace_eq_orthogonal, Submodule.mem_orthogonal]
    intro g hg
    rcases Submodule.mem_sup.mp hg with ⟨x, hx, y, hy, rfl⟩
    have hgx : ⟪x, f - gradProj O f⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hx (Submodule.sub_starProjection_mem_orthogonal f)
    have hcy : ⟪y, f - C.curlProj f⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hy (Submodule.sub_starProjection_mem_orthogonal f)
    have hxy : ⟪x, C.curlProj f⟫_ℝ = 0 :=
      (Submodule.isOrtho_iff_inner_eq.mp C.gradSubspace_orthogonal_curlSubspace) x hx
        (C.curlProj f) (Submodule.starProjection_apply_mem _ f)
    have hyx : ⟪y, gradProj O f⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.isOrtho_iff_inner_eq.mp C.gradSubspace_orthogonal_curlSubspace)
        (gradProj O f) (Submodule.starProjection_apply_mem _ f) y hy
    calc ⟪x + y, f - (gradProj O f + C.curlProj f)⟫_ℝ
        = ⟪x, f - gradProj O f⟫_ℝ - ⟪x, C.curlProj f⟫_ℝ +
          (⟪y, f - C.curlProj f⟫_ℝ - ⟪y, gradProj O f⟫_ℝ) := by
          simp only [inner_add_left, inner_sub_right, inner_add_right]
          ring
      _ = 0 := by rw [hgx, hxy, hcy, hyx]; ring
  have horth : f - (f - (gradProj O f + C.curlProj f)) ∈ C.harmSubspaceᗮ := by
    rw [sub_sub_cancel, C.harmSubspace_eq_orthogonal, Submodule.orthogonal_orthogonal]
    exact h1
  have hproj : f - (gradProj O f + C.curlProj f) = C.harmProj f :=
    eq_starProjection_of_mem_of_sub_mem_orthogonal C.harmSubspace h2 horth
  rw [← hproj]
  abel

/-- Gradient and curl components are orthogonal. -/
theorem inner_gradProj_curlProj (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    ⟪gradProj O f, C.curlProj f⟫_ℝ = 0 :=
  (Submodule.isOrtho_iff_inner_eq.mp C.gradSubspace_orthogonal_curlSubspace)
    _ (Submodule.starProjection_apply_mem _ f) _ (Submodule.starProjection_apply_mem _ f)

/-- Gradient and harmonic components are orthogonal. -/
theorem inner_gradProj_harmProj (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    ⟪gradProj O f, C.harmProj f⟫_ℝ = 0 := by
  have hm : C.harmProj f ∈ (gradSubspace O ⊔ C.curlSubspace)ᗮ := by
    rw [← C.harmSubspace_eq_orthogonal]
    exact Submodule.starProjection_apply_mem _ f
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ f)) hm

/-- Curl and harmonic components are orthogonal. -/
theorem inner_curlProj_harmProj (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    ⟪C.curlProj f, C.harmProj f⟫_ℝ = 0 := by
  have hm : C.harmProj f ∈ (gradSubspace O ⊔ C.curlSubspace)ᗮ := by
    rw [← C.harmSubspace_eq_orthogonal]
    exact Submodule.starProjection_apply_mem _ f
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_sup_right (Submodule.starProjection_apply_mem _ f)) hm

/-- Pythagorean identity for the discrete Hodge decomposition. -/
theorem norm_sq_hodge_decomposition (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    ‖f‖ ^ 2 = ‖gradProj O f‖ ^ 2 + ‖C.curlProj f‖ ^ 2 + ‖C.harmProj f‖ ^ 2 := by
  conv_lhs => rw [C.hodge_decomposition f]
  have h1 : ⟪gradProj O f + C.curlProj f, C.harmProj f⟫_ℝ = 0 := by
    rw [inner_add_left, C.inner_gradProj_harmProj f, C.inner_curlProj_harmProj f, add_zero]
  rw [norm_add_sq_real, h1, mul_zero, add_zero, norm_add_sq_real, C.inner_gradProj_curlProj f,
    mul_zero, add_zero]

/-- For any finite-dimensional linear map `A`, `A ∘ A⁺` is the orthogonal projection onto `Im(A)`.
Uses `TauCeti.Analysis.InnerProductSpace.MoorePenrose`. -/
theorem comp_moorePenroseInverse_eq_starProjection
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (y : F) :
    A (A.moorePenroseInverse y) = (LinearMap.range A).starProjection y := by
  have hmp := A.isMoorePenroseInverse_moorePenroseInverse
  have hmem : A (A.moorePenroseInverse y) ∈ LinearMap.range A := ⟨A.moorePenroseInverse y, rfl⟩
  have horth : y - A (A.moorePenroseInverse y) ∈ (LinearMap.range A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    rw [inner_sub_right]
    have hsym := hmp.isSymmetric_comp (A x) y
    change ⟪A (A.moorePenroseInverse (A x)), y⟫_ℝ = ⟪A x, A (A.moorePenroseInverse y)⟫_ℝ at hsym
    rw [← hsym, hmp.apply_apply_apply x, sub_self]
  exact eq_starProjection_of_mem_of_sub_mem_orthogonal (LinearMap.range A) hmem horth

/-- **Gradient projection via Moore–Penrose pseudoinverse (`main.tex:209`)**:
`grad_𝒞(f) = B₁ᵀ (B₁ᵀ)⁺ f`. -/
theorem gradProj_eq_moorePenrose (O : EdgeOrientation G) (f : EuclideanSpace ℝ G.edgeSet) :
    gradProj O f = (boundaryLin1 O).adjoint ((boundaryLin1 O).adjoint.moorePenroseInverse f) :=
  (comp_moorePenroseInverse_eq_starProjection (boundaryLin1 O).adjoint f).symm

/-- **Curl projection via Moore–Penrose pseudoinverse (`main.tex:209`)**:
`curl_𝒞(f) = B₂ B₂⁺ f`. -/
theorem curlProj_eq_moorePenrose (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    C.curlProj f = C.boundaryLin2 (C.boundaryLin2.moorePenroseInverse f) :=
  (comp_moorePenroseInverse_eq_starProjection C.boundaryLin2 f).symm

/-- The range of `L₁` equals `Im(B₁ᵀ) ⊔ Im(B₂)` (the orthogonal complement of `ker(L₁)`). -/
theorem range_hodgeLaplacian1Lin (C : CellComplex2 G O) :
    LinearMap.range C.hodgeLaplacian1Lin = gradSubspace O ⊔ C.curlSubspace := by
  have horth : (LinearMap.range C.hodgeLaplacian1Lin)ᗮ = C.harmSubspace := by
    ext x
    rw [Submodule.mem_orthogonal, harmSubspace, LinearMap.mem_ker]
    constructor
    · intro hx
      refine ext_inner_left ℝ fun y ↦ ?_
      rw [inner_zero_right, ← C.isSymmetric_hodgeLaplacian1Lin y x]
      exact hx _ ⟨y, rfl⟩
    · rintro hx _ ⟨y, rfl⟩
      rw [C.isSymmetric_hodgeLaplacian1Lin y x, hx, inner_zero_right]
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range C.hodgeLaplacian1Lin), horth,
    C.harmSubspace_eq_orthogonal, Submodule.orthogonal_orthogonal]

/-- **Harmonic projection via Moore–Penrose pseudoinverse (`main.tex:209`)**:
`harm_𝒞(f) = (I - L₁ L₁⁺) f`. -/
theorem harmProj_eq_moorePenrose (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    C.harmProj f = f - C.hodgeLaplacian1Lin (C.hodgeLaplacian1Lin.moorePenroseInverse f) := by
  rw [comp_moorePenroseInverse_eq_starProjection]
  have hmem : f - (LinearMap.range C.hodgeLaplacian1Lin).starProjection f ∈ C.harmSubspace := by
    rw [C.harmSubspace_eq_orthogonal, ← C.range_hodgeLaplacian1Lin]
    exact Submodule.sub_starProjection_mem_orthogonal f
  have horth : f - (f - (LinearMap.range C.hodgeLaplacian1Lin).starProjection f) ∈
      C.harmSubspaceᗮ := by
    rw [sub_sub_cancel, C.harmSubspace_eq_orthogonal, Submodule.orthogonal_orthogonal,
      ← C.range_hodgeLaplacian1Lin]
    exact Submodule.starProjection_apply_mem _ f
  exact (eq_starProjection_of_mem_of_sub_mem_orthogonal C.harmSubspace hmem horth).symm

/-- `Im(L₁^{low}) = Im(B₁ᵀ)` (`main.tex:207`). -/
theorem range_hodgeLaplacian1LowLin (O : EdgeOrientation G) :
    LinearMap.range (hodgeLaplacian1LowLin O) = gradSubspace O := by
  have hker : LinearMap.ker (hodgeLaplacian1LowLin O) = (gradSubspace O)ᗮ := by
    ext f
    rw [LinearMap.mem_ker, ← mem_ker_boundaryLin1_iff_mem_gradSubspace_orthogonal]
    constructor
    · intro hf
      have h0 : ⟪f, hodgeLaplacian1LowLin O f⟫_ℝ = 0 := by rw [hf, inner_zero_right]
      simp only [hodgeLaplacian1LowLin, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · intro hf
      simp [hodgeLaplacian1LowLin, hf]
  have horth : (LinearMap.range (hodgeLaplacian1LowLin O))ᗮ =
      LinearMap.ker (hodgeLaplacian1LowLin O) := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro hx
      refine ext_inner_left ℝ fun y ↦ ?_
      rw [inner_zero_right, ← isSymmetric_hodgeLaplacian1LowLin O y x]
      exact hx _ ⟨y, rfl⟩
    · rintro hx _ ⟨y, rfl⟩
      rw [isSymmetric_hodgeLaplacian1LowLin O y x, hx, inner_zero_right]
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (hodgeLaplacian1LowLin O)), horth, hker,
    Submodule.orthogonal_orthogonal]

/-- `Im(L₁^{up}) = Im(B₂)` (`main.tex:207`). -/
theorem range_hodgeLaplacian1UpLin (C : CellComplex2 G O) :
    LinearMap.range C.hodgeLaplacian1UpLin = C.curlSubspace := by
  have hker : LinearMap.ker C.hodgeLaplacian1UpLin = C.curlSubspaceᗮ := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    constructor
    · rintro hf _ ⟨η, rfl⟩
      have h0 : ⟪f, C.hodgeLaplacian1UpLin f⟫_ℝ = 0 := by rw [hf, inner_zero_right]
      change ⟪f, C.boundaryLin2 (C.boundaryLin2.adjoint f)⟫_ℝ = 0 at h0
      rw [← LinearMap.adjoint_inner_left C.boundaryLin2, real_inner_self_eq_norm_sq] at h0
      have h2 : C.boundaryLin2.adjoint f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rw [← LinearMap.adjoint_inner_right, h2, inner_zero_right]
    · intro hf
      have h2 : C.boundaryLin2.adjoint f = 0 := by
        refine ext_inner_left ℝ fun η ↦ ?_
        rw [inner_zero_right, LinearMap.adjoint_inner_right]
        exact hf _ ⟨η, rfl⟩
      simp [hodgeLaplacian1UpLin, h2]
  have horth : (LinearMap.range C.hodgeLaplacian1UpLin)ᗮ =
      LinearMap.ker C.hodgeLaplacian1UpLin := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro hx
      refine ext_inner_left ℝ fun y ↦ ?_
      rw [inner_zero_right, ← C.isSymmetric_hodgeLaplacian1UpLin y x]
      exact hx _ ⟨y, rfl⟩
    · rintro hx _ ⟨y, rfl⟩
      rw [C.isSymmetric_hodgeLaplacian1UpLin y x, hx, inner_zero_right]
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range C.hodgeLaplacian1UpLin), horth, hker,
    Submodule.orthogonal_orthogonal]

/-- **Spectral spanning of the Hodge subspaces (`main.tex:206-207`)**: `L₁^{low}` and `L₁^{up}`
each admit an orthonormal eigenbasis whose nonzero-eigenvalue eigenvectors span the gradient and
curl subspaces respectively, and `L₁` admits an orthonormal eigenbasis whose zero-eigenvalue
eigenvectors span the harmonic subspace. -/
theorem exists_hodge_eigenbases (C : CellComplex2 G O) :
    let n := Module.finrank ℝ (EuclideanSpace ℝ G.edgeSet)
    (∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ G.edgeSet)) (μ : Fin n → ℝ),
      (∀ i, hodgeLaplacian1LowLin O (b i) = μ i • b i) ∧
      Submodule.span ℝ {v | ∃ i, μ i ≠ 0 ∧ v = b i} = gradSubspace O) ∧
    (∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ G.edgeSet)) (μ : Fin n → ℝ),
      (∀ i, C.hodgeLaplacian1UpLin (b i) = μ i • b i) ∧
      Submodule.span ℝ {v | ∃ i, μ i ≠ 0 ∧ v = b i} = C.curlSubspace) ∧
    (∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ G.edgeSet)) (μ : Fin n → ℝ),
      (∀ i, C.hodgeLaplacian1Lin (b i) = μ i • b i) ∧
      Submodule.span ℝ {v | ∃ i, μ i = 0 ∧ v = b i} = C.harmSubspace) := by
  intro n
  have hspan_range : ∀ (T : EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet)
      (hT : T.IsSymmetric),
      ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ G.edgeSet)) (μ : Fin n → ℝ),
        (∀ i, T (b i) = μ i • b i) ∧
        Submodule.span ℝ {v | ∃ i, μ i ≠ 0 ∧ v = b i} = LinearMap.range T := by
    intro T hT
    set b := hT.eigenvectorBasis (n := n) rfl
    set μ := hT.eigenvalues (n := n) rfl
    have heig : ∀ i, T (b i) = μ i • b i := fun i ↦ hT.apply_eigenvectorBasis rfl i
    refine ⟨b, μ, heig, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro v ⟨i, hμ, rfl⟩
      refine ⟨(μ i)⁻¹ • b i, ?_⟩
      rw [map_smul, heig i, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    · rintro _ ⟨x, rfl⟩
      rw [← b.sum_repr' x, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, heig i]
      by_cases hμ : μ i = 0
      · rw [hμ, zero_smul, smul_zero]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, hμ, rfl⟩))
  have hspan_ker : ∀ (T : EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet)
      (hT : T.IsSymmetric),
      ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ G.edgeSet)) (μ : Fin n → ℝ),
        (∀ i, T (b i) = μ i • b i) ∧
        Submodule.span ℝ {v | ∃ i, μ i = 0 ∧ v = b i} = LinearMap.ker T := by
    intro T hT
    set b := hT.eigenvectorBasis (n := n) rfl
    set μ := hT.eigenvalues (n := n) rfl
    have heig : ∀ i, T (b i) = μ i • b i := fun i ↦ hT.apply_eigenvectorBasis rfl i
    refine ⟨b, μ, heig, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro v ⟨i, hμ, rfl⟩
      change T (b i) = 0
      rw [heig i, hμ, zero_smul]
    · intro x hx
      rw [← b.sum_repr' x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hμ : μ i = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hμ, rfl⟩)
      · have hrepr : b.repr x i = 0 := by
          have h0 : b.repr (T x) i = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero, PiLp.zero_apply]
          have heq := hT.eigenvectorBasis_apply_self_apply rfl x i
          change b.repr (T x) i = μ i * b.repr x i at heq
          rw [heq] at h0
          exact (mul_eq_zero.mp h0).resolve_left hμ
        have hinner : ⟪b i, x⟫_ℝ = 0 := by
          simpa [b.repr_apply_apply] using hrepr
        rw [hinner, zero_smul]
        exact Submodule.zero_mem _
  refine ⟨?_, ?_, ?_⟩
  · simpa only [range_hodgeLaplacian1LowLin] using
      hspan_range (hodgeLaplacian1LowLin O) (isSymmetric_hodgeLaplacian1LowLin O)
  · simpa only [C.range_hodgeLaplacian1UpLin] using
      hspan_range C.hodgeLaplacian1UpLin C.isSymmetric_hodgeLaplacian1UpLin
  · simpa only [harmSubspace] using
      hspan_ker C.hodgeLaplacian1Lin C.isSymmetric_hodgeLaplacian1Lin

/-- Projecting out the gradient component leaves the harmonic projection unchanged
(`main.tex:224`). -/
theorem harmProj_sub_gradProj (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet) :
    C.harmProj (f - gradProj O f) = C.harmProj f := by
  rw [map_sub]
  have hmem : gradProj O f ∈ C.harmSubspaceᗮ := by
    rw [C.harmSubspace_eq_orthogonal, Submodule.orthogonal_orthogonal]
    exact Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ f)
  have hzero : C.harmProj (gradProj O f) = 0 :=
    starProjection_eq_zero_of_mem_orthogonal C.harmSubspace hmem
  rw [hzero, sub_zero]

/-- On a gradient-free flow (`B₁ f = 0`), `harm_𝒞(f) = f - curl_𝒞(f)`. -/
theorem harmProj_eq_sub_curlProj_of_gradFree (C : CellComplex2 G O)
    {f : EuclideanSpace ℝ G.edgeSet} (hf : boundaryLin1 O f = 0) :
    C.harmProj f = f - C.curlProj f := by
  have horth : f ∈ (gradSubspace O)ᗮ :=
    (mem_ker_boundaryLin1_iff_mem_gradSubspace_orthogonal O f).mp hf
  have hgrad : gradProj O f = 0 :=
    starProjection_eq_zero_of_mem_orthogonal (gradSubspace O) horth
  have hdec := C.hodge_decomposition f
  rw [hgrad, zero_add] at hdec
  exact eq_sub_of_add_eq' hdec.symm

/-- **Least-squares upper bound**: for any flow `f` and any 2-cell coefficient vector `ξ`,
`‖harm_𝒞(f)‖² ≤ ‖f - B₂ ξ‖²`. -/
theorem norm_harmProj_sq_le (C : CellComplex2 G O) (f : EuclideanSpace ℝ G.edgeSet)
    (ξ : EuclideanSpace ℝ (Fin C.cells.length)) :
    ‖C.harmProj f‖ ^ 2 ≤ ‖f - C.boundaryLin2 ξ‖ ^ 2 := by
  have horth : ⟪C.harmProj f, f - C.harmProj f - C.boundaryLin2 ξ⟫_ℝ = 0 := by
    have h1 : f - C.harmProj f ∈ C.harmSubspaceᗮ :=
      Submodule.sub_starProjection_mem_orthogonal f
    have h2 : C.boundaryLin2 ξ ∈ C.harmSubspaceᗮ := by
      rw [C.harmSubspace_eq_orthogonal, Submodule.orthogonal_orthogonal]
      exact Submodule.mem_sup_right ⟨ξ, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ f)
      (Submodule.sub_mem _ h1 h2)
  have hsplit : f - C.boundaryLin2 ξ =
      C.harmProj f + (f - C.harmProj f - C.boundaryLin2 ξ) := by
    abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖f - C.harmProj f - C.boundaryLin2 ξ‖]

/-- **Least-squares attainment**: for any gradient-free flow `f`, there exists `ξ` with
`‖harm_𝒞(f)‖² = ‖f - B₂ ξ‖²`. -/
theorem exists_coeff_norm_harmProj_sq_eq (C : CellComplex2 G O)
    {f : EuclideanSpace ℝ G.edgeSet} (hf : boundaryLin1 O f = 0) :
    ∃ ξ : EuclideanSpace ℝ (Fin C.cells.length),
      ‖C.harmProj f‖ ^ 2 = ‖f - C.boundaryLin2 ξ‖ ^ 2 := by
  refine ⟨C.boundaryLin2.moorePenroseInverse f, ?_⟩
  rw [← C.curlProj_eq_moorePenrose f, C.harmProj_eq_sub_curlProj_of_gradFree hf]

/-- Exact infimum characterization for gradient-free flows:
`‖harm_𝒞(f)‖² = inf_ξ ‖f - B₂ ξ‖²` (`main.tex:228-235`). -/
theorem norm_harmProj_sq_eq_sInf (C : CellComplex2 G O)
    {f : EuclideanSpace ℝ G.edgeSet} (hf : boundaryLin1 O f = 0) :
    ‖C.harmProj f‖ ^ 2 = sInf {r : ℝ |
      ∃ ξ : EuclideanSpace ℝ (Fin C.cells.length), r = ‖f - C.boundaryLin2 ξ‖ ^ 2} := by
  obtain ⟨ξ₀, hξ₀⟩ := C.exists_coeff_norm_harmProj_sq_eq hf
  symm
  refine IsLeast.csInf_eq ⟨⟨ξ₀, hξ₀⟩, ?_⟩
  rintro r ⟨ξ, rfl⟩
  exact C.norm_harmProj_sq_le f ξ

/-- On the 1-skeleton (`𝒞₂ = ∅`), `harm_𝒞(f) = f` for every gradient-free flow `f`. -/
theorem harmProj_skeleton_of_gradFree (O : EdgeOrientation G)
    {f : EuclideanSpace ℝ G.edgeSet} (hf : boundaryLin1 O f = 0) :
    (skeleton G O).harmProj f = f := by
  rw [(skeleton G O).harmProj_eq_sub_curlProj_of_gradFree hf]
  have hcurl : (skeleton G O).curlProj f = 0 := by
    have hmem : (skeleton G O).curlProj f ∈ (skeleton G O).curlSubspace :=
      Submodule.starProjection_apply_mem _ f
    rcases hmem with ⟨ξ, hξ⟩
    have hξ0 : ξ = 0 := by
      ext i
      exact Fin.elim0 i
    rw [hξ0, map_zero] at hξ
    exact hξ.symm
  rw [hcurl, sub_zero]

/-- Adding 2-cells monotonically decreases the harmonic projection norm. -/
theorem norm_harmProj_le_of_subset {C₁ C₂ : CellComplex2 G O}
    (hsub : C₁.curlSubspace ≤ C₂.curlSubspace) (f : EuclideanSpace ℝ G.edgeSet) :
    ‖C₂.harmProj f‖ ≤ ‖C₁.harmProj f‖ := by
  have hharm : C₂.harmSubspace ≤ C₁.harmSubspace := by
    rw [C₁.harmSubspace_eq_orthogonal, C₂.harmSubspace_eq_orthogonal]
    exact Submodule.orthogonal_le (sup_le_sup_left hsub _)
  have hsplit : C₁.harmProj f = C₂.harmProj f + (C₁.harmProj f - C₂.harmProj f) := by abel
  have hdiff : C₁.harmProj f - C₂.harmProj f ∈ C₂.harmSubspaceᗮ := by
    have h1 : f - C₂.harmProj f ∈ C₂.harmSubspaceᗮ := Submodule.sub_starProjection_mem_orthogonal f
    have h2 : f - C₁.harmProj f ∈ C₂.harmSubspaceᗮ :=
      Submodule.orthogonal_le hharm (Submodule.sub_starProjection_mem_orthogonal f)
    have h3 := Submodule.sub_mem _ h1 h2
    simpa [sub_sub_sub_cancel_left] using h3
  have horth : ⟪C₂.harmProj f, C₁.harmProj f - C₂.harmProj f⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ f) hdiff
  have hsq : ‖C₂.harmProj f‖ ^ 2 ≤ ‖C₁.harmProj f‖ ^ 2 := by
    conv_rhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖C₁.harmProj f - C₂.harmProj f‖]
  nlinarith [norm_nonneg (C₁.harmProj f), norm_nonneg (C₂.harmProj f)]

/-- Reorienting edges preserves the harmonic projection norm (`main.tex:162, 582`). -/
theorem norm_harmProj_reorient (O₁ O₂ : EdgeOrientation G) (C : CellComplex2 G O₁)
    (f : EuclideanSpace ℝ G.edgeSet) :
    ‖(C.reorient O₂).harmProj (reorientFlow O₁ O₂ f)‖ = ‖C.harmProj f‖ := by
  let U := reorientFlow O₁ O₂
  have hmap : ∀ g : EuclideanSpace ℝ G.edgeSet,
      g ∈ C.harmSubspace ↔ U g ∈ (C.reorient O₂).harmSubspace := by
    intro g
    rw [C.harmSubspace_eq_orthogonal, (C.reorient O₂).harmSubspace_eq_orthogonal,
      Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    have hgrad : ∀ ϕ : EuclideanSpace ℝ V,
        U ((boundaryLin1 O₁).adjoint ϕ) = (boundaryLin1 O₂).adjoint ϕ := by
      intro ϕ
      refine ext_inner_right ℝ fun y ↦ ?_
      rw [LinearMap.adjoint_inner_left]
      have hU : ⟪U ((boundaryLin1 O₁).adjoint ϕ), y⟫_ℝ =
          ⟪(boundaryLin1 O₁).adjoint ϕ, U.symm y⟫_ℝ := by
        simpa [U.apply_symm_apply] using
          U.inner_map_map ((boundaryLin1 O₁).adjoint ϕ) (U.symm y)
      rw [hU, LinearMap.adjoint_inner_left]
      have hB : boundaryLin1 O₁ (U.symm y) = boundaryLin1 O₂ y := by
        have hsymm := boundaryLin1_reorient O₁ O₂ (U.symm y)
        simpa [U, U.apply_symm_apply] using hsymm.symm
      rw [hB]
    constructor
    · intro hg w hw
      rcases Submodule.mem_sup.mp hw with ⟨x, ⟨ϕ, rfl⟩, y, ⟨η, rfl⟩, rfl⟩
      rw [← hgrad ϕ, C.boundaryLin2_reorient O₁ O₂ η, ← map_add, U.inner_map_map]
      exact hg _ (Submodule.add_mem _ (Submodule.mem_sup_left ⟨ϕ, rfl⟩)
        (Submodule.mem_sup_right ⟨η, rfl⟩))
    · intro hg w hw
      rcases Submodule.mem_sup.mp hw with ⟨x, ⟨ϕ, rfl⟩, y, ⟨η, rfl⟩, rfl⟩
      rw [← U.inner_map_map, map_add, hgrad ϕ, ← C.boundaryLin2_reorient O₁ O₂ η]
      exact hg _ (Submodule.add_mem _ (Submodule.mem_sup_left ⟨ϕ, rfl⟩)
        (Submodule.mem_sup_right ⟨η, rfl⟩))
  have hproj : (C.reorient O₂).harmProj (U f) = U (C.harmProj f) := by
    have hmem : U (C.harmProj f) ∈ (C.reorient O₂).harmSubspace :=
      (hmap (C.harmProj f)).mp (Submodule.starProjection_apply_mem _ f)
    have horth : U f - U (C.harmProj f) ∈ (C.reorient O₂).harmSubspaceᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw' : U.symm w ∈ C.harmSubspace := by
        rw [hmap]
        simpa [U.apply_symm_apply] using hw
      rw [← map_sub, ← U.apply_symm_apply w, U.inner_map_map]
      exact Submodule.inner_right_of_mem_orthogonal hw'
        (Submodule.sub_starProjection_mem_orthogonal f)
    exact (eq_starProjection_of_mem_of_sub_mem_orthogonal (C.reorient O₂).harmSubspace
      hmem horth).symm
  rw [hproj, U.norm_map]

end HodgeDecomposition

end CellComplex2

end Papers.arxiv_2309_01632
