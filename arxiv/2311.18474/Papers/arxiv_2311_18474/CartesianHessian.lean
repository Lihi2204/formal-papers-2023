module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.SphericalCoordinates

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Cartesian Hessian of the Discrete Conformal Energy: Sparsity, Entries, and Null Space

This module proves that $L_1 - L_2$ is the exact Cartesian second Fréchet derivative of $E_C(f)$,
establishes vertex-gradient support bounds and sparsity of $L_2$, derives closed-form off-diagonal
and diagonal block entries via triangle area gradients and edge differences, and proves symmetry,
zero row/column sums, translational null-space containment, and radial scale-invariance of $L_2$.

## Main declarations

* `cartesianGradVec`, `fderiv_discreteConformalEnergy_eq_sum_cartesianGradVec`,
  `cotLaplacianCoordCLM`, `cartesianHessianCLM`, `hasFDerivAt_cotLaplacian_coord`,
  `hasFDerivAt_cartesianGradVec`: stacked Cartesian gradient and second derivative $L_1 - L_2$.
* `cotWeightGrad_eq_zero_of_notMem_edges`, `cotWeightGrad_eq_zero_of_notMem_support`,
  `cotWeight_support_subset_closedNeighborhood`, `cartesianL2Block_eq_zero_of_not_adj`,
  `cartesianHessianL2_eq_zero_of_not_adj`, `cartesianHessian_eq_zero_of_not_adj`,
  `octahedronSurface`, `regularSphericalOctahedron`, `rotatedRegularSphericalTetrahedron`,
  `exists_adj_cotLaplacian_ne_zero_cartesianL2Block_eq_zero`: support, sparsity, and witnesses.
* `cartesianL2Block_offDiag_cotGrad`, `cartesianL2Block_offDiag_eq`, `faceCornerL2Diag`,
  `faceDiagTerm`, `cartesianL2Block_diag_eq`, `neighborEdgePairs`, `IsFlagAtVertex`,
  `cartesianL2Block_diag_eq_sum_neighborEdgePairs`: off-diagonal and diagonal $L_2$ entry formulas.
* `cartesianHessianL2_isSymm`, `cartesianHessian_isSymm`, `sum_row_cartesianL2Block_eq_zero`,
  `sum_col_cartesianL2Block_eq_zero`, `cartesianTransVec`, `linearIndependent_cartesianTransVec`,
  `cartesianHessian_mulVec_cartesianTransVec`, `cartesianHessianL2_mulVec_self`, `tetRadialVec`,
  `tetRadialVec_notMem_span_cartesianTransVec`: symmetry, row/column sums, and null space.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 3 (`\label{sec:Hessian}`, lines 376–576):
* `\label{eq:L1L2}`, line 452: `cartesianGradVec`, `hasFDerivAt_cotLaplacian_coord`,
  `hasFDerivAt_cartesianGradVec`.
* Lemma 2 (`\label{lemma:sparsity}`), `\label{eq:Sij0}`, `\label{eq:Sij}`, `\label{eq:Sjj}`, line
  434: `cotWeightGrad_eq_zero_of_notMem_edges`, `cotWeightGrad_eq_zero_of_notMem_support`,
  `cotWeight_support_subset_closedNeighborhood`, `cartesianL2Block_eq_zero_of_not_adj`,
  `cartesianHessian_eq_zero_of_not_adj`, `octahedronSurface`,
  `exists_adj_cotLaplacian_ne_zero_cartesianL2Block_eq_zero`.
* `\label{eq:nxLyij}`, `\label{eq:bajni}`, `\label{eq:bajei}`: `cartesianL2Block_offDiag_cotGrad`,
  `cartesianL2Block_offDiag_eq`, `cartesianL2Block_diag_eq`,
  `cartesianL2Block_diag_eq_sum_neighborEdgePairs`.
* Unlabelled theorem at lines 551–575: `cartesianHessianL2_isSymm`, `cartesianHessian_isSymm`,
  `sum_row_cartesianL2Block_eq_zero`, `sum_col_cartesianL2Block_eq_zero`, `cartesianTransVec`,
  `linearIndependent_cartesianTransVec`, `cartesianHessian_mulVec_cartesianTransVec`,
  `cartesianHessianL2_mulVec_self`, `tetRadialVec_notMem_span_cartesianTransVec`.

## Formalization notes

* Line 434: non-adjacent entries of each coordinate subblock of $L_2$ vanish, whereas an adjacent
  entry can vanish numerically (`exists_adj_cotLaplacian_ne_zero_cartesianL2Block_eq_zero`).
* Lines 535–538: indexing the diagonal sum at $i$ by neighbor-edge pairs $\{j, k\}$ matches
  `T.facesAt i` under `IsFlagAtVertex`.
* Lines 551–553: radial 0-homogeneity gives $L_2 \mathbf{f} = \mathbf{0}$
  (`cartesianHessianL2_mulVec_self`), yielding a 4th independent null vector of $L_1 - L_2$ when
  $D(f)\mathbf{f} = \mathbf{0}$ (`tetRadialVec_notMem_span_cartesianTransVec`).
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal
open scoped InnerProductSpace Matrix RealInnerProductSpace

private noncomputable def evalVertexCoordCLM {V : Type*} (b : Fin 3) (j : V) :
    (V → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj b).comp (ContinuousLinearMap.proj j)
@[simp] private lemma evalVertexCoordCLM_apply {V : Type*} (b : Fin 3) (j : V)
    (df : V → EuclideanSpace ℝ (Fin 3)) : evalVertexCoordCLM b j df = df j b := rfl

private lemma mul_sum_inner_cotWeightGrad {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (f df : V → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) (i ℓ : V) :
    (f i a - f ℓ a) * (∑ j : V, ⟪cotWeightGrad T f i ℓ j, df j⟫_ℝ) =
      ∑ b : Fin 3, ∑ j : V, (f i a - f ℓ a) * cotWeightGrad T f i ℓ j b * df j b := by
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section SecondDerivative
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Stacked $3|V|$-dimensional Cartesian gradient vector of $E_C(f)$, indexed by `Fin 3 × V`. -/
noncomputable def cartesianGradVec (T : TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) : Fin 3 × V → ℝ :=
  fun p ↦ (diffLaplacian T v f *ᵥ fun j ↦ f j p.1) p.2
lemma cartesianGradVec_def (T : TriangulatedSurface V) (v f : V → EuclideanSpace ℝ (Fin 3)) :
    cartesianGradVec T v f = fun p ↦ (diffLaplacian T v f *ᵥ fun j ↦ f j p.1) p.2 := by rfl
@[simp, grind =] lemma cartesianGradVec_apply (T : TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (p : Fin 3 × V) :
    cartesianGradVec T v f p = (diffLaplacian T v f *ᵥ fun j ↦ f j p.1) p.2 := by rfl

/-- Pairing `cartesianGradVec T v f` with coordinate perturbations matches `vertexGradCLM`. -/
theorem sum_cartesianGradVec_mul_eq_vertexGradCLM (T : TriangulatedSurface V)
    (v f df : V → EuclideanSpace ℝ (Fin 3)) :
    (∑ p : Fin 3 × V, cartesianGradVec T v f p * df p.2 p.1) =
      vertexGradCLM (fun i ↦ ∑ j : V, diffLaplacian T v f i j • f j) df := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, vertexGradCLM_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [PiLp.inner_apply, cartesianGradVec_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp; ring

/-- Fréchet derivative of `discreteConformalEnergy` as a pairing with `cartesianGradVec T v f`. -/
theorem fderiv_discreteConformalEnergy_eq_sum_cartesianGradVec (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) (df : V → EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (discreteConformalEnergy T v) f df =
      ∑ p : Fin 3 × V, cartesianGradVec T v f p * df p.2 p.1 := by
  rw [(hasFDerivAt_discreteConformalEnergy T v hf).fderiv,
    sum_cartesianGradVec_mul_eq_vertexGradCLM]

/-- Continuous linear map for the Fréchet derivative of `g ↦ (cotLaplacian T g *ᵥ (· a)) i`. -/
noncomputable def cotLaplacianCoordCLM (T : TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) (i : V) :
    (V → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (∑ j : V, cotLaplacian T f i j • evalVertexCoordCLM a j) +
    ∑ b : Fin 3, ∑ j : V, cartesianL2Block T f a b i j • evalVertexCoordCLM b j
@[simp] lemma cotLaplacianCoordCLM_apply (T : TriangulatedSurface V)
    (f df : V → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) (i : V) :
    cotLaplacianCoordCLM T f a i df = (cotLaplacian T f *ᵥ fun j ↦ df j a) i +
      ∑ b : Fin 3, ∑ j : V, cartesianL2Block T f a b i j * df j b := by
  simp [cotLaplacianCoordCLM, Matrix.mulVec, dotProduct]

private lemma cotLaplacian_mulVec_neighbor (T : TriangulatedSurface V)
    (g : V → EuclideanSpace ℝ (Fin 3)) (x : V → ℝ) (i : V) : (cotLaplacian T g *ᵥ x) i =
      ∑ ℓ ∈ T.graph.neighborFinset i, cotWeight T g i ℓ * (x i - x ℓ) := by
  rw [cotLaplacian_mulVec_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ ?_).symm
  rw [SimpleGraph.mem_neighborFinset, T.graph_adj_iff] at hℓ
  rw [cotWeight_eq_zero_of_notMem T g hℓ, zero_mul]

/-- Fréchet derivative of `g ↦ (cotLaplacian T g *ᵥ fun j ↦ g j a) i` at non-degenerate `f`. -/
theorem hasFDerivAt_cotLaplacian_coord (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) (a : Fin 3) (i : V) :
    HasFDerivAt (fun g : V → EuclideanSpace ℝ (Fin 3) ↦ (cotLaplacian T g *ᵥ fun j ↦ g j a) i)
      (cotLaplacianCoordCLM T f a i) f := by
  rw [funext fun g ↦ cotLaplacian_mulVec_neighbor T g (fun j ↦ g j a) i]
  have hterm : ∀ ℓ ∈ T.graph.neighborFinset i,
      HasFDerivAt (fun g : V → EuclideanSpace ℝ (Fin 3) ↦ cotWeight T g i ℓ * (g i a - g ℓ a))
        (cotWeight T f i ℓ • (evalVertexCoordCLM a i - evalVertexCoordCLM a ℓ) +
          (f i a - f ℓ a) • vertexGradCLM (cotWeightGrad T f i ℓ)) f := fun ℓ _ ↦ by
    have hd := ((evalVertexCoordCLM a i).hasFDerivAt (x := f)).sub
      ((evalVertexCoordCLM a ℓ).hasFDerivAt (x := f))
    exact ((hasFDerivAt_cotWeight T hf i ℓ).mul hd).congr_fderiv (by ext df; simp [smul_eq_mul])
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_; ext df
  simp only [sum_apply, add_apply, smul_apply, sub_apply, evalVertexCoordCLM_apply,
    vertexGradCLM_apply, smul_eq_mul, Finset.sum_add_distrib, cotLaplacianCoordCLM_apply,
    cotLaplacian_mulVec_neighbor, cartesianL2Block_apply, mul_sum_inner_cotWeightGrad]
  congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]

/-- Continuous linear map realizing the action of `cartesianHessian T v f` ($L_1 - L_2$). -/
noncomputable def cartesianHessianCLM (T : TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    (V → EuclideanSpace ℝ (Fin 3)) →L[ℝ] (Fin 3 × V → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    (∑ j : V, cotLaplacian T v p.2 j • evalVertexCoordCLM p.1 j) - cotLaplacianCoordCLM T f p.1 p.2
@[simp] lemma cartesianHessianCLM_apply (T : TriangulatedSurface V)
    (v f df : V → EuclideanSpace ℝ (Fin 3)) :
    cartesianHessianCLM T v f df = cartesianHessian T v f *ᵥ fun q ↦ df q.2 q.1 := by
  ext ⟨a, i⟩
  simp only [cartesianHessianCLM, ContinuousLinearMap.pi_apply, sub_apply, sum_apply, smul_apply,
    evalVertexCoordCLM_apply, smul_eq_mul, cotLaplacianCoordCLM_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, cartesianHessian_apply, cartesianHessianL1_apply,
    cartesianHessianL2_apply, sub_mul, Finset.sum_sub_distrib]
  have hL1 : (∑ c : Fin 3, ∑ j : V, (if a = c then diffLaplacian T v f i j else 0) * df j c) =
      ∑ j : V, diffLaplacian T v f i j * df j a := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun c _ hca ↦ by simp [Ne.symm hca]]; simp
  rw [hL1, diffLaplacian_def]; simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

/-- Exact Cartesian second derivative: the Fréchet derivative of `cartesianGradVec T v` at `f`. -/
theorem hasFDerivAt_cartesianGradVec (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) :
    HasFDerivAt (cartesianGradVec T v) (cartesianHessianCLM T v f) f := by
  refine hasFDerivAt_pi.mpr fun p ↦ ?_
  rw [show (fun g : V → EuclideanSpace ℝ (Fin 3) ↦ cartesianGradVec T v g p) =
      fun g ↦ (∑ j : V, cotLaplacian T v p.2 j * g j p.1) -
        (cotLaplacian T g *ᵥ fun j ↦ g j p.1) p.2 by
    ext g; simp [cartesianGradVec_apply, diffLaplacian_def, Matrix.mulVec, dotProduct, sub_mul,
      Finset.sum_sub_distrib]]
  exact (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    ((evalVertexCoordCLM p.1 j).hasFDerivAt (x := f)).const_mul (cotLaplacian T v p.2 j)).sub
      (hasFDerivAt_cotLaplacian_coord T hf p.1 p.2)

end SecondDerivative

section Sparsity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Non-edge support bound: if `s(i, ℓ) ∉ T.edges`, then `cotWeightGrad T f i ℓ j = 0`. -/
theorem cotWeightGrad_eq_zero_of_notMem_edges (T : TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {i ℓ : V} (h : s(i, ℓ) ∉ T.edges) (j : V) :
    cotWeightGrad T f i ℓ j = 0 := cotWeightGrad_of_notMem T f h j

/-- Edge support bound: if `j ∉ {i, ℓ} ∪ T.oppositeVerts i ℓ`, then `cotWeightGrad` vanishes. -/
theorem cotWeightGrad_eq_zero_of_notMem_support (T : TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {i ℓ j : V}
    (hj : j ∉ ({i, ℓ} : Finset V) ∪ T.oppositeVerts i ℓ) : cotWeightGrad T f i ℓ j = 0 := by
  rw [cotWeightGrad_def]; split_ifs with he
  · exact Finset.sum_eq_zero fun k hk ↦ by
      simp [triCotOppVertexGrad_apply, show j ≠ i from fun h ↦ hj (by simp [h]),
        show j ≠ ℓ from fun h ↦ hj (by simp [h]),
        show j ≠ k from fun h ↦ hj (Finset.mem_union_right _ (h ▸ hk))]
  · rfl

/-- Closed 1-ring containment `{i, ℓ} ∪ T.oppositeVerts i ℓ ⊆ insert i (T.graph.neighborFinset i)`.
-/
theorem cotWeight_support_subset_closedNeighborhood (T : TriangulatedSurface V)
    {i ℓ : V} (he : s(i, ℓ) ∈ T.edges) :
    ({i, ℓ} : Finset V) ∪ T.oppositeVerts i ℓ ⊆ insert i (T.graph.neighborFinset i) := by
  intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
  · rcases Finset.mem_insert.mp hx1 with rfl | hx1
    · exact Finset.mem_insert_self x _
    · rw [Finset.mem_singleton.mp hx1]
      exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset T.graph i ℓ).mpr
        ((T.graph_adj_iff i ℓ).mpr he))
  · rw [TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion] at hx2
    obtain ⟨F, hFinc, hxF⟩ := hx2; have hF := (T.mem_incidentFaces_iff s(i, ℓ) F).mp hFinc
    have hxi : x ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxF)
    exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset T.graph i x).mpr
      ((T.graph_adj_iff i x).mpr (T.edge_mem_of_face F hF.1 i (hF.2 i (Sym2.mem_mk_left i ℓ)) x
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxF)) hxi.symm)))

/-- Structural sparsity of $L_2$: if `i ≠ j` and `s(i, j) ∉ T.edges`, `cartesianL2Block = 0`. -/
theorem cartesianL2Block_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) {i j : V}
    (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) : cartesianL2Block T f a b i j = 0 := by
  rw [cartesianL2Block_apply]; refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  have he := (T.graph_adj_iff i ℓ).mp ((SimpleGraph.mem_neighborFinset T.graph i ℓ).mp hℓ)
  have hj_nbhd : j ∉ insert i (T.graph.neighborFinset i) := by
    simp [hij.symm, SimpleGraph.mem_neighborFinset, hnadj]
  rw [cotWeightGrad_eq_zero_of_notMem_support T f
    (fun h ↦ hj_nbhd (cotWeight_support_subset_closedNeighborhood T he h))]; simp

/-- Off-diagonal non-edge entries of `cartesianHessianL2` vanish across all coordinate pairs. -/
theorem cartesianHessianL2_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) {i j : V}
    (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) : cartesianHessianL2 T f (a, i) (b, j) = 0 :=
  cartesianL2Block_eq_zero_of_not_adj T f a b hij hnadj

/-- Off-diagonal non-edge entries of the full Cartesian Hessian $L_1 - L_2$ vanish. -/
theorem cartesianHessian_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) {i j : V}
    (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) : cartesianHessian T v f (a, i) (b, j) = 0 := by
  rw [cartesianHessian_apply, cartesianHessianL1_apply,
    cartesianHessianL2_eq_zero_of_not_adj T f a b hij hnadj, sub_zero]
  split_ifs
  · exact diffLaplacian_apply_not_edge T v f hij hnadj
  · rfl

end Sparsity

section BlockEntries

private lemma inner_single_one (w : EuclideanSpace ℝ (Fin 3)) (c : Fin 3) :
    ⟪w, EuclideanSpace.single c (1 : ℝ)⟫_ℝ = w c := by rw [PiLp.inner_apply]; fin_cases c <;> simp

private lemma eq_of_innerSL_eq {u v : EuclideanSpace ℝ (Fin 3)} (h : innerSL ℝ u = innerSL ℝ v) :
    u = v := by
  refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_); rw [inner_sub_left]
  simpa [innerSL_apply_apply] using sub_eq_zero.mpr (DFunLike.congr_fun h (u - v))

private lemma triCotOppGradK_swap {p_i p_k p_j : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_k p_j) :
    triCotOppGradK p_i p_k p_j = triCotOppGradK p_k p_i p_j := by
  have hnd' := (isNonDegenerateTri_swap_left _ _ _).mpr hnd
  exact eq_of_innerSL_eq ((hasFDerivAt_triCotOpp_third hnd).unique
    ((hasFDerivAt_triCotOpp_third hnd').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ triCotOpp_swap p_k p_i x)))

private lemma triCotOppGradI_swap_mid_right {p_i p_k p_j : EuclideanSpace ℝ (Fin 3)}
    (hnd : IsNonDegenerateTri p_i p_k p_j) :
    triCotOppGradI p_i p_k p_j = triCotOppGradJ p_k p_i p_j := by
  have hnd' := (isNonDegenerateTri_swap_left _ _ _).mpr hnd
  exact eq_of_innerSL_eq ((hasFDerivAt_triCotOpp_first hnd).unique
    ((hasFDerivAt_triCotOpp_second hnd').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ triCotOpp_swap p_k x p_j)))

private lemma face_eq_triple_of_card3' {V : Type*} [DecidableEq V] {F : Finset V}
    (hcard : F.card = 3) {a b c : V} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) : F = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le (by grind) ?_).symm
  rw [hcard, Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm]

/-- Single-corner contribution at vertex `i` of triangle `(i, j, k)` to `cartesianL2Block`. -/
noncomputable def faceCornerL2Diag {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3)
    (i j k : V) : ℝ :=
  -(1 / (4 * triArea (f i) (f j) (f k))) *
    ((2 * triAreaGradI (f i) (f j) (f k) a) * (2 * triAreaGradI (f i) (f j) (f k) b) +
      (f j a - f k a) * (f j b - f k b))

/-- `faceCornerL2Diag` is symmetric in the two opposite vertices `j` and `k` of the face. -/
theorem faceCornerL2Diag_swap_right {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3)
    (i j k : V) : faceCornerL2Diag f a b i k j = faceCornerL2Diag f a b i j k := by
  simp only [faceCornerL2Diag, triArea_swap_right, triAreaGradI_swap_right]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_triple_of_incident_erase (T : TriangulatedSurface V) {i ℓ m : V} {F : Finset V}
    (hiℓ : i ≠ ℓ) (hF : F ∈ T.incidentFaces s(i, ℓ)) (hm : m ∈ (F.erase i).erase ℓ) :
    m ≠ i ∧ m ≠ ℓ ∧ F = {i, ℓ, m} ∧ F ∈ T.faces := by
  have hF' := (T.mem_incidentFaces_iff s(i, ℓ) F).mp hF
  have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
  have hmℓ := Finset.ne_of_mem_erase hm
  exact ⟨hmi, hmℓ, face_eq_triple_of_card3' (T.face_card F hF'.1) hiℓ hmi hmℓ
    (hF'.2 i (Sym2.mem_mk_left i ℓ)) (hF'.2 ℓ (Sym2.mem_mk_right i ℓ))
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)), hF'.1⟩

private lemma mem_oppositeVerts_iff_face (T : TriangulatedSurface V) {i j : V} (hij : i ≠ j)
    (k : V) : k ∈ T.oppositeVerts i j ↔ k ≠ i ∧ k ≠ j ∧ ({i, j, k} : Finset V) ∈ T.faces := by
  rw [TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion]
  refine ⟨fun ⟨F, hFi, hk⟩ ↦ ?_, fun ⟨hki, hkj, hF⟩ ↦ ⟨{i, j, k}, ?_, by grind⟩⟩
  · obtain ⟨hki, hkj, hFeq, hFm⟩ := eq_triple_of_incident_erase T hij hFi hk
    exact ⟨hki, hkj, hFeq ▸ hFm⟩
  · rw [T.mem_incidentFaces_iff]; exact ⟨hF, fun v hv ↦ by
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> grind⟩

private lemma erase_two_of_mem_facesAt (T : TriangulatedSurface V) {i : V} {F : Finset V}
    (hF : F ∈ T.facesAt i) :
    ∃ j k : V, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F.erase i = {j, k} ∧ F = {i, j, k} := by
  have hFmem := (T.mem_facesAt_iff i F).mp hF
  obtain ⟨j, k, hjk, her⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hFmem.2, T.face_card F hFmem.1])
  have hj_er : j ∈ F.erase i := her ▸ Finset.mem_insert_self j {k}
  have hk_er : k ∈ F.erase i := her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj_er).symm
  have hik : i ≠ k := (Finset.ne_of_mem_erase hk_er).symm
  exact ⟨j, k, hij, hik, hjk, her, face_eq_triple_of_card3' (T.face_card F hFmem.1)
    hij hik.symm hjk.symm hFmem.2 (Finset.mem_of_mem_erase hj_er) (Finset.mem_of_mem_erase hk_er)⟩

/-- Two-triangle cotangent-gradient decomposition of off-diagonal `cartesianL2Block` entries. -/
theorem cartesianL2Block_offDiag_cotGrad (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    (a b : Fin 3) {i j : V} (he : s(i, j) ∈ T.edges) :
    cartesianL2Block T f a b i j = ∑ k ∈ T.oppositeVerts i j, (1 / 2 : ℝ) *
      ((f i a - f j a) * triCotOppGradJ (f i) (f j) (f k) b -
        (f k a - f i a) * triCotOppGradK (f k) (f i) (f j) b) := by
  have hij : i ≠ j := T.ne_of_mem_edges he
  have hj_nbhd : j ∈ T.graph.neighborFinset i :=
    (SimpleGraph.mem_neighborFinset T.graph i j).mpr ((T.graph_adj_iff i j).mpr he)
  rw [cartesianL2Block_apply, ← Finset.add_sum_erase _ _ hj_nbhd]
  have h1 : (f i a - f j a) * cotWeightGrad T f i j j b = ∑ k ∈ T.oppositeVerts i j,
      (1 / 2 : ℝ) * ((f i a - f j a) * triCotOppGradJ (f i) (f j) (f k) b) := by
    rw [cotWeightGrad_apply, ite_eq_left he, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hkj, _⟩ := (mem_oppositeVerts_iff_face T hij k).mp hk
    simp [triCotOppVertexGrad_apply, hij.symm, hkj.symm, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : ∀ ℓ ∈ (T.graph.neighborFinset i).erase j,
      (f i a - f ℓ a) * cotWeightGrad T f i ℓ j b = if j ∈ T.oppositeVerts i ℓ then
        (1 / 2 : ℝ) * ((f i a - f ℓ a) * triCotOppGradK (f i) (f ℓ) (f j) b) else 0 :=
    fun ℓ hℓ ↦ by
      obtain ⟨hℓj, hℓn⟩ := Finset.mem_erase.mp hℓ
      have heℓ := (T.graph_adj_iff i ℓ).mp ((SimpleGraph.mem_neighborFinset T.graph i ℓ).mp hℓn)
      rw [cotWeightGrad_apply, ite_eq_left heℓ, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
      trans ∑ m ∈ T.oppositeVerts i ℓ, if j = m then
          (1 / 2 : ℝ) * ((f i a - f ℓ a) * triCotOppGradK (f i) (f ℓ) (f m) b) else 0
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [triCotOppVertexGrad_apply, hij.symm, hℓj.symm, ↓reduceIte, zero_add]
        split_ifs <;> simp [PiLp.smul_apply, smul_eq_mul]; ring
      · rw [Finset.sum_ite_eq]
  have hfilt : ((T.graph.neighborFinset i).erase j).filter (fun ℓ ↦ j ∈ T.oppositeVerts i ℓ) =
      T.oppositeVerts i j := by
    ext ℓ; rw [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
      T.graph_adj_iff, mem_oppositeVerts_iff_face T hij]
    refine ⟨fun ⟨⟨_, heℓ⟩, hjℓ⟩ ↦ ?_, fun ⟨hℓi, hℓj, hF⟩ ↦
      ⟨⟨hℓj, T.edge_mem_of_face _ hF i (by grind) ℓ (by grind) hℓi.symm⟩, ?_⟩⟩
    · obtain ⟨_, hjℓ', hF⟩ := (mem_oppositeVerts_iff_face T (T.ne_of_mem_edges heℓ) j).mp hjℓ
      exact ⟨(T.ne_of_mem_edges heℓ).symm, hjℓ'.symm, by convert hF using 1; grind⟩
    · rw [mem_oppositeVerts_iff_face T hℓi.symm]
      exact ⟨hij.symm, hℓj.symm, by convert hF using 1; grind⟩
  rw [h1, Finset.sum_congr rfl h2, ← Finset.sum_filter, hfilt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hki, hkj, hF⟩ := (mem_oppositeVerts_iff_face T hij k).mp hk
  rw [triCotOppGradK_swap ((isNonDegenerateTri_swap_right _ _ _).mpr
    (hf.tri hij hki.symm hkj.symm hF))]; ring

/-- Closed-form off-diagonal entry formula for `cartesianL2Block` via area gradients and edges. -/
theorem cartesianL2Block_offDiag_eq (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    (a b : Fin 3) {i j : V} (he : s(i, j) ∈ T.edges) :
    cartesianL2Block T f a b i j = ∑ k ∈ T.oppositeVerts i j,
      -(1 / (4 * triArea (f i) (f j) (f k))) *
        ((2 * triAreaGradI (f i) (f j) (f k) a) * (2 * triAreaGradI (f j) (f k) (f i) b) +
          (2 * (f k a - f i a) * (f j b - f k b) - (f j a - f k a) * (f k b - f i b))) := by
  rw [cartesianL2Block_offDiag_cotGrad T hf a b he]; have hij := T.ne_of_mem_edges he
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hki, hkj, hF⟩ := (mem_oppositeVerts_iff_face T hij k).mp hk
  have hid := triCotOppGrad_offDiag_identity (hf.tri hij hki.symm hkj.symm hF)
    (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
  simp only [inner_single_one, PiLp.sub_apply] at hid
  rw [show (f i a - f j a) * triCotOppGradJ (f i) (f j) (f k) b -
      (f k a - f i a) * triCotOppGradK (f k) (f i) (f j) b =
      (f i a - f j a) * triCotOppGradJ (f i) (f j) (f k) b +
        (f i a - f k a) * triCotOppGradK (f k) (f i) (f j) b by ring, hid]; ring

/-- Canonical per-face diagonal summand for `F ∈ T.facesAt i`. -/
noncomputable def faceDiagTerm (T : TriangulatedSurface V) (f : V → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3) (i : V) (F : Finset V) (hF : F ∈ T.facesAt i) : ℝ :=
  let hmem := (T.mem_facesAt_iff i F).mp hF
  cornerAngle (faceCornerL2Diag f a b) F (T.face_card F hmem.1) i hmem.2
lemma faceDiagTerm_triple (T : TriangulatedSurface V) (f : V → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hF : ({i, j, k} : Finset V) ∈ T.facesAt i) :
    faceDiagTerm T f a b i {i, j, k} hF = faceCornerL2Diag f a b i j k :=
  cornerAngle_triple (α := faceCornerL2Diag f a b)
    (fun u v w ↦ faceCornerL2Diag_swap_right f a b u w v) hij hik hjk
    (T.face_card {i, j, k} ((T.mem_facesAt_iff i {i, j, k}).mp hF).1)
    ((T.mem_facesAt_iff i {i, j, k}).mp hF).2

/-- Closed-form diagonal entry formula for `cartesianL2Block T f a b i i` over `T.facesAt i`. -/
theorem cartesianL2Block_diag_eq (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) (a b : Fin 3) (i : V) :
    cartesianL2Block T f a b i i = ∑ F ∈ (T.facesAt i).attach, faceDiagTerm T f a b i F.1 F.2 := by
  rw [cartesianL2Block_apply]
  have hrow : ∀ ℓ ∈ T.graph.neighborFinset i, (f i a - f ℓ a) * cotWeightGrad T f i ℓ i b =
      ∑ F ∈ T.facesAt i, if ℓ ∈ F.erase i then ∑ m ∈ (F.erase i).erase ℓ,
        (1 / 2 : ℝ) * ((f i a - f ℓ a) * triCotOppGradI (f i) (f ℓ) (f m) b) else 0 :=
    fun ℓ hℓ ↦ by
      have heℓ := (T.graph_adj_iff i ℓ).mp ((SimpleGraph.mem_neighborFinset T.graph i ℓ).mp hℓ)
      have hiℓ : i ≠ ℓ := T.ne_of_mem_edges heℓ
      rw [cotWeightGrad_apply, ite_eq_left heℓ, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
      have hsimp : ∀ m ∈ T.oppositeVerts i ℓ,
          (f i a - f ℓ a) * ((1 / 2 : ℝ) • triCotOppVertexGrad f i ℓ m i).ofLp b =
            (1 / 2 : ℝ) * ((f i a - f ℓ a) * triCotOppGradI (f i) (f ℓ) (f m) b) := fun m hm ↦ by
        obtain ⟨hmi, _, _⟩ := (mem_oppositeVerts_iff_face T hiℓ m).mp hm
        simp [triCotOppVertexGrad_apply, hiℓ, hmi.symm, PiLp.smul_apply, smul_eq_mul]; ring
      have hfilt : (T.facesAt i).filter (fun F ↦ ℓ ∈ F.erase i) = T.incidentFaces s(i, ℓ) := by
        ext F; rw [Finset.mem_filter, T.mem_facesAt_iff, Finset.mem_erase, T.mem_incidentFaces_iff]
        exact ⟨fun ⟨⟨hF, hiF⟩, _, hℓF⟩ ↦ ⟨hF, fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩,
          fun ⟨hF, hsub⟩ ↦ ⟨⟨hF, hsub i (Sym2.mem_mk_left i ℓ)⟩,
            hiℓ.symm, hsub ℓ (Sym2.mem_mk_right i ℓ)⟩⟩
      have hdisj : (T.incidentFaces s(i, ℓ) : Set (Finset V)).PairwiseDisjoint
          (fun F ↦ (F.erase i).erase ℓ) := fun F₁ hF₁ F₂ hF₂ hne ↦
        Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne
          ((eq_triple_of_incident_erase T hiℓ hF₁ hm₁).2.2.1.trans
            (eq_triple_of_incident_erase T hiℓ hF₂ hm₂).2.2.1.symm)
      rw [Finset.sum_congr rfl hsimp, TriangulatedSurface.oppositeVerts_def,
        Finset.sum_biUnion hdisj, ← hfilt, Finset.sum_filter]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm, ← Finset.sum_attach (s := T.facesAt i)]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hFmem := (T.mem_facesAt_iff i F.1).mp F.2
  have hsub : F.1.erase i ⊆ T.graph.neighborFinset i := fun ℓ hℓ ↦ by
    rw [Finset.mem_erase] at hℓ; exact (SimpleGraph.mem_neighborFinset T.graph i ℓ).mpr
      ((T.graph_adj_iff i ℓ).mpr (T.edge_mem_of_face F.1 hFmem.1 i hFmem.2 ℓ hℓ.2 hℓ.1.symm))
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  obtain ⟨j, k, hij, hik, hjk, her, hFeq⟩ := erase_two_of_mem_facesAt T F.2
  have hnd : IsNonDegenerateTri (f i) (f j) (f k) := hf.tri hij hik hjk (hFeq ▸ hFmem.1)
  rw [her, Finset.sum_pair hjk, show ({j, k} : Finset V).erase j = {k} by simp [hjk],
    show ({j, k} : Finset V).erase k = {j} by grind, Finset.sum_singleton, Finset.sum_singleton,
    triCotOppGradI_swap_mid_right ((isNonDegenerateTri_swap_right _ _ _).mpr hnd)]
  have hid := triCotOppGrad_diag_identity hnd
    (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
  simp only [inner_single_one, PiLp.sub_apply] at hid
  rcases F with ⟨Fval, hFval⟩; dsimp only at hFeq ⊢; subst hFeq
  rw [show (1 / 2 : ℝ) * ((f i a - f j a) * triCotOppGradI (f i) (f j) (f k) b) +
        (1 / 2 : ℝ) * ((f i a - f k a) * triCotOppGradJ (f k) (f i) (f j) b) =
      (1 / 2 : ℝ) * ((f i a - f j a) * triCotOppGradI (f i) (f j) (f k) b -
        (f k a - f i a) * triCotOppGradJ (f k) (f i) (f j) b) by ring,
    hid, faceDiagTerm_triple T f a b hij hik hjk hFval, faceCornerL2Diag]; ring

/-- Unordered pairs `{j, k}` of neighbors of `i` that are joined by an edge in `T.edges`. -/
def neighborEdgePairs (T : TriangulatedSurface V) (i : V) : Finset (Finset V) :=
  ((T.graph.neighborFinset i).powersetCard 2).filter
    (fun P ↦ ∀ j ∈ P, ∀ k ∈ P, j ≠ k → s(j, k) ∈ T.edges)

/-- Flag condition at vertex `i`: every edge between two neighbors of `i` spans a face at `i`. -/
def IsFlagAtVertex (T : TriangulatedSurface V) (i : V) : Prop :=
  ∀ j ∈ T.graph.neighborFinset i, ∀ k ∈ T.graph.neighborFinset i,
    j ≠ k → s(j, k) ∈ T.edges → ({i, j, k} : Finset V) ∈ T.faces

private lemma notMem_of_subset_neighbor (T : TriangulatedSurface V) {i : V} {P : Finset V}
    (h : P ⊆ T.graph.neighborFinset i) : i ∉ P := fun hi ↦
  T.not_diag_mem_edges i
    ((T.graph_adj_iff i i).mp ((SimpleGraph.mem_neighborFinset _ i i).mp (h hi)))

/-- Under `IsFlagAtVertex T i`, the diagonal sum over `T.facesAt i` equals the sum over
`neighborEdgePairs T i`. -/
theorem cartesianL2Block_diag_eq_sum_neighborEdgePairs (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    (a b : Fin 3) {i : V} (hflag : IsFlagAtVertex T i) :
    cartesianL2Block T f a b i i = ∑ P ∈ (neighborEdgePairs T i).attach,
      cornerAngle (faceCornerL2Diag f a b) (insert i P.1)
        (by have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp P.2).1
            rw [Finset.card_insert_of_notMem (notMem_of_subset_neighbor T hP.1), hP.2])
        i (Finset.mem_insert_self i P.1) := by
  rw [cartesianL2Block_diag_eq T hf a b i]
  refine Finset.sum_bij (fun F _ ↦ ⟨F.1.erase i, ?_⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun F₁ _ F₂ _ hEq ↦ ?_) (fun P _ ↦ ?_) (fun F _ ↦ ?_)
  · have hF := (T.mem_facesAt_iff i F.1).mp F.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun v hv ↦ ?_,
        by rw [Finset.card_erase_of_mem hF.2, T.face_card F.1 hF.1]⟩,
      fun j hj k hk hjk ↦ T.edge_mem_of_face F.1 hF.1 j (Finset.mem_of_mem_erase hj)
        k (Finset.mem_of_mem_erase hk) hjk⟩
    rw [Finset.mem_erase] at hv; exact (SimpleGraph.mem_neighborFinset T.graph i v).mpr
      ((T.graph_adj_iff i v).mpr (T.edge_mem_of_face F.1 hF.1 i hF.2 v hv.2 hv.1.symm))
  · have hval : F₁.1.erase i = F₂.1.erase i := congrArg Subtype.val hEq
    exact Subtype.ext (by rw [← Finset.insert_erase ((T.mem_facesAt_iff i F₁.1).mp F₁.2).2,
      hval, Finset.insert_erase ((T.mem_facesAt_iff i F₂.1).mp F₂.2).2])
  · rcases Finset.mem_filter.mp P.2 with ⟨hpow, hedge⟩
    rcases Finset.mem_powersetCard.mp hpow with ⟨hsub, hcard⟩
    obtain ⟨j, k, hjk, hPeq⟩ := Finset.card_eq_two.mp hcard
    have hj : j ∈ P.1 := hPeq ▸ Finset.mem_insert_self j {k}
    have hk : k ∈ P.1 := hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    exact ⟨⟨insert i P.1, (T.mem_facesAt_iff i _).mpr
      ⟨hPeq ▸ hflag j (hsub hj) k (hsub hk) hjk (hedge j hj k hk hjk),
        Finset.mem_insert_self i P.1⟩⟩, Finset.mem_attach _ _,
      Subtype.ext (Finset.erase_insert (notMem_of_subset_neighbor T hsub))⟩
  · rcases F with ⟨Fval, hFval⟩
    have hins := Finset.insert_erase ((T.mem_facesAt_iff i Fval).mp hFval).2
    dsimp only [faceDiagTerm]; congr!; exact hins.symm

end BlockEntries

section SparsityWitnesses

private def octahedronEdges : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 3),
   s(1, 4), s(1, 5), s(2, 4), s(2, 5), s(3, 4), s(3, 5)}

private def octahedronFaces : Finset (Finset (Fin 6)) :=
  {{0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}}

/-- Closed genus-0 triangulated octahedron on `Fin 6` (6 vertices, 12 edges, 8 faces). -/
def octahedronSurface : TriangulatedSurface (Fin 6) where
  edges := octahedronEdges
  faces := octahedronFaces
  edge_not_isDiag := by decide
  face_card := by decide
  edge_mem_of_face := by decide
  edge_incident_two_faces := by decide
  vertex_in_face := by decide
  connected := SimpleGraph.Connected.mk fun u v ↦ by
    have h0 (w : Fin 6) : Nonempty ((SimpleGraph.fromEdgeSet ↑octahedronEdges).Walk 0 w) := by
      fin_cases w
      · exact ⟨.nil⟩
      · refine ⟨.cons (v := 2) ?_ (.cons ?_ .nil)⟩ <;>
          (rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; exact ⟨by decide, by decide⟩)
      all_goals refine ⟨.cons ?_ .nil⟩; rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; decide
    exact ⟨(h0 u).some.reverse.append (h0 v).some⟩
  vertex_link_connected := fun v ↦
    let G := vertexLinkGraph octahedronEdges octahedronFaces v
    { preconnected := fun a b ↦ by
        have h : a = b ∨ G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b := by revert v a b; decide
        rcases h with rfl | h1 | ⟨c, h1, h2⟩
        · exact ⟨SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)⟩
      nonempty := by
        fin_cases v <;> first | exact ⟨⟨2, by decide⟩⟩ | exact ⟨⟨0, by decide⟩⟩ }

/-- The triangulated octahedron has Euler characteristic $\chi = 2$. -/
@[simp] theorem octahedronSurface_eulerChar : octahedronSurface.eulerChar = 2 := by
  rw [TriangulatedSurface.eulerChar_def, Fintype.card_fin,
    show octahedronSurface.edges.card = 12 by decide,
    show octahedronSurface.faces.card = 8 by decide]; norm_num

/-- Every vertex of `tetrahedronSurface` satisfies `IsFlagAtVertex`. -/
theorem isFlagAtVertex_tetrahedronSurface (i : Fin 4) :
    IsFlagAtVertex tetrahedronSurface i := fun j hj k hk hjk hedge ↦ by
  rw [SimpleGraph.mem_neighborFinset, TriangulatedSurface.graph_adj_iff] at hj hk
  revert i j hj k hk hjk hedge; decide

/-- Every vertex of `octahedronSurface` satisfies `IsFlagAtVertex`. -/
theorem isFlagAtVertex_octahedronSurface (i : Fin 6) :
    IsFlagAtVertex octahedronSurface i := fun j hj k hk hjk hedge ↦ by
  rw [SimpleGraph.mem_neighborFinset, TriangulatedSurface.graph_adj_iff] at hj hk
  revert i j hj k hk hjk hedge; decide

/-- Unit-sphere regular octahedron embedding `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)`. -/
noncomputable def regularSphericalOctahedron : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, -1, 0], WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]]

/-- Every vertex of `regularSphericalOctahedron` lies on the unit sphere $\mathbb{S}^2$. -/
theorem isUnitSphereMap_regularSphericalOctahedron :
    IsUnitSphereMap regularSphericalOctahedron := fun i ↦ by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp [regularSphericalOctahedron, Fin.sum_univ_three]

/-- `regularSphericalOctahedron` is a non-degenerate embedding of `octahedronSurface`. -/
theorem isNonDegenerateEmbedding_regularSphericalOctahedron :
    IsNonDegenerateEmbedding octahedronSurface regularSphericalOctahedron := by
  intro F hF
  have hcases : F = {0, 2, 4} ∨ F = {0, 2, 5} ∨ F = {0, 3, 4} ∨ F = {0, 3, 5} ∨
      F = {1, 2, 4} ∨ F = {1, 2, 5} ∨ F = {1, 3, 4} ∨ F = {1, 3, 5} := by revert F hF; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [faceArea_triple _ _ (by decide) (by decide) (by decide) hF, ← isNonDegenerateTri_iff,
       isNonDegenerateTri_iff_cross_ne_zero]
     intro h0; simpa [regularSphericalOctahedron, cross_apply] using congrArg (·.ofLp 0) h0)

/-- Antipodal vertices `0 ≠ 1` on `octahedronSurface` witness non-vacuity of sparsity. -/
theorem octahedronSurface_non_adj_hessian_zero (a b : Fin 3) :
    (0 : Fin 6) ≠ 1 ∧ s((0 : Fin 6), (1 : Fin 6)) ∉ octahedronSurface.edges ∧
      cartesianHessian octahedronSurface regularSphericalOctahedron regularSphericalOctahedron
        (a, 0) (b, 1) = 0 :=
  ⟨by decide, by decide, cartesianHessian_eq_zero_of_not_adj _ _ _ a b (by decide) (by decide)⟩

private lemma tet_eq : regularSphericalTetrahedron =
    let s := 1 / Real.sqrt 3
    ![WithLp.toLp 2 ![s, s, s], WithLp.toLp 2 ![s, -s, -s],
      WithLp.toLp 2 ![-s, s, -s], WithLp.toLp 2 ![-s, -s, s]] := rfl
private lemma rotZSO3_coe (c : ℝ) : (rotZSO3 c).1 =
    Matrix.of ![![Real.cos c, -Real.sin c, 0], ![Real.sin c, Real.cos c, 0], ![0, 0, 1]] := rfl

/-- Regular spherical tetrahedron rotated by $\pi / 4$ around the $z$-axis. -/
noncomputable def rotatedRegularSphericalTetrahedron : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  rotateMap (rotZSO3 (Real.pi / 4)).1 regularSphericalTetrahedron

/-- `rotatedRegularSphericalTetrahedron` is a unit-sphere non-degenerate embedding. -/
theorem isUnitSphereAndNonDegenerate_rotatedRegularSphericalTetrahedron :
    IsUnitSphereMap rotatedRegularSphericalTetrahedron ∧
      IsNonDegenerateEmbedding tetrahedronSurface rotatedRegularSphericalTetrahedron :=
  ⟨isUnitSphereMap_regularSphericalTetrahedron.specialOrthogonalGroup (rotZSO3 (Real.pi / 4)),
    isNonDegenerateEmbedding_regularSphericalTetrahedron.specialOrthogonalGroup
      (rotZSO3 (Real.pi / 4))⟩

/-- Pointwise reverse-implication counterexample on `tetrahedronSurface`: adjacent vertices `0 ≠ 3`
satisfy `cotLaplacian ... 0 3 ≠ 0`, yet `cartesianL2Block ... 0 1 0 3 = 0`. -/
theorem exists_adj_cotLaplacian_ne_zero_cartesianL2Block_eq_zero :
    ∃ (a b : Fin 3) (i j : Fin 4), i ≠ j ∧ s(i, j) ∈ tetrahedronSurface.edges ∧
      cotLaplacian tetrahedronSurface rotatedRegularSphericalTetrahedron i j ≠ 0 ∧
      cartesianL2Block tetrahedronSurface rotatedRegularSphericalTetrahedron a b i j = 0 := by
  refine ⟨0, 1, 0, 3, by decide, by decide, ?_, ?_⟩
  · rw [rotatedRegularSphericalTetrahedron, cotLaplacian_specialOrthogonalGroup,
      cotLaplacian_apply_offDiag _ _ (by decide), neg_ne_zero, cotWeight_def,
      ite_eq_left (by decide), show tetrahedronSurface.oppositeVerts 0 3 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    have hsq : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hpos : ∀ k : Fin 4, k = 1 ∨ k = 2 → 0 < triCotOpp (regularSphericalTetrahedron 0)
        (regularSphericalTetrahedron 3) (regularSphericalTetrahedron k) := fun k hk ↦ by
      rw [triCotOpp_eq_inner_div]; rcases hk with rfl | rfl <;>
        (refine div_pos ?_ (mul_pos two_pos
           (isNonDegenerateEmbedding_regularSphericalTetrahedron.tri
             (by decide) (by decide) (by decide) (by decide)))
         simp only [tet_eq, PiLp.inner_apply, Fin.sum_univ_three,
           PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; dsimp; ring_nf; rw [hsq]; norm_num)
    linarith [hpos 1 (Or.inl rfl), hpos 2 (Or.inr rfl)]
  · rw [cartesianL2Block_offDiag_eq _
      isUnitSphereAndNonDegenerate_rotatedRegularSphericalTetrahedron.2 0 1 (by decide),
      show tetrahedronSurface.oppositeVerts 0 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
    set f' := rotatedRegularSphericalTetrahedron
    have hf : f' 0 0 = 0 ∧ f' 3 0 = 0 ∧ f' 2 0 = -f' 1 0 ∧ f' 2 1 = f' 1 1 ∧ f' 2 2 = f' 1 2 := by
      simp [f', rotatedRegularSphericalTetrahedron, rotZSO3_coe, Matrix.toLpLin_apply,
        tet_eq, Real.cos_pi_div_four, Real.sin_pi_div_four]
    let R : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      orthogonalLinearIsometry (Matrix.diagonal ![-1, 1, 1]) (by
        rw [Matrix.mem_orthogonalGroup_iff', Matrix.diagonal_transpose,
          Matrix.diagonal_mul_diagonal]; ext p q; fin_cases p <;> fin_cases q <;> simp)
    have hR0 : R (f' 0) = f' 0 := by
      ext c; fin_cases c <;> simp [R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hf.1]
    have hR3 : R (f' 3) = f' 3 := by
      ext c; fin_cases c <;> simp [R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hf.2.1]
    have hR1 : R (f' 1) = f' 2 := by
      ext c; fin_cases c <;>
        simp [R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
    have hcotR {u v w u' v' w'} (hu : R u = u') (hv : R v = v') (hw : R w = w') :
        triCotOpp u' v' w' = triCotOpp u v w := by rw [← hu, ← hv, ← hw, triCotOpp_linearIsometry]
    have harea : triArea (f' 0) (f' 3) (f' 2) = triArea (f' 0) (f' 3) (f' 1) :=
      (by rw [hR0, hR3, hR1] : triArea (R (f' 0)) (R (f' 3)) (R (f' 1)) =
        triArea (f' 0) (f' 3) (f' 2)).symm.trans (triArea_linearIsometry R _ _ _)
    have hA0 : triAreaGradI (f' 0) (f' 3) (f' 2) 0 = -triAreaGradI (f' 0) (f' 3) (f' 1) 0 := by
      simp only [triAreaGradI_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        hcotR hR0 hR3 hR1, hcotR hR1 hR0 hR3, hf.1, hf.2.1, hf.2.2.1]; ring
    have hA3 : triAreaGradI (f' 3) (f' 2) (f' 0) 1 = triAreaGradI (f' 3) (f' 1) (f' 0) 1 := by
      simp only [triAreaGradI_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        hcotR hR0 hR3 hR1, hcotR hR3 hR1 hR0, hf.2.2.2.1]
    rw [harea, hA0, hA3, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]; ring

end SparsityWitnesses

section SymmetryAndNullSpace

private lemma triCotOpp_smul_pos {r : ℝ} (hr : 0 < r) (a b c : EuclideanSpace ℝ (Fin 3)) :
    triCotOpp (r • a) (r • b) (r • c) = triCotOpp a b c := by
  have hA : triArea (r • a) (r • b) (r • c) = r ^ 2 * triArea a b c := by
    rw [triArea_eq_norm_cross, triArea_eq_norm_cross, ← smul_sub, ← smul_sub, map_smul,
      LinearMap.map_smul₂, smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hr.le hr.le)]
    ring
  rw [triCotOpp_def, triCotOpp_def, ← smul_sub, ← smul_sub, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hA, show -(r * (r * ⟪b - c, c - a⟫_ℝ)) / (2 * (r ^ 2 * triArea a b c)) =
      (r ^ 2 * -⟪b - c, c - a⟫_ℝ) / (r ^ 2 * (2 * triArea a b c)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]

/-- Coordinate translation vector in $\mathbb{R}^{3|V|}$ placing constant `1` in coordinate `c`. -/
def cartesianTransVec {V : Type*} (c : Fin 3) : Fin 3 × V → ℝ := fun p ↦ if p.1 = c then 1 else 0
@[simp, grind =] lemma cartesianTransVec_apply {V : Type*} (c : Fin 3) (p : Fin 3 × V) :
    cartesianTransVec (V := V) c p = if p.1 = c then 1 else 0 := by rfl

/-- Distinct coordinate translation vectors are orthogonal. -/
theorem dotProduct_cartesianTransVec_eq_zero {V : Type*} [Fintype V] {c₁ c₂ : Fin 3}
    (hc : c₁ ≠ c₂) :
    dotProduct (cartesianTransVec (V := V) c₁) (cartesianTransVec (V := V) c₂) = 0 := by
  simp only [dotProduct, cartesianTransVec_apply]
  exact Finset.sum_eq_zero fun p _ ↦ by by_cases h1 : p.1 = c₁ <;> simp [h1, hc]

/-- On any nonempty vertex set, the three translation vectors are linearly independent. -/
theorem linearIndependent_cartesianTransVec {V : Type*} [Nonempty V] :
    LinearIndependent ℝ (cartesianTransVec (V := V)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg c
  obtain ⟨i₀⟩ := ‹Nonempty V›; have h := congrFun hg (c, i₀)
  simp only [Finset.sum_apply, Pi.smul_apply, cartesianTransVec_apply, smul_eq_mul,
    Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun b _ hbc ↦ by simp [Ne.symm hbc]] at h
  simpa using h

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetry of the second-derivative cotangent matrix $L_2$ at any non-degenerate embedding `f`. -/
theorem cartesianHessianL2_isSymm (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) :
    (cartesianHessianL2 T f).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp only [Matrix.transpose_apply, cartesianHessianL2_apply]
  by_cases hij : j = i
  · subst hij; rw [cartesianL2Block_diag_eq T hf b a j, cartesianL2Block_diag_eq T hf a b j]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    obtain ⟨u, w, hju, hjw, huw, _, hFeq⟩ := erase_two_of_mem_facesAt T F.2
    rcases F with ⟨Fval, hFval⟩; dsimp only at hFeq ⊢; subst hFeq
    rw [faceDiagTerm_triple T f b a hju hjw huw hFval,
      faceDiagTerm_triple T f a b hju hjw huw hFval, faceCornerL2Diag, faceCornerL2Diag]; ring
  · by_cases he : s(j, i) ∈ T.edges
    · have hei : s(i, j) ∈ T.edges := by rwa [Sym2.eq_swap] at he
      rw [cartesianL2Block_offDiag_eq T hf b a he, cartesianL2Block_offDiag_eq T hf a b hei,
        T.oppositeVerts_symm j i]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [triArea_swap_left (f j) (f i) (f k), triAreaGradI_swap_right (f j) (f i) (f k),
        triAreaGradI_swap_right (f i) (f k) (f j)]; ring
    · rw [cartesianL2Block_eq_zero_of_not_adj T f b a hij he,
        cartesianL2Block_eq_zero_of_not_adj T f a b (Ne.symm hij) (by rwa [Sym2.eq_swap])]

/-- Symmetry of the full Cartesian Hessian $L_1 - L_2$ at any non-degenerate embedding `f`. -/
theorem cartesianHessian_isSymm (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) :
    (cartesianHessian T v f).IsSymm := by
  have hL1 : (cartesianHessianL1 T v f).IsSymm := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp only [Matrix.transpose_apply, cartesianHessianL1_apply]
    by_cases hab : b = a
    · subst hab
      simpa [Matrix.transpose_apply] using congrFun (congrFun (diffLaplacian_isSymm T v f).eq i) j
    · simp [hab, Ne.symm hab]
  rw [cartesianHessian_def, Matrix.IsSymm, Matrix.transpose_sub, hL1.eq,
    (cartesianHessianL2_isSymm T hf).eq]

/-- Every row of each coordinate subblock `cartesianL2Block T f a b` sums to zero. -/
theorem sum_row_cartesianL2Block_eq_zero (T : TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) (i : V) :
    ∑ j : V, cartesianL2Block T f a b i j = 0 := by
  simp_rw [cartesianL2Block_apply]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  rw [← Finset.mul_sum]
  have he := (T.graph_adj_iff i ℓ).mp ((SimpleGraph.mem_neighborFinset T.graph i ℓ).mp hℓ)
  have hsum0 : ∑ j : V, cotWeightGrad T f i ℓ j = 0 := by
    simp_rw [cotWeightGrad_apply, ite_eq_left he]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.smul_sum, show ∑ j : V, triCotOppVertexGrad f i ℓ k j =
        triCotOppGradI (f i) (f ℓ) (f k) + triCotOppGradJ (f i) (f ℓ) (f k) +
          triCotOppGradK (f i) (f ℓ) (f k) by
      simp_rw [triCotOppVertexGrad_apply, Finset.sum_add_distrib]; simp,
      triCotOppGrad_sum_eq_zero, smul_zero]
  rw [show (∑ j : V, (cotWeightGrad T f i ℓ j).ofLp b) = 0 by
    rw [← Finset.sum_apply, ← WithLp.ofLp_sum, hsum0]; rfl, mul_zero]

/-- Every column of `cartesianL2Block T f a b` sums to zero at any non-degenerate embedding `f`. -/
theorem sum_col_cartesianL2Block_eq_zero (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f)
    (a b : Fin 3) (j : V) : ∑ i : V, cartesianL2Block T f a b i j = 0 := by
  have hsym : ∀ i : V, cartesianL2Block T f a b i j = cartesianL2Block T f b a j i := fun i ↦ by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (cartesianHessianL2_isSymm T hf).eq (b, j)) (a, i)
  simp_rw [hsym, sum_row_cartesianL2Block_eq_zero]

/-- Every row of each $(a, b)$ block of `cartesianHessian T v f` sums to zero. -/
theorem sum_row_cartesianHessian_block_eq_zero (T : TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) (i : V) :
    ∑ j : V, cartesianHessian T v f (a, i) (b, j) = 0 := by
  simp only [cartesianHessian_apply, cartesianHessianL1_apply, cartesianHessianL2_apply,
    Finset.sum_sub_distrib, sum_row_cartesianL2Block_eq_zero, sub_zero]
  split_ifs
  · simpa [Matrix.mulVec, dotProduct] using congrFun (diffLaplacian_mulVec_one T v f) i
  · simp

/-- Every column of each $(a, b)$ block of `cartesianHessian T v f` sums to zero at `hf`. -/
theorem sum_col_cartesianHessian_block_eq_zero (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {f : V → EuclideanSpace ℝ (Fin 3)}
    (hf : IsNonDegenerateEmbedding T f) (a b : Fin 3) (j : V) :
    ∑ i : V, cartesianHessian T v f (a, i) (b, j) = 0 := by
  have hsym : ∀ i : V, cartesianHessian T v f (a, i) (b, j) =
      cartesianHessian T v f (b, j) (a, i) := fun i ↦ by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (cartesianHessian_isSymm T v hf).eq (b, j)) (a, i)
  simp_rw [hsym, sum_row_cartesianHessian_block_eq_zero]

/-- All three coordinate translation vectors lie in the null space of `cartesianHessian T v f`. -/
theorem cartesianHessian_mulVec_cartesianTransVec (T : TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (c : Fin 3) :
    cartesianHessian T v f *ᵥ cartesianTransVec c = 0 := by
  ext ⟨a, i⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cartesianTransVec_apply,
    Pi.zero_apply]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun b _ hbc ↦ by simp [hbc]]
  simpa using sum_row_cartesianHessian_block_eq_zero T v f a c i

private lemma sum_inner_cotWeightGrad_self (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) (i ℓ : V) :
    ∑ j : V, ⟪cotWeightGrad T f i ℓ j, f j⟫_ℝ = 0 := by
  have hscale : HasDerivAt (fun t : ℝ ↦ ((1 : ℝ) + t) • f) f 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const f
  have hfw : HasFDerivAt (fun g ↦ cotWeight T g i ℓ) (vertexGradCLM (cotWeightGrad T f i ℓ))
      (((1 : ℝ) + (0 : ℝ)) • f) := by simpa using hasFDerivAt_cotWeight T hf i ℓ
  have hcomp : HasDerivAt (fun t : ℝ ↦ cotWeight T (((1 : ℝ) + t) • f) i ℓ)
      (vertexGradCLM (cotWeightGrad T f i ℓ) f) 0 := by
    simpa [Function.comp_def] using hfw.comp_hasDerivAt 0 hscale
  have hev : (fun t : ℝ ↦ cotWeight T (((1 : ℝ) + t) • f) i ℓ) =ᶠ[nhds 0]
      fun _ ↦ cotWeight T f i ℓ := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    simp only [cotWeight_def, Pi.smul_apply]; split_ifs
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [triCotOpp_smul_pos (by linarith)]
    · rfl
  exact (by simpa [vertexGradCLM_apply] using
    hcomp.unique ((hasDerivAt_const (0 : ℝ) (cotWeight T f i ℓ)).congr_of_eventuallyEq hev))

/-- Radial scale-invariance identity: `p ↦ f p.2 p.1` lies in the null space of $L_2$. -/
theorem cartesianHessianL2_mulVec_self (T : TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) :
    cartesianHessianL2 T f *ᵥ (fun p ↦ f p.2 p.1) = 0 := by
  ext ⟨a, i⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cartesianHessianL2_apply,
    cartesianL2Block_apply, Pi.zero_apply]
  trans ∑ ℓ ∈ T.graph.neighborFinset i,
    ∑ b : Fin 3, ∑ j : V, (f i a - f ℓ a) * cotWeightGrad T f i ℓ j b * f j b
  · simp_rw [Finset.sum_mul]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · exact Finset.sum_eq_zero fun ℓ _ ↦ by
      rw [← mul_sum_inner_cotWeightGrad, sum_inner_cotWeightGrad_self T hf i ℓ, mul_zero]

/-- Stacked radial position vector of `regularSphericalTetrahedron` in $\mathbb{R}^{3 \times 4}$. -/
noncomputable def tetRadialVec : Fin 3 × Fin 4 → ℝ :=
  fun p ↦ regularSphericalTetrahedron p.2 p.1
private lemma tetRadialVec_def : tetRadialVec = fun p ↦ regularSphericalTetrahedron p.2 p.1 := rfl

/-- At `v = f = regularSphericalTetrahedron`, `tetRadialVec` lies in the null space of
`cartesianHessian`, is orthogonal to all three translation vectors, and lies outside their span. -/
theorem tetRadialVec_notMem_span_cartesianTransVec :
    cartesianHessian tetrahedronSurface regularSphericalTetrahedron regularSphericalTetrahedron *ᵥ
        tetRadialVec = 0 ∧
      (∀ c : Fin 3, dotProduct (cartesianTransVec c) tetRadialVec = 0) ∧
      tetRadialVec ∉ Submodule.span ℝ (Set.range (cartesianTransVec (V := Fin 4))) := by
  have hnull : cartesianHessian tetrahedronSurface
      regularSphericalTetrahedron regularSphericalTetrahedron *ᵥ tetRadialVec = 0 := by
    have hL1 : cartesianHessianL1 tetrahedronSurface
        regularSphericalTetrahedron regularSphericalTetrahedron = 0 := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [cartesianHessianL1_apply, diffLaplacian_def]
    rw [cartesianHessian_def, hL1, zero_sub, Matrix.neg_mulVec, tetRadialVec_def,
      cartesianHessianL2_mulVec_self _ isNonDegenerateEmbedding_regularSphericalTetrahedron,
      neg_zero]
  have horth : ∀ c : Fin 3, dotProduct (cartesianTransVec c) tetRadialVec = 0 := fun c ↦ by
    simp only [dotProduct, Fintype.sum_prod_type, cartesianTransVec_apply, tetRadialVec_def]
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun b _ hbc ↦ by simp [hbc]]
    simp only [↓reduceIte, one_mul, Fin.sum_univ_four, tet_eq]
    fin_cases c <;> simp
  refine ⟨hnull, horth, fun hspan ↦ ?_⟩
  have hself0 := Submodule.span_induction (p := fun w _ ↦ dotProduct w tetRadialVec = 0)
    (by rintro _ ⟨c, rfl⟩; exact horth c) (by simp)
    (fun x y _ _ hx hy ↦ by rw [add_dotProduct, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [smul_dotProduct, hx, smul_eq_mul, mul_zero]) hspan
  have hself4 : dotProduct tetRadialVec tetRadialVec = 4 := by
    simp only [dotProduct, Fintype.sum_prod_type, tetRadialVec_def]; rw [Finset.sum_comm]
    have hv (i : Fin 4) :
        (∑ a : Fin 3, regularSphericalTetrahedron i a * regularSphericalTetrahedron i a) = 1 := by
      have hsq := congrArg (· ^ 2) (isUnitSphereMap_regularSphericalTetrahedron i)
      rw [EuclideanSpace.real_norm_sq_eq] at hsq; simpa [sq] using hsq
    simp_rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  linarith

end SymmetryAndNullSpace

end Papers.arxiv_2311_18474
