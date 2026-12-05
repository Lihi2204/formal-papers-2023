module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyi Huang, Kinkar Chandra Das, Shunlai
   Zhu, "Toughness and normalized Laplacian eigenvalues of graphs", arXiv:2301.02981,
   https://arxiv.org/abs/2301.02981v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2301_02981.Defs

import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.VertexDeletion
import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Combinatorial Laplacian Spectrum and Degree Identities of Complete Graph Joins

This module formalizes the complete combinatorial Laplacian spectrum of the join $G \vee H$
(`SimpleGraph.join`) of two finite simple graphs (`arXiv:2301.02981v1`) in Lean with standard
axioms, together with the spectral-radius, algebraic-connectivity, connectivity, and minimum-degree
identities on graph joins used in the extremal characterization of toughness bounds.

## Main declarations

- **Degrees, connectivity, structural isomorphisms, and Laplacian action on joins**:
  - `Papers.arxiv_2301_02981.degree_join_inl`, `Papers.arxiv_2301_02981.degree_join_inr`
  - `Papers.arxiv_2301_02981.connected_join`
  - `Papers.arxiv_2301_02981.induceComplInlJoinIso`,
    `Papers.arxiv_2301_02981.induceComplInlJoinIso_apply`,
    `Papers.arxiv_2301_02981.induceComplInlJoinIso_symm_apply`
  - `Papers.arxiv_2301_02981.lapMatrix_join_mulVec_inl`,
    `Papers.arxiv_2301_02981.lapMatrix_join_mulVec_inr`
- **Complete Laplacian spectrum of `G.join H`**:
  - `Papers.arxiv_2301_02981.multiset_lapMatrixEigenvalues_join`
  - `Papers.arxiv_2301_02981.multiset_ascLapEigenvalue_join`
- **Spectral radius, algebraic connectivity, and minimum degree of joins**:
  - `Papers.arxiv_2301_02981.maxLapEigenvalue_join`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_eq_zero_of_not_connected`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_join_of_nontrivial`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_join_eq_min_of_not_connected`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_join_le_card_of_not_connected`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_join_eq_card_iff_of_not_connected`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_join_of_not_connected`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_join_bot_eq_card`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_le_minDegree_of_ne_top`
  - `Papers.arxiv_2301_02981.minDegree_join_bot`

## Source correspondence

- Lemma 2.7: `multiset_lapMatrixEigenvalues_join`,
  `multiset_ascLapEigenvalue_join`.
- Lemma 2.6 and Section 3 extremal join verification
  (`thm:Main2`, lines 377--395 of `main.tex`): `connected_join`, `degree_join_inl`,
  `degree_join_inr`, `maxLapEigenvalue_join`, `algebraicConnectivity_join_of_not_connected`,
  `algebraicConnectivity_le_minDegree_of_ne_top`, `minDegree_join_bot`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_02981

open scoped Matrix InnerProductSpace Polynomial

/-! ### 1. Degrees, Connectivity, and Laplacian Action on `SimpleGraph.join` -/

section JoinLaplacianAction

private lemma neighborFinset_join_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (v : V) :
    (G.join H).neighborFinset (Sum.inl v) =
      (G.neighborFinset v).map Function.Embedding.inl ∪
        (Finset.univ : Finset W).map Function.Embedding.inr := by
  ext (u | w) <;> simp

private lemma neighborFinset_join_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (w : W) :
    (G.join H).neighborFinset (Sum.inr w) =
      (Finset.univ : Finset V).map Function.Embedding.inl ∪
        (H.neighborFinset w).map Function.Embedding.inr := by
  ext (u | z) <;> simp

/-- In the complete join `G.join H`, every left vertex `Sum.inl v` has degree
`G.degree v + Fintype.card W`. -/
theorem degree_join_inl {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (v : V) :
    (G.join H).degree (Sum.inl v) = G.degree v + Fintype.card W := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_join_inl, Finset.card_union_of_disjoint (Finset.disjoint_map_inl_map_inr _ _),
    Finset.card_map, Finset.card_map, Finset.card_univ]

/-- In the complete join `G.join H`, every right vertex `Sum.inr w` has degree
`Fintype.card V + H.degree w`. -/
theorem degree_join_inr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (w : W) :
    (G.join H).degree (Sum.inr w) = Fintype.card V + H.degree w := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_join_inr, Finset.card_union_of_disjoint (Finset.disjoint_map_inl_map_inr _ _),
    Finset.card_map, Finset.card_map, Finset.card_univ]

/-- The complete join `G.join H` of any two graphs on nonempty vertex types is connected. -/
theorem connected_join {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have : Nonempty (V ⊕ W) := ⟨Sum.inl v₀⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with u | w <;> rcases y with u' | w'
  · exact (SimpleGraph.join_adj_inl_inr u w₀).reachable.trans
      (SimpleGraph.join_adj_inr_inl w₀ u').reachable
  · exact (SimpleGraph.join_adj_inl_inr u w').reachable
  · exact (SimpleGraph.join_adj_inr_inl w u').reachable
  · exact (SimpleGraph.join_adj_inr_inl w v₀).reachable.trans
      (SimpleGraph.join_adj_inl_inr v₀ w').reachable

/-- Deleting the left summand `Finset.univ.map Function.Embedding.inl` from `G₁.join G₂` leaves
an induced subgraph canonically isomorphic to `G₂`. -/
def induceComplInlJoinIso {W₁ W₂ : Type*} [Fintype W₁]
    (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) :
    (G₁.join G₂).induce
      (((Finset.univ.map Function.Embedding.inl : Finset (W₁ ⊕ W₂)) : Set (W₁ ⊕ W₂))ᶜ) ≃g G₂ where
  toFun x :=
    match hx : x.1 with
    | Sum.inl w₁ => False.elim (x.2 (Finset.mem_map.mpr ⟨w₁, Finset.mem_univ w₁, hx.symm⟩))
    | Sum.inr w₂ => w₂
  invFun w₂ := ⟨Sum.inr w₂, by simp⟩
  left_inv x := by
    rcases x with ⟨w₁ | w₂, hx⟩
    · exact False.elim (hx (Finset.mem_map.mpr ⟨w₁, Finset.mem_univ w₁, rfl⟩))
    · rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨w₁ | a, hx⟩
    · exact False.elim (hx (Finset.mem_map.mpr ⟨w₁, Finset.mem_univ w₁, rfl⟩))
    · rcases y with ⟨w₁' | b, hy⟩
      · exact False.elim (hy (Finset.mem_map.mpr ⟨w₁', Finset.mem_univ w₁', rfl⟩))
      · change (G₁.join G₂).Adj (Sum.inr a) (Sum.inr b) ↔ G₂.Adj a b
        exact SimpleGraph.join_adj_inr

/-- Evaluation of `induceComplInlJoinIso` on a right-summand vertex `⟨Sum.inr w₂, hw⟩`. -/
@[simp]
theorem induceComplInlJoinIso_apply {W₁ W₂ : Type*} [Fintype W₁]
    (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) (w₂ : W₂)
    (hw : (Sum.inr w₂ : W₁ ⊕ W₂) ∈
      (((Finset.univ.map Function.Embedding.inl : Finset (W₁ ⊕ W₂)) : Set (W₁ ⊕ W₂))ᶜ)) :
    induceComplInlJoinIso G₁ G₂ ⟨Sum.inr w₂, hw⟩ = w₂ := by
  simp [induceComplInlJoinIso]

/-- Evaluation of `(induceComplInlJoinIso G₁ G₂).symm` on `w₂ : W₂`. -/
@[simp]
theorem induceComplInlJoinIso_symm_apply {W₁ W₂ : Type*} [Fintype W₁]
    (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) (w₂ : W₂) :
    (induceComplInlJoinIso G₁ G₂).symm w₂ = ⟨Sum.inr w₂, by simp⟩ := by
  simp [induceComplInlJoinIso]

/-- Left-block coordinate formula for the combinatorial Laplacian of `G.join H`:
`((G.join H).lapMatrix ℝ *ᵥ x) (Sum.inl v)` equals
`(G.lapMatrix ℝ *ᵥ (x ∘ Sum.inl)) v + |W| * x (Sum.inl v) - ∑ w : W, x (Sum.inr w)`. -/
theorem lapMatrix_join_mulVec_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (x : V ⊕ W → ℝ) (v : V) :
    ((G.join H).lapMatrix ℝ *ᵥ x) (Sum.inl v) =
      (G.lapMatrix ℝ *ᵥ (x ∘ Sum.inl)) v + (Fintype.card W : ℝ) * x (Sum.inl v) -
        ∑ w : W, x (Sum.inr w) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, degree_join_inl, neighborFinset_join_inl,
    Finset.sum_union (Finset.disjoint_map_inl_map_inr _ _), Finset.sum_map, Finset.sum_map,
    SimpleGraph.lapMatrix_mulVec_apply]
  simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, Function.comp_apply,
    Nat.cast_add]
  ring

/-- Right-block coordinate formula for the combinatorial Laplacian of `G.join H`:
`((G.join H).lapMatrix ℝ *ᵥ x) (Sum.inr w)` equals
`(H.lapMatrix ℝ *ᵥ (x ∘ Sum.inr)) w + |V| * x (Sum.inr w) - ∑ v : V, x (Sum.inl v)`. -/
theorem lapMatrix_join_mulVec_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (x : V ⊕ W → ℝ) (w : W) :
    ((G.join H).lapMatrix ℝ *ᵥ x) (Sum.inr w) =
      (H.lapMatrix ℝ *ᵥ (x ∘ Sum.inr)) w + (Fintype.card V : ℝ) * x (Sum.inr w) -
        ∑ v : V, x (Sum.inl v) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, degree_join_inr, neighborFinset_join_inr,
    Finset.sum_union (Finset.disjoint_map_inl_map_inr _ _), Finset.sum_map, Finset.sum_map,
    SimpleGraph.lapMatrix_mulVec_apply]
  simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, Function.comp_apply,
    Nat.cast_add]
  ring

end JoinLaplacianAction

/-! ### 2. Orthonormal Eigenbasis and Complete Laplacian Spectrum of `G.join H` -/

section JoinSpectrum

private lemma multiset_eigenvalues₀_eq_of_orthonormalBasis
    {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    {A : Matrix U U ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ U)) (μ : ι → ℝ)
    (hBeig : ∀ k : ι, A *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    Multiset.map hA.eigenvalues₀ Finset.univ.val = Multiset.map μ Finset.univ.val := by
  classical
  let T : Module.End ℝ (EuclideanSpace ℝ U) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun U ℝ).toBasis
        (EuclideanSpace.basisFun U ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have hTj : T (B j) = μ j • B j := by
      apply PiLp.ext
      intro x
      simp only [T, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig j) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : ι, (Polynomial.X - Polynomial.C (μ k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal μ).charpoly = T.charpoly := by
      rw [← hT_B, LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
  have hroots : A.charpoly.roots = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hA_roots := hA.roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hA_roots
  exact hA_roots.symm.trans hroots

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone
    {U : Type*} [Fintype U] [DecidableEq U] {A : Matrix U U ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card U)) ℝ (EuclideanSpace ℝ U))
    (μ : Fin (Fintype.card U) → ℝ) (hμ : Antitone μ)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    hA.eigenvalues₀ = μ := by
  have hmult := multiset_eigenvalues₀_eq_of_orthonormalBasis hA B μ hBeig
  have hperm : List.Perm (List.ofFn hA.eigenvalues₀) (List.ofFn μ) := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map, hmult]
  exact List.ofFn_inj.mp <|
    hperm.eq_of_sortedGE (List.sortedGE_ofFn_iff.mpr hA.eigenvalues₀_antitone)
      (List.sortedGE_ofFn_iff.mpr hμ)

private lemma exists_meanZero_orthonormal_lapMatrix_eigenfamily
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ u : Fin (Fintype.card V - 1) → EuclideanSpace ℝ V,
      Orthonormal ℝ u ∧
      (∀ j, ∑ v : V, (u j) v = 0) ∧
      (∀ j, G.lapMatrix ℝ *ᵥ ⇑(u j) =
        G.lapMatrixEigenvalues ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ • ⇑(u j)) := by
  set n : ℕ := Fintype.card V
  have hn_pos_nat : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let Wsub : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) x
  have hW_inv : ∀ v ∈ Wsub, L v ∈ Wsub := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : Wsub →ₗ[ℝ] Wsub := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀
    simp [ones] at hv₀
  have hm : Module.finrank ℝ Wsub = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ Wsub = n at hadd
    omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ Wsub := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by
    rw [PiLp.inner_apply]
    simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by
    dsimp [B]
    rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin n, G.lapMatrix ℝ *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]
    by_cases hk : k.val < n - 1
    · simp only [Bvec, lam, hk, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
    · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp (show L (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let w : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg w
    have heig : G.lapMatrix ℝ *ᵥ w = lamW j • w :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hw1 : w ⬝ᵥ w = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : Wsub)‖ ^ 2 = 1
        rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, w, Real.norm_eq_abs, sq_abs] using hnorm
    simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hw1, mul_one] using hpsd
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      exact hLW_symm.eigenvalues_antitone hm hij
    · by_cases hi : i.val < n - 1
      · simp only [lam, hi, hj, ↓reduceDIte]
        exact hlamW_nn ⟨i.val, hi⟩
      · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
  have heig0 : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (G.isHermitian_lapMatrix ℝ) B lam hlam_anti hBeig
  refine ⟨fun j ↦ (bW j : EuclideanSpace ℝ V), ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp bW.orthonormal i j
  · intro j
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW j).2
    rw [PiLp.inner_apply] at horth
    simpa [ones] using horth
  · intro j
    have heig_j : G.lapMatrix ℝ *ᵥ ⇑(bW j : EuclideanSpace ℝ V) =
        lamW j • ⇑(bW j : EuclideanSpace ℝ V) :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hj_lt : j.val < n - 1 := j.isLt
    have hlam_eq : lamW j = G.lapMatrixEigenvalues ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ := by
      rw [G.lapMatrixEigenvalues_def, heig0]
      simp [lam, hj_lt]
    rwa [← hlam_eq]

private lemma inner_toLp_sumElim {V W : Type*} [Fintype V] [Fintype W]
    (f₁ g₁ : V → ℝ) (f₂ g₂ : W → ℝ) :
    ⟪WithLp.toLp 2 (Sum.elim f₁ f₂), WithLp.toLp 2 (Sum.elim g₁ g₂)⟫_ℝ =
      (∑ v : V, f₁ v * g₁ v) + (∑ w : W, f₂ w * g₂ w) := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Fintype.sum_sum_type]
  simp [mul_comm]

private lemma lapMatrix_mulVec_const_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    G.lapMatrix ℝ *ᵥ (fun _ : V ↦ a) = 0 := by
  have hconst : (fun _ : V ↦ a) = a • (1 : V → ℝ) := by ext; simp
  rw [hconst, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]

private lemma lapMatrix_join_mulVec_bipartite_contrast
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {a b : ℝ} (hab : (Fintype.card V : ℝ) * a + (Fintype.card W : ℝ) * b = 0) :
    (G.join H).lapMatrix ℝ *ᵥ Sum.elim (fun _ : V ↦ a) (fun _ : W ↦ b) =
      ((Fintype.card V : ℝ) + (Fintype.card W : ℝ)) •
        Sum.elim (fun _ : V ↦ a) (fun _ : W ↦ b) := by
  ext (v | w)
  · rw [lapMatrix_join_mulVec_inl]
    have hcomp : Sum.elim (fun _ : V ↦ a) (fun _ : W ↦ b) ∘ Sum.inl = fun _ : V ↦ a := rfl
    rw [hcomp, lapMatrix_mulVec_const_eq_zero]
    simp only [Pi.zero_apply, zero_add, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    linarith
  · rw [lapMatrix_join_mulVec_inr]
    have hcomp : Sum.elim (fun _ : V ↦ a) (fun _ : W ↦ b) ∘ Sum.inr = fun _ : W ↦ b := rfl
    rw [hcomp, lapMatrix_mulVec_const_eq_zero]
    simp only [Pi.zero_apply, zero_add, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    linarith

private abbrev JoinEigenIdx (V W : Type*) [Fintype V] [Fintype W] : Type :=
  Fin 2 ⊕ Fin (Fintype.card V - 1) ⊕ Fin (Fintype.card W - 1)

private lemma exists_join_orthonormal_lapMatrix_eigenbasis
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ∃ (B : OrthonormalBasis (JoinEigenIdx V W) ℝ (EuclideanSpace ℝ (V ⊕ W)))
      (μ : JoinEigenIdx V W → ℝ),
      μ (Sum.inl 0) = ((Fintype.card V + Fintype.card W : ℕ) : ℝ) ∧
      μ (Sum.inl 1) = 0 ∧
      (∀ z : V ⊕ W, B (Sum.inl 1) z =
        1 / Real.sqrt ((Fintype.card V + Fintype.card W : ℕ) : ℝ)) ∧
      (∀ j : Fin (Fintype.card V - 1),
        μ (Sum.inr (Sum.inl j)) =
          G.lapMatrixEigenvalues ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ + (Fintype.card W : ℝ)) ∧
      (∀ k : Fin (Fintype.card W - 1),
        μ (Sum.inr (Sum.inr k)) =
          (Fintype.card V : ℝ) + H.lapMatrixEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) ∧
      (∀ idx : JoinEigenIdx V W,
        (G.join H).lapMatrix ℝ *ᵥ ⇑(B idx) = μ idx • ⇑(B idx)) := by
  obtain ⟨uG, huG_orth, huG_sum, huG_eig⟩ := exists_meanZero_orthonormal_lapMatrix_eigenfamily G
  obtain ⟨uH, huH_orth, huH_sum, huH_eig⟩ := exists_meanZero_orthonormal_lapMatrix_eigenfamily H
  let n : ℕ := Fintype.card V
  let m : ℕ := Fintype.card W
  have hn_pos : 0 < n := Fintype.card_pos
  have hm_pos : 0 < m := Fintype.card_pos
  let N : ℝ := (n : ℝ)
  let M : ℝ := (m : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hn_pos
  have hM_pos : 0 < M := Nat.cast_pos.mpr hm_pos
  have hNM_pos : 0 < N + M := add_pos hN_pos hM_pos
  have hprod_pos : 0 < N * M * (N + M) := mul_pos (mul_pos hN_pos hM_pos) hNM_pos
  let s : ℝ := Real.sqrt (N * M * (N + M))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  let a : ℝ := M / s
  let b : ℝ := -N / s
  let c : ℝ := 1 / Real.sqrt (((n + m : ℕ) : ℝ))
  have hNM_cast : (((n + m : ℕ) : ℝ)) = N + M := Nat.cast_add n m
  let vec : JoinEigenIdx V W → EuclideanSpace ℝ (V ⊕ W)
    | Sum.inl 0 => WithLp.toLp 2 (Sum.elim (fun _ : V ↦ a) (fun _ : W ↦ b))
    | Sum.inl 1 => WithLp.toLp 2 (Sum.elim (fun _ : V ↦ c) (fun _ : W ↦ c))
    | Sum.inr (Sum.inl j) => WithLp.toLp 2 (Sum.elim ⇑(uG j) 0)
    | Sum.inr (Sum.inr k) => WithLp.toLp 2 (Sum.elim 0 ⇑(uH k))
  let μ : JoinEigenIdx V W → ℝ
    | Sum.inl 0 => ((n + m : ℕ) : ℝ)
    | Sum.inl 1 => 0
    | Sum.inr (Sum.inl j) =>
        G.lapMatrixEigenvalues ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ + M
    | Sum.inr (Sum.inr k) =>
        N + H.lapMatrixEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩
  have hab : N * a + M * b = 0 := by
    dsimp [a, b]
    ring
  have hab_norm : N * (a * a) + M * (b * b) = 1 := by
    have hs_sq : s ^ 2 = N * M * (N + M) := Real.sq_sqrt hprod_pos.le
    dsimp [a, b]
    field_simp [hs_ne]
    linarith [hs_sq]
  have hc_norm : N * (c * c) + M * (c * c) = 1 := by
    have hrt_ne : Real.sqrt (((n + m : ℕ) : ℝ)) ≠ 0 := by
      rw [hNM_cast]
      exact (Real.sqrt_pos.mpr hNM_pos).ne'
    dsimp [c]
    field_simp [hrt_ne]
    rw [hNM_cast, Real.sq_sqrt hNM_pos.le]
  have horth_const_left : ∀ (α β : ℝ) (j : Fin (Fintype.card V - 1)),
      ⟪WithLp.toLp 2 (Sum.elim (fun _ : V ↦ α) (fun _ : W ↦ β)),
        WithLp.toLp 2 (Sum.elim ⇑(uG j) 0)⟫_ℝ = 0 := fun α β j ↦ by
    rw [inner_toLp_sumElim]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    rw [huG_sum j, mul_zero]
  have horth_const_right : ∀ (α β : ℝ) (k : Fin (Fintype.card W - 1)),
      ⟪WithLp.toLp 2 (Sum.elim (fun _ : V ↦ α) (fun _ : W ↦ β)),
        WithLp.toLp 2 (Sum.elim 0 ⇑(uH k))⟫_ℝ = 0 := fun α β k ↦ by
    rw [inner_toLp_sumElim]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
    rw [huH_sum k, mul_zero]
  have hvec_orth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro x y
    rcases x with (i | j | k) <;> rcases y with (i' | j' | k')
    · fin_cases i <;> fin_cases i'
      · change ⟪vec (Sum.inl 0), vec (Sum.inl 0)⟫_ℝ =
          if (Sum.inl (0 : Fin 2) : JoinEigenIdx V W) = Sum.inl 0 then 1 else 0
        simp only [vec, ↓reduceIte, inner_toLp_sumElim, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        exact hab_norm
      · change ⟪vec (Sum.inl 0), vec (Sum.inl 1)⟫_ℝ =
          if (Sum.inl (0 : Fin 2) : JoinEigenIdx V W) = Sum.inl 1 then 1 else 0
        split_ifs with h01
        · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h01))
        · dsimp only [vec]
          rw [inner_toLp_sumElim]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          calc N * (a * c) + M * (b * c) = (N * a + M * b) * c := by ring
            _ = 0 := by rw [hab, zero_mul]
      · change ⟪vec (Sum.inl 1), vec (Sum.inl 0)⟫_ℝ =
          if (Sum.inl (1 : Fin 2) : JoinEigenIdx V W) = Sum.inl 0 then 1 else 0
        split_ifs with h10
        · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (Sum.inl.inj h10))
        · dsimp only [vec]
          rw [inner_toLp_sumElim]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          calc N * (c * a) + M * (c * b) = (N * a + M * b) * c := by ring
            _ = 0 := by rw [hab, zero_mul]
      · change ⟪vec (Sum.inl 1), vec (Sum.inl 1)⟫_ℝ =
          if (Sum.inl (1 : Fin 2) : JoinEigenIdx V W) = Sum.inl 1 then 1 else 0
        simp only [vec, ↓reduceIte, inner_toLp_sumElim, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        exact hc_norm
    · simp only [reduceCtorEq, ↓reduceIte]
      fin_cases i
      · exact horth_const_left a b j'
      · exact horth_const_left c c j'
    · simp only [reduceCtorEq, ↓reduceIte]
      fin_cases i
      · exact horth_const_right a b k'
      · exact horth_const_right c c k'
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      fin_cases i'
      · exact horth_const_left a b j
      · exact horth_const_left c c j
    · simp only [vec, Sum.inr.injEq, Sum.inl.injEq]
      rw [inner_toLp_sumElim]
      have hinnerG : ∑ v : V, (uG j) v * (uG j') v = ⟪uG j, uG j'⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp [mul_comm]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hinnerG]
      exact orthonormal_iff_ite.mp huG_orth j j'
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte, vec]
      rw [inner_toLp_sumElim]
      simp
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      fin_cases i'
      · exact horth_const_right a b k
      · exact horth_const_right c c k
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte, vec]
      rw [inner_toLp_sumElim]
      simp
    · simp only [vec, Sum.inr.injEq]
      rw [inner_toLp_sumElim]
      have hinnerH : ∑ w : W, (uH k) w * (uH k') w = ⟪uH k, uH k'⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp [mul_comm]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hinnerH]
      exact orthonormal_iff_ite.mp huH_orth k k'
  have hcard : Fintype.card (JoinEigenIdx V W) = Module.finrank ℝ (EuclideanSpace ℝ (V ⊕ W)) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    change 2 + (n - 1 + (m - 1)) = n + m
    omega
  let B : OrthonormalBasis (JoinEigenIdx V W) ℝ (EuclideanSpace ℝ (V ⊕ W)) :=
    OrthonormalBasis.mk hvec_orth
      (hvec_orth.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hB_apply : ∀ idx, B idx = vec idx := fun idx ↦ by
    dsimp [B]
    rw [OrthonormalBasis.coe_mk]
  refine ⟨B, μ, rfl, rfl, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  · intro z
    rw [hB_apply (Sum.inl 1)]
    rcases z with v | w <;> rfl
  · intro idx
    rw [hB_apply idx]
    rcases idx with (i | j | k)
    · fin_cases i
      · change (G.join H).lapMatrix ℝ *ᵥ Sum.elim (fun _ : V ↦ a) (fun _ : W ↦ b) =
          (((n + m : ℕ) : ℝ)) • Sum.elim (fun _ : V ↦ a) (fun _ : W ↦ b)
        rw [hNM_cast]
        exact lapMatrix_join_mulVec_bipartite_contrast G H hab
      · change (G.join H).lapMatrix ℝ *ᵥ Sum.elim (fun _ : V ↦ c) (fun _ : W ↦ c) =
          (0 : ℝ) • Sum.elim (fun _ : V ↦ c) (fun _ : W ↦ c)
        rw [zero_smul]
        have hconst : Sum.elim (fun _ : V ↦ c) (fun _ : W ↦ c) = fun _ : V ⊕ W ↦ c := by
          ext (v | w) <;> rfl
        rw [hconst, lapMatrix_mulVec_const_eq_zero]
    · change (G.join H).lapMatrix ℝ *ᵥ Sum.elim ⇑(uG j) (0 : W → ℝ) =
        (G.lapMatrixEigenvalues ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ + M) •
          Sum.elim ⇑(uG j) (0 : W → ℝ)
      ext (v | w)
      · rw [lapMatrix_join_mulVec_inl]
        have hcomp : Sum.elim (⇑(uG j)) (0 : W → ℝ) ∘ Sum.inl = ⇑(uG j) := rfl
        rw [hcomp, huG_eig j]
        simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
          Finset.sum_const_zero, sub_zero, M, m]
        ring
      · rw [lapMatrix_join_mulVec_inr]
        have hcomp : Sum.elim (⇑(uG j)) (0 : W → ℝ) ∘ Sum.inr = (0 : W → ℝ) := rfl
        rw [hcomp, Matrix.mulVec_zero]
        simp [huG_sum j]
    · change (G.join H).lapMatrix ℝ *ᵥ Sum.elim (0 : V → ℝ) ⇑(uH k) =
        (N + H.lapMatrixEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) •
          Sum.elim (0 : V → ℝ) ⇑(uH k)
      ext (v | w)
      · rw [lapMatrix_join_mulVec_inl]
        have hcomp : Sum.elim (0 : V → ℝ) (⇑(uH k)) ∘ Sum.inl = (0 : V → ℝ) := rfl
        rw [hcomp, Matrix.mulVec_zero]
        simp [huH_sum k]
      · rw [lapMatrix_join_mulVec_inr]
        have hcomp : Sum.elim (0 : V → ℝ) (⇑(uH k)) ∘ Sum.inr = ⇑(uH k) := rfl
        rw [hcomp, huH_eig k]
        simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
          Finset.sum_const_zero, sub_zero, N, n]
        ring

private def castPredEmb {n : ℕ} : Fin (n - 1) ↪ Fin n where
  toFun j := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

private lemma finset_map_castPredEmb_eq_erase_last {n : ℕ} (hn : 0 < n) :
    (Finset.univ : Finset (Fin (n - 1))).map castPredEmb =
      Finset.univ.erase (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, castPredEmb,
    and_true, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hj_val : j.val = i.val := hj
    have hj_lt := j.isLt
    omega
  · intro hne
    have hne' : i.val ≠ n - 1 := hne
    have hi := i.isLt
    exact ⟨⟨i.val, by omega⟩, rfl⟩

/-- Complete combinatorial Laplacian eigenvalue multiset of the graph join `G.join H`:
for nonempty finite graphs `G` on `V` (`|V| = n`) and `H` on `W` (`|W| = n'`), the Laplacian
eigenvalues of `G.join H` (counted with multiplicity) are `n + n'`, `0`, `μ_i^G + n'` for the
first `n - 1` eigenvalues of `G`, and `n + μ_j^H` for the first `n' - 1` eigenvalues of `H`. -/
theorem multiset_lapMatrixEigenvalues_join
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Multiset.map (G.join H).lapMatrixEigenvalues Finset.univ.val =
      ({((Fintype.card V + Fintype.card W : ℕ) : ℝ), 0} : Multiset ℝ) +
        ((Finset.univ.erase ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩).val.map
          fun i ↦ G.lapMatrixEigenvalues i + (Fintype.card W : ℝ)) +
        ((Finset.univ.erase ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩).val.map
          fun j ↦ (Fintype.card V : ℝ) + H.lapMatrixEigenvalues j) := by
  obtain ⟨B, μ, hμ0, hμ1, _, hμG, hμH, hBeig⟩ := exists_join_orthonormal_lapMatrix_eigenbasis G H
  rw [(G.join H).lapMatrixEigenvalues_def,
    multiset_eigenvalues₀_eq_of_orthonormalBasis ((G.join H).isHermitian_lapMatrix ℝ) B μ hBeig]
  have huniv_sum : ∀ (α β : Type) [Fintype α] [Fintype β],
      (Finset.univ : Finset (α ⊕ β)).val =
        Multiset.map Sum.inl (Finset.univ : Finset α).val +
          Multiset.map Sum.inr (Finset.univ : Finset β).val := fun α β _ _ ↦ by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum]
    rfl
  rw [huniv_sum (Fin 2), huniv_sum (Fin (Fintype.card V - 1)) (Fin (Fintype.card W - 1)),
    Multiset.map_add, Multiset.map_add, Multiset.map_add, ← add_assoc]
  have hpart0 :
      Multiset.map μ (Multiset.map Sum.inl (Finset.univ : Finset (Fin 2)).val) =
        ({((Fintype.card V + Fintype.card W : ℕ) : ℝ), 0} : Multiset ℝ) := by
    have hfin2 : (Finset.univ : Finset (Fin 2)).val = {0, 1} := rfl
    rw [hfin2, Multiset.map_map]
    simp [hμ0, hμ1]
  have hpartG :
      Multiset.map μ
        (Multiset.map Sum.inr
          (Multiset.map Sum.inl (Finset.univ : Finset (Fin (Fintype.card V - 1))).val)) =
        (Finset.univ.erase
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩).val.map
          fun i ↦ G.lapMatrixEigenvalues i + (Fintype.card W : ℝ) := by
    rw [← finset_map_castPredEmb_eq_erase_last (Fintype.card_pos (α := V)), Finset.map_val,
      Multiset.map_map, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ ↦ hμG j
  have hpartH :
      Multiset.map μ
        (Multiset.map Sum.inr
          (Multiset.map Sum.inr (Finset.univ : Finset (Fin (Fintype.card W - 1))).val)) =
        (Finset.univ.erase
          ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩).val.map
          fun j ↦ (Fintype.card V : ℝ) + H.lapMatrixEigenvalues j := by
    rw [← finset_map_castPredEmb_eq_erase_last (Fintype.card_pos (α := W)), Finset.map_val,
      Multiset.map_map, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun k _ ↦ hμH k
  rw [hpart0, hpartG, hpartH]

private lemma multiset_ascLapEigenvalue_eq_lapMatrixEigenvalues
    {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] :
    Multiset.map K.ascLapEigenvalue Finset.univ.val =
      Multiset.map K.lapMatrixEigenvalues Finset.univ.val := by
  have hcomp : K.ascLapEigenvalue = K.lapMatrixEigenvalues ∘ Fin.revPerm := by
    ext i
    rw [SimpleGraph.ascLapEigenvalue_apply, K.lapMatrixEigenvalues_def]
    rfl
  rw [hcomp, ← Multiset.map_map, Multiset.map_univ_val_equiv Fin.revPerm]

private lemma multiset_erase_zero_map_rev {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).val.map fun i ↦ f i.rev) =
      (Finset.univ.erase (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)).val.map f := by
  have hrev0 : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    ext
    simp
  have hmap :
      (Finset.univ.erase (⟨0, hn⟩ : Fin n)).map Fin.revPerm.toEmbedding =
        Finset.univ.erase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    ext i
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Equiv.toEmbedding_apply, Fin.revPerm_apply]
    refine ⟨?_, fun hne ↦ ⟨i.rev, ?_, Fin.rev_rev i⟩⟩
    · rintro ⟨j, hj, rfl⟩
      intro h
      exact hj <| by
        simpa [Fin.rev_rev] using (congrArg Fin.rev h).trans (congrArg Fin.rev hrev0).symm
    · intro h0
      exact hne (by simpa [Fin.rev_rev] using (congrArg Fin.rev h0).trans hrev0)
  rw [← hmap, Finset.map_val, Multiset.map_map]
  rfl

/-- Decidability-free ascending-spectrum formulation of the Laplacian join eigenvalue multiset:
on nonempty finite vertex types `V` and `W`, the multiset of ascending Laplacian eigenvalues
`(G.join H).ascLapEigenvalue` splits into `{|V| + |W|, 0}` together with the non-trivial ascending
eigenvalues of `G` shifted by `|W|` and those of `H` shifted by `|V|`. -/
theorem multiset_ascLapEigenvalue_join
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Multiset.map (G.join H).ascLapEigenvalue Finset.univ.val =
      ({((Fintype.card V + Fintype.card W : ℕ) : ℝ), 0} : Multiset ℝ) +
        ((Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map
          fun i ↦ G.ascLapEigenvalue i + (Fintype.card W : ℝ)) +
        ((Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map
          fun j ↦ (Fintype.card V : ℝ) + H.ascLapEigenvalue j) := by
  classical
  rw [multiset_ascLapEigenvalue_eq_lapMatrixEigenvalues (G.join H),
    multiset_lapMatrixEigenvalues_join G H]
  have hG_part :
      ((Finset.univ.erase ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩).val.map
        fun i ↦ G.lapMatrixEigenvalues i + (Fintype.card W : ℝ)) =
      ((Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map
        fun i ↦ G.ascLapEigenvalue i + (Fintype.card W : ℝ)) := by
    simp_rw [SimpleGraph.ascLapEigenvalue_apply, ← SimpleGraph.lapMatrixEigenvalues_def]
    exact (multiset_erase_zero_map_rev Fintype.card_pos
      (fun i ↦ G.lapMatrixEigenvalues i + (Fintype.card W : ℝ))).symm
  have hH_part :
      ((Finset.univ.erase ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩).val.map
        fun j ↦ (Fintype.card V : ℝ) + H.lapMatrixEigenvalues j) =
      ((Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map
        fun j ↦ (Fintype.card V : ℝ) + H.ascLapEigenvalue j) := by
    simp_rw [SimpleGraph.ascLapEigenvalue_apply, ← SimpleGraph.lapMatrixEigenvalues_def]
    exact (multiset_erase_zero_map_rev Fintype.card_pos
      (fun j ↦ (Fintype.card V : ℝ) + H.lapMatrixEigenvalues j)).symm
  rw [hG_part, hH_part]

end JoinSpectrum

/-! ### 3. Spectral Radius and Algebraic Connectivity of `G.join H` -/

section JoinSpectralInvariants

/-- On nonempty finite vertex types `V` and `W`, the Laplacian spectral radius of `G.join H` equals
`|V| + |W|`. -/
theorem maxLapEigenvalue_join {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).maxLapEigenvalue = (Fintype.card V + Fintype.card W : ℝ) := by
  classical
  refine le_antisymm ?_ ?_
  · simpa [Fintype.card_sum, Nat.cast_add] using SimpleGraph.maxLapEigenvalue_le_card (G.join H)
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    let x : V ⊕ W → ℝ :=
      Sum.elim (fun _ : V ↦ (Fintype.card W : ℝ)) (fun _ : W ↦ -(Fintype.card V : ℝ))
    have hx_ne : x ≠ 0 := by
      intro h0
      have hv := congr_fun h0 (Sum.inl v₀)
      have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simp only [x, Sum.elim_inl, Pi.zero_apply] at hv
      linarith
    have hx_eig :
        (G.join H).lapMatrix ℝ *ᵥ x = ((Fintype.card V : ℝ) + (Fintype.card W : ℝ)) • x :=
      lapMatrix_join_mulVec_bipartite_contrast G H (by ring)
    exact SimpleGraph.le_maxLapEigenvalue_of_eigenvector (G.join H) hx_ne hx_eig

/-- Any disconnected finite graph has algebraic connectivity `0`. -/
theorem algebraicConnectivity_eq_zero_of_not_connected {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : ¬ H.Connected) :
    H.algebraicConnectivity = 0 := by
  by_cases hsub : Subsingleton W
  · exact SimpleGraph.algebraicConnectivity_of_subsingleton H
  · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
    have hnpos : ¬ 0 < H.algebraicConnectivity := by
      rwa [SimpleGraph.algebraicConnectivity_pos_iff_connected]
    exact le_antisymm (not_lt.mp hnpos) (SimpleGraph.algebraicConnectivity_nonneg H)

private lemma lapMatrixEigenvalues_penultimate_eq_algebraicConnectivity
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrixEigenvalues ⟨Fintype.card V - 2, by have := Fintype.one_lt_card (α := V); omega⟩ =
      G.algebraicConnectivity := by
  rw [← SimpleGraph.ascLapEigenvalue_one_eq_algebraicConnectivity G,
    SimpleGraph.ascLapEigenvalue_apply, G.lapMatrixEigenvalues_def]
  congr 1

private lemma algebraicConnectivity_le_lapMatrixEigenvalues_of_lt_pred
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : Fin (Fintype.card V - 1)) :
    G.algebraicConnectivity ≤ G.lapMatrixEigenvalues ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ := by
  rw [← lapMatrixEigenvalues_penultimate_eq_algebraicConnectivity G]
  refine G.lapMatrixEigenvalues_antitone (Fin.le_def.mpr ?_)
  change j.val ≤ Fintype.card V - 2
  have := j.isLt
  omega

/-- On nontrivial finite vertex types `V` and `W`, the algebraic connectivity of `G.join H` equals
`min (G.algebraicConnectivity + |W|) (|V| + H.algebraicConnectivity)`. -/
theorem algebraicConnectivity_join_of_nontrivial
    {V W : Type*} [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).algebraicConnectivity =
      min (G.algebraicConnectivity + (Fintype.card W : ℝ))
        ((Fintype.card V : ℝ) + H.algebraicConnectivity) := by
  classical
  obtain ⟨B, μ, hμ0, _, hB1, hμG, hμH, hBeig⟩ := exists_join_orthonormal_lapMatrix_eigenbasis G H
  have hV2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hW2 : 2 ≤ Fintype.card W := Fintype.one_lt_card
  let jmin : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2, by omega⟩
  let kmin : Fin (Fintype.card W - 1) := ⟨Fintype.card W - 2, by omega⟩
  have hjmin_eq : μ (Sum.inr (Sum.inl jmin)) = G.algebraicConnectivity + (Fintype.card W : ℝ) := by
    rw [hμG jmin, lapMatrixEigenvalues_penultimate_eq_algebraicConnectivity G]
  have hkmin_eq : μ (Sum.inr (Sum.inr kmin)) = (Fintype.card V : ℝ) + H.algebraicConnectivity := by
    rw [hμH kmin, lapMatrixEigenvalues_penultimate_eq_algebraicConnectivity H]
  have haG_le : G.algebraicConnectivity ≤ (Fintype.card V : ℝ) :=
    (SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue G).trans
      (SimpleGraph.maxLapEigenvalue_le_card G)
  refine SimpleGraph.algebraicConnectivity_eq_of_orthonormalBasis (G.join H) B μ (Sum.inl 1)
    (min (G.algebraicConnectivity + (Fintype.card W : ℝ))
      ((Fintype.card V : ℝ) + H.algebraicConnectivity)) hBeig hB1 ?_ ?_
  · intro idx hne
    rcases idx with (i | j | k)
    · fin_cases i
      · change min (G.algebraicConnectivity + (Fintype.card W : ℝ))
          ((Fintype.card V : ℝ) + H.algebraicConnectivity) ≤ μ (Sum.inl 0)
        rw [hμ0, Nat.cast_add]
        exact (min_le_left _ _).trans (by linarith)
      · exact False.elim (hne rfl)
    · rw [hμG j]
      have hj_le := algebraicConnectivity_le_lapMatrixEigenvalues_of_lt_pred G j
      exact (min_le_left _ _).trans (by linarith)
    · rw [hμH k]
      have hk_le := algebraicConnectivity_le_lapMatrixEigenvalues_of_lt_pred H k
      exact (min_le_right _ _).trans (by linarith)
  · rcases le_total (G.algebraicConnectivity + (Fintype.card W : ℝ))
      ((Fintype.card V : ℝ) + H.algebraicConnectivity) with hle | hle
    · exact ⟨Sum.inr (Sum.inl jmin), by simp, by rw [hjmin_eq, min_eq_left hle]⟩
    · exact ⟨Sum.inr (Sum.inr kmin), by simp, by rw [hkmin_eq, min_eq_right hle]⟩

/-- When `V` is nonempty, `W` is nontrivial, and `H` is disconnected, the algebraic connectivity
of `G.join H` equals `min (G.algebraicConnectivity + |W|) |V|`. -/
theorem algebraicConnectivity_join_eq_min_of_not_connected
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hH : ¬ H.Connected) :
    (G.join H).algebraicConnectivity =
      min (G.algebraicConnectivity + (Fintype.card W : ℝ)) (Fintype.card V : ℝ) := by
  have hH0 : H.algebraicConnectivity = 0 := algebraicConnectivity_eq_zero_of_not_connected hH
  by_cases hsub : Subsingleton V
  · classical
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hcardV : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨v₀, fun v ↦ hsub.elim v v₀⟩
    have hW2 : (2 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := W)
    have hG0 : G.algebraicConnectivity = 0 := SimpleGraph.algebraicConnectivity_of_subsingleton G
    obtain ⟨B, μ, hμ0, _, hB1, _, hμH, hBeig⟩ := exists_join_orthonormal_lapMatrix_eigenbasis G H
    let kmin : Fin (Fintype.card W - 1) :=
      ⟨Fintype.card W - 2, by have := Fintype.one_lt_card (α := W); omega⟩
    have hkmin_eq : μ (Sum.inr (Sum.inr kmin)) = (Fintype.card V : ℝ) := by
      rw [hμH kmin, lapMatrixEigenvalues_penultimate_eq_algebraicConnectivity H, hH0, add_zero]
    have hjoin_eq : (G.join H).algebraicConnectivity = (Fintype.card V : ℝ) := by
      refine SimpleGraph.algebraicConnectivity_eq_of_orthonormalBasis (G.join H) B μ (Sum.inl 1)
        (Fintype.card V : ℝ) hBeig hB1 ?_ ⟨Sum.inr (Sum.inr kmin), by simp, hkmin_eq⟩
      intro idx hne
      rcases idx with (i | j | k)
      · fin_cases i
        · change (Fintype.card V : ℝ) ≤ μ (Sum.inl 0)
          rw [hμ0, Nat.cast_add]
          linarith
        · exact False.elim (hne rfl)
      · exact False.elim (by have := j.isLt; omega)
      · rw [hμH k]
        linarith [H.lapMatrixEigenvalues_nonneg ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩]
    rw [hjoin_eq, hG0, zero_add, eq_comm, min_eq_right_iff, hcardV, Nat.cast_one]
    linarith
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    rw [algebraicConnectivity_join_of_nontrivial G H, hH0, add_zero]

/-- When `V` is nonempty, `W` is nontrivial, and `H` is disconnected, the algebraic connectivity
of `G.join H` is at most `|V|`. -/
theorem algebraicConnectivity_join_le_card_of_not_connected
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hH : ¬ H.Connected) :
    (G.join H).algebraicConnectivity ≤ (Fintype.card V : ℝ) := by
  rw [algebraicConnectivity_join_eq_min_of_not_connected G H hH]
  exact min_le_right _ _

/-- When `V` is nonempty, `W` is nontrivial, and `H` is disconnected, the algebraic connectivity
of `G.join H` equals `|V|` if and only if
`2 * |V| - (|V| + |W|) ≤ G.algebraicConnectivity`. -/
theorem algebraicConnectivity_join_eq_card_iff_of_not_connected
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hH : ¬ H.Connected) :
    (G.join H).algebraicConnectivity = (Fintype.card V : ℝ) ↔
      2 * (Fintype.card V : ℝ) - (Fintype.card V + Fintype.card W : ℝ) ≤
        G.algebraicConnectivity := by
  rw [algebraicConnectivity_join_eq_min_of_not_connected G H hH, min_eq_right_iff]
  constructor <;> intro h <;> linarith

/-- Complete algebraic-connectivity summary for `G.join H` with disconnected right factor `H`:
`H.algebraicConnectivity = 0`, `(G.join H).algebraicConnectivity ≤ |V|`, and equality holds if and
only if `2 * |V| - (|V| + |W|) ≤ G.algebraicConnectivity`. -/
theorem algebraicConnectivity_join_of_not_connected
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hH : ¬ H.Connected) :
    H.algebraicConnectivity = 0 ∧
      (G.join H).algebraicConnectivity ≤ (Fintype.card V : ℝ) ∧
      ((G.join H).algebraicConnectivity = (Fintype.card V : ℝ) ↔
        2 * (Fintype.card V : ℝ) - (Fintype.card V + Fintype.card W : ℝ) ≤
          G.algebraicConnectivity) :=
  ⟨algebraicConnectivity_eq_zero_of_not_connected hH,
    algebraicConnectivity_join_le_card_of_not_connected G H hH,
    algebraicConnectivity_join_eq_card_iff_of_not_connected G H hH⟩

private lemma not_connected_bot_of_nontrivial {W : Type*} [Nontrivial W] :
    ¬ (⊥ : SimpleGraph W).Connected := by
  intro hconn
  obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne W
  obtain ⟨p⟩ := hconn w₁ w₂
  cases p with
  | nil => exact hne rfl
  | cons hadj _ => exact hadj

/-- For any nonempty finite graph `G` on `V` and nontrivial `W` satisfying
`2 * |V| - (|V| + |W|) ≤ G.algebraicConnectivity`, the join `G.join (⊥ : SimpleGraph W)`
has algebraic connectivity `|V|`. -/
theorem algebraicConnectivity_join_bot_eq_card
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nontrivial W]
    (G : SimpleGraph V)
    (hG : 2 * (Fintype.card V : ℝ) - (Fintype.card V + Fintype.card W : ℝ) ≤
      G.algebraicConnectivity) :
    (G.join (⊥ : SimpleGraph W)).algebraicConnectivity = (Fintype.card V : ℝ) :=
  (algebraicConnectivity_join_eq_card_iff_of_not_connected G (⊥ : SimpleGraph W)
    not_connected_bot_of_nontrivial).mpr hG

end JoinSpectralInvariants

/-! ### 4. Fiedler Minimum-Degree Bound and Minimum Degree of `G.join ⊥` -/

section MinDegreeJoinBot

/-- On any finite vertex type, every non-complete simple graph `G ≠ ⊤` satisfies
`G.algebraicConnectivity ≤ G.minDegree`. -/
theorem algebraicConnectivity_le_minDegree_of_ne_top
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.minDegree : ℝ) :=
  algebraicConnectivity_le_minDegree hG

/-- If `V` is nonempty, `W` is nontrivial, and
`2 * |V| - (|V| + |W|) ≤ G.algebraicConnectivity`, then the minimum degree of
`G.join (⊥ : SimpleGraph W)` equals `|V|`. -/
theorem minDegree_join_bot
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nontrivial W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 2 * (Fintype.card V : ℝ) - (Fintype.card V + Fintype.card W : ℝ) ≤
      G.algebraicConnectivity) :
    (G.join (⊥ : SimpleGraph W)).minDegree = Fintype.card V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  have : Nonempty (V ⊕ W) := ⟨Sum.inl v₀⟩
  refine le_antisymm ?_ ?_
  · calc (G.join (⊥ : SimpleGraph W)).minDegree
        ≤ (G.join (⊥ : SimpleGraph W)).degree (Sum.inr w₀) :=
          (G.join (⊥ : SimpleGraph W)).minDegree_le_degree (Sum.inr w₀)
      _ = Fintype.card V := by simp [degree_join_inr]
  · refine (G.join (⊥ : SimpleGraph W)).le_minDegree_of_forall_le_degree (Fintype.card V) ?_
    rintro (v | w)
    · rw [degree_join_inl]
      have hW2 : 2 ≤ Fintype.card W := Fintype.one_lt_card
      by_cases hV2 : 2 ≤ Fintype.card V
      · classical
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV2
        by_cases htop : G = ⊤
        · subst htop
          have hdeg_top : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
            convert SimpleGraph.IsRegularOfDegree.top v
          rw [hdeg_top]
          omega
        · have hle_min := hG.trans (algebraicConnectivity_le_minDegree_of_ne_top G htop)
          have hreal : (Fintype.card V : ℝ) ≤ ((G.minDegree + Fintype.card W : ℕ) : ℝ) := by
            rw [Nat.cast_add]
            linarith
          have hnat : Fintype.card V ≤ G.minDegree + Fintype.card W := Nat.cast_le.mp hreal
          exact hnat.trans (Nat.add_le_add_right (G.minDegree_le_degree v) _)
      · have hV1 : Fintype.card V = 1 := by
          have := Fintype.card_pos (α := V)
          omega
        omega
    · simp [degree_join_inr]

end MinDegreeJoinBot

/-! ### 5. Non-Degenerate Extremal-Family Witnesses -/

section Witnesses

/-- Concrete witness on the 4-vertex split graph `K₂ ∨ 2K₁` (`δ = 2`, `n = 4`): it is connected,
non-complete, and simultaneously satisfies `maxLapEigenvalue = 4`, `algebraicConnectivity = 2`,
and `minDegree = 2`. -/
theorem splitGraph_fin_two_fin_two_spectral_and_minDegree :
    let K : SimpleGraph (Fin 2 ⊕ Fin 2) :=
      (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))
    K.Connected ∧
      K.maxLapEigenvalue = 4 ∧
      K.algebraicConnectivity = 2 ∧
      K.minDegree = 2 := by
  intro K
  have hcond :
      2 * (Fintype.card (Fin 2) : ℝ) - (Fintype.card (Fin 2) + Fintype.card (Fin 2) : ℝ) ≤
        (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity := by
    rw [SimpleGraph.algebraicConnectivity_top_fin_two]
    norm_num
  refine ⟨connected_join _ _, ?_, ?_, ?_⟩
  · have h := maxLapEigenvalue_join (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))
    dsimp [K]
    rw [h]
    norm_num
  · simpa [K] using algebraicConnectivity_join_bot_eq_card (W := Fin 2)
      (⊤ : SimpleGraph (Fin 2)) hcond
  · simpa [K] using minDegree_join_bot (W := Fin 2) (⊤ : SimpleGraph (Fin 2)) hcond

end Witnesses

end Papers.arxiv_2301_02981

end
