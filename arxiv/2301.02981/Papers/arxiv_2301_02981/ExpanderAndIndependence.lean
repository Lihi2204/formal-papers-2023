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

public import Papers.arxiv_2301_02981.Defs

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Irregular Expander Mixing and Spectral Independence-Number Bounds

This module formalizes the irregular expander mixing inequality and the three upper bounds on the
independence number `SimpleGraph.indepNum` (together with the semiregular bipartite equality
characterization for the Laplacian spectral-radius bound) underlying `arXiv:2301.02981v1` under
standard Lean axioms:

1. **Volume positivity, degree-volume bounds, and induced-edge double counting**: positivity of
   total volume `G.vol Finset.univ` on non-edgeless graphs (`G ≠ ⊥`), minimum/maximum degree
   enclosures for subset volumes, and the identity
   `(G.interedges X X).card = 2 * (G.induce (X : Set V)).edgeFinset.card`.
2. **Chung's irregular expander mixing inequality (`irregular_expander_mixing`,
   `irregular_expander_mixing_diag`, `vol_mul_vol_le_of_interedges_eq_empty`)**: proved
   unconditionally for all finite simple graphs `G` (trivial when `G = ⊥`, and for `G ≠ ⊥`—
   including disconnected graphs and graphs with isolated vertices—by decomposing degree-weighted
   subset indicators orthogonally along the stationary degree-root vector in `EuclideanSpace ℝ V`
   and restricting the symmetric normalized adjacency operator `SimpleGraph.normSymmAdjMatrix` to
   its orthogonal complement).
3. **Degree-sum independence bound (`indepNum_mul_maxDegree_add_minDegree_le`,
   `indepNum_le_card_mul_maxDegree_div`)**: double-counting edges across the boundary of a maximum
   independent set yields $\alpha_G (\Delta_G + \delta_G) \le n \Delta_G$ unconditionally and
   $\alpha_G \le n \Delta_G / (\Delta_G + \delta_G)$ whenever $G \ne \bot$.
4. **Normalized-Laplacian spectral-shift independence bound (`vol_le_of_isIndepSet`,
   `indepNum_le_two_mul_edges_mul_shift_div`)**: applying the diagonal irregular expander mixing
   bound to a maximum independent set yields $\nu_I \le \frac{\xi}{\xi + 1} \nu_V$ unconditionally
   and $\alpha_G \le \frac{2 m \xi}{\delta_G (\xi + 1)}$ whenever $\delta_G > 0$.
5. **Laplacian spectral-radius independence bound and semiregular equality characterization
   (`indepNum_le_card_mul_maxLap_sub_minDegree_div`,
   `bipartiteCutGraph_semiregular_of_indepSet_card_eq`)**: establishes
   $\alpha_G \le n (\mu_1^G - \delta_G) / \mu_1^G$ for $G \ne \bot$ and proves that equality for an
   independent set $I$ forces the spanning bipartite cut subgraph `bipartiteCutGraph G I` to be
   $(\delta_G, \mu_1^G - \delta_G)$-semiregular.

## Main declarations

- **Volume and interedge foundations**:
  - `Papers.arxiv_2301_02981.vol_univ_pos_of_ne_bot`
  - `Papers.arxiv_2301_02981.two_le_card_of_ne_bot`
  - `Papers.arxiv_2301_02981.card_mul_minDegree_le_vol`
  - `Papers.arxiv_2301_02981.vol_le_card_mul_maxDegree`
  - `Papers.arxiv_2301_02981.card_interedges_self_eq_two_mul_card_edgeFinset_induce`
- **Irregular expander mixing**:
  - `Papers.arxiv_2301_02981.irregular_expander_mixing`
  - `Papers.arxiv_2301_02981.irregular_expander_mixing_diag`
  - `Papers.arxiv_2301_02981.vol_mul_vol_le_of_interedges_eq_empty`
- **Degree-sum independence bound**:
  - `Papers.arxiv_2301_02981.card_mul_maxDegree_add_minDegree_le_of_isIndepSet`
  - `Papers.arxiv_2301_02981.indepNum_mul_maxDegree_add_minDegree_le`
  - `Papers.arxiv_2301_02981.indepNum_le_card_mul_maxDegree_div`
- **Normalized-Laplacian spectral-shift independence bound**:
  - `Papers.arxiv_2301_02981.ne_bot_of_minDegree_pos`
  - `Papers.arxiv_2301_02981.vol_le_of_isIndepSet`
  - `Papers.arxiv_2301_02981.indepNum_le_two_mul_edges_mul_shift_div`
- **Laplacian spectral-radius independence bound and equality characterization**:
  - `Papers.arxiv_2301_02981.indepNum_le_card_mul_maxLap_sub_minDegree_div`
  - `Papers.arxiv_2301_02981.bipartiteCutGraph_semiregular_of_indepSet_card_eq`
  - `Papers.arxiv_2301_02981.bipartiteCutGraph_degree_eq_minDegree_of_indepSet_card_eq`
  - `Papers.arxiv_2301_02981.bipartiteCutGraph_degree_coe_eq_minDegree_of_indepSet_card_eq`
  - `Papers.arxiv_2301_02981.bipartiteCutGraph_degree_coe_eq_of_notMem_of_indepSet_card_eq`

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (line 110): identity $e_{X, X} = 2 e_X$
  (`card_interedges_self_eq_two_mul_card_edgeFinset_induce`).
- Section 2, Lemma 2.2 (lines 169–178) and Section 3 equation (4)
  (lines 282–288, 318–325): `irregular_expander_mixing`, `irregular_expander_mixing_diag`, and
  `vol_mul_vol_le_of_interedges_eq_empty`.
- Section 2, Lemma 2.3 (lines 184–187):
  `card_mul_maxDegree_add_minDegree_le_of_isIndepSet`,
  `indepNum_mul_maxDegree_add_minDegree_le`, and `indepNum_le_card_mul_maxDegree_div`.
- Section 2, Lemma 2.4 (lines 189–211): `vol_le_of_isIndepSet`,
  `indepNum_mul_minDegree_mul_shift_add_one_le`, and `indepNum_le_two_mul_edges_mul_shift_div`.
- Section 2, Lemma 2.5 (lines 218–224):
  `indepNum_le_card_mul_maxLap_sub_minDegree_div` and
  `bipartiteCutGraph_semiregular_of_indepSet_card_eq`.

## Formalization notes

- Section 2, Lemma 2.3 divides by $\Delta_G + \delta_G$, which requires $G \ne \bot$
  (`indepNum_le_card_mul_maxDegree_div`); `indepNum_mul_maxDegree_add_minDegree_le` provides the
  unconditional cleared-denominator inequality.
- Section 2, Lemma 2.4 divides by $\delta_G (\xi + 1)$, which requires $\delta_G > 0$
  (`indepNum_le_two_mul_edges_mul_shift_div`); `indepNum_mul_minDegree_mul_shift_add_one_le`
  provides the unconditional cleared-denominator inequality.
-/

public section

namespace Papers.arxiv_2301_02981

open Finset Matrix SimpleGraph
open scoped BigOperators InnerProductSpace Polynomial

/-! ### 1. Volume Positivity, Degree Enclosures, and Induced-Edge Double Counting -/

private lemma exists_adj_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ∃ u v : V, G.Adj u v := by
  by_contra hall
  push Not at hall
  apply hG
  ext u v
  simp [hall u v]

/-- Every non-edgeless finite simple graph `G ≠ ⊥` has strictly positive total volume
`0 < G.vol Finset.univ`. -/
theorem vol_univ_pos_of_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    0 < G.vol Finset.univ := by
  obtain ⟨u, v, hadj⟩ := exists_adj_of_ne_bot hG
  have hu_pos : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  exact G.vol_pos_iff.mpr ⟨u, Finset.mem_univ u, hu_pos⟩

/-- Every non-edgeless finite simple graph `G ≠ ⊥` has at least two vertices. -/
theorem two_le_card_of_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ Fintype.card V := by
  obtain ⟨u, v, hadj⟩ := exists_adj_of_ne_bot hG
  have : Nontrivial V := ⟨⟨u, v, G.ne_of_adj hadj⟩⟩
  exact Fintype.one_lt_card

/-- Minimum-degree lower bound on subset volume: `S.card * G.minDegree ≤ G.vol S`. -/
theorem card_mul_minDegree_le_vol {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    S.card * G.minDegree ≤ G.vol S := by
  rw [G.vol_def, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun u _ ↦ G.minDegree_le_degree u

/-- Maximum-degree upper bound on subset volume: `G.vol S ≤ S.card * G.maxDegree`. -/
theorem vol_le_card_mul_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.vol S ≤ S.card * G.maxDegree := by
  rw [G.vol_def, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun u _ ↦ G.degree_le_maxDegree u

/-- Counting ordered adjacent pairs with both endpoints in `X` counts every undirected edge of the
induced subgraph `G.induce (X : Set V)` twice: `(G.interedges X X).card = 2 * |E(G[X])|`. -/
theorem card_interedges_self_eq_two_mul_card_edgeFinset_induce {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (G.interedges X X).card = 2 * (G.induce (X : Set V)).edgeFinset.card := by
  have : DecidableEq V := Classical.decEq V
  let H := G.induce (X : Set V)
  have hbij : (G.interedges X X).card = Fintype.card H.Dart := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p hp ↦
        (⟨(⟨p.1, (G.mem_interedges_iff.mp hp).1⟩, ⟨p.2, (G.mem_interedges_iff.mp hp).2.1⟩),
          (G.mem_interedges_iff.mp hp).2.2⟩ : H.Dart))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ ?_)
      (fun d _ ↦ ⟨(d.fst.1, d.snd.1),
        G.mem_interedges_iff.mpr ⟨d.fst.2, d.snd.2, d.adj⟩, ?_⟩)
    · have hprod := congrArg Dart.toProd h
      exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hprod))
        (congrArg Subtype.val (congrArg Prod.snd hprod))
    · ext <;> rfl
  have hdart : Fintype.card H.Dart = 2 * H.edgeFinset.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := (Dart.edge : H.Dart → Sym2 ↑(X : Set V)))
      (s := Finset.univ) (t := H.edgeFinset)
      (fun d _ ↦ H.mem_edgeFinset.mpr d.edge_mem)
    rw [Finset.card_univ] at hfib
    rw [hfib]
    calc ∑ e ∈ H.edgeFinset, #(Finset.univ.filter fun d : H.Dart ↦ d.edge = e)
        = ∑ _e ∈ H.edgeFinset, 2 :=
          Finset.sum_congr rfl fun e he ↦ H.dart_edge_fiber_card e (H.mem_edgeFinset.mp he)
      _ = 2 * H.edgeFinset.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact hbij.trans hdart

/-- For an independent vertex finset `I`, the induced subgraph `G.induce (I : Set V)` has zero
edges. -/
private lemma card_edgeFinset_induce_eq_zero_of_isIndepSet {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (G.induce (I : Set V)).edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  cases e using Sym2.ind with
  | _ a b =>
      have hadj : G.Adj a.1 b.1 := (G.induce (I : Set V)).mem_edgeFinset.mp he
      exact hI a.2 b.2 (G.ne_of_adj hadj) hadj

/-! ### 2. Chung's Irregular Expander Mixing Inequality -/

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone
    {U : Type*} [Fintype U] [DecidableEq U] {A : Matrix U U ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card U)) ℝ (EuclideanSpace ℝ U))
    (μ : Fin (Fintype.card U) → ℝ) (hμ : Antitone μ)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    hA.eigenvalues₀ = μ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card U))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ U) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun U ℝ).toBasis
        (EuclideanSpace.basisFun U ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (μ ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = μ (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simpa [B', T, Matrix.toLpLin_apply] using congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card U), (Polynomial.X - Polynomial.C (μ k)) := by
    rw [← hT_std, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix T B'.toBasis,
      hT_B', Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hA_roots := hA.roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hA_roots
  have hperm : List.Perm (List.ofFn hA.eigenvalues₀) (List.ofFn μ) := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map, hA_roots.symm.trans hroots]
  exact List.ofFn_inj.mp <|
    hperm.eq_of_sortedGE (List.sortedGE_ofFn_iff.mpr hA.eigenvalues₀_antitone)
      (List.sortedGE_ofFn_iff.mpr hμ)

private lemma sqrtDegMatrix_mul_normSymmAdjMatrix_mul_sqrtDegMatrix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sqrtDegMatrix * G.normSymmAdjMatrix * G.sqrtDegMatrix = G.adjMatrix ℝ := by
  have hD : G.sqrtDegMatrix * G.sqrtDegMatrix = G.degMatrix ℝ := by
    rw [G.sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [SimpleGraph.degMatrix, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · simp [SimpleGraph.degMatrix, huv]
  rw [G.normSymmAdjMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hD,
    G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix, SimpleGraph.lapMatrix,
    sub_sub_cancel]

private lemma indicator_dotProduct_adjMatrix_mulVec_indicator
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    (fun v : V ↦ if v ∈ X then (1 : ℝ) else 0) ⬝ᵥ
      (G.adjMatrix ℝ *ᵥ fun v : V ↦ if v ∈ Y then (1 : ℝ) else 0) =
      ((G.interedges X Y).card : ℝ) := by
  have hfilt : G.interedges X Y =
      Finset.univ.filter fun p : V × V ↦ p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2 := by
    ext ⟨u, v⟩
    simp [G.mem_interedges_iff]
  have hcard : ((G.interedges X Y).card : ℝ) =
      ∑ u : V, ∑ v : V, if u ∈ X ∧ v ∈ Y ∧ G.Adj u v then (1 : ℝ) else 0 := by
    rw [hfilt, Finset.card_filter,
      ← Fintype.sum_prod_type (fun p : V × V ↦ if p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2 then 1 else 0)]
    simp
  rw [hcard]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ Y <;> by_cases hadj : G.Adj u v <;>
    simp [adjMatrix_apply, hu, hv, hadj]

/-- Bilinear spectral bound on the orthogonal complement `(ℝ ∙ φ₀)ᗮ` of the unit stationary
degree-root vector `φ₀` of `G.normSymmAdjMatrix`. -/
private lemma abs_inner_normSymmAdjMatrix_le_on_orthogonal
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥)
    {φ₀ : EuclideanSpace ℝ V} (hφ₀_norm : ⟪φ₀, φ₀⟫_ℝ = 1)
    (hφ₀_eig : G.normSymmAdjMatrix *ᵥ ⇑φ₀ = ⇑φ₀)
    {g₁ g₂ : EuclideanSpace ℝ V}
    (hg₁ : g₁ ∈ (ℝ ∙ φ₀)ᗮ) (hg₂ : g₂ ∈ (ℝ ∙ φ₀)ᗮ) :
    |⟪g₁, Matrix.toEuclideanLin G.normSymmAdjMatrix g₂⟫_ℝ| ≤
      normLapSpectralShift G * Real.sqrt (⟪g₁, g₁⟫_ℝ * ⟪g₂, g₂⟫_ℝ) := by
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := two_le_card_of_ne_bot hG
  let Wsub : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ φ₀)ᗮ
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
    Matrix.toEuclideanLin G.normSymmAdjMatrix
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normSymmAdjMatrix
  have hT_φ₀ : T φ₀ = φ₀ := PiLp.ext fun v ↦ by
    simpa [T, Matrix.toLpLin_apply] using congr_fun hφ₀_eig v
  have hW_inv : ∀ v ∈ Wsub, T v ∈ Wsub := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hT_symm v φ₀, hT_φ₀, hv]
  let TW : Wsub →ₗ[ℝ] Wsub := T.restrict hW_inv
  have hTW_symm : TW.IsSymmetric := hT_symm.restrict_invariant hW_inv
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hφ₀_norm
    exact zero_ne_one hφ₀_norm
  have hm : Module.finrank ℝ Wsub = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ φ₀)
    rw [finrank_span_singleton hφ₀_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ Wsub = n at hadd
    omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ Wsub := hTW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hTW_symm.eigenvalues hm
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val = 0 then φ₀ else (bW ⟨k.val - 1, by omega⟩ : EuclideanSpace ℝ V)
  let lam : Fin n → ℝ := fun k ↦
    if hk : k.val = 0 then 1 else lamW ⟨k.val - 1, by omega⟩
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      simp only [Bvec, hi, ↓reduceDIte, ↓reduceIte]
      exact hφ₀_norm
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      have horth : ⟪φ₀, (bW ⟨j.val - 1, by omega⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val - 1, by omega⟩).2
      simp [Bvec, hi, hj, hne, horth]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪(bW ⟨i.val - 1, by omega⟩ : EuclideanSpace ℝ V), φ₀⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val - 1, by omega⟩).2
      simp [Bvec, hi, hj, hne, horth]
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = ⟨j.val - 1, by omega⟩ ↔ i = j := by
        simp [Fin.ext_iff]
        omega
      simpa [hij] using
        orthonormal_iff_ite.mp bW.orthonormal ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by
    dsimp [B]
    rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin n, G.normSymmAdjMatrix *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]
    by_cases hk : k.val = 0
    · simp [Bvec, lam, hk, hφ₀_eig]
    · simp only [Bvec, lam, hk, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hTW_symm.apply_eigenvectorBasis hm ⟨k.val - 1, by omega⟩))
  have hlamW_le_one : ∀ j : Fin (n - 1), lamW j ≤ 1 := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd := G.posSemidef_normLapMatrix.dotProduct_mulVec_nonneg u
    have heig : G.normSymmAdjMatrix *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hTW_symm.apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : Wsub)‖ ^ 2 = 1
        rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have hlap : G.normLapMatrix *ᵥ u = (1 - lamW j) • u := by
      rw [G.normLapMatrix_eq_one_sub_normSymmAdjMatrix, Matrix.sub_mulVec, Matrix.one_mulVec,
        heig, sub_smul, one_smul]
    have hnn : 0 ≤ 1 - lamW j := by
      simpa only [star_trivial, hlap, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd
    linarith
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp [lam, hi, hj]
      · simp only [lam, hi, hj, ↓reduceDIte]
        exact hlamW_le_one ⟨j.val - 1, by omega⟩
    · have hj : j.val ≠ 0 := by omega
      simp only [lam, hi, hj, ↓reduceDIte]
      exact hTW_symm.eigenvalues_antitone hm (Fin.mk_le_mk.mpr (by omega))
  have heig0 : G.isHermitian_normSymmAdjMatrix.eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone G.isHermitian_normSymmAdjMatrix B lam hlam_anti
      hBeig
  have hlamW_bound : ∀ j : Fin (n - 1), |lamW j| ≤ normLapSpectralShift G := fun j ↦ by
    let idx : Fin n := ⟨j.val + 1, by omega⟩
    have hidx : G.normAdjEigenvalue idx = lamW j := by
      rw [G.normAdjEigenvalue_def, heig0]
      simp [lam, idx]
    rw [← hidx]
    exact abs_normAdjEigenvalue_le_normLapSpectralShift G (j := idx) (by simp [idx])
  let u₁ : Wsub := ⟨g₁, hg₁⟩
  let u₂ : Wsub := ⟨g₂, hg₂⟩
  have hrepr_TW : ∀ j : Fin (n - 1), bW.repr (TW u₂) j = lamW j * bW.repr u₂ j := fun j ↦ by
    rw [bW.repr_apply_apply, bW.repr_apply_apply, ← hTW_symm (bW j) u₂,
      hTW_symm.apply_eigenvectorBasis hm j, inner_smul_left, starRingEnd_apply, star_trivial]
    simp [bW, lamW]
  have hinner_exp :
      ⟪g₁, T g₂⟫_ℝ = ∑ j : Fin (n - 1), lamW j * (bW.repr u₁ j * bW.repr u₂ j) := by
    calc ⟪g₁, T g₂⟫_ℝ = ⟪u₁, TW u₂⟫_ℝ := rfl
      _ = ⟪bW.repr u₁, bW.repr (TW u₂)⟫_ℝ := (bW.repr.inner_map_map u₁ (TW u₂)).symm
      _ = ∑ j : Fin (n - 1), lamW j * (bW.repr u₁ j * bW.repr u₂ j) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr_TW]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm₁ : ∑ j : Fin (n - 1), (bW.repr u₁ j) ^ 2 = ⟪g₁, g₁⟫_ℝ := by
    calc ∑ j : Fin (n - 1), (bW.repr u₁ j) ^ 2
        = ‖bW.repr u₁‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ = ‖u₁‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ⟪g₁, g₁⟫_ℝ := real_inner_self_eq_norm_sq g₁ ▸ rfl
  have hnorm₂ : ∑ j : Fin (n - 1), (bW.repr u₂ j) ^ 2 = ⟪g₂, g₂⟫_ℝ := by
    calc ∑ j : Fin (n - 1), (bW.repr u₂ j) ^ 2
        = ‖bW.repr u₂‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ = ‖u₂‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ⟪g₂, g₂⟫_ℝ := real_inner_self_eq_norm_sq g₂ ▸ rfl
  have hcs_sq :
      (∑ j : Fin (n - 1), |bW.repr u₁ j| * |bW.repr u₂ j|) ^ 2 ≤ ⟪g₁, g₁⟫_ℝ * ⟪g₂, g₂⟫_ℝ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin (n - 1) ↦ |bW.repr u₁ j|) (fun j : Fin (n - 1) ↦ |bW.repr u₂ j|)
    simpa only [sq_abs, hnorm₁, hnorm₂] using h
  have hcs :
      ∑ j : Fin (n - 1), |bW.repr u₁ j| * |bW.repr u₂ j| ≤
        Real.sqrt (⟪g₁, g₁⟫_ℝ * ⟪g₂, g₂⟫_ℝ) := by
    have hnn : 0 ≤ ∑ j : Fin (n - 1), |bW.repr u₁ j| * |bW.repr u₂ j| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs_sq
  calc |⟪g₁, T g₂⟫_ℝ|
      = |∑ j : Fin (n - 1), lamW j * (bW.repr u₁ j * bW.repr u₂ j)| := by rw [hinner_exp]
    _ ≤ ∑ j : Fin (n - 1), |lamW j * (bW.repr u₁ j * bW.repr u₂ j)| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ j : Fin (n - 1), |lamW j| * (|bW.repr u₁ j| * |bW.repr u₂ j|) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_mul]
    _ ≤ ∑ j : Fin (n - 1), normLapSpectralShift G * (|bW.repr u₁ j| * |bW.repr u₂ j|) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hlamW_bound j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = normLapSpectralShift G * ∑ j : Fin (n - 1), |bW.repr u₁ j| * |bW.repr u₂ j| := by
        rw [← Finset.mul_sum]
    _ ≤ normLapSpectralShift G * Real.sqrt (⟪g₁, g₁⟫_ℝ * ⟪g₂, g₂⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hcs (normLapSpectralShift_nonneg G)

/-- **Chung's irregular expander mixing inequality**: for any finite simple graph `G` and any
vertex subsets `X, Y : Finset V`, the discrepancy between `(G.interedges X Y).card` and the
degree-volume expectation `vol(X) * vol(Y) / vol(V)` is bounded above by `normLapSpectralShift G`
times `√(vol(X) * vol(Y) * (1 - vol(X) / vol(V)) * (1 - vol(Y) / vol(V)))`. -/
theorem irregular_expander_mixing
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    |((G.interedges X Y).card : ℝ) -
        (G.vol X : ℝ) * (G.vol Y : ℝ) / (G.vol Finset.univ : ℝ)| ≤
      normLapSpectralShift G *
        Real.sqrt ((G.vol X : ℝ) * (G.vol Y : ℝ) *
          (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) *
          (1 - (G.vol Y : ℝ) / (G.vol Finset.univ : ℝ))) := by
  by_cases hG : G = ⊥
  · subst hG
    have hvol0 : ∀ S : Finset V, (⊥ : SimpleGraph V).vol S = 0 := fun S ↦ by
      simp [(⊥ : SimpleGraph V).vol_def]
    have hinter0 : (⊥ : SimpleGraph V).interedges X Y = ∅ := by
      ext ⟨u, v⟩
      simp [SimpleGraph.mem_interedges_iff]
    simp [hvol0, hinter0]
  · have : DecidableEq V := Classical.decEq V
    let volV : ℝ := (G.vol Finset.univ : ℝ)
    have hvolV_pos : 0 < volV := Nat.cast_pos.mpr (vol_univ_pos_of_ne_bot hG)
    have hsqrt_pos : 0 < Real.sqrt volV := Real.sqrt_pos.mpr hvolV_pos
    have hsum_deg : ∑ v : V, (G.degree v : ℝ) = volV := by
      dsimp [volV]
      rw [G.vol_def, Nat.cast_sum]
    let φ₀ : EuclideanSpace ℝ V :=
      WithLp.toLp 2 fun v : V ↦ (Real.sqrt volV)⁻¹ * Real.sqrt (G.degree v)
    have hφ₀_norm : ⟪φ₀, φ₀⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct]
      have hpt : ∀ v : V,
          ((Real.sqrt volV)⁻¹ * Real.sqrt (G.degree v)) *
            ((Real.sqrt volV)⁻¹ * Real.sqrt (G.degree v)) =
            volV⁻¹ * (G.degree v : ℝ) := fun v ↦ by
        calc ((Real.sqrt volV)⁻¹ * Real.sqrt (G.degree v)) *
                ((Real.sqrt volV)⁻¹ * Real.sqrt (G.degree v))
            = ((Real.sqrt volV)⁻¹ * (Real.sqrt volV)⁻¹) *
                (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) := by ring
          _ = volV⁻¹ * (G.degree v : ℝ) := by
              rw [← mul_inv, Real.mul_self_sqrt hvolV_pos.le,
                Real.mul_self_sqrt (Nat.cast_nonneg _)]
      simp_rw [hpt, ← Finset.mul_sum, hsum_deg]
      exact inv_mul_cancel₀ hvolV_pos.ne'
    have hφ₀_eig : G.normSymmAdjMatrix *ᵥ ⇑φ₀ = ⇑φ₀ := by
      have hsmul : (⇑φ₀ : V → ℝ) = (Real.sqrt volV)⁻¹ • fun v : V ↦ Real.sqrt (G.degree v) :=
        rfl
      rw [G.normSymmAdjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, hsmul, Matrix.mulVec_smul,
        G.normLapMatrix_mulVec_sqrtDeg_eq_zero, smul_zero, sub_zero]
    let f : Finset V → EuclideanSpace ℝ V := fun S ↦
      WithLp.toLp 2 (G.sqrtDegMatrix *ᵥ fun v : V ↦ if v ∈ S then (1 : ℝ) else 0)
    let c : Finset V → ℝ := fun S ↦ ⟪φ₀, f S⟫_ℝ
    let g : Finset V → EuclideanSpace ℝ V := fun S ↦ f S - c S • φ₀
    let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
      Matrix.toEuclideanLin G.normSymmAdjMatrix
    have hT_symm : T.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normSymmAdjMatrix
    have hT_φ₀ : T φ₀ = φ₀ := PiLp.ext fun v ↦ by
      simpa [T, Matrix.toLpLin_apply] using congr_fun hφ₀_eig v
    have hfXY_adj : ⟪f X, T (f Y)⟫_ℝ = ((G.interedges X Y).card : ℝ) := by
      let oneX : V → ℝ := fun v ↦ if v ∈ X then 1 else 0
      let oneY : V → ℝ := fun v ↦ if v ∈ Y then 1 else 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change (G.sqrtDegMatrix *ᵥ oneX) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ (G.sqrtDegMatrix *ᵥ oneY)) = _
      calc (G.sqrtDegMatrix *ᵥ oneX) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ (G.sqrtDegMatrix *ᵥ oneY))
          = (oneX ᵥ* G.sqrtDegMatrixᵀ) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ (G.sqrtDegMatrix *ᵥ oneY)) := by
            rw [Matrix.vecMul_transpose]
        _ = oneX ⬝ᵥ (G.sqrtDegMatrix *ᵥ (G.normSymmAdjMatrix *ᵥ (G.sqrtDegMatrix *ᵥ oneY))) := by
            rw [G.isSymm_sqrtDegMatrix.eq, ← Matrix.dotProduct_mulVec]
        _ = oneX ⬝ᵥ ((G.sqrtDegMatrix * G.normSymmAdjMatrix * G.sqrtDegMatrix) *ᵥ oneY) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = oneX ⬝ᵥ (G.adjMatrix ℝ *ᵥ oneY) := by
            rw [sqrtDegMatrix_mul_normSymmAdjMatrix_mul_sqrtDegMatrix]
        _ = ((G.interedges X Y).card : ℝ) :=
            indicator_dotProduct_adjMatrix_mulVec_indicator G X Y
    have hc_eq : ∀ S : Finset V, c S = (G.vol S : ℝ) / Real.sqrt volV := fun S ↦ by
      dsimp [c, f]
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, G.sqrtDegMatrix_mulVec_apply]
      have hpt : ∀ v : V,
          (Real.sqrt (G.degree v) * if v ∈ S then (1 : ℝ) else 0) *
            ((Real.sqrt volV)⁻¹ * Real.sqrt (G.degree v)) =
            if v ∈ S then (Real.sqrt volV)⁻¹ * (G.degree v : ℝ) else 0 := fun v ↦ by
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceIte, mul_one]
          calc Real.sqrt (G.degree v) * ((Real.sqrt volV)⁻¹ * Real.sqrt (G.degree v))
              = (Real.sqrt volV)⁻¹ * (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) := by ring
            _ = (Real.sqrt volV)⁻¹ * (G.degree v : ℝ) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        · simp [hv]
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      rw [G.vol_def, Nat.cast_sum, div_eq_inv_mul]
    have hnorm_f : ∀ S : Finset V, ⟪f S, f S⟫_ℝ = (G.vol S : ℝ) := fun S ↦ by
      dsimp [f]
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, G.sqrtDegMatrix_mulVec_apply]
      have hpt : ∀ v : V,
          (Real.sqrt (G.degree v) * if v ∈ S then (1 : ℝ) else 0) *
            (Real.sqrt (G.degree v) * if v ∈ S then (1 : ℝ) else 0) =
            if v ∈ S then (G.degree v : ℝ) else 0 := fun v ↦ by
        by_cases hv : v ∈ S <;> simp [hv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
      rw [G.vol_def, Nat.cast_sum]
    have hg_orth : ∀ S : Finset V, g S ∈ (ℝ ∙ φ₀)ᗮ := fun S ↦ by
      dsimp [g]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
        starRingEnd_apply, star_trivial, real_inner_comm φ₀ (f S), hφ₀_norm, mul_one]
      exact sub_self (c S)
    have hg_norm : ∀ S : Finset V, ⟪g S, g S⟫_ℝ = (G.vol S : ℝ) * (1 - (G.vol S : ℝ) / volV) :=
      fun S ↦ by
        calc ⟪g S, g S⟫_ℝ
            = ⟪f S, f S⟫_ℝ - 2 * c S * ⟪φ₀, f S⟫_ℝ + c S ^ 2 * ⟪φ₀, φ₀⟫_ℝ := by
              dsimp [g]
              rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
                inner_smul_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
                star_trivial, real_inner_comm φ₀ (f S)]
              ring
          _ = (G.vol S : ℝ) - c S ^ 2 := by rw [hnorm_f S, hφ₀_norm]; dsimp [c]; ring
          _ = (G.vol S : ℝ) - (G.vol S : ℝ) ^ 2 / volV := by
              rw [hc_eq S, div_pow, Real.sq_sqrt hvolV_pos.le]
          _ = (G.vol S : ℝ) * (1 - (G.vol S : ℝ) / volV) := by field_simp [hvolV_pos.ne']
    have hgXY_inner :
        ⟪g X, T (g Y)⟫_ℝ =
          ((G.interedges X Y).card : ℝ) - (G.vol X : ℝ) * (G.vol Y : ℝ) / volV := by
      have horthX : ⟪g X, φ₀⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hg_orth X)
      have h1 : ⟪g X, T (g Y)⟫_ℝ = ⟪f X, T (f Y)⟫_ℝ - c X * c Y := by
        calc ⟪g X, T (g Y)⟫_ℝ
            = ⟪g X, T (f Y) - c Y • T φ₀⟫_ℝ := by dsimp [g]; rw [map_sub, map_smul]
          _ = ⟪g X, T (f Y)⟫_ℝ - c Y * ⟪g X, φ₀⟫_ℝ := by
              rw [inner_sub_right, inner_smul_right, hT_φ₀]
          _ = ⟪f X - c X • φ₀, T (f Y)⟫_ℝ := by rw [horthX, mul_zero, sub_zero]
          _ = ⟪f X, T (f Y)⟫_ℝ - c X * ⟪φ₀, T (f Y)⟫_ℝ := by
              rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
          _ = ⟪f X, T (f Y)⟫_ℝ - c X * c Y := by rw [← hT_symm φ₀ (f Y), hT_φ₀]
      have hcXY : c X * c Y = (G.vol X : ℝ) * (G.vol Y : ℝ) / volV := by
        rw [hc_eq X, hc_eq Y]
        calc ((G.vol X : ℝ) / Real.sqrt volV) * ((G.vol Y : ℝ) / Real.sqrt volV)
            = (G.vol X : ℝ) * (G.vol Y : ℝ) / (Real.sqrt volV * Real.sqrt volV) := by ring
          _ = (G.vol X : ℝ) * (G.vol Y : ℝ) / volV := by rw [Real.mul_self_sqrt hvolV_pos.le]
      rw [h1, hfXY_adj, hcXY]
    have hspec :=
      abs_inner_normSymmAdjMatrix_le_on_orthogonal hG hφ₀_norm hφ₀_eig (hg_orth X) (hg_orth Y)
    change |⟪g X, T (g Y)⟫_ℝ| ≤ normLapSpectralShift G * Real.sqrt (⟪g X, g X⟫_ℝ * ⟪g Y, g Y⟫_ℝ)
      at hspec
    rw [hgXY_inner, hg_norm X, hg_norm Y] at hspec
    have hrad :
        (G.vol X : ℝ) * (1 - (G.vol X : ℝ) / volV) *
          ((G.vol Y : ℝ) * (1 - (G.vol Y : ℝ) / volV)) =
        (G.vol X : ℝ) * (G.vol Y : ℝ) * (1 - (G.vol X : ℝ) / volV) *
          (1 - (G.vol Y : ℝ) / volV) := by ring
    rwa [hrad] at hspec

/-- **Diagonal irregular expander mixing inequality**: for any finite simple graph `G` and any
vertex subset `X : Finset V`,
`|2 * |E(G[X])| - vol(X)^2 / vol(V)| ≤ normLapSpectralShift G * vol(X) * (1 - vol(X) / vol(V))`. -/
theorem irregular_expander_mixing_diag
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    |2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) -
        (G.vol X : ℝ) ^ 2 / (G.vol Finset.univ : ℝ)| ≤
      normLapSpectralShift G * (G.vol X : ℝ) *
        (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) := by
  by_cases hG : G = ⊥
  · subst hG
    have hvol0 : ∀ S : Finset V, (⊥ : SimpleGraph V).vol S = 0 := fun S ↦ by
      simp [(⊥ : SimpleGraph V).vol_def]
    have he0 : ((⊥ : SimpleGraph V).induce (X : Set V)).edgeFinset.card = 0 :=
      card_edgeFinset_induce_eq_zero_of_isIndepSet (fun _ _ _ _ _ hadj ↦ hadj)
    rw [he0]
    simp [hvol0]
  · have hmix := irregular_expander_mixing G X X
    have he :
        ((G.interedges X X).card : ℝ) = 2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast card_interedges_self_eq_two_mul_card_edgeFinset_induce G X
    have hvolV_pos : (0 : ℝ) < (G.vol Finset.univ : ℝ) :=
      Nat.cast_pos.mpr (vol_univ_pos_of_ne_bot hG)
    have hvol_le : (G.vol X : ℝ) ≤ (G.vol Finset.univ : ℝ) :=
      Nat.cast_le.mpr (G.vol_mono (Finset.subset_univ X))
    have hsub_nn : 0 ≤ 1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ) := by
      have hdiv_le : (G.vol X : ℝ) / (G.vol Finset.univ : ℝ) ≤ 1 :=
        (div_le_one hvolV_pos).mpr hvol_le
      linarith
    have hprod_nn : 0 ≤ (G.vol X : ℝ) * (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) hsub_nn
    have hsqrt :
        Real.sqrt ((G.vol X : ℝ) * (G.vol X : ℝ) *
          (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) *
          (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ))) =
          (G.vol X : ℝ) * (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) := by
      have hsq :
          (G.vol X : ℝ) * (G.vol X : ℝ) *
            (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) *
            (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) =
            ((G.vol X : ℝ) * (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ))) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hprod_nn]
    rw [he, hsqrt, ← sq, ← mul_assoc] at hmix
    exact hmix

/-- **Zero-interedge volume product inequality**: whenever `G.interedges X Y = ∅`,
`vol(X) * vol(Y) ≤ (normLapSpectralShift G)^2 * (vol(V) - vol(X)) * (vol(V) - vol(Y))`
(holding unconditionally for all finite simple graphs `G`). -/
theorem vol_mul_vol_le_of_interedges_eq_empty
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hXY : G.interedges X Y = ∅) :
    (G.vol X : ℝ) * (G.vol Y : ℝ) ≤
      normLapSpectralShift G ^ 2 *
        ((G.vol Finset.univ : ℝ) - (G.vol X : ℝ)) *
        ((G.vol Finset.univ : ℝ) - (G.vol Y : ℝ)) := by
  have hX_le : (G.vol X : ℝ) ≤ (G.vol Finset.univ : ℝ) :=
    Nat.cast_le.mpr (G.vol_mono (Finset.subset_univ X))
  have hY_le : (G.vol Y : ℝ) ≤ (G.vol Finset.univ : ℝ) :=
    Nat.cast_le.mpr (G.vol_mono (Finset.subset_univ Y))
  by_cases hG : G = ⊥
  · subst hG
    have hvol0 : ∀ S : Finset V, (⊥ : SimpleGraph V).vol S = 0 := fun S ↦ by
      simp [(⊥ : SimpleGraph V).vol_def]
    simp [hvol0]
  · by_cases hprod0 : (G.vol X : ℝ) * (G.vol Y : ℝ) = 0
    · rw [hprod0]
      have h1 : 0 ≤ (G.vol Finset.univ : ℝ) - (G.vol X : ℝ) := sub_nonneg.mpr hX_le
      have h2 : 0 ≤ (G.vol Finset.univ : ℝ) - (G.vol Y : ℝ) := sub_nonneg.mpr hY_le
      positivity
    · have hprod_pos : 0 < (G.vol X : ℝ) * (G.vol Y : ℝ) :=
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).lt_of_ne' hprod0
      have hvolV_pos : (0 : ℝ) < (G.vol Finset.univ : ℝ) :=
        Nat.cast_pos.mpr (vol_univ_pos_of_ne_bot hG)
      have hmix := irregular_expander_mixing G X Y
      rw [hXY, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg hprod_pos.le hvolV_pos.le)] at hmix
      have hrad_nn :
          0 ≤ (G.vol X : ℝ) * (G.vol Y : ℝ) *
            (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) *
            (1 - (G.vol Y : ℝ) / (G.vol Finset.univ : ℝ)) := by
        have hx : 0 ≤ 1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ) := by
          linarith [(div_le_one hvolV_pos).mpr hX_le]
        have hy : 0 ≤ 1 - (G.vol Y : ℝ) / (G.vol Finset.univ : ℝ) := by
          linarith [(div_le_one hvolV_pos).mpr hY_le]
        positivity
      have hsq := pow_le_pow_left₀ (div_nonneg hprod_pos.le hvolV_pos.le) hmix 2
      rw [mul_pow, Real.sq_sqrt hrad_nn] at hsq
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (G.vol Finset.univ : ℝ))
      have hlhs :
          ((G.vol X : ℝ) * (G.vol Y : ℝ) / (G.vol Finset.univ : ℝ)) ^ 2 *
            (G.vol Finset.univ : ℝ) ^ 2 =
            ((G.vol X : ℝ) * (G.vol Y : ℝ)) * ((G.vol X : ℝ) * (G.vol Y : ℝ)) := by
        field_simp [hvolV_pos.ne']
      have hrhs :
          normLapSpectralShift G ^ 2 *
            ((G.vol X : ℝ) * (G.vol Y : ℝ) *
              (1 - (G.vol X : ℝ) / (G.vol Finset.univ : ℝ)) *
              (1 - (G.vol Y : ℝ) / (G.vol Finset.univ : ℝ))) *
            (G.vol Finset.univ : ℝ) ^ 2 =
            ((G.vol X : ℝ) * (G.vol Y : ℝ)) *
              (normLapSpectralShift G ^ 2 *
                ((G.vol Finset.univ : ℝ) - (G.vol X : ℝ)) *
                ((G.vol Finset.univ : ℝ) - (G.vol Y : ℝ))) := by
        field_simp [hvolV_pos.ne']
      rw [hlhs, hrhs] at hmul
      exact le_of_mul_le_mul_left hmul hprod_pos

/-! ### 3. Degree-Sum Independence Bound -/

/-- For every independent vertex finset `I` of `G`, double-counting the cut edges leaving `I` yields
`I.card * (G.maxDegree + G.minDegree) ≤ Fintype.card V * G.maxDegree`. -/
theorem card_mul_maxDegree_add_minDegree_le_of_isIndepSet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    I.card * (G.maxDegree + G.minDegree) ≤ Fintype.card V * G.maxDegree := by
  have : DecidableEq V := Classical.decEq V
  have hvol_eq_cut : G.vol I = G.edgeCutCount I := by
    rw [G.vol_def, G.edgeCutCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
    simp only
    have houter :
        (∑ u : V, ∑ v : V, if u ∈ I ∧ v ∉ I ∧ G.Adj u v then 1 else 0) =
          ∑ u ∈ I, ∑ v : V, if u ∈ I ∧ v ∉ I ∧ G.Adj u v then 1 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      intro u _ huI
      simp [huI]
    rw [houter]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hdeg : G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext v; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl
    rw [hdeg]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · have hv : v ∉ I := fun hvI ↦ hI hu hvI (G.ne_of_adj hadj) hadj
      simp [hu, hv, hadj]
    · simp [hadj]
  have hlow : I.card * G.minDegree ≤ G.edgeCutCount I := by
    rw [← hvol_eq_cut]
    exact card_mul_minDegree_le_vol G I
  have hhigh : G.edgeCutCount I ≤ Iᶜ.card * G.maxDegree := by
    calc G.edgeCutCount I = G.edgeCutCount Iᶜ := (G.edgeCutCount_compl I).symm
      _ ≤ G.vol Iᶜ := G.edgeCutCount_le_vol Iᶜ
      _ ≤ Iᶜ.card * G.maxDegree := vol_le_card_mul_maxDegree G Iᶜ
  have hpart : I.card + Iᶜ.card = Fintype.card V := Finset.card_add_card_compl I
  calc I.card * (G.maxDegree + G.minDegree)
      = I.card * G.maxDegree + I.card * G.minDegree := Nat.mul_add ..
    _ ≤ I.card * G.maxDegree + Iᶜ.card * G.maxDegree :=
        Nat.add_le_add_left (hlow.trans hhigh) _
    _ = (I.card + Iᶜ.card) * G.maxDegree := (Nat.add_mul ..).symm
    _ = Fintype.card V * G.maxDegree := by rw [hpart]

/-- **Unconditional cleared-denominator O–Shi–Taoqiu independence bound**: for every finite simple
graph `G`, `G.indepNum * (G.maxDegree + G.minDegree) ≤ Fintype.card V * G.maxDegree`. -/
theorem indepNum_mul_maxDegree_add_minDegree_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepNum * (G.maxDegree + G.minDegree) ≤ Fintype.card V * G.maxDegree := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  exact card_mul_maxDegree_add_minDegree_le_of_isIndepSet hI.isIndepSet

/-- **O–Shi–Taoqiu degree-sum independence bound**: for every non-edgeless finite simple graph
`G ≠ ⊥`, `(G.indepNum : ℝ) ≤ |V| * Δ(G) / (Δ(G) + δ(G))`. -/
theorem indepNum_le_card_mul_maxDegree_div
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    (G.indepNum : ℝ) ≤
      (Fintype.card V : ℝ) * (G.maxDegree : ℝ) /
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := by
  obtain ⟨u, v, hadj⟩ := exists_adj_of_ne_bot hG
  have hu_pos : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  have hmax_pos : 0 < G.maxDegree := hu_pos.trans_le (G.degree_le_maxDegree u)
  have hden_pos : 0 < (G.maxDegree : ℝ) + (G.minDegree : ℝ) := by
    have : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr hmax_pos
    positivity
  rw [le_div_iff₀ hden_pos]
  exact_mod_cast indepNum_mul_maxDegree_add_minDegree_le G

/-! ### 4. Normalized-Laplacian Spectral-Shift Independence Bound -/

/-- Any finite simple graph with positive minimum degree `0 < G.minDegree` is non-edgeless
(`G ≠ ⊥`). -/
theorem ne_bot_of_minDegree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 0 < G.minDegree) :
    G ≠ ⊥ := by
  have hne : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    have hle := G.minDegree_le_maxDegree
    rw [G.maxDegree_of_subsingleton] at hle
    omega
  obtain ⟨u⟩ := hne
  have hu_pos : 0 < G.degree u := hδ.trans_le (G.minDegree_le_degree u)
  rw [← G.card_neighborFinset_eq_degree] at hu_pos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hu_pos
  have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  intro hbot
  rw [hbot] at hadj
  exact hadj

/-- Every independent vertex finset `I` of `G` satisfies the volume bound
`vol(I) ≤ (normLapSpectralShift G / (normLapSpectralShift G + 1)) * vol(V)` unconditionally. -/
theorem vol_le_of_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (G.vol I : ℝ) ≤
      normLapSpectralShift G / (normLapSpectralShift G + 1) * (G.vol Finset.univ : ℝ) := by
  have hden_pos : 0 < normLapSpectralShift G + 1 := by
    linarith [normLapSpectralShift_nonneg G]
  by_cases hvol0 : G.vol I = 0
  · rw [hvol0, Nat.cast_zero]
    have hξ_nn := normLapSpectralShift_nonneg G
    positivity
  · have hvolI_pos : (0 : ℝ) < (G.vol I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hvol0)
    have hvolV_pos : (0 : ℝ) < (G.vol Finset.univ : ℝ) :=
      hvolI_pos.trans_le (Nat.cast_le.mpr (G.vol_mono (Finset.subset_univ I)))
    have hdiag := irregular_expander_mixing_diag G I
    have he0 : (G.induce (I : Set V)).edgeFinset.card = 0 :=
      card_edgeFinset_induce_eq_zero_of_isIndepSet hI
    rw [he0, Nat.cast_zero, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (sq_nonneg _) hvolV_pos.le)] at hdiag
    have hmul := mul_le_mul_of_nonneg_right hdiag hvolV_pos.le
    have hlhs :
        (G.vol I : ℝ) ^ 2 / (G.vol Finset.univ : ℝ) * (G.vol Finset.univ : ℝ) =
          (G.vol I : ℝ) * (G.vol I : ℝ) := by
      field_simp [hvolV_pos.ne']
    have hrhs :
        normLapSpectralShift G * (G.vol I : ℝ) *
          (1 - (G.vol I : ℝ) / (G.vol Finset.univ : ℝ)) * (G.vol Finset.univ : ℝ) =
          (G.vol I : ℝ) *
            (normLapSpectralShift G * ((G.vol Finset.univ : ℝ) - (G.vol I : ℝ))) := by
      field_simp [hvolV_pos.ne']
    rw [hlhs, hrhs] at hmul
    have hlin : (G.vol I : ℝ) ≤
        normLapSpectralShift G * ((G.vol Finset.univ : ℝ) - (G.vol I : ℝ)) :=
      le_of_mul_le_mul_left hmul hvolI_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith

/-- **Unconditional cleared-denominator normalized-Laplacian spectral-shift independence bound**:
for every finite simple graph `G`,
`G.indepNum * δ(G) * (normLapSpectralShift G + 1) ≤ 2 * |E(G)| * normLapSpectralShift G`. -/
theorem indepNum_mul_minDegree_mul_shift_add_one_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.indepNum : ℝ) * ((G.minDegree : ℝ) * (normLapSpectralShift G + 1)) ≤
      2 * (G.edgeFinset.card : ℝ) * normLapSpectralShift G := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hξ1_pos : 0 < normLapSpectralShift G + 1 := by
    linarith [normLapSpectralShift_nonneg G]
  have hvolI_ge : (G.indepNum : ℝ) * (G.minDegree : ℝ) ≤ (G.vol I : ℝ) := by
    rw [← hI.card_eq]
    exact_mod_cast card_mul_minDegree_le_vol G I
  have hvolI_le := vol_le_of_isIndepSet hI.isIndepSet
  have hvolV : (G.vol Finset.univ : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.vol_univ
  rw [hvolV] at hvolI_le
  have hstep1 :
      (G.indepNum : ℝ) * ((G.minDegree : ℝ) * (normLapSpectralShift G + 1)) ≤
        (G.vol I : ℝ) * (normLapSpectralShift G + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hvolI_ge hξ1_pos.le
    linarith
  have hstep2 :
      (G.vol I : ℝ) * (normLapSpectralShift G + 1) ≤
        2 * (G.edgeFinset.card : ℝ) * normLapSpectralShift G := by
    have hmul := mul_le_mul_of_nonneg_right hvolI_le hξ1_pos.le
    have hcancel :
        normLapSpectralShift G / (normLapSpectralShift G + 1) *
          (2 * (G.edgeFinset.card : ℝ)) * (normLapSpectralShift G + 1) =
          2 * (G.edgeFinset.card : ℝ) * normLapSpectralShift G := by
      field_simp [hξ1_pos.ne']
    linarith
  exact hstep1.trans hstep2

/-- **Normalized-Laplacian spectral-shift independence bound**: for every finite simple graph `G`
with positive minimum degree `0 < G.minDegree`,
`(G.indepNum : ℝ) ≤ 2 * |E(G)| * normLapSpectralShift G / (δ(G) * (normLapSpectralShift G + 1))`. -/
theorem indepNum_le_two_mul_edges_mul_shift_div
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 0 < G.minDegree) :
    (G.indepNum : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ) * normLapSpectralShift G /
        ((G.minDegree : ℝ) * (normLapSpectralShift G + 1)) := by
  have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := Nat.cast_pos.mpr hδ
  have hξ1_pos : 0 < normLapSpectralShift G + 1 := by
    linarith [normLapSpectralShift_nonneg G]
  have hden_pos : 0 < (G.minDegree : ℝ) * (normLapSpectralShift G + 1) :=
    mul_pos hδ_pos hξ1_pos
  exact (le_div_iff₀ hden_pos).mpr (indepNum_mul_minDegree_mul_shift_add_one_le G)

/-! ### 5. Godsil–Newman Bound and Semiregular Bipartite Equality Characterization -/

/-- **Godsil–Newman / Lu–Liu–Tian Laplacian spectral-radius independence bound**: for every
non-edgeless finite simple graph `G ≠ ⊥`, `0 < G.maxLapEigenvalue` and
`(G.indepNum : ℝ) ≤ |V| * (G.maxLapEigenvalue - G.minDegree) / G.maxLapEigenvalue`. -/
theorem indepNum_le_card_mul_maxLap_sub_minDegree_div
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    0 < G.maxLapEigenvalue ∧
      (G.indepNum : ℝ) ≤
        (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) /
          G.maxLapEigenvalue :=
  G.indepNum_le_godsil_newman_bound hG

private lemma indicator_dotProduct_lapMatrix_mulVec_of_isIndepSet
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    let oneI : V → ℝ := fun v ↦ if v ∈ I then 1 else 0
    oneI ⬝ᵥ (G.lapMatrix ℝ *ᵥ oneI) = ∑ u ∈ I, (G.degree u : ℝ) := by
  intro oneI
  have hdeg_dot : oneI ⬝ᵥ (G.degMatrix ℝ *ᵥ oneI) = ∑ u ∈ I, (G.degree u : ℝ) := by
    have hpt : ∀ v : V,
        oneI v * (G.degMatrix ℝ *ᵥ oneI) v = if v ∈ I then (G.degree v : ℝ) else 0 := fun v ↦ by
      rw [SimpleGraph.degMatrix, Matrix.mulVec_diagonal]
      by_cases hv : v ∈ I <;> simp [oneI, hv]
    simp only [dotProduct]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  have hadj_dot : oneI ⬝ᵥ (G.adjMatrix ℝ *ᵥ oneI) = 0 := by
    rw [indicator_dotProduct_adjMatrix_mulVec_indicator G I I]
    have he0 : (G.induce (I : Set V)).edgeFinset.card = 0 :=
      card_edgeFinset_induce_eq_zero_of_isIndepSet hI
    have hint : (G.interedges I I).card = 0 := by
      rw [card_interedges_self_eq_two_mul_card_edgeFinset_induce, he0, mul_zero]
    exact_mod_cast hint
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, dotProduct_sub, hdeg_dot, hadj_dot, sub_zero]

private lemma lapMatrix_mulVec_indicator_of_notMem
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) {w : V} (hw : w ∉ I) :
    (G.lapMatrix ℝ *ᵥ fun v : V ↦ if v ∈ I then (1 : ℝ) else 0) w =
      -((G.neighborFinset w ∩ I).card : ℝ) := by
  have hdeg : (G.degMatrix ℝ *ᵥ fun v : V ↦ if v ∈ I then (1 : ℝ) else 0) w = 0 := by
    rw [SimpleGraph.degMatrix, Matrix.mulVec_diagonal]
    simp [hw]
  have hadj :
      (G.adjMatrix ℝ *ᵥ fun v : V ↦ if v ∈ I then (1 : ℝ) else 0) w =
        ((G.neighborFinset w ∩ I).card : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply]
    have hpt : ∀ v : V,
        (if G.Adj w v then (1 : ℝ) else 0) * (if v ∈ I then 1 else 0) =
          if v ∈ G.neighborFinset w ∩ I then (1 : ℝ) else 0 := fun v ↦ by
      by_cases ha : G.Adj w v <;> by_cases hv : v ∈ I <;>
        simp [G.mem_neighborFinset, ha, hv]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
    simp
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, hdeg, hadj, zero_sub]

/-- Equality in the Rayleigh upper bound `x ⬝ᵥ (L *ᵥ x) = μ_max * (x ⬝ᵥ x)` forces `x` to be a
`μ_max`-eigenvector of `G.lapMatrix ℝ`. -/
private lemma lapMatrix_mulVec_eq_maxLapEigenvalue_smul_of_rayleigh_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hray_eq : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = G.maxLapEigenvalue * (x ⬝ᵥ x)) :
    G.lapMatrix ℝ *ᵥ x = G.maxLapEigenvalue • x := by
  let μ : ℝ := G.maxLapEigenvalue
  have hsq_bound := G.sum_sq_lapMatrix_mulVec_le_mul_dotProduct x
  have hexpand :
      ∑ v : V, ((G.lapMatrix ℝ *ᵥ x) v - μ * x v) ^ 2 =
        (∑ v : V, ((G.lapMatrix ℝ *ᵥ x) v) ^ 2) -
          2 * μ * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) + μ ^ 2 * (x ⬝ᵥ x) := by
    simp only [dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hle0 : ∑ v : V, ((G.lapMatrix ℝ *ᵥ x) v - μ * x v) ^ 2 ≤ 0 := by
    calc ∑ v : V, ((G.lapMatrix ℝ *ᵥ x) v - μ * x v) ^ 2
        = (∑ v : V, ((G.lapMatrix ℝ *ᵥ x) v) ^ 2) -
            2 * μ * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) + μ ^ 2 * (x ⬝ᵥ x) := hexpand
      _ ≤ μ * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) -
            2 * μ * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) + μ ^ 2 * (x ⬝ᵥ x) := by
          dsimp [μ]
          linarith [hsq_bound]
      _ = 0 := by
          dsimp [μ]
          rw [hray_eq]
          ring
  have hnn : 0 ≤ ∑ v : V, ((G.lapMatrix ℝ *ᵥ x) v - μ * x v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hzero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (le_antisymm hle0 hnn)
  ext v
  have hv := sq_eq_zero_iff.mp (hzero v (Finset.mem_univ v))
  simp only [Pi.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mp hv

/-- **Semiregular bipartite equality characterization for the Laplacian independence bound**:
if `G ≠ ⊥` and `I` is an independent finset of `G` attaining
`(I.card : ℝ) = |V| * (G.maxLapEigenvalue - G.minDegree) / G.maxLapEigenvalue`, then the spanning
bipartite cut subgraph `bipartiteCutGraph G (I : Set V)` is `(δ(G), μ₁(G) - δ(G))`-semiregular:
every `u ∈ I` has degree `G.minDegree` in `bipartiteCutGraph G (I : Set V)` and every `w ∉ I` has
real degree `G.maxLapEigenvalue - G.minDegree` in `bipartiteCutGraph G (I : Set V)`. -/
theorem bipartiteCutGraph_semiregular_of_indepSet_card_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hEq : (I.card : ℝ) =
      (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue) :
    (∀ u ∈ I, (bipartiteCutGraph G (I : Set V)).degree u = G.minDegree) ∧
      (∀ w ∉ I,
        ((bipartiteCutGraph G (I : Set V)).degree w : ℝ) =
          G.maxLapEigenvalue - (G.minDegree : ℝ)) := by
  let n : ℝ := (Fintype.card V : ℝ)
  let k : ℝ := (I.card : ℝ)
  let μ : ℝ := G.maxLapEigenvalue
  let δ : ℝ := (G.minDegree : ℝ)
  obtain ⟨u₀, _, _⟩ := exists_adj_of_ne_bot hG
  have : Nonempty V := ⟨u₀⟩
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_lt_μ : δ < μ := minDegree_lt_maxLapEigenvalue hG
  have hμ_pos : 0 < μ := (Nat.cast_nonneg G.minDegree).trans_lt hδ_lt_μ
  have hk_mul_μ : k * μ = n * (μ - δ) := by
    dsimp [k, n, μ, δ]
    rw [hEq, div_mul_cancel₀ _ hμ_pos.ne']
  have hnk_mul_μ : (n - k) * μ = n * δ := by linarith
  let oneI : V → ℝ := fun v ↦ if v ∈ I then 1 else 0
  let x : V → ℝ := fun v ↦ if v ∈ I then n - k else -k
  have hx_decomp : x = n • oneI - k • (1 : V → ℝ) := by
    ext v
    by_cases hv : v ∈ I <;> simp [x, oneI, hv]
  have hxx : x ⬝ᵥ x = n * k * (n - k) := by
    have hpt : ∀ v : V,
        x v * x v =
          (if v ∈ I then (n - k) ^ 2 else 0) + (if v ∈ Iᶜ then k ^ 2 else 0) := fun v ↦ by
      by_cases hv : v ∈ I <;> simp [x, hv, sq]
    have hcompl_card : (Iᶜ.card : ℝ) = n - k := by
      rw [Finset.card_compl, Nat.cast_sub I.card_le_univ]
    simp only [dotProduct]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, hcompl_card]
    dsimp [k]
    ring
  have hLx : G.lapMatrix ℝ *ᵥ x = n • (G.lapMatrix ℝ *ᵥ oneI) := by
    rw [hx_decomp, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero]
  have hxLx : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = n ^ 2 * ∑ u ∈ I, (G.degree u : ℝ) := by
    have hone_orth : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ oneI) = 0 := by
      rw [← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm, G.lapMatrix_mulVec_one_eq_zero ℝ,
        dotProduct_zero]
    rw [hLx, hx_decomp, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hone_orth,
      mul_zero, mul_zero, sub_zero, indicator_dotProduct_lapMatrix_mulVec_of_isIndepSet hI]
    ring
  have hdeg_ge : k * δ ≤ ∑ u ∈ I, (G.degree u : ℝ) := by
    have hnat := card_mul_minDegree_le_vol G I
    rw [G.vol_def] at hnat
    dsimp [k, δ]
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  have hlow : n ^ 2 * (k * δ) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    rw [hxLx]
    exact mul_le_mul_of_nonneg_left hdeg_ge (sq_nonneg n)
  have hray := G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue x
  have hrhs_eq : μ * (x ⬝ᵥ x) = n ^ 2 * (k * δ) := by
    rw [hxx]
    calc μ * (n * k * (n - k))
        = n * k * ((n - k) * μ) := by ring
      _ = n * k * (n * δ) := by rw [hnk_mul_μ]
      _ = n ^ 2 * (k * δ) := by ring
  have hray_eq : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = μ * (x ⬝ᵥ x) :=
    le_antisymm hray (hrhs_eq ▸ hlow)
  have hsum_deg_eq : ∑ u ∈ I, (G.degree u : ℝ) = k * δ := by
    have h1 : n ^ 2 * ∑ u ∈ I, (G.degree u : ℝ) = n ^ 2 * (k * δ) := by
      rw [← hxLx, hray_eq, hrhs_eq]
    exact mul_left_cancel₀ (pow_ne_zero 2 hn_pos.ne') h1
  have heig : G.lapMatrix ℝ *ᵥ x = μ • x :=
    lapMatrix_mulVec_eq_maxLapEigenvalue_smul_of_rayleigh_eq G hray_eq
  refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · have hdiff0 : ∑ v ∈ I, ((G.degree v : ℝ) - δ) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_deg_eq, Finset.sum_const, nsmul_eq_mul]
      dsimp [k]
      ring
    have hterm_nn : ∀ v ∈ I, 0 ≤ (G.degree v : ℝ) - δ := fun v _ ↦
      sub_nonneg.mpr (Nat.cast_le.mpr (G.minDegree_le_degree v))
    have hu0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff0 u hu
    have hu_deg : G.degree u = G.minDegree :=
      Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hu0)
    rw [bipartiteCutGraph_degree_of_mem hI hu, hu_deg]
  · have hw_eval := congr_fun heig w
    rw [hLx] at hw_eval
    simp only [Pi.smul_apply, smul_eq_mul] at hw_eval
    rw [lapMatrix_mulVec_indicator_of_notMem G I hw] at hw_eval
    have hxw : x w = -k := by simp [x, hw]
    rw [hxw] at hw_eval
    have hmul : n * ((G.neighborFinset w ∩ I).card : ℝ) = n * (μ - δ) := by
      linarith [hk_mul_μ, hw_eval]
    have hcard_eq : ((G.neighborFinset w ∩ I).card : ℝ) = μ - δ :=
      mul_left_cancel₀ hn_pos.ne' hmul
    rw [bipartiteCutGraph_degree_of_notMem G I hw, hcard_eq]

/-- Natural-number degree consequence on `I` under equality in the Godsil–Newman bound:
every `u ∈ I` has `(bipartiteCutGraph G (I : Set V)).degree u = G.minDegree`. -/
theorem bipartiteCutGraph_degree_eq_minDegree_of_indepSet_card_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hEq : (I.card : ℝ) =
      (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue)
    {u : V} (hu : u ∈ I) :
    (bipartiteCutGraph G (I : Set V)).degree u = G.minDegree :=
  (bipartiteCutGraph_semiregular_of_indepSet_card_eq hG hI hEq).1 u hu

/-- Real-cast degree consequence on `I` under equality in the Godsil–Newman bound:
every `u ∈ I` has `((bipartiteCutGraph G (I : Set V)).degree u : ℝ) = G.minDegree`. -/
theorem bipartiteCutGraph_degree_coe_eq_minDegree_of_indepSet_card_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hEq : (I.card : ℝ) =
      (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue)
    {u : V} (hu : u ∈ I) :
    ((bipartiteCutGraph G (I : Set V)).degree u : ℝ) = (G.minDegree : ℝ) :=
  congrArg Nat.cast (bipartiteCutGraph_degree_eq_minDegree_of_indepSet_card_eq hG hI hEq hu)

/-- Real-cast degree consequence outside `I` under equality in the Godsil–Newman bound:
every `w ∉ I` has
`((bipartiteCutGraph G (I : Set V)).degree w : ℝ) = G.maxLapEigenvalue - G.minDegree`. -/
theorem bipartiteCutGraph_degree_coe_eq_of_notMem_of_indepSet_card_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hEq : (I.card : ℝ) =
      (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue)
    {w : V} (hw : w ∉ I) :
    ((bipartiteCutGraph G (I : Set V)).degree w : ℝ) =
      G.maxLapEigenvalue - (G.minDegree : ℝ) :=
  (bipartiteCutGraph_semiregular_of_indepSet_card_eq hG hI hEq).2 w hw

end Papers.arxiv_2301_02981
