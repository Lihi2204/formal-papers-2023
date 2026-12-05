module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv-2306.14244/README.md. -/

public import Papers.arxiv_2306_14244.InclusionExclusion

/-!
# Largest H-Eigenvalue and Spectral Radius Bounds for Uniform Hypergraphs

Formalizes vertex-deletion and edge-deletion spectral radius bounds for `k`-uniform hypergraphs,
eigenvector entry bounds, regular hypergraph specializations, and exact loose `3`-cycle and
`3`-path evaluations from Section 4 of Lin, Zheng, and Zhou (`arXiv:2306.14244v1`).

## Main declarations
- **Vertex deletion (`\label{up-1}`, Example 4.5)**:
  `hypergraphSpectralRadius_deleteVertices_bounds`,
  `hypergraphSpectralRadius_deleteVertices_div_bounds`, `eigenvector_mem_posOrthant_of_isConnected`,
  `sum_pow_lt_one_of_isConnected`, `isEigenvector_uniformVec_of_isRegular`,
  `eq_uniformVec_of_isConnected_of_isRegular`,
  `hypergraphSpectralRadius_deleteVertices_ge_of_isRegular`.
- **Coordinate & single-vertex bounds (`\label{up-3}`, `\label{up-2}`)**:
  `sum_pow_le_inv_add_of_isConnected`, `eigenvector_coord_le_rpow_inv`,
  `hypergraphSpectralRadius_deleteVertex_bounds`, `hypergraphSpectralRadius_deleteVertex_div_le`,
  `hypergraphSpectralRadius_deleteVertex_eq_div_iff`.
- **Edge deletion & loose cycles/paths (`\label{bound-2}`, `\label{up-1++}`, Example 4.7)**:
  `hypergraphSpectralRadius_deleteEdges_bounds`,
  `hypergraphSpectralRadius_deleteEdge_ge_of_isRegular`, `hypergraphSpectralRadius_eq_of_isIso`,
  `looseCycle3`, `loosePath3`, `isConnected_looseCycle3`, `isConnected_loosePath3`,
  `loosePath3_isIso_deleteVertex_looseCycle3`, `looseCycle3Eigenvector`,
  `looseCycle3Eigenvector_mem_posOrthant`, `looseCycle3Eigenvector_mem_unitSphereNonneg`,
  `isEigenvector_looseCycle3Eigenvector`, `hypergraphSpectralRadius_looseCycle3`,
  `hypergraphSpectralRadius_loosePath3`, `looseCycle3_deleteVertex_lower_bound_eq`,
  `loosePath3_spectralRadius_ge_lower_bound`, `tendsto_loosePath3_spectralRadius_div_lower_bound`.

## Source correspondence & errata
- `main.tex` lines 736–864 and 1141–1199.
- **Errata**: (a) Theorem 4.3 (`\label{up-1}`, line 745) & Example 4.5 (line 788): `ρ(G)` multiplies
  `1 - k ∑_{i ∈ I} x_i^k` (resp. `n - k |I|`), not the multi-intersection sum
  (`README.md#formalization-notes` Item 4).
  (b) Theorem 4.7 (`\label{bound-2}`, lines 1141–1148): unit eigenvectors `x, y` for `ρ(G)` and
  `ρ(G - E)` lie in `Hypermatrix.unitSphereNonneg k V` (`README.md#formalization-notes` Item 3). -/

public section

namespace Papers.arxiv_2306_14244

open Filter
open scoped Finset Hypergraph Topology

variable {k : ℕ} {V : Type*}

/-! ### Section 1: Vertex-set deletion bounds (`\label{up-1}`) -/

private lemma univ_sdiff_nonempty_of_ne_univ [Fintype V] [DecidableEq V] {I : Finset V}
    (hI_ne : I ≠ Finset.univ) : (Finset.univ \ I).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦
    hI_ne (Finset.eq_univ_of_forall fun _ ↦ Finset.sdiff_eq_empty_iff_subset.mp h (by simp))
private lemma eval_zeroOutside_adjTensor_sdiff [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {lam : ℝ} {x : V → ℝ}
    (hx_eig : (adjTensor G).IsEigenvector lam x) (hsum : ∑ i : V, x i ^ k = 1) (I : Finset V) :
    (zeroOutside (adjTensor G) (Finset.univ \ I)).eval x =
      lam * (1 - (k : ℝ) * ∑ i ∈ I, x i ^ k) + (k : ℝ) * ∑ j ∈ Finset.Icc 2 k,
        ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1) * edgeMonomial x e := by
  rw [eval_zeroOutside_eq_of_isEigenvector hk (isSymmetric_adjTensor G) hx_eig hsum
      (Finset.univ \ I), show Finset.univ \ (Finset.univ \ I) = I by ext; simp, sub_eq_add_neg,
    neg_interlacingRemainder_adjTensor hk G I x]
private lemma sum_pow_restrictVec_sdiff [Fintype V] [DecidableEq V] {x : V → ℝ}
    (hsum : ∑ i : V, x i ^ k = 1) (I : Finset V) :
    (∑ i : ↥(Finset.univ \ I), restrictVec (Finset.univ \ I) x i ^ k) = 1 - ∑ i ∈ I, x i ^ k := by
  simp_rw [restrictVec_apply]; rw [Finset.sum_coe_sort (Finset.univ \ I) (fun i ↦ x i ^ k)]
  linarith [Finset.sum_sdiff (Finset.subset_univ I) (f := fun i ↦ x i ^ k)]
private lemma hypergraphSpectralRadius_induceSubtype_le [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {S : Finset V} (hS : S.Nonempty) :
    hypergraphSpectralRadius (induceSubtype G S) ≤ hypergraphSpectralRadius G := by
  have := hS.to_subtype; have : Nonempty V := ⟨hS.choose⟩
  have hz := extendByZero_mem_unitSphereNonneg (by omega)
    (Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (principalSubtensor (adjTensor G) S))
  rw [hypergraphSpectralRadius_eq_adjTensor, hypergraphSpectralRadius_eq_adjTensor,
    adjTensor_induceSubtype, Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk
      (isSymmetric_principalSubtensor (isSymmetric_adjTensor G) S)
      (isNonneg_principalSubtensor (isNonneg_adjTensor G) S), ← eval_zeroOutside_extendByZero]
  refine (Hypermatrix.eval_mono (fun m ↦ ?_) hz.1).trans
    (Hypermatrix.eval_le_spectralRadius hk (isSymmetric_adjTensor G) (isNonneg_adjTensor G) hz)
  rw [zeroOutside_apply]; split_ifs; exacts [le_rfl, isNonneg_adjTensor G m]
private lemma deleteVertices_num_le [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) {I : Finset V}
    (hI_ne : I ≠ Finset.univ) :
    hypergraphSpectralRadius G * (1 - (k : ℝ) * ∑ i ∈ I, x i ^ k) + (k : ℝ) * ∑ j ∈ Finset.Icc 2 k,
        ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1) * edgeMonomial x e ≤
      hypergraphSpectralRadius (deleteVertices G I) * (1 - ∑ i ∈ I, x i ^ k) := by
  have := (univ_sdiff_nonempty_of_ne_univ hI_ne).to_subtype
  rw [← eval_zeroOutside_adjTensor_sdiff hk G hx_eig hx_sph.2 I,
    eval_zeroOutside_eq_eval_principalSubtensor, ← adjTensor_deleteVertices,
    ← sum_pow_restrictVec_sdiff hx_sph.2 I, hypergraphSpectralRadius_eq_adjTensor]
  exact Hypermatrix.eval_le_spectralRadius_mul_sum_pow hk (isSymmetric_adjTensor _)
    (isNonneg_adjTensor _) (fun i ↦ by rw [restrictVec_apply]; exact hx_sph.1 i.1)

/-- Lower and upper bounds on `ρ(G - I)` for `2 ≤ k` and `I ≠ Finset.univ`. -/
theorem hypergraphSpectralRadius_deleteVertices_bounds [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) {I : Finset V}
    (hI_ne : I ≠ Finset.univ) :
    hypergraphSpectralRadius G * (1 - (k : ℝ) * ∑ i ∈ I, x i ^ k) + (k : ℝ) * ∑ j ∈ Finset.Icc 2 k,
        ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1) * edgeMonomial x e ≤
      hypergraphSpectralRadius (deleteVertices G I) ∧
      hypergraphSpectralRadius (deleteVertices G I) ≤ hypergraphSpectralRadius G :=
  ⟨(deleteVertices_num_le hk G hx_sph hx_eig hI_ne).trans (mul_le_of_le_one_right
    (hypergraphSpectralRadius_nonneg _) (sub_le_self 1 (Finset.sum_nonneg fun i _ ↦
      pow_nonneg (hx_sph.1 i) k))), deleteVertices_def G I ▸
    hypergraphSpectralRadius_induceSubtype_le hk G (univ_sdiff_nonempty_of_ne_univ hI_ne)⟩

/-- Divided lower bound and monotonicity upper bound on `ρ(G - I)` for `2 ≤ k` whenever
`I ≠ Finset.univ` and `∑ i ∈ I, x i ^ k ≠ 1`. -/
theorem hypergraphSpectralRadius_deleteVertices_div_bounds [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) {I : Finset V}
    (hI_ne : I ≠ Finset.univ) (hsum_ne : ∑ i ∈ I, x i ^ k ≠ 1) :
    (hypergraphSpectralRadius G * (1 - (k : ℝ) * ∑ i ∈ I, x i ^ k) + (k : ℝ) * ∑ j ∈ Finset.Icc 2 k,
        ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1) * edgeMonomial x e) /
        (1 - ∑ i ∈ I, x i ^ k) ≤ hypergraphSpectralRadius (deleteVertices G I) ∧
      hypergraphSpectralRadius (deleteVertices G I) ≤ hypergraphSpectralRadius G :=
  ⟨(div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ I) fun i _ _ ↦ pow_nonneg (hx_sph.1 i) k).trans_eq hx_sph.2)
      hsum_ne))).mpr (deleteVertices_num_le hk G hx_sph hx_eig hI_ne),
    deleteVertices_def G I ▸ hypergraphSpectralRadius_induceSubtype_le hk G
      (univ_sdiff_nonempty_of_ne_univ hI_ne)⟩

/-- Every unit nonnegative eigenvector for `ρ(G)` of a connected `G` (`2 ≤ k`) is positive. -/
theorem eigenvector_mem_posOrthant_of_isConnected [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hConn : G.toHypergraph.IsConnected) {x : V → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) :
    x ∈ Hypermatrix.posOrthant V := by
  rw [hypergraphSpectralRadius_eq_adjTensor] at hx_eig
  exact Hypermatrix.mem_posOrthant_of_isMaxOn_unitSphereNonneg hk (isNonneg_adjTensor G)
    ((isWeaklyIrreducible_adjTensor_iff_isConnected hk G).mpr hConn) hx_sph
    ((Hypermatrix.isMaxOn_unitSphereNonneg_iff_isEigenvector hk (isSymmetric_adjTensor G)
      (isNonneg_adjTensor G) hx_sph).mpr hx_eig)

/-- For connected `G` (`2 ≤ k`), any unit nonnegative eigenvector `x` for `ρ(G)` lies in
`Hypermatrix.posOrthant V` and satisfies `∑ i ∈ I, x i ^ k < 1` for `I ≠ Finset.univ`. -/
theorem sum_pow_lt_one_of_isConnected [Fintype V] (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V}
    (hConn : G.toHypergraph.IsConnected) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) {I : Finset V}
    (hI_ne : I ≠ Finset.univ) : x ∈ Hypermatrix.posOrthant V ∧ ∑ i ∈ I, x i ^ k < 1 := by
  classical
  obtain ⟨j₀, hj₀⟩ := univ_sdiff_nonempty_of_ne_univ hI_ne; have : Nonempty V := ⟨j₀⟩
  have hx_pos := eigenvector_mem_posOrthant_of_isConnected hk hConn hx_sph hx_eig
  exact ⟨hx_pos, by linarith [pow_pos (hx_pos j₀) k, Finset.single_le_sum (fun i _ ↦
    pow_nonneg (hx_sph.1 i) k) hj₀, Finset.sum_sdiff (Finset.subset_univ I) (f := fun i ↦ x i ^ k),
    hx_sph.2]⟩

/-! ### Section 2: Regular hypergraphs and vertex-set deletion (Example 4.5) -/

private lemma uniformVec_pow_eq_inv_card [Fintype V] [Nonempty V] (hk : 1 ≤ k) (i : V) :
    Hypermatrix.uniformVec k V i ^ k = (Fintype.card V : ℝ)⁻¹ := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Hypermatrix.uniformVec_apply, ← Real.rpow_natCast, ← Real.rpow_mul hcard.le,
    div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one]
private lemma edgeMonomial_uniformVec [Fintype V] [Nonempty V] (hk : 1 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {e : Finset V} (he : e ∈ G.edges) :
    edgeMonomial (Hypermatrix.uniformVec k V) e = (Fintype.card V : ℝ)⁻¹ := by
  rw [edgeMonomial_apply, Finset.prod_congr rfl (fun w _ ↦ Hypermatrix.uniformVec_apply k V w),
    Finset.prod_const, G.edge_card e he]
  have h := uniformVec_pow_eq_inv_card hk (Classical.arbitrary V)
  rwa [Hypermatrix.uniformVec_apply] at h

/-- `Hypermatrix.uniformVec k V` is a unit nonnegative eigenvector for `ρ(G)` of regular `G`. -/
theorem isEigenvector_uniformVec_of_isRegular [Fintype V] [Nonempty V] (hk : 1 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hReg : G.toHypergraph.IsRegular) :
    Hypermatrix.uniformVec k V ∈ Hypermatrix.unitSphereNonneg k V ∧
      (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) (Hypermatrix.uniformVec k V) := by
  obtain ⟨d, hd⟩ := (Hypergraph.isRegular_iff G.toHypergraph).mp hReg
  have hdeg := (G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
    G.toHypergraph_vertexSet d).mp hd
  have h1 : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) (1 : V → ℝ) := by
    refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V)), funext fun i ↦ ?_⟩
    rw [adjTensor_def, G.toHypergraph.contract_adjTensor_one hk G.isUniform_toHypergraph i, hdeg i,
      hypergraphSpectralRadius_def,
      hd.spectralRadius_eq hk G.toHypergraph_vertexSet G.isUniform_toHypergraph]
    simp [Hypermatrix.powVec_apply]
  have hc : 0 < (Fintype.card V : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hu : Hypermatrix.uniformVec k V =
      ((Fintype.card V : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) • (1 : V → ℝ) :=
    funext fun _ ↦ by simp [Hypermatrix.uniformVec_apply]
  exact ⟨Hypermatrix.uniformVec_mem_unitSphereNonneg hk, hu ▸ h1.smul hk hc.ne'⟩

/-- `Hypermatrix.uniformVec k V` is the unique unit nonnegative eigenvector for `ρ(G)` when `G` is
connected and regular (`2 ≤ k`). -/
theorem eq_uniformVec_of_isConnected_of_isRegular [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hConn : G.toHypergraph.IsConnected)
    (hReg : G.toHypergraph.IsRegular) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) :
    x = Hypermatrix.uniformVec k V := by
  have hIrr := (isWeaklyIrreducible_adjTensor_iff_isConnected hk G).mpr hConn
  rcases isEigenvector_uniformVec_of_isRegular (by omega) hReg with ⟨hu_sph, hu_eig⟩
  rw [hypergraphSpectralRadius_eq_adjTensor] at hx_eig hu_eig
  exact (Hypermatrix.eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hk
      (isSymmetric_adjTensor G) (isNonneg_adjTensor G) hIrr hx_sph hx_eig).trans
    (Hypermatrix.eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hk
      (isSymmetric_adjTensor G) (isNonneg_adjTensor G) hIrr hu_sph hu_eig).symm

/-- Explicit vertex-deletion lower bound on `ρ(G - I)` for regular `G` (`2 ≤ k`, `I ≠ univ`). -/
theorem hypergraphSpectralRadius_deleteVertices_ge_of_isRegular [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V} (hReg : G.toHypergraph.IsRegular)
    {I : Finset V} (hI_ne : I ≠ Finset.univ) :
    (hypergraphSpectralRadius G * ((Fintype.card V : ℝ) - (k : ℝ) * (#I : ℝ)) + (k : ℝ) *
        ∑ j ∈ Finset.Icc 2 k, ∑ _ ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1)) /
        ((Fintype.card V : ℝ) - (#I : ℝ)) ≤ hypergraphSpectralRadius (deleteVertices G I) := by
  have : Nonempty V := ⟨(univ_sdiff_nonempty_of_ne_univ hI_ne).choose⟩
  rcases isEigenvector_uniformVec_of_isRegular (by omega) hReg with ⟨hu_sph, hu_eig⟩
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hI_lt_R : (#I : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_lt.mpr (by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hI_ne))
  have hsum_I : ∑ i ∈ I, Hypermatrix.uniformVec k V i ^ k = (#I : ℝ) * (Fintype.card V : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl (fun i _ ↦ uniformVec_pow_eq_inv_card (by omega) i),
      Finset.sum_const, nsmul_eq_mul]
  have hsum_ne : ∑ i ∈ I, Hypermatrix.uniformVec k V i ^ k ≠ 1 := by
    rw [hsum_I]; intro hEq; field_simp [hn_pos.ne'] at hEq; linarith
  have hmain := (hypergraphSpectralRadius_deleteVertices_div_bounds hk G hu_sph hu_eig hI_ne
    hsum_ne).1
  have hedges : (∑ j ∈ Finset.Icc 2 k, ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j),
        ((j : ℝ) - 1) * edgeMonomial (Hypermatrix.uniformVec k V) e) =
      (∑ j ∈ Finset.Icc 2 k, ∑ _ ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1)) *
        (Fintype.card V : ℝ)⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e he ↦
      by rw [edgeMonomial_uniformVec (by omega) (Finset.mem_filter.mp he).1]
  rw [hsum_I, hedges] at hmain; have hdiff_ne : (Fintype.card V : ℝ) - (#I : ℝ) ≠ 0 := by linarith
  exact (le_of_eq (by field_simp [hn_pos.ne', hdiff_ne])).trans hmain

/-! ### Section 3: Eigenvector coordinate sum and entry bounds (`\label{up-3}`) -/

private lemma sum_filter_inter_singleton_eq_zero [DecidableEq V]
    (G : TauCeti.UniformHypergraph k V) (v : V) (f : ℕ → Finset V → ℝ) :
    (∑ j ∈ Finset.Icc 2 k, ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ {v}) = j), f j e) = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun e he ↦ ?_
  have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_filter.mp he).2
  have : #(e ∩ {v}) ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp); omega

/-- Upper bound `∑ i ∈ I, x i ^ k ≤ 1 / k + (1 / ρ(G)) * ∑_{j = 2}^k ∑_{|e ∩ I| = j} (j - 1) x^e`
for a unit nonnegative eigenvector `x` of a connected `k`-uniform hypergraph (`2 ≤ k ≤ |V|`). -/
theorem sum_pow_le_inv_add_of_isConnected [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (hkv : k ≤ Fintype.card V) (G : TauCeti.UniformHypergraph k V)
    (hConn : G.toHypergraph.IsConnected) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (I : Finset V) :
    ∑ i ∈ I, x i ^ k ≤ 1 / (k : ℝ) + (1 / hypergraphSpectralRadius G) * ∑ j ∈ Finset.Icc 2 k,
      ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1) * edgeMonomial x e := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hρ_pos : 0 < hypergraphSpectralRadius G := hypergraphSpectralRadius_eq_adjTensor G ▸
    Hypermatrix.spectralRadius_pos_of_isWeaklyIrreducible hk (isSymmetric_adjTensor G)
      (isNonneg_adjTensor G) ((isWeaklyIrreducible_adjTensor_iff_isConnected hk G).mpr hConn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn := Hypermatrix.eval_nonneg
    (isNonneg_zeroOutside (isNonneg_adjTensor G) (Finset.univ \ I)) hx_sph.1
  rw [eval_zeroOutside_adjTensor_sdiff hk G hx_eig hx_sph.2 I] at hnn
  set S := ∑ j ∈ Finset.Icc 2 k,
    ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1) * edgeMonomial x e
  exact ((le_div_iff₀' (mul_pos hk_pos hρ_pos)).mpr (by linarith :
    ((k : ℝ) * hypergraphSpectralRadius G) * (∑ i ∈ I, x i ^ k) ≤
      hypergraphSpectralRadius G + (k : ℝ) * S)).trans_eq (by field_simp [hk_pos.ne', hρ_pos.ne'])

/-- Every coordinate `x v` of a unit nonnegative eigenvector `x` for `ρ(G)` of a connected
`k`-uniform hypergraph `G` (`2 ≤ k ≤ Fintype.card V`) satisfies `x v ≤ (1 / k) ^ (1 / k)`. -/
theorem eigenvector_coord_le_rpow_inv [Fintype V] (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V)
    (G : TauCeti.UniformHypergraph k V) (hConn : G.toHypergraph.IsConnected) {x : V → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    x v ^ k ≤ 1 / (k : ℝ) ∧ x v ≤ (1 / (k : ℝ)) ^ (1 / (k : ℝ)) := by
  classical
  have hpow : x v ^ k ≤ 1 / (k : ℝ) := by
    have h := sum_pow_le_inv_add_of_isConnected hk hkv G hConn hx_sph hx_eig {v}
    rwa [Finset.sum_singleton, sum_filter_inter_singleton_eq_zero, mul_zero, add_zero] at h
  have hroot : (x v ^ k) ^ (1 / (k : ℝ)) = x v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx_sph.1 v),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  exact ⟨hpow, hroot ▸ Real.rpow_le_rpow (pow_nonneg (hx_sph.1 v) k) hpow (by positivity)⟩

/-! ### Section 4: Single-vertex deletion bounds and equality characterization (`\label{up-2}`) -/

private lemma singleton_ne_univ_of_two_le_card [Fintype V] (hcard : 2 ≤ Fintype.card V) (v : V) :
    ({v} : Finset V) ≠ Finset.univ := fun h ↦ by
  have : Fintype.card V = 1 := by rw [← Finset.card_univ, ← h, Finset.card_singleton]
  omega

/-- Single-vertex deletion bounds `(1 - k * x v ^ k) * ρ(G) ≤ ρ(G - v) ≤ ρ(G)` for `2 ≤ k ≤ |V|`. -/
theorem hypergraphSpectralRadius_deleteVertex_bounds [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (hkv : k ≤ Fintype.card V) (G : TauCeti.UniformHypergraph k V) {x : V → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    (1 - (k : ℝ) * x v ^ k) * hypergraphSpectralRadius G ≤
      hypergraphSpectralRadius (deleteVertex G v) ∧
      hypergraphSpectralRadius (deleteVertex G v) ≤ hypergraphSpectralRadius G := by
  have h := hypergraphSpectralRadius_deleteVertices_bounds hk G hx_sph hx_eig
    (singleton_ne_univ_of_two_le_card (hk.trans hkv) v)
  rwa [← deleteVertex_def, Finset.sum_singleton, sum_filter_inter_singleton_eq_zero,
    mul_zero, add_zero, mul_comm (hypergraphSpectralRadius G)] at h

/-- Divided single-vertex deletion bound `(1 - k * x v ^ k) / (1 - x v ^ k) * ρ(G) ≤ ρ(G - v)`. -/
theorem hypergraphSpectralRadius_deleteVertex_div_le [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) {v : V}
    (hxv : x v ^ k ≠ 1) : (1 - (k : ℝ) * x v ^ k) / (1 - x v ^ k) * hypergraphSpectralRadius G ≤
      hypergraphSpectralRadius (deleteVertex G v) := by
  have hv_ne : ({v} : Finset V) ≠ Finset.univ := fun h ↦ hxv (by simpa [← h] using hx_sph.2)
  have h := (hypergraphSpectralRadius_deleteVertices_div_bounds hk G hx_sph hx_eig hv_ne
    (by simpa using hxv)).1
  rw [← deleteVertex_def, Finset.sum_singleton, sum_filter_inter_singleton_eq_zero,
    mul_zero, add_zero] at h; exact (le_of_eq (by ring)).trans h

/-- For a connected `k`-uniform hypergraph `G` (`2 ≤ k ≤ |V|`), equality holds in the divided
single-vertex deletion bound if and only if `restrictVec (Finset.univ \ {v}) x` is an eigenvector
of `adjTensor (deleteVertex G v)` associated with `hypergraphSpectralRadius (deleteVertex G v)`. -/
theorem hypergraphSpectralRadius_deleteVertex_eq_div_iff [Fintype V] [DecidableEq V] (hk : 2 ≤ k)
    (hkv : k ≤ Fintype.card V) (G : TauCeti.UniformHypergraph k V)
    (hConn : G.toHypergraph.IsConnected) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    hypergraphSpectralRadius (deleteVertex G v) =
        (1 - (k : ℝ) * x v ^ k) / (1 - x v ^ k) * hypergraphSpectralRadius G ↔
      (adjTensor (deleteVertex G v)).IsEigenvector (hypergraphSpectralRadius (deleteVertex G v))
        (restrictVec (Finset.univ \ {v}) x) := by
  have hv_ne := singleton_ne_univ_of_two_le_card (hk.trans hkv) v
  have := (univ_sdiff_nonempty_of_ne_univ hv_ne).to_subtype
  have hlt := (sum_pow_lt_one_of_isConnected hk hConn hx_sph hx_eig hv_ne).2
  rw [Finset.sum_singleton] at hlt; have hden : 0 < 1 - x v ^ k := sub_pos.mpr hlt
  set y := restrictVec (Finset.univ \ {v}) x
  have hy_sum : (∑ w : ↥(Finset.univ \ {v}), y w ^ k) = 1 - x v ^ k := by
    simpa [y] using sum_pow_restrictVec_sdiff hx_sph.2 {v}
  have hy_ev : (adjTensor (deleteVertex G v)).eval y =
      (1 - (k : ℝ) * x v ^ k) * hypergraphSpectralRadius G := by
    rw [deleteVertex_def, adjTensor_deleteVertices, ← eval_zeroOutside_eq_eval_principalSubtensor,
      eval_zeroOutside_adjTensor_sdiff hk G hx_eig hx_sph.2 {v}, Finset.sum_singleton,
      sum_filter_inter_singleton_eq_zero, mul_zero, add_zero, mul_comm]
  set c := (1 - x v ^ k) ^ (-(1 : ℝ) / (k : ℝ)); have hc_pos : 0 < c := Real.rpow_pos_of_pos hden _
  have hc_pow : c ^ k = (1 - x v ^ k)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hden.le,
      div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one]
  have hcy_sph : c • y ∈ Hypermatrix.unitSphereNonneg k ↥(Finset.univ \ {v}) :=
    ⟨fun _ ↦ mul_nonneg hc_pos.le (by dsimp [y]; rw [restrictVec_apply]; exact hx_sph.1 _), by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hy_sum, hc_pow,
        inv_mul_cancel₀ hden.ne']⟩
  have hcy_ev : (adjTensor (deleteVertex G v)).eval (c • y) =
      (1 - (k : ℝ) * x v ^ k) / (1 - x v ^ k) * hypergraphSpectralRadius G := by
    rw [Hypermatrix.eval_smul_right, hy_ev, hc_pow]; ring
  rw [← hcy_ev, eq_comm, hypergraphSpectralRadius_eq_adjTensor,
    Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk (isSymmetric_adjTensor _)
      (isNonneg_adjTensor _) hcy_sph]
  exact ⟨fun hcy ↦ (inv_smul_smul₀ hc_pos.ne' y).symm ▸
      hcy.smul (by omega) (inv_ne_zero hc_pos.ne'), fun hy ↦ hy.smul (by omega) hc_pos.ne'⟩

/-! ### Section 5: Edge-set and single-edge deletion bounds (`\label{bound-2}`, `\label{up-1++}`) -/

private lemma eval_adjTensor_deleteEdges [Fintype V] [DecidableEq V] (hk : 1 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {E : Finset (Finset V)} (hE : E ⊆ G.edges) (z : V → ℝ) :
    (adjTensor (deleteEdges G E)).eval z =
      (adjTensor G).eval z - (k : ℝ) * ∑ e ∈ E, edgeMonomial z e := by
  rw [eval_adjTensor_eq hk (deleteEdges G E) z, eval_adjTensor_eq hk G z, edges_deleteEdges]
  have hs := congrArg ((k : ℝ) * ·) (Finset.sum_sdiff hE (f := edgeMonomial z))
  linarith [mul_add (k : ℝ) (∑ e ∈ G.edges \ E, edgeMonomial z e) (∑ e ∈ E, edgeMonomial z e)]

/-- Two-sided spectral radius bounds under deleting `E ⊆ G.edges` (`2 ≤ k`) in terms of unit
nonnegative eigenvectors `x` for `ρ(G)` and `y` for `ρ(G - E)`. -/
theorem hypergraphSpectralRadius_deleteEdges_bounds [Fintype V] [DecidableEq V] [Nonempty V]
    (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) {E : Finset (Finset V)} (hE : E ⊆ G.edges)
    {x y : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x)
    (hy_sph : y ∈ Hypermatrix.unitSphereNonneg k V)
    (hy_eig : (adjTensor (deleteEdges G E)).IsEigenvector
      (hypergraphSpectralRadius (deleteEdges G E)) y) :
    hypergraphSpectralRadius G - (k : ℝ) * ∑ e ∈ E, edgeMonomial x e ≤
      hypergraphSpectralRadius (deleteEdges G E) ∧ hypergraphSpectralRadius (deleteEdges G E) ≤
        hypergraphSpectralRadius G - (k : ℝ) * ∑ e ∈ E, edgeMonomial y e := by
  have hx_ev : (adjTensor G).eval x = hypergraphSpectralRadius G := by
    rw [hx_eig.eval_eq (by omega), hx_sph.2, mul_one]
  have hy_ev : (adjTensor (deleteEdges G E)).eval y = hypergraphSpectralRadius (deleteEdges G E) :=
    by rw [hy_eig.eval_eq (by omega), hy_sph.2, mul_one]
  refine ⟨?_, ?_⟩
  · rw [← hx_ev, ← eval_adjTensor_deleteEdges (by omega) G hE x,
      hypergraphSpectralRadius_eq_adjTensor]
    exact Hypermatrix.eval_le_spectralRadius hk (isSymmetric_adjTensor (deleteEdges G E))
      (isNonneg_adjTensor (deleteEdges G E)) hx_sph
  · have hle := Hypermatrix.eval_le_spectralRadius hk (isSymmetric_adjTensor G)
      (isNonneg_adjTensor G) hy_sph
    rw [← hypergraphSpectralRadius_eq_adjTensor] at hle
    linarith [eval_adjTensor_deleteEdges (by omega) G hE y]

/-- Deleting `e ∈ G.edges` from regular `G` (`2 ≤ k`) decreases `ρ` by at most `k / |V|`. -/
theorem hypergraphSpectralRadius_deleteEdge_ge_of_isRegular [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V} (hReg : G.toHypergraph.IsRegular)
    {e : Finset V} (he : e ∈ G.edges) : hypergraphSpectralRadius G -
      (k : ℝ) / (Fintype.card V : ℝ) ≤ hypergraphSpectralRadius (deleteEdge G e) := by
  have : Nonempty V := ⟨(Finset.card_pos.mp (by rw [G.edge_card e he]; omega)).choose⟩
  rcases isEigenvector_uniformVec_of_isRegular (by omega) hReg with ⟨hu_sph, hu_eig⟩
  obtain ⟨_, y, hy_sph, hy_eig⟩ :=
    perron_frobenius_nonneg_tensor hk (isNonneg_adjTensor (deleteEdges G {e}))
  rw [← hypergraphSpectralRadius_eq_adjTensor] at hy_eig
  have h := (hypergraphSpectralRadius_deleteEdges_bounds hk G (Finset.singleton_subset_iff.mpr he)
    hu_sph hu_eig hy_sph hy_eig).1
  rwa [← deleteEdge_def, Finset.sum_singleton, edgeMonomial_uniformVec (by omega) he,
    ← div_eq_mul_inv] at h

/-! ### Section 6: Loose `3`-cycles `C_{2n}^3` and loose `3`-paths `P_{2n-1}^3` (Example 4.7) -/

private lemma hypergraphSpectralRadius_le_of_iso {U W : Type*} [Fintype U] [Fintype W]
    [Nonempty U] [Nonempty W] (hk : 2 ≤ k) {G₁ : TauCeti.UniformHypergraph k U}
    {G₂ : TauCeti.UniformHypergraph k W} (ψ : G₁.Iso G₂) :
    hypergraphSpectralRadius G₂ ≤ hypergraphSpectralRadius G₁ := by
  let y := Hypermatrix.principalEigenvector hk (adjTensor G₂)
  have hy := Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (adjTensor G₂)
  have hx : (y ∘ ψ) ∈ Hypermatrix.unitSphereNonneg k U :=
    ⟨fun a ↦ hy.1 (ψ a), (Equiv.sum_comp ψ.toEquiv (fun b ↦ y b ^ k)).trans hy.2⟩
  have hev : (adjTensor G₂).eval y = (adjTensor G₁).eval (y ∘ ψ) := by
    rw [eval_adjTensor_eq (by omega) G₂ y, eval_adjTensor_eq (by omega) G₁ (y ∘ ψ)]; congr 1; symm
    exact Finset.sum_bij (fun e _ ↦ e.map ψ.toEquiv.toEmbedding)
      (fun _ he ↦ ψ.map_mem_edges_iff.mpr he)
      (fun _ _ _ _ hEq ↦ Finset.map_injective ψ.toEquiv.toEmbedding hEq)
      (fun e' he' ↦ ⟨e'.map ψ.symm.toEquiv.toEmbedding, ψ.symm.map_mem_edges_iff.mpr he', by
        ext; simp⟩) (fun _ _ ↦ by simp [edgeMonomial_apply, Finset.prod_map])
  rw [hypergraphSpectralRadius_eq_adjTensor G₂, hypergraphSpectralRadius_eq_adjTensor G₁,
    Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk (isSymmetric_adjTensor G₂)
      (isNonneg_adjTensor G₂), hev]
  exact Hypermatrix.eval_le_spectralRadius hk (isSymmetric_adjTensor G₁) (isNonneg_adjTensor G₁) hx

/-- Isomorphic `k`-uniform hypergraphs (`2 ≤ k`) on nonempty finite vertices have equal `ρ`. -/
theorem hypergraphSpectralRadius_eq_of_isIso {U W : Type*} [Fintype U] [Fintype W]
    [Nonempty U] [Nonempty W] (hk : 2 ≤ k) {F : TauCeti.UniformHypergraph k U}
    {H : TauCeti.UniformHypergraph k W} (hIso : F.IsIso H) :
    hypergraphSpectralRadius F = hypergraphSpectralRadius H := by
  rcases TauCeti.UniformHypergraph.isIso_iff.mp hIso with ⟨φ⟩
  exact le_antisymm (hypergraphSpectralRadius_le_of_iso hk φ.symm)
    (hypergraphSpectralRadius_le_of_iso hk φ)

private lemma rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
private lemma if_mem_triple_edgeMonomial_erase [DecidableEq V] (x : V → ℝ)
    {u₀ u₁ u₂ : V} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂) (v : V) :
    (if v ∈ ({u₀, u₁, u₂} : Finset V) then edgeMonomial x (({u₀, u₁, u₂} : Finset V).erase v)
      else 0) = (if v = u₀ then x u₁ * x u₂ else 0) + (if v = u₁ then x u₀ * x u₂ else 0) +
      (if v = u₂ then x u₀ * x u₁ else 0) := by
  rcases eq_or_ne v u₀ with rfl | hv0
  · rw [ite_eq_left (by simp), show ({v, u₁, u₂} : Finset V).erase v = {u₁, u₂} by ext; simp; grind,
      edgeMonomial_apply, Finset.prod_pair h12, ite_eq_left rfl, ite_eq_right h01, ite_eq_right h02,
      add_zero, add_zero]
  · rcases eq_or_ne v u₁ with rfl | hv1
    · rw [ite_eq_left (by simp), show ({u₀, v, u₂} : Finset V).erase v = {u₀, u₂} by
        ext; simp; grind, edgeMonomial_apply, Finset.prod_pair h02, ite_eq_right hv0,
        ite_eq_left rfl, ite_eq_right h12, zero_add, add_zero]
    · rcases eq_or_ne v u₂ with rfl | hv2
      · rw [ite_eq_left (by simp), show ({u₀, u₁, v} : Finset V).erase v = {u₀, u₁} by
          ext; simp; grind, edgeMonomial_apply, Finset.prod_pair h01, ite_eq_right hv0,
          ite_eq_right hv1, ite_eq_left rfl, zero_add, zero_add]
      · rw [ite_eq_right (by simp [hv0, hv1, hv2]), ite_eq_right hv0, ite_eq_right hv1,
          ite_eq_right hv2, add_zero, add_zero]
private lemma sum_ite_val_eq {m M : ℕ} (u : Fin m → Fin M) (f : Fin m → ℝ) (v : Fin M)
    {t : ℕ} (hiff : ∀ i : Fin m, v = u i ↔ i.1 = t) :
    (∑ i : Fin m, if v = u i then f i else 0) = if ht : t < m then f ⟨t, ht⟩ else 0 := by
  split_ifs with ht
  · rw [Finset.sum_eq_single ⟨t, ht⟩ (fun i _ hne ↦ ite_eq_right fun hv ↦
      hne (Fin.ext ((hiff i).mp hv))) (fun h ↦ (h (Finset.mem_univ _)).elim),
      ite_eq_left ((hiff ⟨t, ht⟩).mpr rfl)]
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hv ↦ ht ((hiff i).mp hv ▸ i.2)
private lemma contract_even_odd_triple {M m : ℕ} {G : TauCeti.UniformHypergraph 3 (Fin M)}
    {u₀ u₁ u₂ : Fin m → Fin M} (hedges : G.edges = Finset.univ.image fun i ↦ {u₀ i, u₁ i, u₂ i})
    (hu₀ : ∀ i, (u₀ i).1 = 2 * i.1) (hu₁ : ∀ i, (u₁ i).1 = 2 * i.1 + 1)
    (hu₂_even : ∀ i, (u₂ i).1 % 2 = 0) (h02 : ∀ i, u₀ i ≠ u₂ i) (x : Fin M → ℝ) (v : Fin M) :
    (adjTensor G).contract x v = if v.1 % 2 = 0 then
        (if h : v.1 / 2 < m then x (u₁ ⟨v.1 / 2, h⟩) * x (u₂ ⟨v.1 / 2, h⟩) else 0) +
        (∑ i : Fin m, if v = u₂ i then x (u₀ i) * x (u₁ i) else 0)
      else if h : v.1 / 2 < m then x (u₀ ⟨v.1 / 2, h⟩) * x (u₂ ⟨v.1 / 2, h⟩) else 0 := by
  have h01 : ∀ i, u₀ i ≠ u₁ i := fun i h ↦ by have := congrArg Fin.val h; grind
  have h12 : ∀ i, u₁ i ≠ u₂ i := fun i h ↦ by have := congrArg Fin.val h; grind
  have hinj : Function.Injective (fun i : Fin m ↦ ({u₀ i, u₁ i, u₂ i} : Finset (Fin M))) := by
    intro i j hEq; have hmem : u₁ i ∈ ({u₀ i, u₁ i, u₂ i} : Finset (Fin M)) := by simp
    change ({u₀ i, u₁ i, u₂ i} : Finset (Fin M)) = {u₀ j, u₁ j, u₂ j} at hEq; rw [hEq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    exact Fin.ext (by have := hu₁ i; have := hu₀ j; have := hu₁ j; have := hu₂_even j; omega)
  have hinc : G.incEdges v = G.edges.filter (v ∈ ·) := by
    ext e; simp [TauCeti.UniformHypergraph.mem_incEdges_iff]
  rw [contract_adjTensor_eq (by decide : 1 ≤ 3), hinc, Finset.sum_filter, hedges,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  simp_rw [if_mem_triple_edgeMonomial_erase x (h01 _) (h02 _) (h12 _) v, Finset.sum_add_distrib]
  by_cases hpar : v.1 % 2 = 0
  · rw [ite_eq_left hpar, sum_ite_val_eq u₀ _ v (t := v.1 / 2) (fun i ↦ by
      rw [Fin.ext_iff, hu₀]; omega), Finset.sum_eq_zero (fun i _ ↦ ite_eq_right fun hv ↦ by
      have := congrArg Fin.val hv; have := hu₁ i; omega), add_zero]
  · rw [ite_eq_right hpar, sum_ite_val_eq u₁ _ v (t := v.1 / 2) (fun i ↦ by
      rw [Fin.ext_iff, hu₁]; omega), Finset.sum_eq_zero (fun i _ ↦ ite_eq_right fun hv ↦ by
      have := congrArg Fin.val hv; have := hu₀ i; omega), Finset.sum_eq_zero (fun i _ ↦
      ite_eq_right fun hv ↦ by have := congrArg Fin.val hv; have := hu₂_even i; omega),
      zero_add, add_zero]
private lemma card_triple [DecidableEq V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #({a, b, c} : Finset V) = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
private def looseCycle3Edge (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : Finset (Fin (2 * n)) :=
  {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩,
    ⟨(2 * i.1 + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩}
private lemma looseCycle3Edge_distinct (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (⟨2 * i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨(2 * i.1 + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩ ∧
    ((2 * i.1 + 2) % (2 * n)) % 2 = 0 := by
  have hi := i.2; by_cases hlt : i.1 + 1 < n
  · have hm : (2 * i.1 + 2) % (2 * n) = 2 * i.1 + 2 := Nat.mod_eq_of_lt (by omega)
    exact ⟨fun h ↦ by have := Fin.mk.inj h; omega, by omega⟩
  · have hm : (2 * i.1 + 2) % (2 * n) = 0 := by
      rw [show 2 * i.1 + 2 = 2 * n by omega, Nat.mod_self]
    exact ⟨fun h ↦ by have := Fin.mk.inj h; omega, by omega⟩

/-- The `3`-uniform loose hypercycle `C_{2n}^3` (`3 ≤ n`) on `Fin (2 * n)` with `n` consecutive
triples `{2i, 2i + 1, (2i + 2) mod 2n}` for `0 ≤ i < n`. -/
def looseCycle3 (n : ℕ) (hn : 3 ≤ n) : TauCeti.UniformHypergraph 3 (Fin (2 * n)) where
  edges := Finset.univ.image (looseCycle3Edge n hn)
  edge_card e he := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have hd := looseCycle3Edge_distinct n hn i
    exact card_triple (fun h ↦ by have := Fin.mk.inj h; omega) hd.1
      (fun h ↦ by have := hd.2; have := Fin.mk.inj h; omega)

private def loosePath3Edge (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) : Finset (Fin (2 * n - 1)) :=
  {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩, ⟨2 * i.1 + 2, by omega⟩}

/-- The `3`-uniform loose hyperpath `P_{2n-1}^3` (`3 ≤ n`) on `Fin (2 * n - 1)` with `n - 1`
consecutive triples `{2i, 2i + 1, 2i + 2}` for `0 ≤ i < n - 1`. -/
def loosePath3 (n : ℕ) (hn : 3 ≤ n) : TauCeti.UniformHypergraph 3 (Fin (2 * n - 1)) where
  edges := Finset.univ.image (loosePath3Edge n hn)
  edge_card e he := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact card_triple (fun h ↦ by have := Fin.mk.inj h; omega)
      (fun h ↦ by have := Fin.mk.inj h; omega) (fun h ↦ by have := Fin.mk.inj h; omega)

private lemma isConnected_of_consecutive_edges {M : ℕ} (hM : 1 ≤ M)
    {G : TauCeti.UniformHypergraph 3 (Fin M)} (hstep : ∀ (t : ℕ) (ht : t + 1 < M),
      ∃ e ∈ G.edges, (⟨t, by omega⟩ : Fin M) ∈ e ∧ ⟨t + 1, ht⟩ ∈ e) :
    G.toHypergraph.IsConnected := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [G.toHypergraph.isConnected_iff_forall_cut G.toHypergraph_vertexSet]
  intro I ⟨v₀, hv₀⟩ hIuniv
  have hex : ∃ (t : ℕ) (ht : t + 1 < M),
      (⟨t, by omega⟩ ∈ I ∧ ⟨t + 1, ht⟩ ∉ I) ∨ (⟨t, by omega⟩ ∉ I ∧ ⟨t + 1, ht⟩ ∈ I) := by
    by_contra hnone; push Not at hnone
    have hall : ∀ (t : ℕ) (ht : t < M), (⟨t, ht⟩ : Fin M) ∈ I ↔ ⟨0, hM⟩ ∈ I :=
      Nat.rec (fun _ ↦ Iff.rfl) fun m ih ht ↦ (by have := hnone m ht; tauto :
        (⟨m + 1, ht⟩ : Fin M) ∈ I ↔ ⟨m, by omega⟩ ∈ I).trans (ih (by omega))
    exact hIuniv (Set.eq_univ_of_forall fun v ↦ (hall v.1 v.2).mpr ((hall v₀.1 v₀.2).mp hv₀))
  obtain ⟨t, ht, hcut⟩ := hex; obtain ⟨e, he, ht_in, ht1_in⟩ := hstep t ht
  refine ⟨(e : Set (Fin M)), TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he, ?_⟩
  rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨⟨t, by omega⟩, ht_in, h1⟩, ⟨⟨t + 1, ht⟩, ht1_in, h2⟩⟩
  · exact ⟨⟨⟨t + 1, ht⟩, ht1_in, h2⟩, ⟨⟨t, by omega⟩, ht_in, h1⟩⟩

/-- For every `n ≥ 3`, the loose `3`-cycle `looseCycle3 n hn` is connected. -/
theorem isConnected_looseCycle3 (n : ℕ) (hn : 3 ≤ n) :
    (looseCycle3 n hn).toHypergraph.IsConnected :=
  isConnected_of_consecutive_edges (by omega) fun t ht ↦ by
    refine ⟨looseCycle3Edge n hn ⟨t / 2, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      by simp only [looseCycle3Edge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
      ?_⟩; simp only [looseCycle3Edge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    by_cases hpar : t % 2 = 0
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by rw [show 2 * (t / 2) + 2 = t + 1 by omega, Nat.mod_eq_of_lt ht]))

/-- For every `n ≥ 3`, the loose `3`-path `loosePath3 n hn` is connected. -/
theorem isConnected_loosePath3 (n : ℕ) (hn : 3 ≤ n) : (loosePath3 n hn).toHypergraph.IsConnected :=
  isConnected_of_consecutive_edges (by omega) fun t _ ↦
    ⟨loosePath3Edge n hn ⟨t / 2, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      by simp only [loosePath3Edge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
      by simp only [loosePath3Edge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega⟩

/-- Deleting `⟨2 * n - 1, _⟩` from `looseCycle3 n hn` is isomorphic to `loosePath3 n hn`. -/
theorem loosePath3_isIso_deleteVertex_looseCycle3 (n : ℕ) (hn : 3 ≤ n) :
    (loosePath3 n hn).IsIso (deleteVertex (looseCycle3 n hn) ⟨2 * n - 1, by omega⟩) := by
  let vLast : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  let φ : Fin (2 * n - 1) ≃ ↥(Finset.univ \ ({vLast} : Finset (Fin (2 * n)))) :=
    ⟨fun u ↦ ⟨⟨u.1, by omega⟩, by simp [vLast, Fin.ext_iff]; omega⟩, fun w ↦ ⟨w.1.1, by
        have hw := (Finset.mem_sdiff.mp w.2).2
        have : w.1.1 ≠ 2 * n - 1 := fun h ↦ hw (Finset.mem_singleton.mpr (Fin.ext h)); omega⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  let emb : Fin (2 * n - 1) ↪ Fin (2 * n) := φ.toEmbedding.trans (Function.Embedding.subtype _)
  have hmap : ∀ i : Fin (n - 1),
      (loosePath3Edge n hn i).map emb = looseCycle3Edge n hn ⟨i.1, by omega⟩ := fun i ↦ by
    simp [loosePath3Edge, looseCycle3Edge, emb, φ,
      Nat.mod_eq_of_lt (by have := i.2; omega : 2 * i.1 + 2 < 2 * n)]
  refine TauCeti.UniformHypergraph.isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩
  rw [deleteVertex_def, deleteVertices_def, mem_induceSubtype_edges_iff, Finset.map_map]
  change e ∈ Finset.univ.image (loosePath3Edge n hn) ↔
    e.map emb ∈ Finset.univ.image (looseCycle3Edge n hn)
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi ▸ (hmap i).symm⟩, fun ⟨j, hjEq⟩ ↦ ?_⟩
  have hj_lt : j.1 < n - 1 := by
    by_contra hge; have hv_in : vLast ∈ looseCycle3Edge n hn j := by
      simp only [looseCycle3Edge, Finset.mem_insert, Finset.mem_singleton, vLast, Fin.ext_iff]
      exact Or.inr (Or.inl (by have := j.2; omega))
    obtain ⟨u, _, huEq⟩ := Finset.mem_map.mp (hjEq ▸ hv_in)
    have : u.1 = 2 * n - 1 := Fin.mk.inj huEq; omega
  exact ⟨⟨j.1, hj_lt⟩, Finset.map_injective emb ((hmap ⟨j.1, hj_lt⟩).trans hjEq)⟩

/-- Unit positive eigenvector on `Fin (2 * n)` for `looseCycle3 n hn`, taking `(2 / (3 * n))^(1/3)`
on even vertices and `(1 / (3 * n))^(1/3)` on odd vertices. -/
noncomputable def looseCycle3Eigenvector (n : ℕ) : Fin (2 * n) → ℝ := fun v ↦
  if v.1 % 2 = 0 then (2 / (3 * (n : ℝ))) ^ ((1 : ℝ) / 3) else (1 / (3 * (n : ℝ))) ^ ((1 : ℝ) / 3)

/-- Coordinate formula for `looseCycle3Eigenvector n v`. -/
@[simp, grind =] theorem looseCycle3Eigenvector_apply (n : ℕ) (v : Fin (2 * n)) :
    looseCycle3Eigenvector n v = if v.1 % 2 = 0 then (2 / (3 * (n : ℝ))) ^ ((1 : ℝ) / 3)
      else (1 / (3 * (n : ℝ))) ^ ((1 : ℝ) / 3) := by rfl

/-- For `1 ≤ n`, `looseCycle3Eigenvector n` belongs to `Hypermatrix.posOrthant (Fin (2 * n))`. -/
theorem looseCycle3Eigenvector_mem_posOrthant {n : ℕ} (hn : 1 ≤ n) :
    looseCycle3Eigenvector n ∈ Hypermatrix.posOrthant (Fin (2 * n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro v; rw [looseCycle3Eigenvector_apply]
  split_ifs <;> exact Real.rpow_pos_of_pos (by positivity) _

/-- For `1 ≤ n`, `looseCycle3Eigenvector n` lies on `unitSphereNonneg 3 (Fin (2 * n))`. -/
theorem looseCycle3Eigenvector_mem_unitSphereNonneg {n : ℕ} (hn : 1 ≤ n) :
    looseCycle3Eigenvector n ∈ Hypermatrix.unitSphereNonneg 3 (Fin (2 * n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun v ↦ (looseCycle3Eigenvector_mem_posOrthant hn v).le, ?_⟩
  let eqv : Fin n × Fin 2 ≃ Fin (2 * n) :=
    ⟨fun p ↦ ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩,
      fun v ↦ (⟨v.1 / 2, by omega⟩, ⟨v.1 % 2, by omega⟩),
      fun ⟨_, b⟩ ↦ by have := b.2; ext <;> dsimp <;> omega, fun _ ↦ by ext; dsimp; omega⟩
  rw [← Equiv.sum_comp eqv (fun v ↦ looseCycle3Eigenvector n v ^ 3), Fintype.sum_prod_type]
  have hpair : ∀ i : Fin n, (∑ b : Fin 2, looseCycle3Eigenvector n (eqv (i, b)) ^ 3) = (n : ℝ)⁻¹ :=
    fun i ↦ by
      rw [Fin.sum_univ_two, looseCycle3Eigenvector_apply, ite_eq_left (by dsimp [eqv]; omega),
        looseCycle3Eigenvector_apply, ite_eq_right (by dsimp [eqv]; omega),
        rpow_one_third_pow_three (by positivity), rpow_one_third_pow_three (by positivity)]
      field_simp [hn_pos.ne']; ring
  simp_rw [hpair]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hn_pos.ne']

/-- `looseCycle3Eigenvector n` is an eigenvector of `looseCycle3 n hn` for `2 ^ (2 / 3)`. -/
theorem isEigenvector_looseCycle3Eigenvector (n : ℕ) (hn : 3 ≤ n) :
    (adjTensor (looseCycle3 n hn)).IsEigenvector ((2 : ℝ) ^ ((2 : ℝ) / 3))
      (looseCycle3Eigenvector n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_sph := looseCycle3Eigenvector_mem_unitSphereNonneg (by omega : 1 ≤ n)
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3); set a : ℝ := (2 / (3 * (n : ℝ))) ^ ((1 : ℝ) / 3)
  set b : ℝ := (1 / (3 * (n : ℝ))) ^ ((1 : ℝ) / 3)
  have hab : a = r * b := by
    dsimp [a, b, r]; rw [show (2 : ℝ) / (3 * (n : ℝ)) = 2 * (1 / (3 * (n : ℝ))) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  have hr2 : r ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr3 : r ^ 3 = 2 := rpow_one_third_pow_three (by norm_num)
  let u₀ : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * i.1, by omega⟩
  let u₁ : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  let u₂ : Fin n → Fin (2 * n) := fun i ↦ ⟨(2 * i.1 + 2) % (2 * n), Nat.mod_lt _ (by omega)⟩
  refine ⟨Hypermatrix.ne_zero_of_mem_unitSphereNonneg (by decide) hx_sph, funext fun v ↦ ?_⟩
  rw [contract_even_odd_triple (u₀ := u₀) (u₁ := u₁) (u₂ := u₂) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun i ↦ (looseCycle3Edge_distinct n hn i).2) (fun i ↦ (looseCycle3Edge_distinct n hn i).1),
    Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, ← hr2, show 3 - 1 = 2 from rfl]
  have hx0 : ∀ i : Fin n, looseCycle3Eigenvector n (u₀ i) = a := fun i ↦ by
    rw [looseCycle3Eigenvector_apply, ite_eq_left (by dsimp [u₀]; omega)]
  have hx1 : ∀ i : Fin n, looseCycle3Eigenvector n (u₁ i) = b := fun i ↦ by
    rw [looseCycle3Eigenvector_apply, ite_eq_right (by dsimp [u₁]; omega)]
  have hx2 : ∀ i : Fin n, looseCycle3Eigenvector n (u₂ i) = a := fun i ↦ by
    rw [looseCycle3Eigenvector_apply, ite_eq_left (looseCycle3Edge_distinct n hn i).2]
  simp_rw [hx0, hx1, hx2, dite_eq_left (by omega : v.1 / 2 < n)]
  by_cases hpar : v.1 % 2 = 0
  · rw [ite_eq_left hpar]; let t : ℕ := if v.1 / 2 = 0 then n - 1 else v.1 / 2 - 1
    have hs3 : (∑ i : Fin n, if v = u₂ i then a * b else 0) = a * b := by
      rw [sum_ite_val_eq u₂ _ v (t := t) (fun i ↦ ?_),
        dite_eq_left (by dsimp [t]; split_ifs <;> omega)]
      have hi := i.2; rw [Fin.ext_iff]; dsimp [u₂, t]; split_ifs <;>
        (by_cases hlt : i.1 + 1 < n
         · rw [Nat.mod_eq_of_lt (by omega)]; omega
         · rw [show 2 * i.1 + 2 = 2 * n by omega, Nat.mod_self]; omega)
    rw [hs3, looseCycle3Eigenvector_apply, ite_eq_left hpar]
    change b * a + a * b = r ^ 2 * a ^ 2; rw [hab]; linear_combination -r * b ^ 2 * hr3
  · rw [ite_eq_right hpar, looseCycle3Eigenvector_apply, ite_eq_right hpar]
    change a * a = r ^ 2 * b ^ 2; rw [hab]; ring

/-- For every `n ≥ 3`, `hypergraphSpectralRadius (looseCycle3 n hn) = 2 ^ (2 / 3)`. -/
theorem hypergraphSpectralRadius_looseCycle3 (n : ℕ) (hn : 3 ≤ n) :
    hypergraphSpectralRadius (looseCycle3 n hn) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩; rw [hypergraphSpectralRadius_eq_adjTensor]
  exact (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant (by decide : 2 ≤ 3)
    (isSymmetric_adjTensor (looseCycle3 n hn)) (isNonneg_adjTensor (looseCycle3 n hn))
    (looseCycle3Eigenvector_mem_posOrthant (by omega))
    (isEigenvector_looseCycle3Eigenvector n hn)).symm

private lemma cos_pi_div_succ_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hn1, Real.pi_pos],
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)⟩

/-- For `n ≥ 3`, `ρ(loosePath3 n hn) = 2 ^ (2 / 3) * (Real.cos (Real.pi / (n + 1))) ^ (2 / 3)`. -/
theorem hypergraphSpectralRadius_loosePath3 (n : ℕ) (hn : 3 ≤ n) :
    hypergraphSpectralRadius (loosePath3 n hn) =
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.cos (Real.pi / ((n : ℝ) + 1))) ^ ((2 : ℝ) / 3) := by
  have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  set θ : ℝ := Real.pi / ((n : ℝ) + 1); have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcos_pos : 0 < Real.cos θ := cos_pi_div_succ_pos hn
  set r : ℝ := (2 * Real.cos θ) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr3 : r ^ 3 = 2 * Real.cos θ := rpow_one_third_pow_three (by positivity)
  let S : ℕ → ℝ := fun m ↦ Real.sin ((m : ℝ) * θ); let z : ℕ → ℝ := fun m ↦ (S m) ^ ((1 : ℝ) / 3)
  have hz0 : z 0 = 0 := by simp [z, S]
  have hSn1 : S (n + 1) = 0 := by
    dsimp [S, θ]; push_cast; rw [mul_div_cancel₀ _ hn1_pos.ne', Real.sin_pi]
  have hzn1 : z (n + 1) = 0 := by simp [z, hSn1]
  have hS_pos : ∀ m : ℕ, 1 ≤ m → m ≤ n → 0 < S m := fun m hm1 hmn ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (Nat.cast_pos.mpr hm1) (div_pos Real.pi_pos hn1_pos))
      (by have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          rw [mul_div_assoc']; exact (div_lt_iff₀ hn1_pos).mpr (by nlinarith [Real.pi_pos]))
  have hS_nn : ∀ m ≤ n + 1, 0 ≤ S m := fun m hm ↦ by
    rcases eq_or_ne m 0 with rfl | hm0; · simp [S]
    rcases eq_or_ne m (n + 1) with rfl | hmn1; · simp [hSn1]
    exact (hS_pos m (by omega) (by omega)).le
  have hz_pos : ∀ m : ℕ, 1 ≤ m → m ≤ n → 0 < z m :=
    fun m hm1 hmn ↦ Real.rpow_pos_of_pos (hS_pos m hm1 hmn) _
  have hz_rec : ∀ j < n, (z j) ^ 3 + (z (j + 2)) ^ 3 = r ^ 3 * (z (j + 1)) ^ 3 := fun j hj ↦ by
    rw [rpow_one_third_pow_three (hS_nn j (by omega)),
      rpow_one_third_pow_three (hS_nn (j + 2) (by omega)),
      rpow_one_third_pow_three (hS_nn (j + 1) (by omega)), hr3]; dsimp [S]
    rw [show (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
      show ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
      Real.sin_sub, Real.sin_add]; ring
  let y : Fin (2 * n - 1) → ℝ := fun v ↦
    if v.1 % 2 = 0 then (z (v.1 / 2 + 1)) ^ 2 else r⁻¹ * z (v.1 / 2 + 1) * z (v.1 / 2 + 2)
  have hy_pos : y ∈ Hypermatrix.posOrthant (Fin (2 * n - 1)) := fun v ↦ by
    dsimp only [y]; split_ifs; · exact pow_pos (hz_pos _ (by omega) (by omega)) 2
    exact mul_pos (mul_pos (inv_pos.mpr hr_pos) (hz_pos _ (by omega) (by omega)))
      (hz_pos _ (by omega) (by omega))
  let u₀ : Fin (n - 1) → Fin (2 * n - 1) := fun i ↦ ⟨2 * i.1, by omega⟩
  let u₁ : Fin (n - 1) → Fin (2 * n - 1) := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  let u₂ : Fin (n - 1) → Fin (2 * n - 1) := fun i ↦ ⟨2 * i.1 + 2, by omega⟩
  have hy_eig : (adjTensor (loosePath3 n hn)).IsEigenvector (r ^ 2) y := by
    refine ⟨fun h0 ↦ (hy_pos ⟨0, by omega⟩).ne' (congrFun h0 _), funext fun v ↦ ?_⟩
    rw [contract_even_odd_triple (u₀ := u₀) (u₁ := u₁) (u₂ := u₂) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun i ↦ by dsimp [u₂]; omega) (fun _ h ↦ by have := Fin.mk.inj h; omega),
      Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, show 3 - 1 = 2 from rfl]
    by_cases hpar : v.1 % 2 = 0
    · rw [ite_eq_left hpar]; let j : ℕ := v.1 / 2
      have hs1 : (if h : j < n - 1 then y (u₁ ⟨j, h⟩) * y (u₂ ⟨j, h⟩) else 0) =
          r⁻¹ * z (j + 1) * (z (j + 2)) ^ 3 := by
        split_ifs with hj_lt
        · dsimp only [y, u₁, u₂]; rw [ite_eq_right (by omega), ite_eq_left (by omega),
            show (2 * j + 1) / 2 = j by omega, show (2 * j + 2) / 2 = j + 1 by omega]; ring
        · rw [show j + 2 = n + 1 by omega, hzn1]; ring
      have hs3 : (∑ i : Fin (n - 1), if v = u₂ i then y (u₀ i) * y (u₁ i) else 0) =
          r⁻¹ * z (j + 1) * (z j) ^ 3 := by
        by_cases hj_pos : 0 < j
        · rw [sum_ite_val_eq u₂ _ v (t := j - 1)
              (fun i ↦ by rw [Fin.ext_iff]; dsimp [u₂, j]; omega),
            dite_eq_left (by omega : j - 1 < n - 1)]; dsimp only [y, u₀, u₁]
          rw [ite_eq_left (by omega), ite_eq_right (by omega),
            show 2 * (j - 1) / 2 = j - 1 by omega, show (2 * (j - 1) + 1) / 2 = j - 1 by omega,
            show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]; ring
        · rw [Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hv ↦ by have := Fin.mk.inj hv; omega,
            show j = 0 by omega, hz0]; ring
      have hyv : y v = (z (j + 1)) ^ 2 := by dsimp [y, j]; rw [ite_eq_left hpar]
      rw [hs1, hs3, hyv]; have hrec := hz_rec j (by omega)
      field_simp [hr_pos.ne']; linear_combination z (j + 1) * hrec
    · rw [ite_eq_right hpar, dite_eq_left (by omega : v.1 / 2 < n - 1)]; dsimp only [y, u₀, u₂]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right hpar,
        show 2 * (v.1 / 2) / 2 = v.1 / 2 by omega, show (2 * (v.1 / 2) + 2) / 2 = v.1 / 2 + 1 by
          omega]; field_simp [hr_pos.ne']
  rw [hypergraphSpectralRadius_eq_adjTensor,
    ← Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant (by decide : 2 ≤ 3)
      (isSymmetric_adjTensor (loosePath3 n hn)) (isNonneg_adjTensor (loosePath3 n hn))
      hy_pos hy_eig]; dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 : ℝ) / 3 * (2 : ℕ) = 2 / 3 by norm_num, Real.mul_rpow (by norm_num) hcos_pos.le]

/-- Single-vertex deletion lower bound on `looseCycle3 n hn` at `⟨2 * n - 1, _⟩`. -/
theorem looseCycle3_deleteVertex_lower_bound_eq (n : ℕ) (hn : 3 ≤ n) :
    (1 - (3 : ℝ) * looseCycle3Eigenvector n ⟨2 * n - 1, by omega⟩ ^ 3) /
        (1 - looseCycle3Eigenvector n ⟨2 * n - 1, by omega⟩ ^ 3) *
        hypergraphSpectralRadius (looseCycle3 n hn) =
      ((3 * (n : ℝ) - 3) / (3 * (n : ℝ) - 1)) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcube : looseCycle3Eigenvector n ⟨2 * n - 1, by omega⟩ ^ 3 = 1 / (3 * (n : ℝ)) := by
    rw [looseCycle3Eigenvector_apply, ite_eq_right (by omega : (2 * n - 1) % 2 ≠ 0),
      rpow_one_third_pow_three (by positivity)]
  rw [hcube, hypergraphSpectralRadius_looseCycle3 n hn]
  have h3n_ne : (3 : ℝ) * (n : ℝ) ≠ 0 := by linarith
  have hden_ne : (3 : ℝ) * (n : ℝ) - 1 ≠ 0 := by linarith
  have hden2_ne : 1 - 1 / ((3 : ℝ) * (n : ℝ)) ≠ 0 := fun h ↦ by field_simp [h3n_ne] at h; linarith
  congr 1; field_simp [h3n_ne, hden_ne, hden2_ne]

/-- `ρ(loosePath3 n hn)` is bounded below by `((3 * n - 3) / (3 * n - 1)) * 2 ^ (2 / 3)`. -/
theorem loosePath3_spectralRadius_ge_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    ((3 * (n : ℝ) - 3) / (3 * (n : ℝ) - 1)) * (2 : ℝ) ^ ((2 : ℝ) / 3) ≤
      hypergraphSpectralRadius (loosePath3 n hn) := by
  let vLast : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hx_sph := looseCycle3Eigenvector_mem_unitSphereNonneg (by omega : 1 ≤ n)
  have hx_eig : (adjTensor (looseCycle3 n hn)).IsEigenvector
      (hypergraphSpectralRadius (looseCycle3 n hn)) (looseCycle3Eigenvector n) :=
    hypergraphSpectralRadius_looseCycle3 n hn ▸ isEigenvector_looseCycle3Eigenvector n hn
  have hv_ne := singleton_ne_univ_of_two_le_card (by rw [Fintype.card_fin]; omega) vLast
  have hlt := (sum_pow_lt_one_of_isConnected (by decide) (isConnected_looseCycle3 n hn)
    hx_sph hx_eig hv_ne).2; rw [Finset.sum_singleton] at hlt
  have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  have := (univ_sdiff_nonempty_of_ne_univ hv_ne).to_subtype
  rw [← looseCycle3_deleteVertex_lower_bound_eq n hn, hypergraphSpectralRadius_eq_of_isIso
    (by decide : 2 ≤ 3) (loosePath3_isIso_deleteVertex_looseCycle3 n hn)]
  exact hypergraphSpectralRadius_deleteVertex_div_le (by decide : 2 ≤ 3) (looseCycle3 n hn)
    hx_sph hx_eig hlt.ne

private lemma tendsto_const_div_linear (c a : ℝ) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (a * (n : ℝ) + b)) atTop (𝓝 0) := by
  have hlin := tendsto_atTop_add_const_right atTop b
    (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)
  have h := (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp hlin)
  rw [mul_zero] at h; exact h.congr fun n ↦ (div_eq_mul_inv c (a * (n : ℝ) + b)).symm

/-- The ratio between `ρ(P_{2n-1}^3)` and its vertex-deletion lower bound tends to `1`. -/
theorem tendsto_loosePath3_spectralRadius_div_lower_bound : Tendsto (fun n : ℕ ↦
    ((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.cos (Real.pi / ((n : ℝ) + 1))) ^ ((2 : ℝ) / 3)) /
      (((3 * (n : ℝ) - 3) / (3 * (n : ℝ) - 1)) * (2 : ℝ) ^ ((2 : ℝ) / 3))) atTop (𝓝 1) := by
  have ha : Tendsto (fun n : ℕ ↦ Real.pi / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_div_linear Real.pi 1 zero_lt_one 1).congr fun _ ↦ by ring
  have hcos : Tendsto (fun n : ℕ ↦ Real.cos (Real.pi / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp ha; rwa [Real.cos_zero] at h
  have hexp : Tendsto (fun n : ℕ ↦
      Real.exp (Real.log (Real.cos (Real.pi / ((n : ℝ) + 1))) * ((2 : ℝ) / 3))) atTop (𝓝 1) := by
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hcos; rw [Real.log_one] at hl
    have hm := hl.mul (tendsto_const_nhds (x := (2 : ℝ) / 3)); rw [zero_mul] at hm
    have h := (Real.continuous_exp.tendsto 0).comp hm; rwa [Real.exp_zero] at h
  have hcos_pow : Tendsto (fun n : ℕ ↦ (Real.cos (Real.pi / ((n : ℝ) + 1))) ^ ((2 : ℝ) / 3))
      atTop (𝓝 1) := hexp.congr' (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn; exact
    (Real.rpow_def_of_pos (cos_pi_div_succ_pos hn) _).symm)
  have hd : Tendsto (fun n : ℕ ↦ 2 / (3 * (n : ℝ) - 1)) atTop (𝓝 0) :=
    (tendsto_const_div_linear 2 3 (by norm_num) (-1)).congr fun _ ↦ by ring
  have hfrac : Tendsto (fun n : ℕ ↦ (3 * (n : ℝ) - 3) / (3 * (n : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hd; rw [sub_zero] at h1
    refine h1.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : (3 : ℝ) * (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hden]; ring
  have hdiv := hcos_pow.div hfrac one_ne_zero; rw [div_one] at hdiv
  have h2_ne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  exact hdiv.congr fun n ↦ by
    dsimp only [Pi.div_apply]; rw [mul_comm ((2 : ℝ) ^ ((2 : ℝ) / 3)), mul_div_mul_right _ _ h2_ne]

end Papers.arxiv_2306_14244
