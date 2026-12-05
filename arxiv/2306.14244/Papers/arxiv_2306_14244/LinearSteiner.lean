module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14244.InclusionExclusion

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vertex-Deleted Spectral Radius of Linear Uniform Hypergraphs and Steiner Systems

Formalizes Section 4 (Theorems 4.5 and 4.6, the Liu–Kang–Yuan Perron-vector entry bound, and the
Qi–Lin minimum-degree spectral bound) of Hongying Lin, Lu Zheng, and Bo Zhou, *Largest and Least
H-Eigenvalues of Symmetric Tensors and Hypergraphs* (`arXiv:2306.14244v1`), with Fano witness.

## Main declarations
- `eval_adjTensor_deleteVertex_restrictVec`,
  `hypergraphSpectralRadius_deleteVertex_ge_of_isEigenvector`,
  `hypergraphSpectralRadius_deleteVertex_eq_of_isEigenvector_iff`
- `minDegree_le_hypergraphSpectralRadius`, `hypergraphSpectralRadius_eq_minDegree_iff_isRegular`,
  `one_le_degree_of_isConnected`, `hypergraphSpectralRadius_pos_of_isConnected`
- `linear_eigenvector_coord_le`, `linear_eigenvector_coord_eq_imp`,
  `hypergraphSpectralRadius_deleteVertex_ge_sub_rpow`,
  `hypergraphSpectralRadius_deleteVertex_eq_sub_rpow_iff`
- `IsSteinerSystem.degree_mul_pred_eq`, `IsSteinerSystem.isRegularOfDegree`,
  `IsSteinerSystem.card_edges_mul_eq`, `IsSteinerSystem.isLinear`, `IsSteinerSystem.isConnected`,
  `isSteinerSystem_of_isLinear_of_degree_mul_pred_eq`, `maxVertexDeletedSpectralRadius_bounds`,
  `maxVertexDeletedSpectralRadius_eq_sub_rpow_iff`, `maxVertexDeletedSpectralRadius_eq_sub_one_iff`,
  `isSteinerSystem_fanoLinearHypergraph`, `isConnected_fanoLinearHypergraph`,
  `hypergraphSpectralRadius_fanoLinearHypergraph`,
  `maxVertexDeletedSpectralRadius_fanoLinearHypergraph`

## Source correspondence & errata
- `main.tex` lines 989–1136 (`\label{ggv}`, `\eqref{bo}`).
  Errata: None.
-/

public section

namespace Papers.arxiv_2306_14244

open TauCeti (UniformHypergraph)
open scoped Finset Hypergraph

section LinearBounds

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: Single-vertex Rayleigh reduction (`main.tex` lines 1001–1006) -/

private lemma nonempty_compl_singleton {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card V = n) (v : V) :
    Nonempty ↥(Finset.univ \ ({v} : Finset V)) := by
  refine (Finset.card_pos.mp ?_).to_subtype
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
    Finset.card_singleton]; omega

private lemma sum_pow_compl_singleton {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (v : V) : ∑ u ∈ Finset.univ \ ({v} : Finset V), x u ^ k = 1 - x v ^ k := by
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ ({v} : Finset V))]; simp [hx_sph.2]

omit [DecidableEq V] in
private lemma one_sub_coord_pow_pos (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V) {x : V → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V) (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (v : V) : 0 < 1 - x v ^ k := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v; rw [← sum_pow_compl_singleton hx_sph v]
  exact Finset.sum_pos' (fun u _ ↦ pow_nonneg (hx_pos u).le k)
    ⟨w, by simp [hw], pow_pos (hx_pos w) k⟩

/-- Evaluating `adjTensor (deleteVertex G v)` on `restrictVec (Finset.univ \ {v}) x` for a unit
H-eigenvector `x` of `hypergraphSpectralRadius G` yields `(1 - k * x v ^ k) * ρ(G)`. -/
theorem eval_adjTensor_deleteVertex_restrictVec (hk : 2 ≤ k) {G : UniformHypergraph k V} {x : V → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    (adjTensor (deleteVertex G v)).eval (restrictVec (Finset.univ \ {v}) x) =
      (1 - (k : ℝ) * x v ^ k) * hypergraphSpectralRadius G := by
  rw [deleteVertex_def, adjTensor_deleteVertices, ← eval_zeroOutside_eq_eval_principalSubtensor,
    eval_zeroOutside_eq_of_isEigenvector hk (isSymmetric_adjTensor G) hx_eig hx_sph.2]
  have hsdiff : (Finset.univ : Finset V) \ (Finset.univ \ {v}) = {v} := by ext u; simp
  have hrem : -interlacingRemainder (adjTensor G) (Finset.univ \ {v}) x = 0 := by
    rw [neg_interlacingRemainder_adjTensor hk G {v} x]
    suffices (∑ l ∈ Finset.Icc 2 k, ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ {v}) = l),
        ((l : ℝ) - 1) * edgeMonomial x e) = 0 by rw [this, mul_zero]
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun e he ↦ ?_
    have hle1 : #(e ∩ {v}) ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hl2 := (Finset.mem_Icc.mp hl).1; have hcard := (Finset.mem_filter.mp he).2; omega
  rw [hsdiff, Finset.sum_singleton]; linarith

private lemma scaled_restrictVec_mem_and_eval (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V)
    {G : UniformHypergraph k V} {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    ∃ c : ℝ, 0 < c ∧ c • restrictVec (Finset.univ \ {v}) x ∈
        Hypermatrix.unitSphereNonneg k ↥(Finset.univ \ ({v} : Finset V)) ∧
      (adjTensor (deleteVertex G v)).eval (c • restrictVec (Finset.univ \ {v}) x) =
        (1 - (k : ℝ) * x v ^ k) / (1 - x v ^ k) * hypergraphSpectralRadius G := by
  set S : ℝ := 1 - x v ^ k; have hS_pos : 0 < S := one_sub_coord_pow_pos hk hkv hx_sph hx_pos v
  set c : ℝ := S ^ (-(1 : ℝ) / (k : ℝ)); have hc_pos : 0 < c := Real.rpow_pos_of_pos hS_pos _
  have hc_pow : c ^ k = S⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
      div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one]
  have hy_sum : ∑ i : ↥(Finset.univ \ ({v} : Finset V)),
      restrictVec (Finset.univ \ {v}) x i ^ k = S := by
    simp_rw [restrictVec_apply]
    rw [Finset.sum_coe_sort (Finset.univ \ ({v} : Finset V)) (fun u ↦ x u ^ k)]
    exact sum_pow_compl_singleton hx_sph v
  refine ⟨c, hc_pos, ⟨fun i ↦ mul_nonneg hc_pos.le (by rw [restrictVec_apply]; exact (hx_pos _).le),
    ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hy_sum, hc_pow]
    exact inv_mul_cancel₀ hS_pos.ne'
  · rw [Hypermatrix.eval_smul_right, eval_adjTensor_deleteVertex_restrictVec hk hx_sph hx_eig v,
      hc_pow]; dsimp [S]; ring

/-- Single-vertex Rayleigh lower bound for `hypergraphSpectralRadius (deleteVertex G v)`. -/
theorem hypergraphSpectralRadius_deleteVertex_ge_of_isEigenvector (hk : 2 ≤ k)
    (hkv : k ≤ Fintype.card V) {G : UniformHypergraph k V} {x : V → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V) (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    (1 - (k : ℝ) * x v ^ k) / (1 - x v ^ k) * hypergraphSpectralRadius G ≤
      hypergraphSpectralRadius (deleteVertex G v) := by
  have : Nonempty ↥(Finset.univ \ ({v} : Finset V)) := nonempty_compl_singleton (by omega) rfl v
  obtain ⟨c, _, hcy_sph, heval_cy⟩ := scaled_restrictVec_mem_and_eval hk hkv hx_sph hx_pos hx_eig v
  rw [← heval_cy, hypergraphSpectralRadius_eq_adjTensor]
  exact Hypermatrix.eval_le_spectralRadius hk (isSymmetric_adjTensor (deleteVertex G v))
    (isNonneg_adjTensor (deleteVertex G v)) hcy_sph

/-- Equality in `hypergraphSpectralRadius_deleteVertex_ge_of_isEigenvector` holds iff
`restrictVec (Finset.univ \ {v}) x` is an H-eigenvector of `deleteVertex G v` for `ρ(G - v)`. -/
theorem hypergraphSpectralRadius_deleteVertex_eq_of_isEigenvector_iff (hk : 2 ≤ k)
    (hkv : k ≤ Fintype.card V) {G : UniformHypergraph k V} {x : V → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V) (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    hypergraphSpectralRadius (deleteVertex G v) =
        (1 - (k : ℝ) * x v ^ k) / (1 - x v ^ k) * hypergraphSpectralRadius G ↔
      (adjTensor (deleteVertex G v)).IsEigenvector (hypergraphSpectralRadius (deleteVertex G v))
        (restrictVec (Finset.univ \ {v}) x) := by
  have : Nonempty ↥(Finset.univ \ ({v} : Finset V)) := nonempty_compl_singleton (by omega) rfl v
  obtain ⟨c, hc_pos, hcy_sph, heval_cy⟩ :=
    scaled_restrictVec_mem_and_eval hk hkv hx_sph hx_pos hx_eig v
  rw [← heval_cy, eq_comm, hypergraphSpectralRadius_eq_adjTensor,
    Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk
      (isSymmetric_adjTensor (deleteVertex G v)) (isNonneg_adjTensor (deleteVertex G v)) hcy_sph]
  refine ⟨fun hcy ↦ ?_, fun hy ↦ hy.smul (by omega) hc_pos.ne'⟩
  simpa [inv_smul_smul₀ hc_pos.ne'] using hcy.smul (by omega) (inv_ne_zero hc_pos.ne')

/-! ### Section 2: Minimum-degree spectral bound and connectivity (`main.tex` lines 1094, 1113) -/

omit [Fintype V] in
private lemma toHypergraph_degree_eq_degree (G : UniformHypergraph k V) (v : V) :
    G.toHypergraph.degree v = G.degree v := by
  rw [G.toHypergraph_degree_eq_card_filter, G.degree_def, G.incEdges_def]

private lemma avg_degree_le_hypergraphSpectralRadius [Nonempty V] (hk : 2 ≤ k)
    (G : UniformHypergraph k V) :
    (1 / (Fintype.card V : ℝ)) * (∑ i : V, (G.degree i : ℝ)) ≤ hypergraphSpectralRadius G := by
  have h := Hypermatrix.eval_le_spectralRadius hk (isSymmetric_adjTensor G) (isNonneg_adjTensor G)
    (Hypermatrix.uniformVec_mem_unitSphereNonneg (V := V) (by omega : 1 ≤ k))
  rw [← hypergraphSpectralRadius_eq_adjTensor, adjTensor_def,
    G.toHypergraph.eval_adjTensor_uniformVec (by omega) G.isUniform_toHypergraph] at h
  simp_rw [toHypergraph_degree_eq_degree] at h; exact h

/-- For any `k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty `V`, `G.minDegree ≤ ρ(G)`. -/
theorem minDegree_le_hypergraphSpectralRadius [Nonempty V] (hk : 2 ≤ k)
    (G : UniformHypergraph k V) : (G.minDegree : ℝ) ≤ hypergraphSpectralRadius G := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_ge : (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ ∑ i : V, (G.degree i : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Nat.cast_le (α := ℝ).mpr (G.minDegree_le_degree i)
  exact ((one_div (Fintype.card V : ℝ)) ▸ (le_inv_mul_iff₀ hcard_pos).mpr hsum_ge).trans
    (avg_degree_le_hypergraphSpectralRadius hk G)

/-- `hypergraphSpectralRadius G = G.minDegree` (`2 ≤ k`, `[Nonempty V]`) iff `G` is regular. -/
theorem hypergraphSpectralRadius_eq_minDegree_iff_isRegular [Nonempty V] (hk : 2 ≤ k)
    (G : UniformHypergraph k V) :
    hypergraphSpectralRadius G = (G.minDegree : ℝ) ↔ G.toHypergraph.IsRegular := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have heval_le := hEq ▸ avg_degree_le_hypergraphSpectralRadius hk G
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_le : (∑ i : V, (G.degree i : ℝ)) ≤ (Fintype.card V : ℝ) * (G.minDegree : ℝ) := by
      rw [one_div, inv_mul_le_iff₀ hcard_pos] at heval_le; linarith
    have hnn : ∀ i ∈ (Finset.univ : Finset V), 0 ≤ (G.degree i : ℝ) - (G.minDegree : ℝ) :=
      fun i _ ↦ sub_nonneg.mpr (Nat.cast_le.mpr (G.minDegree_le_degree i))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp <| le_antisymm
      (by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith)
      (Finset.sum_nonneg hnn)
    refine ⟨G.minDegree, (G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
      G.toHypergraph_vertexSet G.minDegree).mpr fun i ↦ ?_⟩
    rw [toHypergraph_degree_eq_degree]
    exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (hall i (Finset.mem_univ i)))
  · rintro ⟨d, hd⟩
    have hspec := hd.spectralRadius_eq (by omega : 1 ≤ k) G.toHypergraph_vertexSet
      G.isUniform_toHypergraph
    have hdeg : ∀ i : V, G.degree i = d := fun i ↦ (toHypergraph_degree_eq_degree G i).symm.trans
      ((G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ G.toHypergraph_vertexSet d).mp
        hd i)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [hypergraphSpectralRadius_def, hspec, le_antisymm
      ((G.minDegree_le_degree v₀).trans_eq (hdeg v₀))
      (G.le_minDegree_of_forall_le_degree fun i ↦ (hdeg i).ge)]

/-- Every vertex of a connected `k`-uniform hypergraph `G` (`2 ≤ k ≤ Fintype.card V`) has degree at
least `1`. -/
theorem one_le_degree_of_isConnected (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V)
    {G : UniformHypergraph k V} (hConn : G.toHypergraph.IsConnected) (v : V) : 1 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨s, hsE, ⟨u, hus, huv⟩, _⟩ := (G.toHypergraph.isConnected_iff_forall_cut
    G.toHypergraph_vertexSet).mp hConn {v} ⟨v, rfl⟩
    (fun h ↦ hw (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ w)))
  rw [G.toHypergraph_edgeSet] at hsE; obtain ⟨e, he, rfl⟩ := hsE
  obtain rfl : u = v := Set.mem_singleton_iff.mp huv
  rw [G.degree_def]; exact Finset.card_pos.mpr ⟨e, G.mem_incEdges_iff.mpr ⟨he, hus⟩⟩

omit [DecidableEq V] in
/-- Every connected `k`-uniform hypergraph `G` (`2 ≤ k ≤ Fintype.card V`) has `0 < ρ(G)`. -/
theorem hypergraphSpectralRadius_pos_of_isConnected (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V)
    {G : UniformHypergraph k V} (hConn : G.toHypergraph.IsConnected) :
    0 < hypergraphSpectralRadius G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin1 : 1 ≤ G.minDegree :=
    G.le_minDegree_of_forall_le_degree (one_le_degree_of_isConnected hk hkv hConn)
  exact (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < G.minDegree)).trans_le
    (minDegree_le_hypergraphSpectralRadius hk G)

/-! ### Section 3: Liu–Kang–Yuan Perron-vector coordinate bound (`main.tex` lines 1007–1011) -/

omit [Fintype V] in
private lemma pairwiseDisjoint_incEdges_erase {G : UniformHypergraph k V}
    (hLin : G.IsLinear) (v : V) :
    (G.incEdges v : Set (Finset V)).PairwiseDisjoint (·.erase v) := by
  intro e₁ he₁ e₂ he₂ hne
  rcases G.mem_incEdges_iff.mp he₁ with ⟨he₁M, hv₁⟩
  rcases G.mem_incEdges_iff.mp he₂ with ⟨he₂M, hv₂⟩
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
  rcases Finset.mem_erase.mp hw₁ with ⟨hwv, hw₁M⟩
  exact hLin.eq_of_mem_of_ne hwv he₁M he₂M hw₁M hv₁ (Finset.mem_erase.mp hw₂).2 hv₂

private lemma linear_coord_ratio_bound_and_eq (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V)
    {G : UniformHypergraph k V} (hConn : G.toHypergraph.IsConnected) (hLin : G.IsLinear)
    {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    (hypergraphSpectralRadius G ^ k / (G.degree v : ℝ)) ^ (1 / ((k : ℝ) - 1)) * x v ^ k ≤
        (1 / ((k : ℝ) - 1)) * (1 - x v ^ k) ∧
      ((hypergraphSpectralRadius G ^ k / (G.degree v : ℝ)) ^ (1 / ((k : ℝ) - 1)) * x v ^ k =
          (1 / ((k : ℝ) - 1)) * (1 - x v ^ k) →
        (∀ w : V, w ≠ v → G.primalGraph.Adj v w) ∧
          ∀ w₁ w₂ : V, w₁ ≠ v → w₂ ≠ v → x w₁ = x w₂) := by
  set ρ : ℝ := hypergraphSpectralRadius G; set d : ℝ := (G.degree v : ℝ); set kR : ℝ := (k : ℝ)
  have hρ_pos : 0 < ρ := hypergraphSpectralRadius_pos_of_isConnected hk hkv hConn
  have hd_pos : 0 < d :=
    Nat.cast_pos.mpr (by have := one_le_degree_of_isConnected hk hkv hConn v; omega)
  have hk2 : (2 : ℝ) ≤ kR := by dsimp [kR]; exact_mod_cast hk
  have hk1_pos : 0 < kR - 1 := by linarith
  have hk_sub_cast : ((k - 1 : ℕ) : ℝ) = kR - 1 := by
    dsimp [kR]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  set p : ℝ := kR / (kR - 1); have hp_gt1 : 1 < p := (one_lt_div hk1_pos).mpr (by linarith)
  have hp_sub : 1 / (kR - 1) + 1 = p := by dsimp [p]; field_simp [hk1_pos.ne']; ring
  let a : Finset V → ℝ := fun e ↦ edgeMonomial x (e.erase v)
  have ha_nn : ∀ e ∈ G.incEdges v, 0 ≤ a e := fun e _ ↦ by
    dsimp [a]; rw [edgeMonomial_apply]; exact Finset.prod_nonneg fun w _ ↦ (hx_pos w).le
  have hcon_v : ∑ e ∈ G.incEdges v, a e = ρ * x v ^ (k - 1) := by
    have hc := congrFun hx_eig.2 v; rw [contract_adjTensor_eq (by omega) G x v] at hc
    simpa [a, ρ, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using hc
  have hf_strict : StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ p) := strictConvexOn_rpow hp_gt1
  have hwA_pos : ∀ e ∈ G.incEdges v, 0 < (1 / d) := fun _ _ ↦ by positivity
  have hwA_sum : ∑ e ∈ G.incEdges v, (1 / d) = 1 := by
    rw [Finset.sum_const, ← G.degree_def, nsmul_eq_mul]; exact mul_one_div_cancel hd_pos.ne'
  have hjensen_le := hf_strict.convexOn.map_sum_le (fun e he ↦ (hwA_pos e he).le) hwA_sum ha_nn
  have hjensen_eq := hf_strict.map_sum_eq_iff_of_pos hwA_pos hwA_sum ha_nn
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen_le hjensen_eq
  have hlhs_A : ((1 / d) * ∑ e ∈ G.incEdges v, a e) ^ p =
      (1 / d) * ((ρ ^ k / d) ^ (1 / (kR - 1)) * x v ^ k) := by
    rw [hcon_v, Real.mul_rpow (by positivity) (mul_nonneg hρ_pos.le (pow_nonneg (hx_pos v).le _)),
      Real.mul_rpow hρ_pos.le (pow_nonneg (hx_pos v).le _)]
    have hxv : (x v ^ (k - 1)) ^ p = x v ^ k := by
      rw [← Real.rpow_natCast _ (k - 1), hk_sub_cast, ← Real.rpow_mul (hx_pos v).le]
      dsimp [p]; rw [mul_div_cancel₀ kR hk1_pos.ne', Real.rpow_natCast]
    have hρp : ρ ^ p = (ρ ^ k) ^ (1 / (kR - 1)) := by
      rw [← Real.rpow_natCast ρ k, ← Real.rpow_mul hρ_pos.le]; dsimp [p]; congr 1; ring
    have hdp : (1 / d) ^ p = (1 / d) * (1 / d) ^ (1 / (kR - 1)) := by
      rw [← hp_sub, Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    have hdiv : (1 / d) ^ (1 / (kR - 1)) * (ρ ^ k) ^ (1 / (kR - 1)) =
        (ρ ^ k / d) ^ (1 / (kR - 1)) := by
      rw [← Real.mul_rpow (by positivity) (pow_nonneg hρ_pos.le k), one_div_mul_eq_div]
    rw [hxv, hρp, hdp, ← hdiv]; ring
  have hstepA_le : (ρ ^ k / d) ^ (1 / (kR - 1)) * x v ^ k ≤ ∑ e ∈ G.incEdges v, a e ^ p :=
    le_of_mul_le_mul_left (hlhs_A ▸ hjensen_le) (by positivity : (0 : ℝ) < 1 / d)
  have hstepB : ∀ e ∈ G.incEdges v, a e ^ p ≤ (1 / (kR - 1)) * ∑ w ∈ e.erase v, x w ^ k ∧
      (a e ^ p = (1 / (kR - 1)) * ∑ w ∈ e.erase v, x w ^ k →
        ∀ w₁ ∈ e.erase v, ∀ w₂ ∈ e.erase v, x w₁ = x w₂) := fun e he ↦ by
    rcases G.mem_incEdges_iff.mp he with ⟨heG, hve⟩
    let wt : V → ℝ := fun _ ↦ 1 / (kR - 1); let z : V → ℝ := fun w ↦ x w ^ k
    have hwt_pos : ∀ w ∈ e.erase v, 0 < wt w := fun _ _ ↦ by positivity
    have hwt_sum : ∑ w ∈ e.erase v, wt w = 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hve, G.edge_card e heG, nsmul_eq_mul,
        hk_sub_cast]; exact mul_one_div_cancel hk1_pos.ne'
    have hz_nn : ∀ w ∈ e.erase v, 0 ≤ z w := fun w _ ↦ pow_nonneg (hx_pos w).le k
    have hgm : a e ^ p = ∏ w ∈ e.erase v, z w ^ wt w := by
      dsimp [a, z, wt]; rw [edgeMonomial_apply, ← Real.finsetProd_rpow _ _ fun w _ ↦ (hx_pos w).le]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [← Real.rpow_natCast (x w) k, ← Real.rpow_mul (hx_pos w).le]; dsimp [p]; congr 1; ring
    have ham : (∑ w ∈ e.erase v, wt w * z w) = (1 / (kR - 1)) * ∑ w ∈ e.erase v, x w ^ k := by
      dsimp [wt, z]; rw [Finset.mul_sum]
    have hle := Real.geom_mean_le_arith_mean_weighted _ wt z (fun w hw ↦ (hwt_pos w hw).le)
      hwt_sum hz_nn
    have hiff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos _ wt z hwt_pos hwt_sum hz_nn
    rw [← hgm, ham] at hle hiff
    exact ⟨hle, fun heq w₁ hw₁ w₂ hw₂ ↦ (pow_left_inj₀ (hx_pos w₁).le (hx_pos w₂).le
      (by omega : k ≠ 0)).mp (hiff.mp heq w₁ hw₁ w₂ hw₂)⟩
  have hstepB_sum : ∑ e ∈ G.incEdges v, a e ^ p ≤
      (1 / (kR - 1)) * ∑ e ∈ G.incEdges v, ∑ w ∈ e.erase v, x w ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun e he ↦ (hstepB e he).1
  have hbiU : (∑ e ∈ G.incEdges v, ∑ w ∈ e.erase v, x w ^ k) =
      ∑ w ∈ G.primalGraph.neighborFinset v, x w ^ k := by
    rw [G.primalGraph_neighborFinset_eq_biUnion v,
      Finset.sum_biUnion (pairwiseDisjoint_incEdges_erase hLin v)]
  have hsub : G.primalGraph.neighborFinset v ⊆ Finset.univ \ {v} := fun w hw ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
      Finset.mem_singleton.not.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).ne'⟩
  have hstepC_le : ∑ w ∈ G.primalGraph.neighborFinset v, x w ^ k ≤ 1 - x v ^ k :=
    sum_pow_compl_singleton hx_sph v ▸
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ pow_nonneg (hx_pos w).le k
  refine ⟨hstepA_le.trans <| hstepB_sum.trans <| by
      rw [hbiU]; exact mul_le_mul_of_nonneg_left hstepC_le (by positivity), fun htot_eq ↦ ?_⟩
  have hC_eq : ∑ w ∈ G.primalGraph.neighborFinset v, x w ^ k = 1 - x v ^ k := by
    refine le_antisymm hstepC_le (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 1 / (kR - 1)))
    rw [← htot_eq, ← hbiU]; exact hstepA_le.trans hstepB_sum
  have hadj_all : ∀ w : V, w ≠ v → G.primalGraph.Adj v w := fun w hwv ↦ by
    by_contra hnot_adj
    have hw_compl : w ∈ (Finset.univ \ {v}) \ G.primalGraph.neighborFinset v :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
        Finset.mem_singleton.not.mpr hwv⟩, (SimpleGraph.mem_neighborFinset _ _ _).not.mpr hnot_adj⟩
    have hsplit := Finset.sum_sdiff_eq_sub (f := fun u : V ↦ x u ^ k) hsub
    rw [sum_pow_compl_singleton hx_sph v, hC_eq, sub_self] at hsplit
    linarith [Finset.sum_pos' (fun u _ ↦ pow_nonneg (hx_pos u).le k)
      ⟨w, hw_compl, pow_pos (hx_pos w) k⟩]
  have hAB_eq : (ρ ^ k / d) ^ (1 / (kR - 1)) * x v ^ k =
      (1 / (kR - 1)) * ∑ e ∈ G.incEdges v, ∑ w ∈ e.erase v, x w ^ k := by rw [hbiU, hC_eq, htot_eq]
  have hA_eq : (ρ ^ k / d) ^ (1 / (kR - 1)) * x v ^ k = ∑ e ∈ G.incEdges v, a e ^ p :=
    le_antisymm hstepA_le (hAB_eq ▸ hstepB_sum)
  have ha_const : ∀ e₁ ∈ G.incEdges v, ∀ e₂ ∈ G.incEdges v, a e₁ = a e₂ :=
    fun e₁ he₁ e₂ he₂ ↦ hjensen_eq.mp (by rw [hlhs_A, hA_eq]) he₁ he₂
  have hB_each : ∀ e ∈ G.incEdges v, ∀ w₁ ∈ e.erase v, ∀ w₂ ∈ e.erase v, x w₁ = x w₂ := by
    intro e he
    have hnn : ∀ f ∈ G.incEdges v, 0 ≤ (1 / (kR - 1)) * (∑ w ∈ f.erase v, x w ^ k) - a f ^ p :=
      fun f hf ↦ sub_nonneg.mpr (hstepB f hf).1
    have hdiff0 : ∑ f ∈ G.incEdges v, ((1 / (kR - 1)) * (∑ w ∈ f.erase v, x w ^ k) - a f ^ p) =
        0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hAB_eq, hA_eq, sub_self]
    exact (hstepB e he).2
      (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 e he)).symm
  have ha_pow : ∀ w : V, w ≠ v → ∃ e ∈ G.incEdges v, a e = x w ^ (k - 1) := fun w hw ↦ by
    rcases G.primalGraph_adj.mp (hadj_all w hw) with ⟨_, e, he, hve, hwe⟩
    have he_inc : e ∈ G.incEdges v := G.mem_incEdges_iff.mpr ⟨he, hve⟩
    refine ⟨e, he_inc, ?_⟩
    dsimp [a]; rw [edgeMonomial_apply, Finset.prod_congr rfl fun u hu ↦
      hB_each e he_inc u hu w (Finset.mem_erase.mpr ⟨hw, hwe⟩),
      Finset.prod_const, Finset.card_erase_of_mem hve, G.edge_card e he]
  refine ⟨hadj_all, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  rcases ha_pow w₁ hw₁ with ⟨e₁, he₁, ha₁⟩; rcases ha_pow w₂ hw₂ with ⟨e₂, he₂, ha₂⟩
  exact (pow_left_inj₀ (hx_pos w₁).le (hx_pos w₂).le (by omega : k - 1 ≠ 0)).mp
    (ha₁.symm.trans ((ha_const e₁ he₁ e₂ he₂).trans ha₂))

private lemma coord_rpow_bound_and_eq (hk : 2 ≤ k) {C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t) :
    (C * t ^ k ≤ (1 / ((k : ℝ) - 1)) * (1 - t ^ k) →
        t ≤ (1 + ((k : ℝ) - 1) * C) ^ (-(1 : ℝ) / (k : ℝ))) ∧
      (t = (1 + ((k : ℝ) - 1) * C) ^ (-(1 : ℝ) / (k : ℝ)) →
        C * t ^ k = (1 / ((k : ℝ) - 1)) * (1 - t ^ k)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  set D : ℝ := 1 + ((k : ℝ) - 1) * C; have hD_pos : 0 < D := by positivity
  have hrpow_k : (D ^ (-(1 : ℝ) / (k : ℝ))) ^ k = D⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
      div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one]
  refine ⟨fun hratio ↦ ?_, fun hEq ↦ ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hratio hk1_pos.le
    rw [← mul_assoc ((k : ℝ) - 1) (1 / ((k : ℝ) - 1)), mul_one_div_cancel hk1_pos.ne',
      one_mul] at hm
    have hpow_le : t ^ k ≤ (D ^ (-(1 : ℝ) / (k : ℝ))) ^ k := by
      rw [hrpow_k, inv_eq_one_div, le_div_iff₀' hD_pos]; dsimp [D]; linarith
    exact (pow_le_pow_iff_left₀ ht (Real.rpow_pos_of_pos hD_pos _).le (by omega : k ≠ 0)).mp hpow_le
  · have hmul_eq : D * t ^ k = 1 := by rw [hEq, hrpow_k, mul_inv_cancel₀ hD_pos.ne']
    have h1 : ((k : ℝ) - 1) * (C * t ^ k) = 1 - t ^ k := by dsimp [D] at hmul_eq; linarith
    rw [← h1, ← mul_assoc, one_div_mul_cancel hk1_pos.ne', one_mul]

/-- Perron-vector coordinate upper bound on a connected linear `k`-uniform hypergraph. -/
theorem linear_eigenvector_coord_le (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V)
    (G : UniformHypergraph k V) (hConn : G.toHypergraph.IsConnected) (hLin : G.IsLinear)
    {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V) :
    x v ≤ (1 + ((k : ℝ) - 1) *
        (hypergraphSpectralRadius G ^ k / (G.degree v : ℝ)) ^ (1 / ((k : ℝ) - 1))) ^
      (-(1 : ℝ) / (k : ℝ)) := by
  have hρ := hypergraphSpectralRadius_pos_of_isConnected hk hkv hConn
  have hd : (0 : ℝ) < (G.degree v : ℝ) :=
    Nat.cast_pos.mpr (by have := one_le_degree_of_isConnected hk hkv hConn v; omega)
  exact (coord_rpow_bound_and_eq hk (Real.rpow_pos_of_pos (div_pos (pow_pos hρ k) hd) _)
    (hx_pos v).le).1 (linear_coord_ratio_bound_and_eq hk hkv hConn hLin hx_sph hx_pos hx_eig v).1

/-- Equality in `linear_eigenvector_coord_le` at `v` forces full adjacency at `v` and equal
coordinates outside `{v}`. -/
theorem linear_eigenvector_coord_eq_imp (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V)
    (G : UniformHypergraph k V) (hConn : G.toHypergraph.IsConnected) (hLin : G.IsLinear)
    {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x) (v : V)
    (hEq : x v = (1 + ((k : ℝ) - 1) *
        (hypergraphSpectralRadius G ^ k / (G.degree v : ℝ)) ^ (1 / ((k : ℝ) - 1))) ^
      (-(1 : ℝ) / (k : ℝ))) :
    (∀ w : V, w ≠ v → G.primalGraph.Adj v w) ∧
      ∀ w₁ w₂ : V, w₁ ≠ v → w₂ ≠ v → x w₁ = x w₂ := by
  have hρ := hypergraphSpectralRadius_pos_of_isConnected hk hkv hConn
  have hd : (0 : ℝ) < (G.degree v : ℝ) :=
    Nat.cast_pos.mpr (by have := one_le_degree_of_isConnected hk hkv hConn v; omega)
  exact (linear_coord_ratio_bound_and_eq hk hkv hConn hLin hx_sph hx_pos hx_eig v).2
    ((coord_rpow_bound_and_eq hk (Real.rpow_pos_of_pos (div_pos (pow_pos hρ k) hd) _)
      (hx_pos v).le).2 hEq)

/-! ### Section 4: Vertex-deleted spectral radius of connected linear hypergraphs
(`main.tex` lines 989–1058, `\label{ggv}`) -/

private lemma rpow_cancel_spectral_product (hk : 2 ≤ k) {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) :
    (ρ ^ k / d) ^ (1 / ((k : ℝ) - 1)) * (d / ρ) ^ (1 / ((k : ℝ) - 1)) = ρ := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hprod : (ρ ^ k / d) * (d / ρ) = ρ ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [Nat.add_sub_cancel, pow_succ]; field_simp [hd.ne', hρ.ne']
  rw [hprod, ← Real.rpow_natCast ρ (k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
    ← Real.rpow_mul hρ.le, mul_one_div_cancel hk1_pos.ne', Real.rpow_one]

private lemma rayleigh_sub_bound_of_ratio (hk : 2 ≤ k) {ρ d t : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    (ht1 : 0 < 1 - t)
    (hratio : (ρ ^ k / d) ^ (1 / ((k : ℝ) - 1)) * t ≤ (1 / ((k : ℝ) - 1)) * (1 - t)) :
    ρ - (d / ρ) ^ (1 / ((k : ℝ) - 1)) ≤ (1 - (k : ℝ) * t) / (1 - t) * ρ ∧
      (ρ - (d / ρ) ^ (1 / ((k : ℝ) - 1)) = (1 - (k : ℝ) * t) / (1 - t) * ρ →
        (ρ ^ k / d) ^ (1 / ((k : ℝ) - 1)) * t = (1 / ((k : ℝ) - 1)) * (1 - t)) := by
  set C_val : ℝ := (ρ ^ k / d) ^ (1 / ((k : ℝ) - 1)); set B_val : ℝ := (d / ρ) ^ (1 / ((k : ℝ) - 1))
  have hB_pos : 0 < B_val := Real.rpow_pos_of_pos (div_pos hd hρ) _
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have hCB : C_val * B_val = ρ := rpow_cancel_spectral_product hk hρ hd
  set M : ℝ := B_val * (((k : ℝ) - 1) / (1 - t)); have hM_pos : 0 < M := by positivity
  have hrew : (1 - (k : ℝ) * t) / (1 - t) * ρ = ρ - M * (C_val * t) := by
    dsimp [M]; rw [← hCB]; field_simp [ht1.ne']; ring
  have hM_rhs : M * ((1 / ((k : ℝ) - 1)) * (1 - t)) = B_val := by
    dsimp [M]; field_simp [ht1.ne', hk1_pos.ne']
  rw [hrew, ← hM_rhs]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hratio hM_pos.le],
    fun hEq ↦ mul_left_cancel₀ hM_pos.ne' (by linarith)⟩

omit [Fintype V] in
private lemma incEdges_filter_mem_eq_singleton {G : UniformHypergraph k V} (hLin : G.IsLinear)
    {v u : V} (hadj : G.primalGraph.Adj v u) :
    (G.incEdges u).filter (v ∈ ·) = {hLin.uniqueEdge hadj} := by
  ext e; simp only [Finset.mem_filter, G.mem_incEdges_iff, Finset.mem_singleton]
  exact ⟨fun ⟨⟨heG, hue⟩, hve⟩ ↦ (hLin.eq_uniqueEdge_iff hadj heG).mp ⟨hve, hue⟩,
    fun hEq ↦ hEq ▸ ⟨⟨hLin.uniqueEdge_mem hadj, hLin.right_mem_uniqueEdge hadj⟩,
      hLin.left_mem_uniqueEdge hadj⟩⟩

private lemma card_incEdges_filter_notMem_eq_deleteVertex_degree (G : UniformHypergraph k V)
    (v : V) {w : V} (hw : w ∈ Finset.univ \ ({v} : Finset V)) :
    #((G.incEdges w).filter (v ∉ ·)) = (deleteVertex G v).degree ⟨w, hw⟩ := by
  rw [UniformHypergraph.degree_def]; symm
  refine Finset.card_bij (fun f _ ↦ f.map (Function.Embedding.subtype _)) (fun f hf ↦ ?_)
    (fun f₁ _ f₂ _ hEq ↦ Finset.map_injective (Function.Embedding.subtype _) hEq) (fun e he ↦ ?_)
  · rcases (deleteVertex G v).mem_incEdges_iff.mp hf with ⟨hf_del, hwf⟩
    rw [deleteVertex_def, deleteVertices_def, mem_induceSubtype_edges_iff] at hf_del
    refine Finset.mem_filter.mpr ⟨G.mem_incEdges_iff.mpr ⟨hf_del,
      Finset.mem_map.mpr ⟨⟨w, hw⟩, hwf, rfl⟩⟩, fun hve ↦ ?_⟩
    rcases Finset.mem_map.mp hve with ⟨u, _, huv⟩
    exact (Finset.mem_sdiff.mp u.2).2 (Finset.mem_singleton.mpr huv)
  · rcases Finset.mem_filter.mp he with ⟨hew, hve⟩
    rcases G.mem_incEdges_iff.mp hew with ⟨heG, hwe⟩
    have he_sub : e ⊆ Finset.univ \ {v} := fun u hue ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ u, Finset.mem_singleton.not.mpr fun huv ↦ hve (huv ▸ hue)⟩
    have hmap : (e.subtype (· ∈ Finset.univ \ {v})).map (Function.Embedding.subtype _) = e :=
      (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr fun u hu ↦ he_sub hu)
    refine ⟨e.subtype (· ∈ Finset.univ \ {v}), (deleteVertex G v).mem_incEdges_iff.mpr
      ⟨?_, Finset.mem_subtype.mpr hwe⟩, hmap⟩
    rw [deleteVertex_def, deleteVertices_def, mem_induceSubtype_edges_iff, hmap]; exact heG

/-- Bound `ρ(G) - (d_G(v) / ρ(G)) ^ (1 / (k - 1)) ≤ ρ(G - v)` on connected linear hypergraphs. -/
theorem hypergraphSpectralRadius_deleteVertex_ge_sub_rpow (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V)
    (G : UniformHypergraph k V) (hConn : G.toHypergraph.IsConnected) (hLin : G.IsLinear) (v : V) :
    hypergraphSpectralRadius G -
        ((G.degree v : ℝ) / hypergraphSpectralRadius G) ^ (1 / ((k : ℝ) - 1)) ≤
      hypergraphSpectralRadius (deleteVertex G v) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, ⟨x, hx_sph, hx_pos, hx_eig⟩, _, _⟩ := perron_frobenius_weakly_irreducible hk
    (isNonneg_adjTensor G) ((isWeaklyIrreducible_adjTensor_iff_isConnected hk G).mpr hConn)
  rw [← hypergraphSpectralRadius_eq_adjTensor] at hx_eig
  have hd_pos : (0 : ℝ) < (G.degree v : ℝ) :=
    Nat.cast_pos.mpr (by have := one_le_degree_of_isConnected hk hkv hConn v; omega)
  exact (rayleigh_sub_bound_of_ratio hk (hypergraphSpectralRadius_pos_of_isConnected hk hkv hConn)
    hd_pos (one_sub_coord_pow_pos hk hkv hx_sph hx_pos v)
    (linear_coord_ratio_bound_and_eq hk hkv hConn hLin hx_sph hx_pos hx_eig v).1).1.trans
    (hypergraphSpectralRadius_deleteVertex_ge_of_isEigenvector hk hkv hx_sph hx_pos hx_eig v)

/-- Equality `ρ(G - v) = ρ(G) - (d_G(v) / ρ(G)) ^ (1 / (k - 1))` holds iff `v` is adjacent in
`G.primalGraph` to every `w ≠ v` and `(deleteVertex G v).toHypergraph` is regular. -/
theorem hypergraphSpectralRadius_deleteVertex_eq_sub_rpow_iff (hk : 2 ≤ k)
    (hkv : k ≤ Fintype.card V) (G : UniformHypergraph k V) (hConn : G.toHypergraph.IsConnected)
    (hLin : G.IsLinear) (v : V) :
    hypergraphSpectralRadius (deleteVertex G v) =
        hypergraphSpectralRadius G -
          ((G.degree v : ℝ) / hypergraphSpectralRadius G) ^ (1 / ((k : ℝ) - 1)) ↔
      (∀ w : V, w ≠ v → G.primalGraph.Adj v w) ∧ (deleteVertex G v).toHypergraph.IsRegular := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne_del : Nonempty ↥(Finset.univ \ ({v} : Finset V)) :=
    nonempty_compl_singleton (by omega) rfl v
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · obtain ⟨_, ⟨x, hx_sph, hx_pos, hx_eig⟩, _, _⟩ := perron_frobenius_weakly_irreducible hk
      (isNonneg_adjTensor G) ((isWeaklyIrreducible_adjTensor_iff_isConnected hk G).mpr hConn)
    rw [← hypergraphSpectralRadius_eq_adjTensor] at hx_eig
    have hL := linear_coord_ratio_bound_and_eq hk hkv hConn hLin hx_sph hx_pos hx_eig v
    have hd_pos : (0 : ℝ) < (G.degree v : ℝ) :=
      Nat.cast_pos.mpr (by have := one_le_degree_of_isConnected hk hkv hConn v; omega)
    have hsub := rayleigh_sub_bound_of_ratio hk
      (hypergraphSpectralRadius_pos_of_isConnected hk hkv hConn) hd_pos
      (one_sub_coord_pow_pos hk hkv hx_sph hx_pos v) hL.1
    have hray_eq : hypergraphSpectralRadius (deleteVertex G v) =
        (1 - (k : ℝ) * x v ^ k) / (1 - x v ^ k) * hypergraphSpectralRadius G :=
      le_antisymm (hEq ▸ hsub.1)
        (hypergraphSpectralRadius_deleteVertex_ge_of_isEigenvector hk hkv hx_sph hx_pos hx_eig v)
    have hy_eig := (hypergraphSpectralRadius_deleteVertex_eq_of_isEigenvector_iff hk hkv hx_sph
      hx_pos hx_eig v).mp hray_eq
    rcases hL.2 (hsub.2 (hEq.symm.trans hray_eq)) with ⟨hadj, hconst_coord⟩
    obtain ⟨w₀⟩ := hne_del
    have hw₀_ne : w₀.1 ≠ v := by simpa using (Finset.mem_sdiff.mp w₀.2).2
    have hrest_const : restrictVec (Finset.univ \ {v}) x = fun _ ↦ x w₀.1 :=
      funext fun u ↦ (restrictVec_apply _ _ _).trans
        (hconst_coord u.1 w₀.1 (by simpa using (Finset.mem_sdiff.mp u.2).2) hw₀_ne)
    rw [hrest_const, adjTensor_def] at hy_eig
    exact ⟨hadj, Hypergraph.isRegular_of_isEigenvector_adjTensor_const (by omega : 1 ≤ k)
      (deleteVertex G v).toHypergraph_vertexSet (deleteVertex G v).isUniform_toHypergraph
      (hx_pos w₀.1).ne' hy_eig⟩
  · rintro ⟨hadj, r, hr⟩
    have hspec_del : hypergraphSpectralRadius (deleteVertex G v) = (r : ℝ) := by
      rw [hypergraphSpectralRadius_def]
      exact hr.spectralRadius_eq (by omega : 1 ≤ k) (deleteVertex G v).toHypergraph_vertexSet
        (deleteVertex G v).isUniform_toHypergraph
    have hdeg_del : ∀ u : ↥(Finset.univ \ ({v} : Finset V)), (deleteVertex G v).degree u = r :=
      fun u ↦ (toHypergraph_degree_eq_degree _ u).symm.trans
        (((deleteVertex G v).toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
          (deleteVertex G v).toHypergraph_vertexSet r).mp hr u)
    have hd_pos : (0 : ℝ) < (G.degree v : ℝ) :=
      Nat.cast_pos.mpr (by have := one_le_degree_of_isConnected hk hkv hConn v; omega)
    let f : ℝ → ℝ := fun s ↦ s * (s - (r : ℝ)) ^ (k - 1)
    have hf_cont : Continuous f := continuous_id.mul ((continuous_id.sub continuous_const).pow _)
    set b₀ : ℝ := (r : ℝ) + (G.degree v : ℝ) + 1
    have hfr : f (r : ℝ) = 0 := by simp [f, zero_pow (by omega : k - 1 ≠ 0)]
    have hfb₀ : (G.degree v : ℝ) ≤ f b₀ := by
      dsimp [f, b₀]; nlinarith [Nat.cast_nonneg (α := ℝ) r,
        one_le_pow₀ (n := k - 1) (by linarith : (1 : ℝ) ≤ (r : ℝ) + (G.degree v : ℝ) + 1 - r)]
    obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc (by dsimp [b₀]; linarith : (r : ℝ) ≤ b₀)
      hf_cont.continuousOn ⟨by rw [hfr]; exact hd_pos.le, hfb₀⟩
    have htr_pos : 0 < t - (r : ℝ) := by
      rcases eq_or_lt_of_le ht_mem.1 with h | h; · rw [← h, hfr] at hft; linarith
      · linarith
    have ht_pos : 0 < t := by linarith [Nat.cast_nonneg (α := ℝ) r]
    let xHat : V → ℝ := fun u ↦ if u = v then t - (r : ℝ) else 1
    have hxHat_pos : xHat ∈ Hypermatrix.posOrthant V := fun u ↦ by
      dsimp [xHat]; split_ifs; exacts [htr_pos, zero_lt_one]
    have hxHat_eig : (adjTensor G).IsEigenvector t xHat := by
      refine ⟨fun h0 ↦ htr_pos.ne' (by simpa [xHat] using congrFun h0 v), funext fun u ↦ ?_⟩
      rw [contract_adjTensor_eq (by omega) G xHat u, Pi.smul_apply, smul_eq_mul,
        Hypermatrix.powVec_apply]
      by_cases huv : u = v
      · subst huv
        have h1 : ∀ e ∈ G.incEdges u, edgeMonomial xHat (e.erase u) = 1 := fun e _ ↦ by
          rw [edgeMonomial_apply]
          exact Finset.prod_eq_one fun z hz ↦ by simp [xHat, (Finset.mem_erase.mp hz).1]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, ← G.degree_def, nsmul_eq_mul, mul_one]
        simpa [xHat, f] using hft.symm
      · have hu_compl : u ∈ Finset.univ \ ({v} : Finset V) := by simp [huv]
        rw [← Finset.sum_filter_add_sum_filter_not (G.incEdges u) (v ∈ ·),
          incEdges_filter_mem_eq_singleton hLin (hadj u huv), Finset.sum_singleton,
          edgeMonomial_apply]
        set e₀ := hLin.uniqueEdge (hadj u huv)
        have hv_er : v ∈ e₀.erase u :=
          Finset.mem_erase.mpr ⟨Ne.symm huv, hLin.left_mem_uniqueEdge (hadj u huv)⟩
        rw [← Finset.mul_prod_erase (e₀.erase u) xHat hv_er, Finset.prod_eq_one fun z hz ↦ by
          simp [xHat, (Finset.mem_erase.mp hz).1]]
        have hout : ∑ e ∈ (G.incEdges u).filter (v ∉ ·), edgeMonomial xHat (e.erase u) = r := by
          have h1 : ∀ e ∈ (G.incEdges u).filter (v ∉ ·), edgeMonomial xHat (e.erase u) = 1 :=
            fun e he ↦ by
              rw [edgeMonomial_apply]; exact Finset.prod_eq_one fun z hz ↦ by
                simp [xHat, show z ≠ v from fun h ↦
                  (Finset.mem_filter.mp he).2 (h ▸ Finset.mem_of_mem_erase hz)]
          rw [Finset.sum_congr rfl h1, Finset.sum_const,
            card_incEdges_filter_notMem_eq_deleteVertex_degree G v hu_compl, hdeg_del ⟨u, hu_compl⟩,
            nsmul_eq_mul, mul_one]
        rw [hout]; simp [xHat, huv]
    have ht_eq : t = hypergraphSpectralRadius G := hypergraphSpectralRadius_eq_adjTensor G ▸
      Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega)
        (isNonneg_adjTensor G) hxHat_pos hxHat_eig
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    have hpow_div : (t - (r : ℝ)) ^ (k - 1) = (G.degree v : ℝ) / t :=
      (eq_div_iff ht_pos.ne').mpr (by dsimp [f] at hft; linarith)
    have hdiff_eq : t - (r : ℝ) = ((G.degree v : ℝ) / t) ^ (1 / ((k : ℝ) - 1)) := by
      rw [← hpow_div, ← Real.rpow_natCast (t - (r : ℝ)) (k - 1), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one, ← Real.rpow_mul htr_pos.le, mul_one_div_cancel hk1_pos.ne', Real.rpow_one]
    rw [hspec_del, ← ht_eq]; linarith

end LinearBounds

/-! ### Section 5: Steiner systems, `γ(G)` characterizations, and Fano `S(2, 3, 7)` witness
(`main.tex` lines 1072–1135) -/

section SteinerAndFano

variable {k : ℕ} {V : Type*} [Fintype V]

/-- Every vertex `v` of a Steiner system `S(2, k, n)` satisfies `G.degree v * (k - 1) = n - 1`. -/
theorem IsSteinerSystem.degree_mul_pred_eq [DecidableEq V] {n : ℕ} {G : UniformHypergraph k V}
    (hS : IsSteinerSystem 2 k n G) (v : V) : G.degree v * (k - 1) = n - 1 := by
  simpa [G.degree_def, G.incEdges_def] using
    ((isSteinerSystem_def 2 k n G).mp hS).card_filter_mem_mul_eq (by decide : 1 ≤ 2) v

/-- Every Steiner system `S(2, k, n)` (`2 ≤ k`) is regular of degree `(n - 1) / (k - 1)`. -/
theorem IsSteinerSystem.isRegularOfDegree {n : ℕ} (hk : 2 ≤ k) {G : UniformHypergraph k V}
    (hS : IsSteinerSystem 2 k n G) : G.toHypergraph.IsRegularOfDegree ((n - 1) / (k - 1)) := by
  classical
  rw [G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ G.toHypergraph_vertexSet]
  intro v; rw [toHypergraph_degree_eq_degree, ← hS.degree_mul_pred_eq v,
    Nat.mul_div_cancel _ (by omega : 0 < k - 1)]

/-- In any Steiner system `S(2, k, n)`, `#G.edges * (k * (k - 1)) = n * (n - 1)`. -/
theorem IsSteinerSystem.card_edges_mul_eq {n : ℕ} {G : UniformHypergraph k V}
    (hS : IsSteinerSystem 2 k n G) : #G.edges * (k * (k - 1)) = n * (n - 1) := by
  have h := congrArg (2 * ·) ((isSteinerSystem_def 2 k n G).mp hS).card_mul_choose_eq
  have hch : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (even_iff_two_dvd.mp m.even_mul_pred_self)
  calc #G.edges * (k * (k - 1)) = 2 * (#G.edges * k.choose 2) := by rw [← hch k]; ring
    _ = 2 * (1 * n.choose 2) := h
    _ = n * (n - 1) := by rw [one_mul, hch n]

/-- Every Steiner system `S(2, k, n)` is a linear hypergraph. -/
theorem IsSteinerSystem.isLinear {n : ℕ} {G : UniformHypergraph k V}
    (hS : IsSteinerSystem 2 k n G) : G.IsLinear := by
  classical
  rw [UniformHypergraph.isLinear_iff_codegree_pair_le_one]
  intro u w huw; rw [G.codegree_def, (isSteinerSystem_iff.mp hS).2 {u, w} (Finset.card_pair huw)]

/-- Every Steiner system `S(2, k, n)` on a nonempty finite vertex type `V` is connected. -/
theorem IsSteinerSystem.isConnected [Nonempty V] {n : ℕ} {G : UniformHypergraph k V}
    (hS : IsSteinerSystem 2 k n G) : G.toHypergraph.IsConnected := by
  classical
  rw [G.toHypergraph.isConnected_iff_forall_cut G.toHypergraph_vertexSet]
  intro I ⟨u, huI⟩ hI_ne
  have hnot : ¬ ∀ w : V, w ∈ I := fun hall ↦ hI_ne (Set.eq_univ_of_forall hall)
  push Not at hnot; obtain ⟨w, hwI⟩ := hnot
  have hcard1 : #(G.edges.filter ({u, w} ⊆ ·)) = 1 :=
    (isSteinerSystem_iff.mp hS).2 {u, w} (Finset.card_pair fun hEq ↦ hwI (hEq ▸ huI))
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #(G.edges.filter ({u, w} ⊆ ·)))
  rcases Finset.mem_filter.mp he with ⟨heG, hsub⟩
  exact ⟨(e : Set V), G.coe_mem_toHypergraph_edgeSet.mpr heG,
    ⟨u, hsub (Finset.mem_insert_self u {w}), huI⟩,
    ⟨w, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)), hwI⟩⟩

private lemma adj_of_degree_mul_pred_eq [DecidableEq V] {n : ℕ} (hn : Fintype.card V = n)
    (hk : 1 ≤ k) {G : UniformHypergraph k V} (hLin : G.IsLinear) {v w : V}
    (hv : G.degree v * (k - 1) = n - 1) (hvw : v ≠ w) : G.primalGraph.Adj v w := by
  have hsub : G.primalGraph.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp hu).ne', Finset.mem_univ u⟩
  have hnb_eq : G.primalGraph.neighborFinset v = Finset.univ.erase v := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hLin.primalGraph_degree_eq hk v, mul_comm,
      hv, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
  exact (SimpleGraph.mem_neighborFinset _ _ _).mp
    (hnb_eq ▸ Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩)

/-- A linear `k`-uniform hypergraph `G` (`1 ≤ k`) on `n` vertices satisfying
`G.degree v * (k - 1) = n - 1` for every vertex `v : V` is a Steiner system `S(2, k, n)`. -/
theorem isSteinerSystem_of_isLinear_of_degree_mul_pred_eq [DecidableEq V] {n : ℕ}
    (hn : Fintype.card V = n) (hk : 1 ≤ k) {G : UniformHypergraph k V} (hLin : G.IsLinear)
    (hdeg : ∀ v : V, G.degree v * (k - 1) = n - 1) : IsSteinerSystem 2 k n G := by
  rw [isSteinerSystem_iff]; refine ⟨hn, fun T hT ↦ ?_⟩
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hT
  have hadj := adj_of_degree_mul_pred_eq hn hk hLin (hdeg v) hvw
  have hfilt : G.edges.filter ({v, w} ⊆ ·) = {hLin.uniqueEdge hadj} := by
    ext e; simp only [Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨heG, hve, hwe⟩ ↦ (hLin.eq_uniqueEdge_iff hadj heG).mp ⟨hve, hwe⟩,
      fun hEq ↦ hEq ▸ ⟨hLin.uniqueEdge_mem hadj, hLin.left_mem_uniqueEdge hadj,
        hLin.right_mem_uniqueEdge hadj⟩⟩
  rw [hfilt, Finset.card_singleton]

private lemma exists_degree_eq_minDegree [DecidableEq V] [Nonempty V] (G : UniformHypergraph k V) :
    ∃ v : V, G.degree v = G.minDegree := by
  simpa [← G.minDegree_def] using
    Finset.min'_mem (Finset.univ.image G.degree) (Finset.univ_nonempty.image G.degree)

private lemma steiner_spectral_identities [DecidableEq V] [Nonempty V] {n : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) {G : UniformHypergraph k V} (hS : IsSteinerSystem 2 k n G) :
    let d := (n - 1) / (k - 1)
    1 ≤ d ∧ G.minDegree = d ∧ hypergraphSpectralRadius G = (d : ℝ) ∧
      maxVertexDeletedSpectralRadius G = (d : ℝ) - 1 := by
  set d := (n - 1) / (k - 1)
  have hd_pos : 1 ≤ d := Nat.div_pos (by omega : k - 1 ≤ n - 1) (by omega : 0 < k - 1)
  have hspec : hypergraphSpectralRadius G = (d : ℝ) := hypergraphSpectralRadius_def G ▸
    (hS.isRegularOfDegree hk).spectralRadius_eq (by omega) G.toHypergraph_vertexSet
      G.isUniform_toHypergraph
  have hdeg_all : ∀ v : V, G.degree v = d := fun v ↦ by
    dsimp [d]; rw [← hS.degree_mul_pred_eq v, Nat.mul_div_cancel _ (by omega : 0 < k - 1)]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hmin : G.minDegree = d := le_antisymm ((G.minDegree_le_degree v₀).trans_eq (hdeg_all v₀))
    (G.le_minDegree_of_forall_le_degree fun v ↦ (hdeg_all v).ge)
  have hdel_each : ∀ v : V, hypergraphSpectralRadius (deleteVertex G v) = (d : ℝ) - 1 := fun v ↦ by
    have hn := (isSteinerSystem_iff.mp hS).1
    have : Nonempty ↥(Finset.univ \ ({v} : Finset V)) := nonempty_compl_singleton (by omega) hn v
    have hdel_reg : (deleteVertex G v).toHypergraph.IsRegularOfDegree (d - 1) := by
      rw [(deleteVertex G v).toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
        (deleteVertex G v).toHypergraph_vertexSet]; intro u
      rw [toHypergraph_degree_eq_degree,
        ← card_incEdges_filter_notMem_eq_deleteVertex_degree G v u.2]
      have huv : v ≠ u.1 := Ne.symm (by simpa using (Finset.mem_sdiff.mp u.2).2)
      have hadj := adj_of_degree_mul_pred_eq hn (by omega) hS.isLinear (hS.degree_mul_pred_eq v) huv
      have hpart := Finset.card_filter_add_card_filter_not (s := G.incEdges u.1) (v ∈ ·)
      rw [incEdges_filter_mem_eq_singleton hS.isLinear hadj, Finset.card_singleton, ← G.degree_def,
        hdeg_all u.1] at hpart; omega
    rw [hypergraphSpectralRadius_def, hdel_reg.spectralRadius_eq (by omega)
      (deleteVertex G v).toHypergraph_vertexSet (deleteVertex G v).isUniform_toHypergraph,
      Nat.cast_sub hd_pos, Nat.cast_one]
  refine ⟨hd_pos, hmin, hspec, ?_⟩; rw [maxVertexDeletedSpectralRadius_def]
  exact le_antisymm (Finset.sup'_le _ _ fun v _ ↦ (hdel_each v).le) ((hdel_each v₀).symm.trans_le
    (Finset.le_sup' (fun v ↦ hypergraphSpectralRadius (deleteVertex G v)) (Finset.mem_univ v₀)))

/-- Lower bounds `ρ(G) - 1 ≤ ρ(G) - (δ(G) / ρ(G)) ^ (1 / (k - 1)) ≤ γ(G)` on connected linear
`k`-uniform hypergraphs. -/
theorem maxVertexDeletedSpectralRadius_bounds [DecidableEq V] [Nonempty V] {n : ℕ}
    (hn : Fintype.card V = n) (hk : 2 ≤ k) (hkn : k ≤ n) (G : UniformHypergraph k V)
    (hConn : G.toHypergraph.IsConnected) (hLin : G.IsLinear) :
    hypergraphSpectralRadius G - 1 ≤
        hypergraphSpectralRadius G -
          ((G.minDegree : ℝ) / hypergraphSpectralRadius G) ^ (1 / ((k : ℝ) - 1)) ∧
      hypergraphSpectralRadius G -
          ((G.minDegree : ℝ) / hypergraphSpectralRadius G) ^ (1 / ((k : ℝ) - 1)) ≤
        maxVertexDeletedSpectralRadius G := by
  have hkv : k ≤ Fintype.card V := hn.symm ▸ hkn
  have hρ_pos := hypergraphSpectralRadius_pos_of_isConnected hk hkv hConn
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have hrpow_le : ((G.minDegree : ℝ) / hypergraphSpectralRadius G) ^ (1 / ((k : ℝ) - 1)) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (Nat.cast_nonneg _) hρ_pos.le)
      ((div_le_one hρ_pos).mpr (minDegree_le_hypergraphSpectralRadius hk G)) (by positivity)
  obtain ⟨vStar, hvStar⟩ := exists_degree_eq_minDegree G
  have hdel_ge := hypergraphSpectralRadius_deleteVertex_ge_sub_rpow hk hkv G hConn hLin vStar
  rw [hvStar] at hdel_ge
  exact ⟨by linarith, hdel_ge.trans (hypergraphSpectralRadius_deleteVertex_le G vStar)⟩

/-- `γ(G) = ρ(G) - (δ(G) / ρ(G)) ^ (1 / (k - 1))` holds iff `G` is a Steiner system `S(2, k, n)`. -/
theorem maxVertexDeletedSpectralRadius_eq_sub_rpow_iff [DecidableEq V] [Nonempty V] {n : ℕ}
    (hn : Fintype.card V = n) (hk : 2 ≤ k) (hkn : k ≤ n) (G : UniformHypergraph k V)
    (hConn : G.toHypergraph.IsConnected) (hLin : G.IsLinear) :
    maxVertexDeletedSpectralRadius G =
        hypergraphSpectralRadius G -
          ((G.minDegree : ℝ) / hypergraphSpectralRadius G) ^ (1 / ((k : ℝ) - 1)) ↔
      IsSteinerSystem 2 k n G := by
  have hkv : k ≤ Fintype.card V := hn.symm ▸ hkn
  refine ⟨fun hEq ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨vStar, hvStar⟩ := exists_degree_eq_minDegree G
    have hge := hypergraphSpectralRadius_deleteVertex_ge_sub_rpow hk hkv G hConn hLin vStar
    have hvStar_del_eq : hypergraphSpectralRadius (deleteVertex G vStar) =
        hypergraphSpectralRadius G -
          ((G.degree vStar : ℝ) / hypergraphSpectralRadius G) ^ (1 / ((k : ℝ) - 1)) := by
      rw [hvStar] at hge ⊢
      exact le_antisymm (hEq ▸ hypergraphSpectralRadius_deleteVertex_le G vStar) hge
    obtain ⟨hadj_vStar, _⟩ :=
      (hypergraphSpectralRadius_deleteVertex_eq_sub_rpow_iff hk hkv G hConn hLin vStar).mp
        hvStar_del_eq
    have hvStar_nb : G.primalGraph.neighborFinset vStar = Finset.univ.erase vStar := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.ne', fun hne ↦ hadj_vStar w hne⟩
    have hvStar_deg : G.degree vStar * (k - 1) = n - 1 := by
      rw [mul_comm, ← hLin.primalGraph_degree_eq (by omega) vStar,
        ← SimpleGraph.card_neighborFinset_eq_degree, hvStar_nb,
        Finset.card_erase_of_mem (Finset.mem_univ vStar), Finset.card_univ, hn]
    refine isSteinerSystem_of_isLinear_of_degree_mul_pred_eq hn (by omega) hLin fun w ↦ ?_
    have hmin_le : G.degree vStar ≤ G.degree w := hvStar ▸ G.minDegree_le_degree w
    have hmul_le : G.degree w * (k - 1) ≤ G.degree vStar * (k - 1) := by
      rw [mul_comm, ← hLin.primalGraph_degree_eq (by omega) w,
        ← SimpleGraph.card_neighborFinset_eq_degree, hvStar_deg, ← hn, ← Finset.card_univ (α := V),
        ← Finset.card_erase_of_mem (Finset.mem_univ w)]
      exact Finset.card_le_card fun u hu ↦ Finset.mem_erase.mpr
        ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp hu).ne', Finset.mem_univ u⟩
    rw [le_antisymm (Nat.le_of_mul_le_mul_right hmul_le (by omega : 0 < k - 1)) hmin_le,
      hvStar_deg]
  · rcases steiner_spectral_identities hk hkn hS with ⟨hd_pos, hmin, hspec, hmax⟩
    have hd_ne : ((n - 1) / (k - 1) : ℕ) ≠ 0 := by omega
    rw [hmin, hspec, hmax, div_self (Nat.cast_ne_zero.mpr hd_ne), Real.one_rpow]

/-- `γ(G) = ρ(G) - 1` holds iff `G` is a Steiner system `S(2, k, n)`. -/
theorem maxVertexDeletedSpectralRadius_eq_sub_one_iff [DecidableEq V] [Nonempty V] {n : ℕ}
    (hn : Fintype.card V = n) (hk : 2 ≤ k) (hkn : k ≤ n) (G : UniformHypergraph k V)
    (hConn : G.toHypergraph.IsConnected) (hLin : G.IsLinear) :
    maxVertexDeletedSpectralRadius G = hypergraphSpectralRadius G - 1 ↔
      IsSteinerSystem 2 k n G := by
  refine ⟨fun hEq ↦ ?_, fun hS ↦ ?_⟩
  · have hbds := maxVertexDeletedSpectralRadius_bounds hn hk hkn G hConn hLin
    exact (maxVertexDeletedSpectralRadius_eq_sub_rpow_iff hn hk hkn G hConn hLin).mp
      (le_antisymm (hEq ▸ hbds.1) hbds.2)
  · rcases steiner_spectral_identities hk hkn hS with ⟨_, _, hspec, hmax⟩; rw [hspec, hmax]

/-- `TauCeti.UniformHypergraph.fanoLinearHypergraph` is a Steiner triple system `S(2, 3, 7)`. -/
theorem isSteinerSystem_fanoLinearHypergraph :
    IsSteinerSystem 2 3 7 UniformHypergraph.fanoLinearHypergraph := by
  refine isSteinerSystem_of_isLinear_of_degree_mul_pred_eq (Fintype.card_fin 7) (by decide)
    UniformHypergraph.isLinear_fanoLinearHypergraph ?_
  simp only [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def,
    UniformHypergraph.fanoLinearHypergraph_edges_def]; decide

/-- The Fano plane hypergraph `TauCeti.UniformHypergraph.fanoLinearHypergraph` is connected. -/
theorem isConnected_fanoLinearHypergraph :
    UniformHypergraph.fanoLinearHypergraph.toHypergraph.IsConnected :=
  isSteinerSystem_fanoLinearHypergraph.isConnected

/-- The spectral radius of `TauCeti.UniformHypergraph.fanoLinearHypergraph` equals `3`. -/
theorem hypergraphSpectralRadius_fanoLinearHypergraph :
    hypergraphSpectralRadius UniformHypergraph.fanoLinearHypergraph = 3 := by
  rw [hypergraphSpectralRadius_def,
    (isSteinerSystem_fanoLinearHypergraph.isRegularOfDegree (by decide : 2 ≤ 3)).spectralRadius_eq
      (by decide : 1 ≤ 3) UniformHypergraph.fanoLinearHypergraph.toHypergraph_vertexSet
      UniformHypergraph.fanoLinearHypergraph.isUniform_toHypergraph]; norm_num

/-- The maximum vertex-deleted spectral radius of `TauCeti.UniformHypergraph.fanoLinearHypergraph`
equals `2`. -/
theorem maxVertexDeletedSpectralRadius_fanoLinearHypergraph :
    maxVertexDeletedSpectralRadius UniformHypergraph.fanoLinearHypergraph = 2 := by
  rw [(maxVertexDeletedSpectralRadius_eq_sub_one_iff (Fintype.card_fin 7) (by decide) (by decide)
    UniformHypergraph.fanoLinearHypergraph isConnected_fanoLinearHypergraph
    UniformHypergraph.isLinear_fanoLinearHypergraph).mpr
      isSteinerSystem_fanoLinearHypergraph, hypergraphSpectralRadius_fanoLinearHypergraph]; norm_num

end SteinerAndFano

end Papers.arxiv_2306_14244
