module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.Basic
public import PaperLib.Probability.StochasticGeometry.ClusterConnectivityConjecture

/-!
# The $k$-Cluster Induced Subgraph and Component-Size Counting

This module develops the deterministic graph-theoretic foundations for Section 6.1 and Appendix A
of Bobrowski–Skraba (`arXiv:2310.00350v1`) on top of the canonical `SimpleGraph.kClusterSubgraph`
carrier from `PaperLib.Probability.StochasticGeometry.ClusterConnectivityConjecture`:

- `Papers.arxiv_2310_00350.kClusterSubgraph_iso_filtrationSublevel`: canonical isomorphism
  between `(standardSublevel G W t).kClusterSubgraph k` and the $k$-cluster filtration sublevel
  graph `filtrationSublevel G (kClusterFiltration G W k) t`, plus the $k = 1$ isomorphism
  `kClusterSubgraph_one_iso`.
- `Papers.arxiv_2310_00350.numComponentsOfSize`: component-size count $N_j$, vertex-counting
  identity `sum_mul_numComponentsOfSize`, connectedness characterizations
  `kClusterSubgraph_connected_iff_card_filter`, `kClusterSubgraph_connected_iff_sum`, and
  deterministic giant-component criteria.
- `Papers.arxiv_2310_00350.IsComponentOf`: subset indicator predicate for connected components
  and its cardinality identity `numComponentsOfSize_eq_card_powersetCard_filter`.

## Source correspondence

- `main.tex` Section 6.1 (`thm:pt_er`, lines 496–503) and Appendix A (lines 598–603):
  `SimpleGraph.kClusterSubgraph`, `numComponentsOfSize`, `IsComponentOf`, and the deterministic
  giant-component characterizations of $k$-cluster connectivity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph
open scoped NNReal

section KClusterSubgraph

variable {V : Type*}

/-- For any finite weighted graph `(G, W)`, `(standardSublevel G W t).kClusterSubgraph k` is
canonically isomorphic to the $k$-cluster filtration sublevel graph
`filtrationSublevel G (kClusterFiltration G W k) t`. -/
noncomputable def kClusterSubgraph_iso_filtrationSublevel [Fintype V] (G : SimpleGraph V)
    (W : Sym2 V → ℝ≥0) (k : ℕ) (t : ℝ≥0) :
    (standardSublevel G W t).kClusterSubgraph k ≃g
      filtrationSublevel G (kClusterFiltration G W k) t where
  toFun v := ⟨v.1, by
    rw [kClusterFiltration_inl, kClusterVertexTime_le_coe_iff, clusterSize_eq_ncard_supp]
    exact v.2⟩
  invFun v := ⟨v.1, by
    have hv := v.2
    rw [kClusterFiltration_inl, kClusterVertexTime_le_coe_iff, clusterSize_eq_ncard_supp] at hv
    exact hv⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' {u v} := by
    simp only [filtrationSublevel_adj, kClusterFiltration_inr, kClusterEdgeTime_mk_le_coe_iff,
      SimpleGraph.kClusterSubgraph_adj, standardSublevel_adj, clusterSize_eq_ncard_supp]
    exact ⟨fun ⟨hG, _, _, hW⟩ ↦ ⟨hG, hW⟩, fun ⟨hG, hW⟩ ↦ ⟨hG, u.2, v.2, hW⟩⟩

/-- For `k = 1` on a finite vertex type, `G.kClusterSubgraph 1` is canonically isomorphic to `G`. -/
noncomputable def kClusterSubgraph_one_iso [Finite V] (G : SimpleGraph V) :
    G.kClusterSubgraph 1 ≃g G where
  toFun v := v.1
  invFun v := ⟨v, (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, by rw [ConnectedComponent.mem_supp_iff]⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := (SimpleGraph.kClusterSubgraph_adj G 1 _ _).symm

/-- Number of connected components of `G` whose support has cardinality `j` ($N_j$). -/
noncomputable def numComponentsOfSize (G : SimpleGraph V) (j : ℕ) : ℕ :=
  {C : G.ConnectedComponent | C.supp.ncard = j}.ncard

/-- Definitional equality for `numComponentsOfSize`. -/
theorem numComponentsOfSize_def (G : SimpleGraph V) (j : ℕ) :
    numComponentsOfSize G j = {C : G.ConnectedComponent | C.supp.ncard = j}.ncard := by
  rfl

/-- On a finite vertex type, no connected component has cardinality `0`. -/
theorem numComponentsOfSize_zero [Finite V] (G : SimpleGraph V) :
    numComponentsOfSize G 0 = 0 := by
  rw [numComponentsOfSize_def]
  have hempty : {C : G.ConnectedComponent | C.supp.ncard = 0} = ∅ := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    obtain ⟨v, rfl⟩ := Quot.exists_rep C
    have hpos : 0 < (G.connectedComponentMk v).supp.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, by rw [ConnectedComponent.mem_supp_iff]⟩
    exact hpos.ne'
  rw [hempty, Set.ncard_empty]

/-- `Finset.filter` characterization of `(G.kClusterSubgraph k).Connected`. -/
theorem kClusterSubgraph_connected_iff_card_filter (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (k : ℕ)
    [DecidablePred fun C : G.ConnectedComponent ↦ k ≤ C.supp.ncard] :
    (G.kClusterSubgraph k).Connected ↔
      (Finset.univ.filter fun C : G.ConnectedComponent ↦ k ≤ C.supp.ncard).card = 1 := by
  rw [SimpleGraph.kClusterSubgraph_connected_iff_ncard_eq_one]
  have hset :
      ((Finset.univ.filter fun C : G.ConnectedComponent ↦ k ≤ C.supp.ncard :
        Finset G.ConnectedComponent) : Set G.ConnectedComponent) =
        {C : G.ConnectedComponent | k ≤ C.supp.ncard} := by
    ext C
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [← hset, Set.ncard_coe_finset]

private lemma ncard_filter_eq_sum_numComponentsOfSize [Finite V] (G : SimpleGraph V)
    (a b : ℕ) :
    {C : G.ConnectedComponent | a ≤ C.supp.ncard ∧ C.supp.ncard ≤ b}.ncard =
      ∑ j ∈ Finset.Icc a b, numComponentsOfSize G j := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hmaps : ∀ C ∈ (Finset.univ.filter fun C : G.ConnectedComponent ↦
      a ≤ C.supp.ncard ∧ C.supp.ncard ≤ b), C.supp.ncard ∈ Finset.Icc a b := by
    intro C hC
    exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hC).2
  have hcard :
      {C : G.ConnectedComponent | a ≤ C.supp.ncard ∧ C.supp.ncard ≤ b}.ncard =
        (Finset.univ.filter fun C : G.ConnectedComponent ↦
          a ≤ C.supp.ncard ∧ C.supp.ncard ≤ b).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext C
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hcard, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, numComponentsOfSize_def, ← Set.ncard_coe_finset]
  congr 1
  ext C
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  have hjI := Finset.mem_Icc.mp hj
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hjI.1, h ▸ hjI.2⟩, h⟩⟩

private lemma supp_ncard_le_card [Fintype V] (G : SimpleGraph V) (C : G.ConnectedComponent) :
    C.supp.ncard ≤ Fintype.card V := by
  calc C.supp.ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Fintype.card V := by rw [← Finset.coe_univ, Set.ncard_coe_finset, Finset.card_univ]

/-- `(G.kClusterSubgraph k).Connected` holds iff the component counts `N_j` for `k ≤ j ≤ |V|`
sum to `1`. -/
theorem kClusterSubgraph_connected_iff_sum [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (G.kClusterSubgraph k).Connected ↔
      ∑ j ∈ Finset.Icc k (Fintype.card V), numComponentsOfSize G j = 1 := by
  have hset :
      {C : G.ConnectedComponent | k ≤ C.supp.ncard} =
        {C : G.ConnectedComponent | k ≤ C.supp.ncard ∧ C.supp.ncard ≤ Fintype.card V} := by
    ext C
    simp only [Set.mem_ofPred_eq, iff_self_and]
    intro _
    exact supp_ncard_le_card G C
  rw [SimpleGraph.kClusterSubgraph_connected_iff_ncard_eq_one, hset,
    ncard_filter_eq_sum_numComponentsOfSize]

/-- Vertex-counting identity $\sum_{j=1}^{|V|} j N_j = |V|$. -/
theorem sum_mul_numComponentsOfSize [Fintype V] (G : SimpleGraph V) :
    ∑ j ∈ Finset.Icc 1 (Fintype.card V), j * numComponentsOfSize G j = Fintype.card V := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hmaps : ∀ C ∈ (Finset.univ : Finset G.ConnectedComponent),
      C.supp.ncard ∈ Finset.Icc 1 (Fintype.card V) := by
    intro C _
    refine Finset.mem_Icc.mpr ⟨?_, supp_ncard_le_card G C⟩
    induction C using ConnectedComponent.ind with
    | _ v =>
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, by rw [ConnectedComponent.mem_supp_iff]⟩
  have hsum :
      ∑ C : G.ConnectedComponent, C.supp.ncard = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using G.sum_connectedComponent_ncard_supp
  conv_rhs => rw [← hsum]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦ C.supp.ncard = j), C.supp.ncard =
        ∑ _C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦ C.supp.ncard = j), j :=
    Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.mp hC).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, numComponentsOfSize_def,
    ← Set.ncard_coe_finset]
  congr 2
  ext C
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

/-- Any finite graph has at most one connected component of size strictly greater than `|V| / 2`. -/
theorem sum_numComponentsOfSize_giant_le_one [Fintype V] (G : SimpleGraph V) :
    ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V), numComponentsOfSize G j ≤ 1 := by
  have hmul :
      (Fintype.card V / 2 + 1) *
          ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V), numComponentsOfSize G j ≤
        Fintype.card V := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V),
          (Fintype.card V / 2 + 1) * numComponentsOfSize G j
        ≤ ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V),
            j * numComponentsOfSize G j :=
          Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hj).1
      _ ≤ ∑ j ∈ Finset.Icc 1 (Fintype.card V), j * numComponentsOfSize G j :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) le_rfl)
      _ = Fintype.card V := sum_mul_numComponentsOfSize G
  by_contra hgt
  have h2 : 2 ≤ ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V),
      numComponentsOfSize G j := by omega
  have h2mul := Nat.mul_le_mul_left (Fintype.card V / 2 + 1) h2
  omega

/-- Deterministic 1-branch criterion: if `G` has no components of sizes in `[k, |V|/2]` and fewer
than `|V|` vertices in components of size `< k`, then `G.kClusterSubgraph k` is connected. -/
theorem kClusterSubgraph_connected_of_no_mid_of_small_lt [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ Fintype.card V)
    (hmid : ∀ j ∈ Finset.Icc k (Fintype.card V / 2), numComponentsOfSize G j = 0)
    (hsmall : ∑ j ∈ Finset.Icc 1 (k - 1), j * numComponentsOfSize G j < Fintype.card V) :
    (G.kClusterSubgraph k).Connected := by
  rw [kClusterSubgraph_connected_iff_sum G k]
  have hsplit_k :
      Finset.Icc k (Fintype.card V) =
        Finset.Icc k (Fintype.card V / 2) ∪
          Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_k : Disjoint (Finset.Icc k (Fintype.card V / 2))
      (Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := Finset.mem_Icc.mp hj1; have := Finset.mem_Icc.mp hj2; omega
  have hsplit_all :
      Finset.Icc 1 (Fintype.card V) =
        Finset.Icc 1 (k - 1) ∪ Finset.Icc k (Fintype.card V / 2) ∪
          Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_1 : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc k (Fintype.card V / 2)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := Finset.mem_Icc.mp hj1; have := Finset.mem_Icc.mp hj2; omega
  have hdisj_2 : Disjoint (Finset.Icc 1 (k - 1) ∪ Finset.Icc k (Fintype.card V / 2))
      (Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_Icc] at hj1 hj2; omega
  have htot := sum_mul_numComponentsOfSize G
  rw [hsplit_all, Finset.sum_union hdisj_2, Finset.sum_union hdisj_1] at htot
  have hmid_mul : ∑ j ∈ Finset.Icc k (Fintype.card V / 2), j * numComponentsOfSize G j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hmid j hj, mul_zero]
  have hgiant_pos :
      0 < ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V), numComponentsOfSize G j := by
    by_contra h0
    have hzero : ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V),
        numComponentsOfSize G j = 0 := by omega
    have hgiant_mul : ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V),
        j * numComponentsOfSize G j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [(Finset.sum_eq_zero_iff.mp hzero) j hj, mul_zero]
    omega
  have hgiant_le := sum_numComponentsOfSize_giant_le_one G
  rw [hsplit_k, Finset.sum_union hdisj_k, Finset.sum_eq_zero hmid, zero_add]
  omega

/-- Deterministic 0-branch criterion: if `G` has a component of size `k` and fewer than `|V|`
vertices in components of size `≤ |V|/2` (where `2 * k ≤ |V|`), then `G` also has a giant
component of size `> |V|/2 > k`, so `G.kClusterSubgraph k` is disconnected. -/
theorem not_kClusterSubgraph_connected_of_pos_of_small_lt [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ Fintype.card V)
    (hpos : 1 ≤ numComponentsOfSize G k)
    (hsmall : ∑ j ∈ Finset.Icc 1 (Fintype.card V / 2), j * numComponentsOfSize G j <
      Fintype.card V) :
    ¬ (G.kClusterSubgraph k).Connected := by
  rw [kClusterSubgraph_connected_iff_sum G k]
  have hsplit_all :
      Finset.Icc 1 (Fintype.card V) =
        Finset.Icc 1 (Fintype.card V / 2) ∪
          Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_all : Disjoint (Finset.Icc 1 (Fintype.card V / 2))
      (Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := Finset.mem_Icc.mp hj1; have := Finset.mem_Icc.mp hj2; omega
  have htot := sum_mul_numComponentsOfSize G
  rw [hsplit_all, Finset.sum_union hdisj_all] at htot
  have hgiant_pos :
      1 ≤ ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V), numComponentsOfSize G j := by
    by_contra h0
    have hzero : ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V),
        numComponentsOfSize G j = 0 := by omega
    have hgiant_mul : ∑ j ∈ Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V),
        j * numComponentsOfSize G j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [(Finset.sum_eq_zero_iff.mp hzero) j hj, mul_zero]
    omega
  have hsplit_k :
      Finset.Icc k (Fintype.card V) =
        Finset.Icc k (Fintype.card V / 2) ∪
          Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_k : Disjoint (Finset.Icc k (Fintype.card V / 2))
      (Finset.Icc (Fintype.card V / 2 + 1) (Fintype.card V)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := Finset.mem_Icc.mp hj1; have := Finset.mem_Icc.mp hj2; omega
  have hk_le_mid :
      numComponentsOfSize G k ≤ ∑ j ∈ Finset.Icc k (Fintype.card V / 2),
        numComponentsOfSize G j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [hsplit_k, Finset.sum_union hdisj_k]
  omega

/-- `IsComponentOf G S` holds when `S` induces a connected subgraph of `G` with no edges crossing
between `S` and `Sᶜ`. -/
def IsComponentOf (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v

/-- Definitional equality for `IsComponentOf`. -/
theorem isComponentOf_def (G : SimpleGraph V) (S : Finset V) :
    IsComponentOf G S = ((G.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) := by
  rfl

/-- Logical characterization of `IsComponentOf`. -/
@[simp, grind =]
theorem isComponentOf_iff {G : SimpleGraph V} {S : Finset V} :
    IsComponentOf G S ↔ (G.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v := by
  rfl

private lemma isComponentOf_supp_eq {G : SimpleGraph V} {S : Finset V} (hS : IsComponentOf G S)
    {v : V} (hv : v ∈ S) : (G.connectedComponentMk v).supp = (S : Set V) := by
  ext u
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, SimpleGraph.reachable_comm]
  constructor
  · intro ⟨p⟩
    have walk_mem : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        have hb : b ∈ S := by
          by_contra hb
          exact hS.2 a ha b hb hab
        exact ih hb
    exact walk_mem p hv
  · intro hu
    obtain ⟨p⟩ := hS.1 ⟨v, hv⟩ ⟨u, hu⟩
    exact ⟨p.map (Embedding.induce (G := G) (S : Set V)).toHom⟩

/-- Two distinct connected-component vertex sets of `G` are necessarily disjoint. -/
theorem isComponentOf_disjoint_of_ne {G : SimpleGraph V} {S T : Finset V}
    (hS : IsComponentOf G S) (hT : IsComponentOf G T) (hne : S ≠ T) : Disjoint S T := by
  rw [Finset.disjoint_left]
  intro v hvS hvT
  apply hne
  apply Finset.coe_injective
  rw [← isComponentOf_supp_eq hS hvS, ← isComponentOf_supp_eq hT hvT]

/-- `numComponentsOfSize G j` equals the number of `j`-element subsets `S ⊆ V` satisfying
`IsComponentOf G S`. -/
theorem numComponentsOfSize_eq_card_powersetCard_filter [Fintype V]
    (G : SimpleGraph V) (j : ℕ) [DecidablePred fun S : Finset V ↦ IsComponentOf G S] :
    numComponentsOfSize G j =
      ((Finset.univ.powersetCard j).filter fun S : Finset V ↦ IsComponentOf G S).card := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [numComponentsOfSize_def, ← Set.ncard_coe_finset]
  have heq :
      {C : G.ConnectedComponent | C.supp.ncard = j} ≃
        (((Finset.univ.powersetCard j).filter fun S : Finset V ↦ IsComponentOf G S :
          Finset (Finset V)) : Set (Finset V)) := by
    refine Equiv.ofBijective
      (fun C ↦ ⟨C.1.supp.toFinset, ?_⟩) ⟨?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      have hcard : C.1.supp.toFinset.card = j := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        exact C.2
      refine ⟨hcard, ?_, ?_⟩
      · have hne : Nonempty (C.1.supp.toFinset : Set V) := by
          obtain ⟨v, hv⟩ : ∃ v : V, C.1 = G.connectedComponentMk v :=
            ConnectedComponent.exists.mp ⟨C.1, rfl⟩
          refine ⟨⟨v, ?_⟩⟩
          simp only [Finset.mem_coe, Set.mem_toFinset, hv, ConnectedComponent.mem_supp_iff]
        refine Connected.mk fun u v ↦ ?_
        have hu : G.connectedComponentMk u.1 = C.1 := by
          have := u.2; simpa [ConnectedComponent.mem_supp_iff] using this
        have hv : G.connectedComponentMk v.1 = C.1 := by
          have := v.2; simpa [ConnectedComponent.mem_supp_iff] using this
        obtain ⟨p⟩ := ConnectedComponent.eq.mp (hu.trans hv.symm)
        have liftWalk : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ (C.1.supp.toFinset : Set V))
            (hb : b ∈ (C.1.supp.toFinset : Set V)),
            (G.induce (C.1.supp.toFinset : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro _ _; exact Reachable.refl _
          | @cons a b c hab _ ih =>
            intro ha hc
            have hb : b ∈ (C.1.supp.toFinset : Set V) := by
              simp only [Finset.mem_coe, Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at ha ⊢
              exact (ConnectedComponent.sound hab.reachable).symm.trans ha
            exact (show (G.induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable.trans (ih hb hc)
        exact liftWalk p u.2 v.2
      · intro u hu v hv hadj
        simp only [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hu hv
        exact hv ((ConnectedComponent.sound hadj.reachable).symm.trans hu)
    · rintro ⟨C₁, _⟩ ⟨C₂, _⟩ h
      have hsupp : C₁.supp = C₂.supp := by
        have hfin : C₁.supp.toFinset = C₂.supp.toFinset := congrArg Subtype.val h
        simpa using congrArg (fun s : Finset V ↦ (s : Set V)) hfin
      obtain ⟨v, hv₁⟩ : ∃ v : V, C₁ = G.connectedComponentMk v :=
        ConnectedComponent.exists.mp ⟨C₁, rfl⟩
      have hv : v ∈ C₂.supp := by
        rw [← hsupp, hv₁, ConnectedComponent.mem_supp_iff]
      exact Subtype.ext (hv₁.trans ((ConnectedComponent.mem_supp_iff C₂ v).mp hv))
    · rintro ⟨S, hS⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hS
      obtain ⟨⟨v, hv⟩⟩ := hS.2.1.nonempty
      have hsupp : (G.connectedComponentMk v).supp = (S : Set V) := isComponentOf_supp_eq hS.2 hv
      have hmem : G.connectedComponentMk v ∈ {C : G.ConnectedComponent | C.supp.ncard = j} := by
        change (G.connectedComponentMk v).supp.ncard = j
        rw [hsupp, Set.ncard_coe_finset, hS.1]
      refine ⟨⟨G.connectedComponentMk v, hmem⟩, ?_⟩
      apply Subtype.ext
      ext u
      simp [hsupp]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr heq]

end KClusterSubgraph

end Papers.arxiv_2310_00350
