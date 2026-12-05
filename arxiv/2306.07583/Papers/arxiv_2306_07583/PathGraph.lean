module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Fleischhacker, Kasper Green Larsen,
   Maciej Obremski, Mark Simkin, "Invertible Bloom Lookup Tables with Less Memory and
   Randomness", arXiv:2306.07583, https://arxiv.org/abs/2306.07583, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2024.54. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum

/-!
# Path-Forest Graphs and Enumeration (Section 3)

This module defines the pair-list graphs and path forests from Section 3 (`sec:hashing`,
`main.tex:253-317`) of Fleischhacker, Larsen, Obremski, and Simkin (`arXiv:2306.07583`), and
proves their structural properties and exact path-forest enumeration bound.

## Main definitions

* `Papers.arxiv_2306_07583.OrderedPair`, `StrictPair`: ordered pairs `(i, j)` (`i ≠ j`) and
  canonical strict pairs `(i, j)` (`i < j`) on `Fin n`.
* `Papers.arxiv_2306_07583.pairGraph`, `strictPairGraph`: undirected simple graphs induced by
  an `r`-tuple of pairs.
* `Papers.arxiv_2306_07583.IsPathForest`, `nonIsolated`, `nonSingletonComps`, `pathForests`,
  `pathListSet`, `strictPathListSet`: path forests and pair-list classes `𝒢^r_{q, c}`.

## Main results

* `Papers.arxiv_2306_07583.card_edgeFinset_add_nonSingletonComps`: Euler's formula on
  non-isolated vertices of an acyclic graph.
* `Papers.arxiv_2306_07583.card_edgeConst_eq`: functions on `nonIsolated G` constant on edges
  biject with `nonSingletonComps G → Y`.
* `Papers.arxiv_2306_07583.card_pathForests_mul_le`: exact path-forest enumeration bound
  `|(pathForests n q c)| * (c! * 2 ^ c) ≤ n ^ q * (q - c - 1).choose (c - 1)`.
-/

public section

namespace Papers.arxiv_2306_07583

open Finset SimpleGraph

/-- An ordered pair of distinct indices in `Fin n`. -/
abbrev OrderedPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- A canonically oriented pair `(i, j)` in `Fin n` with `i < j`. -/
abbrev StrictPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The undirected simple graph on `Fin n` induced by a list of `r` ordered pairs. -/
def pairGraph {n r : ℕ} (L : Fin r → OrderedPair n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ t : Fin r, e = s((L t).1.1, (L t).1.2)}

/-- The undirected simple graph on `Fin n` induced by a list of `r` strict pairs `i < j`. -/
def strictPairGraph {n r : ℕ} (L : Fin r → StrictPair n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ t : Fin r, e = s((L t).1.1, (L t).1.2)}

/-- The degree of a vertex `v` in a simple graph on `Fin n`, via classical decidability. -/
noncomputable def vertDeg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin n => G.Adj v w).card

/-- A simple graph on `Fin n` is a *path forest* if it is acyclic and every vertex has degree at
most `2` (equivalently, every connected component is a path). -/
def IsPathForest {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.IsAcyclic ∧ ∀ v : Fin n, vertDeg G v ≤ 2

/-- The finset of non-isolated vertices (vertices with degree at least `1`) in `G`. -/
noncomputable def nonIsolated {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => 0 < vertDeg G v

/-- The finset of non-singleton connected components of `G` (components containing a vertex of
positive degree). -/
noncomputable def nonSingletonComps {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset G.ConnectedComponent := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  exact Finset.univ.filter fun K => ∃ v : Fin n, v ∈ K.supp ∧ 0 < vertDeg G v

/-- The finset `𝒢^r_{q, c}` of ordered lists of `r` ordered pairs `(i, j)` (`i ≠ j`) whose
induced graph is a path forest with `q` non-isolated vertices and `c` non-singleton connected
components (`main.tex:253-270`). -/
noncomputable def pathListSet (n r q c : ℕ) : Finset (Fin r → OrderedPair n) := by
  classical
  exact Finset.univ.filter fun L =>
    IsPathForest (pairGraph L) ∧
      (nonIsolated (pairGraph L)).card = q ∧
      (nonSingletonComps (pairGraph L)).card = c

/-- The finset of ordered lists of `r` strict pairs `(i, j)` (`i < j`) whose induced graph is a
path forest with `q` non-isolated vertices and `c` non-singleton connected components. -/
noncomputable def strictPathListSet (n r q c : ℕ) : Finset (Fin r → StrictPair n) := by
  classical
  exact Finset.univ.filter fun L =>
    IsPathForest (strictPairGraph L) ∧
      (nonIsolated (strictPairGraph L)).card = q ∧
      (nonSingletonComps (strictPairGraph L)).card = c

/-- The finset of path forests on `Fin n` with `q` non-isolated vertices and `c` non-singleton
connected components. -/
noncomputable def pathForests (n q c : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G =>
    IsPathForest G ∧ (nonIsolated G).card = q ∧ (nonSingletonComps G).card = c

/-! ### Basic graph properties of path forests and pair graphs -/

/-- `vertDeg G v` agrees with `G.degree v` when adjacency is decidable. -/
theorem vertDeg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [DecidableRel G.Adj] : vertDeg G v = G.degree v := by
  classical
  simp only [vertDeg, SimpleGraph.degree]
  congr 1
  ext w
  simp [mem_neighborFinset]

/-- Characterization of `IsPathForest G`. -/
theorem isPathForest_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsPathForest G ↔ G.IsAcyclic ∧ ∀ v : Fin n, vertDeg G v ≤ 2 :=
  Iff.rfl

/-- Membership characterization for `pathListSet n r q c`. -/
theorem mem_pathListSet_iff {n r q c : ℕ} (L : Fin r → OrderedPair n) :
    L ∈ pathListSet n r q c ↔
      IsPathForest (pairGraph L) ∧
        (nonIsolated (pairGraph L)).card = q ∧
        (nonSingletonComps (pairGraph L)).card = c := by
  classical
  simp [pathListSet]

/-- Membership characterization for `strictPathListSet n r q c`. -/
theorem mem_strictPathListSet_iff {n r q c : ℕ} (L : Fin r → StrictPair n) :
    L ∈ strictPathListSet n r q c ↔
      IsPathForest (strictPairGraph L) ∧
        (nonIsolated (strictPairGraph L)).card = q ∧
        (nonSingletonComps (strictPairGraph L)).card = c := by
  classical
  simp [strictPathListSet]

/-- Membership characterization for `pathForests n q c`. -/
theorem mem_pathForests_iff {n q c : ℕ} (G : SimpleGraph (Fin n)) :
    G ∈ pathForests n q c ↔
      IsPathForest G ∧ (nonIsolated G).card = q ∧ (nonSingletonComps G).card = c := by
  classical
  simp [pathForests]

/-- Adjacency characterization for `pairGraph L`. -/
theorem pairGraph_adj {n r : ℕ} (L : Fin r → OrderedPair n) (u v : Fin n) :
    (pairGraph L).Adj u v ↔
      ∃ t : Fin r, ((L t).1.1 = u ∧ (L t).1.2 = v) ∨ ((L t).1.1 = v ∧ (L t).1.2 = u) := by
  simp only [pairGraph, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.eq, Sym2.rel_iff',
    Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t, ht⟩, _⟩
    exact ⟨t, by tauto⟩
  · rintro ⟨t, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨⟨t, Or.inl ⟨rfl, rfl⟩⟩, (L t).2⟩
    · exact ⟨⟨t, Or.inr ⟨rfl, rfl⟩⟩, (L t).2.symm⟩

/-- Adjacency characterization for `strictPairGraph L`. -/
theorem strictPairGraph_adj {n r : ℕ} (L : Fin r → StrictPair n) (u v : Fin n) :
    (strictPairGraph L).Adj u v ↔
      ∃ t : Fin r, ((L t).1.1 = u ∧ (L t).1.2 = v) ∨ ((L t).1.1 = v ∧ (L t).1.2 = u) := by
  simp only [strictPairGraph, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.eq, Sym2.rel_iff',
    Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t, ht⟩, _⟩
    exact ⟨t, by tauto⟩
  · rintro ⟨t, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨⟨t, Or.inl ⟨rfl, rfl⟩⟩, (L t).2.ne⟩
    · exact ⟨⟨t, Or.inr ⟨rfl, rfl⟩⟩, (L t).2.ne'⟩

/-- Edge-set characterization for `pairGraph L`. -/
theorem mem_edgeSet_pairGraph {n r : ℕ} (L : Fin r → OrderedPair n) (e : Sym2 (Fin n)) :
    e ∈ (pairGraph L).edgeSet ↔ ∃ t : Fin r, e = s((L t).1.1, (L t).1.2) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeSet, pairGraph_adj, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨t, h⟩; exact ⟨t, by tauto⟩
    · rintro ⟨t, h⟩; exact ⟨t, by tauto⟩

/-- Edge-set characterization for `strictPairGraph L`. -/
theorem mem_edgeSet_strictPairGraph {n r : ℕ} (L : Fin r → StrictPair n) (e : Sym2 (Fin n)) :
    e ∈ (strictPairGraph L).edgeSet ↔ ∃ t : Fin r, e = s((L t).1.1, (L t).1.2) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeSet, strictPairGraph_adj, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨t, h⟩; exact ⟨t, by tauto⟩
    · rintro ⟨t, h⟩; exact ⟨t, by tauto⟩

/-- A vertex belongs to `nonIsolated G` iff it has at least one neighbor in `G`. -/
theorem mem_nonIsolated_iff {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ nonIsolated G ↔ ∃ w : Fin n, G.Adj v w := by
  classical
  simp only [nonIsolated, vertDeg, mem_filter, mem_univ, true_and, Finset.card_pos]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨w, (mem_filter.mp hw).2⟩
  · rintro ⟨w, hw⟩; exact ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩

/-- A component belongs to `nonSingletonComps G` iff it contains a vertex with a neighbor. -/
theorem mem_nonSingletonComps_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (K : G.ConnectedComponent) :
    K ∈ nonSingletonComps G ↔ ∃ v : Fin n, v ∈ K.supp ∧ ∃ w : Fin n, G.Adj v w := by
  classical
  unfold nonSingletonComps
  simp only [mem_filter, mem_univ, true_and]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have h : 0 < vertDeg G v ↔ v ∈ nonIsolated G := by simp [nonIsolated]
  rw [h, mem_nonIsolated_iff]

/-- Every vertex in a non-singleton connected component is non-isolated. -/
theorem mem_nonIsolated_of_mem_nonSingletonComps {n : ℕ} (G : SimpleGraph (Fin n))
    {K : G.ConnectedComponent} (hK : K ∈ nonSingletonComps G) {v : Fin n} (hv : v ∈ K.supp) :
    v ∈ nonIsolated G := by
  obtain ⟨u, hu, w, huw⟩ := (mem_nonSingletonComps_iff G K).mp hK
  rw [mem_nonIsolated_iff]
  by_cases hvu : v = u
  · exact ⟨w, hvu ▸ huw⟩
  · have hreach : G.Reachable v u := ConnectedComponent.exact (by
      rw [ConnectedComponent.mem_supp_iff] at hv hu
      exact hv.trans hu.symm)
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact absurd rfl hvu
    | cons hadj _ => exact ⟨_, hadj⟩

/-- A connected component is not in `nonSingletonComps G` iff it is a singleton of an isolated
vertex. -/
theorem not_mem_nonSingletonComps_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (K : G.ConnectedComponent) :
    K ∉ nonSingletonComps G ↔ ∃! v : Fin n, v ∈ K.supp ∧ v ∉ nonIsolated G := by
  classical
  constructor
  · intro hK
    obtain ⟨v, hv⟩ := K.nonempty_supp
    have hv_iso : v ∉ nonIsolated G := fun hvi =>
      hK ((mem_nonSingletonComps_iff G K).mpr ⟨v, hv, (mem_nonIsolated_iff G v).mp hvi⟩)
    refine ⟨v, ⟨hv, hv_iso⟩, ?_⟩
    rintro w ⟨hw, _⟩
    have hreach : G.Reachable v w := ConnectedComponent.exact (by
      rw [ConnectedComponent.mem_supp_iff] at hv hw
      exact hv.trans hw.symm)
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd ((mem_nonIsolated_iff G v).mpr ⟨_, hadj⟩) hv_iso
  · rintro ⟨v, ⟨hv, hv_iso⟩, _⟩ hK
    exact hv_iso (mem_nonIsolated_of_mem_nonSingletonComps G hK hv)

/-- For any finite acyclic graph `G` on `Fin n`, the number of edges plus the number of
non-singleton connected components equals the number of non-isolated vertices. -/
theorem card_edgeFinset_add_nonSingletonComps {n : ℕ} (G : SimpleGraph (Fin n))
    (hacyc : G.IsAcyclic) [Fintype G.edgeSet] :
    G.edgeFinset.card + (nonSingletonComps G).card = (nonIsolated G).card := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  have heuler := hacyc.ncard_edgeSet_add_card_connectedComponent
  rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin] at heuler
  have hedge : G.edgeSet.toFinset.card = G.edgeFinset.card := by
    congr 1
  rw [hedge] at heuler
  have hcomp_split :
      Fintype.card G.ConnectedComponent =
        (nonSingletonComps G).card + (Finset.univ \ nonSingletonComps G).card := by
    rw [← Finset.card_univ, ← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), add_comm]
  have hiso_bij :
      (Finset.univ \ nonSingletonComps G).card = (Finset.univ \ nonIsolated G).card := by
    refine Finset.card_bij (fun K _ => K.nonempty_supp.some) ?_ ?_ ?_
    · intro K hK
      simp only [mem_sdiff, mem_univ, true_and] at hK ⊢
      intro hv
      exact hK ((mem_nonSingletonComps_iff G K).mpr
        ⟨K.nonempty_supp.some, K.nonempty_supp.some_mem, (mem_nonIsolated_iff G _).mp hv⟩)
    · intro K₁ _ K₂ _ hEq
      have h1 := K₁.nonempty_supp.some_mem
      have h2 := K₂.nonempty_supp.some_mem
      rw [ConnectedComponent.mem_supp_iff] at h1 h2
      rw [← h1, hEq, h2]
    · intro v hv
      simp only [mem_sdiff, mem_univ, true_and] at hv
      have hself : v ∈ (G.connectedComponentMk v).supp := by
        rw [ConnectedComponent.mem_supp_iff]
      have hnot : G.connectedComponentMk v ∉ nonSingletonComps G := fun hK =>
        hv (mem_nonIsolated_of_mem_nonSingletonComps G hK hself)
      refine ⟨G.connectedComponentMk v, by simp [hnot], ?_⟩
      obtain ⟨u, ⟨_, _⟩, huniq⟩ := (not_mem_nonSingletonComps_iff G _).mp hnot
      have h1 := huniq v ⟨hself, hv⟩
      have h2 := huniq (G.connectedComponentMk v).nonempty_supp.some
        ⟨(G.connectedComponentMk v).nonempty_supp.some_mem, fun hni =>
          hnot ((mem_nonSingletonComps_iff G _).mpr
            ⟨_, (G.connectedComponentMk v).nonempty_supp.some_mem,
              (mem_nonIsolated_iff G _).mp hni⟩)⟩
      exact h2.trans h1.symm
  have hvis_split :
      n = (nonIsolated G).card + (Finset.univ \ nonIsolated G).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (nonIsolated G))
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  omega

/-- Every non-singleton connected component has at least `2` vertices, so
`2 * (nonSingletonComps G).card ≤ (nonIsolated G).card`. -/
theorem two_mul_nonSingletonComps_le_nonIsolated {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * (nonSingletonComps G).card ≤ (nonIsolated G).card := by
  classical
  have hpart : (nonIsolated G).card =
      ∑ K ∈ nonSingletonComps G, (Finset.univ.filter fun v : Fin n => v ∈ K.supp).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · intro hv
        have hself : v ∈ (G.connectedComponentMk v).supp := by
          rw [ConnectedComponent.mem_supp_iff]
        exact ⟨G.connectedComponentMk v,
          (mem_nonSingletonComps_iff G _).mpr ⟨v, hself, (mem_nonIsolated_iff G v).mp hv⟩, hself⟩
      · rintro ⟨K, hK, hvK⟩
        exact mem_nonIsolated_of_mem_nonSingletonComps G hK hvK
    · intro K₁ _ K₂ _ hne
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      simp only [mem_filter, mem_univ, true_and, ConnectedComponent.mem_supp_iff] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
  rw [hpart]
  calc 2 * (nonSingletonComps G).card
      = ∑ _K ∈ nonSingletonComps G, 2 := by simp [mul_comm]
    _ ≤ ∑ K ∈ nonSingletonComps G, (Finset.univ.filter fun v : Fin n => v ∈ K.supp).card := by
        refine Finset.sum_le_sum fun K hK => ?_
        obtain ⟨v, hv, w, hvw⟩ := (mem_nonSingletonComps_iff G K).mp hK
        have hw : w ∈ K.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hv ⊢
          rw [← hv]
          exact ConnectedComponent.sound hvw.symm.reachable
        have hsub : ({v, w} : Finset (Fin n)) ⊆ Finset.univ.filter (fun u => u ∈ K.supp) := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          simp only [mem_filter, mem_univ, true_and]
          rcases hu with rfl | rfl <;> assumption
        calc 2 = ({v, w} : Finset (Fin n)).card := (Finset.card_pair hvw.ne).symm
          _ ≤ (Finset.univ.filter fun u : Fin n => u ∈ K.supp).card := Finset.card_le_card hsub

/-- A graph induced by `r` strict pairs has at most `r` undirected edges. -/
theorem card_edgeFinset_strictPairGraph_le {n r : ℕ} (L : Fin r → StrictPair n)
    [Fintype (strictPairGraph L).edgeSet] :
    (strictPairGraph L).edgeFinset.card ≤ r := by
  classical
  have hsub : (strictPairGraph L).edgeFinset ⊆
      Finset.univ.image (fun t : Fin r => s((L t).1.1, (L t).1.2)) := by
    intro e he
    rw [mem_edgeFinset, mem_edgeSet_strictPairGraph] at he
    obtain ⟨t, rfl⟩ := he
    exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- A graph induced by `r` strict pairs has at most `2 * r` non-isolated vertices. -/
theorem card_nonIsolated_strictPairGraph_le {n r : ℕ} (L : Fin r → StrictPair n) :
    (nonIsolated (strictPairGraph L)).card ≤ 2 * r := by
  classical
  have hsub : nonIsolated (strictPairGraph L) ⊆
      Finset.univ.image (fun t : Fin r => (L t).1.1) ∪
      Finset.univ.image (fun t : Fin r => (L t).1.2) := by
    intro v hv
    obtain ⟨w, hvw⟩ := (mem_nonIsolated_iff _ v).mp hv
    obtain ⟨t, (⟨rfl, _⟩ | ⟨_, rfl⟩)⟩ := (strictPairGraph_adj L v w).mp hvw
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  calc (nonIsolated (strictPairGraph L)).card
      ≤ (Finset.univ.image (fun t : Fin r => (L t).1.1) ∪
          Finset.univ.image (fun t : Fin r => (L t).1.2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (fun t : Fin r => (L t).1.1)).card +
          (Finset.univ.image (fun t : Fin r => (L t).1.2)).card := Finset.card_union_le _ _
    _ ≤ r + r := add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
    _ = 2 * r := by omega

/-- Any non-empty list of strict pairs has at least `2` non-isolated vertices. -/
theorem card_nonIsolated_pos_of_pos {n r : ℕ} (hr : 0 < r) (L : Fin r → StrictPair n) :
    2 ≤ (nonIsolated (strictPairGraph L)).card := by
  classical
  let t0 : Fin r := ⟨0, hr⟩
  have hadj : (strictPairGraph L).Adj (L t0).1.1 (L t0).1.2 :=
    (strictPairGraph_adj L _ _).mpr ⟨t0, Or.inl ⟨rfl, rfl⟩⟩
  have hsub : ({(L t0).1.1, (L t0).1.2} : Finset (Fin n)) ⊆ nonIsolated (strictPairGraph L) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (mem_nonIsolated_iff _ _).mpr ⟨_, hadj⟩
    · exact (mem_nonIsolated_iff _ _).mpr ⟨_, hadj.symm⟩
  calc 2 = ({(L t0).1.1, (L t0).1.2} : Finset (Fin n)).card := (Finset.card_pair hadj.ne).symm
    _ ≤ (nonIsolated (strictPairGraph L)).card := Finset.card_le_card hsub

/-- Any non-empty list of strict pairs has at least `1` non-singleton connected component. -/
theorem card_nonSingletonComps_pos_of_pos {n r : ℕ} (hr : 0 < r) (L : Fin r → StrictPair n) :
    1 ≤ (nonSingletonComps (strictPairGraph L)).card := by
  classical
  let t0 : Fin r := ⟨0, hr⟩
  have hadj : (strictPairGraph L).Adj (L t0).1.1 (L t0).1.2 :=
    (strictPairGraph_adj L _ _).mpr ⟨t0, Or.inl ⟨rfl, rfl⟩⟩
  have hself : (L t0).1.1 ∈ ((strictPairGraph L).connectedComponentMk (L t0).1.1).supp := by
    rw [ConnectedComponent.mem_supp_iff]
  exact Finset.card_pos.mpr ⟨(strictPairGraph L).connectedComponentMk (L t0).1.1,
    (mem_nonSingletonComps_iff _ _).mpr ⟨(L t0).1.1, hself, _, hadj⟩⟩

/-- The number of functions `f : nonIsolated G → Y` that are constant across every edge of `G`
equals `(Fintype.card Y) ^ (nonSingletonComps G).card`. -/
theorem card_edgeConst_eq {n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.filter fun f : nonIsolated G → Y =>
      ∀ (u v : nonIsolated G), G.Adj u.1 v.1 → f u = f v).card =
      Fintype.card Y ^ (nonSingletonComps G).card := by
  classical
  have hcomp_mem (u : nonIsolated G) : G.connectedComponentMk u.1 ∈ nonSingletonComps G := by
    have hself : u.1 ∈ (G.connectedComponentMk u.1).supp := by
      rw [ConnectedComponent.mem_supp_iff]
    exact (mem_nonSingletonComps_iff G _).mpr ⟨u.1, hself, (mem_nonIsolated_iff G u.1).mp u.2⟩
  let Φ : (nonSingletonComps G → Y) → (nonIsolated G → Y) :=
    fun g u => g ⟨G.connectedComponentMk u.1, hcomp_mem u⟩
  have hcard_dom :
      (Finset.univ : Finset (nonSingletonComps G → Y)).card =
        Fintype.card Y ^ (nonSingletonComps G).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  rw [← hcard_dom]
  symm
  refine Finset.card_bij (fun g _ => Φ g) ?_ ?_ ?_
  · intro g _
    simp only [mem_filter, mem_univ, true_and]
    intro u v huv
    dsimp only [Φ]
    congr 1
    exact Subtype.ext (ConnectedComponent.sound huv.reachable)
  · intro g₁ _ g₂ _ hEq
    funext ⟨K, hK⟩
    obtain ⟨v, hv⟩ := K.nonempty_supp
    have hv_ni : v ∈ nonIsolated G := mem_nonIsolated_of_mem_nonSingletonComps G hK hv
    have hval := congrFun hEq ⟨v, hv_ni⟩
    dsimp only [Φ] at hval
    have hKeq : G.connectedComponentMk v = K := by
      rwa [ConnectedComponent.mem_supp_iff] at hv
    simpa [hKeq] using hval
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    have hwalk_eq : ∀ {a b : Fin n} (p : G.Walk a b)
        (ha : a ∈ nonIsolated G) (hb : b ∈ nonIsolated G), f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro ha hb; rfl
      | @cons a b c hab p ih =>
        intro ha hc
        have hb : b ∈ nonIsolated G := (mem_nonIsolated_iff G b).mpr ⟨a, hab.symm⟩
        exact (hf ⟨a, ha⟩ ⟨b, hb⟩ hab).trans (ih hb hc)
    let g : nonSingletonComps G → Y := fun K =>
      f ⟨K.1.nonempty_supp.some,
        mem_nonIsolated_of_mem_nonSingletonComps G K.2 K.1.nonempty_supp.some_mem⟩
    refine ⟨g, Finset.mem_univ g, ?_⟩
    funext u
    dsimp only [Φ, g]
    have hreach : G.Reachable (G.connectedComponentMk u.1).nonempty_supp.some u.1 := by
      apply ConnectedComponent.exact
      have h1 := (G.connectedComponentMk u.1).nonempty_supp.some_mem
      rwa [ConnectedComponent.mem_supp_iff] at h1
    obtain ⟨p⟩ := hreach
    exact hwalk_eq p _ u.2

/-! ### Exact path decomposition of a path forest and enumeration of `pathForests` -/

section PathForestEnum

private lemma exists_two_leaves_of_pathForest {n : ℕ} {G : SimpleGraph (Fin n)}
    (hpf : IsPathForest G) {K : G.ConnectedComponent} (hK : K ∈ nonSingletonComps G) :
    ∃ u v : Fin n, u ∈ K.supp ∧ v ∈ K.supp ∧ u ≠ v ∧ vertDeg G u = 1 ∧ vertDeg G v = 1 := by
  classical
  have htree : K.toSimpleGraph.IsTree := hpf.1.isTree_connectedComponent K
  obtain ⟨a, ha, b, hab⟩ := (mem_nonSingletonComps_iff G K).mp hK
  have hb : b ∈ K.supp := by
    rw [ConnectedComponent.mem_supp_iff] at ha ⊢
    rw [← ha]
    exact ConnectedComponent.sound hab.symm.reachable
  have : Nontrivial K.supp := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨u, v, huv, hdu, hdv⟩ := htree.exists_ne_and_degree_eq_one
  have hdeg_eq (x : K.supp) : K.toSimpleGraph.degree x = vertDeg G x.1 := by
    rw [vertDeg_eq_degree]
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hw
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwK : w ∈ K.supp := by
        have hxK := x.2
        rw [ConnectedComponent.mem_supp_iff] at hxK ⊢
        rw [← hxK]
        exact ConnectedComponent.sound hw.symm.reachable
      exact ⟨⟨w, hwK⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩
  exact ⟨u.1, v.1, u.2, v.2, fun h => huv (Subtype.ext h), (hdeg_eq u).symm.trans hdu,
    (hdeg_eq v).symm.trans hdv⟩

private lemma walk_snd_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : ¬ p.Nil) : p.snd ∈ p.support := by
  cases p with
  | nil => exact absurd Walk.Nil.nil h
  | cons _ q => simp [Walk.snd]

private lemma walk_penultimate_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : ¬ p.Nil) : p.penultimate ∈ p.support := by
  have hrev : ¬ p.reverse.Nil := by simpa using h
  have h1 := walk_snd_mem_support p.reverse hrev
  simpa only [Walk.snd_reverse, Walk.support_reverse, List.mem_reverse] using h1

private lemma walk_exists_leave {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u x : V} (q : G.Walk u x) (hu : u ∈ S) (hx : x ∉ S) :
    ∃ a b : V, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction q with
  | nil => exact absurd hu hx
  | @cons a b c hab q' ih =>
    by_cases hb : b ∈ S
    · exact ih hb hx
    · exact ⟨a, b, hu, hb, hab⟩

private lemma path_covers_component {n : ℕ} {G : SimpleGraph (Fin n)} (hpf : IsPathForest G)
    {K : G.ConnectedComponent} {u v : Fin n}
    (hu : u ∈ K.supp) (hv : v ∈ K.supp) (huv : u ≠ v)
    (hdu : vertDeg G u = 1) (hdv : vertDeg G v = 1) :
    ∃ p : G.Walk u v, p.IsPath ∧
      (∀ x : Fin n, x ∈ p.support ↔ x ∈ K.supp) ∧
      (∀ x y : Fin n, x ∈ K.supp → (G.Adj x y ↔ s(x, y) ∈ p.edges)) := by
  classical
  have hreach : G.Reachable u v := ConnectedComponent.exact (by
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact hu.trans hv.symm)
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hmem_supp : ∀ x : Fin n, x ∈ p.support ↔ x ∈ K.supp := by
    intro x
    constructor
    · intro hx
      rw [ConnectedComponent.mem_supp_iff] at hu ⊢
      rw [← hu]
      exact ConnectedComponent.sound ((p.takeUntil x hx).reachable.symm)
    · intro hx
      by_contra hxnot
      have hux : G.Reachable u x := ConnectedComponent.exact (by
        rw [ConnectedComponent.mem_supp_iff] at hu hx
        exact hu.trans hx.symm)
      obtain ⟨q, _⟩ := hux.exists_isPath
      obtain ⟨a, b, ha, hb, hab⟩ := walk_exists_leave {z | z ∈ p.support} q
        p.start_mem_support hxnot
      by_cases hau : a = u
      · subst hau
        have hnil : ¬ p.Nil := Walk.not_nil_of_ne huv
        have hsnd_adj : G.Adj a p.snd := p.adj_snd hnil
        have hsnd_mem : p.snd ∈ p.support := walk_snd_mem_support p hnil
        have hne : b ≠ p.snd := fun h => hb (h ▸ hsnd_mem)
        have h2 : ({b, p.snd} : Finset (Fin n)) ⊆ G.neighborFinset a := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          simp only [mem_neighborFinset]
          rcases hz with rfl | rfl <;> assumption
        have hcard := Finset.card_le_card h2
        rw [Finset.card_pair hne, ← SimpleGraph.degree, ← vertDeg_eq_degree, hdu] at hcard
        omega
      · by_cases hav : a = v
        · subst hav
          have hnil : ¬ p.Nil := Walk.not_nil_of_ne huv
          have hpen_adj : G.Adj a p.penultimate := (p.adj_penultimate hnil).symm
          have hpen_mem : p.penultimate ∈ p.support := walk_penultimate_mem_support p hnil
          have hne : b ≠ p.penultimate := fun h => hb (h ▸ hpen_mem)
          have h2 : ({b, p.penultimate} : Finset (Fin n)) ⊆ G.neighborFinset a := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            simp only [mem_neighborFinset]
            rcases hz with rfl | rfl <;> assumption
          have hcard := Finset.card_le_card h2
          rw [Finset.card_pair hne, ← SimpleGraph.degree, ← vertDeg_eq_degree, hdv] at hcard
          omega
        · obtain ⟨p₁, p₂, _, _, happ⟩ := hp.mem_support_iff_exists_append.mp ha
          have hnil₁ : ¬ p₁.Nil := Walk.not_nil_of_ne (Ne.symm hau)
          have hnil₂ : ¬ p₂.Nil := Walk.not_nil_of_ne hav
          let w₁ := p₁.penultimate
          let w₂ := p₂.snd
          have hw₁_adj : G.Adj a w₁ := (p₁.adj_penultimate hnil₁).symm
          have hw₂_adj : G.Adj a w₂ := p₂.adj_snd hnil₂
          have hw₁_p₁ : w₁ ∈ p₁.support := walk_penultimate_mem_support p₁ hnil₁
          have hw₂_tail : w₂ ∈ p₂.support.tail := by
            cases p₂ with
            | nil => exact absurd Walk.Nil.nil hnil₂
            | cons _ q => simp [w₂]
          have hw₁_mem : w₁ ∈ p.support := by
            rw [happ, Walk.support_append]
            exact List.mem_append_left _ hw₁_p₁
          have hw₂_mem : w₂ ∈ p.support := by
            rw [happ, Walk.support_append]
            exact List.mem_append_right _ hw₂_tail
          have hbw₁ : b ≠ w₁ := fun h => hb (h ▸ hw₁_mem)
          have hbw₂ : b ≠ w₂ := fun h => hb (h ▸ hw₂_mem)
          have hw₁₂ : w₁ ≠ w₂ := by
            intro heq
            have hnodup := hp.support_nodup
            rw [happ, Walk.support_append] at hnodup
            exact List.disjoint_of_nodup_append hnodup hw₁_p₁ (heq ▸ hw₂_tail)
          have h3 : ({b, w₁, w₂} : Finset (Fin n)) ⊆ G.neighborFinset a := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            simp only [mem_neighborFinset]
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard := Finset.card_le_card h3
          rw [Finset.card_insert_of_notMem (by simp [hbw₁, hbw₂]),
            Finset.card_pair hw₁₂, ← SimpleGraph.degree, ← vertDeg_eq_degree] at hcard
          have hle2 := hpf.2 a
          omega
  refine ⟨p, hp, hmem_supp, ?_⟩
  intro x y hxK
  constructor
  · intro hxy
    have hx : x ∈ p.support := (hmem_supp x).mpr hxK
    have hyK : y ∈ K.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hxK ⊢
      rw [← hxK]
      exact ConnectedComponent.sound hxy.symm.reachable
    have hy : y ∈ p.support := (hmem_supp y).mpr hyK
    obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := hp.mem_support_iff_exists_append.mp hx
    by_cases hy₂ : y ∈ p₂.support
    · have hsub := hpf.1.subsingleton_path x y |>.elim ⟨_, hp₂.takeUntil hy₂⟩ (.singleton hxy)
      have hedge : s(x, y) ∈ (p₂.takeUntil y hy₂).edges := by
        rw [Subtype.mk.inj hsub]
        simp
      rw [happ, Walk.edges_append]
      exact List.mem_append_right _ (Walk.edges_takeUntil_subset_edges p₂ hy₂ hedge)
    · have hy₁ : y ∈ p₁.support := by
        rw [happ, Walk.support_append] at hy
        rcases List.mem_append.mp hy with h1 | h2
        · exact h1
        · exact absurd (List.mem_of_mem_tail h2) hy₂
      have hsub := hpf.1.subsingleton_path y x |>.elim ⟨_, hp₁.dropUntil hy₁⟩ (.singleton hxy.symm)
      have hedge : s(y, x) ∈ (p₁.dropUntil y hy₁).edges := by
        rw [Subtype.mk.inj hsub]
        simp
      rw [happ, Walk.edges_append, Sym2.eq_swap]
      exact List.mem_append_left _ (Walk.edges_dropUntil_subset_edges p₁ hy₁ hedge)
  · intro he
    exact p.adj_of_mem_edges he

private lemma walk_zipWith_support_eq_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v),
      p.support.zipWith (fun a b => s(a, b)) p.support.tail = p.edges
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    rw [Walk.support_cons, Walk.edges_cons, List.tail_cons]
    cases q with
    | nil => rfl
    | cons _ _ =>
      have ih := walk_zipWith_support_eq_edges (Walk.cons ‹_› ‹_›)
      simp only [Walk.support_cons, List.tail_cons, List.zipWith_cons_cons] at ih ⊢
      exact congrArg (s(_, _) :: ·) ih

private lemma mem_zipWith_reverse {V : Type*} (l : List V) (e : Sym2 V) :
    e ∈ l.reverse.zipWith (fun a b => s(a, b)) l.reverse.tail ↔
      e ∈ l.zipWith (fun a b => s(a, b)) l.tail := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have htail_app : ∀ (u : List V) (x : V) (hu : u ≠ []),
          ((u ++ [x]).zipWith (fun p q => s(p, q)) (u ++ [x]).tail) =
          (u.zipWith (fun p q => s(p, q)) u.tail) ++ [s(u.getLast hu, x)] := by
        intro u
        induction u with
        | nil => intro _ h; exact absurd rfl h
        | cons y u' ihu =>
          intro x _
          cases u' with
          | nil => simp
          | cons z u'' =>
            simp only [List.cons_append, List.tail_cons, List.zipWith_cons_cons,
              List.getLast_cons (List.cons_ne_nil z u'')]
            exact congrArg (s(y, z) :: ·) (ihu x (List.cons_ne_nil z u''))
      have hne : (b :: t').reverse ≠ [] := by simp
      rw [List.reverse_cons, htail_app _ a hne, List.mem_append, List.mem_singleton, ih]
      simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons,
        List.getLast_reverse, List.head_cons, Sym2.eq_swap (a := b) (b := a)]
      tauto

private noncomputable def compEndpoints {n : ℕ} {G : SimpleGraph (Fin n)} (hpf : IsPathForest G)
    {K : G.ConnectedComponent} (hK : K ∈ nonSingletonComps G) : Fin n × Fin n :=
  let h := exists_two_leaves_of_pathForest hpf hK
  let u := h.choose
  let v := h.choose_spec.choose
  if u < v then (u, v) else (v, u)

private lemma compEndpoints_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hpf : IsPathForest G)
    {K : G.ConnectedComponent} (hK : K ∈ nonSingletonComps G) :
    let e := compEndpoints hpf hK
    e.1 ∈ K.supp ∧ e.2 ∈ K.supp ∧ e.1 < e.2 ∧ vertDeg G e.1 = 1 ∧ vertDeg G e.2 = 1 := by
  dsimp only [compEndpoints]
  generalize_proofs h
  set u := h.choose
  set v := h.choose_spec.choose
  obtain ⟨hu, hv, huv, hdu, hdv⟩ := h.choose_spec.choose_spec
  split_ifs with hlt
  · exact ⟨hu, hv, hlt, hdu, hdv⟩
  · exact ⟨hv, hu, lt_of_le_of_ne (not_lt.mp hlt) huv.symm, hdv, hdu⟩

private noncomputable def compPathList {n : ℕ} {G : SimpleGraph (Fin n)} (hpf : IsPathForest G)
    {K : G.ConnectedComponent} (hK : K ∈ nonSingletonComps G) (b : Bool) : List (Fin n) :=
  let h := compEndpoints_spec hpf hK
  let p := (path_covers_component hpf h.1 h.2.1 h.2.2.1.ne h.2.2.2.1 h.2.2.2.2).choose
  if b then p.support.reverse else p.support

private lemma compPathList_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hpf : IsPathForest G)
    {K : G.ConnectedComponent} (hK : K ∈ nonSingletonComps G) (b : Bool) :
    let l := compPathList hpf hK b
    l.Nodup ∧ 2 ≤ l.length ∧
      (∀ x : Fin n, x ∈ l ↔ x ∈ K.supp) ∧
      (∀ x y : Fin n, x ∈ K.supp →
        (G.Adj x y ↔ s(x, y) ∈ l.zipWith (fun a b => s(a, b)) l.tail)) ∧
      (l.head? = some (if b then (compEndpoints hpf hK).2 else (compEndpoints hpf hK).1)) := by
  dsimp only [compPathList]
  generalize_proofs hcov
  set p := hcov.choose
  obtain ⟨hp, hsupp, hedge⟩ := hcov.choose_spec
  have hep := compEndpoints_spec hpf hK
  have hlen : 2 ≤ p.support.length := by
    rw [Walk.length_support]
    have hpos : 0 < p.length := by
      have hne : ¬ p.Nil := Walk.not_nil_of_ne hep.2.2.1.ne
      exact Walk.not_nil_iff_lt_length.mp hne
    omega
  have hzip_eq : p.support.zipWith (fun a b => s(a, b)) p.support.tail = p.edges :=
    walk_zipWith_support_eq_edges p
  have hhead : p.support.head? = some (compEndpoints hpf hK).1 := by
    rw [List.head?_eq_some_head (Walk.support_ne_nil p), Walk.head_support]
  have hgetLast : p.support.getLast? = some (compEndpoints hpf hK).2 := by
    rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil p), Walk.getLast_support]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hp.support_nodup, hlen, hsupp, fun x y hx => by rw [hzip_eq]; exact hedge x y hx, hhead⟩
  · simp only [↓reduceIte]
    refine ⟨List.nodup_reverse.mpr hp.support_nodup, by simpa using hlen,
      fun x => by simp only [List.mem_reverse]; exact hsupp x,
      fun x y hx => by rw [mem_zipWith_reverse, hzip_eq]; exact hedge x y hx, ?_⟩
    rw [List.head?_reverse, hgetLast]

private def splitByLengths {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | k :: ks, l => l.take k :: splitByLengths ks (l.drop k)

private lemma splitByLengths_flatten {α : Type*} (ls : List (List α)) :
    splitByLengths (ls.map List.length) ls.flatten = ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.map_cons, List.flatten_cons, splitByLengths,
      List.take_left, List.drop_left, ih]

private lemma sum_sub_one_eq {q c : ℕ} (lens : Fin c → ℕ) (hge : ∀ i, 2 ≤ lens i)
    (hsum : ∑ i : Fin c, lens i = q) :
    ∑ i : Fin c, (lens i - 1) = q - c := by
  have hadd : (∑ i : Fin c, (lens i - 1)) + ∑ _i : Fin c, 1 = ∑ i : Fin c, lens i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := hge i; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    hsum] at hadd
  omega

private def lengthsToBreaks {q c : ℕ} (lens : Fin c → ℕ) (hge : ∀ i, 2 ≤ lens i)
    (hsum : ∑ i : Fin c, lens i = q) : Finset (Fin (q - c - 1)) :=
  (Finset.univ : Finset (Fin (c - 1))).image fun j =>
    ⟨(∑ i : Fin c with i.1 ≤ j.1, (lens i - 1)) - 1, by
      have hsum' : ∑ i : Fin c, (lens i - 1) = q - c := sum_sub_one_eq lens hge hsum
      have hcpos : 1 ≤ c := by have := j.2; omega
      let last : Fin c := ⟨c - 1, by omega⟩
      have hlast_not : last ∉ Finset.univ.filter (fun i : Fin c => i.1 ≤ j.1) := by
        simp only [mem_filter, mem_univ, true_and, last]
        have := j.2; omega
      have hsub : insert last (Finset.univ.filter fun i : Fin c => i.1 ≤ j.1) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin c => lens i - 1) hsub
      rw [Finset.sum_insert hlast_not, hsum'] at hle
      have hlast_ge : 1 ≤ lens last - 1 := by have := hge last; omega
      have hj0 : 1 ≤ ∑ i : Fin c with i.1 ≤ j.1, (lens i - 1) := by
        have hmem : (⟨0, by omega⟩ : Fin c) ∈
            Finset.univ.filter (fun i : Fin c => i.1 ≤ j.1) := by simp
        have h0le := Finset.single_le_sum (f := fun i : Fin c => lens i - 1)
          (fun _ _ => Nat.zero_le _) hmem
        have := hge ⟨0, by omega⟩
        omega
      omega⟩

private lemma prefix_sum_strictMono {c : ℕ} (lens : Fin c → ℕ) (hge : ∀ i, 2 ≤ lens i) :
    StrictMono (fun j : Fin (c - 1) => (∑ i : Fin c with i.1 ≤ j.1, (lens i - 1)) - 1) := by
  intro j₁ j₂ hlt
  have hcpos : 1 ≤ c := by have := j₂.2; omega
  have hpos : 1 ≤ ∑ i : Fin c with i.1 ≤ j₁.1, (lens i - 1) := by
    have hmem : (⟨0, by omega⟩ : Fin c) ∈
        Finset.univ.filter (fun i : Fin c => i.1 ≤ j₁.1) := by simp
    have := Finset.single_le_sum (f := fun i : Fin c => lens i - 1)
      (fun _ _ => Nat.zero_le _) hmem
    have := hge ⟨0, by omega⟩
    omega
  have hssub : (Finset.univ.filter fun i : Fin c => i.1 ≤ j₁.1) ⊆
      (Finset.univ.filter fun i : Fin c => i.1 ≤ j₂.1) := fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega
  have hmem : (⟨j₂.1, by omega⟩ : Fin c) ∈
      (Finset.univ.filter fun i : Fin c => i.1 ≤ j₂.1) \
      (Finset.univ.filter fun i : Fin c => i.1 ≤ j₁.1) := by
    simp only [mem_sdiff, mem_filter, mem_univ, true_and]; omega
  have hsplit := Finset.sum_sdiff hssub (f := fun i : Fin c => lens i - 1)
  have hpos_diff : 0 < ∑ i ∈ (Finset.univ.filter fun i : Fin c => i.1 ≤ j₂.1) \
      (Finset.univ.filter fun i : Fin c => i.1 ≤ j₁.1), (lens i - 1) := by
    have := Finset.single_le_sum (f := fun i : Fin c => lens i - 1)
      (fun _ _ => Nat.zero_le _) hmem
    have := hge ⟨j₂.1, by omega⟩
    omega
  dsimp only
  omega

private lemma lengthsToBreaks_card {q c : ℕ} (lens : Fin c → ℕ) (hge : ∀ i, 2 ≤ lens i)
    (hsum : ∑ i : Fin c, lens i = q) :
    (lengthsToBreaks lens hge hsum).card = c - 1 := by
  unfold lengthsToBreaks
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ hEq
    exact (prefix_sum_strictMono lens hge).injective (congrArg Fin.val hEq)

private lemma lengthsToBreaks_inj {q c : ℕ} (lens₁ lens₂ : Fin c → ℕ)
    (hge₁ : ∀ i, 2 ≤ lens₁ i) (hge₂ : ∀ i, 2 ≤ lens₂ i)
    (hsum₁ : ∑ i : Fin c, lens₁ i = q) (hsum₂ : ∑ i : Fin c, lens₂ i = q)
    (hEq : lengthsToBreaks lens₁ hge₁ hsum₁ = lengthsToBreaks lens₂ hge₂ hsum₂) :
    lens₁ = lens₂ := by
  let f₁ (j : Fin (c - 1)) : ℕ := (∑ i : Fin c with i.1 ≤ j.1, (lens₁ i - 1)) - 1
  let f₂ (j : Fin (c - 1)) : ℕ := (∑ i : Fin c with i.1 ≤ j.1, (lens₂ i - 1)) - 1
  have himg : (Finset.univ : Finset (Fin (c - 1))).image f₁ =
      (Finset.univ : Finset (Fin (c - 1))).image f₂ := by
    ext x
    have hx := Finset.ext_iff.mp (congrArg (Finset.image Fin.val) hEq) x
    simpa [lengthsToBreaks, f₁, f₂, Finset.mem_image] using hx
  have hf_eq : ∀ j : Fin (c - 1), f₁ j = f₂ j := by
    have hcard_lt (f : Fin (c - 1) → ℕ) (hf : StrictMono f) (j : Fin (c - 1)) :
        (((Finset.univ : Finset (Fin (c - 1))).image f).filter (· < f j)).card = j.1 := by
      have : ((Finset.univ : Finset (Fin (c - 1))).image f).filter (· < f j) =
          (Finset.univ.filter (fun k : Fin (c - 1) => k < j)).image f := by
        ext x
        simp only [mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hlt⟩
          exact ⟨k, hf.lt_iff_lt.mp hlt, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨k, rfl⟩, hf hk⟩
      rw [this, Finset.card_image_of_injective _ hf.injective]
      have hIio : (Finset.univ.filter fun k : Fin (c - 1) => k < j) = Finset.Iio j := by
        ext k; simp
      rw [hIio, Fin.card_Iio]
    intro j
    have hmem : f₁ j ∈ (Finset.univ : Finset (Fin (c - 1))).image f₂ := by
      rw [← himg]; exact Finset.mem_image_of_mem f₁ (Finset.mem_univ j)
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
    have hc1 := hcard_lt f₁ (prefix_sum_strictMono lens₁ hge₁) j
    have hc2 := hcard_lt f₂ (prefix_sum_strictMono lens₂ hge₂) j'
    rw [himg, ← hj'] at hc1
    have hj_eq : j' = j := Fin.ext (hc2.symm.trans hc1)
    rw [← hj', hj_eq]
  have hprefix (j : Fin (c - 1)) :
      ∑ i : Fin c with i.1 ≤ j.1, (lens₁ i - 1) =
      ∑ i : Fin c with i.1 ≤ j.1, (lens₂ i - 1) := by
    have h1 := hf_eq j
    dsimp only [f₁, f₂] at h1
    have hcpos : 1 ≤ c := by have := j.2; omega
    have hp1 : 1 ≤ ∑ i : Fin c with i.1 ≤ j.1, (lens₁ i - 1) := by
      have hmem : (⟨0, by omega⟩ : Fin c) ∈
          Finset.univ.filter (fun i : Fin c => i.1 ≤ j.1) := by simp
      have := Finset.single_le_sum (f := fun i : Fin c => lens₁ i - 1)
        (fun _ _ => Nat.zero_le _) hmem
      have := hge₁ ⟨0, by omega⟩; omega
    have hp2 : 1 ≤ ∑ i : Fin c with i.1 ≤ j.1, (lens₂ i - 1) := by
      have hmem : (⟨0, by omega⟩ : Fin c) ∈
          Finset.univ.filter (fun i : Fin c => i.1 ≤ j.1) := by simp
      have := Finset.single_le_sum (f := fun i : Fin c => lens₂ i - 1)
        (fun _ _ => Nat.zero_le _) hmem
      have := hge₂ ⟨0, by omega⟩; omega
    omega
  have hprefix_all (k : ℕ) (hk : k < c) :
      ∑ i : Fin c with i.1 ≤ k, (lens₁ i - 1) =
      ∑ i : Fin c with i.1 ≤ k, (lens₂ i - 1) := by
    by_cases hlast : k < c - 1
    · exact hprefix ⟨k, hlast⟩
    · have hfilter : (Finset.univ.filter fun i : Fin c => i.1 ≤ k) = Finset.univ := by
        ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
      rw [hfilter, sum_sub_one_eq lens₁ hge₁ hsum₁, sum_sub_one_eq lens₂ hge₂ hsum₂]
  funext i
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hfilt : (Finset.univ.filter fun x : Fin c => x.1 ≤ 0) = {i} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
    have h0 := hprefix_all 0 (by omega)
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h0
    have := hge₁ i; have := hge₂ i; omega
  · have hsplit (lens : Fin c → ℕ) :
        ∑ x : Fin c with x.1 ≤ i.1, (lens x - 1) =
        (∑ x : Fin c with x.1 ≤ i.1 - 1, (lens x - 1)) + (lens i - 1) := by
      have hfilt : (Finset.univ.filter fun x : Fin c => x.1 ≤ i.1) =
          insert i (Finset.univ.filter fun x : Fin c => x.1 ≤ i.1 - 1) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp only [mem_filter, mem_univ, true_and]; omega),
        add_comm]
    have hhi := hprefix_all i.1 i.2
    have hlo := hprefix_all (i.1 - 1) (by omega)
    rw [hsplit lens₁, hsplit lens₂, hlo] at hhi
    have := hge₁ i; have := hge₂ i; omega

private lemma mem_of_mem_zipWith {V : Type*} (u v : V) (l : List V)
    (h : s(u, v) ∈ l.zipWith (fun a b => s(a, b)) l.tail) : u ∈ l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t' =>
      simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons,
        Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at h
      rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest)

private lemma list_sum_ofFn {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- **Exact path-forest enumeration bound**: the number of path forests on `Fin n` with `q`
non-isolated vertices and `c` non-singleton connected components satisfies
`|(pathForests n q c)| * (c! * 2 ^ c) ≤ n ^ q * (q - c - 1).choose (c - 1)`. -/
theorem card_pathForests_mul_le {n q c : ℕ} (hc : 1 ≤ c) (h2c : 2 * c ≤ q) :
    (pathForests n q c).card * (c.factorial * 2 ^ c) ≤ n ^ q * (q - c - 1).choose (c - 1) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hempty : pathForests 0 q c = ∅ := by
      ext G
      simp only [pathForests, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h
      have hle : (nonIsolated G).card ≤ 0 := by simpa using Finset.card_le_univ (nonIsolated G)
      omega
    simp [hempty]
  let dom := (pathForests n q c) ×ˢ
    ((Finset.univ : Finset (Equiv.Perm (Fin c))) ×ˢ (Finset.univ : Finset (Fin c → Bool)))
  let cod := (Finset.univ : Finset (Fin q → Fin n)) ×ˢ
    Finset.powersetCard (c - 1) (Finset.univ : Finset (Fin (q - c - 1)))
  have hdom_card : dom.card = (pathForests n q c).card * (c.factorial * 2 ^ c) := by
    simp [dom, Finset.card_product, Fintype.card_perm, Fintype.card_fin]
  have hcod_card : cod.card = n ^ q * (q - c - 1).choose (c - 1) := by
    simp [cod, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin]
  rw [← hdom_card, ← hcod_card]
  let compEquiv (G : SimpleGraph (Fin n)) (hcard : (nonSingletonComps G).card = c) :
      Fin c ≃ nonSingletonComps G :=
    ((nonSingletonComps G).equivFin.trans (finCongr hcard)).symm
  have hsum_lens (G : SimpleGraph (Fin n)) (hpf : IsPathForest G)
      (hq : (nonIsolated G).card = q) (hcard : (nonSingletonComps G).card = c)
      (π : Equiv.Perm (Fin c)) (o : Fin c → Bool) :
      ∑ i : Fin c, (compPathList hpf ((compEquiv G hcard) (π i)).2 (o i)).length = q := by
    let e := compEquiv G hcard
    have hlen_card (i : Fin c) : (compPathList hpf (e (π i)).2 (o i)).length =
        (Finset.univ.filter fun v : Fin n => v ∈ (e (π i)).1.supp).card := by
      have hspec := compPathList_spec hpf (e (π i)).2 (o i)
      rw [← List.toFinset_card_of_nodup hspec.1]
      congr 1; ext v
      simp only [List.mem_toFinset, mem_filter, mem_univ, true_and]
      exact hspec.2.2.1 v
    simp_rw [hlen_card]
    rw [← Finset.card_biUnion]
    · rw [← hq]
      congr 1; ext v
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨i, hv⟩
        exact mem_nonIsolated_of_mem_nonSingletonComps G (e (π i)).2 hv
      · intro hv
        have hself : v ∈ (G.connectedComponentMk v).supp := by
          rw [ConnectedComponent.mem_supp_iff]
        let K : nonSingletonComps G := ⟨G.connectedComponentMk v,
          (mem_nonSingletonComps_iff G _).mpr ⟨v, hself, (mem_nonIsolated_iff G v).mp hv⟩⟩
        refine ⟨π.symm (e.symm K), ?_⟩
        simp [K, hself]
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun v hvi hvj => ?_
      simp only [mem_filter, mem_univ, true_and, ConnectedComponent.mem_supp_iff] at hvi hvj
      have hKeq : (e (π i)).1 = (e (π j)).1 := hvi.symm.trans hvj
      exact hij (π.injective (e.injective (Subtype.ext hKeq)))
  let encode : SimpleGraph (Fin n) × Equiv.Perm (Fin c) × (Fin c → Bool) →
      (Fin q → Fin n) × Finset (Fin (q - c - 1)) := fun ⟨G, π, o⟩ =>
    if hG : G ∈ pathForests n q c then
      let hmem : IsPathForest G ∧ (nonIsolated G).card = q ∧ (nonSingletonComps G).card = c := by
        simpa [pathForests] using hG
      let e := compEquiv G hmem.2.2
      let ls : Fin c → List (Fin n) := fun i => compPathList hmem.1 (e (π i)).2 (o i)
      let lens : Fin c → ℕ := fun i => (ls i).length
      have hge : ∀ i, 2 ≤ lens i := fun i => (compPathList_spec hmem.1 (e (π i)).2 (o i)).2.1
      have hsum : ∑ i : Fin c, lens i = q := hsum_lens G hmem.1 hmem.2.1 hmem.2.2 π o
      let flat : List (Fin n) := (List.ofFn ls).flatten
      have hflat_len : flat.length = q := by
        simp only [flat, List.length_flatten, List.map_ofFn, Function.comp_def, list_sum_ofFn]
        exact hsum
      (fun idx : Fin q => flat.get (idx.cast hflat_len.symm),
        lengthsToBreaks lens hge hsum)
    else
      (fun _ => ⟨0, Nat.pos_of_ne_zero hn⟩, ∅)
  refine Finset.card_le_card_of_injOn encode ?_ ?_
  · rintro ⟨G, π, o⟩ hmem
    have hG : G ∈ pathForests n q c := (Finset.mem_product.mp hmem).1
    simp only [Finset.mem_coe, cod, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, encode, dite_eq_left hG]
    exact ⟨Finset.subset_univ _, lengthsToBreaks_card _ _ _⟩
  · rintro ⟨G₁, π₁, o₁⟩ hmem₁ ⟨G₂, π₂, o₂⟩ hmem₂ hEq
    have hG₁ : G₁ ∈ pathForests n q c := (Finset.mem_product.mp hmem₁).1
    have hG₂ : G₂ ∈ pathForests n q c := (Finset.mem_product.mp hmem₂).1
    have hm₁ : IsPathForest G₁ ∧ (nonIsolated G₁).card = q ∧
        (nonSingletonComps G₁).card = c := by simpa [pathForests] using hG₁
    have hm₂ : IsPathForest G₂ ∧ (nonIsolated G₂).card = q ∧
        (nonSingletonComps G₂).card = c := by simpa [pathForests] using hG₂
    simp only [encode, dite_eq_left hG₁, dite_eq_left hG₂, Prod.mk.injEq] at hEq
    rcases hEq with ⟨hseq, hbrk⟩
    set e₁ := compEquiv G₁ hm₁.2.2
    set e₂ := compEquiv G₂ hm₂.2.2
    set ls₁ : Fin c → List (Fin n) := fun i => compPathList hm₁.1 (e₁ (π₁ i)).2 (o₁ i)
    set ls₂ : Fin c → List (Fin n) := fun i => compPathList hm₂.1 (e₂ (π₂ i)).2 (o₂ i)
    have hlen_eq : (fun i : Fin c => (ls₁ i).length) = (fun i : Fin c => (ls₂ i).length) :=
      lengthsToBreaks_inj _ _ _ _ _ _ hbrk
    have h1len : (List.ofFn ls₁).flatten.length = q := by
      simp only [List.length_flatten, List.map_ofFn, Function.comp_def, list_sum_ofFn]
      exact hsum_lens G₁ hm₁.1 hm₁.2.1 hm₁.2.2 π₁ o₁
    have h2len : (List.ofFn ls₂).flatten.length = q := by
      simp only [List.length_flatten, List.map_ofFn, Function.comp_def, list_sum_ofFn]
      exact hsum_lens G₂ hm₂.1 hm₂.2.1 hm₂.2.2 π₂ o₂
    have hflat_eq : (List.ofFn ls₁).flatten = (List.ofFn ls₂).flatten := by
      refine List.ext_get (h1len.trans h2len.symm) fun idx h1 h2 => ?_
      have hfun := congrFun hseq ⟨idx, h1len ▸ h1⟩
      simpa using hfun
    have hofFn_eq : List.ofFn ls₁ = List.ofFn ls₂ := by
      have hmap_len : (List.ofFn ls₁).map List.length = (List.ofFn ls₂).map List.length := by
        simp only [List.map_ofFn, Function.comp_def]
        exact congrArg List.ofFn hlen_eq
      rw [← splitByLengths_flatten (List.ofFn ls₁), ← splitByLengths_flatten (List.ofFn ls₂),
        hmap_len, hflat_eq]
    have hls_eq : ∀ i : Fin c, ls₁ i = ls₂ i := fun i => by
      have := congrArg (fun l => l[i.1]?) hofFn_eq
      simpa using this
    have hGeq : G₁ = G₂ := by
      ext u v
      have hadj_iff (G : SimpleGraph (Fin n)) (hpf : IsPathForest G)
          (hcard : (nonSingletonComps G).card = c) (π : Equiv.Perm (Fin c)) (o : Fin c → Bool) :
          G.Adj u v ↔ ∃ i : Fin c,
            let l := compPathList hpf ((compEquiv G hcard) (π i)).2 (o i)
            s(u, v) ∈ l.zipWith (fun a b => s(a, b)) l.tail := by
        constructor
        · intro huv
          have hself : u ∈ (G.connectedComponentMk u).supp := by
            rw [ConnectedComponent.mem_supp_iff]
          let K : nonSingletonComps G := ⟨G.connectedComponentMk u,
            (mem_nonSingletonComps_iff G _).mpr ⟨u, hself, v, huv⟩⟩
          let i := π.symm ((compEquiv G hcard).symm K)
          refine ⟨i, ?_⟩
          have hi : (compEquiv G hcard) (π i) = K := by simp [i]
          have hspec := compPathList_spec hpf ((compEquiv G hcard) (π i)).2 (o i)
          have huK : u ∈ ((compEquiv G hcard) (π i)).1.supp := by rw [hi]; exact hself
          exact (hspec.2.2.2.1 u v huK).mp huv
        · rintro ⟨i, hi⟩
          have hspec := compPathList_spec hpf ((compEquiv G hcard) (π i)).2 (o i)
          have hu_mem : u ∈ compPathList hpf ((compEquiv G hcard) (π i)).2 (o i) :=
            mem_of_mem_zipWith u v _ hi
          have huK : u ∈ ((compEquiv G hcard) (π i)).1.supp := (hspec.2.2.1 u).mp hu_mem
          exact (hspec.2.2.2.1 u v huK).mpr hi
      rw [hadj_iff G₁ hm₁.1 hm₁.2.2 π₁ o₁, hadj_iff G₂ hm₂.1 hm₂.2.2 π₂ o₂]
      refine exists_congr fun i => ?_
      have hli := hls_eq i
      dsimp only [ls₁, ls₂, e₁, e₂] at hli
      dsimp only
      rw [hli]
    subst hGeq
    have hπeq : π₁ = π₂ := by
      ext i
      have hspec₁ := compPathList_spec hm₁.1 (e₁ (π₁ i)).2 (o₁ i)
      have hspec₂ := compPathList_spec hm₁.1 (e₁ (π₂ i)).2 (o₂ i)
      have hhead₁ := hspec₁.2.2.2.2
      have hhead₂ := hspec₂.2.2.2.2
      have hli := hls_eq i
      dsimp only [ls₁, ls₂] at hli
      rw [hli] at hhead₁
      have hx_eq :
          (if o₁ i then (compEndpoints hm₁.1 (e₁ (π₁ i)).2).2
            else (compEndpoints hm₁.1 (e₁ (π₁ i)).2).1) =
          (if o₂ i then (compEndpoints hm₁.1 (e₁ (π₂ i)).2).2
            else (compEndpoints hm₁.1 (e₁ (π₂ i)).2).1) :=
        Option.some.inj (hhead₁.symm.trans hhead₂)
      have hm_ep₁ : (if o₁ i then (compEndpoints hm₁.1 (e₁ (π₁ i)).2).2
          else (compEndpoints hm₁.1 (e₁ (π₁ i)).2).1) ∈ (e₁ (π₁ i)).1.supp := by
        have h := compEndpoints_spec hm₁.1 (e₁ (π₁ i)).2
        cases o₁ i <;> simp [h.1, h.2.1]
      have hm_ep₂ : (if o₂ i then (compEndpoints hm₁.1 (e₁ (π₂ i)).2).2
          else (compEndpoints hm₁.1 (e₁ (π₂ i)).2).1) ∈ (e₁ (π₂ i)).1.supp := by
        have h := compEndpoints_spec hm₁.1 (e₁ (π₂ i)).2
        cases o₂ i <;> simp [h.1, h.2.1]
      rw [hx_eq, ConnectedComponent.mem_supp_iff] at hm_ep₁
      rw [ConnectedComponent.mem_supp_iff] at hm_ep₂
      have hKeq : e₁ (π₁ i) = e₁ (π₂ i) := Subtype.ext (hm_ep₁.symm.trans hm_ep₂)
      exact congrArg Fin.val (e₁.injective hKeq)
    subst hπeq
    have hoeq : o₁ = o₂ := by
      funext i
      have hspec₁ := compPathList_spec hm₁.1 (e₁ (π₁ i)).2 (o₁ i)
      have hspec₂ := compPathList_spec hm₁.1 (e₁ (π₁ i)).2 (o₂ i)
      have hhead₁ := hspec₁.2.2.2.2
      have hhead₂ := hspec₂.2.2.2.2
      have hli := hls_eq i
      dsimp only [ls₁, ls₂] at hli
      rw [hli] at hhead₁
      have hx_eq := Option.some.inj (hhead₁.symm.trans hhead₂)
      have hlt := (compEndpoints_spec hm₁.1 (e₁ (π₁ i)).2).2.2.1
      cases ho₁ : o₁ i <;> cases ho₂ : o₂ i
      · rfl
      · simp only [ho₁, ho₂, Bool.false_eq_true, ↓reduceIte] at hx_eq
        exact absurd hx_eq hlt.ne
      · simp only [ho₁, ho₂, Bool.false_eq_true, ↓reduceIte] at hx_eq
        exact absurd hx_eq hlt.ne'
      · rfl
    subst hoeq
    rfl

end PathForestEnum

end Papers.arxiv_2306_07583
