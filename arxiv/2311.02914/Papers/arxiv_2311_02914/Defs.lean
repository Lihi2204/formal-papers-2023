module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Algebra.BigOperators.Fin

/-!
# Foundational Definitions and Structural Lemmas for Squares of 2-Degenerate Graphs

Foundational definitions, graph operations, degeneracy orderings, and extremal invariants for
bounding $\omega(G^2)$ (`G.graphPower 2`) on $2$-degenerate graphs $G$ with $\Delta(G) \le D$:
`squareCliqueThreshold` ($D_0 = 3{,}292{,}872$), `deleteEdgesOutside`, `IsLaterDegeneracyOrdering`,
tight edge and square-clique bounds, `IsConsecutiveInOrder`, `IsNiceWithOrder`, `IsNice`,
`maxSquareCliqueNum` ($f(D)$), and `firstIndexIn`.

## Main declarations

- `squareCliqueThreshold`, `squareCliqueThreshold_eq`, `squareCliqueThreshold_pos`,
  `graphPower_two_adj_iff`, `isClique_graphPower_two_of_isIndepSet_iff`, `deleteEdgesOutside`,
  `isClique_graphPower_two_deleteEdgesOutside_iff`
- `laterNeighborFinset`, `IsLaterDegeneracyOrdering`,
  `isLaterDegeneracyOrdering_iff_isDegeneracyOrdering_rev`,
  `isDegenerate_iff_exists_isLaterDegeneracyOrdering`,
  `card_edgeFinset_eq_sum_card_laterNeighborFinset`,
  `card_edgeFinset_le_two_mul_sub_three`, `card_edgeFinset_induce_le_two_mul_sub_three`,
  `card_edgeFinset_le_two_mul_sub_four_of_isBipartite`,
  `isClique_card_le_three_mul_sub_one`, `cliqueNum_graphPower_two_le_three_mul_sub_one`
- `IsConsecutiveInOrder`, `IsNiceWithOrder`, `IsNice`, `iso_isNice_iff`, `maxSquareCliqueNum`,
  `cliqueNum_graphPower_two_le_maxSquareCliqueNum`, `maxSquareCliqueNum_le_three_mul_sub_one`,
  `exists_graph_attaining_maxSquareCliqueNum`, `firstIndexIn`,
  `exists_isLaterDegeneracyOrdering_max_firstIndex`,
  `exists_earlier_neighbor_in_of_max_firstIndex`

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`:
`\label{thm:Main}`, `\label{claim:clique}`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### 1. Threshold Constant -/

/-- The degree threshold $D_0 = 6 \cdot (331 \cdot 2 + 10 \binom{331}{2} + 2000)$ above which every
$2$-degenerate graph $G$ with $\Delta(G) \le D$ satisfies $\omega(G^2) \le \frac{5}{2} D$. -/
def squareCliqueThreshold : ℕ := 6 * (331 * 2 + 10 * Nat.choose 331 2 + 2000)
theorem squareCliqueThreshold_def :
    squareCliqueThreshold = 6 * (331 * 2 + 10 * Nat.choose 331 2 + 2000) := by rfl

/-- Numerical evaluation of `squareCliqueThreshold`: $D_0 = 3{,}292{,}872$. -/
theorem squareCliqueThreshold_eq : squareCliqueThreshold = 3292872 := by
  rw [squareCliqueThreshold_def]
  exact (congrArg (fun x ↦ 6 * (331 * 2 + 10 * x + 2000)) (Nat.choose_two_right 331)).trans
    (by norm_num)

/-- Positivity of `squareCliqueThreshold`. -/
theorem squareCliqueThreshold_pos : 0 < squareCliqueThreshold := by
  rw [squareCliqueThreshold_eq]; omega

/-! ### 2. Graph Square and Edge Deletion Outside a Subset -/

section GraphSquareAndDeletion
variable {V : Type*}

/-- Two vertices $u, v$ are adjacent in `G.graphPower 2` if and only if they are distinct and
either adjacent in $G$ or joined by a common neighbor $w$ in $G$. -/
theorem graphPower_two_adj_iff {G : SimpleGraph V} {u v : V} :
    (G.graphPower 2).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) := by
  rw [graphPower_adj]
  refine and_congr_right fun hne ↦ ⟨fun hed ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed)
    have hlen : p.length ≤ 2 := Nat.cast_le.mp (hp ▸ hed)
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ hw q =>
      cases q with
      | nil => exact Or.inl hw
      | @cons _ _ _ hz r =>
        cases r with
        | nil => exact Or.inr ⟨w, hw, hz⟩
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  · rintro (hadj | ⟨w, huw, hwv⟩)
    · exact (Walk.cons hadj Walk.nil).edist_le.trans (by norm_num)
    · exact (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le

/-- If $S$ is an independent set in $G$, then $S$ is a clique in `G.graphPower 2` if and only if
every pair of distinct vertices in $S$ has a common neighbor in $G$. -/
theorem isClique_graphPower_two_of_isIndepSet_iff {G : SimpleGraph V} {S : Set V}
    (hInd : G.IsIndepSet S) :
    (G.graphPower 2).IsClique S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v :=
  ⟨fun hcl _ hu _ hv hne ↦
      (graphPower_two_adj_iff.mp (hcl hu hv hne)).2.resolve_left (hInd hu hv hne),
    fun h _ hu _ hv hne ↦ graphPower_two_adj_iff.mpr ⟨hne, Or.inr (h hu hv hne)⟩⟩

/-- The spanning subgraph of $G$ obtained by deleting every edge whose endpoints both lie outside
$S$ (retaining only edges with at least one endpoint in $S$). -/
def deleteEdgesOutside (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩
theorem deleteEdgesOutside_def (G : SimpleGraph V) (S : Set V) :
    (deleteEdgesOutside G S).Adj = fun u v ↦ G.Adj u v ∧ (u ∈ S ∨ v ∈ S) := by rfl
@[simp, grind =] theorem deleteEdgesOutside_adj {G : SimpleGraph V} {S : Set V} {u v : V} :
    (deleteEdgesOutside G S).Adj u v ↔ G.Adj u v ∧ (u ∈ S ∨ v ∈ S) := by rfl

/-- `deleteEdgesOutside G S` is a spanning subgraph of `G`. -/
theorem deleteEdgesOutside_le {G : SimpleGraph V} {S : Set V} : deleteEdgesOutside G S ≤ G := by
  intro _ _ h; exact (deleteEdgesOutside_adj.mp h).1

/-- The complement $S^c$ is an independent set in `deleteEdgesOutside G S`. -/
theorem isIndepSet_compl_deleteEdgesOutside {G : SimpleGraph V} {S : Set V} :
    (deleteEdgesOutside G S).IsIndepSet Sᶜ := by
  intro _ hu _ hv _ hadj; exact (deleteEdgesOutside_adj.mp hadj).2.elim hu hv

/-- Every vertex $u \in S$ has the same neighbor set in `deleteEdgesOutside G S` as in $G$. -/
theorem neighborSet_deleteEdgesOutside_of_mem {G : SimpleGraph V} {S : Set V} {u : V}
    (hu : u ∈ S) : (deleteEdgesOutside G S).neighborSet u = G.neighborSet u := by ext v; simp [hu]

/-- For every vertex $v \in V$, deleting edges outside $S$ preserves its neighbors inside $S$. -/
theorem neighborSet_deleteEdgesOutside_inter {G : SimpleGraph V} {S : Set V} (v : V) :
    (deleteEdgesOutside G S).neighborSet v ∩ S = G.neighborSet v ∩ S := by
  ext w; simp only [Set.mem_inter_iff, mem_neighborSet, deleteEdgesOutside_adj]; tauto

/-- Deleting edges outside $S$ preserves adjacency in the graph square between vertices in $S$. -/
theorem graphPower_two_deleteEdgesOutside_adj_iff_of_mem {G : SimpleGraph V} {S : Set V}
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    ((deleteEdgesOutside G S).graphPower 2).Adj u v ↔ (G.graphPower 2).Adj u v := by
  refine ⟨fun h ↦ graphPower_mono deleteEdgesOutside_le le_rfl h, fun h ↦ ?_⟩
  rcases graphPower_two_adj_iff.mp h with ⟨hne, hadj | ⟨w, huw, hwv⟩⟩
  · exact graphPower_two_adj_iff.mpr ⟨hne, Or.inl (deleteEdgesOutside_adj.mpr ⟨hadj, Or.inl hu⟩)⟩
  · exact graphPower_two_adj_iff.mpr ⟨hne, Or.inr ⟨w,
      deleteEdgesOutside_adj.mpr ⟨huw, Or.inl hu⟩,
      deleteEdgesOutside_adj.mpr ⟨hwv, Or.inr hv⟩⟩⟩

/-- Deleting edges outside $S$ preserves whether $S$ is a clique in the graph square. -/
theorem isClique_graphPower_two_deleteEdgesOutside_iff {G : SimpleGraph V} {S : Set V} :
    ((deleteEdgesOutside G S).graphPower 2).IsClique S ↔ (G.graphPower 2).IsClique S :=
  ⟨fun h _ hu _ hv hne ↦
      (graphPower_two_deleteEdgesOutside_adj_iff_of_mem hu hv).mp (h hu hv hne),
    fun h _ hu _ hv hne ↦
      (graphPower_two_deleteEdgesOutside_adj_iff_of_mem hu hv).mpr (h hu hv hne)⟩

/-- Deleting edges outside $S$ does not increase vertex degrees. -/
theorem deleteEdgesOutside_degree_le [Fintype V] {G : SimpleGraph V} {S : Set V}
    [DecidableRel G.Adj] [DecidableRel (deleteEdgesOutside G S).Adj] (v : V) :
    (deleteEdgesOutside G S).degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw ↦ by
    rw [mem_neighborFinset] at hw ⊢; exact deleteEdgesOutside_le hw

/-- Deleting edges outside $S$ does not increase the maximum degree. -/
theorem deleteEdgesOutside_maxDegree_le [Fintype V] {G : SimpleGraph V} {S : Set V}
    [DecidableRel G.Adj] [DecidableRel (deleteEdgesOutside G S).Adj] :
    (deleteEdgesOutside G S).maxDegree ≤ G.maxDegree :=
  (deleteEdgesOutside G S).maxDegree_le_of_forall_degree_le G.maxDegree fun v ↦
    (deleteEdgesOutside_degree_le v).trans (G.degree_le_maxDegree v)

end GraphSquareAndDeletion

/-! ### 3. Later-Degeneracy Orderings and Edge / Clique Bounds -/

section LaterDegeneracy
variable {V : Type*}

/-- The finset of indices `j > i` whose vertex `ord j` is adjacent in `G` to `ord i`. -/
def laterNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ i < j ∧ G.Adj (ord i) (ord j)
theorem laterNeighborFinset_def {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    laterNeighborFinset G ord i = Finset.univ.filter fun j ↦ i < j ∧ G.Adj (ord i) (ord j) := by
  rfl
@[simp, grind =] theorem mem_laterNeighborFinset {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {i j : Fin n} :
    j ∈ laterNeighborFinset G ord i ↔ i < j ∧ G.Adj (ord i) (ord j) := by
  simp [laterNeighborFinset]

private lemma card_laterNeighborFinset_eq_ncard {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : #(laterNeighborFinset G ord i) =
      ({j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} : Set (Fin n)).ncard := by
  have h : (laterNeighborFinset G ord i : Set (Fin n)) =
    {j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} := by ext j; simp
  rw [← h, Set.ncard_coe_finset]

/-- A vertex ordering `ord : Fin n ≃ V` is a *later `d`-degeneracy ordering* of `G` if every vertex
`ord i` has at most `d` neighbors `ord j` appearing later in the ordering (`i < j`). -/
def IsLaterDegeneracyOrdering (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, ({j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ d
theorem isLaterDegeneracyOrdering_def (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) :
    IsLaterDegeneracyOrdering G d ord =
      ∀ i : Fin n, ({j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ d := by
  rfl
@[simp, grind =] theorem isLaterDegeneracyOrdering_iff {G : SimpleGraph V} {d n : ℕ}
    {ord : Fin n ≃ V} : IsLaterDegeneracyOrdering G d ord ↔
      ∀ i : Fin n, ({j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ d := by
  rfl

/-- Characterization of `IsLaterDegeneracyOrdering` via `laterNeighborFinset`. -/
theorem isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {d n : ℕ} {ord : Fin n ≃ V} :
    IsLaterDegeneracyOrdering G d ord ↔ ∀ i : Fin n, #(laterNeighborFinset G ord i) ≤ d := by
  simp only [isLaterDegeneracyOrdering_iff, card_laterNeighborFinset_eq_ncard]

private lemma isDegeneracyOrdering_comp_orderIso {G : SimpleGraph V} {d m n : ℕ}
    {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) (e : Fin m ≃o Fin n) :
    G.IsDegeneracyOrdering d (e.toEquiv.trans ord) := fun i ↦ by
  rw [← Set.ncard_image_of_injective _ e.injective]
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (h (e i))
  rintro _ ⟨j, ⟨hlt, hadj⟩, rfl⟩; exact ⟨e.lt_iff_lt.mpr hlt, hadj⟩

private lemma IsLaterDegeneracyOrdering.comp_orderIso {G : SimpleGraph V} {d m n : ℕ}
    {ord : Fin n ≃ V} (h : IsLaterDegeneracyOrdering G d ord) (e : Fin m ≃o Fin n) :
    IsLaterDegeneracyOrdering G d (e.toEquiv.trans ord) := fun i ↦ by
  rw [← Set.ncard_image_of_injective _ e.injective]
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (h (e i))
  rintro _ ⟨j, ⟨hlt, hadj⟩, rfl⟩; exact ⟨e.lt_iff_lt.mpr hlt, hadj⟩

/-- `ord` is a later `d`-degeneracy ordering iff `Fin.revPerm.trans ord` is an earlier one. -/
theorem isLaterDegeneracyOrdering_iff_isDegeneracyOrdering_rev {G : SimpleGraph V} {d n : ℕ}
    {ord : Fin n ≃ V} :
    IsLaterDegeneracyOrdering G d ord ↔ G.IsDegeneracyOrdering d (Fin.revPerm.trans ord) := by
  simp only [isLaterDegeneracyOrdering_iff, isDegeneracyOrdering_iff, Equiv.trans_apply,
    Fin.revPerm_apply]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · rw [← Set.ncard_image_of_injective _ Fin.revPerm.injective]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (h i.rev)
    rintro _ ⟨j, ⟨hlt, hadj⟩, rfl⟩; exact ⟨Fin.rev_lt_rev.mpr hlt, hadj.symm⟩
  · rw [← Set.ncard_image_of_injective _ Fin.revPerm.injective]
    refine (Set.ncard_le_ncard (t := {j : Fin n | j < i.rev ∧ G.Adj (ord j.rev) (ord i.rev.rev)})
      ?_ (Set.toFinite _)).trans (h i.rev)
    rintro _ ⟨k, ⟨hlt, hadj⟩, rfl⟩
    exact ⟨Fin.rev_lt_rev.mpr hlt, by simpa [Fin.rev_rev] using hadj.symm⟩

private lemma revPerm_trans_revPerm {n : ℕ} (ord : Fin n ≃ V) :
    Fin.revPerm.trans (Fin.revPerm.trans ord) = ord := by ext i; simp

/-- `G` is `d`-degenerate iff it admits a later `d`-degeneracy ordering on `Fin (Nat.card V)`. -/
theorem isDegenerate_iff_exists_isLaterDegeneracyOrdering {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ ord : Fin (Nat.card V) ≃ V, IsLaterDegeneracyOrdering G d ord := by
  rw [isDegenerate_iff]
  exact ⟨fun ⟨ord, hord⟩ ↦ ⟨Fin.revPerm.trans ord,
      isLaterDegeneracyOrdering_iff_isDegeneracyOrdering_rev.mpr
        ((revPerm_trans_revPerm ord).symm ▸ hord)⟩,
    fun ⟨ord, hord⟩ ↦ ⟨Fin.revPerm.trans ord,
      isLaterDegeneracyOrdering_iff_isDegeneracyOrdering_rev.mp hord⟩⟩

/-- `G` is `d`-degenerate iff there exist `n` and a later `d`-degeneracy ordering on `Fin n`. -/
theorem isDegenerate_iff_exists_equiv_fin_later {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ (n : ℕ) (ord : Fin n ≃ V), IsLaterDegeneracyOrdering G d ord := by
  rw [isDegenerate_iff_exists_equiv_fin]
  exact ⟨fun ⟨n, ord, hord⟩ ↦ ⟨n, Fin.revPerm.trans ord,
      isLaterDegeneracyOrdering_iff_isDegeneracyOrdering_rev.mpr
        ((revPerm_trans_revPerm ord).symm ▸ hord)⟩,
    fun ⟨n, ord, hord⟩ ↦ ⟨n, Fin.revPerm.trans ord,
      isLaterDegeneracyOrdering_iff_isDegeneracyOrdering_rev.mp hord⟩⟩

/-- Later-degeneracy orderings are monotone in the degeneracy bound `d`. -/
theorem IsLaterDegeneracyOrdering.mono {G : SimpleGraph V} {d₁ d₂ n : ℕ} {ord : Fin n ≃ V}
    (h : IsLaterDegeneracyOrdering G d₁ ord) (hle : d₁ ≤ d₂) :
    IsLaterDegeneracyOrdering G d₂ ord := fun i ↦ (h i).trans hle

/-- Passing to a spanning subgraph preserves `IsLaterDegeneracyOrdering`. -/
theorem IsLaterDegeneracyOrdering.mono_graph {G H : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V}
    (h : IsLaterDegeneracyOrdering G d ord) (hHG : H ≤ G) :
    IsLaterDegeneracyOrdering H d ord :=
  isLaterDegeneracyOrdering_iff_isDegeneracyOrdering_rev.mpr <|
    (isLaterDegeneracyOrdering_iff_isDegeneracyOrdering_rev.mp h).mono_graph hHG

/-- Any graph admitting a later `d`-degeneracy ordering `ord : Fin n ≃ V` is `d`-degenerate. -/
theorem IsLaterDegeneracyOrdering.isDegenerate {G : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V}
    (h : IsLaterDegeneracyOrdering G d ord) : G.IsDegenerate d :=
  isDegenerate_iff_exists_equiv_fin_later.mpr ⟨n, ord, h⟩

/-- `#G.edgeFinset` equals the sum of later-neighbor counts over any ordering `ord : Fin n ≃ V`. -/
theorem card_edgeFinset_eq_sum_card_laterNeighborFinset {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (ord : Fin n ≃ V) :
    #G.edgeFinset = ∑ i : Fin n, #(laterNeighborFinset G ord i) := by
  rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset (Fin.revPerm.trans ord),
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.card_bij (fun j _ ↦ j.rev) ?_ ?_ ?_
  · intro j hj; rcases mem_earlierNeighborFinset.mp hj with ⟨hlt, hadj⟩
    exact mem_laterNeighborFinset.mpr
      ⟨by simpa using Fin.rev_lt_rev.mpr hlt, by simpa using hadj.symm⟩
  · exact fun _ _ _ _ heq ↦ Fin.rev_injective heq
  · intro k hk; rcases mem_laterNeighborFinset.mp hk with ⟨hlt, hadj⟩
    exact ⟨k.rev, mem_earlierNeighborFinset.mpr
      ⟨by simpa using Fin.rev_lt_rev.mpr hlt, by simpa using hadj.symm⟩, Fin.rev_rev k⟩

/-- Tight edge bound for $2$-degenerate graphs on $\ge 2$ vertices: $|E(G)| \le 2|V(G)| - 3$. -/
theorem card_edgeFinset_le_two_mul_sub_three [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsDegenerate 2) (hcard : 2 ≤ Fintype.card V) :
    #G.edgeFinset ≤ 2 * Fintype.card V - 3 := by
  classical
  obtain ⟨ord₀, hord₀⟩ := hG
  have hn : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  obtain ⟨m, hm⟩ : ∃ m, Nat.card V = m + 2 := ⟨Nat.card V - 2, by omega⟩
  let ord : Fin (m + 2) ≃ V := (Fin.castOrderIso hm.symm).toEquiv.trans ord₀
  have hord := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp
    (isDegeneracyOrdering_comp_orderIso hord₀ (Fin.castOrderIso hm.symm))
  rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 := G.card_earlierNeighborFinset_le ord 0
  have h1 := G.card_earlierNeighborFinset_le ord (Fin.succ 0)
  have htail : ∑ k : Fin m, #(G.earlierNeighborFinset ord k.succ.succ) ≤ 2 * m :=
    (Finset.sum_le_sum fun k _ ↦ hord k.succ.succ).trans (by simp [mul_comm])
  change #(G.earlierNeighborFinset ord 0) +
    (#(G.earlierNeighborFinset ord (Fin.succ 0)) +
      ∑ k : Fin m, #(G.earlierNeighborFinset ord k.succ.succ)) ≤ _
  have hv0 : (0 : Fin (m + 2)).val = 0 := rfl
  have hv1 : (Fin.succ (0 : Fin (m + 1))).val = 1 := rfl
  omega

/-- Every induced subgraph on $S$ ($|S| \ge 2$) of a $2$-subgraph-degenerate graph has at most
$2 |S| - 3$ edges. -/
theorem card_edgeFinset_induce_le_two_mul_sub_three {G : SimpleGraph V}
    (hG : G.IsSubgraphDegenerate 2) (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet]
    (hcard : 2 ≤ #S) : #(G.induce (S : Set V)).edgeFinset ≤ 2 * #S - 3 := by
  simpa [Fintype.card_coe] using
    card_edgeFinset_le_two_mul_sub_three (hG.induce (S : Set V)).isDegenerate
      (by simpa [Fintype.card_coe] using hcard)

/-- Tight edge bound for bipartite $2$-degenerate graphs on $\ge 3$ vertices:
$|E(G)| \le 2 |V(G)| - 4$. -/
theorem card_edgeFinset_le_two_mul_sub_four_of_isBipartite [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsDegenerate 2) (hbip : G.IsBipartite)
    (hcard : 3 ≤ Fintype.card V) : #G.edgeFinset ≤ 2 * Fintype.card V - 4 := by
  classical
  obtain ⟨ord₀, hord₀⟩ := hG
  have hn : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  obtain ⟨m, hm⟩ : ∃ m, Nat.card V = m + 3 := ⟨Nat.card V - 3, by omega⟩
  let ord : Fin (m + 3) ≃ V := (Fin.castOrderIso hm.symm).toEquiv.trans ord₀
  have hord := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp
    (isDegeneracyOrdering_comp_orderIso hord₀ (Fin.castOrderIso hm.symm))
  let i₀ : Fin (m + 3) := 0; let i₁ : Fin (m + 3) := Fin.succ 0
  let i₂ : Fin (m + 3) := Fin.succ (Fin.succ 0)
  have hi₀ : i₀.val = 0 := rfl; have hi₁ : i₁.val = 1 := rfl; have hi₂ : i₂.val = 2 := rfl
  rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : #(G.earlierNeighborFinset ord i₀) ≤ 0 := G.card_earlierNeighborFinset_le ord i₀
  have h1 : #(G.earlierNeighborFinset ord i₁) ≤ 1 := G.card_earlierNeighborFinset_le ord i₁
  have h2 : #(G.earlierNeighborFinset ord i₂) ≤ 2 := G.card_earlierNeighborFinset_le ord i₂
  have h12 : #(G.earlierNeighborFinset ord i₁) + #(G.earlierNeighborFinset ord i₂) ≤ 2 := by
    by_contra! hgt
    have hsub1 : G.earlierNeighborFinset ord i₁ ⊆ {i₀} := fun j hj ↦ by
      have hjlt : j.val < 1 := hi₁ ▸ (mem_earlierNeighborFinset.mp hj).1
      exact Finset.mem_singleton.mpr (Fin.ext (by omega))
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_singleton]; omega)
    have hadj01 := (mem_earlierNeighborFinset.mp (heq1 ▸ Finset.mem_singleton_self i₀)).2
    have hsub2 : G.earlierNeighborFinset ord i₂ ⊆ {i₀, i₁} := fun j hj ↦ by
      have hjlt : j.val < 2 := hi₂ ▸ (mem_earlierNeighborFinset.mp hj).1
      rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (hi₀ ▸ hj0)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (hi₁ ▸ hj1))))
    have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by
      have hne01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; omega
      rw [Finset.card_pair hne01]; omega)
    have hadj02 := (mem_earlierNeighborFinset.mp (heq2 ▸ Finset.mem_insert_self i₀ {i₁})).2
    have hadj12 := (mem_earlierNeighborFinset.mp
      (heq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁))).2
    obtain ⟨c⟩ := hbip
    have := Fin.val_ne_of_ne (c.valid hadj01); have := Fin.val_ne_of_ne (c.valid hadj02)
    have := Fin.val_ne_of_ne (c.valid hadj12); have := (c (ord i₀)).isLt
    have := (c (ord i₁)).isLt; have := (c (ord i₂)).isLt; omega
  have htail : ∑ k : Fin m, #(G.earlierNeighborFinset ord k.succ.succ.succ) ≤ 2 * m :=
    (Finset.sum_le_sum fun k _ ↦ hord k.succ.succ.succ).trans (by simp [mul_comm])
  change #(G.earlierNeighborFinset ord i₀) + (#(G.earlierNeighborFinset ord i₁) +
    (#(G.earlierNeighborFinset ord i₂) +
      ∑ k : Fin m, #(G.earlierNeighborFinset ord k.succ.succ.succ))) ≤ _
  omega

/-- Every clique $S$ in `G.graphPower 2` for a $2$-degenerate graph $G$ with $\Delta(G) \le D$
($D \ge 1$) satisfies $|S| \le 3D - 1$. -/
theorem isClique_card_le_three_mul_sub_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hD : 1 ≤ D) (hG : G.IsDegenerate 2) (hΔ : G.maxDegree ≤ D) {S : Finset V}
    (hS : (G.graphPower 2).IsClique (S : Set V)) : #S ≤ 3 * D - 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  obtain ⟨ord, hord⟩ := isDegenerate_iff_exists_isLaterDegeneracyOrdering.mp hG
  let i₀ : Fin (Nat.card V) := (S.image ord.symm).min' (hSne.image ord.symm)
  obtain ⟨u, huS, hu_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hSne.image ord.symm))
  have hi₀_symm : ord.symm u = i₀ := hu_eq
  have hi₀_ord : ord i₀ = u := by rw [← hi₀_symm]; exact ord.apply_symm_apply u
  have hi₀_le : ∀ x ∈ S, i₀ ≤ ord.symm x := fun x hx ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem ord.symm hx)
  let L : Finset V := (G.neighborFinset u).filter fun w ↦ i₀ < ord.symm w
  let E : Finset V := (G.neighborFinset u).filter fun w ↦ ¬ i₀ < ord.symm w
  have hLE : #L + #E ≤ D := by
    have hsum : #L + #E = G.degree u := by
      simpa [L, E, card_neighborFinset_eq_degree] using
        Finset.card_filter_add_card_filter_not (s := G.neighborFinset u)
          (p := fun w ↦ i₀ < ord.symm w)
    exact hsum.trans_le ((G.degree_le_maxDegree u).trans hΔ)
  have hL_le : #L ≤ 2 := by
    have hsub : L.image ord.symm ⊆ laterNeighborFinset G ord i₀ := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨w, hwL, rfl⟩
      rcases Finset.mem_filter.mp hwL with ⟨hwN, hwlt⟩
      exact mem_laterNeighborFinset.mpr
        ⟨hwlt, by simpa [hi₀_ord] using (G.mem_neighborFinset u w).mp hwN⟩
    exact (Finset.card_image_of_injective L ord.symm.injective).symm.trans_le <|
      (Finset.card_le_card hsub).trans
        ((isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) i₀)
  have hcover : S.erase u ⊆ (L ∪ L.biUnion fun w ↦ (G.neighborFinset w).erase u) ∪
      E.biUnion fun w ↦ S.erase u ∩ G.neighborFinset w := fun x hx ↦ by
    rcases Finset.mem_erase.mp hx with ⟨hxu, hxS⟩
    have hxlt : i₀ < ord.symm x :=
      lt_of_le_of_ne (hi₀_le x hxS) fun h ↦ hxu (ord.symm.injective (h.symm.trans hi₀_symm.symm))
    rcases (graphPower_two_adj_iff.mp (hS huS hxS hxu.symm)).2 with hadj | ⟨w, huw, hwx⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u x).mpr hadj, hxlt⟩))
    · by_cases hwlt : i₀ < ord.symm w
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwlt⟩,
            Finset.mem_erase.mpr ⟨hxu, (G.mem_neighborFinset w x).mpr hwx⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwlt⟩,
            Finset.mem_inter.mpr ⟨hx, (G.mem_neighborFinset w x).mpr hwx⟩⟩)
  have hL_part : #(L ∪ L.biUnion fun w ↦ (G.neighborFinset w).erase u) ≤ #L * D := by
    have hbi : #(L.biUnion fun w ↦ (G.neighborFinset w).erase u) ≤ #L * (D - 1) := by
      refine Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (g := fun _ ↦ D - 1) fun w hwL ↦ ?_).trans_eq (by simp))
      have huw : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr
        ((G.mem_neighborFinset u w).mp (Finset.mem_filter.mp hwL).1).symm
      have hdw : G.degree w ≤ D := (G.degree_le_maxDegree w).trans hΔ
      rw [Finset.card_erase_of_mem huw, card_neighborFinset_eq_degree]; omega
    have hunion := Finset.card_union_le L (L.biUnion fun w ↦ (G.neighborFinset w).erase u)
    rcases (by omega : #L = 0 ∨ #L = 1 ∨ #L = 2) with h0 | h1 | h2
    · rw [h0] at hunion hbi ⊢; omega
    · rw [h1] at hunion hbi ⊢; omega
    · rw [h2] at hunion hbi ⊢; omega
  have hE_part : #(E.biUnion fun w ↦ S.erase u ∩ G.neighborFinset w) ≤ #E := by
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) fun w hwE ↦ ?_).trans_eq (by simp))
    rcases Finset.mem_filter.mp hwE with ⟨hwN, hwnlt⟩
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hwN
    have hw_lt_i₀ : ord.symm w < i₀ := lt_of_le_of_ne (not_lt.mp hwnlt) fun h ↦
      huw.ne (ord.symm.injective (hi₀_symm.trans h.symm))
    let T : Finset V := Insert.insert u (S.erase u ∩ G.neighborFinset w)
    have hu_notMem : u ∉ S.erase u ∩ G.neighborFinset w := fun hm ↦
      (Finset.mem_erase.mp (Finset.mem_inter.mp hm).1).1 rfl
    have hT_sub : T.image ord.symm ⊆ laterNeighborFinset G ord (ord.symm w) := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨z, hzT, rfl⟩
      rcases Finset.mem_insert.mp hzT with rfl | hz
      · exact mem_laterNeighborFinset.mpr ⟨hi₀_symm ▸ hw_lt_i₀, by simpa using huw.symm⟩
      · rcases Finset.mem_inter.mp hz with ⟨hzS, hzN⟩
        exact mem_laterNeighborFinset.mpr
          ⟨lt_of_lt_of_le hw_lt_i₀ (hi₀_le z (Finset.mem_erase.mp hzS).2),
            by simpa using (G.mem_neighborFinset w z).mp hzN⟩
    have hT_card : #T ≤ 2 := (Finset.card_image_of_injective T ord.symm.injective).symm.trans_le <|
      (Finset.card_le_card hT_sub).trans
        ((isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) _)
    have hT_eq : #T = #(S.erase u ∩ G.neighborFinset w) + 1 :=
      Finset.card_insert_of_notMem hu_notMem
    omega
  have herase : #(S.erase u) ≤ #L * D + #E := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (add_le_add hL_part hE_part))
  have hScard : #S = #(S.erase u) + 1 := (Finset.card_erase_add_one huS).symm
  rcases (by omega : #L = 0 ∨ #L = 1 ∨ #L = 2) with hL0 | hL1 | hL2
  · rw [hL0] at herase hLE; omega
  · rw [hL1] at herase hLE; omega
  · rw [hL2] at herase hLE; omega

/-- The clique number $\omega(G^2)$ of any finite $2$-degenerate graph $G$ with $\Delta(G) \le D$
($D \ge 1$) is at most $3D - 1$. -/
theorem cliqueNum_graphPower_two_le_three_mul_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D) (hG : G.IsDegenerate 2) (hΔ : G.maxDegree ≤ D) :
    (G.graphPower 2).cliqueNum ≤ 3 * D - 1 := by
  obtain ⟨S, hS⟩ := (G.graphPower 2).exists_isNClique_cliqueNum
  exact hS.card_eq ▸ isClique_card_le_three_mul_sub_one hD hG hΔ hS.isClique

end LaterDegeneracy

/-! ### 4. Consecutive Sets and Nice Graphs -/

section NiceGraphs
variable {V W : Type*}

/-- A subset $S \subseteq V$ appears *consecutively* in `ord : Fin n ≃ V` if `i ≤ j ≤ k`,
`ord i ∈ S`, and `ord k ∈ S` imply `ord j ∈ S`. -/
def IsConsecutiveInOrder {n : ℕ} (S : Set V) (ord : Fin n ≃ V) : Prop :=
  ∀ i j k : Fin n, i ≤ j → j ≤ k → ord i ∈ S → ord k ∈ S → ord j ∈ S
theorem isConsecutiveInOrder_def {n : ℕ} (S : Set V) (ord : Fin n ≃ V) :
    IsConsecutiveInOrder S ord =
      ∀ i j k : Fin n, i ≤ j → j ≤ k → ord i ∈ S → ord k ∈ S → ord j ∈ S := by rfl
@[simp, grind =] theorem isConsecutiveInOrder_iff {n : ℕ} {S : Set V} {ord : Fin n ≃ V} :
    IsConsecutiveInOrder S ord ↔
      ∀ i j k : Fin n, i ≤ j → j ≤ k → ord i ∈ S → ord k ∈ S → ord j ∈ S := by rfl

/-- Reversing a vertex ordering preserves consecutiveness of any subset `S`. -/
theorem isConsecutiveInOrder_rev_iff {n : ℕ} {S : Set V} {ord : Fin n ≃ V} :
    IsConsecutiveInOrder S (Fin.revPerm.trans ord) ↔ IsConsecutiveInOrder S ord := by
  simp only [isConsecutiveInOrder_iff, Equiv.trans_apply, Fin.revPerm_apply]
  refine ⟨fun h i j k hij hjk hi hk ↦ ?_, fun h i j k hij hjk hi hk ↦
    h k.rev j.rev i.rev (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij) hk hi⟩
  simpa [Fin.rev_rev] using h k.rev j.rev i.rev (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij)
    (by simpa [Fin.rev_rev] using hk) (by simpa [Fin.rev_rev] using hi)

/-- A graph $G$ is *nice* with respect to $S$ and `ord : Fin n ≃ V` if $S$ is a clique in
`G.graphPower 2`, an independent set in $G$, and consecutive in the later $2$-degeneracy order
`ord`. -/
def IsNiceWithOrder (G : SimpleGraph V) (S : Set V) {n : ℕ} (ord : Fin n ≃ V) : Prop :=
  (G.graphPower 2).IsClique S ∧ G.IsIndepSet S ∧
    IsLaterDegeneracyOrdering G 2 ord ∧ IsConsecutiveInOrder S ord
theorem isNiceWithOrder_def (G : SimpleGraph V) (S : Set V) {n : ℕ} (ord : Fin n ≃ V) :
    IsNiceWithOrder G S ord = ((G.graphPower 2).IsClique S ∧ G.IsIndepSet S ∧
      IsLaterDegeneracyOrdering G 2 ord ∧ IsConsecutiveInOrder S ord) := by rfl
@[simp, grind =] theorem isNiceWithOrder_iff {G : SimpleGraph V} {S : Set V} {n : ℕ}
    {ord : Fin n ≃ V} : IsNiceWithOrder G S ord ↔ (G.graphPower 2).IsClique S ∧ G.IsIndepSet S ∧
      IsLaterDegeneracyOrdering G 2 ord ∧ IsConsecutiveInOrder S ord := by rfl

/-- A graph $G$ is *nice* with respect to $S \subseteq V$ if $S$ is a clique in `G.graphPower 2`,
an independent set in $G$, and consecutive in some later $2$-degeneracy ordering of $G$. -/
def IsNice (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.graphPower 2).IsClique S ∧ G.IsIndepSet S ∧
    ∃ ord : Fin (Nat.card V) ≃ V, IsLaterDegeneracyOrdering G 2 ord ∧ IsConsecutiveInOrder S ord
theorem isNice_def (G : SimpleGraph V) (S : Set V) :
    IsNice G S = ((G.graphPower 2).IsClique S ∧ G.IsIndepSet S ∧ ∃ ord : Fin (Nat.card V) ≃ V,
      IsLaterDegeneracyOrdering G 2 ord ∧ IsConsecutiveInOrder S ord) := by rfl
@[simp, grind =] theorem isNice_iff {G : SimpleGraph V} {S : Set V} :
    IsNice G S ↔ (G.graphPower 2).IsClique S ∧ G.IsIndepSet S ∧ ∃ ord : Fin (Nat.card V) ≃ V,
      IsLaterDegeneracyOrdering G 2 ord ∧ IsConsecutiveInOrder S ord := by rfl

/-- `IsNice G S` holds iff some `ord : Fin (Nat.card V) ≃ V` satisfies `IsNiceWithOrder G S ord`. -/
theorem isNice_iff_exists_isNiceWithOrder {G : SimpleGraph V} {S : Set V} :
    IsNice G S ↔ ∃ ord : Fin (Nat.card V) ≃ V, IsNiceWithOrder G S ord :=
  ⟨fun ⟨hcl, hind, ord, hdeg, hcon⟩ ↦ ⟨ord, hcl, hind, hdeg, hcon⟩,
    fun ⟨ord, hcl, hind, hdeg, hcon⟩ ↦ ⟨hcl, hind, ord, hdeg, hcon⟩⟩

/-- Any witness `IsNiceWithOrder G S ord` for `ord : Fin n ≃ V` implies `IsNice G S`. -/
theorem IsNiceWithOrder.isNice {G : SimpleGraph V} {S : Set V} {n : ℕ} {ord : Fin n ≃ V}
    (h : IsNiceWithOrder G S ord) : IsNice G S := by
  rcases h with ⟨hcl, hind, hdeg, hcon⟩
  have hcard : Nat.card V = n := by simpa [Nat.card_fin] using (Nat.card_congr ord).symm
  let e : Fin (Nat.card V) ≃o Fin n := Fin.castOrderIso hcard
  exact ⟨hcl, hind, e.toEquiv.trans ord, hdeg.comp_orderIso e, fun i j k hij hjk hi hk ↦
    hcon (e i) (e j) (e k) (e.le_iff_le.mpr hij) (e.le_iff_le.mpr hjk) hi hk⟩

private lemma iso_isNice_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {S : Set V}
    (h : IsNice G S) : IsNice H (e '' S) := by
  rcases h with ⟨hcl, hind, ord, hdeg, hcon⟩
  refine IsNiceWithOrder.isNice (ord := ord.trans e.toEquiv) ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact (e.graphPower 2).map_adj_iff.mpr (hcl hu hv fun huv ↦ hne (congrArg e huv))
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact hind hu hv (fun huv ↦ hne (congrArg e huv)) (e.map_adj_iff.mp hadj)
  · simpa [IsLaterDegeneracyOrdering, e.map_adj_iff] using hdeg
  · rintro i j k hij hjk ⟨x, hxS, hxeq⟩ ⟨y, hyS, hyeq⟩
    exact ⟨ord j, hcon i j k hij hjk (e.injective hxeq ▸ hxS) (e.injective hyeq ▸ hyS), rfl⟩

/-- Graph isomorphisms preserve `IsNice`. -/
theorem iso_isNice_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {S : Set V} :
    IsNice G S ↔ IsNice H (e '' S) := by
  refine ⟨iso_isNice_imp e, fun h ↦ ?_⟩
  have himg : e.symm '' (e '' S) = S := by ext x; simp [Set.mem_image]
  simpa [himg] using iso_isNice_imp e.symm h

end NiceGraphs

/-! ### 5. Extremal Square-Clique Function and Late-First-Vertex Degeneracy Orderings -/

section ExtremalSquareClique
variable {V : Type*}

/-- The maximum clique number $f(D)$ of `G.graphPower 2` over all finite $2$-degenerate simple
graphs $G$ of maximum degree at most $D$. -/
noncomputable def maxSquareCliqueNum (D : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsDegenerate 2 ∧ (∀ v, (G.neighborSet v).ncard ≤ D) ∧ m = (G.graphPower 2).cliqueNum}
theorem maxSquareCliqueNum_def (D : ℕ) : maxSquareCliqueNum D =
  sSup {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsDegenerate 2 ∧ (∀ v, (G.neighborSet v).ncard ≤ D) ∧ m = (G.graphPower 2).cliqueNum} := by
  rfl

private lemma maxSquareCliqueNum_set_nonempty (D : ℕ) :
    ({m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate 2 ∧
      (∀ v, (G.neighborSet v).ncard ≤ D) ∧ m = (G.graphPower 2).cliqueNum}).Nonempty :=
  ⟨0, 0, ⊥, isDegenerate_bot 2, fun v ↦ v.elim0, by simp⟩

private lemma maxSquareCliqueNum_set_bddAbove {D : ℕ} (hD : 1 ≤ D) :
    BddAbove {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate 2 ∧
      (∀ v, (G.neighborSet v).ncard ≤ D) ∧ m = (G.graphPower 2).cliqueNum} := by
  refine ⟨3 * D - 1, ?_⟩; rintro m ⟨n, G, hG, hdeg, rfl⟩; classical
  exact cliqueNum_graphPower_two_le_three_mul_sub_one hD hG
    (G.maxDegree_le_of_forall_degree_le D fun v ↦ by simpa using hdeg v)

private lemma iso_cliqueNum_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum := by
  rw [cliqueNum, cliqueNum]; congr 1; ext m
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEquiv.toEmbedding, ?_, by simp [hs.card_eq]⟩,
    fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEquiv.toEmbedding, ?_, by simp [ht.card_eq]⟩⟩
  · intro x hx y hy hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
    exact e.map_adj_iff.mpr (hs.isClique hu hv fun h ↦ hne (congrArg e h))
  · intro x hx y hy hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
    exact e.symm.map_adj_iff.mpr (ht.isClique hu hv fun h ↦ hne (congrArg e.symm h))

/-- Every finite $2$-degenerate graph $G$ with $\Delta(G) \le D$ ($D \ge 1$) satisfies
$\omega(G^2) \le f(D)$. -/
theorem cliqueNum_graphPower_two_le_maxSquareCliqueNum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D) (hG : G.IsDegenerate 2) (hΔ : G.maxDegree ≤ D) :
    (G.graphPower 2).cliqueNum ≤ maxSquareCliqueNum D := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro u v; simp [G', e] }
  rw [maxSquareCliqueNum_def]
  refine le_csSup (maxSquareCliqueNum_set_bddAbove hD)
    ⟨Fintype.card V, G', iso.isDegenerate_iff.mp hG, fun i ↦ ?_,
      iso_cliqueNum_eq (iso.graphPower 2)⟩
  have himg : G'.neighborSet i = e '' G.neighborSet (e.symm i) := by
    ext j; refine ⟨fun hadj ↦ ⟨e.symm j, hadj, e.apply_symm_apply j⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩; change G.Adj (e.symm i) (e.symm (e w)); rwa [e.symm_apply_apply]
  rw [himg, Set.ncard_image_of_injective _ e.injective, ncard_neighborSet]
  exact (G.degree_le_maxDegree _).trans hΔ

/-- For $D \ge 1$, the extremal square-clique number satisfies $f(D) \le 3D - 1$. -/
theorem maxSquareCliqueNum_le_three_mul_sub_one {D : ℕ} (hD : 1 ≤ D) :
    maxSquareCliqueNum D ≤ 3 * D - 1 := by
  rw [maxSquareCliqueNum_def]
  refine csSup_le (maxSquareCliqueNum_set_nonempty D) ?_
  rintro m ⟨n, G, hG, hdeg, rfl⟩; classical
  exact cliqueNum_graphPower_two_le_three_mul_sub_one hD hG
    (G.maxDegree_le_of_forall_degree_le D fun v ↦ by simpa using hdeg v)

/-- For $D \ge 1$, there exists a finite $2$-degenerate graph $G$ on `Fin n` of maximum degree at
most $D$ and a clique $S$ of size `maxSquareCliqueNum D` in `G.graphPower 2` such that every edge
of $G$ has an endpoint in $S$. -/
theorem exists_graph_attaining_maxSquareCliqueNum {D : ℕ} (hD : 1 ≤ D) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      G.IsDegenerate 2 ∧ (∀ v, (G.neighborSet v).ncard ≤ D) ∧
        (G.graphPower 2).IsClique (S : Set (Fin n)) ∧ #S = maxSquareCliqueNum D ∧
        (∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) := by
  obtain ⟨n, G₀, hG₀, hdeg₀, hcl_eq⟩ :=
    Nat.sSup_mem (maxSquareCliqueNum_set_nonempty D) (maxSquareCliqueNum_set_bddAbove hD)
  obtain ⟨S, hS⟩ := (G₀.graphPower 2).exists_isNClique_cliqueNum
  refine ⟨n, deleteEdgesOutside G₀ (S : Set (Fin n)), S, hG₀.mono_graph deleteEdgesOutside_le,
    fun v ↦ (Set.ncard_le_ncard (fun _ hw ↦ deleteEdgesOutside_le hw) (Set.toFinite _)).trans
      (hdeg₀ v),
    isClique_graphPower_two_deleteEdgesOutside_iff.mpr hS.isClique,
    hS.card_eq.trans (hcl_eq.symm.trans (maxSquareCliqueNum_def D).symm),
    fun _ _ hadj ↦ by simpa using (deleteEdgesOutside_adj.mp hadj).2⟩

/-- The minimum index in `Fin n` of a nonempty vertex finset `S` under `ord : Fin n ≃ V`. -/
def firstIndexIn {n : ℕ} (S : Finset V) (ord : Fin n ≃ V) (hS : S.Nonempty) : Fin n :=
  (S.image ord.symm).min' (hS.image ord.symm)
theorem firstIndexIn_def {n : ℕ} (S : Finset V) (ord : Fin n ≃ V) (hS : S.Nonempty) :
    firstIndexIn S ord hS = (S.image ord.symm).min' (hS.image ord.symm) := by rfl

/-- The vertex at `firstIndexIn S ord hS` belongs to `S`. -/
theorem firstIndexIn_mem {n : ℕ} {S : Finset V} {ord : Fin n ≃ V} (hS : S.Nonempty) :
    ord (firstIndexIn S ord hS) ∈ S := by
  obtain ⟨v, hvS, hv_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image ord.symm))
  simpa [firstIndexIn, ← hv_eq] using hvS

/-- Every index `i : Fin n` with `ord i ∈ S` satisfies `firstIndexIn S ord hS ≤ i`. -/
theorem firstIndexIn_le {n : ℕ} {S : Finset V} {ord : Fin n ≃ V} (hS : S.Nonempty)
    {i : Fin n} (hi : ord i ∈ S) : firstIndexIn S ord hS ≤ i := by
  rw [firstIndexIn_def]
  exact Finset.min'_le _ i (by simpa using Finset.mem_image_of_mem ord.symm hi)

/-- Every finite $2$-degenerate graph `G` and nonempty `S` admit a later $2$-degeneracy ordering
`ord : Fin (Fintype.card V) ≃ V` maximizing `(firstIndexIn S ord hS).val`. -/
theorem exists_isLaterDegeneracyOrdering_max_firstIndex [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hG : G.IsDegenerate 2) (hS : S.Nonempty) :
    ∃ ord : Fin (Fintype.card V) ≃ V, IsLaterDegeneracyOrdering G 2 ord ∧
      ∀ ord' : Fin (Fintype.card V) ≃ V, IsLaterDegeneracyOrdering G 2 ord' →
        (firstIndexIn S ord' hS).val ≤ (firstIndexIn S ord hS).val := by
  classical
  obtain ⟨ord₀, hord₀⟩ := isDegenerate_iff_exists_isLaterDegeneracyOrdering.mp hG
  let e : Fin (Fintype.card V) ≃o Fin (Nat.card V) := Fin.castOrderIso Nat.card_eq_fintype_card.symm
  let O : Finset (Fin (Fintype.card V) ≃ V) := Finset.univ.filter (IsLaterDegeneracyOrdering G 2)
  have hOne : O.Nonempty :=
    ⟨e.toEquiv.trans ord₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord₀.comp_orderIso e⟩⟩
  let vals : Finset ℕ := O.image fun ord ↦ (firstIndexIn S ord hS).val
  obtain ⟨ord, hmemO, hval⟩ := Finset.mem_image.mp (Finset.max'_mem vals (hOne.image _))
  exact ⟨ord, (Finset.mem_filter.mp hmemO).2, fun ord' hord' ↦ hval ▸ Finset.le_max' vals _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord'⟩))⟩

/-- In a later $2$-degeneracy ordering `ord` maximizing `firstIndexIn S ord hS`, if every edge of
`G` meets `S`, then every `ord i ∉ S` with `firstIndexIn S ord hS < i` has an earlier neighbor
`ord j ∈ S` (`j < i`). -/
theorem exists_earlier_neighbor_in_of_max_firstIndex [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {ord : Fin (Fintype.card V) ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) (hS : S.Nonempty)
    (hmax : ∀ ord' : Fin (Fintype.card V) ≃ V, IsLaterDegeneracyOrdering G 2 ord' →
      (firstIndexIn S ord' hS).val ≤ (firstIndexIn S ord hS).val)
    (hedge : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S)
    {i : Fin (Fintype.card V)} (hi : firstIndexIn S ord hS < i) (hv : ord i ∉ S) :
    ∃ j : Fin (Fintype.card V), j < i ∧ ord j ∈ S ∧ G.Adj (ord j) (ord i) := by
  by_contra! hno
  have hno_all : ∀ j : Fin (Fintype.card V), j < i → ¬ G.Adj (ord j) (ord i) := fun j hj hadj ↦
    (hedge (ord j) (ord i) hadj).elim (fun hjS ↦ hno j hj hjS hadj) hv
  have hi_lt : i.val < Fintype.card V := i.isLt
  let f : Fin (Fintype.card V) → Fin (Fintype.card V) := fun k ↦
    if k.val = 0 then i else if k.val ≤ i.val then ⟨k.val - 1, by have := k.isLt; omega⟩ else k
  let g : Fin (Fintype.card V) → Fin (Fintype.card V) := fun c ↦
    if hc : c.val < i.val then ⟨c.val + 1, by omega⟩ else if c.val = i.val then ⟨0, by omega⟩ else c
  let σ : Equiv.Perm (Fin (Fintype.card V)) :=
    { toFun := f, invFun := g
      left_inv := fun k ↦ by apply Fin.ext; dsimp only [f, g]; split_ifs <;> simp_all <;> omega
      right_inv := fun c ↦ by apply Fin.ext; dsimp only [f, g]; split_ifs <;> simp_all; omega }
  let ord' : Fin (Fintype.card V) ≃ V := σ.trans ord
  have hord' : IsLaterDegeneracyOrdering G 2 ord' := by
    intro a
    by_cases ha0 : a.val = 0
    · have hσa : σ a = i := by simp [σ, f, ha0]
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hord i)
      intro b ⟨hab, hadj⟩
      have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
      by_cases hbi : b ≤ i
      · have hσb : (σ b).val = b.val - 1 := by simp [σ, f, hb0, hbi]
        have hlt : σ b < i := Fin.lt_def.mpr (by have : b.val ≤ i.val := hbi; omega)
        exact (hno_all (σ b) hlt (by simpa [ord', hσa] using hadj.symm)).elim
      · have hσb : σ b = b := by simp [σ, f, hb0, hbi]
        exact ⟨not_le.mp hbi, by simpa [ord', hσa, hσb] using hadj⟩
    · have hmono : ∀ b : Fin (Fintype.card V), a < b → σ a < σ b := by
        intro b hab; rw [Fin.lt_def] at hab ⊢; change (f a).val < (f b).val
        dsimp only [f]; split_ifs <;> simp_all <;> omega
      rw [← Set.ncard_image_of_injective _ σ.injective]
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hord (σ a))
      rintro _ ⟨b, ⟨hab, hadj⟩, rfl⟩; exact ⟨hmono b hab, hadj⟩
  let k : Fin (Fintype.card V) := firstIndexIn S ord' hS
  have hkS : ord (σ k) ∈ S := firstIndexIn_mem (ord := ord') hS
  have hk_ge : (firstIndexIn S ord hS).val ≤ (σ k).val := firstIndexIn_le hS hkS
  have hk_ne0 : k.val ≠ 0 := fun hk0 ↦ hv ((by simp [σ, f, hk0] : σ k = i) ▸ hkS)
  have hgt : (firstIndexIn S ord hS).val < k.val := by
    have hilt : (firstIndexIn S ord hS).val < i.val := hi
    change (firstIndexIn S ord hS).val ≤ (f k).val at hk_ge; dsimp only [f] at hk_ge
    by_cases hki : k.val ≤ i.val
    · simp only [hk_ne0, ↓reduceIte, hki] at hk_ge; omega
    · omega
  exact not_le_of_gt hgt (hmax ord' hord')

end ExtremalSquareClique

end Papers.arxiv_2311_02914
