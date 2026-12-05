module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhanyamol Antony, Anita Das, Shirish
   Gosavi, Dalu Jacob, Shashanka Kulamarva, "Spanning caterpillar in biconvex bipartite graphs",
   arXiv:2312.10956, https://arxiv.org/abs/2312.10956v1, DOI:
   https://doi.org/10.1016/j.dam.2024.05.016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10956.Introduction
public import Papers.arxiv_2312_10956.SpanningCaterpillar
public import PaperLib.Combinatorics.Caterpillar.Burning
public import PaperLib.Combinatorics.SimpleGraph.BurningBounds

/-!
# Impact on Graph Burning: Biconvex Bipartite Burning Number Bound

Formalization under standard Lean axioms of Section 3 (`\label{sec:Burning}`,
`Sections/ImpactOnBurning.tex`) of *Spanning caterpillar in biconvex bipartite graphs*
(`arXiv:2312.10956v1`):

- **Burning Number Conjecture (`conj_BurningNumber`, `conj_BurningNumberFor`)**: reuse of the
  canonical open conjecture `SimpleGraph.BurningNumberConjecture` and its fixed-order predicate
  `SimpleGraph.BurningNumberConjectureFor`, together with explicit equivalences to the bound
  `G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊`.
- **Caterpillar burning bound (`thm_BurningBoundCaterpillar`,
  `thm_BurningBoundCaterpillar_isWellBurnable`)**: every finite caterpillar satisfies
  `T.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊` (`T.IsWellBurnable`).
- **Spanning-subgraph burning transfer (`lem_burningNumber_le_of_isSpanning`,
  `lem_isWellBurnable_of_isSpanning`)**: burning a spanning subgraph suffices to burn the ambient
  graph.
- **Biconvex bipartite burning bound (`cor_BiconBipBound`,
  `cor_BiconBipBound_isWellBurnable`)**: every finite connected biconvex bipartite graph satisfies
  the Burning Number Conjecture.
- **Subclass transfer (`cor_burningNumberConjecture_subclass`,
  `cor_burningNumberConjecture_subclass_burningBound`,
  `cor_bipartite_permutation_isWellBurnable`, `cor_bipartite_permutation_burningBound`,
  `cor_chain_graph_isWellBurnable`, `cor_chain_graph_burningBound`)**: resolution of the Burning
  Number Conjecture for arbitrary subclasses of biconvex bipartite graphs, in particular bipartite
  permutation graphs and chain graphs.
- **Intended-domain witness
  (`witness_biconvexNonATFreeGraph_spanning_caterpillar_and_wellBurnable`)**: joint non-vacuity
  verification on the `7`-vertex connected non-AT-free biconvex bipartite graph
  `biconvexNonATFreeGraph`.

## Source correspondence

`Sections/ImpactOnBurning.tex`:
- `\label{conj:BurningNumber}` (lines 7--9): `conj_BurningNumber`, `conj_BurningNumberFor`,
  `conj_BurningNumber_iff_forall_fintype`.
- `\label{thm:BurningBoundCaterpillar}` (lines 13--15): `thm_BurningBoundCaterpillar`,
  `thm_BurningBoundCaterpillar_isWellBurnable`.
- Spanning-tree burning remark (line 17): `lem_burningNumber_le_of_isSpanning`,
  `lem_isWellBurnable_of_isSpanning`.
- `\label{cor:BiconBipBound}` (lines 19--21): `cor_BiconBipBound`,
  `cor_BiconBipBound_isWellBurnable`.
- Subclass consequences (line 23): `cor_burningNumberConjecture_subclass`,
  `cor_bipartite_permutation_isWellBurnable`, `cor_bipartite_permutation_burningBound`,
  `cor_chain_graph_isWellBurnable`, `cor_chain_graph_burningBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10956

/-! ### 1. The Burning Number Conjecture and Caterpillar Burning Bound -/

section ConjectureAndCaterpillars

/-- **Bonato--Janssen--Roshanbin Burning Number Conjecture**: every finite connected simple
graph `G` on `V` satisfies `G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊`, matching
`SimpleGraph.BurningNumberConjecture`. -/
abbrev conj_BurningNumber : Prop :=
  SimpleGraph.BurningNumberConjecture

/-- Fixed-order **Burning Number Conjecture**: every connected simple graph on `Fin n` has
burning number at most `⌈Real.sqrt (n : ℝ)⌉₊`, matching
`SimpleGraph.BurningNumberConjectureFor`. -/
abbrev conj_BurningNumberFor (n : ℕ) : Prop :=
  SimpleGraph.BurningNumberConjectureFor n

/-- Equivalence between `conj_BurningNumber` and universal quantification over fixed-order
predicates `SimpleGraph.BurningNumberConjectureFor n`. -/
theorem conj_BurningNumber_iff_forall_burningNumberConjectureFor :
    conj_BurningNumber ↔ ∀ n : ℕ, SimpleGraph.BurningNumberConjectureFor n :=
  SimpleGraph.burningNumberConjecture_iff

/-- Equivalence between `conj_BurningNumberFor n` and the explicit ceiling-square-root bound
on all connected simple graphs over `Fin n`. -/
theorem conj_BurningNumberFor_iff (n : ℕ) :
    conj_BurningNumberFor n ↔
      ∀ G : SimpleGraph (Fin n), G.Connected → G.burningNumber ≤ ⌈Real.sqrt (n : ℝ)⌉₊ := by
  simp only [conj_BurningNumberFor, SimpleGraph.burningNumberConjectureFor_iff,
    SimpleGraph.isWellBurnable_iff, Fintype.card_fin]

/-- Universe-polymorphic equivalence linking `conj_BurningNumber`
(`SimpleGraph.BurningNumberConjecture`) to `G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊`
for every finite connected simple graph `G : SimpleGraph V`. -/
theorem conj_BurningNumber_iff_forall_fintype.{u} :
    conj_BurningNumber ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.Connected → G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := by
  rw [conj_BurningNumber, SimpleGraph.burningNumberConjecture_iff_forall_fintype.{u}]
  simp only [SimpleGraph.isWellBurnable_iff]

/-- Universe-polymorphic well-burnability equivalence for `conj_BurningNumber`. -/
theorem conj_BurningNumber_iff_forall_isWellBurnable.{u} :
    conj_BurningNumber ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.Connected → G.IsWellBurnable :=
  SimpleGraph.burningNumberConjecture_iff_forall_fintype.{u}

/-- **Hiller--Koster--Triesch Caterpillar Burning Bound**: every finite caterpillar `T` on `V`
satisfies `T.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊`. -/
theorem thm_BurningBoundCaterpillar {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsCaterpillar) : T.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ :=
  hT.burningNumber_le_ceil_sqrt

/-- Every finite caterpillar `T` is well-burnable (`T.IsWellBurnable`). -/
theorem thm_BurningBoundCaterpillar_isWellBurnable {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsCaterpillar) : T.IsWellBurnable :=
  hT.isWellBurnable

end ConjectureAndCaterpillars

/-! ### 2. Spanning-Subgraph Burning Transfer and Biconvex Bipartite Bound -/

section SpanningTransferAndBiconvexBound

private def spanningSimpleGraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    SimpleGraph V where
  Adj := H.Adj
  symm := H.symm
  loopless := ⟨fun u h ↦ G.loopless.irrefl u (H.adj_sub h)⟩

private def spanningSubgraphIso {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (hsp : H.IsSpanning) : H.coe ≃g spanningSimpleGraph H where
  toFun := Subtype.val
  invFun v := ⟨v, SimpleGraph.Subgraph.isSpanning_iff.mp hsp ▸ Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Burning a spanning subgraph suffices to burn the ambient graph: if `H` is a spanning
subgraph of `G`, then `G.burningNumber ≤ H.coe.burningNumber`. -/
theorem lem_burningNumber_le_of_isSpanning {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} [Fintype H.verts] (hsp : H.IsSpanning) :
    G.burningNumber ≤ H.coe.burningNumber := by
  have hTG : spanningSimpleGraph H ≤ G := fun _ _ h ↦ H.adj_sub h
  exact (SimpleGraph.burningNumber_anti hTG).trans_eq
    (spanningSubgraphIso hsp).burningNumber_eq.symm

/-- Well-burnability transfers along spanning subgraphs: if `H` is a spanning subgraph of `G`
and `H.coe` is well-burnable, then `G` is well-burnable. -/
theorem lem_isWellBurnable_of_isSpanning {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} [Fintype H.verts] (hsp : H.IsSpanning) (hH : H.coe.IsWellBurnable) :
    G.IsWellBurnable := by
  have hTG : spanningSimpleGraph H ≤ G := fun _ _ h ↦ H.adj_sub h
  exact ((spanningSubgraphIso hsp).isWellBurnable_iff.mp hH).mono_graph hTG

/-- Every finite connected biconvex bipartite graph is well-burnable. -/
theorem cor_BiconBipBound_isWellBurnable {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsBiconvexBipartite) : G.IsWellBurnable := by
  classical
  obtain ⟨H, hsp, hcat⟩ := thm_BiconBipCaterpillar hconn hG
  exact lem_isWellBurnable_of_isSpanning hsp (thm_BurningBoundCaterpillar_isWellBurnable hcat)

/-- Every finite connected biconvex bipartite graph `G` on `V` satisfies
`G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊`. -/
theorem cor_BiconBipBound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsBiconvexBipartite) :
    G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ :=
  SimpleGraph.isWellBurnable_iff.mp (cor_BiconBipBound_isWellBurnable hconn hG)

end SpanningTransferAndBiconvexBound

/-! ### 3. Subclass Transfer, Bipartite Permutation Graphs, and Chain Graphs -/

section SubclassTransfer

/-- Any graph class `P` whose members are connected biconvex bipartite graphs satisfies the
Burning Number Conjecture (`G.IsWellBurnable`). -/
theorem cor_burningNumberConjecture_subclass.{u}
    (P : ∀ {V : Type u}, SimpleGraph V → Prop)
    (hsub : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      P G → G.Connected ∧ G.IsBiconvexBipartite)
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : P G) : G.IsWellBurnable :=
  let ⟨hconn, hbicon⟩ := hsub hG
  cor_BiconBipBound_isWellBurnable hconn hbicon

/-- Ceiling-square-root burning bound for any graph belonging to a class `P` of connected
biconvex bipartite graphs. -/
theorem cor_burningNumberConjecture_subclass_burningBound.{u}
    (P : ∀ {V : Type u}, SimpleGraph V → Prop)
    (hsub : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      P G → G.Connected ∧ G.IsBiconvexBipartite)
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : P G) :
    G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ :=
  SimpleGraph.isWellBurnable_iff.mp (cor_burningNumberConjecture_subclass P hsub hG)

/-- Any subclass `P` of biconvex bipartite graphs satisfies the Burning Number Conjecture on its
connected members (`G.Connected → P G → G.IsWellBurnable`). -/
theorem cor_burningNumberConjecture_subclass_of_isBiconvexBipartite.{u}
    (P : ∀ {V : Type u}, SimpleGraph V → Prop)
    (hsub : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, P G → G.IsBiconvexBipartite)
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (hG : P G) :
    G.IsWellBurnable :=
  cor_burningNumberConjecture_subclass (fun H ↦ H.Connected ∧ P H)
    (fun ⟨hc, hp⟩ ↦ ⟨hc, hsub hp⟩) ⟨hconn, hG⟩

/-- Every finite connected bipartite permutation graph is well-burnable. -/
theorem cor_bipartite_permutation_isWellBurnable {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hperm : G.IsPermutationGraph) (hbip : G.IsBipartite) :
    G.IsWellBurnable :=
  cor_burningNumberConjecture_subclass_of_isBiconvexBipartite
    (fun H ↦ H.IsPermutationGraph ∧ H.IsBipartite)
    (fun ⟨hp, hb⟩ ↦ thm_bipartite_permutation_is_biconvex_bipartite hp hb)
    hconn ⟨hperm, hbip⟩

/-- Every finite connected bipartite permutation graph `G` on `V` satisfies
`G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊`. -/
theorem cor_bipartite_permutation_burningBound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hperm : G.IsPermutationGraph) (hbip : G.IsBipartite) :
    G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ :=
  SimpleGraph.isWellBurnable_iff.mp
    (cor_bipartite_permutation_isWellBurnable hconn hperm hbip)

/-- Every finite connected chain graph is well-burnable. -/
theorem cor_chain_graph_isWellBurnable {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hchain : G.IsChainGraph) : G.IsWellBurnable :=
  cor_burningNumberConjecture_subclass_of_isBiconvexBipartite
    SimpleGraph.IsChainGraph
    (fun hc ↦ thm_chain_is_biconvex_bipartite hc)
    hconn hchain

/-- Every finite connected chain graph `G` on `V` satisfies
`G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊`. -/
theorem cor_chain_graph_burningBound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hchain : G.IsChainGraph) :
    G.burningNumber ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ :=
  SimpleGraph.isWellBurnable_iff.mp (cor_chain_graph_isWellBurnable hconn hchain)

end SubclassTransfer

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint non-vacuity witness on the `7`-vertex graph `biconvexNonATFreeGraph`:
`Fintype.card (Fin 7) = 7 > 6`, `biconvexNonATFreeGraph` is connected, biconvex bipartite,
not AT-free, admits a spanning caterpillar subgraph, and is well-burnable with
`biconvexNonATFreeGraph.burningNumber ≤ 3`. -/
theorem witness_biconvexNonATFreeGraph_spanning_caterpillar_and_wellBurnable :
    Fintype.card (Fin 7) = 7 ∧
      6 < Fintype.card (Fin 7) ∧
      biconvexNonATFreeGraph.Connected ∧
      biconvexNonATFreeGraph.IsBiconvexBipartite ∧
      ¬ PaperLib.SimpleGraph.IsATFree biconvexNonATFreeGraph ∧
      (∃ H : biconvexNonATFreeGraph.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar) ∧
      biconvexNonATFreeGraph.IsWellBurnable ∧
      biconvexNonATFreeGraph.burningNumber ≤ 3 := by
  have hconn := connected_biconvexNonATFreeGraph
  have hbicon := isBiconvexBipartite_biconvexNonATFreeGraph
  have hcat := thm_BiconBipCaterpillar hconn hbicon
  have hwb := cor_BiconBipBound_isWellBurnable hconn hbicon
  have hbound := cor_BiconBipBound hconn hbicon
  have hceil : ⌈Real.sqrt (Fintype.card (Fin 7) : ℝ)⌉₊ ≤ 3 := by
    rw [Fintype.card_fin, Nat.ceil_le, Real.sqrt_le_iff]
    norm_num
  exact ⟨Fintype.card_fin 7, by decide, hconn, hbicon, not_isATFree_biconvexNonATFreeGraph,
    hcat, hwb, hbound.trans hceil⟩

end NonVacuityWitness

end Papers.arxiv_2312_10956

end
