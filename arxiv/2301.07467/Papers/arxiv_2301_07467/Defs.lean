module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v1), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.SimpleGraph.Jumbled
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Foundational Definitions, Crux Bounds, Spectral Mixing, and Wheels (`arXiv:2301.07467v1`)

This module formalizes under standard Lean axioms the core graph-theoretic definitions and
preliminary lemmas from Stijn Cambie, Jun Gao, and Hong Liu, *Many Hamiltonian subsets in large
graphs with given density* (`arXiv:2301.07467v1`):

1. **Hamiltonian subsets (`h(G)`) and bipartite cut subgraphs (`G[S, V \ S]`)**:
   `IsHamiltonianSubset`, `hamiltonianSubsets`, `hamiltonianSubsetCount`,
   `hamiltonianSubsetsContaining`, `hamiltonianSubsetCountAt`, monotonicity, subgraph and
   embedding lifting, the complete-graph formula `2^n - 1 - n - n.choose 2`, edge decomposition
   across `(S, V \ S)`, and the bipartite cycle half-intersection identity `2 * #(A ∩ S) = #A`.
2. **Subgraph average degree and the $\alpha$-crux function (`c_\alpha(G)`)**:
   `subgraphAverageDegree`, `IsAlphaCrux`, `cruxOrder`, attainment, equivalence with nonempty
   induced subgraphs, degree lower bounds, and the ceiling scaling inequality comparing `c_\alpha`
   with `c_{\alpha'}` and `|V|`.
3. **$(n, d, \lambda)$-graphs, the Expander Mixing Lemma, and linear crux lower bounds**:
   `IsNDLambdaGraph`, bridge to `Digraph.IsSpectralExpander`, the density-adjusted Expander Mixing
   Lemma on `SimpleGraph.edgeCountBetween`, and the linear lower bound
   `c_\alpha(G) > (1 - \varepsilon)\alpha n`.

## Main declarations

- `Papers.«arxiv-2301.07467».IsHamiltonianSubset`, `hamiltonianSubsets`, `hamiltonianSubsetCount`,
  `hamiltonianSubsetsContaining`, `hamiltonianSubsetCountAt`, `hamiltonianSubsetCount_top`
- `Papers.«arxiv-2301.07467».bipartiteSubgraph`, `instDecidableRelBipartiteSubgraphAdj`,
  `card_edgeFinset_eq_induce_add_bipartiteSubgraph`,
  `two_mul_card_inter_eq_card_of_isHamiltonianSubset_bipartiteSubgraph`
- `Papers.«arxiv-2301.07467».subgraphAverageDegree`, `IsAlphaCrux`, `cruxOrder`,
  `cruxOrder_le_ceil_of_lt`, `cruxOrder_le_ceil_card`
- `Papers.«arxiv-2301.07467».IsNDLambdaGraph`, `IsNDLambdaGraph.abs_edgeCountBetween_sub_le`,
  `cruxOrder_gt_of_isNDLambdaGraph`

## Source correspondence

- Section 1 (`main.tex`, `arXiv:2301.07467v1`, lines 95–133): `IsHamiltonianSubset`,
  `hamiltonianSubsetCount`, `IsAlphaCrux`, `cruxOrder`, `IsNDLambdaGraph`.
- Section 2.3 (`main.tex`, `arXiv:2301.07467v1`, lines 282–321, Lemma 2.8 `\label{EML}`,
  Propositions 2.9–2.10 `\label{prop:ca(G)~an}`, `\label{prop:ca(G)}`):
  `IsNDLambdaGraph.abs_edgeCountBetween_sub_le`, `cruxOrder_le_ceil_of_lt`,
  `cruxOrder_le_ceil_card`, `cruxOrder_gt_of_isNDLambdaGraph`.
- Section 4 (`main.tex`, `arXiv:2301.07467v1`, lines 674–734): `bipartiteSubgraph` and
  `two_mul_card_inter_eq_card_of_isHamiltonianSubset_bipartiteSubgraph`.
-/

@[expose] public section

open Finset Function SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2301_07467

/-! ### 1. Hamiltonian Subsets (`h(G)`) and Bipartite Cut Subgraphs (`G[S, V \ S]`) -/

section HamiltonianSubsets

variable {V W : Type*}

/-- A finite vertex subset `A : Finset V` is a *Hamiltonian subset* of `G : SimpleGraph V` if
`G` contains a simple cycle whose vertex set is `A`. -/
def IsHamiltonianSubset (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ ∀ v : V, v ∈ p.support.tail ↔ v ∈ A

/-- Definitional unfolding of `IsHamiltonianSubset`. -/
theorem isHamiltonianSubset_def (G : SimpleGraph V) (A : Finset V) :
    IsHamiltonianSubset G A =
      (∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ ∀ v : V, v ∈ p.support.tail ↔ v ∈ A) := rfl

/-- Equivalence characterization of `IsHamiltonianSubset`. -/
@[grind =]
theorem isHamiltonianSubset_iff {G : SimpleGraph V} {A : Finset V} :
    IsHamiltonianSubset G A ↔
      ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ ∀ v : V, v ∈ p.support.tail ↔ v ∈ A := Iff.rfl

/-- Every Hamiltonian subset of a simple graph has at least `3` vertices. -/
theorem IsHamiltonianSubset.three_le_card {G : SimpleGraph V} {A : Finset V}
    (hA : IsHamiltonianSubset G A) : 3 ≤ #A := by
  classical
  obtain ⟨u, p, hp, hmem⟩ := hA
  have hto : p.support.tail.toFinset = A := by ext v; simp [hmem]
  have hlen : p.support.tail.length = p.length := by rw [List.length_tail, p.length_support]; omega
  rw [← hto, List.toFinset_card_of_nodup hp.support_nodup, hlen]
  exact hp.three_le_length

/-- Every Hamiltonian subset is nonempty. -/
theorem IsHamiltonianSubset.nonempty {G : SimpleGraph V} {A : Finset V}
    (hA : IsHamiltonianSubset G A) : A.Nonempty :=
  Finset.card_pos.mp (by have := hA.three_le_card; omega)

private lemma map_induce_walk {G : SimpleGraph V} {s : Set V} :
    ∀ {x y : V} (p : G.Walk x y) (hsub : ∀ v ∈ p.support, v ∈ s),
      (p.induce s hsub).map (Embedding.induce s).toHom = p
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hsub => by
      simp [Walk.induce, map_induce_walk p' (fun v hv ↦ hsub v (List.mem_cons_of_mem _ hv))]

/-- Characterization of `IsHamiltonianSubset G A` via a Hamiltonian cycle in `G.induce A`. -/
theorem isHamiltonianSubset_iff_exists_isHamiltonianCycle [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} :
    IsHamiltonianSubset G A ↔
      ∃ u : (A : Set V), ∃ q : (G.induce (A : Set V)).Walk u u, q.IsHamiltonianCycle := by
  constructor
  · rintro ⟨u, p, hp, hmem⟩
    have huA : u ∈ A := (hmem u).mp (p.end_mem_tail_support hp.not_nil)
    have hsub : ∀ v ∈ p.support, v ∈ (A : Set V) := fun v hv ↦ by
      rw [← p.cons_tail_support, List.mem_cons] at hv
      exact hv.elim (fun h ↦ h ▸ huA) (hmem v).mp
    let q := p.induce (A : Set V) hsub
    have hmap : q.map (Embedding.induce (A : Set V)).toHom = p := map_induce_walk p hsub
    have hq_cycle : q.IsCycle := by
      refine Walk.isCycle_def _ |>.mpr ⟨⟨?_⟩, fun hnil ↦ hp.ne_nil ?_, ?_⟩
      · have hed : (q.map (Embedding.induce (A : Set V)).toHom).edges.Nodup :=
          (congrArg Walk.edges hmap).symm ▸ hp.edges_nodup
        rw [Walk.edges_map] at hed; exact hed.of_map _
      · rw [← hmap, hnil]; rfl
      · have hnd : (q.map (Embedding.induce (A : Set V)).toHom).support.tail.Nodup := by
          rw [congrArg Walk.support hmap]; exact hp.support_nodup
        rw [Walk.support_map, ← List.map_tail] at hnd; exact hnd.of_map _
    refine ⟨⟨u, huA⟩, q, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨hq_cycle, fun ⟨v, hvA⟩ ↦ ?_⟩⟩
    have hv_p : v ∈ p.support := List.mem_of_mem_tail ((hmem v).mpr hvA)
    have hsupp_eq : (q.map (Embedding.induce (A : Set V)).toHom).support = p.support :=
      congrArg Walk.support hmap
    rw [← hsupp_eq, Walk.support_map, List.mem_map] at hv_p
    obtain ⟨w, hw, hweq⟩ := hv_p
    have hw' : w = ⟨v, hvA⟩ := Subtype.ext hweq
    exact hw' ▸ hw
  · rintro ⟨u, q, hq⟩
    let f : G.induce (A : Set V) →g G := (Embedding.induce (G := G) (A : Set V)).toHom
    refine ⟨f u, q.map f, hq.isCycle.map Subtype.val_injective, fun v ↦ ?_⟩
    rw [Walk.support_map, ← List.map_tail, List.mem_map]
    refine ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ w.2, fun hvA ↦ ⟨⟨v, hvA⟩, ?_, rfl⟩⟩
    rw [← q.support_tail_of_not_nil hq.not_nil]
    exact hq.isHamiltonian_tail.mem_support ⟨v, hvA⟩

/-- `A` is a Hamiltonian subset of `G` if and only if `3 ≤ #A` and `G.induce A` is Hamiltonian. -/
theorem isHamiltonianSubset_iff_induce_isHamiltonian [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} :
    IsHamiltonianSubset G A ↔ 3 ≤ #A ∧ (G.induce (A : Set V)).IsHamiltonian := by
  rw [isHamiltonianSubset_iff_exists_isHamiltonianCycle]
  have hcardA : Fintype.card (A : Set V) = #A := Fintype.card_coe A
  exact ⟨fun ⟨_, _, hq⟩ ↦ ⟨by have := hq.length_eq; have := hq.three_le_length; omega,
    hq.isHamiltonian⟩, fun ⟨_, hham⟩ ↦ hham (by omega)⟩

/-- Spanning-subgraph monotonicity of `IsHamiltonianSubset`. -/
theorem IsHamiltonianSubset.mono {G G' : SimpleGraph V} {A : Finset V} (hle : G ≤ G')
    (hA : IsHamiltonianSubset G A) : IsHamiltonianSubset G' A := by
  obtain ⟨u, p, hp, hmem⟩ := hA
  exact ⟨u, p.mapLe hle, hp.map injective_id, fun v ↦ by simpa [Walk.support_map] using hmem v⟩

/-- Injectively mapping a Hamiltonian subset along `Copy H G` yields a Hamiltonian subset of `G`. -/
theorem IsHamiltonianSubset.map_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {A : Finset W} (hA : IsHamiltonianSubset H A) :
    IsHamiltonianSubset G (A.map f.toEmbedding) := by
  obtain ⟨u, p, hp, hmem⟩ := hA
  refine ⟨f u, p.map f.toHom, hp.map f.injective, fun v ↦ ?_⟩
  rw [Walk.support_map, ← List.map_tail, List.mem_map, Finset.mem_map]
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, (hmem w).mp hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, (hmem w).mpr hw, h⟩⟩

/-- Lifting a Hamiltonian subset from a `G.Subgraph` to `G`. -/
theorem IsHamiltonianSubset.of_subgraph {G : SimpleGraph V} (H : G.Subgraph) {A : Finset H.verts}
    (hA : IsHamiltonianSubset H.coe A) :
    IsHamiltonianSubset G (A.map ⟨Subtype.val, Subtype.val_injective⟩) :=
  hA.map_copy ⟨H.hom, Subtype.val_injective⟩

/-- Injectively mapping a Hamiltonian subset along an induced embedding `H ↪g G`. -/
theorem IsHamiltonianSubset.map_embedding {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G)
    {A : Finset W} (hA : IsHamiltonianSubset H A) :
    IsHamiltonianSubset G (A.map f.toEmbedding) :=
  hA.map_copy f.toCopy

/-- An induced graph embedding preserves and reflects `IsHamiltonianSubset`. -/
@[simp]
theorem isHamiltonianSubset_map_embedding_iff {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) {A : Finset W} :
    IsHamiltonianSubset G (A.map f.toEmbedding) ↔ IsHamiltonianSubset H A := by
  classical
  rw [isHamiltonianSubset_iff_exists_isHamiltonianCycle,
    isHamiltonianSubset_iff_exists_isHamiltonianCycle]
  let hiso : H.induce (A : Set W) ≃g G.induce ((A.map f.toEmbedding : Finset V) : Set V) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ x.2)⟩
          invFun := fun y ↦
            let hy := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
            ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
          left_inv := fun x ↦ Subtype.ext <| f.injective <|
            (Classical.choose_spec (Finset.mem_map.mp
              (Finset.mem_map_of_mem f.toEmbedding x.2))).2
          right_inv := fun y ↦ Subtype.ext <|
            (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_coe.mp y.2))).2 }
      map_rel_iff' := fun {x y} ↦ f.map_rel_iff }
  exact ⟨fun ⟨u, q, hq⟩ ↦ ⟨hiso.symm u, q.map hiso.symm.toHom, hq.map hiso.symm.bijective⟩,
    fun ⟨u, q, hq⟩ ↦ ⟨hiso u, q.map hiso.toHom, hq.map hiso.bijective⟩⟩

/-- The `Finset` of all Hamiltonian subsets of a finite simple graph `G`. -/
noncomputable def hamiltonianSubsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter (IsHamiltonianSubset G)

/-- Definitional characterization of `hamiltonianSubsets`. -/
theorem hamiltonianSubsets_def [Fintype V] (G : SimpleGraph V)
    [DecidablePred (IsHamiltonianSubset G)] :
    hamiltonianSubsets G = Finset.univ.filter (IsHamiltonianSubset G) := by
  classical ext A; simp [hamiltonianSubsets]

/-- Membership in `hamiltonianSubsets G` is equivalent to `IsHamiltonianSubset G A`. -/
@[simp, grind =]
theorem mem_hamiltonianSubsets_iff [Fintype V] {G : SimpleGraph V} {A : Finset V} :
    A ∈ hamiltonianSubsets G ↔ IsHamiltonianSubset G A := by
  classical simp [hamiltonianSubsets]

/-- The number $h(G)$ of Hamiltonian subsets of a finite simple graph `G`. -/
noncomputable def hamiltonianSubsetCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(hamiltonianSubsets G)

/-- Definitional unfolding of `hamiltonianSubsetCount`. -/
theorem hamiltonianSubsetCount_def [Fintype V] (G : SimpleGraph V) :
    hamiltonianSubsetCount G = #(hamiltonianSubsets G) := rfl

/-- The `Finset` of all Hamiltonian subsets of `G` containing a specified vertex `v`. -/
noncomputable def hamiltonianSubsetsContaining [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset (Finset V) := by
  classical exact (hamiltonianSubsets G).filter (v ∈ ·)

/-- Definitional characterization of `hamiltonianSubsetsContaining`. -/
theorem hamiltonianSubsetsContaining_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    hamiltonianSubsetsContaining G v = (hamiltonianSubsets G).filter (v ∈ ·) := by
  classical ext A; simp [hamiltonianSubsetsContaining]

/-- Membership in `hamiltonianSubsetsContaining G v`. -/
@[simp, grind =]
theorem mem_hamiltonianSubsetsContaining_iff [Fintype V] {G : SimpleGraph V} {v : V}
    {A : Finset V} :
    A ∈ hamiltonianSubsetsContaining G v ↔ IsHamiltonianSubset G A ∧ v ∈ A := by
  classical simp [hamiltonianSubsetsContaining]

/-- Every Hamiltonian subset containing `v` is a Hamiltonian subset of `G`. -/
theorem hamiltonianSubsetsContaining_subset [Fintype V] (G : SimpleGraph V) (v : V) :
    hamiltonianSubsetsContaining G v ⊆ hamiltonianSubsets G :=
  fun _ hA ↦ mem_hamiltonianSubsets_iff.mpr (mem_hamiltonianSubsetsContaining_iff.mp hA).1

/-- The number of Hamiltonian subsets of `G` containing `v`. -/
noncomputable def hamiltonianSubsetCountAt [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  #(hamiltonianSubsetsContaining G v)

/-- Definitional unfolding of `hamiltonianSubsetCountAt`. -/
theorem hamiltonianSubsetCountAt_def [Fintype V] (G : SimpleGraph V) (v : V) :
    hamiltonianSubsetCountAt G v = #(hamiltonianSubsetsContaining G v) := rfl

/-- The number of Hamiltonian subsets containing `v` is at most the total count $h(G)$. -/
theorem hamiltonianSubsetCountAt_le [Fintype V] (G : SimpleGraph V) (v : V) :
    hamiltonianSubsetCountAt G v ≤ hamiltonianSubsetCount G :=
  Finset.card_le_card (hamiltonianSubsetsContaining_subset G v)

/-- Monotonicity of `hamiltonianSubsets` under spanning subgraphs. -/
theorem hamiltonianSubsets_mono [Fintype V] {G G' : SimpleGraph V} (hle : G ≤ G') :
    hamiltonianSubsets G ⊆ hamiltonianSubsets G' :=
  fun _ hA ↦ mem_hamiltonianSubsets_iff.mpr ((mem_hamiltonianSubsets_iff.mp hA).mono hle)

/-- Monotonicity of $h(G)$ under spanning subgraphs. -/
theorem hamiltonianSubsetCount_mono [Fintype V] {G G' : SimpleGraph V} (hle : G ≤ G') :
    hamiltonianSubsetCount G ≤ hamiltonianSubsetCount G' :=
  Finset.card_le_card (hamiltonianSubsets_mono hle)

/-- Monotonicity of `hamiltonianSubsetsContaining` under spanning subgraphs. -/
theorem hamiltonianSubsetsContaining_mono [Fintype V] {G G' : SimpleGraph V} (hle : G ≤ G')
    (v : V) :
    hamiltonianSubsetsContaining G v ⊆ hamiltonianSubsetsContaining G' v :=
  fun _ hA ↦ mem_hamiltonianSubsetsContaining_iff.mpr
    ⟨(mem_hamiltonianSubsetsContaining_iff.mp hA).1.mono hle,
      (mem_hamiltonianSubsetsContaining_iff.mp hA).2⟩

/-- Monotonicity of `hamiltonianSubsetCountAt` under spanning subgraphs. -/
theorem hamiltonianSubsetCountAt_mono [Fintype V] {G G' : SimpleGraph V} (hle : G ≤ G') (v : V) :
    hamiltonianSubsetCountAt G v ≤ hamiltonianSubsetCountAt G' v :=
  Finset.card_le_card (hamiltonianSubsetsContaining_mono hle v)

/-- A copy `Copy H G` induces an injection on `hamiltonianSubsets`, so $h(H) \le h(G)$. -/
theorem hamiltonianSubsetCount_le_of_copy [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : Copy H G) :
    hamiltonianSubsetCount H ≤ hamiltonianSubsetCount G :=
  Finset.card_le_card_of_injOn (fun A ↦ A.map f.toEmbedding)
    (fun _ hA ↦ mem_hamiltonianSubsets_iff.mpr ((mem_hamiltonianSubsets_iff.mp hA).map_copy f))
    (fun _ _ _ _ heq ↦ Finset.map_injective f.toEmbedding heq)

/-- A copy `Copy H G` induces an injection on `hamiltonianSubsetsContaining`. -/
theorem hamiltonianSubsetCountAt_le_of_copy [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : Copy H G) (w : W) :
    hamiltonianSubsetCountAt H w ≤ hamiltonianSubsetCountAt G (f w) :=
  Finset.card_le_card_of_injOn (fun A ↦ A.map f.toEmbedding)
    (fun _ hA ↦ mem_hamiltonianSubsetsContaining_iff.mpr
      ⟨(mem_hamiltonianSubsetsContaining_iff.mp hA).1.map_copy f,
        Finset.mem_map_of_mem f.toEmbedding (mem_hamiltonianSubsetsContaining_iff.mp hA).2⟩)
    (fun _ _ _ _ heq ↦ Finset.map_injective f.toEmbedding heq)

/-- For any `H : G.Subgraph`, $h(H) \le h(G)$. -/
theorem hamiltonianSubsetCount_subgraph_le [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    [Fintype H.verts] :
    hamiltonianSubsetCount H.coe ≤ hamiltonianSubsetCount G :=
  hamiltonianSubsetCount_le_of_copy ⟨H.hom, Subtype.val_injective⟩

/-- For any `H : G.Subgraph` and `v : H.verts`, the vertex count in `H` is at most that in `G`. -/
theorem hamiltonianSubsetCountAt_subgraph_le [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    [Fintype H.verts] (v : H.verts) :
    hamiltonianSubsetCountAt H.coe v ≤ hamiltonianSubsetCountAt G v.1 :=
  hamiltonianSubsetCountAt_le_of_copy ⟨H.hom, Subtype.val_injective⟩ v

/-- Induced subgraph monotonicity: $h(G[S]) \le h(G)$. -/
theorem hamiltonianSubsetCount_induce_le [Fintype V] (G : SimpleGraph V) (s : Set V)
    [Fintype s] :
    hamiltonianSubsetCount (G.induce s) ≤ hamiltonianSubsetCount G :=
  hamiltonianSubsetCount_le_of_copy (Embedding.induce s).toCopy

/-- In the complete graph `⊤` on `V`, a subset `A` is Hamiltonian if and only if `3 ≤ #A`. -/
@[simp]
theorem isHamiltonianSubset_top_iff {A : Finset V} :
    IsHamiltonianSubset (⊤ : SimpleGraph V) A ↔ 3 ≤ #A := by
  classical
  rw [isHamiltonianSubset_iff_induce_isHamiltonian]
  refine ⟨fun h ↦ h.1, fun h3 ↦ ⟨h3, ?_⟩⟩
  let hiso : ((⊤ : SimpleGraph V).induce (A : Set V)) ≃g (⊤ : SimpleGraph (A : Set V)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {x y} ↦
        ⟨fun h hxy ↦ h (Subtype.ext hxy), fun h hxy ↦ h (congrArg Subtype.val hxy)⟩ }
  have hc : Fintype.card (A : Set V) = #A := Fintype.card_coe A
  have htop : (⊤ : SimpleGraph (A : Set V)).IsHamiltonian := isHamiltonian_top (by omega)
  intro hne1
  obtain ⟨u, q, hq⟩ := htop hne1
  exact ⟨hiso.symm u, q.map hiso.symm.toHom, hq.map hiso.symm.bijective⟩

/-- Exact formula for the number of Hamiltonian subsets of a complete graph `K_n`:
`h(K_n) = 2^n - 1 - n - n.choose 2`. -/
theorem hamiltonianSubsetCount_top [Fintype V] :
    hamiltonianSubsetCount (⊤ : SimpleGraph V) =
      2 ^ Fintype.card V - 1 - Fintype.card V - (Fintype.card V).choose 2 := by
  classical
  let n := Fintype.card V
  have hpart : ∀ k : ℕ,
      #((Finset.univ : Finset (Finset V)).filter fun A ↦ #A = k) = n.choose k := fun k ↦ by
    have hpow : (Finset.univ : Finset (Finset V)) = (Finset.univ : Finset V).powerset := by
      ext A; simp only [Finset.mem_univ, Finset.mem_powerset, Finset.subset_univ]
    rw [hpow, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ]
  have hsplit : (Finset.univ : Finset (Finset V)) =
      ((Finset.univ.filter fun A : Finset V ↦ #A = 0) ∪
        (Finset.univ.filter fun A : Finset V ↦ #A = 1) ∪
        (Finset.univ.filter fun A : Finset V ↦ #A = 2)) ∪
        hamiltonianSubsets (⊤ : SimpleGraph V) := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, mem_hamiltonianSubsets_iff,
      isHamiltonianSubset_top_iff, true_and, true_iff]
    omega
  have hdisj01 : Disjoint (Finset.univ.filter fun A : Finset V ↦ #A = 0)
      (Finset.univ.filter fun A : Finset V ↦ #A = 1) :=
    Finset.disjoint_left.mpr fun A h0 h1 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
  have hdisj01_2 : Disjoint
      ((Finset.univ.filter fun A : Finset V ↦ #A = 0) ∪
        (Finset.univ.filter fun A : Finset V ↦ #A = 1))
      (Finset.univ.filter fun A : Finset V ↦ #A = 2) :=
    Finset.disjoint_left.mpr fun A h01 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2; omega
  have hdisj_all : Disjoint
      ((Finset.univ.filter fun A : Finset V ↦ #A = 0) ∪
        (Finset.univ.filter fun A : Finset V ↦ #A = 1) ∪
        (Finset.univ.filter fun A : Finset V ↦ #A = 2))
      (hamiltonianSubsets (⊤ : SimpleGraph V)) :=
    Finset.disjoint_left.mpr fun A h012 h3 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, mem_hamiltonianSubsets_iff,
        isHamiltonianSubset_top_iff, true_and] at h012 h3; omega
  have hsum := congrArg Finset.card hsplit
  rw [show #(Finset.univ : Finset (Finset V)) = 2 ^ n by simp [n],
    Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisj01_2,
    Finset.card_union_of_disjoint hdisj01, hpart 0, hpart 1, hpart 2,
    Nat.choose_zero_right, Nat.choose_one_right] at hsum
  dsimp only [n] at hsum; rw [hamiltonianSubsetCount_def]; omega

/-- The spanning bipartite cut subgraph `G[S, V \ S]` retaining only edges of `G` with one
endpoint in `S` and the other outside `S`. -/
def bipartiteSubgraph (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,
    h.2.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

/-- Adjacency characterization for `bipartiteSubgraph G S`. -/
@[simp, grind =]
theorem bipartiteSubgraph_adj {G : SimpleGraph V} {S : Set V} {u v : V} :
    (bipartiteSubgraph G S).Adj u v ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)) := Iff.rfl

/-- Decidable adjacency instance for `bipartiteSubgraph G S`. -/
instance instDecidableRelBipartiteSubgraphAdj {G : SimpleGraph V} {S : Set V}
    [DecidableRel G.Adj] [DecidablePred (· ∈ S)] :
    DecidableRel (bipartiteSubgraph G S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S))))

/-- `bipartiteSubgraph G S` is a spanning subgraph of `G`. -/
theorem bipartiteSubgraph_le (G : SimpleGraph V) (S : Set V) :
    bipartiteSubgraph G S ≤ G := fun _ _ h ↦ h.1

/-- `#G.edgeFinset` splits as the sum of the edge counts of `G[S]`, `G[Sᶜ]`, and `G[S, V \ S]`. -/
theorem card_edgeFinset_eq_induce_add_bipartiteSubgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #G.edgeFinset =
      #(G.induce (S : Set V)).edgeFinset +
        #(G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset +
        #(bipartiteSubgraph G (S : Set V)).edgeFinset := by
  let E₁ := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S
  let E₂ := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ S
  let E₃ := (bipartiteSubgraph G (S : Set V)).edgeFinset
  have hE₃_eq : E₃ = G.edgeFinset.filter fun e ↦ ¬(∀ v ∈ e, v ∈ S) ∧ ¬(∀ v ∈ e, v ∉ S) := by
    ext e; induction e using Sym2.ind with | h u v =>
      simp only [E₃, mem_edgeFinset, mem_edgeSet, bipartiteSubgraph_adj, Finset.mem_filter,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_coe]; tauto
  have hcov : G.edgeFinset = E₁ ∪ E₂ ∪ E₃ := by
    ext e; simp only [E₁, E₂, hE₃_eq, Finset.mem_union, Finset.mem_filter]; tauto
  have hd12 : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    induction e using Sym2.ind with | h u v =>
      simp only [E₁, E₂, Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he₁ he₂
      exact he₂.2.1 he₁.2.1
  have hd12_3 : Disjoint (E₁ ∪ E₂) E₃ := Finset.disjoint_left.mpr fun e he12 he₃ ↦ by
    rw [hE₃_eq, Finset.mem_filter] at he₃
    rcases Finset.mem_union.mp he12 with h1 | h2
    · exact he₃.2.1 (Finset.mem_filter.mp h1).2
    · exact he₃.2.2 (Finset.mem_filter.mp h2).2
  have hbij : ∀ T : Finset V, #(G.induce (T : Set V)).edgeFinset =
      #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T) := fun T ↦
    Finset.card_bij (fun e _ ↦ e.map Subtype.val)
      (fun e he ↦ by
        induction e using Sym2.ind with | h a b =>
          have hab : G.Adj a.1 b.1 := (G.induce (T : Set V)).mem_edgeFinset.mp he
          refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab, fun v hv ↦ ?_⟩
          rcases (by simpa [Sym2.mem_iff] using hv : v = a.1 ∨ v = b.1) with rfl | rfl
          · exact a.2
          · exact b.2)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      (fun e he ↦ by
        induction e using Sym2.ind with | h a b =>
          simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff,
            forall_eq_or_imp, forall_eq] at he
          exact ⟨s(⟨a, he.2.1⟩, ⟨b, he.2.2⟩), by simpa [mem_edgeFinset] using he.1, by simp⟩)
  have hE₂ : #(G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset = #E₂ := by
    rw [hbij Sᶜ]; dsimp only [E₂]; congr 1; ext e; simp
  rw [hcov, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12, hbij S, hE₂]

private lemma count_alternating_walk {V : Type*} {G : SimpleGraph V} (S : Finset V)
    [DecidableEq V] :
    ∀ {u v : V} (p : (bipartiteSubgraph G (S : Set V)).Walk u v),
      2 * (p.support.dropLast.filter (· ∈ S)).length + (if v ∈ S then 1 else 0) =
        p.length + (if u ∈ S then 1 else 0) := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hflip : (a ∈ S) ↔ (b ∉ S) := by
      have hb := hadj.2; simp only [Finset.mem_coe] at hb; tauto
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q),
      List.filter_cons, Walk.length_cons]
    by_cases ha : a ∈ S
    · have hb : b ∉ S := hflip.mp ha
      simp only [decide_eq_true_iff, ha, hb, ↓reduceIte, List.length_cons] at ih ⊢
      omega
    · have hb : b ∈ S := by tauto
      simp only [decide_eq_true_iff, ha, hb, ↓reduceIte] at ih ⊢
      omega

/-- **Bipartite cycle half-intersection lemma**: if `A` is a Hamiltonian subset of the bipartite
cut subgraph `G[S, V \ S]`, then `2 * #(A ∩ S) = #A`. -/
theorem two_mul_card_inter_eq_card_of_isHamiltonianSubset_bipartiteSubgraph [DecidableEq V]
    {G : SimpleGraph V} {S A : Finset V}
    (hA : IsHamiltonianSubset (bipartiteSubgraph G (S : Set V)) A) :
    2 * #(A ∩ S) = #A := by
  obtain ⟨u, p, hp, hmem⟩ := hA
  have hdl_nodup : p.support.dropLast.Nodup := hp.nodup_dropLast_support
  have hperm := p.tail_support_perm_dropLast_support
  have hto_A : p.support.dropLast.toFinset = A := by
    ext v; rw [List.mem_toFinset, ← hperm.mem_iff, hmem]
  have hto_inter : (p.support.dropLast.filter (· ∈ S)).toFinset = A ∩ S := by
    ext v; simp [← hto_A]
  rw [← hto_inter, List.toFinset_card_of_nodup (hdl_nodup.filter _),
    ← hto_A, List.toFinset_card_of_nodup hdl_nodup, List.length_dropLast, p.length_support]
  have halt := count_alternating_walk S p
  omega

end HamiltonianSubsets

/-! ### 2. Subgraph Average Degree and the $\alpha$-Crux Function (`c_\alpha(G)`) -/

section Crux

variable {V W : Type*}

private lemma averageDegree_congr {U : Type*} (G : SimpleGraph U)
    (f₁ f₂ : Fintype U) (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.averageDegree U f₁ G d₁ = @SimpleGraph.averageDegree U f₂ G d₂ := by
  have hf : f₁ = f₂ := Subsingleton.elim _ _
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hf hd; rfl

/-- The average degree $d(H) = 2 |E(H)| / |V(H)|$ of a subgraph `H : G.Subgraph` of a finite
simple graph `G`, defaulting to `0` when `H.verts = ∅`. -/
noncomputable def subgraphAverageDegree [Fintype V] {G : SimpleGraph V} (H : G.Subgraph) : ℝ := by
  classical exact H.coe.averageDegree

/-- Unfolding `subgraphAverageDegree` to `H.coe.averageDegree`. -/
theorem subgraphAverageDegree_def [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    [Fintype H.verts] [DecidableRel H.coe.Adj] :
    subgraphAverageDegree H = H.coe.averageDegree := by
  classical exact averageDegree_congr H.coe _ _ _ _

/-- `subgraphAverageDegree H` is nonnegative. -/
theorem subgraphAverageDegree_nonneg [Fintype V] {G : SimpleGraph V} (H : G.Subgraph) :
    0 ≤ subgraphAverageDegree H := by
  classical rw [subgraphAverageDegree_def]; exact H.coe.averageDegree_nonneg

private lemma card_coe_edgeFinset_eq_ncard {G : SimpleGraph V} (H : G.Subgraph)
    [Fintype H.verts] [DecidableRel H.coe.Adj] :
    #H.coe.edgeFinset = H.edgeSet.ncard := by
  classical
  let s : Finset (Sym2 V) := H.coe.edgeFinset.map ⟨Sym2.map Subtype.val,
    Sym2.map.injective Subtype.val_injective⟩
  have hs : (s : Set (Sym2 V)) = H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [s, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk, mem_edgeFinset,
        Subgraph.mem_edgeSet]
      refine ⟨?_, fun huv ↦ ⟨s(⟨u, H.edge_vert huv⟩, ⟨v, H.edge_vert huv.symm⟩),
        (H.coe).mem_edgeSet.mpr huv, by simp⟩⟩
      rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | h a b =>
        have hab : H.Adj a.1 b.1 := (H.coe).mem_edgeSet.mp he'
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
  rw [← hs, Set.ncard_coe_finset, Finset.card_map]

/-- Cardinality-based formula `subgraphAverageDegree H = 2 * H.edgeSet.ncard / Nat.card H.verts`. -/
theorem subgraphAverageDegree_eq_two_mul_ncard_div [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) :
    subgraphAverageDegree H = (2 * (H.edgeSet.ncard : ℝ)) / (Nat.card H.verts : ℝ) := by
  classical
  rw [subgraphAverageDegree_def, SimpleGraph.averageDegree_def, card_coe_edgeFinset_eq_ncard,
    Nat.card_eq_fintype_card]

/-- Finset formula `subgraphAverageDegree H = 2 * #H.edgeSet.toFinset / #H.verts.toFinset`. -/
theorem subgraphAverageDegree_eq_two_mul_card_edgeFinset_div [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) [DecidablePred (· ∈ H.verts)] [Fintype H.edgeSet] :
    subgraphAverageDegree H = (2 * (#H.edgeSet.toFinset : ℝ)) / (#H.verts.toFinset : ℝ) := by
  rw [subgraphAverageDegree_eq_two_mul_ncard_div]
  have he : H.edgeSet.ncard = #H.edgeSet.toFinset := by
    rw [← Set.ncard_coe_finset H.edgeSet.toFinset, Set.coe_toFinset]
  have hv : Nat.card H.verts = #H.verts.toFinset := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rw [he, hv]

/-- The top subgraph `⊤ : G.Subgraph` has the same average degree as `G`. -/
@[simp]
theorem subgraphAverageDegree_top [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    subgraphAverageDegree (⊤ : G.Subgraph) = G.averageDegree := by
  classical
  rw [subgraphAverageDegree_def]
  exact (Subgraph.topIso (G := G)).averageDegree_eq.trans (averageDegree_congr G _ _ _ _)

/-- For any vertex set `S : Finset V`, `(⊤ : G.Subgraph).induce S` has average degree
`G.inducedAverageDegree S`. -/
theorem subgraphAverageDegree_induce_top [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    subgraphAverageDegree ((⊤ : G.Subgraph).induce (S : Set V)) = G.inducedAverageDegree S := by
  classical
  rw [subgraphAverageDegree_def, G.inducedAverageDegree_eq_averageDegree_induce]
  have hmem : ∀ v : V, v ∈ ((⊤ : G.Subgraph).induce (S : Set V)).verts ↔ v ∈ (S : Set V) :=
    fun v ↦ by simp
  let hiso : ((⊤ : G.Subgraph).induce (S : Set V)).coe ≃g G.induce (S : Set V) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩
          invFun := fun y ↦ ⟨y.1, (hmem y.1).mpr y.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ ⟨(hmem x.1).mp x.2, (hmem y.1).mp y.2, h⟩, fun h ↦ h.2.2⟩ }
  exact hiso.averageDegree_eq.trans (averageDegree_congr _ _ _ _ _)

/-- Any subgraph `H : G.Subgraph` has average degree at most `G.inducedAverageDegree` on its
vertex set `H.verts.toFinset`. -/
theorem subgraphAverageDegree_le_inducedAverageDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : G.Subgraph) [DecidablePred (· ∈ H.verts)] :
    subgraphAverageDegree H ≤ G.inducedAverageDegree H.verts.toFinset := by
  classical
  rw [← subgraphAverageDegree_induce_top G H.verts.toFinset,
    subgraphAverageDegree_eq_two_mul_ncard_div, subgraphAverageDegree_eq_two_mul_ncard_div]
  have hverts : ((⊤ : G.Subgraph).induce (H.verts.toFinset : Set V)).verts = H.verts := by simp
  rw [hverts]
  have hsub : H.edgeSet ⊆ ((⊤ : G.Subgraph).induce (H.verts.toFinset : Set V)).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [Subgraph.mem_edgeSet] at he ⊢
      simp [Subgraph.induce_adj, H.edge_vert he, H.edge_vert he.symm, H.adj_sub he]
  have hle : (H.edgeSet.ncard : ℝ) ≤
      (((⊤ : G.Subgraph).induce (H.verts.toFinset : Set V)).edgeSet.ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub)
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- A subgraph `H : G.Subgraph` is an *$\alpha$-crux* of `G` if `H` has a nonempty vertex set and
average degree $d(H) \ge \alpha \cdot d(G)$. -/
def IsAlphaCrux [Fintype V] (G : SimpleGraph V) (α : ℝ) (H : G.Subgraph) : Prop := by
  classical exact H.verts.Nonempty ∧ α * G.averageDegree ≤ subgraphAverageDegree H

/-- Unfolding `IsAlphaCrux` with an explicit `[DecidableRel G.Adj]` instance. -/
theorem isAlphaCrux_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (H : G.Subgraph) :
    IsAlphaCrux G α H = (H.verts.Nonempty ∧ α * G.averageDegree ≤ subgraphAverageDegree H) :=
  congrArg (fun d ↦ H.verts.Nonempty ∧ α * d ≤ subgraphAverageDegree H)
    (averageDegree_congr G _ _ _ _)

/-- Equivalence characterization of `IsAlphaCrux`. -/
@[grind =]
theorem isAlphaCrux_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}
    {H : G.Subgraph} :
    IsAlphaCrux G α H ↔ H.verts.Nonempty ∧ α * G.averageDegree ≤ subgraphAverageDegree H := by
  rw [isAlphaCrux_def]

/-- On a nonempty finite graph, `⊤ : G.Subgraph` is an $\alpha$-crux whenever $\alpha \le 1$. -/
theorem isAlphaCrux_top [Fintype V] [Nonempty V] (G : SimpleGraph V) {α : ℝ} (hα : α ≤ 1) :
    IsAlphaCrux G α (⊤ : G.Subgraph) := by
  classical
  rw [isAlphaCrux_iff, subgraphAverageDegree_top]
  exact ⟨Set.univ_nonempty, by nlinarith [G.averageDegree_nonneg]⟩

/-- The *$\alpha$-crux function* $c_\alpha(G)$, defined as the minimum order $|V(H)|$ among all
$\alpha$-cruxes `H : G.Subgraph` of `G`. -/
noncomputable def cruxOrder [Fintype V] (G : SimpleGraph V) (α : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ H : G.Subgraph, IsAlphaCrux G α H ∧ Nat.card H.verts = k}

/-- Definitional unfolding of `cruxOrder`. -/
theorem cruxOrder_def [Fintype V] (G : SimpleGraph V) (α : ℝ) :
    cruxOrder G α = sInf {k : ℕ | ∃ H : G.Subgraph, IsAlphaCrux G α H ∧ Nat.card H.verts = k} :=
  rfl

/-- Any $\alpha$-crux `H` of `G` has vertex count at least `cruxOrder G α`. -/
theorem cruxOrder_le_card_of_isAlphaCrux [Fintype V] {G : SimpleGraph V} {α : ℝ}
    {H : G.Subgraph} (hH : IsAlphaCrux G α H) :
    cruxOrder G α ≤ Nat.card H.verts :=
  Nat.sInf_le ⟨H, hH, rfl⟩

/-- Attainment of `cruxOrder`: on a nonempty finite graph with $\alpha \le 1$, there exists an
$\alpha$-crux `H : G.Subgraph` of order `cruxOrder G α`. -/
theorem exists_isAlphaCrux_card_eq_cruxOrder [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {α : ℝ} (hα : α ≤ 1) :
    ∃ H : G.Subgraph, IsAlphaCrux G α H ∧ Nat.card H.verts = cruxOrder G α :=
  Nat.sInf_mem (s := {k : ℕ | ∃ H : G.Subgraph, IsAlphaCrux G α H ∧ Nat.card H.verts = k})
    ⟨Fintype.card V, ⟨⊤, isAlphaCrux_top G hα, by simp⟩⟩

/-- On a nonempty finite graph with $\alpha \le 1$, `1 ≤ cruxOrder G α`. -/
theorem one_le_cruxOrder [Fintype V] [Nonempty V] (G : SimpleGraph V) {α : ℝ} (hα : α ≤ 1) :
    1 ≤ cruxOrder G α := by
  classical
  obtain ⟨H, hH, hcard⟩ := exists_isAlphaCrux_card_eq_cruxOrder G hα
  rw [← hcard]
  have : Nonempty H.verts := (isAlphaCrux_iff.mp hH).1.to_subtype
  exact Nat.card_pos

/-- On a nonempty finite graph with $\alpha \le 1$, `cruxOrder G α ≤ Fintype.card V`. -/
theorem cruxOrder_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V) {α : ℝ} (hα : α ≤ 1) :
    cruxOrder G α ≤ Fintype.card V := by
  simpa using cruxOrder_le_card_of_isAlphaCrux (isAlphaCrux_top G hα)

/-- Minimum crux order over all nonempty subgraphs coincides with minimum crux order over all
nonempty induced subgraphs `S : Finset V`. -/
theorem cruxOrder_eq_inf_induce [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    cruxOrder G α =
      sInf {k : ℕ | ∃ S : Finset V, S.Nonempty ∧ α * G.averageDegree ≤ G.inducedAverageDegree S ∧
        #S = k} := by
  classical
  rw [cruxOrder_def]; congr 1; ext k; constructor
  · rintro ⟨H, hH, rfl⟩
    rw [isAlphaCrux_iff] at hH
    refine ⟨H.verts.toFinset, Set.toFinset_nonempty.mpr hH.1,
      hH.2.trans (subgraphAverageDegree_le_inducedAverageDegree G H), ?_⟩
    rw [← Set.ncard_coe_finset H.verts.toFinset, Set.coe_toFinset, Nat.card_coe_set_eq]
  · rintro ⟨S, hSne, hSdeg, rfl⟩
    let H : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
    have hH : IsAlphaCrux G α H :=
      isAlphaCrux_iff.mpr ⟨by simpa [H] using hSne, by rwa [subgraphAverageDegree_induce_top]⟩
    have hcard : Nat.card H.verts = #S := by
      have hc : Fintype.card (S : Set V) = #S := Fintype.card_coe S
      change Nat.card (S : Set V) = #S
      rwa [Nat.card_eq_fintype_card]
    exact ⟨H, hH, hcard⟩

/-- Any nonempty induced subgraph `S : Finset V` with `α * d(G) ≤ G.inducedAverageDegree S` gives
`cruxOrder G α ≤ #S`. -/
theorem cruxOrder_le_card_of_inducedAverageDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : ℝ} {S : Finset V} (hS : S.Nonempty)
    (hdeg : α * G.averageDegree ≤ G.inducedAverageDegree S) :
    cruxOrder G α ≤ #S := by
  rw [cruxOrder_eq_inf_induce]; exact Nat.sInf_le ⟨S, hS, hdeg, rfl⟩

/-- Attainment of `cruxOrder` by a nonempty vertex subset `S : Finset V`. -/
theorem exists_finset_card_eq_cruxOrder [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα : α ≤ 1) :
    ∃ S : Finset V, S.Nonempty ∧ α * G.averageDegree ≤ G.inducedAverageDegree S ∧
      #S = cruxOrder G α := by
  let T : Set ℕ :=
    {k : ℕ | ∃ S : Finset V, S.Nonempty ∧ α * G.averageDegree ≤ G.inducedAverageDegree S ∧ #S = k}
  have hTne : T.Nonempty := ⟨Fintype.card V, ⟨Finset.univ, Finset.univ_nonempty,
    by simpa using mul_le_of_le_one_left G.averageDegree_nonneg hα, Finset.card_univ⟩⟩
  have hmem : sInf T ∈ T := Nat.sInf_mem hTne
  rwa [← cruxOrder_eq_inf_induce] at hmem

/-- If `H'` embeds into `G` via `Copy H' G` on a nonempty vertex set `W` and satisfies
`α * G.averageDegree ≤ H'.averageDegree`, then `cruxOrder G α ≤ Fintype.card W`. -/
theorem cruxOrder_le_card_of_copy [Fintype W] [Nonempty W] [Fintype V] {H' : SimpleGraph W}
    {G : SimpleGraph V} [DecidableRel H'.Adj] [DecidableRel G.Adj] (f : Copy H' G) {α : ℝ}
    (hdeg : α * G.averageDegree ≤ H'.averageDegree) :
    cruxOrder G α ≤ Fintype.card W := by
  classical
  let H : G.Subgraph := (⊤ : H'.Subgraph).map f.toHom
  have hverts : H.verts = Set.range ⇑f.toHom := by simp [H]
  have hinj : Injective ⇑f.toHom := f.injective
  have hne : H.verts.Nonempty := hverts ▸ Set.range_nonempty ⇑f.toHom
  have hcard : Nat.card H.verts = Fintype.card W := by
    rw [hverts, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card]
  have hedge : #H'.edgeFinset ≤ H.edgeSet.ncard := by
    let g : H'.edgeFinset → H.edgeSet := fun e ↦
      ⟨e.1.map f, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | h u v =>
          have huv : H'.Adj u v := H'.mem_edgeFinset.mp he
          exact Subgraph.mem_edgeSet.mpr ⟨u, v, huv, rfl, rfl⟩⟩
    have hg_inj : Injective g := fun _ _ h ↦
      Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h))
    have hle := Nat.card_le_card_of_injective g hg_inj
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hle
  have hdegH : H'.averageDegree ≤ subgraphAverageDegree H := by
    rw [SimpleGraph.averageDegree_def, subgraphAverageDegree_eq_two_mul_ncard_div, hcard]
    have hle : (#H'.edgeFinset : ℝ) ≤ (H.edgeSet.ncard : ℝ) := Nat.cast_le.mpr hedge
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact hcard ▸ cruxOrder_le_card_of_isAlphaCrux (isAlphaCrux_iff.mpr ⟨hne, hdeg.trans hdegH⟩)

/-- Monotonicity of `cruxOrder` in $\alpha$: if $\alpha \le \alpha' \le 1$, then
`cruxOrder G α ≤ cruxOrder G α'`. -/
theorem cruxOrder_mono [Fintype V] [Nonempty V] (G : SimpleGraph V) {α α' : ℝ}
    (hle : α ≤ α') (hα' : α' ≤ 1) :
    cruxOrder G α ≤ cruxOrder G α' := by
  classical
  obtain ⟨H, hH, hcard⟩ := exists_isAlphaCrux_card_eq_cruxOrder G hα'
  rw [isAlphaCrux_iff] at hH
  exact hcard ▸ cruxOrder_le_card_of_isAlphaCrux
    (isAlphaCrux_iff.mpr ⟨hH.1,
      (mul_le_mul_of_nonneg_right hle G.averageDegree_nonneg).trans hH.2⟩)

/-- Every finite simple graph on a nonempty vertex set satisfies `G.averageDegree ≤ |V| - 1`. -/
theorem averageDegree_le_card_sub_one [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.averageDegree ≤ (Fintype.card V : ℝ) - 1 := by
  classical
  exact (SimpleGraph.averageDegree_mono (le_top : G ≤ ⊤)).trans SimpleGraph.averageDegree_top.le

/-- Degree lower bound on the crux: for $\alpha \le 1$ on a nonempty finite graph,
$\alpha d(G) + 1 \le c_\alpha(G)$. -/
theorem mul_averageDegree_add_one_le_cruxOrder [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα : α ≤ 1) :
    α * G.averageDegree + 1 ≤ (cruxOrder G α : ℝ) := by
  obtain ⟨S, hSne, hSdeg, hScard⟩ := exists_finset_card_eq_cruxOrder G hα
  have : Nonempty (S : Set V) := hSne.to_subtype
  have htop : (G.induce (S : Set V)).averageDegree ≤ (Fintype.card (S : Set V) : ℝ) - 1 :=
    averageDegree_le_card_sub_one (G.induce (S : Set V))
  have hcS : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  rw [← G.inducedAverageDegree_eq_averageDegree_induce, hcS, hScard] at htop
  linarith

private lemma sum_powersetCard_filter_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {k : ℕ} (hk2 : 2 ≤ k) :
    (∑ T ∈ S.powersetCard k, ∑ u ∈ T, (#(T.filter (G.Adj u)) : ℝ)) =
      (((#S - 2).choose (k - 2) : ℕ) : ℝ) * ∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ) := by
  classical
  have hlhs : (∑ T ∈ S.powersetCard k, ∑ u ∈ T, (#(T.filter (G.Adj u)) : ℝ)) =
      ∑ T ∈ S.powersetCard k, ∑ u ∈ S, ∑ v ∈ S,
        if u ∈ T ∧ v ∈ T ∧ G.Adj u v then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun T hT ↦ by
      have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      rw [← Finset.sum_subset hTS (fun u _ huT ↦ by simp [huT])]
      refine Finset.sum_congr rfl fun u huT ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum,
        ← Finset.sum_subset hTS (fun v _ hvT ↦ by simp [hvT])]
      exact Finset.sum_congr rfl fun v hvT ↦ by simp [huT, hvT]
  rw [hlhs, Finset.sum_comm,
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u huS ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hvS ↦ ?_
  by_cases hadj : G.Adj u v
  · have hne : u ≠ v := G.ne_of_adj hadj
    let S' := (S.erase u).erase v
    have hcardS' : #S' = #S - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hvS⟩),
        Finset.card_erase_of_mem huS]; omega
    have hcount : #((S.powersetCard k).filter fun T ↦ u ∈ T ∧ v ∈ T) =
        (#S - 2).choose (k - 2) := by
      rw [← hcardS', ← Finset.card_powersetCard (k - 2) S']
      refine Finset.card_bij (fun T _ ↦ (T.erase u).erase v)
        (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_) (fun U hU ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · simp only [S', Finset.mem_erase] at hx ⊢
          exact ⟨hx.1, hx.2.1, hT.1.1 hx.2.2⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hT.2.2⟩),
            Finset.card_erase_of_mem hT.2.1, hT.1.2]; omega
      · simp only [Finset.mem_filter] at hT₁ hT₂
        have h1 : insert u (insert v ((T₁.erase u).erase v)) = T₁ := by
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hT₁.2.2⟩),
            Finset.insert_erase hT₁.2.1]
        have h2 : insert u (insert v ((T₂.erase u).erase v)) = T₂ := by
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hT₂.2.2⟩),
            Finset.insert_erase hT₂.2.1]
        rw [← h1, ← h2, heq]
      · rw [Finset.mem_powersetCard] at hU
        have huU : u ∉ U := fun h ↦ by have := hU.1 h; simp [S', Finset.mem_erase] at this
        have hvU : v ∉ U := fun h ↦ (Finset.mem_erase.mp (hU.1 h)).1 rfl
        have hu_iv : u ∉ insert v U := by simp [hne, huU]
        refine ⟨insert u (insert v U), ?_, by
          simp only [Finset.erase_insert hu_iv, Finset.erase_insert hvU]⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨fun x hx ↦ ?_, ?_⟩, Finset.mem_insert_self u _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self v U)⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact huS
          · rcases Finset.mem_insert.mp hx' with rfl | hxU
            · exact hvS
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hU.1 hxU))
        · rw [Finset.card_insert_of_notMem hu_iv, Finset.card_insert_of_notMem hvU, hU.2]; omega
    have hlhs_v : (∑ T ∈ S.powersetCard k, if u ∈ T ∧ v ∈ T ∧ G.Adj u v then (1 : ℝ) else 0) =
        (#((S.powersetCard k).filter fun T ↦ u ∈ T ∧ v ∈ T) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun T _ ↦ by simp [hadj]
    rw [hlhs_v, hcount]; simp [hadj]
  · simp [hadj]

/-- **Crux scaling bound** (natural-number `Nat.ceil` form): for every nonempty finite simple
graph `G` and $0 < \alpha \le \alpha' \le 1$,
$$c_\alpha(G) \le \left\lceil \frac{\alpha}{\alpha'}(c_{\alpha'}(G) - 1) + 1 \right\rceil.$$ -/
theorem cruxOrder_le_ceil_of_lt_nat [Fintype V] [Nonempty V] (G : SimpleGraph V) {α α' : ℝ}
    (hα : 0 < α) (hαα' : α ≤ α') (hα' : α' ≤ 1) :
    cruxOrder G α ≤ Nat.ceil ((α / α') * ((cruxOrder G α' : ℝ) - 1) + 1) := by
  classical
  have hα'_pos : 0 < α' := hα.trans_le hαα'
  obtain ⟨S, hSne, hSdeg, hScard⟩ := exists_finset_card_eq_cruxOrder G hα'
  set n' := cruxOrder G α'
  have hn'1 : 1 ≤ n' := one_le_cruxOrder G hα'
  set x : ℝ := (α / α') * ((n' : ℝ) - 1) + 1
  set k : ℕ := Nat.ceil x
  have hn'_real : (1 : ℝ) ≤ (n' : ℝ) := Nat.one_le_cast.mpr hn'1
  have hx_ge_one : 1 ≤ x := by
    have : 0 ≤ α / α' := div_nonneg hα.le hα'_pos.le
    dsimp only [x]; nlinarith
  have hk_ge_one : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hk_le_n' : k ≤ n' := Nat.ceil_le.mpr <| by
    have : α / α' ≤ 1 := (div_le_one hα'_pos).mpr hαα'
    dsimp only [x]; nlinarith
  by_cases hk1 : k = 1
  · have hn'1_eq : n' = 1 := by
      by_contra hne
      have hn'2_r : (2 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (by omega : 2 ≤ n')
      have hx_gt : 1 < x := by
        have hpos : 0 < (α / α') * ((n' : ℝ) - 1) := mul_pos (div_pos hα hα'_pos) (by linarith)
        dsimp only [x]; linarith
      have hceil_ge : (1 : ℝ) < (k : ℝ) := hx_gt.trans_le (Nat.le_ceil x)
      rw [hk1, Nat.cast_one] at hceil_ge; exact lt_irrefl _ hceil_ge
    have hS_deg0 : G.inducedAverageDegree S = 0 := by
      rw [SimpleGraph.inducedAverageDegree_eq_two_mul_card_edgeFinset_div]
      have hcard_le : #(G.induce (S : Set V)).edgeFinset ≤ (Fintype.card (S : Set V)).choose 2 :=
        SimpleGraph.card_edgeFinset_le_card_choose_two
      have hcS : Fintype.card (S : Set V) = #S := Fintype.card_coe S
      rw [hcS, hScard, hn'1_eq] at hcard_le
      have hzero : #(G.induce (S : Set V)).edgeFinset = 0 := by simpa using hcard_le
      simp [hzero]
    have hdG0 : G.averageDegree = 0 := by
      rw [hS_deg0] at hSdeg; nlinarith [G.averageDegree_nonneg]
    have hScrux : α * G.averageDegree ≤ G.inducedAverageDegree S := by rw [hdG0, hS_deg0, mul_zero]
    have hle := cruxOrder_le_card_of_inducedAverageDegree hSne hScrux
    omega
  · have hk2 : 2 ≤ k := by omega
    have hn'2 : 2 ≤ n' := hk2.trans hk_le_n'
    have hpow_ne : (S.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
    have hchoose_real :
        (n'.choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) =
          ((n' : ℝ) * ((n' : ℝ) - 1)) * ((n' - 2).choose (k - 2) : ℝ) := by
      have hcm := Nat.choose_mul (n := n') (k := k) (s := 2) hk2
      have hk_c2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have hn_c2 : 2 * n'.choose 2 = n' * (n' - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n').two_dvd
      have hid : n'.choose k * (k * (k - 1)) = (n' * (n' - 1)) * (n' - 2).choose (k - 2) := by
        calc n'.choose k * (k * (k - 1))
            = 2 * (n'.choose k * k.choose 2) := by rw [← hk_c2]; ring
          _ = 2 * (n'.choose 2 * (n' - 2).choose (k - 2)) := by rw [hcm]
          _ = (n' * (n' - 1)) * (n' - 2).choose (k - 2) := by rw [← hn_c2]; ring
      have hcast : ((n'.choose k * (k * (k - 1)) : ℕ) : ℝ) =
          (((n' * (n' - 1)) * (n' - 2).choose (k - 2) : ℕ) : ℝ) := by exact_mod_cast hid
      push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ n')] at hcast
      exact hcast
    have hsum_deg :
        ((n' : ℝ) - 1) * (∑ T ∈ S.powersetCard k, (k : ℝ) * G.inducedAverageDegree T) =
          (n'.choose k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * G.inducedAverageDegree S := by
      have hlhs_eq : (∑ T ∈ S.powersetCard k, (k : ℝ) * G.inducedAverageDegree T) =
          ∑ T ∈ S.powersetCard k, ∑ u ∈ T, (#(T.filter (G.Adj u)) : ℝ) :=
        Finset.sum_congr rfl fun T hT ↦ by
          rw [SimpleGraph.inducedAverageDegree_def, (Finset.mem_powersetCard.mp hT).2,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      have hS_sum : ∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ) = (n' : ℝ) * G.inducedAverageDegree S := by
        rw [SimpleGraph.inducedAverageDegree_def, hScard,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      rw [hlhs_eq, sum_powersetCard_filter_adj G S hk2, hScard, hS_sum]
      linear_combination G.inducedAverageDegree S * hchoose_real.symm
    have hk_bound : α * ((n' : ℝ) - 1) ≤ α' * ((k : ℝ) - 1) := by
      have hx_le_k : (α / α') * ((n' : ℝ) - 1) + 1 ≤ (k : ℝ) := Nat.le_ceil x
      have hmul := mul_le_mul_of_nonneg_left (by linarith : (α / α') * ((n' : ℝ) - 1) ≤ (k : ℝ) - 1)
        hα'_pos.le
      have hcancel : α' * ((α / α') * ((n' : ℝ) - 1)) = α * ((n' : ℝ) - 1) := by
        field_simp [hα'_pos.ne']
      linarith
    have hsum_ge :
        #(S.powersetCard k) * (α * G.averageDegree) ≤
          ∑ T ∈ S.powersetCard k, G.inducedAverageDegree T := by
      rw [Finset.card_powersetCard, hScard]
      have hn'1_pos : (0 : ℝ) < (n' : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'2
        linarith
      have hprod_pos : (0 : ℝ) < ((n' : ℝ) - 1) * (k : ℝ) :=
        mul_pos hn'1_pos (by exact_mod_cast (by omega : 0 < k))
      refine le_of_mul_le_mul_left ?_ hprod_pos
      have hrhs : (((n' : ℝ) - 1) * (k : ℝ)) * (∑ T ∈ S.powersetCard k, G.inducedAverageDegree T) =
          (n'.choose k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * G.inducedAverageDegree S := by
        rw [show (((n' : ℝ) - 1) * (k : ℝ)) * (∑ T ∈ S.powersetCard k, G.inducedAverageDegree T) =
          ((n' : ℝ) - 1) * (∑ T ∈ S.powersetCard k, (k : ℝ) * G.inducedAverageDegree T) by
            rw [← Finset.mul_sum]; ring, hsum_deg]
      rw [hrhs]
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hc_nn : (0 : ℝ) ≤ (n'.choose k : ℝ) * (k : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hSdeg (mul_nonneg hc_nn hk1_nn)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_bound hc_nn)
        G.averageDegree_nonneg
      linarith
    have hex : ∃ T ∈ S.powersetCard k, α * G.averageDegree ≤ G.inducedAverageDegree T := by
      by_contra hnone; push Not at hnone
      have hlt := Finset.sum_lt_sum_of_nonempty hpow_ne hnone
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      exact hlt.not_ge hsum_ge
    obtain ⟨T, hTmem, hTdeg⟩ := hex
    exact (Finset.mem_powersetCard.mp hTmem).2 ▸
      cruxOrder_le_card_of_inducedAverageDegree (Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp hTmem).2]; omega)) hTdeg

/-- **Crux scaling bound** (`ℤ`-ceiling form): for every nonempty finite simple graph `G` and
$0 < \alpha < \alpha' \le 1$,
$(c_\alpha(G) : \mathbb{Z}) \le \lceil (\alpha / \alpha')(c_{\alpha'}(G) - 1) + 1 \rceil$. -/
theorem cruxOrder_le_ceil_of_lt [Fintype V] [Nonempty V] (G : SimpleGraph V) {α α' : ℝ}
    (hα : 0 < α) (hαα' : α < α') (hα' : α' ≤ 1) :
    (cruxOrder G α : ℤ) ≤ ⌈(α / α') * ((cruxOrder G α' : ℝ) - 1) + 1⌉ := by
  have hnat := cruxOrder_le_ceil_of_lt_nat G hα hαα'.le hα'
  have hnn : 0 ≤ (α / α') * ((cruxOrder G α' : ℝ) - 1) + 1 := by
    have hn'1 : (1 : ℝ) ≤ (cruxOrder G α' : ℝ) := Nat.one_le_cast.mpr (one_le_cruxOrder G hα')
    have hdiv : 0 ≤ α / α' := div_nonneg hα.le (hα.trans hαα').le
    nlinarith
  have hz : (cruxOrder G α : ℤ) ≤ (Nat.ceil ((α / α') * ((cruxOrder G α' : ℝ) - 1) + 1) : ℤ) :=
    Int.ofNat_le.mpr hnat
  rwa [Int.natCast_ceil_eq_ceil hnn] at hz

/-- **Crux order upper bound in terms of $|V|$** (`Nat.ceil` form): for $0 < \alpha \le 1$,
$c_\alpha(G) \le \lceil \alpha(|V| - 1) + 1 \rceil$. -/
theorem cruxOrder_le_ceil_card [Fintype V] [Nonempty V] (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    cruxOrder G α ≤ Nat.ceil (α * ((Fintype.card V : ℝ) - 1) + 1) := by
  calc cruxOrder G α
      ≤ Nat.ceil ((α / 1) * ((cruxOrder G 1 : ℝ) - 1) + 1) :=
        cruxOrder_le_ceil_of_lt_nat G hα hα1 le_rfl
    _ ≤ Nat.ceil (α * ((Fintype.card V : ℝ) - 1) + 1) := by
        apply Nat.ceil_mono
        rw [div_one]
        have hle : (cruxOrder G 1 : ℝ) ≤ (Fintype.card V : ℝ) :=
          Nat.cast_le.mpr (cruxOrder_le_card G le_rfl)
        nlinarith

/-- **Crux order upper bound in terms of $|V|$** (`ℤ`-ceiling form): for $0 < \alpha \le 1$,
$(c_\alpha(G) : \mathbb{Z}) \le \lceil \alpha(|V| - 1) + 1 \rceil$. -/
theorem cruxOrder_le_intCeil_card [Fintype V] [Nonempty V] (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    (cruxOrder G α : ℤ) ≤ ⌈α * ((Fintype.card V : ℝ) - 1) + 1⌉ := by
  have hnat := cruxOrder_le_ceil_card G hα hα1
  have hnn : 0 ≤ α * ((Fintype.card V : ℝ) - 1) + 1 := by
    have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    nlinarith
  have hz : (cruxOrder G α : ℤ) ≤ (Nat.ceil (α * ((Fintype.card V : ℝ) - 1) + 1) : ℤ) :=
    Int.ofNat_le.mpr hnat
  rwa [Int.natCast_ceil_eq_ceil hnn] at hz

end Crux

/-! ### 3. $(n, d, \lambda)$-Graphs, Expander Mixing, and Linear Crux Lower Bounds -/

section NDLambdaGraphs

variable {V : Type*}

private lemma adjEigenvalues_congr_inst [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjEigenvalues V _ d₁ G r₁ = @SimpleGraph.adjEigenvalues V _ d₂ G r₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr; rfl

private lemma isRegularOfDegree_congr_inst {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @SimpleGraph.IsRegularOfDegree V G l₁ d ↔ @SimpleGraph.IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl; rfl

/-- A finite simple graph `G` on `V` is an *$(n, d, \lambda)$-graph* if $|V| = n$, `G` is
$d$-regular, and every nontrivial real adjacency eigenvalue (`0 < i`) satisfies
`|\mu_i| \le |\lambda|`. -/
def IsNDLambdaGraph [Fintype V] (G : SimpleGraph V) (n d : ℕ) (lam : ℝ) : Prop := by
  classical
  exact Fintype.card V = n ∧ G.IsRegularOfDegree d ∧
    ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ |lam|

/-- Equivalence characterization of `IsNDLambdaGraph` with explicit instances. -/
@[grind =]
theorem isNDLambdaGraph_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d : ℕ) (lam : ℝ) :
    IsNDLambdaGraph G n d lam ↔
      Fintype.card V = n ∧ G.IsRegularOfDegree d ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ |lam| := by
  classical
  simp only [IsNDLambdaGraph, isRegularOfDegree_congr_inst inferInstance _,
    adjEigenvalues_congr_inst inferInstance _ inferInstance _]

/-- Definitional equality for `IsNDLambdaGraph`. -/
theorem isNDLambdaGraph_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d : ℕ) (lam : ℝ) :
    IsNDLambdaGraph G n d lam =
      (Fintype.card V = n ∧ G.IsRegularOfDegree d ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ |lam|) :=
  propext (isNDLambdaGraph_iff G n d lam)

/-- Vertex-count projection from `IsNDLambdaGraph`. -/
theorem IsNDLambdaGraph.card_eq [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ}
    (h : IsNDLambdaGraph G n d lam) : Fintype.card V = n := by
  classical exact ((isNDLambdaGraph_iff G n d lam).mp h).1

/-- Regularity projection from `IsNDLambdaGraph`. -/
theorem IsNDLambdaGraph.isRegularOfDegree [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {n d : ℕ} {lam : ℝ} (h : IsNDLambdaGraph G n d lam) : G.IsRegularOfDegree d := by
  classical
  exact (isRegularOfDegree_congr_inst _ _ d).mpr ((isNDLambdaGraph_iff G n d lam).mp h).2.1

/-- Eigenvalue bound projection from `IsNDLambdaGraph`. -/
theorem IsNDLambdaGraph.abs_adjEigenvalues_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d : ℕ} {lam : ℝ} (h : IsNDLambdaGraph G n d lam)
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    |G.adjEigenvalues i| ≤ |lam| :=
  ((isNDLambdaGraph_iff G n d lam).mp h).2.2 i hi

/-- The exact second-largest adjacency eigenvalue in absolute value (`0` when `|V| ≤ 1`). -/
noncomputable def secondAbsEigenvalue [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < (i : ℕ)).Nonempty then
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < (i : ℕ)).sup' h
      (fun i ↦ |G.adjEigenvalues i|)
  else 0

/-- Every $d$-regular finite graph is an $(n, d, \lambda)$-graph for
`lam = secondAbsEigenvalue G`. -/
theorem isNDLambdaGraph_secondAbsEigenvalue [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    IsNDLambdaGraph G (Fintype.card V) d (secondAbsEigenvalue G) := by
  classical
  rw [isNDLambdaGraph_iff]
  refine ⟨rfl, (isRegularOfDegree_congr_inst _ _ d).mp hreg, fun i hi ↦ ?_⟩
  have hmem : i ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 0 < (j : ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hne : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 0 < (j : ℕ)).Nonempty := ⟨i, hmem⟩
  have hval : secondAbsEigenvalue G =
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 0 < (j : ℕ)).sup' hne
        (fun j ↦ |G.adjEigenvalues j|) := by
    simp only [secondAbsEigenvalue, dite_eq_left hne]
  exact (Finset.le_sup' (fun j : Fin (Fintype.card V) ↦ |G.adjEigenvalues j|) hmem).trans
    (hval ▸ le_abs_self _)

/-- Every undirected spectral expander is an $(n, d, \lambda)$-graph. -/
theorem isNDLambdaGraph_of_isSpectralExpander [Fintype V] {G : SimpleGraph V} {d : ℕ} {lam : ℝ}
    (h : G.IsSpectralExpander d lam) :
    IsNDLambdaGraph G (Fintype.card V) d lam := by
  classical
  rw [isNDLambdaGraph_iff]
  exact ⟨rfl, h.isRegularOfDegree, fun i hi ↦ (h.abs_adjEigenvalues_le hi).trans (le_abs_self _)⟩

private lemma adjEigenvalues_zero_eq_of_isRegular [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
  let ones : V → ℝ := Function.const V 1
  have hA : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hAv : G.adjMatrix ℝ *ᵥ ones = (d : ℝ) • ones := by ext v; simp [ones, hreg.degree_eq v]
  have hρ := Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA (fun _ ↦ zero_lt_one) hAv
  rwa [← G.adjSpectralRadius_def, G.adjSpectralRadius_eq_adjEigenvalues_zero] at hρ

/-- Every $(n, d, \lambda)$-graph `G` induces a directed `(d, |\lambda|)`-spectral expander
`G.toDigraph` (whether or not `G` is connected). -/
theorem IsNDLambdaGraph.toDigraph_isSpectralExpander [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : IsNDLambdaGraph G n d lam) :
    G.toDigraph.IsSpectralExpander d |lam| := by
  classical
  have hreg_di : G.toDigraph.IsRegularOfDegree d := fun v ↦ by
    have hout : G.toDigraph.outDegree v = G.degree v := by
      rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [G.mem_neighborFinset]
    have hin : G.toDigraph.inDegree v = G.degree v := by
      rw [Digraph.inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [G.mem_neighborFinset, G.adj_comm]
    exact ⟨hout.trans (hG.isRegularOfDegree.degree_eq v),
      hin.trans (hG.isRegularOfDegree.degree_eq v)⟩
  rw [Digraph.isSpectralExpander_iff_transpose_mulVec]
  refine ⟨abs_nonneg lam, hreg_di, fun g hg ↦ ?_⟩
  have htr : (G.toDigraph.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := by
    ext u v; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [htr]
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · by_cases hcard1 : Fintype.card V = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      obtain ⟨v₀⟩ := hNE
      have hg0 : g = 0 := by
        ext v
        have hsum_eq : ∑ u : V, g u = g v₀ :=
          Finset.sum_eq_single v₀ (fun u _ hu ↦ absurd (Subsingleton.elim u v₀) hu)
            (fun h ↦ absurd (Finset.mem_univ v₀) h)
        rw [Subsingleton.elim v v₀, ← hsum_eq, hg]; rfl
      simp [hg0]
    · have hcard : 1 < Fintype.card V := Nat.lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard1)
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
        G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
      let ev : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
      let T := (G.adjMatrix ℝ).toEuclideanLin
      have hT_symm : T.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
      have hb_eig : ∀ i : Fin (Fintype.card V), T (b i) = ev i • b i := fun i ↦ by
        have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e i) = ev i := by
          simp [Matrix.IsHermitian.eigenvalues, e, ev, SimpleGraph.adjEigenvalues_def]
        apply WithLp.ofLp_injective 2
        simpa [T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, heig_val] using
          G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
      let gE : EuclideanSpace ℝ V := WithLp.toLp 2 g
      let AgE : EuclideanSpace ℝ V := T gE
      have hnorm_eq : ∀ f : V → ℝ, ‖WithLp.toLp 2 f‖ ^ 2 = f ⬝ᵥ f := fun f ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      have hnorm_g : g ⬝ᵥ g = ∑ i : Fin (Fintype.card V), (inner ℝ (b i) gE) ^ 2 := by
        rw [← hnorm_eq g, ← b.sum_sq_norm_inner_right gE]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
      have hnorm_Ag : (G.adjMatrix ℝ *ᵥ g) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) =
          ∑ i : Fin (Fintype.card V), (ev i) ^ 2 * (inner ℝ (b i) gE) ^ 2 := by
        change AgE.ofLp ⬝ᵥ AgE.ofLp = _
        rw [← hnorm_eq, ← b.sum_sq_norm_inner_right AgE]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinn : inner ℝ (b i) AgE = ev i * inner ℝ (b i) gE := by
          change inner ℝ (b i) (T gE) = ev i * inner ℝ (b i) gE
          rw [← hT_symm (b i) gE, hb_eig i, inner_smul_left]; simp
        rw [hinn, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [hnorm_Ag, hnorm_g, Finset.mul_sum]
      let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
      have hev0 : ev i₀ = (d : ℝ) := adjEigenvalues_zero_eq_of_isRegular hG.isRegularOfDegree
      by_cases hlam1 : ev i₁ = (d : ℝ)
      · have hd_le : (d : ℝ) ≤ |lam| := by
          have h1 := hG.abs_adjEigenvalues_le (i := i₁) (by simp [i₁])
          change |ev i₁| ≤ |lam| at h1
          rwa [hlam1, abs_of_nonneg (Nat.cast_nonneg d)] at h1
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have habs : |ev i| ≤ |lam| := by
          by_cases hi0 : (i : ℕ) = 0
          · have hi_eq : i = i₀ := Fin.ext hi0
            rw [hi_eq, hev0, abs_of_nonneg (Nat.cast_nonneg d)]; exact hd_le
          · exact hG.abs_adjEigenvalues_le (Nat.pos_of_ne_zero hi0)
        exact mul_le_mul_of_nonneg_right
          (sq_abs (ev i) ▸ sq_abs lam ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
      · have hlam1_lt : ev i₁ < (d : ℝ) :=
          lt_of_le_of_ne (hev0 ▸ G.adjEigenvalues_antitone (Fin.zero_le i₁)) hlam1
        have hne_d : ∀ i : Fin (Fintype.card V), i ≠ i₀ → ev i ≠ (d : ℝ) := fun i hi0 ↦
          ((G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.succ_le_of_lt
            (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0))))).trans_lt hlam1_lt).ne
        let ones : V → ℝ := Function.const V 1
        let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
        have hT_ones : T onesE = (d : ℝ) • onesE := by
          apply WithLp.ofLp_injective 2; ext v
          simp [T, Matrix.toLpLin_apply, onesE, ones, hG.isRegularOfDegree.degree_eq v]
        have hones_orth : ∀ i : Fin (Fintype.card V), i ≠ i₀ → inner ℝ (b i) onesE = 0 := by
          intro i hi0
          have h1 : ev i * inner ℝ (b i) onesE = (d : ℝ) * inner ℝ (b i) onesE := by
            calc ev i * inner ℝ (b i) onesE
                = inner ℝ (T (b i)) onesE := by rw [hb_eig i, inner_smul_left]; simp
              _ = inner ℝ (b i) (T onesE) := hT_symm (b i) onesE
              _ = (d : ℝ) * inner ℝ (b i) onesE := by rw [hT_ones, inner_smul_right]
          have h0_sub : (ev i - d) * inner ℝ (b i) onesE = 0 := by linarith
          exact (mul_eq_zero.mp h0_sub).resolve_left (sub_ne_zero.mpr (hne_d i hi0))
        have hones_repr : onesE = inner ℝ (b i₀) onesE • b i₀ := by
          conv_lhs => rw [← b.sum_repr' onesE]
          rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hones_orth i hi, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        have hones_inn_ne : inner ℝ (b i₀) onesE ≠ 0 := fun h0 ↦ by
          have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
          obtain ⟨v₀⟩ := hNE
          have := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) hzero
          simp [onesE, ones] at this
        have hbg0 : inner ℝ (b i₀) gE = 0 := by
          have h0 : inner ℝ onesE gE = 0 := by
            simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesE,
              ones, Function.const_apply, mul_one, gE] using hg
          rw [hones_repr, inner_smul_left] at h0
          simp only [starRingEnd_apply, star_trivial] at h0
          exact (mul_eq_zero.mp h0).resolve_left hones_inn_ne
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi0 : i = i₀
        · subst hi0; simp [hbg0]
        · have habs := hG.abs_adjEigenvalues_le (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0))
          exact mul_le_mul_of_nonneg_right
            (sq_abs (ev i) ▸ sq_abs lam ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)

/-- **Expander Mixing Lemma** (`|\lambda|` form): for any $(n, d, \lambda)$-graph `G` and vertex
subsets `X, Y : Finset V`,
$|e(X, Y) - (d / n)|X||Y|| \le |\lambda| \sqrt{|X||Y|(1 - |X|/n)(1 - |Y|/n)}$. -/
theorem IsNDLambdaGraph.abs_edgeCountBetween_sub_le [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : IsNDLambdaGraph G n d lam) (X Y : Finset V) :
    |(G.edgeCountBetween X Y : ℝ) - (d : ℝ) / (n : ℝ) * (#X : ℝ) * (#Y : ℝ)| ≤
      |lam| * Real.sqrt ((#X : ℝ) * (#Y : ℝ) * (1 - (#X : ℝ) / (n : ℝ)) *
        (1 - (#Y : ℝ) / (n : ℝ))) := by
  classical
  have hn_eq : Fintype.card V = n := hG.card_eq
  subst hn_eq
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp [Finset.eq_empty_of_isEmpty X, Finset.eq_empty_of_isEmpty Y]
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
    have hcard_inter : G.edgeCountBetween X Y = #(G.toDigraph.interedges X Y) :=
      G.edgeCountBetween_eq_card_filter X Y
    have hbd := hG.toDigraph_isSpectralExpander.abs_card_interedges_sub_le_density hpos X Y
    rw [← hcard_inter] at hbd
    have hnnX : 0 ≤ (#X : ℝ) * (1 - (#X : ℝ) / (Fintype.card V : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr <|
        (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (Finset.card_le_univ X)))
    calc |(G.edgeCountBetween X Y : ℝ) - (d : ℝ) / (Fintype.card V : ℝ) * (#X : ℝ) * (#Y : ℝ)|
        ≤ |lam| * Real.sqrt ((#X : ℝ) * (1 - (#X : ℝ) / (Fintype.card V : ℝ))) *
            Real.sqrt ((#Y : ℝ) * (1 - (#Y : ℝ) / (Fintype.card V : ℝ))) := hbd
      _ = |lam| * (Real.sqrt ((#X : ℝ) * (1 - (#X : ℝ) / (Fintype.card V : ℝ))) *
            Real.sqrt ((#Y : ℝ) * (1 - (#Y : ℝ) / (Fintype.card V : ℝ)))) := mul_assoc _ _ _
      _ = |lam| * Real.sqrt ((#X : ℝ) * (#Y : ℝ) * (1 - (#X : ℝ) / (Fintype.card V : ℝ)) *
            (1 - (#Y : ℝ) / (Fintype.card V : ℝ))) := by
          rw [← Real.sqrt_mul hnnX]; congr 2; ring

/-- **Expander Mixing Lemma** (nonnegative $\lambda$ form): when $0 \le \lambda$, the factor is
$\lambda$ without absolute values. -/
theorem IsNDLambdaGraph.abs_edgeCountBetween_sub_le_of_nonneg [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : IsNDLambdaGraph G n d lam) (hlam : 0 ≤ lam) (X Y : Finset V) :
    |(G.edgeCountBetween X Y : ℝ) - (d : ℝ) / (n : ℝ) * (#X : ℝ) * (#Y : ℝ)| ≤
      lam * Real.sqrt ((#X : ℝ) * (#Y : ℝ) * (1 - (#X : ℝ) / (n : ℝ)) *
        (1 - (#Y : ℝ) / (n : ℝ))) := by
  simpa [abs_of_nonneg hlam] using hG.abs_edgeCountBetween_sub_le X Y

private lemma edgeCountBetween_self_add_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    G.edgeCountBetween S S + G.edgeCountBetween S Sᶜ = d * #S := by
  classical
  rw [G.edgeCountBetween_eq_card_filter, G.edgeCountBetween_eq_card_filter]
  have hdisj : Disjoint ({p ∈ S ×ˢ S | G.Adj p.1 p.2}) ({p ∈ S ×ˢ Sᶜ | G.Adj p.1 p.2}) :=
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
      exact hp₂.1.2 hp₁.1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : ({p ∈ S ×ˢ S | G.Adj p.1 p.2} ∪ {p ∈ S ×ˢ Sᶜ | G.Adj p.1 p.2}) =
      {p ∈ (S ×ˢ (Finset.univ : Finset V)) | G.Adj p.1 p.2} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
      Finset.mem_univ, and_true]; tauto
  rw [hunion, Finset.card_filter, Finset.sum_product]
  have hrow : ∀ u ∈ S, (∑ v ∈ (Finset.univ : Finset V), if G.Adj u v then 1 else 0) = d :=
    fun u _ ↦ by
      rw [← Finset.card_filter (s := Finset.univ), ← hreg.degree_eq u,
        ← G.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [G.mem_neighborFinset]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Linear crux lower bound for $(n, d, \lambda)$-graphs**: if $0 < \alpha < 1$,
$\varepsilon > 0$, $n > 0$, $d > 0$, and $|\lambda| / d < \varepsilon \alpha$, then every
$(n, d, \lambda)$-graph `G` satisfies $c_\alpha(G) > (1 - \varepsilon)\alpha n$. -/
theorem cruxOrder_gt_of_isNDLambdaGraph [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    {lam α ε : ℝ} (hG : IsNDLambdaGraph G n d lam) (hn : 0 < n) (hd : 0 < d)
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hlam : |lam| / (d : ℝ) < ε * α) :
    (1 - ε) * α * (n : ℝ) < (cruxOrder G α : ℝ) := by
  classical
  have hcardV : Fintype.card V = n := hG.card_eq
  have : Nonempty V := Fintype.card_pos_iff.mp (hcardV ▸ hn)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_lt : |lam| < ε * α * (d : ℝ) := by have := (div_lt_iff₀ hd_pos).mp hlam; linarith
  obtain ⟨S, hSne, hSdeg, hScard⟩ := exists_finset_card_eq_cruxOrder G hα1.le
  rw [hG.isRegularOfDegree.averageDegree_eq] at hSdeg
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have heSS : (G.edgeCountBetween S S : ℝ) = (#S : ℝ) * G.inducedAverageDegree S := by
    rw [G.edgeCountBetween_eq_card_filter, Finset.card_filter, Finset.sum_product,
      SimpleGraph.inducedAverageDegree_def, mul_div_cancel₀ _ hS_pos.ne', Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_filter, Nat.cast_sum]
  have hpart : (G.edgeCountBetween S S : ℝ) + (G.edgeCountBetween S Sᶜ : ℝ) =
      (d : ℝ) * (#S : ℝ) := by exact_mod_cast edgeCountBetween_self_add_compl hG.isRegularOfDegree S
  have heSc_le : (G.edgeCountBetween S Sᶜ : ℝ) ≤ (1 - α) * (d : ℝ) * (#S : ℝ) := by
    have : α * (d : ℝ) * (#S : ℝ) ≤ (G.edgeCountBetween S S : ℝ) := by rw [heSS]; nlinarith
    linarith
  have hcard_compl : (#(Sᶜ : Finset V) : ℝ) = (n : ℝ) - (#S : ℝ) := by
    have hc : #S + #(Sᶜ : Finset V) = n := by rw [Finset.card_add_card_compl, hcardV]
    have hcr : ((#S + #(Sᶜ : Finset V) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hc
    push_cast at hcr; linarith
  have heml := hG.abs_edgeCountBetween_sub_le S Sᶜ
  have hrad_le :
      (#S : ℝ) * (#(Sᶜ : Finset V) : ℝ) * (1 - (#S : ℝ) / (n : ℝ)) *
        (1 - (#(Sᶜ : Finset V) : ℝ) / (n : ℝ)) ≤ (#S : ℝ) ^ 2 := by
    have h1 : 1 - (#S : ℝ) / (n : ℝ) = (#(Sᶜ : Finset V) : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']; linarith
    have h2 : 1 - (#(Sᶜ : Finset V) : ℝ) / (n : ℝ) = (#S : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']; linarith
    rw [h1, h2]
    have hSc_le_n : (#(Sᶜ : Finset V) : ℝ) ≤ (n : ℝ) := by
      have : #(Sᶜ : Finset V) ≤ Fintype.card V := Finset.card_le_univ _
      rw [hcardV] at this; exact_mod_cast this
    have hdiv_le : (#(Sᶜ : Finset V) : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hSc_le_n
    have hdiv_nn : 0 ≤ (#(Sᶜ : Finset V) : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hrew : (#S : ℝ) * (#(Sᶜ : Finset V) : ℝ) * ((#(Sᶜ : Finset V) : ℝ) / (n : ℝ)) *
        ((#S : ℝ) / (n : ℝ)) = (#S : ℝ) ^ 2 * ((#(Sᶜ : Finset V) : ℝ) / (n : ℝ)) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [hrew]
    have hsq_le : ((#(Sᶜ : Finset V) : ℝ) / (n : ℝ)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (#S : ℝ)]
  have hlow_eml :
      (d : ℝ) / (n : ℝ) * (#S : ℝ) * (#(Sᶜ : Finset V) : ℝ) - |lam| * (#S : ℝ) ≤
        (G.edgeCountBetween S Sᶜ : ℝ) := by
    have h1 := (abs_le.mp heml).1
    have h2 := mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq hS_pos.le)) (abs_nonneg lam)
    linarith
  rw [← hScard]
  by_contra hle; push Not at hle
  have hSc_gt : (1 - α + ε * α) * (n : ℝ) ≤ (#(Sᶜ : Finset V) : ℝ) := by linarith
  have hterm : (1 - α + ε * α) * (d : ℝ) * (#S : ℝ) ≤
      (d : ℝ) / (n : ℝ) * (#S : ℝ) * (#(Sᶜ : Finset V) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hSc_gt
      (div_nonneg (mul_nonneg hd_pos.le hS_pos.le) hn_pos.le)
    have hident : ((d : ℝ) * (#S : ℝ) / (n : ℝ)) * ((1 - α + ε * α) * (n : ℝ)) =
        (1 - α + ε * α) * (d : ℝ) * (#S : ℝ) := by field_simp [hn_pos.ne']
    have hrhs : ((d : ℝ) * (#S : ℝ) / (n : ℝ)) * (#(Sᶜ : Finset V) : ℝ) =
        (d : ℝ) / (n : ℝ) * (#S : ℝ) * (#(Sᶜ : Finset V) : ℝ) := by ring
    linarith
  have hstrict : |lam| * (#S : ℝ) < ε * α * (d : ℝ) * (#S : ℝ) :=
    mul_lt_mul_of_pos_right hlam_lt hS_pos
  linarith

/-- Nonnegative-$\lambda$ specialization of `cruxOrder_gt_of_isNDLambdaGraph`. -/
theorem cruxOrder_gt_of_isNDLambdaGraph_of_nonneg [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    {lam α ε : ℝ} (hG : IsNDLambdaGraph G n d lam) (hn : 0 < n) (hd : 0 < d)
    (hlam0 : 0 ≤ lam) (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hlam : lam / (d : ℝ) < ε * α) :
    (1 - ε) * α * (n : ℝ) < (cruxOrder G α : ℝ) :=
  cruxOrder_gt_of_isNDLambdaGraph hG hn hd hα0 hα1 hε (by rwa [abs_of_nonneg hlam0])

end NDLambdaGraphs

end Papers.arxiv_2301_07467
