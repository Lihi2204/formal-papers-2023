/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# BD-RIS Architectures and Circuit Topology Complexity

This module formalizes Section II (`\label{sec:system-model}` off-diagonal entry count),
Section III, and Section V.C of Nerini, Shen, Li, and Clerckx (`arXiv:2305.05013v2`):

* Graph models for single-connected, fully-connected, group-connected, tree-connected,
  tridiagonal (`pathGraph`), arrowhead (`starGraph`), and forest-connected (`blockDiagGraph`)
  BD-RIS architectures.
* Proofs that `tridiagonalGraph N` and `arrowheadGraph N c` are trees (`SimpleGraph.IsTree`) for
  every $N \ge 1$, vertex degree characterizations for path and star topologies, and support
  characterizations for tridiagonal, permuted tridiagonal, arrowhead, and permuted arrowhead
  susceptance matrices.
* Proof that every `forestPartitionGraph` of trees is acyclic (a forest), specializing to
  single-connected RIS ($N_G = 1$), tree-connected RIS ($G = 1$), and group-connected RIS
  ($N_G = 2$).
* Exact $2|E(G)|$ non-zero off-diagonal entry count and Section V.C formulas and complexity
  inequalities for the tunable admittance component count $|V| + |E(G)|$ across all five
  architectures and the $N = 64$ benchmarks.

## Main declarations

* `Papers.arxiv_2305_05013.tridiagonalGraph`, `tridiagonalGraph_isTree`, and degree lemmas.
* `Papers.arxiv_2305_05013.arrowheadGraph`, `arrowheadGraph_isTree`, and degree lemmas.
* `Papers.arxiv_2305_05013.forestPartitionGraph`, `forestPartitionGraph_isAcyclic`, and
  `forestPartitionGraph_singleGroup`.
* `Papers.arxiv_2305_05013.card_adj_pairs_eq_two_mul_edgeSet`,
  `card_offDiag_ne_zero_eq_two_mul_edgeSet`, `tunableAdmittanceCount`, exact count formulas, and
  complexity inequalities.

## Source correspondence

Compiled source `main.tex` (`arXiv:2305_05013v2`, Section II,
Section III, and Section V.C):

* `\label{sec:system-model}` (Section II.C): `card_adj_pairs_eq_two_mul_edgeSet`,
  `card_offDiag_ne_zero_eq_two_mul_edgeSet`.
* `\eqref{eq:Vtri}`, `\eqref{eq:Etri}`, `\eqref{eq:B-TRI}`: `tridiagonalGraph`,
  `tridiagonalGraph_isTree`, `tridiagonalGraph_degree_zero`, `tridiagonalGraph_degree_last`,
  `tridiagonalGraph_degree_interior`, `tridiagonalGraph_isGraphSupported_iff`,
  `permutedTridiagonal_isGraphSupported_iff`.
* `\eqref{eq:Varrow}`, `\eqref{eq:Earrow}`, `\eqref{eq:B-ARROW}`: `arrowheadGraph`,
  `arrowheadGraph_isTree`, `arrowheadGraph_degree_center`, `arrowheadGraph_degree_ne`,
  `arrowheadGraph_isGraphSupported_iff`, `permutedArrowhead_isGraphSupported_iff`.
* `\eqref{eq:VFOREST-TRI}`--`\eqref{eq:EFOREST-ARR}`: `forestPartitionGraph`,
  `forestTridiagonalGraph`, `forestArrowheadGraph`, `forestPartitionGraph_isAcyclic`,
  `forestPartitionGraph_singleGroup`, `tunableAdmittanceCount_forest_eq_sub`.
* `\label{subsec:complexity}`: `tunableAdmittanceCount`, `tunableAdmittanceCount_tree`,
  `tunableAdmittanceCount_forest`, `tunableAdmittanceCount_fullyConnected_div`,
  `tunableAdmittanceCount_groupConnected_div`, and the Section V.C complexity inequalities.

## Formalization notes

All definitions and claims in this module match the compiled source; see
`Papers/arxiv_2305_05013/README.md` for paper-level formalization notes.
-/

public section

namespace SimpleGraph

/-- Disjoint union of a family `G : ι → SimpleGraph V` on the product vertex set `ι × V`,
connecting `(g₁, u)` and `(g₂, v)` iff `g₁ = g₂` and `(G g₁).Adj u v`. -/
def blockDiagGraph {ι V : Type*} (G : ι → SimpleGraph V) : SimpleGraph (ι × V) where
  Adj p q := p.1 = q.1 ∧ (G p.1).Adj p.2 q.2
  symm := ⟨by
    rintro ⟨g₁, u⟩ ⟨g₂, v⟩ ⟨rfl, h⟩
    exact ⟨rfl, (G g₁).symm.symm _ _ h⟩⟩
  loopless := ⟨by
    rintro ⟨g, u⟩ ⟨_, h⟩
    exact (G g).loopless.irrefl u h⟩

/-- Decidable adjacency for `SimpleGraph.blockDiagGraph`. -/
instance instDecidableRelBlockDiagGraphAdj {ι V : Type*} [DecidableEq ι]
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (blockDiagGraph G).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ (G p.1).Adj p.2 q.2))

/-- Adjacency characterization for `SimpleGraph.blockDiagGraph`. -/
@[simp]
theorem blockDiagGraph_adj {ι V : Type*} (G : ι → SimpleGraph V) (p q : ι × V) :
    (blockDiagGraph G).Adj p q ↔ p.1 = q.1 ∧ (G p.1).Adj p.2 q.2 :=
  Iff.rfl

private def blockDiagGraph_projWalk {ι V : Type*} {G : ι → SimpleGraph V} {g : ι} :
    ∀ {p q : ι × V} (_ : (blockDiagGraph G).Walk p q), p.1 = g → (G g).Walk p.2 q.2
  | ⟨_, _⟩, ⟨_, _⟩, .nil, _ => .nil
  | ⟨_, _⟩, ⟨_, _⟩, .cons hadj rest, hp =>
      .cons (hp ▸ hadj.2) (blockDiagGraph_projWalk rest (hadj.1.symm.trans hp))

private theorem blockDiagGraph_projWalk_support {ι V : Type*} {G : ι → SimpleGraph V} {g : ι} :
    ∀ {p q : ι × V} (w : (blockDiagGraph G).Walk p q) (hp : p.1 = g),
      (blockDiagGraph_projWalk w hp).support.map (Prod.mk g) = w.support
  | ⟨_, _⟩, ⟨_, _⟩, .nil, hp => by cases hp; rfl
  | ⟨g₁, u⟩, ⟨g₃, z⟩, .cons (v := ⟨g₂, v⟩) hadj rest, hp => by
      rcases hp with rfl
      simp only [blockDiagGraph_projWalk, Walk.support_cons, List.map_cons]
      exact congrArg (List.cons (g₁, u))
        (blockDiagGraph_projWalk_support rest (hadj.1.symm.trans rfl))

private theorem blockDiagGraph_projWalk_edges {ι V : Type*} {G : ι → SimpleGraph V} {g : ι}
    {p q : ι × V} (w : (blockDiagGraph G).Walk p q) (hp : p.1 = g) :
    (blockDiagGraph_projWalk w hp).edges.map (Sym2.map (Prod.mk g)) = w.edges := by
  induction w with
  | nil => rfl
  | @cons p' v' q' hadj rest ih =>
    rcases p' with ⟨g₁, u⟩
    rcases v' with ⟨g₂, v⟩
    dsimp only at hp
    rcases hp with rfl
    have hg₂ : g₂ = g₁ := hadj.1.symm
    have hcons := ih hg₂
    rcases hg₂ with rfl
    simp only [blockDiagGraph_projWalk, Walk.edges_cons, List.map_cons]
    exact congrArg _ hcons

/-- A `blockDiagGraph` of acyclic graphs is acyclic. -/
theorem isAcyclic_blockDiagGraph {ι V : Type*} {G : ι → SimpleGraph V}
    (hG : ∀ i, (G i).IsAcyclic) : (blockDiagGraph G).IsAcyclic := by
  intro ⟨g, v⟩ c hc
  let c' : (G g).Walk v v := blockDiagGraph_projWalk c rfl
  have hsup : c'.support.map (Prod.mk g) = c.support := blockDiagGraph_projWalk_support c rfl
  have hedges : c'.edges.map (Sym2.map (Prod.mk g)) = c.edges := blockDiagGraph_projWalk_edges c rfl
  have hc' : c'.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨List.Nodup.of_map _ (hedges.symm ▸ hc.edges_nodup)⟩, ?_, ?_⟩
    · intro hnil
      have hlen := congrArg List.length hedges
      rw [hnil, Walk.edges_nil, List.map_nil, List.length_nil] at hlen
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hlen
    · have htail : c'.support.tail.map (Prod.mk g) = c.support.tail := by
        rw [List.map_tail, hsup]
      exact List.Nodup.of_map _ (htail.symm ▸ hc.support_nodup)
  exact hG g c' hc'

/-- Edge count of `SimpleGraph.blockDiagGraph` equals the sum of the component edge counts. -/
theorem card_edgeFinset_blockDiagGraph {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq ι] (G : ι → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] :
    (blockDiagGraph G).edgeFinset.card = ∑ i : ι, (G i).edgeFinset.card := by
  classical
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun (p : Σ i : ι, Sym2 V) _ ↦ p.2.map (Prod.mk p.1)) ?_ ?_ ?_
  · rintro ⟨i, e⟩ he
    rw [Finset.mem_sigma] at he
    rw [mem_edgeFinset] at he ⊢
    rcases e with ⟨u, v⟩
    exact ⟨rfl, he.2⟩
  · rintro ⟨i₁, e₁⟩ _ ⟨i₂, e₂⟩ _ heq
    rcases e₁ with ⟨u₁, v₁⟩
    rcases e₂ with ⟨u₂, v₂⟩
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
    · rfl
    · exact Sigma.ext rfl (heq_of_eq Sym2.eq_swap)
  · intro e he
    rw [mem_edgeFinset] at he
    rcases e with ⟨⟨i₁, u⟩, ⟨i₂, v⟩⟩
    change i₁ = i₂ ∧ (G i₁).Adj u v at he
    rcases he with ⟨rfl, huv⟩
    refine ⟨⟨i₁, s(u, v)⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, mem_edgeFinset]
    exact ⟨Finset.mem_univ i₁, huv⟩

end SimpleGraph

namespace Matrix

/-- A matrix `B` is supported on a simple graph `G` if every off-diagonal entry `(i, j)` with
`¬ G.Adj i j` vanishes. -/
@[expose]
def IsGraphSupported {V R : Type*} [Zero R] (B : Matrix V V R) (G : SimpleGraph V) : Prop :=
  ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → B i j = 0

/-- Support on `G₁` implies support on any supergraph `G₂ ≥ G₁`. -/
theorem IsGraphSupported.mono {V R : Type*} [Zero R] {B : Matrix V V R}
    {G₁ G₂ : SimpleGraph V} (h : B.IsGraphSupported G₁) (hle : G₁ ≤ G₂) :
    B.IsGraphSupported G₂ :=
  fun _ _ hij hadj ↦ h hij (fun h1 ↦ hadj (hle h1))

/-- A matrix supported on `G` vanishes between vertices in distinct connected components of `G`. -/
theorem IsGraphSupported.eq_zero_of_connectedComponentMk_ne {V R : Type*} [Zero R]
    {B : Matrix V V R} {G : SimpleGraph V} (h : B.IsGraphSupported G)
    {i j : V} (hne : G.connectedComponentMk i ≠ G.connectedComponentMk j) :
    B i j = 0 :=
  h (fun hij ↦ hne (hij ▸ rfl))
    (fun hadj ↦ hne (SimpleGraph.ConnectedComponent.sound hadj.reachable))

/-- Relabeling by an equivalence preserves graph support. -/
theorem isGraphSupported_submatrix_equiv {V W R : Type*} [Zero R]
    (e : V ≃ W) (G : SimpleGraph W) (B : Matrix W W R) :
    (B.submatrix e e).IsGraphSupported (G.comap e) ↔ B.IsGraphSupported G := by
  constructor
  · intro h i j hij hadj
    have h' := @h (e.symm i) (e.symm j)
      (fun heq ↦ hij (e.symm.injective heq))
      (by simpa [SimpleGraph.comap_adj] using hadj)
    simpa [Matrix.submatrix_apply] using h'
  · intro h i j hij hadj
    exact h (fun heq ↦ hij (e.injective heq)) hadj

/-- Support on `SimpleGraph.pathGraph N` characterizes tridiagonal matrices. -/
theorem isGraphSupported_pathGraph_iff {N : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin N) (Fin N) R) :
    B.IsGraphSupported (SimpleGraph.pathGraph N) ↔
      ∀ i j : Fin N, 1 < Int.natAbs ((i : ℤ) - j) → B i j = 0 := by
  constructor
  · intro h i j hgt
    have hij : i ≠ j := by
      intro heq; subst heq; simp at hgt
    have hadj : ¬ (SimpleGraph.pathGraph N).Adj i j := by
      rw [SimpleGraph.pathGraph_adj]; omega
    exact h hij hadj
  · intro h i j hij hadj
    rw [SimpleGraph.pathGraph_adj] at hadj
    have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hij (Fin.ext heq)
    exact h i j (by omega)

/-- Support on `SimpleGraph.starGraph c` characterizes arrowhead matrices. -/
theorem isGraphSupported_starGraph_iff {N : ℕ} {R : Type*} [Zero R] (c : Fin N)
    (B : Matrix (Fin N) (Fin N) R) :
    B.IsGraphSupported (SimpleGraph.starGraph c) ↔
      ∀ i j : Fin N, i ≠ c → j ≠ c → i ≠ j → B i j = 0 := by
  constructor
  · intro h i j hic hjc hij
    exact h hij (by simp [SimpleGraph.starGraph_adj, hic, hjc])
  · intro h i j hij hadj
    simp only [SimpleGraph.starGraph_adj, not_and_or, not_or] at hadj
    rcases hadj with hEq | ⟨hic, hjc⟩
    · exact (hEq hij).elim
    · exact h i j hic hjc hij

/-- Support on `SimpleGraph.blockDiagGraph G` characterizes block-diagonal matrices whose diagonal
blocks are supported on `G g`. -/
theorem isGraphSupported_blockDiagGraph_iff {ι V R : Type*} [Zero R]
    (G : ι → SimpleGraph V) (B : Matrix (ι × V) (ι × V) R) :
    B.IsGraphSupported (SimpleGraph.blockDiagGraph G) ↔
      (∀ g₁ g₂ : ι, g₁ ≠ g₂ → ∀ i j : V, B (g₁, i) (g₂, j) = 0) ∧
      (∀ g : ι, (B.submatrix (Prod.mk g) (Prod.mk g)).IsGraphSupported (G g)) := by
  constructor
  · intro h
    refine ⟨fun g₁ g₂ hg i j ↦ ?_, fun g i j hij hadj ↦ ?_⟩
    · exact h (fun heq ↦ hg (congrArg Prod.fst heq)) (fun h1 ↦ hg h1.1)
    · exact h (fun heq ↦ hij (congrArg Prod.snd heq)) (fun h1 ↦ hadj h1.2)
  · rintro ⟨hoff, hdiag⟩ ⟨g₁, i⟩ ⟨g₂, j⟩ hij hadj
    by_cases hg : g₁ = g₂
    · subst hg
      have hij' : i ≠ j := fun h' ↦ hij (congrArg (Prod.mk g₁) h')
      have hadj' : ¬ (G g₁).Adj i j := fun h' ↦ hadj ⟨rfl, h'⟩
      exact hdiag g₁ hij' hadj'
    · exact hoff g₁ g₂ hg i j

end Matrix

namespace Papers.arxiv_2305_05013

open SimpleGraph Matrix

section GraphDefinitions

/-- Single-connected (diagonal) RIS architecture graph on $N$ ports: empty edge set. -/
@[expose] def singleConnectedGraph (N : ℕ) : SimpleGraph (Fin N) := ⊥

/-- Unfolding lemma for `singleConnectedGraph`. -/
theorem singleConnectedGraph_def (N : ℕ) : singleConnectedGraph N = ⊥ := rfl

/-- Fully-connected BD-RIS architecture graph on $N$ ports: complete graph $K_N$. -/
@[expose] def fullyConnectedGraph (N : ℕ) : SimpleGraph (Fin N) := ⊤

/-- Unfolding lemma for `fullyConnectedGraph`. -/
theorem fullyConnectedGraph_def (N : ℕ) : fullyConnectedGraph N = ⊤ := rfl

/-- Tridiagonal BD-RIS architecture graph on $N$ ports: path graph $P_N$ (\eqref{eq:Etri}). -/
@[expose] def tridiagonalGraph (N : ℕ) : SimpleGraph (Fin N) := SimpleGraph.pathGraph N

/-- Unfolding lemma for `tridiagonalGraph`. -/
theorem tridiagonalGraph_def (N : ℕ) : tridiagonalGraph N = SimpleGraph.pathGraph N := rfl

/-- Computable adjacency decidability for `tridiagonalGraph N`. -/
instance (N : ℕ) : DecidableRel (tridiagonalGraph N).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.pathGraph N).Adj)

/-- Arrowhead BD-RIS architecture graph on $N$ ports with central port $c$: star graph
$\mathrm{Star}(c)$ (\eqref{eq:Earrow}). -/
@[expose] def arrowheadGraph (N : ℕ) (c : Fin N) : SimpleGraph (Fin N) := SimpleGraph.starGraph c

/-- Unfolding lemma for `arrowheadGraph`. -/
theorem arrowheadGraph_def (N : ℕ) (c : Fin N) : arrowheadGraph N c = SimpleGraph.starGraph c := rfl

/-- Computable adjacency decidability for `arrowheadGraph N c`. -/
instance (N : ℕ) (c : Fin N) : DecidableRel (arrowheadGraph N c).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.starGraph c).Adj)

/-- Forest-connected BD-RIS architecture graph dividing $N = G \cdot N_G$ ports into $G$
groups of size $N_G$, with group $g$ wired according to $T_g$. -/
@[expose] def forestPartitionGraph (G_cnt N_G : ℕ) (T : Fin G_cnt → SimpleGraph (Fin N_G)) :
    SimpleGraph (Fin G_cnt × Fin N_G) :=
  SimpleGraph.blockDiagGraph T

/-- Unfolding lemma for `forestPartitionGraph`. -/
theorem forestPartitionGraph_def (G_cnt N_G : ℕ) (T : Fin G_cnt → SimpleGraph (Fin N_G)) :
    forestPartitionGraph G_cnt N_G T = SimpleGraph.blockDiagGraph T := rfl

/-- Forest-connected BD-RIS using the tridiagonal (path) topology in every group
(\eqref{eq:VFOREST-TRI}--\eqref{eq:EFOREST-TRI}). -/
@[expose] def forestTridiagonalGraph (G_cnt N_G : ℕ) : SimpleGraph (Fin G_cnt × Fin N_G) :=
  forestPartitionGraph G_cnt N_G (fun _ ↦ tridiagonalGraph N_G)

/-- Unfolding lemma for `forestTridiagonalGraph`. -/
theorem forestTridiagonalGraph_def (G_cnt N_G : ℕ) :
    forestTridiagonalGraph G_cnt N_G =
      forestPartitionGraph G_cnt N_G (fun _ ↦ tridiagonalGraph N_G) := rfl

/-- Forest-connected BD-RIS using the arrowhead (star) topology with center $c_g$ in group $g$
(\eqref{eq:VFOREST-ARR}--\eqref{eq:EFOREST-ARR}). -/
@[expose] def forestArrowheadGraph (G_cnt N_G : ℕ) (c : Fin G_cnt → Fin N_G) :
    SimpleGraph (Fin G_cnt × Fin N_G) :=
  forestPartitionGraph G_cnt N_G (fun g ↦ arrowheadGraph N_G (c g))

/-- Unfolding lemma for `forestArrowheadGraph`. -/
theorem forestArrowheadGraph_def (G_cnt N_G : ℕ) (c : Fin G_cnt → Fin N_G) :
    forestArrowheadGraph G_cnt N_G c =
      forestPartitionGraph G_cnt N_G (fun g ↦ arrowheadGraph N_G (c g)) := rfl

/-- Group-connected BD-RIS architecture graph dividing $N = G \cdot N_G$ ports into $G$
fully-connected groups of size $N_G$. -/
@[expose] def groupConnectedGraph (G_cnt N_G : ℕ) : SimpleGraph (Fin G_cnt × Fin N_G) :=
  SimpleGraph.blockDiagGraph (fun _ ↦ ⊤)

/-- Unfolding lemma for `groupConnectedGraph`. -/
theorem groupConnectedGraph_def (G_cnt N_G : ℕ) :
    groupConnectedGraph G_cnt N_G = SimpleGraph.blockDiagGraph (fun _ ↦ ⊤) := rfl

end GraphDefinitions

section TreeArchitectures

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

/-- For every $N \ge 1$, `tridiagonalGraph N` is a tree (`SimpleGraph.IsTree`). -/
theorem tridiagonalGraph_isTree {N : ℕ} (hN : 0 < N) :
    (tridiagonalGraph N).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (by omega)

/-- Connectivity of `tridiagonalGraph N` for every $N \ge 1$. -/
theorem tridiagonalGraph_connected {N : ℕ} (hN : 0 < N) :
    (tridiagonalGraph N).Connected :=
  (tridiagonalGraph_isTree hN).connected

/-- Edge count of `tridiagonalGraph N` is $N - 1$ for every $N \ge 1$. -/
theorem ncard_edgeSet_tridiagonalGraph {N : ℕ} (hN : 0 < N) :
    (tridiagonalGraph N).edgeSet.ncard = N - 1 := by
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp (tridiagonalGraph_isTree hN)).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

/-- The initial endpoint $0$ of `tridiagonalGraph N` ($N \ge 2$) has degree $1$. -/
theorem tridiagonalGraph_degree_zero {N : ℕ} (hN : 2 ≤ N) :
    (tridiagonalGraph N).degree ⟨0, by omega⟩ = 1 := by
  have h : (tridiagonalGraph N).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_singleton, tridiagonalGraph, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, h, Finset.card_singleton]

/-- The terminal endpoint $N - 1$ of `tridiagonalGraph N` ($N \ge 2$) has degree $1$. -/
theorem tridiagonalGraph_degree_last {N : ℕ} (hN : 2 ≤ N) :
    (tridiagonalGraph N).degree ⟨N - 1, by omega⟩ = 1 := by
  have h : (tridiagonalGraph N).neighborFinset ⟨N - 1, by omega⟩ = {⟨N - 2, by omega⟩} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_singleton, tridiagonalGraph, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, h, Finset.card_singleton]

/-- Every interior vertex $0 < k < N - 1$ of `tridiagonalGraph N` has degree $2$. -/
theorem tridiagonalGraph_degree_interior {N : ℕ} {k : Fin N} (hk0 : 0 < k.1)
    (hkN : k.1 + 1 < N) :
    (tridiagonalGraph N).degree k = 2 := by
  have h : (tridiagonalGraph N).neighborFinset k = {⟨k.1 - 1, by omega⟩, ⟨k.1 + 1, hkN⟩} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, tridiagonalGraph,
      SimpleGraph.pathGraph_adj, Fin.ext_iff]
    omega
  have hne : (⟨k.1 - 1, by omega⟩ : Fin N) ≠ ⟨k.1 + 1, hkN⟩ := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, h, Finset.card_pair hne]

/-- Support on `tridiagonalGraph N` characterizes tridiagonal susceptance matrices
(\eqref{eq:B-TRI}). -/
theorem tridiagonalGraph_isGraphSupported_iff {N : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin N) (Fin N) R) :
    B.IsGraphSupported (tridiagonalGraph N) ↔
      ∀ i j : Fin N, 1 < Int.natAbs ((i : ℤ) - j) → B i j = 0 :=
  Matrix.isGraphSupported_pathGraph_iff B

/-- Support on `(tridiagonalGraph N).comap σ` characterizes permuted tridiagonal susceptance
matrices. -/
theorem permutedTridiagonal_isGraphSupported_iff {N : ℕ} {R : Type*} [Zero R]
    (σ : Equiv.Perm (Fin N)) (B : Matrix (Fin N) (Fin N) R) :
    (B.submatrix σ σ).IsGraphSupported ((tridiagonalGraph N).comap σ) ↔
      ∀ i j : Fin N, 1 < Int.natAbs ((i : ℤ) - j) → B i j = 0 :=
  (Matrix.isGraphSupported_submatrix_equiv σ (tridiagonalGraph N) B).trans
    (tridiagonalGraph_isGraphSupported_iff B)

/-- For every $N \ge 1$ and central port $c$, `arrowheadGraph N c` is a tree
(`SimpleGraph.IsTree`). -/
theorem arrowheadGraph_isTree (N : ℕ) (c : Fin N) :
    (arrowheadGraph N c).IsTree :=
  SimpleGraph.isTree_starGraph c

/-- Connectivity of `arrowheadGraph N c` for every $N \ge 1$ and center $c$. -/
theorem arrowheadGraph_connected (N : ℕ) (c : Fin N) :
    (arrowheadGraph N c).Connected :=
  (arrowheadGraph_isTree N c).connected

/-- Edge count of `arrowheadGraph N c` is $N - 1$ for every $N \ge 1$. -/
theorem ncard_edgeSet_arrowheadGraph (N : ℕ) (c : Fin N) :
    (arrowheadGraph N c).edgeSet.ncard = N - 1 := by
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp (arrowheadGraph_isTree N c)).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  have hpos : 0 < N := Fin.pos c
  omega

/-- The central vertex $c$ of `arrowheadGraph N c` has degree $N - 1$. -/
theorem arrowheadGraph_degree_center (N : ℕ) (c : Fin N) :
    (arrowheadGraph N c).degree c = N - 1 := by
  have h : (arrowheadGraph N c).neighborFinset c = Finset.univ.erase c := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, arrowheadGraph,
      SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨hcw, _⟩
      exact hcw.symm
    · intro hwc
      exact ⟨hwc.symm, Or.inl trivial⟩
  rw [← card_neighborFinset_eq_degree, h, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, Fintype.card_fin]

/-- Every non-central vertex $v \ne c$ of `arrowheadGraph N c` is a leaf of degree $1$. -/
theorem arrowheadGraph_degree_ne {N : ℕ} {c v : Fin N} (hvc : v ≠ c) :
    (arrowheadGraph N c).degree v = 1 := by
  have h : (arrowheadGraph N c).neighborFinset v = {c} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_singleton, arrowheadGraph, SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · exact (hvc rfl).elim
      · rfl
    · rintro rfl
      exact ⟨hvc, Or.inr rfl⟩
  rw [← card_neighborFinset_eq_degree, h, Finset.card_singleton]

/-- Support on `arrowheadGraph N c` characterizes arrowhead susceptance matrices
(\eqref{eq:B-ARROW}). -/
theorem arrowheadGraph_isGraphSupported_iff {N : ℕ} {R : Type*} [Zero R] (c : Fin N)
    (B : Matrix (Fin N) (Fin N) R) :
    B.IsGraphSupported (arrowheadGraph N c) ↔
      ∀ i j : Fin N, i ≠ c → j ≠ c → i ≠ j → B i j = 0 :=
  Matrix.isGraphSupported_starGraph_iff c B

/-- Support on `(arrowheadGraph N c).comap σ` characterizes permuted arrowhead susceptance
matrices. -/
theorem permutedArrowhead_isGraphSupported_iff {N : ℕ} {R : Type*} [Zero R]
    (σ : Equiv.Perm (Fin N)) (c : Fin N) (B : Matrix (Fin N) (Fin N) R) :
    (B.submatrix σ σ).IsGraphSupported ((arrowheadGraph N c).comap σ) ↔
      ∀ i j : Fin N, i ≠ c → j ≠ c → i ≠ j → B i j = 0 :=
  (Matrix.isGraphSupported_submatrix_equiv σ (arrowheadGraph N c) B).trans
    (arrowheadGraph_isGraphSupported_iff c B)

end TreeArchitectures

section ForestArchitectures

/-- Any `forestPartitionGraph` where every group graph $T_g$ is a tree is acyclic (a forest). -/
theorem forestPartitionGraph_isAcyclic (G_cnt N_G : ℕ)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} (hT : ∀ g, (T g).IsTree) :
    (forestPartitionGraph G_cnt N_G T).IsAcyclic :=
  SimpleGraph.isAcyclic_blockDiagGraph (fun g ↦ (hT g).isAcyclic)

/-- When $G = 1$, `forestPartitionGraph` is canonically isomorphic to the single group graph
$T_0$ (tree-connected RIS). -/
def forestPartitionGraph_singleGroup (N : ℕ) (T : Fin 1 → SimpleGraph (Fin N)) :
    forestPartitionGraph 1 N T ≃g T 0 where
  toFun p := p.2
  invFun x := (0, x)
  left_inv := fun ⟨g, x⟩ ↦ by
    fin_cases g
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro ⟨g₁, x₁⟩ ⟨g₂, x₂⟩
    fin_cases g₁
    fin_cases g₂
    simp [forestPartitionGraph, SimpleGraph.blockDiagGraph_adj]

/-- Forward map evaluation for `forestPartitionGraph_singleGroup`. -/
@[simp]
theorem forestPartitionGraph_singleGroup_apply (N : ℕ) (T : Fin 1 → SimpleGraph (Fin N))
    (p : Fin 1 × Fin N) :
    forestPartitionGraph_singleGroup N T p = p.2 := by
  unfold forestPartitionGraph_singleGroup; rfl

/-- Inverse map evaluation for `forestPartitionGraph_singleGroup`. -/
@[simp]
theorem forestPartitionGraph_singleGroup_symm_apply (N : ℕ) (T : Fin 1 → SimpleGraph (Fin N))
    (x : Fin N) :
    (forestPartitionGraph_singleGroup N T).symm x = (0, x) := by
  unfold forestPartitionGraph_singleGroup; rfl

/-- When group size $N_G = 1$, `forestPartitionGraph` collapses to the empty graph
(single-connected RIS). -/
theorem forestPartitionGraph_groupOne (G_cnt : ℕ) (T : Fin G_cnt → SimpleGraph (Fin 1)) :
    forestPartitionGraph G_cnt 1 T = ⊥ := by
  ext ⟨g₁, x₁⟩ ⟨g₂, x₂⟩
  fin_cases x₁
  fin_cases x₂
  simp [forestPartitionGraph, SimpleGraph.blockDiagGraph_adj]

/-- When group size $N_G = 2$ and each group graph is a tree, `forestPartitionGraph` coincides
with `groupConnectedGraph G_cnt 2` (group-connected RIS with group size $2$). -/
theorem forestPartitionGraph_groupTwo_eq_groupConnected (G_cnt : ℕ)
    {T : Fin G_cnt → SimpleGraph (Fin 2)} (hT : ∀ g, (T g).IsTree) :
    forestPartitionGraph G_cnt 2 T = groupConnectedGraph G_cnt 2 := by
  ext ⟨g₁, x₁⟩ ⟨g₂, x₂⟩
  simp only [forestPartitionGraph, groupConnectedGraph, SimpleGraph.blockDiagGraph_adj,
    top_adj, and_congr_right_iff]
  rintro rfl
  constructor
  · intro hadj
    exact (T g₁).ne_of_adj hadj
  · intro hne
    obtain ⟨w⟩ := (hT g₁).connected x₁ x₂
    have hadj01 : (T g₁).Adj 0 1 ∨ (T g₁).Adj 1 0 := by
      fin_cases x₁ <;> fin_cases x₂
      · exact (hne rfl).elim
      · rcases w with _ | @⟨_, z, _, hadj, _⟩
        fin_cases z
        · exact ((T g₁).ne_of_adj hadj rfl).elim
        · exact Or.inl hadj
      · rcases w with _ | @⟨_, z, _, hadj, _⟩
        fin_cases z
        · exact Or.inr hadj
        · exact ((T g₁).ne_of_adj hadj rfl).elim
      · exact (hne rfl).elim
    fin_cases x₁ <;> fin_cases x₂
    · exact (hne rfl).elim
    · rcases hadj01 with h | h
      · exact h
      · exact h.symm
    · rcases hadj01 with h | h
      · exact h.symm
      · exact h
    · exact (hne rfl).elim

/-- Support on `forestTridiagonalGraph G_cnt N_G` characterizes block-diagonal matrices with
tridiagonal diagonal blocks. -/
theorem forestTridiagonalGraph_isGraphSupported_iff (G_cnt N_G : ℕ) {R : Type*} [Zero R]
    (B : Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) R) :
    B.IsGraphSupported (forestTridiagonalGraph G_cnt N_G) ↔
      (∀ g₁ g₂ : Fin G_cnt, g₁ ≠ g₂ → ∀ i j : Fin N_G, B (g₁, i) (g₂, j) = 0) ∧
      (∀ g : Fin G_cnt, ∀ i j : Fin N_G, 1 < Int.natAbs ((i : ℤ) - j) →
        B (g, i) (g, j) = 0) := by
  rw [forestTridiagonalGraph, forestPartitionGraph, Matrix.isGraphSupported_blockDiagGraph_iff]
  simp only [tridiagonalGraph_isGraphSupported_iff, Matrix.submatrix_apply]

/-- Support on `forestArrowheadGraph G_cnt N_G c` characterizes block-diagonal matrices with
arrowhead diagonal blocks. -/
theorem forestArrowheadGraph_isGraphSupported_iff (G_cnt N_G : ℕ) (c : Fin G_cnt → Fin N_G)
    {R : Type*} [Zero R] (B : Matrix (Fin G_cnt × Fin N_G) (Fin G_cnt × Fin N_G) R) :
    B.IsGraphSupported (forestArrowheadGraph G_cnt N_G c) ↔
      (∀ g₁ g₂ : Fin G_cnt, g₁ ≠ g₂ → ∀ i j : Fin N_G, B (g₁, i) (g₂, j) = 0) ∧
      (∀ g : Fin G_cnt, ∀ i j : Fin N_G, i ≠ c g → j ≠ c g → i ≠ j →
        B (g, i) (g, j) = 0) := by
  rw [forestArrowheadGraph, forestPartitionGraph, Matrix.isGraphSupported_blockDiagGraph_iff]
  simp only [arrowheadGraph_isGraphSupported_iff, Matrix.submatrix_apply]

end ForestArchitectures

section Complexity

/-- Total number of tunable admittance components in a BD-RIS with graph $G$: $|V|$ shunt
admittances to ground plus $|E(G)|$ inter-port admittances. -/
@[expose] noncomputable def tunableAdmittanceCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  Fintype.card V + G.edgeSet.ncard

/-- Unfolding lemma for `tunableAdmittanceCount`. -/
theorem tunableAdmittanceCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    tunableAdmittanceCount G = Fintype.card V + G.edgeSet.ncard := rfl

/-- The number of ordered adjacent vertex pairs in a finite simple graph $G$ is $2 |E(G)|$. -/
theorem card_adj_pairs_eq_two_mul_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card = 2 * G.edgeSet.ncard := by
  classical
  have hbij :
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card =
        ((Finset.univ : Finset V).sigma fun v ↦ G.neighborFinset v).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset, true_and]
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁
      cases p₂
      cases h
      rfl
    · intro a ha
      simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset, true_and]
        at ha
      exact ⟨(a.1, a.2), by simpa using ha, rfl⟩
  rw [hbij, Finset.card_sigma]
  simp only [SimpleGraph.card_neighborFinset_eq_degree]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ncard_edgeSet_eq_card_edgeFinset]

/-- Any matrix $B$ whose non-zero off-diagonal entries coincide with the adjacency relation of a
finite simple graph $G$ has exactly $2 |E(G)|$ non-zero off-diagonal entries. -/
theorem card_offDiag_ne_zero_eq_two_mul_edgeSet {V R : Type*} [Fintype V] [DecidableEq V] [Zero R]
    [DecidableEq R] (G : SimpleGraph V) (B : Matrix V V R)
    (hsupp : ∀ i j : V, i ≠ j → (B i j ≠ 0 ↔ G.Adj i j)) :
    (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ B p.1 p.2 ≠ 0).card =
      2 * G.edgeSet.ncard := by
  classical
  have hfilter :
      (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ B p.1 p.2 ≠ 0) =
        Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hB⟩
      exact (hsupp p.1 p.2 hne).mp hB
    · intro hadj
      have hne : p.1 ≠ p.2 := G.ne_of_adj hadj
      exact ⟨hne, (hsupp p.1 p.2 hne).mpr hadj⟩
  rw [hfilter]
  convert card_adj_pairs_eq_two_mul_edgeSet G

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.add_sub_cancel] at ih ⊢
      change 2 * (1 + k + (k + k.choose 2)) = (k + 1 + 1) * (k + 1)
      ring_nf at ih ⊢
      omega

private lemma four_mul_sub_two_le_mul_succ {n : ℕ} (hn : 0 < n) :
    2 * (2 * n - 1) ≤ n * (n + 1) := by
  by_cases h3 : 3 ≤ n
  · have hmul : n * 4 ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    omega
  · cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ _ => omega

/-- Single-connected RIS has $N$ tunable admittance components. -/
theorem tunableAdmittanceCount_singleConnected (N : ℕ) :
    tunableAdmittanceCount (singleConnectedGraph N) = N := by
  simp [tunableAdmittanceCount, singleConnectedGraph]

/-- Any tree-connected RIS on $N \ge 1$ ports has $2N - 1$ tunable admittance components. -/
theorem tunableAdmittanceCount_tree {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)}
    (hG : G.IsTree) :
    tunableAdmittanceCount G = 2 * N - 1 := by
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  simp only [tunableAdmittanceCount, Fintype.card_fin]
  omega

/-- Forest-connected RIS with $G$ groups of size $N_G \ge 1$ has $G(2N_G - 1)$ tunable
admittance components. -/
theorem tunableAdmittanceCount_forest (G_cnt : ℕ) {N_G : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} (hT : ∀ g, (T g).IsTree) :
    tunableAdmittanceCount (forestPartitionGraph G_cnt N_G T) = G_cnt * (2 * N_G - 1) := by
  classical
  have hedge_each : ∀ g : Fin G_cnt, (T g).edgeFinset.card = N_G - 1 := by
    intro g
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp (hT g)).2
    rw [Nat.card_coe_set_eq, ncard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hcard
    omega
  have hedge_sum :
      (forestPartitionGraph G_cnt N_G T).edgeSet.ncard = G_cnt * (N_G - 1) := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    convert SimpleGraph.card_edgeFinset_blockDiagGraph T using 1
    · congr 2
      exact Subsingleton.elim _ _
    · simp [hedge_each]
  simp only [tunableAdmittanceCount, Fintype.card_prod, Fintype.card_fin, hedge_sum]
  cases N_G with
  | zero => omega
  | succ m =>
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [Nat.add_sub_cancel, hsub]
    ring

/-- Forest-connected RIS with $G$ groups of size $N_G \ge 1$ has $2N - G$ tunable admittance
components, where $N = G \cdot N_G$. -/
theorem tunableAdmittanceCount_forest_eq_sub (G_cnt : ℕ) {N_G : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} (hT : ∀ g, (T g).IsTree) :
    tunableAdmittanceCount (forestPartitionGraph G_cnt N_G T) = 2 * (G_cnt * N_G) - G_cnt := by
  rw [tunableAdmittanceCount_forest G_cnt hNG hT]
  cases N_G with
  | zero => omega
  | succ m =>
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    have h2 : 2 * (G_cnt * (m + 1)) = G_cnt * (2 * m + 1) + G_cnt := by ring
    omega

/-- Group-connected RIS with $G$ groups of size $N_G$ has $G \cdot N_G (N_G + 1) / 2$ tunable
admittance components (doubled identity). -/
theorem two_mul_tunableAdmittanceCount_groupConnected (G_cnt N_G : ℕ) :
    2 * tunableAdmittanceCount (groupConnectedGraph G_cnt N_G) = G_cnt * N_G * (N_G + 1) := by
  classical
  have hedge :
      (groupConnectedGraph G_cnt N_G).edgeSet.ncard = G_cnt * N_G.choose 2 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    convert SimpleGraph.card_edgeFinset_blockDiagGraph
      (fun _ : Fin G_cnt ↦ (⊤ : SimpleGraph (Fin N_G))) using 1
    · congr 2
      exact Subsingleton.elim _ _
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  simp only [tunableAdmittanceCount, Fintype.card_prod, Fintype.card_fin, hedge]
  have h1 :
      2 * (G_cnt * N_G + G_cnt * N_G.choose 2) =
        2 * (G_cnt * N_G) + G_cnt * (2 * N_G.choose 2) := by ring
  rw [h1, two_mul_choose_two_eq]
  cases N_G with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

/-- Group-connected RIS with $G$ groups of size $N_G$ has $G \cdot N_G (N_G + 1) / 2$ tunable
admittance components. -/
theorem tunableAdmittanceCount_groupConnected_div (G_cnt N_G : ℕ) :
    tunableAdmittanceCount (groupConnectedGraph G_cnt N_G) = G_cnt * N_G * (N_G + 1) / 2 := by
  have h := two_mul_tunableAdmittanceCount_groupConnected G_cnt N_G
  omega

/-- Fully-connected RIS on $N$ ports has $N(N + 1) / 2$ tunable admittance components (doubled
identity). -/
theorem two_mul_tunableAdmittanceCount_fullyConnected (N : ℕ) :
    2 * tunableAdmittanceCount (fullyConnectedGraph N) = N * (N + 1) := by
  classical
  have hedge : (fullyConnectedGraph N).edgeSet.ncard = N.choose 2 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin N) using 1
    · congr 2
      exact Subsingleton.elim _ _
    · simp
  simp only [tunableAdmittanceCount, Fintype.card_fin, hedge]
  have h1 : 2 * (N + N.choose 2) = 2 * N + 2 * N.choose 2 := by ring
  rw [h1, two_mul_choose_two_eq]
  cases N with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

/-- Fully-connected RIS on $N$ ports has $N(N + 1) / 2$ tunable admittance components. -/
theorem tunableAdmittanceCount_fullyConnected_div (N : ℕ) :
    tunableAdmittanceCount (fullyConnectedGraph N) = N * (N + 1) / 2 := by
  have h := two_mul_tunableAdmittanceCount_fullyConnected N
  omega

/-- Single-connected RIS has at most as many tunable admittance components as any
forest-connected RIS on $N = G \cdot N_G$ ports. -/
theorem tunableAdmittanceCount_singleConnected_le_forest (G_cnt : ℕ) {N_G : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} (hT : ∀ g, (T g).IsTree) :
    tunableAdmittanceCount (singleConnectedGraph (G_cnt * N_G)) ≤
      tunableAdmittanceCount (forestPartitionGraph G_cnt N_G T) := by
  rw [tunableAdmittanceCount_singleConnected, tunableAdmittanceCount_forest G_cnt hNG hT]
  exact Nat.mul_le_mul_left G_cnt (by omega)

/-- Any forest-connected RIS with $G \ge 1$ groups of size $N_G \ge 1$ has at most as many
tunable admittance components as a tree-connected RIS on $N = G \cdot N_G$ ports. -/
theorem tunableAdmittanceCount_forest_le_tree {G_cnt N_G : ℕ} (hG : 0 < G_cnt) (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} (hT : ∀ g, (T g).IsTree) :
    tunableAdmittanceCount (forestPartitionGraph G_cnt N_G T) ≤
      tunableAdmittanceCount (tridiagonalGraph (G_cnt * N_G)) := by
  have hN : 0 < G_cnt * N_G := Nat.mul_pos hG hNG
  rw [tunableAdmittanceCount_forest_eq_sub G_cnt hNG hT,
    tunableAdmittanceCount_tree hN (tridiagonalGraph_isTree hN)]
  omega

/-- Any tree-connected RIS on $N \ge 1$ ports has at most as many tunable admittance components
as a fully-connected RIS on $N$ ports. -/
theorem tunableAdmittanceCount_tree_le_fullyConnected {N : ℕ} (hN : 0 < N) :
    tunableAdmittanceCount (tridiagonalGraph N) ≤
      tunableAdmittanceCount (fullyConnectedGraph N) := by
  rw [tunableAdmittanceCount_tree hN (tridiagonalGraph_isTree hN)]
  have h := two_mul_tunableAdmittanceCount_fullyConnected N
  have hle := four_mul_sub_two_le_mul_succ hN
  omega

/-- Any forest-connected RIS with $G$ groups of size $N_G \ge 1$ has at most as many tunable
admittance components as a group-connected RIS with $G$ groups of size $N_G$. -/
theorem tunableAdmittanceCount_forest_le_groupConnected (G_cnt : ℕ) {N_G : ℕ} (hNG : 0 < N_G)
    {T : Fin G_cnt → SimpleGraph (Fin N_G)} (hT : ∀ g, (T g).IsTree) :
    tunableAdmittanceCount (forestPartitionGraph G_cnt N_G T) ≤
      tunableAdmittanceCount (groupConnectedGraph G_cnt N_G) := by
  rw [tunableAdmittanceCount_forest G_cnt hNG hT]
  have h := two_mul_tunableAdmittanceCount_groupConnected G_cnt N_G
  have hle := Nat.mul_le_mul_left G_cnt (four_mul_sub_two_le_mul_succ hNG)
  have h2 : 2 * (G_cnt * (2 * N_G - 1)) = G_cnt * (2 * (2 * N_G - 1)) := by ring
  have h3 : G_cnt * (N_G * (N_G + 1)) = G_cnt * N_G * (N_G + 1) := by ring
  omega

/-- Complexity benchmark for $N = 64$ (Sections I and V.C): fully-connected RIS requires $2080$
tunable admittance components versus $127$ for tree-connected RIS (a $> 16.3\times$ reduction,
reported as $16.4\times$). -/
theorem complexity_benchmark_N64_tree :
    tunableAdmittanceCount (fullyConnectedGraph 64) = 2080 ∧
      tunableAdmittanceCount (tridiagonalGraph 64) = 127 := by
  refine ⟨?_, ?_⟩
  · have h := two_mul_tunableAdmittanceCount_fullyConnected 64
    omega
  · exact tunableAdmittanceCount_tree (by omega) (tridiagonalGraph_isTree (by omega))

/-- Complexity benchmark for $N = 64$, $G = 8$, $N_G = 8$ (Sections I and V.C): group-connected
RIS requires $288$ tunable admittance components versus $120$ for forest-connected RIS (an
exact $2.4\times$ reduction). -/
theorem complexity_benchmark_N64_forest :
    tunableAdmittanceCount (groupConnectedGraph 8 8) = 288 ∧
      tunableAdmittanceCount (forestTridiagonalGraph 8 8) = 120 := by
  refine ⟨?_, ?_⟩
  · have h := two_mul_tunableAdmittanceCount_groupConnected 8 8
    omega
  · exact tunableAdmittanceCount_forest 8 (by omega) (fun _ ↦ tridiagonalGraph_isTree (by omega))

end Complexity

end Papers.arxiv_2305_05013
