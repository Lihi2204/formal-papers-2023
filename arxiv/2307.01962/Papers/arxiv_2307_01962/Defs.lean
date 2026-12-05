module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Oriented
   spanning trees and stationary distribution of digraphs", arXiv:2307.01962,
   https://arxiv.org/abs/2307.01962, DOI: https://doi.org/10.1016/j.aam.2023.102576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Core Definitions and Bridges for `arXiv:2307.01962`

Defines the canonical directed-graph, arc, Laplacian, oriented-spanning-tree, transition-matrix,
biclique-partition, biclique-digraph (`Ω(ε)`, `Θ(ε)`), line-digraph, and blow-up structures
needed across `arXiv:2307.01962` (*Oriented spanning trees and stationary distribution of
digraphs*), built directly on `Digraph`, `DirectedMultigraph`, and `Matrix.outLaplacian`.

## Main declarations

- `Papers.arxiv_2307_01962.DigraphArc`, `toDirectedMultigraph`,
  `outDegree_pos_of_isStronglyConnected`, `inDegree_pos_of_isStronglyConnected`
- `Papers.arxiv_2307_01962.spanningTreeCount`, `weightedTreeEnumerator`,
  `vertexInducedWeight`, `weightedOutDeg`, `edgeWeightMatrix`, `digraphLaplacian`,
  `transitionMatrix`, `unitTransitionMatrix`
- `Papers.arxiv_2307_01962.lineDigraph`, `iteratedLineSystem`, `iteratedLineVertex`,
  `iteratedLineDigraph`
- `Papers.arxiv_2307_01962.Biclique`, `IsBicliquePartition`, `bicliqueDigraph`,
  `bicliqueWeight`, `omegaWeights`, `thetaWeights`, `digraphBlowUp`, `bicliqueBlowUp`,
  `lineBiclique`, `lineBicliquePartition`

## Source correspondence

- `arXiv:2307.01962`
  `Oriented_spanning_trees_and_stationary_distribution_of_digraphs.tex`:
  Sections 1–4 (`lineDigraph`, `spanningTreeCount`, `weightedTreeEnumerator`,
  `vertexInducedWeight`, `digraphLaplacian`, `transitionMatrix`, `Biclique`,
  `IsBicliquePartition`, `bicliqueDigraph`, `omegaWeights`, `thetaWeights`, `digraphBlowUp`,
  `lineBicliquePartition`).

## Formalization Notes

None.
-/

public section

open ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2307_01962

universe u

/-! ### Digraph Arcs, Directed Multigraph Bridge, and Strong Connectivity -/

section DigraphArcs

/-- Directed arc `(tail, head)` of a simple digraph `D : Digraph V`. -/
@[ext]
structure DigraphArc {V : Type*} (D : Digraph V) where
  /-- Tail (source) vertex of the arc. -/
  tail : V
  /-- Head (target) vertex of the arc. -/
  head : V
  /-- Adjacency witness in `D`. -/
  adj : D.Adj tail head

instance {V : Type*} [DecidableEq V] (D : Digraph V) : DecidableEq (DigraphArc D) :=
  fun a b ↦ decidable_of_iff (a.tail = b.tail ∧ a.head = b.head)
    ⟨fun ⟨ht, hh⟩ ↦ by ext <;> assumption, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Canonical equivalence between `DigraphArc D` and `{p : V × V // D.Adj p.1 p.2}`. -/
def digraphArcEquiv {V : Type*} (D : Digraph V) :
    DigraphArc D ≃ {p : V × V // D.Adj p.1 p.2} where
  toFun e := ⟨(e.tail, e.head), e.adj⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem digraphArcEquiv_apply {V : Type*} (D : Digraph V) (e : DigraphArc D) :
    (digraphArcEquiv D e).1 = (e.tail, e.head) := by
  unfold digraphArcEquiv; rfl

@[simp]
theorem digraphArcEquiv_symm_tail {V : Type*} (D : Digraph V)
    (p : {p : V × V // D.Adj p.1 p.2}) :
    ((digraphArcEquiv D).symm p).tail = p.1.1 := by
  unfold digraphArcEquiv; rfl

@[simp]
theorem digraphArcEquiv_symm_head {V : Type*} (D : Digraph V)
    (p : {p : V × V // D.Adj p.1 p.2}) :
    ((digraphArcEquiv D).symm p).head = p.1.2 := by
  unfold digraphArcEquiv; rfl

/-- Canonical equivalence between `DigraphArc D` and `Σ x y, D.AdjHom x y`. -/
def digraphArcEquivSigmaAdjHom {V : Type*} (D : Digraph V) :
    DigraphArc D ≃ Σ x y, D.AdjHom x y :=
  (digraphArcEquiv D).trans (Digraph.sigmaAdjHomEquiv D).symm

@[simp]
theorem digraphArcEquivSigmaAdjHom_apply {V : Type*} (D : Digraph V) (e : DigraphArc D) :
    digraphArcEquivSigmaAdjHom D e = ⟨e.tail, e.head, ⟨e.adj⟩⟩ := by
  simp [digraphArcEquivSigmaAdjHom, digraphArcEquiv, Digraph.sigmaAdjHomEquiv_symm_apply]

@[simp]
theorem digraphArcEquivSigmaAdjHom_symm_tail {V : Type*} (D : Digraph V)
    (a : Σ x y, D.AdjHom x y) :
    ((digraphArcEquivSigmaAdjHom D).symm a).tail = a.1 := by
  rw [digraphArcEquivSigmaAdjHom, Equiv.symm_trans_apply, Equiv.symm_symm,
    digraphArcEquiv_symm_tail]
  exact congrArg Prod.fst (Digraph.sigmaAdjHomEquiv_apply_coe a)

@[simp]
theorem digraphArcEquivSigmaAdjHom_symm_head {V : Type*} (D : Digraph V)
    (a : Σ x y, D.AdjHom x y) :
    ((digraphArcEquivSigmaAdjHom D).symm a).head = a.2.1 := by
  rw [digraphArcEquivSigmaAdjHom, Equiv.symm_trans_apply, Equiv.symm_symm,
    digraphArcEquiv_symm_head]
  exact congrArg Prod.snd (Digraph.sigmaAdjHomEquiv_apply_coe a)

noncomputable instance instFintypeDigraphArc {V : Type*} [Fintype V] (D : Digraph V) :
    Fintype (DigraphArc D) :=
  let _ : Finite (DigraphArc D) :=
    Finite.of_injective (fun e : DigraphArc D ↦ (e.tail, e.head))
      fun a b h ↦ by ext; exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  Fintype.ofFinite (DigraphArc D)

/-- The cardinality of `DigraphArc D` equals `D.arcCount`. -/
theorem card_digraphArc_eq_arcCount {V : Type*} [Fintype V] (D : Digraph V) :
    Fintype.card (DigraphArc D) = D.arcCount := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  exact (Fintype.card_congr (show DigraphArc D ≃
      {p : V × V // p ∈ Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2)} from
    { toFun := fun e ↦ ⟨(e.tail, e.head), by simp [e.adj]⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2, (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl })).trans (Fintype.card_coe _)

/-- Strong connectivity on a finite vertex type with at least two vertices implies positive
outdegree at every vertex. -/
theorem outDegree_pos_of_isStronglyConnected {V : Type*} [Fintype V] [Nontrivial V]
    {D : Digraph V} (hconn : D.IsStronglyConnected) (v : V) : 0 < D.outDegree v := by
  obtain ⟨w, hvw⟩ := exists_ne v
  rw [Digraph.outDegree_pos_iff]
  rcases Relation.ReflTransGen.cases_head (hconn v w) with rfl | ⟨u, hvu, _⟩
  · exact absurd rfl hvw.symm
  · exact ⟨u, hvu⟩

/-- Strong connectivity on a finite vertex type with at least two vertices implies positive
indegree at every vertex. -/
theorem inDegree_pos_of_isStronglyConnected {V : Type*} [Fintype V] [Nontrivial V]
    {D : Digraph V} (hconn : D.IsStronglyConnected) (v : V) : 0 < D.inDegree v := by
  obtain ⟨u, huv⟩ := exists_ne v
  rw [Digraph.inDegree_pos_iff]
  rcases Relation.ReflTransGen.cases_tail (hconn u v) with rfl | ⟨w, _, hwv⟩
  · exact absurd rfl huv
  · exact ⟨w, hwv⟩

/-- Canonical `DirectedMultigraph` underlying a simple digraph `D : Digraph V`. -/
def toDirectedMultigraph {V : Type*} (D : Digraph V) : DirectedMultigraph V (DigraphArc D) where
  src e := e.tail
  tgt e := e.head

/-- Definitional expansion of `toDirectedMultigraph`. -/
theorem toDirectedMultigraph_def {V : Type*} (D : Digraph V) :
    toDirectedMultigraph D = ⟨DigraphArc.tail, DigraphArc.head⟩ := by
  unfold toDirectedMultigraph; rfl

@[simp, grind =]
theorem toDirectedMultigraph_src {V : Type*} (D : Digraph V) (e : DigraphArc D) :
    (toDirectedMultigraph D).src e = e.tail := by
  unfold toDirectedMultigraph; rfl

@[simp, grind =]
theorem toDirectedMultigraph_tgt {V : Type*} (D : Digraph V) (e : DigraphArc D) :
    (toDirectedMultigraph D).tgt e = e.head := by
  unfold toDirectedMultigraph; rfl

/-- Outdegree in `toDirectedMultigraph D` equals `D.outDegree`. -/
theorem outdeg_toDirectedMultigraph {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (v : V) :
    (toDirectedMultigraph D).outdeg v = D.outDegree v := by
  classical
  rw [DirectedMultigraph.outdeg_def, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.head)
    (fun e he ↦ by
      rw [DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src] at he
      simpa [he] using e.adj)
    (fun e₁ he₁ e₂ he₂ hhead ↦ by
      rw [DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src] at he₁ he₂
      ext
      · exact he₁.trans he₂.symm
      · exact hhead)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨v, w, hw⟩, (DirectedMultigraph.mem_outEdges _ _ _).mpr rfl, rfl⟩)

/-- Indegree in `toDirectedMultigraph D` equals `D.inDegree`. -/
theorem indeg_toDirectedMultigraph {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (v : V) :
    (toDirectedMultigraph D).indeg v = D.inDegree v := by
  classical
  rw [DirectedMultigraph.indeg_def, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.tail)
    (fun e he ↦ by
      rw [DirectedMultigraph.mem_inEdges, toDirectedMultigraph_tgt] at he
      simpa [he] using e.adj)
    (fun e₁ he₁ e₂ he₂ htail ↦ by
      rw [DirectedMultigraph.mem_inEdges, toDirectedMultigraph_tgt] at he₁ he₂
      ext
      · exact htail
      · exact he₁.trans he₂.symm)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u, v, hu⟩, (DirectedMultigraph.mem_inEdges _ _ _).mpr rfl, rfl⟩)

end DigraphArcs

/-! ### Oriented Spanning Trees, Weighted Laplacians, and Transition Matrices -/

section TreesAndLaplacians

variable {V R : Type*}

/-- Number `κ_u(D)` of `u`-rooted oriented spanning trees (in-arborescences) of `D`. -/
noncomputable def spanningTreeCount [Fintype V] (D : Digraph V) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun T : Finset (DigraphArc D) ↦
    (toDirectedMultigraph D).IsInArborescence u T).card

/-- Definitional expansion of `spanningTreeCount`. -/
theorem spanningTreeCount_def [Fintype V] (D : Digraph V) (u : V) :
    spanningTreeCount D u =
      (@Finset.filter (Finset (DigraphArc D)) ((toDirectedMultigraph D).IsInArborescence u)
        (Classical.decPred _) Finset.univ).card := by
  classical
  unfold spanningTreeCount
  congr 1

/-- Spanning tree enumerator `t_u(D)` of `D` with arc weights `w : DigraphArc D → R`. -/
noncomputable def weightedTreeEnumerator [Fintype V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) : R :=
  (toDirectedMultigraph D).arborescenceWeightSum w u

/-- Definitional expansion of `weightedTreeEnumerator`. -/
theorem weightedTreeEnumerator_def [Fintype V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) :
    weightedTreeEnumerator D w u = (toDirectedMultigraph D).arborescenceWeightSum w u := by
  unfold weightedTreeEnumerator; rfl

/-- Over any commutative ring `R`, `weightedTreeEnumerator` with unit weights equals
`(spanningTreeCount D u : R)`. -/
@[simp]
theorem weightedTreeEnumerator_one [Fintype V] [CommRing R] (D : Digraph V) (u : V) :
    weightedTreeEnumerator D (fun _ ↦ (1 : R)) u = (spanningTreeCount D u : R) := by
  classical
  have hZ : (toDirectedMultigraph D).arborescenceWeightSum (fun _ ↦ (1 : ℤ)) u =
      (spanningTreeCount D u : ℤ) := by
    rw [DirectedMultigraph.arborescenceWeightSum_one, spanningTreeCount_def]
  have hmap := (toDirectedMultigraph D).arborescenceWeightSum_map
    (fun _ ↦ (1 : ℤ)) u (Int.castRingHom R)
  rw [hZ, map_natCast] at hmap
  simpa [weightedTreeEnumerator_def, Function.comp_def] using hmap.symm

/-- `weightedTreeEnumerator` commutes with ring homomorphisms applied to arc weights. -/
theorem weightedTreeEnumerator_map [Fintype V] [CommRing R] {S : Type*} [CommRing S]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) (φ : R →+* S) :
    φ (weightedTreeEnumerator D w u) = weightedTreeEnumerator D (φ ∘ w) u := by
  rw [weightedTreeEnumerator_def, weightedTreeEnumerator_def]
  exact (toDirectedMultigraph D).arborescenceWeightSum_map w u φ

/-- Edge weights on `D` induced by vertex weights `w : V → R`, setting `w_{uv} = w_v`. -/
def vertexInducedWeight {D : Digraph V} (w : V → R) (e : DigraphArc D) : R :=
  w e.head

/-- Definitional expansion of `vertexInducedWeight`. -/
theorem vertexInducedWeight_def {D : Digraph V} (w : V → R) :
    vertexInducedWeight (D := D) w = fun e ↦ w e.head := by
  unfold vertexInducedWeight; rfl

@[simp, grind =]
theorem vertexInducedWeight_apply {D : Digraph V} (w : V → R) (e : DigraphArc D) :
    vertexInducedWeight w e = w e.head := by
  unfold vertexInducedWeight; rfl

/-- Weighted outdegree `d_u(D) = ∑_{uv ∈ E(D)} w_{uv}` of vertex `u` in `D`. -/
noncomputable def weightedOutDeg [Fintype V] [AddCommMonoid R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) : R := by
  classical
  exact ∑ v : V, if h : D.Adj u v then w ⟨u, v, h⟩ else 0

/-- Definitional expansion of `weightedOutDeg`. -/
theorem weightedOutDeg_def [Fintype V] [AddCommMonoid R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) :
    weightedOutDeg D w u =
      let _ := Classical.propDecidable
      ∑ v : V, if h : D.Adj u v then w ⟨u, v, h⟩ else 0 := by
  classical
  unfold weightedOutDeg
  congr 1

/-- `weightedOutDeg` equals the sum of `w e` over `outEdges u` in `toDirectedMultigraph D`. -/
theorem weightedOutDeg_eq_sum_outEdges [Fintype V] [DecidableEq V] [AddCommMonoid R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) :
    weightedOutDeg D w u = ∑ e ∈ (toDirectedMultigraph D).outEdges u, w e := by
  classical
  rw [weightedOutDeg_def]
  have h1 : (∑ v : V, if h : D.Adj u v then w ⟨u, v, h⟩ else 0) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ D.Adj u v),
        if h : D.Adj u v then w ⟨u, v, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : D.Adj u v <;> simp [h]
  rw [h1]
  refine Finset.sum_bij (fun v hv ↦ ⟨u, v, (Finset.mem_filter.mp hv).2⟩)
    (fun v _ ↦ (DirectedMultigraph.mem_outEdges _ _ _).mpr rfl)
    (fun _ _ _ _ h ↦ congrArg DigraphArc.head h)
    (fun e he ↦ by
      rw [DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src] at he
      refine ⟨e.head, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ e.adj⟩, ?_⟩
      ext <;> simp [he])
    (fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2])

/-- For unit weights, `weightedOutDeg D (fun _ ↦ 1) u = (D.outDegree u : R)`. -/
@[simp]
theorem weightedOutDeg_one [Fintype V] [Semiring R] (D : Digraph V) (u : V) :
    weightedOutDeg D (fun _ ↦ (1 : R)) u = (D.outDegree u : R) := by
  classical
  rw [weightedOutDeg_def, Digraph.outDegree_eq_card_filter, Finset.card_eq_sum_ones,
    Finset.sum_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    by_cases h : D.Adj u v <;> simp [h]

/-- Weight matrix `W_{uv} = w(u, v)` if `D.Adj u v` else `0`. -/
noncomputable def edgeWeightMatrix [Zero R] (D : Digraph V) (w : DigraphArc D → R) :
    Matrix V V R := by
  classical
  exact Matrix.of fun u v ↦ if h : D.Adj u v then w ⟨u, v, h⟩ else 0

/-- Definitional expansion of `edgeWeightMatrix`. -/
theorem edgeWeightMatrix_def [Zero R] (D : Digraph V) (w : DigraphArc D → R) :
    edgeWeightMatrix D w =
      Matrix.of fun u v ↦
        let _ := Classical.propDecidable
        if h : D.Adj u v then w ⟨u, v, h⟩ else 0 := by
  classical
  unfold edgeWeightMatrix
  rfl

@[simp, grind =]
theorem edgeWeightMatrix_apply_adj [Zero R] (D : Digraph V) (w : DigraphArc D → R)
    {u v : V} (h : D.Adj u v) : edgeWeightMatrix D w u v = w ⟨u, v, h⟩ := by
  classical
  simp [edgeWeightMatrix_def, h]

@[simp, grind =]
theorem edgeWeightMatrix_apply_not_adj [Zero R] (D : Digraph V) (w : DigraphArc D → R)
    {u v : V} (h : ¬ D.Adj u v) : edgeWeightMatrix D w u v = 0 := by
  classical
  simp [edgeWeightMatrix_def, h]

/-- `Matrix.outWeight` of `edgeWeightMatrix D w` equals `weightedOutDeg D w`. -/
@[simp]
theorem outWeight_edgeWeightMatrix [Fintype V] [AddCommMonoid R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) :
    (edgeWeightMatrix D w).outWeight u = weightedOutDeg D w u := by
  classical
  rw [Matrix.outWeight_def, weightedOutDeg_def]
  exact Finset.sum_congr rfl fun v _ ↦ by
    by_cases h : D.Adj u v <;> simp [h]

/-- For positive weights on all arcs, the support digraph of `edgeWeightMatrix D w` equals `D`. -/
theorem supportDigraph_edgeWeightMatrix {D : Digraph V} {w : DigraphArc D → ℝ}
    (hw : ∀ e, 0 < w e) :
    (edgeWeightMatrix D w).supportDigraph = D := by
  ext u v
  rw [Matrix.supportDigraph_adj]
  by_cases h : D.Adj u v
  · simp [hw ⟨u, v, h⟩, h]
  · simp [h]

/-- Outgoing Laplacian matrix `L_G` of weighted digraph `(D, w)`. -/
noncomputable def digraphLaplacian [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) : Matrix V V R :=
  (toDirectedMultigraph D).outLaplacianMatrix w

/-- Definitional expansion of `digraphLaplacian`. -/
theorem digraphLaplacian_def [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) :
    digraphLaplacian D w = (toDirectedMultigraph D).outLaplacianMatrix w := by
  unfold digraphLaplacian; rfl

/-- `digraphLaplacian D w` equals `(edgeWeightMatrix D w).outLaplacian`. -/
theorem digraphLaplacian_eq_outLaplacian [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) :
    digraphLaplacian D w = (edgeWeightMatrix D w).outLaplacian := by
  classical
  ext u v
  rw [digraphLaplacian_def, DirectedMultigraph.outLaplacianMatrix_apply,
    Matrix.outLaplacian_apply, ← weightedOutDeg_eq_sum_outEdges, outWeight_edgeWeightMatrix]
  congr 1
  by_cases h : D.Adj u v
  · have hfilt : ((toDirectedMultigraph D).outEdges u).filter (fun e ↦ e.head = v) =
        {⟨u, v, h⟩} := by
      ext e
      simp only [DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src,
        Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨ht, hh⟩ ↦ by ext <;> assumption, fun he ↦ by subst he; exact ⟨rfl, rfl⟩⟩
    rw [edgeWeightMatrix_apply_adj D w h]
    simpa [toDirectedMultigraph_tgt] using congrArg (fun s ↦ ∑ e ∈ s, w e) hfilt
  · have hfilt : ((toDirectedMultigraph D).outEdges u).filter (fun e ↦ e.head = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hhead
      rw [DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src] at he
      exact h (he ▸ hhead ▸ e.adj)
    rw [edgeWeightMatrix_apply_not_adj D w h]
    simpa [toDirectedMultigraph_tgt] using congrArg (fun s ↦ ∑ e ∈ s, w e) hfilt

@[simp]
theorem digraphLaplacian_apply_same [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) :
    digraphLaplacian D w u u =
      weightedOutDeg D w u - edgeWeightMatrix D w u u := by
  rw [digraphLaplacian_eq_outLaplacian, Matrix.outLaplacian_diag, outWeight_edgeWeightMatrix]

@[simp]
theorem digraphLaplacian_apply_of_ne [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) {u v : V} (huv : u ≠ v) :
    digraphLaplacian D w u v = -edgeWeightMatrix D w u v := by
  rw [digraphLaplacian_eq_outLaplacian, Matrix.outLaplacian_apply_of_ne _ huv]

/-- Every row of `digraphLaplacian D w` sums to zero. -/
theorem sum_row_digraphLaplacian [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) :
    ∑ v : V, digraphLaplacian D w u v = 0 := by
  rw [digraphLaplacian_def]
  exact (toDirectedMultigraph D).sum_row_outLaplacianMatrix w u

/-- Transition probability matrix `P_G` of a weighted digraph `(D, w)` over `ℝ`. -/
noncomputable def transitionMatrix [Fintype V] (D : Digraph V) (w : DigraphArc D → ℝ) :
    Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦
    if h : D.Adj u v then w ⟨u, v, h⟩ / weightedOutDeg D w u else 0

/-- Definitional expansion of `transitionMatrix`. -/
theorem transitionMatrix_def [Fintype V] (D : Digraph V) (w : DigraphArc D → ℝ) :
    transitionMatrix D w =
      Matrix.of fun u v ↦
        let _ := Classical.propDecidable
        if h : D.Adj u v then w ⟨u, v, h⟩ / weightedOutDeg D w u else 0 := by
  classical
  unfold transitionMatrix
  rfl

@[simp, grind =]
theorem transitionMatrix_apply_adj [Fintype V] (D : Digraph V) (w : DigraphArc D → ℝ)
    {u v : V} (h : D.Adj u v) :
    transitionMatrix D w u v = w ⟨u, v, h⟩ / weightedOutDeg D w u := by
  classical
  simp [transitionMatrix_def, h]

@[simp, grind =]
theorem transitionMatrix_apply_not_adj [Fintype V] (D : Digraph V) (w : DigraphArc D → ℝ)
    {u v : V} (h : ¬ D.Adj u v) :
    transitionMatrix D w u v = 0 := by
  classical
  simp [transitionMatrix_def, h]

/-- Unweighted random-walk transition matrix `P_D` with equal outgoing probabilities
`d_u^+(D)⁻¹`. -/
noncomputable def unitTransitionMatrix [Fintype V] (D : Digraph V) : Matrix V V ℝ :=
  transitionMatrix D (fun _ ↦ 1)

/-- Definitional expansion of `unitTransitionMatrix`. -/
theorem unitTransitionMatrix_def [Fintype V] (D : Digraph V) :
    unitTransitionMatrix D = transitionMatrix D (fun _ ↦ 1) := by
  unfold unitTransitionMatrix; rfl

@[simp, grind =]
theorem unitTransitionMatrix_apply_adj [Fintype V] (D : Digraph V) {u v : V} (h : D.Adj u v) :
    unitTransitionMatrix D u v = (D.outDegree u : ℝ)⁻¹ := by
  rw [unitTransitionMatrix_def, transitionMatrix_apply_adj D _ h, weightedOutDeg_one, one_div]

@[simp, grind =]
theorem unitTransitionMatrix_apply_not_adj [Fintype V] (D : Digraph V) {u v : V}
    (h : ¬ D.Adj u v) :
    unitTransitionMatrix D u v = 0 := by
  rw [unitTransitionMatrix_def, transitionMatrix_apply_not_adj D _ h]

/-- When edge weights are nonnegative and every vertex has positive weighted outdegree,
`transitionMatrix D w` is row-stochastic. -/
theorem isStochasticMatrix_transitionMatrix [Fintype V] (D : Digraph V)
    {w : DigraphArc D → ℝ} (hnn : ∀ e, 0 ≤ w e) (hd : ∀ u, 0 < weightedOutDeg D w u) :
    IsStochasticMatrix (transitionMatrix D w) := by
  classical
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · by_cases h : D.Adj u v
    · rw [transitionMatrix_apply_adj D w h]
      exact div_nonneg (hnn _) (hd u).le
    · rw [transitionMatrix_apply_not_adj D w h]
  · calc ∑ v : V, transitionMatrix D w u v
        = ∑ v : V, ((if h : D.Adj u v then w ⟨u, v, h⟩ else 0) / weightedOutDeg D w u) :=
          Finset.sum_congr rfl fun v _ ↦ by
            by_cases h : D.Adj u v <;> simp [h]
      _ = (∑ v : V, if h : D.Adj u v then w ⟨u, v, h⟩ else 0) / weightedOutDeg D w u :=
          (Finset.sum_div Finset.univ _ _).symm
      _ = weightedOutDeg D w u / weightedOutDeg D w u := by rw [weightedOutDeg_def]
      _ = 1 := div_self (hd u).ne'

/-- Membership in `Matrix.rowStochastic ℝ V` for `transitionMatrix D w`. -/
theorem transitionMatrix_mem_rowStochastic [Fintype V] [DecidableEq V] (D : Digraph V)
    {w : DigraphArc D → ℝ} (hnn : ∀ e, 0 ≤ w e) (hd : ∀ u, 0 < weightedOutDeg D w u) :
    transitionMatrix D w ∈ Matrix.rowStochastic ℝ V := by
  exact (isStochasticMatrix_iff_mem_rowStochastic _).mp
    (isStochasticMatrix_transitionMatrix D hnn hd)

/-- For positive weights on a strongly connected digraph with positive outdegrees everywhere,
`transitionMatrix D w` is irreducible. -/
theorem isIrreducible_transitionMatrix [Fintype V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) {w : DigraphArc D → ℝ}
    (hw : ∀ e, 0 < w e) (hd_out : ∀ u, 0 < D.outDegree u) :
    (transitionMatrix D w).IsIrreducible := by
  have hd_wt : ∀ u, 0 < weightedOutDeg D w u := by
    classical
    intro u
    obtain ⟨v, huv⟩ := Digraph.outDegree_pos_iff.mp (hd_out u)
    rw [weightedOutDeg_def]
    refine Finset.sum_pos' (fun k _ ↦ by split_ifs with hk <;> [exact (hw _).le; exact le_rfl])
      ⟨v, Finset.mem_univ v, by simp [huv, hw]⟩
  have hnn : ∀ u v, 0 ≤ transitionMatrix D w u v :=
    (isStochasticMatrix_transitionMatrix D (fun e ↦ (hw e).le) hd_wt).nonneg
  have hsupp : (transitionMatrix D w).supportDigraph = D := by
    ext u v
    rw [Matrix.supportDigraph_adj]
    by_cases h : D.Adj u v
    · simp [div_pos (hw _) (hd_wt u), h]
    · simp [h]
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hnn]
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [hsupp]
    exact hconn
  · obtain ⟨v, huv⟩ := Digraph.outDegree_pos_iff.mp (hd_out u)
    exact ⟨v, by simp [huv, div_pos (hw _) (hd_wt u)]⟩

/-- `1 - transitionMatrix D w` coincides with the outgoing Laplacian of `D` with normalized
arc weights `w(e) / d_{e.tail}(D)`. -/
theorem one_sub_transitionMatrix_eq_digraphLaplacian [Fintype V] [DecidableEq V] (D : Digraph V)
    {w : DigraphArc D → ℝ} (hd : ∀ u, weightedOutDeg D w u ≠ 0) :
    (1 : Matrix V V ℝ) - transitionMatrix D w =
      digraphLaplacian D (fun e ↦ w e / weightedOutDeg D w e.tail) := by
  have hout : ∀ u, weightedOutDeg D (fun e ↦ w e / weightedOutDeg D w e.tail) u = 1 := by
    classical
    intro u
    rw [weightedOutDeg_def]
    have hsum :
        (∑ v : V, if h : D.Adj u v then w ⟨u, v, h⟩ / weightedOutDeg D w u else 0) =
          (∑ v : V, if h : D.Adj u v then w ⟨u, v, h⟩ else 0) / weightedOutDeg D w u := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : D.Adj u v <;> simp [h]
    rw [hsum, ← weightedOutDeg_def, div_self (hd u)]
  ext u v
  rw [Matrix.sub_apply, digraphLaplacian_eq_outLaplacian, Matrix.outLaplacian_apply,
    outWeight_edgeWeightMatrix, hout]
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.one_apply_eq, ↓reduceIte]
    by_cases hdiag : D.Adj u u
    · simp [hdiag]
    · simp [hdiag]
  · simp only [Matrix.one_apply_ne huv, huv, ↓reduceIte, zero_sub]
    by_cases hadj : D.Adj u v
    · simp [hadj]
    · simp [hadj]

end TreesAndLaplacians

/-! ### Line Digraphs and Iterated Line Digraphs -/

section LineDigraph

/-- The line digraph `ℒ(D)` has vertices `DigraphArc D` and an arc `e → f` iff
`e.head = f.tail`. -/
def lineDigraph {V : Type*} (D : Digraph V) : Digraph (DigraphArc D) where
  Adj e f := e.head = f.tail

/-- Definitional expansion of `lineDigraph`. -/
theorem lineDigraph_def {V : Type*} (D : Digraph V) :
    lineDigraph D = ⟨fun e f ↦ e.head = f.tail⟩ := by
  unfold lineDigraph; rfl

@[simp, grind =]
theorem lineDigraph_adj {V : Type*} (D : Digraph V) (e f : DigraphArc D) :
    (lineDigraph D).Adj e f ↔ e.head = f.tail := by
  unfold lineDigraph; rfl

/-- Outdegree of `e` in `lineDigraph D` equals `D.outDegree e.head`. -/
@[simp]
theorem outDegree_lineDigraph {V : Type*} [Fintype V] (D : Digraph V) (e : DigraphArc D) :
    (lineDigraph D).outDegree e = D.outDegree e.head := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun f _ ↦ f.head)
    (fun f hf ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineDigraph_adj] at hf ⊢
      exact hf ▸ f.adj)
    (fun f₁ hf₁ f₂ hf₂ hhead ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineDigraph_adj] at hf₁ hf₂
      ext
      · exact hf₁.symm.trans hf₂
      · exact hhead)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨e.head, w, hw⟩, by simp, rfl⟩)

/-- Indegree of `e` in `lineDigraph D` equals `D.inDegree e.tail`. -/
@[simp]
theorem inDegree_lineDigraph {V : Type*} [Fintype V] (D : Digraph V) (e : DigraphArc D) :
    (lineDigraph D).inDegree e = D.inDegree e.tail := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun f _ ↦ f.tail)
    (fun f hf ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineDigraph_adj] at hf ⊢
      exact hf.symm ▸ f.adj)
    (fun f₁ hf₁ f₂ hf₂ htail ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineDigraph_adj] at hf₁ hf₂
      ext
      · exact htail
      · exact hf₁.trans hf₂.symm)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u, e.tail, hu⟩, by simp, rfl⟩)

/-- Weighted outdegree of `e` in `lineDigraph D` with vertex-induced weights `{w_f}` equals
the weighted outdegree of `e.head` in `(D, w)`. -/
@[simp]
theorem weightedOutDeg_lineDigraph_vertexInduced {V R : Type*} [Fintype V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (e : DigraphArc D) :
    weightedOutDeg (lineDigraph D) (vertexInducedWeight w) e = weightedOutDeg D w e.head := by
  classical
  rw [weightedOutDeg_eq_sum_outEdges, weightedOutDeg_eq_sum_outEdges]
  refine Finset.sum_bij (fun a _ ↦ a.head)
    (fun a ha ↦ by
      rw [DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src] at ha ⊢
      have hadj : (lineDigraph D).Adj a.tail a.head := a.adj
      rw [lineDigraph_adj, ha] at hadj
      exact hadj.symm)
    (fun a₁ ha₁ a₂ ha₂ hhead ↦ by
      rw [DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src] at ha₁ ha₂
      apply DigraphArc.ext
      · exact ha₁.trans ha₂.symm
      · exact hhead)
    (fun f hf ↦ by
      rw [DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src] at hf
      exact ⟨⟨e, f, (lineDigraph_adj D e f).mpr hf.symm⟩,
        (DirectedMultigraph.mem_outEdges _ _ _).mpr rfl, rfl⟩)
    (fun _ _ ↦ by simp)

/-- Helper bundling the vertex type and digraph of the `s`-th iterated line digraph `ℒ^s(D)`. -/
@[expose] def iteratedLineSystem {V : Type u} (D : Digraph V) : ℕ → Σ W : Type u, Digraph W
  | 0 => ⟨V, D⟩
  | s + 1 =>
    ⟨DigraphArc (iteratedLineSystem D s).2, lineDigraph (iteratedLineSystem D s).2⟩

/-- Vertex type of the `s`-th iterated line digraph `ℒ^s(D)`. -/
abbrev iteratedLineVertex {V : Type u} (D : Digraph V) (s : ℕ) : Type u :=
  (iteratedLineSystem D s).1

/-- The `s`-th iterated line digraph `ℒ^s(D)`: `ℒ^0(D) = D` and `ℒ^{s+1}(D) = ℒ(ℒ^s(D))`. -/
@[expose] def iteratedLineDigraph {V : Type u} (D : Digraph V) (s : ℕ) :
    Digraph (iteratedLineVertex D s) :=
  (iteratedLineSystem D s).2

@[simp]
theorem iteratedLineDigraph_zero {V : Type u} (D : Digraph V) :
    iteratedLineDigraph D 0 = D := rfl

@[simp]
theorem iteratedLineDigraph_succ {V : Type u} (D : Digraph V) (s : ℕ) :
    iteratedLineDigraph D (s + 1) = lineDigraph (iteratedLineDigraph D s) := rfl

noncomputable instance instFintypeIteratedLineVertex {V : Type u} [Fintype V] (D : Digraph V) :
    ∀ s : ℕ, Fintype (iteratedLineVertex D s)
  | 0 => inferInstanceAs (Fintype V)
  | s + 1 =>
    let _ := instFintypeIteratedLineVertex D s
    instFintypeDigraphArc (iteratedLineDigraph D s)

instance instDecidableEqIteratedLineVertex {V : Type u} [DecidableEq V] (D : Digraph V) :
    ∀ s : ℕ, DecidableEq (iteratedLineVertex D s)
  | 0 => inferInstanceAs (DecidableEq V)
  | s + 1 =>
    let _ := instDecidableEqIteratedLineVertex D s
    inferInstanceAs (DecidableEq (DigraphArc (iteratedLineDigraph D s)))

end LineDigraph

/-! ### Bicliques, Biclique Partitions, Biclique Digraphs, and Blow-Ups -/

section Bicliques

/-- A nonempty biclique `Q = (Q^(1), Q^(2))` in a digraph `D`, consisting of nonempty vertex
subsets `left` (`Q^(1)`) and `right` (`Q^(2)`) such that every arc from `left` to `right` is
present in `D`. -/
@[ext]
structure Biclique {V : Type*} (D : Digraph V) where
  /-- First vertex part `Q^(1)`. -/
  left : Finset V
  /-- Second vertex part `Q^(2)`. -/
  right : Finset V
  /-- `Q^(1)` is nonempty. -/
  left_nonempty : left.Nonempty
  /-- `Q^(2)` is nonempty. -/
  right_nonempty : right.Nonempty
  /-- Every `(u, v) ∈ Q^(1) × Q^(2)` is an arc of `D`. -/
  adj_mem : ∀ u ∈ left, ∀ v ∈ right, D.Adj u v

/-- A family `ε : ι → Biclique D` is a biclique partition of `D` if every arc of `D` lies in a
unique biclique `ε i`. -/
def IsBicliquePartition {V ι : Type*} (D : Digraph V) (ε : ι → Biclique D) : Prop :=
  ∀ e : DigraphArc D, ∃! i : ι, e.tail ∈ (ε i).left ∧ e.head ∈ (ε i).right

/-- Definitional expansion of `IsBicliquePartition`. -/
theorem isBicliquePartition_def {V ι : Type*} (D : Digraph V) (ε : ι → Biclique D) :
    IsBicliquePartition D ε ↔
      ∀ e : DigraphArc D, ∃! i : ι, e.tail ∈ (ε i).left ∧ e.head ∈ (ε i).right := by
  unfold IsBicliquePartition; rfl

@[simp, grind =]
theorem isBicliquePartition_iff {V ι : Type*} (D : Digraph V) (ε : ι → Biclique D) :
    IsBicliquePartition D ε ↔
      ∀ e : DigraphArc D, ∃! i : ι, e.tail ∈ (ε i).left ∧ e.head ∈ (ε i).right := by
  unfold IsBicliquePartition; rfl

/-- Every biclique partition `ε : ι → Biclique D` is injective since each biclique contains at
least one arc of `D`. -/
theorem IsBicliquePartition.injective {V ι : Type*} {D : Digraph V} {ε : ι → Biclique D}
    (hε : IsBicliquePartition D ε) : Function.Injective ε := by
  intro i j hij
  obtain ⟨u, hu⟩ := (ε i).left_nonempty
  obtain ⟨v, hv⟩ := (ε i).right_nonempty
  let e : DigraphArc D := ⟨u, v, (ε i).adj_mem u hu v hv⟩
  obtain ⟨k, _, huniq⟩ := hε e
  have hi : i = k := huniq i ⟨hu, hv⟩
  have hj : j = k := huniq j (by simpa [← hij] using ⟨hu, hv⟩)
  exact hi.trans hj.symm

/-- Whenever a biclique partition `ε` exists, `ι` is finite if `V` is finite. -/
theorem IsBicliquePartition.finite_index {V ι : Type*} [Finite V] {D : Digraph V}
    {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) : Finite ι := by
  refine Finite.of_injective (fun i ↦ ((ε i).left, (ε i).right)) fun i j hij ↦ ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hij
  exact hε.injective (by ext x <;> [exact Finset.ext_iff.mp h1 x; exact Finset.ext_iff.mp h2 x])

/-- The biclique digraph of a biclique family `ε : ι → Biclique D`: its vertices are the
bicliques `i : ι` and `i → j` is an arc iff `(ε i).right ∩ (ε j).left` is nonempty. -/
def bicliqueDigraph {V ι : Type*} {D : Digraph V} (ε : ι → Biclique D) : Digraph ι where
  Adj i j := ∃ u : V, u ∈ (ε i).right ∧ u ∈ (ε j).left

/-- Definitional expansion of `bicliqueDigraph`. -/
theorem bicliqueDigraph_def {V ι : Type*} {D : Digraph V} (ε : ι → Biclique D) :
    bicliqueDigraph ε = ⟨fun i j ↦ ∃ u : V, u ∈ (ε i).right ∧ u ∈ (ε j).left⟩ := by
  unfold bicliqueDigraph; rfl

@[simp, grind =]
theorem bicliqueDigraph_adj {V ι : Type*} {D : Digraph V} (ε : ι → Biclique D) (i j : ι) :
    (bicliqueDigraph ε).Adj i j ↔ ∃ u : V, u ∈ (ε i).right ∧ u ∈ (ε j).left := by
  unfold bicliqueDigraph; rfl

theorem bicliqueDigraph_adj_iff_inter_nonempty {V ι : Type*} [DecidableEq V] {D : Digraph V}
    (ε : ι → Biclique D) (i j : ι) :
    (bicliqueDigraph ε).Adj i j ↔ ((ε i).right ∩ (ε j).left).Nonempty := by
  simp [Finset.Nonempty]

/-- Biclique vertex weight `w(Q) = ∑ u ∈ Q^(2), w_u(G)`. -/
def bicliqueWeight {V R : Type*} {D : Digraph V} [AddCommMonoid R]
    (w : V → R) (Q : Biclique D) : R :=
  ∑ u ∈ Q.right, w u

/-- Definitional expansion of `bicliqueWeight`. -/
theorem bicliqueWeight_def {V R : Type*} {D : Digraph V} [AddCommMonoid R]
    (w : V → R) (Q : Biclique D) :
    bicliqueWeight w Q = ∑ u ∈ Q.right, w u := by
  unfold bicliqueWeight; rfl

/-- Edge weights of the weighted biclique digraph `Ω(ε)` over a field `K`. -/
noncomputable def omegaWeights {V ι K : Type*} [Fintype V] {D : Digraph V} [Field K]
    (w : V → K) (ε : ι → Biclique D) :
    DigraphArc (bicliqueDigraph ε) → K := by
  classical
  exact fun a ↦ bicliqueWeight w (ε a.head) *
    ∑ u ∈ (ε a.tail).right ∩ (ε a.head).left,
      w u / weightedOutDeg D (vertexInducedWeight w) u

/-- Definitional expansion of `omegaWeights`. -/
theorem omegaWeights_def {V ι K : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} [Field K]
    (w : V → K) (ε : ι → Biclique D) (a : DigraphArc (bicliqueDigraph ε)) :
    omegaWeights w ε a = bicliqueWeight w (ε a.head) *
      ∑ u ∈ (ε a.tail).right ∩ (ε a.head).left,
        w u / weightedOutDeg D (vertexInducedWeight w) u := by
  classical
  unfold omegaWeights
  congr 2
  ext x
  simp only [Finset.mem_inter]

/-- Edge weights of the weighted biclique digraph `Θ(ε)` (real weights with `w_v = 1`). -/
noncomputable def thetaWeights {V ι : Type*} [Fintype V] {D : Digraph V}
    (ε : ι → Biclique D) : DigraphArc (bicliqueDigraph ε) → ℝ := by
  classical
  exact fun a ↦ ((ε a.head).right.card : ℝ) *
    ∑ u ∈ (ε a.tail).right ∩ (ε a.head).left, (D.outDegree u : ℝ)⁻¹

/-- Definitional expansion of `thetaWeights`. -/
theorem thetaWeights_def {V ι : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (ε : ι → Biclique D) (a : DigraphArc (bicliqueDigraph ε)) :
    thetaWeights ε a = ((ε a.head).right.card : ℝ) *
      ∑ u ∈ (ε a.tail).right ∩ (ε a.head).left, (D.outDegree u : ℝ)⁻¹ := by
  classical
  unfold thetaWeights
  congr 2
  ext x
  simp only [Finset.mem_inter]

/-- `thetaWeights` coincides with `omegaWeights` at constant unit vertex weights `1`. -/
theorem thetaWeights_eq_omegaWeights_one {V ι : Type*} [Fintype V] {D : Digraph V}
    (ε : ι → Biclique D) :
    thetaWeights ε = omegaWeights (fun _ : V ↦ (1 : ℝ)) ε := by
  classical
  ext a
  have h1 : bicliqueWeight (fun _ : V ↦ (1 : ℝ)) (ε a.head) = ((ε a.head).right.card : ℝ) := by
    simp [bicliqueWeight_def]
  have h2 : vertexInducedWeight (D := D) (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := rfl
  simp only [thetaWeights_def, omegaWeights_def, h1, h2, weightedOutDeg_one, one_div]

/-- The `k`-blow up `D(k)` of `D : Digraph V` on `V × Fin k`. -/
def digraphBlowUp {V : Type*} (D : Digraph V) (k : ℕ) : Digraph (V × Fin k) where
  Adj u v := D.Adj u.1 v.1

/-- Definitional expansion of `digraphBlowUp`. -/
theorem digraphBlowUp_def {V : Type*} (D : Digraph V) (k : ℕ) :
    digraphBlowUp D k = ⟨fun u v ↦ D.Adj u.1 v.1⟩ := by
  unfold digraphBlowUp; rfl

@[simp, grind =]
theorem digraphBlowUp_adj {V : Type*} (D : Digraph V) (k : ℕ) (u v : V × Fin k) :
    (digraphBlowUp D k).Adj u v ↔ D.Adj u.1 v.1 := by
  unfold digraphBlowUp; rfl

/-- Outdegree in `digraphBlowUp D k` is `k * D.outDegree u.1`. -/
@[simp]
theorem outDegree_digraphBlowUp {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ)
    (u : V × Fin k) :
    (digraphBlowUp D k).outDegree u = k * D.outDegree u.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have hset : Finset.univ.filter (fun v : V × Fin k ↦ (digraphBlowUp D k).Adj u v) =
      (Finset.univ.filter (fun w : V ↦ D.Adj u.1 w)) ×ˢ Finset.univ := by
    ext ⟨w, b⟩
    simp
  rw [hset, Finset.card_product, Finset.card_fin, mul_comm]

/-- Indegree in `digraphBlowUp D k` is `k * D.inDegree u.1`. -/
@[simp]
theorem inDegree_digraphBlowUp {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ)
    (u : V × Fin k) :
    (digraphBlowUp D k).inDegree u = k * D.inDegree u.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  have hset : Finset.univ.filter (fun v : V × Fin k ↦ (digraphBlowUp D k).Adj v u) =
      (Finset.univ.filter (fun w : V ↦ D.Adj w u.1)) ×ˢ Finset.univ := by
    ext ⟨w, b⟩
    simp
  rw [hset, Finset.card_product, Finset.card_fin, mul_comm]

/-- The `k`-blow up of a biclique `Q` of `D` when `0 < k`. -/
def bicliqueBlowUp {V : Type*} {D : Digraph V} (Q : Biclique D) {k : ℕ} (hk : 0 < k) :
    Biclique (digraphBlowUp D k) where
  left := Q.left ×ˢ Finset.univ
  right := Q.right ×ˢ Finset.univ
  left_nonempty :=
    let ⟨u, hu⟩ := Q.left_nonempty
    ⟨(u, ⟨0, hk⟩), Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩⟩
  right_nonempty :=
    let ⟨v, hv⟩ := Q.right_nonempty
    ⟨(v, ⟨0, hk⟩), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩⟩
  adj_mem u hu v hv := by
    rw [Finset.mem_product] at hu hv
    exact Q.adj_mem u.1 hu.1 v.1 hv.1

@[simp]
theorem mem_bicliqueBlowUp_left {V : Type*} {D : Digraph V} (Q : Biclique D)
    {k : ℕ} (hk : 0 < k) (u : V × Fin k) :
    u ∈ (bicliqueBlowUp Q hk).left ↔ u.1 ∈ Q.left := by
  unfold bicliqueBlowUp; simp

@[simp]
theorem mem_bicliqueBlowUp_right {V : Type*} {D : Digraph V} (Q : Biclique D)
    {k : ℕ} (hk : 0 < k) (v : V × Fin k) :
    v ∈ (bicliqueBlowUp Q hk).right ↔ v.1 ∈ Q.right := by
  unfold bicliqueBlowUp; simp

@[simp]
theorem card_bicliqueBlowUp_left {V : Type*} {D : Digraph V} (Q : Biclique D)
    {k : ℕ} (hk : 0 < k) :
    (bicliqueBlowUp Q hk).left.card = k * Q.left.card := by
  unfold bicliqueBlowUp; simp [mul_comm]

@[simp]
theorem card_bicliqueBlowUp_right {V : Type*} {D : Digraph V} (Q : Biclique D)
    {k : ℕ} (hk : 0 < k) :
    (bicliqueBlowUp Q hk).right.card = k * Q.right.card := by
  unfold bicliqueBlowUp; simp [mul_comm]

/-- The natural biclique `Q_i = ({e | h(e) = i}, {f | t(f) = i})` of `lineDigraph D`
associated to a vertex `i` with positive outdegree and positive indegree. -/
noncomputable def lineBiclique {V : Type*} [Fintype V] (D : Digraph V) (i : V)
    (hout : 0 < D.outDegree i) (hin : 0 < D.inDegree i) : Biclique (lineDigraph D) := by
  classical
  exact
    { left := Finset.univ.filter fun e : DigraphArc D ↦ e.head = i
      right := Finset.univ.filter fun f : DigraphArc D ↦ f.tail = i
      left_nonempty := by
        obtain ⟨u, hui⟩ := Digraph.inDegree_pos_iff.mp hin
        exact ⟨⟨u, i, hui⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      right_nonempty := by
        obtain ⟨w, hiw⟩ := Digraph.outDegree_pos_iff.mp hout
        exact ⟨⟨i, w, hiw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      adj_mem := fun e he f hf ↦ by
        rw [Finset.mem_filter] at he hf
        rw [lineDigraph_adj]
        exact he.2.trans hf.2.symm }

@[simp]
theorem mem_lineBiclique_left {V : Type*} [Fintype V] (D : Digraph V) (i : V)
    (hout : 0 < D.outDegree i) (hin : 0 < D.inDegree i) (e : DigraphArc D) :
    e ∈ (lineBiclique D i hout hin).left ↔ e.head = i := by
  classical
  unfold lineBiclique
  simp

@[simp]
theorem mem_lineBiclique_right {V : Type*} [Fintype V] (D : Digraph V) (i : V)
    (hout : 0 < D.outDegree i) (hin : 0 < D.inDegree i) (f : DigraphArc D) :
    f ∈ (lineBiclique D i hout hin).right ↔ f.tail = i := by
  classical
  unfold lineBiclique
  simp

/-- Cardinality of `(lineBiclique D i hout hin).left` equals `D.inDegree i`. -/
@[simp]
theorem card_lineBiclique_left {V : Type*} [Fintype V] (D : Digraph V) (i : V)
    (hout : 0 < D.outDegree i) (hin : 0 < D.inDegree i) :
    (lineBiclique D i hout hin).left.card = D.inDegree i := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.tail)
    (fun e he ↦ by
      rw [mem_lineBiclique_left] at he
      simpa [he] using e.adj)
    (fun e₁ he₁ e₂ he₂ htail ↦ by
      rw [mem_lineBiclique_left] at he₁ he₂
      ext <;> [exact htail; exact he₁.trans he₂.symm])
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u, i, hu⟩, (mem_lineBiclique_left _ _ _ _ _).mpr rfl, rfl⟩)

/-- Cardinality of `(lineBiclique D i hout hin).right` equals `D.outDegree i`. -/
@[simp]
theorem card_lineBiclique_right {V : Type*} [Fintype V] (D : Digraph V) (i : V)
    (hout : 0 < D.outDegree i) (hin : 0 < D.inDegree i) :
    (lineBiclique D i hout hin).right.card = D.outDegree i := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun f _ ↦ f.head)
    (fun f hf ↦ by
      rw [mem_lineBiclique_right] at hf
      simpa [hf] using f.adj)
    (fun f₁ hf₁ f₂ hf₂ hhead ↦ by
      rw [mem_lineBiclique_right] at hf₁ hf₂
      ext <;> [exact hf₁.trans hf₂.symm; exact hhead])
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨i, w, hw⟩, (mem_lineBiclique_right _ _ _ _ _).mpr rfl, rfl⟩)

/-- Natural biclique family `{Q_i : i ∈ V(D), 0 < d_i^+(D) * d_i^-(D)}` of `lineDigraph D`. -/
noncomputable def lineBicliquePartition {V : Type*} [Fintype V] (D : Digraph V) :
    {i : V // 0 < D.outDegree i ∧ 0 < D.inDegree i} → Biclique (lineDigraph D) :=
  fun i ↦ lineBiclique D i.1 i.2.1 i.2.2

@[simp]
theorem lineBicliquePartition_apply {V : Type*} [Fintype V] (D : Digraph V)
    (i : {i : V // 0 < D.outDegree i ∧ 0 < D.inDegree i}) :
    lineBicliquePartition D i = lineBiclique D i.1 i.2.1 i.2.2 := by
  unfold lineBicliquePartition; rfl

end Bicliques

end Papers.arxiv_2307_01962
