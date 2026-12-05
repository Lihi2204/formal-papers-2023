module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00345.Hypergraph
public import Papers.arxiv_2304_00345.Hyperdigraph
public import Papers.arxiv_2304_00345.HyperdigraphMorphisms
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Reduced Hypergraphs, Projection Chain Maps, and Undirected Reduction

Formalizes the reduced hypergraph $\overline{\mathcal{H}}$, the sign-weighted projection
chain map $\pi$, naturality of $H_*(\pi)$ under hyperdigraph morphisms, and the undirected
reduction equating embedded hyperdigraph homology with embedded hypergraph homology under standard
Lean axioms.

## Main declarations

- `reducedHypergraph`, `hasNonemptyEdges_reducedHypergraph`, `reducedHypergraph_mono`,
  `HyperdigraphHom.toReducedHypergraph`, `SeqHyperdigraphHom.toReducedHypergraph`
- `seqProjChainMap`, `seqProjChainMap_single_eq_tupleChain`,
  `map_hyperdigraphChainSubmodule_seqProjChainMap_le`, `boundary_comp_seqProjChainMap`
- `hyperdigraphProjInfMap`, `hyperdigraphProjChainComplexMap`, `hyperdigraphProjHomologyMap`,
  `hyperdigraphProjHomologyMap_naturality`, `hyperdigraphProjHomologyMap_naturality_seq`
- `cellToSeqChain`, `undirectedHyperdigraphChainEquiv`, `undirectedHyperdigraphInfEquiv`,
  `hyperdigraphProjHomologyMap_bijective_of_isUndirected`,
  `undirectedHyperdigraphHomologyEquiv`, `hyperdigraphBetti_eq_reducedHypergraph_of_isUndirected`
-/

public section

noncomputable section

namespace Papers.arxiv_2304_00345

open CategoryTheory Finsupp

open scoped Hypergraph

/-! ### 1. Reduced hypergraphs and induced hypergraph morphisms -/

section ReducedHypergraph

/-- The reduced hypergraph $\overline{\mathcal{H}}$ of a hyperdigraph `H`, obtained by forgetting
the permutation component of each directed hyperedge `(σ, c)`. -/
def reducedHypergraph {V : Type*} (H : Hyperdigraph V) : _root_.Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s : Set V | ∃ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (c : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n),
    ⟨n, (σ, c)⟩ ∈ H.edgeSet ∧ (c.1.1 : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `reducedHypergraph`. -/
theorem reducedHypergraph_def {V : Type*} (H : Hyperdigraph V) :
    reducedHypergraph H = ⟨Set.univ, {s : Set V | ∃ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
      (c : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n),
      ⟨n, (σ, c)⟩ ∈ H.edgeSet ∧ (c.1.1 : Set V) = s}, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

/-- The vertex set of `reducedHypergraph H` is `Set.univ`. -/
@[simp]
theorem reducedHypergraph_vertexSet {V : Type*} (H : Hyperdigraph V) :
    V(reducedHypergraph H) = Set.univ := by rfl

/-- Every hyperedge of `reducedHypergraph H` is nonempty. -/
theorem hasNonemptyEdges_reducedHypergraph {V : Type*} (H : Hyperdigraph V) :
    (reducedHypergraph H).HasNonemptyEdges := by
  rintro s ⟨n, _, c, _, rfl⟩
  exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by rw [c.2]; exact Nat.succ_pos n))

/-- Membership characterization for `E(reducedHypergraph H)`. -/
@[simp]
theorem mem_reducedHypergraph_edgeSet_iff {V : Type*} (H : Hyperdigraph V) {s : Set V} :
    s ∈ E(reducedHypergraph H) ↔ ∃ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
      (c : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n),
      ⟨n, (σ, c)⟩ ∈ H.edgeSet ∧ (c.1.1 : Set V) = s := by rfl

/-- A `p`-cell `c` lies in `hypergraphEdgeSet (reducedHypergraph H) p` iff `(σ, c)` is a
directed `p`-hyperedge of `H` for some permutation `σ`. -/
theorem mem_hypergraphEdgeSet_reducedHypergraph_iff {V : Type*} (H : Hyperdigraph V) (p : ℕ)
    {c : AmbientHyperedge V p} :
    c ∈ hypergraphEdgeSet (reducedHypergraph H) p ↔
      ∃ σ : Equiv.Perm (Fin (p + 1)), (σ, c) ∈ H.edgesInDegree p := by
  rw [mem_hypergraphEdgeSet_iff, mem_reducedHypergraph_edgeSet_iff]
  refine ⟨?_, fun ⟨σ, hσ⟩ ↦ ⟨p, σ, c, hσ, rfl⟩⟩
  rintro ⟨n, σ, d, hd, hcd⟩
  have hfin : d.1.1 = c.1.1 := Finset.coe_injective hcd
  have hnp : n = p := by have hc := c.2; have hd' := d.2; rw [hfin, hc] at hd'; omega
  subst hnp; obtain rfl : d = c := AbstractSimplicialComplex.RealizationCell.ext hfin
  exact ⟨σ, hd⟩

/-- Sub-hyperdigraph inclusion induces subhypergraph inclusion on reduced hypergraphs. -/
theorem reducedHypergraph_mono {V : Type*} {H₁ H₂ : Hyperdigraph V} (h : H₁ ≤ H₂) :
    (reducedHypergraph H₁).IsSubhypergraph (reducedHypergraph H₂) := by
  rw [_root_.Hypergraph.isSubhypergraph_iff]
  exact ⟨Set.Subset.rfl, fun _ ⟨n, σ, c, hc, hs⟩ ↦ ⟨n, σ, c, h hc, hs⟩⟩

private theorem range_permCellEquivEmbedding {V : Type*} [LinearOrder V] {n : ℕ}
    (e : DirectedHyperedge V n) :
    Set.range (permCellEquivEmbedding V n e) = (e.2.1.1 : Set V) := by
  have hc : ⇑(permCellEquivEmbedding V n e) = e.2.vertexEmbedding ∘ e.1 := rfl
  rw [hc, e.1.surjective.range_comp, ← e.2.image_vertexEmbedding,
    Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- Reduced hypergraph morphism induced by `f : HyperdigraphHom H₁ H₂`. -/
def HyperdigraphHom.toReducedHypergraph {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂) :
    HypergraphHom (reducedHypergraph H₁) (reducedHypergraph H₂) where
  toFun := f
  map_vertex' _ _ := Set.mem_univ _
  map_edge' s hs := by
    rcases (mem_reducedHypergraph_edgeSet_iff H₁).mp hs with ⟨n, σ, c, hc, rfl⟩
    refine (mem_reducedHypergraph_edgeSet_iff H₂).mpr
      ⟨n, (f.mapEdge (σ, c)).1, (f.mapEdge (σ, c)).2, f.map_edge' hc, ?_⟩
    rw [← range_permCellEquivEmbedding, ← range_permCellEquivEmbedding (σ, c), ← Set.range_comp]
    simp [Function.comp_def]; rfl

/-- Underlying vertex map of `f.toReducedHypergraph`. -/
@[simp]
theorem HyperdigraphHom.coe_toReducedHypergraph {V₁ V₂ : Type*} [LinearOrder V₁]
    [LinearOrder V₂] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂) :
    ⇑f.toReducedHypergraph = f := by rfl

/-- `HyperdigraphHom.toReducedHypergraph` sends the identity morphism to the identity. -/
@[simp]
theorem HyperdigraphHom.toReducedHypergraph_id {V : Type*} [LinearOrder V] (H : Hyperdigraph V) :
    (HyperdigraphHom.id H).toReducedHypergraph = HypergraphHom.id (reducedHypergraph H) := by
  apply DFunLike.coe_injective; rfl

/-- `HyperdigraphHom.toReducedHypergraph` preserves composition. -/
@[simp]
theorem HyperdigraphHom.toReducedHypergraph_comp {V₁ V₂ V₃ : Type*} [LinearOrder V₁]
    [LinearOrder V₂] [LinearOrder V₃] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂}
    {H₃ : Hyperdigraph V₃} (g : HyperdigraphHom H₂ H₃) (f : HyperdigraphHom H₁ H₂) :
    (g.comp f).toReducedHypergraph = g.toReducedHypergraph.comp f.toReducedHypergraph := by
  apply DFunLike.coe_injective; rfl

/-- Reduced hypergraph morphism induced by `f : SeqHyperdigraphHom H₁ H₂`. -/
def SeqHyperdigraphHom.toReducedHypergraph {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : SeqHyperdigraphHom H₁ H₂) :
    HypergraphHom (reducedHypergraph H₁) (reducedHypergraph H₂) where
  toFun := f
  map_vertex' _ _ := Set.mem_univ _
  map_edge' s hs := by
    rcases (mem_reducedHypergraph_edgeSet_iff H₁).mp hs with ⟨n, σ, c, hc, rfl⟩
    refine (mem_reducedHypergraph_edgeSet_iff H₂).mpr
      ⟨n, (f.mapEdge (σ, c)).1, (f.mapEdge (σ, c)).2, f.map_edge' hc, ?_⟩
    rw [← range_permCellEquivEmbedding, ← range_permCellEquivEmbedding (σ, c), ← Set.range_comp]
    simp [Function.comp_def]; rfl

/-- Underlying vertex map of `f.toReducedHypergraph` for `SeqHyperdigraphHom`. -/
@[simp]
theorem SeqHyperdigraphHom.coe_toReducedHypergraph {V₁ V₂ : Type*} [LinearOrder V₁]
    [LinearOrder V₂] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂}
    (f : SeqHyperdigraphHom H₁ H₂) : ⇑f.toReducedHypergraph = f := by rfl

/-- `SeqHyperdigraphHom.toReducedHypergraph` sends the identity morphism to the identity. -/
@[simp]
theorem SeqHyperdigraphHom.toReducedHypergraph_id {V : Type*} [LinearOrder V]
    (H : Hyperdigraph V) :
    (SeqHyperdigraphHom.id H).toReducedHypergraph = HypergraphHom.id (reducedHypergraph H) := by
  apply DFunLike.coe_injective; rfl

/-- `SeqHyperdigraphHom.toReducedHypergraph` preserves composition. -/
@[simp]
theorem SeqHyperdigraphHom.toReducedHypergraph_comp {V₁ V₂ V₃ : Type*} [LinearOrder V₁]
    [LinearOrder V₂] [LinearOrder V₃] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂}
    {H₃ : Hyperdigraph V₃} (g : SeqHyperdigraphHom H₂ H₃) (f : SeqHyperdigraphHom H₁ H₂) :
    (g.comp f).toReducedHypergraph = g.toReducedHypergraph.comp f.toReducedHypergraph := by
  apply DFunLike.coe_injective; rfl

end ReducedHypergraph

/-! ### 2. Projection chain map $\pi$ and chain map theorem -/

section ProjectionChainMap

/-- Sign-weighted projection $\pi : S_p(V; R) \to C_p(V; R)$ sending `(σ, c)` to `sign(σ) • c`. -/
def seqProjChainMap (V : Type*) (R : Type*) [Ring R] (p : ℕ) :
    SeqChain V R p →ₗ[R]
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p :=
  Finsupp.linearCombination R fun e ↦ ((Equiv.Perm.sign e.1 : ℤ) : R) • Finsupp.single e.2 1

/-- Definitional unfolding of `seqProjChainMap`. -/
theorem seqProjChainMap_def (V : Type*) (R : Type*) [Ring R] (p : ℕ) :
    seqProjChainMap V R p = Finsupp.linearCombination R fun e ↦
      ((Equiv.Perm.sign e.1 : ℤ) : R) • Finsupp.single e.2 1 := by rfl

/-- Evaluation of `seqProjChainMap` on a single directed `p`-hyperedge with coefficient `a`. -/
@[simp]
theorem seqProjChainMap_single {V : Type*} (R : Type*) [Ring R] (p : ℕ)
    (e : DirectedHyperedge V p) (a : R) :
    seqProjChainMap V R p (Finsupp.single e a) =
      Finsupp.single e.2 (((Equiv.Perm.sign e.1 : ℤ) : R) * a) := by
  rw [seqProjChainMap_def, Finsupp.linearCombination_single, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, Int.cast_comm]

/-- Relation between `seqProjChainMap` on a single directed hyperedge and `tupleChain`. -/
theorem seqProjChainMap_single_eq_tupleChain {V : Type*} [LinearOrder V] (R : Type*) [Ring R]
    (p : ℕ) (e : DirectedHyperedge V p) (a : R) :
    seqProjChainMap V R p (Finsupp.single e a) =
      a • TauCeti.OrderedSimplicialChain.tupleChain R (permCellEquivEmbedding V p e) := by
  rw [seqProjChainMap_single, show ⇑(permCellEquivEmbedding V p e) = e.2.vertexEmbedding ∘ e.1
      from rfl, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
    smul_eq_mul, mul_one, Int.cast_comm]

/-- `seqProjChainMap` maps `F_p(H; R)` into `C_p(reducedHypergraph H; R)`. -/
theorem map_hyperdigraphChainSubmodule_seqProjChainMap_le {V : Type*} (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) :
    (hyperdigraphChainSubmodule H R p).map (seqProjChainMap V R p) ≤
      hypergraphChainSubmodule (reducedHypergraph H) R p := by
  rw [hyperdigraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, seqProjChainMap_single, ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem _ _ <| by
    rw [hypergraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def]
    exact Submodule.subset_span
      ⟨e.2, (mem_hypergraphEdgeSet_reducedHypergraph_iff H p).mpr ⟨e.1, he⟩, rfl⟩

/-- `seqProjChainMap` commutes with boundary maps on $S_*(V; R)$ and $C_*(V; R)$. -/
theorem boundary_comp_seqProjChainMap (V : Type*) [LinearOrder V] (R : Type*) [Ring R] (p : ℕ) :
    (TauCeti.OrderedSimplicialChain.boundary R p).comp (seqProjChainMap V R (p + 1)) =
      (seqProjChainMap V R p).comp (seqBoundary V R p) := by
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    seqProjChainMap_single_eq_tupleChain R (p + 1) e 1, one_smul, seqBoundary_single, map_sum,
    map_smul, seqProjChainMap_single_eq_tupleChain R p _ 1]
  rw [TauCeti.OrderedSimplicialChain.boundary_tupleChain
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.univ_nonempty.image _))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show ⇑(permCellEquivEmbedding V p (seqFace p j e)) =
      ⇑(permCellEquivEmbedding V (p + 1) e) ∘ j.succAbove from by
        ext k; simp [permCellEquivEmbedding_seqFace]]

private theorem seqProjChainMap_comp_lmapDomain {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : _root_.Hypergraph V₁} {H₂ : _root_.Hypergraph V₂} (f : HypergraphHom H₁ H₂) {p : ℕ}
    (m : DirectedHyperedge V₁ p → DirectedHyperedge V₂ p)
    (hm : ∀ e k, permCellEquivEmbedding V₂ p (m e) k = f (permCellEquivEmbedding V₁ p e k))
    (R : Type*) [Ring R] :
    (TauCeti.OrderedSimplicialChain.map R f.toSimplicialMap p).comp (seqProjChainMap V₁ R p) =
      (seqProjChainMap V₂ R p).comp (Finsupp.lmapDomain R R m) := by
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, seqProjChainMap_single_eq_tupleChain,
    one_smul]
  rw [TauCeti.OrderedSimplicialChain.map_tupleChain _
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.univ_nonempty.image _)),
    show ⇑f.toSimplicialMap ∘ ⇑(permCellEquivEmbedding V₁ p e) =
      ⇑(permCellEquivEmbedding V₂ p (m e)) from by
    ext k; simp only [Function.comp_apply, HypergraphHom.coe_toSimplicialMap]
    exact (hm e k).symm]

/-- `seqProjChainMap` is natural with respect to order-preserving hyperdigraph morphisms. -/
theorem seqProjChainMap_comp_seqChainMap {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    (TauCeti.OrderedSimplicialChain.map R f.toReducedHypergraph.toSimplicialMap p).comp
        (seqProjChainMap V₁ R p) =
      (seqProjChainMap V₂ R p).comp (seqChainMap f R p) :=
  seqProjChainMap_comp_lmapDomain f.toReducedHypergraph f.mapEdge (fun e k ↦ by simp; rfl) R

/-- `seqProjChainMap` is natural with respect to sequence-preserving hyperdigraph morphisms. -/
theorem seqProjChainMap_comp_seqHyperdigraphChainMap {V₁ V₂ : Type*} [LinearOrder V₁]
    [LinearOrder V₂] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂}
    (f : SeqHyperdigraphHom H₁ H₂) (R : Type*) [Ring R] (p : ℕ) :
    (TauCeti.OrderedSimplicialChain.map R f.toReducedHypergraph.toSimplicialMap p).comp
        (seqProjChainMap V₁ R p) =
      (seqProjChainMap V₂ R p).comp (seqHyperdigraphChainMap f R p) :=
  seqProjChainMap_comp_lmapDomain f.toReducedHypergraph f.mapEdge (fun e k ↦ by simp; rfl) R

end ProjectionChainMap

/-! ### 3. Induced infimum chain map and natural homology morphism -/

section HomologyProjection
universe u

section
variable {V : Type*} [LinearOrder V]

/-- Degree-`p` infimum projection
$\Omega_p(\vec{\mathcal{H}}; R) \to \mathrm{Inf}_p(\overline{\mathcal{H}}; R)$. -/
def hyperdigraphProjInfMap (H : Hyperdigraph V) (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphInfSubmodule H R p →ₗ[R] hypergraphInfSubmodule (reducedHypergraph H) R p :=
  AlgebraicTopology.infMap (seqProjChainMap V R) (boundary_comp_seqProjChainMap V R)
    (map_hyperdigraphChainSubmodule_seqProjChainMap_le H R) p

/-- Definitional unfolding of `hyperdigraphProjInfMap`. -/
theorem hyperdigraphProjInfMap_def (H : Hyperdigraph V) (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphProjInfMap H R p = AlgebraicTopology.infMap (seqProjChainMap V R)
      (boundary_comp_seqProjChainMap V R)
      (map_hyperdigraphChainSubmodule_seqProjChainMap_le H R) p := by rfl

/-- Underlying ordered simplicial chain of `hyperdigraphProjInfMap H R p x`. -/
@[simp]
theorem coe_hyperdigraphProjInfMap (H : Hyperdigraph V) (R : Type*) [Ring R] (p : ℕ)
    (x : hyperdigraphInfSubmodule H R p) :
    (hyperdigraphProjInfMap H R p x :
        TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p) =
      seqProjChainMap V R p x.1 := by rfl

/-- Categorical infimum chain complex morphism induced by $\pi$. -/
def hyperdigraphProjChainComplexMap (H : Hyperdigraph V) (R : Type*) [Ring R] :
    hyperdigraphInfChainComplex H R ⟶ hypergraphInfChainComplex (reducedHypergraph H) R :=
  AlgebraicTopology.infChainMap (seqBoundary_comp_seqBoundary V R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n) (seqProjChainMap V R)
    (boundary_comp_seqProjChainMap V R) (map_hyperdigraphChainSubmodule_seqProjChainMap_le H R)

/-- Degree-`p` component of `hyperdigraphProjChainComplexMap`. -/
@[simp]
theorem hyperdigraphProjChainComplexMap_f (H : Hyperdigraph V) (R : Type*) [Ring R] (p : ℕ) :
    (hyperdigraphProjChainComplexMap H R).f p = ModuleCat.ofHom
      ((ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
        ((hyperdigraphProjInfMap H R p).comp (ULift.moduleEquiv (R := R)).toLinearMap)) := by rfl

/-- Embedded homology morphism
$H_p(\pi) : H_p(\vec{\mathcal{H}}; R) \to H_p(\overline{\mathcal{H}}; R)$. -/
def hyperdigraphProjHomologyMap (H : Hyperdigraph V) (R : Type*) [Ring R] (p : ℕ) :
    HyperdigraphEmbeddedHomology H R p →ₗ[R]
      HypergraphEmbeddedHomology (reducedHypergraph H) R p :=
  AlgebraicTopology.infHomologyMap (seqBoundary_comp_seqBoundary V R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n) (seqProjChainMap V R)
    (boundary_comp_seqProjChainMap V R) (map_hyperdigraphChainSubmodule_seqProjChainMap_le H R) p

/-- Definitional unfolding of `hyperdigraphProjHomologyMap`. -/
theorem hyperdigraphProjHomologyMap_def (H : Hyperdigraph V) (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphProjHomologyMap H R p = AlgebraicTopology.infHomologyMap
      (seqBoundary_comp_seqBoundary V R) (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary
        R n) (seqProjChainMap V R) (boundary_comp_seqProjChainMap V R)
      (map_hyperdigraphChainSubmodule_seqProjChainMap_le H R) p := by rfl

end

private theorem projHomologyMap_naturality_aux {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂}
    (f : HypergraphHom (reducedHypergraph H₁) (reducedHypergraph H₂))
    {R : Type*} [Ring R] (p : ℕ) (cMap : ∀ n, SeqChain V₁ R n →ₗ[R] SeqChain V₂ R n)
    (hc : ∀ n, (seqBoundary V₂ R n).comp (cMap (n + 1)) = (cMap n).comp (seqBoundary V₁ R n))
    (hle : ∀ n, (hyperdigraphChainSubmodule H₁ R n).map (cMap n) ≤
      hyperdigraphChainSubmodule H₂ R n)
    (hnat : (TauCeti.OrderedSimplicialChain.map R f.toSimplicialMap p).comp
        (seqProjChainMap V₁ R p) = (seqProjChainMap V₂ R p).comp (cMap p)) :
    (hypergraphHomologyMap f R p).comp (hyperdigraphProjHomologyMap H₁ R p) =
      (hyperdigraphProjHomologyMap H₂ R p).comp (AlgebraicTopology.infHomologyMap
        (seqBoundary_comp_seqBoundary V₁ R) (seqBoundary_comp_seqBoundary V₂ R)
        cMap hc hle p) := by
  apply Submodule.linearMap_qext; ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hypergraphHomologyMap_def,
    hyperdigraphProjHomologyMap_def]
  rw [AlgebraicTopology.infHomologyMap_mk, AlgebraicTopology.infHomologyMap_mk,
    AlgebraicTopology.infHomologyMap_mk, AlgebraicTopology.infHomologyMap_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext <|
    congrArg (fun g ↦ g x.1.1) hnat)

/-- Naturality of $H_p(\pi)$ with respect to order-preserving hyperdigraph morphisms. -/
theorem hyperdigraphProjHomologyMap_naturality {V₁ V₂ : Type u} [LinearOrder V₁]
    [LinearOrder V₂] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂}
    (f : HyperdigraphHom H₁ H₂) (R : Type*) [Ring R] (p : ℕ) :
    (hypergraphHomologyMap f.toReducedHypergraph R p).comp (hyperdigraphProjHomologyMap H₁ R p) =
      (hyperdigraphProjHomologyMap H₂ R p).comp (hyperdigraphHomologyMap f R p) :=
  projHomologyMap_naturality_aux f.toReducedHypergraph p (seqChainMap f R)
    (seqBoundary_comp_seqChainMap f R) (map_hyperdigraphChainSubmodule_le f R)
    (seqProjChainMap_comp_seqChainMap f R p)

/-- Naturality of $H_p(\pi)$ with respect to sequence-preserving hyperdigraph morphisms. -/
theorem hyperdigraphProjHomologyMap_naturality_seq {V₁ V₂ : Type u} [LinearOrder V₁]
    [LinearOrder V₂] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂}
    (f : SeqHyperdigraphHom H₁ H₂) (R : Type*) [Ring R] (p : ℕ) :
    (hypergraphHomologyMap f.toReducedHypergraph R p).comp (hyperdigraphProjHomologyMap H₁ R p) =
      (hyperdigraphProjHomologyMap H₂ R p).comp (seqHyperdigraphHomologyMap f R p) :=
  projHomologyMap_naturality_aux f.toReducedHypergraph p (seqHyperdigraphChainMap f R)
    (seqBoundary_comp_seqHyperdigraphChainMap f R) (map_hyperdigraphChainSubmodule_seq_le f R)
    (seqProjChainMap_comp_seqHyperdigraphChainMap f R p)

end HomologyProjection

/-! ### 4. Undirected hyperdigraph reduction -/

section UndirectedReduction

variable {V : Type*}

/-- Characterization of `H.edgesInDegree p` in an undirected hyperdigraph `H`. -/
theorem mem_edgesInDegree_of_isUndirected {H : Hyperdigraph V} (hH : H.IsUndirected) {p : ℕ}
    {e : DirectedHyperedge V p} :
    e ∈ H.edgesInDegree p ↔ e.1 = 1 ∧ e.2 ∈ hypergraphEdgeSet (reducedHypergraph H) p := by
  refine ⟨fun he ↦ ⟨hH he, (mem_hypergraphEdgeSet_reducedHypergraph_iff H p).mpr ⟨e.1, he⟩⟩, ?_⟩
  rintro ⟨h1, hc⟩
  rcases (mem_hypergraphEdgeSet_reducedHypergraph_iff H p).mp hc with ⟨σ, hσ⟩
  have hσ1 : σ = 1 := hH hσ; subst hσ1
  exact (Prod.ext h1 rfl : e = (1, e.2)).symm ▸ hσ

/-- Ambient inclusion `c ↦ (1, c)` from ordered simplicial chains to sequence chains. -/
def cellToSeqChain (V : Type*) (R : Type*) [Ring R] (p : ℕ) :
    TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p →ₗ[R] SeqChain V R p :=
  Finsupp.lmapDomain R R (fun c ↦ ((1 : Equiv.Perm (Fin (p + 1))), c))

/-- Definitional unfolding of `cellToSeqChain`. -/
theorem cellToSeqChain_def (V : Type*) (R : Type*) [Ring R] (p : ℕ) :
    cellToSeqChain V R p =
      Finsupp.lmapDomain R R (fun c ↦ ((1 : Equiv.Perm (Fin (p + 1))), c)) := by rfl

/-- Evaluation of `cellToSeqChain` on a single cell. -/
@[simp]
theorem cellToSeqChain_single (R : Type*) [Ring R] (p : ℕ) (c : AmbientHyperedge V p) (a : R) :
    cellToSeqChain V R p (Finsupp.single c a) = Finsupp.single (1, c) a := by
  rw [cellToSeqChain_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `seqProjChainMap` is a left inverse to `cellToSeqChain`. -/
theorem seqProjChainMap_comp_cellToSeqChain (V : Type*) (R : Type*) [Ring R] (p : ℕ) :
    (seqProjChainMap V R p).comp (cellToSeqChain V R p) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_; simp

/-- `cellToSeqChain` commutes with boundaries on $C_*(V; R)$ and $S_*(V; R)$. -/
theorem seqBoundary_comp_cellToSeqChain (V : Type*) [LinearOrder V] (R : Type*) [Ring R]
    (p : ℕ) :
    (seqBoundary V R p).comp (cellToSeqChain V R (p + 1)) =
      (cellToSeqChain V R p).comp (TauCeti.OrderedSimplicialChain.boundary R p) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    cellToSeqChain_single, seqBoundary_single, TauCeti.OrderedSimplicialChain.boundary_single,
    map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    congr 2; apply (permCellEquivEmbedding V p).injective; ext k
    simp [AbstractSimplicialComplex.RealizationCell.vertexEmbedding_face]

/-- For undirected `H`, `cellToSeqChain` is left inverse to `seqProjChainMap` on $F_p(H; R)$. -/
theorem cellToSeqChain_seqProjChainMap_eq_of_isUndirected {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) {x : SeqChain V R p}
    (hx : x ∈ hyperdigraphChainSubmodule H R p) :
    cellToSeqChain V R p (seqProjChainMap V R p x) = x := by
  rw [hyperdigraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def] at hx
  refine Submodule.span_induction (p := fun z _ ↦
      cellToSeqChain V R p (seqProjChainMap V R p z) = z)
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simp [hu, hv]) (fun r _ _ hu ↦ by simp [hu]) hx
  rintro _ ⟨e, he, rfl⟩; have h1 : e.1 = 1 := hH he
  simp [h1, show (1, e.2) = e from Prod.ext h1.symm rfl]

/-- For undirected `H`, `cellToSeqChain` maps `C_p(reducedHypergraph H; R)` into `F_p(H; R)`. -/
theorem map_hypergraphChainSubmodule_cellToSeqChain_le_of_isUndirected {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) :
    (hypergraphChainSubmodule (reducedHypergraph H) R p).map (cellToSeqChain V R p) ≤
      hyperdigraphChainSubmodule H R p := by
  rw [hypergraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, cellToSeqChain_single, mem_hyperdigraphChainSubmodule_iff]
  intro e he
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset he),
    mem_edgesInDegree_of_isUndirected hH]
  exact ⟨rfl, hc⟩

/-- For undirected `H`, `seqProjChainMap` maps `F_p(H; R)` onto `C_p(reducedHypergraph H; R)`. -/
theorem map_hyperdigraphChainSubmodule_seqProjChainMap_of_isUndirected {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) :
    (hyperdigraphChainSubmodule H R p).map (seqProjChainMap V R p) =
      hypergraphChainSubmodule (reducedHypergraph H) R p :=
  le_antisymm (map_hyperdigraphChainSubmodule_seqProjChainMap_le H R p) fun y hy ↦
    ⟨cellToSeqChain V R p y, map_hypergraphChainSubmodule_cellToSeqChain_le_of_isUndirected
        hH R p ⟨y, hy, rfl⟩, congrArg (fun g ↦ g y) (seqProjChainMap_comp_cellToSeqChain V R p)⟩

/-- For undirected `H`, `F_p(H; R)` equals the image of `C_p(reducedHypergraph H; R)` under
`cellToSeqChain`. -/
theorem hyperdigraphChainSubmodule_eq_map_of_isUndirected {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphChainSubmodule H R p =
      (hypergraphChainSubmodule (reducedHypergraph H) R p).map (cellToSeqChain V R p) :=
  le_antisymm (fun x hx ↦ ⟨seqProjChainMap V R p x,
      map_hyperdigraphChainSubmodule_seqProjChainMap_le H R p ⟨x, hx, rfl⟩,
      cellToSeqChain_seqProjChainMap_eq_of_isUndirected hH R p hx⟩)
    (map_hypergraphChainSubmodule_cellToSeqChain_le_of_isUndirected hH R p)

/-- Degree-`p` `R`-linear chain equivalence between undirected `H` and `reducedHypergraph H`. -/
def undirectedHyperdigraphChainEquiv {H : Hyperdigraph V} (hH : H.IsUndirected)
    (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphChainSubmodule H R p ≃ₗ[R] hypergraphChainSubmodule (reducedHypergraph H) R p :=
  LinearEquiv.ofLinearMap
    ((seqProjChainMap V R p).restrict fun _ hx ↦
      map_hyperdigraphChainSubmodule_seqProjChainMap_le H R p ⟨_, hx, rfl⟩)
    ((cellToSeqChain V R p).restrict fun _ hy ↦
      map_hypergraphChainSubmodule_cellToSeqChain_le_of_isUndirected hH R p ⟨_, hy, rfl⟩)
    (LinearMap.ext fun y ↦ Subtype.ext <|
      congrArg (fun g ↦ g y.1) (seqProjChainMap_comp_cellToSeqChain V R p))
    (LinearMap.ext fun x ↦ Subtype.ext <|
      cellToSeqChain_seqProjChainMap_eq_of_isUndirected hH R p x.2)

/-- Underlying ambient chain of `undirectedHyperdigraphChainEquiv hH R p x`. -/
@[simp]
theorem undirectedHyperdigraphChainEquiv_apply {H : Hyperdigraph V} (hH : H.IsUndirected)
    (R : Type*) [Ring R] (p : ℕ) (x : hyperdigraphChainSubmodule H R p) :
    (undirectedHyperdigraphChainEquiv hH R p x :
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p) =
      seqProjChainMap V R p x.1 := by rfl

/-- Underlying sequence chain of `(undirectedHyperdigraphChainEquiv hH R p).symm y`. -/
@[simp]
theorem undirectedHyperdigraphChainEquiv_symm_apply {H : Hyperdigraph V} (hH : H.IsUndirected)
    (R : Type*) [Ring R] (p : ℕ) (y : hypergraphChainSubmodule (reducedHypergraph H) R p) :
    ((undirectedHyperdigraphChainEquiv hH R p).symm y : SeqChain V R p) =
      cellToSeqChain V R p y.1 := by rfl

/-- Degree-`p` infimum chain equivalence between undirected `H` and `reducedHypergraph H`. -/
def undirectedHyperdigraphInfEquiv [LinearOrder V] {H : Hyperdigraph V} (hH : H.IsUndirected)
    (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphInfSubmodule H R p ≃ₗ[R] hypergraphInfSubmodule (reducedHypergraph H) R p :=
  LinearEquiv.ofLinearMap (hyperdigraphProjInfMap H R p)
    (AlgebraicTopology.infMap (cellToSeqChain V R) (seqBoundary_comp_cellToSeqChain V R)
      (map_hypergraphChainSubmodule_cellToSeqChain_le_of_isUndirected hH R) p)
    (LinearMap.ext fun y ↦ Subtype.ext <|
      congrArg (fun g ↦ g y.1) (seqProjChainMap_comp_cellToSeqChain V R p))
    (LinearMap.ext fun x ↦ Subtype.ext <| cellToSeqChain_seqProjChainMap_eq_of_isUndirected hH R p
      (hyperdigraphInfSubmodule_le H R p x.2))

/-- Underlying `LinearMap` of `undirectedHyperdigraphInfEquiv hH R p`. -/
@[simp]
theorem undirectedHyperdigraphInfEquiv_toLinearMap [LinearOrder V] {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) :
    (undirectedHyperdigraphInfEquiv hH R p).toLinearMap = hyperdigraphProjInfMap H R p := by rfl

/-- Evaluation of `undirectedHyperdigraphInfEquiv hH R p`. -/
@[simp]
theorem undirectedHyperdigraphInfEquiv_apply [LinearOrder V] {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) (x : hyperdigraphInfSubmodule H R p) :
    undirectedHyperdigraphInfEquiv hH R p x = hyperdigraphProjInfMap H R p x := by rfl

/-- Underlying sequence chain of `(undirectedHyperdigraphInfEquiv hH R p).symm y`. -/
@[simp]
theorem coe_undirectedHyperdigraphInfEquiv_symm [LinearOrder V] {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ)
    (y : hypergraphInfSubmodule (reducedHypergraph H) R p) :
    ((undirectedHyperdigraphInfEquiv hH R p).symm y : SeqChain V R p) =
      cellToSeqChain V R p y.1 := by rfl

/-- Embedded homology equivalence between undirected `H` and `reducedHypergraph H`. -/
def undirectedHyperdigraphHomologyEquiv [LinearOrder V] {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) :
    HyperdigraphEmbeddedHomology H R p ≃ₗ[R]
      HypergraphEmbeddedHomology (reducedHypergraph H) R p :=
  LinearEquiv.ofLinearMap (hyperdigraphProjHomologyMap H R p)
    (AlgebraicTopology.infHomologyMap
      (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
      (seqBoundary_comp_seqBoundary V R) (cellToSeqChain V R)
      (seqBoundary_comp_cellToSeqChain V R)
      (map_hypergraphChainSubmodule_cellToSeqChain_le_of_isUndirected hH R) p)
    (by apply Submodule.linearMap_qext; ext y; simp only [LinearMap.comp_apply,
          LinearMap.id_apply, Submodule.mkQ_apply, hyperdigraphProjHomologyMap_def]
        rw [AlgebraicTopology.infHomologyMap_mk, AlgebraicTopology.infHomologyMap_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext <|
          congrArg (fun g ↦ g y.1.1) (seqProjChainMap_comp_cellToSeqChain V R p)))
    (by apply Submodule.linearMap_qext; ext x; simp only [LinearMap.comp_apply,
          LinearMap.id_apply, Submodule.mkQ_apply, hyperdigraphProjHomologyMap_def]
        rw [AlgebraicTopology.infHomologyMap_mk, AlgebraicTopology.infHomologyMap_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext <|
          cellToSeqChain_seqProjChainMap_eq_of_isUndirected hH R p
            (hyperdigraphInfSubmodule_le H R p x.1.2)))

/-- Underlying `LinearMap` of `undirectedHyperdigraphHomologyEquiv hH R p`. -/
@[simp]
theorem undirectedHyperdigraphHomologyEquiv_toLinearMap [LinearOrder V] {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) :
    (undirectedHyperdigraphHomologyEquiv hH R p).toLinearMap =
      hyperdigraphProjHomologyMap H R p := by rfl

/-- Evaluation of `undirectedHyperdigraphHomologyEquiv hH R p`. -/
@[simp]
theorem undirectedHyperdigraphHomologyEquiv_apply [LinearOrder V] {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ)
    (x : HyperdigraphEmbeddedHomology H R p) :
    undirectedHyperdigraphHomologyEquiv hH R p x = hyperdigraphProjHomologyMap H R p x := by rfl

/-- For undirected `H`, `hyperdigraphProjHomologyMap H R p` is bijective. -/
theorem hyperdigraphProjHomologyMap_bijective_of_isUndirected [LinearOrder V] {H : Hyperdigraph V}
    (hH : H.IsUndirected) (R : Type*) [Ring R] (p : ℕ) :
    Function.Bijective (hyperdigraphProjHomologyMap H R p) :=
  (undirectedHyperdigraphHomologyEquiv hH R p).bijective

/-- Betti numbers of an undirected hyperdigraph `H` match those of `reducedHypergraph H`. -/
theorem hyperdigraphBetti_eq_reducedHypergraph_of_isUndirected [LinearOrder V]
    {H : Hyperdigraph V} (hH : H.IsUndirected) (K : Type*) [DivisionRing K] (p : ℕ) :
    hyperdigraphBetti H K p = hypergraphBetti (reducedHypergraph H) K p := by
  rw [hyperdigraphBetti_def, hypergraphBetti_def]
  exact (undirectedHyperdigraphHomologyEquiv hH K p).finrank_eq

end UndirectedReduction

end Papers.arxiv_2304_00345
