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

public import Papers.arxiv_2304_00345.Hyperdigraph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

/-!
# Hyperdigraph Morphisms, Functoriality, and Non-Vacuity Witnesses

This module formalizes order-preserving and sequence-preserving morphisms of hyperdigraphs,
functoriality of embedded hyperdigraph homology, inclusion morphisms for sub-hyperdigraphs, and
concrete non-vacuity and order-preservation witnesses under standard Lean axioms.

## Main declarations

- `topSimplicialMap`, `HyperdigraphHom`, `HyperdigraphHom.id`, `HyperdigraphHom.comp`,
  `HyperdigraphHom.inclusion`, `seqChainMap`, `hyperdigraphHomologyMap`,
  `hyperdigraphHomologyMap_id`, `hyperdigraphHomologyMap_comp`: order-preserving hyperdigraph
  morphisms and functoriality of embedded homology.
- `SeqHyperdigraphHom`, `HyperdigraphHom.toSeqHyperdigraphHom`, `seqHyperdigraphChainMap`,
  `seqHyperdigraphHomologyMap`, `seqHyperdigraphHomologyMap_id`,
  `seqHyperdigraphHomologyMap_comp`: sequence-preserving hyperdigraph morphisms and functoriality.
- `directedTwoCycle_homology_witness`, `nonStrictMono_fixedPerm_not_comm_seqBoundary`: non-vacuity
  and order-preservation witnesses on `Fin 2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00345

open Finsupp

/-! ### 1. Order-preserving hyperdigraph morphisms -/

section Morphisms

/-- Canonical simplicial map induced by any vertex map `f : V₁ → V₂` between complete abstract
simplicial complexes. -/
def topSimplicialMap {V₁ V₂ : Type*} [DecidableEq V₂] (f : V₁ → V₂) :
    PreAbstractSimplicialComplex.SimplicialMap
      (⊤ : AbstractSimplicialComplex V₁).toPreAbstractSimplicialComplex
      (⊤ : AbstractSimplicialComplex V₂).toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE f (by
    intro τ hτ
    change τ ∈ (⊤ : AbstractSimplicialComplex V₁).toPreAbstractSimplicialComplex.map f at hτ
    rw [PreAbstractSimplicialComplex.mem_map_iff] at hτ
    rcases hτ with ⟨σ, hσ, rfl⟩
    change σ.image f ∈ (⊤ : AbstractSimplicialComplex V₂).toPreAbstractSimplicialComplex
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_top_iff] at hσ ⊢
    exact hσ.image f)

/-- Evaluation of `topSimplicialMap`. -/
@[simp]
theorem topSimplicialMap_apply {V₁ V₂ : Type*} [DecidableEq V₂] (f : V₁ → V₂) (v : V₁) :
    topSimplicialMap f v = f v :=
  congrFun (PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE f _) v

/-- An order-preserving hyperdigraph morphism `f : H₁ → H₂` is a strictly monotone vertex map
sending each directed hyperedge `(σ, c)` of `H₁` to `(σ, c.map f)`. -/
@[ext]
structure HyperdigraphHom {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (H₁ : Hyperdigraph V₁) (H₂ : Hyperdigraph V₂) where
  /-- Underlying vertex map. -/
  toFun : V₁ → V₂
  /-- Strict monotonicity of the vertex map, preserving vertex order within every cell. -/
  strictMono : StrictMono toFun
  /-- Preservation of directed hyperedges under `(σ, c) ↦ (σ, c.map f)`. -/
  map_edge' :
    ∀ ⦃n : ℕ⦄ ⦃σ : Equiv.Perm (Fin (n + 1))⦄
      ⦃c : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V₁) n⦄,
      ⟨n, (σ, c)⟩ ∈ H₁.edgeSet →
        ⟨n, (σ, c.map (topSimplicialMap toFun)
          (fun _ _ _ _ h ↦ strictMono.injective (by simpa using h)))⟩ ∈ H₂.edgeSet

namespace HyperdigraphHom

instance {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (H₁ : Hyperdigraph V₁) (H₂ : Hyperdigraph V₂) :
    FunLike (HyperdigraphHom H₁ H₂) V₁ V₂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; simp_all

/-- Evaluation of `HyperdigraphHom.mk` on a vertex. -/
@[simp]
theorem coe_mk {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : V₁ → V₂) (hmono) (he) :
    ⇑(HyperdigraphHom.mk f hmono he : HyperdigraphHom H₁ H₂) = f :=
  rfl

/-- Action of `f : HyperdigraphHom H₁ H₂` on directed `n`-hyperedges. -/
def mapEdge {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂) {n : ℕ}
    (e : DirectedHyperedge V₁ n) : DirectedHyperedge V₂ n :=
  (e.1, e.2.map (topSimplicialMap f.toFun)
    (fun _ _ _ _ h ↦ f.strictMono.injective (by simpa using h)))

/-- Image of a directed hyperedge in `H₁` under `f.mapEdge` lies in `H₂`. -/
theorem mapEdge_mem {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂) {n : ℕ}
    {e : DirectedHyperedge V₁ n} (he : e ∈ H₁.edgesInDegree n) :
    f.mapEdge e ∈ H₂.edgesInDegree n :=
  f.map_edge' he

/-- Under `permCellEquivEmbedding`, `f.mapEdge` acts by postcomposition with `f`. -/
@[simp]
theorem permCellEquivEmbedding_mapEdge {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂) {n : ℕ}
    (e : DirectedHyperedge V₁ n) :
    permCellEquivEmbedding V₂ n (f.mapEdge e) =
      (permCellEquivEmbedding V₁ n e).trans ⟨f.toFun, f.strictMono.injective⟩ := by
  ext i
  simp only [mapEdge, permCellEquivEmbedding_apply, Function.Embedding.trans_apply,
    Function.Embedding.coeFn_mk]
  have hmap := AbstractSimplicialComplex.RealizationCell.vertexEmbedding_map e.2
    (topSimplicialMap f.toFun) (fun a _ b _ hab ↦ by simpa using f.strictMono hab)
  simpa using congrFun hmap (e.1 i)

/-- `f.mapEdge` commutes with `seqFace`. -/
theorem mapEdge_seqFace {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂)
    (p : ℕ) (i : Fin (p + 2)) (e : DirectedHyperedge V₁ (p + 1)) :
    f.mapEdge (seqFace p i e) = seqFace p i (f.mapEdge e) := by
  apply (permCellEquivEmbedding V₂ p).injective
  ext k
  simp

/-- Identity hyperdigraph morphism. -/
def id {V : Type*} [LinearOrder V] (H : Hyperdigraph V) : HyperdigraphHom H H where
  toFun := _root_.id
  strictMono := strictMono_id
  map_edge' _ _ c hc := by
    have hmap : c.map (topSimplicialMap _root_.id)
        (fun _ _ _ _ h ↦ strictMono_id.injective (by simpa using h)) = c := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      have h1 := congrArg Subtype.val
        (AbstractSimplicialComplex.RealizationCell.map_face c (topSimplicialMap _root_.id)
          (fun _ _ _ _ h ↦ strictMono_id.injective (by simpa using h)))
      rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1
      have hfn : ⇑(topSimplicialMap (_root_.id : V → V)) = _root_.id :=
        funext (topSimplicialMap_apply _root_.id)
      rw [h1, hfn, Finset.image_id]
    simpa [hmap] using hc

/-- Underlying function of `HyperdigraphHom.id H` is `_root_.id`. -/
@[simp]
theorem coe_id {V : Type*} [LinearOrder V] (H : Hyperdigraph V) :
    ⇑(HyperdigraphHom.id H) = _root_.id :=
  rfl

/-- Inclusion hyperdigraph morphism induced by `H₁ ≤ H₂`. -/
def inclusion {V : Type*} [LinearOrder V] {H₁ H₂ : Hyperdigraph V} (h : H₁ ≤ H₂) :
    HyperdigraphHom H₁ H₂ where
  toFun := _root_.id
  strictMono := strictMono_id
  map_edge' _ _ c hc := by
    have hmap : c.map (topSimplicialMap _root_.id)
        (fun _ _ _ _ h' ↦ strictMono_id.injective (by simpa using h')) = c := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      have h1 := congrArg Subtype.val
        (AbstractSimplicialComplex.RealizationCell.map_face c (topSimplicialMap _root_.id)
          (fun _ _ _ _ h' ↦ strictMono_id.injective (by simpa using h')))
      rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1
      have hfn : ⇑(topSimplicialMap (_root_.id : V → V)) = _root_.id :=
        funext (topSimplicialMap_apply _root_.id)
      rw [h1, hfn, Finset.image_id]
    simpa [hmap] using h hc

/-- Underlying function of `HyperdigraphHom.inclusion h` is `_root_.id`. -/
@[simp]
theorem coe_inclusion {V : Type*} [LinearOrder V] {H₁ H₂ : Hyperdigraph V} (h : H₁ ≤ H₂) :
    ⇑(HyperdigraphHom.inclusion h) = _root_.id :=
  rfl

/-- Composition of hyperdigraph morphisms. -/
def comp {V₁ V₂ V₃ : Type*} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V₃]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} {H₃ : Hyperdigraph V₃}
    (g : HyperdigraphHom H₂ H₃) (f : HyperdigraphHom H₁ H₂) : HyperdigraphHom H₁ H₃ where
  toFun := g.toFun ∘ f.toFun
  strictMono := g.strictMono.comp f.strictMono
  map_edge' _ _ c hc := by
    have hmap :
        c.map (topSimplicialMap (g.toFun ∘ f.toFun))
          (fun _ _ _ _ h ↦ (g.strictMono.comp f.strictMono).injective (by simpa using h)) =
        (c.map (topSimplicialMap f.toFun)
          (fun _ _ _ _ h ↦ f.strictMono.injective (by simpa using h))).map
          (topSimplicialMap g.toFun)
          (fun _ _ _ _ h ↦ g.strictMono.injective (by simpa using h)) := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      have hL := congrArg Subtype.val
        (AbstractSimplicialComplex.RealizationCell.map_face c
          (topSimplicialMap (g.toFun ∘ f.toFun))
          (fun _ _ _ _ h ↦ (g.strictMono.comp f.strictMono).injective (by simpa using h)))
      have hR1 := congrArg Subtype.val
        (AbstractSimplicialComplex.RealizationCell.map_face
          (c.map (topSimplicialMap f.toFun)
            (fun _ _ _ _ h ↦ f.strictMono.injective (by simpa using h)))
          (topSimplicialMap g.toFun)
          (fun _ _ _ _ h ↦ g.strictMono.injective (by simpa using h)))
      have hR2 := congrArg Subtype.val
        (AbstractSimplicialComplex.RealizationCell.map_face c (topSimplicialMap f.toFun)
          (fun _ _ _ _ h ↦ f.strictMono.injective (by simpa using h)))
      rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
        at hL hR1 hR2
      have hfg : ⇑(topSimplicialMap (g.toFun ∘ f.toFun)) = g.toFun ∘ f.toFun :=
        funext (topSimplicialMap_apply _)
      have hg : ⇑(topSimplicialMap g.toFun) = g.toFun := funext (topSimplicialMap_apply _)
      have hf : ⇑(topSimplicialMap f.toFun) = f.toFun := funext (topSimplicialMap_apply _)
      rw [hL, hR1, hR2, hfg, hg, hf, Finset.image_image]
    rw [hmap]
    exact g.map_edge' (f.map_edge' hc)

/-- Underlying function of `g.comp f` is `g ∘ f`. -/
@[simp]
theorem coe_comp {V₁ V₂ V₃ : Type*} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V₃]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} {H₃ : Hyperdigraph V₃}
    (g : HyperdigraphHom H₂ H₃) (f : HyperdigraphHom H₁ H₂) :
    ⇑(g.comp f) = g ∘ f :=
  rfl

/-- `mapEdge` of the identity morphism is the identity. -/
@[simp]
theorem mapEdge_id {V : Type*} [LinearOrder V] (H : Hyperdigraph V) {n : ℕ} :
    (HyperdigraphHom.id H).mapEdge (n := n) = _root_.id := by
  funext e; apply (permCellEquivEmbedding V n).injective; ext k; simp [id]

/-- `mapEdge` of an inclusion morphism is the identity. -/
@[simp]
theorem mapEdge_inclusion {V : Type*} [LinearOrder V] {H₁ H₂ : Hyperdigraph V} (h : H₁ ≤ H₂)
    {n : ℕ} :
    (HyperdigraphHom.inclusion h).mapEdge (n := n) = _root_.id := by
  funext e; apply (permCellEquivEmbedding V n).injective; ext k; simp [inclusion]

/-- `mapEdge` preserves composition of hyperdigraph morphisms. -/
@[simp]
theorem mapEdge_comp {V₁ V₂ V₃ : Type*} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V₃]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} {H₃ : Hyperdigraph V₃}
    (g : HyperdigraphHom H₂ H₃) (f : HyperdigraphHom H₁ H₂) {n : ℕ} :
    (g.comp f).mapEdge (n := n) = g.mapEdge ∘ f.mapEdge := by
  funext e; apply (permCellEquivEmbedding V₃ n).injective; ext k; simp [comp]

end HyperdigraphHom

section Functoriality

universe u

/-- Linear map on ambient sequence chains induced by `f : HyperdigraphHom H₁ H₂`. -/
def seqChainMap {V₁ : Type*} {V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) : SeqChain V₁ R p →ₗ[R] SeqChain V₂ R p :=
  Finsupp.lmapDomain R R f.mapEdge

/-- `seqChainMap` commutes with `seqBoundary`. -/
theorem seqBoundary_comp_seqChainMap {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    (seqBoundary V₂ R p).comp (seqChainMap f R (p + 1)) =
      (seqChainMap f R p).comp (seqBoundary V₁ R p) := by
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, seqChainMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, seqBoundary_single, map_sum, map_smul,
    f.mapEdge_seqFace]

/-- `seqChainMap f R p` maps `hyperdigraphChainSubmodule H₁ R p` into
`hyperdigraphChainSubmodule H₂ R p`. -/
theorem map_hyperdigraphChainSubmodule_le {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    (hyperdigraphChainSubmodule H₁ R p).map (seqChainMap f R p) ≤
      hyperdigraphChainSubmodule H₂ R p := by
  rw [hyperdigraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, mem_hyperdigraphChainSubmodule_iff]
  intro e' he'
  have hs : (seqChainMap f R p) (Finsupp.single e (1 : R)) = Finsupp.single (f.mapEdge e) 1 := by
    simp [seqChainMap]
  rw [hs] at he'
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset he')).symm ▸ f.mapEdge_mem he

/-- Induced `R`-linear map $H_p(f) : H_p(\vec{\mathcal{H}}_1; R) \to H_p(\vec{\mathcal{H}}_2; R)$
on embedded hyperdigraph homology. -/
def hyperdigraphHomologyMap {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    HyperdigraphEmbeddedHomology H₁ R p →ₗ[R] HyperdigraphEmbeddedHomology H₂ R p :=
  AlgebraicTopology.infHomologyMap (seqBoundary_comp_seqBoundary V₁ R)
    (seqBoundary_comp_seqBoundary V₂ R) (seqChainMap f R) (seqBoundary_comp_seqChainMap f R)
    (map_hyperdigraphChainSubmodule_le f R) p

/-- Functoriality on identity morphisms for `hyperdigraphHomologyMap`. -/
@[simp]
theorem hyperdigraphHomologyMap_id {V : Type u} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphHomologyMap (HyperdigraphHom.id H) R p = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply]
  rw [hyperdigraphHomologyMap, AlgebraicTopology.infHomologyMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext ?_)
  change seqChainMap (HyperdigraphHom.id H) R p x.1.1 = x.1.1
  simp [seqChainMap]

/-- Functoriality on composite morphisms for `hyperdigraphHomologyMap`. -/
@[simp]
theorem hyperdigraphHomologyMap_comp {V₁ V₂ V₃ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    [LinearOrder V₃] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} {H₃ : Hyperdigraph V₃}
    (g : HyperdigraphHom H₂ H₃) (f : HyperdigraphHom H₁ H₂) (R : Type*) [Ring R] (p : ℕ) :
    (hyperdigraphHomologyMap g R p).comp (hyperdigraphHomologyMap f R p) =
      hyperdigraphHomologyMap (g.comp f) R p := by
  apply Submodule.linearMap_qext
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [hyperdigraphHomologyMap, hyperdigraphHomologyMap, hyperdigraphHomologyMap,
    AlgebraicTopology.infHomologyMap_mk, AlgebraicTopology.infHomologyMap_mk,
    AlgebraicTopology.infHomologyMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext ?_)
  change seqChainMap g R p (seqChainMap f R p x.1.1) = seqChainMap (g.comp f) R p x.1.1
  rw [← LinearMap.comp_apply, seqChainMap, seqChainMap, seqChainMap, ← Finsupp.lmapDomain_comp,
    ← HyperdigraphHom.mapEdge_comp]

end Functoriality

/-! ### 2. Sequence-preserving hyperdigraph morphisms -/

/-- A sequence-preserving hyperdigraph morphism `f : H₁ → H₂` is an injective vertex map sending
every sequence `g` of `H₁` to `f ∘ g` in `H₂`, without requiring order preservation on `V`. -/
@[ext]
structure SeqHyperdigraphHom {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (H₁ : Hyperdigraph V₁) (H₂ : Hyperdigraph V₂) where
  /-- Underlying vertex map. -/
  toFun : V₁ → V₂
  /-- Injectivity ensuring sequences of distinct vertices map to sequences of distinct vertices. -/
  injective : Function.Injective toFun
  /-- Preservation of directed hyperedges under sequence composition `g ↦ f ∘ g`. -/
  map_edge' :
    ∀ ⦃n : ℕ⦄ ⦃e : DirectedHyperedge V₁ n⦄,
      ⟨n, e⟩ ∈ H₁.edgeSet →
        ⟨n, (permCellEquivEmbedding V₂ n).symm
          ((permCellEquivEmbedding V₁ n e).trans ⟨toFun, injective⟩)⟩ ∈ H₂.edgeSet

namespace SeqHyperdigraphHom

instance {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (H₁ : Hyperdigraph V₁) (H₂ : Hyperdigraph V₂) :
    FunLike (SeqHyperdigraphHom H₁ H₂) V₁ V₂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; simp_all

/-- Action of `f : SeqHyperdigraphHom H₁ H₂` on directed `n`-hyperedges. -/
def mapEdge {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : SeqHyperdigraphHom H₁ H₂) {n : ℕ}
    (e : DirectedHyperedge V₁ n) : DirectedHyperedge V₂ n :=
  (permCellEquivEmbedding V₂ n).symm
    ((permCellEquivEmbedding V₁ n e).trans ⟨f.toFun, f.injective⟩)

/-- Under `permCellEquivEmbedding`, `f.mapEdge` acts by `g ↦ f ∘ g`. -/
@[simp]
theorem permCellEquivEmbedding_mapEdge {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : SeqHyperdigraphHom H₁ H₂) {n : ℕ}
    (e : DirectedHyperedge V₁ n) :
    permCellEquivEmbedding V₂ n (f.mapEdge e) =
      (permCellEquivEmbedding V₁ n e).trans ⟨f.toFun, f.injective⟩ :=
  (permCellEquivEmbedding V₂ n).apply_symm_apply _

/-- `f.mapEdge` commutes with `seqFace`. -/
theorem mapEdge_seqFace {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : SeqHyperdigraphHom H₁ H₂)
    (p : ℕ) (i : Fin (p + 2)) (e : DirectedHyperedge V₁ (p + 1)) :
    f.mapEdge (seqFace p i e) = seqFace p i (f.mapEdge e) := by
  apply (permCellEquivEmbedding V₂ p).injective; ext k; simp

/-- Identity sequence hyperdigraph morphism. -/
def id {V : Type*} [LinearOrder V] (H : Hyperdigraph V) : SeqHyperdigraphHom H H where
  toFun := _root_.id
  injective := Function.injective_id
  map_edge' n e he := by
    have heq : (permCellEquivEmbedding V n).symm
        ((permCellEquivEmbedding V n e).trans ⟨_root_.id, Function.injective_id⟩) = e := by
      apply (permCellEquivEmbedding V n).injective; ext k; simp
    simpa [heq] using he

/-- Composition of sequence hyperdigraph morphisms. -/
def comp {V₁ V₂ V₃ : Type*} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V₃]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} {H₃ : Hyperdigraph V₃}
    (g : SeqHyperdigraphHom H₂ H₃) (f : SeqHyperdigraphHom H₁ H₂) :
    SeqHyperdigraphHom H₁ H₃ where
  toFun := g.toFun ∘ f.toFun
  injective := g.injective.comp f.injective
  map_edge' n e he := by
    have heq :
        (permCellEquivEmbedding V₃ n).symm
          ((permCellEquivEmbedding V₁ n e).trans
            ⟨g.toFun ∘ f.toFun, g.injective.comp f.injective⟩) =
        g.mapEdge (f.mapEdge e) := by
      apply (permCellEquivEmbedding V₃ n).injective; ext k; simp
    rw [heq]
    exact g.map_edge' (f.map_edge' he)

/-- `mapEdge` of the identity sequence morphism is the identity. -/
@[simp]
theorem mapEdge_id {V : Type*} [LinearOrder V] (H : Hyperdigraph V) {n : ℕ} :
    (SeqHyperdigraphHom.id H).mapEdge (n := n) = _root_.id := by
  funext e; apply (permCellEquivEmbedding V n).injective; ext k; simp [id]

/-- `mapEdge` preserves composition of sequence morphisms. -/
@[simp]
theorem mapEdge_comp {V₁ V₂ V₃ : Type*} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V₃]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} {H₃ : Hyperdigraph V₃}
    (g : SeqHyperdigraphHom H₂ H₃) (f : SeqHyperdigraphHom H₁ H₂) {n : ℕ} :
    (g.comp f).mapEdge (n := n) = g.mapEdge ∘ f.mapEdge := by
  funext e; apply (permCellEquivEmbedding V₃ n).injective; ext k; simp [comp]

end SeqHyperdigraphHom

/-- Every order-preserving hyperdigraph morphism is in particular a sequence-preserving
hyperdigraph morphism. -/
def HyperdigraphHom.toSeqHyperdigraphHom {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : HyperdigraphHom H₁ H₂) :
    SeqHyperdigraphHom H₁ H₂ where
  toFun := f.toFun
  injective := f.strictMono.injective
  map_edge' n e he := by
    have heq : (permCellEquivEmbedding V₂ n).symm
        ((permCellEquivEmbedding V₁ n e).trans ⟨f.toFun, f.strictMono.injective⟩) =
        f.mapEdge e := by
      apply (permCellEquivEmbedding V₂ n).injective; simp
    rw [heq]
    exact f.map_edge' he

section SeqFunctoriality

universe u

/-- Linear map on sequence chains induced by `f : SeqHyperdigraphHom H₁ H₂`. -/
def seqHyperdigraphChainMap {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : SeqHyperdigraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) : SeqChain V₁ R p →ₗ[R] SeqChain V₂ R p :=
  Finsupp.lmapDomain R R f.mapEdge

/-- `seqHyperdigraphChainMap` commutes with `seqBoundary`. -/
theorem seqBoundary_comp_seqHyperdigraphChainMap {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : SeqHyperdigraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    (seqBoundary V₂ R p).comp (seqHyperdigraphChainMap f R (p + 1)) =
      (seqHyperdigraphChainMap f R p).comp (seqBoundary V₁ R p) := by
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    seqHyperdigraphChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    seqBoundary_single, map_sum, map_smul, f.mapEdge_seqFace]

/-- `seqHyperdigraphChainMap f R p` maps `hyperdigraphChainSubmodule H₁ R p` into
`hyperdigraphChainSubmodule H₂ R p`. -/
theorem map_hyperdigraphChainSubmodule_seq_le {V₁ V₂ : Type*} [LinearOrder V₁]
    [LinearOrder V₂] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂}
    (f : SeqHyperdigraphHom H₁ H₂) (R : Type*) [Ring R] (p : ℕ) :
    (hyperdigraphChainSubmodule H₁ R p).map (seqHyperdigraphChainMap f R p) ≤
      hyperdigraphChainSubmodule H₂ R p := by
  rw [hyperdigraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, mem_hyperdigraphChainSubmodule_iff]
  intro e' he'
  have hs : (seqHyperdigraphChainMap f R p) (Finsupp.single e (1 : R)) =
      Finsupp.single (f.mapEdge e) 1 := by
    simp [seqHyperdigraphChainMap]
  rw [hs] at he'
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset he')).symm ▸ f.map_edge' he

/-- Induced `R`-linear map on embedded hyperdigraph homology for a sequence-preserving morphism
`f : SeqHyperdigraphHom H₁ H₂`. -/
def seqHyperdigraphHomologyMap {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} (f : SeqHyperdigraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    HyperdigraphEmbeddedHomology H₁ R p →ₗ[R] HyperdigraphEmbeddedHomology H₂ R p :=
  AlgebraicTopology.infHomologyMap (seqBoundary_comp_seqBoundary V₁ R)
    (seqBoundary_comp_seqBoundary V₂ R) (seqHyperdigraphChainMap f R)
    (seqBoundary_comp_seqHyperdigraphChainMap f R)
    (map_hyperdigraphChainSubmodule_seq_le f R) p

/-- Identity functoriality for `seqHyperdigraphHomologyMap`. -/
@[simp]
theorem seqHyperdigraphHomologyMap_id {V : Type u} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) :
    seqHyperdigraphHomologyMap (SeqHyperdigraphHom.id H) R p = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply]
  rw [seqHyperdigraphHomologyMap, AlgebraicTopology.infHomologyMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext ?_)
  change seqHyperdigraphChainMap (SeqHyperdigraphHom.id H) R p x.1.1 = x.1.1
  simp [seqHyperdigraphChainMap]

/-- Composition functoriality for `seqHyperdigraphHomologyMap`. -/
@[simp]
theorem seqHyperdigraphHomologyMap_comp {V₁ V₂ V₃ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    [LinearOrder V₃] {H₁ : Hyperdigraph V₁} {H₂ : Hyperdigraph V₂} {H₃ : Hyperdigraph V₃}
    (g : SeqHyperdigraphHom H₂ H₃) (f : SeqHyperdigraphHom H₁ H₂) (R : Type*) [Ring R] (p : ℕ) :
    (seqHyperdigraphHomologyMap g R p).comp (seqHyperdigraphHomologyMap f R p) =
      seqHyperdigraphHomologyMap (g.comp f) R p := by
  apply Submodule.linearMap_qext
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [seqHyperdigraphHomologyMap, seqHyperdigraphHomologyMap, seqHyperdigraphHomologyMap,
    AlgebraicTopology.infHomologyMap_mk, AlgebraicTopology.infHomologyMap_mk,
    AlgebraicTopology.infHomologyMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext <| Subtype.ext ?_)
  change seqHyperdigraphChainMap g R p (seqHyperdigraphChainMap f R p x.1.1) =
    seqHyperdigraphChainMap (g.comp f) R p x.1.1
  rw [← LinearMap.comp_apply, seqHyperdigraphChainMap, seqHyperdigraphChainMap,
    seqHyperdigraphChainMap, ← Finsupp.lmapDomain_comp, ← SeqHyperdigraphHom.mapEdge_comp]

end SeqFunctoriality

/-! ### 3. Non-vacuity and order-preservation witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: the hyperdigraph with `1`-edges `{(0, 1), (1, 0)}` and no
`0`-edges satisfies `Ω₁ < F₁` and has nontrivial first embedded homology over any nontrivial ring
`R`. -/
theorem directedTwoCycle_homology_witness (R : Type*) [Ring R] [Nontrivial R] :
    ∃ H : Hyperdigraph (Fin 2),
      hyperdigraphInfSubmodule H R 1 < hyperdigraphChainSubmodule H R 1 ∧
        Nontrivial (HyperdigraphEmbeddedHomology H R 1) := by
  let c01 : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex (Fin 2)) 1 :=
    ⟨⟨{0, 1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩, by decide⟩
  let e01 : DirectedHyperedge (Fin 2) 1 := (1, c01)
  let e10 : DirectedHyperedge (Fin 2) 1 := (Equiv.swap 0 1, c01)
  let v0 : DirectedHyperedge (Fin 2) 0 :=
    (1, ⟨⟨{0}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩, by decide⟩)
  let v1 : DirectedHyperedge (Fin 2) 0 :=
    (1, ⟨⟨{1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩, by decide⟩)
  let H : Hyperdigraph (Fin 2) := ⟨{⟨1, e01⟩, ⟨1, e10⟩}⟩
  have hve0 : c01.vertexEmbedding 0 = 0 := by
    have := c01.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1); omega
  have hve1 : c01.vertexEmbedding 1 = 1 := by
    have := c01.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1); omega
  have hv0_ve : v0.2.vertexEmbedding 0 = 0 := Finset.mem_singleton.mp (v0.2.vertexEmbedding_mem 0)
  have hv1_ve : v1.2.vertexEmbedding 0 = 1 := Finset.mem_singleton.mp (v1.2.vertexEmbedding_mem 0)
  have hs1 : (1 : Fin 2).succAbove 0 = 0 := by decide
  have hf00 : seqFace 0 0 e01 = v1 := directedHyperedge_zero_ext (by
    simp only [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
      Fin.coe_succAboveEmb, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      permCellEquivEmbedding_apply, e01, Equiv.Perm.one_apply, hve1, v1, hv1_ve])
  have hf01 : seqFace 0 1 e01 = v0 := directedHyperedge_zero_ext (by
    simp only [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
      Fin.coe_succAboveEmb, hs1, permCellEquivEmbedding_apply, e01,
      Equiv.Perm.one_apply, hve0, v0, hv0_ve])
  have hf10 : seqFace 0 0 e10 = v0 := directedHyperedge_zero_ext (by
    simp only [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
      Fin.coe_succAboveEmb, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      permCellEquivEmbedding_apply, e10, Equiv.swap_apply_right, hve0, v0, Equiv.Perm.one_apply,
      hv0_ve])
  have hf11 : seqFace 0 1 e10 = v1 := directedHyperedge_zero_ext (by
    have hsw : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
    simp only [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
      Fin.coe_succAboveEmb, hs1, permCellEquivEmbedding_apply, e10,
      hsw, hve1, v1, Equiv.Perm.one_apply, hv1_ve])
  have he01_ne : e01 ≠ e10 := fun h ↦ absurd (congrArg Prod.fst h) (by decide)
  have hv_ne : v1 ≠ v0 := fun h ↦ absurd (congrArg (fun d ↦ d.2.1.1) h) (by decide)
  have he01_F : Finsupp.single e01 (1 : R) ∈ hyperdigraphChainSubmodule H R 1 := by
    rw [mem_hyperdigraphChainSubmodule_iff]
    intro e he; simp [(Finset.mem_singleton.mp (Finsupp.support_single_subset he)), H]
  have he10_F : Finsupp.single e10 (1 : R) ∈ hyperdigraphChainSubmodule H R 1 := by
    rw [mem_hyperdigraphChainSubmodule_iff]
    intro e he; simp [(Finset.mem_singleton.mp (Finsupp.support_single_subset he)), H]
  have hF0_bot : hyperdigraphChainSubmodule H R 0 = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [mem_hyperdigraphChainSubmodule_iff] at hx
    ext d; by_contra hxd; have hm := hx d (Finsupp.mem_support_iff.mpr hxd); simp [H] at hm
  have hnot_inf : Finsupp.single e01 (1 : R) ∉ hyperdigraphInfSubmodule H R 1 := by
    intro hm
    have hbd := ((mem_hyperdigraphInfSubmodule_succ H R).mp hm).2
    rw [hF0_bot, Submodule.mem_bot] at hbd
    have hcoeff := congrArg (fun f : SeqChain (Fin 2) R 0 ↦ f v1) hbd
    simp [seqBoundary_single, Fin.sum_univ_two, hf00, hf01, hv_ne] at hcoeff
  have hcycle_bd :
      seqBoundary (Fin 2) R 0 (Finsupp.single e01 (1 : R) + Finsupp.single e10 (1 : R)) = 0 := by
    simp [seqBoundary_single, Fin.sum_univ_two, hf00, hf01, hf10, hf11]
  have hcycle_inf : Finsupp.single e01 (1 : R) + Finsupp.single e10 (1 : R) ∈
      hyperdigraphInfSubmodule H R 1 := by
    rw [mem_hyperdigraphInfSubmodule_succ, hcycle_bd]
    exact ⟨Submodule.add_mem _ he01_F he10_F, Submodule.zero_mem _⟩
  have hcycle_ker : ⟨Finsupp.single e01 (1 : R) + Finsupp.single e10 (1 : R), hcycle_inf⟩ ∈
      LinearMap.ker (AlgebraicTopology.infOutBoundary (hyperdigraphChainSubmodule H R)
        (seqBoundary (Fin 2) R) (seqBoundary_comp_seqBoundary (Fin 2) R) 1) :=
    (AlgebraicTopology.mem_ker_infOutBoundary_succ _ _ _ 0 _).mpr (Subtype.ext hcycle_bd)
  have hF2_bot : hyperdigraphChainSubmodule H R 2 = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [mem_hyperdigraphChainSubmodule_iff] at hx
    ext d; by_contra hxd; have hm := hx d (Finsupp.mem_support_iff.mpr hxd); simp [H] at hm
  have hcls_ne : (Submodule.Quotient.mk (⟨⟨Finsupp.single e01 (1 : R) + Finsupp.single e10 (1 : R),
      hcycle_inf⟩, hcycle_ker⟩ :
      LinearMap.ker (AlgebraicTopology.infOutBoundary (hyperdigraphChainSubmodule H R)
        (seqBoundary (Fin 2) R) (seqBoundary_comp_seqBoundary (Fin 2) R) 1)) :
      HyperdigraphEmbeddedHomology H R 1) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range] at h0
    rcases h0 with ⟨w, hw⟩
    have hw0 : w.1 = 0 := by
      have hwF := AlgebraicTopology.infSubmodule_le (hyperdigraphChainSubmodule H R)
        (seqBoundary (Fin 2) R) 2 w.2
      rw [hF2_bot, Submodule.mem_bot] at hwF; exact hwF
    have hcoeff : (Finsupp.single e01 (1 : R) + Finsupp.single e10 (1 : R)) e01 = 0 := by
      have hw' : (AlgebraicTopology.infBoundary (hyperdigraphChainSubmodule H R)
          (seqBoundary (Fin 2) R) (seqBoundary_comp_seqBoundary (Fin 2) R) 1 w :
          SeqChain (Fin 2) R 1) = Finsupp.single e01 (1 : R) + Finsupp.single e10 (1 : R) :=
        congrArg (fun z ↦ (z.1 : SeqChain (Fin 2) R 1)) hw
      have hzero : (AlgebraicTopology.infBoundary (hyperdigraphChainSubmodule H R)
          (seqBoundary (Fin 2) R) (seqBoundary_comp_seqBoundary (Fin 2) R) 1 w :
          SeqChain (Fin 2) R 1) = 0 := by
        change seqBoundary (Fin 2) R 1 w.1 = 0; rw [hw0, map_zero]
      rw [hzero] at hw'
      exact congrArg (fun f : SeqChain (Fin 2) R 1 ↦ f e01) hw'.symm
    simp [he01_ne.symm] at hcoeff
  exact ⟨H, lt_of_le_of_ne (hyperdigraphInfSubmodule_le H R 1) fun h ↦
    hnot_inf (h ▸ he01_F), ⟨⟨_, 0, hcls_ne⟩⟩⟩

/-- Witness that holding the permutation component fixed under a non-monotone injective map
(`Equiv.swap 0 1` on `Fin 2`) fails to commute with `seqBoundary`. -/
theorem nonStrictMono_fixedPerm_not_comm_seqBoundary :
    ∃ (f : Fin 2 ≃ Fin 2) (e : DirectedHyperedge (Fin 2) 1),
      let mapFixed : DirectedHyperedge (Fin 2) 1 → DirectedHyperedge (Fin 2) 1 :=
        fun d ↦ (d.1, d.2.map (topSimplicialMap f)
          (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
      let mapFixed0 : DirectedHyperedge (Fin 2) 0 → DirectedHyperedge (Fin 2) 0 :=
        fun d ↦ (d.1, d.2.map (topSimplicialMap f)
          (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
      Finsupp.lmapDomain ℤ ℤ mapFixed0 (seqBoundary (Fin 2) ℤ 0 (Finsupp.single e 1)) ≠
        seqBoundary (Fin 2) ℤ 0 (Finsupp.single (mapFixed e) 1) := by
  let f : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let c01 : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex (Fin 2)) 1 :=
    ⟨⟨{0, 1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩, by decide⟩
  let e : DirectedHyperedge (Fin 2) 1 := (1, c01)
  let v0 : DirectedHyperedge (Fin 2) 0 :=
    (1, ⟨⟨{0}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩, by decide⟩)
  let v1 : DirectedHyperedge (Fin 2) 0 :=
    (1, ⟨⟨{1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩, by decide⟩)
  refine ⟨f, e, ?_⟩
  dsimp only
  intro h
  have hve0 : c01.vertexEmbedding 0 = 0 := by
    have := c01.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1); omega
  have hve1 : c01.vertexEmbedding 1 = 1 := by
    have := c01.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1); omega
  have hv0_ve : v0.2.vertexEmbedding 0 = 0 := Finset.mem_singleton.mp (v0.2.vertexEmbedding_mem 0)
  have hv1_ve : v1.2.vertexEmbedding 0 = 1 := Finset.mem_singleton.mp (v1.2.vertexEmbedding_mem 0)
  have hs1 : (1 : Fin 2).succAbove 0 = 0 := by decide
  have hcell : e.2.map (topSimplicialMap f)
      (fun _ _ _ _ h' ↦ f.injective (by simpa using h')) = e.2 := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    have h1 := congrArg Subtype.val
      (AbstractSimplicialComplex.RealizationCell.map_face e.2 (topSimplicialMap ⇑f)
        (fun _ _ _ _ h' ↦ f.injective (by simpa using h')))
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1
    have hfn : ⇑(topSimplicialMap ⇑f) = ⇑f := funext (topSimplicialMap_apply ⇑f)
    rw [h1, hfn]
    dsimp only [e, c01, f]
    decide
  have hfixed_e : (e.1, e.2.map (topSimplicialMap f)
      (fun _ _ _ _ h' ↦ f.injective (by simpa using h'))) = e := Prod.ext rfl hcell
  have hface0 : seqFace 0 0 e = v1 := directedHyperedge_zero_ext (by
    simp only [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
      Fin.coe_succAboveEmb, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      permCellEquivEmbedding_apply, e, Equiv.Perm.one_apply, hve1, v1, hv1_ve])
  have hface1 : seqFace 0 1 e = v0 := directedHyperedge_zero_ext (by
    simp only [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
      Fin.coe_succAboveEmb, hs1, permCellEquivEmbedding_apply, e,
      Equiv.Perm.one_apply, hve0, v0, hv0_ve])
  have hmap_v0 : (v0.1, v0.2.map (topSimplicialMap f)
      (fun _ _ _ _ h' ↦ f.injective (by simpa using h'))) = v1 := by
    refine directedHyperedge_zero_ext ?_
    have hm := congrFun (AbstractSimplicialComplex.RealizationCell.vertexEmbedding_map v0.2
      (topSimplicialMap f) (fun _ ha _ hb hlt ↦ by
        simp only [v0, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        subst ha; subst hb; exact False.elim (lt_irrefl _ hlt))) 0
    simpa [v0, v1, hv0_ve, hv1_ve, f] using hm
  have hmap_v1 : (v1.1, v1.2.map (topSimplicialMap f)
      (fun _ _ _ _ h' ↦ f.injective (by simpa using h'))) = v0 := by
    refine directedHyperedge_zero_ext ?_
    have hm := congrFun (AbstractSimplicialComplex.RealizationCell.vertexEmbedding_map v1.2
      (topSimplicialMap f) (fun _ ha _ hb hlt ↦ by
        simp only [v1, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        subst ha; subst hb; exact False.elim (lt_irrefl _ hlt))) 0
    simpa [v0, v1, hv0_ve, hv1_ve, f] using hm
  have hv_ne : v0 ≠ v1 := fun hne ↦ absurd (congrArg (fun d ↦ d.2.1.1) hne) (by decide)
  have hcoeff := congrArg (fun g : SeqChain (Fin 2) ℤ 0 ↦ g v0) h
  rw [hfixed_e, seqBoundary_single, Fin.sum_univ_two, hface0, hface1] at hcoeff
  have h0val : ((0 : Fin 2) : ℕ) = 0 := rfl
  have h1val : ((1 : Fin 2) : ℕ) = 1 := rfl
  rw [h0val, h1val, pow_zero, pow_one, neg_smul, one_smul, one_smul, map_add, map_neg,
    Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, hmap_v1, hmap_v0] at hcoeff
  simp [hv_ne.symm] at hcoeff

end Witnesses

end Morphisms

end Papers.arxiv_2304_00345
