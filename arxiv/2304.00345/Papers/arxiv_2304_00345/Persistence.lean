module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentLaplacian.PersistentHodge
public import Papers.arxiv_2304_00345.HyperdigraphLaplacian
public import Papers.arxiv_2304_00345.HyperdigraphProjection

/-!
# Persistent Hyperdigraph Homology, Persistent Hyperdigraph Laplacians, and Undirected Reduction

Formalization of Section 4.1 of arXiv:2304.00345 under standard Lean axioms: functorial and
inclusion-based persistence hyperdigraphs and persistence hypergraphs, persistent embedded
homology and persistent Betti numbers, persistent hyperdigraph Laplacians, orthonormal-basis
matrix representations, spectral zero-eigenvalue Betti counts, orthogonal persistent Hodge
decompositions, the persistent harmonic space isomorphism and its commutative harmonic projection
square, and the isometric chain reduction of undirected persistence hyperdigraphs to persistence
hypergraphs.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00345

open AlgebraicTopology CategoryTheory
open scoped Papers.arxiv_2304_00345 Hypergraph InnerProductSpace Matrix

/-! ### 1. Persistence hyperdigraphs, persistence hypergraphs, and persistent homology -/

section FunctorialPersistence
universe u

/-- Bundled ordered hyperdigraph `(V, H)`, forming objects of the hyperdigraph category. -/
structure OrderedHyperdigraphCat where
  /-- Underlying vertex type. -/
  carrier : Type u
  /-- Linear order on the vertex type. -/
  [linearOrder : LinearOrder carrier]
  /-- Hyperdigraph structure on `carrier`. -/
  hyperdigraph : Hyperdigraph carrier

attribute [local instance] OrderedHyperdigraphCat.linearOrder

/-- Category structure on bundled ordered hyperdigraphs with `HyperdigraphHom` morphisms. -/
instance instCategoryOrderedHyperdigraphCat : Category OrderedHyperdigraphCat.{u} where
  Hom X Y := @HyperdigraphHom X.carrier Y.carrier X.linearOrder Y.linearOrder
    X.hyperdigraph Y.hyperdigraph
  id X := @HyperdigraphHom.id X.carrier X.linearOrder X.hyperdigraph
  comp f g := g.comp f
  id_comp _ := DFunLike.coe_injective rfl
  comp_id _ := DFunLike.coe_injective rfl
  assoc _ _ _ := DFunLike.coe_injective rfl

/-- A general functorial persistence hyperdigraph `(ℝ, ≤) ⥤ OrderedHyperdigraphCat`. -/
abbrev FunctorialPersistenceHyperdigraph := ℝ ⥤ OrderedHyperdigraphCat.{u}

/-- Homology transition map `H_p(P(a); R) →ₗ[R] H_p(P(b); R)` for `a ≤ b`. -/
def functorialPersistentHomologyMap (F : FunctorialPersistenceHyperdigraph.{u}) {a b : ℝ}
    (hab : a ≤ b) (R : Type*) [Ring R] (p : ℕ) :
    HyperdigraphEmbeddedHomology (F.obj a).hyperdigraph R p →ₗ[R]
      HyperdigraphEmbeddedHomology (F.obj b).hyperdigraph R p :=
  hyperdigraphHomologyMap (F.map (CategoryTheory.homOfLE hab)) R p
/-- The `(a, b)`-persistent homology submodule of a functorial persistence hyperdigraph. -/
def FunctorialPersistentHomology (F : FunctorialPersistenceHyperdigraph.{u}) {a b : ℝ}
    (hab : a ≤ b) (R : Type*) [Ring R] (p : ℕ) :
    Submodule R (HyperdigraphEmbeddedHomology (F.obj b).hyperdigraph R p) :=
  LinearMap.range (functorialPersistentHomologyMap F hab R p)
/-- The `(a, b)`-persistent Betti number of a functorial persistence hyperdigraph over `K`. -/
def functorialPersistentBetti (F : FunctorialPersistenceHyperdigraph.{u}) {a b : ℝ} (hab : a ≤ b)
    (K : Type*) [DivisionRing K] (p : ℕ) : ℕ :=
  Module.finrank K (FunctorialPersistentHomology F hab K p)
end FunctorialPersistence

/-- Inclusion-valued persistence hyperdigraph on `V`: a monotone family `ℝ → Hyperdigraph V`. -/
@[ext] structure PersistenceHyperdigraph (V : Type*) where
  /-- Underlying filtration family `ℝ → Hyperdigraph V`. -/
  toFun : ℝ → Hyperdigraph V
  /-- Sub-hyperdigraph monotonicity: `a ≤ b → toFun a ≤ toFun b`. -/
  mono' : Monotone toFun

namespace PersistenceHyperdigraph
variable {V : Type*}

instance instFunLike : FunLike (PersistenceHyperdigraph V) ℝ (Hyperdigraph V) where
  coe := toFun
  coe_injective P Q h := by cases P; cases Q; congr

/-- Evaluation of `PersistenceHyperdigraph.mk` at `t : ℝ`. -/
@[simp] theorem mk_apply (f : ℝ → Hyperdigraph V) (hf : Monotone f) (t : ℝ) :
    (⟨f, hf⟩ : PersistenceHyperdigraph V) t = f t := rfl
/-- Monotonicity of a persistence hyperdigraph: `a ≤ b → P a ≤ P b`. -/
protected theorem mono (P : PersistenceHyperdigraph V) : Monotone P := P.mono'
/-- Canonical equivalence `PersistenceHyperdigraph V ≃ (ℝ →o Hyperdigraph V)`. -/
def orderHomEquiv : PersistenceHyperdigraph V ≃ (ℝ →o Hyperdigraph V) :=
  ⟨fun P ↦ ⟨P, P.mono⟩, fun f ↦ ⟨f, f.mono⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- A persistence hyperdigraph `P` is undirected if `P t` is undirected for every `t : ℝ`. -/
abbrev IsUndirected (P : PersistenceHyperdigraph V) : Prop := ∀ t : ℝ, (P t).IsUndirected
/-- Inclusion hyperdigraph morphism `j^{a,b} : P(a) ↪ P(b)` for `a ≤ b`. -/
def inclusion [LinearOrder V] (P : PersistenceHyperdigraph V) {a b : ℝ} (hab : a ≤ b) :
    HyperdigraphHom (P a) (P b) := HyperdigraphHom.inclusion (P.mono hab)
/-- Underlying vertex map of `P.inclusion hab` is `_root_.id`. -/
@[simp] theorem coe_inclusion [LinearOrder V] (P : PersistenceHyperdigraph V) {a b : ℝ}
    (hab : a ≤ b) : ⇑(P.inclusion hab) = _root_.id := rfl
/-- Canonical categorical functor `(ℝ, ≤) ⥤ OrderedHyperdigraphCat` induced by `P`. -/
def toFunctor [LinearOrder V] (P : PersistenceHyperdigraph V) :
    FunctorialPersistenceHyperdigraph :=
  { obj := fun t ↦ ⟨V, P t⟩, map := fun h ↦ P.inclusion (CategoryTheory.leOfHom h)
    map_id := fun _ ↦ HyperdigraphHom.ext rfl, map_comp := fun _ _ ↦ HyperdigraphHom.ext rfl }
end PersistenceHyperdigraph

/-- An inclusion-valued persistence hypergraph on `V` monotone under `IsSubhypergraph`. -/
@[ext] structure PersistenceHypergraph (V : Type*) where
  /-- Underlying filtration family `ℝ → Hypergraph V`. -/
  toFun : ℝ → _root_.Hypergraph V
  /-- Subhypergraph monotonicity: `a ≤ b → (toFun a).IsSubhypergraph (toFun b)`. -/
  mono' : ∀ ⦃a b : ℝ⦄, a ≤ b → (toFun a).IsSubhypergraph (toFun b)

namespace PersistenceHypergraph
variable {V : Type*}

@[reducible] instance instFunLike :
    FunLike (PersistenceHypergraph V) ℝ (_root_.Hypergraph V) where
  coe := toFun
  coe_injective P Q h := by cases P; cases Q; congr

/-- Evaluation of `PersistenceHypergraph.mk` at `t : ℝ`. -/
@[simp] theorem mk_apply (f : ℝ → _root_.Hypergraph V)
    (hf : ∀ ⦃a b : ℝ⦄, a ≤ b → (f a).IsSubhypergraph (f b)) (t : ℝ) :
    (⟨f, hf⟩ : PersistenceHypergraph V) t = f t := rfl
/-- Monotonicity of a persistence hypergraph: `a ≤ b → (P a).IsSubhypergraph (P b)`. -/
protected theorem mono (P : PersistenceHypergraph V) {a b : ℝ} (hab : a ≤ b) :
    (P a).IsSubhypergraph (P b) := P.mono' hab
/-- Inclusion hypergraph morphism `P(a) ↪ P(b)` for `a ≤ b`. -/
def inclusion (P : PersistenceHypergraph V) {a b : ℝ} (hab : a ≤ b) :
    HypergraphHom (P a) (P b) := HypergraphHom.inclusion (P.mono hab)
/-- Underlying vertex map of `P.inclusion hab` is `_root_.id`. -/
@[simp] theorem coe_inclusion (P : PersistenceHypergraph V) {a b : ℝ} (hab : a ≤ b) :
    ⇑(P.inclusion hab) = _root_.id := rfl
end PersistenceHypergraph

/-- Reduced persistence hypergraph `t ↦ reducedHypergraph (P t)` of a persistence hyperdigraph. -/
@[reducible] def PersistenceHyperdigraph.toPersistenceHypergraph {V : Type*}
    (P : PersistenceHyperdigraph V) : PersistenceHypergraph V :=
  ⟨fun t ↦ reducedHypergraph (P t), fun _ _ hab ↦ reducedHypergraph_mono (P.mono hab)⟩
/-- Evaluation of `P.toPersistenceHypergraph` at `t : ℝ`. -/
@[simp] theorem PersistenceHyperdigraph.toPersistenceHypergraph_apply {V : Type*}
    (P : PersistenceHyperdigraph V) (t : ℝ) :
    P.toPersistenceHypergraph t = reducedHypergraph (P t) := rfl

section PersistentEmbeddedHomology
universe u
variable {V : Type u} [LinearOrder V] (P : PersistenceHyperdigraph V) {a b : ℝ} (hab : a ≤ b)

/-- Induced homology map `H_p(P(a); R) →ₗ[R] H_p(P(b); R)` of a persistence hyperdigraph `P`. -/
def persistentHyperdigraphHomologyMap (R : Type*) [Ring R] (p : ℕ) :
    HyperdigraphEmbeddedHomology (P a) R p →ₗ[R] HyperdigraphEmbeddedHomology (P b) R p :=
  hyperdigraphHomologyMap (P.inclusion hab) R p
/-- Definitional unfolding of `persistentHyperdigraphHomologyMap`. -/
theorem persistentHyperdigraphHomologyMap_def (R : Type*) [Ring R] (p : ℕ) :
    persistentHyperdigraphHomologyMap P hab R p = hyperdigraphHomologyMap (P.inclusion hab) R p :=
  rfl
/-- The `p`-th `(a, b)`-persistent embedded hyperdigraph homology submodule `H_p^{a,b}(P; R)`. -/
def PersistentHyperdigraphHomology (R : Type*) [Ring R] (p : ℕ) :
    Submodule R (HyperdigraphEmbeddedHomology (P b) R p) :=
  LinearMap.range (persistentHyperdigraphHomologyMap P hab R p)
/-- Definitional unfolding of `PersistentHyperdigraphHomology`. -/
theorem PersistentHyperdigraphHomology_def (R : Type*) [Ring R] (p : ℕ) :
    PersistentHyperdigraphHomology P hab R p =
      LinearMap.range (persistentHyperdigraphHomologyMap P hab R p) := rfl
/-- The `p`-th `(a, b)`-persistent Betti number `β_p^{a,b}(P; K) = dim_K H_p^{a,b}(P; K)`. -/
def persistentHyperdigraphBetti (K : Type*) [DivisionRing K] (p : ℕ) : ℕ :=
  Module.finrank K (PersistentHyperdigraphHomology P hab K p)
/-- Definitional unfolding of `persistentHyperdigraphBetti`. -/
theorem persistentHyperdigraphBetti_def (K : Type*) [DivisionRing K] (p : ℕ) :
    persistentHyperdigraphBetti P hab K p =
      Module.finrank K (PersistentHyperdigraphHomology P hab K p) := rfl
/-- `FunctorialPersistentHomology` of `P.toFunctor` equals `PersistentHyperdigraphHomology`. -/
@[simp] theorem functorialPersistentHomology_toFunctor (R : Type*) [Ring R] (p : ℕ) :
    FunctorialPersistentHomology P.toFunctor hab R p = PersistentHyperdigraphHomology P hab R p :=
  rfl

/-- Induced homology map `H_p(Q(a); R) →ₗ[R] H_p(Q(b); R)` of a persistence hypergraph `Q`. -/
def persistentHypergraphHomologyMap (Q : PersistenceHypergraph V) {a b : ℝ} (hab : a ≤ b)
    (R : Type*) [Ring R] (p : ℕ) :
    HypergraphEmbeddedHomology (Q a) R p →ₗ[R] HypergraphEmbeddedHomology (Q b) R p :=
  hypergraphHomologyMap (Q.inclusion hab) R p
/-- The `p`-th `(a, b)`-persistent embedded hypergraph homology submodule `H_p^{a,b}(Q; R)`. -/
def PersistentHypergraphHomology (Q : PersistenceHypergraph V) {a b : ℝ} (hab : a ≤ b)
    (R : Type*) [Ring R] (p : ℕ) : Submodule R (HypergraphEmbeddedHomology (Q b) R p) :=
  LinearMap.range (persistentHypergraphHomologyMap Q hab R p)
/-- The `p`-th `(a, b)`-persistent Betti number of a persistence hypergraph `Q` over `K`. -/
def persistentHypergraphBetti (Q : PersistenceHypergraph V) {a b : ℝ} (hab : a ≤ b)
    (K : Type*) [DivisionRing K] (p : ℕ) : ℕ :=
  Module.finrank K (PersistentHypergraphHomology Q hab K p)
end PersistentEmbeddedHomology

/-! ### 2. Persistent hyperdigraph Laplacians, Hodge decomposition, and spectral Betti count -/

/-- Linear equivalence between ranges of two linear maps intertwined by linear equivalences. -/
def rangeIntertwineEquiv {R M₁ N₁ M₂ N₂ : Type*} [Ring R] [AddCommGroup M₁] [AddCommGroup N₁]
    [AddCommGroup M₂] [AddCommGroup N₂] [Module R M₁] [Module R N₁] [Module R M₂] [Module R N₂]
    (eM : M₁ ≃ₗ[R] M₂) (eN : N₁ ≃ₗ[R] N₂) (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂)
    (hcomm : eN.toLinearMap.comp f₁ = f₂.comp eM.toLinearMap) :
    LinearMap.range f₁ ≃ₗ[R] LinearMap.range f₂ :=
  (Submodule.equivMapOfInjective eN.toLinearMap eN.injective (LinearMap.range f₁)).trans
    (LinearEquiv.ofEq _ _ <| by
      rw [← LinearMap.range_comp, hcomm]
      ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, hx⟩, fun ⟨x, hx⟩ ↦ ⟨eM.symm x, by rw [eM.apply_symm_apply, hx]⟩⟩)

private theorem existsUnique_persistentHodge_reordered {A B : FiniteHilbertComplex}
    (j : IsometricChainHom A B) (p : ℕ) (x : A.chain p) :
    ∃! hbc : LinearMap.ker (persistentLaplacian j p).toLinearMap ×
        LinearMap.range (persistentBoundary j p).toLinearMap ×
        LinearMap.range (ContinuousLinearMap.adjoint (A.outBoundary p)).toLinearMap,
      x = (hbc.1 : A.chain p) + (hbc.2.1 : A.chain p) + (hbc.2.2 : A.chain p) := by
  obtain ⟨⟨b0, h0, c0⟩, hsum0, huniq0⟩ := existsUnique_persistentHodge_decomposition j p x
  refine ⟨(h0, b0, c0), by dsimp only at hsum0 ⊢; rw [add_comm h0.1 b0.1, hsum0], ?_⟩
  rintro ⟨h, b', c⟩ hsum
  have heq := huniq0 (b', h, c) (by dsimp only at hsum ⊢; rw [add_comm b'.1 h.1, hsum])
  simp only [Prod.ext_iff] at heq ⊢; exact ⟨heq.2.1, heq.1, heq.2.2⟩

section PersistentHyperdigraphLaplacian
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Isometric chain inclusion `Ω_*(P(a); ℝ) ↪ Ω_*(P(b); ℝ)` for `a ≤ b`. -/
def PersistenceHyperdigraph.inclusionChainHom (P : PersistenceHyperdigraph V) {a b : ℝ}
    (hab : a ≤ b) :
    IsometricChainHom (hyperdigraphHilbertComplex (P a)) (hyperdigraphHilbertComplex (P b)) :=
  hyperdigraphInclusionChainHom (P.mono hab)
/-- At `a = b`, `P.inclusionChainHom (le_refl a)` is `IsometricChainHom.id`. -/
@[simp] theorem PersistenceHyperdigraph.inclusionChainHom_refl (P : PersistenceHyperdigraph V)
    (a : ℝ) : P.inclusionChainHom (le_refl a) =
      IsometricChainHom.id (hyperdigraphHilbertComplex (P a)) := by ext n x; rfl

section FixedFiltrationStep
variable (P : PersistenceHyperdigraph V) {a b : ℝ} (hab : a ≤ b) (p : ℕ)

/-- `hyperdigraphHilbertHomologyEquiv` intertwines `(P.inclusionChainHom hab).homologyMap p` with
`persistentHyperdigraphHomologyMap P hab ℝ p`. -/
theorem hyperdigraphHilbertHomologyEquiv_inclusionChainHom :
    (hyperdigraphHilbertHomologyEquiv (P b) p).toLinearMap.comp
        ((P.inclusionChainHom hab).homologyMap p) =
      (persistentHyperdigraphHomologyMap P hab ℝ p).comp
        (hyperdigraphHilbertHomologyEquiv (P a) p).toLinearMap := by
  apply Submodule.linearMap_qext; ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe,
    IsometricChainHom.homologyMap_mk]
  have hz : ∀ (H : Hyperdigraph V) (w : LinearMap.ker ((hyperdigraphHilbertComplex H).outBoundary
      p).toLinearMap), hyperdigraphRealToInfChainEquiv H p w.1 ∈
        LinearMap.ker (infOutBoundary (hyperdigraphChainSubmodule H ℝ)
          (seqBoundary V ℝ) (seqBoundary_comp_seqBoundary V ℝ) p) := fun H w ↦ by
    cases p with
    | zero => simp
    | succ m =>
      have h0 : (hyperdigraphHilbertComplex H).d m w.1 = 0 := w.2
      rw [mem_ker_infOutBoundary_succ, ← hyperdigraphRealToInfChainEquiv_d, h0, map_zero]
  let z₂ : LinearMap.ker ((hyperdigraphHilbertComplex (P b)).outBoundary p).toLinearMap :=
    ⟨(P.inclusionChainHom hab).map p z.1, (P.inclusionChainHom hab).map_mem_ker_outBoundary p z.2⟩
  let w₁ : LinearMap.ker (infOutBoundary (hyperdigraphChainSubmodule (P a) ℝ)
      (seqBoundary V ℝ) (seqBoundary_comp_seqBoundary V ℝ) p) :=
    ⟨hyperdigraphRealToInfChainEquiv (P a) p z.1, hz (P a) z⟩
  let w₂ : LinearMap.ker (infOutBoundary (hyperdigraphChainSubmodule (P b) ℝ)
      (seqBoundary V ℝ) (seqBoundary_comp_seqBoundary V ℝ) p) :=
    ⟨hyperdigraphRealToInfChainEquiv (P b) p z₂.1, hz (P b) z₂⟩
  have heq₁ : hyperdigraphHilbertHomologyEquiv (P a) p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (R := ℝ) w₁ := rfl
  have heq₂ : hyperdigraphHilbertHomologyEquiv (P b) p (Submodule.Quotient.mk z₂) =
      Submodule.Quotient.mk (R := ℝ) w₂ := rfl
  change hyperdigraphHilbertHomologyEquiv (P b) p (Submodule.Quotient.mk z₂) =
    persistentHyperdigraphHomologyMap P hab ℝ p
      (hyperdigraphHilbertHomologyEquiv (P a) p (Submodule.Quotient.mk z))
  rw [heq₁, heq₂]
  change _ = infHomologyMap (seqBoundary_comp_seqBoundary V ℝ) (seqBoundary_comp_seqBoundary V ℝ)
    (seqChainMap (HyperdigraphHom.inclusion (P.mono hab)) ℝ)
    (seqBoundary_comp_seqChainMap (HyperdigraphHom.inclusion (P.mono hab)) ℝ)
    (map_hyperdigraphChainSubmodule_le (HyperdigraphHom.inclusion (P.mono hab)) ℝ) p
    (Submodule.Quotient.mk (R := ℝ) w₁)
  rw [infHomologyMap_mk]
  refine congrArg (Submodule.Quotient.mk (R := ℝ)) (Subtype.ext <| Subtype.ext ?_)
  rw [coe_infCycleMap, coe_infMap]
  change _ = Finsupp.lmapDomain ℝ ℝ (HyperdigraphHom.inclusion (P.mono hab)).mapEdge
    (hyperdigraphRealToInfChainEquiv (P a) p z.1).1
  rw [HyperdigraphHom.mapEdge_inclusion, Finsupp.lmapDomain_id, LinearMap.id_apply]; rfl

/-- Canonical `ℝ`-linear isomorphism `(P.inclusionChainHom hab).persistentHomology p ≃ₗ[ℝ]
PersistentHyperdigraphHomology P hab ℝ p`. -/
def persistentHomologyInclusionEquiv :
    (P.inclusionChainHom hab).persistentHomology p ≃ₗ[ℝ]
      PersistentHyperdigraphHomology P hab ℝ p :=
  rangeIntertwineEquiv (hyperdigraphHilbertHomologyEquiv (P a) p)
    (hyperdigraphHilbertHomologyEquiv (P b) p) ((P.inclusionChainHom hab).homologyMap p)
    (persistentHyperdigraphHomologyMap P hab ℝ p)
    (hyperdigraphHilbertHomologyEquiv_inclusionChainHom P hab p)
/-- `(P.inclusionChainHom hab).persistentBetti p` equals `persistentHyperdigraphBetti`. -/
theorem persistentBetti_inclusionChainHom_eq :
    (P.inclusionChainHom hab).persistentBetti p = persistentHyperdigraphBetti P hab ℝ p :=
  (persistentHomologyInclusionEquiv P hab p).finrank_eq

/-- The `(a, b)`-persistent `(p + 1)`-chain domain `Ω_{p+1}^{a,b} ≤ Ω_{p+1}(P(b); ℝ)`. -/
def persistentHyperdigraphDomain :
    Submodule ℝ ((hyperdigraphHilbertComplex (P b)).chain (p + 1)) :=
  persistentDomain (P.inclusionChainHom hab) p
/-- Definitional unfolding of `persistentHyperdigraphDomain`. -/
theorem persistentHyperdigraphDomain_def :
    persistentHyperdigraphDomain P hab p = persistentDomain (P.inclusionChainHom hab) p := rfl
/-- Membership in `persistentHyperdigraphDomain P hab p` via the ambient differential. -/
@[simp] theorem mem_persistentHyperdigraphDomain_iff
    {x : (hyperdigraphHilbertComplex (P b)).chain (p + 1)} :
    x ∈ persistentHyperdigraphDomain P hab p ↔
      (ambientHyperdigraphHilbertComplex V).d p x.1 ∈ hyperdigraphRealInfSubmodule (P a) p := by
  rw [persistentHyperdigraphDomain_def, mem_persistentDomain_iff, LinearMap.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hmem ↦ ⟨⟨_, hmem⟩, Subtype.ext rfl⟩⟩
  have hval : u.1 = (ambientHyperdigraphHilbertComplex V).d p x.1 := congrArg Subtype.val hu
  exact hval ▸ u.2

/-- The `(a, b)`-persistent boundary operator `d_{p+1}^{a,b} : Ω_{p+1}^{a,b} →L[ℝ] Ω_p^a`. -/
def persistentHyperdigraphBoundary :
    persistentHyperdigraphDomain P hab p →L[ℝ] (hyperdigraphHilbertComplex (P a)).chain p :=
  persistentBoundary (P.inclusionChainHom hab) p
/-- Definitional unfolding of `persistentHyperdigraphBoundary`. -/
theorem persistentHyperdigraphBoundary_def :
    persistentHyperdigraphBoundary P hab p = persistentBoundary (P.inclusionChainHom hab) p := rfl
/-- Adjoint factorization `d_{p+1}^{a,b} = (j_p^{a,b})^* ∘ d_{p+1}^b ∘ ι_{p+1}^{a,b}`. -/
theorem persistentHyperdigraphBoundary_eq_adjoint_comp :
    persistentHyperdigraphBoundary P hab p =
      ((P.inclusionChainHom hab).map p).toContinuousLinearMap.adjoint.comp
        (((hyperdigraphHilbertComplex (P b)).d p).comp
          (persistentHyperdigraphDomain P hab p).subtypeL) :=
  persistentBoundary_def (P.inclusionChainHom hab) p

/-- The `p`-th `(a, b)`-persistent hyperdigraph Laplacian `Δ_p^{a,b} : Ω_p^a →L[ℝ] Ω_p^a`. -/
def persistentHyperdigraphLaplacian :
    (hyperdigraphHilbertComplex (P a)).chain p →L[ℝ] (hyperdigraphHilbertComplex (P a)).chain p :=
  persistentLaplacian (P.inclusionChainHom hab) p
/-- Definitional unfolding of `persistentHyperdigraphLaplacian`. -/
theorem persistentHyperdigraphLaplacian_def :
    persistentHyperdigraphLaplacian P hab p =
      persistentLaplacian (P.inclusionChainHom hab) p := rfl
/-- Degree-`0` formula `Δ_0^{a,b} = d_1^{a,b} ∘ (d_1^{a,b})^*`. -/
theorem persistentHyperdigraphLaplacian_zero :
    persistentHyperdigraphLaplacian P hab 0 = persistentHyperdigraphBoundary P hab 0 ∘L
      ContinuousLinearMap.adjoint (persistentHyperdigraphBoundary P hab 0) :=
  persistentLaplacian_zero (P.inclusionChainHom hab)
/-- Positive-degree formula `Δ_{p+1}^{a,b} = d_{p+2}^{a,b} (d_{p+2}^{a,b})^* + (d_{p+1}^a)^*
d_{p+1}^a`. -/
theorem persistentHyperdigraphLaplacian_succ :
    persistentHyperdigraphLaplacian P hab (p + 1) =
      persistentHyperdigraphBoundary P hab (p + 1) ∘L
          ContinuousLinearMap.adjoint (persistentHyperdigraphBoundary P hab (p + 1)) +
        ContinuousLinearMap.adjoint ((hyperdigraphHilbertComplex (P a)).d p) ∘L
          (hyperdigraphHilbertComplex (P a)).d p :=
  persistentLaplacian_succ (P.inclusionChainHom hab) p
/-- `persistentHyperdigraphLaplacian P hab p` is self-adjoint. -/
theorem isSelfAdjoint_persistentHyperdigraphLaplacian :
    IsSelfAdjoint (persistentHyperdigraphLaplacian P hab p) :=
  isSelfAdjoint_persistentLaplacian (P.inclusionChainHom hab) p
/-- `persistentHyperdigraphLaplacian P hab p` is positive (non-negative definite). -/
theorem isPositive_persistentHyperdigraphLaplacian :
    (persistentHyperdigraphLaplacian P hab p).IsPositive :=
  isPositive_persistentLaplacian (P.inclusionChainHom hab) p
/-- As a linear endomorphism, `persistentHyperdigraphLaplacian P hab p` is symmetric. -/
theorem isSymmetric_persistentHyperdigraphLaplacian :
    (persistentHyperdigraphLaplacian P hab p).toLinearMap.IsSymmetric :=
  isSymmetric_persistentLaplacian (P.inclusionChainHom hab) p

/-- Orthogonal persistent Hodge decomposition `ker Δ_p^{a,b} ⊔ Im d_{p+1}^{a,b} ⊔ Im (d_p^a)^* =
⊤` on `Ω_p(P(a); ℝ)`. -/
theorem sup_persistentHyperdigraph_hodge_subspaces_eq_top :
    LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap ⊔
        LinearMap.range (persistentHyperdigraphBoundary P hab p).toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint
        ((hyperdigraphHilbertComplex (P a)).outBoundary p)).toLinearMap = ⊤ := by
  rw [sup_comm (LinearMap.ker _) (LinearMap.range _)]
  exact sup_persistentHodge_subspaces_eq_top (P.inclusionChainHom hab) p
/-- Pairwise orthogonality of `ker Δ_p^{a,b}`, `Im d_{p+1}^{a,b}`, and `Im (d_p^a)^*`. -/
theorem isOrtho_persistentHyperdigraph_hodge_subspaces :
    (LinearMap.range (persistentHyperdigraphBoundary P hab p).toLinearMap ⟂
        LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap) ∧
      (LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap ⟂
        LinearMap.range (ContinuousLinearMap.adjoint
          ((hyperdigraphHilbertComplex (P a)).outBoundary p)).toLinearMap) ∧
      (LinearMap.range (persistentHyperdigraphBoundary P hab p).toLinearMap ⟂
        LinearMap.range (ContinuousLinearMap.adjoint
          ((hyperdigraphHilbertComplex (P a)).outBoundary p)).toLinearMap) :=
  ⟨isOrtho_range_persistentBoundary_ker_persistentLaplacian (P.inclusionChainHom hab) p,
    isOrtho_ker_persistentLaplacian_range_adjoint_outBoundary (P.inclusionChainHom hab) p,
    isOrtho_range_persistentBoundary_range_adjoint_outBoundary (P.inclusionChainHom hab) p⟩
/-- Unique three-way orthogonal persistent Hodge decomposition of every `x ∈ Ω_p(P(a); ℝ)`. -/
theorem existsUnique_persistentHyperdigraph_hodge_decomposition
    (x : (hyperdigraphHilbertComplex (P a)).chain p) :
    ∃! hbc : LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap ×
        LinearMap.range (persistentHyperdigraphBoundary P hab p).toLinearMap ×
        LinearMap.range (ContinuousLinearMap.adjoint
          ((hyperdigraphHilbertComplex (P a)).outBoundary p)).toLinearMap,
      x = (hbc.1 : (hyperdigraphHilbertComplex (P a)).chain p) +
        (hbc.2.1 : (hyperdigraphHilbertComplex (P a)).chain p) +
        (hbc.2.2 : (hyperdigraphHilbertComplex (P a)).chain p) :=
  existsUnique_persistentHodge_reordered (P.inclusionChainHom hab) p x

/-- Linear isomorphism `ker Δ_p^{a,b} ≃ₗ[ℝ] (P.inclusionChainHom hab).persistentHomology p`. -/
def kerPersistentHyperdigraphLaplacianHilbertEquiv :
    LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap ≃ₗ[ℝ]
      (P.inclusionChainHom hab).persistentHomology p :=
  kerPersistentLaplacianHomologyEquiv (P.inclusionChainHom hab) p
/-- Canonical linear isomorphism `ker Δ_p^{a,b} ≃ₗ[ℝ] H_p^{a,b}(P; ℝ)`. -/
def kerPersistentHyperdigraphLaplacianHomologyEquiv :
    LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap ≃ₗ[ℝ]
      PersistentHyperdigraphHomology P hab ℝ p :=
  (kerPersistentHyperdigraphLaplacianHilbertEquiv P hab p).trans
    (persistentHomologyInclusionEquiv P hab p)
/-- Zero-eigenvalue multiplicity of `persistentHyperdigraphLaplacian P hab p` equals
`β_p^{a,b}(P; ℝ)`. -/
theorem zeroEigenvalueCount_persistentHyperdigraphLaplacian_eq_persistentBetti :
    zeroEigenvalueCount (persistentHyperdigraphLaplacian P hab p)
        (isSymmetric_persistentHyperdigraphLaplacian P hab p) =
      persistentHyperdigraphBetti P hab ℝ p := by
  rw [zeroEigenvalueCount_eq_finrank_ker, persistentHyperdigraphBetti_def]
  exact (kerPersistentHyperdigraphLaplacianHomologyEquiv P hab p).finrank_eq

/-- Smallest nonzero eigenvalue `λ̃_p^{a,b}` of `persistentHyperdigraphLaplacian P hab p` when
`β_p^{a,b} < dim_ℝ Ω_p^a`. -/
def persistentSmallestNonzeroEigenvalue (hlt : persistentHyperdigraphBetti P hab ℝ p <
    Module.finrank ℝ ((hyperdigraphHilbertComplex (P a)).chain p)) : ℝ :=
  ascEigenvalue (persistentHyperdigraphLaplacian P hab p)
    (isSymmetric_persistentHyperdigraphLaplacian P hab p)
    ⟨persistentHyperdigraphBetti P hab ℝ p, hlt⟩
/-- `persistentSmallestNonzeroEigenvalue` is strictly positive and minimal among nonzero
eigenvalues of `persistentHyperdigraphLaplacian P hab p`. -/
theorem persistentSmallestNonzeroEigenvalue_pos_and_le
    (hlt : persistentHyperdigraphBetti P hab ℝ p <
      Module.finrank ℝ ((hyperdigraphHilbertComplex (P a)).chain p)) :
    0 < persistentSmallestNonzeroEigenvalue P hab p hlt ∧
      ∀ k : Fin (Module.finrank ℝ ((hyperdigraphHilbertComplex (P a)).chain p)),
        ascEigenvalue (persistentHyperdigraphLaplacian P hab p)
          (isSymmetric_persistentHyperdigraphLaplacian P hab p) k ≠ 0 →
        persistentSmallestNonzeroEigenvalue P hab p hlt ≤
          ascEigenvalue (persistentHyperdigraphLaplacian P hab p)
            (isSymmetric_persistentHyperdigraphLaplacian P hab p) k := by
  have hpos := isPositive_persistentHyperdigraphLaplacian P hab p
  have hker : Module.finrank ℝ
      (LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap) =
      persistentHyperdigraphBetti P hab ℝ p :=
    (kerPersistentHyperdigraphLaplacianHomologyEquiv P hab p).finrank_eq
  refine ⟨lt_of_le_of_ne (ascEigenvalue_nonneg _ _ hpos _) (Ne.symm fun h0 ↦ ?_),
    fun k hk ↦ monotone_ascEigenvalue _ _ (Fin.mk_le_of_le_val <| not_lt.mp fun hk' ↦ hk ?_)⟩
  · rw [persistentSmallestNonzeroEigenvalue, ascEigenvalue_eq_zero_iff _ _ hpos, hker] at h0
    exact lt_irrefl _ h0
  · rwa [ascEigenvalue_eq_zero_iff _ _ hpos, hker]
end FixedFiltrationStep

/-- At `a = b`, `persistentHyperdigraphLaplacian` equals `hyperdigraphLaplacian (P a) p`. -/
@[simp] theorem persistentHyperdigraphLaplacian_refl (P : PersistenceHyperdigraph V) (a : ℝ)
    (p : ℕ) :
    persistentHyperdigraphLaplacian P (le_refl a) p = hyperdigraphLaplacian (P a) p := by
  rw [persistentHyperdigraphLaplacian_def, P.inclusionChainHom_refl, hyperdigraphLaplacian_def,
    FiniteHilbertComplex.hodgeLaplacian_def]

/-- Orthonormal-basis matrix representation `L_p^{a,b} = (B_{p+1}^{a,b})ᵀ B_{p+1}^{a,b} +
B_p^a (B_p^a)ᵀ` of the `p`-th persistent hyperdigraph Laplacian. -/
theorem toMatrix_persistentHyperdigraphLaplacian {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] (P : PersistenceHyperdigraph V) {a b : ℝ} (hab : a ≤ b) (p : ℕ)
    (b₀ : OrthonormalBasis ι₀ ℝ (persistentHyperdigraphDomain P hab p))
    (b₁ : OrthonormalBasis ι₁ ℝ ((hyperdigraphHilbertComplex (P a)).chain p))
    (b₂ : OrthonormalBasis ι₂ ℝ ((hyperdigraphHilbertComplex (P a)).PrevChain p)) :
    (persistentHyperdigraphLaplacian P hab p).toLinearMap.toMatrix b₁.toBasis b₁.toBasis =
      (leftBoundaryMatrix (persistentHyperdigraphBoundary P hab p) b₀ b₁)ᵀ *
          leftBoundaryMatrix (persistentHyperdigraphBoundary P hab p) b₀ b₁ +
        leftBoundaryMatrix ((hyperdigraphHilbertComplex (P a)).outBoundary p) b₁ b₂ *
          (leftBoundaryMatrix ((hyperdigraphHilbertComplex (P a)).outBoundary p) b₁ b₂)ᵀ :=
  toMatrix_persistentLaplacian (P.inclusionChainHom hab) p b₀ b₁ b₂
end PersistentHyperdigraphLaplacian

/-! ### 3. Persistent harmonic space isomorphism and commutative projection square -/

section PersistentHarmonicIsomorphism
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Harmonic subspace `ℋ_p(H) = ker Δ_p^H ≤ Ω_p(H; ℝ)` of a finite ordered hyperdigraph `H`. -/
abbrev hyperdigraphHarmonicSpace (H : Hyperdigraph V) (p : ℕ) :
    Submodule ℝ ((hyperdigraphHilbertComplex H).chain p) :=
  (hyperdigraphHilbertComplex H).harmonicSubspace p
/-- Orthogonal harmonic projection `π_p^H : Ω_p(H; ℝ) →L[ℝ] Ω_p(H; ℝ)` onto `ℋ_p(H)`. -/
abbrev hyperdigraphHarmonicProjection (H : Hyperdigraph V) (p : ℕ) :
    (hyperdigraphHilbertComplex H).chain p →L[ℝ] (hyperdigraphHilbertComplex H).chain p :=
  (hyperdigraphHilbertComplex H).harmonicProjection p
/-- Quasi-isomorphism `H_p(i^H) : ℋ_p(H) ≃ₗ[ℝ] H_p(H; ℝ)` induced by `i^H : ℋ_*(H) ↪ Ω_*`. -/
def hyperdigraphHarmonicHomologyEquiv (H : Hyperdigraph V) (p : ℕ) :
    hyperdigraphHarmonicSpace H p ≃ₗ[ℝ] HyperdigraphEmbeddedHomology H ℝ p :=
  ((hyperdigraphHilbertComplex H).harmonicHomologyEquiv p).trans
    (hyperdigraphHilbertHomologyEquiv H p)

section FixedStep
variable (P : PersistenceHyperdigraph V) {a b : ℝ} (hab : a ≤ b) (p : ℕ)

/-- Persistent harmonic transition map `π_p^b ∘ j_p^{a,b} : ℋ_p^a →ₗ[ℝ] ℋ_p^b`. -/
def persistentHyperdigraphHarmonicMap :
    hyperdigraphHarmonicSpace (P a) p →ₗ[ℝ] hyperdigraphHarmonicSpace (P b) p :=
  (((hyperdigraphHarmonicSpace (P b) p).orthogonalProjectionOnto.toLinearMap.comp
    ((P.inclusionChainHom hab).map p).toLinearMap).comp
    (hyperdigraphHarmonicSpace (P a) p).subtype)

/-- Commutative harmonic projection square `H_p(i^b) ∘ (π_p^b ∘ j_p^{a,b}) = H_p(j_*^{a,b}) ∘
H_p(i^a)` as linear maps `ℋ_p^a →ₗ[ℝ] H_p(P(b); ℝ)`. -/
theorem hyperdigraphHarmonicHomologyEquiv_comm_square :
    (hyperdigraphHarmonicHomologyEquiv (P b) p).toLinearMap.comp
        (persistentHyperdigraphHarmonicMap P hab p) =
      (persistentHyperdigraphHomologyMap P hab ℝ p).comp
        (hyperdigraphHarmonicHomologyEquiv (P a) p).toLinearMap := by
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hyperdigraphHarmonicHomologyEquiv,
    LinearEquiv.trans_apply, persistentHyperdigraphHarmonicMap, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe, LinearIsometry.coe_toLinearMap]
  have h1 : (hyperdigraphHilbertComplex (P b)).harmonicHomologyEquiv p
      ((hyperdigraphHarmonicSpace (P b) p).orthogonalProjectionOnto
        ((P.inclusionChainHom hab).map p x.1)) =
      (P.inclusionChainHom hab).homologyMap p
        ((hyperdigraphHilbertComplex (P a)).harmonicHomologyEquiv p x) := by
    apply ((hyperdigraphHilbertComplex (P b)).harmonicHomologyEquiv p).symm.injective
    rw [LinearEquiv.symm_apply_apply]; apply Subtype.ext
    rw [FiniteHilbertComplex.harmonicHomologyEquiv_apply, IsometricChainHom.homologyMap_mk,
      FiniteHilbertComplex.harmonicHomologyEquiv_symm_apply_mk,
      FiniteHilbertComplex.harmonicProjection_def, Submodule.starProjection_apply]
  have h2 := LinearMap.congr_fun (hyperdigraphHilbertHomologyEquiv_inclusionChainHom P hab p)
    ((hyperdigraphHilbertComplex (P a)).harmonicHomologyEquiv p x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2; rw [h1, h2]

/-- The `(a, b)`-persistent hyperdigraph harmonic space `ℋ_p^{a,b} ≤ ℋ_p^b`. -/
def persistentHyperdigraphHarmonicSpace : Submodule ℝ (hyperdigraphHarmonicSpace (P b) p) :=
  persistentHarmonicSpace (P.inclusionChainHom hab) p
/-- `persistentHyperdigraphHarmonicSpace` equals the range of `persistentHyperdigraphHarmonicMap`.
-/
theorem persistentHyperdigraphHarmonicSpace_def :
    persistentHyperdigraphHarmonicSpace P hab p =
      LinearMap.range (persistentHyperdigraphHarmonicMap P hab p) := rfl
/-- Membership characterization for `persistentHyperdigraphHarmonicSpace`. -/
@[simp] theorem mem_persistentHyperdigraphHarmonicSpace_iff
    {h' : hyperdigraphHarmonicSpace (P b) p} :
    h' ∈ persistentHyperdigraphHarmonicSpace P hab p ↔
      ∃ h ∈ hyperdigraphHarmonicSpace (P a) p,
        hyperdigraphHarmonicProjection (P b) p ((P.inclusionChainHom hab).map p h) = h'.1 :=
  mem_persistentHarmonicSpace_iff (P.inclusionChainHom hab) p

/-- Persistent harmonic space isomorphism `ℋ_p^{a,b} ≃ₗ[ℝ] H_p^{a,b}(P; ℝ)`. -/
def persistentHyperdigraphHarmonicSpaceEquiv :
    persistentHyperdigraphHarmonicSpace P hab p ≃ₗ[ℝ] PersistentHyperdigraphHomology P hab ℝ p :=
  (persistentHarmonicSpaceEquiv (P.inclusionChainHom hab) p).trans
    (persistentHomologyInclusionEquiv P hab p)
/-- Evaluation of `persistentHyperdigraphHarmonicSpaceEquiv` agrees with `H_p(i^b)`. -/
@[simp] theorem persistentHyperdigraphHarmonicSpaceEquiv_apply
    (h' : persistentHyperdigraphHarmonicSpace P hab p) :
    (persistentHyperdigraphHarmonicSpaceEquiv P hab p h' :
      HyperdigraphEmbeddedHomology (P b) ℝ p) =
      hyperdigraphHarmonicHomologyEquiv (P b) p h'.1 :=
  congrArg (hyperdigraphHilbertHomologyEquiv (P b) p)
    (persistentHarmonicSpaceEquiv_apply (P.inclusionChainHom hab) p h')
/-- Canonical linear isomorphism `ker Δ_p^{a,b} ≃ₗ[ℝ] ℋ_p^{a,b}`. -/
def kerPersistentHyperdigraphLaplacianEquivHarmonicSpace :
    LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap ≃ₗ[ℝ]
      persistentHyperdigraphHarmonicSpace P hab p :=
  kerPersistentLaplacianEquivPersistentHarmonicSpace (P.inclusionChainHom hab) p
end FixedStep
end PersistentHarmonicIsomorphism

/-! ### 4. Persistent hypergraph Laplacians and undirected reduction -/

section PersistentHypergraphAndUndirectedReduction

/-- For an undirected persistence hyperdigraph `P`, `undirectedHyperdigraphHomologyEquiv`
restricts to `PersistentHyperdigraphHomology P hab R p ≃ₗ[R] PersistentHypergraphHomology ...`. -/
def undirectedPersistentHomologyEquiv {V : Type*} [LinearOrder V] {P : PersistenceHyperdigraph V}
    (hP : P.IsUndirected) {a b : ℝ} (hab : a ≤ b) (R : Type*) [Ring R] (p : ℕ) :
    PersistentHyperdigraphHomology P hab R p ≃ₗ[R]
      PersistentHypergraphHomology P.toPersistenceHypergraph hab R p :=
  rangeIntertwineEquiv (undirectedHyperdigraphHomologyEquiv (hP a) R p)
    (undirectedHyperdigraphHomologyEquiv (hP b) R p)
    (persistentHyperdigraphHomologyMap P hab R p)
    (persistentHypergraphHomologyMap P.toPersistenceHypergraph hab R p) <| by
      have hred : (P.inclusion hab).toReducedHypergraph =
          P.toPersistenceHypergraph.inclusion hab := DFunLike.coe_injective <| by
        rw [HyperdigraphHom.coe_toReducedHypergraph, P.coe_inclusion,
          P.toPersistenceHypergraph.coe_inclusion]
      rw [undirectedHyperdigraphHomologyEquiv_toLinearMap,
        undirectedHyperdigraphHomologyEquiv_toLinearMap, persistentHyperdigraphHomologyMap_def,
        persistentHypergraphHomologyMap, ← hred]
      exact (hyperdigraphProjHomologyMap_naturality (P.inclusion hab) R p).symm

/-- Persistent Betti numbers of an undirected persistence hyperdigraph equal those of its reduced
persistence hypergraph over any division ring `K`. -/
theorem persistentHyperdigraphBetti_eq_reduced_of_isUndirected {V : Type*} [LinearOrder V]
    {P : PersistenceHyperdigraph V} (hP : P.IsUndirected) {a b : ℝ} (hab : a ≤ b)
    (K : Type*) [DivisionRing K] (p : ℕ) :
    persistentHyperdigraphBetti P hab K p =
      persistentHypergraphBetti P.toPersistenceHypergraph hab K p :=
  (undirectedPersistentHomologyEquiv hP hab K p).finrank_eq

section FiniteHypergraphPersistence
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Isometric chain inclusion `Inf_*(P(a); ℝ) ↪ Inf_*(P(b); ℝ)` of `P`. -/
def PersistenceHypergraph.inclusionChainHom (P : PersistenceHypergraph V) {a b : ℝ}
    (hab : a ≤ b) :
    IsometricChainHom (hypergraphHilbertComplex (P a)) (hypergraphHilbertComplex (P b)) :=
  hypergraphInclusionChainHom (P.mono hab)

section HypergraphStep
variable (P : PersistenceHypergraph V) {a b : ℝ} (hab : a ≤ b) (p : ℕ)

/-- `hypergraphHilbertHomologyEquiv` intertwines `(P.inclusionChainHom hab).homologyMap p` with
`persistentHypergraphHomologyMap P hab ℝ p`. -/
theorem hypergraphHilbertHomologyEquiv_inclusionChainHom :
    (hypergraphHilbertHomologyEquiv (P b) p).toLinearMap.comp
        ((P.inclusionChainHom hab).homologyMap p) =
      (persistentHypergraphHomologyMap P hab ℝ p).comp
        (hypergraphHilbertHomologyEquiv (P a) p).toLinearMap := by
  apply Submodule.linearMap_qext; ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe,
    IsometricChainHom.homologyMap_mk]
  have hz : ∀ (H : _root_.Hypergraph V)
      (w : LinearMap.ker ((hypergraphHilbertComplex H).outBoundary p).toLinearMap),
      hypergraphRealToInfChainEquiv H p w.1 ∈
        LinearMap.ker (infOutBoundary (hypergraphChainSubmodule H ℝ)
          (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
          (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m) p) := fun H w ↦ by
    cases p with
    | zero => simp
    | succ m =>
      have h0 : (hypergraphHilbertComplex H).d m w.1 = 0 := w.2
      rw [mem_ker_infOutBoundary_succ, ← hypergraphRealToInfChainEquiv_d, h0, map_zero]
  have hsim : (P.inclusion hab).toSimplicialMap = PreAbstractSimplicialComplex.SimplicialMap.id
      (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex :=
    DFunLike.coe_injective <| by rw [HypergraphHom.coe_toSimplicialMap, P.coe_inclusion,
      PreAbstractSimplicialComplex.SimplicialMap.coe_id]
  let z₂ : LinearMap.ker ((hypergraphHilbertComplex (P b)).outBoundary p).toLinearMap :=
    ⟨(P.inclusionChainHom hab).map p z.1, (P.inclusionChainHom hab).map_mem_ker_outBoundary p z.2⟩
  let w₁ : LinearMap.ker (infOutBoundary (hypergraphChainSubmodule (P a) ℝ)
      (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
      (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m) p) :=
    ⟨hypergraphRealToInfChainEquiv (P a) p z.1, hz (P a) z⟩
  let w₂ : LinearMap.ker (infOutBoundary (hypergraphChainSubmodule (P b) ℝ)
      (fun m ↦ TauCeti.OrderedSimplicialChain.boundary ℝ m)
      (fun m ↦ TauCeti.OrderedSimplicialChain.boundary_boundary ℝ m) p) :=
    ⟨hypergraphRealToInfChainEquiv (P b) p z₂.1, hz (P b) z₂⟩
  have heq₁ : hypergraphHilbertHomologyEquiv (P a) p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (R := ℝ) w₁ := rfl
  have heq₂ : hypergraphHilbertHomologyEquiv (P b) p (Submodule.Quotient.mk z₂) =
      Submodule.Quotient.mk (R := ℝ) w₂ := rfl
  change hypergraphHilbertHomologyEquiv (P b) p (Submodule.Quotient.mk z₂) =
    persistentHypergraphHomologyMap P hab ℝ p
      (hypergraphHilbertHomologyEquiv (P a) p (Submodule.Quotient.mk z))
  rw [heq₁, heq₂, persistentHypergraphHomologyMap, hypergraphHomologyMap_def, infHomologyMap_mk]
  refine congrArg (Submodule.Quotient.mk (R := ℝ)) (Subtype.ext <| Subtype.ext ?_)
  rw [coe_infCycleMap, coe_infMap, hsim, TauCeti.OrderedSimplicialChain.map_id]; rfl

/-- Canonical `ℝ`-linear isomorphism `(P.inclusionChainHom hab).persistentHomology p ≃ₗ[ℝ]
PersistentHypergraphHomology P hab ℝ p`. -/
def persistentHypergraphHomologyInclusionEquiv :
    (P.inclusionChainHom hab).persistentHomology p ≃ₗ[ℝ] PersistentHypergraphHomology P hab ℝ p :=
  rangeIntertwineEquiv (hypergraphHilbertHomologyEquiv (P a) p)
    (hypergraphHilbertHomologyEquiv (P b) p) ((P.inclusionChainHom hab).homologyMap p)
    (persistentHypergraphHomologyMap P hab ℝ p)
    (hypergraphHilbertHomologyEquiv_inclusionChainHom P hab p)
/-- Persistent `(p + 1)`-chain domain of a persistence hypergraph `P`. -/
def persistentHypergraphDomain : Submodule ℝ ((hypergraphHilbertComplex (P b)).chain (p + 1)) :=
  persistentDomain (P.inclusionChainHom hab) p
/-- Persistent boundary operator of a persistence hypergraph `P`. -/
def persistentHypergraphBoundary :
    persistentHypergraphDomain P hab p →L[ℝ] (hypergraphHilbertComplex (P a)).chain p :=
  persistentBoundary (P.inclusionChainHom hab) p
/-- The `p`-th `(a, b)`-persistent hypergraph Laplacian `Δ_p^{a,b}` on `Inf_p(P(a); ℝ)`. -/
def persistentHypergraphLaplacian :
    (hypergraphHilbertComplex (P a)).chain p →L[ℝ] (hypergraphHilbertComplex (P a)).chain p :=
  persistentLaplacian (P.inclusionChainHom hab) p
/-- Self-adjointness of `persistentHypergraphLaplacian P hab p`. -/
theorem isSelfAdjoint_persistentHypergraphLaplacian :
    IsSelfAdjoint (persistentHypergraphLaplacian P hab p) :=
  isSelfAdjoint_persistentLaplacian (P.inclusionChainHom hab) p
/-- Positivity of `persistentHypergraphLaplacian P hab p`. -/
theorem isPositive_persistentHypergraphLaplacian :
    (persistentHypergraphLaplacian P hab p).IsPositive :=
  isPositive_persistentLaplacian (P.inclusionChainHom hab) p
/-- Symmetry of `persistentHypergraphLaplacian P hab p`. -/
theorem isSymmetric_persistentHypergraphLaplacian :
    (persistentHypergraphLaplacian P hab p).toLinearMap.IsSymmetric :=
  isSymmetric_persistentLaplacian (P.inclusionChainHom hab) p
/-- Orthogonal persistent Hodge decomposition for a persistence hypergraph `P`. -/
theorem sup_persistentHypergraph_hodge_subspaces_eq_top :
    LinearMap.ker (persistentHypergraphLaplacian P hab p).toLinearMap ⊔
        LinearMap.range (persistentHypergraphBoundary P hab p).toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint
        ((hypergraphHilbertComplex (P a)).outBoundary p)).toLinearMap = ⊤ := by
  rw [sup_comm (LinearMap.ker _) (LinearMap.range _)]
  exact sup_persistentHodge_subspaces_eq_top (P.inclusionChainHom hab) p
/-- Unique three-way orthogonal persistent Hodge decomposition for `P`. -/
theorem existsUnique_persistentHypergraph_hodge_decomposition
    (x : (hypergraphHilbertComplex (P a)).chain p) :
    ∃! hbc : LinearMap.ker (persistentHypergraphLaplacian P hab p).toLinearMap ×
        LinearMap.range (persistentHypergraphBoundary P hab p).toLinearMap ×
        LinearMap.range (ContinuousLinearMap.adjoint
          ((hypergraphHilbertComplex (P a)).outBoundary p)).toLinearMap,
      x = (hbc.1 : (hypergraphHilbertComplex (P a)).chain p) +
        (hbc.2.1 : (hypergraphHilbertComplex (P a)).chain p) +
        (hbc.2.2 : (hypergraphHilbertComplex (P a)).chain p) :=
  existsUnique_persistentHodge_reordered (P.inclusionChainHom hab) p x
/-- Kernel-homology isomorphism `ker Δ_p^{a,b} ≃ₗ[ℝ] H_p^{a,b}(P; ℝ)` for `P`. -/
def kerPersistentHypergraphLaplacianHomologyEquiv :
    LinearMap.ker (persistentHypergraphLaplacian P hab p).toLinearMap ≃ₗ[ℝ]
      PersistentHypergraphHomology P hab ℝ p :=
  (kerPersistentLaplacianHomologyEquiv (P.inclusionChainHom hab) p).trans
    (persistentHypergraphHomologyInclusionEquiv P hab p)
/-- Zero-eigenvalue multiplicity of `persistentHypergraphLaplacian` equals
`persistentHypergraphBetti P hab ℝ p`. -/
theorem zeroEigenvalueCount_persistentHypergraphLaplacian_eq_persistentBetti :
    zeroEigenvalueCount (persistentHypergraphLaplacian P hab p)
        (isSymmetric_persistentHypergraphLaplacian P hab p) =
      persistentHypergraphBetti P hab ℝ p := by
  rw [zeroEigenvalueCount_eq_finrank_ker, persistentHypergraphBetti]
  exact (kerPersistentHypergraphLaplacianHomologyEquiv P hab p).finrank_eq
/-- Persistent harmonic space `ℋ_p^{a,b}` of a persistence hypergraph `P`. -/
def persistentHypergraphHarmonicSpace :
    Submodule ℝ ((hypergraphHilbertComplex (P b)).harmonicSubspace p) :=
  persistentHarmonicSpace (P.inclusionChainHom hab) p
/-- Persistent harmonic space isomorphism `ℋ_p^{a,b} ≃ₗ[ℝ] H_p^{a,b}(P; ℝ)` for `P`. -/
def persistentHypergraphHarmonicSpaceEquiv :
    persistentHypergraphHarmonicSpace P hab p ≃ₗ[ℝ] PersistentHypergraphHomology P hab ℝ p :=
  (persistentHarmonicSpaceEquiv (P.inclusionChainHom hab) p).trans
    (persistentHypergraphHomologyInclusionEquiv P hab p)
end HypergraphStep

/-- Orthonormal-basis matrix formula for `persistentHypergraphLaplacian P hab p`. -/
theorem toMatrix_persistentHypergraphLaplacian {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] (P : PersistenceHypergraph V) {a b : ℝ} (hab : a ≤ b) (p : ℕ)
    (b₀ : OrthonormalBasis ι₀ ℝ (persistentHypergraphDomain P hab p))
    (b₁ : OrthonormalBasis ι₁ ℝ ((hypergraphHilbertComplex (P a)).chain p))
    (b₂ : OrthonormalBasis ι₂ ℝ ((hypergraphHilbertComplex (P a)).PrevChain p)) :
    (persistentHypergraphLaplacian P hab p).toLinearMap.toMatrix b₁.toBasis b₁.toBasis =
      (leftBoundaryMatrix (persistentHypergraphBoundary P hab p) b₀ b₁)ᵀ *
          leftBoundaryMatrix (persistentHypergraphBoundary P hab p) b₀ b₁ +
        leftBoundaryMatrix ((hypergraphHilbertComplex (P a)).outBoundary p) b₁ b₂ *
          (leftBoundaryMatrix ((hypergraphHilbertComplex (P a)).outBoundary p) b₁ b₂)ᵀ :=
  toMatrix_persistentLaplacian (P.inclusionChainHom hab) p b₀ b₁ b₂

/-! #### Isometric chain equivalence for undirected hyperdigraphs and persistence filtrations -/

/-- Degree-`p` linear isometric equivalence between `(hyperdigraphHilbertComplex H).chain p` and
`(hypergraphHilbertComplex (reducedHypergraph H)).chain p` for an undirected hyperdigraph `H`. -/
def undirectedHyperdigraphHilbertChainEquiv {H : Hyperdigraph V} (hH : H.IsUndirected) (p : ℕ) :
    (hyperdigraphHilbertComplex H).chain p ≃ₗᵢ[ℝ]
      (hypergraphHilbertComplex (reducedHypergraph H)).chain p where
  toLinearEquiv := (hyperdigraphRealToInfChainEquiv H p).trans
    ((undirectedHyperdigraphInfEquiv hH ℝ p).trans
      (hypergraphRealToInfChainEquiv (reducedHypergraph H) p).symm)
  norm_map' x := by
    classical
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    let u : hyperdigraphInfSubmodule H ℝ p := hyperdigraphRealToInfChainEquiv H p x
    let v : hypergraphInfSubmodule (reducedHypergraph H) ℝ p :=
      undirectedHyperdigraphInfEquiv hH ℝ p u
    let y := (hypergraphRealToInfChainEquiv (reducedHypergraph H) p).symm v
    change ‖y.1‖ ^ 2 = ‖x.1‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [Real.norm_eq_abs, sq_abs]
    have hu_mem : u.1 ∈ hyperdigraphChainSubmodule H ℝ p := hyperdigraphInfSubmodule_le H ℝ p u.2
    have hv_val : v.1 = seqProjChainMap V ℝ p u.1 := by
      rw [show v = undirectedHyperdigraphInfEquiv hH ℝ p u from rfl,
        undirectedHyperdigraphInfEquiv_apply, coe_hyperdigraphProjInfMap]
    have huv : cellToSeqChain V ℝ p v.1 = u.1 :=
      hv_val ▸ cellToSeqChain_seqProjChainMap_eq_of_isUndirected hH ℝ p hu_mem
    have hinj : Function.Injective
        (fun c : AmbientHyperedge V p ↦ ((1 : Equiv.Perm (Fin (p + 1))), c)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    have hcoord_one : ∀ c : AmbientHyperedge V p, x.1 (1, c) = y.1 c := fun c ↦ by
      have h1 : x.1 (1, c) = u.1 (1, c) :=
        (finsuppEquivEuclideanSpace_symm_apply (DirectedHyperedge V p) x.1 (1, c)).symm
      have h2 : y.1 c = v.1 c := finsuppEquivEuclideanSpace_apply (AmbientHyperedge V p) v.1 c
      have h3 : (cellToSeqChain V ℝ p v.1) (1, c) = v.1 c := by
        rw [cellToSeqChain_def, Finsupp.lmapDomain_apply]
        exact Finsupp.mapDomain_apply_of_injective hinj v.1 c
      rw [h1, h2, ← huv, h3]
    have hcoord_ne : ∀ σ c, σ ≠ (1 : Equiv.Perm (Fin (p + 1))) → x.1 (σ, c) = 0 :=
      fun σ c hσ ↦ by
        have h1 : x.1 (σ, c) = u.1 (σ, c) :=
          (finsuppEquivEuclideanSpace_symm_apply (DirectedHyperedge V p) x.1 (σ, c)).symm
        rw [h1]; by_contra hne
        exact hσ (hH ((mem_hyperdigraphChainSubmodule_iff H ℝ p).mp hu_mem (σ, c)
          (Finsupp.mem_support_iff.mpr hne)))
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Equiv.Perm (Fin (p + 1)))
      (fun σ _ hσ ↦ Finset.sum_eq_zero fun c _ ↦ by rw [hcoord_ne σ c hσ, sq, mul_zero])
      (fun h1 ↦ absurd (Finset.mem_univ _) h1)]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hcoord_one c]

/-- `undirectedHyperdigraphHilbertChainEquiv` intertwines the Hilbert chain differentials. -/
theorem undirectedHyperdigraphHilbertChainEquiv_d {H : Hyperdigraph V} (hH : H.IsUndirected)
    (p : ℕ) (x : (hyperdigraphHilbertComplex H).chain (p + 1)) :
    undirectedHyperdigraphHilbertChainEquiv hH p ((hyperdigraphHilbertComplex H).d p x) =
      (hypergraphHilbertComplex (reducedHypergraph H)).d p
        (undirectedHyperdigraphHilbertChainEquiv hH (p + 1) x) := by
  apply (hypergraphRealToInfChainEquiv (reducedHypergraph H) p).injective; apply Subtype.ext
  let u₁ : hyperdigraphInfSubmodule H ℝ (p + 1) := hyperdigraphRealToInfChainEquiv H (p + 1) x
  let u₀ : hyperdigraphInfSubmodule H ℝ p :=
    hyperdigraphRealToInfChainEquiv H p ((hyperdigraphHilbertComplex H).d p x)
  have hu₀ : u₀.1 = seqBoundary V ℝ p u₁.1 := by
    change (hyperdigraphRealToInfChainEquiv H p ((hyperdigraphHilbertComplex H).d p x)).1 = _
    rw [hyperdigraphRealToInfChainEquiv_d, coe_infBoundary]
  have hsymm₀ := (hypergraphRealToInfChainEquiv (reducedHypergraph H) p).apply_symm_apply
    (undirectedHyperdigraphInfEquiv hH ℝ p u₀)
  have hsymm₁ := (hypergraphRealToInfChainEquiv (reducedHypergraph H) (p + 1)).apply_symm_apply
    (undirectedHyperdigraphInfEquiv hH ℝ (p + 1) u₁)
  rw [hypergraphRealToInfChainEquiv_d, coe_infBoundary]
  change (hypergraphRealToInfChainEquiv (reducedHypergraph H) p
      ((hypergraphRealToInfChainEquiv (reducedHypergraph H) p).symm
        (undirectedHyperdigraphInfEquiv hH ℝ p u₀))).1 =
    TauCeti.OrderedSimplicialChain.boundary ℝ p
      (hypergraphRealToInfChainEquiv (reducedHypergraph H) (p + 1)
        ((hypergraphRealToInfChainEquiv (reducedHypergraph H) (p + 1)).symm
          (undirectedHyperdigraphInfEquiv hH ℝ (p + 1) u₁))).1
  rw [hsymm₀, hsymm₁, undirectedHyperdigraphInfEquiv_apply, undirectedHyperdigraphInfEquiv_apply,
    coe_hyperdigraphProjInfMap, coe_hyperdigraphProjInfMap, hu₀]
  exact (LinearMap.congr_fun (boundary_comp_seqProjChainMap V ℝ p) u₁.1).symm

/-- Isometric chain homomorphism from an undirected hyperdigraph `H` to `reducedHypergraph H`. -/
def undirectedHyperdigraphChainIso {H : Hyperdigraph V} (hH : H.IsUndirected) :
    IsometricChainHom (hyperdigraphHilbertComplex H)
      (hypergraphHilbertComplex (reducedHypergraph H)) where
  map p := (undirectedHyperdigraphHilbertChainEquiv hH p).toLinearIsometry
  comm p := ContinuousLinearMap.ext fun x ↦
    (undirectedHyperdigraphHilbertChainEquiv_d hH p x).symm

/-- `undirectedHyperdigraphHilbertChainEquiv` intertwines filtration chain inclusions. -/
theorem undirectedHyperdigraphHilbertChainEquiv_inclusionChainHom {P : PersistenceHyperdigraph V}
    (hP : P.IsUndirected) {a b : ℝ} (hab : a ≤ b) (p : ℕ)
    (x : (hyperdigraphHilbertComplex (P a)).chain p) :
    undirectedHyperdigraphHilbertChainEquiv (hP b) p ((P.inclusionChainHom hab).map p x) =
      (P.toPersistenceHypergraph.inclusionChainHom hab).map p
        (undirectedHyperdigraphHilbertChainEquiv (hP a) p x) := by
  apply Subtype.ext
  let ua : hyperdigraphInfSubmodule (P a) ℝ p := hyperdigraphRealToInfChainEquiv (P a) p x
  let ub : hyperdigraphInfSubmodule (P b) ℝ p :=
    hyperdigraphRealToInfChainEquiv (P b) p ((P.inclusionChainHom hab).map p x)
  have hub : ub.1 = ua.1 := rfl
  change finsuppEquivEuclideanSpace (AmbientHyperedge V p)
      (undirectedHyperdigraphInfEquiv (hP b) ℝ p ub).1 =
    finsuppEquivEuclideanSpace (AmbientHyperedge V p)
      (undirectedHyperdigraphInfEquiv (hP a) ℝ p ua).1
  rw [undirectedHyperdigraphInfEquiv_apply, undirectedHyperdigraphInfEquiv_apply,
    coe_hyperdigraphProjInfMap, coe_hyperdigraphProjInfMap, hub]

private theorem linearIsometryEquiv_adjoint_intertwine {U W U' W' : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']
    (eU : U ≃ₗᵢ[ℝ] U') (eW : W ≃ₗᵢ[ℝ] W') (T : U →L[ℝ] W) (T' : U' →L[ℝ] W')
    (hcomm : ∀ u, eW (T u) = T' (eU u)) (w : W) :
    eU (ContinuousLinearMap.adjoint T w) = ContinuousLinearMap.adjoint T' (eW w) := by
  apply ext_inner_right ℝ; intro u'
  rw [← eU.apply_symm_apply u', eU.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    ← eW.inner_map_map, hcomm, eU.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Linear isometric equivalence between persistent domains induced by degreewise chain
isometries. -/
def persistentDomainIso {A B A' B' : FiniteHilbertComplex} (j : IsometricChainHom A B)
    (j' : IsometricChainHom A' B') (eA : ∀ n, A.chain n ≃ₗᵢ[ℝ] A'.chain n)
    (eB : ∀ n, B.chain n ≃ₗᵢ[ℝ] B'.chain n) (hdB : ∀ n x, eB n (B.d n x) = B'.d n (eB (n + 1) x))
    (hj : ∀ n x, eB n (j.map n x) = j'.map n (eA n x)) (p : ℕ) :
    persistentDomain j p ≃ₗᵢ[ℝ] persistentDomain j' p where
  toFun x := ⟨eB (p + 1) x.1, by
    rw [mem_persistentDomain_iff, ← hdB p x.1, LinearMap.mem_range]
    obtain ⟨u, hu⟩ := (mem_persistentDomain_iff j p).mp x.2
    exact ⟨eA p u, (hj p u).symm.trans (congrArg (eB p) hu)⟩⟩
  invFun y := ⟨(eB (p + 1)).symm y.1, by
    rw [mem_persistentDomain_iff, LinearMap.mem_range]
    obtain ⟨u', hu'⟩ := (mem_persistentDomain_iff j' p).mp y.2
    refine ⟨(eA p).symm u', (eB p).injective ?_⟩
    rw [LinearIsometry.coe_toLinearMap, hj p, (eA p).apply_symm_apply, hdB p,
      (eB (p + 1)).apply_symm_apply]; exact hu'⟩
  left_inv x := Subtype.ext ((eB (p + 1)).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((eB (p + 1)).apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add (eB (p + 1)) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (eB (p + 1)) _ _)
  norm_map' x := (eB (p + 1)).norm_map x.1

private theorem persistentBoundary_intertwine {A B A' B' : FiniteHilbertComplex}
    (j : IsometricChainHom A B) (j' : IsometricChainHom A' B')
    (eA : ∀ n, A.chain n ≃ₗᵢ[ℝ] A'.chain n) (eB : ∀ n, B.chain n ≃ₗᵢ[ℝ] B'.chain n)
    (hdB : ∀ n x, eB n (B.d n x) = B'.d n (eB (n + 1) x))
    (hj : ∀ n x, eB n (j.map n x) = j'.map n (eA n x)) (p : ℕ) (x : persistentDomain j p) :
    eA p (persistentBoundary j p x) =
      persistentBoundary j' p (persistentDomainIso j j' eA eB hdB hj p x) :=
  (j'.map p).injective <| by
    rw [← hj p, map_persistentBoundary, map_persistentBoundary]; exact hdB p x.1

private theorem persistentLaplacian_intertwine {A B A' B' : FiniteHilbertComplex}
    (j : IsometricChainHom A B) (j' : IsometricChainHom A' B')
    (eA : ∀ n, A.chain n ≃ₗᵢ[ℝ] A'.chain n) (eB : ∀ n, B.chain n ≃ₗᵢ[ℝ] B'.chain n)
    (hdA : ∀ n x, eA n (A.d n x) = A'.d n (eA (n + 1) x))
    (hdB : ∀ n x, eB n (B.d n x) = B'.d n (eB (n + 1) x))
    (hj : ∀ n x, eB n (j.map n x) = j'.map n (eA n x)) (p : ℕ) (x : A.chain p) :
    eA p (persistentLaplacian j p x) = persistentLaplacian j' p (eA p x) := by
  cases p with
  | zero =>
    rw [persistentLaplacian_zero, persistentLaplacian_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, persistentBoundary_intertwine j j' eA eB hdB hj 0]
    exact congrArg _ (linearIsometryEquiv_adjoint_intertwine
      (persistentDomainIso j j' eA eB hdB hj 0) (eA 0) (persistentBoundary j 0)
      (persistentBoundary j' 0) (persistentBoundary_intertwine j j' eA eB hdB hj 0) x)
  | succ m =>
    rw [persistentLaplacian_succ, persistentLaplacian_succ, add_apply, add_apply, map_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    congr 1
    · rw [persistentBoundary_intertwine j j' eA eB hdB hj (m + 1)]
      exact congrArg _ (linearIsometryEquiv_adjoint_intertwine
        (persistentDomainIso j j' eA eB hdB hj (m + 1)) (eA (m + 1))
        (persistentBoundary j (m + 1)) (persistentBoundary j' (m + 1))
        (persistentBoundary_intertwine j j' eA eB hdB hj (m + 1)) x)
    · rw [linearIsometryEquiv_adjoint_intertwine (eA (m + 1)) (eA m) (A.d m) (A'.d m) (hdA m)
        (A.d m x), hdA m x]

/-- Linear isometric equivalence between two submodules intertwined by `e : E ≃ₗᵢ[ℝ] E'`. -/
def submoduleLinearIsometryEquiv {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E') (S : Submodule ℝ E)
    (S' : Submodule ℝ E') (hS : ∀ x, x ∈ S ↔ e x ∈ S') : S ≃ₗᵢ[ℝ] S' where
  toFun x := ⟨e x.1, (hS x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (hS _).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  norm_map' x := e.norm_map x.1

section UndirectedReduction
variable {P : PersistenceHyperdigraph V} (hP : P.IsUndirected) {a b : ℝ} (hab : a ≤ b) (p : ℕ)

/-- Linear isometric equivalence between `persistentHyperdigraphDomain P hab p` and
`persistentHypergraphDomain P.toPersistenceHypergraph hab p` for an undirected `P`. -/
def undirectedPersistentDomainEquiv :
    persistentHyperdigraphDomain P hab p ≃ₗᵢ[ℝ]
      persistentHypergraphDomain P.toPersistenceHypergraph hab p :=
  persistentDomainIso (P.inclusionChainHom hab) (P.toPersistenceHypergraph.inclusionChainHom hab)
    (undirectedHyperdigraphHilbertChainEquiv (hP a))
    (undirectedHyperdigraphHilbertChainEquiv (hP b))
    (undirectedHyperdigraphHilbertChainEquiv_d (hP b))
    (undirectedHyperdigraphHilbertChainEquiv_inclusionChainHom hP hab) p

/-- `undirectedHyperdigraphHilbertChainEquiv` intertwines `persistentHyperdigraphBoundary` and
`persistentHypergraphBoundary` for an undirected persistence hyperdigraph `P`. -/
theorem undirectedHyperdigraphHilbertChainEquiv_persistentBoundary
    (x : persistentHyperdigraphDomain P hab p) :
    undirectedHyperdigraphHilbertChainEquiv (hP a) p (persistentHyperdigraphBoundary P hab p x) =
      persistentHypergraphBoundary P.toPersistenceHypergraph hab p
        (undirectedPersistentDomainEquiv hP hab p x) :=
  persistentBoundary_intertwine (P.inclusionChainHom hab)
    (P.toPersistenceHypergraph.inclusionChainHom hab)
    (undirectedHyperdigraphHilbertChainEquiv (hP a))
    (undirectedHyperdigraphHilbertChainEquiv (hP b))
    (undirectedHyperdigraphHilbertChainEquiv_d (hP b))
    (undirectedHyperdigraphHilbertChainEquiv_inclusionChainHom hP hab) p x

/-- `undirectedHyperdigraphHilbertChainEquiv` intertwines `persistentHyperdigraphLaplacian` and
`persistentHypergraphLaplacian` for any undirected persistence hyperdigraph `P`. -/
theorem undirectedHyperdigraphHilbertChainEquiv_persistentLaplacian
    (x : (hyperdigraphHilbertComplex (P a)).chain p) :
    undirectedHyperdigraphHilbertChainEquiv (hP a) p
        (persistentHyperdigraphLaplacian P hab p x) =
      persistentHypergraphLaplacian P.toPersistenceHypergraph hab p
        (undirectedHyperdigraphHilbertChainEquiv (hP a) p x) :=
  persistentLaplacian_intertwine (P.inclusionChainHom hab)
    (P.toPersistenceHypergraph.inclusionChainHom hab)
    (undirectedHyperdigraphHilbertChainEquiv (hP a))
    (undirectedHyperdigraphHilbertChainEquiv (hP b))
    (undirectedHyperdigraphHilbertChainEquiv_d (hP a))
    (undirectedHyperdigraphHilbertChainEquiv_d (hP b))
    (undirectedHyperdigraphHilbertChainEquiv_inclusionChainHom hP hab) p x

/-- Linear isometric equivalence between the kernels of `persistentHyperdigraphLaplacian` and
`persistentHypergraphLaplacian` for an undirected persistence hyperdigraph `P`. -/
def undirectedKerPersistentLaplacianEquiv :
    LinearMap.ker (persistentHyperdigraphLaplacian P hab p).toLinearMap ≃ₗᵢ[ℝ]
      LinearMap.ker
        (persistentHypergraphLaplacian P.toPersistenceHypergraph hab p).toLinearMap :=
  submoduleLinearIsometryEquiv (undirectedHyperdigraphHilbertChainEquiv (hP a) p) _ _ fun x ↦ by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ← undirectedHyperdigraphHilbertChainEquiv_persistentLaplacian hP hab p x,
      EmbeddingLike.map_eq_zero_iff]

/-- Ascending eigenvalues of `persistentHyperdigraphLaplacian` match those of
`persistentHypergraphLaplacian` for an undirected persistence hyperdigraph `P`. -/
theorem ascEigenvalue_persistentHyperdigraphLaplacian_eq_reduced_of_isUndirected
    (k : Fin (Module.finrank ℝ ((hyperdigraphHilbertComplex (P a)).chain p))) :
    ascEigenvalue (persistentHyperdigraphLaplacian P hab p)
        (isSymmetric_persistentHyperdigraphLaplacian P hab p) k =
      ascEigenvalue (persistentHypergraphLaplacian P.toPersistenceHypergraph hab p)
        (isSymmetric_persistentHypergraphLaplacian P.toPersistenceHypergraph hab p)
        (k.cast (undirectedHyperdigraphHilbertChainEquiv (hP a) p).toLinearEquiv.finrank_eq) := by
  let e : (hyperdigraphHilbertComplex (P a)).chain p ≃ₗ[ℝ]
      (hypergraphHilbertComplex (P.toPersistenceHypergraph a)).chain p :=
    (undirectedHyperdigraphHilbertChainEquiv (hP a) p).toLinearEquiv
  let T := (persistentHyperdigraphLaplacian P hab p).toLinearMap
  let T' := (persistentHypergraphLaplacian P.toPersistenceHypergraph hab p).toLinearMap
  have hconj : T' = e.conj T := LinearMap.ext fun y ↦ by
    change persistentHypergraphLaplacian P.toPersistenceHypergraph hab p y =
      undirectedHyperdigraphHilbertChainEquiv (hP a) p
        (persistentHyperdigraphLaplacian P hab p (e.symm y))
    rw [undirectedHyperdigraphHilbertChainEquiv_persistentLaplacian hP hab p (e.symm y)]
    exact congrArg _ (e.apply_symm_apply y).symm
  have hchar : T.charpoly = T'.charpoly := by rw [hconj, LinearEquiv.charpoly_conj]
  have heig := (LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff
    (isSymmetric_persistentHyperdigraphLaplacian P hab p) rfl
    (isSymmetric_persistentHypergraphLaplacian P.toPersistenceHypergraph hab p)
    e.finrank_eq.symm).mpr hchar
  have hcast : ∀ {m : ℕ} (hm : m =
        Module.finrank ℝ ((hypergraphHilbertComplex (P.toPersistenceHypergraph a)).chain p))
      (i : Fin m),
      (isSymmetric_persistentHypergraphLaplacian P.toPersistenceHypergraph hab p).eigenvalues
        hm.symm i.rev =
      (isSymmetric_persistentHypergraphLaplacian P.toPersistenceHypergraph hab p).eigenvalues
        rfl (i.cast hm).rev := fun hm i ↦ by cases hm; rfl
  rw [ascEigenvalue_def, ascEigenvalue_def, congrFun heig k.rev, hcast e.finrank_eq]

/-- `undirectedHyperdigraphHilbertChainEquiv` preserves membership in `harmonicSubspace`. -/
theorem undirected_mem_harmonicSubspace_iff (t : ℝ)
    (z : (hyperdigraphHilbertComplex (P t)).chain p) :
    z ∈ (hyperdigraphHilbertComplex (P t)).harmonicSubspace p ↔
      undirectedHyperdigraphHilbertChainEquiv (hP t) p z ∈
        (hypergraphHilbertComplex (P.toPersistenceHypergraph t)).harmonicSubspace p := by
  simp only [FiniteHilbertComplex.mem_harmonicSubspace_iff,
    FiniteHilbertComplex.hodgeLaplacian_def]
  have h := undirectedHyperdigraphHilbertChainEquiv_persistentLaplacian hP (le_refl t) p z
  have hid : P.toPersistenceHypergraph.inclusionChainHom (le_refl t) =
      IsometricChainHom.id _ := by ext n x; rfl
  rw [persistentHyperdigraphLaplacian_def, P.inclusionChainHom_refl,
    persistentHypergraphLaplacian, hid] at h
  rw [← (undirectedHyperdigraphHilbertChainEquiv (hP t) p).map_eq_zero_iff, h]

/-- Linear isometric equivalence between `persistentHyperdigraphHarmonicSpace P hab p` and
`persistentHypergraphHarmonicSpace P.toPersistenceHypergraph hab p` for an undirected `P`. -/
def undirectedPersistentHarmonicSpaceEquiv :
    persistentHyperdigraphHarmonicSpace P hab p ≃ₗᵢ[ℝ]
      persistentHypergraphHarmonicSpace P.toPersistenceHypergraph hab p := by
  let ea := undirectedHyperdigraphHilbertChainEquiv (hP a) p
  let eb := undirectedHyperdigraphHilbertChainEquiv (hP b) p
  let eH := submoduleLinearIsometryEquiv eb (hyperdigraphHarmonicSpace (P b) p)
    ((hypergraphHilbertComplex (P.toPersistenceHypergraph b)).harmonicSubspace p)
    (undirected_mem_harmonicSubspace_iff hP p b)
  refine submoduleLinearIsometryEquiv eH _ _ fun h' ↦ ?_
  have hprojB : ∀ y, eb ((hyperdigraphHilbertComplex (P b)).harmonicProjection p y) =
      (hypergraphHilbertComplex (P.toPersistenceHypergraph b)).harmonicProjection p (eb y) := by
    intro y
    let S := (hyperdigraphHilbertComplex (P b)).harmonicSubspace p
    let S' := (hypergraphHilbertComplex (P.toPersistenceHypergraph b)).harmonicSubspace p
    change eb (S.starProjection y) = S'.starProjection (eb y)
    have hmem : eb (S.starProjection y) ∈ S' :=
      (undirected_mem_harmonicSubspace_iff hP p b _).mp (Submodule.starProjection_apply_mem S y)
    have horth : eb (y - S.starProjection y) ∈ S'ᗮ := by
      rw [Submodule.mem_orthogonal']; intro u' hu'
      have hu := (undirected_mem_harmonicSubspace_iff hP p b (eb.symm u')).mpr
        (by rw [eb.apply_symm_apply]; exact hu')
      rw [← eb.apply_symm_apply u', eb.inner_map_map]
      exact (Submodule.mem_orthogonal' S _).mp
        (Submodule.sub_starProjection_mem_orthogonal y) _ hu
    have hker : S'.starProjection (eb (y - S.starProjection y)) = 0 :=
      LinearMap.mem_ker.mp (S'.ker_starProjection.symm ▸ horth)
    rw [show eb y = eb (S.starProjection y) + eb (y - S.starProjection y) by
      rw [← map_add, add_sub_cancel], map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
      hker, add_zero]
  rw [mem_persistentHyperdigraphHarmonicSpace_iff, persistentHypergraphHarmonicSpace,
    mem_persistentHarmonicSpace_iff]
  refine ⟨fun ⟨h, hh, heq⟩ ↦ ⟨ea h, (undirected_mem_harmonicSubspace_iff hP p a h).mp hh, ?_⟩,
    fun ⟨h₁, hh₁, heq₁⟩ ↦ ⟨ea.symm h₁, (undirected_mem_harmonicSubspace_iff hP p a _).mpr
      (by rw [ea.apply_symm_apply]; exact hh₁), eb.injective ?_⟩⟩
  · rw [← undirectedHyperdigraphHilbertChainEquiv_inclusionChainHom hP hab p h, ← hprojB]
    exact congrArg eb heq
  · rw [hprojB, undirectedHyperdigraphHilbertChainEquiv_inclusionChainHom hP hab p,
      ea.apply_symm_apply]; exact heq₁
end UndirectedReduction
end FiniteHypergraphPersistence
end PersistentHypergraphAndUndirectedReduction
end Papers.arxiv_2304_00345
