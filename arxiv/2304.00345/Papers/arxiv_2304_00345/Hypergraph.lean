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

public import PaperLib.AlgebraicTopology.PersistentLaplacian.InfimumComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.Combinatorics.Hypergraph.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Topological Hypergraphs, Embedded Homology, and Functoriality

This module formalizes topological hypergraphs, infimum chain complexes, embedded hypergraph
homology, Betti numbers, coincidence with simplicial homology, and functoriality of embedded
homology under hypergraph morphisms under standard Lean axioms.

## Main declarations

- `AmbientHyperedge`, `ambientHyperedgeOfFinset`, `completeHypergraph`, `hypergraphEdgeSet`,
  `hypergraphChainSubmodule`: ambient ordered simplicial chains and hypergraph chain submodules.
- `hypergraphInfSubmodule`, `hypergraphInfChainComplex`, `HypergraphEmbeddedHomology`,
  `hypergraphHomologyEquiv`, `hypergraphBetti`: infimum complex, embedded homology, and Betti
  numbers.
- `simplicialComplexToHypergraph`, `hasNonemptyEdges_simplicialComplexToHypergraph`,
  `hypergraphInfSubmodule_simplicialComplexToHypergraph_eq`, `simplicialHypergraphHomologyEquiv`:
  coincidence of embedded hypergraph homology with simplicial homology.
- `HypergraphHom`, `hypergraphHomologyMap`, `hypergraphHomologyMap_id`,
  `hypergraphHomologyMap_comp`: hypergraph morphisms and functoriality of embedded homology.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00345

open CategoryTheory

open scoped Hypergraph

/-! ### 1. Complete hypergraphs and ambient chain submodules -/

section AmbientChains

/-- An ambient `p`-hyperedge of `V`, represented as a `p`-cell of the complete abstract
simplicial complex on `V`. -/
abbrev AmbientHyperedge (V : Type*) (p : ℕ) :=
  AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) p

/-- Construct an `AmbientHyperedge V p` from a finite subset `s : Finset V` of cardinality
`p + 1`. -/
def ambientHyperedgeOfFinset {V : Type*} {p : ℕ} (s : Finset V)
    (hs : s.card = p + 1) : AmbientHyperedge V p :=
  ⟨⟨s, (TauCeti.AbstractSimplicialComplex.mem_top_iff).mpr
    (Finset.card_pos.mp (by omega))⟩, hs⟩

/-- Underlying `Finset V` of `ambientHyperedgeOfFinset s hs`. -/
@[simp, grind =]
theorem ambientHyperedgeOfFinset_val {V : Type*} {p : ℕ} (s : Finset V)
    (hs : s.card = p + 1) : (ambientHyperedgeOfFinset s hs).1.1 = s :=
  rfl

/-- The complete hypergraph on `V`, with vertex set `Set.univ` and every subset of `V` as a
hyperedge. -/
def completeHypergraph (V : Type*) : Hypergraph V :=
  Hypergraph.completeOn Set.univ

/-- Definitional unfolding of `completeHypergraph`. -/
theorem completeHypergraph_def (V : Type*) :
    completeHypergraph V = Hypergraph.completeOn Set.univ :=
  rfl

/-- Every hypergraph on `V` is a subhypergraph of `completeHypergraph V`. -/
theorem isSubhypergraph_completeHypergraph {V : Type*} (H : Hypergraph V) :
    H.IsSubhypergraph (completeHypergraph V) := by
  rw [Hypergraph.isSubhypergraph_iff, completeHypergraph_def]
  refine ⟨Set.subset_univ _, fun e _ ↦ ?_⟩
  rw [Hypergraph.mem_completeOn]
  exact Set.subset_univ e

section Unordered

variable {V : Type*}

/-- The set of `p`-hyperedges of `H` viewed inside `AmbientHyperedge V p`. -/
def hypergraphEdgeSet (H : Hypergraph V) (p : ℕ) : Set (AmbientHyperedge V p) :=
  {c | (c.1.1 : Set V) ∈ E(H)}

/-- Definitional unfolding of `hypergraphEdgeSet`. -/
theorem hypergraphEdgeSet_def (H : Hypergraph V) (p : ℕ) :
    hypergraphEdgeSet H p = {c | (c.1.1 : Set V) ∈ E(H)} :=
  rfl

/-- Membership characterization for `hypergraphEdgeSet H p`. -/
@[simp, grind =]
theorem mem_hypergraphEdgeSet_iff (H : Hypergraph V) (p : ℕ) {c : AmbientHyperedge V p} :
    c ∈ hypergraphEdgeSet H p ↔ (c.1.1 : Set V) ∈ E(H) :=
  Iff.rfl

/-- Every ambient `p`-cell belongs to `hypergraphEdgeSet (completeHypergraph V) p`. -/
@[simp]
theorem hypergraphEdgeSet_completeHypergraph (p : ℕ) :
    hypergraphEdgeSet (completeHypergraph V) p = Set.univ := by
  ext c
  rw [iff_true_intro (Set.mem_univ c), iff_true, mem_hypergraphEdgeSet_iff,
    completeHypergraph_def, Hypergraph.mem_completeOn]
  exact Set.subset_univ _

/-- Subhypergraph inclusion induces inclusion of `p`-hyperedge sets. -/
theorem hypergraphEdgeSet_mono {H₁ H₂ : Hypergraph V} (h : H₁.IsSubhypergraph H₂) (p : ℕ) :
    hypergraphEdgeSet H₁ p ⊆ hypergraphEdgeSet H₂ p := by
  intro c hc
  rw [mem_hypergraphEdgeSet_iff] at hc ⊢
  exact ((Hypergraph.isSubhypergraph_iff).mp h).2 hc

/-- The `R`-submodule `C_p(H; R)` of ambient ordered simplicial `p`-chains generated by the
`p`-hyperedges of `H`. -/
def hypergraphChainSubmodule (H : Hypergraph V) (R : Type*) [Ring R] (p : ℕ) :
    Submodule R (TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p) :=
  AlgebraicTopology.subsetSpan R (hypergraphEdgeSet H) p

/-- Definitional unfolding of `hypergraphChainSubmodule`. -/
theorem hypergraphChainSubmodule_def (H : Hypergraph V) (R : Type*) [Ring R] (p : ℕ) :
    hypergraphChainSubmodule H R p = AlgebraicTopology.subsetSpan R (hypergraphEdgeSet H) p :=
  rfl

/-- An ambient `p`-chain lies in `hypergraphChainSubmodule H R p` iff every `p`-cell in its
support is a `p`-hyperedge of `H`. -/
@[simp, grind =]
theorem mem_hypergraphChainSubmodule_iff (H : Hypergraph V) (R : Type*) [Ring R] (p : ℕ)
    {x : TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p} :
    x ∈ hypergraphChainSubmodule H R p ↔ ∀ c ∈ x.support, (c.1.1 : Set V) ∈ E(H) := by
  rw [hypergraphChainSubmodule_def, AlgebraicTopology.mem_subsetSpan_iff]
  simp only [mem_hypergraphEdgeSet_iff]

/-- For the complete hypergraph, `hypergraphChainSubmodule (completeHypergraph V) R p = ⊤`. -/
@[simp]
theorem hypergraphChainSubmodule_completeHypergraph (R : Type*) [Ring R] (p : ℕ) :
    hypergraphChainSubmodule (completeHypergraph V) R p = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_hypergraphChainSubmodule_iff]
  intro c _
  rw [completeHypergraph_def, Hypergraph.mem_completeOn]
  exact Set.subset_univ _

/-- Subhypergraph inclusion induces inclusion of chain submodules. -/
theorem hypergraphChainSubmodule_mono {H₁ H₂ : Hypergraph V} (h : H₁.IsSubhypergraph H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    hypergraphChainSubmodule H₁ R p ≤ hypergraphChainSubmodule H₂ R p :=
  AlgebraicTopology.subsetSpan_mono R (hypergraphEdgeSet_mono h p)

end Unordered

end AmbientChains

/-! ### 2. Infimum chain complex, embedded homology, and Betti numbers -/

section EmbeddedHomology

variable {V : Type*} [LinearOrder V]

/-- The degree-`p` infimum submodule `Inf_p(H; R)` of `H` inside the ambient ordered simplicial
chain complex on `V`. -/
def hypergraphInfSubmodule (H : Hypergraph V) (R : Type*) [Ring R] (p : ℕ) :
    Submodule R (TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p) :=
  AlgebraicTopology.infSubmodule (hypergraphChainSubmodule H R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n) p

/-- Definitional unfolding of `hypergraphInfSubmodule`. -/
theorem hypergraphInfSubmodule_def (H : Hypergraph V) (R : Type*) [Ring R] (p : ℕ) :
    hypergraphInfSubmodule H R p =
      AlgebraicTopology.infSubmodule (hypergraphChainSubmodule H R)
        (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n) p :=
  rfl

/-- In degree `0`, `hypergraphInfSubmodule H R 0` coincides with `hypergraphChainSubmodule H R 0`.
-/
@[simp, grind =]
theorem mem_hypergraphInfSubmodule_zero (H : Hypergraph V) (R : Type*) [Ring R]
    {x : TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R 0} :
    x ∈ hypergraphInfSubmodule H R 0 ↔ x ∈ hypergraphChainSubmodule H R 0 :=
  Iff.rfl

/-- In degree `p + 1`, `x ∈ hypergraphInfSubmodule H R (p + 1)` iff `x` and `∂_p x` lie in the
hypergraph chain submodules. -/
@[simp, grind =]
theorem mem_hypergraphInfSubmodule_succ (H : Hypergraph V) (R : Type*) [Ring R] {p : ℕ}
    {x : TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R (p + 1)} :
    x ∈ hypergraphInfSubmodule H R (p + 1) ↔
      x ∈ hypergraphChainSubmodule H R (p + 1) ∧
        TauCeti.OrderedSimplicialChain.boundary R p x ∈ hypergraphChainSubmodule H R p :=
  Iff.rfl

/-- `hypergraphInfSubmodule H R p` is contained in `hypergraphChainSubmodule H R p`. -/
theorem hypergraphInfSubmodule_le (H : Hypergraph V) (R : Type*) [Ring R] (p : ℕ) :
    hypergraphInfSubmodule H R p ≤ hypergraphChainSubmodule H R p :=
  AlgebraicTopology.infSubmodule_le _ _ p

/-- Maximality of the infimum complex: every graded subcomplex contained in
`hypergraphChainSubmodule H R` is contained in `hypergraphInfSubmodule H R`. -/
theorem le_hypergraphInfSubmodule_of_subcomplex (H : Hypergraph V) (R : Type*) [Ring R]
    (S : ∀ n, Submodule R (TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R n))
    (hSH : ∀ n, S n ≤ hypergraphChainSubmodule H R n)
    (hSd : ∀ n {x}, x ∈ S (n + 1) → TauCeti.OrderedSimplicialChain.boundary R n x ∈ S n) (p : ℕ) :
    S p ≤ hypergraphInfSubmodule H R p :=
  AlgebraicTopology.le_infSubmodule_of_subcomplex _ _ S hSH hSd p

/-- Subhypergraph inclusion induces inclusion of infimum submodules. -/
theorem hypergraphInfSubmodule_mono {H₁ H₂ : Hypergraph V} (h : H₁.IsSubhypergraph H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    hypergraphInfSubmodule H₁ R p ≤ hypergraphInfSubmodule H₂ R p :=
  AlgebraicTopology.infSubmodule_mono _ (hypergraphChainSubmodule_mono h R) p

/-- For the complete hypergraph, `hypergraphInfSubmodule (completeHypergraph V) R p = ⊤`. -/
@[simp]
theorem hypergraphInfSubmodule_completeHypergraph (R : Type*) [Ring R] (p : ℕ) :
    hypergraphInfSubmodule (completeHypergraph V) R p = ⊤ := by
  rw [hypergraphInfSubmodule_def, AlgebraicTopology.infSubmodule_eq_of_closed]
  · exact hypergraphChainSubmodule_completeHypergraph R p
  · intro m x _
    rw [hypergraphChainSubmodule_completeHypergraph]
    exact Submodule.mem_top

/-- Categorical infimum chain complex `Inf_*(H; R)` of a hypergraph `H` over `R`. -/
def hypergraphInfChainComplex (H : Hypergraph V) (R : Type*) [Ring R] :
    ChainComplex (ModuleCat R) ℕ :=
  AlgebraicTopology.infChainComplex (hypergraphChainSubmodule H R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)

/-- Concrete embedded `p`-th homology module `H_p(H; R)` of a hypergraph `H`. -/
abbrev HypergraphEmbeddedHomology (H : Hypergraph V) (R : Type*) [Ring R] (p : ℕ) :=
  AlgebraicTopology.InfHomology (hypergraphChainSubmodule H R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n) p

/-- Canonical `R`-linear isomorphism between categorical homology of `hypergraphInfChainComplex H R`
and `HypergraphEmbeddedHomology H R p`. -/
def hypergraphHomologyEquiv (H : Hypergraph V) (R : Type*) [Ring R] (p : ℕ) :
    ((hypergraphInfChainComplex H R).homology p : Type _) ≃ₗ[R]
      HypergraphEmbeddedHomology H R p :=
  AlgebraicTopology.infChainComplexHomologyEquiv (hypergraphChainSubmodule H R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n) p

/-- The `p`-th embedded Betti number `β_p(H; K) = \dim_K H_p(H; K)` over a division ring `K`. -/
def hypergraphBetti (H : Hypergraph V) (K : Type*) [DivisionRing K] (p : ℕ) : ℕ :=
  Module.finrank K (HypergraphEmbeddedHomology H K p)

/-- Definitional unfolding of `hypergraphBetti`. -/
theorem hypergraphBetti_def (H : Hypergraph V) (K : Type*) [DivisionRing K] (p : ℕ) :
    hypergraphBetti H K p = Module.finrank K (HypergraphEmbeddedHomology H K p) :=
  rfl

/-- `hypergraphBetti H K p` equals the dimension of categorical homology of
`hypergraphInfChainComplex H K`. -/
theorem hypergraphBetti_eq_finrank_homology (H : Hypergraph V) (K : Type*) [DivisionRing K]
    (p : ℕ) :
    hypergraphBetti H K p = Module.finrank K ((hypergraphInfChainComplex H K).homology p) := by
  rw [hypergraphBetti_def]
  exact (hypergraphHomologyEquiv H K p).symm.finrank_eq

end EmbeddedHomology

/-! ### 3. Shared homology equivalence helper and simplicial complex coincidence -/

section HomologyHelper

/-- Build an `R`-linear homology equivalence from degreewise chain equivalences intertwining the
incoming differentials and outgoing boundary kernels. -/
def homologyEquivOfChainEquiv {R : Type*} [Ring R] {X₁ P₁ X₂ P₂ : ℕ → Type*}
    [∀ n, AddCommGroup (X₁ n)] [∀ n, Module R (X₁ n)]
    [∀ n, AddCommGroup (P₁ n)] [∀ n, Module R (P₁ n)]
    [∀ n, AddCommGroup (X₂ n)] [∀ n, Module R (X₂ n)]
    [∀ n, AddCommGroup (P₂ n)] [∀ n, Module R (P₂ n)]
    {d₁ : ∀ n, X₁ (n + 1) →ₗ[R] X₁ n} {out₁ : ∀ n, X₁ n →ₗ[R] P₁ n}
    {d₂ : ∀ n, X₂ (n + 1) →ₗ[R] X₂ n} {out₂ : ∀ n, X₂ n →ₗ[R] P₂ n}
    (e : ∀ n, X₁ n ≃ₗ[R] X₂ n)
    (hd : ∀ n x, e n (d₁ n x) = d₂ n (e (n + 1) x))
    (hout : ∀ n x, x ∈ LinearMap.ker (out₁ n) ↔ e n x ∈ LinearMap.ker (out₂ n)) (p : ℕ) :
    (LinearMap.ker (out₁ p) ⧸
        (LinearMap.range (d₁ p)).comap (LinearMap.ker (out₁ p)).subtype) ≃ₗ[R]
      (LinearMap.ker (out₂ p) ⧸
        (LinearMap.range (d₂ p)).comap (LinearMap.ker (out₂ p)).subtype) := by
  let fK : LinearMap.ker (out₁ p) ≃ₗ[R] LinearMap.ker (out₂ p) :=
    { toFun := fun x ↦ ⟨e p x.1, (hout p x.1).mp x.2⟩
      invFun := fun y ↦ ⟨(e p).symm y.1,
        (hout p ((e p).symm y.1)).mpr (by simpa only [LinearEquiv.apply_symm_apply] using y.2)⟩
      left_inv := fun x ↦ Subtype.ext ((e p).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((e p).apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (e p) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (e p) _ _) }
  refine Submodule.Quotient.equiv _ _ fK ?_
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
    Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk, fK]
  constructor
  · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
    refine ⟨e (p + 1) w, ?_⟩
    rw [← hd p w, hw]
    exact congrArg Subtype.val hxy
  · rintro ⟨u, hu⟩
    refine ⟨⟨(e p).symm y, (hout p _).mpr (by simpa using hy)⟩,
      ⟨(e (p + 1)).symm u, ?_⟩, Subtype.ext ((e p).apply_symm_apply y)⟩
    apply (e p).injective
    rw [hd p _, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hu]

end HomologyHelper

section SimplicialCoincidence

/-- View an `AbstractSimplicialComplex V` as a `Hypergraph V` with vertex set `Set.univ` and
hyperedges given by the faces of `K`. -/
def simplicialComplexToHypergraph {V : Type*} (K : AbstractSimplicialComplex V) :
    Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun σ : Finset V ↦ (σ : Set V)) '' K.faces
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `simplicialComplexToHypergraph K` is `Set.univ`. -/
@[simp]
theorem simplicialComplexToHypergraph_vertexSet {V : Type*} (K : AbstractSimplicialComplex V) :
    V(simplicialComplexToHypergraph K) = Set.univ :=
  rfl

/-- The hyperedge set of `simplicialComplexToHypergraph K`. -/
theorem simplicialComplexToHypergraph_edgeSet {V : Type*} (K : AbstractSimplicialComplex V) :
    E(simplicialComplexToHypergraph K) = (fun σ : Finset V ↦ (σ : Set V)) '' K.faces :=
  rfl

/-- A finite vertex subset belongs to `E(simplicialComplexToHypergraph K)` iff it is a
face of `K`. -/
@[simp, grind =]
theorem mem_simplicialComplexToHypergraph_edgeSet_iff {V : Type*} (K : AbstractSimplicialComplex V)
    {s : Finset V} :
    (s : Set V) ∈ E(simplicialComplexToHypergraph K) ↔ s ∈ K := by
  rw [simplicialComplexToHypergraph_edgeSet]
  exact ⟨fun ⟨σ, hσ, hcoe⟩ ↦ (Finset.coe_injective hcoe) ▸ hσ, fun hs ↦ ⟨s, hs, rfl⟩⟩

/-- Every hypergraph induced by an abstract simplicial complex has nonempty hyperedges. -/
theorem hasNonemptyEdges_simplicialComplexToHypergraph {V : Type*}
    (K : AbstractSimplicialComplex V) :
    (simplicialComplexToHypergraph K).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  rintro _ ⟨σ, hσ, rfl⟩
  exact (K.isRelLowerSet_faces hσ).1

/-- Canonical simplicial map from `K` into the complete simplicial complex `⊤`. -/
def simplicialTopInclusion {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex.symm ▸ le_top)

/-- Inclusion of `p`-cells of `K` into ambient `p`-hyperedges on `V`. -/
def realizationCellToAmbient {V : Type*} (K : AbstractSimplicialComplex V) (p : ℕ)
    (c : K.RealizationCell p) : AmbientHyperedge V p :=
  ⟨⟨c.1.1, (TauCeti.AbstractSimplicialComplex.mem_top_iff).mpr
    (Finset.card_pos.mp (by rw [c.2]; exact Nat.succ_pos p))⟩, c.2⟩

/-- `realizationCellToAmbient K p` is injective. -/
theorem realizationCellToAmbient_injective {V : Type*} (K : AbstractSimplicialComplex V) (p : ℕ) :
    Function.Injective (realizationCellToAmbient K p) :=
  fun _ _ h ↦ AbstractSimplicialComplex.RealizationCell.ext
    (congrArg (fun d : AmbientHyperedge V p ↦ d.1.1) h)

section Ordered

variable {V : Type*} [LinearOrder V]

/-- For an abstract simplicial complex `K`, the infimum submodule coincides with the hypergraph
chain submodule in every degree. -/
theorem hypergraphInfSubmodule_simplicialComplexToHypergraph_eq (K : AbstractSimplicialComplex V)
    (R : Type*) [Ring R] (p : ℕ) :
    hypergraphInfSubmodule (simplicialComplexToHypergraph K) R p =
      hypergraphChainSubmodule (simplicialComplexToHypergraph K) R p := by
  rw [hypergraphInfSubmodule_def]
  refine AlgebraicTopology.infSubmodule_eq_of_closed _ _ (fun m x hx ↦ ?_) p
  rw [hypergraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def] at hx ⊢
  refine Submodule.span_induction (p := fun y _ ↦
      TauCeti.OrderedSimplicialChain.boundary R m y ∈
        Submodule.span R ((fun a ↦ Finsupp.single a (1 : R)) ''
          hypergraphEdgeSet (simplicialComplexToHypergraph K) m))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hx
  rintro _ ⟨c, hc, rfl⟩
  rw [TauCeti.OrderedSimplicialChain.boundary_single]
  refine Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.face j, ?_, rfl⟩)
  rw [mem_hypergraphEdgeSet_iff, mem_simplicialComplexToHypergraph_edgeSet_iff] at hc ⊢
  exact (K.isRelLowerSet_faces hc).2 (c.face_val_subset j)
    (Finset.card_pos.mp (by rw [(c.face j).2]; exact Nat.succ_pos m))

/-- The ordered simplicial chain map induced by `simplicialTopInclusion K` acts by
`Finsupp.lmapDomain` along `realizationCellToAmbient K p`. -/
theorem orderedSimplicialChain_inclusion_eq_lmapDomain (K : AbstractSimplicialComplex V)
    (R : Type*) [Ring R] (p : ℕ) :
    TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p =
      Finsupp.lmapDomain R R (realizationCellToAmbient K p) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  have hstrict : StrictMonoOn (simplicialTopInclusion K) (↑c.1.1 : Set V) := by
    intro a _ b _ hab
    simpa [simplicialTopInclusion] using hab
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
  rw [TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn _ c hstrict,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1
  apply AbstractSimplicialComplex.RealizationCell.ext
  have h1 := congrArg Subtype.val (c.map_face (simplicialTopInclusion K) hstrict.injOn)
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1
  have hfn : ⇑(simplicialTopInclusion K) = (_root_.id : V → V) :=
    PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion _
  rw [h1, hfn, Finset.image_id]
  rfl

/-- Range characterization for `TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p`.
-/
theorem mem_range_orderedSimplicialChain_inclusion_iff (K : AbstractSimplicialComplex V)
    (R : Type*) [Ring R] (p : ℕ)
    (y : TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p) :
    y ∈ LinearMap.range (TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p) ↔
      y ∈ AlgebraicTopology.infSubmodule
        (hypergraphChainSubmodule (simplicialComplexToHypergraph K) R)
        (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n) p := by
  change _ ↔ y ∈ hypergraphInfSubmodule (simplicialComplexToHypergraph K) R p
  rw [hypergraphInfSubmodule_simplicialComplexToHypergraph_eq, hypergraphChainSubmodule_def,
    AlgebraicTopology.subsetSpan_def]
  constructor
  · rintro ⟨x, rfl⟩
    rw [orderedSimplicialChain_inclusion_eq_lmapDomain, Finsupp.lmapDomain_apply,
      ← AlgebraicTopology.subsetSpan_def, ← hypergraphChainSubmodule_def,
      mem_hypergraphChainSubmodule_iff]
    intro d hd
    have hrange : d ∈ Set.range (realizationCellToAmbient K p) := by
      by_contra hnr
      rw [Finsupp.mem_support_iff] at hd
      exact hd (Finsupp.mapDomain_of_notMem_range x d hnr)
    obtain ⟨c, rfl⟩ := hrange
    rw [mem_simplicialComplexToHypergraph_edgeSet_iff]
    exact c.1.2
  · intro hy
    refine Submodule.span_induction (p := fun z _ ↦
        z ∈ LinearMap.range (TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun r _ _ ↦ Submodule.smul_mem _ r) hy
    rintro _ ⟨d, hd, rfl⟩
    rw [mem_hypergraphEdgeSet_iff, mem_simplicialComplexToHypergraph_edgeSet_iff] at hd
    refine ⟨Finsupp.single (⟨⟨d.1.1, hd⟩, d.2⟩ : K.RealizationCell p) 1, ?_⟩
    rw [orderedSimplicialChain_inclusion_eq_lmapDomain, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rfl

/-- Canonical `R`-linear equivalence between ordered simplicial `p`-chains of `K` and degree-`p`
infimum chains of `simplicialComplexToHypergraph K`. -/
def simplicialToInfChainEquiv (K : AbstractSimplicialComplex V) (R : Type*) [Ring R] (p : ℕ) :
    TauCeti.OrderedSimplicialChain K R p ≃ₗ[R]
      AlgebraicTopology.infSubmodule
        (hypergraphChainSubmodule (simplicialComplexToHypergraph K) R)
        (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n) p :=
  LinearEquiv.ofBijective
    ((TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p).codRestrict _ fun x ↦
      (mem_range_orderedSimplicialChain_inclusion_iff K R p _).mp ⟨x, rfl⟩)
    ⟨fun x y hxy ↦ by
        have h1 : TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p x =
            TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p y :=
          congrArg Subtype.val hxy
        rw [orderedSimplicialChain_inclusion_eq_lmapDomain, Finsupp.lmapDomain_apply,
          Finsupp.lmapDomain_apply] at h1
        exact Finsupp.mapDomain_injective (realizationCellToAmbient_injective K p) h1,
      fun ⟨y, hy⟩ ↦
        let ⟨x, hx⟩ := (mem_range_orderedSimplicialChain_inclusion_iff K R p y).mpr hy
        ⟨x, Subtype.ext hx⟩⟩

/-- Underlying ambient chain of `simplicialToInfChainEquiv K R p x`. -/
@[simp]
theorem simplicialToInfChainEquiv_apply (K : AbstractSimplicialComplex V) (R : Type*) [Ring R]
    (p : ℕ) (x : TauCeti.OrderedSimplicialChain K R p) :
    (simplicialToInfChainEquiv K R p x :
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R p) =
      TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p x :=
  rfl

/-- `simplicialToInfChainEquiv` intertwines the simplicial boundary with `infBoundary`. -/
theorem simplicialToInfChainEquiv_boundary (K : AbstractSimplicialComplex V)
    (R : Type*) [Ring R] (p : ℕ) (x : TauCeti.OrderedSimplicialChain K R (p + 1)) :
    simplicialToInfChainEquiv K R p (TauCeti.OrderedSimplicialChain.boundary R p x) =
      AlgebraicTopology.infBoundary
        (hypergraphChainSubmodule (simplicialComplexToHypergraph K) R)
        (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n)
        (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n) p
        (simplicialToInfChainEquiv K R (p + 1) x) := by
  apply Subtype.ext
  change TauCeti.OrderedSimplicialChain.map R (simplicialTopInclusion K) p _ = _
  rw [AlgebraicTopology.coe_infBoundary]
  exact congrArg (fun f ↦ f x)
    (TauCeti.OrderedSimplicialChain.boundary_comp_map (simplicialTopInclusion K) p).symm

/-- Canonical `R`-linear isomorphism between the embedded homology of the hypergraph associated to
an abstract simplicial complex `K` and the simplicial homology of `K`. -/
def simplicialHypergraphHomologyEquiv (K : AbstractSimplicialComplex V) (R : Type*) [Ring R]
    (p : ℕ) :
    HypergraphEmbeddedHomology (simplicialComplexToHypergraph K) R p ≃ₗ[R]
      K.SimplicialHomology R p :=
  (homologyEquivOfChainEquiv (simplicialToInfChainEquiv K R)
    (simplicialToInfChainEquiv_boundary K R) (fun n x ↦ by
      cases n with
      | zero => simp
      | succ m =>
        rw [AlgebraicTopology.mem_ker_infOutBoundary_succ, LinearMap.mem_ker,
          AbstractSimplicialComplex.orderedOutBoundary_succ,
          ← simplicialToInfChainEquiv_boundary, LinearEquiv.map_eq_zero_iff]
        exact Iff.rfl) p).symm

/-- The `p`-th embedded Betti number of `simplicialComplexToHypergraph K` equals the
simplicial Betti number `K.bettiNumber F p`. -/
theorem hypergraphBetti_simplicialComplexToHypergraph_eq (K : AbstractSimplicialComplex V)
    (F : Type*) [DivisionRing F] (p : ℕ) :
    hypergraphBetti (simplicialComplexToHypergraph K) F p = K.bettiNumber F p := by
  rw [hypergraphBetti_def, AbstractSimplicialComplex.bettiNumber_def]
  exact (simplicialHypergraphHomologyEquiv K F p).finrank_eq

end Ordered

end SimplicialCoincidence

/-! ### 4. Morphisms of hypergraphs and functoriality of embedded homology -/

section Functoriality

/-- A morphism of hypergraphs `f : H₁ → H₂`, preserving vertices and hyperedges. -/
@[ext]
structure HypergraphHom {V₁ V₂ : Type*} (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) where
  /-- Underlying vertex map. -/
  toFun : V₁ → V₂
  /-- Vertex sets are mapped into vertex sets. -/
  map_vertex' : ∀ ⦃v : V₁⦄, v ∈ V(H₁) → toFun v ∈ V(H₂)
  /-- Hyperedge sets are mapped into hyperedge sets. -/
  map_edge' : ∀ ⦃e : Set V₁⦄, e ∈ E(H₁) → toFun '' e ∈ E(H₂)

namespace HypergraphHom

instance {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} :
    FunLike (HypergraphHom H₁ H₂) V₁ V₂ where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    simp_all

/-- Evaluation of `HypergraphHom.mk` on a vertex. -/
@[simp]
theorem coe_mk {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (f : V₁ → V₂) (hv) (he) :
    ⇑(HypergraphHom.mk f hv he : HypergraphHom H₁ H₂) = f :=
  rfl

/-- A hypergraph morphism maps vertices of `H₁` to vertices of `H₂`. -/
theorem map_vertex {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (f : HypergraphHom H₁ H₂) {v : V₁} (hv : v ∈ V(H₁)) : f v ∈ V(H₂) :=
  f.map_vertex' hv

/-- A hypergraph morphism maps hyperedges of `H₁` to hyperedges of `H₂`. -/
theorem map_edge {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (f : HypergraphHom H₁ H₂) {e : Set V₁} (he : e ∈ E(H₁)) : f '' e ∈ E(H₂) :=
  f.map_edge' he

/-- The identity morphism on a hypergraph `H`. -/
def id {V : Type*} (H : Hypergraph V) : HypergraphHom H H where
  toFun := _root_.id
  map_vertex' _ hv := hv
  map_edge' _ he := by rw [Set.image_id]; exact he

/-- The underlying function of `HypergraphHom.id H` is `_root_.id`. -/
@[simp]
theorem coe_id {V : Type*} (H : Hypergraph V) : ⇑(HypergraphHom.id H) = _root_.id :=
  rfl

/-- Composition of hypergraph morphisms. -/
def comp {V₁ V₂ V₃ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {H₃ : Hypergraph V₃}
    (g : HypergraphHom H₂ H₃) (f : HypergraphHom H₁ H₂) : HypergraphHom H₁ H₃ where
  toFun := g ∘ f
  map_vertex' _ hv := g.map_vertex (f.map_vertex hv)
  map_edge' _ he := by
    rw [Set.image_comp]
    exact g.map_edge (f.map_edge he)

/-- The underlying function of `g.comp f` is `g ∘ f`. -/
@[simp]
theorem coe_comp {V₁ V₂ V₃ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {H₃ : Hypergraph V₃} (g : HypergraphHom H₂ H₃) (f : HypergraphHom H₁ H₂) :
    ⇑(g.comp f) = g ∘ f :=
  rfl

/-- Inclusion hypergraph morphism induced by a subhypergraph relation `H₁.IsSubhypergraph H₂`. -/
def inclusion {V : Type*} {H₁ H₂ : Hypergraph V} (h : H₁.IsSubhypergraph H₂) :
    HypergraphHom H₁ H₂ where
  toFun := _root_.id
  map_vertex' _ hv := ((Hypergraph.isSubhypergraph_iff).mp h).1 hv
  map_edge' _ he := by
    rw [Set.image_id]
    exact ((Hypergraph.isSubhypergraph_iff).mp h).2 he

/-- Simplicial map between complete simplicial complexes induced by a hypergraph morphism. -/
def toSimplicialMap {V₁ V₂ : Type*} [DecidableEq V₂] {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (f : HypergraphHom H₁ H₂) :
    PreAbstractSimplicialComplex.SimplicialMap
      (⊤ : AbstractSimplicialComplex V₁).toPreAbstractSimplicialComplex
      (⊤ : AbstractSimplicialComplex V₂).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_top_iff] at hσ ⊢
    exact hσ.image f

/-- Underlying vertex map of `f.toSimplicialMap`. -/
@[simp]
theorem coe_toSimplicialMap {V₁ V₂ : Type*} [DecidableEq V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (f : HypergraphHom H₁ H₂) :
    ⇑f.toSimplicialMap = f :=
  rfl

/-- `toSimplicialMap` sends `HypergraphHom.id H` to the identity simplicial map. -/
@[simp]
theorem toSimplicialMap_id {V : Type*} [DecidableEq V] (H : Hypergraph V) :
    (HypergraphHom.id H).toSimplicialMap =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex := by
  apply DFunLike.coe_injective
  rw [coe_toSimplicialMap, HypergraphHom.coe_id,
    PreAbstractSimplicialComplex.SimplicialMap.coe_id]

/-- `toSimplicialMap` preserves composition of hypergraph morphisms. -/
@[simp]
theorem toSimplicialMap_comp {V₁ V₂ V₃ : Type*} [DecidableEq V₂] [DecidableEq V₃]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {H₃ : Hypergraph V₃}
    (g : HypergraphHom H₂ H₃) (f : HypergraphHom H₁ H₂) :
    (g.comp f).toSimplicialMap = g.toSimplicialMap.comp f.toSimplicialMap := by
  apply DFunLike.coe_injective
  rw [coe_toSimplicialMap, HypergraphHom.coe_comp,
    PreAbstractSimplicialComplex.SimplicialMap.coe_comp, coe_toSimplicialMap, coe_toSimplicialMap]

end HypergraphHom

/-- The ordered simplicial chain map induced by `f : HypergraphHom H₁ H₂` preserves hypergraph
chain submodules. -/
theorem hypergraphChainSubmodule_map_le {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (f : HypergraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    (hypergraphChainSubmodule H₁ R p).map
        (TauCeti.OrderedSimplicialChain.map R f.toSimplicialMap p) ≤
      hypergraphChainSubmodule H₂ R p := by
  rw [hypergraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def, Submodule.map_span_le]
  rintro _ ⟨c, hc, rfl⟩
  rw [TauCeti.OrderedSimplicialChain.map_single, one_smul, HypergraphHom.coe_toSimplicialMap]
  by_cases hinj : Function.Injective (f ∘ c.vertexEmbedding)
  · have hmem : Finset.univ.image (f ∘ c.vertexEmbedding) ∈
        (⊤ : AbstractSimplicialComplex V₂) :=
      (TauCeti.AbstractSimplicialComplex.mem_top_iff).mpr (Finset.univ_nonempty.image _)
    obtain ⟨d, σ, hcomp⟩ :=
      AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
    rw [hcomp, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
      Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    refine Submodule.smul_mem _ _ ?_
    rw [hypergraphChainSubmodule_def, AlgebraicTopology.subsetSpan_def]
    refine Submodule.subset_span ⟨d, ?_, rfl⟩
    rw [mem_hypergraphEdgeSet_iff] at hc ⊢
    have hd_img : (d.1.1 : Set V₂) = f '' (c.1.1 : Set V₁) := by
      have h1 : d.1.1 = Finset.univ.image (d.vertexEmbedding ∘ σ) := by
        rw [← d.image_vertexEmbedding]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩⟩
      rw [h1, ← hcomp]
      ext x
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
        Function.comp_apply, Set.mem_image]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨c.vertexEmbedding i, c.vertexEmbedding_mem i, hi⟩, ?_⟩
      rintro ⟨v, hv, rfl⟩
      have hv' : v ∈ Finset.univ.image c.vertexEmbedding := c.image_vertexEmbedding ▸ hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv'
      exact ⟨i, rfl⟩
    rw [hd_img]
    exact f.map_edge hc
  · rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]
    exact Submodule.zero_mem _

section HomologyFunctor

universe u

/-- Induced `R`-linear map `H_p(H₁; R) →ₗ[R] H_p(H₂; R)` on embedded hypergraph homology. -/
def hypergraphHomologyMap {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (f : HypergraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    HypergraphEmbeddedHomology H₁ R p →ₗ[R] HypergraphEmbeddedHomology H₂ R p :=
  AlgebraicTopology.infHomologyMap
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
    (TauCeti.OrderedSimplicialChain.map R f.toSimplicialMap)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_comp_map f.toSimplicialMap n)
    (fun n ↦ hypergraphChainSubmodule_map_le f R n) p

/-- Definitional unfolding of `hypergraphHomologyMap`. -/
theorem hypergraphHomologyMap_def {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (f : HypergraphHom H₁ H₂)
    (R : Type*) [Ring R] (p : ℕ) :
    hypergraphHomologyMap f R p =
      AlgebraicTopology.infHomologyMap
        (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
        (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
        (TauCeti.OrderedSimplicialChain.map R f.toSimplicialMap)
        (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_comp_map f.toSimplicialMap n)
        (fun n ↦ hypergraphChainSubmodule_map_le f R n) p :=
  rfl

/-- Functoriality: `hypergraphHomologyMap` maps the identity morphism to the identity linear map.
-/
@[simp]
theorem hypergraphHomologyMap_id {V : Type u} [LinearOrder V] (H : Hypergraph V)
    (R : Type*) [Ring R] (p : ℕ) :
    hypergraphHomologyMap (HypergraphHom.id H) R p = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply]
  rw [hypergraphHomologyMap_def, AlgebraicTopology.infHomologyMap_mk]
  refine (Submodule.Quotient.eq _).mpr ?_
  have hval : (AlgebraicTopology.infCycleMap
      (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
      (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
      (TauCeti.OrderedSimplicialChain.map R (HypergraphHom.id H).toSimplicialMap)
      (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_comp_map _ n)
      (fun n ↦ hypergraphChainSubmodule_map_le (HypergraphHom.id H) R n) p x).1.1 = x.1.1 := by
    rw [AlgebraicTopology.coe_infCycleMap, AlgebraicTopology.coe_infMap,
      HypergraphHom.toSimplicialMap_id, TauCeti.OrderedSimplicialChain.map_id,
      LinearMap.id_apply]
  rw [show AlgebraicTopology.infCycleMap _ _ _ _ _ p x - x = 0 from
    Subtype.ext (Subtype.ext (sub_eq_zero.mpr hval))]
  exact Submodule.zero_mem _

/-- Functoriality: `hypergraphHomologyMap` preserves composition of hypergraph morphisms. -/
@[simp]
theorem hypergraphHomologyMap_comp {V₁ V₂ V₃ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    [LinearOrder V₃] {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {H₃ : Hypergraph V₃}
    (g : HypergraphHom H₂ H₃) (f : HypergraphHom H₁ H₂) (R : Type*) [Ring R] (p : ℕ) :
    hypergraphHomologyMap (g.comp f) R p =
      (hypergraphHomologyMap g R p).comp (hypergraphHomologyMap f R p) := by
  apply Submodule.linearMap_qext
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [hypergraphHomologyMap_def, hypergraphHomologyMap_def, hypergraphHomologyMap_def,
    AlgebraicTopology.infHomologyMap_mk, AlgebraicTopology.infHomologyMap_mk,
    AlgebraicTopology.infHomologyMap_mk]
  refine (Submodule.Quotient.eq _).mpr ?_
  let cGF := AlgebraicTopology.infCycleMap
    (F := hypergraphChainSubmodule H₁ R) (F' := hypergraphChainSubmodule H₃ R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
    (TauCeti.OrderedSimplicialChain.map R (g.comp f).toSimplicialMap)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_comp_map (g.comp f).toSimplicialMap n)
    (fun n ↦ hypergraphChainSubmodule_map_le (g.comp f) R n) p x
  let cF := AlgebraicTopology.infCycleMap
    (F := hypergraphChainSubmodule H₁ R) (F' := hypergraphChainSubmodule H₂ R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
    (TauCeti.OrderedSimplicialChain.map R f.toSimplicialMap)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_comp_map f.toSimplicialMap n)
    (fun n ↦ hypergraphChainSubmodule_map_le f R n) p x
  let cG := AlgebraicTopology.infCycleMap
    (F := hypergraphChainSubmodule H₂ R) (F' := hypergraphChainSubmodule H₃ R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n)
    (TauCeti.OrderedSimplicialChain.map R g.toSimplicialMap)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_comp_map g.toSimplicialMap n)
    (fun n ↦ hypergraphChainSubmodule_map_le g R n) p cF
  have hval : cGF.1.1 = cG.1.1 := by
    simp only [cGF, cG, cF, AlgebraicTopology.coe_infCycleMap, AlgebraicTopology.coe_infMap,
      HypergraphHom.toSimplicialMap_comp, TauCeti.OrderedSimplicialChain.map_comp,
      LinearMap.comp_apply]
  rw [show cGF - cG = 0 from Subtype.ext (Subtype.ext (sub_eq_zero.mpr hval))]
  exact Submodule.zero_mem _

end HomologyFunctor

end Functoriality

end Papers.arxiv_2304_00345
