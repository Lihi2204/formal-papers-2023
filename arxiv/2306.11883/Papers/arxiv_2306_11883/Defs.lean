module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.ENat.Lattice
public import PaperLib.Combinatorics.SimpleGraph.FactorCritical

/-!
# Core Definitions for Edge Representativeness and Tadpole Graphs (`arXiv:2306.11883v3`)

Core graph-theoretic definitions for Klyachko–Terekhov, *Invariant systems of weighted
representatives* (`arXiv:2306.11883v3`, `DOR-PR-E.TEX`):

1. Automorphism group actions (`autVertexAction`, `autEdgeAction`, `autSym2Action`) and
   automorphism-invariance predicates (`IsAutInvariantVertices`, `IsAutInvariantEdges`).
2. Vertex, edge, and symmetric edge transversals (`IsVertexTransversal`, `IsEdgeTransversal`,
   `IsSymEdgeTransversal`).
3. Edge representativeness (`repE`, `repESym`) in `ℕ∞` and edge-costliness (`IsEdgeCostly`).
4. Tadpole graphs (`IsTadpoleGraph`), matching `DOR-PR-E.TEX` lines 328–341.

## Main declarations

- `Papers.«arxiv-2306.11883».autVertexAction`, `Papers.«arxiv-2306.11883».autEdgeAction`,
  `Papers.«arxiv-2306.11883».autSym2Action`
- `Papers.«arxiv-2306.11883».IsAutInvariantVertices`,
  `Papers.«arxiv-2306.11883».IsAutInvariantEdges`
- `Papers.«arxiv-2306.11883».IsVertexTransversal`, `Papers.«arxiv-2306.11883».IsEdgeTransversal`,
  `Papers.«arxiv-2306.11883».IsSymEdgeTransversal`
- `Papers.«arxiv-2306.11883».repE`, `Papers.«arxiv-2306.11883».repESym`,
  `Papers.«arxiv-2306.11883».IsEdgeCostly`
- `Papers.«arxiv-2306.11883».IsTadpoleGraph`
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph

/-! ### 1. Automorphism Actions and Invariance -/

section AutInvariance

variable {V W : Type*}

/-- Left action of the graph automorphism group `G ≃g G` on the vertex type `V`. -/
@[expose, instance_reducible]
def autVertexAction (G : SimpleGraph V) : MulAction (G ≃g G) V where
  smul φ v := φ v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Evaluation of `autVertexAction`. -/
theorem autVertexAction_smul (G : SimpleGraph V) (φ : G ≃g G) (v : V) :
    @HSMul.hSMul (G ≃g G) V V (@instHSMul _ _ (autVertexAction G).toSMul) φ v = φ v := rfl

/-- Left action of the graph automorphism group `G ≃g G` on the edge subtype `G.edgeSet`. -/
@[expose, instance_reducible]
def autEdgeAction (G : SimpleGraph V) : MulAction (G ≃g G) G.edgeSet where
  smul φ e := φ.mapEdgeSet e
  one_smul e := Subtype.ext (by
    change Sym2.map ⇑(1 : G ≃g G) e.1 = e.1
    rw [RelIso.coe_one, Sym2.map_id]
    rfl)
  mul_smul φ ψ e := Subtype.ext (by
    change Sym2.map ⇑(φ * ψ) e.1 = Sym2.map ⇑φ (Sym2.map ⇑ψ e.1)
    rw [RelIso.coe_mul, Sym2.map_map])

/-- Evaluation of `autEdgeAction`. -/
theorem autEdgeAction_smul (G : SimpleGraph V) (φ : G ≃g G) (e : G.edgeSet) :
    @HSMul.hSMul (G ≃g G) G.edgeSet G.edgeSet (@instHSMul _ _ (autEdgeAction G).toSMul) φ e =
      φ.mapEdgeSet e := rfl

/-- Left action of the graph automorphism group `G ≃g G` on unordered vertex pairs `Sym2 V`. -/
@[expose, instance_reducible]
def autSym2Action (G : SimpleGraph V) : MulAction (G ≃g G) (Sym2 V) where
  smul φ e := Sym2.map φ e
  one_smul e := by
    change Sym2.map ⇑(1 : G ≃g G) e = e
    rw [RelIso.coe_one, Sym2.map_id]
    rfl
  mul_smul φ ψ e := by
    change Sym2.map ⇑(φ * ψ) e = Sym2.map ⇑φ (Sym2.map ⇑ψ e)
    rw [RelIso.coe_mul, Sym2.map_map]

/-- Evaluation of `autSym2Action`. -/
theorem autSym2Action_smul (G : SimpleGraph V) (φ : G ≃g G) (e : Sym2 V) :
    @HSMul.hSMul (G ≃g G) (Sym2 V) (Sym2 V) (@instHSMul _ _ (autSym2Action G).toSMul) φ e =
      Sym2.map φ e := rfl

/-- A set of vertices `X : Set V` is invariant under all graph automorphisms of `G`. -/
def IsAutInvariantVertices (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ φ : G ≃g G, φ '' X = X

/-- Definitional equality for `IsAutInvariantVertices`. -/
theorem isAutInvariantVertices_def (G : SimpleGraph V) (X : Set V) :
    IsAutInvariantVertices G X = ∀ φ : G ≃g G, φ '' X = X := by rfl

/-- Characterization of `IsAutInvariantVertices`. -/
@[simp]
theorem isAutInvariantVertices_iff {G : SimpleGraph V} {X : Set V} :
    IsAutInvariantVertices G X ↔ ∀ φ : G ≃g G, φ '' X = X := by rfl

/-- A subset `X : Set (Sym2 V)` of edges of `G` is invariant under all graph automorphisms of
`G`. -/
def IsAutInvariantEdges (G : SimpleGraph V) (X : Set (Sym2 V)) : Prop :=
  X ⊆ G.edgeSet ∧ ∀ φ : G ≃g G, Sym2.map φ '' X = X

/-- Definitional equality for `IsAutInvariantEdges`. -/
theorem isAutInvariantEdges_def (G : SimpleGraph V) (X : Set (Sym2 V)) :
    IsAutInvariantEdges G X = (X ⊆ G.edgeSet ∧ ∀ φ : G ≃g G, Sym2.map φ '' X = X) := by rfl

/-- Characterization of `IsAutInvariantEdges`. -/
@[simp]
theorem isAutInvariantEdges_iff {G : SimpleGraph V} {X : Set (Sym2 V)} :
    IsAutInvariantEdges G X ↔ X ⊆ G.edgeSet ∧ ∀ φ : G ≃g G, Sym2.map φ '' X = X := by rfl

end AutInvariance

/-! ### 2. Vertex and Edge Transversals -/

section Transversals

variable {V W : Type*}

/-- A set of vertices `X : Set V` is a *vertex transversal* of copies of `K` in `Γ` if every
subgraph `S : Γ.Subgraph` isomorphic to `K` contains at least one vertex from `X`. -/
def IsVertexTransversal (K : SimpleGraph W) (Γ : SimpleGraph V) (X : Set V) : Prop :=
  ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g K) → (X ∩ S.verts).Nonempty

/-- Definitional equality for `IsVertexTransversal`. -/
theorem isVertexTransversal_def (K : SimpleGraph W) (Γ : SimpleGraph V) (X : Set V) :
    IsVertexTransversal K Γ X =
      ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g K) → (X ∩ S.verts).Nonempty := by rfl

/-- Characterization of `IsVertexTransversal`. -/
@[simp]
theorem isVertexTransversal_iff {K : SimpleGraph W} {Γ : SimpleGraph V} {X : Set V} :
    IsVertexTransversal K Γ X ↔
      ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g K) → (X ∩ S.verts).Nonempty := by rfl

/-- A set of edges `X : Set (Sym2 V)` is an *edge transversal* of copies of `K` in `Γ` if
`X ⊆ Γ.edgeSet` and every subgraph `S : Γ.Subgraph` isomorphic to `K` meets `X`. -/
def IsEdgeTransversal (K : SimpleGraph W) (Γ : SimpleGraph V) (X : Set (Sym2 V)) : Prop :=
  X ⊆ Γ.edgeSet ∧ ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g K) → (X ∩ S.edgeSet).Nonempty

/-- Definitional equality for `IsEdgeTransversal`. -/
theorem isEdgeTransversal_def (K : SimpleGraph W) (Γ : SimpleGraph V) (X : Set (Sym2 V)) :
    IsEdgeTransversal K Γ X =
      (X ⊆ Γ.edgeSet ∧ ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g K) → (X ∩ S.edgeSet).Nonempty) := by
  rfl

/-- Characterization of `IsEdgeTransversal`. -/
@[simp]
theorem isEdgeTransversal_iff {K : SimpleGraph W} {Γ : SimpleGraph V} {X : Set (Sym2 V)} :
    IsEdgeTransversal K Γ X ↔
      X ⊆ Γ.edgeSet ∧ ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g K) → (X ∩ S.edgeSet).Nonempty := by
  rfl

/-- A *symmetric edge transversal* of copies of `K` in `Γ` is an automorphism-invariant edge
transversal of copies of `K` in `Γ`. -/
def IsSymEdgeTransversal (K : SimpleGraph W) (Γ : SimpleGraph V) (X : Set (Sym2 V)) : Prop :=
  IsEdgeTransversal K Γ X ∧ IsAutInvariantEdges Γ X

/-- Definitional equality for `IsSymEdgeTransversal`. -/
theorem isSymEdgeTransversal_def (K : SimpleGraph W) (Γ : SimpleGraph V) (X : Set (Sym2 V)) :
    IsSymEdgeTransversal K Γ X = (IsEdgeTransversal K Γ X ∧ IsAutInvariantEdges Γ X) := by rfl

/-- Characterization of `IsSymEdgeTransversal`. -/
@[simp]
theorem isSymEdgeTransversal_iff {K : SimpleGraph W} {Γ : SimpleGraph V} {X : Set (Sym2 V)} :
    IsSymEdgeTransversal K Γ X ↔ IsEdgeTransversal K Γ X ∧ IsAutInvariantEdges Γ X := by rfl

end Transversals

/-! ### 3. Edge Representativeness, Edge-Costliness, and Tadpole Graphs -/

section RepresentativenessAndTadpole

universe u
variable {V W : Type*}

/-- The *edge representativeness* `repE K Γ` is the minimum cardinality (in `ℕ∞`) of an edge
transversal of copies of `K` in `Γ`. -/
noncomputable def repE (K : SimpleGraph W) (Γ : SimpleGraph V) : ℕ∞ :=
  ⨅ (X : Set (Sym2 V)) (_ : IsEdgeTransversal K Γ X), X.encard

/-- Definitional equality for `repE`. -/
theorem repE_def (K : SimpleGraph W) (Γ : SimpleGraph V) :
    repE K Γ = ⨅ (X : Set (Sym2 V)) (_ : IsEdgeTransversal K Γ X), X.encard := by rfl

/-- The *symmetric edge representativeness* `repESym K Γ` is the minimum cardinality (in `ℕ∞`) of
an automorphism-invariant edge transversal of copies of `K` in `Γ`. -/
noncomputable def repESym (K : SimpleGraph W) (Γ : SimpleGraph V) : ℕ∞ :=
  ⨅ (X : Set (Sym2 V)) (_ : IsSymEdgeTransversal K Γ X), X.encard

/-- Definitional equality for `repESym`. -/
theorem repESym_def (K : SimpleGraph W) (Γ : SimpleGraph V) :
    repESym K Γ = ⨅ (X : Set (Sym2 V)) (_ : IsSymEdgeTransversal K Γ X), X.encard := by rfl

/-- A graph `K` is *edge-costly* (in universe `v`) if for every integer `m : ℤ` there exists a
graph `Γ` on a type `V : Type v` with finite edge representativeness `n` such that
`repESym K Γ = n * |E(K)| ≥ m` (`DOR-PR-E.TEX` equation `(2)`). -/
def IsEdgeCostly.{v} {W : Type*} (K : SimpleGraph W) : Prop :=
  ∀ m : ℤ, ∃ (V : Type v) (Γ : SimpleGraph V) (n : ℕ),
    repE K Γ = (n : ℕ∞) ∧
    repESym K Γ = ((n * K.edgeSet.ncard : ℕ) : ℕ∞) ∧
    m ≤ ((n * K.edgeSet.ncard : ℕ) : ℤ)

/-- Definitional equality for `IsEdgeCostly`. -/
theorem isEdgeCostly_def (K : SimpleGraph W) :
    IsEdgeCostly.{u} K =
      (∀ m : ℤ, ∃ (V : Type u) (Γ : SimpleGraph V) (n : ℕ),
        repE K Γ = (n : ℕ∞) ∧
        repESym K Γ = ((n * K.edgeSet.ncard : ℕ) : ℕ∞) ∧
        m ≤ ((n * K.edgeSet.ncard : ℕ) : ℤ)) := by rfl

/-- Characterization of `IsEdgeCostly`. -/
theorem isEdgeCostly_iff {K : SimpleGraph W} :
    IsEdgeCostly.{u} K ↔
      ∀ m : ℤ, ∃ (V : Type u) (Γ : SimpleGraph V) (n : ℕ),
        repE K Γ = (n : ℕ∞) ∧
        repESym K Γ = ((n * K.edgeSet.ncard : ℕ) : ℕ∞) ∧
        m ≤ ((n * K.edgeSet.ncard : ℕ) : ℤ) := by rfl

/-- A finite connected simple graph `K` is a *tadpole graph* (`DOR-PR-E.TEX` lines 328–332) if it
has a unique vertex `v₀` of degree `1`, and deleting `v₀` leaves a vertex-transitive graph
`K.induce ({v₀}ᶜ)`. -/
def IsTadpoleGraph {W : Type*} (K : SimpleGraph W) : Prop :=
  Finite W ∧ K.Connected ∧ (∃! v₀ : W, (K.neighborSet v₀).ncard = 1) ∧
    ∀ v₀ : W, (K.neighborSet v₀).ncard = 1 → (K.induce ({v₀}ᶜ : Set W)).IsVertexTransitive

/-- Definitional equality for `IsTadpoleGraph`. -/
theorem isTadpoleGraph_def {W : Type*} (K : SimpleGraph W) :
    IsTadpoleGraph K =
      (Finite W ∧ K.Connected ∧ (∃! v₀ : W, (K.neighborSet v₀).ncard = 1) ∧
        ∀ v₀ : W, (K.neighborSet v₀).ncard = 1 →
          (K.induce ({v₀}ᶜ : Set W)).IsVertexTransitive) := by rfl

/-- Characterization of `IsTadpoleGraph`. -/
@[simp]
theorem isTadpoleGraph_iff {W : Type*} {K : SimpleGraph W} :
    IsTadpoleGraph K ↔
      Finite W ∧ K.Connected ∧ (∃! v₀ : W, (K.neighborSet v₀).ncard = 1) ∧
        ∀ v₀ : W, (K.neighborSet v₀).ncard = 1 →
          (K.induce ({v₀}ᶜ : Set W)).IsVertexTransitive := by rfl

end RepresentativenessAndTadpole

end Papers.arxiv_2306_11883
