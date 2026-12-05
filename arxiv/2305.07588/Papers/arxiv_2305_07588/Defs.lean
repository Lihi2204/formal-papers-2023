module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joannes Vermant, Klara Stokes, "Structural
   rigidity and flexibility using graphs of groups", arXiv:2305.07588 (v1),
   https://arxiv.org/abs/2305.07588v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Graph-of-Groups Realisations of Hypergraphs and Their Motions

Core definitions and foundational API for graph-of-groups realisations of incidence hypergraphs
$\Gamma = (V, E)$, their incidence graphs $I(\Gamma)$, dual hypergraphs $\Gamma^*$, motions,
conjugated realisations, motion equivalence, congruence, and global rigidity.

## Main declarations

* `Papers.arxiv_2305_07588.Incidence`, `Papers.arxiv_2305_07588.ElemIdx`,
  `Papers.arxiv_2305_07588.incidenceGraph`: the incidence set $I$, combined index type
  $V \sqcup E \sqcup I$, and bipartite incidence graph $I(\Gamma)$ of an `IncidenceHypergraph`.
* `Papers.arxiv_2305_07588.dualHypergraph`, `Papers.arxiv_2305_07588.dualIncidenceEquiv`,
  `Papers.arxiv_2305_07588.dualElemIdxEquiv`: involutive hypergraph duality $\Gamma^*$.
* `Papers.arxiv_2305_07588.simpleGraphToIncidenceHypergraph`,
  `Papers.arxiv_2305_07588.hypergraphToIncidenceHypergraph`: canonical embeddings of simple
  graphs and Mathlib `Hypergraph`s into `IncidenceHypergraph`.
* `Papers.arxiv_2305_07588.Realisation`, `Papers.arxiv_2305_07588.subgroupAt`: graph-of-groups
  realisation $\rho \colon V \sqcup E \to S(G)$ extended to incidences by
  $\rho(v * e) = \rho(v) \cap \rho(e)$.
* `Papers.arxiv_2305_07588.conjSubgroup`: left conjugation $H^\sigma = \sigma H \sigma^{-1}$.
* `Papers.arxiv_2305_07588.IsMotion`, `Papers.arxiv_2305_07588.conjRealisation`,
  `Papers.arxiv_2305_07588.trivialMotion`, `Papers.arxiv_2305_07588.MotionEquiv`,
  `Papers.arxiv_2305_07588.motionSetoid`, `Papers.arxiv_2305_07588.AreCongruent`,
  `Papers.arxiv_2305_07588.IsGloballyRigid`.

## Source correspondence

Corresponds to Section 2.1 (`sec:bas_def_groups`) and Section 3.1 (`sec:Defs_hypergraphs`) of
`arXiv:2305.07588v1` (`First_revision27August2024.tex`):

* Definition of incidence graph $I(\Gamma)$ (L266–272): `Incidence`, `incidenceGraph`.
* Definition of graph-of-groups realisation $\rho(\Gamma)$ (L256–279): `Realisation`, `subgroupAt`.
* Definition `\label{def:motion}` / `\label{eq:incidencepreserving}` (L281–288): `IsMotion`.
* Conjugated realisation $\rho^M$ and trivial motions (L290–298): `conjRealisation`,
  `trivialMotion`.
* Definition of equivalent motions $M_1 \sim M_2$ (L300–302): `MotionEquiv`, `motionSetoid`.
* Definition `\label{congruent}` / `\label{eqcon}` (L305–312): `AreCongruent`.
* Definition `\label{globallyrigidhypergraph}` (L314–316): `IsGloballyRigid`.
* Dual hypergraph $\Gamma^*$ (L364–369): `dualHypergraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_07588

/-! ### Incidence graphs, dual hypergraphs, and canonical conversions -/

section Hypergraph

variable {V E : Type*}

/-- A vertex-edge incidence $i = v * e$ of an incidence hypergraph `Γ`. -/
@[ext]
structure Incidence (Γ : IncidenceHypergraph V E) where
  /-- The vertex endpoint $v$ of the incidence $v * e$. -/
  vertex : V
  /-- The hyperedge endpoint $e$ of the incidence $v * e$. -/
  edge : E
  /-- The incidence witness `Γ.inc vertex edge`. -/
  inc_mem : Γ.inc vertex edge

/-- Equivalence between `Incidence Γ` and the subtype `{ p : V × E // Γ.inc p.1 p.2 }`. -/
def incidenceEquivSubtype (Γ : IncidenceHypergraph V E) :
    Incidence Γ ≃ { p : V × E // Γ.inc p.1 p.2 } where
  toFun i := ⟨(i.vertex, i.edge), i.inc_mem⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

@[simp]
theorem incidenceEquivSubtype_apply (Γ : IncidenceHypergraph V E) (i : Incidence Γ) :
    incidenceEquivSubtype Γ i = ⟨(i.vertex, i.edge), i.inc_mem⟩ := by
  rfl

@[simp]
theorem incidenceEquivSubtype_symm_apply (Γ : IncidenceHypergraph V E)
    (p : { p : V × E // Γ.inc p.1 p.2 }) :
    (incidenceEquivSubtype Γ).symm p = ⟨p.1.1, p.1.2, p.2⟩ := by
  rfl

/-- `Incidence Γ` is finite whenever `V` and `E` are finite. -/
instance instFiniteIncidence [Finite V] [Finite E] (Γ : IncidenceHypergraph V E) :
    Finite (Incidence Γ) :=
  Finite.of_equiv _ (incidenceEquivSubtype Γ).symm

/-- The combined index type $V \sqcup E \sqcup I$ of vertices, hyperedges, and incidences of `Γ`. -/
abbrev ElemIdx (Γ : IncidenceHypergraph V E) : Type _ :=
  (V ⊕ E) ⊕ Incidence Γ

/-- The bipartite incidence graph $I(\Gamma)$ with vertex set $V \sqcup E$ where `Sum.inl v` is
adjacent to `Sum.inr e` if and only if `Γ.inc v e`. -/
def incidenceGraph (Γ : IncidenceHypergraph V E) : SimpleGraph (V ⊕ E) where
  Adj x y :=
    match x, y with
    | Sum.inl v, Sum.inr e => Γ.inc v e
    | Sum.inr e, Sum.inl v => Γ.inc v e
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

/-- Definitional unfolding of `incidenceGraph`. -/
theorem incidenceGraph_def (Γ : IncidenceHypergraph V E) :
    incidenceGraph Γ =
      { Adj := fun x y ↦
          match x, y with
          | Sum.inl v, Sum.inr e => Γ.inc v e
          | Sum.inr e, Sum.inl v => Γ.inc v e
          | _, _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
        loopless := ⟨fun x ↦ by cases x <;> exact id⟩ } := by
  rfl

@[simp]
theorem incidenceGraph_adj_inl_inr (Γ : IncidenceHypergraph V E) (v : V) (e : E) :
    (incidenceGraph Γ).Adj (Sum.inl v) (Sum.inr e) ↔ Γ.inc v e := by
  rfl

@[simp]
theorem incidenceGraph_adj_inr_inl (Γ : IncidenceHypergraph V E) (e : E) (v : V) :
    (incidenceGraph Γ).Adj (Sum.inr e) (Sum.inl v) ↔ Γ.inc v e := by
  rfl

@[simp]
theorem not_incidenceGraph_adj_inl_inl (Γ : IncidenceHypergraph V E) (v₁ v₂ : V) :
    ¬ (incidenceGraph Γ).Adj (Sum.inl v₁) (Sum.inl v₂) := by
  intro h; exact h

@[simp]
theorem not_incidenceGraph_adj_inr_inr (Γ : IncidenceHypergraph V E) (e₁ e₂ : E) :
    ¬ (incidenceGraph Γ).Adj (Sum.inr e₁) (Sum.inr e₂) := by
  intro h; exact h

/-- The dual hypergraph $\Gamma^* = (E, V)$ obtained by swapping vertices and hyperedges while
preserving distinct copies of hyperedges indexed by distinct vertices. -/
def dualHypergraph (Γ : IncidenceHypergraph V E) : IncidenceHypergraph E V where
  inc e v := Γ.inc v e

/-- Definitional unfolding of `dualHypergraph`. -/
theorem dualHypergraph_def (Γ : IncidenceHypergraph V E) :
    dualHypergraph Γ = ⟨fun e v ↦ Γ.inc v e⟩ := by
  rfl

@[simp]
theorem dualHypergraph_inc (Γ : IncidenceHypergraph V E) (e : E) (v : V) :
    (dualHypergraph Γ).inc e v ↔ Γ.inc v e := by
  rfl

@[simp]
theorem dualHypergraph_dualHypergraph (Γ : IncidenceHypergraph V E) :
    dualHypergraph (dualHypergraph Γ) = Γ := by
  rfl

/-- Canonical bijection between incidences of `Γ` and incidences of `dualHypergraph Γ`. -/
def dualIncidenceEquiv (Γ : IncidenceHypergraph V E) :
    Incidence Γ ≃ Incidence (dualHypergraph Γ) where
  toFun i := ⟨i.edge, i.vertex, (dualHypergraph_inc Γ i.edge i.vertex).mpr i.inc_mem⟩
  invFun i := ⟨i.edge, i.vertex, (dualHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

@[simp]
theorem dualIncidenceEquiv_vertex (Γ : IncidenceHypergraph V E) (i : Incidence Γ) :
    (dualIncidenceEquiv Γ i).vertex = i.edge := by
  rfl

@[simp]
theorem dualIncidenceEquiv_edge (Γ : IncidenceHypergraph V E) (i : Incidence Γ) :
    (dualIncidenceEquiv Γ i).edge = i.vertex := by
  rfl

@[simp]
theorem dualIncidenceEquiv_symm_vertex (Γ : IncidenceHypergraph V E)
    (i : Incidence (dualHypergraph Γ)) :
    ((dualIncidenceEquiv Γ).symm i).vertex = i.edge := by
  rfl

@[simp]
theorem dualIncidenceEquiv_symm_edge (Γ : IncidenceHypergraph V E)
    (i : Incidence (dualHypergraph Γ)) :
    ((dualIncidenceEquiv Γ).symm i).edge = i.vertex := by
  rfl

/-- Canonical bijection between the combined index types of `Γ` and `dualHypergraph Γ`. -/
def dualElemIdxEquiv (Γ : IncidenceHypergraph V E) :
    ElemIdx Γ ≃ ElemIdx (dualHypergraph Γ) :=
  Equiv.sumCongr (Equiv.sumComm V E) (dualIncidenceEquiv Γ)

/-- Definitional unfolding of `dualElemIdxEquiv`. -/
theorem dualElemIdxEquiv_def (Γ : IncidenceHypergraph V E) :
    dualElemIdxEquiv Γ = Equiv.sumCongr (Equiv.sumComm V E) (dualIncidenceEquiv Γ) := by
  rfl

@[simp]
theorem dualElemIdxEquiv_inl_inl (Γ : IncidenceHypergraph V E) (v : V) :
    dualElemIdxEquiv Γ (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inr v) := by
  rfl

@[simp]
theorem dualElemIdxEquiv_inl_inr (Γ : IncidenceHypergraph V E) (e : E) :
    dualElemIdxEquiv Γ (Sum.inl (Sum.inr e)) = Sum.inl (Sum.inl e) := by
  rfl

@[simp]
theorem dualElemIdxEquiv_inr (Γ : IncidenceHypergraph V E) (i : Incidence Γ) :
    dualElemIdxEquiv Γ (Sum.inr i) = Sum.inr (dualIncidenceEquiv Γ i) := by
  rfl

@[simp]
theorem dualElemIdxEquiv_symm_inl_inl (Γ : IncidenceHypergraph V E) (e : E) :
    (dualElemIdxEquiv Γ).symm (Sum.inl (Sum.inl e)) = Sum.inl (Sum.inr e) := by
  rfl

@[simp]
theorem dualElemIdxEquiv_symm_inl_inr (Γ : IncidenceHypergraph V E) (v : V) :
    (dualElemIdxEquiv Γ).symm (Sum.inl (Sum.inr v)) = Sum.inl (Sum.inl v) := by
  rfl

@[simp]
theorem dualElemIdxEquiv_symm_inr (Γ : IncidenceHypergraph V E)
    (i : Incidence (dualHypergraph Γ)) :
    (dualElemIdxEquiv Γ).symm (Sum.inr i) = Sum.inr ((dualIncidenceEquiv Γ).symm i) := by
  rfl

/-- Canonical embedding of a `SimpleGraph` into `IncidenceHypergraph` with vertex type `V` and
hyperedge type `G.edgeSet`. -/
def simpleGraphToIncidenceHypergraph (G : SimpleGraph V) : IncidenceHypergraph V G.edgeSet where
  inc v e := v ∈ (e : Sym2 V)

/-- Definitional unfolding of `simpleGraphToIncidenceHypergraph`. -/
theorem simpleGraphToIncidenceHypergraph_def (G : SimpleGraph V) :
    simpleGraphToIncidenceHypergraph G = ⟨fun v e ↦ v ∈ (e : Sym2 V)⟩ := by
  rfl

@[simp]
theorem simpleGraphToIncidenceHypergraph_inc (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (simpleGraphToIncidenceHypergraph G).inc v e ↔ v ∈ (e : Sym2 V) := by
  rfl

/-- Canonical embedding of a Mathlib `Hypergraph α` into `IncidenceHypergraph`. -/
def hypergraphToIncidenceHypergraph {α : Type*} (H : Hypergraph α) :
    IncidenceHypergraph H.vertexSet H.edgeSet where
  inc v e := (v : α) ∈ (e : Set α)

/-- Definitional unfolding of `hypergraphToIncidenceHypergraph`. -/
theorem hypergraphToIncidenceHypergraph_def {α : Type*} (H : Hypergraph α) :
    hypergraphToIncidenceHypergraph H = ⟨fun v e ↦ (v : α) ∈ (e : Set α)⟩ := by
  rfl

@[simp]
theorem hypergraphToIncidenceHypergraph_inc {α : Type*} (H : Hypergraph α)
    (v : H.vertexSet) (e : H.edgeSet) :
    (hypergraphToIncidenceHypergraph H).inc v e ↔ (v : α) ∈ (e : Set α) := by
  rfl

end Hypergraph

/-! ### Subgroup conjugation $H^\sigma = \sigma H \sigma^{-1}$ -/

section Conjugation

variable {G : Type*} [Group G]

/-- Left conjugation of a subgroup $H \le G$ by $\sigma \in G$:
$H^\sigma = \sigma H \sigma^{-1}$. -/
def conjSubgroup (σ : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj σ).toMonoidHom

/-- Definitional unfolding of `conjSubgroup`. -/
theorem conjSubgroup_def (σ : G) (H : Subgroup G) :
    conjSubgroup σ H = H.map (MulAut.conj σ).toMonoidHom := by
  rfl

@[simp]
theorem mem_conjSubgroup_iff {σ g : G} {H : Subgroup G} :
    g ∈ conjSubgroup σ H ↔ σ⁻¹ * g * σ ∈ H := by
  rw [conjSubgroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hh
  · intro hg
    refine ⟨σ⁻¹ * g * σ, hg, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

@[simp]
theorem conjSubgroup_one (H : Subgroup G) : conjSubgroup (1 : G) H = H := by
  ext g
  simp

@[simp]
theorem conjSubgroup_mul (τ σ : G) (H : Subgroup G) :
    conjSubgroup (τ * σ) H = conjSubgroup τ (conjSubgroup σ H) := by
  ext g
  simp [mul_assoc]

@[simp]
theorem conjSubgroup_inv_conjSubgroup (σ : G) (H : Subgroup G) :
    conjSubgroup σ⁻¹ (conjSubgroup σ H) = H := by
  rw [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]

@[simp]
theorem conjSubgroup_conjSubgroup_inv (σ : G) (H : Subgroup G) :
    conjSubgroup σ (conjSubgroup σ⁻¹ H) = H := by
  rw [← conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one]

theorem conjSubgroup_inf (σ : G) (H K : Subgroup G) :
    conjSubgroup σ (H ⊓ K) = conjSubgroup σ H ⊓ conjSubgroup σ K := by
  ext g
  simp

theorem conjSubgroup_iInf {ι : Sort*} (σ : G) (H : ι → Subgroup G) :
    conjSubgroup σ (⨅ i, H i) = ⨅ i, conjSubgroup σ (H i) := by
  ext g
  simp

theorem conjSubgroup_eq_self_of_mem {σ : G} {H : Subgroup G} (hσ : σ ∈ H) :
    conjSubgroup σ H = H := by
  ext g
  simp only [mem_conjSubgroup_iff]
  constructor
  · intro h
    have h1 := H.mul_mem (H.mul_mem hσ h) (H.inv_mem hσ)
    simpa [mul_assoc] using h1
  · intro hg
    exact H.mul_mem (H.mul_mem (H.inv_mem hσ) hg) hσ

theorem conjSubgroup_eq_of_inv_mul_mem {σ τ : G} {H : Subgroup G} (h : σ⁻¹ * τ ∈ H) :
    conjSubgroup σ H = conjSubgroup τ H := by
  have h1 : τ = σ * (σ⁻¹ * τ) := by simp
  rw [h1, conjSubgroup_mul, conjSubgroup_eq_self_of_mem h]

theorem conjSubgroup_eq_self_iff_mem_normalizer {σ : G} {H : Subgroup G} :
    conjSubgroup σ H = H ↔ σ ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hEq h
    constructor
    · intro hh
      have : σ * h * σ⁻¹ ∈ conjSubgroup σ H := by
        rw [mem_conjSubgroup_iff]
        simpa [mul_assoc] using hh
      rwa [hEq] at this
    · intro hconj
      rw [← hEq, mem_conjSubgroup_iff] at hconj
      simpa [mul_assoc] using hconj
  · intro hN
    ext g
    rw [mem_conjSubgroup_iff]
    constructor
    · intro hg
      have := (hN (σ⁻¹ * g * σ)).mp hg
      simpa [mul_assoc] using this
    · intro hg
      have h1 := (hN (σ⁻¹ * g * σ)).mpr
      exact h1 (by simpa [mul_assoc] using hg)

theorem conjSubgroup_map {H' : Type*} [Group H'] (f : G →* H') (σ : G) (K : Subgroup G) :
    (conjSubgroup σ K).map f = conjSubgroup (f σ) (K.map f) := by
  ext y
  simp only [Subgroup.mem_map, mem_conjSubgroup_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨σ⁻¹ * g * σ, hg, ?_⟩
    simp [map_mul, map_inv, mul_assoc]
  · rintro ⟨k, hk, heq⟩
    refine ⟨σ * k * σ⁻¹, by simpa [mul_assoc] using hk, ?_⟩
    calc
      f (σ * k * σ⁻¹) = f σ * f k * (f σ)⁻¹ := by simp [map_mul, map_inv]
      _ = f σ * ((f σ)⁻¹ * y * f σ) * (f σ)⁻¹ := by rw [heq]
      _ = y := by group

@[simp]
theorem conjSubgroup_stabilizer {X : Type*} [MulAction G X] (σ : G) (x : X) :
    conjSubgroup σ (MulAction.stabilizer G x) = MulAction.stabilizer G (σ • x) := by
  ext g
  simp only [mem_conjSubgroup_iff, MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    have := congrArg (σ • ·) h
    simpa [mul_smul] using this
  · intro h
    have := congrArg (σ⁻¹ • ·) h
    simpa [mul_smul] using this

end Conjugation

/-! ### Trivial motions -/

section TrivialMotion

variable {V E G : Type*}

/-- The trivial (congruence) motion $(g, g, \dots, g)$ determined by a single element `g`. -/
def trivialMotion {Γ : IncidenceHypergraph V E} (g : G) : ElemIdx Γ → G :=
  fun _ ↦ g

/-- Definitional unfolding of `trivialMotion`. -/
theorem trivialMotion_def {Γ : IncidenceHypergraph V E} (g : G) :
    trivialMotion (Γ := Γ) g = fun _ ↦ g := by
  rfl

@[simp]
theorem trivialMotion_apply {Γ : IncidenceHypergraph V E} (g : G) (x : ElemIdx Γ) :
    trivialMotion (Γ := Γ) g x = g := by
  rfl

end TrivialMotion

/-! ### Graph-of-groups realisations, motions, equivalence, congruence, and global rigidity -/

section Realisation

/-- A graph-of-groups realisation $\rho \colon V \sqcup E \to S(G)$ of an incidence hypergraph `Γ`
in a group `G`, assigning a subgroup of `G` to every vertex and every hyperedge. -/
@[ext]
structure Realisation {V E : Type*} (Γ : IncidenceHypergraph V E) (G : Type*) [Group G] where
  /-- The subgroup assigned to each vertex or hyperedge `x : V ⊕ E`. -/
  subgroup : V ⊕ E → Subgroup G

variable {V E G : Type*} [Group G]

/-- The subgroup $\rho(x)$ assigned by a realisation `ρ` to a vertex, hyperedge, or incidence
`x : ElemIdx Γ`, where $\rho(v * e) = \rho(v) \cap \rho(e)$. -/
def Realisation.subgroupAt {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    ElemIdx Γ → Subgroup G
  | Sum.inl x => ρ.subgroup x
  | Sum.inr i => ρ.subgroup (Sum.inl i.vertex) ⊓ ρ.subgroup (Sum.inr i.edge)

/-- Definitional unfolding of `Realisation.subgroupAt`. -/
theorem Realisation.subgroupAt_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    ρ.subgroupAt = fun
      | Sum.inl x => ρ.subgroup x
      | Sum.inr i => ρ.subgroup (Sum.inl i.vertex) ⊓ ρ.subgroup (Sum.inr i.edge) := by
  rfl

@[simp]
theorem Realisation.subgroupAt_inl {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (x : V ⊕ E) :
    ρ.subgroupAt (Sum.inl x) = ρ.subgroup x := by
  rfl

@[simp]
theorem Realisation.subgroupAt_inr {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (i : Incidence Γ) :
    ρ.subgroupAt (Sum.inr i) =
      ρ.subgroup (Sum.inl i.vertex) ⊓ ρ.subgroup (Sum.inr i.edge) := by
  rfl

theorem Realisation.subgroupAt_inr_le_vertex {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (i : Incidence Γ) :
    ρ.subgroupAt (Sum.inr i) ≤ ρ.subgroup (Sum.inl i.vertex) := by
  rw [Realisation.subgroupAt_inr]
  exact inf_le_left

theorem Realisation.subgroupAt_inr_le_edge {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (i : Incidence Γ) :
    ρ.subgroupAt (Sum.inr i) ≤ ρ.subgroup (Sum.inr i.edge) := by
  rw [Realisation.subgroupAt_inr]
  exact inf_le_right

/-- A tuple $\sigma \in G^{V \sqcup E \sqcup I}$ is a motion of a graph-of-groups realisation
$\rho(\Gamma)$ if for every incidence $i = v * e$, $\sigma_i^{-1} \sigma_v \in \rho(v)$ and
$\sigma_i^{-1} \sigma_e \in \rho(e)$. -/
def IsMotion {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (σ : ElemIdx Γ → G) : Prop :=
  ∀ i : Incidence Γ,
    (σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inl i.vertex)) ∈ ρ.subgroup (Sum.inl i.vertex) ∧
    (σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inr i.edge)) ∈ ρ.subgroup (Sum.inr i.edge)

/-- Definitional unfolding of `IsMotion`. -/
theorem isMotion_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (σ : ElemIdx Γ → G) :
    IsMotion ρ σ =
      (∀ i : Incidence Γ,
        (σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inl i.vertex)) ∈ ρ.subgroup (Sum.inl i.vertex) ∧
        (σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inr i.edge)) ∈ ρ.subgroup (Sum.inr i.edge)) := by
  rfl

@[simp]
theorem isMotion_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G} {σ : ElemIdx Γ → G} :
    IsMotion ρ σ ↔
      ∀ i : Incidence Γ,
        (σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inl i.vertex)) ∈ ρ.subgroup (Sum.inl i.vertex) ∧
        (σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inr i.edge)) ∈ ρ.subgroup (Sum.inr i.edge) := by
  rfl

/-- The conjugated realisation $\rho^M$ obtained by conjugating each vertex and hyperedge subgroup
$\rho(x)$ by $\sigma_x$. -/
def conjRealisation {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (σ : ElemIdx Γ → G) : Realisation Γ G where
  subgroup x := conjSubgroup (σ (Sum.inl x)) (ρ.subgroup x)

/-- Definitional unfolding of `conjRealisation`. -/
theorem conjRealisation_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (σ : ElemIdx Γ → G) :
    conjRealisation ρ σ = ⟨fun x ↦ conjSubgroup (σ (Sum.inl x)) (ρ.subgroup x)⟩ := by
  rfl

@[simp]
theorem conjRealisation_subgroup {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (σ : ElemIdx Γ → G) (x : V ⊕ E) :
    (conjRealisation ρ σ).subgroup x = conjSubgroup (σ (Sum.inl x)) (ρ.subgroup x) := by
  rfl

theorem conjRealisation_subgroupAt_inr_of_isMotion {Γ : IncidenceHypergraph V E}
    {ρ : Realisation Γ G} {σ : ElemIdx Γ → G} (hσ : IsMotion ρ σ) (i : Incidence Γ) :
    (conjRealisation ρ σ).subgroupAt (Sum.inr i) =
      conjSubgroup (σ (Sum.inr i)) (ρ.subgroupAt (Sum.inr i)) := by
  have ⟨hv, he⟩ := isMotion_iff.mp hσ i
  simp only [Realisation.subgroupAt_inr, conjRealisation_subgroup, conjSubgroup_inf]
  rw [conjSubgroup_eq_of_inv_mul_mem hv, conjSubgroup_eq_of_inv_mul_mem he]

@[simp]
theorem conjRealisation_one {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    conjRealisation ρ (fun _ ↦ 1) = ρ := by
  ext x g
  simp

theorem conjRealisation_mul {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (τ σ : ElemIdx Γ → G) :
    conjRealisation ρ (fun x ↦ τ x * σ x) = conjRealisation (conjRealisation ρ σ) τ := by
  ext x g
  simp [conjSubgroup_mul]

theorem isMotion_trivialMotion {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (g : G) :
    IsMotion ρ (trivialMotion g) := by
  intro i
  simp

theorem isMotion_of_forall_mem {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {σ : ElemIdx Γ → G} (hσ : ∀ x : ElemIdx Γ, σ x ∈ ρ.subgroupAt x) :
    IsMotion ρ σ := by
  intro i
  have hi := hσ (Sum.inr i)
  rw [Realisation.subgroupAt_inr] at hi
  constructor
  · exact (ρ.subgroup (Sum.inl i.vertex)).mul_mem
      ((ρ.subgroup (Sum.inl i.vertex)).inv_mem hi.1) (hσ (Sum.inl (Sum.inl i.vertex)))
  · exact (ρ.subgroup (Sum.inr i.edge)).mul_mem
      ((ρ.subgroup (Sum.inr i.edge)).inv_mem hi.2) (hσ (Sum.inl (Sum.inr i.edge)))

theorem conjRealisation_eq_self_of_forall_mem {Γ : IncidenceHypergraph V E}
    {ρ : Realisation Γ G} {σ : ElemIdx Γ → G}
    (hσ : ∀ x : ElemIdx Γ, σ x ∈ ρ.subgroupAt x) :
    conjRealisation ρ σ = ρ := by
  ext x g
  have hx : σ (Sum.inl x) ∈ ρ.subgroup x := by
    simpa [Realisation.subgroupAt_inl] using hσ (Sum.inl x)
  simp only [conjRealisation_subgroup]
  rw [conjSubgroup_eq_self_of_mem hx]

/-- Two tuples $M_1, M_2 \in G^{V \sqcup E \sqcup I}$ are equivalent motions of $\rho$, denoted
$M_1 \sim M_2$, if $M_1 = M_2 \circ M$ for some tuple $M$ with $M_x \in \rho(x)$ for all
$x \in V \sqcup E \sqcup I$ (equivalently $(M_2)_x^{-1} (M_1)_x \in \rho(x)$ for all $x$). -/
def MotionEquiv {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (σ₁ σ₂ : ElemIdx Γ → G) : Prop :=
  ∀ x : ElemIdx Γ, (σ₂ x)⁻¹ * σ₁ x ∈ ρ.subgroupAt x

/-- Definitional unfolding of `MotionEquiv`. -/
theorem motionEquiv_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (σ₁ σ₂ : ElemIdx Γ → G) :
    MotionEquiv ρ σ₁ σ₂ = (∀ x : ElemIdx Γ, (σ₂ x)⁻¹ * σ₁ x ∈ ρ.subgroupAt x) := by
  rfl

@[simp]
theorem motionEquiv_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {σ₁ σ₂ : ElemIdx Γ → G} :
    MotionEquiv ρ σ₁ σ₂ ↔ ∀ x : ElemIdx Γ, (σ₂ x)⁻¹ * σ₁ x ∈ ρ.subgroupAt x := by
  rfl

/-- Characterization matching the paper's definition: $M_1 \sim M_2$ iff there exists a motion
$M$ with $M_x \in \rho(x)$ for all $x$ such that $M_1 = M_2 \circ M$. -/
theorem motionEquiv_iff_exists_comp {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {σ₁ σ₂ : ElemIdx Γ → G} :
    MotionEquiv ρ σ₁ σ₂ ↔
      ∃ τ : ElemIdx Γ → G, IsMotion ρ τ ∧ (∀ x, τ x ∈ ρ.subgroupAt x) ∧
        ∀ x, σ₁ x = σ₂ x * τ x := by
  constructor
  · intro h
    refine ⟨fun x ↦ (σ₂ x)⁻¹ * σ₁ x, isMotion_of_forall_mem h, h, fun x ↦ by simp⟩
  · rintro ⟨τ, _, hτ, heq⟩ x
    rw [heq x]
    simpa using hτ x

theorem MotionEquiv.refl {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (σ : ElemIdx Γ → G) : MotionEquiv ρ σ σ := by
  intro x
  simp

theorem MotionEquiv.symm {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {σ₁ σ₂ : ElemIdx Γ → G} (h : MotionEquiv ρ σ₁ σ₂) : MotionEquiv ρ σ₂ σ₁ := by
  intro x
  have hx := (ρ.subgroupAt x).inv_mem (h x)
  simpa [mul_assoc] using hx

theorem MotionEquiv.trans {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {σ₁ σ₂ σ₃ : ElemIdx Γ → G} (h₁₂ : MotionEquiv ρ σ₁ σ₂) (h₂₃ : MotionEquiv ρ σ₂ σ₃) :
    MotionEquiv ρ σ₁ σ₃ := by
  intro x
  have hx := (ρ.subgroupAt x).mul_mem (h₂₃ x) (h₁₂ x)
  simpa [mul_assoc] using hx

theorem equivalence_motionEquiv {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    Equivalence (MotionEquiv ρ) :=
  ⟨MotionEquiv.refl ρ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem MotionEquiv.conjRealisation_eq {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {σ₁ σ₂ : ElemIdx Γ → G} (h : MotionEquiv ρ σ₁ σ₂) :
    conjRealisation ρ σ₁ = conjRealisation ρ σ₂ := by
  ext x g
  have hx : (σ₂ (Sum.inl x))⁻¹ * σ₁ (Sum.inl x) ∈ ρ.subgroup x := by
    simpa [Realisation.subgroupAt_inl] using h (Sum.inl x)
  simp only [conjRealisation_subgroup]
  rw [conjSubgroup_eq_of_inv_mul_mem hx]

/-- The subtype of all motions of a realisation `ρ`. -/
abbrev Motion {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) : Type _ :=
  { σ : ElemIdx Γ → G // IsMotion ρ σ }

/-- The setoid of motion equivalence $\sim$ on `Motion ρ`. -/
def motionSetoid {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) : Setoid (Motion ρ) where
  r M₁ M₂ := MotionEquiv ρ M₁.1 M₂.1
  iseqv :=
    ⟨fun M ↦ MotionEquiv.refl ρ M.1,
     fun h ↦ h.symm,
     fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional unfolding of `motionSetoid`. -/
theorem motionSetoid_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    motionSetoid ρ =
      { r := fun M₁ M₂ ↦ MotionEquiv ρ M₁.1 M₂.1
        iseqv :=
          ⟨fun M ↦ MotionEquiv.refl ρ M.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ } := by
  rfl

@[simp]
theorem motionSetoid_r {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (M₁ M₂ : Motion ρ) :
    (motionSetoid ρ).r M₁ M₂ ↔ MotionEquiv ρ M₁.1 M₂.1 := by
  rfl

/-- Two graph-of-groups realisations $\rho_1, \rho_2$ of $\Gamma$ in $G$ are congruent if there
exists $\sigma \in G$ such that $\rho_1(x)^\sigma = \rho_2(x)$ for all $x \in V \sqcup E$. -/
def AreCongruent {Γ : IncidenceHypergraph V E} (ρ₁ ρ₂ : Realisation Γ G) : Prop :=
  ∃ σ : G, conjRealisation ρ₁ (trivialMotion σ) = ρ₂

/-- Definitional unfolding of `AreCongruent`. -/
theorem areCongruent_def {Γ : IncidenceHypergraph V E} (ρ₁ ρ₂ : Realisation Γ G) :
    AreCongruent ρ₁ ρ₂ = (∃ σ : G, conjRealisation ρ₁ (trivialMotion σ) = ρ₂) := by
  rfl

theorem areCongruent_iff {Γ : IncidenceHypergraph V E} {ρ₁ ρ₂ : Realisation Γ G} :
    AreCongruent ρ₁ ρ₂ ↔ ∃ σ : G, ∀ x : V ⊕ E, conjSubgroup σ (ρ₁.subgroup x) = ρ₂.subgroup x := by
  rw [areCongruent_def]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, fun x ↦ by simpa using congrArg (fun ρ ↦ ρ.subgroup x) hσ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    ext x g
    simpa using congrArg (fun H : Subgroup G ↦ g ∈ H) (hσ x)

theorem AreCongruent.refl {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    AreCongruent ρ ρ :=
  ⟨1, by ext x g; simp⟩

theorem AreCongruent.symm {Γ : IncidenceHypergraph V E} {ρ₁ ρ₂ : Realisation Γ G}
    (h : AreCongruent ρ₁ ρ₂) : AreCongruent ρ₂ ρ₁ := by
  rcases areCongruent_iff.mp h with ⟨σ, hσ⟩
  refine areCongruent_iff.mpr ⟨σ⁻¹, fun x ↦ ?_⟩
  rw [← hσ x, conjSubgroup_inv_conjSubgroup]

theorem AreCongruent.trans {Γ : IncidenceHypergraph V E} {ρ₁ ρ₂ ρ₃ : Realisation Γ G}
    (h₁₂ : AreCongruent ρ₁ ρ₂) (h₂₃ : AreCongruent ρ₂ ρ₃) : AreCongruent ρ₁ ρ₃ := by
  rcases areCongruent_iff.mp h₁₂ with ⟨σ, hσ⟩
  rcases areCongruent_iff.mp h₂₃ with ⟨τ, hτ⟩
  refine areCongruent_iff.mpr ⟨τ * σ, fun x ↦ ?_⟩
  rw [conjSubgroup_mul, hσ x, hτ x]

/-- A graph-of-groups realisation $\rho(\Gamma)$ is globally rigid if for every motion $M$ of
$\rho$, the resulting realisation $\rho^M$ is congruent to $\rho$. -/
def IsGloballyRigid {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) : Prop :=
  ∀ σ : ElemIdx Γ → G, IsMotion ρ σ → AreCongruent ρ (conjRealisation ρ σ)

/-- Definitional unfolding of `IsGloballyRigid`. -/
theorem isGloballyRigid_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    IsGloballyRigid ρ =
      (∀ σ : ElemIdx Γ → G, IsMotion ρ σ → AreCongruent ρ (conjRealisation ρ σ)) := by
  rfl

@[simp]
theorem isGloballyRigid_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G} :
    IsGloballyRigid ρ ↔
      ∀ σ : ElemIdx Γ → G, IsMotion ρ σ → AreCongruent ρ (conjRealisation ρ σ) := by
  rfl

end Realisation

end Papers.arxiv_2305_07588
