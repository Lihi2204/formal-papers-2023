module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wei, "Cohen-Macaulay weighted chordal
   graphs", arXiv:2309.02414, https://arxiv.org/abs/2309.02414. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

/-!
# Core Definitions for Cohen–Macaulay Weighted Chordal Graphs

This module defines the fundamental objects from Sections 1–3 of Shuai Wei,
*Cohen-Macaulay Weighted Chordal Graphs* (`arXiv:2309.02414`):

- `WeightedGraph V`: a simple graph equipped with a symmetric positive integer edge-weight function
  `λ : E(G) → ℕ₊`.
- `WeightedGraph.weightedEdgeIdeal`: the weighted edge ideal
  `I(G_λ) = (X_i^{λ(ij)} X_j^{λ(ij)} | ij ∈ E(G)) ⊆ K[X_v | v ∈ V]`.
- `WeightedGraph.IsCohenMacaulayOver` and `WeightedGraph.IsCohenMacaulay`: Cohen–Macaulayness of
  `K[X_v | v ∈ V] / I(G_λ)` over a fixed field `K` or over all fields.
- `WeightedVertexCover`, the Paulsen–Sather-Wagstaff partial order, minimality, and
  `WeightedGraph.IsUnmixed`.
- `IsFreeVertex`, `IsFreeFacet`, and the equivalence `isFreeVertex_iff_isSimplicial`.
- `RootedSpanningForest`, parent/child/leaf/inner predicates, and the forbidden-forest condition
  (`HasForbiddenForest`, `SatisfiesNoForbiddenForest`) of Theorem 3.1.
-/

namespace Papers.arxiv_2309_02414

public section

open MvPolynomial

/-! ### Weighted graphs and weighted edge ideals -/

/-- A finite simple graph equipped with a symmetric positive integer edge-weight function
`weight : V → V → ℕ` (positive on adjacent pairs). -/
structure WeightedGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- Edge weight function (evaluated on pairs of vertices). -/
  weight : V → V → ℕ
  /-- Symmetry of edge weights. -/
  weight_symm : ∀ u v : V, weight u v = weight v u
  /-- Positivity of weights on edges of `graph`. -/
  weight_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < weight u v

namespace WeightedGraph

variable {V : Type*} (G : WeightedGraph V)

/-- The weighted edge ideal `I(G_λ) = (X_u^{λ(uv)} X_v^{λ(uv)} | uv ∈ E(G))` in
`MvPolynomial V R`. -/
noncomputable def weightedEdgeIdeal (R : Type*) [CommRing R] : Ideal (MvPolynomial V R) :=
  Ideal.span
    {f : MvPolynomial V R |
      ∃ u v : V, G.graph.Adj u v ∧
        f = X u ^ G.weight u v * X v ^ G.weight u v}

/-- Definitional unfolding of `weightedEdgeIdeal`. -/
theorem weightedEdgeIdeal_def (R : Type*) [CommRing R] :
    G.weightedEdgeIdeal R =
      Ideal.span
        {f : MvPolynomial V R |
          ∃ u v : V, G.graph.Adj u v ∧
            f = X u ^ G.weight u v * X v ^ G.weight u v} := by
  rfl

/-- Every edge monomial `X u ^ λ(uv) * X v ^ λ(uv)` belongs to `G.weightedEdgeIdeal R`. -/
theorem edge_monomial_mem_weightedEdgeIdeal (R : Type*) [CommRing R]
    {u v : V} (h : G.graph.Adj u v) :
    (X u : MvPolynomial V R) ^ G.weight u v * X v ^ G.weight u v ∈ G.weightedEdgeIdeal R :=
  Ideal.subset_span ⟨u, v, h, rfl⟩

/-- `G` is Cohen–Macaulay over a field `K` if `K[X_v | v ∈ V] / I(G_λ)` is a Cohen–Macaulay ring. -/
def IsCohenMacaulayOver (K : Type*) [Field K] : Prop :=
  TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ G.weightedEdgeIdeal K)

/-- Definitional characterization of `IsCohenMacaulayOver`. -/
theorem isCohenMacaulayOver_def (K : Type*) [Field K] :
    G.IsCohenMacaulayOver K ↔
      TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ G.weightedEdgeIdeal K) := by
  rfl

/-- `G` is Cohen–Macaulay (at field universe `u`) if it is Cohen–Macaulay over every field `K`. -/
def IsCohenMacaulay.{u, v} {V : Type v} (G : WeightedGraph V) : Prop :=
  ∀ (K : Type u) [Field K], G.IsCohenMacaulayOver K

/-- Definitional characterization of `IsCohenMacaulay`. -/
theorem isCohenMacaulay_def.{u, v} {V : Type v} (G : WeightedGraph V) :
    G.IsCohenMacaulay.{u} ↔ ∀ (K : Type u) [Field K], G.IsCohenMacaulayOver K := by
  rfl

/-- A weighted graph is chordal if its underlying simple graph is chordal. -/
def IsChordal : Prop :=
  G.graph.IsChordal

/-- Definitional characterization of `WeightedGraph.IsChordal`. -/
theorem isChordal_def : G.IsChordal ↔ G.graph.IsChordal := by
  rfl

end WeightedGraph

/-! ### Weighted vertex covers, order, minimality, and unmixedness -/

/-- A weighted vertex cover `(V', δ')` of a weighted graph `G` (Definition 2.7 / Paulsen–
Sather-Wagstaff Def. 1.4): a finite subset `verts ⊆ V` and positive weights `delta : V → ℕ` on
`verts` such that every edge `uv` has `u ∈ verts ∧ delta u ≤ λ(uv)` or
`v ∈ verts ∧ delta v ≤ λ(uv)`. -/
structure WeightedVertexCover {V : Type*} (G : WeightedGraph V) where
  /-- The underlying set of covered vertices. -/
  verts : Finset V
  /-- Vertex weights (positive on `verts`). -/
  delta : V → ℕ
  /-- Positivity of `delta` on `verts`. -/
  delta_pos : ∀ v ∈ verts, 0 < delta v
  /-- Every edge of `G` is covered by at least one endpoint with weight `≤ λ(uv)`. -/
  covers : ∀ ⦃u v : V⦄, G.graph.Adj u v →
    (u ∈ verts ∧ delta u ≤ G.weight u v) ∨ (v ∈ verts ∧ delta v ≤ G.weight u v)

namespace WeightedVertexCover

variable {V : Type*} {G : WeightedGraph V}

/-- Note 2.8: the support `c.verts` of any weighted vertex cover is a vertex cover of `G.graph`. -/
theorem isVertexCover_verts (c : WeightedVertexCover G) :
    G.graph.IsVertexCover (c.verts : Set V) := by
  intro u v huv
  rcases c.covers huv with ⟨hu, _⟩ | ⟨hv, _⟩
  · exact Or.inl hu
  · exact Or.inr hv

/-- The Paulsen–Sather-Wagstaff order on weighted vertex covers (Definition 2.9):
`(V₂', δ₂') ≤ (V₁', δ₁')` iff `V₂' ⊆ V₁'` and `δ₂' ≥ δ₁'` on `V₂'`. -/
def Le (c₂ c₁ : WeightedVertexCover G) : Prop :=
  c₂.verts ⊆ c₁.verts ∧ ∀ v ∈ c₂.verts, c₁.delta v ≤ c₂.delta v

/-- Definitional unfolding of `WeightedVertexCover.Le`. -/
theorem le_def (c₂ c₁ : WeightedVertexCover G) :
    c₂.Le c₁ ↔ c₂.verts ⊆ c₁.verts ∧ ∀ v ∈ c₂.verts, c₁.delta v ≤ c₂.delta v := by
  rfl

/-- Reflexivity of `WeightedVertexCover.Le`. -/
theorem le_refl (c : WeightedVertexCover G) : c.Le c :=
  ⟨Finset.Subset.refl _, fun _ _ ↦ Nat.le_refl _⟩

/-- Transitivity of `WeightedVertexCover.Le`. -/
theorem le_trans {c₁ c₂ c₃ : WeightedVertexCover G} (h₁₂ : c₁.Le c₂) (h₂₃ : c₂.Le c₃) :
    c₁.Le c₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun v hv ↦ (h₂₃.2 v (h₁₂.1 hv)).trans (h₁₂.2 v hv)⟩

/-- Two weighted vertex covers are equivalent if they have the same support and agree on it. -/
def Equiv (c₁ c₂ : WeightedVertexCover G) : Prop :=
  c₁.verts = c₂.verts ∧ ∀ v ∈ c₁.verts, c₁.delta v = c₂.delta v

/-- Definitional unfolding of `WeightedVertexCover.Equiv`. -/
theorem equiv_def (c₁ c₂ : WeightedVertexCover G) :
    c₁.Equiv c₂ ↔ c₁.verts = c₂.verts ∧ ∀ v ∈ c₁.verts, c₁.delta v = c₂.delta v := by
  rfl

/-- Strict order: `c₂ < c₁` iff `c₂ ≤ c₁` and `c₂` is not equivalent to `c₁`. -/
def Lt (c₂ c₁ : WeightedVertexCover G) : Prop :=
  c₂.Le c₁ ∧ ¬ c₂.Equiv c₁

/-- Definitional unfolding of `WeightedVertexCover.Lt`. -/
theorem lt_def (c₂ c₁ : WeightedVertexCover G) :
    c₂.Lt c₁ ↔ c₂.Le c₁ ∧ ¬ c₂.Equiv c₁ := by
  rfl

/-- A weighted vertex cover `c` is minimal if every cover `c' ≤ c` is equivalent to `c`
(same support and same weights on the support). -/
def IsMinimal (c : WeightedVertexCover G) : Prop :=
  ∀ c' : WeightedVertexCover G, c'.Le c → c'.Equiv c

/-- Definitional unfolding of `WeightedVertexCover.IsMinimal`. -/
theorem isMinimal_def (c : WeightedVertexCover G) :
    c.IsMinimal ↔ ∀ c' : WeightedVertexCover G, c'.Le c → c'.Equiv c := by
  rfl

/-- Characterization of minimality via non-existence of strictly smaller covers. -/
theorem isMinimal_iff_not_exists_lt (c : WeightedVertexCover G) :
    c.IsMinimal ↔ ¬ ∃ c' : WeightedVertexCover G, c'.Lt c := by
  constructor
  · rintro h ⟨c', hle, hne⟩
    exact hne (h c' hle)
  · intro h c' hle
    by_contra hne
    exact h ⟨c', hle, hne⟩

/-- The exponent vector `V →₀ ℕ` associated to a weighted vertex cover: `c.delta v` on `c.verts`
and `0` outside `c.verts`. -/
noncomputable def toFinsupp [DecidableEq V] (c : WeightedVertexCover G) : V →₀ ℕ :=
  Finsupp.onFinset c.verts (fun v ↦ if v ∈ c.verts then c.delta v else 0) (by
    intro v hv
    by_contra h
    exact hv (by simp [h]))

/-- Evaluation of `c.toFinsupp`. -/
@[simp]
theorem toFinsupp_apply [DecidableEq V] (c : WeightedVertexCover G) (v : V) :
    c.toFinsupp v = if v ∈ c.verts then c.delta v else 0 := by
  rfl

/-- Support of `c.toFinsupp` equals `c.verts`. -/
@[simp]
theorem support_toFinsupp [DecidableEq V] (c : WeightedVertexCover G) :
    c.toFinsupp.support = c.verts := by
  ext v
  simp only [Finsupp.mem_support_iff, toFinsupp_apply]
  by_cases hv : v ∈ c.verts
  · simp [hv, (c.delta_pos v hv).ne']
  · simp [hv]

/-- Two covers are equivalent iff their `toFinsupp` exponent vectors are equal. -/
theorem equiv_iff_toFinsupp_eq [DecidableEq V] {c₁ c₂ : WeightedVertexCover G} :
    c₁.Equiv c₂ ↔ c₁.toFinsupp = c₂.toFinsupp := by
  constructor
  · rintro ⟨hv, hd⟩
    ext v
    simp only [toFinsupp_apply]
    by_cases h : v ∈ c₁.verts
    · simp [h, hv ▸ h, hd v h]
    · simp [h, hv ▸ h]
  · intro h
    have hv : c₁.verts = c₂.verts := by
      rw [← c₁.support_toFinsupp, ← c₂.support_toFinsupp, h]
    refine ⟨hv, fun v hmem ↦ ?_⟩
    have := congr_fun (congr_arg DFunLike.coe h) v
    simpa [toFinsupp_apply, hmem, hv ▸ hmem] using this

end WeightedVertexCover

/-- A weighted graph `G` is unmixed if all minimal weighted vertex covers of `G` have the same
cardinality (Definition 2.9). -/
def WeightedGraph.IsUnmixed {V : Type*} (G : WeightedGraph V) : Prop :=
  ∀ c₁ c₂ : WeightedVertexCover G, c₁.IsMinimal → c₂.IsMinimal →
    c₁.verts.card = c₂.verts.card

/-- Definitional unfolding of `WeightedGraph.IsUnmixed`. -/
theorem WeightedGraph.isUnmixed_def {V : Type*} (G : WeightedGraph V) :
    G.IsUnmixed ↔ ∀ c₁ c₂ : WeightedVertexCover G, c₁.IsMinimal → c₂.IsMinimal →
      c₁.verts.card = c₂.verts.card := by
  rfl

/-- An unweighted graph `G` is unmixed if all minimal vertex covers of `G` have the same
cardinality. -/
def IsUnmixedGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ C₁ C₂ : Finset V,
    Minimal (fun C : Finset V ↦ G.IsVertexCover (C : Set V)) C₁ →
    Minimal (fun C : Finset V ↦ G.IsVertexCover (C : Set V)) C₂ →
    C₁.card = C₂.card

/-- Definitional unfolding of `IsUnmixedGraph`. -/
theorem isUnmixedGraph_def {V : Type*} (G : SimpleGraph V) :
    IsUnmixedGraph G ↔
      ∀ C₁ C₂ : Finset V,
        Minimal (fun C : Finset V ↦ G.IsVertexCover (C : Set V)) C₁ →
        Minimal (fun C : Finset V ↦ G.IsVertexCover (C : Set V)) C₂ →
        C₁.card = C₂.card := by
  rfl

/-! ### Free vertices, simplicial vertices, and free-vertex facets -/

/-- A vertex `v` is free in `G` (Definition 2.5 / Herzog–Hibi–Zheng) if it belongs to a unique
maximal clique (facet of the clique complex `Δ(G)`). -/
def IsFreeVertex {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃! F : Finset V, Maximal G.IsClique (F : Set V) ∧ v ∈ F

/-- Definitional unfolding of `IsFreeVertex`. -/
theorem isFreeVertex_def {V : Type*} (G : SimpleGraph V) (v : V) :
    IsFreeVertex G v ↔ ∃! F : Finset V, Maximal G.IsClique (F : Set V) ∧ v ∈ F := by
  rfl

/-- A finite vertex set `F` is a free-vertex facet of `G` if `F` is a maximal clique of `G`
containing at least one free vertex. -/
def IsFreeFacet {V : Type*} (G : SimpleGraph V) (F : Finset V) : Prop :=
  Maximal G.IsClique (F : Set V) ∧ ∃ v ∈ F, IsFreeVertex G v

/-- Definitional unfolding of `IsFreeFacet`. -/
theorem isFreeFacet_def {V : Type*} (G : SimpleGraph V) (F : Finset V) :
    IsFreeFacet G F ↔ Maximal G.IsClique (F : Set V) ∧ ∃ v ∈ F, IsFreeVertex G v := by
  rfl

/-- Every finite clique in a finite simple graph extends to a maximal clique. -/
theorem exists_maximal_clique_superset {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsClique (S : Set V)) :
    ∃ F : Finset V, S ⊆ F ∧ Maximal G.IsClique (F : Set V) := by
  classical
  let P : Set (Finset V) := {T : Finset V | S ⊆ T ∧ G.IsClique (T : Set V)}
  have hPne : P.Nonempty := ⟨S, Finset.Subset.refl S, hS⟩
  obtain ⟨F, ⟨hSF, hFcl⟩, hFmax⟩ := Set.Finite.exists_maximal (Set.toFinite P) hPne
  refine ⟨F, hSF, hFcl, fun T hTcl hFT ↦ ?_⟩
  let Tfin : Finset V := T.toFinite.toFinset
  have hTcoe : (Tfin : Set V) = T := Set.Finite.coe_toFinset _
  have hTmem : Tfin ∈ P := by
    refine ⟨?_, hTcoe.symm ▸ hTcl⟩
    intro x hx
    rw [← Finset.mem_coe, hTcoe]
    exact hFT (hSF hx)
  have hFTfin : F ⊆ Tfin := by
    intro x hx
    rw [← Finset.mem_coe, hTcoe]
    exact hFT hx
  have hle : Tfin ⊆ F := hFmax hTmem hFTfin
  intro x hx
  have hx' : x ∈ Tfin := by rwa [← Finset.mem_coe, hTcoe]
  exact hle hx'

/-- Closed neighborhood of a vertex `v` as a `Finset`. -/
noncomputable def closedNbhd {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact insert v (Finset.univ.filter (G.Adj v))

/-- Membership characterization for `closedNbhd`. -/
@[simp]
theorem mem_closedNbhd_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v x : V} :
    x ∈ closedNbhd G v ↔ x = v ∨ G.Adj v x := by
  classical
  simp [closedNbhd]

/-- In a finite simple graph, a vertex is free iff it is simplicial (its neighborhood is a
clique). -/
theorem isFreeVertex_iff_isSimplicial {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} :
    IsFreeVertex G v ↔ G.IsSimplicial v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨F, ⟨hFmax, hvF⟩, hFuniq⟩
    rw [SimpleGraph.isSimplicial_iff]
    intro x hx y hy hxy
    have hxcl : G.IsClique (({v, x} : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hx
      · exact hx.symm
      · exact (hab rfl).elim
    obtain ⟨Fx, hsubx, hFxmax⟩ := exists_maximal_clique_superset hxcl
    have hFx_eq : Fx = F := hFuniq Fx ⟨hFxmax, hsubx (by simp)⟩
    have hxF : x ∈ F := hFx_eq ▸ hsubx (by simp)
    have hycl : G.IsClique (({v, y} : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hy
      · exact hy.symm
      · exact (hab rfl).elim
    obtain ⟨Fy, hsuby, hFymax⟩ := exists_maximal_clique_superset hycl
    have hFy_eq : Fy = F := hFuniq Fy ⟨hFymax, hsuby (by simp)⟩
    have hyF : y ∈ F := hFy_eq ▸ hsuby (by simp)
    exact hFmax.1 hxF hyF hxy
  · intro hsimp
    have hcl : G.IsClique (closedNbhd G v : Set V) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, mem_closedNbhd_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hb
      · exact ha.symm
      · exact hsimp ha hb hab
    have hmax : Maximal G.IsClique (closedNbhd G v : Set V) := by
      refine ⟨hcl, fun T hTcl hsub x hxT ↦ ?_⟩
      rw [Finset.mem_coe, mem_closedNbhd_iff]
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (hTcl (hsub (by simp)) hxT (Ne.symm hxv))
    refine ⟨closedNbhd G v, ⟨hmax, by simp⟩, fun F ⟨hFmax, hvF⟩ ↦ ?_⟩
    have hFsub : (F : Set V) ⊆ (closedNbhd G v : Set V) := by
      intro x hxF
      rw [Finset.mem_coe, mem_closedNbhd_iff]
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (hFmax.1 hvF hxF (Ne.symm hxv))
    have hsubF : (closedNbhd G v : Set V) ⊆ (F : Set V) := hFmax.2 hcl hFsub
    exact Finset.coe_inj.mp (Set.Subset.antisymm hFsub hsubF)

/-- If `v` is a free vertex in a maximal clique `F`, then `F = closedNbhd G v`. -/
theorem eq_closedNbhd_of_isFreeVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset V} {v : V} (hF : Maximal G.IsClique (F : Set V)) (hvF : v ∈ F)
    (hv : IsFreeVertex G v) : F = closedNbhd G v := by
  have hsimp := isFreeVertex_iff_isSimplicial.mp hv
  obtain ⟨F₀, _, huniq⟩ := hv
  have hcl : G.IsClique (closedNbhd G v : Set V) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, mem_closedNbhd_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hb
    · exact ha.symm
    · exact hsimp ha hb hab
  have hmax : Maximal G.IsClique (closedNbhd G v : Set V) := by
    refine ⟨hcl, fun T hTcl hsub x hxT ↦ ?_⟩
    rw [Finset.mem_coe, mem_closedNbhd_iff]
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr (hTcl (hsub (by simp)) hxT (Ne.symm hxv))
  exact (huniq F ⟨hF, hvF⟩).trans (huniq (closedNbhd G v) ⟨hmax, by simp⟩).symm

/-- A free vertex `v ∈ F` of a maximal clique `F` has all its neighbors inside `F`. -/
theorem adj_mem_of_isFreeVertex {V : Type*} [Finite V] {G : SimpleGraph V}
    {F : Finset V} {v u : V} (hF : Maximal G.IsClique (F : Set V)) (hvF : v ∈ F)
    (hv : IsFreeVertex G v) (hvu : G.Adj v u) : u ∈ F := by
  have : Fintype V := Fintype.ofFinite V
  rw [eq_closedNbhd_of_isFreeVertex hF hvF hv, mem_closedNbhd_iff]
  exact Or.inr hvu

/-- The condition (4) of Theorem 3.1: `V` is the disjoint union of the free-vertex facets of `G`. -/
def FreeFacetsPartition {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ F₁ F₂ : Finset V, IsFreeFacet G F₁ → IsFreeFacet G F₂ → F₁ ≠ F₂ → Disjoint F₁ F₂) ∧
    (∀ v : V, ∃ F : Finset V, IsFreeFacet G F ∧ v ∈ F)

/-- Definitional unfolding of `FreeFacetsPartition`. -/
theorem freeFacetsPartition_def {V : Type*} (G : SimpleGraph V) :
    FreeFacetsPartition G ↔
      (∀ F₁ F₂ : Finset V, IsFreeFacet G F₁ → IsFreeFacet G F₂ → F₁ ≠ F₂ → Disjoint F₁ F₂) ∧
        (∀ v : V, ∃ F : Finset V, IsFreeFacet G F ∧ v ∈ F) := by
  rfl

/-! ### Rooted spanning forests and the forbidden-forest condition of Theorem 3.1 -/

/-- A rooted spanning forest of the induced subgraph `G[F]` (Definitions 2.3–2.4): an acyclic
spanning subgraph `forest ≤ G.induce F` together with a set `roots ⊆ F` choosing exactly one
root in each connected component. -/
structure RootedSpanningForest {V : Type*} (G : SimpleGraph V) (F : Finset V) where
  /-- The underlying acyclic graph on vertex set `F`. -/
  forest : SimpleGraph F
  /-- Every edge of the forest is an edge of `G[F]`. -/
  le_induce : forest ≤ G.induce (F : Set V)
  /-- Acyclicity of the forest. -/
  isAcyclic : forest.IsAcyclic
  /-- The set of designated roots (one per connected component). -/
  roots : Finset F
  /-- Every vertex in `F` is reachable in `forest` from a unique root in `roots`. -/
  existsUnique_root : ∀ x : F, ∃! r : F, r ∈ roots ∧ forest.Reachable r x

namespace RootedSpanningForest

variable {V : Type*} {G : SimpleGraph V} {F : Finset V} (ℱ : RootedSpanningForest G F)

/-- The unique root of the component of `ℱ` containing `x`. -/
noncomputable def rootOf (x : F) : F :=
  (ℱ.existsUnique_root x).choose

/-- `rootOf x` belongs to `ℱ.roots`. -/
theorem rootOf_mem_roots (x : F) : ℱ.rootOf x ∈ ℱ.roots :=
  (ℱ.existsUnique_root x).choose_spec.1.1

/-- `x` is reachable from `ℱ.rootOf x` in `ℱ.forest`. -/
theorem rootOf_reachable (x : F) : ℱ.forest.Reachable (ℱ.rootOf x) x :=
  (ℱ.existsUnique_root x).choose_spec.1.2

/-- Uniqueness of `rootOf x`. -/
theorem eq_rootOf {x r : F} (hr : r ∈ ℱ.roots) (hreach : ℱ.forest.Reachable r x) :
    r = ℱ.rootOf x :=
  (ℱ.existsUnique_root x).choose_spec.2 r ⟨hr, hreach⟩

/-- If `r ∈ ℱ.roots`, then `ℱ.rootOf r = r`. -/
@[simp]
theorem rootOf_of_mem_roots {r : F} (hr : r ∈ ℱ.roots) : ℱ.rootOf r = r :=
  (ℱ.eq_rootOf hr (SimpleGraph.Reachable.refl r)).symm

/-- Adjacent vertices in `ℱ.forest` lie in the same component (have the same root). -/
theorem rootOf_eq_of_adj {u v : F} (h : ℱ.forest.Adj u v) : ℱ.rootOf u = ℱ.rootOf v :=
  ℱ.eq_rootOf (ℱ.rootOf_mem_roots u) ((ℱ.rootOf_reachable u).trans h.reachable)

/-- The unique path in `ℱ.forest` from `ℱ.rootOf x` to `x`. -/
noncomputable def pathFromRoot (x : F) : ℱ.forest.Path (ℱ.rootOf x) x := by
  classical
  exact (ℱ.rootOf_reachable x).some.toPath

/-- Uniqueness of any path from `ℱ.rootOf x` to `x`. -/
theorem eq_pathFromRoot {x : F} (p : ℱ.forest.Path (ℱ.rootOf x) x) :
    p = ℱ.pathFromRoot x :=
  (ℱ.isAcyclic.subsingleton_path _ _).elim p (ℱ.pathFromRoot x)

/-- The length of `pathFromRoot x` equals the graph distance `dist (rootOf x) x`. -/
theorem pathFromRoot_length_eq_dist (x : F) :
    (ℱ.pathFromRoot x).1.length = ℱ.forest.dist (ℱ.rootOf x) x := by
  classical
  obtain ⟨q, hq⟩ := (ℱ.rootOf_reachable x).exists_walk_length_eq_dist
  have hle : (ℱ.pathFromRoot x).1.length ≤ q.length := by
    have hsub : q.toPath = ℱ.pathFromRoot x := ℱ.eq_pathFromRoot q.toPath
    rw [← hsub]
    exact SimpleGraph.Walk.length_bypass_le_length q
  have hge : ℱ.forest.dist (ℱ.rootOf x) x ≤ (ℱ.pathFromRoot x).1.length :=
    SimpleGraph.dist_le (ℱ.pathFromRoot x).1
  omega

/-- `u` is the `ℱ`-parent of `v` (Definition 2.4): `u` and `v` are adjacent in `ℱ.forest` and
`u` lies one step closer to the component root than `v`. -/
def IsParentOf (u v : F) : Prop :=
  ℱ.forest.Adj u v ∧
    ℱ.forest.dist (ℱ.rootOf u) u + 1 = ℱ.forest.dist (ℱ.rootOf v) v

/-- Definitional unfolding of `IsParentOf`. -/
theorem isParentOf_def (u v : F) :
    ℱ.IsParentOf u v ↔
      ℱ.forest.Adj u v ∧
        ℱ.forest.dist (ℱ.rootOf u) u + 1 = ℱ.forest.dist (ℱ.rootOf v) v := by
  rfl

/-- If `u` is adjacent to `v` in `ℱ.forest`, then either `u` is the parent of `v` or `v` is the
parent of `u`. -/
theorem isParentOf_or_isParentOf_of_adj {u v : F} (h : ℱ.forest.Adj u v) :
    ℱ.IsParentOf u v ∨ ℱ.IsParentOf v u := by
  have hroot : ℱ.rootOf u = ℱ.rootOf v := ℱ.rootOf_eq_of_adj h
  rcases ℱ.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable (ℱ.rootOf u) h
      (ℱ.rootOf_reachable u) with hd | hd
  · right
    exact ⟨h.symm, by rw [← hroot]; omega⟩
  · left
    exact ⟨h, by rw [← hroot]; omega⟩

/-- A root has no parent. -/
theorem not_isParentOf_of_mem_roots {r : F} (hr : r ∈ ℱ.roots) (u : F) :
    ¬ ℱ.IsParentOf u r := by
  intro ⟨_, hdist⟩
  rw [ℱ.rootOf_of_mem_roots hr, SimpleGraph.dist_self] at hdist
  omega

/-- Every non-root vertex has a unique parent in `ℱ`. -/
theorem existsUnique_parent_of_not_mem_roots {v : F} (hv : v ∉ ℱ.roots) :
    ∃! u : F, ℱ.IsParentOf u v := by
  classical
  have hne : ℱ.rootOf v ≠ v := fun h ↦ hv (h ▸ ℱ.rootOf_mem_roots v)
  let pv := (ℱ.pathFromRoot v).1
  have hpv_ne : ¬ pv.Nil := fun hnil ↦ hne (SimpleGraph.Walk.Nil.eq hnil)
  let u := pv.penultimate
  have huv : ℱ.forest.Adj u v := SimpleGraph.Walk.adj_penultimate hpv_ne
  have hroot : ℱ.rootOf u = ℱ.rootOf v := ℱ.rootOf_eq_of_adj huv
  have hdist_u : ℱ.forest.dist (ℱ.rootOf v) u + 1 = ℱ.forest.dist (ℱ.rootOf v) v := by
    have hpen_mem : u ∈ pv.support :=
      List.mem_of_mem_dropLast (SimpleGraph.Walk.penultimate_mem_dropLast_support hpv_ne)
    have hlt : (pv.takeUntil u hpen_mem).length < pv.length :=
      SimpleGraph.Walk.length_takeUntil_lt_length hpen_mem huv.ne
    have hle : ℱ.forest.dist (ℱ.rootOf v) u ≤ (pv.takeUntil u hpen_mem).length :=
      SimpleGraph.dist_le _
    have hlen_v : pv.length = ℱ.forest.dist (ℱ.rootOf v) v := ℱ.pathFromRoot_length_eq_dist v
    rcases ℱ.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable (ℱ.rootOf v) huv
        (hroot ▸ ℱ.rootOf_reachable u) with hd | hd <;> omega
  have hpar : ℱ.IsParentOf u v := ⟨huv, by rw [hroot]; exact hdist_u⟩
  refine ⟨u, hpar, fun u' hu' ↦ ?_⟩
  have hru' : ℱ.rootOf u' = ℱ.rootOf v := ℱ.rootOf_eq_of_adj hu'.1
  let pu' : ℱ.forest.Walk (ℱ.rootOf v) u' := (ℱ.pathFromRoot u').1.copy hru' rfl
  have hpu'_path : pu'.IsPath := by
    simp [pu']
  have hv_not : v ∉ pu'.support := by
    intro hmem
    have hle : ℱ.forest.dist (ℱ.rootOf v) v ≤ (pu'.takeUntil v hmem).length :=
      SimpleGraph.dist_le _
    have hlt : (pu'.takeUntil v hmem).length < pu'.length :=
      SimpleGraph.Walk.length_takeUntil_lt_length hmem hu'.1.ne.symm
    have hlen_u' : pu'.length = ℱ.forest.dist (ℱ.rootOf v) u' := by
      simpa [pu', hru'] using ℱ.pathFromRoot_length_eq_dist u'
    have := hu'.2
    rw [hru'] at this
    omega
  have hcat_path : (pu'.concat hu'.1).IsPath := hpu'_path.concat hv_not hu'.1
  have hcat_eq : pu'.concat hu'.1 = pv :=
    congrArg Subtype.val (ℱ.eq_pathFromRoot ⟨pu'.concat hu'.1, hcat_path⟩)
  have hpen : (pu'.concat hu'.1).penultimate = u' := SimpleGraph.Walk.penultimate_concat pu' hu'.1
  rw [hcat_eq] at hpen
  exact hpen.symm

/-- The set of children of `u` in `ℱ`. -/
noncomputable def children (u : F) : Finset F := by
  classical
  exact Finset.univ.filter (fun w : F ↦ ℱ.IsParentOf u w)

/-- Membership in `ℱ.children u`. -/
@[simp]
theorem mem_children_iff {u w : F} :
    w ∈ ℱ.children u ↔ ℱ.IsParentOf u w := by
  classical
  simp [children]

/-- `u` is a leaf of `ℱ` if it has no children (Definition 2.4). -/
def IsLeaf (u : F) : Prop :=
  ∀ w : F, ¬ ℱ.IsParentOf u w

/-- Definitional unfolding of `IsLeaf`. -/
theorem isLeaf_def (u : F) : ℱ.IsLeaf u ↔ ∀ w : F, ¬ ℱ.IsParentOf u w := by
  rfl

/-- `u` is an inner vertex of `ℱ` if it has at least one child (Definition 2.4). -/
def IsInner (u : F) : Prop :=
  ∃ w : F, ℱ.IsParentOf u w

/-- Definitional unfolding of `IsInner`. -/
theorem isInner_def (u : F) : ℱ.IsInner u ↔ ∃ w : F, ℱ.IsParentOf u w := by
  rfl

/-- `IsInner` is the negation of `IsLeaf`. -/
theorem isInner_iff_not_isLeaf {u : F} : ℱ.IsInner u ↔ ¬ ℱ.IsLeaf u := by
  simp [isInner_def, isLeaf_def]

/-- `u` is inner iff `ℱ.children u` is nonempty. -/
theorem isInner_iff_children_nonempty {u : F} :
    ℱ.IsInner u ↔ (ℱ.children u).Nonempty := by
  simp [isInner_def, Finset.Nonempty]

end RootedSpanningForest

/-- The maximum edge weight from an inner vertex `u` to its children in `ℱ`. -/
noncomputable def maxChildWeight {V : Type*} {G : WeightedGraph V} {F : Finset V}
    (ℱ : RootedSpanningForest G.graph F) (u : F) : ℕ :=
  (ℱ.children u).sup (fun w : F ↦ G.weight u.1 w.1)

/-- Definitional unfolding of `maxChildWeight`. -/
theorem maxChildWeight_def {V : Type*} {G : WeightedGraph V} {F : Finset V}
    (ℱ : RootedSpanningForest G.graph F) (u : F) :
    maxChildWeight ℱ u = (ℱ.children u).sup (fun w : F ↦ G.weight u.1 w.1) := by
  rfl

/-- The maximum edge weight `λ(ν₀ ν₁^Y)` over all components `Y` (indexed by roots `r ∈ ℱ.roots`)
having the same external vertex `ν₀`. -/
noncomputable def maxExtRootWeight {V : Type*} [DecidableEq V] {G : WeightedGraph V} {F : Finset V}
    (ℱ : RootedSpanningForest G.graph F) (ext : F → V) (z : V) : ℕ :=
  (ℱ.roots.filter (fun r : F ↦ ext r = z)).sup (fun r : F ↦ G.weight z r.1)

/-- Definitional unfolding of `maxExtRootWeight`. -/
theorem maxExtRootWeight_def {V : Type*} [DecidableEq V] {G : WeightedGraph V} {F : Finset V}
    (ℱ : RootedSpanningForest G.graph F) (ext : F → V) (z : V) :
    maxExtRootWeight ℱ ext z =
      (ℱ.roots.filter (fun r : F ↦ ext r = z)).sup (fun r : F ↦ G.weight z r.1) := by
  rfl

/-- The forbidden rooted spanning forest condition on a facet `F` from Theorem 3.1 (lines 172–183):
there exists a rooted spanning forest `ℱ` of `G[F]` and an assignment `ext : F → V` mapping each
component root `r ∈ ℱ.roots` to an external nonfree neighbor `ν₀^r ∈ V \ F` satisfying:
- every root `r ∈ ℱ.roots` is nonfree, `ext r ∉ F`, `ext r` is nonfree, `Adj (ext r) r`;
- **(C1)** along every parent-child step `p → u → w`, weights strictly decrease from `λ(ν₀^r, r)`
  downwards;
- **(C2)** for distinct inner vertices `u ≠ v`, `λ(u, v) > min(maxChild u, maxChild v)`;
- **(C3)** for inner `u` and root `r` with `Adj u (ext r)`,
  `λ(u, ext r) > min(maxChild u, maxExtRoot (ext r))`;
- **(C4)** for roots `r, s` with `Adj (ext r) (ext s)`,
  `λ(ext r, ext s) > min(maxExtRoot (ext r), maxExtRoot (ext s))`. -/
def HasForbiddenForest {V : Type*} [DecidableEq V] (G : WeightedGraph V) (F : Finset V) : Prop :=
  ∃ (ℱ : RootedSpanningForest G.graph F) (ext : F → V),
    (∀ r ∈ ℱ.roots, ¬ IsFreeVertex G.graph r.1 ∧ ext r ∉ F ∧
      ¬ IsFreeVertex G.graph (ext r) ∧ G.graph.Adj (ext r) r.1) ∧
    (∀ r ∈ ℱ.roots, ∀ w : F, ℱ.IsParentOf r w →
      G.weight r.1 w.1 < G.weight (ext r) r.1) ∧
    (∀ u v w : F, ℱ.IsParentOf u v → ℱ.IsParentOf v w →
      G.weight v.1 w.1 < G.weight u.1 v.1) ∧
    (∀ u v : F, ℱ.IsInner u → ℱ.IsInner v → u ≠ v →
      min (maxChildWeight ℱ u) (maxChildWeight ℱ v) < G.weight u.1 v.1) ∧
    (∀ u : F, ∀ r ∈ ℱ.roots, ℱ.IsInner u → G.graph.Adj u.1 (ext r) →
      min (maxChildWeight ℱ u) (maxExtRootWeight ℱ ext (ext r)) < G.weight u.1 (ext r)) ∧
    (∀ r ∈ ℱ.roots, ∀ s ∈ ℱ.roots, G.graph.Adj (ext r) (ext s) →
      min (maxExtRootWeight ℱ ext (ext r)) (maxExtRootWeight ℱ ext (ext s)) <
        G.weight (ext r) (ext s))

/-- Definitional unfolding of `HasForbiddenForest`. -/
theorem hasForbiddenForest_def {V : Type*} [DecidableEq V] (G : WeightedGraph V) (F : Finset V) :
    HasForbiddenForest G F ↔
      ∃ (ℱ : RootedSpanningForest G.graph F) (ext : F → V),
        (∀ r ∈ ℱ.roots, ¬ IsFreeVertex G.graph r.1 ∧ ext r ∉ F ∧
          ¬ IsFreeVertex G.graph (ext r) ∧ G.graph.Adj (ext r) r.1) ∧
        (∀ r ∈ ℱ.roots, ∀ w : F, ℱ.IsParentOf r w →
          G.weight r.1 w.1 < G.weight (ext r) r.1) ∧
        (∀ u v w : F, ℱ.IsParentOf u v → ℱ.IsParentOf v w →
          G.weight v.1 w.1 < G.weight u.1 v.1) ∧
        (∀ u v : F, ℱ.IsInner u → ℱ.IsInner v → u ≠ v →
          min (maxChildWeight ℱ u) (maxChildWeight ℱ v) < G.weight u.1 v.1) ∧
        (∀ u : F, ∀ r ∈ ℱ.roots, ℱ.IsInner u → G.graph.Adj u.1 (ext r) →
          min (maxChildWeight ℱ u) (maxExtRootWeight ℱ ext (ext r)) < G.weight u.1 (ext r)) ∧
        (∀ r ∈ ℱ.roots, ∀ s ∈ ℱ.roots, G.graph.Adj (ext r) (ext s) →
          min (maxExtRootWeight ℱ ext (ext r)) (maxExtRootWeight ℱ ext (ext s)) <
            G.weight (ext r) (ext s)) := by
  rfl

/-- The standing hypothesis of Theorem 3.1 (and conclusion of Theorem 3.3): no free-vertex facet
`F` of `G` admits a forbidden rooted spanning forest. -/
def SatisfiesNoForbiddenForest {V : Type*} [DecidableEq V] (G : WeightedGraph V) : Prop :=
  ∀ F : Finset V, IsFreeFacet G.graph F → ¬ HasForbiddenForest G F

/-- Definitional unfolding of `SatisfiesNoForbiddenForest`. -/
theorem satisfiesNoForbiddenForest_def {V : Type*} [DecidableEq V] (G : WeightedGraph V) :
    SatisfiesNoForbiddenForest G ↔
      ∀ F : Finset V, IsFreeFacet G.graph F → ¬ HasForbiddenForest G F := by
  rfl

end

end Papers.arxiv_2309_02414
