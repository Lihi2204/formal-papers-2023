module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.EdgeColoring.Factorization

import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for Uniformly Resolvable $5$-Star Decompositions of $K_v - I$

This module formalizes the foundational graph-decomposition, star-factor, edge-difference,
almost $n$-star factor, Part I base-factor, and balanced star array structures from
Jehyun Lee and Melissa Keranen, *Uniformly resolvable decompositions of $K_v - I$ into
$5$-stars* (`arXiv:2312.09371v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_09371.IsSubgraphDecomposition`: edge-disjoint subgraph family covering
  `G.edgeSet`.
- `Papers.arxiv_2312_09371.IsUniformFactor`: vertex-disjoint subgraph family partitioning
  `Set.univ` whose blocks are all isomorphic to a model graph `H`.
- `Papers.arxiv_2312_09371.IsUniformlyResolvableDecomp`,
  `Papers.arxiv_2312_09371.IsK2StarURD`: uniformly resolvable decompositions into `r`
  uniform `H₁`-factors and `s` uniform `H₂`-factors, specialized to `(K₂, K_{1,n})-URD(v; r, s)`.
- `Papers.arxiv_2312_09371.IsStarFactorDecomposition`,
  `Papers.arxiv_2312_09371.HasKvMinusIDecomp`: resolvable decomposition of `K_v - I` into
  `n`-star factors for a `1`-factor `I` of `K_v`.
- `Papers.arxiv_2312_09371.RawStar`: concrete `n`-star specification with canonical
  isomorphism to `completeBipartiteGraph Unit (Fin n)`.
- `Papers.arxiv_2312_09371.finEdgeDiff`, `Papers.arxiv_2312_09371.IsForwardEdge`,
  `Papers.arxiv_2312_09371.IsWrapAroundEdge`, `Papers.arxiv_2312_09371.IsAlmostStarFactor`:
  cyclic edge differences, forward vs. wrap-around edges, and almost `n`-star factors with
  little stars on `{0, ..., g - 1}`.
- `Papers.arxiv_2312_09371.PartIBaseFactor`, `Papers.arxiv_2312_09371.BalancedStarArray`:
  cyclic Part I base `5`-star factors on `6g` vertices and balanced star arrays partitioning
  non-`0 (mod 6)` differences.

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Sections 1, 3, 4, and 5
  (lines 91–175, 720–739, and 862–882).

## Formalization Notes

See `README.md#formalization-notes` for the degenerate `v = 2, s = 0` boundary case in
Lemma 2.1 and the main theorem, and minor index notes in intermediate constructions.
-/

public section

namespace Papers.arxiv_2312_09371

open SimpleGraph

/-! ### Section 1: Graph decompositions, uniform factors, and `(H₁, H₂)-URD(v; r, s)` -/

section Decompositions

universe u

variable {V : Type u} {W W₁ W₂ ι κ : Type*}

/-- An indexed family `B : ι → G.Subgraph` of subgraphs (blocks) is a decomposition of `G` if
their edge sets are pairwise disjoint and their union equals `G.edgeSet`. -/
def IsSubgraphDecomposition (G : SimpleGraph V) (B : ι → G.Subgraph) : Prop :=
  Pairwise (fun i j ↦ Disjoint (B i).edgeSet (B j).edgeSet) ∧
    (⋃ i, (B i).edgeSet) = G.edgeSet

theorem isSubgraphDecomposition_def (G : SimpleGraph V) (B : ι → G.Subgraph) :
    IsSubgraphDecomposition G B =
      (Pairwise (fun i j ↦ Disjoint (B i).edgeSet (B j).edgeSet) ∧
        (⋃ i, (B i).edgeSet) = G.edgeSet) := by
  rfl

@[simp]
theorem isSubgraphDecomposition_iff {G : SimpleGraph V} {B : ι → G.Subgraph} :
    IsSubgraphDecomposition G B ↔
      Pairwise (fun i j ↦ Disjoint (B i).edgeSet (B j).edgeSet) ∧
        (⋃ i, (B i).edgeSet) = G.edgeSet := by
  rfl

/-- A family of subgraphs `B : κ → G.Subgraph` is a uniform `H`-factor (uniform resolution
class) of `G` if the vertex sets `(B a).verts` are pairwise disjoint, cover all of `V`, and
every block `(B a).coe` is isomorphic to `H`. -/
def IsUniformFactor (G : SimpleGraph V) (H : SimpleGraph W) (B : κ → G.Subgraph) : Prop :=
  Pairwise (fun a b ↦ Disjoint (B a).verts (B b).verts) ∧
    (⋃ a, (B a).verts) = Set.univ ∧
    ∀ a, Nonempty ((B a).coe ≃g H)

theorem isUniformFactor_def (G : SimpleGraph V) (H : SimpleGraph W) (B : κ → G.Subgraph) :
    IsUniformFactor G H B =
      (Pairwise (fun a b ↦ Disjoint (B a).verts (B b).verts) ∧
        (⋃ a, (B a).verts) = Set.univ ∧
        ∀ a, Nonempty ((B a).coe ≃g H)) := by
  rfl

@[simp]
theorem isUniformFactor_iff {G : SimpleGraph V} {H : SimpleGraph W} {B : κ → G.Subgraph} :
    IsUniformFactor G H B ↔
      Pairwise (fun a b ↦ Disjoint (B a).verts (B b).verts) ∧
        (⋃ a, (B a).verts) = Set.univ ∧
        ∀ a, Nonempty ((B a).coe ≃g H) := by
  rfl

/-- A uniformly resolvable decomposition of `G` into `r` uniform `H₁`-factors and `s` uniform
`H₂`-factors. -/
def IsUniformlyResolvableDecomp (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) (r s : ℕ) : Prop :=
  ∃ (κ₁ : Fin r → Type u) (F₁ : ∀ i, κ₁ i → G.Subgraph)
    (κ₂ : Fin s → Type u) (F₂ : ∀ j, κ₂ j → G.Subgraph),
    (∀ i, IsUniformFactor G H₁ (F₁ i)) ∧
    (∀ j, IsUniformFactor G H₂ (F₂ j)) ∧
    IsSubgraphDecomposition G
      (Sum.elim (fun p : Σ i, κ₁ i ↦ F₁ p.1 p.2) (fun q : Σ j, κ₂ j ↦ F₂ q.1 q.2))

theorem isUniformlyResolvableDecomp_def (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) (r s : ℕ) :
    IsUniformlyResolvableDecomp G H₁ H₂ r s =
      ∃ (κ₁ : Fin r → Type u) (F₁ : ∀ i, κ₁ i → G.Subgraph)
        (κ₂ : Fin s → Type u) (F₂ : ∀ j, κ₂ j → G.Subgraph),
        (∀ i, IsUniformFactor G H₁ (F₁ i)) ∧
        (∀ j, IsUniformFactor G H₂ (F₂ j)) ∧
        IsSubgraphDecomposition G
          (Sum.elim (fun p : Σ i, κ₁ i ↦ F₁ p.1 p.2) (fun q : Σ j, κ₂ j ↦ F₂ q.1 q.2)) := by
  rfl

/-- The canonical model of the `n`-star graph `K_{1,n}`, defined as
`completeBipartiteGraph Unit (Fin n)`. -/
abbrev starModel (n : ℕ) : SimpleGraph (Unit ⊕ Fin n) :=
  completeBipartiteGraph Unit (Fin n)

/-- Existence of a `(K₂, K_{1,n})-URD(v; r, s)`: a uniformly resolvable decomposition of
`completeGraph (Fin v)` into `r` classes of `K₂` (`1`-factors) and `s` classes of `n`-stars
`K_{1,n}`. -/
def IsK2StarURD (v n r s : ℕ) : Prop :=
  IsUniformlyResolvableDecomp (completeGraph (Fin v))
    (completeGraph (Fin 2)) (starModel n) r s

theorem isK2StarURD_def (v n r s : ℕ) :
    IsK2StarURD v n r s =
      IsUniformlyResolvableDecomp (completeGraph (Fin v))
        (completeGraph (Fin 2)) (starModel n) r s := by
  rfl

@[simp]
theorem isK2StarURD_iff {v n r s : ℕ} :
    IsK2StarURD v n r s ↔
      IsUniformlyResolvableDecomp (completeGraph (Fin v))
        (completeGraph (Fin 2)) (starModel n) r s := by
  rfl

/-- A resolvable decomposition of `G` into `n`-star factors (`K_{1,n}`-factors). -/
def IsStarFactorDecomposition (n : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (s : ℕ) (κ : Fin s → Type u) (F : ∀ j, κ j → G.Subgraph),
    (∀ j, IsUniformFactor G (starModel n) (F j)) ∧
    IsSubgraphDecomposition G (fun q : Σ j, κ j ↦ F q.1 q.2)

theorem isStarFactorDecomposition_def (n : ℕ) (G : SimpleGraph V) :
    IsStarFactorDecomposition n G =
      ∃ (s : ℕ) (κ : Fin s → Type u) (F : ∀ j, κ j → G.Subgraph),
        (∀ j, IsUniformFactor G (starModel n) (F j)) ∧
        IsSubgraphDecomposition G (fun q : Σ j, κ j ↦ F q.1 q.2) := by
  rfl

@[simp]
theorem isStarFactorDecomposition_iff {n : ℕ} {G : SimpleGraph V} :
    IsStarFactorDecomposition n G ↔
      ∃ (s : ℕ) (κ : Fin s → Type u) (F : ∀ j, κ j → G.Subgraph),
        (∀ j, IsUniformFactor G (starModel n) (F j)) ∧
        IsSubgraphDecomposition G (fun q : Σ j, κ j ↦ F q.1 q.2) := by
  rfl

/-- Existence of a `1`-factor (perfect matching) `I` of `K_v` and a decomposition of `K_v - I`
into `n`-star factors. -/
def HasKvMinusIDecomp (n v : ℕ) : Prop :=
  ∃ I : (completeGraph (Fin v)).Subgraph,
    I.IsPerfectMatching ∧
    IsStarFactorDecomposition n (completeGraph (Fin v) \ I.spanningCoe)

theorem hasKvMinusIDecomp_def (n v : ℕ) :
    HasKvMinusIDecomp n v =
      ∃ I : (completeGraph (Fin v)).Subgraph,
        I.IsPerfectMatching ∧
        IsStarFactorDecomposition n (completeGraph (Fin v) \ I.spanningCoe) := by
  rfl

@[simp]
theorem hasKvMinusIDecomp_iff {n v : ℕ} :
    HasKvMinusIDecomp n v ↔
      ∃ I : (completeGraph (Fin v)).Subgraph,
        I.IsPerfectMatching ∧
        IsStarFactorDecomposition n (completeGraph (Fin v) \ I.spanningCoe) := by
  rfl

end Decompositions

/-! ### Concrete `n`-star blocks and subgraph builders -/

section RawStars

variable {V : Type*} {n : ℕ}

/-- A parameterized `n`-star in `V`, given by its center vertex and `n` indexed leaves. -/
@[ext]
structure RawStar (V : Type*) (n : ℕ) where
  /-- The center vertex of the star. -/
  center : V
  /-- The `n` leaf vertices of the star. -/
  leaves : Fin n → V

/-- The canonical vertex map `Unit ⊕ Fin n → V` sending `.inl ()` to `s.center` and `.inr k` to
`s.leaves k`. -/
def RawStar.vertex (s : RawStar V n) : Unit ⊕ Fin n → V :=
  Sum.elim (fun _ ↦ s.center) s.leaves

theorem RawStar.vertex_def (s : RawStar V n) :
    s.vertex = Sum.elim (fun _ ↦ s.center) s.leaves := by
  rfl

@[simp]
theorem RawStar.vertex_inl (s : RawStar V n) (u : Unit) :
    s.vertex (.inl u) = s.center := by
  rfl

@[simp]
theorem RawStar.vertex_inr (s : RawStar V n) (k : Fin n) :
    s.vertex (.inr k) = s.leaves k := by
  rfl

/-- An `n`-star `s` is embedded in `G` if its `n + 1` vertices are distinct and `G` contains
every center-to-leaf edge. -/
def RawStar.IsEmbeddedIn (s : RawStar V n) (G : SimpleGraph V) : Prop :=
  Function.Injective s.vertex ∧ ∀ k : Fin n, G.Adj s.center (s.leaves k)

theorem RawStar.isEmbeddedIn_def (s : RawStar V n) (G : SimpleGraph V) :
    s.IsEmbeddedIn G =
      (Function.Injective s.vertex ∧ ∀ k : Fin n, G.Adj s.center (s.leaves k)) := by
  rfl

@[simp]
theorem RawStar.isEmbeddedIn_iff {s : RawStar V n} {G : SimpleGraph V} :
    s.IsEmbeddedIn G ↔
      Function.Injective s.vertex ∧ ∀ k : Fin n, G.Adj s.center (s.leaves k) := by
  rfl

/-- The subgraph of `G` formed by an embedded `n`-star `s`. -/
def RawStar.toSubgraph (s : RawStar V n) (G : SimpleGraph V) (hs : s.IsEmbeddedIn G) :
    G.Subgraph where
  verts := Set.range s.vertex
  Adj u w := (u = s.center ∧ ∃ k, w = s.leaves k) ∨ (w = s.center ∧ ∃ k, u = s.leaves k)
  adj_sub := by
    rintro u w (⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩)
    · exact hs.2 k
    · exact (hs.2 k).symm
  edge_vert := by
    rintro u w (⟨rfl, -, -⟩ | ⟨-, k, rfl⟩)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr k, rfl⟩
  symm.symm _ _ h := h.symm

@[simp]
theorem RawStar.verts_toSubgraph (s : RawStar V n) (G : SimpleGraph V)
    (hs : s.IsEmbeddedIn G) :
    (s.toSubgraph G hs).verts = Set.range s.vertex := by
  rfl

@[simp]
theorem RawStar.adj_toSubgraph (s : RawStar V n) (G : SimpleGraph V) (hs : s.IsEmbeddedIn G)
    (u w : V) :
    (s.toSubgraph G hs).Adj u w ↔
      (u = s.center ∧ ∃ k, w = s.leaves k) ∨ (w = s.center ∧ ∃ k, u = s.leaves k) := by
  rfl

/-- Every embedded `RawStar V n` is canonically isomorphic to `starModel n` (`K_{1,n}`). -/
noncomputable def RawStar.isoStarModel (s : RawStar V n) (G : SimpleGraph V)
    (hs : s.IsEmbeddedIn G) : (s.toSubgraph G hs).coe ≃g starModel n :=
  ({ Equiv.ofInjective s.vertex hs.1 with
    map_rel_iff' := by
      intro x y
      rw [Subgraph.coe_adj, adj_toSubgraph, starModel, completeBipartiteGraph_adj]
      change ((s.vertex x = s.center ∧ ∃ k, s.vertex y = s.leaves k) ∨
          (s.vertex y = s.center ∧ ∃ k, s.vertex x = s.leaves k)) ↔ _
      cases x with
      | inl u =>
        cases u
        cases y with
        | inl u' =>
          cases u'
          constructor
          · rintro (⟨-, k, hk⟩ | ⟨-, k, hk⟩) <;> exact absurd hk (by
              intro h
              exact Sum.inl_ne_inr (hs.1 h))
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
        | inr k =>
          exact ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ Or.inl ⟨rfl, k, rfl⟩⟩
      | inr k =>
        cases y with
        | inl u =>
          cases u
          exact ⟨fun _ ↦ Or.inr ⟨rfl, rfl⟩, fun _ ↦ Or.inr ⟨rfl, k, rfl⟩⟩
        | inr k' =>
          constructor
          · rintro (⟨hk, -⟩ | ⟨hk, -⟩)
            · exact absurd hk (fun h ↦ Sum.inr_ne_inl (hs.1 (a₂ := .inl ()) h))
            · exact absurd hk (fun h ↦ Sum.inr_ne_inl (hs.1 (a₂ := .inl ()) h))
          · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h } :
    starModel n ≃g (s.toSubgraph G hs).coe).symm

/-- Edge set of an embedded `RawStar` expressed as the range of center-to-leaf pairs. -/
theorem RawStar.edgeSet_toSubgraph (s : RawStar V n) (G : SimpleGraph V)
    (hs : s.IsEmbeddedIn G) :
    (s.toSubgraph G hs).edgeSet = Set.range (fun k : Fin n ↦ s(s.center, s.leaves k)) := by
  ext e
  induction e using Sym2.ind with
  | _ u w =>
    simp only [Subgraph.mem_edgeSet, adj_toSubgraph, Set.mem_range, Sym2.eq_iff]
    constructor
    · rintro (⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩)
      · exact ⟨k, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨k, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, k, rfl⟩
      · exact Or.inr ⟨rfl, k, rfl⟩

/-- If an indexed family of `RawStar`s bijects `(κ × (Unit ⊕ Fin n))` onto `V` and every edge
lies in `G`, then the induced subgraphs form a uniform `K_{1,n}`-factor of `G`. -/
theorem isUniformFactor_of_bijective_stars {κ : Type*} (G : SimpleGraph V)
    (S : κ → RawStar V n)
    (hbij : Function.Bijective (fun p : κ × (Unit ⊕ Fin n) ↦ (S p.1).vertex p.2))
    (hadj : ∀ (a : κ) (k : Fin n), G.Adj (S a).center ((S a).leaves k)) :
    ∃ hs : ∀ a, (S a).IsEmbeddedIn G,
      IsUniformFactor G (starModel n) (fun a ↦ (S a).toSubgraph G (hs a)) := by
  have hs : ∀ a, (S a).IsEmbeddedIn G := fun a ↦
    ⟨fun x y hxy ↦ congrArg Prod.snd (hbij.1 (a₁ := (a, x)) (a₂ := (a, y)) hxy), hadj a⟩
  refine ⟨hs, ?_, ?_, fun a ↦ ⟨(S a).isoStarModel G (hs a)⟩⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro v ⟨x, rfl⟩ ⟨y, hy⟩
    exact hab (congrArg Prod.fst (hbij.1 (a₁ := (a, x)) (a₂ := (b, y)) hy.symm))
  · ext v
    simp only [Set.mem_iUnion, RawStar.verts_toSubgraph, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨⟨a, x⟩, rfl⟩ := hbij.2 v
    exact ⟨a, x, rfl⟩

end RawStars

/-! ### Antipodal `1`-factor on `Fin v` -/

section Antipodal

/-- The canonical antipodal `1`-factor relation on `Fin v` (empty when `v` is odd, pairing `x`
with `(x + v / 2) mod v` when `v` is even). -/
def antipodalSubgraph (v : ℕ) : (completeGraph (Fin v)).Subgraph where
  verts := Set.univ
  Adj x y := Even v ∧ x ≠ y ∧ (x.val + v / 2) % v = y.val
  adj_sub h := h.2.1
  edge_vert _ := Set.mem_univ _
  symm.symm := by
    rintro x y ⟨⟨m, rfl⟩, hne, hmod⟩
    refine ⟨⟨m, rfl⟩, hne.symm, ?_⟩
    have hx := x.isLt
    have hy := y.isLt
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv] at hmod ⊢
    by_cases hxm : x.val < m
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod
      have hym : y.val + m = x.val + (m + m) := by omega
      rw [hym, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have hsub : x.val + m = (x.val - m) + (m + m) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      rw [← hmod, Nat.mod_eq_of_lt (by omega)]
      omega

@[simp]
theorem verts_antipodalSubgraph (v : ℕ) :
    (antipodalSubgraph v).verts = Set.univ := by
  rfl

@[simp]
theorem adj_antipodalSubgraph {v : ℕ} (x y : Fin v) :
    (antipodalSubgraph v).Adj x y ↔ Even v ∧ x ≠ y ∧ (x.val + v / 2) % v = y.val := by
  rfl

/-- For every even `v`, `antipodalSubgraph v` is a perfect matching (`1`-factor) of `K_v`. -/
theorem isPerfectMatching_antipodalSubgraph {v : ℕ} (hv : Even v) :
    (antipodalSubgraph v).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  obtain ⟨m, rfl⟩ := hv
  intro x
  have hx := x.isLt
  have hm : 0 < m := by omega
  let w : Fin (m + m) := ⟨(x.val + m) % (m + m), Nat.mod_lt _ (by omega)⟩
  refine ⟨w, ?_, ?_⟩
  · change (antipodalSubgraph (m + m)).Adj x w
    rw [adj_antipodalSubgraph]
    refine ⟨⟨m, rfl⟩, ?_, ?_⟩
    · intro hxw
      have hval : x.val = (x.val + m) % (m + m) := congrArg Fin.val hxw
      by_cases hxm : x.val < m
      · rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · have hsub : x.val + m = (x.val - m) + (m + m) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · dsimp [w]
      congr 2
      omega
  · intro y hy
    rw [adj_antipodalSubgraph] at hy
    ext
    dsimp [w]
    have hdiv : (m + m) / 2 = m := by omega
    rw [← hy.2.2, hdiv]

end Antipodal

/-! ### Section 3: Edge differences, forward vs. wrap-around edges, and almost `n`-star factors -/

section AlmostFactors

/-- Absolute span `|u - w|` between two vertices `u, w : Fin g`. -/
def finEdgeSpan {g : ℕ} (u w : Fin g) : ℕ :=
  max u.val w.val - min u.val w.val

theorem finEdgeSpan_def {g : ℕ} (u w : Fin g) :
    finEdgeSpan u w = max u.val w.val - min u.val w.val := by
  rfl

theorem finEdgeSpan_comm {g : ℕ} (u w : Fin g) :
    finEdgeSpan u w = finEdgeSpan w u := by
  rw [finEdgeSpan_def, finEdgeSpan_def, max_comm, min_comm]

theorem finEdgeSpan_of_le {g : ℕ} {u w : Fin g} (h : u ≤ w) :
    finEdgeSpan u w = w.val - u.val := by
  have hval : u.val ≤ w.val := h
  rw [finEdgeSpan_def, max_eq_right hval, min_eq_left hval]

/-- The cyclic difference `D(e) = min(v - u, g - (v - u))` of a pair `{u, v}` in `Fin g`. -/
def finEdgeDiff {g : ℕ} (u w : Fin g) : ℕ :=
  min (finEdgeSpan u w) (g - finEdgeSpan u w)

theorem finEdgeDiff_def {g : ℕ} (u w : Fin g) :
    finEdgeDiff u w = min (finEdgeSpan u w) (g - finEdgeSpan u w) := by
  rfl

theorem finEdgeDiff_comm {g : ℕ} (u w : Fin g) :
    finEdgeDiff u w = finEdgeDiff w u := by
  rw [finEdgeDiff_def, finEdgeDiff_def, finEdgeSpan_comm]

/-- Symmetric lift of `finEdgeSpan` to unordered pairs `Sym2 (Fin g)`. -/
def sym2Span {g : ℕ} : Sym2 (Fin g) → ℕ :=
  Sym2.lift ⟨finEdgeSpan, finEdgeSpan_comm⟩

theorem sym2Span_def {g : ℕ} :
    (sym2Span (g := g)) = Sym2.lift ⟨finEdgeSpan, finEdgeSpan_comm⟩ := by
  rfl

@[simp]
theorem sym2Span_mk {g : ℕ} (u w : Fin g) :
    sym2Span s(u, w) = finEdgeSpan u w := by
  rfl

/-- Symmetric lift of `finEdgeDiff` (`D(e)`) to unordered pairs `Sym2 (Fin g)`. -/
def sym2Diff {g : ℕ} : Sym2 (Fin g) → ℕ :=
  Sym2.lift ⟨finEdgeDiff, finEdgeDiff_comm⟩

theorem sym2Diff_def {g : ℕ} :
    (sym2Diff (g := g)) = Sym2.lift ⟨finEdgeDiff, finEdgeDiff_comm⟩ := by
  rfl

@[simp]
theorem sym2Diff_mk {g : ℕ} (u w : Fin g) :
    sym2Diff s(u, w) = finEdgeDiff u w := by
  rfl

/-- An unordered edge `e : Sym2 (Fin g)` is a forward edge if it is non-diagonal and its span
`|v - u|` does not exceed `g - |v - u|`. -/
def IsForwardEdge {g : ℕ} (e : Sym2 (Fin g)) : Prop :=
  ¬ e.IsDiag ∧ sym2Span e ≤ g - sym2Span e

theorem isForwardEdge_def {g : ℕ} (e : Sym2 (Fin g)) :
    IsForwardEdge e = (¬ e.IsDiag ∧ sym2Span e ≤ g - sym2Span e) := by
  rfl

@[simp]
theorem isForwardEdge_iff {g : ℕ} {e : Sym2 (Fin g)} :
    IsForwardEdge e ↔ ¬ e.IsDiag ∧ sym2Span e ≤ g - sym2Span e := by
  rfl

/-- An unordered edge `e : Sym2 (Fin g)` is a wrap-around edge if it is non-diagonal and
`g - |v - u| < |v - u|`. -/
def IsWrapAroundEdge {g : ℕ} (e : Sym2 (Fin g)) : Prop :=
  ¬ e.IsDiag ∧ g - sym2Span e < sym2Span e

theorem isWrapAroundEdge_def {g : ℕ} (e : Sym2 (Fin g)) :
    IsWrapAroundEdge e = (¬ e.IsDiag ∧ g - sym2Span e < sym2Span e) := by
  rfl

@[simp]
theorem isWrapAroundEdge_iff {g : ℕ} {e : Sym2 (Fin g)} :
    IsWrapAroundEdge e ↔ ¬ e.IsDiag ∧ g - sym2Span e < sym2Span e := by
  rfl

/-- An almost `n`-star factor on `{0, ..., g - 1}` (`Fin g`) with `t` isolated vertices:
`g ≡ t (mod n + 1)`, the blocks `stars` are pairwise vertex-disjoint copies of `K_{1,n}`
spanning `isoᶜ` where `iso` has `t` vertices, and `littleStar` on `iso` is `⊥` when `t = 0`
or isomorphic to `K_{1, t - 1}` when `t ≥ 1`. -/
def IsAlmostStarFactor {g : ℕ} (n t : ℕ) {κ : Type*}
    (stars : κ → (completeGraph (Fin g)).Subgraph) (iso : Set (Fin g))
    (littleStar : (completeGraph (Fin g)).Subgraph) : Prop :=
  g % (n + 1) = t ∧
    iso.ncard = t ∧
    Pairwise (fun a b ↦ Disjoint (stars a).verts (stars b).verts) ∧
    (⋃ a, (stars a).verts) = isoᶜ ∧
    (∀ a, Nonempty ((stars a).coe ≃g starModel n)) ∧
    littleStar.verts = iso ∧
    ((t = 0 ∧ littleStar = ⊥) ∨
      (1 ≤ t ∧ Nonempty (littleStar.coe ≃g starModel (t - 1))))

theorem isAlmostStarFactor_def {g : ℕ} (n t : ℕ) {κ : Type*}
    (stars : κ → (completeGraph (Fin g)).Subgraph) (iso : Set (Fin g))
    (littleStar : (completeGraph (Fin g)).Subgraph) :
    IsAlmostStarFactor n t stars iso littleStar =
      (g % (n + 1) = t ∧
        iso.ncard = t ∧
        Pairwise (fun a b ↦ Disjoint (stars a).verts (stars b).verts) ∧
        (⋃ a, (stars a).verts) = isoᶜ ∧
        (∀ a, Nonempty ((stars a).coe ≃g starModel n)) ∧
        littleStar.verts = iso ∧
        ((t = 0 ∧ littleStar = ⊥) ∨
          (1 ≤ t ∧ Nonempty (littleStar.coe ≃g starModel (t - 1))))) := by
  rfl

@[simp]
theorem isAlmostStarFactor_iff {g : ℕ} {n t : ℕ} {κ : Type*}
    {stars : κ → (completeGraph (Fin g)).Subgraph} {iso : Set (Fin g)}
    {littleStar : (completeGraph (Fin g)).Subgraph} :
    IsAlmostStarFactor n t stars iso littleStar ↔
      g % (n + 1) = t ∧
        iso.ncard = t ∧
        Pairwise (fun a b ↦ Disjoint (stars a).verts (stars b).verts) ∧
        (⋃ a, (stars a).verts) = isoᶜ ∧
        (∀ a, Nonempty ((stars a).coe ≃g starModel n)) ∧
        littleStar.verts = iso ∧
        ((t = 0 ∧ littleStar = ⊥) ∨
          (1 ≤ t ∧ Nonempty (littleStar.coe ≃g starModel (t - 1)))) := by
  rfl

/-- Under a pure/prime edge labeling `isPrime : Sym2 (Fin g) → Bool` (`false` = pure,
`true` = prime), a subgraph is pure if all its edges are labeled pure. -/
def IsPureSubgraph {g : ℕ} (isPrime : Sym2 (Fin g) → Bool)
    (H : (completeGraph (Fin g)).Subgraph) : Prop :=
  ∀ e ∈ H.edgeSet, isPrime e = false

theorem isPureSubgraph_def {g : ℕ} (isPrime : Sym2 (Fin g) → Bool)
    (H : (completeGraph (Fin g)).Subgraph) :
    IsPureSubgraph isPrime H = ∀ e ∈ H.edgeSet, isPrime e = false := by
  rfl

@[simp]
theorem isPureSubgraph_iff {g : ℕ} {isPrime : Sym2 (Fin g) → Bool}
    {H : (completeGraph (Fin g)).Subgraph} :
    IsPureSubgraph isPrime H ↔ ∀ e ∈ H.edgeSet, isPrime e = false := by
  rfl

/-- Under `isPrime`, a subgraph is prime if all its edges are labeled prime. -/
def IsPrimeSubgraph {g : ℕ} (isPrime : Sym2 (Fin g) → Bool)
    (H : (completeGraph (Fin g)).Subgraph) : Prop :=
  ∀ e ∈ H.edgeSet, isPrime e = true

theorem isPrimeSubgraph_def {g : ℕ} (isPrime : Sym2 (Fin g) → Bool)
    (H : (completeGraph (Fin g)).Subgraph) :
    IsPrimeSubgraph isPrime H = ∀ e ∈ H.edgeSet, isPrime e = true := by
  rfl

@[simp]
theorem isPrimeSubgraph_iff {g : ℕ} {isPrime : Sym2 (Fin g) → Bool}
    {H : (completeGraph (Fin g)).Subgraph} :
    IsPrimeSubgraph isPrime H ↔ ∀ e ∈ H.edgeSet, isPrime e = true := by
  rfl

/-- Under `isPrime`, a subgraph is mixed if it contains both a pure edge and a prime edge. -/
def IsMixedSubgraph {g : ℕ} (isPrime : Sym2 (Fin g) → Bool)
    (H : (completeGraph (Fin g)).Subgraph) : Prop :=
  (∃ e ∈ H.edgeSet, isPrime e = false) ∧ (∃ e ∈ H.edgeSet, isPrime e = true)

theorem isMixedSubgraph_def {g : ℕ} (isPrime : Sym2 (Fin g) → Bool)
    (H : (completeGraph (Fin g)).Subgraph) :
    IsMixedSubgraph isPrime H =
      ((∃ e ∈ H.edgeSet, isPrime e = false) ∧ (∃ e ∈ H.edgeSet, isPrime e = true)) := by
  rfl

@[simp]
theorem isMixedSubgraph_iff {g : ℕ} {isPrime : Sym2 (Fin g) → Bool}
    {H : (completeGraph (Fin g)).Subgraph} :
    IsMixedSubgraph isPrime H ↔
      (∃ e ∈ H.edgeSet, isPrime e = false) ∧ (∃ e ∈ H.edgeSet, isPrime e = true) := by
  rfl

/-- A pure/prime edge labeling on an edge set `E` distinguishes duplicate differences if any two
distinct edges in `E` with the same cyclic difference carry opposite pure/prime labels. -/
def DistinguishesDifferences {g : ℕ} (isPrime : Sym2 (Fin g) → Bool)
    (E : Set (Sym2 (Fin g))) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ E → ∀ ⦃e₂⦄, e₂ ∈ E → e₁ ≠ e₂ → sym2Diff e₁ = sym2Diff e₂ →
    isPrime e₁ ≠ isPrime e₂

theorem distinguishesDifferences_def {g : ℕ} (isPrime : Sym2 (Fin g) → Bool)
    (E : Set (Sym2 (Fin g))) :
    DistinguishesDifferences isPrime E =
      (∀ ⦃e₁⦄, e₁ ∈ E → ∀ ⦃e₂⦄, e₂ ∈ E → e₁ ≠ e₂ → sym2Diff e₁ = sym2Diff e₂ →
        isPrime e₁ ≠ isPrime e₂) := by
  rfl

@[simp]
theorem distinguishesDifferences_iff {g : ℕ} {isPrime : Sym2 (Fin g) → Bool}
    {E : Set (Sym2 (Fin g))} :
    DistinguishesDifferences isPrime E ↔
      ∀ ⦃e₁⦄, e₁ ∈ E → ∀ ⦃e₂⦄, e₂ ∈ E → e₁ ≠ e₂ → sym2Diff e₁ = sym2Diff e₂ →
        isPrime e₁ ≠ isPrime e₂ := by
  rfl

end AlmostFactors

/-! ### Sections 4 and 5: Part I base `5`-star factors and balanced star arrays -/

section PartIAndArrays

/-- A Part I cyclic base `5`-star factor on `Fin (6 * g)` (`g ≥ 1`): `g` vertex-disjoint
`5`-stars spanning `Fin (6 * g)`, avoiding the antipodal difference `3 * g`, assigning each of
the `5 * g` edges a unique `(residueClass : Fin 6, cyclicDiff : {1, ..., 3 * g - 1})` pair, and
covering all multiples of `6` in `{1, ..., 3 * g - 1}` in every residue class `V_i`. -/
structure PartIBaseFactor (g : ℕ) where
  /-- Positivity of the block count `g`. -/
  g_pos : 0 < g
  /-- The `g` base `5`-stars on `Fin (6 * g)`. -/
  baseStars : Fin g → RawStar (Fin (6 * g)) 5
  /-- The `g` base stars partition all `6 * g` vertices. -/
  bijective_vertex :
    Function.Bijective (fun p : Fin g × (Unit ⊕ Fin 5) ↦ (baseStars p.1).vertex p.2)
  /-- Cyclic start vertex `u` for edge `(a, k)` so `{center, leaf} = {u, (u + d) mod 6g}` with
  `1 ≤ d < 3g`. -/
  edgeStart : Fin g → Fin 5 → Fin (6 * g)
  /-- Cyclic forward difference `d ∈ {1, ..., 3g - 1}` of edge `(a, k)` from `edgeStart a k`. -/
  cycDiff : Fin g → Fin 5 → ℕ
  /-- Every cyclic difference is positive. -/
  one_le_cycDiff : ∀ a k, 1 ≤ cycDiff a k
  /-- Every cyclic difference is strictly less than `3 * g` (`= 6g / 2`, avoiding `I`). -/
  cycDiff_lt : ∀ a k, cycDiff a k < 3 * g
  /-- `(edgeStart a k, (edgeStart a k + cycDiff a k) mod 6g)` recovers the star edge. -/
  edge_eq : ∀ a k,
    s((baseStars a).center, (baseStars a).leaves k) =
      s(edgeStart a k,
        ⟨((edgeStart a k).val + cycDiff a k) % (6 * g),
          Nat.mod_lt _ (Nat.mul_pos (by decide) g_pos)⟩)
  /-- Distinct base edges cover distinct `(residue mod 6, cyclic difference)` pairs. -/
  injective_res_diff :
    Function.Injective (fun p : Fin g × Fin 5 ↦
      ((⟨(edgeStart p.1 p.2).val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), cycDiff p.1 p.2))
  /-- Every difference `d ≡ 0 (mod 6)` in `{1, ..., 3 * g - 1}` is covered in every `V_i`. -/
  covers_mul_six : ∀ (i : Fin 6) (d : ℕ), 1 ≤ d → d < 3 * g → d % 6 = 0 →
    ∃ p : Fin g × Fin 5, (edgeStart p.1 p.2).val % 6 = i.val ∧ cycDiff p.1 p.2 = d

/-- The residue class `i ∈ Fin 6` (`V_i`) of the cyclic start of edge `(a, k)` in `B`. -/
def PartIBaseFactor.resClass {g : ℕ} (B : PartIBaseFactor g) (a : Fin g) (k : Fin 5) : Fin 6 :=
  ⟨(B.edgeStart a k).val % 6, Nat.mod_lt _ (by decide)⟩

theorem PartIBaseFactor.resClass_def {g : ℕ} (B : PartIBaseFactor g) (a : Fin g) (k : Fin 5) :
    B.resClass a k = ⟨(B.edgeStart a k).val % 6, Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp]
theorem PartIBaseFactor.val_resClass {g : ℕ} (B : PartIBaseFactor g) (a : Fin g) (k : Fin 5) :
    (B.resClass a k).val = (B.edgeStart a k).val % 6 := by
  rfl

/-- A balanced star array for residue class `V_i` (`i : Fin 6`) associated with a Part I base
factor `B` on `v = 6 * g` vertices (`main.tex`, Section 5, lines 869–880). -/
structure BalancedStarArray {g : ℕ} (B : PartIBaseFactor g) (i : Fin 6) where
  /-- Number of rows in the Part I subarray `T¹`. -/
  r1 : ℕ
  /-- Number of rows in the Part II subarray `T²`. -/
  r2 : ℕ
  /-- Total row count equals `⌈(v - 2) / 12⌉ = (6 * g - 2 + 11) / 12`. -/
  rows_eq : r1 + r2 = (6 * g - 2 + 11) / 12
  /-- The Part I subarray `T¹`, allowing `none` in the partial row when
  `((v - 2) / 2) % 6 < 5`. -/
  T1 : Fin r1 → Fin 5 → Option ℕ
  /-- The Part II subarray `T²`, with no empty cells (`all cells filled`). -/
  T2 : Fin r2 → Fin 5 → ℕ
  /-- Every filled entry in column `j` (`0 ≤ j < 5`, representing `j + 1`) of `T¹` is
  `≡ j + 1 (mod 6)`. -/
  t1_mod_six : ∀ (a : Fin r1) (j : Fin 5) (d : ℕ), T1 a j = some d → d % 6 = j.val + 1
  /-- Every entry in column `j` of `T²` is `≡ j + 1 (mod 6)`. -/
  t2_mod_six : ∀ (b : Fin r2) (j : Fin 5), T2 b j % 6 = j.val + 1
  /-- Empty-cell structure of `T¹`: if `rem = ((6g - 2) / 2) % 6 = 5` then `T¹` has no empty
  cells; if `rem < 5` then one row of `T¹` has `rem` filled cells (columns `< rem`) and
  `5 - rem` empty cells, and all other rows of `T¹` have no empty cells. -/
  t1_shape :
    (((6 * g - 2) / 2) % 6 = 5 ∧ ∀ a j, (T1 a j).isSome = true) ∨
      (((6 * g - 2) / 2) % 6 < 5 ∧
        ∃ a₀ : Fin r1,
          (∀ j : Fin 5, ((T1 a₀ j).isSome = true ↔ j.val < ((6 * g - 2) / 2) % 6)) ∧
          ∀ a : Fin r1, a ≠ a₀ → ∀ j : Fin 5, (T1 a j).isSome = true)
  /-- Non-empty entries of `T¹` are pairwise distinct. -/
  t1_injective : ∀ a₁ j₁ a₂ j₂ d, T1 a₁ j₁ = some d → T1 a₂ j₂ = some d → a₁ = a₂ ∧ j₁ = j₂
  /-- Entries of `T²` are pairwise distinct. -/
  t2_injective : Function.Injective (fun q : Fin r2 × Fin 5 ↦ T2 q.1 q.2)
  /-- `T¹` and `T²` are disjoint. -/
  disjoint_t1_t2 : ∀ a j₁ b j₂, T1 a j₁ ≠ some (T2 b j₂)
  /-- `T¹` records precisely the non-`0 (mod 6)` differences covered on `V_i` by `B`. -/
  t1_iff_partI : ∀ d : ℕ,
    (∃ a j, T1 a j = some d) ↔
      (d % 6 ≠ 0 ∧ ∃ p : Fin g × Fin 5, B.resClass p.1 p.2 = i ∧ B.cycDiff p.1 p.2 = d)
  /-- Together, `T¹` and `T²` cover `D' = {d ∈ {0, ..., (v - 2) / 2} | d ≢ 0 (mod 6)}`. -/
  union_iff_mem_dPrime : ∀ d : ℕ,
    ((∃ a j, T1 a j = some d) ∨ (∃ b j, T2 b j = d)) ↔
      (d ≤ (6 * g - 2) / 2 ∧ d % 6 ≠ 0)

end PartIAndArrays

end Papers.arxiv_2312_09371
