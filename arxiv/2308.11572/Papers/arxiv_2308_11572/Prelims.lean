module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.DistanceRegular.RegularCliqueBound

/-!
# Preliminaries on Neumaier Graphs and Cayley Graphs (`arXiv:2308.11572v1`)

Definitions, basic structural invariants, spectral equitable-partition bounds, complete bipartite
characterizations, double-counting identities, and right-translation Cayley graph foundations for
Neumaier graphs, formalizing Section 2 of Mojtaba Jazaeri, "Neumaier Cayley graphs"
(`arXiv:2308.11572v1`).

## Main declarations

- `Papers.«arxiv-2308.11572».IsNeumaierWith`, `Papers.«arxiv-2308.11572».IsNeumaier`:
  non-complete `(n, k, l)`-edge-regular graphs possessing a `(c, a)`-regular clique, with `_def`,
  `@[simp, grind =] _iff`, isomorphism invariance, basic parameter bounds, and uniqueness of the
  regular clique parameters `(c, a)`.
- `Papers.«arxiv-2308.11572».IsNeumaierWith.connected`,
  `Papers.«arxiv-2308.11572».IsNeumaierWith.diam_eq_two_or_three`: connectedness and diameter
  dichotomy (`2` or `3`).
- `Papers.«arxiv-2308.11572».eq_top_of_isRegularCliqueWith_eq`: completeness when nexus equals
  clique order.
- `Papers.«arxiv-2308.11572».cliquePartition`, `Papers.«arxiv-2308.11572».cliqueQuotientMatrix`,
  `Papers.«arxiv-2308.11572».isEquitablePartition_cliquePartition`,
  `Papers.«arxiv-2308.11572».IsNeumaierWith.isRoot_charpoly_deg`,
  `Papers.«arxiv-2308.11572».IsNeumaierWith.isRoot_charpoly_clique_eig`: equitable $2$-partition
  of a regular clique and eigenvalues `k` and `c - a - 1`.
- `Papers.«arxiv-2308.11572».IsNeumaierWith.of_c_eq_two`,
  `Papers.«arxiv-2308.11572».IsNeumaierWith.of_l_eq_zero`,
  `Papers.«arxiv-2308.11572».IsNeumaierWith.card_le_of_ediam_le_two`: complete bipartite
  characterization for `c = 2` or `l = 0` and the diameter-2 vertex-count bound.
- `Papers.«arxiv-2308.11572».lemma_2_1`: regular-clique counting identity
  `c * (k + 1 - c) = (n - c) * a`.
- `Papers.«arxiv-2308.11572».isRegularOfDegree_rightCayley`,
  `Papers.«arxiv-2308.11572».rightCayley_connected_iff`,
  `Papers.«arxiv-2308.11572».exists_regularClique_one_mem`: degree, connectedness, and
  regular-clique translation to contain `1` on `SimpleGraph.rightCayley`.
- `Papers.«arxiv-2308.11572».isNeumaierWith_cycleGraph_four`,
  `Papers.«arxiv-2308.11572».isNeumaierWith_rightCayley_zmod_four`: non-vacuity witnesses.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (Section 2, lines
99–131):
- Section 2 text (lines 101, 128–131): `IsNeumaierWith`, `IsNeumaier`, parameter bounds,
  `IsNeumaierWith.eq_params_of_isRegularCliqueWith`, `IsNeumaierWith.diam_eq_two_or_three`,
  `isRegularOfDegree_rightCayley`, `rightCayley_connected_iff`, `exists_regularClique_one_mem`
  (stated on `SimpleGraph.rightCayley`).
- Remark 2.1 (`\label{Complete graph}`): `eq_top_of_isRegularCliqueWith_eq`.
- Remark 2.2 (`\label{eigenvalues}`): `cliquePartition`, `cliqueQuotientMatrix`,
  `isEquitablePartition_cliquePartition`, `IsNeumaierWith.isRoot_charpoly_deg`,
  `IsNeumaierWith.isRoot_charpoly_clique_eig`.
- Remark 2.3 (`\label{Complete multipartite graph}`): `IsNeumaierWith.of_c_eq_two`,
  `IsNeumaierWith.of_l_eq_zero`, `IsNeumaierWith.card_le_of_ediam_le_two`.
- Lemma 2.1 (`\label{Counting}`): `lemma_2_1`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. Neumaier Graph Definitions, Isomorphism Invariance, and Parameter Bounds -/

section NeumaierDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` is a **Neumaier graph** with parameters `(n, k, l; a, c)` if it
is non-complete, `(n, k, l)`-edge-regular, and contains a `(c, a)`-regular clique. -/
def IsNeumaierWith (G : SimpleGraph V) [DecidableRel G.Adj] (n k l a c : ℕ) : Prop :=
  G ≠ ⊤ ∧ G.IsEdgeRegularWith n k l ∧ ∃ C : Finset V, G.IsRegularCliqueWith C c a

/-- Definitional unfolding of `IsNeumaierWith`. -/
theorem isNeumaierWith_def (G : SimpleGraph V) [DecidableRel G.Adj] (n k l a c : ℕ) :
    IsNeumaierWith G n k l a c =
      (G ≠ ⊤ ∧ G.IsEdgeRegularWith n k l ∧ ∃ C : Finset V, G.IsRegularCliqueWith C c a) :=
  rfl

/-- Logical characterization of `IsNeumaierWith`. -/
@[simp, grind =]
theorem isNeumaierWith_iff {G : SimpleGraph V} [DecidableRel G.Adj] {n k l a c : ℕ} :
    IsNeumaierWith G n k l a c ↔
      G ≠ ⊤ ∧ G.IsEdgeRegularWith n k l ∧ ∃ C : Finset V, G.IsRegularCliqueWith C c a :=
  Iff.rfl

/-- A finite simple graph `G` is a **Neumaier graph** if it satisfies `IsNeumaierWith` for some
parameter tuple `(n, k, l; a, c)`. -/
def IsNeumaier (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ n k l a c, IsNeumaierWith G n k l a c

/-- Definitional unfolding of `IsNeumaier`. -/
theorem isNeumaier_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNeumaier G = (∃ n k l a c, IsNeumaierWith G n k l a c) :=
  rfl

/-- Logical characterization of `IsNeumaier`. -/
@[simp, grind =]
theorem isNeumaier_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsNeumaier G ↔ ∃ n k l a c, IsNeumaierWith G n k l a c :=
  Iff.rfl

end NeumaierDefs

section NeumaierIso

private lemma iso_ne_top_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G ≠ ⊤ ↔ H ≠ ⊤ := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have adj_top : ∀ a b : V, a ≠ b → G.Adj a b := fun a b hab ↦ by
      rw [h]; exact (top_adj a b).mpr hab
    ext y₁ y₂
    refine ⟨Adj.ne, fun hne ↦ ?_⟩
    have hx : φ.symm y₁ ≠ φ.symm y₂ := fun he ↦ hne (φ.symm.injective he)
    simpa using φ.map_adj_iff.mpr (adj_top _ _ hx)
  · have adj_top : ∀ a b : W, a ≠ b → H.Adj a b := fun a b hab ↦ by
      rw [h]; exact (top_adj a b).mpr hab
    ext x₁ x₂
    refine ⟨Adj.ne, fun hne ↦ ?_⟩
    have hy : φ x₁ ≠ φ x₂ := fun he ↦ hne (φ.injective he)
    exact φ.map_adj_iff.mp (adj_top _ _ hy)

/-- Graph isomorphisms preserve and reflect `IsNeumaierWith`. -/
theorem iso_isNeumaierWith_iff {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) {n k l a c : ℕ} :
    IsNeumaierWith G n k l a c ↔ IsNeumaierWith H n k l a c := by
  refine and_congr (iso_ne_top_iff φ) (and_congr φ.isEdgeRegularWith_iff ⟨?_, ?_⟩)
  · rintro ⟨C, hC⟩
    exact ⟨C.map φ.toEquiv.toEmbedding, (φ.isRegularCliqueWith_map_iff C c a).mpr hC⟩
  · rintro ⟨D, hD⟩
    refine ⟨D.map φ.symm.toEquiv.toEmbedding, ?_⟩
    exact (φ.symm.isRegularCliqueWith_map_iff D c a).mpr hD

/-- Graph isomorphisms preserve and reflect `IsNeumaier`. -/
theorem iso_isNeumaier_iff {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    IsNeumaier G ↔ IsNeumaier H :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ iso_isNeumaierWith_iff φ

end NeumaierIso

section NeumaierProjections

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k l a c : ℕ}

/-- Non-completeness projection from `IsNeumaierWith`. -/
theorem IsNeumaierWith.ne_top (h : IsNeumaierWith G n k l a c) : G ≠ ⊤ := h.1

/-- Edge-regularity projection from `IsNeumaierWith`. -/
theorem IsNeumaierWith.isEdgeRegularWith (h : IsNeumaierWith G n k l a c) :
    G.IsEdgeRegularWith n k l := h.2.1

/-- Forgetful bridge from `IsNeumaierWith` to `IsNeumaier`. -/
theorem IsNeumaierWith.isNeumaier (h : IsNeumaierWith G n k l a c) : IsNeumaier G :=
  ⟨n, k, l, a, c, h⟩

/-- Regular-clique existence projection from `IsNeumaierWith`. -/
theorem IsNeumaierWith.exists_regularClique (h : IsNeumaierWith G n k l a c) :
    ∃ C : Finset V, G.IsRegularCliqueWith C c a := h.2.2

/-- Vertex cardinality equality for a Neumaier graph. -/
theorem IsNeumaierWith.card_eq (h : IsNeumaierWith G n k l a c) : Fintype.card V = n :=
  h.isEdgeRegularWith.card_eq

/-- Strict positivity of the vertex count `n` of a Neumaier graph. -/
theorem IsNeumaierWith.n_pos (h : IsNeumaierWith G n k l a c) : 0 < n :=
  h.isEdgeRegularWith.pos

/-- A Neumaier graph has a nonempty vertex type. -/
theorem IsNeumaierWith.nonempty (h : IsNeumaierWith G n k l a c) : Nonempty V :=
  h.isEdgeRegularWith.nonempty

/-- Valency regularity of a Neumaier graph. -/
theorem IsNeumaierWith.regular (h : IsNeumaierWith G n k l a c) : G.IsRegularOfDegree k :=
  h.isEdgeRegularWith.regular

/-- Strict positivity of the nexus `a` of a Neumaier graph. -/
theorem IsNeumaierWith.a_pos (h : IsNeumaierWith G n k l a c) : 0 < a :=
  let ⟨_, hC⟩ := h.exists_regularClique; hC.pos

/-- Strict positivity of the regular clique size `c` of a Neumaier graph. -/
theorem IsNeumaierWith.c_pos (h : IsNeumaierWith G n k l a c) : 0 < c :=
  let ⟨_, hC⟩ := h.exists_regularClique; hC.card_pos

/-- In any Neumaier graph, the nexus `a` is strictly smaller than the clique size `c`. -/
theorem IsNeumaierWith.a_lt_c (h : IsNeumaierWith G n k l a c) : a < c :=
  let ⟨_, hC⟩ := h.exists_regularClique; hC.lt_card_of_ne_top h.isEdgeRegularWith h.ne_top

/-- In any Neumaier graph, every regular clique has size at least `2`. -/
theorem IsNeumaierWith.two_le_c (h : IsNeumaierWith G n k l a c) : 2 ≤ c := by
  have ha := h.a_pos; have hac := h.a_lt_c; omega

/-- In any Neumaier graph, the regular clique size `c` is at most the valency `k`. -/
theorem IsNeumaierWith.c_le_k (h : IsNeumaierWith G n k l a c) : c ≤ k :=
  let ⟨_, hC⟩ := h.exists_regularClique; hC.le_deg_of_ne_top h.isEdgeRegularWith h.ne_top

/-- Every Neumaier graph has valency at least `2`. -/
theorem IsNeumaierWith.two_le_k (h : IsNeumaierWith G n k l a c) : 2 ≤ k :=
  h.two_le_c.trans h.c_le_k

/-- In any Neumaier graph, the regular clique size `c` is strictly smaller than `n`. -/
theorem IsNeumaierWith.c_lt_n (h : IsNeumaierWith G n k l a c) : c < n :=
  let ⟨_, hC⟩ := h.exists_regularClique; hC.card_lt_verts_of_ne_top h.isEdgeRegularWith h.ne_top

/-- In any Neumaier graph, `c - 2 ≤ l`. -/
theorem IsNeumaierWith.sub_two_le_l (h : IsNeumaierWith G n k l a c) : c - 2 ≤ l :=
  let ⟨_, hC⟩ := h.exists_regularClique; hC.sub_two_le_edge_common h.isEdgeRegularWith

/-- Every Neumaier graph satisfies `2 * k ≤ n + l`. -/
theorem IsNeumaierWith.two_mul_le_add_l (h : IsNeumaierWith G n k l a c) : 2 * k ≤ n + l := by
  obtain ⟨C, hC⟩ := h.exists_regularClique
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hC.card_eq.symm ▸ h.two_le_c)
  have hadj : G.Adj u v := hC.isClique hu hv huv
  have hun : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ n := by
    rw [← h.card_eq, ← Finset.card_univ]; exact Finset.card_le_univ _
  have hcard := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [h.isEdgeRegularWith.card_neighborFinset_eq u, h.isEdgeRegularWith.card_neighborFinset_eq v,
    h.isEdgeRegularWith.card_neighborFinset_inter_eq hadj] at hcard
  omega

end NeumaierProjections

/-! ### 2. Connectedness, Diameter Two or Three, and Uniqueness of `(c, a)` -/

section DiameterAndUniqueness

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k l a c : ℕ}

private lemma edist_le_one_of_mem_clique {C : Finset V} {c' a' : ℕ}
    (hC : G.IsRegularCliqueWith C c' a') {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    G.edist u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · exact (edist_eq_one_iff_adj.mpr (hC.isClique hu hv huv)).le

private lemma exists_adj_in_clique_of_notMem {C : Finset V} {c' a' : ℕ}
    (hC : G.IsRegularCliqueWith C c' a') {x : V} (hx : x ∉ C) :
    ∃ z ∈ C, G.Adj x z := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp
    (by rw [hC.card_neighborFinset_inter_eq hx]; exact hC.pos)
  rw [Finset.mem_inter, mem_neighborFinset] at hz
  exact ⟨z, hz.2, hz.1⟩

/-- Every pair of vertices in a Neumaier graph is at extended distance at most `3`. -/
theorem IsNeumaierWith.edist_le_three (h : IsNeumaierWith G n k l a c) (x y : V) :
    G.edist x y ≤ 3 := by
  obtain ⟨C, hC⟩ := h.exists_regularClique
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · exact (edist_le_one_of_mem_clique hC hx hy).trans (by decide)
  · obtain ⟨z, hz, hyz⟩ := exists_adj_in_clique_of_notMem hC hy
    calc G.edist x y
        ≤ G.edist x z + G.edist z y := G.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_le_one_of_mem_clique hC hx hz)
          (edist_eq_one_iff_adj.mpr hyz.symm).le
      _ ≤ 3 := by decide
  · obtain ⟨z, hz, hxz⟩ := exists_adj_in_clique_of_notMem hC hx
    calc G.edist x y
        ≤ G.edist x z + G.edist z y := G.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_eq_one_iff_adj.mpr hxz).le
          (edist_le_one_of_mem_clique hC hz hy)
      _ ≤ 3 := by decide
  · obtain ⟨z₁, hz₁, hxz₁⟩ := exists_adj_in_clique_of_notMem hC hx
    obtain ⟨z₂, hz₂, hyz₂⟩ := exists_adj_in_clique_of_notMem hC hy
    calc G.edist x y
        ≤ G.edist x z₁ + G.edist z₁ y := G.edist_triangle
      _ ≤ G.edist x z₁ + (G.edist z₁ z₂ + G.edist z₂ y) :=
          add_le_add le_rfl G.edist_triangle
      _ ≤ 1 + (1 + 1) := add_le_add (edist_eq_one_iff_adj.mpr hxz₁).le
          (add_le_add (edist_le_one_of_mem_clique hC hz₁ hz₂)
            (edist_eq_one_iff_adj.mpr hyz₂.symm).le)
      _ = 3 := rfl

/-- Every Neumaier graph is connected. -/
theorem IsNeumaierWith.connected (h : IsNeumaierWith G n k l a c) : G.Connected :=
  let _ : Nonempty V := h.nonempty
  ⟨fun x y ↦ reachable_of_edist_ne_top
    (ne_of_lt (lt_of_le_of_lt (h.edist_le_three x y) (by decide : (3 : ℕ∞) < ⊤)))⟩

/-- Every Neumaier graph has extended diameter at least `2`. -/
theorem IsNeumaierWith.two_le_ediam (h : IsNeumaierWith G n k l a c) : 2 ≤ G.ediam := by
  have hnt : Nontrivial V := by
    obtain ⟨u, v, huv, _⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra hcon; push Not at hcon
      exact h.ne_top (by ext a b; exact ⟨Adj.ne, hcon a b⟩)
    exact ⟨⟨u, v, huv⟩⟩
  have hne0 : G.ediam ≠ 0 := ediam_ne_zero
  have hne1 : G.ediam ≠ 1 := fun h1 ↦ h.ne_top (ediam_eq_one.mp h1)
  have h1le : 1 ≤ G.ediam := Order.one_le_iff_ne_zero.mpr hne0
  have h1lt : 1 < G.ediam := lt_of_le_of_ne h1le hne1.symm
  exact Order.add_one_le_of_lt h1lt

/-- Every Neumaier graph has extended diameter at most `3`. -/
theorem IsNeumaierWith.ediam_le_three (h : IsNeumaierWith G n k l a c) : G.ediam ≤ 3 :=
  ediam_le_of_edist_le h.edist_le_three

/-- Every Neumaier graph has diameter `2` or `3`. -/
theorem IsNeumaierWith.diam_eq_two_or_three (h : IsNeumaierWith G n k l a c) :
    G.diam = 2 ∨ G.diam = 3 := by
  have hne_top : G.ediam ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt h.ediam_le_three (by decide : (3 : ℕ∞) < ⊤))
  have hcoe : (G.diam : ℕ∞) = G.ediam := natCast_diam_eq_ediam_iff.mpr hne_top
  have h2 : 2 ≤ G.diam := by exact_mod_cast hcoe ▸ h.two_le_ediam
  have h3 : G.diam ≤ 3 := by exact_mod_cast hcoe ▸ h.ediam_le_three
  omega

/-- Parameter-free connectedness of a Neumaier graph. -/
theorem IsNeumaier.connected (h : IsNeumaier G) : G.Connected :=
  let ⟨_, _, _, _, _, h'⟩ := h; h'.connected

/-- Parameter-free diameter dichotomy (`2` or `3`) for a Neumaier graph. -/
theorem IsNeumaier.diam_eq_two_or_three (h : IsNeumaier G) : G.diam = 2 ∨ G.diam = 3 :=
  let ⟨_, _, _, _, _, h'⟩ := h; h'.diam_eq_two_or_three

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma walk_eq_or_adj_of_forall_common {p q : V}
    (hstep : ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z)
    (w : G.Walk p q) : p = q ∨ G.Adj p q := by
  induction w with
  | nil => exact Or.inl rfl
  | @cons p r q hpr _ ih =>
    rcases ih with rfl | hrq
    · exact Or.inr hpr
    · by_cases hpq : p = q
      · exact Or.inl hpq
      · exact Or.inr (hstep hpr.symm hrq hpq)

/-- In any Neumaier graph, `l + 1 < k`. -/
theorem IsNeumaierWith.l_add_one_lt_k (h : IsNeumaierWith G n k l a c) : l + 1 < k := by
  obtain ⟨C, hC⟩ := h.exists_regularClique
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hC.card_eq.symm ▸ h.two_le_c)
  have hadj : G.Adj u v := hC.isClique hu hv huv
  have hle : l ≤ k - 1 := by
    have hsub : G.neighborFinset u ∩ G.neighborFinset v ⊆ (G.neighborFinset u).erase v := by
      intro w hw
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.2.ne.symm, (mem_neighborFinset G u w).mpr hw.1⟩
    have hcard := Finset.card_le_card hsub
    rw [h.isEdgeRegularWith.card_neighborFinset_inter_eq hadj,
      Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr hadj),
      h.isEdgeRegularWith.card_neighborFinset_eq u] at hcard
    exact hcard
  by_contra hnot
  have hk2 : 2 ≤ k := h.two_le_k
  have hlk : l = k - 1 := by omega
  have hstep : ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z := by
    intro x y z hxy hxz hyz
    have heq : G.neighborFinset x ∩ G.neighborFinset y = (G.neighborFinset x).erase y := by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
      · rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨hw.2.ne.symm, (mem_neighborFinset G x w).mpr hw.1⟩
      · rw [h.isEdgeRegularWith.card_neighborFinset_inter_eq hxy,
          Finset.card_erase_of_mem ((mem_neighborFinset G x y).mpr hxy),
          h.isEdgeRegularWith.card_neighborFinset_eq x, hlk]
    have hz_mem : z ∈ (G.neighborFinset x).erase y :=
      Finset.mem_erase.mpr ⟨hyz.symm, (mem_neighborFinset G x z).mpr hxz⟩
    rw [← heq, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz_mem
    exact hz_mem.2
  exact h.ne_top (by
    ext p q
    refine ⟨Adj.ne, fun hpq ↦ ?_⟩
    obtain ⟨w⟩ := h.connected p q
    exact (walk_eq_or_adj_of_forall_common hstep w).resolve_left hpq)

private lemma regularClique_quad_eq_zero (h : IsNeumaierWith G n k l a c)
    {D : Finset V} {c₀ a₀ : ℕ} (hD : G.IsRegularCliqueWith D c₀ a₀) :
    ((n : ℤ) + (l : ℤ) - 2 * (k : ℤ)) * (c₀ : ℤ) ^ 2 +
        (((k : ℤ) + 1) * ((k : ℤ) + 2) - ((l : ℤ) + 2) * (n : ℤ) - (l : ℤ) - 2) * (c₀ : ℤ) +
        ((l : ℤ) + 1 - (k : ℤ)) * (n : ℤ) = 0 := by
  have hG := h.isEdgeRegularWith
  have htop := h.ne_top
  have ha0 : 0 < a₀ := hD.pos
  have hac0 : a₀ < c₀ := hD.lt_card_of_ne_top hG htop
  have hc0k : c₀ ≤ k := hD.le_deg_of_ne_top hG htop
  have hc0n : c₀ < n := hD.card_lt_verts_of_ne_top hG htop
  have hc0l : c₀ - 2 ≤ l := hD.sub_two_le_edge_common hG
  have heq1N := hD.card_edgesBetween_compl_eq hG
  have heq2N := hD.sub_one_mul_edge_common_eq hG
  have heq1 : (c₀ : ℤ) * ((k : ℤ) + 1 - (c₀ : ℤ)) = ((n : ℤ) - (c₀ : ℤ)) * (a₀ : ℤ) := by
    have hnat : ((c₀ * (k + 1 - c₀) : ℕ) : ℤ) = (((n - c₀) * a₀ : ℕ) : ℤ) := by
      exact_mod_cast heq1N
    push_cast at hnat
    rwa [Nat.cast_sub (by omega : c₀ ≤ k + 1), Nat.cast_sub (by omega : c₀ ≤ n), Nat.cast_add,
      Nat.cast_one] at hnat
  have heq2 : ((c₀ : ℤ) - 1) * ((l : ℤ) + 2 - (c₀ : ℤ)) =
      ((k : ℤ) + 1 - (c₀ : ℤ)) * ((a₀ : ℤ) - 1) := by
    have hnat : (((c₀ - 1) * (l + 2 - c₀) : ℕ) : ℤ) =
        (((k + 1 - c₀) * (a₀ - 1) : ℕ) : ℤ) := by
      exact_mod_cast heq2N
    push_cast at hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ c₀), Nat.cast_sub (by omega : c₀ ≤ l + 2),
      Nat.cast_sub (by omega : c₀ ≤ k + 1), Nat.cast_sub (by omega : 1 ≤ a₀),
      Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hnat
  linear_combination ((k : ℤ) + 1 - (c₀ : ℤ)) * heq1 - ((n : ℤ) - (c₀ : ℤ)) * heq2

/-- Any regular clique in a Neumaier graph with parameters `(n, k, l; a, c)` necessarily has size
`c` and nexus `a`. -/
theorem IsNeumaierWith.eq_params_of_isRegularCliqueWith (h : IsNeumaierWith G n k l a c)
    {D : Finset V} {c' a' : ℕ} (hD : G.IsRegularCliqueWith D c' a') :
    c' = c ∧ a' = a := by
  obtain ⟨C, hC⟩ := h.exists_regularClique
  have hq1 := regularClique_quad_eq_zero h hC
  have hq2 := regularClique_quad_eq_zero h hD
  set A : ℤ := (n : ℤ) + (l : ℤ) - 2 * (k : ℤ)
  set C0 : ℤ := ((l : ℤ) + 1 - (k : ℤ)) * (n : ℤ)
  have hprod : ((c' : ℤ) - (c : ℤ)) * (A * (c' : ℤ) * (c : ℤ) - C0) = 0 := by
    linear_combination (c : ℤ) * hq2 - (c' : ℤ) * hq1
  have hA0 : 0 ≤ A := by
    have h2k : 2 * k ≤ n + l := h.two_mul_le_add_l
    dsimp [A]; omega
  have hC0 : C0 < 0 := by
    have hlk : (l : ℤ) + 1 - (k : ℤ) < 0 := by
      have := h.l_add_one_lt_k; omega
    have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr h.n_pos
    exact mul_neg_of_neg_of_pos hlk hn
  have hpos : 0 < A * (c' : ℤ) * (c : ℤ) - C0 := by
    have h1 : 0 ≤ A * (c' : ℤ) * (c : ℤ) :=
      mul_nonneg (mul_nonneg hA0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  have hcc : c' = c := by
    rcases mul_eq_zero.mp hprod with hsub | hzero
    · exact_mod_cast sub_eq_zero.mp hsub
    · linarith
  refine ⟨hcc, ?_⟩
  have h1 := hC.card_edgesBetween_compl_eq h.isEdgeRegularWith
  have h2 := hD.card_edgesBetween_compl_eq h.isEdgeRegularWith
  rw [hcc] at h2
  have hnc : 0 < n - c := Nat.sub_pos_of_lt h.c_lt_n
  exact Nat.eq_of_mul_eq_mul_left hnc (h2.symm.trans h1)

/-- The parameter tuple `(n, k, l, a, c)` of a Neumaier graph is uniquely determined by `G`. -/
theorem IsNeumaierWith.eq_of_isNeumaierWith (h₁ : IsNeumaierWith G n k l a c)
    {n' k' l' a' c' : ℕ} (h₂ : IsNeumaierWith G n' k' l' a' c') :
    n = n' ∧ k = k' ∧ l = l' ∧ a = a' ∧ c = c' := by
  have hn : n = n' := h₁.card_eq.symm.trans h₂.card_eq
  obtain ⟨x⟩ := h₁.nonempty
  have hk : k = k' := (h₁.regular x).symm.trans (h₂.regular x)
  obtain ⟨C, hC⟩ := h₁.exists_regularClique
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hC.card_eq.symm ▸ h₁.two_le_c)
  have hl : l = l' :=
    (h₁.isEdgeRegularWith.card_commonNeighbors_eq (hC.isClique hu hv huv)).symm.trans
      (h₂.isEdgeRegularWith.card_commonNeighbors_eq (hC.isClique hu hv huv))
  obtain ⟨D, hD⟩ := h₂.exists_regularClique
  obtain ⟨hc, ha⟩ := h₁.eq_params_of_isRegularCliqueWith hD
  exact ⟨hn, hk, hl, ha.symm, hc.symm⟩

end DiameterAndUniqueness

/-! ### 3. Complete Graph Criterion -/

section CompleteGraphCriterion

/-- If a regular graph `G` has a regular clique whose nexus equals its clique size, then `G` is
the complete graph. -/
theorem eq_top_of_isRegularCliqueWith_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {C : Finset V} {c : ℕ} (hC : G.IsRegularCliqueWith C c c) : G = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  have hnbr : G.neighborFinset x₀ = Finset.univ.erase x₀ := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦
      Finset.mem_erase.mpr ⟨((mem_neighborFinset G x₀ y).mp hy).ne.symm, Finset.mem_univ y⟩) ?_
    refine Finset.card_le_card fun y hy ↦ ?_
    rw [Finset.mem_erase] at hy
    rw [mem_neighborFinset]
    by_cases hyC : y ∈ C
    · exact hC.isClique hx₀ hyC hy.1.symm
    · have hsub : G.neighborFinset y ∩ C = C :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hC.card_neighborFinset_inter_eq hyC, hC.card_eq])
      have hx₀_nbr : x₀ ∈ G.neighborFinset y :=
        (Finset.mem_inter.mp (hsub ▸ hx₀)).1
      exact ((mem_neighborFinset G y x₀).mp hx₀_nbr).symm
  have hk : k = Fintype.card V - 1 := by
    rw [← hreg x₀, ← card_neighborFinset_eq_degree, hnbr,
      Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
  ext u v
  refine ⟨Adj.ne, fun huv ↦ ?_⟩
  exact (G.degree_eq_card_sub_one u).mp (hk ▸ hreg u) ((top_adj u v).mp huv)

end CompleteGraphCriterion

/-! ### 4. Equitable Partition and Eigenvalues -/

section EquitableEigenvalues

open scoped Matrix

/-- Two-cell partition `V → Bool` induced by a vertex subset `C : Finset V` (`true` on `C`,
`false` outside `C`). -/
def cliquePartition {V : Type*} [DecidableEq V] (C : Finset V) (x : V) : Bool :=
  decide (x ∈ C)

/-- Definitional unfolding of `cliquePartition`. -/
theorem cliquePartition_def {V : Type*} [DecidableEq V] (C : Finset V) (x : V) :
    cliquePartition C x = decide (x ∈ C) :=
  rfl

/-- `cliquePartition C x = true` iff `x ∈ C`. -/
@[simp, grind =]
theorem cliquePartition_eq_true_iff {V : Type*} [DecidableEq V] {C : Finset V} {x : V} :
    cliquePartition C x = true ↔ x ∈ C :=
  decide_eq_true_iff

/-- `cliquePartition C x = false` iff `x ∉ C`. -/
@[simp, grind =]
theorem cliquePartition_eq_false_iff {V : Type*} [DecidableEq V] {C : Finset V} {x : V} :
    cliquePartition C x = false ↔ x ∉ C :=
  decide_eq_false_iff_not

/-- When `G ≠ ⊤` and `G.IsRegularCliqueWith C c a`, `cliquePartition C : V → Bool` is
surjective. -/
theorem surjective_cliquePartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {c a : ℕ}
    (hC : G.IsRegularCliqueWith C c a) (htop : G ≠ ⊤) :
    Function.Surjective (cliquePartition C) := by
  intro b
  cases b
  · obtain ⟨y, hy⟩ := hC.exists_notMem_of_ne_top htop
    exact ⟨y, cliquePartition_eq_false_iff.mpr hy⟩
  · obtain ⟨x, hx⟩ := hC.nonempty
    exact ⟨x, cliquePartition_eq_true_iff.mpr hx⟩

/-- Quotient matrix `[[c - 1, k - c + 1], [a, k - a]]` of the two-cell partition induced by a
`(c, a)`-regular clique in a `k`-regular graph. -/
def cliqueQuotientMatrix (k a c : ℕ) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | true, true => (c : ℝ) - 1
    | true, false => (k : ℝ) - (c : ℝ) + 1
    | false, true => (a : ℝ)
    | false, false => (k : ℝ) - (a : ℝ)

/-- Definitional unfolding of `cliqueQuotientMatrix`. -/
theorem cliqueQuotientMatrix_def (k a c : ℕ) :
    cliqueQuotientMatrix k a c =
      Matrix.of fun i j ↦
        match i, j with
        | true, true => (c : ℝ) - 1
        | true, false => (k : ℝ) - (c : ℝ) + 1
        | false, true => (a : ℝ)
        | false, false => (k : ℝ) - (a : ℝ) :=
  rfl

/-- Entry evaluation of `cliqueQuotientMatrix`. -/
@[simp, grind =]
theorem cliqueQuotientMatrix_apply (k a c : ℕ) (i j : Bool) :
    cliqueQuotientMatrix k a c i j =
      match i, j with
      | true, true => (c : ℝ) - 1
      | true, false => (k : ℝ) - (c : ℝ) + 1
      | false, true => (a : ℝ)
      | false, false => (k : ℝ) - (a : ℝ) :=
  rfl

private lemma sum_adjMatrix_filter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (s : Finset V) :
    ∑ j ∈ s, G.adjMatrix ℝ i j = ((G.neighborFinset i ∩ s).card : ℝ) := by
  have hterm : ∀ j : V, G.adjMatrix ℝ i j =
      if j ∈ G.neighborFinset i then (1 : ℝ) else 0 := fun j ↦ by
    by_cases hij : G.Adj i j <;> simp [adjMatrix_apply, mem_neighborFinset, hij]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- A `(c, a)`-regular clique `C` in a `k`-regular graph `G` yields an equitable partition
`cliquePartition C` of `G.adjMatrix ℝ` with quotient matrix `cliqueQuotientMatrix k a c`. -/
theorem isEquitablePartition_cliquePartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {C : Finset V} {c a : ℕ} (hC : G.IsRegularCliqueWith C c a) :
    Matrix.IsEquitablePartition (cliquePartition C) (cliqueQuotientMatrix k a c)
      (G.adjMatrix ℝ) := by
  intro i b
  rw [sum_adjMatrix_filter_eq]
  have hdeg : (G.neighborFinset i).card = k := by
    rw [card_neighborFinset_eq_degree, hreg i]
  by_cases hi : i ∈ C
  · have htrue : (Finset.univ.filter (fun j ↦ cliquePartition C j = true)) = C := by
      ext j; simp
    have hfalse : (Finset.univ.filter (fun j ↦ cliquePartition C j = false)) =
        Finset.univ \ C := by
      ext j; simp
    have hin : (G.neighborFinset i ∩ C).card = c - 1 :=
      hC.card_neighborFinset_inter_eq_sub_one hi
    have hc1 : 1 ≤ c := hC.card_pos
    have hck : c - 1 ≤ k := by
      rw [← hin, ← hdeg]; exact Finset.card_le_card Finset.inter_subset_left
    have hpi : cliquePartition C i = true := cliquePartition_eq_true_iff.mpr hi
    cases b
    · rw [hfalse, hpi, cliqueQuotientMatrix_apply]
      have hsdiff : G.neighborFinset i ∩ (Finset.univ \ C) = G.neighborFinset i \ C := by
        ext j; simp [and_comm]
      have hcard : (G.neighborFinset i \ C).card = k - (c - 1) := by
        have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset i) C
        rw [hin, hdeg] at hadd; omega
      rw [hsdiff, hcard, Nat.cast_sub hck, Nat.cast_sub hc1, Nat.cast_one]
      ring
    · rw [htrue, hpi, cliqueQuotientMatrix_apply, hin, Nat.cast_sub hc1, Nat.cast_one]
  · have htrue : (Finset.univ.filter (fun j ↦ cliquePartition C j = true)) = C := by
      ext j; simp
    have hfalse : (Finset.univ.filter (fun j ↦ cliquePartition C j = false)) =
        Finset.univ \ C := by
      ext j; simp
    have hin : (G.neighborFinset i ∩ C).card = a := hC.card_neighborFinset_inter_eq hi
    have hak : a ≤ k := by
      rw [← hin, ← hdeg]; exact Finset.card_le_card Finset.inter_subset_left
    have hpi : cliquePartition C i = false := cliquePartition_eq_false_iff.mpr hi
    cases b
    · rw [hfalse, hpi, cliqueQuotientMatrix_apply]
      have hsdiff : G.neighborFinset i ∩ (Finset.univ \ C) = G.neighborFinset i \ C := by
        ext j; simp [and_comm]
      have hcard : (G.neighborFinset i \ C).card = k - a := by
        have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset i) C
        rw [hin, hdeg] at hadd; omega
      rw [hsdiff, hcard, Nat.cast_sub hak]
    · rw [htrue, hpi, cliqueQuotientMatrix_apply, hin]

/-- Specialization of `isEquitablePartition_cliquePartition` to `IsNeumaierWith`. -/
theorem IsNeumaierWith.isEquitablePartition_cliquePartition {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k l a c : ℕ}
    (h : IsNeumaierWith G n k l a c) {C : Finset V} (hC : G.IsRegularCliqueWith C c a) :
    Matrix.IsEquitablePartition (cliquePartition C) (cliqueQuotientMatrix k a c)
      (G.adjMatrix ℝ) :=
  Papers.arxiv_2308_11572.isEquitablePartition_cliquePartition h.regular hC

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun i := i == 0
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Exact factored characteristic polynomial of `cliqueQuotientMatrix k a c`. -/
theorem charpoly_cliqueQuotientMatrix (k a c : ℕ) :
    (cliqueQuotientMatrix k a c).charpoly =
      (Polynomial.X - Polynomial.C (k : ℝ)) *
        (Polynomial.X - Polynomial.C ((c : ℝ) - (a : ℝ) - 1)) := by
  rw [← Matrix.charpoly_reindex boolEquivFinTwo (cliqueQuotientMatrix k a c),
    Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, boolEquivFinTwo]
  ring

/-- The valency `(k : ℝ)` is a root of the characteristic polynomial of
`cliqueQuotientMatrix k a c`. -/
theorem isRoot_charpoly_cliqueQuotientMatrix_deg (k a c : ℕ) :
    (cliqueQuotientMatrix k a c).charpoly.IsRoot (k : ℝ) := by
  rw [Polynomial.IsRoot, charpoly_cliqueQuotientMatrix]
  simp

/-- The difference `(c : ℝ) - a - 1` is a root of the characteristic polynomial of
`cliqueQuotientMatrix k a c`. -/
theorem isRoot_charpoly_cliqueQuotientMatrix_sub (k a c : ℕ) :
    (cliqueQuotientMatrix k a c).charpoly.IsRoot ((c : ℝ) - (a : ℝ) - 1) := by
  rw [Polynomial.IsRoot, charpoly_cliqueQuotientMatrix]
  simp

/-- The valency `(k : ℝ)` is an adjacency eigenvalue of any `(n, k, l; a, c)`-Neumaier graph. -/
theorem IsNeumaierWith.isRoot_charpoly_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k l a c : ℕ}
    (h : IsNeumaierWith G n k l a c) :
    (G.adjMatrix ℝ).charpoly.IsRoot (k : ℝ) := by
  obtain ⟨C, hC⟩ := h.exists_regularClique
  exact (h.isEquitablePartition_cliquePartition hC).isRoot_charpoly
    (surjective_cliquePartition hC h.ne_top) (isRoot_charpoly_cliqueQuotientMatrix_deg k a c)

/-- The value `(c : ℝ) - a - 1` is an adjacency eigenvalue of any `(n, k, l; a, c)`-Neumaier
graph. -/
theorem IsNeumaierWith.isRoot_charpoly_clique_eig {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k l a c : ℕ}
    (h : IsNeumaierWith G n k l a c) :
    (G.adjMatrix ℝ).charpoly.IsRoot ((c : ℝ) - (a : ℝ) - 1) := by
  obtain ⟨C, hC⟩ := h.exists_regularClique
  exact (h.isEquitablePartition_cliquePartition hC).isRoot_charpoly
    (surjective_cliquePartition hC h.ne_top)
    (isRoot_charpoly_cliqueQuotientMatrix_sub k a c)

end EquitableEigenvalues

/-! ### 5. Complete Bipartite Characterization and Diameter-Two Vertex Bound -/

section CompleteBipartiteAndDiamTwoBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma nonempty_iso_completeBipartiteGraph_of_isSRGWith_zero_self
    {n k : ℕ} (hSRG : G.IsSRGWith n k 0 k) (hk : 0 < k) (hn : 0 < n) :
    Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin k)) := by
  classical
  have hn_eq : n = 2 * k := by
    have hpar := IsSRGWith.param_eq G hSRG hn
    have h1 : k * (k - 1) = (n - k - 1) * k := by simpa using hpar
    rw [mul_comm (n - k - 1) k] at h1
    have h2 := Nat.eq_of_mul_eq_mul_left hk h1
    have hk_le_n : k + 1 ≤ n := by
      by_contra hlt
      have : n - k - 1 = 0 := by omega
      rw [this] at h2
      have hk1 : k = 1 := by omega
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hSRG.card ▸ hn)
      by_cases hn1 : n = 1
      · have hdeg := hSRG.regular x₀
        rw [← card_neighborFinset_eq_degree] at hdeg
        have hle : (G.neighborFinset x₀).card ≤ (Finset.univ.erase x₀).card :=
          Finset.card_le_card fun y hy ↦ Finset.mem_erase.mpr
            ⟨((mem_neighborFinset G x₀ y).mp hy).ne.symm, Finset.mem_univ y⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hSRG.card,
          hn1, hdeg, hk1] at hle
        omega
      · omega
    omega
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hSRG.card ▸ hn)
  let B : Finset V := G.neighborFinset x₀
  let A : Finset V := Finset.univ \ B
  have hB_card : B.card = k := by
    rw [card_neighborFinset_eq_degree, hSRG.regular x₀]
  have hA_card : A.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hSRG.card,
      hB_card, hn_eq]; omega
  have hnbr_A : ∀ u ∈ A, G.neighborFinset u = B := by
    intro u hu
    by_cases hux : u = x₀
    · subst hux; rfl
    · have hnadj : ¬ G.Adj x₀ u := fun hadj ↦
        (Finset.mem_sdiff.mp hu).2 ((mem_neighborFinset G x₀ u).mpr hadj)
      have hinter : (G.neighborFinset x₀ ∩ G.neighborFinset u).card = k := by
        rw [G.card_neighborFinset_inter_eq_card_commonNeighbors,
          hSRG.of_not_adj (Ne.symm hux) hnadj]
      have hsub1 : G.neighborFinset x₀ ∩ G.neighborFinset u = B :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hinter, hB_card])
      have hdeg_u : (G.neighborFinset u).card = k := by
        rw [card_neighborFinset_eq_degree, hSRG.regular u]
      have hsub2 : G.neighborFinset x₀ ∩ G.neighborFinset u = G.neighborFinset u :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hinter, hdeg_u])
      exact hsub2.symm.trans hsub1
  have hB_indep : ∀ v₁ ∈ B, ∀ v₂ ∈ B, ¬ G.Adj v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂ hadj
    have hx_mem : x₀ ∈ G.commonNeighbors v₁ v₂ := by
      rw [mem_commonNeighbors]
      exact ⟨((mem_neighborFinset G x₀ v₁).mp hv₁).symm,
        ((mem_neighborFinset G x₀ v₂).mp hv₂).symm⟩
    have h0 : Fintype.card (G.commonNeighbors v₁ v₂) = 0 := hSRG.of_adj v₁ v₂ hadj
    have hpos : 0 < Fintype.card (G.commonNeighbors v₁ v₂) :=
      Fintype.card_pos_iff.mpr ⟨⟨x₀, hx_mem⟩⟩
    omega
  have hA_indep : ∀ u₁ ∈ A, ∀ u₂ ∈ A, ¬ G.Adj u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hadj
    have hu₂_nbr : u₂ ∈ G.neighborFinset u₁ := (mem_neighborFinset G u₁ u₂).mpr hadj
    rw [hnbr_A u₁ hu₁] at hu₂_nbr
    exact (Finset.mem_sdiff.mp hu₂).2 hu₂_nbr
  have hAB_adj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := by
    intro u hu v hv
    rw [← mem_neighborFinset, hnbr_A u hu]; exact hv
  have eA : A ≃ Fin k := (Fintype.equivFinOfCardEq (by simp [hA_card]))
  have eB : B ≃ Fin k := (Fintype.equivFinOfCardEq (by simp [hB_card]))
  let toSum (v : V) : Fin k ⊕ Fin k :=
    if hv : v ∈ B then Sum.inr (eB ⟨v, hv⟩) else Sum.inl (eA ⟨v, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v, hv⟩⟩)
  let ofSum : Fin k ⊕ Fin k → V
    | Sum.inl i => (eA.symm i).1
    | Sum.inr j => (eB.symm j).1
  have hleft : Function.LeftInverse ofSum toSum := fun v ↦ by
    by_cases hv : v ∈ B
    · simp [toSum, ofSum, hv]
    · simp [toSum, ofSum, hv]
  have hright : Function.RightInverse ofSum toSum := fun s ↦ by
    rcases s with i | j
    · have hiA : (eA.symm i).1 ∈ A := (eA.symm i).2
      have hiB : (eA.symm i).1 ∉ B := (Finset.mem_sdiff.mp hiA).2
      simp [toSum, ofSum, hiB]
    · have hjB : (eB.symm j).1 ∈ B := (eB.symm j).2
      simp [toSum, ofSum, hjB]
  refine ⟨⟨⟨toSum, ofSum, hleft, hright⟩, ?_⟩⟩
  intro s₁ s₂
  change (completeBipartiteGraph (Fin k) (Fin k)).Adj (toSum s₁) (toSum s₂) ↔ G.Adj s₁ s₂
  by_cases hs₁ : s₁ ∈ B <;> by_cases hs₂ : s₂ ∈ B
  · simpa [toSum, hs₁, hs₂] using hB_indep s₁ hs₁ s₂ hs₂
  · have hs₂A : s₂ ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₂, hs₂⟩
    simpa [toSum, hs₁, hs₂] using (hAB_adj s₂ hs₂A s₁ hs₁).symm
  · have hs₁A : s₁ ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₁, hs₁⟩
    simpa [toSum, hs₁, hs₂] using hAB_adj s₁ hs₁A s₂ hs₂
  · have hs₁A : s₁ ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₁, hs₁⟩
    have hs₂A : s₂ ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₂, hs₂⟩
    simpa [toSum, hs₁, hs₂] using hA_indep s₁ hs₁A s₂ hs₂A

/-- A Neumaier graph with clique size `c = 2` has `a = 1`, `l = 0`, is strongly regular with
parameters `(n, k, 0, k)`, and is isomorphic to the complete bipartite graph `K_{k, k}`. -/
theorem IsNeumaierWith.of_c_eq_two {n k l a : ℕ} (h : IsNeumaierWith G n k l a 2) :
    a = 1 ∧ l = 0 ∧ G.IsSRGWith n k 0 k ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin k)) := by
  have ha : a = 1 := by have := h.a_pos; have := h.a_lt_c; omega
  subst ha
  obtain ⟨C, hC⟩ := h.exists_regularClique
  have hl : l = 0 := by
    have := hC.edge_common_eq_of_eq_one_of_ne_top h.isEdgeRegularWith rfl h.ne_top
    simpa using this
  subst hl
  have hSRG : G.IsSRGWith n k 0 k :=
    hC.isSRGWith_of_card_eq_two h.isEdgeRegularWith h.ne_top
  refine ⟨rfl, rfl, hSRG, nonempty_iso_completeBipartiteGraph_of_isSRGWith_zero_self
    hSRG (Nat.lt_of_lt_of_le (by decide) h.two_le_k) h.n_pos⟩

/-- A Neumaier graph with `l = 0` has `c = 2`, `a = 1`, is strongly regular with parameters
`(n, k, 0, k)`, and is isomorphic to the complete bipartite graph `K_{k, k}`. -/
theorem IsNeumaierWith.of_l_eq_zero {n k a c : ℕ} (h : IsNeumaierWith G n k 0 a c) :
    c = 2 ∧ a = 1 ∧ G.IsSRGWith n k 0 k ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin k)) := by
  have hc : c = 2 := by have := h.two_le_c; have := h.sub_two_le_l; omega
  subst hc
  obtain ⟨ha, _, hSRG, hiso⟩ := h.of_c_eq_two
  exact ⟨rfl, ha, hSRG, hiso⟩

/-- A Neumaier graph with `c = 2` is complete multipartite. -/
theorem IsNeumaierWith.isCompleteMultipartite_of_c_eq_two {n k l a : ℕ}
    (h : IsNeumaierWith G n k l a 2) : G.IsCompleteMultipartite := by
  obtain ⟨_, _, _, ⟨φ⟩⟩ := h.of_c_eq_two
  exact (IsCompleteMultipartite.completeBipartiteGraph (Fin k) (Fin k)).comap φ.toEmbedding

/-- A Neumaier graph with `l = 0` is complete multipartite. -/
theorem IsNeumaierWith.isCompleteMultipartite_of_l_eq_zero {n k a c : ℕ}
    (h : IsNeumaierWith G n k 0 a c) : G.IsCompleteMultipartite := by
  obtain ⟨_, _, _, ⟨φ⟩⟩ := h.of_l_eq_zero
  exact (IsCompleteMultipartite.completeBipartiteGraph (Fin k) (Fin k)).comap φ.toEmbedding

/-- Every Neumaier graph of diameter at most `2` satisfies
`n ≤ max (1 + k + k * (k - 2)) (2 * k)`. -/
theorem IsNeumaierWith.card_le_of_ediam_le_two {n k l a c : ℕ}
    (h : IsNeumaierWith G n k l a c) (hdiam : G.ediam ≤ 2) :
    n ≤ max (1 + k + k * (k - 2)) (2 * k) := by
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · obtain ⟨_, _, _, ⟨φ⟩⟩ := h.of_l_eq_zero
    have hn : n = 2 * k := by
      rw [← h.card_eq, Fintype.card_congr φ.toEquiv, Fintype.card_sum, Fintype.card_fin]
      omega
    rw [hn]; exact le_max_right _ _
  · obtain ⟨x⟩ := h.nonempty
    let S2 : Finset V := (G.neighborFinset x).biUnion fun y ↦
      G.neighborFinset y \ ({x} ∪ G.neighborFinset x)
    have hcov : (Finset.univ : Finset V) ⊆ ({x} ∪ G.neighborFinset x) ∪ S2 := by
      intro z _
      have hle : G.edist x z ≤ 2 := edist_le_ediam.trans hdiam
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hle1 : G.edist x z ≤ 1 := Order.le_of_lt_add_one hlt
        rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_neighborFinset G x z).mpr hadj))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self x))
      · obtain ⟨hne, hnadj, y, hy⟩ := edist_eq_two_iff.mp heq
        rw [mem_commonNeighbors] at hy
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩)
        · exact (mem_neighborFinset G x y).mpr hy.1
        · rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union, Finset.mem_singleton,
            mem_neighborFinset]
          exact ⟨hy.2.symm, not_or.mpr ⟨hne.symm, hnadj⟩⟩
    have hcard_fib : ∀ y ∈ G.neighborFinset x,
        (G.neighborFinset y \ ({x} ∪ G.neighborFinset x)).card ≤ k - 2 := by
      intro y hy
      have hxy : G.Adj x y := (mem_neighborFinset G x y).mp hy
      have hx_in : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr hxy.symm
      have hinter_pos : 0 < (G.neighborFinset x ∩ G.neighborFinset y).card := by
        rw [h.isEdgeRegularWith.card_neighborFinset_inter_eq hxy]; exact hlpos
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
      have hwx : w ≠ x := fun hwx ↦
        G.notMem_neighborFinset_self x (hwx ▸ (Finset.mem_inter.mp hw).1)
      have hsub : ({x, w} : Finset V) ⊆ G.neighborFinset y ∩ ({x} ∪ G.neighborFinset x) := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzw
        · subst hzx
          exact Finset.mem_inter.mpr ⟨hx_in, Finset.mem_union_left _ (Finset.mem_singleton_self z)⟩
        · subst hzw
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2,
            Finset.mem_union_right _ (Finset.mem_inter.mp hw).1⟩
      have h2le : 2 ≤ (G.neighborFinset y ∩ ({x} ∪ G.neighborFinset x)).card := by
        rw [← Finset.card_pair hwx.symm]; exact Finset.card_le_card hsub
      have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset y) ({x} ∪ G.neighborFinset x)
      rw [h.isEdgeRegularWith.card_neighborFinset_eq y] at hadd
      omega
    have hS2_card : S2.card ≤ k * (k - 2) := by
      calc S2.card
          ≤ ∑ y ∈ G.neighborFinset x, (G.neighborFinset y \ ({x} ∪ G.neighborFinset x)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ G.neighborFinset x, (k - 2) := Finset.sum_le_sum hcard_fib
        _ = (G.neighborFinset x).card * (k - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = k * (k - 2) := by rw [h.isEdgeRegularWith.card_neighborFinset_eq x]
    have hle_univ : n ≤ 1 + k + k * (k - 2) := by
      calc n = (Finset.univ : Finset V).card := by rw [Finset.card_univ, h.card_eq]
        _ ≤ (({x} ∪ G.neighborFinset x) ∪ S2).card := Finset.card_le_card hcov
        _ ≤ ({x} ∪ G.neighborFinset x).card + S2.card := Finset.card_union_le _ _
        _ ≤ (({x} : Finset V).card + (G.neighborFinset x).card) + S2.card :=
            add_le_add (Finset.card_union_le _ _) le_rfl
        _ = (1 + k) + S2.card := by
            rw [Finset.card_singleton, h.isEdgeRegularWith.card_neighborFinset_eq x]
        _ ≤ 1 + k + k * (k - 2) := add_le_add le_rfl hS2_card
    exact hle_univ.trans (le_max_left _ _)

/-- Distance-universal formulation of the diameter-`2` vertex-count upper bound. -/
theorem IsNeumaierWith.card_le_of_forall_edist_le_two {n k l a c : ℕ}
    (h : IsNeumaierWith G n k l a c) (hdist : ∀ x y : V, G.edist x y ≤ 2) :
    n ≤ max (1 + k + k * (k - 2)) (2 * k) :=
  h.card_le_of_ediam_le_two (ediam_le_of_edist_le hdist)

end CompleteBipartiteAndDiamTwoBound

/-! ### 6. Double Counting Identity -/

section CountingLemma

/-- Double-counting edge identity between a `(c, a)`-regular clique `C` and its complement in a
`k`-regular graph on `n` vertices: `c * (k + 1 - c) = (n - c) * a`. -/
theorem lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hcard : Fintype.card V = n)
    (hreg : G.IsRegularOfDegree k) {C : Finset V} {c a : ℕ}
    (hC : G.IsRegularCliqueWith C c a) : c * (k + 1 - c) = (n - c) * a := by
  have hc1 : 1 ≤ c := hC.card_pos
  have hdeg_sdiff : ∀ x ∈ C, (G.neighborFinset x \ C).card = k + 1 - c := by
    intro x hx
    have h1 := hC.card_neighborFinset_inter_eq_sub_one hx
    have h2 : (G.neighborFinset x).card = k := by
      rw [card_neighborFinset_eq_degree, hreg x]
    have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset x) C
    rw [h1, h2] at hadd
    omega
  have hcnt := Finset.card_mul_eq_card_mul G.Adj (s := C) (t := Finset.univ \ C)
    (m := k + 1 - c) (n := a)
    (fun x hx ↦ by
      rw [show (Finset.univ \ C).bipartiteAbove G.Adj x = G.neighborFinset x \ C by
          ext y; simp [Finset.mem_bipartiteAbove, and_comm],
        hdeg_sdiff x hx])
    (fun y hy ↦ by
      rw [show C.bipartiteBelow G.Adj y = G.neighborFinset y ∩ C by
          ext x; simp [Finset.mem_bipartiteBelow, adj_comm, and_comm],
        hC.card_neighborFinset_inter_eq (Finset.mem_sdiff.mp hy).2])
  have hcompl : (Finset.univ \ C).card = n - c := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hcard, hC.card_eq]
  rwa [hC.card_eq, hcompl] at hcnt

/-- Double-counting edge identity specialized to `IsNeumaierWith`. -/
theorem IsNeumaierWith.counting {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k l a c : ℕ} (h : IsNeumaierWith G n k l a c) :
    c * (k + 1 - c) = (n - c) * a :=
  let ⟨_, hC⟩ := h.exists_regularClique
  lemma_2_1 h.card_eq h.regular hC

end CountingLemma

/-! ### 7. Right-Translation Cayley Graphs (`SimpleGraph.rightCayley`) and Clique Translation -/

section RightCayley

/-- Scoped decidable adjacency instance for `SimpleGraph.rightCayley S`. -/
scoped instance instDecidableRelRightCayleyAdj {G : Type*} [Group G] [DecidableEq G]
    (S : Set G) [DecidablePred (· ∈ S)] : DecidableRel (SimpleGraph.rightCayley S).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (y * x⁻¹ ∈ S ∨ x * y⁻¹ ∈ S))
    SimpleGraph.rightCayley_adj_iff_mul_inv.symm

/-- When `S` is inverse-closed, adjacency in `SimpleGraph.rightCayley S` simplifies to
`x ≠ y ∧ x * y⁻¹ ∈ S`. -/
theorem rightCayley_adj_iff_of_invClosed {G : Type*} [Group G] {S : Set G}
    (hS : ∀ x ∈ S, x⁻¹ ∈ S) (x y : G) :
    (SimpleGraph.rightCayley S).Adj x y ↔ x ≠ y ∧ x * y⁻¹ ∈ S := by
  rw [SimpleGraph.rightCayley_adj_iff_mul_inv]
  refine and_congr_right fun _ ↦ ⟨?_, Or.inr⟩
  rintro (h | h)
  · simpa [mul_inv_rev] using hS _ h
  · exact h

/-- When `1 ∉ S` and `S` is inverse-closed, adjacency in `SimpleGraph.rightCayley S` is
`x * y⁻¹ ∈ S`. -/
theorem rightCayley_adj_iff_mem {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) (x y : G) :
    (SimpleGraph.rightCayley S).Adj x y ↔ x * y⁻¹ ∈ S := by
  rw [rightCayley_adj_iff_of_invClosed hS]
  exact ⟨And.right, fun h ↦ ⟨fun hxy ↦ h1 (by subst hxy; simpa using h), h⟩⟩

/-- When `1 ∉ S` and `S` is inverse-closed, `SimpleGraph.rightCayley S` on a finite group `G` is
regular of degree `Nat.card S`. -/
theorem isRegularOfDegree_rightCayley {G : Type*} [Group G] [Fintype G]
    (S : Set G) [DecidableRel (SimpleGraph.rightCayley S).Adj]
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) :
    (SimpleGraph.rightCayley S).IsRegularOfDegree (Nat.card S) := by
  classical
  intro x
  rw [← card_neighborFinset_eq_degree, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter (· ∈ S)) (fun z ↦ by simp)]
  refine Finset.card_bij (fun y _ ↦ x * y⁻¹) (fun y hy ↦ ?_)
    (fun y₁ _ y₂ _ heq ↦ inv_injective (mul_left_cancel heq)) (fun s hs ↦ ?_)
  · rw [mem_neighborFinset, rightCayley_adj_iff_mem h1 hS] at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  · refine ⟨s⁻¹ * x, ?_, by group⟩
    rw [mem_neighborFinset, rightCayley_adj_iff_mem h1 hS]
    simpa [mul_inv_rev, mul_assoc] using (Finset.mem_filter.mp hs).2

/-- Finset-degree specialization of `isRegularOfDegree_rightCayley`. -/
theorem isRegularOfDegree_rightCayley_finset {G : Type*} [Group G] [Fintype G]
    (S : Finset G) [DecidableRel (SimpleGraph.rightCayley (S : Set G)).Adj]
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S) :
    (SimpleGraph.rightCayley (S : Set G)).IsRegularOfDegree S.card := by
  have h := isRegularOfDegree_rightCayley (S : Set G) h1 hS
  have heq : Nat.card (S : Set G) = S.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
    exact Fintype.card_congr (Equiv.refl _)
  rwa [heq] at h

/-- A Cayley graph `SimpleGraph.rightCayley S` is connected if and only if `S` generates `G`. -/
theorem rightCayley_connected_iff {G : Type*} [Group G] (S : Set G) :
    (SimpleGraph.rightCayley S).Connected ↔ Subgroup.closure S = ⊤ := by
  refine ⟨fun hconn ↦ ?_, SimpleGraph.connected_rightCayley_of_closure_eq_top⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨w⟩ := hconn 1 g
  have hwalk : ∀ {x y : G},
      (SimpleGraph.rightCayley S).Walk x y → x * y⁻¹ ∈ Subgroup.closure S := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x z y hadj _ ih =>
      have hxz : x * z⁻¹ ∈ Subgroup.closure S := by
        rcases SimpleGraph.rightCayley_adj_iff_mul_inv.mp hadj with ⟨_, h | h⟩
        · simpa [mul_inv_rev] using (Subgroup.closure S).inv_mem (Subgroup.subset_closure h)
        · exact Subgroup.subset_closure h
      simpa [mul_assoc] using (Subgroup.closure S).mul_mem hxz ih
  have h1g : (1 : G) * g⁻¹ ∈ Subgroup.closure S := hwalk w
  rw [one_mul] at h1g
  simpa using (Subgroup.closure S).inv_mem h1g

/-- Right multiplication preserves regular cliques in `SimpleGraph.rightCayley S`. -/
theorem isRegularCliqueWith_image_mul_right {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (SimpleGraph.rightCayley S).Adj] {C : Finset G} {c a : ℕ} (g : G) :
    (SimpleGraph.rightCayley S).IsRegularCliqueWith (C.image (· * g)) c a ↔
      (SimpleGraph.rightCayley S).IsRegularCliqueWith C c a := by
  let φ := SimpleGraph.rightCayleyMulRightIso S g
  have heq : C.image (· * g) = C.map φ.toEquiv.toEmbedding := by
    ext y
    rw [Finset.mem_image, Finset.mem_map]
    rfl
  rw [heq]
  exact φ.isRegularCliqueWith_map_iff C c a

/-- Translating a regular clique `C` in `SimpleGraph.rightCayley S` by `g⁻¹` on the right preserves
`(c, a)`-regular-clique status. -/
theorem isRegularCliqueWith_image_mul_inv {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (SimpleGraph.rightCayley S).Adj] {C : Finset G} {c a : ℕ} (g : G) :
    (SimpleGraph.rightCayley S).IsRegularCliqueWith (C.image (· * g⁻¹)) c a ↔
      (SimpleGraph.rightCayley S).IsRegularCliqueWith C c a :=
  isRegularCliqueWith_image_mul_right g⁻¹

/-- Any `(c, a)`-regular clique in `SimpleGraph.rightCayley S` can be right-translated to one
containing `1 : G`. -/
theorem exists_regularClique_one_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (SimpleGraph.rightCayley S).Adj] {C : Finset G} {c a : ℕ}
    (hC : (SimpleGraph.rightCayley S).IsRegularCliqueWith C c a) :
    ∃ C' : Finset G, (SimpleGraph.rightCayley S).IsRegularCliqueWith C' c a ∧ (1 : G) ∈ C' := by
  obtain ⟨g, hg⟩ := hC.nonempty
  refine ⟨C.image (· * g⁻¹), (isRegularCliqueWith_image_mul_inv g).mpr hC, ?_⟩
  exact Finset.mem_image.mpr ⟨g, hg, mul_inv_cancel g⟩

/-- Every Neumaier Cayley graph admits a `(c, a)`-regular clique containing `1 : G`. -/
theorem IsNeumaierWith.exists_regularClique_one_mem {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {S : Set G} [DecidableRel (SimpleGraph.rightCayley S).Adj] {n k l a c : ℕ}
    (h : IsNeumaierWith (SimpleGraph.rightCayley S) n k l a c) :
    ∃ C : Finset G, (SimpleGraph.rightCayley S).IsRegularCliqueWith C c a ∧ (1 : G) ∈ C :=
  let ⟨_, hC⟩ := h.exists_regularClique; Papers.arxiv_2308_11572.exists_regularClique_one_mem hC

end RightCayley

/-! ### 8. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The $4$-cycle `cycleGraph 4` is a Neumaier graph with parameters `(4, 2, 0; 1, 2)`. -/
theorem isNeumaierWith_cycleGraph_four : IsNeumaierWith (cycleGraph 4) 4 2 0 1 2 := by
  have htop : cycleGraph 4 ≠ ⊤ := fun h ↦ by
    have h02 : (cycleGraph 4).Adj 0 2 := h ▸ (top_adj 0 2).mpr (by decide)
    revert h02; decide
  exact ⟨htop, isEdgeRegularWith_cycleGraph_four, {0, 1}, isRegularCliqueWith_cycleGraph_four⟩

private abbrev zmodFourCayleyGen : Set (Multiplicative (ZMod 4)) :=
  {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}

private def rightCayleyZModFourIsoCycleGraphFour :
    SimpleGraph.rightCayley zmodFourCayleyGen ≃g cycleGraph 4 where
  toEquiv :=
    { toFun := fun g ↦ (Multiplicative.toAdd g : Fin 4)
      invFun := fun i ↦ Multiplicative.ofAdd (i : ZMod 4)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    change (cycleGraph 4).Adj (Multiplicative.toAdd x : Fin 4)
        (Multiplicative.toAdd y : Fin 4) ↔
      (SimpleGraph.rightCayley zmodFourCayleyGen).Adj
        (Multiplicative.ofAdd ((Multiplicative.toAdd x : Fin 4) : ZMod 4))
        (Multiplicative.ofAdd ((Multiplicative.toAdd y : Fin 4) : ZMod 4))
    generalize (Multiplicative.toAdd x : Fin 4) = a
    generalize (Multiplicative.toAdd y : Fin 4) = b
    rw [SimpleGraph.rightCayley_adj_iff_mul_inv]
    dsimp [zmodFourCayleyGen]
    fin_cases a <;> fin_cases b <;> decide

/-- The Cayley graph of `Multiplicative (ZMod 4)` with connection set `{1, 3}` (written
multiplicatively) is a Neumaier Cayley graph with parameters `(4, 2, 0; 1, 2)`. -/
theorem isNeumaierWith_rightCayley_zmod_four :
    IsNeumaierWith
      (SimpleGraph.rightCayley
        ({Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)} :
          Set (Multiplicative (ZMod 4))))
      4 2 0 1 2 :=
  (iso_isNeumaierWith_iff rightCayleyZModFourIsoCycleGraphFour).mpr
    isNeumaierWith_cycleGraph_four

end NonVacuityWitnesses

end Papers.arxiv_2308_11572
