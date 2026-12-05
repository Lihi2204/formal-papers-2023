module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2303_07290.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets

/-!
# Section 5 Decision Problems and Encodings for NP-Hardness of `Min-k-DMC`

Canonical binary encodings (`enc_structure`) and decision-problem definitions for the NP-hardness
chain in Section 5 of Mark de Berg, Andrés López Martínez, and Frits Spieksma,
*"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`):

- **Constrained Minimum Vertex Cover on Bipartite Graphs** (`MinCVCB`) and its restriction to
  matched bipartite graphs (`MatchedMinCVCB`, Corollary 5.1);
- **Balanced Minimum Vertex Cover on Matched Bipartite Graphs** (`BalancedMinVCMB`, Lemma 5.2);
- **2-Fixed 3-DMC** (`TwoFixed3DMC`) and its restriction to bipartite `s`–`t` graphs
  (`BipartiteTwoFixed3DMC`, Lemma 5.3);
- **Min-3-DMC** (`Min3DMC`, Theorem 5.4) and **Min-k-DMC** (`MinKDMC`, Theorem 1.3 & Theorem 5.4),
  wired directly to `IsMinSTCut` and `dMinHat` from `Papers.arxiv_2303_07290.Defs`.

## Main definitions

* `BipartiteGraph`, `encBipartiteGraph`, `BipartiteGraph.HasPerfectMatching`,
  `BipartiteGraph.IsMinVertexCover`.
* `MinCVCBInstance`, `encMinCVCBInstance`, `MinCVCB`, `MatchedMinCVCB`, `BalancedMinVCMB`.
* `STDigraph`, `encSTDigraph`, `STDigraph.toDigraph`, `STDigraph.IsBipartiteST`.
* `TwoFixed3DMCInstance`, `encTwoFixed3DMCInstance`, `TwoFixed3DMC`, `BipartiteTwoFixed3DMC`.
* `Min3DMCInstance`, `encMin3DMCInstance`, `Min3DMC`.
* `MinKDMCInstance`, `encMinKDMCInstance`, `MinKDMC`.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Bipartite graphs, perfect matchings, and vertex covers -/

/-- A bipartite graph given by lists of declared left vertices `A`, declared right vertices `B`,
and edges `(a, b)` joining `a ∈ A` to `b ∈ B`. -/
@[ext]
structure BipartiteGraph where
  /-- Declared vertices of the left side `A`. -/
  leftVerts : List ℕ
  /-- Declared vertices of the right side `B`. -/
  rightVerts : List ℕ
  /-- Declared edges `(a, b)` between `A` and `B`. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `BipartiteGraph`. -/
enc_structure encBipartiteGraph : BipartiteGraph where
  leftVerts : (encList encNat),
  rightVerts : (encList encNat),
  edges : (encList (encPair encNat encNat))

attribute [scoped fun_prop] encBipartiteGraph_leftVerts_polyTime
  encBipartiteGraph_rightVerts_polyTime encBipartiteGraph_edges_polyTime
  encBipartiteGraph_mk_polyTime

namespace BipartiteGraph

/-- A bipartite graph has a perfect matching when there is a bijection between its declared left
and right vertex sets whose pairs are all edges of the graph. -/
@[expose]
def HasPerfectMatching (G : BipartiteGraph) : Prop :=
  ∃ f : {a // a ∈ G.leftVerts} ≃ {b // b ∈ G.rightVerts},
    ∀ a, (a.1, (f a).1) ∈ G.edges

/-- A pair `(CA, CB)` of subsets of declared left and right vertices is a vertex cover of `G` when
every declared edge `(a, b)` between declared vertices has `a ∈ CA` or `b ∈ CB`. -/
@[expose]
def IsVertexCover (G : BipartiteGraph) (CA CB : Finset ℕ) : Prop :=
  CA ⊆ G.leftVerts.toFinset ∧ CB ⊆ G.rightVerts.toFinset ∧
  ∀ a ∈ G.leftVerts, ∀ b ∈ G.rightVerts, (a, b) ∈ G.edges → a ∈ CA ∨ b ∈ CB

/-- `(CA, CB)` is a minimum vertex cover of `G`. -/
@[expose]
def IsMinVertexCover (G : BipartiteGraph) (CA CB : Finset ℕ) : Prop :=
  G.IsVertexCover CA CB ∧
  ∀ CA' CB', G.IsVertexCover CA' CB' → CA.card + CB.card ≤ CA'.card + CB'.card

/-- In a matched bipartite graph, both sides have equal cardinality. -/
theorem card_left_eq_card_right_of_matching {G : BipartiteGraph} (hm : G.HasPerfectMatching) :
    G.leftVerts.toFinset.card = G.rightVerts.toFinset.card := by
  classical
  obtain ⟨f, _⟩ := hm
  have eL : {a // a ∈ G.leftVerts} ≃ {a // a ∈ G.leftVerts.toFinset} :=
    Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
  have eR : {b // b ∈ G.rightVerts} ≃ {b // b ∈ G.rightVerts.toFinset} :=
    Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
  have := Fintype.card_congr (eL.symm.trans (f.trans eR))
  simpa only [Fintype.card_coe] using this

/-- Every vertex cover of a matched bipartite graph has size at least `|A|`. -/
theorem card_left_le_card_cover_of_matching {G : BipartiteGraph} (hm : G.HasPerfectMatching)
    {CA CB : Finset ℕ} (hcov : G.IsVertexCover CA CB) :
    G.leftVerts.toFinset.card ≤ CA.card + CB.card := by
  classical
  obtain ⟨f, hf⟩ := hm
  let g : {a // a ∈ G.leftVerts} → ℕ := fun a => (f a).1
  have hg_inj : Function.Injective g := fun x y h => f.injective (Subtype.ext h)
  have hdisj : G.leftVerts.toFinset ⊆
      CA ∪ (G.leftVerts.toFinset.filter fun a => ∃ ha : a ∈ G.leftVerts, (f ⟨a, ha⟩).1 ∈ CB) := by
    intro a ha
    have haL : a ∈ G.leftVerts := List.mem_toFinset.mp ha
    rcases hcov.2.2 a haL (f ⟨a, haL⟩).1 (f ⟨a, haL⟩).2 (hf ⟨a, haL⟩) with hA | hB
    · exact Finset.mem_union_left _ hA
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, haL, hB⟩)
  have hcardB :
      (G.leftVerts.toFinset.filter fun a => ∃ ha : a ∈ G.leftVerts, (f ⟨a, ha⟩).1 ∈ CB).card ≤
        CB.card := by
    refine Finset.card_le_card_of_injOn
      (fun a => if ha : a ∈ G.leftVerts then (f ⟨a, ha⟩).1 else 0) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha
      obtain ⟨haL, hB⟩ := ha.2
      simp only [haL, ↓reduceDIte, Finset.mem_coe]
      exact hB
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      obtain ⟨ha₁L, _⟩ := ha₁.2
      obtain ⟨ha₂L, _⟩ := ha₂.2
      simp only [ha₁L, ha₂L, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hg_inj heq)
  exact (Finset.card_le_card hdisj).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Every minimum vertex cover of a matched bipartite graph has cardinality exactly `|A|`,
and covers each matching edge with exactly one endpoint. -/
theorem isMinVertexCover_iff_of_matching {G : BipartiteGraph} (hm : G.HasPerfectMatching)
    {CA CB : Finset ℕ} :
    G.IsMinVertexCover CA CB ↔ G.IsVertexCover CA CB ∧ CA.card + CB.card = G.leftVerts.toFinset.card
    := by
  constructor
  · intro ⟨hcov, hmin⟩
    have hA_cov : G.IsVertexCover G.leftVerts.toFinset ∅ :=
      ⟨Finset.Subset.refl _, Finset.empty_subset _,
        fun _ ha _ _ _ => Or.inl (List.mem_toFinset.mpr ha)⟩
    have hle := hmin G.leftVerts.toFinset ∅ hA_cov
    simp only [Finset.card_empty, add_zero] at hle
    exact ⟨hcov, le_antisymm hle (card_left_le_card_cover_of_matching hm hcov)⟩
  · intro ⟨hcov, hcard⟩
    exact ⟨hcov, fun CA' CB' hcov' =>
      hcard.le.trans (card_left_le_card_cover_of_matching hm hcov')⟩

/-- In a matched bipartite graph, a minimum vertex cover picks strictly one endpoint of every
matching edge `(a, f a)`. -/
theorem cover_xor_of_min_matching {G : BipartiteGraph}
    {f : {a // a ∈ G.leftVerts} ≃ {b // b ∈ G.rightVerts}}
    (hf : ∀ a, (a.1, (f a).1) ∈ G.edges) {CA CB : Finset ℕ}
    (hmin : G.IsMinVertexCover CA CB) (a : {a // a ∈ G.leftVerts}) :
    (a.1 ∈ CA ∧ (f a).1 ∉ CB) ∨ (a.1 ∉ CA ∧ (f a).1 ∈ CB) := by
  classical
  have hm : G.HasPerfectMatching := ⟨f, hf⟩
  obtain ⟨hcov, hcard⟩ := (isMinVertexCover_iff_of_matching hm).mp hmin
  have hA_or_B : ∀ x : {a // a ∈ G.leftVerts}, x.1 ∈ CA ∨ (f x).1 ∈ CB := fun x =>
    hcov.2.2 x.1 x.2 (f x).1 (f x).2 (hf x)
  have hsum : ∑ x : {a // a ∈ G.leftVerts},
      ((if x.1 ∈ CA then 1 else 0) + (if (f x).1 ∈ CB then 1 else 0)) =
      G.leftVerts.toFinset.card := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ x : {a // a ∈ G.leftVerts}, if x.1 ∈ CA then 1 else 0) = CA.card := by
      let e : {a // a ∈ G.leftVerts} ≃ {a // a ∈ G.leftVerts.toFinset} :=
        Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
      rw [← Equiv.sum_comp e.symm]
      have hsimp : ∀ x : {a // a ∈ G.leftVerts.toFinset}, (e.symm x).1 = x.1 := fun _ => rfl
      simp_rw [hsimp, ← Finset.card_filter]
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) fun y hy =>
          ⟨⟨y, hcov.1 hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    have h2 : (∑ x : {a // a ∈ G.leftVerts}, if (f x).1 ∈ CB then 1 else 0) = CB.card := by
      let e : {b // b ∈ G.rightVerts} ≃ {b // b ∈ G.rightVerts.toFinset} :=
        Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
      rw [← Equiv.sum_comp (f.trans e).symm]
      have hsimp : ∀ y : {b // b ∈ G.rightVerts.toFinset},
          (f ((f.trans e).symm y)).1 = y.1 := fun y => by simp [e]
      simp_rw [hsimp, ← Finset.card_filter]
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) fun y hy =>
          ⟨⟨y, hcov.2.1 hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [h1, h2, hcard]
  have hge1 : ∀ x : {a // a ∈ G.leftVerts},
      1 ≤ (if x.1 ∈ CA then 1 else 0) + (if (f x).1 ∈ CB then 1 else 0) := fun x => by
    rcases hA_or_B x with h | h <;> simp [h]
  have hcard_univ : (Finset.univ : Finset {a // a ∈ G.leftVerts}).card =
      G.leftVerts.toFinset.card := by
    have e : {a // a ∈ G.leftVerts} ≃ {a // a ∈ G.leftVerts.toFinset} :=
      Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_coe]
  have heq1 : (if a.1 ∈ CA then 1 else 0) + (if (f a).1 ∈ CB then 1 else 0) = 1 := by
    by_contra hne
    have hge2 : 2 ≤ (if a.1 ∈ CA then 1 else 0) + (if (f a).1 ∈ CB then 1 else 0) := by
      have := hge1 a; omega
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun x : {a // a ∈ G.leftVerts} =>
        (if x.1 ∈ CA then 1 else 0) + (if (f x).1 ∈ CB then 1 else 0))
      (Finset.mem_univ a)
    have hrest : (Finset.univ.erase a).card ≤
        ∑ x ∈ Finset.univ.erase a,
          ((if x.1 ∈ CA then 1 else 0) + (if (f x).1 ∈ CB then 1 else 0)) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x _ => hge1 x
    have hce : (Finset.univ.erase a).card + 1 = G.leftVerts.toFinset.card := by
      rw [Finset.card_erase_add_one (Finset.mem_univ a), hcard_univ]
    omega
  by_cases ha : a.1 ∈ CA <;> by_cases hb : (f a).1 ∈ CB <;> simp_all

end BipartiteGraph

/-! ### `Min-CVCB`, `MatchedMinCVCB`, and `BalancedMinVCMB` -/

/-- An instance `(graph, k, l)` of **Min-CVCB**. -/
@[ext]
structure MinCVCBInstance where
  /-- The input bipartite graph. -/
  graph : BipartiteGraph
  /-- Upper bound `k > 0` on vertices picked from the left side `A`. -/
  k : ℕ
  /-- Upper bound `l > 0` on vertices picked from the right side `B`. -/
  l : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `MinCVCBInstance`. -/
enc_structure encMinCVCBInstance : MinCVCBInstance where
  graph : encBipartiteGraph,
  k : encNat,
  l : encNat

attribute [scoped fun_prop] encMinCVCBInstance_graph_polyTime encMinCVCBInstance_k_polyTime
  encMinCVCBInstance_l_polyTime encMinCVCBInstance_mk_polyTime

/-- **Min-CVCB** (`main.tex:1053`): bipartite graphs with `k, l > 0` admitting a minimum vertex
cover `V'` with `|V' ∩ A| ≤ k` and `|V' ∩ B| ≤ l`. -/
@[expose]
def MinCVCB : Set MinCVCBInstance :=
  {x | 0 < x.k ∧ 0 < x.l ∧
    ∃ CA CB, x.graph.IsMinVertexCover CA CB ∧ CA.card ≤ x.k ∧ CB.card ≤ x.l}

/-- Membership characterization of `MinCVCB`. -/
theorem mem_MinCVCB {x : MinCVCBInstance} :
    x ∈ MinCVCB ↔
      0 < x.k ∧ 0 < x.l ∧
        ∃ CA CB, x.graph.IsMinVertexCover CA CB ∧ CA.card ≤ x.k ∧ CB.card ≤ x.l := Iff.rfl

/-- **Matched Min-CVCB** (Corollary 5.1, `main.tex:1059`): `Min-CVCB` restricted to matched
bipartite graphs. -/
@[expose]
def MatchedMinCVCB : Set MinCVCBInstance :=
  {x | x.graph.HasPerfectMatching ∧ x ∈ MinCVCB}

/-- Membership characterization of `MatchedMinCVCB`. -/
theorem mem_MatchedMinCVCB {x : MinCVCBInstance} :
    x ∈ MatchedMinCVCB ↔ x.graph.HasPerfectMatching ∧ x ∈ MinCVCB := Iff.rfl

/-- **Balanced Min-VCMB** (Lemma 5.2, `main.tex:1065`): matched bipartite graphs admitting a
minimum vertex cover `V'` with `|V' ∩ A| = |V' ∩ B|`. -/
@[expose]
def BalancedMinVCMB : Set BipartiteGraph :=
  {G | G.HasPerfectMatching ∧ ∃ CA CB, G.IsMinVertexCover CA CB ∧ CA.card = CB.card}

/-- Membership characterization of `BalancedMinVCMB`. -/
theorem mem_BalancedMinVCMB {G : BipartiteGraph} :
    G ∈ BalancedMinVCMB ↔
      G.HasPerfectMatching ∧ ∃ CA CB, G.IsMinVertexCover CA CB ∧ CA.card = CB.card := Iff.rfl

/-! ### Directed `s`–`t` graphs and `Min-k-DMC` / `2-Fixed 3-DMC` decision problems -/

/-- A directed graph on natural-number vertex labels with designated source `s` and sink `t`. -/
@[ext]
structure STDigraph where
  /-- Declared vertices of the digraph. -/
  verts : List ℕ
  /-- Declared directed arcs `(u, v)`. -/
  arcs : List (ℕ × ℕ)
  /-- Source vertex `s`. -/
  s : ℕ
  /-- Sink vertex `t`. -/
  t : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `STDigraph`. -/
enc_structure encSTDigraph : STDigraph where
  verts : (encList encNat),
  arcs : (encList (encPair encNat encNat)),
  s : encNat,
  t : encNat

attribute [scoped fun_prop] encSTDigraph_verts_polyTime encSTDigraph_arcs_polyTime
  encSTDigraph_s_polyTime encSTDigraph_t_polyTime encSTDigraph_mk_polyTime

namespace STDigraph

/-- Induced `Digraph` on the finite subtype `{v // v ∈ D.verts}` (compatible with `Defs.lean`). -/
def toDigraph (D : STDigraph) : Digraph {v // v ∈ D.verts} where
  Adj u v := (u.1, v.1) ∈ D.arcs

theorem toDigraph_adj (D : STDigraph) (u v : {v // v ∈ D.verts}) :
    D.toDigraph.Adj u v ↔ (u.1, v.1) ∈ D.arcs :=
  Iff.rfl

instance instDecidableRelToDigraph (D : STDigraph) : DecidableRel D.toDigraph.Adj :=
  fun u v => decidable_of_iff ((u.1, v.1) ∈ D.arcs) (toDigraph_adj D u v).symm

/-- **Bipartite `s`–`t` graph** (`main.tex:1099`): `s, t ∈ D.verts`, `s ≠ t`, every `s`–`t` dipath
has length 3 (`4` vertices), and every maximum cardinality family of internally vertex-disjoint
`s`–`t` dipaths covers all vertices of `D`. -/
@[expose]
def IsBipartiteST (D : STDigraph) : Prop :=
  ∃ (hs : D.s ∈ D.verts) (ht : D.t ∈ D.verts), D.s ≠ D.t ∧
    let s' : {v // v ∈ D.verts} := ⟨D.s, hs⟩
    let t' : {v // v ∈ D.verts} := ⟨D.t, ht⟩
    (∀ p : List {v // v ∈ D.verts}, D.toDigraph.IsDipath s' t' p → p.length = 4) ∧
    (∃ (m : ℕ) (P : Fin m → List {v // v ∈ D.verts}),
      (∀ i, D.toDigraph.IsDipath s' t' (P i)) ∧
      (∀ i j, i ≠ j → ∀ v, v ∈ P i → v ∈ P j → v = s' ∨ v = t') ∧
      (∀ v : {v // v ∈ D.verts}, ∃ i, v ∈ P i)) ∧
    (∀ (m : ℕ) (P : Fin m → List {v // v ∈ D.verts}),
      (∀ i, D.toDigraph.IsDipath s' t' (P i)) →
      (∀ i j, i ≠ j → ∀ v, v ∈ P i → v ∈ P j → v = s' ∨ v = t') →
      (∀ (m' : ℕ) (Q : Fin m' → List {v // v ∈ D.verts}),
        (∀ i, D.toDigraph.IsDipath s' t' (Q i)) →
        (∀ i j, i ≠ j → ∀ v, v ∈ Q i → v ∈ Q j → v = s' ∨ v = t') → m' ≤ m) →
      ∀ v : {v // v ∈ D.verts}, ∃ i, v ∈ P i)

/-- Lift a raw list of arcs `E : List (ℕ × ℕ)` into the `Finset` of pairs of declared vertices
of `D`. -/
def liftArcList (D : STDigraph) (E : List (ℕ × ℕ)) :
    Finset ({v // v ∈ D.verts} × {v // v ∈ D.verts}) :=
  Finset.univ.filter fun e => (e.1.1, e.2.1) ∈ E

theorem mem_liftArcList (D : STDigraph) (E : List (ℕ × ℕ))
    (e : {v // v ∈ D.verts} × {v // v ∈ D.verts}) :
    e ∈ D.liftArcList E ↔ (e.1.1, e.2.1) ∈ E := by
  simp [liftArcList]

end STDigraph

/-- An instance `(digraph, X, Y, ell)` of **2-Fixed 3-DMC** (`main.tex:1093`). -/
@[ext]
structure TwoFixed3DMCInstance where
  /-- Directed `s`–`t` graph. -/
  digraph : STDigraph
  /-- First fixed minimum `s`–`t` cut `X`. -/
  X : List (ℕ × ℕ)
  /-- Second fixed minimum `s`–`t` cut `Y`. -/
  Y : List (ℕ × ℕ)
  /-- Intersection threshold `ℓ > 0`. -/
  ell : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `TwoFixed3DMCInstance`. -/
enc_structure encTwoFixed3DMCInstance : TwoFixed3DMCInstance where
  digraph : encSTDigraph,
  X : (encList (encPair encNat encNat)),
  Y : (encList (encPair encNat encNat)),
  ell : encNat

attribute [scoped fun_prop] encTwoFixed3DMCInstance_digraph_polyTime
  encTwoFixed3DMCInstance_X_polyTime encTwoFixed3DMCInstance_Y_polyTime
  encTwoFixed3DMCInstance_ell_polyTime encTwoFixed3DMCInstance_mk_polyTime

/-- **2-Fixed 3-DMC** (`main.tex:1093`): given `s`–`t` digraph `D`, two minimum `s`–`t` cuts
`X, Y`, and `ℓ > 0`, does there exist a third minimum `s`–`t` cut `S` with
`max(|X ∩ S|, |Y ∩ S|) ≤ ℓ`? -/
@[expose]
def TwoFixed3DMC : Set TwoFixed3DMCInstance :=
  {x | 0 < x.ell ∧ ∃ (hs : x.digraph.s ∈ x.digraph.verts) (ht : x.digraph.t ∈ x.digraph.verts),
    x.digraph.s ≠ x.digraph.t ∧
    let s' : {v // v ∈ x.digraph.verts} := ⟨x.digraph.s, hs⟩
    let t' : {v // v ∈ x.digraph.verts} := ⟨x.digraph.t, ht⟩
    let Xset := x.digraph.liftArcList x.X
    let Yset := x.digraph.liftArcList x.Y
    IsMinSTCut x.digraph.toDigraph s' t' Xset ∧
    IsMinSTCut x.digraph.toDigraph s' t' Yset ∧
    ∃ S, IsMinSTCut x.digraph.toDigraph s' t' S ∧
      max (Xset ∩ S).card (Yset ∩ S).card ≤ x.ell}

/-- Membership characterization of `TwoFixed3DMC`. -/
theorem mem_TwoFixed3DMC {x : TwoFixed3DMCInstance} :
    x ∈ TwoFixed3DMC ↔
      0 < x.ell ∧ ∃ (hs : x.digraph.s ∈ x.digraph.verts) (ht : x.digraph.t ∈ x.digraph.verts),
        x.digraph.s ≠ x.digraph.t ∧
        let s' : {v // v ∈ x.digraph.verts} := ⟨x.digraph.s, hs⟩
        let t' : {v // v ∈ x.digraph.verts} := ⟨x.digraph.t, ht⟩
        let Xset := x.digraph.liftArcList x.X
        let Yset := x.digraph.liftArcList x.Y
        IsMinSTCut x.digraph.toDigraph s' t' Xset ∧
        IsMinSTCut x.digraph.toDigraph s' t' Yset ∧
        ∃ S, IsMinSTCut x.digraph.toDigraph s' t' S ∧
          max (Xset ∩ S).card (Yset ∩ S).card ≤ x.ell := Iff.rfl

/-- **2-Fixed 3-DMC on bipartite `s`–`t` graphs** (Lemma 5.3, `main.tex:1101`). -/
@[expose]
def BipartiteTwoFixed3DMC : Set TwoFixed3DMCInstance :=
  {x | x.digraph.IsBipartiteST ∧ x ∈ TwoFixed3DMC}

/-- Membership characterization of `BipartiteTwoFixed3DMC`. -/
theorem mem_BipartiteTwoFixed3DMC {x : TwoFixed3DMCInstance} :
    x ∈ BipartiteTwoFixed3DMC ↔ x.digraph.IsBipartiteST ∧ x ∈ TwoFixed3DMC := Iff.rfl

/-- An instance `(digraph, ell)` of **Min-3-DMC** (`main.tex:1141`). -/
@[ext]
structure Min3DMCInstance where
  /-- Directed `s`–`t` graph. -/
  digraph : STDigraph
  /-- Maximum pairwise intersection threshold `ℓ > 0`. -/
  ell : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `Min3DMCInstance`. -/
enc_structure encMin3DMCInstance : Min3DMCInstance where
  digraph : encSTDigraph,
  ell : encNat

attribute [scoped fun_prop] encMin3DMCInstance_digraph_polyTime encMin3DMCInstance_ell_polyTime
  encMin3DMCInstance_mk_polyTime

/-- **Min-3-DMC** (Theorem 5.4, `main.tex:1135-1143`): given a directed `s`–`t` graph and `ℓ > 0`,
does there exist a triple `C : Fin 3 → MinCut` with `d̂_min(C) ≤ ℓ`? -/
@[expose]
def Min3DMC : Set Min3DMCInstance :=
  {x | 0 < x.ell ∧ ∃ (hs : x.digraph.s ∈ x.digraph.verts) (ht : x.digraph.t ∈ x.digraph.verts),
    x.digraph.s ≠ x.digraph.t ∧
    ∃ C : Fin 3 → MinCut x.digraph.toDigraph ⟨x.digraph.s, hs⟩ ⟨x.digraph.t, ht⟩,
      dMinHat (fun i => (C i).edges) ≤ x.ell}

/-- Membership characterization of `Min3DMC`. -/
theorem mem_Min3DMC {x : Min3DMCInstance} :
    x ∈ Min3DMC ↔
      0 < x.ell ∧ ∃ (hs : x.digraph.s ∈ x.digraph.verts) (ht : x.digraph.t ∈ x.digraph.verts),
        x.digraph.s ≠ x.digraph.t ∧
        ∃ C : Fin 3 → MinCut x.digraph.toDigraph ⟨x.digraph.s, hs⟩ ⟨x.digraph.t, ht⟩,
          dMinHat (fun i => (C i).edges) ≤ x.ell := Iff.rfl

/-- An instance `(digraph, k, ell)` of **Min-k-DMC** (`main.tex:1135`). -/
@[ext]
structure MinKDMCInstance where
  /-- Directed `s`–`t` graph. -/
  digraph : STDigraph
  /-- Number of cuts `k > 0`. -/
  k : ℕ
  /-- Maximum pairwise intersection threshold `ℓ > 0`. -/
  ell : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `MinKDMCInstance`. -/
enc_structure encMinKDMCInstance : MinKDMCInstance where
  digraph : encSTDigraph,
  k : encNat,
  ell : encNat

attribute [scoped fun_prop] encMinKDMCInstance_digraph_polyTime encMinKDMCInstance_k_polyTime
  encMinKDMCInstance_ell_polyTime encMinKDMCInstance_mk_polyTime

/-- **Min-k-DMC (decision version)** (Theorem 1.3 & Theorem 5.4, `main.tex:1135-1143`): given a
directed `s`–`t` graph and integers `k, ℓ > 0`, does there exist a `k`-tuple `C : Fin k → MinCut`
with `d̂_min(C) ≤ ℓ`? -/
@[expose]
def MinKDMC : Set MinKDMCInstance :=
  {x | 0 < x.k ∧ 0 < x.ell ∧
    ∃ (hs : x.digraph.s ∈ x.digraph.verts) (ht : x.digraph.t ∈ x.digraph.verts),
    x.digraph.s ≠ x.digraph.t ∧
    ∃ C : Fin x.k → MinCut x.digraph.toDigraph ⟨x.digraph.s, hs⟩ ⟨x.digraph.t, ht⟩,
      dMinHat (fun i => (C i).edges) ≤ x.ell}

/-- Membership characterization of `MinKDMC`. -/
theorem mem_MinKDMC {x : MinKDMCInstance} :
    x ∈ MinKDMC ↔
      0 < x.k ∧ 0 < x.ell ∧
        ∃ (hs : x.digraph.s ∈ x.digraph.verts) (ht : x.digraph.t ∈ x.digraph.verts),
          x.digraph.s ≠ x.digraph.t ∧
          ∃ C : Fin x.k → MinCut x.digraph.toDigraph ⟨x.digraph.s, hs⟩ ⟨x.digraph.t, ht⟩,
            dMinHat (fun i => (C i).edges) ≤ x.ell := Iff.rfl

/-- Duality reformulation of `MinKDMC` in terms of the maximization bottleneck measure `d_min`
for `k ≥ 2` (`main.tex:1129`, via `dMin_add_two_mul_dMinHat`). -/
theorem mem_MinKDMC_iff_dMin {x : MinKDMCInstance} (hk : 2 ≤ x.k) :
    x ∈ MinKDMC ↔
      0 < x.ell ∧
      ∃ (hs : x.digraph.s ∈ x.digraph.verts) (ht : x.digraph.t ∈ x.digraph.verts),
        x.digraph.s ≠ x.digraph.t ∧
        let lam := minCutSize x.digraph.toDigraph ⟨x.digraph.s, hs⟩ ⟨x.digraph.t, ht⟩
        ∃ C : Fin x.k → MinCut x.digraph.toDigraph ⟨x.digraph.s, hs⟩ ⟨x.digraph.t, ht⟩,
          2 * lam ≤ dMin (fun i => (C i).edges) + 2 * x.ell := by
  simp only [MinKDMC, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hell, hs, ht, hst, C, hhat⟩
    refine ⟨hell, hs, ht, hst, C, ?_⟩
    have hdual := dMin_add_two_mul_dMinHat (C := fun i => (C i).edges) hk
      fun i => (C i).isMin.card_eq_minCutSize
    omega
  · rintro ⟨hell, hs, ht, hst, C, hmin⟩
    refine ⟨by omega, hell, hs, ht, hst, C, ?_⟩
    have hdual := dMin_add_two_mul_dMinHat (C := fun i => (C i).edges) hk
      fun i => (C i).isMin.card_eq_minCutSize
    omega

end Papers.arxiv_2303_07290
