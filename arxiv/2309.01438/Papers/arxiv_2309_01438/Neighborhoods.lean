/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang-Eon Han, "Essential concepts of
   digital topology (digital k-connectivity and k-adjacencis for digital products)",
   arXiv:2309.01438 (v1), https://arxiv.org/abs/2309.01438. Dedicated to the public domain (2023)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Digital.Category

/-!
# Digital $k$-Connectivities, Simple Path Lengths, and Combinatorial Neighborhoods

This module formalizes the digital $k(t, n)$-connectivity, simple $k$-path length, digital
$k$-neighborhood, and $k$-connectedness foundations of Sections 1 and 2 of Sang-Eon Han,
*"Essential concepts of digital topology (digital $k$-connectivity and $k$-adjacencis for digital
products)"* (`arXiv:2309.01438v1`), on canonical `PaperLib.Topology.DigitalTopology` carriers.

Specifically, we establish:
1. The coordinate-difference characterization of adjacency on any `DigitalTopology.DigitalImage`
   and the combinatorial degree formula $k(t, n) = \sum_{i=1}^t 2^i \binom{n}{i}$, together with
   explicit evaluations across dimensions $1 \le n \le 6$ and the structural distinction between
   planar $8$-adjacency $k(2, 2) = 8$ and $4$-dimensional $8$-adjacency $k(1, 4) = 8$.
2. The $4$-point planar $8$-adjacency path-length example (`planarDiamondArcImage`) verifying
   $l_8(x_0, x_1) = 1$, $l_8(x_0, x_2) = 2$, and $l_8(x_0, x_3) = 1$.
3. The unit-radius specialization of `SimpleGraph.digitalNeighborhood` on a `DigitalImage`, the
   $5$-point planar $8$-adjacency neighborhood example (`planarTailedSquareImage`) at radii $1$
   and $2$, and $k$-connectedness of singleton digital images as well as both planar examples.

## Main declarations

* **Coordinate adjacency, connectivity numbers, and $k(2, 2) = 8 = k(1, 4)$ distinction**:
  `Papers.«arxiv-2309.01438».digitalImage_adj_iff_coord_diff`,
  `Papers.«arxiv-2309.01438».digitalGridGraph_degree_eq_sum`,
  `Papers.«arxiv-2309.01438».lowDim_digitalAdjacencyNum`,
  `Papers.«arxiv-2309.01438».midDim_digitalAdjacencyNum`,
  `Papers.«arxiv-2309.01438».eightAdjacency_planar_vs_fourDim`.
* **Planar $8$-adjacency simple path-length example**:
  `Papers.«arxiv-2309.01438».planarDiamondArcImage`,
  `Papers.«arxiv-2309.01438».planarDiamondArcPt0`,
  `Papers.«arxiv-2309.01438».planarDiamondArcPt1`,
  `Papers.«arxiv-2309.01438».planarDiamondArcPt2`,
  `Papers.«arxiv-2309.01438».planarDiamondArcPt3`,
  `Papers.«arxiv-2309.01438».planarDiamondArc_simplePathEdist`,
  `Papers.«arxiv-2309.01438».isDigitalConnected_planarDiamondArcImage`.
* **Digital neighborhoods and $k$-connectedness**:
  `Papers.«arxiv-2309.01438».digitalNeighborhood_one_digitalImage_eq`,
  `Papers.«arxiv-2309.01438».planarTailedSquareImage`,
  `Papers.«arxiv-2309.01438».planarTailedSquarePt0`,
  `Papers.«arxiv-2309.01438».planarTailedSquarePt1`,
  `Papers.«arxiv-2309.01438».planarTailedSquarePt2`,
  `Papers.«arxiv-2309.01438».planarTailedSquarePt3`,
  `Papers.«arxiv-2309.01438».planarTailedSquarePt4`,
  `Papers.«arxiv-2309.01438».planarTailedSquare_digitalNeighborhood_one_and_two`,
  `Papers.«arxiv-2309.01438».isDigitalConnected_planarTailedSquareImage`,
  `Papers.«arxiv-2309.01438».singletonDigitalImage`,
  `Papers.«arxiv-2309.01438».isDigitalConnected_singletonDigitalImage`.

## Source correspondence

Corresponds to `arXiv:2309.01438v1` (`main.tex`, Sections 1–2):
* `\label{s1}` and `\label{s2}`, Criterion (2.1) and Equation (2.2) (lines 48–77):
  `digitalImage_adj_iff_coord_diff`, `digitalGridGraph_degree_eq_sum`,
  `lowDim_digitalAdjacencyNum`, `midDim_digitalAdjacencyNum`,
  `eightAdjacency_planar_vs_fourDim`.
* `\label{s2}`, simple $k$-path length $l_k(x, y)$ and inline $4$-point example (lines 94–98):
  `planarDiamondArcImage`, `planarDiamondArc_simplePathEdist`.
* `\label{s2}`, Definition 1, Equations (2.3)–(2.4), and inline $5$-point neighborhood example
  (lines 80–111): `digitalNeighborhood_one_digitalImage_eq`, `planarTailedSquareImage`,
  `planarTailedSquare_digitalNeighborhood_one_and_two`.
* `\label{s2}`, $k$-connectedness and singleton digital images (lines 116–119):
  `singletonDigitalImage`, `isDigitalConnected_singletonDigitalImage`,
  `isDigitalConnected_planarDiamondArcImage`, `isDigitalConnected_planarTailedSquareImage`.
-/

@[expose] public section

namespace Papers.arxiv_2309_01438

open DigitalTopology

/-! ### 1. Coordinate Adjacency Criterion, Connectivity Formula, and Dimension Tables -/

section ConnectivityNumbers

/-- Coordinate-difference characterization of adjacency in any digital image `(X, k(t, n))`:
two points `u, v : X.carrier` are adjacent in `X.graph` if and only if they are distinct, at most
`X.adjParam` coordinates differ, and every coordinate either coincides or differs by `±1`. -/
theorem digitalImage_adj_iff_coord_diff (X : DigitalImage) (u v : X.carrier) :
    X.graph.Adj u v ↔
      u ≠ v ∧
        (Finset.univ.filter fun i : Fin X.dim ↦ u.val i ≠ v.val i).card ≤ X.adjParam ∧
        ∀ i : Fin X.dim, u.val i = v.val i ∨ |u.val i - v.val i| = 1 := by
  rw [DigitalImage.graph_adj_iff, SimpleGraph.digitalGridGraph_adj_iff_coords, Subtype.coe_ne_coe]

/-- In $(\mathbb{Z}^n, k(t, n))$, the vertex degree of every lattice point `x : Fin n → ℤ` equals
the binomial sum $\sum_{i = 1}^t 2^i \binom{n}{i}$. -/
theorem digitalGridGraph_degree_eq_sum (t n : ℕ) (x : Fin n → ℤ) :
    (SimpleGraph.digitalGridGraph n t).degree x =
      ∑ i ∈ Finset.Icc 1 t, 2 ^ i * Nat.choose n i := by
  rw [SimpleGraph.digitalGridGraph_degree, SimpleGraph.digitalAdjacencyNum_def]

/-- Low-dimensional values of the digital $k(t, n)$-connectivity number: $k(1, 1) = 2$ in
$\mathbb{Z}^1$, $k(1, 2) = 4$ and $k(2, 2) = 8$ in $\mathbb{Z}^2$, and $k(1, 3) = 6$,
$k(2, 3) = 18$, and $k(3, 3) = 26$ in $\mathbb{Z}^3$. -/
theorem lowDim_digitalAdjacencyNum :
    SimpleGraph.digitalAdjacencyNum 1 1 = 2 ∧
      SimpleGraph.digitalAdjacencyNum 1 2 = 4 ∧
      SimpleGraph.digitalAdjacencyNum 2 2 = 8 ∧
      SimpleGraph.digitalAdjacencyNum 1 3 = 6 ∧
      SimpleGraph.digitalAdjacencyNum 2 3 = 18 ∧
      SimpleGraph.digitalAdjacencyNum 3 3 = 26 := by
  decide

/-- Values of the digital $k(t, n)$-connectivity number in dimensions $n \in \{4, 5, 6\}$:
$8, 32, 64, 80$ in $\mathbb{Z}^4$; $10, 50, 130, 210, 242$ in $\mathbb{Z}^5$; and
$12, 72, 232, 472, 664, 728$ in $\mathbb{Z}^6$. -/
theorem midDim_digitalAdjacencyNum :
    (SimpleGraph.digitalAdjacencyNum 1 4 = 8 ∧
      SimpleGraph.digitalAdjacencyNum 2 4 = 32 ∧
      SimpleGraph.digitalAdjacencyNum 3 4 = 64 ∧
      SimpleGraph.digitalAdjacencyNum 4 4 = 80) ∧
    (SimpleGraph.digitalAdjacencyNum 1 5 = 10 ∧
      SimpleGraph.digitalAdjacencyNum 2 5 = 50 ∧
      SimpleGraph.digitalAdjacencyNum 3 5 = 130 ∧
      SimpleGraph.digitalAdjacencyNum 4 5 = 210 ∧
      SimpleGraph.digitalAdjacencyNum 5 5 = 242) ∧
    (SimpleGraph.digitalAdjacencyNum 1 6 = 12 ∧
      SimpleGraph.digitalAdjacencyNum 2 6 = 72 ∧
      SimpleGraph.digitalAdjacencyNum 3 6 = 232 ∧
      SimpleGraph.digitalAdjacencyNum 4 6 = 472 ∧
      SimpleGraph.digitalAdjacencyNum 5 6 = 664 ∧
      SimpleGraph.digitalAdjacencyNum 6 6 = 728) :=
  ⟨⟨SimpleGraph.digitalAdjacencyNum_one_four, SimpleGraph.digitalAdjacencyNum_two_four,
    SimpleGraph.digitalAdjacencyNum_three_four, SimpleGraph.digitalAdjacencyNum_four_four⟩,
   ⟨SimpleGraph.digitalAdjacencyNum_one_five, SimpleGraph.digitalAdjacencyNum_two_five,
    SimpleGraph.digitalAdjacencyNum_three_five, SimpleGraph.digitalAdjacencyNum_four_five,
    SimpleGraph.digitalAdjacencyNum_five_five⟩,
   ⟨SimpleGraph.digitalAdjacencyNum_one_six, SimpleGraph.digitalAdjacencyNum_two_six,
    SimpleGraph.digitalAdjacencyNum_three_six, SimpleGraph.digitalAdjacencyNum_four_six,
    SimpleGraph.digitalAdjacencyNum_five_six, SimpleGraph.digitalAdjacencyNum_six_six⟩⟩

/-- Structural distinction behind $k(2, 2) = 8 = k(1, 4)$: both parameters share the scalar
connectivity number $8$, yet $(\mathbb{Z}^2, k(2, 2))$ admits odd-length closed walks while every
closed walk in $(\mathbb{Z}^4, k(1, 4))$ has even length. -/
theorem eightAdjacency_planar_vs_fourDim :
    SimpleGraph.digitalAdjacencyNum 2 2 = 8 ∧
      SimpleGraph.digitalAdjacencyNum 1 4 = 8 ∧
      (∃ (v : Fin 2 → ℤ) (w : (SimpleGraph.digitalGridGraph 2 2).Walk v v), Odd w.length) ∧
      (∀ (v : Fin 4 → ℤ) (w : (SimpleGraph.digitalGridGraph 4 1).Walk v v), Even w.length) :=
  ⟨SimpleGraph.digitalAdjacencyNum_two_two_eq_one_four.1,
    SimpleGraph.digitalAdjacencyNum_two_two_eq_one_four.2.1,
    SimpleGraph.exists_odd_closed_walk_digitalGridGraph_two_two,
    fun _ w ↦ SimpleGraph.even_length_of_closed_walk_digitalGridGraph_one w⟩

end ConnectivityNumbers

/-! ### 2. Planar $8$-Adjacency Simple Path-Length Example -/

section PathLengthExample

/-- The $4$-point planar $8$-adjacency digital image
$X = \{(0, 0), (1, -1), (2, 0), (1, 1)\} \subseteq \mathbb{Z}^2$ (`dim = 2`, `adjParam = 2`). -/
def planarDiamondArcImage : DigitalImage where
  dim := 2
  dim_pos := by decide
  adjParam := 2
  adjParam_pos := by decide
  adjParam_le := le_rfl
  carrier := {![0, 0], ![1, -1], ![2, 0], ![1, 1]}

lemma planarDiamondArcImage_def :
    planarDiamondArcImage =
      ⟨2, by decide, 2, by decide, le_rfl, {![0, 0], ![1, -1], ![2, 0], ![1, 1]}⟩ :=
  rfl

@[simp, grind =]
lemma planarDiamondArcImage_dim : planarDiamondArcImage.dim = 2 :=
  rfl

@[simp, grind =]
lemma planarDiamondArcImage_adjParam : planarDiamondArcImage.adjParam = 2 :=
  rfl

@[simp, grind =]
lemma planarDiamondArcImage_carrier :
    planarDiamondArcImage.carrier = {![0, 0], ![1, -1], ![2, 0], ![1, 1]} :=
  rfl

@[simp, grind =]
lemma planarDiamondArcImage_adjNum : planarDiamondArcImage.adjNum = 8 := by
  rw [DigitalImage.adjNum_def, planarDiamondArcImage_adjParam, planarDiamondArcImage_dim]
  decide

/-- First vertex $x_0 = (0, 0)$ of `planarDiamondArcImage`. -/
def planarDiamondArcPt0 : planarDiamondArcImage.carrier :=
  ⟨![0, 0], Or.inl rfl⟩

/-- Second vertex $x_1 = (1, -1)$ of `planarDiamondArcImage`. -/
def planarDiamondArcPt1 : planarDiamondArcImage.carrier :=
  ⟨![1, -1], Or.inr (Or.inl rfl)⟩

/-- Third vertex $x_2 = (2, 0)$ of `planarDiamondArcImage`. -/
def planarDiamondArcPt2 : planarDiamondArcImage.carrier :=
  ⟨![2, 0], Or.inr (Or.inr (Or.inl rfl))⟩

/-- Fourth vertex $x_3 = (1, 1)$ of `planarDiamondArcImage`. -/
def planarDiamondArcPt3 : planarDiamondArcImage.carrier :=
  ⟨![1, 1], Or.inr (Or.inr (Or.inr rfl))⟩

lemma planarDiamondArcPt0_def : planarDiamondArcPt0 = ⟨![0, 0], Or.inl rfl⟩ := rfl
lemma planarDiamondArcPt1_def : planarDiamondArcPt1 = ⟨![1, -1], Or.inr (Or.inl rfl)⟩ := rfl
lemma planarDiamondArcPt2_def :
    planarDiamondArcPt2 = ⟨![2, 0], Or.inr (Or.inr (Or.inl rfl))⟩ := rfl
lemma planarDiamondArcPt3_def :
    planarDiamondArcPt3 = ⟨![1, 1], Or.inr (Or.inr (Or.inr rfl))⟩ := rfl

@[simp, grind =]
lemma val_planarDiamondArcPt0 : planarDiamondArcPt0.val = ![0, 0] := rfl

@[simp, grind =]
lemma val_planarDiamondArcPt1 : planarDiamondArcPt1.val = ![1, -1] := rfl

@[simp, grind =]
lemma val_planarDiamondArcPt2 : planarDiamondArcPt2.val = ![2, 0] := rfl

@[simp, grind =]
lemma val_planarDiamondArcPt3 : planarDiamondArcPt3.val = ![1, 1] := rfl

private lemma planarDiamondArc_cases (x : planarDiamondArcImage.carrier) :
    x = planarDiamondArcPt0 ∨ x = planarDiamondArcPt1 ∨
      x = planarDiamondArcPt2 ∨ x = planarDiamondArcPt3 := by
  rcases x with ⟨v, hv⟩
  rw [planarDiamondArcImage_carrier] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- On the $4$-point planar $8$-adjacency digital image `planarDiamondArcImage`, the connectivity
number is $8$ and the shortest simple $8$-path distances from $x_0 = (0, 0)$ to $x_1 = (1, -1)$,
$x_2 = (2, 0)$, and $x_3 = (1, 1)$ are $1$, $2$, and $1$, respectively. -/
theorem planarDiamondArc_simplePathEdist :
    planarDiamondArcImage.adjNum = 8 ∧
      planarDiamondArcImage.graph.simplePathEdist planarDiamondArcPt0 planarDiamondArcPt1 = 1 ∧
      planarDiamondArcImage.graph.simplePathEdist planarDiamondArcPt0 planarDiamondArcPt2 = 2 ∧
      planarDiamondArcImage.graph.simplePathEdist planarDiamondArcPt0 planarDiamondArcPt3 = 1 := by
  have hadj01 : planarDiamondArcImage.graph.Adj planarDiamondArcPt0 planarDiamondArcPt1 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hadj12 : planarDiamondArcImage.graph.Adj planarDiamondArcPt1 planarDiamondArcPt2 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hadj03 : planarDiamondArcImage.graph.Adj planarDiamondArcPt0 planarDiamondArcPt3 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hna02 : ¬ planarDiamondArcImage.graph.Adj planarDiamondArcPt0 planarDiamondArcPt2 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hne02 : planarDiamondArcPt0 ≠ planarDiamondArcPt2 := by
    intro h
    have h0 : planarDiamondArcPt0.val ⟨0, by decide⟩ = planarDiamondArcPt2.val ⟨0, by decide⟩ :=
      congr_fun (congrArg Subtype.val h) ⟨0, by decide⟩
    exact absurd h0 (by decide)
  refine ⟨planarDiamondArcImage_adjNum, ?_, ?_, ?_⟩
  · rw [SimpleGraph.simplePathEdist_eq_edist, SimpleGraph.edist_eq_one_iff_adj]
    exact hadj01
  · rw [SimpleGraph.simplePathEdist_eq_edist]
    have hle : planarDiamondArcImage.graph.edist planarDiamondArcPt0 planarDiamondArcPt2 ≤ 2 :=
      (SimpleGraph.Walk.cons hadj01 (SimpleGraph.Walk.cons hadj12 SimpleGraph.Walk.nil)).edist_le
    have hnle1 : ¬ planarDiamondArcImage.graph.edist planarDiamondArcPt0 planarDiamondArcPt2 ≤ 1 :=
      by
        rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
        exact not_or.mpr ⟨hna02, hne02⟩
    rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle) with ⟨d, hd⟩
    rw [← hd] at hle hnle1 ⊢
    norm_cast at hle hnle1 ⊢
    omega
  · rw [SimpleGraph.simplePathEdist_eq_edist, SimpleGraph.edist_eq_one_iff_adj]
    exact hadj03

/-- The $4$-point planar $8$-adjacency digital image `planarDiamondArcImage` is $8$-connected. -/
theorem isDigitalConnected_planarDiamondArcImage :
    planarDiamondArcImage.graph.IsDigitalConnected := by
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  have hadj01 : planarDiamondArcImage.graph.Adj planarDiamondArcPt0 planarDiamondArcPt1 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hadj12 : planarDiamondArcImage.graph.Adj planarDiamondArcPt1 planarDiamondArcPt2 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hadj03 : planarDiamondArcImage.graph.Adj planarDiamondArcPt0 planarDiamondArcPt3 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hr0 : ∀ x : planarDiamondArcImage.carrier,
      planarDiamondArcImage.graph.Reachable planarDiamondArcPt0 x := fun x ↦ by
    rcases planarDiamondArc_cases x with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj01.reachable
    · exact hadj01.reachable.trans hadj12.reachable
    · exact hadj03.reachable
  exact fun x y ↦ (hr0 x).symm.trans (hr0 y)

end PathLengthExample

/-! ### 3. Digital Neighborhoods, Planar Radius Example, and Singleton Connectedness -/

section NeighborhoodsAndConnectedness

/-- For any digital image `X` and point `x₀ : X.carrier`, the radius-`1` digital neighborhood
`X.graph.digitalNeighborhood x₀ 1` coincides with `{x : X.carrier | X.graph.Adj x x₀} ∪ {x₀}`. -/
theorem digitalNeighborhood_one_digitalImage_eq (X : DigitalImage) (x₀ : X.carrier) :
    X.graph.digitalNeighborhood x₀ 1 = {x : X.carrier | X.graph.Adj x x₀} ∪ {x₀} := by
  ext x
  rw [SimpleGraph.digitalNeighborhood_one, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
    Set.mem_union, Set.mem_ofPred, Set.mem_singleton_iff, X.graph.adj_comm, or_comm]

/-- The $5$-point planar $8$-adjacency digital image
$Y = \{(0, 0), (1, 0), (1, 1), (0, 1), (-1, 2)\} \subseteq \mathbb{Z}^2$
(`dim = 2`, `adjParam = 2`). -/
def planarTailedSquareImage : DigitalImage where
  dim := 2
  dim_pos := by decide
  adjParam := 2
  adjParam_pos := by decide
  adjParam_le := le_rfl
  carrier := {![0, 0], ![1, 0], ![1, 1], ![0, 1], ![-1, 2]}

lemma planarTailedSquareImage_def :
    planarTailedSquareImage =
      ⟨2, by decide, 2, by decide, le_rfl, {![0, 0], ![1, 0], ![1, 1], ![0, 1], ![-1, 2]}⟩ := by
  rfl

@[simp, grind =]
lemma planarTailedSquareImage_dim : planarTailedSquareImage.dim = 2 := by
  rfl

@[simp, grind =]
lemma planarTailedSquareImage_adjParam : planarTailedSquareImage.adjParam = 2 := by
  rfl

@[simp, grind =]
lemma planarTailedSquareImage_carrier :
    planarTailedSquareImage.carrier = {![0, 0], ![1, 0], ![1, 1], ![0, 1], ![-1, 2]} := by
  rfl

@[simp, grind =]
lemma planarTailedSquareImage_adjNum : planarTailedSquareImage.adjNum = 8 := by
  rw [DigitalImage.adjNum_def, planarTailedSquareImage_adjParam, planarTailedSquareImage_dim]
  decide

/-- First point $y_0 = (0, 0)$ of `planarTailedSquareImage`. -/
def planarTailedSquarePt0 : planarTailedSquareImage.carrier :=
  ⟨![0, 0], Or.inl rfl⟩

/-- Second point $y_1 = (1, 0)$ of `planarTailedSquareImage`. -/
def planarTailedSquarePt1 : planarTailedSquareImage.carrier :=
  ⟨![1, 0], Or.inr (Or.inl rfl)⟩

/-- Third point $y_2 = (1, 1)$ of `planarTailedSquareImage`. -/
def planarTailedSquarePt2 : planarTailedSquareImage.carrier :=
  ⟨![1, 1], Or.inr (Or.inr (Or.inl rfl))⟩

/-- Fourth point $y_3 = (0, 1)$ of `planarTailedSquareImage`. -/
def planarTailedSquarePt3 : planarTailedSquareImage.carrier :=
  ⟨![0, 1], Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- Fifth point $y_4 = (-1, 2)$ of `planarTailedSquareImage`. -/
def planarTailedSquarePt4 : planarTailedSquareImage.carrier :=
  ⟨![-1, 2], Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

lemma planarTailedSquarePt0_def : planarTailedSquarePt0 = ⟨![0, 0], Or.inl rfl⟩ := rfl
lemma planarTailedSquarePt1_def : planarTailedSquarePt1 = ⟨![1, 0], Or.inr (Or.inl rfl)⟩ := rfl
lemma planarTailedSquarePt2_def :
    planarTailedSquarePt2 = ⟨![1, 1], Or.inr (Or.inr (Or.inl rfl))⟩ := rfl
lemma planarTailedSquarePt3_def :
    planarTailedSquarePt3 = ⟨![0, 1], Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ := rfl
lemma planarTailedSquarePt4_def :
    planarTailedSquarePt4 = ⟨![-1, 2], Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ := rfl

@[simp, grind =]
lemma val_planarTailedSquarePt0 : planarTailedSquarePt0.val = ![0, 0] := rfl

@[simp, grind =]
lemma val_planarTailedSquarePt1 : planarTailedSquarePt1.val = ![1, 0] := rfl

@[simp, grind =]
lemma val_planarTailedSquarePt2 : planarTailedSquarePt2.val = ![1, 1] := rfl

@[simp, grind =]
lemma val_planarTailedSquarePt3 : planarTailedSquarePt3.val = ![0, 1] := rfl

@[simp, grind =]
lemma val_planarTailedSquarePt4 : planarTailedSquarePt4.val = ![-1, 2] := rfl

private lemma planarTailedSquare_cases (y : planarTailedSquareImage.carrier) :
    y = planarTailedSquarePt0 ∨ y = planarTailedSquarePt1 ∨ y = planarTailedSquarePt2 ∨
      y = planarTailedSquarePt3 ∨ y = planarTailedSquarePt4 := by
  rcases y with ⟨v, hv⟩
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma ne_planarTailedSquarePt4_of_snd_ne_two {y : planarTailedSquareImage.carrier}
    (hy : y.val ⟨1, by decide⟩ ≠ 2) : y ≠ planarTailedSquarePt4 := by
  intro heq
  apply hy
  rw [heq]
  rfl

/-- On the $5$-point planar $8$-adjacency digital image `planarTailedSquareImage`, the unit
neighborhood of $y_0 = (0, 0)$ is $Y \setminus \{y_4\}$ and the radius-$2$ neighborhood of $y_0$
is all of $Y$. -/
theorem planarTailedSquare_digitalNeighborhood_one_and_two :
    planarTailedSquareImage.graph.digitalNeighborhood planarTailedSquarePt0 1 =
        Set.univ \ {planarTailedSquarePt4} ∧
      planarTailedSquareImage.graph.digitalNeighborhood planarTailedSquarePt0 2 = Set.univ := by
  have hadj01 : planarTailedSquareImage.graph.Adj planarTailedSquarePt0 planarTailedSquarePt1 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hadj02 : planarTailedSquareImage.graph.Adj planarTailedSquarePt0 planarTailedSquarePt2 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hadj03 : planarTailedSquareImage.graph.Adj planarTailedSquarePt0 planarTailedSquarePt3 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hadj34 : planarTailedSquareImage.graph.Adj planarTailedSquarePt3 planarTailedSquarePt4 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hna04 :
      ¬ planarTailedSquareImage.graph.Adj planarTailedSquarePt0 planarTailedSquarePt4 := by
    rw [DigitalImage.graph_adj_iff]; decide
  have hne40 : planarTailedSquarePt4 ≠ planarTailedSquarePt0 :=
    (ne_planarTailedSquarePt4_of_snd_ne_two (by decide)).symm
  have hnbhd1 :
      planarTailedSquareImage.graph.digitalNeighborhood planarTailedSquarePt0 1 =
        Set.univ \ {planarTailedSquarePt4} := by
    ext y
    rw [SimpleGraph.digitalNeighborhood_one, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
      Set.mem_sdiff, Set.mem_singleton_iff]
    rcases planarTailedSquare_cases y with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ ⟨trivial, ne_planarTailedSquarePt4_of_snd_ne_two (by decide)⟩,
        fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun _ ↦ ⟨trivial, ne_planarTailedSquarePt4_of_snd_ne_two (by decide)⟩,
        fun _ ↦ Or.inr hadj01⟩
    · exact ⟨fun _ ↦ ⟨trivial, ne_planarTailedSquarePt4_of_snd_ne_two (by decide)⟩,
        fun _ ↦ Or.inr hadj02⟩
    · exact ⟨fun _ ↦ ⟨trivial, ne_planarTailedSquarePt4_of_snd_ne_two (by decide)⟩,
        fun _ ↦ Or.inr hadj03⟩
    · exact ⟨fun h ↦ False.elim (h.elim hne40 hna04), fun h ↦ False.elim (h.2 rfl)⟩
  refine ⟨hnbhd1, Set.eq_univ_of_forall fun y ↦ ?_⟩
  rcases eq_or_ne y planarTailedSquarePt4 with rfl | hne
  · rw [SimpleGraph.mem_digitalNeighborhood_iff_edist]
    exact (SimpleGraph.Walk.cons hadj03
      (SimpleGraph.Walk.cons hadj34 SimpleGraph.Walk.nil)).edist_le
  · apply planarTailedSquareImage.graph.digitalNeighborhood_mono (by decide : 1 ≤ 2)
    rw [hnbhd1]
    exact ⟨trivial, hne⟩

/-- The $5$-point planar $8$-adjacency digital image `planarTailedSquareImage` is $8$-connected. -/
theorem isDigitalConnected_planarTailedSquareImage :
    planarTailedSquareImage.graph.IsDigitalConnected := by
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  have hr0 : ∀ y : planarTailedSquareImage.carrier,
      planarTailedSquareImage.graph.Reachable planarTailedSquarePt0 y := fun y ↦ by
    have hy : y ∈ planarTailedSquareImage.graph.digitalNeighborhood planarTailedSquarePt0 2 := by
      rw [planarTailedSquare_digitalNeighborhood_one_and_two.2]
      trivial
    rw [SimpleGraph.mem_digitalNeighborhood_iff_edist] at hy
    exact SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hy)
  exact fun x y ↦ (hr0 x).symm.trans (hr0 y)

/-- The singleton digital image $(\{p\}, k(t, n))$ in $\mathbb{Z}^n$ for $1 \le t \le n$. -/
def singletonDigitalImage {n t : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (p : Fin n → ℤ) : DigitalImage where
  dim := n
  dim_pos := hn
  adjParam := t
  adjParam_pos := ht1
  adjParam_le := htn
  carrier := {p}

lemma singletonDigitalImage_def {n t : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (p : Fin n → ℤ) :
    singletonDigitalImage hn ht1 htn p = ⟨n, hn, t, ht1, htn, {p}⟩ := by
  rfl

/-- Every singleton digital image $(\{p\}, k(t, n))$ is digitally connected. -/
theorem isDigitalConnected_singletonDigitalImage {n t : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (p : Fin n → ℤ) :
    (singletonDigitalImage hn ht1 htn p).graph.IsDigitalConnected :=
  SimpleGraph.isDigitalConnected_singleton _ p

end NeighborhoodsAndConnectedness

end Papers.arxiv_2309_01438
