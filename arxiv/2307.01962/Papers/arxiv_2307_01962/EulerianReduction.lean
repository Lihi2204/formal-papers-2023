module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Oriented
   spanning trees and stationary distribution of digraphs", arXiv:2307.01962,
   https://arxiv.org/abs/2307.01962, DOI: https://doi.org/10.1016/j.aam.2023.102576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01962.Defs
public import Papers.arxiv_2307_01962.MatrixPrelims
public import Papers.arxiv_2307_01962.EulerianCircuits
public import Papers.arxiv_2307_01962.SpanningTreeReduction
public import PaperLib.Combinatorics.MatrixTree.Laplacian

/-!
# Regular Line Digraphs, Eulerian Biclique Reductions, and Undirected Spanning Trees

Formalizes the regular balanced line-digraph formulas for oriented spanning trees and Eulerian
circuits, the biclique-partition reduction formulas for oriented spanning trees and Eulerian
circuits of Eulerian digraphs, and the bidirected-graph spanning-tree reduction for connected
undirected simple graphs from `arXiv:2307.01962` (*Oriented spanning trees and stationary
distribution of digraphs*) under standard Lean axioms:

1. **Regular balanced line-digraph formulas**: degree balance and arc count of `d`-regular
   balanced digraphs and their line digraphs (`isBalanced_of_regular`,
   `card_digraphArc_of_outDegree_eq`, `isBalanced_lineDigraph_of_regular`), Knuth's regular
   line-digraph spanning-tree count (`knuth_regular_lineDigraph_spanningTreeCount`,
   `knuth_regular_lineDigraph_spanningTreeCount_inv`), and both tree-form and circuit-form
   Eulerian circuit counts for `lineDigraph D`
   (`knuth_regular_lineDigraph_eulerianCircuitCount_tree`,
   `knuth_regular_lineDigraph_eulerianCircuitCount`).
2. **Eulerian digraph biclique reductions**: balanced positive-outdegree, `IsEulerianDigraph`, and
   `[Nontrivial V]` strongly connected balanced reductions expressing `spanningTreeCount D u` and
   `eulerianCircuitCount D` via `weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε)`
   (`cor3_4_balanced_spanningTreeCount`, `cor3_4_balanced_eulerianCircuitCount`,
   `cor3_4_eulerian_spanningTreeCount`, `cor3_4_eulerian_eulerianCircuitCount`,
   `cor3_4_spanningTreeCount_of_nontrivial`, `cor3_4_eulerianCircuitCount_of_nontrivial`).
3. **Undirected spanning-tree biclique reduction**: degree, balance, connectivity, and unit-weight
   Laplacian bridges on `H.toDigraph` (`isBalanced_toDigraph`, `outDegree_toDigraph_eq_degree`,
   `inDegree_toDigraph_eq_degree`, `digraphLaplacian_toDigraph_one`,
   `isStronglyConnected_toDigraph_iff_preconnected`,
   `isStronglyConnected_toDigraph_of_connected`),
   equality between `Fintype.card H.SpanningTree` and `spanningTreeCount H.toDigraph u`
   (`card_spanningTree_eq_spanningTreeCount_toDigraph`), and the biclique-partition spanning-tree
   formulas for connected undirected graphs
   (`sec5_undirected_spanningTree_biclique_reduction_toDigraph`,
   `sec5_undirected_spanningTree_biclique_reduction`,
   `sec5_undirected_spanningTree_biclique_reduction_omega`).

## Source correspondence

- `arXiv:2307.01962`
  `Oriented_spanning_trees_and_stationary_distribution_of_digraphs.tex`:
  - Theorem 1.2 (`\label{thm1.2}`, L128–134):
    `isBalanced_of_regular`, `card_digraphArc_of_outDegree_eq`,
    `isBalanced_lineDigraph_of_regular`, `knuth_regular_lineDigraph_spanningTreeCount_inv`,
    `knuth_regular_lineDigraph_spanningTreeCount`,
    `knuth_regular_lineDigraph_eulerianCircuitCount_tree`,
    `knuth_regular_lineDigraph_eulerianCircuitCount`.
  - Corollary 3.4 (`\label{cor3.4}`, L323–340):
    `cor3_4_balanced_spanningTreeCount`, `cor3_4_balanced_eulerianCircuitCount`,
    `cor3_4_eulerian_spanningTreeCount`, `cor3_4_eulerian_eulerianCircuitCount`,
    `cor3_4_spanningTreeCount_of_nontrivial`, `cor3_4_eulerianCircuitCount_of_nontrivial`.
  - Section 5 (Concluding remarks, L433–437):
    `isBalanced_toDigraph`, `outDegree_toDigraph_eq_degree`, `inDegree_toDigraph_eq_degree`,
    `digraphLaplacian_toDigraph_one`, `card_spanningTree_eq_spanningTreeCount_toDigraph`,
    `isStronglyConnected_toDigraph_iff_preconnected`,
    `isStronglyConnected_toDigraph_of_connected`,
    `sec5_undirected_spanningTree_biclique_reduction_toDigraph`,
    `sec5_undirected_spanningTree_biclique_reduction`,
    `sec5_undirected_spanningTree_biclique_reduction_omega`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_01962

/-! ### 1. Regular Balanced Line Digraph Spanning Trees and Eulerian Circuits -/

section RegularLineDigraph

/-- A finite digraph in which every vertex has outdegree `d` and indegree `d` is balanced. -/
theorem isBalanced_of_regular {V : Type*} [Fintype V] {D : Digraph V} {d : ℕ}
    (hout : ∀ u : V, D.outDegree u = d) (hin : ∀ u : V, D.inDegree u = d) :
    D.IsBalanced :=
  fun u ↦ (hin u).trans (hout u).symm

/-- If every vertex of a finite digraph `D` has outdegree `d`, then `D` has `|V| * d` arcs. -/
theorem card_digraphArc_of_outDegree_eq {V : Type*} [Fintype V] (D : Digraph V) {d : ℕ}
    (hout : ∀ u : V, D.outDegree u = d) :
    Fintype.card (DigraphArc D) = Fintype.card V * d := by
  rw [card_digraphArc_eq_arcCount, ← Digraph.sum_outDegree_eq_arcCount]
  simp [hout]

/-- If every vertex of `D` has outdegree `d` and indegree `d`, then `lineDigraph D` is also
balanced. -/
theorem isBalanced_lineDigraph_of_regular {V : Type*} [Fintype V] {D : Digraph V} {d : ℕ}
    (hout : ∀ u : V, D.outDegree u = d) (hin : ∀ u : V, D.inDegree u = d) :
    (lineDigraph D).IsBalanced := by
  intro f
  rw [inDegree_lineDigraph, outDegree_lineDigraph, hin f.tail, hout f.head]

/-- Inverse-degree form of Knuth's spanning-tree formula for a regular balanced digraph: if every
vertex of `D` has outdegree and indegree `d > 0`, then for any arc `e` and vertex `v`,
`(spanningTreeCount (lineDigraph D) e : ℝ)` equals
`(d : ℝ)⁻¹ * (d : ℝ) ^ (|V| * (d - 1)) * (spanningTreeCount D v : ℝ)`. -/
theorem knuth_regular_lineDigraph_spanningTreeCount_inv {V : Type*} [Fintype V] (D : Digraph V)
    {d : ℕ} (hd_pos : 0 < d) (hout : ∀ u : V, D.outDegree u = d)
    (hin : ∀ u : V, D.inDegree u = d) (e : DigraphArc D) (v : V) :
    (spanningTreeCount (lineDigraph D) e : ℝ) =
      (d : ℝ)⁻¹ * (d : ℝ) ^ (Fintype.card V * (d - 1)) * (spanningTreeCount D v : ℝ) := by
  have hd_mul : ∀ u : V, 0 < D.outDegree u * D.inDegree u := fun u ↦ by
    rw [hout u, hin u]
    exact Nat.mul_pos hd_pos hd_pos
  have hbal : D.IsBalanced := isBalanced_of_regular hout hin
  rw [knuth_lineDigraph_spanningTreeCount_balanced D hd_mul hbal e v]
  have hprod : (∏ u : V, (D.outDegree u : ℝ) ^ (D.outDegree u - 1)) =
      (d : ℝ) ^ (Fintype.card V * (d - 1)) := by
    simp_rw [hout]
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  rw [hout e.head, hprod]
  ring

/-- Integer-exponent form of Knuth's spanning-tree formula for a regular balanced digraph: if
every vertex of `D` has outdegree and indegree `d > 0`, then for any arc `e` and vertex `v`,
`(spanningTreeCount (lineDigraph D) e : ℝ) = d ^ (|V| * (d - 1) - 1) * spanningTreeCount D v`. -/
theorem knuth_regular_lineDigraph_spanningTreeCount {V : Type*} [Fintype V] (D : Digraph V)
    {d : ℕ} (hd_pos : 0 < d) (hout : ∀ u : V, D.outDegree u = d)
    (hin : ∀ u : V, D.inDegree u = d) (e : DigraphArc D) (v : V) :
    (spanningTreeCount (lineDigraph D) e : ℝ) =
      (d : ℝ) ^ ((Fintype.card V : ℤ) * ((d : ℤ) - 1) - 1) * (spanningTreeCount D v : ℝ) := by
  rw [knuth_regular_lineDigraph_spanningTreeCount_inv D hd_pos hout hin e v]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hexp : ((Fintype.card V * (d - 1) : ℕ) : ℤ) = (Fintype.card V : ℤ) * ((d : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hd_pos, Nat.cast_one]
  rw [← hexp, zpow_sub₀ hd_ne, zpow_natCast, zpow_one]
  ring

/-- Spanning-tree form of the Eulerian circuit count of `lineDigraph D` for a regular balanced
digraph `D` of degree `d > 0`: for any arc `e` and vertex `v`,
`(eulerianCircuitCount (lineDigraph D) : ℝ)` equals
`d⁻¹ * (d!) ^ (|V| * (d - 1)) * ((d - 1)!) ^ |V| * spanningTreeCount D v`. -/
theorem knuth_regular_lineDigraph_eulerianCircuitCount_tree {V : Type*} [Fintype V]
    (D : Digraph V) {d : ℕ} (hd_pos : 0 < d) (hout : ∀ u : V, D.outDegree u = d)
    (hin : ∀ u : V, D.inDegree u = d) (e : DigraphArc D) (v : V) :
    (eulerianCircuitCount (lineDigraph D) : ℝ) =
      (d : ℝ)⁻¹ * (d.factorial : ℝ) ^ (Fintype.card V * (d - 1)) *
        ((d - 1).factorial : ℝ) ^ Fintype.card V * (spanningTreeCount D v : ℝ) := by
  have hbalL : (lineDigraph D).IsBalanced := isBalanced_lineDigraph_of_regular hout hin
  have hdL : ∀ f : DigraphArc D, 0 < (lineDigraph D).outDegree f := fun f ↦ by
    rw [outDegree_lineDigraph, hout f.head]
    exact hd_pos
  have hbest := eulerianCircuitCount_eq_spanningTreeCount_mul_prod_factorial
    (lineDigraph D) hbalL hdL e
  have hprodL : (∏ f : DigraphArc D, (((lineDigraph D).outDegree f - 1).factorial : ℝ)) =
      ((d - 1).factorial : ℝ) ^ (Fintype.card V * (d - 1)) *
        ((d - 1).factorial : ℝ) ^ Fintype.card V := by
    have hconst : (∏ f : DigraphArc D, (((lineDigraph D).outDegree f - 1).factorial : ℝ)) =
        ((d - 1).factorial : ℝ) ^ Fintype.card (DigraphArc D) := by
      simp_rw [outDegree_lineDigraph, hout]
      rw [Finset.prod_const, Finset.card_univ]
    have hsplit : Fintype.card V * d = Fintype.card V * (d - 1) + Fintype.card V := by
      conv_lhs => rw [show d = d - 1 + 1 by omega]
      rw [mul_add, mul_one]
    rw [hconst, card_digraphArc_of_outDegree_eq D hout, hsplit, pow_add]
  have hfac : (d : ℝ) ^ (Fintype.card V * (d - 1)) *
      ((d - 1).factorial : ℝ) ^ (Fintype.card V * (d - 1)) =
      (d.factorial : ℝ) ^ (Fintype.card V * (d - 1)) := by
    rw [← mul_pow]
    congr 1
    exact_mod_cast Nat.mul_factorial_pred hd_pos.ne'
  have hcast : (eulerianCircuitCount (lineDigraph D) : ℝ) =
      (spanningTreeCount (lineDigraph D) e : ℝ) *
        ∏ f : DigraphArc D, (((lineDigraph D).outDegree f - 1).factorial : ℝ) := by
    exact_mod_cast hbest
  rw [hcast, knuth_regular_lineDigraph_spanningTreeCount_inv D hd_pos hout hin e v, hprodL,
    ← hfac]
  ring

/-- Circuit-count form of the Eulerian circuit formula for `lineDigraph D`: if every vertex of a
finite digraph `D` has outdegree and indegree `d > 0`, then
`(eulerianCircuitCount (lineDigraph D) : ℝ)` equals
`d⁻¹ * (d!) ^ (|V| * (d - 1)) * eulerianCircuitCount D`. -/
theorem knuth_regular_lineDigraph_eulerianCircuitCount {V : Type*} [Fintype V] (D : Digraph V)
    {d : ℕ} (hd_pos : 0 < d) (hout : ∀ u : V, D.outDegree u = d)
    (hin : ∀ u : V, D.inDegree u = d) :
    (eulerianCircuitCount (lineDigraph D) : ℝ) =
      (d : ℝ)⁻¹ * (d.factorial : ℝ) ^ (Fintype.card V * (d - 1)) *
        (eulerianCircuitCount D : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · have hemptyD : IsEmpty (EulerianCircuit D) :=
      ⟨fun c ↦ Quotient.inductionOn c fun x ↦ isEmptyElim x.1.1⟩
    have hemptyL : IsEmpty (EulerianCircuit (lineDigraph D)) :=
      ⟨fun c ↦ Quotient.inductionOn c fun x ↦ isEmptyElim x.1.1.tail⟩
    rw [eulerianCircuitCount_def, eulerianCircuitCount_def,
      @Fintype.card_eq_zero _ _ hemptyL, @Fintype.card_eq_zero _ _ hemptyD]
    simp
  · obtain ⟨w, hvw⟩ := Digraph.outDegree_pos_iff.mp (hout v ▸ hd_pos)
    let e : DigraphArc D := ⟨v, w, hvw⟩
    have hbal : D.IsBalanced := isBalanced_of_regular hout hin
    have hd_out : ∀ u : V, 0 < D.outDegree u := fun u ↦ hout u ▸ hd_pos
    have hbestD : (eulerianCircuitCount D : ℝ) =
        (spanningTreeCount D v : ℝ) * ((d - 1).factorial : ℝ) ^ Fintype.card V := by
      have h := eulerianCircuitCount_eq_spanningTreeCount_mul_prod_factorial D hbal hd_out v
      have hcast : (eulerianCircuitCount D : ℝ) =
          (spanningTreeCount D v : ℝ) *
            ∏ u : V, (((D.outDegree u - 1).factorial : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [hcast]
      congr 1
      simp_rw [hout]
      rw [Finset.prod_const, Finset.card_univ]
    rw [knuth_regular_lineDigraph_eulerianCircuitCount_tree D hd_pos hout hin e v, hbestD]
    ring

end RegularLineDigraph

/-! ### 2. Biclique Reduction for Spanning Trees and Eulerian Circuits of Eulerian Digraphs -/

section EulerianBicliqueReduction

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- For any finite balanced digraph `D` with positive outdegrees everywhere and any biclique
partition `ε : ι → Biclique D`, the number of `u`-rooted oriented spanning trees equals
`((∏ v, d_v^+) / (∏ j, |Q_j^(2)|)) * (t_{Q_i}(Θ(ε)) / |Q_i^(1)|)`. -/
theorem cor3_4_balanced_spanningTreeCount (D : Digraph V) (ε : ι → Biclique D)
    (hε : IsBicliquePartition D ε) (hbal : D.IsBalanced) (hd : ∀ v : V, 0 < D.outDegree v)
    (u : V) (i : ι) :
    (spanningTreeCount D u : ℝ) =
      ((∏ v : V, (D.outDegree v : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
          ((ε i).left.card : ℝ)) := by
  have hthm := thm3_3_part2 D ε hε hd i
  have hsum : (∑ w ∈ (ε i).left, (spanningTreeCount D w : ℝ)) =
      ((ε i).left.card : ℝ) * (spanningTreeCount D u : ℝ) := by
    have hcongr : (∑ w ∈ (ε i).left, (spanningTreeCount D w : ℝ)) =
        ∑ _w ∈ (ε i).left, (spanningTreeCount D u : ℝ) :=
      Finset.sum_congr rfl fun w _ ↦ by rw [spanningTreeCount_eq_of_isBalanced hbal w u]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hthm
  have hd_prod_ne : (∏ v : V, (D.outDegree v : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ Nat.cast_ne_zero.mpr (hd v).ne'
  have hright_prod_ne : (∏ j : ι, ((ε j).right.card : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (ε j).right_nonempty).ne'
  have hleft_ne : ((ε i).left.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (ε i).left_nonempty).ne'
  rw [hthm]
  field_simp [hd_prod_ne, hright_prod_ne, hleft_ne]

/-- Biclique-partition reduction for the oriented spanning-tree count of an Eulerian digraph `D`:
for every vertex `u` and biclique index `i`, `(spanningTreeCount D u : ℝ)` equals
`((∏ v, d_v^+) / (∏ j, |Q_j^(2)|)) * (t_{Q_i}(Θ(ε)) / |Q_i^(1)|)`. -/
theorem cor3_4_eulerian_spanningTreeCount (D : Digraph V) (ε : ι → Biclique D)
    (hε : IsBicliquePartition D ε) (hE : IsEulerianDigraph D) (u : V) (i : ι) :
    (spanningTreeCount D u : ℝ) =
      ((∏ v : V, (D.outDegree v : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
          ((ε i).left.card : ℝ)) :=
  cor3_4_balanced_spanningTreeCount D ε hε hE.isBalanced hE.outDegree_pos u i

/-- Biclique-partition reduction for the Eulerian circuit count of a finite balanced digraph `D`
with positive outdegrees everywhere (both sides vanish when `D` is not strongly connected). -/
theorem cor3_4_balanced_eulerianCircuitCount (D : Digraph V) (ε : ι → Biclique D)
    (hε : IsBicliquePartition D ε) (hbal : D.IsBalanced) (hd : ∀ v : V, 0 < D.outDegree v)
    (i : ι) :
    (eulerianCircuitCount D : ℝ) =
      ((∏ v : V, ((D.outDegree v).factorial : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
          ((ε i).left.card : ℝ)) := by
  obtain ⟨u, -⟩ := (ε i).left_nonempty
  have hbest : (eulerianCircuitCount D : ℝ) =
      (spanningTreeCount D u : ℝ) * ∏ v : V, (((D.outDegree v - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast eulerianCircuitCount_eq_spanningTreeCount_mul_prod_factorial D hbal hd u
  have hfac : (∏ v : V, (D.outDegree v : ℝ)) *
      (∏ v : V, (((D.outDegree v - 1).factorial : ℕ) : ℝ)) =
      ∏ v : V, ((D.outDegree v).factorial : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    exact_mod_cast Nat.mul_factorial_pred (hd v).ne'
  rw [hbest, cor3_4_balanced_spanningTreeCount D ε hε hbal hd u i, ← hfac]
  ring

/-- Biclique-partition reduction for the Eulerian circuit count of an Eulerian digraph `D`:
for every biclique index `i`, `(eulerianCircuitCount D : ℝ)` equals
`((∏ v, (d_v^+)!) / (∏ j, |Q_j^(2)|)) * (t_{Q_i}(Θ(ε)) / |Q_i^(1)|)`. -/
theorem cor3_4_eulerian_eulerianCircuitCount (D : Digraph V) (ε : ι → Biclique D)
    (hε : IsBicliquePartition D ε) (hE : IsEulerianDigraph D) (i : ι) :
    (eulerianCircuitCount D : ℝ) =
      ((∏ v : V, ((D.outDegree v).factorial : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
          ((ε i).left.card : ℝ)) := by
  obtain ⟨u, -⟩ := (ε i).left_nonempty
  have hbest : (eulerianCircuitCount D : ℝ) =
      (spanningTreeCount D u : ℝ) * ∏ v : V, (((D.outDegree v - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast lemma2_2_best_theorem D hE u
  have hfac : (∏ v : V, (D.outDegree v : ℝ)) *
      (∏ v : V, (((D.outDegree v - 1).factorial : ℕ) : ℝ)) =
      ∏ v : V, ((D.outDegree v).factorial : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    exact_mod_cast Nat.mul_factorial_pred (hE.outDegree_pos v).ne'
  rw [hbest, cor3_4_eulerian_spanningTreeCount D ε hε hE u i, ← hfac]
  ring

/-- On a finite vertex type with at least two vertices, strong connectivity and degree balance
suffice for the biclique-partition oriented spanning-tree reduction. -/
theorem cor3_4_spanningTreeCount_of_nontrivial [Nontrivial V] (D : Digraph V)
    (ε : ι → Biclique D) (hε : IsBicliquePartition D ε) (hconn : D.IsStronglyConnected)
    (hbal : D.IsBalanced) (u : V) (i : ι) :
    (spanningTreeCount D u : ℝ) =
      ((∏ v : V, (D.outDegree v : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
          ((ε i).left.card : ℝ)) :=
  cor3_4_eulerian_spanningTreeCount D ε hε (isEulerianDigraph_of_nontrivial hconn hbal) u i

/-- On a finite vertex type with at least two vertices, strong connectivity and degree balance
suffice for the biclique-partition Eulerian circuit reduction. -/
theorem cor3_4_eulerianCircuitCount_of_nontrivial [Nontrivial V] (D : Digraph V)
    (ε : ι → Biclique D) (hε : IsBicliquePartition D ε) (hconn : D.IsStronglyConnected)
    (hbal : D.IsBalanced) (i : ι) :
    (eulerianCircuitCount D : ℝ) =
      ((∏ v : V, ((D.outDegree v).factorial : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
          ((ε i).left.card : ℝ)) :=
  cor3_4_eulerian_eulerianCircuitCount D ε hε (isEulerianDigraph_of_nontrivial hconn hbal) i

end EulerianBicliqueReduction

/-! ### 3. Undirected Spanning Tree Biclique Reduction -/

section UndirectedSpanningTreeReduction

/-- The bidirected digraph `H.toDigraph` of any finite simple graph `H` is balanced. -/
theorem isBalanced_toDigraph {V : Type*} [Fintype V] (H : SimpleGraph V) :
    H.toDigraph.IsBalanced :=
  (SimpleGraph.isSymmetric_toDigraph H).isBalanced

/-- Outdegree in `H.toDigraph` coincides with the undirected vertex degree `H.degree`. -/
theorem outDegree_toDigraph_eq_degree {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) :
    H.toDigraph.outDegree v = H.degree v := by
  classical
  rw [Digraph.outDegree_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine congrArg Finset.card ?_
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- Indegree in `H.toDigraph` coincides with the undirected vertex degree `H.degree`. -/
theorem inDegree_toDigraph_eq_degree {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) :
    H.toDigraph.inDegree v = H.degree v := by
  rw [(isBalanced_toDigraph H).inDegree_eq_outDegree, outDegree_toDigraph_eq_degree]

/-- For any finite simple graph `H`, the unit-weight directed Laplacian of `H.toDigraph` coincides
with the unit-weight undirected Laplacian `H.weightedLapMatrix (fun _ _ ↦ 1)`. -/
theorem digraphLaplacian_toDigraph_one {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (H : SimpleGraph V) :
    digraphLaplacian H.toDigraph (fun _ ↦ (1 : R)) =
      H.weightedLapMatrix (fun _ _ ↦ (1 : R)) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    have hnoloop : ¬ H.toDigraph.Adj i i := by
      rw [SimpleGraph.toDigraph_adj]
      exact H.loopless.irrefl i
    rw [digraphLaplacian_apply_same, edgeWeightMatrix_apply_not_adj _ _ hnoloop, sub_zero,
      weightedOutDeg_def, SimpleGraph.weightedLapMatrix_apply_same]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : H.Adj i k
    · simp [hik, hik.symm]
    · have hki : ¬ H.Adj k i := fun hc ↦ hik hc.symm
      simp [hik, hki]
  · rw [digraphLaplacian_apply_of_ne _ _ hij]
    by_cases hadj : H.Adj i j
    · have hd : H.toDigraph.Adj i j := (SimpleGraph.toDigraph_adj H i j).mpr hadj
      rw [edgeWeightMatrix_apply_adj _ _ hd,
        SimpleGraph.weightedLapMatrix_apply_of_adj _ _ hadj]
    · have hd : ¬ H.toDigraph.Adj i j := by simpa using hadj
      rw [edgeWeightMatrix_apply_not_adj _ _ hd, neg_zero,
        SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ hij hadj]

/-- For any finite simple graph `H` and any vertex `u : V`, the number of undirected spanning
trees of `H` equals the number of `u`-rooted oriented spanning trees of `H.toDigraph`. -/
theorem card_spanningTree_eq_spanningTreeCount_toDigraph {V : Type*} [Fintype V]
    (H : SimpleGraph V) (u : V) :
    Fintype.card H.SpanningTree = spanningTreeCount H.toDigraph u := by
  classical
  have hL := congrArg (fun M : Matrix V V ℤ ↦ M.adjugate u u)
    (digraphLaplacian_toDigraph_one (R := ℤ) H)
  rw [adjugate_digraphLaplacian, weightedTreeEnumerator_one,
    SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree H (fun _ _ ↦ rfl) u u] at hL
  have hsum : (∑ F : H.SpanningTree,
        ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical,
          SimpleGraph.sym2Weight (fun _ _ : V ↦ (1 : ℤ)) e) =
      (Fintype.card H.SpanningTree : ℤ) := by
    simp [SimpleGraph.sym2Weight_def]
  rw [hsum] at hL
  exact Int.ofNat.inj hL.symm

/-- The bidirected digraph `H.toDigraph` is strongly connected if and only if `H` is
preconnected. -/
theorem isStronglyConnected_toDigraph_iff_preconnected {V : Type*} (H : SimpleGraph V) :
    H.toDigraph.IsStronglyConnected ↔ H.Preconnected := by
  refine ⟨fun h ↦ ?_, fun hpre ↦ ?_⟩
  · simpa using h.preconnected
  · rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    intro u v
    obtain ⟨p⟩ := hpre u v
    induction p with
    | nil => exact .refl
    | @cons a b _ hab _ ih =>
      exact Relation.ReflTransGen.head ((SimpleGraph.toDigraph_adj H a b).mpr hab) ih

/-- If an undirected simple graph `H` is connected, then its bidirected digraph `H.toDigraph` is
strongly connected. -/
theorem isStronglyConnected_toDigraph_of_connected {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) : H.toDigraph.IsStronglyConnected :=
  (isStronglyConnected_toDigraph_iff_preconnected H).mpr hconn.preconnected

private theorem nontrivial_of_biclique_toDigraph {V : Type*} {H : SimpleGraph V}
    (Q : Biclique H.toDigraph) : Nontrivial V := by
  obtain ⟨a, ha⟩ := Q.left_nonempty
  obtain ⟨b, hb⟩ := Q.right_nonempty
  exact ⟨⟨a, b, ((SimpleGraph.toDigraph_adj H a b).mp (Q.adj_mem a ha b hb)).ne⟩⟩

/-- Biclique-partition reduction for the oriented spanning-tree count of the bidirected digraph
`H.toDigraph` of a connected finite simple graph `H` in terms of the vertex degrees `H.degree v`
and `thetaWeights ε`. -/
theorem sec5_undirected_spanningTree_biclique_reduction_toDigraph {V ι : Type*}
    [Fintype V] [Fintype ι] (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (ε : ι → Biclique H.toDigraph) (hε : IsBicliquePartition H.toDigraph ε) (u : V) (i : ι) :
    (spanningTreeCount H.toDigraph u : ℝ) =
      ((∏ v : V, (H.degree v : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
          ((ε i).left.card : ℝ)) := by
  have _ : Nontrivial V := nontrivial_of_biclique_toDigraph (ε i)
  have hE : IsEulerianDigraph H.toDigraph :=
    isEulerianDigraph_of_nontrivial
      (isStronglyConnected_toDigraph_of_connected hconn) (isBalanced_toDigraph H)
  rw [cor3_4_eulerian_spanningTreeCount H.toDigraph ε hε hE u i]
  simp_rw [outDegree_toDigraph_eq_degree H]

/-- Biclique-partition reduction for the number of spanning trees of a connected finite simple
graph `H`: for any biclique partition `ε : ι → Biclique H.toDigraph` and any `i : ι`,
`(Fintype.card H.SpanningTree : ℝ)` equals
`((∏ v, H.degree v) / (∏ j, |Q_j^(2)|)) * (t_{Q_i}(Θ(ε)) / |Q_i^(1)|)`. -/
theorem sec5_undirected_spanningTree_biclique_reduction {V ι : Type*}
    [Fintype V] [Fintype ι] (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (ε : ι → Biclique H.toDigraph) (hε : IsBicliquePartition H.toDigraph ε) (i : ι) :
    (Fintype.card H.SpanningTree : ℝ) =
      ((∏ v : V, (H.degree v : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
          ((ε i).left.card : ℝ)) := by
  obtain ⟨u, -⟩ := (ε i).left_nonempty
  rw [card_spanningTree_eq_spanningTreeCount_toDigraph H u]
  exact sec5_undirected_spanningTree_biclique_reduction_toDigraph H hconn ε hε u i

/-- Unit-weight `omegaWeights` form of the undirected spanning-tree biclique reduction on a
connected finite simple graph `H`. -/
theorem sec5_undirected_spanningTree_biclique_reduction_omega {V ι : Type*}
    [Fintype V] [Fintype ι] (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (ε : ι → Biclique H.toDigraph) (hε : IsBicliquePartition H.toDigraph ε) (i : ι) :
    (Fintype.card H.SpanningTree : ℝ) =
      ((∏ v : V, (H.degree v : ℝ)) / ∏ j : ι, ((ε j).right.card : ℝ)) *
        (weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights (fun _ : V ↦ (1 : ℝ)) ε) i /
          ((ε i).left.card : ℝ)) := by
  rw [← thetaWeights_eq_omegaWeights_one]
  exact sec5_undirected_spanningTree_biclique_reduction H hconn ε hε i

end UndirectedSpanningTreeReduction

/-! ### 4. Non-Degenerate Instantiation on `K₃` -/

section WitnessFinThree

/-- Out-star biclique `({v}, univ.erase v)` in `(⊤ : SimpleGraph (Fin 3)).toDigraph`. -/
private def k3OutStarBiclique (v : Fin 3) : Biclique (⊤ : SimpleGraph (Fin 3)).toDigraph where
  left := {v}
  right := Finset.univ.erase v
  left_nonempty := Finset.singleton_nonempty v
  right_nonempty := ⟨v + 1, Finset.mem_erase.mpr ⟨by decide +revert, Finset.mem_univ _⟩⟩
  adj_mem a ha b hb := by
    rw [Finset.mem_singleton] at ha
    rw [Finset.mem_erase] at hb
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    exact ha ▸ Ne.symm hb.1

private theorem isBicliquePartition_k3OutStarBiclique :
    IsBicliquePartition (⊤ : SimpleGraph (Fin 3)).toDigraph k3OutStarBiclique := by
  rw [isBicliquePartition_iff]
  intro e
  have hne : e.tail ≠ e.head := ((SimpleGraph.toDigraph_adj _ _ _).mp e.adj).ne
  refine ⟨e.tail, ⟨Finset.mem_singleton_self _,
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩⟩, fun j hj ↦ ?_⟩
  exact (Finset.mem_singleton.mp hj.1).symm

/-- Joint instantiation on `K₃ = (⊤ : SimpleGraph (Fin 3))` verifying regularity of degree `2`,
`IsEulerianDigraph`, `IsBicliquePartition`, `SimpleGraph.Connected`, and the regular line-digraph
and undirected biclique spanning-tree identities on a non-degenerate `3`-vertex graph. -/
theorem witness_k3_regular_eulerian_and_undirected :
    let H : SimpleGraph (Fin 3) := ⊤
    let D := H.toDigraph
    (∀ u : Fin 3, D.outDegree u = 2) ∧
      (∀ u : Fin 3, D.inDegree u = 2) ∧
      IsEulerianDigraph D ∧
      H.Connected ∧
      (∃ ε : Fin 3 → Biclique D, IsBicliquePartition D ε ∧
        ∀ i : Fin 3, (Fintype.card H.SpanningTree : ℝ) =
          ((∏ v : Fin 3, (H.degree v : ℝ)) / ∏ j : Fin 3, ((ε j).right.card : ℝ)) *
            (weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i /
              ((ε i).left.card : ℝ))) := by
  dsimp only
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hdeg : ∀ u : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree u = 2 := by decide
  have hout : ∀ u : Fin 3, (⊤ : SimpleGraph (Fin 3)).toDigraph.outDegree u = 2 := fun u ↦
    (outDegree_toDigraph_eq_degree ⊤ u).trans (hdeg u)
  have hin : ∀ u : Fin 3, (⊤ : SimpleGraph (Fin 3)).toDigraph.inDegree u = 2 := fun u ↦
    (inDegree_toDigraph_eq_degree ⊤ u).trans (hdeg u)
  have hE : IsEulerianDigraph (⊤ : SimpleGraph (Fin 3)).toDigraph :=
    isEulerianDigraph_of_nontrivial
      (isStronglyConnected_toDigraph_of_connected hconn) (isBalanced_toDigraph ⊤)
  exact ⟨hout, hin, hE, hconn, k3OutStarBiclique, isBicliquePartition_k3OutStarBiclique,
    sec5_undirected_spanningTree_biclique_reduction ⊤ hconn k3OutStarBiclique
      isBicliquePartition_k3OutStarBiclique⟩

end WitnessFinThree

end Papers.arxiv_2307_01962
