module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09283.ConvexClassification
public import Papers.arxiv_2302_09283.LewisSquareCycle
public import Papers.arxiv_2302_09283.SmallSquareCycles56
public import Papers.arxiv_2302_09283.StripGraphTrees
public import Papers.arxiv_2302_09283.StripTails

/-!
# Spanning-Tree Partition and Kleitman–Golden Formula for $C_n^2$

Under standard Lean axioms, this module completes Section 4 of Akihiro Munemasa and Yuuho Tanaka,
*Convex subgraphs and spanning trees of the square cycles* (`arXiv:2302.09283v1`):

- **Lewis triangle-completion induction ($n \ge 7$)**: starting from any spanning tree $G$ of
  `squareCycleGraph n`, iterating the completion of non-convex triangles $T_i$ preserves
  `lewisSubgroup v₀ 3 = ⊤` (`lewisSubgroup_three_sup_squareCycleTriangle_eq_top`) and reaches a
  connected spanning triangle-convex subgraph $H$ which cannot be `squareCycleGraph n` or
  `windowCycleGraph n` (`lewisSubgroup_three_squareCycleGraph_ne_top`,
  `lewisSubgroup_three_windowCycleGraph_ne_top`), forcing $G \le S_{n, k, j}$
  (`Papers.arxiv_2302_09283.exists_le_stripGraphWithTails_of_isTree_ge_seven`).
- **General containment ($n \ge 5$)**: combining $n = 5$, $n = 6$, and $n \ge 7$ yields
  `Papers.arxiv_2302_09283.exists_le_stripGraphWithTails_of_isTree`.
- **Theorem 4.1 (`\label{th:gsnkj}` & `\eqref{eq:dunion}`)**: every spanning tree of $C_n^2$
  lies in a unique nontrivial connected spanning convex subgraph
  (`Papers.arxiv_2302_09283.existsUnique_isNontrivialConnectedConvexSubgraph_of_isTree`), the
  spanning-tree sets $T_{S_{n,k,j}}$ are pairwise disjoint
  (`Papers.arxiv_2302_09283.pairwiseDisjoint_spanningTrees_stripGraphWithTails`), and
  $T_{C_n^2} = \bigsqcup_{k=0}^{\lceil (n-2)/2 \rceil} \bigsqcup_{j=0}^{n-1} T_{S_{n,k,j}}$
  (`Papers.arxiv_2302_09283.spanningTrees_squareCycleGraph_eq_disjiUnion`,
  `Papers.arxiv_2302_09283.spanningTreeCard_squareCycleGraph_eq_sum`).
- **Corollary 4.2**: $t(C_n^2) = n F_n^2$ for all $n \ge 5$
  (`Papers.arxiv_2302_09283.spanningTreeCard_squareCycleGraph`).

## Main declarations

- `Papers.arxiv_2302_09283.exists_le_stripGraphWithTails_of_isTree_ge_seven`
- `Papers.arxiv_2302_09283.exists_le_stripGraphWithTails_of_isTree`
- `Papers.arxiv_2302_09283.existsUnique_isNontrivialConnectedConvexSubgraph_of_isTree`
- `Papers.arxiv_2302_09283.pairwiseDisjoint_spanningTrees_stripGraphWithTails`
- `Papers.arxiv_2302_09283.spanningTrees_squareCycleGraph_eq_disjiUnion`
- `Papers.arxiv_2302_09283.spanningTreeCard_squareCycleGraph_eq_sum`
- `Papers.arxiv_2302_09283.spanningTreeCard_squareCycleGraph`

## Source correspondence

- `arXiv:2302.09283v1`, Section 4 (`\label{sec:4}`, Enumerating spanning trees of the square
  cycles, lines 433–502):
  - Triangle-completion proof for $n \ge 7$ (lines 447–457):
    `exists_le_stripGraphWithTails_of_isTree_ge_seven`, `exists_le_stripGraphWithTails_of_isTree`.
  - Theorem 4.1 (`\label{th:gsnkj}` & `\eqref{eq:dunion}`, lines 433–475):
    `existsUnique_isNontrivialConnectedConvexSubgraph_of_isTree`,
    `pairwiseDisjoint_spanningTrees_stripGraphWithTails`,
    `spanningTrees_squareCycleGraph_eq_disjiUnion`,
    `spanningTreeCard_squareCycleGraph_eq_sum`.
  - Corollary 4.2 (`\label{kleitman}`, lines 477–502):
    `spanningTreeCard_squareCycleGraph`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### 1. Triangle-Completion Induction for $n \ge 7$ and General Existence for $n \ge 5$ -/

section TreeContainment

private lemma squareCycleTriangle_subset_edgeSet {n : ℕ} (hn : 5 ≤ n) (i : ℤ) :
    (squareCycleTriangle n i : Set (Sym2 (ZMod n))) ⊆ (squareCycleGraph n).edgeSet := by
  intro e he
  simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact frameEdge_mem_edgeSet hn i
  · exact frameEdge_mem_edgeSet hn (i + 1)
  · exact windowEdge_mem_edgeSet hn i

private lemma fromEdgeSet_squareCycleTriangle_le {n : ℕ} (hn : 5 ≤ n) (i : ℤ) :
    SimpleGraph.fromEdgeSet (squareCycleTriangle n i : Set (Sym2 (ZMod n))) ≤
      squareCycleGraph n := by
  rw [fromEdgeSet_le]
  exact Set.sdiff_subset.trans (squareCycleTriangle_subset_edgeSet hn i)

private lemma exists_convex_extension_of_lewis_eq_top {n : ℕ} (hn : 5 ≤ n) [NeZero n]
    (G : SimpleGraph (ZMod n)) :
    ∀ m : ℕ, ∀ H : SimpleGraph (ZMod n),
      ((squareCycleGraph n).edgeSet \ H.edgeSet).ncard = m →
      G ≤ H → H ≤ squareCycleGraph n → H.Connected → H.lewisSubgroup 0 3 = ⊤ →
      ∃ K : SimpleGraph (ZMod n),
        G ≤ K ∧ K ≤ squareCycleGraph n ∧ K.Connected ∧
          IsTriangleConvex n K ∧ K.lewisSubgroup 0 3 = ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm hGH hH_le hH_conn hH_pi
    classical
    by_cases hconv : IsTriangleConvex n H
    · exact ⟨H, hGH, hH_le, hH_conn, hconv, hH_pi⟩
    · rw [isTriangleConvex_def] at hconv
      push Not at hconv
      obtain ⟨i, hi_not⟩ := hconv
      rw [isConvexAtTriangle_def, not_or] at hi_not
      obtain ⟨hcard_gt, hnot_sub⟩ := hi_not
      have h2 : 2 ≤ ((squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ H.edgeSet).ncard := by
        omega
      obtain ⟨e, heT, he_not_H⟩ := Set.not_subset.mp hnot_sub
      let H' : SimpleGraph (ZMod n) :=
        H ⊔ SimpleGraph.fromEdgeSet (squareCycleTriangle n i : Set (Sym2 (ZMod n)))
      have hGH' : G ≤ H' := hGH.trans le_sup_left
      have hH'_le : H' ≤ squareCycleGraph n :=
        sup_le hH_le (fromEdgeSet_squareCycleTriangle_le hn i)
      have hH'_conn : H'.Connected := hH_conn.mono le_sup_left
      have hH'_pi : H'.lewisSubgroup 0 3 = ⊤ :=
        lewisSubgroup_three_sup_squareCycleTriangle_eq_top hn hH_conn i h2 hH_pi
      have he_sq : e ∈ (squareCycleGraph n).edgeSet :=
        squareCycleTriangle_subset_edgeSet hn i heT
      have he_not_diag : ¬e.IsDiag :=
        (squareCycleGraph n).not_isDiag_of_mem_edgeSet he_sq
      have he_H' : e ∈ H'.edgeSet := by
        rw [edgeSet_sup, edgeSet_fromEdgeSet]
        exact Or.inr ⟨heT, he_not_diag⟩
      have hfin : ((squareCycleGraph n).edgeSet \ H.edgeSet).Finite := Set.toFinite _
      have hsub_diff :
          (squareCycleGraph n).edgeSet \ H'.edgeSet ⊂
            (squareCycleGraph n).edgeSet \ H.edgeSet := by
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ⟨hx.1, fun hxH ↦ hx.2 (edgeSet_mono (le_sup_left : H ≤ H') hxH)⟩, ?_⟩
        intro heq
        have he_mem : e ∈ (squareCycleGraph n).edgeSet \ H.edgeSet := ⟨he_sq, he_not_H⟩
        rw [← heq] at he_mem
        exact he_mem.2 he_H'
      have hlt_m : ((squareCycleGraph n).edgeSet \ H'.edgeSet).ncard < m :=
        hm ▸ Set.ncard_lt_ncard hsub_diff hfin
      exact ih ((squareCycleGraph n).edgeSet \ H'.edgeSet).ncard hlt_m H' rfl
        hGH' hH'_le hH'_conn hH'_pi

/-- For every integer $n \ge 7$, every spanning tree $G$ of `squareCycleGraph n` is contained in
some strip graph with tails `stripGraphWithTails n k j` with $0 \le j \le n - 1$ and
$0 \le k \le \lceil (n - 2) / 2 \rceil$. -/
theorem exists_le_stripGraphWithTails_of_isTree_ge_seven {n : ℕ} (hn : 7 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n) (hG_tree : G.IsTree) :
    ∃ j k : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ 0 ≤ k ∧ k ≤ ⌈((n : ℚ) - 2) / 2⌉ ∧
      G ≤ stripGraphWithTails n k j := by
  have hne0 : NeZero n := ⟨by omega⟩
  obtain ⟨K, hGK, hK_le, hK_conn, hK_conv, hK_pi⟩ :=
    exists_convex_extension_of_lewis_eq_top (by omega : 5 ≤ n) G
      ((squareCycleGraph n).edgeSet \ G.edgeSet).ncard G rfl
      le_rfl hG_le hG_tree.connected (lewisSubgroup_three_eq_top_of_isTree hG_tree 0)
  rcases (connected_and_isTriangleConvex_iff (by omega : 5 ≤ n)).mp
      ⟨hK_le, hK_conn, hK_conv⟩ with hsq | ⟨hodd, hwin⟩ | ⟨j, k, hj₀, hj₁, hk₀, hk₁, hS⟩
  · exfalso
    rw [hsq] at hK_pi
    exact lewisSubgroup_three_squareCycleGraph_ne_top hn 0 hK_pi
  · exfalso
    rw [hwin] at hK_pi
    exact lewisSubgroup_three_windowCycleGraph_ne_top (by omega : 5 ≤ n) hodd 0 hK_pi
  · exact ⟨j, k, hj₀, hj₁, hk₀, hk₁, hS ▸ hGK⟩

/-- For every integer $n \ge 5$, every spanning tree $G$ of `squareCycleGraph n` is contained in
some strip graph with tails `stripGraphWithTails n k j` with $0 \le j \le n - 1$ and
$0 \le k \le \lceil (n - 2) / 2 \rceil$. -/
theorem exists_le_stripGraphWithTails_of_isTree {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n) (hG_tree : G.IsTree) :
    ∃ j k : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧ 0 ≤ k ∧ k ≤ ⌈((n : ℚ) - 2) / 2⌉ ∧
      G ≤ stripGraphWithTails n k j := by
  rcases (by omega : n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | hn7
  · exact exists_le_stripGraphWithTails_of_isTree_five hG_le hG_tree
  · exact exists_le_stripGraphWithTails_of_isTree_six hG_le hG_tree
  · exact exists_le_stripGraphWithTails_of_isTree_ge_seven hn7 hG_le hG_tree

end TreeContainment

/-! ### 2. Theorem 4.1: Unique Convex Container and Disjoint Union of Spanning Trees -/

section SpanningTreePartition

/-- **Theorem 4.1 (unique convex container)**: for every integer $n \ge 5$, every spanning tree
$G$ of `squareCycleGraph n` is contained in a unique nontrivial connected spanning convex
subgraph `H` of `squareCycleGraph n`. -/
theorem existsUnique_isNontrivialConnectedConvexSubgraph_of_isTree {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n) (hG_tree : G.IsTree) :
    ∃! H : SimpleGraph (ZMod n), IsNontrivialConnectedConvexSubgraph n H ∧ G ≤ H := by
  obtain ⟨j, k, hj₀, hj₁, hk₀, hk₁, hGH⟩ :=
    exists_le_stripGraphWithTails_of_isTree hn hG_le hG_tree
  refine ⟨stripGraphWithTails n k j,
    ⟨isNontrivialConnectedConvexSubgraph_stripGraphWithTails hn hk₀ hk₁ j, hGH⟩, ?_⟩
  rintro H' ⟨hH', hGH'⟩
  obtain ⟨j', k', hj'₀, hj'₁, hk'₀, hk'₁, rfl⟩ :=
    exists_eq_stripGraphWithTails_of_isNontrivialConnectedConvexSubgraph hn hH'
  obtain ⟨rfl, rfl⟩ := eq_of_connected_of_le_stripGraphWithTails hn hG_tree.connected
    hj'₀ hj'₁ hk'₀ hk'₁ hj₀ hj₁ hk₀ hk₁ hGH' hGH
  rfl

/-- **Theorem 4.1 (disjointness of $T_{S_{n, k, j}}$)**: for every integer $n \ge 5$, the
spanning-tree finsets `(stripGraphWithTails n k j).spanningTrees` indexed by pairs `(k, j)` with
$0 \le k \le \lceil (n - 2) / 2 \rceil$ and $0 \le j \le n - 1$ are pairwise disjoint. -/
theorem pairwiseDisjoint_spanningTrees_stripGraphWithTails {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    ((Finset.Icc (0 : ℤ) ⌈((n : ℚ) - 2) / 2⌉ ×ˢ Finset.Icc (0 : ℤ) ((n : ℤ) - 1) :
        Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).PairwiseDisjoint
      fun p ↦ (stripGraphWithTails n p.1 p.2).spanningTrees := by
  classical
  rintro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ hne
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
  change Disjoint (stripGraphWithTails n k₁ j₁).spanningTrees
    (stripGraphWithTails n k₂ j₂).spanningTrees
  rw [Finset.disjoint_left]
  intro T hT₁ hT₂
  rw [mem_spanningTrees_iff] at hT₁ hT₂
  obtain ⟨hj, hk⟩ := eq_of_connected_of_le_stripGraphWithTails hn hT₁.2.connected
    hp₁.2.1 hp₁.2.2 hp₁.1.1 hp₁.1.2 hp₂.2.1 hp₂.2.2 hp₂.1.1 hp₂.1.2 hT₁.1 hT₂.1
  exact hne (Prod.ext hk hj)

/-- **Theorem 4.1 (disjoint union decomposition)**: for every integer $n \ge 5$, the spanning-tree
finset `(squareCycleGraph n).spanningTrees` equals the disjoint union over
$0 \le k \le \lceil (n - 2) / 2 \rceil$ and $0 \le j \le n - 1$ of
`(stripGraphWithTails n k j).spanningTrees`. -/
theorem spanningTrees_squareCycleGraph_eq_disjiUnion {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (squareCycleGraph n).spanningTrees =
      (Finset.Icc (0 : ℤ) ⌈((n : ℚ) - 2) / 2⌉ ×ˢ
          Finset.Icc (0 : ℤ) ((n : ℤ) - 1)).disjiUnion
        (fun p ↦ (stripGraphWithTails n p.1 p.2).spanningTrees)
        (pairwiseDisjoint_spanningTrees_stripGraphWithTails hn) := by
  ext T
  simp only [Finset.mem_disjiUnion, Finset.mem_product, Finset.mem_Icc, mem_spanningTrees_iff,
    Prod.exists]
  refine ⟨fun ⟨hT_le, hT_tree⟩ ↦ ?_, fun ⟨k, j, _, hT_le, hT_tree⟩ ↦
    ⟨hT_le.trans (stripGraphWithTails_le n k j), hT_tree⟩⟩
  obtain ⟨j, k, hj₀, hj₁, hk₀, hk₁, hT_sub⟩ :=
    exists_le_stripGraphWithTails_of_isTree hn hT_le hT_tree
  exact ⟨k, j, ⟨⟨hk₀, hk₁⟩, ⟨hj₀, hj₁⟩⟩, hT_sub, hT_tree⟩

/-- **Theorem 4.1 (cardinal sum decomposition)**: for every integer $n \ge 5$, the number of
spanning trees of `squareCycleGraph n` equals
`∑ k ∈ Icc 0 ⌈(n - 2)/2⌉, ∑ j ∈ Icc 0 (n - 1), spanningTreeCard (stripGraphWithTails n k j)`. -/
theorem spanningTreeCard_squareCycleGraph_eq_sum {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    spanningTreeCard (squareCycleGraph n) =
      ∑ k ∈ Finset.Icc (0 : ℤ) ⌈((n : ℚ) - 2) / 2⌉,
        ∑ j ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1),
          spanningTreeCard (stripGraphWithTails n k j) := by
  rw [spanningTreeCard_def, spanningTrees_squareCycleGraph_eq_disjiUnion hn,
    Finset.card_disjiUnion, Finset.sum_product]
  simp only [← spanningTreeCard_def]

end SpanningTreePartition

/-! ### 3. Corollary 4.2: The Kleitman–Golden Formula $t(C_n^2) = n F_n^2$ -/

section KleitmanGoldenFormula

private lemma sum_Icc_int_eq_nat {m : ℕ} (f : ℤ → ℕ) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), f k) = ∑ k ∈ Finset.Icc 0 m, f (k : ℤ) := by
  refine Finset.sum_bij (fun (k : ℤ) _ ↦ k.toNat) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun r hr ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk ⊢; omega
  · rw [Finset.mem_Icc] at ha hb
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.1
    have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.1
    omega
  · rw [Finset.mem_Icc] at hr
    exact ⟨(r : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast r⟩
  · rw [Finset.mem_Icc] at hk
    rw [Int.toNat_of_nonneg hk.1]

/-- **Corollary 4.2 (Kleitman–Golden formula)**: for every integer $n \ge 5$, the number of
spanning trees of the square cycle `squareCycleGraph n` equals $n F_n^2$, where
$F_n = \mathrm{Nat.fib}\;n$. -/
theorem spanningTreeCard_squareCycleGraph {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    spanningTreeCard (squareCycleGraph n) = n * (Nat.fib n) ^ 2 := by
  rw [spanningTreeCard_squareCycleGraph_eq_sum hn]
  have hinner :
      (∑ k ∈ Finset.Icc (0 : ℤ) ⌈((n : ℚ) - 2) / 2⌉,
        ∑ j ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1),
          spanningTreeCard (stripGraphWithTails n k j)) =
      n * ∑ k ∈ Finset.Icc (0 : ℤ) ⌈((n : ℚ) - 2) / 2⌉,
        spanningTreeCard (stripGraph (n - 2 * k.toNat)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hconst :
        (∑ j ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1),
          spanningTreeCard (stripGraphWithTails n k j)) =
        ∑ _j ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1),
          spanningTreeCard (stripGraph (n - 2 * k.toNat)) :=
      Finset.sum_congr rfl fun j _ ↦ spanningTreeCard_stripGraphWithTails hn j hk.1 hk.2
    rw [hconst, Finset.sum_const, Int.card_Icc, smul_eq_mul]
    congr 1
    omega
  rw [hinner, ceil_sub_two_div_two_eq (by omega)]
  rw [sum_Icc_int_eq_nat fun k : ℤ ↦ spanningTreeCard (stripGraph (n - 2 * k.toNat))]
  simp only [Int.toNat_natCast]
  congr 1
  rcases Nat.even_or_odd n with heven | hodd
  · rw [fib_sq_of_even (by omega) heven]
    have htop : (n - 1) / 2 = (n - 2) / 2 := by obtain ⟨r, rfl⟩ := heven; omega
    have h2top : 2 * ((n - 2) / 2) = n - 2 := by obtain ⟨r, rfl⟩ := heven; omega
    rw [htop]
    refine Finset.sum_bij (fun k _ ↦ (n - 2) / 2 - k) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun r hr ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_Icc] at hr
      exact ⟨(n - 2) / 2 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hk
      have hge2 : 2 ≤ n - 2 * k := by omega
      rw [spanningTreeCard_stripGraph hge2]
      congr 1
      omega
  · rw [fib_sq_of_odd hodd]
    have htop_ge : 1 ≤ (n - 1) / 2 := by omega
    have h2top : 2 * ((n - 1) / 2) = n - 1 := by obtain ⟨r, rfl⟩ := hodd; omega
    have hsplit :
        (∑ k ∈ Finset.Icc 0 ((n - 1) / 2), spanningTreeCard (stripGraph (n - 2 * k))) =
        1 + ∑ k ∈ Finset.Ico 0 ((n - 1) / 2), spanningTreeCard (stripGraph (n - 2 * k)) := by
      rw [show Finset.Icc 0 ((n - 1) / 2) = Finset.Icc 0 (((n - 1) / 2 - 1) + 1) by
          congr 2; omega,
        Finset.sum_Icc_succ_top (Nat.zero_le _)]
      have h1 : n - 2 * ((n - 1) / 2 - 1 + 1) = 1 := by omega
      rw [h1, spanningTreeCard_stripGraph_one, add_comm,
        show Finset.Icc 0 ((n - 1) / 2 - 1) = Finset.Ico 0 ((n - 1) / 2) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    rw [hsplit]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ (n - 1) / 2 - k) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun r hr ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Ico] at ha hb; omega
    · rw [Finset.mem_Icc] at hr
      exact ⟨(n - 1) / 2 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hk
      have hge2 : 2 ≤ n - 2 * k := by omega
      rw [spanningTreeCard_stripGraph hge2]
      congr 1
      omega

end KleitmanGoldenFormula

end Papers.arxiv_2302_09283

end
