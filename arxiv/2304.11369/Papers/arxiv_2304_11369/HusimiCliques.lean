module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorota Kepa-Maksymowicz, Yuri Kozitsky,
   "Uniqueness of Markov random fields with higher-order dependencies", arXiv:2304.11369,
   https://arxiv.org/abs/2304.11369, DOI: https://doi.org/10.1214/23-aihp1423. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TemperedGrowth.SparseHubs
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.StatisticalMechanics.PreModification.Dobrushin

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Overlapping Cliques on a Husimi Hypergraph, Curie–Weiss Potentials, and Sparse Hubs

This module formalizes Section 3.1 ("The overlapping cliques model") of Kępa-Maksymowicz–Kozitsky
(`arXiv:2304.11369`), together with the repaired sparse-hubs sufficient condition for Husimi trees
and formal counterexamples to the Section 3.1 errata (Errata 5a–5c):

1. **Overlapping cliques Husimi hypergraph**: reverse-path tree addresses `HusimiNode`, the rooted
   tree `husimiTree` of degree sequence `n` (locally finite, connected, acyclic, with walk-depth
   and LCA walk-length lower bounds), the vertex type `HusimiVertex`, the Husimi hypergraph
   `husimiHypergraph` (locally finite, finite hyperedges of exact cardinality `n u.1.length`,
   uniform vertex degree `2`), and the graph isomorphism `husimiLineGraphEquiv` between its line
   graph and `husimiTree`.
2. **Dobrushin uniqueness bounds on the Husimi hypergraph**: logarithmic oscillation of exponential
   pre-modification weights (`(Aa39)`–`(Aa1)`), the exact Dobrushin row-sum formula `(Aa2)`
   (`husimi_preModDobrushinBound_eq`), and the constant-sequence threshold `(Aa23)`
   (`husimi_dobrushin_const_iff`).
3. **Curie–Weiss clique potential**: the Ising spin potential `(Aa28)` (`curieWeissPotential`), its
   square-magnetization identity, exact maximum and minimum attained on nonempty cliques, exact
   oscillation `(Aa29)` with upper bound `|e| / 2`, and `cylinderEvents`-measurability.
4. **Repaired sparse-hubs theorem and Section 3.1 errata witnesses**: hub-depth sequence
   `hubDepths`, the repaired sparse-hubs criterion `hasSparseHubs_husimiTree_repaired`, the Erratum
   5a counterexample `exists_husimiTree_Aa25_not_hasSparseHubs`, the Erratum 5b counterexample
   `husimiTree_const_100_not_tempered_two_a_div`, and the Erratum 5c counterexamples
   `husimiTree_const_100_not_tempered_linear_two_a_div` and
   `husimiTree_curieWeiss_exp_neg_fourteen_counterexample`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_11369`:
- `husimiChildCount`, `IsHusimiNode`, `HusimiNode`, `husimiRoot`, `husimiTree`,
  `husimiNeighborFinset`, `husimiNeighborFinset_def`, `instLocallyFiniteHusimiTree`,
  `degree_husimiTree`, `connected_husimiTree`, `isAcyclic_husimiTree`,
  `dist_depth_le_walk_length`, `exists_lca_walk_husimiTree`.
- `HusimiVertex`, `husimiHyperedge`, `husimiHypergraph`, `husimiParent`,
  `husimiHyperedge_injective`, `card_husimiHyperedge`, `incEdges_husimiHypergraph`,
  `isLocallyFinite_husimiHypergraph`, `hasFiniteEdges_husimiHypergraph`,
  `degree_husimiHypergraph_eq_two`, `husimiLineGraphEquiv`, `husimiLineGraphEquiv_def`,
  `husimiLineGraphEquiv_apply`, `husimiLineGraphEquiv_symm_apply`,
  `husimiHyperedge_husimiLineGraphEquiv`, `husimiLineGraphEquiv_eq_iff`,
  `instLocallyFiniteLineGraphHusimiHypergraph`, `lineGraph_degree_husimiHypergraph`.
- `preModLogOsc_exp_mul`, `husimi_preModDobrushinBound_eq`, `husimi_dobrushin_const_iff`.
- `curieWeissPotential`, `curieWeissPotential_def`, `curieWeissPotential_eq_sq_sub`,
  `curieWeissPotential_le_max`, `curieWeissPotential_const_true`, `min_le_curieWeissPotential`,
  `exists_curieWeissPotential_eq_min`, `curieWeissOscillation_eq`,
  `measurable_curieWeissPotential_cylinderEvents`.
- `hubDepths`, `strictMono_hubDepths`, `hasSparseHubs_husimiTree_repaired`,
  `exists_husimiTree_Aa25_not_hasSparseHubs`, `husimiTree_const_100_not_tempered_two_a_div`,
  `husimiTree_const_100_not_tempered_linear_two_a_div`,
  `husimiTree_curieWeiss_exp_neg_fourteen_counterexample`.

## Source correspondence

In `main.tex` (Section 3.1):
- `\label{Aa39}` and `\label{Aa1}`: `Papers.arxiv_2304_11369.preModLogOsc_exp_mul`.
- `\label{Aa2}`: `Papers.arxiv_2304_11369.husimi_preModDobrushinBound_eq`.
- `\label{Aa23}`: `Papers.arxiv_2304_11369.husimi_dobrushin_const_iff`.
- `\label{Aa25}`: `Papers.arxiv_2304_11369.hubDepths`,
  `Papers.arxiv_2304_11369.hasSparseHubs_husimiTree_repaired`,
  `Papers.arxiv_2304_11369.exists_husimiTree_Aa25_not_hasSparseHubs`.
- `\label{Aa26}`: `Papers.arxiv_2304_11369.husimiTree_const_100_not_tempered_two_a_div`.
- `\label{Aa28}`: `Papers.arxiv_2304_11369.curieWeissPotential`,
  `Papers.arxiv_2304_11369.curieWeissPotential_eq_sq_sub`,
  `Papers.arxiv_2304_11369.measurable_curieWeissPotential_cylinderEvents` (using
  `ProbabilityTheory.isingSpin`).
- `\label{Aa29}`: `Papers.arxiv_2304_11369.curieWeissPotential_le_max`,
  `Papers.arxiv_2304_11369.curieWeissPotential_const_true`,
  `Papers.arxiv_2304_11369.min_le_curieWeissPotential`,
  `Papers.arxiv_2304_11369.exists_curieWeissPotential_eq_min`,
  `Papers.arxiv_2304_11369.curieWeissOscillation_eq`.
- `(Aa30)`–`(Aa32)` (lines 982–995):
  `Papers.arxiv_2304_11369.husimiTree_const_100_not_tempered_linear_two_a_div`,
  `Papers.arxiv_2304_11369.husimiTree_curieWeiss_exp_neg_fourteen_counterexample`.

## Formalization Notes

Three mathematical discrepancies in Section 3.1 of `arXiv:2304.11369` (Errata 5a–5c in
`README.md#formalization-notes`) are documented and formally witnessed:

1. **Erratum 5a**: Condition `(Aa25)` fails to imply that the line graph
   `L(H)` lies in the sparse-hubs class `𝔾_-(φ)` because sibling hubs at level `m_s` have graph
   distance `2` whenever `n_{m_s - 1} ≥ 3` (since their common parent has at least two children).
   Even when `n_m = 2` on all non-hub levels, the bound `l_s ≥ φ(n_{m_s})` fails to control
   cousins at level `m_{s+1}`. The criterion is repaired in `hasSparseHubs_husimiTree_repaired` by
   requiring `n_m = 2` off hub levels and `l_s ≥ φ(n_{m_{s+1}})`, and the original claim is
   refuted by `exists_husimiTree_Aa25_not_hasSparseHubs`.
2. **Erratum 5b**: Using `(Aa26)` and Proposition `Ga2pn`, the paper claims that
   `L(H)` is `(log, 2a/(a-1))`-tempered for any `a > 1`. This omits the low-degree threshold
   contribution and is refuted by the constant sequence `n_m = 100`, `l_s = 1000 + s`, `a = 3`
   in `husimiTree_const_100_not_tempered_two_a_div`, where `L(H)` is `100`-regular so every
   animal average equals `log 100 > 3 = 2a/(a-1)`.
3. **Erratum 5c (`(Aa30)`–`(Aa32)`, lines 982–995)**: Under the quadratic condition
   `l_s ≥ [n_{m_s}]^2`, the paper claims `(g, 2a/(a-1))`-temperedness for `g(t) = t` (`t_k = a^k`,
   `a > 1`) and deduces Theorem `1tm`'s condition `(Gb2b)` for Curie–Weiss cliques whenever
   `K < 2 e^{-14}`. Both claims fail for constant degree sequences (even though `(Aa30)` holds):
   `husimiTree_const_100_not_tempered_linear_two_a_div` disproves linear
   `(g, 2a/(a-1))`-temperedness at `n_m = 100`, `a = 2`, and
   `husimiTree_curieWeiss_exp_neg_fourteen_counterexample` shows that at `n_m = 2 * 3^14` and
   `K = e^{-14} < 2 e^{-14}`, the exact Curie–Weiss oscillation `c = 3^14` yields
   `log (e^{2 K c} - 1) > 0`, violating `(Gb2b)` along every radius sequence `N` and every
   `a_bar ≥ 0`, `ε > 0`.
-/

@[expose] public section

open Hypergraph ProbabilityTheory MeasureTheory
open scoped Finset NNReal Hypergraph MeasureTheory

namespace Papers.arxiv_2304_11369

/-! ### Section 1: Overlapping cliques Husimi tree and hypergraph -/

section HusimiTree

/-- Number of children of a reverse-path node `u : List ℕ` in the Husimi tree with degree sequence
`n : ℕ → ℕ` (0-indexed: `n 0` is the root degree `n₁`, and `n d` is the degree `n_{d+1}` at depth
`d`). -/
def husimiChildCount (n : ℕ → ℕ) : List ℕ → ℕ
  | [] => n 0
  | _ :: u => n (u.length + 1) - 1

/-- Definitional unfolding of `husimiChildCount` at the root `[]`. -/
@[simp, grind =]
lemma husimiChildCount_nil (n : ℕ → ℕ) : husimiChildCount n [] = n 0 := rfl

/-- Definitional unfolding of `husimiChildCount` at a non-root node `i :: u`. -/
@[simp, grind =]
lemma husimiChildCount_cons (n : ℕ → ℕ) (i : ℕ) (u : List ℕ) :
    husimiChildCount n (i :: u) = n (u.length + 1) - 1 := rfl

/-- Predicate characterizing valid reverse-path addresses in the Husimi tree with degree sequence
`n`. -/
def IsHusimiNode (n : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | i :: u => IsHusimiNode n u ∧ i < husimiChildCount n u

/-- The empty list `[]` is always a valid Husimi tree node. -/
@[simp, grind =]
lemma isHusimiNode_nil (n : ℕ → ℕ) : IsHusimiNode n [] ↔ True := Iff.rfl

/-- Characterization of `IsHusimiNode` on a cons list `i :: u`. -/
@[simp, grind =]
lemma isHusimiNode_cons (n : ℕ → ℕ) (i : ℕ) (u : List ℕ) :
    IsHusimiNode n (i :: u) ↔ IsHusimiNode n u ∧ i < husimiChildCount n u := Iff.rfl

/-- Node type of the Husimi tree with degree sequence `n`, represented as valid reverse-path
addresses. -/
abbrev HusimiNode (n : ℕ → ℕ) := {u : List ℕ // IsHusimiNode n u}

/-- The root node `[]` of the Husimi tree with degree sequence `n`. -/
def husimiRoot (n : ℕ → ℕ) : HusimiNode n := ⟨[], trivial⟩

/-- Definitional unfolding of `husimiRoot`. -/
@[simp, grind =]
lemma husimiRoot_val (n : ℕ → ℕ) : (husimiRoot n).1 = [] := rfl

/-- The rooted tree `L(H)` associated with the overlapping-cliques Husimi hypergraph of degree
sequence `n`: two nodes are adjacent iff one is obtained from the other by prepending a single
child index. -/
def husimiTree (n : ℕ → ℕ) : SimpleGraph (HusimiNode n) where
  Adj u v := (∃ i, v.1 = i :: u.1) ∨ (∃ i, u.1 = i :: v.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, hi⟩ | ⟨_, hi⟩ <;>
      have hlen := congrArg List.length hi <;> simp at hlen⟩

/-- Definitional unfolding of adjacency in `husimiTree`. -/
lemma husimiTree_def (n : ℕ → ℕ) :
    (husimiTree n).Adj =
      fun u v : HusimiNode n ↦ (∃ i, v.1 = i :: u.1) ∨ (∃ i, u.1 = i :: v.1) := rfl

/-- Characterization of adjacency in `husimiTree`. -/
@[simp, grind =]
theorem husimiTree_adj {n : ℕ → ℕ} {u v : HusimiNode n} :
    (husimiTree n).Adj u v ↔ (∃ i, v.1 = i :: u.1) ∨ (∃ i, u.1 = i :: v.1) := Iff.rfl

/-- Explicit neighbor `Finset` of a node `u` in `husimiTree n`, consisting of its
children together with its parent (when `u` is non-root). -/
def husimiNeighborFinset (n : ℕ → ℕ) (u : HusimiNode n) : Finset (HusimiNode n) :=
  let children : Finset (HusimiNode n) :=
    (Finset.univ : Finset (Fin (husimiChildCount n u.1))).map
      ⟨fun i ↦ ⟨i.1 :: u.1, ⟨u.2, i.2⟩⟩, fun _ _ h ↦
        Fin.ext (List.cons.inj (congrArg Subtype.val h)).1⟩
  let parent : Finset (HusimiNode n) := match u with
    | ⟨[], _⟩ => ∅
    | ⟨_ :: v, hv⟩ => {⟨v, hv.1⟩}
  children.disjUnion parent (Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hw₁
    rcases u with ⟨_ | ⟨k, v⟩, _⟩
    · simp [parent] at hw₂
    · simp only [parent, Finset.mem_singleton] at hw₂
      have hlen := congrArg (fun x : HusimiNode n ↦ x.1.length) hw₂
      change (i.1 :: k :: v).length = v.length at hlen; simp at hlen; omega)

/-- Definitional unfolding of `husimiNeighborFinset`. -/
lemma husimiNeighborFinset_def (n : ℕ → ℕ) (u : HusimiNode n) :
    husimiNeighborFinset n u =
      let children : Finset (HusimiNode n) :=
        (Finset.univ : Finset (Fin (husimiChildCount n u.1))).map
          ⟨fun i ↦ ⟨i.1 :: u.1, ⟨u.2, i.2⟩⟩, fun _ _ h ↦
            Fin.ext (List.cons.inj (congrArg Subtype.val h)).1⟩
      let parent : Finset (HusimiNode n) := match u with
        | ⟨[], _⟩ => ∅
        | ⟨_ :: v, hv⟩ => {⟨v, hv.1⟩}
      children.disjUnion parent (Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hw₁
        rcases u with ⟨_ | ⟨k, v⟩, _⟩
        · simp [parent] at hw₂
        · simp only [parent, Finset.mem_singleton] at hw₂
          have hlen := congrArg (fun x : HusimiNode n ↦ x.1.length) hw₂
          change (i.1 :: k :: v).length = v.length at hlen; simp at hlen; omega) := rfl

/-- Membership in `husimiNeighborFinset` coincides with adjacency in `husimiTree`. -/
@[simp, grind =]
theorem mem_husimiNeighborFinset {n : ℕ → ℕ} {u v : HusimiNode n} :
    v ∈ husimiNeighborFinset n u ↔ (husimiTree n).Adj u v := by
  rcases u with ⟨u, hu⟩
  cases u with
  | nil =>
    simp only [husimiNeighborFinset, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_univ,
      true_and, Finset.notMem_empty, or_false, husimiTree_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ Or.inl ⟨i.1, congrArg Subtype.val hi.symm⟩, ?_⟩
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · have hi' : i < husimiChildCount n [] := by have hv := v.2; rw [hi] at hv; exact hv.2
      exact ⟨⟨i, hi'⟩, Subtype.ext hi.symm⟩
    · simp at hi
  | cons k w =>
    simp only [husimiNeighborFinset, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_univ,
      true_and, Finset.mem_singleton, husimiTree_adj]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact Or.inl ⟨i.1, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · have hi' : i < husimiChildCount n (k :: w) := by have hv := v.2; rw [hi] at hv; exact hv.2
        exact Or.inl ⟨⟨i, hi'⟩, Subtype.ext hi.symm⟩
      · exact Or.inr (Subtype.ext (List.cons.inj hi).2.symm)

/-- `husimiTree n` is locally finite for every degree sequence `n`. -/
scoped instance instLocallyFiniteHusimiTree (n : ℕ → ℕ) : (husimiTree n).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (husimiNeighborFinset n u) fun v ↦ by
    rw [SimpleGraph.mem_neighborSet, mem_husimiNeighborFinset]

/-- When `2 ≤ n d` for all `d`, every node `u` of `husimiTree n` has degree `n u.1.length`. -/
theorem degree_husimiTree {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (u : HusimiNode n) :
    (husimiTree n).degree u = n u.1.length := by
  have hnf : (husimiTree n).neighborFinset u = husimiNeighborFinset n u := by
    ext v; rw [SimpleGraph.mem_neighborFinset, mem_husimiNeighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
  rcases u with ⟨_ | ⟨k, v⟩, hu⟩
  · simp only [husimiNeighborFinset, Finset.card_disjUnion, Finset.card_map, Finset.card_empty,
      add_zero]
    rw [Finset.card_univ, Fintype.card_fin, husimiChildCount_nil, List.length_nil]
  · have h2 := hn (v.length + 1)
    simp only [husimiNeighborFinset, Finset.card_disjUnion, Finset.card_map, Finset.card_singleton,
      List.length_cons]
    rw [Finset.card_univ, Fintype.card_fin, husimiChildCount_cons]
    omega

/-- `husimiTree n` is connected for every degree sequence `n`. -/
theorem connected_husimiTree (n : ℕ → ℕ) : (husimiTree n).Connected := by
  have hroot : ∀ l : List ℕ, ∀ hl : IsHusimiNode n l,
      (husimiTree n).Reachable (husimiRoot n) ⟨l, hl⟩ := by
    intro l; induction l with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | cons k l ih =>
      intro hl
      exact (ih hl.1).trans (husimiTree_adj.mpr (Or.inl ⟨k, rfl⟩)).reachable
  exact @SimpleGraph.Connected.mk _ _
    (fun u v ↦ (hroot u.1 u.2).symm.trans (hroot v.1 v.2)) ⟨husimiRoot n⟩

/-- `husimiTree n` is acyclic (hence a tree) for every degree sequence `n`. -/
theorem isAcyclic_husimiTree (n : ℕ → ℕ) : (husimiTree n).IsAcyclic := by
  intro u c hc
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image c.support.toFinset
    (fun w : HusimiNode n ↦ w.1.length) ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  have hv_supp : v ∈ c.support := List.mem_toFinset.mp hv_mem
  let c' := c.rotate v hv_supp
  have hc' : c'.IsCycle := hc.rotate hv_supp
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  cases hc'_eq : c' with
  | nil => rw [hc'_eq] at hlen3; simp at hlen3
  | @cons _ w₁ _ h₁ q =>
    have hq_len : 2 ≤ q.length := by rw [hc'_eq] at hlen3; simp at hlen3; omega
    have hq_nd : q.support.Nodup := by
      have h := hc'.support_nodup; rw [hc'_eq] at h; simpa using h
    cases hqr_eq : q.reverse with
    | nil =>
      have h0 : q.reverse.length = 0 := by rw [hqr_eq]; rfl
      rw [SimpleGraph.Walk.length_reverse] at h0; omega
    | @cons _ w₂ _ h₂ r =>
      have hr_len : 1 ≤ r.length := by
        have := congrArg SimpleGraph.Walk.length hqr_eq; simp at this; omega
      have hw_ne : w₁ ≠ w₂ := by
        have h1 : q.reverse.support.Nodup := by
          rw [SimpleGraph.Walk.support_reverse]; exact List.nodup_reverse.mpr hq_nd
        rw [hqr_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at h1
        cases hr_eq : r with
        | nil => rw [hr_eq] at hr_len; simp at hr_len
        | @cons _ _ _ _ r' =>
          rw [hr_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at h1
          exact fun heq ↦ h1.2.1 (heq ▸ r'.end_mem_support)
      have hparent : ∀ w, w ∈ c'.support → (husimiTree n).Adj v w → ∃ i, v.1 = i :: w.1 := by
        intro w hw hadj
        have hle : w.1.length ≤ v.1.length := hv_max w
          (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff c v hv_supp).mp hw))
        rcases husimiTree_adj.mp hadj with ⟨_, hi⟩ | h
        · have := congrArg List.length hi; simp at this; omega
        · exact h
      have hw₁_c' : w₁ ∈ c'.support := by
        rw [hc'_eq, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support
      have hw₂_c' : w₂ ∈ c'.support := by
        have h2 : w₂ ∈ q.reverse.support := by
          rw [hqr_eq, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ r.start_mem_support
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
        rw [hc'_eq, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h2
      obtain ⟨_, hi⟩ := hparent w₁ hw₁_c' h₁
      obtain ⟨_, hj⟩ := hparent w₂ hw₂_c' h₂
      exact hw_ne (Subtype.ext (List.cons.inj (hi.symm.trans hj)).2)

/-- Depth difference lower bound: along any walk in `husimiTree n`, the node depth
changes by at most `1` per step. -/
theorem dist_depth_le_walk_length {n : ℕ → ℕ} {u v : HusimiNode n}
    (p : (husimiTree n).Walk u v) :
    u.1.length ≤ v.1.length + p.length ∧ v.1.length ≤ u.1.length + p.length := by
  induction p with
  | nil => simp
  | @cons a b _ hab _ ih =>
    rcases husimiTree_adj.mp hab with ⟨_, hi⟩ | ⟨_, hi⟩ <;>
      have := congrArg List.length hi <;> simp at this ⊢ <;> omega

private lemma eq_or_isSuffix_of_isSuffix_cons {α : Type*} {l t : List α} {a : α}
    (h : l <:+ a :: t) : l = a :: t ∨ l <:+ t := by
  obtain ⟨_ | ⟨_, p'⟩, hp⟩ := h
  · left; simpa using hp
  · right; exact ⟨p', (List.cons.inj hp).2⟩

/-- Lowest-common-ancestor walk-length lower bound: every walk `p : (husimiTree n).Walk u v`
passes through a common ancestor `w ∈ p.support` (a suffix of both `u.1` and `v.1`) satisfying
`(u.1.length - w.1.length) + (v.1.length - w.1.length) ≤ p.length`. -/
theorem exists_lca_walk_husimiTree {n : ℕ → ℕ} {u v : HusimiNode n}
    (p : (husimiTree n).Walk u v) :
    ∃ w ∈ p.support, w.1 <:+ u.1 ∧ w.1 <:+ v.1 ∧
      (u.1.length - w.1.length) + (v.1.length - w.1.length) ≤ p.length := by
  induction p with
  | nil =>
    exact ⟨_, SimpleGraph.Walk.start_mem_support _, List.suffix_refl _, List.suffix_refl _, by simp⟩
  | @cons a b c hab _ ih =>
    obtain ⟨w, hw_supp, hw_b, hw_c, hlen⟩ := ih
    have hwb := hw_b.length_le; have hwc := hw_c.length_le
    rcases husimiTree_adj.mp hab with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hblen : b.1.length = a.1.length + 1 := by rw [hi]; simp
      rcases eq_or_isSuffix_of_isSuffix_cons (hi ▸ hw_b) with hweq | hwa
      · have hwlen : w.1.length = a.1.length + 1 := by rw [hweq]; simp
        exact ⟨a, SimpleGraph.Walk.start_mem_support _, List.suffix_refl _,
          (List.suffix_cons i a.1).trans (hweq ▸ hw_c), by simp; omega⟩
      · exact ⟨w, by simp [hw_supp], hwa, hw_c, by simp; omega⟩
    · have halen : a.1.length = b.1.length + 1 := by rw [hi]; simp
      exact ⟨w, by simp [hw_supp], hw_b.trans (hi ▸ List.suffix_cons i b.1), hw_c, by simp; omega⟩

end HusimiTree

section HusimiHypergraph

/-- Vertex type of the overlapping-cliques Husimi hypergraph: all non-root nodes of
`husimiTree n`. -/
abbrev HusimiVertex (n : ℕ → ℕ) := {u : HusimiNode n // u.1 ≠ []}

/-- The clique hyperedge associated with node `u` of `husimiTree n`, consisting of `u`
itself (when `u` is non-root) together with all children `i :: u` of `u`. -/
def husimiHyperedge (n : ℕ → ℕ) (u : HusimiNode n) : Set (HusimiVertex n) :=
  {x | x.1 = u ∨ ∃ i, x.1.1 = i :: u.1}

/-- Definitional unfolding of `husimiHyperedge`. -/
lemma husimiHyperedge_def (n : ℕ → ℕ) (u : HusimiNode n) :
    husimiHyperedge n u = {x | x.1 = u ∨ ∃ i, x.1.1 = i :: u.1} := rfl

/-- Membership characterization for `husimiHyperedge`. -/
@[simp, grind =]
theorem mem_husimiHyperedge_iff {n : ℕ → ℕ} {u : HusimiNode n} {x : HusimiVertex n} :
    x ∈ husimiHyperedge n u ↔ x.1 = u ∨ ∃ i, x.1.1 = i :: u.1 := Iff.rfl

/-- The overlapping-cliques Husimi hypergraph with degree sequence `n`: vertex set `Set.univ` on
`HusimiVertex n` and hyperedge set `Set.range (husimiHyperedge n)`. -/
def husimiHypergraph (n : ℕ → ℕ) : Hypergraph (HusimiVertex n) where
  vertexSet := Set.univ
  edgeSet := Set.range (husimiHyperedge n)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `husimiHypergraph n` is `Set.univ`. -/
@[simp, grind =]
theorem husimiHypergraph_vertexSet (n : ℕ → ℕ) : V(husimiHypergraph n) = Set.univ := rfl

/-- The hyperedge set of `husimiHypergraph n` is `Set.range (husimiHyperedge n)`. -/
@[simp, grind =]
theorem husimiHypergraph_edgeSet (n : ℕ → ℕ) :
    E(husimiHypergraph n) = Set.range (husimiHyperedge n) := rfl

/-- The parent node of a vertex `x : HusimiVertex n` in `husimiTree n`. -/
def husimiParent {n : ℕ → ℕ} : HusimiVertex n → HusimiNode n
  | ⟨⟨[], _⟩, h⟩ => (h rfl).elim
  | ⟨⟨_ :: v, hv⟩, _⟩ => ⟨v, hv.1⟩

/-- The address of `x.1` is a single cons onto `husimiParent x`. -/
theorem husimiParent_spec {n : ℕ → ℕ} (x : HusimiVertex n) :
    ∃ i, x.1.1 = i :: (husimiParent x).1 := by
  rcases x with ⟨⟨_ | ⟨i, v⟩, hu⟩, hne⟩
  · exact (hne rfl).elim
  · exact ⟨i, rfl⟩

/-- The depth of `husimiParent x` is one less than the depth of `x.1`. -/
@[simp]
theorem length_husimiParent {n : ℕ → ℕ} (x : HusimiVertex n) :
    (husimiParent x).1.length + 1 = x.1.1.length := by
  obtain ⟨_, hi⟩ := husimiParent_spec x; rw [hi]; simp

private lemma husimiHyperedge_ne_of_nil_ne {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d)
    {u v : HusimiNode n} (hu : u.1 = []) (hv : v.1 ≠ []) :
    husimiHyperedge n u ≠ husimiHyperedge n v := by
  intro huv
  have h0 : 0 < husimiChildCount n u.1 := by rw [hu]; have := hn 0; simp; omega
  have h1 : 1 < husimiChildCount n u.1 := by rw [hu]; have := hn 0; simp; omega
  let x₀ : HusimiVertex n := ⟨⟨0 :: u.1, ⟨u.2, h0⟩⟩, by simp⟩
  let x₁ : HusimiVertex n := ⟨⟨1 :: u.1, ⟨u.2, h1⟩⟩, by simp⟩
  have hlen_v : 1 ≤ v.1.length := List.length_pos_iff.mpr hv
  have heq : ∀ x : HusimiVertex n, x.1.1.length = 1 → x ∈ husimiHyperedge n v → x.1 = v := by
    rintro x hxl (h | ⟨_, hi⟩)
    · exact h
    · have hlen := congrArg List.length hi
      simp only [hxl, List.length_cons] at hlen
      omega
  have h0eq := heq x₀ (by simp [x₀, hu]) (huv ▸ Or.inr ⟨0, rfl⟩)
  have h1eq := heq x₁ (by simp [x₁, hu]) (huv ▸ Or.inr ⟨1, rfl⟩)
  have := congrArg Subtype.val (h0eq.trans h1eq.symm)
  simp [x₀, x₁] at this

/-- When `2 ≤ n d` for all `d`, the indexing `husimiHyperedge n` of hyperedges by nodes of
`husimiTree n` is injective. -/
theorem husimiHyperedge_injective {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) :
    Function.Injective (husimiHyperedge n) := by
  intro u v huv
  by_cases hu : u.1 = []
  · by_cases hv : v.1 = []
    · exact Subtype.ext (hu.trans hv.symm)
    · exact (husimiHyperedge_ne_of_nil_ne hn hu hv huv).elim
  · by_cases hv : v.1 = []
    · exact (husimiHyperedge_ne_of_nil_ne hn hv hu huv.symm).elim
    · rcases (huv ▸ Or.inl rfl : (⟨u, hu⟩ : HusimiVertex n) ∈ husimiHyperedge n v) with h | ⟨_, hi⟩
      · exact h
      · rcases (huv.symm ▸ Or.inl rfl : (⟨v, hv⟩ : HusimiVertex n) ∈ husimiHyperedge n u) with
          h | ⟨_, hj⟩
        · exact h.symm
        · have h1 := congrArg List.length hi; have h2 := congrArg List.length hj
          simp at h1 h2; omega

private def husimiHyperedgeFinset (n : ℕ → ℕ) (u : HusimiNode n) : Finset (HusimiVertex n) :=
  let children : Finset (HusimiVertex n) :=
    (Finset.univ : Finset (Fin (husimiChildCount n u.1))).map
      ⟨fun i ↦ ⟨⟨i.1 :: u.1, ⟨u.2, i.2⟩⟩, by simp⟩, fun _ _ h ↦
        Fin.ext (List.cons.inj (congrArg (fun x : HusimiVertex n ↦ x.1.1) h)).1⟩
  let selfSet : Finset (HusimiVertex n) := match u with
    | ⟨[], _⟩ => ∅
    | ⟨k :: v, hv⟩ => {⟨⟨k :: v, hv⟩, List.cons_ne_nil k v⟩}
  children.disjUnion selfSet (by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx₁
    rcases u with ⟨_ | ⟨k, v⟩, hu⟩
    · simp [selfSet] at hx₂
    · simp only [selfSet, Finset.mem_singleton] at hx₂
      have hlen := congrArg (fun y : HusimiVertex n ↦ y.1.1.length) hx₂
      change (i.1 :: k :: v).length = (k :: v).length at hlen
      simp at hlen)

private lemma coe_husimiHyperedgeFinset (n : ℕ → ℕ) (u : HusimiNode n) :
    (husimiHyperedgeFinset n u : Set (HusimiVertex n)) = husimiHyperedge n u := by
  ext x
  rcases u with ⟨_ | ⟨k, v⟩, hu⟩
  · simp only [Finset.mem_coe, husimiHyperedgeFinset, Finset.mem_disjUnion, Finset.mem_map,
      Finset.mem_univ, true_and, Finset.notMem_empty, or_false, mem_husimiHyperedge_iff]
    constructor
    · rintro ⟨i, rfl⟩; exact Or.inr ⟨i.1, rfl⟩
    · rintro (h | ⟨i, hi⟩)
      · exact (x.2 (congrArg Subtype.val h)).elim
      · have hi' : i < husimiChildCount n [] := by have hx := x.1.2; rw [hi] at hx; exact hx.2
        exact ⟨⟨i, hi'⟩, Subtype.ext (Subtype.ext hi.symm)⟩
  · simp only [Finset.mem_coe, husimiHyperedgeFinset, Finset.mem_disjUnion, Finset.mem_map,
      Finset.mem_univ, true_and, Finset.mem_singleton, mem_husimiHyperedge_iff]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact Or.inr ⟨i.1, rfl⟩
      · exact Or.inl rfl
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inr (Subtype.ext h)
      · have hi' : i < husimiChildCount n (k :: v) := by
          have hx := x.1.2; rw [hi] at hx; exact hx.2
        exact Or.inl ⟨⟨i, hi'⟩, Subtype.ext (Subtype.ext hi.symm)⟩

/-- Every hyperedge `husimiHyperedge n u` is finite and, when `∀ d, 2 ≤ n d`, has exact
cardinality `n u.1.length`. -/
theorem card_husimiHyperedge {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (u : HusimiNode n) :
    (husimiHyperedge n u).Finite ∧ (husimiHyperedge n u).ncard = n u.1.length := by
  rw [← coe_husimiHyperedgeFinset n u]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  rcases u with ⟨_ | ⟨k, v⟩, hu⟩
  · simp only [husimiHyperedgeFinset, Finset.card_disjUnion, Finset.card_map, Finset.card_empty,
      add_zero]
    rw [Finset.card_univ, Fintype.card_fin, husimiChildCount_nil, List.length_nil]
  · have h2 := hn (v.length + 1)
    simp only [husimiHyperedgeFinset, Finset.card_disjUnion, Finset.card_map, Finset.card_singleton,
      List.length_cons]
    rw [Finset.card_univ, Fintype.card_fin, husimiChildCount_cons]
    omega

/-- The incident hyperedges at `x : HusimiVertex n` are precisely `husimiHyperedge n x.1` and
`husimiHyperedge n (husimiParent x)`. -/
theorem incEdges_husimiHypergraph (n : ℕ → ℕ) (x : HusimiVertex n) :
    (husimiHypergraph n).incEdges x =
      {husimiHyperedge n x.1, husimiHyperedge n (husimiParent x)} := by
  ext e
  simp only [mem_incEdges_iff, husimiHypergraph_edgeSet, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, rfl⟩, hx⟩
    rcases mem_husimiHyperedge_iff.mp hx with h | ⟨_, hi⟩
    · exact Or.inl (by rw [h])
    · obtain ⟨_, hj⟩ := husimiParent_spec x
      exact Or.inr (by rw [Subtype.ext (List.cons.inj (hi.symm.trans hj)).2])
  · rintro (rfl | rfl)
    · exact ⟨⟨x.1, rfl⟩, Or.inl rfl⟩
    · exact ⟨⟨husimiParent x, rfl⟩, Or.inr (husimiParent_spec x)⟩

/-- `husimiHypergraph n` is locally finite for every degree sequence `n`. -/
theorem isLocallyFinite_husimiHypergraph (n : ℕ → ℕ) :
    (husimiHypergraph n).IsLocallyFinite := fun x ↦ by
  rw [incEdges_husimiHypergraph]; exact Set.toFinite _

/-- Every hyperedge of `husimiHypergraph n` is finite for every degree sequence `n`. -/
theorem hasFiniteEdges_husimiHypergraph (n : ℕ → ℕ) :
    ∀ e ∈ E(husimiHypergraph n), e.Finite := by
  rintro _ ⟨u, rfl⟩; rw [← coe_husimiHyperedgeFinset n u]; exact Finset.finite_toSet _

/-- When `2 ≤ n d` for all `d`, every vertex of `husimiHypergraph n` belongs to
exactly `2` hyperedges (`husimiHyperedge n x.1` and `husimiHyperedge n (husimiParent x)`). -/
theorem degree_husimiHypergraph_eq_two {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (x : HusimiVertex n) :
    (husimiHypergraph n).degree x = 2 := by
  rw [degree_def, incEdges_husimiHypergraph]
  refine Set.ncard_pair fun heq ↦ ?_
  have h1 := congrArg (fun u : HusimiNode n ↦ u.1.length) (husimiHyperedge_injective hn heq)
  have h2 := length_husimiParent x
  omega

/-- Graph isomorphism `(husimiHypergraph n).lineGraph ≃g husimiTree n` when `∀ d, 2 ≤ n d`. -/
noncomputable def husimiLineGraphEquiv {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) :
    (husimiHypergraph n).lineGraph ≃g husimiTree n := by
  let e : HusimiNode n ≃ ↥E(husimiHypergraph n) :=
    Equiv.ofBijective (fun u ↦ ⟨husimiHyperedge n u, ⟨u, rfl⟩⟩)
      ⟨fun _ _ h ↦ husimiHyperedge_injective hn (congrArg Subtype.val h),
        fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
  let iso : husimiTree n ≃g (husimiHypergraph n).lineGraph :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        have he_val : ∀ w, (e w).1 = husimiHyperedge n w := fun _ ↦ rfl
        simp only [lineGraph_adj, husimiTree_adj]
        constructor
        · rintro ⟨hne, x, hxu, hxv⟩
          have huv : u ≠ v := fun h ↦ hne (congrArg e h)
          rw [he_val] at hxu hxv
          rcases mem_husimiHyperedge_iff.mp hxu with hu | ⟨i, hi⟩
          · rcases mem_husimiHyperedge_iff.mp hxv with hv | ⟨j, hj⟩
            · exact (huv (hu.symm.trans hv)).elim
            · exact Or.inr ⟨j, hu ▸ hj⟩
          · rcases mem_husimiHyperedge_iff.mp hxv with hv | ⟨j, hj⟩
            · exact Or.inl ⟨i, hv ▸ hi⟩
            · exact (huv (Subtype.ext (List.cons.inj (hi.symm.trans hj)).2)).elim
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · have huv : u ≠ v := fun h ↦ by
              have := congrArg (fun w : HusimiNode n ↦ w.1.length) h; rw [hi] at this; simp at this
            exact ⟨fun h ↦ huv (e.injective h), ⟨v, by rw [hi]; simp⟩,
              by rw [he_val]; exact Or.inr ⟨i, hi⟩, by rw [he_val]; exact Or.inl rfl⟩
          · have huv : u ≠ v := fun h ↦ by
              have := congrArg (fun w : HusimiNode n ↦ w.1.length) h; rw [hi] at this; simp at this
            exact ⟨fun h ↦ huv (e.injective h), ⟨u, by rw [hi]; simp⟩,
              by rw [he_val]; exact Or.inl rfl, by rw [he_val]; exact Or.inr ⟨i, hi⟩⟩ }
  exact iso.symm

/-- Underlying equivalence of `husimiLineGraphEquiv`. -/
lemma husimiLineGraphEquiv_def {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) :
    (husimiLineGraphEquiv hn).toEquiv =
      (Equiv.ofBijective (fun u : HusimiNode n ↦ ⟨husimiHyperedge n u, ⟨u, rfl⟩⟩)
        ⟨fun _ _ h ↦ husimiHyperedge_injective hn (congrArg Subtype.val h),
          fun e ↦ let ⟨u, hu⟩ := e.2; ⟨u, Subtype.ext hu⟩⟩).symm := rfl

/-- Evaluation of `husimiLineGraphEquiv` on the hyperedge indexed by `u`. -/
theorem husimiLineGraphEquiv_apply {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (u : HusimiNode n) :
    husimiLineGraphEquiv hn ⟨husimiHyperedge n u, ⟨u, rfl⟩⟩ = u :=
  (husimiLineGraphEquiv hn).apply_symm_apply u

/-- Evaluation of `(husimiLineGraphEquiv hn).symm` on a node `u : HusimiNode n`. -/
@[grind =]
theorem husimiLineGraphEquiv_symm_apply {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (u : HusimiNode n) :
    (husimiLineGraphEquiv hn).symm u = ⟨husimiHyperedge n u, ⟨u, rfl⟩⟩ := rfl

/-- For every hyperedge `e` of `husimiHypergraph n`, the hyperedge indexed by
`husimiLineGraphEquiv hn e` is `e.1`. -/
@[grind =]
theorem husimiHyperedge_husimiLineGraphEquiv {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d)
    (e : ↥E(husimiHypergraph n)) :
    husimiHyperedge n (husimiLineGraphEquiv hn e) = e.1 :=
  congrArg Subtype.val ((husimiLineGraphEquiv hn).symm_apply_apply e)

/-- Characterization of `husimiLineGraphEquiv hn e = u` in terms of `husimiHyperedge`. -/
theorem husimiLineGraphEquiv_eq_iff {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d)
    (e : ↥E(husimiHypergraph n)) (u : HusimiNode n) :
    husimiLineGraphEquiv hn e = u ↔ e.1 = husimiHyperedge n u :=
  ⟨fun h ↦ by rw [← h, husimiHyperedge_husimiLineGraphEquiv],
    fun h ↦ by
      have he : e = ⟨husimiHyperedge n u, ⟨u, rfl⟩⟩ := Subtype.ext h
      rw [he, husimiLineGraphEquiv_apply]⟩

/-- The line graph of `husimiHypergraph n` is locally finite for every degree sequence
`n`. -/
noncomputable scoped instance instLocallyFiniteLineGraphHusimiHypergraph (n : ℕ → ℕ) :
    (husimiHypergraph n).lineGraph.LocallyFinite := fun e ↦ by
  let H := husimiHypergraph n
  have hfin : (H.lineGraph.neighborSet e).Finite := by
    have hsub : H.lineGraph.neighborSet e ⊆ ⋃ x ∈ e.1, H.incEdgesSub x := fun f hf ↦ by
      obtain ⟨_, x, hxe, hxf⟩ := lineGraph_adj.mp (hf : H.lineGraph.Adj e f)
      exact Set.mem_iUnion₂.mpr ⟨x, hxe, hxf⟩
    refine ((hasFiniteEdges_husimiHypergraph n e.1 e.2).biUnion fun x _ ↦ ?_).subset hsub
    have heq : H.incEdgesSub x = Subtype.val ⁻¹' H.incEdges x := by
      ext f; simp [mem_incEdges_iff, f.2]
    rw [heq]; exact (isLocallyFinite_husimiHypergraph n x).preimage Subtype.val_injective.injOn
  exact hfin.fintype

/-- When `2 ≤ n d` for all `d`, the degree in `(husimiHypergraph n).lineGraph` of the hyperedge
indexed by `u` equals `n u.1.length`. -/
theorem lineGraph_degree_husimiHypergraph {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (u : HusimiNode n) :
    (husimiHypergraph n).lineGraph.degree ⟨husimiHyperedge n u, ⟨u, rfl⟩⟩ = n u.1.length := by
  let e : ↥E(husimiHypergraph n) := ⟨husimiHyperedge n u, ⟨u, rfl⟩⟩
  rw [← SimpleGraph.Iso.degree_eq (husimiLineGraphEquiv hn) e, husimiLineGraphEquiv_apply hn u,
    degree_husimiTree hn u]

end HusimiHypergraph

/-! ### Section 2: Dobrushin conditions `(Aa39)`, `(Aa1)`, `(Aa2)`, `(Aa23)` -/

section HusimiDobrushin

/-- Exponential pre-modification weights `(Aa39)` bounded by `exp (K * a)` and `exp (K * b)` have
exact logarithmic oscillation `(Aa1)` equal to `K * (b - a)`. -/
theorem preModLogOsc_exp_mul (K a b : ℝ) :
    preModLogOsc ⟨Real.exp (K * a), (Real.exp_pos _).le⟩
      ⟨Real.exp (K * b), (Real.exp_pos _).le⟩ = K * (b - a) := by
  change Real.log (Real.exp (K * b)) - Real.log (Real.exp (K * a)) = K * (b - a)
  rw [Real.log_exp, Real.log_exp]; ring

/-- **Dobrushin row-sum formula `(Aa2)` on the Husimi hypergraph**: when the logarithmic
oscillation of every hyperedge `husimiHyperedge n u` depends only on its depth as
`K * c u.1.length`, at every vertex `x` of depth `d + 1`,
`2 * preModDobrushinBound ... x = K * (c d * (n d - 1) + c (d + 1) * (n (d + 1) - 1))`. -/
theorem husimi_preModDobrushinBound_eq {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d)
    {m M : ↥E(husimiHypergraph n) → ℝ≥0} {K : ℝ} {c : ℕ → ℝ}
    (hosc : ∀ (e : ↥E(husimiHypergraph n)) (u : HusimiNode n),
      e.1 = husimiHyperedge n u → preModLogOsc (m e) (M e) = K * c u.1.length)
    (x : HusimiVertex n) {d : ℕ} (hd : x.1.1.length = d + 1) :
    2 * preModDobrushinBound (husimiHypergraph n)
        (isLocallyFinite_husimiHypergraph n)
        (hasFiniteEdges_husimiHypergraph n) m M x =
      K * (c d * ((n d : ℝ) - 1) + c (d + 1) * ((n (d + 1) : ℝ) - 1)) := by
  classical
  let H := husimiHypergraph n
  let hH := isLocallyFinite_husimiHypergraph n
  let hfin := hasFiniteEdges_husimiHypergraph n
  let p := husimiParent x
  let ep : ↥E(H) := ⟨husimiHyperedge n p, ⟨p, rfl⟩⟩
  let es : ↥E(H) := ⟨husimiHyperedge n x.1, ⟨x.1, rfl⟩⟩
  have hp_len : p.1.length = d := by
    have h1 : p.1.length + 1 = x.1.1.length := length_husimiParent x; omega
  have hne : ep ≠ es := fun h ↦ by
    have := congrArg (fun u : HusimiNode n ↦ u.1.length)
      (husimiHyperedge_injective hn (congrArg Subtype.val h))
    omega
  have hinc : H.incEdgesSubFinset hH x = {ep, es} := by
    ext e
    simp only [H.mem_incEdgesSubFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    have h1 : x ∈ e.1 ↔ e.1 ∈ H.incEdges x := ⟨fun hx ↦ ⟨e.2, hx⟩, fun h ↦ h.2⟩
    rw [h1, incEdges_husimiHypergraph n x, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (Subtype.ext h)) (fun h ↦ Or.inl (Subtype.ext h)),
      fun h ↦ h.elim (fun h ↦ Or.inr (congrArg Subtype.val h))
        (fun h ↦ Or.inl (congrArg Subtype.val h))⟩
  have hcard : ∀ (u : HusimiNode n) (e : ↥E(H)), e.1 = husimiHyperedge n u →
      (H.edgeVertexFinset hfin e).card = n u.1.length := fun u e he ↦ by
    rw [← Set.ncard_coe_finset, H.coe_edgeVertexFinset, he]
    exact (card_husimiHyperedge hn u).2
  rw [preModDobrushinBound_def]
  change 2 * ((1 / 2 : ℝ) * ∑ e ∈ H.incEdgesSubFinset hH x,
    ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e)) = _
  rw [hinc, Finset.sum_pair hne, hcard p ep rfl, hcard x.1 es rfl, hp_len, hd,
    show preModLogOsc (m ep) (M ep) = K * c d by simpa [hp_len] using hosc ep p rfl,
    show preModLogOsc (m es) (M es) = K * c (d + 1) by simpa [hd] using hosc es x.1 rfl]
  ring

/-- **Constant-sequence Dobrushin threshold `(Aa23)`**: when `n d = n₀ ≥ 2` and every hyperedge
has constant logarithmic oscillation `K * c₀` (`0 < c₀`), the uniform Dobrushin condition `< 1`
(equivalently `2 * preModDobrushinBound < 2`) holds if and only if
`K < 1 / (c₀ * ((n₀ : ℝ) - 1))`. -/
theorem husimi_dobrushin_const_iff {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {K c₀ : ℝ} (hc₀ : 0 < c₀)
    {m M : ↥E(husimiHypergraph (fun _ ↦ n₀)) → ℝ≥0}
    (hosc : ∀ e : ↥E(husimiHypergraph (fun _ ↦ n₀)), preModLogOsc (m e) (M e) = K * c₀) :
    (∃ θ < 1, ∀ x : HusimiVertex (fun _ ↦ n₀),
      preModDobrushinBound (husimiHypergraph (fun _ ↦ n₀))
        (isLocallyFinite_husimiHypergraph _)
        (hasFiniteEdges_husimiHypergraph _) m M x ≤ θ) ↔
      K < 1 / (c₀ * ((n₀ : ℝ) - 1)) := by
  have hval : ∀ x : HusimiVertex (fun _ ↦ n₀),
      preModDobrushinBound (husimiHypergraph (fun _ ↦ n₀))
        (isLocallyFinite_husimiHypergraph _)
        (hasFiniteEdges_husimiHypergraph _) m M x =
      K * (c₀ * ((n₀ : ℝ) - 1)) := fun x ↦ by
    have h2 := husimi_preModDobrushinBound_eq (n := fun _ ↦ n₀) (fun _ ↦ hn₀) (c := fun _ ↦ c₀)
      (fun e _ _ ↦ hosc e) x (d := (husimiParent x).1.length)
      (length_husimiParent x).symm
    linarith
  have hpos : 0 < c₀ * ((n₀ : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    exact mul_pos hc₀ (by linarith)
  let x₀ : HusimiVertex (fun _ ↦ n₀) := ⟨⟨[0], ⟨trivial, by simp; omega⟩⟩, by simp⟩
  rw [lt_div_iff₀ hpos]
  exact ⟨fun ⟨_, hθ, hle⟩ ↦ by linarith [hle x₀, hval x₀],
    fun hlt ↦ ⟨K * (c₀ * ((n₀ : ℝ) - 1)), hlt, fun x ↦ (hval x).le⟩⟩

end HusimiDobrushin

/-! ### Section 3: Curie–Weiss clique potential `(Aa28)` and exact oscillation `(Aa29)` -/

section CurieWeiss

/-- **Curie–Weiss clique potential `(Aa28)`**:
`φ_e(σ) = (1 / |e|) ∑_{{i, j} ⊆ e} σ_i σ_j` for Ising spins `σ : V → Bool`. -/
noncomputable def curieWeissPotential {V : Type*} (e : Finset V) (σ : V → Bool) : ℝ :=
  (1 / (e.card : ℝ)) * ∑ p ∈ e.powersetCard 2, ∏ i ∈ p, isingSpin (σ i)

/-- Definitional unfolding of `curieWeissPotential`. -/
lemma curieWeissPotential_def {V : Type*} (e : Finset V) (σ : V → Bool) :
    curieWeissPotential e σ =
      (1 / (e.card : ℝ)) * ∑ p ∈ e.powersetCard 2, ∏ i ∈ p, isingSpin (σ i) := rfl

private lemma two_mul_sum_powersetCard_two {V : Type*} (e : Finset V) (f : V → ℝ) :
    2 * ∑ p ∈ e.powersetCard 2, ∏ i ∈ p, f i = (∑ i ∈ e, f i) ^ 2 - ∑ i ∈ e, f i ^ 2 := by
  classical
  induction e using Finset.induction_on with
  | empty =>
    have h0 : (∅ : Finset V).powersetCard 2 = ∅ := by simp
    rw [h0]; simp
  | @insert a s ha ih =>
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]; intro p hp₁ hp₂
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp₂
      exact ha ((Finset.mem_powersetCard.mp hp₁).1 (Finset.mem_insert_self a q))
    have hinj : Set.InjOn (insert a) (s.powersetCard 1 : Set (Finset V)) := fun q₁ hq₁ q₂ hq₂ h ↦ by
      have h1 : a ∉ q₁ := fun hm ↦ ha ((Finset.mem_powersetCard.mp hq₁).1 hm)
      have h2 : a ∉ q₂ := fun hm ↦ ha ((Finset.mem_powersetCard.mp hq₂).1 hm)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun t ↦ t.erase a) h
    have hpair : ∑ q ∈ s.powersetCard 1, ∏ i ∈ insert a q, f i = f a * ∑ b ∈ s, f b := by
      rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hab : a ∉ ({b} : Finset V) := by
        simp only [Finset.mem_singleton]; exact fun h ↦ ha (h ▸ hb)
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.prod_insert hab, Finset.prod_singleton]
    rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj,
      Finset.sum_image hinj, hpair, mul_add, ih, Finset.sum_insert ha, Finset.sum_insert ha]
    ring

/-- **Square-magnetization identity** for `curieWeissPotential`:
`curieWeissPotential e σ = (1 / (2 * |e|)) * ((∑ i ∈ e, isingSpin (σ i)) ^ 2 - |e|)`. -/
theorem curieWeissPotential_eq_sq_sub {V : Type*} (e : Finset V) (σ : V → Bool) :
    curieWeissPotential e σ =
      (1 / (2 * (e.card : ℝ))) * ((∑ i ∈ e, isingSpin (σ i)) ^ 2 - (e.card : ℝ)) := by
  have h2 := two_mul_sum_powersetCard_two e (fun i ↦ isingSpin (σ i))
  simp only [isingSpin_sq, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  rw [curieWeissPotential_def]
  calc (1 / (e.card : ℝ)) * ∑ p ∈ e.powersetCard 2, ∏ i ∈ p, isingSpin (σ i)
      = (1 / (2 * (e.card : ℝ))) * (2 * ∑ p ∈ e.powersetCard 2, ∏ i ∈ p, isingSpin (σ i)) := by
        ring
    _ = (1 / (2 * (e.card : ℝ))) * ((∑ i ∈ e, isingSpin (σ i)) ^ 2 - (e.card : ℝ)) := by rw [h2]

/-- Upper bound in `(Aa29)`: on any nonempty clique `e`,
`curieWeissPotential e σ ≤ (|e| - 1) / 2`. -/
theorem curieWeissPotential_le_max {V : Type*} {e : Finset V} (he : e.Nonempty) (σ : V → Bool) :
    curieWeissPotential e σ ≤ ((e.card : ℝ) - 1) / 2 := by
  rw [curieWeissPotential_eq_sq_sub]
  have hpos : (0 : ℝ) < (e.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have habs : |∑ i ∈ e, isingSpin (σ i)| ≤ (e.card : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_isingSpin])
  have hsq : (∑ i ∈ e, isingSpin (σ i)) ^ 2 ≤ (e.card : ℝ) ^ 2 := by
    nlinarith [sq_abs (∑ i ∈ e, isingSpin (σ i)), abs_nonneg (∑ i ∈ e, isingSpin (σ i))]
  calc (1 / (2 * (e.card : ℝ))) * ((∑ i ∈ e, isingSpin (σ i)) ^ 2 - (e.card : ℝ))
      ≤ (1 / (2 * (e.card : ℝ))) * ((e.card : ℝ) ^ 2 - (e.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((e.card : ℝ) - 1) / 2 := by field_simp [hpos.ne']

/-- Attainment of the upper bound in `(Aa29)`: the all-`true` configuration achieves
`curieWeissPotential e (fun _ ↦ true) = (|e| - 1) / 2`. -/
theorem curieWeissPotential_const_true {V : Type*} {e : Finset V} (he : e.Nonempty) :
    curieWeissPotential e (fun _ ↦ true) = ((e.card : ℝ) - 1) / 2 := by
  have hpos : (0 : ℝ) < (e.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  rw [curieWeissPotential_eq_sq_sub]
  simp only [isingSpin_true, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp [hpos.ne']

private lemma magnetization_eq_int {V : Type*} (e : Finset V) (σ : V → Bool) :
    ∑ i ∈ e, isingSpin (σ i) =
      ((2 * ((e.filter fun i ↦ σ i = true).card : ℤ) - (e.card : ℤ) : ℤ) : ℝ) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not e (fun i ↦ σ i = true)
    (fun i ↦ isingSpin (σ i))
  have htrue : ∑ i ∈ e.filter (fun i ↦ σ i = true), isingSpin (σ i) =
      ((e.filter (fun i ↦ σ i = true)).card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ show isingSpin (σ i) = 1 by
      rw [(Finset.mem_filter.mp hi).2]; rfl]
    simp
  have hfalse : ∑ i ∈ e.filter (fun i ↦ ¬ σ i = true), isingSpin (σ i) =
      -((e.filter (fun i ↦ ¬ σ i = true)).card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ show isingSpin (σ i) = -1 by
      rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2]; rfl]
    simp
  have hcard : ((e.filter (fun i ↦ σ i = true)).card : ℝ) +
      ((e.filter (fun i ↦ ¬ σ i = true)).card : ℝ) = (e.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := e) (p := fun i ↦ σ i = true)
  rw [← hsplit, htrue, hfalse]; push_cast; linarith

/-- Lower bound in `(Aa29)`: on any nonempty clique `e`,
`-⌊|e| / 2⌋ / |e| ≤ curieWeissPotential e σ`. -/
theorem min_le_curieWeissPotential {V : Type*} {e : Finset V} (he : e.Nonempty) (σ : V → Bool) :
    -(((e.card / 2 : ℕ) : ℝ) / (e.card : ℝ)) ≤ curieWeissPotential e σ := by
  rw [curieWeissPotential_eq_sq_sub]
  have hpos : (0 : ℝ) < (e.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have h2pos : (0 : ℝ) < 2 * (e.card : ℝ) := by positivity
  rcases Nat.even_or_odd e.card with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdiv : e.card / 2 = m := by omega
    have hcard : (e.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : e.card = 2 * m)
    rw [hdiv]
    calc -((m : ℝ) / (e.card : ℝ))
        = (1 / (2 * (e.card : ℝ))) * (0 - (e.card : ℝ)) := by
          rw [one_div_mul_eq_div, ← neg_div, div_eq_div_iff hpos.ne' h2pos.ne', hcard]; ring
      _ ≤ (1 / (2 * (e.card : ℝ))) * ((∑ i ∈ e, isingSpin (σ i)) ^ 2 - (e.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (∑ i ∈ e, isingSpin (σ i))])
            (div_nonneg zero_le_one h2pos.le)
  · have hdiv : e.card / 2 = m := by omega
    have hcard : (e.card : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [hdiv]
    let z : ℤ := 2 * ((e.filter fun i ↦ σ i = true).card : ℤ) - (e.card : ℤ)
    have hz_ne : z ≠ 0 := by
      have : (e.card : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
      omega
    have hz_sq : (1 : ℤ) ≤ z ^ 2 := by
      rcases lt_or_gt_of_ne hz_ne with hlt | hgt <;> nlinarith
    have hsq : (1 : ℝ) ≤ (∑ i ∈ e, isingSpin (σ i)) ^ 2 := by
      rw [magnetization_eq_int e σ]
      simpa [z] using (Int.cast_le (R := ℝ)).mpr hz_sq
    calc -((m : ℝ) / (e.card : ℝ))
        = (1 / (2 * (e.card : ℝ))) * (1 - (e.card : ℝ)) := by
          rw [one_div_mul_eq_div, ← neg_div, div_eq_div_iff hpos.ne' h2pos.ne', hcard]; ring
      _ ≤ (1 / (2 * (e.card : ℝ))) * ((∑ i ∈ e, isingSpin (σ i)) ^ 2 - (e.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one h2pos.le)

/-- Attainment of the lower bound in `(Aa29)`: on every nonempty clique `e`, some configuration
`σ : V → Bool` achieves `curieWeissPotential e σ = -⌊|e| / 2⌋ / |e|`. -/
theorem exists_curieWeissPotential_eq_min {V : Type*} {e : Finset V} (he : e.Nonempty) :
    ∃ σ : V → Bool, curieWeissPotential e σ = -(((e.card / 2 : ℕ) : ℝ) / (e.card : ℝ)) := by
  classical
  have hpos : (0 : ℝ) < (e.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have h2pos : (0 : ℝ) < 2 * (e.card : ℝ) := by positivity
  obtain ⟨A, hAe, hAcard⟩ := Finset.exists_subset_card_eq (Nat.div_le_self e.card 2)
  refine ⟨fun i ↦ decide (i ∈ A), ?_⟩
  have hfilt : e.filter (fun i ↦ decide (i ∈ A) = true) = A := by
    ext i; simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hi ↦ ⟨hAe hi, hi⟩⟩
  rw [curieWeissPotential_eq_sq_sub, magnetization_eq_int, hfilt, hAcard]
  rcases Nat.even_or_odd e.card with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdiv : e.card / 2 = m := by omega
    have hZ : (e.card : ℤ) = 2 * (m : ℤ) := by exact_mod_cast (by omega : e.card = 2 * m)
    have hR : (e.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : e.card = 2 * m)
    rw [hdiv, hZ, sub_self, Int.cast_zero, zero_pow two_ne_zero, one_div_mul_eq_div, ← neg_div,
      div_eq_div_iff h2pos.ne' hpos.ne', hR]
    ring
  · have hdiv : e.card / 2 = m := by omega
    have hZ : (e.card : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    have hR : (e.card : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [hdiv, hZ, show (2 * (m : ℤ) - (2 * (m : ℤ) + 1) : ℤ) = -1 by omega, Int.cast_neg,
      Int.cast_one, one_div_mul_eq_div, ← neg_div, div_eq_div_iff h2pos.ne' hpos.ne', hR]
    ring

/-- **Exact oscillation formula `(Aa29)`**: the range `max φ_e - min φ_e` equals
`(|e| - 1) / 2 + (1 / |e|) * ⌊|e| / 2⌋` and is bounded above by `|e| / 2`. -/
theorem curieWeissOscillation_eq {V : Type*} {e : Finset V} (he : e.Nonempty) :
    (((e.card : ℝ) - 1) / 2) - (-(((e.card / 2 : ℕ) : ℝ) / (e.card : ℝ))) =
      ((e.card : ℝ) - 1) / 2 + (1 / (e.card : ℝ)) * ((e.card / 2 : ℕ) : ℝ) ∧
    ((e.card : ℝ) - 1) / 2 + (1 / (e.card : ℝ)) * ((e.card / 2 : ℕ) : ℝ) ≤ (e.card : ℝ) / 2 := by
  refine ⟨by ring, ?_⟩
  have hpos : (0 : ℝ) < (e.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have hhalf : (2 : ℝ) * ((e.card / 2 : ℕ) : ℝ) ≤ (e.card : ℝ) := by
    exact_mod_cast Nat.mul_div_le e.card 2
  have hfrac : (1 / (e.card : ℝ)) * ((e.card / 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hpos]; linarith
  linarith

/-- `curieWeissPotential e` is measurable with respect to `cylinderEvents (e : Set V)`. -/
theorem measurable_curieWeissPotential_cylinderEvents {V : Type*} (e : Finset V) :
    Measurable[MeasureTheory.cylinderEvents (X := fun _ : V ↦ Bool) (e : Set V), inferInstance]
      (curieWeissPotential e) := by
  unfold curieWeissPotential
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun p hp ↦
    Finset.measurable_fun_prod _ fun i hi ↦ ?_) _
  have hie : i ∈ (e : Set V) := (Finset.mem_powersetCard.mp hp).1 hi
  exact (measurable_of_countable isingSpin).comp (Measurable.of_comap_le (le_iSup₂
    (f := fun (j : V) (_ : j ∈ (e : Set V)) ↦
      MeasurableSpace.comap (fun σ : V → Bool ↦ σ j) inferInstance) i hie))

end CurieWeiss

/-! ### Section 4: Repaired sparse-hubs theorem and Section 3.1 errata witnesses -/

section SparseHubsAndErrata

/-- Cumulative hub depths `m_s` (0-indexed: `hubDepths l 0 = 0`,
`hubDepths l (s + 1) = hubDepths l s + l s`). -/
def hubDepths (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => hubDepths l s + l s

/-- `hubDepths l 0 = 0`. -/
@[simp, grind =]
lemma hubDepths_zero (l : ℕ → ℕ) : hubDepths l 0 = 0 := rfl

/-- `hubDepths l (s + 1) = hubDepths l s + l s`. -/
@[simp, grind =]
lemma hubDepths_succ (l : ℕ → ℕ) (s : ℕ) : hubDepths l (s + 1) = hubDepths l s + l s := rfl

/-- When `1 ≤ l s` for all `s`, `hubDepths l` is strictly increasing. -/
theorem strictMono_hubDepths {l : ℕ → ℕ} (hl : ∀ s, 1 ≤ l s) : StrictMono (hubDepths l) :=
  strictMono_nat_of_lt_succ fun s ↦ by have := hl s; simp only [hubDepths_succ]; omega

private lemma eq_of_isSuffix_of_length_eq {α : Type*} {l₁ l₂ : List α}
    (hsuf : l₁ <:+ l₂) (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  obtain ⟨p, hp⟩ := hsuf
  have hplen : p.length = 0 := by have := congrArg List.length hp; simp at this; omega
  rw [List.length_eq_zero_iff.mp hplen] at hp
  simpa using hp

private lemma exists_branching_ancestor {n : ℕ → ℕ} :
    ∀ {l₁ l₂ : List ℕ}, IsHusimiNode n l₁ → IsHusimiNode n l₂ →
      l₁.length = l₂.length → l₁ ≠ l₂ →
      ∃ z : List ℕ, IsHusimiNode n z ∧ z <:+ l₁ ∧ z <:+ l₂ ∧
        z.length < l₁.length ∧ 2 ≤ husimiChildCount n z ∧
        ∀ w : List ℕ, w <:+ l₁ → w <:+ l₂ → w.length ≤ z.length
  | [], [], _, _, _, hne => (hne rfl).elim
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | i :: t₁, j :: t₂, h₁, h₂, hlen, hne => by
    have htlen : t₁.length = t₂.length := by simpa using hlen
    by_cases ht : t₁ = t₂
    · subst ht
      have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
      refine ⟨t₁, h₁.1, List.suffix_cons i t₁, List.suffix_cons j t₁, by simp,
        by have := h₁.2; have := h₂.2; omega, fun w hw₁ hw₂ ↦ ?_⟩
      rcases eq_or_isSuffix_of_isSuffix_cons hw₁ with rfl | hwt
      · exact (hij (List.cons.inj (eq_of_isSuffix_of_length_eq hw₂ (by simp))).1).elim
      · exact hwt.length_le
    · obtain ⟨z, hz, hz₁, hz₂, hzlen, hchild, hmax⟩ :=
        exists_branching_ancestor h₁.1 h₂.1 htlen ht
      refine ⟨z, hz, hz₁.trans (List.suffix_cons i t₁), hz₂.trans (List.suffix_cons j t₂),
        by simp; omega, hchild, fun w hw₁ hw₂ ↦ hmax w ?_ ?_⟩
      · rcases eq_or_isSuffix_of_isSuffix_cons hw₁ with rfl | hwt
        · exact (ht (List.cons.inj (eq_of_isSuffix_of_length_eq hw₂ hlen)).2).elim
        · exact hwt
      · rcases eq_or_isSuffix_of_isSuffix_cons hw₂ with rfl | hwt
        · exact (ht (List.cons.inj (eq_of_isSuffix_of_length_eq hw₁ hlen.symm)).2.symm).elim
        · exact hwt

/-- **Repaired sparse-hubs theorem for Husimi trees**: if `2 ≤ n d` for all `d`, `1 ≤ l s` for
all `s`, `n` takes value `2` off the hub depths `hubDepths l`, and
`φ (n (hubDepths l (s + 1))) ≤ l s` for monotone `φ`, then `husimiTree n` satisfies
`SimpleGraph.HasSparseHubs φ 3`. -/
theorem hasSparseHubs_husimiTree_repaired {n l : ℕ → ℕ} {φ : ℕ → ℝ}
    (hn : ∀ d, 2 ≤ n d) (hl : ∀ s, 1 ≤ l s)
    (hnonhub : ∀ d, d ∉ Set.range (hubDepths l) → n d = 2)
    (hmono_φ : Monotone φ)
    (hgap : ∀ s, φ (n (hubDepths l (s + 1))) ≤ (l s : ℝ)) :
    (husimiTree n).HasSparseHubs φ 3 := by
  have hsm := strictMono_hubDepths hl
  have hdiff_bound : ∀ {a b : ℕ} {u v : HusimiNode n} (p : (husimiTree n).Walk u v),
      hubDepths l a = u.1.length → hubDepths l b = v.1.length → a < b →
      φ (min (n (hubDepths l a)) (n (hubDepths l b))) ≤ (p.length : ℝ) := by
    intro a b u v p ha hb hab
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hdiff := (dist_depth_le_walk_length p).2
    have hlas : hubDepths l a ≤ hubDepths l s := hsm.monotone (by omega)
    have hls : l s ≤ p.length := by rw [← ha, ← hb, hubDepths_succ] at hdiff; omega
    exact (hmono_φ (min_le_right _ _)).trans ((hgap s).trans (by exact_mod_cast hls))
  intro u v huv hmin p
  rw [degree_husimiTree hn u, degree_husimiTree hn v] at hmin ⊢
  have hmem : ∀ w : HusimiNode n, 3 ≤ n w.1.length → w.1.length ∈ Set.range (hubDepths l) := by
    intro w hw; by_contra h; have := hnonhub w.1.length h; omega
  obtain ⟨a, ha⟩ := hmem u (le_trans hmin (min_le_left _ _))
  obtain ⟨b, hb⟩ := hmem v (le_trans hmin (min_le_right _ _))
  rw [← ha, ← hb]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hdiff_bound p ha hb hab
  · rw [min_self]
    cases a with
    | zero =>
      exact (huv (Subtype.ext ((List.eq_nil_of_length_eq_zero (by simpa using ha.symm)).trans
        (List.eq_nil_of_length_eq_zero (by simpa using hb.symm)).symm))).elim
    | succ s =>
      obtain ⟨w, _, hwu, hwv, hwalk⟩ := exists_lca_walk_husimiTree p
      obtain ⟨z, _, _, _, hz_lt, hz_child, hz_max⟩ :=
        exists_branching_ancestor u.2 v.2 (ha.symm.trans hb) (fun h ↦ huv (Subtype.ext h))
      have hz_hub : z.length ∈ Set.range (hubDepths l) := by
        cases z with
        | nil => exact ⟨0, rfl⟩
        | cons k t =>
          by_contra hnot
          have h2 := hnonhub (k :: t).length hnot
          simp only [husimiChildCount_cons, List.length_cons] at hz_child h2; omega
      obtain ⟨c, hc⟩ := hz_hub
      have hcs : c ≤ s :=
        Nat.lt_succ_iff.mp (hsm.lt_iff_lt.mp (by rw [hc, ha]; exact hz_lt))
      have hw_le_s : w.1.length ≤ hubDepths l s :=
        (hz_max w.1 hwu hwv).trans (hc.symm ▸ hsm.monotone hcs)
      have hls : l s ≤ p.length := by rw [← ha, ← hb, hubDepths_succ] at hwalk; omega
      exact (hgap s).trans (by exact_mod_cast hls)
  · rw [min_comm]
    simpa [SimpleGraph.Walk.length_reverse] using hdiff_bound p.reverse hb ha hba

private lemma isHusimiNode_replicate_zero {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) :
    ∀ k : ℕ, IsHusimiNode n (List.replicate k 0)
  | 0 => trivial
  | k + 1 => by
    refine ⟨isHusimiNode_replicate_zero hn k, ?_⟩
    cases k with
    | zero => have := hn 0; simp only [List.replicate_zero, husimiChildCount_nil]; omega
    | succ k' =>
      have := hn (k' + 1)
      simp only [List.replicate_succ, husimiChildCount_cons, List.length_replicate]; omega

private def aa25L (s : ℕ) : ℕ := 2 * (s + 4) ^ 2

private lemma two_le_aa25L (s : ℕ) : 2 ≤ aa25L s := by
  simp only [aa25L, sq]
  have h1 : 4 ≤ s + 4 := by omega
  have h : 4 * 4 ≤ (s + 4) * (s + 4) := Nat.mul_le_mul h1 h1
  omega

private lemma one_le_aa25L (s : ℕ) : 1 ≤ aa25L s := le_trans (by decide) (two_le_aa25L s)

private noncomputable def aa25N (d : ℕ) : ℕ := by
  classical exact if h : ∃ s, d = hubDepths aa25L s then 2 ^ (Classical.choose h + 4) else 3

private lemma aa25N_hub (s : ℕ) : aa25N (hubDepths aa25L s) = 2 ^ (s + 4) := by
  classical
  have h : ∃ t, hubDepths aa25L s = hubDepths aa25L t := ⟨s, rfl⟩
  have hc : Classical.choose h = s :=
    (strictMono_hubDepths one_le_aa25L).injective (Classical.choose_spec h).symm
  simp only [aa25N, h, ↓reduceDIte, hc]

private lemma aa25N_not_hub {d : ℕ} (hd : d ∉ Set.range (hubDepths aa25L)) : aa25N d = 3 := by
  classical
  have h : ¬ ∃ s, d = hubDepths aa25L s := fun ⟨s, hs⟩ ↦ hd ⟨s, hs.symm⟩
  simp only [aa25N, h, ↓reduceDIte]

private lemma two_le_aa25N (d : ℕ) : 2 ≤ aa25N d := by
  classical
  by_cases h : ∃ s, d = hubDepths aa25L s
  · simp only [aa25N, h, ↓reduceDIte]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ Classical.choose h + 4)
    omega
  · simp only [aa25N, h, ↓reduceDIte]; omega

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have hlt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have := Real.log_lt_log (by norm_num) hlt
  rw [Real.log_exp] at this; exact this.le

/-- **Erratum 5a counterexample**: there exist explicit sequences `n, l : ℕ → ℕ` satisfying all
conditions of `(Aa25)` in `arXiv:2304.11369`, yet `husimiTree n` fails to belong to
`SimpleGraph.HasSparseHubs (fun k ↦ (Real.log k) ^ 2) n₀` for every threshold `n₀ : ℕ`. -/
theorem exists_husimiTree_Aa25_not_hasSparseHubs :
    ∃ n l : ℕ → ℕ,
      (∀ d, 2 ≤ n d) ∧
      StrictMono l ∧
      (∀ s j, 1 ≤ j → j < l s → n (hubDepths l s + j) ≤ n (hubDepths l s)) ∧
      (∀ s, (Real.log (n (hubDepths l s))) ^ 2 ≤ (l s : ℝ)) ∧
      ∀ n₀ : ℕ, ¬ (husimiTree n).HasSparseHubs (fun k ↦ (Real.log k) ^ 2) n₀ := by
  have hsm := strictMono_hubDepths one_le_aa25L
  have hnot_between : ∀ s j, 1 ≤ j → j < aa25L s →
      hubDepths aa25L s + j ∉ Set.range (hubDepths aa25L) := by
    rintro s j hj1 hjlt ⟨t, ht⟩
    rcases le_or_gt t s with hts | hst
    · have := hsm.monotone hts; omega
    · have h1 := hsm.monotone (Nat.succ_le_of_lt hst); simp only [hubDepths_succ] at h1; omega
  refine ⟨aa25N, aa25L, two_le_aa25N, fun a b hab ↦ by simp only [aa25L]; nlinarith, ?_, ?_, ?_⟩
  · intro s j hj1 hjlt
    rw [aa25N_not_hub (hnot_between s j hj1 hjlt), aa25N_hub s]
    have h16 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ s + 4)
    omega
  · intro s
    rw [aa25N_hub s, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hnn : 0 ≤ ((s + 4 : ℕ) : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have hle : ((s + 4 : ℕ) : ℝ) * Real.log 2 ≤ ((s + 4 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) log_two_le_one
    have hl_eq : (aa25L s : ℝ) = 2 * ((s + 4 : ℕ) : ℝ) ^ 2 := by simp [aa25L]
    rw [hl_eq]; nlinarith
  · intro n₀ hsparse
    let s := n₀; let D := hubDepths aa25L (s + 1)
    have hls : 2 ≤ aa25L s := two_le_aa25L s
    have hD1_eq : D - 1 = hubDepths aa25L s + (aa25L s - 1) := by
      change hubDepths aa25L s + aa25L s - 1 = _; omega
    have hD1_not : D - 1 ∉ Set.range (hubDepths aa25L) :=
      hD1_eq ▸ hnot_between s (aa25L s - 1) (by omega) (by omega)
    let p : HusimiNode aa25N :=
      ⟨List.replicate (D - 1) 0, isHusimiNode_replicate_zero two_le_aa25N (D - 1)⟩
    have hp_child : husimiChildCount aa25N p.1 = 2 := by
      obtain ⟨k, hk⟩ : ∃ k, D - 1 = k + 1 := ⟨D - 2, by omega⟩
      have hp_eq : p.1 = 0 :: List.replicate k 0 := by
        change List.replicate (D - 1) 0 = _; rw [hk, List.replicate_succ]
      rw [hp_eq, husimiChildCount_cons, List.length_replicate, ← hk, aa25N_not_hub hD1_not]
    let u : HusimiNode aa25N := ⟨0 :: p.1, ⟨p.2, by omega⟩⟩
    let v : HusimiNode aa25N := ⟨1 :: p.1, ⟨p.2, by omega⟩⟩
    have huv : u ≠ v := fun h ↦ by
      have := congrArg (fun w : HusimiNode aa25N ↦ w.1) h; simp [u, v] at this
    have hdegu : (husimiTree aa25N).degree u = 2 ^ (s + 5) := by
      rw [degree_husimiTree two_le_aa25N u, show u.1.length = D by simp [u, p]; omega]
      simpa [D, Nat.add_assoc] using aa25N_hub (s + 1)
    have hdegv : (husimiTree aa25N).degree v = 2 ^ (s + 5) := by
      rw [degree_husimiTree two_le_aa25N v, show v.1.length = D by simp [v, p]; omega]
      simpa [D, Nat.add_assoc] using aa25N_hub (s + 1)
    have hn0_le : n₀ ≤ min ((husimiTree aa25N).degree u) ((husimiTree aa25N).degree v) := by
      rw [hdegu, hdegv, min_self]; have := Nat.lt_two_pow_self (n := s + 5); omega
    let w : (husimiTree aa25N).Walk u v :=
      SimpleGraph.Walk.cons (husimiTree_adj.mpr (Or.inr ⟨0, rfl⟩))
        (SimpleGraph.Walk.cons (husimiTree_adj.mpr (Or.inl ⟨1, rfl⟩)) SimpleGraph.Walk.nil)
    have hbound := hsparse u v huv hn0_le w
    rw [hdegu, hdegv, min_self, show (w.length : ℝ) = 2 by simp [w]] at hbound
    have hexp2 : Real.exp 2 < ((2 ^ (s + 5) : ℕ) : ℝ) := by
      have hsq : Real.exp 2 < 9 := by
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
      have h32_nat : 32 ≤ 2 ^ (s + 5) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ s + 5)
      have h32 : (32 : ℝ) ≤ ((2 ^ (s + 5) : ℕ) : ℝ) := by exact_mod_cast h32_nat
      linarith
    have hlog_gt : (2 : ℝ) < Real.log ((2 ^ (s + 5) : ℕ) : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 2) hexp2; rwa [Real.log_exp] at this
    nlinarith

private def husimiRay {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (k : ℕ) : HusimiNode n :=
  ⟨List.replicate k 0, isHusimiNode_replicate_zero hn k⟩

private def husimiRayWalk {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) :
    ∀ k : ℕ, (husimiTree n).Walk (husimiRay hn 0) (husimiRay hn k)
  | 0 => SimpleGraph.Walk.nil
  | k + 1 => (husimiRayWalk hn k).concat (husimiTree_adj.mpr (Or.inl ⟨0, rfl⟩))

private lemma length_husimiRayWalk {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (k : ℕ) :
    (husimiRayWalk hn k).length = k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [husimiRayWalk, ih]

private lemma mem_support_husimiRayWalk_iff {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (k : ℕ)
    (v : HusimiNode n) :
    v ∈ (husimiRayWalk hn k).support ↔ ∃ m ≤ k, v = husimiRay hn m := by
  induction k with
  | zero =>
    simp only [husimiRayWalk, SimpleGraph.Walk.support_nil, List.mem_singleton, Nat.le_zero]
    exact ⟨fun h ↦ ⟨0, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm ▸ h⟩
  | succ k ih =>
    rw [husimiRayWalk, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.support_append]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.mem_append, List.mem_singleton, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨m, hm, rfl⟩ | rfl)
      · exact ⟨m, by omega, rfl⟩
      · exact ⟨k + 1, le_rfl, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · exact Or.inl ⟨m, by omega, rfl⟩
      · exact Or.inr (heq ▸ rfl)

private lemma isPath_husimiRayWalk {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (k : ℕ) :
    (husimiRayWalk hn k).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  induction k with
  | zero => simp [husimiRayWalk]
  | succ k ih =>
    rw [husimiRayWalk, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.support_append]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
    rw [List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun v hv w hw hvw ↦ ?_⟩
    rw [List.mem_singleton] at hw; subst hw; subst hvw
    obtain ⟨m, hm, heq⟩ := (mem_support_husimiRayWalk_iff hn k _).mp hv
    have := congrArg (fun x : HusimiNode n ↦ x.1.length) heq
    simp [husimiRay] at this; omega

private lemma husimiRayWalk_mem_ballSimplePaths {n : ℕ → ℕ} (hn : ∀ d, 2 ≤ n d) (r : ℕ) :
    (⟨husimiRay hn r, husimiRayWalk hn r⟩ : Σ y, (husimiTree n).Walk (husimiRay hn 0) y) ∈
      (husimiTree n).ballSimplePaths (husimiRay hn 0) r := by
  refine ⟨isPath_husimiRayWalk hn r, (length_husimiRayWalk hn r).ge, fun v hv ↦ ?_⟩
  obtain ⟨m, hm, rfl⟩ := (mem_support_husimiRayWalk_iff hn r v).mp hv
  rw [SimpleGraph.mem_metricBall_iff]
  exact (husimiRayWalk hn m).edist_le.trans (by rw [length_husimiRayWalk hn m]; exact_mod_cast hm)

private lemma not_isTempered_husimiTree_const {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {g : ℕ → ℝ} {a_bar : ℝ}
    (hgt : a_bar < g n₀) :
    ¬ (husimiTree (fun _ ↦ n₀)).IsTempered g a_bar := by
  have hn : ∀ d, 2 ≤ (fun _ : ℕ ↦ n₀) d := fun _ ↦ hn₀
  intro htemp
  obtain ⟨N, hN⟩ := htemp (husimiRay hn 0)
  let r := N 0; let p := husimiRayWalk hn r
  let A : Set (HusimiNode (fun _ ↦ n₀)) := {v | v ∈ p.support}
  have hA_avg := hN.2.2 0 A
    ((husimiTree (fun _ ↦ n₀)).support_mem_animalFamily_of_mem_ballSimplePaths
      (husimiRayWalk_mem_ballSimplePaths hn r))
  have hA_anim := SimpleGraph.isAnimal_walk_support p
  have hA_fin := hA_anim.finite
  have hA_pos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.mpr hA_anim.pos_ncard
  have havg_eq : (husimiTree (fun _ ↦ n₀)).animalAvg g A = g n₀ := by
    rw [SimpleGraph.animalAvg_eq_div_sum _ _ hA_fin]
    have hsum : ∑ v ∈ hA_fin.toFinset, g ((husimiTree (fun _ ↦ n₀)).degree v) =
        (A.ncard : ℝ) * g n₀ := by
      have hc : ∑ v ∈ hA_fin.toFinset, g ((husimiTree (fun _ ↦ n₀)).degree v) =
          ∑ _v ∈ hA_fin.toFinset, g n₀ :=
        Finset.sum_congr rfl fun v _ ↦ by rw [degree_husimiTree hn v]
      rw [hc, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, hA_fin.coe_toFinset]
    rw [hsum, mul_div_cancel_left₀ _ hA_pos.ne']
  linarith

/-- **Erratum 5b counterexample**: for the constant degree sequence `n d = 100` and step sequence
`l s = 1000 + s`, all conditions of `(Aa25)` hold, yet for `a = 3 > 1` the Husimi tree is NOT
`(Real.log, 2 * 3 / (3 - 1))`-tempered (every animal has degree average `Real.log 100 > 3`). -/
theorem husimiTree_const_100_not_tempered_two_a_div :
    let n : ℕ → ℕ := fun _ ↦ 100
    let l : ℕ → ℕ := fun s ↦ 1000 + s
    (∀ d, 2 ≤ n d) ∧
    StrictMono l ∧
    (∀ s j, 1 ≤ j → j < l s → n (hubDepths l s + j) ≤ n (hubDepths l s)) ∧
    (∀ s, (Real.log (n (hubDepths l s))) ^ 2 ≤ (l s : ℝ)) ∧
    ¬ (husimiTree n).IsTempered (fun k ↦ Real.log k) (2 * (3 : ℝ) / (3 - 1)) := by
  intro n l
  refine ⟨fun _ ↦ by decide, fun _ _ hab ↦ by simp only [l]; omega, fun _ _ _ _ ↦ le_rfl, ?_, ?_⟩
  · intro s
    have h100 : Real.log (100 : ℝ) ≤ 7 := calc
      Real.log (100 : ℝ) ≤ Real.log ((2 : ℝ) ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 7 := by linarith [log_two_le_one]
    have hnn : 0 ≤ Real.log (100 : ℝ) := Real.log_nonneg (by norm_num)
    have hls : (1000 : ℝ) ≤ (l s : ℝ) := by simp only [l]; push_cast; linarith
    simpa [n] using (show (Real.log (100 : ℝ)) ^ 2 ≤ 49 by nlinarith).trans (by linarith)
  · refine not_isTempered_husimiTree_const (by decide) ?_
    have hexp3 : Real.exp 3 < 100 := by
      rw [show Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, sq_nonneg (Real.exp 1)]
    have hlog_gt : (3 : ℝ) < Real.log ((100 : ℕ) : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 3) (by simpa using hexp3)
      rwa [Real.log_exp] at this
    rw [show (2 * (3 : ℝ) / (3 - 1) : ℝ) = 3 by norm_num]; exact hlog_gt

/-- **Erratum 5c counterexample (linear temperedness under `(Aa30)`)**: for the constant degree
sequence `n d = 100` and step sequence `l s = 10000 + s`, all conditions of `(Aa30)` hold
(including `(n (hubDepths l s) : ℝ) ^ 2 ≤ l s`), yet for `a = 2 > 1` the Husimi tree is NOT
`(fun k : ℕ ↦ (k : ℝ), 2 * 2 / (2 - 1))`-tempered (every animal has degree average `100 > 4`). -/
theorem husimiTree_const_100_not_tempered_linear_two_a_div :
    let n : ℕ → ℕ := fun _ ↦ 100
    let l : ℕ → ℕ := fun s ↦ 10000 + s
    (∀ d, 2 ≤ n d) ∧ StrictMono l ∧
    (∀ s j, 1 ≤ j → j < l s → n (hubDepths l s + j) ≤ n (hubDepths l s)) ∧
    (∀ s, (n (hubDepths l s) : ℝ) ^ 2 ≤ (l s : ℝ)) ∧
    ¬ (husimiTree n).IsTempered (fun k : ℕ ↦ (k : ℝ)) (2 * (2 : ℝ) / (2 - 1)) := by
  intro n l
  refine ⟨fun _ ↦ by decide, fun _ _ hab ↦ by simp only [l]; omega, fun _ _ _ _ ↦ le_rfl,
    fun s ↦ ?_, not_isTempered_husimiTree_const (by decide) (by norm_num)⟩
  simp only [n, l]; push_cast; linarith

/-- **Erratum 5c counterexample (Curie–Weiss condition `(Gb2b)` under `(Aa30)` and `(Aa32)`)**:
for constant clique size `n₀ = 2 * 3 ^ 14`, step sequence `l s = n₀ ^ 2 + s`, coupling
`K = Real.exp (-14)`, and exact Curie–Weiss oscillation
`c = ((n₀ : ℝ) - 1) / 2 + (1 / (n₀ : ℝ)) * ((n₀ / 2 : ℕ) : ℝ)` (`(Aa29)`), all conditions of
`(Aa30)` and `(Aa32)` (`0 < K < 2 * Real.exp (-14)`) hold, yet
`0 < Real.log (Real.exp (2 * (K * c)) - 1)` (strictly greater than `-(Real.log n₀)` and every
`-(a_bar + ε)` with `0 ≤ a_bar`, `0 < ε`), and along every sequence `N : ℕ → ℕ` there exists a
simple path `ϑ ∈ (husimiTree n).ballSimplePaths (husimiRoot n) (N 0)` whose path log-oscillation
average exceeds `-(a_bar + ε)`, refuting `(Gb2b)`. -/
theorem husimiTree_curieWeiss_exp_neg_fourteen_counterexample :
    let n₀ : ℕ := 2 * 3 ^ 14
    let n : ℕ → ℕ := fun _ ↦ n₀
    let l : ℕ → ℕ := fun s ↦ n₀ ^ 2 + s
    let K : ℝ := Real.exp (-14)
    let c : ℝ := ((n₀ : ℝ) - 1) / 2 + (1 / (n₀ : ℝ)) * ((n₀ / 2 : ℕ) : ℝ)
    (∀ d, 2 ≤ n d) ∧ StrictMono l ∧
    (∀ s j, 1 ≤ j → j < l s → n (hubDepths l s + j) ≤ n (hubDepths l s)) ∧
    (∀ s, (n (hubDepths l s) : ℝ) ^ 2 ≤ (l s : ℝ)) ∧
    0 < K ∧ K < 2 * Real.exp (-14) ∧
    -(Real.log (n₀ : ℝ)) < Real.log (Real.exp (2 * (K * c)) - 1) ∧
    ∀ (N : ℕ → ℕ) (a_bar ε : ℝ), 0 ≤ a_bar → 0 < ε →
      ∃ ϑ ∈ (husimiTree n).ballSimplePaths (husimiRoot n) (N 0),
        -(a_bar + ε) < (1 / (ϑ.2.support.toFinset.card : ℝ)) *
          ∑ _v ∈ ϑ.2.support.toFinset, Real.log (Real.exp (2 * (K * c)) - 1) := by
  intro n₀ n l K c
  have hn : ∀ d, 2 ≤ n d := fun _ ↦ by dsimp only [n, n₀]; norm_num
  have hc_eq : c = (3 : ℝ) ^ 14 := by dsimp only [c, n₀]; norm_num
  have hexp14_lt : Real.exp 14 < (3 : ℝ) ^ 14 := by
    rw [show Real.exp 14 = (Real.exp 1) ^ 14 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
  have hKc_gt_one : 1 < K * c := by
    have hmul := mul_lt_mul_of_pos_left hexp14_lt (Real.exp_pos (-14))
    rwa [← Real.exp_add, show (-14 : ℝ) + 14 = 0 by norm_num, Real.exp_zero, ← hc_eq] at hmul
  have hexp_sub_gt_one : 1 < Real.exp (2 * (K * c)) - 1 := by
    linarith [Real.add_one_le_exp (2 * (K * c)), hKc_gt_one]
  have hlog_pos : 0 < Real.log (Real.exp (2 * (K * c)) - 1) := Real.log_pos hexp_sub_gt_one
  have hlog_n0_nn : 0 ≤ Real.log (n₀ : ℝ) := Real.log_nonneg (by dsimp only [n₀]; norm_num)
  refine ⟨hn, fun _ _ hab ↦ by simp only [l]; omega, fun _ _ _ _ ↦ le_rfl,
    fun s ↦ by simp only [n, l]; push_cast; linarith,
    Real.exp_pos (-14), by linarith [Real.exp_pos (-14)], by linarith, fun N a_bar ε ha hε ↦ ?_⟩
  let ϑ : Σ y, (husimiTree n).Walk (husimiRoot n) y :=
    ⟨husimiRay hn (N 0), husimiRayWalk hn (N 0)⟩
  refine ⟨ϑ, husimiRayWalk_mem_ballSimplePaths hn (N 0), ?_⟩
  have hcard_pos : (0 : ℝ) < (ϑ.2.support.toFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, List.mem_toFinset.mpr ϑ.2.start_mem_support⟩)
  rw [Finset.sum_const, nsmul_eq_mul, one_div_mul_eq_div, mul_div_cancel_left₀ _ hcard_pos.ne']
  linarith

end SparseHubsAndErrata

end Papers.arxiv_2304_11369
