module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Edgar van Boven, Ioannis
   Manolopoulos, Trivik Verma, Gert Buiten, Frank Pijpers, Hans van Hooff, Piet Van Mieghem,
   "Time Dynamics of the Dutch Municipality Network", arXiv:2311.06041 (v1),
   https://arxiv.org/abs/2311.06041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06041.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph Merger Conservation Laws and Errata

Exact vertex-count, degree, edge-count, and average-degree conservation laws for two-node and
three-node simple-graph contractions (Section 2.1 and Appendix D of Jokić et al.,
*Time Dynamics of the Dutch Municipality Network*, `arXiv:2311.06041v1`), proved under standard
Lean axioms:

- **Two-node merger** (`mergeTwoNodes G u v` for adjacent `u, v`): exact vertex count `N - 1`,
  merged-node degree, edge count `L - |N(u) ∩ N(v)| - 1`, and repaired average-degree
  conservation law, together with a universal refutation and a concrete planar `K₃` counterexample
  for the `- 1` vs `+ 1` sign error in Eq. (`Eq_App_d_av`).
- **Three-node merger** (`mergeThreeNodes G u v w` for pairwise distinct `u, v, w`): exact vertex
  count `N - 2`, repaired inclusion-exclusion on external neighbor sets `N(x) \ {u, v, w}`,
  repaired edge-count law, and repaired average-degree conservation law with prefactor
  `1 + 2 / (N - 2)`, together with concrete counterexamples refuting both the unsubtracted
  internal-neighbor double-counting in the edge formula (`K₃` and `P₄`) and the `1 + 1 / (N - 2)`
  prefactor in Eq. (`Eq_App_d_av_3_merger`).
-/

namespace Papers.arxiv_2311_06041

public section

open scoped BigOperators

section Helpers

private theorem card_inter_singleton {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    (s ∩ {a}).card = if a ∈ s then 1 else 0 := by
  by_cases h : a ∈ s
  · simp [h]
  · have : s ∩ {a} = ∅ := by ext x; simp [h]
    simp [this, h]

private theorem card_union_three {α : Type*} [DecidableEq α] (A B C : Finset α) :
    ((A ∪ B ∪ C).card : ℝ) =
      (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) -
        ((A ∩ B).card : ℝ) - ((A ∩ C).card : ℝ) - ((B ∩ C).card : ℝ) +
        ((A ∩ B ∩ C).card : ℝ) := by
  have h1 : ((A ∪ B ∪ C).card : ℝ) + (((A ∪ B) ∩ C).card : ℝ) =
      ((A ∪ B).card : ℝ) + (C.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A ∪ B) C
  have h2 : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have h3 : (((A ∩ C) ∪ (B ∩ C)).card : ℝ) + (((A ∩ C) ∩ (B ∩ C)).card : ℝ) =
      ((A ∩ C).card : ℝ) + ((B ∩ C).card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hd : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
  have hi : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp
  rw [hd] at h1
  rw [hi] at h3
  linarith

end Helpers

section TwoNodeMerger

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_erase_mergeTwoNodes {β : Type*} [AddCommMonoid β]
    {u v : V} (huv : u ≠ v) (f : V → β) :
    ∑ x ∈ Finset.univ.erase (⟨u, huv⟩ : {w : V // w ≠ v}), f x.1 =
      ∑ z ∈ Finset.univ \ ({u, v} : Finset V), f z := by
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    have hxu : x.1 ≠ u := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    simp [Finset.mem_sdiff, hxu, x.2]
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hz
    exact ⟨⟨z, hz.2⟩,
      Finset.mem_erase.mpr ⟨fun h => hz.1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩

/-- Contracting one vertex into another reduces the vertex count by one. -/
theorem card_mergeTwoNodes (v : V) :
    Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype]
  have heq : Finset.univ.filter (fun w : V => w ≠ v) = Finset.univ \ ({v} : Finset V) := by
    ext w
    simp
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]

/-- The degree of the merged vertex in `mergeTwoNodes G u v` equals the cardinality of the
external neighborhood `(N(u) ∪ N(v)) \ {u, v}`. -/
theorem degree_mergeTwoNodes_merged_eq_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (mergeTwoNodes G u v).degree ⟨u, huv.ne⟩ =
      ((G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset, mergeTwoNodes_adj] at hy
    have hyu : y.1 ≠ u := fun h => hy.1 (Subtype.ext h.symm)
    have hadj : G.Adj u y.1 ∨ G.Adj v y.1 := by
      rcases hy.2 with h1 | h2 | h3
      · exact h1.2
      · exact absurd h2.1 hyu
      · exact absurd rfl h3.1
    simp [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset, hyu, y.2, hadj]
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    refine ⟨⟨z, hz.2.2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, mergeTwoNodes_adj]
    exact ⟨fun h => hz.2.1 (congrArg Subtype.val h).symm, Or.inl ⟨rfl, hz.1⟩⟩

/-- Additive natural-number degree balance at the merged vertex of a two-node contraction. -/
theorem degree_mergeTwoNodes_merged_nat_add (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (mergeTwoNodes G u v).degree ⟨u, huv.ne⟩ +
        (G.neighborFinset u ∩ G.neighborFinset v).card + 2 =
      G.degree u + G.degree v := by
  rw [degree_mergeTwoNodes_merged_eq_card G huv]
  have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset u ∪ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_right _ (by simp [SimpleGraph.mem_neighborFinset, huv.symm])
    · exact Finset.mem_union_left _ (by simp [SimpleGraph.mem_neighborFinset, huv])
  have hsdiff :
      ((G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}).card + 2 =
        (G.neighborFinset u ∪ G.neighborFinset v).card := by
    rw [← Finset.card_pair huv.ne, Finset.card_sdiff_add_card_eq_card hsub]
  have hunion := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hunion
  omega

/-- The degree of the merged vertex in `mergeTwoNodes G u v` equals
`d(u) + d(v) - |N(u) ∩ N(v)| - 2`. -/
theorem degree_mergeTwoNodes_merged (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (mergeTwoNodes G u v).degree ⟨u, huv.ne⟩ =
      G.degree u + G.degree v - (G.neighborFinset u ∩ G.neighborFinset v).card - 2 := by
  have h := degree_mergeTwoNodes_merged_nat_add G huv
  omega

private theorem degree_mergeTwoNodes_other (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (x : {w : V // w ≠ v}) (hxu : x.1 ≠ u) :
    (mergeTwoNodes G u v).degree x +
        (if x.1 ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0) =
      G.degree x.1 := by
  let u' : {w : V // w ≠ v} := ⟨u, huv.ne⟩
  have hxu' : x ≠ u' := fun h => hxu (congrArg Subtype.val h)
  have hout :
      (((mergeTwoNodes G u v).neighborFinset x).erase u').card =
        (G.neighborFinset x.1 \ {u, v}).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, mergeTwoNodes_adj] at hy
      have hyu : y.1 ≠ u := fun h => hy.1 (Subtype.ext h)
      have hadj : G.Adj x.1 y.1 := by
        rcases hy.2.2 with h1 | h2 | h3
        · exact absurd h1.1 hxu
        · exact absurd h2.1 hyu
        · exact h3.2.2
      simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hyu, y.2, hadj]
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro z hz
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      refine ⟨⟨z, hz.2.2⟩, ?_, rfl⟩
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, mergeTwoNodes_adj]
      exact ⟨fun h => hz.2.1 (congrArg Subtype.val h),
        fun h => hz.1.ne (congrArg Subtype.val h), Or.inr (Or.inr ⟨hxu, hz.2.1, hz.1⟩)⟩
  have hmem_u' :
      u' ∈ (mergeTwoNodes G u v).neighborFinset x ↔ G.Adj x.1 u ∨ G.Adj x.1 v := by
    rw [SimpleGraph.mem_neighborFinset, mergeTwoNodes_adj]
    constructor
    · intro h
      rcases h.2 with h1 | h2 | h3
      · exact absurd h1.1 hxu
      · exact h2.2.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
      · exact absurd rfl h3.2.1
    · intro h
      exact ⟨hxu', Or.inr (Or.inl ⟨rfl, h.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm⟩)⟩
  have hdegM :
      (mergeTwoNodes G u v).degree x =
        (G.neighborFinset x.1 \ {u, v}).card +
          (if G.Adj x.1 u ∨ G.Adj x.1 v then 1 else 0) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hout]
    by_cases hm : u' ∈ (mergeTwoNodes G u v).neighborFinset x
    · have h' : G.Adj x.1 u ∨ G.Adj x.1 v := hmem_u'.mp hm
      simp [h', Finset.card_erase_add_one hm]
    · have h' : ¬(G.Adj x.1 u ∨ G.Adj x.1 v) := fun h => hm (hmem_u'.mpr h)
      simp [h', Finset.erase_eq_of_notMem hm]
  have hdegG :
      G.degree x.1 =
        (G.neighborFinset x.1 \ {u, v}).card + (G.neighborFinset x.1 ∩ {u, v}).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_sdiff_add_card_inter]
  have hinter :
      (G.neighborFinset x.1 ∩ {u, v}).card =
        (if G.Adj x.1 u then 1 else 0) + (if G.Adj x.1 v then 1 else 0) := by
    have hdisj : Disjoint (G.neighborFinset x.1 ∩ {u}) (G.neighborFinset x.1 ∩ {v}) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_inter, Finset.mem_singleton] at ha hb
      exact huv.ne (ha.2.symm.trans hb.2)
    have heq :
        G.neighborFinset x.1 ∩ {u, v} =
          (G.neighborFinset x.1 ∩ {u}) ∪ (G.neighborFinset x.1 ∩ {v}) := by
      ext a
      simp [and_or_left]
    rw [heq, Finset.card_union_of_disjoint hdisj, card_inter_singleton, card_inter_singleton]
    simp [SimpleGraph.mem_neighborFinset]
  have hmem_inter :
      x.1 ∈ G.neighborFinset u ∩ G.neighborFinset v ↔ G.Adj x.1 u ∧ G.Adj x.1 v := by
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  rw [hdegM, hdegG, hinter]
  by_cases ha : G.Adj x.1 u <;> by_cases hb : G.Adj x.1 v <;>
    simp [hmem_inter, ha, hb]

/-- Additive natural-number edge-count conservation law for a two-node merger of adjacent
vertices: `|E(M)| + |N(u) ∩ N(v)| + 1 = |E(G)|`. -/
theorem edgeCount_mergeTwoNodes_nat (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (mergeTwoNodes G u v).edgeFinset.card +
        (G.neighborFinset u ∩ G.neighborFinset v).card + 1 =
      G.edgeFinset.card := by
  have hsumM := (mergeTwoNodes G u v).sum_degrees_eq_twice_card_edges
  have hsumG := G.sum_degrees_eq_twice_card_edges
  have hsplitM :
      ∑ x : {w : V // w ≠ v}, (mergeTwoNodes G u v).degree x =
        (mergeTwoNodes G u v).degree ⟨u, huv.ne⟩ +
          ∑ x ∈ Finset.univ.erase (⟨u, huv.ne⟩ : {w : V // w ≠ v}),
            (mergeTwoNodes G u v).degree x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, huv.ne⟩ : {w : V // w ≠ v}))]
  have hother_sum :
      (∑ x ∈ Finset.univ.erase (⟨u, huv.ne⟩ : {w : V // w ≠ v}),
          (mergeTwoNodes G u v).degree x) +
        (∑ x ∈ Finset.univ.erase (⟨u, huv.ne⟩ : {w : V // w ≠ v}),
          if x.1 ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0) =
        ∑ x ∈ Finset.univ.erase (⟨u, huv.ne⟩ : {w : V // w ≠ v}), G.degree x.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxu : x.1 ≠ u := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    exact degree_mergeTwoNodes_other G huv x hxu
  have hsub_inter :
      G.neighborFinset u ∩ G.neighborFinset v ⊆ Finset.univ \ ({u, v} : Finset V) := by
    intro z hz
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
    simp [Finset.mem_sdiff, hz.1.ne.symm, hz.2.ne.symm]
  have hbij_ind :
      ∑ x ∈ Finset.univ.erase (⟨u, huv.ne⟩ : {w : V // w ≠ v}),
          (if x.1 ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0) =
        (G.neighborFinset u ∩ G.neighborFinset v).card := by
    rw [sum_erase_mergeTwoNodes huv.ne
        (fun z => if z ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_inter, Finset.sum_const, smul_eq_mul,
      mul_one]
  have hsplitG :
      ∑ z : V, G.degree z =
        G.degree u + G.degree v + ∑ z ∈ Finset.univ \ ({u, v} : Finset V), G.degree z := by
    have hdisj : Disjoint ({u, v} : Finset V) (Finset.univ \ {u, v}) :=
      disjoint_sdiff_self_right
    have hunion : ({u, v} : Finset V) ∪ (Finset.univ \ {u, v}) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    calc
      ∑ z : V, G.degree z = ∑ z ∈ ({u, v} : Finset V) ∪ (Finset.univ \ {u, v}), G.degree z := by
        rw [hunion]
      _ = (∑ z ∈ ({u, v} : Finset V), G.degree z) +
            ∑ z ∈ Finset.univ \ ({u, v} : Finset V), G.degree z :=
        Finset.sum_union hdisj
      _ = G.degree u + G.degree v +
            ∑ z ∈ Finset.univ \ ({u, v} : Finset V), G.degree z := by
        rw [Finset.sum_pair huv.ne]
  have hdeg_u' := degree_mergeTwoNodes_merged_nat_add G huv
  rw [sum_erase_mergeTwoNodes huv.ne (fun z => G.degree z), hbij_ind] at hother_sum
  omega

/-- Real-valued edge-count conservation law for a two-node merger of adjacent vertices. -/
theorem edgeCount_mergeTwoNodes (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    ((mergeTwoNodes G u v).edgeFinset.card : ℝ) =
      (G.edgeFinset.card : ℝ) - ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) - 1 := by
  have h : ((mergeTwoNodes G u v).edgeFinset.card : ℝ) +
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) + 1 =
      (G.edgeFinset.card : ℝ) := by
    exact_mod_cast edgeCount_mergeTwoNodes_nat G huv
  linarith

/-- Repaired average-degree conservation law for merging two adjacent vertices `u` and `v`. -/
theorem avgDegree_mergeTwoNodes (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    avgDegree (mergeTwoNodes G u v) =
      (1 + 1 / ((Fintype.card V : ℝ) - 1)) * avgDegree G -
        2 * ((((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) + 1) /
          ((Fintype.card V : ℝ) - 1)) := by
  have hcard_ge : 2 ≤ Fintype.card V := by
    have hc := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset V))
    rw [Finset.card_pair huv.ne, Finset.card_univ] at hc
    exact hc
  have hN_ge : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hN1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have hcard_cast : ((Fintype.card {w : V // w ≠ v} : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [card_mergeTwoNodes v, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  rw [avgDegree_def, avgDegree_def, hcard_cast, edgeCount_mergeTwoNodes G huv]
  field_simp [hN_ne, hN1_ne]
  ring

/-- For every finite simple graph `G` and every adjacent pair `u, v`, the literal two-node
average-degree formula with `- 1` in the numerator exceeds `avgDegree (mergeTwoNodes G u v)` by
exactly `4 / (N - 1) ≠ 0`, and therefore never equals the post-merger average degree. -/
theorem erratum_two_node_avgDegree_sign_universal (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    ((1 + 1 / ((Fintype.card V : ℝ) - 1)) * avgDegree G -
        2 * ((((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) - 1) /
          ((Fintype.card V : ℝ) - 1))) - avgDegree (mergeTwoNodes G u v) =
      4 / ((Fintype.card V : ℝ) - 1) ∧
    avgDegree (mergeTwoNodes G u v) ≠
      (1 + 1 / ((Fintype.card V : ℝ) - 1)) * avgDegree G -
        2 * ((((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) - 1) /
          ((Fintype.card V : ℝ) - 1)) := by
  have hcard_ge : 2 ≤ Fintype.card V := by
    have hc := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset V))
    rw [Finset.card_pair huv.ne, Finset.card_univ] at hc
    exact hc
  have hN1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge
    linarith
  have hdiff :
      ((1 + 1 / ((Fintype.card V : ℝ) - 1)) * avgDegree G -
          2 * ((((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) - 1) /
            ((Fintype.card V : ℝ) - 1))) - avgDegree (mergeTwoNodes G u v) =
        4 / ((Fintype.card V : ℝ) - 1) := by
    rw [avgDegree_mergeTwoNodes G huv]
    ring
  refine ⟨hdiff, ?_⟩
  intro heq
  have hpos : (0 : ℝ) < 4 / ((Fintype.card V : ℝ) - 1) := div_pos (by norm_num) hN1_pos
  linarith [hdiff, heq]

/-- Concrete planar counterexample on the triangle `K₃` showing that merging two adjacent vertices
yields average degree `1`, whereas the literal `- 1` formula evaluates to `3`. -/
theorem erratum_two_node_avgDegree_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Adj (0 : Fin 3) 1 ∧
    avgDegree (mergeTwoNodes G 0 1) = 1 ∧
    (1 + 1 / ((Fintype.card (Fin 3) : ℝ) - 1)) * avgDegree G -
      2 * ((((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ) - 1) /
        ((Fintype.card (Fin 3) : ℝ) - 1)) = 3 ∧
    avgDegree (mergeTwoNodes G 0 1) ≠
      (1 + 1 / ((Fintype.card (Fin 3) : ℝ) - 1)) * avgDegree G -
        2 * ((((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ) - 1) /
          ((Fintype.card (Fin 3) : ℝ) - 1)) := by
  dsimp only
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have hcardE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hcardI :
      ((⊤ : SimpleGraph (Fin 3)).neighborFinset 0 ∩
        (⊤ : SimpleGraph (Fin 3)).neighborFinset 1).card = 1 := by
    decide
  have havgG : avgDegree (⊤ : SimpleGraph (Fin 3)) = 2 := by
    rw [avgDegree_def, hcardE]
    norm_num
  have havgM : avgDegree (mergeTwoNodes (⊤ : SimpleGraph (Fin 3)) 0 1) = 1 := by
    rw [avgDegree_mergeTwoNodes (⊤ : SimpleGraph (Fin 3)) hadj, havgG, hcardI]
    norm_num
  have hlit :
      (1 + 1 / ((Fintype.card (Fin 3) : ℝ) - 1)) * avgDegree (⊤ : SimpleGraph (Fin 3)) -
        2 * (((((⊤ : SimpleGraph (Fin 3)).neighborFinset 0 ∩
          (⊤ : SimpleGraph (Fin 3)).neighborFinset 1).card : ℝ) - 1) /
          ((Fintype.card (Fin 3) : ℝ) - 1)) = 3 := by
    rw [havgG, hcardI]
    norm_num
  refine ⟨hadj, havgM, hlit, ?_⟩
  rw [havgM, hlit]
  norm_num

end TwoNodeMerger

section ThreeNodeMerger

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_erase_mergeThreeNodes {β : Type*} [AddCommMonoid β]
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (f : V → β) :
    ∑ x ∈ Finset.univ.erase (⟨u, huv, huw⟩ : {y : V // y ≠ v ∧ y ≠ w}), f x.1 =
      ∑ z ∈ Finset.univ \ ({u, v, w} : Finset V), f z := by
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    have hxu : x.1 ≠ u := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    simp [Finset.mem_sdiff, hxu, x.2.1, x.2.2]
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hz
    exact ⟨⟨z, hz.2.1, hz.2.2⟩,
      Finset.mem_erase.mpr ⟨fun h => hz.1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩

/-- Contracting two distinct vertices into a third reduces the vertex count by two. -/
theorem card_mergeThreeNodes {v w : V} (hvw : v ≠ w) :
    Fintype.card {x : V // x ≠ v ∧ x ≠ w} = Fintype.card V - 2 := by
  rw [Fintype.card_subtype]
  have heq :
      Finset.univ.filter (fun x : V => x ≠ v ∧ x ≠ w) = Finset.univ \ ({v, w} : Finset V) := by
    ext x
    simp [not_or]
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hvw]

/-- The degree of the merged vertex in `mergeThreeNodes G u v w` equals the cardinality of the
union of the three external neighborhoods `N(x) \ {u, v, w}`. -/
theorem degree_mergeThreeNodes_merged_eq_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) :
    let S : Finset V := {u, v, w}
    (mergeThreeNodes G u v w).degree ⟨u, huv, huw⟩ =
      ((G.neighborFinset u \ S) ∪ (G.neighborFinset v \ S) ∪
        (G.neighborFinset w \ S)).card := by
  dsimp only
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset, mergeThreeNodes_adj] at hy
    have hyu : y.1 ≠ u := fun h => hy.1 (Subtype.ext h.symm)
    have hadj : G.Adj u y.1 ∨ G.Adj v y.1 ∨ G.Adj w y.1 := by
      rcases hy.2 with h1 | h2 | h3
      · exact h1.2
      · exact absurd h2.1 hyu
      · exact absurd rfl h3.1
    rcases hadj with ha | hb | hc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (by simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hyu, y.2.1, y.2.2, ha]))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (by simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hyu, y.2.1, y.2.2, hb]))
    · exact Finset.mem_union_right _
        (by simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hyu, y.2.1, y.2.2, hc])
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hnot : z ≠ u ∧ z ≠ v ∧ z ≠ w := by
      rcases hz with (h | h) | h <;> exact h.2
    have hadj : G.Adj u z ∨ G.Adj v z ∨ G.Adj w z := by
      rcases hz with (h | h) | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.1)
    refine ⟨⟨z, hnot.2.1, hnot.2.2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, mergeThreeNodes_adj]
    exact ⟨fun h => hnot.1 (congrArg Subtype.val h).symm, Or.inl ⟨rfl, hadj⟩⟩

/-- Inclusion-exclusion formula for the degree of the merged vertex in a three-node contraction,
expressed on the external neighborhoods `N(x) \ {u, v, w}`. -/
theorem degree_mergeThreeNodes_merged (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) :
    let S : Finset V := {u, v, w}
    let ext := fun x => G.neighborFinset x \ S
    ((mergeThreeNodes G u v w).degree ⟨u, huv, huw⟩ : ℝ) =
      ((ext u).card : ℝ) + ((ext v).card : ℝ) + ((ext w).card : ℝ) -
        ((ext u ∩ ext v).card : ℝ) - ((ext u ∩ ext w).card : ℝ) -
        ((ext v ∩ ext w).card : ℝ) + ((ext u ∩ ext v ∩ ext w).card : ℝ) := by
  dsimp only
  rw [degree_mergeThreeNodes_merged_eq_card G huv huw]
  exact card_union_three _ _ _

private theorem degree_split_triple (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (hbc : b ≠ c) :
    (G.degree a : ℝ) =
      ((G.neighborFinset a \ ({a, b, c} : Finset V)).card : ℝ) +
        G.adjMatrix ℝ a b + G.adjMatrix ℝ a c := by
  have hpart :
      G.degree a =
        (G.neighborFinset a \ ({a, b, c} : Finset V)).card +
          (G.neighborFinset a ∩ ({a, b, c} : Finset V)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_sdiff_add_card_inter]
  have hinter :
      G.neighborFinset a ∩ ({a, b, c} : Finset V) =
        (G.neighborFinset a ∩ {b}) ∪ (G.neighborFinset a ∩ {c}) := by
    ext x
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl⟩
      · exact absurd hx (G.loopless.irrefl _)
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨hx, rfl⟩
    · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩)
      · exact ⟨hx, Or.inr (Or.inl rfl)⟩
      · exact ⟨hx, Or.inr (Or.inr rfl)⟩
  have hdisj : Disjoint (G.neighborFinset a ∩ {b}) (G.neighborFinset a ∩ {c}) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_singleton] at hx1 hx2
    exact hbc (hx1.2.symm.trans hx2.2)
  rw [hinter, Finset.card_union_of_disjoint hdisj, card_inter_singleton, card_inter_singleton]
    at hpart
  have hcast :
      (G.degree a : ℝ) =
        ((G.neighborFinset a \ ({a, b, c} : Finset V)).card : ℝ) +
          (((if b ∈ G.neighborFinset a then 1 else 0 : ℕ) : ℝ) +
            ((if c ∈ G.neighborFinset a then 1 else 0 : ℕ) : ℝ)) := by
    exact_mod_cast hpart
  rw [hcast, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases hb : G.Adj a b <;> by_cases hc : G.Adj a c <;>
    simp [SimpleGraph.mem_neighborFinset, hb, hc]; ring

private theorem degree_mergeThreeNodes_other (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (x : {y : V // y ≠ v ∧ y ≠ w}) (hxu : x.1 ≠ u) :
    let S : Finset V := {u, v, w}
    let ext := fun a => G.neighborFinset a \ S
    ((mergeThreeNodes G u v w).degree x : ℝ) =
      (G.degree x.1 : ℝ) -
        (if x.1 ∈ ext u ∩ ext v then (1 : ℝ) else 0) -
        (if x.1 ∈ ext u ∩ ext w then (1 : ℝ) else 0) -
        (if x.1 ∈ ext v ∩ ext w then (1 : ℝ) else 0) +
        (if x.1 ∈ ext u ∩ ext v ∩ ext w then (1 : ℝ) else 0) := by
  dsimp only
  let S : Finset V := {u, v, w}
  let u' : {y : V // y ≠ v ∧ y ≠ w} := ⟨u, huv, huw⟩
  have hxu' : x ≠ u' := fun h => hxu (congrArg Subtype.val h)
  have hxS : x.1 ∉ S := by simp [S, hxu, x.2.1, x.2.2]
  have hout :
      (((mergeThreeNodes G u v w).neighborFinset x).erase u').card =
        (G.neighborFinset x.1 \ S).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, mergeThreeNodes_adj] at hy
      have hyu : y.1 ≠ u := fun h => hy.1 (Subtype.ext h)
      have hadj : G.Adj x.1 y.1 := by
        rcases hy.2.2 with h1 | h2 | h3
        · exact absurd h1.1 hxu
        · exact absurd h2.1 hyu
        · exact h3.2.2
      simp [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hyu, y.2.1, y.2.2, hadj]
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro z hz
      simp only [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      refine ⟨⟨z, hz.2.2.1, hz.2.2.2⟩, ?_, rfl⟩
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, mergeThreeNodes_adj]
      exact ⟨fun h => hz.2.1 (congrArg Subtype.val h),
        fun h => hz.1.ne (congrArg Subtype.val h), Or.inr (Or.inr ⟨hxu, hz.2.1, hz.1⟩)⟩
  have hmem_u' :
      u' ∈ (mergeThreeNodes G u v w).neighborFinset x ↔
        G.Adj u x.1 ∨ G.Adj v x.1 ∨ G.Adj w x.1 := by
    rw [SimpleGraph.mem_neighborFinset, mergeThreeNodes_adj]
    constructor
    · intro h
      rcases h.2 with h1 | h2 | h3
      · exact absurd h1.1 hxu
      · exact h2.2
      · exact absurd rfl h3.2.1
    · intro h
      exact ⟨hxu', Or.inr (Or.inl ⟨rfl, h⟩)⟩
  have hdegM :
      ((mergeThreeNodes G u v w).degree x : ℝ) =
        ((G.neighborFinset x.1 \ S).card : ℝ) +
          (if G.Adj u x.1 ∨ G.Adj v x.1 ∨ G.Adj w x.1 then (1 : ℝ) else 0) := by
    have hnat :
        (mergeThreeNodes G u v w).degree x =
          (G.neighborFinset x.1 \ S).card +
            (if G.Adj u x.1 ∨ G.Adj v x.1 ∨ G.Adj w x.1 then 1 else 0) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hout]
      by_cases hm : u' ∈ (mergeThreeNodes G u v w).neighborFinset x
      · simp [hmem_u'.mp hm, Finset.card_erase_add_one hm]
      · have h' : ¬(G.Adj u x.1 ∨ G.Adj v x.1 ∨ G.Adj w x.1) := fun h => hm (hmem_u'.mpr h)
        simp [h', Finset.erase_eq_of_notMem hm]
    have hcast :
        ((mergeThreeNodes G u v w).degree x : ℝ) =
          ((G.neighborFinset x.1 \ S).card : ℝ) +
            ((if G.Adj u x.1 ∨ G.Adj v x.1 ∨ G.Adj w x.1 then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    split_ifs <;> simp
  have hdegG :
      (G.degree x.1 : ℝ) =
        ((G.neighborFinset x.1 \ S).card : ℝ) +
          (if G.Adj u x.1 then (1 : ℝ) else 0) +
          (if G.Adj v x.1 then (1 : ℝ) else 0) +
          (if G.Adj w x.1 then (1 : ℝ) else 0) := by
    have hpart :
        G.degree x.1 =
          (G.neighborFinset x.1 \ S).card + (G.neighborFinset x.1 ∩ S).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_sdiff_add_card_inter]
    have heq :
        G.neighborFinset x.1 ∩ S =
          ((G.neighborFinset x.1 ∩ {u}) ∪ (G.neighborFinset x.1 ∩ {v})) ∪
            (G.neighborFinset x.1 ∩ {w}) := by
      ext a
      simp [S, and_or_left]
    have hd1 : Disjoint (G.neighborFinset x.1 ∩ {u}) (G.neighborFinset x.1 ∩ {v}) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_inter, Finset.mem_singleton] at ha hb
      exact huv (ha.2.symm.trans hb.2)
    have hd2 : Disjoint ((G.neighborFinset x.1 ∩ {u}) ∪ (G.neighborFinset x.1 ∩ {v}))
        (G.neighborFinset x.1 ∩ {w}) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton] at ha hb
      rcases ha with h1 | h2
      · exact huw (h1.2.symm.trans hb.2)
      · exact hvw (h2.2.symm.trans hb.2)
    rw [heq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      card_inter_singleton, card_inter_singleton, card_inter_singleton] at hpart
    have hcast :
        (G.degree x.1 : ℝ) =
          ((G.neighborFinset x.1 \ S).card : ℝ) +
            ((((if u ∈ G.neighborFinset x.1 then 1 else 0 : ℕ) : ℝ) +
              ((if v ∈ G.neighborFinset x.1 then 1 else 0 : ℕ) : ℝ)) +
              ((if w ∈ G.neighborFinset x.1 then 1 else 0 : ℕ) : ℝ)) := by
      exact_mod_cast hpart
    rw [hcast]
    by_cases ha : G.Adj u x.1 <;> by_cases hb : G.Adj v x.1 <;> by_cases hc : G.Adj w x.1 <;>
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, ha, hb, hc] <;> ring
  have hmem_ext : ∀ a : V, x.1 ∈ G.neighborFinset a \ S ↔ G.Adj a x.1 := fun a => by
    simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hxS]
  rw [hdegM, hdegG]
  by_cases ha : G.Adj u x.1 <;> by_cases hb : G.Adj v x.1 <;> by_cases hc : G.Adj w x.1 <;>
    simp [S, hmem_ext, ha, hb, hc]

/-- Repaired real-valued edge-count conservation law for a three-node merger of pairwise distinct
vertices, using external neighborhoods `N(x) \ {u, v, w}` to avoid double-counting internal
edges. -/
theorem edgeCount_mergeThreeNodes (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let S : Finset V := {u, v, w}
    let ext := fun x => G.neighborFinset x \ S
    ((mergeThreeNodes G u v w).edgeFinset.card : ℝ) =
      (G.edgeFinset.card : ℝ)
        - ((ext u ∩ ext v).card : ℝ) - ((ext u ∩ ext w).card : ℝ) - ((ext v ∩ ext w).card : ℝ)
        + ((ext u ∩ ext v ∩ ext w).card : ℝ)
        - G.adjMatrix ℝ u v - G.adjMatrix ℝ u w - G.adjMatrix ℝ v w := by
  dsimp only
  let S : Finset V := {u, v, w}
  let ext : V → Finset V := fun x => G.neighborFinset x \ S
  let u' : {y : V // y ≠ v ∧ y ≠ w} := ⟨u, huv, huw⟩
  have hsumM :
      ∑ x : {y : V // y ≠ v ∧ y ≠ w}, ((mergeThreeNodes G u v w).degree x : ℝ) =
        2 * ((mergeThreeNodes G u v w).edgeFinset.card : ℝ) := by
    exact_mod_cast (mergeThreeNodes G u v w).sum_degrees_eq_twice_card_edges
  have hsumG : ∑ z : V, (G.degree z : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsplitM :
      ∑ x : {y : V // y ≠ v ∧ y ≠ w}, ((mergeThreeNodes G u v w).degree x : ℝ) =
        ((mergeThreeNodes G u v w).degree u' : ℝ) +
          ∑ x ∈ Finset.univ.erase u', ((mergeThreeNodes G u v w).degree x : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u')]
  have hsum_ind : ∀ A : Finset V, A ⊆ Finset.univ \ S →
      ∑ x ∈ Finset.univ.erase u', (if x.1 ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
    intro A hA
    rw [sum_erase_mergeThreeNodes huv huw (fun z => if z ∈ A then (1 : ℝ) else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub_ext : ∀ a : V, ext a ⊆ Finset.univ \ S := fun a z hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩
  have hother :
      ∑ x ∈ Finset.univ.erase u', ((mergeThreeNodes G u v w).degree x : ℝ) =
        (∑ z ∈ Finset.univ \ S, (G.degree z : ℝ)) -
          ((ext u ∩ ext v).card : ℝ) - ((ext u ∩ ext w).card : ℝ) -
          ((ext v ∩ ext w).card : ℝ) + ((ext u ∩ ext v ∩ ext w).card : ℝ) := by
    have hcongr :
        ∑ x ∈ Finset.univ.erase u', ((mergeThreeNodes G u v w).degree x : ℝ) =
          ∑ x ∈ Finset.univ.erase u',
            ((G.degree x.1 : ℝ) -
              (if x.1 ∈ ext u ∩ ext v then (1 : ℝ) else 0) -
              (if x.1 ∈ ext u ∩ ext w then (1 : ℝ) else 0) -
              (if x.1 ∈ ext v ∩ ext w then (1 : ℝ) else 0) +
              (if x.1 ∈ ext u ∩ ext v ∩ ext w then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxu : x.1 ≠ u := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      exact degree_mergeThreeNodes_other G huv huw hvw x hxu
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, sum_erase_mergeThreeNodes huv huw (fun z => (G.degree z : ℝ)),
      hsum_ind (ext u ∩ ext v) (Finset.inter_subset_left.trans (hsub_ext u)),
      hsum_ind (ext u ∩ ext w) (Finset.inter_subset_left.trans (hsub_ext u)),
      hsum_ind (ext v ∩ ext w) (Finset.inter_subset_left.trans (hsub_ext v)),
      hsum_ind (ext u ∩ ext v ∩ ext w)
        ((Finset.inter_subset_left.trans Finset.inter_subset_left).trans (hsub_ext u))]
  have hS_eq_vuw : ({v, u, w} : Finset V) = S := by
    ext z; simp [S, or_left_comm]
  have hS_eq_wuv : ({w, u, v} : Finset V) = S := by
    ext z; simp [S, or_left_comm, or_comm]
  have hdu := degree_split_triple G (a := u) hvw
  have hdv := degree_split_triple G (a := v) huw
  have hdw := degree_split_triple G (a := w) huv
  rw [hS_eq_vuw] at hdv
  rw [hS_eq_wuv] at hdw
  have hsym_vu : G.adjMatrix ℝ v u = G.adjMatrix ℝ u v := by
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have hsym_wu : G.adjMatrix ℝ w u = G.adjMatrix ℝ u w := by
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have hsym_wv : G.adjMatrix ℝ w v = G.adjMatrix ℝ v w := by
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have hsplitG :
      ∑ z : V, (G.degree z : ℝ) =
        (G.degree u : ℝ) + (G.degree v : ℝ) + (G.degree w : ℝ) +
          ∑ z ∈ Finset.univ \ S, (G.degree z : ℝ) := by
    have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hu_not : u ∉ ({v, w} : Finset V) := by simp [huv, huw]
    calc
      ∑ z : V, (G.degree z : ℝ) = ∑ z ∈ S ∪ (Finset.univ \ S), (G.degree z : ℝ) := by
        rw [hunion]
      _ = (∑ z ∈ S, (G.degree z : ℝ)) + ∑ z ∈ Finset.univ \ S, (G.degree z : ℝ) :=
        Finset.sum_union hdisj
      _ = (G.degree u : ℝ) + (G.degree v : ℝ) + (G.degree w : ℝ) +
            ∑ z ∈ Finset.univ \ S, (G.degree z : ℝ) := by
        rw [show S = insert u {v, w} from rfl, Finset.sum_insert hu_not, Finset.sum_pair hvw]
        ring
  have hdeg_u' := degree_mergeThreeNodes_merged G huv huw
  linarith

/-- Repaired average-degree conservation law for merging three pairwise distinct vertices, with
prefactor `1 + 2 / (N - 2)` and external-neighborhood intersections. -/
theorem avgDegree_mergeThreeNodes (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let S : Finset V := {u, v, w}
    let ext := fun x => G.neighborFinset x \ S
    avgDegree (mergeThreeNodes G u v w) =
      (1 + 2 / ((Fintype.card V : ℝ) - 2)) * avgDegree G -
        2 * ((((ext u ∩ ext v).card : ℝ) + ((ext u ∩ ext w).card : ℝ) +
            ((ext v ∩ ext w).card : ℝ) + G.adjMatrix ℝ u v + G.adjMatrix ℝ u w +
            G.adjMatrix ℝ v w - ((ext u ∩ ext v ∩ ext w).card : ℝ)) /
          ((Fintype.card V : ℝ) - 2)) := by
  dsimp only
  have hcard_ge : 3 ≤ Fintype.card V := by
    have hu_not : u ∉ ({v, w} : Finset V) := by simp [huv, huw]
    have hcard3 : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair hvw]
    have hc := Finset.card_le_card (Finset.subset_univ ({u, v, w} : Finset V))
    rw [hcard3, Finset.card_univ] at hc
    exact hc
  have hN_ge : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hN2_ne : (Fintype.card V : ℝ) - 2 ≠ 0 := by linarith
  have hcard_cast :
      ((Fintype.card {x : V // x ≠ v ∧ x ≠ w} : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
    rw [card_mergeThreeNodes hvw, Nat.cast_sub (by omega : 2 ≤ Fintype.card V), Nat.cast_ofNat]
  rw [avgDegree_def, avgDegree_def, hcard_cast, edgeCount_mergeThreeNodes G huv huw hvw]
  field_simp [hN_ne, hN2_ne]
  ring

/-- Counterexample on the triangle `K₃` refuting the literal three-node edge-count formula with
unsubtracted neighbor intersections: the actual post-merger edge count is `0`, while the literal
formula evaluates to `-3`. -/
theorem erratum_three_node_edgeCount_internal_double_count :
    let G : SimpleGraph (Fin 3) := ⊤
    ((mergeThreeNodes G 0 1 2).edgeFinset.card : ℝ) = 0 ∧
    (G.edgeFinset.card : ℝ)
      - ((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ)
      - ((G.neighborFinset 0 ∩ G.neighborFinset 2).card : ℝ)
      - ((G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ)
      - G.adjMatrix ℝ 0 1 - G.adjMatrix ℝ 0 2 - G.adjMatrix ℝ 1 2
      + ((G.neighborFinset 0 ∩ G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ) = -3 ∧
    ((mergeThreeNodes G 0 1 2).edgeFinset.card : ℝ) ≠
      (G.edgeFinset.card : ℝ)
        - ((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ)
        - ((G.neighborFinset 0 ∩ G.neighborFinset 2).card : ℝ)
        - ((G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ)
        - G.adjMatrix ℝ 0 1 - G.adjMatrix ℝ 0 2 - G.adjMatrix ℝ 1 2
        + ((G.neighborFinset 0 ∩ G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ) := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  have hE : G.edgeFinset.card = 3 := by decide
  have h01 : (G.neighborFinset 0 ∩ G.neighborFinset 1).card = 1 := by decide
  have h02 : (G.neighborFinset 0 ∩ G.neighborFinset 2).card = 1 := by decide
  have h12 : (G.neighborFinset 1 ∩ G.neighborFinset 2).card = 1 := by decide
  have h012 : (G.neighborFinset 0 ∩ G.neighborFinset 1 ∩ G.neighborFinset 2).card = 0 := by decide
  have ha01 : G.adjMatrix ℝ 0 1 = 1 := by simp [G, SimpleGraph.adjMatrix_apply]
  have ha02 : G.adjMatrix ℝ 0 2 = 1 := by simp [G, SimpleGraph.adjMatrix_apply]
  have ha12 : G.adjMatrix ℝ 1 2 = 1 := by simp [G, SimpleGraph.adjMatrix_apply]
  have hM : ((mergeThreeNodes G 0 1 2).edgeFinset.card : ℝ) = 0 := by
    have hlaw := edgeCount_mergeThreeNodes G (u := (0 : Fin 3)) (v := 1) (w := 2)
      (by decide) (by decide) (by decide)
    dsimp only at hlaw
    have he01 : ((G.neighborFinset 0 \ {0, 1, 2}) ∩ (G.neighborFinset 1 \ {0, 1, 2})).card = 0 :=
      by decide
    have he02 : ((G.neighborFinset 0 \ {0, 1, 2}) ∩ (G.neighborFinset 2 \ {0, 1, 2})).card = 0 :=
      by decide
    have he12 : ((G.neighborFinset 1 \ {0, 1, 2}) ∩ (G.neighborFinset 2 \ {0, 1, 2})).card = 0 :=
      by decide
    have he012 :
        ((G.neighborFinset 0 \ {0, 1, 2}) ∩ (G.neighborFinset 1 \ {0, 1, 2}) ∩
          (G.neighborFinset 2 \ {0, 1, 2})).card = 0 := by decide
    rw [hlaw, hE, he01, he02, he12, he012, ha01, ha02, ha12]
    norm_num
  have hlit :
      (G.edgeFinset.card : ℝ)
        - ((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ)
        - ((G.neighborFinset 0 ∩ G.neighborFinset 2).card : ℝ)
        - ((G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ)
        - G.adjMatrix ℝ 0 1 - G.adjMatrix ℝ 0 2 - G.adjMatrix ℝ 1 2
        + ((G.neighborFinset 0 ∩ G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ) = -3 := by
    rw [hE, h01, h02, h12, h012, ha01, ha02, ha12]
    norm_num
  refine ⟨hM, hlit, ?_⟩
  rw [hM, hlit]
  norm_num

private def pathFourGraph : SimpleGraph (Fin 4) where
  Adj x y :=
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (rw [h1] at h2; cases h2)⟩

private instance instDecidableRelPathFourGraphAdj : DecidableRel pathFourGraph.Adj := by
  intro x y
  dsimp [pathFourGraph]
  infer_instance

/-- Four-vertex planar path `P₄` (`N = 4 > 3`) counterexample refuting the literal three-node
edge-count formula with unsubtracted neighbor intersections: merging `0, 1, 2` leaves `1` edge,
whereas the literal formula evaluates to `0`. -/
theorem erratum_three_node_edgeCount_path4_counterexample :
    ∃ G : SimpleGraph (Fin 4), ∃ _ : DecidableRel G.Adj,
      ((mergeThreeNodes G 0 1 2).edgeFinset.card : ℝ) = 1 ∧
      (G.edgeFinset.card : ℝ)
        - ((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ)
        - ((G.neighborFinset 0 ∩ G.neighborFinset 2).card : ℝ)
        - ((G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ)
        - G.adjMatrix ℝ 0 1 - G.adjMatrix ℝ 0 2 - G.adjMatrix ℝ 1 2
        + ((G.neighborFinset 0 ∩ G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ) = 0 := by
  refine ⟨pathFourGraph, instDecidableRelPathFourGraphAdj, ?_⟩
  have hE : pathFourGraph.edgeFinset.card = 3 := by decide
  have ha01 : pathFourGraph.adjMatrix ℝ 0 1 = 1 := by
    rw [SimpleGraph.adjMatrix_apply]; simp [pathFourGraph]
  have ha02 : pathFourGraph.adjMatrix ℝ 0 2 = 0 := by
    rw [SimpleGraph.adjMatrix_apply]; simp [pathFourGraph]
  have ha12 : pathFourGraph.adjMatrix ℝ 1 2 = 1 := by
    rw [SimpleGraph.adjMatrix_apply]; simp [pathFourGraph]
  constructor
  · have hlaw := edgeCount_mergeThreeNodes pathFourGraph (u := (0 : Fin 4)) (v := 1) (w := 2)
      (by decide) (by decide) (by decide)
    dsimp only at hlaw
    have he01 : ((pathFourGraph.neighborFinset 0 \ {0, 1, 2}) ∩
        (pathFourGraph.neighborFinset 1 \ {0, 1, 2})).card = 0 := by decide
    have he02 : ((pathFourGraph.neighborFinset 0 \ {0, 1, 2}) ∩
        (pathFourGraph.neighborFinset 2 \ {0, 1, 2})).card = 0 := by decide
    have he12 : ((pathFourGraph.neighborFinset 1 \ {0, 1, 2}) ∩
        (pathFourGraph.neighborFinset 2 \ {0, 1, 2})).card = 0 := by decide
    have he012 : ((pathFourGraph.neighborFinset 0 \ {0, 1, 2}) ∩
        (pathFourGraph.neighborFinset 1 \ {0, 1, 2}) ∩
        (pathFourGraph.neighborFinset 2 \ {0, 1, 2})).card = 0 := by decide
    rw [hlaw, hE, he01, he02, he12, he012, ha01, ha02, ha12]
    norm_num
  · have h01 : (pathFourGraph.neighborFinset 0 ∩ pathFourGraph.neighborFinset 1).card = 0 := by
      decide
    have h02 : (pathFourGraph.neighborFinset 0 ∩ pathFourGraph.neighborFinset 2).card = 1 := by
      decide
    have h12 : (pathFourGraph.neighborFinset 1 ∩ pathFourGraph.neighborFinset 2).card = 0 := by
      decide
    have h012 : (pathFourGraph.neighborFinset 0 ∩ pathFourGraph.neighborFinset 1 ∩
        pathFourGraph.neighborFinset 2).card = 0 := by decide
    rw [hE, h01, h02, h12, h012, ha01, ha02, ha12]
    norm_num

private def singleEdgeFourGraph : SimpleGraph (Fin 4) where
  Adj x y := (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1] at h2; cases h2)⟩

private instance instDecidableRelSingleEdgeFourGraphAdj :
    DecidableRel singleEdgeFourGraph.Adj := by
  intro x y
  dsimp [singleEdgeFourGraph]
  infer_instance

/-- Counterexample on a four-vertex graph with a single edge `(0, 3)` where the three merged
vertices `{0, 1, 2}` have no internal edges and no common neighbors (so the literal edge-count
formula holds), yet the literal three-node average-degree formula with prefactor
`1 + 1 / (N - 2)` evaluates to `3 / 4` instead of the true post-merger average degree `1`. -/
theorem erratum_three_node_avgDegree_factor :
    ∃ G : SimpleGraph (Fin 4), ∃ _ : DecidableRel G.Adj,
      ((mergeThreeNodes G 0 1 2).edgeFinset.card : ℝ) =
        (G.edgeFinset.card : ℝ)
          - ((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ)
          - ((G.neighborFinset 0 ∩ G.neighborFinset 2).card : ℝ)
          - ((G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ)
          - G.adjMatrix ℝ 0 1 - G.adjMatrix ℝ 0 2 - G.adjMatrix ℝ 1 2
          + ((G.neighborFinset 0 ∩ G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ) ∧
      avgDegree (mergeThreeNodes G 0 1 2) = 1 ∧
      (1 + 1 / ((Fintype.card (Fin 4) : ℝ) - 2)) * avgDegree G -
        2 * ((((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ) +
            ((G.neighborFinset 0 ∩ G.neighborFinset 2).card : ℝ) +
            ((G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ) +
            G.adjMatrix ℝ 0 1 + G.adjMatrix ℝ 0 2 + G.adjMatrix ℝ 1 2 -
            ((G.neighborFinset 0 ∩ G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ)) /
          ((Fintype.card (Fin 4) : ℝ) - 2)) = 3 / 4 ∧
      avgDegree (mergeThreeNodes G 0 1 2) ≠
        (1 + 1 / ((Fintype.card (Fin 4) : ℝ) - 2)) * avgDegree G -
          2 * ((((G.neighborFinset 0 ∩ G.neighborFinset 1).card : ℝ) +
              ((G.neighborFinset 0 ∩ G.neighborFinset 2).card : ℝ) +
              ((G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ) +
              G.adjMatrix ℝ 0 1 + G.adjMatrix ℝ 0 2 + G.adjMatrix ℝ 1 2 -
              ((G.neighborFinset 0 ∩ G.neighborFinset 1 ∩ G.neighborFinset 2).card : ℝ)) /
            ((Fintype.card (Fin 4) : ℝ) - 2)) := by
  refine ⟨singleEdgeFourGraph, instDecidableRelSingleEdgeFourGraphAdj, ?_⟩
  have hE : singleEdgeFourGraph.edgeFinset.card = 1 := by decide
  have h01 : (singleEdgeFourGraph.neighborFinset 0 ∩
      singleEdgeFourGraph.neighborFinset 1).card = 0 := by decide
  have h02 : (singleEdgeFourGraph.neighborFinset 0 ∩
      singleEdgeFourGraph.neighborFinset 2).card = 0 := by decide
  have h12 : (singleEdgeFourGraph.neighborFinset 1 ∩
      singleEdgeFourGraph.neighborFinset 2).card = 0 := by decide
  have h012 : (singleEdgeFourGraph.neighborFinset 0 ∩
      singleEdgeFourGraph.neighborFinset 1 ∩
      singleEdgeFourGraph.neighborFinset 2).card = 0 := by decide
  have he01 : ((singleEdgeFourGraph.neighborFinset 0 \ {0, 1, 2}) ∩
      (singleEdgeFourGraph.neighborFinset 1 \ {0, 1, 2})).card = 0 := by decide
  have he02 : ((singleEdgeFourGraph.neighborFinset 0 \ {0, 1, 2}) ∩
      (singleEdgeFourGraph.neighborFinset 2 \ {0, 1, 2})).card = 0 := by decide
  have he12 : ((singleEdgeFourGraph.neighborFinset 1 \ {0, 1, 2}) ∩
      (singleEdgeFourGraph.neighborFinset 2 \ {0, 1, 2})).card = 0 := by decide
  have he012 : ((singleEdgeFourGraph.neighborFinset 0 \ {0, 1, 2}) ∩
      (singleEdgeFourGraph.neighborFinset 1 \ {0, 1, 2}) ∩
      (singleEdgeFourGraph.neighborFinset 2 \ {0, 1, 2})).card = 0 := by decide
  have ha01 : singleEdgeFourGraph.adjMatrix ℝ 0 1 = 0 := by
    rw [SimpleGraph.adjMatrix_apply]; simp [singleEdgeFourGraph]
  have ha02 : singleEdgeFourGraph.adjMatrix ℝ 0 2 = 0 := by
    rw [SimpleGraph.adjMatrix_apply]; simp [singleEdgeFourGraph]
  have ha12 : singleEdgeFourGraph.adjMatrix ℝ 1 2 = 0 := by
    rw [SimpleGraph.adjMatrix_apply]; simp [singleEdgeFourGraph]
  have hM : ((mergeThreeNodes singleEdgeFourGraph 0 1 2).edgeFinset.card : ℝ) = 1 := by
    have hlaw := edgeCount_mergeThreeNodes singleEdgeFourGraph
      (u := (0 : Fin 4)) (v := 1) (w := 2) (by decide) (by decide) (by decide)
    dsimp only at hlaw
    rw [hlaw, hE, he01, he02, he12, he012, ha01, ha02, ha12]
    norm_num
  have havgG : avgDegree singleEdgeFourGraph = 1 / 2 := by
    rw [avgDegree_def, hE]; norm_num
  have havgM : avgDegree (mergeThreeNodes singleEdgeFourGraph 0 1 2) = 1 := by
    have hlaw := avgDegree_mergeThreeNodes singleEdgeFourGraph
      (u := (0 : Fin 4)) (v := 1) (w := 2) (by decide) (by decide) (by decide)
    dsimp only at hlaw
    rw [hlaw, havgG, he01, he02, he12, he012, ha01, ha02, ha12]
    norm_num
  have hlit :
      (1 + 1 / ((Fintype.card (Fin 4) : ℝ) - 2)) * avgDegree singleEdgeFourGraph -
        2 * ((((singleEdgeFourGraph.neighborFinset 0 ∩
            singleEdgeFourGraph.neighborFinset 1).card : ℝ) +
          ((singleEdgeFourGraph.neighborFinset 0 ∩
            singleEdgeFourGraph.neighborFinset 2).card : ℝ) +
          ((singleEdgeFourGraph.neighborFinset 1 ∩
            singleEdgeFourGraph.neighborFinset 2).card : ℝ) +
          singleEdgeFourGraph.adjMatrix ℝ 0 1 + singleEdgeFourGraph.adjMatrix ℝ 0 2 +
          singleEdgeFourGraph.adjMatrix ℝ 1 2 -
          ((singleEdgeFourGraph.neighborFinset 0 ∩ singleEdgeFourGraph.neighborFinset 1 ∩
            singleEdgeFourGraph.neighborFinset 2).card : ℝ)) /
          ((Fintype.card (Fin 4) : ℝ) - 2)) = 3 / 4 := by
    rw [havgG, h01, h02, h12, h012, ha01, ha02, ha12]
    norm_num
  refine ⟨?_, havgM, hlit, ?_⟩
  · rw [hM, hE, h01, h02, h12, h012, ha01, ha02, ha12]
    norm_num
  · rw [havgM, hlit]
    norm_num

end ThreeNodeMerger

end

end Papers.arxiv_2311_06041
