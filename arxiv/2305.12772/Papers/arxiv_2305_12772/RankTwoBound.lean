module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12772.RankTwoSupport

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Contradiction and the `r = 2` Minimum-Degree Bound

Final bipartite contradiction and Theorem  in Section 2.3 (`r = 2`)
of `arXiv:2305.12772`, proved under standard Lean axioms. Given that `G 2` (`G₃`) is bipartite
(`isBipartite_two_two` in `RankTwoSupport.lean`) with bipartition $V = A \sqcup B$ satisfying
$|A| \ge |B|$:

1. **Colour-`1` neighbours in both parts (`exists_adj_zero_both_parts_two`)**: every vertex has a
   `G 0`-neighbour in `A` and a `G 0`-neighbour in `B`.
2. **Upper bound $\delta(G_3) < |V|/4$ (`minDegree_two_lt_quarter_two`)**: ruling out colour-`2`
   edges across $A \times B$ when $\delta(G_3) \ge |V|/4$ yields
   $\delta(G_2) + \delta(G_3) \le |V|/2$, a contradiction.
3. **Common colour-`3` neighbours within parts (`exists_common_adj_two_of_same_part_two`)**: any
   two vertices in the same part share a common `G 2`-neighbour.
4. **High-degree averaging and Theorem
   (`exists_adj_one_part_gt_sub_minDegree_two`, `minDegree_add_le_two_thirds_of_isGallai`,
   `forcingMinDegreeBound_two`)**: averaging colour-`2` neighbourhoods over $B$ yields a vertex
   $c \in A$ with $|N_{G_2}(c) \cap B| > |B| - \delta(G_3)$, contradicting disjointness from
   $N_{G_3}(a) \subseteq B$ for a `G 0`-neighbour $a \in A$ of $c$, establishing
   $\delta(G_2) + \delta(G_3) \le 2|V|/3$ and `ForcingMinDegreeBound 2`.

## Main declarations

* `Papers.arxiv_2305_12772.exists_adj_zero_both_parts_two`
* `Papers.arxiv_2305_12772.minDegree_two_lt_quarter_two`
* `Papers.arxiv_2305_12772.exists_common_adj_two_of_same_part_two`
* `Papers.arxiv_2305_12772.exists_adj_one_part_gt_sub_minDegree_two`
* `Papers.arxiv_2305_12772.minDegree_add_le_two_thirds_of_isGallai`
* `Papers.arxiv_2305_12772.forcingMinDegreeBound_two`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.3, lines 1136–1201):
  - Claim : `exists_adj_zero_both_parts_two`.
  - Claim : `minDegree_two_lt_quarter_two`.
  - Claim : `exists_common_adj_two_of_same_part_two`.
  - Final averaging claim: `exists_adj_one_part_gt_sub_minDegree_two`.
  - Theorem : `minDegree_add_le_two_thirds_of_isGallai` and
    `forcingMinDegreeBound_two`.

## Formalization Notes

* Minor typographical slip in `main.tex` (line 1144, not affecting any theorem or claim
  statement): writes $\delta(G_2) - |N_{G_2}(u)|$ as an intermediate step where
  $|N_{G_2}(u)| - |N_{G_2}(u) \cap A| \ge \delta(G_2) - (|A| - \delta(G_1))$ is intended and
  immediately applied.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Final Bipartite Contradiction and Theorem  -/

/-- Given a bipartition `V = A ⊔ B` of `G 2` (`G₃`) with `#B ≤ #A` in an $r = 2$
counterexample, every vertex `v` has at least one `G 0`-neighbour in `A` and at least one
`G 0`-neighbour in `B`. -/
theorem exists_adj_zero_both_parts_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hcompl : IsCompl A B) (hbip : (G 2).IsBipartiteWith A B)
    (hBA : #B.toFinset ≤ #A.toFinset) (v : V) :
    (∃ a ∈ A, (G 0).Adj v a) ∧ (∃ b ∈ B, (G 0).Adj v b) := by
  classical
  obtain ⟨hmem_V, hpart_card⟩ := isCompl_bipartition_cards hcompl
  obtain ⟨hsum123, _, _⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  have hex_A : ∀ x : V, ∃ a ∈ A, (G 0).Adj x a := fun x ↦ by
    by_contra hno; push Not at hno
    have hsub : (G 0).neighborFinset x ⊆ B.toFinset := fun a ha ↦ Set.mem_toFinset.mpr
      ((hmem_V a).resolve_left fun haA ↦ hno a haA ((mem_neighborFinset _ _ _).mp ha))
    have hc := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    have := (G 0).minDegree_le_degree x
    have h2_r : ((2 * (G 0).minDegree : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega)
    push_cast at h2_r; linarith
  refine ⟨hex_A v, ?_⟩
  by_contra hnoB; push Not at hnoB
  have hv_subA : (G 0).neighborFinset v ⊆ A.toFinset := fun a ha ↦ Set.mem_toFinset.mpr
    ((hmem_V a).resolve_right fun haB ↦ hnoB a haB ((mem_neighborFinset _ _ _).mp ha))
  obtain ⟨u, huv⟩ := ((G 2).degree_pos_iff_exists_adj v).mp
    (lt_of_lt_of_le h3_pos ((G 2).minDegree_le_degree v))
  have hdisj_uA : Disjoint ((G 1).neighborFinset u ∩ A.toFinset) ((G 0).neighborFinset v) :=
    Finset.disjoint_left.mpr fun z hzu hzv ↦ Finset.disjoint_left.mp
      (hG.disjoint_neighborFinset₀₁ huv) hzv (Finset.mem_inter.mp hzu).1
  have hle_A := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_right : (G 1).neighborFinset u ∩ A.toFinset ⊆ A.toFinset) hv_subA)
  rw [Finset.card_union_of_disjoint hdisj_uA, SimpleGraph.card_neighborFinset_eq_degree] at hle_A
  have hsplit_u : #((G 1).neighborFinset u ∩ A.toFinset) +
      #((G 1).neighborFinset u ∩ B.toFinset) = (G 1).degree u := by
    have hd :
        Disjoint ((G 1).neighborFinset u ∩ A.toFinset) ((G 1).neighborFinset u ∩ B.toFinset) :=
      Finset.disjoint_left.mpr fun z hzA hzB ↦ Set.disjoint_left.mp hcompl.disjoint
        (Set.mem_toFinset.mp (Finset.mem_inter.mp hzA).2)
        (Set.mem_toFinset.mp (Finset.mem_inter.mp hzB).2)
    have hu : ((G 1).neighborFinset u ∩ A.toFinset) ∪ ((G 1).neighborFinset u ∩ B.toFinset) =
        (G 1).neighborFinset u := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Set.mem_toFinset]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ (hmem_V z).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩
    rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨w, hwA, huw⟩ := hex_A u
  have hw_subB : (G 2).neighborFinset w ⊆ B.toFinset := fun z hz ↦
    Set.mem_toFinset.mpr (hbip.mem_of_mem_adj hwA ((mem_neighborFinset _ _ _).mp hz))
  have hdisj_wB : Disjoint ((G 1).neighborFinset u ∩ B.toFinset) ((G 2).neighborFinset w) :=
    Finset.disjoint_left.mpr fun z hzu hzw ↦ Finset.disjoint_left.mp
      (hG.disjoint_neighborFinset₁₂ huw) (Finset.mem_inter.mp hzu).1 hzw
  have hle_B := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_right : (G 1).neighborFinset u ∩ B.toFinset ⊆ B.toFinset) hw_subB)
  rw [Finset.card_union_of_disjoint hdisj_wB, SimpleGraph.card_neighborFinset_eq_degree] at hle_B
  have := (G 0).minDegree_le_degree v; have := (G 1).minDegree_le_degree u
  have := (G 2).minDegree_le_degree w; omega

/-- In an $r = 2$ counterexample, $\delta(G_3) < |V| / 4$. -/
theorem minDegree_two_lt_quarter_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    ((G 2).minDegree : ℝ) < (Fintype.card V : ℝ) / 4 := by
  classical
  by_contra hge; push Not at hge
  obtain ⟨hd2, _, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  obtain ⟨A, B, hcompl, hbip, hBA⟩ :=
    exists_isCompl_isBipartiteWith (isBipartite_two_two G hG h1 h3_pos h32 h23)
  have hBA' : #B.toFinset ≤ #A.toFinset := hBA
  obtain ⟨hmem_V, hpart_card⟩ := isCompl_bipartition_cards hcompl
  have hinf12 := inf_one_two_eq_bot_two G hG h1 h3_pos h32 h23
  have hno_cross1 : ∀ a ∈ A, ∀ b ∈ B, ¬ (G 1).Adj a b := fun a ha b hb hab ↦ by
    have hnot_sub : ¬ ((G 1).neighborFinset a ⊆ B.toFinset) := fun hsub ↦ by
      have hdisj : Disjoint ((G 1).neighborFinset a) ((G 2).neighborFinset a) :=
        Finset.disjoint_left.mpr fun z h1z h2z ↦ by
          have hbot : (G 1 ⊓ G 2).Adj a z :=
            ⟨(mem_neighborFinset _ _ _).mp h1z, (mem_neighborFinset _ _ _).mp h2z⟩
          rw [hinf12] at hbot; exact hbot
      have ha2_sub : (G 2).neighborFinset a ⊆ B.toFinset := fun z hz ↦
        Set.mem_toFinset.mpr (hbip.mem_of_mem_adj ha ((mem_neighborFinset _ _ _).mp hz))
      have hle_B := Finset.card_le_card (Finset.union_subset hsub ha2_sub)
      rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hle_B
      have := (G 1).minDegree_le_degree a; have := (G 2).minDegree_le_degree a
      have hle_r : ((2 * ((G 1).minDegree + (G 2).minDegree) : ℕ) : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (by omega : 2 * ((G 1).minDegree + (G 2).minDegree) ≤ Fintype.card V)
      push_cast at hle_r; linarith
    obtain ⟨a', haa', ha'_notB⟩ := Finset.not_subset.mp hnot_sub
    have ha'A : a' ∈ A := (hmem_V a').resolve_right (fun h ↦ ha'_notB (Set.mem_toFinset.mpr h))
    have ha'2_sub : (G 2).neighborFinset a' ⊆ B.toFinset := fun z hz ↦
      Set.mem_toFinset.mpr (hbip.mem_of_mem_adj ha'A ((mem_neighborFinset _ _ _).mp hz))
    have hb2_sub : (G 2).neighborFinset b ⊆ A.toFinset := fun z hz ↦
      Set.mem_toFinset.mpr (hbip.mem_of_mem_adj' hb ((mem_neighborFinset _ _ _).mp hz).symm)
    have h2_disj : Disjoint ((G 2).neighborFinset a') ((G 2).neighborFinset b) :=
      Finset.disjoint_left.mpr fun z hza' hzb ↦ Set.disjoint_right.mp hcompl.disjoint
        (Set.mem_toFinset.mp (ha'2_sub hza')) (Set.mem_toFinset.mp (hb2_sub hzb))
    have hle := sum_three_deg_le_card_r
      (hG.disjoint_neighborFinset₀₂ ((mem_neighborFinset _ _ _).mp haa'))
      (hG.disjoint_neighborFinset₀₂ hab) h2_disj
    linarith
  have hA_ne : A.Nonempty := by
    have := two_le_card_of_minDegree_pos (G 2) h3_pos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #A.toFinset)
    exact ⟨a, Set.mem_toFinset.mp ha⟩
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨b₀, ha₀b₀⟩ := ((G 2).degree_pos_iff_exists_adj a₀).mp
    (lt_of_lt_of_le h3_pos ((G 2).minDegree_le_degree a₀))
  have hb₀ : b₀ ∈ B := hbip.mem_of_mem_adj ha₀ ha₀b₀
  have hb₀1_sub : (G 1).neighborFinset b₀ ⊆ B.toFinset := fun z hz ↦ Set.mem_toFinset.mpr
    ((hmem_V z).resolve_left fun hzA ↦
      hno_cross1 z hzA b₀ hb₀ ((mem_neighborFinset _ _ _).mp hz).symm)
  have hB_ge : (G 1).minDegree ≤ #B.toFinset := by
    have hc := Finset.card_le_card hb₀1_sub; rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact le_trans ((G 1).minDegree_le_degree b₀) hc
  obtain ⟨a₁, ha₁A, hb₀a₁⟩ := (exists_adj_zero_both_parts_two G hG h1 h3_pos h32 h23 hcompl hbip
    hBA' b₀).1
  have ha₁1_sub : (G 1).neighborFinset a₁ ⊆ A.toFinset := fun z hz ↦ Set.mem_toFinset.mpr
    ((hmem_V z).resolve_right fun hzB ↦
      hno_cross1 a₁ ha₁A z hzB ((mem_neighborFinset _ _ _).mp hz))
  have hb₀2_sub : (G 2).neighborFinset b₀ ⊆ A.toFinset := fun z hz ↦
    Set.mem_toFinset.mpr (hbip.mem_of_mem_adj' hb₀ ((mem_neighborFinset _ _ _).mp hz).symm)
  have hA_ge : (G 1).minDegree + (G 2).minDegree ≤ #A.toFinset := by
    have hle_A := Finset.card_le_card (Finset.union_subset ha₁1_sub hb₀2_sub)
    rw [Finset.card_union_of_disjoint (hG.disjoint_neighborFinset₁₂ hb₀a₁.symm),
      SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hle_A
    have := (G 1).minDegree_le_degree a₁; have := (G 2).minDegree_le_degree b₀; omega
  have htot_r : (((G 1).minDegree + ((G 1).minDegree + (G 2).minDegree) : ℕ) : ℝ) ≤
      Fintype.card V := by
    exact_mod_cast (by omega : (G 1).minDegree + ((G 1).minDegree +
      (G 2).minDegree) ≤ Fintype.card V)
  push_cast at htot_r; linarith

/-- Given a bipartition `V = A ⊔ B` of `G 2` (`G₃`) with `#B ≤ #A` in an $r = 2$ counterexample,
any two vertices in the same part (`A` or `B`) share a common `G 2`-neighbour. -/
theorem exists_common_adj_two_of_same_part_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hcompl : IsCompl A B) (hbip : (G 2).IsBipartiteWith A B)
    (hBA : #B.toFinset ≤ #A.toFinset) {u v : V} (hsame : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    ∃ w : V, (G 2).Adj u w ∧ (G 2).Adj v w := by
  classical
  obtain ⟨_, hsum233, _⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  have hw₀ : ∃ w₀ : V, (G 0).Adj u w₀ ∧ (G 0).Adj v w₀ := by
    have hnd : ¬ Disjoint ((G 0).neighborFinset u) ((G 0).neighborFinset v) := fun hd ↦ by
      have hle := Finset.card_le_univ ((G 0).neighborFinset u ∪ (G 0).neighborFinset v)
      rw [Finset.card_union_of_disjoint hd, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := (G 0).minDegree_le_degree u; have := (G 0).minDegree_le_degree v
      have h2_r : ((2 * (G 0).minDegree : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega)
      push_cast at h2_r; linarith
    obtain ⟨w₀, hwu, hwv⟩ := Finset.not_disjoint_iff.mp hnd
    exact ⟨w₀, (mem_neighborFinset _ _ _).mp hwu, (mem_neighborFinset _ _ _).mp hwv⟩
  obtain ⟨w₀, huw₀, hvw₀⟩ := hw₀
  have hz : ∃ z : V, (G 0).Adj w₀ z ∧ Disjoint ((G 2).neighborFinset z) ((G 2).neighborFinset u) ∧
      Disjoint ((G 2).neighborFinset z) ((G 2).neighborFinset v) := by
    have hboth := exists_adj_zero_both_parts_two G hG h1 h3_pos h32 h23 hcompl hbip hBA w₀
    rcases hsame with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
    · obtain ⟨b, hbB, hw₀b⟩ := hboth.2
      refine ⟨b, hw₀b, Finset.disjoint_left.mpr fun t htb htu ↦ ?_,
          Finset.disjoint_left.mpr fun t htb htv ↦ ?_⟩
      · exact Set.disjoint_left.mp hcompl.disjoint
          (hbip.mem_of_mem_adj' hbB ((mem_neighborFinset _ _ _).mp htb).symm)
          (hbip.mem_of_mem_adj huA ((mem_neighborFinset _ _ _).mp htu))
      · exact Set.disjoint_left.mp hcompl.disjoint
          (hbip.mem_of_mem_adj' hbB ((mem_neighborFinset _ _ _).mp htb).symm)
          (hbip.mem_of_mem_adj hvA ((mem_neighborFinset _ _ _).mp htv))
    · obtain ⟨a, haA, hw₀a⟩ := hboth.1
      refine ⟨a, hw₀a, Finset.disjoint_left.mpr fun t hta htu ↦ ?_,
          Finset.disjoint_left.mpr fun t hta htv ↦ ?_⟩
      · exact Set.disjoint_right.mp hcompl.disjoint
          (hbip.mem_of_mem_adj haA ((mem_neighborFinset _ _ _).mp hta))
          (hbip.mem_of_mem_adj' huB ((mem_neighborFinset _ _ _).mp htu).symm)
      · exact Set.disjoint_right.mp hcompl.disjoint
          (hbip.mem_of_mem_adj haA ((mem_neighborFinset _ _ _).mp hta))
          (hbip.mem_of_mem_adj' hvB ((mem_neighborFinset _ _ _).mp htv).symm)
  obtain ⟨z, hw₀z, hdzu, hdzv⟩ := hz
  by_contra hno; push Not at hno
  have hduv : Disjoint ((G 2).neighborFinset u) ((G 2).neighborFinset v) :=
    Finset.disjoint_left.mpr fun w hwu hwv ↦ hno w ((mem_neighborFinset _ _ _).mp hwu)
      ((mem_neighborFinset _ _ _).mp hwv)
  have hle := sum_four_disjoint_le (hG.disjoint_neighborFinset₁₂ hw₀z)
    (hG.disjoint_neighborFinset₁₂ huw₀.symm) (hG.disjoint_neighborFinset₁₂ hvw₀.symm)
    hdzu hdzv hduv
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
  have := (G 1).minDegree_le_degree w₀; have := (G 2).minDegree_le_degree z
  have := (G 2).minDegree_le_degree u; have := (G 2).minDegree_le_degree v; omega

/-- Given a bipartition `V = A ⊔ B` of `G 2` (`G₃`) with `#B ≤ #A` and `b ∈ B` in an $r = 2$
counterexample, there exists `c ∈ (G 1).neighborFinset b ∩ A.toFinset` such that
`(#B.toFinset : ℝ) - (G 2).minDegree < #((G 1).neighborFinset c ∩ B.toFinset)`. -/
theorem exists_adj_one_part_gt_sub_minDegree_two {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hcompl : IsCompl A B) (hbip : (G 2).IsBipartiteWith A B)
    (hBA : #B.toFinset ≤ #A.toFinset) {b : V} (hb : b ∈ B) :
    ∃ c ∈ (G 1).neighborFinset b ∩ A.toFinset,
      (#B.toFinset : ℝ) - (G 2).minDegree < #((G 1).neighborFinset c ∩ B.toFinset) := by
  classical
  obtain ⟨_, hd2_max, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  have hd3_lt : ((G 2).minDegree : ℝ) < (Fintype.card V : ℝ) / 4 :=
    minDegree_two_lt_quarter_two G hG h1 h3_pos h32 h23
  have hd2_gt512 : 5 * (Fintype.card V : ℝ) / 12 < (G 1).minDegree := by linarith
  have hd2_lt_half : ((G 1).minDegree : ℝ) < (Fintype.card V : ℝ) / 2 :=
    lt_of_le_of_lt (by exact_mod_cast (G 1).minDegree_le_maxDegree) hd2_max
  obtain ⟨hmem_V, hpart_card⟩ := isCompl_bipartition_cards hcompl
  let fC : Finset V := (G 1).neighborFinset b ∩ A.toFinset
  have hC_gt : (Fintype.card V : ℝ) / 6 < #fC := by
    obtain ⟨a, haA, hba0⟩ := (exists_adj_zero_both_parts_two G hG h1 h3_pos h32 h23 hcompl hbip
      hBA b).1
    have ha2_sub : (G 2).neighborFinset a ⊆ B.toFinset := fun z hz ↦
      Set.mem_toFinset.mpr (hbip.mem_of_mem_adj haA ((mem_neighborFinset _ _ _).mp hz))
    have hdisj : Disjoint ((G 1).neighborFinset b ∩ B.toFinset) ((G 2).neighborFinset a) :=
      Finset.disjoint_left.mpr fun z hzb hza ↦
        Finset.disjoint_left.mp (hG.disjoint_neighborFinset₁₂ hba0)
          (Finset.mem_inter.mp hzb).1 hza
    have hle_B := Finset.card_le_card (Finset.union_subset
      (Finset.inter_subset_right : (G 1).neighborFinset b ∩ B.toFinset ⊆ B.toFinset) ha2_sub)
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hle_B
    have hsplit : #fC + #((G 1).neighborFinset b ∩ B.toFinset) = (G 1).degree b := by
      have hd : Disjoint fC ((G 1).neighborFinset b ∩ B.toFinset) :=
        Finset.disjoint_left.mpr fun z hzA hzB ↦ Set.disjoint_left.mp hcompl.disjoint
          (Set.mem_toFinset.mp (Finset.mem_inter.mp hzA).2)
          (Set.mem_toFinset.mp (Finset.mem_inter.mp hzB).2)
      have hu : fC ∪ ((G 1).neighborFinset b ∩ B.toFinset) = (G 1).neighborFinset b := by
        ext z; simp only [fC, Finset.mem_union, Finset.mem_inter, Set.mem_toFinset]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ (hmem_V z).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩
      rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
    have := (G 1).minDegree_le_degree b; have := (G 2).minDegree_le_degree a
    have hle_r : ((#((G 1).neighborFinset b ∩ B.toFinset) + (G 2).minDegree : ℕ) : ℝ) ≤
        #B.toFinset := by
      exact_mod_cast (by omega : #((G 1).neighborFinset b ∩ B.toFinset) +
        (G 2).minDegree ≤ #B.toFinset)
    have hB_le_half : (#B.toFinset : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have hr : ((#A.toFinset + #B.toFinset : ℕ) : ℝ) = Fintype.card V := by
        exact_mod_cast hpart_card
      have hBAr : (#B.toFinset : ℝ) ≤ #A.toFinset := by exact_mod_cast hBA
      push_cast at hr; linarith
    have hs_r : ((#fC + #((G 1).neighborFinset b ∩ B.toFinset) : ℕ) : ℝ) = (G 1).degree b := by
      exact_mod_cast hsplit
    have hdb_r : ((G 1).minDegree : ℝ) ≤ (G 1).degree b := by
      exact_mod_cast (G 1).minDegree_le_degree b
    push_cast at hle_r hs_r; linarith
  have hC_pos : (0 : ℝ) < #fC := by
    have := two_le_card_of_minDegree_pos (G 2) h3_pos; linarith
  have hB_deg : ∀ b' ∈ B.toFinset,
      (#fC : ℝ) + (G 1).minDegree - (Fintype.card V : ℝ) / 2 <
        #((G 1).neighborFinset b' ∩ fC) := by
    intro b' hb'
    obtain ⟨w, hbw, hb'w⟩ := exists_common_adj_two_of_same_part_two G hG h1 h3_pos h32 h23
      hcompl hbip hBA (Or.inr ⟨hb, Set.mem_toFinset.mp hb'⟩)
    have hdisj_w : Disjoint (fC ∪ (G 1).neighborFinset b') ((G 0).neighborFinset w) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun z hzc hzw ↦ Finset.disjoint_left.mp
            (hG.disjoint_neighborFinset₀₁ hbw.symm) hzw (Finset.mem_inter.mp hzc).1,
          (hG.disjoint_neighborFinset₀₁ hb'w.symm).symm⟩
    have hle_u := Finset.card_le_univ ((fC ∪ (G 1).neighborFinset b') ∪ (G 0).neighborFinset w)
    rw [Finset.card_union_of_disjoint hdisj_w, SimpleGraph.card_neighborFinset_eq_degree] at hle_u
    have hie := Finset.card_union_add_card_inter fC ((G 1).neighborFinset b')
    rw [Finset.inter_comm fC _, SimpleGraph.card_neighborFinset_eq_degree] at hie
    have hle_r : ((#(fC ∪ (G 1).neighborFinset b') + (G 0).degree w : ℕ) : ℝ) ≤
        Fintype.card V := by exact_mod_cast hle_u
    have hie_r : ((#(fC ∪ (G 1).neighborFinset b') + #((G 1).neighborFinset b' ∩ fC) : ℕ) : ℝ) =
        (#fC + (G 1).degree b' : ℕ) := by exact_mod_cast hie
    have : ((G 0).minDegree : ℝ) ≤ (G 0).degree w := by exact_mod_cast (G 0).minDegree_le_degree w
    have : ((G 1).minDegree : ℝ) ≤ (G 1).degree b' := by
      exact_mod_cast (G 1).minDegree_le_degree b'
    push_cast at hle_r hie_r; linarith
  have hB_pos : B.toFinset.Nonempty := ⟨b, Set.mem_toFinset.mpr hb⟩
  have hsum_gt_B : ((#fC : ℝ) + (G 1).minDegree - (Fintype.card V : ℝ) / 2) * #B.toFinset <
      ∑ b' ∈ B.toFinset, (#((G 1).neighborFinset b' ∩ fC) : ℝ) := by
    have hlt := Finset.sum_lt_sum_of_nonempty hB_pos hB_deg
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt
    exact hlt
  have hdisj_CB : Disjoint fC B.toFinset := Finset.disjoint_left.mpr fun z hzC hzB ↦
    Set.disjoint_left.mp hcompl.disjoint (Set.mem_toFinset.mp (Finset.mem_inter.mp hzC).2)
      (Set.mem_toFinset.mp hzB)
  have hdc : ∑ c ∈ fC, #((G 1).neighborFinset c ∩ B.toFinset) =
      ∑ b' ∈ B.toFinset, #((G 1).neighborFinset b' ∩ fC) := by
    have h1 : ∀ c, #((G 1).neighborFinset c ∩ B.toFinset) =
        ∑ b' ∈ B.toFinset, if (G 1).Adj c b' then 1 else 0 := fun c ↦ by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1; ext b'; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    have h2 : ∀ b', #((G 1).neighborFinset b' ∩ fC) =
        ∑ c ∈ fC, if (G 1).Adj c b' then 1 else 0 := fun b' ↦ by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1; ext c; simp [Finset.mem_inter, mem_neighborFinset, and_comm, adj_comm]
    simp_rw [h1, h2]; exact Finset.sum_comm
  have hsum_gt_C : (#B.toFinset - ((G 2).minDegree : ℝ)) * #fC <
      ∑ c ∈ fC, (#((G 1).neighborFinset c ∩ B.toFinset) : ℝ) := by
    have hB_le_half : (#B.toFinset : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have hr : ((#A.toFinset + #B.toFinset : ℕ) : ℝ) = Fintype.card V := by
        exact_mod_cast hpart_card
      have hBAr : (#B.toFinset : ℝ) ≤ #A.toFinset := by exact_mod_cast hBA
      push_cast at hr; linarith
    have hstep1 : ((G 1).minDegree - (Fintype.card V : ℝ) / 2) * (Fintype.card V / 2) ≤
        ((G 1).minDegree - (Fintype.card V : ℝ) / 2) * #B.toFinset :=
      mul_le_mul_of_nonpos_left hB_le_half (by linarith)
    have hstep2 : ((G 2).minDegree : ℝ) * (Fintype.card V / 6) ≤ (G 2).minDegree * #fC :=
      mul_le_mul_of_nonneg_left (le_of_lt hC_gt) (by positivity)
    have hsum_dc : ∑ c ∈ fC, (#((G 1).neighborFinset c ∩ B.toFinset) : ℝ) =
        ∑ b' ∈ B.toFinset, (#((G 1).neighborFinset b' ∩ fC) : ℝ) := by
      rw [← Nat.cast_sum, hdc, Nat.cast_sum]
    rw [hsum_dc]
    have h_alg : (#B.toFinset - ((G 2).minDegree : ℝ)) * #fC ≤
        ((#fC : ℝ) + (G 1).minDegree - (Fintype.card V : ℝ) / 2) * #B.toFinset := by nlinarith
    exact lt_of_le_of_lt h_alg hsum_gt_B
  by_contra hno; push Not at hno
  have hle_sum : ∑ c ∈ fC, (#((G 1).neighborFinset c ∩ B.toFinset) : ℝ) ≤
      (#B.toFinset - ((G 2).minDegree : ℝ)) * #fC := by
    calc ∑ c ∈ fC, (#((G 1).neighborFinset c ∩ B.toFinset) : ℝ)
        ≤ ∑ _c ∈ fC, ((#B.toFinset : ℝ) - (G 2).minDegree) := Finset.sum_le_sum hno
      _ = ((#B.toFinset : ℝ) - (G 2).minDegree) * #fC := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- Theorem : in a Gallai `3`-colouring template `G` on `V` with
$\delta(G_1) > |V|/2$ and $\delta(G_2) \ge \delta(G_3) > 0$, we have
$\delta(G_2) + \delta(G_3) \le 2|V|/3$. -/
theorem minDegree_add_le_two_thirds_of_isGallai {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree) (h32 : (G 2).minDegree ≤ (G 1).minDegree) :
    ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ 2 * Fintype.card V / 3 := by
  classical
  by_contra h23; push Not at h23
  obtain ⟨A, B, hcompl, hbip, hBA⟩ :=
    exists_isCompl_isBipartiteWith (isBipartite_two_two G hG h1 h3_pos h32 h23)
  have hBA' : #B.toFinset ≤ #A.toFinset := hBA
  have hB_ne : B.Nonempty := by
    have hdisj : Disjoint A.toFinset B.toFinset := Set.disjoint_toFinset.mpr hcompl.disjoint
    obtain ⟨_, hpart_card⟩ := isCompl_bipartition_cards hcompl
    have hA_ne : A.Nonempty := by
      have := two_le_card_of_minDegree_pos (G 2) h3_pos
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #A.toFinset)
      exact ⟨a, Set.mem_toFinset.mp ha⟩
    obtain ⟨a₀, ha₀⟩ := hA_ne
    obtain ⟨b₀, hab₀⟩ := ((G 2).degree_pos_iff_exists_adj a₀).mp
      (lt_of_lt_of_le h3_pos ((G 2).minDegree_le_degree a₀))
    exact ⟨b₀, hbip.mem_of_mem_adj ha₀ hab₀⟩
  obtain ⟨b, hb⟩ := hB_ne
  obtain ⟨c, hc_mem, hc_gt⟩ :=
    exists_adj_one_part_gt_sub_minDegree_two G hG h1 h3_pos h32 h23 hcompl hbip hBA' hb
  have hcA : c ∈ A := Set.mem_toFinset.mp (Finset.mem_inter.mp hc_mem).2
  obtain ⟨a, haA, hca0⟩ := (exists_adj_zero_both_parts_two G hG h1 h3_pos h32 h23 hcompl hbip
    hBA' c).1
  have ha2_sub : (G 2).neighborFinset a ⊆ B.toFinset := fun z hz ↦
    Set.mem_toFinset.mpr (hbip.mem_of_mem_adj haA ((mem_neighborFinset _ _ _).mp hz))
  have hdisj : Disjoint ((G 1).neighborFinset c ∩ B.toFinset) ((G 2).neighborFinset a) :=
    Finset.disjoint_left.mpr fun z hzc hza ↦
      Finset.disjoint_left.mp (hG.disjoint_neighborFinset₁₂ hca0) (Finset.mem_inter.mp hzc).1 hza
  have hle_B := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_right : (G 1).neighborFinset c ∩ B.toFinset ⊆ B.toFinset) ha2_sub)
  rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hle_B
  have hle_r : ((#((G 1).neighborFinset c ∩ B.toFinset) + (G 2).minDegree : ℕ) : ℝ) ≤
      #B.toFinset := by
    exact_mod_cast le_trans (Nat.add_le_add_left ((G 2).minDegree_le_degree a) _) hle_B
  push_cast at hle_r; linarith

/-- The inductive minimum-degree bound holds for `r = 2`: `ForcingMinDegreeBound.{u} 2`. -/
theorem forcingMinDegreeBound_two : ForcingMinDegreeBound.{u} 2 := by
  rw [forcingMinDegreeBound_iff]
  intro _ V _ G _ _ _ hG h0_gt h2_pos h3_pos
  have h0_half : (Fintype.card V : ℝ) / 2 < (G 0).minDegree := by
    norm_num at h0_gt; linarith
  have h_goal_num : (2 : ℝ) * Fintype.card V / ((2 : ℕ) + 1) = 2 * Fintype.card V / 3 := by
    norm_num
  rw [h_goal_num]
  by_cases h32 : (G 2).minDegree ≤ (G 1).minDegree
  · exact minDegree_add_le_two_thirds_of_isGallai G hG h0_half h3_pos h32
  · have h23 : (G 1).minDegree ≤ (G 2).minDegree := le_of_lt (not_le.mp h32)
    have hswap := minDegree_add_le_two_thirds_of_isGallai G.swap23 hG.swap23
      (by simpa using h0_half) (by simpa using h2_pos) (by simpa using h23)
    simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two] at hswap
    linarith

end Papers.arxiv_2305_12772
