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

public import Papers.arxiv_2305_12772.LargeRankStructure

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Rank Bipartiteness of `G 1`, Alignment of `G 2`, and Elimination of `r = 3`

Second stage of the Section 2.2 counterexample analysis for `arXiv:2305.12772`
(`arXiv:2305.12772v1`), proved under standard Lean axioms:

1. **Bipartiteness of `G 1` under `G 0 ⊓ G 2 ≠ ⊥` (`isBipartite_one_of_inf_zero_two_ne_bot`)**:
   proves that `G 1` is triangle-free (`cliqueFree_three_one_of_inf_zero_two_ne_bot`), every
   colour-`3` neighbourhood is independent in `G 1` (`isIndepSet_neighborSet_two_of_one`), bounds
   colour-`3` and combined colour-`1`/`3` incidences into a shortest odd cycle of `G 1`
   (`card_neighbor_two_cycle_le_two`, `card_neighbor_zero_add_two_cycle_le`), and rules out odd
   cycles in `G 1` by bounding both `(G 1).minDegree` and `(G 2).minDegree` below `2|V|/(3r)`.
2. **Alignment of `G 2` with a bipartition of `G 1`
   (`le_between_or_between_eq_bot_of_isBipartiteWith`,
   `isBipartiteWith_two_or_between_eq_bot_of_isBipartiteWith`)**: shows no vertex sends colour-`3`
   edges to both parts `A` and `B` (`disjoint_neighborSet_two_parts_of_isBipartiteWith`), proves
   the crossing/internal alignment partition `C ⊔ D` is a $1$-cut
   (`isOneCut_bipartite_alignment_partition`), and deduces that either `G 2` is bipartite on
   `A ⊔ B` or `(G 2).between A B = ⊥`.
3. **Elimination of `r = 3` (`four_le_of_counterexample`)**: combines colour symmetry `swap23` with
   the two alignment alternatives to rule out counterexamples at `r = 3`, establishing `4 ≤ r`.

## Main declarations

* `Papers.arxiv_2305_12772.cliqueFree_three_one_of_inf_zero_two_ne_bot`
* `Papers.arxiv_2305_12772.isIndepSet_neighborSet_two_of_one`
* `Papers.arxiv_2305_12772.card_neighbor_two_cycle_le_two`
* `Papers.arxiv_2305_12772.card_neighbor_zero_add_two_cycle_le`
* `Papers.arxiv_2305_12772.isBipartite_one_of_inf_zero_two_ne_bot`
* `Papers.arxiv_2305_12772.disjoint_neighborSet_two_parts_of_isBipartiteWith`
* `Papers.arxiv_2305_12772.isOneCut_bipartite_alignment_partition`
* `Papers.arxiv_2305_12772.le_between_or_between_eq_bot_of_isBipartiteWith`
* `Papers.arxiv_2305_12772.isBipartiteWith_two_or_between_eq_bot_of_isBipartiteWith`
* `Papers.arxiv_2305_12772.four_le_of_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.2, lines 525–638):
  - Lemma : `isBipartite_one_of_inf_zero_two_ne_bot`
    - Claim :
      `cliqueFree_three_one_of_inf_zero_two_ne_bot`
    - Claim : `isIndepSet_neighborSet_two_of_one`
    - Claim :
      `card_neighbor_two_cycle_le_two`
    - Claim :
      `card_neighbor_zero_add_two_cycle_le`
  - Lemma : `le_between_or_between_eq_bot_of_isBipartiteWith`,
    `isBipartiteWith_two_or_between_eq_bot_of_isBipartiteWith`
    - Claim : `disjoint_neighborSet_two_parts_of_isBipartiteWith`
    - Second claim (`C ⊔ D` is a $1$-cut): `isOneCut_bipartite_alignment_partition`
  - Corollary : `four_le_of_counterexample`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Bipartiteness of `G 1` Under `G 0 ⊓ G 2 ≠ ⊥` -/

section BipartitenessOfOne

/-- Assuming `G 0 ⊓ G 2 ≠ ⊥` in a minimal counterexample with `3 ≤ r`, the colour-`2` graph `G 1`
is triangle-free. -/
theorem cliqueFree_three_one_of_inf_zero_two_ne_bot {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hne02 : G 0 ⊓ G 2 ≠ ⊥) :
    (G 1).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨v₁, v₂, v₃, h12, h13, h23_adj, _⟩ := (G 1).is3Clique_iff.mp ht
  have hmin02 :
      ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 0 ⊓ G 2).minDegree := by
    rcases inf_zero_eq_bot_or_minDegree_gt_of_counterexample G hG hr hIH h1 h2_pos h3_pos h23
      (j := 2) (Or.inr rfl) with hbot | hgt
    · exact False.elim (hne02 hbot)
    · exact hgt
  obtain ⟨_, hd2_gt⟩ :=
    minDegree_gt_of_counterexample G hG (by omega) h1 h2_pos h3_pos h23
  have hdisj_1_2 : Disjoint ((G 0 ⊓ G 2).neighborFinset v₁) ((G 0).neighborFinset v₂) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨_, hw1_2⟩ := (SimpleGraph.inf_adj _ _ _ _).mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hw1)
    rw [SimpleGraph.mem_neighborFinset] at hw2
    exact hG.not_adj₁ hw2.symm hw1_2.symm h12.symm
  have hdisj_1_3 : Disjoint ((G 0 ⊓ G 2).neighborFinset v₁) ((G 2).neighborFinset v₃) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw3
    obtain ⟨hw1_0, _⟩ := (SimpleGraph.inf_adj _ _ _ _).mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hw1)
    rw [SimpleGraph.mem_neighborFinset] at hw3
    exact hG.not_adj₁ hw1_0.symm hw3.symm h13
  have hdisj_2_3 : Disjoint ((G 0).neighborFinset v₂) ((G 2).neighborFinset v₃) :=
    hG.disjoint_neighborFinset₀₂ h23_adj
  have hABC : Disjoint ((G 0 ⊓ G 2).neighborFinset v₁ ∪ (G 0).neighborFinset v₂)
      ((G 2).neighborFinset v₃) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_1_3, hdisj_2_3⟩
  have hcard_le :
      (G 0 ⊓ G 2).degree v₁ + (G 0).degree v₂ + (G 2).degree v₃ ≤ Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 0 ⊓ G 2).neighborFinset v₁ ∪ (G 0).neighborFinset v₂) ∪ (G 2).neighborFinset v₃)
    rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj_1_2,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hd_v₁ : ((G 0 ⊓ G 2).minDegree : ℝ) ≤ (G 0 ⊓ G 2).degree v₁ := by
    exact_mod_cast (G 0 ⊓ G 2).minDegree_le_degree v₁
  have hd_v₂ : ((G 0).minDegree : ℝ) ≤ (G 0).degree v₂ := by
    exact_mod_cast (G 0).minDegree_le_degree v₂
  have hd_v₃ : ((G 2).minDegree : ℝ) ≤ (G 2).degree v₃ := by
    exact_mod_cast (G 2).minDegree_le_degree v₃
  have hcard_real :
      ((G 0 ⊓ G 2).degree v₁ : ℝ) + (G 0).degree v₂ + (G 2).degree v₃ ≤ Fintype.card V := by
    exact_mod_cast hcard_le
  have hN_pos : 0 < Fintype.card V :=
    lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_of_minDegree_pos (G 1) h2_pos)
  have hN0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hN_pos
  have hr0 : (0 : ℝ) < r := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hident :
      (1 - (1 : ℝ) / r) * Fintype.card V +
        2 * (((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V) - Fintype.card V =
        ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V := by
    field_simp
    ring
  have hnonneg : (0 : ℝ) ≤ ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (le_of_lt hN0)
  linarith

/-- Assuming `G 0 ⊓ G 2 ≠ ⊥` in a minimal counterexample with `3 ≤ r`, every colour-`3`
neighbourhood `(G 2).neighborSet v` is an independent set in `G 1`. -/
theorem isIndepSet_neighborSet_two_of_one {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hne02 : G 0 ⊓ G 2 ≠ ⊥) (v : V) :
    (G 1).IsIndepSet ((G 2).neighborSet v) := by
  classical
  have hcf := cliqueFree_three_one_of_inf_zero_two_ne_bot G hG hr hIH h1 h2_pos h3_pos h23 hne02
  intro u hu u' hu' _ huu'1
  rw [SimpleGraph.mem_neighborSet] at hu hu'
  have hdisj_uu' : Disjoint ((G 1).neighborFinset u) ((G 1).neighborFinset u') := by
    rw [Finset.disjoint_left]
    intro w hwu hwu'
    rw [SimpleGraph.mem_neighborFinset] at hwu hwu'
    exact hcf {u, u', w} ((G 1).is3Clique_triple_iff.mpr ⟨huu'1, hwu, hwu'⟩)
  have hdisj_uv : Disjoint ((G 1).neighborFinset u) ((G 0).neighborFinset v) :=
    (hG.disjoint_neighborFinset₀₁ hu).symm
  have hdisj_u'v : Disjoint ((G 1).neighborFinset u') ((G 0).neighborFinset v) :=
    (hG.disjoint_neighborFinset₀₁ hu').symm
  have hABC : Disjoint ((G 1).neighborFinset u ∪ (G 1).neighborFinset u')
      ((G 0).neighborFinset v) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_uv, hdisj_u'v⟩
  have hcard_le : (G 1).degree u + (G 1).degree u' + (G 0).degree v ≤ Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 1).neighborFinset u ∪ (G 1).neighborFinset u') ∪ (G 0).neighborFinset v)
    rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj_uu',
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hgt := (minDegree_zero_add_two_mul_gt_of_counterexample G hG hr h1 h2_pos h3_pos h23).1
  have hdu := (G 1).minDegree_le_degree u
  have hdu' := (G 1).minDegree_le_degree u'
  have hdv := (G 0).minDegree_le_degree v
  omega

/-- Along any odd cycle `c : ZMod m → V` in `G 1` (`5 ≤ m`, `Odd m`) whose vertices have no common
`G 1`-neighbours unless their indices differ by `±2` in `ZMod m`, every vertex `v : V` sends at
most `2` edges of colour `3` (`G 2`) into `c`. -/
theorem card_neighbor_two_cycle_le_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {m : ℕ} [NeZero m] {c : ZMod m → V} (h5 : 5 ≤ m) (hodd : Odd m)
    (hdist : ∀ (w : V) {i j : ZMod m}, i ≠ j → (G 1).Adj w (c i) → (G 1).Adj w (c j) →
      j = i + 2 ∨ i = j + 2)
    (v : V) :
    #(Finset.univ.filter fun i : ZMod m ↦ (G 2).Adj v (c i)) ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ.filter fun i : ZMod m ↦ (G 2).Adj v (c i)) hgt
  obtain ⟨i₁, i₂, i₃, h12, h13, h23_ne, rfl⟩ := Finset.card_eq_three.mp hs_card
  have hi₁ : (G 2).Adj v (c i₁) :=
    (Finset.mem_filter.mp (hs_sub (Finset.mem_insert_self i₁ _))).2
  have hi₂ : (G 2).Adj v (c i₂) :=
    (Finset.mem_filter.mp
      (hs_sub (Finset.mem_insert_of_mem (Finset.mem_insert_self i₂ _)))).2
  have hi₃ : (G 2).Adj v (c i₃) :=
    (Finset.mem_filter.mp
      (hs_sub (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₃))))).2
  have hpair : ∃ a b : ZMod m, a ≠ b ∧ ¬ (b = a + 2 ∨ a = b + 2) ∧
      (G 2).Adj v (c a) ∧ (G 2).Adj v (c b) := by
    by_contra hall
    push Not at hall
    have hd12 := hall i₁ i₂ h12
    have hd13 := hall i₁ i₃ h13
    have hd23 := hall i₂ i₃ h23_ne
    have hp12 : i₂ = i₁ + 2 ∨ i₁ = i₂ + 2 := by
      by_contra hn
      exact (hd12 (not_or.mp hn) hi₁) hi₂
    have hp13 : i₃ = i₁ + 2 ∨ i₁ = i₃ + 2 := by
      by_contra hn
      exact (hd13 (not_or.mp hn) hi₁) hi₃
    have hp23 : i₃ = i₂ + 2 ∨ i₂ = i₃ + 2 := by
      by_contra hn
      exact (hd23 (not_or.mp hn) hi₂) hi₃
    have hsix_ne : (6 : ZMod m) ≠ 0 := by
      intro h6
      have hdvd : m ∣ 6 := (ZMod.natCast_eq_zero_iff 6 m).mp (by exact_mod_cast h6)
      have hle6 : m ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      obtain ⟨k, hk⟩ := hodd
      have hm5 : m = 5 := by omega
      rw [hm5] at hdvd
      exact absurd hdvd (by decide)
    rcases hp12 with h12_eq | h21_eq
    · rcases hp13 with h13_eq | h31_eq
      · exact h23_ne (h12_eq.trans h13_eq.symm)
      · rcases hp23 with h23_eq | h32_eq
        · apply hsix_ne
          have hrel : ((i₁ + 2 + 2 + 2 : ZMod m) - i₁) = 0 := by
            refine sub_eq_zero.mpr ?_
            calc (i₁ + 2 + 2) + 2 = (i₂ + 2) + 2 := by rw [h12_eq]
              _ = i₃ + 2 := by rw [h23_eq]
              _ = i₁ := h31_eq.symm
          have h6 : (6 : ZMod m) = (i₁ + 2 + 2 + 2 : ZMod m) - i₁ := by ring
          exact h6.trans hrel
        · exact h13 (add_right_cancel (h12_eq.symm.trans h32_eq))
    · rcases hp23 with h23_eq | h32_eq
      · exact h13 (h21_eq.trans h23_eq.symm)
      · rcases hp13 with h13_eq | h31_eq
        · apply hsix_ne
          have hrel : ((i₂ + 2 + 2 + 2 : ZMod m) - i₂) = 0 := by
            refine sub_eq_zero.mpr ?_
            calc (i₂ + 2 + 2) + 2 = (i₁ + 2) + 2 := by rw [h21_eq]
              _ = i₃ + 2 := by rw [h13_eq]
              _ = i₂ := h32_eq.symm
          have h6 : (6 : ZMod m) = (i₂ + 2 + 2 + 2 : ZMod m) - i₂ := by ring
          exact h6.trans hrel
        · exact h12 (h31_eq.trans h32_eq.symm)
  obtain ⟨a, b, hab, hndist, hva, hvb⟩ := hpair
  have hdisj_ab : Disjoint ((G 1).neighborFinset (c a)) ((G 1).neighborFinset (c b)) := by
    rw [Finset.disjoint_left]
    intro w hwa hwb
    rw [SimpleGraph.mem_neighborFinset] at hwa hwb
    exact hndist (hdist w hab hwa.symm hwb.symm)
  have hdisj_av : Disjoint ((G 1).neighborFinset (c a)) ((G 0).neighborFinset v) :=
    (hG.disjoint_neighborFinset₀₁ hva).symm
  have hdisj_bv : Disjoint ((G 1).neighborFinset (c b)) ((G 0).neighborFinset v) :=
    (hG.disjoint_neighborFinset₀₁ hvb).symm
  have hABC : Disjoint ((G 1).neighborFinset (c a) ∪ (G 1).neighborFinset (c b))
      ((G 0).neighborFinset v) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_av, hdisj_bv⟩
  have hcard_le : (G 1).degree (c a) + (G 1).degree (c b) + (G 0).degree v ≤ Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 1).neighborFinset (c a) ∪ (G 1).neighborFinset (c b)) ∪ (G 0).neighborFinset v)
    rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj_ab,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hgt_N := (minDegree_zero_add_two_mul_gt_of_counterexample G hG hr h1 h2_pos h3_pos h23).1
  have hda := (G 1).minDegree_le_degree (c a)
  have hdb := (G 1).minDegree_le_degree (c b)
  have hdv := (G 0).minDegree_le_degree v
  omega

private lemma sum_range_two_mul_le {u : ℕ → ℕ} (hu : ∀ t, u t + u (t + 1) ≤ 2) :
    ∀ n : ℕ, ∑ t ∈ Finset.range (2 * n), u t ≤ 2 * n
  | 0 => by simp
  | n + 1 => by
      have hstep : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
      have hih := sum_range_two_mul_le hu n
      have hpair := hu (2 * n)
      omega

/-- Along any odd cycle `c : ZMod m → V` (`5 ≤ m`, `Odd m`) in `G 1` when `G 2` neighbourhoods are
independent in `G 1`, every vertex `v : V` sends at most `m` edges in total in colours `1` (`G 0`)
and `3` (`G 2`) to `c`, with equality if and only if `v` does not lie on `c`, sends no edge of
colour `3` (`G 2`) to `c`, and sends an edge of colour `1` (`G 0`) to every vertex of `c`. -/
theorem card_neighbor_zero_add_two_cycle_le {V : Type u}
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    {m : ℕ} [NeZero m] {c : ZMod m → V} (h5 : 5 ≤ m) (hodd : Odd m)
    (hc_adj : ∀ i : ZMod m, (G 1).Adj (c i) (c (i + 1)))
    (hindep : ∀ w : V, (G 1).IsIndepSet ((G 2).neighborSet w))
    (v : V) :
    #(Finset.univ.filter fun i : ZMod m ↦ (G 0).Adj v (c i)) +
      #(Finset.univ.filter fun i : ZMod m ↦ (G 2).Adj v (c i)) ≤ m ∧
    (#(Finset.univ.filter fun i : ZMod m ↦ (G 0).Adj v (c i)) +
        #(Finset.univ.filter fun i : ZMod m ↦ (G 2).Adj v (c i)) = m ↔
      (∀ i : ZMod m, v ≠ c i) ∧ (∀ i : ZMod m, ¬ (G 2).Adj v (c i)) ∧
        ∀ i : ZMod m, (G 0).Adj v (c i)) := by
  classical
  let w : ZMod m → ℕ := fun i ↦
    (if (G 0).Adj v (c i) then 1 else 0) + (if (G 2).Adj v (c i) then 1 else 0)
  have hsum_eq :
      #(Finset.univ.filter fun i : ZMod m ↦ (G 0).Adj v (c i)) +
        #(Finset.univ.filter fun i : ZMod m ↦ (G 2).Adj v (c i)) =
      ∑ i : ZMod m, w i := by
    rw [Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hpair_le : ∀ i : ZMod m, w i + w (i + 1) ≤ 2 := by
    intro i
    have hadj1 : (G 1).Adj (c i) (c (i + 1)) := hc_adj i
    by_cases h0i : (G 0).Adj v (c i)
    · have hn2_succ : ¬ (G 2).Adj v (c (i + 1)) := fun h2s ↦ hG.not_adj₂ h0i hadj1 h2s
      by_cases h2i : (G 2).Adj v (c i)
      · have hn0_succ : ¬ (G 0).Adj v (c (i + 1)) :=
          fun h0s ↦ hG.not_adj₂ h0s hadj1.symm h2i
        simp [w, h0i, h2i, hn0_succ, hn2_succ]
      · by_cases h0s : (G 0).Adj v (c (i + 1)) <;> simp [w, h0i, h2i, h0s, hn2_succ]
    · by_cases h2i : (G 2).Adj v (c i)
      · have hn0_succ : ¬ (G 0).Adj v (c (i + 1)) :=
          fun h0s ↦ hG.not_adj₂ h0s hadj1.symm h2i
        by_cases h2s : (G 2).Adj v (c (i + 1)) <;> simp [w, h0i, h2i, hn0_succ, h2s]
      · by_cases h0s : (G 0).Adj v (c (i + 1)) <;>
          by_cases h2s : (G 2).Adj v (c (i + 1)) <;>
          simp [w, h0i, h2i, h0s, h2s]
  have hdouble_sum : 2 * ∑ i : ZMod m, w i = ∑ i : ZMod m, (w i + w (i + 1)) := by
    calc 2 * ∑ i : ZMod m, w i
        = ∑ i : ZMod m, w i + ∑ i : ZMod m, w i := two_mul _
      _ = ∑ i : ZMod m, w i + ∑ i : ZMod m, w (i + 1) := by
          congr 1
          exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) w).symm
      _ = ∑ i : ZMod m, (w i + w (i + 1)) := Finset.sum_add_distrib.symm
  have hsum_le_m : ∑ i : ZMod m, w i ≤ m := by
    have h2 : 2 * ∑ i : ZMod m, w i ≤ 2 * m := by
      rw [hdouble_sum]
      calc ∑ i : ZMod m, (w i + w (i + 1))
          ≤ ∑ _i : ZMod m, 2 := Finset.sum_le_sum fun i _ ↦ hpair_le i
        _ = m * 2 := by simp [ZMod.card]
        _ = 2 * m := mul_comm m 2
    omega
  rw [hsum_eq]
  refine ⟨hsum_le_m, ?_⟩
  constructor
  · intro heq
    have hw_le_one : ∀ i : ZMod m, w i ≤ 1 := by
      intro i₀
      by_contra hgt1
      have hw_i₀ : w i₀ = 2 := by
        have hle2 : w i₀ ≤ 2 := by
          dsimp [w]
          split_ifs <;> omega
        omega
      have hboth_i₀ : (G 0).Adj v (c i₀) ∧ (G 2).Adj v (c i₀) := by
        dsimp [w] at hw_i₀
        by_cases h0 : (G 0).Adj v (c i₀) <;> by_cases h2 : (G 2).Adj v (c i₀) <;>
          simp [h0, h2] at hw_i₀
        exact ⟨h0, h2⟩
      have hw_succ0 : w (i₀ + 1) = 0 := by
        have h1 := hc_adj i₀
        have hn0 : ¬ (G 0).Adj v (c (i₀ + 1)) := fun h0 ↦ hG.not_adj₂ h0 h1.symm hboth_i₀.2
        have hn2 : ¬ (G 2).Adj v (c (i₀ + 1)) := fun h2 ↦ hG.not_adj₂ hboth_i₀.1 h1 h2
        simp [w, hn0, hn2]
      have hw_pred0 : w (i₀ - 1) = 0 := by
        have h1 : (G 1).Adj (c (i₀ - 1)) (c i₀) := by
          simpa [sub_add_cancel] using hc_adj (i₀ - 1)
        have hn0 : ¬ (G 0).Adj v (c (i₀ - 1)) := fun h0 ↦ hG.not_adj₂ h0 h1 hboth_i₀.2
        have hn2 : ¬ (G 2).Adj v (c (i₀ - 1)) := fun h2 ↦ hG.not_adj₂ hboth_i₀.1 h1.symm h2
        simp [w, hn0, hn2]
      let g : ℕ → ZMod m := fun t ↦ i₀ + (t : ZMod m)
      have hg_inj : Set.InjOn g (Finset.range m : Set ℕ) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        have hcast : (a : ZMod m) = (b : ZMod m) := add_left_cancel hab
        have hva := ZMod.val_natCast_of_lt ha
        have hvb := ZMod.val_natCast_of_lt hb
        calc a = (a : ZMod m).val := hva.symm
          _ = (b : ZMod m).val := congrArg ZMod.val hcast
          _ = b := hvb
      have hg_univ : (Finset.range m).image g = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hg_inj, Finset.card_range, ZMod.card]
      have hsum_range : ∑ i : ZMod m, w i = ∑ t ∈ Finset.range m, w (g t) := by
        rw [← hg_univ, Finset.sum_image hg_inj]
      obtain ⟨k, hk⟩ := hodd
      set d : ℕ := k - 1
      have hmd : m = (2 + 2 * d) + 1 := by omega
      have hu_pair : ∀ t : ℕ, w (g (2 + t)) + w (g (2 + (t + 1))) ≤ 2 := by
        intro t
        have hg_step : g (2 + (t + 1)) = g (2 + t) + 1 := by
          dsimp [g]
          push_cast
          ring
        rw [hg_step]
        exact hpair_le (g (2 + t))
      have hmid_le : ∑ t ∈ Finset.range (2 * d), w (g (2 + t)) ≤ 2 * d :=
        sum_range_two_mul_le (u := fun t ↦ w (g (2 + t))) hu_pair d
      have hg0 : w (g 0) = 2 := by simpa [g] using hw_i₀
      have hg1 : w (g 1) = 0 := by simpa [g] using hw_succ0
      have hglast : w (g (2 + 2 * d)) = 0 := by
        have hm1 : 2 + 2 * d = m - 1 := by omega
        have h1m : 1 ≤ m := by omega
        have hcast : ((2 + 2 * d : ℕ) : ZMod m) = -1 := by
          rw [hm1, Nat.cast_sub h1m, ZMod.natCast_self, zero_sub, Nat.cast_one]
        have hgeq : g (2 + 2 * d) = i₀ - 1 := by
          dsimp [g]
          rw [hcast, sub_eq_add_neg]
        rw [hgeq]
        exact hw_pred0
      have htot_le : ∑ t ∈ Finset.range m, w (g t) ≤ 2 + 2 * d := by
        rw [hmd, Finset.sum_range_succ, Finset.sum_range_add]
        have hr2 : ∑ t ∈ Finset.range 2, w (g t) = 2 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one, hg0, hg1]
        omega
      omega
    have hw_eq_one : ∀ i : ZMod m, w i = 1 := by
      by_contra hnot_all
      push Not at hnot_all
      obtain ⟨i₀, hi₀_ne⟩ := hnot_all
      have hi₀_lt : w i₀ < 1 := by
        have := hw_le_one i₀
        omega
      have hlt_sum : ∑ i : ZMod m, w i < ∑ _i : ZMod m, 1 :=
        Finset.sum_lt_sum (fun i _ ↦ hw_le_one i) ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at hlt_sum
      omega
    have hn2 : ∀ i : ZMod m, ¬ (G 2).Adj v (c i) := by
      intro i h2i
      have hadj1 : (G 1).Adj (c i) (c (i + 1)) := hc_adj i
      have hn0_succ : ¬ (G 0).Adj v (c (i + 1)) :=
        fun h0s ↦ hG.not_adj₂ h0s hadj1.symm h2i
      have hw_succ := hw_eq_one (i + 1)
      have h2_succ : (G 2).Adj v (c (i + 1)) := by
        dsimp [w] at hw_succ
        by_cases h2s : (G 2).Adj v (c (i + 1))
        · exact h2s
        · simp [hn0_succ, h2s] at hw_succ
      exact hindep v h2i h2_succ ((G 1).ne_of_adj hadj1) hadj1
    have hall0 : ∀ i : ZMod m, (G 0).Adj v (c i) := by
      intro i
      have hwi := hw_eq_one i
      have hn2i := hn2 i
      dsimp [w] at hwi
      by_cases h0i : (G 0).Adj v (c i)
      · exact h0i
      · simp [h0i, hn2i] at hwi
    exact ⟨fun i ↦ (G 0).ne_of_adj (hall0 i), hn2, hall0⟩
  · rintro ⟨_, hn2, hall0⟩
    have hw_one : ∀ i : ZMod m, w i = 1 := fun i ↦ by simp [w, hall0 i, hn2 i]
    simp [hw_one, ZMod.card]

private lemma sum_card_filter_cycle_eq_sum_degree {V : Type u} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {m : ℕ} [NeZero m] (c : ZMod m → V) :
    (∑ v : V, #(Finset.univ.filter fun i : ZMod m ↦ H.Adj v (c i))) =
      ∑ i : ZMod m, H.degree (c i) := by
  have hleft :
      (∑ v : V, #(Finset.univ.filter fun i : ZMod m ↦ H.Adj v (c i))) =
        ∑ v : V, ∑ i : ZMod m, if H.Adj v (c i) then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hright :
      (∑ i : ZMod m, H.degree (c i)) =
        ∑ i : ZMod m, ∑ v : V, if H.Adj v (c i) then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
      SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [H.adj_comm]
  rw [hleft, hright, Finset.sum_comm]

/-- Assuming `G 0 ⊓ G 2 ≠ ⊥` in a minimal counterexample to `ForcingMinDegreeBound r` with
`3 ≤ r`, the colour-`2` graph `G 1` is bipartite. -/
theorem isBipartite_one_of_inf_zero_two_ne_bot {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hne02 : G 0 ⊓ G 2 ≠ ⊥) :
    (G 1).IsBipartite := by
  classical
  by_contra hnbip
  have hcf := cliqueFree_three_one_of_inf_zero_two_ne_bot G hG hr hIH h1 h2_pos h3_pos h23 hne02
  have hindep := isIndepSet_neighborSet_two_of_one G hG hr hIH h1 h2_pos h3_pos h23 hne02
  obtain ⟨m, _, c, h5, hodd, _, _, hc_adj, hdist, _⟩ :=
    exists_min_odd_cycle_zmod (G 1) hnbip hcf
  -- Step 1: Bound `(G 1).minDegree < 2 * |V| / (3 * r)` using `c (-2), c 0, c 2`.
  have htwo_ne : (2 : ZMod m) ≠ 0 := by
    intro h2
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by exact_mod_cast h2)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hfour_ne : (4 : ZMod m) ≠ 0 := by
    intro h4
    have hdvd : m ∣ 4 := (ZMod.natCast_eq_zero_iff 4 m).mp (by exact_mod_cast h4)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hm2_ne_2 : (-2 : ZMod m) ≠ (2 : ZMod m) := by
    intro heq
    apply hfour_ne
    have h0 : (2 : ZMod m) - (-2 : ZMod m) = 0 := sub_eq_zero.mpr heq.symm
    have h4 : (4 : ZMod m) = (2 : ZMod m) - (-2 : ZMod m) := by ring
    exact h4.trans h0
  have hsix_ne : (6 : ZMod m) ≠ 0 := by
    intro h6
    have hdvd : m ∣ 6 := (ZMod.natCast_eq_zero_iff 6 m).mp (by exact_mod_cast h6)
    have hle6 : m ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    obtain ⟨k, hk⟩ := hodd
    have hm5 : m = 5 := by omega
    rw [hm5] at hdvd
    exact absurd hdvd (by decide)
  have hm2_not_dist2 : ¬ ((2 : ZMod m) = (-2 : ZMod m) + 2 ∨ (-2 : ZMod m) = (2 : ZMod m) + 2) := by
    rintro (hA | hB)
    · apply htwo_ne
      simpa using hA
    · apply hsix_ne
      calc (6 : ZMod m) = ((2 : ZMod m) + 2) + 2 := by ring
        _ = (-2 : ZMod m) + 2 := by rw [← hB]
        _ = 0 := by ring
  have hdisj_m2_p2 :
      Disjoint ((G 1).neighborFinset (c (-2)) ∩ (G 1).neighborFinset (c 0))
        ((G 1).neighborFinset (c 2) ∩ (G 1).neighborFinset (c 0)) := by
    rw [Finset.disjoint_left]
    intro w hwm hwp
    have hw_m2 : (G 1).Adj w (c (-2)) :=
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hwm).1).symm
    have hw_p2 : (G 1).Adj w (c 2) :=
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hwp).1).symm
    exact hm2_not_dist2 (hdist w hm2_ne_2 hw_m2 hw_p2)
  have hsum_inter_le :
      #((G 1).neighborFinset (c (-2)) ∩ (G 1).neighborFinset (c 0)) +
        #((G 1).neighborFinset (c 2) ∩ (G 1).neighborFinset (c 0)) ≤
      (G 1).degree (c 0) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint hdisj_m2_p2]
    exact Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  obtain ⟨j, mid, hinter_half, hmid_j, hmid_0⟩ :
      ∃ j mid : ZMod m,
        2 * #((G 1).neighborFinset (c j) ∩ (G 1).neighborFinset (c 0)) ≤ (G 1).degree (c 0) ∧
        (G 1).Adj (c mid) (c j) ∧ (G 1).Adj (c mid) (c 0) := by
    by_cases hle :
        2 * #((G 1).neighborFinset (c (-2)) ∩ (G 1).neighborFinset (c 0)) ≤ (G 1).degree (c 0)
    · refine ⟨-2, -1, hle, ?_, ?_⟩
      · have hadj : (G 1).Adj (c (-2)) (c (-2 + 1)) := hc_adj (-2)
        have heq : (-2 : ZMod m) + 1 = -1 := by ring
        rw [heq] at hadj
        exact hadj.symm
      · have hadj : (G 1).Adj (c (-1)) (c (-1 + 1)) := hc_adj (-1)
        simpa using hadj
    · refine ⟨2, 1, by omega, ?_, ?_⟩
      · have hadj : (G 1).Adj (c 1) (c (1 + 1)) := hc_adj 1
        have heq : (1 : ZMod m) + 1 = 2 := by ring
        rwa [heq] at hadj
      · simpa using (hc_adj 0).symm
  have hunion_ge :
      3 * (G 1).minDegree ≤ 2 * #((G 1).neighborFinset (c j) ∪ (G 1).neighborFinset (c 0)) := by
    have hu := Finset.card_union_add_card_inter
      ((G 1).neighborFinset (c j)) ((G 1).neighborFinset (c 0))
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hu
    have hdj := (G 1).minDegree_le_degree (c j)
    have hd0 := (G 1).minDegree_le_degree (c 0)
    omega
  have hw_ex : ((G 2).neighborFinset (c j) ∩ (G 2).neighborFinset (c 0)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
    have hdisj_mj : Disjoint ((G 0).neighborFinset (c mid)) ((G 2).neighborFinset (c j)) :=
      hG.disjoint_neighborFinset₀₂ hmid_j
    have hdisj_m0 : Disjoint ((G 0).neighborFinset (c mid)) ((G 2).neighborFinset (c 0)) :=
      hG.disjoint_neighborFinset₀₂ hmid_0
    have hABC : Disjoint ((G 0).neighborFinset (c mid) ∪ (G 2).neighborFinset (c j))
        ((G 2).neighborFinset (c 0)) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_m0, hempty⟩
    have hcard_le :
        (G 0).degree (c mid) + (G 2).degree (c j) + (G 2).degree (c 0) ≤ Fintype.card V := by
      have hc := Finset.card_le_univ
        (((G 0).neighborFinset (c mid) ∪ (G 2).neighborFinset (c j)) ∪
          (G 2).neighborFinset (c 0))
      rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj_mj,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hgt_N := (minDegree_zero_add_two_mul_gt_of_counterexample G hG hr h1 h2_pos h3_pos h23).2
    have hdm := (G 0).minDegree_le_degree (c mid)
    have hdj := (G 2).minDegree_le_degree (c j)
    have hd0 := (G 2).minDegree_le_degree (c 0)
    omega
  obtain ⟨w₀, hw₀⟩ := hw_ex
  obtain ⟨hw₀_j, hw₀_0⟩ := Finset.mem_inter.mp hw₀
  rw [SimpleGraph.mem_neighborFinset] at hw₀_j hw₀_0
  have hdisj_w₀ :
      Disjoint ((G 1).neighborFinset (c j) ∪ (G 1).neighborFinset (c 0))
        ((G 0).neighborFinset w₀) :=
    Finset.disjoint_union_left.mpr
      ⟨(hG.disjoint_neighborFinset₀₁ hw₀_j.symm).symm,
        (hG.disjoint_neighborFinset₀₁ hw₀_0.symm).symm⟩
  have hdeg1_ineq : 2 * (G 0).minDegree + 3 * (G 1).minDegree ≤ 2 * Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 1).neighborFinset (c j) ∪ (G 1).neighborFinset (c 0)) ∪ (G 0).neighborFinset w₀)
    rw [Finset.card_union_of_disjoint hdisj_w₀, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hdw₀ := (G 0).minDegree_le_degree w₀
    omega
  -- Step 2: Bound `2 * (G 0).minDegree + 3 * (G 2).minDegree ≤ 2 * |V|` via double counting on `c`.
  let f₀ : V → ℕ := fun v ↦ #(Finset.univ.filter fun i : ZMod m ↦ (G 0).Adj v (c i))
  let f₂ : V → ℕ := fun v ↦ #(Finset.univ.filter fun i : ZMod m ↦ (G 2).Adj v (c i))
  let A : Finset V := Finset.univ.filter fun v : V ↦ 0 < f₂ v
  have hf_le_A : ∀ v ∈ A, f₀ v + f₂ v ≤ m - 1 := by
    intro v hvA
    have hpos : 0 < f₂ v := (Finset.mem_filter.mp hvA).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hadj2 : (G 2).Adj v (c i) := (Finset.mem_filter.mp hi).2
    obtain ⟨hle, heq_iff⟩ := card_neighbor_zero_add_two_cycle_le G hG h5 hodd hc_adj hindep v
    change f₀ v + f₂ v ≤ m at hle
    have hne_m : f₀ v + f₂ v ≠ m := fun hm ↦ (heq_iff.mp hm).2.1 i hadj2
    omega
  have hf_le_Ac : ∀ v ∈ Aᶜ, f₀ v + f₂ v ≤ m := fun v _ ↦
    (card_neighbor_zero_add_two_cycle_le G hG h5 hodd hc_adj hindep v).1
  have hsum_f02_le : ∑ v : V, (f₀ v + f₂ v) ≤ m * Fintype.card V - #A := by
    have huniv : (Finset.univ : Finset V) = A ∪ Aᶜ := (Finset.union_compl A).symm
    rw [huniv, Finset.sum_union disjoint_compl_right]
    have hsA : ∑ v ∈ A, (f₀ v + f₂ v) ≤ #A * (m - 1) := by
      calc ∑ v ∈ A, (f₀ v + f₂ v)
          ≤ ∑ _v ∈ A, (m - 1) := Finset.sum_le_sum hf_le_A
        _ = #A * (m - 1) := by simp
    have hsAc : ∑ v ∈ Aᶜ, (f₀ v + f₂ v) ≤ #(Aᶜ) * m := by
      calc ∑ v ∈ Aᶜ, (f₀ v + f₂ v)
          ≤ ∑ _v ∈ Aᶜ, m := Finset.sum_le_sum hf_le_Ac
        _ = #(Aᶜ) * m := by simp
    have hcard_compl : #A + #(Aᶜ) = Fintype.card V := Finset.card_add_card_compl A
    have hA_le : #A ≤ Fintype.card V := Finset.card_le_univ A
    have h1m : 1 ≤ m := by omega
    have halg : #A * (m - 1) + #(Aᶜ) * m + #A = m * Fintype.card V := by
      calc #A * (m - 1) + #(Aᶜ) * m + #A
          = #A * ((m - 1) + 1) + #(Aᶜ) * m := by ring
        _ = (#A + #(Aᶜ)) * m := by rw [Nat.sub_add_cancel h1m]; ring
        _ = m * Fintype.card V := by rw [hcard_compl, mul_comm]
    omega
  have hsum_f0_ge : m * (G 0).minDegree ≤ ∑ v : V, f₀ v := by
    rw [sum_card_filter_cycle_eq_sum_degree (G 0) c]
    calc m * (G 0).minDegree
        = ∑ _i : ZMod m, (G 0).minDegree := by simp [ZMod.card]
      _ ≤ ∑ i : ZMod m, (G 0).degree (c i) :=
          Finset.sum_le_sum fun i _ ↦ (G 0).minDegree_le_degree (c i)
  have hsum_f2_ge : m * (G 2).minDegree ≤ ∑ v : V, f₂ v := by
    rw [sum_card_filter_cycle_eq_sum_degree (G 2) c]
    calc m * (G 2).minDegree
        = ∑ _i : ZMod m, (G 2).minDegree := by simp [ZMod.card]
      _ ≤ ∑ i : ZMod m, (G 2).degree (c i) :=
          Finset.sum_le_sum fun i _ ↦ (G 2).minDegree_le_degree (c i)
  have hsum_f2_le_2A : ∑ v : V, f₂ v ≤ 2 * #A := by
    have huniv : (Finset.univ : Finset V) = A ∪ Aᶜ := (Finset.union_compl A).symm
    rw [huniv, Finset.sum_union disjoint_compl_right]
    have hAc0 : ∑ v ∈ Aᶜ, f₂ v = 0 := by
      refine Finset.sum_eq_zero fun v hvAc ↦ ?_
      have hn : ¬ 0 < f₂ v := fun hp ↦
        Finset.mem_compl.mp hvAc (Finset.mem_filter.mpr ⟨by simp, hp⟩)
      omega
    rw [hAc0, add_zero]
    calc ∑ v ∈ A, f₂ v
        ≤ ∑ _v ∈ A, 2 := Finset.sum_le_sum fun v _ ↦
            card_neighbor_two_cycle_le_two G hG hr h1 h2_pos h3_pos h23 h5 hodd hdist v
      _ = 2 * #A := by simp [mul_comm]
  have hdeg2_ineq : 2 * (G 0).minDegree + 3 * (G 2).minDegree ≤ 2 * Fintype.card V := by
    have hadd_eq : ∑ v : V, (f₀ v + f₂ v) = ∑ v : V, f₀ v + ∑ v : V, f₂ v :=
      Finset.sum_add_distrib
    have hA_le_mN : #A ≤ m * Fintype.card V := by
      have hA_le : #A ≤ Fintype.card V := Finset.card_le_univ A
      have : 1 * Fintype.card V ≤ m * Fintype.card V := Nat.mul_le_mul_right _ (by omega)
      omega
    have hm_ineq : m * (2 * (G 0).minDegree + 3 * (G 2).minDegree) ≤ m * (2 * Fintype.card V) := by
      have h1_comb : m * (G 0).minDegree + m * (G 2).minDegree + #A ≤ m * Fintype.card V := by
        omega
      have h2_comb :
          2 * (m * (G 0).minDegree + m * (G 2).minDegree + #A) ≤ 2 * (m * Fintype.card V) :=
        Nat.mul_le_mul_left 2 h1_comb
      nlinarith
    exact Nat.le_of_mul_le_mul_left hm_ineq (by omega)
  -- Step 3: Contradict `h23` for `3 ≤ r`.
  have hdeg1_real :
      2 * ((G 0).minDegree : ℝ) + 3 * (G 1).minDegree ≤ 2 * Fintype.card V := by
    exact_mod_cast hdeg1_ineq
  have hdeg2_real :
      2 * ((G 0).minDegree : ℝ) + 3 * (G 2).minDegree ≤ 2 * Fintype.card V := by
    exact_mod_cast hdeg2_ineq
  have hr0 : (0 : ℝ) < r := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hN_pos : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr
      (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_of_minDegree_pos (G 1) h2_pos))
  have h1_exp :
      (1 - (1 : ℝ) / r) * Fintype.card V = (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / r := by
    ring
  have hd12_lt :
      ((G 1).minDegree : ℝ) + (G 2).minDegree < 4 * (Fintype.card V : ℝ) / (3 * r) := by
    have hsum3 : 3 * (((G 1).minDegree : ℝ) + (G 2).minDegree) < 4 * ((Fintype.card V : ℝ) / r) :=
      by linarith
    have hdiv : 4 * (Fintype.card V : ℝ) / (3 * r) = 4 * ((Fintype.card V : ℝ) / r) / 3 := by
      ring
    rw [hdiv]
    linarith
  have hfrac_le : 4 * (Fintype.card V : ℝ) / (3 * r) ≤ 2 * (Fintype.card V : ℝ) / (r + 1) := by
    have hdiff :
        2 * (Fintype.card V : ℝ) / (r + 1) - 4 * (Fintype.card V : ℝ) / (3 * r) =
          (2 * (r : ℝ) - 4) * Fintype.card V / (3 * r * ((r : ℝ) + 1)) := by
      field_simp
      ring
    have hpos : 0 ≤ (2 * (r : ℝ) - 4) * Fintype.card V / (3 * r * ((r : ℝ) + 1)) :=
      div_nonneg (mul_nonneg (by linarith) (le_of_lt hN_pos)) (by positivity)
    linarith
  linarith

end BipartitenessOfOne

/-! ### 2. Alignment of `G 2` with a Bipartition of `G 1` -/

section StructureOfTwo

/-- For any bipartition `(G 1).IsBipartiteWith A B` in a Gallai counterexample with `3 ≤ r`, no
vertex `v : V` sends colour-`3` (`G 2`) edges to both `A` and `B`. -/
theorem disjoint_neighborSet_two_parts_of_isBipartiteWith {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hbip : (G 1).IsBipartiteWith A B) (v : V)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hva : (G 2).Adj v a) (hvb : (G 2).Adj v b) :
    False := by
  classical
  have hdisj_ab : Disjoint ((G 1).neighborFinset a) ((G 1).neighborFinset b) := by
    rw [Finset.disjoint_left]
    intro w hwa hwb
    rw [SimpleGraph.mem_neighborFinset] at hwa hwb
    have hwB : w ∈ B := hbip.mem_of_mem_adj ha hwa
    have hwA : w ∈ A := hbip.mem_of_mem_adj' hb hwb.symm
    exact Set.disjoint_left.mp hbip.disjoint hwA hwB
  have hdisj_av : Disjoint ((G 1).neighborFinset a) ((G 0).neighborFinset v) :=
    (hG.disjoint_neighborFinset₀₁ hva).symm
  have hdisj_bv : Disjoint ((G 1).neighborFinset b) ((G 0).neighborFinset v) :=
    (hG.disjoint_neighborFinset₀₁ hvb).symm
  have hABC : Disjoint ((G 1).neighborFinset a ∪ (G 1).neighborFinset b)
      ((G 0).neighborFinset v) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_av, hdisj_bv⟩
  have hcard_le : (G 1).degree a + (G 1).degree b + (G 0).degree v ≤ Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 1).neighborFinset a ∪ (G 1).neighborFinset b) ∪ (G 0).neighborFinset v)
    rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj_ab,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hgt_N := (minDegree_zero_add_two_mul_gt_of_counterexample G hG hr h1 h2_pos h3_pos h23).1
  have hda := (G 1).minDegree_le_degree a
  have hdb := (G 1).minDegree_le_degree b
  have hdv := (G 0).minDegree_le_degree v
  omega

private lemma no_edge_one_crossing_alignment_aux {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hbip : (G 1).IsBipartiteWith A B)
    {u v : V} (huB : (G 2).neighborSet u ⊆ B) (hvB : (G 2).neighborSet v ⊆ B)
    (huv1 : (G 1).Adj u v) : False := by
  classical
  have hv3_pos : 0 < (G 2).degree v := lt_of_lt_of_le h3_pos ((G 2).minDegree_le_degree v)
  obtain ⟨w, hvw2⟩ := ((G 2).degree_pos_iff_exists_adj v).mp hv3_pos
  have hwB : w ∈ B := hvB hvw2
  have hdisj_vu : Disjoint ((G 0).neighborFinset v) ((G 2).neighborFinset u) :=
    hG.disjoint_neighborFinset₀₂ huv1.symm
  have hdisj_vw : Disjoint ((G 0).neighborFinset v) ((G 1).neighborFinset w) :=
    hG.disjoint_neighborFinset₀₁ hvw2
  have hdisj_wu : Disjoint ((G 1).neighborFinset w) ((G 2).neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro z hzw1 hzu2
    rw [SimpleGraph.mem_neighborFinset] at hzw1 hzu2
    have hzA : z ∈ A := hbip.mem_of_mem_adj' hwB hzw1.symm
    have hzB : z ∈ B := huB hzu2
    exact Set.disjoint_left.mp hbip.disjoint hzA hzB
  have hABC : Disjoint ((G 0).neighborFinset v ∪ (G 1).neighborFinset w)
      ((G 2).neighborFinset u) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_vu, hdisj_wu⟩
  have hcard_le : (G 0).degree v + (G 1).degree w + (G 2).degree u ≤ Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 0).neighborFinset v ∪ (G 1).neighborFinset w) ∪ (G 2).neighborFinset u)
    rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj_vw,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hdv : ((G 0).minDegree : ℝ) ≤ (G 0).degree v := by
    exact_mod_cast (G 0).minDegree_le_degree v
  have hdw : ((G 1).minDegree : ℝ) ≤ (G 1).degree w := by
    exact_mod_cast (G 1).minDegree_le_degree w
  have hdu : ((G 2).minDegree : ℝ) ≤ (G 2).degree u := by
    exact_mod_cast (G 2).minDegree_le_degree u
  have hcard_real :
      ((G 0).degree v : ℝ) + (G 1).degree w + (G 2).degree u ≤ Fintype.card V := by
    exact_mod_cast hcard_le
  have hr0 : (0 : ℝ) < r := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hN0 : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr
      (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_of_minDegree_pos (G 1) h2_pos))
  have hident :
      (1 - (1 : ℝ) / r) * Fintype.card V + 2 * (Fintype.card V : ℝ) / (r + 1) - Fintype.card V =
        ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V := by
    field_simp
    ring
  have hpos_rhs : (0 : ℝ) < ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V :=
    mul_pos (div_pos (by linarith) (by positivity)) hN0
  linarith

/-- Given a complementary bipartition `A ⊔ B` (`IsCompl A B`) with `(G 1).IsBipartiteWith A B`,
the sets `C = {v | (v ∈ A ∧ N_{G_2}(v) ⊆ B) ∨ (v ∈ B ∧ N_{G_2}(v) ⊆ A)}` and
`D = {v | (v ∈ A ∧ N_{G_2}(v) ⊆ A) ∨ (v ∈ B ∧ N_{G_2}(v) ⊆ B)}` form a $1$-cut of `G`. -/
theorem isOneCut_bipartite_alignment_partition {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcompl : IsCompl A B) (hbip : (G 1).IsBipartiteWith A B) :
    G.IsOneCut
      {v : V | (v ∈ A ∧ (G 2).neighborSet v ⊆ B) ∨ (v ∈ B ∧ (G 2).neighborSet v ⊆ A)}
      {v : V | (v ∈ A ∧ (G 2).neighborSet v ⊆ A) ∨ (v ∈ B ∧ (G 2).neighborSet v ⊆ B)} := by
  let C : Set V := {v : V | (v ∈ A ∧ (G 2).neighborSet v ⊆ B) ∨ (v ∈ B ∧ (G 2).neighborSet v ⊆ A)}
  let D : Set V := {v : V | (v ∈ A ∧ (G 2).neighborSet v ⊆ A) ∨ (v ∈ B ∧ (G 2).neighborSet v ⊆ B)}
  have hnb_sub : ∀ v : V, (G 2).neighborSet v ⊆ A ∨ (G 2).neighborSet v ⊆ B := by
    intro v
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    obtain ⟨⟨b, hb_nb, hb_notA⟩, ⟨a, ha_nb, ha_notB⟩⟩ := hnot
    have hbB : b ∈ B :=
      (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top b).resolve_left hb_notA
    have haA : a ∈ A :=
      (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top a).resolve_right ha_notB
    exact disjoint_neighborSet_two_parts_of_isBipartiteWith G hG hr h1 h2_pos h3_pos h23 hbip v
      haA hbB ha_nb hb_nb
  have hcompl_CD : IsCompl C D := by
    constructor
    · rw [Set.disjoint_left]
      intro v hvC hvD
      have hv3_pos : 0 < (G 2).degree v := lt_of_lt_of_le h3_pos ((G 2).minDegree_le_degree v)
      obtain ⟨w, hvw2⟩ := ((G 2).degree_pos_iff_exists_adj v).mp hv3_pos
      rcases hvC with ⟨hvA, hsubB⟩ | ⟨hvB, hsubA⟩ <;>
        rcases hvD with ⟨hvA', hsubA'⟩ | ⟨hvB', hsubB'⟩
      · exact Set.disjoint_left.mp hcompl.disjoint (hsubA' hvw2) (hsubB hvw2)
      · exact Set.disjoint_left.mp hcompl.disjoint hvA hvB'
      · exact Set.disjoint_left.mp hcompl.disjoint hvA' hvB
      · exact Set.disjoint_left.mp hcompl.disjoint (hsubA hvw2) (hsubB' hvw2)
    · rw [codisjoint_iff]
      ext v
      simp only [C, D, Set.top_eq_univ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top v : v ∈ A ∨ v ∈ B) with hvA | hvB <;>
        rcases hnb_sub v with hsubA | hsubB
      · exact Or.inr (Or.inl ⟨hvA, hsubA⟩)
      · exact Or.inl (Or.inl ⟨hvA, hsubB⟩)
      · exact Or.inl (Or.inr ⟨hvB, hsubA⟩)
      · exact Or.inr (Or.inr ⟨hvB, hsubB⟩)
  rw [ColouringTemplate.isOneCut_iff]
  refine ⟨hcompl_CD, ?_, ?_⟩
  · intro u huC v hvD huv1
    rcases huC with ⟨huA, huB_sub⟩ | ⟨huB, huA_sub⟩
    · have hvB : v ∈ B := hbip.mem_of_mem_adj huA huv1
      rcases hvD with ⟨hvA, _⟩ | ⟨_, hvB_sub⟩
      · exact Set.disjoint_left.mp hcompl.disjoint hvA hvB
      · exact no_edge_one_crossing_alignment_aux G hG hr h1 h2_pos h3_pos h23 hbip huB_sub
          hvB_sub huv1
    · have hvA : v ∈ A := hbip.mem_of_mem_adj' huB huv1.symm
      rcases hvD with ⟨_, hvA_sub⟩ | ⟨hvB, _⟩
      · exact no_edge_one_crossing_alignment_aux G hG hr h1 h2_pos h3_pos h23 hbip.symm huA_sub
          hvA_sub huv1
      · exact Set.disjoint_left.mp hcompl.disjoint hvA hvB
  · intro u huC v hvD huv2
    rcases huC with ⟨huA, huB_sub⟩ | ⟨huB, huA_sub⟩
    · have hvB : v ∈ B := huB_sub huv2
      rcases hvD with ⟨hvA, _⟩ | ⟨_, hvB_sub⟩
      · exact Set.disjoint_left.mp hcompl.disjoint hvA hvB
      · exact Set.disjoint_left.mp hcompl.disjoint huA (hvB_sub huv2.symm)
    · have hvA : v ∈ A := huA_sub huv2
      rcases hvD with ⟨_, hvA_sub⟩ | ⟨hvB, _⟩
      · exact Set.disjoint_left.mp hcompl.disjoint (hvA_sub huv2.symm) huB
      · exact Set.disjoint_left.mp hcompl.disjoint hvA hvB

/-- In a minimal counterexample to `ForcingMinDegreeBound r` with `3 ≤ r`, if `A ⊔ B`
(`IsCompl A B`) is a bipartition of `G 1`, then either `G 2` is also bipartite on `A ⊔ B` or `G 2`
has no edges crossing between `A` and `B` (`(G 2).between A B = ⊥`). -/
theorem isBipartiteWith_two_or_between_eq_bot_of_isBipartiteWith {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcompl : IsCompl A B) (hbip : (G 1).IsBipartiteWith A B) :
    (G 2).IsBipartiteWith A B ∨ (G 2).between A B = ⊥ := by
  let C : Set V := {v : V | (v ∈ A ∧ (G 2).neighborSet v ⊆ B) ∨ (v ∈ B ∧ (G 2).neighborSet v ⊆ A)}
  let D : Set V := {v : V | (v ∈ A ∧ (G 2).neighborSet v ⊆ A) ∨ (v ∈ B ∧ (G 2).neighborSet v ⊆ B)}
  have hone : G.IsOneCut C D :=
    isOneCut_bipartite_alignment_partition G hG hr h1 h2_pos h3_pos h23 hcompl hbip
  have hCD_empty : C = ∅ ∨ D = ∅ := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hC_ne, hD_ne⟩ := hboth
    exact not_isNontrivialOneCut_of_counterexample G hG (by omega) hIH h1 h2_pos h3_pos h23
      ((ColouringTemplate.isNontrivialOneCut_iff G C D).mpr ⟨hone, hC_ne, hD_ne⟩)
  have hcompl_CD : IsCompl C D := ((ColouringTemplate.isOneCut_iff G C D).mp hone).1
  rcases hCD_empty with hC0 | hD0
  · right
    ext u v
    simp only [SimpleGraph.between_adj, bot_adj, iff_false, not_and]
    rintro huv2 hcross
    have huD : u ∈ D := by
      have huCD : u ∈ C ∪ D := Set.eq_univ_iff_forall.mp hcompl_CD.sup_eq_top u
      simpa [hC0] using huCD
    rcases hcross with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · rcases huD with ⟨_, huA_sub⟩ | ⟨huB, _⟩
      · exact Set.disjoint_left.mp hcompl.disjoint (huA_sub huv2) hvB
      · exact Set.disjoint_left.mp hcompl.disjoint huA huB
    · rcases huD with ⟨huA, _⟩ | ⟨_, huB_sub⟩
      · exact Set.disjoint_left.mp hcompl.disjoint huA huB
      · exact Set.disjoint_left.mp hcompl.disjoint hvA (huB_sub huv2)
  · left
    refine ⟨hcompl.disjoint, fun u v huv2 ↦ ?_⟩
    have huC : u ∈ C := by
      have huCD : u ∈ C ∪ D := Set.eq_univ_iff_forall.mp hcompl_CD.sup_eq_top u
      simpa [hD0] using huCD
    rcases huC with ⟨huA, huB_sub⟩ | ⟨huB, huA_sub⟩
    · exact Or.inl ⟨huA, huB_sub huv2⟩
    · exact Or.inr ⟨huB, huA_sub huv2⟩

/-- Subgraph-form formulation of Lemma `\ref{lemma: G3 structure}`: for any complementary
bipartition `A ⊔ B` (`IsCompl A B`) of `G 1`, either `G 2 ≤ (⊤ : SimpleGraph V).between A B`
($G_3 \subseteq (A, B)^{(2)}$) or `(G 2).between A B = ⊥` ($G_3 \subseteq A^{(2)} \cup B^{(2)}$). -/
theorem le_between_or_between_eq_bot_of_isBipartiteWith {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcompl : IsCompl A B) (hbip : (G 1).IsBipartiteWith A B) :
    G 2 ≤ (⊤ : SimpleGraph V).between A B ∨ (G 2).between A B = ⊥ := by
  rcases isBipartiteWith_two_or_between_eq_bot_of_isBipartiteWith G hG hr hIH h1 h2_pos h3_pos h23
    hcompl hbip with hbip2 | hbot
  · exact Or.inl fun u v huv ↦ ⟨(G 2).ne_of_adj huv, hbip2.mem_of_adj huv⟩
  · exact Or.inr hbot

end StructureOfTwo

/-! ### 3. Elimination of `r = 3` (`4 ≤ r`) -/

section FourLe

private lemma exists_isCompl_isBipartiteWith {V : Type u} {H : SimpleGraph V}
    (hbip : H.IsBipartite) :
    ∃ A B : Set V, IsCompl A B ∧ H.IsBipartiteWith A B := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have ht_sub : t ⊆ sᶜ := hst.disjoint.subset_compl_left
  refine ⟨s, sᶜ, isCompl_compl, disjoint_compl_right, fun u v huv ↦ ?_⟩
  rcases hst.mem_of_adj huv with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
  · exact Or.inl ⟨hus, ht_sub hvt⟩
  · exact Or.inr ⟨ht_sub hut, hvs⟩

private lemma not_counterexample_three_of_inf_zero_two_ne_bot {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (hIH : ∀ r', 1 ≤ r' → r' < 3 → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / (3 : ℕ)) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / ((3 : ℕ) + 1) < (G 1).minDegree + (G 2).minDegree)
    (hne02 : G 0 ⊓ G 2 ≠ ⊥) : False := by
  classical
  have hbip1 : (G 1).IsBipartite :=
    isBipartite_one_of_inf_zero_two_ne_bot G hG (le_refl 3) hIH h1 h2_pos h3_pos h23 hne02
  obtain ⟨A₀, B₀, hcompl₀, hbip₀⟩ := exists_isCompl_isBipartiteWith hbip1
  obtain ⟨A, B, hcompl, hbip, hcard_le⟩ :
      ∃ A B : Set V, IsCompl A B ∧ (G 1).IsBipartiteWith A B ∧
        #(Set.toFinset A) ≤ #(Set.toFinset B) := by
    by_cases hle : #(Set.toFinset A₀) ≤ #(Set.toFinset B₀)
    · exact ⟨A₀, B₀, hcompl₀, hbip₀, hle⟩
    · exact ⟨B₀, A₀, hcompl₀.symm, hbip₀.symm, by omega⟩
  set sA : Finset V := Set.toFinset A
  set sB : Finset V := Set.toFinset B
  have hAB_sum : #sA + #sB = Fintype.card V := by
    have hdisj : Disjoint sA sB := Set.disjoint_toFinset.mpr hcompl.disjoint
    have huniv : sA ∪ sB = Finset.univ := by
      ext x
      simp only [sA, sB, Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      exact Set.eq_univ_iff_forall.mp hcompl.sup_eq_top x
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hN_ge2 : 2 ≤ Fintype.card V := two_le_card_of_minDegree_pos (G 1) h2_pos
  have hN_lt_2d0 : Fintype.card V < 2 * (G 0).minDegree := by
    have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    have hreal : (Fintype.card V : ℝ) < ((2 * (G 0).minDegree : ℕ) : ℝ) := by
      push_cast
      norm_num at h1
      linarith
    exact_mod_cast hreal
  have hN_lt_2d12 : Fintype.card V < 2 * ((G 1).minDegree + (G 2).minDegree) := by
    have hreal :
        (Fintype.card V : ℝ) < ((2 * ((G 1).minDegree + (G 2).minDegree) : ℕ) : ℝ) := by
      push_cast
      norm_num at h23
      linarith
    exact_mod_cast hreal
  have hsA_lt_d0 : #sA < (G 0).minDegree := by omega
  have hsA_lt_d12 : #sA < (G 1).minDegree + (G 2).minDegree := by omega
  have hsB_ne : sB.Nonempty := Finset.card_pos.mp (by omega)
  rcases isBipartiteWith_two_or_between_eq_bot_of_isBipartiteWith G hG (le_refl 3) hIH h1 h2_pos
    h3_pos h23 hcompl hbip with hbip2 | hbot2
  · obtain ⟨u, hu_sB⟩ := hsB_ne
    have huB : u ∈ B := Set.mem_toFinset.mp hu_sB
    have hnot_sub : ¬ (G 0).neighborFinset u ⊆ sA := by
      intro hsub
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hdu := (G 0).minDegree_le_degree u
      omega
    obtain ⟨v, hvu0, hv_notA⟩ := Finset.not_subset.mp hnot_sub
    rw [SimpleGraph.mem_neighborFinset] at hvu0
    have hvB : v ∈ B :=
      (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top v).resolve_left
        (fun hvA ↦ hv_notA (Set.mem_toFinset.mpr hvA))
    have hsub1 : (G 1).neighborFinset u ⊆ sA := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Set.mem_toFinset.mpr (hbip.mem_of_mem_adj' huB hw.symm)
    have hsub2 : (G 2).neighborFinset v ⊆ sA := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Set.mem_toFinset.mpr (hbip2.mem_of_mem_adj' hvB hw.symm)
    have hdisj : Disjoint ((G 1).neighborFinset u) ((G 2).neighborFinset v) :=
      hG.disjoint_neighborFinset₁₂ hvu0
    have hc : (G 1).degree u + (G 2).degree v ≤ #sA := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    have hdu := (G 1).minDegree_le_degree u
    have hdv := (G 2).minDegree_le_degree v
    omega
  · obtain ⟨b₀, hb₀_sB⟩ := hsB_ne
    have hb₀B : b₀ ∈ B := Set.mem_toFinset.mp hb₀_sB
    have hb₀_pos : 0 < (G 1).degree b₀ := lt_of_lt_of_le h2_pos ((G 1).minDegree_le_degree b₀)
    obtain ⟨u, hb₀u1⟩ := ((G 1).degree_pos_iff_exists_adj b₀).mp hb₀_pos
    have huA : u ∈ A := hbip.mem_of_mem_adj' hb₀B hb₀u1.symm
    have hnot_sub : ¬ (G 0).neighborFinset u ⊆ sA := by
      intro hsub
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hdu := (G 0).minDegree_le_degree u
      omega
    obtain ⟨v, hvu0, hv_notA⟩ := Finset.not_subset.mp hnot_sub
    rw [SimpleGraph.mem_neighborFinset] at hvu0
    have hvB : v ∈ B :=
      (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top v).resolve_left
        (fun hvA ↦ hv_notA (Set.mem_toFinset.mpr hvA))
    have hsub1 : (G 1).neighborFinset v ⊆ sA := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Set.mem_toFinset.mpr (hbip.mem_of_mem_adj' hvB hw.symm)
    have hsub2 : (G 2).neighborFinset u ⊆ sA := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine Set.mem_toFinset.mpr ?_
      rcases (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top w : w ∈ A ∨ w ∈ B) with hwA | hwB
      · exact hwA
      · have hbet : ((G 2).between A B).Adj u w := ⟨hw, Or.inl ⟨huA, hwB⟩⟩
        rw [hbot2] at hbet
        exact False.elim hbet
    have hdisj : Disjoint ((G 1).neighborFinset v) ((G 2).neighborFinset u) :=
      hG.disjoint_neighborFinset₁₂ hvu0.symm
    have hc : (G 1).degree v + (G 2).degree u ≤ #sA := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    have hdv := (G 1).minDegree_le_degree v
    have hdu := (G 2).minDegree_le_degree u
    omega

/-- Corollary `\ref{cor: mindeg r >3}`: in any minimal counterexample to `ForcingMinDegreeBound r`
with `3 ≤ r`, we must have `4 ≤ r`. -/
theorem four_le_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    4 ≤ r := by
  by_contra hlt4
  have hr3 : r = 3 := by omega
  subst hr3
  rcases exists_inf_zero_ne_bot_of_counterexample G hG (le_refl 3) hIH h1 h2_pos h3_pos h23 with
    hne01 | hne02
  · exact not_counterexample_three_of_inf_zero_two_ne_bot G.swap23 hG.swap23 hIH
      (by simpa using h1) (by simpa using h3_pos) (by simpa using h2_pos)
      (by
        simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]
        linarith)
      (by simpa using hne01)
  · exact not_counterexample_three_of_inf_zero_two_ne_bot G hG hIH h1 h2_pos h3_pos h23 hne02

end FourLe

end Papers.arxiv_2305_12772
