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

public import Papers.arxiv_2305_12772.LargeRankFourParts

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disconnectedness at `r = 4`, Lower Bound `7 ≤ r`, and Inductive Step (`r ≥ 3`)

Final stage of the Section 2.2 large-rank induction for `arXiv:2305.12772` (`arXiv:2305.12772v1`),
proved under standard Lean axioms:

1. **Special case `r = 4` and unconditional disconnectedness (`card_right_lt_of_r_eq_four`,
   `exists_common_neighbors_of_r_eq_four`, `not_connected_one_of_r_eq_four`,
   `not_connected_one_of_inf_zero_two_ne_bot`)**: settles `r = 4`, `\delta(G_2) < |V|/6` via a
   `|B| < \frac{15}{29}|V|` balance bound and `G 2`-pair counting, yielding unconditional
   disconnectedness of `G 1` whenever `G 0 ⊓ G 2 ≠ ⊥`.
2. **Lower bound `7 ≤ r` and strong induction (`seven_le_of_counterexample`,
   `forcingMinDegreeBound_step_of_three_le`, `forcingMinDegreeBound_of_two_and_three_le`)**:
   assembles the cyclic four-part partition, rules out `r ≤ 6` by degree disjointness across a
   colour-`1` edge, and concludes all `r ≥ 3` cases by pair counting and strong induction from
   `ForcingMinDegreeBound 2`.

## Main declarations

* `Papers.arxiv_2305_12772.card_right_lt_of_r_eq_four`
* `Papers.arxiv_2305_12772.exists_common_neighbors_of_r_eq_four`
* `Papers.arxiv_2305_12772.not_connected_one_of_r_eq_four`
* `Papers.arxiv_2305_12772.not_connected_one_of_inf_zero_two_ne_bot`
* `Papers.arxiv_2305_12772.seven_le_of_counterexample`
* `Papers.arxiv_2305_12772.forcingMinDegreeBound_step_of_three_le`
* `Papers.arxiv_2305_12772.forcingMinDegreeBound_of_two_and_three_le`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.2, lines 717–764 &
  814–835):
  - Lemma : `card_right_lt_of_r_eq_four`,
    `exists_common_neighbors_of_r_eq_four`, `not_connected_one_of_r_eq_four`,
    `not_connected_one_of_inf_zero_two_ne_bot`
  - Claim  and Theorem :
    `seven_le_of_counterexample`, `forcingMinDegreeBound_step_of_three_le`,
    `forcingMinDegreeBound_of_two_and_three_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Disconnectedness of `G 1` at `r = 4` and Unconditional Disconnectedness -/

section ConnectednessRankFour

/-- Claim `\ref{claim> beta is not too large, r=4 conn}`: when `r = 4`, `\delta(G_2) < |V|/6`,
`A ⊔ B` (`IsCompl A B`) is a bipartition of `G 1`, and `(G 2).between A B = ⊥`, we have
`|B| < \frac{15}{29}|V|`. -/
theorem card_right_lt_of_r_eq_four {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (1 - (1 : ℝ) / (4 : ℕ)) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / ((4 : ℕ) + 1) < (G 1).minDegree + (G 2).minDegree)
    (hd1_lt : ((G 1).minDegree : ℝ) < (Fintype.card V : ℝ) / 6)
    {A B : Set V} [Fintype B] (hcompl : IsCompl A B) (hbip : (G 1).IsBipartiteWith A B)
    (hbot2 : (G 2).between A B = ⊥) : (Fintype.card B : ℝ) < 15 / 29 * Fintype.card V := by
  rw [← Set.toFinset_card B]; classical
  have hN5 : 5 ≤ Fintype.card V := card_lt_r_impossible G (by decide) h1 h2_pos
  let N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  let sA := A.toFinset; let sB := B.toFinset
  by_cases hle : (#sB : ℝ) ≤ N / 2
  · linarith
  · push Not at hle
    obtain ⟨hdisj_AB, huniv_AB, hAB_sum⟩ := toFinset_isCompl_props hcompl
    have hcA : (sA : Set V) = A := Set.coe_toFinset A
    have hcB : (sB : Set V) = B := Set.coe_toFinset B
    have hcompl_s : IsCompl (sA : Set V) (sB : Set V) := hcA.symm ▸ hcB.symm ▸ hcompl
    have hbot2_s : (G 2).between (sA : Set V) (sB : Set V) = ⊥ := hcA.symm ▸ hcB.symm ▸ hbot2
    have hd2_gt : 7 / 30 * N < (G 2).minDegree := by norm_num at h23; linarith
    have hd0_gt : 3 / 4 * N < (G 0).minDegree := by norm_num at h1; linarith
    have hsB_pos : 0 < #sB := by exact_mod_cast (show (0 : ℝ) < #sB by linarith)
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hsB_pos
    obtain ⟨a₀, hb₀a₀⟩ := exists_adj_of_pos h2_pos b₀
    have hsA_pos : 0 < #sA := Finset.card_pos.mpr
      ⟨a₀, Set.mem_toFinset.mpr (hbip.mem_of_mem_adj' (Set.mem_toFinset.mp hb₀) hb₀a₀.symm)⟩
    have hAB_r : (#sA : ℝ) + #sB = Fintype.card V := by exact_mod_cast hAB_sum
    have hsA_lt_d0 : #sA < (G 0).minDegree := by
      exact_mod_cast (show (#sA : ℝ) < (G 0).minDegree by linarith)
    have hsum_symm : ∑ a ∈ sA, #((G 0).neighborFinset a ∩ sB) =
        ∑ b ∈ sB, #((G 0).neighborFinset b ∩ sA) := by
      have h1_sum : ∀ (X Y : Finset V), ∑ x ∈ X, #((G 0).neighborFinset x ∩ Y) =
          ∑ x ∈ X, ∑ y ∈ Y, if (G 0).Adj x y then 1 else 0 := fun X Y ↦
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [SimpleGraph.mem_neighborFinset]
      rw [h1_sum sA sB, h1_sum sB sA, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [(G 0).adj_comm]
    have hlow : #sA * ((G 0).minDegree - #sA) ≤ ∑ a ∈ sA, #((G 0).neighborFinset a ∩ sB) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hpart : #((G 0).neighborFinset a ∩ sA) + #((G 0).neighborFinset a ∩ sB) =
          (G 0).degree a := by
        have hd : Disjoint ((G 0).neighborFinset a ∩ sA) ((G 0).neighborFinset a ∩ sB) :=
          Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_AB)
        rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left, huniv_AB,
          Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
      have : #((G 0).neighborFinset a ∩ sA) ≤ #sA := Finset.card_le_card Finset.inter_subset_right
      have := (G 0).minDegree_le_degree a; omega
    have hupp : (∑ b ∈ sB, #((G 0).neighborFinset b ∩ sA)) + #sB * (G 2).minDegree ≤
        #sB * #sA := by
      rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib, ← smul_eq_mul,
        ← Finset.sum_const]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      obtain ⟨a, hba1⟩ := exists_adj_of_pos h2_pos b
      have haA : a ∈ sA := Set.mem_toFinset.mpr
        (hbip.mem_of_mem_adj' (Set.mem_toFinset.mp hb) hba1.symm)
      have hc := Finset.card_le_card (Finset.union_subset
        (Finset.inter_subset_right (s₁ := (G 0).neighborFinset b))
        (nb_subset_of_between_bot hcompl_s hbot2_s haA))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (hG.disjoint_neighborFinset₀₂ hba1)), SimpleGraph.card_neighborFinset_eq_degree] at hc
      have := (G 2).minDegree_le_degree a; omega
    have hcomb_r : (#sA : ℝ) * (((G 0).minDegree : ℝ) - #sA) + (#sB : ℝ) * (G 2).minDegree ≤
        (#sB : ℝ) * #sA := by
      have hc := Nat.cast_le (α := ℝ).mpr (by omega :
        #sA * ((G 0).minDegree - #sA) + #sB * (G 2).minDegree ≤ #sB * #sA)
      simpa [Nat.cast_sub (le_of_lt hsA_lt_d0)] using hc
    have : (0 : ℝ) < #sA := Nat.cast_pos.mpr hsA_pos
    have : (0 : ℝ) < #sB := Nat.cast_pos.mpr hsB_pos
    have hstrict : (N - #sB) * (3 / 4 * N - (N - #sB)) + (#sB : ℝ) * (7 / 30 * N) <
        (#sB : ℝ) * (N - #sB) := by
      have : (#sA : ℝ) = N - #sB := by linarith
      rw [← this]; nlinarith
    have : (#sB : ℝ) * (N - #sB) -
        ((N - #sB) * (3 / 4 * N - (N - #sB)) + (#sB : ℝ) * (7 / 30 * N)) =
        N / 60 * (15 * N - 29 * (#sB : ℝ)) := by ring
    nlinarith

/-- Claim `\ref{claim: common neighbours in col 3 in B, r=4}`: when `r = 4`, `\delta(G_2) < |V|/6`,
`|A| ≤ |B|`, and `(G 2).between A B = ⊥`, any `a, a' ∈ A` have both a common `G 1`-neighbour in `B`
and a common `G 2`-neighbour in `A`. -/
theorem exists_common_neighbors_of_r_eq_four {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (1 - (1 : ℝ) / (4 : ℕ)) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / ((4 : ℕ) + 1) < (G 1).minDegree + (G 2).minDegree)
    (hd1_lt : ((G 1).minDegree : ℝ) < (Fintype.card V : ℝ) / 6)
    {A B : Set V} [Fintype A] [Fintype B] (hcompl : IsCompl A B)
    (hbip : (G 1).IsBipartiteWith A B) (hbot2 : (G 2).between A B = ⊥)
    (hle_AB : Fintype.card A ≤ Fintype.card B) {a a' : V} (ha : a ∈ A) (ha' : a' ∈ A) :
    ∃ b ∈ B, ∃ a'' ∈ A,
      (G 2).Adj a a'' ∧ (G 2).Adj a' a'' ∧ (G 1).Adj a b ∧ (G 1).Adj a' b := by
  have hB_lt := card_right_lt_of_r_eq_four G hG h1 h2_pos h23 hd1_lt hcompl hbip hbot2
  have hA_card : #A.toFinset = Fintype.card A := Set.toFinset_card A
  have hB_card : #B.toFinset = Fintype.card B := Set.toFinset_card B
  classical
  have hN5 : 5 ≤ Fintype.card V := card_lt_r_impossible G (by decide) h1 h2_pos
  let N : ℝ := (Fintype.card V : ℝ)
  have hd2_gt : 7 / 30 * N < (G 2).minDegree := by norm_num at h23; linarith
  have h3_pos : 0 < (G 2).minDegree := by
    exact_mod_cast (show (0 : ℝ) < (G 2).minDegree by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); linarith)
  obtain ⟨hd1_gt, _⟩ := minDegree_gt_of_counterexample G hG (by decide) h1 h2_pos h3_pos h23
  let sA := A.toFinset; let sB := B.toFinset
  have hsA_le_sB : #sA ≤ #sB := by dsimp [sA, sB]; omega
  have hcA : (sA : Set V) = A := Set.coe_toFinset A
  have hcB : (sB : Set V) = B := Set.coe_toFinset B
  have hcompl_s : IsCompl (sA : Set V) (sB : Set V) := hcA.symm ▸ hcB.symm ▸ hcompl
  have hbot2_s : (G 2).between (sA : Set V) (sB : Set V) = ⊥ := hcA.symm ▸ hcB.symm ▸ hbot2
  have hAB_sum : #sA + #sB = Fintype.card V := (toFinset_isCompl_props hcompl).2.2
  have hne1 : ((G 1).neighborFinset a ∩ (G 1).neighborFinset a').Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
    have hgt_sA : #sA < #((G 0).neighborFinset a ∩ (G 0).neighborFinset a') := by
      have hie :=
        Finset.card_union_add_card_inter ((G 0).neighborFinset a) ((G 0).neighborFinset a')
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hie
      have hu := Finset.card_le_univ ((G 0).neighborFinset a ∪ (G 0).neighborFinset a')
      have h2d0 : Fintype.card V + #sA < 2 * (G 0).minDegree := by
        have h2sA : 2 * (#sA : ℝ) ≤ Fintype.card V := by
          exact_mod_cast (by omega : 2 * #sA ≤ Fintype.card V)
        norm_num at h1
        exact_mod_cast (by linarith : (Fintype.card V : ℝ) + #sA < 2 * (G 0).minDegree)
      have := (G 0).minDegree_le_degree a; have := (G 0).minDegree_le_degree a'; omega
    obtain ⟨b, hb_i, hb_notA⟩ := Finset.not_subset.mp fun hsub ↦
      Nat.lt_irrefl _ (lt_of_lt_of_le hgt_sA (Finset.card_le_card hsub))
    obtain ⟨hab0, ha'b0⟩ := Finset.mem_inter.mp hb_i
    rw [SimpleGraph.mem_neighborFinset] at hab0 ha'b0
    have hbB : b ∈ sB := Set.mem_toFinset.mpr <|
      (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top b).resolve_left
        fun hbA ↦ hb_notA (Set.mem_toFinset.mpr hbA)
    have hsub1 : ∀ x ∈ A, (G 1).neighborFinset x ⊆ sB := fun x hx _ hw ↦ Set.mem_toFinset.mpr
      (hbip.mem_of_mem_adj hx ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
    have hsub2 := nb_subset_of_between_bot hcompl_s.symm
      (SimpleGraph.between_comm (G := G 2) (s := (sB : Set V)) (t := (sA : Set V)) |>.trans hbot2_s)
      hbB
    have hc3 := Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (hsub1 a ha) (hsub1 a' ha')) hsub2)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hG.disjoint_neighborFinset₁₂ hab0, hG.disjoint_neighborFinset₁₂ ha'b0⟩),
      Finset.card_union_of_disjoint hempty, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc3
    have hsum_le : 2 * ((G 1).minDegree : ℝ) + (G 2).minDegree ≤ Fintype.card B := by
      have := (G 1).minDegree_le_degree a; have := (G 1).minDegree_le_degree a'
      have := (G 2).minDegree_le_degree b
      have hc3' : 2 * (G 1).minDegree + (G 2).minDegree ≤ #B.toFinset := by
        change _ ≤ #sB at hc3; dsimp [sB] at hc3; omega
      exact_mod_cast (by omega : 2 * (G 1).minDegree + (G 2).minDegree ≤ Fintype.card B)
    norm_num at hd1_gt h23; linarith
  obtain ⟨a'', haa''2, ha'a''2⟩ := exists_adj_of_inter
    (card_inter_neighborFinset_gt_of_nonempty G hG (by decide) h1 h2_pos h3_pos h23
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne1).2.1
  obtain ⟨b, hab1, ha'b1⟩ := exists_adj_of_inter hne1
  have ha''A : a'' ∈ A := Set.mem_toFinset.mp <|
    nb_subset_of_between_bot hcompl_s hbot2_s (Set.mem_toFinset.mpr ha)
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr haa''2)
  exact ⟨b, hbip.mem_of_mem_adj ha hab1, a'', ha''A, haa''2, ha'a''2, hab1, ha'b1⟩

/-- Lemma `\ref{lemma: G2 not connected, r=4}`: when `r = 4` and `\delta(G_2) < |V|/6` in a minimal
counterexample with bipartition `A ⊔ B` of `G 1`, `G 1` is not connected. -/
theorem not_connected_one_of_r_eq_four {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (hIH : ∀ r', 1 ≤ r' → r' < 4 → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / (4 : ℕ)) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / ((4 : ℕ) + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcompl : IsCompl A B) (hbip : (G 1).IsBipartiteWith A B)
    (hd1_lt : ((G 1).minDegree : ℝ) < (Fintype.card V : ℝ) / 6) : ¬ (G 1).Connected := by
  classical
  intro hconn1
  let N : ℝ := (Fintype.card V : ℝ)
  have hN5 : 5 ≤ Fintype.card V := card_lt_r_impossible G (by decide) h1 h2_pos
  have hd2_gt : 7 / 30 * N < (G 2).minDegree := by norm_num at h23; linarith
  rcases isBipartiteWith_two_or_between_eq_bot_of_isBipartiteWith G hG (by decide) hIH h1 h2_pos
    h3_pos h23 hcompl hbip with hbip2 | hbot2
  · have hnot_conn2 : ¬ (G.swap23 1).Connected :=
      not_connected_one_of_minDegree_ge G.swap23 hG.swap23 (le_refl 4) hIH (by simpa using h1)
        (by simpa using h3_pos) (by simpa using h2_pos)
        (by simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]; linarith)
        hcompl (by simpa using hbip2)
        (by simp only [ColouringTemplate.swap23_one]; norm_num; linarith)
    obtain ⟨P, i, j, hdisj, _, hP_ne, _, _, _, hij23, hG1_le, _, _, _, _⟩ :=
      exists_four_part_structure G.swap23 hG.swap23 (by decide) hIH (by simpa using h1)
        (by simpa using h3_pos) (by simpa using h2_pos)
        (by simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]; linarith)
        hcompl (by simpa using hbip2) hnot_conn2
    simp only [ColouringTemplate.swap23_two] at hG1_le
    have hi1 : i ≠ 1 := by rcases hij23 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hij_ne : i ≠ j := by rcases hij23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hj0 : j ≠ 0 := by rcases hij23 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hclosed : ∀ {u w : V}, (G 1).Walk u w → u ∈ P 0 ∪ P i → w ∈ P 0 ∪ P i := by
      intro u w p; induction p with
      | nil => exact id
      | cons huv _ ih =>
          intro hu; apply ih
          rcases hG1_le huv with ⟨_, ⟨_, hv⟩ | ⟨_, hv⟩⟩ | ⟨_, ⟨hu1, _⟩ | ⟨huj, _⟩⟩
          · exact Or.inr hv
          · exact Or.inl hv
          · exact (hu.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 4) ≠ 1)) · hu1)
              (Set.disjoint_left.mp (hdisj hi1) · hu1)).elim
          · exact (hu.elim (Set.disjoint_left.mp (hdisj hj0.symm) · huj)
              (Set.disjoint_left.mp (hdisj hij_ne) · huj)).elim
    obtain ⟨x₀, hx₀⟩ := hP_ne 0; obtain ⟨x₁, hx₁⟩ := hP_ne 1; obtain ⟨p⟩ := hconn1 x₀ x₁
    exact (hclosed p (Or.inl hx₀)).elim
      (Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 4) ≠ 0)) hx₁)
      (Set.disjoint_left.mp (hdisj hi1.symm) hx₁)
  · obtain ⟨sA, sB, hcompl', hbip', hAB_sum, hle_AB, hswap⟩ :=
      exists_finset_bipartition_le hcompl hbip
    have hbot2' : (G 2).between (sA : Set V) (sB : Set V) = ⊥ := by
      rcases hswap with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · rwa [hA, hB]
      · rw [hB, hA, SimpleGraph.between_comm (G := G 2) (s := B) (t := A)]; exact hbot2
    have hB_lt := card_right_lt_of_r_eq_four G hG h1 h2_pos h23 hd1_lt hcompl' hbip' hbot2'
    have hle_card : Fintype.card ↥(sA : Set V) ≤ Fintype.card ↥(sB : Set V) := by
      simpa only [← Set.toFinset_card, Finset.toFinset_coe] using hle_AB
    have hsA_gt : 14 / 29 * N < (#sA : ℝ) := by
      have : (#sA : ℝ) + #sB = Fintype.card V := by exact_mod_cast hAB_sum
      simp only [← Set.toFinset_card, Finset.toFinset_coe] at hB_lt; linarith
    have hsA_ge2 : 2 ≤ #sA := by
      have : (2 : ℝ) < #sA := by have : (5 : ℝ) ≤ N := Nat.cast_le.mpr hN5; linarith
      exact_mod_cast le_of_lt this
    have hΔ₂_lt : ((G 2).maxDegree : ℝ) < N / 4 := by
      simpa using ColouringTemplate.maxDegree_lt_div_of_isGallai G.swap23 hG.swap23 (r := 4)
        (by decide) (by simpa using h1) (by simpa using h2_pos)
    have hd12_le : (G 1).minDegree ≤ (G 2).minDegree := by
      exact_mod_cast le_of_lt (show ((G 1).minDegree : ℝ) < (G 2).minDegree by linarith)
    have hlt := mul_card_offDiag_lt_card_mul_maxDegree (G 2) (S := sA) (T := sA) hsA_ge2
      (le_trans h3_pos (G 2).minDegree_le_maxDegree) (c := 3 / 20 * N) (D := N / 4)
      (by positivity) hΔ₂_lt
      (fun p hp _ hw ↦ nb_subset_of_between_bot hcompl' hbot2'
        (Finset.mem_offDiag.mp hp).1 (Finset.mem_inter.mp hw).1)
      (fun p hp ↦ by
        obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hp
        obtain ⟨b, _, _, _, _, _, h1b, h2b⟩ := exists_common_neighbors_of_r_eq_four G hG h1
          h2_pos h23 hd1_lt hcompl' hbip' hbot2' hle_card hp1 hp2
        have hmax : max (G 2).minDegree (G 2).minDegree =
            max (G 1).minDegree (G 2).minDegree := by
          rw [max_self, eq_comm, max_eq_right hd12_le]
        have hgt := card_inter_neighborFinset_gt_of_nonempty_of_max G hG (r := 4) (by decide) h1 h23
          (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hmax (nonempty_inter_nb h1b h2b)
        norm_num at hgt; exact hgt)
    rw [mul_assoc] at hlt
    have hsA_pos : (0 : ℝ) < #sA := Nat.cast_pos.mpr (by omega)
    have hcancel := lt_of_mul_lt_mul_left hlt (le_of_lt hsA_pos)
    have : (14 / 29 * N - 1) * (3 / 20 * N) < (N / 4) * (N / 4 - 1) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hcancel
    nlinarith

/-- Unconditional disconnectedness of `G 1` whenever `G 0 ⊓ G 2 ≠ ⊥` in a minimal counterexample
with `3 ≤ r`. -/
theorem not_connected_one_of_inf_zero_two_ne_bot {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hne02 : G 0 ⊓ G 2 ≠ ⊥) : ¬ (G 1).Connected := by
  have hr4 : 4 ≤ r := four_le_of_counterexample G hG hr hIH h1 h2_pos h3_pos h23
  obtain ⟨A, B, hcompl, hbip⟩ := exists_isCompl_isBipartiteWith'
    (isBipartite_one_of_inf_zero_two_ne_bot G hG hr hIH h1 h2_pos h3_pos h23 hne02)
  by_cases hr_eq4 : r = 4
  · subst hr_eq4
    by_cases hd1 : 2 * (Fintype.card V : ℝ) / (3 * (4 : ℕ)) ≤ (G 1).minDegree
    · exact not_connected_one_of_minDegree_ge G hG (le_refl 4) hIH h1 h2_pos h3_pos h23 hcompl
        hbip hd1
    · exact not_connected_one_of_r_eq_four G hG hIH h1 h2_pos h3_pos h23 hcompl hbip
        (by norm_num at hd1; linarith)
  · exact not_connected_one_of_minDegree_ge G hG hr4 hIH h1 h2_pos h3_pos h23 hcompl hbip
      (minDegree_ge_two_div_three_mul_of_five_le G hG (by omega) h1 h2_pos h3_pos h23)

end ConnectednessRankFour

/-! ### 2. Lower Bound `7 ≤ r`, Final Contradiction, and Strong Induction (`r ≥ 3`) -/

section SevenLeAndInduction

private def partner03 : Fin 4 → Fin 4 | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
private def σ₁₃ : Fin 4 → Fin 4 | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1
private def σ₂₃ : Fin 4 → Fin 4 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
private def σ₀₂ : Fin 4 → Fin 4 | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1

private structure IsCyclicFourPart {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) (U : Fin 4 → Finset V) : Prop where
  disjoint : Pairwise fun a b ↦ Disjoint (U a) (U b)
  mem_univ : ∀ x : V, ∃ a : Fin 4, x ∈ U a
  nonempty : ∀ a : Fin 4, (U a).Nonempty
  mem_one : ∀ a {x z}, x ∈ U a → (G 1).Adj x z → z ∈ U (partner01 a)
  mem_two : ∀ a {x z}, x ∈ U a → (G 2).Adj x z → z ∈ U (partner03 a)
  conn_one : ∀ a : Fin 4, ((G 1).induce ((U a : Set V) ∪ U (partner01 a))).Connected
  conn_two : ∀ a : Fin 4, ((G 2).induce ((U a : Set V) ∪ U (partner03 a))).Connected

private lemma IsCyclicFourPart.sum_card {V : Type u} [Fintype V] [DecidableEq V]
    {G : ColouringTemplate V 3} {U : Fin 4 → Finset V} (hU : IsCyclicFourPart G U) :
    #(U 0) + #(U 1) + #(U 2) + #(U 3) = Fintype.card V := by
  have hb : (Finset.univ : Finset (Fin 4)).biUnion U = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hU.mem_univ x
  have hc := congrArg Finset.card hb
  rw [Finset.card_biUnion (fun _ _ _ _ hab ↦ hU.disjoint hab), Finset.card_univ,
    show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide] at hc
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_singleton] at hc; omega

private lemma IsCyclicFourPart.perm {V : Type u} [Fintype V] [DecidableEq V]
    {G : ColouringTemplate V 3} {U : Fin 4 → Finset V} (h : IsCyclicFourPart G U)
    {σ : Fin 4 → Fin 4} (hinv : ∀ a, σ (σ a) = a)
    (h1 : ∀ a, σ (partner01 a) = partner01 (σ a)) (h2 : ∀ a, σ (partner03 a) = partner03 (σ a)) :
    IsCyclicFourPart G (fun a ↦ U (σ a)) where
  disjoint a b hab := h.disjoint fun heq ↦ hab (by rw [← hinv a, heq, hinv b])
  mem_univ x := let ⟨a, ha⟩ := h.mem_univ x; ⟨σ a, (hinv a).symm ▸ ha⟩
  nonempty a := h.nonempty (σ a)
  mem_one a {_ _} hx hxz := by have hm := h.mem_one (σ a) hx hxz; rwa [← h1 a] at hm
  mem_two a {_ _} hx hxz := by have hm := h.mem_two (σ a) hx hxz; rwa [← h2 a] at hm
  conn_one a := by rw [h1 a]; exact h.conn_one (σ a)
  conn_two a := by rw [h2 a]; exact h.conn_two (σ a)

private lemma IsCyclicFourPart.of_swap23 {V : Type u} [Fintype V] [DecidableEq V]
    {G : ColouringTemplate V 3} {U : Fin 4 → Finset V} (h : IsCyclicFourPart G.swap23 U) :
    IsCyclicFourPart G (fun a ↦ U (σ₁₃ a)) := by
  have hinv : ∀ a, σ₁₃ (σ₁₃ a) = a := by decide
  have h12 : ∀ a, σ₁₃ (partner01 a) = partner03 (σ₁₃ a) := fun a ↦ by
    fin_cases a <;> simp [σ₁₃, partner03]
  have h21 : ∀ a, σ₁₃ (partner03 a) = partner01 (σ₁₃ a) := fun a ↦ by
    fin_cases a <;> simp [σ₁₃, partner03]
  refine ⟨fun a b hab ↦ h.disjoint fun heq ↦ hab (by rw [← hinv a, heq, hinv b]),
    fun x ↦ let ⟨a, ha⟩ := h.mem_univ x; ⟨σ₁₃ a, (hinv a).symm ▸ ha⟩, fun a ↦ h.nonempty (σ₁₃ a),
    fun a {x z} hx hxz ↦ by
      have hm := h.mem_two (σ₁₃ a) hx (by simpa [ColouringTemplate.swap23_two] using hxz)
      rwa [← h12 a] at hm,
    fun a {x z} hx hxz ↦ by
      have hm := h.mem_one (σ₁₃ a) hx (by simpa [ColouringTemplate.swap23_one] using hxz)
      rwa [← h21 a] at hm,
    fun a ↦ by rw [h12 a]; simpa only [ColouringTemplate.swap23_two] using h.conn_two (σ₁₃ a),
    fun a ↦ by rw [h21 a]; simpa only [ColouringTemplate.swap23_one] using h.conn_one (σ₁₃ a)⟩

private lemma isCyclicFourPart_of_sets {V : Type u} [Fintype V] [DecidableEq V]
    {G : ColouringTemplate V 3} {P : Fin 4 → Set V}
    (hdisj : Pairwise fun a b ↦ Disjoint (P a) (P b)) (hcov : (⋃ a, P a) = Set.univ)
    (hne : ∀ a, (P a).Nonempty)
    (hG1 : G 1 ≤ (⊤ : SimpleGraph V).between (P 0) (P 1) ⊔
      (⊤ : SimpleGraph V).between (P 2) (P 3))
    (hG2 : G 2 ≤ (⊤ : SimpleGraph V).between (P 0) (P 3) ⊔
      (⊤ : SimpleGraph V).between (P 1) (P 2))
    (hc01 : ((G 1).induce (P 0 ∪ P 1)).Connected)
    (hc23 : ((G 1).induce (P 2 ∪ P 3)).Connected)
    (hc03 : ((G 2).induce (P 0 ∪ P 3)).Connected)
    (hc12 : ((G 2).induce (P 1 ∪ P 2)).Connected) :
    IsCyclicFourPart G (fun a ↦ (Set.toFinite (P a)).toFinset) := by
  have hcU : ∀ a, (((Set.toFinite (P a)).toFinset : Finset V) : Set V) = P a :=
    fun a ↦ (Set.toFinite (P a)).coe_toFinset
  let Q : Fin 4 → Set V | 0 => P 0 | 1 => P 3 | 2 => P 1 | 3 => P 2
  have hdisjQ : Pairwise fun a b ↦ Disjoint (Q a) (Q b) := by
    intro a b hab; fin_cases a <;> fin_cases b
    all_goals first | exact (hab rfl).elim | exact hdisj (by decide)
  have hfin4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    intro a; fin_cases a <;> simp
  refine ⟨fun _ _ hab ↦ Finset.disjoint_left.mpr fun _ hxa hxb ↦
      Set.disjoint_left.mp (hdisj hab) ((Set.toFinite _).mem_toFinset.mp hxa)
        ((Set.toFinite _).mem_toFinset.mp hxb),
    fun x ↦ let ⟨a, ha⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hcov x)
      ⟨a, (Set.toFinite _).mem_toFinset.mpr ha⟩,
    fun a ↦ (Set.toFinite _).toFinset_nonempty.mpr (hne a),
    fun a {_ _} hx hxz ↦ (Set.toFinite _).mem_toFinset.mpr
      (mem_partner01_of_adj hdisj hG1 ((Set.toFinite _).mem_toFinset.mp hx) hxz),
    fun a {_ _} hx hxz ↦ (Set.toFinite _).mem_toFinset.mpr (by
      have hxP := (Set.toFinite _).mem_toFinset.mp hx
      rcases hfin4 a with rfl | rfl | rfl | rfl
      · have h := mem_partner01_of_adj hdisjQ hG2 (a := 0) hxP hxz
        rwa [partner01_zero] at h
      · have h := mem_partner01_of_adj hdisjQ hG2 (a := 2) hxP hxz
        rwa [partner01_two] at h
      · have h := mem_partner01_of_adj hdisjQ hG2 (a := 3) hxP hxz
        rwa [partner01_three] at h
      · have h := mem_partner01_of_adj hdisjQ hG2 (a := 1) hxP hxz
        rwa [partner01_one] at h), ?_, ?_⟩
  · intro a; rcases hfin4 a with rfl | rfl | rfl | rfl
    · rw [partner01_zero, hcU, hcU]; exact hc01
    · rw [partner01_one, hcU, hcU]; exact Set.union_comm (P 0) (P 1) ▸ hc01
    · rw [partner01_two, hcU, hcU]; exact hc23
    · rw [partner01_three, hcU, hcU]; exact Set.union_comm (P 2) (P 3) ▸ hc23
  · intro a; rcases hfin4 a with rfl | rfl | rfl | rfl
    · dsimp only [partner03]; rw [hcU, hcU]; exact hc03
    · dsimp only [partner03]; rw [hcU, hcU]; exact hc12
    · dsimp only [partner03]; rw [hcU, hcU]; exact Set.union_comm (P 1) (P 2) ▸ hc12
    · dsimp only [partner03]; rw [hcU, hcU]; exact Set.union_comm (P 0) (P 3) ▸ hc03

private lemma exists_isCyclicFourPart_of_inf_ne_bot {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hne02 : G 0 ⊓ G 2 ≠ ⊥) : ∃ U : Fin 4 → Finset V, IsCyclicFourPart G U := by
  classical
  obtain ⟨A, B, hcompl, hbip⟩ := exists_isCompl_isBipartiteWith'
    (isBipartite_one_of_inf_zero_two_ne_bot G hG hr hIH h1 h2_pos h3_pos h23 hne02)
  have hnc := not_connected_one_of_inf_zero_two_ne_bot G hG hr hIH h1 h2_pos h3_pos h23 hne02
  obtain ⟨P₀, i, j, hdisj₀, hcov₀, hne₀, _, _, hG1₀, hij, hG2₀, hc01₀, hc23₀, hc0i₀, hc1j₀⟩ :=
    exists_four_part_structure G hG hr hIH h1 h2_pos h3_pos h23 hcompl hbip hnc
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hinv : ∀ a, σ₂₃ (σ₂₃ a) = a := by decide
    refine ⟨_, isCyclicFourPart_of_sets (P := fun a ↦ P₀ (σ₂₃ a))
      (fun a b hab ↦ hdisj₀ fun h ↦ hab (by rw [← hinv a, h, hinv b])) ?_
      (fun a ↦ hne₀ (σ₂₃ a)) ?_ hG2₀ hc01₀ (Set.union_comm (P₀ 2) (P₀ 3) ▸ hc23₀)
      hc0i₀ hc1j₀⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hcov₀ x)
      exact ⟨σ₂₃ a, (hinv a).symm ▸ ha⟩
    · dsimp only [σ₂₃]; rwa [SimpleGraph.between_comm (G := ⊤) (s := P₀ 3) (t := P₀ 2)]
  · exact ⟨_, isCyclicFourPart_of_sets hdisj₀ hcov₀ hne₀ hG1₀ hG2₀ hc01₀ hc23₀ hc0i₀ hc1j₀⟩

private lemma exists_isCyclicFourPart {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    ∃ U : Fin 4 → Finset V, IsCyclicFourPart G U := by
  rcases exists_inf_zero_ne_bot_of_counterexample G hG hr hIH h1 h2_pos h3_pos h23 with h01 | h02
  · obtain ⟨U, hU⟩ := exists_isCyclicFourPart_of_inf_ne_bot G.swap23 hG.swap23 hr hIH
      (by simpa using h1) (by simpa using h3_pos) (by simpa using h2_pos)
      (by simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]; linarith)
      (by simpa using h01)
    exact ⟨_, hU.of_swap23⟩
  · exact exists_isCyclicFourPart_of_inf_ne_bot G hG hr hIH h1 h2_pos h3_pos h23 h02

/-- Claim `\ref{claim: mindeg r>7}`: any minimal counterexample to `ForcingMinDegreeBound r` with
`3 ≤ r` must satisfy `7 ≤ r`. -/
theorem seven_le_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) : 7 ≤ r := by
  classical
  have hr4 : 4 ≤ r := four_le_of_counterexample G hG hr hIH h1 h2_pos h3_pos h23
  obtain ⟨U₀, hU₀⟩ := exists_isCyclicFourPart G hG hr hIH h1 h2_pos h3_pos h23
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ
    (fun a : Fin 4 ↦ #(U₀ a)) Finset.univ_nonempty
  have hp01 := hU₀.perm (σ := partner01) partner01_involutive (fun _ ↦ rfl)
    (fun a ↦ by fin_cases a <;> simp [partner03])
  have hrot := hU₀.perm (σ := σ₀₂) (by decide) (fun a ↦ by fin_cases a <;> simp [σ₀₂]) (by decide)
  obtain ⟨U, hU, hmax0⟩ : ∃ U, IsCyclicFourPart G U ∧ ∀ a, #(U a) ≤ #(U 0) := by
    fin_cases m
    · exact ⟨U₀, hU₀, fun a ↦ hm_max a (Finset.mem_univ a)⟩
    · exact ⟨_, hp01, fun a ↦ partner01_zero ▸ hm_max (partner01 a) (Finset.mem_univ _)⟩
    · exact ⟨_, hrot, fun a ↦ hm_max (σ₀₂ a) (Finset.mem_univ _)⟩
    · exact ⟨_, hrot.perm (σ := partner01) partner01_involutive (fun _ ↦ rfl)
          (fun a ↦ by fin_cases a <;> simp [partner03]),
        fun a ↦ partner01_zero ▸ hm_max (σ₀₂ (partner01 a)) (Finset.mem_univ _)⟩
  have hsum4 := hU.sum_card
  have hN_ge : r + 1 ≤ Fintype.card V := card_lt_r_impossible G (by omega) h1 h2_pos
  have h012 : #(U 1) ≤ #(U 0) ∧ #(U 2) ≤ #(U 0) ∧ #(U 3) ≤ #(U 0) := ⟨hmax0 1, hmax0 2, hmax0 3⟩
  obtain ⟨w₃, hw₃⟩ := hU.nonempty 3; obtain ⟨w₁, hw₁⟩ := hU.nonempty 1
  have hd1_le2 : (G 1).minDegree ≤ #(U 2) :=
    ((G 1).minDegree_le_degree w₃).trans <| (SimpleGraph.card_neighborFinset_eq_degree (G 1) w₃) ▸
      Finset.card_le_card (t := U 2) fun _ hz ↦ partner01_three ▸
        hU.mem_one 3 hw₃ ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
  have hd2_le2 : (G 2).minDegree ≤ #(U 2) :=
    ((G 2).minDegree_le_degree w₁).trans <| (SimpleGraph.card_neighborFinset_eq_degree (G 2) w₁) ▸
      Finset.card_le_card (t := U 2) fun _ hz ↦
        hU.mem_two 1 hw₁ ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
  obtain ⟨u, hu2⟩ := hU.nonempty 2
  have hnot_disj0 : ¬ Disjoint ((G 0).neighborFinset u) (U 0) := by
    intro hdisj0
    have hc := Finset.card_le_univ ((G 0).neighborFinset u ∪ U 0)
    rw [Finset.card_union_of_disjoint hdisj0, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hdu := (G 0).minDegree_le_degree u
    have hd0_le : ((G 0).minDegree : ℝ) + #(U 0) ≤ Fintype.card V := by
      exact_mod_cast (by omega : (G 0).minDegree + #(U 0) ≤ Fintype.card V)
    have h4U0 : (Fintype.card V : ℝ) ≤ 4 * (#(U 0) : ℝ) := by
      exact_mod_cast (by omega : Fintype.card V ≤ 4 * #(U 0))
    have : (1 : ℝ) / r ≤ 1 / 4 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hr4)
    nlinarith
  obtain ⟨v, hvu0, hv0⟩ := Finset.not_disjoint_iff.mp hnot_disj0
  rw [SimpleGraph.mem_neighborFinset] at hvu0
  have hdisj_nb : ∀ {x y : V} {a b k : Fin 4}, (G 0).Adj x y → x ∈ U a → y ∈ U b →
      partner01 a = k → partner03 b = k → (G 1).minDegree + (G 2).minDegree ≤ #(U k) := by
    intro x y a b k hxy hxa hyb h1k h2k
    have hc := Finset.card_le_card (Finset.union_subset
      (fun _ hz ↦ h1k ▸ hU.mem_one a hxa ((SimpleGraph.mem_neighborFinset _ _ _).mp hz))
      (fun _ hz ↦ h2k ▸ hU.mem_two b hyb ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)))
    rw [Finset.card_union_of_disjoint (hG.disjoint_neighborFinset₁₂ hxy),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have := (G 1).minDegree_le_degree x; have := (G 2).minDegree_le_degree y; omega
  have hU1_ge : (G 1).minDegree + (G 2).minDegree ≤ #(U 1) :=
    hdisj_nb hvu0.symm hv0 hu2 partner01_zero rfl
  have hU3_ge : (G 1).minDegree + (G 2).minDegree ≤ #(U 3) :=
    hdisj_nb hvu0 hu2 hv0 partner01_two rfl
  have h7_r : 7 * (((G 1).minDegree : ℝ) + (G 2).minDegree) ≤ 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 7 * ((G 1).minDegree + (G 2).minDegree) ≤ 2 * Fintype.card V)
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h23_mul := (div_lt_iff₀ hr1_pos).mp h23
  have h7_mul := mul_le_mul_of_nonneg_right h7_r (le_of_lt hr1_pos)
  have h6 : 6 < r := by exact_mod_cast (by nlinarith : (6 : ℝ) < r)
  omega

private lemma reachable_of_induce_walk {V : Type u} {H : SimpleGraph V} {S : Set V} :
    ∀ {a b : ↥S} (_ : (H.induce S).Walk a b), H.Reachable a.1 b.1
  | _, _, .nil => Reachable.rfl
  | _, _, .cons hab p => (show H.Adj _ _ from hab).reachable.trans (reachable_of_induce_walk p)

private lemma seven_le_pair_contradiction {r : ℕ} (hr7 : 7 ≤ r) {N N' : ℝ}
    (hN_pos : 0 < N) (hN'_ge : N / 2 ≤ N')
    (hcancel : (N' / 2 - 1) * (((r : ℝ) - 1) / (r * (r + 1)) * N) < (N / r) * (N / r - 1)) :
    False := by
  have hpoly := pair_bound_poly_pos (by omega) hN_pos hcancel
  have hr7_r : (7 : ℝ) ≤ r := by exact_mod_cast hr7
  have : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) * (N' - N / 2) := mul_nonneg (by nlinarith) (by linarith)
  have : 2 * ((r : ℝ) + 1) * (N - r) - (r : ℝ) * ((r : ℝ) - 1) * (N' - 2) +
      (r : ℝ) * ((r : ℝ) - 1) * (N' - N / 2) =
      - (N / 2 * (((r : ℝ) - 7) * ((r : ℝ) + 2) + 10) + 4 * r) := by ring
  have : 0 ≤ N / 2 * (((r : ℝ) - 7) * ((r : ℝ) + 2) + 10) + 4 * r :=
    add_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
  linarith

private lemma not_counterexample_of_three_le_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr7 : 7 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hdeg_le : (G 2).minDegree ≤ (G 1).minDegree)
    {U₀ : Fin 4 → Finset V} (hU₀ : IsCyclicFourPart G U₀) : False := by
  obtain ⟨U₁, hU₁, hhalf_ge⟩ : ∃ U₁, IsCyclicFourPart G U₁ ∧
      #(U₁ 2) + #(U₁ 3) ≤ #(U₁ 0) + #(U₁ 1) := by
    by_cases hle : #(U₀ 2) + #(U₀ 3) ≤ #(U₀ 0) + #(U₀ 1)
    · exact ⟨U₀, hU₀, hle⟩
    · exact ⟨_, hU₀.perm (σ := σ₀₂) (by decide)
          (fun a ↦ by fin_cases a <;> simp [σ₀₂]) (by decide), by dsimp [σ₀₂]; omega⟩
  obtain ⟨U, hU, hhalf, h10⟩ : ∃ U, IsCyclicFourPart G U ∧
      #(U 2) + #(U 3) ≤ #(U 0) + #(U 1) ∧ #(U 1) ≤ #(U 0) := by
    by_cases hle : #(U₁ 1) ≤ #(U₁ 0)
    · exact ⟨U₁, hU₁, hhalf_ge, hle⟩
    · exact ⟨_, hU₁.perm (σ := partner01) partner01_involutive (fun _ ↦ rfl)
          (fun a ↦ by fin_cases a <;> simp [partner03]),
        by simp only [partner01_zero, partner01_one, partner01_two, partner01_three]; omega,
        by simp only [partner01_zero, partner01_one]; omega⟩
  have hsum4 := hU.sum_card
  have hN_ge : r + 1 ≤ Fintype.card V := card_lt_r_impossible G (by omega) h1 h2_pos
  have hbip02 : (G 1).IsBipartiteWith ((U 0 : Set V) ∪ U 2) ((U 1 : Set V) ∪ U 3) := by
    refine ⟨Set.disjoint_left.mpr fun x hx02 hx13 ↦ ?_, fun u v huv ↦ ?_⟩
    · rcases hx02 with h0 | h2 <;> rcases hx13 with h1' | h3
      · exact Finset.disjoint_left.mp (hU.disjoint (by decide : (0 : Fin 4) ≠ 1)) h0 h1'
      · exact Finset.disjoint_left.mp (hU.disjoint (by decide : (0 : Fin 4) ≠ 3)) h0 h3
      · exact Finset.disjoint_left.mp (hU.disjoint (by decide : (2 : Fin 4) ≠ 1)) h2 h1'
      · exact Finset.disjoint_left.mp (hU.disjoint (by decide : (2 : Fin 4) ≠ 3)) h2 h3
    · obtain ⟨a, hua⟩ := hU.mem_univ u; fin_cases a
      · exact Or.inl ⟨Or.inl hua, Or.inl (partner01_zero ▸ hU.mem_one 0 hua huv)⟩
      · exact Or.inr ⟨Or.inl hua, Or.inl (partner01_one ▸ hU.mem_one 1 hua huv)⟩
      · exact Or.inl ⟨Or.inr hua, Or.inr (partner01_two ▸ hU.mem_one 2 hua huv)⟩
      · exact Or.inr ⟨Or.inr hua, Or.inr (partner01_three ▸ hU.mem_one 3 hua huv)⟩
  have hd1_ge := minDegree_ge_two_div_three_mul_of_five_le G hG (by omega) h1 h2_pos h3_pos h23
  have hhalf_lt := half_sum_pair_lt_of_offDiag (G 1) (S := U 0) (T := U 1) (by omega) (by omega)
    (by omega) h10 (le_trans h2_pos (G 1).minDegree_le_maxDegree)
    (ColouringTemplate.maxDegree_lt_div_of_isGallai G hG (by omega) h1 h3_pos)
    (fun p hp _ hw ↦ partner01_zero ▸ hU.mem_one 0 (Finset.mem_offDiag.mp hp).1
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1))
    (fun p hp ↦ by
      obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hp
      obtain ⟨walk⟩ := hU.conn_one 0 ⟨p.1, Or.inl hp1⟩ ⟨p.2, Or.inl hp2⟩
      have hne2 := (card_inter_neighborFinset_gt_of_connectedComponent G hG (by omega) h1 h2_pos
        h3_pos h23 hbip02 hd1_ge (Or.inl ⟨Or.inl hp1, Or.inl hp2⟩)
        (reachable_of_induce_walk walk)).2.1
      have hmax : max (G 1).minDegree (G 1).minDegree = max (G 1).minDegree (G 2).minDegree := by
        rw [max_self, eq_comm, max_eq_left hdeg_le]
      exact card_inter_neighborFinset_gt_of_nonempty_of_max G hG (by omega) h1 h23
        (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hmax hne2)
  have hN'_ge : (Fintype.card V : ℝ) / 2 ≤ (#(U 0) : ℝ) + #(U 1) := by
    have : (Fintype.card V : ℝ) ≤ 2 * ((#(U 0) : ℝ) + #(U 1)) := by
      exact_mod_cast (by omega : Fintype.card V ≤ 2 * (#(U 0) + #(U 1)))
    linarith
  exact seven_le_pair_contradiction hr7 (Nat.cast_pos.mpr (by omega)) hN'_ge hhalf_lt

/-- Strong-induction step for Theorem `\ref{theorem: r >2 case}`: for every `r ≥ 3`, if
`ForcingMinDegreeBound r'` holds for all `1 ≤ r' < r`, then `ForcingMinDegreeBound r` holds. -/
theorem forcingMinDegreeBound_step_of_three_le {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r') :
    ForcingMinDegreeBound.{u} r := by
  rw [forcingMinDegreeBound_iff]
  intro _ V _ G _ _ _ hG h1 h2_pos h3_pos
  classical
  by_contra h23; push Not at h23
  have hr7 : 7 ≤ r := seven_le_of_counterexample G hG hr hIH h1 h2_pos h3_pos h23
  obtain ⟨U₀, hU₀⟩ := exists_isCyclicFourPart G hG hr hIH h1 h2_pos h3_pos h23
  by_cases hdeg : (G 2).minDegree ≤ (G 1).minDegree
  · exact not_counterexample_of_three_le_le G hG hr7 h1 h2_pos h3_pos h23 hdeg hU₀
  · have hswap : IsCyclicFourPart G.swap23.swap23 U₀ := by
      simpa only [ColouringTemplate.swap23_swap23] using hU₀
    exact not_counterexample_of_three_le_le G.swap23 hG.swap23 hr7 (by simpa using h1)
      (by simpa using h3_pos) (by simpa using h2_pos)
      (by simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]; linarith)
      (by simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]; omega)
      hswap.of_swap23

/-- Theorem `\ref{theorem: r >2 case}`: given the $r = 2$ case `ForcingMinDegreeBound 2` (together
with `forcingMinDegreeBound_one`), `ForcingMinDegreeBound r` holds for every `r ≥ 3`. -/
theorem forcingMinDegreeBound_of_two_and_three_le (h2 : ForcingMinDegreeBound.{u} 2) {r : ℕ}
    (hr : 3 ≤ r) : ForcingMinDegreeBound.{u} r := by
  induction r using Nat.strong_induction_on with
  | ind n ih =>
      refine forcingMinDegreeBound_step_of_three_le hr fun r' hr1 hr_lt ↦ ?_
      by_cases h12 : r' ≤ 2
      · rcases (by omega : r' = 1 ∨ r' = 2) with rfl | rfl
        · exact forcingMinDegreeBound_one
        · exact h2
      · exact ih r' hr_lt (by omega)

end SevenLeAndInduction

end Papers.arxiv_2305_12772
