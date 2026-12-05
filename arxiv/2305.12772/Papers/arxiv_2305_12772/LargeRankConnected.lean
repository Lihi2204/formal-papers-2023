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

public import Papers.arxiv_2305_12772.LargeRankBipartite

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint-Neighbourhood Intersections and Disconnectedness of `G 1` (`\delta(G_2) \ge 2|V|/(3r)`)

Third stage of the Section 2.2 counterexample analysis for `arXiv:2305.12772`
(`arXiv:2305.12772v1`), proved under standard Lean axioms:

1. **Joint-neighbourhood intersection bounds**: lower bounds `((r - 3)/(r(r+1)))|V|` and
   `((r - 1)/(r(r+1)))|V|` on intersections of colour-`2`/`3` neighbourhoods of pairs of vertices
   (`card_inter_neighborFinset_gt_of_nonempty`, `card_inter_neighborFinset_gt_of_nonempty_of_max`).
2. **Same-part reachability and disconnectedness of `G 1`**: proves that two vertices in the same
   bipartition part and component of `G 1` share common neighbours in both `G 1` and `G 2` when
   `\delta(G_2) \ge 2|V|/(3r)` (`card_inter_neighborFinset_gt_of_connectedComponent`), and deduces
   via pair-counting that `G 1` is disconnected (`not_connected_one_of_minDegree_ge`), along with
   shared pair-counting and bipartition helpers used downstream.

## Main declarations

* `Papers.arxiv_2305_12772.card_inter_neighborFinset_gt_of_nonempty`
* `Papers.arxiv_2305_12772.card_inter_neighborFinset_gt_of_nonempty_of_max`
* `Papers.arxiv_2305_12772.card_inter_neighborFinset_gt_of_connectedComponent`
* `Papers.arxiv_2305_12772.not_connected_one_of_minDegree_ge`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.2, lines 646–714):
  - Lemma :
    `card_inter_neighborFinset_gt_of_nonempty`, `card_inter_neighborFinset_gt_of_nonempty_of_max`
  - Lemma :
    `card_inter_neighborFinset_gt_of_connectedComponent`
  - Lemma :
    `not_connected_one_of_minDegree_ge`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Joint-Neighbourhood Intersection Bounds -/

section PairIntersections

/-- Common neighbour `w` witnesses non-emptiness of `H₁.neighborFinset u ∩ H₂.neighborFinset v`. -/
lemma nonempty_inter_nb {V : Type u} [Fintype V] [DecidableEq V] {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {u v w : V} (h₁ : H₁.Adj u w) (h₂ : H₂.Adj v w) :
    (H₁.neighborFinset u ∩ H₂.neighborFinset v).Nonempty :=
  ⟨w, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h₁,
    (SimpleGraph.mem_neighborFinset _ _ _).mpr h₂⟩⟩

/-- Extracts a witness from `(H₁.neighborFinset u ∩ H₂.neighborFinset v).Nonempty`. -/
lemma exists_adj_of_inter {V : Type u} [Fintype V] [DecidableEq V] {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {u v : V}
    (hne : (H₁.neighborFinset u ∩ H₂.neighborFinset v).Nonempty) :
    ∃ w, H₁.Adj u w ∧ H₂.Adj v w :=
  let ⟨w, hw⟩ := hne; ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1,
    (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).2⟩

/-- Positive minimum degree ensures every vertex `v` has at least one neighbour. -/
lemma exists_adj_of_pos {V : Type u} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (h : 0 < H.minDegree) (v : V) : ∃ w, H.Adj v w :=
  (H.degree_pos_iff_exists_adj v).mp (lt_of_lt_of_le h (H.minDegree_le_degree v))

/-- In a template with `1 ≤ r`, `(1 - 1/r)|V| < (G 0).minDegree`, and `0 < (G 1).minDegree`,
we have `r + 1 ≤ Fintype.card V`. -/
lemma card_lt_r_impossible {V : Type u} [Fintype V] (G : ColouringTemplate V 3)
    [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] {r : ℕ} (hr : 1 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree) :
    r + 1 ≤ Fintype.card V := by
  have hN_ge2 : 2 ≤ Fintype.card V := two_le_card_of_minDegree_pos (G 1) h2_pos
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hd0_le : ((G 0).minDegree : ℝ) + 1 ≤ Fintype.card V := by
    have := (G 0).minDegree_le_degree (Classical.arbitrary V)
    have := (G 0).degree_lt_card_verts (Classical.arbitrary V)
    exact_mod_cast (by omega : (G 0).minDegree + 1 ≤ Fintype.card V)
  by_contra hlt
  have hdiv_le : (Fintype.card V : ℝ) / r ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr (by omega))
  have : (1 - (1 : ℝ) / r) * Fintype.card V = Fintype.card V - (Fintype.card V : ℝ) / r := by ring
  linarith

/-- For `5 ≤ r`, the counterexample minimum-degree bound implies `2|V| / (3r) ≤ (G 1).minDegree`. -/
lemma minDegree_ge_two_div_three_mul_of_five_le {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr5 : 5 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    2 * (Fintype.card V : ℝ) / (3 * r) ≤ (G 1).minDegree := by
  obtain ⟨hd1_gt, _⟩ := minDegree_gt_of_counterexample G hG (by omega) h1 h2_pos h3_pos h23
  have hr5_r : (5 : ℝ) ≤ r := by exact_mod_cast hr5
  have : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V - 2 * Fintype.card V / (3 * r) =
      ((r : ℝ) - 5) / (3 * r * (r + 1)) * Fintype.card V := by
    have : (0 : ℝ) < r := by positivity
    have : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    field_simp; ring
  have : 0 ≤ ((r : ℝ) - 5) / (3 * r * (r + 1)) * Fintype.card V :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _)
  linarith

private lemma card_inter_ge_sum_sub_card {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] {i₁ j₁ i₂ j₂ : Fin 3}
    [DecidableRel (G i₁).Adj] [DecidableRel (G j₁).Adj]
    [DecidableRel (G i₂).Adj] [DecidableRel (G j₂).Adj] (hG : G.IsGallai)
    (hp₁ : i₁ = 1 ∧ j₁ = 2 ∨ i₁ = 2 ∧ j₁ = 1) (hp₂ : i₂ = 1 ∧ j₂ = 2 ∨ i₂ = 2 ∧ j₂ = 1)
    {u u' : V} (hne : ((G i₁).neighborFinset u ∩ (G i₂).neighborFinset u').Nonempty) :
    (G 0).minDegree + (G j₁).minDegree + (G j₂).minDegree ≤
      #((G j₁).neighborFinset u ∩ (G j₂).neighborFinset u') + Fintype.card V := by
  obtain ⟨v, hvu, hvu'⟩ := exists_adj_of_inter hne
  have hdisj₁ : Disjoint ((G 0).neighborFinset v) ((G j₁).neighborFinset u) := by
    rcases hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact hG.disjoint_neighborFinset₀₂ hvu.symm; exact hG.disjoint_neighborFinset₀₁ hvu.symm]
  have hdisj₂ : Disjoint ((G 0).neighborFinset v) ((G j₂).neighborFinset u') := by
    rcases hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact hG.disjoint_neighborFinset₀₂ hvu'.symm; exact hG.disjoint_neighborFinset₀₁ hvu'.symm]
  have hunion_le : (G 0).degree v + #((G j₁).neighborFinset u ∪ (G j₂).neighborFinset u') ≤
      Fintype.card V := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj₁, hdisj₂⟩)]
    exact Finset.card_le_univ _
  have hie := Finset.card_union_add_card_inter ((G j₁).neighborFinset u) ((G j₂).neighborFinset u')
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hie
  have := (G 0).minDegree_le_degree v; have := (G j₁).minDegree_le_degree u
  have := (G j₂).minDegree_le_degree u'; omega

/-- First part of Lemma `\ref{lemma: useful bound on nhood of pairs}`: if
`(G i₁).neighborFinset u ∩ (G i₂).neighborFinset u'` is non-empty (`{i_k, j_k} = {1, 2}`), then
both `(G i₁).neighborFinset u ∩ (G i₂).neighborFinset u'` and
`(G j₁).neighborFinset u ∩ (G j₂).neighborFinset u'` exceed `\frac{r - 3}{r(r + 1)} |V|`. -/
theorem card_inter_neighborFinset_gt_of_nonempty {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [inst1 : DecidableRel (G 1).Adj]
    [inst2 : DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {i₁ j₁ i₂ j₂ : Fin 3} [DecidableRel (G i₁).Adj] [DecidableRel (G j₁).Adj]
    [DecidableRel (G i₂).Adj] [DecidableRel (G j₂).Adj]
    (hp₁ : i₁ = 1 ∧ j₁ = 2 ∨ i₁ = 2 ∧ j₁ = 1) (hp₂ : i₂ = 1 ∧ j₂ = 2 ∨ i₂ = 2 ∧ j₂ = 1)
    {u u' : V} (hne : ((G i₁).neighborFinset u ∩ (G i₂).neighborFinset u').Nonempty) :
    ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V <
        #((G j₁).neighborFinset u ∩ (G j₂).neighborFinset u') ∧
      ((G j₁).neighborFinset u ∩ (G j₂).neighborFinset u').Nonempty ∧
      ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V <
        #((G i₁).neighborFinset u ∩ (G i₂).neighborFinset u') := by
  obtain ⟨hd1_gt, hd2_gt⟩ := minDegree_gt_of_counterexample G hG (by omega) h1 h2_pos h3_pos h23
  have hdb : ∀ {a b : Fin 3} [ib : DecidableRel (G b).Adj], (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) →
      ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G b).minDegree := by
    intro a b ib hab; rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases Subsingleton.elim ib inst2; exact hd2_gt
    · cases Subsingleton.elim ib inst1; exact hd1_gt
  have hbound : ∀ {a₁ b₁ a₂ b₂ : Fin 3} [DecidableRel (G a₁).Adj] [DecidableRel (G b₁).Adj]
      [DecidableRel (G a₂).Adj] [DecidableRel (G b₂).Adj],
      (a₁ = 1 ∧ b₁ = 2 ∨ a₁ = 2 ∧ b₁ = 1) → (a₂ = 1 ∧ b₂ = 2 ∨ a₂ = 2 ∧ b₂ = 1) →
      ((G a₁).neighborFinset u ∩ (G a₂).neighborFinset u').Nonempty →
      ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V <
        #((G b₁).neighborFinset u ∩ (G b₂).neighborFinset u') := by
    intro a₁ b₁ a₂ b₂ _ _ _ _ ha hb hne_a
    have hdb₁ := hdb ha; have hdb₂ := hdb hb
    have hcast : ((G 0).minDegree : ℝ) + (G b₁).minDegree + (G b₂).minDegree ≤
        #((G b₁).neighborFinset u ∩ (G b₂).neighborFinset u') + Fintype.card V := by
      exact_mod_cast card_inter_ge_sum_sub_card G hG ha hb hne_a
    have : (1 - (1 : ℝ) / r) * Fintype.card V +
        2 * (((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V) - Fintype.card V =
        ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V := by
      have : (0 : ℝ) < r := by positivity
      have : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      field_simp; ring
    linarith
  have hgt_j := hbound hp₁ hp₂ hne
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hne_j : ((G j₁).neighborFinset u ∩ (G j₂).neighborFinset u').Nonempty :=
    Finset.card_pos.mp (by
      exact_mod_cast lt_of_le_of_lt
        (mul_nonneg (div_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _)) hgt_j)
  exact ⟨hgt_j, hne_j, hbound (by tauto) (by tauto) hne_j⟩

/-- Stronger "furthermore" bound of Lemma `\ref{lemma: useful bound on nhood of pairs}`: when
`max ((G j₁).minDegree) ((G j₂).minDegree) = max ((G 1).minDegree) ((G 2).minDegree)`, the joint
neighbourhood `(G j₁).neighborFinset u ∩ (G j₂).neighborFinset u'` exceeds
`\frac{r - 1}{r(r + 1)} |V|`. -/
theorem card_inter_neighborFinset_gt_of_nonempty_of_max {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [inst1 : DecidableRel (G 1).Adj]
    [inst2 : DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 1 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {i₁ j₁ i₂ j₂ : Fin 3} [DecidableRel (G i₁).Adj] [ij₁ : DecidableRel (G j₁).Adj]
    [DecidableRel (G i₂).Adj] [ij₂ : DecidableRel (G j₂).Adj]
    (hp₁ : i₁ = 1 ∧ j₁ = 2 ∨ i₁ = 2 ∧ j₁ = 1) (hp₂ : i₂ = 1 ∧ j₂ = 2 ∨ i₂ = 2 ∧ j₂ = 1)
    (hmax : max (G j₁).minDegree (G j₂).minDegree = max (G 1).minDegree (G 2).minDegree)
    {u u' : V} (hne : ((G i₁).neighborFinset u ∩ (G i₂).neighborFinset u').Nonempty) :
    ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V <
      #((G j₁).neighborFinset u ∩ (G j₂).neighborFinset u') := by
  have hnat := card_inter_ge_sum_sub_card G hG hp₁ hp₂ hne
  have := le_max_left (G 1).minDegree (G 2).minDegree
  have := le_max_right (G 1).minDegree (G 2).minDegree
  have hsum_j : (G 1).minDegree + (G 2).minDegree ≤ (G j₁).minDegree + (G j₂).minDegree := by
    rcases hp₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hp₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      first | (cases Subsingleton.elim ij₁ inst2; cases Subsingleton.elim ij₂ inst2; omega) |
        (cases Subsingleton.elim ij₁ inst2; cases Subsingleton.elim ij₂ inst1; omega) |
        (cases Subsingleton.elim ij₁ inst1; cases Subsingleton.elim ij₂ inst2; omega) |
        (cases Subsingleton.elim ij₁ inst1; cases Subsingleton.elim ij₂ inst1; omega)
  have hcast : ((G 0).minDegree : ℝ) + (G 1).minDegree + (G 2).minDegree ≤
      #((G j₁).neighborFinset u ∩ (G j₂).neighborFinset u') + Fintype.card V := by
    exact_mod_cast (by omega : (G 0).minDegree + (G 1).minDegree + (G 2).minDegree ≤
      #((G j₁).neighborFinset u ∩ (G j₂).neighborFinset u') + Fintype.card V)
  have : (1 - (1 : ℝ) / r) * Fintype.card V + 2 * (Fintype.card V : ℝ) / (r + 1) -
      Fintype.card V = ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V := by
    have : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    field_simp; ring
  linarith

end PairIntersections

/-! ### 2. Same-Part Reachability and Disconnectedness (`\delta(G_2) \ge 2|V|/(3r)`) -/

section ConnectednessGeneral

private lemma nonempty_inter_of_four_step {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hd1_ge : 2 * (Fintype.card V : ℝ) / (3 * r) ≤ (G 1).minDegree) {u v u' v' u'' : V}
    (huv : (G 1).Adj u v) (hvu' : (G 1).Adj v u')
    (hu'v' : (G 1).Adj u' v') (hv'u'' : (G 1).Adj v' u'') :
    ((G 1).neighborFinset u ∩ (G 1).neighborFinset u'').Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
  have hne2_uu' := (card_inter_neighborFinset_gt_of_nonempty G hG hr h1 h2_pos h3_pos h23
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (nonempty_inter_nb huv hvu'.symm)).2.1
  have hne2_u'u'' := (card_inter_neighborFinset_gt_of_nonempty G hG hr h1 h2_pos h3_pos h23
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (nonempty_inter_nb hu'v' hv'u''.symm)).2.1
  have hunion_lt : ∀ {x y : V}, ((G 2).neighborFinset x ∩ (G 2).neighborFinset y).Nonempty →
      (#((G 1).neighborFinset x ∪ (G 1).neighborFinset y) : ℝ) < (Fintype.card V : ℝ) / r := by
    intro x y hne; obtain ⟨w, hwx, hwy⟩ := exists_adj_of_inter hne
    have hc : (#((G 1).neighborFinset x ∪ (G 1).neighborFinset y) : ℝ) + (G 0).degree w ≤
        Fintype.card V := by
      exact_mod_cast (by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.mpr ⟨(hG.disjoint_neighborFinset₀₁ hwx.symm).symm,
            (hG.disjoint_neighborFinset₀₁ hwy.symm).symm⟩)]
        exact Finset.card_le_univ _)
    have : ((G 0).minDegree : ℝ) ≤ (G 0).degree w :=
      Nat.cast_le.mpr ((G 0).minDegree_le_degree w)
    have : (1 - (1 : ℝ) / r) * Fintype.card V = Fintype.card V - (Fintype.card V : ℝ) / r := by ring
    linarith
  have hsum_inter : #((G 1).neighborFinset u ∩ (G 1).neighborFinset u') +
      #((G 1).neighborFinset u'' ∩ (G 1).neighborFinset u') ≤ (G 1).degree u' := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hempty))]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)
  obtain ⟨x, hne2_xu', hhalf⟩ :
      ∃ x : V, ((G 2).neighborFinset x ∩ (G 2).neighborFinset u').Nonempty ∧
        2 * #((G 1).neighborFinset x ∩ (G 1).neighborFinset u') ≤ (G 1).degree u' := by
    by_cases hle : 2 * #((G 1).neighborFinset u ∩ (G 1).neighborFinset u') ≤ (G 1).degree u'
    · exact ⟨u, hne2_uu', hle⟩
    · exact ⟨u'', Finset.inter_comm ((G 2).neighborFinset u') _ ▸ hne2_u'u'', by omega⟩
  have hu := Finset.card_union_add_card_inter ((G 1).neighborFinset x) ((G 1).neighborFinset u')
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hu
  have := (G 1).minDegree_le_degree x; have := (G 1).minDegree_le_degree u'
  have h2u_r : 3 * ((G 1).minDegree : ℝ) ≤
      2 * (#((G 1).neighborFinset x ∪ (G 1).neighborFinset u') : ℝ) := by
    exact_mod_cast (by omega : 3 * (G 1).minDegree ≤
      2 * #((G 1).neighborFinset x ∪ (G 1).neighborFinset u'))
  have hlt_r := hunion_lt hne2_xu'
  have : 3 * (2 * (Fintype.card V : ℝ) / (3 * r)) = 2 * ((Fintype.card V : ℝ) / r) := by ring
  linarith

/-- Any walk in a bipartite graph between two vertices in the same part has even length. -/
lemma even_length_of_isBipartiteWith_same {V : Type u} {H : SimpleGraph V} {A B : Set V}
    (hbip : H.IsBipartiteWith A B) :
    ∀ {u z : V} (p : H.Walk u z), ((u ∈ A ∧ z ∈ A) ∨ (u ∈ B ∧ z ∈ B)) → Even p.length
  | _, _, .nil, _ => Even.zero
  | _, _, .cons huv .nil, hsame => by
      rcases hsame with ⟨huA, hzA⟩ | ⟨huB, hzB⟩
      · exact (Set.disjoint_left.mp hbip.disjoint hzA (hbip.mem_of_mem_adj huA huv)).elim
      · exact (Set.disjoint_left.mp hbip.disjoint
          (hbip.mem_of_mem_adj' huB huv.symm) hzB).elim
  | _, z, .cons huv (.cons hvw p'), hsame => by
      rw [Walk.length_cons, Walk.length_cons]
      obtain ⟨k, hk⟩ := even_length_of_isBipartiteWith_same hbip p' <| hsame.elim
        (fun ⟨huA, hzA⟩ ↦
          Or.inl ⟨hbip.mem_of_mem_adj' (hbip.mem_of_mem_adj huA huv) hvw.symm, hzA⟩)
        (fun ⟨huB, hzB⟩ ↦
          Or.inr ⟨hbip.mem_of_mem_adj (hbip.mem_of_mem_adj' huB huv.symm) hvw, hzB⟩)
      exact ⟨k + 1, by omega⟩

private lemma nonempty_inter_of_even_walk {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hd1_ge : 2 * (Fintype.card V : ℝ) / (3 * r) ≤ (G 1).minDegree) :
    ∀ (k : ℕ) {u w : V} (p : (G 1).Walk u w), p.length = 2 * k →
      ((G 1).neighborFinset u ∩ (G 1).neighborFinset w).Nonempty
  | 0, u, _, .nil, _ => let ⟨_, huv⟩ := exists_adj_of_pos h2_pos u; nonempty_inter_nb huv huv
  | 0, _, _, .cons _ _, hlen => by simp at hlen
  | _ + 1, _, _, .nil, hlen => by simp at hlen
  | _ + 1, _, _, .cons _ .nil, hlen => by
      simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
  | 1, _, _, .cons huv (.cons hvw .nil), _ => nonempty_inter_nb huv hvw.symm
  | 1, _, _, .cons _ (.cons _ (.cons _ _)), hlen => by simp at hlen
  | k + 2, _, _, .cons huv (.cons hvu' p₂), hlen => by
      have hlen₂ : p₂.length = 2 * (k + 1) := by simp only [Walk.length_cons] at hlen; omega
      obtain ⟨v', hu'v', hwu'⟩ := exists_adj_of_inter
        (nonempty_inter_of_even_walk G hG hr h1 h2_pos h3_pos h23 hd1_ge (k + 1) p₂ hlen₂)
      exact nonempty_inter_of_four_step G hG hr h1 h2_pos h3_pos h23 hd1_ge
        huv hvu' hu'v' hwu'.symm

/-- Lemma `\ref{lemma: G2 properties if connected}`: if `(G 1).IsBipartiteWith A B` and
`\delta(G_2) \ge \frac{2}{3r}|V|`, then any two vertices `u, u''` in the same part (`A` or `B`) and
in the same connected component of `G 1` have non-empty joint neighbourhoods in both `G 1` and
`G 2`, each strictly exceeding `\frac{r - 3}{r(r + 1)}|V|`. -/
theorem card_inter_neighborFinset_gt_of_connectedComponent {V : Type u} [Fintype V]
    [DecidableEq V] (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hbip : (G 1).IsBipartiteWith A B)
    (hd1_ge : 2 * (Fintype.card V : ℝ) / (3 * r) ≤ (G 1).minDegree)
    {u u'' : V} (hsame : (u ∈ A ∧ u'' ∈ A) ∨ (u ∈ B ∧ u'' ∈ B))
    (hreach : (G 1).Reachable u u'') :
    ((G 1).neighborFinset u ∩ (G 1).neighborFinset u'').Nonempty ∧
      ((G 2).neighborFinset u ∩ (G 2).neighborFinset u'').Nonempty ∧
      ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V <
        #((G 1).neighborFinset u ∩ (G 1).neighborFinset u'') ∧
      ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V <
        #((G 2).neighborFinset u ∩ (G 2).neighborFinset u'') := by
  obtain ⟨p⟩ := hreach; obtain ⟨k, hk⟩ := even_length_of_isBipartiteWith_same hbip p hsame
  have hne1 := nonempty_inter_of_even_walk G hG hr h1 h2_pos h3_pos h23 hd1_ge k p (by omega)
  obtain ⟨hgt2, hne2, hgt1⟩ := card_inter_neighborFinset_gt_of_nonempty G hG hr h1 h2_pos h3_pos
    h23 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne1
  exact ⟨hne1, hne2, hgt1, hgt2⟩

/-- Double-counting common neighbours of ordered pairs in `S.offDiag` against `H.maxDegree`
on `T`. -/
lemma mul_card_offDiag_lt_card_mul_maxDegree {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S T : Finset V} (hS : 2 ≤ #S)
    (hΔ1 : 1 ≤ H.maxDegree) {c D : ℝ} (hc_nonneg : 0 ≤ c) (hΔ_lt : (H.maxDegree : ℝ) < D)
    (hsub : ∀ p ∈ S.offDiag, H.neighborFinset p.1 ∩ H.neighborFinset p.2 ⊆ T)
    (hgt : ∀ p ∈ S.offDiag, c < #(H.neighborFinset p.1 ∩ H.neighborFinset p.2)) :
    (#S : ℝ) * ((#S : ℝ) - 1) * c < (#T : ℝ) * (D * (D - 1)) := by
  have hoff_pos : 0 < #(S.offDiag) := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hoff_pos
  have hT_pos : (0 : ℝ) < #T := lt_of_lt_of_le (lt_of_le_of_lt hc_nonneg (hgt p₀ hp₀))
    (Nat.cast_le.mpr (Finset.card_le_card (hsub p₀ hp₀)))
  have hpair : ∀ p ∈ S.offDiag, c < #((H.neighborFinset p.1 ∩ H.neighborFinset p.2) ∩ T) :=
    fun p hp ↦ by rw [Finset.inter_eq_left.mpr (hsub p hp)]; exact hgt p hp
  have hsum_gt : (#(S.offDiag) : ℝ) * c <
      ∑ p ∈ S.offDiag, (#((H.neighborFinset p.1 ∩ H.neighborFinset p.2) ∩ T) : ℝ) := by
    calc (#(S.offDiag) : ℝ) * c = ∑ _p ∈ S.offDiag, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < _ := Finset.sum_lt_sum (fun p hp ↦ le_of_lt (hpair p hp)) ⟨p₀, hp₀, hpair p₀ hp₀⟩
  set Δ : ℕ := H.maxDegree
  have hrhs_nat : (∑ p ∈ S.offDiag, #((H.neighborFinset p.1 ∩ H.neighborFinset p.2) ∩ T)) ≤
      #T * (Δ * (Δ - 1)) := by
    rw [sum_offDiag_card_inter_eq_sum_mul H S T]
    calc ∑ b ∈ T, #(H.neighborFinset b ∩ S) * (#(H.neighborFinset b ∩ S) - 1)
        ≤ ∑ _b ∈ T, Δ * (Δ - 1) := Finset.sum_le_sum fun b _ ↦ by
          have hdb : #(H.neighborFinset b ∩ S) ≤ Δ :=
            (Finset.card_le_card Finset.inter_subset_left).trans
              (H.card_neighborFinset_eq_degree b ▸ H.degree_le_maxDegree b)
          exact Nat.mul_le_mul hdb (Nat.sub_le_sub_right hdb 1)
      _ = #T * (Δ * (Δ - 1)) := by simp
  have hc_le : (∑ p ∈ S.offDiag, (#((H.neighborFinset p.1 ∩ H.neighborFinset p.2) ∩ T) : ℝ)) ≤
      (#T : ℝ) * ((Δ : ℝ) * ((Δ : ℝ) - 1)) := by
    have hc := Nat.cast_le (α := ℝ).mpr hrhs_nat
    rwa [Nat.cast_sum, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hΔ1, Nat.cast_one] at hc
  have hΔ1_r : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have hΔ_sq : (Δ : ℝ) * (Δ - 1) < D * (D - 1) := by nlinarith
  have hoff_eq : (#(S.offDiag) : ℝ) = (#S : ℝ) * ((#S : ℝ) - 1) := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #S),
      Nat.cast_one]
  exact lt_trans (hoff_eq ▸ hsum_gt) (lt_of_le_of_lt hc_le (mul_lt_mul_of_pos_left hΔ_sq hT_pos))

/-- Pair-counting inequality yielding an upper bound on `((#S + #T)/2 - 1)` from common-neighbour
lower bounds on `S.offDiag`. -/
lemma half_sum_pair_lt_of_offDiag {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S T : Finset V} {r : ℕ} (hr : 1 ≤ r)
    (hN_ge : r ≤ Fintype.card V) (hST4 : 4 ≤ #S + #T) (hle_TS : #T ≤ #S)
    (hΔ1 : 1 ≤ H.maxDegree) (hΔ_lt : (H.maxDegree : ℝ) < (Fintype.card V : ℝ) / r)
    (hsub : ∀ p ∈ S.offDiag, H.neighborFinset p.1 ∩ H.neighborFinset p.2 ⊆ T)
    (hgt : ∀ p ∈ S.offDiag,
      ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V <
        #(H.neighborFinset p.1 ∩ H.neighborFinset p.2)) :
    ((((#S : ℝ) + #T) / 2 - 1) * (((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V)) <
      ((Fintype.card V : ℝ) / r) * ((Fintype.card V : ℝ) / r - 1) := by
  let N : ℝ := Fintype.card V; let N' : ℝ := (#S : ℝ) + #T
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by positivity
  have hNr : 1 ≤ N / r := (one_le_div hr0).mpr (Nat.cast_le.mpr hN_ge)
  have hlt := mul_card_offDiag_lt_card_mul_maxDegree H (S := S) (T := T) (by omega) hΔ1
    (mul_nonneg (div_nonneg (by linarith) (by positivity)) (le_of_lt hN_pos)) hΔ_lt hsub hgt
  have hS_ge : N' / 2 ≤ (#S : ℝ) := by
    have : (#S : ℝ) + #T ≤ 2 * (#S : ℝ) := by exact_mod_cast (by omega : #S + #T ≤ 2 * #S)
    linarith
  have hT_le : (#T : ℝ) ≤ N' / 2 := by
    have : 2 * (#T : ℝ) ≤ (#S : ℝ) + #T := by exact_mod_cast (by omega : 2 * #T ≤ #S + #T)
    linarith
  have hN'4 : (4 : ℝ) ≤ (#S : ℝ) + #T := by exact_mod_cast hST4
  have hmain : (N' / 2) * ((N' / 2 - 1) * (((r : ℝ) - 1) / (r * (r + 1)) * N)) <
      (N' / 2) * ((N / r) * (N / r - 1)) := by
    rw [← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith)
        (mul_nonneg (div_nonneg (by linarith) (by positivity)) (le_of_lt hN_pos)))
      (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hT_le (by nlinarith)))
  exact lt_of_mul_lt_mul_left hmain (by linarith : 0 ≤ N' / 2)

/-- Rearranges the pair-counting inequality into a positive polynomial expression in
`r`, `N`, and `N'`. -/
lemma pair_bound_poly_pos {r : ℕ} (hr : 1 ≤ r) {N N' : ℝ} (hN_pos : 0 < N)
    (hhalf : (N' / 2 - 1) * (((r : ℝ) - 1) / (r * (r + 1)) * N) < (N / r) * (N / r - 1)) :
    0 < 2 * ((r : ℝ) + 1) * (N - r) - (r : ℝ) * ((r : ℝ) - 1) * (N' - 2) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hdiff : (N / r) * (N / r - 1) - (N' / 2 - 1) * (((r : ℝ) - 1) / (r * (r + 1)) * N) =
      N / (2 * r ^ 2 * ((r : ℝ) + 1)) *
        (2 * ((r : ℝ) + 1) * (N - r) - (r : ℝ) * ((r : ℝ) - 1) * (N' - 2)) := by field_simp
  have : 0 < N / (2 * r ^ 2 * ((r : ℝ) + 1)) := by positivity
  nlinarith

private lemma not_half_pair_lt_of_four_le {r : ℕ} (hr : 4 ≤ r) {N : ℝ} (hN_pos : 0 < N)
    (hhalf : (N / 2 - 1) * (((r : ℝ) - 1) / (r * (r + 1)) * N) < (N / r) * (N / r - 1)) :
    False := by
  have hpoly := pair_bound_poly_pos (by omega) hN_pos hhalf
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have : 2 ≤ (r : ℝ) * ((r : ℝ) - 3) := by nlinarith
  have : 2 * ((r : ℝ) + 1) * (N - r) - (r : ℝ) * ((r : ℝ) - 1) * (N - 2) =
      - (((r : ℝ) * ((r : ℝ) - 3) - 2) * N + 4 * r) := by ring
  have : 0 ≤ ((r : ℝ) * ((r : ℝ) - 3) - 2) * N + 4 * r :=
    add_nonneg (mul_nonneg (by linarith) (le_of_lt hN_pos)) (by linarith)
  linarith

/-- Disjointness, union, and cardinality identity for `Finset` conversions of complementary
sets. -/
lemma toFinset_isCompl_props {V : Type u} [Fintype V] [DecidableEq V] {A B : Set V}
    [Fintype A] [Fintype B] (hcompl : IsCompl A B) :
    Disjoint A.toFinset B.toFinset ∧ A.toFinset ∪ B.toFinset = Finset.univ ∧
      #A.toFinset + #B.toFinset = Fintype.card V := by
  have hdisj : Disjoint A.toFinset B.toFinset := Set.disjoint_toFinset.mpr hcompl.disjoint
  have huniv : A.toFinset ∪ B.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
    exact Set.eq_univ_iff_forall.mp hcompl.sup_eq_top x
  refine ⟨hdisj, huniv, ?_⟩; rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]

/-- Converts a complementary bipartition into ordered `Finset` parts `sA, sB` with
`#sA ≤ #sB`. -/
lemma exists_finset_bipartition_le {V : Type u} [Fintype V] {H : SimpleGraph V}
    {A B : Set V} (hcompl : IsCompl A B) (hbip : H.IsBipartiteWith A B) :
    ∃ sA sB : Finset V, IsCompl (sA : Set V) (sB : Set V) ∧
      H.IsBipartiteWith (sA : Set V) (sB : Set V) ∧ #sA + #sB = Fintype.card V ∧ #sA ≤ #sB ∧
      ((sA : Set V) = A ∧ (sB : Set V) = B ∨ (sA : Set V) = B ∧ (sB : Set V) = A) := by
  classical
  let uA := A.toFinset; let uB := B.toFinset
  have hsum : #uA + #uB = Fintype.card V := (toFinset_isCompl_props hcompl).2.2
  have hcA : (uA : Set V) = A := Set.coe_toFinset A
  have hcB : (uB : Set V) = B := Set.coe_toFinset B
  by_cases hle : #uA ≤ #uB
  · exact ⟨uA, uB, hcA.symm ▸ hcB.symm ▸ hcompl, hcA.symm ▸ hcB.symm ▸ hbip, hsum, hle,
      Or.inl ⟨hcA, hcB⟩⟩
  · exact ⟨uB, uA, hcB.symm ▸ hcA.symm ▸ hcompl.symm, hcB.symm ▸ hcA.symm ▸ hbip.symm,
      by omega, by omega, Or.inr ⟨hcB, hcA⟩⟩

/-- When `H.between sX sY = ⊥` for a complementary partition, neighbours of `x ∈ sX` stay in
`sX`. -/
lemma nb_subset_of_between_bot {V : Type u} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {sX sY : Finset V} (hcompl : IsCompl (sX : Set V) (sY : Set V))
    (hbot : H.between (sX : Set V) (sY : Set V) = ⊥) {x : V} (hx : x ∈ sX) :
    H.neighborFinset x ⊆ sX := fun w hw ↦
  (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top w).resolve_right fun hwY ↦ by
    have hbet : (H.between (sX : Set V) (sY : Set V)).Adj x w :=
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hw, Or.inl ⟨hx, hwY⟩⟩
    rw [hbot] at hbet; exact hbet

private lemma not_connected_one_of_minDegree_ge_le {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 4 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcompl : IsCompl A B) (hbip : (G 1).IsBipartiteWith A B)
    (hd1_ge : 2 * (Fintype.card V : ℝ) / (3 * r) ≤ (G 1).minDegree)
    (hdeg_le : (G 2).minDegree ≤ (G 1).minDegree) (hconn : (G 1).Connected) : False := by
  classical
  obtain ⟨sA, sB, _, hbip', hAB_sum, hle_AB, _⟩ := exists_finset_bipartition_le hcompl hbip
  have hN_ge : r + 1 ≤ Fintype.card V := card_lt_r_impossible G (by omega) h1 h2_pos
  have hhalf := half_sum_pair_lt_of_offDiag (G 1) (S := sB) (T := sA) (by omega) (by omega)
    (by omega) hle_AB (le_trans h2_pos (G 1).minDegree_le_maxDegree)
    (ColouringTemplate.maxDegree_lt_div_of_isGallai G hG (by omega) h1 h3_pos)
    (fun p hp _ hw ↦ hbip'.mem_of_mem_adj' (Finset.mem_offDiag.mp hp).1
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1).symm)
    (fun p hp ↦ by
      obtain ⟨hp1_sB, hp2_sB, _⟩ := Finset.mem_offDiag.mp hp
      have hne2 := (card_inter_neighborFinset_gt_of_connectedComponent G hG (by omega) h1 h2_pos
        h3_pos h23 hbip' hd1_ge (Or.inr ⟨hp1_sB, hp2_sB⟩) (hconn p.1 p.2)).2.1
      have hmax : max (G 1).minDegree (G 1).minDegree = max (G 1).minDegree (G 2).minDegree := by
        rw [max_self, eq_comm, max_eq_left hdeg_le]
      exact card_inter_neighborFinset_gt_of_nonempty_of_max G hG (by omega) h1 h23
        (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hmax hne2)
  have hsum_r : (#sB : ℝ) + #sA = Fintype.card V := by
    exact_mod_cast (by omega : #sB + #sA = Fintype.card V)
  rw [hsum_r] at hhalf
  exact not_half_pair_lt_of_four_le hr (Nat.cast_pos.mpr (by omega)) hhalf

/-- Lemma `\ref{lemma: mindeg done if G2 connected}`: in a minimal counterexample to
`ForcingMinDegreeBound r` with `4 ≤ r`, if `A ⊔ B` (`IsCompl A B`) is a bipartition of `G 1` and
`\delta(G_2) \ge \frac{2}{3r}|V|`, then `G 1` is not connected. -/
theorem not_connected_one_of_minDegree_ge {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 4 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcompl : IsCompl A B) (hbip : (G 1).IsBipartiteWith A B)
    (hd1_ge : 2 * (Fintype.card V : ℝ) / (3 * r) ≤ (G 1).minDegree) : ¬ (G 1).Connected := by
  classical
  intro hconn
  by_cases hdeg_le : (G 2).minDegree ≤ (G 1).minDegree
  · exact not_connected_one_of_minDegree_ge_le G hG hr h1 h2_pos h3_pos h23 hcompl hbip hd1_ge
      hdeg_le hconn
  · push Not at hdeg_le
    rcases isBipartiteWith_two_or_between_eq_bot_of_isBipartiteWith G hG (by omega) hIH h1 h2_pos
      h3_pos h23 hcompl hbip with hbip2 | hbot2
    · have hsame_reach : ∀ {x y : V}, ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) →
          (G 2).Reachable x y := fun hsame ↦
        let ⟨_, hxw, hyw⟩ := exists_adj_of_inter
          (card_inter_neighborFinset_gt_of_connectedComponent G hG (by omega) h1 h2_pos h3_pos
            h23 hbip hd1_ge hsame (hconn _ _)).2.1
        hxw.reachable.trans hyw.symm.reachable
      have hconn2 : (G 2).Connected := by
        have : Nonempty V := hconn.nonempty
        refine ⟨fun u v ↦ ?_⟩
        rcases (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top u : u ∈ A ∨ u ∈ B) with hu | hu <;>
          rcases (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top v : v ∈ A ∨ v ∈ B) with hv | hv
        · exact hsame_reach (Or.inl ⟨hu, hv⟩)
        · obtain ⟨_, h⟩ := exists_adj_of_pos h3_pos u
          exact h.reachable.trans (hsame_reach (Or.inr ⟨hbip2.mem_of_mem_adj hu h, hv⟩))
        · obtain ⟨_, h⟩ := exists_adj_of_pos h3_pos u
          exact h.reachable.trans (hsame_reach (Or.inl ⟨hbip2.mem_of_mem_adj' hu h.symm, hv⟩))
        · exact hsame_reach (Or.inr ⟨hu, hv⟩)
      have hd2_ge : 2 * (Fintype.card V : ℝ) / (3 * r) ≤ (G 2).minDegree := by
        have : ((G 1).minDegree : ℝ) < (G 2).minDegree := by exact_mod_cast hdeg_le
        linarith
      exact not_connected_one_of_minDegree_ge_le G.swap23 hG.swap23 hr (by simpa using h1)
        (by simpa using h3_pos) (by simpa using h2_pos)
        (by simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]; linarith)
        hcompl (by simpa using hbip2) (by simpa using hd2_ge)
        (by simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]; omega)
        (by simpa using hconn2)
    · obtain ⟨sA, sB, hcompl', hbip', hAB_sum, hle_AB, hswap⟩ :=
        exists_finset_bipartition_le hcompl hbip
      have hbot2' : (G 2).between (sB : Set V) (sA : Set V) = ⊥ := by
        rcases hswap with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · rw [hB, hA, SimpleGraph.between_comm (G := G 2) (s := B) (t := A)]; exact hbot2
        · rwa [hB, hA]
      have hN_ge : r + 1 ≤ Fintype.card V := card_lt_r_impossible G (by omega) h1 h2_pos
      have hΔ₂_lt : ((G 2).maxDegree : ℝ) < (Fintype.card V : ℝ) / r := by
        simpa using ColouringTemplate.maxDegree_lt_div_of_isGallai G.swap23 hG.swap23 (r := r)
          (by omega) (by simpa using h1) (by simpa using h2_pos)
      have hhalf := half_sum_pair_lt_of_offDiag (G 2) (S := sB) (T := sB) (by omega) (by omega)
        (by omega) le_rfl (le_trans h3_pos (G 2).minDegree_le_maxDegree) hΔ₂_lt
        (fun p hp _ hw ↦ nb_subset_of_between_bot hcompl'.symm hbot2'
          (Finset.mem_offDiag.mp hp).1 (Finset.mem_inter.mp hw).1)
        (fun p hp ↦ by
          obtain ⟨hp1_sB, hp2_sB, _⟩ := Finset.mem_offDiag.mp hp
          have hne1 := (card_inter_neighborFinset_gt_of_connectedComponent G hG (by omega) h1 h2_pos
            h3_pos h23 hbip' hd1_ge (Or.inr ⟨hp1_sB, hp2_sB⟩) (hconn p.1 p.2)).1
          have hmax : max (G 2).minDegree (G 2).minDegree =
              max (G 1).minDegree (G 2).minDegree := by
            rw [max_self, eq_comm, max_eq_right (le_of_lt hdeg_le)]
          exact card_inter_neighborFinset_gt_of_nonempty_of_max G hG (by omega) h1 h23
            (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hmax hne1)
      have hsB_ge : (Fintype.card V : ℝ) / 2 - 1 ≤ ((#sB : ℝ) + #sB) / 2 - 1 := by
        have : (Fintype.card V : ℝ) ≤ #sB + #sB := by
          exact_mod_cast (by omega : Fintype.card V ≤ #sB + #sB)
        linarith
      have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
      have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
      exact not_half_pair_lt_of_four_le hr hN_pos <| lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right hsB_ge
          (mul_nonneg (div_nonneg (by linarith) (by positivity)) (le_of_lt hN_pos))) hhalf

/-- Extracts a complementary bipartition `IsCompl A B` from `H.IsBipartite`. -/
lemma exists_isCompl_isBipartiteWith' {V : Type u} {H : SimpleGraph V}
    (hbip : H.IsBipartite) : ∃ A B : Set V, IsCompl A B ∧ H.IsBipartiteWith A B := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  refine ⟨s, sᶜ, isCompl_compl, disjoint_compl_right, fun u v huv ↦ ?_⟩
  exact (hst.mem_of_adj huv).elim (fun h ↦ Or.inl ⟨h.1, hst.disjoint.subset_compl_left h.2⟩)
    (fun h ↦ Or.inr ⟨hst.disjoint.subset_compl_left h.1, h.2⟩)

end ConnectednessGeneral

end Papers.arxiv_2305_12772
