module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roldan Pozo, "Approximation algorithms for
   k-median problems on complex networks: theory and practice", arXiv:2312.07644,
   https://arxiv.org/abs/2312.07644. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07644.RandomAndBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete 7-Vertex Connected-Network Separation Witnesses

This module constructs two concrete 7-vertex connected simple graphs (`lollipopGraph` `L_{4,3}` and
`broomGraph` `L_{4,1,2}`) that mathematically demonstrate key comparison phenomena discussed in
Roldan Pozo, *"Approximation algorithms for k-median problems on complex networks: theory and
practice"* (`arXiv:2312.07644`), under standard Lean axioms:

## Main definitions

- `lollipopGraph`: 7-vertex connected lollipop graph `L_{4,3}` (a 4-clique joined to a 3-vertex
  tail).
- `broomGraph`: 7-vertex connected broom graph `L_{4,1,2}` (a 4-clique joined via vertex `4` to two
  pendant leaves `5, 6`).

## Main results

- `lollipopGraph_neighborhood_overlap`: strict hub neighborhood overlap witness
  `|N^{(1)}({3, 0})| = 3 < 7 = deg(3) + deg(0)` (`main.tex:234`).
- `lollipopGraph_heuristics_worse_than_random`: on `lollipopGraph` for `k = 2`, `M*(2) = 1`,
  `E*(2) = 152/105`, while every top-2 candidate of `degree`, `degree+`, `core`, `core+`, and
  `H-index` gives `A = 8/5 > 152/105 = E*(2)` (`main.tex:497, 660, 689`).
- `broomGraph_voteRank_beats_heuristics`: on `broomGraph` for `k = 2`, every VoteRank run with
  default penalty `f = 1/⟨d⟩ = 7/18` recovers the exact optimum `{3, 4}` (`A = 1`), strictly beating
  `degree+` (`A = 7/5`).
-/

public section

namespace Papers.arxiv_2312_07644

open SimpleGraph

/-! ### Concrete 7-vertex separation witnesses (`L_{4,3}` lollipop and `L_{4,1,2}` broom) -/

section SeparationWitnesses

/-- Adjacency predicate of the 7-vertex lollipop graph `L_{4,3}`: a 4-clique `{0, 1, 2, 3}`
joined via edge `(3, 4)` to a path `4 - 5 - 6`. -/
abbrev lollipopAdj (u v : Fin 7) : Prop :=
  u ≠ v ∧
    ((u.val < 4 ∧ v.val < 4) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
      (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
      (u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 5))

/-- The 7-vertex lollipop graph `L_{4,3}`. -/
@[expose] def lollipopGraph : SimpleGraph (Fin 7) where
  Adj := lollipopAdj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `lollipopGraph`. -/
instance instDecidableRelLollipopGraph : DecidableRel lollipopGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (lollipopAdj u v))

private def lollipopDist (u v : Fin 7) : ℕ :=
  if u = v then 0
  else if u.val ≤ 3 ∧ v.val ≤ 3 then 1
  else if u.val ≤ 2 ∧ 4 ≤ v.val then v.val - 2
  else if 4 ≤ u.val ∧ v.val ≤ 2 then u.val - 2
  else if u.val ≤ v.val then v.val - u.val else u.val - v.val

private def lollipopNext (u v : Fin 7) : Fin 7 :=
  if u.val ≤ 2 ∧ 4 ≤ v.val then 3
  else if u.val = 3 ∧ 4 ≤ v.val then 4
  else if u.val = 4 ∧ 5 ≤ v.val then 5
  else if u.val = 5 ∧ v.val = 6 then 6
  else if u.val = 6 ∧ v.val ≤ 5 then 5
  else if u.val = 5 ∧ v.val ≤ 4 then 4
  else if u.val = 4 ∧ v.val ≤ 3 then 3
  else v

private theorem lollipopDist_symm : ∀ u v : Fin 7, lollipopDist u v = lollipopDist v u := by
  decide

private theorem lollipopDist_eq_zero : ∀ u v : Fin 7, lollipopDist u v = 0 ↔ u = v := by
  decide

private theorem lollipopDist_step :
    ∀ u v : Fin 7, u ≠ v →
      lollipopGraph.Adj u (lollipopNext u v) ∧
        lollipopDist (lollipopNext u v) v + 1 = lollipopDist u v := by
  decide

private theorem lollipopDist_adj_le (u : Fin 7) :
    ∀ a b : Fin 7, lollipopGraph.Adj a b → lollipopDist u b ≤ lollipopDist u a + 1 := by
  fin_cases u <;> decide

private theorem lollipopDist_le_walk_length {u v : Fin 7} (p : lollipopGraph.Walk u v) :
    lollipopDist u v ≤ p.length := by
  induction p with
  | nil => simp [lollipopDist]
  | @cons a b c hab q ih =>
    have hstep := lollipopDist_adj_le c b a hab.symm
    rw [lollipopDist_symm c a, lollipopDist_symm c b] at hstep
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem exists_walk_lollipopDist (d : ℕ) :
    ∀ u v : Fin 7, lollipopDist u v = d → ∃ p : lollipopGraph.Walk u v, p.length = d := by
  induction d with
  | zero =>
    intro u v h0
    have huv : u = v := (lollipopDist_eq_zero u v).mp h0
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro u v hd
    have huv : u ≠ v := by
      intro h; subst h; simp [lollipopDist] at hd
    obtain ⟨hadj, hdec⟩ := lollipopDist_step u v huv
    obtain ⟨q, hq⟩ := ih (lollipopNext u v) v (by omega)
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

/-- `lollipopGraph` is connected. -/
theorem lollipopGraph_connected : lollipopGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨p, _⟩ := exists_walk_lollipopDist (lollipopDist u v) u v rfl
  exact ⟨p⟩

private theorem lollipopGraph_dist_eq (u v : Fin 7) :
    lollipopGraph.dist u v = lollipopDist u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_lollipopDist (lollipopDist u v) u v rfl
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := lollipopGraph_connected.exists_walk_length_eq_dist u v
    exact (lollipopDist_le_walk_length p).trans_eq hp

private def lollipopFarness (S : Finset (Fin 7)) : ℕ :=
  if hS : S.Nonempty then ∑ v : Fin 7, S.inf' hS (fun u ↦ lollipopDist v u) else 0

private theorem farness_lollipopGraph_eq {S : Finset (Fin 7)} (hS : S.Nonempty) :
    farness lollipopGraph S = lollipopFarness S := by
  rw [farness_eq_sum_univ]
  simp only [lollipopFarness, hS, ↓reduceDIte]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [vertexSetDist_eq_inf' lollipopGraph v hS]
  congr 1
  ext u
  exact lollipopGraph_dist_eq v u

private theorem lollipopGraph_neighborFinsets :
    lollipopGraph.neighborFinset 0 = {1, 2, 3} ∧
      lollipopGraph.neighborFinset 1 = {0, 2, 3} ∧
      lollipopGraph.neighborFinset 2 = {0, 1, 3} ∧
      lollipopGraph.neighborFinset 3 = {0, 1, 2, 4} ∧
      lollipopGraph.neighborFinset 4 = {3, 5} ∧
      lollipopGraph.neighborFinset 5 = {4, 6} ∧
      lollipopGraph.neighborFinset 6 = {5} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext v; rw [SimpleGraph.mem_neighborFinset]; fin_cases v <;> decide)

private theorem lollipopGraph_degrees :
    ∀ v : Fin 7, lollipopGraph.degree v = ![3, 3, 3, 4, 2, 2, 1] v := by
  rcases lollipopGraph_neighborFinsets with ⟨n0, n1, n2, n3, n4, n5, n6⟩
  intro v
  rw [← lollipopGraph.card_neighborFinset_eq_degree]
  fin_cases v
  · change (lollipopGraph.neighborFinset 0).card = 3; rw [n0]; decide
  · change (lollipopGraph.neighborFinset 1).card = 3; rw [n1]; decide
  · change (lollipopGraph.neighborFinset 2).card = 3; rw [n2]; decide
  · change (lollipopGraph.neighborFinset 3).card = 4; rw [n3]; decide
  · change (lollipopGraph.neighborFinset 4).card = 2; rw [n4]; decide
  · change (lollipopGraph.neighborFinset 5).card = 2; rw [n5]; decide
  · change (lollipopGraph.neighborFinset 6).card = 1; rw [n6]; decide

/-- Strict neighborhood-overlap witness (`main.tex:234`): on `lollipopGraph`, the top-2 hubs
`{3, 0}` satisfy `|N^{(1)}({3, 0})| = 3 < 7 = deg(3) + deg(0)`, complementing universal
subadditivity `card_setShell_one_le_sum_degree`. -/
theorem lollipopGraph_neighborhood_overlap :
    (setShell lollipopGraph 1 ({3, 0} : Finset (Fin 7))).card = 3 ∧
      lollipopGraph.degree 3 + lollipopGraph.degree 0 = 7 ∧
      (setShell lollipopGraph 1 ({3, 0} : Finset (Fin 7))).card <
        lollipopGraph.degree 3 + lollipopGraph.degree 0 := by
  have hS : ({3, 0} : Finset (Fin 7)).Nonempty := by decide
  rw [setShell_one lollipopGraph lollipopGraph_connected hS]
  rcases lollipopGraph_neighborFinsets with ⟨n0, _, _, n3, _, _, _⟩
  have hbi :
      ({3, 0} : Finset (Fin 7)).biUnion (fun u ↦ lollipopGraph.neighborFinset u) \ {3, 0} =
        {1, 2, 4} := by
    rw [Finset.biUnion_insert, Finset.singleton_biUnion, n3, n0]
    decide
  rw [hbi, lollipopGraph_degrees 3, lollipopGraph_degrees 0]
  decide

private theorem lollipopGraph_coreNumber_vals :
    coreNumber lollipopGraph 0 = 3 ∧ coreNumber lollipopGraph 1 = 3 ∧
      coreNumber lollipopGraph 2 = 3 ∧ coreNumber lollipopGraph 3 = 3 ∧
      coreNumber lollipopGraph 4 = 1 ∧ coreNumber lollipopGraph 5 = 1 ∧
      coreNumber lollipopGraph 6 = 1 := by
  have hsub1 : (Finset.univ : Finset (Fin 7)) ⊆ kCoreVertices lollipopGraph 1 := by
    refine subset_kCoreVertices_of_minDegree lollipopGraph fun v _ ↦ ?_
    have hfilt : Finset.univ.filter (lollipopGraph.Adj v) = lollipopGraph.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    rw [hfilt, lollipopGraph.card_neighborFinset_eq_degree, lollipopGraph_degrees v]
    fin_cases v <;> decide
  have hsub3 : ({0, 1, 2, 3} : Finset (Fin 7)) ⊆ kCoreVertices lollipopGraph 3 := by
    refine subset_kCoreVertices_of_minDegree lollipopGraph fun v hv ↦ ?_
    have hmem : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
    rcases hmem with rfl | rfl | rfl | rfl <;> decide
  have hnot4 : ∀ v : Fin 7, v ∉ kCoreVertices lollipopGraph 4 := by
    intro v hv
    have hcard_ge := le_card_filter_adj_kCoreVertices lollipopGraph 4 hv
    have hsub : (kCoreVertices lollipopGraph 4).filter (lollipopGraph.Adj v) ⊆ {3} := by
      intro w hw
      have hw4 : w ∈ kCoreVertices lollipopGraph 4 := (Finset.mem_filter.mp hw).1
      have hdeg := le_degree_of_mem_kCoreVertices lollipopGraph hw4
      rw [lollipopGraph_degrees w] at hdeg
      fin_cases w <;> simp_all
    have hle1 : ((kCoreVertices lollipopGraph 4).filter (lollipopGraph.Adj v)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 3)
    omega
  have hnot2_6 : (6 : Fin 7) ∉ kCoreVertices lollipopGraph 2 := by
    intro h6
    have hdeg := le_degree_of_mem_kCoreVertices lollipopGraph h6
    rw [lollipopGraph_degrees 6] at hdeg
    norm_num at hdeg
  have hnot2_5 : (5 : Fin 7) ∉ kCoreVertices lollipopGraph 2 := by
    intro h5
    have hge := le_card_filter_adj_kCoreVertices lollipopGraph 2 h5
    have hsub : (kCoreVertices lollipopGraph 2).filter (lollipopGraph.Adj 5) ⊆ {4} := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw2, hadj⟩
      fin_cases w
      · exact (by decide : ¬ lollipopGraph.Adj 5 0) hadj |>.elim
      · exact (by decide : ¬ lollipopGraph.Adj 5 1) hadj |>.elim
      · exact (by decide : ¬ lollipopGraph.Adj 5 2) hadj |>.elim
      · exact (by decide : ¬ lollipopGraph.Adj 5 3) hadj |>.elim
      · exact Finset.mem_singleton_self 4
      · exact (by decide : ¬ lollipopGraph.Adj 5 5) hadj |>.elim
      · exact (hnot2_6 hw2).elim
    have hle1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 4)
    omega
  have hnot2_4 : (4 : Fin 7) ∉ kCoreVertices lollipopGraph 2 := by
    intro h4
    have hge := le_card_filter_adj_kCoreVertices lollipopGraph 2 h4
    have hsub : (kCoreVertices lollipopGraph 2).filter (lollipopGraph.Adj 4) ⊆ {3} := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw2, hadj⟩
      fin_cases w
      · exact (by decide : ¬ lollipopGraph.Adj 4 0) hadj |>.elim
      · exact (by decide : ¬ lollipopGraph.Adj 4 1) hadj |>.elim
      · exact (by decide : ¬ lollipopGraph.Adj 4 2) hadj |>.elim
      · exact Finset.mem_singleton_self 3
      · exact (by decide : ¬ lollipopGraph.Adj 4 4) hadj |>.elim
      · exact (hnot2_5 hw2).elim
      · exact (by decide : ¬ lollipopGraph.Adj 4 6) hadj |>.elim
    have hle1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 3)
    omega
  have hc_lt4 : ∀ v : Fin 7, coreNumber lollipopGraph v ≤ 3 := fun v ↦ by
    by_contra hgt
    have h4 : 4 ≤ coreNumber lollipopGraph v := by omega
    exact hnot4 v ((mem_kCoreVertices_iff_le_coreNumber lollipopGraph).mpr h4)
  have hc_ge1 : ∀ v : Fin 7, 1 ≤ coreNumber lollipopGraph v := fun v ↦
    (mem_kCoreVertices_iff_le_coreNumber lollipopGraph).mp (hsub1 (Finset.mem_univ v))
  have hc_le1 : ∀ v : Fin 7, v = 4 ∨ v = 5 ∨ v = 6 → coreNumber lollipopGraph v ≤ 1 := by
    intro v hv
    by_contra hgt
    have h2 : 2 ≤ coreNumber lollipopGraph v := by omega
    have hv2 := (mem_kCoreVertices_iff_le_coreNumber lollipopGraph).mpr h2
    rcases hv with rfl | rfl | rfl
    · exact hnot2_4 hv2
    · exact hnot2_5 hv2
    · exact hnot2_6 hv2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_antisymm (hc_lt4 0)
      ((mem_kCoreVertices_iff_le_coreNumber lollipopGraph).mp (hsub3 (by decide)))
  · exact le_antisymm (hc_lt4 1)
      ((mem_kCoreVertices_iff_le_coreNumber lollipopGraph).mp (hsub3 (by decide)))
  · exact le_antisymm (hc_lt4 2)
      ((mem_kCoreVertices_iff_le_coreNumber lollipopGraph).mp (hsub3 (by decide)))
  · exact le_antisymm (hc_lt4 3)
      ((mem_kCoreVertices_iff_le_coreNumber lollipopGraph).mp (hsub3 (by decide)))
  · exact le_antisymm (hc_le1 4 (Or.inl rfl)) (hc_ge1 4)
  · exact le_antisymm (hc_le1 5 (Or.inr (Or.inl rfl))) (hc_ge1 5)
  · exact le_antisymm (hc_le1 6 (Or.inr (Or.inr rfl))) (hc_ge1 6)

/-- Concrete mathematical realization of Pozo's empirical phenomenon (`main.tex:497, 660`):
on the connected 7-vertex lollipop graph `L_{4,3}` for `k = 2`,
- `M*(2) = 1` (attained by `{3, 5}`),
- uniform random guessing achieves `E*(2) = 152 / 105 < 2`,
- yet every top-2 output of `degree`, `degree+`, `core`, and `core+` achieves `A(S) = 8 / 5`,
  and every top-2 output of `H-index` satisfies `8 / 5 ≤ A(S)`, so all five centrality heuristics
  perform strictly worse than uniform random guessing (`152 / 105 < 8 / 5`). -/
theorem lollipopGraph_heuristics_worse_than_random :
    optimalKMedian lollipopGraph 2 = 1 ∧
      expectedAvgDist lollipopGraph 2 = 152 / 105 ∧
      (∀ x ∈ degreeTopK lollipopGraph 2,
        avgDist lollipopGraph (Finset.univ.image x) = 8 / 5 ∧
          expectedAvgDist lollipopGraph 2 < avgDist lollipopGraph (Finset.univ.image x)) ∧
      (∀ x ∈ extendedDegreeTopK lollipopGraph 2,
        avgDist lollipopGraph (Finset.univ.image x) = 8 / 5) ∧
      (∀ x ∈ coreTopK lollipopGraph 2,
        avgDist lollipopGraph (Finset.univ.image x) = 8 / 5) ∧
      (∀ x ∈ extendedCoreTopK lollipopGraph 2,
        avgDist lollipopGraph (Finset.univ.image x) = 8 / 5) ∧
      (∀ x ∈ hIndexTopK lollipopGraph 2,
        8 / 5 ≤ avgDist lollipopGraph (Finset.univ.image x) ∧
          expectedAvgDist lollipopGraph 2 < avgDist lollipopGraph (Finset.univ.image x)) := by
  have hsumF : ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 7)),
      lollipopFarness S = 152 := by decide
  have hF35 : lollipopFarness ({3, 5} : Finset (Fin 7)) = 5 := by decide
  have hF30 : lollipopFarness ({3, 0} : Finset (Fin 7)) = 8 := by decide
  have hF31 : lollipopFarness ({3, 1} : Finset (Fin 7)) = 8 := by decide
  have hF32 : lollipopFarness ({3, 2} : Finset (Fin 7)) = 8 := by decide
  have hF_clique : ∀ a b : Fin 7, a.val < 4 → b.val < 4 → a ≠ b →
      8 ≤ lollipopFarness ({a, b} : Finset (Fin 7)) := by decide
  have hopt : optimalKMedian lollipopGraph 2 = 1 := by
    refine le_antisymm ?_ (one_le_optimalKMedian lollipopGraph_connected (by omega) (by decide))
    calc optimalKMedian lollipopGraph 2 ≤ avgDist lollipopGraph {3, 5} :=
          optimalKMedian_le_avgDist lollipopGraph (by decide)
      _ = 1 := by
          rw [avgDist_eq_div, farness_lollipopGraph_eq (by decide), hF35]
          norm_num
  have hexp : expectedAvgDist lollipopGraph 2 = 152 / 105 := by
    rw [expectedAvgDist_eq_div, kSubsets_eq_powersetCard]
    have hterm : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 7)),
        avgDist lollipopGraph S = (lollipopFarness S : ℝ) / 5 := by
      intro S hS
      have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      rw [avgDist_eq_div, farness_lollipopGraph_eq (Finset.card_pos.mp (by omega)), hcard]
      norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hsumR : (∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 7)),
        (lollipopFarness S : ℝ)) = 152 := by
      exact_mod_cast hsumF
    have hch : (Fintype.card (Fin 7)).choose 2 = 21 := by decide
    rw [hsumR, hch]
    norm_num
  have hpair_val : ∀ {x : Fin 2 → Fin 7},
      (x 0 = 3 ∧ (x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2)) ∨
        (x 1 = 3 ∧ (x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2)) →
      avgDist lollipopGraph (Finset.univ.image x) = 8 / 5 := by
    intro x hx
    have himg : Finset.univ.image x = {x 0, x 1} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [himg]
    rcases hx with ⟨h0, h1 | h1 | h1⟩ | ⟨h1, h0 | h0 | h0⟩ <;> rw [h0, h1]
    · rw [avgDist_eq_div, farness_lollipopGraph_eq (by decide), hF30]; norm_num
    · rw [avgDist_eq_div, farness_lollipopGraph_eq (by decide), hF31]; norm_num
    · rw [avgDist_eq_div, farness_lollipopGraph_eq (by decide), hF32]; norm_num
    · rw [Finset.pair_comm, avgDist_eq_div, farness_lollipopGraph_eq (by decide), hF30]; norm_num
    · rw [Finset.pair_comm, avgDist_eq_div, farness_lollipopGraph_eq (by decide), hF31]; norm_num
    · rw [Finset.pair_comm, avgDist_eq_div, farness_lollipopGraph_eq (by decide), hF32]; norm_num
  rcases lollipopGraph_neighborFinsets with ⟨n0, n1, n2, n3, n4, n5, n6⟩
  have hext_vals : ∀ v : Fin 7, extendedDegree lollipopGraph v =
      ![10, 10, 10, 11, 6, 3, 2] v := by
    intro v
    rw [extendedDegree_eq_sum]
    fin_cases v
    · change ∑ x ∈ lollipopGraph.neighborFinset 0, lollipopGraph.degree x = 10
      rw [n0]; simp [lollipopGraph_degrees]
    · change ∑ x ∈ lollipopGraph.neighborFinset 1, lollipopGraph.degree x = 10
      rw [n1]; simp [lollipopGraph_degrees]
    · change ∑ x ∈ lollipopGraph.neighborFinset 2, lollipopGraph.degree x = 10
      rw [n2]; simp [lollipopGraph_degrees]
    · change ∑ x ∈ lollipopGraph.neighborFinset 3, lollipopGraph.degree x = 11
      rw [n3]; simp [lollipopGraph_degrees]
    · change ∑ x ∈ lollipopGraph.neighborFinset 4, lollipopGraph.degree x = 6
      rw [n4]; simp [lollipopGraph_degrees]
    · change ∑ x ∈ lollipopGraph.neighborFinset 5, lollipopGraph.degree x = 3
      rw [n5]; simp [lollipopGraph_degrees]
    · change ∑ x ∈ lollipopGraph.neighborFinset 6, lollipopGraph.degree x = 2
      rw [n6]; simp [lollipopGraph_degrees]
  have hh_vals : ∀ v : Fin 7, vertexHIndex lollipopGraph v =
      ![3, 3, 3, 3, 2, 1, 1] v := by
    intro v
    have hcheck : ∀ (u : Fin 7) (m : ℕ), m ≤ vertexHIndex lollipopGraph u ↔
        m ≤ ((lollipopGraph.neighborFinset u).filter (fun e ↦ m ≤ lollipopGraph.degree e)).card :=
      fun u m ↦ by rw [le_vertexHIndex_iff, hirschSet_eq_filter]
    fin_cases v
    · change vertexHIndex lollipopGraph 0 = 3
      refine le_antisymm ?_ ?_
      · by_contra h; have h4 : 4 ≤ vertexHIndex lollipopGraph 0 := by omega
        have hc := (hcheck 0 4).mp h4; rw [n0] at hc
        simp only [lollipopGraph_degrees] at hc; exact absurd hc (by decide)
      · rw [hcheck 0 3, n0]; simp only [lollipopGraph_degrees]; decide
    · change vertexHIndex lollipopGraph 1 = 3
      refine le_antisymm ?_ ?_
      · by_contra h; have h4 : 4 ≤ vertexHIndex lollipopGraph 1 := by omega
        have hc := (hcheck 1 4).mp h4; rw [n1] at hc
        simp only [lollipopGraph_degrees] at hc; exact absurd hc (by decide)
      · rw [hcheck 1 3, n1]; simp only [lollipopGraph_degrees]; decide
    · change vertexHIndex lollipopGraph 2 = 3
      refine le_antisymm ?_ ?_
      · by_contra h; have h4 : 4 ≤ vertexHIndex lollipopGraph 2 := by omega
        have hc := (hcheck 2 4).mp h4; rw [n2] at hc
        simp only [lollipopGraph_degrees] at hc; exact absurd hc (by decide)
      · rw [hcheck 2 3, n2]; simp only [lollipopGraph_degrees]; decide
    · change vertexHIndex lollipopGraph 3 = 3
      refine le_antisymm ?_ ?_
      · by_contra h; have h4 : 4 ≤ vertexHIndex lollipopGraph 3 := by omega
        have hc := (hcheck 3 4).mp h4; rw [n3] at hc
        simp only [lollipopGraph_degrees] at hc; exact absurd hc (by decide)
      · rw [hcheck 3 3, n3]; simp only [lollipopGraph_degrees]; decide
    · change vertexHIndex lollipopGraph 4 = 2
      refine le_antisymm ?_ ?_
      · by_contra h; have h3 : 3 ≤ vertexHIndex lollipopGraph 4 := by omega
        have hc := (hcheck 4 3).mp h3; rw [n4] at hc
        simp only [lollipopGraph_degrees] at hc; exact absurd hc (by decide)
      · rw [hcheck 4 2, n4]; simp only [lollipopGraph_degrees]; decide
    · change vertexHIndex lollipopGraph 5 = 1
      refine le_antisymm ?_ ?_
      · by_contra h; have h2 : 2 ≤ vertexHIndex lollipopGraph 5 := by omega
        have hc := (hcheck 5 2).mp h2; rw [n5] at hc
        simp only [lollipopGraph_degrees] at hc; exact absurd hc (by decide)
      · rw [hcheck 5 1, n5]; simp only [lollipopGraph_degrees]; decide
    · change vertexHIndex lollipopGraph 6 = 1
      refine le_antisymm ?_ ?_
      · by_contra h; have h2 : 2 ≤ vertexHIndex lollipopGraph 6 := by omega
        have hc := (hcheck 6 2).mp h2; rw [n6] at hc
        simp only [lollipopGraph_degrees] at hc; exact absurd hc (by decide)
      · rw [hcheck 6 1, n6]; simp only [lollipopGraph_degrees]; decide
  have hcore_vals : ∀ v : Fin 7, coreCentrality lollipopGraph v =
      ![9, 9, 9, 10, 4, 2, 1] v := by
    rcases lollipopGraph_coreNumber_vals with ⟨c0, c1, c2, c3, c4, c5, c6⟩
    intro v
    rw [coreCentrality_eq_sum]
    fin_cases v
    · change ∑ u ∈ lollipopGraph.neighborFinset 0, coreNumber lollipopGraph u = 9
      rw [n0]; simp [c1, c2, c3]
    · change ∑ u ∈ lollipopGraph.neighborFinset 1, coreNumber lollipopGraph u = 9
      rw [n1]; simp [c0, c2, c3]
    · change ∑ u ∈ lollipopGraph.neighborFinset 2, coreNumber lollipopGraph u = 9
      rw [n2]; simp [c0, c1, c3]
    · change ∑ u ∈ lollipopGraph.neighborFinset 3, coreNumber lollipopGraph u = 10
      rw [n3]; simp [c0, c1, c2, c4]
    · change ∑ u ∈ lollipopGraph.neighborFinset 4, coreNumber lollipopGraph u = 4
      rw [n4]; simp [c3, c5]
    · change ∑ u ∈ lollipopGraph.neighborFinset 5, coreNumber lollipopGraph u = 2
      rw [n5]; simp [c4, c6]
    · change ∑ u ∈ lollipopGraph.neighborFinset 6, coreNumber lollipopGraph u = 1
      rw [n6]; simp [c5]
  have hextcore_vals : ∀ v : Fin 7, extendedCoreCentrality lollipopGraph v =
      ![28, 28, 28, 31, 12, 5, 2] v := by
    intro v
    rw [extendedCoreCentrality_eq_sum]
    fin_cases v
    · change ∑ u ∈ lollipopGraph.neighborFinset 0, coreCentrality lollipopGraph u = 28
      rw [n0]; simp [hcore_vals]
    · change ∑ u ∈ lollipopGraph.neighborFinset 1, coreCentrality lollipopGraph u = 28
      rw [n1]; simp [hcore_vals]
    · change ∑ u ∈ lollipopGraph.neighborFinset 2, coreCentrality lollipopGraph u = 28
      rw [n2]; simp [hcore_vals]
    · change ∑ u ∈ lollipopGraph.neighborFinset 3, coreCentrality lollipopGraph u = 31
      rw [n3]; simp [hcore_vals]
    · change ∑ u ∈ lollipopGraph.neighborFinset 4, coreCentrality lollipopGraph u = 12
      rw [n4]; simp [hcore_vals]
    · change ∑ u ∈ lollipopGraph.neighborFinset 5, coreCentrality lollipopGraph u = 5
      rw [n5]; simp [hcore_vals]
    · change ∑ u ∈ lollipopGraph.neighborFinset 6, coreCentrality lollipopGraph u = 2
      rw [n6]; simp [hcore_vals]
  have hfin7 : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by decide
  have htop_strict : ∀ (f : Fin 7 → ℕ) (a b c : ℕ), c < b → b < a →
      (f 3 = a ∧ f 0 = b ∧ f 1 = b ∧ f 2 = b ∧ f 4 ≤ c ∧ f 5 ≤ c ∧ f 6 ≤ c) →
      ∀ x ∈ argmaxK 2 Finset.univ f, avgDist lollipopGraph (Finset.univ.image x) = 8 / 5 := by
    intro f a b c hcb hba ⟨f3, f0, f1, f2, f4, f5, f6⟩ x hx
    rcases (mem_argmaxK_iff).mp hx with ⟨_, hinj, htop⟩
    have hx0_ge : f 3 ≤ f (x 0) :=
      htop 0 3 (Finset.mem_univ 3) (fun j hj ↦ (Nat.not_lt_zero _ hj).elim)
    have hx0 : x 0 = 3 := by
      rcases hfin7 (x 0) with h | h | h | h | h | h | h
      · rw [h, f3, f0] at hx0_ge; omega
      · rw [h, f3, f1] at hx0_ge; omega
      · rw [h, f3, f2] at hx0_ge; omega
      · exact h
      · rw [h, f3] at hx0_ge; omega
      · rw [h, f3] at hx0_ge; omega
      · rw [h, f3] at hx0_ge; omega
    have hx1_ne : x 1 ≠ 3 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hx0.symm))
    have hx1_ge : f 0 ≤ f (x 1) := htop 1 0 (Finset.mem_univ 0) fun j hj ↦ by
      have hj0 : j = 0 := Fin.ext (by omega)
      rw [hj0, hx0]
      decide
    have hx1 : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 := by
      rcases hfin7 (x 1) with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (hx1_ne h).elim
      · rw [h, f0] at hx1_ge; omega
      · rw [h, f0] at hx1_ge; omega
      · rw [h, f0] at hx1_ge; omega
    exact hpair_val (Or.inl ⟨hx0, hx1⟩)
  refine ⟨hopt, hexp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hval := htop_strict (fun v ↦ lollipopGraph.degree v) 4 3 2 (by omega) (by omega)
      (by simp [lollipopGraph_degrees]) x ((mem_degreeTopK_iff lollipopGraph).mp hx)
    refine ⟨hval, ?_⟩
    rw [hexp, hval]
    norm_num
  · intro x hx
    exact htop_strict (extendedDegree lollipopGraph) 11 10 6 (by omega) (by omega)
      (by simp [hext_vals]) x ((mem_extendedDegreeTopK_iff lollipopGraph).mp hx)
  · intro x hx
    exact htop_strict (coreCentrality lollipopGraph) 10 9 4 (by omega) (by omega)
      (by simp [hcore_vals]) x ((mem_coreTopK_iff lollipopGraph).mp hx)
  · intro x hx
    exact htop_strict (extendedCoreCentrality lollipopGraph) 31 28 12 (by omega) (by omega)
      (by simp [hextcore_vals]) x ((mem_extendedCoreTopK_iff lollipopGraph).mp hx)
  · intro x hx
    rcases (mem_argmaxK_iff).mp ((mem_hIndexTopK_iff lollipopGraph).mp hx) with ⟨_, hinj, htop⟩
    have hne : x 0 ≠ x 1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (hinj h)
    have h0_mem : (x 0).val < 4 := by
      have hge : vertexHIndex lollipopGraph 0 ≤ vertexHIndex lollipopGraph (x 0) :=
        htop 0 0 (Finset.mem_univ 0) (fun j hj ↦ (Nat.not_lt_zero _ hj).elim)
      rw [hh_vals 0, hh_vals (x 0)] at hge
      rcases hfin7 (x 0) with h | h | h | h | h | h | h <;>
        rw [h] at hge ⊢ <;> first | decide | norm_num at hge
    have h1_mem : (x 1).val < 4 := by
      have hex : ∃ u : Fin 7, u.val < 4 ∧ u ≠ x 0 := by
        by_cases h0 : x 0 = 0
        · exact ⟨1, by decide, by rw [h0]; decide⟩
        · exact ⟨0, by decide, fun h ↦ h0 h.symm⟩
      obtain ⟨u, hu4, hune⟩ := hex
      have hge : vertexHIndex lollipopGraph u ≤ vertexHIndex lollipopGraph (x 1) :=
        htop 1 u (Finset.mem_univ u) fun j hj ↦ by
          have hj0 : j = 0 := Fin.ext (by omega)
          rwa [hj0]
      have hu3 : vertexHIndex lollipopGraph u = 3 := by
        rw [hh_vals u]
        fin_cases u <;> simp_all
      rw [hu3, hh_vals (x 1)] at hge
      rcases hfin7 (x 1) with h | h | h | h | h | h | h <;>
        rw [h] at hge ⊢ <;> first | decide | norm_num at hge
    have himg : Finset.univ.image x = {x 0, x 1} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hcard_pair : ({x 0, x 1} : Finset (Fin 7)).card = 2 := Finset.card_pair hne
    have hFge : 8 ≤ farness lollipopGraph {x 0, x 1} := by
      rw [farness_lollipopGraph_eq (Finset.insert_nonempty _ _)]
      exact hF_clique (x 0) (x 1) h0_mem h1_mem hne
    have hAge : (8 / 5 : ℝ) ≤ avgDist lollipopGraph (Finset.univ.image x) := by
      rw [himg, avgDist_eq_div, hcard_pair]
      have h5 : ((Fintype.card (Fin 7) - 2 : ℕ) : ℝ) = 5 := by norm_num
      rw [h5]
      have hFgeR : (8 : ℝ) ≤ (farness lollipopGraph {x 0, x 1} : ℝ) := by exact_mod_cast hFge
      linarith
    refine ⟨hAge, ?_⟩
    rw [hexp]
    linarith

/-- Adjacency predicate of the 7-vertex broom graph `L_{4,1,2}`: a 4-clique `{0, 1, 2, 3}`
attached via edge `(3, 4)` to a secondary hub `4` with two pendant leaves `5` and `6`. -/
abbrev broomAdj (u v : Fin 7) : Prop :=
  u ≠ v ∧
    ((u.val < 4 ∧ v.val < 4) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
      (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
      (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4))

/-- The 7-vertex broom graph `L_{4,1,2}`. -/
@[expose] def broomGraph : SimpleGraph (Fin 7) where
  Adj := broomAdj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `broomGraph`. -/
instance instDecidableRelBroomGraph : DecidableRel broomGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (broomAdj u v))

private def broomDist (u v : Fin 7) : ℕ :=
  if u = v then 0
  else if u.val ≤ 3 ∧ v.val ≤ 3 then 1
  else if (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) then 1
  else if (u.val = 4 ∧ 5 ≤ v.val) ∨ (5 ≤ u.val ∧ v.val = 4) then 1
  else if u.val ≤ 2 ∧ v.val = 4 then 2
  else if u.val = 4 ∧ v.val ≤ 2 then 2
  else if u.val = 3 ∧ 5 ≤ v.val then 2
  else if 5 ≤ u.val ∧ v.val = 3 then 2
  else if 5 ≤ u.val ∧ 5 ≤ v.val then 2
  else 3

private def broomNext (u v : Fin 7) : Fin 7 :=
  if broomGraph.Adj u v then v
  else if u.val ≤ 2 ∧ 4 ≤ v.val then 3
  else if u.val = 3 ∧ 5 ≤ v.val then 4
  else if u.val = 4 ∧ v.val ≤ 2 then 3
  else 4

private theorem broomDist_symm : ∀ u v : Fin 7, broomDist u v = broomDist v u := by
  decide

private theorem broomDist_eq_zero : ∀ u v : Fin 7, broomDist u v = 0 ↔ u = v := by
  decide

private theorem broomDist_step :
    ∀ u v : Fin 7, u ≠ v →
      broomGraph.Adj u (broomNext u v) ∧ broomDist (broomNext u v) v + 1 = broomDist u v := by
  decide

private theorem broomDist_adj_le (u : Fin 7) :
    ∀ a b : Fin 7, broomGraph.Adj a b → broomDist u b ≤ broomDist u a + 1 := by
  fin_cases u <;> decide

private theorem broomDist_le_walk_length {u v : Fin 7} (p : broomGraph.Walk u v) :
    broomDist u v ≤ p.length := by
  induction p with
  | nil => simp [broomDist]
  | @cons a b c hab q ih =>
    have hstep := broomDist_adj_le c b a hab.symm
    rw [broomDist_symm c a, broomDist_symm c b] at hstep
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem exists_walk_broomDist (d : ℕ) :
    ∀ u v : Fin 7, broomDist u v = d → ∃ p : broomGraph.Walk u v, p.length = d := by
  induction d with
  | zero =>
    intro u v h0
    have huv : u = v := (broomDist_eq_zero u v).mp h0
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro u v hd
    have huv : u ≠ v := by
      intro h; subst h; simp [broomDist] at hd
    obtain ⟨hadj, hdec⟩ := broomDist_step u v huv
    obtain ⟨q, hq⟩ := ih (broomNext u v) v (by omega)
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

/-- `broomGraph` is connected. -/
theorem broomGraph_connected : broomGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨p, _⟩ := exists_walk_broomDist (broomDist u v) u v rfl
  exact ⟨p⟩

private theorem broomGraph_dist_eq (u v : Fin 7) : broomGraph.dist u v = broomDist u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_broomDist (broomDist u v) u v rfl
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := broomGraph_connected.exists_walk_length_eq_dist u v
    exact (broomDist_le_walk_length p).trans_eq hp

private def broomFarness (S : Finset (Fin 7)) : ℕ :=
  if hS : S.Nonempty then ∑ v : Fin 7, S.inf' hS (fun u ↦ broomDist v u) else 0

private theorem farness_broomGraph_eq {S : Finset (Fin 7)} (hS : S.Nonempty) :
    farness broomGraph S = broomFarness S := by
  rw [farness_eq_sum_univ]
  simp only [broomFarness, hS, ↓reduceDIte]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [vertexSetDist_eq_inf' broomGraph v hS]
  congr 1
  ext u
  exact broomGraph_dist_eq v u

private theorem broomGraph_neighborFinsets :
    broomGraph.neighborFinset 0 = {1, 2, 3} ∧
      broomGraph.neighborFinset 1 = {0, 2, 3} ∧
      broomGraph.neighborFinset 2 = {0, 1, 3} ∧
      broomGraph.neighborFinset 3 = {0, 1, 2, 4} ∧
      broomGraph.neighborFinset 4 = {3, 5, 6} ∧
      broomGraph.neighborFinset 5 = {4} ∧
      broomGraph.neighborFinset 6 = {4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext v; rw [SimpleGraph.mem_neighborFinset]; fin_cases v <;> decide)

private theorem broomGraph_degrees :
    ∀ v : Fin 7, broomGraph.degree v = ![3, 3, 3, 4, 3, 1, 1] v := by
  rcases broomGraph_neighborFinsets with ⟨n0, n1, n2, n3, n4, n5, n6⟩
  intro v
  rw [← broomGraph.card_neighborFinset_eq_degree]
  fin_cases v
  · change (broomGraph.neighborFinset 0).card = 3; rw [n0]; decide
  · change (broomGraph.neighborFinset 1).card = 3; rw [n1]; decide
  · change (broomGraph.neighborFinset 2).card = 3; rw [n2]; decide
  · change (broomGraph.neighborFinset 3).card = 4; rw [n3]; decide
  · change (broomGraph.neighborFinset 4).card = 3; rw [n4]; decide
  · change (broomGraph.neighborFinset 5).card = 1; rw [n5]; decide
  · change (broomGraph.neighborFinset 6).card = 1; rw [n6]; decide

/-- Concrete separation proving VoteRank's advantage (`main.tex:267, 499`): on the connected
7-vertex broom graph `L_{4,1,2}` with `k = 2`,
- `M*(2) = 1` (attained by `{3, 4}`),
- every 2-round execution of Algorithm 1 (`VoteRank`) with Pozo's exact default penalty
  `f = 1 / ⟨d⟩ = 7 / 18` uniquely selects `[3, 4]`, achieving `A({3, 4}) = 1 = M*(2)`,
- whereas every top-2 output of `extendedDegree` (`degree+`) achieves `A(S) = 7 / 5 > 1`. -/
theorem broomGraph_voteRank_beats_heuristics :
    optimalKMedian broomGraph 2 = 1 ∧
      defaultVoteRankPenalty broomGraph = 7 / 18 ∧
      (∀ st : VoteRankState (Fin 7),
        VoteRankRun broomGraph (defaultVoteRankPenalty broomGraph) 2 st →
        st.selected = [3, 4] ∧ avgDist broomGraph st.selected.toFinset = 1) ∧
      (∀ x ∈ extendedDegreeTopK broomGraph 2,
        avgDist broomGraph (Finset.univ.image x) = 7 / 5) := by
  have hF34 : broomFarness ({3, 4} : Finset (Fin 7)) = 5 := by decide
  have hF30 : broomFarness ({3, 0} : Finset (Fin 7)) = 7 := by decide
  have hF31 : broomFarness ({3, 1} : Finset (Fin 7)) = 7 := by decide
  have hF32 : broomFarness ({3, 2} : Finset (Fin 7)) = 7 := by decide
  rcases broomGraph_neighborFinsets with ⟨n0, n1, n2, n3, n4, n5, n6⟩
  have hext_vals : ∀ v : Fin 7, extendedDegree broomGraph v =
      ![10, 10, 10, 12, 6, 3, 3] v := by
    intro v
    rw [extendedDegree_eq_sum]
    fin_cases v
    · change ∑ x ∈ broomGraph.neighborFinset 0, broomGraph.degree x = 10
      rw [n0]; simp [broomGraph_degrees]
    · change ∑ x ∈ broomGraph.neighborFinset 1, broomGraph.degree x = 10
      rw [n1]; simp [broomGraph_degrees]
    · change ∑ x ∈ broomGraph.neighborFinset 2, broomGraph.degree x = 10
      rw [n2]; simp [broomGraph_degrees]
    · change ∑ x ∈ broomGraph.neighborFinset 3, broomGraph.degree x = 12
      rw [n3]; simp [broomGraph_degrees]
    · change ∑ x ∈ broomGraph.neighborFinset 4, broomGraph.degree x = 6
      rw [n4]; simp [broomGraph_degrees]
    · change ∑ x ∈ broomGraph.neighborFinset 5, broomGraph.degree x = 3
      rw [n5]; simp [broomGraph_degrees]
    · change ∑ x ∈ broomGraph.neighborFinset 6, broomGraph.degree x = 3
      rw [n6]; simp [broomGraph_degrees]
  have hopt : optimalKMedian broomGraph 2 = 1 := by
    refine le_antisymm ?_ (one_le_optimalKMedian broomGraph_connected (by omega) (by decide))
    calc optimalKMedian broomGraph 2 ≤ avgDist broomGraph {3, 4} :=
          optimalKMedian_le_avgDist broomGraph (by decide)
      _ = 1 := by
          rw [avgDist_eq_div, farness_broomGraph_eq (by decide), hF34]
          norm_num
  have hpen : defaultVoteRankPenalty broomGraph = 7 / 18 := by
    rw [defaultVoteRankPenalty_eq, avgDegree_eq_div]
    have hsum : ∑ v : Fin 7, (broomGraph.degree v : ℝ) = 18 := by
      rw [Finset.sum_congr rfl fun v _ ↦ by rw [broomGraph_degrees v]]
      simp [Fin.sum_univ_succ]
      norm_num
    rw [hsum]
    norm_num
  have hfin7 : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by decide
  refine ⟨hopt, hpen, ?_, ?_⟩
  · intro st hrun
    cases hrun with
    | @succ _ st1 _ hrun1 hstep2 =>
      cases hrun1 with
      | succ hrun0 hstep1 =>
        cases hrun0
        obtain ⟨v1, hsel1, hv1_max⟩ := voteRank_first_step_mem_argmax_degree broomGraph hstep1
        have hv1 : v1 = 3 := by
          have hge := (mem_argmaxSet_iff.mp hv1_max).2 3 (Finset.mem_univ 3)
          rw [broomGraph_degrees 3, broomGraph_degrees v1] at hge
          fin_cases v1 <;> first | rfl | norm_num at hge
        subst hv1
        rcases (voteRankStep_iff broomGraph).mp hstep1 with ⟨v1', _, hsel1', hab1⟩
        have hv1'_eq : v1' = 3 := by
          rw [voteRankInit_selected, List.nil_append, hsel1] at hsel1'
          exact (List.cons.inj hsel1').1.symm
        subst hv1'_eq
        rcases (voteRankStep_iff broomGraph).mp hstep2 with ⟨v2, hv2_max, hsel2, _⟩
        have hT : ∀ v : Fin 7,
            st1.votingAbility v =
              if v = 3 then 0 else if broomGraph.Adj 3 v then 11 / 18 else 1 := by
          intro v
          rw [hab1 v, hpen, voteRankInit_votingAbility]
          split_ifs <;> norm_num
        have hS4 : voteRankScore broomGraph st1 4 = 2 := by
          have hnot4 : (4 : Fin 7) ∉ st1.selected := by rw [hsel1]; decide
          rw [voteRankScore_of_not_mem broomGraph hnot4, n4]
          have h5 : ¬ broomGraph.Adj 3 5 := by decide
          have h6 : ¬ broomGraph.Adj 3 6 := by decide
          simp [hT, h5, h6]
          norm_num
        have hS_other : ∀ v : Fin 7, v ≠ 3 → v ≠ 4 → voteRankScore broomGraph st1 v < 2 := by
          intro v hv3 hv4
          have hnot : v ∉ st1.selected := by rw [hsel1]; simp [hv3]
          rw [voteRankScore_of_not_mem broomGraph hnot]
          fin_cases v
          · have ha1 : broomGraph.Adj 3 1 := by decide
            have ha2 : broomGraph.Adj 3 2 := by decide
            change ∑ u ∈ broomGraph.neighborFinset 0, st1.votingAbility u < 2
            rw [n0]; simp [hT, ha1, ha2]; norm_num
          · have ha0 : broomGraph.Adj 3 0 := by decide
            have ha2 : broomGraph.Adj 3 2 := by decide
            change ∑ u ∈ broomGraph.neighborFinset 1, st1.votingAbility u < 2
            rw [n1]; simp [hT, ha0, ha2]; norm_num
          · have ha0 : broomGraph.Adj 3 0 := by decide
            have ha1 : broomGraph.Adj 3 1 := by decide
            change ∑ u ∈ broomGraph.neighborFinset 2, st1.votingAbility u < 2
            rw [n2]; simp [hT, ha0, ha1]; norm_num
          · exact (hv3 rfl).elim
          · exact (hv4 rfl).elim
          · have ha4 : broomGraph.Adj 3 4 := by decide
            change ∑ u ∈ broomGraph.neighborFinset 5, st1.votingAbility u < 2
            rw [n5]; simp [hT, ha4]; norm_num
          · have ha4 : broomGraph.Adj 3 4 := by decide
            change ∑ u ∈ broomGraph.neighborFinset 6, st1.votingAbility u < 2
            rw [n6]; simp [hT, ha4]; norm_num
        have hv2_ne3 : v2 ≠ 3 := by
          have hmem := (mem_argmaxSet_iff.mp hv2_max).1
          have hnot := (Finset.mem_filter.mp hmem).2
          rw [hsel1] at hnot
          simpa using hnot
        have hv2 : v2 = 4 := by
          by_contra hv4
          have h4_mem : (4 : Fin 7) ∈ Finset.univ.filter (fun v ↦ v ∉ st1.selected) := by
            rw [Finset.mem_filter, hsel1]
            exact ⟨Finset.mem_univ 4, by decide⟩
          have hge := (mem_argmaxSet_iff.mp hv2_max).2 4 h4_mem
          have hlt := hS_other v2 hv2_ne3 hv4
          linarith
        subst hv2
        have hsel_eq : st.selected = [3, 4] := by
          rw [hsel2, hsel1]
          rfl
        refine ⟨hsel_eq, ?_⟩
        rw [hsel_eq]
        have hto : ([3, 4] : List (Fin 7)).toFinset = {3, 4} := by decide
        rw [hto, avgDist_eq_div, farness_broomGraph_eq (by decide), hF34]
        norm_num
  · intro x hx
    rcases (mem_argmaxK_iff).mp ((mem_extendedDegreeTopK_iff broomGraph).mp hx) with ⟨_, hinj, htop⟩
    have hx0_ge : extendedDegree broomGraph 3 ≤ extendedDegree broomGraph (x 0) :=
      htop 0 3 (Finset.mem_univ 3) (fun j hj ↦ (Nat.not_lt_zero _ hj).elim)
    rw [hext_vals 3, hext_vals (x 0)] at hx0_ge
    have hx0 : x 0 = 3 := by
      rcases hfin7 (x 0) with h | h | h | h | h | h | h <;>
        rw [h] at hx0_ge ⊢ <;> norm_num at hx0_ge
    have hx1_ne : x 1 ≠ 3 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hx0.symm))
    have hx1_ge : extendedDegree broomGraph 0 ≤ extendedDegree broomGraph (x 1) :=
      htop 1 0 (Finset.mem_univ 0) fun j hj ↦ by
        have hj0 : j = 0 := Fin.ext (by omega)
        rw [hj0, hx0]
        decide
    rw [hext_vals 0, hext_vals (x 1)] at hx1_ge
    have hx1 : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 := by
      rcases hfin7 (x 1) with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (hx1_ne h).elim
      · rw [h] at hx1_ge; norm_num at hx1_ge
      · rw [h] at hx1_ge; norm_num at hx1_ge
      · rw [h] at hx1_ge; norm_num at hx1_ge
    have himg : Finset.univ.image x = {x 0, x 1} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [himg, hx0]
    rcases hx1 with h1 | h1 | h1 <;> rw [h1]
    · rw [avgDist_eq_div, farness_broomGraph_eq (by decide), hF30]; norm_num
    · rw [avgDist_eq_div, farness_broomGraph_eq (by decide), hF31]; norm_num
    · rw [avgDist_eq_div, farness_broomGraph_eq (by decide), hF32]; norm_num

end SeparationWitnesses

end Papers.arxiv_2312_07644
