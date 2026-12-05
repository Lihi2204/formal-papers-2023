module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kann and Michelle Feng, "A Repulsive
   Bounded-Confidence Model of Opinion Dynamics in Polarized Communities", arXiv:2301.02210 (v1),
   https://arxiv.org/abs/2301.02210v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2301_02210.Defs
public import Papers.arxiv_2301_02210.SpreadMetrics
public import Papers.arxiv_2301_02210.StepAveraging
public import Papers.arxiv_2301_02210.StepComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Formalization Notes Counterexamples on Genuine Carriers

This module formalizes compiling counterexamples on genuine `SignedOpinionNetwork` and
`SpreadMetrics` carriers for the discrepancies in `ex_article.tex`
(`arXiv:2301.02210v1`):

- `lemma:order` (lines 259–262): `lemma_order_noncomplete_disconnected_counterexample`,
  `lemma_order_noncomplete_connected_counterexample`.
- `lemma:max` (lines 327–333): `lemma_max_noncomplete_counterexample`,
  `lemma_max_tie_counterexample`.
- `cor:min` (lines 360–366): `cor_min_sign_and_set_counterexample`.
- `lemma:gapwidth` (lines 372–378): `lemma_gapwidth_tie_counterexample`.
- Mixed-graph span bound (lines 453–458): `mixed_span_bound_disconnected_counterexample`,
  `mixed_span_bound_connected_counterexample`.
- Out-group spread display denominator (line 627): `outGroupSpreadLiteralTypo`,
  `outGroupSpreadLiteralTypo_def`, `outGroupSpreadLiteralTypo_fin4_eq_zero`,
  `outGroupSpreadLiteralTypo_fin6_lt_zero`.
-/

public section

namespace Papers.arxiv_2301_02210

open scoped Topology

private def boolGraph {n : ℕ} (r : Fin n → Fin n → Bool)
    (hsym : ∀ u v, r u v = r v u := by decide)
    (hirr : ∀ u, r u u = false := by decide) : SimpleGraph (Fin n) where
  Adj u v := r u v = true
  symm := ⟨fun u v h ↦ by rw [hsym]; exact h⟩
  loopless := ⟨fun u h ↦ by simp [hirr] at h⟩

private theorem boolGraph_adj {n : ℕ} (r : Fin n → Fin n → Bool)
    (hsym : ∀ u v, r u v = r v u) (hirr : ∀ u, r u u = false) (u v : Fin n) :
    (boolGraph r hsym hirr).Adj u v ↔ r u v = true :=
  Iff.rfl

private theorem stabilizes_at_one_tendsto {V : Type*} [LinearOrder V] [Fintype V]
    {G : SignedOpinionNetwork V} {c : ℝ} {x₀ xT : V → ℝ}
    (hstep : repulsiveStep G c x₀ = xT) (hfix : repulsiveStep G c xT = xT) :
    (∀ t : ℕ, 1 ≤ t → repulsiveTrajectory G c x₀ t = xT) ∧
      Filter.Tendsto (repulsiveTrajectory G c x₀) Filter.atTop (𝓝 xT) := by
  have hstab : ∀ t : ℕ, 1 ≤ t → repulsiveTrajectory G c x₀ t = xT := fun t ht ↦ by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [repulsiveTrajectory_def, Function.iterate_succ_apply, hstep, ← repulsiveTrajectory_def]
    exact repulsiveTrajectory_eq_const_of_fixed hfix s
  exact ⟨hstab, tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ (hstab t ht).symm⟩)⟩

private theorem opinionSpan_eq_sub_of_bounds {V : Type*} [Fintype V] [Nonempty V]
    (x : V → ℝ) (hi lo : ℝ) (hhi : ∃ i, x i = hi) (hle : ∀ i, x i ≤ hi)
    (hlo : ∃ j, x j = lo) (hge : ∀ j, lo ≤ x j) : opinionSpan x = hi - lo := by
  rw [opinionSpan_def]
  obtain ⟨i, rfl⟩ := hhi
  obtain ⟨j, rfl⟩ := hlo
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = x i :=
    le_antisymm (Finset.sup'_le _ _ fun v _ ↦ hle v) (Finset.le_sup' x (Finset.mem_univ i))
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x j :=
    le_antisymm (Finset.inf'_le x (Finset.mem_univ j)) (Finset.le_inf' _ _ fun v _ ↦ hge v)
  rw [hsup, hinf]

private theorem fin3_connected_of_adj_zero {g : SimpleGraph (Fin 3)}
    (h01 : g.Adj 0 1) (h02 : g.Adj 0 2) : g.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ w : Fin 3, g.Reachable 0 w := fun w ↦ by
    fin_cases w; exacts [.refl 0, h01.reachable, h02.reachable]
  exact (hreach0 u).symm.trans (hreach0 v)

/-! ### 1. Non-complete counterexamples to `lemma:order` -/

/-- Counterexample to `lemma:order` (`ex_article.tex`, lines 259–262) on a disconnected purely
repulsive `Fin 3` network (`attractive = ⊥`, single repulsive edge `1 ~ 2`, `c = 1`,
`x = ![2/10, 1/10, 0]`): agent `0` initially has the strictly highest opinion, yet after one step
`repulsiveStep G 1 x 0 = 2 / 10 < 11 / 20 = repulsiveStep G 1 x 1`. -/
theorem lemma_order_noncomplete_disconnected_counterexample :
    ∃ (G : SignedOpinionNetwork (Fin 3)) (x : Fin 3 → ℝ),
      G.attractive = ⊥ ∧
      (∀ u v : Fin 3, G.repulsive.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∧
      (∀ j : Fin 3, j ≠ 0 → x j < x 0) ∧
      repulsiveStep G 1 x 0 = 2 / 10 ∧
      repulsiveStep G 1 x 1 = 11 / 20 ∧
      repulsiveStep G 1 x 0 < repulsiveStep G 1 x 1 := by
  let r : Fin 3 → Fin 3 → Bool := fun u v ↦ (u == 1 && v == 2) || (u == 2 && v == 1)
  let G : SignedOpinionNetwork (Fin 3) := ⟨⊥, boolGraph r, disjoint_bot_left⟩
  let x : Fin 3 → ℝ := ![2 / 10, 1 / 10, 0]
  have hr : ∀ u v : Fin 3, G.repulsive.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [G, boolGraph_adj, r]
  have hx : ∀ j : Fin 3, j ≠ 0 → x j < x 0 := fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | norm_num [x]
  have ha01 : G.adjEntry 0 1 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [hr]⟩
  have ha02 : G.adjEntry 0 2 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [hr]⟩
  have ha10 : G.adjEntry 1 0 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [hr]⟩
  have ha12 : G.adjEntry 1 2 = -1 :=
    G.adjEntry_of_repulsive_adj ((hr 1 2).mpr (Or.inl ⟨rfl, rfl⟩))
  have hs0 : repulsiveStep G 1 x 0 = 2 / 10 := by
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [ha01, ha02, x]
  have hs1 : repulsiveStep G 1 x 1 = 11 / 20 := by
    have hsf : scaledForce G 1 x 1 2 = -(9 / 10) := by
      rw [scaledForce_eq_of_repulsive_gt ((hr 1 2).mpr (Or.inl ⟨rfl, rfl⟩)) (by norm_num [x])]
      norm_num [x]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [ha10, ha12, G.adjEntry_self, scaledForce_self, hsf]
    norm_num [x]
  exact ⟨G, x, rfl, hr, hx, hs0, hs1, by linarith⟩

/-- Connected counterexample to `lemma:order` (`ex_article.tex`, lines 259–262) on the purely
repulsive path `0 - 3 - 2 - 1` (`Fin 4`, `c = 1`, `x = ![1/2, 2/5, 39/100, -10]`): `G.repulsive`
is connected and agent `0` has the strictly highest opinion, yet after one step
`repulsiveStep G 1 x 0 = 1 / 2 < 895 / 1000 = repulsiveStep G 1 x 1`. -/
theorem lemma_order_noncomplete_connected_counterexample :
    ∃ (G : SignedOpinionNetwork (Fin 4)) (x : Fin 4 → ℝ),
      G.attractive = ⊥ ∧
      G.repulsive.Connected ∧
      (∀ j : Fin 4, j ≠ 0 → x j < x 0) ∧
      repulsiveStep G 1 x 0 = 1 / 2 ∧
      repulsiveStep G 1 x 1 = 895 / 1000 ∧
      repulsiveStep G 1 x 0 < repulsiveStep G 1 x 1 := by
  let r : Fin 4 → Fin 4 → Bool := fun u v ↦
    (u == 0 && v == 3) || (u == 3 && v == 0) || (u == 3 && v == 2) ||
    (u == 2 && v == 3) || (u == 2 && v == 1) || (u == 1 && v == 2)
  let G : SignedOpinionNetwork (Fin 4) := ⟨⊥, boolGraph r, disjoint_bot_left⟩
  let x : Fin 4 → ℝ := ![1 / 2, 2 / 5, 39 / 100, -10]
  have h03 : G.repulsive.Adj 0 3 := by simp [G, boolGraph_adj, r]
  have h32 : G.repulsive.Adj 3 2 := by simp [G, boolGraph_adj, r]
  have h21 : G.repulsive.Adj 2 1 := by simp [G, boolGraph_adj, r]
  have hconn : G.repulsive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach0 : ∀ w : Fin 4, G.repulsive.Reachable 0 w := fun w ↦ by
      fin_cases w; exacts [.refl 0, (h03.reachable.trans h32.reachable).trans h21.reachable,
        h03.reachable.trans h32.reachable, h03.reachable]
    exact (hreach0 u).symm.trans (hreach0 v)
  have hx : ∀ j : Fin 4, j ≠ 0 → x j < x 0 := fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | norm_num [x]
  have ha01 : G.adjEntry 0 1 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [G, boolGraph_adj, r]⟩
  have ha02 : G.adjEntry 0 2 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [G, boolGraph_adj, r]⟩
  have ha03 : G.adjEntry 0 3 = -1 := G.adjEntry_of_repulsive_adj h03
  have ha10 : G.adjEntry 1 0 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [G, boolGraph_adj, r]⟩
  have ha12 : G.adjEntry 1 2 = -1 := G.adjEntry_of_repulsive_adj h21.symm
  have ha13 : G.adjEntry 1 3 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [G, boolGraph_adj, r]⟩
  have hs0 : repulsiveStep G 1 x 0 = 1 / 2 := by
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_four, Fin.sum_univ_four]
    rw [ha01, ha02, ha03, G.adjEntry_self, scaledForce_self]
    norm_num [x]
  have hs1 : repulsiveStep G 1 x 1 = 895 / 1000 := by
    have hsf : scaledForce G 1 x 1 2 = -(99 / 100) := by
      rw [scaledForce_eq_of_repulsive_gt h21.symm (by norm_num [x])]
      norm_num [x]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_four, Fin.sum_univ_four]
    rw [ha10, ha12, ha13, G.adjEntry_self, scaledForce_self, hsf]
    norm_num [x]
  exact ⟨G, x, rfl, hconn, hx, hs0, hs1, by linarith⟩

/-! ### 2. Non-complete and tied counterexamples to `lemma:max` -/

/-- Counterexample to `lemma:max` (`ex_article.tex`, lines 327–333) on the non-complete connected
purely repulsive path `0 - 1 - 2` (`Fin 3`, `c = 1`, `x = ![9/10, 8/10, 7/10]`): `0` is strictly
highest, `1` is highest among remaining nodes within `1` of `0`, `(0, 1)` is repulsive, and
`|L_{01}| = 0, |L'_{10}| = 1`, yet `x_0(1) - x_1(1) = 11 / 20 < 2 / 3`. -/
theorem lemma_max_noncomplete_counterexample :
    ∃ (G : SignedOpinionNetwork (Fin 3)) (x : Fin 3 → ℝ),
      G.attractive = ⊥ ∧
      G.repulsive.Connected ∧
      G.repulsive.Adj 0 1 ∧
      G.repulsive.Adj 1 2 ∧
      ¬G.repulsive.Adj 0 2 ∧
      (∀ k : Fin 3, k ≠ 0 → x k < x 0) ∧
      x 0 - x 1 < 1 ∧
      (∀ k : Fin 3, k ≠ 0 → x 0 - x k < 1 → x k ≤ x 1) ∧
      (commonLowerRep G 1 x 0 1).card = 0 ∧
      (uniqueLowerRep G 1 x 1 0).card = 1 ∧
      repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 = 11 / 20 ∧
      repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 <
        (2 : ℝ) * 1 /
          (2 + ((commonLowerRep G 1 x 0 1).card : ℝ) +
            ((uniqueLowerRep G 1 x 1 0).card : ℝ)) := by
  let r : Fin 3 → Fin 3 → Bool := fun u v ↦
    (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1)
  let G : SignedOpinionNetwork (Fin 3) := ⟨⊥, boolGraph r, disjoint_bot_left⟩
  let x : Fin 3 → ℝ := ![9 / 10, 8 / 10, 7 / 10]
  have h01 : G.repulsive.Adj 0 1 := by simp [G, boolGraph_adj, r]
  have h12 : G.repulsive.Adj 1 2 := by simp [G, boolGraph_adj, r]
  have h02 : ¬G.repulsive.Adj 0 2 := by simp [G, boolGraph_adj, r]
  have hconn : G.repulsive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach0 : ∀ w : Fin 3, G.repulsive.Reachable 0 w := fun w ↦ by
      fin_cases w; exacts [.refl 0, h01.reachable, h01.reachable.trans h12.reachable]
    exact (hreach0 u).symm.trans (hreach0 v)
  have hhigh : ∀ k : Fin 3, k ≠ 0 → x k < x 0 := fun k hk ↦ by
    fin_cases k <;> first | exact absurd rfl hk | norm_num [x]
  have hsec : ∀ k : Fin 3, k ≠ 0 → x 0 - x k < 1 → x k ≤ x 1 := fun k hk _ ↦ by
    fin_cases k <;> first | exact absurd rfl hk | norm_num [x]
  have hL0 : lowerRepNeighbors G 1 x 0 = {1} := by
    ext k; rw [mem_lowerRepNeighbors_iff]
    fin_cases k <;> simp [G, boolGraph_adj, r]; norm_num [x]
  have hL1 : lowerRepNeighbors G 1 x 1 = {2} := by
    ext k; rw [mem_lowerRepNeighbors_iff]
    fin_cases k <;> simp [G, boolGraph_adj, r] <;> norm_num [x]
  have hL01 : commonLowerRep G 1 x 0 1 = ∅ := by
    rw [commonLowerRep_def, hL0, hL1]; decide
  have hL'10 : uniqueLowerRep G 1 x 1 0 = {2} := by
    rw [uniqueLowerRep_def, commonLowerRep_def, hL0, hL1]; decide
  have hcL01 : (commonLowerRep G 1 x 0 1).card = 0 := by rw [hL01, Finset.card_empty]
  have hcL'10 : (uniqueLowerRep G 1 x 1 0).card = 1 := by rw [hL'10, Finset.card_singleton]
  have ha01 : G.adjEntry 0 1 = -1 := G.adjEntry_of_repulsive_adj h01
  have ha02 : G.adjEntry 0 2 = 0 := G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], h02⟩
  have ha10 : G.adjEntry 1 0 = -1 := G.adjEntry_of_repulsive_adj h01.symm
  have ha12 : G.adjEntry 1 2 = -1 := G.adjEntry_of_repulsive_adj h12
  have hs0 : repulsiveStep G 1 x 0 = 27 / 20 := by
    have hsf01 : scaledForce G 1 x 0 1 = -(9 / 10) := by
      rw [scaledForce_eq_of_repulsive_gt h01 (by norm_num [x])]; norm_num [x]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [G.adjEntry_self, ha01, ha02, scaledForce_self, hsf01]
    norm_num [x]
  have hs1 : repulsiveStep G 1 x 1 = 8 / 10 := by
    have hsf10 : scaledForce G 1 x 1 0 = 9 / 10 := by
      rw [scaledForce_eq_of_repulsive_lt h01.symm (by norm_num [x])]; norm_num [x]
    have hsf12 : scaledForce G 1 x 1 2 = -(9 / 10) := by
      rw [scaledForce_eq_of_repulsive_gt h12 (by norm_num [x])]; norm_num [x]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [ha10, G.adjEntry_self, ha12, scaledForce_self, hsf10, hsf12]
    norm_num [x]
  have hdiff : repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 = 11 / 20 := by linarith
  have hlt : repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 <
      (2 : ℝ) * 1 /
        (2 + ((commonLowerRep G 1 x 0 1).card : ℝ) +
          ((uniqueLowerRep G 1 x 1 0).card : ℝ)) := by
    rw [hcL01, hcL'10, hdiff]; norm_num
  exact ⟨G, x, rfl, hconn, h01, h12, h02, hhigh, by norm_num [x], hsec,
    hcL01, hcL'10, hdiff, hlt⟩

/-- Counterexample to `lemma:max` (`ex_article.tex`, lines 327–333) on the complete repulsive
`Fin 3` network when tied second-highest opinions occur (`c = 1`, `x = ![1/2, 0, 0]`): index
tie-breaking places `2 ∈ U_1`, so `W_{01} = {2}` is nonempty and `x_0(1) - x_1(1) = 4 / 3 > 1`,
violating the claimed upper bound `(|L'_{10}| + 2) * c / (2 + |L_{01}| + |L'_{10}|) = 1`. -/
theorem lemma_max_tie_counterexample :
    ∃ x : Fin 3 → ℝ,
      let G := SignedOpinionNetwork.completeRepulsive (Fin 3)
      (∀ k : Fin 3, k ≠ 0 → x k < x 0) ∧
      x 0 - x 1 < 1 ∧
      (∀ k : Fin 3, k ≠ 0 → x 0 - x k < 1 → x k ≤ x 1) ∧
      (commonLowerRep G 1 x 0 1).card = 0 ∧
      (uniqueLowerRep G 1 x 1 0).card = 0 ∧
      repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 = 4 / 3 ∧
      (((uniqueLowerRep G 1 x 1 0).card : ℝ) + 2) * 1 /
          (2 + ((commonLowerRep G 1 x 0 1).card : ℝ) +
            ((uniqueLowerRep G 1 x 1 0).card : ℝ)) <
        repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 := by
  let G := SignedOpinionNetwork.completeRepulsive (Fin 3)
  let x : Fin 3 → ℝ := ![1 / 2, 0, 0]
  have hhigh : ∀ k : Fin 3, k ≠ 0 → x k < x 0 := fun k hk ↦ by
    fin_cases k <;> first | exact absurd rfl hk | norm_num [x]
  have hsec : ∀ k : Fin 3, k ≠ 0 → x 0 - x k < 1 → x k ≤ x 1 := fun k hk _ ↦ by
    fin_cases k <;> first | exact absurd rfl hk | norm_num [x]
  have hL0 : lowerRepNeighbors G 1 x 0 = {1, 2} := by
    ext k; rw [mem_lowerRepNeighbors_completeRepulsive_iff]
    fin_cases k <;> simp [x] <;> norm_num
  have hL1 : lowerRepNeighbors G 1 x 1 = ∅ := by
    ext k; rw [mem_lowerRepNeighbors_completeRepulsive_iff]
    fin_cases k <;> simp [x]
  have hL01 : commonLowerRep G 1 x 0 1 = ∅ := by
    rw [commonLowerRep_def, hL0, hL1, Finset.inter_empty]
  have hL'10 : uniqueLowerRep G 1 x 1 0 = ∅ := by
    rw [uniqueLowerRep_def, commonLowerRep_def, hL0, hL1, Finset.empty_sdiff]
  have hcL01 : (commonLowerRep G 1 x 0 1).card = 0 := by rw [hL01, Finset.card_empty]
  have hcL'10 : (uniqueLowerRep G 1 x 1 0).card = 0 := by rw [hL'10, Finset.card_empty]
  have hs0 : repulsiveStep G 1 x 0 = 5 / 6 := by
    have hsf01 : scaledForce G 1 x 0 1 = -(1 / 2) := by
      rw [scaledForce_eq_of_repulsive_gt (by simp [G]) (by norm_num [x])]; norm_num [x]
    have hsf02 : scaledForce G 1 x 0 2 = -(1 / 2) := by
      rw [scaledForce_eq_of_repulsive_gt (by simp [G]) (by norm_num [x])]; norm_num [x]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [scaledForce_self, hsf01, hsf02]
    simp [G]; norm_num [x]
  have hs1 : repulsiveStep G 1 x 1 = -(1 / 2) := by
    have hsf10 : scaledForce G 1 x 1 0 = 1 / 2 := by
      rw [scaledForce_eq_of_repulsive_lt (by simp [G]) (by norm_num [x])]; norm_num [x]
    have hsf12 : scaledForce G 1 x 1 2 = 1 :=
      scaledForce_eq_of_repulsive_eq_lt (by simp [G]) (by norm_num [x]) (by decide)
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [scaledForce_self, hsf10, hsf12]
    simp [G]; norm_num [x]
  have hdiff : repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 = 4 / 3 := by linarith
  have hgt : (((uniqueLowerRep G 1 x 1 0).card : ℝ) + 2) * 1 /
        (2 + ((commonLowerRep G 1 x 0 1).card : ℝ) +
          ((uniqueLowerRep G 1 x 1 0).card : ℝ)) <
      repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 := by
    rw [hcL01, hcL'10, hdiff]; norm_num
  exact ⟨x, hhigh, by norm_num [x], hsec, hcL01, hcL'10, hdiff, hgt⟩

/-! ### 3. Sign and index counterexample to `cor:min` -/

/-- Counterexample to `cor:min` (`ex_article.tex`, lines 360–366) on the complete repulsive
`Fin 4` network (`c = 1`, `x = ![0, 1/2, 1, 1]`, `i = 0`, `j = 1`): `0` is strictly lowest and `1`
is strictly lowest within `1` of `0`, yet `x_0(1) - x_1(1) = -5 / 8 < 0` contradicts the positive
lower bound, and even after reversing the sign, `|U_{01}| = 0`, `|U'_{01}| = 1`, and
`|U'_{10}| = 2` yield `x_1(1) - x_0(1) = 5 / 8 < 2 / 3 = 2c / (2 + |U_{01}| + |U'_{01}|)` (while
`1 / 2 ≤ 5 / 8 ≤ 1` holds using `|U'_{10}|`). -/
theorem cor_min_sign_and_set_counterexample :
    ∃ x : Fin 4 → ℝ,
      let G := SignedOpinionNetwork.completeRepulsive (Fin 4)
      (∀ k : Fin 4, k ≠ 0 → x 0 < x k) ∧
      x 1 - x 0 < 1 ∧
      (∀ k : Fin 4, k ≠ 0 → x k - x 0 < 1 → x 1 ≤ x k) ∧
      (commonUpperRep G 1 x 0 1).card = 0 ∧
      (uniqueUpperRep G 1 x 0 1).card = 1 ∧
      (uniqueUpperRep G 1 x 1 0).card = 2 ∧
      repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 = -(5 / 8) ∧
      repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 < 0 ∧
      repulsiveStep G 1 x 1 - repulsiveStep G 1 x 0 = 5 / 8 ∧
      repulsiveStep G 1 x 1 - repulsiveStep G 1 x 0 <
        (2 : ℝ) * 1 /
          (2 + ((commonUpperRep G 1 x 0 1).card : ℝ) +
            ((uniqueUpperRep G 1 x 0 1).card : ℝ)) ∧
      (2 : ℝ) * 1 /
          (2 + ((commonUpperRep G 1 x 0 1).card : ℝ) +
            ((uniqueUpperRep G 1 x 1 0).card : ℝ)) ≤
        repulsiveStep G 1 x 1 - repulsiveStep G 1 x 0 := by
  let G := SignedOpinionNetwork.completeRepulsive (Fin 4)
  let x : Fin 4 → ℝ := ![0, 1 / 2, 1, 1]
  have hlow : ∀ k : Fin 4, k ≠ 0 → x 0 < x k := fun k hk ↦ by
    fin_cases k <;> first | exact absurd rfl hk | norm_num [x]
  have hsec : ∀ k : Fin 4, k ≠ 0 → x k - x 0 < 1 → x 1 ≤ x k := fun k hk hklt ↦ by
    fin_cases k
    · exact absurd rfl hk
    · norm_num [x]
    · norm_num [x] at hklt
    · norm_num [x] at hklt
  have hP0 : posNeighbors G 1 x 0 = {0} :=
    posNeighbors_completeRepulsive (by norm_num) x 0
  have hP1 : posNeighbors G 1 x 1 = {1} :=
    posNeighbors_completeRepulsive (by norm_num) x 1
  have hU0 : upperRepNeighbors G 1 x 0 = {1} := by
    ext k; rw [mem_upperRepNeighbors_completeRepulsive_iff]
    fin_cases k <;> simp [x]; norm_num
  have hU1 : upperRepNeighbors G 1 x 1 = {2, 3} := by
    ext k; rw [mem_upperRepNeighbors_completeRepulsive_iff]
    fin_cases k <;> simp [x] <;> norm_num
  have hL0 : lowerRepNeighbors G 1 x 0 = ∅ := by
    ext k; rw [mem_lowerRepNeighbors_completeRepulsive_iff]
    fin_cases k <;> simp [x]
  have hL1 : lowerRepNeighbors G 1 x 1 = {0} := by
    ext k; rw [mem_lowerRepNeighbors_completeRepulsive_iff]
    fin_cases k <;> simp [x] <;> norm_num
  have hU01 : commonUpperRep G 1 x 0 1 = ∅ := by
    rw [commonUpperRep_def, hU0, hU1]; decide
  have hU'01 : uniqueUpperRep G 1 x 0 1 = {1} := by
    rw [uniqueUpperRep_def, commonUpperRep_def, hU0, hU1]; decide
  have hU'10 : uniqueUpperRep G 1 x 1 0 = {2, 3} := by
    rw [uniqueUpperRep_def, commonUpperRep_comm, commonUpperRep_def, hU0, hU1]; decide
  have hcU01 : (commonUpperRep G 1 x 0 1).card = 0 := by rw [hU01, Finset.card_empty]
  have hcU'01 : (uniqueUpperRep G 1 x 0 1).card = 1 := by rw [hU'01, Finset.card_singleton]
  have hcU'10 : (uniqueUpperRep G 1 x 1 0).card = 2 := by
    rw [hU'10, Finset.card_pair (by decide)]
  have hs0 : repulsiveStep G 1 x 0 = -(1 / 4) := by
    rw [repulsiveStep_eq_average G (by norm_num) x 0, hP0, hU0, hL0]
    norm_num [x]
  have hs1 : repulsiveStep G 1 x 1 = 3 / 8 := by
    rw [repulsiveStep_eq_average G (by norm_num) x 1, hP1, hU1, hL1,
      Finset.sum_pair (by decide), Finset.card_pair (by decide)]
    norm_num [x]
  have hsub01 : repulsiveStep G 1 x 0 - repulsiveStep G 1 x 1 = -(5 / 8) := by linarith
  have hsub10 : repulsiveStep G 1 x 1 - repulsiveStep G 1 x 0 = 5 / 8 := by linarith
  have hlt_wrong : repulsiveStep G 1 x 1 - repulsiveStep G 1 x 0 <
      (2 : ℝ) * 1 /
        (2 + ((commonUpperRep G 1 x 0 1).card : ℝ) +
          ((uniqueUpperRep G 1 x 0 1).card : ℝ)) := by
    rw [hcU01, hcU'01, hsub10]; norm_num
  have hle_right : (2 : ℝ) * 1 /
        (2 + ((commonUpperRep G 1 x 0 1).card : ℝ) +
          ((uniqueUpperRep G 1 x 1 0).card : ℝ)) ≤
      repulsiveStep G 1 x 1 - repulsiveStep G 1 x 0 := by
    rw [hcU01, hcU'10, hsub10]; norm_num
  exact ⟨x, hlow, by norm_num [x], hsec, hcU01, hcU'01, hcU'10,
    hsub01, by linarith, hsub10, hlt_wrong, hle_right⟩

/-! ### 4. Tied-opinion counterexample to `lemma:gapwidth` -/

/-- Counterexample to `lemma:gapwidth` (`ex_article.tex`, lines 372–378) on the complete repulsive
`Fin 3` network (`c = 1`, `x = ![0, 0, 1/2]`): `x 2 > x 0`, `x 2 - x 0 < 1`, and no vertex lies
strictly between `x 0` and `x 2`, yet index tie-breaking between `0` and `1` produces
`|x_2(1) - x_0(1)| = 4 / 3 > 1`. -/
theorem lemma_gapwidth_tie_counterexample :
    ∃ x : Fin 3 → ℝ,
      (SignedOpinionNetwork.completeRepulsive (Fin 3)).repulsive.Adj 2 0 ∧
      x 0 < x 2 ∧
      x 2 - x 0 < 1 ∧
      (¬∃ k : Fin 3, x k < x 2 ∧ x 0 < x k) ∧
      |repulsiveStep (SignedOpinionNetwork.completeRepulsive (Fin 3)) 1 x 2 -
        repulsiveStep (SignedOpinionNetwork.completeRepulsive (Fin 3)) 1 x 0| = 4 / 3 ∧
      (1 : ℝ) < |repulsiveStep (SignedOpinionNetwork.completeRepulsive (Fin 3)) 1 x 2 -
        repulsiveStep (SignedOpinionNetwork.completeRepulsive (Fin 3)) 1 x 0| := by
  let G := SignedOpinionNetwork.completeRepulsive (Fin 3)
  let x : Fin 3 → ℝ := ![0, 0, 1 / 2]
  have hno : ¬∃ k : Fin 3, x k < x 2 ∧ x 0 < x k := by
    rintro ⟨k, hlt1, hlt2⟩; fin_cases k <;> norm_num [x] at *
  have hs0 : repulsiveStep G 1 x 0 = -(1 / 2) := by
    have hsf01 : scaledForce G 1 x 0 1 = 1 :=
      scaledForce_eq_of_repulsive_eq_lt (by simp [G]) (by norm_num [x]) (by decide)
    have hsf02 : scaledForce G 1 x 0 2 = 1 / 2 := by
      rw [scaledForce_eq_of_repulsive_lt (by simp [G]) (by norm_num [x])]; norm_num [x]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [scaledForce_self, hsf01, hsf02]
    simp [G, x]; norm_num
  have hs2 : repulsiveStep G 1 x 2 = 5 / 6 := by
    have hsf20 : scaledForce G 1 x 2 0 = -(1 / 2) := by
      rw [scaledForce_eq_of_repulsive_gt (by simp [G]) (by norm_num [x])]; norm_num [x]
    have hsf21 : scaledForce G 1 x 2 1 = -(1 / 2) := by
      rw [scaledForce_eq_of_repulsive_gt (by simp [G]) (by norm_num [x])]; norm_num [x]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [scaledForce_self, hsf20, hsf21]
    simp [G, x]; norm_num
  have habs : |repulsiveStep G 1 x 2 - repulsiveStep G 1 x 0| = 4 / 3 := by
    rw [hs2, hs0]; norm_num
  exact ⟨x, by simp, by norm_num [x], by norm_num [x], hno, habs, by linarith⟩

/-! ### 5. Counterexamples to the conjectured mixed-graph span bound -/

/-- Disconnected counterexample to the conjectured mixed-graph span bound (`ex_article.tex`,
lines 453–458) on `Fin 3` (`attractive = ⊥`, single repulsive edge `1 ~ 2`, `m = 1, m_r = 1`,
`c = 1`, `x₀ = ![9/10, 0, 0]`): all initial pairs lie within `1`, the trajectory stabilizes at
`t = 1` at `xT = ![9/10, -1/2, 1/2]`, and `opinionSpan xT = 7 / 5 > 1` (exceeding
`max (opinionSpan x₀) (m * c) = 1`). -/
theorem mixed_span_bound_disconnected_counterexample :
    ∃ (G : SignedOpinionNetwork (Fin 3)) (x₀ xT : Fin 3 → ℝ),
      G.attractive = ⊥ ∧
      (∀ u v : Fin 3, G.repulsive.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∧
      (∀ u v : Fin 3, |x₀ u - x₀ v| < 1) ∧
      (∀ t : ℕ, 1 ≤ t → repulsiveTrajectory G 1 x₀ t = xT) ∧
      Filter.Tendsto (repulsiveTrajectory G 1 x₀) Filter.atTop (𝓝 xT) ∧
      opinionSpan xT = 7 / 5 ∧
      max (opinionSpan x₀) ((1 : ℝ) * 1) < opinionSpan xT := by
  let r : Fin 3 → Fin 3 → Bool := fun u v ↦ (u == 1 && v == 2) || (u == 2 && v == 1)
  let G : SignedOpinionNetwork (Fin 3) := ⟨⊥, boolGraph r, disjoint_bot_left⟩
  let x₀ : Fin 3 → ℝ := ![9 / 10, 0, 0]
  let xT : Fin 3 → ℝ := ![9 / 10, -(1 / 2), 1 / 2]
  have hr : ∀ u v : Fin 3, G.repulsive.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [G, boolGraph_adj, r]
  have hinit : ∀ u v : Fin 3, |x₀ u - x₀ v| < 1 := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> norm_num [x₀]
  have ha01 : G.adjEntry 0 1 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [hr]⟩
  have ha02 : G.adjEntry 0 2 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [hr]⟩
  have ha10 : G.adjEntry 1 0 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [hr]⟩
  have ha20 : G.adjEntry 2 0 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [G], by simp [hr]⟩
  have ha12 : G.adjEntry 1 2 = -1 :=
    G.adjEntry_of_repulsive_adj ((hr 1 2).mpr (Or.inl ⟨rfl, rfl⟩))
  have ha21 : G.adjEntry 2 1 = -1 :=
    G.adjEntry_of_repulsive_adj ((hr 2 1).mpr (Or.inr ⟨rfl, rfl⟩))
  have hs0 : repulsiveStep G 1 x₀ 0 = xT 0 := by
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [ha01, ha02, x₀, xT]
  have hs1 : repulsiveStep G 1 x₀ 1 = xT 1 := by
    have hsf12 : scaledForce G 1 x₀ 1 2 = 1 :=
      scaledForce_eq_of_repulsive_eq_lt ((hr 1 2).mpr (Or.inl ⟨rfl, rfl⟩))
        (by norm_num [x₀]) (by decide)
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [ha10, G.adjEntry_self, ha12, scaledForce_self, hsf12]; norm_num [x₀, xT]
  have hs2 : repulsiveStep G 1 x₀ 2 = xT 2 := by
    have hsf21 : scaledForce G 1 x₀ 2 1 = -1 :=
      scaledForce_eq_of_repulsive_eq_gt ((hr 2 1).mpr (Or.inr ⟨rfl, rfl⟩))
        (by norm_num [x₀]) (by decide)
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [ha20, ha21, G.adjEntry_self, scaledForce_self, hsf21]; norm_num [x₀, xT]
  have hstep0 : repulsiveStep G 1 x₀ = xT := by ext i; fin_cases i <;> assumption
  have hfix : repulsiveStep G 1 xT = xT := by
    ext i; refine repulsiveStep_eq_self_of_forall fun j hji ↦ ?_
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hji | exact Or.inl ha01 | exact Or.inl ha02 |
        exact Or.inl ha10 | exact Or.inl ha20 | exact Or.inr (by norm_num [xT])
  have ⟨hstab, htend⟩ := stabilizes_at_one_tendsto hstep0 hfix
  have hspan0 : opinionSpan x₀ = 9 / 10 :=
    (opinionSpan_eq_sub_of_bounds x₀ (9 / 10) 0 ⟨0, by norm_num [x₀]⟩
      (fun i ↦ by fin_cases i <;> norm_num [x₀]) ⟨1, by norm_num [x₀]⟩
      (fun i ↦ by fin_cases i <;> norm_num [x₀])).trans (by norm_num)
  have hspanT : opinionSpan xT = 7 / 5 :=
    (opinionSpan_eq_sub_of_bounds xT (9 / 10) (-(1 / 2)) ⟨0, by norm_num [xT]⟩
      (fun i ↦ by fin_cases i <;> norm_num [xT]) ⟨1, by norm_num [xT]⟩
      (fun i ↦ by fin_cases i <;> norm_num [xT])).trans (by norm_num)
  exact ⟨G, x₀, xT, rfl, hr, hinit, hstab, htend, hspanT, by rw [hspan0, hspanT]; norm_num⟩

/-- Connected mixed-graph counterexample to the conjectured span bound (`ex_article.tex`,
lines 453–458) on `Fin 3` with attractive edge `0 ~ 1` and repulsive edge `0 ~ 2` (`m = 2,
m_r = 1`, `c = 1`, `x₀ = ![1/10, 19/10, 1/5]`): `opinionSpan x₀ = 9 / 5 < 2`, the trajectory
stabilizes at `t = 1` at `xT = ![-7/20, 19/10, 13/20]`, and
`opinionSpan xT = 9 / 4 > 2 = max (opinionSpan x₀) (m * c)`. -/
theorem mixed_span_bound_connected_counterexample :
    ∃ (G : SignedOpinionNetwork (Fin 3)) (x₀ xT : Fin 3 → ℝ),
      (G.attractive ⊔ G.repulsive).Connected ∧
      (∀ u v : Fin 3, G.attractive.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
      (∀ u v : Fin 3, G.repulsive.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∧
      opinionSpan x₀ = 9 / 5 ∧
      opinionSpan x₀ < 2 ∧
      (∀ t : ℕ, 1 ≤ t → repulsiveTrajectory G 1 x₀ t = xT) ∧
      Filter.Tendsto (repulsiveTrajectory G 1 x₀) Filter.atTop (𝓝 xT) ∧
      opinionSpan xT = 9 / 4 ∧
      max (opinionSpan x₀) ((2 : ℝ) * 1) < opinionSpan xT := by
  let ra : Fin 3 → Fin 3 → Bool := fun u v ↦ (u == 0 && v == 1) || (u == 1 && v == 0)
  let rr : Fin 3 → Fin 3 → Bool := fun u v ↦ (u == 0 && v == 2) || (u == 2 && v == 0)
  have hdisj : Disjoint (boolGraph ra) (boolGraph rr) := by
    rw [SimpleGraph.disjoint_left]; intro u v h1 h2
    fin_cases u <;> fin_cases v <;> simp_all [boolGraph_adj, ra, rr]
  let G : SignedOpinionNetwork (Fin 3) := ⟨boolGraph ra, boolGraph rr, hdisj⟩
  let x₀ : Fin 3 → ℝ := ![1 / 10, 19 / 10, 1 / 5]
  let xT : Fin 3 → ℝ := ![-(7 / 20), 19 / 10, 13 / 20]
  have ha : ∀ u v : Fin 3, G.attractive.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [G, boolGraph_adj, ra]
  have hr : ∀ u v : Fin 3, G.repulsive.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [G, boolGraph_adj, rr]
  have hconn : (G.attractive ⊔ G.repulsive).Connected := fin3_connected_of_adj_zero
    (Or.inl ((ha 0 1).mpr (Or.inl ⟨rfl, rfl⟩))) (Or.inr ((hr 0 2).mpr (Or.inl ⟨rfl, rfl⟩)))
  have ha01 : G.adjEntry 0 1 = 1 :=
    G.adjEntry_of_attractive_adj ((ha 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
  have ha10 : G.adjEntry 1 0 = 1 :=
    G.adjEntry_of_attractive_adj ((ha 1 0).mpr (Or.inr ⟨rfl, rfl⟩))
  have ha02 : G.adjEntry 0 2 = -1 :=
    G.adjEntry_of_repulsive_adj ((hr 0 2).mpr (Or.inl ⟨rfl, rfl⟩))
  have ha20 : G.adjEntry 2 0 = -1 :=
    G.adjEntry_of_repulsive_adj ((hr 2 0).mpr (Or.inr ⟨rfl, rfl⟩))
  have ha12 : G.adjEntry 1 2 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [ha], by simp [hr]⟩
  have ha21 : G.adjEntry 2 1 = 0 :=
    G.adjEntry_eq_zero_iff.mpr ⟨by decide, by simp [ha], by simp [hr]⟩
  have hs0 : repulsiveStep G 1 x₀ 0 = xT 0 := by
    have hsf02 : scaledForce G 1 x₀ 0 2 = 9 / 10 := by
      rw [scaledForce_eq_of_repulsive_lt ((hr 0 2).mpr (Or.inl ⟨rfl, rfl⟩)) (by norm_num [x₀])]
      norm_num [x₀]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [G.adjEntry_self, ha01, ha02, scaledForce_self, hsf02]; norm_num [x₀, xT]
  have hs1 : repulsiveStep G 1 x₀ 1 = xT 1 := by
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [ha10, G.adjEntry_self, ha12, scaledForce_self]; norm_num [x₀, xT]
  have hs2 : repulsiveStep G 1 x₀ 2 = xT 2 := by
    have hsf20 : scaledForce G 1 x₀ 2 0 = -(9 / 10) := by
      rw [scaledForce_eq_of_repulsive_gt ((hr 2 0).mpr (Or.inr ⟨rfl, rfl⟩)) (by norm_num [x₀])]
      norm_num [x₀]
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [ha20, ha21, G.adjEntry_self, scaledForce_self, hsf20]; norm_num [x₀, xT]
  have hstep0 : repulsiveStep G 1 x₀ = xT := by ext i; fin_cases i <;> assumption
  have hfix : repulsiveStep G 1 xT = xT := by
    ext i; refine repulsiveStep_eq_self_of_forall fun j hji ↦ ?_
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hji | exact Or.inl ha12 | exact Or.inl ha21 |
        exact Or.inr (by norm_num [xT])
  have ⟨hstab, htend⟩ := stabilizes_at_one_tendsto hstep0 hfix
  have hspan0 : opinionSpan x₀ = 9 / 5 :=
    (opinionSpan_eq_sub_of_bounds x₀ (19 / 10) (1 / 10) ⟨1, by norm_num [x₀]⟩
      (fun i ↦ by fin_cases i <;> norm_num [x₀]) ⟨0, by norm_num [x₀]⟩
      (fun i ↦ by fin_cases i <;> norm_num [x₀])).trans (by norm_num)
  have hspanT : opinionSpan xT = 9 / 4 :=
    (opinionSpan_eq_sub_of_bounds xT (19 / 10) (-(7 / 20)) ⟨1, by norm_num [xT]⟩
      (fun i ↦ by fin_cases i <;> norm_num [xT]) ⟨0, by norm_num [xT]⟩
      (fun i ↦ by fin_cases i <;> norm_num [xT])).trans (by norm_num)
  exact ⟨G, x₀, xT, hconn, ha, hr, hspan0, by linarith, hstab, htend, hspanT,
    by rw [hspan0, hspanT]; norm_num⟩

/-! ### 6. Out-group spread normalization denominator typo (`ex_article.tex`, line 627) -/

/-- Literal transcription of the out-group spread display (`ex_article.tex`, line 627), which
typesets the inner normalization denominator as `|K| - |k_i|`
(`(Fintype.card K : ℝ) - (groupNodes κ k).card`) instead of `|V| - |k_i|`. -/
noncomputable def outGroupSpreadLiteralTypo {V K : Type*} [Fintype V] [Fintype K]
    (κ : V → K) (x : V → ℝ) : ℝ := by
  classical
  exact (1 / (Fintype.card K : ℝ)) *
    ∑ k : K, (1 / ((groupNodes κ k).card : ℝ)) *
      ∑ j ∈ groupNodes κ k,
        (1 / ((Fintype.card K : ℝ) - ((groupNodes κ k).card : ℝ))) *
          ∑ l ∈ Finset.univ \ groupNodes κ k, |x j - x l|

/-- Explicit formula for `outGroupSpreadLiteralTypo` under any `DecidableEq V` instance. -/
theorem outGroupSpreadLiteralTypo_def {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (κ : V → K) (x : V → ℝ) :
    outGroupSpreadLiteralTypo κ x =
      (1 / (Fintype.card K : ℝ)) *
        ∑ k : K, (1 / ((groupNodes κ k).card : ℝ)) *
          ∑ j ∈ groupNodes κ k,
            (1 / ((Fintype.card K : ℝ) - ((groupNodes κ k).card : ℝ))) *
              ∑ l ∈ Finset.univ \ groupNodes κ k, |x j - x l| := by
  unfold outGroupSpreadLiteralTypo
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp

/-- On `Fin 4 → Fin 2` with two equal-sized communities (`|K| = |k_i| = 2`) and opinions
`![0, 0, 1, 1]`, the literal denominator `|K| - |k_i|` vanishes (`0`), making
`outGroupSpreadLiteralTypo κ x = 0` whereas `outGroupSpread κ x = 1`. -/
theorem outGroupSpreadLiteralTypo_fin4_eq_zero :
    let κ : Fin 4 → Fin 2 := fun v ↦ if v.val < 2 then 0 else 1
    let x : Fin 4 → ℝ := ![0, 0, 1, 1]
    Function.Surjective κ ∧
      outGroupSpreadLiteralTypo κ x = 0 ∧
      outGroupSpread κ x = 1 := by
  intro κ x
  have hsurj : Function.Surjective κ := fun k ↦ by
    fin_cases k; exacts [⟨0, by decide⟩, ⟨2, by decide⟩]
  have hg0 : groupNodes κ 0 = {0, 1} := by ext v; fin_cases v <;> simp [κ]
  have hg1 : groupNodes κ 1 = {2, 3} := by ext v; fin_cases v <;> simp [κ]
  have hs0 : (Finset.univ : Finset (Fin 4)) \ groupNodes κ 0 = {2, 3} := by
    ext v; fin_cases v <;> simp [κ]
  have hs1 : (Finset.univ : Finset (Fin 4)) \ groupNodes κ 1 = {0, 1} := by
    ext v; fin_cases v <;> simp [κ]
  have hlit : outGroupSpreadLiteralTypo κ x = 0 := by
    rw [outGroupSpreadLiteralTypo_def, Fintype.card_fin, Fin.sum_univ_two, hs0, hs1, hg0, hg1]
    norm_num [x]
  have hout : outGroupSpread κ x = 1 := by
    rw [outGroupSpread_def, Fintype.card_fin, Fin.sum_univ_two, hs0, hs1, hg0, hg1]
    norm_num [x]
  exact ⟨hsurj, hlit, hout⟩

/-- On `Fin 6 → Fin 2` with two communities of size `3` (`|K| = 2`, `|k_i| = 3`) and separated
group opinions `0` and `1`, the literal denominator `|K| - |k_i| = -1` produces the negative value
`outGroupSpreadLiteralTypo κ x = -3 < 0`, whereas `outGroupSpread κ x = 1`. -/
theorem outGroupSpreadLiteralTypo_fin6_lt_zero :
    let κ : Fin 6 → Fin 2 := fun v ↦ if v.val < 3 then 0 else 1
    let x : Fin 6 → ℝ := fun v ↦ if v.val < 3 then 0 else 1
    Function.Surjective κ ∧
      outGroupSpreadLiteralTypo κ x = -3 ∧
      outGroupSpreadLiteralTypo κ x < 0 ∧
      outGroupSpread κ x = 1 := by
  intro κ x
  have hsurj : Function.Surjective κ := fun k ↦ by
    fin_cases k; exacts [⟨0, by decide⟩, ⟨3, by decide⟩]
  have hg0 : groupNodes κ 0 = {0, 1, 2} := by ext v; fin_cases v <;> simp [κ]
  have hg1 : groupNodes κ 1 = {3, 4, 5} := by ext v; fin_cases v <;> simp [κ]
  have hs0 : (Finset.univ : Finset (Fin 6)) \ groupNodes κ 0 = {3, 4, 5} := by
    ext v; fin_cases v <;> simp [κ]
  have hs1 : (Finset.univ : Finset (Fin 6)) \ groupNodes κ 1 = {0, 1, 2} := by
    ext v; fin_cases v <;> simp [κ]
  have hlit : outGroupSpreadLiteralTypo κ x = -3 := by
    rw [outGroupSpreadLiteralTypo_def, Fintype.card_fin, Fin.sum_univ_two, hs0, hs1, hg0, hg1]
    norm_num [x]
  have hout : outGroupSpread κ x = 1 := by
    rw [outGroupSpread_def, Fintype.card_fin, Fin.sum_univ_two, hs0, hs1, hg0, hg1]
    norm_num [x]
  exact ⟨hsurj, hlit, by linarith, hout⟩

end Papers.arxiv_2301_02210
