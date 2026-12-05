module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Khojastehnia, Ioannis Lambadaris,
   Ramy H Gohary, Sergey Loyka, "Optimal Power Assignment for MIMO Channels Under Joint Total
   and Per-Group Power Constraints", arXiv:2305.01106 (v1), https://arxiv.org/abs/2305.01106v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01106.FixedOrthogonal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dual Water-Level Equations, Bounds, Errata Counterexamples, and Fixed Benchmark

This module formalizes Propositions 1 and 2 (both KKT necessity from Appendix B and existence/
uniqueness), Section III source-errata counterexamples (zero-target KKT dual variable in
Proposition 2 and cross-group gain monotonicity), and the Section V capacity comparison bounds and
9-antenna fixed orthogonal benchmark from Khojastehnia, Lambadaris, Gohary, and Loyka
(`arXiv:2305.01106v1`), under standard Lean axioms.

## Main declarations

- **Dual Water-Level Equations & Bounds (Section III & Appendix B)**:
  `AntennaGroupPartition.groupWaterfillSum`, `AntennaGroupPartition.groupTargetPower`,
  `AntennaGroupPartition.totalTargetPower`, `AntennaGroupPartition.maxGroupGain`,
  `prop1_prop2_of_kkt`, `existsUnique_groupWaterfillLevel`, `existsUnique_inactiveTPC_groupDual`,
  `exists_activeTPC_totalDual`, `eq_of_totalTargetPower_eq_of_unsat`,
  `activeTPC_groupDual_of_target_eq_zero`, `existsUnique_activeTPC_groupDual_of_pos`,
  `exists_kkt_dual_fixedOrthogonal`, `exists_kkt_of_isMaxOn_fixedOrthogonalObj`.
- **Section III Source-Errata Counterexamples (`README.md#formalization-notes`)**:
  `prop2_zero_target_kkt_counterexample`, `mono_gain_cross_group_counterexample`.
- **Section V Fixed Orthogonal Comparison Bounds & Example 1**:
  `fixedOrthogonalObj_le_min_tpc_pgpc`, `fixedMimoRate_le_min_tpc_pgpc`,
  `feasiblePowerSet_eq_pgpcPowerSet_of_sum_le`, `isMaxOn_feasiblePowerSet_of_tpc_le_groupPower`,
  `ex1ChannelGains`, `ex1Partition`, `ex1_exists_optimal_allocation`.

## Source correspondence

- Section III Propositions 1–2 and Appendix B
  (`\label{eq.lambda_j >0-1}`–`\label{eq.sum_I(j)p_i.lambda_j}`):
  `prop1_prop2_of_kkt`, `existsUnique_inactiveTPC_groupDual`, `exists_activeTPC_totalDual`,
  `activeTPC_groupDual_of_target_eq_zero`, `existsUnique_activeTPC_groupDual_of_pos`,
  `exists_kkt_dual_fixedOrthogonal`.
- Section V:
  `fixedOrthogonalObj_le_min_tpc_pgpc`, `ex1ChannelGains`, `ex1Partition`,
  `ex1_exists_optimal_allocation`.

## Formalization Notes

See `README.md#formalization-notes` for Proposition 2 zero-target KKT dual variable
(`prop2_zero_target_kkt_counterexample`) and post-Theorem 1 cross-group gain monotonicity
(`mono_gain_cross_group_counterexample`).
-/

public section

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2305_01106

/-! ### Section III & Appendix B: Dual Water-Level Functions and KKT Necessity -/

namespace AntennaGroupPartition

variable {m s : ℕ} (cfg : AntennaGroupPartition m s)

/-- Group water-filling sum $\sum_{i \in I(j)} (\alpha^{-1} - g_i^{-1})_+$ for group $j$. -/
noncomputable def groupWaterfillSum (g : Fin m → ℝ) (j : Fin s) (α : ℝ) : ℝ :=
  ∑ i ∈ cfg.groups j, max 0 (α⁻¹ - (g i)⁻¹)

theorem groupWaterfillSum_def (g : Fin m → ℝ) (j : Fin s) (α : ℝ) :
    cfg.groupWaterfillSum g j α = ∑ i ∈ cfg.groups j, max 0 (α⁻¹ - (g i)⁻¹) := by rfl

theorem groupWaterfillSum_eq_waterLevelTotal (g : Fin m → ℝ) (j : Fin s) (α : ℝ) :
    cfg.groupWaterfillSum g j α =
      Optimization.waterLevelTotal (fun _ : Fin m ↦ (1 : ℝ)) g (cfg.groups j) α := by
  simp [groupWaterfillSum_def, Optimization.waterLevelTotal_def, one_div]

theorem groupWaterfillSum_nonneg (g : Fin m → ℝ) (j : Fin s) (α : ℝ) :
    0 ≤ cfg.groupWaterfillSum g j α := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

/-- The sum of `fixedOrthogonalOPA` over group $I(j)$ equals `groupWaterfillSum` at water level
$\mu + \lambda_j$. -/
theorem sum_groups_fixedOrthogonalOPA (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (j : Fin s) :
    (∑ i ∈ cfg.groups j, fixedOrthogonalOPA cfg g μ lam i) =
      cfg.groupWaterfillSum g j (μ + lam j) := by
  rw [groupWaterfillSum_def]
  exact Finset.sum_congr rfl fun i hi ↦ fixedOrthogonalOPA_of_mem cfg g μ lam hi

/-- Active-TPC group target power $\min\{P_j, \sum_{i \in I(j)} (\mu^{-1} - g_i^{-1})_+\}$. -/
noncomputable def groupTargetPower (g : Fin m → ℝ) (j : Fin s) (μ : ℝ) : ℝ :=
  min (cfg.groupPower j) (cfg.groupWaterfillSum g j μ)

theorem groupTargetPower_def (g : Fin m → ℝ) (j : Fin s) (μ : ℝ) :
    cfg.groupTargetPower g j μ = min (cfg.groupPower j) (cfg.groupWaterfillSum g j μ) := by rfl

theorem groupTargetPower_nonneg (g : Fin m → ℝ) (j : Fin s) (μ : ℝ) :
    0 ≤ cfg.groupTargetPower g j μ :=
  le_min (cfg.groupPower_pos j).le (cfg.groupWaterfillSum_nonneg g j μ)

theorem groupTargetPower_le_groupPower (g : Fin m → ℝ) (j : Fin s) (μ : ℝ) :
    cfg.groupTargetPower g j μ ≤ cfg.groupPower j := min_le_left _ _

theorem groupTargetPower_le_groupWaterfillSum (g : Fin m → ℝ) (j : Fin s) (μ : ℝ) :
    cfg.groupTargetPower g j μ ≤ cfg.groupWaterfillSum g j μ := min_le_right _ _

theorem groupWaterfillSum_eq_zero_of_groupTargetPower_eq_zero {g : Fin m → ℝ}
    {j : Fin s} {μ : ℝ} (h : cfg.groupTargetPower g j μ = 0) :
    cfg.groupWaterfillSum g j μ = 0 := by
  rcases min_le_iff.mp (h.le : min (cfg.groupPower j) (cfg.groupWaterfillSum g j μ) ≤ 0) with
    hP | hwf
  · linarith [cfg.groupPower_pos j]
  · exact le_antisymm hwf (cfg.groupWaterfillSum_nonneg g j μ)

/-- Total target power $\sum_{j=1}^s \min\{P_j, \sum_{i \in I(j)} (\mu^{-1} - g_i^{-1})_+\}$. -/
noncomputable def totalTargetPower (g : Fin m → ℝ) (μ : ℝ) : ℝ :=
  ∑ j : Fin s, cfg.groupTargetPower g j μ

theorem totalTargetPower_def (g : Fin m → ℝ) (μ : ℝ) :
    cfg.totalTargetPower g μ = ∑ j : Fin s, cfg.groupTargetPower g j μ := by rfl

/-- Maximum channel gain $\max_{i \in I(j)} g_i$ within antenna group $j$. -/
def maxGroupGain (g : Fin m → ℝ) (j : Fin s) : ℝ :=
  (cfg.groups j).sup' (cfg.groups_nonempty j) g

theorem maxGroupGain_def (g : Fin m → ℝ) (j : Fin s) :
    cfg.maxGroupGain g j = (cfg.groups j).sup' (cfg.groups_nonempty j) g := by rfl

theorem le_maxGroupGain (g : Fin m → ℝ) {j : Fin s} {i : Fin m} (hi : i ∈ cfg.groups j) :
    g i ≤ cfg.maxGroupGain g j := Finset.le_sup' g hi

theorem maxGroupGain_pos {g : Fin m → ℝ} (hg : ∀ i : Fin m, 0 < g i) (j : Fin s) :
    0 < cfg.maxGroupGain g j := by
  obtain ⟨i, hi⟩ := cfg.groups_nonempty j
  exact lt_of_lt_of_le (hg i) (cfg.le_maxGroupGain g hi)

theorem groupWaterfillSum_eq_zero_of_maxGroupGain_le {g : Fin m → ℝ}
    (hg : ∀ i : Fin m, 0 < g i) (j : Fin s) {α : ℝ} (hα : cfg.maxGroupGain g j ≤ α) :
    cfg.groupWaterfillSum g j α = 0 := by
  rw [groupWaterfillSum_def]
  exact Finset.sum_eq_zero fun i hi ↦
    max_eq_left (sub_nonpos.mpr (inv_anti₀ (hg i) ((cfg.le_maxGroupGain g hi).trans hα)))

theorem lt_maxGroupGain_of_groupWaterfillSum_pos {g : Fin m → ℝ}
    (hg : ∀ i : Fin m, 0 < g i) (j : Fin s) {α : ℝ} (hpos : 0 < cfg.groupWaterfillSum g j α) :
    α < cfg.maxGroupGain g j := by
  by_contra hge; push Not at hge
  linarith [cfg.groupWaterfillSum_eq_zero_of_maxGroupGain_le hg j hge]

theorem groupWaterfillSum_anti {g : Fin m → ℝ} (j : Fin s) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    cfg.groupWaterfillSum g j α₂ ≤ cfg.groupWaterfillSum g j α₁ := by
  rw [groupWaterfillSum_def, groupWaterfillSum_def]
  exact Finset.sum_le_sum fun i _ ↦ max_le_max_left 0 (sub_le_sub_right (inv_anti₀ hα₁ hle) _)

theorem groupWaterfillSum_strictAnti_of_pos {g : Fin m → ℝ} (j : Fin s) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hlt : α₁ < α₂) (hpos : 0 < cfg.groupWaterfillSum g j α₂) :
    cfg.groupWaterfillSum g j α₂ < cfg.groupWaterfillSum g j α₁ := by
  have hex : ∃ i ∈ cfg.groups j, 0 < max 0 (α₂⁻¹ - (g i)⁻¹) := by
    by_contra hno; push Not at hno
    linarith [show cfg.groupWaterfillSum g j α₂ ≤ 0 from Finset.sum_nonpos hno]
  obtain ⟨i₀, hi₀, hi₀_pos⟩ := hex
  have hi₀_sub : 0 < α₂⁻¹ - (g i₀)⁻¹ := by
    rcases le_total 0 (α₂⁻¹ - (g i₀)⁻¹) with hle | hge
    · rwa [max_eq_right hle] at hi₀_pos
    · rw [max_eq_left hge] at hi₀_pos; exact absurd hi₀_pos (lt_irrefl 0)
  have hi₀_lt : max 0 (α₂⁻¹ - (g i₀)⁻¹) < max 0 (α₁⁻¹ - (g i₀)⁻¹) := by
    rw [max_eq_right hi₀_sub.le]
    exact lt_of_lt_of_le (sub_lt_sub_right (inv_strictAnti₀ hα₁ hlt) _) (le_max_right _ _)
  rw [groupWaterfillSum_def, groupWaterfillSum_def]
  exact Finset.sum_lt_sum
    (fun i _ ↦ max_le_max_left 0 (sub_le_sub_right (inv_anti₀ hα₁ hlt.le) _)) ⟨i₀, hi₀, hi₀_lt⟩

end AntennaGroupPartition

/-- **Appendix B KKT Necessity (Propositions 1 & 2, necessary direction)**:
for ANY primal-dual KKT tuple $(p, \mu, \lambda, \eta)$ satisfying `IsFixedOrthogonalKKT` with
$g_i > 0$:
1. Every $\mu \ge 0$ satisfies $\mu \le \max_i g_i$ (when $m > 0$) and every $\lambda_j$ satisfies
   $0 \le \lambda_j \le \max_{i \in I(j)} g_i$.
2. If $\sum_{j=1}^s P_j < P_T$ (strictly inactive TPC), then $\mu = 0$ and
   $\sum_{i \in I(j)} (\lambda_j^{-1} - g_i^{-1})_+ = P_j$ for all $j$.
3. If $P_T < \sum_{j=1}^s P_j$ (active TPC), then $\mu > 0$, $\mu$ satisfies `\eqref{eq.mu.find}`,
   every $\lambda_j$ satisfies `\eqref{eq.lambda_j.find}`, and whenever
   $\min\{P_j, \sum_{i \in I(j)} (\mu^{-1} - g_i^{-1})_+\} = 0$, KKT complementary slackness forces
   $\lambda_j = 0$. -/
theorem prop1_prop2_of_kkt {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hg : ∀ i : Fin m, 0 < g i) :
    (0 ≤ μ ∧ ∀ hm_ne : (Finset.univ : Finset (Fin m)).Nonempty, μ ≤ Finset.univ.sup' hm_ne g) ∧
    (∀ j : Fin s, 0 ≤ lam j ∧ lam j ≤ cfg.maxGroupGain g j) ∧
    ((∑ j : Fin s, cfg.groupPower j) < cfg.totalPower →
      μ = 0 ∧ ∀ j : Fin s, 0 < lam j ∧ cfg.groupWaterfillSum g j (lam j) = cfg.groupPower j) ∧
    (cfg.totalPower < (∑ j : Fin s, cfg.groupPower j) →
      0 < μ ∧ cfg.totalTargetPower g μ = cfg.totalPower ∧
        (∀ j : Fin s, cfg.groupWaterfillSum g j (μ + lam j) = cfg.groupTargetPower g j μ) ∧
        (∀ j : Fin s, cfg.groupTargetPower g j μ = 0 → lam j = 0)) := by
  have hp_eq := eq_fixedOrthogonalOPA_of_kkt hkkt hg
  have hraw := (isFixedOrthogonalKKT_iff ..).mp hkkt
  have hp_feas := cfg.mem_feasiblePowerSet_iff.mp hraw.2.2.2
  have hμ_nn : 0 ≤ μ := hraw.2.2.1.1
  have hlam_nn : ∀ j : Fin s, 0 ≤ lam j := hraw.2.2.1.2.1
  have hgrp_sum : ∀ j : Fin s, (∑ i ∈ cfg.groups j, p i) = cfg.groupWaterfillSum g j (μ + lam j) :=
    fun j ↦ by rw [hp_eq, cfg.sum_groups_fixedOrthogonalOPA]
  have hlam_le : ∀ j : Fin s, lam j ≤ cfg.maxGroupGain g j := by
    intro j
    rcases eq_or_lt_of_le (hlam_nn j) with h0 | hpos
    · exact h0 ▸ (cfg.maxGroupGain_pos hg j).le
    · have hsum_eq : (∑ i ∈ cfg.groups j, p i) = cfg.groupPower j := by
        have hcs := hraw.2.1.2.1 j
        linarith [(mul_eq_zero.mp hcs).resolve_left hpos.ne']
      have hwf_pos : 0 < cfg.groupWaterfillSum g j (μ + lam j) := by
        rw [← hgrp_sum j, hsum_eq]; exact cfg.groupPower_pos j
      have hlt := cfg.lt_maxGroupGain_of_groupWaterfillSum_pos hg j hwf_pos
      linarith
  have hμ_le : ∀ hm_ne : (Finset.univ : Finset (Fin m)).Nonempty,
      μ ≤ Finset.univ.sup' hm_ne g := by
    intro hm_ne
    rcases eq_or_lt_of_le hμ_nn with h0 | hμ_pos
    · obtain ⟨i₀, hi₀⟩ := hm_ne
      exact h0 ▸ (lt_of_lt_of_le (hg i₀) (Finset.le_sup' g hi₀)).le
    · have htot_eq : (∑ i : Fin m, p i) = cfg.totalPower := by
        linarith [(mul_eq_zero.mp hraw.2.1.1).resolve_left hμ_pos.ne']
      have hex : ∃ i : Fin m, 0 < p i := by
        by_contra hno; push Not at hno
        have hle0 : (∑ i : Fin m, p i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ hno i
        linarith [cfg.totalPower_pos]
      obtain ⟨i₀, hi₀_pos⟩ := hex
      let j₀ := cfg.groupOf i₀
      have hwf_pos : 0 < cfg.groupWaterfillSum g j₀ (μ + lam j₀) := by
        rw [← hgrp_sum j₀]
        exact lt_of_lt_of_le hi₀_pos
          (Finset.single_le_sum (fun i _ ↦ hp_feas.1 i) (cfg.mem_groups_groupOf i₀))
      have hlt := cfg.lt_maxGroupGain_of_groupWaterfillSum_pos hg j₀ hwf_pos
      have hmax_le : cfg.maxGroupGain g j₀ ≤ Finset.univ.sup' hm_ne g :=
        Finset.sup'_le (cfg.groups_nonempty j₀) g fun i _ ↦ Finset.le_sup' g (Finset.mem_univ i)
      linarith [hlam_nn j₀]
  refine ⟨⟨hμ_nn, hμ_le⟩, fun j ↦ ⟨hlam_nn j, hlam_le j⟩, ?_, ?_⟩
  · intro hlt
    have hsum_lt : (∑ i : Fin m, p i) < cfg.totalPower := by
      rw [← cfg.sum_biUnion_groups p]
      exact (Finset.sum_le_sum fun j _ ↦ hp_feas.2.2 j).trans_lt hlt
    have hμ0 : μ = 0 := (mul_eq_zero.mp hraw.2.1.1).resolve_right (sub_ne_zero.mpr hsum_lt.ne)
    refine ⟨hμ0, fun j ↦ ?_⟩
    have hlam_pos : 0 < lam j := by
      have hpos := mu_add_lam_pos_of_kkt hkkt hg j
      linarith
    have hsum_eq : (∑ i ∈ cfg.groups j, p i) = cfg.groupPower j := by
      linarith [(mul_eq_zero.mp (hraw.2.1.2.1 j)).resolve_left hlam_pos.ne']
    refine ⟨hlam_pos, ?_⟩
    simpa [hμ0] using (hgrp_sum j).symm.trans hsum_eq
  · intro hact
    have hμ_pos : 0 < μ := by
      rcases eq_or_lt_of_le hμ_nn with h0 | hpos
      · exfalso
        have hlam_pos : ∀ j : Fin s, 0 < lam j := fun j ↦ by
          have := mu_add_lam_pos_of_kkt hkkt hg j; linarith
        have hgrp_eq : ∀ j : Fin s, (∑ i ∈ cfg.groups j, p i) = cfg.groupPower j := fun j ↦ by
          linarith [(mul_eq_zero.mp (hraw.2.1.2.1 j)).resolve_left (hlam_pos j).ne']
        have htot : (∑ i : Fin m, p i) = ∑ j : Fin s, cfg.groupPower j := by
          rw [← cfg.sum_biUnion_groups p]; exact Finset.sum_congr rfl fun j _ ↦ hgrp_eq j
        linarith [hp_feas.2.1]
      · exact hpos
    have htot_eq : (∑ i : Fin m, p i) = cfg.totalPower := by
      linarith [(mul_eq_zero.mp hraw.2.1.1).resolve_left hμ_pos.ne']
    have hgrp_tar : ∀ j : Fin s,
        cfg.groupWaterfillSum g j (μ + lam j) = cfg.groupTargetPower g j μ := by
      intro j
      rw [AntennaGroupPartition.groupTargetPower_def]
      rcases eq_or_lt_of_le (hlam_nn j) with h0 | hpos
      · have hwf_le : cfg.groupWaterfillSum g j μ ≤ cfg.groupPower j := by
          have := hp_feas.2.2 j; rwa [hgrp_sum j, ← h0, add_zero] at this
        rw [← h0, add_zero, min_eq_right hwf_le]
      · have hsum_eq : cfg.groupWaterfillSum g j (μ + lam j) = cfg.groupPower j := by
          rw [← hgrp_sum j]
          linarith [(mul_eq_zero.mp (hraw.2.1.2.1 j)).resolve_left hpos.ne']
        have hle : cfg.groupWaterfillSum g j (μ + lam j) ≤ cfg.groupWaterfillSum g j μ :=
          cfg.groupWaterfillSum_anti j hμ_pos (by linarith)
        rw [hsum_eq, min_eq_left (hsum_eq ▸ hle)]
    have htot_tar : cfg.totalTargetPower g μ = cfg.totalPower := by
      rw [AntennaGroupPartition.totalTargetPower_def, ← htot_eq, ← cfg.sum_biUnion_groups p]
      exact Finset.sum_congr rfl fun j _ ↦ ((hgrp_tar j).symm.trans (hgrp_sum j).symm)
    refine ⟨hμ_pos, htot_tar, hgrp_tar, fun j htar0 ↦ ?_⟩
    have hsum0 : (∑ i ∈ cfg.groups j, p i) = 0 := by rw [hgrp_sum j, hgrp_tar j, htar0]
    have hne : (∑ i ∈ cfg.groups j, p i) - cfg.groupPower j ≠ 0 := by
      linarith [cfg.groupPower_pos j]
    exact (mul_eq_zero.mp (hraw.2.1.2.1 j)).resolve_right hne

/-! ### Existence, Uniqueness, and Dual Variable Determination -/

private lemma continuousOn_groupWaterfillSum {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (j : Fin s) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (cfg.groupWaterfillSum g j) (Icc a b) := by
  refine continuousOn_finsetSum (cfg.groups j) fun i _ ↦
    (continuous_const.max continuous_id).comp_continuousOn ?_
  exact (continuousOn_id.inv₀ fun x (hx : x ∈ Icc a b) ↦
    (lt_of_lt_of_le ha hx.1).ne').sub continuousOn_const

/-- For any group $j$ and any positive target budget $P > 0$ with $g_i > 0$, there exists a unique
water level $\alpha > 0$ such that `cfg.groupWaterfillSum g j α = P`. -/
theorem existsUnique_groupWaterfillLevel {m s : ℕ} (cfg : AntennaGroupPartition m s)
    {g : Fin m → ℝ} (hg : ∀ i : Fin m, 0 < g i) (j : Fin s) {P : ℝ} (hP : 0 < P) :
    ∃! α : ℝ, 0 < α ∧ cfg.groupWaterfillSum g j α = P := by
  simpa [cfg.groupWaterfillSum_eq_waterLevelTotal] using
    Optimization.existsUnique_waterLevel (cfg.groups_nonempty j)
      (fun _ _ ↦ one_pos) (fun i _ ↦ hg i) hP

/-- **Proposition 1 & Proposition 2 (Inactive TPC Regime, $\sum_{j=1}^s P_j \le P_T$)**:
setting $\mu = 0$, for every group $j$ there exists a unique $\lambda_j > 0$ satisfying
$\sum_{i \in I(j)} (\lambda_j^{-1} - g_i^{-1})_+ = P_j$, and $0 \le \lambda_j \le
\max_{i \in I(j)} g_i$. -/
theorem existsUnique_inactiveTPC_groupDual {m s : ℕ} (cfg : AntennaGroupPartition m s)
    {g : Fin m → ℝ} (hg : ∀ i : Fin m, 0 < g i) (j : Fin s) :
    (∃! lam_j : ℝ, 0 < lam_j ∧ cfg.groupWaterfillSum g j lam_j = cfg.groupPower j) ∧
      ∀ lam_j : ℝ, 0 < lam_j → cfg.groupWaterfillSum g j lam_j = cfg.groupPower j →
        0 ≤ lam_j ∧ lam_j ≤ cfg.maxGroupGain g j := by
  refine ⟨existsUnique_groupWaterfillLevel cfg hg j (cfg.groupPower_pos j),
    fun lam_j hlam_pos hlam_eq ↦ ⟨hlam_pos.le, ?_⟩⟩
  exact (cfg.lt_maxGroupGain_of_groupWaterfillSum_pos hg j
    (hlam_eq.symm ▸ cfg.groupPower_pos j)).le

/-- **Proposition 1 & Proposition 2 (Active TPC Regime, $P_T < \sum_{j=1}^s P_j$ — Total Power
Multiplier $\mu$)**: there exists $\mu > 0$ satisfying
$\sum_{j=1}^s \min\{P_j, \sum_{i \in I(j)} (\mu^{-1} - g_i^{-1})_+\} = P_T$ and
$0 \le \mu \le \max_i g_i$. -/
theorem exists_activeTPC_totalDual {m s : ℕ} (cfg : AntennaGroupPartition m s)
    {g : Fin m → ℝ} (hg : ∀ i : Fin m, 0 < g i)
    (hactive : cfg.totalPower < ∑ j : Fin s, cfg.groupPower j) :
    ∃ h_univ_m : (Finset.univ : Finset (Fin m)).Nonempty,
      ∃ μ : ℝ, 0 < μ ∧ μ ≤ Finset.univ.sup' h_univ_m g ∧
        cfg.totalTargetPower g μ = cfg.totalPower := by
  have hs_ne : (Finset.univ : Finset (Fin s)).Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsum0 : (∑ j : Fin s, cfg.groupPower j) = 0 := by simp [hne]
    linarith [cfg.totalPower_pos]
  obtain ⟨i₀, _⟩ := cfg.groups_nonempty hs_ne.choose
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  refine ⟨hm_ne, ?_⟩
  let μ_max : ℝ := Finset.univ.sup' hm_ne g
  have hμ_max_pos : 0 < μ_max := lt_of_lt_of_le (hg i₀) (Finset.le_sup' g (Finset.mem_univ i₀))
  have htot_max : cfg.totalTargetPower g μ_max = 0 := by
    rw [AntennaGroupPartition.totalTargetPower_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmax_le : cfg.maxGroupGain g j ≤ μ_max :=
      Finset.sup'_le (cfg.groups_nonempty j) g fun i _ ↦ Finset.le_sup' g (Finset.mem_univ i)
    rw [AntennaGroupPartition.groupTargetPower_def,
      cfg.groupWaterfillSum_eq_zero_of_maxGroupGain_le hg j hmax_le,
      min_eq_right (cfg.groupPower_pos j).le]
  let α : Fin s → ℝ := fun j ↦
    (existsUnique_groupWaterfillLevel cfg hg j (cfg.groupPower_pos j)).choose
  have hα_spec : ∀ j : Fin s, 0 < α j ∧ cfg.groupWaterfillSum g j (α j) = cfg.groupPower j :=
    fun j ↦ (existsUnique_groupWaterfillLevel cfg hg j (cfg.groupPower_pos j)).choose_spec.1
  let μ_min : ℝ := min μ_max (Finset.univ.inf' hs_ne α)
  have hμ_min_pos : 0 < μ_min :=
    lt_min hμ_max_pos ((Finset.lt_inf'_iff hs_ne).mpr fun j _ ↦ (hα_spec j).1)
  have htot_min : cfg.totalTargetPower g μ_min = ∑ j : Fin s, cfg.groupPower j := by
    rw [AntennaGroupPartition.totalTargetPower_def]
    refine Finset.sum_congr rfl fun j _ ↦ min_eq_left ?_
    rw [← (hα_spec j).2]
    exact cfg.groupWaterfillSum_anti j hμ_min_pos
      ((min_le_right _ _).trans (Finset.inf'_le α (Finset.mem_univ j)))
  have hcont : ContinuousOn (cfg.totalTargetPower g) (Icc μ_min μ_max) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.inf (continuousOn_groupWaterfillSum cfg g j hμ_min_pos)
  have hmem_Icc : cfg.totalPower ∈
      Icc (cfg.totalTargetPower g μ_max) (cfg.totalTargetPower g μ_min) :=
    ⟨by linarith [cfg.totalPower_pos, htot_max], by linarith [hactive, htot_min]⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc' (min_le_left _ _) hcont hmem_Icc
  exact ⟨μ, lt_of_lt_of_le hμ_min_pos hμ_mem.1, hμ_mem.2, hμ_eq⟩

/-- **Uniqueness of the Active-TPC Total Power Multiplier $\mu$** whenever at least one group is
strictly active and unsaturated at $\mu$. -/
theorem eq_of_totalTargetPower_eq_of_unsat {m s : ℕ} (cfg : AntennaGroupPartition m s)
    {g : Fin m → ℝ} {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ')
    (heq : cfg.totalTargetPower g μ' = cfg.totalTargetPower g μ)
    {j₀ : Fin s} (hpos : 0 < cfg.groupWaterfillSum g j₀ μ)
    (hlt_P : cfg.groupWaterfillSum g j₀ μ < cfg.groupPower j₀) : μ' = μ := by
  have heq' : (∑ j : Fin s, cfg.groupTargetPower g j μ') =
      ∑ j : Fin s, cfg.groupTargetPower g j μ := heq
  rcases lt_trichotomy μ' μ with hlt | rfl | hgt
  · have hterm_le : ∀ j : Fin s, cfg.groupTargetPower g j μ ≤ cfg.groupTargetPower g j μ' :=
      fun j ↦ min_le_min_left (cfg.groupPower j) (cfg.groupWaterfillSum_anti j hμ' hlt.le)
    have hj₀_lt : cfg.groupTargetPower g j₀ μ < cfg.groupTargetPower g j₀ μ' := by
      rw [AntennaGroupPartition.groupTargetPower_def, min_eq_right hlt_P.le,
        AntennaGroupPartition.groupTargetPower_def]
      exact lt_min hlt_P (cfg.groupWaterfillSum_strictAnti_of_pos j₀ hμ' hlt hpos)
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨j₀, Finset.mem_univ j₀, hj₀_lt⟩
    linarith
  · rfl
  · have hterm_le : ∀ j : Fin s, cfg.groupTargetPower g j μ' ≤ cfg.groupTargetPower g j μ :=
      fun j ↦ min_le_min_left (cfg.groupPower j) (cfg.groupWaterfillSum_anti j hμ hgt.le)
    have hj₀_lt : cfg.groupTargetPower g j₀ μ' < cfg.groupTargetPower g j₀ μ := by
      have hμ_eq : cfg.groupTargetPower g j₀ μ = cfg.groupWaterfillSum g j₀ μ :=
        min_eq_right hlt_P.le
      rw [hμ_eq]
      rcases lt_or_eq_of_le (cfg.groupWaterfillSum_nonneg g j₀ μ') with hpos' | hzero'
      · exact (cfg.groupTargetPower_le_groupWaterfillSum g j₀ μ').trans_lt
          (cfg.groupWaterfillSum_strictAnti_of_pos j₀ hμ hgt hpos')
      · have h0 : cfg.groupTargetPower g j₀ μ' = 0 := by
          rw [AntennaGroupPartition.groupTargetPower_def, ← hzero',
            min_eq_right (cfg.groupPower_pos j₀).le]
        linarith
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨j₀, Finset.mem_univ j₀, hj₀_lt⟩
    linarith

/-- **Proposition 2 Zero-Target Case (Bisection Equation)**: if
$\min\{P_j, \sum_{i \in I(j)} (\mu^{-1} - g_i^{-1})_+\} = 0$, then both $\lambda_j = \max_i g_i$
and the KKT-valid multiplier $\lambda_j = 0$ satisfy the group water-level equation
`\eqref{eq.lambda_j.find}` and allocate zero power on group $I(j)$. -/
theorem activeTPC_groupDual_of_target_eq_zero {m s : ℕ} (cfg : AntennaGroupPartition m s)
    {g : Fin m → ℝ} (hg : ∀ i : Fin m, 0 < g i)
    (hm_ne : (Finset.univ : Finset (Fin m)).Nonempty) {μ : ℝ} (hμ : 0 < μ) {j : Fin s}
    (htarget : cfg.groupTargetPower g j μ = 0) :
    let lam_max := Finset.univ.sup' hm_ne g
    cfg.groupWaterfillSum g j (μ + lam_max) = cfg.groupTargetPower g j μ ∧
      cfg.groupWaterfillSum g j (μ + 0) = cfg.groupTargetPower g j μ ∧
      ∀ i ∈ cfg.groups j, max 0 ((μ + lam_max)⁻¹ - (g i)⁻¹) = 0 := by
  intro lam_max
  have hwf0 := cfg.groupWaterfillSum_eq_zero_of_groupTargetPower_eq_zero htarget
  have hmax_le : cfg.maxGroupGain g j ≤ μ + lam_max := by
    have h1 : cfg.maxGroupGain g j ≤ lam_max :=
      Finset.sup'_le (cfg.groups_nonempty j) g fun i _ ↦ Finset.le_sup' g (Finset.mem_univ i)
    linarith
  have hsum_max := cfg.groupWaterfillSum_eq_zero_of_maxGroupGain_le hg j hmax_le
  refine ⟨by rw [hsum_max, htarget], by rw [add_zero, hwf0, htarget], fun i hi ↦ ?_⟩
  exact max_eq_left (sub_nonpos.mpr (inv_anti₀ (hg i) ((cfg.le_maxGroupGain g hi).trans hmax_le)))

/-- **Proposition 1 & Proposition 2 Positive-Target Case**: for $\mu > 0$ and
`0 < cfg.groupTargetPower g j μ`, there exists a unique $\lambda_j \ge 0$ satisfying the group
water-level equation, with $0 \le \lambda_j \le \max_{i \in I(j)} g_i$ and complementary
slackness. -/
theorem existsUnique_activeTPC_groupDual_of_pos {m s : ℕ} (cfg : AntennaGroupPartition m s)
    {g : Fin m → ℝ} (hg : ∀ i : Fin m, 0 < g i) {μ : ℝ} (hμ : 0 < μ) {j : Fin s}
    (htarget : 0 < cfg.groupTargetPower g j μ) :
    (∃! lam_j : ℝ, 0 ≤ lam_j ∧
      cfg.groupWaterfillSum g j (μ + lam_j) = cfg.groupTargetPower g j μ) ∧
    ∀ lam_j : ℝ, 0 ≤ lam_j →
      cfg.groupWaterfillSum g j (μ + lam_j) = cfg.groupTargetPower g j μ →
      lam_j ≤ cfg.maxGroupGain g j ∧
        lam_j * (cfg.groupWaterfillSum g j (μ + lam_j) - cfg.groupPower j) = 0 := by
  obtain ⟨α, ⟨hα_pos, hα_eq⟩, hα_uniq⟩ := existsUnique_groupWaterfillLevel cfg hg j htarget
  have hμ_le_α : μ ≤ α := by
    by_contra hlt; push Not at hlt
    have hlt_sum := cfg.groupWaterfillSum_strictAnti_of_pos j hα_pos hlt
      (lt_of_lt_of_le htarget (cfg.groupTargetPower_le_groupWaterfillSum g j μ))
    linarith [hα_eq ▸ cfg.groupTargetPower_le_groupWaterfillSum g j μ]
  have hex : ∃! lam_j : ℝ, 0 ≤ lam_j ∧
      cfg.groupWaterfillSum g j (μ + lam_j) = cfg.groupTargetPower g j μ := by
    refine ⟨α - μ, ⟨sub_nonneg.mpr hμ_le_α, by rw [add_sub_cancel, hα_eq]⟩,
      fun lam_j ⟨hlam_nn, hlam_eq⟩ ↦ ?_⟩
    linarith [hα_uniq (μ + lam_j) ⟨by linarith, hlam_eq⟩]
  refine ⟨hex, fun lam_j hlam_nn hlam_eq ↦ ⟨?_, ?_⟩⟩
  · linarith [cfg.lt_maxGroupGain_of_groupWaterfillSum_pos hg j (hlam_eq.symm ▸ htarget)]
  · rcases le_or_gt (cfg.groupWaterfillSum g j μ) (cfg.groupPower j) with hle | hgt
    · have hlam0 : lam_j = 0 :=
        hex.unique ⟨hlam_nn, hlam_eq⟩
          ⟨le_rfl, by rw [add_zero, AntennaGroupPartition.groupTargetPower_def, min_eq_right hle]⟩
      rw [hlam0, zero_mul]
    · rw [hlam_eq, AntennaGroupPartition.groupTargetPower_def, min_eq_left hgt.le,
        sub_self, mul_zero]

/-- **Master KKT Dual Existence Theorem (Theorem 1 + Proposition 1 + Proposition 2 + Appendix B)**:
for any antenna group partition `cfg` and any strictly positive channel gains $g_i > 0$, there
exist dual variables $\mu \ge 0$, $\lambda : \mathrm{Fin}\,s \to \mathbb{R}$, and
$\eta : \mathrm{Fin}\,m \to \mathbb{R}$ satisfying all Proposition 1 equations, Proposition 2 dual
bounds ($0 \le \mu \le \max_i g_i$ and $0 \le \lambda_j \le \max_{i \in I(j)} g_i$), and
`IsFixedOrthogonalKKT` for $p^* = \mathrm{fixedOrthogonalOPA}(g, \mu, \lambda)$. -/
theorem exists_kkt_dual_fixedOrthogonal {m s : ℕ} (cfg : AntennaGroupPartition m s)
    {g : Fin m → ℝ} (hg : ∀ i : Fin m, 0 < g i) :
    ∃ (μ : ℝ) (lam : Fin s → ℝ) (η : Fin m → ℝ),
      (0 ≤ μ ∧ ∀ hm_ne : (Finset.univ : Finset (Fin m)).Nonempty,
        μ ≤ Finset.univ.sup' hm_ne g) ∧
      (∀ j : Fin s, 0 ≤ lam j ∧ lam j ≤ cfg.maxGroupGain g j) ∧
      ((∑ j : Fin s, cfg.groupPower j) ≤ cfg.totalPower →
        μ = 0 ∧ ∀ j : Fin s, cfg.groupWaterfillSum g j (lam j) = cfg.groupPower j) ∧
      (cfg.totalPower < (∑ j : Fin s, cfg.groupPower j) →
        0 < μ ∧ cfg.totalTargetPower g μ = cfg.totalPower ∧
          ∀ j : Fin s, cfg.groupWaterfillSum g j (μ + lam j) = cfg.groupTargetPower g j μ) ∧
      IsFixedOrthogonalKKT cfg g (fixedOrthogonalOPA cfg g μ lam) μ lam η ∧
      IsMaxOn (fixedOrthogonalObj g) cfg.feasiblePowerSet (fixedOrthogonalOPA cfg g μ lam) ∧
      IsMaxOn (fixedMimoRate (diagonal (fun i ↦ (g i : ℂ)))) cfg.feasibleCovSet
        (fixedOrthogonalOptimalCov cfg g μ lam) := by
  rcases le_or_gt (∑ j : Fin s, cfg.groupPower j) cfg.totalPower with hinact | hact
  · let lam : Fin s → ℝ := fun j ↦
      (existsUnique_groupWaterfillLevel cfg hg j (cfg.groupPower_pos j)).choose
    have hlam_spec : ∀ j : Fin s,
        0 < lam j ∧ cfg.groupWaterfillSum g j (lam j) = cfg.groupPower j :=
      fun j ↦ (existsUnique_groupWaterfillLevel cfg hg j (cfg.groupPower_pos j)).choose_spec.1
    have hlam_bound : ∀ j : Fin s, 0 ≤ lam j ∧ lam j ≤ cfg.maxGroupGain g j := fun j ↦
      (existsUnique_inactiveTPC_groupDual cfg hg j).2 (lam j) (hlam_spec j).1 (hlam_spec j).2
    let p := fixedOrthogonalOPA cfg g 0 lam
    have hgrp_sum : ∀ j : Fin s, (∑ i ∈ cfg.groups j, p i) = cfg.groupPower j := fun j ↦ by
      rw [cfg.sum_groups_fixedOrthogonalOPA, zero_add, (hlam_spec j).2]
    have htot_sum : (∑ i : Fin m, p i) = ∑ j : Fin s, cfg.groupPower j := by
      rw [← cfg.sum_biUnion_groups p]; exact Finset.sum_congr rfl fun j _ ↦ hgrp_sum j
    have hp_feas : p ∈ cfg.feasiblePowerSet :=
      cfg.mem_feasiblePowerSet_iff.mpr
        ⟨fixedOrthogonalOPA_nonneg cfg g 0 lam, htot_sum.symm ▸ hinact, fun j ↦ (hgrp_sum j).le⟩
    have hkkt : IsFixedOrthogonalKKT cfg g p 0 lam (fixedOrthogonalDualEta cfg g p 0 lam) :=
      isFixedOrthogonalKKT_fixedOrthogonalOPA hg le_rfl (fun j ↦ (hlam_bound j).1)
        (fun j ↦ by linarith [(hlam_spec j).1]) hp_feas (zero_mul _)
        (fun j ↦ by rw [hgrp_sum j, sub_self, mul_zero])
    refine ⟨0, lam, fixedOrthogonalDualEta cfg g p 0 lam,
      ⟨le_rfl, fun ⟨i₀, hi₀⟩ ↦ (lt_of_lt_of_le (hg i₀) (Finset.le_sup' g hi₀)).le⟩,
      hlam_bound,
      fun _ ↦ ⟨rfl, fun j ↦ (hlam_spec j).2⟩, fun hlt ↦ absurd hlt (not_lt_of_ge hinact),
      hkkt, isMaxOn_fixedOrthogonalObj_of_kkt hkkt hg, ?_⟩
    rw [fixedOrthogonalOptimalCov_def]
    exact (isMaxOn_fixedMimoRate_diagonal_of_kkt hkkt hg).2.2.1
  · obtain ⟨hm_ne, μ, hμ_pos, hμ_le, hμ_tot⟩ := exists_activeTPC_totalDual cfg hg hact
    let lam : Fin s → ℝ := fun j ↦
      if h : 0 < cfg.groupTargetPower g j μ then
        (existsUnique_activeTPC_groupDual_of_pos cfg hg hμ_pos h).1.choose
      else 0
    have hlam_prop : ∀ j : Fin s,
        0 ≤ lam j ∧ lam j ≤ cfg.maxGroupGain g j ∧
          cfg.groupWaterfillSum g j (μ + lam j) = cfg.groupTargetPower g j μ ∧
          lam j * (cfg.groupWaterfillSum g j (μ + lam j) - cfg.groupPower j) = 0 := by
      intro j; dsimp only [lam]; split_ifs with h
      · have hchoose :=
          (existsUnique_activeTPC_groupDual_of_pos cfg hg hμ_pos h).1.choose_spec.1
        have hmore :=
          (existsUnique_activeTPC_groupDual_of_pos cfg hg hμ_pos h).2 _ hchoose.1 hchoose.2
        exact ⟨hchoose.1, hmore.1, hchoose.2, hmore.2⟩
      · have htar0 : cfg.groupTargetPower g j μ = 0 :=
          le_antisymm (not_lt.mp h) (cfg.groupTargetPower_nonneg g j μ)
        have hwf0 := cfg.groupWaterfillSum_eq_zero_of_groupTargetPower_eq_zero htar0
        refine ⟨le_rfl, (cfg.maxGroupGain_pos hg j).le, ?_, zero_mul _⟩
        rw [add_zero, hwf0, htar0]
    let p := fixedOrthogonalOPA cfg g μ lam
    have hgrp_sum : ∀ j : Fin s, (∑ i ∈ cfg.groups j, p i) = cfg.groupTargetPower g j μ :=
      fun j ↦ by rw [cfg.sum_groups_fixedOrthogonalOPA, (hlam_prop j).2.2.1]
    have htot_sum : (∑ i : Fin m, p i) = cfg.totalPower := by
      rw [← cfg.sum_biUnion_groups p]
      exact (Finset.sum_congr rfl fun j _ ↦ hgrp_sum j).trans hμ_tot
    have hp_feas : p ∈ cfg.feasiblePowerSet :=
      cfg.mem_feasiblePowerSet_iff.mpr
        ⟨fixedOrthogonalOPA_nonneg cfg g μ lam, htot_sum.le,
          fun j ↦ (hgrp_sum j).symm ▸ cfg.groupTargetPower_le_groupPower g j μ⟩
    have hkkt : IsFixedOrthogonalKKT cfg g p μ lam (fixedOrthogonalDualEta cfg g p μ lam) :=
      isFixedOrthogonalKKT_fixedOrthogonalOPA hg hμ_pos.le (fun j ↦ (hlam_prop j).1)
        (fun j ↦ add_pos_of_pos_of_nonneg hμ_pos (hlam_prop j).1) hp_feas
        (by rw [htot_sum, sub_self, mul_zero])
        (fun j ↦ by rw [cfg.sum_groups_fixedOrthogonalOPA]; exact (hlam_prop j).2.2.2)
    refine ⟨μ, lam, fixedOrthogonalDualEta cfg g p μ lam,
      ⟨hμ_pos.le, fun _ ↦ hμ_le⟩,
      fun j ↦ ⟨(hlam_prop j).1, (hlam_prop j).2.1⟩,
      fun hle ↦ absurd hact (not_lt_of_ge hle),
      fun _ ↦ ⟨hμ_pos, hμ_tot, fun j ↦ (hlam_prop j).2.2.1⟩,
      hkkt, isMaxOn_fixedOrthogonalObj_of_kkt hkkt hg, ?_⟩
    rw [fixedOrthogonalOptimalCov_def]
    exact (isMaxOn_fixedMimoRate_diagonal_of_kkt hkkt hg).2.2.1

/-- **Primal-to-KKT Necessity (Slater / Appendix A)**: any global maximizer $p \in S_P$ of
`fixedOrthogonalObj g` satisfies `IsFixedOrthogonalKKT` for some dual multipliers $(\mu, \lambda,
\eta)$ and therefore has the closed form `fixedOrthogonalOPA cfg g μ lam`. -/
theorem exists_kkt_of_isMaxOn_fixedOrthogonalObj {m s : ℕ} (cfg : AntennaGroupPartition m s)
    {g p : Fin m → ℝ} (hg : ∀ i : Fin m, 0 < g i) (hp : p ∈ cfg.feasiblePowerSet)
    (hmax : IsMaxOn (fixedOrthogonalObj g) cfg.feasiblePowerSet p) :
    ∃ (μ : ℝ) (lam : Fin s → ℝ) (η : Fin m → ℝ),
      IsFixedOrthogonalKKT cfg g p μ lam η ∧ p = fixedOrthogonalOPA cfg g μ lam := by
  obtain ⟨μ, lam, η, _, _, _, _, hkkt, _, _⟩ := exists_kkt_dual_fixedOrthogonal cfg hg
  have hp_eq : p = fixedOrthogonalOPA cfg g μ lam :=
    eq_of_isMaxOn_fixedOrthogonalObj hkkt hg hp hmax
  exact ⟨μ, lam, η, hp_eq.symm ▸ hkkt, hp_eq⟩

/-! ### Section III Source-Errata Counterexamples (`README.md#formalization-notes`) -/

/-- **Counterexample to literal Proposition 2 zero-target KKT statement (`main.tex:228`)**:
on a genuine 2-antenna, 2-group partition with strictly positive gains $g = (10, 1)$,
$P_1 = P_2 = 10$, and $P_T = 1/2$, a KKT optimal solution exists, and for EVERY KKT tuple
$(p, \mu, \lambda, \eta)$ satisfying `\eqref{eq.KKT1}`–`\eqref{eq.KKT4}`:
1. Group 2 has zero target power $\min\{P_2, \sum_{i \in I(2)} (\mu^{-1} - g_i^{-1})_+\} = 0$.
2. KKT complementary slackness forces $\lambda_2 = 0$, whereas $\max_i g_i = 10 \ne 0$. -/
theorem prop2_zero_target_kkt_counterexample :
    ∃ (cfg : AntennaGroupPartition 2 2) (g : Fin 2 → ℝ)
      (hm_ne : (Finset.univ : Finset (Fin 2)).Nonempty),
      (∀ i : Fin 2, 0 < g i) ∧
      (∃ (p : Fin 2 → ℝ) (μ : ℝ) (lam : Fin 2 → ℝ) (η : Fin 2 → ℝ),
        IsFixedOrthogonalKKT cfg g p μ lam η) ∧
      ∀ (p : Fin 2 → ℝ) (μ : ℝ) (lam : Fin 2 → ℝ) (η : Fin 2 → ℝ),
        IsFixedOrthogonalKKT cfg g p μ lam η →
          cfg.groupTargetPower g 1 μ = 0 ∧
            lam 1 = 0 ∧
            lam 1 ≠ Finset.univ.sup' hm_ne g := by
  let cfg : AntennaGroupPartition 2 2 :=
    { groups := ![{0}, {1}]
      groupPower := ![10, 10]
      totalPower := 1 / 2
      groups_nonempty := fun j ↦ by fin_cases j <;> decide
      pairwise_disjoint := fun j₁ j₂ hne ↦ by
        fin_cases j₁ <;> fin_cases j₂ <;> first | contradiction | decide
      biUnion_groups := by decide
      groupPower_pos := fun j ↦ by fin_cases j <;> norm_num
      totalPower_pos := by norm_num }
  let g : Fin 2 → ℝ := ![10, 1]
  have hg : ∀ i : Fin 2, 0 < g i := fun i ↦ by fin_cases i <;> norm_num [g]
  have hm_ne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨μ₀, lam₀, η₀, _, _, _, _, hkkt₀, _, _⟩ := exists_kkt_dual_fixedOrthogonal cfg hg
  refine ⟨cfg, g, hm_ne, hg, ⟨fixedOrthogonalOPA cfg g μ₀ lam₀, μ₀, lam₀, η₀, hkkt₀⟩, ?_⟩
  intro p μ lam η hkkt
  have hact : cfg.totalPower < ∑ j : Fin 2, cfg.groupPower j := by
    rw [Fin.sum_univ_two]; norm_num [cfg]
  obtain ⟨_, _, _, hnec⟩ := prop1_prop2_of_kkt hkkt hg
  obtain ⟨hμ_pos, htot_eq, _, hzero⟩ := hnec hact
  have hμ_gt_one : 1 < μ := by
    by_contra hle; push Not at hle
    have h0_ge : (9 / 10 : ℝ) ≤ cfg.groupWaterfillSum g 0 μ := by
      rw [AntennaGroupPartition.groupWaterfillSum_def]
      have hgrp0 : cfg.groups 0 = {0} := rfl
      rw [hgrp0, Finset.sum_singleton]
      have hinv : (1 : ℝ) ≤ μ⁻¹ := one_le_inv₀ hμ_pos |>.mpr hle
      have hg0 : g 0 = 10 := rfl
      rw [hg0]
      exact le_trans (by linarith) (le_max_right 0 (μ⁻¹ - (10 : ℝ)⁻¹))
    have htar0 : (9 / 10 : ℝ) ≤ cfg.groupTargetPower g 0 μ := by
      rw [AntennaGroupPartition.groupTargetPower_def]
      exact le_min (by norm_num [cfg]) h0_ge
    have htot_ge : (9 / 10 : ℝ) ≤ cfg.totalTargetPower g μ := by
      rw [AntennaGroupPartition.totalTargetPower_def, Fin.sum_univ_two]
      linarith [cfg.groupTargetPower_nonneg g 1 μ]
    have htot_val : cfg.totalPower = 1 / 2 := rfl
    rw [htot_eq, htot_val] at htot_ge
    norm_num at htot_ge
  have hwf1 : cfg.groupWaterfillSum g 1 μ = 0 := by
    rw [AntennaGroupPartition.groupWaterfillSum_def]
    have hgrp1 : cfg.groups 1 = {1} := rfl
    rw [hgrp1, Finset.sum_singleton]
    have hg1 : g 1 = 1 := rfl
    rw [hg1, inv_one]
    have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ_gt_one
    exact max_eq_left (by linarith)
  have htar1 : cfg.groupTargetPower g 1 μ = 0 := by
    rw [AntennaGroupPartition.groupTargetPower_def, hwf1, min_eq_right (cfg.groupPower_pos 1).le]
  have hlam1 : lam 1 = 0 := hzero 1 htar1
  have hsup_ge : (10 : ℝ) ≤ Finset.univ.sup' hm_ne g :=
    Finset.le_sup' g (Finset.mem_univ (0 : Fin 2))
  exact ⟨htar1, hlam1, by linarith⟩

/-- **Counterexample to cross-group gain monotonicity (`main.tex:194`)**:
on a genuine 2-antenna, 2-group partition with $g = (10, 1)$, $P_1 = 1$, $P_2 = 10$, and
$P_T = 100$, antenna $0$ has strictly larger channel gain ($g_0 = 10 > 1 = g_1$) yet receives
strictly less optimal power ($p_0^* = 1 < 10 = p_1^*$). -/
theorem mono_gain_cross_group_counterexample :
    ∃ (cfg : AntennaGroupPartition 2 2) (g p : Fin 2 → ℝ),
      (∀ i : Fin 2, 0 < g i) ∧
      p ∈ cfg.feasiblePowerSet ∧
      IsMaxOn (fixedOrthogonalObj g) cfg.feasiblePowerSet p ∧
      g 1 < g 0 ∧ p 0 < p 1 := by
  let cfg : AntennaGroupPartition 2 2 :=
    { groups := ![{0}, {1}]
      groupPower := ![1, 10]
      totalPower := 100
      groups_nonempty := fun j ↦ by fin_cases j <;> decide
      pairwise_disjoint := fun j₁ j₂ hne ↦ by
        fin_cases j₁ <;> fin_cases j₂ <;> first | contradiction | decide
      biUnion_groups := by decide
      groupPower_pos := fun j ↦ by fin_cases j <;> norm_num
      totalPower_pos := by norm_num }
  let g : Fin 2 → ℝ := ![10, 1]
  have hg : ∀ i : Fin 2, 0 < g i := fun i ↦ by fin_cases i <;> norm_num [g]
  obtain ⟨μ, lam, η, _, _, hinact, _, hkkt, hmax, _⟩ := exists_kkt_dual_fixedOrthogonal cfg hg
  have hsum : (∑ j : Fin 2, cfg.groupPower j) ≤ cfg.totalPower := by
    rw [Fin.sum_univ_two]; norm_num [cfg]
  obtain ⟨hμ0, hwf⟩ := hinact hsum
  let p := fixedOrthogonalOPA cfg g μ lam
  have hp_mem : p ∈ cfg.feasiblePowerSet := ((isFixedOrthogonalKKT_iff ..).mp hkkt).2.2.2
  have hp0 : p 0 = 1 := by
    have h := cfg.sum_groups_fixedOrthogonalOPA g μ lam 0
    have hgrp0 : cfg.groups 0 = {0} := rfl
    rw [hgrp0, Finset.sum_singleton, hμ0, zero_add, hwf 0] at h
    simpa [p, hμ0, cfg] using h
  have hp1 : p 1 = 10 := by
    have h := cfg.sum_groups_fixedOrthogonalOPA g μ lam 1
    have hgrp1 : cfg.groups 1 = {1} := rfl
    rw [hgrp1, Finset.sum_singleton, hμ0, zero_add, hwf 1] at h
    simpa [p, hμ0, cfg] using h
  refine ⟨cfg, g, p, hg, hp_mem, hmax, by norm_num [g], by linarith⟩

/-! ### Section V: Capacity Comparison Bounds, SNR Tightness, and 9-Antenna Benchmark -/

/-- **Capacity Comparison Bound (Section V)**:
$C^* \le \min\{C_{\mathrm{TPC}}, C_{\mathrm{PGPC}}\}$. -/
theorem fixedOrthogonalObj_le_min_tpc_pgpc {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) {p q_TPC q_PGPC : Fin m → ℝ} (hp : p ∈ cfg.feasiblePowerSet)
    (hTPC : IsMaxOn (fixedOrthogonalObj g) cfg.tpcPowerSet q_TPC)
    (hPGPC : IsMaxOn (fixedOrthogonalObj g) cfg.pgpcPowerSet q_PGPC) :
    fixedOrthogonalObj g p ≤ min (fixedOrthogonalObj g q_TPC) (fixedOrthogonalObj g q_PGPC) :=
  le_min (hTPC (cfg.feasiblePowerSet_subset_tpcPowerSet hp))
    (hPGPC (cfg.feasiblePowerSet_subset_pgpcPowerSet hp))

/-- Matrix covariance formulation of $C^* \le \min\{C_{\mathrm{TPC}}, C_{\mathrm{PGPC}}\}$. -/
theorem fixedMimoRate_le_min_tpc_pgpc {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (W : Matrix (Fin m) (Fin m) ℂ) {R R_TPC R_PGPC : Matrix (Fin m) (Fin m) ℂ}
    (hR : R ∈ cfg.feasibleCovSet)
    (hTPC : IsMaxOn (fixedMimoRate W) cfg.tpcCovSet R_TPC)
    (hPGPC : IsMaxOn (fixedMimoRate W) cfg.pgpcCovSet R_PGPC) :
    fixedMimoRate W R ≤ min (fixedMimoRate W R_TPC) (fixedMimoRate W R_PGPC) :=
  le_min (hTPC (cfg.feasibleCovSet_subset_tpcCovSet hR))
    (hPGPC (cfg.feasibleCovSet_subset_pgpcCovSet hR))

/-- **High-SNR / Inactive-TPC Tightness (Section V)**: when $\sum_{j=1}^s P_j \le P_T$,
$S_P = \mathrm{pgpcPowerSet}$, so $C^* = C_{\mathrm{PGPC}}$. -/
theorem feasiblePowerSet_eq_pgpcPowerSet_of_sum_le {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (hsum : (∑ j : Fin s, cfg.groupPower j) ≤ cfg.totalPower) :
    cfg.feasiblePowerSet = cfg.pgpcPowerSet := by
  ext p
  refine ⟨fun hp ↦ cfg.feasiblePowerSet_subset_pgpcPowerSet hp, fun hp ↦ ?_⟩
  rw [cfg.mem_pgpcPowerSet_iff] at hp
  rw [cfg.mem_feasiblePowerSet_iff]
  refine ⟨hp.1, ?_, hp.2⟩
  rw [← cfg.sum_biUnion_groups p]
  exact (Finset.sum_le_sum fun j _ ↦ hp.2 j).trans hsum

/-- **Low-SNR / Dominant-TPC Tightness (Section V)**: if a TPC-only optimal power allocation
satisfies all per-group power constraints, it is globally optimal on $S_P$
($C^* = C_{\mathrm{TPC}}$). -/
theorem isMaxOn_feasiblePowerSet_of_tpc_le_groupPower {m s : ℕ}
    (cfg : AntennaGroupPartition m s) (g : Fin m → ℝ) {q_TPC : Fin m → ℝ}
    (hq_mem : q_TPC ∈ cfg.tpcPowerSet)
    (hq_max : IsMaxOn (fixedOrthogonalObj g) cfg.tpcPowerSet q_TPC)
    (hq_grp : ∀ j : Fin s, (∑ i ∈ cfg.groups j, q_TPC i) ≤ cfg.groupPower j) :
    q_TPC ∈ cfg.feasiblePowerSet ∧ IsMaxOn (fixedOrthogonalObj g) cfg.feasiblePowerSet q_TPC := by
  rw [cfg.mem_tpcPowerSet_iff] at hq_mem
  exact ⟨cfg.mem_feasiblePowerSet_iff.mpr ⟨hq_mem.1, hq_mem.2, hq_grp⟩,
    fun _ hp ↦ hq_max (cfg.feasiblePowerSet_subset_tpcPowerSet hp)⟩

/-- Concrete 9-antenna channel Gram diagonal gains
$\{g_i\} = \{1, 10, 3, 0.3, 0.4, 0.6, 0.9, 1, 1\}$ from Section V. -/
noncomputable def ex1ChannelGains : Fin 9 → ℝ :=
  ![1, 10, 3, 3 / 10, 4 / 10, 6 / 10, 9 / 10, 1, 1]

/-- Every channel gain in `ex1ChannelGains` is strictly positive. -/
theorem ex1ChannelGains_pos (i : Fin 9) : 0 < ex1ChannelGains i := by
  fin_cases i <;> norm_num [ex1ChannelGains]

/-- The 3 antenna groups $I(1) = \{0, 1, 2\}$, $I(2) = \{3, 4, 5, 6\}$, $I(3) = \{7, 8\}$ from
Section V. -/
def ex1Groups : Fin 3 → Finset (Fin 9) := ![{0, 1, 2}, {3, 4, 5, 6}, {7, 8}]

/-- Per-group power constraints $P_1 = 2$, $P_2 = 12$, $P_3 = 4$ from Section V. -/
def ex1GroupPower : Fin 3 → ℝ := ![2, 12, 4]

theorem ex1GroupPower_pos (j : Fin 3) : 0 < ex1GroupPower j := by
  fin_cases j <;> norm_num [ex1GroupPower]

/-- Concrete 9-antenna, 3-group `AntennaGroupPartition` from Section V parameterized by
$P_T > 0$. -/
def ex1Partition (P_T : ℝ) (hP_T : 0 < P_T) : AntennaGroupPartition 9 3 where
  groups := ex1Groups
  groupPower := ex1GroupPower
  totalPower := P_T
  groups_nonempty := by intro j; fin_cases j <;> decide
  pairwise_disjoint := by
    intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂ <;> first | contradiction | decide
  biUnion_groups := by decide
  groupPower_pos := ex1GroupPower_pos
  totalPower_pos := hP_T

/-- The sum of the per-group power constraints in `ex1Partition` is $P_1 + P_2 + P_3 = 18$. -/
@[simp]
theorem sum_ex1GroupPower (P_T : ℝ) (hP_T : 0 < P_T) :
    (∑ j : Fin 3, (ex1Partition P_T hP_T).groupPower j) = 18 := by
  rw [Fin.sum_univ_three]; norm_num [ex1Partition, ex1GroupPower]

/-- Concrete non-vacuity and existence of the optimal KKT power allocation and optimal diagonal
transmit covariance matrix on the 9-antenna, 3-group benchmark `ex1Partition` for all $P_T > 0$. -/
theorem ex1_exists_optimal_allocation (P_T : ℝ) (hP_T : 0 < P_T) :
    ∃ (μ : ℝ) (lam : Fin 3 → ℝ) (η : Fin 9 → ℝ),
      0 ≤ μ ∧
      (∀ j : Fin 3, 0 ≤ lam j ∧ lam j ≤ (ex1Partition P_T hP_T).maxGroupGain ex1ChannelGains j) ∧
      IsFixedOrthogonalKKT (ex1Partition P_T hP_T) ex1ChannelGains
        (fixedOrthogonalOPA (ex1Partition P_T hP_T) ex1ChannelGains μ lam) μ lam η ∧
      IsMaxOn (fixedOrthogonalObj ex1ChannelGains) (ex1Partition P_T hP_T).feasiblePowerSet
        (fixedOrthogonalOPA (ex1Partition P_T hP_T) ex1ChannelGains μ lam) ∧
      IsMaxOn (fixedMimoRate (diagonal (fun i ↦ (ex1ChannelGains i : ℂ))))
        (ex1Partition P_T hP_T).feasibleCovSet
        (fixedOrthogonalOptimalCov (ex1Partition P_T hP_T) ex1ChannelGains μ lam) := by
  obtain ⟨μ, lam, η, ⟨hμ, _⟩, hlam, _, _, hkkt, hmaxP, hmaxR⟩ :=
    exists_kkt_dual_fixedOrthogonal (ex1Partition P_T hP_T) ex1ChannelGains_pos
  exact ⟨μ, lam, η, hμ, hlam, hkkt, hmaxP, hmaxR⟩

end Papers.arxiv_2305_01106
