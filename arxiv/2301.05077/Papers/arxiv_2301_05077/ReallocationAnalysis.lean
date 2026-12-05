module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Filippi, Gianfranco Guastaroba,
   Lorenzo Peirano, and M. Grazia Speranza, "Incorporating time-dependent demand patterns in the
   optimal location of capacitated charging stations", arXiv:2301.05077 (v1),
   https://arxiv.org/abs/2301.05077v1. Original paper copyright (c) 2023 Carlo Filippi,
   Gianfranco Guastaroba, Lorenzo Peirano, and M. Grazia Speranza, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_05077.Reallocation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Stage Demand Reallocation Conservation, Feasibility, and Loss Bounds

This module proves demand conservation, `[0, d_i^t]` component bounds, partial multi-period
allocation feasibility, metric inequalities (`Reall% + Lost% ≤ 100`, `Lost% ≤ Max Lost%`), the
universal `100 * (1 - 1 / T)` upper bound on `Lost%`, and a concrete two-station,
two-charger-type reallocation witness showing strict improvement over greedy execution without
reallocation.

## Main declarations

- `reallocation_demand_conservation`, `reallocationDirectServed_mem_Icc`,
  `reallocatedDemand_mem_Icc`, `lostDemand_mem_Icc`: Node-period demand conservation and
  componentwise `[0, d_i^t]` bounds.
- `isMPPartialAllocation_reallocationPartialAlloc`, `servedMPDemand_reallocationPartialAlloc`,
  `unservedMPDemand_reallocationPartialAlloc`: Embedding of the three-stage reallocation
  procedure into `IsMPPartialAllocation` and exact served/unserved demand equalities.
- `maxLostPct_eq_sup_activePeriods`, `reallPct_nonneg`, `lostPct_nonneg`,
  `reallPct_add_lostPct_le_hundred`, `maxLostPct_mem_Icc`, `lostPct_le_maxLostPct`: Active-period
  `Max Lost%` formula and structural inequalities relating `Reall%`, `Lost%`, and `Max Lost%`.
- `lostPct_le_one_sub_inv`, `IsSPOptimal.lostPct_le_one_sub_inv`: Universal `100 * (1 - 1 / T)`
  worst-case upper bound for `Lost%` across every feasible and optimal `SP-CFL` deployment.
- `exists_spFeasible_reallocation_strictly_reduces_lost`: Concrete two-station, two-charger-type
  witness demonstrating Stage-2 and Stage-3 reallocation with `0 < reallPct` and strictly less
  unserved demand than greedy service without reallocation.

## Source correspondence

- Three-stage sequential demand reallocation conservation, `Reall%`, `Lost%`, and `Max Lost%`
  properties: `\label{sec:CompRes}` and `\label{t:solutions_1}` (Section 5.3, lines 935–939 and
  1046–1062) of `arXiv:2301.05077v1`.
- Universal `1 - 1 / T` upper bound applied to reallocated `SP-CFL` deployments:
  `\label{prp:errorbound}` (Section 4, lines 503–506) and Section 5.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

/-! ### Demand Conservation, Partial-Allocation Feasibility, and Metric Inequalities -/

section Analysis

variable {T nI nJ nK : ℕ}

private lemma periodVacInit_nonneg (R : Fin nK → ℕ) (sd : Fin nJ → Fin nJ → ℝ)
    (d : Fin T → Fin nI → ℝ) (y : Fin nJ → Fin nK → ℕ) (x : Fin nI → Fin nJ → Fin nK → ℝ)
    (t : Fin T) (j' : Fin nJ) (k' : Fin nK) : 0 ≤ periodVacInit R sd d y x t j' k' := by
  rw [periodVacInit_def]; exact le_max_left _ _

private lemma periodPoolAlloc_nonneg (R : Fin nK → ℕ) (sd : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx : ∀ i j k, 0 ≤ x i j k) (t : Fin T)
    (j' : Fin nJ) (k' : Fin nK) : 0 ≤ periodPoolAlloc R sd d y x t j' k' := by
  rw [periodPoolAlloc_def]; have hle := periodVacBefore_le_of_le sd (hd t) hx
    (periodVacInit_nonneg R sd d y x t) (Nat.zero_le nI) j' k'
  rw [periodVacBefore_zero] at hle; exact sub_nonneg.mpr hle

private lemma sum_activeWindow_periodPoolAlloc_eq_sub_vacEnd {R : Fin nK → ℕ} (hR : ∀ k, 0 < R k)
    (sd : Fin nJ → Fin nJ → ℝ) {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx : ∀ i j k, 0 ≤ x i j k)
    (t : Fin T) (j' : Fin nJ) (k' : Fin nK) :
    (∑ s ∈ activeWindow (R k') t, periodPoolAlloc R sd d y x s j' k') = (y j' k' : ℝ) -
      periodVacBefore sd (d t) x (periodVacInit R sd d y x t) nI j' k' := by
  suffices h : ∀ m (u : Fin T), u.val = m → (∑ s ∈ activeWindow (R k') u,
      periodPoolAlloc R sd d y x s j' k') = (y j' k' : ℝ) -
      periodVacBefore sd (d u) x (periodVacInit R sd d y x u) nI j' k' from h t.val t rfl
  intro m
  induction m with
  | zero =>
      intro u hu
      have he : (activeWindow (R k') u).erase u = ∅ := by
        ext s; simp only [Finset.mem_erase, mem_activeWindow_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hne, _, _⟩; exact hne (Fin.ext (by omega))
      have hmem : u ∈ activeWindow (R k') u :=
        (mem_activeWindow_iff _ _ _).mpr ⟨le_rfl, Nat.lt_add_of_pos_right (hR k')⟩
      rw [← Finset.add_sum_erase _ _ hmem, he, Finset.sum_empty, add_zero, periodPoolAlloc_def,
        periodVacInit_def, he, Finset.sum_empty, sub_zero, max_eq_right (Nat.cast_nonneg _)]
  | succ m ih =>
      intro u hu
      let u' : Fin T := ⟨m, by have := u.isLt; omega⟩
      have hu'_end := (periodVacBefore_props sd (hd u') hx
        (periodVacInit_nonneg R sd d y x u')).1 nI j' k'
      have hsub : (activeWindow (R k') u).erase u ⊆ activeWindow (R k') u' := fun s hs ↦ by
        rw [Finset.mem_erase, mem_activeWindow_iff] at hs
        have hne : s.val ≠ u.val := fun hv ↦ hs.1 (Fin.ext hv)
        rw [mem_activeWindow_iff]; simp only [u']; omega
      have hprev : ∑ s ∈ (activeWindow (R k') u).erase u,
          periodPoolAlloc R sd d y x s j' k' ≤ (y j' k' : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦
          periodPoolAlloc_nonneg R sd hd y hx s j' k').trans (by linarith [ih u' rfl])
      have hmem : u ∈ activeWindow (R k') u :=
        (mem_activeWindow_iff _ _ _).mpr ⟨le_rfl, Nat.lt_add_of_pos_right (hR k')⟩
      rw [← Finset.add_sum_erase _ _ hmem, periodPoolAlloc_def, periodVacInit_def,
        max_eq_right (sub_nonneg.mpr hprev)]; ring

private lemma node_step_props (R : Fin nK → ℕ) (sd : Fin nJ → Fin nJ → ℝ) {d : Fin T → Fin nI → ℝ}
    (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hx : ∀ i j k, 0 ≤ x i j k) (t : Fin T) (i : Fin nI) :
    0 ≤ reallocationDirectServed R sd d y x t i ∧ 0 ≤ reallocatedDemand R sd d y x t i ∧
      0 ≤ lostDemand R sd d y x t i ∧ reallocationDirectServed R sd d y x t i +
        reallocatedDemand R sd d y x t i + lostDemand R sd d y x t i =
        (∑ j, ∑ k, d t i * x i j k) ∧
      (∑ j', ∑ k', (periodVacBefore sd (d t) x (periodVacInit R sd d y x t) i.val j' k' -
        periodVacBefore sd (d t) x (periodVacInit R sd d y x t) (i.val + 1) j' k')) =
        reallocationDirectServed R sd d y x t i + reallocatedDemand R sd d y x t i ∧
      (0 < lostDemand R sd d y x t i → ∀ j' k',
        periodVacBefore sd (d t) x (periodVacInit R sd d y x t) (i.val + 1) j' k' = 0) ∧
      (d t i = 0 → periodVacBefore sd (d t) x (periodVacInit R sd d y x t) (i.val + 1) =
        periodVacBefore sd (d t) x (periodVacInit R sd d y x t) i.val) := by
  have hp := reallocateNode_props sd (hd t i) (hx i)
    ((periodVacBefore_props sd (hd t) hx (periodVacInit_nonneg R sd d y x t)).1 i.val)
  rw [reallocationDirectServed_def, reallocatedDemand_def, lostDemand_def,
    periodVacBefore_succ_of_lt _ _ _ _ i.isLt]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    fun h0 ↦ (hp.2.2.2.2.2.2.2 h0).2.2.2⟩

/-- Node-period demand conservation: Stage-1 direct service, Stages 2–3 reallocated demand, and
unserved (lost) demand sum to `d t i`. -/
theorem reallocation_demand_conservation (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx_nonneg : ∀ i j k, 0 ≤ x i j k)
    (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) (t : Fin T) (i : Fin nI) :
    reallocationDirectServed R stationDist d y x t i +
      reallocatedDemand R stationDist d y x t i + lostDemand R stationDist d y x t i = d t i := by
  rw [(node_step_props R stationDist hd y hx_nonneg t i).2.2.2.1]
  have hmul : (∑ j, ∑ k, d t i * x i j k) = d t i * ∑ j, ∑ k, x i j k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hmul, hx_sum i, mul_one]

/-- Stage-1 directly served demand lies in `[0, d t i]`. -/
theorem reallocationDirectServed_mem_Icc (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx_nonneg : ∀ i j k, 0 ≤ x i j k)
    (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) (t : Fin T) (i : Fin nI) :
    0 ≤ reallocationDirectServed R stationDist d y x t i ∧
      reallocationDirectServed R stationDist d y x t i ≤ d t i :=
  let hp := node_step_props R stationDist hd y hx_nonneg t i
  ⟨hp.1, by linarith [hp.2.1, hp.2.2.1,
    reallocation_demand_conservation R stationDist hd y hx_nonneg hx_sum t i]⟩

/-- Node-period reallocated demand lies in `[0, d t i]`. -/
theorem reallocatedDemand_mem_Icc (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx_nonneg : ∀ i j k, 0 ≤ x i j k)
    (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) (t : Fin T) (i : Fin nI) :
    0 ≤ reallocatedDemand R stationDist d y x t i ∧
      reallocatedDemand R stationDist d y x t i ≤ d t i :=
  let hp := node_step_props R stationDist hd y hx_nonneg t i
  ⟨hp.2.1, by linarith [hp.1, hp.2.2.1,
    reallocation_demand_conservation R stationDist hd y hx_nonneg hx_sum t i]⟩

/-- Node-period unserved (lost) demand lies in `[0, d t i]`. -/
theorem lostDemand_mem_Icc (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx_nonneg : ∀ i j k, 0 ≤ x i j k)
    (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) (t : Fin T) (i : Fin nI) :
    0 ≤ lostDemand R stationDist d y x t i ∧ lostDemand R stationDist d y x t i ≤ d t i :=
  let hp := node_step_props R stationDist hd y hx_nonneg t i
  ⟨hp.2.2.1, by linarith [hp.1, hp.2.1,
    reallocation_demand_conservation R stationDist hd y hx_nonneg hx_sum t i]⟩

private lemma mul_reallocationPartialAlloc_eq_vac_diff (R : Fin nK → ℕ) (sd : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx : ∀ i j k, 0 ≤ x i j k)
    (t : Fin T) (i : Fin nI) (j' : Fin nJ) (k' : Fin nK) :
    d t i * reallocationPartialAlloc R sd d y x t i j' k' =
      periodVacBefore sd (d t) x (periodVacInit R sd d y x t) i.val j' k' -
        periodVacBefore sd (d t) x (periodVacInit R sd d y x t) (i.val + 1) j' k' := by
  rw [reallocationPartialAlloc_apply]; split_ifs with h0
  · simp [congr_fun (congr_fun ((node_step_props R sd hd y hx t i).2.2.2.2.2.2 h0) j') k']
  · exact mul_div_cancel₀ _ h0

private lemma sum_pool_mul_reallocationPartialAlloc (R : Fin nK → ℕ) (sd : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx : ∀ i j k, 0 ≤ x i j k) (t : Fin T) (i : Fin nI) :
    (∑ j', ∑ k', d t i * reallocationPartialAlloc R sd d y x t i j' k') =
      reallocationDirectServed R sd d y x t i + reallocatedDemand R sd d y x t i :=
  (Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun k' _ ↦
    mul_reallocationPartialAlloc_eq_vac_diff R sd hd y hx t i j' k').trans
    (node_step_props R sd hd y hx t i).2.2.2.2.1

private lemma sum_node_mul_reallocationPartialAlloc (R : Fin nK → ℕ) (sd : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx : ∀ i j k, 0 ≤ x i j k)
    (t : Fin T) (j' : Fin nJ) (k' : Fin nK) :
    (∑ i, d t i * reallocationPartialAlloc R sd d y x t i j' k') =
      periodPoolAlloc R sd d y x t j' k' :=
  (Finset.sum_congr rfl fun i _ ↦
    mul_reallocationPartialAlloc_eq_vac_diff R sd hd y hx t i j' k').trans
    ((sum_period_node_flow_eq_sub _ _ _ _ j' k').trans
      (periodPoolAlloc_def _ _ _ _ _ t j' k').symm)

private lemma sum_pool_periodPoolAlloc_eq (R : Fin nK → ℕ) (sd : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx : ∀ i j k, 0 ≤ x i j k)
    (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) (t : Fin T) :
    (∑ j', ∑ k', periodPoolAlloc R sd d y x t j' k') =
      (∑ i, d t i) - ∑ i, lostDemand R sd d y x t i := by
  have h1 : (∑ j', ∑ k', periodPoolAlloc R sd d y x t j' k') =
      ∑ j', ∑ i, ∑ k', d t i * reallocationPartialAlloc R sd d y x t i j' k' :=
    Finset.sum_congr rfl fun j' _ ↦ (Finset.sum_congr rfl fun k' _ ↦
      (sum_node_mul_reallocationPartialAlloc R sd hd y hx t j' k').symm).trans Finset.sum_comm
  rw [h1, Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    linarith [sum_pool_mul_reallocationPartialAlloc R sd hd y hx t i,
      reallocation_demand_conservation R sd hd y hx hx_sum t i]

/-- The induced partial allocation `reallocationPartialAlloc` satisfies
`IsMPPartialAllocation`. -/
theorem isMPPartialAllocation_reallocationPartialAlloc {R : Fin nK → ℕ} (hR : ∀ k, 0 < R k)
    (stationDist : Fin nJ → Fin nJ → ℝ) {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hx_nonneg : ∀ i j k, 0 ≤ x i j k) (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) :
    IsMPPartialAllocation R d y (reallocationPartialAlloc R stationDist d y x) := by
  rw [isMPPartialAllocation_iff]; refine ⟨fun t i j' k' ↦ ?_, fun t i ↦ ?_, fun t j' k' ↦ ?_⟩
  · rw [reallocationPartialAlloc_apply]; split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr ((periodVacBefore_props stationDist (hd t) hx_nonneg
        (periodVacInit_nonneg R stationDist d y x t)).2 i.val j' k')) (hd t i)
  · by_cases h0 : d t i = 0
    · simp [reallocationPartialAlloc_apply, h0]
    · have hdist : d t i * (∑ j', ∑ k', reallocationPartialAlloc R stationDist d y x t i j' k') =
          ∑ j', ∑ k', d t i * reallocationPartialAlloc R stationDist d y x t i j' k' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      exact le_of_mul_le_mul_left (by linarith [hdist,
        sum_pool_mul_reallocationPartialAlloc R stationDist hd y hx_nonneg t i,
        reallocation_demand_conservation R stationDist hd y hx_nonneg hx_sum t i,
        (node_step_props R stationDist hd y hx_nonneg t i).2.2.1])
        (lt_of_le_of_ne (hd t i) (Ne.symm h0))
  · rw [activeChargerLoad_def, Finset.sum_comm]
    have hcongr : (∑ s ∈ activeWindow (R k') t,
        ∑ i, d s i * reallocationPartialAlloc R stationDist d y x s i j' k') =
        ∑ s ∈ activeWindow (R k') t, periodPoolAlloc R stationDist d y x s j' k' :=
      Finset.sum_congr rfl fun s _ ↦
        sum_node_mul_reallocationPartialAlloc R stationDist hd y hx_nonneg s j' k'
    rw [hcongr, sum_activeWindow_periodPoolAlloc_eq_sub_vacEnd hR stationDist hd y hx_nonneg]
    exact sub_le_self _ ((periodVacBefore_props stationDist (hd t) hx_nonneg
      (periodVacInit_nonneg R stationDist d y x t)).1 nI j' k')

/-- Total demand served by `reallocationPartialAlloc` equals direct plus reallocated demand. -/
theorem servedMPDemand_reallocationPartialAlloc (R : Fin nK → ℕ)
    (stationDist : Fin nJ → Fin nJ → ℝ) {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hx_nonneg : ∀ i j k, 0 ≤ x i j k) :
    servedMPDemand d (reallocationPartialAlloc R stationDist d y x) =
      ∑ t, ∑ i, (reallocationDirectServed R stationDist d y x t i +
        reallocatedDemand R stationDist d y x t i) := by
  rw [servedMPDemand_def]; refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← sum_pool_mul_reallocationPartialAlloc R stationDist hd y hx_nonneg t i]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

/-- Total unserved demand of `reallocationPartialAlloc` equals `∑ t, ∑ i, lostDemand ... t i`. -/
theorem unservedMPDemand_reallocationPartialAlloc (R : Fin nK → ℕ)
    (stationDist : Fin nJ → Fin nJ → ℝ) {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hx_nonneg : ∀ i j k, 0 ≤ x i j k) (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) :
    unservedMPDemand d (reallocationPartialAlloc R stationDist d y x) =
      ∑ t, ∑ i, lostDemand R stationDist d y x t i := by
  rw [unservedMPDemand_def, totalMPDemand_def,
    servedMPDemand_reallocationPartialAlloc R stationDist hd y hx_nonneg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    linarith [reallocation_demand_conservation R stationDist hd y hx_nonneg hx_sum t i]

/-- When total horizon demand is positive, active-demand periods `{t | 0 < ∑ i, d t i}` are
nonempty and `maxLostPct` equals `100` times the `sup'` over active-demand periods. -/
theorem maxLostPct_eq_sup_activePeriods (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hx_nonneg : ∀ i j k, 0 ≤ x i j k) (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) :
    ∃ hact : (Finset.univ.filter (fun t : Fin T ↦ 0 < ∑ i, d t i)).Nonempty,
      maxLostPct R stationDist d y x =
        100 * (Finset.univ.filter (fun t : Fin T ↦ 0 < ∑ i, d t i)).sup' hact
          (fun t ↦ (∑ i, lostDemand R stationDist d y x t i) / (∑ i, d t i)) := by
  have hex : ∃ t : Fin T, 0 < ∑ i, d t i := by
    by_contra hno; push Not at hno; rw [totalMPDemand_def] at hpos
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun t _ ↦
      le_antisymm (hno t) (Finset.sum_nonneg fun i _ ↦ hd t i)]
  rcases hex with ⟨t₀, ht₀⟩
  have hT : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 t₀
  have hact : (Finset.univ.filter (fun t : Fin T ↦ 0 < ∑ i, d t i)).Nonempty :=
    ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
  refine ⟨hact, ?_⟩; rw [maxLostPct_def]; simp only [hT, ↓reduceDIte]; congr 1
  let f : Fin T → ℝ := fun t ↦ (∑ i, lostDemand R stationDist d y x t i) / (∑ i, d t i)
  have hsup0 : 0 ≤ (Finset.univ.filter (fun t : Fin T ↦ 0 < ∑ i, d t i)).sup' hact f :=
    (div_nonneg (Finset.sum_nonneg fun i _ ↦
      (lostDemand_mem_Icc R stationDist hd y hx_nonneg hx_sum t₀ i).1) ht₀.le).trans
      (Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩))
  refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ ?_)
    (Finset.sup'_le _ _ fun t _ ↦ Finset.le_sup' f (Finset.mem_univ t))
  by_cases ht : 0 < ∑ i, d t i
  · exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
  · have hf0 : f t = 0 := by
      simp [f, le_antisymm (not_lt.mp ht) (Finset.sum_nonneg fun _ _ ↦ hd _ _)]
    linarith

/-- Under nonnegative demands, `reallPct` is nonnegative. -/
theorem reallPct_nonneg (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx_nonneg : ∀ i j k, 0 ≤ x i j k)
    (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) : 0 ≤ reallPct R stationDist d y x := by
  rw [reallPct_def]
  exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg
    fun i _ ↦ (reallocatedDemand_mem_Icc R stationDist hd y hx_nonneg hx_sum t i).1)
    (totalMPDemand_nonneg hd))

/-- Under nonnegative demands, `lostPct` is nonnegative. -/
theorem lostPct_nonneg (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (y : Fin nJ → Fin nK → ℕ)
    {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx_nonneg : ∀ i j k, 0 ≤ x i j k)
    (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) : 0 ≤ lostPct R stationDist d y x := by
  rw [lostPct_def]
  exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg
    fun i _ ↦ (lostDemand_mem_Icc R stationDist hd y hx_nonneg hx_sum t i).1)
    (totalMPDemand_nonneg hd))

/-- When total horizon demand is positive, `reallPct + lostPct ≤ 100`. -/
theorem reallPct_add_lostPct_le_hundred (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hx_nonneg : ∀ i j k, 0 ≤ x i j k) (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) :
    reallPct R stationDist d y x + lostPct R stationDist d y x ≤ 100 := by
  have hsum_le : (∑ t, ∑ i, reallocatedDemand R stationDist d y x t i) +
      (∑ t, ∑ i, lostDemand R stationDist d y x t i) ≤ totalMPDemand d := by
    rw [← Finset.sum_add_distrib, totalMPDemand_def]; refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ by
      linarith [reallocation_demand_conservation R stationDist hd y hx_nonneg hx_sum t i,
        (node_step_props R stationDist hd y hx_nonneg t i).1]
  rw [reallPct_def, lostPct_def, ← mul_add, ← add_div]; linarith [(div_le_one hpos).mpr hsum_le]

/-- When total horizon demand is positive, `maxLostPct` lies in `[0, 100]`. -/
theorem maxLostPct_mem_Icc (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hx_nonneg : ∀ i j k, 0 ≤ x i j k) (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) :
    0 ≤ maxLostPct R stationDist d y x ∧ maxLostPct R stationDist d y x ≤ 100 := by
  rcases maxLostPct_eq_sup_activePeriods R stationDist hd hpos y hx_nonneg hx_sum with
    ⟨⟨t₀, ht₀⟩, heq⟩
  rw [heq]; let f : Fin T → ℝ := fun t ↦ (∑ i, lostDemand R stationDist d y x t i) / (∑ i, d t i)
  have h0 : 0 ≤ (Finset.univ.filter (fun t : Fin T ↦ 0 < ∑ i, d t i)).sup' ⟨t₀, ht₀⟩ f :=
    (div_nonneg (Finset.sum_nonneg fun i _ ↦
      (lostDemand_mem_Icc R stationDist hd y hx_nonneg hx_sum t₀ i).1)
      (Finset.mem_filter.mp ht₀).2.le).trans (Finset.le_sup' f ht₀)
  have h1 : (Finset.univ.filter (fun t : Fin T ↦ 0 < ∑ i, d t i)).sup' ⟨t₀, ht₀⟩ f ≤ 1 :=
    Finset.sup'_le _ _ fun t ht ↦ (div_le_one (Finset.mem_filter.mp ht).2).mpr
      (Finset.sum_le_sum fun i _ ↦ (lostDemand_mem_Icc R stationDist hd y hx_nonneg hx_sum t i).2)
  exact ⟨mul_nonneg (by norm_num) h0, by linarith⟩

/-- Overall lost demand percentage `Lost%` never exceeds peak period lost demand `Max Lost%`. -/
theorem lostPct_le_maxLostPct (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
    {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    (y : Fin nJ → Fin nK → ℕ) {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hx_nonneg : ∀ i j k, 0 ≤ x i j k) (hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1) :
    lostPct R stationDist d y x ≤ maxLostPct R stationDist d y x := by
  rcases maxLostPct_eq_sup_activePeriods R stationDist hd hpos y hx_nonneg hx_sum with ⟨hact, heq⟩
  set M := (Finset.univ.filter (fun t : Fin T ↦ 0 < ∑ i, d t i)).sup' hact
    (fun t ↦ (∑ i, lostDemand R stationDist d y x t i) / (∑ i, d t i))
  have htot : (∑ t, ∑ i, lostDemand R stationDist d y x t i) ≤ M * totalMPDemand d := by
    rw [totalMPDemand_def, Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases ht : 0 < ∑ i, d t i
    · have hmem : t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < ∑ i, d t i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      have hle : (∑ i, lostDemand R stationDist d y x t i) / (∑ i, d t i) ≤ M :=
        Finset.le_sup' (fun t ↦ (∑ i, lostDemand R stationDist d y x t i) / (∑ i, d t i)) hmem
      exact (div_le_iff₀ ht).mp hle
    · have hd0 := le_antisymm (not_lt.mp ht) (Finset.sum_nonneg fun i _ ↦ hd t i)
      have hl0 := le_antisymm ((Finset.sum_le_sum fun i _ ↦
        (lostDemand_mem_Icc R stationDist hd y hx_nonneg hx_sum t i).2).trans hd0.le)
        (Finset.sum_nonneg fun i _ ↦
          (lostDemand_mem_Icc R stationDist hd y hx_nonneg hx_sum t i).1)
      simp [hd0, hl0]
  rw [lostPct_def, heq]; linarith [(div_le_iff₀ hpos).mpr htot]

/-! ### Universal `100 * (1 - 1 / T)` Worst-Case Upper Bound for `Lost%` -/

/-- Universal worst-case upper bound for `Lost%`: for every feasible `SP-CFL` solution over
`0 < T` with positive recharge durations `0 < R k`, `lostPct ≤ 100 * (1 - 1 / T)`. -/
theorem lostPct_le_one_sub_inv {L : Type*} (hT : 0 < T)
    {net : ChargingNetwork (Fin nI) (Fin nJ) (Fin nK) L} {R : Fin nK → ℕ} (hR : ∀ k, 0 < R k)
    (stationDist : Fin nJ → Fin nJ → ℝ) {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (hpos : 0 < totalMPDemand d)
    {z : Fin nJ → ℕ} {y : Fin nJ → Fin nK → ℕ} {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (h : IsSPFeasible net (aggNodeDemand d) (spThroughput T R) z y x) :
    lostPct R stationDist d y x ≤ 100 * (1 - 1 / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hfeas := (isSPFeasible_iff _ _ _ _ _ _).mp h
  have hx_nn : ∀ i j k, 0 ≤ x i j k := fun i j k ↦ (hfeas.2.1 i j k).1
  have hx_sum : ∀ i, ∑ j, ∑ k, x i j k = 1 := hfeas.2.2.1
  by_cases hzero : ∀ t i, lostDemand R stationDist d y x t i = 0
  · rw [lostPct_def]; simp only [hzero, Finset.sum_const_zero, zero_div, mul_zero]
    linarith [div_le_one_of_le₀ hT_one hT_pos.le]
  · push Not at hzero; rcases hzero with ⟨t₀, i₀, hne⟩
    have hlost_pos : 0 < lostDemand R stationDist d y x t₀ i₀ :=
      lt_of_le_of_ne (lostDemand_mem_Icc R stationDist hd y hx_nn hx_sum t₀ i₀).1 (Ne.symm hne)
    have hp₀ := (node_step_props R stationDist hd y hx_nn t₀ i₀).2.2.2.2.2.1 hlost_pos
    have hy_le : ∀ j' k', (y j' k' : ℝ) ≤
        ∑ t, periodPoolAlloc R stationDist d y x t j' k' := fun j' k' ↦ by
      have hle := periodVacBefore_le_of_le stationDist (hd t₀) hx_nn
        (periodVacInit_nonneg R stationDist d y x t₀) (Nat.succ_le_of_lt i₀.isLt) j' k'
      rw [hp₀ j' k'] at hle
      have hv0 := le_antisymm hle ((periodVacBefore_props stationDist (hd t₀) hx_nn
        (periodVacInit_nonneg R stationDist d y x t₀)).1 nI j' k')
      have hact :=
        sum_activeWindow_periodPoolAlloc_eq_sub_vacEnd hR stationDist hd y hx_nn t₀ j' k'
      rw [hv0, sub_zero] at hact; rw [← hact]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ ↦
        periodPoolAlloc_nonneg R stationDist hd y hx_nn s j' k'
    have hpool : (∑ j', ∑ k', ∑ t, periodPoolAlloc R stationDist d y x t j' k') =
        totalMPDemand d - ∑ t, ∑ i, lostDemand R stationDist d y x t i := by
      have hs : (∑ j', ∑ k', ∑ t, periodPoolAlloc R stationDist d y x t j' k') =
          ∑ t, ∑ j', ∑ k', periodPoolAlloc R stationDist d y x t j' k' :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      rw [hs, totalMPDemand_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦
        sum_pool_periodPoolAlloc_eq R stationDist hd y hx_nn hx_sum t
    have hdiv_le : totalMPDemand d / (T : ℝ) ≤
        totalMPDemand d - ∑ t, ∑ i, lostDemand R stationDist d y x t i := by
      rw [← hpool, ← totalSPDemand_aggNodeDemand]
      exact (h.totalSPDemand_div_horizon_le_chargers hT hR).trans
        (Finset.sum_le_sum fun j' _ ↦ Finset.sum_le_sum fun k' _ ↦ hy_le j' k')
    have hfrac : 1 / (T : ℝ) ≤ (totalMPDemand d -
        ∑ t, ∑ i, lostDemand R stationDist d y x t i) / totalMPDemand d := by
      rw [div_le_div_iff₀ hT_pos hpos, one_mul, mul_comm]
      linarith [(div_le_iff₀ hT_pos).mp hdiv_le]
    rw [sub_div, div_self hpos.ne'] at hfrac; rw [lostPct_def]; linarith

/-- Specialization of the universal `100 * (1 - 1 / T)` `Lost%` upper bound to any globally
optimal `SP-CFL` solution. -/
theorem IsSPOptimal.lostPct_le_one_sub_inv {L : Type*} (hT : 0 < T)
    {net : ChargingNetwork (Fin nI) (Fin nJ) (Fin nK) L} {R : Fin nK → ℕ} (hR : ∀ k, 0 < R k)
    (stationDist : Fin nJ → Fin nJ → ℝ) {d : Fin T → Fin nI → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (hpos : 0 < totalMPDemand d) {lam : ℝ} {z : Fin nJ → ℕ} {y : Fin nJ → Fin nK → ℕ}
    {x : Fin nI → Fin nJ → Fin nK → ℝ}
    (hopt : IsSPOptimal net (aggNodeDemand d) (spThroughput T R) lam z y x) :
    lostPct R stationDist d y x ≤ 100 * (1 - 1 / (T : ℝ)) :=
  Papers.arxiv_2301_05077.lostPct_le_one_sub_inv hT hR stationDist hd hpos
    ((isSPOptimal_iff _ _ _ _ _ _ _).mp hopt).1

end Analysis

/-! ### Concrete Two-Station, Two-Charger-Type Reallocation Witness -/

private lemma sum_fin2 (f : Fin 2 → ℝ) : (∑ x : Fin 2, f x) = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]

private lemma sum_fin3 (f : Fin 3 → ℝ) : (∑ x : Fin 3, f x) = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (Fin 3)) = insert 0 {1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Concrete two-station (`Fin 2`), two-charger-type (`Fin 2`) `SP-CFL` instance over a
three-period horizon demonstrating genuine Stage-2 same-station reallocation and Stage-3
cross-station reallocation, achieving `0 < reallPct` and strictly less unserved demand than
sequential greedy execution without reallocation. -/
theorem exists_spFeasible_reallocation_strictly_reduces_lost :
    ∃ (net : ChargingNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 1))
      (R : Fin 2 → ℕ) (stationDist : Fin 2 → Fin 2 → ℝ)
      (d : Fin 3 → Fin 2 → ℝ) (z : Fin 2 → ℕ) (y : Fin 2 → Fin 2 → ℕ)
      (x : Fin 2 → Fin 2 → Fin 2 → ℝ), IsNonnegCosts net ∧ (∀ k, 0 < R k) ∧
      (∀ t i, 0 ≤ d t i) ∧ 0 < totalMPDemand d ∧
      IsSPFeasible net (aggNodeDemand d) (spThroughput 3 R) z y x ∧
      0 < reallocationPartialAlloc R stationDist d y x 0 0 0 0 ∧
      0 < reallocationPartialAlloc R stationDist d y x 0 0 1 1 ∧
      0 < reallPct R stationDist d y x ∧
      (∑ t : Fin 3, ∑ i : Fin 2, lostDemand R stationDist d y x t i) <
        spGreedyUnserved R d y x := by
  let net : ChargingNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 1) :=
    { travelDist := fun i j ↦ if i = j then 1 else 2, openCost := fun _ ↦ 1,
      installCost := fun _ _ ↦ 1, maxTypeChargers := fun _ _ ↦ 2, maxTotalChargers := fun _ ↦ 2,
      stationZone := fun _ ↦ 0, demandZone := fun _ ↦ 0,
      minZoneShare := fun _ k ↦ if k = 0 then 1 / 3 else 0 }
  let R : Fin 2 → ℕ := fun k ↦ if k = 0 then 2 else 1
  let stationDist : Fin 2 → Fin 2 → ℝ := fun j₁ j₂ ↦ if j₁ = j₂ then 0 else 1
  let d : Fin 3 → Fin 2 → ℝ := fun t i ↦
    if t = 0 then (if i = 0 then 3 else 0) else if i = 1 then 1 else 0
  let z : Fin 2 → ℕ := fun _ ↦ 1
  let y : Fin 2 → Fin 2 → ℕ := fun j k ↦ if j = 0 ∨ k = 1 then 1 else 0
  let x : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k ↦ if j = i ∧ k = 1 then 1 else 0
  have hagg : aggNodeDemand d 0 = 3 ∧ aggNodeDemand d 1 = 2 := by
    simp [aggNodeDemand_def, sum_fin3, d]; norm_num
  have htot : totalMPDemand d = 5 := by simp [totalMPDemand_def, sum_fin3, d]; norm_num
  have hR : ∀ k, 0 < R k := fun k ↦ by fin_cases k <;> decide
  have hd : ∀ t i, 0 ≤ d t i := fun t i ↦ by fin_cases t <;> fin_cases i <;> norm_num [d]
  have hx_nn : ∀ i j k, 0 ≤ x i j k := fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [x]
  have hx_sum : ∀ i, ∑ j : Fin 2, ∑ k : Fin 2, x i j k = 1 := fun i ↦ by
    fin_cases i <;> { simp only [sum_fin2]; norm_num [x] }
  have hfr2 : List.finRange 2 = [0, 1] := by decide
  have hinit0 : periodVacInit R stationDist d y x 0 = fun j' k' ↦ (y j' k' : ℝ) := by
    ext j' k'; have he : (activeWindow (R k') (0 : Fin 3)).erase 0 = ∅ := by
      ext s; simp only [Finset.mem_erase, mem_activeWindow_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hne, hs, _⟩; exact hne (Fin.ext (Nat.eq_zero_of_le_zero hs))
    rw [periodVacInit_def, he, Finset.sum_empty, sub_zero, max_eq_right (Nat.cast_nonneg _)]
  have hnode00 : reallocateNode stationDist (d 0 0) (x 0) (fun j' k' ↦ (y j' k' : ℝ)) =
      (1, 2, 0, fun _ _ ↦ 0) := by
    let v0 : Fin 2 → Fin 2 → ℝ := fun j' k' ↦ (y j' k' : ℝ)
    have hcz : ∀ {v : Fin 2 → Fin 2 → ℝ} (_ : ∀ j' k', 0 ≤ v j' k') (j k : Fin 2),
        x 0 j k = 0 → reallocateChunk stationDist (d 0 0 * x 0 j k) v j k = (0, 0, 0, v) :=
      fun hv j k hx0 ↦ by
        rcases (reallocateChunk_props stationDist (mul_nonneg (hd 0 0) (hx_nn 0 j k)) hv
          j k).2.2.2.2.2.2.2 (by simp [hx0]) with ⟨h1, h2, h3, h4⟩
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    have hc01 : reallocateChunk stationDist (d 0 0 * x 0 0 1) v0 0 1 =
        (1, 2, 0, fun _ _ ↦ 0) := by
      have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hcand : reallocationCandidatePools stationDist
          (allocateAtPool (d 0 0 * x 0 0 1) v0 (0, 1)).2 0 1 = [(0, 0), (1, 1), (1, 0)] := by
        simp [reallocationCandidatePools_def, stage2Types_def, stage3Stations_def,
          sortedTypesByVacancy_def, hfr2, allocateAtPool_def, d, x, v0, y, h10]
      rw [reallocateChunk_def]; dsimp only; rw [hcand]
      refine Prod.ext (by simp [allocateAtPool_def, d, x, v0, y])
        (Prod.ext (by norm_num [allocatePools_def, allocateAtPool_def, d, x, v0, y])
        (Prod.ext (by norm_num [allocatePools_def, allocateAtPool_def, d, x, v0, y]) ?_))
      ext j' k'
      fin_cases j' <;> fin_cases k' <;>
        norm_num [allocatePools_def, allocateAtPool_def, d, x, v0, y]
    rw [reallocateNode_def, hfr2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
    rw [hcz (fun _ _ ↦ Nat.cast_nonneg _) 0 0 (by simp [x])]; dsimp only; rw [hc01]; dsimp only
    rw [hcz (fun _ _ ↦ le_rfl) 1 0 (by simp [x])]; dsimp only
    rw [hcz (fun _ _ ↦ le_rfl) 1 1 (by simp [x])]; norm_num
  refine ⟨net, R, stationDist, d, z, y, x, ?_, hR, hd, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNonnegCosts_iff]
    refine ⟨fun i j ↦ ?_, fun _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net]⟩
    fin_cases i <;> fin_cases j <;> norm_num [net]
  · rw [isSPFeasible_iff, isDeploymentFeasible_iff]
    refine ⟨⟨fun _ ↦ Or.inr rfl, fun j k ↦ by fin_cases j <;> fin_cases k <;> decide,
      fun j ↦ by fin_cases j <;> simp [net, z, y], fun ℓ k ↦ ?_⟩,
      fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [x], hx_sum,
      fun j k ↦ by fin_cases j <;> fin_cases k <;>
        { simp only [sum_fin2]; norm_num [hagg.1, hagg.2, spThroughput_def, R, y, x] },
      fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [x, y]⟩
    have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0; subst hℓ
    have hz0 : net.zoneStations 0 = Finset.univ := by
      ext j; rw [ChargingNetwork.mem_zoneStations_iff]; fin_cases j <;> simp [net]
    fin_cases k <;> { rw [hz0]; simp only [sum_fin2]; norm_num [net, y] }
  · rw [reallocationPartialAlloc_apply, Fin.val_zero, zero_add,
      periodVacBefore_succ_of_lt _ _ _ _ (by decide), periodVacBefore_zero, hinit0]
    simp only [Fin.zero_eta, hnode00]; norm_num [d, y]
  · rw [reallocationPartialAlloc_apply, Fin.val_zero, zero_add,
      periodVacBefore_succ_of_lt _ _ _ _ (by decide), periodVacBefore_zero, hinit0]
    simp only [Fin.zero_eta, hnode00]; norm_num [d, y]
  · have hr00 : reallocatedDemand R stationDist d y x 0 0 = 2 := by
      rw [reallocatedDemand_def, Fin.val_zero, periodVacBefore_zero, hinit0, hnode00]
    have hnn := fun t i ↦ (reallocatedDemand_mem_Icc R stationDist hd y hx_nn hx_sum t i).1
    have hsum_pos : 0 < ∑ t : Fin 3, ∑ i : Fin 2, reallocatedDemand R stationDist d y x t i := by
      simp only [sum_fin3, sum_fin2]; linarith [hr00, hnn 0 1, hnn 1 0, hnn 1 1, hnn 2 0, hnn 2 1]
    rw [reallPct_def, htot]; positivity
  · have hl00 : lostDemand R stationDist d y x 0 0 = 0 := by
      rw [lostDemand_def, Fin.val_zero, periodVacBefore_zero, hinit0, hnode00]
    have hl_zd : ∀ t i, d t i = 0 → lostDemand R stationDist d y x t i = 0 := fun t i h0 ↦
      le_antisymm ((lostDemand_mem_Icc R stationDist hd y hx_nn hx_sum t i).2.trans h0.le)
        (lostDemand_mem_Icc R stationDist hd y hx_nn hx_sum t i).1
    have hl_t : ∀ t : Fin 3, t ≠ 0 → lostDemand R stationDist d y x t 1 = 0 := fun t ht ↦ by
      by_contra hne
      have hpos : 0 < lostDemand R stationDist d y x t 1 :=
        lt_of_le_of_ne (lostDemand_mem_Icc R stationDist hd y hx_nn hx_sum t 1).1 (Ne.symm hne)
      have he : (activeWindow (R 1) t).erase t = ∅ := by
        ext s; simp only [Finset.mem_erase, mem_activeWindow_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hs_ne, _, _⟩; have hR1 : R 1 = 1 := rfl; exact hs_ne (Fin.ext (by omega))
      have hv2 : periodVacBefore stationDist (d t) x (periodVacInit R stationDist d y x t) 2 1 1 =
          0 := (node_step_props R stationDist hd y hx_nn t 1).2.2.2.2.2.1 hpos 1 1
      have hp_11 : periodPoolAlloc R stationDist d y x t 1 1 = 1 := by
        rw [periodPoolAlloc_def, hv2, sub_zero, periodVacInit_def, he, Finset.sum_empty, sub_zero]
        norm_num [y]
      have hsum_p := sum_pool_periodPoolAlloc_eq R stationDist hd y hx_nn hx_sum t
      simp only [sum_fin2] at hsum_p
      have hnn := periodPoolAlloc_nonneg R stationDist hd y hx_nn t
      have hdt0 : d t 0 = 0 := by simp [d, ht]
      have hdt1 : d t 1 = 1 := by simp [d, ht]
      have hl0 : lostDemand R stationDist d y x t 0 = 0 := hl_zd t 0 hdt0
      linarith [hnn 0 0, hnn 0 1, hnn 1 0]
    have hsum_lost : (∑ t : Fin 3, ∑ i : Fin 2, lostDemand R stationDist d y x t i) = 0 := by
      simp [sum_fin3, sum_fin2, hl00, hl_zd 0 1 (by simp [d]), hl_zd 1 0 (by simp [d]),
        hl_zd 2 0 (by simp [d]), hl_t 1 (by decide), hl_t 2 (by decide)]
    have hgreedy : spGreedyUnserved R d y x = 2 := by
      have hg_k0 : ∀ j t, greedyPoolServed (R 0) (y j 0 : ℝ) (spAssignedArrival d x j 0) t = 0 :=
        fun j t ↦ le_antisymm
          ((greedyPoolServed_le_arr _ _ _ t).trans (by simp [spAssignedArrival_def, x]))
          (greedyPoolServed_nonneg (spAssignedArrival_nonneg hd hx_nn j 0) t)
      rw [spGreedyUnserved_def, htot, spGreedyServed_def]; simp only [sum_fin2, sum_fin3, hg_k0]
      have hR1 : R 1 = 1 := rfl; rw [hR1]
      simp only [greedyPoolServed_one_eq_min (Nat.cast_nonneg _), spAssignedArrival_def, sum_fin2]
      norm_num [d, x, y]
    linarith

end Papers.arxiv_2301_05077
