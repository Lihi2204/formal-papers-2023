module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Brown, Saumya Sinha, Andrew Schaefer,
   "Markov Decision Process Design: A Framework for Integrating Strategic and Operational
   Decisions", arXiv:2304.03765 (v4), https://arxiv.org/abs/2304.03765v4. Original paper
   copyright (c) 2023 Seth Brown, Saumya Sinha, and Andrew J. Schaefer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03765.InventoryDual

/-!
# MDP Design Application: Inventory Counterexamples and Joint-Hypothesis Witnesses

Concrete non-degenerate two-location inventory design instances, Section 3.2 Item 1 and Item 2
discrepancy counterexamples, and joint-hypothesis witnesses for Seth Brown, Saumya Sinha, and
Andrew Schaefer, *Markov Decision Process Design: A Framework for Integrating Strategic and
Operational Decisions* (`arXiv:2304.03765v4`, `main-notemplate.tex`).

## Main declarations

- `Papers.arxiv_2304_03765.sampleInventoryDesign`,
  `Papers.arxiv_2304_03765.wellFormed_and_feasible_sampleInventoryDesign`,
  `Papers.arxiv_2304_03765.exists_inventory_paper_sign_penalty_reversed`,
  `Papers.arxiv_2304_03765.exists_inventory_paper_order_sign_penalty_reversed`,
  `Papers.arxiv_2304_03765.sampleInventoryDesign_witness`.
- `Papers.arxiv_2304_03765.dualCounterexampleDesign`,
  `Papers.arxiv_2304_03765.stateViolationWitnessDesign`,
  `Papers.arxiv_2304_03765.exists_inventory_uncoupled_dual_permits_forbidden_order`,
  `Papers.arxiv_2304_03765.exists_inventory_uncoupled_eq_dual_permits_forbidden_order`,
  `Papers.arxiv_2304_03765.witness_augmentedInventory_order_suppression`,
  `Papers.arxiv_2304_03765.witness_augmentedInventory_state_suppression`,
  `Papers.arxiv_2304_03765.witness_coupledPenaltyDual_order_violation`,
  `Papers.arxiv_2304_03765.witness_coupledPenaltyDual_state_violation`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 3.2, Item 1 (`\label{sec:inventory}`, line 458): `sampleInventoryDesign`,
    `wellFormed_and_feasible_sampleInventoryDesign`,
    `exists_inventory_paper_sign_penalty_reversed`,
    `exists_inventory_paper_order_sign_penalty_reversed`, `sampleInventoryDesign_witness`,
    `witness_augmentedInventory_order_suppression`,
    `witness_augmentedInventory_state_suppression`.
  - Section 3.2, Item 2 (`\label{sec:inventory}`, line 462):
    `exists_inventory_uncoupled_dual_permits_forbidden_order`,
    `exists_inventory_uncoupled_eq_dual_permits_forbidden_order`,
    `witness_coupledPenaltyDual_order_violation`, `witness_coupledPenaltyDual_state_violation`.

## Formalization Notes

- Section 3.2, Item 1 (`main-notemplate.tex:458`, `arXiv:2304.03765v4`): the source writes
  `M_1 (m_i x_i - s_i)^+` and `M_2 (m_i x_i - s - a)^+` with reversed subtraction order, which
  vanishes when `s_i > m_i x_i` and penalizes strictly feasible states (`s_i < m_i x_i`).
  `exists_inventory_paper_sign_penalty_reversed` and
  `exists_inventory_paper_order_sign_penalty_reversed` witness both sign reversals on
  `sampleInventoryDesign` alongside the repaired `inventoryStateExcess` and
  `inventoryOrderExcess`, while `witness_augmentedInventory_order_suppression` and
  `witness_augmentedInventory_state_suppression` instantiate the primal suppression theorems
  `augmentedInventory_order_strictly_suboptimal` and `augmentedInventory_state_violation_avoided`.
- Section 3.2, Item 2 (`main-notemplate.tex:462`, `arXiv:2304.03765v4`): introducing uncoupled
  auxiliary variables `ρ_s`, `μ_{s,a}` with additive dual objective terms `M_1 ρ_s + M_2 μ_{s,a}`
  leaves optimal dual occupancy flows `γ` unchanged from the unpenalized dual LP at fixed `(x, u)`,
  permitting strictly positive occupancy mass on unselected-location orders.
  `exists_inventory_uncoupled_dual_permits_forbidden_order` and
  `exists_inventory_uncoupled_eq_dual_permits_forbidden_order` witness this discrepancy under
  inequality and equality auxiliary constraints on a two-location instance and contrast it with
  the repaired coupled dual penalty, while `witness_coupledPenaltyDual_order_violation` and
  `witness_coupledPenaltyDual_state_violation` inhabit all hypotheses of the repaired suppression
  theorems.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

/-! ### 1. Sample Instance, Item 1 Sign-Convention Counterexample, and Witness -/

section InventorySampleWitnesses

/-- Concrete non-degenerate `InventoryDesign` instance selecting `1` of `Fin 2` locations. -/
noncomputable def sampleInventoryDesign :
    InventoryDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  numSelect := 1; startupCost i := if i = 0 then 10 else 12
  initInvCost i := if i = 0 then 2 else 3; capacity i := if i = 0 then 5 else 4
  scenarioProb k := if k = 0 then 1 / 3 else 2 / 3
  transition k s a s' := if k = 0 then (if a = 0 then (if s' = s then 3 / 4 else 1 / 4) else
    if s' = 1 then 1 else 0) else if a = 0 then 1 / 2 else if s' = 0 then 2 / 3 else 1 / 3
  fixedCost _ i := if i = 0 then 1 else 2; orderUnitCost _ i := if i = 0 then 2 else 3
  orderPenaltyBigM _ _ := 20; stateInv _ s _ := s.val; actionOrder _ a _ := a.val
  otherCostCoeff _ _ _ _ := 0; otherCostConst _ _ _ := 1
  discount k := if k = 0 then 1 / 2 else 3 / 4
  initDist k s := if k = 0 then (if s = 0 then 1 / 4 else 3 / 4) else 1 / 2

private noncomputable def sampleInvX : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
private noncomputable def sampleInvU : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 2 else 0

/-- `sampleInventoryDesign` is well-formed and feasible with `x = (1, 0)` and `u = (5 / 2, 0)`. -/
theorem wellFormed_and_feasible_sampleInventoryDesign :
    sampleInventoryDesign.WellFormed ∧
      sampleInventoryDesign.toMdpDesignProgram.IsDesignFeasible
        (Sum.elim (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
          (fun i : Fin 2 ↦ if i = 0 then 5 / 2 else 0)) := by
  refine ⟨⟨fun k ↦ by fin_cases k <;> norm_num [sampleInventoryDesign],
    by norm_num [sampleInventoryDesign, Fin.sum_univ_two],
    fun k ↦ by fin_cases k <;> norm_num [sampleInventoryDesign],
    fun k ↦ by fin_cases k <;> norm_num [sampleInventoryDesign], fun k ↦ ?_,
    fun k s ↦ by fin_cases k <;> fin_cases s <;> norm_num [sampleInventoryDesign],
    fun k ↦ by fin_cases k <;> norm_num [sampleInventoryDesign, Fin.sum_univ_two]⟩, ?_⟩
  · rw [ProbabilityTheory.isMDPTransitionKernel_iff]; intro a
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩ <;> fin_cases k <;> fin_cases s <;> fin_cases a <;>
      first | (norm_num [sampleInventoryDesign, Fin.sum_univ_two]; done)
            | (fin_cases s' <;> norm_num [sampleInventoryDesign])
  · rw [InventoryDesign.isDesignFeasible_toMdpDesignProgram_iff]
    refine ⟨by norm_num [sampleInventoryDesign, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> norm_num [sampleInventoryDesign]⟩

/-- Counterexample for Section 3.2 Item 1's sign convention on `sampleInventoryDesign`. -/
theorem exists_inventory_paper_sign_penalty_reversed :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 2 else 0
    sampleInventoryDesign.WellFormed ∧
      sampleInventoryDesign.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) ∧
      sampleInventoryDesign.capacity 0 * x 0 < 6 ∧
      max 0 (sampleInventoryDesign.capacity 0 * x 0 - 6) = 0 ∧
      0 < inventoryStateExcess 6 (sampleInventoryDesign.capacity 0) (x 0) ∧
      (0 : ℝ) ≤ sampleInventoryDesign.capacity 0 * x 0 ∧
      0 < max 0 (sampleInventoryDesign.capacity 0 * x 0 - 0) ∧
      inventoryStateExcess 0 (sampleInventoryDesign.capacity 0) (x 0) = 0 := by
  have hcap : sampleInventoryDesign.capacity 0 = 5 := rfl
  refine ⟨wellFormed_and_feasible_sampleInventoryDesign.1,
    wellFormed_and_feasible_sampleInventoryDesign.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [inventoryStateExcess_apply, hcap] <;> norm_num

/-- Order-capacity counterexample for Section 3.2 Item 1's sign convention on
`sampleInventoryDesign`. -/
theorem exists_inventory_paper_order_sign_penalty_reversed :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 2 else 0
    sampleInventoryDesign.WellFormed ∧
      sampleInventoryDesign.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) ∧
      sampleInventoryDesign.capacity 0 * x 0 < 4 + 2 ∧
      max 0 (sampleInventoryDesign.capacity 0 * x 0 - 4 - 2) = 0 ∧
      0 < inventoryOrderExcess 4 2 (sampleInventoryDesign.capacity 0) (x 0) ∧
      (2 + 1 : ℝ) ≤ sampleInventoryDesign.capacity 0 * x 0 ∧
      0 < max 0 (sampleInventoryDesign.capacity 0 * x 0 - 2 - 1) ∧
      inventoryOrderExcess 2 1 (sampleInventoryDesign.capacity 0) (x 0) = 0 := by
  have hcap : sampleInventoryDesign.capacity 0 = 5 := rfl
  refine ⟨wellFormed_and_feasible_sampleInventoryDesign.1,
    wellFormed_and_feasible_sampleInventoryDesign.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [inventoryOrderExcess_apply, hcap] <;> norm_num

private lemma fin2_optValue_const {M N K : Type*} {S A : K → Type*}
    [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (k : K)
    (x : N → ℝ) (c : ℝ) (hge : ∀ s a, c ≤ P.immediateCost k s a x + P.discount k * c)
    (hex : ∀ s, ∃ a, P.immediateCost k s a x + P.discount k * c = c) :
    P.optValue k x = fun _ ↦ c := by
  rw [MdpDesignProgram.optValue_def]
  refine (ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt (hP.transition_kernel k) _
    (hP.discount_nonneg k) (hP.discount_lt_one k) ?_).symm
  ext s; obtain ⟨a, ha⟩ := hex s
  have hrow : ∀ a' : A k, ∑ s' : S k, P.transition k s a' s' * c = c := fun a' ↦ by
    rw [← Finset.sum_mul, (hP.transition_kernel k).sum_eq_one s a', one_mul]
  rw [ProbabilityTheory.mdpBellmanValueOp_apply]; simp_rw [hrow]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ a)).trans_eq ha)
    (Finset.le_inf' Finset.univ_nonempty _ fun a' _ ↦ hge s a')

private lemma sampleInv_immediateCost (k s a : Fin 2) :
    sampleInventoryDesign.toMdpDesignProgram.immediateCost k s a
        (Sum.elim sampleInvX sampleInvU) = if a = 0 then 2 else 24 := by
  rw [inventory_immediateCost_eq]
  have hoc : ∀ j, sampleInventoryDesign.otherCostCoeff k s a j = 0 := fun _ ↦ rfl
  simp only [Fin.sum_univ_two, sampleInvX, dotProduct, hoc, zero_mul, Finset.sum_const_zero]
  fin_cases a <;> norm_num [sampleInventoryDesign]

/-- Concrete witness on `sampleInventoryDesign` at `x = (1, 0), u = (5 / 2, 0)`. -/
theorem sampleInventoryDesign_witness :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 2 else 0
    sampleInventoryDesign.toMdpDesignProgram.IsBilevelFeasible (Sum.elim x u)
        (fun k ↦ sampleInventoryDesign.toMdpDesignProgram.optValue k (Sum.elim x u)) ∧
      inventoryDesignOnlyObj sampleInventoryDesign x u = 15 ∧
      sampleInventoryDesign.toMdpDesignProgram.designObjective (Sum.elim x u) = 65 / 3 ∧
      (∀ k : Fin 2, ∀ d : Fin 2 → Fin 2,
        sampleInventoryDesign.toMdpDesignProgram.policyValue k d (Sum.elim x u) =
          sampleInventoryDesign.toMdpDesignProgram.optValue k (Sum.elim x u) →
        ∀ s : Fin 2, d s ≠ 1) ∧
      ConcaveOn ℝ Set.univ sampleInventoryDesign.toMdpDesignProgram.designObjective := by
  have hwf := wellFormed_and_feasible_sampleInventoryDesign.1
  have hbi := (MdpDesignProgram.isBilevelFeasible_iff_eq_optValue hwf.toMdpDesignProgram
    (Sum.elim sampleInvX sampleInvU) (fun k ↦ sampleInventoryDesign.toMdpDesignProgram.optValue
      k (Sum.elim sampleInvX sampleInvU))).mpr
    ⟨wellFormed_and_feasible_sampleInventoryDesign.2, fun _ ↦ rfl⟩
  have hopt : ∀ k : Fin 2, sampleInventoryDesign.toMdpDesignProgram.optValue k
      (Sum.elim sampleInvX sampleInvU) = fun _ ↦ if k = 0 then 4 else 8 := fun k ↦
    fin2_optValue_const hwf.toMdpDesignProgram k _ _ (fun s a ↦ by
      rw [sampleInv_immediateCost]; fin_cases k <;> fin_cases a <;>
        norm_num [sampleInventoryDesign]) (fun s ↦ ⟨0, by
      rw [sampleInv_immediateCost]; fin_cases k <;> norm_num [sampleInventoryDesign]⟩)
  have hdon : inventoryDesignOnlyObj sampleInventoryDesign sampleInvX sampleInvU = 15 := by
    rw [inventoryDesignOnlyObj_apply, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [sampleInventoryDesign, sampleInvX, sampleInvU]
  have hobj : sampleInventoryDesign.toMdpDesignProgram.designObjective
      (Sum.elim sampleInvX sampleInvU) = 65 / 3 := by
    rw [inventory_designObjective_eq, hdon, Fin.sum_univ_two]
    simp_rw [MdpDesignProgram.scenarioRecourse_apply, hopt, dotProduct]
    simp only [ite_true, ite_false, one_ne_zero]
    rw [show sampleInventoryDesign.scenarioProb 0 = 1 / 3 from rfl,
      show sampleInventoryDesign.scenarioProb 1 = 2 / 3 from rfl, ← Finset.sum_mul,
      hwf.toMdpDesignProgram.sum_initDist_eq_one 0, ← Finset.sum_mul,
      hwf.toMdpDesignProgram.sum_initDist_eq_one 1]; norm_num
  refine ⟨hbi, hdon, hobj, ?_, MdpDesignProgram.concaveOn_designObjective hwf.toMdpDesignProgram⟩
  intro k d hd s
  have hbase : ∀ s' a' : Fin 2, inventoryBaseImmediateCost sampleInventoryDesign k
      sampleInvX sampleInvU s' a' = 2 + 2 * (a'.val : ℝ) := fun s' a' ↦ by
    rw [inventoryBaseImmediateCost_apply]
    have hoc : ∀ j, sampleInventoryDesign.otherCostCoeff k s' a' j = 0 := fun _ ↦ rfl
    simp only [Fin.sum_univ_two, sampleInvX, dotProduct, hoc, zero_mul, Finset.sum_const_zero]
    fin_cases a' <;> norm_num [sampleInventoryDesign]
  have hBigM : (2 - 2 : ℝ) / ((1 - sampleInventoryDesign.discount k) *
      sampleInventoryDesign.actionOrder k 1 1) < sampleInventoryDesign.orderPenaltyBigM k 1 := by
    norm_num [sampleInventoryDesign]
  change sampleInventoryDesign.toMdpDesignProgram.policyValue k d
    (Sum.elim sampleInvX sampleInvU) = sampleInventoryDesign.toMdpDesignProgram.optValue k
    (Sum.elim sampleInvX sampleInvU) at hd
  exact inventory_order_strictly_suboptimal_of_not_selected hwf k
    (fun i ↦ by fin_cases i <;> simp [sampleInvX]) (by simp [sampleInvX])
    (fun _ ↦ by norm_num [sampleInventoryDesign])
    (fun a' _ ↦ by dsimp [sampleInventoryDesign]; positivity)
    (fun _ _ ↦ by change ((0 : Fin 2).val : ℝ) = 0; simp)
    (by norm_num [sampleInventoryDesign])
    (fun s' a' ↦ by rw [hbase]; exact le_add_of_nonneg_right (by positivity))
    (fun s' ↦ by rw [hbase]; norm_num) hBigM hd s

end InventorySampleWitnesses

/-! ### 2. Item 2 Uncoupled-Dual Counterexample and Joint-Hypothesis Witnesses -/

section InventoryDualWitnesses

/-- Non-degenerate two-location (`Fin 2`, `numSelect := 1`) `InventoryDesign` instance where
action `1` orders `1` unit at unselected location `1` with cheaper base cost `0 < 1` than idle
action `0`. -/
noncomputable def dualCounterexampleDesign :
    InventoryDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  numSelect := 1
  startupCost i := if i = 0 then 10 else 12
  initInvCost i := if i = 0 then 2 else 3
  capacity i := if i = 0 then 5 else 4
  scenarioProb k := if k = 0 then 1 / 3 else 2 / 3
  transition _ s _ s' := if s' = s then 3 / 4 else 1 / 4
  fixedCost _ _ := 0
  orderUnitCost _ _ := 0
  orderPenaltyBigM _ _ := 0
  stateInv _ s i := if i = 0 then (s.val : ℝ) else 0
  actionOrder _ a i := if a = 1 ∧ i = 1 then 1 else 0
  otherCostCoeff _ _ _ _ := 0
  otherCostConst _ _ a := if a = 0 then 1 else 0
  discount k := if k = 0 then 1 / 2 else 3 / 4
  initDist k s := if k = 0 then (if s = 0 then 1 / 4 else 3 / 4) else 1 / 2

private lemma wellFormed_and_feasible_dualCounterexampleDesign :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun _ ↦ 0
    dualCounterexampleDesign.WellFormed ∧
      dualCounterexampleDesign.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) := by
  refine ⟨⟨fun k ↦ by fin_cases k <;> norm_num [dualCounterexampleDesign],
    by norm_num [dualCounterexampleDesign, Fin.sum_univ_two],
    fun k ↦ by fin_cases k <;> norm_num [dualCounterexampleDesign],
    fun k ↦ by fin_cases k <;> norm_num [dualCounterexampleDesign], fun k ↦ ?_,
    fun k s ↦ by fin_cases k <;> fin_cases s <;> norm_num [dualCounterexampleDesign],
    fun k ↦ by fin_cases k <;> norm_num [dualCounterexampleDesign, Fin.sum_univ_two]⟩, ?_⟩
  · rw [ProbabilityTheory.isMDPTransitionKernel_iff]; intro a
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩ <;> fin_cases s <;>
      first | (norm_num [dualCounterexampleDesign, Fin.sum_univ_two]; done)
            | (fin_cases s' <;> norm_num [dualCounterexampleDesign])
  · rw [InventoryDesign.isDesignFeasible_toMdpDesignProgram_iff]
    refine ⟨by norm_num [dualCounterexampleDesign, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> norm_num [dualCounterexampleDesign]⟩

private lemma dualCounterexample_immediateCost (s a : Fin 2) :
    dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s a
        (Sum.elim (fun i : Fin 2 ↦ if i = 0 then 1 else 0) (fun _ : Fin 2 ↦ 0)) =
      if a = 0 then 1 else 0 := by
  rw [inventory_immediateCost_eq]
  simp [dualCounterexampleDesign, dotProduct]

private lemma dualCounterexample_dualFeasible_iff (γ' : Fin 2 × Fin 2 → ℝ) :
    dualCounterexampleDesign.toMdpDesignProgram.IsDualMdpLPFeasible 0 (fun _ ↦ 1) γ' ↔
      (∀ s a, 0 ≤ γ' (s, a)) ∧
        γ' (0, 0) + γ' (0, 1) = 2 ∧ γ' (1, 0) + γ' (1, 1) = 2 := by
  rw [MdpDesignProgram.isDualMdpLPFeasible_iff]
  simp_rw [InventoryDesign.toMdpDesignProgram_transition,
    InventoryDesign.toMdpDesignProgram_discount]
  constructor
  · rintro ⟨hnn, hbal⟩
    have hb0 := hbal 0; have hb1 := hbal 1
    simp only [Fin.sum_univ_two, Fin.isValue, dualCounterexampleDesign] at hb0 hb1
    norm_num at hb0 hb1
    exact ⟨hnn, by linarith, by linarith⟩
  · rintro ⟨hnn, h0, h1⟩
    refine ⟨hnn, fun s ↦ ?_⟩
    fin_cases s <;>
      simp only [Fin.sum_univ_two, Fin.isValue, dualCounterexampleDesign] <;>
      norm_num <;> linarith

/-- Section 3.2 Item 2 counterexample on a non-degenerate `Fin 2`, `numSelect := 1` instance:
at `x = (1, 0), u = (0, 0)`, action `1` orders `1` unit at unselected location `1` with cheaper
base cost `0 < 1` than idle action `0`; every uncoupled dual-optimal `(γ, ρ, μ)` has `0 < γ (0, 1)`,
whereas for `M₂ > 1` every coupled dual-optimal `γ` satisfies `γ (0, 1) = 0`. -/
theorem exists_inventory_uncoupled_dual_permits_forbidden_order :
    ∃ (I : InventoryDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) (x u : Fin 2 → ℝ),
      I.numSelect = 1 ∧ I.WellFormed ∧
        I.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) ∧
        I.capacity 1 * x 1 < I.stateInv 0 0 1 + I.actionOrder 0 1 1 ∧
        (∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ → ∀ targetS : Fin 2 → ℝ, ∀ targetSA : Fin 2 → Fin 2 → ℝ,
          ∀ γ ρ μ, IsUncoupledPenaltyDualFeasible I 0 (fun _ ↦ 1) targetS targetSA (γ, ρ, μ) →
            IsMinOn (uncoupledPenaltyDualObj I M₁ M₂ 0 x u)
              {p | IsUncoupledPenaltyDualFeasible I 0 (fun _ ↦ 1) targetS targetSA p}
              (γ, ρ, μ) → 0 < γ (0, 1)) ∧
        (∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 1 < M₂ → ∀ γ,
          I.toMdpDesignProgram.IsDualMdpLPFeasible 0 (fun _ ↦ 1) γ →
          IsMinOn (coupledPenaltyDualObj I M₁ M₂ 0 x u)
            {γ' | I.toMdpDesignProgram.IsDualMdpLPFeasible 0 (fun _ ↦ 1) γ'} γ →
          γ (0, 1) = 0) := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let u : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨dualCounterexampleDesign, x, u, rfl, wellFormed_and_feasible_dualCounterexampleDesign.1,
    wellFormed_and_feasible_dualCounterexampleDesign.2, by norm_num [dualCounterexampleDesign, x],
    ?_, ?_⟩
  · intro M₁ M₂ hM₁ hM₂ targetS targetSA γ ρ μ huf humin
    have hopt := (uncoupledPenaltyDual_invariant_argmin dualCounterexampleDesign hM₁ hM₂ 0
      (fun _ ↦ 1) targetS targetSA x u γ).mp ⟨ρ, μ, huf, humin⟩
    obtain ⟨hγnn, hγ0, _⟩ := (dualCounterexample_dualFeasible_iff γ).mp hopt.1
    let γ_alt : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.2 = 0 then 0 else 2
    have halt_feas : dualCounterexampleDesign.toMdpDesignProgram.IsDualMdpLPFeasible
        0 (fun _ ↦ 1) γ_alt :=
      (dualCounterexample_dualFeasible_iff γ_alt).mpr
        ⟨fun s a ↦ by fin_cases a <;> norm_num [γ_alt], by norm_num [γ_alt], by norm_num [γ_alt]⟩
    have hle : (∑ s, ∑ a, γ (s, a) *
          dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s a (Sum.elim x u)) ≤
        ∑ s, ∑ a, γ_alt (s, a) *
          dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s a (Sum.elim x u) :=
      hopt.2 halt_feas
    simp only [Fin.sum_univ_two, Fin.isValue, x, u, dualCounterexample_immediateCost, γ_alt] at hle
    norm_num at hle
    linarith [hγnn 0 0, hγnn 1 0]
  · intro M₁ M₂ _ hM₂ γ hγ_feas hγ_min
    have haug : ∀ s a : Fin 2, augmentedInventoryCost dualCounterexampleDesign M₁ M₂ 0 s a x u =
        if a = 0 then 1 else M₂ := fun s a ↦ by
      rw [augmentedInventoryCost_apply, dualCounterexample_immediateCost]
      fin_cases s <;> fin_cases a <;>
        simp [dualCounterexampleDesign, x, inventoryStateExcess_apply, inventoryOrderExcess_apply]
    let γ_alt : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.2 = 0 then 2 else 0
    have halt_feas : dualCounterexampleDesign.toMdpDesignProgram.IsDualMdpLPFeasible
        0 (fun _ ↦ 1) γ_alt :=
      (dualCounterexample_dualFeasible_iff γ_alt).mpr
        ⟨fun s a ↦ by fin_cases a <;> norm_num [γ_alt], by norm_num [γ_alt], by norm_num [γ_alt]⟩
    have hle : coupledPenaltyDualObj dualCounterexampleDesign M₁ M₂ 0 x u γ ≤
        coupledPenaltyDualObj dualCounterexampleDesign M₁ M₂ 0 x u γ_alt := hγ_min halt_feas
    simp only [coupledPenaltyDualObj_apply, Fin.sum_univ_two, Fin.isValue, haug, γ_alt] at hle
    norm_num at hle
    obtain ⟨hγnn, hγ0, hγ1⟩ := (dualCounterexample_dualFeasible_iff γ).mp hγ_feas
    nlinarith [hγnn 0 1, hγnn 1 1]

/-- Stronger Section 3.2 Item 2 counterexample under literal equality auxiliary constraints
`ρ_s = (s_i - m_i x_i)^+`, `μ_{s,a} = (s_i + a_i - m_i x_i)^+`, and arbitrary real penalty
multipliers `M₁, M₂ : ℝ`: every uncoupled dual minimizer puts strictly positive occupancy mass on
the forbidden order. -/
theorem exists_inventory_uncoupled_eq_dual_permits_forbidden_order :
    ∃ (I : InventoryDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) (x u : Fin 2 → ℝ),
      I.numSelect = 1 ∧ I.WellFormed ∧
        I.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) ∧
        I.capacity 1 * x 1 < I.stateInv 0 0 1 + I.actionOrder 0 1 1 ∧
        (∀ M₁ M₂ : ℝ, ∀ targetS : Fin 2 → ℝ, ∀ targetSA : Fin 2 → Fin 2 → ℝ, ∀ γ ρ μ,
          IsUncoupledEqPenaltyDualFeasible I 0 (fun _ ↦ 1) targetS targetSA (γ, ρ, μ) →
          IsMinOn (uncoupledPenaltyDualObj I M₁ M₂ 0 x u)
            {p | IsUncoupledEqPenaltyDualFeasible I 0 (fun _ ↦ 1) targetS targetSA p}
            (γ, ρ, μ) →
          0 < γ (0, 1)) := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let u : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨dualCounterexampleDesign, x, u, rfl, wellFormed_and_feasible_dualCounterexampleDesign.1,
    wellFormed_and_feasible_dualCounterexampleDesign.2, by norm_num [dualCounterexampleDesign, x],
    ?_⟩
  intro M₁ M₂ targetS targetSA γ ρ μ huf humin
  have hopt := (uncoupledEqPenaltyDual_invariant_argmin dualCounterexampleDesign M₁ M₂ 0
    (fun _ ↦ 1) targetS targetSA x u γ).mp ⟨ρ, μ, huf, humin⟩
  obtain ⟨hγnn, hγ0, _⟩ := (dualCounterexample_dualFeasible_iff γ).mp hopt.1
  let γ_alt : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.2 = 0 then 0 else 2
  have halt_feas : dualCounterexampleDesign.toMdpDesignProgram.IsDualMdpLPFeasible
      0 (fun _ ↦ 1) γ_alt :=
    (dualCounterexample_dualFeasible_iff γ_alt).mpr
      ⟨fun s a ↦ by fin_cases a <;> norm_num [γ_alt], by norm_num [γ_alt], by norm_num [γ_alt]⟩
  have hle : (∑ s, ∑ a, γ (s, a) *
        dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s a (Sum.elim x u)) ≤
      ∑ s, ∑ a, γ_alt (s, a) *
        dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s a (Sum.elim x u) :=
    hopt.2 halt_feas
  simp only [Fin.sum_univ_two, Fin.isValue, x, u, dualCounterexample_immediateCost, γ_alt] at hle
  norm_num at hle
  linarith [hγnn 0 0, hγnn 1 0]

/-- Joint-hypothesis witness directly applying `coupledPenaltyDual_eq_zero_of_order_violation`
on a genuine 2-location (`Fin 2`, `numSelect := 1`), 2-state (`Fin 2`), 2-action (`Fin 2`)
`InventoryDesign`. -/
theorem witness_coupledPenaltyDual_order_violation :
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let d₀ : Fin 2 → Fin 2 := fun _ ↦ 0
    let M₁ : ℝ := 1
    let M₂ : ℝ := 3
    let L : ℝ := 0
    let U : ℝ := 1
    ∃ (I : InventoryDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (x u : Fin 2 → ℝ) (γ : Fin 2 × Fin 2 → ℝ),
      I.numSelect = 1 ∧ I.WellFormed ∧
        I.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) ∧
        I.toMdpDesignProgram.IsDualMdpLPFeasible 0 w γ ∧
        IsMinOn (coupledPenaltyDualObj I M₁ M₂ 0 x u)
          {γ' | I.toMdpDesignProgram.IsDualMdpLPFeasible 0 w γ'} γ ∧
        (∀ i, I.stateInv 0 0 i + I.actionOrder 0 0 i ≤ I.capacity i * x i) ∧
        (∀ s'', I.transition 0 0 0 s'' ≠ 0 → ∀ i, I.stateInv 0 s'' i ≤ I.capacity i * x i) ∧
        I.toMdpDesignProgram.immediateCost 0 0 0 (Sum.elim x u) ≤ U ∧
        (∀ s', (∀ i, I.stateInv 0 s' i ≤ I.capacity i * x i) →
          (∀ i, I.stateInv 0 s' i + I.actionOrder 0 (d₀ s') i ≤ I.capacity i * x i) ∧
          (∀ s'', I.transition 0 s' (d₀ s') s'' ≠ 0 →
            ∀ i, I.stateInv 0 s'' i ≤ I.capacity i * x i) ∧
          I.toMdpDesignProgram.immediateCost 0 s' (d₀ s') (Sum.elim x u) ≤ U) ∧
        (∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost 0 s' a' (Sum.elim x u)) ∧
        ((U - L) / (1 - I.discount 0) <
          M₂ * ∑ i : Fin 2, inventoryOrderExcess (I.stateInv 0 0 i) (I.actionOrder 0 1 i)
            (I.capacity i) (x i)) ∧
        γ (0, 1) = 0 := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let u : Fin 2 → ℝ := fun _ ↦ 0
  let γ : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.2 = 0 then 2 else 0
  have hwf := wellFormed_and_feasible_dualCounterexampleDesign.1
  have hfeas := wellFormed_and_feasible_dualCounterexampleDesign.2
  have hγ_feas : dualCounterexampleDesign.toMdpDesignProgram.IsDualMdpLPFeasible
      0 (fun _ ↦ 1) γ :=
    (dualCounterexample_dualFeasible_iff γ).mpr
      ⟨fun s a ↦ by fin_cases a <;> norm_num [γ], by norm_num [γ], by norm_num [γ]⟩
  have hγ_min : IsMinOn (coupledPenaltyDualObj dualCounterexampleDesign 1 3 0 x u)
      {γ' | dualCounterexampleDesign.toMdpDesignProgram.IsDualMdpLPFeasible 0 (fun _ ↦ 1) γ'}
      γ := by
    intro γ' hγ'
    obtain ⟨hγ'nn, hγ'0, hγ'1⟩ := (dualCounterexample_dualFeasible_iff γ').mp hγ'
    have haug : ∀ s a : Fin 2,
        augmentedInventoryCost dualCounterexampleDesign 1 3 0 s a x u =
          if a = 0 then 1 else 3 := fun s a ↦ by
      rw [augmentedInventoryCost_apply, dualCounterexample_immediateCost]
      fin_cases s <;> fin_cases a <;>
        simp [dualCounterexampleDesign, x, inventoryStateExcess_apply, inventoryOrderExcess_apply]
    simp only [coupledPenaltyDualObj_apply, Fin.sum_univ_two, Fin.isValue, haug, γ]
    norm_num; linarith [hγ'nn 0 1, hγ'nn 1 1]
  have ha₀_ord : ∀ i : Fin 2, dualCounterexampleDesign.stateInv 0 0 i +
      dualCounterexampleDesign.actionOrder 0 0 i ≤ dualCounterexampleDesign.capacity i * x i :=
    fun i ↦ by fin_cases i <;> norm_num [dualCounterexampleDesign, x]
  have ha₀_next : ∀ s'' : Fin 2, dualCounterexampleDesign.transition 0 0 0 s'' ≠ 0 →
      ∀ i : Fin 2, dualCounterexampleDesign.stateInv 0 s'' i ≤
        dualCounterexampleDesign.capacity i * x i :=
    fun s'' _ i ↦ by fin_cases s'' <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x]
  have ha₀_cost : dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 0 0
      (Sum.elim x u) ≤ 1 := by
    rw [dualCounterexample_immediateCost]; norm_num
  have hd₀ : ∀ s' : Fin 2, (∀ i, dualCounterexampleDesign.stateInv 0 s' i ≤
        dualCounterexampleDesign.capacity i * x i) →
      (∀ i, dualCounterexampleDesign.stateInv 0 s' i +
        dualCounterexampleDesign.actionOrder 0 0 i ≤ dualCounterexampleDesign.capacity i * x i) ∧
      (∀ s'', dualCounterexampleDesign.transition 0 s' 0 s'' ≠ 0 →
        ∀ i, dualCounterexampleDesign.stateInv 0 s'' i ≤
          dualCounterexampleDesign.capacity i * x i) ∧
      dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s' 0 (Sum.elim x u) ≤ 1 :=
    fun s' _ ↦ ⟨fun i ↦ by fin_cases s' <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x],
      fun s'' _ i ↦ by fin_cases s'' <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x],
      by rw [dualCounterexample_immediateCost]; norm_num⟩
  have hL : ∀ s' a' : Fin 2, (0 : ℝ) ≤
      dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s' a' (Sum.elim x u) :=
    fun s' a' ↦ by rw [dualCounterexample_immediateCost]; fin_cases a' <;> norm_num
  have hthr : ((1 : ℝ) - 0) / (1 - dualCounterexampleDesign.discount 0) <
      3 * ∑ i : Fin 2, inventoryOrderExcess (dualCounterexampleDesign.stateInv 0 0 i)
        (dualCounterexampleDesign.actionOrder 0 1 i) (dualCounterexampleDesign.capacity i) (x i)
          := by
    simp only [Fin.sum_univ_two, Fin.isValue, dualCounterexampleDesign, x,
      inventoryOrderExcess_apply]
    norm_num
  exact ⟨dualCounterexampleDesign, x, u, γ, rfl, hwf, hfeas, hγ_feas, hγ_min, ha₀_ord, ha₀_next,
    ha₀_cost, hd₀, hL, hthr, coupledPenaltyDual_eq_zero_of_order_violation hwf zero_le_one
      (by norm_num) 0 (fun _ ↦ zero_le_one) x u hγ_feas hγ_min ha₀_ord ha₀_next ha₀_cost hd₀ hL
      hthr⟩

/-- Non-degenerate two-location (`Fin 2`, `numSelect := 1`) `InventoryDesign` instance where state
`0` is capacity-feasible, state `1` violates capacity at unselected location `1`, action `0` stays
in state `0`, and action `1` transitions to state `1`. -/
noncomputable def stateViolationWitnessDesign :
    InventoryDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  numSelect := 1
  startupCost i := if i = 0 then 10 else 12
  initInvCost i := if i = 0 then 2 else 3
  capacity i := if i = 0 then 5 else 4
  scenarioProb k := if k = 0 then 1 / 3 else 2 / 3
  transition _ _ a s' := if a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)
  fixedCost _ i := if i = 0 then 1 else 2
  orderUnitCost _ i := if i = 0 then 2 else 3
  orderPenaltyBigM _ _ := 20
  stateInv _ s i := if s = 1 ∧ i = 1 then 1 else 0
  actionOrder _ _ _ := 0
  otherCostCoeff _ _ _ _ := 0
  otherCostConst _ _ a := if a = 0 then 1 else 0
  discount k := if k = 0 then 1 / 2 else 3 / 4
  initDist k s := if k = 0 then (if s = 0 then 1 else 0) else 1 / 2

private lemma wellFormed_and_feasible_stateViolationWitnessDesign :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun _ ↦ 0
    stateViolationWitnessDesign.WellFormed ∧
      stateViolationWitnessDesign.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) := by
  refine ⟨⟨fun k ↦ by fin_cases k <;> norm_num [stateViolationWitnessDesign],
    by norm_num [stateViolationWitnessDesign, Fin.sum_univ_two],
    fun k ↦ by fin_cases k <;> norm_num [stateViolationWitnessDesign],
    fun k ↦ by fin_cases k <;> norm_num [stateViolationWitnessDesign], fun k ↦ ?_,
    fun k s ↦ by fin_cases k <;> fin_cases s <;> norm_num [stateViolationWitnessDesign],
    fun k ↦ by fin_cases k <;> norm_num [stateViolationWitnessDesign, Fin.sum_univ_two]⟩, ?_⟩
  · rw [ProbabilityTheory.isMDPTransitionKernel_iff]; intro a
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩ <;> fin_cases a <;>
      first | (norm_num [stateViolationWitnessDesign, Fin.sum_univ_two]; done)
            | (fin_cases s' <;> norm_num [stateViolationWitnessDesign])
  · rw [InventoryDesign.isDesignFeasible_toMdpDesignProgram_iff]
    refine ⟨by norm_num [stateViolationWitnessDesign, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> norm_num [stateViolationWitnessDesign]⟩

private lemma stateViolation_immediateCost (s a : Fin 2) :
    stateViolationWitnessDesign.toMdpDesignProgram.immediateCost 0 s a
        (Sum.elim (fun i : Fin 2 ↦ if i = 0 then 1 else 0) (fun _ : Fin 2 ↦ 0)) =
      if a = 0 then 2 else 1 := by
  rw [inventory_immediateCost_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, stateViolationWitnessDesign, dotProduct]
  fin_cases a <;> norm_num

/-- Joint-hypothesis witness directly applying `coupledPenaltyDual_eq_zero_of_state_violation`
on a genuine 2-location (`Fin 2`, `numSelect := 1`), 2-state (`Fin 2`), 2-action (`Fin 2`)
`InventoryDesign` where state `0` is within capacity (`w 0 = 1, w 1 = 0`), state `1` violates
capacity at unselected location `1`, action `0` stays in state `0`, and action `1` transitions from
state `0` to state `1`. -/
theorem witness_coupledPenaltyDual_state_violation :
    let w : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
    let d₀ : Fin 2 → Fin 2 := fun _ ↦ 0
    let M₁ : ℝ := 5
    let M₂ : ℝ := 1
    let L : ℝ := 1
    let U : ℝ := 2
    ∃ (I : InventoryDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (x u : Fin 2 → ℝ) (γ : Fin 2 × Fin 2 → ℝ),
      I.numSelect = 1 ∧ I.WellFormed ∧
        I.toMdpDesignProgram.IsDesignFeasible (Sum.elim x u) ∧
        (∀ s', 0 ≤ w s') ∧
        (∀ s', w s' ≠ 0 → ∀ i, I.stateInv 0 s' i ≤ I.capacity i * x i) ∧
        I.toMdpDesignProgram.IsDualMdpLPFeasible 0 w γ ∧
        IsMinOn (coupledPenaltyDualObj I M₁ M₂ 0 x u)
          {γ' | I.toMdpDesignProgram.IsDualMdpLPFeasible 0 w γ'} γ ∧
        (∀ s', (∀ i, I.stateInv 0 s' i ≤ I.capacity i * x i) →
          (∀ i, I.stateInv 0 s' i + I.actionOrder 0 (d₀ s') i ≤ I.capacity i * x i) ∧
          (∀ s'', I.transition 0 s' (d₀ s') s'' ≠ 0 →
            ∀ i, I.stateInv 0 s'' i ≤ I.capacity i * x i) ∧
          I.toMdpDesignProgram.immediateCost 0 s' (d₀ s') (Sum.elim x u) ≤ U) ∧
        (∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost 0 s' a' (Sum.elim x u)) ∧
        (∀ s', (∀ i, I.stateInv 0 s' i ≤ I.capacity i * x i) → ∀ a',
          (∃ s'', I.transition 0 s' a' s'' ≠ 0 ∧ ¬ ∀ i, I.stateInv 0 s'' i ≤ I.capacity i * x i) →
          (U - L) / (1 - I.discount 0) <
            M₂ * ∑ i : Fin 2, inventoryOrderExcess (I.stateInv 0 s' i) (I.actionOrder 0 a' i)
                (I.capacity i) (x i) +
              I.discount 0 * ∑ s'', if ∀ i, I.stateInv 0 s'' i ≤ I.capacity i * x i then 0 else
                I.transition 0 s' a' s'' *
                  (M₁ * ∑ i : Fin 2, inventoryStateExcess (I.stateInv 0 s'' i)
                    (I.capacity i) (x i))) ∧
        (∃ i, I.capacity i * x i < I.stateInv 0 1 i) ∧
        (∀ a : Fin 2, γ (1, a) = 0) := by
  let w : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let u : Fin 2 → ℝ := fun _ ↦ 0
  let γ : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa = (0, 0) then 2 else 0
  have hwf := wellFormed_and_feasible_stateViolationWitnessDesign.1
  have hfeas := wellFormed_and_feasible_stateViolationWitnessDesign.2
  have hw : ∀ s' : Fin 2, 0 ≤ w s' := fun s' ↦ by fin_cases s' <;> norm_num [w]
  have hw_ok : ∀ s' : Fin 2, w s' ≠ 0 → ∀ i : Fin 2,
      stateViolationWitnessDesign.stateInv 0 s' i ≤ stateViolationWitnessDesign.capacity i * x i :=
    fun s' hs' i ↦ by fin_cases s' <;> fin_cases i <;> simp_all [w, stateViolationWitnessDesign, x]
  have hdual_iff : ∀ γ' : Fin 2 × Fin 2 → ℝ,
      stateViolationWitnessDesign.toMdpDesignProgram.IsDualMdpLPFeasible 0 w γ' ↔
        (∀ s a, 0 ≤ γ' (s, a)) ∧
          γ' (0, 0) + 2 * γ' (0, 1) - γ' (1, 0) = 2 ∧
          2 * γ' (1, 0) + γ' (1, 1) - γ' (0, 1) = 0 := fun γ' ↦ by
    rw [MdpDesignProgram.isDualMdpLPFeasible_iff]
    simp_rw [InventoryDesign.toMdpDesignProgram_transition,
      InventoryDesign.toMdpDesignProgram_discount]
    constructor
    · rintro ⟨hnn, hbal⟩
      have hb0 := hbal 0; have hb1 := hbal 1
      simp only [Fin.sum_univ_two, Fin.isValue, stateViolationWitnessDesign, w] at hb0 hb1
      norm_num at hb0 hb1
      exact ⟨hnn, by linarith, by linarith⟩
    · rintro ⟨hnn, h0, h1⟩
      refine ⟨hnn, fun s ↦ ?_⟩
      fin_cases s <;>
        simp only [Fin.sum_univ_two, Fin.isValue, stateViolationWitnessDesign, w] <;>
        norm_num <;> linarith
  have hγ_feas : stateViolationWitnessDesign.toMdpDesignProgram.IsDualMdpLPFeasible 0 w γ :=
    (hdual_iff γ).mpr ⟨fun s a ↦ by fin_cases s <;> fin_cases a <;> norm_num [γ],
      by norm_num [γ], by norm_num [γ]⟩
  have hγ_min : IsMinOn (coupledPenaltyDualObj stateViolationWitnessDesign 5 1 0 x u)
      {γ' | stateViolationWitnessDesign.toMdpDesignProgram.IsDualMdpLPFeasible 0 w γ'} γ := by
    intro γ' hγ'
    obtain ⟨hγ'nn, hγ'0, hγ'1⟩ := (hdual_iff γ').mp hγ'
    have haug : ∀ s a : Fin 2,
        augmentedInventoryCost stateViolationWitnessDesign 5 1 0 s a x u =
          (if a = 0 then 2 else 1) + (if s = 0 then 0 else 6) := fun s a ↦ by
      rw [augmentedInventoryCost_apply, stateViolation_immediateCost]
      fin_cases s <;> fin_cases a <;>
        simp [stateViolationWitnessDesign, x, inventoryStateExcess_apply,
          inventoryOrderExcess_apply] <;> norm_num
    simp only [coupledPenaltyDualObj_apply, Fin.sum_univ_two, Fin.isValue, haug, γ]
    norm_num
    linarith [hγ'nn 1 0, hγ'nn 1 1]
  have hd₀ : ∀ s' : Fin 2, (∀ i, stateViolationWitnessDesign.stateInv 0 s' i ≤
        stateViolationWitnessDesign.capacity i * x i) →
      (∀ i, stateViolationWitnessDesign.stateInv 0 s' i +
        stateViolationWitnessDesign.actionOrder 0 0 i ≤
          stateViolationWitnessDesign.capacity i * x i) ∧
      (∀ s'', stateViolationWitnessDesign.transition 0 s' 0 s'' ≠ 0 →
        ∀ i, stateViolationWitnessDesign.stateInv 0 s'' i ≤
          stateViolationWitnessDesign.capacity i * x i) ∧
      stateViolationWitnessDesign.toMdpDesignProgram.immediateCost 0 s' 0 (Sum.elim x u) ≤ 2 := by
    intro s' hs'
    refine ⟨fun i ↦ by simpa [stateViolationWitnessDesign] using hs' i, fun s'' hs'' i ↦ ?_,
      by rw [stateViolation_immediateCost]; norm_num⟩
    fin_cases s'' <;> fin_cases i <;> simp_all [stateViolationWitnessDesign, x]
  have hL : ∀ s' a' : Fin 2, (1 : ℝ) ≤
      stateViolationWitnessDesign.toMdpDesignProgram.immediateCost 0 s' a' (Sum.elim x u) :=
    fun s' a' ↦ by rw [stateViolation_immediateCost]; fin_cases a' <;> norm_num
  have hExit : ∀ s' : Fin 2, (∀ i, stateViolationWitnessDesign.stateInv 0 s' i ≤
        stateViolationWitnessDesign.capacity i * x i) → ∀ a' : Fin 2,
      (∃ s'', stateViolationWitnessDesign.transition 0 s' a' s'' ≠ 0 ∧
        ¬ ∀ i, stateViolationWitnessDesign.stateInv 0 s'' i ≤
          stateViolationWitnessDesign.capacity i * x i) →
      ((2 : ℝ) - 1) / (1 - stateViolationWitnessDesign.discount 0) <
        1 * ∑ i : Fin 2, inventoryOrderExcess (stateViolationWitnessDesign.stateInv 0 s' i)
            (stateViolationWitnessDesign.actionOrder 0 a' i)
            (stateViolationWitnessDesign.capacity i) (x i) +
          stateViolationWitnessDesign.discount 0 * ∑ s'',
            if ∀ i, stateViolationWitnessDesign.stateInv 0 s'' i ≤
              stateViolationWitnessDesign.capacity i * x i then 0 else
              stateViolationWitnessDesign.transition 0 s' a' s'' *
                (5 * ∑ i : Fin 2,
                  inventoryStateExcess (stateViolationWitnessDesign.stateInv 0 s'' i)
                  (stateViolationWitnessDesign.capacity i) (x i)) := by
    intro s' hs' a' ⟨s'', hp0, hs''_bad⟩
    have hs'0 : s' = 0 := by
      by_contra hne; have h1 : s' = 1 := by omega
      have hbad := hs' 1; simp [h1, stateViolationWitnessDesign, x] at hbad; norm_num at hbad
    have ha'1 : a' = 1 := by
      by_contra hne; have h0 : a' = 0 := by omega
      have hs''0 : s'' = 0 := by
        by_contra hne'; have h1 : s'' = 1 := by omega
        simp [h0, h1, stateViolationWitnessDesign] at hp0
      exact hs''_bad fun i ↦ by fin_cases i <;> norm_num [hs''0, stateViolationWitnessDesign, x]
    subst hs'0 ha'1
    simp only [Fin.sum_univ_two, Fin.isValue, stateViolationWitnessDesign, x,
      inventoryStateExcess_apply, inventoryOrderExcess_apply]
    norm_num
  have hs_bad : ∃ i : Fin 2, stateViolationWitnessDesign.capacity i * x i <
      stateViolationWitnessDesign.stateInv 0 1 i :=
    ⟨1, by norm_num [stateViolationWitnessDesign, x]⟩
  refine ⟨stateViolationWitnessDesign, x, u, γ, rfl, hwf, hfeas, hw, hw_ok, hγ_feas, hγ_min,
    hd₀, hL, hExit, hs_bad, coupledPenaltyDual_eq_zero_of_state_violation hwf (by norm_num)
      zero_le_one 0 hw x u hw_ok hγ_feas hγ_min hd₀ hL (fun s' hs' a' ha' ↦ ?_) hs_bad⟩
  refine (hExit s' hs' a' ha').trans_eq ?_
  congr 2; exact Finset.sum_congr rfl fun s'' _ ↦ by congr 1

/-- Primal Item 1 order-suppression witness on `dualCounterexampleDesign` at `x = (1, 0)`,
`u = (0, 0)`: `augmentedInventoryCost` matches `immediateCost` on all feasible pairs `(s, 0)`,
and `augmentedInventory_order_strictly_suboptimal` forces `d s ≠ 1` for every optimal policy. -/
theorem witness_augmentedInventory_order_suppression :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun _ ↦ 0
    (∀ k s : Fin 2, augmentedInventoryCost dualCounterexampleDesign 1 3 k s 0 x u =
        dualCounterexampleDesign.toMdpDesignProgram.immediateCost k s 0 (Sum.elim x u)) ∧
      (∀ d : Fin 2 → Fin 2,
        ProbabilityTheory.mdpPolicyValue (dualCounterexampleDesign.transition 0)
            (fun s' a' ↦ augmentedInventoryCost dualCounterexampleDesign 1 3 0 s' a' x u)
            (dualCounterexampleDesign.discount 0)
            (ProbabilityTheory.deterministicPolicyMatrix d) =
          ProbabilityTheory.mdpOptimalValue (dualCounterexampleDesign.transition 0)
            (fun s' a' ↦ augmentedInventoryCost dualCounterexampleDesign 1 3 0 s' a' x u)
            (dualCounterexampleDesign.discount 0) →
        ∀ s : Fin 2, d s ≠ 1) := by
  intro x u
  refine ⟨fun k s ↦ augmentedInventoryCost_eq_of_feasible dualCounterexampleDesign 1 3 k s 0
    (fun i ↦ by fin_cases s <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x])
    (fun i ↦ by fin_cases s <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x]),
    fun d hd s ↦ ?_⟩
  have hwf := wellFormed_and_feasible_dualCounterexampleDesign.1
  have ha₀_ord : ∀ i : Fin 2, dualCounterexampleDesign.stateInv 0 s i +
      dualCounterexampleDesign.actionOrder 0 0 i ≤ dualCounterexampleDesign.capacity i * x i :=
    fun i ↦ by fin_cases s <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x]
  have ha₀_next : ∀ s'' : Fin 2, dualCounterexampleDesign.transition 0 s 0 s'' ≠ 0 →
      ∀ i : Fin 2, dualCounterexampleDesign.stateInv 0 s'' i ≤
        dualCounterexampleDesign.capacity i * x i :=
    fun s'' _ i ↦ by fin_cases s'' <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x]
  have ha₀_cost : dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s 0
      (Sum.elim x u) ≤ 1 := by
    rw [dualCounterexample_immediateCost]; norm_num
  have hd₀ : ∀ s' : Fin 2, (∀ i, dualCounterexampleDesign.stateInv 0 s' i ≤
        dualCounterexampleDesign.capacity i * x i) →
      (∀ i, dualCounterexampleDesign.stateInv 0 s' i +
        dualCounterexampleDesign.actionOrder 0 0 i ≤ dualCounterexampleDesign.capacity i * x i) ∧
      (∀ s'', dualCounterexampleDesign.transition 0 s' 0 s'' ≠ 0 →
        ∀ i, dualCounterexampleDesign.stateInv 0 s'' i ≤
          dualCounterexampleDesign.capacity i * x i) ∧
      dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s' 0 (Sum.elim x u) ≤ 1 :=
    fun s' _ ↦ ⟨fun i ↦ by fin_cases s' <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x],
      fun s'' _ i ↦ by fin_cases s'' <;> fin_cases i <;> norm_num [dualCounterexampleDesign, x],
      by rw [dualCounterexample_immediateCost]; norm_num⟩
  have hL : ∀ s' a' : Fin 2, (0 : ℝ) ≤
      dualCounterexampleDesign.toMdpDesignProgram.immediateCost 0 s' a' (Sum.elim x u) :=
    fun s' a' ↦ by rw [dualCounterexample_immediateCost]; fin_cases a' <;> norm_num
  have hthr : ((1 : ℝ) - 0) / (1 - dualCounterexampleDesign.discount 0) <
      3 * ∑ i : Fin 2, inventoryOrderExcess (dualCounterexampleDesign.stateInv 0 s i)
        (dualCounterexampleDesign.actionOrder 0 1 i) (dualCounterexampleDesign.capacity i) (x i)
          := by
    fin_cases s <;>
      simp only [Fin.sum_univ_two, Fin.isValue, dualCounterexampleDesign, x,
        inventoryOrderExcess_apply] <;>
      norm_num
  exact augmentedInventory_order_strictly_suboptimal dualCounterexampleDesign hwf zero_le_one
    (by norm_num) 0 x u hd ha₀_ord ha₀_next ha₀_cost hd₀ hL hthr

/-- Primal Item 1 state-violation avoidance witness on `stateViolationWitnessDesign` at
`x = (1, 0)`, `u = (0, 0)`: `augmentedInventoryCost` matches `immediateCost` at feasible `(0, 0)`,
and `augmentedInventory_state_violation_avoided` prevents transitions from state `0` to infeasible
state `1`. -/
theorem witness_augmentedInventory_state_suppression :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun _ ↦ 0
    (∀ k : Fin 2, augmentedInventoryCost stateViolationWitnessDesign 5 1 k 0 0 x u =
        stateViolationWitnessDesign.toMdpDesignProgram.immediateCost k 0 0 (Sum.elim x u)) ∧
      (∀ d : Fin 2 → Fin 2,
        ProbabilityTheory.mdpPolicyValue (stateViolationWitnessDesign.transition 0)
            (fun s' a' ↦ augmentedInventoryCost stateViolationWitnessDesign 5 1 0 s' a' x u)
            (stateViolationWitnessDesign.discount 0)
            (ProbabilityTheory.deterministicPolicyMatrix d) =
          ProbabilityTheory.mdpOptimalValue (stateViolationWitnessDesign.transition 0)
            (fun s' a' ↦ augmentedInventoryCost stateViolationWitnessDesign 5 1 0 s' a' x u)
            (stateViolationWitnessDesign.discount 0) →
        ∀ s'' : Fin 2, stateViolationWitnessDesign.transition 0 0 (d 0) s'' ≠ 0 →
          ∀ i : Fin 2, stateViolationWitnessDesign.stateInv 0 s'' i ≤
            stateViolationWitnessDesign.capacity i * x i) := by
  intro x u
  refine ⟨fun k ↦ augmentedInventoryCost_eq_of_feasible stateViolationWitnessDesign 5 1 k 0 0
    (fun i ↦ by fin_cases i <;> norm_num [stateViolationWitnessDesign, x])
    (fun i ↦ by fin_cases i <;> norm_num [stateViolationWitnessDesign, x]),
    fun d hd s'' hs'' i ↦ ?_⟩
  have hwf := wellFormed_and_feasible_stateViolationWitnessDesign.1
  have hs0 : ∀ i : Fin 2, stateViolationWitnessDesign.stateInv 0 0 i ≤
      stateViolationWitnessDesign.capacity i * x i :=
    fun i ↦ by fin_cases i <;> norm_num [stateViolationWitnessDesign, x]
  have hd₀ : ∀ s' : Fin 2, (∀ i, stateViolationWitnessDesign.stateInv 0 s' i ≤
        stateViolationWitnessDesign.capacity i * x i) →
      (∀ i, stateViolationWitnessDesign.stateInv 0 s' i +
        stateViolationWitnessDesign.actionOrder 0 0 i ≤
          stateViolationWitnessDesign.capacity i * x i) ∧
      (∀ s'', stateViolationWitnessDesign.transition 0 s' 0 s'' ≠ 0 →
        ∀ i, stateViolationWitnessDesign.stateInv 0 s'' i ≤
          stateViolationWitnessDesign.capacity i * x i) ∧
      stateViolationWitnessDesign.toMdpDesignProgram.immediateCost 0 s' 0 (Sum.elim x u) ≤ 2 := by
    intro s' hs'
    refine ⟨fun i ↦ by simpa [stateViolationWitnessDesign] using hs' i, fun s''' _ j ↦ ?_,
      by rw [stateViolation_immediateCost]; norm_num⟩
    fin_cases s''' <;> fin_cases j <;> simp_all [stateViolationWitnessDesign, x]
  have hL : ∀ s' a' : Fin 2, (1 : ℝ) ≤
      stateViolationWitnessDesign.toMdpDesignProgram.immediateCost 0 s' a' (Sum.elim x u) :=
    fun s' a' ↦ by rw [stateViolation_immediateCost]; fin_cases a' <;> norm_num
  have hExit : ∀ a' : Fin 2,
      (∃ s'', stateViolationWitnessDesign.transition 0 0 a' s'' ≠ 0 ∧
        ¬ ∀ i, stateViolationWitnessDesign.stateInv 0 s'' i ≤
          stateViolationWitnessDesign.capacity i * x i) →
      ((2 : ℝ) - 1) / (1 - stateViolationWitnessDesign.discount 0) <
        1 * ∑ i : Fin 2, inventoryOrderExcess (stateViolationWitnessDesign.stateInv 0 0 i)
            (stateViolationWitnessDesign.actionOrder 0 a' i)
            (stateViolationWitnessDesign.capacity i) (x i) +
          stateViolationWitnessDesign.discount 0 * ∑ s'',
            if ∀ i, stateViolationWitnessDesign.stateInv 0 s'' i ≤
              stateViolationWitnessDesign.capacity i * x i then 0 else
              stateViolationWitnessDesign.transition 0 0 a' s'' *
                (5 * ∑ i : Fin 2,
                  inventoryStateExcess (stateViolationWitnessDesign.stateInv 0 s'' i)
                  (stateViolationWitnessDesign.capacity i) (x i)) := by
    intro a' ⟨s₁, hp0, hs₁_bad⟩
    have ha'1 : a' = 1 := by
      by_contra hne; have h0 : a' = 0 := by omega
      have hs₁0 : s₁ = 0 := by
        by_contra hne'; have h1 : s₁ = 1 := by omega
        simp [h0, h1, stateViolationWitnessDesign] at hp0
      exact hs₁_bad fun j ↦ by fin_cases j <;> norm_num [hs₁0, stateViolationWitnessDesign, x]
    subst ha'1
    simp only [Fin.sum_univ_two, Fin.isValue, stateViolationWitnessDesign, x,
      inventoryStateExcess_apply, inventoryOrderExcess_apply]
    norm_num
  exact augmentedInventory_state_violation_avoided stateViolationWitnessDesign hwf (by norm_num)
    zero_le_one 0 x u hd hs0 (d₀ := fun _ ↦ 0) hd₀ hL
    (fun a' ha' ↦ (hExit a' ha').trans_eq (by
      congr 2; exact Finset.sum_congr rfl fun s''' _ ↦ by congr 1))
    s'' hs'' i

end InventoryDualWitnesses
end Papers.arxiv_2304_03765
