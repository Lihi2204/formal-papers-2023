module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Brown, Saumya Sinha, Andrew Schaefer,
   "Markov Decision Process Design: A Framework for Integrating Strategic and Operational
   Decisions", arXiv:2304.03765 (v1), https://arxiv.org/abs/2304.03765v1. Original paper
   copyright (c) 2023 Seth Brown, Saumya Sinha, and Andrew J. Schaefer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03765.MipReformulation

/-!
# Markov Decision Process Design: Concrete Mixed-Integer Witness Evaluations

Consolidates the concrete non-degenerate mixed-integer witness `sampleMixedIntProgram` at
`sampleFeasiblePoint = (3 / 2, 1)` across Sections 2, 2.1, and 2.2 of Seth Brown, Saumya Sinha,
and Andrew Schaefer, *Markov Decision Process Design: A Framework for Integrating Strategic and
Operational Decisions* (`arXiv:2304.03765v1`,
`main-notemplate.tex`), built on
`Papers.arxiv_2304_03765.MipReformulation`:

1. **Instance and feasibility (Section 2)**: `sampleMixedIntProgram`, `sampleFeasiblePoint`,
   `wellFormed_sampleMixedIntProgram`, `isDesignFeasible_sampleMixedIntProgram`, and
   `sampleFeasiblePoint_notMem_intPoints`.
2. **Section 2 value, Bellman LP, concavity, and two-stage evaluations**:
   `sampleMixedIntProgram_optValue_zero`, `sampleMixedIntProgram_bellmanLPArgmax_zero`,
   `concaveOn_designObjective_sampleMixedIntProgram`, and
   `sampleMixedIntProgram_twoStageObjective`.
3. **Section 2.1 bilevel evaluations**: `sampleMixedIntProgram_optValue_one`,
   `sampleMixedIntProgram_designObjective`, `isBilevelFeasible_sampleMixedIntProgram`,
   `isSingleFollowerBilevelFeasible_sampleMixedIntProgram`,
   `optimisticBilevelObj_eq_pessimisticBilevelObj_sampleMixedIntProgram`, and
   `sampleMixedIntProgram_singleFollowerOptimistic_eq`.
4. **Section 2.2 Big-$M$ MIP evaluations**: `sampleMixedIntProgram_mipReform` (uniform Big-$M$
   constants), `sampleMixedIntProgram_mipReform_stateBounds` (state-dependent Big-$M$
   parameters `stateMaxVisitBound` and `stateMaxOutcomeBound`), and
   `sampleMixedIntProgram_mipReform_stateMinMaxBounds` (signed state-dependent Big-$M$
   parameters `stateMaxVisitBound` and `stateMaxOutcomeBound - stateMinOutcomeBound` with
   `Optimization.BigMUpper`).

## Main declarations

- `Papers.arxiv_2304_03765.sampleMixedIntProgram`,
  `Papers.arxiv_2304_03765.sampleFeasiblePoint`.
- `Papers.arxiv_2304_03765.wellFormed_sampleMixedIntProgram`,
  `Papers.arxiv_2304_03765.isDesignFeasible_sampleMixedIntProgram`,
  `Papers.arxiv_2304_03765.sampleFeasiblePoint_notMem_intPoints`.
- `Papers.arxiv_2304_03765.sampleMixedIntProgram_optValue_zero`,
  `Papers.arxiv_2304_03765.sampleMixedIntProgram_bellmanLPArgmax_zero`,
  `Papers.arxiv_2304_03765.concaveOn_designObjective_sampleMixedIntProgram`,
  `Papers.arxiv_2304_03765.sampleMixedIntProgram_twoStageObjective`.
- `Papers.arxiv_2304_03765.sampleMixedIntProgram_optValue_one`,
  `Papers.arxiv_2304_03765.sampleMixedIntProgram_designObjective`,
  `Papers.arxiv_2304_03765.isBilevelFeasible_sampleMixedIntProgram`,
  `Papers.arxiv_2304_03765.isSingleFollowerBilevelFeasible_sampleMixedIntProgram`,
  `Papers.arxiv_2304_03765.optimisticBilevelObj_eq_pessimisticBilevelObj_sampleMixedIntProgram`,
  `Papers.arxiv_2304_03765.sampleMixedIntProgram_singleFollowerOptimistic_eq`.
- `Papers.arxiv_2304_03765.sampleMixedIntProgram_mipReform`,
  `Papers.arxiv_2304_03765.sampleMixedIntProgram_mipReform_stateBounds`,
  `Papers.arxiv_2304_03765.sampleMixedIntProgram_mipReform_stateMinMaxBounds`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 2 (`\label{sec:model}`, `\eqref{eqn:design}`, `\eqref{eqn:LP}`):
    `sampleMixedIntProgram`, `sampleFeasiblePoint`, `wellFormed_sampleMixedIntProgram`,
    `isDesignFeasible_sampleMixedIntProgram`, `sampleFeasiblePoint_notMem_intPoints`,
    `sampleMixedIntProgram_optValue_zero`, `sampleMixedIntProgram_bellmanLPArgmax_zero`,
    `concaveOn_designObjective_sampleMixedIntProgram`,
    `sampleMixedIntProgram_twoStageObjective`.
  - Section 2.1 (`\label{sec:bilevel}`, `\eqref{eqn:bilevel}`):
    `sampleMixedIntProgram_optValue_one`, `sampleMixedIntProgram_designObjective`,
    `isBilevelFeasible_sampleMixedIntProgram`,
    `isSingleFollowerBilevelFeasible_sampleMixedIntProgram`,
    `optimisticBilevelObj_eq_pessimisticBilevelObj_sampleMixedIntProgram`,
    `sampleMixedIntProgram_singleFollowerOptimistic_eq`.
  - Section 2.2 (`\eqref{eqn:mip_reform}`, line 353):
    `sampleMixedIntProgram_mipReform`, `sampleMixedIntProgram_mipReform_stateBounds`,
    `sampleMixedIntProgram_mipReform_stateMinMaxBounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

/-! ### 1. Concrete Non-Degenerate Mixed-Integer Program and Feasibility -/

section ProgramAndFeasibility

/-- Concrete non-degenerate mixed-integer MDP design program over `N = Fin 1 ⊕ Fin 1`
(one continuous variable `Sum.inl 0` and one binary integer variable `Sum.inr 0`), `M = Fin 1`
(`x_c + x_d = 5 / 2`), `2` scenarios (`Fin 2`), `2` states (`Fin 2`), and `2` actions (`Fin 2`). -/
noncomputable def sampleMixedIntProgram :
    MdpDesignProgram (Fin 1) (Fin 1 ⊕ Fin 1) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  designCost := Sum.elim (fun _ ↦ 2) (fun _ ↦ 5)
  constraintMat := Matrix.of fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
  constraintRhs := fun _ ↦ 5 / 2
  feasibleSet :=
    {x | 0 ≤ x (Sum.inl 0) ∧ x (Sum.inl 0) ≤ 5 / 2 ∧ Optimization.IsBinary (x (Sum.inr 0))}
  intIndices := Set.range Sum.inr
  scenarioProb k := if k = 0 then 1 / 3 else 2 / 3
  transition k s a s' :=
    if k = 0 then
      if a = 0 then (if s' = s then 3 / 4 else 1 / 4) else (if s' = 1 then 1 else 0)
    else
      if a = 0 then 1 / 2 else (if s' = 0 then 2 / 3 else 1 / 3)
  costCoeff k s a :=
    Sum.elim (fun _ ↦ if a = 0 then 1 else -1) (fun _ ↦ if k = 0 ∧ s = 0 then 2 else 1)
  costConst _ s a := if a = 0 then 4 else (if s = 0 then 2 else 3)
  discount k := if k = 0 then 1 / 2 else 3 / 4
  initDist k s := if k = 0 then (if s = 0 then 1 / 4 else 3 / 4) else 1 / 2

/-- Definitional formula for `sampleMixedIntProgram`. -/
lemma sampleMixedIntProgram_def :
    sampleMixedIntProgram =
      { designCost := Sum.elim (fun _ ↦ 2) (fun _ ↦ 5)
        constraintMat := Matrix.of fun _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
        constraintRhs := fun _ ↦ 5 / 2
        feasibleSet :=
          {x | 0 ≤ x (Sum.inl 0) ∧ x (Sum.inl 0) ≤ 5 / 2 ∧
            Optimization.IsBinary (x (Sum.inr 0))}
        intIndices := Set.range Sum.inr
        scenarioProb := fun k ↦ if k = 0 then 1 / 3 else 2 / 3
        transition := fun k s a s' ↦
          if k = 0 then
            if a = 0 then (if s' = s then 3 / 4 else 1 / 4) else (if s' = 1 then 1 else 0)
          else
            if a = 0 then 1 / 2 else (if s' = 0 then 2 / 3 else 1 / 3)
        costCoeff := fun k s a ↦
          Sum.elim (fun _ ↦ if a = 0 then 1 else -1) (fun _ ↦ if k = 0 ∧ s = 0 then 2 else 1)
        costConst := fun _ s a ↦ if a = 0 then 4 else (if s = 0 then 2 else 3)
        discount := fun k ↦ if k = 0 then 1 / 2 else 3 / 4
        initDist := fun k s ↦ if k = 0 then (if s = 0 then 1 / 4 else 3 / 4) else 1 / 2 } := by
  rfl

/-- Feasible mixed-integer point `(3 / 2, 1)` for `sampleMixedIntProgram`, genuinely fractional in
its continuous coordinate and nonzero integer in its discrete coordinate. -/
noncomputable def sampleFeasiblePoint : Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ ↦ 3 / 2) (fun _ ↦ 1)

/-- Definitional formula for `sampleFeasiblePoint`. -/
lemma sampleFeasiblePoint_def :
    sampleFeasiblePoint = Sum.elim (fun _ ↦ 3 / 2) (fun _ ↦ 1) := by
  rfl

/-- Pointwise evaluation of `sampleFeasiblePoint`. -/
@[simp, grind =]
lemma sampleFeasiblePoint_apply (i : Fin 1 ⊕ Fin 1) :
    sampleFeasiblePoint i = Sum.elim (fun _ ↦ 3 / 2) (fun _ ↦ 1) i := by
  rfl

/-- `sampleMixedIntProgram` satisfies all standing `WellFormed` assumptions. -/
theorem wellFormed_sampleMixedIntProgram : sampleMixedIntProgram.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx j hj
    rcases hj with ⟨i, rfl⟩
    fin_cases i
    rcases hx.2.2 with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
  · intro k; fin_cases k <;> norm_num [sampleMixedIntProgram]
  · norm_num [sampleMixedIntProgram, Fin.sum_univ_two]
  · intro k; fin_cases k <;> norm_num [sampleMixedIntProgram]
  · intro k; fin_cases k <;> norm_num [sampleMixedIntProgram]
  · intro k
    rw [ProbabilityTheory.isMDPTransitionKernel_iff]
    intro a
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · fin_cases k <;> fin_cases s <;> fin_cases a <;> fin_cases s' <;>
        norm_num [sampleMixedIntProgram]
    · fin_cases k <;> fin_cases s <;> fin_cases a <;>
        norm_num [sampleMixedIntProgram, Fin.sum_univ_two]
  · intro k s; fin_cases k <;> fin_cases s <;> norm_num [sampleMixedIntProgram]
  · intro k; fin_cases k <;> norm_num [sampleMixedIntProgram, Fin.sum_univ_two]

/-- `sampleFeasiblePoint = (3 / 2, 1)` is design-feasible for `sampleMixedIntProgram`. -/
theorem isDesignFeasible_sampleMixedIntProgram :
    sampleMixedIntProgram.IsDesignFeasible sampleFeasiblePoint := by
  rw [MdpDesignProgram.isDesignFeasible_iff]
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    norm_num [sampleMixedIntProgram, sampleFeasiblePoint, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  · refine ⟨by norm_num [sampleFeasiblePoint], by norm_num [sampleFeasiblePoint],
      Or.inr (by norm_num [sampleFeasiblePoint])⟩

/-- `sampleFeasiblePoint` has a non-integral continuous coordinate (`∉ intPoints`), witnessing
genuine mixed-integer rather than pure-integer feasibility. -/
theorem sampleFeasiblePoint_notMem_intPoints :
    sampleFeasiblePoint ∉ intPoints (Fin 1 ⊕ Fin 1) := by
  intro h
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp h (Sum.inl 0)
  have hval : (z : ℝ) = 3 / 2 := by simpa [sampleFeasiblePoint] using hz
  have htwo : ((2 * z : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by push_cast; linarith
  have hz_eq : 2 * z = 3 := Int.cast_injective htwo
  omega

end ProgramAndFeasibility

/-! ### 2. Section 2 Value, Bellman LP, and Concavity Evaluations -/

section Section2Evaluations

private lemma sampleMixedIntProgram_immediateCost_zero (s a : Fin 2) :
    sampleMixedIntProgram.immediateCost 0 s a sampleFeasiblePoint =
      if a = 0 then (if s = 0 then 15 / 2 else 13 / 2) else 5 / 2 := by
  rw [MdpDesignProgram.immediateCost_apply, dotProduct, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  have hx1 : sampleFeasiblePoint (Sum.inl 0) = 3 / 2 := by rfl
  have hx2 : sampleFeasiblePoint (Sum.inr 0) = 1 := by rfl
  rw [hx1, hx2]
  fin_cases s <;> fin_cases a
  · change (1 : ℝ) * (3 / 2) + 2 * 1 + 4 = 15 / 2; norm_num
  · change (-1 : ℝ) * (3 / 2) + 2 * 1 + 2 = 5 / 2; norm_num
  · change (1 : ℝ) * (3 / 2) + 1 * 1 + 4 = 13 / 2; norm_num
  · change (-1 : ℝ) * (3 / 2) + 1 * 1 + 3 = 5 / 2; norm_num

/-- Exact optimal value of `sampleMixedIntProgram` in scenario `0` at `sampleFeasiblePoint`:
`sampleMixedIntProgram.optValue 0 sampleFeasiblePoint = fun _ ↦ 5`. -/
theorem sampleMixedIntProgram_optValue_zero :
    sampleMixedIntProgram.optValue 0 sampleFeasiblePoint = fun _ ↦ 5 := by
  have htr : ProbabilityTheory.IsMDPTransitionKernel (sampleMixedIntProgram.transition 0) :=
    wellFormed_sampleMixedIntProgram.transition_kernel 0
  have hd0 : 0 ≤ sampleMixedIntProgram.discount 0 :=
    wellFormed_sampleMixedIntProgram.discount_nonneg 0
  have hd1 : sampleMixedIntProgram.discount 0 < 1 :=
    wellFormed_sampleMixedIntProgram.discount_lt_one 0
  rw [MdpDesignProgram.optValue_def]
  refine (ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt htr _ hd0 hd1 ?_).symm
  ext s
  rw [ProbabilityTheory.mdpBellmanValueOp_apply]
  have hd_eq : sampleMixedIntProgram.discount 0 = 1 / 2 := by rfl
  have hrow : ∀ a : Fin 2, ∑ s' : Fin 2, sampleMixedIntProgram.transition 0 s a s' * (5 : ℝ) = 5 :=
    fun a ↦ by
      rw [← Finset.sum_mul, htr.sum_eq_one s a, one_mul]
  simp_rw [hrow, hd_eq, sampleMixedIntProgram_immediateCost_zero]
  fin_cases s <;> dsimp
  · refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by norm_num)
    · fin_cases a <;> dsimp <;> norm_num
  · refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by norm_num)
    · fin_cases a <;> dsimp <;> norm_num

/-- Bellman LP singleton-argmax evaluation witness on `sampleMixedIntProgram` at
`sampleFeasiblePoint`: `bellmanLPArgmax 0 sampleFeasiblePoint = {optValue 0 sampleFeasiblePoint}`.
-/
theorem sampleMixedIntProgram_bellmanLPArgmax_zero :
    sampleMixedIntProgram.bellmanLPArgmax 0 sampleFeasiblePoint =
      {sampleMixedIntProgram.optValue 0 sampleFeasiblePoint} :=
  MdpDesignProgram.bellmanLPArgmax_eq_singleton wellFormed_sampleMixedIntProgram 0
    sampleFeasiblePoint

/-- Global concavity witness for `sampleMixedIntProgram.designObjective` on `ℝ^(Fin 1 ⊕ Fin 1)`. -/
theorem concaveOn_designObjective_sampleMixedIntProgram :
    ConcaveOn ℝ Set.univ sampleMixedIntProgram.designObjective :=
  MdpDesignProgram.concaveOn_designObjective wellFormed_sampleMixedIntProgram

/-- Two-stage stochastic programming bridge witness on `sampleMixedIntProgram` at
`sampleFeasiblePoint`: `WellFormed`, `Optimization.IsProbWeights`, and coincidence of
`designObjective` with `Optimization.twoStageObjective`. -/
theorem sampleMixedIntProgram_twoStageObjective :
    sampleMixedIntProgram.WellFormed ∧
      Optimization.IsProbWeights sampleMixedIntProgram.scenarioProb ∧
      sampleMixedIntProgram.designObjective sampleFeasiblePoint =
        Optimization.twoStageObjective (fun x ↦ sampleMixedIntProgram.designCost ⬝ᵥ x)
          sampleMixedIntProgram.scenarioProb (fun k ↦ sampleMixedIntProgram.scenarioRecourse k)
          sampleFeasiblePoint :=
  ⟨wellFormed_sampleMixedIntProgram,
    wellFormed_sampleMixedIntProgram.isProbWeights_scenarioProb,
    congrFun (MdpDesignProgram.designObjective_eq_twoStageObjective sampleMixedIntProgram)
      sampleFeasiblePoint⟩

end Section2Evaluations

/-! ### 3. Section 2.1 Bilevel Witness Evaluations -/

section Section21Evaluations

private lemma sampleMixedIntProgram_immediateCost_one (s a : Fin 2) :
    sampleMixedIntProgram.immediateCost 1 s a sampleFeasiblePoint =
      if a = 0 then 13 / 2 else (if s = 0 then 3 / 2 else 5 / 2) := by
  rw [MdpDesignProgram.immediateCost_apply, dotProduct, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  have hx1 : sampleFeasiblePoint (Sum.inl 0) = 3 / 2 := by rfl
  have hx2 : sampleFeasiblePoint (Sum.inr 0) = 1 := by rfl
  rw [hx1, hx2]
  fin_cases s <;> fin_cases a
  · change (1 : ℝ) * (3 / 2) + 1 * 1 + 4 = 13 / 2; norm_num
  · change (-1 : ℝ) * (3 / 2) + 1 * 1 + 2 = 3 / 2; norm_num
  · change (1 : ℝ) * (3 / 2) + 1 * 1 + 4 = 13 / 2; norm_num
  · change (-1 : ℝ) * (3 / 2) + 1 * 1 + 3 = 5 / 2; norm_num

/-- Exact optimal value of `sampleMixedIntProgram` in scenario `1` at `sampleFeasiblePoint`:
`(7, 8)`. -/
theorem sampleMixedIntProgram_optValue_one :
    sampleMixedIntProgram.optValue 1 sampleFeasiblePoint = fun s ↦ if s = 0 then 7 else 8 := by
  have htr : ProbabilityTheory.IsMDPTransitionKernel (sampleMixedIntProgram.transition 1) :=
    wellFormed_sampleMixedIntProgram.transition_kernel 1
  have hd0 : 0 ≤ sampleMixedIntProgram.discount 1 :=
    wellFormed_sampleMixedIntProgram.discount_nonneg 1
  have hd1 : sampleMixedIntProgram.discount 1 < 1 :=
    wellFormed_sampleMixedIntProgram.discount_lt_one 1
  rw [MdpDesignProgram.optValue_def]
  refine (ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt htr _ hd0 hd1 ?_).symm
  ext s
  rw [ProbabilityTheory.mdpBellmanValueOp_apply]
  have hd_eq : sampleMixedIntProgram.discount 1 = 3 / 4 := by rfl
  have htr1 : ∀ s a s' : Fin 2, sampleMixedIntProgram.transition 1 s a s' =
      if a = 0 then 1 / 2 else (if s' = 0 then 2 / 3 else 1 / 3) := fun _ _ _ ↦ by rfl
  simp_rw [hd_eq, sampleMixedIntProgram_immediateCost_one, htr1, Fin.sum_univ_two]
  fin_cases s <;> dsimp only
  · refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by norm_num)
    · fin_cases a <;> dsimp <;> norm_num
  · refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by norm_num)
    · fin_cases a <;> dsimp <;> norm_num

/-- Exact evaluation of `sampleMixedIntProgram.designObjective sampleFeasiblePoint = 44 / 3`. -/
theorem sampleMixedIntProgram_designObjective :
    sampleMixedIntProgram.designObjective sampleFeasiblePoint = 44 / 3 := by
  rw [MdpDesignProgram.designObjective_apply, Fin.sum_univ_two]
  have hopt0 : sampleMixedIntProgram.optValue 0 sampleFeasiblePoint = fun _ ↦ 5 :=
    sampleMixedIntProgram_optValue_zero
  have hopt1 : sampleMixedIntProgram.optValue 1 sampleFeasiblePoint =
      fun s ↦ if s = 0 then 7 else 8 :=
    sampleMixedIntProgram_optValue_one
  rw [hopt0, hopt1]
  have hc0 : sampleMixedIntProgram.designCost (Sum.inl 0) = 2 := by rfl
  have hc1 : sampleMixedIntProgram.designCost (Sum.inr 0) = 5 := by rfl
  have hx0 : sampleFeasiblePoint (Sum.inl 0) = 3 / 2 := by rfl
  have hx1 : sampleFeasiblePoint (Sum.inr 0) = 1 := by rfl
  have hq0 : sampleMixedIntProgram.scenarioProb 0 = 1 / 3 := by rfl
  have hq1 : sampleMixedIntProgram.scenarioProb 1 = 2 / 3 := by rfl
  have ha00 : sampleMixedIntProgram.initDist 0 0 = 1 / 4 := by rfl
  have ha01 : sampleMixedIntProgram.initDist 0 1 = 3 / 4 := by rfl
  have ha10 : sampleMixedIntProgram.initDist 1 0 = 1 / 2 := by rfl
  have ha11 : sampleMixedIntProgram.initDist 1 1 = 1 / 2 := by rfl
  simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton, Fin.sum_univ_two]
  rw [hc0, hc1, hx0, hx1, hq0, hq1, ha00, ha01, ha10, ha11]
  norm_num

/-- Multi-follower bilevel feasibility witness on `sampleMixedIntProgram` at
`sampleFeasiblePoint`. -/
theorem isBilevelFeasible_sampleMixedIntProgram :
    sampleMixedIntProgram.IsBilevelFeasible sampleFeasiblePoint
      (fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint) :=
  (MdpDesignProgram.isBilevelFeasible_iff_eq_optValue wellFormed_sampleMixedIntProgram
    sampleFeasiblePoint (fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint)).mpr
    ⟨isDesignFeasible_sampleMixedIntProgram, fun _ ↦ rfl⟩

/-- Single-follower bilevel feasibility witness on `sampleMixedIntProgram` at
`sampleFeasiblePoint`. -/
theorem isSingleFollowerBilevelFeasible_sampleMixedIntProgram :
    sampleMixedIntProgram.IsSingleFollowerBilevelFeasible sampleFeasiblePoint
      (∑ k, sampleMixedIntProgram.scenarioProb k *
          sampleMixedIntProgram.scenarioRecourse k sampleFeasiblePoint,
        fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint) :=
  (MdpDesignProgram.isSingleFollowerBilevelFeasible_iff _ _ _).mpr
    ⟨isDesignFeasible_sampleMixedIntProgram,
      MdpDesignProgram.mem_singleFollowerArgmax_optTuple wellFormed_sampleMixedIntProgram
        sampleFeasiblePoint⟩

/-- Optimistic vs. pessimistic bilevel objective coincidence witness on `sampleMixedIntProgram`
at `sampleFeasiblePoint`. -/
theorem optimisticBilevelObj_eq_pessimisticBilevelObj_sampleMixedIntProgram :
    sampleMixedIntProgram.optimisticBilevelObj sampleFeasiblePoint =
        sampleMixedIntProgram.pessimisticBilevelObj sampleFeasiblePoint ∧
      sampleMixedIntProgram.pessimisticBilevelObj sampleFeasiblePoint =
        sampleMixedIntProgram.designObjective sampleFeasiblePoint :=
  ⟨MdpDesignProgram.optimisticBilevelObj_eq_pessimisticBilevelObj
      wellFormed_sampleMixedIntProgram sampleFeasiblePoint,
    MdpDesignProgram.pessimisticBilevelObj_eq_designObjective
      wellFormed_sampleMixedIntProgram sampleFeasiblePoint⟩

/-- Single-follower optimistic and pessimistic bilevel objective coincidence witness on
`sampleMixedIntProgram` at `sampleFeasiblePoint`, attaining `44 / 3`. -/
theorem sampleMixedIntProgram_singleFollowerOptimistic_eq :
    sampleMixedIntProgram.singleFollowerOptimisticObj sampleFeasiblePoint =
        sampleMixedIntProgram.singleFollowerPessimisticObj sampleFeasiblePoint ∧
      sampleMixedIntProgram.singleFollowerOptimisticObj sampleFeasiblePoint = 44 / 3 :=
  ⟨MdpDesignProgram.singleFollowerOptimisticObj_eq_pessimisticObj
      wellFormed_sampleMixedIntProgram sampleFeasiblePoint,
    (MdpDesignProgram.singleFollowerOptimisticObj_eq_optimisticBilevelObj
        wellFormed_sampleMixedIntProgram sampleFeasiblePoint).trans
      ((MdpDesignProgram.optimisticBilevelObj_eq_designObjective
          wellFormed_sampleMixedIntProgram sampleFeasiblePoint).trans
        sampleMixedIntProgram_designObjective)⟩

end Section21Evaluations

/-! ### 4. Section 2.2 Big-$M$ MIP Witness Evaluations -/

section Section22Evaluations

private lemma sampleMixedIntProgram_immediateCost_bounds (k s a : Fin 2) :
    0 ≤ sampleMixedIntProgram.immediateCost k s a sampleFeasiblePoint ∧
      sampleMixedIntProgram.immediateCost k s a sampleFeasiblePoint ≤ 10 := by
  rw [MdpDesignProgram.immediateCost_apply, dotProduct, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  have hx1 : sampleFeasiblePoint (Sum.inl 0) = 3 / 2 := by rfl
  have hx2 : sampleFeasiblePoint (Sum.inr 0) = 1 := by rfl
  rw [hx1, hx2]; fin_cases k <;> fin_cases s <;> fin_cases a
  · change 0 ≤ (1 : ℝ) * (3 / 2) + 2 * 1 + 4 ∧ (1 : ℝ) * (3 / 2) + 2 * 1 + 4 ≤ 10; norm_num
  · change 0 ≤ (-1 : ℝ) * (3 / 2) + 2 * 1 + 2 ∧ (-1 : ℝ) * (3 / 2) + 2 * 1 + 2 ≤ 10; norm_num
  · change 0 ≤ (1 : ℝ) * (3 / 2) + 1 * 1 + 4 ∧ (1 : ℝ) * (3 / 2) + 1 * 1 + 4 ≤ 10; norm_num
  · change 0 ≤ (-1 : ℝ) * (3 / 2) + 1 * 1 + 3 ∧ (-1 : ℝ) * (3 / 2) + 1 * 1 + 3 ≤ 10; norm_num
  · change 0 ≤ (1 : ℝ) * (3 / 2) + 1 * 1 + 4 ∧ (1 : ℝ) * (3 / 2) + 1 * 1 + 4 ≤ 10; norm_num
  · change 0 ≤ (-1 : ℝ) * (3 / 2) + 1 * 1 + 2 ∧ (-1 : ℝ) * (3 / 2) + 1 * 1 + 2 ≤ 10; norm_num
  · change 0 ≤ (1 : ℝ) * (3 / 2) + 1 * 1 + 4 ∧ (1 : ℝ) * (3 / 2) + 1 * 1 + 4 ≤ 10; norm_num
  · change 0 ≤ (-1 : ℝ) * (3 / 2) + 1 * 1 + 3 ∧ (-1 : ℝ) * (3 / 2) + 1 * 1 + 3 ≤ 10; norm_num

private lemma sampleMixedIntProgram_immediateCost_le_ten
    {y : Fin 1 ⊕ Fin 1 → ℝ} (hy : y ∈ sampleMixedIntProgram.designFeasibleSet)
    (k s a : Fin 2) :
    sampleMixedIntProgram.immediateCost k s a y ≤ 10 := by
  have hy_mem := (MdpDesignProgram.mem_designFeasibleSet_iff _ _).mp hy
  have hy1_lo : 0 ≤ y (Sum.inl 0) := hy_mem.2.1
  have hy1_hi : y (Sum.inl 0) ≤ 5 / 2 := hy_mem.2.2.1
  have hy2_lo : 0 ≤ y (Sum.inr 0) := hy_mem.2.2.2.nonneg
  have hy2_hi : y (Sum.inr 0) ≤ 1 := hy_mem.2.2.2.le_one
  rw [MdpDesignProgram.immediateCost_apply, dotProduct, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  fin_cases k <;> fin_cases s <;> fin_cases a <;>
    dsimp [sampleMixedIntProgram] <;> linarith

private lemma sampleMixedIntProgram_immediateCost_ge_neg_one
    {y : Fin 1 ⊕ Fin 1 → ℝ} (hy : y ∈ sampleMixedIntProgram.designFeasibleSet)
    (k s a : Fin 2) :
    -(1 : ℝ) ≤ sampleMixedIntProgram.immediateCost k s a y := by
  have hy_mem := (MdpDesignProgram.mem_designFeasibleSet_iff _ _).mp hy
  have hy1_lo : 0 ≤ y (Sum.inl 0) := hy_mem.2.1
  have hy1_hi : y (Sum.inl 0) ≤ 5 / 2 := hy_mem.2.2.1
  have hy2_lo : 0 ≤ y (Sum.inr 0) := hy_mem.2.2.2.nonneg
  rw [MdpDesignProgram.immediateCost_apply, dotProduct, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  fin_cases k <;> fin_cases s <;> fin_cases a <;>
    dsimp [sampleMixedIntProgram] <;> linarith

/-- Concrete Big-$M$ MIP witness on `sampleMixedIntProgram` at `sampleFeasiblePoint` with
`M_k = 1 / (1 - λ_k)` and `M'_k = 10 / (1 - λ_k)`, attaining objective `44 / 3`. -/
theorem sampleMixedIntProgram_mipReform :
    let M_b : ∀ _ : Fin 2, Fin 2 → ℝ := fun k _ ↦ 1 / (1 - sampleMixedIntProgram.discount k)
    let M'_b : ∀ _ : Fin 2, Fin 2 → ℝ := fun k _ ↦ 10 / (1 - sampleMixedIntProgram.discount k)
    ∃ γ δ, sampleMixedIntProgram.IsMipReformFeasible M_b M'_b sampleFeasiblePoint
        (fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint) γ δ ∧
      sampleMixedIntProgram.mipReformObj sampleFeasiblePoint
        (fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint) = 44 / 3 := by
  obtain ⟨γ, δ, hfeas⟩ := MdpDesignProgram.isMipReformFeasible_optWitness_of_nonneg
    wellFormed_sampleMixedIntProgram isDesignFeasible_sampleMixedIntProgram
    sampleMixedIntProgram_immediateCost_bounds
  exact ⟨γ, δ, hfeas, (hfeas.mipReformObj_eq_designObjective
    wellFormed_sampleMixedIntProgram).trans sampleMixedIntProgram_designObjective⟩

/-- Concrete state-dependent Big-$M$ MIP witness on `sampleMixedIntProgram` at
`sampleFeasiblePoint` with `M_{s,k} = stateMaxVisitBound` and
`M'_{s,k} = stateMaxOutcomeBound`, attaining objective `44 / 3`. -/
theorem sampleMixedIntProgram_mipReform_stateBounds :
    ∃ γ δ, sampleMixedIntProgram.IsMipReformFeasible
        (fun k ↦ sampleMixedIntProgram.stateMaxVisitBound k)
        (fun k ↦ sampleMixedIntProgram.stateMaxOutcomeBound k)
        sampleFeasiblePoint (fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint) γ δ ∧
      sampleMixedIntProgram.mipReformObj sampleFeasiblePoint
        (fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint) = 44 / 3 := by
  have hxmem : sampleFeasiblePoint ∈ sampleMixedIntProgram.designFeasibleSet :=
    (MdpDesignProgram.mem_designFeasibleSet_iff_isDesignFeasible _ _).mpr
      isDesignFeasible_sampleMixedIntProgram
  obtain ⟨γ, δ, hfeas⟩ := MdpDesignProgram.isMipReformFeasible_optWitness
    wellFormed_sampleMixedIntProgram isDesignFeasible_sampleMixedIntProgram
    (fun _ _ ↦ le_rfl) fun k s a ↦
      MdpDesignProgram.bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg
        wellFormed_sampleMixedIntProgram k hxmem
        (fun s' a' ↦ (sampleMixedIntProgram_immediateCost_bounds k s' a').1) s a
        (MdpDesignProgram.bddAbove_image_policyValue_of_costBounds
          wellFormed_sampleMixedIntProgram k
          (fun y hy s' a' ↦ sampleMixedIntProgram_immediateCost_le_ten hy k s' a') s)
  exact ⟨γ, δ, hfeas, (hfeas.mipReformObj_eq_designObjective
    wellFormed_sampleMixedIntProgram).trans sampleMixedIntProgram_designObjective⟩

/-- Signed state-dependent Big-$M$ MIP witness on `sampleMixedIntProgram` at
`sampleFeasiblePoint` with `M_{s,k} = stateMaxVisitBound` and
`M'_{s,k} = stateMaxOutcomeBound - stateMinOutcomeBound`, including the `Optimization.BigMUpper`
flow-indicator constraint and attaining objective `44 / 3`. -/
theorem sampleMixedIntProgram_mipReform_stateMinMaxBounds :
    ∃ γ δ, sampleMixedIntProgram.IsMipReformFeasible
        (fun k ↦ sampleMixedIntProgram.stateMaxVisitBound k)
        (fun k s ↦ sampleMixedIntProgram.stateMaxOutcomeBound k s -
          sampleMixedIntProgram.stateMinOutcomeBound k s)
        sampleFeasiblePoint (fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint) γ δ ∧
      (∀ k s a, Optimization.BigMUpper (γ k (s, a)) 0
        (sampleMixedIntProgram.stateMaxVisitBound k s) (1 - δ k s a)) ∧
      sampleMixedIntProgram.mipReformObj sampleFeasiblePoint
        (fun k ↦ sampleMixedIntProgram.optValue k sampleFeasiblePoint) = 44 / 3 := by
  obtain ⟨γ, δ, hfeas⟩ :=
    MdpDesignProgram.isMipReformFeasible_optWitness_of_stateMinMaxOutcomeBound
      wellFormed_sampleMixedIntProgram
      (fun k s ↦ MdpDesignProgram.bddAbove_image_policyValue_of_costBounds
        wellFormed_sampleMixedIntProgram k
        (fun _ hy s' a' ↦ sampleMixedIntProgram_immediateCost_le_ten hy k s' a') s)
      (fun k s ↦ MdpDesignProgram.bddBelow_image_policyValue_of_costBounds
        wellFormed_sampleMixedIntProgram k
        (fun _ hy s' a' ↦ sampleMixedIntProgram_immediateCost_ge_neg_one hy k s' a') s)
      isDesignFeasible_sampleMixedIntProgram
  have hbigM : ∀ k s a, Optimization.BigMUpper (γ k (s, a)) 0
      (sampleMixedIntProgram.stateMaxVisitBound k s) (1 - δ k s a) :=
    ((sampleMixedIntProgram.isMipReformFeasible_iff_bigMUpper _ _ _ _ γ δ).mp hfeas).2.2.2.1
  exact ⟨γ, δ, hfeas, hbigM, (hfeas.mipReformObj_eq_designObjective
    wellFormed_sampleMixedIntProgram).trans sampleMixedIntProgram_designObjective⟩

end Section22Evaluations

end Papers.arxiv_2304_03765
