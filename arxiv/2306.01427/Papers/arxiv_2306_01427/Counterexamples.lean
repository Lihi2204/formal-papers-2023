module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, A. V. Sangeetha, D. K. K.
   Vamsi, "A Study of Qualitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction: A Deterministic Approach", arXiv:2306.01427 (v1),
   https://arxiv.org/abs/2306.01427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01427.PopulationSubsystem

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples on Uncapped Drug Regimens and Running-Cost Bounds

This module establishes sharp analytical counterexamples for the unconstrained nine-compartment
Type-I Lepra reaction optimal control problem of Nayak, Sangeetha, and Vamsi (`arXiv:2306.01427v1`)
under standard Lean axioms, under all standing biological positivity assumptions on parameters,
penalty weights, horizon, upper drug bounds, and initial state.

When the upper drug limits `dMax` satisfy `(dMax ctrlD23)^2 + dMax ctrlD33 > p.alpha` and forward
population nonnegativity is not imposed as an explicit state constraint, the bacterial replication
coefficient `p.alpha - D_23^2 - D_33` can become negative, driving `B` and then `I` negative:

1. **Finite-time blow-up under admissible controls:** For the Section 5.2 clinical parameter set
   `clinicalParams`, `clinicalInitState`, `T = 100`, and `uncappedClinicalMax = fun _ ↦ 10`, there
   exists an admissible measurable control `dCtrl ∈ admissibleControls 100 uncappedClinicalMax` for
   which no global Carathéodory trajectory `IsStateTrajectory` exists on `[0, 100]`.
2. **Unboundedness below of the cost functional and non-existence of an unconstrained minimizer:**
   Even restricting to controls in `admissibleControls 100 uncappedClinicalMax` that admit global
   trajectories on `[0, 100]`, freezing bacterial replication via `D_33 = p.alpha = 0.2` right
   before blow-up produces global trajectories with arbitrarily negative cost
   `costFunctional clinicalWeights 100 xTraj dCtrl < M` for every `M : ℝ`, precluding any
   unconstrained `IsOptimalProcess`.
3. **Zero-control running-cost decay below `min (I(0)) (B(0))`:** Under `table1Params`,
   `clinicalWeights`, `clinicalInitState`, `T = 100`, and zero control `0`, any nonnegative
   population trajectory satisfies `runningCost clinicalWeights (xTraj 50) 0 <
   min (clinicalInitState idxI) (clinicalInitState idxB)`, illustrating that in Section 4
   condition `(C3)` the lower bound `runningCost ≥ 0` holds on nonnegative populations rather than
   `min (I(0)) (B(0))`.

## Main declarations

* `Papers.arxiv_2306_01427.not_exists_stateTrajectory_clinical_uncapped`,
  `Papers.arxiv_2306_01427.exists_admissibleControl_no_global_stateTrajectory_clinical`.
* `Papers.arxiv_2306_01427.unbounded_below_costFunctional_clinical_uncapped`,
  `Papers.arxiv_2306_01427.not_exists_isOptimalProcess_clinical_uncapped`,
  `Papers.arxiv_2306_01427.exists_posParams_not_exists_isOptimalProcess`.
* `Papers.arxiv_2306_01427.exists_runningCost_lt_min_init_table1`,
  `Papers.arxiv_2306_01427.exists_stateTrajectory_zero_table1_runningCost_lt_min_init`.

## Source correspondence

* `arXiv:2306.01427v1`, Section 4, Theorem 1 and its proof (including condition `(C3)` on lines
  400–401) and Section 5.2 clinical parameters.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2306_01427

/-! ### Finite-time blow-up under uncapped MDT controls -/

private def uPhase1 : Control := mkControl 0 0 0 0 0 10 10 10
private def uPhase2 : Control := mkControl 0 0 0 0 0 0 10 0
private def uFreezeConst : Control := mkControl 0 0 0 0 0 0 0 0.2

private lemma uPhase1_mem_box : uPhase1 ∈ controlBox uncappedClinicalMax := by
  intro k; fin_cases k <;> simp [uPhase1]

private lemma uPhase2_mem_box : uPhase2 ∈ controlBox uncappedClinicalMax := by
  intro k; fin_cases k <;> simp [uPhase2]

private lemma uFreezeConst_mem_box : uFreezeConst ∈ controlBox uncappedClinicalMax := by
  intro k; fin_cases k <;> simp [uFreezeConst]; norm_num

private lemma const_uPhase1_mem_admissible (T : ℝ) :
    (fun _ : ℝ ↦ uPhase1) ∈ admissibleControls T uncappedClinicalMax :=
  ⟨aestronglyMeasurable_const, fun _ _ ↦ uPhase1_mem_box⟩

private lemma popRhsS_uPhase1 (s b : ℝ) :
    popRhsS clinicalParams s b uPhase1 = 20.9 - 0.3 * s * b + 9.98187 * s := by
  simp [popRhsS_def, clinicalParams_def, uPhase1]; ring

private lemma popRhsI_uPhase1 (s i b : ℝ) :
    popRhsI clinicalParams s i b uPhase1 = 0.3 * s * b - 0.26828 * i := by
  simp [popRhsI_def, clinicalParams_def, uPhase1]; ring

private lemma popRhsB_uPhase1 (i b : ℝ) :
    popRhsB clinicalParams i b uPhase1 = -109.8 * i - 0.87 * b := by
  simp [popRhsB_def, clinicalParams_def, uPhase1]; ring

private lemma popRhsS_uPhase2 (s b : ℝ) :
    popRhsS clinicalParams s b uPhase2 = 20.9 - 0.3 * s * b + 9.98187 * s := by
  simp [popRhsS_def, clinicalParams_def, uPhase2]; ring

private lemma popRhsI_uPhase2 (s i b : ℝ) :
    popRhsI clinicalParams s i b uPhase2 = 0.3 * s * b - 0.26828 * i := by
  simp [popRhsI_def, clinicalParams_def, uPhase2]; ring

private lemma popRhsB_uPhase2 (i b : ℝ) :
    popRhsB clinicalParams i b uPhase2 = 0.2 * i - 0.87 * b := by
  simp [popRhsB_def, clinicalParams_def, uPhase2]; ring

private lemma popRhsS_uFreeze (s b : ℝ) :
    popRhsS clinicalParams s b uFreezeConst = 20.9 - 0.3 * s * b - 0.01813 * s := by
  simp [popRhsS_def, clinicalParams_def, uFreezeConst]; ring

private lemma popRhsI_uFreeze (s i b : ℝ) :
    popRhsI clinicalParams s i b uFreezeConst = 0.3 * s * b - 0.26828 * i := by
  simp [popRhsI_def, clinicalParams_def, uFreezeConst]; ring

private lemma popRhsB_uFreeze (i b : ℝ) :
    popRhsB clinicalParams i b uFreezeConst = -0.87 * b := by
  simp [popRhsB_def, clinicalParams_def, uFreezeConst]; ring

private lemma exists_phase1_crossing :
    ∃ t3 ∈ Ioo (0 : ℝ) 1, ∃ s1 i1 b1 : ℝ → ℝ,
      IsPopTrajectory clinicalParams t3 520 275 250 (fun _ ↦ uPhase1) s1 i1 b1 ∧
      100 < s1 t3 ∧ -1 < i1 t3 ∧ i1 t3 < 0 ∧ b1 t3 < -1 / 3 := by
  let R1 : ℝ := 4 * 10 ^ 11
  obtain ⟨s1, i1, b1, hs_c, hi_c, hb_c, hs_eq, hi_eq, hb_eq⟩ :=
    exists_clampedPopSol clinicalParams (T := 1) (R := R1) (by norm_num) (by positivity)
      (const_uPhase1_mem_admissible 1) 520 275 250
  have hunclamp : ∀ τ ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 τ, -1 / 2 ≤ i1 t) →
      IsPopTrajectory clinicalParams τ 520 275 250 (fun _ ↦ uPhase1) s1 i1 b1 := by
    intro τ hτ hi_ge
    refine (isPopTrajectory_of_clamped_apriori hτ.1 hτ.2 (by positivity) (by norm_num [R1])
      hs_c hi_c hb_c hs_eq hi_eq hb_eq ?_).1
    intro r hr hpop_r t ht
    have hu_r := const_uPhase1_mem_admissible r
    have hd_r := hasDerivAt_of_isPopTrajectory_const_on (a := 0) (b := r) (u0 := uPhase1)
      le_rfl hr.1 le_rfl hu_r (fun _ _ ↦ rfl) hpop_r
    have hs0 : s1 0 = 520 := by simpa using hpop_r.2.2.2.1 0 ⟨le_rfl, hr.1⟩
    have hi0 : i1 0 = 275 := by simpa using hpop_r.2.2.2.2.1 0 ⟨le_rfl, hr.1⟩
    have hb0 : b1 0 = 250 := by simpa using hpop_r.2.2.2.2.2 0 ⟨le_rfl, hr.1⟩
    have hs_pos := pos_s_of_const_on (by simp [clinicalParams_def]; norm_num)
      (by rw [hs0]; norm_num)
      hpop_r.1 hpop_r.2.2.1 fun z hz ↦ (hd_r z hz).1
    have hsi_ub : ∀ q ∈ Icc 0 r, s1 q + i1 q + 3 ≤ 10 ^ 9 := by
      intro q hq
      have hsub : Icc 0 q ⊆ Icc 0 r := Icc_subset_Icc_right hq.2
      have hle := exp_shift_upper_of_hasDerivAt (f := fun z ↦ s1 z + i1 z + 3) (k := -10) hq.1
        (((hpop_r.1.add hpop_r.2.1).add continuousOn_const).mono hsub)
        (fun z hz ↦ (((hd_r z ⟨hz.1, hz.2.trans_le hq.2⟩).1.add
          (hd_r z ⟨hz.1, hz.2.trans_le hq.2⟩).2.1).add_const 3))
        fun z hz ↦ by
          have hsz := hs_pos z ⟨hz.1.le, hz.2.le.trans hq.2⟩
          have hiz := hi_ge z ⟨hz.1.le, (hz.2.le.trans hq.2).trans hr.2⟩
          rw [popRhsS_uPhase1, popRhsI_uPhase1]; linarith
      change s1 q + i1 q + 3 ≤ (s1 0 + i1 0 + 3) * Real.exp (-(-10) * (q - 0)) at hle
      have hexp : Real.exp (-(-10) * (q - 0)) ≤ (2 : ℝ) ^ 20 :=
        (Real.exp_le_exp.mpr (by linarith [hq.2, hr.2, hτ.2])).trans exp_ten_le
      rw [hs0, hi0] at hle; nlinarith
    have hi_abs : ∀ q ∈ Icc 0 r, |i1 q| ≤ 10 ^ 9 := fun q hq ↦ by
      have h1 := hi_ge q ⟨hq.1, hq.2.trans hr.2⟩
      exact abs_le.mpr ⟨by linarith, by linarith [hs_pos q hq, hsi_ub q hq]⟩
    have hsub_t : Icc 0 t ⊆ Icc 0 r := Icc_subset_Icc_right ht.2
    have hb_ub : b1 t ≤ 1.6 * 10 ^ 11 := by
      have hle := exp_shift_upper_of_hasDerivAt (f := fun z ↦ b1 z - 1.5 * 10 ^ 11) (k := 0.87)
        ht.1 ((hpop_r.2.2.1.sub continuousOn_const).mono hsub_t)
        (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le ht.2⟩).2.2.sub_const _) fun z hz ↦ by
          have hiz := (abs_le.mp (hi_abs z ⟨hz.1.le, hz.2.le.trans ht.2⟩)).1
          rw [popRhsB_uPhase1]; linarith
      change b1 t - 1.5 * 10 ^ 11 ≤ (b1 0 - 1.5 * 10 ^ 11) * Real.exp (-0.87 * (t - 0)) at hle
      rw [hb0] at hle; nlinarith [Real.exp_nonneg (-0.87 * (t - 0))]
    have hb_lb : -1.6 * 10 ^ 11 ≤ b1 t := by
      have hle := exp_shift_lower_of_hasDerivAt (f := fun z ↦ b1 z + 1.5 * 10 ^ 11) (k := 0.87)
        ht.1 ((hpop_r.2.2.1.add continuousOn_const).mono hsub_t)
        (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le ht.2⟩).2.2.add_const _) fun z hz ↦ by
          have hiz := (abs_le.mp (hi_abs z ⟨hz.1.le, hz.2.le.trans ht.2⟩)).2
          rw [popRhsB_uPhase1]; linarith
      change (b1 0 + 1.5 * 10 ^ 11) * Real.exp (-0.87 * (t - 0)) ≤ b1 t + 1.5 * 10 ^ 11 at hle
      rw [hb0] at hle; nlinarith [Real.exp_nonneg (-0.87 * (t - 0))]
    have hbt_abs : |b1 t| ≤ 1.6 * 10 ^ 11 := abs_le.mpr ⟨by linarith, hb_ub⟩
    rw [abs_of_pos (hs_pos t ht)]
    refine max_le ?_ (max_le ((hi_abs t ht).trans (by norm_num [R1]))
      (hbt_abs.trans (by norm_num [R1])))
    linarith [hsi_ub t ht, hi_ge t ⟨ht.1, ht.2.trans hr.2⟩,
      show (10 : ℝ) ^ 9 ≤ R1 / 2 by norm_num [R1]]
  have hnonneg_props : ∀ τ ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 τ, 0 ≤ i1 t) →
      (i1 τ = 0 ∨ τ = 1) → 100 < s1 τ ∧ b1 τ < -1 / 3 ∧ τ ≠ 1 := by
    intro τ hτ hi_nn hcase
    have hpop := hunclamp τ hτ fun t ht ↦ by linarith [hi_nn t ht]
    have hu_τ := const_uPhase1_mem_admissible τ
    have hd := hasDerivAt_of_isPopTrajectory_const_on (a := 0) (b := τ) (u0 := uPhase1)
      le_rfl hτ.1 le_rfl hu_τ (fun _ _ ↦ rfl) hpop
    have hs0 : s1 0 = 520 := by simpa using hpop.2.2.2.1 0 ⟨le_rfl, hτ.1⟩
    have hi0 : i1 0 = 275 := by simpa using hpop.2.2.2.2.1 0 ⟨le_rfl, hτ.1⟩
    have hb0 : b1 0 = 250 := by simpa using hpop.2.2.2.2.2 0 ⟨le_rfl, hτ.1⟩
    have hs_pos := pos_s_of_const_on (by simp [clinicalParams_def]; norm_num)
      (by rw [hs0]; norm_num)
      hpop.1 hpop.2.2.1 fun z hz ↦ (hd z hz).1
    have hi_while_b_nn : ∀ q ∈ Icc 0 (min τ 0.02), (∀ z ∈ Icc 0 q, 0 ≤ b1 z) → 200 < i1 q := by
      intro q hq hb_nn_q
      have hqτ : q ≤ τ := hq.2.trans (min_le_left _ _)
      have hq02 : q ≤ 0.02 := hq.2.trans (min_le_right _ _)
      have hle := exp_shift_lower_of_hasDerivAt (k := 0.5) hq.1
        (hpop.2.1.mono (Icc_subset_Icc_right hqτ))
        (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le hqτ⟩).2.1) fun z hz ↦ by
          rw [popRhsI_uPhase1]
          nlinarith [hs_pos z ⟨hz.1.le, hz.2.le.trans hqτ⟩, hb_nn_q z ⟨hz.1.le, hz.2.le⟩,
            hi_nn z ⟨hz.1.le, hz.2.le.trans hqτ⟩]
      rw [hi0] at hle
      have hexp : (0.99 : ℝ) ≤ Real.exp (-0.5 * (q - 0)) :=
        exp_neg_point_zero_one_gt.trans (Real.exp_le_exp.mpr (by linarith))
      nlinarith
    have hb_hits_zero : ∃ t ∈ Icc 0 (min τ 0.02), b1 t ≤ 0 := by
      by_contra! hb_pos
      rcases le_total τ 0.02 with hle02 | hgt02
      · rcases hcase with hiτ0 | rfl
        · have hmin_eq : min τ 0.02 = τ := min_eq_left hle02
          have := hi_while_b_nn τ ⟨hτ.1, by rw [hmin_eq]⟩
            fun z hz ↦ (hb_pos z ⟨hz.1, by rw [hmin_eq]; exact hz.2⟩).le
          linarith
        · norm_num at hle02
      · have hmin_eq : min τ 0.02 = 0.02 := min_eq_right hgt02
        have hle := sub_le_mul_of_hasDerivAt_le (c := -20000) (by norm_num : (0 : ℝ) ≤ 0.02)
          (hpop.2.2.1.mono (Icc_subset_Icc_right hgt02))
          (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le hgt02⟩).2.2) fun z hz ↦ by
            have hiz := hi_while_b_nn z ⟨hz.1.le, by rw [hmin_eq]; exact hz.2.le⟩
              fun w hw ↦ (hb_pos w ⟨hw.1, by rw [hmin_eq]; exact hw.2.trans hz.2.le⟩).le
            have hbz := (hb_pos z ⟨hz.1.le, by rw [hmin_eq]; exact hz.2.le⟩).le
            rw [popRhsB_uPhase1]; linarith
        have hb02 := hb_pos 0.02 ⟨by norm_num, by rw [hmin_eq]⟩
        rw [hb0] at hle; linarith
    obtain ⟨tB, htB, hbtB, _, hb_nn_tB⟩ := exists_first_zero_of_continuousOn
      (hpop.2.2.1.mono (Icc_subset_Icc_right (min_le_left _ _))) (by rw [hb0]; norm_num)
      hb_hits_zero
    have htB_le_τ : tB ≤ τ := htB.2.trans (min_le_left _ _)
    have htB_le_02 : tB ≤ 0.02 := htB.2.trans (min_le_right _ _)
    have hitB_gt : 200 < i1 tB := hi_while_b_nn tB ⟨htB.1.le, htB.2⟩ hb_nn_tB
    have hb_ub_tB : ∀ q ∈ Icc 0 tB, b1 q ≤ 250 := fun q hq ↦ by
      have hle := sub_le_mul_of_hasDerivAt_le (c := 0) hq.1
        (hpop.2.2.1.mono (Icc_subset_Icc_right (hq.2.trans htB_le_τ)))
        (fun z hz ↦ (hd z ⟨hz.1, (hz.2.trans_le hq.2).trans_le htB_le_τ⟩).2.2) fun z hz ↦ by
          rw [popRhsB_uPhase1]
          linarith [hi_nn z ⟨hz.1.le, (hz.2.le.trans hq.2).trans htB_le_τ⟩,
            hb_nn_tB z ⟨hz.1.le, hz.2.le.trans hq.2⟩]
      rw [hb0] at hle; linarith
    have hstB_gt : 100 < s1 tB := by
      have hle := exp_shift_lower_of_hasDerivAt (k := 66) htB.1.le
        (hpop.1.mono (Icc_subset_Icc_right htB_le_τ))
        (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le htB_le_τ⟩).1) fun z hz ↦ by
          rw [popRhsS_uPhase1]
          nlinarith [hs_pos z ⟨hz.1.le, hz.2.le.trans htB_le_τ⟩, hb_ub_tB z ⟨hz.1.le, hz.2.le⟩]
      rw [hs0] at hle
      have hexp : (0.2 : ℝ) < Real.exp (-66 * (tB - 0)) :=
        exp_neg_one_thirty_two_gt.trans_le (Real.exp_le_exp.mpr (by linarith))
      nlinarith
    have hs_ub_tB : ∀ q ∈ Icc 0 tB, s1 q < 700 := fun q hq ↦ by
      have hle := exp_shift_upper_of_hasDerivAt (f := fun z ↦ s1 z + 3) (k := -10) hq.1
        ((hpop.1.add continuousOn_const).mono (Icc_subset_Icc_right (hq.2.trans htB_le_τ)))
        (fun z hz ↦ (hd z ⟨hz.1, (hz.2.trans_le hq.2).trans_le htB_le_τ⟩).1.add_const 3)
        fun z hz ↦ by
          rw [popRhsS_uPhase1]
          nlinarith [hs_pos z ⟨hz.1.le, (hz.2.le.trans hq.2).trans htB_le_τ⟩,
            hb_nn_tB z ⟨hz.1.le, hz.2.le.trans hq.2⟩]
      change s1 q + 3 ≤ (s1 0 + 3) * Real.exp (-(-10) * (q - 0)) at hle
      have hexp : Real.exp (-(-10) * (q - 0)) ≤ 1.25 :=
        (Real.exp_le_exp.mpr (by linarith [hq.2])).trans exp_point_two_le
      rw [hs0] at hle
      have hmul := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 520 + 3)
      norm_num at hle hmul; linarith
    have hitB_le : i1 tB ≤ 1325 := by
      have hle := sub_le_mul_of_hasDerivAt_le (c := 52500) htB.1.le
        (hpop.2.1.mono (Icc_subset_Icc_right htB_le_τ))
        (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le htB_le_τ⟩).2.1) fun z hz ↦ by
          rw [popRhsI_uPhase1]
          nlinarith [hs_pos z ⟨hz.1.le, hz.2.le.trans htB_le_τ⟩, hs_ub_tB z ⟨hz.1.le, hz.2.le⟩,
            hb_nn_tB z ⟨hz.1.le, hz.2.le⟩, hb_ub_tB z ⟨hz.1.le, hz.2.le⟩,
            hi_nn z ⟨hz.1.le, hz.2.le.trans htB_le_τ⟩]
      rw [hi0] at hle; linarith [htB.1]
    have hb_nonpos_after : ∀ q ∈ Icc tB τ, b1 q ≤ 0 := fun q hq ↦ by
      have hle := exp_shift_upper_of_hasDerivAt (k := 0.87) hq.1
        (hpop.2.2.1.mono (Icc_subset_Icc htB.1.le hq.2))
        (fun z hz ↦ (hd z ⟨htB.1.trans hz.1, hz.2.trans_le hq.2⟩).2.2) fun z hz ↦ by
          rw [popRhsB_uPhase1]; linarith [hi_nn z ⟨(htB.1.trans hz.1).le, hz.2.le.trans hq.2⟩]
      rw [hbtB, zero_mul] at hle; exact hle
    have hi_ub_after : ∀ q ∈ Icc tB τ, i1 q ≤ 1325 := fun q hq ↦ by
      have hle := sub_le_mul_of_hasDerivAt_le (c := 0) hq.1
        (hpop.2.1.mono (Icc_subset_Icc htB.1.le hq.2))
        (fun z hz ↦ (hd z ⟨htB.1.trans hz.1, hz.2.trans_le hq.2⟩).2.1) fun z hz ↦ by
          rw [popRhsI_uPhase1]
          nlinarith [hs_pos z ⟨(htB.1.trans hz.1).le, hz.2.le.trans hq.2⟩,
            hb_nonpos_after z ⟨hz.1.le, hz.2.le.trans hq.2⟩,
            hi_nn z ⟨(htB.1.trans hz.1).le, hz.2.le.trans hq.2⟩]
      linarith
    have hs_growth_after : ∀ q ∈ Icc tB τ, 100 * Real.exp (9.98 * (q - tB)) < s1 q := fun q hq ↦ by
      have hle := exp_shift_lower_of_hasDerivAt (k := -9.98) hq.1
        (hpop.1.mono (Icc_subset_Icc htB.1.le hq.2))
        (fun z hz ↦ (hd z ⟨htB.1.trans hz.1, hz.2.trans_le hq.2⟩).1) fun z hz ↦ by
          rw [popRhsS_uPhase1]
          nlinarith [hs_pos z ⟨(htB.1.trans hz.1).le, hz.2.le.trans hq.2⟩,
            hb_nonpos_after z ⟨hz.1.le, hz.2.le.trans hq.2⟩]
      have hexp_pos := Real.exp_pos (9.98 * (q - tB))
      rw [show -(-9.98) * (q - tB) = 9.98 * (q - tB) by ring] at hle
      nlinarith
    have hb_hits_neg1 : ∃ t ∈ Icc tB (min τ (tB + 0.01)), b1 t ≤ -1 := by
      by_contra! hb_gt_neg1
      let tEnd := min τ (tB + 0.01)
      have htEnd_ge : tB ≤ tEnd := le_min htB_le_τ (by linarith)
      have htEnd_τ : tEnd ≤ τ := min_le_left _ _
      have htEnd_01 : tEnd - tB ≤ 0.01 := by
        have h1 : tEnd ≤ tB + 0.01 := min_le_right _ _
        linarith
      have hs_800 : ∀ q ∈ Icc tB tEnd, s1 q < 800 := fun q hq ↦ by
        have hle := exp_shift_upper_of_hasDerivAt (f := fun z ↦ s1 z + 2) (k := -11) hq.1
          ((hpop.1.add continuousOn_const).mono (Icc_subset_Icc htB.1.le (hq.2.trans htEnd_τ)))
          (fun z hz ↦
            (hd z ⟨htB.1.trans hz.1, (hz.2.trans_le hq.2).trans_le htEnd_τ⟩).1.add_const 2)
          fun z hz ↦ by
            rw [popRhsS_uPhase1]
            nlinarith [hs_pos z ⟨(htB.1.trans hz.1).le, (hz.2.le.trans hq.2).trans htEnd_τ⟩,
              hb_gt_neg1 z ⟨hz.1.le, hz.2.le.trans hq.2⟩]
        change s1 q + 2 ≤ (s1 tB + 2) * Real.exp (-(-11) * (q - tB)) at hle
        have hexp : Real.exp (-(-11) * (q - tB)) ≤ 1.13 :=
          ((Real.exp_le_exp.mpr (by linarith [hq.2])).trans exp_point_eleven_le).trans (by norm_num)
        have hstB_702 : s1 tB + 2 ≤ 702 := by linarith [hs_ub_tB tB ⟨htB.1.le, le_rfl⟩]
        have h1 : (s1 tB + 2) * Real.exp (-(-11) * (q - tB)) ≤
            702 * Real.exp (-(-11) * (q - tB)) :=
          mul_le_mul_of_nonneg_right hstB_702 (Real.exp_nonneg _)
        have h2 : 702 * Real.exp (-(-11) * (q - tB)) ≤ 702 * 1.13 :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
        have h12 : s1 q + 2 ≤ 702 * 1.13 := hle.trans (h1.trans h2)
        linarith
      have hi_100 : ∀ q ∈ Icc tB tEnd, 100 < i1 q := fun q hq ↦ by
        have hle := sub_ge_mul_of_hasDerivAt_ge (c := -1000) hq.1
          (hpop.2.1.mono (Icc_subset_Icc htB.1.le (hq.2.trans htEnd_τ)))
          (fun z hz ↦ (hd z ⟨htB.1.trans hz.1, (hz.2.trans_le hq.2).trans_le htEnd_τ⟩).2.1)
          fun z hz ↦ by
            rw [popRhsI_uPhase1]
            nlinarith [hs_pos z ⟨(htB.1.trans hz.1).le, (hz.2.le.trans hq.2).trans htEnd_τ⟩,
              hs_800 z ⟨hz.1.le, hz.2.le.trans hq.2⟩,
              hb_nonpos_after z ⟨hz.1.le, (hz.2.le.trans hq.2).trans htEnd_τ⟩,
              hb_gt_neg1 z ⟨hz.1.le, hz.2.le.trans hq.2⟩,
              hi_ub_after z ⟨hz.1.le, (hz.2.le.trans hq.2).trans htEnd_τ⟩]
        linarith [hq.2]
      rcases le_total τ (tB + 0.01) with hle01 | hgt01
      · rcases hcase with hiτ0 | rfl
        · have hmin_eq : tEnd = τ := min_eq_left hle01
          linarith [hi_100 τ ⟨htB_le_τ, by rw [hmin_eq]⟩]
        · linarith
      · have hmin_eq : tEnd = tB + 0.01 := min_eq_right hgt01
        have hle := sub_le_mul_of_hasDerivAt_le (c := -10000) htEnd_ge
          (hpop.2.2.1.mono (Icc_subset_Icc htB.1.le htEnd_τ))
          (fun z hz ↦ (hd z ⟨htB.1.trans hz.1, hz.2.trans_le htEnd_τ⟩).2.2) fun z hz ↦ by
            rw [popRhsB_uPhase1]
            linarith [hi_100 z ⟨hz.1.le, hz.2.le⟩, hb_gt_neg1 z ⟨hz.1.le, hz.2.le⟩]
        linarith [hb_gt_neg1 tEnd ⟨htEnd_ge, le_rfl⟩, hbtB]
    obtain ⟨tNeg, htNeg, hbtNeg⟩ := hb_hits_neg1
    have htNeg_τ : tNeg ≤ τ := htNeg.2.trans (min_le_left _ _)
    have hb_third : ∀ q ∈ Icc tNeg τ, b1 q < -1 / 3 := fun q hq ↦ by
      have hle := exp_shift_upper_of_hasDerivAt (k := 0.87) hq.1
        (hpop.2.2.1.mono (Icc_subset_Icc (htB.1.le.trans htNeg.1) hq.2))
        (fun z hz ↦ (hd z ⟨(htB.1.trans_le htNeg.1).trans hz.1, hz.2.trans_le hq.2⟩).2.2)
        fun z hz ↦ by
          rw [popRhsB_uPhase1]
          linarith [hi_nn z ⟨((htB.1.trans_le htNeg.1).trans hz.1).le, hz.2.le.trans hq.2⟩]
      have hexp : (1 / 3 : ℝ) < Real.exp (-0.87 * (q - tNeg)) :=
        exp_neg_point_eighty_seven_gt.trans_le
          (Real.exp_le_exp.mpr (by linarith [htB.1, htNeg.1, hq.2, hτ.2]))
      nlinarith [Real.exp_nonneg (-0.87 * (q - tNeg))]
    have hτ_ne1 : τ ≠ 1 := by
      rintro rfl
      have htNeg_77 : tNeg ≤ 0.77 := by linarith [htNeg.2.trans (min_le_right 1 (tB + 0.01))]
      have hle := sub_le_mul_of_hasDerivAt_le (c := -6000) (by norm_num : (0.77 : ℝ) ≤ 1)
        (hpop.2.1.mono (Icc_subset_Icc_left (by norm_num)))
        (fun z hz ↦ (hd z ⟨by linarith [hz.1], hz.2⟩).2.1) fun z hz ↦ by
          have hs_z : 60000 < s1 z := by
            have hg := hs_growth_after z ⟨by linarith [hz.1], hz.2.le⟩
            have he : (600 : ℝ) < Real.exp (9.98 * (z - tB)) :=
              exp_seven_point_four_gt.trans_le (Real.exp_le_exp.mpr (by linarith [hz.1]))
            nlinarith
          rw [popRhsI_uPhase1]
          nlinarith [hb_third z ⟨by linarith [hz.1], hz.2.le⟩,
            hi_nn z ⟨by linarith [hz.1], hz.2.le⟩]
      linarith [hi_ub_after 0.77 ⟨by linarith, by norm_num⟩, hi_nn 1 ⟨by norm_num, le_rfl⟩]
    have hsτ_gt : 100 < s1 τ := by
      have hg := hs_growth_after τ ⟨htB_le_τ, le_rfl⟩
      nlinarith [Real.one_le_exp (show 0 ≤ 9.98 * (τ - tB) by linarith)]
    exact ⟨hsτ_gt, hb_third τ ⟨htNeg_τ, le_rfl⟩, hτ_ne1⟩
  have hi_hits_zero : ∃ t ∈ Icc (0 : ℝ) 1, i1 t ≤ 0 := by
    by_contra! hi_pos
    exact (hnonneg_props 1 ⟨by norm_num, le_rfl⟩ (fun t ht ↦ (hi_pos t ht).le) (Or.inr rfl)).2.2
      rfl
  have hi0_init : i1 0 = 275 := by simpa using hi_eq 0 ⟨le_rfl, by norm_num⟩
  obtain ⟨tI, htI, hitI, _, hi_nn_tI⟩ := exists_first_zero_of_continuousOn hi_c
    (by rw [hi0_init]; norm_num) hi_hits_zero
  obtain ⟨hstI, hbtI, htI_ne1⟩ := hnonneg_props tI ⟨htI.1.le, htI.2⟩ hi_nn_tI (Or.inl hitI)
  have htI_lt1 : tI < 1 := lt_of_le_of_ne htI.2 htI_ne1
  let gap : ℝ := min (1 / 4) (min (s1 tI - 100) (-1 / 3 - b1 tI)) / 2
  have hgap_pos : 0 < gap := by dsimp [gap]; positivity [sub_pos.mpr hstI, sub_pos.mpr hbtI]
  obtain ⟨δs, hδs, hbs⟩ := Metric.continuousWithinAt_iff.mp (hs_c tI ⟨htI.1.le, htI.2⟩) gap hgap_pos
  obtain ⟨δi, hδi, hbi⟩ := Metric.continuousWithinAt_iff.mp (hi_c tI ⟨htI.1.le, htI.2⟩) gap hgap_pos
  obtain ⟨δb, hδb, hbb⟩ := Metric.continuousWithinAt_iff.mp (hb_c tI ⟨htI.1.le, htI.2⟩) gap hgap_pos
  let δ : ℝ := min ((1 - tI) / 2) (min (δs / 2) (min (δi / 2) (δb / 2)))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have htI_δ_le1 : tI + δ ≤ 1 := by
    have : δ ≤ (1 - tI) / 2 := min_le_left _ _; linarith
  have hnear_Icc : ∀ t ∈ Icc tI (tI + δ),
      100 < s1 t ∧ -1 / 4 < i1 t ∧ i1 t < 1 / 4 ∧ b1 t < -1 / 3 := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨htI.1.le.trans ht.1, ht.2.trans htI_δ_le1⟩
    have hdist : dist t tI ≤ δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have hds : dist t tI < δs := hdist.trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
    have hdi : dist t tI < δi := hdist.trans_lt
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (by linarith))))
    have hdb : dist t tI < δb := hdist.trans_lt
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
        ((min_le_right _ _).trans_lt (by linarith))))
    have hs_t := abs_lt.mp (Real.dist_eq (s1 t) (s1 tI) ▸ hbs ht01 hds)
    have hi_t := abs_lt.mp (Real.dist_eq (i1 t) (i1 tI) ▸ hbi ht01 hdi)
    have hb_t := abs_lt.mp (Real.dist_eq (b1 t) (b1 tI) ▸ hbb ht01 hdb)
    have hg1 : gap ≤ (1 / 4 : ℝ) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hg2 : gap ≤ (s1 tI - 100) / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hg3 : gap ≤ (-1 / 3 - b1 tI) / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    exact ⟨by linarith, by linarith [hitI], by linarith [hitI], by linarith⟩
  have hpop_δ : IsPopTrajectory clinicalParams (tI + δ) 520 275 250 (fun _ ↦ uPhase1) s1 i1 b1 := by
    refine hunclamp (tI + δ) ⟨by linarith [htI.1], htI_δ_le1⟩ fun t ht ↦ ?_
    rcases le_or_gt t tI with hle | hgt
    · linarith [hi_nn_tI t ⟨ht.1, hle⟩]
    · linarith [(hnear_Icc t ⟨hgt.le, ht.2⟩).2.1]
  let t3 : ℝ := tI + δ / 2
  have ht3_def : t3 = tI + δ / 2 := rfl
  have ht3_oo : t3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [htI.1], by linarith⟩
  have hpop_t3 := isPopTrajectory_mono (τ := t3) (by linarith) hpop_δ
  have hd_δ := hasDerivAt_of_isPopTrajectory_const_on (a := 0) (b := tI + δ) (u0 := uPhase1)
    le_rfl (by linarith [htI.1]) le_rfl (const_uPhase1_mem_admissible _) (fun _ _ ↦ rfl) hpop_δ
  have hi_t3_neg : i1 t3 < 0 := by
    have hle := sub_le_mul_of_hasDerivAt_le (c := -9) (by linarith : tI ≤ t3)
      (hpop_δ.2.1.mono (Icc_subset_Icc htI.1.le (by linarith)))
      (fun z hz ↦ (hd_δ z ⟨htI.1.trans hz.1, by linarith [hz.2]⟩).2.1) fun z hz ↦ by
        have hnz := hnear_Icc z ⟨hz.1.le, by linarith [hz.2]⟩
        rw [popRhsI_uPhase1]; nlinarith [hnz.1, hnz.2.1, hnz.2.2.1, hnz.2.2.2]
    linarith [hitI]
  have hnt3 := hnear_Icc t3 ⟨by linarith, by linarith⟩
  exact ⟨t3, ht3_oo, s1, i1, b1, hpop_t3, hnt3.1, by linarith [hnt3.2.1], hi_t3_neg, hnt3.2.2.2⟩

private noncomputable def phase1Time : ℝ := Classical.choose exists_phase1_crossing

/-- Two-phase piecewise-constant uncapped MDT control in `admissibleControls T uncappedClinicalMax`:
applies `(D_23, D_31, D_33) = (10, 10, 10)` on `[0, phase1Time]` to drive `B` and `I` negative,
then switches to `D_31 = 10` for `t > phase1Time` to induce Riccati blow-up. -/
noncomputable def uncappedBlowUpControl (t : ℝ) : Control :=
  if t ≤ phase1Time then uPhase1 else uPhase2

private lemma measurable_uncappedBlowUpControl : Measurable uncappedBlowUpControl :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma uncappedBlowUpControl_mem_admissibleControls (T : ℝ) :
    uncappedBlowUpControl ∈ admissibleControls T uncappedClinicalMax :=
  ⟨measurable_uncappedBlowUpControl.aestronglyMeasurable, fun t _ ↦ by
    dsimp only [uncappedBlowUpControl]
    split_ifs <;> [exact uPhase1_mem_box; exact uPhase2_mem_box]⟩

private lemma phase1Time_spec :
    phase1Time ∈ Ioo (0 : ℝ) 1 ∧ ∃ s1 i1 b1 : ℝ → ℝ,
      IsPopTrajectory clinicalParams phase1Time 520 275 250 (fun _ ↦ uPhase1) s1 i1 b1 ∧
      100 < s1 phase1Time ∧ -1 < i1 phase1Time ∧ i1 phase1Time < 0 ∧ b1 phase1Time < -1 / 3 :=
  Classical.choose_spec exists_phase1_crossing

private lemma uncappedBlowUpControl_of_le {t : ℝ} (h : t ≤ phase1Time) :
    uncappedBlowUpControl t = uPhase1 := by
  dsimp only [uncappedBlowUpControl]; split_ifs; rfl

private lemma uncappedBlowUpControl_of_gt {t : ℝ} (h : phase1Time < t) :
    uncappedBlowUpControl t = uPhase2 := by
  dsimp only [uncappedBlowUpControl]; split_ifs <;> [linarith; rfl]

private lemma phase2_positivity {τ : ℝ} {s i b : ℝ → ℝ} (hτ : phase1Time ≤ τ)
    (hpop : IsPopTrajectory clinicalParams τ 520 275 250 uncappedBlowUpControl s i b) :
    1 / 3 < -b phase1Time ∧
      ∀ t ∈ Icc phase1Time τ, 100 < s t ∧ -i t < s t ∧ 0 < -i t ∧ 0 < -b t := by
  obtain ⟨ht3_oo, s1, i1, b1, hpop1, hs1_t3, hi1_gt, hi1_lt, hb1_lt⟩ := phase1Time_spec
  have heq1 := eqOn_of_isPopTrajectory (x0 := clinicalInitState) ht3_oo.1.le
    (uncappedBlowUpControl_mem_admissibleControls phase1Time)
    (const_uPhase1_mem_admissible phase1Time) (fun _ ht ↦ uncappedBlowUpControl_of_le ht.2)
    (isPopTrajectory_mono hτ hpop) hpop1 phase1Time ⟨ht3_oo.1.le, le_rfl⟩
  have hbt3 : 1 / 3 < -b phase1Time := by linarith [heq1.2.2]
  refine ⟨hbt3, ?_⟩
  have hd := hasDerivAt_of_isPopTrajectory_const_on (a := phase1Time) (b := τ) (u0 := uPhase2)
    ht3_oo.1.le hτ le_rfl (uncappedBlowUpControl_mem_admissibleControls τ)
    (fun _ ht ↦ uncappedBlowUpControl_of_gt ht.1) hpop
  let g : ℝ → ℝ := fun t ↦ min (s t - 100) (min (s t + i t) (min (-i t) (-b t)))
  have hsub_τ : Icc phase1Time τ ⊆ Icc 0 τ := Icc_subset_Icc_left ht3_oo.1.le
  have hgc : ContinuousOn g (Icc phase1Time τ) :=
    ((hpop.1.mono hsub_τ).sub continuousOn_const).inf
      (((hpop.1.mono hsub_τ).add (hpop.2.1.mono hsub_τ)).inf
        ((hpop.2.1.mono hsub_τ).neg.inf (hpop.2.2.1.mono hsub_τ).neg))
  have hgt3 : 0 < g phase1Time := lt_min (by linarith [heq1.1])
    (lt_min (by linarith [heq1.1, heq1.2.1]) (lt_min (by linarith [heq1.2.1]) (by linarith)))
  have hg_all : ∀ t ∈ Icc phase1Time τ, 0 < g t := by
    by_contra! hbad
    obtain ⟨t0, ht0, hgt0, _, hgnn⟩ := exists_first_zero_of_continuousOn hgc hgt3 hbad
    have hprops (z : ℝ) (hz : z ∈ Icc phase1Time t0) :
        100 ≤ s z ∧ i z ≤ 0 ∧ b z ≤ 0 := by
      have hgz := hgnn z hz
      have h1 : 100 ≤ s z := by linarith [hgz.trans (min_le_left _ _)]
      have h2 : i z ≤ 0 := by
        linarith [hgz.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
      have h3 : b z ≤ 0 := by
        linarith [hgz.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]
      exact ⟨h1, h2, h3⟩
    have hsub0 : Icc phase1Time t0 ⊆ Icc 0 τ := Icc_subset_Icc ht3_oo.1.le ht0.2
    have hs_t0 : 100 < s t0 := by
      have hle := sub_ge_mul_of_hasDerivAt_ge (c := 0) ht0.1.le (hpop.1.mono hsub0)
        (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le ht0.2⟩).1) fun z hz ↦ by
          obtain ⟨h1, _, h3⟩ := hprops z ⟨hz.1.le, hz.2.le⟩
          rw [popRhsS_uPhase2]; nlinarith
      linarith [heq1.1]
    have hsi_t0 : 0 < s t0 + i t0 := by
      have hle := sub_ge_mul_of_hasDerivAt_ge (c := 0) ht0.1.le
        ((hpop.1.add hpop.2.1).mono hsub0)
        (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le ht0.2⟩).1.add
          (hd z ⟨hz.1, hz.2.trans_le ht0.2⟩).2.1) fun z hz ↦ by
          obtain ⟨h1, h2, _⟩ := hprops z ⟨hz.1.le, hz.2.le⟩
          rw [popRhsS_uPhase2, popRhsI_uPhase2]; linarith
      change 0 * (t0 - phase1Time) ≤ (s t0 + i t0) - (s phase1Time + i phase1Time) at hle
      linarith [heq1.1, heq1.2.1]
    have hi_t0 : 0 < -i t0 := by
      have hle := exp_shift_lower_of_hasDerivAt (f := fun z ↦ -i z) (k := 0.26828) ht0.1.le
        (hpop.2.1.neg.mono hsub0) (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le ht0.2⟩).2.1.neg)
        fun z hz ↦ by
          obtain ⟨h1, _, h3⟩ := hprops z ⟨hz.1.le, hz.2.le⟩
          rw [popRhsI_uPhase2]; nlinarith
      exact lt_of_lt_of_le (mul_pos (by linarith [heq1.2.1]) (Real.exp_pos _)) hle
    have hb_t0 : 0 < -b t0 := by
      have hle := exp_shift_lower_of_hasDerivAt (f := fun z ↦ -b z) (k := 0.87) ht0.1.le
        (hpop.2.2.1.neg.mono hsub0) (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le ht0.2⟩).2.2.neg)
        fun z hz ↦ by
          obtain ⟨_, h2, _⟩ := hprops z ⟨hz.1.le, hz.2.le⟩
          rw [popRhsB_uPhase2]; linarith
      exact lt_of_lt_of_le (mul_pos (by linarith : 0 < -b phase1Time) (Real.exp_pos _)) hle
    linarith [show 0 < g t0 from lt_min (by linarith)
      (lt_min hsi_t0 (lt_min hi_t0 hb_t0))]
  intro t ht
  have hgt := hg_all t ht
  exact ⟨by linarith [lt_of_lt_of_le hgt (min_le_left _ _)],
    by linarith [lt_of_lt_of_le hgt ((min_le_right _ _).trans (min_le_left _ _))],
    lt_of_lt_of_le hgt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    lt_of_lt_of_le hgt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

private lemma not_exists_stateTrajectory_clinical_uncapped_fifteen :
    ¬ ∃ xTraj : ℝ → State,
      IsStateTrajectory clinicalParams 15 clinicalInitState uncappedBlowUpControl xTraj := by
  rintro ⟨xTraj, hxTraj⟩
  have ht3_oo : phase1Time ∈ Ioo (0 : ℝ) 1 := phase1Time_spec.1
  have hu15 := uncappedBlowUpControl_mem_admissibleControls 15
  have hpop := isPopTrajectory_of_isStateTrajectory hu15 hxTraj
  obtain ⟨hbt3, hpos⟩ := phase2_positivity (by linarith [ht3_oo.2]) hpop
  have hd := hasDerivAt_of_isPopTrajectory_const_on (a := phase1Time) (b := 15) (u0 := uPhase2)
    ht3_oo.1.le (by linarith [ht3_oo.2]) le_rfl hu15
    (fun _ ht ↦ uncappedBlowUpControl_of_gt ht.1) hpop
  let u : ℝ → ℝ := fun t ↦ -xTraj t idxI
  let v : ℝ → ℝ := fun t ↦ -xTraj t idxB
  have hu_c : ContinuousOn u (Icc 0 15) := hpop.2.1.neg
  have hv_c : ContinuousOn v (Icc 0 15) := hpop.2.2.1.neg
  have hs_65k : ∀ q ∈ Icc (phase1Time + 1) 15, 65000 < xTraj q idxS := fun q hq ↦ by
    have hle := exp_shift_lower_of_hasDerivAt (k := -9.98) (by linarith [hq.1] : phase1Time ≤ q)
      (hpop.1.mono (Icc_subset_Icc ht3_oo.1.le hq.2))
      (fun z hz ↦ (hd z ⟨hz.1, hz.2.trans_le hq.2⟩).1) fun z hz ↦ by
        obtain ⟨h1, _, _, h4⟩ := hpos z ⟨hz.1.le, hz.2.le.trans hq.2⟩
        rw [popRhsS_uPhase2]; nlinarith
    have hst3 := (hpos phase1Time ⟨le_rfl, by linarith [ht3_oo.2]⟩).1
    have he : (650 : ℝ) < Real.exp (-(-9.98) * (q - phase1Time)) :=
      (lt_trans (by norm_num) exp_nine_gt).trans_le (Real.exp_le_exp.mpr (by linarith [hq.1]))
    nlinarith [Real.exp_pos (-(-9.98) * (q - phase1Time))]
  have hv_lb_t11 : 1 / 12 < v (phase1Time + 1.1) := by
    have hle := exp_shift_lower_of_hasDerivAt (k := 0.87)
      (by linarith : phase1Time ≤ phase1Time + 1.1)
      (hv_c.mono (Icc_subset_Icc ht3_oo.1.le (by linarith [ht3_oo.2])))
      (fun z hz ↦ (hd z ⟨hz.1, by linarith [hz.2, ht3_oo.2]⟩).2.2.neg) fun z hz ↦ by
        obtain ⟨_, _, h3, _⟩ := hpos z ⟨hz.1.le, by linarith [hz.2, ht3_oo.2]⟩
        dsimp [v]; rw [popRhsB_uPhase2]; linarith
    have he : (1 / 4 : ℝ) ≤ Real.exp (-0.87 * (phase1Time + 1.1 - phase1Time)) :=
      exp_neg_one_ge.trans (Real.exp_le_exp.mpr (by norm_num))
    nlinarith
  have hz_hit : ∃ t ∈ Icc (phase1Time + 1) (phase1Time + 1.1), 0 ≤ u t - 10 * v t := by
    by_contra! hz_neg
    have hv_t1_pos : 0 < v (phase1Time + 1) :=
      (hpos (phase1Time + 1) ⟨by linarith, by linarith [ht3_oo.2]⟩).2.2.2
    have hv_ub : v (phase1Time + 1.1) ≤ 1.25 * v (phase1Time + 1) := by
      have hle := exp_shift_upper_of_hasDerivAt (k := -1.13)
        (by linarith : phase1Time + 1 ≤ phase1Time + 1.1)
        (hv_c.mono (Icc_subset_Icc (by linarith [ht3_oo.1]) (by linarith [ht3_oo.2])))
        (fun z hz ↦ (hd z ⟨by linarith [hz.1], by linarith [hz.2, ht3_oo.2]⟩).2.2.neg)
        fun z hz ↦ by
          have hzn := hz_neg z ⟨hz.1.le, hz.2.le⟩
          dsimp [u, v] at hzn ⊢; rw [popRhsB_uPhase2]; linarith
      have he : Real.exp (-(-1.13) * (phase1Time + 1.1 - (phase1Time + 1))) ≤ 1.25 :=
        (Real.exp_le_exp.mpr (by norm_num)).trans exp_point_two_le
      nlinarith
    have hv_lb_sub : ∀ z ∈ Icc (phase1Time + 1) (phase1Time + 1.1),
        (1 / 3 : ℝ) * v (phase1Time + 1) < v z := fun z hz ↦ by
      have hle := exp_shift_lower_of_hasDerivAt (k := 0.87) hz.1
        (hv_c.mono (Icc_subset_Icc (by linarith [ht3_oo.1]) (by linarith [hz.2, ht3_oo.2])))
        (fun w hw ↦ (hd w ⟨by linarith [hw.1], by linarith [hw.2, hz.2, ht3_oo.2]⟩).2.2.neg)
        fun w hw ↦ by
          obtain ⟨_, _, h3, _⟩ := hpos w ⟨by linarith [hw.1], by linarith [hw.2, hz.2, ht3_oo.2]⟩
          dsimp [v]; rw [popRhsB_uPhase2]; linarith
      have he : (1 / 3 : ℝ) < Real.exp (-0.87 * (z - (phase1Time + 1))) :=
        exp_neg_point_eighty_seven_gt.trans_le (Real.exp_le_exp.mpr (by linarith [hz.2]))
      nlinarith
    have hu_lb := sub_ge_mul_of_hasDerivAt_ge (c := 6000 * v (phase1Time + 1))
      (by linarith : phase1Time + 1 ≤ phase1Time + 1.1)
      (hu_c.mono (Icc_subset_Icc (by linarith [ht3_oo.1]) (by linarith [ht3_oo.2])))
      (fun z hz ↦ (hd z ⟨by linarith [hz.1], by linarith [hz.2, ht3_oo.2]⟩).2.1.neg) fun z hz ↦ by
        have hsz := hs_65k z ⟨hz.1.le, by linarith [hz.2, ht3_oo.2]⟩
        have hvz := hv_lb_sub z ⟨hz.1.le, hz.2.le⟩
        have hzn := hz_neg z ⟨hz.1.le, hz.2.le⟩
        dsimp [u, v] at hvz hzn ⊢; rw [popRhsI_uPhase2]; nlinarith
    have hu_t1_pos : 0 < u (phase1Time + 1) :=
      (hpos (phase1Time + 1) ⟨by linarith, by linarith [ht3_oo.2]⟩).2.2.1
    linarith [hz_neg (phase1Time + 1.1) ⟨by linarith, le_rfl⟩]
  obtain ⟨tHit, htHit, hztHit⟩ := hz_hit
  have hz_all : ∀ q ∈ Icc (phase1Time + 1.1) 15, 10 * v q ≤ u q := fun q hq ↦ by
    have hle := exp_shift_lower_of_hasDerivAt (f := fun z ↦ u z - 10 * v z) (k := 2.26828)
      (htHit.2.trans hq.1)
      ((hu_c.sub (continuousOn_const.mul hv_c)).mono
        (Icc_subset_Icc (by linarith [ht3_oo.1, htHit.1]) hq.2))
      (fun z hz ↦ (hd z ⟨by linarith [htHit.1, hz.1], hz.2.trans_le hq.2⟩).2.1.neg.sub
        ((hd z ⟨by linarith [htHit.1, hz.1], hz.2.trans_le hq.2⟩).2.2.neg.const_mul 10))
      fun z hz ↦ by
        have hsz := hs_65k z ⟨by linarith [htHit.1, hz.1], hz.2.le.trans hq.2⟩
        have hvz := (hpos z ⟨by linarith [htHit.1, hz.1], hz.2.le.trans hq.2⟩).2.2.2
        dsimp [u, v] at hvz ⊢; rw [popRhsI_uPhase2, popRhsB_uPhase2]; nlinarith
    nlinarith [mul_nonneg hztHit (Real.exp_nonneg (-2.26828 * (q - tHit)))]
  let t4 : ℝ := phase1Time + 10.1
  have ht4_def : t4 = phase1Time + 10.1 := rfl
  have hv_gt10 : ∀ q ∈ Icc t4 15, 10 < v q := fun q hq ↦ by
    have hle := exp_shift_lower_of_hasDerivAt (k := -1)
      (by linarith [hq.1] : phase1Time + 1.1 ≤ q)
      (hv_c.mono (Icc_subset_Icc (by linarith [ht3_oo.1]) hq.2))
      (fun z hz ↦ (hd z ⟨by linarith [hz.1], hz.2.trans_le hq.2⟩).2.2.neg) fun z hz ↦ by
        have hzq := hz_all z ⟨hz.1.le, hz.2.le.trans hq.2⟩
        have hvz := (hpos z ⟨by linarith [hz.1], hz.2.le.trans hq.2⟩).2.2.2
        dsimp [u, v] at hzq hvz ⊢; rw [popRhsB_uPhase2]; linarith
    have he : (1477 : ℝ) < Real.exp (-(-1) * (q - (phase1Time + 1.1))) :=
      exp_nine_gt.trans_le (Real.exp_le_exp.mpr (by linarith [hq.1]))
    nlinarith
  have hv_t4_pos : 0 < v t4 := lt_trans (by norm_num) (hv_gt10 t4 ⟨le_rfl, by linarith [ht3_oo.2]⟩)
  have hu_t4_pos : 0 < u t4 := (hpos t4 ⟨by linarith, by linarith [ht3_oo.2]⟩).2.2.1
  let c : ℝ := min (1 / 2) (u t4 / (2 * (v t4) ^ 2))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  let w : ℝ → ℝ := fun t ↦ u t - c * (v t) ^ 2
  let w' : ℝ → ℝ := fun t ↦ -popRhsI clinicalParams (xTraj t idxS) (xTraj t idxI) (xTraj t idxB)
    uPhase2 - c * (2 * v t * (-popRhsB clinicalParams (xTraj t idxI) (xTraj t idxB) uPhase2))
  have hw_c : ContinuousOn w (Icc 0 15) := hu_c.sub (continuousOn_const.mul (hv_c.pow 2))
  have hw_d : ∀ z ∈ Ioo phase1Time 15, HasDerivAt w (w' z) z := fun z hz ↦ by
    have hdv2 : HasDerivAt (fun r ↦ (v r) ^ 2)
        (2 * v z * (-popRhsB clinicalParams (xTraj z idxI) (xTraj z idxB) uPhase2)) z :=
      ((hd z hz).2.2.neg.pow 2).congr_deriv (by dsimp [v]; ring)
    exact (hd z hz).2.1.neg.sub (hdv2.const_mul c)
  have hw_all : ∀ q ∈ Icc t4 (t4 + 2.1), 0 ≤ w q := by
    by_contra! hw_bad
    have hsub_w : Icc t4 (t4 + 2.1) ⊆ Icc 0 15 :=
      Icc_subset_Icc (by linarith [ht3_oo.1]) (by linarith [ht3_oo.2])
    have hw_t4 : 0 < w t4 := by
      have hc2 : c ≤ u t4 / (2 * (v t4) ^ 2) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (v t4))
      have hdiv : u t4 / (2 * (v t4) ^ 2) * (v t4) ^ 2 = u t4 / 2 := by
        field_simp [hv_t4_pos.ne']
      dsimp [w]; linarith
    obtain ⟨q_bad, hq_bad, hwq_bad⟩ := hw_bad
    obtain ⟨t0, ht0, hwt0, hw_pos_Ico, _⟩ := exists_first_zero_of_continuousOn
      (hw_c.mono hsub_w) hw_t4 ⟨q_bad, hq_bad, hwq_bad.le⟩
    have ht0_15 : t0 < 15 := by linarith [ht0.2, ht3_oo.2]
    have hut0_eq : u t0 = c * (v t0) ^ 2 := by dsimp [w] at hwt0; linarith
    obtain ⟨hst0, hust0, _, hvt0⟩ := hpos t0 ⟨by linarith [ht0.1], ht0_15.le⟩
    have hw'_t0_pos : 0 < w' t0 := by
      have hcv2 : c * (v t0) ^ 2 < xTraj t0 idxS := by dsimp [u] at hut0_eq; linarith
      dsimp [w', v] at hvt0 hut0_eq ⊢
      rw [popRhsI_uPhase2, popRhsB_uPhase2]
      have hexpand : -(0.3 * xTraj t0 idxS * xTraj t0 idxB - 0.26828 * xTraj t0 idxI) -
          c * (2 * -xTraj t0 idxB * -(0.2 * xTraj t0 idxI - 0.87 * xTraj t0 idxB)) =
          (-xTraj t0 idxB) * (0.3 * xTraj t0 idxS + (1.74 - 0.26828) * c * (-xTraj t0 idxB) -
            0.4 * c * (c * (-xTraj t0 idxB) ^ 2)) := by
        have h_i : xTraj t0 idxI = -u t0 := by dsimp [u]; ring
        rw [h_i, hut0_eq]; dsimp [v]; ring
      rw [hexpand]
      refine mul_pos hvt0 ?_
      nlinarith [mul_pos hc_pos hvt0]
    have hw'_c : ContinuousOn w' (Icc 0 15) := by
      rcases hpop with ⟨hs_c, hi_c, hb_c, _, _, _⟩
      have hi'_c : ContinuousOn (fun t ↦ popRhsI clinicalParams
          (xTraj t idxS) (xTraj t idxI) (xTraj t idxB) uPhase2) (Icc 0 15) := by
        simp only [popRhsI_def]
        exact (((((continuousOn_const.mul hs_c).mul hb_c).sub
          (continuousOn_const.mul hi_c)).sub
          (continuousOn_const.mul hi_c)).sub
          (continuousOn_const.mul hi_c)).sub
          (continuousOn_const.mul hi_c)
      have hb'_c : ContinuousOn (fun t ↦ popRhsB clinicalParams
          (xTraj t idxI) (xTraj t idxB) uPhase2) (Icc 0 15) := by
        simp only [popRhsB_def]
        exact (((continuousOn_const.mul hi_c).sub
          (continuousOn_const.mul hb_c)).sub
          (continuousOn_const.mul hb_c)).sub
          (continuousOn_const.mul hb_c)
      dsimp [w', v]
      exact hi'_c.neg.sub
        (continuousOn_const.mul ((continuousOn_const.mul hb_c.neg).mul hb'_c.neg))
    obtain ⟨δw, hδw, hbw⟩ := Metric.continuousWithinAt_iff.mp
      (hw'_c t0 ⟨by linarith [ht3_oo.1, ht0.1], ht0_15.le⟩) (w' t0 / 2) (by linarith)
    let tL : ℝ := max t4 (t0 - δw / 2)
    have htL_Ico : tL ∈ Ico t4 t0 := ⟨le_max_left _ _, max_lt ht0.1 (by linarith)⟩
    have hge := sub_ge_mul_of_hasDerivAt_ge (c := 0) htL_Ico.2.le
      (hw_c.mono (Icc_subset_Icc (by linarith [ht3_oo.1, htL_Ico.1]) ht0_15.le))
      (fun z hz ↦ hw_d z ⟨by linarith [htL_Ico.1, hz.1], hz.2.trans ht0_15⟩) fun z hz ↦ by
        have hz015 : z ∈ Icc (0 : ℝ) 15 := ⟨by linarith [ht3_oo.1, htL_Ico.1, hz.1],
          (hz.2.trans ht0_15).le⟩
        have hdist : dist z t0 < δw := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hz.2])]
          linarith [le_max_right t4 (t0 - δw / 2), hz.1]
        have hnear := abs_lt.mp (Real.dist_eq (w' z) (w' t0) ▸ hbw hz015 hdist)
        linarith
    linarith [hw_pos_Ico tL htL_Ico]
  let tEnd : ℝ := t4 + 2.1
  have htEnd_def : tEnd = t4 + 2.1 := rfl
  have htEnd_15 : tEnd ≤ 15 := by linarith [ht3_oo.2]
  have hv_pos_sub : ∀ z ∈ Icc t4 tEnd, 0 < v z := fun z hz ↦
    lt_trans (by norm_num) (hv_gt10 z ⟨hz.1, hz.2.trans htEnd_15⟩)
  have hinv := sub_ge_mul_of_hasDerivAt_ge (f := fun z ↦ -(v z)⁻¹)
    (f' := fun z ↦ (-popRhsB clinicalParams (xTraj z idxI) (xTraj z idxB) uPhase2) / (v z) ^ 2)
    (c := 0.1 * c) (by linarith : t4 ≤ tEnd)
    (((hv_c.mono (Icc_subset_Icc (by linarith [ht3_oo.1]) htEnd_15)).inv₀
      fun z hz ↦ (hv_pos_sub z hz).ne').neg)
    (fun z hz ↦ (((hd z ⟨by linarith [hz.1], hz.2.trans_le htEnd_15⟩).2.2.neg.inv
      (hv_pos_sub z ⟨hz.1.le, hz.2.le⟩).ne').neg).congr_deriv (by dsimp [v]; ring))
    fun z hz ↦ by
      have hwz := hw_all z ⟨hz.1.le, hz.2.le⟩
      have hzz := hz_all z ⟨by linarith [hz.1], hz.2.le.trans htEnd_15⟩
      have hvz := hv_pos_sub z ⟨hz.1.le, hz.2.le⟩
      have hnum : 0.1 * c * (v z) ^ 2 ≤
          -popRhsB clinicalParams (xTraj z idxI) (xTraj z idxB) uPhase2 := by
        dsimp [w, u, v] at hwz hzz ⊢; rw [popRhsB_uPhase2]; linarith
      exact (le_div_iff₀ (sq_pos_of_pos hvz)).mpr hnum
  have hprod_gt : 1 < 0.1 * c * (tEnd - t4) * v t4 := by
    have hdt : tEnd - t4 = 2.1 := by dsimp [tEnd]; ring
    rw [hdt]
    rcases min_cases (1 / 2 : ℝ) (u t4 / (2 * (v t4) ^ 2)) with ⟨hc_eq, _⟩ | ⟨hc_eq, _⟩
    · change c = 1 / 2 at hc_eq
      have hv10 := hv_gt10 t4 ⟨le_rfl, by linarith [ht3_oo.2]⟩
      rw [hc_eq]; linarith
    · change c = u t4 / (2 * (v t4) ^ 2) at hc_eq
      have hzt4 := hz_all t4 ⟨by linarith, by linarith [ht3_oo.2]⟩
      have hsim : 0.1 * (u t4 / (2 * (v t4) ^ 2)) * 2.1 * v t4 =
          0.105 * (u t4 / v t4) := by field_simp [hv_t4_pos.ne']; ring
      have hdiv10 : (10 : ℝ) ≤ u t4 / v t4 := (le_div_iff₀ hv_t4_pos).mpr hzt4
      rw [hc_eq, hsim]; linarith
  have hgt_inv : (v t4)⁻¹ < 0.1 * c * (tEnd - t4) := (inv_lt_iff_one_lt_mul₀ hv_t4_pos).mpr
    (by linarith)
  have hneg_inv : 0 < -(v tEnd)⁻¹ := by linarith
  linarith [inv_pos.mpr (hv_pos_sub tEnd ⟨by linarith, le_rfl⟩)]

/-- Under `clinicalParams`, `clinicalInitState`, `T = 100`, and `uncappedClinicalMax`, no global
Carathéodory trajectory exists on `[0, 100]` for the two-phase uncapped control. -/
theorem not_exists_stateTrajectory_clinical_uncapped :
    ¬ ∃ xTraj : ℝ → State,
      IsStateTrajectory clinicalParams 100 clinicalInitState uncappedBlowUpControl xTraj := by
  rintro ⟨xTraj, hxTraj⟩
  exact not_exists_stateTrajectory_clinical_uncapped_fifteen
    ⟨xTraj, hxTraj.1.mono (Icc_subset_Icc_right (by norm_num)),
      fun t ht ↦ hxTraj.2 t ⟨ht.1, ht.2.trans (by norm_num)⟩⟩

/-- There exists an admissible control in `admissibleControls 100 uncappedClinicalMax` admitting no
global Carathéodory state trajectory on `[0, 100]` from `clinicalInitState` under
`clinicalParams`. -/
theorem exists_admissibleControl_no_global_stateTrajectory_clinical :
    ∃ dCtrl ∈ admissibleControls 100 uncappedClinicalMax,
      ¬ ∃ xTraj : ℝ → State,
        IsStateTrajectory clinicalParams 100 clinicalInitState dCtrl xTraj :=
  ⟨uncappedBlowUpControl, uncappedBlowUpControl_mem_admissibleControls 100,
    not_exists_stateTrajectory_clinical_uncapped⟩

/-! ### Unbounded-below cost functional and non-existence of an unconstrained optimal process -/

private lemma exists_arbitrarily_neg_idxI_before_blowup (U_target : ℝ) :
    ∃ τ ∈ Ico phase1Time 15, ∃ sτ iτ bτ : ℝ → ℝ,
      IsPopTrajectory clinicalParams τ 520 275 250 uncappedBlowUpControl sτ iτ bτ ∧
      U_target < -iτ τ ∧ 0 < sτ τ ∧ bτ τ < 0 := by
  by_contra! hbound
  obtain ⟨ht3_oo, s1, i1, b1, hpop1, _⟩ := phase1Time_spec
  let m1 : ℝ → ℝ := fun t ↦ max |s1 t| (max |i1 t| |b1 t|)
  obtain ⟨M1_raw, hM1_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := m1) (hpop1.1.abs.sup (hpop1.2.1.abs.sup hpop1.2.2.1.abs))
  let M1 : ℝ := max M1_raw 520
  have hM1_ge : 520 ≤ M1 := le_max_right _ _
  have hm1_le : ∀ t ∈ Icc 0 phase1Time, m1 t ≤ M1 := fun t ht ↦
    (le_abs_self (m1 t)).trans ((Real.norm_eq_abs (m1 t) ▸ hM1_raw t ht).trans (le_max_left _ _))
  let U_pos : ℝ := max U_target 1
  have hU_pos : 1 ≤ U_pos := le_max_right _ _
  let Ks : ℝ := 0.3 * (M1 + U_pos) + 11
  let S_max : ℝ := (M1 + U_pos + 21) * Real.exp (15 * Ks)
  let R_blow : ℝ := 2 * S_max
  have hS_max_gt : M1 + U_pos + 21 ≤ S_max := by
    have he : 1 ≤ Real.exp (15 * Ks) := Real.one_le_exp (by dsimp [Ks]; positivity)
    dsimp only [S_max]; nlinarith [show 0 ≤ M1 + U_pos + 21 by positivity]
  have hu15 := uncappedBlowUpControl_mem_admissibleControls 15
  obtain ⟨s, i, b, hs_c, hi_c, hb_c, hs_eq, hi_eq, hb_eq⟩ :=
    exists_clampedPopSol clinicalParams (T := 15) (R := R_blow) (by norm_num)
      (by dsimp [R_blow]; linarith) hu15 520 275 250
  have hinit_le : max |(520 : ℝ)| (max |(275 : ℝ)| |(250 : ℝ)|) ≤ R_blow / 2 := by
    rw [show R_blow / 2 = S_max by dsimp [R_blow]; ring]
    norm_num; linarith
  have hpop15 := (isPopTrajectory_of_clamped_apriori (τ := 15) (by norm_num) le_rfl
    (by dsimp [R_blow]; linarith) hinit_le hs_c hi_c hb_c hs_eq hi_eq hb_eq ?_).1
  · obtain ⟨x15, hx15, _⟩ := lift_pop_to_stateTrajectory (x0 := clinicalInitState) (by norm_num)
      hu15 hpop15
    exact not_exists_stateTrajectory_clinical_uncapped_fifteen ⟨x15, hx15⟩
  · intro r hr hpop_r t ht
    rw [show R_blow / 2 = S_max by dsimp [R_blow]; ring]
    have hpre : ∀ q ∈ Icc 0 (min r phase1Time),
        max |s q| (max |i q| |b q|) ≤ M1 := fun q hq ↦ by
      have hm_le : min r phase1Time ≤ phase1Time := min_le_right _ _
      have heq := eqOn_of_isPopTrajectory (x0 := clinicalInitState) hq.1
        (uncappedBlowUpControl_mem_admissibleControls q) (const_uPhase1_mem_admissible q)
        (fun _ hz ↦ uncappedBlowUpControl_of_le (hz.2.trans (hq.2.trans hm_le)))
        (isPopTrajectory_mono (hq.2.trans (min_le_left _ _)) hpop_r)
        (isPopTrajectory_mono (hq.2.trans hm_le) hpop1) q ⟨hq.1, le_rfl⟩
      rw [heq.1, heq.2.1, heq.2.2]
      exact hm1_le q ⟨hq.1, hq.2.trans hm_le⟩
    rcases le_or_gt t phase1Time with htle | htgt
    · exact (hpre t ⟨ht.1, le_min ht.2 htle⟩).trans (by linarith)
    · have hr_lt15 : r < 15 := by
        refine lt_of_le_of_ne hr.2 ?_; rintro rfl
        obtain ⟨x15, hx15, _⟩ := lift_pop_to_stateTrajectory (x0 := clinicalInitState)
          (by norm_num) hu15 hpop_r
        exact not_exists_stateTrajectory_clinical_uncapped_fifteen ⟨x15, hx15⟩
      have hr_ge : phase1Time ≤ r := htgt.le.trans ht.2
      have hpos_r := (phase2_positivity hr_ge hpop_r).2
      have hu_ub : ∀ q ∈ Icc phase1Time r, -i q ≤ U_pos := fun q hq ↦ by
        obtain ⟨hsq, _, _, hbq⟩ := hpos_r q hq
        have h1 := hbound q ⟨hq.1, hq.2.trans_lt hr_lt15⟩ s i b (isPopTrajectory_mono hq.2 hpop_r)
        by_contra! hgt
        exact absurd (by linarith : b q < 0) (not_lt.mpr (h1 ((le_max_left _ _).trans_lt hgt)
          (by linarith)))
      have hd_r := hasDerivAt_of_isPopTrajectory_const_on (a := phase1Time) (b := r)
        (u0 := uPhase2) ht3_oo.1.le hr_ge le_rfl
        (uncappedBlowUpControl_mem_admissibleControls r)
        (fun _ hz ↦ uncappedBlowUpControl_of_gt hz.1) hpop_r
      have h_t3 := hpre phase1Time ⟨ht3_oo.1.le, le_min hr_ge le_rfl⟩
      have hb_ub : ∀ q ∈ Icc phase1Time r, -b q ≤ M1 + U_pos := fun q hq ↦ by
        have hle := exp_shift_upper_of_hasDerivAt (f := fun z ↦ -b z - U_pos) (k := 0.87) hq.1
          ((hpop_r.2.2.1.neg.sub continuousOn_const).mono (Icc_subset_Icc ht3_oo.1.le hq.2))
          (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le hq.2⟩).2.2.neg.sub_const U_pos) fun z hz ↦ by
            have huz := hu_ub z ⟨hz.1.le, hz.2.le.trans hq.2⟩
            rw [popRhsB_uPhase2]; linarith
        change -b q - U_pos ≤ (-b phase1Time - U_pos) * Real.exp (-0.87 * (q - phase1Time)) at hle
        have hbt3_le : -b phase1Time ≤ M1 := (le_abs_self (-b phase1Time)).trans
          (abs_neg (b phase1Time) ▸
            (((le_max_right _ _).trans (le_max_right _ _)).trans h_t3))
        have he1 : Real.exp (-0.87 * (q - phase1Time)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hq.1])
        by_cases hsign : -b phase1Time - U_pos ≤ 0
        · nlinarith [Real.exp_nonneg (-0.87 * (q - phase1Time))]
        · nlinarith
      have hs_ub : s t ≤ S_max := by
        have hle := exp_shift_upper_of_hasDerivAt (f := fun z ↦ s z + 21) (k := -Ks) htgt.le
          ((hpop_r.1.add continuousOn_const).mono (Icc_subset_Icc ht3_oo.1.le ht.2))
          (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le ht.2⟩).1.add_const 21) fun z hz ↦ by
            obtain ⟨hsz, _, _, hbz⟩ := hpos_r z ⟨hz.1.le, hz.2.le.trans ht.2⟩
            have hbz_ub := hb_ub z ⟨hz.1.le, hz.2.le.trans ht.2⟩
            rw [popRhsS_uPhase2]; dsimp [Ks]; nlinarith
        change s t + 21 ≤ (s phase1Time + 21) * Real.exp (-(-Ks) * (t - phase1Time)) at hle
        have hst3_le : s phase1Time ≤ M1 := (le_abs_self _).trans ((le_max_left _ _).trans h_t3)
        have he_le : Real.exp (-(-Ks) * (t - phase1Time)) ≤ Real.exp (15 * Ks) :=
          Real.exp_le_exp.mpr (by dsimp [Ks]; nlinarith [ht3_oo.1, ht.2, hr.2])
        dsimp [S_max]; nlinarith [Real.exp_nonneg (-(-Ks) * (t - phase1Time))]
      obtain ⟨hst, _, hit, hbt⟩ := hpos_r t ⟨htgt.le, ht.2⟩
      have hit_ub := hu_ub t ⟨htgt.le, ht.2⟩
      have hbt_ub := hb_ub t ⟨htgt.le, ht.2⟩
      rw [abs_of_pos (by linarith : 0 < s t), abs_of_neg (by linarith), abs_of_neg (by linarith)]
      exact max_le hs_ub (max_le (by linarith) (by linarith))

/-- Under `clinicalParams`, `clinicalWeights`, `clinicalInitState`, `T = 100`, and
`uncappedClinicalMax`, the Lagrange cost functional `costFunctional` is unbounded below across
admissible control-trajectory pairs on `[0, 100]`. -/
theorem unbounded_below_costFunctional_clinical_uncapped (M : ℝ) :
    ∃ dCtrl ∈ admissibleControls 100 uncappedClinicalMax,
      ∃ xTraj : ℝ → State,
        IsStateTrajectory clinicalParams 100 clinicalInitState dCtrl xTraj ∧
        costFunctional clinicalWeights 100 xTraj dCtrl < M := by
  obtain ⟨ht3_oo, s1, i1, b1, hpop1, _⟩ := phase1Time_spec
  obtain ⟨C1_raw, hC1_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t ↦ i1 t + b1 t) (hpop1.2.1.add hpop1.2.2.1)
  let C1 : ℝ := max C1_raw 0
  have hC1_nn : 0 ≤ C1 := le_max_right _ _
  let U_target : ℝ := (|M| + 15 * C1 + 60000) * Real.exp 27 + 1
  obtain ⟨τ, hτ, sτ, iτ, bτ, hpopτ, hU_lt, hsτ_pos, hbτ_neg⟩ :=
    exists_arbitrarily_neg_idxI_before_blowup U_target
  have hτ0 : 0 < τ := ht3_oo.1.trans_le hτ.1
  let uFreeze : ℝ → Control := fun t ↦ if t ≤ τ then uncappedBlowUpControl t else uFreezeConst
  have huF_box (t : ℝ) : uFreeze t ∈ controlBox uncappedClinicalMax := by
    dsimp [uFreeze]; split_ifs
    · dsimp only [uncappedBlowUpControl]; split_ifs <;>
        [exact uPhase1_mem_box; exact uPhase2_mem_box]
    · exact uFreezeConst_mem_box
  have huFreeze : uFreeze ∈ admissibleControls 100 uncappedClinicalMax :=
    ⟨(Measurable.ite measurableSet_Iic measurable_uncappedBlowUpControl
      measurable_const).aestronglyMeasurable, fun t _ ↦ huF_box t⟩
  let mτ : ℝ → ℝ := fun t ↦ max |sτ t| (max |iτ t| |bτ t|)
  obtain ⟨Mτ_raw, hMτ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := mτ) (hpopτ.1.abs.sup (hpopτ.2.1.abs.sup hpopτ.2.2.1.abs))
  let Mτ : ℝ := max Mτ_raw 520
  have hMτ_ge : 520 ≤ Mτ := le_max_right _ _
  have hmτ_le : ∀ t ∈ Icc 0 τ, mτ t ≤ Mτ := fun t ht ↦
    (le_abs_self (mτ t)).trans ((Real.norm_eq_abs (mτ t) ▸ hMτ_raw t ht).trans (le_max_left _ _))
  let S_F : ℝ := (Mτ + 21) * Real.exp (100 * (0.3 * Mτ + 1))
  let R_F : ℝ := 2 * (S_F + 2 * S_F * Mτ + Mτ)
  have hSF_ge : Mτ + 21 ≤ S_F := by
    have he : 1 ≤ Real.exp (100 * (0.3 * Mτ + 1)) := Real.one_le_exp (by positivity)
    dsimp only [S_F]; nlinarith
  obtain ⟨sF, iF, bF, hsF_c, hiF_c, hbF_c, hsF_eq, hiF_eq, hbF_eq⟩ :=
    exists_clampedPopSol clinicalParams (T := 100) (R := R_F) (by norm_num)
      (by dsimp [R_F]; nlinarith) huFreeze 520 275 250
  have hpre_eq : ∀ r ∈ Icc (0 : ℝ) 100,
      IsPopTrajectory clinicalParams r 520 275 250 uFreeze sF iF bF →
      ∀ q ∈ Icc 0 (min r τ), sF q = sτ q ∧ iF q = iτ q ∧ bF q = bτ q := by
    intro r _ hpop_r q hq
    have hm_τ : min r τ ≤ τ := min_le_right _ _
    have huF_q : uFreeze ∈ admissibleControls q uncappedClinicalMax :=
      ⟨huFreeze.1.mono_set (Icc_subset_Icc_right ((hq.2.trans hm_τ).trans (by linarith [hτ.2]))),
        fun z _ ↦ huF_box z⟩
    exact eqOn_of_isPopTrajectory (x0 := clinicalInitState) hq.1 huF_q
      (uncappedBlowUpControl_mem_admissibleControls q)
      (fun z hz ↦ by
        dsimp only [uFreeze]
        have hzτ : z ≤ τ := hz.2.trans (hq.2.trans hm_τ)
        split_ifs; rfl)
      (isPopTrajectory_mono (hq.2.trans (min_le_left _ _)) hpop_r)
      (isPopTrajectory_mono (hq.2.trans hm_τ) hpopτ) q ⟨hq.1, le_rfl⟩
  have hpost_bounds : ∀ r ∈ Icc (0 : ℝ) 100, τ < r →
      IsPopTrajectory clinicalParams r 520 275 250 uFreeze sF iF bF →
      ∀ t ∈ Icc τ r,
        0 < sF t ∧ sF t ≤ S_F ∧ bτ τ ≤ bF t ∧ bF t < 0 ∧
        -2 * S_F * Mτ - Mτ ≤ iF t ∧ iF t ≤ iτ τ * Real.exp (-0.26828 * (t - τ)) := by
    intro r hr hτr hpop_r
    have heq_τ := hpre_eq r hr hpop_r τ ⟨hτ0.le, le_min hτr.le le_rfl⟩
    have huF_r : uFreeze ∈ admissibleControls r uncappedClinicalMax :=
      ⟨huFreeze.1.mono_set (Icc_subset_Icc_right hr.2), fun z _ ↦ huF_box z⟩
    have hd_r := hasDerivAt_of_isPopTrajectory_const_on (a := τ) (b := r) (u0 := uFreezeConst)
      hτ0.le hτr.le le_rfl huF_r
      (fun z hz ↦ by dsimp only [uFreeze]; split_ifs <;> [linarith [hz.1]; rfl]) hpop_r
    have hsub_r : Icc τ r ⊆ Icc 0 r := Icc_subset_Icc_left hτ0.le
    have hs_pos := pos_s_of_const_on (by simp [clinicalParams_def]; norm_num)
      (by rw [heq_τ.1]; exact hsτ_pos) (hpop_r.1.mono hsub_r) (hpop_r.2.2.1.mono hsub_r)
      fun z hz ↦ (hd_r z hz).1
    have hb_bounds : ∀ q ∈ Icc τ r, bτ τ ≤ bF q ∧ bF q < 0 := fun q hq ↦ by
      have hsub_q : Icc τ q ⊆ Icc 0 r := Icc_subset_Icc hτ0.le hq.2
      have hub := exp_shift_upper_of_hasDerivAt (k := 0.87) hq.1 (hpop_r.2.2.1.mono hsub_q)
        (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le hq.2⟩).2.2) fun z _ ↦ by
          rw [popRhsB_uFreeze]; linarith
      have hlb := exp_shift_lower_of_hasDerivAt (k := 0.87) hq.1 (hpop_r.2.2.1.mono hsub_q)
        (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le hq.2⟩).2.2) fun z _ ↦ by
          rw [popRhsB_uFreeze]; linarith
      rw [heq_τ.2.2] at hub hlb
      have he1 : Real.exp (-0.87 * (q - τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hq.1])
      exact ⟨by nlinarith, lt_of_le_of_lt hub (mul_neg_of_neg_of_pos hbτ_neg (Real.exp_pos _))⟩
    have hbτ_abs : -bτ τ ≤ Mτ := by
      have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hmτ_le τ ⟨hτ0.le, le_rfl⟩)
      rwa [abs_of_neg hbτ_neg] at h1
    have hs_ub : ∀ q ∈ Icc τ r, sF q ≤ S_F := fun q hq ↦ by
      have hle := exp_shift_upper_of_hasDerivAt (f := fun z ↦ sF z + 21)
        (k := -(0.3 * Mτ + 1)) hq.1
        ((hpop_r.1.add continuousOn_const).mono (Icc_subset_Icc hτ0.le hq.2))
        (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le hq.2⟩).1.add_const 21) fun z hz ↦ by
          have hsz := hs_pos z ⟨hz.1.le, hz.2.le.trans hq.2⟩
          have hbz := hb_bounds z ⟨hz.1.le, hz.2.le.trans hq.2⟩
          rw [popRhsS_uFreeze]; nlinarith
      change sF q + 21 ≤ (sF τ + 21) * Real.exp (-(-(0.3 * Mτ + 1)) * (q - τ)) at hle
      have hsτ_ub : sF τ ≤ Mτ := by
        rw [heq_τ.1]
        exact (le_abs_self _).trans ((le_max_left _ _).trans (hmτ_le τ ⟨hτ0.le, le_rfl⟩))
      have he_le : Real.exp (-(-(0.3 * Mτ + 1)) * (q - τ)) ≤ Real.exp (100 * (0.3 * Mτ + 1)) :=
        Real.exp_le_exp.mpr (by nlinarith [hτ0, hq.2, hr.2])
      dsimp [S_F]; nlinarith [Real.exp_nonneg (-(-(0.3 * Mτ + 1)) * (q - τ))]
    intro t ht
    have hi_ub : iF t ≤ iτ τ * Real.exp (-0.26828 * (t - τ)) := by
      have hle := exp_shift_upper_of_hasDerivAt (k := 0.26828) ht.1
        (hpop_r.2.1.mono (Icc_subset_Icc hτ0.le ht.2))
        (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le ht.2⟩).2.1) fun z hz ↦ by
          have hsz := hs_pos z ⟨hz.1.le, hz.2.le.trans ht.2⟩
          have hbz := (hb_bounds z ⟨hz.1.le, hz.2.le.trans ht.2⟩).2
          rw [popRhsI_uFreeze]; nlinarith
      rwa [heq_τ.2.1] at hle
    have hi_lb : -2 * S_F * Mτ - Mτ ≤ iF t := by
      have hle := exp_shift_lower_of_hasDerivAt (f := fun z ↦ iF z + 2 * S_F * Mτ) (k := 0.26828)
        ht.1 ((hpop_r.2.1.add continuousOn_const).mono (Icc_subset_Icc hτ0.le ht.2))
        (fun z hz ↦ (hd_r z ⟨hz.1, hz.2.trans_le ht.2⟩).2.1.add_const _) fun z hz ↦ by
          have hsz := hs_pos z ⟨hz.1.le, hz.2.le.trans ht.2⟩
          have hsz_ub := hs_ub z ⟨hz.1.le, hz.2.le.trans ht.2⟩
          have hbz := hb_bounds z ⟨hz.1.le, hz.2.le.trans ht.2⟩
          rw [popRhsI_uFreeze]; nlinarith
      change (iF τ + 2 * S_F * Mτ) * Real.exp (-0.26828 * (t - τ)) ≤ iF t + 2 * S_F * Mτ at hle
      have hiτ_lb : -Mτ ≤ iF τ := by
        rw [heq_τ.2.1]
        have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (hmτ_le τ ⟨hτ0.le, le_rfl⟩)
        exact neg_le_of_abs_le h1
      have he1 : Real.exp (-0.26828 * (t - τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      by_cases hsign : 0 ≤ iF τ + 2 * S_F * Mτ
      · nlinarith [Real.exp_nonneg (-0.26828 * (t - τ))]
      · nlinarith
    exact ⟨hs_pos t ht, hs_ub t ht, (hb_bounds t ht).1, (hb_bounds t ht).2, hi_lb, hi_ub⟩
  have hinit_le : max |(520 : ℝ)| (max |(275 : ℝ)| |(250 : ℝ)|) ≤ R_F / 2 := by
    rw [show R_F / 2 = S_F + 2 * S_F * Mτ + Mτ by dsimp [R_F]; ring]
    norm_num; nlinarith
  have hpop100 := (isPopTrajectory_of_clamped_apriori (τ := 100) (by norm_num) le_rfl
    (by dsimp [R_F]; nlinarith) hinit_le hsF_c hiF_c hbF_c hsF_eq hiF_eq hbF_eq ?_).1
  · obtain ⟨xF, hxF, hcF⟩ := lift_pop_to_stateTrajectory (x0 := clinicalInitState) (by norm_num)
      huFreeze hpop100
    refine ⟨uFreeze, huFreeze, xF, hxF, ?_⟩
    have hi_rc := integrableOn_runningCost (w := clinicalWeights) hxF.1 huFreeze
    have hint_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100) :
        IntervalIntegrable (fun t ↦ runningCost clinicalWeights (xF t) (uFreeze t)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hi_rc.mono_set (Icc_subset_Icc ha hb))
    have hsplit : ∫ t in (0 : ℝ)..100, runningCost clinicalWeights (xF t) (uFreeze t) =
        (∫ t in (0 : ℝ)..τ, runningCost clinicalWeights (xF t) (uFreeze t)) +
        ∫ t in τ..100, runningCost clinicalWeights (xF t) (uFreeze t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl hτ0.le (by linarith [hτ.2]))
        (hint_sub hτ0.le (by linarith [hτ.2]) le_rfl)).symm
    have heq_pre := hpre_eq 100 ⟨by norm_num, le_rfl⟩ hpop100
    have heq_1 := eqOn_of_isPopTrajectory (x0 := clinicalInitState) ht3_oo.1.le
      (uncappedBlowUpControl_mem_admissibleControls phase1Time)
      (const_uPhase1_mem_admissible phase1Time) (fun _ hz ↦ uncappedBlowUpControl_of_le hz.2)
      (isPopTrajectory_mono hτ.1 hpopτ) hpop1
    have hposτ := (phase2_positivity hτ.1 hpopτ).2
    have hI_pre : ∫ t in (0 : ℝ)..τ, runningCost clinicalWeights (xF t) (uFreeze t) ≤
        15 * (C1 + 3410) := by
      have hmono := intervalIntegral.integral_mono_on hτ0.le
        (hint_sub le_rfl hτ0.le (by linarith [hτ.2])) intervalIntegrable_const fun t ht ↦
        (show runningCost clinicalWeights (xF t) (uFreeze t) ≤ C1 + 3410 by
          have hcFt := hcF t ⟨ht.1, by linarith [ht.2, hτ.2]⟩
          have hp := heq_pre t ⟨ht.1, le_min (by linarith [ht.2, hτ.2]) ht.2⟩
          rcases le_or_gt t phase1Time with hle | hgt
          · have hp1 := heq_1 t ⟨ht.1, hle⟩
            have hu_t : uFreeze t = uPhase1 := by
              have huf : uFreeze t = uncappedBlowUpControl t := by
                dsimp only [uFreeze]; split_ifs <;> [rfl; linarith [ht.2]]
              exact huf.trans (uncappedBlowUpControl_of_le hle)
            have hib : i1 t + b1 t ≤ C1 := (le_abs_self (i1 t + b1 t)).trans
              ((Real.norm_eq_abs (i1 t + b1 t) ▸ hC1_raw t ⟨ht.1, hle⟩).trans
                (le_max_left C1_raw 0))
            rw [runningCost_apply, hcFt.2.1, hcFt.2.2, hp.2.1, hp.2.2, hp1.2.1, hp1.2.2, hu_t]
            simp [clinicalWeights_def, uPhase1]; linarith
          · obtain ⟨_, _, hi_t, hb_t⟩ := hposτ t ⟨hgt.le, ht.2⟩
            have hu_t : uFreeze t = uPhase2 := by
              have huf : uFreeze t = uncappedBlowUpControl t := by
                dsimp only [uFreeze]; split_ifs <;> [rfl; linarith [ht.2]]
              exact huf.trans (uncappedBlowUpControl_of_gt hgt)
            rw [runningCost_apply, hcFt.2.1, hcFt.2.2, hp.2.1, hp.2.2, hu_t]
            simp [clinicalWeights_def, uPhase2]; linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      nlinarith [hτ0, hτ.2]
    have hpost100 := hpost_bounds 100 ⟨by norm_num, le_rfl⟩ (by linarith [hτ.2]) hpop100
    have hI_post : ∫ t in τ..100, runningCost clinicalWeights (xF t) (uFreeze t) ≤
        -(|M| + 15 * C1 + 55000) := by
      have hiτ_neg : iτ τ < 0 := by
        have hpos_U : 0 < U_target := by dsimp [U_target]; positivity
        linarith
      have hU_exp : iτ τ * Real.exp (-27) < -(|M| + 15 * C1 + 60000) := by
        have hmul := mul_lt_mul_of_pos_right (show iτ τ < -U_target by linarith)
          (Real.exp_pos (-27))
        have hprod : -U_target * Real.exp (-27) =
            -(|M| + 15 * C1 + 60000) - Real.exp (-27) := by
          dsimp [U_target]
          have he0 : Real.exp 27 * Real.exp (-27) = 1 := by rw [← Real.exp_add]; norm_num
          calc -((|M| + 15 * C1 + 60000) * Real.exp 27 + 1) * Real.exp (-27)
            _ = -(|M| + 15 * C1 + 60000) * (Real.exp 27 * Real.exp (-27)) - Real.exp (-27) := by
                ring
            _ = -(|M| + 15 * C1 + 60000) - Real.exp (-27) := by rw [he0, mul_one]
        linarith [Real.exp_pos (-27)]
      have hmono := intervalIntegral.integral_mono_on (by linarith [hτ.2] : τ ≤ 100)
        (hint_sub hτ0.le (by linarith [hτ.2]) le_rfl) intervalIntegrable_const fun t ht ↦
        (show runningCost clinicalWeights (xF t) (uFreeze t) ≤ -(|M| + 15 * C1 + 55000) by
          have hcFt := hcF t ⟨hτ0.le.trans ht.1, ht.2⟩
          obtain ⟨_, _, _, hb_t, _, hi_t⟩ := hpost100 t ht
          have hexp_ge : Real.exp (-27) ≤ Real.exp (-0.26828 * (t - τ)) :=
            Real.exp_le_exp.mpr (by linarith [hτ0, ht.2])
          have hi_ub27 : iF t ≤ iτ τ * Real.exp (-27) :=
            hi_t.trans (mul_le_mul_of_nonpos_left hexp_ge hiτ_neg.le)
          have hctrl_le : clinicalWeights.pWeight *
              ((uFreeze t ctrlD11) ^ 2 + (uFreeze t ctrlD12) ^ 2 + (uFreeze t ctrlD13) ^ 3) +
              clinicalWeights.qWeight *
              ((uFreeze t ctrlD21) ^ 2 + (uFreeze t ctrlD22) ^ 2 + (uFreeze t ctrlD23) ^ 3) +
              clinicalWeights.rWeight * ((uFreeze t ctrlD31) ^ 2 + (uFreeze t ctrlD33) ^ 2) ≤
              3410 := by
            dsimp only [uFreeze]; split_ifs
            · dsimp only [uncappedBlowUpControl]; split_ifs
              · simp [clinicalWeights_def, uPhase1]; norm_num
              · simp [clinicalWeights_def, uPhase2]; norm_num
            · simp [clinicalWeights_def, uFreezeConst]; norm_num
          rw [runningCost_apply, hcFt.2.1, hcFt.2.2]
          linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      nlinarith [abs_nonneg M, hτ.2]
    rw [costFunctional_def, hsplit]
    linarith [neg_abs_le M]
  · intro r hr hpop_r t ht
    rw [show R_F / 2 = S_F + 2 * S_F * Mτ + Mτ by dsimp [R_F]; ring]
    rcases le_or_gt t τ with htle | htgt
    · have hp := hpre_eq r hr hpop_r t ⟨ht.1, le_min ht.2 htle⟩
      rw [hp.1, hp.2.1, hp.2.2]
      exact (hmτ_le t ⟨ht.1, htle⟩).trans (by nlinarith)
    · obtain ⟨hs1_t, hs2_t, hb1_t, hb2_t, hi1_t, hi2_t⟩ :=
        hpost_bounds r hr (htgt.trans_le ht.2) hpop_r t ⟨htgt.le, ht.2⟩
      have hbτ_abs : -bτ τ ≤ Mτ := by
        have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hmτ_le τ ⟨hτ0.le, le_rfl⟩)
        rwa [abs_of_neg hbτ_neg] at h1
      have hi_neg : iF t < 0 := by
        have hiτ_neg : iτ τ < 0 := by
          have : 0 < U_target := by dsimp [U_target]; positivity
          linarith
        exact lt_of_le_of_lt hi2_t (mul_neg_of_neg_of_pos hiτ_neg (Real.exp_pos _))
      rw [abs_of_pos hs1_t, abs_of_neg hi_neg, abs_of_neg hb2_t]
      refine max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))

/-- Under `clinicalParams`, `clinicalWeights`, `clinicalInitState`, `T = 100`, and
`uncappedClinicalMax`, no unconstrained optimal process `IsOptimalProcess` exists. -/
theorem not_exists_isOptimalProcess_clinical_uncapped (xOpt : ℝ → State) (dOpt : ℝ → Control) :
    ¬ IsOptimalProcess clinicalParams clinicalWeights 100 uncappedClinicalMax clinicalInitState
        xOpt dOpt := by
  intro hopt
  obtain ⟨dCtrl, hu, xTraj, hx, hlt⟩ :=
    unbounded_below_costFunctional_clinical_uncapped
      (costFunctional clinicalWeights 100 xOpt dOpt)
  exact hlt.not_ge (hopt.2.2 dCtrl hu xTraj hx)

/-- **Sharp unconstrained counterexample under all standing positivity hypotheses:** there exist
strictly positive parameters `p.HasPosParams`, strictly positive penalty weights `w.HasPos`, a
positive horizon `0 < T`, strictly positive upper dosage limits `∀ k, 0 < dMax k`, and a strictly
positive initial state `∀ j, 0 < x0 j` for which no unconstrained `IsOptimalProcess` exists. -/
theorem exists_posParams_not_exists_isOptimalProcess :
    ∃ (p : LepraParams) (w : CostWeights) (T : ℝ) (dMax : Control) (x0 : State),
      p.HasPosParams ∧ w.HasPos ∧ 0 < T ∧ (∀ k, 0 < dMax k) ∧ (∀ j, 0 < x0 j) ∧
      ∀ xOpt dOpt, ¬ IsOptimalProcess p w T dMax x0 xOpt dOpt := by
  refine ⟨clinicalParams, clinicalWeights, 100, uncappedClinicalMax, clinicalInitState,
    hasPosParams_clinicalParams, hasPos_clinicalWeights, by norm_num, pos_uncappedClinicalMax,
    fun j ↦ ?_, not_exists_isOptimalProcess_clinical_uncapped⟩
  fin_cases j <;> simp [clinicalInitState_def]

/-! ### Zero-control running-cost decay below `min (I(0)) (B(0))` under `table1Params` -/

/-- Under `table1Params`, `clinicalWeights`, `clinicalInitState`, `T = 100`, and zero control `0`,
every nonnegative population trajectory attains a running cost strictly below
`min (clinicalInitState idxI) (clinicalInitState idxB)` on `[0, 100]`. -/
theorem exists_runningCost_lt_min_init_table1 {xTraj : ℝ → State}
    (hx : IsStateTrajectory table1Params 100 clinicalInitState 0 xTraj)
    (hnn : IsNonnegPopTrajectory 100 xTraj) :
    ∃ t ∈ Icc (0 : ℝ) 100,
      runningCost clinicalWeights (xTraj t) 0 <
        min (clinicalInitState idxI) (clinicalInitState idxB) := by
  have hu0 : (0 : ℝ → Control) ∈ admissibleControls 100 uncappedClinicalMax :=
    zero_mem_admissibleControls nonneg_uncappedClinicalMax
  have hpop := isPopTrajectory_of_isStateTrajectory hu0 hx
  have hd := hasDerivAt_of_isPopTrajectory_const_on (a := 0) (b := 100) (u0 := 0) le_rfl
    (by norm_num) le_rfl hu0 (fun _ _ ↦ rfl) hpop
  have hx0 := hx.initial (by norm_num)
  let s : ℝ → ℝ := fun t ↦ xTraj t idxS
  let i : ℝ → ℝ := fun t ↦ xTraj t idxI
  let b : ℝ → ℝ := fun t ↦ xTraj t idxB
  have hs0 : s 0 = 520 := by simp [s, hx0, clinicalInitState_def]
  have hi0 : i 0 = 275 := by simp [i, hx0, clinicalInitState_def]
  have hb0 : b 0 = 250 := by simp [b, hx0, clinicalInitState_def]
  have hi_bound : ∀ t ∈ Icc (0 : ℝ) 50, i t ≤ 1 + 794 * Real.exp (-0.1813 * t) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 100 := Icc_subset_Icc_right (by linarith [ht.2])
    have hsum_c : ContinuousOn (fun r ↦ s r + i r - 1) (Icc 0 t) :=
      ((hpop.1.mono hsub).add (hpop.2.1.mono hsub)).sub continuousOn_const
    have hsum_d : ∀ r ∈ Ioo 0 t,
        HasDerivAt (fun q ↦ s q + i q - 1)
          (popRhsS table1Params (s r) (b r) 0 +
            popRhsI table1Params (s r) (i r) (b r) 0) r := by
      intro r hr
      have hr100 : r ∈ Ioo 0 100 := ⟨hr.1, by linarith [hr.2, ht.2]⟩
      simpa using ((hd r hr100).1.add (hd r hr100).2.1).sub_const 1
    have hle := exp_shift_upper_of_hasDerivAt (k := 0.1813) ht.1 hsum_c hsum_d fun r hr ↦ by
      have hir : 0 ≤ i r := (hnn r ⟨hr.1.le, by linarith [hr.2, ht.2]⟩).2.1
      simp only [popRhsS_def, popRhsI_def, table1Params_def, Pi.zero_apply, zero_mul, sub_zero,
        add_zero]
      linarith
    have hst : 0 ≤ s t := (hnn t ⟨ht.1, by linarith [ht.2]⟩).1
    rw [hs0, hi0, sub_zero] at hle; linarith
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (0.5703 * t) * (b t - 1) - 132 * Real.exp (0.389 * t)
  have hsub50 : Icc (0 : ℝ) 50 ⊆ Icc 0 100 := Icc_subset_Icc_right (by norm_num)
  have hψ_c : ContinuousOn ψ (Icc 0 50) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hpop.2.2.1.mono hsub50).sub continuousOn_const)).sub
      (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hψ_d : ∀ t ∈ Ioo (0 : ℝ) 50,
      HasDerivAt ψ
        (Real.exp (0.5703 * t) *
          (popRhsB table1Params (i t) (b t) 0 + 0.5703 * (b t - 1)) -
          51.348 * Real.exp (0.389 * t)) t := by
    intro t ht
    have ht100 : t ∈ Ioo (0 : ℝ) 100 := ⟨ht.1, by linarith [ht.2]⟩
    have h1 : HasDerivAt (fun r ↦ 0.5703 * r) 0.5703 t := by
      simpa using (hasDerivAt_id t).const_mul (0.5703 : ℝ)
    have h2 : HasDerivAt (fun r ↦ 0.389 * r) 0.389 t := by
      simpa using (hasDerivAt_id t).const_mul (0.389 : ℝ)
    exact ((h1.exp.mul ((hd t ht100).2.2.sub_const 1)).sub (h2.exp.const_mul 132)).congr_deriv
      (by dsimp [i, b]; ring)
  have hψ_le := sub_le_mul_of_hasDerivAt_le (c := 0) (by norm_num : (0 : ℝ) ≤ 50) hψ_c hψ_d
    fun t ht ↦ by
      have hit := hi_bound t ⟨ht.1.le, ht.2.le⟩
      have hexp_split : Real.exp (0.389 * t) = Real.exp (0.5703 * t) * Real.exp (-0.1813 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hinner : popRhsB table1Params (i t) (b t) 0 + 0.5703 * (b t - 1) ≤
          51.348 * Real.exp (-0.1813 * t) := by
        simp only [popRhsB_def, table1Params_def, Pi.zero_apply]
        linarith [Real.exp_nonneg (-0.1813 * t)]
      have hmul := mul_le_mul_of_nonneg_left hinner (Real.exp_nonneg (0.5703 * t))
      rw [← mul_assoc, mul_comm (Real.exp (0.5703 * t)) 51.348, mul_assoc, ← hexp_split] at hmul
      linarith
  have hψ50 : ψ 50 ≤ 117 := by
    have hψ0 : ψ 0 = 117 := by simp [ψ, hb0]; norm_num
    linarith
  have hb50_lt : b 50 < 120 := by
    have hmul := mul_le_mul_of_nonneg_left hψ50 (Real.exp_nonneg (-0.5703 * 50))
    have hsim : Real.exp (-0.5703 * 50) * ψ 50 = (b 50 - 1) - 132 * Real.exp (-9.065) := by
      have he_zero : Real.exp (-0.5703 * 50) * Real.exp (0.5703 * 50) = 1 := by
        rw [← Real.exp_add]; norm_num
      have he_sum : Real.exp (-0.5703 * 50) * Real.exp (0.389 * 50) = Real.exp (-9.065) := by
        rw [← Real.exp_add]; congr 1; norm_num
      calc Real.exp (-0.5703 * 50) * ψ 50
        _ = (Real.exp (-0.5703 * 50) * Real.exp (0.5703 * 50)) * (b 50 - 1) -
            132 * (Real.exp (-0.5703 * 50) * Real.exp (0.389 * 50)) := by dsimp [ψ]; ring
        _ = (b 50 - 1) - 132 * Real.exp (-9.065) := by rw [he_zero, he_sum, one_mul]
    rw [hsim] at hmul
    have he1 : Real.exp (-9.065) < 1 / 1000 :=
      (Real.exp_le_exp.mpr (by norm_num : (-9.065 : ℝ) ≤ -9)).trans_lt exp_neg_nine_lt
    have he2 : Real.exp (-0.5703 * 50) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hmul2 : Real.exp (-0.5703 * 50) * 117 ≤ 117 := by nlinarith
    linarith
  have hi50_lt : i 50 < 2 := by
    have h1 := hi_bound 50 ⟨by norm_num, le_rfl⟩
    have he1 : Real.exp (-0.1813 * 50) < 1 / 1000 :=
      (Real.exp_le_exp.mpr (by norm_num : (-0.1813 * 50 : ℝ) ≤ -9)).trans_lt exp_neg_nine_lt
    linarith
  refine ⟨50, ⟨by norm_num, by norm_num⟩, ?_⟩
  dsimp only [i, b] at hi50_lt hb50_lt
  have hmin : min (clinicalInitState idxI) (clinicalInitState idxB) = 250 := by
    simp [clinicalInitState_def]; norm_num
  rw [hmin, runningCost_apply]
  simp only [Pi.zero_apply]
  norm_num
  linarith

/-- Unconditional existence of the zero-control trajectory under `table1Params` from
`clinicalInitState` on `[0, 100]` whose running cost drops strictly below
`min (I(0)) (B(0))`. -/
theorem exists_stateTrajectory_zero_table1_runningCost_lt_min_init :
    ∃ xTraj : ℝ → State,
      IsStateTrajectory table1Params 100 clinicalInitState 0 xTraj ∧
      IsNonnegPopTrajectory 100 xTraj ∧
      ∃ t ∈ Icc (0 : ℝ) 100,
        runningCost clinicalWeights (xTraj t) 0 <
          min (clinicalInitState idxI) (clinicalInitState idxB) := by
  obtain ⟨xTraj, hx, hnn, _⟩ := existsUnique_stateTrajectory
    hasPosParams_table1Params.hasNonnegRates (by norm_num : (0 : ℝ) ≤ 100)
    (fun _ ↦ le_rfl) (by simp [table1Params_def]; norm_num)
    ⟨(pos_clinicalInitState idxS).le, (pos_clinicalInitState idxI).le,
      (pos_clinicalInitState idxB).le⟩
    (zero_mem_admissibleControls (fun _ ↦ le_rfl))
  exact ⟨xTraj, hx, hnn, exists_runningCost_lt_min_init_table1 hx hnn⟩

end Papers.arxiv_2306_01427
