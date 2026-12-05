module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Meggendorfer, "Correct Approximation
   of Stationary Distributions", arXiv:2301.08137 (v1), https://arxiv.org/abs/2301.08137v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08137.StationaryDecomposition

/-!
# BSCC Reachability Approximation and Guided Sampling

This module formalizes Section 3.2 (`3_mean_payoff.tex`, lines 110–189) of Tobias Meggendorfer,
*Correct Approximation of Stationary Distributions* (`arXiv:2301.08137v1`), under standard Lean
axioms: stationary-distribution bounds from BSCC stationary and reachability bounds, Algorithm 2
(`alg:approx_reach`), generalized correctness and monotone tightening (Theorem 2), convergence
under fair infinite sampling, and a three-state non-vacuity witness on `Fin 3`.

## Main declarations

* `Papers.arxiv_2301_08137.stationaryDist_bounds_of_bscc_and_reach`: stationary enclosure.
* `Papers.arxiv_2301_08137.approxReachInitLower`, `approxReachInitUpper`,
  `approxReachBackprop`, `approxReachStep`, `approxReachRun`: Algorithm 2 (`alg:approx_reach`).
* `Papers.arxiv_2301_08137.approxReach_correct`, `approxReach_correct_single_bscc`,
  `approxReachRun_monotone_lower`, `approxReachRun_antitone_upper`: soundness and monotonicity.
* `Papers.arxiv_2301_08137.reachValueIter_le_approxReachRun`, `tendsto_approxReachRun`:
  lower value-iteration sandwich and convergence under fair sampling.
* `Papers.arxiv_2301_08137.threeStateKernel`, `bsccs_threeStateKernel`,
  `tendsto_approxReachRun_threeStateKernel`: three-state non-vacuity witness on `Fin 3`.

## Source correspondence & errata

* `3_mean_payoff.tex` lines 110–189 (`alg:approx_reach`, Theorem 2).
* Lines 157–158 (`arXiv:2301.08137v1`) write `u^{R'}_n`, `l^{R'}_n`, and `l^{\reach R}_n` for
  the post-backpropagation bounds `u'^{\reach R'}_n`, `l'^{\reach R'}_n`, and `l'^{\reach R}_n`.
* Line 176 (`arXiv:2301.08137v1`) writes `with Bsccs(M) = {S}` in Theorem 2 although
  `alg:approx_reach` applies to arbitrary finite MCs (`approxReach_correct`);
  `approxReach_correct_single_bscc` states the single-BSCC specialization.
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Combined BSCC & Reachability Stationary Bounds -/

section CombinedBounds

/-- Combining sound bounds `[lR, uR]` on each BSCC's stationary distribution and
`[lReach, uReach]` on its reachability probability yields sound bounds on `stationaryDist`. -/
theorem stationaryDist_bounds_of_bscc_and_reach {S : Type*} [MeasurableSpace S] [Fintype S]
    [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] (s₀ s : S)
    (lR uR lReach uReach : Finset S → S → ℝ) (hlR_nonneg : ∀ R ∈ bsccs κ, 0 ≤ lR R s)
    (hlR : ∀ (R : Finset S) (hR : R ∈ bsccs κ),
      lR R s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s)
    (huR : ∀ (R : Finset S) (hR : R ∈ bsccs κ),
      bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ uR R s)
    (hlReach_nonneg : ∀ R ∈ bsccs κ, 0 ≤ lReach R s₀)
    (hlReach : ∀ R ∈ bsccs κ, lReach R s₀ ≤ reachProb κ (R : Set S) s₀)
    (huReach : ∀ R ∈ bsccs κ, reachProb κ (R : Set S) s₀ ≤ uReach R s₀) :
    ∑ R ∈ (bsccs κ).attach, lReach R.1 s₀ * lR R.1 s ≤ stationaryDist κ s₀ s ∧
      stationaryDist κ s₀ s ≤ ∑ R ∈ (bsccs κ).attach, uReach R.1 s₀ * uR R.1 s := by
  rw [stationaryDist_eq_sum_bsccs κ s₀ s]
  refine ⟨Finset.sum_le_sum fun R _ ↦ ?_, Finset.sum_le_sum fun R _ ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (hlReach R.1 R.2) (hlR_nonneg R.1 R.2)).trans
      (mul_le_mul_of_nonneg_left (hlR R.1 R.2) (reachProb_nonneg κ (R.1 : Set S) s₀))
  · have hbscc : 0 ≤ bsccStationary κ ((mem_bsccs_iff κ R.1).mp R.2) s :=
      (isProbDist_bsccStationary κ ((mem_bsccs_iff κ R.1).mp R.2)).nonneg s
    have hu_nn : 0 ≤ uReach R.1 s₀ :=
      (hlReach_nonneg R.1 R.2).trans ((hlReach R.1 R.2).trans (huReach R.1 R.2))
    exact (mul_le_mul_of_nonneg_right (huReach R.1 R.2) hbscc).trans
      (mul_le_mul_of_nonneg_left (huR R.1 R.2) hu_nn)

end CombinedBounds

/-! ### 2. Algorithm 2 (`alg:approx_reach`): Definitions and API -/

section ApproxReachDefs
variable {S : Type*} [MeasurableSpace S]

/-- Initial lower reachability bound for `R`: `1` on `R` and `0` elsewhere. -/
noncomputable def approxReachInitLower (_κ : Kernel S S) (R : Finset S) (s : S) : ℝ := by
  classical exact if s ∈ R then 1 else 0

theorem approxReachInitLower_def (κ : Kernel S S) (R : Finset S) (s : S) [Decidable (s ∈ R)] :
    approxReachInitLower κ R s = if s ∈ R then 1 else 0 := by
  unfold approxReachInitLower; congr

@[simp, grind =] theorem approxReachInitLower_of_mem (κ : Kernel S S) {R : Finset S} {s : S}
    (hs : s ∈ R) : approxReachInitLower κ R s = 1 := by
  classical rw [approxReachInitLower_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

@[simp, grind =] theorem approxReachInitLower_of_notMem (κ : Kernel S S) {R : Finset S} {s : S}
    (hs : s ∉ R) : approxReachInitLower κ R s = 0 := by
  classical rw [approxReachInitLower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]

theorem approxReachInitLower_nonneg (κ : Kernel S S) (R : Finset S) (s : S) :
    0 ≤ approxReachInitLower κ R s := by by_cases hs : s ∈ R <;> simp [hs]

theorem approxReachInitLower_le_one (κ : Kernel S S) (R : Finset S) (s : S) :
    approxReachInitLower κ R s ≤ 1 := by by_cases hs : s ∈ R <;> simp [hs]

theorem approxReachInitLower_le_reachProb [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (R : Finset S) (s : S) :
    approxReachInitLower κ R s ≤ reachProb κ (R : Set S) s := by
  by_cases hs : s ∈ R
  · rw [approxReachInitLower_of_mem κ hs, reachProb_of_mem κ (Finset.mem_coe.mpr hs)]
  · rw [approxReachInitLower_of_notMem κ hs]; exact reachProb_nonneg κ (R : Set S) s

variable [Fintype S]

/-- Initial upper reachability bound for `R`: `1` on `R`, `0` on `B \ R` where
`B = ⋃ R' ∈ bsccs κ, R'`, and `1` on `S \ B`. -/
noncomputable def approxReachInitUpper (κ : Kernel S S) (R : Finset S) (s : S) : ℝ := by
  classical
  exact if s ∈ R then 1 else if ∃ R' ∈ bsccs κ, R' ≠ R ∧ s ∈ R' then 0 else 1

theorem approxReachInitUpper_def (κ : Kernel S S) (R : Finset S) (s : S) [Decidable (s ∈ R)]
    [Decidable (∃ R' ∈ bsccs κ, R' ≠ R ∧ s ∈ R')] :
    approxReachInitUpper κ R s =
      if s ∈ R then 1 else if ∃ R' ∈ bsccs κ, R' ≠ R ∧ s ∈ R' then 0 else 1 := by
  unfold approxReachInitUpper; congr

@[simp, grind =] theorem approxReachInitUpper_of_mem (κ : Kernel S S) {R : Finset S} {s : S}
    (hs : s ∈ R) : approxReachInitUpper κ R s = 1 := by
  classical rw [approxReachInitUpper_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

@[grind =] theorem approxReachInitUpper_of_mem_other (κ : Kernel S S) {R : Finset S}
    {s : S} (hs : s ∉ R) (hother : ∃ R' ∈ bsccs κ, R' ≠ R ∧ s ∈ R') :
    approxReachInitUpper κ R s = 0 := by
  classical
  rw [approxReachInitUpper_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs,
    ite_eq_left_iff.mpr fun h ↦ absurd hother h]

@[grind =] theorem approxReachInitUpper_of_notMem_other (κ : Kernel S S) {R : Finset S}
    {s : S} (hs : s ∉ R) (hother : ¬ ∃ R' ∈ bsccs κ, R' ≠ R ∧ s ∈ R') :
    approxReachInitUpper κ R s = 1 := by
  classical
  rw [approxReachInitUpper_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs,
    ite_eq_right_iff.mpr fun h ↦ absurd h hother]

theorem approxReachInitUpper_nonneg (κ : Kernel S S) (R : Finset S) (s : S) :
    0 ≤ approxReachInitUpper κ R s := by
  classical rw [approxReachInitUpper_def]; split_ifs <;> norm_num

theorem approxReachInitUpper_le_one (κ : Kernel S S) (R : Finset S) (s : S) :
    approxReachInitUpper κ R s ≤ 1 := by
  classical rw [approxReachInitUpper_def]; split_ifs <;> norm_num

theorem reachProb_le_approxReachInitUpper [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    reachProb κ (R : Set S) s ≤ approxReachInitUpper κ R s := by
  by_cases hs : s ∈ R
  · rw [approxReachInitUpper_of_mem κ hs]; exact reachProb_le_one κ (R : Set S) s
  · by_cases hother : ∃ R' ∈ bsccs κ, R' ≠ R ∧ s ∈ R'
    · obtain ⟨R', hR', hne, hsR'⟩ := hother
      rw [approxReachInitUpper_of_mem_other κ hs ⟨R', hR', hne, hsR'⟩,
        reachProb_bscc_eq_zero_of_mem_other κ ((mem_bsccs_iff κ R').mp hR')
          ((mem_bsccs_iff κ R).mp hR) (fun h ↦ hne (Finset.coe_inj.mp h)) hsR']
    · rw [approxReachInitUpper_of_notMem_other κ hs hother]
      exact reachProb_le_one κ (R : Set S) s

theorem approxReachInitLower_le_expectedStep [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    approxReachInitLower κ R s ≤ expectedStep κ s (approxReachInitLower κ R) := by
  by_cases hs : s ∈ R
  · have hclosed := ((isBSCC_iff κ (R : Set S)).mp ((mem_bsccs_iff κ R).mp hR)).2
    rw [approxReachInitLower_of_mem κ hs, expectedStep_apply]
    have hterm (y : S) : transProb κ s y * approxReachInitLower κ R y = transProb κ s y := by
      by_cases hy : y ∈ R
      · rw [approxReachInitLower_of_mem κ hy, mul_one]
      · have h0 : κ s {y} = 0 := nonpos_iff_eq_zero.mp ((measure_mono
          (Set.singleton_subset_iff.mpr (Finset.mem_coe.not.mpr hy))).trans_eq
          ((Kernel.isClosedSet_def κ (R : Set S)).mp hclosed s hs))
        simp [transProb_apply, Measure.real_def, h0]
    simp_rw [hterm]; exact (sum_transProb_eq_one κ s).ge
  · rw [approxReachInitLower_of_notMem κ hs, expectedStep_apply]
    exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (transProb_nonneg κ s y) (approxReachInitLower_nonneg κ R y)

theorem expectedStep_approxReachInitUpper_le [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    expectedStep κ s (approxReachInitUpper κ R) ≤ approxReachInitUpper κ R s := by
  by_cases hs : s ∈ R
  · rw [approxReachInitUpper_of_mem κ hs]
    exact (expectedStep_mono κ s (approxReachInitUpper_le_one κ R)).trans_eq
      (expectedStep_const κ s 1)
  · by_cases hother : ∃ R' ∈ bsccs κ, R' ≠ R ∧ s ∈ R'
    · obtain ⟨R', hR', hne, hsR'⟩ := hother
      have hclosed := ((isBSCC_iff κ (R' : Set S)).mp ((mem_bsccs_iff κ R').mp hR')).2
      rw [approxReachInitUpper_of_mem_other κ hs ⟨R', hR', hne, hsR'⟩, expectedStep_apply]
      have hterm (y : S) : transProb κ s y * approxReachInitUpper κ R y = 0 := by
        by_cases hy : y ∈ R'
        · have hyR := Set.disjoint_left.mp (bsccs_pairwiseDisjoint κ hR' hR hne) hy
          rw [approxReachInitUpper_of_mem_other κ hyR ⟨R', hR', hne, hy⟩, mul_zero]
        · have h0 : κ s {y} = 0 := nonpos_iff_eq_zero.mp ((measure_mono
            (Set.singleton_subset_iff.mpr (Finset.mem_coe.not.mpr hy))).trans_eq
            ((Kernel.isClosedSet_def κ (R' : Set S)).mp hclosed s hsR'))
          simp [transProb_apply, Measure.real_def, h0]
      exact (Finset.sum_eq_zero fun y _ ↦ hterm y).le
    · rw [approxReachInitUpper_of_notMem_other κ hs hother]
      exact (expectedStep_mono κ s (approxReachInitUpper_le_one κ R)).trans_eq
        (expectedStep_const κ s 1)

/-- Bellman back-propagation update on `selUpdate × sampled` pairs. -/
noncomputable def approxReachBackprop (κ : Kernel S S) (sampled : Finset S)
    (selUpdate : Finset (Finset S)) (b : Finset S → S → ℝ) (R : Finset S) (s : S) : ℝ := by
  classical exact if R ∈ selUpdate ∧ s ∈ sampled then expectedStep κ s (b R) else b R s

theorem approxReachBackprop_def (κ : Kernel S S) (sampled : Finset S)
    (selUpdate : Finset (Finset S)) (b : Finset S → S → ℝ) (R : Finset S) (s : S)
    [Decidable (R ∈ selUpdate ∧ s ∈ sampled)] :
    approxReachBackprop κ sampled selUpdate b R s =
      if R ∈ selUpdate ∧ s ∈ sampled then expectedStep κ s (b R) else b R s := by
  unfold approxReachBackprop; congr

@[simp, grind =] theorem approxReachBackprop_of_mem (κ : Kernel S S) {sampled : Finset S}
    {selUpdate : Finset (Finset S)} (b : Finset S → S → ℝ) {R : Finset S} {s : S}
    (hR : R ∈ selUpdate) (hs : s ∈ sampled) :
    approxReachBackprop κ sampled selUpdate b R s = expectedStep κ s (b R) := by
  classical rw [approxReachBackprop_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hR, hs⟩ h]

@[simp, grind =] theorem approxReachBackprop_of_notMem (κ : Kernel S S) {sampled : Finset S}
    {selUpdate : Finset (Finset S)} (b : Finset S → S → ℝ) {R : Finset S} {s : S}
    (hnot : ¬ (R ∈ selUpdate ∧ s ∈ sampled)) :
    approxReachBackprop κ sampled selUpdate b R s = b R s := by
  classical rw [approxReachBackprop_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Single step of Algorithm 2 (`alg:approx_reach`): Bellman back-propagation followed by
optional BSCC-sum tightening when `tighten = true`. -/
noncomputable def approxReachStep (κ : Kernel S S) (sampled : Finset S)
    (selUpdate : Finset (Finset S)) (tighten : Bool)
    (lu : (Finset S → S → ℝ) × (Finset S → S → ℝ)) :
    (Finset S → S → ℝ) × (Finset S → S → ℝ) := by
  classical
  let l' := approxReachBackprop κ sampled selUpdate lu.1
  let u' := approxReachBackprop κ sampled selUpdate lu.2
  exact if tighten then
    ( fun R s ↦ if R ∈ bsccs κ then
        max (l' R s) (1 - ∑ R' ∈ (bsccs κ).erase R, u' R' s) else l' R s,
      fun R s ↦ if R ∈ bsccs κ then
        min (u' R s) (1 - ∑ R' ∈ (bsccs κ).erase R, l' R' s) else u' R s )
  else (l', u')

@[simp, grind =] theorem approxReachStep_false (κ : Kernel S S) (sampled : Finset S)
    (selUpdate : Finset (Finset S)) (lu : (Finset S → S → ℝ) × (Finset S → S → ℝ)) :
    approxReachStep κ sampled selUpdate false lu =
      (approxReachBackprop κ sampled selUpdate lu.1,
       approxReachBackprop κ sampled selUpdate lu.2) := by
  unfold approxReachStep; simp

theorem approxReachStep_true_fst_of_mem (κ : Kernel S S) [DecidableEq S]
    (sampled : Finset S) (selUpdate : Finset (Finset S))
    (lu : (Finset S → S → ℝ) × (Finset S → S → ℝ)) {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    (approxReachStep κ sampled selUpdate true lu).1 R s =
      max (approxReachBackprop κ sampled selUpdate lu.1 R s)
        (1 - ∑ R' ∈ (bsccs κ).erase R, approxReachBackprop κ sampled selUpdate lu.2 R' s) := by
  classical
  unfold approxReachStep; dsimp; split_ifs; congr 1; congr 1
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

theorem approxReachStep_true_snd_of_mem (κ : Kernel S S) [DecidableEq S]
    (sampled : Finset S) (selUpdate : Finset (Finset S))
    (lu : (Finset S → S → ℝ) × (Finset S → S → ℝ)) {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    (approxReachStep κ sampled selUpdate true lu).2 R s =
      min (approxReachBackprop κ sampled selUpdate lu.2 R s)
        (1 - ∑ R' ∈ (bsccs κ).erase R, approxReachBackprop κ sampled selUpdate lu.1 R' s) := by
  classical
  unfold approxReachStep; dsimp; split_ifs; congr 1; congr 1
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

theorem approxReachStep_backprop_le_fst (κ : Kernel S S) (sampled : Finset S)
    (selUpdate : Finset (Finset S)) (tighten : Bool)
    (lu : (Finset S → S → ℝ) × (Finset S → S → ℝ)) (R : Finset S) (s : S) :
    approxReachBackprop κ sampled selUpdate lu.1 R s ≤
      (approxReachStep κ sampled selUpdate tighten lu).1 R s := by
  classical
  cases tighten
  · rw [approxReachStep_false]
  · by_cases hR : R ∈ bsccs κ
    · rw [approxReachStep_true_fst_of_mem κ sampled selUpdate lu hR s]; exact le_max_left _ _
    · unfold approxReachStep; dsimp; split_ifs; rfl

theorem approxReachStep_snd_le_backprop (κ : Kernel S S) (sampled : Finset S)
    (selUpdate : Finset (Finset S)) (tighten : Bool)
    (lu : (Finset S → S → ℝ) × (Finset S → S → ℝ)) (R : Finset S) (s : S) :
    (approxReachStep κ sampled selUpdate tighten lu).2 R s ≤
      approxReachBackprop κ sampled selUpdate lu.2 R s := by
  classical
  cases tighten
  · rw [approxReachStep_false]
  · by_cases hR : R ∈ bsccs κ
    · rw [approxReachStep_true_snd_of_mem κ sampled selUpdate lu hR s]; exact min_le_left _ _
    · unfold approxReachStep; dsimp; split_ifs; rfl

/-- Iterated run of Algorithm 2 (`alg:approx_reach`). -/
noncomputable def approxReachRun (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool) :
    ℕ → (Finset S → S → ℝ) × (Finset S → S → ℝ)
  | 0 => (approxReachInitLower κ, approxReachInitUpper κ)
  | n + 1 => approxReachStep κ (P_seq n) (sel_seq n) tighten
      (approxReachRun κ P_seq sel_seq tighten n)

@[simp, grind =] theorem approxReachRun_zero (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool) :
    approxReachRun κ P_seq sel_seq tighten 0 =
      (approxReachInitLower κ, approxReachInitUpper κ) := by rfl

@[simp, grind =] theorem approxReachRun_succ (κ : Kernel S S) (P_seq : ℕ → Finset S)
    (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool) (n : ℕ) :
    approxReachRun κ P_seq sel_seq tighten (n + 1) =
      approxReachStep κ (P_seq n) (sel_seq n) tighten
        (approxReachRun κ P_seq sel_seq tighten n) := by rfl

end ApproxReachDefs

/-! ### 3. Correctness and Monotonicity (Theorem 2 Generalized) -/

section CorrectnessAndMonotonicity
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

private theorem approxReachBackprop_lower_correct (κ : Kernel S S) [IsMarkovKernel κ]
    (sampled : Finset S) (selUpdate : Finset (Finset S)) (b : Finset S → S → ℝ)
    (hb0 : ∀ R ∈ bsccs κ, ∀ s : S, 0 ≤ b R s)
    (hble : ∀ R ∈ bsccs κ, ∀ s : S, b R s ≤ reachProb κ (R : Set S) s)
    {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    0 ≤ approxReachBackprop κ sampled selUpdate b R s ∧
      approxReachBackprop κ sampled selUpdate b R s ≤ reachProb κ (R : Set S) s := by
  by_cases hmem : R ∈ selUpdate ∧ s ∈ sampled
  · have hclosed := ((isBSCC_iff κ (R : Set S)).mp ((mem_bsccs_iff κ R).mp hR)).2
    rw [approxReachBackprop_of_mem κ b hmem.1 hmem.2]
    refine ⟨?_, (reachProb_eq_expectedStep_of_isClosedSet hclosed s).symm ▸
      expectedStep_mono κ s (hble R hR)⟩
    rw [expectedStep_apply]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (transProb_nonneg κ s y) (hb0 R hR y)
  · rw [approxReachBackprop_of_notMem κ b hmem]; exact ⟨hb0 R hR s, hble R hR s⟩

private theorem approxReachBackprop_upper_correct (κ : Kernel S S) [IsMarkovKernel κ]
    (sampled : Finset S) (selUpdate : Finset (Finset S)) (b : Finset S → S → ℝ)
    (hbge : ∀ R ∈ bsccs κ, ∀ s : S, reachProb κ (R : Set S) s ≤ b R s)
    (hb1 : ∀ R ∈ bsccs κ, ∀ s : S, b R s ≤ 1)
    {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    reachProb κ (R : Set S) s ≤ approxReachBackprop κ sampled selUpdate b R s ∧
      approxReachBackprop κ sampled selUpdate b R s ≤ 1 := by
  by_cases hmem : R ∈ selUpdate ∧ s ∈ sampled
  · have hclosed := ((isBSCC_iff κ (R : Set S)).mp ((mem_bsccs_iff κ R).mp hR)).2
    rw [approxReachBackprop_of_mem κ b hmem.1 hmem.2]
    exact ⟨(reachProb_eq_expectedStep_of_isClosedSet hclosed s).symm ▸
        expectedStep_mono κ s (hbge R hR),
      (expectedStep_mono κ s (hb1 R hR)).trans_eq (expectedStep_const κ s 1)⟩
  · rw [approxReachBackprop_of_notMem κ b hmem]; exact ⟨hbge R hR s, hb1 R hR s⟩

/-- A single `approxReachStep` preserves `[0, 1]` enclosure of `reachProb` for all
`R ∈ bsccs κ`, with or without BSCC-sum tightening. -/
theorem approxReachStep_correct (κ : Kernel S S) [IsMarkovKernel κ] (sampled : Finset S)
    (selUpdate : Finset (Finset S)) (tighten : Bool)
    (lu : (Finset S → S → ℝ) × (Finset S → S → ℝ))
    (hinv : ∀ R ∈ bsccs κ, ∀ s : S,
      0 ≤ lu.1 R s ∧ lu.1 R s ≤ reachProb κ (R : Set S) s ∧
        reachProb κ (R : Set S) s ≤ lu.2 R s ∧ lu.2 R s ≤ 1)
    {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    0 ≤ (approxReachStep κ sampled selUpdate tighten lu).1 R s ∧
    (approxReachStep κ sampled selUpdate tighten lu).1 R s ≤ reachProb κ (R : Set S) s ∧
    reachProb κ (R : Set S) s ≤ (approxReachStep κ sampled selUpdate tighten lu).2 R s ∧
    (approxReachStep κ sampled selUpdate tighten lu).2 R s ≤ 1 := by
  classical
  have hl' (R' : Finset S) (hR' : R' ∈ bsccs κ) (x : S) := approxReachBackprop_lower_correct
    κ sampled selUpdate lu.1 (fun _ hA y ↦ (hinv _ hA y).1)
    (fun _ hA y ↦ (hinv _ hA y).2.1) hR' x
  have hu' (R' : Finset S) (hR' : R' ∈ bsccs κ) (x : S) := approxReachBackprop_upper_correct
    κ sampled selUpdate lu.2 (fun _ hA y ↦ (hinv _ hA y).2.2.1)
    (fun _ hA y ↦ (hinv _ hA y).2.2.2) hR' x
  cases tighten
  · rw [approxReachStep_false]
    exact ⟨(hl' R hR s).1, (hl' R hR s).2, (hu' R hR s).1, (hu' R hR s).2⟩
  · rw [approxReachStep_true_fst_of_mem κ sampled selUpdate lu hR s,
      approxReachStep_true_snd_of_mem κ sampled selUpdate lu hR s]
    have hsum1 : reachProb κ (R : Set S) s +
        ∑ R' ∈ (bsccs κ).erase R, reachProb κ (R' : Set S) s = 1 :=
      (Finset.add_sum_erase (bsccs κ) (fun R' ↦ reachProb κ (R' : Set S) s) hR).trans
        (sum_bsccs_reachProb_eq_one κ s)
    refine ⟨le_max_of_le_left (hl' R hR s).1, max_le (hl' R hR s).2 ?_,
      le_min (hu' R hR s).1 ?_, min_le_of_left_le (hu' R hR s).2⟩
    · have hle : ∑ R' ∈ (bsccs κ).erase R, reachProb κ (R' : Set S) s ≤
          ∑ R' ∈ (bsccs κ).erase R, approxReachBackprop κ sampled selUpdate lu.2 R' s :=
        Finset.sum_le_sum fun R' hR' ↦ (hu' R' (Finset.mem_of_mem_erase hR') s).1
      linarith
    · have hle : ∑ R' ∈ (bsccs κ).erase R, approxReachBackprop κ sampled selUpdate lu.1 R' s ≤
          ∑ R' ∈ (bsccs κ).erase R, reachProb κ (R' : Set S) s :=
        Finset.sum_le_sum fun R' hR' ↦ (hl' R' (Finset.mem_of_mem_erase hR') s).2
      linarith

/-- Generalized correctness for arbitrary finite Markov chains: every iterate of Algorithm 2
encloses `reachProb κ R s` within `[0, 1]` for all `R ∈ bsccs κ` and `s : S`. -/
theorem approxReach_correct (κ : Kernel S S) [IsMarkovKernel κ] (P_seq : ℕ → Finset S)
    (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool) (n : ℕ)
    {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    0 ≤ (approxReachRun κ P_seq sel_seq tighten n).1 R s ∧
    (approxReachRun κ P_seq sel_seq tighten n).1 R s ≤ reachProb κ (R : Set S) s ∧
    reachProb κ (R : Set S) s ≤ (approxReachRun κ P_seq sel_seq tighten n).2 R s ∧
    (approxReachRun κ P_seq sel_seq tighten n).2 R s ≤ 1 := by
  induction n generalizing R s with
  | zero =>
    rw [approxReachRun_zero]
    exact ⟨approxReachInitLower_nonneg κ R s, approxReachInitLower_le_reachProb κ R s,
      reachProb_le_approxReachInitUpper κ hR s, approxReachInitUpper_le_one κ R s⟩
  | succ n ih =>
    rw [approxReachRun_succ]
    exact approxReachStep_correct κ (P_seq n) (sel_seq n) tighten _ (fun _ hR' s' ↦ ih hR' s')
      hR s

/-- Single-BSCC specialization when `bsccs κ = {Finset.univ}`. -/
theorem approxReach_correct_single_bscc (κ : Kernel S S) [IsMarkovKernel κ]
    (hbscc : bsccs κ = {Finset.univ}) (P_seq : ℕ → Finset S) (sel_seq : ℕ → Finset (Finset S))
    (tighten : Bool) (n : ℕ) (s : S) :
    0 ≤ (approxReachRun κ P_seq sel_seq tighten n).1 Finset.univ s ∧
    (approxReachRun κ P_seq sel_seq tighten n).1 Finset.univ s ≤
      reachProb κ ((Finset.univ : Finset S) : Set S) s ∧
    reachProb κ ((Finset.univ : Finset S) : Set S) s ≤
      (approxReachRun κ P_seq sel_seq tighten n).2 Finset.univ s ∧
    (approxReachRun κ P_seq sel_seq tighten n).2 Finset.univ s ≤ 1 :=
  approxReach_correct κ P_seq sel_seq tighten n (hbscc ▸ Finset.mem_singleton_self _) s

/-- Stationary distribution enclosure from `approxReachRun` at step `n`. -/
theorem stationaryDist_bounds_of_approxReachRun (κ : Kernel S S) [IsMarkovKernel κ] (s₀ s : S)
    (lR uR : Finset S → S → ℝ) (hlR_nonneg : ∀ R ∈ bsccs κ, 0 ≤ lR R s)
    (hlR : ∀ (R : Finset S) (hR : R ∈ bsccs κ),
      lR R s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s)
    (huR : ∀ (R : Finset S) (hR : R ∈ bsccs κ),
      bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ uR R s)
    (P_seq : ℕ → Finset S) (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool) (n : ℕ) :
    ∑ R ∈ (bsccs κ).attach, (approxReachRun κ P_seq sel_seq tighten n).1 R.1 s₀ * lR R.1 s ≤
      stationaryDist κ s₀ s ∧
    stationaryDist κ s₀ s ≤
      ∑ R ∈ (bsccs κ).attach, (approxReachRun κ P_seq sel_seq tighten n).2 R.1 s₀ * uR R.1 s :=
  stationaryDist_bounds_of_bscc_and_reach κ s₀ s lR uR _ _ hlR_nonneg hlR huR
    (fun _ hR ↦ (approxReach_correct κ P_seq sel_seq tighten n hR s₀).1)
    (fun _ hR ↦ (approxReach_correct κ P_seq sel_seq tighten n hR s₀).2.1)
    (fun _ hR ↦ (approxReach_correct κ P_seq sel_seq tighten n hR s₀).2.2.1)

private theorem expectedStep_one_sub_sum (κ : Kernel S S) [IsMarkovKernel κ]
    (s : S) (A : Finset (Finset S)) (f : Finset S → S → ℝ) :
    1 - ∑ R' ∈ A, expectedStep κ s (f R') =
      expectedStep κ s (fun y ↦ 1 - ∑ R' ∈ A, f R' y) := by
  simp only [expectedStep_apply]
  rw [Finset.sum_comm (s := A) (t := Finset.univ)]
  conv_lhs => rw [(sum_transProb_eq_one κ s).symm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum]; ring

/-- Single-step monotonicity and invariant preservation for subharmonic lower bounds
`l ≤ expectedStep l` and superharmonic upper bounds `expectedStep u ≤ u`. -/
theorem approxReachStep_mono_and_preserves (κ : Kernel S S) [IsMarkovKernel κ]
    (sampled : Finset S) (selUpdate : Finset (Finset S)) (tighten : Bool)
    (lu : (Finset S → S → ℝ) × (Finset S → S → ℝ))
    (hl_sub : ∀ R ∈ bsccs κ, ∀ s : S, lu.1 R s ≤ expectedStep κ s (lu.1 R))
    (hu_sup : ∀ R ∈ bsccs κ, ∀ s : S, expectedStep κ s (lu.2 R) ≤ lu.2 R s) :
    (∀ R ∈ bsccs κ, ∀ s : S,
      lu.1 R s ≤ (approxReachStep κ sampled selUpdate tighten lu).1 R s ∧
      (approxReachStep κ sampled selUpdate tighten lu).2 R s ≤ lu.2 R s) ∧
    (∀ R ∈ bsccs κ, ∀ s : S,
      (approxReachStep κ sampled selUpdate tighten lu).1 R s ≤
        expectedStep κ s ((approxReachStep κ sampled selUpdate tighten lu).1 R) ∧
      expectedStep κ s ((approxReachStep κ sampled selUpdate tighten lu).2 R) ≤
        (approxReachStep κ sampled selUpdate tighten lu).2 R s) := by
  classical
  let l' := approxReachBackprop κ sampled selUpdate lu.1
  let u' := approxReachBackprop κ sampled selUpdate lu.2
  have hl_le' {R : Finset S} (hR : R ∈ bsccs κ) (s : S) : lu.1 R s ≤ l' R s := by
    by_cases h : R ∈ selUpdate ∧ s ∈ sampled
    · simpa [l', approxReachBackprop_of_mem κ lu.1 h.1 h.2] using hl_sub R hR s
    · rw [show l' R s = lu.1 R s from approxReachBackprop_of_notMem κ lu.1 h]
  have hu'_le {R : Finset S} (hR : R ∈ bsccs κ) (s : S) : u' R s ≤ lu.2 R s := by
    by_cases h : R ∈ selUpdate ∧ s ∈ sampled
    · simpa [u', approxReachBackprop_of_mem κ lu.2 h.1 h.2] using hu_sup R hR s
    · rw [show u' R s = lu.2 R s from approxReachBackprop_of_notMem κ lu.2 h]
  have hl'_sub {R : Finset S} (hR : R ∈ bsccs κ) (s : S) : l' R s ≤ expectedStep κ s (l' R) := by
    by_cases h : R ∈ selUpdate ∧ s ∈ sampled
    · rw [show l' R s = expectedStep κ s (lu.1 R) from
        approxReachBackprop_of_mem κ lu.1 h.1 h.2]
      exact expectedStep_mono κ s (hl_le' hR)
    · rw [show l' R s = lu.1 R s from approxReachBackprop_of_notMem κ lu.1 h]
      exact (hl_sub R hR s).trans (expectedStep_mono κ s (hl_le' hR))
  have hu'_sup {R : Finset S} (hR : R ∈ bsccs κ) (s : S) : expectedStep κ s (u' R) ≤ u' R s := by
    by_cases h : R ∈ selUpdate ∧ s ∈ sampled
    · rw [show u' R s = expectedStep κ s (lu.2 R) from
        approxReachBackprop_of_mem κ lu.2 h.1 h.2]
      exact expectedStep_mono κ s (hu'_le hR)
    · rw [show u' R s = lu.2 R s from approxReachBackprop_of_notMem κ lu.2 h]
      exact (expectedStep_mono κ s (hu'_le hR)).trans (hu_sup R hR s)
  refine ⟨fun R hR s ↦ ⟨(hl_le' hR s).trans (approxReachStep_backprop_le_fst κ sampled selUpdate
    tighten lu R s), (approxReachStep_snd_le_backprop κ sampled selUpdate tighten lu R s).trans
    (hu'_le hR s)⟩, fun R hR s ↦ ?_⟩
  cases tighten
  · rw [approxReachStep_false]; exact ⟨hl'_sub hR s, hu'_sup hR s⟩
  · rw [approxReachStep_true_fst_of_mem κ sampled selUpdate lu hR s,
      approxReachStep_true_snd_of_mem κ sampled selUpdate lu hR s]
    refine ⟨max_le ((hl'_sub hR s).trans (expectedStep_mono κ s fun y ↦
        approxReachStep_backprop_le_fst κ sampled selUpdate true lu R y)) ?_,
      le_min ((expectedStep_mono κ s fun y ↦
        approxReachStep_snd_le_backprop κ sampled selUpdate true lu R y).trans (hu'_sup hR s)) ?_⟩
    · calc 1 - ∑ R' ∈ (bsccs κ).erase R, u' R' s
          ≤ 1 - ∑ R' ∈ (bsccs κ).erase R, expectedStep κ s (u' R') :=
            sub_le_sub_left (Finset.sum_le_sum fun R' hR' ↦
              hu'_sup (Finset.mem_of_mem_erase hR') s) 1
        _ = expectedStep κ s (fun y ↦ 1 - ∑ R' ∈ (bsccs κ).erase R, u' R' y) :=
            expectedStep_one_sub_sum κ s ((bsccs κ).erase R) u'
        _ ≤ expectedStep κ s ((approxReachStep κ sampled selUpdate true lu).1 R) :=
            expectedStep_mono κ s fun y ↦ by
              rw [approxReachStep_true_fst_of_mem κ sampled selUpdate lu hR y]
              exact le_max_right _ _
    · calc expectedStep κ s ((approxReachStep κ sampled selUpdate true lu).2 R)
          ≤ expectedStep κ s (fun y ↦ 1 - ∑ R' ∈ (bsccs κ).erase R, l' R' y) :=
            expectedStep_mono κ s fun y ↦ by
              rw [approxReachStep_true_snd_of_mem κ sampled selUpdate lu hR y]
              exact min_le_right _ _
        _ = 1 - ∑ R' ∈ (bsccs κ).erase R, expectedStep κ s (l' R') :=
            (expectedStep_one_sub_sum κ s ((bsccs κ).erase R) l').symm
        _ ≤ 1 - ∑ R' ∈ (bsccs κ).erase R, l' R' s :=
            sub_le_sub_left (Finset.sum_le_sum fun R' hR' ↦
              hl'_sub (Finset.mem_of_mem_erase hR') s) 1

private theorem approxReachRun_sub_sup (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool) (n : ℕ) :
    (∀ R ∈ bsccs κ, ∀ s : S,
      (approxReachRun κ P_seq sel_seq tighten n).1 R s ≤
        expectedStep κ s ((approxReachRun κ P_seq sel_seq tighten n).1 R)) ∧
    (∀ R ∈ bsccs κ, ∀ s : S,
      expectedStep κ s ((approxReachRun κ P_seq sel_seq tighten n).2 R) ≤
        (approxReachRun κ P_seq sel_seq tighten n).2 R s) := by
  induction n with
  | zero => exact ⟨fun _ hR s ↦ approxReachInitLower_le_expectedStep κ hR s,
      fun _ hR s ↦ expectedStep_approxReachInitUpper_le κ hR s⟩
  | succ n ih =>
    rw [approxReachRun_succ]
    have h := (approxReachStep_mono_and_preserves κ (P_seq n) (sel_seq n) tighten _ ih.1 ih.2).2
    exact ⟨fun R hR s ↦ (h R hR s).1, fun R hR s ↦ (h R hR s).2⟩

theorem approxReachRun_monotone_lower (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool)
    {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    Monotone (fun n : ℕ ↦ (approxReachRun κ P_seq sel_seq tighten n).1 R s) :=
  monotone_nat_of_le_succ fun n ↦ ((approxReachStep_mono_and_preserves κ (P_seq n) (sel_seq n)
    tighten _ (approxReachRun_sub_sup κ P_seq sel_seq tighten n).1
    (approxReachRun_sub_sup κ P_seq sel_seq tighten n).2).1 R hR s).1

theorem approxReachRun_antitone_upper (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool)
    {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    Antitone (fun n : ℕ ↦ (approxReachRun κ P_seq sel_seq tighten n).2 R s) :=
  antitone_nat_of_succ_le fun n ↦ ((approxReachStep_mono_and_preserves κ (P_seq n) (sel_seq n)
    tighten _ (approxReachRun_sub_sup κ P_seq sel_seq tighten n).1
    (approxReachRun_sub_sup κ P_seq sel_seq tighten n).2).1 R hR s).2

end CorrectnessAndMonotonicity

/-! ### 4. Fairness and Convergence -/

section Convergence
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- Every finite step `k` of `reachValueIter` is eventually dominated by `approxReachRun`
lower bounds under fair updates. -/
theorem reachValueIter_le_approxReachRun (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool)
    (hfair : ∀ R ∈ bsccs κ, ∀ s : S, ∀ N : ℕ, ∃ n ≥ N, R ∈ sel_seq n ∧ s ∈ P_seq n)
    {R : Finset S} (hR : R ∈ bsccs κ) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : S,
      reachValueIter κ (R : Set S) k s ≤ (approxReachRun κ P_seq sel_seq tighten n).1 R s := by
  induction k with
  | zero =>
    exact ⟨0, fun n _ s ↦ by
      rw [reachValueIter_zero, Pi.zero_apply]
      exact (approxReach_correct κ P_seq sel_seq tighten n hR s).1⟩
  | succ k ih =>
    obtain ⟨N₀, hN₀⟩ := ih
    have hex_s (s : S) : ∃ Ns ≥ N₀, reachValueIter κ (R : Set S) (k + 1) s ≤
        (approxReachRun κ P_seq sel_seq tighten Ns).1 R s := by
      rw [reachValueIter_succ]
      by_cases hsR : s ∈ R
      · refine ⟨N₀, le_rfl, ?_⟩
        rw [reachBellmanOp_of_mem κ (R : Set S) _ (Finset.mem_coe.mpr hsR)]
        calc (1 : ℝ) = (approxReachRun κ P_seq sel_seq tighten 0).1 R s := by
              rw [approxReachRun_zero]; dsimp only; rw [approxReachInitLower_of_mem κ hsR]
          _ ≤ (approxReachRun κ P_seq sel_seq tighten N₀).1 R s :=
              approxReachRun_monotone_lower κ P_seq sel_seq tighten hR s (Nat.zero_le N₀)
      · by_cases hs0 : s ∈ cannotReachSet κ (R : Set S)
        · refine ⟨N₀, le_rfl, ?_⟩
          rw [reachBellmanOp_of_mem_cannotReachSet κ (R : Set S) _ hs0]
          exact (approxReach_correct κ P_seq sel_seq tighten N₀ hR s).1
        · obtain ⟨m, hmN₀, hR_sel, hs_P⟩ := hfair R hR s N₀
          refine ⟨m + 1, by omega, ?_⟩
          rw [reachBellmanOp_of_notMem κ (R : Set S) _ (Finset.mem_coe.not.mpr hsR) hs0]
          calc expectedStep κ s (reachValueIter κ (R : Set S) k)
              ≤ expectedStep κ s ((approxReachRun κ P_seq sel_seq tighten m).1 R) :=
                expectedStep_mono κ s (hN₀ m hmN₀)
            _ = approxReachBackprop κ (P_seq m) (sel_seq m)
                  (approxReachRun κ P_seq sel_seq tighten m).1 R s :=
                (approxReachBackprop_of_mem κ _ hR_sel hs_P).symm
            _ ≤ (approxReachRun κ P_seq sel_seq tighten (m + 1)).1 R s :=
                approxReachStep_backprop_le_fst κ (P_seq m) (sel_seq m) tighten _ R s
    choose Ns hNs using hex_s
    exact ⟨Finset.univ.sup Ns, fun n hn s ↦ (hNs s).2.trans
      (approxReachRun_monotone_lower κ P_seq sel_seq tighten hR s
        ((Finset.le_sup (Finset.mem_univ s)).trans hn))⟩

/-- Under fair updates `(R, s)` infinitely often, both lower and upper bounds of Algorithm 2
converge to `reachProb κ R s`. -/
theorem tendsto_approxReachRun (κ : Kernel S S) [IsMarkovKernel κ]
    (P_seq : ℕ → Finset S) (sel_seq : ℕ → Finset (Finset S)) (tighten : Bool)
    (hfair : ∀ R ∈ bsccs κ, ∀ s : S, ∀ N : ℕ, ∃ n ≥ N, R ∈ sel_seq n ∧ s ∈ P_seq n)
    {R : Finset S} (hR : R ∈ bsccs κ) (s : S) :
    Tendsto (fun n : ℕ ↦ (approxReachRun κ P_seq sel_seq tighten n).1 R s)
      atTop (𝓝 (reachProb κ (R : Set S) s)) ∧
    Tendsto (fun n : ℕ ↦ (approxReachRun κ P_seq sel_seq tighten n).2 R s)
      atTop (𝓝 (reachProb κ (R : Set S) s)) := by
  let l (n : ℕ) := (approxReachRun κ P_seq sel_seq tighten n).1
  let u (n : ℕ) := (approxReachRun κ P_seq sel_seq tighten n).2
  have hl_conv : Tendsto (fun n : ℕ ↦ l n R s) atTop (𝓝 (reachProb κ (R : Set S) s)) := by
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ l n R s) :=
      ⟨reachProb κ (R : Set S) s, Set.forall_mem_range.mpr fun n ↦
        (approxReach_correct κ P_seq sel_seq tighten n hR s).2.1⟩
    have heq : ⨆ n : ℕ, l n R s = reachProb κ (R : Set S) s := by
      refine le_antisymm (ciSup_le fun n ↦
        (approxReach_correct κ P_seq sel_seq tighten n hR s).2.1)
        (le_of_tendsto (tendsto_reachValueIter κ (R : Set S) s) (eventually_atTop.mpr ⟨0, ?_⟩))
      intro k _
      obtain ⟨N, hN⟩ := reachValueIter_le_approxReachRun κ P_seq sel_seq tighten hfair hR k
      exact (hN N le_rfl s).trans (le_ciSup hbdd N)
    exact heq ▸ tendsto_atTop_ciSup (approxReachRun_monotone_lower κ P_seq sel_seq tighten hR s)
      hbdd
  have hu_conv : Tendsto (fun n : ℕ ↦ u n R s) atTop (𝓝 (reachProb κ (R : Set S) s)) := by
    let u_inf (x : S) : ℝ := ⨅ n : ℕ, u n R x
    have hbdd (x : S) : BddBelow (Set.range fun n : ℕ ↦ u n R x) :=
      ⟨reachProb κ (R : Set S) x, Set.forall_mem_range.mpr fun n ↦
        (approxReach_correct κ P_seq sel_seq tighten n hR x).2.2.1⟩
    have hu_lim (x : S) : Tendsto (fun n : ℕ ↦ u n R x) atTop (𝓝 (u_inf x)) :=
      tendsto_atTop_ciInf (approxReachRun_antitone_upper κ P_seq sel_seq tighten hR x) (hbdd x)
    have hu_fix (x : S) : u_inf x = expectedStep κ x u_inf := by
      have hexp_lim : Tendsto (fun n : ℕ ↦ expectedStep κ x (u n R)) atTop
          (𝓝 (expectedStep κ x u_inf)) := by
        simp only [expectedStep_apply]
        exact tendsto_finsetSum Finset.univ fun y _ ↦ tendsto_const_nhds.mul (hu_lim y)
      refine le_antisymm ?_ (le_of_tendsto_of_tendsto hexp_lim (hu_lim x)
        (Eventually.of_forall fun n ↦
          (approxReachRun_sub_sup κ P_seq sel_seq tighten n).2 R hR x))
      by_contra hlt; push Not at hlt
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hexp_lim.eventually (gt_mem_nhds hlt))
      obtain ⟨n, hnN, hR_sel, hs_P⟩ := hfair R hR x N
      have h1 : u_inf x ≤ u (n + 1) R x := ciInf_le (hbdd x) (n + 1)
      have h2 : u (n + 1) R x ≤ expectedStep κ x (u n R) :=
        (approxReachStep_snd_le_backprop κ (P_seq n) (sel_seq n) tighten
          (approxReachRun κ P_seq sel_seq tighten n) R x).trans_eq
          (approxReachBackprop_of_mem κ (u n) hR_sel hs_P)
      linarith [hN n hnN]
    let B : Set S := ⋃ R' ∈ bsccs κ, (R' : Set S)
    have hB_reach (x : S) : x ∉ cannotReachSet κ B := by
      intro hx0
      have hsum := sum_bsccs_reachProb_eq_one κ x
      have hex : ∃ R' ∈ bsccs κ, 0 < reachProb κ (R' : Set S) x := by
        by_contra! hle
        have hz : ∑ R' ∈ bsccs κ, reachProb κ (R' : Set S) x = 0 :=
          Finset.sum_eq_zero fun R' hR' ↦ le_antisymm (hle R' hR') (reachProb_nonneg κ _ x)
        linarith
      obtain ⟨R', hR', hpos⟩ := hex
      have hx_not0 : x ∉ cannotReachSet κ (R' : Set S) := fun h0 ↦
        hpos.ne' ((mem_cannotReachSet_iff_reachProb_eq_zero κ (R' : Set S) x).mp h0)
      obtain ⟨t, htR', hreach⟩ :=
        not_not.mp ((mem_cannotReachSet_iff κ (R' : Set S) x).not.mp hx_not0)
      exact (mem_cannotReachSet_iff κ B x).mp hx0
        ⟨t, Set.mem_iUnion₂.mpr ⟨R', hR', htR'⟩, hreach⟩
    have hB_one : reachProb κ B = fun _ ↦ 1 := by
      symm; refine (reachProb_is_unique_fixpoint κ B (fun _ ↦ 1)).mp fun x ↦ ?_
      by_cases hx : x ∈ B
      · exact reachBellmanOp_of_mem κ B _ hx
      · rw [reachBellmanOp_of_notMem κ B _ hx (hB_reach x), expectedStep_const κ x 1]
    have hu_B {x : S} (hx : x ∈ B) : u_inf x = reachProb κ (R : Set S) x := by
      obtain ⟨R', hR', hxR'⟩ := Set.mem_iUnion₂.mp hx
      refine le_antisymm ((ciInf_le (hbdd x) 0).trans_eq ?_)
        (le_ciInf fun n ↦ (approxReach_correct κ P_seq sel_seq tighten n hR x).2.2.1)
      dsimp only [u]
      by_cases hRR' : R' = R
      · subst hRR'; rw [approxReachRun_zero]; dsimp only
        rw [approxReachInitUpper_of_mem κ hxR', reachProb_of_mem κ (Finset.mem_coe.mpr hxR')]
      · have hxR : x ∉ R := Set.disjoint_left.mp (bsccs_pairwiseDisjoint κ hR' hR hRR') hxR'
        rw [approxReachRun_zero]; dsimp only
        rw [approxReachInitUpper_of_mem_other κ hxR ⟨R', hR', hRR', hxR'⟩,
          reachProb_bscc_eq_zero_of_mem_other κ ((mem_bsccs_iff κ R').mp hR')
            ((mem_bsccs_iff κ R).mp hR) (fun h ↦ hRR' (Finset.coe_inj.mp h)) hxR']
    let f : S → ℝ := fun x ↦ 1 - (u_inf x - reachProb κ (R : Set S) x)
    have hf_fix : f = reachProb κ B := by
      refine (reachProb_is_unique_fixpoint κ B f).mp fun x ↦ ?_
      by_cases hx : x ∈ B
      · rw [reachBellmanOp_of_mem κ B _ hx]; simp [f, hu_B hx]
      · rw [reachBellmanOp_of_notMem κ B _ hx (hB_reach x)]
        have h1 : expectedStep κ x f =
            1 - (expectedStep κ x u_inf - expectedStep κ x (reachProb κ (R : Set S))) := by
          simp only [f, expectedStep_apply, mul_sub, Finset.sum_sub_distrib, mul_one,
            sum_transProb_eq_one]
        have hclosed := ((isBSCC_iff κ (R : Set S)).mp ((mem_bsccs_iff κ R).mp hR)).2
        rw [h1, ← hu_fix x, ← reachProb_eq_expectedStep_of_isClosedSet hclosed x]
    have hfs := congr_fun hf_fix s
    rw [hB_one] at hfs
    have hu_eq : u_inf s = reachProb κ (R : Set S) s := by dsimp [f] at hfs; linarith
    exact hu_eq ▸ hu_lim s
  exact ⟨hl_conv, hu_conv⟩

end Convergence

/-! ### 5. Joint Non-Vacuity Witness on `Fin 3` -/

section ThreeStateWitness

/-- Transition weights on `Fin 3`: `0` transitions to `1` and `2` with probability `1 / 2`
each; `1` and `2` are absorbing. -/
noncomputable def threeStateRow (s t : Fin 3) : ℝ :=
  if s = 0 then (if t = 0 then 0 else 1 / 2) else if t = s then 1 else 0

theorem threeStateRow_def : threeStateRow = fun s t : Fin 3 ↦
    if s = 0 then (if t = 0 then 0 else 1 / 2) else if t = s then 1 else 0 := by rfl

@[simp, grind =] theorem threeStateRow_apply (s t : Fin 3) :
    threeStateRow s t =
      if s = 0 then (if t = 0 then 0 else 1 / 2) else if t = s then 1 else 0 := by rfl

theorem isProbDist_threeStateRow (s : Fin 3) : IsProbDist (threeStateRow s) := by
  rw [isProbDist_iff]
  refine ⟨fun t ↦ ?_, ?_⟩
  · fin_cases s <;> fin_cases t <;> norm_num
  · fin_cases s <;> norm_num [Fin.sum_univ_three]

/-- Concrete 3-state Markov kernel on `Fin 3` with transient `0` and BSCCs `{1}`, `{2}`. -/
noncomputable def threeStateKernel : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofPMF fun s ↦ (isProbDist_threeStateRow s).toPMF

theorem threeStateKernel_def :
    threeStateKernel = Kernel.ofPMF fun s ↦ (isProbDist_threeStateRow s).toPMF := by rfl

instance instIsMarkovKernelThreeStateKernel : IsMarkovKernel threeStateKernel := by
  rw [threeStateKernel_def]; infer_instance

@[grind =] theorem transProb_threeStateKernel (s t : Fin 3) :
    transProb threeStateKernel s t = threeStateRow s t := by
  rw [threeStateKernel_def, transProb_ofPMF, IsProbDist.toReal_toPMF_apply]

private theorem threeStateKernel_apply_singleton (s t : Fin 3) :
    threeStateKernel s {t} = ENNReal.ofReal (threeStateRow s t) := by
  rw [threeStateKernel_def, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply]

private theorem threeStateKernel_isClosedSet_of_ne_zero {a : Fin 3} (ha : a ≠ 0) :
    threeStateKernel.IsClosedSet ({a} : Set (Fin 3)) := by
  rw [Kernel.isClosedSet_def]
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  have hcompl : ({x}ᶜ : Set (Fin 3)) = ⋃ y ∈ (Finset.univ.erase x : Set (Fin 3)), {y} := by
    ext z; simp
  rw [hcompl, measure_biUnion_null_iff (Finset.countable_toSet _)]
  intro y hy
  simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
  rw [threeStateKernel_apply_singleton, threeStateRow_apply]; simp [ha, hy]

private theorem threeStateKernel_communicatingClass (x : Fin 3) :
    threeStateKernel.communicatingClass x = ({x} : Set (Fin 3)) := by
  ext y
  rw [Kernel.mem_communicatingClass_iff]
  refine ⟨fun hcomm ↦ ?_, by rintro rfl; exact Kernel.Communicates.refl _⟩
  have h12 := (Kernel.communicates_def x y).mp hcomm
  fin_cases x
  · fin_cases y
    · rfl
    · have hcl := threeStateKernel_isClosedSet_of_ne_zero (by decide : (1 : Fin 3) ≠ 0)
      exact absurd (hcl.mem_of_reaches (measurableSet_singleton _)
        (Set.mem_singleton 1) h12.2) (by decide)
    · have hcl := threeStateKernel_isClosedSet_of_ne_zero (by decide : (2 : Fin 3) ≠ 0)
      exact absurd (hcl.mem_of_reaches (measurableSet_singleton _)
        (Set.mem_singleton 2) h12.2) (by decide)
  · exact (threeStateKernel_isClosedSet_of_ne_zero (by decide : (1 : Fin 3) ≠ 0)).mem_of_reaches
      (measurableSet_singleton _) (Set.mem_singleton 1) h12.1
  · exact (threeStateKernel_isClosedSet_of_ne_zero (by decide : (2 : Fin 3) ≠ 0)).mem_of_reaches
      (measurableSet_singleton _) (Set.mem_singleton 2) h12.1

/-- The 3-state chain `threeStateKernel` has exact BSCCs `{{1}, {2}}`, with transient `0`. -/
theorem bsccs_threeStateKernel :
    bsccs threeStateKernel =
      {({(1 : Fin 3)} : Finset (Fin 3)), ({(2 : Fin 3)} : Finset (Fin 3))} := by
  ext R
  rw [mem_bsccs_iff, isBSCC_iff_communicatingClass_and_isClosedSet, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x, hx⟩, hclosed⟩
    rw [threeStateKernel_communicatingClass x] at hx
    rw [hx] at hclosed
    fin_cases x
    · have h0 : threeStateKernel (0 : Fin 3) ({(0 : Fin 3)}ᶜ) = 0 :=
        (Kernel.isClosedSet_def threeStateKernel _).mp hclosed 0 (Set.mem_singleton _)
      have hpos : (0 : ℝ≥0∞) < threeStateKernel (0 : Fin 3) {(1 : Fin 3)} := by
        rw [threeStateKernel_apply_singleton]; simp
      have hle := measure_mono (μ := threeStateKernel (0 : Fin 3))
        (Set.singleton_subset_iff.mpr (by decide : (1 : Fin 3) ∈ ({(0 : Fin 3)}ᶜ : Set (Fin 3))))
      rw [h0] at hle; exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
    · left; exact Finset.coe_inj.mp (by simpa using hx)
    · right; exact Finset.coe_inj.mp (by simpa using hx)
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by rw [threeStateKernel_communicatingClass]; simp⟩,
        by simpa using threeStateKernel_isClosedSet_of_ne_zero (by decide : (1 : Fin 3) ≠ 0)⟩
    · exact ⟨⟨2, by rw [threeStateKernel_communicatingClass]; simp⟩,
        by simpa using threeStateKernel_isClosedSet_of_ne_zero (by decide : (2 : Fin 3) ≠ 0)⟩

theorem reachProb_threeStateKernel_zero_one :
    reachProb threeStateKernel (({(1 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3)) 0 = 1 / 2 := by
  have h1 : ({(1 : Fin 3)} : Finset (Fin 3)) ∈ bsccs threeStateKernel := by
    rw [bsccs_threeStateKernel]; simp
  have h2 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ bsccs threeStateKernel := by
    rw [bsccs_threeStateKernel]; simp
  rw [reachProb_eq_expectedStep_of_notMem threeStateKernel
      (by simp : (0 : Fin 3) ∉ (({(1 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3))),
    expectedStep_apply, Fin.sum_univ_three]
  have hr1 : reachProb threeStateKernel ({(1 : Fin 3)} : Set (Fin 3)) 1 = 1 :=
    reachProb_of_mem threeStateKernel (Set.mem_singleton 1)
  have hr2 : reachProb threeStateKernel ({(1 : Fin 3)} : Set (Fin 3)) 2 = 0 := by
    simpa only [Finset.coe_singleton] using reachProb_bscc_eq_zero_of_mem_other threeStateKernel
      ((mem_bsccs_iff _ _).mp h2) ((mem_bsccs_iff _ _).mp h1)
      (fun h ↦ absurd (Finset.coe_inj.mp h) (by decide)) (by simp)
  simp only [Finset.coe_singleton, transProb_threeStateKernel, threeStateRow_apply]
  rw [hr1, hr2]; norm_num

theorem reachProb_threeStateKernel_zero_two :
    reachProb threeStateKernel (({(2 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3)) 0 = 1 / 2 := by
  have h1 : ({(1 : Fin 3)} : Finset (Fin 3)) ∈ bsccs threeStateKernel := by
    rw [bsccs_threeStateKernel]; simp
  have h2 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ bsccs threeStateKernel := by
    rw [bsccs_threeStateKernel]; simp
  rw [reachProb_eq_expectedStep_of_notMem threeStateKernel
      (by simp : (0 : Fin 3) ∉ (({(2 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3))),
    expectedStep_apply, Fin.sum_univ_three]
  have hr1 : reachProb threeStateKernel ({(2 : Fin 3)} : Set (Fin 3)) 1 = 0 := by
    simpa only [Finset.coe_singleton] using reachProb_bscc_eq_zero_of_mem_other threeStateKernel
      ((mem_bsccs_iff _ _).mp h1) ((mem_bsccs_iff _ _).mp h2)
      (fun h ↦ absurd (Finset.coe_inj.mp h) (by decide)) (by simp)
  have hr2 : reachProb threeStateKernel ({(2 : Fin 3)} : Set (Fin 3)) 2 = 1 :=
    reachProb_of_mem threeStateKernel (Set.mem_singleton 2)
  simp only [Finset.coe_singleton, transProb_threeStateKernel, threeStateRow_apply]
  rw [hr1, hr2]; norm_num

/-- Convergence to `(1 / 2, 1 / 2)` on `threeStateKernel` under any fair schedule. -/
theorem tendsto_approxReachRun_threeStateKernel
    (P_seq : ℕ → Finset (Fin 3)) (sel_seq : ℕ → Finset (Finset (Fin 3))) (tighten : Bool)
    (hfair : ∀ R ∈ bsccs threeStateKernel, ∀ s : Fin 3, ∀ N : ℕ,
      ∃ n ≥ N, R ∈ sel_seq n ∧ s ∈ P_seq n) :
    Tendsto (fun n : ℕ ↦ (approxReachRun threeStateKernel P_seq sel_seq tighten n).1 {1} 0)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ (approxReachRun threeStateKernel P_seq sel_seq tighten n).2 {1} 0)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ (approxReachRun threeStateKernel P_seq sel_seq tighten n).1 {2} 0)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ (approxReachRun threeStateKernel P_seq sel_seq tighten n).2 {2} 0)
      atTop (𝓝 (1 / 2)) := by
  have h1 : ({(1 : Fin 3)} : Finset (Fin 3)) ∈ bsccs threeStateKernel := by
    rw [bsccs_threeStateKernel]; simp
  have h2 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ bsccs threeStateKernel := by
    rw [bsccs_threeStateKernel]; simp
  have c1 := tendsto_approxReachRun threeStateKernel P_seq sel_seq tighten hfair h1 0
  have c2 := tendsto_approxReachRun threeStateKernel P_seq sel_seq tighten hfair h2 0
  rw [reachProb_threeStateKernel_zero_one] at c1
  rw [reachProb_threeStateKernel_zero_two] at c2
  exact ⟨c1.1, c1.2, c2.1, c2.2⟩

/-- Joint non-vacuity witness on `threeStateKernel` with concrete fair schedule
`P_seq _ = Finset.univ` and `sel_seq _ = bsccs threeStateKernel`. -/
theorem tendsto_approxReachRun_threeStateKernel_concrete (tighten : Bool) :
    Tendsto (fun n : ℕ ↦ (approxReachRun threeStateKernel
        (fun _ ↦ Finset.univ) (fun _ ↦ bsccs threeStateKernel) tighten n).1 {1} 0)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ (approxReachRun threeStateKernel
        (fun _ ↦ Finset.univ) (fun _ ↦ bsccs threeStateKernel) tighten n).2 {1} 0)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ (approxReachRun threeStateKernel
        (fun _ ↦ Finset.univ) (fun _ ↦ bsccs threeStateKernel) tighten n).1 {2} 0)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ (approxReachRun threeStateKernel
        (fun _ ↦ Finset.univ) (fun _ ↦ bsccs threeStateKernel) tighten n).2 {2} 0)
      atTop (𝓝 (1 / 2)) :=
  tendsto_approxReachRun_threeStateKernel _ _ tighten
    fun _ hR s N ↦ ⟨N, le_rfl, hR, Finset.mem_univ s⟩

end ThreeStateWitness

end Papers.arxiv_2301_08137
