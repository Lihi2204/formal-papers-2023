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

import TauCeti.Probability.MarkovChain.Occupation

/-!
# Mean Payoff, Mean-Payoff Value Iteration, and BSCC Approximation

Formalizes pathwise and expected mean payoff, Equation (3) (`eq:mean_payoff_through_steady_state`),
Puterman's mean-payoff value iteration with monotone bounds and BSCC convergence, Algorithm 1
(`alg:approx_bscc`), Theorem 1, the $\varepsilon$-stopping criterion, Remark 1 (`rem:space`), and a
joint 2-state BSCC witness from Tobias Meggendorfer, *Correct Approximation of Stationary
Distributions* (`arXiv:2301.08137v1`), under standard Lean axioms.

## Main declarations

* `empAvg`, `meanPayoffPath`, `meanPayoff`, `meanPayoff_eq_sum_stationaryDist`,
  `meanPayoff_indicator_bscc`: mean payoff and Equation (3).
* `meanPayoffVI`, `meanPayoffDelta`, `minDelta`, `maxDelta`, `monotone_minDelta`,
  `antitone_maxDelta`, `minDelta_le_meanPayoff`, `meanPayoff_le_maxDelta`,
  `tendsto_meanPayoffDelta_bscc`, `tendsto_maxDelta_sub_minDelta_zero_bscc`: value iteration.
* `approxBscc`, `approxBscc_correct`, `approxBscc_eps_termination_and_precision`,
  `approxBsccMemorySaving_correct`: Algorithm 1, Theorem 1, $\varepsilon$-termination, and Remark 1.
* `twoStateBSCCKernel`, `twoStateBSCC_approxBscc_witness`: joint non-vacuity witness.

## Source correspondence

`2_preliminaries.tex` lines 224–240; `3_mean_payoff.tex` lines 13–108;
`9_appendix.tex` lines 90–106.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Mean Payoff and Equation (3) (`eq:mean_payoff_through_steady_state`) -/

section MeanPayoff

/-- Empirical finite-horizon average reward along path `ω` over steps `1, …, n`. -/
noncomputable def empAvg {S : Type*} (r : S → ℝ) (ω : ℕ → S) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, r (ω (i + 1))

theorem empAvg_def {S : Type*} (r : S → ℝ) : empAvg r =
    fun (ω : ℕ → S) (n : ℕ) ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, r (ω (i + 1)) := by rfl

theorem empAvg_apply {S : Type*} (r : S → ℝ) (ω : ℕ → S) (n : ℕ) :
    empAvg r ω n = (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, r (ω (i + 1)) := by rfl

/-- Pathwise mean payoff $\mathrm{mp}'_r(\rho) = \liminf_{n \to \infty}
\frac{1}{n} \sum_{i=1}^n r(\rho(i))$. -/
noncomputable def meanPayoffPath {S : Type*} (r : S → ℝ) (ω : ℕ → S) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, r (ω (i + 1))) atTop

theorem meanPayoffPath_def {S : Type*} (r : S → ℝ) : meanPayoffPath r = fun ω ↦
    Filter.liminf (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, r (ω (i + 1))) atTop := by
  rfl

theorem meanPayoffPath_apply {S : Type*} (r : S → ℝ) (ω : ℕ → S) : meanPayoffPath r ω =
    Filter.liminf (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, r (ω (i + 1))) atTop := by
  rfl

/-- Expected mean payoff $\mathrm{mp}_r(s) = \mathbb{E}_{\mathsf{M}, s}[\mathrm{mp}'_r]$. -/
noncomputable def meanPayoff {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r : S → ℝ) (s : S) : ℝ :=
  ∫ ω, meanPayoffPath r ω ∂markovChainLaw (Measure.dirac s) κ

theorem meanPayoff_def {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r : S → ℝ) :
    meanPayoff κ r = fun s ↦ ∫ ω, meanPayoffPath r ω ∂markovChainLaw (Measure.dirac s) κ := by
  rfl

theorem meanPayoff_apply {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r : S → ℝ) (s : S) :
    meanPayoff κ r s = ∫ ω, meanPayoffPath r ω ∂markovChainLaw (Measure.dirac s) κ := by rfl

theorem sum_range_reward_eq_sum_visitCount {S : Type*} [Fintype S]
    (r : S → ℝ) (ω : ℕ → S) (n : ℕ) :
    ∑ i ∈ Finset.range n, r (ω (i + 1)) =
      ∑ s' : S, (visitCount (fun k ↦ ω (k + 1)) s' n : ℝ) * r s' := by
  classical
  have h1 : ∑ i ∈ Finset.range n, r (ω (i + 1)) =
      ∑ s' : S, ∑ i ∈ Finset.range n, (if ω (i + 1) = s' then r s' else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  refine h1.trans (Finset.sum_congr rfl fun s' _ ↦ ?_)
  rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter, Nat.cast_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

theorem empAvg_eq_sum_visitCount_div {S : Type*} [Fintype S] (r : S → ℝ) (ω : ℕ → S) (n : ℕ) :
    empAvg r ω n = ∑ s' : S, ((visitCount (fun k ↦ ω (k + 1)) s' n : ℝ) / n) * r s' := by
  rw [empAvg_apply, sum_range_reward_eq_sum_visitCount, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [one_div, div_eq_inv_mul, mul_assoc]

theorem ae_tendsto_empAvg_and_meanPayoffPath {S : Type*} [MeasurableSpace S]
    [Fintype S] [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (r : S → ℝ) (s : S) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) κ,
      Tendsto (fun n ↦ empAvg r ω n) atTop (𝓝 (meanPayoffPath r ω)) ∧
        meanPayoffPath r ω = ∑ s' : S, (if hittingAfter (fun n x ↦ x n) {s'} 0 ω ≠ ⊤ then
          (κ.meanReturnTime s')⁻¹.toReal else 0) * r s' := by
  have hall := ae_all_iff.mpr fun s' : S ↦
    Measure.ae_tendsto_visitCount_div_markovChainLaw (Measure.dirac s) κ s'
  filter_upwards [hall] with ω hω
  have hlim : Tendsto (fun n ↦ empAvg r ω n) atTop (𝓝 (∑ s' : S,
      (if hittingAfter (fun n x ↦ x n) {s'} 0 ω ≠ ⊤ then
        (κ.meanReturnTime s')⁻¹.toReal else 0) * r s')) := by
    simp_rw [empAvg_eq_sum_visitCount_div]
    exact tendsto_finsetSum Finset.univ fun s' _ ↦ (hω s').mul tendsto_const_nhds
  have hmp : meanPayoffPath r ω = ∑ s' : S, (if hittingAfter (fun n x ↦ x n) {s'} 0 ω ≠ ⊤ then
      (κ.meanReturnTime s')⁻¹.toReal else 0) * r s' := by
    rw [meanPayoffPath_apply]; exact hlim.liminf_eq
  exact ⟨hmp ▸ hlim, hmp⟩

/-- **Equation (3)** (`eq:mean_payoff_through_steady_state`): On any finite Markov chain, the
expected mean payoff equals the reward weighted by the stationary distribution. -/
theorem meanPayoff_eq_sum_stationaryDist {S : Type*} [MeasurableSpace S]
    [Fintype S] [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (r : S → ℝ) (s : S) : meanPayoff κ r s = ∑ s' : S, stationaryDist κ s s' * r s' := by
  classical
  let μ := markovChainLaw (Measure.dirac s) κ
  let B : ℝ := ∑ s' : S, |r s'|
  have hmeas_visit (s' : S) (n : ℕ) :
      Measurable (fun ω : ℕ → S ↦ ((visitCount (fun k ↦ ω (k + 1)) s' n : ℝ) / n) * r s') := by
    have hvc : (fun ω : ℕ → S ↦ visitCount (fun k ↦ ω (k + 1)) s' n) =
        fun ω ↦ ∑ i ∈ Finset.range n, if ω (i + 1) = s' then 1 else 0 := by
      ext ω; rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
    have hvm : Measurable (fun ω : ℕ → S ↦ visitCount (fun k ↦ ω (k + 1)) s' n) := by
      rw [hvc]; exact Finset.measurable_sum (Finset.range n) fun i _ ↦ Measurable.ite
        ((DiscreteMeasurableSpace.forall_measurableSet {s'}).preimage (measurable_pi_apply (i + 1)))
        measurable_const measurable_const
    exact ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp hvm |>.div_const n).mul_const _
  have hmeas_emp (n : ℕ) : AEStronglyMeasurable (fun ω ↦ empAvg r ω n) μ := by
    simp_rw [empAvg_eq_sum_visitCount_div]
    exact (Finset.measurable_sum Finset.univ fun s' _ ↦ hmeas_visit s' n).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖empAvg r ω n‖ ≤ B := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_; rw [Real.norm_eq_abs, empAvg_apply]
    by_cases hn : n = 0
    · simp [hn, B, Finset.sum_nonneg]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (n : ℝ)) * |∑ i ∈ Finset.range n, r (ω (i + 1))|
          ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, |r (ω (i + 1))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (n : ℝ)) * ∑ _i ∈ Finset.range n, B := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun x _ ↦ abs_nonneg (r x))
              (Finset.mem_univ (ω (i + 1)))) (by positivity)
        _ = B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div,
            inv_mul_cancel_left₀ hpos.ne']
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ ω, empAvg r ω n ∂μ) atTop (𝓝 (meanPayoff κ r s)) := by
    rw [meanPayoff_apply]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ B) hmeas_emp (integrable_const B)
      hbound ((ae_tendsto_empAvg_and_meanPayoffPath κ r s).mono fun _ h ↦ h.1)
  have hint_eq (n : ℕ) : ∫ ω, empAvg r ω n ∂μ =
      ∑ s' : S, ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, stepProb κ s (i + 1) s') * r s' := by
    simp_rw [empAvg_eq_sum_visitCount_div]
    have hint_s (s' : S) :
        Integrable (fun ω ↦ ((visitCount (fun k ↦ ω (k + 1)) s' n : ℝ) / n) * r s') μ := by
      refine Integrable.of_bound (hmeas_visit s' n).aestronglyMeasurable |r s'|
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hdiv : |(visitCount (fun k ↦ ω (k + 1)) s' n : ℝ) / n| ≤ 1 := by
        by_cases hn : n = 0
        · simp [hn]
        · rw [abs_of_nonneg (by positivity)]
          exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
            (Nat.cast_le.mpr (visitCount_le (fun k ↦ ω (k + 1)) s' n))
      simpa using mul_le_mul_of_nonneg_right hdiv (abs_nonneg (r s'))
    rw [integral_finsetSum Finset.univ fun s' _ ↦ hint_s s']
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [integral_mul_const, integral_div, Kernel.integral_visitCount_succ_markovChainLaw_dirac,
      div_eq_inv_mul, one_div]; simp_rw [stepProb_apply]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∫ ω, empAvg r ω n ∂μ) atTop
      (𝓝 (∑ s' : S, stationaryDist κ s s' * r s')) := by
    simp_rw [hint_eq]
    exact tendsto_finsetSum Finset.univ fun s' _ ↦
      (tendsto_cesaro_stepProb_succ_stationaryDist κ s s').mul tendsto_const_nhds
  exact tendsto_nhds_unique hlim_int hlim_rhs

/-- Inside a single-BSCC Markov chain, the mean payoff of `{s}.indicator 1` equals
`bsccStationary κ hR s`, independent of the starting state `s₀`. -/
theorem meanPayoff_indicator_bscc {S : Type*} [MeasurableSpace S]
    [Finite S] [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (hR : IsBSCC κ Set.univ) (s s₀ : S) :
    meanPayoff κ (({s} : Set S).indicator (fun _ ↦ (1 : ℝ))) s₀ = bsccStationary κ hR s := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [meanPayoff_eq_sum_stationaryDist,
    bsccStationary_eq_stationaryDist_of_mem hR (Set.mem_univ s₀)]
  refine (Finset.sum_eq_single s (fun s' _ hs' ↦ ?_) (fun hs ↦ absurd (Finset.mem_univ s) hs)).trans
    (by simp)
  rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hs'), mul_zero]

end MeanPayoff

/-! ### 2. Puterman Mean-Payoff Value Iteration (`2_preliminaries.tex`, `9_appendix.tex`) -/

section MeanPayoffVI

variable {S : Type*} [MeasurableSpace S] [Fintype S]

/-- Mean-payoff value iteration $v_{k+1}(s) = r(s) + \delta(s)\langle v_k \rangle$. -/
noncomputable def meanPayoffVI (κ : Kernel S S) (r v₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => v₀
  | k + 1 => fun s ↦ r s + expectedStep κ s (meanPayoffVI κ r v₀ k)

@[simp, grind =] theorem meanPayoffVI_zero (κ : Kernel S S) (r v₀ : S → ℝ) :
    meanPayoffVI κ r v₀ 0 = v₀ := by rfl

@[simp, grind =] theorem meanPayoffVI_succ (κ : Kernel S S) (r v₀ : S → ℝ) (k : ℕ) :
    meanPayoffVI κ r v₀ (k + 1) =
      fun s ↦ r s + expectedStep κ s (meanPayoffVI κ r v₀ k) := by rfl

theorem meanPayoffVI_add (κ : Kernel S S) (r v₀ : S → ℝ) (m k : ℕ) :
    meanPayoffVI κ r (meanPayoffVI κ r v₀ m) k = meanPayoffVI κ r v₀ (m + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [meanPayoffVI_succ, ih, ← Nat.add_assoc, meanPayoffVI_succ]

/-- One-step difference $\Delta_m(s) = v_{m+1}(s) - v_m(s)$ in mean-payoff value iteration. -/
noncomputable def meanPayoffDelta (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) (s : S) : ℝ :=
  meanPayoffVI κ r v₀ (m + 1) s - meanPayoffVI κ r v₀ m s

theorem meanPayoffDelta_def (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) : meanPayoffDelta κ r v₀ m =
    fun s ↦ meanPayoffVI κ r v₀ (m + 1) s - meanPayoffVI κ r v₀ m s := by rfl

theorem meanPayoffDelta_apply (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) (s : S) :
    meanPayoffDelta κ r v₀ m s = meanPayoffVI κ r v₀ (m + 1) s - meanPayoffVI κ r v₀ m s := by
  rfl

theorem meanPayoffDelta_add (κ : Kernel S S) (r v₀ : S → ℝ) (m k : ℕ) :
    meanPayoffDelta κ r (meanPayoffVI κ r v₀ m) k = meanPayoffDelta κ r v₀ (m + k) := by
  ext s; simp only [meanPayoffDelta_apply, meanPayoffVI_add, Nat.add_assoc]

theorem meanPayoffDelta_zero (κ : Kernel S S) (r v₀ : S → ℝ) (s : S) :
    meanPayoffDelta κ r v₀ 0 s = r s + expectedStep κ s v₀ - v₀ s := by
  simp [meanPayoffDelta_apply]

theorem meanPayoffDelta_succ (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) (s : S) :
    meanPayoffDelta κ r v₀ (m + 1) s = expectedStep κ s (meanPayoffDelta κ r v₀ m) := by
  rw [meanPayoffDelta_apply, meanPayoffVI_succ, meanPayoffVI_succ]
  dsimp only
  rw [add_sub_add_left_eq_sub, expectedStep_apply, expectedStep_apply, expectedStep_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s' _ ↦ by
    simp only [meanPayoffDelta_apply, meanPayoffVI_succ]; ring

theorem meanPayoffDelta_eq_mulVec [DecidableEq S] (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) :
    meanPayoffDelta κ r v₀ m = (transMatrix κ ^ m) *ᵥ meanPayoffDelta κ r v₀ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext s; rw [meanPayoffDelta_succ, expectedStep_eq_mulVec, ih, pow_succ', Matrix.mulVec_mulVec]

theorem meanPayoffDelta_eq_sum_stepProb [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsFiniteKernel κ] (r v₀ : S → ℝ) (m : ℕ) (s : S) :
    meanPayoffDelta κ r v₀ m s = ∑ s' : S, stepProb κ s m s' * meanPayoffDelta κ r v₀ 0 s' := by
  classical
  rw [congr_fun (meanPayoffDelta_eq_mulVec κ r v₀ m) s, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [transMatrix_pow_apply, stepProb_apply]

theorem sum_range_meanPayoffDelta (κ : Kernel S S) (r v₀ : S → ℝ) (N : ℕ) (s : S) :
    ∑ k ∈ Finset.range N, meanPayoffDelta κ r v₀ k s = meanPayoffVI κ r v₀ N s - v₀ s := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, meanPayoffDelta_apply]; ring

theorem meanPayoffVI_eq_sum_mulVec [DecidableEq S] (κ : Kernel S S) (r v₀ : S → ℝ) (N : ℕ) :
    meanPayoffVI κ r v₀ N =
      (∑ k ∈ Finset.range N, (transMatrix κ ^ k) *ᵥ r) + (transMatrix κ ^ N) *ᵥ v₀ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmul_sum (t : Finset ℕ) (f : ℕ → S → ℝ) :
        transMatrix κ *ᵥ (∑ k ∈ t, f k) = ∑ k ∈ t, transMatrix κ *ᵥ f k := by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih' => rw [Finset.sum_cons, Finset.sum_cons, Matrix.mulVec_add, ih']
    have hstep : meanPayoffVI κ r v₀ (N + 1) = r + transMatrix κ *ᵥ meanPayoffVI κ r v₀ N := by
      ext x; simp only [meanPayoffVI_succ, expectedStep_eq_mulVec, Pi.add_apply]
    rw [hstep, ih, Matrix.mulVec_add, hmul_sum, pow_succ', Matrix.mulVec_mulVec]
    ext s
    have hsum : (∑ x ∈ Finset.range N, (transMatrix κ *ᵥ ((transMatrix κ ^ x) *ᵥ r)) s) =
        ∑ x ∈ Finset.range N, ((transMatrix κ ^ (x + 1)) *ᵥ r) s :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.mulVec_mulVec, ← pow_succ']
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
    rw [hsum]; ring

theorem tendsto_cesaro_meanPayoffDelta [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r v₀ : S → ℝ) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, meanPayoffDelta κ r v₀ k s)
      atTop (𝓝 (meanPayoff κ r s)) := by
  classical
  have hrew (N : ℕ) : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, meanPayoffDelta κ r v₀ k s =
      (∑ s' : S, ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N, stepProb κ s k s') * r s') +
        (1 / (N : ℝ)) * (((transMatrix κ ^ N) *ᵥ v₀) s - v₀ s) := by
    rw [sum_range_meanPayoffDelta, congr_fun (meanPayoffVI_eq_sum_mulVec κ r v₀ N) s,
      Pi.add_apply, Finset.sum_apply]
    have hswap : (∑ k ∈ Finset.range N, ((transMatrix κ ^ k) *ᵥ r) s) =
        ∑ s' : S, (∑ k ∈ Finset.range N, stepProb κ s k s') * r s' := by
      have hterm (k : ℕ) : ((transMatrix κ ^ k) *ᵥ r) s = ∑ s' : S, stepProb κ s k s' * r s' := by
        simp_rw [Matrix.mulVec, dotProduct, transMatrix_pow_apply, stepProb_apply]
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s' _ ↦ (Finset.sum_mul _ _ _).symm
    rw [add_sub_assoc, mul_add, hswap, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun s' _ ↦ by ring)
  have h1 : Tendsto (fun N : ℕ ↦
      ∑ s' : S, ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N, stepProb κ s k s') * r s')
      atTop (𝓝 (meanPayoff κ r s)) := by
    rw [meanPayoff_eq_sum_stationaryDist]
    exact tendsto_finsetSum Finset.univ fun s' _ ↦
      (tendsto_cesaro_stepProb_stationaryDist κ s s').mul tendsto_const_nhds
  have h2 : Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * (((transMatrix κ ^ N) *ᵥ v₀) s - v₀ s)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat ((∑ s' : S, |v₀ s'|) + |v₀ s|)))
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
      (Nat.cast_nonneg N)
    simp_rw [Matrix.mulVec, dotProduct, transMatrix_pow_apply, ← stepProb_apply]
    calc |∑ s' : S, stepProb κ s N s' * v₀ s'|
        ≤ ∑ s' : S, |stepProb κ s N s' * v₀ s'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, 1 * |v₀ s'| := Finset.sum_le_sum fun s' _ ↦ by
          have h01 : 0 ≤ stepProb κ s N s' ∧ stepProb κ s N s' ≤ 1 := by
            rw [stepProb_apply, ← transProb_apply]
            exact ⟨transProb_nonneg (κ ^ N) s s', transProb_le_one (κ ^ N) s s'⟩
          rw [abs_mul, abs_of_nonneg h01.1]
          exact mul_le_mul_of_nonneg_right h01.2 (abs_nonneg _)
      _ = ∑ s' : S, |v₀ s'| := by simp
  simpa using (h1.add h2).congr fun N ↦ (hrew N).symm

private theorem tendsto_cesaro_tail_and_ratio [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r v₀ : S → ℝ) (m : ℕ) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico m N, meanPayoffDelta κ r v₀ k s)
        atTop (𝓝 (meanPayoff κ r s)) ∧
      Tendsto (fun N : ℕ ↦ ((N - m : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  refine ⟨?_, ?_⟩
  · have hhead : Tendsto (fun N : ℕ ↦
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range m, meanPayoffDelta κ r v₀ k s) atTop (𝓝 0) := by
      simpa only [one_div_mul_eq_div] using
        tendsto_const_div_atTop_nhds_zero_nat (∑ k ∈ Finset.range m, meanPayoffDelta κ r v₀ k s)
    have hsub := (tendsto_cesaro_meanPayoffDelta κ r v₀ s).sub hhead
    rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [← Finset.sum_range_add_sum_Ico _ hN, mul_add, add_sub_cancel_left]
  · have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (m : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    rw [Nat.cast_sub (by omega : m ≤ N), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private theorem bscc_sum_stationary_mul_delta_zero [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hR : IsBSCC κ Set.univ) (r v₀ : S → ℝ) :
    ∑ s' : S, bsccStationary κ hR s' * meanPayoffDelta κ r v₀ 0 s' =
      ∑ s' : S, bsccStationary κ hR s' * r s' := by
  have hstat := (isStationaryMeasure_iff (transMatrix κ) (bsccStationary κ hR)).mp
    (isStationaryMeasure_bsccStationary κ hR)
  have hcancel : ∑ s' : S, bsccStationary κ hR s' * expectedStep κ s' v₀ =
      ∑ t : S, bsccStationary κ hR t * v₀ t := by
    simp_rw [expectedStep_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : ∑ s' : S, bsccStationary κ hR s' * transProb κ s' t = bsccStationary κ hR t := by
      simpa [vecMul, dotProduct, transMatrix_apply] using congr_fun hstat t
    rw [← ht, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ∑ s' : S, bsccStationary κ hR s' * meanPayoffDelta κ r v₀ 0 s'
      = (∑ s' : S, bsccStationary κ hR s' * r s') +
          (∑ s' : S, bsccStationary κ hR s' * expectedStep κ s' v₀ -
            ∑ s' : S, bsccStationary κ hR s' * v₀ s') := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s' _ ↦ by rw [meanPayoffDelta_zero]; ring
    _ = ∑ s' : S, bsccStationary κ hR s' * r s' := by rw [hcancel, sub_self, add_zero]

/-- Puterman Thm. 9.4.5(a) on an aperiodic BSCC: $\Delta_m(s) \to \mathrm{mp}_r(s)$. -/
theorem tendsto_meanPayoffDelta_bscc [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hAp : κ.IsAperiodic) (hR : IsBSCC κ Set.univ)
    (r v₀ : S → ℝ) (s : S) :
    Tendsto (fun m : ℕ ↦ meanPayoffDelta κ r v₀ m s) atTop (𝓝 (meanPayoff κ r s)) := by
  have hlim : Tendsto (fun m : ℕ ↦
      ∑ s' : S, stepProb κ s m s' * meanPayoffDelta κ r v₀ 0 s') atTop
      (𝓝 (∑ s' : S, bsccStationary κ hR s' * meanPayoffDelta κ r v₀ 0 s')) :=
    tendsto_finsetSum Finset.univ fun s' _ ↦
      (tendsto_stepProb_bscc_of_isAperiodic hAp hR (Set.mem_univ s) s').mul tendsto_const_nhds
  rw [bscc_sum_stationary_mul_delta_zero,
    ← bsccStationary_eq_stationaryDist_of_mem hR (Set.mem_univ s),
    ← meanPayoff_eq_sum_stationaryDist] at hlim
  exact hlim.congr fun m ↦ (meanPayoffDelta_eq_sum_stepProb κ r v₀ m s).symm

section MinMaxDelta

variable [Nonempty S]

/-- Minimum one-step increment $\min_{s' \in S} \Delta_m(s')$ at iteration `m`. -/
noncomputable def minDelta (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (meanPayoffDelta κ r v₀ m)

theorem minDelta_def (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) :
    minDelta κ r v₀ m = Finset.univ.inf' Finset.univ_nonempty (meanPayoffDelta κ r v₀ m) := by rfl

/-- Maximum one-step increment $\max_{s' \in S} \Delta_m(s')$ at iteration `m`. -/
noncomputable def maxDelta (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (meanPayoffDelta κ r v₀ m)

theorem maxDelta_def (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) :
    maxDelta κ r v₀ m = Finset.univ.sup' Finset.univ_nonempty (meanPayoffDelta κ r v₀ m) := by rfl

theorem minDelta_le_meanPayoffDelta (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) (s : S) :
    minDelta κ r v₀ m ≤ meanPayoffDelta κ r v₀ m s := Finset.inf'_le _ (Finset.mem_univ s)

theorem meanPayoffDelta_le_maxDelta (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) (s : S) :
    meanPayoffDelta κ r v₀ m s ≤ maxDelta κ r v₀ m := Finset.le_sup' _ (Finset.mem_univ s)

theorem minDelta_le_maxDelta (κ : Kernel S S) (r v₀ : S → ℝ) (m : ℕ) :
    minDelta κ r v₀ m ≤ maxDelta κ r v₀ m :=
  (minDelta_le_meanPayoffDelta κ r v₀ m (Classical.arbitrary S)).trans
    (meanPayoffDelta_le_maxDelta κ r v₀ m (Classical.arbitrary S))

/-- Puterman Thm. 9.4.5: $\min_{s'} \Delta_m(s')$ is monotonically increasing. -/
theorem monotone_minDelta [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r v₀ : S → ℝ) : Monotone (minDelta κ r v₀) := by
  refine monotone_nat_of_le_succ fun m ↦ Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
  rw [meanPayoffDelta_succ, ← expectedStep_const κ s (minDelta κ r v₀ m)]
  exact expectedStep_mono κ s (minDelta_le_meanPayoffDelta κ r v₀ m)

/-- Puterman Thm. 9.4.5: $\max_{s'} \Delta_m(s')$ is monotonically decreasing. -/
theorem antitone_maxDelta [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r v₀ : S → ℝ) : Antitone (maxDelta κ r v₀) := by
  refine antitone_nat_of_succ_le fun m ↦ Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  rw [meanPayoffDelta_succ, ← expectedStep_const κ s (maxDelta κ r v₀ m)]
  exact expectedStep_mono κ s (meanPayoffDelta_le_maxDelta κ r v₀ m)

/-- Puterman Thm. 9.4.5(b): $\min_{s'} \Delta_m(s') \le \mathrm{mp}_r(s)$ at every step `m`. -/
theorem minDelta_le_meanPayoff [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r v₀ : S → ℝ) (m : ℕ) (s : S) :
    minDelta κ r v₀ m ≤ meanPayoff κ r s := by
  obtain ⟨htail, hratio⟩ := tendsto_cesaro_tail_and_ratio κ r v₀ m s
  refine le_of_tendsto_of_tendsto' (by simpa only [one_mul] using hratio.mul tendsto_const_nhds)
    htail fun N ↦ ?_
  by_cases hN : m ≤ N
  · have hsum : ((N - m : ℕ) : ℝ) * minDelta κ r v₀ m ≤
        ∑ k ∈ Finset.Ico m N, meanPayoffDelta κ r v₀ k s := by
      rw [← nsmul_eq_mul, ← Nat.card_Ico, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦ (monotone_minDelta κ r v₀
        (Finset.mem_Ico.mp hk).1).trans (minDelta_le_meanPayoffDelta κ r v₀ k s)
    rw [div_eq_inv_mul, mul_assoc, one_div]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hN), Finset.Ico_eq_empty_of_le (le_of_not_ge hN)]

/-- Puterman Thm. 9.4.5(b): $\mathrm{mp}_r(s) \le \max_{s'} \Delta_m(s')$ at every step `m`. -/
theorem meanPayoff_le_maxDelta [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (r v₀ : S → ℝ) (m : ℕ) (s : S) :
    meanPayoff κ r s ≤ maxDelta κ r v₀ m := by
  obtain ⟨htail, hratio⟩ := tendsto_cesaro_tail_and_ratio κ r v₀ m s
  refine le_of_tendsto_of_tendsto' htail
    (by simpa only [one_mul] using hratio.mul tendsto_const_nhds) fun N ↦ ?_
  by_cases hN : m ≤ N
  · have hsum : ∑ k ∈ Finset.Ico m N, meanPayoffDelta κ r v₀ k s ≤
        ((N - m : ℕ) : ℝ) * maxDelta κ r v₀ m := by
      rw [← nsmul_eq_mul, ← Nat.card_Ico, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦ (meanPayoffDelta_le_maxDelta κ r v₀ k s).trans
        (antitone_maxDelta κ r v₀ (Finset.mem_Ico.mp hk).1)
    rw [one_div, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hN), Finset.Ico_eq_empty_of_le (le_of_not_ge hN)]

/-- Puterman Cor. 9.4.6(b) on an aperiodic BSCC:
$\max_{s'} \Delta_m(s') - \min_{s'} \Delta_m(s') \to 0$. -/
theorem tendsto_maxDelta_sub_minDelta_zero_bscc [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hAp : κ.IsAperiodic) (hR : IsBSCC κ Set.univ)
    (r v₀ : S → ℝ) :
    Tendsto (fun m : ℕ ↦ maxDelta κ r v₀ m - minDelta κ r v₀ m) atTop (𝓝 0) := by
  let g : ℝ := ∑ s' : S, bsccStationary κ hR s' * r s'
  have hmp (s : S) : meanPayoff κ r s = g := by
    rw [meanPayoff_eq_sum_stationaryDist,
      bsccStationary_eq_stationaryDist_of_mem hR (Set.mem_univ s)]
  have hpt (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ m ≥ M, ∀ s : S,
      g - ε < meanPayoffDelta κ r v₀ m s ∧ meanPayoffDelta κ r v₀ m s < g + ε := by
    refine eventually_atTop.mp (eventually_all.mpr fun s ↦ ?_)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_meanPayoffDelta_bscc κ hAp hR r v₀ s) ε hε
    exact eventually_atTop.mpr ⟨M, fun m hm ↦ by
      have habs := abs_lt.mp (by simpa [Real.dist_eq, hmp s] using hM m hm)
      exact ⟨by linarith, by linarith⟩⟩
  have hmin : Tendsto (fun m : ℕ ↦ minDelta κ r v₀ m) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := hpt ε hε
    refine ⟨M, fun m hm ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
    have hlt := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ (hM m hm s).1
    have hle := (minDelta_le_meanPayoff κ r v₀ m (Classical.arbitrary S)).trans_eq
      (hmp (Classical.arbitrary S))
    rw [← minDelta_def] at hlt; exact ⟨by linarith, by linarith⟩
  have hmax : Tendsto (fun m : ℕ ↦ maxDelta κ r v₀ m) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := hpt ε hε
    refine ⟨M, fun m hm ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
    have hlt := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun s _ ↦ (hM m hm s).2
    have hle := (hmp (Classical.arbitrary S)).symm.trans_le
      (meanPayoff_le_maxDelta κ r v₀ m (Classical.arbitrary S))
    rw [← maxDelta_def] at hlt; exact ⟨by linarith, by linarith⟩
  simpa only [sub_self] using hmax.sub hmin

end MinMaxDelta

end MeanPayoffVI

/-! ### 3. Algorithm 1 (`alg:approx_bscc`), Theorem 1, and Remark 1 (`rem:space`) -/

section ApproxBscc

variable {S : Type*} [MeasurableSpace S] [Fintype S]

/-- Single-state mean-payoff value-iteration bound update for state `s` in Algorithm 1. -/
noncomputable def approxBsccViStep [Nonempty S]
    (κ : Kernel S S) (initGuess : S → S → ℝ) (steps : S → ℕ)
    (bounds : (S → ℝ) × (S → ℝ)) (s : S) : (S → ℝ) × (S → ℝ) := by
  classical exact
    (fun s' ↦ if s' = s then
        max (bounds.1 s) (minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s))
      else bounds.1 s',
     fun s' ↦ if s' = s then
        min (bounds.2 s) (maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s))
      else bounds.2 s')

theorem approxBsccViStep_apply_self [Nonempty S] (κ : Kernel S S) (initGuess : S → S → ℝ)
    (steps : S → ℕ) (bounds : (S → ℝ) × (S → ℝ)) (s : S) :
    (approxBsccViStep κ initGuess steps bounds s).1 s = max (bounds.1 s)
        (minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s)) ∧
      (approxBsccViStep κ initGuess steps bounds s).2 s = min (bounds.2 s)
        (maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s)) := by
  classical simp [approxBsccViStep]

theorem approxBsccViStep_apply_ne [Nonempty S] (κ : Kernel S S) (initGuess : S → S → ℝ)
    (steps : S → ℕ) (bounds : (S → ℝ) × (S → ℝ)) {s s' : S} (hne : s' ≠ s) :
    (approxBsccViStep κ initGuess steps bounds s).1 s' = bounds.1 s' ∧
      (approxBsccViStep κ initGuess steps bounds s).2 s' = bounds.2 s' := by
  classical simp [approxBsccViStep, hne]

omit [MeasurableSpace S] in
/-- Optional probability-sum tightening step across all states in Algorithm 1. -/
noncomputable def approxBsccTighten (bounds : (S → ℝ) × (S → ℝ)) : (S → ℝ) × (S → ℝ) :=
  (fun s' ↦ max (bounds.1 s') (1 - ((∑ s'' : S, bounds.2 s'') - bounds.2 s')),
   fun s' ↦ min (bounds.2 s') (1 - ((∑ s'' : S, bounds.1 s'') - bounds.1 s')))

omit [MeasurableSpace S] in
theorem approxBsccTighten_apply (bounds : (S → ℝ) × (S → ℝ)) (s' : S) :
    (approxBsccTighten bounds).1 s' =
        max (bounds.1 s') (1 - ((∑ s'' : S, bounds.2 s'') - bounds.2 s')) ∧
      (approxBsccTighten bounds).2 s' =
        min (bounds.2 s') (1 - ((∑ s'' : S, bounds.1 s'') - bounds.1 s')) := ⟨rfl, rfl⟩

omit [MeasurableSpace S] in
theorem approxBsccTighten_eq_erase [DecidableEq S] (bounds : (S → ℝ) × (S → ℝ)) (s' : S) :
    (approxBsccTighten bounds).1 s' =
        max (bounds.1 s') (1 - ∑ s'' ∈ Finset.univ.erase s', bounds.2 s'') ∧
      (approxBsccTighten bounds).2 s' =
        min (bounds.2 s') (1 - ∑ s'' ∈ Finset.univ.erase s', bounds.1 s'') := by
  simp only [approxBsccTighten_apply]
  rw [← Finset.add_sum_erase Finset.univ bounds.2 (Finset.mem_univ s'),
    ← Finset.add_sum_erase Finset.univ bounds.1 (Finset.mem_univ s'),
    add_sub_cancel_left, add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

/-- One outer-loop iteration of Algorithm 1 at state `s`. -/
noncomputable def approxBsccStep [Nonempty S]
    (κ : Kernel S S) (initGuess : S → S → ℝ) (steps : S → ℕ) (tighten : Bool)
    (bounds : (S → ℝ) × (S → ℝ)) (s : S) : (S → ℝ) × (S → ℝ) :=
  let b' := approxBsccViStep κ initGuess steps bounds s
  if tighten then approxBsccTighten b' else b'

theorem approxBsccStep_def [Nonempty S] (κ : Kernel S S) (initGuess : S → S → ℝ)
    (steps : S → ℕ) (tighten : Bool) (bounds : (S → ℝ) × (S → ℝ)) (s : S) :
    approxBsccStep κ initGuess steps tighten bounds s =
      if tighten then approxBsccTighten (approxBsccViStep κ initGuess steps bounds s)
      else approxBsccViStep κ initGuess steps bounds s := by rfl

/-- **Algorithm 1** (`alg:approx_bscc`): Computes lower and upper bounds `(l, u)` on the
stationary distribution of a single-BSCC Markov chain over a chosen state order. -/
noncomputable def approxBscc [Nonempty S] (κ : Kernel S S) (initGuess : S → S → ℝ)
    (steps : S → ℕ) (tighten : Bool) (order : List S) : (S → ℝ) × (S → ℝ) :=
  order.foldl (approxBsccStep κ initGuess steps tighten) (fun _ ↦ 0, fun _ ↦ 1)

theorem approxBscc_def [Nonempty S] (κ : Kernel S S) (initGuess : S → S → ℝ)
    (steps : S → ℕ) (tighten : Bool) (order : List S) :
    approxBscc κ initGuess steps tighten order =
      order.foldl (approxBsccStep κ initGuess steps tighten) (fun _ ↦ 0, fun _ ↦ 1) := by rfl

omit [MeasurableSpace S] in
private theorem approxBsccTighten_mono (bounds : (S → ℝ) × (S → ℝ)) (s' : S) :
    bounds.1 s' ≤ (approxBsccTighten bounds).1 s' ∧
      (approxBsccTighten bounds).2 s' ≤ bounds.2 s' := by
  rw [(approxBsccTighten_apply bounds s').1, (approxBsccTighten_apply bounds s').2]
  exact ⟨le_max_left _ _, min_le_left _ _⟩

theorem approxBsccStep_mono [Nonempty S] (κ : Kernel S S) (initGuess : S → S → ℝ)
    (steps : S → ℕ) (tighten : Bool) (bounds : (S → ℝ) × (S → ℝ)) (s s' : S) :
    bounds.1 s' ≤ (approxBsccStep κ initGuess steps tighten bounds s).1 s' ∧
      (approxBsccStep κ initGuess steps tighten bounds s).2 s' ≤ bounds.2 s' := by
  have hvi : bounds.1 s' ≤ (approxBsccViStep κ initGuess steps bounds s).1 s' ∧
      (approxBsccViStep κ initGuess steps bounds s).2 s' ≤ bounds.2 s' := by
    by_cases h : s' = s
    · subst h; rw [(approxBsccViStep_apply_self _ _ _ _ _).1,
        (approxBsccViStep_apply_self _ _ _ _ _).2]
      exact ⟨le_max_left _ _, min_le_left _ _⟩
    · rw [(approxBsccViStep_apply_ne _ _ _ _ h).1, (approxBsccViStep_apply_ne _ _ _ _ h).2]
      exact ⟨le_rfl, le_rfl⟩
  rw [approxBsccStep_def]; cases tighten
  · simpa using hvi
  · exact ⟨hvi.1.trans (approxBsccTighten_mono _ s').1,
      (approxBsccTighten_mono _ s').2.trans hvi.2⟩

private theorem foldl_approxBsccStep_mono [Nonempty S] (κ : Kernel S S) (initGuess : S → S → ℝ)
    (steps : S → ℕ) (tighten : Bool) (order : List S) (bounds : (S → ℝ) × (S → ℝ)) (s' : S) :
    bounds.1 s' ≤ (order.foldl (approxBsccStep κ initGuess steps tighten) bounds).1 s' ∧
      (order.foldl (approxBsccStep κ initGuess steps tighten) bounds).2 s' ≤ bounds.2 s' := by
  induction order generalizing bounds with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons a _ ih =>
    have h1 := approxBsccStep_mono κ initGuess steps tighten bounds a s'
    have h2 := ih (approxBsccStep κ initGuess steps tighten bounds a)
    exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem approxBscc_append_mono [Nonempty S] (κ : Kernel S S) (initGuess : S → S → ℝ)
    (steps : S → ℕ) (tighten : Bool) (order₁ order₂ : List S) (s : S) :
    (approxBscc κ initGuess steps tighten order₁).1 s ≤
        (approxBscc κ initGuess steps tighten (order₁ ++ order₂)).1 s ∧
      (approxBscc κ initGuess steps tighten (order₁ ++ order₂)).2 s ≤
        (approxBscc κ initGuess steps tighten order₁).2 s := by
  simp only [approxBscc_def, List.foldl_append]
  exact foldl_approxBsccStep_mono κ initGuess steps tighten order₂ _ s

private theorem approxBsccStep_sound [Nonempty S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hR : IsBSCC κ Set.univ)
    (initGuess : S → S → ℝ) (steps : S → ℕ) (tighten : Bool) {bounds : (S → ℝ) × (S → ℝ)}
    (hb : ∀ s', 0 ≤ bounds.1 s' ∧ bounds.1 s' ≤ bsccStationary κ hR s' ∧
      bsccStationary κ hR s' ≤ bounds.2 s' ∧ bounds.2 s' ≤ 1) (s s' : S) :
    0 ≤ (approxBsccStep κ initGuess steps tighten bounds s).1 s' ∧
      (approxBsccStep κ initGuess steps tighten bounds s).1 s' ≤ bsccStationary κ hR s' ∧
      bsccStationary κ hR s' ≤ (approxBsccStep κ initGuess steps tighten bounds s).2 s' ∧
      (approxBsccStep κ initGuess steps tighten bounds s).2 s' ≤ 1 := by
  classical
  have hvi (x : S) : 0 ≤ (approxBsccViStep κ initGuess steps bounds s).1 x ∧
      (approxBsccViStep κ initGuess steps bounds s).1 x ≤ bsccStationary κ hR x ∧
      bsccStationary κ hR x ≤ (approxBsccViStep κ initGuess steps bounds s).2 x ∧
      (approxBsccViStep κ initGuess steps bounds s).2 x ≤ 1 := by
    by_cases h : x = s
    · subst h; rw [(approxBsccViStep_apply_self _ _ _ _ _).1,
        (approxBsccViStep_apply_self _ _ _ _ _).2]
      have hlo : minDelta κ (({x} : Set S).indicator (fun _ ↦ 1)) (initGuess x) (steps x) ≤
          bsccStationary κ hR x := by
        rw [← meanPayoff_indicator_bscc κ hR x x]
        exact minDelta_le_meanPayoff κ _ (initGuess x) (steps x) x
      have hhi : bsccStationary κ hR x ≤
          maxDelta κ (({x} : Set S).indicator (fun _ ↦ 1)) (initGuess x) (steps x) := by
        rw [← meanPayoff_indicator_bscc κ hR x x]
        exact meanPayoff_le_maxDelta κ _ (initGuess x) (steps x) x
      exact ⟨(hb x).1.trans (le_max_left _ _), max_le (hb x).2.1 hlo,
        le_min (hb x).2.2.1 hhi, (min_le_left _ _).trans (hb x).2.2.2⟩
    · rw [(approxBsccViStep_apply_ne _ _ _ _ h).1, (approxBsccViStep_apply_ne _ _ _ _ h).2]
      exact hb x
  rw [approxBsccStep_def]; cases tighten
  · simpa using hvi s'
  · simp only [ite_true]
    set b := approxBsccViStep κ initGuess steps bounds s
    have hsum_pi : ∑ y : S, bsccStationary κ hR y = 1 := (isProbDist_bsccStationary κ hR).sum_eq_one
    have herase_pi : (∑ y : S, bsccStationary κ hR y) - bsccStationary κ hR s' =
        ∑ y ∈ Finset.univ.erase s', bsccStationary κ hR y := by
      rw [← Finset.add_sum_erase Finset.univ (bsccStationary κ hR) (Finset.mem_univ s'),
        add_sub_cancel_left]
    have hlo : 1 - ((∑ y : S, b.2 y) - b.2 s') ≤ bsccStationary κ hR s' := by
      rw [← Finset.add_sum_erase Finset.univ b.2 (Finset.mem_univ s'), add_sub_cancel_left]
      linarith [Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ.erase s') ↦ (hvi y).2.2.1),
        hsum_pi, herase_pi]
    have hhi : bsccStationary κ hR s' ≤ 1 - ((∑ y : S, b.1 y) - b.1 s') := by
      rw [← Finset.add_sum_erase Finset.univ b.1 (Finset.mem_univ s'), add_sub_cancel_left]
      linarith [Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ.erase s') ↦ (hvi y).2.1),
        hsum_pi, herase_pi]
    rw [(approxBsccTighten_apply b s').1, (approxBsccTighten_apply b s').2]
    exact ⟨(hvi s').1.trans (le_max_left _ _), max_le (hvi s').2.1 hlo,
      le_min (hvi s').2.2.1 hhi, (min_le_left _ _).trans (hvi s').2.2.2⟩

/-- **Theorem 1** (`3_mean_payoff.tex`): `approxBscc` returns sound bounds in `[0, 1]`
enclosing `bsccStationary κ hR` for arbitrary `initGuess`, `steps`, `tighten`, and `order`. -/
theorem approxBscc_correct [Nonempty S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hR : IsBSCC κ Set.univ)
    (initGuess : S → S → ℝ) (steps : S → ℕ) (tighten : Bool) (order : List S) :
    let res := approxBscc κ initGuess steps tighten order
    ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ bsccStationary κ hR s ∧
      bsccStationary κ hR s ≤ res.2 s ∧ res.2 s ≤ 1 := by
  have hinit : ∀ s : S, 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ bsccStationary κ hR s ∧
      bsccStationary κ hR s ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := fun s ↦ by
    have hprob := isProbDist_bsccStationary κ hR
    exact ⟨le_rfl, hprob.nonneg s, (Finset.single_le_sum (fun s' _ ↦ hprob.nonneg s')
      (Finset.mem_univ s)).trans_eq hprob.sum_eq_one, le_rfl⟩
  have hfold : ∀ (ord : List S) (bounds : (S → ℝ) × (S → ℝ)),
      (∀ s', 0 ≤ bounds.1 s' ∧ bounds.1 s' ≤ bsccStationary κ hR s' ∧
        bsccStationary κ hR s' ≤ bounds.2 s' ∧ bounds.2 s' ≤ 1) →
      ∀ s', 0 ≤ (ord.foldl (approxBsccStep κ initGuess steps tighten) bounds).1 s' ∧
        (ord.foldl (approxBsccStep κ initGuess steps tighten) bounds).1 s' ≤
          bsccStationary κ hR s' ∧ bsccStationary κ hR s' ≤
          (ord.foldl (approxBsccStep κ initGuess steps tighten) bounds).2 s' ∧
        (ord.foldl (approxBsccStep κ initGuess steps tighten) bounds).2 s' ≤ 1 := by
    intro ord; induction ord with
    | nil => exact fun _ hb ↦ hb
    | cons a _ ih =>
      intro bounds hb; exact ih _ (approxBsccStep_sound κ hR initGuess steps tighten hb a)
  rw [approxBscc_def]; exact hfold order (fun _ ↦ 0, fun _ ↦ 1) hinit

private theorem foldl_approxBsccStep_mem_bounds [Nonempty S]
    (κ : Kernel S S) (initGuess : S → S → ℝ) (steps : S → ℕ) (tighten : Bool)
    (order : List S) (bounds : (S → ℝ) × (S → ℝ)) {s : S} (hs : s ∈ order) :
    minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) ≤
        (order.foldl (approxBsccStep κ initGuess steps tighten) bounds).1 s ∧
      (order.foldl (approxBsccStep κ initGuess steps tighten) bounds).2 s ≤
        maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) := by
  induction order generalizing bounds with
  | nil => cases hs
  | cons a rest ih =>
    rcases List.mem_cons.mp hs with rfl | hrest
    · have hlo : minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) ≤
          (approxBsccViStep κ initGuess steps bounds s).1 s := by
        rw [(approxBsccViStep_apply_self _ _ _ _ _).1]; exact le_max_right _ _
      have hhi : (approxBsccViStep κ initGuess steps bounds s).2 s ≤
          maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) := by
        rw [(approxBsccViStep_apply_self _ _ _ _ _).2]; exact min_le_right _ _
      have hstep : minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) ≤
          (approxBsccStep κ initGuess steps tighten bounds s).1 s ∧
          (approxBsccStep κ initGuess steps tighten bounds s).2 s ≤
          maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) := by
        rw [approxBsccStep_def]; cases tighten
        · exact ⟨hlo, hhi⟩
        · exact ⟨hlo.trans (approxBsccTighten_mono _ s).1,
            (approxBsccTighten_mono _ s).2.trans hhi⟩
      have hfold := foldl_approxBsccStep_mono κ initGuess steps tighten rest
        (approxBsccStep κ initGuess steps tighten bounds s) s
      exact ⟨hstep.1.trans hfold.1, hfold.2.trans hstep.2⟩
    · exact ih (approxBsccStep κ initGuess steps tighten bounds a) hrest

/-- Concrete $\varepsilon$-stopping termination and precision: on an aperiodic single-BSCC
chain, choosing for each state `s` the least `steps s` where
$\max \Delta_m - \min \Delta_m < \varepsilon$ guarantees $u(s) - l(s) \le \varepsilon$. -/
theorem approxBscc_eps_termination_and_precision [Nonempty S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hAp : κ.IsAperiodic) (hR : IsBSCC κ Set.univ)
    (initGuess : S → S → ℝ) (tighten : Bool) {order : List S} (horder : ∀ s : S, s ∈ order)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ steps : S → ℕ,
      (∀ s : S, maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) -
          minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) < ε ∧
        ∀ m < steps s, ε ≤ maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) m -
          minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) m) ∧
      let res := approxBscc κ initGuess steps tighten order
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ bsccStationary κ hR s ∧
        bsccStationary κ hR s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  classical
  have hex (s : S) : ∃ m : ℕ, maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) m -
        minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) m < ε := by
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (tendsto_maxDelta_sub_minDelta_zero_bscc κ hAp hR
      (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s)) ε hε
    exact ⟨m, by have := (abs_lt.mp (hm m le_rfl)).2; linarith⟩
  let steps (s : S) : ℕ := Nat.find (hex s)
  refine ⟨steps, fun s ↦ ⟨Nat.find_spec (hex s), fun m hm ↦ not_lt.mp (Nat.find_min (hex s) hm)⟩,
    fun s ↦ ?_⟩
  have hcorr := approxBscc_correct κ hR initGuess steps tighten order s
  have hbounds := foldl_approxBsccStep_mem_bounds κ initGuess steps tighten order
    (fun _ ↦ 0, fun _ ↦ 1) (horder s)
  have hgap := Nat.find_spec (hex s)
  refine ⟨hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2, ?_⟩
  rw [approxBscc_def]; linarith [hbounds.1, hbounds.2]

/-- Single-state memory-saving bound computation (`rem:space`). -/
noncomputable def approxBsccSingle [Nonempty S]
    (κ : Kernel S S) (initGuess : S → ℝ) (m : ℕ) (s : S) : ℝ × ℝ :=
  (max 0 (minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) initGuess m),
   min 1 (maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) initGuess m))

theorem approxBsccSingle_apply [Nonempty S] (κ : Kernel S S) (initGuess : S → ℝ) (m : ℕ) (s : S) :
    approxBsccSingle κ initGuess m s =
      (max 0 (minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) initGuess m),
       min 1 (maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) initGuess m)) := by rfl

/-- **Remark 1** (`rem:space`): Disabling tightening (`tighten := false`) preserves soundness,
achieves `u s - l s ≤ ε` whenever `maxDelta - minDelta < ε`, and agrees entrywise on
duplicate-free orders with `approxBsccSingle`. -/
theorem approxBsccMemorySaving_correct [Nonempty S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (hR : IsBSCC κ Set.univ)
    (initGuess : S → S → ℝ) (steps : S → ℕ) (order : List S) :
    let res := approxBscc κ initGuess steps false order
    (∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ bsccStationary κ hR s ∧
      bsccStationary κ hR s ≤ res.2 s ∧ res.2 s ≤ 1) ∧
    (∀ s ∈ order, ∀ {ε : ℝ},
      maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) -
        minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s) < ε →
      res.2 s - res.1 s ≤ ε) ∧
    (order.Nodup → ∀ s ∈ order,
      res.1 s = (approxBsccSingle κ (initGuess s) (steps s) s).1 ∧
      res.2 s = (approxBsccSingle κ (initGuess s) (steps s) s).2) := by
  refine ⟨approxBscc_correct κ hR initGuess steps false order, fun s hs ε hε ↦ ?_, ?_⟩
  · have hbounds := foldl_approxBsccStep_mem_bounds κ initGuess steps false order
      (fun _ ↦ 0, fun _ ↦ 1) hs
    rw [approxBscc_def]; linarith [hbounds.1, hbounds.2]
  · intro hnodup s hs
    have hstep_ne (a : S) (b : (S → ℝ) × (S → ℝ)) (hne : s ≠ a) :
        (approxBsccStep κ initGuess steps false b a).1 s = b.1 s ∧
        (approxBsccStep κ initGuess steps false b a).2 s = b.2 s := by
      rw [approxBsccStep_def]; exact approxBsccViStep_apply_ne _ _ _ _ hne
    have hfold_ne : ∀ (ord : List S) (b : (S → ℝ) × (S → ℝ)), s ∉ ord →
        (ord.foldl (approxBsccStep κ initGuess steps false) b).1 s = b.1 s ∧
        (ord.foldl (approxBsccStep κ initGuess steps false) b).2 s = b.2 s := by
      intro ord; induction ord with
      | nil => exact fun _ _ ↦ ⟨rfl, rfl⟩
      | cons a rest ih =>
        intro b hnot
        have hstep := hstep_ne a b fun h ↦ hnot (by simp [h])
        have hih := ih (approxBsccStep κ initGuess steps false b a) fun h ↦ hnot (by simp [h])
        exact ⟨hih.1.trans hstep.1, hih.2.trans hstep.2⟩
    have hfold_mem : ∀ (ord : List S) (b : (S → ℝ) × (S → ℝ)), ord.Nodup → s ∈ ord →
        (ord.foldl (approxBsccStep κ initGuess steps false) b).1 s = max (b.1 s)
          (minDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s)) ∧
        (ord.foldl (approxBsccStep κ initGuess steps false) b).2 s = min (b.2 s)
          (maxDelta κ (({s} : Set S).indicator (fun _ ↦ 1)) (initGuess s) (steps s)) := by
      intro ord; induction ord with
      | nil => intro _ _ h; cases h
      | cons a rest ih =>
        intro b hnd hmem; rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp hmem with rfl | hrest
        · rw [List.foldl_cons]
          have hnot := hfold_ne rest (approxBsccStep κ initGuess steps false b s) hnd.1
          simp only [approxBsccStep_def, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
          rw [hnot.1, hnot.2, (approxBsccViStep_apply_self _ _ _ _ _).1,
            (approxBsccViStep_apply_self _ _ _ _ _).2]; exact ⟨rfl, rfl⟩
        · have hstep := hstep_ne a b fun h ↦ hnd.1 (h ▸ hrest)
          have hres := ih (approxBsccStep κ initGuess steps false b a) hnd.2 hrest
          rw [hstep.1, hstep.2] at hres; exact hres
    simpa [approxBscc_def, approxBsccSingle_apply] using
      hfold_mem order (fun _ ↦ 0, fun _ ↦ 1) hnodup hs

end ApproxBscc

/-! ### 4. Joint Non-Vacuity Witness on a 2-State Aperiodic BSCC -/

section Witness

/-- 2-state Markov transition PMF with rows `(1/2, 1/2)` and `(1/3, 2/3)`. -/
noncomputable def twoStateBSCCPMF (s : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype
    (fun s' : Fin 2 ↦
      if s = 0 then ENNReal.ofReal (1 / 2)
      else if s' = 0 then ENNReal.ofReal (1 / 3) else ENNReal.ofReal (2 / 3))
    (by
      fin_cases s <;> rw [Fin.sum_univ_two] <;> dsimp only
      · simp only [Fin.ext_iff, Fin.val_zero, ↓reduceIte]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      · simp only [Fin.ext_iff, Fin.val_zero, one_ne_zero, ↓reduceIte]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- Genuine nontrivial 2-state aperiodic BSCC Markov kernel on `Fin 2`. -/
noncomputable def twoStateBSCCKernel : Kernel (Fin 2) (Fin 2) := Kernel.ofPMF twoStateBSCCPMF

instance instIsMarkovKernelTwoStateBSCCKernel : IsMarkovKernel twoStateBSCCKernel := by
  change IsMarkovKernel (Kernel.ofPMF twoStateBSCCPMF); infer_instance

theorem transProb_twoStateBSCCKernel (s s' : Fin 2) :
    transProb twoStateBSCCKernel s s' =
      if s = 0 then (1 / 2 : ℝ) else if s' = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ) := by
  rw [twoStateBSCCKernel, transProb_ofPMF, twoStateBSCCPMF, PMF.ofFintype_apply]
  fin_cases s <;> fin_cases s' <;> simp; norm_num

theorem isBSCC_twoStateBSCCKernel : IsBSCC twoStateBSCCKernel Set.univ := by
  rw [isBSCC_iff, isSCC_iff, isStronglyConnectedSet_iff]
  refine ⟨⟨⟨⟨0, Set.mem_univ 0⟩, fun s _ s' _ ↦ ?_⟩,
    fun C' _ hsub ↦ Set.univ_subset_iff.mp hsub⟩, by rw [Kernel.isClosedSet_def]; simp⟩
  rw [posReaches_iff]; refine ⟨1, Nat.one_pos, ?_⟩
  rw [pow_one, twoStateBSCCKernel, Kernel.ofPMF_apply_singleton, twoStateBSCCPMF,
    PMF.ofFintype_apply]
  fin_cases s <;> fin_cases s' <;> simp

theorem isAperiodic_twoStateBSCCKernel : twoStateBSCCKernel.IsAperiodic := by
  refine Kernel.isAperiodic_iff.mpr fun x ↦ Kernel.period_eq_one_of_pos_apply ?_
  rw [twoStateBSCCKernel, Kernel.ofPMF_apply_singleton, twoStateBSCCPMF, PMF.ofFintype_apply]
  fin_cases x <;> simp

theorem bsccStationary_twoStateBSCCKernel (s : Fin 2) :
    bsccStationary twoStateBSCCKernel isBSCC_twoStateBSCCKernel s =
      if s = 0 then (2 / 5 : ℝ) else (3 / 5 : ℝ) := by
  have hpi : bsccStationary twoStateBSCCKernel isBSCC_twoStateBSCCKernel =
      fun x : Fin 2 ↦ if x = 0 then (2 / 5 : ℝ) else (3 / 5 : ℝ) := by
    symm
    refine eq_bsccStationary_of_isProbDist_of_isStationaryMeasure isBSCC_twoStateBSCCKernel
      ?_ ?_ (fun x hx ↦ absurd (Set.mem_univ x) hx)
    · rw [isProbDist_iff]
      exact ⟨fun x ↦ by fin_cases x <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
    · rw [isStationaryMeasure_iff]; ext x
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      simp_rw [transMatrix_apply, transProb_twoStateBSCCKernel]
      fin_cases x <;> norm_num
  exact congr_fun hpi s

/-- Joint non-vacuity witness: `twoStateBSCCKernel` satisfies all Theorem 1 and aperiodicity
hypotheses, has stationary distribution `(2/5, 3/5)`, and 1-step `approxBscc` with tightening
produces explicit nontrivial bounds `[1/3, 1/2]` and `[1/2, 2/3]` of width `1/6`. -/
theorem twoStateBSCC_approxBscc_witness :
    IsBSCC twoStateBSCCKernel Set.univ ∧ twoStateBSCCKernel.IsAperiodic ∧
    bsccStationary twoStateBSCCKernel isBSCC_twoStateBSCCKernel 0 = 2 / 5 ∧
    bsccStationary twoStateBSCCKernel isBSCC_twoStateBSCCKernel 1 = 3 / 5 ∧
    let res := approxBscc twoStateBSCCKernel (fun _ _ ↦ 0) (fun _ ↦ 1) true [0, 1]
    res.1 0 = 1 / 3 ∧ res.2 0 = 1 / 2 ∧ res.1 1 = 1 / 2 ∧ res.2 1 = 2 / 3 ∧
    (∀ s : Fin 2, res.1 s ≤ bsccStationary twoStateBSCCKernel isBSCC_twoStateBSCCKernel s ∧
      bsccStationary twoStateBSCCKernel isBSCC_twoStateBSCCKernel s ≤ res.2 s ∧
      res.2 s - res.1 s ≤ 1 / 6) := by
  have hdelta (t s' : Fin 2) :
      meanPayoffDelta twoStateBSCCKernel (({t} : Set (Fin 2)).indicator (fun _ ↦ 1)) 0 1 s' =
        transProb twoStateBSCCKernel s' t := by
    rw [meanPayoffDelta_succ, expectedStep_apply]
    simp only [meanPayoffDelta_zero, expectedStep_apply, mul_zero, Finset.sum_const_zero,
      add_zero, sub_zero, Pi.zero_apply]
    refine (Finset.sum_eq_single t (fun x _ hx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ t) h)).trans
      (by simp)
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx), mul_zero]
  have hminmax (t : Fin 2) :
      (minDelta twoStateBSCCKernel (({t} : Set (Fin 2)).indicator (fun _ ↦ 1)) 0 1 =
          if t = 0 then (1 / 3 : ℝ) else (1 / 2 : ℝ)) ∧
        (maxDelta twoStateBSCCKernel (({t} : Set (Fin 2)).indicator (fun _ ↦ 1)) 0 1 =
          if t = 0 then (1 / 2 : ℝ) else (2 / 3 : ℝ)) := by
    fin_cases t <;> constructor
    · rw [minDelta_def]; exact le_antisymm
        ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq
          (by rw [hdelta, transProb_twoStateBSCCKernel]; rfl))
        (Finset.le_inf' Finset.univ_nonempty _ fun s' _ ↦ by
          fin_cases s' <;> rw [hdelta, transProb_twoStateBSCCKernel] <;> norm_num)
    · rw [maxDelta_def]; exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun s' _ ↦ by
        fin_cases s' <;> rw [hdelta, transProb_twoStateBSCCKernel] <;> norm_num)
        ((by rw [hdelta, transProb_twoStateBSCCKernel]; norm_num : (1 / 2 : ℝ) ≤ _).trans
          (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2))))
    · rw [minDelta_def]; exact le_antisymm
        ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq
          (by rw [hdelta, transProb_twoStateBSCCKernel]; rfl))
        (Finset.le_inf' Finset.univ_nonempty _ fun s' _ ↦ by
          fin_cases s' <;> rw [hdelta, transProb_twoStateBSCCKernel] <;> norm_num)
    · rw [maxDelta_def]; exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun s' _ ↦ by
        fin_cases s' <;> rw [hdelta, transProb_twoStateBSCCKernel] <;> norm_num)
        ((by rw [hdelta, transProb_twoStateBSCCKernel]; norm_num : (2 / 3 : ℝ) ≤ _).trans
          (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2))))
  have h0' : (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl
  have hstep_true (b : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (s : Fin 2) :
      approxBsccStep twoStateBSCCKernel (fun _ _ ↦ 0) (fun _ ↦ 1) true b s =
        approxBsccTighten (approxBsccViStep twoStateBSCCKernel (fun _ _ ↦ 0) (fun _ ↦ 1) b s) :=
    rfl
  have hstep0 :
      let b0 := approxBsccStep twoStateBSCCKernel (fun _ _ ↦ 0) (fun _ ↦ 1) true
        (fun _ ↦ 0, fun _ ↦ 1) 0
      b0.1 0 = 1 / 3 ∧ b0.2 0 = 1 / 2 ∧ b0.1 1 = 1 / 2 ∧ b0.2 1 = 2 / 3 := by
    dsimp only; simp_rw [hstep_true (fun _ ↦ 0, fun _ ↦ 1) 0, (approxBsccTighten_apply _ _).1,
      (approxBsccTighten_apply _ _).2, Fin.sum_univ_two,
      (approxBsccViStep_apply_self _ _ _ _ _).1, (approxBsccViStep_apply_self _ _ _ _ _).2,
      (approxBsccViStep_apply_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0)).1,
      (approxBsccViStep_apply_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0)).2,
      h0', (hminmax 0).1, (hminmax 0).2]
    norm_num
  have hres :
      let res := approxBscc twoStateBSCCKernel (fun _ _ ↦ 0) (fun _ ↦ 1) true [0, 1]
      res.1 0 = 1 / 3 ∧ res.2 0 = 1 / 2 ∧ res.1 1 = 1 / 2 ∧ res.2 1 = 2 / 3 := by
    dsimp only; rw [approxBscc_def, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    set b0 := approxBsccStep twoStateBSCCKernel (fun _ _ ↦ 0) (fun _ ↦ 1) true
      (fun _ ↦ 0, fun _ ↦ 1) 0
    obtain ⟨h01, h02, h11, h12⟩ := hstep0
    simp_rw [hstep_true b0 1, (approxBsccTighten_apply _ _).1, (approxBsccTighten_apply _ _).2,
      Fin.sum_univ_two,
      (approxBsccViStep_apply_ne _ _ _ _ (by decide : (0 : Fin 2) ≠ 1)).1,
      (approxBsccViStep_apply_ne _ _ _ _ (by decide : (0 : Fin 2) ≠ 1)).2,
      (approxBsccViStep_apply_self _ _ _ _ _).1, (approxBsccViStep_apply_self _ _ _ _ _).2,
      h0', (hminmax 1).1, (hminmax 1).2, h01, h02, h11, h12]
    norm_num
  refine ⟨isBSCC_twoStateBSCCKernel, isAperiodic_twoStateBSCCKernel,
    by rw [bsccStationary_twoStateBSCCKernel]; norm_num,
    by rw [bsccStationary_twoStateBSCCKernel]; norm_num,
    hres.1, hres.2.1, hres.2.2.1, hres.2.2.2, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [bsccStationary_twoStateBSCCKernel, hres.1, hres.2.1]; norm_num
  · rw [bsccStationary_twoStateBSCCKernel, hres.2.2.1, hres.2.2.2]; norm_num

end Witness

end Papers.arxiv_2301_08137
