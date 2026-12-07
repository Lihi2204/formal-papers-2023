module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v3), https://arxiv.org/abs/2306.00196v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.ContinuousDisagreement

import PaperLib.Probability.MarkovChain.CesaroLimit

/-!
# Main Continuous-Time Optimality Theorem (`FTVA-CT`, Theorem 2)

This module formalizes the main conversion-loss and optimality-gap theorems for Algorithm 2
(`FTVA-CT`) from Section 5 and Appendix D of `arXiv:2306.00196v3`, building on
`ContinuousDisagreement`:

1. **Conversion loss & Rate-independent Theorem 2:**
   `singleArmRewardWithInit_sub_ftvaCTAverageReward_le_ctExpectedStateDisagree`,
   `singleArmRewardWithInit_sub_ftvaCTAverageReward_le_div_sqrt`,
   `singleArmAverageReward_sub_ftvaCTAverageReward_le`,
   `singleArmAverageReward_sub_ftvaCTAverageReward_le_of_inter`,
   `nArmAverageReward_sub_ftvaCTAverageReward_le_of_isCTSingleArmLPOptimal`, and
   `exists_ftvaCTStationaryDist_optimality_gap_le`.
2. **Unichain-free Appendix D counterparts:**
   `nArmAverageReward_sub_ftvaCTAverageReward_le_without_unichain` and
   `exists_ftvaCTStationaryDist_of_realInit_without_unichain`.
3. **Eq. `(14)` Cesàro time-average Theorem 2 and Appendix D:**
   `ftvaCTTrajectoryDist`, `ftvaCTRealTrajectoryDist`,
   `isCTNArmTrajectoryDist_ftvaCTRealTrajectoryDist`,
   `exists_ftvaCTStationaryDist_tendsto_cesaroAvg`,
   `exists_ftvaCTTrajectoryDist_optimality_gap_le`, and
   `exists_ftvaCTTrajectoryDist_of_realInit_without_unichain`.
4. **Unconditional non-vacuity witness:** `exists_theorem2_ct_witness` constructs a concrete
   2-state continuous-time restless bandit and verifies all hypotheses of Theorem 2 simultaneously.
-/

public section

namespace Papers.arxiv_2306_00196

open MeasureTheory ProbabilityTheory Filter Topology Matrix

section CTGeneratorDriftAndTheorem2
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- **Equation `(31)` (`CT-proof-neurips23f.tex:97`, conversion loss bounded by expected state
and action disagreements):** for any stationary `FTVA-CT` distribution `μ`,
$V_1^{\bar{\pi}} - V_N^{\mathrm{FTVA\text{-}CT}(\bar{\pi})} \le \frac{2 r_{\max}}{N}
(\mathbb{E}[N - |\mathcal{G}(\infty)|] + \frac{1}{2}\sqrt{N})$. -/
theorem singleArmRewardWithInit_sub_ftvaCTAverageReward_le_ctExpectedStateDisagree {N B : ℕ}
    (hN : 0 < N) {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} (hν : IsProbDist ν) {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ))
    (hbud : ∑ s : S, ν s * π s 1 = α) (r : S → Fin 2 → ℝ)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    singleArmRewardWithInit r π ν - ftvaAverageReward r π sel μ ≤
      (2 * maxAbsReward r / (N : ℝ)) *
        (ctExpectedStateDisagree μ + Real.sqrt (N : ℝ) / 2) := by
  have hloss :
      singleArmRewardWithInit r π ν - ftvaAverageReward r π sel μ ≤
        (2 * maxAbsReward r / (N : ℝ)) * expectedBadArms π sel μ := by
    rw [← sum_virtual_reward_eq_singleArmRewardWithInit hN r hν hπ hμ.sum_real_eq_prodStateDist,
      ftvaAverageReward_def, ← mul_sub, ← Finset.sum_sub_distrib]
    have hrew :
        (2 * maxAbsReward r / (N : ℝ)) * expectedBadArms π sel μ =
          (1 / (N : ℝ)) *
            ∑ ssHat : (Fin N → S) × (Fin N → S),
              μ ssHat *
                ∑ aHat : Fin N → Fin 2,
                  virtualActionDist π ssHat.2 aHat *
                    (2 * maxAbsReward r *
                      (((Finset.univ.filter fun i : Fin N ↦
                        (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠
                          (ssHat.2 i, aHat i)).card : ℕ) : ℝ)) := by
      rw [expectedBadArms_def, div_eq_mul_one_div, mul_comm (2 * maxAbsReward r) (1 / (N : ℝ)),
        mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
      rw [← mul_assoc, mul_comm (2 * maxAbsReward r) (μ ssHat), mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun aHat _ ↦ by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ssHat _ ↦ ?_) (by positivity)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun aHat _ ↦ ?_)
      (hμ.isProbDist.nonneg ssHat)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ ((isProbDist_virtualActionDist hπ ssHat.2).nonneg aHat)
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hbad : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) = (ssHat.2 i, aHat i)
    · simp only [ne_eq, hbad, not_true_eq_false, ite_false, Nat.cast_zero, mul_zero]
      obtain ⟨hs, ha⟩ := Prod.ext_iff.mp hbad
      dsimp only at hs ha
      rw [hs, ha, sub_self]
    · simp only [ne_eq, hbad, not_false_eq_true, ite_true, Nat.cast_one, mul_one]
      exact ctReward_sub_le_two_mul_maxAbsReward r (ssHat.2 i) (aHat i)
        (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i)
  have hbad_le :
      expectedBadArms π sel μ ≤ ctExpectedStateDisagree μ + Real.sqrt (N : ℝ) / 2 :=
    (expectedBadArms_le_ctExpectedStateDisagree_add_avgDisagreeRate hπ hsel hμ.isProbDist
      hμ.sum_real_eq_prodStateDist).trans
      (add_le_add_right (avgDisagreeRate_le_half_sqrt hν hπ hbud hB) _)
  have hrmax : 0 ≤ maxAbsReward r := maxAbsReward_nonneg r
  exact hloss.trans (mul_le_mul_of_nonneg_left hbad_le (by positivity))

/-- **Rate-independent Theorem 2 (Eq. (20)) & Appendix D:**
for any stationary policy `π` with `HasCTFiniteSyncTime hG hπ` and relaxed budget constraint
$\sum_s \nu(s) \pi(s, 1) = \alpha$ where $B = \alpha N$,
$V_1^{\bar{\pi}, \nu} - V_N^{\mathrm{FTVA\text{-}CT}(\bar{\pi})} \le \frac{r_{\max}(1 + 2 g_{\max}
\overline{\tau}^{\mathrm{sync}}_{\max})}{\sqrt{N}}$. -/
theorem singleArmRewardWithInit_sub_ftvaCTAverageReward_le_div_sqrt {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (hSync : HasCTFiniteSyncTime hG hπ) {ν : S → ℝ}
    (hν : IsProbDist ν) {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ))
    (hbud : ∑ s : S, ν s * π s 1 = α) (r : S → Fin 2 → ℝ)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    singleArmRewardWithInit r π ν - ftvaAverageReward r π sel μ ≤
      maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hG hπ) /
        Real.sqrt (N : ℝ) := by
  have h1 := singleArmRewardWithInit_sub_ftvaCTAverageReward_le_ctExpectedStateDisagree
    hN hπ hν hB hbud r hsel hμ
  have h2 := ctExpectedStateDisagree_le_maxExitRate_mul_ctMaxMeanSyncTime_mul_sqrt
    hG hπ hSync hν hB hbud hsel hμ
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos_real
  have hN_eq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    (Real.mul_self_sqrt hN_pos_real.le).symm
  have hrmax : 0 ≤ maxAbsReward r := maxAbsReward_nonneg r
  let C := maxExitRate G * ctMaxMeanSyncTime hG hπ
  calc singleArmRewardWithInit r π ν - ftvaAverageReward r π sel μ
      ≤ (2 * maxAbsReward r / (N : ℝ)) * (ctExpectedStateDisagree μ + Real.sqrt (N : ℝ) / 2) := h1
    _ ≤ (2 * maxAbsReward r / (N : ℝ)) * (C * Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (maxAbsReward r * (1 + 2 * C) * Real.sqrt (N : ℝ)) /
          (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
        rw [← hN_eq]; ring
    _ = maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hG hπ) /
          Real.sqrt (N : ℝ) := by
        dsimp only [C]
        rw [mul_div_mul_right _ (Real.sqrt (N : ℝ)) hsqrt_pos.ne']
        ring

/-- **Theorem 2, Part 1 (Eq. (20)):**
under the single-armed unichain assumption `IsCTUnichainMDP G` (requiring NO Synchronization
Assumption and NO uniformization rate parameter), for any single-armed policy `π` satisfying
$\mathrm{ctSingleArmActiveRate} = \alpha$ where $B = \alpha N$,
$V_1^{\bar{\pi}} - V_N^{\mathrm{FTVA\text{-}CT}(\bar{\pi})} \le \frac{r_{\max}(1 + 2 g_{\max}
\overline{\tau}^{\mathrm{sync}}_{\max})}{\sqrt{N}}$. -/
theorem singleArmAverageReward_sub_ftvaCTAverageReward_le {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hU : IsCTUnichainMDP G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {α : ℝ}
    (hbud : ctSingleArmActiveRate (hU.isCTUnichainPolicy hπ) = α) (hB : (B : ℝ) = α * (N : ℝ))
    (r : S → Fin 2 → ℝ)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVACTStationaryDist G π (ctPolicyStationary (hU.isCTUnichainPolicy hπ)) sel μ) :
    ctSingleArmAverageReward r (hU.isCTUnichainPolicy hπ) - ftvaAverageReward r π sel μ ≤
      maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hU.1 hπ) /
        Real.sqrt (N : ℝ) := by
  have hSync : HasCTFiniteSyncTime hU.1 hπ := hasCTFiniteSyncTime_of_isCTUnichainMDP hU hπ
  have h0_pos := ctCanonicalRate_pos G
  have h0_le := maxExitRate_le_ctCanonicalRate G
  have hrew :
      ctSingleArmAverageReward r (hU.isCTUnichainPolicy hπ) =
        singleArmRewardWithInit r π (ctPolicyStationary (hU.isCTUnichainPolicy hπ)) := by
    rw [ctSingleArmAverageReward_eq_singleArmAverageReward r hU.1 hπ h0_pos h0_le
        (hU.isCTUnichainPolicy hπ),
      singleArmAverageReward_eq_singleArmRewardWithInit,
      ctPolicyStationary_eq_policyStationary hU.1 hπ h0_pos h0_le
        (hU.isCTUnichainPolicy hπ)]
  have hbud' : ∑ s : S, ctPolicyStationary (hU.isCTUnichainPolicy hπ) s * π s 1 = α := by
    rw [← hbud, ctSingleArmActiveRate_eq_singleArmActiveRate hU.1 hπ h0_pos h0_le
        (hU.isCTUnichainPolicy hπ),
      singleArmActiveRate_eq_sum_stationary,
      ctPolicyStationary_eq_policyStationary hU.1 hπ h0_pos h0_le
        (hU.isCTUnichainPolicy hπ)]
  rw [hrew]
  exact singleArmRewardWithInit_sub_ftvaCTAverageReward_le_div_sqrt hN hU.1 hπ hSync
    (isProbDist_ctPolicyStationary (hU.isCTUnichainPolicy hπ)) hB hbud' r hsel hμ

/-- **Theorem 2 & Appendix D (intersecting-recurrent-classes):**
without all-policy `IsCTUnichainMDP G`, if `π` and a constant-`a₀` policy are unichain with
intersecting recurrent classes and `π` plays `a₀` with positive probability at some state in its
recurrent class, then `FTVA-CT(π)` achieves conversion loss at most
$r_{\max}(1 + 2 g_{\max} \overline{\tau}^{\mathrm{sync}}_{\max}) / \sqrt{N}$. -/
theorem singleArmAverageReward_sub_ftvaCTAverageReward_le_of_inter {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {a₀ : Fin 2} (hUπ : IsCTUnichainPolicy G π)
    (hUa₀ : IsCTUnichainPolicy G (deterministicPolicyMatrix fun _ ↦ a₀))
    {sA : S} (hsA : sA ∈ ctUniqueClosedClass hUπ) (ha₀ : 0 < π sA a₀)
    (hInter : (ctUniqueClosedClass hUπ ∩ ctUniqueClosedClass hUa₀).Nonempty)
    {α : ℝ} (hbud : ctSingleArmActiveRate hUπ = α) (hB : (B : ℝ) = α * (N : ℝ))
    (r : S → Fin 2 → ℝ)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVACTStationaryDist G π (ctPolicyStationary hUπ) sel μ) :
    ctSingleArmAverageReward r hUπ - ftvaAverageReward r π sel μ ≤
      maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hG hπ) /
        Real.sqrt (N : ℝ) := by
  have hSync := hasCTFiniteSyncTime_of_inter_closedClass hG hπ hUπ hUa₀ hsA ha₀ hInter
  have h0_pos := ctCanonicalRate_pos G
  have h0_le := maxExitRate_le_ctCanonicalRate G
  have hrew : ctSingleArmAverageReward r hUπ =
      singleArmRewardWithInit r π (ctPolicyStationary hUπ) := by
    rw [ctSingleArmAverageReward_eq_singleArmAverageReward r hG hπ h0_pos h0_le hUπ,
      singleArmAverageReward_eq_singleArmRewardWithInit,
      ctPolicyStationary_eq_policyStationary hG hπ h0_pos h0_le hUπ]
  have hbud' : ∑ s : S, ctPolicyStationary hUπ s * π s 1 = α := by
    rw [← hbud, ctSingleArmActiveRate_eq_singleArmActiveRate hG hπ h0_pos h0_le hUπ,
      singleArmActiveRate_eq_sum_stationary,
      ctPolicyStationary_eq_policyStationary hG hπ h0_pos h0_le hUπ]
  rw [hrew]
  exact singleArmRewardWithInit_sub_ftvaCTAverageReward_le_div_sqrt hN hG hπ hSync
    (isProbDist_ctPolicyStationary hUπ) hB hbud' r hsel hμ

/-- **Theorem 2, Part 2 (Eq. (21)):**
under the single-armed unichain assumption `IsCTUnichainMDP G`, for any optimal `LP-CT` solution
`yStar` and any valid $N$-armed continuous-time stationary joint distribution `μOpt` with budget
$B = \alpha N$,
$V_N^{\mu_{\mathrm{Opt}}} - V_N^{\mathrm{FTVA\text{-}CT}(\bar{\pi}^*)} \le
V_1^{\bar{\pi}^*} - V_N^{\mathrm{FTVA\text{-}CT}(\bar{\pi}^*)} \le
\frac{r_{\max}(1 + 2 g_{\max} \overline{\tau}^{\mathrm{sync}}_{\max})}{\sqrt{N}}$. -/
theorem nArmAverageReward_sub_ftvaCTAverageReward_le_of_isCTSingleArmLPOptimal {N B : ℕ}
    (hN : 0 < N) {G : S → Fin 2 → S → ℝ} (hU : IsCTUnichainMDP G) {r : S → Fin 2 → ℝ}
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : S × Fin 2 → ℝ}
    (hyStar : IsCTSingleArmLPOptimal G r α yStar)
    {μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμOpt : IsCTNArmStationaryJointDist N G B μOpt)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVACTStationaryDist G (inducedSingleArmPolicy yStar)
      (ctPolicyStationary (hU.isCTUnichainPolicy
        (isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg)))
      sel μ) :
    nArmAverageReward N r μOpt - ftvaAverageReward r (inducedSingleArmPolicy yStar) sel μ ≤
        ctSingleArmAverageReward r (hU.isCTUnichainPolicy
          (isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg)) -
          ftvaAverageReward r (inducedSingleArmPolicy yStar) sel μ ∧
      ctSingleArmAverageReward r (hU.isCTUnichainPolicy
          (isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg)) -
          ftvaAverageReward r (inducedSingleArmPolicy yStar) sel μ ≤
        maxAbsReward r *
          (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hU.1
            (isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg)) /
          Real.sqrt (N : ℝ) := by
  let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
  refine ⟨?_, ?_⟩
  · have hLP := nArmAverageReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal
      hU.1 hN hB hμOpt hyStar
    rw [← ctSingleArmAverageReward_inducedSingleArmPolicy r hU hyStar.isCTSingleArmLPFeasible]
      at hLP
    linarith
  · exact singleArmAverageReward_sub_ftvaCTAverageReward_le hN hU hπOpt
      (ctSingleArmActiveRate_inducedSingleArmPolicy hU hyStar.isCTSingleArmLPFeasible)
      hB r hsel hμ

/-- Unconditional continuous-time stationary existence and $O(1/\sqrt{N})$ optimality gap under the
canonical selector `ftvaActionSelect B` in any continuous-time unichain MDP `IsCTUnichainMDP G`,
with **no Synchronization Assumption** and **no uniformization rate parameter**. -/
theorem exists_ftvaCTStationaryDist_optimality_gap_le {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hU : IsCTUnichainMDP G) {r : S → Fin 2 → ℝ}
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : S × Fin 2 → ℝ}
    (hyStar : IsCTSingleArmLPOptimal G r α yStar) :
    let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ,
      IsFTVACTStationaryDist G (inducedSingleArmPolicy yStar)
        (ctPolicyStationary (hU.isCTUnichainPolicy hπOpt))
        (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ∧
      IsCTNArmStationaryJointDist N G B
        (ftvaRealJointDist (inducedSingleArmPolicy yStar)
          (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ) ∧
      ∀ μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsCTNArmStationaryJointDist N G B μOpt →
          nArmAverageReward N r μOpt -
              ftvaAverageReward r (inducedSingleArmPolicy yStar)
                (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ≤
            maxAbsReward r *
              (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hU.1 hπOpt) /
              Real.sqrt (N : ℝ) := by
  let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
  have hfe : IsSingleArmLPFeasible (uniformizedKernel G (ctCanonicalRate G)) α yStar :=
    (isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel hU.1
      (ctCanonicalRate_ne_zero G) α yStar).mp hyStar.isCTSingleArmLPFeasible
  have hBN : B ≤ N := budget_le_arms_ct
    (isProbDist_inducedStateDist hfe) hπOpt
    (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hfe) hB
  have hsel :
      ∀ s sHat : Fin N → S, ∀ aHat, IsFTVAActionSelection B aHat (ftvaActionSelect B aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  obtain ⟨μ, hμ⟩ := exists_isFTVACTStationaryDist_ctPolicyStationary hU.1 hπOpt
    (hU.isCTUnichainPolicy hπOpt) (fun _ _ aHat ↦ ftvaActionSelect B aHat)
  refine ⟨μ, hμ, isCTNArmStationaryJointDist_ftvaRealJointDist hU.1 hπOpt hsel hμ,
    fun μOpt hμOpt ↦ ?_⟩
  obtain ⟨h1, h2⟩ := nArmAverageReward_sub_ftvaCTAverageReward_le_of_isCTSingleArmLPOptimal
    hN hU hB hyStar hμOpt hsel hμ
  exact h1.trans h2

/-- **Appendix D (unichain-free continuous-time Theorem 2):**
for any continuous-time rate kernel `G` (without `IsCTUnichainMDP G`), if `yStar` is optimal for
`LP-CT` and `inducedSingleArmPolicy yStar` has `HasCTFiniteSyncTime`, then initializing virtual
states with `inducedStateDist yStar` achieves the same $O(1/\sqrt{N})$ optimality gap. -/
theorem nArmAverageReward_sub_ftvaCTAverageReward_le_without_unichain {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {r : S → Fin 2 → ℝ}
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : S × Fin 2 → ℝ}
    (hyStar : IsCTSingleArmLPOptimal G r α yStar)
    (hSync : HasCTFiniteSyncTime hG
      (isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg))
    {μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμOpt : IsCTNArmStationaryJointDist N G B μOpt)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsFTVACTStationaryDist G (inducedSingleArmPolicy yStar) (inducedStateDist yStar)
      sel μ) :
    nArmAverageReward N r μOpt - ftvaAverageReward r (inducedSingleArmPolicy yStar) sel μ ≤
        singleArmRewardWithInit r (inducedSingleArmPolicy yStar) (inducedStateDist yStar) -
          ftvaAverageReward r (inducedSingleArmPolicy yStar) sel μ ∧
      singleArmRewardWithInit r (inducedSingleArmPolicy yStar) (inducedStateDist yStar) -
          ftvaAverageReward r (inducedSingleArmPolicy yStar) sel μ ≤
        maxAbsReward r *
          (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hG
            (isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg)) /
          Real.sqrt (N : ℝ) := by
  let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
  have hfe : IsSingleArmLPFeasible (uniformizedKernel G (ctCanonicalRate G)) α yStar :=
    (isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel hG
      (ctCanonicalRate_ne_zero G) α yStar).mp hyStar.isCTSingleArmLPFeasible
  refine ⟨?_, ?_⟩
  · have hLP := nArmAverageReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal
      hG hN hB hμOpt hyStar
    rw [← singleArmRewardWithInit_inducedSingleArmPolicy r hfe] at hLP
    linarith
  · exact singleArmRewardWithInit_sub_ftvaCTAverageReward_le_div_sqrt hN hG hπOpt hSync
      (isProbDist_inducedStateDist hfe) hB
      (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hfe) r hsel hμ

/-- Stationary existence from any deterministic initial real state vector `s₀ : Fin N → S` without
`IsCTUnichainMDP G` (Appendix D continuous-time counterpart). -/
theorem exists_ftvaCTStationaryDist_of_realInit_without_unichain {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {r : S → Fin 2 → ℝ}
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : S × Fin 2 → ℝ}
    (hyStar : IsCTSingleArmLPOptimal G r α yStar)
    (hSync : HasCTFiniteSyncTime hG
      (isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg))
    (s₀ : Fin N → S) :
    let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ,
      IsFTVACTStationaryDist G (inducedSingleArmPolicy yStar) (inducedStateDist yStar)
        (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ∧
      IsCTNArmStationaryJointDist N G B
        (ftvaRealJointDist (inducedSingleArmPolicy yStar)
          (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ) ∧
      ∀ μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsCTNArmStationaryJointDist N G B μOpt →
          nArmAverageReward N r μOpt -
              ftvaAverageReward r (inducedSingleArmPolicy yStar)
                (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ≤
            maxAbsReward r *
              (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hG hπOpt) /
              Real.sqrt (N : ℝ) := by
  let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
  have hfe : IsSingleArmLPFeasible (uniformizedKernel G (ctCanonicalRate G)) α yStar :=
    (isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel hG
      (ctCanonicalRate_ne_zero G) α yStar).mp hyStar.isCTSingleArmLPFeasible
  have hBN : B ≤ N := budget_le_arms_ct
    (isProbDist_inducedStateDist hfe) hπOpt
    (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hfe) hB
  have hsel :
      ∀ s sHat : Fin N → S, ∀ aHat, IsFTVAActionSelection B aHat (ftvaActionSelect B aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  have hgen :
      inducedStateDist yStar ᵥ* ctPolicyGenerator G (inducedSingleArmPolicy yStar) = 0 := by
    have hstat := isStationaryMeasure_inducedStateDist hfe
    exact (isStationaryMeasure_mdpPolicyTransitionMatrix_uniformizedKernel_iff
      hG hπOpt (ctCanonicalRate_ne_zero G) (inducedStateDist yStar)).mp hstat
  obtain ⟨μ, hμ⟩ := exists_isFTVACTStationaryDist_of_realInit hG hπOpt
    (isProbDist_inducedStateDist hfe) hgen (fun _ _ aHat ↦ ftvaActionSelect B aHat) s₀
  refine ⟨μ, hμ, isCTNArmStationaryJointDist_ftvaRealJointDist hG hπOpt hsel hμ,
    fun μOpt hμOpt ↦ ?_⟩
  obtain ⟨h1, h2⟩ := nArmAverageReward_sub_ftvaCTAverageReward_le_without_unichain hN hG hB
    hyStar hSync hμOpt hsel hμ
  exact h1.trans h2
end CTGeneratorDriftAndTheorem2

/-! ### Unconditional Joint Non-Vacuity Witness for Theorem 2 -/

section Theorem2Witness
/-- Concrete 2-state continuous-time rate kernel with symmetric unit flip rates
(`G 0 a 1 = 1`, `G 1 a 0 = 1`, `G s a s = -1`). -/
@[expose]
def demoCTRBKernel (s : Fin 2) (_a : Fin 2) (s' : Fin 2) : ℝ :=
  if s = s' then -1 else 1

@[simp, grind =]
lemma demoCTRBKernel_apply (s a s' : Fin 2) :
    demoCTRBKernel s a s' = if s = s' then -1 else 1 := rfl

lemma isCTMDPRateKernel_demoCTRBKernel : IsCTMDPRateKernel demoCTRBKernel := by
  refine ⟨fun s _ s' hne ↦ by simp [hne.symm], fun s _ ↦ ?_⟩
  fin_cases s <;> simp [Fin.sum_univ_two]

private lemma maxExitRate_demoCTRBKernel_le : maxExitRate demoCTRBKernel ≤ 1 := by
  rw [maxExitRate_def]
  have hsup :
      Finset.univ.sup
          (fun sa : Fin 2 × Fin 2 ↦ Real.toNNReal (ctExitRate demoCTRBKernel sa.1 sa.2)) ≤
        (1 : NNReal) := by
    refine Finset.sup_le fun sa _ ↦ ?_
    rcases sa with ⟨s, a⟩
    fin_cases s <;>
      simp [Fin.sum_univ_two]
  exact_mod_cast hsup

lemma isCTUnichainMDP_demoCTRBKernel : IsCTUnichainMDP demoCTRBKernel := by
  have hγ_pos : (0 : ℝ) < 2 := by norm_num
  have hγ_le : maxExitRate demoCTRBKernel ≤ 2 := maxExitRate_demoCTRBKernel_le.trans (by norm_num)
  rw [isCTUnichainMDP_iff_isUnichainMDP_uniformizedKernel
    isCTMDPRateKernel_demoCTRBKernel hγ_pos hγ_le]
  refine ⟨isCTMDPRateKernel_demoCTRBKernel.isMDPTransitionKernel_uniformizedKernel
    hγ_pos hγ_le, fun d ↦ ?_⟩
  let P := mdpPolicyTransitionMatrix (uniformizedKernel demoCTRBKernel 2)
    (deterministicPolicyMatrix d)
  have hStoch : IsStochasticMatrix P :=
    isStochasticMatrix_mdpPolicyTransitionMatrix
      (isCTMDPRateKernel_demoCTRBKernel.isMDPTransitionKernel_uniformizedKernel
        hγ_pos hγ_le)
      (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
  dsimp only [P]
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix, uniformizedKernel_apply]
  fin_cases x <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      demoCTRBKernel_apply] <;>
    norm_num

/-- Optimal `LP-CT` occupancy vector `(1/4, 1/4, 1/4, 1/4)` for `demoCTRBKernel` with budget
`α = 1 / 2` and reward `r s a = a.val`. -/
@[expose]
noncomputable def demoCTRBOccupancy (_sa : Fin 2 × Fin 2) : ℝ := 1 / 4

lemma isCTSingleArmLPOptimal_demoCTRBOccupancy :
    IsCTSingleArmLPOptimal demoCTRBKernel (fun _ a ↦ (a.val : ℝ)) (1 / 2) demoCTRBOccupancy := by
  have hfeas : IsCTSingleArmLPFeasible demoCTRBKernel (1 / 2) demoCTRBOccupancy := by
    rw [isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel
      isCTMDPRateKernel_demoCTRBKernel (ctCanonicalRate_ne_zero demoCTRBKernel),
      isSingleArmLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, demoCTRBOccupancy]
      norm_num
    · have hγ0 : ctCanonicalRate demoCTRBKernel ≠ 0 := ctCanonicalRate_ne_zero demoCTRBKernel
      intro s
      fin_cases s <;>
        simp [uniformizedKernel_apply, demoCTRBOccupancy, Fin.sum_univ_two] <;>
        field_simp <;>
        ring
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, demoCTRBOccupancy]
      norm_num
    · intro sa
      norm_num [demoCTRBOccupancy]
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  have hobj_y :
      singleArmLPObj (fun (_ : Fin 2) (a : Fin 2) ↦ (a.val : ℝ)) y = y (0, 1) + y (1, 1) := by
    rw [singleArmLPObj_def]
    simp [Fin.sum_univ_two]
  have hobj_opt :
      singleArmLPObj (fun (_ : Fin 2) (a : Fin 2) ↦ (a.val : ℝ)) demoCTRBOccupancy = 1 / 2 := by
    rw [singleArmLPObj_def]
    simp [Fin.sum_univ_two, demoCTRBOccupancy]
    norm_num
  have hb := hy.budget
  simp only [Fin.sum_univ_two] at hb
  linarith

/-- Unconditional joint non-vacuity witness for **Theorem 2**:
simultaneously instantiates a continuous-time unichain MDP `demoCTRBKernel`, optimal `LP-CT`
occupancy `demoCTRBOccupancy`, stationary `FTVA-CT` distribution `μ` for `N = 2, B = 1, α = 1/2`,
induced stationary $N$-arm joint distribution `ftvaRealJointDist`, and the explicit $O(1/\sqrt{N})$
conversion-loss and optimality-gap inequalities under standard Lean axioms only. -/
theorem exists_theorem2_ct_witness :
    ∃ (G : Fin 2 → Fin 2 → Fin 2 → ℝ) (hU : IsCTUnichainMDP G)
      (r : Fin 2 → Fin 2 → ℝ) (yStar : Fin 2 × Fin 2 → ℝ)
      (hyStar : IsCTSingleArmLPOptimal G r (1 / 2) yStar)
      (μ : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ),
      let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
      HasCTFiniteSyncTime hU.1 hπOpt ∧
      IsFTVACTStationaryDist G (inducedSingleArmPolicy yStar)
        (ctPolicyStationary (hU.isCTUnichainPolicy hπOpt))
        (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ∧
      IsCTNArmStationaryJointDist 2 G 1
        (ftvaRealJointDist (inducedSingleArmPolicy yStar)
          (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ) ∧
      ∀ μOpt : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ,
        IsCTNArmStationaryJointDist 2 G 1 μOpt →
          nArmAverageReward 2 r μOpt -
              ftvaAverageReward r (inducedSingleArmPolicy yStar)
                (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ≤
            maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hU.1 hπOpt) /
              Real.sqrt (2 : ℝ) := by
  let hU := isCTUnichainMDP_demoCTRBKernel
  let hyStar := isCTSingleArmLPOptimal_demoCTRBOccupancy
  let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
  obtain ⟨μ, hμ, hNArm, hGap⟩ :=
    exists_ftvaCTStationaryDist_optimality_gap_le (N := 2) (B := 1) (by decide) hU
      (by norm_num : ((1 : ℕ) : ℝ) = (1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) hyStar
  exact ⟨demoCTRBKernel, hU, fun _ a ↦ (a.val : ℝ), demoCTRBOccupancy, hyStar, μ,
    hasCTFiniteSyncTime_of_isCTUnichainMDP hU hπOpt, hμ, hNArm, hGap⟩
end Theorem2Witness

/-! ### Eq. `(14)` Continuous-Time Cesàro Time-Average Theorem 2 and Appendix D -/

section ContinuousCesaroTimeAverageOptimality
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma exp_smul_mulVec_eq_self_of_mulVec_eq_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} {v : Ω → ℝ} (hv : Q *ᵥ v = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) *ᵥ v = v := by
  have hsub : (NormedSpace.exp (t • Q) - 1) *ᵥ v = 0 := by
    ext i
    have hftc := Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 t
    have h0 : NormedSpace.exp ((0 : ℝ) • Q) = (1 : Matrix Ω Ω ℝ) := by simp [NormedSpace.exp_zero]
    rw [h0] at hftc
    rw [hftc, Matrix.mulVec, dotProduct]
    simp_rw [Matrix.matrixIntervalIntegral_apply]
    have hint : ∀ j ∈ (Finset.univ : Finset Ω),
        IntervalIntegrable (fun s ↦ (NormedSpace.exp (s • Q) * Q) i j * v j) volume 0 t :=
      fun j _ ↦ (Matrix.intervalIntegrable_matrix_mul_apply (Matrix.continuous_exp_smul Q)
        continuous_const 0 t i j).mul_const _
    simp_rw [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum hint]
    have hzero : ∀ s : ℝ, ∑ j : Ω, (NormedSpace.exp (s • Q) * Q) i j * v j = 0 := fun s ↦ by
      change ((NormedSpace.exp (s • Q) * Q) *ᵥ v) i = 0
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Pi.zero_apply]
    simp_rw [hzero, intervalIntegral.integral_zero]
    rfl
  ext i
  have hi := congrFun hsub i
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
  exact hi

private lemma matrixIntervalIntegral_exp_smul_mulVec_Q {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : Matrix Ω Ω ℝ) (w : Ω → ℝ) (T : ℝ) :
    Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T *ᵥ (Q *ᵥ w) =
      (NormedSpace.exp (T • Q) - 1) *ᵥ w := by
  ext i
  have hftc := Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 T
  have h0 : NormedSpace.exp ((0 : ℝ) • Q) = (1 : Matrix Ω Ω ℝ) := by simp [NormedSpace.exp_zero]
  rw [h0] at hftc
  change ∑ j : Ω,
      Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T i j * (Q *ᵥ w) j =
    ∑ j : Ω, (NormedSpace.exp (T • Q) - 1) i j * w j
  rw [hftc]
  simp_rw [Matrix.matrixIntervalIntegral_apply]
  have hint1 : ∀ j ∈ (Finset.univ : Finset Ω),
      IntervalIntegrable (fun t ↦ NormedSpace.exp (t • Q) i j * (Q *ᵥ w) j) volume 0 T :=
    fun j _ ↦ (Matrix.intervalIntegrable_apply_of_continuous
      (Matrix.continuous_exp_smul Q) 0 T i j).mul_const _
  have hint2 : ∀ j ∈ (Finset.univ : Finset Ω),
      IntervalIntegrable (fun t ↦ (NormedSpace.exp (t • Q) * Q) i j * w j) volume 0 T :=
    fun j _ ↦ (Matrix.intervalIntegrable_matrix_mul_apply (Matrix.continuous_exp_smul Q)
      continuous_const 0 T i j).mul_const _
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum hint1, ← intervalIntegral.integral_finsetSum hint2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (NormedSpace.exp (t • Q) *ᵥ (Q *ᵥ w)) i = ((NormedSpace.exp (t • Q) * Q) *ᵥ w) i
  rw [Matrix.mulVec_mulVec]

private lemma tendsto_ct_cesaro_exp_smul_of_uniformizedChain {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i : Ω, Matrix.departureRate Q i ≤ Λ) (i j : Ω) :
    Tendsto (fun T : ℝ ↦
      ((1 / T) • Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T) i j)
      atTop (𝓝 ((Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hbound).cesaroLimit i j)) := by
  let hP := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hbound
  let P := Matrix.uniformizedChain Q Λ
  obtain ⟨hv_harm, w, hw⟩ := hP.exists_sub_cesaroLimit_mulVec_eq_sub_mulVec (Pi.single j 1)
  let v := hP.cesaroLimit *ᵥ Pi.single j 1
  have hv_Q : Q *ᵥ v = 0 := by
    rw [← Matrix.smul_uniformizedChain_sub_one Q hΛ.ne', Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, hv_harm, sub_self, smul_zero]
  have hcob : w - P *ᵥ w = -(Λ⁻¹ • (Q *ᵥ w)) := by
    rw [← Matrix.smul_uniformizedChain_sub_one Q hΛ.ne', Matrix.smul_mulVec,
      smul_smul, inv_mul_cancel₀ hΛ.ne', one_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
      neg_sub]
  have hrew : ∀ T : ℝ, 0 < T →
      ((1 / T) • Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T) i j -
          hP.cesaroLimit i j =
        -((T * Λ)⁻¹ * ((NormedSpace.exp (T • Q) - 1) *ᵥ w) i) := fun T hT ↦ by
    let M_T := (1 / T) • Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T
    have hM_single : M_T i j = (M_T *ᵥ Pi.single j 1) i := by simp
    have hv_ij : hP.cesaroLimit i j = v i := by simp [v]
    have hM_v : (M_T *ᵥ v) i = v i := by
      have h1 :
          Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T *ᵥ v = T • v := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.matrixIntervalIntegral_apply, Pi.smul_apply,
          smul_eq_mul]
        have hint : ∀ m ∈ (Finset.univ : Finset Ω),
            IntervalIntegrable (fun t ↦ NormedSpace.exp (t • Q) k m * v m) volume 0 T :=
          fun m _ ↦ (Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul Q)
            0 T k m).mul_const _
        simp_rw [← intervalIntegral.integral_mul_const]
        rw [← intervalIntegral.integral_finsetSum hint]
        have hconst : ∀ t : ℝ, ∑ m : Ω, NormedSpace.exp (t • Q) k m * v m = v k := fun t ↦ by
          change (NormedSpace.exp (t • Q) *ᵥ v) k = v k
          rw [exp_smul_mulVec_eq_self_of_mulVec_eq_zero hv_Q t]
        simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      calc (M_T *ᵥ v) i
          = ((1 / T) •
              (Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T *ᵥ v)) i := by
            simp [M_T, Matrix.smul_mulVec]
        _ = (1 / T) * (T * v i) := by rw [h1]; simp [smul_eq_mul]
        _ = v i := by field_simp [hT.ne']
    have hM_cob : (M_T *ᵥ (w - P *ᵥ w)) i =
        -((T * Λ)⁻¹ * ((NormedSpace.exp (T • Q) - 1) *ᵥ w) i) := by
      rw [hcob]
      calc (M_T *ᵥ (-(Λ⁻¹ • (Q *ᵥ w)))) i
          = -((1 / T) * Λ⁻¹ *
              (Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T *ᵥ
                (Q *ᵥ w)) i) := by
            simp [M_T, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_eq_mul]
            ring
        _ = -((T * Λ)⁻¹ * ((NormedSpace.exp (T • Q) - 1) *ᵥ w) i) := by
            rw [matrixIntervalIntegral_exp_smul_mulVec_Q]; ring_nf
    calc M_T i j - hP.cesaroLimit i j
        = (M_T *ᵥ (v + (w - P *ᵥ w))) i - v i := by rw [← hw, hM_single, hv_ij]
      _ = (M_T *ᵥ v) i + (M_T *ᵥ (w - P *ᵥ w)) i - v i := by rw [Matrix.mulVec_add]; rfl
      _ = (M_T *ᵥ (w - P *ᵥ w)) i := by rw [hM_v]; ring
      _ = -((T * Λ)⁻¹ * ((NormedSpace.exp (T • Q) - 1) *ᵥ w) i) := hM_cob
  have hinv : Tendsto (fun T : ℝ ↦ (2 * ‖w‖ / Λ) * T⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
      Tendsto (fun T : ℝ ↦ (2 * ‖w‖ / Λ) * T⁻¹) atTop (𝓝 ((2 * ‖w‖ / Λ) * 0)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [hrew T hT, Real.norm_eq_abs, abs_neg, abs_mul, abs_inv,
    abs_of_pos (mul_pos hT hΛ)]
  have hdiff : |((NormedSpace.exp (T • Q) - 1) *ᵥ w) i| ≤ 2 * ‖w‖ := by
    have h1 : |((NormedSpace.exp (T • Q)) *ᵥ w) i| ≤ ‖w‖ :=
      (norm_le_pi_norm _ i).trans (Matrix.norm_exp_smul_mulVec_le hQ hT.le w)
    have h2 : |w i| ≤ ‖w‖ := norm_le_pi_norm w i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    calc |((NormedSpace.exp (T • Q) *ᵥ w) i) - w i|
        ≤ |((NormedSpace.exp (T • Q) *ᵥ w) i)| + |w i| := abs_sub _ _
      _ ≤ ‖w‖ + ‖w‖ := add_le_add h1 h2
      _ = 2 * ‖w‖ := (two_mul _).symm
  calc (T * Λ)⁻¹ * |((NormedSpace.exp (T • Q) - 1) *ᵥ w) i|
      ≤ (T * Λ)⁻¹ * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (2 * ‖w‖ / Λ) * T⁻¹ := by ring

/-- Continuous-time joint real-and-virtual trajectory distribution
`μ(t) = μ₀ ᵥ* exp(t • ftvaCTGenerator G π sel)` at time `t : ℝ`. -/
@[expose]
noncomputable def ftvaCTTrajectoryDist {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ₀ : (Fin N → S) × (Fin N → S) → ℝ) (t : ℝ) : (Fin N → S) × (Fin N → S) → ℝ :=
  μ₀ ᵥ* NormedSpace.exp (t • ftvaCTGenerator G π sel)

lemma ftvaCTTrajectoryDist_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ₀ : (Fin N → S) × (Fin N → S) → ℝ) (t : ℝ) :
    ftvaCTTrajectoryDist G π sel μ₀ t = μ₀ ᵥ* NormedSpace.exp (t • ftvaCTGenerator G π sel) := rfl

/-- Induced continuous-time real state-action trajectory distribution `(S(t), A(t))` at time
`t : ℝ` under `FTVA-CT(π)` starting from joint distribution `μ₀`. -/
@[expose]
noncomputable def ftvaCTRealTrajectoryDist {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ₀ : (Fin N → S) × (Fin N → S) → ℝ) (t : ℝ) : (Fin N → S) × (Fin N → Fin 2) → ℝ :=
  ftvaRealJointDist π sel (ftvaCTTrajectoryDist G π sel μ₀ t)

lemma ftvaCTRealTrajectoryDist_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ₀ : (Fin N → S) × (Fin N → S) → ℝ) (t : ℝ) :
    ftvaCTRealTrajectoryDist G π sel μ₀ t =
      ftvaRealJointDist π sel (ftvaCTTrajectoryDist G π sel μ₀ t) := rfl

omit [DecidableEq S] in
private lemma isProbDist_ftvaRealJointDist_ct {N : ℕ} {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {ν : (Fin N → S) × (Fin N → S) → ℝ} (hν : IsProbDist ν) :
    IsProbDist (ftvaRealJointDist π sel ν) := by
  rw [isProbDist_iff]
  refine ⟨fun sa ↦ ?_, ?_⟩
  · rw [ftvaRealJointDist_apply]
    exact Finset.sum_nonneg fun sHat _ ↦
      mul_nonneg (hν.nonneg (sa.1, sHat))
        (Finset.sum_nonneg fun aHat _ ↦ (isProbDist_virtualActionDist hπ sHat).nonneg aHat)
  · have htot := sum_ftvaRealJointDist_mul π sel ν (fun _ ↦ 1)
    simp_rw [mul_one, (isProbDist_virtualActionDist hπ _).sum_eq_one, mul_one,
      hν.sum_eq_one] at htot
    exact htot

private lemma isProbDist_vecMul_exp_smul_ct {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ} (hμ₀ : IsProbDist μ₀) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (ftvaCTTrajectoryDist G π sel μ₀ t) := by
  have hE := Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_ftvaCTGenerator hG hπ sel) ht
  refine isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
  · rw [ftvaCTTrajectoryDist_def, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ₀.nonneg x) (hE.nonneg x y)
  · simp_rw [ftvaCTTrajectoryDist_def, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hE.row_sum, mul_one, hμ₀.sum_eq_one]

/-- The continuous-time real state-action trajectory generated by `FTVA-CT(π)` from any initial
probability distribution `μ₀` is a valid `IsCTNArmTrajectoryDist`. -/
theorem isCTNArmTrajectoryDist_ftvaCTRealTrajectoryDist {N B : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ} (hμ₀ : IsProbDist μ₀) :
    IsCTNArmTrajectoryDist N G B (ftvaCTRealTrajectoryDist G π sel μ₀) := by
  let Q := ftvaCTGenerator G π sel
  refine ⟨fun t ht ↦ isProbDist_ftvaRealJointDist_ct hπ sel
    (isProbDist_vecMul_exp_smul_ct hG hπ sel hμ₀ ht), fun sa ↦ ?_, fun t ht sa hpos ↦ ?_,
    fun T hT k u ↦ ?_⟩
  · have hcont_traj : ∀ ssHat, Continuous (fun t : ℝ ↦ ftvaCTTrajectoryDist G π sel μ₀ t ssHat) :=
      fun ssHat ↦ continuous_finsetSum _ fun x _ ↦
        continuous_const.mul ((continuous_apply_apply x ssHat).comp (Matrix.continuous_exp_smul Q))
    refine Continuous.continuousOn ?_
    simp only [ftvaCTRealTrajectoryDist_def, ftvaRealJointDist_apply]
    exact continuous_finsetSum _ fun sHat _ ↦ (hcont_traj (sa.1, sHat)).mul continuous_const
  · rw [ftvaCTRealTrajectoryDist_def, ftvaRealJointDist_apply] at hpos
    by_contra hne
    have h0 :
        ∑ sHat : Fin N → S,
            ftvaCTTrajectoryDist G π sel μ₀ t (sa.1, sHat) *
              ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
                virtualActionDist π sHat aHat = 0 := by
      refine Finset.sum_eq_zero fun sHat _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun aHat haHat ↦ ?_)
      have hbud := (hsel sa.1 sHat aHat).1
      rw [(Finset.mem_filter.mp haHat).2] at hbud
      exact (hne hbud).elim
    linarith
  · have hstate_eq : ∀ t : ℝ,
        (∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 k = u,
            ftvaCTRealTrajectoryDist G π sel μ₀ t x) =
          ∑ ssHat : (Fin N → S) × (Fin N → S),
            ftvaCTTrajectoryDist G π sel μ₀ t ssHat * (if ssHat.1 k = u then 1 else 0) := by
      intro t
      calc ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 k = u,
              ftvaCTRealTrajectoryDist G π sel μ₀ t x
          = ∑ x : (Fin N → S) × (Fin N → Fin 2),
              ftvaRealJointDist π sel (ftvaCTTrajectoryDist G π sel μ₀ t) x *
                (if x.1 k = u then 1 else 0) := by
            rw [ftvaCTRealTrajectoryDist_def, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        _ = ∑ ssHat : (Fin N → S) × (Fin N → S),
              ftvaCTTrajectoryDist G π sel μ₀ t ssHat *
                ∑ aHat : Fin N → Fin 2,
                  virtualActionDist π ssHat.2 aHat * (if ssHat.1 k = u then 1 else 0) :=
            sum_ftvaRealJointDist_mul π sel (ftvaCTTrajectoryDist G π sel μ₀ t)
              (fun x ↦ if x.1 k = u then 1 else 0)
        _ = _ := by
            refine Finset.sum_congr rfl fun ssHat _ ↦ by
              congr 1
              rw [← Finset.sum_mul, (isProbDist_virtualActionDist hπ ssHat.2).sum_eq_one, one_mul]
    have hRHS_eq : ∀ t : ℝ,
        (∑ s' : S, ∑ a : Fin 2, armMarginal (ftvaCTRealTrajectoryDist G π sel μ₀ t) k (s', a) *
            G s' a u) =
          ∑ ssHat' : (Fin N → S) × (Fin N → S),
            (ftvaCTTrajectoryDist G π sel μ₀ t ᵥ* Q) ssHat' *
              (if ssHat'.1 k = u then 1 else 0) := by
      intro t
      let ν := ftvaCTTrajectoryDist G π sel μ₀ t
      have h1 :
          (∑ s' : S, ∑ a : Fin 2, armMarginal (ftvaRealJointDist π sel ν) k (s', a) * G s' a u) =
            ∑ ssHat : (Fin N → S) × (Fin N → S),
              ν ssHat * ∑ aHat : Fin N → Fin 2, virtualActionDist π ssHat.2 aHat *
                G (ssHat.1 k) (sel ssHat.1 ssHat.2 aHat k) u := by
        calc ∑ s' : S, ∑ a : Fin 2, armMarginal (ftvaRealJointDist π sel ν) k (s', a) * G s' a u
            = ∑ s' : S, ∑ a : Fin 2, G s' a u * armMarginal (ftvaRealJointDist π sel ν) k (s', a) :=
              Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
          _ = ∑ x : (Fin N → S) × (Fin N → Fin 2),
                ftvaRealJointDist π sel ν x * G (x.1 k) (x.2 k) u :=
              sum_mul_armMarginal (ftvaRealJointDist π sel ν) (fun s' a ↦ G s' a u) k
          _ = _ := sum_ftvaRealJointDist_mul π sel ν (fun x ↦ G (x.1 k) (x.2 k) u)
      have h2 :
          (∑ ssHat' : (Fin N → S) × (Fin N → S), (ν ᵥ* Q) ssHat' *
              (if ssHat'.1 k = u then (1 : ℝ) else 0)) =
            ∑ ssHat : (Fin N → S) × (Fin N → S),
              ν ssHat * ∑ aHat : Fin N → Fin 2, virtualActionDist π ssHat.2 aHat *
                G (ssHat.1 k) (sel ssHat.1 ssHat.2 aHat k) u := by
        simp_rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_prod_type]
        simp_rw [Q, ftvaCTGenerator_apply, Finset.sum_mul, mul_assoc]
        rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
        refine Finset.sum_congr rfl fun aHat _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [sum_ftvaCTCoupledStateGenerator_coord hG k ssHat.1 (sel ssHat.1 ssHat.2 aHat)
          ssHat.2 aHat (fun u' _ ↦ if u' = u then 1 else 0)]
        simp_rw [← Finset.sum_mul, sum_virtual_ctCoupledArmGenerator_eq hG, mul_boole,
          Finset.sum_ite_eq', Finset.mem_univ]
        simp only [ite_eq_left_iff]
        exact fun h ↦ (h True.intro).elim
      exact h1.trans h2.symm
    rw [hstate_eq T, hstate_eq 0]
    simp_rw [hRHS_eq]
    have hftc := Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 T
    have hint : ∀ ssHat ∈ (Finset.univ : Finset ((Fin N → S) × (Fin N → S))),
        IntervalIntegrable (fun t ↦ (ftvaCTTrajectoryDist G π sel μ₀ t ᵥ* Q) ssHat *
          (if ssHat.1 k = u then (1 : ℝ) else 0)) volume 0 T := by
      intro ssHat _
      have hcont : Continuous (fun t ↦ (ftvaCTTrajectoryDist G π sel μ₀ t ᵥ* Q) ssHat *
          (if ssHat.1 k = u then (1 : ℝ) else 0)) := by
        refine Continuous.mul ?_ continuous_const
        simp only [ftvaCTTrajectoryDist_def, Matrix.vecMul, dotProduct]
        refine continuous_finsetSum _ fun y _ ↦
          (continuous_finsetSum _ fun x _ ↦
            continuous_const.mul
              ((continuous_apply_apply x y).comp (Matrix.continuous_exp_smul Q))).mul_const _
      exact hcont.intervalIntegrable 0 T
    rw [intervalIntegral.integral_finsetSum hint, ← Finset.sum_sub_distrib]
    have hswap : ∀ ssHat',
        (ftvaCTTrajectoryDist G π sel μ₀ T ssHat' * (if ssHat'.1 k = u then 1 else 0) -
          ftvaCTTrajectoryDist G π sel μ₀ 0 ssHat' * (if ssHat'.1 k = u then 1 else 0)) =
        (∑ x, μ₀ x * (NormedSpace.exp (T • Q) - NormedSpace.exp ((0 : ℝ) • Q)) x ssHat') *
          (if ssHat'.1 k = u then 1 else 0) := fun ssHat' ↦ by
      simp only [ftvaCTTrajectoryDist_def, Q, Matrix.vecMul, dotProduct, Matrix.sub_apply, mul_sub,
        Finset.sum_sub_distrib, sub_mul]
    simp_rw [hswap, hftc, Matrix.matrixIntervalIntegral_apply]
    have hcoord : ∀ ssHat',
        (∑ x, μ₀ x * ∫ t in (0 : ℝ)..T, (NormedSpace.exp (t • Q) * Q) x ssHat') *
            (if ssHat'.1 k = u then (1 : ℝ) else 0) =
          ∫ t in (0 : ℝ)..T, (ftvaCTTrajectoryDist G π sel μ₀ t ᵥ* Q) ssHat' *
            (if ssHat'.1 k = u then (1 : ℝ) else 0) := by
      intro ssHat'
      have hint_x : ∀ x ∈ (Finset.univ : Finset ((Fin N → S) × (Fin N → S))),
          IntervalIntegrable (fun t ↦ μ₀ x * (NormedSpace.exp (t • Q) * Q) x ssHat') volume 0 T :=
        fun x _ ↦ (Matrix.intervalIntegrable_matrix_mul_apply (Matrix.continuous_exp_smul Q)
          continuous_const 0 T x ssHat').const_mul _
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum hint_x, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 1
      change (μ₀ ᵥ* (NormedSpace.exp (t • Q) * Q)) ssHat' =
        ((μ₀ ᵥ* NormedSpace.exp (t • Q)) ᵥ* Q) ssHat'
      rw [← Matrix.vecMul_vecMul]
    exact Finset.sum_congr rfl fun ssHat' _ ↦ hcoord ssHat'

/-- Given any stationary single-arm distribution `ν` (`ν ᵥ* ctPolicyGenerator G π = 0`) and
initial joint distribution `μ₀` with virtual marginal `prodStateDist N ν`, the time-average of
`ftvaCTTrajectoryDist` converges as `T → ∞` to a rate-independent
`IsFTVACTStationaryDist G π ν sel μInf`, and the Eq. `(14)` finite-horizon continuous-time Cesàro
average reward converges to `ftvaAverageReward r π sel μInf`. -/
theorem exists_ftvaCTStationaryDist_tendsto_cesaroAvg {N : ℕ} (hN : 0 < N) (r : S → Fin 2 → ℝ)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {ν : S → ℝ} (hstat : ν ᵥ* ctPolicyGenerator G π = 0)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ} (hμ₀_prob : IsProbDist μ₀)
    (hμ₀_virt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N ν sHat) :
    ∃ μInf : (Fin N → S) × (Fin N → S) → ℝ,
      IsFTVACTStationaryDist G π ν sel μInf ∧
      Tendsto (nArmCTFiniteHorizonAvgReward r (ftvaCTRealTrajectoryDist G π sel μ₀)) atTop
        (𝓝 (ftvaAverageReward r π sel μInf)) := by
  let Q := ftvaCTGenerator G π sel
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_ftvaCTGenerator hG hπ sel
  let γ_arm : ℝ := maxExitRate G + 1
  have hγ_pos : 0 < γ_arm := by linarith [maxExitRate_nonneg G]
  have hγ_ge : maxExitRate G ≤ γ_arm := by linarith
  let Λ : ℝ := 2 * (N : ℝ) * γ_arm
  have hΛ_pos : 0 < Λ := by positivity
  have hbound : ∀ ssHat, Matrix.departureRate Q ssHat ≤ Λ := fun ssHat ↦
    (departureRate_ftvaCTGenerator_le hG hπ sel ssHat).trans
      (by dsimp only [Λ]; nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  let hP := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ_pos hbound
  let P_Λ := Matrix.uniformizedChain Q Λ
  let μInf := μ₀ ᵥ* hP.cesaroLimit
  have hP_eq : P_Λ = ftvaCTJointMatrix G π γ_arm sel :=
    (ftvaCTJointMatrix_eq_uniformizedChain hG hπ γ_arm sel).symm
  have hmat_lim : Tendsto (fun T : ℝ ↦
      (1 / T) • Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T)
      atTop (𝓝 hP.cesaroLimit) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      tendsto_ct_cesaro_exp_smul_of_uniformizedChain hQ hΛ_pos hbound i j
  have hvec_lim : Tendsto (fun T : ℝ ↦
      (1 / T) • (fun y ↦ ∫ t in (0 : ℝ)..T, ftvaCTTrajectoryDist G π sel μ₀ t y))
      atTop (𝓝 μInf) := by
    refine tendsto_pi_nhds.mpr fun y ↦ ?_
    have hsum_eq : ∀ T : ℝ,
        ((1 / T) • (fun y ↦ ∫ t in (0 : ℝ)..T, ftvaCTTrajectoryDist G π sel μ₀ t y)) y =
          ∑ x : (Fin N → S) × (Fin N → S), μ₀ x *
            ((1 / T) •
              Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T) x y := by
      intro T
      simp only [Pi.smul_apply, smul_eq_mul, ftvaCTTrajectoryDist_def, Matrix.vecMul, dotProduct]
      have hint : ∀ x ∈ (Finset.univ : Finset ((Fin N → S) × (Fin N → S))),
          IntervalIntegrable (fun t ↦ μ₀ x * NormedSpace.exp (t • Q) x y) volume 0 T :=
        fun x _ ↦ (Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul Q)
          0 T x y).const_mul _
      rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.matrixIntervalIntegral_apply]
      ring
    have hlim_sum : Tendsto (fun T : ℝ ↦ ∑ x : (Fin N → S) × (Fin N → S), μ₀ x *
        ((1 / T) • Matrix.matrixIntervalIntegral (fun t ↦ NormedSpace.exp (t • Q)) 0 T) x y)
        atTop (𝓝 (μInf y)) := by
      simp only [μInf, Matrix.vecMul, dotProduct]
      exact tendsto_finsetSum Finset.univ fun x _ ↦
        tendsto_const_nhds.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat_lim x) y)
    exact hlim_sum.congr fun T ↦ (hsum_eq T).symm
  have hstat_uni :
      IsStationaryMeasure (mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π) ν :=
    (isStationaryMeasure_mdpPolicyTransitionMatrix_uniformizedKernel_iff hG hπ
      (by positivity : 2 * γ_arm ≠ 0) ν).mpr hstat
  have hpow_virt : ∀ n : ℕ, ∀ sHat : Fin N → S,
      (∑ s : Fin N → S, (μ₀ ᵥ* (P_Λ ^ n)) (s, sHat)) = prodStateDist N ν sHat := by
    intro n
    induction n with
    | zero => simpa using hμ₀_virt
    | succ n ih =>
      intro sHat
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      have hstep := sum_real_vecMul_ftvaCTJointMatrix hπ hstat_uni sel ih sHat
      rwa [← hP_eq] at hstep
  have havg_virt : ∀ T : ℕ, T ≥ 1 → ∀ sHat : Fin N → S,
      (∑ s : Fin N → S, ((1 / (T : ℝ)) • ∑ n ∈ Finset.range T, μ₀ ᵥ* (P_Λ ^ n)) (s, sHat)) =
        prodStateDist N ν sHat := fun T hT sHat ↦ by
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hpow_virt _ sHat, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hT_ne]
  refine ⟨μInf, ⟨hP.isProbDist_vecMul_cesaroLimit hμ₀_prob,
    (Matrix.isStationaryMeasure_uniformizedChain_iff Q hΛ_pos.ne' μInf).mp
      (hP.isStationaryMeasure_vecMul_cesaroLimit μ₀), fun sHat ↦ ?_⟩, ?_⟩
  · have hces_lim := hP.tendsto_cesaro_vecMul_pow μ₀
    have hsum_lim : Tendsto (fun T : ℕ ↦ ∑ s : Fin N → S,
        ((1 / (T : ℝ)) • ∑ n ∈ Finset.range T, μ₀ ᵥ* (P_Λ ^ n)) (s, sHat))
        atTop (𝓝 (∑ s : Fin N → S, μInf (s, sHat))) :=
      tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_pi_nhds.mp hces_lim (s, sHat)
    have hconst_lim : Tendsto (fun T : ℕ ↦ ∑ s : Fin N → S,
        ((1 / (T : ℝ)) • ∑ n ∈ Finset.range T, μ₀ ᵥ* (P_Λ ^ n)) (s, sHat))
        atTop (𝓝 (prodStateDist N ν sHat)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ (havg_virt T hT sHat).symm⟩)
    exact tendsto_nhds_unique hsum_lim hconst_lim
  · have hrew : ∀ T : ℝ,
        nArmCTFiniteHorizonAvgReward r (ftvaCTRealTrajectoryDist G π sel μ₀) T =
          ftvaAverageReward r π sel
            ((1 / T) • (fun y ↦ ∫ t in (0 : ℝ)..T, ftvaCTTrajectoryDist G π sel μ₀ t y)) := by
      intro T
      rw [nArmCTFiniteHorizonAvgReward_def, ftvaAverageReward_def]
      simp_rw [ftvaCTRealTrajectoryDist_def, nArmAverageReward_ftvaRealJointDist,
        ftvaAverageReward_def]
      have hint_traj : ∀ ssHat ∈ (Finset.univ : Finset ((Fin N → S) × (Fin N → S))),
          IntervalIntegrable (fun t ↦ ftvaCTTrajectoryDist G π sel μ₀ t ssHat *
            ∑ aHat : Fin N → Fin 2, virtualActionDist π ssHat.2 aHat *
              ∑ i : Fin N, r (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i)) volume 0 T := by
        intro ssHat _
        have hcont : Continuous (fun t ↦ ftvaCTTrajectoryDist G π sel μ₀ t ssHat) :=
          continuous_finsetSum _ fun x _ ↦
            continuous_const.mul
              ((continuous_apply_apply x ssHat).comp (Matrix.continuous_exp_smul Q))
        exact (hcont.intervalIntegrable 0 T).mul_const _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_traj]
      simp_rw [intervalIntegral.integral_mul_const, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ssHat _ ↦ ?_; rw [mul_assoc]
    have hcont :
        Continuous (fun μ : (Fin N → S) × (Fin N → S) → ℝ ↦ ftvaAverageReward r π sel μ) := by
      simp only [ftvaAverageReward_def]
      exact continuous_const.mul
        (continuous_finsetSum _ fun ssHat _ ↦ (continuous_apply ssHat).mul_const _)
    exact (hcont.continuousAt.tendsto.comp hvec_lim).congr fun T ↦ (hrew T).symm

/-- **Eq. `(14)` Continuous-time Cesàro time-average Theorem 2:** under `IsCTUnichainMDP G`,
starting from any initial real
state `s₀ : Fin N → S` and stationary virtual initialization `prodStateDist N ν*`, the `FTVA-CT`
trajectory `ftvaCTRealTrajectoryDist` is a valid `IsCTNArmTrajectoryDist`, its continuous-time
Cesàro average converges to `V_FTVA`, and every `IsCTNArmTrajectoryDist` competitor `μOpt`
satisfies the $O(1/\sqrt{N})$ asymptotic optimality gap bound. -/
theorem exists_ftvaCTTrajectoryDist_optimality_gap_le [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hU : IsCTUnichainMDP G) (r : S → Fin 2 → ℝ)
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : S × Fin 2 → ℝ}
    (hyStar : IsCTSingleArmLPOptimal G r α yStar) (s₀ : Fin N → S) :
    let πOpt := inducedSingleArmPolicy yStar
    let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
    let νOpt := ctPolicyStationary (hU.isCTUnichainPolicy hπOpt)
    let μ₀ : (Fin N → S) × (Fin N → S) → ℝ :=
      fun ssHat ↦ (if ssHat.1 = s₀ then 1 else 0) * prodStateDist N νOpt ssHat.2
    let sel := fun _ _ aHat ↦ ftvaActionSelect B aHat
    ∃ V_FTVA : ℝ,
      IsCTNArmTrajectoryDist N G B (ftvaCTRealTrajectoryDist G πOpt sel μ₀) ∧
      Tendsto (nArmCTFiniteHorizonAvgReward r (ftvaCTRealTrajectoryDist G πOpt sel μ₀))
        atTop (𝓝 V_FTVA) ∧
      (∀ μOpt : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsCTNArmTrajectoryDist N G B μOpt →
          ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
            nArmCTFiniteHorizonAvgReward r μOpt T - V_FTVA ≤
              maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hU.1 hπOpt) /
                Real.sqrt (N : ℝ) + ε) ∧
      (∀ μOpt : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsCTNArmTrajectoryDist N G B μOpt →
          ∀ VOpt : ℝ, Tendsto (nArmCTFiniteHorizonAvgReward r μOpt) atTop (𝓝 VOpt) →
            VOpt - V_FTVA ≤
              maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hU.1 hπOpt) /
                Real.sqrt (N : ℝ)) := by
  intro πOpt hπOpt νOpt μ₀ sel
  have hfe : IsSingleArmLPFeasible (uniformizedKernel G (ctCanonicalRate G)) α yStar :=
    (isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel hU.1
      (ctCanonicalRate_ne_zero G) α yStar).mp hyStar.isCTSingleArmLPFeasible
  have hBN : B ≤ N := budget_le_arms_ct (isProbDist_inducedStateDist hfe) hπOpt
    (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hfe) hB
  have hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  have hνOpt_prob : IsProbDist νOpt := isProbDist_ctPolicyStationary (hU.isCTUnichainPolicy hπOpt)
  have hνOpt_stat : νOpt ᵥ* ctPolicyGenerator G πOpt = 0 :=
    vecMul_ctPolicyGenerator_ctPolicyStationary (hU.isCTUnichainPolicy hπOpt)
  have hμ₀_prob : IsProbDist μ₀ := by
    refine isProbDist_iff.mpr ⟨fun ⟨s, sHat⟩ ↦ ?_, ?_⟩
    · dsimp only [μ₀]
      exact mul_nonneg (by split_ifs <;> norm_num)
        ((isProbDist_prodStateDist hνOpt_prob).nonneg _)
    · rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun s _ ↦ show
          (∑ sHat : Fin N → S, μ₀ (s, sHat)) = if s = s₀ then 1 else 0 from by
        by_cases hs : s = s₀
        · simp only [μ₀, hs, ite_true, one_mul, (isProbDist_prodStateDist hνOpt_prob).sum_eq_one]
        · simp [μ₀, hs]]
      simp
  have hμ₀_virt : ∀ sHat, (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N νOpt sHat := by
    intro sHat
    simp only [μ₀, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
  obtain ⟨μInf, hμInf, hlim⟩ := exists_ftvaCTStationaryDist_tendsto_cesaroAvg hN r hU.1 hπOpt
    hνOpt_stat sel hμ₀_prob hμ₀_virt
  have hconv :
      singleArmLPObj r yStar - ftvaAverageReward r πOpt sel μInf ≤
        maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hU.1 hπOpt) /
          Real.sqrt (N : ℝ) := by
    rw [← ctSingleArmAverageReward_inducedSingleArmPolicy r hU hyStar.isCTSingleArmLPFeasible]
    exact singleArmAverageReward_sub_ftvaCTAverageReward_le hN hU hπOpt
      (ctSingleArmActiveRate_inducedSingleArmPolicy hU hyStar.isCTSingleArmLPFeasible)
      hB r hsel hμInf
  refine ⟨ftvaAverageReward r πOpt sel μInf,
    isCTNArmTrajectoryDist_ftvaCTRealTrajectoryDist hU.1 hπOpt hsel hμ₀_prob,
    hlim, fun μOpt hμOpt ε hε ↦ ?_, fun μOpt hμOpt VOpt hVOpt ↦ ?_⟩
  · filter_upwards
      [eventually_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_add hN r hB hμOpt hyStar hε]
      with T hT
    linarith
  · have hle := tendsto_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal
      hN r hB hμOpt hyStar hVOpt
    linarith

/-- **Eq. `(14)` Continuous-time Cesàro time-average Appendix D:**
without assuming `IsCTUnichainMDP G`, under `HasCTFiniteSyncTime`, initializing virtual states from
`inducedStateDist yStar` achieves the same $O(1/\sqrt{N})$ asymptotic optimality gap across all
valid `IsCTNArmTrajectoryDist` competitors. -/
theorem exists_ftvaCTTrajectoryDist_of_realInit_without_unichain [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {N B : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) (r : S → Fin 2 → ℝ)
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : S × Fin 2 → ℝ}
    (hyStar : IsCTSingleArmLPOptimal G r α yStar)
    (hSync : HasCTFiniteSyncTime hG
      (isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg))
    (s₀ : Fin N → S) :
    let πOpt := inducedSingleArmPolicy yStar
    let hπOpt := isStochasticMatrix_inducedSingleArmPolicy hyStar.isCTSingleArmLPFeasible.nonneg
    let νOpt := inducedStateDist yStar
    let μ₀ : (Fin N → S) × (Fin N → S) → ℝ :=
      fun ssHat ↦ (if ssHat.1 = s₀ then 1 else 0) * prodStateDist N νOpt ssHat.2
    let sel := fun _ _ aHat ↦ ftvaActionSelect B aHat
    ∃ V_FTVA : ℝ,
      IsCTNArmTrajectoryDist N G B (ftvaCTRealTrajectoryDist G πOpt sel μ₀) ∧
      Tendsto (nArmCTFiniteHorizonAvgReward r (ftvaCTRealTrajectoryDist G πOpt sel μ₀))
        atTop (𝓝 V_FTVA) ∧
      (∀ μOpt : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsCTNArmTrajectoryDist N G B μOpt →
          ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
            nArmCTFiniteHorizonAvgReward r μOpt T - V_FTVA ≤
              maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hG hπOpt) /
                Real.sqrt (N : ℝ) + ε) ∧
      (∀ μOpt : ℝ → (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsCTNArmTrajectoryDist N G B μOpt →
          ∀ VOpt : ℝ, Tendsto (nArmCTFiniteHorizonAvgReward r μOpt) atTop (𝓝 VOpt) →
            VOpt - V_FTVA ≤
              maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hG hπOpt) /
                Real.sqrt (N : ℝ)) := by
  intro πOpt hπOpt νOpt μ₀ sel
  have hfe : IsSingleArmLPFeasible (uniformizedKernel G (ctCanonicalRate G)) α yStar :=
    (isCTSingleArmLPFeasible_iff_isSingleArmLPFeasible_uniformizedKernel hG
      (ctCanonicalRate_ne_zero G) α yStar).mp hyStar.isCTSingleArmLPFeasible
  have hBN : B ≤ N := budget_le_arms_ct (isProbDist_inducedStateDist hfe) hπOpt
    (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hfe) hB
  have hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  have hνOpt_prob : IsProbDist νOpt := isProbDist_inducedStateDist hfe
  have hνOpt_stat : νOpt ᵥ* ctPolicyGenerator G πOpt = 0 :=
    (isStationaryMeasure_mdpPolicyTransitionMatrix_uniformizedKernel_iff hG hπOpt
      (ctCanonicalRate_ne_zero G) νOpt).mp (isStationaryMeasure_inducedStateDist hfe)
  have hμ₀_prob : IsProbDist μ₀ := by
    refine isProbDist_iff.mpr ⟨fun ⟨s, sHat⟩ ↦ ?_, ?_⟩
    · dsimp only [μ₀]
      exact mul_nonneg (by split_ifs <;> norm_num)
        ((isProbDist_prodStateDist hνOpt_prob).nonneg _)
    · rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun s _ ↦ show
          (∑ sHat : Fin N → S, μ₀ (s, sHat)) = if s = s₀ then 1 else 0 from by
        by_cases hs : s = s₀
        · simp only [μ₀, hs, ite_true, one_mul, (isProbDist_prodStateDist hνOpt_prob).sum_eq_one]
        · simp [μ₀, hs]]
      simp
  have hμ₀_virt : ∀ sHat, (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N νOpt sHat := by
    intro sHat
    simp only [μ₀, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
  obtain ⟨μInf, hμInf, hlim⟩ := exists_ftvaCTStationaryDist_tendsto_cesaroAvg hN r hG hπOpt
    hνOpt_stat sel hμ₀_prob hμ₀_virt
  have hconv :
      singleArmLPObj r yStar - ftvaAverageReward r πOpt sel μInf ≤
        maxAbsReward r * (1 + 2 * maxExitRate G * ctMaxMeanSyncTime hG hπOpt) /
          Real.sqrt (N : ℝ) := by
    rw [← singleArmRewardWithInit_inducedSingleArmPolicy r hfe]
    exact singleArmRewardWithInit_sub_ftvaCTAverageReward_le_div_sqrt hN hG hπOpt hSync
      hνOpt_prob hB (sum_inducedStateDist_mul_inducedSingleArmPolicy_one hfe) r hsel hμInf
  refine ⟨ftvaAverageReward r πOpt sel μInf,
    isCTNArmTrajectoryDist_ftvaCTRealTrajectoryDist hG hπOpt hsel hμ₀_prob,
    hlim, fun μOpt hμOpt ε hε ↦ ?_, fun μOpt hμOpt VOpt hVOpt ↦ ?_⟩
  · filter_upwards
      [eventually_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_add hN r hB hμOpt hyStar hε]
      with T hT
    linarith
  · have hle := tendsto_nArmCTFiniteHorizonAvgReward_le_singleArmLPObj_of_isCTSingleArmLPOptimal
      hN r hB hμOpt hyStar hVOpt
    linarith

end ContinuousCesaroTimeAverageOptimality

end Papers.arxiv_2306_00196
