module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.ContinuousDisagreement

/-!
# Main Continuous-Time Optimality Theorem (`FTVA-CT`, Theorem 2)

This module formalizes the main conversion-loss and optimality-gap theorems for Algorithm 2
(`FTVA-CT`) from Section 5 and Appendix D of `arXiv:2306.00196v1`, building on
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
3. **Unconditional non-vacuity witness:** `exists_theorem2_ct_witness` constructs a concrete
   2-state continuous-time restless bandit and verifies all hypotheses of Theorem 2 simultaneously.
-/

@[expose] public section

namespace Papers.arxiv_2306_00196

open MeasureTheory ProbabilityTheory Filter Topology Matrix

section CTGeneratorDriftAndTheorem2
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- **Equation `(28)` (`CT-proof-neurips23f.tex:97`, conversion loss bounded by expected state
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

/-- **Rate-independent Theorem 2 (`\label{thm:main-alg-cont}`,
`\eqref{eq:single-arm-achievable-cont}`) & Appendix D:**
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

/-- **Theorem 2, Part 1 (`\label{thm:main-alg-cont}`, `\eqref{eq:single-arm-achievable-cont}`):**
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

/-- **Theorem 2 & Appendix D (`\label{sec:relax-unichain}`, intersecting-recurrent-classes):**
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

/-- **Theorem 2, Part 2 (`\label{thm:main-alg-cont}`, `\eqref{eq:main-optimality-gap-cont}`):**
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

/-- **Appendix D (`\label{sec:relax-unichain}`, unichain-free continuous-time Theorem 2):**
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

end Papers.arxiv_2306_00196
