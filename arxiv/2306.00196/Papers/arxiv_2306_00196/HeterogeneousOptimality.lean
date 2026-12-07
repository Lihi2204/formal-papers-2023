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

public import Papers.arxiv_2306_00196.HeterogeneousDisagreement

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.MarkovChain.CesaroLimit

/-!
# Heterogeneous Restless Bandits: Conversion Loss, Little's Law, and Theorem 3

This module completes the formalization of Appendix H.2 of `arXiv:2306.00196v3`, building on
`HeterogeneousDisagreement` to establish the conversion-loss bound
(Eq. (48)), the bad-arm synchronization bound via
heterogeneous Little's Law (Eq. (49)), and Theorem 3
(Theorem 3, Eq. (46)) both without and with the
unichain assumption, together with an explicit unconditional 2-type joint non-vacuity witness:

1. **Induced type-specific single-arm policies and real joint stationary distribution**:
   `isStationaryMeasure_hetInducedStateDist`, `hetFTVARealJointDist`, `hetFTVAAverageReward`,
   `hetNArmAverageReward_hetFTVARealJointDist`, `isHetNArmStationaryJointDist_hetFTVARealJointDist`,
   `hetSingleArmRelReward`, `sum_virtual_reward_eq_hetSingleArmRelReward`,
   `hetSingleArmRelReward_inducedSingleArmPolicy`, and
   `exists_isHetFTVAStationaryDist_policyStationary`.
2. **Conversion loss bound (Eq. (48)) and bad-arm bounds**:
   `hetSingleArmRelReward_sub_hetFTVAAverageReward_le`,
   `hetExpectedBadArms_le_hetAvgDisagreeRate_mul_hetMaxMeanSyncTime`, and
   `hetExpectedBadArms_le_half_hetMaxMeanSyncTime_mul_sqrt` (via genuine
   `hetExpectedBadArms_eq_hetAvgDisagreeRate_mul_hetAvgDisagreePeriodLen` and
   `hetAvgDisagreePeriodLen_le_hetMaxMeanSyncTime` from `HeterogeneousDisagreement`).
3. **Theorem 3 and joint non-vacuity witness**:
   `hetSingleArmRelReward_sub_hetFTVAAverageReward_le_div_sqrt`,
   `hetNArmAverageReward_sub_hetFTVAAverageReward_le_without_unichain`,
   `hetNArmAverageReward_sub_hetFTVAAverageReward_le_of_isHetSingleArmLPOptimal`,
   `exists_hetFTVAStationaryDist_optimality_gap_le`, and `exists_theorem3_het_witness`.
4. **Cesàro time-average Theorem 3 and Appendix D**:
   `hetFTVATrajectoryDist`, `hetFTVARealTrajectoryDist`,
   `isHetNArmTrajectoryDist_hetFTVARealTrajectoryDist`,
   `exists_hetFTVAStationaryDist_tendsto_cesaroAvg`,
   `exists_hetFTVATrajectoryDist_optimality_gap_le`, and
   `exists_hetFTVATrajectoryDist_of_realInit_without_unichain`.

## Main declarations

* `hetFTVARealJointDist`, `hetFTVAAverageReward`,
  `isHetNArmStationaryJointDist_hetFTVARealJointDist`, `hetSingleArmRelReward`,
  `hetSingleArmRelReward_inducedSingleArmPolicy`, `exists_isHetFTVAStationaryDist_policyStationary`
* `hetSingleArmRelReward_sub_hetFTVAAverageReward_le`,
  `hetExpectedBadArms_le_hetAvgDisagreeRate_mul_hetMaxMeanSyncTime`,
  `hetExpectedBadArms_le_half_hetMaxMeanSyncTime_mul_sqrt`
* `hetSingleArmRelReward_sub_hetFTVAAverageReward_le_div_sqrt`,
  `hetNArmAverageReward_sub_hetFTVAAverageReward_le_without_unichain`,
  `hetNArmAverageReward_sub_hetFTVAAverageReward_le_of_isHetSingleArmLPOptimal`,
  `exists_hetFTVAStationaryDist_optimality_gap_le`, `exists_theorem3_het_witness`
* `hetFTVATrajectoryDist`, `hetFTVARealTrajectoryDist`,
  `isHetNArmTrajectoryDist_hetFTVARealTrajectoryDist`,
  `exists_hetFTVAStationaryDist_tendsto_cesaroAvg`,
  `exists_hetFTVATrajectoryDist_optimality_gap_le`,
  `exists_hetFTVATrajectoryDist_of_realInit_without_unichain`

## Source correspondence

* `heterogeneous-proof-neurips23f.tex`: Appendix H.2
  (Eq. (45),
  Eq. (46), Eq. (47),
  Eq. (48), Eq. (49)).

## Formalization notes

See `Papers/arxiv_2306_00196/README.md` (`## Formalization Notes`) regarding joint state-action
synchronization time (`HasFiniteSyncTime`) in Assumption 1.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Induced Type-Specific Policies, Real Joint Distribution, and `V_1^rel` Identity -/

section HetInducedPoliciesAndRealDist
variable {S : Type*} [Fintype S]

/-- For any feasible `LP-Het` occupancy family `y` and arm type `k`, `inducedStateDist (y k)` is
stationary for `mdpPolicyTransitionMatrix (P k) (inducedSingleArmPolicy (y k))`. -/
theorem isStationaryMeasure_hetInducedStateDist {K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {β : Fin K → ℝ} {α : ℝ}
    {y : Fin K → S × Fin 2 → ℝ} (hy : IsHetSingleArmLPFeasible P β α y) (k : Fin K) :
    IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (inducedSingleArmPolicy (y k)))
      (inducedStateDist (y k)) :=
  isStationaryMeasure_inducedStateDist (hy.isSingleArmLPFeasible k)

/-- Induced stationary joint distribution of real states and real actions
$(\mathbf{S}(\infty), \mathbf{A}(\infty))$ on `(Fin N → S) × (Fin N → Fin 2)` under
heterogeneous `FTVA({π_k})` with joint real-and-virtual state distribution `μ`. -/
@[expose]
def hetFTVARealJointDist {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (sa : (Fin N → S) × (Fin N → Fin 2)) : ℝ :=
  ∑ sHat : Fin N → S, μ (sa.1, sHat) *
    ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
      hetVirtualActionDist π armType sHat aHat

lemma hetFTVARealJointDist_def {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : hetFTVARealJointDist π armType sel μ = fun sa ↦
      ∑ sHat : Fin N → S, μ (sa.1, sHat) *
        ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
          hetVirtualActionDist π armType sHat aHat := rfl

@[simp, grind =]
lemma hetFTVARealJointDist_apply {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (sa : (Fin N → S) × (Fin N → Fin 2)) :
    hetFTVARealJointDist π armType sel μ sa =
      ∑ sHat : Fin N → S, μ (sa.1, sHat) *
        ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
          hetVirtualActionDist π armType sHat aHat := rfl

/-- Expectation of any test function `F : (Fin N → S) × (Fin N → Fin 2) → ℝ` under
`hetFTVARealJointDist π armType sel μ`. -/
theorem sum_hetFTVARealJointDist_mul {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) (F : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    ∑ x : (Fin N → S) × (Fin N → Fin 2), hetFTVARealJointDist π armType sel μ x * F x =
      ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat *
        ∑ aHat : Fin N → Fin 2,
          hetVirtualActionDist π armType ssHat.2 aHat * F (ssHat.1, sel ssHat.1 ssHat.2 aHat) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [hetFTVARealJointDist_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sHat _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  simp

/-- Long-run average reward per arm $V_N^{\mathrm{FTVA}(\{\bar{\pi}_k\})}$ of heterogeneous
`FTVA({π_k})` under joint real-and-virtual state distribution `μ`. -/
@[expose]
noncomputable def hetFTVAAverageReward {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat *
    ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
      ∑ i : Fin N, r (armType i) (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i)

lemma hetFTVAAverageReward_def {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : hetFTVAAverageReward r π armType sel μ =
      (1 / (N : ℝ)) * ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat *
        ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
          ∑ i : Fin N, r (armType i) (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i) := rfl

section HetRealStationary
variable [DecidableEq S]

/-- `hetNArmAverageReward r armType` evaluated at `hetFTVARealJointDist π armType sel μ`
coincides with `hetFTVAAverageReward r π armType sel μ`. -/
theorem hetNArmAverageReward_hetFTVARealJointDist {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    hetNArmAverageReward r armType (hetFTVARealJointDist π armType sel μ) =
      hetFTVAAverageReward r π armType sel μ := by
  rw [hetNArmAverageReward_def, hetFTVAAverageReward_def]
  congr 1
  have hinner (i : Fin N) :
      ∑ p : S × Fin 2,
          armMarginal (hetFTVARealJointDist π armType sel μ) i p * r (armType i) p.1 p.2 =
        ∑ x : (Fin N → S) × (Fin N → Fin 2),
          hetFTVARealJointDist π armType sel μ x * r (armType i) (x.1 i) (x.2 i) := by
    rw [Fintype.sum_prod_type, ← sum_mul_armMarginal _ (r (armType i)) i]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [sum_hetFTVARealJointDist_mul π armType sel μ (fun x ↦ ∑ i : Fin N,
    r (armType i) (x.1 i) (x.2 i))]

/-- For any stationary heterogeneous `FTVA` distribution `μ` and budget-feasible action selector
`sel`, the induced real state-action distribution `hetFTVARealJointDist π armType sel μ`
satisfies `IsHetNArmStationaryJointDist P armType B`. -/
theorem isHetNArmStationaryJointDist_hetFTVARealJointDist {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    {ν : Fin K → S → ℝ} {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    IsHetNArmStationaryJointDist P armType B (hetFTVARealJointDist π armType sel μ) := by
  rw [isHetNArmStationaryJointDist_iff]
  refine ⟨fun sa ↦ ?_, ?_, fun sa hpos ↦ ?_, fun i u ↦ ?_⟩
  · rw [hetFTVARealJointDist_apply]
    exact Finset.sum_nonneg fun sHat _ ↦
      mul_nonneg (hμ.isProbDist.nonneg (sa.1, sHat))
        (Finset.sum_nonneg fun aHat _ ↦
          (isProbDist_hetVirtualActionDist hπ armType sHat).nonneg aHat)
  · have htot := sum_hetFTVARealJointDist_mul π armType sel μ (fun _ ↦ 1)
    simp_rw [mul_one, (isProbDist_hetVirtualActionDist hπ armType _).sum_eq_one, mul_one,
      hμ.isProbDist.sum_eq_one] at htot
    exact htot
  · rw [hetFTVARealJointDist_apply] at hpos
    by_contra hne
    have h0 :
        ∑ sHat : Fin N → S, μ (sa.1, sHat) *
          ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
            hetVirtualActionDist π armType sHat aHat = 0 := by
      refine Finset.sum_eq_zero fun sHat _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun aHat haHat ↦ ?_)
      have hbud := (hsel sa.1 sHat aHat).1
      rw [(Finset.mem_filter.mp haHat).2] at hbud
      exact (hne hbud).elim
    linarith
  · have hLHS :
        ∑ s' : S, ∑ a : Fin 2,
            armMarginal (hetFTVARealJointDist π armType sel μ) i (s', a) *
              P (armType i) s' a u =
          ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat *
            ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
              P (armType i) (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i) u := by
      calc ∑ s' : S, ∑ a : Fin 2,
              armMarginal (hetFTVARealJointDist π armType sel μ) i (s', a) *
                P (armType i) s' a u
          = ∑ s' : S, ∑ a : Fin 2,
              P (armType i) s' a u *
                armMarginal (hetFTVARealJointDist π armType sel μ) i (s', a) :=
            Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        _ = ∑ x : (Fin N → S) × (Fin N → Fin 2),
              hetFTVARealJointDist π armType sel μ x * P (armType i) (x.1 i) (x.2 i) u :=
            sum_mul_armMarginal (hetFTVARealJointDist π armType sel μ)
              (fun s' a ↦ P (armType i) s' a u) i
        _ = _ := sum_hetFTVARealJointDist_mul π armType sel μ
              (fun x ↦ P (armType i) (x.1 i) (x.2 i) u)
    have hRHS :
        ∑ a : Fin 2, armMarginal (hetFTVARealJointDist π armType sel μ) i (u, a) =
          ∑ ssHat : (Fin N → S) × (Fin N → S),
            μ ssHat * (if ssHat.1 i = u then 1 else 0) := by
      calc ∑ a : Fin 2, armMarginal (hetFTVARealJointDist π armType sel μ) i (u, a)
          = ∑ a : Fin 2, ∑ x : (Fin N → S) × (Fin N → Fin 2),
              hetFTVARealJointDist π armType sel μ x *
                (if x.1 i = u ∧ x.2 i = a then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [armMarginal_apply, Finset.sum_filter]
            exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        _ = ∑ x : (Fin N → S) × (Fin N → Fin 2),
              hetFTVARealJointDist π armType sel μ x * (if x.1 i = u then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.mul_sum]
            by_cases hx : x.1 i = u <;> simp [hx]
        _ = _ := by
            rw [sum_hetFTVARealJointDist_mul π armType sel μ
              (fun x ↦ if x.1 i = u then 1 else 0)]
            refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
            congr 1
            change (∑ aHat : Fin N → Fin 2,
                hetVirtualActionDist π armType ssHat.2 aHat *
                  (if ssHat.1 i = u then 1 else 0)) = if ssHat.1 i = u then 1 else 0
            rw [← Finset.sum_mul,
              (isProbDist_hetVirtualActionDist hπ armType ssHat.2).sum_eq_one, one_mul]
    rw [hLHS, hRHS]
    conv_rhs => rw [← hμ.isStationaryMeasure]
    simp_rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨s, sHat⟩ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    have hstep (s' : Fin N → S) :
        ∑ sHat' : Fin N → S,
            hetFTVAJointMatrix P π armType sel (s, sHat) (s', sHat') *
              (if s' i = u then 1 else 0) =
          (∑ sHat' : Fin N → S, hetFTVAJointMatrix P π armType sel (s, sHat) (s', sHat')) *
            (if s' i = u then 1 else 0) := (Finset.sum_mul _ _ _).symm
    have hvirt_marg (s' : Fin N → S) :
        ∑ sHat' : Fin N → S, hetFTVAJointMatrix P π armType sel (s, sHat) (s', sHat') =
          ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType sHat aHat *
            ∏ m : Fin N, P (armType m) (s m) (sel s sHat aHat m) (s' m) := by
      simp_rw [hetFTVAJointMatrix_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun aHat _ ↦ by
        rw [← Finset.mul_sum, sum_virtual_hetFTVACoupledStateStep_eq hP]
    simp_rw [hstep, hvirt_marg, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    let g : Fin N → S → ℝ := fun m v ↦
      P (armType m) (s m) (sel s sHat aHat m) v * (if m = i then (if v = u then 1 else 0) else 1)
    have hprod_g (s' : Fin N → S) :
        (∏ m : Fin N, P (armType m) (s m) (sel s sHat aHat m) (s' m)) *
            (if s' i = u then 1 else 0) = ∏ m : Fin N, g m (s' m) := by
      dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
    simp_rw [hprod_g]
    rw [← Fintype.prod_sum g, Finset.prod_eq_single i]
    · simp [g]
    · intro m _ hmi; simp [g, hmi, (hP (armType m)).sum_eq_one]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Unconditional existence of a stationary joint heterogeneous `FTVA` distribution under
unichain transition kernels `hU` with type-wise stationary state marginals `policyStationary`. -/
theorem exists_isHetFTVAStationaryDist_policyStationary {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} (hU : ∀ k : Fin K, IsUnichainMDP (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ,
      IsHetFTVAStationaryDist P π
        (fun k ↦ policyStationary ((hU k).isUnichain_stochastic (hπ k))) armType sel μ :=
  exists_isHetFTVAStationaryDist (fun k ↦ (hU k).isMDPTransitionKernel) hπ
    (fun k ↦ isProbDist_policyStationary ((hU k).isUnichain_stochastic (hπ k)))
    (fun k ↦ isStationaryMeasure_policyStationary ((hU k).isUnichain_stochastic (hπ k)))
    armType sel
end HetRealStationary

/-- Relaxed single-armed average reward $V_1^{\mathrm{rel}}$
$\sum_{k \in [K]} \beta_k \sum_{s, a} \nu_k(s) \bar{\pi}_k(a \mid s) r_k(s, a)$. -/
@[expose]
noncomputable def hetSingleArmRelReward {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (ν : Fin K → S → ℝ) (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K) : ℝ :=
  ∑ k : Fin K, typeFraction armType k * singleArmRewardWithInit (r k) (π k) (ν k)

lemma hetSingleArmRelReward_def {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (ν : Fin K → S → ℝ) (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K) :
    hetSingleArmRelReward r ν π armType =
      ∑ k : Fin K, typeFraction armType k * singleArmRewardWithInit (r k) (π k) (ν k) := rfl

/-- Arm-averaged representation of `hetSingleArmRelReward`. -/
theorem hetSingleArmRelReward_eq_sum_arms {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (ν : Fin K → S → ℝ) (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K) :
    hetSingleArmRelReward r ν π armType = (1 / (N : ℝ)) *
        ∑ i : Fin N, singleArmRewardWithInit (r (armType i)) (π (armType i)) (ν (armType i)) :=
  (one_div_mul_sum_armType_eq armType (fun k ↦ singleArmRewardWithInit (r k) (π k) (ν k))).symm

/-- For any feasible `LP-Het` occupancy family `y`, `hetSingleArmRelReward` under the induced
policies and state distributions equals `hetSingleArmLPObj r (typeFraction armType) y`. -/
theorem hetSingleArmRelReward_inducedSingleArmPolicy {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    {P : Fin K → S → Fin 2 → S → ℝ} {armType : Fin N → Fin K} {α : ℝ}
    {y : Fin K → S × Fin 2 → ℝ} (hy : IsHetSingleArmLPFeasible P (typeFraction armType) α y) :
    hetSingleArmRelReward r (fun k ↦ inducedStateDist (y k))
        (fun k ↦ inducedSingleArmPolicy (y k)) armType =
      hetSingleArmLPObj r (typeFraction armType) y := by
  rw [hetSingleArmRelReward_def, hetSingleArmLPObj_eq_sum_singleArmLPObj]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [singleArmRewardWithInit_inducedSingleArmPolicy (r k) (hy.isSingleArmLPFeasible k)]

private lemma sum_hetProdStateDist_hetVirtualActionDist_coord {N K : ℕ}
    {ν : Fin K → S → ℝ} (hν : ∀ k : Fin K, IsProbDist (ν k))
    {π : Fin K → Matrix S (Fin 2) ℝ} (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    (armType : Fin N → Fin K) (f : S → Fin 2 → ℝ) (i : Fin N) :
    ∑ sHat : Fin N → S, hetProdStateDist ν armType sHat *
        ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType sHat aHat * f (sHat i) (aHat i) =
      ∑ s : S, ν (armType i) s * ∑ a : Fin 2, π (armType i) s a * f s a := by
  let g : Fin N → S → Fin 2 → ℝ := fun m s a ↦
    (ν (armType m) s * π (armType m) s a) * (if m = i then f s a else 1)
  have hrew : ∑ sHat : Fin N → S, hetProdStateDist ν armType sHat *
        ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType sHat aHat * f (sHat i) (aHat i) =
      ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2, ∏ m : Fin N, g m (sHat m) (aHat m) := by
    refine Finset.sum_congr rfl fun sHat _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [hetProdStateDist_apply, hetVirtualActionDist_apply, Finset.prod_mul_distrib, mul_assoc]
  rw [hrew]
  have h1 (sHat : Fin N → S) : ∑ aHat : Fin N → Fin 2, ∏ m : Fin N, g m (sHat m) (aHat m) =
        ∏ m : Fin N, ∑ a : Fin 2, g m (sHat m) a :=
    (Fintype.prod_sum (fun m a ↦ g m (sHat m) a)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun m s ↦ ∑ a : Fin 2, g m s a)]
  rw [Finset.prod_eq_single i]
  · simp only [g, ↓reduceIte, mul_assoc]; simp_rw [← Finset.mul_sum]
  · intro m _ hmi; simp only [g, hmi, ↓reduceIte, mul_one]
    simp_rw [← Finset.mul_sum, (hπ (armType m)).row_sum, mul_one, (hν (armType m)).sum_eq_one]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Under any joint distribution `μ` with virtual state marginal `hetProdStateDist ν armType`,
expected average virtual reward equals `hetSingleArmRelReward r ν π armType`. -/
theorem sum_virtual_reward_eq_hetSingleArmRelReward {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    {ν : Fin K → S → ℝ} (hν : ∀ k : Fin K, IsProbDist (ν k))
    {π : Fin K → Matrix S (Fin 2) ℝ} (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    (armType : Fin N → Fin K) {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = hetProdStateDist ν armType sHat) :
    (1 / (N : ℝ)) * ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat *
        ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
          ∑ i : Fin N, r (armType i) (ssHat.2 i) (aHat i) =
      hetSingleArmRelReward r ν π armType := by
  rw [hetSingleArmRelReward_eq_sum_arms]; congr 1; rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hvirt, Finset.mul_sum]
  rw [(Finset.sum_congr rfl fun sHat _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  rw [sum_hetProdStateDist_hetVirtualActionDist_coord hν hπ armType (r (armType i)) i,
    singleArmRewardWithInit_def]
end HetInducedPoliciesAndRealDist

/-! ### Part 2: Conversion Loss Bound (Eq. (48)) -/

section HetConversionBound
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Eq. (48) (Appendix H.2):**
$V_1^{\mathrm{rel}} - V_N^{\mathrm{FTVA}(\{\bar{\pi}_k\})} \le \frac{2 r_{\max}}{N}
\mathbb{E}[\text{\# bad arms}]$. -/
theorem hetSingleArmRelReward_sub_hetFTVAAverageReward_le {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) {ν : Fin K → S → ℝ}
    (hν : ∀ k : Fin K, IsProbDist (ν k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    hetSingleArmRelReward r ν π armType - hetFTVAAverageReward r π armType sel μ ≤
      (2 * hetMaxAbsReward r / (N : ℝ)) * hetExpectedBadArms π armType sel μ := by
  rw [← sum_virtual_reward_eq_hetSingleArmRelReward r hν hπ armType hμ.sum_real_eq_hetProdStateDist,
    hetFTVAAverageReward_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hrew : (2 * hetMaxAbsReward r / (N : ℝ)) * hetExpectedBadArms π armType sel μ =
      (1 / (N : ℝ)) * ∑ ssHat : (Fin N → S) × (Fin N → S), μ ssHat *
        ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
          (2 * hetMaxAbsReward r * (((Finset.univ.filter fun i : Fin N ↦
            (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) ≠ (ssHat.2 i, aHat i)).card : ℕ) : ℝ)) := by
    rw [hetExpectedBadArms_def, div_eq_mul_one_div,
      mul_comm (2 * hetMaxAbsReward r) (1 / (N : ℝ)), mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
    rw [← mul_assoc, mul_comm (2 * hetMaxAbsReward r) (μ ssHat), mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun aHat _ ↦ by ring
  rw [hrew]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ssHat _ ↦ ?_) (by positivity)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun aHat _ ↦ ?_) (hμ.isProbDist.nonneg ssHat)
  rw [← mul_sub, ← Finset.sum_sub_distrib]; refine mul_le_mul_of_nonneg_left ?_
    ((isProbDist_hetVirtualActionDist hπ armType ssHat.2).nonneg aHat)
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hbad : (ssHat.1 i, sel ssHat.1 ssHat.2 aHat i) = (ssHat.2 i, aHat i)
  · simp only [ne_eq, hbad, not_true_eq_false, ↓reduceIte, Nat.cast_zero, mul_zero]
    obtain ⟨hs, ha⟩ := Prod.ext_iff.mp hbad; dsimp only at hs ha; rw [hs, ha, sub_self]
  · simp only [ne_eq, hbad, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
    exact sub_le_two_mul_hetMaxAbsReward r (armType i) (ssHat.2 i) (aHat i)
      (armType i) (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i)
end HetConversionBound

/-! ### Part 3: Heterogeneous Bad-Arms Synchronization Bounds via Little's Law -/

section HetBadArmsSynchronizationBounds
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Replacing `a` by `aHat` increases `realMeanSyncTime` by at most `hetMaxMeanSyncTime` when
`a ≠ aHat`. -/
theorem realMeanSyncTime_le_match_add_ite_hetMaxMeanSyncTime {K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) (k : Fin K)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    realMeanSyncTime (hP k) (hπ k) (s, a, sHat, aHat) ≤
      realMeanSyncTime (hP k) (hπ k) (s, aHat, sHat, aHat) +
        (if a ≠ aHat then hetMaxMeanSyncTime hP hπ else 0) := by
  by_cases ha : a = aHat
  · simp only [ne_eq, ha, not_true_eq_false, ↓reduceIte, add_zero, le_rfl]
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
    linarith [realMeanSyncTime_le_hetMaxMeanSyncTime hSA k (s, a, sHat, aHat),
      realMeanSyncTime_nonneg (hP k) (hπ k) (s, aHat, sHat, aHat)]

/-- Combining heterogeneous excursion identity and survival domination yields
`hetExpectedBadArms π armType sel μ ≤ hetAvgDisagreeRate ν π armType B * hetMaxMeanSyncTime hP hπ`.
-/
theorem hetExpectedBadArms_le_hetAvgDisagreeRate_mul_hetMaxMeanSyncTime {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k)) {ν : Fin K → S → ℝ}
    {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    hetExpectedBadArms π armType sel μ ≤
      hetAvgDisagreeRate ν π armType B * hetMaxMeanSyncTime hP hπ := by
  rw [← hetTotalDisagreePeriodWork_eq_hetExpectedBadArms hSA hμ]
  exact hetTotalDisagreePeriodWork_le_hetAvgDisagreeRate_mul_hetMaxMeanSyncTime hSA hsel hμ

/-- **Combined heterogeneous bad-arms bound:** $\mathbb{E}[\text{\# bad arms}] \le \frac{1}{2}
\overline{\tau}^{\mathrm{sync}}_{\max} \sqrt{N}$. -/
theorem hetExpectedBadArms_le_half_hetMaxMeanSyncTime_mul_sqrt {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k))
    {ν : Fin K → S → ℝ} (hν : ∀ k : Fin K, IsProbDist (ν k)) {armType : Fin N → Fin K}
    (hB : ∑ i : Fin N, ∑ s : S, ν (armType i) s * π (armType i) s 1 = (B : ℝ))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    hetExpectedBadArms π armType sel μ ≤
      (1 / 2) * hetMaxMeanSyncTime hP hπ * Real.sqrt (N : ℝ) := by
  calc hetExpectedBadArms π armType sel μ
      = hetAvgDisagreeRate ν π armType B * hetAvgDisagreePeriodLen P π ν armType B sel μ :=
        hetExpectedBadArms_eq_hetAvgDisagreeRate_mul_hetAvgDisagreePeriodLen hSA hsel hμ
    _ ≤ hetAvgDisagreeRate ν π armType B * hetMaxMeanSyncTime hP hπ := mul_le_mul_of_nonneg_left
          (hetAvgDisagreePeriodLen_le_hetMaxMeanSyncTime hSA hν hsel hμ)
          (hetAvgDisagreeRate_nonneg hν hπ armType B)
    _ ≤ (Real.sqrt (N : ℝ) / 2) * hetMaxMeanSyncTime hP hπ :=
        mul_le_mul_of_nonneg_right (hetAvgDisagreeRate_le_half_sqrt hν hπ armType hB)
          (hetMaxMeanSyncTime_nonneg hP hπ)
    _ = (1 / 2) * hetMaxMeanSyncTime hP hπ * Real.sqrt (N : ℝ) := by ring
end HetBadArmsSynchronizationBounds

/-! ### Part 4: Theorem 3 and 2-Type Joint Witness -/

section Theorem3HeterogeneousOptimality
variable {S : Type*} [Fintype S]

private lemma het_budget_le_arms_of_lpFeasible {N K B : ℕ} (hN : 0 < N)
    {P : Fin K → S → Fin 2 → S → ℝ} {armType : Fin N → Fin K} {α : ℝ}
    {y : Fin K → S × Fin 2 → ℝ} (hy : IsHetSingleArmLPFeasible P (typeFraction armType) α y)
    (hB : (B : ℝ) = α * (N : ℝ)) : B ≤ N := by
  have hα_le : α ≤ 1 := by
    rw [← hy.budget, ← sum_typeFraction hN armType]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (typeFraction_nonneg armType k) ?_
    rw [← hy.sum_eq_one k, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Fin.sum_univ_two]
    linarith [hy.nonneg k (s, 0)]
  exact Nat.cast_le.mp (hB ▸ mul_le_of_le_one_left (Nat.cast_nonneg N) hα_le)

variable [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma two_div_sq_mul_half_mul_eq_het (a b s : ℝ) (hs : s ≠ 0) :
    (2 * a / (s * s)) * ((1 / 2) * b * s) = a * b / s := by field_simp [hs]

/-- **Theorem 3 conversion loss bound (Eq. (47), Appendix H.2):**
$V_1^{\mathrm{rel}} - V_N^{\mathrm{FTVA}(\{\bar{\pi}_k\})} \le r_{\max}
\overline{\tau}^{\mathrm{sync}}_{\max} / \sqrt{N}$. -/
theorem hetSingleArmRelReward_sub_hetFTVAAverageReward_le_div_sqrt {N K B : ℕ} (hN : 0 < N)
    (r : Fin K → S → Fin 2 → ℝ) {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)} {hπ : ∀ k : Fin K, IsStochasticMatrix (π k)}
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k) (hπ k))
    {ν : Fin K → S → ℝ} (hν : ∀ k : Fin K, IsProbDist (ν k)) {armType : Fin N → Fin K}
    (hB : ∑ i : Fin N, ∑ s : S, ν (armType i) s * π (armType i) s 1 = (B : ℝ))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    hetSingleArmRelReward r ν π armType - hetFTVAAverageReward r π armType sel μ ≤
      hetMaxAbsReward r * hetMaxMeanSyncTime hP hπ / Real.sqrt (N : ℝ) := by
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
  have hloss :=
    hetSingleArmRelReward_sub_hetFTVAAverageReward_le r hπ hν armType sel hμ
  calc hetSingleArmRelReward r ν π armType - hetFTVAAverageReward r π armType sel μ
      ≤ (2 * hetMaxAbsReward r / (N : ℝ)) * hetExpectedBadArms π armType sel μ := hloss
    _ ≤ (2 * hetMaxAbsReward r / (N : ℝ)) *
          ((1 / 2) * hetMaxMeanSyncTime hP hπ * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left
          (hetExpectedBadArms_le_half_hetMaxMeanSyncTime_mul_sqrt hSA hν hB hsel hμ)
          (div_nonneg (mul_nonneg (by positivity) (hetMaxAbsReward_nonneg r)) (Nat.cast_nonneg N))
    _ = (2 * hetMaxAbsReward r / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) *
          ((1 / 2) * hetMaxMeanSyncTime hP hπ * Real.sqrt (N : ℝ)) := by rw [← hN_sq]
    _ = hetMaxAbsReward r * hetMaxMeanSyncTime hP hπ / Real.sqrt (N : ℝ) :=
        two_div_sq_mul_half_mul_eq_het _ _ _ hsqrt_ne

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma het_budget_sum_of_inducedStateDist {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {armType : Fin N → Fin K} {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {yStar : Fin K → S × Fin 2 → ℝ}
    (hFeas : IsHetSingleArmLPFeasible P (typeFraction armType) α yStar) :
    ∑ i : Fin N, ∑ s : S,
        inducedStateDist (yStar (armType i)) s *
          inducedSingleArmPolicy (yStar (armType i)) s 1 = (B : ℝ) := by
  have hα_sum : ∑ k : Fin K, typeFraction armType k *
      ∑ s : S, inducedStateDist (yStar k) s * inducedSingleArmPolicy (yStar k) s 1 = α := by
    calc ∑ k : Fin K, typeFraction armType k *
            ∑ s : S, inducedStateDist (yStar k) s * inducedSingleArmPolicy (yStar k) s 1
        = ∑ k : Fin K, ∑ s : S, typeFraction armType k * yStar k (s, 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_inducedStateDist_mul_inducedSingleArmPolicy_one (hFeas.isSingleArmLPFeasible k),
            Finset.mul_sum]
      _ = α := hFeas.budget
  exact sum_arm_active_eq_budget_of_sum_typeFraction
    (fun k ↦ inducedStateDist (yStar k)) (fun k ↦ inducedSingleArmPolicy (yStar k))
    armType hα_sum hB

/-- **Theorem 3 (Eq. (46), unichain-free
optimality gap bound):** without assuming unichain MDPs, initializing virtual arms from
`inducedStateDist (yStar k)` yields an $O(1/\sqrt{N})$ optimality gap. -/
theorem hetNArmAverageReward_sub_hetFTVAAverageReward_le_without_unichain {N K B : ℕ}
    (hN : 0 < N) (r : Fin K → S → Fin 2 → ℝ)
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {armType : Fin N → Fin K}
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : Fin K → S × Fin 2 → ℝ}
    (hyStar : IsHetSingleArmLPOptimal P r (typeFraction armType) α yStar)
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k)
      (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsHetFTVAStationaryDist P (fun k ↦ inducedSingleArmPolicy (yStar k))
      (fun k ↦ inducedStateDist (yStar k)) armType sel μ) {μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμOpt : IsHetNArmStationaryJointDist P armType B μOpt) : hetNArmAverageReward r armType μOpt -
        hetFTVAAverageReward r (fun k ↦ inducedSingleArmPolicy (yStar k)) armType sel μ ≤
      hetSingleArmRelReward r (fun k ↦ inducedStateDist (yStar k))
        (fun k ↦ inducedSingleArmPolicy (yStar k)) armType -
        hetFTVAAverageReward r (fun k ↦ inducedSingleArmPolicy (yStar k)) armType sel μ ∧
    hetSingleArmRelReward r (fun k ↦ inducedStateDist (yStar k))
        (fun k ↦ inducedSingleArmPolicy (yStar k)) armType -
        hetFTVAAverageReward r (fun k ↦ inducedSingleArmPolicy (yStar k)) armType sel μ ≤
      hetMaxAbsReward r * hetMaxMeanSyncTime hP (fun k ↦
            isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)) /
        Real.sqrt (N : ℝ) := by
  have hFeas := hyStar.isHetSingleArmLPFeasible; refine ⟨?_, ?_⟩
  · have hrel := hetNArmAverageReward_le_hetSingleArmLPObj_of_isHetSingleArmLPOptimal
      hN hB hμOpt hyStar
    rw [← hetSingleArmRelReward_inducedSingleArmPolicy r hFeas] at hrel; linarith
  · exact hetSingleArmRelReward_sub_hetFTVAAverageReward_le_div_sqrt hN r hSA
      (fun k ↦ isProbDist_inducedStateDist (hFeas.isSingleArmLPFeasible k))
      (het_budget_sum_of_inducedStateDist hB hFeas) hsel hμ

/-- **Theorem 3 (Eq. (46), unichain
optimality gap bound):** under unichain MDPs `hU` and `HasFiniteSyncTime` (`hSA`) for each induced
type-specific policy $\bar{\pi}_k^*$, heterogeneous `FTVA` achieves an $O(1/\sqrt{N})$
optimality gap. -/
theorem hetNArmAverageReward_sub_hetFTVAAverageReward_le_of_isHetSingleArmLPOptimal {N K B : ℕ}
    (hN : 0 < N) (r : Fin K → S → Fin 2 → ℝ)
    {P : Fin K → S → Fin 2 → S → ℝ} (hU : ∀ k : Fin K, IsUnichainMDP (P k))
    {armType : Fin N → Fin K}
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : Fin K → S × Fin 2 → ℝ}
    (hyStar : IsHetSingleArmLPOptimal P r (typeFraction armType) α yStar)
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hU k).isMDPTransitionKernel
      (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)))
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsHetFTVAStationaryDist P (fun k ↦ inducedSingleArmPolicy (yStar k))
      (fun k ↦ policyStationary ((hU k).isUnichain_stochastic
        (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k))))
      armType sel μ) {μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμOpt : IsHetNArmStationaryJointDist P armType B μOpt) : hetNArmAverageReward r armType μOpt -
        hetFTVAAverageReward r (fun k ↦ inducedSingleArmPolicy (yStar k)) armType sel μ ≤
      hetSingleArmRelReward r (fun k ↦ policyStationary ((hU k).isUnichain_stochastic
          (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k))))
        (fun k ↦ inducedSingleArmPolicy (yStar k)) armType -
        hetFTVAAverageReward r (fun k ↦ inducedSingleArmPolicy (yStar k)) armType sel μ ∧
    hetSingleArmRelReward r (fun k ↦ policyStationary ((hU k).isUnichain_stochastic
          (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k))))
        (fun k ↦ inducedSingleArmPolicy (yStar k)) armType -
        hetFTVAAverageReward r (fun k ↦ inducedSingleArmPolicy (yStar k)) armType sel μ ≤
      hetMaxAbsReward r * hetMaxMeanSyncTime (fun k ↦ (hU k).isMDPTransitionKernel) (fun k ↦
            isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)) /
        Real.sqrt (N : ℝ) := by
  have hFeas := hyStar.isHetSingleArmLPFeasible
  have hstat_eq : (fun k : Fin K ↦ policyStationary ((hU k).isUnichain_stochastic
        (isStochasticMatrix_inducedSingleArmPolicy (hFeas.nonneg k)))) =
        fun k : Fin K ↦ inducedStateDist (yStar k) := by
    ext k s; rw [policyStationary_inducedSingleArmPolicy (hU k) (hFeas.isSingleArmLPFeasible k),
      inducedStateDist_apply]
  rw [hstat_eq] at hμ ⊢
  exact hetNArmAverageReward_sub_hetFTVAAverageReward_le_without_unichain hN r
    (fun k ↦ (hU k).isMDPTransitionKernel) hB hyStar hSA hsel hμ hμOpt

/-- Unconditional existence of a stationary joint distribution and $O(1/\sqrt{N})$ optimality
gap for heterogeneous `FTVA` under the canonical action selector `ftvaActionSelect B`. -/
theorem exists_hetFTVAStationaryDist_optimality_gap_le {N K B : ℕ} (hN : 0 < N)
    (r : Fin K → S → Fin 2 → ℝ) {P : Fin K → S → Fin 2 → S → ℝ}
    (hU : ∀ k : Fin K, IsUnichainMDP (P k)) {armType : Fin N → Fin K}
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : Fin K → S × Fin 2 → ℝ}
    (hyStar : IsHetSingleArmLPOptimal P r (typeFraction armType) α yStar)
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hU k).isMDPTransitionKernel
      (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k))) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ,
      IsHetFTVAStationaryDist P (fun k ↦ inducedSingleArmPolicy (yStar k))
        (fun k ↦ policyStationary ((hU k).isUnichain_stochastic
          (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k))))
        armType (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ∧
      IsHetNArmStationaryJointDist P armType B
        (hetFTVARealJointDist (fun k ↦ inducedSingleArmPolicy (yStar k)) armType
          (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ) ∧
      ∀ μOpt : (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsHetNArmStationaryJointDist P armType B μOpt →
          hetNArmAverageReward r armType μOpt -
              hetFTVAAverageReward r (fun k ↦ inducedSingleArmPolicy (yStar k)) armType
                (fun _ _ aHat ↦ ftvaActionSelect B aHat) μ ≤
            hetMaxAbsReward r *
              hetMaxMeanSyncTime (fun k ↦ (hU k).isMDPTransitionKernel) (fun k ↦
                isStochasticMatrix_inducedSingleArmPolicy
                  (hyStar.isHetSingleArmLPFeasible.nonneg k)) /
              Real.sqrt (N : ℝ) := by
  let hπOpt : ∀ k : Fin K, IsStochasticMatrix (inducedSingleArmPolicy (yStar k)) :=
    fun k ↦ isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)
  have hBN : B ≤ N := het_budget_le_arms_of_lpFeasible hN hyStar.isHetSingleArmLPFeasible hB
  have hsel :
      ∀ s sHat : Fin N → S, ∀ aHat, IsFTVAActionSelection B aHat (ftvaActionSelect B aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  obtain ⟨μ, hμ⟩ := exists_isHetFTVAStationaryDist_policyStationary hU hπOpt armType
    (fun _ _ aHat ↦ ftvaActionSelect B aHat)
  refine ⟨μ, hμ, isHetNArmStationaryJointDist_hetFTVARealJointDist
    (fun k ↦ (hU k).isMDPTransitionKernel) hπOpt hsel hμ, fun μOpt hμOpt ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hetNArmAverageReward_sub_hetFTVAAverageReward_le_of_isHetSingleArmLPOptimal
    hN r hU hB hyStar hSA hsel hμ hμOpt
  exact h1.trans h2
end Theorem3HeterogeneousOptimality

/-! ### Part 5: Explicit Unconditional 2-Type Joint Non-Vacuity Witness -/

section Theorem3HetWitness

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private noncomputable def hetWitnessKernel (k _s a s' : Fin 2) : ℝ :=
  if k = 0 then 1 / 2
  else if a = 0 then (if s' = 0 then 3 / 4 else 1 / 4)
  else (if s' = 0 then 1 / 4 else 3 / 4)

private noncomputable def hetWitnessReward (k s a : Fin 2) : ℝ :=
  if k = 0 then (if a = 1 then 1 else 0)
  else (if s = 1 then 1 else 0)

private noncomputable def hetWitnessYStar (k : Fin 2) (p : Fin 2 × Fin 2) : ℝ :=
  if k = 0 then (if p.2 = 1 then 1 / 2 else 0)
  else if p.2 = 0 then (if p.1 = 0 then 3 / 4 else 1 / 4) else 0

private lemma typeFraction_id_fin2 (k : Fin 2) : typeFraction (id : Fin 2 → Fin 2) k = 1 / 2 := by
  rw [typeFraction_apply]
  fin_cases k <;> norm_num [Finset.filter_eq']

private lemma isUnichainMDP_hetWitnessKernel (k : Fin 2) :
    IsUnichainMDP (hetWitnessKernel k) := by
  rw [isUnichainMDP_iff_forall_deterministic_matrix]
  have hMDP : IsMDPTransitionKernel (hetWitnessKernel k) := by
    intro a; rw [isStochasticMatrix_iff]
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · fin_cases k <;> fin_cases s <;> fin_cases a <;> fin_cases s' <;>
        norm_num [hetWitnessKernel]
    · fin_cases k <;> fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_two, hetWitnessKernel]
  refine ⟨hMDP, fun d ↦ ?_⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s s' ↦ hetWitnessKernel k s (d s) s'
  have hM : IsStochasticMatrix M := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun s s' ↦ hMDP.nonneg s (d s) s', fun s ↦ hMDP.sum_eq_one s (d s)⟩
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hM]
  refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one]
  change 0 < hetWitnessKernel k x (d x) 0
  rcases fin_two_cases k with rfl | rfl <;> rcases fin_two_cases (d x) with hd | hd <;>
    simp [hetWitnessKernel, hd]

private lemma isHetSingleArmLPOptimal_hetWitnessYStar :
    IsHetSingleArmLPOptimal hetWitnessKernel hetWitnessReward
      (typeFraction (id : Fin 2 → Fin 2)) (1 / 2) hetWitnessYStar := by
  rw [isHetSingleArmLPOptimal_iff]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [isHetSingleArmLPFeasible_iff]
    refine ⟨?_, fun k s ↦ ?_, fun k ↦ ?_, fun k p ↦ ?_⟩
    · simp only [Fin.sum_univ_two, typeFraction_id_fin2, hetWitnessYStar]
      norm_num
    · fin_cases k <;> fin_cases s <;>
        norm_num [Fin.sum_univ_two, hetWitnessKernel, hetWitnessYStar]
    · fin_cases k <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, hetWitnessYStar]
    · rcases p with ⟨s, a⟩
      fin_cases k <;> fin_cases s <;> fin_cases a <;> norm_num [hetWitnessYStar]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hbud := hy.budget
    simp only [Fin.sum_univ_two, typeFraction_id_fin2] at hbud
    have hflow11 := hy.flow_balance 1 1
    simp only [Fin.sum_univ_two, hetWitnessKernel, h10, ↓reduceIte] at hflow11
    have hsum1 := hy.sum_eq_one 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum1
    have hnn10 : 0 ≤ y 1 (0, 1) := hy.nonneg 1 (0, 1)
    have hnn11 : 0 ≤ y 1 (1, 1) := hy.nonneg 1 (1, 1)
    rw [hetSingleArmLPObj_def, hetSingleArmLPObj_def]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, typeFraction_id_fin2,
      hetWitnessReward, hetWitnessYStar]
    norm_num
    linarith

private lemma hasFiniteSyncTime_hetWitness (k : Fin 2) :
    HasFiniteSyncTime (isUnichainMDP_hetWitnessKernel k).isMDPTransitionKernel
      (isStochasticMatrix_inducedSingleArmPolicy
        (isHetSingleArmLPOptimal_hetWitnessYStar.isHetSingleArmLPFeasible.nonneg k)) := by
  let hP := (isUnichainMDP_hetWitnessKernel k).isMDPTransitionKernel
  let hπ := isStochasticMatrix_inducedSingleArmPolicy
    (isHetSingleArmLPOptimal_hetWitnessYStar.isHetSingleArmLPFeasible.nonneg k)
  let κ := leaderFollowerKernel hP hπ
  intro x
  rw [meanSyncTime_apply, lt_top_iff_ne_top]
  refine κ.meanSetHittingTime_ne_top_of_finite
    (DiscreteMeasurableSpace.forall_measurableSet (syncSet (Fin 2))) (fun w ↦ ⟨1, ?_⟩) x
  rw [pow_one]
  let z : LFState (Fin 2) := if k = 0 then (0, 1, 0, 1) else (0, 0, 0, 0)
  have hz : z ∈ syncSet (Fin 2) := by dsimp only [z]; split_ifs <;> exact ⟨rfl, rfl⟩
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hz))
  rw [leaderFollowerKernel_apply_singleton, ENNReal.ofReal_pos, leaderFollowerMatrix_apply]
  rcases w with ⟨s, a, sHat, aHat⟩
  rcases fin_two_cases k with rfl | rfl <;>
    rcases fin_two_cases s with rfl | rfl <;>
    rcases fin_two_cases a with rfl | rfl <;>
    rcases fin_two_cases sHat with rfl | rfl <;>
    rcases fin_two_cases aHat with rfl | rfl <;>
    simp [z, coupledArmStep_apply, hetWitnessKernel, inducedSingleArmPolicy_apply,
      hetWitnessYStar]

/-- **Unconditional 2-type joint non-vacuity witness for Theorem 3:**
for $K = 2$ distinct arm types (`hetWitnessKernel 0 ≠ hetWitnessKernel 1`,
`hetWitnessReward 0 ≠ hetWitnessReward 1`), $S = \mathrm{Fin}\,2$, $N = 2$ arms, budget $B = 1$,
and $\alpha = 1/2$, all hypotheses of Theorem 3 are jointly satisfied under standard Lean axioms,
yielding a stationary heterogeneous `FTVA` distribution `μ` whose induced real distribution is
valid and satisfies the $O(1/\sqrt{N})$ optimality gap bound. -/
theorem exists_theorem3_het_witness :
    ∃ (P : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (r : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (armType : Fin 2 → Fin 2) (yStar : Fin 2 → Fin 2 × Fin 2 → ℝ)
      (hU : ∀ k : Fin 2, IsUnichainMDP (P k))
      (hyStar : IsHetSingleArmLPOptimal P r (typeFraction armType) (1 / 2) yStar)
      (_hSA : ∀ k : Fin 2, HasFiniteSyncTime (hU k).isMDPTransitionKernel
        (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)))
      (μ : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ),
      P 0 ≠ P 1 ∧ r 0 ≠ r 1 ∧
      IsHetFTVAStationaryDist P (fun k ↦ inducedSingleArmPolicy (yStar k))
        (fun k ↦ policyStationary ((hU k).isUnichain_stochastic
          (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k))))
        armType (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ∧
      IsHetNArmStationaryJointDist P armType 1
        (hetFTVARealJointDist (fun k ↦ inducedSingleArmPolicy (yStar k)) armType
          (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ) ∧
      ∀ μOpt : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ,
        IsHetNArmStationaryJointDist P armType 1 μOpt →
          hetNArmAverageReward r armType μOpt -
              hetFTVAAverageReward r (fun k ↦ inducedSingleArmPolicy (yStar k)) armType
                (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ≤
            hetMaxAbsReward r *
              hetMaxMeanSyncTime (fun k ↦ (hU k).isMDPTransitionKernel) (fun k ↦
                isStochasticMatrix_inducedSingleArmPolicy
                  (hyStar.isHetSingleArmLPFeasible.nonneg k)) /
              Real.sqrt (2 : ℝ) := by
  have hB : ((1 : ℕ) : ℝ) = (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨μ, hμ, hreal, hgap⟩ := exists_hetFTVAStationaryDist_optimality_gap_le (by omega : 0 < 2)
    hetWitnessReward isUnichainMDP_hetWitnessKernel hB
    isHetSingleArmLPOptimal_hetWitnessYStar hasFiniteSyncTime_hetWitness
  have hPne : hetWitnessKernel 0 ≠ hetWitnessKernel 1 := by
    intro h; have h0 := congrFun (congrFun (congrFun h 0) 0) 0
    norm_num [hetWitnessKernel] at h0
  have hrne : hetWitnessReward 0 ≠ hetWitnessReward 1 := by
    intro h; have h0 := congrFun (congrFun h 0) 1
    norm_num [hetWitnessReward] at h0
  exact ⟨hetWitnessKernel, hetWitnessReward, id, hetWitnessYStar,
    isUnichainMDP_hetWitnessKernel, isHetSingleArmLPOptimal_hetWitnessYStar,
    hasFiniteSyncTime_hetWitness, μ, hPne, hrne, hμ, hreal, hgap⟩
end Theorem3HetWitness

/-! ### Part 6: Cesàro Time-Average Formulation of Theorem 3 and Appendix D -/

section HetCesaroTimeAverageOptimality
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Finite-time heterogeneous joint real-and-virtual trajectory distribution
`μ_t = μ₀ ᵥ* hetFTVAJointMatrix^t` at discrete step `t : ℕ`. -/
@[expose]
noncomputable def hetFTVATrajectoryDist {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ₀ : (Fin N → S) × (Fin N → S) → ℝ) (t : ℕ) : (Fin N → S) × (Fin N → S) → ℝ :=
  μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)

lemma hetFTVATrajectoryDist_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ₀ : (Fin N → S) × (Fin N → S) → ℝ) (t : ℕ) :
    hetFTVATrajectoryDist P π armType sel μ₀ t =
      μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t) := rfl

/-- Induced finite-time heterogeneous real state-action trajectory distribution `(S(t), A(t))` at
step `t : ℕ` under `FTVA({π_k})` starting from joint distribution `μ₀`. -/
@[expose]
noncomputable def hetFTVARealTrajectoryDist {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ₀ : (Fin N → S) × (Fin N → S) → ℝ) (t : ℕ) : (Fin N → S) × (Fin N → Fin 2) → ℝ :=
  hetFTVARealJointDist π armType sel (hetFTVATrajectoryDist P π armType sel μ₀ t)

lemma hetFTVARealTrajectoryDist_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ₀ : (Fin N → S) × (Fin N → S) → ℝ) (t : ℕ) :
    hetFTVARealTrajectoryDist P π armType sel μ₀ t =
      hetFTVARealJointDist π armType sel (hetFTVATrajectoryDist P π armType sel μ₀ t) := rfl

omit [DecidableEq S] in
private lemma isProbDist_hetFTVARealJointDist {N K : ℕ} {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {ν : (Fin N → S) × (Fin N → S) → ℝ} (hν : IsProbDist ν) :
    IsProbDist (hetFTVARealJointDist π armType sel ν) := by
  rw [isProbDist_iff]
  refine ⟨fun sa ↦ ?_, ?_⟩
  · rw [hetFTVARealJointDist_apply]
    exact Finset.sum_nonneg fun sHat _ ↦ mul_nonneg (hν.nonneg (sa.1, sHat))
      (Finset.sum_nonneg fun aHat _ ↦ (isProbDist_hetVirtualActionDist hπ armType sHat).nonneg aHat)
  · have htot := sum_hetFTVARealJointDist_mul π armType sel ν (fun _ ↦ 1)
    simp_rw [mul_one, (isProbDist_hetVirtualActionDist hπ armType _).sum_eq_one, mul_one,
      hν.sum_eq_one] at htot
    exact htot

private lemma isProbDist_vecMul_pow_hetFTVA {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ} (hμ₀ : IsProbDist μ₀) (t : ℕ) :
    IsProbDist (μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)) := by
  have hM := (isStochasticMatrix_hetFTVAJointMatrix hP hπ armType sel).pow t
  refine isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
  · rw [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ₀.nonneg x) (hM.nonneg x y)
  · simp_rw [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hM.row_sum, mul_one, hμ₀.sum_eq_one]

/-- The real state-action trajectory generated by heterogeneous `FTVA({π_k})` from any initial
probability distribution `μ₀` is a valid `IsHetNArmTrajectoryDist`. -/
theorem isHetNArmTrajectoryDist_hetFTVARealTrajectoryDist {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    (armType : Fin N → Fin K)
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ} (hμ₀ : IsProbDist μ₀) :
    IsHetNArmTrajectoryDist P armType B (hetFTVARealTrajectoryDist P π armType sel μ₀) := by
  refine ⟨fun t ↦ isProbDist_hetFTVARealJointDist hπ armType sel
    (isProbDist_vecMul_pow_hetFTVA hP hπ armType sel hμ₀ t), fun t sa hpos ↦ ?_, fun t i u ↦ ?_⟩
  · rw [hetFTVARealTrajectoryDist_def, hetFTVARealJointDist_apply] at hpos
    by_contra hne
    have h0 :
        ∑ sHat : Fin N → S, hetFTVATrajectoryDist P π armType sel μ₀ t (sa.1, sHat) *
          ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
            hetVirtualActionDist π armType sHat aHat = 0 := by
      refine Finset.sum_eq_zero fun sHat _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun aHat haHat ↦ ?_)
      have hbud := (hsel sa.1 sHat aHat).1
      rw [(Finset.mem_filter.mp haHat).2] at hbud
      exact (hne hbud).elim
    linarith
  · let ν := hetFTVATrajectoryDist P π armType sel μ₀ t
    have hsucc : hetFTVATrajectoryDist P π armType sel μ₀ (t + 1) =
        ν ᵥ* hetFTVAJointMatrix P π armType sel := by
      dsimp only [ν]
      rw [hetFTVATrajectoryDist_def, hetFTVATrajectoryDist_def, pow_succ, ← Matrix.vecMul_vecMul]
    have hLHS :
        ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = u,
            hetFTVARealTrajectoryDist P π armType sel μ₀ (t + 1) x =
          ∑ ssHat : (Fin N → S) × (Fin N → S), ν ssHat *
            ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
              P (armType i) (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i) u := by
      calc ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = u,
              hetFTVARealTrajectoryDist P π armType sel μ₀ (t + 1) x
          = ∑ x : (Fin N → S) × (Fin N → Fin 2),
              hetFTVARealJointDist π armType sel (ν ᵥ* hetFTVAJointMatrix P π armType sel) x *
                (if x.1 i = u then 1 else 0) := by
            rw [hetFTVARealTrajectoryDist_def, hsucc, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        _ = ∑ ssHat' : (Fin N → S) × (Fin N → S),
              (ν ᵥ* hetFTVAJointMatrix P π armType sel) ssHat' *
                ∑ aHat' : Fin N → Fin 2, hetVirtualActionDist π armType ssHat'.2 aHat' *
                  (if ssHat'.1 i = u then 1 else 0) :=
            sum_hetFTVARealJointDist_mul π armType sel (ν ᵥ* hetFTVAJointMatrix P π armType sel)
              (fun x ↦ if x.1 i = u then 1 else 0)
        _ = ∑ ssHat' : (Fin N → S) × (Fin N → S),
              (ν ᵥ* hetFTVAJointMatrix P π armType sel) ssHat' *
                (if ssHat'.1 i = u then 1 else 0) := by
            refine Finset.sum_congr rfl fun ssHat' _ ↦ ?_; congr 1
            rw [← Finset.sum_mul, (isProbDist_hetVirtualActionDist hπ armType ssHat'.2).sum_eq_one,
              one_mul]
        _ = ∑ ssHat : (Fin N → S) × (Fin N → S), ν ssHat *
              ∑ ssHat' : (Fin N → S) × (Fin N → S),
                hetFTVAJointMatrix P π armType sel ssHat ssHat' *
                  (if ssHat'.1 i = u then 1 else 0) := by
            simp_rw [Matrix.vecMul, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ssHat _ ↦ ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun ssHat _ ↦ ?_; congr 1
            rcases ssHat with ⟨s, sHat⟩
            rw [Fintype.sum_prod_type]
            have hstep (s' : Fin N → S) :
                ∑ sHat' : Fin N → S, hetFTVAJointMatrix P π armType sel (s, sHat) (s', sHat') *
                    (if s' i = u then 1 else 0) =
                  (∑ sHat' : Fin N → S,
                    hetFTVAJointMatrix P π armType sel (s, sHat) (s', sHat')) *
                    (if s' i = u then 1 else 0) := (Finset.sum_mul _ _ _).symm
            have hvirt_marg (s' : Fin N → S) :
                ∑ sHat' : Fin N → S, hetFTVAJointMatrix P π armType sel (s, sHat) (s', sHat') =
                  ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType sHat aHat *
                    ∏ m : Fin N, P (armType m) (s m) (sel s sHat aHat m) (s' m) := by
              simp_rw [hetFTVAJointMatrix_apply]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun aHat _ ↦ by
                rw [← Finset.mul_sum, sum_virtual_hetFTVACoupledStateStep_eq hP]
            simp_rw [hstep, hvirt_marg, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun aHat _ ↦ ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
            let g : Fin N → S → ℝ := fun m v ↦
              P (armType m) (s m) (sel s sHat aHat m) v *
                (if m = i then (if v = u then 1 else 0) else 1)
            have hprod_g (s' : Fin N → S) :
                (∏ m : Fin N, P (armType m) (s m) (sel s sHat aHat m) (s' m)) *
                    (if s' i = u then 1 else 0) = ∏ m : Fin N, g m (s' m) := by
              dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
            simp_rw [hprod_g]
            rw [← Fintype.prod_sum g, Finset.prod_eq_single i]
            · simp [g]
            · intro m _ hmi; simp [g, hmi, (hP (armType m)).sum_eq_one]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hLHS]; symm
    calc ∑ s' : S, ∑ a : Fin 2,
            armMarginal (hetFTVARealTrajectoryDist P π armType sel μ₀ t) i (s', a) *
              P (armType i) s' a u
        = ∑ s' : S, ∑ a : Fin 2, P (armType i) s' a u *
            armMarginal (hetFTVARealJointDist π armType sel ν) i (s', a) :=
          Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      _ = ∑ x : (Fin N → S) × (Fin N → Fin 2), hetFTVARealJointDist π armType sel ν x *
            P (armType i) (x.1 i) (x.2 i) u :=
          sum_mul_armMarginal (hetFTVARealJointDist π armType sel ν)
            (fun s' a ↦ P (armType i) s' a u) i
      _ = _ := sum_hetFTVARealJointDist_mul π armType sel ν
            (fun x ↦ P (armType i) (x.1 i) (x.2 i) u)

private lemma sum_real_hetFTVATrajectoryDist_eq_hetProdStateDist {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} {ν : Fin K → S → ℝ}
    (hstat : ∀ k : Fin K, IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (π k)) (ν k))
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ₀_virt : ∀ sHat : Fin N → S,
      (∑ s : Fin N → S, μ₀ (s, sHat)) = hetProdStateDist ν armType sHat)
    (t : ℕ) (sHat : Fin N → S) :
    (∑ s : Fin N → S, hetFTVATrajectoryDist P π armType sel μ₀ t (s, sHat)) =
      hetProdStateDist ν armType sHat := by
  induction t generalizing sHat with
  | zero => simpa [hetFTVATrajectoryDist_def] using hμ₀_virt sHat
  | succ t ih =>
    have hsucc : hetFTVATrajectoryDist P π armType sel μ₀ (t + 1) =
        hetFTVATrajectoryDist P π armType sel μ₀ t ᵥ* hetFTVAJointMatrix P π armType sel := by
      rw [hetFTVATrajectoryDist_def, hetFTVATrajectoryDist_def, pow_succ, ← Matrix.vecMul_vecMul]
    rw [hsucc]
    exact sum_real_vecMul_hetFTVAJointMatrix hP hstat armType sel ih sHat

/-- Given type-wise stationary distributions `ν` and initial joint distribution `μ₀` with virtual
marginal `hetProdStateDist ν armType`, the Cesàro time-average of `hetFTVATrajectoryDist` converges
to a stationary joint distribution `μInf` (`IsHetFTVAStationaryDist`), and the finite-horizon Cesàro
average reward converges to `hetFTVAAverageReward r π armType sel μInf`. -/
theorem exists_hetFTVAStationaryDist_tendsto_cesaroAvg {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    {ν : Fin K → S → ℝ}
    (hstat : ∀ k : Fin K, IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (π k)) (ν k))
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ} (hμ₀_prob : IsProbDist μ₀)
    (hμ₀_virt : ∀ sHat : Fin N → S,
      (∑ s : Fin N → S, μ₀ (s, sHat)) = hetProdStateDist ν armType sHat) :
    ∃ μInf : (Fin N → S) × (Fin N → S) → ℝ,
      IsHetFTVAStationaryDist P π ν armType sel μInf ∧
      Tendsto (hetNArmFiniteHorizonAvgReward r armType
          (hetFTVARealTrajectoryDist P π armType sel μ₀))
        atTop (𝓝 (hetFTVAAverageReward r π armType sel μInf)) := by
  let hM := isStochasticMatrix_hetFTVAJointMatrix hP hπ armType sel
  let μInf := μ₀ ᵥ* hM.cesaroLimit
  have hlim := hM.tendsto_cesaro_vecMul_pow μ₀
  refine ⟨μInf, ⟨hM.isProbDist_vecMul_cesaroLimit hμ₀_prob,
    hM.isStationaryMeasure_vecMul_cesaroLimit μ₀, fun sHat ↦ ?_⟩, ?_⟩
  · have hsum_const : ∀ T : ℕ, T ≥ 1 →
        (∑ s : Fin N → S, ((1 / (T : ℝ)) •
          ∑ t ∈ Finset.range T, μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)) (s, sHat)) =
          hetProdStateDist ν armType sHat := fun T hT ↦ by
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner (t : ℕ) :
          (∑ s : Fin N → S,
            (μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)) (s, sHat)) =
            hetProdStateDist ν armType sHat :=
        sum_real_hetFTVATrajectoryDist_eq_hetProdStateDist hP hstat armType sel hμ₀_virt t sHat
      simp_rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hT_ne]
    have hsum_lim : Tendsto (fun T : ℕ ↦ ∑ s : Fin N → S, ((1 / (T : ℝ)) •
        ∑ t ∈ Finset.range T, μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)) (s, sHat))
        atTop (𝓝 (∑ s : Fin N → S, μInf (s, sHat))) :=
      tendsto_finsetSum Finset.univ fun s _ ↦
        (continuous_apply (s, sHat)).continuousAt.tendsto.comp hlim
    have hconst_lim : Tendsto (fun T : ℕ ↦ ∑ s : Fin N → S, ((1 / (T : ℝ)) •
        ∑ t ∈ Finset.range T, μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)) (s, sHat))
        atTop (𝓝 (hetProdStateDist ν armType sHat)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ (hsum_const T hT).symm⟩)
    exact tendsto_nhds_unique hsum_lim hconst_lim
  · have hrew : ∀ T : ℕ,
        hetNArmFiniteHorizonAvgReward r armType
            (hetFTVARealTrajectoryDist P π armType sel μ₀) T =
          hetFTVAAverageReward r π armType sel ((1 / (T : ℝ)) •
            ∑ t ∈ Finset.range T, μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)) := by
      intro T
      rw [hetNArmFiniteHorizonAvgReward_def, hetFTVAAverageReward_def]
      simp_rw [hetFTVARealTrajectoryDist_def, hetNArmAverageReward_hetFTVARealJointDist,
        hetFTVAAverageReward_def, hetFTVATrajectoryDist_def]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hswap :
          ∑ t ∈ Finset.range T,
            (1 / (N : ℝ)) * ∑ ssHat : (Fin N → S) × (Fin N → S),
              (μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)) ssHat *
                ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
                  ∑ i : Fin N, r (armType i) (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i) =
            (1 / (N : ℝ)) * ∑ ssHat : (Fin N → S) × (Fin N → S),
              (∑ t ∈ Finset.range T, (μ₀ ᵥ* (hetFTVAJointMatrix P π armType sel ^ t)) ssHat) *
                ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType ssHat.2 aHat *
                  ∑ i : Fin N, r (armType i) (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i) := by
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ssHat _ ↦ (Finset.sum_mul ..).symm
      rw [hswap, mul_left_comm]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ssHat _ ↦ ?_; rw [mul_assoc]
    have hcont : Continuous (fun μ : (Fin N → S) × (Fin N → S) → ℝ ↦
        hetFTVAAverageReward r π armType sel μ) := by
      simp only [hetFTVAAverageReward_def]
      exact continuous_const.mul
        (continuous_finsetSum _ fun ssHat _ ↦ (continuous_apply ssHat).mul_const _)
    exact (hcont.continuousAt.tendsto.comp hlim).congr fun T ↦ (hrew T).symm

/-- **Cesàro time-average Theorem 3:** in unichain MDPs `hU`, starting
from any real initial states `s₀ : Fin N → S` and independent stationary virtual initialization,
heterogeneous `FTVA` generates a valid `IsHetNArmTrajectoryDist` whose finite-horizon Cesàro
average converges to `V_FTVA`, satisfying the $O(1/\sqrt{N})$ asymptotic optimality gap against all
`IsHetNArmTrajectoryDist` competitors (without requiring every arm type `k : Fin K` to be
non-empty). -/
theorem exists_hetFTVATrajectoryDist_optimality_gap_le [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {N K B : ℕ} (hN : 0 < N)
    (r : Fin K → S → Fin 2 → ℝ) {P : Fin K → S → Fin 2 → S → ℝ}
    (hU : ∀ k : Fin K, IsUnichainMDP (P k)) (armType : Fin N → Fin K)
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : Fin K → S × Fin 2 → ℝ}
    (hyStar : IsHetSingleArmLPOptimal P r (typeFraction armType) α yStar)
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hU k).isMDPTransitionKernel
      (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)))
    (s₀ : Fin N → S) :
    let πOpt := fun k ↦ inducedSingleArmPolicy (yStar k)
    let hπOpt := fun k ↦
      isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)
    let νOpt := fun k ↦ policyStationary ((hU k).isUnichain_stochastic (hπOpt k))
    let μ₀ : (Fin N → S) × (Fin N → S) → ℝ :=
      fun ssHat ↦ (if ssHat.1 = s₀ then 1 else 0) * hetProdStateDist νOpt armType ssHat.2
    let sel := fun _ _ aHat ↦ ftvaActionSelect B aHat
    ∃ V_FTVA : ℝ,
      IsHetNArmTrajectoryDist P armType B (hetFTVARealTrajectoryDist P πOpt armType sel μ₀) ∧
      Tendsto (hetNArmFiniteHorizonAvgReward r armType
          (hetFTVARealTrajectoryDist P πOpt armType sel μ₀))
        atTop (𝓝 V_FTVA) ∧
      (∀ μOpt : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsHetNArmTrajectoryDist P armType B μOpt →
          ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
            hetNArmFiniteHorizonAvgReward r armType μOpt T - V_FTVA ≤
              hetMaxAbsReward r *
                hetMaxMeanSyncTime (fun k ↦ (hU k).isMDPTransitionKernel) hπOpt /
                Real.sqrt (N : ℝ) + ε) ∧
      (∀ μOpt : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsHetNArmTrajectoryDist P armType B μOpt →
          ∀ VOpt : ℝ, Tendsto (hetNArmFiniteHorizonAvgReward r armType μOpt) atTop (𝓝 VOpt) →
            VOpt - V_FTVA ≤
              hetMaxAbsReward r *
                hetMaxMeanSyncTime (fun k ↦ (hU k).isMDPTransitionKernel) hπOpt /
                Real.sqrt (N : ℝ)) := by
  intro πOpt hπOpt νOpt μ₀ sel
  have hFeas := hyStar.isHetSingleArmLPFeasible
  have hBN : B ≤ N := het_budget_le_arms_of_lpFeasible hN hFeas hB
  have hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  have hνOpt_prob : ∀ k, IsProbDist (νOpt k) :=
    fun k ↦ ((hU k).isUnichain_stochastic (hπOpt k)).isProbDist_stationary
  have hνOpt_stat : ∀ k, IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (πOpt k)) (νOpt k) :=
    fun k ↦ ((hU k).isUnichain_stochastic (hπOpt k)).isStationaryMeasure_stationary
  have hμ₀_prob : IsProbDist μ₀ := by
    refine isProbDist_iff.mpr ⟨fun ⟨s, sHat⟩ ↦ ?_, ?_⟩
    · dsimp only [μ₀]
      exact mul_nonneg (by split_ifs <;> norm_num)
        ((isProbDist_hetProdStateDist hνOpt_prob armType).nonneg _)
    · rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun s _ ↦ show
          (∑ sHat : Fin N → S, μ₀ (s, sHat)) = if s = s₀ then 1 else 0 from by
        by_cases hs : s = s₀
        · simp only [μ₀, hs, ite_true, one_mul,
            (isProbDist_hetProdStateDist hνOpt_prob armType).sum_eq_one]
        · simp [μ₀, hs]]
      simp
  have hμ₀_virt : ∀ sHat, (∑ s : Fin N → S, μ₀ (s, sHat)) = hetProdStateDist νOpt armType sHat := by
    intro sHat
    simp only [μ₀, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
  obtain ⟨μInf, hμInf, hlim⟩ := exists_hetFTVAStationaryDist_tendsto_cesaroAvg r
    (fun k ↦ (hU k).isMDPTransitionKernel) hπOpt hνOpt_stat armType sel hμ₀_prob hμ₀_virt
  have hstat_eq : νOpt = fun k : Fin K ↦ inducedStateDist (yStar k) := by
    ext k s
    rw [show νOpt k s = policyStationary ((hU k).isUnichain_stochastic (hπOpt k)) s from rfl,
      policyStationary_inducedSingleArmPolicy (hU k) (hFeas.isSingleArmLPFeasible k),
      inducedStateDist_apply]
  have hbud_sum :
      ∑ i : Fin N, ∑ s : S, νOpt (armType i) s * πOpt (armType i) s 1 = (B : ℝ) := by
    rw [hstat_eq]
    exact het_budget_sum_of_inducedStateDist hB hFeas
  have hconv :
      hetSingleArmLPObj r (typeFraction armType) yStar -
          hetFTVAAverageReward r πOpt armType sel μInf ≤
        hetMaxAbsReward r * hetMaxMeanSyncTime (fun k ↦ (hU k).isMDPTransitionKernel) hπOpt /
          Real.sqrt (N : ℝ) := by
    have hrel := hetSingleArmRelReward_sub_hetFTVAAverageReward_le_div_sqrt hN r hSA hνOpt_prob
      hbud_sum hsel hμInf
    rw [hstat_eq, hetSingleArmRelReward_inducedSingleArmPolicy r hFeas] at hrel
    exact hrel
  refine ⟨hetFTVAAverageReward r πOpt armType sel μInf,
    isHetNArmTrajectoryDist_hetFTVARealTrajectoryDist
      (fun k ↦ (hU k).isMDPTransitionKernel) hπOpt armType hsel hμ₀_prob,
    hlim, fun μOpt hμOpt ε hε ↦ ?_, fun μOpt hμOpt VOpt hVOpt ↦ ?_⟩
  · filter_upwards
      [eventually_hetNArmFiniteHorizonAvgReward_le_hetSingleArmLPObj_add hN r hB hμOpt hyStar hε]
      with T hT
    linarith
  · have hle :=
      tendsto_hetNArmFiniteHorizonAvgReward_le_hetSingleArmLPObj_of_isHetSingleArmLPOptimal
        hN r hB hμOpt hyStar hVOpt
    linarith

/-- **Cesàro time-average heterogeneous Appendix D:** without
assuming `IsUnichainMDP`, starting from any `s₀ : Fin N → S` and independent virtual initialization
`inducedStateDist (yStar k)`, heterogeneous `FTVA` achieves the $O(1/\sqrt{N})$ asymptotic
optimality gap across all `IsHetNArmTrajectoryDist` competitors. -/
theorem exists_hetFTVATrajectoryDist_of_realInit_without_unichain [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {N K B : ℕ} (hN : 0 < N)
    (r : Fin K → S → Fin 2 → ℝ) {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) (armType : Fin N → Fin K)
    {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ)) {yStar : Fin K → S × Fin 2 → ℝ}
    (hyStar : IsHetSingleArmLPOptimal P r (typeFraction armType) α yStar)
    (hSA : ∀ k : Fin K, HasFiniteSyncTime (hP k)
      (isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)))
    (s₀ : Fin N → S) :
    let πOpt := fun k ↦ inducedSingleArmPolicy (yStar k)
    let hπOpt := fun k ↦
      isStochasticMatrix_inducedSingleArmPolicy (hyStar.isHetSingleArmLPFeasible.nonneg k)
    let νOpt := fun k ↦ inducedStateDist (yStar k)
    let μ₀ : (Fin N → S) × (Fin N → S) → ℝ :=
      fun ssHat ↦ (if ssHat.1 = s₀ then 1 else 0) * hetProdStateDist νOpt armType ssHat.2
    let sel := fun _ _ aHat ↦ ftvaActionSelect B aHat
    ∃ V_FTVA : ℝ,
      IsHetNArmTrajectoryDist P armType B (hetFTVARealTrajectoryDist P πOpt armType sel μ₀) ∧
      Tendsto (hetNArmFiniteHorizonAvgReward r armType
          (hetFTVARealTrajectoryDist P πOpt armType sel μ₀))
        atTop (𝓝 V_FTVA) ∧
      (∀ μOpt : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsHetNArmTrajectoryDist P armType B μOpt →
          ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
            hetNArmFiniteHorizonAvgReward r armType μOpt T - V_FTVA ≤
              hetMaxAbsReward r * hetMaxMeanSyncTime hP hπOpt / Real.sqrt (N : ℝ) + ε) ∧
      (∀ μOpt : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ,
        IsHetNArmTrajectoryDist P armType B μOpt →
          ∀ VOpt : ℝ, Tendsto (hetNArmFiniteHorizonAvgReward r armType μOpt) atTop (𝓝 VOpt) →
            VOpt - V_FTVA ≤
              hetMaxAbsReward r * hetMaxMeanSyncTime hP hπOpt / Real.sqrt (N : ℝ)) := by
  intro πOpt hπOpt νOpt μ₀ sel
  have hFeas := hyStar.isHetSingleArmLPFeasible
  have hBN : B ≤ N := het_budget_le_arms_of_lpFeasible hN hFeas hB
  have hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  have hνOpt_prob : ∀ k, IsProbDist (νOpt k) :=
    fun k ↦ isProbDist_inducedStateDist (hFeas.isSingleArmLPFeasible k)
  have hνOpt_stat : ∀ k, IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (πOpt k)) (νOpt k) :=
    fun k ↦ isStationaryMeasure_hetInducedStateDist hFeas k
  have hμ₀_prob : IsProbDist μ₀ := by
    refine isProbDist_iff.mpr ⟨fun ⟨s, sHat⟩ ↦ ?_, ?_⟩
    · dsimp only [μ₀]
      exact mul_nonneg (by split_ifs <;> norm_num)
        ((isProbDist_hetProdStateDist hνOpt_prob armType).nonneg _)
    · rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun s _ ↦ show
          (∑ sHat : Fin N → S, μ₀ (s, sHat)) = if s = s₀ then 1 else 0 from by
        by_cases hs : s = s₀
        · simp only [μ₀, hs, ite_true, one_mul,
            (isProbDist_hetProdStateDist hνOpt_prob armType).sum_eq_one]
        · simp [μ₀, hs]]
      simp
  have hμ₀_virt : ∀ sHat, (∑ s : Fin N → S, μ₀ (s, sHat)) = hetProdStateDist νOpt armType sHat := by
    intro sHat
    simp only [μ₀, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
  obtain ⟨μInf, hμInf, hlim⟩ := exists_hetFTVAStationaryDist_tendsto_cesaroAvg r
    hP hπOpt hνOpt_stat armType sel hμ₀_prob hμ₀_virt
  have hbud_sum :
      ∑ i : Fin N, ∑ s : S, νOpt (armType i) s * πOpt (armType i) s 1 = (B : ℝ) :=
    het_budget_sum_of_inducedStateDist hB hFeas
  have hconv :
      hetSingleArmLPObj r (typeFraction armType) yStar -
          hetFTVAAverageReward r πOpt armType sel μInf ≤
        hetMaxAbsReward r * hetMaxMeanSyncTime hP hπOpt / Real.sqrt (N : ℝ) := by
    have hrel := hetSingleArmRelReward_sub_hetFTVAAverageReward_le_div_sqrt hN r hSA hνOpt_prob
      hbud_sum hsel hμInf
    rw [hetSingleArmRelReward_inducedSingleArmPolicy r hFeas] at hrel
    exact hrel
  refine ⟨hetFTVAAverageReward r πOpt armType sel μInf,
    isHetNArmTrajectoryDist_hetFTVARealTrajectoryDist hP hπOpt armType hsel hμ₀_prob,
    hlim, fun μOpt hμOpt ε hε ↦ ?_, fun μOpt hμOpt VOpt hVOpt ↦ ?_⟩
  · filter_upwards
      [eventually_hetNArmFiniteHorizonAvgReward_le_hetSingleArmLPObj_add hN r hB hμOpt hyStar hε]
      with T hT
    linarith
  · have hle :=
      tendsto_hetNArmFiniteHorizonAvgReward_le_hetSingleArmLPObj_of_isHetSingleArmLPOptimal
        hN r hB hμOpt hyStar hVOpt
    linarith

end HetCesaroTimeAverageOptimality

end Papers.arxiv_2306_00196
