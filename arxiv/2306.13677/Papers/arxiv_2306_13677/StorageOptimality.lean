module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Dynamic Net
   Metering for Energy Communities", arXiv:2306.13677 (v3), https://arxiv.org/abs/2306.13677v3,
   DOI: https://doi.org/10.1109/TEMPR.2024.3354162. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13677.GeneralizedDNEM

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact

/-!
# Cost-Causation Conformity and Co-Optimization Optimality of Generalized D-NEM

This module formalizes Section V-A.3 and Section V-D (`DNEM2_v2.tex` lines 41–56 and 99–101) of
Ahmed S.
Alahmed and Lang Tong, *Dynamic Net Metering for Energy Communities* (`arXiv:2306.13677v3`), under
standard Lean axioms:

1. **Section V-D Cost-Causation Conformity of Generalized D-NEM (`DNEM2_v2.tex` lines 99–101)**:
   `isUniformPayment_genDnem`, `isMonotoneCostCausation_genDnem`,
   `isIndividuallyRational_genDnem`, `nemReward_le_memberReward_genDnem`,
   `nemReward_le_memberReward_genDnem_forall` (against arbitrary standalone `(d_i, b_i)`),
   `isProfitNeutral_genDnem`, `isCostCausationConforming_genDnem`, and unconditional projected
   myopic cost-causation conformity `isCostCausationConforming_projectedMyopicGenDnem`.
2. **Section V-A.3 Single-Stage & $T$-Stage Resource Co-Optimization Optimality (`DNEM2_v2.tex`
   lines 41–56)**: single-stage Lagrangian duality optimality
   `stageCooptObjective_le_genDnem`, unconditional SoC-preserving projection equivalence
   `projectedMyopicSoC_eq_bessSoCTrajectory_of_mem_Icc`, Borel measurability and finite-measure
   Bochner integrability `integrable_genDnemMemberReward`, stochastic $T$-stage SoC-relaxed MDP
   optimality (`expectedMultiIntervalWelfare_le_relaxedGenDnem` and
   `expectedMultiIntervalWelfare_le_relaxedGenDnem_of_integrable`), and exact optimality of the
   unclipped myopic policy for the SoC-constrained $T$-stage MDP whenever its SoC trajectory remains
   within `[0, E]` (`expectedMultiIntervalWelfare_le_constrainedGenDnem_of_soc_mem_Icc`).

## Main declarations

* `Papers.arxiv_2306_13677.isCostCausationConforming_genDnem`,
  `Papers.arxiv_2306_13677.nemReward_le_memberReward_genDnem`,
  `Papers.arxiv_2306_13677.nemReward_le_memberReward_genDnem_forall`
* `Papers.arxiv_2306_13677.projectedMyopicBESSOutput`,
  `Papers.arxiv_2306_13677.projectedMyopicDnemPrice`,
  `Papers.arxiv_2306_13677.projectedMyopicDnemPayment`,
  `Papers.arxiv_2306_13677.projectedMyopicDnemOptimalDemand`,
  `Papers.arxiv_2306_13677.isCostCausationConforming_projectedMyopicGenDnem`,
  `Papers.arxiv_2306_13677.projectedMyopicSoC_eq_bessSoCTrajectory_of_mem_Icc`
* `Papers.arxiv_2306_13677.stageCooptObjective`,
  `Papers.arxiv_2306_13677.sum_memberReward_eq_stageCooptObjective`,
  `Papers.arxiv_2306_13677.stageCooptObjective_le_genDnem`,
  `Papers.arxiv_2306_13677.integrable_genDnemMemberReward`
* `Papers.arxiv_2306_13677.expectedMultiIntervalWelfare_le_relaxedGenDnem`,
  `Papers.arxiv_2306_13677.expectedMultiIntervalWelfare_le_relaxedGenDnem_of_integrable`,
  `Papers.arxiv_2306_13677.expectedMultiIntervalWelfare_le_constrainedGenDnem_of_soc_mem_Icc`

## Source correspondence

* Section V-A.3 (`DNEM2_v2.tex` lines 36–56): `stageCooptObjective`,
  `stageCooptObjective_le_genDnem`,
  `projectedMyopicBESSOutput` through `projectedMyopicSoC_eq_bessSoCTrajectory_of_mem_Icc`,
  `integrable_genDnemMemberReward`, `expectedMultiIntervalWelfare_le_relaxedGenDnem_of_integrable`,
  `expectedMultiIntervalWelfare_le_constrainedGenDnem_of_soc_mem_Icc`.
* Section V-D (`DNEM2_v2.tex` lines 99–101): `isCostCausationConforming_genDnem`,
  `isCostCausationConforming_projectedMyopicGenDnem`, `nemReward_le_memberReward_genDnem`,
  `nemReward_le_memberReward_genDnem_forall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13677

open MeasureTheory

variable {ι κ Ω : Type*}

/-! ### Section V-D: Cost-causation conformity of Generalized D-NEM -/

private lemma nemPayment_genDnem_eq_mul {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) (gS : ℝ) :
    nemPayment πPlus πMinus
      (coalitionThreshold S K dMin dMax f
        (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) +
        myopicBESSOutput (coalitionThreshold S K dMin dMax f) γ τ ρ bEffMin bEffMax gS - gS) =
      genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS *
        (coalitionThreshold S K dMin dMax f
          (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) +
          myopicBESSOutput (coalitionThreshold S K dMin dMax f) γ τ ρ bEffMin bEffMax gS - gS) := by
  obtain ⟨hΔσ, _, hzz, _, hσΔ⟩ :=
    genThresholds_chain (antitoneOn_coalitionThreshold hf_anti) hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
  rcases lt_or_ge gS
      (genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin) with hlt | hge
  · have hπ_eq := genDnemPrice_of_lt_deltaPlus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
      hlt
    have hb_eq := myopicBESSOutput_of_le_sigmaPlus (coalitionThreshold S K dMin dMax f)
      γ τ ρ bEffMin bEffMax (hlt.le.trans hΔσ)
    rw [hπ_eq, hb_eq]
    have hz_pos : 0 ≤ coalitionThreshold S K dMin dMax f πPlus + -bEffMin - gS := by
      rw [genThresholdDeltaPlus_def] at hlt; linarith
    rw [nemPayment_of_nonneg πPlus πMinus hz_pos]
  · rcases le_or_gt gS
        (genThresholdDeltaMinus (coalitionThreshold S K dMin dMax f) πMinus bEffMax) with hle | hgt
    · have hbal := coalitionThreshold_genDnemPrice_of_mem_netZeroZone
        hf_cont hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ ⟨hge, hle⟩
      rw [hbal, sub_self, nemPayment_zero, mul_zero]
    · have hπ_eq := genDnemPrice_of_gt_deltaMinus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax
        f hbMin hbMax hΔσ hzz hσΔ hgt
      have hb_eq := myopicBESSOutput_of_ge_sigmaMinus (coalitionThreshold S K dMin dMax f)
        γ τ ρ bEffMin bEffMax hbMin hbMax hzz (hσΔ.trans hgt.le)
      rw [hπ_eq, hb_eq]
      have hz_neg : coalitionThreshold S K dMin dMax f πMinus + bEffMax - gS ≤ 0 := by
        rw [genThresholdDeltaMinus_def] at hgt; linarith
      rw [nemPayment_of_nonpos πPlus πMinus hz_neg]

/-- Generalized D-NEM satisfies uniform payment (`IsUniformPayment`). -/
theorem isUniformPayment_genDnem (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    IsUniformPayment S
      (fun _ ↦ genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) :=
  isUniformPayment_const S (genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)

/-- Generalized D-NEM satisfies monotone cost causation (`IsMonotoneCostCausation`). -/
theorem isMonotoneCostCausation_genDnem (S : Finset ι) (K : Finset κ)
    {πPlus πMinus γ τ ρ : ℝ} (bEffMin bEffMax : ℝ) (hπ0 : 0 ≤ πMinus)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    IsMonotoneCostCausation S
      (fun _ ↦ genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) := by
  rw [isMonotoneCostCausation_iff]
  have hmem := genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f gS
  have hpos : 0 ≤ genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS :=
    hπ0.trans hmem.1
  intro _ _
  refine ⟨fun x y hxy ↦ ?_, by rw [genDnemPayment_def, mul_zero]⟩
  rw [genDnemPayment_def, genDnemPayment_def]
  exact mul_le_mul_of_nonneg_left hxy hpos

/-- Generalized D-NEM satisfies individual rationality (`IsIndividuallyRational`). -/
theorem isIndividuallyRational_genDnem {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ : ℝ} (bEffMin bEffMax : ℝ)
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) (gS : ℝ) (gHat : ι → ℝ) :
    IsIndividuallyRational S K dMin dMax U πPlus πMinus
      (fun _ ↦ genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)
      (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) gHat := by
  rw [isIndividuallyRational_iff]
  let πStar := genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
  let dStar := genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
  have hπStar : πStar ∈ Set.Icc πMinus πPlus :=
    genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f gS
  intro i hi d_i hd_i
  rw [mem_feasibleBundles_iff, isFeasibleBundle_iff] at hd_i
  rw [nemSurplus_def, memberSurplus_def, genDnemPayment_def]
  have h1 : πStar * memberNetConsumption K d_i (gHat i) ≤
      nemPayment πPlus πMinus (memberNetConsumption K d_i (gHat i)) :=
    mul_le_nemPayment hπStar (memberNetConsumption K d_i (gHat i))
  have hsum : ∑ k ∈ K, (U i k (d_i k) - πStar * d_i k) ≤
      ∑ k ∈ K, (U i k (dStar i k) - πStar * dStar i k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    dsimp only [dStar]
    rw [genDnemOptimalDemand_def]
    exact device_surplus_le_optimalDeviceDemand (hreg.device hi hk) hπStar (hd_i k hk)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [memberNetConsumption_def, memberConsumption_def] at h1
  rw [memberUtility_def, memberUtility_def, memberNetConsumption_def, memberNetConsumption_def,
    memberConsumption_def, memberConsumption_def]
  dsimp only [πStar, dStar] at h1 hsum
  linarith

/-- Reward-level individual rationality under Generalized D-NEM. -/
theorem nemReward_le_memberReward_genDnem {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ : ℝ} (bEffMin bEffMax : ℝ)
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (gS : ℝ) (b g : ι → ℝ) {i : ι} (hi : i ∈ S) {d_i : κ → ℝ}
    (hd_i : d_i ∈ feasibleBundles K (dMin i) (dMax i)) :
    nemReward K (U i) πPlus πMinus γ τ ρ d_i (b i) (g i) ≤
      memberReward K (U i)
        (genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) γ τ ρ
        (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i)
        (b i) (g i) := by
  rw [nemReward_eq_nemSurplus_add, memberReward_eq_memberSurplus_add]
  have hir := isIndividuallyRational_genDnem bEffMin bEffMax hreg hτ0 hτ1 hρ0 hρ1 hγ0 hγ gS
    (fun j ↦ g j - b j)
  rw [isIndividuallyRational_iff] at hir
  linarith [hir i hi d_i hd_i]

/-- Generalized D-NEM satisfies profit neutrality (`IsProfitNeutral`). -/
theorem isProfitNeutral_genDnem {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) {ξ g : ι → ℝ} (hξ : ∑ i ∈ S, ξ i = 1) :
    let gS := coalitionGeneration S g
    let fS := coalitionThreshold S K dMin dMax f
    let bStar := myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS
    let dStar := genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
    let gHat := fun i ↦ effectiveMemberGeneration (g i) (ξ i) bStar
    IsProfitNeutral S πPlus πMinus
      (fun _ ↦ genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)
      (fun i ↦ memberNetConsumption K (dStar i) (gHat i)) := by
  intro gS fS bStar dStar gHat
  rw [isProfitNeutral_iff]
  have hsum_z : ∑ i ∈ S, memberNetConsumption K (dStar i) (gHat i) =
      fS (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) + bStar - gS := by
    have h1 : ∑ i ∈ S, memberNetConsumption K (dStar i) (gHat i) =
        coalitionNetConsumptionWithBESS S K dStar (fun i ↦ ξ i * bStar) g := by
      rw [coalitionNetConsumptionWithBESS_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [gHat]
        rw [memberNetConsumptionWithBESS_eq_memberNetConsumption, effectiveMemberGeneration_def]
    rw [h1, coalitionNetConsumptionWithBESS_eq K dStar hξ (fun _ _ ↦ rfl),
      coalitionConsumption_genDnemOptimalDemand]
  have hsum_pay : ∑ i ∈ S, genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
      (memberNetConsumption K (dStar i) (gHat i)) =
      genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS *
        (∑ i ∈ S, memberNetConsumption K (dStar i) (gHat i)) := by
    simp only [genDnemPayment_def, ← Finset.mul_sum]
  rw [hsum_pay, hsum_z]
  exact (nemPayment_genDnem_eq_mul
    (fun i hi k hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun i hi k hk ↦ (hreg.device hi hk).antitoneOn_invMarginal)
    hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax gS).symm

/-- Generalized D-NEM conforms with the cost-causation principle (`IsCostCausationConforming`). -/
theorem isCostCausationConforming_genDnem {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) {ξ g : ι → ℝ} (hξ : ∑ i ∈ S, ξ i = 1) :
    let gS := coalitionGeneration S g
    let fS := coalitionThreshold S K dMin dMax f
    let bStar := myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS
    let dStar := genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
    let gHat := fun i ↦ effectiveMemberGeneration (g i) (ξ i) bStar
    IsCostCausationConforming S K dMin dMax U πPlus πMinus
      (fun _ ↦ genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)
      dStar gHat := by
  intro gS fS bStar dStar gHat
  rw [isCostCausationConforming_iff]
  exact ⟨isUniformPayment_genDnem S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS,
    isMonotoneCostCausation_genDnem S K bEffMin bEffMax hreg.piMin_nonneg hτ0 hτ1 hρ0 hρ1 hγ0 hγ
      dMin dMax f gS,
    isIndividuallyRational_genDnem bEffMin bEffMax hreg hτ0 hτ1 hρ0 hρ1 hγ0 hγ gS gHat,
    isProfitNeutral_genDnem hreg hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax hξ⟩

/-! ### Section V-A.3: Single-stage and $T$-stage resource co-optimization optimality -/

/-- Single-stage centralized resource co-optimization objective:
`\sum_{i \in S} U_i(\bm{d}_i) - P^{\mathrm{NEM}}(d_S + b - g_S) + \gamma (\tau b^+ - b^- / \rho)`.
-/
noncomputable def stageCooptObjective (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ)
    (πPlus πMinus γ τ ρ : ℝ) (d : ι → κ → ℝ) (b : ℝ) (g : ι → ℝ) : ℝ :=
  (∑ i ∈ S, memberUtility K (U i) (d i)) -
    nemPayment πPlus πMinus (coalitionConsumption S K d + b - coalitionGeneration S g) +
    storageSalvageValue γ τ ρ b

theorem stageCooptObjective_def (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ)
    (πPlus πMinus γ τ ρ : ℝ) (d : ι → κ → ℝ) (b : ℝ) (g : ι → ℝ) :
    stageCooptObjective S K U πPlus πMinus γ τ ρ d b g =
      (∑ i ∈ S, memberUtility K (U i) (d i)) -
        nemPayment πPlus πMinus (coalitionConsumption S K d + b - coalitionGeneration S g) +
        storageSalvageValue γ τ ρ b := by rfl

/-- Under profit neutrality and `\xi \in \Xi`, the sum of member rewards equals
`stageCooptObjective`. -/
theorem sum_memberReward_eq_stageCooptObjective {S : Finset ι} (K : Finset κ)
    (U : ι → κ → ℝ → ℝ) (πPlus πMinus γ τ ρ : ℝ) {P : ι → ℝ → ℝ} (d : ι → κ → ℝ)
    {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ) (b : ℝ) (g : ι → ℝ)
    (hpn : IsProfitNeutral S πPlus πMinus P
      (fun i ↦ memberNetConsumptionWithBESS K (d i) (ξ i * b) (g i))) :
    ∑ i ∈ S, memberReward K (U i) (P i) γ τ ρ (d i) (ξ i * b) (g i) =
      stageCooptObjective S K U πPlus πMinus γ τ ρ d b g := by
  simp only [memberReward_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [isProfitNeutral_iff.mp hpn, sum_storageSalvageValue_shares hξ, stageCooptObjective_def]
  have hz : (∑ i ∈ S, memberNetConsumptionWithBESS K (d i) (ξ i * b) (g i)) =
      coalitionConsumption S K d + b - coalitionGeneration S g := by
    rw [← coalitionNetConsumptionWithBESS_def]
    exact coalitionNetConsumptionWithBESS_eq K d hξ.sum_eq_one fun _ _ ↦ rfl
  rw [hz]

private lemma salvage_sub_price_mul_eq (γ τ ρ p b : ℝ) (hρ : ρ ≠ 0) :
    storageSalvageValue γ τ ρ b - p * b = (γ * τ - p) * b⁺ + (p - γ / ρ) * b⁻ := by
  have hb : p * b = p * (b⁺ - b⁻) := congrArg (p * ·) (posPart_sub_negPart b).symm
  rw [storageSalvageValue_def, hb]
  field_simp [hρ]
  ring

private lemma salvage_sub_genDnemPrice_le_myopic {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) (gS : ℝ)
    {b : ℝ} (hb : b ∈ Set.Icc (-bEffMin) bEffMax) :
    let fS := coalitionThreshold S K dMin dMax f
    let p := genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
    let bStar := myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS
    storageSalvageValue γ τ ρ b - p * b ≤ storageSalvageValue γ τ ρ bStar - p * bStar := by
  intro fS p bStar
  obtain ⟨hπ1, hπ2, hπ3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  obtain ⟨hΔσ, hσz, hzz, hminus, hσΔ⟩ := genThresholds_chain (antitoneOn_coalitionThreshold hf_anti)
    hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
  rw [salvage_sub_price_mul_eq γ τ ρ p b hρ0.ne', salvage_sub_price_mul_eq γ τ ρ p bStar hρ0.ne']
  have hb_pos_le : b⁺ ≤ bEffMax := by
    rcases le_total 0 b with h | h
    · rw [posPart_eq_self.mpr h]; exact hb.2
    · rw [posPart_eq_zero.mpr h]; exact hbMax
  have hb_neg_le : b⁻ ≤ bEffMin := by
    rcases le_total 0 b with h | h
    · rw [negPart_eq_zero.mpr h]; exact hbMin
    · rw [negPart_eq_neg.mpr h]; linarith [hb.1]
  have hb_pos_nn : 0 ≤ b⁺ := posPart_nonneg b
  have hb_neg_nn : 0 ≤ b⁻ := negPart_nonneg b
  rcases le_or_gt gS (genThresholdSigmaPlus fS γ ρ bEffMin) with hs1 | hs1
  · have hp_ge : γ / ρ ≤ p :=
      genDnemPrice_ge_gamma_div_rho_of_le hτ0 hτ1 hρ0 hρ1 hγ0 hγ hs1
    have hbStar : bStar = -bEffMin :=
      myopicBESSOutput_of_le_sigmaPlus fS γ τ ρ bEffMin bEffMax hs1
    have hnb : -bEffMin ≤ 0 := by linarith
    rw [hbStar, posPart_eq_zero.mpr hnb, negPart_eq_neg.mpr hnb, neg_neg]
    have ht1 : (γ * τ - p) * b⁺ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hb_pos_nn
    have ht2 : (p - γ / ρ) * b⁻ ≤ (p - γ / ρ) * bEffMin :=
      mul_le_mul_of_nonneg_left hb_neg_le (by linarith)
    linarith
  rcases lt_or_ge gS (genThresholdSigmaPlusZ fS γ ρ) with hs2 | hs2
  · have hp_eq : p = γ / ρ :=
      genDnemPrice_of_mem_Ioo_sigmaPlus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
        (hΔσ.trans hs1.le) hs1 hs2
    have hbStar : bStar = gS - genThresholdSigmaPlusZ fS γ ρ :=
      myopicBESSOutput_of_mem_Ioo_sigmaPlus fS γ τ ρ bEffMin bEffMax hs1 hs2
    have hdiff_le : gS - genThresholdSigmaPlusZ fS γ ρ ≤ 0 := sub_nonpos.mpr hs2.le
    rw [hp_eq, hbStar, posPart_eq_zero.mpr hdiff_le, sub_self, zero_mul, zero_mul, mul_zero,
      add_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hb_pos_nn
  rcases le_or_gt gS (genThresholdSigmaMinusZ fS γ τ) with hs3 | hs3
  · have hp_le : p ≤ γ / ρ :=
      genDnemPrice_le_gamma_div_rho_of_gt hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax hs1
    have hp_ge : γ * τ ≤ p :=
      genDnemPrice_ge_gamma_mul_tau_of_le hτ0 hτ1 hρ0 hρ1 hγ0 hγ hs3
    have hbStar : bStar = 0 :=
      myopicBESSOutput_of_mem_Icc_sigmaZ fS γ τ ρ bEffMin bEffMax hs1 hs2 hs3
    rw [hbStar, posPart_zero, negPart_zero]
    have ht1 : (γ * τ - p) * b⁺ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hb_pos_nn
    have ht2 : (p - γ / ρ) * b⁻ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hb_neg_nn
    linarith
  rcases lt_or_ge gS (genThresholdSigmaMinus fS γ τ bEffMax) with hs4 | hs4
  · have hp_eq : p = γ * τ :=
      genDnemPrice_of_mem_Ioo_sigmaMinus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
        (hΔσ.trans hs1.le) hs1 hs2 hs3 hs4
    have hbStar : bStar = gS - genThresholdSigmaMinusZ fS γ τ :=
      myopicBESSOutput_of_mem_Ioo_sigmaMinus fS γ τ ρ bEffMin bEffMax hs1 hs2 hs3 hs4
    have hdiff_nn : 0 ≤ gS - genThresholdSigmaMinusZ fS γ τ := sub_nonneg.mpr hs3.le
    rw [hp_eq, hbStar, negPart_eq_zero.mpr hdiff_nn, sub_self, zero_mul, zero_mul, mul_zero,
      zero_add, zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hb_neg_nn
  · have hp_le : p ≤ γ * τ :=
      genDnemPrice_le_gamma_mul_tau_of_gt hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax hs3
    have hbStar : bStar = bEffMax :=
      myopicBESSOutput_of_ge_sigmaMinus fS γ τ ρ bEffMin bEffMax hbMin hbMax hzz hs4
    rw [hbStar, posPart_eq_self.mpr hbMax, negPart_eq_zero.mpr hbMax]
    have ht1 : (γ * τ - p) * b⁺ ≤ (γ * τ - p) * bEffMax :=
      mul_le_mul_of_nonneg_left hb_pos_le (by linarith)
    have ht2 : (p - γ / ρ) * b⁻ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hb_neg_nn
    linarith

/-- Single-stage resource co-optimization optimality: `(genDnemOptimalDemand, myopicBESSOutput)`
maximizes `stageCooptObjective` over all feasible consumption profiles `d` and all battery actions
`b \in [-bEffMin, bEffMax]`. -/
theorem stageCooptObjective_le_genDnem {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) (g : ι → ℝ)
    {d : ι → κ → ℝ} (hd : IsFeasibleProfile S K dMin dMax d)
    {b : ℝ} (hb : b ∈ Set.Icc (-bEffMin) bEffMax) :
    let gS := coalitionGeneration S g
    let fS := coalitionThreshold S K dMin dMax f
    let bStar := myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS
    let dStar := genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
    stageCooptObjective S K U πPlus πMinus γ τ ρ d b g ≤
      stageCooptObjective S K U πPlus πMinus γ τ ρ dStar bStar g := by
  intro gS fS bStar dStar
  let πStar := genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
  have hπStar : πStar ∈ Set.Icc πMinus πPlus :=
    genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f gS
  have hd_le : (∑ i ∈ S, memberUtility K (U i) (d i)) - πStar * coalitionConsumption S K d ≤
      (∑ i ∈ S, memberUtility K (U i) (dStar i)) - πStar * coalitionConsumption S K dStar := by
    have hsum : ∑ i ∈ S, (memberUtility K (U i) (d i) - πStar * memberConsumption K (d i)) ≤
        ∑ i ∈ S, (memberUtility K (U i) (dStar i) - πStar * memberConsumption K (dStar i)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [memberUtility_def, memberUtility_def, memberConsumption_def, memberConsumption_def]
      have hk_le : ∑ k ∈ K, (U i k (d i k) - πStar * d i k) ≤
          ∑ k ∈ K, (U i k (dStar i k) - πStar * dStar i k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        dsimp only [dStar]
        rw [genDnemOptimalDemand_def]
        exact device_surplus_le_optimalDeviceDemand (hreg.device hi hk) hπStar
          (isFeasibleBundle_iff.mp (isFeasibleProfile_iff.mp hd i hi) k hk)
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hk_le
      linarith
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← coalitionConsumption_def] at hsum
    exact hsum
  have hnem_le : πStar * (coalitionConsumption S K d + b - gS) ≤
      nemPayment πPlus πMinus (coalitionConsumption S K d + b - gS) :=
    mul_le_nemPayment hπStar _
  have hnem_star : nemPayment πPlus πMinus (coalitionConsumption S K dStar + bStar - gS) =
      πStar * (coalitionConsumption S K dStar + bStar - gS) := by
    dsimp only [dStar, bStar, πStar, fS]
    rw [coalitionConsumption_genDnemOptimalDemand]
    exact nemPayment_genDnem_eq_mul
      (fun i hi k hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
      (fun i hi k hk ↦ (hreg.device hi hk).antitoneOn_invMarginal)
      hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax gS
  have hb_le : storageSalvageValue γ τ ρ b - πStar * b ≤
      storageSalvageValue γ τ ρ bStar - πStar * bStar :=
    salvage_sub_genDnemPrice_le_myopic
      (fun i hi k hk ↦ (hreg.device hi hk).antitoneOn_invMarginal)
      hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax gS hb
  rw [stageCooptObjective_def, stageCooptObjective_def]
  dsimp only [gS] at hnem_le hnem_star
  linarith

/-- Optimality of the unclipped myopic Generalized D-NEM policy `\hat{\mu}^*` for the SoC-relaxed
$T$-stage stochastic MDP. -/
theorem expectedMultiIntervalWelfare_le_relaxedGenDnem [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℕ) {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℕ → ℝ} {γ τ ρ bMin bMax : ℝ}
    {dMin dMax : ℕ → ι → κ → ℝ} {U L f : ℕ → ι → κ → ℝ → ℝ}
    (hreg : ∀ t < T, IsConcaveCommunity S K (πMinus t) (πPlus t) (dMin t) (dMax t)
      (U t) (L t) (f t))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < T, γ ∈ Set.Icc (πMinus t / τ) (ρ * πPlus t))
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax)
    {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ)
    (g : Ω → ℕ → ι → ℝ)
    {P : Ω → ℕ → ι → ℝ → ℝ} {d : Ω → ℕ → ι → κ → ℝ} {bN : Ω → ℕ → ℝ}
    (hd : ∀ ω, ∀ t < T, IsFeasibleProfile S K (dMin t) (dMax t) (d ω t))
    (hbN : ∀ ω, ∀ t < T, bN ω t ∈ Set.Icc (-bMin) bMax)
    (hpn : ∀ ω, ∀ t < T, IsProfitNeutral S (πPlus t) (πMinus t) (P ω t)
      (fun i ↦ memberNetConsumptionWithBESS K (d ω t i) (ξ i * bN ω t) (g ω t i)))
    (hint : ∀ t < T, ∀ i ∈ S, Integrable
      (fun ω ↦ memberReward K (U t i) (P ω t i) γ τ ρ (d ω t i) (ξ i * bN ω t) (g ω t i)) μ)
    (hint_star : ∀ t < T, ∀ i ∈ S, Integrable
      (fun ω ↦
        let gS := coalitionGeneration S (g ω t)
        let bStar := myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t))
          γ τ ρ bMin bMax gS
        memberReward K (U t i)
          (genDnemPayment S K (πPlus t) (πMinus t) γ τ ρ bMin bMax (dMin t) (dMax t) (f t) gS)
          γ τ ρ
          (genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
            (dMin t) (dMax t) (f t) gS i)
          (ξ i * bStar) (g ω t i)) μ) :
    expectedMultiIntervalWelfare μ T S K U P γ τ ρ d (fun ω t i ↦ ξ i * bN ω t) g ≤
      expectedMultiIntervalWelfare μ T S K U
        (fun ω t _ ↦ genDnemPayment S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
          (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t)))
        γ τ ρ
        (fun ω t ↦ genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
          (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t)))
        (fun ω t i ↦ ξ i * myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t))
          γ τ ρ bMin bMax (coalitionGeneration S (g ω t)))
        g := by
  rw [expectedMultiIntervalWelfare_def, expectedMultiIntervalWelfare_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  rw [← integral_finsetSum S (hint t htT), ← integral_finsetSum S (hint_star t htT)]
  refine integral_mono (integrable_finsetSum S (hint t htT))
    (integrable_finsetSum S (hint_star t htT)) fun ω ↦ ?_
  have hpn_star : IsProfitNeutral S (πPlus t) (πMinus t)
      (fun _ ↦ genDnemPayment S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
        (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t)))
      (fun i ↦ memberNetConsumptionWithBESS K
        (genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
          (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t)) i)
        (ξ i * myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t))
          γ τ ρ bMin bMax (coalitionGeneration S (g ω t)))
        (g ω t i)) := by
    have hpn0 := isProfitNeutral_genDnem (hreg t htT) hτ0 hτ1 hρ0 hρ1 hγ0 (hγ t htT) hbMin hbMax
      (g := g ω t) hξ.sum_eq_one
    have hfun : (fun i ↦ memberNetConsumptionWithBESS K
          (genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
            (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t)) i)
          (ξ i * myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t))
            γ τ ρ bMin bMax (coalitionGeneration S (g ω t)))
          (g ω t i)) =
        (fun i ↦ memberNetConsumption K
          (genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
            (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t)) i)
          (effectiveMemberGeneration (g ω t i) (ξ i)
            (myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t))
              γ τ ρ bMin bMax (coalitionGeneration S (g ω t))))) :=
      funext fun i ↦ by
        rw [memberNetConsumptionWithBESS_eq_memberNetConsumption, effectiveMemberGeneration_def]
    rwa [hfun]
  rw [sum_memberReward_eq_stageCooptObjective K (U t) (πPlus t) (πMinus t) γ τ ρ (d ω t) hξ
      (bN ω t) (g ω t) (hpn ω t htT),
    sum_memberReward_eq_stageCooptObjective K (U t) (πPlus t) (πMinus t) γ τ ρ _ hξ _ (g ω t)
      hpn_star]
  exact stageCooptObjective_le_genDnem (hreg t htT) hτ0 hτ1 hρ0 hρ1 hγ0 (hγ t htT) hbMin hbMax
    (g ω t) (hd ω t htT) (hbN ω t htT)

/-- Positive homogeneity of `storageSalvageValue` for non-negative storage shares `0 \le \xi`. -/
theorem storageSalvageValue_mul_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (γ τ ρ b : ℝ) :
    storageSalvageValue γ τ ρ (ξ * b) = ξ * storageSalvageValue γ τ ρ b := by
  rw [storageSalvageValue_def, storageSalvageValue_def,
    real_posPart_mul_of_nonneg hξ, real_negPart_mul_of_nonneg hξ]
  ring

/-- Member-level storage salvage minus clearing-price payment optimality over
`[-\xi_i \underline{\mathcal{B}}, \xi_i \overline{\mathcal{B}}]` for any `0 \le \xi_i`. -/
theorem salvage_sub_genDnemPrice_le_share_myopic {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) (gS : ℝ)
    {ξ_i b_i : ℝ} (hξ : 0 ≤ ξ_i) (hb : b_i ∈ Set.Icc (-(ξ_i * bEffMin)) (ξ_i * bEffMax)) :
    let fS := coalitionThreshold S K dMin dMax f
    let p := genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
    let bStar := myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS
    storageSalvageValue γ τ ρ b_i - p * b_i ≤
      storageSalvageValue γ τ ρ (ξ_i * bStar) - p * (ξ_i * bStar) := by
  intro fS p bStar
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · have hb0 : b_i = 0 := by linarith [hb.1, hb.2]
    rw [hb0, zero_mul, storageSalvageValue_zero, mul_zero]
  · have hdiv : b_i / ξ_i ∈ Set.Icc (-bEffMin) bEffMax :=
      ⟨by rw [le_div_iff₀ hξ_pos]; linarith [hb.1],
       by rw [div_le_iff₀ hξ_pos]; linarith [hb.2]⟩
    have hle := salvage_sub_genDnemPrice_le_myopic (dMin := dMin) (dMax := dMax)
      hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax gS hdiv
    have hmul := mul_le_mul_of_nonneg_left hle hξ_pos.le
    have hb_eq : ξ_i * (b_i / ξ_i) = b_i := mul_div_cancel₀ b_i hξ_pos.ne'
    have hsalv : ξ_i * storageSalvageValue γ τ ρ (b_i / ξ_i) = storageSalvageValue γ τ ρ b_i := by
      rw [← storageSalvageValue_mul_of_nonneg hξ_pos.le, hb_eq]
    have hsalv_star :
        ξ_i * storageSalvageValue γ τ ρ bStar = storageSalvageValue γ τ ρ (ξ_i * bStar) :=
      (storageSalvageValue_mul_of_nonneg hξ_pos.le γ τ ρ bStar).symm
    have h1 : ξ_i * (storageSalvageValue γ τ ρ (b_i / ξ_i) - p * (b_i / ξ_i)) =
        storageSalvageValue γ τ ρ b_i - p * b_i := by
      calc
        ξ_i * (storageSalvageValue γ τ ρ (b_i / ξ_i) - p * (b_i / ξ_i))
          = ξ_i * storageSalvageValue γ τ ρ (b_i / ξ_i) - p * (ξ_i * (b_i / ξ_i)) := by ring
        _ = storageSalvageValue γ τ ρ b_i - p * b_i := by rw [hsalv, hb_eq]
    have h2 : ξ_i * (storageSalvageValue γ τ ρ bStar - p * bStar) =
        storageSalvageValue γ τ ρ (ξ_i * bStar) - p * (ξ_i * bStar) := by
      rw [mul_sub, hsalv_star]; ring
    linarith

/-- Full reward-level individual rationality under Generalized D-NEM: member `i`'s community
reward under `(genDnemOptimalDemand, \xi_i b_{\mathcal{N}t}^*)` dominates the standalone NEM X
benchmark reward for EVERY feasible consumption bundle `d_i \in \mathcal{D}_i` and EVERY
standalone BESS action `b_i \in [-\xi_i \underline{\mathcal{B}}, \xi_i \overline{\mathcal{B}}]`
when `0 \le \xi_i`. -/
theorem nemReward_le_memberReward_genDnem_forall {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) (gS : ℝ) (g : ι → ℝ)
    {i : ι} (hi : i ∈ S) {ξ_i : ℝ} (hξ : 0 ≤ ξ_i)
    {d_i : κ → ℝ} (hd_i : d_i ∈ feasibleBundles K (dMin i) (dMax i))
    {b_i : ℝ} (hb_i : b_i ∈ Set.Icc (-(ξ_i * bEffMin)) (ξ_i * bEffMax)) :
    let fS := coalitionThreshold S K dMin dMax f
    let bStar := myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS
    nemReward K (U i) πPlus πMinus γ τ ρ d_i b_i (g i) ≤
      memberReward K (U i)
        (genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) γ τ ρ
        (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i)
        (ξ_i * bStar) (g i) := by
  intro fS bStar
  set p := genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
  have hp : p ∈ Set.Icc πMinus πPlus :=
    genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f gS
  have hd_le := memberUtility_sub_priceResponsiveDemand_le
    (fun _ hk ↦ hreg.device hi hk) hp (mem_feasibleBundles_iff.mp hd_i)
  have hnem : p * memberNetConsumptionWithBESS K d_i b_i (g i) ≤
      nemPayment πPlus πMinus (memberNetConsumptionWithBESS K d_i b_i (g i)) :=
    mul_le_nemPayment hp _
  have hb_le := salvage_sub_genDnemPrice_le_share_myopic (dMin := dMin) (dMax := dMax)
    (fun _ hj _ hk ↦ (hreg.device hj hk).antitoneOn_invMarginal)
    hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax gS hξ hb_i
  rw [nemReward_def, memberReward_def, genDnemPayment_def, memberNetConsumptionWithBESS_def,
    memberNetConsumptionWithBESS_def, genDnemOptimalDemand_eq_priceResponsiveDemand]
  rw [memberNetConsumptionWithBESS_def] at hnem
  linarith

/-! ### Unconditional SoC-preserving projected myopic Generalized D-NEM policy -/

section ProjectedMyopicBESS

/-- Stage-`t` projected myopic BESS scheduling output evaluated at effective state-dependent limits
`\underline{\mathcal{B}}_{\mathcal{N}t} = \min(b_{\min}, \rho x_t)` and
`\overline{\mathcal{B}}_{\mathcal{N}t} = \min(b_{\max}, (E - x_t)/\tau)` along `projectedMyopicSoC`.
-/
noncomputable def projectedMyopicBESSOutput (fS : ℕ → ℝ → ℝ) (γ τ ρ bMin bMax E x0 : ℝ)
    (gS : ℕ → ℝ) (t : ℕ) : ℝ :=
  let x_t := projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t
  myopicBESSOutput (fS t) γ τ ρ
    (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t) (gS t)

/-- Stage-`t` Generalized D-NEM clearing price under projected effective BESS limits. -/
noncomputable def projectedMyopicDnemPrice (S : Finset ι) (K : Finset κ)
    (πPlus πMinus : ℕ → ℝ) (γ τ ρ bMin bMax E x0 : ℝ)
    (dMin dMax : ℕ → ι → κ → ℝ) (f : ℕ → ι → κ → ℝ → ℝ) (gS : ℕ → ℝ) (t : ℕ) : ℝ :=
  let fS : ℕ → ℝ → ℝ := fun s ↦ coalitionThreshold S K (dMin s) (dMax s) (f s)
  let x_t := projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t
  genDnemPrice S K (πPlus t) (πMinus t) γ τ ρ
    (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t) (dMin t) (dMax t) (f t) (gS t)

/-- Stage-`t` Generalized D-NEM payment rule under projected effective BESS limits. -/
noncomputable def projectedMyopicDnemPayment (S : Finset ι) (K : Finset κ)
    (πPlus πMinus : ℕ → ℝ) (γ τ ρ bMin bMax E x0 : ℝ)
    (dMin dMax : ℕ → ι → κ → ℝ) (f : ℕ → ι → κ → ℝ → ℝ) (gS : ℕ → ℝ) (t : ℕ) (z : ℝ) : ℝ :=
  projectedMyopicDnemPrice S K πPlus πMinus γ τ ρ bMin bMax E x0 dMin dMax f gS t * z

/-- Stage-`t` Generalized D-NEM optimal member demand under projected effective BESS limits. -/
noncomputable def projectedMyopicDnemOptimalDemand (S : Finset ι) (K : Finset κ)
    (πPlus πMinus : ℕ → ℝ) (γ τ ρ bMin bMax E x0 : ℝ)
    (dMin dMax : ℕ → ι → κ → ℝ) (f : ℕ → ι → κ → ℝ → ℝ) (gS : ℕ → ℝ) (t : ℕ)
    (i : ι) (k : κ) : ℝ :=
  optimalDeviceDemand (dMin t i k) (dMax t i k) (f t i k)
    (projectedMyopicDnemPrice S K πPlus πMinus γ τ ρ bMin bMax E x0 dMin dMax f gS t)

theorem projectedMyopicBESSOutput_mem_effLimits (fS : ℕ → ℝ → ℝ) (γ : ℝ)
    {τ ρ bMin bMax E x0 : ℝ} (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hx0 : x0 ∈ Set.Icc 0 E) (gS : ℕ → ℝ) (t : ℕ) :
    let x_t := projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t
    projectedMyopicBESSOutput fS γ τ ρ bMin bMax E x0 gS t ∈
      Set.Icc (-effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t) := by
  have hx := projectedMyopicSoC_mem_Icc fS γ hbMin hbMax hτ hρ hx0 gS t
  exact myopicBESSOutput_mem_Icc (fS t) γ τ ρ
    (effDischargeLimit_nonneg hbMin hρ.le hx.1)
    (effChargeLimit_nonneg hbMax hτ hx.2) (gS t)

theorem projectedMyopicBESSOutput_mem_Icc (fS : ℕ → ℝ → ℝ) (γ : ℝ)
    {τ ρ bMin bMax E x0 : ℝ} (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hx0 : x0 ∈ Set.Icc 0 E) (gS : ℕ → ℝ) (t : ℕ) :
    projectedMyopicBESSOutput fS γ τ ρ bMin bMax E x0 gS t ∈ Set.Icc (-bMin) bMax := by
  have hmem := projectedMyopicBESSOutput_mem_effLimits fS γ hbMin hbMax hτ hρ hx0 gS t
  dsimp only at hmem
  rw [effDischargeLimit_def, effChargeLimit_def] at hmem
  exact ⟨(neg_le_neg (min_le_left bMin _)).trans hmem.1, hmem.2.trans (min_le_left bMax _)⟩

/-- The projected myopic Generalized D-NEM policy unconditionally maintains SoC bounds `[0, E]`,
power-rate bounds `[-bMin, bMax]`, and stagewise cost-causation conformity
(`IsCostCausationConforming`) whenever `x_0 \in [0, E]`. -/
theorem isCostCausationConforming_projectedMyopicGenDnem {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℕ → ℝ} {γ τ ρ bMin bMax E x0 : ℝ}
    {dMin dMax : ℕ → ι → κ → ℝ} {U L f : ℕ → ι → κ → ℝ → ℝ}
    {T : ℕ} (hreg : ∀ t < T, IsConcaveCommunity S K (πMinus t) (πPlus t) (dMin t) (dMax t)
      (U t) (L t) (f t))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < T, γ ∈ Set.Icc (πMinus t / τ) (ρ * πPlus t))
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax) (hx0 : x0 ∈ Set.Icc 0 E)
    {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ) (g : ℕ → ι → ℝ) :
    let fS : ℕ → ℝ → ℝ := fun s ↦ coalitionThreshold S K (dMin s) (dMax s) (f s)
    let gS : ℕ → ℝ := fun s ↦ coalitionGeneration S (g s)
    let bProj := projectedMyopicBESSOutput fS γ τ ρ bMin bMax E x0 gS
    let PProj := fun t _ ↦ projectedMyopicDnemPayment S K πPlus πMinus γ τ ρ bMin bMax E x0
      dMin dMax f gS t
    let dProj := projectedMyopicDnemOptimalDemand S K πPlus πMinus γ τ ρ bMin bMax E x0
      dMin dMax f gS
    (∀ t, bessSoCTrajectory τ ρ x0 bProj t ∈ Set.Icc 0 E) ∧
    (∀ t, bProj t ∈ Set.Icc (-bMin) bMax) ∧
    (∀ t < T, IsCostCausationConforming S K (dMin t) (dMax t) (U t) (πPlus t) (πMinus t)
      (PProj t) (dProj t) (fun i ↦ effectiveMemberGeneration (g t i) (ξ i) (bProj t))) := by
  intro fS gS bProj PProj dProj
  have hsoc_eq : ∀ t, bessSoCTrajectory τ ρ x0 bProj t =
      projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t := by
    intro t
    induction t with
    | zero => rw [bessSoCTrajectory_zero, projectedMyopicSoC_zero]
    | succ s ih =>
      rw [bessSoCTrajectory_succ, projectedMyopicSoC_succ, ih]
      rfl
  refine ⟨fun t ↦ ?_,
    fun t ↦ projectedMyopicBESSOutput_mem_Icc fS γ hbMin hbMax hτ0 hρ0 hx0 gS t,
    fun t ht ↦ ?_⟩
  · rw [hsoc_eq t]
    exact projectedMyopicSoC_mem_Icc fS γ hbMin hbMax hτ0 hρ0 hx0 gS t
  · set x_t := projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t
    have hx_t := projectedMyopicSoC_mem_Icc fS γ hbMin hbMax hτ0 hρ0 hx0 gS t
    have hcc := isCostCausationConforming_genDnem (hreg t ht) hτ0 hτ1 hρ0 hρ1 hγ0 (hγ t ht)
      (effDischargeLimit_nonneg hbMin hρ0.le hx_t.1)
      (effChargeLimit_nonneg hbMax hτ0 hx_t.2) (g := g t) hξ.sum_eq_one
    have hP : PProj t = fun _ ↦ genDnemPayment S K (πPlus t) (πMinus t) γ τ ρ
        (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t)
        (dMin t) (dMax t) (f t) (gS t) := by
      ext _ z
      exact (genDnemPayment_def S K (πPlus t) (πMinus t) γ τ ρ
        (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t)
        (dMin t) (dMax t) (f t) (gS t) z).symm
    have hd : dProj t = genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ
        (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t)
        (dMin t) (dMax t) (f t) (gS t) := by
      ext i k
      exact (genDnemOptimalDemand_def S K (πPlus t) (πMinus t) γ τ ρ
        (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t)
        (dMin t) (dMax t) (f t) (gS t) i k).symm
    have hb : bProj t = myopicBESSOutput (fS t) γ τ ρ
        (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t) (gS t) := rfl
    rw [hP, hd, hb]
    exact hcc

/-- Single-step equivalence of projected vs. unclipped myopic BESS scheduling whenever
`x \in [0, E]` and the unclipped action keeps `bessNextSoC` inside `[0, E]`. -/
theorem myopicBESSOutput_effLimits_eq_of_bessNextSoC_mem_Icc
    (fS : ℝ → ℝ) (γ : ℝ) {τ ρ bMin bMax E x : ℝ}
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax) (hτ : 0 < τ) (hρ : 0 < ρ)
    (hx : x ∈ Set.Icc 0 E)
    (hzz : genThresholdSigmaPlusZ fS γ ρ ≤ genThresholdSigmaMinusZ fS γ τ) (gS : ℝ)
    (hsoc : bessNextSoC τ ρ x (myopicBESSOutput fS γ τ ρ bMin bMax gS) ∈ Set.Icc 0 E) :
    myopicBESSOutput fS γ τ ρ
        (effDischargeLimit bMin ρ x) (effChargeLimit bMax τ E x) gS =
      myopicBESSOutput fS γ τ ρ bMin bMax gS := by
  let b := myopicBESSOutput fS γ τ ρ bMin bMax gS
  let z1 := genThresholdSigmaPlusZ fS γ ρ
  let z2 := genThresholdSigmaMinusZ fS γ τ
  let d := gS - z1
  let c := gS - z2
  have hc_le_d : c ≤ d := sub_le_sub_left hzz gS
  have hEff_nn : 0 ≤ effDischargeLimit bMin ρ x := effDischargeLimit_nonneg hbMin hρ.le hx.1
  have hEffM_nn : 0 ≤ effChargeLimit bMax τ E x := effChargeLimit_nonneg hbMax hτ hx.2
  have hb_eq : b = max (-bMin) (min 0 d) + min bMax (max 0 c) :=
    myopicBESSOutput_eq_min_add_max fS γ τ ρ hbMin hbMax hzz gS
  have hb_eff : myopicBESSOutput fS γ τ ρ
      (effDischargeLimit bMin ρ x) (effChargeLimit bMax τ E x) gS =
      max (-effDischargeLimit bMin ρ x) (min 0 d) + min (effChargeLimit bMax τ E x) (max 0 c) :=
    myopicBESSOutput_eq_min_add_max fS γ τ ρ hEff_nn hEffM_nn hzz gS
  rcases lt_or_ge d 0 with hd_lt | hd_ge
  · have hc_lt : c < 0 := lt_of_le_of_lt hc_le_d hd_lt
    have hb_neg : b = max (-bMin) d := by
      rw [hb_eq, min_eq_right hd_lt.le, max_eq_left hc_lt.le, min_eq_right hbMax, add_zero]
    have hb_nonpos : b ≤ 0 := by rw [hb_neg]; exact max_le (by linarith) hd_lt.le
    have hsoc_nn := hsoc.1
    rw [bessNextSoC_of_nonpos τ ρ x hb_nonpos] at hsoc_nn
    have hmul_b : -(ρ * x) ≤ b := by
      have h1 : -x ≤ b / ρ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hρ.le
      rw [mul_div_cancel₀ _ hρ.ne'] at h2
      linarith
    have hmin_eq : max (-effDischargeLimit bMin ρ x) d = max (-bMin) d := by
      rw [effDischargeLimit_def]
      rcases le_total bMin (ρ * x) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        refine le_antisymm (max_le ?_ (le_max_right _ _)) (max_le_max_right d (by linarith))
        linarith [hb_neg, hmul_b]
    change _ = b
    rw [hb_eff, hb_eq, min_eq_right hd_lt.le, max_eq_left hc_lt.le,
      min_eq_right hbMax, min_eq_right hEffM_nn, hmin_eq]
  · rcases le_or_gt c 0 with hc_le | hc_gt
    · change _ = b
      rw [hb_eff, hb_eq, min_eq_left hd_ge, max_eq_left hc_le,
        max_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right hbMax, min_eq_right hEffM_nn]
    · have hd_gt : 0 < d := lt_of_lt_of_le hc_gt hc_le_d
      have hb_pos : b = min bMax c := by
        rw [hb_eq, min_eq_left hd_gt.le, max_eq_right (by linarith), max_eq_right hc_gt.le,
          zero_add]
      have hb_nonneg : 0 ≤ b := by rw [hb_pos]; exact le_min hbMax hc_gt.le
      have hsoc_le := hsoc.2
      rw [bessNextSoC_of_nonneg τ ρ x hb_nonneg] at hsoc_le
      have hle_div : b ≤ (E - x) / τ := (le_div_iff₀ hτ).mpr (by linarith)
      have hmin_eq : min (effChargeLimit bMax τ E x) c = min bMax c := by
        rw [effChargeLimit_def, min_assoc, min_comm ((E - x) / τ) c, ← min_assoc]
        exact min_eq_left (by rwa [← hb_pos])
      change _ = b
      rw [hb_eff, hb_eq, min_eq_left hd_gt.le, max_eq_right hc_gt.le,
        max_eq_right (by linarith), max_eq_right (by linarith), hmin_eq]

/-- Whenever the unclipped myopic trajectory stays in `[0, E]`, `projectedMyopicSoC` and
`projectedMyopicBESSOutput` coincide identically with the unclipped `bessSoCTrajectory` and
`myopicBESSOutput`. -/
theorem projectedMyopicSoC_eq_bessSoCTrajectory_of_mem_Icc
    (fS : ℕ → ℝ → ℝ) (γ : ℝ) {τ ρ bMin bMax E x0 : ℝ}
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax) (hτ : 0 < τ) (hρ : 0 < ρ)
    (hzz : ∀ s, genThresholdSigmaPlusZ (fS s) γ ρ ≤ genThresholdSigmaMinusZ (fS s) γ τ)
    (gS : ℕ → ℝ) (T : ℕ)
    (hsoc_star : ∀ t ≤ T,
      bessSoCTrajectory τ ρ x0
        (fun s ↦ myopicBESSOutput (fS s) γ τ ρ bMin bMax (gS s)) t ∈ Set.Icc 0 E) :
    (∀ t ≤ T, projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t =
      bessSoCTrajectory τ ρ x0
        (fun s ↦ myopicBESSOutput (fS s) γ τ ρ bMin bMax (gS s)) t) ∧
    (∀ t < T, projectedMyopicBESSOutput fS γ τ ρ bMin bMax E x0 gS t =
      myopicBESSOutput (fS t) γ τ ρ bMin bMax (gS t)) := by
  have htraj : ∀ t ≤ T, projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t =
      bessSoCTrajectory τ ρ x0
        (fun s ↦ myopicBESSOutput (fS s) γ τ ρ bMin bMax (gS s)) t := by
    intro t ht
    induction t with
    | zero => rw [projectedMyopicSoC_zero, bessSoCTrajectory_zero]
    | succ s ih =>
      have hsT : s ≤ T := Nat.le_of_succ_le ht
      have hx_s := hsoc_star s hsT
      have hx_succ := hsoc_star (s + 1) ht
      rw [bessSoCTrajectory_succ] at hx_succ
      rw [projectedMyopicSoC_succ, bessSoCTrajectory_succ, ih hsT]
      dsimp only
      rw [myopicBESSOutput_effLimits_eq_of_bessNextSoC_mem_Icc (fS s) γ
        hbMin hbMax hτ hρ hx_s (hzz s) (gS s) hx_succ]
  refine ⟨htraj, fun t ht ↦ ?_⟩
  have hx_t := hsoc_star t ht.le
  have hx_succ := hsoc_star (t + 1) ht
  rw [bessSoCTrajectory_succ] at hx_succ
  dsimp only [projectedMyopicBESSOutput]
  rw [htraj t ht.le]
  exact myopicBESSOutput_effLimits_eq_of_bessNextSoC_mem_Icc (fS t) γ
    hbMin hbMax hτ hρ hx_t (hzz t) (gS t) hx_succ

end ProjectedMyopicBESS

/-! ### Finite-measure Bochner integrability and `hint_star`-free stochastic MDP optimality -/

section BochnerIntegrability

private lemma clampBox_mem_Icc {a b x : ℝ} (hab : a ≤ b) : max a (min x b) ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clampBox_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : max a (min x b) = x := by
  rw [min_eq_left hx.2, max_eq_right hx.1]

private lemma measurable_storageSalvageValue (γ τ ρ : ℝ) :
    Measurable (storageSalvageValue γ τ ρ) := by
  have hfun : storageSalvageValue γ τ ρ =
      fun b ↦ γ * (τ * max 0 b - (-min 0 b) / ρ) := by
    ext b
    rw [storageSalvageValue_def, real_posPart_eq_max, real_negPart_eq_neg_min]
  rw [hfun]
  exact (continuous_const.mul ((continuous_const.mul (continuous_const.max continuous_id)).sub
    ((continuous_const.min continuous_id).neg.div_const ρ))).measurable

private lemma abs_storageSalvageValue_le (γ τ ρ : ℝ) (hτ : 0 ≤ τ) (hρ : 0 < ρ) (b : ℝ) :
    |storageSalvageValue γ τ ρ b| ≤ |γ| * (τ + 1 / ρ) * |b| := by
  rw [storageSalvageValue_def, abs_mul]
  have hp_nn : 0 ≤ b⁺ := posPart_nonneg b
  have hn_nn : 0 ≤ b⁻ := negPart_nonneg b
  have hp_le : b⁺ ≤ |b| := by
    rw [real_posPart_eq_max]
    exact max_le (abs_nonneg b) (le_abs_self b)
  have hn_le : b⁻ ≤ |b| := by
    rw [real_negPart_eq_neg_min]
    linarith [le_min (neg_nonpos.mpr (abs_nonneg b)) (neg_abs_le b)]
  have hinner : |τ * b⁺ - b⁻ / ρ| ≤ (τ + 1 / ρ) * |b| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hτ hp_nn), abs_of_nonneg (div_nonneg hn_nn hρ.le)]
    calc
      τ * b⁺ + b⁻ / ρ ≤ τ * |b| + |b| / ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hp_le hτ) (div_le_div_of_nonneg_right hn_le hρ.le)
      _ = (τ + 1 / ρ) * |b| := by ring
  calc
    |γ| * |τ * b⁺ - b⁻ / ρ| ≤ |γ| * ((τ + 1 / ρ) * |b|) :=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg γ)
    _ = |γ| * (τ + 1 / ρ) * |b| := by ring

private lemma exists_bound_memberUtility_Icc_bess {K : Finset κ} {dMin_i dMax_i : κ → ℝ}
    {U_i : κ → ℝ → ℝ} (hd : ∀ k ∈ K, dMin_i k ≤ dMax_i k)
    (hcont : ∀ k ∈ K, ContinuousOn (U_i k) (Set.Icc (dMin_i k) (dMax_i k))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : κ → ℝ, (∀ k ∈ K, d k ∈ Set.Icc (dMin_i k) (dMax_i k)) →
      |memberUtility K U_i d| ≤ C := by
  classical
  have hbd : ∀ k ∈ K, ∃ c : ℝ, ∀ x ∈ Set.Icc (dMin_i k) (dMax_i k), |U_i k x| ≤ c := by
    intro k hk
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨dMin_i k, le_rfl, hd k hk⟩ (hcont k hk).abs
    exact ⟨|U_i k x₀|, fun x hx ↦ hx₀ hx⟩
  let b : κ → ℝ := fun k ↦ if hk : k ∈ K then |Classical.choose (hbd k hk)| else 0
  refine ⟨∑ k ∈ K, b k,
    Finset.sum_nonneg fun k _ ↦ by dsimp only [b]; split_ifs; exact abs_nonneg _,
    fun d hd_mem ↦ ?_⟩
  rw [memberUtility_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  dsimp only [b]
  simp only [hk, ↓reduceDIte]
  exact (Classical.choose_spec (hbd k hk) (d k) (hd_mem k hk)).trans (le_abs_self _)

/-- Under a finite measure `\mu` and `\mu`-integrable member renewable generations `g_j`
(`j \in S`), each member's Generalized D-NEM equilibrium reward `memberReward` is `\mu`-integrable.
-/
theorem integrable_genDnemMemberReward [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Finset ι} {K : Finset κ} {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    (ξ_i : ℝ) {g : Ω → ι → ℝ} (hg_int : ∀ j ∈ S, Integrable (fun ω ↦ g ω j) μ)
    {i : ι} (hi : i ∈ S) :
    Integrable (fun ω ↦
      let gS := coalitionGeneration S (g ω)
      let bStar := myopicBESSOutput (coalitionThreshold S K dMin dMax f)
        γ τ ρ bEffMin bEffMax gS
      memberReward K (U i)
        (genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)
        γ τ ρ
        (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i)
        (ξ_i * bStar) (g ω i)) μ := by
  have hgS_int : Integrable (fun ω ↦ coalitionGeneration S (g ω)) μ := by
    simpa only [coalitionGeneration_def] using integrable_finsetSum S hg_int
  have hgS_aem : AEMeasurable (fun ω ↦ coalitionGeneration S (g ω)) μ :=
    hgS_int.aestronglyMeasurable.aemeasurable
  have hf_cont : ∀ j ∈ S, ∀ k ∈ K, ContinuousOn (f j k) (Set.Icc πMinus πPlus) :=
    fun _ hj _ hk ↦ (hreg.device hj hk).continuousOn_invMarginal
  have hf_anti : ∀ j ∈ S, ∀ k ∈ K, AntitoneOn (f j k) (Set.Icc πMinus πPlus) :=
    fun _ hj _ hk ↦ (hreg.device hj hk).antitoneOn_invMarginal
  have hπ_meas : Measurable (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f) :=
    measurable_genDnemPrice hf_cont hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
  have hπ_aem : AEStronglyMeasurable
      (fun ω ↦ genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
        (coalitionGeneration S (g ω))) μ :=
    (hπ_meas.comp_aemeasurable hgS_aem).aestronglyMeasurable
  have hb_meas : Measurable
      (myopicBESSOutput (coalitionThreshold S K dMin dMax f) γ τ ρ bEffMin bEffMax) :=
    measurable_myopicBESSOutput _ γ τ ρ bEffMin bEffMax
  have hb_aem : AEStronglyMeasurable (fun ω ↦ ξ_i *
      myopicBESSOutput (coalitionThreshold S K dMin dMax f) γ τ ρ bEffMin bEffMax
        (coalitionGeneration S (g ω))) μ :=
    ((hb_meas.const_mul ξ_i).comp_aemeasurable hgS_aem).aestronglyMeasurable
  have hsalv_aem : AEStronglyMeasurable (fun ω ↦ storageSalvageValue γ τ ρ (ξ_i *
      myopicBESSOutput (coalitionThreshold S K dMin dMax f) γ τ ρ bEffMin bEffMax
        (coalitionGeneration S (g ω)))) μ :=
    (((measurable_storageSalvageValue γ τ ρ).comp (hb_meas.const_mul ξ_i)).comp_aemeasurable
      hgS_aem).aestronglyMeasurable
  have hd_meas : ∀ k ∈ K, Measurable (fun gS ↦
      genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i k) :=
    fun k hk ↦ measurable_genDnemOptimalDemand hf_cont hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ
      hbMin hbMax hi hk
  have hU_meas : ∀ k ∈ K, Measurable (fun gS ↦
      U i k (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i k)) := by
    intro k hk
    have hdev := hreg.device hi hk
    have hc : Continuous fun x ↦ U i k (max (dMin i k) (min x (dMax i k))) :=
      hdev.contDiffOn.continuousOn.comp_continuous
        (continuous_const.max (continuous_id.min continuous_const))
        fun _ ↦ clampBox_mem_Icc hdev.dMin_le_dMax
    have hfun : (fun gS ↦ U i k (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax
        dMin dMax f gS i k)) = fun gS ↦ U i k (max (dMin i k) (min
        (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i k)
        (dMax i k))) := by
      ext gS
      rw [genDnemOptimalDemand_def,
        clampBox_eq_self (optimalDeviceDemand_mem_Icc hdev.dMin_le_dMax _ _)]
    rw [hfun]
    exact hc.measurable.comp (hd_meas k hk)
  have hutil_aem : AEStronglyMeasurable (fun ω ↦ memberUtility K (U i)
      (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
        (coalitionGeneration S (g ω)) i)) μ := by
    simp_rw [memberUtility_def]
    exact Finset.aestronglyMeasurable_fun_sum K fun k hk ↦
      ((hU_meas k hk).comp_aemeasurable hgS_aem).aestronglyMeasurable
  have hcons_aem : AEStronglyMeasurable (fun ω ↦ memberConsumption K
      (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
        (coalitionGeneration S (g ω)) i)) μ := by
    simp_rw [memberConsumption_def]
    exact Finset.aestronglyMeasurable_fun_sum K fun k hk ↦
      ((hd_meas k hk).comp_aemeasurable hgS_aem).aestronglyMeasurable
  have haesm : AEStronglyMeasurable (fun ω ↦
      let gS := coalitionGeneration S (g ω)
      let bStar := myopicBESSOutput (coalitionThreshold S K dMin dMax f)
        γ τ ρ bEffMin bEffMax gS
      memberReward K (U i)
        (genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)
        γ τ ρ
        (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i)
        (ξ_i * bStar) (g ω i)) μ := by
    simp_rw [memberReward_def, genDnemPayment_def, memberNetConsumptionWithBESS_def]
    exact (hutil_aem.sub (hπ_aem.mul ((hcons_aem.add hb_aem).sub
      (hg_int i hi).aestronglyMeasurable))).add hsalv_aem
  obtain ⟨C_U, _, hCU⟩ := exists_bound_memberUtility_Icc_bess
    (fun k hk ↦ (hreg.device hi hk).dMin_le_dMax)
    (fun k hk ↦ (hreg.device hi hk).contDiffOn.continuousOn)
  let M : ℝ := max |πMinus| |πPlus|
  let B : ℝ := max bEffMin bEffMax
  let C_d : ℝ := ∑ k ∈ K, max |dMin i k| |dMax i k|
  let C_S : ℝ := |γ| * (τ + 1 / ρ) * (|ξ_i| * B)
  have hB_nn : 0 ≤ B := hbMin.trans (le_max_left _ _)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hdom : Integrable (fun ω ↦ (C_U + M * (C_d + |ξ_i| * B) + C_S) + M * ‖g ω i‖) μ :=
    (integrable_const _).add ((hg_int i hi).norm.const_mul M)
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [memberReward_def, genDnemPayment_def, memberNetConsumptionWithBESS_def, Real.norm_eq_abs]
  set gS := coalitionGeneration S (g ω)
  set bStar := myopicBESSOutput (coalitionThreshold S K dMin dMax f) γ τ ρ bEffMin bEffMax gS
  set dStar := genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
  set p := genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
  have hd_mem : ∀ k ∈ K, dStar i k ∈ Set.Icc (dMin i k) (dMax i k) := fun k hk ↦ by
    dsimp only [dStar]
    rw [genDnemOptimalDemand_def]
    exact optimalDeviceDemand_mem_Icc (hreg.device hi hk).dMin_le_dMax _ _
  have hU_abs : |memberUtility K (U i) (dStar i)| ≤ C_U := hCU (dStar i) hd_mem
  have hd_abs : |memberConsumption K (dStar i)| ≤ C_d := by
    rw [memberConsumption_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hmem := hd_mem k hk
    exact abs_le.mpr ⟨by linarith [neg_abs_le (dMin i k), le_max_left |dMin i k| |dMax i k|,
        hmem.1],
      hmem.2.trans ((le_abs_self (dMax i k)).trans (le_max_right |dMin i k| |dMax i k|))⟩
  have hb_mem := myopicBESSOutput_mem_Icc (coalitionThreshold S K dMin dMax f) γ τ ρ hbMin hbMax gS
  have hb_abs : |bStar| ≤ B :=
    abs_le.mpr ⟨by linarith [le_max_left bEffMin bEffMax, hb_mem.1],
      hb_mem.2.trans (le_max_right bEffMin bEffMax)⟩
  have hp_mem := genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f gS
  have hp_abs : |p| ≤ M :=
    abs_le.mpr ⟨by linarith [neg_abs_le πMinus, le_max_left |πMinus| |πPlus|, hp_mem.1],
      hp_mem.2.trans ((le_abs_self πPlus).trans (le_max_right |πMinus| |πPlus|))⟩
  have hS_abs : |storageSalvageValue γ τ ρ (ξ_i * bStar)| ≤ C_S := by
    refine (abs_storageSalvageValue_le γ τ ρ hτ0.le hρ0 (ξ_i * bStar)).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_abs (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (by positivity))
  have hz_abs : |memberConsumption K (dStar i) + ξ_i * bStar - g ω i| ≤
      C_d + |ξ_i| * B + |g ω i| := by
    refine (abs_sub _ _).trans ?_
    refine add_le_add ((abs_add_le _ _).trans (add_le_add hd_abs ?_)) le_rfl
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb_abs (abs_nonneg _)
  have hpz_abs : |p * (memberConsumption K (dStar i) + ξ_i * bStar - g ω i)| ≤
      M * (C_d + |ξ_i| * B) + M * |g ω i| := by
    rw [abs_mul]
    calc
      |p| * |memberConsumption K (dStar i) + ξ_i * bStar - g ω i|
        ≤ M * (C_d + |ξ_i| * B + |g ω i|) :=
          mul_le_mul hp_abs hz_abs (abs_nonneg _) hM_nn
      _ = M * (C_d + |ξ_i| * B) + M * |g ω i| := by ring
  calc
    |memberUtility K (U i) (dStar i) - p * (memberConsumption K (dStar i) + ξ_i * bStar - g ω i) +
        storageSalvageValue γ τ ρ (ξ_i * bStar)|
      ≤ |memberUtility K (U i) (dStar i) -
          p * (memberConsumption K (dStar i) + ξ_i * bStar - g ω i)| +
          |storageSalvageValue γ τ ρ (ξ_i * bStar)| := abs_add_le _ _
    _ ≤ (|memberUtility K (U i) (dStar i)| +
          |p * (memberConsumption K (dStar i) + ξ_i * bStar - g ω i)|) + C_S :=
        add_le_add (abs_sub _ _) hS_abs
    _ ≤ (C_U + (M * (C_d + |ξ_i| * B) + M * |g ω i|)) + C_S :=
        add_le_add (add_le_add hU_abs hpz_abs) le_rfl
    _ = C_U + M * (C_d + |ξ_i| * B) + C_S + M * |g ω i| := by ring

/-- `hint_star`-free stochastic $T$-stage SoC-relaxed MDP optimality: under `[IsFiniteMeasure \mu]`
and `\mu`-integrable stagewise renewable generations `g`, the unclipped myopic Generalized D-NEM
policy's equilibrium rewards are automatically `\mu`-integrable and maximize expected multi-interval
welfare. -/
theorem expectedMultiIntervalWelfare_le_relaxedGenDnem_of_integrable [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℕ) {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℕ → ℝ} {γ τ ρ bMin bMax : ℝ}
    {dMin dMax : ℕ → ι → κ → ℝ} {U L f : ℕ → ι → κ → ℝ → ℝ}
    (hreg : ∀ t < T, IsConcaveCommunity S K (πMinus t) (πPlus t) (dMin t) (dMax t)
      (U t) (L t) (f t))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < T, γ ∈ Set.Icc (πMinus t / τ) (ρ * πPlus t))
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax)
    {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ)
    {g : Ω → ℕ → ι → ℝ} (hg_int : ∀ t < T, ∀ i ∈ S, Integrable (fun ω ↦ g ω t i) μ)
    {P : Ω → ℕ → ι → ℝ → ℝ} {d : Ω → ℕ → ι → κ → ℝ} {bN : Ω → ℕ → ℝ}
    (hd : ∀ ω, ∀ t < T, IsFeasibleProfile S K (dMin t) (dMax t) (d ω t))
    (hbN : ∀ ω, ∀ t < T, bN ω t ∈ Set.Icc (-bMin) bMax)
    (hpn : ∀ ω, ∀ t < T, IsProfitNeutral S (πPlus t) (πMinus t) (P ω t)
      (fun i ↦ memberNetConsumptionWithBESS K (d ω t i) (ξ i * bN ω t) (g ω t i)))
    (hint : ∀ t < T, ∀ i ∈ S, Integrable
      (fun ω ↦ memberReward K (U t i) (P ω t i) γ τ ρ (d ω t i) (ξ i * bN ω t) (g ω t i)) μ) :
    expectedMultiIntervalWelfare μ T S K U P γ τ ρ d (fun ω t i ↦ ξ i * bN ω t) g ≤
      expectedMultiIntervalWelfare μ T S K U
        (fun ω t _ ↦ genDnemPayment S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
          (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t)))
        γ τ ρ
        (fun ω t ↦ genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
          (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t)))
        (fun ω t i ↦ ξ i * myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t))
          γ τ ρ bMin bMax (coalitionGeneration S (g ω t)))
        g :=
  expectedMultiIntervalWelfare_le_relaxedGenDnem μ T hreg hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
    hξ g hd hbN hpn hint fun t ht i hi ↦
      integrable_genDnemMemberReward μ (hreg t ht) hτ0 hτ1 hρ0 hρ1 hγ0 (hγ t ht)
        hbMin hbMax (ξ i) (hg_int t ht) hi

/-- Exact optimality of `\hat{\mu}^*` for the SoC-constrained $T$-stage MDP whenever `\hat{\mu}^*`'s
own SoC trajectory remains within `[0, E]`: under `[IsFiniteMeasure \mu]` and integrable member
generations `g`, `\hat{\mu}^*` satisfies the SoC capacity constraint, satisfies power-rate bounds
`[-bMin, bMax]`, conforms with the cost-causation principle at every stage `t < T`, yields
`\mu`-integrable member rewards, and achieves at least the expected multi-interval welfare of any
SoC-feasible, rate-feasible, profit-neutral policy `(P, d, bN)`. -/
theorem expectedMultiIntervalWelfare_le_constrainedGenDnem_of_soc_mem_Icc [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℕ) {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℕ → ℝ} {γ τ ρ bMin bMax E x0 : ℝ}
    {dMin dMax : ℕ → ι → κ → ℝ} {U L f : ℕ → ι → κ → ℝ → ℝ}
    (hreg : ∀ t < T, IsConcaveCommunity S K (πMinus t) (πPlus t) (dMin t) (dMax t)
      (U t) (L t) (f t))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < T, γ ∈ Set.Icc (πMinus t / τ) (ρ * πPlus t))
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax)
    {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ)
    {g : Ω → ℕ → ι → ℝ} (hg_int : ∀ t < T, ∀ i ∈ S, Integrable (fun ω ↦ g ω t i) μ)
    (hsoc_star : ∀ ω, ∀ t ≤ T,
      bessSoCTrajectory τ ρ x0
        (fun s ↦ myopicBESSOutput (coalitionThreshold S K (dMin s) (dMax s) (f s))
          γ τ ρ bMin bMax (coalitionGeneration S (g ω s))) t ∈ Set.Icc 0 E) :
    let bStar : Ω → ℕ → ℝ := fun ω t ↦
      myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t))
        γ τ ρ bMin bMax (coalitionGeneration S (g ω t))
    let PStar : Ω → ℕ → ι → ℝ → ℝ := fun ω t _ ↦
      genDnemPayment S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
        (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t))
    let dStar : Ω → ℕ → ι → κ → ℝ := fun ω t ↦
      genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
        (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t))
    (∀ ω, ∀ t ≤ T, bessSoCTrajectory τ ρ x0 (bStar ω) t ∈ Set.Icc 0 E) ∧
    (∀ ω, ∀ t < T, bStar ω t ∈ Set.Icc (-bMin) bMax) ∧
    (∀ ω, ∀ t < T, IsCostCausationConforming S K (dMin t) (dMax t) (U t) (πPlus t) (πMinus t)
      (PStar ω t) (dStar ω t)
      (fun i ↦ effectiveMemberGeneration (g ω t i) (ξ i) (bStar ω t))) ∧
    (∀ t < T, ∀ i ∈ S, Integrable
      (fun ω ↦ memberReward K (U t i) (PStar ω t i) γ τ ρ (dStar ω t i)
        (ξ i * bStar ω t) (g ω t i)) μ) ∧
    ∀ (P : Ω → ℕ → ι → ℝ → ℝ) (d : Ω → ℕ → ι → κ → ℝ) (bN : Ω → ℕ → ℝ),
      (∀ ω, ∀ t ≤ T, bessSoCTrajectory τ ρ x0 (bN ω) t ∈ Set.Icc 0 E) →
      (∀ ω, ∀ t < T, IsFeasibleProfile S K (dMin t) (dMax t) (d ω t)) →
      (∀ ω, ∀ t < T, bN ω t ∈ Set.Icc (-bMin) bMax) →
      (∀ ω, ∀ t < T, IsProfitNeutral S (πPlus t) (πMinus t) (P ω t)
        (fun i ↦ memberNetConsumptionWithBESS K (d ω t i) (ξ i * bN ω t) (g ω t i))) →
      (∀ t < T, ∀ i ∈ S, Integrable
        (fun ω ↦ memberReward K (U t i) (P ω t i) γ τ ρ (d ω t i) (ξ i * bN ω t) (g ω t i)) μ) →
      expectedMultiIntervalWelfare μ T S K U P γ τ ρ d (fun ω t i ↦ ξ i * bN ω t) g ≤
        expectedMultiIntervalWelfare μ T S K U PStar γ τ ρ dStar
          (fun ω t i ↦ ξ i * bStar ω t) g :=
  ⟨hsoc_star,
    fun _ _ _ ↦ myopicBESSOutput_mem_Icc _ γ τ ρ hbMin hbMax _,
    fun _ _ ht ↦ isCostCausationConforming_genDnem (hreg _ ht) hτ0 hτ1 hρ0 hρ1 hγ0 (hγ _ ht)
      hbMin hbMax hξ.sum_eq_one,
    fun t ht i hi ↦ integrable_genDnemMemberReward μ (hreg t ht) hτ0 hτ1 hρ0 hρ1 hγ0 (hγ t ht)
      hbMin hbMax (ξ i) (hg_int t ht) hi,
    fun _ _ _ _ hd hbN hpn hint ↦
      expectedMultiIntervalWelfare_le_relaxedGenDnem_of_integrable μ T hreg hτ0 hτ1 hρ0 hρ1 hγ0
        hγ hbMin hbMax hξ hg_int hd hbN hpn hint⟩

end BochnerIntegrability

end Papers.arxiv_2306_13677

end
