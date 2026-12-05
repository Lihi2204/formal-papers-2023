module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Dynamic Net
   Metering for Energy Communities", arXiv:2306.13677 (v1), https://arxiv.org/abs/2306.13677v1,
   DOI: https://doi.org/10.1109/TEMPR.2024.3354162. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Bilevel.Classical
public import Papers.arxiv_2306_13677.IndividualRationality

/-!
# Centralized Welfare Maximization and Stackelberg Equilibrium Optimality

This module formalizes Appendix C Lemma 2 and Section IV-C
Theorem 1 (`\label{thm:Equilibrium}`, and its proof in
`AppProofs/Equilibrium_proof.tex`) of Ahmed S. Alahmed and Lang Tong, *Dynamic Net Metering for
Energy Communities* (`arXiv:2306.13677v1`), under standard Lean axioms:

1. **Appendix C Lemma 2 (`AppProofs/MktEff_Proof.tex`)**: the three-zone maximum centralized
   community welfare `centralizedMaxWelfare` (`W^\sharp(g_{\mathcal{N}})`), agreement of the D-NEM
   centralized and decentralized welfare with `W^\sharp(g_{\mathcal{N}})`, expected identity
   `expectedCentralizedWelfare_dnem_eq_integral_centralizedMaxWelfare`, and pointwise optimality
   `centralizedWelfareObjective_le_dnemOptimalDemand` /
   `centralizedWelfareObjective_le_centralizedMaxWelfare` over all feasible profiles.
2. **Section IV-C Theorem 1 (`DNEM1_v2.tex`; `AppProofs/Equilibrium_proof.tex`)**:
   - Pointwise Stackelberg equilibrium `isStackelbergEquilibrium_dnem`, `costCausationSet`-scoped
     upper-level optimality (`DECWel_v2.tex` line 37), reaction-policy form
     `isStackelbergStrategy_dnem`, canonical `Optimization.Bilevel.BilevelProgram` bridge
     (`communityBilevelProgram` optimistic & pessimistic optimality), and complete Theorem 1 package
     `thm_stackelberg_equilibrium_and_welfare_optimality`.
   - Finite-measure Bochner integrability `integrable_centralizedWelfareObjective_dnem`,
     expectation optimality `expectedCentralizedWelfare_le_dnem_of_integrable`, expected Stackelberg
     equilibrium `isExpectedStackelbergEquilibrium_dnem`, and stochastic Theorem 1 package
     `thm_expected_stackelberg_equilibrium_and_welfare_optimality` without an unproved `hint_star`
     premise.
3. **Source Erratum (`AppProofs/MktEff_Proof.tex` line 25)**: Case-1 disproof
   `exists_sum_sub_coalitionGen_ne_coalitionNetConsumption` of the typographical `- g_{\mathcal{N}}`
   term written inside the member sum `\sum_{i \in \mathcal{N}} \pi^*(d_i^* - g_{\mathcal{N}})`.

## Main declarations

* `Papers.arxiv_2306_13677.centralizedMaxWelfare`,
  `Papers.arxiv_2306_13677.communitySocialWelfare_dnem_eq_centralizedMaxWelfare`,
  `Papers.arxiv_2306_13677.expectedCentralizedWelfare_dnem_eq_integral_centralizedMaxWelfare`,
  `Papers.arxiv_2306_13677.centralizedWelfareObjective_le_dnemOptimalDemand`,
  `Papers.arxiv_2306_13677.centralizedWelfareObjective_le_centralizedMaxWelfare`
* `Papers.arxiv_2306_13677.integrable_centralizedWelfareObjective_dnem`,
  `Papers.arxiv_2306_13677.expectedCentralizedWelfare_le_dnem`,
  `Papers.arxiv_2306_13677.expectedCentralizedWelfare_le_dnem_of_integrable`,
  `Papers.arxiv_2306_13677.isStackelbergEquilibrium_dnem`,
  `Papers.arxiv_2306_13677.isStackelbergStrategy_dnem`,
  `Papers.arxiv_2306_13677.isExpectedStackelbergEquilibrium_dnem`,
  `Papers.arxiv_2306_13677.thm_stackelberg_equilibrium_and_welfare_optimality`,
  `Papers.arxiv_2306_13677.thm_expected_stackelberg_equilibrium_and_welfare_optimality`
* `Papers.arxiv_2306_13677.communityBilevelProgram`,
  `Papers.arxiv_2306_13677.isOptimisticOptimum_communityBilevelProgram_dnem`,
  `Papers.arxiv_2306_13677.isPessimisticOptimum_communityBilevelProgram_dnem`
* `Papers.arxiv_2306_13677.exists_sum_sub_coalitionGen_ne_coalitionNetConsumption`

## Source correspondence

* Appendix C Lemma 2 (`AppProofs/MktEff_Proof.tex`):
  `centralizedMaxWelfare`, `centralizedWelfareObjective_dnemOptimalDemand_eq_centralizedMaxWelfare`,
  `expectedCentralizedWelfare_dnem_eq_integral_centralizedMaxWelfare`,
  `centralizedWelfareObjective_le_centralizedMaxWelfare`.
* Section III & IV-C Theorem 1 (`DECWel_v2.tex` line 37; `DNEM1_v2.tex`;
  `AppProofs/Equilibrium_proof.tex`):
  `isStackelbergEquilibrium_dnem`, `isStackelbergStrategy_dnem`, `communityBilevelProgram`,
  `isExpectedStackelbergEquilibrium_dnem`,
  `thm_stackelberg_equilibrium_and_welfare_optimality`,
  `thm_expected_stackelberg_equilibrium_and_welfare_optimality`.

## Formalization Notes

* `AppProofs/MktEff_Proof.tex` line 25 (`arXiv:2306.13677v1`): writes
  `\sum_{i \in \mathcal{N}} \pi^*(d_i^* - g_{\mathcal{N}})` instead of `\sum_{i \in \mathcal{N}}
  \pi^*(d_i^* - g_i)`; refuted in `exists_sum_sub_coalitionGen_ne_coalitionNetConsumption` and
  proved in repaired `- g_i` form (`isProfitNeutral_dnemPayment` / `Equilibrium`).
-/

public section

namespace Papers.arxiv_2306_13677

open MeasureTheory

variable {ι κ Ω : Type*}

/-! ### Appendix C Lemma 2: Centralized community welfare maximization -/

/-- Three-zone closed-form maximum centralized community welfare `W^\sharp(g_S)`. -/
noncomputable def centralizedMaxWelfare (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (gS : ℝ) : ℝ :=
  if gS < coalitionThreshold S K dMin dMax f πPlus then
    (∑ i ∈ S, memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i)) -
      πPlus * (coalitionThreshold S K dMin dMax f πPlus - gS)
  else if gS ≤ coalitionThreshold S K dMin dMax f πMinus then
    ∑ i ∈ S, memberUtility K (U i)
      (priceResponsiveDemand dMin dMax f (netZeroPrice S K πPlus πMinus dMin dMax f gS) i)
  else
    (∑ i ∈ S, memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i)) -
      πMinus * (coalitionThreshold S K dMin dMax f πMinus - gS)

theorem centralizedMaxWelfare_def (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    centralizedMaxWelfare S K πPlus πMinus dMin dMax U f gS =
      if gS < coalitionThreshold S K dMin dMax f πPlus then
        (∑ i ∈ S, memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i)) -
          πPlus * (coalitionThreshold S K dMin dMax f πPlus - gS)
      else if gS ≤ coalitionThreshold S K dMin dMax f πMinus then
        ∑ i ∈ S, memberUtility K (U i)
          (priceResponsiveDemand dMin dMax f (netZeroPrice S K πPlus πMinus dMin dMax f gS) i)
      else
        (∑ i ∈ S, memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i)) -
          πMinus * (coalitionThreshold S K dMin dMax f πMinus - gS) := by rfl

/-- Evaluating `centralizedWelfareObjective` at `dnemOptimalDemand` yields the closed-form
three-zone welfare `centralizedMaxWelfare` (`W^\sharp(g_S)`). -/
theorem centralizedWelfareObjective_dnemOptimalDemand_eq_centralizedMaxWelfare {S : Finset ι}
    {K : Finset κ} {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ}
    {U f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) (g : ι → ℝ) :
    centralizedWelfareObjective S K U πPlus πMinus
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g =
      centralizedMaxWelfare S K πPlus πMinus dMin dMax U f (coalitionGeneration S g) := by
  rw [centralizedWelfareObjective_def, centralizedMaxWelfare_def]
  have hutil : ∀ y : ℝ,
      (∑ i ∈ S, memberUtility K (U i)
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g) i)) =
      ∑ i ∈ S, memberUtility K (U i)
        (priceResponsiveDemand dMin dMax f
          (dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) i) := fun _ ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [dnemOptimalDemand_eq_priceResponsiveDemand]
  rw [hutil 0]
  split_ifs with hlt hle
  · have hpos := coalitionNetConsumption_dnemOptimalDemand_pos_of_lt πMinus hlt
    rw [dnemPrice_of_lt hlt, nemPayment_of_nonneg πPlus πMinus hpos.le,
      coalitionNetConsumption_dnemOptimalDemand_of_lt πMinus hlt]
  · have hmem : coalitionGeneration S g ∈
        Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
          (coalitionThreshold S K dMin dMax f πMinus) := ⟨not_lt.mp hlt, hle⟩
    rw [dnemPrice_of_mem_Icc hmem,
      coalitionNetConsumption_dnemOptimalDemand_of_mem_Icc hπ hf_cont hmem,
      nemPayment_zero, sub_zero]
  · have hthresh := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hπ hf_anti
    have hgt : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g := not_le.mp hle
    have hneg := coalitionNetConsumption_dnemOptimalDemand_neg_of_gt hthresh hgt
    rw [dnemPrice_of_gt hthresh hgt, nemPayment_of_neg πPlus πMinus hneg,
      coalitionNetConsumption_dnemOptimalDemand_of_gt hthresh hgt]

/-- Decentralized community social welfare `W^{\chi^*, \psi^*}` under D-NEM equals the closed-form
centralized maximum welfare `W^\sharp(g_S)`. -/
theorem communitySocialWelfare_dnem_eq_centralizedMaxWelfare {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) (g : ι → ℝ) :
    communitySocialWelfare S K U
        (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g =
      centralizedMaxWelfare S K πPlus πMinus dMin dMax U f (coalitionGeneration S g) := by
  have hpn := isProfitNeutral_dnemPayment (dMin := dMin) (dMax := dMax) hπ hf_cont hf_anti g
  have hfun : (fun i ↦ memberNetConsumption K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g) i) (g i)) =
      (fun i ↦ dnemOptimalNetConsumption S K πPlus πMinus dMin dMax f g i) :=
    funext fun i ↦ (dnemOptimalNetConsumption_def S K πPlus πMinus dMin dMax f g i).symm
  rw [communitySocialWelfare_eq_centralizedWelfareObjective S K U πPlus πMinus _ _ g
    (by rwa [hfun]),
    centralizedWelfareObjective_dnemOptimalDemand_eq_centralizedMaxWelfare hπ hf_cont hf_anti g]

/-- Expected centralized welfare under `dnemOptimalDemand` equals `\mathbb{E}[W^\sharp(g_S)]`. -/
theorem expectedCentralizedWelfare_dnem_eq_integral_centralizedMaxWelfare [MeasurableSpace Ω]
    (μ : Measure Ω) {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus)
    {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (g : Ω → ι → ℝ) :
    expectedCentralizedWelfare μ S K U πPlus πMinus
        (fun ω ↦ dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω))) g =
      ∫ ω, centralizedMaxWelfare S K πPlus πMinus dMin dMax U f
        (coalitionGeneration S (g ω)) ∂μ := by
  rw [expectedCentralizedWelfare_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    centralizedWelfareObjective_dnemOptimalDemand_eq_centralizedMaxWelfare hπ hf_cont hf_anti (g ω))

/-- For any feasible consumption profile `d` (`IsFeasibleProfile S K dMin dMax d`), the centralized
welfare objective at `d` is at most the centralized welfare objective achieved by
`dnemOptimalDemand`. -/
theorem centralizedWelfareObjective_le_dnemOptimalDemand {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ)
    {d : ι → κ → ℝ} (hfeas : IsFeasibleProfile S K dMin dMax d) :
    centralizedWelfareObjective S K U πPlus πMinus d g ≤
      centralizedWelfareObjective S K U πPlus πMinus
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g := by
  let gS := coalitionGeneration S g
  let πStar := dnemPrice S K πPlus πMinus dMin dMax f gS
  let dStar := dnemOptimalDemand S K πPlus πMinus dMin dMax f gS
  have hπStar : πStar ∈ Set.Icc πMinus πPlus :=
    dnemPrice_mem_Icc S K hreg.piMin_le_piMax dMin dMax f gS
  have hpn := isProfitNeutral_dnemPayment (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) g
  rw [isProfitNeutral_iff, sum_dnemPayment] at hpn
  have hsum_z : (∑ i ∈ S, dnemOptimalNetConsumption S K πPlus πMinus dMin dMax f g i) =
      coalitionNetConsumption S K dStar g := by
    rw [coalitionNetConsumption_def]
    exact Finset.sum_congr rfl fun i _ ↦
      dnemOptimalNetConsumption_def S K πPlus πMinus dMin dMax f g i
  rw [hsum_z] at hpn
  have hnem_le : πStar * coalitionNetConsumption S K d g ≤
      nemPayment πPlus πMinus (coalitionNetConsumption S K d g) :=
    mul_le_nemPayment hπStar (coalitionNetConsumption S K d g)
  have hmember_le : ∑ i ∈ S,
      (memberUtility K (U i) (d i) - πStar * memberNetConsumption K (d i) (g i)) ≤
      ∑ i ∈ S,
        (memberUtility K (U i) (dStar i) - πStar * memberNetConsumption K (dStar i) (g i)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hopt := isOptimalMemberBundle_dnemOptimalDemand hreg hi gS (g i)
    rw [isOptimalMemberBundle_iff] at hopt
    have h := hopt.2 (d i) (mem_feasibleBundles_iff.mpr (isFeasibleProfile_iff.mp hfeas i hi))
    simpa only [memberSurplus_def, dnemPayment_def] using h
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← coalitionNetConsumption_def] at hmember_le
  rw [centralizedWelfareObjective_def, centralizedWelfareObjective_def, ← hpn]
  linarith

/-- Centralized community welfare maximization: for any feasible consumption profile `d`,
`centralizedWelfareObjective` is bounded above by `centralizedMaxWelfare` (`W^\sharp(g_S)`). -/
theorem centralizedWelfareObjective_le_centralizedMaxWelfare {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ)
    {d : ι → κ → ℝ} (hfeas : IsFeasibleProfile S K dMin dMax d) :
    centralizedWelfareObjective S K U πPlus πMinus d g ≤
      centralizedMaxWelfare S K πPlus πMinus dMin dMax U f (coalitionGeneration S g) := by
  rw [← centralizedWelfareObjective_dnemOptimalDemand_eq_centralizedMaxWelfare hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) g]
  exact centralizedWelfareObjective_le_dnemOptimalDemand hreg g hfeas

/-! ### Section IV-C Theorem 1: Pointwise and stochastic Stackelberg equilibrium -/

/-- Pointwise Stackelberg equilibrium under D-NEM: the D-NEM payment rule `\bm{P}^{\chi^*}` and
optimal member response `dnemOptimalDemand` form a Stackelberg equilibrium of the bi-level
community welfare maximization problem. -/
theorem isStackelbergEquilibrium_dnem {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    IsStackelbergEquilibrium S K dMin dMax U πPlus πMinus
      (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g := by
  rw [isStackelbergEquilibrium_iff]
  refine ⟨fun i hi ↦ isOptimalMemberBundle_dnemOptimalDemand hreg hi (coalitionGeneration S g)
    (g i), fun P d hfeas hpn ↦ ?_⟩
  have hpn_star :=
    (isCostCausationConforming_iff.mp (isCostCausationConforming_dnemPayment hreg g)).2.2.2
  rw [communitySocialWelfare_eq_centralizedWelfareObjective S K U πPlus πMinus P d g hpn,
    communitySocialWelfare_eq_centralizedWelfareObjective S K U πPlus πMinus _ _ g hpn_star]
  exact centralizedWelfareObjective_le_dnemOptimalDemand hreg g hfeas

/-- Reaction-policy form of the Stackelberg equilibrium: (a) for every linear community price
`y \in [\pi^-, \pi^+]`, `priceResponsiveDemand dMin dMax f y` maximizes every member's surplus; and
(b) for every follower reaction map `\psi` producing feasible profiles and every operator pricing
rule `P` that is cost-causation conforming (or merely profit-neutral) at `\psi(P)`, the pair
`(dnemPayment, priceResponsiveDemand (dnemPrice ...))` achieves at least the community social
welfare of `(P, \psi(P))`. -/
theorem isStackelbergStrategy_dnem {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    (∀ y ∈ Set.Icc πMinus πPlus, ∀ i ∈ S,
      IsOptimalMemberBundle K (dMin i) (dMax i) (U i) (fun z ↦ y * z) (g i)
        (priceResponsiveDemand dMin dMax f y i)) ∧
    ∀ (ψ : (ι → ℝ → ℝ) → ι → κ → ℝ) (P : ι → ℝ → ℝ),
      IsFeasibleProfile S K dMin dMax (ψ P) →
      IsProfitNeutral S πPlus πMinus P (fun i ↦ memberNetConsumption K (ψ P i) (g i)) →
      communitySocialWelfare S K U P (ψ P) g ≤
        communitySocialWelfare S K U
          (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
          (priceResponsiveDemand dMin dMax f
            (dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g))) g := by
  refine ⟨fun y hy i hi ↦
    isOptimalMemberBundle_priceResponsiveDemand (fun _ hk ↦ hreg.device hi hk) hy (g i),
    fun ψ P hfeas hpn ↦ ?_⟩
  rw [← dnemOptimalDemand_eq_priceResponsiveDemand]
  exact (isStackelbergEquilibrium_iff.mp (isStackelbergEquilibrium_dnem hreg g)).2 P (ψ P) hfeas hpn

/-- Under a finite measure `\mu` and `\mu`-integrable member renewable generations `g_i`
(`i \in S`), the D-NEM optimal centralized welfare objective `centralizedWelfareObjective` is
`\mu`-integrable. -/
theorem integrable_centralizedWelfareObjective_dnem [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    {g : Ω → ι → ℝ} (hg_int : ∀ i ∈ S, Integrable (fun ω ↦ g ω i) μ) :
    Integrable (fun ω ↦ centralizedWelfareObjective S K U πPlus πMinus
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω))) (g ω)) μ := by
  have hsum_int : Integrable
      (fun ω ↦ ∑ i ∈ S, dnemMemberSurplus S K πPlus πMinus dMin dMax U f (g ω) i) μ :=
    integrable_finsetSum S fun i hi ↦ integrable_dnemMemberSurplus μ hreg hg_int hi
  refine hsum_int.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpn := isProfitNeutral_dnemPayment (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) (g ω)
  dsimp only
  rw [← communitySocialWelfare_eq_centralizedWelfareObjective S K U πPlus πMinus _ _ (g ω)
    (by simpa only [dnemOptimalNetConsumption_def] using hpn), communitySocialWelfare_def]
  exact Finset.sum_congr rfl fun i _ ↦ dnemMemberSurplus_def S K πPlus πMinus dMin dMax U f
    (g ω) i

/-- Stochastic centralized welfare optimality: over any measure `\mu` on `\Omega`, for every
integrable feasible consumption policy `d : \Omega \to \iota \to \kappa \to \mathbb{R}`, the
expected centralized welfare is maximized by the statewise D-NEM optimal consumption policy. -/
theorem expectedCentralizedWelfare_le_dnem [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (g : Ω → ι → ℝ) {d : Ω → ι → κ → ℝ}
    (hfeas : ∀ ω, IsFeasibleProfile S K dMin dMax (d ω))
    (hint : Integrable (fun ω ↦ centralizedWelfareObjective S K U πPlus πMinus (d ω) (g ω)) μ)
    (hint_star : Integrable (fun ω ↦ centralizedWelfareObjective S K U πPlus πMinus
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω))) (g ω)) μ) :
    expectedCentralizedWelfare μ S K U πPlus πMinus d g ≤
      expectedCentralizedWelfare μ S K U πPlus πMinus
        (fun ω ↦ dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)))
        g := by
  rw [expectedCentralizedWelfare_def, expectedCentralizedWelfare_def]
  exact integral_mono hint hint_star fun ω ↦
    centralizedWelfareObjective_le_dnemOptimalDemand hreg (g ω) (hfeas ω)

/-- Stochastic centralized welfare optimality without an explicit `hint_star` premise: under
`[IsFiniteMeasure \mu]` and `\mu`-integrable member generations `g_i`, the D-NEM objective is
automatically `\mu`-integrable and dominates every integrable feasible policy `d`. -/
theorem expectedCentralizedWelfare_le_dnem_of_integrable [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    {g : Ω → ι → ℝ} (hg_int : ∀ i ∈ S, Integrable (fun ω ↦ g ω i) μ)
    {d : Ω → ι → κ → ℝ} (hfeas : ∀ ω, IsFeasibleProfile S K dMin dMax (d ω))
    (hint : Integrable (fun ω ↦ centralizedWelfareObjective S K U πPlus πMinus (d ω) (g ω)) μ) :
    expectedCentralizedWelfare μ S K U πPlus πMinus d g ≤
      expectedCentralizedWelfare μ S K U πPlus πMinus
        (fun ω ↦ dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)))
        g :=
  expectedCentralizedWelfare_le_dnem μ hreg g hfeas hint
    (integrable_centralizedWelfareObjective_dnem μ hreg hg_int)

/-- Stochastic Stackelberg equilibrium under D-NEM: over any finite measure `\mu` with
`\mu`-integrable member renewable generations `g_i` (`i \in S`), D-NEM achieves an expected
Stackelberg equilibrium. -/
theorem isExpectedStackelbergEquilibrium_dnem [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    {g : Ω → ι → ℝ} (hg_int : ∀ i ∈ S, Integrable (fun ω ↦ g ω i) μ) :
    IsExpectedStackelbergEquilibrium μ S K dMin dMax U πPlus πMinus
      (fun ω _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)))
      (fun ω ↦ dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)))
      g := by
  rw [isExpectedStackelbergEquilibrium_iff]
  have hint_star : ∀ i ∈ S, Integrable (fun ω ↦ memberSurplus K (U i)
      (dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)))
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)) i)
      (g ω i)) μ := by
    intro i hi
    simpa only [dnemMemberSurplus_def] using integrable_dnemMemberSurplus μ hreg hg_int hi
  refine ⟨fun ω i hi ↦ isOptimalMemberBundle_dnemOptimalDemand hreg hi
      (coalitionGeneration S (g ω)) (g ω i),
    hint_star, fun P d hfeas hpn hint ↦ ?_⟩
  have hpn_star : ∀ ω, IsProfitNeutral S πPlus πMinus
      (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)))
      (fun i ↦ memberNetConsumption K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)) i)
        (g ω i)) :=
    fun ω ↦ (isCostCausationConforming_iff.mp
      (isCostCausationConforming_dnemPayment hreg (g ω))).2.2.2
  rw [expectedCommunityWelfare_eq_expectedCentralizedWelfare μ S K U πPlus πMinus P d g hint hpn,
    expectedCommunityWelfare_eq_expectedCentralizedWelfare μ S K U πPlus πMinus _ _ g
      hint_star hpn_star]
  have hint_cent : Integrable
      (fun ω ↦ centralizedWelfareObjective S K U πPlus πMinus (d ω) (g ω)) μ :=
    (integrable_finsetSum S hint).congr (Filter.Eventually.of_forall fun ω ↦
      (communitySocialWelfare_def S K U (P ω) (d ω) (g ω)).symm.trans
        (communitySocialWelfare_eq_centralizedWelfareObjective S K U πPlus πMinus
          (P ω) (d ω) (g ω) (hpn ω)))
  exact expectedCentralizedWelfare_le_dnem_of_integrable μ hreg hg_int hfeas hint_cent

/-- Upper-level welfare optimality over `costCausationSet` (`DECWel_v2.tex` line 37): every
cost-causation conforming payment rule `P \in \mathcal{A}` at any feasible profile `d` yields at
most the community social welfare of D-NEM. -/
theorem communitySocialWelfare_le_dnem_of_mem_costCausationSet {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ)
    {P : ι → ℝ → ℝ} {d : ι → κ → ℝ} (hfeas : IsFeasibleProfile S K dMin dMax d)
    (hcc : P ∈ costCausationSet S K dMin dMax U πPlus πMinus d g) :
    communitySocialWelfare S K U P d g ≤
      communitySocialWelfare S K U
        (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g :=
  (isStackelbergEquilibrium_iff.mp (isStackelbergEquilibrium_dnem hreg g)).2 P d hfeas
    (isCostCausationConforming_iff.mp (mem_costCausationSet_iff.mp hcc)).2.2.2

/-- Stochastic upper-level welfare optimality over `costCausationSet` (`DECWel_v2.tex` line 37)
for finite measures with integrable member generations. -/
theorem expectedCommunityWelfare_le_dnem_of_mem_costCausationSet [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    {g : Ω → ι → ℝ} (hg_int : ∀ i ∈ S, Integrable (fun ω ↦ g ω i) μ)
    {P : Ω → ι → ℝ → ℝ} {d : Ω → ι → κ → ℝ}
    (hfeas : ∀ ω, IsFeasibleProfile S K dMin dMax (d ω))
    (hcc : ∀ ω, P ω ∈ costCausationSet S K dMin dMax U πPlus πMinus (d ω) (g ω))
    (hint : ∀ i ∈ S, Integrable (fun ω ↦ memberSurplus K (U i) (P ω i) (d ω i) (g ω i)) μ) :
    expectedCommunityWelfare μ S K U P d g ≤
      expectedCommunityWelfare μ S K U
        (fun ω _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)))
        (fun ω ↦ dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)))
        g :=
  (isExpectedStackelbergEquilibrium_iff.mp
    (isExpectedStackelbergEquilibrium_dnem μ hreg hg_int)).2.2 P d hfeas
      (fun ω ↦ (isCostCausationConforming_iff.mp (mem_costCausationSet_iff.mp (hcc ω))).2.2.2)
      hint

/-- Pointwise bi-level equilibrium and centralized welfare optimality of D-NEM: under a concave
continuously differentiable energy community `S`,
1. `(dnemPayment, dnemOptimalDemand)` is a Stackelberg equilibrium of the bi-level optimization;
2. `dnemPayment` conforms with the cost-causation principle (`\bm{P}^{\chi^*} \in \mathcal{A}`);
3. decentralized community welfare equals centralized maximum welfare `W^\sharp(g_S)` and maximizes
   `centralizedWelfareObjective` over all feasible consumption profiles; and
4. every member achieves at least its optimal standalone NEM X benchmark surplus. -/
theorem thm_stackelberg_equilibrium_and_welfare_optimality {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    let PStar : ι → ℝ → ℝ :=
      fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    let dStar : ι → κ → ℝ :=
      dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    IsStackelbergEquilibrium S K dMin dMax U πPlus πMinus PStar dStar g ∧
    PStar ∈ costCausationSet S K dMin dMax U πPlus πMinus dStar g ∧
    communitySocialWelfare S K U PStar dStar g =
      centralizedMaxWelfare S K πPlus πMinus dMin dMax U f (coalitionGeneration S g) ∧
    (∀ d, IsFeasibleProfile S K dMin dMax d →
      centralizedWelfareObjective S K U πPlus πMinus d g ≤
        communitySocialWelfare S K U PStar dStar g) ∧
    (∀ i ∈ S, standaloneOptimalSurplus K πPlus πMinus dMin dMax U f (g i) i ≤
      dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i) := by
  refine ⟨isStackelbergEquilibrium_dnem hreg g,
    mem_costCausationSet_dnemPayment hreg g,
    communitySocialWelfare_dnem_eq_centralizedMaxWelfare hreg.piMin_le_piMax
      (fun _ hi _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
      (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) g,
    fun d hfeas ↦ ?_,
    fun i hi ↦ standaloneOptimalSurplus_le_dnemMemberSurplus hreg hi g⟩
  rw [communitySocialWelfare_dnem_eq_centralizedMaxWelfare hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) g]
  exact centralizedWelfareObjective_le_centralizedMaxWelfare hreg g hfeas

/-- Stochastic expected Stackelberg equilibrium and centralized welfare optimality of D-NEM: over
any finite measure `\mu` on `\Omega` with `\mu`-integrable member renewable generations `g_i`,
1. `(dnemPayment, dnemOptimalDemand)` is an expected Stackelberg equilibrium;
2. `dnemPayment` conforms with the cost-causation principle (`\bm{P}^{\chi^*}(\omega) \in
   \mathcal{A}`) in every realization `\omega`;
3. `fun \omega ↦ centralizedWelfareObjective ... (dStar \omega) (g \omega)` is `\mu`-integrable;
   and
4. `dnemOptimalDemand` maximizes `expectedCentralizedWelfare` over all integrable feasible
   consumption policies. -/
theorem thm_expected_stackelberg_equilibrium_and_welfare_optimality [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    {g : Ω → ι → ℝ} (hg_int : ∀ i ∈ S, Integrable (fun ω ↦ g ω i) μ) :
    let PStar : Ω → ι → ℝ → ℝ :=
      fun ω _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω))
    let dStar : Ω → ι → κ → ℝ :=
      fun ω ↦ dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω))
    IsExpectedStackelbergEquilibrium μ S K dMin dMax U πPlus πMinus PStar dStar g ∧
    (∀ ω, PStar ω ∈ costCausationSet S K dMin dMax U πPlus πMinus (dStar ω) (g ω)) ∧
    Integrable (fun ω ↦ centralizedWelfareObjective S K U πPlus πMinus (dStar ω) (g ω)) μ ∧
    (∀ d : Ω → ι → κ → ℝ,
      (∀ ω, IsFeasibleProfile S K dMin dMax (d ω)) →
      Integrable (fun ω ↦ centralizedWelfareObjective S K U πPlus πMinus (d ω) (g ω)) μ →
      expectedCentralizedWelfare μ S K U πPlus πMinus d g ≤
        expectedCentralizedWelfare μ S K U πPlus πMinus dStar g) :=
  ⟨isExpectedStackelbergEquilibrium_dnem μ hreg hg_int,
    fun ω ↦ mem_costCausationSet_dnemPayment hreg (g ω),
    integrable_centralizedWelfareObjective_dnem μ hreg hg_int,
    fun _ hfeas hint ↦ expectedCentralizedWelfare_le_dnem_of_integrable μ hreg hg_int hfeas hint⟩

/-! ### Canonical `Optimization.Bilevel.BilevelProgram` bridge -/

section BilevelProgramBridge

open Optimization.Bilevel

/-- Canonical `Optimization.Bilevel.BilevelProgram` encoding the deterministic Stackelberg welfare
maximization problem (`DECWel_v2.tex` `\label{eq:UpperLevel}`–`\label{eq:LowerLevel}`) with
upper decision `P : \iota \to \mathbb{R} \to \mathbb{R}`, lower decision
`d : \iota \to \kappa \to \mathbb{R}`, and algebraic inequality constraints encoding
`costCausationSet` (Axioms 1–4) and device consumption boxes `[dMin, dMax]`. -/
noncomputable def communityBilevelProgram (S : Finset ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ) (g : ι → ℝ) :
    BilevelProgram (ι → ℝ → ℝ) (ι → κ → ℝ)
      (({i : ι // i ∈ S} × {j : ι // j ∈ S} × ℝ) ⊕
       ({i : ι // i ∈ S} × ℝ × NNReal) ⊕
       ({i : ι // i ∈ S} × Bool) ⊕
       ((i : {i : ι // i ∈ S}) × {d' : κ → ℝ // d' ∈ feasibleBundles K (dMin i.1) (dMax i.1)}) ⊕
       Bool)
      (({i : ι // i ∈ S} × {k : κ // k ∈ K}) ⊕
       ({i : ι // i ∈ S} × {k : κ // k ∈ K})) where
  upperObj P d := -communitySocialWelfare S K U P d g
  lowerObj P d := -communitySocialWelfare S K U P d g
  upperCon c P d := match c with
    | Sum.inl (i, j, z) => |P i.1 z - P j.1 z|
    | Sum.inr (Sum.inl (i, z, δ)) => P i.1 z - P i.1 (z + δ.1)
    | Sum.inr (Sum.inr (Sum.inl (i, b))) => if b then P i.1 0 else -(P i.1 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, d'⟩))) =>
        nemSurplus K (U i.1) πPlus πMinus d'.1 (g i.1) -
          memberSurplus K (U i.1) (P i.1) (d i.1) (g i.1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
        let lhs := ∑ i ∈ S, P i (memberNetConsumption K (d i) (g i))
        let rhs := nemPayment πPlus πMinus (∑ i ∈ S, memberNetConsumption K (d i) (g i))
        if b then lhs - rhs else rhs - lhs
  lowerCon c _ d := match c with
    | Sum.inl (i, k) => dMin i.1 k.1 - d i.1 k.1
    | Sum.inr (i, k) => d i.1 k.1 - dMax i.1 k.1

theorem mem_lowerFeasibleSet_communityBilevelProgram_iff {S : Finset ι} {K : Finset κ}
    {dMin dMax : ι → κ → ℝ} {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ} {g : ι → ℝ}
    {P : ι → ℝ → ℝ} {d : ι → κ → ℝ} :
    d ∈ (communityBilevelProgram S K dMin dMax U πPlus πMinus g).lowerFeasibleSet P ↔
      IsFeasibleProfile S K dMin dMax d := by
  rw [BilevelProgram.mem_lowerFeasibleSet_iff, isFeasibleProfile_iff]
  constructor
  · intro h i hi
    rw [isFeasibleBundle_iff]
    intro k hk
    have h1 := h (Sum.inl (⟨i, hi⟩, ⟨k, hk⟩))
    have h2 := h (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩))
    dsimp only [communityBilevelProgram] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro h c
    rcases c with ⟨i, k⟩ | ⟨i, k⟩
    · have hk := isFeasibleBundle_iff.mp (h i.1 i.2) k.1 k.2
      dsimp only [communityBilevelProgram]; linarith [hk.1]
    · have hk := isFeasibleBundle_iff.mp (h i.1 i.2) k.1 k.2
      dsimp only [communityBilevelProgram]; linarith [hk.2]

theorem mem_constraintSet_communityBilevelProgram_iff {S : Finset ι} {K : Finset κ}
    {dMin dMax : ι → κ → ℝ} {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ} {g : ι → ℝ}
    {P : ι → ℝ → ℝ} {d : ι → κ → ℝ} :
    (P, d) ∈ (communityBilevelProgram S K dMin dMax U πPlus πMinus g).constraintSet ↔
      P ∈ costCausationSet S K dMin dMax U πPlus πMinus d g ∧
        IsFeasibleProfile S K dMin dMax d := by
  rw [BilevelProgram.mem_constraintSet_iff, ← BilevelProgram.mem_lowerFeasibleSet_iff,
    mem_lowerFeasibleSet_communityBilevelProgram_iff, mem_costCausationSet_iff,
    isCostCausationConforming_iff, isUniformPayment_iff, isMonotoneCostCausation_iff,
    isIndividuallyRational_iff, isProfitNeutral_iff]
  refine and_congr_left' ⟨fun hu ↦ ?_, fun hcc p ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi j hj z₁ z₂ hz
      subst hz
      have h1 := hu (Sum.inl (⟨i, hi⟩, ⟨j, hj⟩, z₁))
      dsimp only [communityBilevelProgram] at h1
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    · intro i hi
      refine ⟨fun x y hxy ↦ ?_, ?_⟩
      · have h1 := hu (Sum.inr (Sum.inl (⟨i, hi⟩, x, ⟨y - x, sub_nonneg.mpr hxy⟩)))
        dsimp only [communityBilevelProgram] at h1
        have hxy' : x + (y - x) = y := by ring
        rw [hxy'] at h1
        linarith
      · have ht := hu (Sum.inr (Sum.inr (Sum.inl (⟨i, hi⟩, true))))
        have hf := hu (Sum.inr (Sum.inr (Sum.inl (⟨i, hi⟩, false))))
        dsimp only [communityBilevelProgram] at ht hf
        simp only [↓reduceIte] at ht
        simp only [Bool.false_eq_true, ↓reduceIte] at hf
        linarith
    · intro i hi d' hd'
      have h1 := hu (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨i, hi⟩, ⟨d', hd'⟩⟩))))
      dsimp only [communityBilevelProgram] at h1
      linarith
    · have ht := hu (Sum.inr (Sum.inr (Sum.inr (Sum.inr true))))
      have hf := hu (Sum.inr (Sum.inr (Sum.inr (Sum.inr false))))
      dsimp only [communityBilevelProgram] at ht hf
      simp only [↓reduceIte] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at hf
      linarith
  · rcases hcc with ⟨hunif, hmono, hir, hpn⟩
    rcases p with ⟨i, j, z⟩ | ⟨i, z, δ⟩ | ⟨i, b⟩ | ⟨i, d'⟩ | b
    · dsimp only [communityBilevelProgram]
      rw [hunif i.1 i.2 j.1 j.2 z z rfl, sub_self, abs_zero]
    · dsimp only [communityBilevelProgram]
      have hz : z ≤ z + δ.1 := le_add_of_nonneg_right δ.2
      linarith [(hmono i.1 i.2).1 hz]
    · dsimp only [communityBilevelProgram]
      cases b <;> simp [(hmono i.1 i.2).2]
    · dsimp only [communityBilevelProgram]
      linarith [hir i.1 i.2 d'.1 d'.2]
    · dsimp only [communityBilevelProgram]
      cases b <;> simp [hpn]

theorem mem_reactionSet_communityBilevelProgram_iff {S : Finset ι} {K : Finset κ}
    {dMin dMax : ι → κ → ℝ} {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ} {g : ι → ℝ}
    {P : ι → ℝ → ℝ} {d : ι → κ → ℝ} :
    d ∈ (communityBilevelProgram S K dMin dMax U πPlus πMinus g).reactionSet P ↔
      ∀ i ∈ S, IsOptimalMemberBundle K (dMin i) (dMax i) (U i) (P i) (g i) (d i) := by
  classical
  rw [BilevelProgram.mem_reactionSet_iff, mem_lowerFeasibleSet_communityBilevelProgram_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩ i hi
    rw [isOptimalMemberBundle_iff]
    refine ⟨isFeasibleProfile_iff.mp hfeas i hi, fun d' hd' ↦ ?_⟩
    let dAlt : ι → κ → ℝ := Function.update d i d'
    have hfeas_alt : dAlt ∈
        (communityBilevelProgram S K dMin dMax U πPlus πMinus g).lowerFeasibleSet P := by
      rw [mem_lowerFeasibleSet_communityBilevelProgram_iff, isFeasibleProfile_iff]
      intro j hj
      by_cases hji : j = i
      · subst hji; simpa [dAlt] using mem_feasibleBundles_iff.mp hd'
      · simpa [dAlt, hji] using isFeasibleProfile_iff.mp hfeas j hj
    have hle := hmin dAlt hfeas_alt
    dsimp only [communityBilevelProgram] at hle
    have hsum : communitySocialWelfare S K U P dAlt g ≤ communitySocialWelfare S K U P d g := by
      linarith
    rw [communitySocialWelfare_def, communitySocialWelfare_def,
      ← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase S _ hi] at hsum
    have herase : ∑ j ∈ S.erase i, memberSurplus K (U j) (P j) (dAlt j) (g j) =
        ∑ j ∈ S.erase i, memberSurplus K (U j) (P j) (d j) (g j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [dAlt, hne]
    rw [herase] at hsum
    simpa [dAlt] using hsum
  · intro hopt
    refine ⟨isFeasibleProfile_iff.mpr fun i hi ↦ (isOptimalMemberBundle_iff.mp (hopt i hi)).1,
      fun d' hd' ↦ ?_⟩
    rw [mem_lowerFeasibleSet_communityBilevelProgram_iff] at hd'
    dsimp only [communityBilevelProgram]
    have hsum : communitySocialWelfare S K U P d' g ≤ communitySocialWelfare S K U P d g := by
      rw [communitySocialWelfare_def, communitySocialWelfare_def]
      exact Finset.sum_le_sum fun i hi ↦ (isOptimalMemberBundle_iff.mp (hopt i hi)).2 (d' i)
        (mem_feasibleBundles_iff.mpr (isFeasibleProfile_iff.mp hd' i hi))
    linarith

/-- D-NEM achieves optimistic bilevel optimality in `communityBilevelProgram`. -/
theorem isOptimisticOptimum_communityBilevelProgram_dnem {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    let PStar : ι → ℝ → ℝ :=
      fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    let dStar : ι → κ → ℝ :=
      dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    (communityBilevelProgram S K dMin dMax U πPlus πMinus g).IsOptimisticOptimum
      (PStar, dStar) := by
  intro PStar dStar
  have heq := isStackelbergEquilibrium_dnem hreg g
  rw [isStackelbergEquilibrium_iff] at heq
  rw [BilevelProgram.isOptimisticOptimum_iff, BilevelProgram.mem_inducibleRegion_iff,
    mem_constraintSet_communityBilevelProgram_iff, mem_reactionSet_communityBilevelProgram_iff]
  refine ⟨⟨⟨mem_costCausationSet_dnemPayment hreg g,
      isFeasibleProfile_dnemOptimalDemand hreg (coalitionGeneration S g)⟩, heq.1⟩, fun w hw ↦ ?_⟩
  rw [BilevelProgram.mem_inducibleRegion_iff, mem_constraintSet_communityBilevelProgram_iff] at hw
  dsimp only [communityBilevelProgram]
  linarith [heq.2 w.1 w.2 hw.1.2
    (isCostCausationConforming_iff.mp (mem_costCausationSet_iff.mp hw.1.1)).2.2.2]

/-- Because both levels evaluate `-communitySocialWelfare`, D-NEM also achieves pessimistic
bilevel optimality in `communityBilevelProgram`. -/
theorem isPessimisticOptimum_communityBilevelProgram_dnem {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    let PStar : ι → ℝ → ℝ :=
      fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    let dStar : ι → κ → ℝ :=
      dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    (communityBilevelProgram S K dMin dMax U πPlus πMinus g).IsPessimisticOptimum
      (PStar, dStar) := by
  intro PStar dStar
  have hopt := isOptimisticOptimum_communityBilevelProgram_dnem hreg g
  rw [BilevelProgram.isOptimisticOptimum_iff] at hopt
  have hpess : ∀ z ∈ (communityBilevelProgram S K dMin dMax U πPlus πMinus g).inducibleRegion,
      z ∈ (communityBilevelProgram S K dMin dMax U πPlus πMinus g).pessimisticSet := by
    intro z hz
    rw [BilevelProgram.mem_inducibleRegion_iff] at hz
    rw [BilevelProgram.mem_pessimisticSet_iff, BilevelProgram.mem_pessimisticChoice_iff]
    refine ⟨hz.1, hz.2, fun d' hd' ↦ ?_⟩
    have hz2 := hz.2
    rw [BilevelProgram.mem_reactionSet_iff] at hz2 hd'
    have hz1 := hz2.2 d' hd'.1
    have hd1 := hd'.2 z.2 hz2.1
    dsimp only [communityBilevelProgram] at hz1 hd1 ⊢
    linarith
  rw [BilevelProgram.isPessimisticOptimum_iff]
  refine ⟨hpess (PStar, dStar) hopt.1, fun w hw ↦ hopt.2 w ?_⟩
  rw [BilevelProgram.mem_pessimisticSet_iff, BilevelProgram.mem_pessimisticChoice_iff] at hw
  rw [BilevelProgram.mem_inducibleRegion_iff]
  exact ⟨hw.1, hw.2.1⟩

end BilevelProgramBridge

/-! ### Source erratum disproof (`AppProofs/MktEff_Proof.tex` line 25) -/

section SourceErrata

/-- Expanding `\sum_{i \in S} (d_i - g_S)` yields `d_S - |S| g_S` rather than
`z_S = d_S - g_S`. -/
theorem sum_sub_coalitionGen_eq (S : Finset ι) (K : Finset κ) (d : ι → κ → ℝ) (g : ι → ℝ) :
    ∑ i ∈ S, (memberConsumption K (d i) - coalitionGeneration S g) =
      coalitionConsumption S K d - (S.card : ℝ) * coalitionGeneration S g := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← coalitionConsumption_def]

/-- Case-1 disproof of the typographical `- g_{\mathcal{N}}` inside `\sum_{i \in \mathcal{N}}`
in `AppProofs/MktEff_Proof.tex` line 25: whenever `|S| \ge 2` and `g_S \ne 0`, replacing `- g_i`
by `- g_S` fails to equal `z_S` (and fails for `\pi \cdot` whenever `\pi \ne 0`). -/
theorem exists_sum_sub_coalitionGen_ne_coalitionNetConsumption {S : Finset ι} (K : Finset κ)
    (d : ι → κ → ℝ) {g : ι → ℝ} (hcard : 2 ≤ S.card) (hg : coalitionGeneration S g ≠ 0)
    {π : ℝ} (hπ : π ≠ 0) :
    (∑ i ∈ S, (memberConsumption K (d i) - coalitionGeneration S g) ≠
      coalitionNetConsumption S K d g) ∧
    (∑ i ∈ S, π * (memberConsumption K (d i) - coalitionGeneration S g) ≠
      π * coalitionNetConsumption S K d g) := by
  have h1 : (S.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ S.card := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hne : ∑ i ∈ S, (memberConsumption K (d i) - coalitionGeneration S g) ≠
      coalitionNetConsumption S K d g := by
    rw [sum_sub_coalitionGen_eq, coalitionNetConsumption_eq_sub]
    intro heq
    have hmul : ((S.card : ℝ) - 1) * coalitionGeneration S g = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact h1 h
    · exact hg h
  refine ⟨hne, fun heq ↦ hne ?_⟩
  rw [← Finset.mul_sum] at heq
  exact mul_left_cancel₀ hπ heq

end SourceErrata

end Papers.arxiv_2306_13677

end
