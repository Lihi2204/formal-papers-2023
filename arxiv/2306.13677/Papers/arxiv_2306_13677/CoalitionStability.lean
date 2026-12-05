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

public import PaperLib.Optimization.GameTheory.Cooperative
public import PaperLib.Optimization.GameTheory.CooperativeCore
public import Papers.arxiv_2306_13677.PricingPolicy

/-!
# Group Rationality and Coalitional Stability Under Dynamic Net Metering

This module formalizes Section IV-D Theorem 2 (`\label{thm:GroupRationality}`,
and `DNEM1_v2.tex` line 124 core allocation statement) and its complete nine-case proof in
Appendix C (`AppProofs/GrpRationality_Proof.tex`) of Ahmed S. Alahmed and Lang Tong,
*Dynamic Net Metering for Energy Communities* (`arXiv:2306.13677v1`), under standard Lean axioms:

1. **Coalition Surplus Gain and Master Lower Bound (`coalitionSurplusGain`,
   `coalitionSurplusGain_ge`)**: for any sub-coalition `\mathcal{H} \subseteq \mathcal{S}`, the
   total surplus gain from remaining in `\mathcal{S}` rather than withdrawing to form `\mathcal{H}`
   is bounded below by `(\pi^*(g_{\mathcal{S}}) - \pi^*(g_{\mathcal{H}})) (g_{\mathcal{H}} -
   f_{\mathcal{H}}(\pi^*(g_{\mathcal{H}}))) \ge 0`.
2. **Theorem 2 (`thm_group_rationality_dnem`, `thm_group_rationality_subcommunity`) and
   Cooperative-Game Core (`DNEM1_v2.tex` line 124)**: group rationality holds for every
   `\mathcal{H} \subseteq \mathcal{S} \subseteq \mathcal{N}`, and the D-NEM member surplus vector
   lies in Gillies' core of the canonical `GameTheory.CooperativeGame` and
   `CooperativeGame.coreSet` / `CooperativeGame.IsInCore`.
3. **Complete Nine Mother/Sub-Coalition Zone Cases (`AppProofs/GrpRationality_Proof.tex`)**:
   explicit surplus-gain identities and lower bounds across all three mother-coalition zones of
   `\mathcal{S}` paired with all three sub-coalition zones of `\mathcal{H}` (Cases 1.1–1.3,
   2.1–2.3, and 3.1–3.3).

## Main declarations

* `Papers.arxiv_2306_13677.coalitionSurplusGain`,
  `Papers.arxiv_2306_13677.coalitionSurplusGain_ge`,
  `Papers.arxiv_2306_13677.mul_sub_coalitionThreshold_dnemPrice_nonneg`
* `Papers.arxiv_2306_13677.thm_group_rationality_dnem`,
  `Papers.arxiv_2306_13677.thm_group_rationality_subcommunity`,
  `Papers.arxiv_2306_13677.coalitionSurplusGain_nonneg`
* `Papers.arxiv_2306_13677.dnemCharFun`,
  `Papers.arxiv_2306_13677.dnemSubcommunityGame`,
  `Papers.arxiv_2306_13677.dnemSurplus_mem_core_subcommunity`,
  `Papers.arxiv_2306_13677.dnemSurplus_isInCore_subcommunity`,
  `Papers.arxiv_2306_13677.dnemGrandCoalitionGame`,
  `Papers.arxiv_2306_13677.dnemSurplus_mem_core_grandCoalition`,
  `Papers.arxiv_2306_13677.dnemSurplus_isInCore_grandCoalition`
* `Papers.arxiv_2306_13677.coalitionSurplusGain_eq_zero_of_lt_of_lt` through
  `Papers.arxiv_2306_13677.coalitionSurplusGain_of_mem_Icc_of_mem_Icc`

## Source correspondence

* Section IV-D Theorem 2 (`DNEM1_v2.tex` line 124): `thm_group_rationality_dnem`,
  `thm_group_rationality_subcommunity`,
  `dnemSubcommunityGame`, `dnemSurplus_mem_core_subcommunity`, `dnemSurplus_isInCore_subcommunity`,
  `dnemGrandCoalitionGame`, `dnemSurplus_mem_core_grandCoalition`.
* Appendix C Proof of Theorem 2 (`AppProofs/GrpRationality_Proof.tex` lines 13–135):
  `coalitionSurplusGain_ge`, `coalitionSurplusGain_eq_zero_of_lt_of_lt` through
  `coalitionSurplusGain_of_mem_Icc_of_mem_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13677

variable {ι κ : Type*}

/-- Coalition surplus gain of sub-community `H \subseteq S` from remaining in mother community `S`
rather than withdrawing to form `H`. -/
noncomputable def coalitionSurplusGain (S H : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) : ℝ :=
  (∑ i ∈ H, dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i) -
    (∑ i ∈ H, dnemMemberSurplus H K πPlus πMinus dMin dMax U f g i)

theorem coalitionSurplusGain_def (S H : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) :
    coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g =
      (∑ i ∈ H, dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i) -
        (∑ i ∈ H, dnemMemberSurplus H K πPlus πMinus dMin dMax U f g i) := by rfl

/-- First-order concavity lower bound on `coalitionSurplusGain` for any sub-coalition
`H \subseteq S`. -/
theorem coalitionSurplusGain_ge {S H : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) (g : ι → ℝ) :
    (dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g) -
      dnemPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g)) *
      (coalitionGeneration H g -
        coalitionThreshold H K dMin dMax f
          (dnemPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g))) ≤
      coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  let yS := dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
  let yH := dnemPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g)
  have hyS : yS ∈ Set.Icc πMinus πPlus :=
    dnemPrice_mem_Icc S K hreg.piMin_le_piMax dMin dMax f (coalitionGeneration S g)
  have hsum_le : ∑ i ∈ H, (yS - yH) *
      (g i - memberConsumption K (priceResponsiveDemand dMin dMax f yH i)) ≤
        ∑ i ∈ H,
          (memberSurplus K (U i) (fun z ↦ yS * z) (priceResponsiveDemand dMin dMax f yS i) (g i) -
            memberSurplus K (U i) (fun z ↦ yH * z)
              (priceResponsiveDemand dMin dMax f yH i) (g i)) :=
    Finset.sum_le_sum fun i hi ↦ memberSurplus_priceResponsiveDemand_sub_ge
      (fun _ hk ↦ hreg.device (hHS hi) hk) hyS yH (g i)
  have hlhs : (∑ i ∈ H, (yS - yH) *
      (g i - memberConsumption K (priceResponsiveDemand dMin dMax f yH i))) =
        (yS - yH) * (coalitionGeneration H g - coalitionThreshold H K dMin dMax f yH) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← coalitionGeneration_def,
      ← coalitionConsumption_def, coalitionConsumption_priceResponsiveDemand]
  have hrhs : (∑ i ∈ H,
      (memberSurplus K (U i) (fun z ↦ yS * z) (priceResponsiveDemand dMin dMax f yS i) (g i) -
        memberSurplus K (U i) (fun z ↦ yH * z) (priceResponsiveDemand dMin dMax f yH i) (g i))) =
      coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
    rw [coalitionSurplusGain_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dnemMemberSurplus_def, dnemMemberSurplus_def, memberSurplus_def, memberSurplus_def,
      memberSurplus_def, memberSurplus_def, dnemPayment_def, dnemPayment_def,
      dnemOptimalDemand_eq_priceResponsiveDemand, dnemOptimalDemand_eq_priceResponsiveDemand]
  rw [← hlhs, ← hrhs]
  exact hsum_le

/-- The lower bound `(\pi^*(g_S) - \pi^*(g_H)) (g_H - f_H(\pi^*(g_H)))` on `coalitionSurplusGain`
is non-negative in all three sub-coalition zones of `H`. -/
theorem mul_sub_coalitionThreshold_dnemPrice_nonneg (S H : Finset ι) (K : Finset κ)
    {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ H, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ H, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) (g : ι → ℝ) :
    0 ≤ (dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g) -
        dnemPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g)) *
        (coalitionGeneration H g -
          coalitionThreshold H K dMin dMax f
            (dnemPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g))) := by
  have hyS := dnemPrice_mem_Icc S K hπ dMin dMax f (coalitionGeneration S g)
  rcases lt_or_ge (coalitionGeneration H g)
      (coalitionThreshold H K dMin dMax f πPlus) with hlt | hge
  · rw [dnemPrice_of_lt hlt]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hyS.2) (sub_nonpos.mpr hlt.le)
  · rcases le_or_gt (coalitionGeneration H g)
        (coalitionThreshold H K dMin dMax f πMinus) with hle | hgt
    · rw [coalitionThreshold_dnemPrice_of_mem_Icc hπ hf_cont ⟨hge, hle⟩, sub_self, mul_zero]
    · have hthresh := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hπ hf_anti
      rw [dnemPrice_of_gt hthresh hgt]
      exact mul_nonneg (sub_nonneg.mpr hyS.1) (sub_nonneg.mpr hgt.le)

/-- Group rationality under D-NEM: for any sub-community `H \subseteq S`, the aggregate D-NEM
surplus of `H` inside `S` is at least its aggregate D-NEM surplus as a standalone community `H`. -/
theorem thm_group_rationality_dnem {S H : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) (g : ι → ℝ) :
    ∑ i ∈ H, dnemMemberSurplus H K πPlus πMinus dMin dMax U f g i ≤
      ∑ i ∈ H, dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i := by
  have hregH := hreg.mono hHS
  have hnn := mul_sub_coalitionThreshold_dnemPrice_nonneg S H K hreg.piMin_le_piMax dMin dMax
    (fun _ hi _ hk ↦ (hregH.device hi hk).continuousOn_invMarginal)
    (fun _ hi _ hk ↦ (hregH.device hi hk).antitoneOn_invMarginal) g
  have hge := coalitionSurplusGain_ge hreg hHS g
  rw [coalitionSurplusGain_def] at hge
  linarith

/-- Group rationality under D-NEM for nested sub-coalitions `\mathcal{H} \subseteq \mathcal{S}
\subseteq \mathcal{N}` of a grand coalition `\mathcal{N}`. -/
theorem thm_group_rationality_subcommunity {N S H : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity N K πMinus πPlus dMin dMax U L f)
    (hHS : H ⊆ S) (hSN : S ⊆ N) (g : ι → ℝ) :
    ∑ i ∈ H, dnemMemberSurplus H K πPlus πMinus dMin dMax U f g i ≤
      ∑ i ∈ H, dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i :=
  thm_group_rationality_dnem (hreg.mono hSN) hHS g

/-- Non-negativity of `coalitionSurplusGain` for any sub-community `H \subseteq S`. -/
theorem coalitionSurplusGain_nonneg {S H : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) (g : ι → ℝ) :
    0 ≤ coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  rw [coalitionSurplusGain_def]
  exact sub_nonneg.mpr (thm_group_rationality_dnem hreg hHS g)

/-- When `g_S < f_S(\pi^+)` and `g_H < f_H(\pi^+)`, the coalition surplus gain on `H` is `0`. -/
theorem coalitionSurplusGain_eq_zero_of_lt_of_lt {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hgS : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus)
    (hgH : coalitionGeneration H g < coalitionThreshold H K dMin dMax f πPlus) :
    coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g = 0 := by
  rw [coalitionSurplusGain_def]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [dnemMemberSurplus_of_lt hgS, dnemMemberSurplus_of_lt hgH]

/-- When `g_S < f_S(\pi^+)` and `f_H(\pi^-) < g_H`, the coalition surplus gain is bounded below by
`(\pi^+ - \pi^-) (g_H - f_H(\pi^-))`. -/
theorem coalitionSurplusGain_ge_of_lt_of_gt {S H : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus)
    (hgH : coalitionThreshold H K dMin dMax f πMinus < coalitionGeneration H g) :
    (πPlus - πMinus) * (coalitionGeneration H g - coalitionThreshold H K dMin dMax f πMinus) ≤
      coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  have hregH := hreg.mono hHS
  have hthreshH := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hregH.device hi hk).antitoneOn_invMarginal)
  have h := coalitionSurplusGain_ge hreg hHS g
  rwa [dnemPrice_of_lt hgS, dnemPrice_of_gt hthreshH hgH] at h

private lemma sum_dnemMemberSurplus_on_subcoalition {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus y : ℝ} {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hy : dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g) = y) :
    (∑ i ∈ H, dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i) =
      (∑ i ∈ H, memberUtility K (U i) (priceResponsiveDemand dMin dMax f y i)) -
        y * (coalitionThreshold H K dMin dMax f y - coalitionGeneration H g) := by
  have h1 : (∑ i ∈ H, dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i) =
      ∑ i ∈ H, (memberUtility K (U i) (priceResponsiveDemand dMin dMax f y i) -
        y * (memberConsumption K (priceResponsiveDemand dMin dMax f y i) - g i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def,
      dnemOptimalDemand_eq_priceResponsiveDemand, hy, memberNetConsumption_def]
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← coalitionConsumption_def, coalitionConsumption_priceResponsiveDemand,
    ← coalitionGeneration_def H g]

private lemma sum_dnemMemberSurplus_of_mem_Icc {H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ H, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus)) {g : ι → ℝ}
    (hgH : coalitionGeneration H g ∈ Set.Icc (coalitionThreshold H K dMin dMax f πPlus)
      (coalitionThreshold H K dMin dMax f πMinus)) :
    (∑ i ∈ H, dnemMemberSurplus H K πPlus πMinus dMin dMax U f g i) =
      ∑ i ∈ H, memberUtility K (U i) (priceResponsiveDemand dMin dMax f
        (netZeroPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g)) i) := by
  rw [sum_dnemMemberSurplus_on_subcoalition (dnemPrice_of_mem_Icc hgH),
    coalitionThreshold_netZeroPrice hπ hf_cont hgH, sub_self, mul_zero, sub_zero]

/-- When `g_S < f_S(\pi^+)` and `g_H \in [f_H(\pi^+), f_H(\pi^-)]`, the coalition surplus gain
equals `\sum_{i \in H} (U_i(d_i^{\pi^+}) - U_i(d_i^{\pi^z(g_H)})) - \pi^+ (f_H(\pi^+) - g_H)` and
is non-negative. -/
theorem coalitionSurplusGain_nonneg_of_lt_of_mem_Icc {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus)
    (hgH : coalitionGeneration H g ∈ Set.Icc (coalitionThreshold H K dMin dMax f πPlus)
      (coalitionThreshold H K dMin dMax f πMinus)) :
    let πzH := netZeroPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g)
    coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g =
      (∑ i ∈ H, (memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i) -
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πzH i))) -
      πPlus * (coalitionThreshold H K dMin dMax f πPlus - coalitionGeneration H g) ∧
    0 ≤ coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  have hregH := hreg.mono hHS
  refine ⟨?_, coalitionSurplusGain_nonneg hreg hHS g⟩
  rw [coalitionSurplusGain_def,
    sum_dnemMemberSurplus_on_subcoalition (dnemPrice_of_lt hgS),
    sum_dnemMemberSurplus_of_mem_Icc hreg.piMin_le_piMax
      (fun _ hi _ hk ↦ (hregH.device hi hk).continuousOn_invMarginal) hgH,
    Finset.sum_sub_distrib]
  ring

/-- When `f_S(\pi^-) < g_S` and `f_H(\pi^-) < g_H`, the coalition surplus gain on `H` is `0`. -/
theorem coalitionSurplusGain_eq_zero_of_gt_of_gt {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ}
    (hf_antiS : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hf_antiH : ∀ i ∈ H, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) {g : ι → ℝ}
    (hgS : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g)
    (hgH : coalitionThreshold H K dMin dMax f πMinus < coalitionGeneration H g) :
    coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g = 0 := by
  rw [coalitionSurplusGain_def]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [dnemMemberSurplus_of_gt (coalitionThreshold_le_of_le hπ hf_antiS) hgS,
    dnemMemberSurplus_of_gt (coalitionThreshold_le_of_le hπ hf_antiH) hgH]

/-- When `f_S(\pi^-) < g_S` and `g_H < f_H(\pi^+)`, the coalition surplus gain is bounded below by
`(\pi^+ - \pi^-) (f_H(\pi^+) - g_H)`. -/
theorem coalitionSurplusGain_ge_of_gt_of_lt {S H : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) {g : ι → ℝ}
    (hgS : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g)
    (hgH : coalitionGeneration H g < coalitionThreshold H K dMin dMax f πPlus) :
    (πPlus - πMinus) * (coalitionThreshold H K dMin dMax f πPlus - coalitionGeneration H g) ≤
      coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  have hthreshS := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal)
  have h := coalitionSurplusGain_ge hreg hHS g
  rw [dnemPrice_of_gt hthreshS hgS, dnemPrice_of_lt hgH] at h
  linarith

/-- When `f_S(\pi^-) < g_S` and `g_H \in [f_H(\pi^+), f_H(\pi^-)]`, the coalition surplus gain
equals `\sum_{i \in H} (U_i(d_i^{\pi^-}) - U_i(d_i^{\pi^z(g_H)})) - \pi^- (f_H(\pi^-) - g_H)` and
is non-negative. -/
theorem coalitionSurplusGain_nonneg_of_gt_of_mem_Icc {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) {g : ι → ℝ}
    (hgS : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g)
    (hgH : coalitionGeneration H g ∈ Set.Icc (coalitionThreshold H K dMin dMax f πPlus)
      (coalitionThreshold H K dMin dMax f πMinus)) :
    let πzH := netZeroPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g)
    coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g =
      (∑ i ∈ H, (memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i) -
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πzH i))) -
      πMinus * (coalitionThreshold H K dMin dMax f πMinus - coalitionGeneration H g) ∧
    0 ≤ coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  have hregH := hreg.mono hHS
  have hthreshS := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal)
  refine ⟨?_, coalitionSurplusGain_nonneg hreg hHS g⟩
  rw [coalitionSurplusGain_def,
    sum_dnemMemberSurplus_on_subcoalition (dnemPrice_of_gt hthreshS hgS),
    sum_dnemMemberSurplus_of_mem_Icc hreg.piMin_le_piMax
      (fun _ hi _ hk ↦ (hregH.device hi hk).continuousOn_invMarginal) hgH,
    Finset.sum_sub_distrib]
  ring

/-- When `g_S \in [f_S(\pi^+), f_S(\pi^-)]` and `g_H < f_H(\pi^+)`, the coalition surplus gain is
bounded below by `(\pi^+ - \pi^z(g_S)) (f_H(\pi^+) - g_H)`. -/
theorem coalitionSurplusGain_ge_of_mem_Icc_of_lt {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus))
    (hgH : coalitionGeneration H g < coalitionThreshold H K dMin dMax f πPlus) :
    (πPlus - netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) *
        (coalitionThreshold H K dMin dMax f πPlus - coalitionGeneration H g) ≤
      coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  have h := coalitionSurplusGain_ge hreg hHS g
  rw [dnemPrice_of_mem_Icc hgS, dnemPrice_of_lt hgH] at h
  linarith

/-- When `g_S \in [f_S(\pi^+), f_S(\pi^-)]` and `f_H(\pi^-) < g_H`, the coalition surplus gain is
bounded below by `(\pi^z(g_S) - \pi^-) (g_H - f_H(\pi^-))`. -/
theorem coalitionSurplusGain_ge_of_mem_Icc_of_gt {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus))
    (hgH : coalitionThreshold H K dMin dMax f πMinus < coalitionGeneration H g) :
    (netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g) - πMinus) *
        (coalitionGeneration H g - coalitionThreshold H K dMin dMax f πMinus) ≤
      coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  have hregH := hreg.mono hHS
  have hthreshH := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hregH.device hi hk).antitoneOn_invMarginal)
  have h := coalitionSurplusGain_ge hreg hHS g
  rwa [dnemPrice_of_mem_Icc hgS, dnemPrice_of_gt hthreshH hgH] at h

/-- When both `S` and `H` lie in their net-zero zones (`g_S \in [f_S(\pi^+), f_S(\pi^-)]` and
`g_H \in [f_H(\pi^+), f_H(\pi^-)]`), the coalition surplus gain equals
`\sum_{i \in H} (U_i(d_i^{\pi^z(g_S)}) - U_i(d_i^{\pi^z(g_H)})) -
\pi^z(g_S) (f_H(\pi^z(g_S)) - g_H)` and is non-negative. -/
theorem coalitionSurplusGain_of_mem_Icc_of_mem_Icc {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (hHS : H ⊆ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus))
    (hgH : coalitionGeneration H g ∈ Set.Icc (coalitionThreshold H K dMin dMax f πPlus)
      (coalitionThreshold H K dMin dMax f πMinus)) :
    let πzS := netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    let πzH := netZeroPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g)
    coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g =
      (∑ i ∈ H, (memberUtility K (U i) (priceResponsiveDemand dMin dMax f πzS i) -
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πzH i))) -
      πzS * (coalitionThreshold H K dMin dMax f πzS - coalitionGeneration H g) ∧
    0 ≤ coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g := by
  have hregH := hreg.mono hHS
  refine ⟨?_, coalitionSurplusGain_nonneg hreg hHS g⟩
  rw [coalitionSurplusGain_def,
    sum_dnemMemberSurplus_on_subcoalition (dnemPrice_of_mem_Icc hgS),
    sum_dnemMemberSurplus_of_mem_Icc hreg.piMin_le_piMax
      (fun _ hi _ hk ↦ (hregH.device hi hk).continuousOn_invMarginal) hgH,
    Finset.sum_sub_distrib]
  ring

/-- When `\pi^*(g_S) = \pi^*(g_H)`, the coalition surplus gain on `H` vanishes. -/
theorem coalitionSurplusGain_eq_zero_of_dnemPrice_eq {S H : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hprice : dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g) =
      dnemPrice H K πPlus πMinus dMin dMax f (coalitionGeneration H g)) :
    coalitionSurplusGain S H K πPlus πMinus dMin dMax U f g = 0 := by
  rw [coalitionSurplusGain_def]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [dnemMemberSurplus_def, dnemMemberSurplus_def, memberSurplus_def, memberSurplus_def,
    dnemPayment_def, dnemPayment_def, dnemOptimalDemand_eq_priceResponsiveDemand,
    dnemOptimalDemand_eq_priceResponsiveDemand, hprice]

/-! ### Cooperative-game core characterization (`DNEM1_v2.tex` line 124) -/

section CooperativeGameCoreBridge

/-- Characteristic function of the D-NEM cooperative game assigning to each coalition `H` its
standalone aggregate D-NEM surplus `v(H) := \sum_{i \in H} S_{i,H}^{\chi^*}`. -/
noncomputable def dnemCharFun (K : Finset κ) (πPlus πMinus : ℝ) (dMin dMax : ι → κ → ℝ)
    (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) (H : Finset ι) : ℝ :=
  ∑ i ∈ H, dnemMemberSurplus H K πPlus πMinus dMin dMax U f g i

theorem dnemCharFun_def (K : Finset κ) (πPlus πMinus : ℝ) (dMin dMax : ι → κ → ℝ)
    (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) (H : Finset ι) :
    dnemCharFun K πPlus πMinus dMin dMax U f g H =
      ∑ i ∈ H, dnemMemberSurplus H K πPlus πMinus dMin dMax U f g i := by rfl

@[simp]
theorem dnemCharFun_empty (K : Finset κ) (πPlus πMinus : ℝ) (dMin dMax : ι → κ → ℝ)
    (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) :
    dnemCharFun K πPlus πMinus dMin dMax U f g ∅ = 0 := by
  simp [dnemCharFun]

/-- The D-NEM characteristic function `dnemCharFun` is grounded (`v(\emptyset) = 0`). -/
theorem isGrounded_dnemCharFun (K : Finset κ) (πPlus πMinus : ℝ) (dMin dMax : ι → κ → ℝ)
    (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) :
    CooperativeGame.IsGrounded (dnemCharFun K πPlus πMinus dMin dMax U f g) := by
  rw [CooperativeGame.isGrounded_iff]
  exact dnemCharFun_empty K πPlus πMinus dMin dMax U f g

/-- Canonical TU cooperative game induced by D-NEM on a coalition `S : Finset ι` (with player type
`{i : ι // i ∈ S}` requiring no `[Fintype ι]` instance on `ι`). -/
noncomputable def dnemSubcommunityGame (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) :
    GameTheory.CooperativeGame {i : ι // i ∈ S} where
  val H := dnemCharFun K πPlus πMinus dMin dMax U f g (H.map (Function.Embedding.subtype _))
  val_empty := by simp

private lemma map_subtype_univ_eq (S : Finset ι) :
    (Finset.univ : Finset {i : ι // i ∈ S}).map (Function.Embedding.subtype _) = S := by
  ext i
  simp

private lemma map_subtype_subset {S : Finset ι} (H : Finset {i : ι // i ∈ S}) :
    H.map (Function.Embedding.subtype _) ⊆ S := by
  intro i hi
  rcases Finset.mem_map.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
  exact hj

/-- Under `IsConcaveCommunity`, the D-NEM surplus allocation on `S` belongs to the canonical
`GameTheory.CooperativeGame.core` of `dnemSubcommunityGame`. -/
theorem dnemSurplus_mem_core_subcommunity {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    (fun i : {i : ι // i ∈ S} ↦ dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i.1) ∈
      (dnemSubcommunityGame S K πPlus πMinus dMin dMax U f g).core := by
  rw [GameTheory.CooperativeGame.mem_core_iff]
  refine ⟨?_, fun H ↦ ?_⟩
  · simp only [dnemSubcommunityGame, map_subtype_univ_eq, dnemCharFun]
    rw [Finset.univ_eq_attach, Finset.sum_attach S
      (fun i ↦ dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i)]
  · simp only [dnemSubcommunityGame, dnemCharFun]
    have hsum : (∑ i ∈ H, dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i.1) =
        ∑ i ∈ H.map (Function.Embedding.subtype _),
          dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i :=
      (Finset.sum_map H (Function.Embedding.subtype _) _).symm
    rw [hsum]
    exact thm_group_rationality_dnem hreg (map_subtype_subset H) g

/-- Under `IsConcaveCommunity`, the D-NEM surplus allocation satisfies `CooperativeGame.IsInCore`
(and belongs to Gillies' core `CooperativeGame.coreSet`, proving efficiency, individual rationality,
and coalitional rationality) for `dnemSubcommunityGame`. -/
theorem dnemSurplus_isInCore_subcommunity {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    let v := (dnemSubcommunityGame S K πPlus πMinus dMin dMax U f g).val
    let x : {i : ι // i ∈ S} → ℝ :=
      fun i ↦ dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i.1
    CooperativeGame.IsGrounded v ∧
    CooperativeGame.IsInCore v x ∧
    x ∈ CooperativeGame.coreSet v ∧
    CooperativeGame.IsEfficient v x ∧
    CooperativeGame.IsIndividuallyRational v x ∧
    CooperativeGame.IsCoalitionallyRational v x := by
  intro v x
  have hmem := dnemSurplus_mem_core_subcommunity hreg g
  rw [GameTheory.CooperativeGame.mem_core_iff] at hmem
  have hcore : CooperativeGame.IsInCore v x :=
    CooperativeGame.isInCore_iff_forall_finset.mpr hmem
  exact ⟨by simp [v, dnemSubcommunityGame], hcore, CooperativeGame.isInCore_iff.mp hcore,
    hcore.isEfficient, hcore.isIndividuallyRational, hcore.isCoalitionallyRational⟩

/-- Canonical TU cooperative game induced by D-NEM on a finite grand coalition `ι`. -/
noncomputable def dnemGrandCoalitionGame (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) :
    GameTheory.CooperativeGame ι where
  val := dnemCharFun K πPlus πMinus dMin dMax U f g
  val_empty := dnemCharFun_empty K πPlus πMinus dMin dMax U f g

/-- Under `IsConcaveCommunity` on `Finset.univ`, the D-NEM surplus allocation lies in Gillies' core
of `dnemGrandCoalitionGame` (`GameTheory.CooperativeGame.core` and `CooperativeGame.coreSet`). -/
theorem dnemSurplus_mem_core_grandCoalition [Fintype ι] {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity (Finset.univ : Finset ι) K πMinus πPlus dMin dMax U L f)
    (g : ι → ℝ) :
    (fun i ↦ dnemMemberSurplus (Finset.univ : Finset ι) K πPlus πMinus dMin dMax U f g i) ∈
      (dnemGrandCoalitionGame K πPlus πMinus dMin dMax U f g).core := by
  rw [GameTheory.CooperativeGame.mem_core_iff]
  refine ⟨rfl, fun H ↦ ?_⟩
  exact thm_group_rationality_dnem hreg (Finset.subset_univ H) g

/-- Full `CooperativeGame` core properties for `dnemGrandCoalitionGame` on `[Fintype ι]`. -/
theorem dnemSurplus_isInCore_grandCoalition [Fintype ι] {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity (Finset.univ : Finset ι) K πMinus πPlus dMin dMax U L f)
    (g : ι → ℝ) :
    let v := (dnemGrandCoalitionGame K πPlus πMinus dMin dMax U f g).val
    let x := fun i ↦ dnemMemberSurplus (Finset.univ : Finset ι) K πPlus πMinus dMin dMax U f g i
    CooperativeGame.IsGrounded v ∧
    CooperativeGame.IsInCore v x ∧
    x ∈ CooperativeGame.coreSet v ∧
    CooperativeGame.IsEfficient v x ∧
    CooperativeGame.IsIndividuallyRational v x ∧
    CooperativeGame.IsCoalitionallyRational v x := by
  intro v x
  have hmem := dnemSurplus_mem_core_grandCoalition hreg g
  rw [GameTheory.CooperativeGame.mem_core_iff] at hmem
  have hcore : CooperativeGame.IsInCore v x :=
    CooperativeGame.isInCore_iff_forall_finset.mpr hmem
  exact ⟨isGrounded_dnemCharFun K πPlus πMinus dMin dMax U f g, hcore,
    CooperativeGame.isInCore_iff.mp hcore, hcore.isEfficient, hcore.isIndividuallyRational,
    hcore.isCoalitionallyRational⟩

end CooperativeGameCoreBridge

end Papers.arxiv_2306_13677

end
