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

public import Papers.arxiv_2306_13677.CostCausation
public import PaperLib.Optimization.PiecewiseLinear.BoxActivation

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact

/-!
# Dynamic Net Metering Pricing Policy and Optimal Member Consumption

This module formalizes Section IV-A and Section IV-B (together with Proposition 1 and its proof in
Appendix C, plus the device KKT complementarity conditions) of Ahmed S. Alahmed and Lang Tong,
*Dynamic Net Metering for Energy Communities* (`arXiv:2306.13677v3`), under standard Lean axioms:

1. **Section IV-A Dynamic NEM Pricing Policy (`DNEM1_v2.tex`, Proposition 1 `\label{corol:NZprice}`;
   `AppProofs/NZprice_proof_v2.tex`)**: `dnemPrice`, `dnemPayment`, price bounds in
   `[\pi^-, \pi^+]`, strict antitonicity of `\pi^z(g_{\mathcal{N}})` on
   `[f_{\mathcal{N}}(\pi^+), f_{\mathcal{N}}(\pi^-)]`, antitonicity and Borel measurability of
   `\pi^*(g_{\mathcal{N}})` on `\mathbb{R}`, Proposition 1
   (`prop_netZeroPrice_bounds_and_antitoneOn`), and seller/buyer rate advantages over regulated
   NEM X.
2. **Section IV-B Members' Optimal Consumption Policy (`DNEM1_v2.tex`;
`AppProofs/Equilibrium_proof.tex`)**:
   device KKT stationarity and complementary slackness (`IsDeviceMaxKKT`), bridge to
   `Optimization.satLin` (`optimalDeviceDemand_eq_satLin`), `priceResponsiveDemand`,
   `dnemOptimalDemand`, `dnemOptimalNetConsumption`, `dnemMemberSurplus`, measurability and
   finite-measure Bochner integrability (`integrable_dnemMemberSurplus`), lower-level member surplus
   maximization (`isOptimalMemberBundle_dnemOptimalDemand`), and three-zone aggregate consumption,
   net consumption, and member surplus formulas.

## Main declarations

* `Papers.arxiv_2306_13677.dnemPrice`, `Papers.arxiv_2306_13677.dnemPayment`,
  `Papers.arxiv_2306_13677.dnemPrice_mem_Icc`,
  `Papers.arxiv_2306_13677.strictAntiOn_netZeroPrice`,
  `Papers.arxiv_2306_13677.antitoneOn_netZeroPrice`,
  `Papers.arxiv_2306_13677.antitone_dnemPrice`,
  `Papers.arxiv_2306_13677.measurable_dnemPrice`,
  `Papers.arxiv_2306_13677.prop_netZeroPrice_bounds_and_antitoneOn`
* `Papers.arxiv_2306_13677.IsDeviceMaxKKT`,
  `Papers.arxiv_2306_13677.IsDeviceMaxKKTReversed`,
  `Papers.arxiv_2306_13677.exists_isDeviceMaxKKT_optimalDeviceDemand`,
  `Papers.arxiv_2306_13677.exists_not_isDeviceMaxKKTReversed_optimalDeviceDemand`,
  `Papers.arxiv_2306_13677.device_surplus_le_of_isDeviceMaxKKT`,
  `Papers.arxiv_2306_13677.optimalDeviceDemand_eq_satLin`
* `Papers.arxiv_2306_13677.priceResponsiveDemand`, `Papers.arxiv_2306_13677.dnemOptimalDemand`,
  `Papers.arxiv_2306_13677.dnemOptimalNetConsumption`,
  `Papers.arxiv_2306_13677.dnemMemberSurplus`,
  `Papers.arxiv_2306_13677.integrable_dnemMemberSurplus`,
  `Papers.arxiv_2306_13677.isOptimalMemberBundle_dnemOptimalDemand`,
  `Papers.arxiv_2306_13677.coalitionConsumption_dnemOptimalDemand`,
  `Papers.arxiv_2306_13677.coalitionNetConsumption_dnemOptimalDemand`
* `Papers.arxiv_2306_13677.exists_dnemPrice_eq_zero_of_piMinus_zero`,
  `Papers.arxiv_2306_13677.not_piPlus_le_netZeroPrice_le_piMinus`

## Source correspondence

* Section IV-A (`DNEM1_v2.tex`; `AppProofs/NZprice_proof_v2.tex`): `dnemPrice`, `dnemPayment`,
  `prop_netZeroPrice_bounds_and_antitoneOn`, `prop_netZeroPrice_of_isConcaveCommunity`.
* Section IV-B (`DNEM1_v2.tex`;
  `AppProofs/Equilibrium_proof.tex` lines 14–24): `IsDeviceMaxKKT`, `priceResponsiveDemand`,
  `dnemOptimalDemand`, `dnemOptimalNetConsumption`, `dnemMemberSurplus`,
  `isOptimalMemberBundle_dnemOptimalDemand`, `integrable_dnemMemberSurplus`.

## Formalization Notes

* `AppProofs/Equilibrium_proof.tex` lines 14 and 18 reverse the KKT multiplier signs in the device
  stationarity equation (`L_{ik}(d_{ik}^\psi) - \pi + \overline{\lambda}_{ik} -
  \underline{\lambda}_{ik} = 0`); the corrected stationarity
  `L d - \pi - \overline{\lambda} + \underline{\lambda} = 0` is formalized in `IsDeviceMaxKKT`
  and the reversed-sign equation is refuted in
  `exists_not_isDeviceMaxKKTReversed_optimalDeviceDemand`.
* `AppProofs/IndRationality_ProofPayment.tex` line 16 writes `\pi^* > 0`, whereas standing
  assumptions `0 \le \pi^- \le \pi^+` permit `\pi^- = 0`
  (`exists_dnemPrice_eq_zero_of_piMinus_zero`).
* `AppProofs/IndRationality_ProofPayment.tex` lines 141 and 175 and
  `AppProofs/GrpRationality_Proof.tex` line 136 write `\pi^+ \le \pi^z \le \pi^-`
  (`not_piPlus_le_netZeroPrice_le_piMinus`).
-/

public section

namespace Papers.arxiv_2306_13677

variable {ι κ : Type*}

/-! ### Section IV-A: Dynamic NEM pricing policy and Proposition 1 -/

/-- Threshold-based Dynamic Net Metering community price `\pi^*(g_S)`, charging `\pi^+` when
`g_S < f_S(\pi^+)`, `\pi^z(g_S)` on `[f_S(\pi^+), f_S(\pi^-)]`, and `\pi^-` when
`f_S(\pi^-) < g_S`. -/
noncomputable def dnemPrice (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) : ℝ :=
  if gS < coalitionThreshold S K dMin dMax f πPlus then πPlus
  else if gS ≤ coalitionThreshold S K dMin dMax f πMinus then
    netZeroPrice S K πPlus πMinus dMin dMax f gS
  else πMinus

theorem dnemPrice_def (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    dnemPrice S K πPlus πMinus dMin dMax f gS =
      if gS < coalitionThreshold S K dMin dMax f πPlus then πPlus
      else if gS ≤ coalitionThreshold S K dMin dMax f πMinus then
        netZeroPrice S K πPlus πMinus dMin dMax f gS
      else πMinus := by rfl

/-- In the net-consuming zone `g_S < f_S(\pi^+)`, the D-NEM price equals `\pi^+`. -/
theorem dnemPrice_of_lt {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ}
    {f : ι → κ → ℝ → ℝ} {gS : ℝ} (hg : gS < coalitionThreshold S K dMin dMax f πPlus) :
    dnemPrice S K πPlus πMinus dMin dMax f gS = πPlus := by
  rw [dnemPrice_def]; split_ifs; rfl

/-- In the net-zero zone `g_S \in [f_S(\pi^+), f_S(\pi^-)]`, the D-NEM price equals `\pi^z(g_S)`. -/
theorem dnemPrice_of_mem_Icc {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {gS : ℝ}
    (hg : gS ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus)) :
    dnemPrice S K πPlus πMinus dMin dMax f gS =
      netZeroPrice S K πPlus πMinus dMin dMax f gS := by
  rw [dnemPrice_def]
  simp only [not_lt.mpr hg.1, hg.2, ↓reduceIte]

/-- In the net-producing zone `f_S(\pi^-) < g_S` (with `f_S(\pi^+) \le f_S(\pi^-)`), the D-NEM
price equals `\pi^-`. -/
theorem dnemPrice_of_gt {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ}
    {f : ι → κ → ℝ → ℝ} {gS : ℝ}
    (hthresh : coalitionThreshold S K dMin dMax f πPlus ≤
      coalitionThreshold S K dMin dMax f πMinus)
    (hg : coalitionThreshold S K dMin dMax f πMinus < gS) :
    dnemPrice S K πPlus πMinus dMin dMax f gS = πMinus := by
  rw [dnemPrice_def]
  simp only [not_lt.mpr (hthresh.trans hg.le), not_le.mpr hg, ↓reduceIte]

/-- In the net-producing zone `f_S(\pi^-) < g_S` under `\pi^- \le \pi^+` and antitone device
inverse marginal utilities, the D-NEM price equals `\pi^-`. -/
theorem dnemPrice_of_gt_of_antitoneOn {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) {gS : ℝ}
    (hg : coalitionThreshold S K dMin dMax f πMinus < gS) :
    dnemPrice S K πPlus πMinus dMin dMax f gS = πMinus :=
  dnemPrice_of_gt (coalitionThreshold_le_of_le hπ hf) hg

/-- For all aggregate generation realizations `g_S \in \mathbb{R}`, the D-NEM price lies in
`[\pi^-, \pi^+]` whenever `\pi^- \le \pi^+`. -/
theorem dnemPrice_mem_Icc (S : Finset ι) (K : Finset κ) {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    dnemPrice S K πPlus πMinus dMin dMax f gS ∈ Set.Icc πMinus πPlus := by
  rw [dnemPrice_def]; split_ifs
  · exact ⟨hπ, le_rfl⟩
  · exact netZeroPrice_mem_Icc hπ dMin dMax f gS
  · exact ⟨le_rfl, hπ⟩

/-- When `0 \le \pi^- \le \pi^+`, the D-NEM price is non-negative for all `g_S \in \mathbb{R}`. -/
theorem dnemPrice_nonneg (S : Finset ι) (K : Finset κ) {πPlus πMinus : ℝ} (hπ0 : 0 ≤ πMinus)
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    0 ≤ dnemPrice S K πPlus πMinus dMin dMax f gS :=
  hπ0.trans (dnemPrice_mem_Icc S K hπ dMin dMax f gS).1

/-- When `0 < \pi^- \le \pi^+`, the D-NEM price is strictly positive for all
`g_S \in \mathbb{R}`. -/
theorem dnemPrice_pos (S : Finset ι) (K : Finset κ) {πPlus πMinus : ℝ} (hπ0 : 0 < πMinus)
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    0 < dnemPrice S K πPlus πMinus dMin dMax f gS :=
  lt_of_lt_of_le hπ0 (dnemPrice_mem_Icc S K hπ dMin dMax f gS).1

/-- Evaluating `f_S(\pi^*(g_S))` in the net-consuming zone `g_S < f_S(\pi^+)` yields `f_S(\pi^+)`.
-/
theorem coalitionThreshold_dnemPrice_of_lt {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {gS : ℝ}
    (hg : gS < coalitionThreshold S K dMin dMax f πPlus) :
    coalitionThreshold S K dMin dMax f (dnemPrice S K πPlus πMinus dMin dMax f gS) =
      coalitionThreshold S K dMin dMax f πPlus := by rw [dnemPrice_of_lt hg]

/-- Evaluating `f_S(\pi^*(g_S))` in the net-zero zone `g_S \in [f_S(\pi^+), f_S(\pi^-)]` yields
`g_S`. -/
theorem coalitionThreshold_dnemPrice_of_mem_Icc {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus)) {gS : ℝ}
    (hg : gS ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus)) :
    coalitionThreshold S K dMin dMax f (dnemPrice S K πPlus πMinus dMin dMax f gS) = gS := by
  rw [dnemPrice_of_mem_Icc hg, coalitionThreshold_netZeroPrice hπ hf hg]

/-- Evaluating `f_S(\pi^*(g_S))` in the net-producing zone `f_S(\pi^-) < g_S` yields `f_S(\pi^-)`.
-/
theorem coalitionThreshold_dnemPrice_of_gt {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {gS : ℝ}
    (hthresh : coalitionThreshold S K dMin dMax f πPlus ≤
      coalitionThreshold S K dMin dMax f πMinus)
    (hg : coalitionThreshold S K dMin dMax f πMinus < gS) :
    coalitionThreshold S K dMin dMax f (dnemPrice S K πPlus πMinus dMin dMax f gS) =
      coalitionThreshold S K dMin dMax f πMinus := by rw [dnemPrice_of_gt hthresh hg]

/-- The net-zero zone price `\pi^z(g_S)` is strictly decreasing (`StrictAntiOn`) on
`[f_S(\pi^+), f_S(\pi^-)]`. -/
theorem strictAntiOn_netZeroPrice {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) :
    StrictAntiOn (netZeroPrice S K πPlus πMinus dMin dMax f)
      (Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
        (coalitionThreshold S K dMin dMax f πMinus)) := by
  intro g₁ hg₁ g₂ hg₂ hlt; by_contra! hle
  have h1 := coalitionThreshold_netZeroPrice hπ hf_cont hg₁
  have h2 := coalitionThreshold_netZeroPrice hπ hf_cont hg₂
  have hm1 := netZeroPrice_mem_Icc (S := S) (K := K) hπ dMin dMax f g₁
  have hm2 := netZeroPrice_mem_Icc (S := S) (K := K) hπ dMin dMax f g₂
  linarith [antitoneOn_coalitionThreshold (dMin := dMin) (dMax := dMax) hf_anti hm1 hm2 hle]

/-- The net-zero zone price `\pi^z(g_S)` is monotonically non-increasing (`AntitoneOn`) on
`[f_S(\pi^+), f_S(\pi^-)]`. -/
theorem antitoneOn_netZeroPrice {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) :
    AntitoneOn (netZeroPrice S K πPlus πMinus dMin dMax f)
      (Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
        (coalitionThreshold S K dMin dMax f πMinus)) :=
  (strictAntiOn_netZeroPrice hπ hf_cont hf_anti).antitoneOn

/-- The full D-NEM community price `\pi^*(g_S)` is monotonically non-increasing (`Antitone`) in the
aggregate renewable generation `g_S` across all of `\mathbb{R}`. -/
theorem antitone_dnemPrice {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) :
    Antitone (dnemPrice S K πPlus πMinus dMin dMax f) := by
  intro g₁ g₂ hle
  rcases lt_or_ge g₁ (coalitionThreshold S K dMin dMax f πPlus) with hg₁_lt | hg₁_ge
  · rw [dnemPrice_of_lt hg₁_lt]; exact (dnemPrice_mem_Icc S K hπ dMin dMax f g₂).2
  · rcases le_or_gt g₂ (coalitionThreshold S K dMin dMax f πMinus) with hg₂_le | hg₂_gt
    · have hg₁_mem : g₁ ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
          (coalitionThreshold S K dMin dMax f πMinus) := ⟨hg₁_ge, hle.trans hg₂_le⟩
      have hg₂_mem : g₂ ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
          (coalitionThreshold S K dMin dMax f πMinus) := ⟨hg₁_ge.trans hle, hg₂_le⟩
      rw [dnemPrice_of_mem_Icc hg₁_mem, dnemPrice_of_mem_Icc hg₂_mem]
      exact antitoneOn_netZeroPrice hπ hf_cont hf_anti hg₁_mem hg₂_mem hle
    · rw [dnemPrice_of_gt_of_antitoneOn hπ hf_anti hg₂_gt]
      exact (dnemPrice_mem_Icc S K hπ dMin dMax f g₁).1

/-- Bounds and antitonicity of the net-zero zone price `\pi^z(g_S)`: when
`g_S \in [f_S(\pi^+), f_S(\pi^-)]`, `\pi^*(g_S) = \pi^z(g_S) \in [\pi^-, \pi^+]` and `\pi^z(g_S)`
monotonically decreases with increasing `g_S`. -/
theorem prop_netZeroPrice_bounds_and_antitoneOn {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) :
    (∀ gS ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
        (coalitionThreshold S K dMin dMax f πMinus),
      dnemPrice S K πPlus πMinus dMin dMax f gS =
        netZeroPrice S K πPlus πMinus dMin dMax f gS ∧
      netZeroPrice S K πPlus πMinus dMin dMax f gS ∈ Set.Icc πMinus πPlus) ∧
    AntitoneOn (netZeroPrice S K πPlus πMinus dMin dMax f)
      (Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
        (coalitionThreshold S K dMin dMax f πMinus)) :=
  ⟨fun gS hg ↦ ⟨dnemPrice_of_mem_Icc hg, netZeroPrice_mem_Icc hπ dMin dMax f gS⟩,
    antitoneOn_netZeroPrice hπ hf_cont hf_anti⟩

/-- Bounds and antitonicity of the net-zero zone price `\pi^z(g_S)` for any `IsConcaveCommunity`. -/
theorem prop_netZeroPrice_of_isConcaveCommunity {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) :
    (∀ gS ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
        (coalitionThreshold S K dMin dMax f πMinus),
      dnemPrice S K πPlus πMinus dMin dMax f gS =
        netZeroPrice S K πPlus πMinus dMin dMax f gS ∧
      netZeroPrice S K πPlus πMinus dMin dMax f gS ∈ Set.Icc πMinus πPlus) ∧
    AntitoneOn (netZeroPrice S K πPlus πMinus dMin dMax f)
      (Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
        (coalitionThreshold S K dMin dMax f πMinus)) :=
  prop_netZeroPrice_bounds_and_antitoneOn hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal)

/-- Linear D-NEM community payment rule `P^{\chi^*}(z) := \pi^*(g_S) \cdot z`. -/
noncomputable def dnemPayment (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS z : ℝ) : ℝ :=
  dnemPrice S K πPlus πMinus dMin dMax f gS * z

theorem dnemPayment_def (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS z : ℝ) :
    dnemPayment S K πPlus πMinus dMin dMax f gS z =
      dnemPrice S K πPlus πMinus dMin dMax f gS * z := by rfl

@[simp]
theorem dnemPayment_zero (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    dnemPayment S K πPlus πMinus dMin dMax f gS 0 = 0 := by
  rw [dnemPayment_def, mul_zero]

theorem sum_dnemPayment (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) (T : Finset ι) (z : ι → ℝ) :
    ∑ i ∈ T, dnemPayment S K πPlus πMinus dMin dMax f gS (z i) =
      dnemPrice S K πPlus πMinus dMin dMax f gS * ∑ i ∈ T, z i := by
  simp only [dnemPayment_def, ← Finset.mul_sum]

/-- For every net consumption `z \in \mathbb{R}`, `P^{\chi^*}(z) \le P^{\mathrm{NEM}}(z)`. -/
theorem dnemPayment_le_nemPayment (S : Finset ι) (K : Finset κ) {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS z : ℝ) :
    dnemPayment S K πPlus πMinus dMin dMax f gS z ≤ nemPayment πPlus πMinus z := by
  rw [dnemPayment_def]
  exact mul_le_nemPayment (dnemPrice_mem_Icc S K hπ dMin dMax f gS) z

/-- Net-producer rate advantage under D-NEM: when `z_i < 0`, `P^{\chi^*}(z_i) \le \pi^- z_i`. -/
theorem dnemPayment_le_mul_piMinus_of_neg (S : Finset ι) (K : Finset κ) {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) {z_i : ℝ}
    (hz : z_i < 0) : dnemPayment S K πPlus πMinus dMin dMax f gS z_i ≤ πMinus * z_i := by
  rw [dnemPayment_def]
  exact mul_le_mul_of_nonpos_right (dnemPrice_mem_Icc S K hπ dMin dMax f gS).1 hz.le

/-- Strict net-producer rate advantage under D-NEM: when `z_i < 0` and `\pi^- < \pi^*(g_S)`,
`P^{\chi^*}(z_i) < \pi^- z_i`. -/
theorem dnemPayment_lt_mul_piMinus_of_neg {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {gS z_i : ℝ} (hz : z_i < 0)
    (hprice : πMinus < dnemPrice S K πPlus πMinus dMin dMax f gS) :
    dnemPayment S K πPlus πMinus dMin dMax f gS z_i < πMinus * z_i := by
  rw [dnemPayment_def]
  exact mul_lt_mul_of_neg_right hprice hz

/-- Net-consumer rate advantage under D-NEM: when `0 \le z_i`, `P^{\chi^*}(z_i) \le \pi^+ z_i`. -/
theorem dnemPayment_le_mul_piPlus_of_nonneg (S : Finset ι) (K : Finset κ) {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) {z_i : ℝ}
    (hz : 0 ≤ z_i) : dnemPayment S K πPlus πMinus dMin dMax f gS z_i ≤ πPlus * z_i := by
  rw [dnemPayment_def]
  exact mul_le_mul_of_nonneg_right (dnemPrice_mem_Icc S K hπ dMin dMax f gS).2 hz

/-- Strict net-consumer rate advantage under D-NEM: when `0 < z_i` and `\pi^*(g_S) < \pi^+`,
`P^{\chi^*}(z_i) < \pi^+ z_i`. -/
theorem dnemPayment_lt_mul_piPlus_of_pos {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {gS z_i : ℝ} (hz : 0 < z_i)
    (hprice : dnemPrice S K πPlus πMinus dMin dMax f gS < πPlus) :
    dnemPayment S K πPlus πMinus dMin dMax f gS z_i < πPlus * z_i := by
  rw [dnemPayment_def]
  exact mul_lt_mul_of_pos_right hprice hz

/-! ### Section IV-B: KKT characterization and members' optimal consumption policy -/

/-- Karush–Kuhn–Tucker stationarity and complementary slackness conditions for maximizing single
device surplus `U(d) - \pi d` on `[dMin, dMax]`. -/
def IsDeviceMaxKKT (dMin dMax : ℝ) (L : ℝ → ℝ) (π d lamUpper lamLower : ℝ) : Prop :=
  d ∈ Set.Icc dMin dMax ∧ 0 ≤ lamUpper ∧ 0 ≤ lamLower ∧
    L d - π - lamUpper + lamLower = 0 ∧
    (dMax - d) * lamUpper = 0 ∧ (d - dMin) * lamLower = 0

/-- Clipped optimal device demand `optimalDeviceDemand dMin dMax f π` admits non-negative KKT
multipliers `(\overline{\lambda}, \underline{\lambda})` satisfying `IsDeviceMaxKKT`. -/
theorem exists_isDeviceMaxKKT_optimalDeviceDemand {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) {π : ℝ} (hπ : π ∈ Set.Icc πMin πMax) :
    ∃ lamUpper lamLower : ℝ,
      IsDeviceMaxKKT dMin dMax L π (optimalDeviceDemand dMin dMax f π) lamUpper lamLower := by
  have hd : dMin ≤ dMax := h.dMin_le_dMax
  rcases lt_or_ge (f π) dMin with hlt | hge
  · refine ⟨0, π - L dMin, ?_⟩
    have hopt := optimalDeviceDemand_of_lt hd hlt
    have hL : L dMin ≤ π := h.marginal_dMin_le hπ hlt
    refine ⟨optimalDeviceDemand_mem_Icc hd f π, le_rfl, sub_nonneg.mpr hL, ?_, mul_zero _, ?_⟩
    · rw [hopt]; ring
    · rw [hopt, sub_self, zero_mul]
  · rcases lt_or_ge dMax (f π) with hgt | hle
    · refine ⟨L dMax - π, 0, ?_⟩
      have hopt := optimalDeviceDemand_of_gt hd hgt
      have hL : π ≤ L dMax := h.le_marginal_dMax hπ hgt
      refine ⟨optimalDeviceDemand_mem_Icc hd f π, sub_nonneg.mpr hL, le_rfl, ?_, ?_, mul_zero _⟩
      · rw [hopt]; ring
      · rw [hopt, sub_self, zero_mul]
    · refine ⟨0, 0, ?_⟩
      have hopt := optimalDeviceDemand_of_mem_Icc ⟨hge, hle⟩
      have hL : L (f π) = π := h.marginal_invMarginal hπ ⟨hge, hle⟩
      refine ⟨optimalDeviceDemand_mem_Icc hd f π, le_rfl, le_rfl, ?_, mul_zero _, mul_zero _⟩
      rw [hopt, hL]; ring

/-- Any point `d` satisfying `IsDeviceMaxKKT` maximizes device surplus `U(x) - \pi x` over
`x \in [dMin, dMax]`. -/
theorem device_surplus_le_of_isDeviceMaxKKT {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {π d lamUpper lamLower : ℝ} (hkkt : IsDeviceMaxKKT dMin dMax L π d lamUpper lamLower)
    {x : ℝ} (hx : x ∈ Set.Icc dMin dMax) :
    U x - π * x ≤ U d - π * d := by
  obtain ⟨hd, hlu, hll, hstat, hcu, hcl⟩ := hkkt
  have hconc : U x - U d ≤ L d * (x - d) := h.sub_le_mul_sub hd hx
  have hLd : L d = π + lamUpper - lamLower := by linarith
  have hu_nonpos : lamUpper * (x - d) ≤ 0 := by
    have h1 : lamUpper * (x - d) = lamUpper * (x - dMax) + (dMax - d) * lamUpper := by ring
    rw [h1, hcu, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hlu (sub_nonpos.mpr hx.2)
  have hl_nonneg : 0 ≤ lamLower * (x - d) := by
    have h1 : lamLower * (x - d) = lamLower * (x - dMin) - (d - dMin) * lamLower := by ring
    rw [h1, hcl, sub_zero]
    exact mul_nonneg hll (sub_nonneg.mpr hx.1)
  have hprod : L d * (x - d) = π * (x - d) + lamUpper * (x - d) - lamLower * (x - d) := by
    rw [hLd]; ring
  linarith

/-- Price-responsive device consumption bundle `\bm{d}_i^y` at uniform price `y`. -/
def priceResponsiveDemand (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ)
    (y : ℝ) (i : ι) (k : κ) : ℝ :=
  optimalDeviceDemand (dMin i k) (dMax i k) (f i k) y

theorem priceResponsiveDemand_def (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ)
    (y : ℝ) (i : ι) (k : κ) :
    priceResponsiveDemand dMin dMax f y i k =
      optimalDeviceDemand (dMin i k) (dMax i k) (f i k) y := by rfl

/-- Member `i`'s optimal device consumption `d_{ik}^{\psi^*}(\pi^*)` under D-NEM. -/
noncomputable def dnemOptimalDemand (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) (i : ι) (k : κ) : ℝ :=
  optimalDeviceDemand (dMin i k) (dMax i k) (f i k) (dnemPrice S K πPlus πMinus dMin dMax f gS)

theorem dnemOptimalDemand_def (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) (i : ι) (k : κ) :
    dnemOptimalDemand S K πPlus πMinus dMin dMax f gS i k =
      optimalDeviceDemand (dMin i k) (dMax i k) (f i k)
        (dnemPrice S K πPlus πMinus dMin dMax f gS) := by rfl

theorem dnemOptimalDemand_eq_priceResponsiveDemand (S : Finset ι) (K : Finset κ)
    (πPlus πMinus : ℝ) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    dnemOptimalDemand S K πPlus πMinus dMin dMax f gS =
      priceResponsiveDemand dMin dMax f (dnemPrice S K πPlus πMinus dMin dMax f gS) := by rfl

/-- Member `i`'s optimal net consumption `z_i^{\psi^*}(\pi^*)` under D-NEM. -/
noncomputable def dnemOptimalNetConsumption (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  memberNetConsumption K
    (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g) i) (g i)

theorem dnemOptimalNetConsumption_def (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (g : ι → ℝ) (i : ι) :
    dnemOptimalNetConsumption S K πPlus πMinus dMin dMax f g i =
      memberNetConsumption K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g) i) (g i) := by
  rfl

/-- Member `i`'s maximum surplus `S_{i, S}^{\chi^*}(\bm{d}_i^{\psi^*}, z_i^{\psi^*})` under D-NEM
in coalition `S`. -/
noncomputable def dnemMemberSurplus (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  memberSurplus K (U i)
    (dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
    (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g) i) (g i)

theorem dnemMemberSurplus_def (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) (i : ι) :
    dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i =
      memberSurplus K (U i)
        (dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g) i) (g i) := by
  rfl

/-- Price-responsive demand is a feasible bundle whenever `\underline{d}_{ik} \le \overline{d}_{ik}`
for all `k \in K`. -/
theorem isFeasibleBundle_priceResponsiveDemand {K : Finset κ} {dMin dMax : ι → κ → ℝ}
    {f : ι → κ → ℝ → ℝ} {i : ι} (hd : ∀ k ∈ K, dMin i k ≤ dMax i k) (y : ℝ) :
    IsFeasibleBundle K (dMin i) (dMax i) (priceResponsiveDemand dMin dMax f y i) := by
  rw [isFeasibleBundle_iff]; exact fun k hk ↦ optimalDeviceDemand_mem_Icc (hd k hk) (f i k) y

/-- Price-responsive demand forms a feasible coalition consumption profile whenever
`\underline{d}_{ik} \le \overline{d}_{ik}` for all `i \in S, k \in K`. -/
theorem isFeasibleProfile_priceResponsiveDemand {S : Finset ι} {K : Finset κ}
    {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hd : ∀ i ∈ S, ∀ k ∈ K, dMin i k ≤ dMax i k) (y : ℝ) :
    IsFeasibleProfile S K dMin dMax (priceResponsiveDemand dMin dMax f y) := by
  rw [isFeasibleProfile_iff]; exact fun i hi ↦ isFeasibleBundle_priceResponsiveDemand (hd i hi) y

/-- D-NEM optimal demand is a feasible device bundle for member `i`. -/
theorem isFeasibleBundle_dnemOptimalDemand {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {i : ι}
    (hd : ∀ k ∈ K, dMin i k ≤ dMax i k) (gS : ℝ) :
    IsFeasibleBundle K (dMin i) (dMax i) (dnemOptimalDemand S K πPlus πMinus dMin dMax f gS i) :=
  isFeasibleBundle_priceResponsiveDemand hd (dnemPrice S K πPlus πMinus dMin dMax f gS)

/-- D-NEM optimal demand forms a feasible coalition profile under `IsConcaveCommunity`. -/
theorem isFeasibleProfile_dnemOptimalDemand {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (gS : ℝ) :
    IsFeasibleProfile S K dMin dMax (dnemOptimalDemand S K πPlus πMinus dMin dMax f gS) :=
  isFeasibleProfile_priceResponsiveDemand
    (fun _ hi _ hk ↦ (hreg.device hi hk).dMin_le_dMax) _

/-- Under a linear payment rule `P_i(z) = y \cdot z` with price `y \in [\pi^-, \pi^+]`, any feasible
bundle `d_i \in \mathcal{D}_i` satisfies
`U_i(d_i) - U_i(d_i^y) \le y (\bm{1}^\top d_i - \bm{1}^\top d_i^y)`. -/
theorem memberUtility_sub_priceResponsiveDemand_le {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ} {i : ι}
    (hreg : ∀ k ∈ K,
      IsConcaveDeviceUtility πMinus πPlus (dMin i k) (dMax i k) (U i k) (L i k) (f i k))
    {y : ℝ} (hy : y ∈ Set.Icc πMinus πPlus) {d_i : κ → ℝ}
    (hd_i : IsFeasibleBundle K (dMin i) (dMax i) d_i) :
    memberUtility K (U i) d_i - memberUtility K (U i) (priceResponsiveDemand dMin dMax f y i) ≤
      y * (memberConsumption K d_i -
        memberConsumption K (priceResponsiveDemand dMin dMax f y i)) := by
  rw [memberUtility_def, memberUtility_def, memberConsumption_def, memberConsumption_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [isFeasibleBundle_iff] at hd_i
  exact Finset.sum_le_sum fun k hk ↦
    utility_sub_optimalDeviceDemand_le (hreg k hk) hy (hd_i k hk)

/-- For any linear payment rule `P_i(z) = y \cdot z` with `y \in [\pi^-, \pi^+]`,
`priceResponsiveDemand dMin dMax f y i` solves member `i`'s lower-level surplus maximization
problem `IsOptimalMemberBundle`. -/
theorem isOptimalMemberBundle_priceResponsiveDemand {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ} {i : ι}
    (hreg : ∀ k ∈ K,
      IsConcaveDeviceUtility πMinus πPlus (dMin i k) (dMax i k) (U i k) (L i k) (f i k))
    {y : ℝ} (hy : y ∈ Set.Icc πMinus πPlus) (g_i : ℝ) :
    IsOptimalMemberBundle K (dMin i) (dMax i) (U i) (fun z ↦ y * z) g_i
      (priceResponsiveDemand dMin dMax f y i) := by
  rw [isOptimalMemberBundle_iff]
  refine ⟨isFeasibleBundle_priceResponsiveDemand (fun k hk ↦ (hreg k hk).dMin_le_dMax) y, ?_⟩
  intro d' hd'; rw [mem_feasibleBundles_iff] at hd'
  rw [memberSurplus_def, memberSurplus_def, memberNetConsumption_def, memberNetConsumption_def]
  linarith [memberUtility_sub_priceResponsiveDemand_le hreg hy hd']

/-- Under D-NEM, `dnemOptimalDemand` solves every member `i \in S`'s lower-level surplus
maximization problem. -/
theorem isOptimalMemberBundle_dnemOptimalDemand {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S)
    (gS g_i : ℝ) : IsOptimalMemberBundle K (dMin i) (dMax i) (U i)
      (dnemPayment S K πPlus πMinus dMin dMax f gS) g_i
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f gS i) := by
  have hpay : dnemPayment S K πPlus πMinus dMin dMax f gS =
      fun z ↦ dnemPrice S K πPlus πMinus dMin dMax f gS * z := by
    ext z; exact dnemPayment_def S K πPlus πMinus dMin dMax f gS z
  rw [hpay, dnemOptimalDemand_eq_priceResponsiveDemand]
  exact isOptimalMemberBundle_priceResponsiveDemand (fun _ hk ↦ hreg.device hi hk)
    (dnemPrice_mem_Icc S K hreg.piMin_le_piMax dMin dMax f gS) g_i

/-- Aggregate consumption of coalition `S` under `priceResponsiveDemand` at price `y` equals the
coalition threshold `f_S(y)`. -/
@[simp]
theorem coalitionConsumption_priceResponsiveDemand (S : Finset ι) (K : Finset κ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (y : ℝ) :
    coalitionConsumption S K (priceResponsiveDemand dMin dMax f y) =
      coalitionThreshold S K dMin dMax f y := by
  simp only [coalitionConsumption_def, memberConsumption_def, priceResponsiveDemand_def,
    coalitionThreshold_def]

/-- Aggregate consumption of coalition `S` under `dnemOptimalDemand` equals `f_S(\pi^*(g_S))`. -/
theorem coalitionConsumption_dnemOptimalDemand_eq_coalitionThreshold (S : Finset ι) (K : Finset κ)
    (πPlus πMinus : ℝ) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    coalitionConsumption S K (dnemOptimalDemand S K πPlus πMinus dMin dMax f gS) =
      coalitionThreshold S K dMin dMax f (dnemPrice S K πPlus πMinus dMin dMax f gS) := by
  rw [dnemOptimalDemand_eq_priceResponsiveDemand, coalitionConsumption_priceResponsiveDemand]

/-- Three-zone formula for aggregate community consumption `d_S^{\psi^*}(g_S)` under D-NEM. -/
theorem coalitionConsumption_dnemOptimalDemand {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) (gS : ℝ) :
    coalitionConsumption S K (dnemOptimalDemand S K πPlus πMinus dMin dMax f gS) =
      if gS < coalitionThreshold S K dMin dMax f πPlus then
        coalitionThreshold S K dMin dMax f πPlus
      else if gS ≤ coalitionThreshold S K dMin dMax f πMinus then gS
      else coalitionThreshold S K dMin dMax f πMinus := by
  rw [coalitionConsumption_dnemOptimalDemand_eq_coalitionThreshold]
  split_ifs with hlt hle
  · exact coalitionThreshold_dnemPrice_of_lt hlt
  · exact coalitionThreshold_dnemPrice_of_mem_Icc hπ hf_cont ⟨not_lt.mp hlt, hle⟩
  · exact coalitionThreshold_dnemPrice_of_gt (coalitionThreshold_le_of_le hπ hf_anti)
      (not_le.mp hle)

/-- Three-zone formula for aggregate community net consumption `z_S^{\psi^*}(g_S)` under D-NEM. -/
theorem coalitionNetConsumption_dnemOptimalDemand {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) (g : ι → ℝ) :
    coalitionNetConsumption S K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g =
      if coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus then
        coalitionThreshold S K dMin dMax f πPlus - coalitionGeneration S g
      else if coalitionGeneration S g ≤ coalitionThreshold S K dMin dMax f πMinus then 0
      else coalitionThreshold S K dMin dMax f πMinus - coalitionGeneration S g := by
  rw [coalitionNetConsumption_eq_sub,
    coalitionConsumption_dnemOptimalDemand hπ hf_cont hf_anti (coalitionGeneration S g)]
  split_ifs <;> ring

theorem coalitionNetConsumption_dnemOptimalDemand_of_lt {S : Finset ι} {K : Finset κ} {πPlus : ℝ}
    (πMinus : ℝ) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hg : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus) :
    coalitionNetConsumption S K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g =
      coalitionThreshold S K dMin dMax f πPlus - coalitionGeneration S g := by
  rw [coalitionNetConsumption_eq_sub, coalitionConsumption_dnemOptimalDemand_eq_coalitionThreshold,
    coalitionThreshold_dnemPrice_of_lt hg]

theorem coalitionNetConsumption_dnemOptimalDemand_pos_of_lt {S : Finset ι} {K : Finset κ}
    {πPlus : ℝ} (πMinus : ℝ) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hg : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus) :
    0 < coalitionNetConsumption S K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g := by
  rw [coalitionNetConsumption_dnemOptimalDemand_of_lt πMinus hg]; exact sub_pos.mpr hg

theorem coalitionNetConsumption_dnemOptimalDemand_of_mem_Icc {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus)) {g : ι → ℝ}
    (hg : coalitionGeneration S g ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus)) :
    coalitionNetConsumption S K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g = 0 := by
  rw [coalitionNetConsumption_eq_sub, coalitionConsumption_dnemOptimalDemand_eq_coalitionThreshold,
    coalitionThreshold_dnemPrice_of_mem_Icc hπ hf_cont hg, sub_self]

theorem coalitionNetConsumption_dnemOptimalDemand_of_gt {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hthresh : coalitionThreshold S K dMin dMax f πPlus ≤
      coalitionThreshold S K dMin dMax f πMinus)
    (hg : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g) :
    coalitionNetConsumption S K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g =
      coalitionThreshold S K dMin dMax f πMinus - coalitionGeneration S g := by
  rw [coalitionNetConsumption_eq_sub, coalitionConsumption_dnemOptimalDemand_eq_coalitionThreshold,
    coalitionThreshold_dnemPrice_of_gt hthresh hg]

theorem coalitionNetConsumption_dnemOptimalDemand_neg_of_gt {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hthresh : coalitionThreshold S K dMin dMax f πPlus ≤
      coalitionThreshold S K dMin dMax f πMinus)
    (hg : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g) :
    coalitionNetConsumption S K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g < 0 := by
  rw [coalitionNetConsumption_dnemOptimalDemand_of_gt hthresh hg]; exact sub_neg.mpr hg

/-- Characterization of member `i`'s D-NEM surplus in the net-consuming zone `g_S < f_S(\pi^+)`. -/
theorem dnemMemberSurplus_of_lt {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hg : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus) (i : ι) :
    dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i) -
        πPlus * (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) := by
  rw [dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def,
    dnemOptimalDemand_eq_priceResponsiveDemand, dnemPrice_of_lt hg, memberNetConsumption_def]

/-- Characterization of member `i`'s D-NEM surplus in the net-zero zone
`g_S \in [f_S(\pi^+), f_S(\pi^-)]`. -/
theorem dnemMemberSurplus_of_mem_Icc {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hg : coalitionGeneration S g ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus)) (i : ι) :
    dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i)
        (priceResponsiveDemand dMin dMax f
          (netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) i) -
        netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g) *
          (memberConsumption K
            (priceResponsiveDemand dMin dMax f
              (netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) i) - g i) := by
  rw [dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def,
    dnemOptimalDemand_eq_priceResponsiveDemand, dnemPrice_of_mem_Icc hg, memberNetConsumption_def]

/-- Characterization of member `i`'s D-NEM surplus in the net-producing zone `f_S(\pi^-) < g_S`. -/
theorem dnemMemberSurplus_of_gt {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {g : ι → ℝ}
    (hthresh : coalitionThreshold S K dMin dMax f πPlus ≤
      coalitionThreshold S K dMin dMax f πMinus)
    (hg : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g) (i : ι) :
    dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i) -
        πMinus * (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) - g i) := by
  rw [dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def,
    dnemOptimalDemand_eq_priceResponsiveDemand, dnemPrice_of_gt hthresh hg,
    memberNetConsumption_def]

/-- First-order surplus comparison between two linear prices `y_1, y_2` when
`y_1 \in [\pi^-, \pi^+]`. -/
theorem memberSurplus_priceResponsiveDemand_sub_ge {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ} {i : ι}
    (hreg : ∀ k ∈ K,
      IsConcaveDeviceUtility πMinus πPlus (dMin i k) (dMax i k) (U i k) (L i k) (f i k))
    {y₁ : ℝ} (hy₁ : y₁ ∈ Set.Icc πMinus πPlus) (y₂ g_i : ℝ) :
    (y₁ - y₂) * (g_i - memberConsumption K (priceResponsiveDemand dMin dMax f y₂ i)) ≤
      memberSurplus K (U i) (fun z ↦ y₁ * z) (priceResponsiveDemand dMin dMax f y₁ i) g_i -
        memberSurplus K (U i) (fun z ↦ y₂ * z) (priceResponsiveDemand dMin dMax f y₂ i) g_i := by
  have hfeas : IsFeasibleBundle K (dMin i) (dMax i) (priceResponsiveDemand dMin dMax f y₂ i) :=
    isFeasibleBundle_priceResponsiveDemand (fun k hk ↦ (hreg k hk).dMin_le_dMax) y₂
  have hutil := memberUtility_sub_priceResponsiveDemand_le hreg hy₁ hfeas
  rw [memberSurplus_def, memberSurplus_def, memberNetConsumption_def, memberNetConsumption_def]
  linarith

/-! ### `Optimization.satLin` bridge, measurability, and finite-measure Bochner integrability -/

section MeasurabilityAndIntegrability

open MeasureTheory

/-- Whenever `dMin ≤ dMax`, `optimalDeviceDemand dMin dMax f y` coincides with the canonical
saturated linear activation `Optimization.satLin dMin dMax (f y)`. -/
theorem optimalDeviceDemand_eq_satLin {dMin dMax : ℝ} (hd : dMin ≤ dMax) (f : ℝ → ℝ) (y : ℝ) :
    optimalDeviceDemand dMin dMax f y = Optimization.satLin dMin dMax (f y) := by
  rw [optimalDeviceDemand_def]
  rcases le_total (f y) dMin with h1 | h1
  · rw [min_eq_left (h1.trans hd), max_eq_left h1, Optimization.satLin_of_le_left hd h1]
  · rcases le_total (f y) dMax with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, Optimization.satLin_of_mem_Icc h1 h2]
    · rw [min_eq_right h2, max_eq_right hd, Optimization.satLin_of_right_le h2]

/-- The D-NEM community price `\pi^*(g_S)` is Borel measurable on `\mathbb{R}`. -/
theorem measurable_dnemPrice {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) :
    Measurable (dnemPrice S K πPlus πMinus dMin dMax f) :=
  (antitone_dnemPrice hπ hf_cont hf_anti).measurable

private def clampPrice (πMin πMax y : ℝ) : ℝ := max πMin (min y πMax)

private lemma clampPrice_mem_Icc {πMin πMax : ℝ} (hπ : πMin ≤ πMax) (y : ℝ) :
    clampPrice πMin πMax y ∈ Set.Icc πMin πMax :=
  ⟨le_max_left _ _, max_le hπ (min_le_right _ _)⟩

private lemma clampPrice_eq_self {πMin πMax y : ℝ} (hy : y ∈ Set.Icc πMin πMax) :
    clampPrice πMin πMax y = y := by
  rw [clampPrice, min_eq_left hy.2, max_eq_right hy.1]

private lemma continuous_clampPrice (πMin πMax : ℝ) : Continuous (clampPrice πMin πMax) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma continuous_optimalDeviceDemand_clamp {πMin πMax dMin dMax : ℝ} {f : ℝ → ℝ}
    (hπ : πMin ≤ πMax) (hf : ContinuousOn f (Set.Icc πMin πMax)) :
    Continuous (fun y ↦ optimalDeviceDemand dMin dMax f (clampPrice πMin πMax y)) :=
  (continuousOn_optimalDeviceDemand hf).comp_continuous (continuous_clampPrice πMin πMax)
    (clampPrice_mem_Icc hπ)

/-- For every community device `(i, k) \in S \times K`, `dnemOptimalDemand` is Borel measurable in
aggregate generation `g_S`. -/
theorem measurable_dnemOptimalDemand {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    {i : ι} (hi : i ∈ S) {k : κ} (hk : k ∈ K) :
    Measurable (fun gS ↦ dnemOptimalDemand S K πPlus πMinus dMin dMax f gS i k) := by
  have hfun : (fun gS ↦ dnemOptimalDemand S K πPlus πMinus dMin dMax f gS i k) =
      fun gS ↦ optimalDeviceDemand (dMin i k) (dMax i k) (f i k)
        (clampPrice πMinus πPlus (dnemPrice S K πPlus πMinus dMin dMax f gS)) := by
    ext gS
    rw [dnemOptimalDemand_def, clampPrice_eq_self (dnemPrice_mem_Icc S K hπ dMin dMax f gS)]
  rw [hfun]
  exact (continuous_optimalDeviceDemand_clamp hπ (hf_cont i hi k hk)).measurable.comp
    (measurable_dnemPrice hπ dMin dMax hf_cont hf_anti)

private lemma measurable_utility_dnemOptimalDemand {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    {i : ι} (hi : i ∈ S) {k : κ} (hk : k ∈ K) :
    Measurable (fun gS ↦ U i k (dnemOptimalDemand S K πPlus πMinus dMin dMax f gS i k)) := by
  have hdev := hreg.device hi hk
  have hcont : Continuous fun y ↦ U i k (optimalDeviceDemand (dMin i k) (dMax i k) (f i k)
      (clampPrice πMinus πPlus y)) :=
    hdev.contDiffOn.continuousOn.comp_continuous
      (continuous_optimalDeviceDemand_clamp hreg.piMin_le_piMax hdev.continuousOn_invMarginal)
      fun y ↦ optimalDeviceDemand_mem_Icc hdev.dMin_le_dMax _ _
  have hfun : (fun gS ↦ U i k (dnemOptimalDemand S K πPlus πMinus dMin dMax f gS i k)) =
      fun gS ↦ U i k (optimalDeviceDemand (dMin i k) (dMax i k) (f i k)
        (clampPrice πMinus πPlus (dnemPrice S K πPlus πMinus dMin dMax f gS))) := by
    ext gS
    rw [dnemOptimalDemand_def,
      clampPrice_eq_self (dnemPrice_mem_Icc S K hreg.piMin_le_piMax dMin dMax f gS)]
  rw [hfun]
  exact hcont.measurable.comp (measurable_dnemPrice hreg.piMin_le_piMax dMin dMax
    (fun _ hj _ hl ↦ (hreg.device hj hl).continuousOn_invMarginal)
    (fun _ hj _ hl ↦ (hreg.device hj hl).antitoneOn_invMarginal))

private lemma exists_bound_memberUtility_Icc {K : Finset κ} {dMin_i dMax_i : κ → ℝ}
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

/-- Under a finite measure `\mu` and `\mu`-integrable member renewable generations `g_i`
(`i \in S`), each member's D-NEM equilibrium surplus `dnemMemberSurplus` is `\mu`-integrable. -/
theorem integrable_dnemMemberSurplus {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    {g : Ω → ι → ℝ} (hg_int : ∀ i ∈ S, Integrable (fun ω ↦ g ω i) μ)
    {i : ι} (hi : i ∈ S) :
    Integrable (fun ω ↦ dnemMemberSurplus S K πPlus πMinus dMin dMax U f (g ω) i) μ := by
  have hgS_int : Integrable (fun ω ↦ coalitionGeneration S (g ω)) μ := by
    simpa only [coalitionGeneration_def] using integrable_finsetSum S hg_int
  have hgS_aem : AEMeasurable (fun ω ↦ coalitionGeneration S (g ω)) μ :=
    hgS_int.aestronglyMeasurable.aemeasurable
  have hπ_meas : Measurable (dnemPrice S K πPlus πMinus dMin dMax f) :=
    measurable_dnemPrice hreg.piMin_le_piMax dMin dMax
      (fun _ hj _ hk ↦ (hreg.device hj hk).continuousOn_invMarginal)
      (fun _ hj _ hk ↦ (hreg.device hj hk).antitoneOn_invMarginal)
  have hπ_aem : AEStronglyMeasurable
      (fun ω ↦ dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω))) μ :=
    (hπ_meas.comp_aemeasurable hgS_aem).aestronglyMeasurable
  have hutil_aem : AEStronglyMeasurable (fun ω ↦ memberUtility K (U i)
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)) i)) μ := by
    simp_rw [memberUtility_def]
    exact Finset.aestronglyMeasurable_fun_sum K fun k hk ↦
      ((measurable_utility_dnemOptimalDemand hreg hi hk).comp_aemeasurable
        hgS_aem).aestronglyMeasurable
  have hcons_aem : AEStronglyMeasurable (fun ω ↦ memberConsumption K
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)) i)) μ := by
    simp_rw [memberConsumption_def]
    exact Finset.aestronglyMeasurable_fun_sum K fun k hk ↦
      ((measurable_dnemOptimalDemand hreg.piMin_le_piMax dMin dMax
        (fun _ hj _ hl ↦ (hreg.device hj hl).continuousOn_invMarginal)
        (fun _ hj _ hl ↦ (hreg.device hj hl).antitoneOn_invMarginal) hi hk).comp_aemeasurable
        hgS_aem).aestronglyMeasurable
  have haesm : AEStronglyMeasurable
      (fun ω ↦ dnemMemberSurplus S K πPlus πMinus dMin dMax U f (g ω) i) μ := by
    simp_rw [dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def, memberNetConsumption_def]
    exact hutil_aem.sub (hπ_aem.mul (hcons_aem.sub (hg_int i hi).aestronglyMeasurable))
  obtain ⟨C_U, _, hCU⟩ := exists_bound_memberUtility_Icc
    (fun k hk ↦ (hreg.device hi hk).dMin_le_dMax)
    (fun k hk ↦ (hreg.device hi hk).contDiffOn.continuousOn)
  let M : ℝ := max |πMinus| |πPlus|
  let C_d : ℝ := ∑ k ∈ K, max |dMin i k| |dMax i k|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hdom : Integrable (fun ω ↦ (C_U + M * C_d) + M * ‖g ω i‖) μ :=
    (integrable_const _).add ((hg_int i hi).norm.const_mul M)
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [dnemMemberSurplus_def, memberSurplus_def, dnemPayment_def, memberNetConsumption_def,
    Real.norm_eq_abs]
  have hd_mem : ∀ k ∈ K, dnemOptimalDemand S K πPlus πMinus dMin dMax f
      (coalitionGeneration S (g ω)) i k ∈ Set.Icc (dMin i k) (dMax i k) :=
    fun k hk ↦ optimalDeviceDemand_mem_Icc (hreg.device hi hk).dMin_le_dMax _ _
  have hπ_mem := dnemPrice_mem_Icc S K hreg.piMin_le_piMax dMin dMax f
    (coalitionGeneration S (g ω))
  have hπ_abs : |dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω))| ≤ M :=
    abs_le.mpr
      ⟨by linarith [neg_abs_le πMinus, hπ_mem.1, le_max_left (|πMinus|) (|πPlus|)],
        by linarith [le_abs_self πPlus, hπ_mem.2, le_max_right (|πMinus|) (|πPlus|)]⟩
  have hcons_abs : |memberConsumption K (dnemOptimalDemand S K πPlus πMinus dMin dMax f
      (coalitionGeneration S (g ω)) i)| ≤ C_d := by
    rw [memberConsumption_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hmk := hd_mem k hk
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (dMin i k), hmk.1, le_max_left (|dMin i k|) (|dMax i k|)],
        by linarith [le_abs_self (dMax i k), hmk.2, le_max_right (|dMin i k|) (|dMax i k|)]⟩
  have hutil_abs := hCU _ hd_mem
  calc
    |memberUtility K (U i) (dnemOptimalDemand S K πPlus πMinus dMin dMax f
          (coalitionGeneration S (g ω)) i) -
        dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)) *
          (memberConsumption K (dnemOptimalDemand S K πPlus πMinus dMin dMax f
            (coalitionGeneration S (g ω)) i) - g ω i)|
      ≤ |memberUtility K (U i) (dnemOptimalDemand S K πPlus πMinus dMin dMax f
            (coalitionGeneration S (g ω)) i)| +
          |dnemPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S (g ω)) *
            (memberConsumption K (dnemOptimalDemand S K πPlus πMinus dMin dMax f
              (coalitionGeneration S (g ω)) i) - g ω i)| := abs_sub _ _
    _ ≤ C_U + M * (C_d + ‖g ω i‖) := by
      refine add_le_add hutil_abs ?_
      rw [abs_mul]
      refine mul_le_mul hπ_abs ((abs_sub _ _).trans (add_le_add hcons_abs ?_))
        (abs_nonneg _) hM_nn
      rw [Real.norm_eq_abs]
    _ = (C_U + M * C_d) + M * ‖g ω i‖ := by ring

end MeasurabilityAndIntegrability

/-! ### Source discrepancy disproofs (`AppProofs/Equilibrium_proof`,
`IndRationality_ProofPayment`) -/

section SourceErrata

/-- Reversed-sign device KKT stationarity written in `AppProofs/Equilibrium_proof.tex` lines 14
and 18 (`L d - \pi + \overline{\lambda} - \underline{\lambda} = 0` instead of
`L d - \pi - \overline{\lambda} + \underline{\lambda} = 0`). -/
def IsDeviceMaxKKTReversed (dMin dMax : ℝ) (L : ℝ → ℝ) (π d lamUpper lamLower : ℝ) : Prop :=
  d ∈ Set.Icc dMin dMax ∧ 0 ≤ lamUpper ∧ 0 ≤ lamLower ∧
    L d - π + lamUpper - lamLower = 0 ∧
    (dMax - d) * lamUpper = 0 ∧ (d - dMin) * lamLower = 0

/-- Whenever `dMin < dMax` and `\pi < L(dMax)`, the upper-bound maximizer `dMax` admits **no**
non-negative KKT multipliers satisfying the reversed-sign stationarity `IsDeviceMaxKKTReversed`. -/
theorem not_exists_isDeviceMaxKKTReversed_of_lt_marginal_dMax {dMin dMax π : ℝ} {L : ℝ → ℝ}
    (hd : dMin < dMax) (hL : π < L dMax) :
    ¬ ∃ lamUpper lamLower : ℝ, IsDeviceMaxKKTReversed dMin dMax L π dMax lamUpper lamLower := by
  rintro ⟨lamUpper, lamLower, _, hlu, _, hstat, _, hcl⟩
  have hne : dMax - dMin ≠ 0 := sub_ne_zero.mpr hd.ne'
  have hll0 : lamLower = 0 := (mul_eq_zero.mp hcl).resolve_left hne
  linarith

/-- Concrete Case-1 disproof of `AppProofs/Equilibrium_proof.tex` lines 14 and 18: for a valid
quadratic `IsConcaveDeviceUtility` instance where upper consumption bound `dMax = 1` binds
strictly (`\pi = 1/2 < 1 = L(1)`), the true surplus maximizer `optimalDeviceDemand` satisfies
`IsDeviceMaxKKT` (the corrected sign) yet has no multipliers for `IsDeviceMaxKKTReversed`, while
`IsDeviceMaxKKTReversed` is instead satisfied by the strict minimizer `dMin = 0`. -/
theorem exists_not_isDeviceMaxKKTReversed_optimalDeviceDemand :
    ∃ (πMin πMax dMin dMax π : ℝ) (U L f : ℝ → ℝ),
      IsConcaveDeviceUtility πMin πMax dMin dMax U L f ∧
      π ∈ Set.Icc πMin πMax ∧
      (∃ lamUpper lamLower : ℝ,
        IsDeviceMaxKKT dMin dMax L π (optimalDeviceDemand dMin dMax f π) lamUpper lamLower) ∧
      (¬ ∃ lamUpper lamLower : ℝ,
        IsDeviceMaxKKTReversed dMin dMax L π
          (optimalDeviceDemand dMin dMax f π) lamUpper lamLower) ∧
      (∃ lamUpper lamLower : ℝ, IsDeviceMaxKKTReversed dMin dMax L π dMin lamUpper lamLower) ∧
      U dMin - π * dMin <
        U (optimalDeviceDemand dMin dMax f π) - π * optimalDeviceDemand dMin dMax f π := by
  let U : ℝ → ℝ := fun d ↦ 2 * d - 1 / 2 * d ^ 2
  let L : ℝ → ℝ := fun d ↦ 2 - d
  let f : ℝ → ℝ := fun y ↦ 2 - y
  have hreg : IsConcaveDeviceUtility (1 / 5) (1 / 2) 0 1 U L f := by
    have hq := isConcaveDeviceUtility_quadratic (1 / 5) (1 / 2) 0 1 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU : (fun d : ℝ ↦ 2 * d - 1 / 2 * 1 * d ^ 2) = U := funext fun d ↦ by dsimp [U]; ring
    have hL : (fun d : ℝ ↦ 2 - 1 * d) = L := funext fun d ↦ by dsimp [L]; ring
    have hf : (fun y : ℝ ↦ (2 - y) / 1) = f := funext fun y ↦ by dsimp [f]; ring
    rwa [hU, hL, hf] at hq
  have hopt : optimalDeviceDemand 0 1 f (1 / 2) = 1 :=
    optimalDeviceDemand_of_gt (by norm_num) (by norm_num [f])
  refine ⟨1 / 5, 1 / 2, 0, 1, 1 / 2, U, L, f, hreg, ⟨by norm_num, by norm_num⟩,
    exists_isDeviceMaxKKT_optimalDeviceDemand hreg ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [hopt]
    exact not_exists_isDeviceMaxKKTReversed_of_lt_marginal_dMax (by norm_num) (by norm_num [L])
  · refine ⟨0, 3 / 2, ⟨le_rfl, by norm_num⟩, le_rfl, by norm_num, by norm_num [L], by norm_num,
      by norm_num⟩
  · rw [hopt]
    norm_num [U]

/-- Case-1 disproof of `AppProofs/IndRationality_ProofPayment.tex` line 16: the paper asserts
`\partial P_i^{\chi^*} / \partial z_i = \pi^* > 0` under Axiom `\ref{ax:monotonicity}`, whereas
standing assumptions `0 \le \pi^- \le \pi^+` permit `\pi^- = 0` and thus `dnemPrice = 0`. -/
theorem exists_dnemPrice_eq_zero_of_piMinus_zero :
    ∃ (dMin dMax : Fin 1 → Fin 1 → ℝ) (U L f : Fin 1 → Fin 1 → ℝ → ℝ) (g : Fin 1 → ℝ),
      IsConcaveCommunity (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
        0 (1 / 2) dMin dMax U L f ∧
      dnemPrice (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
        (1 / 2) 0 dMin dMax f (coalitionGeneration (Finset.univ : Finset (Fin 1)) g) = 0 := by
  let dMin : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let dMax : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let U : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ d ↦ 2 * d - 1 / 2 * d ^ 2
  let L : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ d ↦ 2 - d
  let f : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ y ↦ 2 - y
  have hreg : IsConcaveCommunity (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
      0 (1 / 2) dMin dMax U L f := by
    rw [isConcaveCommunity_iff]
    refine ⟨le_rfl, by norm_num, fun _ _ _ _ ↦ ?_⟩
    have hq := isConcaveDeviceUtility_quadratic 0 (1 / 2) 0 1 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU : (fun d : ℝ ↦ 2 * d - 1 / 2 * 1 * d ^ 2) = fun d ↦ 2 * d - 1 / 2 * d ^ 2 :=
      funext fun d ↦ by ring
    have hL : (fun d : ℝ ↦ 2 - 1 * d) = fun d ↦ 2 - d := funext fun d ↦ by ring
    have hf : (fun y : ℝ ↦ (2 - y) / 1) = fun y ↦ 2 - y := funext fun y ↦ by ring
    rwa [hU, hL, hf] at hq
  refine ⟨dMin, dMax, U, L, f, fun _ ↦ 2, hreg, ?_⟩
  refine dnemPrice_of_gt_of_antitoneOn (by norm_num)
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) ?_
  rw [coalitionThreshold_def, coalitionGeneration_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, optimalDeviceDemand_def,
    dMin, dMax, f]
  norm_num

/-- Refutation of the reversed price chain `\pi^+ \le \pi^z \le \pi^-` written in
`AppProofs/IndRationality_ProofPayment.tex` lines 141 and 175 and
`AppProofs/GrpRationality_Proof.tex` line 136 whenever `\pi^- < \pi^+`. -/
theorem not_piPlus_le_netZeroPrice_le_piMinus {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus < πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    ¬ (πPlus ≤ netZeroPrice S K πPlus πMinus dMin dMax f gS ∧
      netZeroPrice S K πPlus πMinus dMin dMax f gS ≤ πMinus) := by
  rintro ⟨h1, h2⟩
  exact hπ.not_ge (h1.trans h2)

end SourceErrata

end Papers.arxiv_2306_13677

end
