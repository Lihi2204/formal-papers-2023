module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrian Agustin and Xavier Mestre, "Near-Field Beamfocusing with Polarized Antennas",
arXiv:2311.18334 (v1), https://arxiv.org/abs/2311.18334. Original paper copyright (c) 2023
Adrian Agustin and Xavier Mestre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.InformationTheory.MimoCapacity.Waterfilling
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2311_18334.ApproxEigenvalues
public import Papers.arxiv_2311_18334.GramianRank
public import Papers.arxiv_2311_18334.SystemModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2311_18334.ContinuumLimits

/-!
# Canonical Water-Filling Capacity, Spatial DoF, and High-SNR Asymptotics

This module formalizes Section IV (optimal ULA size, water-filling achievable rate, spatial degrees
of freedom, high-SNR capacity decomposition, and antenna-separation optimization) of Agustin and
Mestre, *Near-Field Beamfocusing with Polarized Antennas* (`arXiv:2311.18334v1`, 2023), built on
the canonical water-filling carrier `InformationTheory.waterfillCapacity` and standard Lean axioms
only.

## Main declarations

* Canonical water-filling permutation invariance and spectral links:
  `Papers.«arxiv-2311.18334».waterfillTotalPower_comp_equiv`,
  `Papers.«arxiv-2311.18334».waterfillLevel_comp_equiv`,
  `Papers.«arxiv-2311.18334».waterfillCapacity_comp_equiv`,
  `Papers.«arxiv-2311.18334».waterfillCapacity_channelGramian_three_three`,
  `Papers.«arxiv-2311.18334».waterfillCapacity_channelGramian_three_two`,
  `Papers.«arxiv-2311.18334».waterfillCapacity_channelGramian_two_two`,
  `Papers.«arxiv-2311.18334».waterfillLevel_eq_of_large_snr`,
  `Papers.«arxiv-2311.18334».waterfillCapacity_eq_sum_logb_of_large_snr`.
* Spatial degrees of freedom (`eq:dof`, both `/ log₂ ρ` and literal `log (2^C) / log ρ` forms):
  `Papers.«arxiv-2311.18334».tendsto_waterfillDoF_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillDoF_log_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_three_three_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_three_two_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_two_two_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_three_three_zero_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_three_two_zero_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_three_three_log_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_three_two_log_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_two_two_log_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_three_three_zero_log_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_nearFieldDoF_three_two_zero_log_atTop`.
* Erratum 2 (`[z]^+` positive-part typography) and unit-power KKT water-filling equivalence:
  `Papers.«arxiv-2311.18334».posPart`, `Papers.«arxiv-2311.18334».printedPosPart`,
  `Papers.«arxiv-2311.18334».achievableRate`, `Papers.«arxiv-2311.18334».printedAchievableRate`,
  `Papers.«arxiv-2311.18334».printedAchievableRate_eq_zero_of_le`,
  `Papers.«arxiv-2311.18334».exists_pos_printedAchievableRate_eq_zero`,
  `Papers.«arxiv-2311.18334».achievableRate_eq_waterfill_form`,
  `Papers.«arxiv-2311.18334».waterfillCapacity_eq_unitPower_achievableRate`.
* High-SNR capacity asymptotics (`lm:Capacity_highSNR`) and exact channel Gramian convergence:
  `Papers.«arxiv-2311.18334».equalPowerRate`, `Papers.«arxiv-2311.18334».baseRate3x3`,
  `Papers.«arxiv-2311.18334».baseRate3x2`, `Papers.«arxiv-2311.18334».baseRate2x2`,
  `Papers.«arxiv-2311.18334».highSnrRate3x3_eq_baseRate3x3_add_alpha3x3`,
  `Papers.«arxiv-2311.18334».highSnrRate3x2_eq_baseRate3x2_add_alpha3x2`,
  `Papers.«arxiv-2311.18334».highSnrRate2x2_eq_baseRate2x2_add_alpha2x2`,
  `Papers.«arxiv-2311.18334».equalPowerRate_le_waterfillCapacity`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity3x3_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity3x2_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity2x2_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_equalPowerRate3x3_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_equalPowerRate3x2_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_equalPowerRate2x2_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_sub_equalPowerRate_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_channelGramian3x3_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_channelGramian3x2_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_channelGramian2x2_sub_highSnr_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_sum_logb_gramian3x3Diag_div_approxEig3x3Vec_seq`,
  `Papers.«arxiv-2311.18334».tendsto_sum_logb_gramian3x2Diag_div_approxEig3x2Vec_seq`,
  `Papers.«arxiv-2311.18334».tendsto_sum_logb_gramian2x2Diag_div_approxEig2x2Vec_seq`.
* Erratum 3 (`alpha2x2` at `0` and limit as `ε → 0⁺`) and optimal spacing / ULA length:
  `Papers.«arxiv-2311.18334».alpha2x2_zero`, `Papers.«arxiv-2311.18334».alpha2x2_zero_ne_zero`,
  `Papers.«arxiv-2311.18334».tendsto_alpha2x2_zero`,
  `Papers.«arxiv-2311.18334».tendsto_alpha2x2_raw_nhdsWithin_zero`,
  `Papers.«arxiv-2311.18334».strictAntiOn_alpha2x2`,
  `Papers.«arxiv-2311.18334».alpha2x2_lt_alpha2x2_zero`,
  `Papers.«arxiv-2311.18334».alpha2x2_lt_six_of_pos`,
  `Papers.«arxiv-2311.18334».optimalSpacing`, `Papers.«arxiv-2311.18334».ulaLength`,
  `Papers.«arxiv-2311.18334».apertureRatio_optimalSpacing`,
  `Papers.«arxiv-2311.18334».ulaLength_optimalSpacing`,
  `Papers.«arxiv-2311.18334».ulaLength_reported_optima`.

## Source correspondence

* Section IV water-filling rate & `[z]^+` erratum -> `posPart`, `printedPosPart`,
  `achievableRate`, `printedAchievableRate`, `printedAchievableRate_eq_zero_of_le`,
  `exists_pos_printedAchievableRate_eq_zero`, `achievableRate_eq_waterfill_form`,
  `waterfillCapacity_eq_unitPower_achievableRate`
* `eq:dof` -> `tendsto_waterfillDoF_atTop`, `tendsto_waterfillDoF_log_atTop`,
  `tendsto_nearFieldDoF_three_three_atTop`–`tendsto_nearFieldDoF_three_two_zero_atTop`,
  `tendsto_nearFieldDoF_three_three_log_atTop`–`tendsto_nearFieldDoF_three_two_zero_log_atTop`
* `lm:Capacity_highSNR`, `eq:Capacity_highSNR`, `eq:alpha_3x3`–`eq:alpha_2x2` ->
  `baseRate3x3`, `baseRate3x2`, `baseRate2x2`,
  `highSnrRate3x3_eq_baseRate3x3_add_alpha3x3`–`highSnrRate2x2_eq_baseRate2x2_add_alpha2x2`,
  `tendsto_waterfillCapacity3x3_sub_highSnr_atTop`–`tendsto_waterfillCapacity2x2_sub_highSnr_atTop`,
  `tendsto_equalPowerRate3x3_sub_highSnr_atTop`–`tendsto_equalPowerRate2x2_sub_highSnr_atTop`,
  `tendsto_waterfillCapacity_channelGramian3x3_sub_highSnr_atTop`–
  `tendsto_waterfillCapacity_channelGramian2x2_sub_highSnr_atTop`,
  `tendsto_sum_logb_gramian3x3Diag_div_approxEig3x3Vec_seq`–
  `tendsto_sum_logb_gramian2x2Diag_div_approxEig2x2Vec_seq`,
  `alpha2x2_zero`, `alpha2x2_zero_ne_zero`, `tendsto_alpha2x2_zero`,
  `tendsto_alpha2x2_raw_nhdsWithin_zero`, `strictAntiOn_alpha2x2`, `alpha2x2_lt_six_of_pos`
* `eq:op_sep_antenna`, Section V-B ULA length -> `optimalSpacing`, `ulaLength`,
  `apertureRatio_optimalSpacing`, `ulaLength_optimalSpacing`, `ulaLength_reported_optima`
-/

public section

namespace Papers.arxiv_2311_18334

open scoped BigOperators Matrix

/-! ### Part 1: Canonical water-filling permutation invariance, spectral links, and high-SNR form -/

/-- Total water-filling power is invariant under permuting the subchannel gains. -/
theorem waterfillTotalPower_comp_equiv {k : ℕ} (g : Fin k → ℝ) (e : Fin k ≃ Fin k) (ν : ℝ) :
    InformationTheory.waterfillTotalPower (g ∘ e) ν =
      InformationTheory.waterfillTotalPower g ν := by
  rw [InformationTheory.waterfillTotalPower_def, InformationTheory.waterfillTotalPower_def]
  exact Equiv.sum_comp e (fun i ↦ InformationTheory.waterfillPower ν (g i))

/-- The canonical water-filling level is invariant under permuting the subchannel gains. -/
theorem waterfillLevel_comp_equiv {k : ℕ} (g : Fin k → ℝ) (e : Fin k ≃ Fin k) (snr : ℝ) :
    InformationTheory.waterfillLevel (g ∘ e) snr = InformationTheory.waterfillLevel g snr := by
  by_cases hsnr : 0 < snr
  · by_cases hg : ∃ i : Fin k, 0 < g i
    · refine InformationTheory.waterfillLevel_unique (g ∘ e) hsnr ?_
      rw [waterfillTotalPower_comp_equiv,
        InformationTheory.waterfillTotalPower_waterfillLevel g hg hsnr]
    · push Not at hg
      have hge : ∀ i : Fin k, (g ∘ e) i ≤ 0 := fun i ↦ hg (e i)
      rw [InformationTheory.waterfillLevel_eq_zero_of_nonpos_gains hge snr,
        InformationTheory.waterfillLevel_eq_zero_of_nonpos_gains hg snr]
  · push Not at hsnr
    rw [InformationTheory.waterfillLevel_of_nonpos _ hsnr,
      InformationTheory.waterfillLevel_of_nonpos _ hsnr]

/-- Canonical water-filling capacity is invariant under permuting the subchannel gains. -/
theorem waterfillCapacity_comp_equiv {k : ℕ} (g : Fin k → ℝ) (e : Fin k ≃ Fin k) (snr : ℝ) :
    InformationTheory.waterfillCapacity (g ∘ e) snr =
      InformationTheory.waterfillCapacity g snr := by
  rw [InformationTheory.waterfillCapacity_def, InformationTheory.waterfillCapacity_def,
    waterfillLevel_comp_equiv]
  exact Equiv.sum_comp e (fun i ↦
    Real.logb 2 (1 + InformationTheory.waterfillPower
      (InformationTheory.waterfillLevel g snr) (g i) * g i))

/-- Spectral link for $(3, 3)$: the canonical water-filling capacity of the Hermitian eigenvalues of
$\mathbf{W}^{3 \times 3}$ equals the water-filling capacity of `gramian3x3Diag`. -/
theorem waterfillCapacity_channelGramian_three_three
    (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (ρ : ℝ) :
    InformationTheory.waterfillCapacity
        (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues ρ =
      InformationTheory.waterfillCapacity (gramian3x3Diag M η lam Δ_T D) ρ := by
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_channelGramian_three_three M η lam Δ_T hD
  rw [← he, waterfillCapacity_comp_equiv]

/-- Spectral link for $(3, 2)$: the canonical water-filling capacity of the Hermitian eigenvalues of
$\mathbf{W}^{3 \times 2}$ equals the water-filling capacity of `gramian3x2Diag`. -/
theorem waterfillCapacity_channelGramian_three_two
    (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (ρ : ℝ) :
    InformationTheory.waterfillCapacity
        (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues ρ =
      InformationTheory.waterfillCapacity (gramian3x2Diag M η lam Δ_T D) ρ := by
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_channelGramian_three_two M η lam Δ_T hD
  rw [← he, waterfillCapacity_comp_equiv]

/-- Spectral link for $(2, 2)$: the canonical water-filling capacity of the Hermitian eigenvalues of
$\mathbf{W}^{2 \times 2}$ equals the water-filling capacity of `gramian2x2Diag`. -/
theorem waterfillCapacity_channelGramian_two_two
    (M : ℕ) (η lam Δ_T : ℝ) {D : ℝ} (hD : 0 < D) (ρ : ℝ) :
    InformationTheory.waterfillCapacity
        (channelGramian_isHermitian M 2 2 (by decide) (by decide) η lam Δ_T D).eigenvalues ρ =
      InformationTheory.waterfillCapacity (gramian2x2Diag M η lam Δ_T D) ρ := by
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_channelGramian_two_two M η lam Δ_T hD
  rw [← he, waterfillCapacity_comp_equiv]

/-- Exact high-SNR water-filling level: when all strictly positive modes
$S = \{i : g_i > 0\}$ are active at the candidate water-level
$\nu^* = (\rho + \sum_{i \in S} g_i^{-1}) / |S|$, the canonical water-filling level equals
$\nu^*$. -/
theorem waterfillLevel_eq_of_large_snr {k : ℕ} {g : Fin k → ℝ}
    (hS : (Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hν : ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i),
      (g i)⁻¹ ≤
        (ρ + ∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i), (g j)⁻¹) /
          ((Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).card : ℝ)) :
    InformationTheory.waterfillLevel g ρ =
      (ρ + ∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i), (g j)⁻¹) /
        ((Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).card : ℝ) := by
  set S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < g i)
  set ν_star : ℝ := (ρ + ∑ j ∈ S, (g j)⁻¹) / (S.card : ℝ)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  refine InformationTheory.waterfillLevel_unique g hρ ?_
  rw [InformationTheory.waterfillTotalPower_def]
  have hterm : ∀ i : Fin k,
      InformationTheory.waterfillPower ν_star (g i) =
        if i ∈ S then ν_star - (g i)⁻¹ else 0 := fun i ↦ by
    by_cases hi : i ∈ S
    · have hgi : 0 < g i := (Finset.mem_filter.mp hi).2
      simp only [hi, ↓reduceIte, InformationTheory.waterfillPower_def, hgi,
        max_eq_left (sub_nonneg.mpr (hν i hi))]
    · have hgi : g i ≤ 0 := by
        have hnot : ¬ (0 < g i) := fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
        exact le_of_not_gt hnot
      simp only [hi, ↓reduceIte, InformationTheory.waterfillPower_eq_zero_of_nonpos hgi]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  dsimp only [ν_star]
  rw [mul_div_cancel₀ _ hS_pos.ne', add_sub_cancel_right]

/-- Exact high-SNR water-filling capacity formula: whenever all strictly positive modes
$S = \{i : g_i > 0\}$ are active at $\nu^* = (\rho + \sum_{i \in S} g_i^{-1}) / |S|$,
`InformationTheory.waterfillCapacity g ρ = ∑ i ∈ S, Real.logb 2 (g i * ν_star)`. -/
theorem waterfillCapacity_eq_sum_logb_of_large_snr {k : ℕ} {g : Fin k → ℝ}
    (hS : (Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hν : ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i),
      (g i)⁻¹ ≤
        (ρ + ∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i), (g j)⁻¹) /
          ((Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).card : ℝ)) :
    InformationTheory.waterfillCapacity g ρ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i),
        Real.logb 2 (g i *
          ((ρ + ∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i), (g j)⁻¹) /
            ((Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).card : ℝ))) := by
  set S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < g i)
  set ν_star : ℝ := (ρ + ∑ j ∈ S, (g j)⁻¹) / (S.card : ℝ)
  have hlev : InformationTheory.waterfillLevel g ρ = ν_star :=
    waterfillLevel_eq_of_large_snr hS hρ hν
  rw [InformationTheory.waterfillCapacity_def, hlev]
  have hterm : ∀ i : Fin k,
      Real.logb 2 (1 + InformationTheory.waterfillPower ν_star (g i) * g i) =
        if i ∈ S then Real.logb 2 (g i * ν_star) else 0 := fun i ↦ by
    by_cases hi : i ∈ S
    · have hgi : 0 < g i := (Finset.mem_filter.mp hi).2
      simp only [hi, ↓reduceIte, InformationTheory.waterfillPower_def, hgi,
        max_eq_left (sub_nonneg.mpr (hν i hi))]
      congr 1
      field_simp [hgi.ne']
      ring
    · have hgi : g i ≤ 0 := by
        have hnot : ¬ (0 < g i) := fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
        exact le_of_not_gt hnot
      simp only [hi, ↓reduceIte, InformationTheory.waterfillPower_eq_zero_of_nonpos hgi,
        zero_mul, add_zero, Real.logb_one]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma eventually_inv_le_waterfillLevel_star {k : ℕ} {g : Fin k → ℝ}
    (hS : (Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).Nonempty) :
    ∀ᶠ ρ : ℝ in Filter.atTop,
      0 < ρ ∧ ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i),
        (g i)⁻¹ ≤
          (ρ + ∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g i), (g j)⁻¹) /
            ((Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).card : ℝ) := by
  set S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < g i)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_nonneg : 0 ≤ ∑ j ∈ S, (g j)⁻¹ :=
    Finset.sum_nonneg fun j hj ↦ (inv_pos.mpr (Finset.mem_filter.mp hj).2).le
  set M₀ : ℝ := max 0 ((S.card : ℝ) * S.sup' hS (fun j ↦ (g j)⁻¹))
  filter_upwards [Filter.eventually_gt_atTop M₀] with ρ hρ
  have hρ_pos : 0 < ρ := (le_max_left 0 _).trans_lt hρ
  refine ⟨hρ_pos, fun i hi ↦ ?_⟩
  have hle_sup : (g i)⁻¹ ≤ S.sup' hS (fun j ↦ (g j)⁻¹) :=
    Finset.le_sup' (fun j ↦ (g j)⁻¹) hi
  have hmul : (S.card : ℝ) * (g i)⁻¹ ≤ ρ :=
    (mul_le_mul_of_nonneg_left hle_sup hS_pos.le).trans ((le_max_right 0 _).trans hρ.le)
  rw [le_div_iff₀ hS_pos]
  linarith

/-! ### Part 2: Exact spatial degrees of freedom via canonical water-filling -/

private lemma div_logb_two_eq_log_two_rpow_div_log (C ρ : ℝ) :
    C / Real.logb 2 ρ = Real.log ((2 : ℝ) ^ C) / Real.log ρ := by
  rw [Real.logb, div_div_eq_mul_div, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

private lemma tendsto_logb_linear_div_logb_atTop {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    Filter.Tendsto (fun ρ : ℝ ↦ Real.logb 2 (a * (ρ + c)) / Real.logb 2 ρ)
      Filter.atTop (nhds 1) := by
  have h_inv : Filter.Tendsto (fun ρ : ℝ ↦ a * (1 + c * ρ⁻¹)) Filter.atTop (nhds a) := by
    simpa using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul c)).const_mul a
  have h_log_a :
      Filter.Tendsto (fun ρ : ℝ ↦ Real.log (a * (1 + c * ρ⁻¹))) Filter.atTop (nhds (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp h_inv
  have h_log_inv : Filter.Tendsto (fun ρ : ℝ ↦ (Real.log ρ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h_quot :
      Filter.Tendsto (fun ρ : ℝ ↦ 1 + Real.log (a * (1 + c * ρ⁻¹)) / Real.log ρ)
        Filter.atTop (nhds 1) := by
    have h_mul := h_log_a.mul h_log_inv
    rw [mul_zero] at h_mul
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add h_mul
  refine h_quot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with ρ hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogρ : Real.log ρ ≠ 0 := (Real.log_pos hρ).ne'
  have h1c : 0 < 1 + c * ρ⁻¹ := by positivity
  have hfac : a * (ρ + c) = ρ * (a * (1 + c * ρ⁻¹)) := by
    field_simp [hρ0.ne']
  rw [Real.logb, Real.logb, div_div_div_cancel_right₀ hlog2, hfac,
    Real.log_mul hρ0.ne' (mul_pos ha h1c).ne', add_div, div_self hlogρ]

/-- Exact spatial degrees of freedom for canonical MIMO water-filling: for any channel gains
`g : Fin k → ℝ` with nonempty active set `S = {i | 0 < g i}`, the asymptotic ratio
`waterfillCapacity g ρ / log₂(ρ)` converges to `S.card` as `ρ → ∞`. -/
theorem tendsto_waterfillDoF_atTop {k : ℕ} {g : Fin k → ℝ}
    (hS : (Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).Nonempty) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ InformationTheory.waterfillCapacity g ρ / Real.logb 2 ρ)
      Filter.atTop (nhds ((Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).card : ℝ)) := by
  set S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < g i)
  set c : ℝ := ∑ j ∈ S, (g j)⁻¹
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hc_nonneg : 0 ≤ c :=
    Finset.sum_nonneg fun j hj ↦ (inv_pos.mpr (Finset.mem_filter.mp hj).2).le
  have h_sum :
      Filter.Tendsto
        (fun ρ : ℝ ↦ ∑ i ∈ S, Real.logb 2 ((g i / (S.card : ℝ)) * (ρ + c)) / Real.logb 2 ρ)
        Filter.atTop (nhds (∑ _i ∈ S, (1 : ℝ))) := by
    refine tendsto_finsetSum S fun i hi ↦ ?_
    have hgi : 0 < g i := (Finset.mem_filter.mp hi).2
    exact tendsto_logb_linear_div_logb_atTop (div_pos hgi hS_pos) hc_nonneg
  have hcard : (∑ _i ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  rw [hcard] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [eventually_inv_le_waterfillLevel_star hS] with ρ ⟨hρ_pos, hν⟩
  rw [waterfillCapacity_eq_sum_logb_of_large_snr hS hρ_pos hν, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  ring

/-- Equivalent logarithmic form of the spatial degrees of freedom limit matching `eq:dof`:
$\lim_{\rho \to \infty} \frac{\log(2^{C(\rho)})}{\log \rho} = |\{i : g_i > 0\}|$. -/
theorem tendsto_waterfillDoF_log_atTop {k : ℕ} {g : Fin k → ℝ}
    (hS : (Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).Nonempty) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ Real.log ((2 : ℝ) ^ InformationTheory.waterfillCapacity g ρ) / Real.log ρ)
      Filter.atTop (nhds ((Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).card : ℝ)) :=
  (tendsto_waterfillDoF_atTop hS).congr fun ρ ↦
    div_logb_two_eq_log_two_rpow_div_log _ ρ

private lemma filter_pos_eq_univ {k : ℕ} {g : Fin k → ℝ} (hg : ∀ i, 0 < g i) :
    Finset.univ.filter (fun i : Fin k ↦ 0 < g i) = Finset.univ := by
  ext i; simp [hg i]

private lemma beta1_zero_eq_zero (Δ_T D : ℝ) : beta1 0 Δ_T D = 0 := by
  have hset : ulaIndexSet 0 = {0} := by rw [ulaIndexSet_def]; decide
  rw [beta1_def, hset]; simp

private lemma beta4_zero_eq_zero (Δ_T D : ℝ) : beta4 0 Δ_T D = 0 := by
  have hset : ulaIndexSet 0 = {0} := by rw [ulaIndexSet_def]; decide
  rw [beta4_def, hset]; simp

/-- Near-field spatial degrees of freedom for $(3, 3)$ tripole-tripole antennas: when $M \ge 1$,
$\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, and $D > 0$, the canonical water-filling DoF on
the exact Hermitian eigenvalues of $\mathbf{W}^{3 \times 3}$ equals $3$. -/
theorem tendsto_nearFieldDoF_three_three_atTop {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues ρ /
          Real.logb 2 ρ)
      Filter.atTop (nhds (3 : ℝ)) := by
  have hpos : ∀ i : Fin 3, 0 < gramian3x3Diag M η lam Δ_T D i :=
    gramian3x3Diag_pos hM hη hlam hΔ hD
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < gramian3x3Diag M η lam Δ_T D i) =
      Finset.univ := filter_pos_eq_univ hpos
  have hS : (Finset.univ.filter (fun i : Fin 3 ↦ 0 < gramian3x3Diag M η lam Δ_T D i)).Nonempty := by
    rw [hfilt]; exact ⟨0, Finset.mem_univ 0⟩
  have hlim := tendsto_waterfillDoF_atTop hS
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hlim
  simpa only [Nat.cast_ofNat] using hlim.congr fun ρ ↦ by
    rw [waterfillCapacity_channelGramian_three_three M η lam Δ_T hD ρ]

/-- Near-field spatial degrees of freedom for $(3, 2)$ receive-tripole / transmit-dipole antennas:
when $M \ge 1$, $\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, and $D > 0$, the canonical
water-filling DoF on the exact Hermitian eigenvalues of $\mathbf{W}^{3 \times 2}$ equals $3$. -/
theorem tendsto_nearFieldDoF_three_two_atTop {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues ρ /
          Real.logb 2 ρ)
      Filter.atTop (nhds (3 : ℝ)) := by
  have hpos : ∀ i : Fin 3, 0 < gramian3x2Diag M η lam Δ_T D i :=
    gramian3x2Diag_pos hM hη hlam hΔ hD
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < gramian3x2Diag M η lam Δ_T D i) =
      Finset.univ := filter_pos_eq_univ hpos
  have hS : (Finset.univ.filter (fun i : Fin 3 ↦ 0 < gramian3x2Diag M η lam Δ_T D i)).Nonempty := by
    rw [hfilt]; exact ⟨0, Finset.mem_univ 0⟩
  have hlim := tendsto_waterfillDoF_atTop hS
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hlim
  simpa only [Nat.cast_ofNat] using hlim.congr fun ρ ↦ by
    rw [waterfillCapacity_channelGramian_three_two M η lam Δ_T hD ρ]

/-- Near-field spatial degrees of freedom for $(2, 2)$ dipole-dipole antennas: for all
$M \in \mathbb{N}$, when $\eta \ne 0$, $\lambda \ne 0$, and $D > 0$, the canonical water-filling
DoF on the exact Hermitian eigenvalues of $\mathbf{W}^{2 \times 2}$ equals $2$. -/
theorem tendsto_nearFieldDoF_two_two_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 2 2 (by decide) (by decide) η lam Δ_T D).eigenvalues ρ /
          Real.logb 2 ρ)
      Filter.atTop (nhds (2 : ℝ)) := by
  have hpos : ∀ i : Fin 2, 0 < gramian2x2Diag M η lam Δ_T D i :=
    gramian2x2Diag_pos M hη hlam Δ_T hD
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < gramian2x2Diag M η lam Δ_T D i) =
      Finset.univ := filter_pos_eq_univ hpos
  have hS : (Finset.univ.filter (fun i : Fin 2 ↦ 0 < gramian2x2Diag M η lam Δ_T D i)).Nonempty := by
    rw [hfilt]; exact ⟨0, Finset.mem_univ 0⟩
  have hlim := tendsto_waterfillDoF_atTop hS
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hlim
  simpa only [Nat.cast_ofNat] using hlim.congr fun ρ ↦ by
    rw [waterfillCapacity_channelGramian_two_two M η lam Δ_T hD ρ]

/-- Point-to-point spatial degrees of freedom for $(3, 3)$ antennas at $M = 0$: when $\eta \ne 0$,
$\lambda \ne 0$, and $D > 0$, the canonical water-filling DoF collapses to $2$. -/
theorem tendsto_nearFieldDoF_three_three_zero_atTop {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity
          (channelGramian_isHermitian 0 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues ρ /
          Real.logb 2 ρ)
      Filter.atTop (nhds (2 : ℝ)) := by
  have hb0 : 0 < beta0 0 Δ_T D := beta0_pos 0 Δ_T hD
  have hb1 : beta1 0 Δ_T D = 0 := beta1_zero_eq_zero Δ_T D
  have h0 : 0 < gramian3x3Diag 0 η lam Δ_T D 0 := by
    rw [gramian3x3Diag_zero, hb1, mul_zero, add_zero]; positivity
  have h1 : 0 < gramian3x3Diag 0 η lam Δ_T D 1 := by
    rw [gramian3x3Diag_one]; positivity
  have h2 : gramian3x3Diag 0 η lam Δ_T D 2 = 0 := by
    rw [gramian3x3Diag_two, hb1, mul_zero, mul_zero]
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < gramian3x3Diag 0 η lam Δ_T D i) =
      {(0 : Fin 3), (1 : Fin 3)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h0⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h1⟩
    · simp only [Fin.reduceFinMk, h2, lt_self_iff_false, false_iff, not_or]
      decide
  have hS : (Finset.univ.filter (fun i : Fin 3 ↦ 0 < gramian3x3Diag 0 η lam Δ_T D i)).Nonempty := by
    rw [hfilt]; exact ⟨0, by simp⟩
  have hlim := tendsto_waterfillDoF_atTop hS
  have hcard : ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)).card = 2 := by decide
  rw [hfilt, hcard] at hlim
  simpa only [Nat.cast_ofNat] using hlim.congr fun ρ ↦ by
    rw [waterfillCapacity_channelGramian_three_three 0 η lam Δ_T hD ρ]

/-- Point-to-point spatial degrees of freedom for $(3, 2)$ antennas at $M = 0$: when $\eta \ne 0$,
$\lambda \ne 0$, and $D > 0$, the canonical water-filling DoF collapses to $2$. -/
theorem tendsto_nearFieldDoF_three_two_zero_atTop {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity
          (channelGramian_isHermitian 0 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues ρ /
          Real.logb 2 ρ)
      Filter.atTop (nhds (2 : ℝ)) := by
  have hb2 : 0 < beta2 0 Δ_T D := beta2_pos 0 Δ_T hD
  have hb3 : 0 < beta3 0 Δ_T D := beta3_pos 0 Δ_T hD
  have hb4 : beta4 0 Δ_T D = 0 := beta4_zero_eq_zero Δ_T D
  have h0 : 0 < gramian3x2Diag 0 η lam Δ_T D 0 := by
    rw [gramian3x2Diag_zero]; positivity
  have h1 : 0 < gramian3x2Diag 0 η lam Δ_T D 1 := by
    rw [gramian3x2Diag_one]; positivity
  have h2 : gramian3x2Diag 0 η lam Δ_T D 2 = 0 := by
    rw [gramian3x2Diag_two, hb4, mul_zero, mul_zero]
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < gramian3x2Diag 0 η lam Δ_T D i) =
      {(0 : Fin 3), (1 : Fin 3)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h0⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h1⟩
    · simp only [Fin.reduceFinMk, h2, lt_self_iff_false, false_iff, not_or]
      decide
  have hS : (Finset.univ.filter (fun i : Fin 3 ↦ 0 < gramian3x2Diag 0 η lam Δ_T D i)).Nonempty := by
    rw [hfilt]; exact ⟨0, by simp⟩
  have hlim := tendsto_waterfillDoF_atTop hS
  have hcard : ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)).card = 2 := by decide
  rw [hfilt, hcard] at hlim
  simpa only [Nat.cast_ofNat] using hlim.congr fun ρ ↦ by
    rw [waterfillCapacity_channelGramian_three_two 0 η lam Δ_T hD ρ]

/-- Literal `eq:dof` logarithmic form for $(3, 3)$ tripole-tripole near-field DoF:
$\lim_{\rho \to \infty} \frac{\log(2^{C(\rho)})}{\log \rho} = 3$. -/
theorem tendsto_nearFieldDoF_three_three_log_atTop {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        Real.log ((2 : ℝ) ^ InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues ρ) /
          Real.log ρ)
      Filter.atTop (nhds (3 : ℝ)) :=
  (tendsto_nearFieldDoF_three_three_atTop hM hη hlam hΔ hD).congr fun ρ ↦
    div_logb_two_eq_log_two_rpow_div_log _ ρ

/-- Literal `eq:dof` logarithmic form for $(3, 2)$ tripole-dipole near-field DoF:
$\lim_{\rho \to \infty} \frac{\log(2^{C(\rho)})}{\log \rho} = 3$. -/
theorem tendsto_nearFieldDoF_three_two_log_atTop {M : ℕ} (hM : 1 ≤ M) {η lam Δ_T D : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        Real.log ((2 : ℝ) ^ InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues ρ) /
          Real.log ρ)
      Filter.atTop (nhds (3 : ℝ)) :=
  (tendsto_nearFieldDoF_three_two_atTop hM hη hlam hΔ hD).congr fun ρ ↦
    div_logb_two_eq_log_two_rpow_div_log _ ρ

/-- Literal `eq:dof` logarithmic form for $(2, 2)$ dipole-dipole near-field DoF:
$\lim_{\rho \to \infty} \frac{\log(2^{C(\rho)})}{\log \rho} = 2$. -/
theorem tendsto_nearFieldDoF_two_two_log_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        Real.log ((2 : ℝ) ^ InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 2 2 (by decide) (by decide) η lam Δ_T D).eigenvalues ρ) /
          Real.log ρ)
      Filter.atTop (nhds (2 : ℝ)) :=
  (tendsto_nearFieldDoF_two_two_atTop M hη hlam Δ_T hD).congr fun ρ ↦
    div_logb_two_eq_log_two_rpow_div_log _ ρ

/-- Literal `eq:dof` logarithmic form for point-to-point $(3, 3)$ DoF at $M = 0$:
$\lim_{\rho \to \infty} \frac{\log(2^{C(\rho)})}{\log \rho} = 2$. -/
theorem tendsto_nearFieldDoF_three_three_zero_log_atTop {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        Real.log ((2 : ℝ) ^ InformationTheory.waterfillCapacity
          (channelGramian_isHermitian 0 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues ρ) /
          Real.log ρ)
      Filter.atTop (nhds (2 : ℝ)) :=
  (tendsto_nearFieldDoF_three_three_zero_atTop hη hlam Δ_T hD).congr fun ρ ↦
    div_logb_two_eq_log_two_rpow_div_log _ ρ

/-- Literal `eq:dof` logarithmic form for point-to-point $(3, 2)$ DoF at $M = 0$:
$\lim_{\rho \to \infty} \frac{\log(2^{C(\rho)})}{\log \rho} = 2$. -/
theorem tendsto_nearFieldDoF_three_two_zero_log_atTop {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    (Δ_T : ℝ) {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        Real.log ((2 : ℝ) ^ InformationTheory.waterfillCapacity
          (channelGramian_isHermitian 0 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues ρ) /
          Real.log ρ)
      Filter.atTop (nhds (2 : ℝ)) :=
  (tendsto_nearFieldDoF_three_two_zero_atTop hη hlam Δ_T hD).congr fun ρ ↦
    div_logb_two_eq_log_two_rpow_div_log _ ρ

/-! ### Part 3: Water-filling achievable rate and `[z]^+` erratum analysis -/

/-- Standard positive-part function $[z]^+ = \max(0, z)$ for water-filling power allocation. -/
def posPart (z : ℝ) : ℝ := max 0 z

/-- Literally printed positive-part function $\min(0, z)$ from the source paper. -/
def printedPosPart (z : ℝ) : ℝ := min 0 z

lemma posPart_def (z : ℝ) : posPart z = max 0 z := by rfl

lemma printedPosPart_def (z : ℝ) : printedPosPart z = min 0 z := by rfl

@[simp]
lemma posPart_nonneg (z : ℝ) : 0 ≤ posPart z := le_max_left 0 z

@[simp, grind =]
lemma posPart_of_nonneg {z : ℝ} (hz : 0 ≤ z) : posPart z = z := max_eq_right hz

@[simp, grind =]
lemma posPart_of_nonpos {z : ℝ} (hz : z ≤ 0) : posPart z = 0 := max_eq_left hz

lemma posPart_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < posPart z := by
  rw [posPart_of_nonneg hz.le]; exact hz

@[simp, grind =]
lemma printedPosPart_of_nonneg {z : ℝ} (hz : 0 ≤ z) : printedPosPart z = 0 := min_eq_left hz

@[simp, grind =]
lemma printedPosPart_of_nonpos {z : ℝ} (hz : z ≤ 0) : printedPosPart z = z := min_eq_right hz

/-- Water-filling achievable rate
$C(\rho) = \sum_{i} \log_2\left(1 + \rho \left[\frac{1}{\gamma} - \frac{1}{\lambda_i}\right]^+
\lambda_i\right)$ over $k$ spatial modes with water-level $\gamma$ and channel eigenvalues `eig`. -/
noncomputable def achievableRate {k : ℕ} (ρ γ : ℝ) (eig : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, Real.logb 2 (1 + ρ * posPart (1 / γ - 1 / eig i) * eig i)

/-- Achievable rate evaluated with the printed operator $[z]^+ = \min(0, z)$. -/
noncomputable def printedAchievableRate {k : ℕ} (ρ γ : ℝ) (eig : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, Real.logb 2 (1 + ρ * printedPosPart (1 / γ - 1 / eig i) * eig i)

lemma achievableRate_def {k : ℕ} (ρ γ : ℝ) (eig : Fin k → ℝ) :
    achievableRate ρ γ eig =
      ∑ i : Fin k, Real.logb 2 (1 + ρ * posPart (1 / γ - 1 / eig i) * eig i) := by rfl

lemma printedAchievableRate_def {k : ℕ} (ρ γ : ℝ) (eig : Fin k → ℝ) :
    printedAchievableRate ρ γ eig =
      ∑ i : Fin k, Real.logb 2 (1 + ρ * printedPosPart (1 / γ - 1 / eig i) * eig i) := by rfl

/-- Counterexample documenting the printed `[z]^+ = min(0, z)` typo: whenever all channel
eigenvalues satisfy $\lambda_i \ge \gamma > 0$, the printed operator assigns zero power to every
mode and yields zero achievable rate for every SNR $\rho$. -/
theorem printedAchievableRate_eq_zero_of_le {k : ℕ} (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (eig : Fin k → ℝ) (heig : ∀ i, γ ≤ eig i) :
    printedAchievableRate ρ γ eig = 0 := by
  rw [printedAchievableRate_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdiff : 0 ≤ 1 / γ - 1 / eig i := sub_nonneg.mpr (one_div_le_one_div_of_le hγ (heig i))
  rw [printedPosPart_of_nonneg hdiff, mul_zero, zero_mul, add_zero, Real.logb_one]

/-- With the standard positive part $[z]^+ = \max(0, z)$, the water-filling achievable rate is
strictly positive whenever $\rho > 0$, $\gamma > 0$, all eigenvalues are nonnegative, and at least
one channel eigenvalue exceeds the water-level $\gamma$. -/
theorem achievableRate_pos_of_exists_lt {k : ℕ} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (eig : Fin k → ℝ) (heig_nonneg : ∀ i, 0 ≤ eig i) (heig : ∃ i, γ < eig i) :
    0 < achievableRate ρ γ eig := by
  rw [achievableRate_def]
  rcases heig with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hterm : 0 ≤ ρ * posPart (1 / γ - 1 / eig i) * eig i :=
      mul_nonneg (mul_nonneg hρ.le (posPart_nonneg _)) (heig_nonneg i)
    exact Real.logb_nonneg (by norm_num) (by linarith)
  · have heig₀ : 0 < eig i₀ := hγ.trans hi₀
    have hdiff : 0 < 1 / γ - 1 / eig i₀ := sub_pos.mpr (one_div_lt_one_div_of_lt hγ hi₀)
    have hterm : 0 < ρ * posPart (1 / γ - 1 / eig i₀) * eig i₀ :=
      mul_pos (mul_pos hρ (posPart_pos_of_pos hdiff)) heig₀
    exact Real.logb_pos (by norm_num) (by linarith)

/-- When all $k \ge 1$ modes are active ($\lambda_i > \gamma > 0$) and $\rho > 0$, the water-filling
achievable rate is strictly positive. -/
theorem achievableRate_pos {k : ℕ} [Nonempty (Fin k)] {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (eig : Fin k → ℝ) (heig : ∀ i, γ < eig i) :
    0 < achievableRate ρ γ eig := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
  exact achievableRate_pos_of_exists_lt hρ hγ eig (fun i ↦ (hγ.trans (heig i)).le) ⟨i₀, heig i₀⟩

/-- Non-vacuous witness refuting the printed `[z]^+ = min(0, z)` convention: there exist positive
SNR $\rho > 0$, positive water-level $\gamma > 0$, and strictly positive channel eigenvalues
$\lambda_i > \gamma$ for which `printedAchievableRate ρ γ eig = 0` while
`0 < achievableRate ρ γ eig`. -/
theorem exists_pos_printedAchievableRate_eq_zero :
    ∃ (ρ γ : ℝ) (eig : Fin 3 → ℝ),
      0 < ρ ∧ 0 < γ ∧ (∀ i, γ < eig i) ∧
        printedAchievableRate ρ γ eig = 0 ∧ 0 < achievableRate ρ γ eig := by
  refine ⟨1, 1, ![2, 2, 2], zero_lt_one, zero_lt_one, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · exact printedAchievableRate_eq_zero_of_le 1 zero_lt_one _ fun i ↦ by fin_cases i <;> norm_num
  · exact achievableRate_pos zero_lt_one zero_lt_one _ fun i ↦ by fin_cases i <;> norm_num

/-- Equivalence between `achievableRate` and canonical MIMO water-filling: for any nonnegative
channel gains `g : Fin k → ℝ` and SNR `ρ : ℝ`, setting `γ = (waterfillLevel g ρ)⁻¹` recovers
`InformationTheory.waterfillCapacity g ρ`. -/
theorem achievableRate_eq_waterfill_form {k : ℕ} {g : Fin k → ℝ} (hg : ∀ i, 0 ≤ g i) (ρ : ℝ) :
    achievableRate 1 (InformationTheory.waterfillLevel g ρ)⁻¹ g =
      InformationTheory.waterfillCapacity g ρ := by
  rw [achievableRate_def, InformationTheory.waterfillCapacity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hg i) with hgi0 | hgi_pos
  · rw [← hgi0, mul_zero, mul_zero]
  · simp only [InformationTheory.waterfillPower_def, hgi_pos, ↓reduceIte, one_mul, posPart_def,
      one_div, inv_inv, max_comm]

/-- Unit-power KKT water-filling equivalence (`eq:signal_model` / Section IV): for nonnegative
channel gains `g : Fin k → ℝ` with at least one strictly positive gain and SNR $\rho > 0$,
normalizing the canonical water-filling allocation by $\rho$ gives a nonnegative unit-sum power
allocation $q_i = [1 / (\rho \nu^{-1}) - 1 / (\rho g_i)]^+$ (for $g_i > 0$) that achieves
`InformationTheory.waterfillCapacity g ρ` and is optimal over all unit-power allocations. -/
theorem waterfillCapacity_eq_unitPower_achievableRate {k : ℕ} {g : Fin k → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hg_pos : ∃ i, 0 < g i) {ρ : ℝ} (hρ : 0 < ρ) :
    let ν := InformationTheory.waterfillLevel g ρ
    let q : Fin k → ℝ := fun i ↦ InformationTheory.waterfillPower ν (g i) / ρ
    (∀ i, 0 ≤ q i) ∧
      ∑ i : Fin k, q i = 1 ∧
      (∀ i, 0 < g i → q i = posPart (1 / (ρ * ν⁻¹) - 1 / (ρ * g i))) ∧
      ∑ i : Fin k, Real.logb 2 (1 + ρ * q i * g i) =
        InformationTheory.waterfillCapacity g ρ ∧
      ∑ i : Fin k,
        Real.logb 2 (1 + ρ * posPart (1 / (ρ * ν⁻¹) - 1 / (ρ * g i)) * g i) =
        InformationTheory.waterfillCapacity g ρ ∧
      (∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) → ∑ i : Fin k, p i ≤ 1 →
        ∑ i : Fin k, Real.logb 2 (1 + ρ * p i * g i) ≤
          InformationTheory.waterfillCapacity g ρ) := by
  intro ν q
  have hq_nonneg : ∀ i, 0 ≤ q i := fun i ↦
    div_nonneg (InformationTheory.waterfillPower_nonneg ν (g i)) hρ.le
  have hq_sum : ∑ i : Fin k, q i = 1 := by
    change ∑ i : Fin k, InformationTheory.waterfillPower ν (g i) / ρ = 1
    rw [← Finset.sum_div, ← InformationTheory.waterfillTotalPower_def,
      InformationTheory.waterfillTotalPower_waterfillLevel g hg_pos hρ, div_self hρ.ne']
  have hq_posPart : ∀ i, 0 < g i → q i = posPart (1 / (ρ * ν⁻¹) - 1 / (ρ * g i)) := fun i hgi ↦ by
    have hdiff : 1 / (ρ * ν⁻¹) - 1 / (ρ * g i) = (ν - (g i)⁻¹) / ρ := by
      simp only [one_div, mul_inv_rev, inv_inv]
      ring
    change InformationTheory.waterfillPower ν (g i) / ρ = _
    simp only [InformationTheory.waterfillPower_def, hgi, ↓reduceIte, hdiff, posPart_def]
    rcases le_total 0 (ν - (g i)⁻¹) with h | h
    · rw [max_eq_left h, max_eq_right (div_nonneg h hρ.le)]
    · rw [max_eq_right h, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hρ.le)]
  have hq_rate : ∑ i : Fin k, Real.logb 2 (1 + ρ * q i * g i) =
      InformationTheory.waterfillCapacity g ρ := by
    rw [InformationTheory.waterfillCapacity_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Real.logb 2 (1 + ρ * (InformationTheory.waterfillPower ν (g i) / ρ) * g i) = _
    rw [mul_div_cancel₀ _ hρ.ne']
  have hpos_rate :
      ∑ i : Fin k, Real.logb 2 (1 + ρ * posPart (1 / (ρ * ν⁻¹) - 1 / (ρ * g i)) * g i) =
        InformationTheory.waterfillCapacity g ρ := by
    rw [← hq_rate]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hg i) with hgi0 | hgi_pos
    · rw [← hgi0, mul_zero, mul_zero]
    · rw [← hq_posPart i hgi_pos]
  have hopt : ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) → ∑ i : Fin k, p i ≤ 1 →
      ∑ i : Fin k, Real.logb 2 (1 + ρ * p i * g i) ≤ InformationTheory.waterfillCapacity g ρ := by
    intro p hp hpsum
    refine InformationTheory.sum_logb_le_waterfillCapacity hg hρ.le
      (fun i ↦ mul_nonneg hρ.le (hp i)) ?_
    rw [← Finset.mul_sum]
    nlinarith
  exact ⟨hq_nonneg, hq_sum, hq_posPart, hq_rate, hpos_rate, hopt⟩

/-! ### Part 4: High-SNR capacity decomposition and canonical water-filling asymptotics -/

/-- Equal-power achievable rate
$\sum_{i=1}^k \log_2\left(1 + \frac{\rho}{k} \lambda_i\right)$ across $k$ active spatial modes at
signal-to-noise ratio $\rho$. -/
noncomputable def equalPowerRate {k : ℕ} (ρ : ℝ) (eig : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, Real.logb 2 (1 + ρ / (k : ℝ) * eig i)

/-- Base high-SNR achievable rate term
$C_0^{3 \times 3}(\rho, M, D) = 3 \log_2\left(\left(\frac{\eta}{2\lambda}\right)^2 \frac{M}{D^2}
\frac{\rho}{3}\right)$ for the $(3, 3)$ tripole-tripole configuration. -/
noncomputable def baseRate3x3 (ρ : ℝ) (M : ℕ) (D η lam : ℝ) : ℝ :=
  3 * Real.logb 2 ((η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) * (ρ / 3))

/-- Base high-SNR achievable rate term
$C_0^{3 \times 2}(\rho, M, D) = 3 \log_2\left(\left(\frac{\eta}{2\lambda}\right)^2 \frac{M}{4 D^2}
\frac{\rho}{3}\right)$ for the $(3, 2)$ tripole-dipole configuration. -/
noncomputable def baseRate3x2 (ρ : ℝ) (M : ℕ) (D η lam : ℝ) : ℝ :=
  3 * Real.logb 2 ((η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) * (ρ / 3))

/-- Base high-SNR achievable rate term
$C_0^{2 \times 2}(\rho, M, D) = 2 \log_2\left(\left(\frac{\eta}{2\lambda}\right)^2 \frac{M}{4 D^2}
\frac{\rho}{2}\right)$ for the $(2, 2)$ dipole-dipole configuration. -/
noncomputable def baseRate2x2 (ρ : ℝ) (M : ℕ) (D η lam : ℝ) : ℝ :=
  2 * Real.logb 2 ((η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) * (ρ / 2))

lemma equalPowerRate_def {k : ℕ} (ρ : ℝ) (eig : Fin k → ℝ) :
    equalPowerRate ρ eig = ∑ i : Fin k, Real.logb 2 (1 + ρ / (k : ℝ) * eig i) := by rfl

lemma baseRate3x3_def (ρ : ℝ) (M : ℕ) (D η lam : ℝ) :
    baseRate3x3 ρ M D η lam =
      3 * Real.logb 2 ((η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) * (ρ / 3)) := by rfl

lemma baseRate3x2_def (ρ : ℝ) (M : ℕ) (D η lam : ℝ) :
    baseRate3x2 ρ M D η lam =
      3 * Real.logb 2 ((η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) * (ρ / 3)) := by rfl

lemma baseRate2x2_def (ρ : ℝ) (M : ℕ) (D η lam : ℝ) :
    baseRate2x2 ρ M D η lam =
      2 * Real.logb 2 ((η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) * (ρ / 2)) := by rfl

/-- By KKT optimality of water-filling, equal power allocation never exceeds the canonical
water-filling capacity. -/
theorem equalPowerRate_le_waterfillCapacity {k : ℕ} (hk : 0 < k) {g : Fin k → ℝ}
    (hg : ∀ i, 0 ≤ g i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    equalPowerRate ρ g ≤ InformationTheory.waterfillCapacity g ρ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [equalPowerRate_def]
  refine InformationTheory.sum_logb_le_waterfillCapacity hg hρ
    (fun _ ↦ div_nonneg hρ hk_pos.le) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hk_pos.ne']

/-- Exact high-SNR capacity decomposition for the $(3, 3)$ tripole-tripole configuration:
$\sum_{n=1}^3 \log_2\left(\frac{\rho}{3} \lambda_n^{3 \times 3}(\epsilon)\right) =
C_0^{3 \times 3}(\rho, M, D) + \alpha^{3 \times 3}(\epsilon)$. -/
theorem highSnrRate3x3_eq_baseRate3x3_add_alpha3x3 {ρ : ℝ} (hρ : 0 < ρ) {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Real.logb 2 (ρ / 3 * approxEig3x3First η lam M D ε) +
        Real.logb 2 (ρ / 3 * approxEig3x3Second η lam M D ε) +
        Real.logb 2 (ρ / 3 * approxEig3x3Third η lam M D ε) =
      baseRate3x3 ρ M D η lam + alpha3x3 ε := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set A : ℝ := (η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) * (ρ / 3)
  have hA : 0 < A := by positivity
  have hz1 : 0 < 2 * zeta ε := mul_pos two_pos (zeta_pos ε)
  have hz2 : 0 < zeta ε + 1 / (ε ^ 2 + 1) := add_pos (zeta_pos ε) (by positivity)
  have hz3 : 0 < zeta ε - 1 / (ε ^ 2 + 1) := sub_one_div_sq_add_one_pos hε
  have hf1 : ρ / 3 * approxEig3x3First η lam M D ε = A * (2 * zeta ε) := by
    rw [approxEig3x3First_def, ← zeta_of_ne_zero hε.ne']; dsimp [A]; ring
  have hf2 : ρ / 3 * approxEig3x3Second η lam M D ε = A * (zeta ε + 1 / (ε ^ 2 + 1)) := by
    rw [approxEig3x3Second_def, ← zeta_of_ne_zero hε.ne']; dsimp [A]; ring
  have hf3 : ρ / 3 * approxEig3x3Third η lam M D ε = A * (zeta ε - 1 / (ε ^ 2 + 1)) := by
    rw [approxEig3x3Third_def, ← zeta_of_ne_zero hε.ne']; dsimp [A]; ring
  rw [hf1, hf2, hf3, baseRate3x3_def, alpha3x3_def,
    Real.logb_mul hA.ne' hz1.ne', Real.logb_mul hA.ne' hz2.ne', Real.logb_mul hA.ne' hz3.ne',
    Real.logb_mul (mul_pos hz1 hz2).ne' hz3.ne', Real.logb_mul hz1.ne' hz2.ne']
  dsimp [A]; ring

/-- Exact high-SNR capacity decomposition for the $(3, 2)$ receive-tripole / transmit-dipole
configuration:
$\sum_{n=1}^3 \log_2\left(\frac{\rho}{3} \lambda_n^{3 \times 2}(\epsilon)\right) =
C_0^{3 \times 2}(\rho, M, D) + \alpha^{3 \times 2}(\epsilon)$. -/
theorem highSnrRate3x2_eq_baseRate3x2_add_alpha3x2 {ρ : ℝ} (hρ : 0 < ρ) {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Real.logb 2 (ρ / 3 * approxEig3x2First η lam M D ε) +
        Real.logb 2 (ρ / 3 * approxEig3x2Second η lam M D ε) +
        Real.logb 2 (ρ / 3 * approxEig3x2Third η lam M D ε) =
      baseRate3x2 ρ M D η lam + alpha3x2 ε := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set A : ℝ := (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) * (ρ / 3)
  have hA : 0 < A := by positivity
  have hz1 : 0 < 8 * zeta ε := mul_pos (by norm_num) (zeta_pos ε)
  have hz2 : 0 < 3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2 :=
    add_pos (mul_pos (by norm_num) (zeta_pos ε)) (by positivity)
  have hz3 : 0 < zeta ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2 := add_sq_sub_one_div_sq_pos hε
  have hf1 : ρ / 3 * approxEig3x2First η lam M D ε = A * (8 * zeta ε) := by
    rw [approxEig3x2First_def, ← zeta_of_ne_zero hε.ne']; dsimp [A]; ring
  have hf2 : ρ / 3 * approxEig3x2Second η lam M D ε =
      A * (3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) := by
    rw [approxEig3x2Second_def, mul_div_assoc, ← zeta_of_ne_zero hε.ne']; dsimp [A]; ring
  have hf3 : ρ / 3 * approxEig3x2Third η lam M D ε =
      A * (zeta ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2) := by
    rw [approxEig3x2Third_def, ← zeta_of_ne_zero hε.ne']; dsimp [A]; ring
  rw [hf1, hf2, hf3, baseRate3x2_def, alpha3x2_def,
    Real.logb_mul hA.ne' hz1.ne', Real.logb_mul hA.ne' hz2.ne', Real.logb_mul hA.ne' hz3.ne',
    Real.logb_mul (mul_pos hz1 hz2).ne' hz3.ne', Real.logb_mul hz1.ne' hz2.ne']
  dsimp [A]; ring

/-- Exact high-SNR capacity decomposition for the $(2, 2)$ dipole-dipole configuration:
$\sum_{n=1}^2 \log_2\left(\frac{\rho}{2} \lambda_n^{2 \times 2}(\epsilon)\right) =
C_0^{2 \times 2}(\rho, M, D) + \alpha^{2 \times 2}(\epsilon)$. -/
theorem highSnrRate2x2_eq_baseRate2x2_add_alpha2x2 {ρ : ℝ} (hρ : 0 < ρ) {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Real.logb 2 (ρ / 2 * approxEig2x2First η lam M D ε) +
        Real.logb 2 (ρ / 2 * approxEig2x2Second η lam M D ε) =
      baseRate2x2 ρ M D η lam + alpha2x2 ε := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set A : ℝ := (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) * (ρ / 2)
  have hA : 0 < A := by positivity
  have hz1 : 0 < 8 * zeta ε := mul_pos (by norm_num) (zeta_pos ε)
  have hz2 : 0 < 3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2 :=
    add_pos (mul_pos (by norm_num) (zeta_pos ε)) (by positivity)
  have hf1 : ρ / 2 * approxEig2x2First η lam M D ε = A * (8 * zeta ε) := by
    rw [approxEig2x2First_def, ← zeta_of_ne_zero hε.ne']; dsimp [A]; ring
  have hf2 : ρ / 2 * approxEig2x2Second η lam M D ε =
      A * (3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) := by
    rw [approxEig2x2Second_def, mul_div_assoc, ← zeta_of_ne_zero hε.ne']; dsimp [A]; ring
  rw [hf1, hf2, baseRate2x2_def, alpha2x2_def,
    Real.logb_mul hA.ne' hz1.ne', Real.logb_mul hA.ne' hz2.ne', Real.logb_mul hz1.ne' hz2.ne']
  dsimp [A]; ring

private lemma tendsto_logb_one_add_sub_logb_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun ρ : ℝ ↦ Real.logb 2 (1 + ρ * c) - Real.logb 2 (ρ * c))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun ρ : ℝ ↦ 1 + c⁻¹ * ρ⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c⁻¹)
  have h2 : Filter.Tendsto (fun ρ : ℝ ↦ Real.logb 2 (1 + c⁻¹ * ρ⁻¹)) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (Real.logb 2) 1 := (Real.continuousAt_log one_ne_zero).div_const _
    simpa [Function.comp_def, Real.logb_one] using hcont.tendsto.comp h1
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  have hρc : 0 < ρ * c := mul_pos hρ hc
  have h1ρc : 0 < 1 + ρ * c := by linarith
  rw [← Real.logb_div h1ρc.ne' hρc.ne']
  congr 1; field_simp [hρ.ne', hc.ne']; ring

private lemma tendsto_equalPowerRate_sub_sum_logb_atTop {k : ℕ} (hk : 0 < k)
    (eig : Fin k → ℝ) (heig : ∀ i, 0 < eig i) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ equalPowerRate ρ eig - ∑ i : Fin k, Real.logb 2 (ρ / (k : ℝ) * eig i))
      Filter.atTop (nhds 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h_sum :
      Filter.Tendsto
        (fun ρ : ℝ ↦
          ∑ i : Fin k,
            (Real.logb 2 (1 + ρ * (eig i / (k : ℝ))) - Real.logb 2 (ρ * (eig i / (k : ℝ)))))
        Filter.atTop (nhds (∑ _i : Fin k, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_logb_one_add_sub_logb_atTop (div_pos (heig i) hk_pos)
  simp only [Finset.sum_const_zero] at h_sum
  refine h_sum.congr fun ρ ↦ ?_
  rw [equalPowerRate_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]

/-- General high-SNR asymptotic formula for canonical MIMO water-filling: for strictly positive
subchannel gains `g : Fin k → ℝ` ($k \ge 1$), the difference between the exact water-filling
capacity and $\sum_{i=1}^k \log_2((\rho / k) g_i)$ vanishes as $\rho \to \infty$. -/
theorem tendsto_waterfillCapacity_sub_sum_logb_atTop {k : ℕ} (hk : 0 < k)
    (g : Fin k → ℝ) (hg : ∀ i, 0 < g i) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity g ρ - ∑ i : Fin k, Real.logb 2 (ρ / (k : ℝ) * g i))
      Filter.atTop (nhds 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ 0 < g i) = Finset.univ :=
    filter_pos_eq_univ hg
  have hS : (Finset.univ.filter (fun i : Fin k ↦ 0 < g i)).Nonempty := by
    rw [hfilt]; exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set c : ℝ := ∑ j : Fin k, (g j)⁻¹
  have hc_nonneg : 0 ≤ c := Finset.sum_nonneg fun j _ ↦ (inv_pos.mpr (hg j)).le
  have h1 : Filter.Tendsto (fun ρ : ℝ ↦ 1 + c * ρ⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
  have h2 : Filter.Tendsto (fun ρ : ℝ ↦ (k : ℝ) * Real.logb 2 (1 + c * ρ⁻¹))
      Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (Real.logb 2) 1 := (Real.continuousAt_log one_ne_zero).div_const _
    simpa [Function.comp_def, Real.logb_one] using (hcont.tendsto.comp h1).const_mul (k : ℝ)
  refine h2.congr' ?_
  filter_upwards [eventually_inv_le_waterfillLevel_star hS] with ρ ⟨hρ_pos, hν⟩
  rw [waterfillCapacity_eq_sum_logb_of_large_snr hS hρ_pos hν,
    hfilt, Finset.card_univ, Fintype.card_fin, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin k,
      Real.logb 2 (g i * ((ρ + c) / (k : ℝ))) - Real.logb 2 (ρ / (k : ℝ) * g i) =
        Real.logb 2 (1 + c * ρ⁻¹) := fun i ↦ by
    have ha : 0 < ρ / (k : ℝ) * g i := mul_pos (div_pos hρ_pos hk_pos) (hg i)
    have hb : 0 < 1 + c * ρ⁻¹ := by positivity
    have hmul : g i * ((ρ + c) / (k : ℝ)) = (ρ / (k : ℝ) * g i) * (1 + c * ρ⁻¹) := by
      field_simp [hρ_pos.ne', hk_pos.ne']
    rw [hmul, Real.logb_mul ha.ne' hb.ne', add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Asymptotic optimality of equal power allocation at high SNR: for strictly positive channel
gains `g : Fin k → ℝ` ($k \ge 1$), the gap between canonical water-filling capacity and equal-power
rate converges to $0$ as $\rho \to \infty$. -/
theorem tendsto_waterfillCapacity_sub_equalPowerRate_atTop {k : ℕ} (hk : 0 < k)
    (g : Fin k → ℝ) (hg : ∀ i, 0 < g i) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ InformationTheory.waterfillCapacity g ρ - equalPowerRate ρ g)
      Filter.atTop (nhds 0) := by
  have h := (tendsto_waterfillCapacity_sub_sum_logb_atTop hk g hg).sub
    (tendsto_equalPowerRate_sub_sum_logb_atTop hk g hg)
  rw [sub_self] at h
  exact h.congr fun ρ ↦ by ring

private lemma approxEig3x3Vec_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 3) :
    0 < approxEig3x3Vec η lam M D ε i := by
  fin_cases i
  · simpa only [Fin.zero_eta, approxEig3x3Vec_zero] using
      approxEig3x3First_pos hη hlam hM hD hε
  · simpa only [Fin.mk_one, approxEig3x3Vec_one] using
      approxEig3x3Second_pos hη hlam hM hD hε
  · simpa only [Fin.reduceFinMk, approxEig3x3Vec_two] using
      approxEig3x3Third_pos hη hlam hM hD hε

private lemma approxEig3x2Vec_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 3) :
    0 < approxEig3x2Vec η lam M D ε i := by
  fin_cases i
  · simpa only [Fin.zero_eta, approxEig3x2Vec_zero] using
      approxEig3x2First_pos hη hlam hM hD hε
  · simpa only [Fin.mk_one, approxEig3x2Vec_one] using
      approxEig3x2Second_pos hη hlam hM hD hε
  · simpa only [Fin.reduceFinMk, approxEig3x2Vec_two] using
      approxEig3x2Third_pos hη hlam hM hD hε

private lemma approxEig2x2Vec_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (i : Fin 2) :
    0 < approxEig2x2Vec η lam M D ε i := by
  fin_cases i
  · simpa only [Fin.zero_eta, approxEig2x2Vec_zero] using
      approxEig2x2First_pos hη hlam hM hD hε
  · simpa only [Fin.mk_one, approxEig2x2Vec_one] using
      approxEig2x2Second_pos hη hlam hM hD hε

/-- High-SNR convergence of canonical MIMO water-filling capacity for the $(3, 3)$ configuration:
`waterfillCapacity (approxEig3x3Vec η lam M D ε) ρ - (baseRate3x3 ρ M D η lam + alpha3x3 ε) → 0`
as $\rho \to \infty$. -/
theorem tendsto_waterfillCapacity3x3_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity (approxEig3x3Vec η lam M D ε) ρ -
          (baseRate3x3 ρ M D η lam + alpha3x3 ε))
      Filter.atTop (nhds 0) := by
  refine (tendsto_waterfillCapacity_sub_sum_logb_atTop (by decide) _
    (approxEig3x3Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [← highSnrRate3x3_eq_baseRate3x3_add_alpha3x3 hρ hM hD hη hlam hε, Fin.sum_univ_three]
  simp only [Nat.cast_ofNat, approxEig3x3Vec_zero, approxEig3x3Vec_one, approxEig3x3Vec_two]

/-- High-SNR convergence of canonical MIMO water-filling capacity for the $(3, 2)$ configuration:
`waterfillCapacity (approxEig3x2Vec η lam M D ε) ρ - (baseRate3x2 ρ M D η lam + alpha3x2 ε) → 0`
as $\rho \to \infty$. -/
theorem tendsto_waterfillCapacity3x2_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity (approxEig3x2Vec η lam M D ε) ρ -
          (baseRate3x2 ρ M D η lam + alpha3x2 ε))
      Filter.atTop (nhds 0) := by
  refine (tendsto_waterfillCapacity_sub_sum_logb_atTop (by decide) _
    (approxEig3x2Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [← highSnrRate3x2_eq_baseRate3x2_add_alpha3x2 hρ hM hD hη hlam hε, Fin.sum_univ_three]
  simp only [Nat.cast_ofNat, approxEig3x2Vec_zero, approxEig3x2Vec_one, approxEig3x2Vec_two]

/-- High-SNR convergence of canonical MIMO water-filling capacity for the $(2, 2)$ configuration:
`waterfillCapacity (approxEig2x2Vec η lam M D ε) ρ - (baseRate2x2 ρ M D η lam + alpha2x2 ε) → 0`
as $\rho \to \infty$. -/
theorem tendsto_waterfillCapacity2x2_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity (approxEig2x2Vec η lam M D ε) ρ -
          (baseRate2x2 ρ M D η lam + alpha2x2 ε))
      Filter.atTop (nhds 0) := by
  refine (tendsto_waterfillCapacity_sub_sum_logb_atTop (by decide) _
    (approxEig2x2Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [← highSnrRate2x2_eq_baseRate2x2_add_alpha2x2 hρ hM hD hη hlam hε, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, approxEig2x2Vec_zero, approxEig2x2Vec_one]

/-- As $\rho \to \infty$, the difference between the equal-power $(3, 3)$ achievable rate
$\sum_{n=1}^3 \log_2(1 + \frac{\rho}{3} \lambda_n^{3 \times 3}(\epsilon))$ and the high-SNR
approximation $C_0^{3 \times 3}(\rho, M, D) + \alpha^{3 \times 3}(\epsilon)$ converges to $0$. -/
theorem tendsto_equalPowerRate3x3_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        equalPowerRate ρ (approxEig3x3Vec η lam M D ε) -
          (baseRate3x3 ρ M D η lam + alpha3x3 ε))
      Filter.atTop (nhds 0) := by
  refine (tendsto_equalPowerRate_sub_sum_logb_atTop (by decide) _
    (approxEig3x3Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [← highSnrRate3x3_eq_baseRate3x3_add_alpha3x3 hρ hM hD hη hlam hε, Fin.sum_univ_three]
  simp only [Nat.cast_ofNat, approxEig3x3Vec_zero, approxEig3x3Vec_one, approxEig3x3Vec_two]

/-- As $\rho \to \infty$, the difference between the equal-power $(3, 2)$ achievable rate
$\sum_{n=1}^3 \log_2(1 + \frac{\rho}{3} \lambda_n^{3 \times 2}(\epsilon))$ and the high-SNR
approximation $C_0^{3 \times 2}(\rho, M, D) + \alpha^{3 \times 2}(\epsilon)$ converges to $0$. -/
theorem tendsto_equalPowerRate3x2_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        equalPowerRate ρ (approxEig3x2Vec η lam M D ε) -
          (baseRate3x2 ρ M D η lam + alpha3x2 ε))
      Filter.atTop (nhds 0) := by
  refine (tendsto_equalPowerRate_sub_sum_logb_atTop (by decide) _
    (approxEig3x2Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [← highSnrRate3x2_eq_baseRate3x2_add_alpha3x2 hρ hM hD hη hlam hε, Fin.sum_univ_three]
  simp only [Nat.cast_ofNat, approxEig3x2Vec_zero, approxEig3x2Vec_one, approxEig3x2Vec_two]

/-- As $\rho \to \infty$, the difference between the equal-power $(2, 2)$ achievable rate
$\sum_{n=1}^2 \log_2(1 + \frac{\rho}{2} \lambda_n^{2 \times 2}(\epsilon))$ and the high-SNR
approximation $C_0^{2 \times 2}(\rho, M, D) + \alpha^{2 \times 2}(\epsilon)$ converges to $0$. -/
theorem tendsto_equalPowerRate2x2_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        equalPowerRate ρ (approxEig2x2Vec η lam M D ε) -
          (baseRate2x2 ρ M D η lam + alpha2x2 ε))
      Filter.atTop (nhds 0) := by
  refine (tendsto_equalPowerRate_sub_sum_logb_atTop (by decide) _
    (approxEig2x2Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [← highSnrRate2x2_eq_baseRate2x2_add_alpha2x2 hρ hM hD hη hlam hε, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, approxEig2x2Vec_zero, approxEig2x2Vec_one]

private lemma tendsto_waterfillCapacity_sub_sum_logb_approx_atTop {k : ℕ} (hk : 0 < k)
    {g a : Fin k → ℝ} (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 < a i) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity g ρ - ∑ i : Fin k, Real.logb 2 (ρ / (k : ℝ) * a i))
      Filter.atTop (nhds (∑ i : Fin k, Real.logb 2 (g i / a i))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h0 := (tendsto_waterfillCapacity_sub_sum_logb_atTop hk g hg).add_const
    (∑ i : Fin k, Real.logb 2 (g i / a i))
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  have hρk : 0 < ρ / (k : ℝ) := div_pos hρ hk_pos
  have hsum :
      ∑ i : Fin k, Real.logb 2 (ρ / (k : ℝ) * g i) -
          ∑ i : Fin k, Real.logb 2 (ρ / (k : ℝ) * a i) =
        ∑ i : Fin k, Real.logb 2 (g i / a i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.logb_div (mul_pos hρk (hg i)).ne' (mul_pos hρk (ha i)).ne',
      mul_div_mul_left _ _ hρk.ne']
  linarith

private lemma tendsto_sum_logb_of_tendsto_one {k : ℕ} {f : ℕ → Fin k → ℝ}
    (hf : ∀ i : Fin k, Filter.Tendsto (fun M : ℕ ↦ f M i) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun M : ℕ ↦ ∑ i : Fin k, Real.logb 2 (f M i)) Filter.atTop (nhds 0) := by
  have hcont : ContinuousAt (Real.logb 2) 1 := (Real.continuousAt_log one_ne_zero).div_const _
  have hsum :
      Filter.Tendsto (fun M : ℕ ↦ ∑ i : Fin k, Real.logb 2 (f M i)) Filter.atTop
        (nhds (∑ _i : Fin k, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ by
      simpa [Function.comp_def, Real.logb_one] using hcont.tendsto.comp (hf i)
  simpa only [Finset.sum_const_zero] using hsum

/-- Exact channel Gramian high-SNR capacity gap for $(3, 3)$ tripole-tripole antennas: for fixed
$M \ge 1$ and $\Delta_T \ne 0$, the difference between the canonical water-filling capacity of the
exact Hermitian eigenvalues of $\mathbf{W}^{3 \times 3}$ and
$C_0^{3 \times 3}(\rho, M, D) + \alpha^{3 \times 3}(\epsilon)$ converges as $\rho \to \infty$ to
the log-eigenvalue-ratio sum $\sum_{i=1}^3 \log_2(\lambda_i(\mathbf{W}^{3 \times 3}) /
\lambda_i^{3 \times 3}(\epsilon))$. -/
theorem tendsto_waterfillCapacity_channelGramian3x3_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam Δ_T ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity
            (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues ρ -
          (baseRate3x3 ρ M D η lam + alpha3x3 ε))
      Filter.atTop
      (nhds (∑ i : Fin 3,
        Real.logb 2 (gramian3x3Diag M η lam Δ_T D i / approxEig3x3Vec η lam M D ε i))) := by
  refine (tendsto_waterfillCapacity_sub_sum_logb_approx_atTop (by decide)
    (gramian3x3Diag_pos hM hη hlam hΔ hD) (approxEig3x3Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [waterfillCapacity_channelGramian_three_three M η lam Δ_T hD ρ,
    ← highSnrRate3x3_eq_baseRate3x3_add_alpha3x3 hρ hM hD hη hlam hε, Fin.sum_univ_three]
  simp only [Nat.cast_ofNat, approxEig3x3Vec_zero, approxEig3x3Vec_one, approxEig3x3Vec_two]

/-- Exact channel Gramian high-SNR capacity gap for $(3, 2)$ tripole-dipole antennas: for fixed
$M \ge 1$ and $\Delta_T \ne 0$, the difference between the canonical water-filling capacity of the
exact Hermitian eigenvalues of $\mathbf{W}^{3 \times 2}$ and
$C_0^{3 \times 2}(\rho, M, D) + \alpha^{3 \times 2}(\epsilon)$ converges as $\rho \to \infty$ to
the log-eigenvalue-ratio sum $\sum_{i=1}^3 \log_2(\lambda_i(\mathbf{W}^{3 \times 2}) /
\lambda_i^{3 \times 2}(\epsilon))$. -/
theorem tendsto_waterfillCapacity_channelGramian3x2_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam Δ_T ε : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity
            (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues ρ -
          (baseRate3x2 ρ M D η lam + alpha3x2 ε))
      Filter.atTop
      (nhds (∑ i : Fin 3,
        Real.logb 2 (gramian3x2Diag M η lam Δ_T D i / approxEig3x2Vec η lam M D ε i))) := by
  refine (tendsto_waterfillCapacity_sub_sum_logb_approx_atTop (by decide)
    (gramian3x2Diag_pos hM hη hlam hΔ hD) (approxEig3x2Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [waterfillCapacity_channelGramian_three_two M η lam Δ_T hD ρ,
    ← highSnrRate3x2_eq_baseRate3x2_add_alpha3x2 hρ hM hD hη hlam hε, Fin.sum_univ_three]
  simp only [Nat.cast_ofNat, approxEig3x2Vec_zero, approxEig3x2Vec_one, approxEig3x2Vec_two]

/-- Exact channel Gramian high-SNR capacity gap for $(2, 2)$ dipole-dipole antennas: for fixed
$M \ge 1$ and any $\Delta_T$, the difference between the canonical water-filling capacity of the
exact Hermitian eigenvalues of $\mathbf{W}^{2 \times 2}$ and
$C_0^{2 \times 2}(\rho, M, D) + \alpha^{2 \times 2}(\epsilon)$ converges as $\rho \to \infty$ to
the log-eigenvalue-ratio sum $\sum_{i=1}^2 \log_2(\lambda_i(\mathbf{W}^{2 \times 2}) /
\lambda_i^{2 \times 2}(\epsilon))$. -/
theorem tendsto_waterfillCapacity_channelGramian2x2_sub_highSnr_atTop {M : ℕ} (hM : 1 ≤ M)
    {D η lam : ℝ} (hD : 0 < D) (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity
            (channelGramian_isHermitian M 2 2 (by decide) (by decide) η lam Δ_T D).eigenvalues ρ -
          (baseRate2x2 ρ M D η lam + alpha2x2 ε))
      Filter.atTop
      (nhds (∑ i : Fin 2,
        Real.logb 2 (gramian2x2Diag M η lam Δ_T D i / approxEig2x2Vec η lam M D ε i))) := by
  refine (tendsto_waterfillCapacity_sub_sum_logb_approx_atTop (by decide)
    (gramian2x2Diag_pos M hη hlam Δ_T hD) (approxEig2x2Vec_pos hη hlam hM hD hε)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [waterfillCapacity_channelGramian_two_two M η lam Δ_T hD ρ,
    ← highSnrRate2x2_eq_baseRate2x2_add_alpha2x2 hρ hM hD hη hlam hε, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, approxEig2x2Vec_zero, approxEig2x2Vec_one]

/-- Continuum vanishing of the $(3, 3)$ high-SNR capacity approximation residual: as $M \to \infty$
with $M \Delta_T(M) \to \epsilon D$,
$\sum_{i=1}^3 \log_2(\lambda_i(\mathbf{W}^{3 \times 3}) / \lambda_i^{3 \times 3}(\epsilon)) \to 0$.
-/
theorem tendsto_sum_logb_gramian3x3Diag_div_approxEig3x3Vec_seq
    {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D))) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ∑ i : Fin 3,
          Real.logb 2 (gramian3x3Diag M η lam (Δ_T M) D i / approxEig3x3Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_sum_logb_of_tendsto_one fun i ↦
    tendsto_gramian3x3Diag_div_approxEig3x3Vec_seq hη hlam hD hε hΔ i

/-- Continuum vanishing of the $(3, 2)$ high-SNR capacity approximation residual: as $M \to \infty$
with $M \Delta_T(M) \to \epsilon D$,
$\sum_{i=1}^3 \log_2(\lambda_i(\mathbf{W}^{3 \times 2}) / \lambda_i^{3 \times 2}(\epsilon)) \to 0$.
-/
theorem tendsto_sum_logb_gramian3x2Diag_div_approxEig3x2Vec_seq
    {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D))) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ∑ i : Fin 3,
          Real.logb 2 (gramian3x2Diag M η lam (Δ_T M) D i / approxEig3x2Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_sum_logb_of_tendsto_one fun i ↦
    tendsto_gramian3x2Diag_div_approxEig3x2Vec_seq hη hlam hD hε hΔ i

/-- Continuum vanishing of the $(2, 2)$ high-SNR capacity approximation residual: as $M \to \infty$
with $M \Delta_T(M) \to \epsilon D$,
$\sum_{i=1}^2 \log_2(\lambda_i(\mathbf{W}^{2 \times 2}) / \lambda_i^{2 \times 2}(\epsilon)) \to 0$.
-/
theorem tendsto_sum_logb_gramian2x2Diag_div_approxEig2x2Vec_seq
    {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {Δ_T : ℕ → ℝ}
    (hΔ : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) Filter.atTop (nhds (ε * D))) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ∑ i : Fin 2,
          Real.logb 2 (gramian2x2Diag M η lam (Δ_T M) D i / approxEig2x2Vec η lam M D ε i))
      Filter.atTop (nhds 0) :=
  tendsto_sum_logb_of_tendsto_one fun i ↦
    tendsto_gramian2x2Diag_div_approxEig2x2Vec_seq hη hlam hD hε hΔ i

/-! ### Part 5: Erratum 3 (`alpha2x2` at `0`) and optimal spacing / ULA length -/

/-- Exact value of $\alpha^{2 \times 2}$ at $\epsilon = 0$:
$\alpha^{2 \times 2}(0) = \log_2(8 \cdot 1 \cdot (3 + 5)) = \log_2(64) = 6$. -/
@[simp]
theorem alpha2x2_zero : alpha2x2 0 = 6 := by
  rw [alpha2x2_def, zeta_zero]
  have h64 :
      (8 * 1 * (3 * 1 + (3 * (0 : ℝ) ^ 2 + 5) / (0 ^ 2 + 1) ^ 2)) = (2 : ℝ) ^ (6 : ℕ) := by
    norm_num
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [h64, Real.logb_pow, Real.logb, div_self hlog2]
  norm_num

/-- Counterexample to the printed $\alpha^{2 \times 2}(0) \approx 0$ entry:
$\alpha^{2 \times 2}(0) = 6 \ne 0$. -/
theorem alpha2x2_zero_ne_zero : alpha2x2 0 ≠ 0 := by
  rw [alpha2x2_zero]; norm_num

/-- Continuous limit of $\alpha^{2 \times 2}(\epsilon)$ at $\epsilon = 0$:
$\lim_{\epsilon \to 0} \alpha^{2 \times 2}(\epsilon) = 6$. -/
theorem tendsto_alpha2x2_zero : Filter.Tendsto alpha2x2 (nhds 0) (nhds 6) := by
  let f : ℝ → ℝ := fun ε ↦ 8 * zeta ε * (3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2)
  have hf_cont : Continuous f := by
    refine (continuous_const.mul continuous_zeta).mul
      ((continuous_const.mul continuous_zeta).add ?_)
    exact (by fun_prop : Continuous fun ε : ℝ ↦ 3 * ε ^ 2 + 5).div
      (by fun_prop : Continuous fun ε : ℝ ↦ (ε ^ 2 + 1) ^ 2) (fun ε ↦ by positivity)
  have hf0 : f 0 = 64 := by dsimp [f]; norm_num
  have hf_tend : Filter.Tendsto f (nhds 0) (nhds 64) := by
    simpa only [hf0] using (hf_cont.continuousAt (x := 0)).tendsto
  have hlog_cont : ContinuousAt (Real.logb 2) 64 :=
    (Real.continuousAt_log (by norm_num : (64 : ℝ) ≠ 0)).div_const _
  have hlog64 : Real.logb 2 64 = 6 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [h64, Real.logb_pow, Real.logb, div_self hlog2]
    norm_num
  have hcomp : Filter.Tendsto (fun ε : ℝ ↦ Real.logb 2 (f ε)) (nhds 0) (nhds 6) := by
    simpa only [Function.comp_def, hlog64] using hlog_cont.tendsto.comp hf_tend
  exact hcomp.congr fun ε ↦ (alpha2x2_def ε).symm

/-- Right-hand limit of the literal expression `eq:alpha_2x2` (without extending
$\arctan(\epsilon)/\epsilon$ at $0$): as $\epsilon \to 0^+$, the literal formula converges to
$6 \ne 0$. -/
theorem tendsto_alpha2x2_raw_nhdsWithin_zero :
    Filter.Tendsto
      (fun ε : ℝ ↦
        Real.logb 2
          (8 * (Real.arctan ε / ε) *
            (3 * (Real.arctan ε / ε) + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 6) := by
  refine (tendsto_alpha2x2_zero.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
  rw [alpha2x2_def, zeta_of_ne_zero hε0]

/-- The aperture gain $\alpha^{2 \times 2}$ is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_alpha2x2 : StrictAntiOn alpha2x2 (Set.Ici 0) := by
  intro a ha b hb hab
  rw [alpha2x2_def, alpha2x2_def]
  have hzeta : zeta b < zeta a := strictAntiOn_zeta ha hb hab
  have hrat : (3 * b ^ 2 + 5) / (b ^ 2 + 1) ^ 2 < (3 * a ^ 2 + 5) / (a ^ 2 + 1) ^ 2 :=
    strictAntiOn_ratTerm2x2 ha hb hab
  have hzb : 0 < zeta b := zeta_pos b
  have hprod :
      8 * zeta b * (3 * zeta b + (3 * b ^ 2 + 5) / (b ^ 2 + 1) ^ 2) <
        8 * zeta a * (3 * zeta a + (3 * a ^ 2 + 5) / (a ^ 2 + 1) ^ 2) :=
    mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
  exact Real.logb_lt_logb (by norm_num) (by positivity) hprod

/-- For every $\epsilon > 0$, $\alpha^{2 \times 2}(\epsilon) < \alpha^{2 \times 2}(0)$, proving
that $\epsilon^* = 0$ is the unique global maximizer of $\alpha^{2 \times 2}$ on $[0, \infty)$. -/
theorem alpha2x2_lt_alpha2x2_zero {ε : ℝ} (hε : 0 < ε) : alpha2x2 ε < alpha2x2 0 :=
  strictAntiOn_alpha2x2 (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hε.le) hε

/-- For every $\epsilon > 0$, $\alpha^{2 \times 2}(\epsilon) < 6$. -/
theorem alpha2x2_lt_six_of_pos {ε : ℝ} (hε : 0 < ε) : alpha2x2 ε < 6 := by
  rw [← alpha2x2_zero]; exact alpha2x2_lt_alpha2x2_zero hε

/-- Optimal inter-element spacing formula $\Delta_T^* = \epsilon^* \frac{D}{M}$. -/
noncomputable def optimalSpacing (ε_star D : ℝ) (M : ℕ) : ℝ := ε_star * (D / (M : ℝ))

/-- Physical ULA aperture length $L_{\mathrm{ULA}} = 2 M \Delta_T$. -/
noncomputable def ulaLength (M : ℕ) (Δ_T : ℝ) : ℝ := 2 * (M : ℝ) * Δ_T

lemma optimalSpacing_def (ε_star D : ℝ) (M : ℕ) :
    optimalSpacing ε_star D M = ε_star * (D / (M : ℝ)) := by rfl

lemma ulaLength_def (M : ℕ) (Δ_T : ℝ) : ulaLength M Δ_T = 2 * (M : ℝ) * Δ_T := by rfl

/-- Evaluating the half-aperture ratio $\epsilon = M \Delta_T / D$ at
$\Delta_T^* = \epsilon^* D / M$ recovers $\epsilon^*$ whenever $M \ne 0$ and $D \ne 0$. -/
@[simp]
theorem apertureRatio_optimalSpacing (ε_star : ℝ) {D : ℝ} (hD : D ≠ 0) {M : ℕ} (hM : M ≠ 0) :
    apertureRatio M (optimalSpacing ε_star D M) D = ε_star := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [apertureRatio_def, optimalSpacing_def]; field_simp [hD, hM0]

/-- The optimal ULA length $L_{\mathrm{ULA}} = 2 M \Delta_T^*$ equals $2 \epsilon^* D$, independent
of the half-array count $M \ge 1$. -/
@[simp]
theorem ulaLength_optimalSpacing (ε_star D : ℝ) {M : ℕ} (hM : M ≠ 0) :
    ulaLength M (optimalSpacing ε_star D M) = 2 * ε_star * D := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [ulaLength_def, optimalSpacing_def]; field_simp [hM0]

/-- At the reported numerical optima $\epsilon^*_{3 \times 3} = 0.9058$ and
$\epsilon^*_{3 \times 2} = 0.7144$, the ULA sizes satisfy
$L_{\mathrm{ULA}}^{3 \times 3} = 2 \times 0.9058 D$ and
$L_{\mathrm{ULA}}^{3 \times 2} = 2 \times 0.7144 D$. -/
theorem ulaLength_reported_optima (D : ℝ) {M : ℕ} (hM : M ≠ 0) :
    ulaLength M (optimalSpacing (9058 / 10000) D M) = 2 * (9058 / 10000) * D ∧
      ulaLength M (optimalSpacing (7144 / 10000) D M) = 2 * (7144 / 10000) * D :=
  ⟨ulaLength_optimalSpacing _ D hM, ulaLength_optimalSpacing _ D hM⟩

end Papers.arxiv_2311_18334

end
