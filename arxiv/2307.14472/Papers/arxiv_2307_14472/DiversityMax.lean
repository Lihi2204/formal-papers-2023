module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v1),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14472.CriticalPhi
public import Papers.arxiv_2307_14472.RenyiDensity
public import Papers.arxiv_2307_14472.ThermodynamicLimit

import PaperLib.Analysis.SpecialFunctions.RealPolylog
import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Diversity Maximization, Monotonicity, and Phase-Crossing Analysis

Formalizes the boundary limits, interior diversity maximization, stationarity equations,
order/temperature monotonicity, maximizer shift, and phase-crossing behavior of `renyiDensity`
from Section 3 and Fig. 1 of *R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v1`):

* Boundary limits `r → 0⁺` and `r → 1⁻` for `thermoPotential`, `∂_β thermoPotential`,
  `maxEnergyDensity`, and `renyiDensity`.
* Continuity of `renyiDensity lam β` on `(0, 1)`, strict positivity at `r = 2 / 3`, existence of
  an interior maximizer `maxRenyiDensity lam β`, and first-order stationarity (`Eqs. (hphi1)`,
  `(hphi11)` with the corrected `β` factor at `λ = 1`).
* Closed form `maxRenyiDensity 0 β = log 2` with unique maximizer `r = 1 / 2`, antitonicity of
  `maxRenyiDensity` in `λ` and `β ≥ 0`, strict bound `maxRenyiDensity lam β < log 2` for
  `0 < lam`, `β ≠ 0` (via global strict convexity of `β ↦ thermoPotential β r`), and failure of
  `β`-antitonicity for `β < 0`.
* Maximizer shift `1 / 2 < r*` for `thermoPotential β` (`1 ≤ β`), phase-crossing bounds
  `critR (5 / 2) < r*` (`λ = 1`, and `min r_c r_{c,λ} < r*` for `0 < λ ≠ 1`) and
  `critR (5 / 2) < r* < critR 5` (`λ = 2`, `β = 5 / 2`), `1 / 2 < critR (5 / 2)`, and the
  negative-`β` shift witness at `(λ, β) = (∞, -1)`.

## Main declarations

* `tendsto_thermoPotential_nhdsGT_zero`, `tendsto_thermoPotential_nhdsLT_one`,
  `tendsto_deriv_thermoPotential_beta_nhdsGT_zero`,
  `tendsto_deriv_thermoPotential_beta_nhdsLT_one`, `tendsto_maxEnergyDensity_nhdsGT_zero`,
  `tendsto_maxEnergyDensity_nhdsLT_one`, `tendsto_renyiDensity_r_nhdsGT_zero`,
  `tendsto_renyiDensity_r_nhdsLT_one`.
* `continuousOn_renyiDensity_r`, `renyiDensity_two_thirds_pos`, `maxRenyiDensity`,
  `maxRenyiDensity_pos`, `exists_isMaxOn_renyiDensity`, `eq_hphi1_of_isMaxOn`,
  `eq_hphi11_of_isMaxOn`.
* `maxRenyiDensity_zero`, `renyiDensity_zero_eq_log_two_iff`, `maxRenyiDensity_antitone_order`,
  `maxRenyiDensity_antitoneOn_beta`, `strictConvexOn_thermoPotential_beta`,
  `maxRenyiDensity_lt_log_two_of_ne_zero`, `maxRenyiDensity_beta_zero`,
  `not_antitone_maxRenyiDensity_beta`.
* `isMaxOn_thermoPotential_gt_half`, `isMaxOn_renyiDensity_gt_critR_five_halves`,
  `isMaxOn_renyiDensity_ofReal_gt_min_critR`, `isMaxOn_renyiDensity_two_five_halves_lt_critR`,
  `critR_five_halves_gt_half`, `renyiDensity_top_neg_one_half_lt_three_fifths`,
  `standing_hypotheses_nonvacuity`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v1`):
  - Section 3 (`L540-L559`) and Fig. 1 (`L334-L356`).

## Formalization Notes

* `eq_hphi11_of_isMaxOn`: `main.tex:549` (`Eq. (hphi11)`) omits the `β` factor in the second term
  (inherited from `Eq. (h1)`), writing `∂_r φ - ∂_{β r}^2 φ = 0` instead of
  `∂_r φ - β ∂_r ∂_β φ = 0`.
* `not_antitone_maxRenyiDensity_beta`, `renyiDensity_top_neg_one_half_lt_three_fifths`:
  `main.tex:558` states that increasing `β` decreases the maximum of `h_λ` and shifts it to
  larger `r`; under the physical `β ≥ 0` inverse-temperature convention this holds
  (`maxRenyiDensity_antitoneOn_beta`), whereas for negative `β < 0` the maximum value decreases
  (`maxRenyiDensity lam (-1) < maxRenyiDensity lam 0 = log 2`) and `h_∞(-1, 1 / 2) <
  h_∞(-1, 3 / 5)` (ruling out `r = 1 / 2` as a maximizer).
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators ENNReal Finset Topology
open Filter

/-! ### 1. Boundary Limits `r → 0⁺` and `r → 1⁻` -/

/-- For every `β : ℝ`, `thermoPotential β r → 0` as `r → 0⁺`. -/
theorem tendsto_thermoPotential_nhdsGT_zero (β : ℝ) :
    Tendsto (thermoPotential β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  by_cases hβ : 2 < β
  · have h0 : Tendsto (fun r : ℝ ↦ r * Real.log (riemannZeta (β : ℂ)).re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_id.mul_const _).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact h0.congr' (Eventually.mono (Ioo_mem_nhdsGT (critR_pos hβ)) fun r hr ↦
      (thermoPotential_of_le hr.2.le).symm)
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let M : ℝ := |generatingFun β (ε / 2)| + 1; have hM : 0 < M := by positivity
    refine ⟨min 1 ((ε / 2) / M), lt_min one_pos (div_pos (half_pos hε) hM), fun r hr hd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hd
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr, hd.trans_le (min_le_left _ _)⟩
    have h2 : r * |generatingFun β (ε / 2)| < ε / 2 :=
      ((mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) hr.le).trans_lt
        (mul_lt_mul_of_pos_right (hd.trans_le (min_le_right _ _)) hM)).trans_eq
        (div_mul_cancel₀ _ hM.ne')
    rw [Real.dist_eq, sub_zero, abs_of_pos (thermoPotential_pos β hr_mem)]
    linarith [thermoPotential_le_add_mul_generatingFun β hr_mem (half_pos hε),
      mul_le_mul_of_nonneg_left (le_abs_self (generatingFun β (ε / 2))) hr.le]

private lemma exp_neg_le_polylog (s : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    z ≤ Real.polylog s z := by
  rw [Real.polylog_def]
  simpa using (Real.summable_polylog_term s (by rwa [abs_of_pos hz0])).le_tsum 0
    fun _ _ ↦ by positivity

private lemma tsum_shift_sq_half {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1 / 2) (hsz : Summable fun n ↦ z ^ (n + 1) * c n)
    (hsh : Summable fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * c n) :
    ∑' m : ℕ, z ^ ((m + 1) + 1) * c (m + 1) ≤
      (4 * z ^ 2) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * c n := by
  have hpow (m : ℕ) : z ^ (m + 1 + 1) ≤ (4 * z ^ 2) * (1 / 2 : ℝ) ^ (m + 1 + 1) := by
    calc z ^ (m + 1 + 1) = (2 * z) ^ (m + 1 + 1) * (1 / 2 : ℝ) ^ (m + 1 + 1) := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (2 * z) ^ 2 * (1 / 2 : ℝ) ^ (m + 1 + 1) := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)) (by positivity)
      _ = 4 * z ^ 2 * (1 / 2 : ℝ) ^ (m + 1 + 1) := by ring
  have hle := ((summable_nat_add_iff 1).mpr hsz).tsum_le_tsum (fun m ↦ by
    simpa [Nat.add_comm 1 m, mul_assoc] using mul_le_mul_of_nonneg_right (hpow m) (hc (m + 1)))
    (((summable_nat_add_iff 1).mpr hsh).mul_left (4 * z ^ 2))
  rw [tsum_mul_left] at hle; refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← hsh.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 1) (hc 0)]

private lemma polylog_sub_self_le {s z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    Real.polylog s z - z ≤ 4 * Real.polylog s (1 / 2) * z ^ 2 := by
  have hsz := Real.summable_polylog_term s (by rw [abs_of_pos hz0]; linarith)
  have hsh := Real.summable_polylog_term s (by norm_num : |(1 / 2 : ℝ)| < 1)
  have ht := tsum_shift_sq_half (c := fun n ↦ ((n + 1 : ℝ) ^ s)⁻¹) (fun _ ↦ by positivity)
    hz0.le hz1 (by simpa only [div_eq_mul_inv] using hsz)
    (by simpa only [div_eq_mul_inv] using hsh)
  simp_rw [← div_eq_mul_inv, ← Real.polylog_def] at ht
  rw [Real.polylog_def, hsz.tsum_eq_zero_add]
  simp only [zero_add, pow_one, Nat.cast_zero, Real.one_rpow, div_one, add_sub_cancel_left]
  linarith

private lemma tendsto_one_sub_rMap_mul_alpha_atTop (β : ℝ) :
    Tendsto (fun α : ℝ ↦ (1 - rMap β α) * α) atTop (nhds 0) := by
  let C : ℝ := 4 * Real.polylog (β - 1) (1 / 2)
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num) (Real.polylog_nonneg_of_nonneg _ (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact mul_nonneg (sub_nonneg.mpr (rMap_lt_one β hα).le) hα.le
  · filter_upwards [eventually_ge_atTop (Real.log 2)] with α hα
    have hα_pos : 0 < α := lt_of_lt_of_le (Real.log_pos one_lt_two) hα
    let z : ℝ := Real.exp (-α); have hz0 : 0 < z := Real.exp_pos _
    have hz_half : z ≤ 1 / 2 := by
      simpa [z, Real.exp_neg, Real.exp_log two_pos, one_div] using
        Real.exp_le_exp.mpr (neg_le_neg hα)
    have hz_lt : z < 1 := hz_half.trans_lt (by norm_num)
    have hden_pos := Real.polylog_pos (β - 1) ⟨hz0, hz_lt⟩
    have h1r : 1 - rMap β α ≤ C * z := by
      rw [rMap_def, one_sub_div hden_pos.ne']
      have hnum := (sub_le_sub_left (exp_neg_le_polylog β hz0 hz_lt) _).trans
        (polylog_sub_self_le (s := β - 1) hz0 hz_half)
      exact ((div_le_div_of_nonneg_right hnum hden_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hz0
          (exp_neg_le_polylog (β - 1) hz0 hz_lt))).trans_eq
        (by dsimp only [C]; field_simp [hz0.ne'])
    exact (mul_le_mul_of_nonneg_right h1r hα_pos.le).trans_eq (by dsimp only [z]; ring)

/-- For every `β : ℝ`, `thermoPotential β r → 0` as `r → 1⁻`. -/
theorem tendsto_thermoPotential_nhdsLT_one (β : ℝ) :
    Tendsto (thermoPotential β) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hexp0 : Tendsto (fun α : ℝ ↦ Real.exp (-α)) atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      Real.tendsto_exp_neg_atTop_nhds_zero (Eventually.of_forall fun α ↦ (Real.exp_pos _).ne')
  have hlog_div : Tendsto
      (fun α : ℝ ↦ Real.log (Real.polylog β (Real.exp (-α)) / Real.exp (-α))) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      ((Real.tendsto_polylog_div_self_nhdsNE_zero β).comp hexp0)
  have hphi_α : Tendsto (fun α : ℝ ↦ α + rMap β α * generatingFun β α) atTop (nhds 0) := by
    have hsum :=
      (tendsto_one_sub_rMap_mul_alpha_atTop β).add ((tendsto_rMap_atTop β).mul hlog_div)
    rw [zero_add, mul_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
    rw [generatingFun_def, Real.log_div (Real.polylog_pos β hz).ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  refine (hphi_α.comp (tendsto_saddleAlpha_nhdsLT_one β)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (critR_lt_one β)] with r hr
  dsimp only [Function.comp_apply]; rw [thermoPotential_of_gt hr.1, rMap_saddleAlpha hr.1 hr.2]

private lemma deriv_thermoPotential_beta_le_eq (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hle : r ≤ critR β) :
    deriv (fun b ↦ thermoPotential b r) β =
      r * (deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re) := by
  rw [(hasDerivAt_thermoPotential_beta β hr).deriv,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle)]; ring

private lemma deriv_thermoPotential_beta_fluid_eq_polylog (β : ℝ) {r : ℝ}
    (hr1 : critR β < r) (hr2 : r < 1) :
    deriv (fun b ↦ thermoPotential b r) β =
      polylogBetaDeriv β (saddleAlpha β r) /
        Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) := by
  have hr : r ∈ Set.Ioo 0 1 := ⟨(critR_nonneg β).trans_lt hr1, hr2⟩
  rw [(hasDerivAt_thermoPotential_beta β hr).deriv, ite_eq_left_iff.mpr fun h ↦ absurd hr1 h]
  have hz : Real.exp (-saddleAlpha β r) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (saddleAlpha_pos hr1 hr2))⟩
  have hr_eq : r = Real.polylog β (Real.exp (-saddleAlpha β r)) /
      Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) :=
    (rMap_saddleAlpha hr1 hr2).symm.trans (rMap_def β (saddleAlpha β r))
  conv_lhs => arg 1; arg 1; rw [hr_eq]
  field_simp [(Real.polylog_pos β hz).ne', (Real.polylog_pos (β - 1) hz).ne']

private lemma tendsto_exp_neg_nhdsGT_zero :
    Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa [Function.comp_def] using
      ((Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (h : 0 < _) ↦
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))

/-- For every `β : ℝ`, `∂_β thermoPotential β r → 0` as `r → 0⁺`. -/
theorem tendsto_deriv_thermoPotential_beta_nhdsGT_zero (β : ℝ) :
    Tendsto (fun r ↦ deriv (fun b ↦ thermoPotential b r) β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  by_cases hβ : 2 < β
  · let c : ℝ := deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re
    have h0 : Tendsto (fun r : ℝ ↦ r * c) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_id.mul_const c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact h0.congr' (Eventually.mono (Ioo_mem_nhdsGT (critR_pos hβ)) fun r hr ↦
      (deriv_thermoPotential_beta_le_eq β ⟨hr.1, hr.2.trans (critR_lt_one β)⟩ hr.2.le).symm)
  · have hcr0 : critR β = 0 := critR_of_le_two (not_lt.mp hβ)
    have hα_lim : Tendsto (fun α : ℝ ↦ polylogBetaDeriv β α /
        Real.polylog (β - 1) (Real.exp (-α))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually
          (Iio_mem_nhds (half_pos hε)))
      let C : ℝ := ∑ n ∈ Finset.range N, Real.log (n + 1 : ℝ) / ((n + 1 : ℝ) ^ β)
      have hden_top : Tendsto (fun α : ℝ ↦ Real.polylog (β - 1) (Real.exp (-α)))
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        (Real.tendsto_polylog_nhdsLT_one_of_le_one (by linarith)).comp tendsto_exp_neg_nhdsGT_zero
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_const_nhds.div_atTop
        hden_top : Tendsto (fun α ↦ C / Real.polylog (β - 1) (Real.exp (-α))) _ (nhds 0))
        (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun α hα hdist ↦ ?_⟩
      have hz_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
      have hden_pos := Real.polylog_pos (β - 1) ⟨Real.exp_pos _, hz_lt⟩
      have hsum_d := summable_polylogBetaDeriv_term β hα
      have hsum_p := Real.summable_polylog_term (β - 1)
        (by rw [abs_of_pos (Real.exp_pos _)]; exact hz_lt)
      have hterm (k : ℕ) : Real.log ((k + N : ℕ) + 1 : ℝ) * (Real.exp (-α)) ^ ((k + N : ℕ) + 1) /
            ((k + N : ℕ) + 1 : ℝ) ^ β ≤ (ε / 2) *
          ((Real.exp (-α)) ^ ((k + N : ℕ) + 1) / ((k + N : ℕ) + 1 : ℝ) ^ (β - 1)) := by
        let m : ℝ := ((k + N : ℕ) + 1 : ℝ); have hm : 0 < m := by positivity
        have hlog : Real.log m ≤ (ε / 2) * m :=
          ((div_lt_iff₀ hm).mp (by simpa [m] using hN (k + N) (Nat.le_add_left N k))).le
        calc Real.log m * Real.exp (-α) ^ ((k + N : ℕ) + 1) / m ^ β
            ≤ (ε / 2 * m) * Real.exp (-α) ^ ((k + N : ℕ) + 1) / m ^ β := by gcongr
          _ = (ε / 2) * (Real.exp (-α) ^ ((k + N : ℕ) + 1) / m ^ (β - 1)) := by
              rw [Real.rpow_sub hm, Real.rpow_one]; field_simp [hm.ne']
      have htail : ∑' k : ℕ, Real.log ((k + N : ℕ) + 1 : ℝ) *
            (Real.exp (-α)) ^ ((k + N : ℕ) + 1) / ((k + N : ℕ) + 1 : ℝ) ^ β ≤
          (ε / 2) * Real.polylog (β - 1) (Real.exp (-α)) := by
        refine (((summable_nat_add_iff N).mpr hsum_d).tsum_le_tsum hterm
          (((summable_nat_add_iff N).mpr hsum_p).mul_left _)).trans_eq tsum_mul_left |>.trans
          (mul_le_mul_of_nonneg_left ?_ (half_pos hε).le)
        rw [Real.polylog_def, ← hsum_p.sum_add_tsum_nat_add N]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have htot : -polylogBetaDeriv β α ≤
          C + (ε / 2) * Real.polylog (β - 1) (Real.exp (-α)) := by
        rw [polylogBetaDeriv_def, neg_neg, ← hsum_d.sum_add_tsum_nat_add N]
        exact add_le_add (Finset.sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
            (pow_le_one₀ (Real.exp_pos _).le hz_lt.le)) (by positivity)) htail
      have hC_bound : C / Real.polylog (β - 1) (Real.exp (-α)) < ε / 2 :=
        (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hδ_lt hα hdist)
      have hdiv_le := (div_le_div_of_nonneg_right htot hden_pos.le).trans_eq
        (by rw [add_div, mul_div_cancel_right₀ _ hden_pos.ne'])
      rw [Real.dist_eq, sub_zero,
        abs_of_neg (div_neg_of_neg_of_pos (polylogBetaDeriv_neg β hα) hden_pos), ← neg_div]
      linarith
    refine (hα_lim.comp (by simpa [hcr0] using tendsto_saddleAlpha_nhdsGT_critR β)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    exact (deriv_thermoPotential_beta_fluid_eq_polylog β (hcr0 ▸ hr.1) hr.2).symm

/-- For every `β : ℝ`, `∂_β thermoPotential β r → 0` as `r → 1⁻`. -/
theorem tendsto_deriv_thermoPotential_beta_nhdsLT_one (β : ℝ) :
    Tendsto (fun r ↦ deriv (fun b ↦ thermoPotential b r) β)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  let d : ℕ → ℝ := fun n ↦ Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ β
  let C : ℝ := 4 * (-polylogBetaDeriv β (Real.log 2))
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num)
    (neg_nonneg.mpr (polylogBetaDeriv_neg β (Real.log_pos one_lt_two)).le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_saddleAlpha_nhdsLT_one β)).const_mul C).neg) tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (critR_lt_one β), (tendsto_saddleAlpha_nhdsLT_one β).eventually
        (eventually_ge_atTop (Real.log 2))] with r hr hα_ge
    let α := saddleAlpha β r; let z := Real.exp (-α)
    have hα : 0 < α := lt_of_lt_of_le (Real.log_pos one_lt_two) hα_ge
    have hz0 : 0 < z := Real.exp_pos _
    have hz_half : z ≤ 1 / 2 := by
      simpa [z, Real.exp_neg, Real.exp_log two_pos, one_div] using
        Real.exp_le_exp.mpr (neg_le_neg hα_ge)
    have hz_lt : z < 1 := hz_half.trans_lt (by norm_num)
    have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    have hterm_rw (x : ℝ) (n : ℕ) :
        Real.log (n + 1 : ℝ) * x ^ (n + 1) / (n + 1 : ℝ) ^ β = x ^ (n + 1) * d n := by
      dsimp only [d]; ring
    have hsum_d : Summable fun n ↦ z ^ (n + 1) * d n := by
      simpa only [← hterm_rw z] using summable_polylogBetaDeriv_term β hα
    have hsum_half : Summable fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * d n := by
      simpa only [hhalf, hterm_rw] using
        summable_polylogBetaDeriv_term β (Real.log_pos one_lt_two)
    have hneg_le : -polylogBetaDeriv β α ≤ C * z ^ 2 := by
      have ht := tsum_shift_sq_half (fun n ↦ div_nonneg
        (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])) (by positivity)) hz0.le hz_half
        hsum_d hsum_half
      rw [polylogBetaDeriv_def, neg_neg]; simp_rw [hterm_rw]
      rw [hsum_d.tsum_eq_zero_add, show d 0 = 0 by simp [d], mul_zero, zero_add]
      exact ht.trans_eq (by
        dsimp only [C]; rw [polylogBetaDeriv_def, neg_neg]; simp_rw [← hhalf, hterm_rw]; ring)
    rw [(hasDerivAt_thermoPotential_beta β ⟨(critR_nonneg β).trans_lt hr.1, hr.2⟩).deriv,
      ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h]
    have hden_pos := Real.polylog_pos β ⟨hz0, hz_lt⟩
    change -(C * z) ≤ r * polylogBetaDeriv β α / Real.polylog β z
    rw [neg_le, ← neg_div]
    exact (div_le_div_of_nonneg_right (by nlinarith [hr.2, hneg_le, polylogBetaDeriv_neg β hα])
      hden_pos.le).trans ((div_le_div_of_nonneg_left (mul_nonneg hC_nn (sq_nonneg z)) hz0
        (exp_neg_le_polylog β hz0 hz_lt)).trans_eq (by field_simp [hz0.ne']))
  · filter_upwards [Ioo_mem_nhdsLT (critR_lt_one β)] with r hr
    exact (deriv_thermoPotential_beta_neg β ⟨(critR_nonneg β).trans_lt hr.1, hr.2⟩).le

/-- `maxEnergyDensity r → 0` as `r → 0⁺`. -/
theorem tendsto_maxEnergyDensity_nhdsGT_zero :
    Tendsto maxEnergyDensity (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : Tendsto (fun r : ℝ ↦ -r * Real.log r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((Real.continuous_mul_log.tendsto 0).neg.mono_left nhdsWithin_le_nhds).congr
      fun r ↦ (neg_mul r (Real.log r)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  exacts [maxEnergyDensity_nonneg hr, maxEnergyDensity_le_neg_mul_log hr]

/-- `maxEnergyDensity r → 0` as `r → 1⁻`. -/
theorem tendsto_maxEnergyDensity_nhdsLT_one :
    Tendsto maxEnergyDensity (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hc : Tendsto (fun r : ℝ ↦ -r * Real.log r) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa [Real.log_one] using ((Real.continuous_mul_log.tendsto 1).neg.mono_left
      nhdsWithin_le_nhds).congr fun r ↦ (neg_mul r (Real.log r)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exacts [maxEnergyDensity_nonneg hr, maxEnergyDensity_le_neg_mul_log hr]

private lemma tendsto_renyiDensity_of_limits {F : Filter ℝ} (lam : ℝ≥0∞) (β : ℝ)
    (hphi : ∀ b : ℝ, Tendsto (thermoPotential b) F (nhds 0))
    (hd : Tendsto (fun r ↦ deriv (fun b ↦ thermoPotential b r) β) F (nhds 0))
    (hmax : Tendsto maxEnergyDensity F (nhds 0)) :
    Tendsto (renyiDensity lam β) F (nhds 0) := by
  by_cases h0 : lam = 0; · subst h0; simpa [funext (renyiDensity_zero β)] using hphi 0
  by_cases h1 : lam = 1
  · subst h1; simpa [funext (renyiDensity_one β)] using (hphi β).sub (hd.const_mul β)
  by_cases htop : lam = ∞
  · subst htop; rcases le_or_gt 0 β with hβ | hβ
    · simpa [funext (renyiDensity_top_of_nonneg hβ)] using hphi β
    · simpa [funext (renyiDensity_top_of_neg hβ)] using (hphi β).add (hmax.const_mul β)
  have hcoe := ENNReal.ofReal_toReal htop
  have hlim : Tendsto (fun r ↦ (thermoPotential (lam.toReal * β) r -
      lam.toReal * thermoPotential β r) / (1 - lam.toReal)) F (nhds 0) := by
    simpa using ((hphi (lam.toReal * β)).sub ((hphi β).const_mul lam.toReal)).div_const _
  exact hlim.congr fun r ↦ by
    rw [← hcoe, renyiDensity_ofReal (ENNReal.toReal_pos h0 htop)
      (fun h ↦ h1 ((ENNReal.toReal_eq_one_iff lam).mp h)) β r, hcoe]

/-- For every `lam : ℝ≥0∞` and `β : ℝ`, `renyiDensity lam β r → 0` as `r → 0⁺`. -/
theorem tendsto_renyiDensity_r_nhdsGT_zero (lam : ℝ≥0∞) (β : ℝ) :
    Tendsto (renyiDensity lam β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_renyiDensity_of_limits lam β tendsto_thermoPotential_nhdsGT_zero
    (tendsto_deriv_thermoPotential_beta_nhdsGT_zero β) tendsto_maxEnergyDensity_nhdsGT_zero

/-- For every `lam : ℝ≥0∞` and `β : ℝ`, `renyiDensity lam β r → 0` as `r → 1⁻`. -/
theorem tendsto_renyiDensity_r_nhdsLT_one (lam : ℝ≥0∞) (β : ℝ) :
    Tendsto (renyiDensity lam β) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
  tendsto_renyiDensity_of_limits lam β tendsto_thermoPotential_nhdsLT_one
    (tendsto_deriv_thermoPotential_beta_nhdsLT_one β) tendsto_maxEnergyDensity_nhdsLT_one

/-! ### 2. Continuity, Interior Maximization, and Stationarity (`Eqs. (hphi1), (hphi11)`) -/

private lemma continuousOn_polylogBetaDeriv (β : ℝ) :
    ContinuousOn (polylogBetaDeriv β) (Set.Ioi 0) := by
  intro α₀ hα₀; rw [Set.mem_Ioi] at hα₀
  have hcont : ContinuousOn (fun α : ℝ ↦
      ∑' n : ℕ, Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ β)
      (Set.Ioi (α₀ / 2)) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop (disch := intro; positivity))
      (summable_polylogBetaDeriv_term β (half_pos hα₀)) fun n α hα ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (mul_nonneg (Real.log_nonneg hn1) (by positivity)) (by positivity))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hα])) _)
      (Real.log_nonneg hn1)) (by positivity)
  exact (((hcont.continuousAt (Ioi_mem_nhds (half_lt_self hα₀))).neg).congr
    (Eventually.of_forall fun α ↦ (polylogBetaDeriv_def β α).symm)).continuousWithinAt

private lemma summable_log_div_rpow_of_one_lt {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s) := by
  let eps : ℝ := (s - 1) / 2; have heps : 0 < eps := by dsimp only [eps]; linarith
  have hp : Summable (fun n : ℕ ↦ eps⁻¹ * ((1 : ℝ) / (n + 1 : ℝ) ^ ((s + 1) / 2))) :=
    (((Real.summable_polylog_term_one_iff ((s + 1) / 2)).mpr (by linarith)).congr
      fun n ↦ by simp).mul_left eps⁻¹
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (Real.log_nonneg (by linarith))
    (by positivity)) (fun n ↦ ?_) hp
  have hn0 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlog : Real.log (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ eps / eps := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ eps)
    rw [Real.log_rpow hn0] at h; exact (le_div_iff₀ heps).mpr (by linarith)
  have hpow : (n + 1 : ℝ) ^ eps * ((n + 1 : ℝ) ^ s)⁻¹ = ((n + 1 : ℝ) ^ ((s + 1) / 2))⁻¹ := by
    rw [← Real.rpow_neg hn0.le, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
    congr 1; dsimp only [eps]; ring
  refine (div_le_div_of_nonneg_right hlog (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv _ ((n + 1 : ℝ) ^ s), div_eq_mul_inv _ eps,
    mul_right_comm _ eps⁻¹, hpow, ← one_div, mul_comm]

private lemma tendsto_polylogBetaDeriv_nhdsGT_zero {β : ℝ} (hβ : 1 < β) :
    Tendsto (polylogBetaDeriv β) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β)) := by
  have hdom : Tendsto (fun α : ℝ ↦
      ∑' n : ℕ, Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ β)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_log_div_rpow_of_one_lt hβ)
      (fun n ↦ ?_) ?_
    · have hexp1 : Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa [Function.comp_def] using
          ((Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul (hexp1.pow (n + 1))).div_const ((n + 1 : ℝ) ^ β)
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) n
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      have hexp_le : (Real.exp (-α)) ^ (n + 1) ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (mul_nonneg (Real.log_nonneg hn1) (by positivity)) (by positivity))]
      exact div_le_div_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left hexp_le (Real.log_nonneg hn1)) (by positivity)
  rw [(hasDerivAt_re_riemannZeta hβ).deriv]
  exact hdom.neg.congr fun α ↦ (polylogBetaDeriv_def β α).symm

/-- Continuity of `r ↦ ∂_β thermoPotential β r` on `(0, 1)`. -/
theorem continuousOn_deriv_thermoPotential_beta_r (β : ℝ) :
    ContinuousOn (fun r ↦ deriv (fun b ↦ thermoPotential b r) β) (Set.Ioo 0 1) := by
  intro r₀ hr₀
  let c : ℝ := deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re
  rcases lt_trichotomy (critR β) r₀ with hgt | hcr | hlt
  · have hα := saddleAlpha_pos hgt hr₀.2
    have hc_sa : ContinuousAt (saddleAlpha β) r₀ := ((contDiffAt_saddleAlpha hgt hr₀.2).comp r₀
      (contDiff_const.prodMk contDiff_id).contDiffAt).continuousAt
    have hc_num := ((continuousOn_polylogBetaDeriv β).continuousAt (Ioi_mem_nhds hα)).comp hc_sa
    have hz₀ : Real.exp (-saddleAlpha β r₀) ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [Real.exp_pos (-saddleAlpha β r₀)],
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
    have hc_den : ContinuousAt (fun r ↦ Real.polylog (β - 1) (Real.exp (-saddleAlpha β r))) r₀ :=
      ContinuousAt.comp (f := fun r ↦ Real.exp (-saddleAlpha β r))
        ((Real.continuousOn_polylog_Ioo (β - 1)).continuousAt (Ioo_mem_nhds hz₀.1 hz₀.2))
        hc_sa.fun_neg.rexp
    refine (hc_num.div hc_den (Real.polylog_pos (β - 1) ⟨Real.exp_pos _, hz₀.2⟩).ne'
        ).continuousWithinAt.congr_of_eventuallyEq ?_
        (deriv_thermoPotential_beta_fluid_eq_polylog β hgt hr₀.2)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt hr₀.2)] with r hr
    exact deriv_thermoPotential_beta_fluid_eq_polylog β hr.1 hr.2
  · have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hcr; linarith [hr₀.1]
    have hval0 := deriv_thermoPotential_beta_le_eq β hr₀ hcr.ge
    have hc_left : ContinuousWithinAt (fun r ↦ deriv (fun b ↦ thermoPotential b r) β)
        (Set.Iic r₀) r₀ := by
      refine (by fun_prop : ContinuousAt (fun r : ℝ ↦ r * c) r₀
        ).continuousWithinAt.congr_of_eventuallyEq ?_ hval0
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr₀.1),
        self_mem_nhdsWithin] with r hr_pos hr_le
      exact deriv_thermoPotential_beta_le_eq β ⟨hr_pos, hr_le.trans_lt hr₀.2⟩ (hcr ▸ hr_le)
    have hc_right : ContinuousWithinAt (fun r ↦ deriv (fun b ↦ thermoPotential b r) β)
        (Set.Ioi r₀) r₀ := by
      have hz1_ne := (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith : 1 < β - 1))).ne'
      have hz0_ne := (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith : 1 < β))).ne'
      have hval_eq : deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β /
          (riemannZeta ((β - 1 : ℝ) : ℂ)).re = r₀ * c := by
        rw [← hcr, critR_of_gt_two hβ2]; dsimp only [c]; field_simp [hz0_ne, hz1_ne]
      rw [ContinuousWithinAt, hval0, ← hval_eq, ← hcr]
      refine ((((tendsto_polylogBetaDeriv_nhdsGT_zero (β := β) (by linarith)).comp
        (tendsto_saddleAlpha_nhdsGT_critR β)).div (((Real.tendsto_polylog_nhdsLT_one_of_one_lt
        (s := β - 1) (by linarith)).comp tendsto_exp_neg_nhdsGT_zero).comp
        (tendsto_saddleAlpha_nhdsGT_critR β)) hz1_ne)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
      exact (deriv_thermoPotential_beta_fluid_eq_polylog β hr.1 hr.2).symm
    exact ((continuousWithinAt_univ _ _).mp (Set.Iic_union_Ioi (a := r₀) ▸
      hc_left.union hc_right)).continuousWithinAt
  · refine (by fun_prop : ContinuousAt (fun r : ℝ ↦ r * c) r₀
        ).continuousWithinAt.congr_of_eventuallyEq ?_
      (deriv_thermoPotential_beta_le_eq β hr₀ hlt.le)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hr₀.1 hlt)] with r hr
    exact deriv_thermoPotential_beta_le_eq β ⟨hr.1, hr.2.trans (critR_lt_one β)⟩ hr.2.le

/-- For every `lam : ℝ≥0∞` and `β : ℝ`, `renyiDensity lam β` is continuous on `(0, 1)`. -/
theorem continuousOn_renyiDensity_r (lam : ℝ≥0∞) (β : ℝ) :
    ContinuousOn (renyiDensity lam β) (Set.Ioo 0 1) := by
  by_cases h0 : lam = 0
  · subst h0; simpa [funext (renyiDensity_zero β)] using continuousOn_thermoPotential_r 0
  by_cases h1 : lam = 1
  · subst h1; simpa [funext (renyiDensity_one β)] using (continuousOn_thermoPotential_r β).fun_sub
      (continuousOn_const.fun_mul (continuousOn_deriv_thermoPotential_beta_r β))
  by_cases htop : lam = ∞
  · subst htop; rcases le_or_gt 0 β with hβ | hβ
    · simpa [funext (renyiDensity_top_of_nonneg hβ)] using continuousOn_thermoPotential_r β
    · simpa [funext (renyiDensity_top_of_neg hβ)] using (continuousOn_thermoPotential_r β).fun_add
        (continuousOn_const.fun_mul continuousOn_maxEnergyDensity)
  have hcoe := ENNReal.ofReal_toReal htop
  refine (((continuousOn_thermoPotential_r (lam.toReal * β)).fun_sub
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ lam.toReal) (Set.Ioo 0 1)).fun_mul
      (continuousOn_thermoPotential_r β))).div_const (1 - lam.toReal)).congr fun r _ ↦ ?_
  rw [← hcoe, renyiDensity_ofReal (ENNReal.toReal_pos h0 htop)
    (fun h ↦ h1 ((ENNReal.toReal_eq_one_iff lam).mp h)) β r, hcoe]

/-- At `r = 2 / 3`, `renyiDensity lam β (2 / 3) > 0` for all `lam : ℝ≥0∞` and `β : ℝ`. -/
theorem renyiDensity_two_thirds_pos (lam : ℝ≥0∞) (β : ℝ) :
    0 < renyiDensity lam β (2 / 3) := by
  have hr23 : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  suffices htop : 0 < renyiDensity ∞ β (2 / 3) from
    lt_of_lt_of_le htop (renyiDensity_antitone_order β hr23 le_top)
  rcases le_or_gt 0 β with hβ | hβ
  · rw [renyiDensity_top_of_nonneg hβ]; exact thermoPotential_pos β hr23
  · rw [renyiDensity_top_of_neg hβ]
    have hcr : critR β < 2 / 3 := by rw [critR_of_le_two (by linarith)]; norm_num
    let α := saddleAlpha β (2 / 3); let z := Real.exp (-α)
    have hα : 0 < α := saddleAlpha_pos hcr hr23.2
    have hz_pos : 0 < z := Real.exp_pos _
    have hz_abs : |z| < 1 := by
      rw [abs_of_pos hz_pos]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
    have hsum2 := (Real.summable_polylog_term β hz_abs).sum_le_tsum (Finset.range 2)
      fun _ _ ↦ by positivity
    simp only [← Real.polylog_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.cast_zero, Nat.cast_one, Real.one_rpow, div_one, pow_one] at hsum2
    norm_num at hsum2
    have hsq : 4 * z ^ 3 / (2 : ℝ) ^ β ≤ Real.polylog β z ^ 2 := by
      have h1 : 4 * z * (z ^ 2 / (2 : ℝ) ^ β) ≤ (z + z ^ 2 / (2 : ℝ) ^ β) ^ 2 := by
        nlinarith [sq_nonneg (z - z ^ 2 / (2 : ℝ) ^ β)]
      have h2 := pow_le_pow_left₀ (by positivity) hsum2 2
      linarith [show 4 * z * (z ^ 2 / (2 : ℝ) ^ β) = 4 * z ^ 3 / (2 : ℝ) ^ β by ring]
    have hlog := Real.log_le_log (by positivity) hsq
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow zero_lt_two,
      show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num,
      show Real.log z = -α by dsimp only [z]; exact Real.log_exp (-α)] at hlog
    have hmaxE : maxEnergyDensity (2 / 3) = (1 / 3 : ℝ) * Real.log 2 := by
      rw [maxEnergyDensity_def, (Nat.floor_eq_iff (n := 1) (by norm_num)).mpr (by norm_num)]
      norm_num
    rw [thermoPotential_of_gt hcr, generatingFun_def, hmaxE]
    push_cast at hlog; linarith [Real.log_pos one_lt_two]

/-- Supremum of `renyiDensity lam β` on `(0, 1)`. -/
noncomputable def maxRenyiDensity (lam : ℝ≥0∞) (β : ℝ) : ℝ :=
  sSup (renyiDensity lam β '' Set.Ioo 0 1)

/-- Definitional formula for `maxRenyiDensity`. -/
theorem maxRenyiDensity_def (lam : ℝ≥0∞) (β : ℝ) :
    maxRenyiDensity lam β = sSup (renyiDensity lam β '' Set.Ioo 0 1) := by
  dsimp only [maxRenyiDensity]

/-- Existence of an interior maximizer `r* ∈ (0, 1)` attaining `maxRenyiDensity lam β`. -/
theorem exists_isMaxOn_renyiDensity (lam : ℝ≥0∞) (β : ℝ) :
    ∃ rstar ∈ Set.Ioo 0 1, IsMaxOn (renyiDensity lam β) (Set.Ioo 0 1) rstar ∧
      renyiDensity lam β rstar = maxRenyiDensity lam β := by
  let f := renyiDensity lam β; let c := f (2 / 3)
  have hc_pos := renyiDensity_two_thirds_pos lam β
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_renyiDensity_r_nhdsGT_zero lam β) c hc_pos
  obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_renyiDensity_r_nhdsLT_one lam β) c hc_pos
  let a := min (δ₁ / 2) (1 / 2); let b := max (1 - δ₂ / 2) (3 / 4)
  have ha_lt : a < 2 / 3 := (min_le_right _ _).trans_lt (by norm_num)
  have hb_gt : 2 / 3 < b := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun r hr ↦
    ⟨(lt_min (half_pos hδ₁) (by norm_num)).trans_le hr.1,
      hr.2.trans_lt (max_lt (by linarith) (by norm_num))⟩
  obtain ⟨rstar, hrstar_mem, hrstar_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨2 / 3, ha_lt.le, hb_gt.le⟩ ((continuousOn_renyiDensity_r lam β).mono hsub)
  have hc_le : c ≤ f rstar := hrstar_max ⟨ha_lt.le, hb_gt.le⟩
  have hmax_ioo : IsMaxOn f (Set.Ioo 0 1) rstar := fun r hr ↦ by
    by_cases hr_lo : r < a
    · have h := hδ₁_lt hr.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [min_le_left (δ₁ / 2) (1 / 2)])
      rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _ |>.trans_lt h).le.trans hc_le
    · by_cases hr_hi : b < r
      · have h := hδ₂_lt hr.2 (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
          linarith [le_max_left (1 - δ₂ / 2) (3 / 4)])
        rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _ |>.trans_lt h).le.trans hc_le
      · exact hrstar_max ⟨not_lt.mp hr_lo, not_lt.mp hr_hi⟩
  have hub : ∀ y ∈ f '' Set.Ioo 0 1, y ≤ f rstar := by rintro _ ⟨r, hr, rfl⟩; exact hmax_ioo hr
  refine ⟨rstar, hsub hrstar_mem, hmax_ioo, ?_⟩
  rw [maxRenyiDensity_def]
  exact le_antisymm (le_csSup ⟨f rstar, hub⟩ ⟨rstar, hsub hrstar_mem, rfl⟩)
    (csSup_le ⟨f (2 / 3), 2 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩ hub)

/-- For every `lam : ℝ≥0∞` and `β : ℝ`, `0 < maxRenyiDensity lam β`. -/
theorem maxRenyiDensity_pos (lam : ℝ≥0∞) (β : ℝ) : 0 < maxRenyiDensity lam β := by
  obtain ⟨_, _, hmax, hsup⟩ := exists_isMaxOn_renyiDensity lam β
  exact hsup ▸ (renyiDensity_two_thirds_pos lam β).trans_le (hmax ⟨by norm_num, by norm_num⟩)

/-- First-order stationarity equation at an interior maximizer for finite `0 < λ ≠ 1`
(`Eq. (hphi1)`): `∂_r φ(λ β, r*) = λ ∂_r φ(β, r*)`. -/
theorem eq_hphi1_of_isMaxOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (β : ℝ)
    {rstar : ℝ} (hr : rstar ∈ Set.Ioo 0 1)
    (hmax : IsMaxOn (renyiDensity (ENNReal.ofReal lam) β) (Set.Ioo 0 1) rstar) :
    deriv (thermoPotential (lam * β)) rstar = lam * deriv (thermoPotential β) rstar := by
  have hd_fun : HasDerivAt (renyiDensity (ENNReal.ofReal lam) β)
      ((deriv (thermoPotential (lam * β)) rstar - lam * deriv (thermoPotential β) rstar) /
        (1 - lam)) rstar := by
    rw [show renyiDensity (ENNReal.ofReal lam) β = fun r ↦
      (thermoPotential (lam * β) r - lam * thermoPotential β r) / (1 - lam) from
      funext (renyiDensity_ofReal hlam0 hlam1 β)]
    exact ((hasDerivAt_thermoPotential_r (lam * β) hr).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_thermoPotential_r β hr).differentiableAt.hasDerivAt.const_mul lam)).div_const _
  have hz := (hmax.isLocalMax (isOpen_Ioo.mem_nhds hr)).hasDerivAt_eq_zero hd_fun
  rw [div_eq_zero_iff] at hz; linarith [hz.resolve_right (sub_ne_zero.mpr hlam1.symm)]

/-- First-order stationarity equation at an interior maximizer away from `r_c(β)` for Shannon
entropy density `λ = 1` (repaired `Eq. (hphi11)`): `∂_r φ(β, r*) = β ∂_r ∂_β φ(β, r*)`. -/
theorem eq_hphi11_of_isMaxOn (β : ℝ) {rstar : ℝ} (hr : rstar ∈ Set.Ioo 0 1)
    (hcr : rstar ≠ critR β) (hmax : IsMaxOn (renyiDensity 1 β) (Set.Ioo 0 1) rstar) :
    deriv (thermoPotential β) rstar =
      β * deriv (fun x ↦ deriv (fun b ↦ thermoPotential b x) β) rstar := by
  have hd_br : DifferentiableAt ℝ (fun x ↦ deriv (fun b ↦ thermoPotential b x) β) rstar := by
    rcases lt_or_gt_of_ne hcr with hlt | hgt
    · let c : ℝ := deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re
      refine (differentiableAt_id.mul_const c).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hlt] with x hx
      exact deriv_thermoPotential_beta_le_eq β ⟨hx.1, hx.2.trans (critR_lt_one β)⟩ hx.2.le
    · let F : ℝ × ℝ → ℝ := fun p ↦ thermoPotential p.1 p.2
      have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (β, rstar) :=
        contDiffAt_thermoPotential hgt hr.2
      obtain ⟨u, hu, hcd_u⟩ := hcd.contDiffOn (m := (2 : WithTop ℕ∞)) (by simp) (by simp)
      obtain ⟨v, hvu, hv_open, hv_mem⟩ := mem_nhds_iff.mp hu
      refine (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt).comp rstar
        ((((hcd.of_le (by simp : (1 + 1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).fderiv_right
          (m := (1 : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)).comp rstar
          ((differentiableAt_const β).prodMk differentiableAt_id))).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hv_open.mem_nhds hv_mem)] with x hxv
      have hdiff_F := (hcd_u.differentiableOn (by simp) (β, x) (hvu hxv)).differentiableAt
        (mem_of_superset (hv_open.mem_nhds hxv) hvu)
      simpa [F, Function.comp_def] using (hdiff_F.hasFDerivAt.comp β
        ((hasFDerivAt_id β).prodMk (hasFDerivAt_const x β))).hasDerivAt.deriv
  have hd_fun : HasDerivAt (renyiDensity 1 β)
      (deriv (thermoPotential β) rstar -
        β * deriv (fun x ↦ deriv (fun b ↦ thermoPotential b x) β) rstar) rstar := by
    rw [show renyiDensity 1 β = fun x ↦
      thermoPotential β x - β * deriv (fun b ↦ thermoPotential b x) β from
      funext (renyiDensity_one β)]
    exact (hasDerivAt_thermoPotential_r β hr).differentiableAt.hasDerivAt.sub
      (hd_br.hasDerivAt.const_mul β)
  linarith [(hmax.isLocalMax (isOpen_Ioo.mem_nhds hr)).hasDerivAt_eq_zero hd_fun]

/-! ### 3. Monotonicity and Strict `log 2` Bound of `maxRenyiDensity` -/

/-- Exact value of the maximal Hartley entropy density (`λ = 0`):
`maxRenyiDensity 0 β = log 2`. -/
theorem maxRenyiDensity_zero (β : ℝ) : maxRenyiDensity 0 β = Real.log 2 := by
  rw [maxRenyiDensity_def]
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hval : renyiDensity 0 β (1 / 2) = Real.log 2 := by
    rw [renyiDensity_zero_eq_binEntropy β h12, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
      Real.binEntropy_two_inv]
  have hub : ∀ y ∈ renyiDensity 0 β '' Set.Ioo 0 1, y ≤ Real.log 2 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [renyiDensity_zero_eq_binEntropy β hr]; exact Real.binEntropy_le_log_two
  exact le_antisymm (csSup_le ⟨Real.log 2, 1 / 2, h12, hval⟩ hub)
    (le_csSup ⟨Real.log 2, hub⟩ ⟨1 / 2, h12, hval⟩)

/-- Unique maximizer characterization for `λ = 0`: `renyiDensity 0 β r = log 2 ↔ r = 1 / 2`. -/
theorem renyiDensity_zero_eq_log_two_iff (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    renyiDensity 0 β r = Real.log 2 ↔ r = 1 / 2 := by
  rw [renyiDensity_zero_eq_binEntropy β hr, Real.binEntropy_eq_log_two]; norm_num

/-- `maxRenyiDensity` is antitone in the R\'enyi order `λ : ℝ≥0∞`. -/
theorem maxRenyiDensity_antitone_order (β : ℝ) :
    Antitone (fun lam : ℝ≥0∞ ↦ maxRenyiDensity lam β) := fun lam₁ lam₂ hlam ↦ by
  obtain ⟨r₂, hr₂, _, hsup₂⟩ := exists_isMaxOn_renyiDensity lam₂ β
  obtain ⟨r₁, _, hmax₁, hsup₁⟩ := exists_isMaxOn_renyiDensity lam₁ β
  dsimp only
  exact hsup₂ ▸ (renyiDensity_antitone_order β hr₂ hlam).trans ((hmax₁ hr₂).trans_eq hsup₁)

/-- `maxRenyiDensity` is antitone in the inverse temperature `β` on `[0, ∞)`. -/
theorem maxRenyiDensity_antitoneOn_beta (lam : ℝ≥0∞) :
    AntitoneOn (fun β : ℝ ↦ maxRenyiDensity lam β) (Set.Ici 0) := fun β₁ hβ₁ β₂ hβ₂ hβ ↦ by
  obtain ⟨r₂, hr₂, _, hsup₂⟩ := exists_isMaxOn_renyiDensity lam β₂
  obtain ⟨r₁, _, hmax₁, hsup₁⟩ := exists_isMaxOn_renyiDensity lam β₁
  dsimp only
  exact hsup₂ ▸
    (renyiDensity_antitoneOn_beta lam hr₂ hβ₁ hβ₂ hβ).trans ((hmax₁ hr₂).trans_eq hsup₁)

private lemma polylog_weighted_term_eq {z₁ z₂ z : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    {a b s₁ s₂ s A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hzeq : z₁ ^ a * z₂ ^ b = z) (hseq : a * s₁ + b * s₂ = s) (n : ℕ) :
    ((z₁ ^ (n + 1) / (n + 1 : ℝ) ^ s₁) / A₁) ^ a *
        ((z₂ ^ (n + 1) / (n + 1 : ℝ) ^ s₂) / A₂) ^ b =
      (z ^ (n + 1) / (n + 1 : ℝ) ^ s) / (A₁ ^ a * A₂ ^ b) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have ht (z0 s0 : ℝ) (hz0 : 0 < z0) : z0 ^ (n + 1) / (n + 1 : ℝ) ^ s0 =
      Real.exp ((n + 1 : ℝ) * Real.log z0 - s0 * Real.log (n + 1 : ℝ)) := by
    rw [← Real.rpow_natCast z0 (n + 1), Nat.cast_add, Nat.cast_one,
      Real.rpow_def_of_pos hz0, Real.rpow_def_of_pos hn, ← Real.exp_sub]; congr 1; ring
  have hlogz : a * Real.log z₁ + b * Real.log z₂ = Real.log z := by
    rw [← Real.log_rpow hz₁, ← Real.log_rpow hz₂,
      ← Real.log_mul (by positivity) (by positivity), hzeq]
  have hz : 0 < z := hzeq ▸ mul_pos (Real.rpow_pos_of_pos hz₁ _) (Real.rpow_pos_of_pos hz₂ _)
  have hnum : (z₁ ^ (n + 1) / (n + 1 : ℝ) ^ s₁) ^ a *
      (z₂ ^ (n + 1) / (n + 1 : ℝ) ^ s₂) ^ b = z ^ (n + 1) / (n + 1 : ℝ) ^ s := by
    rw [ht z₁ s₁ hz₁, ht z₂ s₂ hz₂, ht z s hz, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; linear_combination (n + 1 : ℝ) * hlogz - Real.log (n + 1 : ℝ) * hseq
  rw [Real.div_rpow (by positivity) hA₁.le, Real.div_rpow (by positivity) hA₂.le, ← hnum]; ring

private lemma polylog_weighted_term_le {z₁ z₂ z : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {s₁ s₂ s A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hzeq : z₁ ^ a * z₂ ^ b = z) (hseq : a * s₁ + b * s₂ = s) (n : ℕ) :
    (z ^ (n + 1) / (n + 1 : ℝ) ^ s) / (A₁ ^ a * A₂ ^ b) ≤
      a * ((z₁ ^ (n + 1) / (n + 1 : ℝ) ^ s₁) / A₁) +
        b * ((z₂ ^ (n + 1) / (n + 1 : ℝ) ^ s₂) / A₂) := by
  rw [← polylog_weighted_term_eq hz₁ hz₂ hA₁ hA₂ hzeq hseq n]
  exact Real.geom_mean_le_arith_mean2_weighted ha hb (by positivity) (by positivity) hab

private lemma tsum_weighted_div_eq_one {u₁ u₂ : ℕ → ℝ} {a b A₁ A₂ : ℝ} (hu₁ : Summable u₁)
    (hu₂ : Summable u₂) (hA₁ : ∑' n, u₁ n = A₁) (hA₂ : ∑' n, u₂ n = A₂)
    (hA₁_ne : A₁ ≠ 0) (hA₂_ne : A₂ ≠ 0) (hab : a + b = 1) :
    ∑' n, (a * (u₁ n / A₁) + b * (u₂ n / A₂)) = 1 := by
  rw [((hu₁.div_const A₁).mul_left a).tsum_add ((hu₂.div_const A₂).mul_left b), tsum_mul_left,
    tsum_mul_left, tsum_div_const, tsum_div_const, hA₁, hA₂, div_self hA₁_ne, div_self hA₂_ne,
    mul_one, mul_one, hab]

private lemma thermoPotential_param_props (b : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    let α : ℝ := if critR b < r then saddleAlpha b r else 0
    let z : ℝ := Real.exp (-α)
    0 ≤ α ∧ 0 < z ∧ Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ b)) ∧
      0 < Real.polylog b z ∧ thermoPotential b r = α + r * Real.log (Real.polylog b z) := by
  intro α z; by_cases hgt : critR b < r
  · have hα_eq : α = saddleAlpha b r := ite_eq_left_iff.mpr fun h ↦ absurd hgt h
    have hα : 0 < α := hα_eq ▸ saddleAlpha_pos hgt hr.2
    have hz : z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
    exact ⟨hα.le, hz.1, Real.summable_polylog_term b (by rw [abs_of_pos hz.1]; exact hz.2),
      Real.polylog_pos b hz, by rw [thermoPotential_of_gt hgt, ← hα_eq, generatingFun_def]⟩
  · have hb2 : 2 < b := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hgt; linarith [hr.1]
    have hα : α = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hgt
    have hz : z = 1 := by dsimp only [z]; rw [hα, neg_zero, Real.exp_zero]
    rw [hz, Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < b)]
    exact ⟨hα.ge, zero_lt_one, (Real.summable_polylog_term_one_iff b).mpr (by linarith),
      zero_lt_one.trans (re_riemannZeta_gt_one (by linarith)),
      by rw [thermoPotential_of_le (not_lt.mp hgt), hα, zero_add]⟩

/-- For fixed `r ∈ (0, 1)`, `β ↦ thermoPotential β r` is strictly convex on `ℝ`. -/
theorem strictConvexOn_thermoPotential_beta {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    StrictConvexOn ℝ Set.univ (fun β : ℝ ↦ thermoPotential β r) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ hne a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]; let β := a * β₁ + b * β₂
  let α₁ := if critR β₁ < r then saddleAlpha β₁ r else 0
  let α₂ := if critR β₂ < r then saddleAlpha β₂ r else 0
  let z₁ := Real.exp (-α₁); let z₂ := Real.exp (-α₂)
  let α := a * α₁ + b * α₂; let z := Real.exp (-α)
  obtain ⟨_, hz₁_pos, hu₁_sum, hA₁_pos, hφ₁⟩ := thermoPotential_param_props β₁ hr
  obtain ⟨_, hz₂_pos, hu₂_sum, hA₂_pos, hφ₂⟩ := thermoPotential_param_props β₂ hr
  let A₁ := Real.polylog β₁ z₁; let A₂ := Real.polylog β₂ z₂
  obtain ⟨hφ_le, hw_sum, hA_pos⟩ : thermoPotential β r ≤ α + r * Real.log (Real.polylog β z) ∧
      Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ β)) ∧ 0 < Real.polylog β z := by
    by_cases hα_pos : 0 < α
    · have hz_mem : z ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos)⟩
      exact ⟨(thermoPotential_le_add_mul_generatingFun β hr hα_pos).trans_eq
          (by rw [generatingFun_def]),
        Real.summable_polylog_term β (by rw [abs_of_pos hz_mem.1]; exact hz_mem.2),
        Real.polylog_pos β hz_mem⟩
    · have hα_zero : α = 0 := le_antisymm (not_lt.mp hα_pos) (by positivity)
      have h2 {b0 : ℝ} (h0 : (if critR b0 < r then saddleAlpha b0 r else 0) = 0) : 2 < b0 := by
        by_contra hle; push Not at hle
        have hlt : critR b0 < r := (critR_of_le_two hle).symm ▸ hr.1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at h0; linarith [saddleAlpha_pos hlt hr.2]
      have hβ2 : 2 < β := by
        have := h2 (b0 := β₁) (by nlinarith); have := h2 (b0 := β₂) (by nlinarith)
        dsimp only [β]; nlinarith
      rw [show z = 1 by dsimp only [z]; rw [hα_zero, neg_zero, Real.exp_zero], hα_zero, zero_add,
        Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β)]
      exact ⟨thermoPotential_le_mul_log_zeta hβ2 hr,
        (Real.summable_polylog_term_one_iff β).mpr (by linarith),
        zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))⟩
  have hzeq : z₁ ^ a * z₂ ^ b = z := by
    dsimp only [z₁, z₂, z, α]; rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  let u₁ : ℕ → ℝ := fun n ↦ z₁ ^ (n + 1) / ((n + 1 : ℝ) ^ β₁)
  let u₂ : ℕ → ℝ := fun n ↦ z₂ ^ (n + 1) / ((n + 1 : ℝ) ^ β₂)
  let w : ℕ → ℝ := fun n ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ β)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, u₁ n₀ / A₁ ≠ u₂ n₀ / A₂ := by
    by_contra hall; push Not at hall
    have hsq : (u₁ 0 / A₁) * (u₁ 2 / A₁) / (u₁ 1 / A₁) ^ 2 =
        (u₂ 0 / A₂) * (u₂ 2 / A₂) / (u₂ 1 / A₂) ^ 2 := by rw [hall 0, hall 1, hall 2]
    have eval_r (b0 z0 A0 : ℝ) (hz0 : z0 ≠ 0) (hA0 : A0 ≠ 0) :
        ((z0 ^ 1 / (1 : ℝ) ^ b0 / A0) * (z0 ^ 3 / (3 : ℝ) ^ b0 / A0)) /
          (z0 ^ 2 / (2 : ℝ) ^ b0 / A0) ^ 2 = (4 / 3 : ℝ) ^ b0 := by
      rw [Real.one_rpow, Real.div_rpow zero_le_four (by norm_num) b0,
        show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two]
      field_simp [hz0, hA0]
    have h1 := eval_r β₁ z₁ A₁ hz₁_pos.ne' hA₁_pos.ne'
    have h2 := eval_r β₂ z₂ A₂ hz₂_pos.ne' hA₂_pos.ne'
    norm_num [u₁, u₂] at hsq h1 h2
    exact hne ((Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 4 / 3)).injective
      (h1.symm.trans (hsq.trans h2)))
  have hstrict : w n₀ / (A₁ ^ a * A₂ ^ b) < a * (u₁ n₀ / A₁) + b * (u₂ n₀ / A₂) := by
    rw [← polylog_weighted_term_eq hz₁_pos hz₂_pos hA₁_pos hA₂_pos hzeq rfl n₀]
    set x := u₁ n₀ / A₁; set y := u₂ n₀ / A₂
    have hexp := Real.exp_lt_exp.mpr (by
      simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.2 (by positivity : 0 < x)
        (by positivity : 0 < y) hn₀ ha hb hab)
    rwa [Real.exp_log (by positivity), Real.exp_add, mul_comm a, mul_comm b,
      ← Real.rpow_def_of_pos (by positivity : 0 < x),
      ← Real.rpow_def_of_pos (by positivity : 0 < y)] at hexp
  have htsum_lt := (hw_sum.div_const (A₁ ^ a * A₂ ^ b)).tsum_lt_tsum (i := n₀)
    (polylog_weighted_term_le hz₁_pos hz₂_pos ha.le hb.le hab (s₁ := β₁) (s₂ := β₂) (s := β)
      hA₁_pos hA₂_pos hzeq rfl) hstrict
    (((hu₁_sum.div_const A₁).mul_left a).add ((hu₂_sum.div_const A₂).mul_left b))
  rw [tsum_div_const, ← Real.polylog_def, tsum_weighted_div_eq_one hu₁_sum hu₂_sum
    (Real.polylog_def β₁ z₁).symm (Real.polylog_def β₂ z₂).symm hA₁_pos.ne' hA₂_pos.ne' hab]
    at htsum_lt
  have hlog_lt := Real.log_lt_log hA_pos ((div_lt_one (by positivity : 0 < A₁ ^ a * A₂ ^ b)).mp
    htsum_lt)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hA₁_pos,
    Real.log_rpow hA₂_pos] at hlog_lt
  rw [hφ₁, hφ₂]; nlinarith [hr.1]

private lemma maxRenyiDensity_ofReal_lt_log_two {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {β : ℝ} (hβ : β ≠ 0) : maxRenyiDensity (ENNReal.ofReal t) β < Real.log 2 := by
  obtain ⟨rstar, hr, _, hsup⟩ := exists_isMaxOn_renyiDensity (ENNReal.ofReal t) β
  rw [← hsup, renyiDensity_ofReal ht0 ht1.ne β rstar]
  have hsc := (strictConvexOn_thermoPotential_beta hr).2 (Set.mem_univ 0) (Set.mem_univ β)
    hβ.symm (sub_pos.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hsc
  have hlt := (div_lt_iff₀ (sub_pos.mpr ht1)).mpr (by
    linarith : thermoPotential (t * β) rstar - t * thermoPotential β rstar <
      thermoPotential 0 rstar * (1 - t))
  rw [thermoPotential_zero_beta hr] at hlt; exact hlt.trans_le Real.binEntropy_le_log_two

/-- For every `0 < λ` and `β ≠ 0`, `maxRenyiDensity lam β < log 2`. -/
theorem maxRenyiDensity_lt_log_two_of_ne_zero {lam : ℝ≥0∞} (hlam : 0 < lam)
    {β : ℝ} (hβ : β ≠ 0) : maxRenyiDensity lam β < Real.log 2 := by
  rcases le_or_gt 1 lam with h1 | hlt1
  · exact (maxRenyiDensity_antitone_order β
      ((ENNReal.ofReal_le_one.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans h1)).trans_lt
      (maxRenyiDensity_ofReal_lt_log_two (by norm_num) (by norm_num) hβ)
  · have htop : lam ≠ ∞ := hlt1.ne_top
    simpa [ENNReal.ofReal_toReal htop] using maxRenyiDensity_ofReal_lt_log_two
      (ENNReal.toReal_pos hlam.ne' htop)
      ((ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt1) hβ

/-- At infinite temperature `β = 0`, `maxRenyiDensity lam 0 = log 2` for every `lam : ℝ≥0∞`. -/
theorem maxRenyiDensity_beta_zero (lam : ℝ≥0∞) : maxRenyiDensity lam 0 = Real.log 2 := by
  have heq : ∀ r : ℝ, renyiDensity lam 0 r = renyiDensity 0 0 r := fun r ↦ by
    by_cases h0 : lam = 0; · subst h0; rfl
    by_cases h1 : lam = 1; · subst h1; simp [renyiDensity_one, renyiDensity_zero]
    by_cases htop : lam = ∞
    · subst htop; simp [renyiDensity_top_of_nonneg le_rfl, renyiDensity_zero]
    have hcoe := ENNReal.ofReal_toReal htop
    have hne : lam.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff lam).mp h)
    rw [← hcoe, renyiDensity_ofReal (ENNReal.toReal_pos h0 htop) hne, mul_zero, renyiDensity_zero]
    field_simp [sub_ne_zero.mpr hne.symm]
  rw [maxRenyiDensity_def, show renyiDensity lam 0 '' Set.Ioo 0 1 =
      renyiDensity 0 0 '' Set.Ioo 0 1 by ext y; simp [heq], ← maxRenyiDensity_def]
  exact maxRenyiDensity_zero 0

/-- For every `0 < λ`, `β ↦ maxRenyiDensity lam β` fails to be globally antitone on `ℝ`
(witnessed by `β = -1 < 0`, in contrast to `maxRenyiDensity_antitoneOn_beta` on `[0, ∞)`). -/
theorem not_antitone_maxRenyiDensity_beta {lam : ℝ≥0∞} (hlam : 0 < lam) :
    ¬ Antitone (fun β : ℝ ↦ maxRenyiDensity lam β) := fun hanti ↦ by
  have h1 := hanti (show (-1 : ℝ) ≤ 0 by norm_num)
  have h2 := maxRenyiDensity_lt_log_two_of_ne_zero hlam (by norm_num : (-1 : ℝ) ≠ 0)
  dsimp only at h1; rw [maxRenyiDensity_beta_zero] at h1; linarith

/-! ### 4. Maximizer Shift (`1 / 2 < r*`) and `Fig. 1` Phase-Crossing Behavior -/

private lemma polylog_rpow_le {z : ℝ} (hz : z ∈ Set.Ioo 0 1) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (s₁ s₂ : ℝ) :
    Real.polylog (w₁ * s₁ + w₂ * s₂) z ≤ Real.polylog s₁ z ^ w₁ * Real.polylog s₂ z ^ w₂ := by
  let A := Real.polylog s₁ z; let B := Real.polylog s₂ z
  have hA := Real.polylog_pos s₁ hz; have hB := Real.polylog_pos s₂ hz
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hzeq : z ^ w₁ * z ^ w₂ = z := by rw [← Real.rpow_add hz.1, hw, Real.rpow_one]
  have hu := Real.summable_polylog_term s₁ hz_abs; have hv := Real.summable_polylog_term s₂ hz_abs
  have htsum := ((Real.summable_polylog_term (w₁ * s₁ + w₂ * s₂) hz_abs).div_const
    (A ^ w₁ * B ^ w₂)).tsum_le_tsum (polylog_weighted_term_le hz.1 hz.1 hw₁ hw₂ hw hA hB hzeq rfl)
    (((hu.div_const A).mul_left w₁).add ((hv.div_const B).mul_left w₂))
  rw [tsum_div_const, ← Real.polylog_def, tsum_weighted_div_eq_one hu hv
    (Real.polylog_def s₁ z).symm (Real.polylog_def s₂ z).symm hA.ne' hB.ne' hw] at htsum
  exact (div_le_one (mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _))).mp htsum

/-- For inverse temperatures `1 ≤ β`, every interior maximizer `r* ∈ (0, 1)` of
`thermoPotential β` satisfies `1 / 2 < r*` (`main.tex:556-557`). -/
theorem isMaxOn_thermoPotential_gt_half {β : ℝ} (hβ : 1 ≤ β) {rstar : ℝ}
    (hr : rstar ∈ Set.Ioo 0 1) (hmax : IsMaxOn (thermoPotential β) (Set.Ioo 0 1) rstar) :
    1 / 2 < rstar := by
  let u : ℝ := (2 : ℝ) ^ β; let z₀ : ℝ := u / (1 + u); let α₀ : ℝ := -Real.log z₀
  have hu2 : 2 ≤ u := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ
  have hz₀_mem : z₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hz₀_abs : |z₀| < 1 := by rw [abs_of_pos hz₀_mem.1]; exact hz₀_mem.2
  have hα₀ : 0 < α₀ := neg_pos.mpr (Real.log_neg hz₀_mem.1 hz₀_mem.2)
  have hexp_z₀ : Real.exp (-α₀) = z₀ := by dsimp only [α₀]; rw [neg_neg, Real.exp_log hz₀_mem.1]
  have h1u : 1 + u ≠ 0 := by positivity
  have hpoly_gt1 : 1 < Real.polylog β z₀ := by
    have h4u : (4 : ℝ) ^ β = u ^ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two, sq]
    have hsum4 := (Real.summable_polylog_term β hz₀_abs).sum_le_tsum (Finset.range 4)
      fun _ _ ↦ by positivity
    rw [← Real.polylog_def] at hsum4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Real.one_rpow, div_one, pow_one] at hsum4
    norm_num at hsum4; rw [h4u] at hsum4
    change z₀ + z₀ ^ 2 / u + z₀ ^ 3 / (3 : ℝ) ^ β + z₀ ^ 4 / u ^ 2 ≤ Real.polylog β z₀ at hsum4
    have ht3 : z₀ ^ 3 / u ^ 2 < z₀ ^ 3 / (3 : ℝ) ^ β := div_lt_div_of_pos_left
      (pow_pos hz₀_mem.1 3) (by positivity)
      (h4u ▸ Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith))
    have halg : 1 < z₀ + z₀ ^ 2 / u + z₀ ^ 3 / u ^ 2 + z₀ ^ 4 / u ^ 2 := by
      rw [← sub_pos, show z₀ + z₀ ^ 2 / u + z₀ ^ 3 / u ^ 2 + z₀ ^ 4 / u ^ 2 - 1 =
        (u ^ 2 - u - 1) / (1 + u) ^ 4 by dsimp only [z₀]; field_simp [h1u]; ring]
      exact div_pos (by nlinarith [hu2]) (by positivity)
    linarith
  have hpoly0 : Real.polylog 0 z₀ = u := by
    rw [Real.polylog_zero_weight_eq hz₀_abs]; dsimp only [z₀]; field_simp [h1u]; ring
  have hrm_gt : 1 / 2 < rMap β α₀ := by
    rw [rMap_def, hexp_z₀, lt_div_iff₀ (Real.polylog_pos (β - 1) hz₀_mem)]
    rcases eq_or_lt_of_le hβ with rfl | hβ1
    · rw [sub_self, hpoly0]; dsimp only [u] at *; norm_num at hpoly_gt1 ⊢; linarith
    · have hβne : β ≠ 0 := by linarith
      have hconv := polylog_rpow_le hz₀_mem (by positivity : 0 ≤ 1 / β)
        (sub_nonneg.mpr ((div_le_one (by linarith : 0 < β)).mpr hβ)) (by ring) 0 β
      rw [mul_zero, zero_add, show (1 - 1 / β) * β = β - 1 by field_simp [hβne], hpoly0,
        show u ^ (1 / β) = 2 by dsimp only [u]; rw [← Real.rpow_mul zero_le_two,
          mul_one_div_cancel hβne, Real.rpow_one]] at hconv
      have hpow_lt : Real.polylog β z₀ ^ (1 - 1 / β) < Real.polylog β z₀ := by
        simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hpoly_gt1
          (by linarith [div_pos one_pos (by linarith : 0 < β)] : 1 - 1 / β < 1)
      linarith
  have hd_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≤ 1 / 2 → 0 < deriv (thermoPotential β) x := by
    intro x hx _; rw [(hasDerivAt_thermoPotential_r β hx).deriv]
    by_cases hgt : critR β < x
    · simp only [hgt, ↓reduceIte]; have hαx := saddleAlpha_pos hgt hx.2
      have hlt_a : saddleAlpha β x < α₀ := by
        by_contra hle; linarith [(strictMonoOn_rMap_alpha β).monotoneOn hα₀ hαx
          (not_lt.mp hle), rMap_saddleAlpha hgt hx.2]
      have hzα₀ := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₀)
      have hK_lt := Real.log_lt_log (Real.polylog_pos β ⟨Real.exp_pos _, hzα₀⟩)
        (Real.strictMonoOn_polylog β ⟨(Real.exp_pos _).le, hzα₀⟩
          ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hαx)⟩
          (Real.exp_lt_exp.mpr (neg_lt_neg hlt_a)))
      rw [← generatingFun_def, ← generatingFun_def] at hK_lt
      linarith [show 0 < generatingFun β α₀ by
        rw [generatingFun_def, hexp_z₀]; exact Real.log_pos hpoly_gt1]
    · simp only [hgt, ↓reduceIte]
      have hβ2 : 2 < β := by
        by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hgt; linarith [hx.1]
      exact Real.log_pos (re_riemannZeta_gt_one (by linarith))
  by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
  · exact (hd_pos (1 / 2) hr le_rfl).ne'
      ((hmax.isLocalMax (isOpen_Ioo.mem_nhds hr)).hasDerivAt_eq_zero
        (hasDerivAt_thermoPotential_r β hr).differentiableAt.hasDerivAt)
  · have hcc : Set.Icc rstar (1 / 2) ⊆ Set.Ioo 0 1 :=
      fun y hy ↦ ⟨hr.1.trans_le hy.1, hy.2.trans_lt (by norm_num)⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (thermoPotential β)
      (deriv (thermoPotential β)) hlt ((continuousOn_thermoPotential_r β).mono hcc)
      fun y hy ↦ (hasDerivAt_thermoPotential_r β (hcc (Set.Ioo_subset_Icc_self hy))
        ).differentiableAt.hasDerivAt
    have hξ_pos := hd_pos ξ (hcc (Set.Ioo_subset_Icc_self hξ)) hξ.2.le
    rw [hξ_eq, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul, sub_pos] at hξ_pos
    exact hξ_pos.not_ge (hmax ⟨by norm_num, by norm_num⟩)

/-- For Shannon entropy (`λ = 1`) at `β = 5 / 2`, every interior maximizer `r* ∈ (0, 1)` of
`renyiDensity 1 (5 / 2)` lies in the fluid phase `critR (5 / 2) < r*` (`Fig. 1`). -/
theorem isMaxOn_renyiDensity_gt_critR_five_halves {rstar : ℝ} (hr : rstar ∈ Set.Ioo 0 1)
    (hmax : IsMaxOn (renyiDensity 1 (5 / 2)) (Set.Ioo 0 1) rstar) :
    critR (5 / 2) < rstar := by
  have hrc_mem : critR (5 / 2) ∈ Set.Ioo 0 1 := ⟨critR_pos (by norm_num), critR_lt_one _⟩
  let Z0 := (riemannZeta ((3 / 2 : ℝ) : ℂ)).re; let Z1 := (riemannZeta ((5 / 2 : ℝ) : ℂ)).re
  let Z' := deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) (5 / 2)
  have hZ0_pos : 0 < Z0 := zero_lt_one.trans (re_riemannZeta_gt_one (by norm_num))
  have hZ1_gt : 1 < Z1 := re_riemannZeta_gt_one (by norm_num)
  have hZ'_eq : Z' = -∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ (5 / 2 : ℝ) :=
    (hasDerivAt_re_riemannZeta (by norm_num : (1 : ℝ) < 5 / 2)).deriv
  have hZ'_neg : Z' < 0 := hZ'_eq ▸ neg_lt_zero.mpr
    ((summable_log_div_rpow_of_one_lt (by norm_num : (1 : ℝ) < 5 / 2)).tsum_pos
      (fun n ↦ div_nonneg (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
        (by positivity)) 1 (by have := Real.log_pos one_lt_two; positivity))
  have hrc_eq : critR (5 / 2) = Z1 / Z0 := by
    dsimp only [Z1, Z0]; rw [critR_of_gt_two (by norm_num : (2 : ℝ) < 5 / 2)]; norm_num
  have hcond_val {r : ℝ} (hrm : r ∈ Set.Ioo 0 1) (hle : r ≤ critR (5 / 2)) :
      renyiDensity 1 (5 / 2) r = r * (Real.log Z1 - (5 / 2 : ℝ) * (Z' / Z1)) := by
    rw [renyiDensity_one, thermoPotential_of_le hle,
      deriv_thermoPotential_beta_le_eq (5 / 2) hrm hle]; dsimp only [Z1, Z']; ring
  by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
  · have hmax_le : _ ≤ _ := hmax hrc_mem
    rw [hcond_val hr hlt.le, hcond_val hrc_mem le_rfl] at hmax_le
    nlinarith [Real.log_pos hZ1_gt, div_neg_of_neg_of_pos hZ'_neg (zero_lt_one.trans hZ1_gt)]
  · have hd : HasDerivAt (thermoPotential (5 / 2)) (Real.log Z1) (critR (5 / 2)) := by
      simpa only [lt_irrefl, ↓reduceIte] using hasDerivAt_thermoPotential_r (5 / 2) hrc_mem
    have hslope_phi : Tendsto (fun r ↦ (thermoPotential (5 / 2) r -
        thermoPotential (5 / 2) (critR (5 / 2))) / (r - critR (5 / 2)))
        (nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2)))) (nhds (Real.log Z1)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono _ fun _ hx ↦
        (Set.mem_Ioi.mp hx).ne')).congr (fun _ ↦ slope_def_field _ _ _)
    have hev_phi : ∀ᶠ r in nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2))),
        thermoPotential (5 / 2) (critR (5 / 2)) < thermoPotential (5 / 2) r := by
      filter_upwards [self_mem_nhdsWithin,
        hslope_phi.eventually (Ioi_mem_nhds (Real.log_pos hZ1_gt))] with r hr_gt hsl
      exact sub_pos.mp ((div_pos_iff.mp hsl).elim And.left fun h ↦
        absurd (sub_pos.mpr hr_gt) h.2.not_gt)
    let M : ℝ := ∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ (3 / 2 : ℝ)
    have hsa_div : Tendsto (fun r ↦ saddleAlpha (5 / 2) r / (r - critR (5 / 2)))
        (nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2)))) (nhds 0) := by
      have hm := (tendsto_saddleAlpha_div_rpow (by norm_num : (2 : ℝ) < 5 / 2) (by norm_num)).mul
        (by simpa using ((continuous_sub_right (critR (5 / 2))).tendsto
          (critR (5 / 2))).mono_left nhdsWithin_le_nhds)
      rw [mul_zero] at hm; refine hm.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (critR_lt_one (5 / 2))] with r hr_gt
      rw [show (r - critR (5 / 2)) ^ (1 / (5 / 2 - 2) : ℝ) = (r - critR (5 / 2)) ^ (2 : ℕ) by
        rw [← Real.rpow_two]; congr 1; norm_num]
      field_simp [(sub_pos.mpr hr_gt.1).ne']
    have hL0_lim : Tendsto (fun r ↦ Real.polylog (3 / 2) (Real.exp (-saddleAlpha (5 / 2) r)))
        (nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2)))) (nhds Z0) :=
      ((Real.tendsto_polylog_nhdsLT_one_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).comp
        tendsto_exp_neg_nhdsGT_zero).comp (tendsto_saddleAlpha_nhdsGT_critR (5 / 2))
    have hupper_lim : Tendsto (fun r ↦ (M / Real.polylog (3 / 2)
          (Real.exp (-saddleAlpha (5 / 2) r))) *
          (saddleAlpha (5 / 2) r / (r - critR (5 / 2))) + Z' / Z1)
        (nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2)))) (nhds (Z' / Z1)) := by
      simpa using
        ((tendsto_const_nhds.div hL0_lim hZ0_pos.ne').mul hsa_div).add tendsto_const_nhds
    have hderiv_rc : deriv (fun b ↦ thermoPotential b (critR (5 / 2))) (5 / 2) = Z' / Z0 := by
      rw [deriv_thermoPotential_beta_le_eq (5 / 2) hrc_mem le_rfl, hrc_eq]
      have h1 := (zero_lt_one.trans hZ1_gt).ne'; have h0 := hZ0_pos.ne'
      dsimp only [Z', Z1, Z0] at h1 h0 ⊢; field_simp [h0, h1]
    have hev_db : ∀ᶠ r in nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2))),
        deriv (fun b ↦ thermoPotential b r) (5 / 2) <
          deriv (fun b ↦ thermoPotential b (critR (5 / 2))) (5 / 2) := by
      filter_upwards [Ioo_mem_nhdsGT hrc_mem.2, hupper_lim.eventually
        (Iio_mem_nhds (div_neg_of_neg_of_pos hZ'_neg (zero_lt_one.trans hZ1_gt)))] with
          r hr_mem hup_neg
      let α := saddleAlpha (5 / 2) r; have hα : 0 < α := saddleAlpha_pos hr_mem.1 hr_mem.2
      have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
      let L0 := Real.polylog (3 / 2) (Real.exp (-α))
      let L1 := Real.polylog (5 / 2) (Real.exp (-α)); let P := polylogBetaDeriv (5 / 2) α
      have hL0_pos : 0 < L0 := Real.polylog_pos (3 / 2) hz
      have hL1_le : L1 ≤ Z1 := by
        dsimp only [L1, Z1]; rw [← Real.polylog_one_right_eq_re_riemannZeta (by norm_num)]
        exact (Real.strictMonoOn_polylog_Icc (by norm_num)).monotoneOn
          ⟨hz.1.le, hz.2.le⟩ ⟨zero_le_one, le_rfl⟩ hz.2.le
      have hr_eq : r = L1 / L0 := by
        simpa [L1, L0, α, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
          (rMap_saddleAlpha hr_mem.1 hr_mem.2).symm.trans (rMap_def (5 / 2) α)
      have h1 : (r - critR (5 / 2)) / Z1 ≤ (Z0 - L0) / (L0 * Z0) := by
        rw [div_le_iff₀ (zero_lt_one.trans hZ1_gt), hr_eq, hrc_eq,
          div_sub_div _ _ hL0_pos.ne' hZ0_pos.ne', div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith [hL1_le, hZ0_pos]) (by positivity)
      have hP_sub : P - Z' ≤ M * α := by
        have hsz := summable_log_div_rpow_of_one_lt (by norm_num : (1 : ℝ) < 5 / 2)
        have hsp := summable_polylogBetaDeriv_term (5 / 2) hα; dsimp only [P]
        rw [polylogBetaDeriv_def, hZ'_eq, sub_neg_eq_add, neg_add_eq_sub, ← hsz.tsum_sub hsp]
        refine ((hsz.sub hsp).tsum_le_tsum (fun n ↦ ?_)
          ((summable_log_div_rpow_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).mul_left α)).trans_eq
          (tsum_mul_left.trans (mul_comm α M))
        have hn0 : (0 : ℝ) < n + 1 := by positivity
        have hexp_le : 1 - (Real.exp (-α)) ^ (n + 1) ≤ (n + 1 : ℝ) * α := by
          linarith [Real.add_one_le_exp (-((n + 1 : ℝ) * α)), show (Real.exp (-α)) ^ (n + 1) =
            Real.exp (-((n + 1 : ℝ) * α)) by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
        rw [← sub_div, ← mul_one_sub]
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le
          (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))) (by positivity)).trans_eq ?_
        rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add_one hn0.ne']
        field_simp [hn0.ne']
      have hderiv_r : deriv (fun b ↦ thermoPotential b r) (5 / 2) = P / L0 := by
        simpa [P, L0, α, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
          deriv_thermoPotential_beta_fluid_eq_polylog (5 / 2) hr_mem.1 hr_mem.2
      have hratio : (P / L0 - Z' / Z0) / (r - critR (5 / 2)) ≤
          (M / L0) * (α / (r - critR (5 / 2))) + Z' / Z1 := by
        rw [show P / L0 - Z' / Z0 = (P - Z') / L0 + Z' * ((Z0 - L0) / (L0 * Z0)) by
          field_simp [hL0_pos.ne', hZ0_pos.ne']; ring, add_div]
        refine add_le_add ?_ ((div_le_iff₀ (sub_pos.mpr hr_mem.1)).mpr
          ((mul_le_mul_of_nonpos_left h1 hZ'_neg.le).trans_eq (by ring)))
        rw [div_div, div_mul_div_comm]
        exact div_le_div_of_nonneg_right hP_sub (mul_nonneg hL0_pos.le (sub_pos.mpr hr_mem.1).le)
      rw [hderiv_r, hderiv_rc]
      exact (div_neg_iff.mp (hratio.trans_lt hup_neg)).elim
        (fun h ↦ by linarith [hr_mem.1]) fun h ↦ sub_neg.mp h.1
    have hr_ev : ∀ᶠ r in nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2))),
        r ∈ Set.Ioo (critR (5 / 2)) 1 := Ioo_mem_nhdsGT hrc_mem.2
    obtain ⟨r, hr_mem, hphi_lt, hdb_lt⟩ := (hr_ev.and (hev_phi.and hev_db)).exists
    have hgt : renyiDensity 1 (5 / 2) (critR (5 / 2)) < renyiDensity 1 (5 / 2) r := by
      rw [renyiDensity_one, renyiDensity_one]; linarith
    exact hgt.not_ge (hmax ⟨hrc_mem.1.trans hr_mem.1, hr_mem.2⟩)

/-- For finite R\'enyi order `0 < λ ≠ 1`, every interior maximizer `r* ∈ (0, 1)` of
`renyiDensity (ENNReal.ofReal lam) β` satisfies `min (critR β) (critR (lam * β)) < r*`. -/
theorem isMaxOn_renyiDensity_ofReal_gt_min_critR {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (β : ℝ) {rstar : ℝ} (hr : rstar ∈ Set.Ioo 0 1)
    (hmax : IsMaxOn (renyiDensity (ENNReal.ofReal lam) β) (Set.Ioo 0 1) rstar) :
    min (critR β) (critR (lam * β)) < rstar := by
  let m₀ : ℝ := min (critR β) (critR (lam * β))
  by_cases hm0 : m₀ ≤ 0; · exact hm0.trans_lt hr.1
  have hm0_mem : m₀ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_not_ge hm0, (min_le_left _ _).trans_lt (critR_lt_one β)⟩
  have hβ2 : 2 < β := by
    by_contra hle; push Not at hle
    linarith [hm0_mem.1, (min_le_left _ (critR (lam * β))).trans_eq (critR_of_le_two hle)]
  let K : ℝ := (Real.log (riemannZeta ((lam * β : ℝ) : ℂ)).re -
    lam * Real.log (riemannZeta (β : ℂ)).re) / (1 - lam)
  have hval {r : ℝ} (hle : r ≤ m₀) : renyiDensity (ENNReal.ofReal lam) β r = r * K := by
    rw [renyiDensity_ofReal hlam0 hlam1 β r, thermoPotential_of_le (hle.trans (min_le_left _ _)),
      thermoPotential_of_le (hle.trans (min_le_right _ _))]; dsimp only [K]; ring
  have hm0_hpos : 0 < renyiDensity (ENNReal.ofReal lam) β m₀ :=
    (thermoPotential_pos β hm0_mem).trans_le (by
      simpa [renyiDensity_top_of_nonneg (by linarith : 0 ≤ β)] using
        renyiDensity_antitone_order β hm0_mem (le_top (a := ENNReal.ofReal lam)))
  have hK_pos : 0 < K := (mul_pos_iff.mp (hval le_rfl ▸ hm0_hpos)).elim And.right fun h ↦
    absurd hm0_mem.1 h.1.not_gt
  by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
  · have hmax_le : _ ≤ _ := hmax hm0_mem
    rw [hval le_rfl, hval hlt.le] at hmax_le; nlinarith [hm0_mem.1]
  · have heq1 := eq_hphi1_of_isMaxOn hlam0 hlam1 β hr hmax
    have hd1 := (hasDerivAt_thermoPotential_r (lam * β) hr).deriv
    have hd2 := (hasDerivAt_thermoPotential_r β hr).deriv
    simp only [not_lt.mpr (min_le_right _ _), not_lt.mpr (min_le_left _ _), ↓reduceIte] at hd1 hd2
    dsimp only [K] at hK_pos; rw [← hd1, ← hd2, heq1, sub_self, zero_div] at hK_pos; linarith

private lemma tsum_tail_le_of_telescope {f g : ℕ → ℝ} (hf : Summable f)
    (hg0 : Tendsto g atTop (nhds 0)) (hstep : ∀ j, f j ≤ g j - g (j + 1)) :
    ∑' j, f j ≤ g 0 :=
  le_of_tendsto_of_tendsto hf.hasSum.tendsto_sum_nat
    (by simpa using (tendsto_const_nhds (x := g 0)).sub hg0) (Eventually.of_forall fun N ↦
      (Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq (Finset.sum_range_sub' g N))

private lemma rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma rpow_five_halves {x : ℝ} (hx : 0 < x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_two,
    Real.sqrt_eq_rpow]

private lemma re_riemannZeta_nat_eq_tsum {k : ℕ} (hk : 2 ≤ k) :
    (riemannZeta (k : ℂ)).re = ∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ k := by
  have h := Real.polylog_one_right_eq_re_riemannZeta (by exact_mod_cast hk : (1 : ℝ) < k)
  rw [show (((k : ℕ) : ℝ) : ℂ) = (k : ℂ) by norm_cast] at h
  rw [← h, Real.polylog_def]; simp_rw [one_pow, Real.rpow_natCast]

/-- For `λ = 2` and `β = 5 / 2`, every interior maximizer `r* ∈ (0, 1)` of
`renyiDensity 2 (5 / 2)` lies strictly between the two phase transitions:
`critR (5 / 2) < r* < critR 5` (`Fig. 1`). -/
theorem isMaxOn_renyiDensity_two_five_halves_lt_critR {rstar : ℝ} (hr : rstar ∈ Set.Ioo 0 1)
    (hmax : IsMaxOn (renyiDensity 2 (5 / 2)) (Set.Ioo 0 1) rstar) :
    critR (5 / 2) < rstar ∧ rstar < critR (2 * (5 / 2)) := by
  have hmax' : IsMaxOn (renyiDensity (ENNReal.ofReal 2) (5 / 2)) (Set.Ioo 0 1) rstar :=
    (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ hmax
  have hgt :=
    isMaxOn_renyiDensity_ofReal_gt_min_critR (by norm_num) (by norm_num) (5 / 2) hr hmax'
  rw [min_eq_left (strictMonoOn_critR (by norm_num : (2 : ℝ) < 5 / 2)
    (by norm_num : (2 : ℝ) < 2 * (5 / 2)) (by norm_num)).le] at hgt
  refine ⟨hgt, ?_⟩
  have hsum (k : ℕ) (hk : 2 ≤ k) : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ k) := by
    simpa [one_pow] using (Real.summable_polylog_term_one_iff k).mpr (by exact_mod_cast hk)
  have hsum4 := hsum 4 (by norm_num); have hsum5 := hsum 5 (by norm_num)
  have htail4 : ∑' j : ℕ, (1 : ℝ) / ((j + 4 : ℕ) + 1 : ℝ) ^ 4 ≤ 1 / 100 := by
    refine (tsum_tail_le_of_telescope (g := fun j ↦ (1 / 25 : ℝ) / ((j + 4 : ℕ) : ℝ))
      ((summable_nat_add_iff 4).mpr hsum4) (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4))) fun j ↦ ?_
      ).trans_eq (by norm_num)
    let m : ℝ := ((j + 4 : ℕ) : ℝ)
    have hm : 4 ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 4 ≤ j + 4)
    rw [show ((j + 4 : ℕ) + 1 : ℝ) = m + 1 from rfl,
      show ((j + 1 + 4 : ℕ) : ℝ) = m + 1 by dsimp only [m]; push_cast; ring,
      show (1 / 25 : ℝ) / m - (1 / 25 : ℝ) / (m + 1) = 1 / (25 * m * (m + 1)) by
        field_simp [show m ≠ 0 by linarith, show m + 1 ≠ 0 by linarith]; ring]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    calc 25 * m * (m + 1) ≤ (m + 1) ^ 2 * (m + 1) * (m + 1) := by gcongr <;> nlinarith
      _ = (m + 1) ^ 4 := by ring
  have htail5 : ∑' j : ℕ, (1 : ℝ) / ((j + 4 : ℕ) + 1 : ℝ) ^ 5 ≤ 1 / 100 :=
    (((summable_nat_add_iff 4).mpr hsum5).tsum_le_tsum (fun j ↦ div_le_div_of_nonneg_left
      zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_cast; omega) (by norm_num)))
      ((summable_nat_add_iff 4).mpr hsum4)).trans htail4
  let s4 : ℝ := 1 + 1 / 16 + 1 / 81 + 1 / 256; let s5 : ℝ := 1 + 1 / 32 + 1 / 243 + 1 / 1024
  have hζ4_eq : (riemannZeta (4 : ℂ)).re = s4 + ∑' j, (1 : ℝ) / ((j + 4 : ℕ) + 1 : ℝ) ^ 4 := by
    rw [← Nat.cast_ofNat (n := 4), re_riemannZeta_nat_eq_tsum (by norm_num),
      ← hsum4.sum_add_tsum_nat_add 4]
    simp [Finset.sum_range_succ, s4]; norm_num
  have hζ5_eq : (riemannZeta (5 : ℂ)).re = s5 + ∑' j, (1 : ℝ) / ((j + 4 : ℕ) + 1 : ℝ) ^ 5 := by
    rw [← Nat.cast_ofNat (n := 5), re_riemannZeta_nat_eq_tsum (by norm_num),
      ← hsum5.sum_add_tsum_nat_add 4]
    simp [Finset.sum_range_succ, s5]; norm_num
  have hcr5_gt : 19 / 20 < critR (2 * (5 / 2)) := by
    rw [show (2 * (5 / 2) : ℝ) = 5 by norm_num, critR_of_gt_two (by norm_num : (2 : ℝ) < 5)]
    have hZ4 : 0 < (riemannZeta (4 : ℂ)).re := by
      simpa using zero_lt_one.trans (re_riemannZeta_gt_one (by norm_num : (1 : ℝ) < 4))
    have hζ5_lb : s5 ≤ (riemannZeta (5 : ℂ)).re :=
      hζ5_eq ▸ le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by positivity)
    have hζ4_ub : (riemannZeta (4 : ℂ)).re ≤ s4 + 1 / 100 :=
      hζ4_eq ▸ add_le_add le_rfl htail4
    norm_num
    exact (by dsimp only [s4, s5]; norm_num : (19 / 20 : ℝ) < s5 / (s4 + 1 / 100)).trans_le
      (div_le_div₀ (by positivity) hζ5_lb hZ4 hζ4_ub)
  let α₀ : ℝ := Real.log (3 / 2); have hα₀ : 0 < α₀ := Real.log_pos (by norm_num)
  have hexp_23 : Real.exp (-α₀) = 2 / 3 := by
    dsimp only [α₀]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  let r₀ : ℝ := rMap (5 / 2) α₀
  have hr₀_mem : r₀ ∈ Set.Ioo (critR (5 / 2)) 1 := by rw [← image_rMap_Ioi]; exact ⟨α₀, hα₀, rfl⟩
  have hr₀_ioo : r₀ ∈ Set.Ioo 0 1 := ⟨(critR_nonneg _).trans_lt hr₀_mem.1, hr₀_mem.2⟩
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpoly52_gt : 3 / 4 < Real.polylog (5 / 2) (2 / 3) := by
    have hs := (Real.summable_polylog_term (5 / 2) (by norm_num : |(2 / 3 : ℝ)| < 1)).sum_le_tsum
      (Finset.range 3) fun _ _ ↦ by positivity
    simp only [← Real.polylog_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.cast_zero, Nat.cast_one, Real.one_rpow, div_one, pow_one] at hs
    norm_num [rpow_five_halves] at hs
    have h2 : (4 / 9 : ℝ) / (4 * (3 / 2)) < (4 / 9 : ℝ) / (4 * Real.sqrt 2) := by gcongr
    have h3 : (8 / 27 : ℝ) / (9 * (7 / 4)) < (8 / 27 : ℝ) / (9 * Real.sqrt 3) := by gcongr
    linarith
  have hr₀_lt : r₀ < 7 / 8 := by
    dsimp only [r₀]; rw [rMap_def, hexp_23, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num,
      div_lt_iff₀ (Real.polylog_pos (3 / 2) ⟨by norm_num, by norm_num⟩)]
    have hs52 := Real.summable_polylog_term (5 / 2 : ℝ) (by norm_num : |(2 / 3 : ℝ)| < 1)
    have hs32 := Real.summable_polylog_term (3 / 2 : ℝ) (by norm_num : |(2 / 3 : ℝ)| < 1)
    let f : ℕ → ℝ := fun n ↦ 8 * ((2 / 3 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ (5 / 2 : ℝ)) -
      7 * ((2 / 3 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ (3 / 2 : ℝ))
    have htot : 8 * Real.polylog (5 / 2) (2 / 3) - 7 * Real.polylog (3 / 2) (2 / 3) =
        ∑ n ∈ Finset.range 3, f n + ∑' j : ℕ, f (j + 3) := by
      rw [Real.polylog_def, Real.polylog_def, ← tsum_mul_left, ← tsum_mul_left,
        ← (hs52.mul_left 8).tsum_sub (hs32.mul_left 7),
        ← ((hs52.mul_left 8).sub (hs32.mul_left 7)).sum_add_tsum_nat_add 3]
    have htail_np : ∑' j : ℕ, f (j + 3) ≤ 0 := tsum_nonpos fun j ↦ by
      have hn : (4 : ℝ) ≤ ((j + 3 : ℕ) + 1 : ℝ) := by exact_mod_cast (by omega : 4 ≤ j + 3 + 1)
      dsimp only [f]; rw [sub_nonpos, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
        Real.rpow_add_one (by positivity), ← div_div, ← mul_div_assoc,
        div_le_iff₀ (by positivity : (0 : ℝ) < ((j + 3 : ℕ) + 1 : ℝ))]
      nlinarith [show 0 ≤ (2 / 3 : ℝ) ^ (j + 3 + 1) /
        ((j + 3 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) by positivity]
    have hhead_neg : ∑ n ∈ Finset.range 3, f n < 0 := by
      simp only [f, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.cast_zero, Nat.cast_one, Real.one_rpow, div_one, pow_one]
      norm_num [rpow_three_halves, rpow_five_halves]
      have h2 : (2 / 3 : ℝ) / (3 / 2) < (2 / 3 : ℝ) / Real.sqrt 2 := by gcongr
      have h3 : (104 / 243 : ℝ) / (7 / 4) < (104 / 243 : ℝ) / Real.sqrt 3 := by gcongr
      have : 8 * ((4 / 9 : ℝ) / (4 * Real.sqrt 2)) - 7 * ((4 / 9 : ℝ) / (2 * Real.sqrt 2)) =
        -((2 / 3 : ℝ) / Real.sqrt 2) := by field_simp; ring
      have : 8 * ((8 / 27 : ℝ) / (9 * Real.sqrt 3)) -
          7 * ((8 / 27 : ℝ) / (3 * Real.sqrt 3)) =
        -((104 / 243 : ℝ) / Real.sqrt 3) := by field_simp; ring
      linarith
    linarith
  have hval_r₀ : Real.binEntropy (19 / 20) < renyiDensity (ENNReal.ofReal 2) (5 / 2) r₀ := by
    rw [renyiDensity_ofReal (by norm_num) (by norm_num) (5 / 2) r₀,
      show (2 : ℝ) * (5 / 2) = 5 by norm_num,
      show (thermoPotential 5 r₀ - 2 * thermoPotential (5 / 2) r₀) / (1 - 2) =
        2 * thermoPotential (5 / 2) r₀ - thermoPotential 5 r₀ by ring,
      thermoPotential_of_gt hr₀_mem.1, (saddleAlpha_eq_iff hr₀_mem.1 hr₀_mem.2 hα₀).mpr rfl,
      generatingFun_def, hexp_23]
    have hphi52 : Real.log (3 / 2) + (7 / 8) * Real.log (3 / 4) <
        α₀ + r₀ * Real.log (Real.polylog (5 / 2) (2 / 3)) := by
      nlinarith [Real.log_lt_log (by norm_num) hpoly52_gt,
        Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num), hr₀_ioo.1, hr₀_lt]
    have hphi5 : thermoPotential 5 r₀ < (19 / 20 : ℝ) * Real.log (21 / 20) := by
      have hlt5 : (riemannZeta ((5 : ℝ) : ℂ)).re < 21 / 20 := by
        norm_num; dsimp only [s5] at hζ5_eq; linarith
      nlinarith [thermoPotential_le_mul_log_zeta (by norm_num : (2 : ℝ) < 5) hr₀_ioo,
        Real.log_lt_log (zero_lt_one.trans (re_riemannZeta_gt_one (by norm_num))) hlt5,
        Real.log_pos (by norm_num : (1 : ℝ) < 21 / 20), hr₀_ioo.1, hr₀_lt]
    have h20_lt : 20 * Real.binEntropy (19 / 20) < 20 * (2 * (Real.log (3 / 2) +
        7 / 8 * Real.log (3 / 4)) - 19 / 20 * Real.log (21 / 20)) := by
      have hL : 20 * Real.binEntropy (19 / 20) = Real.log ((20 : ℝ) ^ 20 / 19 ^ 19) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
          show (1 - 19 / 20 : ℝ) = 1 / 20 by norm_num, Real.log_div (by norm_num) (by norm_num),
          Real.log_div one_ne_zero (by norm_num), Real.log_one,
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
      have hR : 20 * (2 * (Real.log (3 / 2) + 7 / 8 * Real.log (3 / 4)) -
          19 / 20 * Real.log (21 / 20)) =
          Real.log ((3 / 2 : ℝ) ^ 40 * (3 / 4 : ℝ) ^ 35 / (21 / 20 : ℝ) ^ 19) := by
        symm; rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]; norm_num; ring
      rw [hL, hR]; exact Real.log_lt_log (by positivity) (by norm_num)
    linarith
  have hrstar_lt : rstar < 19 / 20 := by
    by_contra hge; push Not at hge
    have hle1 := renyiDensity_antitone_order (5 / 2) hr (by simp : (0 : ℝ≥0∞) ≤ ENNReal.ofReal 2)
    dsimp only at hle1; rw [renyiDensity_zero_eq_binEntropy (5 / 2) hr] at hle1
    have hle2 := Real.binEntropy_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨by norm_num; linarith, hr.2.le⟩ hge
    exact (hle1.trans hle2 |>.trans_lt hval_r₀).not_ge (hmax' hr₀_ioo)
  exact hrstar_lt.trans hcr5_gt

/-- The critical inverse density at `β = 5 / 2` satisfies `1 / 2 < critR (5 / 2)`. -/
theorem critR_five_halves_gt_half : (1 / 2 : ℝ) < critR (5 / 2) := by
  rw [critR_of_gt_two (by norm_num : (2 : ℝ) < 5 / 2), show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num,
    lt_div_iff₀ (zero_lt_one.trans (re_riemannZeta_gt_one (by norm_num)))]
  have hsum32 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ (3 / 2 : ℝ)) := by
    simpa only [one_pow] using (Real.summable_polylog_term_one_iff (3 / 2)).mpr (by norm_num)
  have hsum52 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ (5 / 2 : ℝ)) := by
    simpa only [one_pow] using (Real.summable_polylog_term_one_iff (5 / 2)).mpr (by norm_num)
  have htail32 : ∑' j : ℕ, (1 : ℝ) / ((j + 9 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 / 3 := by
    have ht := tsum_tail_le_of_telescope (g := fun j ↦ 2 / Real.sqrt ((j + 9 : ℕ) : ℝ))
      ((summable_nat_add_iff 9).mpr hsum32) (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
          (tendsto_add_atTop_nat 9)))) fun j ↦ by
      let m : ℝ := ((j + 9 : ℕ) : ℝ); let a := Real.sqrt m; let b := Real.sqrt (m + 1)
      have hm : 0 < m := by positivity
      have ha : 0 < a := Real.sqrt_pos.mpr hm; have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
      have ha2 : a ^ 2 = m := Real.sq_sqrt hm.le
      have hb2 : b ^ 2 = m + 1 := Real.sq_sqrt (by linarith)
      have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have hstep : a ≤ 2 * (m + 1) * (b - a) := by
        have := mul_le_mul_of_nonneg_right
          (by nlinarith [ha2, hb2, hab] : a * (b + a) ≤ 2 * (m + 1)) (sub_nonneg.mpr hab)
        nlinarith [show (b - a) * (b + a) = 1 by nlinarith [ha2, hb2]]
      rw [show ((j + 1 + 9 : ℕ) : ℝ) = m + 1 by dsimp only [m]; push_cast; ring,
        show ((j + 9 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) = (m + 1) * b from
          rpow_three_halves (by linarith),
        show 2 / a - 2 / b = 2 * (b - a) / (a * b) by field_simp [ha.ne', hb.ne'],
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    norm_num at ht ⊢
    rwa [show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ] at ht
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ) ^ (3 / 2 : ℝ) -
    2 * ((1 : ℝ) / (n + 1 : ℝ) ^ (5 / 2 : ℝ))
  have hf_sum : Summable f := hsum32.sub (hsum52.mul_left 2)
  have hdiff_eq : (riemannZeta ((3 / 2 : ℝ) : ℂ)).re - 2 * (riemannZeta ((5 / 2 : ℝ) : ℂ)).re =
      ∑ n ∈ Finset.range 9, f n + ∑' j : ℕ, f (j + 9) := by
    rw [← Real.polylog_one_right_eq_re_riemannZeta (by norm_num : (1 : ℝ) < 3 / 2),
      ← Real.polylog_one_right_eq_re_riemannZeta (by norm_num : (1 : ℝ) < 5 / 2),
      Real.polylog_def, Real.polylog_def]
    simp_rw [one_pow]; rw [← tsum_mul_left, ← hsum32.tsum_sub (hsum52.mul_left 2)]
    exact (hf_sum.sum_add_tsum_nat_add 9).symm
  have htail_f : ∑' j : ℕ, f (j + 9) ≤ 2 / 3 :=
    (((summable_nat_add_iff 9).mpr hf_sum).tsum_le_tsum
      (fun j ↦ sub_le_self _ (by positivity)) ((summable_nat_add_iff 9).mpr hsum32)).trans
      htail32
  have hterm {k : ℕ} {q : ℝ} (hk : 2 ≤ k) (hq : 0 < q) (hsq : q ^ 2 < k) :
      f (k - 1) ≤ ((k : ℝ) - 2) / ((k : ℝ) ^ 2 * q) := by
    have hkpos : (0 : ℝ) < k := by positivity
    have hkeq : ((k - 1 : ℕ) + 1 : ℝ) = k := by exact_mod_cast (by omega : k - 1 + 1 = k)
    dsimp only [f]; rw [hkeq, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
      Real.rpow_add_one hkpos.ne', rpow_three_halves hkpos]
    have hsqrt : q < Real.sqrt k := Real.lt_sqrt_of_sq_lt hsq
    calc (1 : ℝ) / (k * Real.sqrt k) - 2 * (1 / (k * Real.sqrt k * k))
        = ((k : ℝ) - 2) / (k ^ 2 * Real.sqrt k) := by
            field_simp [hkpos.ne', (Real.sqrt_pos.mpr hkpos).ne']
      _ ≤ ((k : ℝ) - 2) / (k ^ 2 * q) := by gcongr; exact sub_nonneg.mpr (by exact_mod_cast hk)
  have hhead : ∑ n ∈ Finset.range 9, f n < -(2 / 3 : ℝ) := by
    have h3 := hterm (k := 3) (q := 17 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h5 := hterm (k := 5) (q := 22 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h6 := hterm (k := 6) (q := 24 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h7 := hterm (k := 7) (q := 26 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h8 := hterm (k := 8) (q := 28 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h2 : f 1 = 0 := by dsimp only [f]; norm_num [rpow_three_halves, rpow_five_halves]; ring
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [f, rpow_three_halves, rpow_five_halves] at h2 h3 h5 h6 h7 h8 ⊢; linarith
  linarith

/-- Explicit witness at `(λ, β) = (∞, -1)` showing `h_∞(-1, 1 / 2) < h_∞(-1, 3 / 5)` (ruling
out `r = 1 / 2` as a maximizer; contrasted with `β ≥ 0` in `main.tex:558`). -/
theorem renyiDensity_top_neg_one_half_lt_three_fifths :
    renyiDensity ∞ (-1) (1 / 2) < renyiDensity ∞ (-1) (3 / 5) := by
  rw [renyiDensity_top_of_neg (by norm_num), renyiDensity_top_of_neg (by norm_num)]
  have hcr : critR (-1) = 0 := critR_of_le_two (by norm_num)
  have hE1 : maxEnergyDensity (1 / 2) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [maxEnergyDensity_def, (Nat.floor_eq_iff (n := 2) (by norm_num)).mpr (by norm_num)]
    norm_num
  have hE2 : maxEnergyDensity (3 / 5) = (2 / 5 : ℝ) * Real.log 2 := by
    rw [maxEnergyDensity_def, (Nat.floor_eq_iff (n := 1) (by norm_num)).mpr (by norm_num)]
    norm_num
  have hp {r a : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha1 : 1 < a) (heq : (a - 1) / (a + 1) = r) :
      thermoPotential (-1) r = Real.log a + r * Real.log (a / (a - 1) ^ 2) := by
    have hinv : |a⁻¹| < 1 := by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ ha1
    have hα : saddleAlpha (-1) r = Real.log a :=
      (saddleAlpha_eq_iff (by rw [hcr]; exact hr0) hr1 (Real.log_pos ha1)).mpr <| by
        rw [rMap_def, Real.exp_neg, Real.exp_log (by linarith), Real.polylog_neg_one_eq hinv,
          show (-1 : ℝ) - 1 = -2 by norm_num, Real.polylog_neg_two_eq hinv, ← heq]
        field_simp [show a ≠ 0 by linarith, sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ ha1).ne']
    rw [thermoPotential_of_gt (by rw [hcr]; exact hr0), hα, generatingFun_def, Real.exp_neg,
      Real.exp_log (by linarith), Real.polylog_neg_one_eq hinv]
    congr 2; field_simp [show a ≠ 0 by linarith, show a - 1 ≠ 0 by linarith]
  have hp1 := hp (r := 1 / 2) (a := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp2 := hp (r := 3 / 5) (a := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.log_div] at hp1 hp2
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hp1 hp2
  rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow] at hp2
  push_cast at hp1 hp2; rw [hE1, hE2, hp1, hp2]
  have hlog := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 27 < (2 : ℝ) ^ 43)
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Explicit joint non-vacuity witness confirming all standing micro-state, fluid-phase (`β = 3`,
`β ∈ (2, 3)`), and nonzero constant hypotheses used by the Case-1 and Case-2 theorems hold
simultaneously on concrete parameters. -/
theorem standing_hypotheses_nonvacuity :
    Nonempty (ZetaUrnState 4 2) ∧ 0 < zetaUrnZ 4 2 (5 / 2) ∧
      ((critR 3 + 1) / 2 ∈ Set.Ioo (critR 3) 1 ∧
        deriv (deriv (thermoPotential 3)) ((critR 3 + 1) / 2) < 0) ∧
      ((5 / 2 : ℝ) ∈ Set.Ioo 2 3 ∧ (critR (5 / 2) + 1) / 2 ∈ Set.Ioo (critR (5 / 2)) 1) := by
  have hcr3 : critR 3 < (critR 3 + 1) / 2 := by linarith [critR_lt_one 3]
  have hcr3_lt : (critR 3 + 1) / 2 < 1 := by linarith [critR_lt_one 3]
  have hcr52 : critR (5 / 2) < (critR (5 / 2) + 1) / 2 := by linarith [critR_lt_one (5 / 2)]
  have hcr52_lt : (critR (5 / 2) + 1) / 2 < 1 := by linarith [critR_lt_one (5 / 2)]
  exact ⟨nonempty_zetaUrnState (by norm_num) (by norm_num),
    zetaUrnZ_pos (by norm_num) (by norm_num) (5 / 2),
    ⟨⟨hcr3, hcr3_lt⟩, deriv_two_thermoPotential_r_fluid_neg hcr3 hcr3_lt⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨hcr52, hcr52_lt⟩⟩⟩

end Papers.arxiv_2307_14472

