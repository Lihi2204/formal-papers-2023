module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.BetaVariance

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# $\beta$-Variance Blow-Up Bounds, Virial Comparisons, and Compact-Support Estimates

Formalizes Corollary 2.18 (`corapplica2`, `\eqref{tstarparti2}`, `\eqref{tstarparti3}`,
`\eqref{tstarparti}`), the virial comparison `2 T^*_v ≤ T^*_{c_4}` (`\eqref{virialcomp}`,
`\eqref{compar1}`), the mass asymptotics as $M \to 8\pi^+$ and $M \to +\infty$, and the
compact-support radius bounds (including the origin-centered bound and general-$z_0$ counterexample
for Remark 2.22) in Section 2 of Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d
parabolic-elliptic Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`, `lines 2065–2312`).

## Main declarations

* `Papers.arxiv_2306_07076.pksCriticalTimeAt_le_uncenteredVariance_two`,
  `Papers.arxiv_2306_07076.pksCriticalTimeAt_le_uncenteredVariance`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundFive`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksUpperBoundFive`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundFour`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksUpperBoundFour`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundBetaVariance`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksUpperBoundBetaVariance`:
  critical-time and maximal-existence-time upper bounds $T^* \le T^*_c \le T^*_{c_5}, T^*_{c_4},
  T^*_{c_\beta}$.
* `Papers.arxiv_2306_07076.pksVirialBound_le_pksUpperBoundFour`,
  `Papers.arxiv_2306_07076.two_mul_pksVirialBound_le_pksUpperBoundFour`,
  `Papers.arxiv_2306_07076.two_mul_pksVirialBound_lt_pksUpperBoundFour`,
  `Papers.arxiv_2306_07076.tendsto_pksUpperBoundFour_eight_pi_ratio`,
  `Papers.arxiv_2306_07076.tendsto_pksUpperBoundFour_factor_atTop`,
  `Papers.arxiv_2306_07076.tendsto_pksVirialBound_factor_atTop`:
  virial factor comparisons and large-mass / near-critical asymptotics.
* `Papers.arxiv_2306_07076.pksUncenteredVariance_le_sq_of_support_closedBall`,
  `Papers.arxiv_2306_07076.pksTwoVariance_le_sq_sub_barycenter_of_support_closedBall`,
  `Papers.arxiv_2306_07076.pksTwoVariance_le_sq_sub_barycenter_sq_of_origin`,
  `Papers.arxiv_2306_07076.not_pksTwoVariance_le_sq_sub_barycenter_sq_general`,
  `Papers.arxiv_2306_07076.pksBetaVariance_le_four_mul_sq_of_support_closedBall`,
  `Papers.arxiv_2306_07076.pksUpperBoundFour_le_radius_bound`,
  `Papers.arxiv_2306_07076.pksUpperBoundFive_le_radius_bound`:
  compact-support radius bounds and the Remark 2.22 discrepancy analysis (`lines 2204–2209`).

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * `corapplica2` & remarks (`lines 2065–2102`, `2220–2312`, `\eqref{tstarparti2}`,
    `\eqref{tstarparti3}`, `\eqref{tstarparti}`):
    `pksCriticalTimeAt_le_uncenteredVariance_two`, `pksCriticalTimeAt_le_uncenteredVariance`,
    `pksCriticalTime_le_pksUpperBoundFive`, `maximalExistenceTime_le_pksUpperBoundFive`,
    `pksCriticalTime_le_pksUpperBoundFour`, `maximalExistenceTime_le_pksUpperBoundFour`,
    `pksCriticalTime_le_pksUpperBoundBetaVariance`,
    `maximalExistenceTime_le_pksUpperBoundBetaVariance`.
  * Virial & compact-support remarks (`lines 2123–2217`, `\eqref{virialcomp}`, `\eqref{compar1}`):
    `two_mul_pksVirialBound_le_pksUpperBoundFour`, `two_mul_pksVirialBound_lt_pksUpperBoundFour`,
    `pksVirialBound_le_pksUpperBoundFour`, `tendsto_pksUpperBoundFour_eight_pi_ratio`,
    `tendsto_pksUpperBoundFour_factor_atTop`, `tendsto_pksVirialBound_factor_atTop`,
    `pksUncenteredVariance_le_sq_of_support_closedBall`,
    `pksTwoVariance_le_sq_sub_barycenter_of_support_closedBall`,
    `pksTwoVariance_le_sq_sub_barycenter_sq_of_origin`,
    `not_pksTwoVariance_le_sq_sub_barycenter_sq_general`,
    `pksBetaVariance_le_four_mul_sq_of_support_closedBall`,
    `pksUpperBoundFour_le_radius_bound`, `pksUpperBoundFive_le_radius_bound`.

## Formalization Notes

* `lines 2204–2209` (Remark 2.22) write `V₂(n₀) ≤ R₀² - |B₀|²` for a ball `B'(z₀, R₀)` with
  arbitrary center `z₀ ∈ ℝ²`. That inequality holds when `z₀ = 0`
  (`pksTwoVariance_le_sq_sub_barycenter_sq_of_origin`) and fails in general for `z₀ ≠ 0`
  (`not_pksTwoVariance_le_sq_sub_barycenter_sq_general`), while the sharp general identity yields
  `V₂(n₀) ≤ R₀² - ‖z₀ - B₀‖² ≤ R₀²`
  (`pksTwoVariance_le_sq_sub_barycenter_of_support_closedBall`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Variance Upper Bounds on $T^*_c(n_0)$ and $T^*$ -/

section VarianceUpperBounds

/-- **Centerwise critical-time bound via uncentered 2-variance:** for `n₀ ∈ L¹(ℝ²)`
nonnegative with `M > 8π`, `T^*_{c, z}(n₀) ≤ Ṽ_z(2) / (4 ln(1 + (M - 8π)/(2M)))`. -/
theorem pksCriticalTimeAt_le_uncenteredVariance_two {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) (h2_int : Integrable (fun x ↦ ‖x - z‖ ^ 2 * n₀ x)) :
    pksCriticalTimeAt n₀ z ≤ pksUncenteredVariance n₀ z 2 /
      (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) := by
  set M := ∫ x, n₀ x; have hM_pos : 0 < M := by linarith [pi_pos]
  set T := pksCriticalTimeAt n₀ z; have hT_pos : 0 < T := pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z
  set μ := pksProbMeasure n₀
  have : IsProbabilityMeasure μ := isProbabilityMeasure_pksProbMeasure hn₀_int hn₀_nn hM_pos
  have hconv : ConvexOn ℝ Set.univ (fun r : ℝ ↦ Real.exp (-r)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa only [smul_eq_mul, neg_add, mul_neg] using
      convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - z‖ ^ 2 / (4 * T)
  have hf_eq : (fun x ↦ f x * n₀ x) = fun x ↦ (4 * T)⁻¹ * (‖x - z‖ ^ 2 * n₀ x) :=
    funext fun x ↦ by dsimp only [f]; ring
  have hfi : Integrable f μ := by
    rw [integrable_pksProbMeasure_iff hn₀_int hn₀_nn hM_pos, hf_eq]; exact h2_int.const_mul _
  have hgi : Integrable ((fun r : ℝ ↦ Real.exp (-r)) ∘ f) μ := by
    rw [integrable_pksProbMeasure_iff hn₀_int hn₀_nn hM_pos]
    refine (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hT_pos).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, f]; rw [neg_div]
  have hj := hconv.map_integral_le (Real.continuous_exp.comp continuous_neg).continuousOn
    isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hfi hgi
  have hf_int : ∫ x, f x ∂μ = pksUncenteredVariance n₀ z 2 / (4 * T) := by
    rw [integral_pksProbMeasure_eq hn₀_int hn₀_nn hM_pos f, pksUncenteredVariance_two,
      hf_eq, integral_const_mul]; ring
  have hgf_int : ∫ x, Real.exp (-f x) ∂μ = pksThresholdRatio M := by
    change ∫ x, ((fun r : ℝ ↦ Real.exp (-r)) ∘ f) x ∂μ = _
    rw [integral_pksProbMeasure_eq hn₀_int hn₀_nn hM_pos]
    have hhw : ∫ x, Real.exp (-f x) * n₀ x = pksThresholdMass M := by
      simpa only [f, neg_div, pksHeatWeight_def] using
        pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z
    dsimp only [Function.comp_apply]
    rw [hhw, ← div_eq_inv_mul, pksThresholdRatio_eq_div hM_pos.ne']
  rw [hf_int, hgf_int] at hj
  have hlog_le : -(pksUncenteredVariance n₀ z 2 / (4 * T)) ≤ Real.log (pksThresholdRatio M) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hj)
  have hlog_eq : -Real.log (pksThresholdRatio M) = Real.log (1 + (M - 8 * π) / (2 * M)) := by
    rw [← Real.log_inv, inv_pksThresholdRatio hM]
  have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hT_pos)).mp
    (by linarith : Real.log (1 + (M - 8 * π) / (2 * M)) ≤ pksUncenteredVariance n₀ z 2 / (4 * T))
  rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (log_inv_pksThresholdRatio_pos hM))]
  linarith

/-- **Centerwise critical-time bound via uncentered $\beta$-variance:**
for `2 ≤ β`, `T^*_{c, z}(n₀) ≤ Ṽ_z(β) / (4 ln(1 + (M - 8π)/(2M)))`. -/
theorem pksCriticalTimeAt_le_uncenteredVariance {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) {β : ℝ} (hβ : 2 ≤ β)
    (hβ_int : Integrable (fun x ↦ ‖x - z‖ ^ β * n₀ x)) :
    pksCriticalTimeAt n₀ z ≤ pksUncenteredVariance n₀ z β /
      (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) := by
  have hM_pos : 0 < ∫ x, n₀ x := by linarith [pi_pos]
  have h2_int : Integrable (fun x ↦ ‖x - z‖ ^ 2 * n₀ x) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_norm_sub_mul_of_le hn₀_int z (by norm_num : (0 : ℝ) ≤ 2) hβ hβ_int
  have hden_pos : 0 < 4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)) :=
    mul_pos (by norm_num) (log_inv_pksThresholdRatio_pos hM)
  exact (pksCriticalTimeAt_le_uncenteredVariance_two hn₀_int hn₀_nn hM z h2_int).trans
    (div_le_div_of_nonneg_right
      (pksUncenteredVariance_mono hn₀_int hn₀_nn hM_pos z two_pos hβ hβ_int) hden_pos.le)

/-- **Critical-time upper bound `T^*_c(n₀) ≤ T^*_{c_5}(n₀, β)`**. -/
theorem pksCriticalTime_le_pksUpperBoundFive {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    {β : ℝ} (hβ : 2 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    pksCriticalTime n₀ ≤ pksUpperBoundFive n₀ β := by
  set M := ∫ x, n₀ x; set denom := 4 * Real.log (1 + (M - 8 * π) / (2 * M))
  have hden_pos : 0 < denom := mul_pos (by norm_num) (log_inv_pksThresholdRatio_pos hM)
  rw [pksUpperBoundFive_def]
  change pksCriticalTime n₀ ≤ sInf (Set.range fun z ↦ pksUncenteredVariance n₀ z β) / denom
  rw [le_div_iff₀ hden_pos]; refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩; dsimp only; rw [← le_div_iff₀ hden_pos]
  exact (pksCriticalTime_le_at hn₀_int hn₀_nn hM z).trans
    (pksCriticalTimeAt_le_uncenteredVariance hn₀_int hn₀_nn hM z hβ
      (integrable_norm_sub_rpow_mul hn₀_int (by linarith) hβ_int z))

/-- **Maximal existence time upper bound `T^* ≤ T^*_{c_5}(n₀, β)`**. -/
theorem maximalExistenceTime_le_pksUpperBoundFive {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) (hM : 8 * π < ∫ x, n₀ x)
    {β : ℝ} (hβ : 2 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    T_star.toReal ≤ pksUpperBoundFive n₀ β ∧
      T_star ≤ ENNReal.ofReal (pksUpperBoundFive n₀ β) :=
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM
  have hc5 := pksCriticalTime_le_pksUpperBoundFive hn.integrable_initial hn.nonneg_initial hM hβ
    hβ_int
  ⟨htc.1.trans hc5, htc.2.trans (ENNReal.ofReal_le_ofReal hc5)⟩

/-- **Critical-time upper bound `T^*_c(n₀) ≤ T^*_{c_4}(n₀)`**. -/
theorem pksCriticalTime_le_pksUpperBoundFour {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (h2_int : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) :
    pksCriticalTime n₀ ≤ pksUpperBoundFour n₀ := by
  have hM_ne : ∫ x, n₀ x ≠ 0 := (by linarith [pi_pos] : 0 < ∫ x, n₀ x).ne'
  have h2_rpow : Integrable (fun x ↦ ‖x‖ ^ (2 : ℝ) * n₀ x) := by
    simpa only [Real.rpow_two] using h2_int
  refine (pksCriticalTime_le_pksUpperBoundFive hn₀_int hn₀_nn hM le_rfl h2_rpow).trans_eq ?_
  rw [pksUpperBoundFive_def, pksUpperBoundFour_def, pksBetaVariance_two_eq_inf hn₀_int hM_ne h2_int]

/-- **Maximal existence time upper bound `T^* ≤ T^*_{c_4}(n₀)`**. -/
theorem maximalExistenceTime_le_pksUpperBoundFour {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) (hM : 8 * π < ∫ x, n₀ x)
    (h2_int : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) :
    T_star.toReal ≤ pksUpperBoundFour n₀ ∧ T_star ≤ ENNReal.ofReal (pksUpperBoundFour n₀) :=
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM
  have hc4 := pksCriticalTime_le_pksUpperBoundFour hn.integrable_initial hn.nonneg_initial hM h2_int
  ⟨htc.1.trans hc4, htc.2.trans (ENNReal.ofReal_le_ofReal hc4)⟩

/-- **Critical-time upper bound via centralized $\beta$-variance:** for `2 ≤ β`,
`T^*_c(n₀) ≤ V_β(n₀) / (4 ln(1 + (M - 8π)/(2M)))`. -/
theorem pksCriticalTime_le_pksUpperBoundBetaVariance {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    {β : ℝ} (hβ : 2 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    pksCriticalTime n₀ ≤ pksUpperBoundBetaVariance n₀ β := by
  have hM_pos : 0 < ∫ x, n₀ x := by linarith [pi_pos]
  have h2_int : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_norm_mul_of_le hn₀_int (by norm_num : (0 : ℝ) ≤ 2) hβ hβ_int
  have hden_pos : 0 < 4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)) :=
    mul_pos (by norm_num) (log_inv_pksThresholdRatio_pos hM)
  have hc4 := pksCriticalTime_le_pksUpperBoundFour hn₀_int hn₀_nn hM h2_int
  rw [pksUpperBoundFour_def] at hc4; rw [pksUpperBoundBetaVariance_def]
  exact hc4.trans (div_le_div_of_nonneg_right
    (pksBetaVariance_two_le hn₀_int hn₀_nn hM_pos hβ hβ_int) hden_pos.le)

/-- **Maximal existence time upper bound via centralized $\beta$-variance**. -/
theorem maximalExistenceTime_le_pksUpperBoundBetaVariance {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) (hM : 8 * π < ∫ x, n₀ x)
    {β : ℝ} (hβ : 2 ≤ β) (hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x)) :
    T_star.toReal ≤ pksUpperBoundBetaVariance n₀ β ∧
      T_star ≤ ENNReal.ofReal (pksUpperBoundBetaVariance n₀ β) :=
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM
  have hcb := pksCriticalTime_le_pksUpperBoundBetaVariance hn.integrable_initial
    hn.nonneg_initial hM hβ hβ_int
  ⟨htc.1.trans hcb, htc.2.trans (ENNReal.ofReal_le_ofReal hcb)⟩

end VarianceUpperBounds

/-! ### 2. Virial Comparisons, Asymptotic Limits, and Compact-Support Radius Bounds -/

section VirialAndSupportRemarks

private lemma virial_factor_lt_upperBoundFour_factor {M : ℝ} (hM : 8 * π < M) :
    4 * π / (M - 8 * π) < (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹ := by
  have hM_pos : 0 < M := by linarith [pi_pos]
  have hu_pos : 0 < (M - 8 * π) / (2 * M) := div_pos (sub_pos.mpr hM) (by positivity)
  have hlog_pos : 0 < Real.log (1 + (M - 8 * π) / (2 * M)) := log_inv_pksThresholdRatio_pos hM
  have hlog_lt : Real.log (1 + (M - 8 * π) / (2 * M)) < (M - 8 * π) / (2 * M) := by
    linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + (M - 8 * π) / (2 * M))
      (by linarith : 1 + (M - 8 * π) / (2 * M) ≠ 1)]
  have hmul_lt : 16 * π * Real.log (1 + (M - 8 * π) / (2 * M)) < M - 8 * π := by
    have h1 := mul_lt_mul_of_pos_left hlog_lt (by positivity : (0 : ℝ) < 16 * π)
    have h2 : 16 * π * ((M - 8 * π) / (2 * M)) = (8 * π / M) * (M - 8 * π) := by
      have hMne : M ≠ 0 := hM_pos.ne'; field_simp; ring
    have h3 := mul_lt_mul_of_pos_right ((div_lt_one hM_pos).mpr hM) (sub_pos.mpr hM)
    linarith
  rw [lt_inv_comm₀ (div_pos (by positivity) (sub_pos.mpr hM)) (by positivity),
    inv_div, lt_div_iff₀ (by positivity)]
  linarith

/-- **Strict factor comparison `2 * T^*_v < T^*_{c_4}`** when `0 < V_2(n₀)` and `M > 8π`. -/
theorem two_mul_pksVirialBound_lt_pksUpperBoundFour {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hM : 8 * π < ∫ x, n₀ x) (hV : 0 < pksBetaVariance n₀ 2) :
    2 * pksVirialBound n₀ < pksUpperBoundFour n₀ := by
  rw [pksVirialBound_def, pksUpperBoundFour_def]
  have h1 : 2 * (2 * π * pksBetaVariance n₀ 2 / ((∫ x, n₀ x) - 8 * π)) =
      pksBetaVariance n₀ 2 * (4 * π / ((∫ x, n₀ x) - 8 * π)) := by ring
  have h2 : pksBetaVariance n₀ 2 /
      (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) =
      pksBetaVariance n₀ 2 *
        (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)))⁻¹ := div_eq_mul_inv _ _
  rw [h1, h2]; exact mul_lt_mul_of_pos_left (virial_factor_lt_upperBoundFour_factor hM) hV

/-- **Non-strict virial factor comparison `2 * T^*_v ≤ T^*_{c_4}`** for a.e. nonnegative `n₀`
with supercritical mass `M > 8π`. -/
theorem two_mul_pksVirialBound_le_pksUpperBoundFour {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x) :
    2 * pksVirialBound n₀ ≤ pksUpperBoundFour n₀ := by
  rcases eq_or_lt_of_le (pksBetaVariance_nonneg hn₀_nn 2) with h0 | hpos
  · rw [pksVirialBound_def, pksUpperBoundFour_def, ← h0]; norm_num
  · exact (two_mul_pksVirialBound_lt_pksUpperBoundFour hM hpos).le

/-- **Virial comparison `T^*_v ≤ T^*_{c_4}`:** for a.e. nonnegative `n₀` with supercritical mass
`M > 8π`, the classical virial bound is at most `T^*_{c_4}`. -/
theorem pksVirialBound_le_pksUpperBoundFour {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x) :
    pksVirialBound n₀ ≤ pksUpperBoundFour n₀ := by
  have hnn : 0 ≤ pksVirialBound n₀ := by
    rw [pksVirialBound_def]
    exact div_nonneg (mul_nonneg (by positivity) (pksBetaVariance_nonneg hn₀_nn 2))
      (sub_pos.mpr hM).le
  linarith [two_mul_pksVirialBound_le_pksUpperBoundFour hn₀_nn hM]

/-- **Critical-mass asymptotic ratio:** as `M → 8π⁺`, the ratio between the mass factor of
`T^*_{c_4}` and that of `T^*_v` tends to `2`. -/
theorem tendsto_pksUpperBoundFour_eight_pi_ratio :
    Tendsto
      (fun M : ℝ ↦ (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹ / (2 * π / (M - 8 * π)))
      (𝓝[>] (8 * π)) (𝓝 2) := by
  have hu_tend : Tendsto (fun M : ℝ ↦ (M - 8 * π) / (2 * M)) (𝓝[>] (8 * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun M : ℝ ↦ (M - 8 * π) / (2 * M)) (8 * π) := by
        have hden : 2 * (8 * π) ≠ 0 := by positivity
        fun_prop (disch := exact hden)
      rw [show (0 : ℝ) = (8 * π - 8 * π) / (2 * (8 * π)) by simp]
      exact hcont.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with M hM
      rw [Set.mem_Ioi] at hM; exact div_pos (sub_pos.mpr hM) (by linarith [pi_pos])
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[>] 0) (𝓝 1) := by
    have h0 := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero_right
    rw [inv_one] at h0; refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp only [Real.log_one, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hfront : Tendsto (fun M : ℝ ↦ M / (4 * π)) (𝓝[>] (8 * π)) (𝓝 2) := by
    have hcont : ContinuousAt (fun M : ℝ ↦ M / (4 * π)) (8 * π) := by
      have hden : 4 * π ≠ 0 := by positivity
      fun_prop (disch := exact hden)
    have hpi : π ≠ 0 := pi_ne_zero
    rw [show (2 : ℝ) = (8 * π) / (4 * π) by field_simp; ring]
    exact hcont.continuousWithinAt.tendsto
  have hprod := hfront.mul ((hslope.comp hu_tend).inv₀ one_ne_zero)
  rw [inv_one, mul_one] at hprod; refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  have hM_pos : 0 < M := by linarith [pi_pos]
  have hM8 : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'; have hpi : π ≠ 0 := pi_ne_zero
  have hlog : Real.log (1 + (M - 8 * π) / (2 * M)) ≠ 0 := (log_inv_pksThresholdRatio_pos hM).ne'
  dsimp only [Function.comp_apply]; field_simp

/-- **Large-mass limit of `T^*_{c_4}` factor:** as `M → ∞`,
`(4 ln(1 + (M - 8π)/(2M)))⁻¹ → (4 ln(3/2))⁻¹`. -/
theorem tendsto_pksUpperBoundFour_factor_atTop :
    Tendsto (fun M : ℝ ↦ (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹)
      atTop (𝓝 ((4 * Real.log (3 / 2))⁻¹)) := by
  have hfrac : Tendsto (fun M : ℝ ↦ 1 + (M - 8 * π) / (2 * M)) atTop (𝓝 (3 / 2)) := by
    have hsub : Tendsto (fun M : ℝ ↦ 3 / 2 - 4 * π / M) atTop (𝓝 (3 / 2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with M (hM : 0 < M)
    have hMne : M ≠ 0 := hM.ne'; field_simp; ring
  have hlog := (tendsto_const_nhds (x := (4 : ℝ))).mul
    ((Real.continuousAt_log (by norm_num)).tendsto.comp hfrac)
  have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  exact hlog.inv₀ (by positivity)

/-- **Large-mass limit of `T^*_v` factor:** as `M → ∞`, `2π / (M - 8π) → 0`. -/
theorem tendsto_pksVirialBound_factor_atTop :
    Tendsto (fun M : ℝ ↦ 2 * π / (M - 8 * π)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)

private lemma integrable_rpow_norm_sub_mul_of_support_closedBall {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) {z₀ : EuclideanSpace ℝ (Fin 2)} {R₀ β : ℝ} (hβ : 0 ≤ β)
    (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall z₀ R₀ → n₀ x = 0)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x ↦ ‖x - z‖ ^ β * n₀ x) := by
  have hcont : Continuous (fun x ↦ ‖x - z‖ ^ β) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦ Or.inr hβ
  set C := (max R₀ 0 + ‖z₀ - z‖) ^ β
  refine (hn₀_int.norm.const_mul C).mono'
    (hcont.aestronglyMeasurable.mul hn₀_int.aestronglyMeasurable) (hsupp.mono fun x hx ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  by_cases hmem : x ∈ Metric.closedBall z₀ R₀
  · rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have htri : ‖x - z‖ ≤ max R₀ 0 + ‖z₀ - z‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub x z₀ z, le_max_left R₀ 0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) htri hβ) (norm_nonneg _)
  · rw [hx hmem, norm_zero, mul_zero, mul_zero]

private lemma nonneg_radius_of_support_closedBall {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hM : 0 < ∫ x, n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)} {R₀ : ℝ}
    (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall z₀ R₀ → n₀ x = 0) : 0 ≤ R₀ := by
  by_contra hlt; push Not at hlt
  have hae : n₀ =ᵐ[volume] 0 := hsupp.mono fun x hx ↦
    hx (by rw [Metric.mem_closedBall]; linarith [dist_nonneg (x := x) (y := z₀)])
  rw [integral_congr_ae hae] at hM; simp only [Pi.zero_apply, integral_zero] at hM
  exact lt_irrefl 0 hM

/-- **Uncentered $\beta$-variance radius bound:** if `n₀` vanishes a.e. outside
`Metric.closedBall z₀ R₀`, then `Ṽ_{z₀}(β) ≤ R₀²` for all `β > 0`. -/
theorem pksUncenteredVariance_le_sq_of_support_closedBall {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 0 < ∫ x, n₀ x)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {R₀ β : ℝ} (hβ : 0 < β)
    (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall z₀ R₀ → n₀ x = 0) :
    pksUncenteredVariance n₀ z₀ β ≤ R₀ ^ 2 := by
  have hR₀ := nonneg_radius_of_support_closedBall hM hsupp
  have hint := integrable_rpow_norm_sub_mul_of_support_closedBall hn₀_int hβ.le hsupp z₀
  have hle : ∫ x, ‖x - z₀‖ ^ β * n₀ x ≤ ∫ x, R₀ ^ β * n₀ x := by
    refine integral_mono_ae hint (hn₀_int.const_mul _) ?_
    filter_upwards [hn₀_nn, hsupp] with x hxnn hxsupp
    by_cases hmem : x ∈ Metric.closedBall z₀ R₀
    · rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hmem hβ.le) hxnn
    · rw [hxsupp hmem, mul_zero, mul_zero]
  rw [integral_const_mul] at hle
  set M := ∫ x, n₀ x; set I := ∫ x, ‖x - z₀‖ ^ β * n₀ x
  have hM_le : M⁻¹ * I ≤ R₀ ^ β := by
    calc M⁻¹ * I ≤ M⁻¹ * (R₀ ^ β * M) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM.le)
      _ = R₀ ^ β := by rw [mul_comm (R₀ ^ β), ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
  have hbase_nn : 0 ≤ M⁻¹ * I := mul_nonneg (inv_nonneg.mpr hM.le)
    (integral_nonneg_of_ae (hn₀_nn.mono fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hx))
  have hr := Real.rpow_le_rpow hbase_nn hM_le (div_nonneg zero_le_two hβ.le)
  rw [← Real.rpow_mul hR₀, mul_div_cancel₀ _ hβ.ne', Real.rpow_two] at hr
  rwa [pksUncenteredVariance_def]

/-- **Centralized 2-variance radius and barycenter bound:** if `n₀` vanishes a.e. outside
`Metric.closedBall z₀ R₀`, then `V₂(n₀) ≤ R₀² - ‖z₀ - B₀‖² ≤ R₀²`. -/
theorem pksTwoVariance_le_sq_sub_barycenter_of_support_closedBall
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x, n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)} {R₀ : ℝ}
    (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall z₀ R₀ → n₀ x = 0) :
    pksBetaVariance n₀ 2 ≤ R₀ ^ 2 - ‖z₀ - pksVirialBarycenter n₀‖ ^ 2 ∧
      R₀ ^ 2 - ‖z₀ - pksVirialBarycenter n₀‖ ^ 2 ≤ R₀ ^ 2 := by
  have h2_int : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) := by
    simpa only [sub_zero, Real.rpow_two] using
      integrable_rpow_norm_sub_mul_of_support_closedBall hn₀_int (by norm_num : (0 : ℝ) ≤ 2) hsupp 0
  have hsplit := pksUncenteredVariance_two_eq hn₀_int hM.ne' h2_int z₀
  have hle := pksUncenteredVariance_le_sq_of_support_closedBall hn₀_int hn₀_nn hM two_pos hsupp
  exact ⟨by linarith, sub_le_self _ (sq_nonneg _)⟩

/-- **Origin-centered 2-variance radius and barycenter bound:** when the enclosing ball is
centered at `z₀ = 0`, `V₂(n₀) ≤ R₀² - ‖B₀‖² ≤ R₀²`. -/
theorem pksTwoVariance_le_sq_sub_barycenter_sq_of_origin
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x, n₀ x) {R₀ : ℝ}
    (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall 0 R₀ → n₀ x = 0) :
    pksBetaVariance n₀ 2 ≤ R₀ ^ 2 - ‖pksVirialBarycenter n₀‖ ^ 2 ∧
      R₀ ^ 2 - ‖pksVirialBarycenter n₀‖ ^ 2 ≤ R₀ ^ 2 := by
  simpa only [zero_sub, norm_neg] using
    pksTwoVariance_le_sq_sub_barycenter_of_support_closedBall hn₀_int hn₀_nn hM hsupp

/-- **Counterexample to unshifted `V₂(n₀) ≤ R₀² - ‖B₀‖²` for `z₀ ≠ 0`:** for a supercritical
compactly supported nonnegative datum `n₀` on `Metric.closedBall z₀ R₀` with `z₀ ≠ 0`, the
inequality `V₂(n₀) ≤ R₀² - ‖B₀‖²` fails. -/
theorem not_pksTwoVariance_le_sq_sub_barycenter_sq_general :
    ∃ (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) (R₀ : ℝ),
      0 < R₀ ∧ Integrable n₀ ∧ 0 ≤ᵐ[volume] n₀ ∧ MemLp n₀ ⊤ volume ∧
        8 * π < ∫ x, n₀ x ∧ HasCompactSupport n₀ ∧
        (∀ x, x ∉ Metric.closedBall z₀ R₀ → n₀ x = 0) ∧
        ¬ (pksBetaVariance n₀ 2 ≤ R₀ ^ 2 - ‖pksVirialBarycenter n₀‖ ^ 2) := by
  set z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 : ℝ)
  set n₀ : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball z₀ 1).indicator fun _ ↦ (16 : ℝ)
  have hn₀_top : MemLp n₀ ⊤ volume :=
    memLp_indicator_const ⊤ measurableSet_ball.nullMeasurableSet 16 (Or.inr measure_ball_lt_top.ne)
  have hn₀_int : Integrable n₀ := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet 16
      (Or.inr measure_ball_lt_top.ne))
  have hn₀_nn : 0 ≤ᵐ[volume] n₀ :=
    ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hvol : volume (Metric.ball z₀ 1) = ENNReal.ofReal π := by
    have h := InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℝ (Fin 2)) (k := 1)
      (by simp) z₀ 1
    rw [show finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp] at h
    rwa [ENNReal.ofReal_one, one_pow, one_mul, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one] at h
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x = 16 * π := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, measureReal_def,
      hvol, ENNReal.toReal_ofReal pi_pos.le, mul_comm]
  have hM : 8 * π < ∫ x, n₀ x := by rw [hmass]; linarith [pi_pos]
  have hM_pos : 0 < ∫ x, n₀ x := by linarith [pi_pos]
  have hsupp_pt : ∀ x, x ∉ Metric.closedBall z₀ 1 → n₀ x = 0 := fun x hx ↦
    Set.indicator_of_notMem (fun hb ↦ hx (Metric.ball_subset_closedBall hb)) _
  have hcs : HasCompactSupport n₀ := by
    refine (isCompact_closedBall z₀ 1).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall)
    by_cases hb : x ∈ Metric.ball z₀ 1
    · exact Metric.ball_subset_closedBall hb
    · exact absurd (Set.indicator_of_notMem hb _) hx
  refine ⟨n₀, z₀, 1, one_pos, hn₀_int, hn₀_nn, hn₀_top, hM, hcs, hsupp_pt, fun hfalse ↦ ?_⟩
  have hV_nn : 0 ≤ pksBetaVariance n₀ 2 := pksBetaVariance_nonneg hn₀_nn 2
  have hV_le := (pksTwoVariance_le_sq_sub_barycenter_of_support_closedBall hn₀_int hn₀_nn hM_pos
    (ae_of_all _ hsupp_pt)).1
  have hdist_sq : ‖z₀ - pksVirialBarycenter n₀‖ ^ 2 ≤ 1 := by linarith
  have hdist : ‖z₀ - pksVirialBarycenter n₀‖ ≤ 1 := by
    nlinarith [norm_nonneg (z₀ - pksVirialBarycenter n₀)]
  have hz₀_norm : ‖z₀‖ = 3 := by simp [z₀, PiLp.norm_single]
  have htri : ‖z₀‖ ≤ ‖z₀ - pksVirialBarycenter n₀‖ + ‖pksVirialBarycenter n₀‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (z₀ - pksVirialBarycenter n₀) (pksVirialBarycenter n₀)
  have hB_ge : 2 ≤ ‖pksVirialBarycenter n₀‖ := by linarith
  have hB_sq : 4 ≤ ‖pksVirialBarycenter n₀‖ ^ 2 := by nlinarith
  linarith

/-- **Centralized $\beta$-variance radius bound:** if `n₀` vanishes a.e. outside
`Metric.closedBall z₀ R₀` and `1 ≤ β`, then `V_β(n₀) ≤ 4 R₀²`. -/
theorem pksBetaVariance_le_four_mul_sq_of_support_closedBall
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x, n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)} {R₀ β : ℝ} (hβ : 1 ≤ β)
    (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall z₀ R₀ → n₀ x = 0) :
    pksBetaVariance n₀ β ≤ 4 * R₀ ^ 2 := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hβ_int : Integrable (fun x ↦ ‖x‖ ^ β * n₀ x) := by
    simpa only [sub_zero] using
      integrable_rpow_norm_sub_mul_of_support_closedBall hn₀_int hβ_pos.le hsupp 0
  have hlow := (pksBetaVariance_inf_bounds_of_one_le hn₀_int hn₀_nn hM hβ hβ_int).1
  have hinf_le := csInf_le (bddBelow_range_pksUncenteredVariance hn₀_nn β) ⟨z₀, rfl⟩
  have hR := pksUncenteredVariance_le_sq_of_support_closedBall hn₀_int hn₀_nn hM hβ_pos hsupp
  linarith

/-- **Comparison of `T^*_{c_4}` with the compact-support radius bound:**
if `n₀` vanishes a.e. outside `Metric.closedBall z₀ R₀`, then
`T^*_{c_4}(n₀) ≤ R₀² / (4 ln(1 + (M - 8π)/(2M)))`. -/
theorem pksUpperBoundFour_le_radius_bound {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {R₀ : ℝ}
    (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall z₀ R₀ → n₀ x = 0) :
    pksUpperBoundFour n₀ ≤
      R₀ ^ 2 / (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) := by
  have hM_pos : 0 < ∫ x, n₀ x := by linarith [pi_pos]
  have hden_pos : 0 < 4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)) :=
    mul_pos (by norm_num) (log_inv_pksThresholdRatio_pos hM)
  have hV := pksTwoVariance_le_sq_sub_barycenter_of_support_closedBall hn₀_int hn₀_nn hM_pos hsupp
  rw [pksUpperBoundFour_def]; exact div_le_div_of_nonneg_right (hV.1.trans hV.2) hden_pos.le

/-- **Comparison of `T^*_{c_5}` with the compact-support radius bound:**
if `n₀` vanishes a.e. outside `Metric.closedBall z₀ R₀` and `0 < β`, then
`T^*_{c_5}(n₀, β) ≤ R₀² / (4 ln(1 + (M - 8π)/(2M)))`. -/
theorem pksUpperBoundFive_le_radius_bound {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {R₀ β : ℝ} (hβ : 0 < β)
    (hsupp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall z₀ R₀ → n₀ x = 0) :
    pksUpperBoundFive n₀ β ≤
      R₀ ^ 2 / (4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x))) := by
  have hM_pos : 0 < ∫ x, n₀ x := by linarith [pi_pos]
  have hden_pos : 0 < 4 * Real.log (1 + ((∫ x, n₀ x) - 8 * π) / (2 * ∫ x, n₀ x)) :=
    mul_pos (by norm_num) (log_inv_pksThresholdRatio_pos hM)
  have hinf_le := csInf_le (bddBelow_range_pksUncenteredVariance hn₀_nn β) ⟨z₀, rfl⟩
  have hR := pksUncenteredVariance_le_sq_of_support_closedBall hn₀_int hn₀_nn hM_pos hβ hsupp
  rw [pksUpperBoundFive_def]; exact div_le_div_of_nonneg_right (hinf_le.trans hR) hden_pos.le

end VirialAndSupportRemarks

end Papers.arxiv_2306_07076

end
