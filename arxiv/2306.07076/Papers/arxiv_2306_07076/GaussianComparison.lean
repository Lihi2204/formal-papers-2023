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

public import Papers.arxiv_2306_07076.GaussianDatum
public import Papers.arxiv_2306_07076.LowerBounds
public import Papers.arxiv_2306_07076.QuantileCriteria
public import Papers.arxiv_2306_07076.VarianceBounds

import PaperLib.Analysis.PDE.HeatKernel.PlanarDisk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Gaussian Example: Lower Bounds, Upper-Bound Comparisons, and Non-Vacuity Witness

Formalizes the lower-bound optimality and comparison results in Section 4.1 (`lines 2856–3216`)
of Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic
Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`) for $n_0(x) = M p_\sigma(x - z_0)$, together with a
joint intended-domain non-vacuity witness.

## Main declarations

* `Papers.arxiv_2306_07076.pksLowerBoundFive_pksGaussianInitial_eq`,
  `Papers.arxiv_2306_07076.pksLowerBoundFive_pksGaussianInitial_top`,
  `Papers.arxiv_2306_07076.pksGaussianInitial_lower_subopt_a`,
  `Papers.arxiv_2306_07076.pksGaussianInitial_lower_subopt_b`,
  `Papers.arxiv_2306_07076.pksGaussianInitial_lower_subopt_c`,
  `Papers.arxiv_2306_07076.tendsto_pksGaussianInitial_lower_subopt_ratio`:
  optimality of $T^*_{c_5}$ (`\eqref{loweroptim}`), suboptimal $L^p$ / $L^\infty$ bounds, and
  near-critical $M \to 8\pi^+$ asymptotic equivalence.
* `Papers.arxiv_2306_07076.pksDiskMass_pksGaussianInitial_center`,
  `Papers.arxiv_2306_07076.pksRadialCdf_pksGaussianInitial_center`,
  `Papers.arxiv_2306_07076.pksRadialQuantile_pksGaussianInitial_center`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo_pksGaussianInitial_le_eps`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo_pksGaussianInitial_le_theta`,
  `Papers.arxiv_2306_07076.not_compact_support_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.pksQuantileF_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.strictMonoOn_pksQuantileF_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.pksCriticalTime_lt_pksUpperBoundTwo_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.pksUpperBoundFour_pksGaussianInitial_eq`,
  `Papers.arxiv_2306_07076.pksCriticalTime_lt_pksUpperBoundFour_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.pksGaussianInitial_c0_comparison`,
  `Papers.arxiv_2306_07076.tendsto_pksUpperBoundFour_div_pksCriticalTime_pksGaussianInitial`:
  applications of `corapplica1`, `corapplica3`, and `corapplica2` to Gaussians.
* `Papers.arxiv_2306_07076.joint_nonvacuity_gaussian_witness`:
  joint intended-domain non-vacuity witness at `M = 16 * π`, `σ = 1`, `z₀ = 0`.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 4.1 (`lines 2856–3216`): `\eqref{loweroptim}` and suboptimal bounds
    (`lines 2856–2974`), `corapplica1` / `corapplica3` / `corapplica2` comparisons
    (`lines 2981–3216`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal NNReal

/-! ### 1. $L^p$ Lower Bounds and Optimality -/

section LowerBounds

private lemma ratio_div_eLpNorm_pksGaussianInitial_rpow {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q < ⊤) :
    (M / (eLpNorm (pksGaussianInitial M σ z₀) q volume).toReal) ^ pksConjExp q =
      q.toReal ^ (pksConjExp q - 1) * (4 * π * σ) := by
  set q' : ℝ := pksConjExp q
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hqtop.ne
  have hq'_pos : 0 < q' := pksConjExp_pos hq1; have h4πσ : 0 < 4 * π * σ := by positivity
  have hinv_sum := inv_add_inv_pksConjExp hq1 hqtop.ne
  have hnorm : (eLpNorm (pksGaussianInitial M σ z₀) q volume).toReal =
      M * (q.toReal ^ (-(1 / q.toReal)) * (4 * π * σ) ^ (-(1 / q'))) := by
    rw [eLpNorm_pksGaussianInitial_eq hM.le hσ z₀ hq1.le hqtop,
      show 1 / q.toReal - 1 = -(1 / q') by linarith, mul_assoc]
  rw [show M / (eLpNorm (pksGaussianInitial M σ z₀) q volume).toReal =
        q.toReal ^ (1 / q.toReal) * (4 * π * σ) ^ (1 / q') by
      rw [hnorm, div_mul_eq_div_div, div_self hM.ne', one_div, mul_inv,
        ← Real.rpow_neg hq_pos.le, ← Real.rpow_neg h4πσ.le, neg_neg, neg_neg, one_div],
    Real.mul_rpow (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg h4πσ.le _),
    ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul h4πσ.le,
    one_div_mul_cancel hq'_pos.ne', Real.rpow_one]
  congr 2; have hq'ne : q' ≠ 0 := hq'_pos.ne'
  linarith [show q' * (1 / q.toReal) = q' - 1 by
    calc q' * (1 / q.toReal) = q' * (1 - 1 / q') := by
          rw [show 1 / q.toReal = 1 - 1 / q' by linarith]
      _ = q' - 1 := by field_simp, mul_comm (1 / q.toReal) q']

/-- **Optimality of the supremum $L^q$ lower bound:** for `8 * π < M`, `0 < σ`, and `1 < p` with
`pksConjExp p ≤ (1 - pksThresholdRatio M)⁻¹`,
`pksLowerBoundFive (pksGaussianInitial M σ z₀) p = pksCriticalTime (pksGaussianInitial M σ z₀) =
σ * (2 * M / (M - 8 * π))`. -/
theorem pksLowerBoundFive_pksGaussianInitial_eq {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp_conj : pksConjExp p ≤ (1 - pksThresholdRatio M)⁻¹) :
    pksLowerBoundFive (pksGaussianInitial M σ z₀) p =
        pksCriticalTime (pksGaussianInitial M σ z₀) ∧
      pksCriticalTime (pksGaussianInitial M σ z₀) = σ * (2 * M / (M - 8 * π)) := by
  set n₀ := pksGaussianInitial M σ z₀; set a : ℝ := pksThresholdRatio M
  have hMpos : 0 < M := by linarith [pi_pos]
  have ha_pos : 0 < a := pksThresholdRatio_pos hM
  have ha_lt : a < 1 := pksThresholdRatio_lt_one hM
  have hmass : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by
    rwa [integral_pksGaussianInitial M hσ z₀]
  have htc_eq := pksCriticalTime_pksGaussianInitial_eq hM hσ z₀
  have hle := pksLowerBoundFive_le_pksCriticalTime hp1 (integrable_pksGaussianInitial M hσ z₀)
    (memLp_pksGaussianInitial M hσ z₀) (pksGaussianInitial_ae_nonneg hMpos.le hσ z₀) hmass
  set qreal : ℝ := a⁻¹; have hqreal_gt1 : 1 < qreal := (one_lt_inv₀ ha_pos).mpr ha_lt
  set q : ℝ≥0∞ := ENNReal.ofReal qreal
  have hq1 : 1 < q := by
    simpa [q] using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hqreal_gt1)).mpr hqreal_gt1
  have hq_toReal : q.toReal = qreal := ENNReal.toReal_ofReal (zero_lt_one.trans hqreal_gt1).le
  have hq_conj : pksConjExp q = (1 - a)⁻¹ := by
    rw [pksConjExp_eq_div hq1 ENNReal.ofReal_lt_top.ne, hq_toReal]; dsimp only [qreal]
    have hane : a ≠ 0 := ha_pos.ne'
    have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha_lt).ne'
    field_simp
  have hlow := le_pksLowerBoundFive hq1 ((le_or_gt q p).elim id fun hlt ↦
      absurd (pksConjExp_strictAntiOn hp1 hq1 hlt) (not_lt_of_ge (hq_conj ▸ hp_conj)))
    (integrable_pksGaussianInitial M hσ z₀) (memLp_pksGaussianInitial M hσ z₀)
    (pksGaussianInitial_ae_nonneg hMpos.le hσ z₀) hmass
  have hnorm_pos : 0 < (eLpNorm n₀ q volume).toReal :=
    eLpNorm_toReal_pos_of_integral_pos (by linarith [integral_pksGaussianInitial M hσ z₀])
      hq1.le (memLp_pksGaussianInitial M hσ z₀)
  have hterm_eq : (4 * π)⁻¹ * (pksConjExp q *
        (pksThresholdMass (∫ x, n₀ x) / (eLpNorm n₀ q volume).toReal) ^ pksConjExp q) =
      σ * (2 * M / (M - 8 * π)) := by
    have hL_eq : pksThresholdMass M = a * M := by
      dsimp only [a]; rw [pksThresholdRatio_eq_div hMpos.ne', div_mul_cancel₀ _ hMpos.ne']
    have hpi : π ≠ 0 := pi_ne_zero; have hden1 : 3 * M - 8 * π ≠ 0 := by linarith [pi_pos]
    rw [integral_pksGaussianInitial M hσ z₀, hL_eq, mul_div_assoc,
      Real.mul_rpow ha_pos.le (div_nonneg hMpos.le hnorm_pos.le),
      ratio_div_eLpNorm_pksGaussianInitial_rpow hMpos hσ z₀ hq1 ENNReal.ofReal_lt_top,
      hq_toReal, hq_conj, show qreal ^ ((1 - a)⁻¹ - 1) = a ^ (1 - (1 - a)⁻¹) by
        dsimp only [qreal]
        rw [← Real.rpow_neg_one, ← Real.rpow_mul ha_pos.le, neg_one_mul, neg_sub],
      show (4 * π)⁻¹ * ((1 - a)⁻¹ * (a ^ (1 - a)⁻¹ * (a ^ (1 - (1 - a)⁻¹) * (4 * π * σ)))) =
        σ * ((a ^ (1 - a)⁻¹ * a ^ (1 - (1 - a)⁻¹)) * (1 - a)⁻¹) by field_simp,
      show a ^ (1 - a)⁻¹ * a ^ (1 - (1 - a)⁻¹) = a by
        rw [← Real.rpow_add ha_pos, add_sub_cancel, Real.rpow_one],
      show 1 - a = (M - 8 * π) / (3 * M - 8 * π) by
        dsimp only [a]; rw [pksThresholdRatio_def, one_sub_div hden1]; ring]
    dsimp only [a]; rw [pksThresholdRatio_def, inv_div, div_mul_div_cancel₀ hden1]
  rw [hterm_eq, ← htc_eq] at hlow; exact ⟨le_antisymm hle hlow, htc_eq⟩

/-- Special case `p = ⊤` of `pksLowerBoundFive_pksGaussianInitial_eq`. -/
theorem pksLowerBoundFive_pksGaussianInitial_top {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksLowerBoundFive (pksGaussianInitial M σ z₀) ⊤ =
        pksCriticalTime (pksGaussianInitial M σ z₀) ∧
      pksCriticalTime (pksGaussianInitial M σ z₀) = σ * (2 * M / (M - 8 * π)) :=
  pksLowerBoundFive_pksGaussianInitial_eq hM hσ z₀ ENNReal.one_lt_top (by
    rw [pksConjExp_top]
    exact (one_le_inv₀ (sub_pos.mpr (pksThresholdRatio_lt_one hM))).mpr
      (by linarith [pksThresholdRatio_pos hM]))

/-- Suboptimal $L^p$ lower bound `(a)` on `pksGaussianInitial M σ z₀`. -/
theorem pksGaussianInitial_lower_subopt_a {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (hcase : pksThresholdExponent ≤ p.toReal ∨
      M ≤ 8 * π / (3 - 2 * Real.exp (1 - 1 / p.toReal))) :
    σ * (Real.exp (-1) * p.toReal ^ (pksConjExp p - 1) /
        Real.log (1 + (M - 8 * π) / (2 * M))) ≤
      pksCriticalTime (pksGaussianInitial M σ z₀) := by
  have hMpos : 0 < M := by linarith [pi_pos]
  have hlow := pksCriticalTime_ge_lp_case_le hp1 (integrable_pksGaussianInitial M hσ z₀)
    (memLp_pksGaussianInitial M hσ z₀) (pksGaussianInitial_ae_nonneg hMpos.le hσ z₀)
    (by rwa [integral_pksGaussianInitial M hσ z₀]) (by
      by_cases hp_ge : pksThresholdExponent ≤ p.toReal
      · exact Or.inl (Or.inr hp_ge)
      · push Not at hp_ge; rw [integral_pksGaussianInitial M hσ z₀]
        exact Or.inr ⟨hp1, hptop, hp_ge, hcase.resolve_left (not_le.mpr hp_ge)⟩)
  rw [integral_pksGaussianInitial M hσ z₀,
    ratio_div_eLpNorm_pksGaussianInitial_rpow hMpos hσ z₀ hp1 hptop.lt_top] at hlow
  refine le_trans (le_of_eq ?_) hlow
  have hpi : π ≠ 0 := pi_ne_zero; have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [Real.exp_neg]; field_simp

/-- Suboptimal $L^\infty$ lower bound `(b)` on `pksGaussianInitial M σ z₀`. -/
theorem pksGaussianInitial_lower_subopt_b {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    σ * (Real.exp (-1) / Real.log (1 + (M - 8 * π) / (2 * M))) ≤
      pksCriticalTime (pksGaussianInitial M σ z₀) := by
  have hMpos : 0 < M := by linarith [pi_pos]
  have hlow := pksCriticalTime_ge_linfty (integrable_pksGaussianInitial M hσ z₀)
    (memLp_pksGaussianInitial M hσ z₀) (pksGaussianInitial_ae_nonneg hMpos.le hσ z₀)
    (by rwa [integral_pksGaussianInitial M hσ z₀])
  rw [integral_pksGaussianInitial M hσ z₀,
    eLpNormEssSup_pksGaussianInitial_eq hMpos.le hσ z₀] at hlow
  refine le_trans (le_of_eq ?_) hlow
  have hpi : π ≠ 0 := pi_ne_zero; have hMne : M ≠ 0 := hMpos.ne'
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; rw [Real.exp_neg]; field_simp

/-- Suboptimal $L^p$ lower bound `(c)` on `pksGaussianInitial M σ z₀`. -/
theorem pksGaussianInitial_lower_subopt_c {M σ : ℝ} {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (hp_lt : p.toReal < pksThresholdExponent) (hσ : 0 < σ) (z₀ : EuclideanSpace ℝ (Fin 2))
    (hM_gt : 8 * π / (3 - 2 * Real.exp (1 - 1 / p.toReal)) < M) :
    σ * (pksConjExp p * p.toReal ^ (pksConjExp p - 1) /
        (1 + (M - 8 * π) / (2 * M)) ^ pksConjExp p) ≤
      pksCriticalTime (pksGaussianInitial M σ z₀) := by
  have hp_gt1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hexp_lt : Real.exp (1 - 1 / p.toReal) < 3 / 2 := by
    have hinv_gt : Real.log (2 * Real.exp 1 / 3) < 1 / p.toReal := by
      rw [← inv_pksThresholdExponent, one_div]
      exact inv_strictAnti₀ (zero_lt_one.trans hp_gt1) hp_lt
    rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hinv_gt
    exact (Real.exp_lt_exp.mpr
      (by rw [Real.log_div (by norm_num) (by norm_num)]; linarith)).trans_eq
      (Real.exp_log (by norm_num))
  have hden_lt : 3 - 2 * Real.exp (1 - 1 / p.toReal) < 1 := by
    have h1 : 1 < Real.exp (1 - 1 / p.toReal) := by
      rw [Real.one_lt_exp_iff, sub_pos, div_lt_one (zero_lt_one.trans hp_gt1)]; exact hp_gt1
    linarith
  have hM : 8 * π < M := ((lt_div_iff₀ (by linarith)).mpr (by nlinarith [pi_pos])).trans hM_gt
  have hMpos : 0 < M := by linarith [pi_pos]
  have hp_mem := memLp_pksGaussianInitial M hσ z₀ (q := p)
  have hlow := pksCriticalTime_ge_lp_case_gt hp1 hptop hp_lt
    (integrable_pksGaussianInitial M hσ z₀) hp_mem
    (pksGaussianInitial_ae_nonneg hMpos.le hσ z₀)
    (by rwa [integral_pksGaussianInitial M hσ z₀])
  rw [integral_pksGaussianInitial M hσ z₀] at hlow
  have hnorm_pos : 0 < (eLpNorm (pksGaussianInitial M σ z₀) p volume).toReal :=
    eLpNorm_toReal_pos_of_integral_pos (by linarith [integral_pksGaussianInitial M hσ z₀])
      hp1.le hp_mem
  have hL_eq : pksThresholdMass M = M / (1 + (M - 8 * π) / (2 * M)) := by
    rw [← inv_pksThresholdRatio hM, pksThresholdRatio_eq_div hMpos.ne']
    have hL0 := (pksThresholdMass_pos hM).ne'; have hM0 := hMpos.ne'; field_simp
  rw [show pksThresholdMass M / (eLpNorm (pksGaussianInitial M σ z₀) p volume).toReal =
      (M / (eLpNorm (pksGaussianInitial M σ z₀) p volume).toReal) /
        (1 + (M - 8 * π) / (2 * M)) by rw [hL_eq, div_right_comm],
    Real.div_rpow (div_nonneg hMpos.le hnorm_pos.le) (by positivity),
    ratio_div_eLpNorm_pksGaussianInitial_rpow hMpos hσ z₀ hp1 hptop.lt_top] at hlow
  refine le_trans (le_of_eq ?_) hlow; have hpi : π ≠ 0 := pi_ne_zero; field_simp

private lemma tendsto_ratio_log_one_add_eight_pi :
    Tendsto (fun M : ℝ ↦ ((M - 8 * π) / (2 * M)) / Real.log (1 + (M - 8 * π) / (2 * M)))
      (𝓝[>] (8 * π)) (𝓝 1) := by
  have hu_tend : Tendsto (fun M : ℝ ↦ (M - 8 * π) / (2 * M)) (𝓝[>] (8 * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.mono self_mem_nhdsWithin fun _ hM ↦
      div_pos (sub_pos.mpr hM) (by linarith [pi_pos])⟩
    have hden : 2 * (8 * π) ≠ 0 := by positivity
    have hcont : ContinuousAt (fun M : ℝ ↦ (M - 8 * π) / (2 * M)) (8 * π) := by
      fun_prop (disch := exact hden)
    rw [show (0 : ℝ) = (8 * π - 8 * π) / (2 * (8 * π)) by simp]
    exact hcont.continuousWithinAt.tendsto
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[>] 0) (𝓝 1) := by
    have h0 := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero_right
    rw [inv_one] at h0; refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp only [Real.log_one, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hinv := (hslope.comp hu_tend).inv₀ one_ne_zero; rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (_ : 8 * π < M)
  simp only [Function.comp_apply, inv_div]

/-- Asymptotic equivalence: for `0 < σ` and `k ≠ 0`,
`(σ * k / ln (1 + (M - 8 * π) / (2 * M))) / (k * T^*_c(n₀)) → 1` as `M → 8π⁺`. -/
theorem tendsto_pksGaussianInitial_lower_subopt_ratio {σ k : ℝ} (hσ : 0 < σ) (hk : k ≠ 0)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun M : ℝ ↦ (σ * k / Real.log (1 + (M - 8 * π) / (2 * M))) /
        (k * pksCriticalTime (pksGaussianInitial M σ z₀))) (𝓝[>] (8 * π)) (𝓝 1) := by
  refine tendsto_ratio_log_one_add_eight_pi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  rw [pksCriticalTime_pksGaussianInitial_eq hM hσ z₀]
  have hMpos : 0 < M := by linarith [pi_pos]
  have hM8 : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'; have hσne : σ ≠ 0 := hσ.ne'
  field_simp

end LowerBounds

/-! ### 2. Disk Mass, Quantile, and Variance Upper Bounds on Gaussian Initial Data -/

section CorollariesComparison

/-- Exact centered disk mass `M_z₀(ρ) = M * (1 - exp (-ρ^2 / (4 * σ)))` for Gaussian data. -/
theorem pksDiskMass_pksGaussianInitial_center (M : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pksDiskMass (pksGaussianInitial M σ z₀) z₀ ρ = M * (1 - Real.exp (-ρ ^ 2 / (4 * σ))) := by
  have htrans := pksDiskMass_translate (pksGaussianInitial M σ z₀) 0 z₀ ρ
  rw [zero_add] at htrans; rw [← htrans, pksDiskMass_def]
  rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦
      show pksGaussianInitial M σ z₀ (x + z₀) = M * heatKernel σ x by
        rw [pksGaussianInitial_translate, pksGaussianInitial_def, sub_zero],
    integral_const_mul, integral_heatKernel_ball_two (by simp) hσ hρ]

/-- Exact centered radial CDF `g_z₀(ρ) = 1 - exp (-ρ^2 / (4 * σ))` for Gaussian initial data. -/
theorem pksRadialCdf_pksGaussianInitial_center {M σ : ℝ} (hM : M ≠ 0) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pksRadialCdf (pksGaussianInitial M σ z₀) z₀ ρ = 1 - Real.exp (-ρ ^ 2 / (4 * σ)) := by
  rw [pksRadialCdf_def, pksDiskMass_pksGaussianInitial_center M hσ z₀ hρ,
    integral_pksGaussianInitial M hσ z₀, mul_div_cancel_left₀ _ hM]

/-- Exact centered radial quantile `g_z₀^←(m) = √(-4 * σ * log (1 - m))` for Gaussian data. -/
theorem pksRadialQuantile_pksGaussianInitial_center {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    pksRadialQuantile (pksGaussianInitial M σ z₀) z₀ m =
      Real.sqrt (-4 * σ * Real.log (1 - m)) := by
  have hstrict : StrictMonoOn (pksRadialCdf (pksGaussianInitial M σ z₀) z₀) (Set.Ici 0) :=
    fun ρ₁ hρ₁ ρ₂ hρ₂ hlt ↦ by
      rw [pksRadialCdf_pksGaussianInitial_center hM.ne' hσ z₀ hρ₁,
        pksRadialCdf_pksGaussianInitial_center hM.ne' hσ z₀ hρ₂, sub_lt_sub_iff_left,
        Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith [Set.mem_Ici.mp hρ₁]) hlt)
        (by positivity)
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  have harg_pos : 0 < -4 * σ * Real.log (1 - m) :=
    mul_pos_of_neg_of_neg (by linarith) (Real.log_neg h1m_pos (by linarith))
  set ρ₀ : ℝ := Real.sqrt (-4 * σ * Real.log (1 - m))
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr harg_pos
  have hcdf_eq : pksRadialCdf (pksGaussianInitial M σ z₀) z₀ ρ₀ = m := by
    rw [pksRadialCdf_pksGaussianInitial_center hM.ne' hσ z₀ hρ₀_pos.le]
    have hσne : σ ≠ 0 := hσ.ne'
    rw [neg_div, ← neg_div, show -(ρ₀ ^ 2) / (4 * σ) = Real.log (1 - m) by
      rw [Real.sq_sqrt harg_pos.le]; field_simp, Real.exp_log h1m_pos]; ring
  rw [← hcdf_eq]
  exact pksRadialQuantile_pksRadialCdf_of_strictMonoOn
    (integrable_pksGaussianInitial M hσ z₀) (pksGaussianInitial_ae_nonneg hM.le hσ z₀)
    (by rwa [integral_pksGaussianInitial M hσ z₀]) hstrict hρ₀_pos

/-- Explicit `ε`-parameterized upper bound on `T^*_{c_2}(n₀)` for Gaussian initial data. -/
theorem pksUpperBoundTwo_pksGaussianInitial_le_eps {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 - pksThresholdRatio M) :
    (pksUpperBoundTwo (pksGaussianInitial M σ z₀)).toReal ≤
        σ * (Real.log (1 / ε) / Real.log ((1 - ε) / pksThresholdRatio M)) ∧
      pksUpperBoundTwo (pksGaussianInitial M σ z₀) ≤
        ENNReal.ofReal (σ * (Real.log (1 / ε) / Real.log ((1 - ε) / pksThresholdRatio M))) := by
  set n₀ := pksGaussianInitial M σ z₀; set a : ℝ := pksThresholdRatio M
  have hMpos : 0 < M := by linarith [pi_pos]
  have ha_pos : 0 < a := pksThresholdRatio_pos hM
  have hlog_eps : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div hε0).mpr (lt_trans hε1 (sub_lt_self 1 ha_pos)))
  have hlog_ratio : 0 < Real.log ((1 - ε) / a) :=
    Real.log_pos ((one_lt_div ha_pos).mpr (by linarith))
  set ρ : ℝ := Real.sqrt (4 * σ * Real.log (1 / ε))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ_sq : ρ ^ 2 = 4 * σ * Real.log (1 / ε) := Real.sq_sqrt (by positivity)
  have hmass_ball : pksDiskMass n₀ z₀ ρ = M * (1 - ε) := by
    have hσne : σ ≠ 0 := hσ.ne'
    rw [pksDiskMass_pksGaussianInitial_center M hσ z₀ hρ_pos.le,
      show -ρ ^ 2 / (4 * σ) = Real.log ε by
        rw [neg_div, hρ_sq, one_div, Real.log_inv]; field_simp, Real.exp_log hε0]
  have hL_eq : pksThresholdMass M = M * a := by
    dsimp only [a]; rw [pksThresholdRatio_eq_div hMpos.ne', mul_div_cancel₀ _ hMpos.ne']
  have hbound : pksUpperBoundTwo n₀ ≤
      ENNReal.ofReal (σ * (Real.log (1 / ε) / Real.log ((1 - ε) / a))) := by
    rw [pksUpperBoundTwo_eq_center_of_radiallyNonincreasingAt
        (integrable_pksGaussianInitial M hσ z₀) (by rwa [integral_pksGaussianInitial M hσ z₀])
        (isRadiallyNonincreasingAt_pksGaussianInitial hMpos.le hσ z₀), pksUpperBoundTwoPoint_def]
    refine (iInf_le _ ⟨ρ, hρ_pos⟩).trans ?_
    split_ifs with hcond
    · rw [integral_pksGaussianInitial M hσ z₀, hmass_ball, hL_eq,
        mul_div_mul_left _ _ hMpos.ne', hρ_sq, mul_assoc 4 σ,
        mul_div_mul_left _ _ (by norm_num), mul_div_assoc]
    · exact absurd (by rw [integral_pksGaussianInitial M hσ z₀, hmass_ball, hL_eq]; exact
        mul_lt_mul_of_pos_left (by linarith) hMpos) hcond
  exact ⟨ENNReal.toReal_le_of_le_ofReal (by positivity) hbound, hbound⟩

/-- Quantile `θ`-parameterized upper bound on `T^*_{c_2}(n₀)` for Gaussian initial data. -/
theorem pksUpperBoundTwo_pksGaussianInitial_le_theta {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (pksUpperBoundTwo (pksGaussianInitial M σ z₀)).toReal ≤
      σ / Real.log (1 + (M - 8 * π) / (2 * M)) *
        (-Real.log (1 - pksThresholdRatio M ^ θ) / (1 - θ)) := by
  set n₀ := pksGaussianInitial M σ z₀; set a : ℝ := pksThresholdRatio M
  have hMpos : 0 < M := by linarith [pi_pos]
  have hq := (pksUpperBoundTwo_eq_quantile_inf (integrable_pksGaussianInitial M hσ z₀)
    (pksGaussianInitial_ae_nonneg hMpos.le hσ z₀)
    (by rwa [integral_pksGaussianInitial M hσ z₀])).1
  rw [integral_pksGaussianInitial M hσ z₀] at hq
  have hm0 : 0 < a ^ θ := Real.rpow_pos_of_pos (pksThresholdRatio_pos hM) θ
  have hm1 : a ^ θ < 1 :=
    Real.rpow_lt_one (pksThresholdRatio_pos hM).le (pksThresholdRatio_lt_one hM) hθ0
  have hbdd : BddBelow ((fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      pksRadialQuantile n₀ p.1 (a ^ p.2) ^ 2 / (1 - p.2)) '' (Set.univ ×ˢ Set.Ioo 0 1)) :=
    ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hp.2.2.le)⟩
  rw [hq]
  calc (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹ * sInf _
      ≤ (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹ *
          (pksRadialQuantile n₀ z₀ (a ^ θ) ^ 2 / (1 - θ)) :=
        mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨(z₀, θ), ⟨Set.mem_univ _, hθ0, hθ1⟩, rfl⟩)
          (inv_nonneg.mpr (mul_nonneg (by norm_num) (log_inv_pksThresholdRatio_pos hM).le))
    _ = σ / Real.log (1 + (M - 8 * π) / (2 * M)) * (-Real.log (1 - a ^ θ) / (1 - θ)) := by
        rw [pksRadialQuantile_pksGaussianInitial_center hMpos hσ z₀ hm0 hm1, Real.sq_sqrt
          (mul_nonneg_of_nonpos_of_nonpos (by linarith)
            (Real.log_neg (sub_pos.mpr hm1) (by linarith)).le)]; ring

/-- **Non-compact support:** for `M ≠ 0` and `0 < σ`, `pksGaussianInitial M σ z₀` neither has
compact support nor vanishes a.e. outside any compact set `K ⊆ ℝ²`. -/
theorem not_compact_support_pksGaussianInitial {M σ : ℝ} (hM : M ≠ 0) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ¬ HasCompactSupport (pksGaussianInitial M σ z₀) ∧
      ¬ ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
          IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → pksGaussianInitial M σ z₀ x = 0 := by
  have hno_ae : ¬ ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → pksGaussianInitial M σ z₀ x = 0 := by
    rintro ⟨K, hK, hsupp⟩; obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    set w : EuclideanSpace ℝ (Fin 2) := (max R 0 + 2) • EuclideanSpace.single 0 (1 : ℝ)
    have hw_norm : ‖w‖ = max R 0 + 2 := by
      simp [w, norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by positivity : 0 ≤ max R 0 + 2)]
    have hball_null : volume (Metric.ball w 1) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hsupp); intro hmem
      refine (pksGaussianInitial_def M σ z₀ x ▸ mul_ne_zero hM (heatKernel_pos hσ _).ne')
        (hmem fun hxK ↦ ?_)
      have hxR : x ∈ Metric.ball 0 R := hR hxK
      rw [Metric.mem_ball, dist_zero_right] at hxR; rw [Metric.mem_ball, dist_eq_norm] at hx
      have htri : ‖w‖ ≤ ‖w - x‖ + ‖x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - x) x
      rw [norm_sub_rev] at htri; linarith [le_max_left R 0]
    exact (Metric.measure_ball_pos volume w zero_lt_one).ne' hball_null
  exact ⟨fun hcs ↦ hno_ae ⟨tsupport (pksGaussianInitial M σ z₀), hcs,
    ae_of_all _ fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx⟩, hno_ae⟩

private lemma pksQuantileSq_pksGaussianInitial_eq {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    pksQuantileSq (pksGaussianInitial M σ z₀) z₀ t = -4 * σ * Real.log (1 - t) := by
  rw [pksQuantileSq_def, pksRadialQuantile_pksGaussianInitial_center hM hσ z₀ ht0 ht1]
  exact Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos (by linarith)
    (Real.log_neg (sub_pos.mpr ht1) (by linarith)).le)

private lemma hasDerivAt_pksQuantileSq_pksGaussianInitial {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (pksQuantileSq (pksGaussianInitial M σ z₀) z₀) (4 * σ / (1 - t)) t := by
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
    simpa only [Pi.sub_def, zero_sub] using
      (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
  refine (((hsub.log (sub_pos.mpr ht1).ne').const_mul (-4 * σ)).congr_deriv
    (by ring)).congr_of_eventuallyEq
    (Eventually.mono (Ioo_mem_nhds ht0 ht1) fun _ hu ↦
      pksQuantileSq_pksGaussianInitial_eq hM hσ z₀ hu.1 hu.2)

/-- Explicit quantile criterion function `F` on `(0, ∞)`:
`pksQuantileF (pksQuantileSq (pksGaussianInitial M σ z₀) z₀) X =
X - (exp X - 1) * log (1 - exp (-X))`. -/
theorem pksQuantileF_pksGaussianInitial {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {X : ℝ} (hX : 0 < X) :
    pksQuantileF (pksQuantileSq (pksGaussianInitial M σ z₀) z₀) X =
      X - (Real.exp X - 1) * Real.log (1 - Real.exp (-X)) := by
  have ht0 : 0 < Real.exp (-X) := Real.exp_pos (-X)
  have ht1 : Real.exp (-X) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX)
  rw [pksQuantileF_def, pksQuantileSq_pksGaussianInitial_eq hM hσ z₀ ht0 ht1,
    (hasDerivAt_pksQuantileSq_pksGaussianInitial hM hσ z₀ ht0 ht1).deriv]
  have hσne : σ ≠ 0 := hσ.ne'
  rw [← show Real.exp X * (1 - Real.exp (-X)) = Real.exp X - 1 by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]]; field_simp; ring

private lemma strictMonoOn_gaussianQuantileF :
    StrictMonoOn (fun X : ℝ ↦ X - (Real.exp X - 1) * Real.log (1 - Real.exp (-X)))
      (Set.Ioi 0) := by
  have hdiff : ∀ X ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ u - (Real.exp u - 1) * Real.log (1 - Real.exp (-u)))
        (-Real.exp X * Real.log (1 - Real.exp (-X))) X := fun X hX ↦ by
    rw [Set.mem_Ioi] at hX
    have h1e_pos : 0 < 1 - Real.exp (-X) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX))
    refine ((hasDerivAt_id' X).fun_sub
      (((by simpa using (Real.hasDerivAt_exp X).fun_sub (hasDerivAt_const X (1 : ℝ)) :
          HasDerivAt (fun u : ℝ ↦ Real.exp u - 1) (Real.exp X) X).mul
        ((by simpa using (hasDerivAt_const X (1 : ℝ)).fun_sub (hasDerivAt_neg X).exp :
          HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-X)) X).log
          h1e_pos.ne')))).congr_deriv ?_
    have h1e_ne : 1 - Real.exp (-X) ≠ 0 := h1e_pos.ne'
    have hexp_mul : Real.exp X * Real.exp (-X) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show (Real.exp X - 1) * (Real.exp (-X) / (1 - Real.exp (-X))) = 1 by
      rw [mul_div_assoc', div_eq_iff h1e_ne, mul_sub, sub_mul, hexp_mul]; ring]
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun X hX ↦ (hdiff X hX).continuousAt.continuousWithinAt) fun X hX ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hX; rw [(hdiff X hX).deriv]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.exp_pos X))
    (Real.log_neg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX)))
      (by linarith [Real.exp_pos (-X)]))

/-- Strict monotonicity on `(0, ∞)` of
`pksQuantileF (pksQuantileSq (pksGaussianInitial M σ z₀) z₀)`. -/
theorem strictMonoOn_pksQuantileF_pksGaussianInitial {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    StrictMonoOn (pksQuantileF (pksQuantileSq (pksGaussianInitial M σ z₀) z₀)) (Set.Ioi 0) :=
  fun _ hX₁ _ hX₂ hlt ↦ by
    rw [pksQuantileF_pksGaussianInitial hM hσ z₀ hX₁,
      pksQuantileF_pksGaussianInitial hM hσ z₀ hX₂]
    exact strictMonoOn_gaussianQuantileF hX₁ hX₂ hlt

private lemma pksUpperBoundTwoPoint_origin_gaussian_eq {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ) :
    ∃ X₀ ∈ Set.Ioo (0 : ℝ) (Real.log (1 / pksThresholdRatio M)),
      pksQuantileF (pksQuantileSq (pksGaussianInitial M σ 0) 0) X₀ =
        Real.log (1 / pksThresholdRatio M) ∧
      (pksUpperBoundTwoPoint (pksGaussianInitial M σ 0) 0).toReal = σ / (Real.exp X₀ - 1) := by
  set a : ℝ := pksThresholdRatio M; set Y₀ : ℝ := Real.log (1 / a)
  have hMpos : 0 < M := by linarith [pi_pos]
  have ha_pos : 0 < a := pksThresholdRatio_pos hM
  have ha_lt : a < 1 := pksThresholdRatio_lt_one hM
  have hY₀_pos : 0 < Y₀ := by
    dsimp only [Y₀]; rw [one_div]; exact Real.log_pos (one_lt_inv_pksThresholdRatio hM)
  have hm_eq :
      pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), pksGaussianInitial M σ 0 x) = a :=
    congrArg pksThresholdRatio (integral_pksGaussianInitial M hσ 0)
  have hdiff : DifferentiableOn ℝ (pksQuantileSq (pksGaussianInitial M σ 0) 0) (Set.Ioo a 1) :=
    fun t ht ↦ (hasDerivAt_pksQuantileSq_pksGaussianInitial hMpos hσ 0
      (ha_pos.trans ht.1) ht.2).differentiableAt.differentiableWithinAt
  have hderiv_pos : ∀ t ∈ Set.Ioo a 1,
      0 < deriv (pksQuantileSq (pksGaussianInitial M σ 0) 0) t := fun t ht ↦ by
    rw [(hasDerivAt_pksQuantileSq_pksGaussianInitial hMpos hσ 0 (ha_pos.trans ht.1) ht.2).deriv]
    exact div_pos (by positivity) (sub_pos.mpr ht.2)
  have hF_strict : StrictMonoOn (pksQuantileF (pksQuantileSq (pksGaussianInitial M σ 0) 0))
      (Set.Ioo 0 Y₀) := fun _ h1 _ h2 hlt ↦
    strictMonoOn_pksQuantileF_pksGaussianInitial hMpos hσ 0 h1.1 h2.1 hlt
  have hF_cont_Ioi : ContinuousOn (pksQuantileF (pksQuantileSq (pksGaussianInitial M σ 0) 0))
      (Set.Ioi 0) :=
    (continuousOn_id.sub ((Real.continuous_exp.continuousOn.sub continuousOn_const).mul
      (Real.continuousOn_log.comp (continuousOn_const.sub
        (Real.continuous_exp.comp continuous_neg).continuousOn) fun X (hX : X ∈ Set.Ioi 0) ↦
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX))).ne'))).congr
      fun X (hX : X ∈ Set.Ioi 0) ↦ pksQuantileF_pksGaussianInitial hMpos hσ 0 hX
  have hratio_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, pksQuantileSq (pksGaussianInitial M σ 0) 0 t /
      deriv (pksQuantileSq (pksGaussianInitial M σ 0) 0) t = -(1 - t) * Real.log (1 - t) :=
    fun t ht ↦ by
      rw [pksQuantileSq_pksGaussianInitial_eq hMpos hσ 0 ht.1 ht.2,
        (hasDerivAt_pksQuantileSq_pksGaussianInitial hMpos hσ 0 ht.1 ht.2).deriv]
      have hσne : σ ≠ 0 := hσ.ne'; have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'; field_simp
  have hL1 : Tendsto (fun t : ℝ ↦ pksQuantileSq (pksGaussianInitial M σ 0) 0 t /
      deriv (pksQuantileSq (pksGaussianInitial M σ 0) 0) t) (𝓝[<] 1) (𝓝 0) := by
    have hcont1 : ContinuousAt (fun t : ℝ ↦ -((1 - t) * Real.log (1 - t))) 1 :=
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg.continuousAt
    have htend : Tendsto (fun t : ℝ ↦ -(1 - t) * Real.log (1 - t)) (𝓝[<] 1) (𝓝 0) := by
      simpa only [neg_mul, sub_self, neg_zero, Real.log_zero, mul_zero] using
        hcont1.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr'
      (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ (hratio_eq t ht).symm)
  set L2 : ℝ := -(1 - a) * Real.log (1 - a)
  have hL2_pos : 0 < L2 := mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr ha_lt))
    (Real.log_neg (sub_pos.mpr ha_lt) (by linarith))
  have hL2 : Tendsto (fun t : ℝ ↦ pksQuantileSq (pksGaussianInitial M σ 0) 0 t /
      deriv (pksQuantileSq (pksGaussianInitial M σ 0) 0) t) (𝓝[>] a) (𝓝 L2) := by
    have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha_lt).ne'
    have hcont_at : ContinuousAt (fun t : ℝ ↦ -(1 - t) * Real.log (1 - t)) a := by
      fun_prop (disch := exact h1a)
    exact (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono (Ioo_mem_nhdsGT ha_lt) fun t ht ↦
        (hratio_eq t ⟨ha_pos.trans ht.1, ht.2⟩).symm)
  have hs_inv := (pksUpperBoundTwoPoint_origin_eq_s_inv (integrable_pksGaussianInitial M hσ 0)
    (pksGaussianInitial_ae_nonneg hMpos.le hσ 0)
    (by rwa [integral_pksGaussianInitial M hσ 0])
    (by rwa [hm_eq]) (by rwa [hm_eq])
    (by rw [hm_eq]; exact hF_cont_Ioi.mono Set.Ioo_subset_Ioi_self) (by rwa [hm_eq]) hL1
    (by rwa [hm_eq]) (by rwa [hm_eq]) hL2_pos).1
  rw [hm_eq] at hs_inv
  have hF_0 : Tendsto (pksQuantileF (pksQuantileSq (pksGaussianInitial M σ 0) 0))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont0 : ContinuousAt
        (fun X : ℝ ↦ (1 - Real.exp (-X)) * Real.log (1 - Real.exp (-X))) 0 :=
      (Real.continuous_mul_log.comp
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).continuousAt
    have hexp1 : Tendsto (fun X : ℝ ↦ Real.exp X) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Real.exp_zero] using
        (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add
      (hexp1.mul (by simpa using hcont0.tendsto.mono_left nhdsWithin_le_nhds)).neg
    rw [mul_zero, neg_zero, add_zero] at hprod; refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with X hX
    rw [pksQuantileF_pksGaussianInitial hMpos hσ 0 hX, ← mul_assoc,
      show Real.exp X * (1 - Real.exp (-X)) = Real.exp X - 1 by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]]
    dsimp only [id_eq]; ring
  obtain ⟨X₁, hX₁, hFX₁⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hY₀_pos)).and
    (hF_0.eventually (Iio_mem_nhds hY₀_pos))).exists
  have hFY₀ : Y₀ < pksQuantileF (pksQuantileSq (pksGaussianInitial M σ 0) 0) Y₀ := by
    rw [pksQuantileF_pksGaussianInitial hMpos hσ 0 hY₀_pos]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr (Real.one_lt_exp_iff.mpr hY₀_pos))
      (Real.log_neg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hY₀_pos)))
        (by linarith [Real.exp_pos (-Y₀)]))]
  obtain ⟨X₀, hX₀, hFX₀⟩ := intermediate_value_Icc hX₁.2.le
    (hF_cont_Ioi.mono (fun _ hX ↦ hX₁.1.trans_le hX.1)) ⟨hFX₁.le, hFY₀.le⟩
  have hX₀_mem : X₀ ∈ Set.Ioo 0 Y₀ :=
    ⟨hX₁.1.trans_le hX₀.1, lt_of_le_of_ne hX₀.2 fun heq ↦ hFY₀.ne' (heq ▸ hFX₀)⟩
  have hS_eq := pksQuantileS_eq_deriv_form (Y := Y₀) ha_pos hF_strict (fun t ht ↦ by
      rw [pksQuantileSq_pksGaussianInitial_eq hMpos hσ 0 (ha_pos.trans ht.1) ht.2]
      exact mul_pos_of_neg_of_neg (by linarith)
        (Real.log_neg (sub_pos.mpr ht.2) (by linarith [ha_pos.trans ht.1])))
    hderiv_pos ⟨X₀, hX₀_mem, hFX₀⟩
  have ht1 : Real.exp (-X₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX₀_mem.1)
  have hderiv_X₀ :=
    (hasDerivAt_pksQuantileSq_pksGaussianInitial hMpos hσ 0 (Real.exp_pos _) ht1).deriv
  rw [pksQuantileFInv_eq_of_eq hF_strict hX₀_mem hFX₀, hderiv_X₀] at hS_eq
  have h1e : 1 - Real.exp (-X₀) ≠ 0 := (sub_pos.mpr ht1).ne'
  refine ⟨X₀, hX₀_mem, hFX₀, hs_inv.trans ?_⟩
  rw [hS_eq, show Real.exp X₀ - 1 = Real.exp X₀ * (1 - Real.exp (-X₀)) by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero],
      show Real.exp X₀ = (Real.exp (-X₀))⁻¹ by rw [Real.exp_neg, inv_inv]]; field_simp

/-- **Strict quantile gap `T^*_c(n₀) < T^*_{c_2}(n₀)`** via `pksUpperBoundTwoPoint_origin_eq_s_inv`
and spatial translation invariance. -/
theorem pksCriticalTime_lt_pksUpperBoundTwo_pksGaussianInitial {M σ : ℝ} (hM : 8 * π < M)
    (hσ : 0 < σ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksGaussianInitial M σ z₀) <
      (pksUpperBoundTwo (pksGaussianInitial M σ z₀)).toReal := by
  have hMpos : 0 < M := by linarith [pi_pos]
  obtain ⟨X₀, hX₀_mem, hFX₀, hc2_origin⟩ := pksUpperBoundTwoPoint_origin_gaussian_eq hM hσ
  set a : ℝ := pksThresholdRatio M; set Y₀ : ℝ := Real.log (1 / a)
  have ha_pos : 0 < a := pksThresholdRatio_pos hM
  have hX₀_lt_Y₀ : X₀ < Y₀ := by
    rw [← hFX₀, pksQuantileF_pksGaussianInitial hMpos hσ 0 hX₀_mem.1]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr (Real.one_lt_exp_iff.mpr hX₀_mem.1))
      (Real.log_neg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX₀_mem.1)))
        (by linarith [Real.exp_pos (-X₀)]))]
  have htc_eq_Y₀ : pksCriticalTime (pksGaussianInitial M σ z₀) = σ / (Real.exp Y₀ - 1) := by
    rw [pksCriticalTime_pksGaussianInitial_eq hM hσ z₀,
      show Real.exp Y₀ - 1 = (M - 8 * π) / (2 * M) by
        rw [show Real.exp Y₀ = a⁻¹ by
          dsimp only [Y₀]; rw [one_div, Real.exp_log (inv_pos.mpr ha_pos)]]
        dsimp only [a]; rw [inv_pksThresholdRatio hM]; ring]
    have hMpos' : M ≠ 0 := hMpos.ne'
    have hM8 : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'
    field_simp
  rw [← pksUpperBoundTwo_translate (pksGaussianInitial M σ z₀) z₀,
    show (fun x : EuclideanSpace ℝ (Fin 2) ↦ pksGaussianInitial M σ z₀ (x + z₀)) =
      pksGaussianInitial M σ 0 from funext fun x ↦ pksGaussianInitial_translate M σ z₀ x,
    pksUpperBoundTwo_eq_origin_of_radiallyNonincreasing (integrable_pksGaussianInitial M hσ 0)
      (by rwa [integral_pksGaussianInitial M hσ 0])
      (isRadiallyNonincreasingAt_pksGaussianInitial hMpos.le hσ 0),
    hc2_origin, htc_eq_Y₀]
  exact div_lt_div_of_pos_left hσ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hX₀_mem.1))
    (sub_lt_sub_right (Real.exp_lt_exp.mpr hX₀_lt_Y₀) 1)

/-- Exact formula `T^*_{c_4}(n₀) = σ / ln (1 + (M - 8 * π) / (2 * M))` for Gaussian initial
data. -/
theorem pksUpperBoundFour_pksGaussianInitial_eq {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundFour (pksGaussianInitial M σ z₀) =
      σ / Real.log (1 + (M - 8 * π) / (2 * M)) := by
  rw [pksUpperBoundFour_def, pksBetaVariance_two_pksGaussianInitial (by linarith [pi_pos]) hσ z₀,
    integral_pksGaussianInitial M hσ z₀]; ring

/-- Strict inequality `T^*_c(n₀) < T^*_{c_4}(n₀)` for `8 * π < M` and `0 < σ`. -/
theorem pksCriticalTime_lt_pksUpperBoundFour_pksGaussianInitial {M σ : ℝ} (hM : 8 * π < M)
    (hσ : 0 < σ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksGaussianInitial M σ z₀) <
      pksUpperBoundFour (pksGaussianInitial M σ z₀) := by
  rw [pksCriticalTime_pksGaussianInitial_eq hM hσ z₀,
    pksUpperBoundFour_pksGaussianInitial_eq hM hσ z₀]
  set y : ℝ := (M - 8 * π) / (2 * M)
  have hy_pos : 0 < y := div_pos (sub_pos.mpr hM) (by linarith [pi_pos])
  rw [show σ * (2 * M / (M - 8 * π)) = σ / y by
    dsimp only [y]; have hM0 : M ≠ 0 := by linarith [pi_pos]
    have hM8 : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'; field_simp]
  have hlog_lt :=
    Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + y) (by linarith : 1 + y ≠ 1)
  exact div_lt_div_of_pos_left hσ (log_inv_pksThresholdRatio_pos hM) (by linarith)

/-- **Variance comparison estimate for Gaussian initial data:** for `8 * π < M` and `0 < σ`,
`2 * ln (3 / 2) * T^*_{c_4}(n₀) ≤ T^*_c(n₀) ≤ T^*_{c_4}(n₀)` and `0.8109 < 2 * ln (3 / 2)`. -/
theorem pksGaussianInitial_c0_comparison {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    (2 * Real.log (3 / 2)) * pksUpperBoundFour (pksGaussianInitial M σ z₀) ≤
        pksCriticalTime (pksGaussianInitial M σ z₀) ∧
      pksCriticalTime (pksGaussianInitial M σ z₀) ≤
        pksUpperBoundFour (pksGaussianInitial M σ z₀) ∧
      0.8109 < 2 * Real.log (3 / 2) := by
  have hv_anti : AntitoneOn (fun y : ℝ ↦ Real.log (1 + y) / y) (Set.Ioc 0 (1 / 2)) := by
    have hdiff : ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) / t)
          ((y / (1 + y) - Real.log (1 + y)) / y ^ 2) y := fun y hy ↦ by
      have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + y)) y := by
        simpa [one_div] using ((hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id' y)).log
          (by linarith [hy.1] : 1 + y ≠ 0)
      refine (hd_log.div (hasDerivAt_id' y) hy.1.ne').congr_deriv ?_; field_simp
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2))
      (fun y hy ↦ (hdiff y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hdiff y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    have hyIoc := interior_subset hy; have h1y : 0 < 1 + y := by linarith [hyIoc.1]
    rw [(hdiff y hyIoc).deriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg y)
    have hlog_le := Real.log_le_sub_one_of_pos (inv_pos.mpr h1y); rw [Real.log_inv] at hlog_le
    linarith [show (1 + y)⁻¹ - 1 = -(y / (1 + y)) by
      have h1yne : 1 + y ≠ 0 := h1y.ne'; field_simp; ring]
  set y : ℝ := (M - 8 * π) / (2 * M)
  have hy_pos : 0 < y := div_pos (sub_pos.mpr hM) (by linarith [pi_pos])
  have hy_le : y ≤ 1 / 2 := by
    have hMpos : 0 < M := by linarith [pi_pos]
    dsimp only [y]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [pi_pos]
  have hle_v := hv_anti ⟨hy_pos, hy_le⟩ ⟨by norm_num, le_rfl⟩ hy_le; dsimp only at hle_v
  rw [show Real.log (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 2 * Real.log (3 / 2) by
    norm_num [div_eq_mul_inv]; ring] at hle_v
  have hmul_le : (2 * Real.log (3 / 2)) / Real.log (1 + y) ≤ 1 / y := by
    rw [div_le_div_iff₀ (log_inv_pksThresholdRatio_pos hM) hy_pos, one_mul]
    exact (le_div_iff₀ hy_pos).mp hle_v
  refine ⟨?_, (pksCriticalTime_lt_pksUpperBoundFour_pksGaussianInitial hM hσ z₀).le, by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]⟩
  rw [pksUpperBoundFour_pksGaussianInitial_eq hM hσ z₀,
    pksCriticalTime_pksGaussianInitial_eq hM hσ z₀,
    show σ * (2 * M / (M - 8 * π)) = σ * (1 / y) by
      dsimp only [y]; have hM0 : M ≠ 0 := by linarith [pi_pos]
      have hM8 : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'; field_simp,
    show (2 * Real.log (3 / 2)) * (σ / Real.log (1 + y)) =
      σ * ((2 * Real.log (3 / 2)) / Real.log (1 + y)) by ring]
  exact mul_le_mul_of_nonneg_left hmul_le hσ.le

/-- Asymptotic sharpness of `T^*_{c_4}` as `M → 8π⁺`:
`T^*_{c_4}(n₀) / T^*_c(n₀) → 1` for Gaussian initial data. -/
theorem tendsto_pksUpperBoundFour_div_pksCriticalTime_pksGaussianInitial {σ : ℝ} (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun M : ℝ ↦ pksUpperBoundFour (pksGaussianInitial M σ z₀) /
        pksCriticalTime (pksGaussianInitial M σ z₀)) (𝓝[>] (8 * π)) (𝓝 1) := by
  refine tendsto_ratio_log_one_add_eight_pi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  rw [pksUpperBoundFour_pksGaussianInitial_eq hM hσ z₀,
    pksCriticalTime_pksGaussianInitial_eq hM hσ z₀]
  have hMpos : 0 < M := by linarith [pi_pos]
  have hM8 : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'; have hσne : σ ≠ 0 := hσ.ne'
  field_simp

end CorollariesComparison

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section Witness

/-- **Joint intended-domain non-vacuity witness** at `M = 16 * π`, `σ = 1`, `z₀ = 0`. -/
theorem joint_nonvacuity_gaussian_witness :
    let n₀ : EuclideanSpace ℝ (Fin 2) → ℝ := pksGaussianInitial (16 * π) 1 0
    Integrable n₀ ∧ 0 ≤ᵐ[volume] n₀ ∧ 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * n₀ x) ∧
    ∃ (T_star : ℝ≥0∞) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMaximalTwoDPKSMildSolution n₀ T_star n ∧ T_star < ⊤ ∧
      T_star.toReal ≤ pksCriticalTime n₀ ∧ pksVirialBound n₀ < pksCriticalTime n₀ ∧
      pksCriticalTime n₀ < (pksUpperBoundTwo n₀).toReal ∧
      pksCriticalTime n₀ < pksUpperBoundFour n₀ := by
  intro n₀
  have hM : 8 * π < 16 * π := by linarith [pi_pos]
  have hint := integrable_pksGaussianInitial (16 * π) one_pos 0
  have hnn : 0 ≤ᵐ[volume] n₀ := pksGaussianInitial_ae_nonneg (by positivity) one_pos 0
  have hmass : 8 * π < ∫ x, n₀ x := by rwa [integral_pksGaussianInitial (16 * π) one_pos 0]
  obtain ⟨T_star, n, hmax, _⟩ := exists_maximalTwoDPKSMildSolution_dichotomy hint hnn
  exact ⟨hint, hnn, hmass, integrable_norm_sq_mul_pksGaussianInitial (16 * π) one_pos 0,
    T_star, n, hmax, pks_maximalExistenceTime_lt_top hmax.1 hmass,
    (maximalExistenceTime_le_pksCriticalTime hmax.1 hmass).1,
    pksVirialBound_lt_pksCriticalTime_pksGaussianInitial hM one_pos 0,
    pksCriticalTime_lt_pksUpperBoundTwo_pksGaussianInitial hM one_pos 0,
    pksCriticalTime_lt_pksUpperBoundFour_pksGaussianInitial hM one_pos 0⟩

end Witness

end Papers.arxiv_2306_07076

end
