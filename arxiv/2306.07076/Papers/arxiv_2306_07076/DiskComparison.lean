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

public import Papers.arxiv_2306_07076.DiskDatum
public import Papers.arxiv_2306_07076.LowerBounds
public import Papers.arxiv_2306_07076.QuantileCriteria
public import Papers.arxiv_2306_07076.VarianceBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniform Bounds, Alternative Verifications, and Critical-Mass Asymptotics for a Disk

Formalizes Proposition 4.1 (2)–(3) (`ball` (2)–(3), `\eqref{tcbound2bis}`, `\eqref{tcbound4}`,
`\eqref{tcbound5}`) and the three alternative upper-bound verifications (`corapplica1`
(2)–(3), `corapplica3` (1)) together with the $T^*_{c_3} / T^*_c \to 2$ asymptotic in
Section 4.2 of Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic
Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksDiskInitial_uniform_bounds`,
  `Papers.arxiv_2306_07076.pksDiskInitial_lp_ratio_eq`,
  `Papers.arxiv_2306_07076.pksDiskMass_pksDiskInitial_center`,
  `Papers.arxiv_2306_07076.pksRadialCdf_pksDiskInitial_center`,
  `Papers.arxiv_2306_07076.pksRadialQuantile_pksDiskInitial_center`,
  `Papers.arxiv_2306_07076.pksQuantileSq_pksDiskInitial_center`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo_pksDiskInitial_eq`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo_pksDiskInitial_eq_via_quantile`,
  `Papers.arxiv_2306_07076.circumradius_closedBall_eq`,
  `Papers.arxiv_2306_07076.pksMinEnclosingRadius_closedBall_eq`,
  `Papers.arxiv_2306_07076.pksUpperBoundThree_pksDiskInitial_eq`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundThree_pksDiskInitial`:
  uniform lower/upper bounds (`ball` (2)), $L^p$ scaling identity, exact disk CDF/quantile,
  and three verification routes via `T^*_{c_2}`, smooth quantile criteria, and `T^*_{c_3}`.
* `Papers.arxiv_2306_07076.tendsto_pksDiskAuxInv_pksThresholdRatio_eight_pi_right`,
  `Papers.arxiv_2306_07076.tendsto_pksCriticalTime_pksDiskInitial_eight_pi_sigma`,
  `Papers.arxiv_2306_07076.tendsto_pksCriticalTime_pksDiskInitial_eight_pi_radius`,
  `Papers.arxiv_2306_07076.tendsto_pksUpperBoundThree_div_pksCriticalTime_pksDiskInitial_sigma`,
  `Papers.arxiv_2306_07076.tendsto_pksUpperBoundThree_div_pksCriticalTime_pksDiskInitial_radius`:
  critical-mass $M \to 8\pi^+$ asymptotics (`ball` (3)) and $T^*_{c_3} / T^*_c \to 2$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 4.2 (`lines 3253–3278`, `3380–3578`, `ball` (2)–(3), `\eqref{tcbound2bis}`,
    `\eqref{tcbound4}`, `\eqref{tcbound5}`): uniform bounds, $L^p$ scaling, quantile/circumradius
    verifications, $M \to 8\pi^+$ asymptotics, and $T^*_{c_3} / T^*_c \to 2$.
  * Precision note on `line 3245` / `\eqref{tcbound2}`: `0.286 * R ^ 2` is a three-decimal
    rounding approximation (`\sim`, $1 / (4 f^{-1}(2/3)) \approx 0.28597 < 0.286$) rather than a
    strict lower bound; see `pksCriticalTime_pksDiskInitial_ge_two_thirds` in `DiskDatum.lean`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal NNReal

/-! ### 1. Uniform Bounds and Three Verification Routes -/

section PropositionBallTwo

/-- **Uniform lower and upper bounds for disk initial data:**
for `0 < σ`, `0 < R`, and `8 < σ * R ^ 2`, bounds `pksCriticalTime (pksDiskInitial σ R z₀)`
between `e⁻¹ R² / (4 ln(1 + (M - 8π)/(2M)))` and `R² / (4 ln(1 + (M - 8π)/(2M)))`. -/
theorem pksDiskInitial_uniform_bounds {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (-1) * R ^ 2 / (4 * Real.log (1 + (π * σ * R ^ 2 - 8 * π) /
        (2 * (π * σ * R ^ 2)))) ≤ pksCriticalTime (pksDiskInitial σ R z₀) ∧
      pksCriticalTime (pksDiskInitial σ R z₀) ≤
        R ^ 2 / (4 * Real.log (1 + (π * σ * R ^ 2 - 8 * π) / (2 * (π * σ * R ^ 2)))) := by
  obtain ⟨hn₀_int, hn₀_nn, hmass, hM_gt, hM_pi⟩ := disk_supercritical_setup hσ hR hM z₀
  refine ⟨?_, ?_⟩
  · have hlow := pksCriticalTime_ge_linfty hn₀_int (memLp_pksDiskInitial σ R z₀ ⊤) hn₀_nn hM_gt
    rw [hmass, eLpNormEssSup_pksDiskInitial_eq hσ.le hR z₀, ENNReal.toReal_ofReal hσ.le] at hlow
    refine le_trans (le_of_eq ?_) hlow
    have hpi := pi_ne_zero
    have hσne := hσ.ne'
    have hexp := (Real.exp_pos 1).ne'
    have hlog := (log_inv_pksThresholdRatio_pos hM_pi).ne'
    rw [Real.exp_neg]
    field_simp
  · rw [pksCriticalTime_pksDiskInitial_eq hσ hR hM z₀]
    have hlog_le : Real.log (1 + (π * σ * R ^ 2 - 8 * π) / (2 * (π * σ * R ^ 2))) ≤
        pksDiskAuxInv (pksThresholdRatio (π * σ * R ^ 2)) :=
      (inv_pksThresholdRatio hM_pi) ▸
        log_inv_le_pksDiskAuxInv (pksThresholdRatio_pos hM_pi) (pksThresholdRatio_lt_one hM_pi)
    exact div_le_div_of_nonneg_left (sq_nonneg R)
      (mul_pos (by norm_num) (log_inv_pksThresholdRatio_pos hM_pi)) (by linarith)

/-- Exact $L^p$ scaling identity `(M / ‖n₀‖_p)^{p'} = π R²`. -/
theorem pksDiskInitial_lp_ratio_eq {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    ((∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x) /
        (eLpNorm (pksDiskInitial σ R z₀) p volume).toReal) ^ pksConjExp p = π * R ^ 2 := by
  have hp0 := (zero_lt_one.trans hp1).ne'
  have hπR2 : 0 < π * R ^ 2 := by positivity
  rw [integral_pksDiskInitial σ hR.le z₀, eLpNorm_pksDiskInitial_eq hσ.le hR.le z₀ hp0 hptop,
    ENNReal.toReal_ofReal (by positivity),
    show π * σ * R ^ 2 / (σ * (π * R ^ 2) ^ (1 / p.toReal)) =
      (π * R ^ 2) ^ (1 - 1 / p.toReal) from by
        rw [Real.rpow_sub hπR2, Real.rpow_one]
        have hσne := hσ.ne'
        have hpow_ne := (Real.rpow_pos_of_pos hπR2 (1 / p.toReal)).ne'
        field_simp,
    ← Real.rpow_mul hπR2.le]
  have hinv := inv_add_inv_pksConjExp hp1 hptop
  have hp'_ne := (pksConjExp_pos hp1).ne'
  rw [show (1 - 1 / p.toReal) * pksConjExp p = 1 by
    rw [show 1 - 1 / p.toReal = 1 / pksConjExp p by linarith]; field_simp, Real.rpow_one]

/-- Exact center disk mass of `pksDiskInitial σ R z₀` for `0 ≤ R` and `0 ≤ ρ`. -/
theorem pksDiskMass_pksDiskInitial_center (σ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pksDiskMass (pksDiskInitial σ R z₀) z₀ ρ = π * σ * (min ρ R) ^ 2 := by
  rw [pksDiskMass_def, pksDiskInitial_eq_indicator, setIntegral_indicator measurableSet_ball,
    show Metric.ball z₀ ρ ∩ Metric.ball z₀ R = Metric.ball z₀ (min ρ R) from by
      ext x; simp [Metric.mem_ball, lt_min_iff], setIntegral_const, smul_eq_mul, measureReal_def,
    volume_ball_two_eq (le_min hρ hR), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Exact centered radial CDF of `pksDiskInitial σ R z₀`. -/
theorem pksRadialCdf_pksDiskInitial_center {σ R : ℝ} (hσ : σ ≠ 0) (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pksRadialCdf (pksDiskInitial σ R z₀) z₀ ρ = (min 1 (ρ / R)) ^ 2 := by
  rw [pksRadialCdf_def, pksDiskMass_pksDiskInitial_center σ hR.le z₀ hρ,
    integral_pksDiskInitial σ hR.le z₀]
  have hmin : min ρ R / R = min 1 (ρ / R) := by
    rcases le_or_gt ρ R with h | h
    · rw [min_eq_left h, min_eq_right ((div_le_one hR).mpr h)]
    · rw [min_eq_right h.le, div_self hR.ne', min_eq_left ((one_le_div hR).mpr h.le)]
  have hpi := pi_ne_zero
  have hRne := hR.ne'
  rw [← hmin]
  field_simp

/-- Exact centered radial quantile of `pksDiskInitial σ R z₀`. -/
theorem pksRadialQuantile_pksDiskInitial_center {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    pksRadialQuantile (pksDiskInitial σ R z₀) z₀ t = R * Real.sqrt t := by
  have hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x := by
    rw [integral_pksDiskInitial σ hR.le z₀]
    positivity
  set q := pksRadialQuantile (pksDiskInitial σ R z₀) z₀ t
  have hq_pos := pksRadialQuantile_pos (integrable_pksDiskInitial σ R z₀) hM z₀ ht0 ht1
  have hcdf := pksRadialCdf_pksRadialQuantile (integrable_pksDiskInitial σ R z₀) hM z₀ ht0 ht1
  rw [pksRadialCdf_pksDiskInitial_center hσ.ne' hR z₀ hq_pos.le] at hcdf
  have hqr : q / R < 1 := by
    by_contra hge
    push Not at hge
    rw [min_eq_left hge] at hcdf
    norm_num at hcdf
    linarith
  rw [min_eq_right hqr.le] at hcdf
  exact ((div_eq_iff hR.ne').mp ((Real.sqrt_sq (div_nonneg hq_pos.le hR.le)).symm.trans
    (by rw [hcdf]))).trans (mul_comm _ _)

/-- Exact squared radial quantile `pksQuantileSq (pksDiskInitial σ R z₀) z₀ t = R ^ 2 * t`. -/
theorem pksQuantileSq_pksDiskInitial_center {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    pksQuantileSq (pksDiskInitial σ R z₀) z₀ t = R ^ 2 * t := by
  rw [pksQuantileSq_def, pksRadialQuantile_pksDiskInitial_center hσ hR z₀ ht0 ht1,
    mul_pow, Real.sq_sqrt ht0.le]

/-- **First alternative verification** of `T^*_{c_2}` on disk initial data via radial
quantiles. -/
theorem pksUpperBoundTwo_pksDiskInitial_eq {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    (pksUpperBoundTwo (pksDiskInitial σ R z₀)).toReal =
        R ^ 2 / (4 * Real.log (1 + (π * σ * R ^ 2 - 8 * π) / (2 * (π * σ * R ^ 2)))) ∧
      pksUpperBoundTwo (pksDiskInitial σ R z₀) = ENNReal.ofReal
        (R ^ 2 / (4 * Real.log (1 + (π * σ * R ^ 2 - 8 * π) / (2 * (π * σ * R ^ 2))))) := by
  obtain ⟨hn₀_int, hn₀_nn, hmass, hM_gt, hM_pi⟩ := disk_supercritical_setup hσ hR hM z₀
  rw [pksUpperBoundTwo_eq_center_of_radiallyNonincreasingAt hn₀_int hM_gt
    (isRadiallyNonincreasingAt_pksDiskInitial hσ.le R z₀)]
  have hq := pksUpperBoundTwoPoint_eq_quantile_inf hn₀_int hn₀_nn hM_gt z₀
  set a := pksThresholdRatio (π * σ * R ^ 2)
  have ha0 := pksThresholdRatio_pos hM_pi
  have ha1 := pksThresholdRatio_lt_one hM_pi
  have ha_ge : Real.exp (-1) ≤ a := by
    linarith [two_thirds_lt_pksThresholdRatio hM_pi, Real.exp_neg_one_lt_half]
  set S_q : Set ℝ := (fun θ : ℝ ↦
    pksRadialQuantile (pksDiskInitial σ R z₀) z₀ (a ^ θ) ^ 2 / (1 - θ)) '' Set.Ioo 0 1
  have hS_eq : sInf S_q = R ^ 2 := by
    have hlow : ∀ y ∈ S_q, R ^ 2 ≤ y := by
      rintro _ ⟨θ, hθ, rfl⟩
      have hm0 : 0 < a ^ θ := Real.rpow_pos_of_pos ha0 θ
      dsimp only
      rw [pksRadialQuantile_pksDiskInitial_center hσ hR z₀ hm0 (Real.rpow_lt_one ha0.le ha1 hθ.1),
        mul_pow, Real.sq_sqrt hm0.le, le_div_iff₀ (sub_pos.mpr hθ.2)]
      have hlog_ge : -1 ≤ Real.log a :=
        (Real.log_exp (-1)) ▸ Real.log_le_log (Real.exp_pos _) ha_ge
      have hexp_ge : 1 - θ ≤ a ^ θ := calc
        1 - θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
        _ ≤ Real.exp (θ * Real.log a) := Real.exp_le_exp.mpr (by nlinarith [hθ.1])
        _ = a ^ θ := by rw [Real.rpow_def_of_pos ha0, mul_comm]
      exact mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg R)
    have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ha_pow : Tendsto (fun θ : ℝ ↦ a ^ θ) (𝓝[>] 0) (𝓝 1) := by
      rw [show (fun θ : ℝ ↦ a ^ θ) = fun θ ↦ Real.exp (Real.log a * θ) from
        funext fun θ ↦ Real.rpow_def_of_pos ha0 θ, ← Real.exp_zero]
      exact (Real.continuous_exp.tendsto 0).comp
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := Real.log a)).mul hid)
    have hlim : Tendsto (fun θ : ℝ ↦ R ^ 2 * a ^ θ / (1 - θ)) (𝓝[>] 0) (𝓝 (R ^ 2)) := by
      have hdiv := ((tendsto_const_nhds (x := R ^ 2)).mul ha_pow).div
        (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid) one_ne_zero
      rw [mul_one, div_one] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ hlow)
    obtain ⟨θ, hθ, hlt⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
      (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right (R ^ 2) hε)))).exists
    have hm0 : 0 < a ^ θ := Real.rpow_pos_of_pos ha0 θ
    refine (csInf_le ⟨R ^ 2, hlow⟩ ⟨θ, hθ, ?_⟩).trans hlt.le
    dsimp only
    rw [pksRadialQuantile_pksDiskInitial_center hσ hR z₀ hm0
      (Real.rpow_lt_one ha0.le ha1 hθ.1), mul_pow, Real.sq_sqrt hm0.le]
  have hS_q_def : (fun θ : ℝ ↦
      pksRadialQuantile (pksDiskInitial σ R z₀) z₀
        (pksThresholdRatio (π * σ * R ^ 2) ^ θ) ^ 2 / (1 - θ)) '' Set.Ioo 0 1 = S_q := rfl
  rw [hmass, hS_q_def, hS_eq] at hq
  simpa only [inv_mul_eq_div, mul_comm (R ^ 2)] using hq

/-- **Second alternative verification** of `T^*_{c_2}` on disk initial data via the smooth
quantile criterion. -/
theorem pksUpperBoundTwo_pksDiskInitial_eq_via_quantile {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    (pksUpperBoundTwoPoint (pksDiskInitial σ R z₀) z₀).toReal =
        R ^ 2 / (4 * Real.log (1 / pksThresholdRatio (π * σ * R ^ 2))) := by
  obtain ⟨hn₀_int, hn₀_nn, hmass, hM_gt, hM_pi⟩ := disk_supercritical_setup hσ hR hM z₀
  set a := pksThresholdRatio (π * σ * R ^ 2)
  have ha0 := pksThresholdRatio_pos hM_pi
  have ha1 := pksThresholdRatio_lt_one hM_pi
  let h := pksQuantileSq (pksDiskInitial σ R z₀) z₀
  have heq_Ioo : Set.EqOn h (fun t : ℝ ↦ R ^ 2 * t) (Set.Ioo a 1) := fun t ht ↦
    pksQuantileSq_pksDiskInitial_center hσ hR z₀ (ha0.trans ht.1) ht.2
  have hderiv_eq : ∀ t ∈ Set.Ioo a 1, deriv h t = R ^ 2 := fun t ht ↦ by
    rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) heq_Ioo).deriv_eq,
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (R ^ 2) :
        HasDerivAt (fun s : ℝ ↦ R ^ 2 * s) (R ^ 2) t).deriv]
  have hdiff : DifferentiableOn ℝ h (Set.Ioo a 1) := fun t ht ↦
    ((differentiableAt_id.const_mul (R ^ 2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) heq_Ioo)).differentiableWithinAt
  have hF_mono : MonotoneOn (pksQuantileF h) (Set.Ioo 0 (Real.log (1 / a))) := by
    have hF_eq : Set.EqOn (pksQuantileF h) (fun X : ℝ ↦ X + 1)
        (Set.Ioo 0 (Real.log (1 / a))) := fun X hX ↦ by
      have ha0' : 0 < a := ha0
      have ht_mem : Real.exp (-X) ∈ Set.Ioo a 1 := ⟨by
        rw [← Real.exp_log ha0', show Real.log a = -Real.log (1 / a) by
          rw [one_div, Real.log_inv, neg_neg]]
        exact Real.exp_lt_exp.mpr (neg_lt_neg hX.2),
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX.1)⟩
      rw [pksQuantileF_def, heq_Ioo ht_mem, hderiv_eq _ ht_mem]
      have hRne := hR.ne'
      have hexp : Real.exp X * Real.exp (-X) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc X + Real.exp X * (R ^ 2 * Real.exp (-X) / R ^ 2) = X + Real.exp X * Real.exp (-X) := by
            field_simp
        _ = X + 1 := by rw [hexp]
    intro X hX Y hY hXY
    rw [hF_eq hX, hF_eq hY]
    linarith
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hL1 : Tendsto (fun t : ℝ ↦ h t / deriv h t) (𝓝[<] 1) (𝓝 1) := by
    refine hid.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ha1] with t ht
    rw [heq_Ioo ht, hderiv_eq t ht]
    have hRne : R ≠ 0 := hR.ne'
    field_simp
  have hlog_le : Real.log (1 / a) ≤ 1 := by
    rw [one_div, ← Real.log_exp 1]
    exact (Real.log_lt_log (inv_pos.mpr ha0)
      ((inv_pksThresholdRatio_lt_three_halves hM_pi).trans
        (by linarith [Real.exp_one_gt_two]))).le
  obtain ⟨h1, hh1, hres, _⟩ := pksUpperBoundTwoPoint_eq_limit_one hn₀_int hn₀_nn hM_gt z₀
    (by simpa only [hmass] using hdiff)
    (by simpa only [hmass] using fun t ht ↦ by rw [hderiv_eq t ht]; exact sq_pos_of_pos hR)
    (by simpa only [hmass] using hF_mono) hL1 (by simpa only [hmass] using hlog_le)
  have hh_tend : Tendsto h (𝓝[<] 1) (𝓝 (R ^ 2)) := by
    have hlin : Tendsto (fun t : ℝ ↦ R ^ 2 * t) (𝓝[<] 1) (𝓝 (R ^ 2 * 1)) :=
      (tendsto_const_nhds (x := R ^ 2)).mul hid
    rw [mul_one] at hlin
    exact hlin.congr' (by filter_upwards [Ioo_mem_nhdsLT ha1] with t ht; exact (heq_Ioo ht).symm)
  rw [tendsto_nhds_unique hh1 hh_tend, hmass] at hres
  exact hres

/-- Exact circumradius of a closed disk. -/
theorem circumradius_closedBall_eq {R : ℝ} (hR : 0 ≤ R) (z₀ z : EuclideanSpace ℝ (Fin 2)) :
    Metric.circumradius (Metric.closedBall z₀ R) z = dist z z₀ + R := by
  have hbdd : Bornology.IsBounded (Metric.closedBall z₀ R) := Metric.isBounded_closedBall
  refine le_antisymm (Metric.circumradius_le ⟨z₀, Metric.mem_closedBall_self hR⟩ fun x hx ↦
    (dist_triangle z z₀ x).trans (by linarith [Metric.mem_closedBall.mp hx, dist_comm x z₀])) ?_
  by_cases hzz : z = z₀
  · subst hzz
    set w := z + R • EuclideanSpace.single 0 (1 : ℝ)
    have hw_dist : dist z w = R := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hR,
        show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 by
          simp [PiLp.norm_single], mul_one]
    have hle := Metric.dist_le_circumradius hbdd
      (by rw [Metric.mem_closedBall, dist_comm]; exact hw_dist.le : w ∈ Metric.closedBall z R) z
    linarith [dist_self z]
  · have hnorm_pos : 0 < ‖z₀ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzz))
    set w := z₀ + (R / ‖z₀ - z‖) • (z₀ - z)
    have hw_dist : dist z w = dist z z₀ + R := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm,
        show w - z = (1 + R / ‖z₀ - z‖) • (z₀ - z) by
          dsimp only [w]; rw [add_sub_assoc, add_smul, one_smul]; abel]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ R hnorm_pos.ne', norm_sub_rev]
    exact le_trans (le_of_eq hw_dist.symm) (Metric.dist_le_circumradius hbdd (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR hnorm_pos.le), div_mul_cancel₀ R hnorm_pos.ne']) z)

/-- Minimal enclosing radius of a closed disk. -/
theorem pksMinEnclosingRadius_closedBall_eq {R : ℝ} (hR : 0 ≤ R) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksMinEnclosingRadius (Metric.closedBall z₀ R) = R := by
  rw [pksMinEnclosingRadius_def]
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ Metric.circumradius_nonneg _ z⟩ ⟨z₀, ?_⟩)
    (le_csInf (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ hz ▸ ?_)
  · rw [circumradius_closedBall_eq hR z₀ z₀, dist_self, zero_add]
  · rw [circumradius_closedBall_eq hR z₀ z]
    linarith [dist_nonneg (x := z) (y := z₀)]

/-- Exact value of `pksUpperBoundThree` on the closed disk support of `pksDiskInitial σ R z₀`. -/
theorem pksUpperBoundThree_pksDiskInitial_eq (σ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ R)) (π * σ * R ^ 2) =
      R ^ 2 / (4 * Real.log (1 + (π * σ * R ^ 2 - 8 * π) / (2 * (π * σ * R ^ 2)))) := by
  rw [pksMinEnclosingRadius_closedBall_eq hR z₀, pksUpperBoundThree_def]

/-- **Third alternative verification via `T^*_{c_3}`**. -/
theorem pksCriticalTime_le_pksUpperBoundThree_pksDiskInitial {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksDiskInitial σ R z₀) ≤
      pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ R)) (π * σ * R ^ 2) := by
  have hmass := integral_pksDiskInitial σ hR.le z₀
  simpa only [hmass] using
    pksCriticalTime_le_pksUpperBoundThree (integrable_pksDiskInitial σ R z₀)
      (pksDiskInitial_ae_nonneg hσ.le R z₀) (by rw [hmass]; nlinarith [pi_pos])
      (isCompact_closedBall z₀ R) (ae_of_all _ fun x hx ↦
        pksDiskInitial_of_notMem fun hb ↦ hx (Metric.ball_subset_closedBall hb))

end PropositionBallTwo

/-! ### 2. Critical-Mass Asymptotics and Ratio Limit `T^*_{c_3} / T^*_c → 2` -/

section PropositionBallThree

/-- Critical-mass inverse-function asymptotics:
`f⁻¹(a(M)) / ((M - 8π) / (8π)) → 1` as `M → 8π⁺`. -/
theorem tendsto_pksDiskAuxInv_pksThresholdRatio_eight_pi_right :
    Tendsto (fun M : ℝ ↦ pksDiskAuxInv (pksThresholdRatio M) / ((M - 8 * π) / (8 * π)))
      (𝓝[>] (8 * π)) (𝓝 1) := by
  have ha_tend : Tendsto pksThresholdRatio (𝓝[>] (8 * π)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun _ hM ↦ pksThresholdRatio_lt_one hM⟩
    have h1 : pksThresholdRatio (8 * π) = 1 := by
      rw [pksThresholdRatio_def, show 2 * (8 * π) = 16 * π by ring,
        show 3 * (8 * π) - 8 * π = 16 * π by ring, div_self (by positivity)]
    have hcont : ContinuousAt pksThresholdRatio (8 * π) := by
      have hden : 3 * (8 * π) - 8 * π ≠ 0 := by linarith [pi_pos]
      rw [show pksThresholdRatio = fun M : ℝ ↦ 2 * M / (3 * M - 8 * π) from
        funext pksThresholdRatio_def]
      exact (continuousAt_const.mul continuousAt_id).div
        ((continuousAt_const.mul continuousAt_id).sub continuousAt_const) hden
    simpa only [h1] using hcont.continuousWithinAt.tendsto
  have hfront : Tendsto (fun M : ℝ ↦ 16 * π / (3 * M - 8 * π)) (𝓝[>] (8 * π)) (𝓝 1) := by
    have hcont : ContinuousAt (fun M : ℝ ↦ 16 * π / (3 * M - 8 * π)) (8 * π) := by
      fun_prop (disch := exact (by linarith [pi_pos] : 3 * (8 * π) - 8 * π ≠ 0))
    have hpi := pi_ne_zero
    simpa only [show 16 * π / (3 * (8 * π) - 8 * π) = 1 by field_simp; ring] using
      hcont.continuousWithinAt.tendsto
  have hprod := (tendsto_pksDiskAuxInv_div_two_mul_one_sub.comp ha_tend).mul hfront
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  have hden : 3 * M - 8 * π ≠ 0 := by linarith [pi_pos]
  have hpi := pi_ne_zero
  have hM8 := (sub_pos.mpr hM).ne'
  dsimp only [Function.comp_apply]
  rw [show 1 - pksThresholdRatio M = (M - 8 * π) / (3 * M - 8 * π) by
      rw [pksThresholdRatio_def, one_sub_div hden]; ring,
    div_mul_div_comm, show 2 * ((M - 8 * π) / (3 * M - 8 * π)) * (3 * M - 8 * π) =
      2 * (M - 8 * π) by rw [mul_assoc, div_mul_cancel₀ _ hden], div_div_eq_mul_div]
  field_simp
  ring

private lemma tendsto_disk_mass_sigma {R : ℝ} (hR : 0 < R) :
    Tendsto (fun σ : ℝ ↦ π * σ * R ^ 2) (𝓝[>] (8 / R ^ 2)) (𝓝[>] (8 * π)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have hcont : ContinuousAt (fun σ : ℝ ↦ π * σ * R ^ 2) (8 / R ^ 2) := by fun_prop
    have hRne := hR.ne'
    simpa only [show π * (8 / R ^ 2) * R ^ 2 = 8 * π by field_simp] using
      hcont.continuousWithinAt.tendsto,
    eventually_nhdsWithin_of_forall fun _ (hσ : 8 / R ^ 2 < _) ↦ by
      simpa only [Set.mem_Ioi, mul_comm π, mul_assoc] using
        mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hR)).mp hσ) pi_pos⟩

private lemma tendsto_disk_mass_radius {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun R : ℝ ↦ π * σ * R ^ 2) (𝓝[>] (Real.sqrt (8 / σ))) (𝓝[>] (8 * π)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have hcont : ContinuousAt (fun R : ℝ ↦ π * σ * R ^ 2) (Real.sqrt (8 / σ)) := by fun_prop
    have hσne := hσ.ne'
    simpa only [show π * σ * (Real.sqrt (8 / σ)) ^ 2 = 8 * π by
      rw [Real.sq_sqrt (by positivity)]; field_simp] using hcont.continuousWithinAt.tendsto,
    eventually_nhdsWithin_of_forall fun R (hR : Real.sqrt (8 / σ) < R) ↦ by
      simpa only [Set.mem_Ioi, mul_comm π, mul_assoc] using mul_lt_mul_of_pos_right
        ((div_lt_iff₀' hσ).mp (by
          have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (8 / σ)]) hR
          rwa [Real.sq_sqrt (by positivity)] at this)) pi_pos⟩

/-- **Critical-mass asymptotics for fixed radius** of the disk critical time as `M → 8π⁺`. -/
theorem tendsto_pksCriticalTime_pksDiskInitial_eight_pi_sigma {R : ℝ} (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun σ : ℝ ↦ pksCriticalTime (pksDiskInitial σ R z₀) / (2 * R ^ 2 / (σ * R ^ 2 - 8)))
      (𝓝[>] (8 / R ^ 2)) (𝓝 1) := by
  have hcomp := (tendsto_pksDiskAuxInv_pksThresholdRatio_eight_pi_right.comp
    (tendsto_disk_mass_sigma hR)).inv₀ one_ne_zero
  rw [inv_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 8 / R ^ 2 < σ)
  have hσR := (div_lt_iff₀ (sq_pos_of_pos hR)).mp hσ
  dsimp only [Function.comp_apply]
  rw [pksCriticalTime_pksDiskInitial_eq (lt_trans (by positivity) hσ) hR hσR z₀]
  have hpi := pi_ne_zero
  have hRne := hR.ne'
  have hdiff := (sub_pos.mpr hσR).ne'
  field_simp
  ring

/-- **Critical-mass asymptotics for fixed height** of the disk critical time as `M → 8π⁺`. -/
theorem tendsto_pksCriticalTime_pksDiskInitial_eight_pi_radius {σ : ℝ} (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun R : ℝ ↦ pksCriticalTime (pksDiskInitial σ R z₀) / (16 / (σ * (σ * R ^ 2 - 8))))
      (𝓝[>] (Real.sqrt (8 / σ))) (𝓝 1) := by
  have hratio : Tendsto (fun R : ℝ ↦ (π * σ * R ^ 2) / (8 * π))
      (𝓝[>] (Real.sqrt (8 / σ))) (𝓝 1) := by
    have hcont : ContinuousAt (fun R : ℝ ↦ (π * σ * R ^ 2) / (8 * π)) (Real.sqrt (8 / σ)) := by
      fun_prop
    have hpi := pi_ne_zero
    have hσne := hσ.ne'
    simpa only [show (π * σ * (Real.sqrt (8 / σ)) ^ 2) / (8 * π) = 1 by
      rw [Real.sq_sqrt (by positivity)]; field_simp] using hcont.continuousWithinAt.tendsto
  have hprod := hratio.mul ((tendsto_pksDiskAuxInv_pksThresholdRatio_eight_pi_right.comp
    (tendsto_disk_mass_radius hσ)).inv₀ one_ne_zero)
  rw [inv_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R (hR : Real.sqrt (8 / σ) < R)
  have hR_pos := (Real.sqrt_nonneg (8 / σ)).trans_lt hR
  have hσR : 8 < σ * R ^ 2 := (div_lt_iff₀' hσ).mp (by
    have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (8 / σ)]) hR
    rwa [Real.sq_sqrt (by positivity)] at this)
  dsimp only [Function.comp_apply]
  rw [pksCriticalTime_pksDiskInitial_eq hσ hR_pos hσR z₀]
  have hpi := pi_ne_zero
  have hσne := hσ.ne'
  have hdiff := (sub_pos.mpr hσR).ne'
  field_simp
  ring

private lemma tendsto_pksDiskAuxInv_div_log_eight_pi_right :
    Tendsto
      (fun M : ℝ ↦ pksDiskAuxInv (pksThresholdRatio M) / Real.log (1 + (M - 8 * π) / (2 * M)))
      (𝓝[>] (8 * π)) (𝓝 2) := by
  have hprod := tendsto_pksDiskAuxInv_pksThresholdRatio_eight_pi_right.mul
    tendsto_pksUpperBoundFour_eight_pi_ratio
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  have hM8 := (sub_pos.mpr hM).ne'
  have hpi := pi_ne_zero
  have hlog := (log_inv_pksThresholdRatio_pos hM).ne'
  field_simp
  ring

private lemma tendsto_c3_div_tc_of_mass {σ R : ℝ → ℝ} {l : Filter ℝ}
    (hσ : ∀ᶠ x in l, 0 < σ x) (hR : ∀ᶠ x in l, 0 < R x) (h8 : ∀ᶠ x in l, 8 < σ x * R x ^ 2)
    (z₀ : EuclideanSpace ℝ (Fin 2))
    (hmass : Tendsto (fun x ↦ π * σ x * R x ^ 2) l (𝓝[>] (8 * π))) :
    Tendsto (fun x ↦ pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ (R x)))
        (π * σ x * R x ^ 2) / pksCriticalTime (pksDiskInitial (σ x) (R x) z₀)) l (𝓝 2) := by
  refine (tendsto_pksDiskAuxInv_div_log_eight_pi_right.comp hmass).congr' ?_
  filter_upwards [hσ, hR, h8] with x hxσ hxR hx8
  dsimp only [Function.comp_apply]
  rw [pksUpperBoundThree_pksDiskInitial_eq (σ x) hxR.le z₀,
    pksCriticalTime_pksDiskInitial_eq hxσ hxR hx8 z₀]
  have hRne : R x ≠ 0 := hxR.ne'
  have hlog : Real.log (1 + (π * σ x * R x ^ 2 - 8 * π) / (2 * (π * σ x * R x ^ 2))) ≠ 0 :=
    (log_inv_pksThresholdRatio_pos (by nlinarith [pi_pos])).ne'
  field_simp

/-- **Ratio `T^*_{c_3} / T^*_c → 2` for fixed radius**. -/
theorem tendsto_pksUpperBoundThree_div_pksCriticalTime_pksDiskInitial_sigma {R : ℝ} (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun σ : ℝ ↦
        pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ R)) (π * σ * R ^ 2) /
          pksCriticalTime (pksDiskInitial σ R z₀)) (𝓝[>] (8 / R ^ 2)) (𝓝 2) :=
  tendsto_c3_div_tc_of_mass
    (eventually_nhdsWithin_of_forall fun _ (hσ : 8 / R ^ 2 < _) ↦ lt_trans (by positivity) hσ)
    (Filter.Eventually.of_forall fun _ ↦ hR)
    (eventually_nhdsWithin_of_forall fun _ (hσ : 8 / R ^ 2 < _) ↦
      (div_lt_iff₀ (sq_pos_of_pos hR)).mp hσ)
    z₀ (tendsto_disk_mass_sigma hR)

/-- **Ratio `T^*_{c_3} / T^*_c → 2` for fixed height**. -/
theorem tendsto_pksUpperBoundThree_div_pksCriticalTime_pksDiskInitial_radius {σ : ℝ} (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun R : ℝ ↦
        pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ R)) (π * σ * R ^ 2) /
          pksCriticalTime (pksDiskInitial σ R z₀)) (𝓝[>] (Real.sqrt (8 / σ))) (𝓝 2) :=
  tendsto_c3_div_tc_of_mass (Filter.Eventually.of_forall fun _ ↦ hσ)
    (eventually_nhdsWithin_of_forall fun _ (hR : Real.sqrt (8 / σ) < _) ↦
      (Real.sqrt_nonneg _).trans_lt hR)
    (eventually_nhdsWithin_of_forall fun R (hR : Real.sqrt (8 / σ) < R) ↦ (div_lt_iff₀' hσ).mp (by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (8 / σ)]) hR
      rwa [Real.sq_sqrt (by positivity)] at this))
    z₀ (tendsto_disk_mass_radius hσ)

end PropositionBallThree

end Papers.arxiv_2306_07076

end
