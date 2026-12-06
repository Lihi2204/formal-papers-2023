module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2311_04065.DeformedODE
public import Papers.arxiv_2311_04065.ExactSolutions
public import Papers.arxiv_2311_04065.Residue
public import Papers.arxiv_2311_04065.EnvelopesMajorantIterates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04065.EnvelopesMajorantBounds
import Papers.arxiv_2311_04065.EnvelopesMajorantParams
import Papers.arxiv_2311_04065.EnvelopesMajorantResidue
import Papers.arxiv_2311_04065.EnvelopesMajorantSlope
import Papers.arxiv_2311_04065.EnvelopesMajorantTwoThirds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Global Minorant and Partial Boundary-Layer Envelopes for Radiative Heat Conduction

Formalization of Section 5 of Halic (`arXiv:2311.04065`), building on the
partial upper envelope parameters, bounds, slope estimate, and residue estimate from
`Papers.arxiv_2311_04065.EnvelopesMajorant*` (Section 5.2; see `EnvelopesMinorant` for
Section 5.1), and proving:

* **Proposition 5.3 (`yHeat_le_yPartialPlus`)**: For `1 ≤ B` and `t ∈ (0, 2 / 3)`,
  `yPartialPlus B t` satisfies the deformed ODE on `(-∞, 1]` and bounds `yHeat B t⁻¹` from above
  whenever `yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]`.
* **Small-`B` breakdown witness (`prop_partialPlus_small_B_witness`)**: At `B = 1 / 2` and
  `t = 1 / 10`, `cZeroPlus (1 / 2) < 1 / 2` and `20 < residueFunc 10 (qZeroPlus (1 / 10))
  (cZeroPlus (1 / 2)) ε` across `[1 + (2 / 5) t³, 1 + (13 / 20) t³]`, explaining why `1 ≤ B`
  (explicitly noted in Section 7.1, MAPLE line 1429) is necessary in Section 5.2.

## Source correspondence

* `heat-arxiv.tex`, Section 5: Section 5.1, Section 5.2.1.

## Formalization Notes

* Section 5.2 omits the standing `1 ≤ B`
  hypothesis stated later in Section 7.1 (line 1429); see `prop_partialPlus_small_B_witness` and
  `README.md#formalization-notes` (which also records the Section 5.1 parameter domain gaps for
  Propositions 5.1 and 5.2).
-/

public section

namespace Papers.arxiv_2311_04065

open Filter MeasureTheory Set Topology

private lemma yHeat_le_yPartialPlus_half {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    (∀ x ≤ 1, HasDerivAt (yPartialPlus B t)
      (Real.sqrt 2 * deformedSlope (B / qTwoPlus B t) (cTwoPlus B t)
        (epsPlus B t) (yPartialPlus B t x)) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, yHeat B t⁻¹ x ∈ Icc (Real.sqrt t⁻¹) t⁻¹ →
      yHeat B t⁻¹ x ≤ yPartialPlus B t x) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have hT1 : 1 < t⁻¹ := by linarith only [hT]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  obtain ⟨hc0_lo, hc0_hi, _, _, _, _, _⟩ := partialPlus_firstIterate_bounds hB ht
  obtain ⟨hq2_ge, _, _, _, _, _, hc2_736, hc2_hi, _⟩ := partialPlus_param_bounds_half hB ht
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, by linarith only [ht1]⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  set q := qTwoPlus B t; set tB := B / q; set C := cTwoPlus B t; set ep := epsPlus B t
  have hq0_lo : 37 / 40 < qZeroPlus t := by rw [qZeroPlus_def]; linarith only [ht3_lt]
  have hq_pos : 0 < q := by linarith only [hq0_lo, hq2_ge, show (0 : ℝ) ≤ t ^ 4 by positivity]
  have htB : 0 < tB := div_pos hB0 hq_pos
  have hep_gt1 : 1 < ep := by
    dsimp [ep]; rw [epsPlus_def]; linarith only [hep_mem.1, ht3_pos]
  have hep_pos : 0 < ep := zero_lt_one.trans hep_gt1
  have hC_pos : 0 < C := lt_trans (by norm_num) hc2_736
  have hεC1 : ep * C < 1 := by
    calc ep * C < ep * ep⁻¹ := mul_lt_mul_of_pos_left hc2_hi hep_pos
      _ = 1 := mul_inv_cancel₀ hep_pos.ne'
  have hZ1 : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hT1 (by norm_num)
  have hεCT : ep * C < t⁻¹ ^ ((3 : ℝ) / 2) := hεC1.trans hZ1
  have hy_eq : yPartialPlus B t = yDeformed tB C ep t⁻¹ := by
    ext w; exact yPartialPlus_def B t w
  simp_rw [hy_eq]
  refine ⟨fun x hx ↦ hasDerivAt_yDeformed htB hep_pos hC_pos hεCT hx, ?_⟩
  set r := Real.sqrt t⁻¹
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_gt1 : 1 < r := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact hT1)
  have hrT : r ≤ t⁻¹ := by
    rw [Real.sqrt_le_left (zero_lt_one.trans hT1).le]; nlinarith only [hT1]
  set F := deformedSlope tB C ep
  set G : ℝ → ℝ := fun z ↦ B * Real.sqrt (heatPoly z + heatDelta B t⁻¹)
  have hF_cont : ContinuousOn F (Icc r t⁻¹) :=
    (continuousOn_deformedSlope tB C ep).mono fun z hz ↦
      Set.mem_Ioi.mpr (by linarith only [hz.1, hr_pos])
  have hG_cont : ContinuousOn G (Icc r t⁻¹) :=
    continuousOn_const.mul ((continuous_heatPoly.add continuous_const).sqrt.continuousOn)
  have hF_pos : ∀ z ∈ Icc r t⁻¹, 0 < F z := fun z hz ↦ deformedSlope_pos htB hep_pos hC_pos
    (hεC1.trans (Real.one_lt_rpow (by linarith only [hz.1, hr_gt1]) (by norm_num)))
  have hG_pos : ∀ z ∈ Icc r t⁻¹, 0 < G z := fun z hz ↦ mul_pos hB0 (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith only [hz.1, hr_gt1]))
      (heatDelta_pos hB0 hT1)))
  have hFG : ∀ z ∈ Icc r t⁻¹, F z ≤ G z := by
    refine le_of_sq_deriv_le hrT hF_cont hG_cont
      (fun z hz ↦ (hF_pos z hz).le) (fun z hz ↦ (hG_pos z hz).le) ?_
      (d := fun z ↦ 5 * B ^ 2 * (z ^ 4 - 1) - deformedAccel tB C ep z) ?_ ?_
    · exact partialPlus_slope_at_sqrt_le_half hB ht
    · intro z hz
      have hz_pos : 0 < z := by linarith only [hz.1, hr_pos]
      have hp_pos : 0 < heatPoly z + heatDelta B t⁻¹ :=
        add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith only [hz.1, hr_gt1]))
          (heatDelta_pos hB0 hT1)
      have hG2 : HasDerivAt (fun u ↦ G u ^ 2) (5 * B ^ 2 * (z ^ 4 - 1)) z := by
        have hev : (fun u ↦ G u ^ 2) =ᶠ[𝓝 z] fun u ↦ B ^ 2 * (heatPoly u + heatDelta B t⁻¹) := by
          filter_upwards [(continuous_heatPoly.add continuous_const).continuousAt.eventually
            (lt_mem_nhds hp_pos)] with u hu
          have hu' : 0 < heatPoly u + heatDelta B t⁻¹ := hu
          dsimp [G]; rw [mul_pow, Real.sq_sqrt hu'.le]
        refine (((hasDerivAt_heatPoly z).add_const _).const_mul (B ^ 2)).congr_of_eventuallyEq
          hev |>.congr_deriv (by ring)
      exact hG2.sub (hasDerivAt_deformedSlope_sq tB C ep hz_pos)
    · intro z hz
      have hz_pos : 0 < z := by linarith only [hz.1, hr_pos]
      rw [sub_nonneg]
      have hacc : deformedAccel tB C ep z - 5 * B ^ 2 * (z ^ 4 - 1) =
          (4 * B ^ 2 / (q ^ 2 * (1 + ep) ^ 2)) * residueFunc z q C ep := by
        rw [deformedAccel_sub_five_mul (B := B) (C := C) hz_pos hq_pos.ne'
          (by linarith only [hep_pos] : 1 + ep ≠ 0), residueFunc_def]
      have hfac : 0 ≤ 4 * B ^ 2 / (q ^ 2 * (1 + ep) ^ 2) := by positivity
      have hres_le : residueFunc z q C ep ≤ 0 :=
        residueFunc_partialPlus_nonpos_half hB ht (Ioo_subset_Icc_self hz)
      have hmul := mul_nonpos_of_nonneg_of_nonpos hfac hres_le
      linarith only [hacc, hmul]
  exact firstOrderIVP_backward_comparison_le hrT hF_cont hG_cont hF_pos hG_pos
    ((continuousOn_yDeformed htB hep_pos hC_pos hεCT).mono Icc_subset_Iic_self)
    (yHeat_isHeatBVP hB0 hT1).1
    ((strictMonoOn_yDeformed htB hep_pos hC_pos hεCT).monotoneOn.mono Icc_subset_Iic_self)
    (yHeat_strictMonoOn hB0 hT1).monotoneOn
    (yDeformed_at_one hep_pos hC_pos (zero_lt_one.trans hT1).le) (yHeat_one hB0 hT1)
    (fun x hx _ ↦ hasDerivAt_yDeformed htB hep_pos hC_pos hεCT hx.2.le)
    (fun x hx _ ↦ (yHeat_hasDerivAt hB0 hT1 hx).congr_deriv (by dsimp [G]; ring)) hFG

/-- **Proposition 5.3**: For `1 ≤ B` and `t ∈ (0, 2 / 3)`, `yPartialPlus B t` satisfies the
deformed ODE on `(-∞, 1]` and bounds `yHeat B t⁻¹` from above whenever
`yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]`. -/
theorem yHeat_le_yPartialPlus {B t : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (2 / 3)) :
    (∀ x ≤ 1, HasDerivAt (yPartialPlus B t)
      (Real.sqrt 2 * deformedSlope (B / qTwoPlus B t) (cTwoPlus B t)
        (epsPlus B t) (yPartialPlus B t x)) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, yHeat B t⁻¹ x ∈ Icc (Real.sqrt t⁻¹) t⁻¹ →
      yHeat B t⁻¹ x ≤ yPartialPlus B t x) := by
  rcases lt_or_ge t (1 / 2) with ht1 | ht_ge
  · exact yHeat_le_yPartialPlus_half hB ⟨ht.1, ht1⟩
  · exact yHeat_le_yPartialPlus_two_thirds hB ⟨ht_ge, ht.2⟩

/-- Witness at `B = 1 / 2` and `t = 1 / 10` demonstrating why `1 ≤ B` is required in Section 5.2
(as noted in Section 7.1, line 1429): `cZeroPlus (1 / 2) < 1 / 2` (outside `[24 / 25, 1]`), and
`20 < residueFunc (1 / 10)⁻¹ (qZeroPlus (1 / 10)) (cZeroPlus (1 / 2)) ε` across the Section 5.2
bracket `[1 + (2 / 5) * (1 / 10) ^ 3, 1 + (13 / 20) * (1 / 10) ^ 3]`. -/
theorem prop_partialPlus_small_B_witness :
    cZeroPlus (1 / 2) < 1 / 2 ∧
      ∀ ε ∈ Icc (1 + (2 / 5) * (1 / 10) ^ 3) (1 + (13 / 20) * (1 / 10) ^ 3),
        20 < residueFunc (1 / 10)⁻¹ (qZeroPlus (1 / 10)) (cZeroPlus (1 / 2)) ε := by
  have hc_lt : cZeroPlus (1 / 2) < 1 / 2 := by
    rw [cZeroPlus_def]
    set L : ℝ := (3 / 2) * Real.sqrt 2 * (1 / 2)
    have hL_gt1 : 1 < L := by
      have hsq : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
      dsimp [L]; nlinarith only [hsq]
    have h2x_lt : 2 * (L * (1 / 2)) < 17 / 16 := by
      have hsq : Real.sqrt 2 < 17 / 12 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      dsimp [L]; nlinarith only [hsq]
    have hexp_lt3 : Real.exp (2 * (L * (1 / 2))) < 3 := by
      have h1 : 1 - (17 / 320 : ℝ) ≤ Real.exp (-(17 / 320)) := by
        linarith only [Real.add_one_le_exp (-(17 / 320 : ℝ))]
      have h2 : Real.exp (17 / 320) ≤ 320 / 303 := by
        rw [show (17 / 320 : ℝ) = -(-(17 / 320)) by ring, Real.exp_neg]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 17 / 320) h1
        linarith only [hinv, show (1 - 17 / 320 : ℝ)⁻¹ = 320 / 303 by norm_num]
      have h3 : Real.exp (17 / 16) = Real.exp (17 / 320) ^ 20 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have h4 : Real.exp (17 / 16) ≤ (320 / 303 : ℝ) ^ 20 := by
        rw [h3]; exact pow_le_pow_left₀ (Real.exp_pos _).le h2 20
      have h5 : (320 / 303 : ℝ) ^ 20 < 3 := by norm_num
      exact (Real.exp_lt_exp.mpr h2x_lt).trans (lt_of_le_of_lt h4 h5)
    have htanh_lt : Real.tanh (L * (1 / 2)) < 1 / 2 := by
      have hexp : Real.exp (2 * (L * (1 / 2))) =
          (1 + Real.tanh (L * (1 / 2))) / (1 - Real.tanh (L * (1 / 2))) := by
        rw [Real.one_add_tanh, Real.one_sub_tanh,
          div_div_div_cancel_right₀ (Real.cosh_pos _).ne', ← Real.exp_sub]
        congr 1; ring
      rw [hexp, div_lt_iff₀ (sub_pos.mpr (Real.tanh_lt_one _))] at hexp_lt3
      linarith only [hexp_lt3]
    have hle : tanhFixedPt L ≤ 1 / 2 := by
      rw [← not_lt]; intro hlt
      have hlt' := lt_tanh_mul_of_lt_tanhFixedPt hL_gt1 (by norm_num) hlt
      linarith only [hlt', htanh_lt]
    have hne : tanhFixedPt L ≠ 1 / 2 := by
      intro heq
      have hfix := tanhFixedPt_eq_tanh L
      rw [heq] at hfix
      linarith only [hfix, htanh_lt]
    exact lt_of_le_of_ne hle hne
  refine ⟨hc_lt, fun ε hε ↦ ?_⟩
  set C := cZeroPlus (1 / 2)
  have hC0 : 0 ≤ C := by dsimp [C]; rw [cZeroPlus_def]; exact tanhFixedPt_nonneg _
  have hC_half : C < 1 / 2 := hc_lt
  have hC2 : C ^ 2 ≤ 1 / 4 := by nlinarith only [hC0, hC_half]
  have hC3 : 0 ≤ C ^ 3 := pow_nonneg hC0 3
  have hC4 : C ^ 4 ≤ 1 / 16 := by nlinarith only [hC0, hC2]
  have hT : (1 / 10 : ℝ)⁻¹ = 10 := by norm_num
  have hq : qZeroPlus (1 / 10) = 4997 / 5000 := by rw [qZeroPlus_def]; norm_num
  have hε_lo : 10004 / 10000 ≤ ε := by linarith only [hε.1]
  have hε_hi : ε ≤ 100065 / 100000 := by linarith only [hε.2]
  have h52 : (10 : ℝ) ^ ((5 : ℝ) / 2) ≤ 320 := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_two, ← Real.sqrt_eq_rpow]
    have hs10 : Real.sqrt 10 ≤ 16 / 5 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith only [hs10]
  have h52_nn : 0 ≤ (10 : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  have hm12_nn : 0 ≤ (10 : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  have hm2_eq : (10 : ℝ) ^ (-2 : ℝ) = 1 / 100 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg (by norm_num), Real.rpow_ofNat]; norm_num
  rw [hT, hq, residueFunc_def]
  have ht1 : 27 ≤ (1 - (4997 / 5000 : ℝ) ^ 2 * (1 + ε) ^ 2 / 4) * 5 * 10 ^ 4 := by
    nlinarith only [hε_lo, hε_hi]
  have ht2 : -(1 : ℝ) ≤ 7 * (1 - ε) * C * 10 ^ ((5 : ℝ) / 2) := by
    have h1me : -(7 / 10000 : ℝ) ≤ 1 - ε := by linarith only [hε_hi]
    have hprod : -(7 / 20000 : ℝ) ≤ (1 - ε) * C := by
      nlinarith only [h1me, hC0, hC_half, show 1 - ε ≤ 0 by linarith only [hε_lo]]
    nlinarith only [hprod, h52, h52_nn]
  have ht3 : -(101 / 10 : ℝ) ≤ -2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * 10 := by
    have hq_ub : 4 * ε - 1 - ε ^ 2 ≤ 201 / 100 := by nlinarith only [hε_lo, hε_hi]
    have hq_nn : 0 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε_lo, hε_hi]
    nlinarith only [hq_ub, hq_nn, hC2, hC0]
  have ht4 : 0 ≤ -ε * (1 - ε) * C ^ 3 * 10 ^ (-(1 : ℝ) / 2) := by
    have heq : -ε * (1 - ε) * C ^ 3 * (10 : ℝ) ^ (-(1 : ℝ) / 2) =
        ε * (ε - 1) * C ^ 3 * (10 : ℝ) ^ (-(1 : ℝ) / 2) := by ring
    rw [heq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hε_lo]) (by linarith only [hε_lo]))
      hC3) hm12_nn
  have ht5 : -(1 / 100 : ℝ) ≤ -ε ^ 2 * C ^ 4 * 10 ^ (-2 : ℝ) := by
    rw [hm2_eq]; nlinarith only [hε_lo, hε_hi, hC4, pow_nonneg hC0 4]
  have ht6 : (49 / 10 : ℝ) ≤ 5 * (4997 / 5000 : ℝ) ^ 2 * (1 + ε) ^ 2 / 4 := by
    nlinarith only [hε_lo, hε_hi]
  linarith only [ht1, ht2, ht3, ht4, ht5, ht6]

end Papers.arxiv_2311_04065
