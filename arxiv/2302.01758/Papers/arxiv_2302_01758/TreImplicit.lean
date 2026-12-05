module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01758.TreCurve

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Equations and Boundary Intersections of the Tennis Racket Effect Curve

This module formalizes Proposition 2, Lemma 2,
Remark 1, the oscillating orbit period $T_\phi(c)$ (Eq. (23)), and the second implicit equation
(Eqs. (24)–(26)) of Section 5 of G. J. Gutierrez Guillen, E. Aldo Arroyo,
P. Mardesic, and D. Sugny, *Signatures of physical constraints in rotating rigid bodies*
(`arXiv:2302.01758v1`).

## Main declarations

* `Papers.arxiv_2302_01758.firstImplicit_eq_incompleteEllipticF`,
  `Papers.arxiv_2302_01758.firstImplicit_mem_inTreCurve`,
  `Papers.arxiv_2302_01758.firstImplicit_strictAnti`,
  `Papers.arxiv_2302_01758.firstImplicit_injOn`,
  `Papers.arxiv_2302_01758.hasDerivAt_treDefect_firstImplicit`: Proposition 2 and Eq. (21).
* `Papers.arxiv_2302_01758.intersects_boundary_iff`,
  `Papers.arxiv_2302_01758.intersects_boundary_at_one_iff`: Lemma 2 and
  Remark 1.
* `Papers.arxiv_2302_01758.oscOrbitPeriod`,
  `Papers.arxiv_2302_01758.oscOrbitPeriod_eq_two_mul_incompleteEllipticF`,
  `Papers.arxiv_2302_01758.strictMonoOn_oscOrbitPeriod`: oscillating period $T_\phi(c)$
  (Eq. (23)).
* `Papers.arxiv_2302_01758.secondImplicitIntegral`,
  `Papers.arxiv_2302_01758.secondImplicitIntegral_eq_sub_of_le_pi_div_two`,
  `Papers.arxiv_2302_01758.secondImplicitIntegral_eq_add_of_pi_div_two_le`,
  `Papers.arxiv_2302_01758.secondImplicit_iff_inTreCurve_branchOne`: Eqs. (24)–(26).

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`), Section 5, lines 352–487, Proposition 2, Lemma 2,
  Remark 1, and Eqs. (18)–(26).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology

/-! ### Proposition 2: First implicit equation (Eqs. (18)–(21)) -/

/-- **Proposition 2 (Eqs. (18)–(20))**: For $(a, b) \in (0, \infty) \times (0, 1)$ and
$\varepsilon \in [0, \pi/2)$, the first implicit equation $2 I_{a,b}(c, \varepsilon) = 2\pi$ is
equivalent to $F_{a,b}(c, \sin^2\varepsilon) = 2\pi$. -/
theorem firstImplicit_eq_incompleteEllipticF {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hε : ε ∈ Ico 0 (π / 2)) :
    2 * halfTreIntegral a b c ε = 2 * π ↔ incompleteEllipticF a b c (sin ε ^ 2) = 2 * π := by
  rw [two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c hε.1 hε.2.le]

/-- Any point $(c, \varepsilon)$ satisfying the first implicit equation
$2 I_{a,b}(c, \varepsilon) = 2\pi$ with $\varepsilon \in [0, \pi/2)$ and
$-b\sin^2\varepsilon \le c < a$ belongs to $\mathcal{C}_{a,b}$. -/
theorem firstImplicit_mem_inTreCurve {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hε : ε ∈ Ico 0 (π / 2)) (hc_lo : -b * sin ε ^ 2 ≤ c) (hc_hi : c < a)
    (heq : 2 * halfTreIntegral a b c ε = 2 * π) :
    inTreCurve a b c ε := by
  by_cases hc : 0 ≤ c
  · exact (inTreCurve_of_nonneg hc).2 ⟨⟨hc, hc_hi⟩, hε, heq⟩
  · push Not at hc
    have hsin_lt1 : sin ε ^ 2 < 1 := by
      have h1 : sin ε ^ 2 < sin (π / 2) ^ 2 :=
        sin_sq_strictMonoOn_Icc ⟨hε.1, hε.2.le⟩ ⟨Real.pi_div_two_pos.le, le_rfl⟩ hε.2
      simpa using h1
    have hc_gt : -b < c := by nlinarith
    have hturn := oscTurningAngle_mem_Ioo hb0 hc_gt hc
    have hsin_le : sin (oscTurningAngle b c) ^ 2 ≤ sin ε ^ 2 := by
      rw [sin_sq_oscTurningAngle hb0 hc_gt hc, div_le_iff₀ hb0]
      linarith
    have hturn_le : oscTurningAngle b c ≤ ε := by
      by_contra hlt
      push Not at hlt
      have hlt_sq := sin_sq_strictMonoOn_Icc ⟨hε.1, hε.2.le⟩ ⟨hturn.1.le, hturn.2.le⟩ hlt
      linarith
    have hanti := strictAntiOn_halfTreIntegral_of_neg ha hb0 hb1 hc_gt hc
    have hle_T : 2 * halfTreIntegral a b c ε ≤ incompleteEllipticF a b c (-c / b) := by
      rw [← halfTreIntegral_oscTurningAngle ha hb0 hc_gt hc]
      have hm := hanti.antitoneOn ⟨le_rfl, hturn.2.le⟩ ⟨hturn_le, hε.2.le⟩ hturn_le
      linarith
    refine (inTreCurve_of_neg hc).2 ⟨⟨hc_gt, hc⟩, ⟨hturn_le, by linarith [hturn.1, hε.2]⟩,
      0, (treBranchCondition_zero a b c).2 (by linarith), ?_⟩
    rw [treTrajectoryTime_zero]
    exact heq

private lemma intervalIntegrable_algIntegrand_of_le {a b c u : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hu0 : 0 ≤ u) (hu1 : u < 1) (hcu : -b * u ≤ c) (hpos_or : 0 < c ∨ 0 < u) :
    IntervalIntegrable (algIntegrand a b c) volume u 1 := by
  rcases hpos_or with hc_pos | hu_pos
  · set m := (u + 1) / 2
    have hm_gt : u < m := by unfold m; linarith
    have hm_lt1 : m < 1 := by unfold m; linarith
    have hm_pos : 0 < m := hu0.trans_lt hm_gt
    have hlo : IntervalIntegrable (algIntegrand a b c) volume u m := by
      set C := 1 / √((1 - m) * a * c)
      have hC_pos : 0 < C := by
        have : 0 < 1 - m := sub_pos.2 hm_lt1
        positivity
      have hbase :=
        (intervalIntegral.intervalIntegrable_rpow' (a := u) (b := m)
          (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul C
      refine hbase.mono_fun' ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        have hfn : algIntegrand a b c = fun x ↦
            (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c + b * x)) :=
          funext fun x ↦ algIntegrand_def a b c x
        rw [hfn]
        fun_prop
      · refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
        dsimp only
        rw [uIoc_of_le hm_gt.le] at hx
        have hx0 : 0 < x := hu0.trans_lt hx.1
        have h1x : 0 < 1 - x := by linarith [hx.2, hm_lt1]
        have hnum_nn : 0 ≤ 1 - b * x := by nlinarith [hx.2, hm_lt1]
        have hnum_le : 1 - b * x ≤ 1 := by nlinarith
        rw [algIntegrand_def, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hden_pos : 0 < √(x * (1 - x) * (a + b * x) * (c + b * x)) := by positivity
        have hden_ge : √((1 - m) * a * c) * √x ≤
            √(x * (1 - x) * (a + b * x) * (c + b * x)) := by
          rw [← Real.sqrt_mul (by
            have : 0 < 1 - m := sub_pos.2 hm_lt1
            positivity)]
          refine Real.sqrt_le_sqrt ?_
          have h1 : 1 - m ≤ 1 - x := by linarith [hx.2]
          have h2 : a ≤ a + b * x := by nlinarith
          have h3 : c ≤ c + b * x := by nlinarith
          have h4 : 0 < 1 - m := sub_pos.2 hm_lt1
          calc (1 - m) * a * c * x
              = x * ((1 - m) * a * c) := by ring
            _ ≤ x * ((1 - x) * (a + b * x) * (c + b * x)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (mul_le_mul h1 h2 ha.le (by positivity)) h3 hc_pos.le (by positivity))
                  hx0.le
            _ = x * (1 - x) * (a + b * x) * (c + b * x) := by ring
        calc (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c + b * x))
            ≤ 1 / √(x * (1 - x) * (a + b * x) * (c + b * x)) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ ≤ 1 / (√((1 - m) * a * c) * √x) :=
              div_le_div_of_nonneg_left zero_le_one (by
                have : 0 < 1 - m := sub_pos.2 hm_lt1
                positivity) hden_ge
          _ = C * x ^ (-1 / 2 : ℝ) := by
              have hrpow : x ^ (-1 / 2 : ℝ) = (√x)⁻¹ := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le]
                norm_num
              unfold C
              rw [hrpow, div_mul_eq_div_div, div_eq_mul_inv]
    have hhi : IntervalIntegrable (algIntegrand a b c) volume m 1 := by
      set K := 1 / √((a / (1 + b)) * (c / b))
      have hK_pos : 0 < K := by positivity
      have hbase :=
        (intervalIntegrable_algIntegrand_diag (a := 1) (b := b)
          zero_lt_one hb0 hm_pos hm_lt1).const_mul K
      refine hbase.mono_fun' ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        have hfn : algIntegrand a b c = fun x ↦
            (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c + b * x)) :=
          funext fun x ↦ algIntegrand_def a b c x
        rw [hfn]
        fun_prop
      · refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
        dsimp only
        rw [uIoc_of_le hm_lt1.le] at hx
        have hx0 : 0 < x := hm_pos.trans hx.1
        have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx.2
        have hnum_nn : 0 ≤ 1 - b * x := by nlinarith [hx.2]
        rw [algIntegrand_def, algIntegrand_def, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hnum_nn (Real.sqrt_nonneg _))]
        by_cases hx1 : x = 1
        · subst hx1
          simp
        · have h1x_pos : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 hx1)
          have hden_pos : 0 < √(x * (1 - x) * (a + b * x) * (c + b * x)) := by positivity
          have hden_ge : √((a / (1 + b)) * (c / b)) *
              √(x * (1 - x) * (1 + b * x) * (-b * m + b * x)) ≤
              √(x * (1 - x) * (a + b * x) * (c + b * x)) := by
            rw [← Real.sqrt_mul (by positivity)]
            refine Real.sqrt_le_sqrt ?_
            have h1 : (a / (1 + b)) * (1 + b * x) ≤ a + b * x := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              have habx : a * b * x ≤ a * b := by
                simpa [mul_one] using mul_le_mul_of_nonneg_left hx.2 (mul_nonneg ha.le hb0.le)
              have hbx : 0 ≤ b * x := by positivity
              have hb2x : 0 ≤ b ^ 2 * x := by positivity
              linarith
            have h2_eq : (c / b) * (-b * m + b * x) = c * (x - m) := by
              have hb_ne : b ≠ 0 := hb0.ne'
              field_simp
              ring
            have h2 : (c / b) * (-b * m + b * x) ≤ c + b * x := by
              rw [h2_eq]
              nlinarith [hx.2]
            have h3 : 0 ≤ x * (1 - x) := by positivity
            have h4 : 0 ≤ (a / (1 + b)) * (1 + b * x) := by positivity
            have h5 : 0 ≤ (c / b) * (-b * m + b * x) := by
              rw [h2_eq]
              exact mul_nonneg hc_pos.le (sub_nonneg.2 hx.1.le)
            calc ((a / (1 + b)) * (c / b)) * (x * (1 - x) * (1 + b * x) * (-b * m + b * x))
                = (x * (1 - x)) *
                    (((a / (1 + b)) * (1 + b * x)) * ((c / b) * (-b * m + b * x))) := by
                  ring
              _ ≤ (x * (1 - x)) * ((a + b * x) * (c + b * x)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h5 (by positivity)) h3
              _ = x * (1 - x) * (a + b * x) * (c + b * x) := by ring
          have hxm : 0 < -b * m + b * x := by nlinarith [hx.1]
          calc (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c + b * x))
              ≤ (1 - b * x) /
                  (√((a / (1 + b)) * (c / b)) *
                    √(x * (1 - x) * (1 + b * x) * (-b * m + b * x))) :=
                div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
            _ = K * ((1 - b * x) / √(x * (1 - x) * (1 + b * x) * (-b * m + b * x))) := by
                unfold K
                ring
    exact hlo.trans hhi
  · refine (intervalIntegrable_algIntegrand_diag ha hb0 hu_pos hu1).mono_fun' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have hfn : algIntegrand a b c = fun x ↦
          (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c + b * x)) :=
        funext fun x ↦ algIntegrand_def a b c x
      rw [hfn]
      fun_prop
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
      dsimp only
      rw [uIoc_of_le hu1.le] at hx
      have hx0 : 0 < x := hu_pos.trans hx.1
      have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx.2
      have hnum_nn : 0 ≤ 1 - b * x := by nlinarith [hx.2]
      rw [algIntegrand_def, algIntegrand_def, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hnum_nn (Real.sqrt_nonneg _))]
      by_cases hx1 : x = 1
      · subst hx1
        simp
      · have h1x_pos : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 hx1)
        have hxu : 0 < -b * u + b * x := by nlinarith [hx.1]
        refine div_le_div_of_nonneg_left hnum_nn (by positivity) (Real.sqrt_le_sqrt ?_)
        have h1 : -b * u + b * x ≤ c + b * x := by linarith
        have h2 : 0 ≤ x * (1 - x) * (a + b * x) := by positivity
        exact mul_le_mul_of_nonneg_left h1 h2

/-- **Proposition 2 (strict anti-monotonicity)**: Along the first implicit branch
($\varepsilon \in [0, \pi/2)$, $-b\sin^2\varepsilon \le c < a$, $2 I_{a,b}(c, \varepsilon) = 2\pi$),
if $c_1 < c_2$ then $\varepsilon_2 < \varepsilon_1$. -/
theorem firstImplicit_strictAnti {a b c₁ ε₁ c₂ ε₂ : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hε₁ : ε₁ ∈ Ico 0 (π / 2)) (hε₂ : ε₂ ∈ Ico 0 (π / 2))
    (hc₁_lo : -b * sin ε₁ ^ 2 ≤ c₁) (hc₂_lo : -b * sin ε₂ ^ 2 ≤ c₂)
    (heq₁ : 2 * halfTreIntegral a b c₁ ε₁ = 2 * π)
    (heq₂ : 2 * halfTreIntegral a b c₂ ε₂ = 2 * π)
    (hlt : c₁ < c₂) :
    ε₂ < ε₁ := by
  by_contra hle
  push Not at hle
  set u₁ := sin ε₁ ^ 2
  set u₂ := sin ε₂ ^ 2
  have hu₁_nn : 0 ≤ u₁ := sq_nonneg _
  have hu₂_lt1 : u₂ < 1 := by
    have h1 : sin ε₂ ^ 2 < sin (π / 2) ^ 2 :=
      sin_sq_strictMonoOn_Icc ⟨hε₂.1, hε₂.2.le⟩ ⟨Real.pi_div_two_pos.le, le_rfl⟩ hε₂.2
    simpa [u₂] using h1
  have hu_le : u₁ ≤ u₂ :=
    sin_sq_strictMonoOn_Icc.monotoneOn ⟨hε₁.1, hε₁.2.le⟩ ⟨hε₂.1, hε₂.2.le⟩ hle
  have hf₁ : incompleteEllipticF a b c₁ u₁ = 2 * π :=
    (firstImplicit_eq_incompleteEllipticF ha hb0 hε₁).1 heq₁
  have hf₂ : incompleteEllipticF a b c₂ u₂ = 2 * π :=
    (firstImplicit_eq_incompleteEllipticF ha hb0 hε₂).1 heq₂
  have hpos_or1 : 0 < c₁ ∨ 0 < u₁ := by
    by_cases hu0 : 0 < u₁
    · exact Or.inr hu0
    · push Not at hu0
      have hu1_eq : u₁ = 0 := le_antisymm hu0 hu₁_nn
      have hc1_nn : 0 ≤ c₁ := by nlinarith
      rcases eq_or_lt_of_le hc1_nn with rfl | hc1_pos
      · exfalso
        have hsin0 : sin ε₁ = 0 := sq_eq_zero_iff.1 hu1_eq
        have hε1_zero : ε₁ = 0 := by
          by_contra hne
          have hpos := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hε₁.1 (Ne.symm hne))
            (by linarith [hε₁.2, Real.pi_pos])
          linarith
        subst hε1_zero
        have hmem0 : inTreCurve a b 0 0 :=
          firstImplicit_mem_inTreCurve ha hb0 hb1 hε₁ hc₁_lo ha heq₁
        have hsep := inTreCurve_zero_separatrixTreDefect ha hb0 hb1
        have hsep_mem := separatrixTreDefect_mem_Ioo ha hb0 hb1
        have heq_s := treCurve_unique_of_mem_Icc ha hb0 hb1 hmem0 hsep
        linarith [hsep_mem.1]
      · exact Or.inl hc1_pos
  have hpos_or2 : 0 < c₂ ∨ 0 < u₂ := by
    rcases hpos_or1 with hc1_pos | hu1_pos
    · exact Or.inl (hc1_pos.trans hlt)
    · exact Or.inr (hu1_pos.trans_le hu_le)
  have hint1 := intervalIntegrable_algIntegrand_of_le ha hb0 hb1 hu₁_nn (hu_le.trans_lt hu₂_lt1)
    hc₁_lo hpos_or1
  have hint2 := intervalIntegrable_algIntegrand_of_le ha hb0 hb1 (hu₁_nn.trans hu_le) hu₂_lt1
    hc₂_lo hpos_or2
  have hint1_sub : IntervalIntegrable (algIntegrand a b c₁) volume u₂ 1 :=
    hint1.mono_set (by
      rw [uIcc_of_le hu₂_lt1.le, uIcc_of_le (hu_le.trans_lt hu₂_lt1).le]
      exact Icc_subset_Icc_left hu_le)
  have hint1_low : IntervalIntegrable (algIntegrand a b c₁) volume u₁ u₂ :=
    hint1.mono_set (by
      rw [uIcc_of_le hu_le, uIcc_of_le (hu_le.trans_lt hu₂_lt1).le]
      exact Icc_subset_Icc_right hu₂_lt1.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1_low hint1_sub
  have hnn_low : 0 ≤ ∫ x in u₁..u₂, algIntegrand a b c₁ x := by
    refine intervalIntegral.integral_nonneg hu_le fun x hx ↦ ?_
    rw [algIntegrand_def]
    have hx0 : 0 ≤ x := hu₁_nn.trans hx.1
    have h1x : 0 ≤ 1 - x := by linarith [hx.2, hu₂_lt1]
    have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2, hu₂_lt1]
    have hcb : 0 ≤ c₁ + b * x := by nlinarith [hx.1]
    positivity
  obtain ⟨xm1, hxm1_lo, hxm1_hi⟩ := exists_between hu₂_lt1
  obtain ⟨xm2, hxm2_lo, hxm2_hi⟩ := exists_between hxm1_hi
  have hcont1 : ContinuousOn (algIntegrand a b c₁) (Icc xm1 xm2) := by
    have hfn : algIntegrand a b c₁ = fun x ↦
        (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c₁ + b * x)) :=
      funext fun x ↦ algIntegrand_def a b c₁ x
    rw [hfn]
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun x hx ↦ ?_
    have hx0 : 0 < x := ((hu₁_nn.trans hu_le).trans_lt hxm1_lo).trans_le hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2, hxm2_hi]
    have hcb : 0 < c₁ + b * x := by
      have : u₁ < x := hu_le.trans_lt (hxm1_lo.trans_le hx.1)
      nlinarith
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hcont2 : ContinuousOn (algIntegrand a b c₂) (Icc xm1 xm2) := by
    have hfn : algIntegrand a b c₂ = fun x ↦
        (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c₂ + b * x)) :=
      funext fun x ↦ algIntegrand_def a b c₂ x
    rw [hfn]
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun x hx ↦ ?_
    have hx0 : 0 < x := ((hu₁_nn.trans hu_le).trans_lt hxm1_lo).trans_le hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2, hxm2_hi]
    have hcb : 0 < c₂ + b * x := by
      have : u₂ < x := hxm1_lo.trans_le hx.1
      nlinarith
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hlt_mid : ∫ x in xm1..xm2, algIntegrand a b c₂ x <
      ∫ x in xm1..xm2, algIntegrand a b c₁ x := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hxm2_lo
      hcont2 hcont1 (fun x hx ↦ ?_) ⟨xm1, ⟨le_rfl, hxm2_lo.le⟩, ?_⟩
    · rw [algIntegrand_def, algIntegrand_def]
      have hx0 : 0 < x := ((hu₁_nn.trans hu_le).trans_lt hxm1_lo).trans_le hx.1.le
      have h1x : 0 < 1 - x := by linarith [hx.2, hxm2_hi]
      have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2, hxm2_hi]
      have hcb1 : 0 < c₁ + b * x := by
        have : u₁ < x := hu_le.trans_lt (hxm1_lo.trans_le hx.1.le)
        nlinarith
      have hden1 : 0 < √(x * (1 - x) * (a + b * x) * (c₁ + b * x)) := by positivity
      refine div_le_div_of_nonneg_left hnum hden1 (Real.sqrt_le_sqrt ?_)
      have h1 : x * (1 - x) * (a + b * x) * (c₁ + b * x) ≤
          x * (1 - x) * (a + b * x) * (c₂ + b * x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h1
    · rw [algIntegrand_def, algIntegrand_def]
      have hx0 : 0 < xm1 := (hu₁_nn.trans hu_le).trans_lt hxm1_lo
      have h1x : 0 < 1 - xm1 := by linarith [hxm1_hi]
      have hnum : 0 < 1 - b * xm1 := by nlinarith [hxm1_hi]
      have hcb1 : 0 < c₁ + b * xm1 := by
        have : u₁ < xm1 := hu_le.trans_lt hxm1_lo
        nlinarith
      have hden1 : 0 < √(xm1 * (1 - xm1) * (a + b * xm1) * (c₁ + b * xm1)) := by positivity
      refine div_lt_div_of_pos_left hnum hden1 (Real.sqrt_lt_sqrt (by positivity) ?_)
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hle_a : ∫ x in u₂..xm1, algIntegrand a b c₂ x ≤ ∫ x in u₂..xm1, algIntegrand a b c₁ x := by
    have hi2_a : IntegrableOn (algIntegrand a b c₂) (Ioc u₂ xm1) volume :=
      (hint2.mono_set (by
        rw [uIcc_of_le hxm1_lo.le, uIcc_of_le hu₂_lt1.le]
        exact Icc_subset_Icc_right hxm1_hi.le)).1
    have hi1_a : IntegrableOn (algIntegrand a b c₁) (Ioc u₂ xm1) volume :=
      (hint1_sub.mono_set (by
        rw [uIcc_of_le hxm1_lo.le, uIcc_of_le hu₂_lt1.le]
        exact Icc_subset_Icc_right hxm1_hi.le)).1
    rw [intervalIntegral.integral_of_le hxm1_lo.le, intervalIntegral.integral_of_le hxm1_lo.le]
    refine MeasureTheory.integral_mono_ae hi2_a hi1_a ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    rw [algIntegrand_def, algIntegrand_def]
    have hx0 : 0 < x := (hu₁_nn.trans hu_le).trans_lt hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2, hxm1_hi]
    have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2, hxm1_hi]
    have hcb1 : 0 < c₁ + b * x := by
      have : u₁ < x := hu_le.trans_lt hx.1
      nlinarith
    have hden1 : 0 < √(x * (1 - x) * (a + b * x) * (c₁ + b * x)) := by positivity
    refine div_le_div_of_nonneg_left hnum hden1 (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hle_b : ∫ x in xm2..1, algIntegrand a b c₂ x ≤ ∫ x in xm2..1, algIntegrand a b c₁ x := by
    refine intervalIntegral.integral_mono_on hxm2_hi.le
      (hint2.mono_set (by
        rw [uIcc_of_le hxm2_hi.le, uIcc_of_le hu₂_lt1.le]
        exact Icc_subset_Icc_left (hxm1_lo.le.trans hxm2_lo.le)))
      (hint1_sub.mono_set (by
        rw [uIcc_of_le hxm2_hi.le, uIcc_of_le hu₂_lt1.le]
        exact Icc_subset_Icc_left (hxm1_lo.le.trans hxm2_lo.le)))
      fun x hx ↦ ?_
    rw [algIntegrand_def, algIntegrand_def]
    by_cases hx1 : x = 1
    · subst hx1
      simp
    · have hx0 : 0 < x := ((hu₁_nn.trans hu_le).trans_lt hxm1_lo).trans_le (hxm2_lo.le.trans hx.1)
      have h1x : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 hx1)
      have hnum : 0 ≤ 1 - b * x := by nlinarith [hx.2]
      have hcb1 : 0 < c₁ + b * x := by
        have : u₁ < x := ((hu_le.trans_lt hxm1_lo).trans hxm2_lo).trans_le hx.1
        nlinarith
      have hden1 : 0 < √(x * (1 - x) * (a + b * x) * (c₁ + b * x)) := by positivity
      refine div_le_div_of_nonneg_left hnum hden1 (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsplit_a1 := intervalIntegral.integral_add_adjacent_intervals
    (hint1_sub.mono_set (by
      rw [uIcc_of_le hxm1_lo.le, uIcc_of_le hu₂_lt1.le]
      exact Icc_subset_Icc_right hxm1_hi.le))
    (hint1_sub.mono_set (by
      rw [uIcc_of_le hxm1_hi.le, uIcc_of_le hu₂_lt1.le]
      exact Icc_subset_Icc_left hxm1_lo.le))
  have hsplit_b1 := intervalIntegral.integral_add_adjacent_intervals
    (hint1_sub.mono_set (by
      rw [uIcc_of_le hxm2_lo.le, uIcc_of_le hu₂_lt1.le]
      exact Icc_subset_Icc hxm1_lo.le hxm2_hi.le))
    (hint1_sub.mono_set (by
      rw [uIcc_of_le hxm2_hi.le, uIcc_of_le hu₂_lt1.le]
      exact Icc_subset_Icc_left (hxm1_lo.le.trans hxm2_lo.le)))
  have hsplit_a2 := intervalIntegral.integral_add_adjacent_intervals
    (hint2.mono_set (by
      rw [uIcc_of_le hxm1_lo.le, uIcc_of_le hu₂_lt1.le]
      exact Icc_subset_Icc_right hxm1_hi.le))
    (hint2.mono_set (by
      rw [uIcc_of_le hxm1_hi.le, uIcc_of_le hu₂_lt1.le]
      exact Icc_subset_Icc_left hxm1_lo.le))
  have hsplit_b2 := intervalIntegral.integral_add_adjacent_intervals
    (hint2.mono_set (by
      rw [uIcc_of_le hxm2_lo.le, uIcc_of_le hu₂_lt1.le]
      exact Icc_subset_Icc hxm1_lo.le hxm2_hi.le))
    (hint2.mono_set (by
      rw [uIcc_of_le hxm2_hi.le, uIcc_of_le hu₂_lt1.le]
      exact Icc_subset_Icc_left (hxm1_lo.le.trans hxm2_lo.le)))
  rw [incompleteEllipticF_eq_integral_algIntegrand ha hb0] at hf₁ hf₂
  linarith

/-- **Proposition 2 (injectivity on the first implicit branch)**: If $(c_1, \varepsilon_1)$ and
$(c_2, \varepsilon_2)$ both lie on the first implicit branch with $\varepsilon_1 = \varepsilon_2$,
then $c_1 = c_2$. -/
theorem firstImplicit_injOn {a b c₁ ε₁ c₂ ε₂ : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hε₁ : ε₁ ∈ Ico 0 (π / 2)) (hε₂ : ε₂ ∈ Ico 0 (π / 2))
    (hc₁_lo : -b * sin ε₁ ^ 2 ≤ c₁) (hc₂_lo : -b * sin ε₂ ^ 2 ≤ c₂)
    (heq₁ : 2 * halfTreIntegral a b c₁ ε₁ = 2 * π)
    (heq₂ : 2 * halfTreIntegral a b c₂ ε₂ = 2 * π)
    (hε_eq : ε₁ = ε₂) :
    c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact absurd hε_eq.symm
      (firstImplicit_strictAnti ha hb0 hb1 hε₁ hε₂ hc₁_lo hc₂_lo heq₁ heq₂ hlt).ne
  · rfl
  · exact absurd hε_eq
      (firstImplicit_strictAnti ha hb0 hb1 hε₂ hε₁ hc₂_lo hc₁_lo heq₂ heq₁ hgt).ne

private lemma hasDerivAt_trigIntegrand_c {a b c ψ : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hcb : 0 < c + b * cos ψ ^ 2) :
    HasDerivAt (fun s ↦ trigIntegrand a b s ψ)
      (-((1 - b * cos ψ ^ 2) /
        (2 * √(a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2) ^ (3 / 2 : ℝ)))) c := by
  have hfn : (fun s ↦ trigIntegrand a b s ψ) = fun s ↦
      (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (s + b * cos ψ ^ 2)) :=
    funext fun s ↦ trigIntegrand_def a b s ψ
  rw [hfn]
  set A := a + b * cos ψ ^ 2
  set B := b * cos ψ ^ 2
  have hA : 0 < A := by positivity
  have hAB : 0 < A * (c + B) := mul_pos hA hcb
  have h1 : HasDerivAt (fun s ↦ A * (s + B)) (A * 1) c :=
    ((hasDerivAt_id c).add_const B).const_mul A
  have h2 : HasDerivAt (fun s ↦ √(A * (s + B))) ((A * 1) / (2 * √(A * (c + B)))) c :=
    h1.sqrt hAB.ne'
  have h3 : HasDerivAt (fun s ↦ (1 - B) / √(A * (s + B)))
      ((1 - B) * (-((A * 1) / (2 * √(A * (c + B)))) / √(A * (c + B)) ^ 2)) c := by
    simpa [div_eq_mul_inv] using (h2.inv (Real.sqrt_pos.2 hAB).ne').const_mul (1 - B)
  refine h3.congr_deriv ?_
  have hsq : √(A * (c + B)) ^ 2 = A * (c + B) := Real.sq_sqrt hAB.le
  have hsplit : √(A * (c + B)) = √A * √(c + B) := Real.sqrt_mul hA.le (c + B)
  have hrpow : (c + B) ^ (3 / 2 : ℝ) = (c + B) * √(c + B) := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hcb, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hsq, hsplit, hrpow]
  have hA0 : A ≠ 0 := hA.ne'
  have hsqA0 : √A ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have hsqB0 : √(c + B) ≠ 0 := (Real.sqrt_pos.2 hcb).ne'
  have hcb0 : c + B ≠ 0 := hcb.ne'
  field_simp

private lemma hasDerivAt_halfTreIntegral_eps {a b c ε ε_lo : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (_hb1 : b < 1) (_hεlo0 : 0 < ε_lo) (hεlo_lt : ε_lo < ε) (hε1 : ε < π / 2)
    (hcb_all : ∀ ψ ∈ Icc (0 : ℝ) (π / 2 - ε_lo), 0 < c + b * cos ψ ^ 2) :
    HasDerivAt (halfTreIntegral a b c) (-trigIntegrand a b c (π / 2 - ε)) ε := by
  have hfn_t : (fun ψ ↦ trigIntegrand a b c ψ) = fun ψ ↦
      (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
    funext fun ψ ↦ trigIntegrand_def a b c ψ
  have hcont_t : ContinuousOn (fun ψ ↦ trigIntegrand a b c ψ) (Icc 0 (π / 2 - ε_lo)) := by
    rw [hfn_t]
    refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun ψ hψ ↦ ?_
    have hab : 0 < a + b * cos ψ ^ 2 := by positivity
    have hcb : 0 < c + b * cos ψ ^ 2 := hcb_all ψ hψ
    exact (Real.sqrt_pos.2 (mul_pos hab hcb)).ne'
  have hL_mem : π / 2 - ε ∈ Ioo (0 : ℝ) (π / 2 - ε_lo) :=
    ⟨by linarith, by linarith⟩
  have hint_t : IntervalIntegrable (fun ψ ↦ trigIntegrand a b c ψ) volume 0 (π / 2 - ε) :=
    (hcont_t.mono (Icc_subset_Icc_right hL_mem.2.le)).intervalIntegrable_of_Icc hL_mem.1.le
  have hca : ContinuousAt (fun ψ ↦ trigIntegrand a b c ψ) (π / 2 - ε) :=
    hcont_t.continuousAt (Icc_mem_nhds hL_mem.1 hL_mem.2)
  have hmeas_t : Measurable (fun ψ ↦ trigIntegrand a b c ψ) := by
    rw [hfn_t]; fun_prop
  have hftc := intervalIntegral.integral_hasStrictDerivAt_right hint_t
    hmeas_t.stronglyMeasurable.stronglyMeasurableAtFilter hca
  have hsub_d : HasDerivAt (fun e : ℝ ↦ π / 2 - e) (-1) ε := by
    simpa using (hasDerivAt_id ε).const_sub (π / 2)
  have hcomp := hftc.hasDerivAt.comp ε hsub_d
  have hfn : halfTreIntegral a b c =
      (fun x ↦ ∫ ψ in (0 : ℝ)..x, trigIntegrand a b c ψ) ∘ fun e ↦ π / 2 - e :=
    funext fun e ↦ halfTreIntegral_def a b c e
  rw [hfn]
  simpa [mul_neg, mul_one] using hcomp

private lemma hasDerivAt_halfTreIntegral_c {a b c ε η rc : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hη : 0 < η) (hrc : 0 < rc) (hL_nn : 0 ≤ π / 2 - ε)
    (hcb_ball : ∀ s ∈ Metric.ball c rc, ∀ ψ ∈ Icc (0 : ℝ) (π / 2 - ε),
      η / 2 ≤ s + b * cos ψ ^ 2) :
    HasDerivAt (fun s ↦ halfTreIntegral a b s ε)
      (-(∫ ψ in (0 : ℝ)..(π / 2 - ε),
        (1 - b * cos ψ ^ 2) /
          (2 * √(a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2) ^ (3 / 2 : ℝ)))) c := by
  set M := 1 / (2 * √a * (η / 2) ^ (3 / 2 : ℝ))
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun s ψ ↦ trigIntegrand a b s ψ)
    (F' := fun s ψ ↦ -((1 - b * cos ψ ^ 2) /
      (2 * √(a + b * cos ψ ^ 2) * (s + b * cos ψ ^ 2) ^ (3 / 2 : ℝ))))
    (a := 0) (b := π / 2 - ε) (x₀ := c) (s := Metric.ball c rc) (bound := fun _ ↦ M)
    (Metric.ball_mem_nhds c hrc)
    (Filter.Eventually.of_forall fun s ↦ by
      refine Measurable.aestronglyMeasurable ?_
      have hfn : (fun ψ ↦ trigIntegrand a b s ψ) = fun ψ ↦
          (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (s + b * cos ψ ^ 2)) :=
        funext fun ψ ↦ trigIntegrand_def a b s ψ
      rw [hfn]
      fun_prop)
    (by
      have hcont_c : ContinuousOn (fun ψ ↦ trigIntegrand a b c ψ) (Icc 0 (π / 2 - ε)) := by
        have hfn : (fun ψ ↦ trigIntegrand a b c ψ) = fun ψ ↦
            (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
          funext fun ψ ↦ trigIntegrand_def a b c ψ
        rw [hfn]
        refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun ψ hψ ↦ ?_
        have hab : 0 < a + b * cos ψ ^ 2 := by positivity
        have hcb : 0 < c + b * cos ψ ^ 2 := by
          linarith [hcb_ball c (Metric.mem_ball_self hrc) ψ hψ]
        exact (Real.sqrt_pos.2 (mul_pos hab hcb)).ne'
      exact hcont_c.intervalIntegrable_of_Icc hL_nn)
    (by
      refine Measurable.aestronglyMeasurable ?_
      fun_prop)
    (by
      refine Filter.Eventually.of_forall fun ψ hψ s hs ↦ ?_
      rw [uIoc_of_le hL_nn] at hψ
      have hcb : η / 2 ≤ s + b * cos ψ ^ 2 := hcb_ball s hs ψ ⟨hψ.1.le, hψ.2⟩
      have hcb_pos : 0 < s + b * cos ψ ^ 2 := by linarith
      have hab_pos : 0 < a + b * cos ψ ^ 2 := by positivity
      have hnum_nn : 0 ≤ 1 - b * cos ψ ^ 2 := (one_sub_mul_cos_sq_pos hb0 hb1 ψ).le
      have hnum_le : 1 - b * cos ψ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos ψ)]
      have hden_pos : 0 < 2 * √(a + b * cos ψ ^ 2) * (s + b * cos ψ ^ 2) ^ (3 / 2 : ℝ) := by
        positivity
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
      have hden_ge : 2 * √a * (η / 2) ^ (3 / 2 : ℝ) ≤
          2 * √(a + b * cos ψ ^ 2) * (s + b * cos ψ ^ 2) ^ (3 / 2 : ℝ) := by
        have hsq_le : √a ≤ √(a + b * cos ψ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [mul_nonneg hb0.le (sq_nonneg (cos ψ))])
        have hrpow_le : (η / 2) ^ (3 / 2 : ℝ) ≤ (s + b * cos ψ ^ 2) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hcb (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq_le zero_le_two) hrpow_le
          (by positivity) (by positivity)
      calc (1 - b * cos ψ ^ 2) /
            (2 * √(a + b * cos ψ ^ 2) * (s + b * cos ψ ^ 2) ^ (3 / 2 : ℝ))
          ≤ 1 / (2 * √(a + b * cos ψ ^ 2) * (s + b * cos ψ ^ 2) ^ (3 / 2 : ℝ)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ ≤ M := div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge)
    intervalIntegrable_const
    (by
      refine Filter.Eventually.of_forall fun ψ hψ s hs ↦ ?_
      rw [uIoc_of_le hL_nn] at hψ
      have hcb : 0 < s + b * cos ψ ^ 2 := by
        linarith [hcb_ball s hs ψ ⟨hψ.1.le, hψ.2⟩]
      exact hasDerivAt_trigIntegrand_c ha hb0 hcb)
  have hfn : (fun s ↦ halfTreIntegral a b s ε) =
      fun s ↦ ∫ ψ in (0 : ℝ)..(π / 2 - ε), trigIntegrand a b s ψ :=
    funext fun s ↦ halfTreIntegral_def a b s ε
  rw [hfn]
  rw [intervalIntegral.integral_neg] at hd
  exact hd.2

private lemma exists_nhds_treDefect_firstImplicit {a b c₁ ε₁ δc δε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hδc_pos : 0 < δc) (hδc_lt_a : c₁ + δc < a) (hδε_pos : 0 < δε)
    (hδε_lt_lo : δε < ε₁) (hδε_lt_hi : ε₁ + δε < π / 2)
    (himp : 2 * halfTreIntegral a b c₁ ε₁ = 2 * π)
    (hcb_unif : ∀ c ∈ Icc (c₁ - δc) (c₁ + δc), ∀ ε ∈ Icc (ε₁ - δε) (ε₁ + δε),
      ∀ ψ ∈ Icc (0 : ℝ) (π / 2 - ε), 0 < c + b * cos ψ ^ 2)
    (hderiv_eps : ∀ c ∈ Icc (c₁ - δc) (c₁ + δc), ∀ ε ∈ Ioo (ε₁ - δε) (ε₁ + δε),
      HasDerivAt (halfTreIntegral a b c) (-trigIntegrand a b c (π / 2 - ε)) ε)
    (hcont_c_F : ∀ ε ∈ Icc (ε₁ - δε) (ε₁ + δε),
      ContinuousOn (fun s ↦ halfTreIntegral a b s ε) (Ioo (c₁ - δc) (c₁ + δc))) :
    (∀ r > 0, ∀ᶠ c in 𝓝 c₁,
      treDefect a b c ∈ Ioo (ε₁ - r) (ε₁ + r) ∧
        2 * halfTreIntegral a b c (treDefect a b c) = 2 * π) ∧
      ContinuousAt (treDefect a b) c₁ := by
  have hanti_eps_F : ∀ c ∈ Icc (c₁ - δc) (c₁ + δc),
      StrictAntiOn (halfTreIntegral a b c) (Ioo (ε₁ - δε) (ε₁ + δε)) := by
    intro c hc
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun ε hε ↦ (hderiv_eps c hc ε hε).continuousAt.continuousWithinAt) fun ε hε ↦ ?_
    simp only [interior_Ioo] at hε
    rw [(hderiv_eps c hc ε hε).deriv, neg_lt_zero, trigIntegrand_def]
    have hnum : 0 < 1 - b * cos (π / 2 - ε) ^ 2 :=
      one_sub_mul_cos_sq_pos hb0 hb1 (π / 2 - ε)
    have hab : 0 < a + b * cos (π / 2 - ε) ^ 2 := by positivity
    have hcb : 0 < c + b * cos (π / 2 - ε) ^ 2 :=
      hcb_unif c hc ε ⟨hε.1.le, hε.2.le⟩ (π / 2 - ε)
        ⟨by linarith [hε.2, hδε_lt_hi], le_rfl⟩
    positivity
  have hloc_tre : ∀ r > 0, ∀ᶠ c in 𝓝 c₁,
      treDefect a b c ∈ Ioo (ε₁ - r) (ε₁ + r) ∧
        2 * halfTreIntegral a b c (treDefect a b c) = 2 * π := by
    intro r hr
    set r' := min r (δε / 2)
    have hr' : 0 < r' := by positivity
    have hr'_lt : r' < δε := (min_le_right _ _).trans_lt (by linarith)
    set εlo := ε₁ - r'
    set εhi := ε₁ + r'
    have hεlo_mem : εlo ∈ Ioo (ε₁ - δε) (ε₁ + δε) := ⟨by linarith, by linarith⟩
    have hεhi_mem : εhi ∈ Ioo (ε₁ - δε) (ε₁ + δε) := ⟨by linarith, by linarith⟩
    have hc1_icc : c₁ ∈ Icc (c₁ - δc) (c₁ + δc) := ⟨by linarith, by linarith⟩
    have hc1_ioo : c₁ ∈ Ioo (c₁ - δc) (c₁ + δc) := ⟨by linarith, by linarith⟩
    have hε1_mem : ε₁ ∈ Ioo (ε₁ - δε) (ε₁ + δε) := ⟨by linarith, by linarith⟩
    have hlt_lo : π < halfTreIntegral a b c₁ εlo := by
      have h := hanti_eps_F c₁ hc1_icc hεlo_mem hε1_mem (by unfold εlo; linarith)
      linarith
    have hgt_hi : halfTreIntegral a b c₁ εhi < π := by
      have h := hanti_eps_F c₁ hc1_icc hε1_mem hεhi_mem (by unfold εhi; linarith)
      linarith
    have hev_lo := ((hcont_c_F εlo ⟨hεlo_mem.1.le, hεlo_mem.2.le⟩).continuousAt
      (Ioo_mem_nhds hc1_ioo.1 hc1_ioo.2)).eventually (eventually_gt_nhds hlt_lo)
    have hev_hi := ((hcont_c_F εhi ⟨hεhi_mem.1.le, hεhi_mem.2.le⟩).continuousAt
      (Ioo_mem_nhds hc1_ioo.1 hc1_ioo.2)).eventually (eventually_lt_nhds hgt_hi)
    have hev_c := Ioo_mem_nhds hc1_ioo.1 hc1_ioo.2
    filter_upwards [hev_lo, hev_hi, hev_c] with c hclo hchi hc
    have hcont_slice : ContinuousOn (halfTreIntegral a b c) (Icc εlo εhi) :=
      ContinuousOn.mono
        (fun ε hε ↦ (hderiv_eps c ⟨hc.1.le, hc.2.le⟩ ε hε).continuousAt.continuousWithinAt)
        (Icc_subset_Ioo hεlo_mem.1 hεhi_mem.2)
    obtain ⟨ε, hε_icc, hε_eq⟩ := intermediate_value_Icc' (by unfold εlo εhi; linarith) hcont_slice
      ⟨hchi.le, hclo.le⟩
    have hε_ioo : ε ∈ Ioo εlo εhi := by
      refine ⟨lt_of_le_of_ne hε_icc.1 ?_, lt_of_le_of_ne hε_icc.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    have hε_bounds : ε ∈ Ico 0 (π / 2) := by
      refine ⟨?_, ?_⟩
      · have : ε₁ - δε < ε := by unfold εlo at hε_ioo; linarith [hε_ioo.1]
        linarith [hδε_lt_lo]
      · have : ε < ε₁ + δε := by unfold εhi at hε_ioo; linarith [hε_ioo.2]
        linarith [hδε_lt_hi]
    have hcb_ε : -b * sin ε ^ 2 ≤ c := by
      have h := hcb_unif c ⟨hc.1.le, hc.2.le⟩ ε
        ⟨by unfold εlo at hε_icc; linarith [hε_icc.1], by unfold εhi at hε_icc; linarith [hε_icc.2]⟩
        (π / 2 - ε) ⟨by linarith [hε_bounds.2], le_rfl⟩
      rw [cos_pi_div_two_sub] at h
      linarith
    have hmem_tre : inTreCurve a b c ε :=
      firstImplicit_mem_inTreCurve ha hb0 hb1 hε_bounds hcb_ε (hc.2.trans hδc_lt_a) (by linarith)
    have hdef_eq : treDefect a b c = ε :=
      ((inTreCurve_iff_eq_treDefect ha hb0 hb1 ⟨ε, hmem_tre⟩).1 hmem_tre).symm
    rw [hdef_eq]
    refine ⟨⟨?_, ?_⟩, by linarith⟩
    · have := min_le_left r (δε / 2)
      unfold εlo at hε_ioo; linarith [hε_ioo.1]
    · have := min_le_left r (δε / 2)
      unfold εhi at hε_ioo; linarith [hε_ioo.2]
  have hcb_c1 : -b * sin ε₁ ^ 2 ≤ c₁ := by
    have h := hcb_unif c₁ ⟨by linarith, by linarith⟩ ε₁ ⟨by linarith, by linarith⟩
      (π / 2 - ε₁) ⟨by linarith, le_rfl⟩
    rw [cos_pi_div_two_sub] at h
    linarith
  have hmem_c1 : inTreCurve a b c₁ ε₁ :=
    firstImplicit_mem_inTreCurve ha hb0 hb1 ⟨by linarith, by linarith⟩ hcb_c1
      (by linarith) himp
  have htre_c1 : treDefect a b c₁ = ε₁ :=
    ((inTreCurve_iff_eq_treDefect ha hb0 hb1 ⟨ε₁, hmem_c1⟩).1 hmem_c1).symm
  refine ⟨hloc_tre, ?_⟩
  rw [Metric.continuousAt_iff]
  intro r hr
  simp_rw [Metric.eventually_nhds_iff] at hloc_tre
  obtain ⟨δ, hδ0, hδ⟩ := hloc_tre r hr
  refine ⟨δ, hδ0, fun {c} hc ↦ ?_⟩
  rw [Real.dist_eq, htre_c1, abs_lt]
  have h := (hδ hc).1
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma hasDerivAt_treDefect_of_mvt (F dF : ℝ → ℝ → ℝ) (eps : ℝ → ℝ)
    {c₁ ε₁ δc δε dFdc0 : ℝ}
    (hδc_pos : 0 < δc) (hδε_pos : 0 < δε) (himp : 2 * F c₁ ε₁ = 2 * π)
    (hderiv_eps : ∀ c ∈ Icc (c₁ - δc) (c₁ + δc), ∀ ε ∈ Ioo (ε₁ - δε) (ε₁ + δε),
      HasDerivAt (F c) (dF c ε) ε)
    (hslope_c : Tendsto (slope (fun s ↦ F s ε₁) c₁) (𝓝[≠] c₁) (𝓝 dFdc0))
    (hloc_tre : ∀ r > 0, ∀ᶠ c in 𝓝 c₁,
      eps c ∈ Ioo (ε₁ - r) (ε₁ + r) ∧ 2 * F c (eps c) = 2 * π)
    (hcont_tre : ContinuousAt eps c₁)
    (htre_c1 : eps c₁ = ε₁)
    (hdF_cont : ContinuousAt (fun p : ℝ × ℝ ↦ dF p.1 p.2) (c₁, ε₁))
    (hden_ne : dF c₁ ε₁ ≠ 0) :
    HasDerivAt eps (-dFdc0 / dF c₁ ε₁) c₁ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmvt : ∀ᶠ c in 𝓝[≠] c₁, ∃ ξ ∈ Ioo (ε₁ - δε) (ε₁ + δε),
      dist ξ ε₁ ≤ dist (eps c) ε₁ ∧ dF c ξ * (eps c - ε₁) = F c (eps c) - F c ε₁ := by
    have hev : ∀ᶠ c in 𝓝[≠] c₁,
        (eps c ∈ Ioo (ε₁ - δε) (ε₁ + δε) ∧ 2 * F c (eps c) = 2 * π) ∧
        c ∈ Ioo (c₁ - δc) (c₁ + δc) :=
      nhdsWithin_le_nhds ((hloc_tre δε hδε_pos).and
        (Ioo_mem_nhds (by linarith only [hδc_pos]) (by linarith only [hδc_pos])))
    filter_upwards [hev] with c ⟨⟨hε_mem, _⟩, hc_mem⟩
    rcases lt_trichotomy ε₁ (eps c) with hlt | heq | hgt
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (F c) (dF c) hlt
        (fun ξ hξ ↦ (hderiv_eps c ⟨hc_mem.1.le, hc_mem.2.le⟩ ξ
          ⟨by linarith only [hξ.1, hδε_pos],
           by linarith only [hξ.2, hε_mem.2]⟩).continuousAt.continuousWithinAt)
        (fun ξ hξ ↦ hderiv_eps c ⟨hc_mem.1.le, hc_mem.2.le⟩ ξ
          ⟨by linarith only [hξ.1, hδε_pos], by linarith only [hξ.2, hε_mem.2]⟩)
      refine ⟨ξ, ⟨by linarith only [hξ_mem.1, hδε_pos],
        by linarith only [hξ_mem.2, hε_mem.2]⟩, ?_, ?_⟩
      · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hξ_mem.1), abs_of_pos (sub_pos.2 hlt)]
        linarith only [hξ_mem.2]
      · have hne : eps c - ε₁ ≠ 0 := sub_ne_zero.2 hlt.ne'
        rw [eq_div_iff hne] at hξ_eq
        exact hξ_eq
    · refine ⟨ε₁, ⟨by linarith only [hδε_pos], by linarith only [hδε_pos]⟩,
        by simp [heq], by simp [← heq]⟩
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (F c) (dF c) hgt
        (fun ξ hξ ↦ (hderiv_eps c ⟨hc_mem.1.le, hc_mem.2.le⟩ ξ
          ⟨by linarith only [hξ.1, hε_mem.1],
           by linarith only [hξ.2, hδε_pos]⟩).continuousAt.continuousWithinAt)
        (fun ξ hξ ↦ hderiv_eps c ⟨hc_mem.1.le, hc_mem.2.le⟩ ξ
          ⟨by linarith only [hξ.1, hε_mem.1], by linarith only [hξ.2, hδε_pos]⟩)
      refine ⟨ξ, ⟨by linarith only [hξ_mem.1, hε_mem.1],
        by linarith only [hξ_mem.2, hδε_pos]⟩, ?_, ?_⟩
      · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.2 hξ_mem.2), abs_of_neg (sub_neg.2 hgt)]
        linarith only [hξ_mem.1]
      · have hne : ε₁ - eps c ≠ 0 := sub_ne_zero.2 hgt.ne'
        rw [eq_div_iff hne] at hξ_eq
        linear_combination -hξ_eq
  have hex : ∀ c : ℝ, ∃ x : ℝ,
      (x ∈ Ioo (ε₁ - δε) (ε₁ + δε) ∧ dist x ε₁ ≤ dist (eps c) ε₁ ∧
        dF c x * (eps c - ε₁) = F c (eps c) - F c ε₁) ∨
      ¬(∃ y ∈ Ioo (ε₁ - δε) (ε₁ + δε), dist y ε₁ ≤ dist (eps c) ε₁ ∧
        dF c y * (eps c - ε₁) = F c (eps c) - F c ε₁) := fun c ↦ by
    by_cases h : ∃ y ∈ Ioo (ε₁ - δε) (ε₁ + δε), dist y ε₁ ≤ dist (eps c) ε₁ ∧
        dF c y * (eps c - ε₁) = F c (eps c) - F c ε₁
    · obtain ⟨y, hy⟩ := h; exact ⟨y, Or.inl hy⟩
    · exact ⟨ε₁, Or.inr h⟩
  choose ξ hξ_spec using hex
  have hξ_dist : ∀ᶠ c in 𝓝[≠] c₁, dist (ξ c) ε₁ ≤ dist (eps c) ε₁ := by
    filter_upwards [hmvt] with c hc
    exact ((hξ_spec c).resolve_right (not_not.2 hc)).2.1
  have hξ_mvt : ∀ᶠ c in 𝓝[≠] c₁, dF c (ξ c) * (eps c - ε₁) = F c (eps c) - F c ε₁ := by
    filter_upwards [hmvt] with c hc
    exact ((hξ_spec c).resolve_right (not_not.2 hc)).2.2
  have hξ_tendsto : Tendsto ξ (𝓝[≠] c₁) (𝓝 ε₁) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hξ_dist ?_
    have hcont_t : Tendsto (fun t ↦ dist (eps t) ε₁) (𝓝 c₁) (𝓝 0) := by
      simpa [htre_c1] using tendsto_iff_dist_tendsto_zero.1 hcont_tre.tendsto
    exact hcont_t.mono_left nhdsWithin_le_nhds
  have hden_tendsto : Tendsto (fun c ↦ dF c (ξ c)) (𝓝[≠] c₁) (𝓝 (dF c₁ ε₁)) :=
    hdF_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds hξ_tendsto)
  have hquot_tendsto :
      Tendsto (fun c ↦ -slope (fun s ↦ F s ε₁) c₁ c / dF c (ξ c))
        (𝓝[≠] c₁) (𝓝 (-dFdc0 / dF c₁ ε₁)) :=
    (hslope_c.neg).div hden_tendsto hden_ne
  refine hquot_tendsto.congr' ?_
  have hev_eq : ∀ᶠ c in 𝓝[≠] c₁,
      eps c ∈ Ioo (ε₁ - δε) (ε₁ + δε) ∧ 2 * F c (eps c) = 2 * π :=
    nhdsWithin_le_nhds (hloc_tre δε hδε_pos)
  filter_upwards [hev_eq, hξ_mvt, self_mem_nhdsWithin, hden_tendsto.eventually_ne hden_ne] with
    c ⟨_, htre_eq⟩ hmvt_c hc_ne hden_c
  rw [slope_def_field, slope_def_field, htre_c1]
  have hsub_ne : c - c₁ ≠ 0 := sub_ne_zero.2 hc_ne
  have hsum_zero : dF c (ξ c) * (eps c - ε₁) + (F c ε₁ - F c₁ ε₁) = 0 := by
    linarith only [hmvt_c, htre_eq, himp]
  have hsolve : (eps c - ε₁) / (c - c₁) =
      -((F c ε₁ - F c₁ ε₁) / (c - c₁)) / dF c (ξ c) := by
    field_simp
    linear_combination hsum_zero
  exact hsolve.symm

/-- **Proposition 2 (Equation (21))**: At any interior point $(c, \varepsilon)$
of the first implicit branch ($0 < \varepsilon < \pi/2$, $-b\sin^2\varepsilon < c < a$,
$2 I_{a,b}(c, \varepsilon) = 2\pi$), the graph function $s \mapsto \varepsilon(s)$ (`treDefect a b`)
is differentiable at $c$ with strictly negative derivative
$$\frac{d\varepsilon}{dc}(c) = -\frac{\int_0^{\pi/2 - \varepsilon}
\frac{1 - b\cos^2\psi}{2\sqrt{a + b\cos^2\psi}\,(c + b\cos^2\psi)^{3/2}}\,d\psi}
{h_{a,b,c}(\pi/2 - \varepsilon)} < 0.$$ -/
theorem hasDerivAt_treDefect_firstImplicit {a b c₁ ε₁ : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b * sin ε₁ ^ 2 < c₁) (hc_hi : c₁ < a)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < π / 2) (himp : 2 * halfTreIntegral a b c₁ ε₁ = 2 * π) :
    let dval := -(∫ ψ in (0 : ℝ)..(π / 2 - ε₁),
        (1 - b * cos ψ ^ 2) /
          (2 * √(a + b * cos ψ ^ 2) * (c₁ + b * cos ψ ^ 2) ^ (3 / 2 : ℝ))) /
      trigIntegrand a b c₁ (π / 2 - ε₁)
    HasDerivAt (treDefect a b) dval c₁ ∧ dval < 0 := by
  dsimp only
  set η := (c₁ + b * sin ε₁ ^ 2) / 2
  have hη : 0 < η := by unfold η; linarith
  have hcont_sin : ContinuousAt (fun ε : ℝ ↦ c₁ + b * sin ε ^ 2) ε₁ := by fun_prop
  have hev_eps := hcont_sin.eventually
    (eventually_gt_nhds (by unfold η; linarith : η < c₁ + b * sin ε₁ ^ 2))
  rw [Metric.eventually_nhds_iff] at hev_eps
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev_eps
  set δε := min (r₀ / 2) (min (ε₁ / 2) ((π / 2 - ε₁) / 2))
  have hδε_pos : 0 < δε := by
    have : 0 < π / 2 - ε₁ := sub_pos.2 hε1
    positivity
  have hδε_lt_r0 : δε < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hδε_lt_lo : δε < ε₁ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδε_lt_hi : ε₁ + δε < π / 2 := by
    have h1 : δε ≤ min (ε₁ / 2) ((π / 2 - ε₁) / 2) := min_le_right _ _
    have h2 : min (ε₁ / 2) ((π / 2 - ε₁) / 2) ≤ (π / 2 - ε₁) / 2 := min_le_right _ _
    linarith
  set δc := min (η / 2) ((a - c₁) / 2)
  have hδc_pos : 0 < δc := by
    have : 0 < a - c₁ := sub_pos.2 hc_hi
    positivity
  have hδc_lt_a : c₁ + δc < a := by
    have := min_le_right (η / 2) ((a - c₁) / 2)
    linarith
  have hcb_unif : ∀ c ∈ Icc (c₁ - δc) (c₁ + δc), ∀ ε ∈ Icc (ε₁ - δε) (ε₁ + δε),
      ∀ ψ ∈ Icc (0 : ℝ) (π / 2 - ε), η / 2 ≤ c + b * cos ψ ^ 2 := by
    intro c hc ε hε ψ hψ
    have hdist : dist ε ε₁ < r₀ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hε.1, hδε_lt_r0], by linarith [hε.2, hδε_lt_r0]⟩
    have hη_ε : η < c₁ + b * sin ε ^ 2 := hr₀ hdist
    have hcos_ge : cos (π / 2 - ε) ^ 2 ≤ cos ψ ^ 2 := by
      have hc2 : 0 ≤ cos (π / 2 - ε) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hε.2, hδε_lt_hi, Real.pi_pos],
          by linarith [hε.1, hδε_lt_lo]⟩
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hψ.1
        (by linarith [hε.1, hδε_lt_lo, Real.pi_pos]) hψ.2
      nlinarith
    rw [cos_pi_div_two_sub] at hcos_ge
    have hc_lo_bound : c₁ - η / 2 ≤ c := by
      have := min_le_left (η / 2) ((a - c₁) / 2)
      linarith [hc.1]
    nlinarith
  have hderiv_eps : ∀ c ∈ Icc (c₁ - δc) (c₁ + δc), ∀ ε ∈ Ioo (ε₁ - δε) (ε₁ + δε),
      HasDerivAt (halfTreIntegral a b c) (-trigIntegrand a b c (π / 2 - ε)) ε := by
    intro c hc ε hε
    refine hasDerivAt_halfTreIntegral_eps ha hb0 hb1
      (by linarith [hδε_lt_lo]) hε.1 (by linarith [hε.2, hδε_lt_hi]) fun ψ hψ ↦ ?_
    linarith [hcb_unif c hc (ε₁ - δε) ⟨le_rfl, by linarith⟩ ψ hψ]
  set dFdc : ℝ → ℝ → ℝ := fun c ε ↦
    -(∫ ψ in (0 : ℝ)..(π / 2 - ε),
      (1 - b * cos ψ ^ 2) /
        (2 * √(a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2) ^ (3 / 2 : ℝ)))
  have hderiv_c : ∀ c ∈ Ioo (c₁ - δc) (c₁ + δc), ∀ ε ∈ Icc (ε₁ - δε) (ε₁ + δε),
      HasDerivAt (fun s ↦ halfTreIntegral a b s ε) (dFdc c ε) c := by
    intro c hc ε hε
    set rc := min (c - (c₁ - δc)) ((c₁ + δc) - c)
    have hrc : 0 < rc := by
      have : 0 < c - (c₁ - δc) := sub_pos.2 hc.1
      have : 0 < (c₁ + δc) - c := sub_pos.2 hc.2
      positivity
    refine hasDerivAt_halfTreIntegral_c ha hb0 hb1 hη hrc (by linarith [hε.2, hδε_lt_hi])
      fun s hs ψ hψ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_mem : s ∈ Icc (c₁ - δc) (c₁ + δc) := by
      have h1 := min_le_left (c - (c₁ - δc)) ((c₁ + δc) - c)
      have h2 := min_le_right (c - (c₁ - δc)) ((c₁ + δc) - c)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hcb_unif s hs_mem ε hε ψ hψ
  have hcont_c_F : ∀ ε ∈ Icc (ε₁ - δε) (ε₁ + δε),
      ContinuousOn (fun s ↦ halfTreIntegral a b s ε) (Ioo (c₁ - δc) (c₁ + δc)) :=
    fun ε hε c hc ↦ (hderiv_c c hc ε hε).continuousAt.continuousWithinAt
  obtain ⟨hloc_tre, hcont_tre⟩ := exists_nhds_treDefect_firstImplicit ha hb0 hb1
    hδc_pos hδc_lt_a hδε_pos hδε_lt_lo hδε_lt_hi himp
    (fun c hc ε hε ψ hψ ↦ by linarith [hcb_unif c hc ε hε ψ hψ])
    hderiv_eps hcont_c_F
  have htre_c1 : treDefect a b c₁ = ε₁ :=
    ((inTreCurve_iff_eq_treDefect ha hb0 hb1
      ⟨ε₁, firstImplicit_mem_inTreCurve ha hb0 hb1 ⟨hε0.le, hε1⟩ hc_lo.le hc_hi himp⟩).1
      (firstImplicit_mem_inTreCurve ha hb0 hb1 ⟨hε0.le, hε1⟩ hc_lo.le hc_hi himp)).symm
  set dval := -(∫ ψ in (0 : ℝ)..(π / 2 - ε₁),
      (1 - b * cos ψ ^ 2) /
        (2 * √(a + b * cos ψ ^ 2) * (c₁ + b * cos ψ ^ 2) ^ (3 / 2 : ℝ))) /
    trigIntegrand a b c₁ (π / 2 - ε₁)
  have hdval_eq : dval = -dFdc c₁ ε₁ / (-trigIntegrand a b c₁ (π / 2 - ε₁)) := by
    unfold dval dFdc
    ring
  have hden_ne : -trigIntegrand a b c₁ (π / 2 - ε₁) ≠ 0 := by
    rw [neg_ne_zero, trigIntegrand_def]
    have hnum : 0 < 1 - b * cos (π / 2 - ε₁) ^ 2 :=
      one_sub_mul_cos_sq_pos hb0 hb1 (π / 2 - ε₁)
    have hab : 0 < a + b * cos (π / 2 - ε₁) ^ 2 := by positivity
    have hcb : 0 < c₁ + b * cos (π / 2 - ε₁) ^ 2 := by
      rw [cos_pi_div_two_sub]; linarith
    positivity
  have hden_pos : 0 < trigIntegrand a b c₁ (π / 2 - ε₁) := by
    rw [trigIntegrand_def]
    have hnum : 0 < 1 - b * cos (π / 2 - ε₁) ^ 2 :=
      one_sub_mul_cos_sq_pos hb0 hb1 (π / 2 - ε₁)
    have hab : 0 < a + b * cos (π / 2 - ε₁) ^ 2 := by positivity
    have hcb : 0 < c₁ + b * cos (π / 2 - ε₁) ^ 2 := by
      rw [cos_pi_div_two_sub]; linarith
    positivity
  have hnum_pos : 0 < ∫ ψ in (0 : ℝ)..(π / 2 - ε₁),
      (1 - b * cos ψ ^ 2) /
        (2 * √(a + b * cos ψ ^ 2) * (c₁ + b * cos ψ ^ 2) ^ (3 / 2 : ℝ)) := by
    have hL : 0 < π / 2 - ε₁ := sub_pos.2 hε1
    have hcont_int : ContinuousOn (fun ψ ↦
        (1 - b * cos ψ ^ 2) /
          (2 * √(a + b * cos ψ ^ 2) * (c₁ + b * cos ψ ^ 2) ^ (3 / 2 : ℝ)))
        (Icc 0 (π / 2 - ε₁)) := by
      refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul (by fun_prop)
        (ContinuousOn.rpow_const (by fun_prop) fun ψ hψ ↦ Or.inl ?_)) fun ψ hψ ↦ ?_
      · have := hcb_unif c₁ ⟨by linarith, by linarith⟩ ε₁ ⟨by linarith, by linarith⟩ ψ hψ
        linarith
      · have hab : 0 < a + b * cos ψ ^ 2 := by positivity
        have hcb : 0 < c₁ + b * cos ψ ^ 2 := by
          have := hcb_unif c₁ ⟨by linarith, by linarith⟩ ε₁ ⟨by linarith, by linarith⟩ ψ hψ
          linarith
        positivity
    refine intervalIntegral.integral_pos hL hcont_int (fun ψ hψ ↦ ?_) ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
    · have hnum : 0 ≤ 1 - b * cos ψ ^ 2 :=
        (one_sub_mul_cos_sq_pos hb0 hb1 ψ).le
      have hab : 0 < a + b * cos ψ ^ 2 := by positivity
      have hcb : 0 < c₁ + b * cos ψ ^ 2 := by
        have := hcb_unif c₁ ⟨by linarith, by linarith⟩ ε₁ ⟨by linarith, by linarith⟩ ψ
          ⟨hψ.1.le, hψ.2⟩
        linarith
      positivity
    · rw [cos_zero, one_pow, mul_one]
      have hnum : 0 < 1 - b := by linarith
      have hab : 0 < a + b := by positivity
      have hcb : 0 < c₁ + b := by
        have := hcb_unif c₁ ⟨by linarith, by linarith⟩ ε₁ ⟨by linarith, by linarith⟩ 0
          ⟨le_rfl, hL.le⟩
        rw [cos_zero, one_pow, mul_one] at this
        linarith
      positivity
  have hdval_neg : dval < 0 := by
    unfold dval
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 hnum_pos) hden_pos
  have hslope_c := hasDerivAt_iff_tendsto_slope.1
    (hderiv_c c₁ ⟨by linarith, by linarith⟩ ε₁ ⟨by linarith, by linarith⟩)
  have hdF_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ -trigIntegrand a b p.1 (π / 2 - p.2)) (c₁, ε₁) := by
    have hfn : (fun p : ℝ × ℝ ↦ -trigIntegrand a b p.1 (π / 2 - p.2)) =
        fun p : ℝ × ℝ ↦
          -((1 - b * cos (π / 2 - p.2) ^ 2) /
            √((a + b * cos (π / 2 - p.2) ^ 2) * (p.1 + b * cos (π / 2 - p.2) ^ 2))) :=
      funext fun p ↦ by rw [trigIntegrand_def]
    rw [hfn]
    refine ContinuousAt.neg (ContinuousAt.div (by fun_prop) (ContinuousAt.sqrt (by fun_prop)) ?_)
    have hab : 0 < a + b * cos (π / 2 - ε₁) ^ 2 := by positivity
    have hcb : 0 < c₁ + b * cos (π / 2 - ε₁) ^ 2 := by
      rw [cos_pi_div_two_sub]; linarith
    exact (Real.sqrt_pos.2 (mul_pos hab hcb)).ne'
  refine ⟨?_, hdval_neg⟩
  rw [hdval_eq]
  exact hasDerivAt_treDefect_of_mvt (halfTreIntegral a b)
    (fun c ε ↦ -trigIntegrand a b c (π / 2 - ε)) (treDefect a b)
    hδc_pos hδε_pos himp hderiv_eps hslope_c hloc_tre hcont_tre htre_c1 hdF_cont hden_ne

/-! ### Lemma 2 and Remark 1: Boundary intersection
$\mathcal{C} \cap \mathcal{S}$ -/

/-- **Lemma 2**: For $(a, b) \in (0, \infty) \times (0, 1)$, the curves
$\mathcal{C}_{a,b}$ and $\mathcal{S}_b$ intersect on $u \in (0, 1]$ (meaning
$F_{a,b}(-bu, u) = 2\pi$ for $u \in (0, 1)$, or the boundary limit $\pi \mathcal{I}(a,b) = 2\pi$ at
$u = 1$) if and only if $\mathcal{I}(a,b) \le 2$, in which case the parameter $u \in (0, 1]$ is
unique. -/
theorem intersects_boundary_iff {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    ((∃ u ∈ Ioc 0 1, diagEllipticF a b u = 2 * π) ↔ geometricConstI a b ≤ 2) ∧
      (geometricConstI a b ≤ 2 → ∃! u ∈ Ioc 0 1, diagEllipticF a b u = 2 * π) := by
  have hanti := strictAntiOn_diagEllipticF ha hb0 hb1
  have hcont := continuousOn_diagEllipticF ha hb0 hb1
  have hlim0 : Tendsto (diagEllipticF a b) (𝓝[>] 0) atTop := by
    refine (tendsto_incompleteEllipticF_diag_nhdsGT_zero ha hb0 hb1).congr' ?_
    filter_upwards [(Ioo_mem_nhdsGT zero_lt_one : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0)] with u hu
    rw [diagEllipticF_def, ite_eq_right (fun h ↦ absurd h hu.2.ne)]
  have hval1 : diagEllipticF a b 1 = π * geometricConstI a b := by
    simp [diagEllipticF_def]
  have huniq : geometricConstI a b ≤ 2 → ∃! u ∈ Ioc 0 1, diagEllipticF a b u = 2 * π := by
    intro hI
    have hIpi : diagEllipticF a b 1 ≤ 2 * π := by
      rw [hval1]; nlinarith [Real.pi_pos]
    have hev := (hlim0.eventually (eventually_gt_atTop (2 * π))).and
      (Ioo_mem_nhdsGT zero_lt_one : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0)
    obtain ⟨ulo, hgt, hulo⟩ := hev.exists
    obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc' hulo.2.le
      (hcont.mono (Icc_subset_Ioc_left hulo.1)) ⟨hIpi, hgt.le⟩
    have hu_mem : u ∈ Ioc 0 1 := ⟨hulo.1.trans_le hu_icc.1, hu_icc.2⟩
    refine ⟨u, ⟨hu_mem, hu_eq⟩, fun u' hu' ↦ ?_⟩
    exact hanti.injOn hu'.1 hu_mem (hu'.2.trans hu_eq.symm)
  refine ⟨⟨?_, fun hI ↦ ?_⟩, huniq⟩
  · rintro ⟨u, hu, heq⟩
    have hle : diagEllipticF a b 1 ≤ diagEllipticF a b u := by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact le_rfl
      · exact (hanti hu ⟨zero_lt_one, le_rfl⟩ hlt).le
    rw [hval1, heq] at hle
    have hpi : 0 < π := Real.pi_pos
    nlinarith
  · obtain ⟨u, hu, _⟩ := huniq hI
    exact ⟨u, hu⟩

/-- **Remark 1**: For $(a, b) \in (0, \infty) \times (0, 1)$, the intersection parameter
$u \in (0, 1]$ occurs at the endpoint $u = 1$ if and only if $\mathcal{I}(a,b) = 2$. -/
theorem intersects_boundary_at_one_iff {a b : ℝ} :
    diagEllipticF a b 1 = 2 * π ↔ geometricConstI a b = 2 := by
  simp only [diagEllipticF_def, ↓reduceIte]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  constructor <;> intro h
  · exact mul_left_cancel₀ hpi (by linarith)
  · rw [h]; ring

/-- First-branch interior intersection characterization: for $(a, b) \in (0, \infty) \times (0, 1)$,
the first implicit branch of $\mathcal{C}_{a,b}$ ($2 I_{a,b}(c, \varepsilon) = 2\pi$, Eq. (22))
and $\mathcal{S}_b$ have an interior intersection point $(c, \varepsilon)$ with
$\varepsilon \le \pi/2$ if and only if $\mathcal{I}(a,b) < 2$, in which case the first
intersection point $(c_1, \varepsilon_1)$ is unique. -/
theorem intersects_boundary_interior_iff {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    ((∃ c ε, ε ≤ π / 2 ∧ inTreCurve a b c ε ∧ 2 * halfTreIntegral a b c ε = 2 * π ∧
      inBoundaryS b c ε) ↔ geometricConstI a b < 2) ∧
      (geometricConstI a b < 2 →
        ∃! p : ℝ × ℝ, p.2 ≤ π / 2 ∧ inTreCurve a b p.1 p.2 ∧
          2 * halfTreIntegral a b p.1 p.2 = 2 * π ∧ inBoundaryS b p.1 p.2) := by
  have hbridge : ∀ c ε,
      (ε ≤ π / 2 ∧ inTreCurve a b c ε ∧ 2 * halfTreIntegral a b c ε = 2 * π ∧
        inBoundaryS b c ε) ↔
      ∃ u ∈ Ioo (0 : ℝ) 1, c = -b * u ∧ ε = arcsin √u ∧
        incompleteEllipticF a b (-b * u) u = 2 * π := by
    intro c ε
    constructor
    · rintro ⟨hε_le_pi2, htre, hfirst, hS⟩
      by_cases hc : 0 ≤ c
      · obtain ⟨hc_mem, hε_mem, _⟩ := (inTreCurve_of_nonneg hc).1 htre
        rw [inBoundaryS_def] at hS
        have hsin_nn : 0 ≤ sin ε ^ 2 := sq_nonneg _
        have hneg : -b * sin ε ^ 2 ≤ 0 := by nlinarith
        have hc0 : c = 0 := by linarith [hc_mem.1]
        have hsin0 : sin ε ^ 2 = 0 := by nlinarith
        have hsin_eq : sin ε = 0 := sq_eq_zero_iff.1 hsin0
        have hε0 : ε = 0 := by
          by_contra hne
          have hpos : 0 < sin ε :=
            sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hε_mem.1 (Ne.symm hne))
              (by linarith [hε_mem.2, Real.pi_pos])
          linarith
        subst hc0; subst hε0
        have hsep := inTreCurve_zero_separatrixTreDefect ha hb0 hb1
        have hmem := separatrixTreDefect_mem_Ioo ha hb0 hb1
        have heq := treCurve_unique_of_mem_Icc ha hb0 hb1 htre hsep
        linarith [hmem.1]
      · push Not at hc
        obtain ⟨hc_mem, hε_mem, _⟩ := (inTreCurve_of_neg hc).1 htre
        set u := -c / b
        have hu0 : 0 < u := div_pos (neg_pos.2 hc) hb0
        have hu1 : u < 1 := by
          rw [div_lt_one hb0]
          linarith [hc_mem.1]
        have hc_eq : c = -b * u := by
          unfold u
          have hb_ne : b ≠ 0 := hb0.ne'
          field_simp
        rw [inBoundaryS_def] at hS
        have hsin_sq : sin ε ^ 2 = u := by
          unfold u
          have hb_ne : b ≠ 0 := hb0.ne'
          rw [eq_div_iff hb_ne]
          linarith
        have hturn_eq : oscTurningAngle b c = arcsin √u := by
          rw [hc_eq]
          exact oscTurningAngle_neg_mul hb0 hu0 hu1
        have hε_eq : ε = arcsin √u := by
          have hlo : arcsin √u ≤ ε := hturn_eq ▸ hε_mem.1
          have hlt_pi2 : arcsin √u < π / 2 :=
            arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' zero_lt_one).2 (by simpa using hu1))
          have hpos_arc : 0 < arcsin √u := arcsin_pos.2 (Real.sqrt_pos.2 hu0)
          refine sin_sq_strictMonoOn_Icc.injOn ⟨by linarith, hε_le_pi2⟩
            ⟨hpos_arc.le, hlt_pi2.le⟩ ?_
          rw [hsin_sq, sin_arcsin (by linarith [Real.sqrt_nonneg u])
            (Real.sqrt_le_one.2 hu1.le), Real.sq_sqrt hu0.le]
        have hhalf : 2 * halfTreIntegral a b c ε = incompleteEllipticF a b (-b * u) u := by
          rw [hc_eq, hε_eq, two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (-b * u)
            (arcsin_pos.2 (Real.sqrt_pos.2 hu0)).le
            (arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' zero_lt_one).2 (by simpa using hu1))).le,
            sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu1.le),
            Real.sq_sqrt hu0.le]
        exact ⟨u, ⟨hu0, hu1⟩, hc_eq, hε_eq, hhalf ▸ hfirst⟩
    · rintro ⟨u, hu, rfl, rfl, heq⟩
      have hε_mem : arcsin √u ∈ Ico 0 (π / 2) :=
        ⟨(arcsin_pos.2 (Real.sqrt_pos.2 hu.1)).le,
          arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' zero_lt_one).2 (by simpa using hu.2))⟩
      have hsin_eq : sin (arcsin √u) ^ 2 = u := by
        rw [sin_arcsin (by linarith [Real.sqrt_nonneg u]) (Real.sqrt_le_one.2 hu.2.le),
          Real.sq_sqrt hu.1.le]
      have hhalf_eq : 2 * halfTreIntegral a b (-b * u) (arcsin √u) = 2 * π := by
        rw [two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (-b * u) hε_mem.1 hε_mem.2.le,
          hsin_eq, heq]
      refine ⟨hε_mem.2.le,
        firstImplicit_mem_inTreCurve ha hb0 hb1 hε_mem (by rw [hsin_eq]) (by nlinarith) hhalf_eq,
        hhalf_eq, (inBoundaryS_arcsin_sqrt_iff hu.1.le hu.2.le).2 rfl⟩
  have hiff :
      (∃ c ε, ε ≤ π / 2 ∧ inTreCurve a b c ε ∧ 2 * halfTreIntegral a b c ε = 2 * π ∧
        inBoundaryS b c ε) ↔ geometricConstI a b < 2 := by
    constructor
    · rintro ⟨c, ε, h⟩
      obtain ⟨u, hu, _, _, heq⟩ := (hbridge c ε).1 h
      have hdiag : diagEllipticF a b u = 2 * π := by
        rw [diagEllipticF_def, ite_eq_right (fun hne ↦ absurd hne hu.2.ne), heq]
      have hI_le := ((intersects_boundary_iff ha hb0 hb1).1).1 ⟨u, ⟨hu.1, hu.2.le⟩, hdiag⟩
      refine lt_of_le_of_ne hI_le ?_
      intro hI2
      have h1 := intersects_boundary_at_one_iff.2 hI2
      obtain ⟨_, _, huniq⟩ := (intersects_boundary_iff ha hb0 hb1).2 hI_le
      have hu1 : u = 1 :=
        (huniq u ⟨⟨hu.1, hu.2.le⟩, hdiag⟩).trans (huniq 1 ⟨⟨zero_lt_one, le_rfl⟩, h1⟩).symm
      linarith [hu.2]
    · intro hI
      obtain ⟨u, ⟨hu_ioc, hdiag⟩, _⟩ := (intersects_boundary_iff ha hb0 hb1).2 hI.le
      have hu_lt1 : u < 1 := by
        refine lt_of_le_of_ne hu_ioc.2 ?_
        rintro rfl
        have := intersects_boundary_at_one_iff.1 hdiag
        linarith
      rw [diagEllipticF_def, ite_eq_right (fun hne ↦ absurd hne hu_lt1.ne)] at hdiag
      exact ⟨-b * u, arcsin √u, (hbridge _ _).2 ⟨u, ⟨hu_ioc.1, hu_lt1⟩, rfl, rfl, hdiag⟩⟩
  refine ⟨hiff, fun hI ↦ ?_⟩
  obtain ⟨c₁, ε₁, hp₁⟩ := hiff.2 hI
  refine ⟨(c₁, ε₁), hp₁, fun p hp ↦ ?_⟩
  obtain ⟨u₁, hu₁, hc₁, hε₁, heq₁⟩ := (hbridge c₁ ε₁).1 hp₁
  obtain ⟨u₂, hu₂, hc₂, hε₂, heq₂⟩ := (hbridge p.1 p.2).1 hp
  have hd₁ : diagEllipticF a b u₁ = 2 * π := by
    rw [diagEllipticF_def, ite_eq_right (fun hne ↦ absurd hne hu₁.2.ne), heq₁]
  have hd₂ : diagEllipticF a b u₂ = 2 * π := by
    rw [diagEllipticF_def, ite_eq_right (fun hne ↦ absurd hne hu₂.2.ne), heq₂]
  obtain ⟨_, _, huniq⟩ := (intersects_boundary_iff ha hb0 hb1).2 hI.le
  have hu_eq : u₂ = u₁ :=
    (huniq u₂ ⟨⟨hu₂.1, hu₂.2.le⟩, hd₂⟩).trans (huniq u₁ ⟨⟨hu₁.1, hu₁.2.le⟩, hd₁⟩).symm
  ext <;> dsimp only
  · rw [hc₂, hc₁, hu_eq]
  · rw [hε₂, hε₁, hu_eq]

/-! ### Oscillating orbit period $T_\phi(c)$ (Eq. (23)) -/

/-- Period $T_\phi(c)$ of a closed oscillating trajectory in the reduced $(\psi, \theta)$ phase
space (Eq. (23)). -/
noncomputable def oscOrbitPeriod (a b c : ℝ) : ℝ :=
  2 * ∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
    trigIntegrand a b c ψ

/-- Definitional expansion of `oscOrbitPeriod`. -/
theorem oscOrbitPeriod_def (a b c : ℝ) :
    oscOrbitPeriod a b c =
      2 * ∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
        trigIntegrand a b c ψ :=
  rfl

/-- **Equation (23)**: For $(a, b) \in (0, \infty) \times (0, 1)$ and $c \in (-b, 0)$, the period of
the closed oscillating trajectory is $T_\phi(c) = 2 F_{a,b}(c, -c/b)$. -/
theorem oscOrbitPeriod_eq_two_mul_incompleteEllipticF {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0) :
    oscOrbitPeriod a b c = 2 * incompleteEllipticF a b c (-c / b) := by
  rw [oscOrbitPeriod_def, ← montgomeryPhaseOsc_def,
    montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc_lo hc_hi]

/-- Monotonicity of the oscillating period $T_\phi(c)$: for $(a, b) \in (0, \infty) \times (0, 1)$,
$c \mapsto T_\phi(c)$ is strictly increasing on $(-b, 0)$ (so $T_\phi(c)$ decreases as $c$
decreases). -/
theorem strictMonoOn_oscOrbitPeriod {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    StrictMonoOn (oscOrbitPeriod a b) (Ioo (-b) 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rw [oscOrbitPeriod_def, ← montgomeryPhaseOsc_def, oscOrbitPeriod_def, ← montgomeryPhaseOsc_def]
  exact strictMonoOn_montgomeryPhaseOsc ha hb0 hb1 hc₁ hc₂ hlt

/-! ### Second implicit equation (Eqs. (24)–(26)) -/

/-- The three-segment reduced-phase-space transit integral after the first intersection point
between $\mathcal{C}_{a,b}$ and $\mathcal{S}_b$ (Eq. (24)). -/
noncomputable def secondImplicitIntegral (a b c ε : ℝ) : ℝ :=
  (∫ ψ in (-(π / 2) + ε)..(-(π / 2) + oscTurningAngle b c), -trigIntegrand a b c ψ) +
    (∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
      trigIntegrand a b c ψ) +
    (∫ ψ in (π / 2 - oscTurningAngle b c)..(π / 2 - ε), -trigIntegrand a b c ψ)

/-- Definitional expansion of `secondImplicitIntegral`. -/
theorem secondImplicitIntegral_def (a b c ε : ℝ) :
    secondImplicitIntegral a b c ε =
      (∫ ψ in (-(π / 2) + ε)..(-(π / 2) + oscTurningAngle b c), -trigIntegrand a b c ψ) +
        (∫ ψ in (-(π / 2) + oscTurningAngle b c)..(π / 2 - oscTurningAngle b c),
          trigIntegrand a b c ψ) +
        (∫ ψ in (π / 2 - oscTurningAngle b c)..(π / 2 - ε), -trigIntegrand a b c ψ) :=
  rfl

/-- **Equation (24) = `treTrajectoryTime a b 1 c ε`**: For $(a, b) \in (0, \infty) \times (0, 1)$,
$c \in (-b, 0)$, and $\varepsilon \in [\varepsilon^*, \pi - \varepsilon^*]$, the three-segment
integral equals $2 F_{a,b}(c, -c/b) - 2 I_{a,b}(c, \varepsilon)$. -/
theorem secondImplicitIntegral_eq_treTrajectoryTime_one {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0)
    (hε : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) :
    secondImplicitIntegral a b c ε = treTrajectoryTime a b 1 c ε := by
  set εs := oscTurningAngle b c
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hint_pos := intervalIntegrable_trigIntegrand_osc ha hb0 hb1 hc_lo hc_hi
  have hint_neg := intervalIntegrable_trigIntegrand_osc_neg ha hb0 hb1 hc_lo hc_hi
  have hfull : ∫ ψ in (-(π / 2) + εs)..(π / 2 - εs), trigIntegrand a b c ψ =
      incompleteEllipticF a b c (-c / b) := by
    have h := montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hc_lo hc_hi
    rw [montgomeryPhaseOsc_def] at h
    linarith
  have hsymm_seg : ∫ ψ in (-(π / 2) + ε)..(-(π / 2) + εs), -trigIntegrand a b c ψ =
      ∫ ψ in (π / 2 - εs)..(π / 2 - ε), -trigIntegrand a b c ψ := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun ψ ↦ -trigIntegrand a b c ψ) (a := π / 2 - εs) (b := π / 2 - ε)
    have h1 : -(π / 2 - ε) = -(π / 2) + ε := by ring
    have h2 : -(π / 2 - εs) = -(π / 2) + εs := by ring
    have hfn : (fun x ↦ -trigIntegrand a b c (-x)) = fun x ↦ -trigIntegrand a b c x :=
      funext fun x ↦ by rw [trigIntegrand_neg]
    rw [h1, h2, hfn] at hcomp
    exact hcomp.symm
  have hmid_zero : ∫ ψ in (-(π / 2) + εs)..(π / 2 - εs), trigIntegrand a b c ψ =
      2 * halfTreIntegral a b c εs := by
    rw [hfull, ← halfTreIntegral_oscTurningAngle ha hb0 hc_lo hc_hi]
  have hseg_split :
      (∫ ψ in (π / 2 - εs)..(π / 2 - ε), -trigIntegrand a b c ψ) =
        halfTreIntegral a b c εs - halfTreIntegral a b c ε := by
    rw [intervalIntegral.integral_neg, halfTreIntegral_def, halfTreIntegral_def]
    by_cases hle : ε ≤ π / 2
    · have hint_eps : IntervalIntegrable (trigIntegrand a b c) volume 0 (π / 2 - ε) :=
        hint_pos.mono_set (by
          rw [uIcc_of_le (sub_nonneg.2 hle), uIcc_of_le (sub_nonneg.2 hturn.2.le)]
          exact Icc_subset_Icc_right (sub_le_sub_left hε.1 _))
      have hint_sub : IntervalIntegrable (trigIntegrand a b c) volume (π / 2 - ε) (π / 2 - εs) :=
        hint_pos.mono_set (by
          rw [uIcc_of_le (sub_le_sub_left hε.1 _), uIcc_of_le (sub_nonneg.2 hturn.2.le)]
          exact Icc_subset_Icc_left (sub_nonneg.2 hle))
      have hsp := intervalIntegral.integral_add_adjacent_intervals hint_eps hint_sub
      rw [← intervalIntegral.integral_symm]
      linarith
    · push Not at hle
      have hsymm_eps : ∫ ψ in (0 : ℝ)..(π / 2 - ε), trigIntegrand a b c ψ =
          -(∫ ψ in (π / 2 - ε)..0, trigIntegrand a b c ψ) :=
        intervalIntegral.integral_symm _ _
      have hint_low : IntervalIntegrable (trigIntegrand a b c) volume (π / 2 - ε) 0 :=
        hint_neg.mono_set (by
          rw [uIcc_of_le (by linarith : π / 2 - ε ≤ 0),
            uIcc_of_le (by linarith [hturn.2] : -(π / 2) + εs ≤ 0)]
          exact Icc_subset_Icc_left (by linarith [hε.2]))
      have hsp := intervalIntegral.integral_add_adjacent_intervals hint_low hint_pos
      change (∫ ψ in (π / 2 - ε)..0, trigIntegrand a b c ψ) +
          ∫ ψ in (0 : ℝ)..(π / 2 - εs), trigIntegrand a b c ψ =
        ∫ ψ in (π / 2 - ε)..(π / 2 - εs), trigIntegrand a b c ψ at hsp
      have hsymm_full : ∫ ψ in (π / 2 - εs)..(π / 2 - ε), trigIntegrand a b c ψ =
          -(∫ ψ in (π / 2 - ε)..(π / 2 - εs), trigIntegrand a b c ψ) :=
        intervalIntegral.integral_symm _ _
      change -(∫ ψ in (π / 2 - εs)..(π / 2 - ε), trigIntegrand a b c ψ) =
        (∫ ψ in (0 : ℝ)..(π / 2 - εs), trigIntegrand a b c ψ) -
          ∫ ψ in (0 : ℝ)..(π / 2 - ε), trigIntegrand a b c ψ
      linarith [hsp, hsymm_full, hsymm_eps]
  rw [secondImplicitIntegral_def, hsymm_seg, hseg_split, hfull, treTrajectoryTime_one]
  have h2 := halfTreIntegral_oscTurningAngle ha hb0 hc_lo hc_hi
  linarith

/-- **Equation (25)**: For $\varepsilon \in [\varepsilon^*, \pi/2]$, the second implicit integral
equals $2 F_{a,b}(c, -c/b) - F_{a,b}(c, \sin^2\varepsilon)$. -/
theorem secondImplicitIntegral_eq_sub_of_le_pi_div_two {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0)
    (hε : ε ∈ Icc (oscTurningAngle b c) (π / 2)) :
    secondImplicitIntegral a b c ε =
      2 * incompleteEllipticF a b c (-c / b) - incompleteEllipticF a b c (sin ε ^ 2) := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hmem : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
    ⟨hε.1, hε.2.trans (by linarith [hturn.2])⟩
  rw [secondImplicitIntegral_eq_treTrajectoryTime_one ha hb0 hb1 hc_lo hc_hi hmem,
    treTrajectoryTime_one,
    two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c (hturn.1.le.trans hε.1) hε.2]

/-- **Equation (26)**: For $\varepsilon \in [\pi/2, \pi - \varepsilon^*]$, the second implicit
integral equals $2 F_{a,b}(c, -c/b) + F_{a,b}(c, \sin^2\varepsilon)$. -/
theorem secondImplicitIntegral_eq_add_of_pi_div_two_le {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0)
    (hε : ε ∈ Icc (π / 2) (π - oscTurningAngle b c)) :
    secondImplicitIntegral a b c ε =
      2 * incompleteEllipticF a b c (-c / b) + incompleteEllipticF a b c (sin ε ^ 2) := by
  have hturn := oscTurningAngle_mem_Ioo hb0 hc_lo hc_hi
  have hmem : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) :=
    ⟨(by linarith [hturn.2] : oscTurningAngle b c ≤ π / 2).trans hε.1, hε.2⟩
  have hpi_sub : π - ε ∈ Icc 0 (π / 2) :=
    ⟨by linarith [hε.2, hturn.1], by linarith [hε.1]⟩
  rw [secondImplicitIntegral_eq_treTrajectoryTime_one ha hb0 hb1 hc_lo hc_hi hmem,
    treTrajectoryTime_one]
  have hsymm : halfTreIntegral a b c ε = -halfTreIntegral a b c (π - ε) := by
    have := halfTreIntegral_pi_sub a b c ε
    linarith
  have hpi_val := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c hpi_sub.1 hpi_sub.2
  rw [sin_pi_sub] at hpi_val
  linarith [hsymm, hpi_val]

/-- Equivalence between the second implicit equation `secondImplicitIntegral a b c ε = 2 * π` and
membership `(c, ε) ∈ \mathcal{C}_{a,b}` on branch $n = 1$. -/
theorem secondImplicit_iff_inTreCurve_branchOne {a b c ε : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hc_lo : -b < c) (hc_hi : c < 0)
    (hbr : treBranchCondition a b 1 c)
    (hε : ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c)) :
    secondImplicitIntegral a b c ε = 2 * π ↔ inTreCurve a b c ε := by
  rw [secondImplicitIntegral_eq_treTrajectoryTime_one ha hb0 hb1 hc_lo hc_hi hε]
  refine ⟨fun heq ↦ (inTreCurve_of_neg hc_hi).2 ⟨⟨hc_lo, hc_hi⟩, hε, 1, hbr, heq⟩, fun htre ↦ ?_⟩
  obtain ⟨ε₀, ⟨hε₀, heq₀⟩, _⟩ :=
    exists_unique_treTrajectoryTime_of_branch ha hb0 hb1 hc_lo hc_hi hbr
  have htre₀ : inTreCurve a b c ε₀ :=
    (inTreCurve_of_neg hc_hi).2 ⟨⟨hc_lo, hc_hi⟩, hε₀, 1, hbr, heq₀⟩
  have heq_ε : ε = ε₀ := treCurve_unique_of_mem_Icc ha hb0 hb1 htre htre₀
  rw [heq_ε]
  exact heq₀

end Papers.arxiv_2302_01758
