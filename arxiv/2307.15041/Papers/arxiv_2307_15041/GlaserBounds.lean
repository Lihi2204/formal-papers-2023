module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15041.MainBranchSecondDeriv

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Glaser Integral Identity and Analytical Second-Derivative Branch Signs

This module extends `Papers.«arxiv-2307.15041».MainBranchSecondDeriv` with:
1. Glaser's positive-half-line integral identity
   `∫ q in Ioi 0, 1 / ((b * q - a / q)² + C²) = π / (2 b C)` for `a ≥ 0`, `b > 0`, `C > 0`;
2. Sharp upper bounds on `I(ξ, z) := -∫ q, psiMainSecondIntegrand ξ z q` on `z ≤ z_c(ξ)` and
   `z_c(ξ) < z < 0`;
3. Exact second derivatives `Δ_ℓ''(z)` of `deltaRootDeriv ξ (branchRoot_l ξ z)` along all three
   branches (`ℓ = 1, 2, 3`) and the strict second-derivative signs (`B₁'' < 0`, `B₂'' > 0`,
   `B₃'' < 0`) across every regime of Tables II–V in `arXiv:2307.15041v1` under standard Lean
   axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».integrableOn_inv_sub_sq_add_sq`,
  `Papers.«arxiv-2307.15041».integral_inv_sub_sq_add_sq`: Glaser's improper integral identity.
* `Papers.«arxiv-2307.15041».neg_integral_psiMainSecondIntegrand_le_of_le_zCrit`,
  `Papers.«arxiv-2307.15041».neg_integral_psiMainSecondIntegrand_lt_four_div`,
  `Papers.«arxiv-2307.15041».neg_integral_psiMainSecondIntegrand_le_inv_b_mul_C`,
  `Papers.«arxiv-2307.15041».neg_integral_psiMainSecondIntegrand_lt_two_div`: Glaser upper
  bounds for `-Ψ_ξ^0''(z)` on `z < 0`.
* `Papers.«arxiv-2307.15041».hasDerivAt_deltaRootDeriv_branchRoot1_of_le_xi1`,
  `Papers.«arxiv-2307.15041».hasDerivAt_deltaRootDeriv_branchRoot1_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».hasDerivAt_deltaRootDeriv_branchRoot2_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».hasDerivAt_deltaRootDeriv_branchRoot3_of_gt_xi1`: exact `Δ_ℓ''(z)`.
* `Papers.«arxiv-2307.15041».second_deriv_psiBranch1_neg_of_lt_zCrit_le_xi1`,
  `Papers.«arxiv-2307.15041».second_deriv_psiBranch1_neg_of_Ioo_gt_xi1`,
  `Papers.«arxiv-2307.15041».second_deriv_psiBranch2_pos_of_lt_zCrit`,
  `Papers.«arxiv-2307.15041».second_deriv_psiBranch2_pos_of_gt_zCrit`,
  `Papers.«arxiv-2307.15041».second_deriv_psiBranch3_neg_of_lt_zCrit`,
  `Papers.«arxiv-2307.15041».second_deriv_psiBranch3_neg_of_gt_zCrit`: strict second-derivative
  signs on all open branch intervals of Tables III–V.

## Source correspondence

* Appendix A.1–A.3 (`\label{app:analytical}`, Tables II–V) and Fig. 10: convexity/concavity of
  the branches `B₁, B₂, B₃` justifying the Tables III–V bijections and first-order transition.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Glaser's Integral Identity on `(0, +∞)` -/

private lemma integrableOn_inv_sub_sq_add_sq_aux {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hC : 0 < C) :
    IntegrableOn (fun q : ℝ ↦ 1 / ((b * q - a / q) ^ 2 + C ^ 2)) (Set.Ioi 0) := by
  let Q₀ : ℝ := max 1 (Real.sqrt (2 * a / b) + 1)
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQ₀_ge1 : 1 ≤ Q₀ := le_max_left _ _
  have hQ₀_gt : Real.sqrt (2 * a / b) < Q₀ := by
    linarith [le_max_right 1 (Real.sqrt (2 * a / b) + 1)]
  rw [← Set.Ioc_union_Ioi_eq_Ioi hQ₀_pos.le]
  have hcont : ContinuousOn (fun q : ℝ ↦ 1 / ((b * q - a / q) ^ 2 + C ^ 2)) (Set.Ioi 0) := by
    refine ContinuousOn.div continuousOn_const ?_ fun q _ ↦ by positivity
    refine ContinuousOn.add ?_ continuousOn_const
    exact ((continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.div continuousOn_id fun q hq ↦ (Set.mem_Ioi.mp hq).ne')).pow 2
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := 1 / C ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun q _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hC)
      (by linarith [sq_nonneg (b * q - a / q)])
  · have hdom : IntegrableOn (fun q : ℝ ↦ (8 / b ^ 2) * (1 + q ^ 2)⁻¹) (Set.Ioi Q₀) :=
      (integrable_inv_one_add_sq.const_mul (8 / b ^ 2)).integrableOn
    refine hdom.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi hQ₀_pos.le)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun q hq ↦ ?_)
    have hq_gt : Q₀ < q := Set.mem_Ioi.mp hq
    have hq1 : 1 ≤ q := (hQ₀_ge1.trans hq_gt.le)
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hq_sq : 2 * a / b ≤ q ^ 2 := by
      have hsqrt_le : Real.sqrt (2 * a / b) ≤ q := hQ₀_gt.le.trans hq_gt.le
      calc 2 * a / b = (Real.sqrt (2 * a / b)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ q ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * a / b)]) hsqrt_le
    have ha_le : a / q ≤ (b / 2) * q := by
      rw [div_le_iff₀ hq_pos]
      have h1 : 2 * a ≤ b * q ^ 2 := by rw [mul_comm b]; exact (div_le_iff₀ hb).mp hq_sq
      nlinarith
    have hdiff_ge : (b / 2) * q ≤ b * q - a / q := by linarith
    have hden_ge : (b ^ 2 / 8) * (1 + q ^ 2) ≤ (b * q - a / q) ^ 2 + C ^ 2 := by
      have h1q : 1 + q ^ 2 ≤ 2 * q ^ 2 := by nlinarith
      have hsq : ((b / 2) * q) ^ 2 ≤ (b * q - a / q) ^ 2 :=
        sq_le_sq' (by linarith [mul_pos (half_pos hb) hq_pos]) hdiff_ge
      have hbc : 0 ≤ C ^ 2 := sq_nonneg C
      calc (b ^ 2 / 8) * (1 + q ^ 2) ≤ (b ^ 2 / 8) * (2 * q ^ 2) := by gcongr
        _ = ((b / 2) * q) ^ 2 := by ring
        _ ≤ (b * q - a / q) ^ 2 + C ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc 1 / ((b * q - a / q) ^ 2 + C ^ 2)
        ≤ 1 / ((b ^ 2 / 8) * (1 + q ^ 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
      _ = (8 / b ^ 2) * (1 + q ^ 2)⁻¹ := by
          rw [one_div, mul_inv, inv_div]

/-- Integrability of the Glaser integrand `q ↦ 1 / ((b q - a / q)² + C²)` on `(0, ∞)`. -/
theorem integrableOn_inv_sub_sq_add_sq {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C) :
    IntegrableOn (fun q : ℝ ↦ 1 / ((b * q - a / q) ^ 2 + C ^ 2)) (Set.Ioi 0) :=
  integrableOn_inv_sub_sq_add_sq_aux ha hb hC

private lemma integrableOn_div_sq_mul_inv_sub_sq_add_sq {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 < C) :
    IntegrableOn (fun q : ℝ ↦ (a / q ^ 2) * (1 / ((b * q - a / q) ^ 2 + C ^ 2))) (Set.Ioi 0) := by
  let q₁ : ℝ := min 1 (Real.sqrt (a / (2 * b)))
  have hq₁_pos : 0 < q₁ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hq₁_le1 : q₁ ≤ Real.sqrt (a / (2 * b)) := min_le_right _ _
  have hcont : ContinuousOn
      (fun q : ℝ ↦ (a / q ^ 2) * (1 / ((b * q - a / q) ^ 2 + C ^ 2))) (Set.Ioi 0) := by
    refine ContinuousOn.mul (continuousOn_const.div (continuousOn_pow 2) fun q hq ↦
      pow_ne_zero 2 (Set.mem_Ioi.mp hq).ne') ?_
    refine ContinuousOn.div continuousOn_const ?_ fun q _ ↦ by positivity
    refine ContinuousOn.add ?_ continuousOn_const
    exact ((continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.div continuousOn_id fun q hq ↦ (Set.mem_Ioi.mp hq).ne')).pow 2
  rw [← Set.Ioc_union_Ioi_eq_Ioi hq₁_pos.le]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := 4 / a) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq ↦ ?_)
    have hq_pos : 0 < q := hq.1
    have hq_le : q ≤ q₁ := hq.2
    have hq_sq : q ^ 2 ≤ a / (2 * b) := by
      have h1 : q ≤ Real.sqrt (a / (2 * b)) := hq_le.trans hq₁_le1
      calc q ^ 2 ≤ (Real.sqrt (a / (2 * b))) ^ 2 := sq_le_sq' (by linarith) h1
        _ = a / (2 * b) := Real.sq_sqrt (by positivity)
    have hbq_le : b * q ≤ a / (2 * q) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * b * q ^ 2 ≤ a := by nlinarith [(le_div_iff₀ (by positivity)).mp hq_sq]
      nlinarith
    have hsub_ge : a / (2 * q) ≤ a / q - b * q := by
      have : a / q - a / (2 * q) = a / (2 * q) := by field_simp [hq_pos.ne']; ring
      linarith
    have hden_ge : a ^ 2 / (4 * q ^ 2) ≤ (b * q - a / q) ^ 2 + C ^ 2 := by
      have h1 : (a / (2 * q)) ^ 2 = a ^ 2 / (4 * q ^ 2) := by ring
      have h2 : (a / q - b * q) ^ 2 = (b * q - a / q) ^ 2 := by ring
      have hsq : (a / (2 * q)) ^ 2 ≤ (a / q - b * q) ^ 2 :=
        sq_le_sq' (by linarith [div_pos ha (by positivity : 0 < 2 * q)]) hsub_ge
      linarith [sq_nonneg C]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (a / q ^ 2) * (1 / ((b * q - a / q) ^ 2 + C ^ 2))
        ≤ (a / q ^ 2) * (1 / (a ^ 2 / (4 * q ^ 2))) := by
          gcongr
      _ = 4 / a := by field_simp [ha.ne', hq_pos.ne']
  · refine ((integrableOn_inv_sub_sq_add_sq ha.le hb hC).mono_set
        (Set.Ioi_subset_Ioi hq₁_pos.le) |>.const_mul (a / q₁ ^ 2)).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi hq₁_pos.le)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun q hq ↦ ?_)
    have hq_gt : q₁ < q := Set.mem_Ioi.mp hq
    have hq_sq : q₁ ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith) hq_gt.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have ha_le : a / q ^ 2 ≤ a / q₁ ^ 2 :=
      div_le_div_of_nonneg_left ha.le (sq_pos_of_pos hq₁_pos) hq_sq
    gcongr

private lemma integral_glaser_case_zero {b C : ℝ} (hb : 0 < b) (hC : 0 < C) :
    ∫ q in Set.Ioi (0 : ℝ), 1 / ((b * q) ^ 2 + C ^ 2) = Real.pi / (2 * b * C) := by
  let F : ℝ → ℝ := fun q ↦ Real.arctan (b * q / C) / (b * C)
  have hderiv : ∀ q : ℝ, HasDerivAt F (1 / ((b * q) ^ 2 + C ^ 2)) q := fun q ↦ by
    have hin : HasDerivAt (fun x : ℝ ↦ b * x / C) (b / C) q := by
      simpa using (((hasDerivAt_id q).const_mul b).div_const C)
    refine (((Real.hasDerivAt_arctan _).comp q hin).div_const (b * C)).congr_deriv ?_
    have hden1 : (1 + (b * q / C) ^ 2) ≠ 0 := by positivity
    have hden2 : (b * q) ^ 2 + C ^ 2 ≠ 0 := by positivity
    field_simp [hb.ne', hC.ne', hden1, hden2]; ring
  have htop : Tendsto F atTop (𝓝 (Real.pi / (2 * b * C))) := by
    have harg : Tendsto (fun q : ℝ ↦ b * q / C) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro M
      filter_upwards [eventually_ge_atTop (C * M / b)] with q hq
      have h1 : C * M ≤ b * q := by rw [mul_comm b]; exact (div_le_iff₀ hb).mp hq
      exact (le_div_iff₀ hC).mpr (by linarith)
    have harctan : Tendsto (fun q : ℝ ↦ Real.arctan (b * q / C)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
    have hdiv := harctan.div_const (b * C)
    rwa [show Real.pi / 2 / (b * C) = Real.pi / (2 * b * C) by ring] at hdiv
  have hint := integrableOn_inv_sub_sq_add_sq le_rfl hb hC
  simp only [zero_div, sub_zero] at hint
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    (hderiv 0).continuousAt.continuousWithinAt (fun q _ ↦ hderiv q) hint htop
  simpa [F] using h

/-- **Glaser's integral identity**: for `0 ≤ a`, `0 < b`, and `0 < C`,
`∫ q in Ioi 0, 1 / ((b q - a / q)² + C²) = π / (2 b C)`. -/
theorem integral_inv_sub_sq_add_sq {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C) :
    ∫ q in Set.Ioi (0 : ℝ), 1 / ((b * q - a / q) ^ 2 + C ^ 2) = Real.pi / (2 * b * C) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using integral_glaser_case_zero hb hC
  · let g : ℝ → ℝ := fun q ↦ 1 / ((b * q - a / q) ^ 2 + C ^ 2)
    let h : ℝ → ℝ := fun q ↦ (a / q ^ 2) * g q
    have hg_int : IntegrableOn g (Set.Ioi 0) := integrableOn_inv_sub_sq_add_sq ha hb hC
    have hh_int : IntegrableOn h (Set.Ioi 0) :=
      integrableOn_div_sq_mul_inv_sub_sq_add_sq ha_pos hb hC
    let φ : ℝ → ℝ := fun t ↦ (a / b) / t
    have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext y; constructor
      · rintro ⟨t, ht, rfl⟩; exact div_pos (div_pos ha_pos hb) ht
      · intro hy; refine ⟨(a / b) / y, div_pos (div_pos ha_pos hb) hy, ?_⟩
        dsimp [φ]; field_simp [hb.ne', hy.ne']
    have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      dsimp [φ] at heq
      have h1 : a / b ≠ 0 := (div_pos ha_pos hb).ne'
      rw [div_eq_div_iff (Set.mem_Ioi.mp ht₁).ne' (Set.mem_Ioi.mp ht₂).ne'] at heq
      exact mul_left_cancel₀ h1 heq.symm
    have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-(a / b) / t ^ 2) (Set.Ioi 0) t :=
      fun t ht ↦ by
        have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
        have hd : HasDerivAt (fun x : ℝ ↦ (a / b) / x) (-(a / b) / t ^ 2) t :=
          ((hasDerivAt_const t (a / b)).div (hasDerivAt_id' t) ht0).congr_deriv (by ring)
        exact hd.hasDerivWithinAt
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hφ_deriv hφ_inj g
    rw [hφ_img] at hsub
    have hcongr : EqOn (fun t : ℝ ↦ |-(a / b) / t ^ 2| • g (φ t))
        (fun t : ℝ ↦ (1 / b) * h t) (Set.Ioi 0) := fun t ht ↦ by
      have ht_pos : 0 < t := ht
      have hpow_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have habs : |-(a / b) / t ^ 2| = (a / b) / t ^ 2 := by
        rw [abs_div, abs_neg, abs_of_pos (div_pos ha_pos hb), abs_of_pos hpow_pos]
      have hg_sym : g (φ t) = g t := by
        dsimp only [g, φ]
        have heq : (b * ((a / b) / t) - a / ((a / b) / t)) ^ 2 = (b * t - a / t) ^ 2 := by
          have h1 : b * ((a / b) / t) - a / ((a / b) / t) = -(b * t - a / t) := by
            field_simp [hb.ne', ha_pos.ne', ht_pos.ne']; ring
          rw [h1, neg_sq]
        rw [heq]
      dsimp only [h]; rw [smul_eq_mul, habs, hg_sym]; ring
    have hb_int_g : b * ∫ q in Set.Ioi (0 : ℝ), g q = ∫ t in Set.Ioi (0 : ℝ), h t := by
      rw [hsub, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
      field_simp [hb.ne']
    let G : ℝ → ℝ := fun q ↦
      if q = 0 then -Real.pi / (2 * C) else (1 / C) * Real.arctan ((b * q - a / q) / C)
    have hG_deriv : ∀ q ∈ Set.Ioi (0 : ℝ), HasDerivAt G (b * g q + h q) q := fun q hq ↦ by
      have hq_pos : 0 < q := hq
      have hev : G =ᶠ[𝓝 q] fun x : ℝ ↦ (1 / C) * Real.arctan ((b * x - a / x) / C) := by
        filter_upwards [Ioi_mem_nhds hq_pos] with x hx
        simp [G, (Set.mem_Ioi.mp hx).ne']
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hlin : HasDerivAt (fun x : ℝ ↦ b * x) b q := by simpa using (hasDerivAt_id q).const_mul b
      have hinv : HasDerivAt (fun x : ℝ ↦ a / x) (-a / q ^ 2) q :=
        ((hasDerivAt_const q a).div (hasDerivAt_id' q) hq_pos.ne').congr_deriv (by ring)
      have hin : HasDerivAt (fun x : ℝ ↦ (b * x - a / x) / C) ((b + a / q ^ 2) / C) q :=
        ((hlin.sub hinv).div_const C).congr_deriv (by ring)
      refine (((Real.hasDerivAt_arctan _).comp q hin).const_mul (1 / C)).congr_deriv ?_
      dsimp only [g, h]
      have hden1 : 1 + ((b * q - a / q) / C) ^ 2 ≠ 0 := by positivity
      have hden2 : (b * q - a / q) ^ 2 + C ^ 2 ≠ 0 := by positivity
      field_simp [hC.ne', hq_pos.ne', hden1, hden2]; ring
    have hG_cont : ContinuousWithinAt G (Set.Ici 0) 0 := by
      refine continuousWithinAt_Ioi_iff_Ici.mp ?_
      have hG0 : G 0 = -Real.pi / (2 * C) := by simp [G]
      rw [ContinuousWithinAt, hG0]
      have hlim_arg : Tendsto (fun q : ℝ ↦ (b * q - a / q) / C) (𝓝[>] 0) atBot := by
        rw [Filter.tendsto_atBot]; intro M
        let K : ℝ := b + max (-C * M) 1
        have hK_pos : 0 < K := by positivity
        filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos ha_pos hK_pos))] with q hq
        have hq_pos : 0 < q := hq.1
        have hq_lt1 : q < 1 := hq.2.trans_le (min_le_left _ _)
        have hq_lt2 : q < a / K := hq.2.trans_le (min_le_right _ _)
        have hbq : b * q < b := by nlinarith
        have haq : K < a / q :=
          (lt_div_iff₀ hq_pos).mpr (by nlinarith [(lt_div_iff₀ hK_pos).mp hq_lt2])
        have hsub_lt : b * q - a / q < C * M := by linarith [le_max_left (-C * M) 1]
        exact (div_le_iff₀ hC).mpr (by linarith [hsub_lt])
      have hlim := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        hlim_arg).const_mul (1 / C)
      rw [show (1 / C) * (-(Real.pi / 2)) = -Real.pi / (2 * C) by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp [G, (Set.mem_Ioi.mp hq).ne']
    have hG_top : Tendsto G atTop (𝓝 (Real.pi / (2 * C))) := by
      have hlim_arg : Tendsto (fun q : ℝ ↦ (b * q - a / q) / C) atTop atTop := by
        rw [Filter.tendsto_atTop]; intro M
        let R : ℝ := max 1 ((C * M + a) / b + 1)
        filter_upwards [eventually_ge_atTop R] with q hq
        have hq1 : 1 ≤ q := (le_max_left _ _).trans hq
        have hq2 : (C * M + a) / b + 1 ≤ q := (le_max_right _ _).trans hq
        have haq : a / q ≤ a := div_le_self ha_pos.le hq1
        have hbq : C * M + a ≤ b * q := by
          nlinarith [(div_le_iff₀ hb).mp (by linarith : (C * M + a) / b ≤ q)]
        exact (le_div_iff₀ hC).mpr (by linarith)
      have hlim := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        hlim_arg).const_mul (1 / C)
      rw [show (1 / C) * (Real.pi / 2) = Real.pi / (2 * C) by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      simp [G, hq.ne']
    have htot := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
      hG_cont hG_deriv ((hg_int.const_mul b).add hh_int) hG_top
    rw [integral_add (hg_int.const_mul b) hh_int, integral_const_mul, hb_int_g] at htot
    simp only [G, ↓reduceIte] at htot
    have h2b : 2 * b * ∫ q in Set.Ioi (0 : ℝ), g q = Real.pi / C := by
      calc 2 * b * ∫ q in Set.Ioi (0 : ℝ), g q
          = (∫ q in Set.Ioi (0 : ℝ), h q) + ∫ q in Set.Ioi (0 : ℝ), h q := by linarith
        _ = Real.pi / (2 * C) - -Real.pi / (2 * C) := htot
        _ = Real.pi / C := by ring
    have h2b_pos : 0 < 2 * b := by positivity
    calc ∫ q in Set.Ioi (0 : ℝ), g q
        = (2 * b * ∫ q in Set.Ioi (0 : ℝ), g q) / (2 * b) := by field_simp [h2b_pos.ne']
      _ = (Real.pi / C) / (2 * b) := by rw [h2b]
      _ = Real.pi / (2 * b * C) := by ring

/-! ### 2. Glaser Upper Bounds on `-Ψ_ξ''(z) = -∫ q, psiMainSecondIntegrand ξ z q` -/

private lemma integral_even_eq_two_mul_IoiG {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ q : ℝ, f (-q) = f q) :
    ∫ q : ℝ, f q = 2 * ∫ q in Set.Ioi (0 : ℝ), f q := by
  have hadd := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf
  have hneg_iic : ∫ q in Set.Iic (0 : ℝ), f q = ∫ q in Set.Ioi (0 : ℝ), f q := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) f
    simp only [neg_zero] at hcomp; rw [← hcomp]
    exact setIntegral_congr_fun measurableSet_Iic fun q _ ↦ (heven q).symm
  rw [Set.compl_Iic, hneg_iic] at hadd; linarith

private lemma neg_psiMainSecondIntegrand_eq_glaser {ξ z q : ℝ} (hz : z < 0) (hq : q ≠ 0) :
    let b : ℝ := Real.exp (ξ ^ 2 / 4) / (-z);
    -psiMainSecondIntegrand ξ z q =
      (1 / (Real.pi * z ^ 2)) * (1 / (((b * Real.exp (q ^ 2) - ξ / 2) / q) ^ 2 + 1)) := by
  intro b
  let E : ℝ := Real.exp (-q ^ 2 - ξ ^ 2 / 4)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_sq : E ^ 2 = Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) := by
    dsimp only [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hk : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)) =
      (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) * (E : ℂ) := by
    have hE_eq : (E : ℂ) = Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)) := by
      dsimp only [E]
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [← hE_eq]
    push_cast; ring
  have hre : (1 - (z : ℂ) * ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
      Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)))).re = 1 + z * (ξ / 2) * E := by
    rw [hk]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (1 - (z : ℂ) * ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
      Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)))).im = -z * q * E := by
    rw [hk]
    simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hbE : b * Real.exp (q ^ 2) = 1 / ((-z) * E) := by
    dsimp only [b, E]
    rw [show (-q ^ 2 - ξ ^ 2 / 4 : ℝ) = -(q ^ 2 + ξ ^ 2 / 4) by ring, Real.exp_neg,
      Real.exp_add]
    field_simp [hz.ne, (Real.exp_pos (q ^ 2)).ne', (Real.exp_pos (ξ ^ 2 / 4)).ne']
  have hns : Complex.normSq (1 - (z : ℂ) * ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
      Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)))) =
      z ^ 2 * q ^ 2 * E ^ 2 * (((b * Real.exp (q ^ 2) - ξ / 2) / q) ^ 2 + 1) := by
    rw [Complex.normSq_apply, hre, him, hbE]
    field_simp [hz.ne, hq, hE_pos.ne']
    ring
  rw [psiMainSecondIntegrand_apply, neg_div, neg_neg, ← hE_sq, hns]
  have hden_pos : 0 < ((b * Real.exp (q ^ 2) - ξ / 2) / q) ^ 2 + 1 := by positivity
  field_simp [Real.pi_ne_zero, hz.ne, hq, hE_pos.ne', hden_pos.ne']

/-- Glaser bound for `z ≤ zCrit ξ` (`ξ > 0`):
`-∫ q, psiMainSecondIntegrand ξ z q ≤ exp(-ξ² / 4) / (-z)`. -/
theorem neg_integral_psiMainSecondIntegrand_le_of_le_zCrit {ξ z : ℝ} (hξ : 0 < ξ)
    (hz : z ≤ zCrit ξ) :
    -∫ q : ℝ, psiMainSecondIntegrand ξ z q ≤ Real.exp (-ξ ^ 2 / 4) / (-z) := by
  have hz_neg : z < 0 := hz.trans_lt (zCrit_neg hξ)
  let s : ℝ := -z
  have hs_pos : 0 < s := neg_pos.mpr hz_neg
  let b : ℝ := Real.exp (ξ ^ 2 / 4) / s
  have hb_pos : 0 < b := by positivity
  have hs_ge : (2 / ξ) * Real.exp (ξ ^ 2 / 4) ≤ s := by
    rw [zCrit_apply] at hz; dsimp [s]; linarith
  have hb_le : b ≤ ξ / 2 := by
    dsimp [b]
    rw [div_le_iff₀ hs_pos]
    calc Real.exp (ξ ^ 2 / 4) = (ξ / 2) * ((2 / ξ) * Real.exp (ξ ^ 2 / 4)) := by
          field_simp [hξ.ne']
      _ ≤ (ξ / 2) * s := mul_le_mul_of_nonneg_left hs_ge (half_pos hξ).le
  let R : ℝ := ξ / (2 * b)
  have hR_ge : 1 ≤ R := (one_le_div (by positivity)).mpr (by linarith)
  let r : ℝ := Real.log R
  have hr_nn : 0 ≤ r := Real.log_nonneg hR_ge
  let a : ℝ := b * r
  have ha_nn : 0 ≤ a := mul_nonneg hb_pos.le hr_nn
  have hexp_r : b * Real.exp r = ξ / 2 := by
    dsimp only [r]; rw [Real.exp_log (by positivity)]; dsimp only [R]; field_simp [hb_pos.ne']
  have hpt : ∀ q ∈ Set.Ioi (0 : ℝ), -psiMainSecondIntegrand ξ z q ≤
      (1 / (Real.pi * z ^ 2)) * (1 / ((b * q - a / q) ^ 2 + 1 ^ 2)) := by
    intro q hq
    have hq_pos : 0 < q := hq
    rw [neg_psiMainSecondIntegrand_eq_glaser hz_neg hq_pos.ne']
    have hsq_ge : (b * q - a / q) ^ 2 ≤ ((b * Real.exp (q ^ 2) - ξ / 2) / q) ^ 2 := by
      have hlin_rw : b * q - a / q = b * (q ^ 2 - r) / q := by
        dsimp only [a]; field_simp [hq_pos.ne']
      have hdiff_rw : b * Real.exp (q ^ 2) - ξ / 2 =
          b * Real.exp r * (Real.exp (q ^ 2 - r) - 1) := by
        rw [← hexp_r, mul_sub, mul_one, mul_assoc, ← Real.exp_add, add_sub_cancel]
      have hdiff_rw2 : ξ / 2 - b * Real.exp (q ^ 2) =
          b * Real.exp (q ^ 2) * (Real.exp (r - q ^ 2) - 1) := by
        rw [← hexp_r, mul_sub, mul_one, mul_assoc, ← Real.exp_add, add_sub_cancel]
      rcases le_or_gt r (q ^ 2) with hqr | hqr
      · have hexp_ge : q ^ 2 - r ≤ Real.exp (q ^ 2 - r) - 1 := by
          linarith [Real.add_one_le_exp (q ^ 2 - r)]
        have h1 : b * (q ^ 2 - r) ≤ b * Real.exp (q ^ 2) - ξ / 2 := by
          rw [hdiff_rw]
          have hR_le : 1 ≤ Real.exp r := Real.one_le_exp hr_nn
          calc b * (q ^ 2 - r) = b * 1 * (q ^ 2 - r) := by ring
            _ ≤ b * Real.exp r * (q ^ 2 - r) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le hb_pos.le)
                  (sub_nonneg.mpr hqr)
            _ ≤ b * Real.exp r * (Real.exp (q ^ 2 - r) - 1) :=
                mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        have hdiv : (b * q - a / q) ≤ (b * Real.exp (q ^ 2) - ξ / 2) / q := by
          rw [hlin_rw]; exact div_le_div_of_nonneg_right h1 hq_pos.le
        have hnn : 0 ≤ b * q - a / q := by
          rw [hlin_rw]; exact div_nonneg (mul_nonneg hb_pos.le (sub_nonneg.mpr hqr)) hq_pos.le
        exact sq_le_sq' (by linarith) hdiv
      · have hexp_ge : r - q ^ 2 ≤ Real.exp (r - q ^ 2) - 1 := by
          linarith [Real.add_one_le_exp (r - q ^ 2)]
        have h1 : b * (r - q ^ 2) ≤ ξ / 2 - b * Real.exp (q ^ 2) := by
          rw [hdiff_rw2]
          have hq_exp : 1 ≤ Real.exp (q ^ 2) := Real.one_le_exp (sq_nonneg q)
          calc b * (r - q ^ 2) = b * 1 * (r - q ^ 2) := by ring
            _ ≤ b * Real.exp (q ^ 2) * (r - q ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_exp hb_pos.le)
                  (sub_nonneg.mpr hqr.le)
            _ ≤ b * Real.exp (q ^ 2) * (Real.exp (r - q ^ 2) - 1) :=
                mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        have hdiv : -(b * q - a / q) ≤ -((b * Real.exp (q ^ 2) - ξ / 2) / q) := by
          rw [hlin_rw, ← neg_div, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
        have hnn : 0 ≤ -(b * q - a / q) := by
          rw [hlin_rw, show -(b * (q ^ 2 - r) / q) = b * (r - q ^ 2) / q by ring]
          exact div_nonneg (mul_nonneg hb_pos.le (sub_nonneg.mpr hqr.le)) hq_pos.le
        rw [← neg_sq (b * q - a / q), ← neg_sq ((b * Real.exp (q ^ 2) - ξ / 2) / q)]
        exact sq_le_sq' (by linarith) hdiv
    rw [one_pow]
    gcongr
  have hint_f := (integrable_psiMainSecondIntegrand ξ z).neg
  have hint_g := (integrableOn_inv_sub_sq_add_sq ha_nn hb_pos zero_lt_one).const_mul
    (1 / (Real.pi * z ^ 2))
  have hmono := setIntegral_mono_on hint_f.integrableOn hint_g measurableSet_Ioi hpt
  dsimp only [Pi.neg_apply] at hmono
  rw [integral_const_mul, integral_inv_sub_sq_add_sq ha_nn hb_pos zero_lt_one] at hmono
  have heven : -∫ q : ℝ, psiMainSecondIntegrand ξ z q =
      2 * ∫ q in Set.Ioi (0 : ℝ), -psiMainSecondIntegrand ξ z q := by
    rw [← integral_neg]
    exact integral_even_eq_two_mul_IoiG hint_f fun q ↦ by simp only [psiMainSecondIntegrand_neg_q]
  have hval : 2 * ((1 / (Real.pi * z ^ 2)) * (Real.pi / (2 * b * 1))) =
      Real.exp (-ξ ^ 2 / 4) / (-z) := by
    dsimp only [b, s]
    rw [show -ξ ^ 2 / 4 = -(ξ ^ 2 / 4) by ring, Real.exp_neg]
    field_simp [Real.pi_ne_zero, hz_neg.ne, (Real.exp_pos (ξ ^ 2 / 4)).ne']
  linarith

/-- Strict bound `-∫ q, psiMainSecondIntegrand ξ z q < 4 / (ξ z²)` for `ξ > 0` and
`2 * zCrit ξ < z ≤ zCrit ξ`. -/
theorem neg_integral_psiMainSecondIntegrand_lt_four_div {ξ z : ℝ} (hξ : 0 < ξ)
    (hz1 : 2 * zCrit ξ < z) (hz2 : z ≤ zCrit ξ) :
    -∫ q : ℝ, psiMainSecondIntegrand ξ z q < 4 / (ξ * z ^ 2) := by
  have hz_neg : z < 0 := hz2.trans_lt (zCrit_neg hξ)
  have hle := neg_integral_psiMainSecondIntegrand_le_of_le_zCrit hξ hz2
  have hneg_lt : -z < (4 / ξ) * Real.exp (ξ ^ 2 / 4) := by
    rw [zCrit_apply] at hz1
    have hmul : 2 * (-(2 / ξ) * Real.exp (ξ ^ 2 / 4)) = -((4 / ξ) * Real.exp (ξ ^ 2 / 4)) := by
      ring
    linarith
  have hnum : (-z) * Real.exp (-ξ ^ 2 / 4) < 4 / ξ := by
    calc (-z) * Real.exp (-ξ ^ 2 / 4)
        < ((4 / ξ) * Real.exp (ξ ^ 2 / 4)) * Real.exp (-ξ ^ 2 / 4) := by gcongr
      _ = 4 / ξ := by
          rw [mul_assoc, ← Real.exp_add, show ξ ^ 2 / 4 + -ξ ^ 2 / 4 = 0 by ring, Real.exp_zero,
            mul_one]
  have hfrac : Real.exp (-ξ ^ 2 / 4) / (-z) < 4 / (ξ * z ^ 2) := by
    have h1 : Real.exp (-ξ ^ 2 / 4) / (-z) = ((-z) * Real.exp (-ξ ^ 2 / 4)) / z ^ 2 := by
      field_simp [hz_neg.ne]
    rw [h1, show 4 / (ξ * z ^ 2) = (4 / ξ) / z ^ 2 by ring]
    exact div_lt_div_of_pos_right hnum (sq_pos_iff.mpr hz_neg.ne)
  exact hle.trans_lt hfrac

/-- Sharp Glaser upper bound on `zCrit ξ < z < 0` (`ξ > 0`):
`-∫ q, psiMainSecondIntegrand ξ z q ≤ 1 / (b * C * z²)` with `b = exp(ξ² / 4) / (-z)`,
`c = b - ξ / 2`, and `C = √(4 b c + 1)`. -/
theorem neg_integral_psiMainSecondIntegrand_le_inv_b_mul_C {ξ z : ℝ} (hξ : 0 < ξ)
    (hz1 : zCrit ξ < z) (hz2 : z < 0) :
    -∫ q : ℝ, psiMainSecondIntegrand ξ z q ≤
      1 / ((Real.exp (ξ ^ 2 / 4) / (-z)) *
        Real.sqrt (4 * (Real.exp (ξ ^ 2 / 4) / (-z)) *
          (Real.exp (ξ ^ 2 / 4) / (-z) - ξ / 2) + 1) * z ^ 2) := by
  let b : ℝ := Real.exp (ξ ^ 2 / 4) / (-z)
  let C : ℝ := Real.sqrt (4 * b * (b - ξ / 2) + 1)
  change -∫ q : ℝ, psiMainSecondIntegrand ξ z q ≤ 1 / (b * C * z ^ 2)
  have hs_pos : 0 < -z := neg_pos.mpr hz2
  have hb_pos : 0 < b := by positivity
  have hs_lt : -z < (2 / ξ) * Real.exp (ξ ^ 2 / 4) := by
    rw [zCrit_apply] at hz1; linarith
  have hb_gt : ξ / 2 < b := by
    dsimp only [b]
    rw [lt_div_iff₀ hs_pos]
    calc (ξ / 2) * (-z) < (ξ / 2) * ((2 / ξ) * Real.exp (ξ ^ 2 / 4)) := by gcongr
      _ = Real.exp (ξ ^ 2 / 4) := by field_simp [hξ.ne']
  let c : ℝ := b - ξ / 2
  have hc_pos : 0 < c := sub_pos.mpr hb_gt
  have h4bc : 0 < 4 * b * (b - ξ / 2) + 1 := by change 0 < 4 * b * c + 1; positivity
  have hC_pos : 0 < C := Real.sqrt_pos.mpr h4bc
  have hC_sq : C ^ 2 = 4 * b * c + 1 := Real.sq_sqrt h4bc.le
  have hpt : ∀ q ∈ Set.Ioi (0 : ℝ), -psiMainSecondIntegrand ξ z q ≤
      (1 / (Real.pi * z ^ 2)) * (1 / ((b * q - c / q) ^ 2 + C ^ 2)) := by
    intro q hq
    have hq_pos : 0 < q := hq
    rw [neg_psiMainSecondIntegrand_eq_glaser hz2 hq_pos.ne']
    have hexp_ge : 1 + q ^ 2 ≤ Real.exp (q ^ 2) := by linarith [Real.add_one_le_exp (q ^ 2)]
    have hlin_ge : b * q + c / q ≤ (b * Real.exp (q ^ 2) - ξ / 2) / q := by
      have h1 : b * (1 + q ^ 2) - ξ / 2 ≤ b * Real.exp (q ^ 2) - ξ / 2 := by gcongr
      have h2 : b * q ^ 2 + c = b * (1 + q ^ 2) - ξ / 2 := by dsimp [c]; ring
      have h3 : (b * q ^ 2 + c) / q = b * q + c / q := by field_simp [hq_pos.ne']
      rw [← h3]; exact div_le_div_of_nonneg_right (h2.trans_le h1) hq_pos.le
    have hsq_ge : (b * q + c / q) ^ 2 ≤ ((b * Real.exp (q ^ 2) - ξ / 2) / q) ^ 2 :=
      sq_le_sq' (by linarith [show 0 ≤ b * q + c / q by positivity]) hlin_ge
    have hid : (b * q + c / q) ^ 2 + 1 = (b * q - c / q) ^ 2 + C ^ 2 := by
      rw [hC_sq]; field_simp [hq_pos.ne']; ring
    have hden_le : (b * q - c / q) ^ 2 + C ^ 2 ≤ ((b * Real.exp (q ^ 2) - ξ / 2) / q) ^ 2 + 1 := by
      linarith [hsq_ge, hid]
    gcongr
  have hint_f := (integrable_psiMainSecondIntegrand ξ z).neg
  have hint_g := (integrableOn_inv_sub_sq_add_sq hc_pos.le hb_pos hC_pos).const_mul
    (1 / (Real.pi * z ^ 2))
  have hmono := setIntegral_mono_on hint_f.integrableOn hint_g measurableSet_Ioi hpt
  dsimp only [Pi.neg_apply] at hmono
  rw [integral_const_mul, integral_inv_sub_sq_add_sq hc_pos.le hb_pos hC_pos] at hmono
  have heven : -∫ q : ℝ, psiMainSecondIntegrand ξ z q =
      2 * ∫ q in Set.Ioi (0 : ℝ), -psiMainSecondIntegrand ξ z q := by
    rw [← integral_neg]
    exact integral_even_eq_two_mul_IoiG hint_f fun q ↦ by simp only [psiMainSecondIntegrand_neg_q]
  have hval : 2 * ((1 / (Real.pi * z ^ 2)) * (Real.pi / (2 * b * C))) = 1 / (b * C * z ^ 2) := by
    field_simp [Real.pi_ne_zero, hz2.ne, hb_pos.ne', hC_pos.ne']
  linarith

/-- Strict bound `-∫ q, psiMainSecondIntegrand ξ z q < 2 / (ξ z²)` for `ξ > 0` and
`zCrit ξ < z < 0`. -/
theorem neg_integral_psiMainSecondIntegrand_lt_two_div {ξ z : ℝ} (hξ : 0 < ξ)
    (hz1 : zCrit ξ < z) (hz2 : z < 0) :
    -∫ q : ℝ, psiMainSecondIntegrand ξ z q < 2 / (ξ * z ^ 2) := by
  have hs_pos : 0 < -z := neg_pos.mpr hz2
  have hs_lt : -z < (2 / ξ) * Real.exp (ξ ^ 2 / 4) := by
    rw [zCrit_apply] at hz1; linarith
  let b : ℝ := Real.exp (ξ ^ 2 / 4) / (-z)
  let C : ℝ := Real.sqrt (4 * b * (b - ξ / 2) + 1)
  have hb_gt : ξ / 2 < b := by
    dsimp only [b]; rw [lt_div_iff₀ hs_pos]
    calc (ξ / 2) * (-z) < (ξ / 2) * ((2 / ξ) * Real.exp (ξ ^ 2 / 4)) := by gcongr
      _ = Real.exp (ξ ^ 2 / 4) := by field_simp [hξ.ne']
  have hC_gt : 1 < C := by
    dsimp only [C]
    rw [Real.lt_sqrt zero_le_one]; nlinarith [sub_pos.mpr hb_gt]
  have hC_pos : 0 < C := zero_lt_one.trans hC_gt
  have hb_pos : 0 < b := (half_pos hξ).trans hb_gt
  have hbC_gt : ξ / 2 < b * C := by
    calc ξ / 2 < b := hb_gt
      _ = b * 1 := (mul_one b).symm
      _ < b * C := mul_lt_mul_of_pos_left hC_gt hb_pos
  have hz2_pos : 0 < z ^ 2 := sq_pos_iff.mpr hz2.ne
  have hinv : 1 / (b * C * z ^ 2) < 2 / (ξ * z ^ 2) := by
    rw [show 2 / (ξ * z ^ 2) = 1 / ((ξ / 2) * z ^ 2) by ring]
    exact div_lt_div_of_pos_left zero_lt_one (by positivity)
      (mul_lt_mul_of_pos_right hbC_gt hz2_pos)
  exact (neg_integral_psiMainSecondIntegrand_le_inv_b_mul_C hξ hz1 hz2).trans_lt hinv

/-! ### 3. Exact Second Derivatives `Δ_ℓ''(z)` and Combined Branch Second-Derivative Signs -/

private lemma hasDerivAt_deltaRootDeriv {ξ p : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (deltaRootDeriv ξ)
      (-(2 * (1 + 2 * p ^ 2)) / (ξ * Real.exp (-p ^ 2 + ξ ^ 2 / 4))) p := by
  have hfn : deltaRootDeriv ξ =
      fun x : ℝ ↦ -(2 / (ξ * Real.exp (ξ ^ 2 / 4))) * (x * Real.exp (x ^ 2)) := by
    funext x
    rw [deltaRootDeriv_apply, show -x ^ 2 + ξ ^ 2 / 4 = ξ ^ 2 / 4 - x ^ 2 by ring, Real.exp_sub]
    field_simp [hξ, (Real.exp_pos (ξ ^ 2 / 4)).ne', (Real.exp_pos (x ^ 2)).ne']
  rw [hfn]
  have hd : HasDerivAt (fun x : ℝ ↦ x * Real.exp (x ^ 2))
      ((1 + 2 * p ^ 2) * Real.exp (p ^ 2)) p :=
    ((hasDerivAt_id p).mul (hasDerivAt_pow 2 p).exp).congr_deriv (by simp; ring)
  refine (hd.const_mul (-(2 / (ξ * Real.exp (ξ ^ 2 / 4))))).congr_deriv ?_
  rw [show -p ^ 2 + ξ ^ 2 / 4 = ξ ^ 2 / 4 - p ^ 2 by ring, Real.exp_sub]
  field_simp [hξ, (Real.exp_pos (ξ ^ 2 / 4)).ne', (Real.exp_pos (p ^ 2)).ne']

private lemma hasDerivAt_deltaRootDeriv_comp_root {ξ z : ℝ} {g : ℝ → ℝ} (hξ : 0 < ξ) (hz : z ≠ 0)
    (hp : g z ≠ -ξ / 2) (hroot : branchCutLHS ξ z (g z) = 0)
    (hquad : 2 * (g z) ^ 2 + ξ * g z + 1 ≠ 0)
    (hg : HasDerivAt g (-(g z + ξ / 2) / (z * (2 * (g z) ^ 2 + ξ * g z + 1))) z) :
    HasDerivAt (fun y ↦ deltaRootDeriv ξ (g y))
      (-2 * (1 + 2 * (g z) ^ 2) / (ξ * z ^ 2 * (2 * (g z) ^ 2 + ξ * g z + 1))) z := by
  rw [branchCutLHS_apply] at hroot
  have hexp : Real.exp (-(g z) ^ 2 + ξ ^ 2 / 4) = -z * (g z + ξ / 2) := by linarith
  have hden : g z + ξ / 2 ≠ 0 := fun h ↦ hp (by linarith)
  refine ((hasDerivAt_deltaRootDeriv hξ.ne').comp z hg).congr_deriv ?_
  rw [hexp]
  have hprod_ne : ξ * (-z * (g z + ξ / 2)) * (z * (2 * (g z) ^ 2 + ξ * g z + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hξ.ne' (mul_ne_zero (neg_ne_zero.mpr hz) hden))
      (mul_ne_zero hz hquad)
  have hrhs_ne : ξ * z ^ 2 * (2 * (g z) ^ 2 + ξ * g z + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hξ.ne' (pow_ne_zero 2 hz)) hquad
  rw [div_mul_div_comm, div_eq_div_iff hprod_ne hrhs_ne]
  ring

private lemma two_div_add_deltaSecondDeriv_eq {ξ z p : ℝ} (hξ : ξ ≠ 0) (hz : z ≠ 0)
    (hquad : 2 * p ^ 2 + ξ * p + 1 ≠ 0) :
    2 / (ξ * z ^ 2) + (-2 * (1 + 2 * p ^ 2) / (ξ * z ^ 2 * (2 * p ^ 2 + ξ * p + 1))) =
      2 * p / (z ^ 2 * (2 * p ^ 2 + ξ * p + 1)) := by
  have hden1 : ξ * z ^ 2 ≠ 0 := mul_ne_zero hξ (pow_ne_zero 2 hz)
  have hden2 : ξ * z ^ 2 * (2 * p ^ 2 + ξ * p + 1) ≠ 0 := mul_ne_zero hden1 hquad
  have hden3 : z ^ 2 * (2 * p ^ 2 + ξ * p + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz) hquad
  rw [div_add_div _ _ hden1 hden2, div_eq_div_iff (mul_ne_zero hden1 hden2) hden3]
  ring

private lemma quad_factor_gb {ξ : ℝ} (hξ : xi1 < ξ) (p : ℝ) :
    2 * p ^ 2 + ξ * p + 1 =
      2 * (p - (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4) * (p - (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4) := by
  have hξsq : 8 < ξ ^ 2 := xi1_sq.symm.trans_lt (sq_lt_sq' (by linarith [xi1_pos]) hξ)
  have hs_sq : Real.sqrt (ξ ^ 2 - 8) ^ 2 = ξ ^ 2 - 8 := Real.sq_sqrt (by linarith)
  linear_combination (1 / 8 : ℝ) * hs_sq

private lemma quad_pos_branchRoot1_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) (hne : ξ < xi1 ∨ z ≠ zCrit1 ξ) :
    0 < 2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1 := by
  have h8 : 8 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1) =
      (4 * branchRoot1 ξ z + ξ) ^ 2 + (8 - ξ ^ 2) := by ring
  rcases hne with hlt | hne_z
  · have hξsq : ξ ^ 2 < 8 := (sq_lt_sq' (by linarith [xi1_pos]) hlt).trans_eq xi1_sq
    linarith [sq_nonneg (4 * branchRoot1 ξ z + ξ)]
  · have hspec := branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz
    have hξsq : ξ ^ 2 ≤ 8 := (sq_le_sq' (by linarith [xi1_pos]) hξ1).trans_eq xi1_sq
    rcases eq_or_lt_of_le hξ1 with rfl | hlt
    · by_contra hle; push Not at hle
      have h4 : 4 * branchRoot1 xi1 z + xi1 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [xi1_sq, sq_nonneg (4 * branchRoot1 xi1 z + xi1)])
      have hr := hspec.1; rw [branchCutLHS_apply] at hr
      have hp_eq : branchRoot1 xi1 z = -xi1 / 4 := by linarith
      have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hp_eq, show -(-xi1 / 4) ^ 2 + xi1 ^ 2 / 4 = 3 / 2 by
        linear_combination (3 / 16 : ℝ) * xi1_sq,
        show -xi1 / 4 + xi1 / 2 = xi1 / 4 by ring, xi1_def, hsqrt8] at hr
      exact hne_z (by rw [zCrit1_xi1]; linear_combination Real.sqrt 2 * hr - (z / 2) * hsq2)
    · have hξsq' : ξ ^ 2 < 8 := (sq_lt_sq' (by linarith [xi1_pos]) hlt).trans_eq xi1_sq
      linarith [sq_nonneg (4 * branchRoot1 ξ z + ξ)]

private lemma quad_pos_branchRoot1_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < 0) :
    0 < 2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1 := by
  have hord := turningPoints_ordered hξ
  have hspec := branchRoot1_spec_of_gt_xi1 hξ hz1.le hz2
  have hp_gt : (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < branchRoot1 ξ z := by
    refine lt_of_le_of_ne hspec.2 fun heq ↦ ?_
    have hp_val := branchCutProfile_turningPlus hξ; dsimp only at hp_val
    have hroot := hspec.1; rw [branchCutLHS_apply] at hroot
    rw [← heq] at hroot
    have hden : 0 < (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 + ξ / 2 := by linarith [hord.1, hord.2.1]
    have hexp : Real.exp (-((-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4) ^ 2 + ξ ^ 2 / 4) =
        -zCrit1 ξ * ((-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 + ξ / 2) := by
      rw [← hp_val, div_mul_cancel₀ _ hden.ne']
    linarith [show z * ((-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 + ξ / 2) =
      zCrit1 ξ * ((-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 + ξ / 2) by linarith,
      mul_lt_mul_of_pos_right hz1 hden]
  rw [quad_factor_gb hξ]
  nlinarith [sub_pos.mpr hp_gt,
    show 0 < branchRoot1 ξ z - (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 by linarith [hord.2.1]]

private lemma quad_neg_branchRoot2_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1 < 0 := by
  have hord := branchRoot_strict_order hξ hz1 hz2
  rw [quad_factor_gb hξ]
  nlinarith [sub_pos.mpr hord.2.2.1, sub_neg.mpr hord.2.2.2.1]

private lemma quad_pos_branchRoot3_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    0 < 2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1 := by
  have hord := turningPoints_ordered hξ
  have hspec := branchRoot3_spec_of_gt_xi1 hξ hz.le
  have hp_lt : branchRoot3 ξ z < (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 := by
    refine lt_of_le_of_ne hspec.2.2 fun heq ↦ ?_
    have hm_val := branchCutProfile_turningMinus hξ; dsimp only at hm_val
    have hroot := hspec.1; rw [branchCutLHS_apply] at hroot
    rw [heq] at hroot
    have hden : 0 < (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 + ξ / 2 := by linarith [hord.1]
    have hexp : Real.exp (-((-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4) ^ 2 + ξ ^ 2 / 4) =
        -zCrit2 ξ * ((-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 + ξ / 2) := by
      rw [← hm_val, div_mul_cancel₀ _ hden.ne']
    linarith [show z * ((-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 + ξ / 2) =
      zCrit2 ξ * ((-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 + ξ / 2) by linarith,
      mul_lt_mul_of_pos_right hz hden]
  rw [quad_factor_gb hξ]
  nlinarith [sub_neg.mpr hp_lt,
    show branchRoot3 ξ z - (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < 0 by linarith [hord.2.1]]

/-- Exact `z`-derivative of `deltaRootDeriv ξ (branchRoot1 ξ z)` for `0 < ξ ≤ xi1`, `z < 0`
(away from `(xi1, zCrit1 xi1)`). -/
theorem hasDerivAt_deltaRootDeriv_branchRoot1_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) (hne : ξ < xi1 ∨ z ≠ zCrit1 ξ) :
    HasDerivAt (fun y ↦ deltaRootDeriv ξ (branchRoot1 ξ y))
      (-2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
        (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z :=
  let hspec := branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz
  hasDerivAt_deltaRootDeriv_comp_root hξ0 hz.ne hspec.2.ne' hspec.1
    (quad_pos_branchRoot1_of_le_xi1 hξ0 hξ1 hz hne).ne'
    (hasDerivAt_branchRoot1_of_le_xi1 hξ0 hξ1 hz hne)

/-- Exact `z`-derivative of `deltaRootDeriv ξ (branchRoot1 ξ z)` for `ξ > xi1`,
`zCrit1 ξ < z < 0`. -/
theorem hasDerivAt_deltaRootDeriv_branchRoot1_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < 0) :
    HasDerivAt (fun y ↦ deltaRootDeriv ξ (branchRoot1 ξ y))
      (-2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
        (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z :=
  let hspec := branchRoot1_spec_of_gt_xi1 hξ hz1.le hz2
  hasDerivAt_deltaRootDeriv_comp_root (xi1_pos.trans hξ) hz2.ne
    (neg_half_lt_branchRoot1_of_gt_xi1 hξ hz1.le hz2).ne' hspec.1
    (quad_pos_branchRoot1_of_gt_xi1 hξ hz1 hz2).ne'
    (hasDerivAt_branchRoot1_of_gt_xi1 hξ hz1 hz2)

/-- Exact `z`-derivative of `deltaRootDeriv ξ (branchRoot2 ξ z)` for `ξ > xi1`,
`zCrit1 ξ < z < zCrit2 ξ`. -/
theorem hasDerivAt_deltaRootDeriv_branchRoot2_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    HasDerivAt (fun y ↦ deltaRootDeriv ξ (branchRoot2 ξ y))
      (-2 * (1 + 2 * (branchRoot2 ξ z) ^ 2) /
        (ξ * z ^ 2 * (2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1))) z :=
  let hspec := branchRoot2_spec_of_gt_xi1 hξ hz1.le hz2.le
  hasDerivAt_deltaRootDeriv_comp_root (xi1_pos.trans hξ) (hz2.trans (zCrit2_neg hξ)).ne
    (neg_half_lt_branchRoot2_of_gt_xi1 hξ hz1.le hz2.le).ne' hspec.1
    (quad_neg_branchRoot2_of_gt_xi1 hξ hz1 hz2).ne
    (hasDerivAt_branchRoot2_of_gt_xi1 hξ hz1 hz2)

/-- Exact `z`-derivative of `deltaRootDeriv ξ (branchRoot3 ξ z)` for `ξ > xi1`,
`z < zCrit2 ξ`. -/
theorem hasDerivAt_deltaRootDeriv_branchRoot3_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz : z < zCrit2 ξ) :
    HasDerivAt (fun y ↦ deltaRootDeriv ξ (branchRoot3 ξ y))
      (-2 * (1 + 2 * (branchRoot3 ξ z) ^ 2) /
        (ξ * z ^ 2 * (2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1))) z :=
  let hspec := branchRoot3_spec_of_gt_xi1 hξ hz.le
  hasDerivAt_deltaRootDeriv_comp_root (xi1_pos.trans hξ) (hz.trans (zCrit2_neg hξ)).ne
    hspec.2.1.ne' hspec.1 (quad_pos_branchRoot3_of_gt_xi1 hξ hz).ne'
    (hasDerivAt_branchRoot3_of_gt_xi1 hξ hz)

/-- Positivity `2 p² + ξ p + 2 > 0` along `p = branchRoot2 ξ z` when `z < zCrit ξ`. -/
private lemma two_sq_add_xi_mul_add_two_pos_of_lt_zCrit {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z ≤ zCrit2 ξ) (hzc : z < zCrit ξ) :
    0 < 2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 2 := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  set p := branchRoot2 ξ z
  have hspec := branchRoot2_spec_of_gt_xi1 hξ hz1.le hz2
  have hp_neg : p < 0 := hspec.2.2.trans_lt (turningPoints_ordered hξ).2.2
  have hp_gt : -ξ / 2 < p := neg_half_lt_branchRoot2_of_gt_xi1 hξ hz1.le hz2
  have hden_pos : 0 < p + ξ / 2 := by linarith
  have hroot := hspec.1; rw [branchCutLHS_apply] at hroot
  have hnegz : -z * (p + ξ / 2) = Real.exp (-p ^ 2 + ξ ^ 2 / 4) := by linarith
  have hzc_lt : -zCrit ξ < -z := neg_lt_neg hzc
  have hexp_gt : (2 / ξ) * Real.exp (ξ ^ 2 / 4) * (p + ξ / 2) < Real.exp (-p ^ 2 + ξ ^ 2 / 4) := by
    rw [← hnegz]; refine mul_lt_mul_of_pos_right ?_ hden_pos
    rw [zCrit_apply] at hzc_lt; linarith
  have hexp_gt' : 1 + 2 * p / ξ < Real.exp (-p ^ 2) := by
    have hsplit : Real.exp (-p ^ 2 + ξ ^ 2 / 4) = Real.exp (-p ^ 2) * Real.exp (ξ ^ 2 / 4) :=
      Real.exp_add _ _
    have h1 : ((2 / ξ) * (p + ξ / 2)) * Real.exp (ξ ^ 2 / 4) <
        Real.exp (-p ^ 2) * Real.exp (ξ ^ 2 / 4) := by
      linarith [hexp_gt, hsplit]
    have h2 : (2 / ξ) * (p + ξ / 2) < Real.exp (-p ^ 2) :=
      lt_of_mul_lt_mul_right h1 (Real.exp_pos (ξ ^ 2 / 4)).le
    rwa [show (2 / ξ) * (p + ξ / 2) = 1 + 2 * p / ξ by field_simp [hξ0.ne']; ring] at h2
  have hexp_le : Real.exp (-p ^ 2) ≤ (1 + p ^ 2)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (p ^ 2)])
  have hlt_inv : 1 + 2 * p / ξ < (1 + p ^ 2)⁻¹ := hexp_gt'.trans_le hexp_le
  have hmul : (1 + 2 * p / ξ) * (1 + p ^ 2) < 1 := by
    calc (1 + 2 * p / ξ) * (1 + p ^ 2) < (1 + p ^ 2)⁻¹ * (1 + p ^ 2) :=
          mul_lt_mul_of_pos_right hlt_inv (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hmul_xi : (ξ + 2 * p) * (1 + p ^ 2) < ξ := by
    have h1 := mul_lt_mul_of_pos_left hmul hξ0
    rwa [show ξ * ((1 + 2 * p / ξ) * (1 + p ^ 2)) = (ξ + 2 * p) * (1 + p ^ 2) by
      field_simp [hξ0.ne'], mul_one] at h1
  have hprod_neg : p * (2 * p ^ 2 + ξ * p + 2) < 0 := by nlinarith
  exact pos_of_mul_neg_right hprod_neg hp_neg.le

/-- Strict negativity `B₁''(z) < 0` on `z < zCrit ξ` when `0 < ξ ≤ xi1`
(away from `(xi1, zCrit1 xi1)`). -/
theorem second_deriv_psiBranch1_neg_of_lt_zCrit_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < zCrit ξ) (hne : ξ < xi1 ∨ z ≠ zCrit1 ξ) :
    deriv (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot1 ξ y)) z < 0 := by
  have hz_neg : z < 0 := hz.trans (zCrit_neg hξ0)
  have h1 := hasDerivAt_deriv_psiMainBranch_of_lt_zCrit hξ0 hz
  have h2 := hasDerivAt_deltaRootDeriv_branchRoot1_of_le_xi1 hξ0 hξ1 hz_neg hne
  have hsum : HasDerivAt (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot1 ξ y))
      ((2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z :=
    h1.add h2
  rw [hsum.deriv,
    show (2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1)) =
      (∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        (2 / (ξ * z ^ 2) + -2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) by ring]
  have hquad := quad_pos_branchRoot1_of_le_xi1 hξ0 hξ1 hz_neg hne
  rw [two_div_add_deltaSecondDeriv_eq hξ0.ne' hz_neg.ne hquad.ne']
  have hp_neg : branchRoot1 ξ z < 0 := branchRoot1_neg_of_lt_zCrit hξ0 (Or.inl hξ1) hz
  have hint_neg : ∫ q : ℝ, psiMainSecondIntegrand ξ z q < 0 :=
    integral_psiMainSecondIntegrand_neg ξ z
  have hterm_neg : 2 * branchRoot1 ξ z /
      (z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos (sq_pos_iff.mpr hz_neg.ne) hquad)
  linarith

/-- Strict negativity `B₁''(z) < 0` on `(zCrit1 ξ, zCrit ξ)` when `ξ > xi1`. -/
theorem second_deriv_psiBranch1_neg_of_Ioo_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit ξ) :
    deriv (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot1 ξ y)) z < 0 := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hz_neg : z < 0 := hz2.trans (zCrit_neg hξ0)
  have h1 := hasDerivAt_deriv_psiMainBranch_of_lt_zCrit hξ0 hz2
  have h2 := hasDerivAt_deltaRootDeriv_branchRoot1_of_gt_xi1 hξ hz1 hz_neg
  have hsum : HasDerivAt (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot1 ξ y))
      ((2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z :=
    h1.add h2
  rw [hsum.deriv,
    show (2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1)) =
      (∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        (2 / (ξ * z ^ 2) + -2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) by ring]
  have hquad := quad_pos_branchRoot1_of_gt_xi1 hξ hz1 hz_neg
  rw [two_div_add_deltaSecondDeriv_eq hξ0.ne' hz_neg.ne hquad.ne']
  have hp_neg : branchRoot1 ξ z < 0 := branchRoot1_neg_of_lt_zCrit hξ0 (Or.inr hz1.le) hz2
  have hint_neg : ∫ q : ℝ, psiMainSecondIntegrand ξ z q < 0 :=
    integral_psiMainSecondIntegrand_neg ξ z
  have hterm_neg : 2 * branchRoot1 ξ z /
      (z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos (sq_pos_iff.mpr hz_neg.ne) hquad)
  linarith

/-- Strict positivity `B₂''(z) > 0` on `z ∈ (zCrit1 ξ, min (zCrit ξ) (zCrit2 ξ))` for
`ξ > xi1`. -/
theorem second_deriv_psiBranch2_pos_of_lt_zCrit {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) (hzc : z < zCrit ξ) :
    0 < deriv (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot2 ξ y)) z := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hz_neg : z < 0 := hzc.trans (zCrit_neg hξ0)
  have h1 := hasDerivAt_deriv_psiMainBranch_of_lt_zCrit hξ0 hzc
  have h2 := hasDerivAt_deltaRootDeriv_branchRoot2_of_gt_xi1 hξ hz1 hz2
  have hsum : HasDerivAt (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot2 ξ y))
      ((2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot2 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1))) z :=
    h1.add h2
  rw [hsum.deriv,
    show (2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot2 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1)) =
      (2 / (ξ * z ^ 2) + -2 * (1 + 2 * (branchRoot2 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1))) -
        (-∫ q : ℝ, psiMainSecondIntegrand ξ z q) by ring]
  have hquad := quad_neg_branchRoot2_of_gt_xi1 hξ hz1 hz2
  rw [two_div_add_deltaSecondDeriv_eq hξ0.ne' hz_neg.ne hquad.ne]
  have hglaser := neg_integral_psiMainSecondIntegrand_lt_four_div hξ0
    ((two_mul_zCrit_lt_zCrit1 hξ).trans hz1) hzc.le
  have hpos_p2 := two_sq_add_xi_mul_add_two_pos_of_lt_zCrit hξ hz1 hz2.le hzc
  set p := branchRoot2 ξ z
  have hp_sq : 0 ≤ p ^ 2 := sq_nonneg p
  have h4p : 0 < 4 * p ^ 2 + ξ * p + 2 := by linarith
  have hlt : 4 / (ξ * z ^ 2) < 2 * p / (z ^ 2 * (2 * p ^ 2 + ξ * p + 1)) := by
    have hden_neg : ξ * z ^ 2 * (2 * p ^ 2 + ξ * p + 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hξ0 (sq_pos_iff.mpr hz_neg.ne)) hquad
    have hnum_lt : 4 * (2 * p ^ 2 + ξ * p + 1) > 2 * ξ * p := by linarith
    have hmul_gt : 4 * (2 * p ^ 2 + ξ * p + 1) * z ^ 2 > 2 * ξ * p * z ^ 2 :=
      mul_lt_mul_of_pos_right hnum_lt (sq_pos_iff.mpr hz_neg.ne)
    have h1 : 4 / (ξ * z ^ 2) - 2 * p / (z ^ 2 * (2 * p ^ 2 + ξ * p + 1)) =
        (4 * (2 * p ^ 2 + ξ * p + 1) - 2 * ξ * p) /
          (ξ * z ^ 2 * (2 * p ^ 2 + ξ * p + 1)) := by
      have hd1 : ξ * z ^ 2 ≠ 0 := mul_ne_zero hξ0.ne' (pow_ne_zero 2 hz_neg.ne)
      have hd2 : z ^ 2 * (2 * p ^ 2 + ξ * p + 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hz_neg.ne) hquad.ne
      have hd3 : ξ * z ^ 2 * (2 * p ^ 2 + ξ * p + 1) ≠ 0 := mul_ne_zero hd1 hquad.ne
      rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
      ring
    have h2 : (4 * (2 * p ^ 2 + ξ * p + 1) - 2 * ξ * p) /
        (ξ * z ^ 2 * (2 * p ^ 2 + ξ * p + 1)) < 0 :=
      div_neg_of_pos_of_neg (by linarith) hden_neg
    linarith
  linarith

/-- Strict positivity `B₂''(z) > 0` on `(zCrit ξ, zCrit2 ξ)` for `ξ > xi2`. -/
theorem second_deriv_psiBranch2_pos_of_gt_zCrit {ξ z : ℝ} (hξ : xi2 < ξ)
    (hz1 : zCrit ξ < z) (hz2 : z < zCrit2 ξ) :
    0 < deriv (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot2 ξ y) -
      deltaRootDeriv ξ (branchRoot1 ξ y)) z := by
  have hξ1 : xi1 < ξ := xi2_gt_xi1.trans hξ
  have hξ0 : 0 < ξ := xi1_pos.trans hξ1
  have hz_neg : z < 0 := hz2.trans (zCrit2_neg hξ1)
  have hzc1 : zCrit1 ξ < z := (zCrit1_lt_zCrit hξ1).trans hz1
  have h1 := hasDerivAt_deriv_psiMainBranch_of_gt_zCrit hξ0 hz1
  have h2 := hasDerivAt_deltaRootDeriv_branchRoot2_of_gt_xi1 hξ1 hzc1 hz2
  have h3 := hasDerivAt_deltaRootDeriv_branchRoot1_of_gt_xi1 hξ1 hzc1 hz_neg
  have hsum : HasDerivAt (fun y ↦ deriv (psiMainBranch ξ) y +
        deltaRootDeriv ξ (branchRoot2 ξ y) - deltaRootDeriv ξ (branchRoot1 ξ y))
      ((∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot2 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1)) -
        -2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z :=
    (h1.add h2).sub h3
  rw [hsum.deriv]
  set p₁ := branchRoot1 ξ z
  set p₂ := branchRoot2 ξ z
  have hq1 := quad_pos_branchRoot1_of_gt_xi1 hξ1 hzc1 hz_neg
  have hq2 := quad_neg_branchRoot2_of_gt_xi1 hξ1 hzc1 hz2
  have hterm2_pos : 0 < -2 * (1 + 2 * p₂ ^ 2) / (ξ * z ^ 2 * (2 * p₂ ^ 2 + ξ * p₂ + 1)) :=
    div_pos_of_neg_of_neg (by nlinarith [sq_nonneg p₂])
      (mul_neg_of_pos_of_neg (mul_pos hξ0 (sq_pos_iff.mpr hz_neg.ne)) hq2)
  have hp1_pos : 0 < p₁ := branchRoot1_pos_of_zCrit_lt hξ0 hz1 hz_neg
  have hspec1 := branchRoot1_spec_of_gt_xi1 hξ1 hzc1.le hz_neg
  have hr1 := hspec1.1; rw [branchCutLHS_apply] at hr1
  have hs_pos : 0 < -z := neg_pos.mpr hz_neg
  let b : ℝ := Real.exp (ξ ^ 2 / 4) / (-z)
  let C : ℝ := Real.sqrt (4 * b * (b - ξ / 2) + 1)
  have hb_eq : b = (p₁ + ξ / 2) * Real.exp (p₁ ^ 2) := by
    have hnz : -z * (p₁ + ξ / 2) = Real.exp (-p₁ ^ 2 + ξ ^ 2 / 4) := by linarith
    have hexp_eq : Real.exp (ξ ^ 2 / 4) = (-z) * (p₁ + ξ / 2) * Real.exp (p₁ ^ 2) := by
      calc Real.exp (ξ ^ 2 / 4)
          = Real.exp (-p₁ ^ 2 + ξ ^ 2 / 4) * Real.exp (p₁ ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
        _ = (-z * (p₁ + ξ / 2)) * Real.exp (p₁ ^ 2) := by rw [hnz]
        _ = (-z) * (p₁ + ξ / 2) * Real.exp (p₁ ^ 2) := by ring
    dsimp only [b]
    rw [hexp_eq, mul_assoc, mul_div_cancel_left₀ _ hs_pos.ne']
  have hb_lo1 : (p₁ + ξ / 2) * (1 + p₁ ^ 2) ≤ b := by
    rw [hb_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (p₁ ^ 2)]) (by positivity)
  have hc_lo : p₁ + (ξ / 2) * p₁ ^ 2 ≤ b - ξ / 2 := by
    have hp3 : 0 ≤ p₁ ^ 3 := pow_nonneg hp1_pos.le 3
    linarith [show (p₁ + ξ / 2) * (1 + p₁ ^ 2) = ξ / 2 + p₁ + (ξ / 2) * p₁ ^ 2 + p₁ ^ 3 by ring]
  have hb_gt : ξ / 2 < b := by
    have h1 : 0 < p₁ + (ξ / 2) * p₁ ^ 2 := by positivity
    linarith
  have hC_lo : 1 + ξ * p₁ ≤ C := by
    dsimp only [C]
    refine Real.le_sqrt_of_sq_le ?_
    have hc_nn : 0 ≤ b - ξ / 2 := sub_nonneg.mpr hb_gt.le
    calc (1 + ξ * p₁) ^ 2 = 2 * ξ * (p₁ + (ξ / 2) * p₁ ^ 2) + 1 := by ring
      _ ≤ 2 * ξ * (b - ξ / 2) + 1 := by gcongr
      _ ≤ 4 * b * (b - ξ / 2) + 1 := by nlinarith
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) hC_lo
  have hglaser := neg_integral_psiMainSecondIntegrand_le_inv_b_mul_C hξ0 hz1 hz_neg
  change -∫ q : ℝ, psiMainSecondIntegrand ξ z q ≤ 1 / (b * C * z ^ 2) at hglaser
  have hcmp : 1 / (b * C * z ^ 2) <
      -(-2 * (1 + 2 * p₁ ^ 2) / (ξ * z ^ 2 * (2 * p₁ ^ 2 + ξ * p₁ + 1))) := by
    have hrew_rhs : -(-2 * (1 + 2 * p₁ ^ 2) / (ξ * z ^ 2 * (2 * p₁ ^ 2 + ξ * p₁ + 1))) =
        2 * (1 + 2 * p₁ ^ 2) / (ξ * z ^ 2 * (2 * p₁ ^ 2 + ξ * p₁ + 1)) := by ring
    rw [hrew_rhs]
    have hprod_lt : ξ * (2 * p₁ ^ 2 + ξ * p₁ + 1) < (1 + 2 * p₁ ^ 2) * (2 * b) * C := by
      have h1 : ξ * (2 * p₁ ^ 2 + ξ * p₁ + 1) < (1 + 2 * p₁ ^ 2) * ξ * (1 + ξ * p₁) := by
        have hp3 : 0 < 2 * ξ ^ 2 * p₁ ^ 3 := by positivity
        linarith [show (1 + 2 * p₁ ^ 2) * ξ * (1 + ξ * p₁) =
          ξ * (2 * p₁ ^ 2 + ξ * p₁ + 1) + 2 * ξ ^ 2 * p₁ ^ 3 by ring]
      have h2 : (1 + 2 * p₁ ^ 2) * ξ * (1 + ξ * p₁) ≤ (1 + 2 * p₁ ^ 2) * (2 * b) * C := by
        have h12 : (1 + 2 * p₁ ^ 2) * ξ ≤ (1 + 2 * p₁ ^ 2) * (2 * b) := by
          gcongr; linarith
        exact mul_le_mul h12 hC_lo (by positivity) (by positivity)
      exact h1.trans_le h2
    have hb_pos : 0 < b := lt_trans (half_pos hξ0) hb_gt
    have hz2_pos : 0 < z ^ 2 := sq_pos_iff.mpr hz_neg.ne
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul_z : ξ * (2 * p₁ ^ 2 + ξ * p₁ + 1) * z ^ 2 <
        (1 + 2 * p₁ ^ 2) * (2 * b) * C * z ^ 2 :=
      mul_lt_mul_of_pos_right hprod_lt hz2_pos
    linarith
  linarith

/-- Strict negativity `B₃''(z) < 0` on `z < min (zCrit ξ) (zCrit2 ξ)` for `ξ > xi1`. -/
theorem second_deriv_psiBranch3_neg_of_lt_zCrit {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz2 : z < zCrit2 ξ) (hzc : z < zCrit ξ) :
    deriv (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot3 ξ y)) z < 0 := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hz_neg : z < 0 := hzc.trans (zCrit_neg hξ0)
  have h1 := hasDerivAt_deriv_psiMainBranch_of_lt_zCrit hξ0 hzc
  have h2 := hasDerivAt_deltaRootDeriv_branchRoot3_of_gt_xi1 hξ hz2
  have hsum : HasDerivAt (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot3 ξ y))
      ((2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot3 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1))) z :=
    h1.add h2
  rw [hsum.deriv,
    show (2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot3 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1)) =
      (∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        (2 / (ξ * z ^ 2) + -2 * (1 + 2 * (branchRoot3 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1))) by ring]
  have hquad := quad_pos_branchRoot3_of_gt_xi1 hξ hz2
  rw [two_div_add_deltaSecondDeriv_eq hξ0.ne' hz_neg.ne hquad.ne']
  have hspec := branchRoot3_spec_of_gt_xi1 hξ hz2.le
  have hp_neg : branchRoot3 ξ z < 0 :=
    hspec.2.2.trans_lt ((turningPoints_ordered hξ).2.1.trans (turningPoints_ordered hξ).2.2)
  have hint_neg : ∫ q : ℝ, psiMainSecondIntegrand ξ z q < 0 :=
    integral_psiMainSecondIntegrand_neg ξ z
  have hterm_neg : 2 * branchRoot3 ξ z /
      (z ^ 2 * (2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos (sq_pos_iff.mpr hz_neg.ne) hquad)
  linarith

/-- Strict negativity `B₃''(z) < 0` on `(zCrit ξ, zCrit2 ξ)` for `ξ > xi2`. -/
theorem second_deriv_psiBranch3_neg_of_gt_zCrit {ξ z : ℝ} (hξ : xi2 < ξ)
    (hz1 : zCrit ξ < z) (hz2 : z < zCrit2 ξ) :
    deriv (fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot3 ξ y) -
      deltaRootDeriv ξ (branchRoot1 ξ y)) z < 0 := by
  have hξ1 : xi1 < ξ := xi2_gt_xi1.trans hξ
  have hξ0 : 0 < ξ := xi1_pos.trans hξ1
  have hz_neg : z < 0 := hz2.trans (zCrit2_neg hξ1)
  have hzc1 : zCrit1 ξ < z := (zCrit1_lt_zCrit hξ1).trans hz1
  have h1 := hasDerivAt_deriv_psiMainBranch_of_gt_zCrit hξ0 hz1
  have h2 := hasDerivAt_deltaRootDeriv_branchRoot3_of_gt_xi1 hξ1 hz2
  have h3 := hasDerivAt_deltaRootDeriv_branchRoot1_of_gt_xi1 hξ1 hzc1 hz_neg
  have hsum : HasDerivAt (fun y ↦ deriv (psiMainBranch ξ) y +
        deltaRootDeriv ξ (branchRoot3 ξ y) - deltaRootDeriv ξ (branchRoot1 ξ y))
      ((∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * (branchRoot3 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1)) -
        -2 * (1 + 2 * (branchRoot1 ξ z) ^ 2) /
          (ξ * z ^ 2 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z :=
    (h1.add h2).sub h3
  rw [hsum.deriv]
  set p₁ := branchRoot1 ξ z
  set p₃ := branchRoot3 ξ z
  have hq1 := quad_pos_branchRoot1_of_gt_xi1 hξ1 hzc1 hz_neg
  have hq3 := quad_pos_branchRoot3_of_gt_xi1 hξ1 hz2
  have hp1_pos : 0 < p₁ := branchRoot1_pos_of_zCrit_lt hξ0 hz1 hz_neg
  have hspec3 := branchRoot3_spec_of_gt_xi1 hξ1 hz2.le
  have hp3_neg : p₃ < 0 :=
    hspec3.2.2.trans_lt ((turningPoints_ordered hξ1).2.1.trans (turningPoints_ordered hξ1).2.2)
  have hrew : (∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        -2 * (1 + 2 * p₃ ^ 2) / (ξ * z ^ 2 * (2 * p₃ ^ 2 + ξ * p₃ + 1)) -
        -2 * (1 + 2 * p₁ ^ 2) / (ξ * z ^ 2 * (2 * p₁ ^ 2 + ξ * p₁ + 1)) =
      (∫ q : ℝ, psiMainSecondIntegrand ξ z q) +
        (2 / (ξ * z ^ 2) + -2 * (1 + 2 * p₃ ^ 2) / (ξ * z ^ 2 * (2 * p₃ ^ 2 + ξ * p₃ + 1))) -
        (2 / (ξ * z ^ 2) + -2 * (1 + 2 * p₁ ^ 2) / (ξ * z ^ 2 * (2 * p₁ ^ 2 + ξ * p₁ + 1))) := by
    ring
  rw [hrew, two_div_add_deltaSecondDeriv_eq hξ0.ne' hz_neg.ne hq3.ne',
    two_div_add_deltaSecondDeriv_eq hξ0.ne' hz_neg.ne hq1.ne']
  have hint_neg : ∫ q : ℝ, psiMainSecondIntegrand ξ z q < 0 :=
    integral_psiMainSecondIntegrand_neg ξ z
  have hterm3_neg : 2 * p₃ / (z ^ 2 * (2 * p₃ ^ 2 + ξ * p₃ + 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos (sq_pos_iff.mpr hz_neg.ne) hq3)
  have hterm1_pos : 0 < 2 * p₁ / (z ^ 2 * (2 * p₁ ^ 2 + ξ * p₁ + 1)) :=
    div_pos (by linarith) (mul_pos (sq_pos_iff.mpr hz_neg.ne) hq1)
  linarith

end Papers.arxiv_2307_15041
end
