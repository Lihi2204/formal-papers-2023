module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v4, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_10655.MellinResidues

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Small-`x` Density Asymptotics for the Second-Order Approximation (`arXiv:2306.10655v4`)

Rigorous saddle-point proof of **Corollary 5.2 (Eq. (5.6))** and concrete sign-change, zero, and
joint-inhabitation witnesses from Section 5 of N. S. Witte, *"An Infinite Product of the
Incomplete Beta Function-type Hypergeometric Function and its Probabilistic Origins"*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v4`, lines 1554--1586).

## Main declarations

- `mbIntegral2_isEquivalent_approxDensity2Asymp`: small-`x` asymptotic equivalence of
  the second-order Mellin--Barnes integral along any valid contour `c < min a (1 - b)`.
- `approxDensity2_isEquivalent_approxDensity2Asymp`: **Corollary 5.2 (Eq. (5.6))**,
  `approxDensity2 α γ ~[nhdsWithin 0 (Set.Ioi 0)] approxDensity2Asymp α γ`.
- Concrete witnesses (lines 1580--1586):
  `tendsto_approxDensity2Asymp_half_two`,
  `approxDensity2Asymp_half_eight_ninths_neg`,
  `approxDensity2Asymp_quarter_four_pos`,
  `approxDensity2_isEquivalent_witness_quarter_nine`,
  `approxDensity2_isEquivalent_witness_four_ninths_nine_sixteenths`.

## Source correspondence

- `\label{2ndAsympDensity}` (Corollary 5.2, Eq. (5.6)):
  `mbIntegral2_isEquivalent_approxDensity2Asymp`,
  `approxDensity2_isEquivalent_approxDensity2Asymp`.
- Section 5 end / Figs. 1--4 (lines 1580--1586):
  `tendsto_approxDensity2Asymp_half_two`,
  `approxDensity2Asymp_half_eight_ninths_neg`,
  `approxDensity2Asymp_quarter_four_pos`,
  `approxDensity2_isEquivalent_witness_quarter_nine`,
  `approxDensity2_isEquivalent_witness_four_ninths_nine_sixteenths`.

## Formalization Notes

None for the formalized statements; the generic non-overlap and non-pole hypotheses tacit in
Section 5 are made explicit.
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Complex Real Filter Set Topology MeasureTheory Asymptotics

/-! ### 1. Saddle-Point Gamma Integral Bounds -/

section SaddlePointBounds

private lemma norm_cpow_neg_gamma_vertical {u γ σ v : ℝ} (hu : 0 < u) :
    ‖((u : ℂ) ^ (-(γ : ℂ) * ((σ : ℂ) + (v : ℂ) * Complex.I)))‖ = u ^ (-γ * σ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; congr 1; simp

private lemma phi_le_neg_sq_div_four {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 / 2) * Real.log (1 + u ^ 2) - u * Real.arctan u ≤ -(u ^ 2) / 4 := by
  let g : ℝ → ℝ := fun t ↦ Real.arctan t - t / 2
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t ↦ (1 + t ^ 2)⁻¹ - 1 / 2)
      (by fun_prop : Continuous g).continuousOn
      (fun t _ ↦ ((Real.hasDerivAt_arctan' t).sub ((hasDerivAt_id t).div_const 2)).hasDerivWithinAt)
      fun t ht ↦ ?_
    have h := mem_Ioo.mp (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht)
    have htsq : t ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hdiff : 1 / (1 + t ^ 2) - 1 / 2 = (1 - t ^ 2) / (2 * (1 + t ^ 2)) := by
      field_simp [hden.ne']; ring
    rw [← one_div, hdiff]
    exact div_nonneg (by linarith) (by positivity)
  have harctan_ge : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ≤ Real.arctan t := fun t ht ↦ by
    have h0 := hg_mono (left_mem_Icc.mpr zero_le_one) ht ht.1
    dsimp [g] at h0; simp only [Real.arctan_zero, zero_div, sub_zero] at h0; linarith
  let h : ℝ → ℝ := fun t ↦ (1 / 2) * Real.log (1 + t ^ 2) - t * Real.arctan t + t ^ 2 / 4
  have hh_anti : AntitoneOn h (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun t ↦ -Real.arctan t + t / 2)
      ((((continuous_const.mul ((continuous_const.add (continuous_pow 2)).log
        fun t ↦ show (1 : ℝ) + t ^ 2 ≠ 0 by positivity)).sub
        (continuous_id.mul Real.continuous_arctan)).add
        ((continuous_pow 2).div_const 4)).continuousOn)
      (fun t _ ↦ ?_)
      fun t ht ↦ by
        linarith [harctan_ge t (Ioo_subset_Icc_self (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht))]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * Real.log (1 + s ^ 2))
        ((1 / 2) * ((2 * t) / (1 + t ^ 2))) t := by
      have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      exact (hinner.log (by positivity)).const_mul (1 / 2)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * Real.arctan s)
        (1 * Real.arctan t + t * (1 + t ^ 2)⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_arctan' t)
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (2 * t / 4) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 4
    refine ((hd1.sub hd2).add hd3).congr_deriv ?_ |>.hasDerivWithinAt
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hle := hh_anti (left_mem_Icc.mpr zero_le_one) ⟨hu0, hu1⟩ hu0
  dsimp [h] at hle
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_one,
    mul_zero, Real.arctan_zero, sub_zero, zero_div] at hle
  linarith

private lemma phi_le_neg_div_four_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    (1 / 2) * Real.log (1 + u ^ 2) - u * Real.arctan u ≤ -u / 4 := by
  let h : ℝ → ℝ := fun t ↦ (1 / 2) * Real.log (1 + t ^ 2) - t * Real.arctan t + t / 2
  have hh_anti : AntitoneOn h (Ici (1 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (f' := fun t ↦ -Real.arctan t + 1 / 2)
      ((((continuous_const.mul ((continuous_const.add (continuous_pow 2)).log
        fun t ↦ show (1 : ℝ) + t ^ 2 ≠ 0 by positivity)).sub
        (continuous_id.mul Real.continuous_arctan)).add
        (continuous_id.div_const 2)).continuousOn)
      (fun t _ ↦ ?_)
      fun t ht ↦ by
        have ht1 : 1 ≤ t := (interior_Ici (a := (1 : ℝ)) ▸ ht).le
        have harc := Real.arctan_mono ht1
        rw [Real.arctan_one] at harc
        linarith [Real.two_le_pi]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * Real.log (1 + s ^ 2))
        ((1 / 2) * ((2 * t) / (1 + t ^ 2))) t := by
      have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      exact (hinner.log (by positivity)).const_mul (1 / 2)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * Real.arctan s)
        (1 * Real.arctan t + t * (1 + t ^ 2)⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_arctan' t)
    have hd3 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    refine ((hd1.sub hd2).add hd3).congr_deriv ?_ |>.hasDerivWithinAt
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hle := hh_anti (mem_Ici.mpr le_rfl) hu hu
  have h1 := phi_le_neg_sq_div_four (u := 1) zero_le_one le_rfl
  dsimp [h] at hle
  linarith

private lemma norm_Gamma_add_mul_I_uniform_bound {σ : ℝ} (hσ : 2 ≤ σ) (v : ℝ) :
    ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      Real.exp (Real.log (2 * Real.pi) / 2 + 1) * σ ^ (σ - 1 / 2) * Real.exp (-σ) *
        (if |v| ≤ σ then Real.exp (-v ^ 2 / (4 * σ)) else Real.exp (-|v| / 4)) := by
  rw [← Complex.norm_Gamma_add_abs_mul_I σ v]
  set t : ℝ := |v|
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have ht0 : 0 ≤ t := abs_nonneg v
  have hsre_eq : s.re = σ := by simp [s]
  have hs_re : 0 < s.re := by rw [hsre_eq]; linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; exact lt_irrefl _ hs_re
  have hs_arg_lt : |s.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re)
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith) hs0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hnorm_ge : σ ≤ ‖s‖ := hsre_eq ▸ Complex.re_le_norm s
  have h2_le : 2 / ‖s‖ ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hσ_ne : σ ≠ 0 := by linarith
  have hsarg_eq : s.arg = Real.arctan (t / σ) := by
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · simp only [s, ← ht_zero, ofReal_zero, zero_mul, add_zero, zero_div, Real.arctan_zero]
      exact Complex.arg_ofReal_of_nonneg (by linarith)
    · rw [Complex.arg_add_mul_I_of_pos ht_pos,
        show σ / t = (t / σ)⁻¹ by (field_simp [ht_pos.ne', hσ_ne]),
        Real.arctan_inv_of_pos (div_pos ht_pos (by linarith))]
      ring
  have hnorm_eq : Real.log ‖s‖ = Real.log σ + (1 / 2) * Real.log (1 + (t / σ) ^ 2) := by
    have hns : ‖s‖ = σ * Real.sqrt (1 + (t / σ) ^ 2) := by
      rw [Complex.norm_add_mul_I, show σ ^ 2 + t ^ 2 = σ ^ 2 * (1 + (t / σ) ^ 2) by
        field_simp [hσ_ne], Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq (by linarith)]
    rw [hns, Real.log_mul (by linarith) (by positivity), Real.log_sqrt (by positivity)]; ring
  have hphi_log : (σ - 1 / 2) * Real.log ‖s‖ - t * s.arg - σ ≤
      (σ - 1 / 2) * Real.log σ - σ +
        σ * ((1 / 2) * Real.log (1 + (t / σ) ^ 2) - (t / σ) * Real.arctan (t / σ)) := by
    have hlog_nn : 0 ≤ Real.log (1 + (t / σ) ^ 2) :=
      Real.log_nonneg (by linarith [sq_nonneg (t / σ)])
    rw [hnorm_eq, hsarg_eq]
    have hid : (σ - 1 / 2) * (Real.log σ + 1 / 2 * Real.log (1 + (t / σ) ^ 2)) -
        t * Real.arctan (t / σ) - σ =
        (σ - 1 / 2) * Real.log σ - σ +
          σ * (1 / 2 * Real.log (1 + (t / σ) ^ 2) - t / σ * Real.arctan (t / σ)) -
          1 / 4 * Real.log (1 + (t / σ) ^ 2) := by
      field_simp [hσ_ne]; ring
    linarith
  have hphi_bd : σ * ((1 / 2) * Real.log (1 + (t / σ) ^ 2) - (t / σ) * Real.arctan (t / σ)) ≤
      (if t ≤ σ then -v ^ 2 / (4 * σ) else -t / 4) := by
    rcases le_or_gt t σ with htσ | htσ
    · rw [ite_eq_left htσ]
      have hphi := phi_le_neg_sq_div_four (u := t / σ) (div_nonneg ht0 (by linarith))
        ((div_le_one (by linarith)).mpr htσ)
      have hmul := mul_le_mul_of_nonneg_left hphi (by linarith : 0 ≤ σ)
      have heq : σ * (-(t / σ) ^ 2 / 4) = -v ^ 2 / (4 * σ) := by
        dsimp [t]; rw [div_pow, sq_abs]; field_simp [hσ_ne]
      linarith
    · rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr htσ))]
      have hphi := phi_le_neg_div_four_of_one_le (u := t / σ)
        ((one_le_div (by linarith : 0 < σ)).mpr htσ.le)
      have hmul := mul_le_mul_of_nonneg_left hphi (by linarith : 0 ≤ σ)
      have heq : σ * (-(t / σ) / 4) = -t / 4 := by field_simp [hσ_ne]
      linarith
  have hst_hi := (abs_le.mp hst).2
  have hsim_eq : s.im = t := by simp [s]
  rw [hsre_eq, hsim_eq] at hst_hi
  have hlog_tot : Real.log ‖Complex.Gamma s‖ ≤
      (Real.log (2 * Real.pi) / 2 + 1) + (σ - 1 / 2) * Real.log σ + (-σ) +
        (if t ≤ σ then -v ^ 2 / (4 * σ) else -t / 4) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog_tot
  have hgn : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero fun n hn ↦ by
    have hre := congrArg Complex.re hn
    rw [hsre_eq, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.exp_log hgn, Real.exp_add, Real.exp_add, Real.exp_add,
    show Real.exp ((σ - 1 / 2) * Real.log σ) = σ ^ (σ - 1 / 2) by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]] at hexp
  split_ifs at hexp ⊢ with h <;> exact hexp

private lemma integral_norm_Gamma_vertical_le {σ : ℝ} (hσ : 2 ≤ σ) :
    ∫ v : ℝ, ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      Real.exp (Real.log (2 * Real.pi) / 2 + 1) * (2 * Real.sqrt Real.pi + 8) *
        σ ^ σ * Real.exp (-σ) := by
  let K : ℝ := Real.exp (Real.log (2 * Real.pi) / 2 + 1)
  have hint_gauss : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / (4 * σ))) := by
    rw [show (fun v : ℝ ↦ Real.exp (-v ^ 2 / (4 * σ))) =
      fun v : ℝ ↦ Real.exp (-(1 / (4 * σ)) * v ^ 2) by ext v; ring_nf]
    exact integrable_exp_neg_mul_sq (b := 1 / (4 * σ)) (by positivity)
  have hIoi_int : IntegrableOn (fun v : ℝ ↦ Real.exp (-v / 4)) (Ioi 0) := by
    have hG := Real.GammaIntegral_convergent (s := 1) one_pos
    simp only [sub_self, Real.rpow_zero, mul_one] at hG
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ Real.exp (-t)) 0
      (a := 1 / 4) (by positivity)).mpr (by simpa only [mul_zero] using hG)
    exact hcomp.congr_fun (fun v _ ↦ by dsimp only; congr 1; ring) measurableSet_Ioi
  have hint_exp : Integrable (fun v : ℝ ↦ Real.exp (-|v| / 4)) := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_, hIoi_int.congr_fun (fun v hv ↦ by rw [abs_of_pos hv]) measurableSet_Ioi⟩
    have hpres := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0) (f := fun v : ℝ ↦ Real.exp (-v / 4))
    rw [← hpres] at hIoi_int
    simp only [neg_preimage, neg_Ioi, neg_zero] at hIoi_int
    exact hIoi_int.congr_fun (fun v hv ↦ by simp only [Function.comp_apply, abs_of_neg hv])
      measurableSet_Iio
  have hI_gauss : ∫ v : ℝ, Real.exp (-v ^ 2 / (4 * σ)) = 2 * Real.sqrt Real.pi * Real.sqrt σ := by
    rw [show (fun v : ℝ ↦ Real.exp (-v ^ 2 / (4 * σ))) =
        fun v : ℝ ↦ Real.exp (-(1 / (4 * σ)) * v ^ 2) by ext v; ring_nf,
      integral_gaussian (1 / (4 * σ)),
      show Real.pi / (1 / (4 * σ)) = 2 ^ 2 * Real.pi * σ by (field_simp; norm_num),
      mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
    ring
  have hI_exp : ∫ v : ℝ, Real.exp (-|v| / 4) = 8 := by
    have hIoi : ∫ v in Ioi (0 : ℝ), Real.exp (-v / 4) = 4 := by
      have hc := integral_comp_mul_left_Ioi (fun t : ℝ ↦ Real.exp (-t)) 0 (b := 1 / 4)
        (by positivity)
      rw [mul_zero, integral_exp_neg_Ioi_zero] at hc
      have heq' : (fun x : ℝ ↦ Real.exp (-(1 / 4 * x))) = fun v : ℝ ↦ Real.exp (-v / 4) := by
        ext v; ring_nf
      rw [← heq', hc]; norm_num
    have hIic : ∫ v in Iic (0 : ℝ), Real.exp (-|v| / 4) = 4 := by
      have hpres := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun v : ℝ ↦ Real.exp (-v / 4)) (Ioi 0)
      rw [show (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 by ext v; simp] at hpres
      have hcongr : ∫ v in Iio (0 : ℝ), Real.exp (-|v| / 4) =
          ∫ v in Iio (0 : ℝ), Real.exp (- -v / 4) :=
        setIntegral_congr_fun measurableSet_Iio fun v (hv : v < 0) ↦ by rw [abs_of_neg hv]
      exact integral_Iic_eq_integral_Iio.trans (hcongr.trans (hpres.trans hIoi))
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_exp.integrableOn hint_exp.integrableOn,
      hIic, setIntegral_congr_fun measurableSet_Ioi (fun v (hv : 0 < v) ↦ by rw [abs_of_pos hv]),
      hIoi]
    norm_num
  have hpt : ∀ v : ℝ, ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (K * σ ^ (σ - 1 / 2) * Real.exp (-σ)) *
        (Real.exp (-v ^ 2 / (4 * σ)) + Real.exp (-|v| / 4)) := fun v ↦ by
    have h2 : (if |v| ≤ σ then Real.exp (-v ^ 2 / (4 * σ)) else Real.exp (-|v| / 4)) ≤
        Real.exp (-v ^ 2 / (4 * σ)) + Real.exp (-|v| / 4) := by
      split_ifs <;> linarith [Real.exp_pos (-v ^ 2 / (4 * σ)), Real.exp_pos (-|v| / 4)]
    exact (norm_Gamma_add_mul_I_uniform_bound hσ v).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hint_g : Integrable (fun v : ℝ ↦ ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖) :=
    (Complex.verticalIntegrable_Gamma (σ := σ) fun n h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]).norm
  have h1 := integral_mono hint_g ((hint_gauss.add hint_exp).const_mul _) hpt
  rw [integral_const_mul, show ((fun v : ℝ ↦ Real.exp (-v ^ 2 / (4 * σ))) +
      fun v : ℝ ↦ Real.exp (-|v| / 4)) =
      fun v : ℝ ↦ Real.exp (-v ^ 2 / (4 * σ)) + Real.exp (-|v| / 4) from rfl,
    integral_add hint_gauss hint_exp, hI_gauss, hI_exp] at h1
  have h8 : (8 : ℝ) ≤ 8 * Real.sqrt σ := by
    have := Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ σ); linarith
  have hrpow_eq : σ ^ (σ - 1 / 2) * Real.sqrt σ = σ ^ σ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith : 0 < σ)]; congr 1; ring
  calc ∫ v : ℝ, ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ (K * σ ^ (σ - 1 / 2) * Real.exp (-σ)) * (2 * Real.sqrt Real.pi * Real.sqrt σ + 8) := h1
    _ ≤ (K * σ ^ (σ - 1 / 2) * Real.exp (-σ)) *
          ((2 * Real.sqrt Real.pi + 8) * Real.sqrt σ) := by gcongr; nlinarith
    _ = K * (2 * Real.sqrt Real.pi + 8) * (σ ^ (σ - 1 / 2) * Real.sqrt σ) * Real.exp (-σ) := by
        ring
    _ = K * (2 * Real.sqrt Real.pi + 8) * σ ^ σ * Real.exp (-σ) := by rw [hrpow_eq]

private lemma exists_norm_ratio_sub_one_le (b : ℝ) :
    ∃ R₀ ≥ 1, ∃ C_R > 0, ∀ t : ℂ, 0 < (1 - t).re → R₀ ≤ (1 - t).re →
      ‖Complex.Gamma (1 + (b : ℂ) - t) * Complex.Gamma (1 - (b : ℂ) - t) /
          Complex.Gamma (1 - t) ^ 2 - 1‖ ≤ C_R / (1 - t).re := by
  obtain ⟨R₁, _, C₁, hC₁, hGR₁⟩ := Complex.exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_le
    (δ := Real.pi / 2) (by positivity) (half_lt_self Real.pi_pos) (b : ℂ)
  obtain ⟨R₂, _, C₂, hC₂, hGR₂⟩ := Complex.exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_le
    (δ := Real.pi / 2) (by positivity) (half_lt_self Real.pi_pos) (-(b : ℂ))
  let R₀ : ℝ := max 1 (max R₁ (max R₂ (max (2 * C₁) (2 * C₂))))
  let C_R : ℝ := C₁ + 2 * C₂
  refine ⟨R₀, le_max_left _ _, C_R, by positivity, fun t hre hR ↦ ?_⟩
  let s : ℂ := 1 - t
  have hs0 : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [s, zero_re] at this; linarith
  have hnorm_ge : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have harg : |s.arg| ≤ Real.pi - Real.pi / 2 :=
    le_of_lt (by linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)])
  have hR₁s : R₁ ≤ ‖s‖ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hR.trans hnorm_ge)
  have hR₂s : R₂ ≤ ‖s‖ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans
      (hR.trans hnorm_ge)
  have h2C₁ : 2 * C₁ ≤ ‖s‖ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _)))).trans (hR.trans hnorm_ge)
  have h2C₂ : 2 * C₂ ≤ ‖s‖ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _)))).trans (hR.trans hnorm_ge)
  have h1 := hGR₁ s harg hR₁s
  have h2 := hGR₂ s harg hR₂s
  let A : ℂ := Complex.Gamma (s + (b : ℂ)) / (Complex.Gamma s * s ^ (b : ℂ))
  let B : ℂ := Complex.Gamma (s + (-(b : ℂ))) / (Complex.Gamma s * s ^ (-(b : ℂ)))
  have hpow_mul : s ^ (b : ℂ) * s ^ (-(b : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hs0, add_neg_cancel, Complex.cpow_zero]
  have hR_eq : Complex.Gamma (1 + (b : ℂ) - t) * Complex.Gamma (1 - (b : ℂ) - t) /
      Complex.Gamma (1 - t) ^ 2 = A * B := by
    rw [show 1 + (b : ℂ) - t = s + (b : ℂ) by dsimp [s]; ring,
      show 1 - (b : ℂ) - t = s + (-(b : ℂ)) by dsimp [s]; ring,
      show (1 : ℂ) - t = s from rfl]
    dsimp [A, B]
    have heq : (Complex.Gamma s * s ^ (b : ℂ)) * (Complex.Gamma s * s ^ (-(b : ℂ))) =
        Complex.Gamma s ^ 2 := by
      calc (Complex.Gamma s * s ^ (b : ℂ)) * (Complex.Gamma s * s ^ (-(b : ℂ)))
          = Complex.Gamma s ^ 2 * (s ^ (b : ℂ) * s ^ (-(b : ℂ))) := by ring
        _ = Complex.Gamma s ^ 2 := by rw [hpow_mul, mul_one]
    rw [div_mul_div_comm, heq]
  have h1' : ‖A - 1‖ ≤ C₁ / ‖s‖ := by simpa [A] using h1
  have h2' : ‖B - 1‖ ≤ C₂ / ‖s‖ := by simpa [B] using h2
  have hA_le : ‖A - 1‖ ≤ C₁ / s.re := h1'.trans (div_le_div_of_nonneg_left hC₁.le hre hnorm_ge)
  have hB_le : ‖B - 1‖ ≤ C₂ / s.re := h2'.trans (div_le_div_of_nonneg_left hC₂.le hre hnorm_ge)
  have hA_half : ‖A - 1‖ ≤ 1 / 2 :=
    h1'.trans ((div_le_div_iff₀ (by linarith) two_pos).mpr (by linarith))
  have hsplit : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by ring
  rw [hR_eq, hsplit]
  calc ‖(A - 1) * (B - 1) + (A - 1) + (B - 1)‖
      ≤ ‖(A - 1) * (B - 1)‖ + ‖A - 1‖ + ‖B - 1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖A - 1‖ * ‖B - 1‖ + ‖A - 1‖ + ‖B - 1‖ := by rw [norm_mul]
    _ ≤ (1 / 2) * (C₂ / s.re) + C₁ / s.re + C₂ / s.re := by gcongr
    _ = (C₁ + (3 / 2) * C₂) / s.re := by ring
    _ ≤ (C₁ + 2 * C₂) / s.re := by gcongr; linarith

end SaddlePointBounds

/-! ### 2. Corollary 5.2 (`2ndAsympDensity`, Eq. (5.6)) -/

section Corollary52

/-- Small-`x` asymptotic equivalence of the second-order Mellin--Barnes integral along any valid
vertical contour `c < min ((1 - α)⁻¹) (1 - √α / ((1 - α) √γ))` (`0 ≤ α < 1`, `0 < γ`, and
`1 - b ∉ -ℕ`). -/
theorem mbIntegral2_isEquivalent_approxDensity2Asymp {α γ c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (hc1 : c < (1 - α)⁻¹)
    (hc2 : c < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ))
    (hb_nonint : ∀ k : ℕ, 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ) ≠ -(k : ℝ)) :
    (fun x : ℝ ↦ (mbIntegral2 α γ c x).re) ~[nhdsWithin 0 (Set.Ioi 0)]
      (approxDensity2Asymp α γ) := by
  let a : ℝ := (1 - α)⁻¹
  let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have ha_pos : 0 < a := inv_pos.mpr h1α_pos
  have ha_ge1 : 1 ≤ a := (one_le_inv₀ h1α_pos).mpr (by linarith)
  have hb_nn : 0 ≤ b := div_nonneg (Real.sqrt_nonneg α) (mul_nonneg h1α_pos.le (Real.sqrt_nonneg γ))
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
  have hGbp_pos : 0 < Real.Gamma (1 + b) := Real.Gamma_pos_of_pos (by linarith)
  have hGbm_ne : Real.Gamma (1 - b) ≠ 0 := Real.Gamma_ne_zero hb_nonint
  obtain ⟨R₀, hR₀_ge1, C_R, hC_R, hratio⟩ := exists_norm_ratio_sub_one_le b
  let K_stirl : ℝ := Real.exp (Real.log (2 * Real.pi) / 2 + 1) * (2 * Real.sqrt Real.pi + 8)
  let C_fin : ℝ := C_R / (2 * Real.pi) * K_stirl * Real.exp (a ^ 2)
  have hy_tend : Tendsto (fun x : ℝ ↦ ((1 - α) * x) ^ γ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 - α) * x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds
    have h2 : ContinuousAt (fun t : ℝ ↦ t ^ γ) 0 := Real.continuous_rpow_const hγ.le |>.continuousAt
    have hc_fn : ((fun t : ℝ ↦ t ^ γ) ∘ fun x : ℝ ↦ (1 - α) * x) =
        fun x : ℝ ↦ ((1 - α) * x) ^ γ := rfl
    simpa only [hc_fn, mul_zero, Real.zero_rpow hγ.ne'] using h2.tendsto.comp h1
  let y_bound : ℝ := min 1 (min (R₀⁻¹) (min ((|c| + 1)⁻¹) (|1 - b| + 1)⁻¹))
  have hy_bound_pos : 0 < y_bound := by positivity
  have hdiff_tend : Tendsto (fun x : ℝ ↦
      ((mbIntegral2 α γ c x).re - approxDensity2Asymp α γ x) / approxDensity2Asymp α γ x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hy_tend.const_mul C_fin)
    filter_upwards [self_mem_nhdsWithin, hy_tend.eventually_lt_const hy_bound_pos] with x hx hxy
    have hx_pos : 0 < x := hx
    set u : ℝ := (1 - α) * x
    have hu : 0 < u := mul_pos h1α_pos hx_pos
    set y : ℝ := u ^ γ
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hu γ
    have hy_le1 : y ≤ 1 := hxy.le.trans (min_le_left _ _)
    have hy_inv_R₀ : R₀ ≤ 1 / y := by
      have h1 : y ≤ R₀⁻¹ := hxy.le.trans (le_trans (min_le_right _ _) (min_le_left _ _))
      rwa [one_div, le_inv_comm₀ (by linarith) hy_pos]
    have hy_inv_c : |c| + 1 ≤ 1 / y := by
      have h1 : y ≤ (|c| + 1)⁻¹ := hxy.le.trans (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
      rwa [one_div, le_inv_comm₀ (by positivity) hy_pos]
    have hy_inv_b : |1 - b| + 1 ≤ 1 / y := by
      have h1 : y ≤ (|1 - b| + 1)⁻¹ := hxy.le.trans (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))
      rwa [one_div, le_inv_comm₀ (by positivity) hy_pos]
    set cy : ℝ := -(1 / y)
    have hcy_lt_c : cy < c := by linarith [neg_abs_le c]
    have hcy_lt_a : cy < a := by linarith
    have hcy_lt_b : cy < 1 - b := by linarith [neg_abs_le (1 - b)]
    have hshift : mbIntegral2 α γ c x = mbIntegral2 α γ cy x :=
      mbIntegral2_contour_shift hα1 hx_pos hc1 hc2 hcy_lt_a hcy_lt_b
    have hmb1 : (approxDensity2Asymp α γ x : ℂ) =
        mbIntegral1 α γ cy x / ((Real.Gamma (1 + b) : ℂ) * (Real.Gamma (1 - b) : ℂ)) := by
      rw [approxDensity2Asymp_eq_approxDensity1_div, Complex.ofReal_div, Complex.ofReal_mul,
        mbIntegral1_eq_approxDensity1 hα1 hx_pos hcy_lt_a]
    set σ : ℝ := a + 1 / y
    have hσ2 : 2 ≤ σ := by linarith [hy_inv_R₀]
    let f₁ : ℝ → ℂ := fun v ↦
      (u : ℂ) ^ (-(γ : ℂ) * ((cy : ℂ) + (v : ℂ) * Complex.I)) *
        (Complex.Gamma ((a : ℂ) - ((cy : ℂ) + (v : ℂ) * Complex.I)) /
          ((Real.Gamma a : ℂ) * (Real.Gamma (1 + b) : ℂ) * (Real.Gamma (1 - b) : ℂ)))
    let f₂ : ℝ → ℂ := fun v ↦ mbIntegrand2 α γ x ((cy : ℂ) + (v : ℂ) * Complex.I)
    have hint1 : Integrable f₁ := by
      have hG_int : Integrable (fun v : ℝ ↦
          Complex.Gamma (((σ : ℂ) + (v : ℂ) * Complex.I))) :=
        Complex.verticalIntegrable_Gamma (σ := σ) fun n h ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) n]
      have hG_neg : Integrable (fun v : ℝ ↦
          Complex.Gamma ((a : ℂ) - ((cy : ℂ) + (v : ℂ) * Complex.I))) := by
        refine hG_int.comp_neg.congr (Eventually.of_forall fun v ↦ ?_)
        dsimp only [Function.comp_apply, σ, cy]
        congr 1; push_cast; ring
      have hcont1 : Continuous f₁ := by
        rw [continuous_iff_continuousAt]
        intro v
        refine (((continuousAt_const.neg.mul (continuousAt_const.add
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))).mul
          (((Complex.differentiableAt_Gamma _ fun n hn ↦ by
            have hre := congrArg Complex.re hn
            simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Complex.sub_re,
              Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
              Complex.natCast_re] at hre
            linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt.comp
            (continuousAt_const.sub (continuousAt_const.add
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))).div_const _))
      refine ((hG_neg.norm.const_mul (u ^ (-γ * cy) /
          |Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b)|))).mono'
        hcont1.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
      dsimp only [f₁]
      rw [norm_mul, norm_cpow_neg_gamma_vertical hu, norm_div, norm_mul, norm_mul]
      simp_rw [Complex.norm_real, Real.norm_eq_abs]
      rw [← abs_mul, ← abs_mul]
      exact le_of_eq (by ring)
    have hint2 : Integrable f₂ :=
      integrable_mbIntegrand2_vertical_of_lt hα1 hx_pos hcy_lt_a hcy_lt_b
    have hmb1_eq : mbIntegral1 α γ cy x / ((Real.Gamma (1 + b) : ℂ) * (Real.Gamma (1 - b) : ℂ)) =
        ((γ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) *
          (Complex.I * ∫ v : ℝ, f₁ v) := by
      rw [mbIntegral1_def, show (1 - α)⁻¹ = a from rfl, Complex.Gamma_ofReal a]
      have hint_eq : (∫ v : ℝ, f₁ v) = (∫ v : ℝ,
          (((1 - α) * x : ℝ) : ℂ) ^ (-(γ : ℂ) * ((cy : ℂ) + (v : ℂ) * Complex.I)) *
            (Complex.Gamma ((a : ℂ) - ((cy : ℂ) + (v : ℂ) * Complex.I)) /
              (Real.Gamma a : ℂ))) /
          ((Real.Gamma (1 + b) : ℂ) * (Real.Gamma (1 - b) : ℂ)) := by
        rw [div_eq_mul_inv, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp [f₁, u]; ring
      rw [hint_eq]; ring
    have hdiff_eq : mbIntegral2 α γ c x - (approxDensity2Asymp α γ x : ℂ) =
        ((γ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) *
          (Complex.I * ∫ v : ℝ, (f₂ v - f₁ v)) := by
      rw [hshift, hmb1, mbIntegral2_def, hmb1_eq, integral_sub hint2 hint1]
      dsimp [f₂]; ring
    have hf_sub_pt : ∀ v : ℝ, ‖f₂ v - f₁ v‖ ≤
        (u ^ (-γ * cy) / (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|)) *
          (C_R * y) * ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ := fun v ↦ by
      let t : ℂ := (cy : ℂ) + (v : ℂ) * Complex.I
      have h1mt_re : (1 - t).re = 1 + 1 / y := by simp [t, cy]
      have hr : ‖Complex.Gamma (1 + (b : ℂ) - t) * Complex.Gamma (1 - (b : ℂ) - t) /
          Complex.Gamma (1 - t) ^ 2 - 1‖ ≤ C_R * y := by
        have h1 := hratio t (by rw [h1mt_re]; positivity)
          (by rw [h1mt_re]; linarith [hy_inv_R₀])
        refine h1.trans ?_
        rw [h1mt_re]
        calc C_R / (1 + 1 / y) ≤ C_R / (1 / y) :=
              div_le_div_of_nonneg_left hC_R.le (by positivity) (by linarith)
          _ = C_R * y := by rw [div_div_eq_mul_div, div_one]
      have hsub_eq : f₂ v - f₁ v =
          ((u : ℂ) ^ (-(γ : ℂ) * t) * (Complex.Gamma ((a : ℂ) - t) /
            ((Real.Gamma a : ℂ) * (Real.Gamma (1 + b) : ℂ) * (Real.Gamma (1 - b) : ℂ)))) *
          (Complex.Gamma (1 + (b : ℂ) - t) * Complex.Gamma (1 - (b : ℂ) - t) /
            Complex.Gamma (1 - t) ^ 2 - 1) := by
        dsimp [f₂, f₁, t]; rw [mbIntegrand2_def]; dsimp only
        rw [show (1 - α)⁻¹ = a from rfl,
          show Real.sqrt α / ((1 - α) * Real.sqrt γ) = b from rfl,
          show (1 : ℂ) + (b : ℂ) = ((1 + b : ℝ) : ℂ) by push_cast; ring,
          show (1 : ℂ) - (b : ℂ) = ((1 - b : ℝ) : ℂ) by push_cast; ring,
          Complex.Gamma_ofReal a, Complex.Gamma_ofReal (1 + b), Complex.Gamma_ofReal (1 - b)]
        dsimp only [u]; ring
      have hG_symm : ‖Complex.Gamma ((a : ℂ) - t)‖ =
          ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ := by
        rw [show (a : ℂ) - t = ((σ : ℂ) - (v : ℂ) * Complex.I) by dsimp [t, σ, cy]; push_cast; ring,
          Complex.norm_Gamma_sub_mul_I]
      have hden_norm : ‖(Real.Gamma a : ℂ) * (Real.Gamma (1 + b) : ℂ) * (Real.Gamma (1 - b) : ℂ)‖ =
          Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hGa_pos.le, Real.norm_of_nonneg hGbp_pos.le, Real.norm_eq_abs]
      rw [hsub_eq, norm_mul, norm_mul, norm_cpow_neg_gamma_vertical hu, norm_div, hG_symm,
        hden_norm]
      calc u ^ (-γ * cy) * (‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ /
            (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|)) *
            ‖Complex.Gamma (1 + (b : ℂ) - t) * Complex.Gamma (1 - (b : ℂ) - t) /
              Complex.Gamma (1 - t) ^ 2 - 1‖
          ≤ u ^ (-γ * cy) * (‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ /
              (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|)) * (C_R * y) := by gcongr
        _ = _ := by ring
    have hint_G : Integrable (fun v : ℝ ↦ ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖) :=
      (Complex.verticalIntegrable_Gamma (σ := σ) fun n h ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) n]).norm
    have hint_norm_sub : ‖∫ v : ℝ, (f₂ v - f₁ v)‖ ≤
        (u ^ (-γ * cy) / (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|)) *
          (C_R * y) * (K_stirl * σ ^ σ * Real.exp (-σ)) :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono (hint2.sub hint1).norm (hint_G.const_mul _) hf_sub_pt).trans
          ((integral_const_mul _ _).trans_le
            (mul_le_mul_of_nonneg_left (integral_norm_Gamma_vertical_le hσ2) (by positivity))))
    have hasymp_abs : |approxDensity2Asymp α γ x| =
        (γ / x) * (y ^ (-a) * Real.exp (-1 / y) /
          (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|)) := by
      rw [approxDensity2Asymp_eq_approxDensity1_div, approxDensity1_def, abs_div, abs_mul,
        abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_pos hγ, abs_of_pos (Real.rpow_pos_of_pos h1α_pos _), abs_of_pos hGa_pos,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _), abs_of_pos (Real.exp_pos _),
        abs_of_pos hGbp_pos]
      have hpow_comb : (1 - α) ^ (-γ * a) * x ^ (-1 - γ / (1 - α)) = x⁻¹ * y ^ (-a) := by
        rw [show (-1 - γ / (1 - α) : ℝ) = -1 + (-γ * a) by dsimp [a]; ring,
          Real.rpow_add hx_pos, Real.rpow_neg_one, ← mul_assoc, mul_comm _ x⁻¹, mul_assoc,
          ← Real.mul_rpow h1α_pos.le hx_pos.le,
          show (-γ * a : ℝ) = γ * (-a) by ring, ← Real.rpow_mul hu.le]
      have hexp_comb : -(1 - α) ^ (-γ) * x ^ (-γ) = -1 / y := by
        rw [show -(1 - α) ^ (-γ) * x ^ (-γ) = -((1 - α) ^ (-γ) * x ^ (-γ)) by ring,
          ← Real.mul_rpow h1α_pos.le hx_pos.le, show (1 - α) * x = u from rfl,
          show (-γ : ℝ) = γ * (-1) by ring, Real.rpow_mul hu.le, ← show u ^ γ = y from rfl,
          Real.rpow_neg_one]
        ring
      rw [show γ * (1 - α) ^ (-γ * a) / Real.Gamma a * x ^ (-1 - γ / (1 - α)) *
          Real.exp (-(1 - α) ^ (-γ) * x ^ (-γ)) =
          γ / Real.Gamma a * ((1 - α) ^ (-γ * a) * x ^ (-1 - γ / (1 - α))) *
            Real.exp (-(1 - α) ^ (-γ) * x ^ (-γ)) by ring,
        hpow_comb, hexp_comb]
      ring
    have hu_pow : u ^ (-γ * cy) = y ^ (1 / y) := by
      rw [show -γ * cy = γ * (1 / y) by dsimp [cy]; ring, ← Real.rpow_mul hu.le]
    have hrat_exp : y ^ (1 / y) * (σ ^ σ * Real.exp (-σ)) / (y ^ (-a) * Real.exp (-1 / y)) ≤
        Real.exp (a ^ 2) := by
      have h1 : y ^ (1 / y) / y ^ (-a) = y ^ σ := by
        rw [← Real.rpow_sub hy_pos]; congr 1; dsimp [σ]; ring
      have h2 : Real.exp (-σ) / Real.exp (-1 / y) = Real.exp (-a) := by
        rw [← Real.exp_sub]; congr 1; dsimp [σ]; ring
      have h3 : y ^ σ * σ ^ σ = (1 + a * y) ^ σ := by
        rw [← Real.mul_rpow hy_pos.le (by linarith)]
        congr 1; dsimp [σ]; field_simp [hy_pos.ne']; ring
      have h4 : (1 + a * y) ^ σ ≤ Real.exp (a ^ 2 * y + a) := by
        rw [Real.rpow_def_of_pos (by positivity)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (1 + a * y) ≤ a * y := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a * y)]
        calc Real.log (1 + a * y) * σ ≤ (a * y) * σ :=
              mul_le_mul_of_nonneg_right hlog (by linarith)
          _ = a ^ 2 * y + a := by dsimp [σ]; field_simp [hy_pos.ne']
      calc y ^ (1 / y) * (σ ^ σ * Real.exp (-σ)) / (y ^ (-a) * Real.exp (-1 / y))
          = (y ^ (1 / y) / y ^ (-a)) * σ ^ σ * (Real.exp (-σ) / Real.exp (-1 / y)) := by ring
        _ = (1 + a * y) ^ σ * Real.exp (-a) := by rw [h1, h2, ← h3]
        _ ≤ Real.exp (a ^ 2 * y + a) * Real.exp (-a) := by gcongr
        _ = Real.exp (a ^ 2 * y) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (a ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg a])
    have hpref : ‖((γ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) * Complex.I‖ =
        γ / (2 * Real.pi * x) := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_div, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hγ.le, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg hx_pos.le]
    have hnorm_diff : ‖mbIntegral2 α γ c x - (approxDensity2Asymp α γ x : ℂ)‖ ≤
        (γ / (2 * Real.pi * x)) *
          ((y ^ (1 / y) / (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|)) *
            (C_R * y) * (K_stirl * σ ^ σ * Real.exp (-σ))) := by
      rw [hdiff_eq, ← mul_assoc, norm_mul, hpref, ← hu_pow]
      exact mul_le_mul_of_nonneg_left hint_norm_sub (by positivity)
    have hre_le : |(mbIntegral2 α γ c x).re - approxDensity2Asymp α γ x| ≤
        ‖mbIntegral2 α γ c x - (approxDensity2Asymp α γ x : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        Complex.abs_re_le_norm (mbIntegral2 α γ c x - (approxDensity2Asymp α γ x : ℂ))
    have hasymp_pos : 0 < |approxDensity2Asymp α γ x| := by
      rw [hasymp_abs]; positivity
    have hquot_eq :
        ((γ / (2 * Real.pi * x)) *
            ((y ^ (1 / y) / (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|)) *
              (C_R * y) * (K_stirl * σ ^ σ * Real.exp (-σ)))) /
          ((γ / x) * (y ^ (-a) * Real.exp (-1 / y) /
            (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|))) =
          (C_R / (2 * Real.pi) * K_stirl *
            (y ^ (1 / y) * (σ ^ σ * Real.exp (-σ)) / (y ^ (-a) * Real.exp (-1 / y)))) * y := by
      have hden0 : Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)| ≠ 0 := by positivity
      have hexp0 : Real.exp (-1 / y) ≠ 0 := (Real.exp_pos _).ne'
      have hy0 : y ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
      field_simp [hγ.ne', hx_pos.ne', Real.pi_ne_zero, hden0, hexp0, hy0]
    rw [Real.norm_eq_abs, abs_div]
    calc |(mbIntegral2 α γ c x).re - approxDensity2Asymp α γ x| / |approxDensity2Asymp α γ x|
        ≤ ‖mbIntegral2 α γ c x - (approxDensity2Asymp α γ x : ℂ)‖ /
            |approxDensity2Asymp α γ x| := div_le_div_of_nonneg_right hre_le hasymp_pos.le
      _ ≤ ((γ / (2 * Real.pi * x)) *
            ((y ^ (1 / y) / (Real.Gamma a * Real.Gamma (1 + b) * |Real.Gamma (1 - b)|)) *
              (C_R * y) * (K_stirl * σ ^ σ * Real.exp (-σ)))) /
            |approxDensity2Asymp α γ x| := div_le_div_of_nonneg_right hnorm_diff hasymp_pos.le
      _ = (C_R / (2 * Real.pi) * K_stirl *
            (y ^ (1 / y) * (σ ^ σ * Real.exp (-σ)) / (y ^ (-a) * Real.exp (-1 / y)))) * y := by
          rw [hasymp_abs, hquot_eq]
      _ ≤ C_fin * y := by dsimp [C_fin]; gcongr
  exact Asymptotics.isEquivalent_of_tendsto_one (by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add hdiff_tend
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : approxDensity2Asymp α γ x ≠ 0 := by
      rw [approxDensity2Asymp_eq_approxDensity1_div, approxDensity1_def]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hγ.ne'
        (Real.rpow_pos_of_pos h1α_pos _).ne') hGa_pos.ne') (Real.rpow_pos_of_pos hx _).ne')
        (Real.exp_pos _).ne') (mul_ne_zero hGbp_pos.ne' hGbm_ne)
    dsimp only [Pi.div_apply]; field_simp [hne]; ring)

/-- Small-`x` asymptotic equivalence of `approxDensity2`: for `0 ≤ α < 1`, `0 < γ`, generic
non-overlapping pole parameters (`a - (1 ± b) ∉ ℤ`, `2 * b ∉ ℤ`), and `1 - b ∉ -ℕ`,
`approxDensity2 α γ x ~ approxDensity2Asymp α γ x` as `x → 0⁺`. -/
theorem approxDensity2_isEquivalent_approxDensity2Asymp {α γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (hsep1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hsep2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hsep3 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hb_nonint : ∀ k : ℕ, 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ) ≠ -(k : ℝ)) :
    approxDensity2 α γ ~[nhdsWithin 0 (Set.Ioi 0)] approxDensity2Asymp α γ := by
  let c : ℝ := min ((1 - α)⁻¹) (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) - 1
  have hc1 : c < (1 - α)⁻¹ := by
    have hmin := min_le_left ((1 - α)⁻¹) (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ))
    dsimp [c]; linarith
  have hc2 : c < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ) := by
    have hmin := min_le_right ((1 - α)⁻¹) (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ))
    dsimp [c]; linarith
  refine (mbIntegral2_isEquivalent_approxDensity2Asymp hα0 hα1 hγ hc1 hc2 hb_nonint).congr_left ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mbIntegral2_eq_approxDensity2 hα0 hα1 hγ hx hc1 hc2 hsep1 hsep2 hsep3, Complex.ofReal_re]

end Corollary52

/-! ### 3. Concrete Numerical Comparison, Sign-Change, and Joint-Inhabitation Witnesses -/

section Witnesses

private lemma int_cast_ne_of_between {r : ℝ} {m : ℤ} (h1 : (m : ℝ) < r)
    (h2 : r < ((m + 1 : ℤ) : ℝ)) (k : ℤ) : r ≠ (k : ℝ) := fun hk ↦ by
  have hk1 : m < k := by exact_mod_cast hk ▸ h1
  have hk2 : k < m + 1 := by exact_mod_cast hk ▸ h2
  omega

/-- Vanishing removable-singularity limit for `approxDensity2Asymp` (Section 5 end, Fig. 3):
for every `x > 0`, as `α → 1/2` (`α ≠ 1/2`) with `γ = 2`, we have `b → 1` and `Γ(1 - b)⁻¹ → 0`,
so `approxDensity2Asymp α 2 x → 0`. -/
theorem tendsto_approxDensity2Asymp_half_two {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α : ℝ ↦ approxDensity2Asymp α 2 x)
      (nhdsWithin (1 / 2 : ℝ) {(1 / 2 : ℝ)}ᶜ) (𝓝 0) := by
  let b : ℝ → ℝ := fun α ↦ Real.sqrt α / ((1 - α) * Real.sqrt 2)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hb_half : b (1 / 2) = 1 := by
    dsimp [b]; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp [hs2]; linarith
  have hb_cont : ContinuousAt b (1 / 2) :=
    ContinuousAt.div Real.continuous_sqrt.continuousAt
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
      (mul_ne_zero (by norm_num) hs2)
  have hb_tend : Tendsto b (nhdsWithin (1 / 2 : ℝ) {(1 / 2 : ℝ)}ᶜ) (𝓝 1) := by
    have ht := hb_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 / 2 : ℝ)}ᶜ))
    rwa [hb_half] at ht
  have h2b_cont : ContinuousAt (fun α : ℝ ↦ Real.Gamma (2 - b α)) (1 / 2) := by
    have hg1 : ContinuousAt Real.Gamma (2 - b (1 / 2)) :=
      (Real.differentiableAt_Gamma fun m ↦ by
        rw [hb_half]; linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    exact ContinuousAt.comp (g := Real.Gamma) (f := fun α ↦ 2 - b α) hg1
      (continuousAt_const.sub hb_cont)
  have h2b_tend :
      Tendsto (fun α : ℝ ↦ Real.Gamma (2 - b α)) (nhdsWithin (1 / 2 : ℝ) {(1 / 2 : ℝ)}ᶜ)
        (𝓝 (Real.Gamma 1)) := by
    have ht := h2b_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 / 2 : ℝ)}ᶜ))
    rw [show (2 - b (1 / 2) : ℝ) = 1 by rw [hb_half]; norm_num] at ht
    exact ht
  have h1α_cont : ContinuousAt (fun α : ℝ ↦ 1 - α) (1 / 2) :=
    continuousAt_const.sub continuousAt_id
  have hexp_cont : ContinuousAt (fun α : ℝ ↦ -2 / (1 - α)) (1 / 2) :=
    continuousAt_const.div h1α_cont (by norm_num)
  have hg_cont : ContinuousAt (fun α : ℝ ↦
      2 * (1 - α) ^ (-2 / (1 - α)) / (Real.Gamma (1 - α)⁻¹ * Real.Gamma (1 + b α)) *
        x ^ (-1 - 2 / (1 - α)) * Real.exp (-(1 - α) ^ (-2 : ℝ) * x ^ (-2 : ℝ))) (1 / 2) := by
    have hr1 : ContinuousAt (fun α : ℝ ↦ (1 - α) ^ (-2 / (1 - α))) (1 / 2) :=
      h1α_cont.rpow hexp_cont (Or.inl (by norm_num))
    have hGa_cont : ContinuousAt (fun α : ℝ ↦ Real.Gamma (1 - α)⁻¹) (1 / 2) := by
      have hg2 : ContinuousAt Real.Gamma ((1 - (1 / 2 : ℝ))⁻¹) :=
        (Real.differentiableAt_Gamma fun m ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      exact ContinuousAt.comp (g := Real.Gamma) (f := fun α ↦ (1 - α)⁻¹) hg2
        (h1α_cont.inv₀ (by norm_num))
    have hGb_cont : ContinuousAt (fun α : ℝ ↦ Real.Gamma (1 + b α)) (1 / 2) := by
      have hg3 : ContinuousAt Real.Gamma (1 + b (1 / 2)) :=
        (Real.differentiableAt_Gamma fun m ↦ by
          rw [hb_half]; linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      exact ContinuousAt.comp (g := Real.Gamma) (f := fun α ↦ 1 + b α) hg3
        (continuousAt_const.add hb_cont)
    have hden_ne : Real.Gamma (1 - (1 / 2 : ℝ))⁻¹ * Real.Gamma (1 + b (1 / 2)) ≠ 0 := by
      rw [hb_half, show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num,
        show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two]
      norm_num
    have hrx : ContinuousAt (fun α : ℝ ↦ x ^ (-1 - 2 / (1 - α))) (1 / 2) :=
      continuousAt_const.rpow
        (continuousAt_const.sub (continuousAt_const.div h1α_cont (by norm_num)))
        (Or.inl hx.ne')
    have hre : ContinuousAt (fun α : ℝ ↦ Real.exp (-(1 - α) ^ (-2 : ℝ) * x ^ (-2 : ℝ))) (1 / 2) :=
      Real.continuous_exp.continuousAt.comp
        (((h1α_cont.rpow continuousAt_const (Or.inl (by norm_num))).neg).mul continuousAt_const)
    exact ((((continuousAt_const.mul hr1).div (hGa_cont.mul hGb_cont) hden_ne).mul hrx).mul hre)
  have hzero_tend : Tendsto (fun α : ℝ ↦ (1 - b α) / Real.Gamma (2 - b α))
      (nhdsWithin (1 / 2 : ℝ) {(1 / 2 : ℝ)}ᶜ) (𝓝 0) := by
    have h1b : Tendsto (fun α : ℝ ↦ 1 - b α) (nhdsWithin (1 / 2 : ℝ) {(1 / 2 : ℝ)}ᶜ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb_tend
    have hG1 : Real.Gamma 1 ≠ 0 := by simp
    have hd := h1b.div h2b_tend hG1
    rw [zero_div] at hd
    exact hd
  have hprod_tend := (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hzero_tend
  rw [mul_zero] at hprod_tend
  refine hprod_tend.congr' ?_
  have hIoo : Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 / 2 : ℝ) {(1 / 2 : ℝ)}ᶜ :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  have h2b_ne : ∀ᶠ α : ℝ in nhdsWithin (1 / 2 : ℝ) {(1 / 2 : ℝ)}ᶜ,
      Real.Gamma (2 - b α) ≠ 0 :=
    h2b_tend.eventually_ne (by simp)
  filter_upwards [hIoo, self_mem_nhdsWithin, h2b_ne] with α hα hne hG2_ne
  have hα_ne : α ≠ 1 / 2 := by simpa using hne
  have hb_ne1 : b α ≠ 1 := by
    intro hb1
    have hden_pos : 0 < (1 - α) * Real.sqrt 2 :=
      mul_pos (sub_pos.mpr hα.2) (Real.sqrt_pos.mpr (by norm_num))
    have hsq_eq : Real.sqrt α = (1 - α) * Real.sqrt 2 := (div_eq_one_iff_eq hden_pos.ne').mp hb1
    have hpow := congrArg (fun t : ℝ ↦ t ^ 2) hsq_eq
    rw [Real.sq_sqrt hα.1.le, mul_pow, Real.sq_sqrt (by norm_num)] at hpow
    have hfac : (2 * α - 1) * (α - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hα_ne (by linarith)
    · linarith [hα.2]
  have h1b_ne : 1 - b α ≠ 0 := sub_ne_zero.mpr hb_ne1.symm
  have hG_add : Real.Gamma (2 - b α) = (1 - b α) * Real.Gamma (1 - b α) := by
    rw [show (2 - b α : ℝ) = (1 - b α) + 1 by ring, Real.Gamma_add_one h1b_ne]
  have hGm_eq : Real.Gamma (1 - b α) = Real.Gamma (2 - b α) / (1 - b α) :=
    eq_div_of_mul_eq h1b_ne (by linarith)
  rw [approxDensity2Asymp_def]
  change _ = (2 : ℝ) * (1 - α) ^ (-(2 : ℝ) / (1 - α)) /
      (Real.Gamma (1 - α)⁻¹ * Real.Gamma (1 + b α) * Real.Gamma (1 - b α)) *
      x ^ (-1 - 2 / (1 - α)) * Real.exp (-(1 - α) ^ (-2 : ℝ) * x ^ (-2 : ℝ))
  rw [hGm_eq]
  field_simp [h1b_ne, hG2_ne]

/-- Sign-reversal witness for `approxDensity2Asymp` (lines 1584--1585): at `α = 1/2`, `γ = 8/9`,
we have `b = 3/2`, `Γ(1 - b) = Γ(-1/2) = -2√π < 0`, so `approxDensity2Asymp (1/2) (8/9) x < 0`
for all `x > 0`. -/
theorem approxDensity2Asymp_half_eight_ninths_neg {x : ℝ} (hx : 0 < x) :
    approxDensity2Asymp (1 / 2) (8 / 9) x < 0 := by
  have hsq89 : Real.sqrt (8 / 9 : ℝ) = (2 / 3) * Real.sqrt 2 := by
    rw [show (8 / 9 : ℝ) = (2 / 3) ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hb : Real.sqrt (1 / 2 : ℝ) / ((1 - (1 / 2 : ℝ)) * Real.sqrt (8 / 9)) = 3 / 2 := by
    rw [hsq89, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]; linarith
  have hGm : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.sqrt Real.pi := by
    have hstep := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hstep
    linarith
  rw [approxDensity2Asymp_def, hb]; dsimp only
  rw [show (1 : ℝ) - 3 / 2 = -1 / 2 by norm_num, hGm]
  have hnum_pos : 0 < (8 / 9 : ℝ) * (1 - 1 / 2 : ℝ) ^ (-(8 / 9 : ℝ) / (1 - 1 / 2)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hGa : 0 < Real.Gamma (1 - 1 / 2 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
  have hGp : 0 < Real.Gamma (1 + 3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hden_neg : Real.Gamma (1 - 1 / 2 : ℝ)⁻¹ * Real.Gamma (1 + 3 / 2 : ℝ) *
      (-2 * Real.sqrt Real.pi) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hGa hGp) (by linarith [Real.sqrt_pos.mpr Real.pi_pos])
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hnum_pos hden_neg) (Real.rpow_pos_of_pos hx _))
    (Real.exp_pos _)

/-- Positivity witness for `approxDensity2Asymp` in the small-`α`, large-`γ` regime (lines
1584--1585): at `α = 1/4`, `γ = 4`, we have `b = 1/3 < 1`, so `0 < approxDensity2Asymp (1/4) 4 x`
for all `x > 0`. -/
theorem approxDensity2Asymp_quarter_four_pos {x : ℝ} (hx : 0 < x) :
    0 < approxDensity2Asymp (1 / 4) 4 x := by
  have hb : Real.sqrt (1 / 4 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.sqrt 4) = 1 / 3 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [approxDensity2Asymp_def, hb]
  have hnum : 0 < (4 : ℝ) * (1 - 1 / 4 : ℝ) ^ (-4 / (1 - 1 / 4 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hGa : 0 < Real.Gamma (1 - 1 / 4 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
  have hGp : 0 < Real.Gamma (1 + 1 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hGm : 0 < Real.Gamma (1 - 1 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  exact mul_pos (mul_pos (div_pos hnum (mul_pos (mul_pos hGa hGp) hGm))
    (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)

/-- Positive joint-inhabitation witness at `α = 1/4, γ = 9` (`a = 4/3`,
`b = 2/9`): all non-overlap and non-pole hypotheses hold, `approxDensity2 (1/4) 9 ~
approxDensity2Asymp (1/4) 9` as `x → 0⁺`, and `0 < approxDensity2Asymp (1/4) 9 x` for `x > 0`. -/
theorem approxDensity2_isEquivalent_witness_quarter_nine :
    (approxDensity2 (1 / 4) 9 ~[nhdsWithin 0 (Set.Ioi 0)] approxDensity2Asymp (1 / 4) 9) ∧
      ∀ {x : ℝ}, 0 < x → 0 < approxDensity2Asymp (1 / 4) 9 x := by
  have hb : Real.sqrt (1 / 4 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.sqrt 9) = 2 / 9 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsep1 : ∀ k : ℤ, (1 - (1 / 4 : ℝ))⁻¹ -
      (1 + Real.sqrt (1 / 4 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.sqrt 9)) ≠ k := by
    rw [hb]; exact fun k ↦ int_cast_ne_of_between (m := 0) (by norm_num) (by norm_num) k
  have hsep2 : ∀ k : ℤ, (1 - (1 / 4 : ℝ))⁻¹ -
      (1 - Real.sqrt (1 / 4 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.sqrt 9)) ≠ k := by
    rw [hb]; exact fun k ↦ int_cast_ne_of_between (m := 0) (by norm_num) (by norm_num) k
  have hsep3 : ∀ k : ℤ,
      2 * (Real.sqrt (1 / 4 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.sqrt 9)) ≠ k := by
    rw [hb]; exact fun k ↦ int_cast_ne_of_between (m := 0) (by norm_num) (by norm_num) k
  have hb_nonint : ∀ k : ℕ,
      1 - Real.sqrt (1 / 4 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.sqrt 9) ≠ -(k : ℝ) := by
    rw [hb]; intro k; linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨approxDensity2_isEquivalent_approxDensity2Asymp (by norm_num) (by norm_num) (by norm_num)
    hsep1 hsep2 hsep3 hb_nonint, fun {x} hx ↦ ?_⟩
  rw [approxDensity2Asymp_def, hb]
  have hnum : 0 < (9 : ℝ) * (1 - 1 / 4 : ℝ) ^ (-9 / (1 - 1 / 4 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hGa : 0 < Real.Gamma (1 - 1 / 4 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
  have hGp : 0 < Real.Gamma (1 + 2 / 9 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hGm : 0 < Real.Gamma (1 - 2 / 9 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  exact mul_pos (mul_pos (div_pos hnum (mul_pos (mul_pos hGa hGp) hGm))
    (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)

/-- Sign-reversed joint-inhabitation witness at `α = 4/9, γ = 9/16` (`a = 9/5`,
`b = 8/5`): all generic non-overlap and non-pole hypotheses hold, `approxDensity2 (4/9) (9/16) ~
approxDensity2Asymp (4/9) (9/16)` as `x → 0⁺`, and `approxDensity2Asymp (4/9) (9/16) x < 0`
for `x > 0`. -/
theorem approxDensity2_isEquivalent_witness_four_ninths_nine_sixteenths :
    (approxDensity2 (4 / 9) (9 / 16) ~[nhdsWithin 0 (Set.Ioi 0)]
        approxDensity2Asymp (4 / 9) (9 / 16)) ∧
      ∀ {x : ℝ}, 0 < x → approxDensity2Asymp (4 / 9) (9 / 16) x < 0 := by
  have hb : Real.sqrt (4 / 9 : ℝ) / ((1 - (4 / 9 : ℝ)) * Real.sqrt (9 / 16)) = 8 / 5 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsep1 : ∀ k : ℤ, (1 - (4 / 9 : ℝ))⁻¹ -
      (1 + Real.sqrt (4 / 9 : ℝ) / ((1 - (4 / 9 : ℝ)) * Real.sqrt (9 / 16))) ≠ k := by
    rw [hb]; exact fun k ↦ int_cast_ne_of_between (m := -1) (by norm_num) (by norm_num) k
  have hsep2 : ∀ k : ℤ, (1 - (4 / 9 : ℝ))⁻¹ -
      (1 - Real.sqrt (4 / 9 : ℝ) / ((1 - (4 / 9 : ℝ)) * Real.sqrt (9 / 16))) ≠ k := by
    rw [hb]; exact fun k ↦ int_cast_ne_of_between (m := 2) (by norm_num) (by norm_num) k
  have hsep3 : ∀ k : ℤ,
      2 * (Real.sqrt (4 / 9 : ℝ) / ((1 - (4 / 9 : ℝ)) * Real.sqrt (9 / 16))) ≠ k := by
    rw [hb]; exact fun k ↦ int_cast_ne_of_between (m := 3) (by norm_num) (by norm_num) k
  have hb_nonint : ∀ k : ℕ,
      1 - Real.sqrt (4 / 9 : ℝ) / ((1 - (4 / 9 : ℝ)) * Real.sqrt (9 / 16)) ≠ -(k : ℝ) := by
    rw [hb]
    intro k
    simpa only [Int.cast_neg, Int.cast_natCast] using
      int_cast_ne_of_between (m := -1) (by norm_num) (by norm_num) (-(k : ℤ))
  refine ⟨approxDensity2_isEquivalent_approxDensity2Asymp (by norm_num) (by norm_num) (by norm_num)
    hsep1 hsep2 hsep3 hb_nonint, fun {x} hx ↦ ?_⟩
  rw [approxDensity2Asymp_def, hb]
  have hGm : Real.Gamma (1 - 8 / 5 : ℝ) < 0 := by
    have hstep := Real.Gamma_add_one (s := (-3 / 5 : ℝ)) (by norm_num)
    have hpos : 0 < Real.Gamma ((-3 / 5 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    rw [show (1 : ℝ) - 8 / 5 = -3 / 5 by norm_num]
    nlinarith
  have hnum : 0 < (9 / 16 : ℝ) * (1 - 4 / 9 : ℝ) ^ (-(9 / 16 : ℝ) / (1 - 4 / 9 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hGa : 0 < Real.Gamma (1 - 4 / 9 : ℝ)⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
  have hGp : 0 < Real.Gamma (1 + 8 / 5 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hden_neg : Real.Gamma (1 - 4 / 9 : ℝ)⁻¹ * Real.Gamma (1 + 8 / 5 : ℝ) *
      Real.Gamma (1 - 8 / 5 : ℝ) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hGa hGp) hGm
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hnum hden_neg) (Real.rpow_pos_of_pos hx _))
    (Real.exp_pos _)

end Witnesses

end Papers.arxiv_2306_10655
