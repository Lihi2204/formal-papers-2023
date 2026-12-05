module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklKernelBessel

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Rösler Representation, Growth Bounds, Large-Argument Asymptotics, and Dunkl Eigenfunctions

Formalization of Rösler's integral representation, positivity, global exponential bounds,
large-argument two-term asymptotics (`\eqref{Elargex}`) together with the explicit `ν = 0`
counterexample for `E_ν(-x)`, and the Dunkl derivative / momentum eigenfunction equations
(`\eqref{Dxn}`, `\eqref{E_vP}`, `\eqref{Ppsi}`) from Section 2.1 of Georg Junker, *"On the Path
Integral Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`), under standard
Lean axioms.

## Main declarations

* `dunklKernel_eq_roesler_integral`, `dunklKernel_ofReal_re_pos`: Rösler's integral
  representation (`ν > 0`) and strict real-axis positivity (`ν ≥ 0`).
* `norm_dunklKernel_le_exp_of_nonneg`, `norm_dunklKernel_le`,
  `norm_dunklKernel_I_mul_ofReal_le_one`, `norm_dunklKernel_I_mul_ofReal_le`: global bounds.
* `dunklKernel_asymptotic_pos`, `dunklKernel_asymptotic_neg`,
  `dunklKernel_neg_asymptotic_zero_counterexample`: large-argument asymptotics and `ν = 0` erratum.
* `dunklDiff_pow_complex`, `dunklDiff_pow_real`, `mul_deriv_dunklKernel_add`,
  `deriv_dunklKernel_zero`, `dunklDiff_dunklKernel_complex`, `dunklDiff_dunklKernel_real`,
  `dunklDiff_dunklKernel_real_zero`, `dunklMomentum_dunklKernel`: eigenfunction identities.
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped Nat Real Topology

namespace Papers.arxiv_2312_12895

/-! ### 1. Rösler Integral Representation, Positivity, and Global Growth Bounds -/

private lemma roesler_integrand_intervalIntegrable {ν : ℝ} (hν : 0 < ν) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (z * (t : ℂ)) * (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ))
      volume (-1) 1 := by
  have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := ν + 1) (b := ν)
    (by linarith) hν ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hbeta' : IntervalIntegrable (fun s : ℝ ↦
      ((s ^ ν * (1 - s) ^ (ν - 1) : ℝ) : ℂ)) volume 0 1 := by
    have hsub := hbeta
    rw [show ν + 1 - 1 = ν by ring] at hsub
    exact ⟨Complex.ofRealCLM.integrable_comp hsub.1,
      Complex.ofRealCLM.integrable_comp hsub.2⟩
  have hcomp : IntervalIntegrable (fun t : ℝ ↦
      ((((1 / 2 : ℝ) * t + 1 / 2) ^ ν * (1 - ((1 / 2 : ℝ) * t + 1 / 2)) ^ (ν - 1) : ℝ) : ℂ))
      volume (-1) 1 := by
    have hs := (hbeta'.comp_mul_left (c := (1 / 2 : ℝ))).comp_add_right (1 : ℝ)
    rw [show (0 : ℝ) / (1 / 2) - 1 = -1 by norm_num,
      show (1 : ℝ) / (1 / 2) - 1 = 1 by norm_num] at hs
    refine hs.congr (fun t _ ↦ ?_)
    rw [show (1 / 2 : ℝ) * (t + 1) = 1 / 2 * t + 1 / 2 by ring]
  have hscale : IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (z * (t : ℂ)) * (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ))
      volume (-1) 1 := by
    have hmul := (hcomp.const_mul (((2 : ℝ) ^ (2 * ν - 1) : ℝ) : ℂ)).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (z * (t : ℂ))).continuousOn
    refine hmul.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht1 : 0 ≤ 1 + t := by linarith [ht.1]
    have ht2 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1 : (1 / 2 : ℝ) * t + 1 / 2 = (1 + t) / 2 := by ring
    have h2 : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
    rw [h1, h2, Real.div_rpow ht1 two_pos.le, Real.div_rpow ht2 two_pos.le]
    have h2pow : (2 : ℝ) ^ (2 * ν - 1) = (2 : ℝ) ^ ν * (2 : ℝ) ^ (ν - 1) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h2ν1 : (2 : ℝ) ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [← Complex.ofReal_mul, show (2 : ℝ) ^ (2 * ν - 1) *
        ((1 + t) ^ ν / 2 ^ ν * ((1 - t) ^ (ν - 1) / 2 ^ (ν - 1))) =
        (1 - t) ^ (ν - 1) * (1 + t) ^ ν by rw [h2pow]; field_simp [h2ν, h2ν1]]
  exact hscale

/-- **Rösler's integral representation** for `ν > 0` and all `z : ℂ`. -/
theorem dunklKernel_eq_roesler_integral {ν : ℝ} (hν : 0 < ν) (z : ℂ) :
    dunklKernel ν z =
      ((Real.Gamma (ν + 1 / 2) / (√Real.pi * Real.Gamma ν) : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (z * (t : ℂ)) *
          (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ) := by
  have heuler := Complex.kummerM_eq_euler_integral (a := ν + 1) (b := 2 * ν + 1)
    (by linarith) (by linarith) (2 * z)
  rw [show 2 * ν + 1 - (ν + 1) = ν by ring] at heuler
  rw [dunklKernel_eq_exp_neg_mul_kummerM (by linarith) z]
  push_cast at heuler ⊢
  rw [show (ν : ℂ) + 1 - 1 = (ν : ℂ) by ring,
    show (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) by push_cast; ring] at heuler
  rw [heuler]
  let F : ℝ → ℂ := fun s ↦ Complex.exp (2 * z * (s : ℂ)) * (s : ℂ) ^ (ν : ℂ) *
    (1 - (s : ℂ)) ^ ((ν - 1 : ℝ) : ℂ)
  have hcomp : ∫ t in (-1 : ℝ)..1, F ((1 / 2 : ℝ) * t + 1 / 2) =
      (2 : ℝ) • ∫ s in (0 : ℝ)..1, F s := by
    have hc := intervalIntegral.integral_comp_mul_add F (a := (-1 : ℝ)) (b := 1)
      (c := (1 / 2 : ℝ)) (by norm_num) (1 / 2)
    rw [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num,
      show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num] at hc
    exact hc
  have hsub : Complex.exp (-z) * ∫ s in (0 : ℝ)..1, F s =
      (((2 : ℝ) ^ (-2 * ν) : ℝ) : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp (z * (t : ℂ)) *
        (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ) := by
    have hmul : Complex.exp (-z) * ∫ s in (0 : ℝ)..1, F s =
        (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp (-z) * F ((1 / 2 : ℝ) * t + 1 / 2) := by
      rw [intervalIntegral.integral_const_mul, hcomp, Complex.real_smul]; push_cast; ring
    rw [hmul, ← intervalIntegral.integral_const_mul (((2 : ℝ) ^ (-2 * ν) : ℝ) : ℂ)]
    rw [← intervalIntegral.integral_const_mul (1 / 2 : ℂ)]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht1 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
    have ht2 : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
    have h1 : ((1 / 2 : ℝ) * t + 1 / 2 : ℝ) = (1 + t) / 2 := by ring
    have h2 : (1 - ((1 / 2 : ℝ) * t + 1 / 2 : ℝ)) = (1 - t) / 2 := by ring
    dsimp only [F]
    rw [show (((1 / 2 : ℝ) * t + 1 / 2 : ℝ) : ℂ) = (((1 + t) / 2 : ℝ) : ℂ) by exact_mod_cast h1,
      show (1 - (((1 + t) / 2 : ℝ) : ℂ)) = (((1 - t) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht1, ← Complex.ofReal_cpow ht2]
    have hexp : Complex.exp (-z) * Complex.exp (2 * z * (((1 + t) / 2 : ℝ) : ℂ)) =
        Complex.exp (z * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hpow : (1 / 2 : ℝ) * (((1 + t) / 2) ^ ν * ((1 - t) / 2) ^ (ν - 1)) =
        (2 : ℝ) ^ (-2 * ν) * ((1 - t) ^ (ν - 1) * (1 + t) ^ ν) := by
      rw [Real.div_rpow (by linarith [ht.1]) two_pos.le,
        Real.div_rpow (by linarith [ht.2]) two_pos.le]
      have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have h2ν1 : (2 : ℝ) ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have h2eq : (2 : ℝ) ^ (-2 * ν) = ((2 : ℝ) * (2 : ℝ) ^ ν * (2 : ℝ) ^ (ν - 1))⁻¹ := by
        rw [show -2 * ν = -(1 + ν + (ν - 1)) by ring, Real.rpow_neg two_pos.le,
          Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
      rw [h2eq]; field_simp [h2ν, h2ν1]
    calc (1 / 2 : ℂ) * (Complex.exp (-z) * (Complex.exp (2 * z * (((1 + t) / 2 : ℝ) : ℂ)) *
          (((1 + t) / 2) ^ ν : ℝ) * (((1 - t) / 2) ^ (ν - 1) : ℝ)))
        = Complex.exp (z * (t : ℂ)) *
            ((1 / 2 * (((1 + t) / 2) ^ ν * ((1 - t) / 2) ^ (ν - 1)) : ℝ) : ℂ) := by
          rw [← hexp]; push_cast; ring
      _ = _ := by rw [hpow]; push_cast; ring
  have hconst : Real.Gamma (2 * ν + 1) / (Real.Gamma (ν + 1) * Real.Gamma ν) *
      (2 : ℝ) ^ (-2 * ν) = Real.Gamma (ν + 1 / 2) / (√Real.pi * Real.Gamma ν) := by
    have hdup := Real.Gamma_two_mul_eq ν
    rw [Real.Gamma_one_half_eq] at hdup
    have hG2ν : Real.Gamma (2 * ν + 1) = 2 * ν * Real.Gamma (2 * ν) :=
      Real.Gamma_add_one (by positivity)
    have hGν1 : Real.Gamma (ν + 1) = ν * Real.Gamma ν := Real.Gamma_add_one hν.ne'
    have hGν : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2eq : (2 : ℝ) ^ (2 * ν - 1) * (2 : ℝ) ^ (-2 * ν) = 2⁻¹ := by
      rw [← Real.rpow_add two_pos, show (2 * ν - 1) + (-2 * ν) = -1 by ring, Real.rpow_neg_one]
    rw [hG2ν, hGν1, hdup]
    calc 2 * ν * (2 ^ (2 * ν - 1) * (Real.Gamma ν * Real.Gamma (ν + 1 / 2) / √Real.pi)) /
          (ν * Real.Gamma ν * Real.Gamma ν) * (2 : ℝ) ^ (-2 * ν)
        = (Real.Gamma (ν + 1 / 2) / (√Real.pi * Real.Gamma ν)) *
            (2 * ((2 : ℝ) ^ (2 * ν - 1) * (2 : ℝ) ^ (-2 * ν))) := by
          field_simp [hν.ne', hGν, hpi]
      _ = _ := by rw [h2eq]; ring
  calc Complex.exp (-z) *
        ((Real.Gamma (2 * ν + 1) : ℂ) / (↑(Real.Gamma (ν + 1)) * ↑(Real.Gamma ν)) *
          ∫ s in (0 : ℝ)..1, F s)
      = ((Real.Gamma (2 * ν + 1) / (Real.Gamma (ν + 1) * Real.Gamma ν) : ℝ) : ℂ) *
          (Complex.exp (-z) * ∫ s in (0 : ℝ)..1, F s) := by push_cast; ring
    _ = ((Real.Gamma (2 * ν + 1) / (Real.Gamma (ν + 1) * Real.Gamma ν) *
          (2 : ℝ) ^ (-2 * ν) : ℝ) : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp (z * (t : ℂ)) *
          (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ) := by rw [hsub]; push_cast; ring
    _ = _ := by rw [hconst]; simp only [Complex.ofReal_div, Complex.ofReal_mul]

/-- **Rösler positivity**: for all `ν ≥ 0` and `x : ℝ`, `0 < (E_ν(x)).re`. -/
theorem dunklKernel_ofReal_re_pos {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    0 < (dunklKernel ν (x : ℂ)).re := by
  rcases hν.eq_or_lt with rfl | hνpos
  · rw [dunklKernel_zero_order, Complex.exp_ofReal_re]; exact Real.exp_pos x
  · rw [dunklKernel_eq_roesler_integral hνpos (x : ℂ)]
    have hc : 0 < Real.Gamma (ν + 1 / 2) / (√Real.pi * Real.Gamma ν) :=
      div_pos (Real.Gamma_pos_of_pos (by linarith))
        (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hνpos))
    have hint := roesler_integrand_intervalIntegrable hνpos (x : ℂ)
    have hre_int : (∫ t in (-1 : ℝ)..1, Complex.exp ((x : ℂ) * (t : ℂ)) *
        (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ)).re =
        ∫ t in (-1 : ℝ)..1, Real.exp (x * t) * ((1 - t) ^ (ν - 1) * (1 + t) ^ ν) := by
      rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re hint]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        RCLike.re_to_complex, Complex.ofReal_re]
    rw [Complex.re_ofReal_mul, hre_int]
    refine mul_pos hc ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hint' : IntegrableOn (fun t : ℝ ↦ Real.exp (x * t) * ((1 - t) ^ (ν - 1) * (1 + t) ^ ν))
        (Set.Ioc (-1) 1) := by
      have hint_c : IntervalIntegrable
          (fun t : ℝ ↦ Real.exp (x * t) * ((1 - t) ^ (ν - 1) * (1 + t) ^ ν)) volume (-1) 1 := by
        have hre : IntervalIntegrable (fun t : ℝ ↦
            (Complex.exp ((x : ℂ) * (t : ℂ)) *
              (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ)).re) volume (-1) 1 :=
          ⟨Complex.reCLM.integrable_comp hint.1, Complex.reCLM.integrable_comp hint.2⟩
        refine hre.congr (fun t _ ↦ ?_)
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hint_c
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hint']
    · have hsub : Set.Ioo (-1 : ℝ) 1 ⊆
          Function.support (fun t : ℝ ↦ Real.exp (x * t) * ((1 - t) ^ (ν - 1) * (1 + t) ^ ν)) ∩
            Set.Ioc (-1) 1 := by
        intro t ht
        refine ⟨?_, ⟨ht.1, ht.2.le⟩⟩
        have h1 : 0 < 1 - t := by linarith [ht.2]
        have h2 : 0 < 1 + t := by linarith [ht.1]
        exact ne_of_gt (by positivity)
      exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      have h1 : 0 ≤ 1 - t := by linarith [ht.2]
      have h2 : 0 ≤ 1 + t := by linarith [ht.1]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _))

/-- Global exponential bound for `ν ≥ 0`: `‖E_ν(z)‖ ≤ exp |z.re|` for all `z : ℂ`. -/
theorem norm_dunklKernel_le_exp_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) (z : ℂ) :
    ‖dunklKernel ν z‖ ≤ Real.exp |z.re| := by
  rcases hν.eq_or_lt with rfl | hνpos
  · rw [dunklKernel_zero_order, Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_abs_self z.re)
  · set cR : ℝ := Real.Gamma (ν + 1 / 2) / (√Real.pi * Real.Gamma ν)
    have hcR : 0 < cR := div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hνpos))
    have h0 := congrArg Complex.re (dunklKernel_eq_roesler_integral hνpos 0)
    have hint0 := roesler_integrand_intervalIntegrable hνpos 0
    have hnorm1 : cR * ∫ t in (-1 : ℝ)..1, (1 - t) ^ (ν - 1) * (1 + t) ^ ν = 1 := by
      rw [dunklKernel_zero, Complex.one_re, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
        ← intervalIntegral.intervalIntegral_re hint0] at h0
      have hint_eq : ∫ t in (-1 : ℝ)..1, (1 - t) ^ (ν - 1) * (1 + t) ^ ν =
          ∫ t in (-1 : ℝ)..1, RCLike.re (Complex.exp (0 * (t : ℂ)) *
            (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun t _ ↦ by simp
      rw [hint_eq, show cR = Real.Gamma (ν + 1 / 2) / (√Real.pi * Real.Gamma ν) from rfl, ← h0]
    have hmono := intervalIntegral.norm_integral_le_integral_norm (a := (-1 : ℝ)) (b := 1)
      (μ := volume)
      (f := fun t : ℝ ↦ Complex.exp (z * (t : ℂ)) * (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ))
      (by norm_num)
    have hint_w : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (ν - 1) * (1 + t) ^ ν)
        volume (-1) 1 := by
      have hre : IntervalIntegrable (fun t : ℝ ↦
          (Complex.exp (0 * (t : ℂ)) * (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ)).re)
          volume (-1) 1 :=
        ⟨Complex.reCLM.integrable_comp hint0.1, Complex.reCLM.integrable_comp hint0.2⟩
      exact hre.congr (fun t _ ↦ by simp)
    have hbd : ∫ t in (-1 : ℝ)..1, ‖Complex.exp (z * (t : ℂ)) *
          (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ)‖ ≤
        ∫ t in (-1 : ℝ)..1, Real.exp |z.re| * ((1 - t) ^ (ν - 1) * (1 + t) ^ ν) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (roesler_integrand_intervalIntegrable hνpos z).norm (hint_w.const_mul _) fun t ht ↦ ?_
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      have ht2 : 0 ≤ 1 + t := by linarith [ht.1]
      have hw : 0 ≤ (1 - t) ^ (ν - 1) * (1 + t) ^ ν :=
        mul_nonneg (Real.rpow_nonneg ht1 _) (Real.rpow_nonneg ht2 _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, Complex.norm_exp,
        show (z * (t : ℂ)).re = z.re * t by simp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hw
      calc z.re * t ≤ |z.re * t| := le_abs_self _
        _ = |z.re| * |t| := abs_mul _ _
        _ ≤ |z.re| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨ht.1, ht.2⟩) (abs_nonneg _)
        _ = |z.re| := mul_one _
    rw [dunklKernel_eq_roesler_integral hνpos z, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hcR.le]
    calc cR * ‖∫ t in (-1 : ℝ)..1, Complex.exp (z * (t : ℂ)) *
          (((1 - t) ^ (ν - 1) * (1 + t) ^ ν : ℝ) : ℂ)‖
        ≤ cR * ∫ t in (-1 : ℝ)..1, Real.exp |z.re| * ((1 - t) ^ (ν - 1) * (1 + t) ^ ν) :=
          mul_le_mul_of_nonneg_left (hmono.trans hbd) hcR.le
      _ = Real.exp |z.re| * (cR * ∫ t in (-1 : ℝ)..1, (1 - t) ^ (ν - 1) * (1 + t) ^ ν) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ = Real.exp |z.re| := by rw [hnorm1, mul_one]

theorem norm_dunklKernel_le {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    ‖dunklKernel ν z‖ ≤ (1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re| := by
  have hν1 : 0 ≤ ν + 1 := by linarith
  have hb1 := norm_dunklKernel_le_exp_of_nonneg hν1 z
  have hb2 := norm_dunklKernel_le_exp_of_nonneg hν1 (-z)
  rw [Complex.neg_re, abs_neg] at hb2
  rw [dunklKernel_shift hν z]
  have h1 : ‖(dunklKernel (ν + 1) z + dunklKernel (ν + 1) (-z)) / 2‖ ≤ Real.exp |z.re| := by
    rw [norm_div, Complex.norm_ofNat]; linarith [(norm_add_le _ _).trans (add_le_add hb1 hb2)]
  have h2 : ‖z / (2 * (ν : ℂ) + 1) * dunklKernel (ν + 1) z‖ ≤
      ‖z‖ / (2 * ν + 1) * Real.exp |z.re| := by
    rw [norm_mul, norm_div, show 2 * (ν : ℂ) + 1 = ((2 * ν + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * ν + 1)]
    exact mul_le_mul_of_nonneg_left hb1 (div_nonneg (norm_nonneg z) (by linarith))
  calc ‖(dunklKernel (ν + 1) z + dunklKernel (ν + 1) (-z)) / 2 +
          z / (2 * (ν : ℂ) + 1) * dunklKernel (ν + 1) z‖
      ≤ ‖(dunklKernel (ν + 1) z + dunklKernel (ν + 1) (-z)) / 2‖ +
          ‖z / (2 * (ν : ℂ) + 1) * dunklKernel (ν + 1) z‖ := norm_add_le _ _
    _ ≤ Real.exp |z.re| + ‖z‖ / (2 * ν + 1) * Real.exp |z.re| := add_le_add h1 h2
    _ = (1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re| := by ring

theorem norm_dunklKernel_I_mul_ofReal_le_one {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    ‖dunklKernel ν (Complex.I * (x : ℂ))‖ ≤ 1 := by
  simpa using norm_dunklKernel_le_exp_of_nonneg hν (Complex.I * (x : ℂ))

theorem norm_dunklKernel_I_mul_ofReal_le {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    ‖dunklKernel ν (Complex.I * (x : ℂ))‖ ≤ 1 + |x| / (2 * ν + 1) := by
  simpa [Complex.norm_real] using norm_dunklKernel_le hν (Complex.I * (x : ℂ))

/-! ### 2. Large-Argument Asymptotics (`\eqref{Elargex}`) and `ν = 0` Counterexample -/

private lemma isBigO_rpow_neg_two_of_inv_sq (f : ℝ → ℂ)
    (hf : f =O[atTop] fun x : ℝ ↦ (((2 * x) ^ 2 : ℝ)⁻¹ : ℂ)) :
    f =O[atTop] fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
  refine hf.trans (Asymptotics.IsBigO.of_bound (1 / 4) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hx.le, Real.rpow_ofNat, mul_pow]
  norm_num; ring_nf; rfl

private lemma dunklKernel_asymptotic_pos_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) :
    (fun x : ℝ ↦ dunklKernel ν (x : ℂ) /
        (((dunklNormConst ν / √(2 * Real.pi)) * Real.exp x * x ^ (-ν) : ℝ) : ℂ) -
        (1 - ((ν : ℂ) ^ 2 / (2 * (x : ℂ)))))
      =O[atTop] fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
  have hO := (Complex.kummerM_ofReal_asymptotic_isBigO (a := ν + 1) (b := 2 * ν + 1)
    (by linarith) (by linarith)).comp_tendsto (tendsto_id.const_mul_atTop zero_lt_two)
  refine isBigO_rpow_neg_two_of_inv_sq _ (hO.congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply, id_eq]
    have hnorm := dunklNormConst_eq_legendre (by linarith : -1 / 2 < ν)
    have hpow : (2 * x) ^ (ν + 1 - (2 * ν + 1)) = (2 : ℝ) ^ (-ν) * x ^ (-ν) := by
      rw [show ν + 1 - (2 * ν + 1) = -ν by ring, Real.mul_rpow two_pos.le hx.le]
    have h2 : (2 : ℝ) ^ (-ν) = ((2 : ℝ) ^ ν)⁻¹ := Real.rpow_neg two_pos.le ν
    have hexp : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add, two_mul]
    have hmul : (dunklNormConst ν / √(2 * Real.pi) * Real.exp x * x ^ (-ν) : ℝ) =
        Real.Gamma (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)) * Real.exp x * x ^ (-ν) := by
      have hsq : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hnorm]; field_simp [hsq]
    rw [dunklKernel_eq_exp_neg_mul_kummerM (by linarith) (x : ℂ),
      Complex.exp_neg, hmul, hpow, h2, hexp,
      show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
      show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
      show 2 * (ν : ℂ) + 1 = ((2 * ν + 1 : ℝ) : ℂ) by push_cast; ring]
    have hlin : (2 * ν + 1 - (ν + 1)) * (1 - (ν + 1)) / (2 * x) = -(ν ^ 2 / (2 * x)) := by ring
    rw [hlin]
    have hexpC : Complex.exp (x : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hden' : (Complex.exp (x : ℂ))⁻¹ *
        Complex.kummerM ((ν + 1 : ℝ) : ℂ) ((2 * ν + 1 : ℝ) : ℂ) ((2 * x : ℝ) : ℂ) /
        ((Real.Gamma (2 * ν + 1) / ((2 : ℝ) ^ ν * Real.Gamma (ν + 1)) *
          Real.exp x * x ^ (-ν) : ℝ) : ℂ) =
        Complex.kummerM ((ν + 1 : ℝ) : ℂ) ((2 * ν + 1 : ℝ) : ℂ) ((2 * x : ℝ) : ℂ) /
          (((Real.Gamma (2 * ν + 1) / Real.Gamma (ν + 1)) * (Real.exp x * Real.exp x) *
            ((2 : ℝ) ^ ν)⁻¹ * x ^ (-ν) : ℝ) : ℂ) := by
      push_cast; field_simp [hexpC]
    rw [hden']; push_cast; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    dsimp only [Function.comp_apply, id_eq]; push_cast; rfl

private lemma dunklKernel_asymptotic_neg_of_pos {ν : ℝ} (hν : 0 < ν) :
    (fun x : ℝ ↦ dunklKernel ν ((-x : ℝ) : ℂ) /
        (((ν * dunklNormConst ν / (2 * √(2 * Real.pi))) *
          Real.exp x * x ^ (-(ν + 1)) : ℝ) : ℂ) -
        (1 - (((ν ^ 2 - 1 : ℝ) : ℂ) / (2 * (x : ℂ)))))
      =O[atTop] fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
  have hO := (Complex.kummerM_ofReal_asymptotic_isBigO (a := ν) (b := 2 * ν + 1)
    hν (by linarith)).comp_tendsto (tendsto_id.const_mul_atTop zero_lt_two)
  refine isBigO_rpow_neg_two_of_inv_sq _ (hO.congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply, id_eq]
    have hnorm := dunklNormConst_eq_legendre (by linarith : -1 / 2 < ν)
    have hGν1 : Real.Gamma (ν + 1) = ν * Real.Gamma ν := Real.Gamma_add_one hν.ne'
    have hpow : (2 * x) ^ (ν - (2 * ν + 1)) = (2 : ℝ) ^ (-(ν + 1)) * x ^ (-(ν + 1)) := by
      rw [show ν - (2 * ν + 1) = -(ν + 1) by ring, Real.mul_rpow two_pos.le hx.le]
    have h2 : (2 : ℝ) ^ (-(ν + 1)) = ((2 : ℝ) ^ ν * 2)⁻¹ := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_add_one two_pos.ne']
    have hexp : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add, two_mul]
    rw [dunklKernel_eq_exp_mul_kummerM (by linarith) ((-x : ℝ) : ℂ),
      show -2 * ((-x : ℝ) : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
      show 2 * (ν : ℂ) + 1 = ((2 * ν + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_neg, hnorm, hGν1, hpow, h2, hexp]
    have hlin : (2 * ν + 1 - ν) * (1 - ν) / (2 * x) = -((ν ^ 2 - 1) / (2 * x)) := by ring
    rw [hlin]
    have hexpC : Complex.exp (x : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hsq : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hden_eq : (ν * (√(2 * Real.pi) * Real.Gamma (2 * ν + 1) / (2 ^ ν * (ν * Real.Gamma ν))) /
        (2 * √(2 * Real.pi)) * Real.exp x * x ^ (-(ν + 1)) : ℝ) =
        (Real.Gamma (2 * ν + 1) / Real.Gamma ν * Real.exp x *
          ((2 : ℝ) ^ ν * 2)⁻¹ * x ^ (-(ν + 1)) : ℝ) := by
      field_simp [hν.ne', hsq]
    rw [hden_eq]
    have hmul_eq : Complex.exp (-(x : ℂ)) *
        Complex.kummerM (ν : ℂ) ((2 * ν + 1 : ℝ) : ℂ) ((2 * x : ℝ) : ℂ) /
        ((Real.Gamma (2 * ν + 1) / Real.Gamma ν * Real.exp x *
          ((2 : ℝ) ^ ν * 2)⁻¹ * x ^ (-(ν + 1)) : ℝ) : ℂ) =
        Complex.kummerM (ν : ℂ) ((2 * ν + 1 : ℝ) : ℂ) ((2 * x : ℝ) : ℂ) /
          ((Real.Gamma (2 * ν + 1) / Real.Gamma ν * (Real.exp x * Real.exp x) *
            ((2 : ℝ) ^ ν * 2)⁻¹ * x ^ (-(ν + 1)) : ℝ) : ℂ) := by
      rw [Complex.exp_neg]; push_cast; field_simp [hexpC]
    rw [hmul_eq]; push_cast; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    dsimp only [Function.comp_apply, id_eq]; push_cast; rfl

private lemma isBigO_inv_mul_rpow_neg_two (f : ℝ → ℂ)
    (hf : f =O[atTop] fun x : ℝ ↦ x ^ (-(1 : ℝ))) :
    (fun x : ℝ ↦ ((x : ℂ))⁻¹ * f x) =O[atTop] fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
  have hinv : (fun x : ℝ ↦ ((x : ℂ))⁻¹) =O[atTop] fun x : ℝ ↦ x ^ (-(1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hx.le, Real.rpow_one, one_mul]
  refine (hinv.mul hf).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_add hx]; norm_num

private lemma dunklKernel_neg_ratio_isBigO_inv {μ : ℝ} (hμ : 0 < μ) :
    (fun x : ℝ ↦ dunklKernel μ ((-x : ℝ) : ℂ) /
        (((dunklNormConst μ / √(2 * Real.pi)) * Real.exp x * x ^ (-μ) : ℝ) : ℂ))
      =O[atTop] fun x : ℝ ↦ x ^ (-(1 : ℝ)) := by
  have hO := dunklKernel_asymptotic_neg_of_pos hμ
  have hlin : (fun x : ℝ ↦ dunklKernel μ ((-x : ℝ) : ℂ) /
      (((μ * dunklNormConst μ / (2 * √(2 * Real.pi))) * Real.exp x * x ^ (-(μ + 1)) : ℝ) : ℂ))
      =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    have h1 : (fun x : ℝ ↦ (1 : ℂ) - (((μ ^ 2 - 1 : ℝ) : ℂ) / (2 * (x : ℂ)))) =O[atTop]
        fun _ : ℝ ↦ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound (1 + |μ ^ 2 - 1| / 2) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [norm_one, mul_one]
      calc ‖(1 : ℂ) - (((μ ^ 2 - 1 : ℝ) : ℂ) / (2 * (x : ℂ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖((μ ^ 2 - 1 : ℝ) : ℂ) / (2 * (x : ℂ))‖ := norm_sub_le _ _
        _ ≤ 1 + |μ ^ 2 - 1| / 2 := by
            rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul,
              Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg (zero_lt_one.trans_le hx).le]
            gcongr; exact le_mul_of_one_le_right (by positivity) hx
    have hx2 : (fun x : ℝ ↦ x ^ (-(2 : ℝ))) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [norm_one, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx (by norm_num))
    simpa using (hO.trans hx2).add h1
  have hmul : (fun x : ℝ ↦ ((μ / 2 : ℝ) : ℂ) * ((x : ℂ)⁻¹) *
      (dunklKernel μ ((-x : ℝ) : ℂ) / (((μ * dunklNormConst μ / (2 * √(2 * Real.pi))) *
        Real.exp x * x ^ (-(μ + 1)) : ℝ) : ℂ))) =O[atTop] fun x : ℝ ↦ x ^ (-(1 : ℝ)) := by
    have hleft : (fun x : ℝ ↦ ((μ / 2 : ℝ) : ℂ) * ((x : ℂ)⁻¹)) =O[atTop]
        fun x : ℝ ↦ x ^ (-(1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound |μ / 2| ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
        Real.rpow_neg hx.le, Real.rpow_one]
    simpa using hleft.mul hlin
  refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpow : x ^ (-(μ + 1)) = x ^ (-μ) * x⁻¹ := by
    rw [show -(μ + 1) = -μ + (-1) by ring, Real.rpow_add hx, Real.rpow_neg_one]
  rw [hpow]; push_cast
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  field_simp [hxC, hμC]

/-- Large-argument two-term asymptotic expansion of `E_ν(x)` as `x → +∞` (`\eqref{Elargex}`)
for ALL `ν > -1/2`. -/
theorem dunklKernel_asymptotic_pos {ν : ℝ} (hν : -1 / 2 < ν) :
    (fun x : ℝ ↦ dunklKernel ν (x : ℂ) /
        (((dunklNormConst ν / √(2 * Real.pi)) * Real.exp x * x ^ (-ν) : ℝ) : ℂ) -
        (1 - ((ν : ℂ) ^ 2 / (2 * (x : ℂ)))))
      =O[atTop] fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
  have hμ : 0 < ν + 1 := by linarith
  have hO1 := dunklKernel_asymptotic_pos_of_nonneg hμ.le
  have hO2 := isBigO_inv_mul_rpow_neg_two _ (dunklKernel_neg_ratio_isBigO_inv hμ)
  have hO3 := isBigO_inv_mul_rpow_neg_two _ (hO1.trans (by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), one_mul]
    exact inv_anti₀ (by positivity) (by rw [Real.rpow_two x, Real.rpow_one]; nlinarith)))
  have hO4 : (fun x : ℝ ↦ (((2 * ν + 1) * (ν + 1) ^ 2 : ℝ) : ℂ) / (4 * (x : ℂ) ^ 2)) =O[atTop]
      fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|(2 * ν + 1) * (ν + 1) ^ 2| / 4) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hx.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hx.le, Real.rpow_ofNat,
      div_eq_mul_inv, mul_inv, mul_comm (4⁻¹ : ℝ), ← mul_assoc]
    ring_nf; rfl
  have hcomb := ((hO1.add (hO3.const_mul_left (((2 * ν + 1 : ℝ) / 2 : ℝ) : ℂ))).add
    (hO2.const_mul_left (((2 * ν + 1 : ℝ) / 2 : ℝ) : ℂ))).sub hO4
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h2ν : 2 * ν + 1 ≠ 0 := by linarith
  have h2νC : (2 * (ν : ℂ) + 1) ≠ 0 := by exact_mod_cast h2ν
  have hc1 := dunklNormConst_add_one (by linarith : ν ≠ -1 / 2)
  have hpow : x ^ (-(ν + 1)) = x ^ (-ν) * x⁻¹ := by
    rw [show -(ν + 1) = -ν + (-1) by ring, Real.rpow_add hx, Real.rpow_neg_one]
  have hnc : dunklNormConst ν ≠ 0 := (dunklNormConst_pos hν).ne'
  have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hrp : x ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hA1 : (((dunklNormConst (ν + 1) / √(2 * Real.pi)) * Real.exp x * x ^ (-(ν + 1)) : ℝ) : ℂ) =
      (((2 * ν + 1 : ℝ) : ℂ) / (x : ℂ)) *
        (((dunklNormConst ν / √(2 * Real.pi)) * Real.exp x * x ^ (-ν) : ℝ) : ℂ) := by
    rw [hc1, hpow]; push_cast; field_simp [hxC, hpi]
  rw [dunklKernel_shift hν (x : ℂ), Complex.ofReal_neg, hA1]
  have hden0 : (((dunklNormConst ν / √(2 * Real.pi)) * Real.exp x * x ^ (-ν) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast at *
  field_simp [hxC, h2νC, hden0]
  ring

/-- Large-argument two-term asymptotic expansion of `E_ν(-x)` as `x → +∞` (`\eqref{Elargex}`)
for ALL `ν > -1/2` with `ν ≠ 0`. -/
theorem dunklKernel_asymptotic_neg {ν : ℝ} (hν : -1 / 2 < ν) (hν0 : ν ≠ 0) :
    (fun x : ℝ ↦ dunklKernel ν ((-x : ℝ) : ℂ) /
        (((ν * dunklNormConst ν / (2 * √(2 * Real.pi))) *
          Real.exp x * x ^ (-(ν + 1)) : ℝ) : ℂ) -
        (1 - (((ν ^ 2 - 1 : ℝ) : ℂ) / (2 * (x : ℂ)))))
      =O[atTop] fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
  have hμ : 0 < ν + 1 := by linarith
  have hOp := dunklKernel_asymptotic_pos_of_nonneg hμ.le
  have hOn := dunklKernel_asymptotic_neg_of_pos hμ
  have hOn_inv : (fun x : ℝ ↦ (x : ℂ)⁻¹ * (dunklKernel (ν + 1) ((-x : ℝ) : ℂ) /
      (((ν + 1) * dunklNormConst (ν + 1) / (2 * √(2 * Real.pi)) *
        Real.exp x * x ^ (-(ν + 1 + 1)) : ℝ) : ℂ) -
      (1 - ((((ν + 1) ^ 2 - 1 : ℝ) : ℂ) / (2 * (x : ℂ)))))) =O[atTop]
      fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
    refine isBigO_inv_mul_rpow_neg_two _ (hOn.trans ?_)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), one_mul]
    exact inv_anti₀ (by positivity) (by rw [Real.rpow_two x, Real.rpow_one]; nlinarith)
  have hOn_inv2 : (fun x : ℝ ↦ (x : ℂ)⁻¹ * (dunklKernel (ν + 1) ((-x : ℝ) : ℂ) /
      (((ν + 1) * dunklNormConst (ν + 1) / (2 * √(2 * Real.pi)) *
        Real.exp x * x ^ (-(ν + 1 + 1)) : ℝ) : ℂ) - 1)) =O[atTop]
      fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
    have hsq : (fun x : ℝ ↦ ((((ν + 1) ^ 2 - 1 : ℝ) : ℂ) / (2 * (x : ℂ) ^ 2))) =O[atTop]
        fun x : ℝ ↦ x ^ (-(2 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound (|((ν + 1) ^ 2 - 1)| / 2) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hx.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hx.le, Real.rpow_ofNat,
        div_eq_mul_inv, mul_inv, mul_comm (2⁻¹ : ℝ), ← mul_assoc]
      ring_nf; rfl
    refine (hOn_inv.sub hsq).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    ring
  have hcomb := ((hOp.const_mul_left (((2 * ν + 1 : ℝ) / ν : ℝ) : ℂ)).sub
    (hOn.const_mul_left (((ν + 1 : ℝ) / ν : ℝ) : ℂ))).add
    (hOn_inv2.const_mul_left ((((ν + 1) * (2 * ν + 1) / (2 * ν) : ℝ) : ℂ)))
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0
  have h2νC : (2 * (ν : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : 2 * ν + 1 ≠ 0)
  have hc1 := dunklNormConst_add_one (by linarith : ν ≠ -1 / 2)
  have hpow2 : x ^ (-(ν + 1 + 1)) = x ^ (-(ν + 1)) * x⁻¹ := by
    rw [show -(ν + 1 + 1) = -(ν + 1) + (-1) by ring, Real.rpow_add hx, Real.rpow_neg_one]
  have hnc : dunklNormConst ν ≠ 0 := (dunklNormConst_pos hν).ne'
  have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden0 : (((ν * dunklNormConst ν / (2 * √(2 * Real.pi))) *
      Real.exp x * x ^ (-(ν + 1)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hν0 hnc) (by positivity))
      (Real.exp_pos x).ne') (Real.rpow_pos_of_pos hx _).ne')
  have hA1 : (((dunklNormConst (ν + 1) / √(2 * Real.pi)) * Real.exp x * x ^ (-(ν + 1)) : ℝ) : ℂ) =
      ((2 * (2 * ν + 1) / ν : ℝ) : ℂ) *
        (((ν * dunklNormConst ν / (2 * √(2 * Real.pi))) *
          Real.exp x * x ^ (-(ν + 1)) : ℝ) : ℂ) := by
    rw [hc1]; push_cast; field_simp [hνC, hpi]
  have hB1 : ((((ν + 1) * dunklNormConst (ν + 1) / (2 * √(2 * Real.pi)) *
      Real.exp x * x ^ (-(ν + 1 + 1)) : ℝ) : ℂ)) =
      ((((ν + 1) * (2 * ν + 1) / ν : ℝ) : ℂ) / (x : ℂ)) *
        (((ν * dunklNormConst ν / (2 * √(2 * Real.pi))) *
          Real.exp x * x ^ (-(ν + 1)) : ℝ) : ℂ) := by
    rw [hc1, hpow2]; push_cast; field_simp [hνC, hxC, hpi]
  have hμC : (ν : ℂ) + 1 ≠ 0 := by exact_mod_cast hμ.ne'
  have hncC : (dunklNormConst ν : ℂ) ≠ 0 := by exact_mod_cast hnc
  have hpiC : (√(2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast hpi
  have hexpC : Complex.exp (x : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hrpC : ((x ^ (-(ν + 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
  rw [dunklKernel_shift hν ((-x : ℝ) : ℂ), Complex.ofReal_neg, neg_neg, hA1, hB1]
  push_cast at *
  field_simp [hxC, hνC, h2νC, hμC, hncC, hpiC, hexpC, hrpC, hden0]
  ring

/-- Counterexample showing the printed `\eqref{Elargex}` asymptotic prefactor for `E_ν(-x)`
vanishes identically at `ν = 0`, whereas `E_0(-x) = exp (-x) ≠ 0`. -/
theorem dunklKernel_neg_asymptotic_zero_counterexample (x : ℝ) :
    dunklKernel 0 ((-x : ℝ) : ℂ) = Complex.exp (-(x : ℂ)) ∧
      dunklKernel 0 ((-x : ℝ) : ℂ) ≠ 0 ∧
      ((0 : ℝ) * dunklNormConst 0 / (2 * √(2 * Real.pi))) *
        Real.exp x * x ^ (-(0 + 1 : ℝ)) = 0 := by
  refine ⟨?_, ?_, by simp⟩
  · rw [dunklKernel_zero_order, Complex.ofReal_neg]
  · rw [dunklKernel_zero_order]; exact Complex.exp_ne_zero _

/-! ### 3. Dunkl Derivative and Momentum Eigenfunction Equations -/

theorem dunklDiff_pow_complex (ν : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun w : ℂ ↦ w ^ n) z + ν / z * (z ^ n - (-z) ^ n) =
      dunklNum ν n * z ^ (n - 1) := by
  cases n with
  | zero => simp [dunklNum_zero]
  | succ m =>
    have hd : deriv (fun w : ℂ ↦ w ^ (m + 1)) z = ((m : ℂ) + 1) * z ^ m := by
      rw [(hasDerivAt_pow (m + 1) z).deriv]; push_cast; ring
    rw [hd, Nat.add_sub_cancel, pow_succ (-z) m, neg_pow z m, pow_succ z m,
      dunklNum_def, Nat.cast_succ]
    field_simp [hz]
    rw [pow_succ (-1 : ℂ) m]; ring

theorem dunklDiff_pow_real (ν : ℂ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun y : ℝ ↦ (y : ℂ) ^ n) x + ν / (x : ℂ) * ((x : ℂ) ^ n - ((-x : ℝ) : ℂ) ^ n) =
      dunklNum ν n * (x : ℂ) ^ (n - 1) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) x := by
    simpa using (hasDerivAt_pow n (x : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun w : ℂ ↦ w ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) (x : ℂ) :=
    hasDerivAt_pow n (x : ℂ)
  rw [h1.deriv, ← h2.deriv, Complex.ofReal_neg]
  exact dunklDiff_pow_complex ν n hxC

theorem mul_deriv_dunklKernel_add {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    z * deriv (dunklKernel ν) z + (ν : ℂ) * (dunklKernel ν z - dunklKernel ν (-z)) =
      z * dunklKernel ν z := by
  set a : ℂ := (ν : ℂ) + 1
  set b : ℂ := 2 * (ν : ℂ) + 1
  have hb : ∀ n : ℕ, b + n ≠ 0 := kummer_b_ne_zero hν
  have heq : dunklKernel ν = fun w ↦ Complex.exp (-w) * Complex.kummerM a b (2 * w) :=
    funext (dunklKernel_eq_exp_neg_mul_kummerM hν)
  have hd : HasDerivAt (dunklKernel ν)
      (-Complex.exp (-z) * Complex.kummerM a b (2 * z) +
        2 * Complex.exp (-z) * (a / b) * Complex.kummerM (a + 1) (b + 1) (2 * z)) z := by
    rw [heq]
    have h1 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (-Complex.exp (-z)) z := by
      simpa using (hasDerivAt_id' z).neg.cexp
    have h2 : HasDerivAt (fun u : ℂ ↦ Complex.kummerM a b (2 * u))
        ((a / b * Complex.kummerM (a + 1) (b + 1) (2 * z)) * 2) z :=
      (Complex.hasDerivAt_kummerM a hb (2 * z)).comp z
        (((hasDerivAt_id' z).const_mul (2 : ℂ)).congr_deriv (by ring))
    exact (h1.mul h2).congr_deriv (by ring)
  rw [hd.deriv, dunklKernel_eq_exp_neg_mul_kummerM hν z, dunklKernel_eq_exp_mul_kummerM hν (-z),
    show -2 * -z = 2 * z by ring]
  have hrel := kummerM_dunkl_relation hν (2 * z)
  rw [show (ν : ℂ) + 2 = a + 1 by simp only [a]; ring,
    show 2 * (ν : ℂ) + 2 = b + 1 by simp only [b]; ring,
    show 2 * (ν : ℂ) + 1 = b by rfl, show (ν : ℂ) + 1 = a by rfl] at hrel
  linear_combination Complex.exp (-z) * hrel

theorem deriv_dunklKernel_zero {ν : ℝ} (hν : -1 / 2 < ν) :
    deriv (dunklKernel ν) 0 = (2 * (ν : ℂ) + 1)⁻¹ := by
  set a : ℂ := (ν : ℂ) + 1
  set b : ℂ := 2 * (ν : ℂ) + 1
  have hb : ∀ n : ℕ, b + n ≠ 0 := kummer_b_ne_zero hν
  have hb0 : b ≠ 0 := by simpa using hb 0
  have heq : dunklKernel ν = fun w ↦ Complex.exp (-w) * Complex.kummerM a b (2 * w) :=
    funext (dunklKernel_eq_exp_neg_mul_kummerM hν)
  have hd : HasDerivAt (dunklKernel ν) (-1 + 2 * (a / b)) 0 := by
    rw [heq]
    have h1 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).neg.cexp
    have h2 : HasDerivAt (fun u : ℂ ↦ Complex.kummerM a b (2 * u)) (2 * (a / b)) 0 := by
      have hkm := (Complex.hasDerivAt_kummerM a hb (2 * 0)).comp (0 : ℂ)
        ((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ))
      rw [mul_zero, Complex.kummerM_zero_right, mul_one, mul_one] at hkm
      exact hkm.congr_deriv (by ring)
    have hm := h1.mul h2
    rw [mul_zero, Complex.kummerM_zero_right, neg_zero, Complex.exp_zero, mul_one] at hm
    exact hm.congr_deriv (by ring)
  rw [hd.deriv]; field_simp [hb0]; simp only [a, b]; ring

theorem dunklDiff_dunklKernel_complex {ν : ℝ} (hν : -1 / 2 < ν) (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun w : ℂ ↦ dunklKernel ν (a * w)) z +
        (ν : ℂ) / z * (dunklKernel ν (a * z) - dunklKernel ν (a * (-z))) =
      a * dunklKernel ν (a * z) := by
  have hd : HasDerivAt (fun w : ℂ ↦ dunklKernel ν (a * w))
      (deriv (dunklKernel ν) (a * z) * a) z :=
    ((differentiable_dunklKernel hν (a * z)).hasDerivAt).comp z
      (((hasDerivAt_id' z).const_mul a).congr_deriv (by ring))
  rw [hd.deriv]
  have hid := mul_deriv_dunklKernel_add hν (a * z)
  rw [show a * (-z) = -(a * z) by ring]
  field_simp [hz]; linear_combination hid

theorem dunklDiff_dunklKernel_real {ν : ℝ} (hν : -1 / 2 < ν) (a : ℂ) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun y : ℝ ↦ dunklKernel ν (a * (y : ℂ))) x +
        (ν : ℂ) / (x : ℂ) *
          (dunklKernel ν (a * (x : ℂ)) - dunklKernel ν (a * ((-x : ℝ) : ℂ))) =
      a * dunklKernel ν (a * (x : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hdC : HasDerivAt (fun w : ℂ ↦ dunklKernel ν (a * w))
      (deriv (dunklKernel ν) (a * (x : ℂ)) * a) (x : ℂ) :=
    ((differentiable_dunklKernel hν (a * (x : ℂ))).hasDerivAt).comp (x : ℂ)
      (((hasDerivAt_id' (x : ℂ)).const_mul a).congr_deriv (by ring))
  have hd := hdC.comp_ofReal
  rw [hd.deriv, ← hdC.deriv, Complex.ofReal_neg]
  exact dunklDiff_dunklKernel_complex hν a hxC

theorem dunklDiff_dunklKernel_real_zero {ν : ℝ} (hν : -1 / 2 < ν) (a : ℂ) :
    (1 + 2 * (ν : ℂ)) * deriv (fun y : ℝ ↦ dunklKernel ν (a * (y : ℂ))) 0 =
      a * dunklKernel ν (a * (0 : ℝ)) := by
  have h2ν : 2 * (ν : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : 2 * ν + 1 ≠ 0)
  have hdC : HasDerivAt (fun w : ℂ ↦ dunklKernel ν (a * w))
      (deriv (dunklKernel ν) 0 * a) (0 : ℂ) := by
    have h0 : deriv (dunklKernel ν) (a * (0 : ℂ)) = deriv (dunklKernel ν) 0 := by simp
    rw [← h0]
    exact ((differentiable_dunklKernel hν (a * (0 : ℂ))).hasDerivAt).comp (0 : ℂ)
      (((hasDerivAt_id' (0 : ℂ)).const_mul a).congr_deriv (by ring))
  have hd := hdC.comp_ofReal
  rw [hd.deriv, deriv_dunklKernel_zero hν, Complex.ofReal_zero, mul_zero, dunklKernel_zero,
    mul_one]
  field_simp [h2ν]; ring

theorem dunklMomentum_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) (ħ k : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ((ħ : ℂ) / Complex.I) *
        (deriv (fun y : ℝ ↦ dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))) x +
          (ν : ℂ) / (x : ℂ) *
            (dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) -
              dunklKernel ν (Complex.I * (k : ℂ) * ((-x : ℝ) : ℂ)))) =
      ((ħ * k : ℝ) : ℂ) * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) := by
  have heig := dunklDiff_dunklKernel_real hν (Complex.I * (k : ℂ)) hx
  simp only [mul_assoc] at heig ⊢
  rw [heig]; push_cast; field_simp [Complex.I_ne_zero]

end Papers.arxiv_2312_12895

end
