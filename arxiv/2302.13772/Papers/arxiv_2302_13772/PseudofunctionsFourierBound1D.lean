module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.PseudofunctionsProduct1D

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Global Sobolev Regularity and Frequency Bounds for Localized `(x + i0)^λ`

This module formalizes Remark `\ref{rem:HsPrpoertiesOfPseudofunctions}` (b) (`Section 2`, line 261)
and establishes the frequency-side convolution representation `fourierConvXPlusI0Fun` together with
its continuity, rapid decay on `(-∞, 0]`, and high-frequency upper bound on `[1, ∞)` for
Heiko Gimperlein and Michael Oberguggenberger, *"Solutions to semilinear wave equations of very
low regularity"* (`arXiv:2302.13772`).

## Source correspondence

`main.tex`:
* Section 2 (`Remark \ref{rem:HsPrpoertiesOfPseudofunctions}`, line 261):
  `rem_HsPropertiesOfPseudofunctions_b`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section PseudofunctionsSobolev1D

/-- **Remark `\ref{rem:HsPrpoertiesOfPseudofunctions}` (b)** (`Section 2`, line 261):
For `λ < 0`, `(x + i0)^λ ∈ H^s(\mathbb{R})` if and only if `λ < -1/2` and `s < λ + 1/2`. -/
theorem rem_HsPropertiesOfPseudofunctions_b {lam s : ℝ} (hlam : lam < 0) :
    (xPlusI0Tempered lam).MemSobolev s 2 ↔ lam < -(1 / 2 : ℝ) ∧ s < lam + 1 / 2 := by
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    fourier_xPlusI0Tempered hlam]
  let c : ℂ := (((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero ?_ ?_)) (Complex.exp_ne_zero _)
    · exact (Real.rpow_pos_of_pos (by positivity) _).ne'
    · exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  let W : ℝ → ℂ := fun ξ ↦
    c * (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * xiPlusFun ((-lam - 1 : ℝ) : ℂ) ξ
  have hW_meas : AEStronglyMeasurable W volume := by
    have hw_cont : Continuous (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
          Or.inl (by dsimp; positivity : ((fun _ : ℝ ↦ (1 : ℝ)) + (fun a : ℝ ↦ ‖a‖) ^ 2) x ≠ 0))
    exact (hw_cont.aestronglyMeasurable.const_mul c).mul
      (isPolyLocInt_xiPlusFun (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith)).1
  have hW_norm_sq : ∀ ξ : ℝ, ‖W ξ‖ ^ 2 =
      ‖c‖ ^ 2 * (if 0 < ξ then (1 + ξ ^ 2) ^ s * ξ ^ (-2 * lam - 2) else 0) := fun ξ ↦ by
    dsimp [W]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |ξ| ^ 2) _)]
    have hsq_s : ((1 + |ξ| ^ 2) ^ (s / 2)) ^ 2 = (1 + ξ ^ 2) ^ s := by
      rw [← Real.rpow_natCast ((1 + |ξ| ^ 2) ^ (s / 2)) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + |ξ| ^ 2)]
      have h1 : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
      rw [h1]
      congr 1; ring
    rw [hsq_s]
    by_cases hξ0 : 0 < ξ
    · have hsq_ξ : (ξ ^ (-lam - 1)) ^ 2 = ξ ^ (-2 * lam - 2) := by
        rw [← Real.rpow_natCast (ξ ^ (-lam - 1)) 2, ← Real.rpow_mul hξ0.le]
        congr 1; norm_num; ring
      simp only [xiPlusFun_def, hξ0, ↓reduceIte, Complex.norm_cpow_eq_rpow_re_of_pos hξ0,
        Complex.ofReal_re, hsq_ξ]
      ring
    · simp [xiPlusFun_def, hξ0]
  have hW_poly : IsPolyLocInt W := by
    have h1 := isPolyLocInt_xiPlusFun (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith)
    obtain ⟨N, hN⟩ := h1.2
    let M : ℕ := N + Nat.ceil (max 0 s) + 1
    have hbr_cont : Continuous (japaneseBracket : ℝ → ℝ) := continuous_japaneseBracket
    refine ⟨hW_meas, M, (hN.const_mul ‖c‖).mono' (hW_meas.norm.mul
      ((hbr_cont.rpow_const fun _ ↦ Or.inl (japaneseBracket_pos _).ne').aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)⟩
    have hbr_pos : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    have hbr1 : 1 ≤ japaneseBracket ξ := one_le_japaneseBracket ξ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hbr_pos.le _))]
    dsimp [W]
    have hbr_sq : 1 + |ξ| ^ 2 = japaneseBracket ξ ^ 2 := by
      rw [japaneseBracket_def, Real.norm_eq_abs, Real.sq_sqrt (by positivity)]
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), hbr_sq,
      ← Real.rpow_natCast (japaneseBracket ξ) 2, ← Real.rpow_mul hbr_pos.le]
    have h2s : ((2 : ℕ) : ℝ) * (s / 2) = s := by norm_num; ring
    rw [h2s]
    have hs_le : s ≤ (Nat.ceil (max 0 s) : ℝ) := le_trans (le_max_right 0 s) (Nat.le_ceil _)
    have hM_le : s - (M : ℝ) ≤ -(N : ℝ) := by dsimp [M]; push_cast; linarith
    calc
      ‖c‖ * japaneseBracket ξ ^ s * ‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) ξ‖ *
          japaneseBracket ξ ^ (-(M : ℝ))
          = ‖c‖ * (‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) ξ‖ *
              (japaneseBracket ξ ^ s * japaneseBracket ξ ^ (-(M : ℝ)))) := by ring
      _ ≤ ‖c‖ * (‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) ξ‖ *
              japaneseBracket ξ ^ (-(N : ℝ))) := by
            rw [← Real.rpow_add hbr_pos]
            gcongr
            linarith
  constructor
  · rintro ⟨g, hg⟩
    have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] W := by
      refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq g
        hW_poly.locallyIntegrable fun η ↦ ?_
      rw [← hg, TemperedDistribution.smulLeftCLM_apply_apply, smul_apply, xiPlusTempered_def,
        temperedOfPolyLocInt_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have htemp : (fun y : ℝ ↦ (((1 + ‖y‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
        fun_prop
      dsimp only [W, c]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp]
      simp only [smul_eq_mul]
      ring_nf
    have hW_memLp : MemLp W 2 volume := (Lp.memLp g).ae_eq hg_ae
    have hW_sq_int : Integrable (fun ξ : ℝ ↦ ‖W ξ‖ ^ 2) volume := by
      simpa using hW_memLp.integrable_norm_rpow (by norm_num) (by norm_num)
    have hc_sq_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc_ne)
    have hIoi_int : IntegrableOn (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ s * ξ ^ (-2 * lam - 2))
        (Set.Ioi 0) := by
      have h2 : IntegrableOn (fun ξ : ℝ ↦ (‖c‖ ^ 2)⁻¹ * ‖W ξ‖ ^ 2) (Set.Ioi 0) :=
        (hW_sq_int.integrableOn (s := Set.Ioi 0)).const_mul (‖c‖ ^ 2)⁻¹
      refine h2.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
      have hξ0 : 0 < ξ := hξ
      dsimp only
      rw [hW_norm_sq]
      simp only [hξ0, ↓reduceIte]
      rw [← mul_assoc, inv_mul_cancel₀ hc_sq_pos.ne', one_mul]
    refine ⟨?_, ?_⟩
    · have hIoo_int : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-2 * lam - 2)) (Set.Ioo 0 1) := by
        let m : ℝ := min 1 ((2 : ℝ) ^ s)
        have hm_pos : 0 < m := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two s)
        refine ((hIoi_int.mono_set Set.Ioo_subset_Ioi_self).const_mul m⁻¹).mono'
          ((continuous_id.measurable.pow_const _).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun ξ hξ ↦ ?_
        have hξ0 : 0 < ξ := hξ.1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hξ0.le _)]
        have hm_le : m ≤ (1 + ξ ^ 2) ^ s := by
          by_cases hs0 : 0 ≤ s
          · exact le_trans (min_le_left _ _)
              (Real.one_le_rpow (by nlinarith [sq_nonneg ξ]) hs0)
          · push Not at hs0
            exact le_trans (min_le_right _ _)
              (Real.rpow_le_rpow_of_nonpos (by positivity)
                (by nlinarith [hξ.2, sq_nonneg ξ]) hs0.le)
        calc
          ξ ^ (-2 * lam - 2) = m⁻¹ * (m * ξ ^ (-2 * lam - 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
          _ ≤ m⁻¹ * ((1 + ξ ^ 2) ^ s * ξ ^ (-2 * lam - 2)) := by gcongr
      by_contra hnot
      push Not at hnot
      have hexp_le : -2 * lam - 2 ≤ -1 := by linarith
      have hinv_ioc : IntegrableOn (fun ξ : ℝ ↦ ξ⁻¹) (Set.Ioc 0 1) := by
        refine (hIoo_int.congr_set_ae Ioo_ae_eq_Ioc.symm).mono'
          (measurable_id.inv.aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦ ?_
        have hξ0 : 0 < ξ := hξ.1
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hξ0.le), ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hξ0 hξ.2 hexp_le
      have hinv_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_ioc
      rcases intervalIntegrable_inv_iff.mp hinv_int with h01 | h0mem
      · norm_num at h01
      · exact h0mem Set.left_mem_uIcc
    · have hIoi1_int : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * s - 2 * lam - 2)) (Set.Ioi 1) := by
        let m : ℝ := min 1 ((2 : ℝ) ^ s)
        have hm_pos : 0 < m := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two s)
        refine ((hIoi_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul m⁻¹).mono'
          ((continuous_id.measurable.pow_const _).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_
        have hξ1 : 1 < ξ := hξ
        have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hξ0.le _)]
        have hm_le : m * ξ ^ (2 * s) ≤ (1 + ξ ^ 2) ^ s := by
          have hsq : ξ ^ (2 * s) = (ξ ^ 2) ^ s := by
            have h2 : ξ ^ 2 = ξ ^ (2 : ℝ) := (Real.rpow_natCast ξ 2).symm
            rw [h2, ← Real.rpow_mul hξ0.le]
          by_cases hs0 : 0 ≤ s
          · calc
              m * ξ ^ (2 * s) ≤ 1 * ξ ^ (2 * s) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hξ0.le _)
              _ = (ξ ^ 2) ^ s := by rw [one_mul, hsq]
              _ ≤ (1 + ξ ^ 2) ^ s := Real.rpow_le_rpow (sq_nonneg ξ) (by linarith) hs0
          · push Not at hs0
            calc
              m * ξ ^ (2 * s) ≤ (2 : ℝ) ^ s * (ξ ^ 2) ^ s := by
                rw [← hsq]
                exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hξ0.le _)
              _ = (2 * ξ ^ 2) ^ s := (Real.mul_rpow zero_le_two (sq_nonneg ξ)).symm
              _ ≤ (1 + ξ ^ 2) ^ s :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hs0.le
        have hpow_split : ξ ^ (2 * s - 2 * lam - 2) = ξ ^ (2 * s) * ξ ^ (-2 * lam - 2) := by
          rw [← Real.rpow_add hξ0]; congr 1; ring
        rw [hpow_split]
        calc
          ξ ^ (2 * s) * ξ ^ (-2 * lam - 2)
              = m⁻¹ * ((m * ξ ^ (2 * s)) * ξ ^ (-2 * lam - 2)) := by
                  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
          _ ≤ m⁻¹ * ((1 + ξ ^ 2) ^ s * ξ ^ (-2 * lam - 2)) := by gcongr
      have hlt := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hIoi1_int
      linarith
  · rintro ⟨hlam_half, hs_lt⟩
    have hW_memLp : MemLp W 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hW_meas]
      simp_rw [hW_norm_sq]
      refine Integrable.const_mul ?_ (‖c‖ ^ 2)
      rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioi (0 : ℝ))]
      refine IntegrableOn.union ?_ ?_
      · rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
        refine IntegrableOn.union ?_ ?_
        · let M1 : ℝ := max 1 ((2 : ℝ) ^ s)
          have h1 : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-2 * lam - 2)) (Set.Ioc 0 1) :=
            (intervalIntegral.intervalIntegrable_rpow' (r := -2 * lam - 2)
              (by linarith) (a := 0) (b := 1)).1
          refine (h1.const_mul M1).mono'
            ((((continuous_const.add (continuous_pow 2)).measurable.pow_const s).mul
              (continuous_id.measurable.pow_const _)).ite measurableSet_Ioi
              measurable_const).aestronglyMeasurable ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦ ?_
          have hξ0 : 0 < ξ := hξ.1
          simp only [hξ0, ↓reduceIte]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg hξ0.le _))]
          have hM1_le : (1 + ξ ^ 2) ^ s ≤ M1 := by
            by_cases hs0 : 0 ≤ s
            · exact le_trans (Real.rpow_le_rpow (by positivity)
                (by nlinarith [hξ.2, sq_nonneg ξ]) hs0) (le_max_right _ _)
            · push Not at hs0
              exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos
                (by nlinarith [sq_nonneg ξ]) hs0.le) (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right hM1_le (Real.rpow_nonneg hξ0.le _)
        · let M2 : ℝ := max 1 ((2 : ℝ) ^ s)
          have h2 : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * s - 2 * lam - 2)) (Set.Ioi 1) :=
            integrableOn_Ioi_rpow_of_lt (a := 2 * s - 2 * lam - 2) (by linarith) zero_lt_one
          refine (h2.const_mul M2).mono'
            ((((continuous_const.add (continuous_pow 2)).measurable.pow_const s).mul
              (continuous_id.measurable.pow_const _)).ite measurableSet_Ioi
              measurable_const).aestronglyMeasurable ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_
          have hξ1 : 1 < ξ := hξ
          have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ1
          simp only [hξ0, ↓reduceIte]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg hξ0.le _))]
          have hM2_le : (1 + ξ ^ 2) ^ s ≤ M2 * ξ ^ (2 * s) := by
            have hsq : ξ ^ (2 * s) = (ξ ^ 2) ^ s := by
              have h2' : ξ ^ 2 = ξ ^ (2 : ℝ) := (Real.rpow_natCast ξ 2).symm
              rw [h2', ← Real.rpow_mul hξ0.le]
            by_cases hs0 : 0 ≤ s
            · calc
                (1 + ξ ^ 2) ^ s ≤ (2 * ξ ^ 2) ^ s :=
                  Real.rpow_le_rpow (by positivity) (by nlinarith) hs0
                _ = (2 : ℝ) ^ s * (ξ ^ 2) ^ s := Real.mul_rpow zero_le_two (sq_nonneg ξ)
                _ ≤ M2 * ξ ^ (2 * s) := by
                    rw [← hsq]
                    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ0.le _)
            · push Not at hs0
              have h1 : (1 + ξ ^ 2) ^ s ≤ (ξ ^ 2) ^ s :=
                Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero hξ0.ne') (by linarith) hs0.le
              rw [← hsq] at h1
              calc
                (1 + ξ ^ 2) ^ s ≤ ξ ^ (2 * s) := h1
                _ = 1 * ξ ^ (2 * s) := (one_mul _).symm
                _ ≤ M2 * ξ ^ (2 * s) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ0.le _)
          have hpow_split : ξ ^ (2 * s - 2 * lam - 2) = ξ ^ (2 * s) * ξ ^ (-2 * lam - 2) := by
            rw [← Real.rpow_add hξ0]; congr 1; ring
          rw [hpow_split]
          calc
            (1 + ξ ^ 2) ^ s * ξ ^ (-2 * lam - 2)
                ≤ (M2 * ξ ^ (2 * s)) * ξ ^ (-2 * lam - 2) :=
                  mul_le_mul_of_nonneg_right hM2_le (Real.rpow_nonneg hξ0.le _)
            _ = M2 * (ξ ^ (2 * s) * ξ ^ (-2 * lam - 2)) := by ring
      · refine (integrableOn_zero (μ := volume) (s := (Set.Ioi (0 : ℝ))ᶜ)).congr_fun
          (fun ξ hξ ↦ ?_) measurableSet_Ioi.compl
        have hnot : ¬ (0 < ξ) := hξ
        simp [hnot]
    refine ⟨hW_memLp.toLp W, ?_⟩
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      smul_apply, xiPlusTempered_def, temperedOfPolyLocInt_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (hW_memLp.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    have htemp : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    dsimp only
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply htemp]
    dsimp only [W, c]
    simp only [smul_eq_mul]
    ring_nf

/-- Peetre's inequality in inverse power form:
`⟨x⟩^{-K} ⟨y⟩^{-K} ≤ 2^K ⟨x - y⟩^{-K}`. -/
theorem peetre_sub_le (x y : ℝ) (K : ℕ) :
    japaneseBracket x ^ (-(K : ℝ)) * japaneseBracket y ^ (-(K : ℝ)) ≤
      (2 : ℝ) ^ K * japaneseBracket (x - y) ^ (-(K : ℝ)) := by
  have hbr_x : 0 < japaneseBracket x := japaneseBracket_pos x
  have hbr_y : 0 < japaneseBracket y := japaneseBracket_pos y
  have hbr_xy : 0 < japaneseBracket (x - y) := japaneseBracket_pos (x - y)
  have hxy_le : japaneseBracket (x - y) ≤ 2 * japaneseBracket x * japaneseBracket y := by
    have htri : |x - y| ≤ |x| + |y| := abs_sub x y
    have hsq0 : |x - y| ^ 2 ≤ (|x| + |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hsq1 : 1 + |x - y| ^ 2 ≤ 4 * ((1 + |x| ^ 2) * (1 + |y| ^ 2)) := by
      have hx0 : 0 ≤ |x| := abs_nonneg x
      have hy0 : 0 ≤ |y| := abs_nonneg y
      nlinarith [sq_nonneg (|x| - |y|), sq_nonneg (|x| * |y|)]
    have hsqrt := Real.sqrt_le_sqrt hsq1
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity)] at hsqrt
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at hsqrt
    simpa [japaneseBracket_def, Real.norm_eq_abs, mul_assoc] using hsqrt
  have hpow_le : japaneseBracket (x - y) ^ (K : ℝ) ≤
      (2 : ℝ) ^ K * (japaneseBracket x ^ (K : ℝ) * japaneseBracket y ^ (K : ℝ)) := by
    calc
      japaneseBracket (x - y) ^ (K : ℝ)
          ≤ (2 * japaneseBracket x * japaneseBracket y) ^ (K : ℝ) :=
            Real.rpow_le_rpow hbr_xy.le hxy_le (Nat.cast_nonneg K)
      _ = (2 * japaneseBracket x * japaneseBracket y) ^ K := Real.rpow_natCast _ K
      _ = (2 : ℝ) ^ K * (japaneseBracket x ^ K * japaneseBracket y ^ K) := by ring
      _ = (2 : ℝ) ^ K * (japaneseBracket x ^ (K : ℝ) * japaneseBracket y ^ (K : ℝ)) := by
            rw [Real.rpow_natCast, Real.rpow_natCast]
  rw [Real.rpow_neg hbr_x.le, Real.rpow_neg hbr_y.le, Real.rpow_neg hbr_xy.le,
    ← mul_inv_rev, mul_comm (japaneseBracket y ^ (K : ℝ)) (japaneseBracket x ^ (K : ℝ)),
    ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hbr_xy K),
    inv_mul_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hbr_x K) (Real.rpow_pos_of_pos hbr_y K))]
  linarith

/-- Uniform Japanese-bracket decay bound for a Schwartz function `φ : 𝓢(ℝ, ℂ)` of order `K`. -/
theorem schwartz_norm_le_japaneseBracket_rpow (φ : 𝓢(ℝ, ℂ)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, ‖φ z‖ ≤ C * japaneseBracket z ^ (-(K : ℝ)) := by
  obtain ⟨C1, hC1⟩ := φ.decay' K 0
  obtain ⟨C0, hC0⟩ := φ.decay' 0 0
  let M : ℝ := max 0 (max C1 C0)
  refine ⟨(2 : ℝ) ^ K * (2 * M), by positivity, fun z ↦ ?_⟩
  have hbr_pos : 0 < japaneseBracket z := japaneseBracket_pos z
  have hbr_le : japaneseBracket z ≤ 1 + |z| := by
    have hsq : 1 + ‖z‖ ^ 2 ≤ (1 + |z|) ^ 2 := by
      have := abs_nonneg z
      rw [Real.norm_eq_abs]
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), ← japaneseBracket_def] at hsqrt
  have hpow_le : japaneseBracket z ^ (K : ℝ) ≤ (2 : ℝ) ^ K * (1 + |z| ^ K) := by
    calc
      japaneseBracket z ^ (K : ℝ) ≤ (1 + |z|) ^ (K : ℝ) :=
        Real.rpow_le_rpow hbr_pos.le hbr_le (Nat.cast_nonneg K)
      _ = (1 + |z|) ^ K := Real.rpow_natCast _ K
      _ ≤ (2 : ℝ) ^ K * (1 + |z| ^ K) := by
        by_cases h1 : |z| ≤ 1
        · calc
            (1 + |z|) ^ K ≤ (2 : ℝ) ^ K := by gcongr; linarith
            _ ≤ (2 : ℝ) ^ K * (1 + |z| ^ K) := by
              nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) K, pow_nonneg (abs_nonneg z) K]
        · push Not at h1
          calc
            (1 + |z|) ^ K ≤ (2 * |z|) ^ K := by gcongr; linarith
            _ = (2 : ℝ) ^ K * |z| ^ K := mul_pow 2 |z| K
            _ ≤ (2 : ℝ) ^ K * (1 + |z| ^ K) := by
              nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) K]
  have h0' : ‖φ z‖ ≤ M := by
    have h := hC0 z
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h
    exact h.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have h1' : |z| ^ K * ‖φ z‖ ≤ M := by
    have h := hC1 z
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos K)]
  calc
    ‖φ z‖ * japaneseBracket z ^ (K : ℝ)
        ≤ ‖φ z‖ * ((2 : ℝ) ^ K * (1 + |z| ^ K)) :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
    _ = (2 : ℝ) ^ K * (‖φ z‖ + |z| ^ K * ‖φ z‖) := by ring
    _ ≤ (2 : ℝ) ^ K * (M + M) := by gcongr
    _ = (2 : ℝ) ^ K * (2 * M) := by ring

/-- Integrability of `y ↦ y ^ (-λ - 1) * ⟨y⟩^{-K}` on `(0, ∞)` for `λ < 0` and `-λ + 1 ≤ K`. -/
theorem integrableOn_Ioi_rpow_mul_japaneseBracket_neg {lam : ℝ} (hlam : lam < 0)
    {K : ℕ} (hK : -lam + 1 ≤ (K : ℝ)) :
    Integrable (fun y : ℝ ↦ y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ)))
      (volume.restrict (Set.Ioi 0)) := by
  have hbr_cont : Continuous (japaneseBracket : ℝ → ℝ) := continuous_japaneseBracket
  have hae : AEStronglyMeasurable
      (fun y : ℝ ↦ y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ)))
      (volume.restrict (Set.Ioi 0)) :=
    ((continuous_id.measurable.pow_const _).mul
      (hbr_cont.measurable.pow_const _)).aestronglyMeasurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hIoc : IntegrableOn (fun y : ℝ ↦ y ^ (-lam - 1)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -lam - 1) (by linarith) (a := 0) (b := 1)).1
    refine hIoc.mono'
      (hae.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _)
      (Real.rpow_nonneg (japaneseBracket_pos y).le _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket y) (by simp))
  · have hIoi : IntegrableOn (fun y : ℝ ↦ y ^ (-lam - 1 - (K : ℝ))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (a := -lam - 1 - (K : ℝ)) (by linarith) zero_lt_one
    refine hIoi.mono'
      (hae.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := lt_trans zero_lt_one hy1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _)
      (Real.rpow_nonneg (japaneseBracket_pos y).le _))]
    have hbr_le : japaneseBracket y ^ (-(K : ℝ)) ≤ y ^ (-(K : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hy0
        (by simpa [Real.norm_eq_abs, abs_of_pos hy0] using norm_le_japaneseBracket y)
        (by simp)
    calc
      y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ)) ≤ y ^ (-lam - 1) * y ^ (-(K : ℝ)) :=
        mul_le_mul_of_nonneg_left hbr_le (Real.rpow_nonneg hy0.le _)
      _ = y ^ (-lam - 1 - (K : ℝ)) := by rw [← Real.rpow_add hy0]; congr 1

private lemma nat_ceil_neg_add_one_ge (lam : ℝ) :
    -lam + 1 ≤ ((Nat.ceil (max 0 (-lam + 1)) + 1 : ℕ) : ℝ) := by
  have h1 : -lam + 1 ≤ (Nat.ceil (max 0 (-lam + 1)) : ℝ) :=
    le_trans (le_max_right 0 _) (Nat.le_ceil _)
  push_cast
  linarith

/-- Frequency-side function representing `𝓕(χ · (x + i0)^λ)` for `χ : 𝓢(ℝ, ℂ)` and `λ < 0`. -/
def fourierConvXPlusI0Fun (lam : ℝ) (χ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℂ :=
  ((((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)) *
    ∫ y : ℝ in Set.Ioi 0,
      (FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))

theorem fourierConvXPlusI0Fun_def (lam : ℝ) (χ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    fourierConvXPlusI0Fun lam χ ξ =
      ((((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)) *
        ∫ y : ℝ in Set.Ioi 0,
          (FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) :=
  rfl

/-- For any Schwartz function `χ : 𝓢(ℝ, ℂ)` and `λ < 0`, `𝓕(χ · (x + i0)^λ)` pairs against
every `η : 𝓢(ℝ, ℂ)` via `fourierConvXPlusI0Fun lam χ`. -/
theorem fourier_smul_xPlusI0Tempered_apply {lam : ℝ} (hlam : lam < 0)
    (χ η : 𝓢(ℝ, ℂ)) :
    FourierTransform.fourier (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ χ x)
      (xPlusI0Tempered lam)) η =
      ∫ ξ : ℝ, η ξ * fourierConvXPlusI0Fun lam χ ξ := by
  dsimp [fourierConvXPlusI0Fun]
  have hmul_eq : (∫ ξ : ℝ, η ξ *
      (((((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)) *
        ∫ y : ℝ in Set.Ioi 0,
          (FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))) =
      ((((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)) *
      ∫ ξ : ℝ, η ξ * ∫ y : ℝ in Set.Ioi 0,
        (FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    ring
  rw [hmul_eq]
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ χ x) (FourierTransform.fourier η)
  let ζ : 𝓢(ℝ, ℂ) := FourierTransform.fourierInv ψ
  have hζ_four : FourierTransform.fourier ζ = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have h1 : FourierTransform.fourier (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ χ x)
      (xPlusI0Tempered lam)) η =
      (FourierTransform.fourier (xPlusI0Tempered lam)) ζ := by
    rw [TemperedDistribution.fourier_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.fourier_apply, hζ_four]
  rw [← TemperedDistribution.fourier_apply, h1, fourier_xPlusI0Tempered hlam, smul_apply,
    xiPlusTempered_def, temperedOfPolyLocInt_apply, smul_eq_mul]
  congr 1
  have hζ_val : ∀ y : ℝ, ζ y = ∫ ξ : ℝ, η ξ * (FourierTransform.fourier χ) (ξ - y) := fun y ↦ by
    dsimp [ζ, ψ]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    have hprod_eq : (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * (y : ℂ))) *
        (SchwartzMap.smulLeftCLM ℂ (fun z : ℝ ↦ χ z) (FourierTransform.fourier η)) x) =
        fun x : ℝ ↦ ∫ ξ : ℝ, η ξ *
          (Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * ((ξ - y : ℝ) : ℂ))) * χ x) := by
      ext x
      simp only [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, SchwartzMap.fourier_coe,
        Real.fourier_eq', RCLike.inner_apply, conj_trivial]
      simp only [smul_eq_mul]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * (y : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * ((ξ - y : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * (y : ℂ))) *
            (χ x * (Complex.exp (↑(-2 * Real.pi * (x * ξ)) * Complex.I) * η ξ))
            = η ξ * ((Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * (y : ℂ))) *
                Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * (ξ : ℂ)))) * χ x) := by
                  push_cast; ring_nf
        _ = _ := by rw [hexp]
    have hstep1 : (∫ v : ℝ, Real.fourierChar ⟪v, y⟫ •
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ χ x) (FourierTransform.fourier η)) v) =
        ∫ x : ℝ, ∫ ξ : ℝ, η ξ *
          (Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * ((ξ - y : ℝ) : ℂ))) * χ x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hlhs : Real.fourierChar ⟪x, y⟫ •
          (SchwartzMap.smulLeftCLM ℂ (fun z : ℝ ↦ χ z) (FourierTransform.fourier η)) x =
          Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * (y : ℂ))) *
            (SchwartzMap.smulLeftCLM ℂ (fun z : ℝ ↦ χ z) (FourierTransform.fourier η)) x := by
        simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
          conj_trivial]
        push_cast; ring_nf
      rw [hlhs]
      exact congrFun hprod_eq x
    rw [hstep1]
    have hprod_int : Integrable
        (Function.uncurry fun x ξ : ℝ ↦ η ξ *
          (Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) * ((ξ - y : ℝ) : ℂ))) * χ x))
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖χ p.1‖ * ‖η p.2‖) (volume.prod volume) :=
        χ.integrable.norm.mul_prod η.integrable.norm
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨x, ξ⟩ ↦ ?_)
      · have hcont : Continuous (fun p : ℝ × ℝ ↦ η p.2 *
            (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 : ℂ) * ((p.2 - y : ℝ) : ℂ))) * χ p.1)) :=
          (η.continuous.comp continuous_snd).mul
            ((Complex.continuous_exp.comp (by fun_prop)).mul (χ.continuous.comp continuous_fst))
        exact hcont.aestronglyMeasurable
      · dsimp [Function.uncurry]
        rw [norm_mul, norm_mul,
          show -2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) * ((ξ - y : ℝ) : ℂ)) =
            ((-2 * Real.pi * (x * (ξ - y)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    simp only [integral_const_mul, SchwartzMap.fourier_coe, Real.fourier_eq',
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    refine congrArg (η ξ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    push_cast; ring_nf
  have hIoi_eq : (∫ y : ℝ, ζ y * xiPlusFun ((-lam - 1 : ℝ) : ℂ) y) =
      ∫ y : ℝ in Set.Ioi 0, ζ y * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) := by
    have hζ_int : Integrable (fun y : ℝ ↦ ζ y * xiPlusFun ((-lam - 1 : ℝ) : ℂ) y) volume :=
      (integrable_schwartz_mul_of_isPolyLocInt
        (isPolyLocInt_xiPlusFun (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith)) ζ).congr
        (.of_forall fun y ↦ by simp [mul_comm])
    have hcompl0 : (∫ y : ℝ in (Set.Ioi (0 : ℝ))ᶜ, ζ y * xiPlusFun ((-lam - 1 : ℝ) : ℂ) y) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hnot : ¬ (0 < y) := hy
      simp [xiPlusFun_def, hnot]
    calc
      (∫ y : ℝ, ζ y * xiPlusFun ((-lam - 1 : ℝ) : ℂ) y)
          = (∫ y : ℝ in Set.Ioi 0, ζ y * xiPlusFun ((-lam - 1 : ℝ) : ℂ) y) +
              (∫ y : ℝ in (Set.Ioi (0 : ℝ))ᶜ, ζ y * xiPlusFun ((-lam - 1 : ℝ) : ℂ) y) :=
            (integral_add_compl measurableSet_Ioi hζ_int).symm
      _ = ∫ y : ℝ in Set.Ioi 0, ζ y * xiPlusFun ((-lam - 1 : ℝ) : ℂ) y := by
            rw [hcompl0, add_zero]
      _ = ∫ y : ℝ in Set.Ioi 0, ζ y * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
            have hy0 : 0 < y := hy
            simp [xiPlusFun_def, hy0]
  rw [hIoi_eq]
  have hswap : (∫ y : ℝ in Set.Ioi 0,
      (∫ ξ : ℝ, η ξ * (FourierTransform.fourier χ) (ξ - y)) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))) =
      ∫ ξ : ℝ, η ξ * ∫ y : ℝ in Set.Ioi 0,
        (FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) := by
    have hdom_all : Integrable
        (Function.uncurry fun (y : ℝ) (ξ : ℝ) ↦
          η ξ * ((FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))))
        ((volume.restrict (Set.Ioi 0)).prod volume) := by
      let K : ℕ := Nat.ceil (max 0 (-lam + 1)) + 1
      have hK_ge : -lam + 1 ≤ (K : ℝ) := nat_ceil_neg_add_one_ge lam
      have h1 := integrableOn_Ioi_rpow_mul_japaneseBracket_neg hlam hK_ge
      obtain ⟨Cχ, hCχ0, hCχ⟩ := schwartz_norm_le_japaneseBracket_rpow (FourierTransform.fourier χ) K
      obtain ⟨Cη, hCη0, hCη⟩ := schwartz_norm_le_japaneseBracket_rpow η (K + 2)
      let Ctot : ℝ := Cχ * Cη * (2 : ℝ) ^ K
      have h2 : Integrable (fun ξ : ℝ ↦ japaneseBracket ξ ^ (-2 : ℝ)) volume :=
        integrable_japaneseBracket_rpow (E := ℝ)
          (by norm_num : (-2 : ℝ) < -(Module.finrank ℝ ℝ : ℝ))
      have hm_lhs : Measurable
          (Function.uncurry fun (y : ℝ) (ξ : ℝ) ↦
            η ξ * ((FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))) :=
        (η.continuous.comp continuous_snd).measurable.mul
          (((FourierTransform.fourier χ).continuous.comp
            (continuous_snd.sub continuous_fst)).measurable.mul
            ((Complex.measurable_ofReal.pow_const _).comp continuous_fst.measurable))
      have hm_rhs : Measurable
          (fun p : ℝ × ℝ ↦
            Ctot * ((p.1 ^ (-lam - 1) * japaneseBracket p.1 ^ (-(K : ℝ))) *
              japaneseBracket p.2 ^ (-2 : ℝ))) :=
        measurable_const.mul (((continuous_id.measurable.pow_const _).mul
          ((continuous_japaneseBracket :
            Continuous (japaneseBracket : ℝ → ℝ)).measurable.pow_const _)).comp
            continuous_fst.measurable |>.mul
          (((continuous_japaneseBracket :
            Continuous (japaneseBracket : ℝ → ℝ)).measurable.pow_const _).comp
            continuous_snd.measurable))
      refine ((h1.mul_prod h2).const_mul Ctot).mono' hm_lhs.aestronglyMeasurable ?_
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hm_lhs.norm hm_rhs)]
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      have hy0 : 0 < y := hy
      dsimp [Function.uncurry, Ctot]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
      have hpeetre := peetre_sub_le (ξ - y) ξ K
      have hsub_eq : (ξ - y) - ξ = -y := by ring
      have hbr_neg : japaneseBracket (-y) = japaneseBracket y := by
        simp [japaneseBracket_def]
      rw [hsub_eq, hbr_neg] at hpeetre
      have hη_split : japaneseBracket ξ ^ (-((K + 2 : ℕ) : ℝ)) =
          japaneseBracket ξ ^ (-(K : ℝ)) * japaneseBracket ξ ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (japaneseBracket_pos ξ)]; congr 1; push_cast; ring
      have hη_b := hCη ξ
      rw [hη_split] at hη_b
      have hnn1 : 0 ≤ japaneseBracket ξ ^ (-(K : ℝ)) * japaneseBracket ξ ^ (-2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)
          (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      have hnn2 : 0 ≤ Cχ * japaneseBracket (ξ - y) ^ (-(K : ℝ)) :=
        mul_nonneg hCχ0 (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      have hnn3 : 0 ≤ y ^ (-lam - 1) * japaneseBracket ξ ^ (-2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      calc
        ‖η ξ‖ * (‖(FourierTransform.fourier χ) (ξ - y)‖ * y ^ (-lam - 1))
            ≤ (Cη * (japaneseBracket ξ ^ (-(K : ℝ)) * japaneseBracket ξ ^ (-2 : ℝ))) *
                ((Cχ * japaneseBracket (ξ - y) ^ (-(K : ℝ))) * y ^ (-lam - 1)) :=
              mul_le_mul hη_b (mul_le_mul_of_nonneg_right (hCχ (ξ - y))
                (Real.rpow_nonneg hy0.le _)) (by positivity)
                (mul_nonneg hCη0 hnn1)
        _ = Cχ * Cη * (japaneseBracket (ξ - y) ^ (-(K : ℝ)) * japaneseBracket ξ ^ (-(K : ℝ))) *
              (y ^ (-lam - 1) * japaneseBracket ξ ^ (-2 : ℝ)) := by ring
        _ ≤ Cχ * Cη * ((2 : ℝ) ^ K * japaneseBracket y ^ (-(K : ℝ))) *
              (y ^ (-lam - 1) * japaneseBracket ξ ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpeetre (mul_nonneg hCχ0 hCη0)) hnn3
        _ = Cχ * Cη * (2 : ℝ) ^ K *
              (y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ)) * japaneseBracket ξ ^ (-2 : ℝ)) := by
              ring
    have hswap' := integral_integral_swap hdom_all
    refine Eq.trans ?_ (hswap'.trans ?_)
    · refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp [Function.uncurry]; ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp_rw [← integral_const_mul]
  rw [← hswap]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [hζ_val y]

/-- Continuity of `fourierConvXPlusI0Fun lam χ` on `ℝ`. -/
theorem continuous_fourierConvXPlusI0Fun {lam : ℝ} (hlam : lam < 0) (χ : 𝓢(ℝ, ℂ)) :
    Continuous (fourierConvXPlusI0Fun lam χ) := by
  unfold fourierConvXPlusI0Fun
  refine continuous_const.mul ?_
  let K : ℕ := Nat.ceil (max 0 (-lam + 1)) + 1
  have hK_ge : -lam + 1 ≤ (K : ℝ) := nat_ceil_neg_add_one_ge lam
  have h1 := integrableOn_Ioi_rpow_mul_japaneseBracket_neg hlam hK_ge
  obtain ⟨Cχ, hCχ0, hCχ⟩ := schwartz_norm_le_japaneseBracket_rpow (FourierTransform.fourier χ) K
  rw [continuous_iff_continuousAt]
  intro ξ₀
  let R : ℝ := |ξ₀| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let B : ℝ := Cχ * (2 : ℝ) ^ K * japaneseBracket R ^ (K : ℝ)
  refine continuousAt_of_dominated (bound := fun y : ℝ ↦
      B * (y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ)))) ?_ ?_ (h1.const_mul B) ?_
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hmeas_y : Measurable (fun y : ℝ ↦ (y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.pow_const _
    exact (((FourierTransform.fourier χ).continuous.comp
      (continuous_const.sub continuous_id)).measurable.mul hmeas_y).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
    have hpeetre := peetre_sub_le (ξ - y) ξ K
    have hsub_eq : (ξ - y) - ξ = -y := by ring
    have hbr_neg : japaneseBracket (-y) = japaneseBracket y := by simp [japaneseBracket_def]
    rw [hsub_eq, hbr_neg] at hpeetre
    have hξ_le_R : |ξ| ≤ R := by
      have hdist : |ξ - ξ₀| < 1 := by simpa [Real.dist_eq] using hξ
      have htri : |ξ| ≤ |ξ - ξ₀| + |ξ₀| := by
        simpa [sub_add_cancel] using abs_add_le (ξ - ξ₀) ξ₀
      dsimp [R]; linarith
    have hbr_ξ_le : japaneseBracket ξ ≤ japaneseBracket R := by
      have hsq : 1 + ‖ξ‖ ^ 2 ≤ 1 + ‖R‖ ^ 2 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR_pos]
        nlinarith [abs_nonneg ξ]
      simpa [japaneseBracket_def] using Real.sqrt_le_sqrt hsq
    have hξ_pow_le : japaneseBracket ξ ^ (K : ℝ) ≤ japaneseBracket R ^ (K : ℝ) :=
      Real.rpow_le_rpow (japaneseBracket_pos ξ).le hbr_ξ_le (Nat.cast_nonneg K)
    have hbr_inv : japaneseBracket (ξ - y) ^ (-(K : ℝ)) ≤
        (2 : ℝ) ^ K * japaneseBracket R ^ (K : ℝ) * japaneseBracket y ^ (-(K : ℝ)) := by
      have hpos_ξ : 0 < japaneseBracket ξ ^ (K : ℝ) :=
        Real.rpow_pos_of_pos (japaneseBracket_pos ξ) K
      have h1' : japaneseBracket (ξ - y) ^ (-(K : ℝ)) ≤
          (2 : ℝ) ^ K * japaneseBracket y ^ (-(K : ℝ)) * japaneseBracket ξ ^ (K : ℝ) := by
        rw [Real.rpow_neg (japaneseBracket_pos ξ).le] at hpeetre
        rwa [← div_eq_mul_inv, div_le_iff₀ hpos_ξ] at hpeetre
      have hnn : 0 ≤ (2 : ℝ) ^ K * japaneseBracket y ^ (-(K : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (japaneseBracket_pos y).le _)
      calc
        japaneseBracket (ξ - y) ^ (-(K : ℝ))
            ≤ (2 : ℝ) ^ K * japaneseBracket y ^ (-(K : ℝ)) * japaneseBracket ξ ^ (K : ℝ) := h1'
        _ ≤ (2 : ℝ) ^ K * japaneseBracket y ^ (-(K : ℝ)) * japaneseBracket R ^ (K : ℝ) :=
              mul_le_mul_of_nonneg_left hξ_pow_le hnn
        _ = (2 : ℝ) ^ K * japaneseBracket R ^ (K : ℝ) * japaneseBracket y ^ (-(K : ℝ)) := by ring
    dsimp [B]
    calc
      ‖(FourierTransform.fourier χ) (ξ - y)‖ * y ^ (-lam - 1)
          ≤ (Cχ * japaneseBracket (ξ - y) ^ (-(K : ℝ))) * y ^ (-lam - 1) := by
            gcongr; exact hCχ (ξ - y)
      _ ≤ (Cχ * ((2 : ℝ) ^ K * japaneseBracket R ^ (K : ℝ) *
            japaneseBracket y ^ (-(K : ℝ)))) * y ^ (-lam - 1) := by gcongr
      _ = Cχ * (2 : ℝ) ^ K * japaneseBracket R ^ (K : ℝ) *
            (y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ))) := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y _ ↦ ?_
    exact ((FourierTransform.fourier χ).continuous.continuousAt.comp
      (continuousAt_id.sub continuousAt_const)).mul tendsto_const_nhds

/-- Rapid decay of `fourierConvXPlusI0Fun lam χ ξ` on `ξ ≤ 0` of any order `N : ℕ`. -/
theorem norm_fourierConvXPlusI0Fun_le_nonpos {lam : ℝ} (hlam : lam < 0) (χ : 𝓢(ℝ, ℂ))
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, ξ ≤ 0 →
      ‖fourierConvXPlusI0Fun lam χ ξ‖ ≤ C * japaneseBracket ξ ^ (-(N : ℝ)) := by
  let K : ℕ := Nat.ceil (max 0 (-lam + 1)) + 1
  have hK_ge : -lam + 1 ≤ (K : ℝ) := nat_ceil_neg_add_one_ge lam
  have h1 := integrableOn_Ioi_rpow_mul_japaneseBracket_neg hlam hK_ge
  obtain ⟨Cχ, hCχ0, hCχ⟩ :=
    schwartz_norm_le_japaneseBracket_rpow (FourierTransform.fourier χ) (K + N)
  let c_norm : ℝ := ‖(((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)‖
  let I0 : ℝ := ∫ y : ℝ in Set.Ioi 0, y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ))
  have hI0_nonneg : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (Real.rpow_nonneg (japaneseBracket_pos y).le _)
  refine ⟨c_norm * Cχ * I0, by positivity, fun ξ hξ ↦ ?_⟩
  dsimp [fourierConvXPlusI0Fun]
  rw [norm_mul]
  have hconv_le : ‖∫ y : ℝ in Set.Ioi 0,
      (FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ ≤
      Cχ * I0 * japaneseBracket ξ ^ (-(N : ℝ)) := by
    have hdom : Integrable (fun y : ℝ ↦
        (Cχ * japaneseBracket ξ ^ (-(N : ℝ))) *
          (y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ))))
        (volume.restrict (Set.Ioi 0)) := h1.const_mul _
    calc
      ‖∫ y : ℝ in Set.Ioi 0,
          (FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖
          ≤ ∫ y : ℝ in Set.Ioi 0,
              ‖(FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ in Set.Ioi 0,
            (Cχ * japaneseBracket ξ ^ (-(N : ℝ))) *
              (y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ))) := by
            refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun y hy ↦ ?_
            · refine (h1.const_mul Cχ).mono' ?_ ?_
              · have hmeas_y : Measurable (fun y : ℝ ↦ (y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) :=
                  Complex.measurable_ofReal.pow_const _
                exact (((FourierTransform.fourier χ).continuous.comp
                  (continuous_const.sub continuous_id)).measurable.mul
                  hmeas_y).norm.aestronglyMeasurable
              · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
                have hy0 : 0 < y := hy
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
                  Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
                have hbr_le : japaneseBracket (ξ - y) ^ (-((K + N : ℕ) : ℝ)) ≤
                    japaneseBracket y ^ (-(K : ℝ)) := by
                  have hsub : |y| ≤ |ξ - y| := by
                    rw [abs_of_pos hy0, abs_of_neg (by linarith)]
                    linarith
                  have hbr1 : japaneseBracket y ≤ japaneseBracket (ξ - y) := by
                    have hsq : 1 + ‖y‖ ^ 2 ≤ 1 + ‖ξ - y‖ ^ 2 := by
                      rw [Real.norm_eq_abs, Real.norm_eq_abs]
                      nlinarith [abs_nonneg y]
                    simpa [japaneseBracket_def] using Real.sqrt_le_sqrt hsq
                  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
                  calc
                    japaneseBracket (ξ - y) ^ (-((K + N : ℕ) : ℝ))
                        ≤ japaneseBracket y ^ (-((K + N : ℕ) : ℝ)) :=
                          Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos y) hbr1
                            (by push_cast; linarith)
                    _ ≤ japaneseBracket y ^ (-(K : ℝ)) :=
                          Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket y)
                            (by push_cast; linarith)
                calc
                  ‖(FourierTransform.fourier χ) (ξ - y)‖ * y ^ (-lam - 1)
                      ≤ (Cχ * japaneseBracket (ξ - y) ^ (-((K + N : ℕ) : ℝ))) * y ^ (-lam - 1) := by
                        gcongr; exact hCχ (ξ - y)
                  _ ≤ (Cχ * japaneseBracket y ^ (-(K : ℝ))) * y ^ (-lam - 1) := by gcongr
                  _ = Cχ * (y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ))) := by ring
            · have hy0 : 0 < y := hy
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
              have hbr_y : japaneseBracket y ≤ japaneseBracket (ξ - y) := by
                have hsub : |y| ≤ |ξ - y| := by
                  rw [abs_of_pos hy0, abs_of_neg (by linarith)]
                  linarith
                have hsq : 1 + ‖y‖ ^ 2 ≤ 1 + ‖ξ - y‖ ^ 2 := by
                  rw [Real.norm_eq_abs, Real.norm_eq_abs]
                  nlinarith [abs_nonneg y]
                simpa [japaneseBracket_def] using Real.sqrt_le_sqrt hsq
              have hbr_ξ : japaneseBracket ξ ≤ japaneseBracket (ξ - y) := by
                have hsub : |ξ| ≤ |ξ - y| := by
                  rw [abs_of_nonpos hξ, abs_of_neg (by linarith)]
                  linarith
                have hsq : 1 + ‖ξ‖ ^ 2 ≤ 1 + ‖ξ - y‖ ^ 2 := by
                  rw [Real.norm_eq_abs, Real.norm_eq_abs]
                  nlinarith [abs_nonneg ξ]
                simpa [japaneseBracket_def] using Real.sqrt_le_sqrt hsq
              have hsplit : japaneseBracket (ξ - y) ^ (-((K + N : ℕ) : ℝ)) =
                  japaneseBracket (ξ - y) ^ (-(K : ℝ)) *
                    japaneseBracket (ξ - y) ^ (-(N : ℝ)) := by
                rw [← Real.rpow_add (japaneseBracket_pos (ξ - y))]; congr 1; push_cast; ring
              have h1' : japaneseBracket (ξ - y) ^ (-(K : ℝ)) ≤ japaneseBracket y ^ (-(K : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos y) hbr_y (by simp)
              have h2' : japaneseBracket (ξ - y) ^ (-(N : ℝ)) ≤
                  japaneseBracket ξ ^ (-(N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos ξ) hbr_ξ (by simp)
              have hprod : japaneseBracket (ξ - y) ^ (-(K : ℝ)) *
                  japaneseBracket (ξ - y) ^ (-(N : ℝ)) ≤
                  japaneseBracket y ^ (-(K : ℝ)) * japaneseBracket ξ ^ (-(N : ℝ)) :=
                mul_le_mul h1' h2' (Real.rpow_nonneg (japaneseBracket_pos _).le _)
                  (Real.rpow_nonneg (japaneseBracket_pos _).le _)
              calc
                ‖(FourierTransform.fourier χ) (ξ - y)‖ * y ^ (-lam - 1)
                    ≤ (Cχ * japaneseBracket (ξ - y) ^ (-((K + N : ℕ) : ℝ))) * y ^ (-lam - 1) := by
                      gcongr; exact hCχ (ξ - y)
                _ = Cχ * (japaneseBracket (ξ - y) ^ (-(K : ℝ)) *
                      japaneseBracket (ξ - y) ^ (-(N : ℝ))) * y ^ (-lam - 1) := by rw [hsplit]
                _ ≤ Cχ * (japaneseBracket y ^ (-(K : ℝ)) *
                      japaneseBracket ξ ^ (-(N : ℝ))) * y ^ (-lam - 1) := by gcongr
                _ = (Cχ * japaneseBracket ξ ^ (-(N : ℝ))) *
                      (y ^ (-lam - 1) * japaneseBracket y ^ (-(K : ℝ))) := by ring
      _ = (Cχ * japaneseBracket ξ ^ (-(N : ℝ))) * I0 := by
            rw [integral_const_mul]
      _ = Cχ * I0 * japaneseBracket ξ ^ (-(N : ℝ)) := by ring
  calc
    c_norm * ‖∫ y : ℝ in Set.Ioi 0,
        (FourierTransform.fourier χ) (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖
        ≤ c_norm * (Cχ * I0 * japaneseBracket ξ ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left hconv_le (norm_nonneg _)
    _ = c_norm * Cχ * I0 * japaneseBracket ξ ^ (-(N : ℝ)) := by ring

/-- Region `(0, ξ / 2]` estimate for `norm_fourierConvXPlusI0Fun_le_pos`. -/
private lemma norm_fourierConvXPlusI0Fun_Ioc_left {lam : ℝ} (hlam : lam < 0)
    (f : 𝓢(ℝ, ℂ)) {K : ℕ} (hK_ge : -lam + 2 ≤ (K : ℝ)) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ z : ℝ, ‖f z‖ ≤ CK * japaneseBracket z ^ (-(K : ℝ)))
    {ξ : ℝ} (hξ1 : 1 ≤ ξ)
    (hint1 : IntegrableOn (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))
      (Set.Ioc 0 (ξ / 2))) :
    ‖∫ y : ℝ in Set.Ioc 0 (ξ / 2), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ ≤
      (CK * (2 : ℝ) ^ (K : ℝ) * ((1 / 2 : ℝ) ^ (-lam) / (-lam))) * ξ ^ (-lam - 1) := by
  have hξ0 : 0 < ξ := lt_of_lt_of_le zero_lt_one hξ1
  have hIoc_rpow : IntegrableOn (fun y : ℝ ↦ y ^ (-lam - 1)) (Set.Ioc 0 (ξ / 2)) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (r := -lam - 1) (by linarith)
      (a := 0) (b := ξ / 2)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hξ0).le] at h
  calc
    ‖∫ y : ℝ in Set.Ioc 0 (ξ / 2), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖
        ≤ ∫ y : ℝ in Set.Ioc 0 (ξ / 2), ‖f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ in Set.Ioc 0 (ξ / 2),
          (CK * (ξ / 2) ^ (-(K : ℝ))) * y ^ (-lam - 1) := by
        refine setIntegral_mono_on hint1.norm (hIoc_rpow.const_mul _) measurableSet_Ioc
          fun y hy ↦ ?_
        have hy0 : 0 < y := hy.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
        have hbr_ge : ξ / 2 ≤ japaneseBracket (ξ - y) := by
          have hle : ξ / 2 ≤ |ξ - y| := by
            rw [abs_of_pos (by linarith [hy.2])]
            linarith [hy.2]
          exact hle.trans (by simpa [Real.norm_eq_abs] using norm_le_japaneseBracket (ξ - y))
        have hpow_le : japaneseBracket (ξ - y) ^ (-(K : ℝ)) ≤ (ξ / 2) ^ (-(K : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hξ0) hbr_ge (by simp)
        calc
          ‖f (ξ - y)‖ * y ^ (-lam - 1)
              ≤ (CK * japaneseBracket (ξ - y) ^ (-(K : ℝ))) * y ^ (-lam - 1) := by
                gcongr; exact hCK (ξ - y)
          _ ≤ (CK * (ξ / 2) ^ (-(K : ℝ))) * y ^ (-lam - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCK0)
                  (Real.rpow_nonneg hy0.le _)
    _ = (CK * (ξ / 2) ^ (-(K : ℝ))) * ∫ y : ℝ in Set.Ioc 0 (ξ / 2), y ^ (-lam - 1) := by
          rw [integral_const_mul]
    _ = (CK * (ξ / 2) ^ (-(K : ℝ))) * ((ξ / 2) ^ (-lam) / (-lam)) := by
          have hlam1 : -lam - 1 + 1 = -lam := by ring
          rw [← intervalIntegral.integral_of_le (half_pos hξ0).le,
            integral_rpow (Or.inl (by linarith)), hlam1, Real.zero_rpow (by linarith), sub_zero]
    _ = CK * (2 : ℝ) ^ (K : ℝ) * ((1 / 2 : ℝ) ^ (-lam) / (-lam)) * ξ ^ (-lam - (K : ℝ)) := by
          have h1 : (ξ / 2) ^ (-(K : ℝ)) = (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hξ0.le (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
          have h2 : (ξ / 2) ^ (-lam) = (1 / 2 : ℝ) ^ (-lam) * ξ ^ (-lam) := by
            rw [show ξ / 2 = (1 / 2) * ξ by ring, Real.mul_rpow (by norm_num) hξ0.le]
          rw [h1, h2]
          have hreassoc : CK * ((2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ))) *
              ((1 / 2 : ℝ) ^ (-lam) * ξ ^ (-lam) / (-lam)) =
              CK * (2 : ℝ) ^ (K : ℝ) * ((1 / 2 : ℝ) ^ (-lam) / (-lam)) *
                (ξ ^ (-(K : ℝ)) * ξ ^ (-lam)) := by ring
          rw [hreassoc, ← Real.rpow_add hξ0]
          congr 2; ring
    _ ≤ (CK * (2 : ℝ) ^ (K : ℝ) * ((1 / 2 : ℝ) ^ (-lam) / (-lam))) * ξ ^ (-lam - 1) := by
          have hden : 0 < -lam := by linarith
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith)) (by positivity)

/-- Region `(ξ / 2, 2 * ξ]` estimate for `norm_fourierConvXPlusI0Fun_le_pos`. -/
private lemma norm_fourierConvXPlusI0Fun_Ioc_mid {lam : ℝ}
    (f : 𝓢(ℝ, ℂ)) {ξ : ℝ} (hξ1 : 1 ≤ ξ)
    (hint2 : IntegrableOn (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))
      (Set.Ioc (ξ / 2) (2 * ξ))) :
    ‖∫ y : ℝ in Set.Ioc (ξ / 2) (2 * ξ), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ ≤
      (max ((1 / 2 : ℝ) ^ (-lam - 1)) ((2 : ℝ) ^ (-lam - 1)) * ∫ z : ℝ, ‖f z‖) *
        ξ ^ (-lam - 1) := by
  have hξ0 : 0 < ξ := lt_of_lt_of_le zero_lt_one hξ1
  let M_mid : ℝ := max ((1 / 2 : ℝ) ^ (-lam - 1)) ((2 : ℝ) ^ (-lam - 1))
  have hM_nn : 0 ≤ M_mid := le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
  have hf_shift_int : Integrable (fun y : ℝ ↦ ‖f (ξ - y)‖) volume :=
    ((Measure.measurePreserving_sub_left volume ξ).integrable_comp_emb
      (MeasurableEquiv.subLeft ξ).measurableEmbedding).mpr f.integrable.norm
  calc
    ‖∫ y : ℝ in Set.Ioc (ξ / 2) (2 * ξ), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖
        ≤ ∫ y : ℝ in Set.Ioc (ξ / 2) (2 * ξ), ‖f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ in Set.Ioc (ξ / 2) (2 * ξ),
          (M_mid * ξ ^ (-lam - 1)) * ‖f (ξ - y)‖ := by
        refine setIntegral_mono_on hint2.norm (hf_shift_int.integrableOn.const_mul _)
          measurableSet_Ioc fun y hy ↦ ?_
        have hy0 : 0 < y := lt_trans (half_pos hξ0) hy.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
        have hy_le : y ^ (-lam - 1) ≤ M_mid * ξ ^ (-lam - 1) := by
          by_cases hα0 : 0 ≤ -lam - 1
          · calc
              y ^ (-lam - 1) ≤ (2 * ξ) ^ (-lam - 1) :=
                Real.rpow_le_rpow hy0.le hy.2 hα0
              _ = (2 : ℝ) ^ (-lam - 1) * ξ ^ (-lam - 1) :=
                Real.mul_rpow (by norm_num) hξ0.le
              _ ≤ M_mid * ξ ^ (-lam - 1) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ0.le _)
          · push Not at hα0
            calc
              y ^ (-lam - 1) ≤ (ξ / 2) ^ (-lam - 1) :=
                Real.rpow_le_rpow_of_nonpos (half_pos hξ0) hy.1.le hα0.le
              _ = (1 / 2 : ℝ) ^ (-lam - 1) * ξ ^ (-lam - 1) := by
                rw [show ξ / 2 = (1 / 2) * ξ by ring]
                exact Real.mul_rpow (by norm_num) hξ0.le
              _ ≤ M_mid * ξ ^ (-lam - 1) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ0.le _)
        calc
          ‖f (ξ - y)‖ * y ^ (-lam - 1) ≤ ‖f (ξ - y)‖ * (M_mid * ξ ^ (-lam - 1)) :=
            mul_le_mul_of_nonneg_left hy_le (norm_nonneg _)
          _ = (M_mid * ξ ^ (-lam - 1)) * ‖f (ξ - y)‖ := by ring
    _ = (M_mid * ξ ^ (-lam - 1)) * ∫ y : ℝ in Set.Ioc (ξ / 2) (2 * ξ), ‖f (ξ - y)‖ := by
          rw [integral_const_mul]
    _ ≤ (M_mid * ξ ^ (-lam - 1)) * ∫ y : ℝ, ‖f (ξ - y)‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hf_shift_int
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _))
            (mul_nonneg hM_nn (Real.rpow_nonneg hξ0.le _))
    _ = (M_mid * ∫ z : ℝ, ‖f z‖) * ξ ^ (-lam - 1) := by
          have htrans : (∫ y : ℝ, ‖f (ξ - y)‖) = ∫ z : ℝ, ‖f z‖ :=
            (Measure.measurePreserving_sub_left volume ξ).integral_comp
              (MeasurableEquiv.subLeft ξ).measurableEmbedding (fun z : ℝ ↦ ‖f z‖)
          rw [htrans]; ring

/-- Region `(2 * ξ, ∞)` estimate for `norm_fourierConvXPlusI0Fun_le_pos`. -/
private lemma norm_fourierConvXPlusI0Fun_Ioi_right {lam : ℝ} (hlam : lam < 0)
    (f : 𝓢(ℝ, ℂ)) {K : ℕ} (hK_ge : -lam + 2 ≤ (K : ℝ)) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ z : ℝ, ‖f z‖ ≤ CK * japaneseBracket z ^ (-(K : ℝ)))
    {ξ : ℝ} (hξ1 : 1 ≤ ξ)
    (hint3 : IntegrableOn (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))
      (Set.Ioi (2 * ξ))) :
    ‖∫ y : ℝ in Set.Ioi (2 * ξ), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ ≤
      (CK * (2 : ℝ) ^ (K : ℝ) * ((2 : ℝ) ^ (-lam - (K : ℝ)) / ((K : ℝ) + lam))) *
        ξ ^ (-lam - 1) := by
  have hξ0 : 0 < ξ := lt_of_lt_of_le zero_lt_one hξ1
  have h2ξ_pos : 0 < 2 * ξ := by linarith
  have hIoi_rpow : IntegrableOn (fun y : ℝ ↦ y ^ (-lam - 1 - (K : ℝ))) (Set.Ioi (2 * ξ)) :=
    (integrableOn_Ioi_rpow_iff h2ξ_pos).mpr (by linarith)
  calc
    ‖∫ y : ℝ in Set.Ioi (2 * ξ), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖
        ≤ ∫ y : ℝ in Set.Ioi (2 * ξ), ‖f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ in Set.Ioi (2 * ξ),
          (CK * (2 : ℝ) ^ (K : ℝ)) * y ^ (-lam - 1 - (K : ℝ)) := by
        refine setIntegral_mono_on hint3.norm (hIoi_rpow.const_mul _) measurableSet_Ioi
          fun y hy ↦ ?_
        have hy2 : 2 * ξ < y := hy
        have hy0 : 0 < y := lt_trans h2ξ_pos hy2
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
        have hbr_ge : y / 2 ≤ japaneseBracket (ξ - y) := by
          have hle : y / 2 ≤ |ξ - y| := by
            rw [abs_of_neg (by linarith)]
            linarith
          exact hle.trans (by simpa [Real.norm_eq_abs] using norm_le_japaneseBracket (ξ - y))
        have hpow_le : japaneseBracket (ξ - y) ^ (-(K : ℝ)) ≤
            (2 : ℝ) ^ (K : ℝ) * y ^ (-(K : ℝ)) := by
          calc
            japaneseBracket (ξ - y) ^ (-(K : ℝ)) ≤ (y / 2) ^ (-(K : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hy0) hbr_ge (by simp)
            _ = (2 : ℝ) ^ (K : ℝ) * y ^ (-(K : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow hy0.le (by positivity),
                Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
        calc
          ‖f (ξ - y)‖ * y ^ (-lam - 1)
              ≤ (CK * japaneseBracket (ξ - y) ^ (-(K : ℝ))) * y ^ (-lam - 1) := by
                gcongr; exact hCK (ξ - y)
          _ ≤ (CK * ((2 : ℝ) ^ (K : ℝ) * y ^ (-(K : ℝ)))) * y ^ (-lam - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCK0)
                  (Real.rpow_nonneg hy0.le _)
          _ = (CK * (2 : ℝ) ^ (K : ℝ)) * (y ^ (-(K : ℝ)) * y ^ (-lam - 1)) := by ring
          _ = (CK * (2 : ℝ) ^ (K : ℝ)) * y ^ (-lam - 1 - (K : ℝ)) := by
                rw [← Real.rpow_add hy0]; congr 2; ring
    _ = (CK * (2 : ℝ) ^ (K : ℝ)) * ∫ y : ℝ in Set.Ioi (2 * ξ), y ^ (-lam - 1 - (K : ℝ)) := by
          rw [integral_const_mul]
    _ = (CK * (2 : ℝ) ^ (K : ℝ)) * ((2 * ξ) ^ (-lam - (K : ℝ)) / ((K : ℝ) + lam)) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) h2ξ_pos]
          have h1 : -lam - 1 - (K : ℝ) + 1 = -lam - (K : ℝ) := by ring
          have hfrac : -(2 * ξ) ^ (-lam - (K : ℝ)) / (-lam - (K : ℝ)) =
              (2 * ξ) ^ (-lam - (K : ℝ)) / ((K : ℝ) + lam) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            have hden : -(-lam - (K : ℝ)) = (K : ℝ) + lam := by ring
            rw [← hden, inv_neg, mul_neg, neg_mul]
          rw [h1, hfrac]
    _ = (CK * (2 : ℝ) ^ (K : ℝ) * ((2 : ℝ) ^ (-lam - (K : ℝ)) / ((K : ℝ) + lam))) *
          ξ ^ (-lam - (K : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hξ0.le]
          ring
    _ ≤ (CK * (2 : ℝ) ^ (K : ℝ) * ((2 : ℝ) ^ (-lam - (K : ℝ)) / ((K : ℝ) + lam))) *
          ξ ^ (-lam - 1) := by
          have hden : 0 < (K : ℝ) + lam := by linarith
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith)) (by positivity)

/-- High-frequency upper bound `‖fourierConvXPlusI0Fun lam χ ξ‖ ≤ C * ξ ^ (-λ - 1)` for `1 ≤ ξ`. -/
theorem norm_fourierConvXPlusI0Fun_le_pos {lam : ℝ} (hlam : lam < 0) (χ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, 1 ≤ ξ →
      ‖fourierConvXPlusI0Fun lam χ ξ‖ ≤ C * ξ ^ (-lam - 1) := by
  let f : 𝓢(ℝ, ℂ) := FourierTransform.fourier χ
  let K : ℕ := Nat.ceil (max 0 (-lam + 2)) + 1
  have hK_ge : -lam + 2 ≤ (K : ℝ) := by
    have h1 : -lam + 2 ≤ (Nat.ceil (max 0 (-lam + 2)) : ℝ) :=
      le_trans (le_max_right 0 _) (Nat.le_ceil _)
    dsimp [K]; push_cast; linarith
  obtain ⟨CK, hCK0, hCK⟩ := schwartz_norm_le_japaneseBracket_rpow f K
  let C1 : ℝ := CK * (2 : ℝ) ^ (K : ℝ) * ((1 / 2 : ℝ) ^ (-lam) / (-lam))
  let C2 : ℝ := CK * (2 : ℝ) ^ (K : ℝ) * ((2 : ℝ) ^ (-lam - (K : ℝ)) / ((K : ℝ) + lam))
  let M_mid : ℝ := max ((1 / 2 : ℝ) ^ (-lam - 1)) ((2 : ℝ) ^ (-lam - 1))
  let C3 : ℝ := M_mid * ∫ z : ℝ, ‖f z‖
  let c_norm : ℝ := ‖(((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)‖
  have hC1_nn : 0 ≤ C1 := by
    dsimp [C1]
    have hden : 0 < -lam := by linarith
    positivity
  have hC2_nn : 0 ≤ C2 := by
    dsimp [C2]
    have hden : 0 < (K : ℝ) + lam := by linarith
    positivity
  have hC3_nn : 0 ≤ C3 := by
    dsimp [C3]
    exact mul_nonneg (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨c_norm * (C1 + C2 + C3), by positivity, fun ξ hξ1 ↦ ?_⟩
  have hξ0 : 0 < ξ := lt_of_lt_of_le zero_lt_one hξ1
  dsimp [fourierConvXPlusI0Fun]
  rw [norm_mul]
  change c_norm * _ ≤ c_norm * (C1 + C2 + C3) * ξ ^ (-lam - 1)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hsplit_set : Set.Ioi (0 : ℝ) =
      Set.Ioc 0 (ξ / 2) ∪ (Set.Ioc (ξ / 2) (2 * ξ) ∪ Set.Ioi (2 * ξ)) := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hy0
      by_cases h1 : y ≤ ξ / 2
      · exact Or.inl ⟨hy0, h1⟩
      · push Not at h1
        by_cases h2 : y ≤ 2 * ξ
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · push Not at h2
          exact Or.inr (Or.inr h2)
    · rintro (⟨hy0, _⟩ | ⟨hy1, _⟩ | hy2) <;> linarith
  have hdisj1 : Disjoint (Set.Ioc 0 (ξ / 2)) (Set.Ioc (ξ / 2) (2 * ξ) ∪ Set.Ioi (2 * ξ)) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, hy1⟩ (⟨hy2, _⟩ | hy3)
    · linarith
    · simp only [Set.mem_Ioi] at hy3; linarith
  have hdisj2 : Disjoint (Set.Ioc (ξ / 2) (2 * ξ)) (Set.Ioi (2 * ξ)) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, hy1⟩ hy2
    simp only [Set.mem_Ioi] at hy2; linarith
  have hmeas_int : AEStronglyMeasurable
      (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    have hmeas_y : Measurable (fun y : ℝ ↦ (y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.pow_const _
    exact ((f.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
      hmeas_y).aestronglyMeasurable
  have hint_all : IntegrableOn
      (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))
      (Set.Ioi 0) := by
    let K0 : ℕ := Nat.ceil (max 0 (-lam + 1)) + 1
    have hK0_ge : -lam + 1 ≤ (K0 : ℝ) := by
      have h1 : -lam + 1 ≤ (Nat.ceil (max 0 (-lam + 1)) : ℝ) :=
        le_trans (le_max_right 0 _) (Nat.le_ceil _)
      dsimp [K0]; push_cast; linarith
    obtain ⟨CK0, _, hCK0'⟩ := schwartz_norm_le_japaneseBracket_rpow f K0
    let B0 : ℝ := CK0 * (2 : ℝ) ^ K0 * japaneseBracket ξ ^ (K0 : ℝ)
    refine ((integrableOn_Ioi_rpow_mul_japaneseBracket_neg hlam hK0_ge).const_mul B0).mono'
      hmeas_int ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
    have hpeetre := peetre_sub_le (ξ - y) ξ K0
    have hsub_eq : (ξ - y) - ξ = -y := by ring
    have hbr_neg : japaneseBracket (-y) = japaneseBracket y := by simp [japaneseBracket_def]
    rw [hsub_eq, hbr_neg] at hpeetre
    rw [Real.rpow_neg (japaneseBracket_pos ξ).le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) K0)] at hpeetre
    dsimp [B0]
    calc
      ‖f (ξ - y)‖ * y ^ (-lam - 1)
          ≤ (CK0 * japaneseBracket (ξ - y) ^ (-(K0 : ℝ))) * y ^ (-lam - 1) := by
            gcongr; exact hCK0' (ξ - y)
      _ ≤ (CK0 * ((2 : ℝ) ^ K0 * japaneseBracket y ^ (-(K0 : ℝ)) *
            japaneseBracket ξ ^ (K0 : ℝ))) * y ^ (-lam - 1) := by gcongr
      _ = CK0 * (2 : ℝ) ^ K0 * japaneseBracket ξ ^ (K0 : ℝ) *
            (y ^ (-lam - 1) * japaneseBracket y ^ (-(K0 : ℝ))) := by ring
  have hint1 : IntegrableOn (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))
      (Set.Ioc 0 (ξ / 2)) :=
    hint_all.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))
      (Set.Ioc (ξ / 2) (2 * ξ)) :=
    hint_all.mono_set fun y hy ↦ lt_trans (half_pos hξ0) hy.1
  have hint3 : IntegrableOn (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))
      (Set.Ioi (2 * ξ)) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi (by linarith))
  rw [hsplit_set, setIntegral_union hdisj1 (measurableSet_Ioc.union measurableSet_Ioi) hint1
      (hint2.union hint3),
    setIntegral_union hdisj2 measurableSet_Ioi hint2 hint3]
  have hb1 : ‖∫ y : ℝ in Set.Ioc 0 (ξ / 2),
      f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ ≤ C1 * ξ ^ (-lam - 1) :=
    norm_fourierConvXPlusI0Fun_Ioc_left hlam f hK_ge hCK0 hCK hξ1 hint1
  have hb2 : ‖∫ y : ℝ in Set.Ioc (ξ / 2) (2 * ξ),
      f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ ≤ C3 * ξ ^ (-lam - 1) :=
    norm_fourierConvXPlusI0Fun_Ioc_mid f hξ1 hint2
  have hb3 : ‖∫ y : ℝ in Set.Ioi (2 * ξ),
      f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ ≤ C2 * ξ ^ (-lam - 1) :=
    norm_fourierConvXPlusI0Fun_Ioi_right hlam f hK_ge hCK0 hCK hξ1 hint3
  calc
    ‖(∫ y : ℝ in Set.Ioc 0 (ξ / 2), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))) +
        ((∫ y : ℝ in Set.Ioc (ξ / 2) (2 * ξ), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))) +
          ∫ y : ℝ in Set.Ioi (2 * ξ), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)))‖
        ≤ ‖∫ y : ℝ in Set.Ioc 0 (ξ / 2), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ +
            (‖∫ y : ℝ in Set.Ioc (ξ / 2) (2 * ξ), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ +
              ‖∫ y : ℝ in Set.Ioi (2 * ξ), f (ξ - y) * ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ C1 * ξ ^ (-lam - 1) + (C3 * ξ ^ (-lam - 1) + C2 * ξ ^ (-lam - 1)) :=
          add_le_add hb1 (add_le_add hb2 hb3)
    _ = (C1 + C2 + C3) * ξ ^ (-lam - 1) := by ring


end PseudofunctionsSobolev1D

end Papers.arxiv_2302_13772
