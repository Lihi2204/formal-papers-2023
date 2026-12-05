module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Problem 3b: Uniform `α`-Independent Wronskian DAE Bounds (`2309.13617`)

Formalizes the `α`-independent stability estimates for the coupled Wronskian differential
algebraic system (`fracCauchy.tex:1227–1255`) of Kaltenbacher and Rundell (`arXiv:2309.13617v1`):
1. `wronskianWeakL2_uniform_bound`: explicit `α`-independent `H¹(0, L)` bound for solutions `dl`
   of the weak `L²`-coefficient scalar ODE `W(t) dl'(t) + B(t) dl(t) = rhs(t)`.
2. `wronskianDAE_H1L2_uniform_bound`: uniform `H¹(0, L) × L²(0, L)` stability estimate for the
   two-excitation coupled Wronskian DAE system.
3. `wronskianDAE_C1C0_uniform_bound`: uniform `C¹([0, L]) × C([0, L])` pointwise stability
   estimate for classical solutions of the coupled Wronskian DAE system.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma intervalIoo_finiteMeasure_est {a b : ℝ} :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_of_memLp_Ioo_est {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 L))) : IntervalIntegrable f volume 0 L := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure_est
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le, IntegrableOn,
    ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  exact hf.integrable one_le_two

private lemma intervalIntegral_abs_le_sqrt_mul_norm_est {L : ℝ} (hL : 0 < L) (f : IntervalL2 L) :
    ∫ t in (0 : ℝ)..L, |f t| ≤ √L * ‖f‖ := by
  have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm f
  have hpow : ((ENNReal.ofReal (L - 0)) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = √L := by
    rw [sub_zero, show (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow]
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, hpow] at hL1
  rw [intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simpa only [Real.norm_eq_abs] using hL1

private lemma memLp_div_continuous_est {L c_W : ℝ} (hcW : 0 < c_W) {W B : ℝ → ℝ}
    (hWc : ContinuousOn W (Icc 0 L)) (hW_low : ∀ t ∈ Icc 0 L, c_W ≤ |W t|)
    (hB : MemLp B 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun t ↦ B t / W t) 2 (volume.restrict (Ioo 0 L)) := by
  have hW_meas : AEStronglyMeasurable (fun t ↦ (W t)⁻¹) (volume.restrict (Ioo 0 L)) :=
    ((hWc.mono Ioo_subset_Icc_self).inv₀ fun t ht h0 ↦ by
      linarith [hW_low t (Ioo_subset_Icc_self ht), h0.symm ▸ abs_zero]).aestronglyMeasurable
      measurableSet_Ioo
  refine (hB.norm.const_mul c_W⁻¹ |>.of_le_mul (hB.aestronglyMeasurable.mul hW_meas) (c := 1)
    ?_).ae_eq (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [one_mul, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_inv,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hcW.le) (norm_nonneg _)), Real.norm_eq_abs,
    mul_comm |B t| _]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hcW (hW_low t (Ioo_subset_Icc_self ht)))
    (abs_nonneg _)

private lemma memLp_contOn_mul {L : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ Icc 0 L, |f x| ≤ M)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ioo 0 L)) := by
  refine (hg.norm.const_mul M).of_le_mul
    (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hg.aestronglyMeasurable) (c := 1) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [one_mul, Real.norm_eq_abs, abs_mul,
    Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf_bd x (Ioo_subset_Icc_self hx)) (abs_nonneg _)

/-- Explicit `α`-independent `H¹(0, L)` bound for solutions `dl` of the weak `L²`-coefficient
Wronskian ODE `W(t) dl'(t) + B(t) dl(t) = rhs(t)` on `(0, L)`. -/
theorem wronskianWeakL2_uniform_bound {L c_W M_B : ℝ} (hL : 0 < L) (hcW : 0 < c_W) (hMB : 0 ≤ M_B) :
    let M_E := Real.exp (L * (M_B / c_W))
    let C_sup := M_E * max 1 (M_E * c_W⁻¹ * √L)
    let C_grad := c_W⁻¹ * (1 + √L * M_B * C_sup)
    let C_W := 1 + √L * C_sup + C_grad
    0 < C_W ∧ ∀ {W B : ℝ → ℝ} (_hWc : ContinuousOn W (Icc 0 L))
      (_hW_low : ∀ t ∈ Icc 0 L, c_W ≤ |W t|)
      (_hB : MemLp B 2 (volume.restrict (Ioo 0 L)))
      (_hB_le : ∀ᵐ t ∂volume.restrict (Ioo 0 L), |B t| ≤ M_B)
      (dl : IntervalH1 L) (rhs : IntervalL2 L)
      (_hode : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
        W t * TauCeti.W1p.gradient dl t +
          B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = rhs t),
      ‖dl‖ ≤ C_W *
        (|TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩| + ‖rhs‖) := by
  intro M_E C_sup C_grad C_W
  have hME_pos : 0 < M_E := Real.exp_pos _
  have hCsup_pos : 0 < C_sup := mul_pos hME_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hCgrad_nn : 0 ≤ C_grad := by positivity
  refine ⟨by positivity, fun {W B} hWc hW_low hB hB_le dl rhs hode ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure_est
  have hW_ne : ∀ t ∈ Icc 0 L, W t ≠ 0 := fun t ht h0 ↦ by
    have := hW_low t ht; rw [h0, abs_zero] at this; linarith
  have ha_mem := memLp_div_continuous_est hcW hWc hW_low hB
  have ha_int := intervalIntegrable_of_memLp_Ioo_est hL ha_mem
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, B t / W t
  let dl_fn : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t)
  let dl₀ : ℝ := TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩
  have hP_ac := ha_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_pos_ac := hP_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hE_pos_cont : ContinuousOn (fun s ↦ Real.exp (P s)) (Icc 0 L) :=
    uIcc_of_le hL.le ▸ hE_pos_ac.continuousOn'
  have hf_mem := memLp_div_continuous_est hcW hWc hW_low (Lp.memLp rhs)
  have hf_int := intervalIntegrable_of_memLp_Ioo_est hL hf_mem
  have h_prod_int := hf_int.mul_continuousOn (uIcc_of_le hL.le ▸ hE_pos_cont)
  let Q : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, (rhs t / W t) * Real.exp (P t)
  have h_diff_ac :=
    (hE_pos_ac.mul (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL dl)).sub
      (h_prod_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have h_ode_ae : ∀ᵐ t, t ∈ Ioo 0 L →
      W t * TauCeti.W1p.gradient dl t + B t * dl_fn t = rhs t := by
    simpa only [ae_restrict_iff' measurableSet_Ioo] using hode
  have h_ae_zero : ∀ᵐ t, t ∈ uIcc 0 L →
      HasDerivAt (fun s ↦ Real.exp (P s) * dl_fn s - Q s) 0 t := by
    filter_upwards [ha_int.ae_hasDerivAt_integral,
      TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL dl, h_prod_int.ae_hasDerivAt_integral,
      h_ode_ae, volume.ae_ne 0, volume.ae_ne L] with t hP_t hdl_t hQ_t hode_t ht0 htL ht_uIcc
    rw [uIcc_of_le hL.le] at ht_uIcc
    have ht_Ioo : t ∈ Ioo 0 L := ⟨lt_of_le_of_ne ht_uIcc.1 ht0.symm, lt_of_le_of_ne ht_uIcc.2 htL⟩
    have hP_at : HasDerivAt P (B t / W t) t := hP_t (uIcc_of_le hL.le ▸ ht_uIcc) 0 left_mem_uIcc
    have hdl_at := hdl_t (uIoc_of_le hL.le ▸ Ioo_subset_Ioc_self ht_Ioo)
    have hQ_at : HasDerivAt Q ((rhs t / W t) * Real.exp (P t)) t :=
      hQ_t (uIcc_of_le hL.le ▸ ht_uIcc) 0 left_mem_uIcc
    refine ((hP_at.exp.fun_mul hdl_at).sub hQ_at).congr_deriv ?_
    have hode' := hode_t ht_Ioo
    have hWt := hW_ne t ht_uIcc
    have hgrad : TauCeti.W1p.gradient dl t = (rhs t - B t * dl_fn t) / W t := by
      field_simp [hWt]; linarith
    rw [hgrad]; ring
  obtain ⟨K, hK⟩ := h_diff_ac.const_of_ae_hasDerivAt_zero h_ae_zero
  have hK0 : K = dl₀ := by
    have h0 := (hK 0 left_mem_uIcc).symm
    change K = Real.exp (P 0) * dl_fn 0 - Q 0 at h0
    have hP0 : P 0 = 0 := intervalIntegral.integral_same
    have hQ0 : Q 0 = 0 := intervalIntegral.integral_same
    have hdl0 : dl_fn 0 = dl₀ := by simp only [dl_fn, dl₀, projIcc_left hL.le]
    rw [hP0, hQ0, hdl0, Real.exp_zero, one_mul, sub_zero] at h0
    exact h0
  have hrep_eq : ∀ s ∈ Icc 0 L, dl_fn s = Real.exp (-P s) * (dl₀ + Q s) := fun s hs ↦ by
    have hs' := (hK s (uIcc_of_le hL.le ▸ hs)).trans hK0
    change Real.exp (P s) * dl_fn s - Q s = dl₀ at hs'
    have hlin : Real.exp (P s) * dl_fn s = dl₀ + Q s := by linarith
    calc dl_fn s = Real.exp (-P s) * (Real.exp (P s) * dl_fn s) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-P s) * (dl₀ + Q s) := by rw [hlin]
  have hP_abs : ∀ s ∈ Icc 0 L, |P s| ≤ L * (M_B / c_W) := fun s hs ↦ by
    have h1 := intervalIntegral.norm_integral_le_integral_norm hs.1 (f := fun t ↦ B t / W t)
      (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have hsub : uIcc 0 s ⊆ uIcc 0 L := by
      rw [uIcc_of_le hL.le, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have h_ae_bd : ∀ᵐ t ∂volume.restrict (Icc 0 s), ‖B t / W t‖ ≤ M_B / c_W := by
      have h_sub_vol : volume.restrict (Icc 0 s) ≤ volume.restrict (Ioo 0 L) :=
        (Measure.restrict_congr_set Ioo_ae_eq_Icc.symm).trans_le
          (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl)
      filter_upwards [hB_le.filter_mono (Measure.ae_mono' (Measure.absolutelyContinuous_of_le
        h_sub_vol)), ae_restrict_mem measurableSet_Icc] with t htB ht_mem
      rw [Real.norm_eq_abs, abs_div]
      exact (div_le_div_of_nonneg_right htB (abs_nonneg (W t))).trans
        (div_le_div_of_nonneg_left hMB hcW (hW_low t ⟨ht_mem.1, ht_mem.2.trans hs.2⟩))
    have h2 : ∫ t in (0 : ℝ)..s, ‖B t / W t‖ ≤ ∫ _ in (0 : ℝ)..s, M_B / c_W :=
      intervalIntegral.integral_mono_ae_restrict hs.1 (ha_int.mono_set hsub).norm
        intervalIntegrable_const h_ae_bd
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hs.2 (div_nonneg hMB hcW.le)))
  have hQ_abs : ∀ s ∈ Icc 0 L, |Q s| ≤ M_E * c_W⁻¹ * √L * ‖rhs‖ := fun s hs ↦ by
    have h1 := intervalIntegral.norm_integral_le_integral_norm hs.1
      (f := fun t ↦ (rhs t / W t) * Real.exp (P t)) (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have hr_int := intervalIntegrable_of_memLp_Ioo_est hL (Lp.memLp rhs)
    have hsub : uIcc 0 s ⊆ uIcc 0 L := by
      rw [uIcc_of_le hL.le, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have h2 := intervalIntegral.integral_mono_on hs.1 (h_prod_int.mono_set hsub).norm
      ((hr_int.mono_set hsub).abs.const_mul (M_E * c_W⁻¹)) fun t ht ↦ by
        have ht_Icc : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hs.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
        have hE : Real.exp (P t) ≤ M_E :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hP_abs t ht_Icc))
        calc |rhs t| / |W t| * Real.exp (P t)
            ≤ (|rhs t| / c_W) * M_E := mul_le_mul
                (div_le_div_of_nonneg_left (abs_nonneg _) hcW (hW_low t ht_Icc)) hE
                (Real.exp_pos _).le (div_nonneg (abs_nonneg _) hcW.le)
          _ = (M_E * c_W⁻¹) * |rhs t| := by ring
    have h3 := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
      (hr_int.abs.const_mul (M_E * c_W⁻¹))
    rw [intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := L)] at h3
    exact h1.trans (h2.trans (h3.trans ((mul_le_mul_of_nonneg_left
      (intervalIntegral_abs_le_sqrt_mul_norm_est hL rhs) (by positivity)).trans_eq (by ring))))
  have hdl_sup : ∀ s ∈ Icc 0 L, |dl_fn s| ≤ C_sup * (|dl₀| + ‖rhs‖) := fun s hs ↦ by
    rw [hrep_eq s hs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hE : Real.exp (-P s) ≤ M_E :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans (hP_abs s hs))
    have hQ : |dl₀ + Q s| ≤ max 1 (M_E * c_W⁻¹ * √L) * (|dl₀| + ‖rhs‖) := by
      have h1 : |dl₀| ≤ max 1 (M_E * c_W⁻¹ * √L) * |dl₀| :=
        le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
      have h2 : M_E * c_W⁻¹ * √L * ‖rhs‖ ≤ max 1 (M_E * c_W⁻¹ * √L) * ‖rhs‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      exact (abs_add_le _ _).trans (by linarith [hQ_abs s hs])
    exact (mul_le_mul hE hQ (abs_nonneg _) hME_pos.le).trans_eq (by dsimp only [C_sup]; ring)
  let S : ℝ := C_sup * (|dl₀| + ‖rhs‖)
  have hS_nn : 0 ≤ S := mul_nonneg hCsup_pos.le (by positivity)
  have h_val_norm : ‖TauCeti.W1p.value dl‖ ≤ √L * S := by
    have hconst_mem : MemLp (fun _ : ℝ ↦ S) 2 (volume.restrict (Ioo 0 L)) := memLp_const S
    have hle_const : ‖TauCeti.W1p.value dl‖ ≤ ‖hconst_mem.toLp (fun _ ↦ S)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL dl,
        hconst_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t hv hc ht
      rw [hv, hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hS_nn]
      exact hdl_sup t (Ioo_subset_Icc_self ht)
    have hne0 : volume.restrict (Ioo 0 L) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
    have hcn : ‖hconst_mem.toLp (fun _ ↦ S)‖ = √L * S := by
      rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.eLpNorm_const _ (by norm_num) hne0,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg hS_nn, ENNReal.toReal_ofReal hS_nn,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow,
        ENNReal.toReal_ofNat, one_div]; ring
    exact hle_const.trans_eq hcn
  have h_grad_norm : ‖TauCeti.W1p.gradient dl‖ ≤ C_grad * (|dl₀| + ‖rhs‖) := by
    let constS : IntervalL2 L := (memLp_const (M_B * S) (μ := volume.restrict (Ioo 0 L))).toLp _
    have hconstS_norm : ‖constS‖ = √L * (M_B * S) := by
      have hne0 : volume.restrict (Ioo 0 L) ≠ 0 := by
        rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
      rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.eLpNorm_const _ (by norm_num) hne0,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hMB hS_nn),
        ENNReal.toReal_ofReal (mul_nonneg hMB hS_nn), ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]; ring
    have hdom := Lp.norm_le_add_of_ae_norm_le (f := TauCeti.W1p.gradient dl) (g := rhs)
      (h := constS) (a := c_W⁻¹) (b := c_W⁻¹) (inv_nonneg.mpr hcW.le) (inv_nonneg.mpr hcW.le) (by
        filter_upwards [hode, hB_le,
          (memLp_const (M_B * S) (μ := volume.restrict (Ioo 0 L))).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t htode htB hcs ht_mem
        have ht_Icc := Ioo_subset_Icc_self ht_mem
        have hWt := hW_ne t ht_Icc
        have hgrad : TauCeti.W1p.gradient dl t = (W t)⁻¹ * (rhs t - B t * dl_fn t) := by
          field_simp [hWt]; linarith
        rw [hgrad, hcs, Real.norm_eq_abs, abs_mul, abs_inv, Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg hMB hS_nn)]
        have hBdl : |B t * dl_fn t| ≤ M_B * S := by
          rw [abs_mul]
          exact mul_le_mul htB (hdl_sup t ht_Icc) (abs_nonneg _) hMB
        have htri : |rhs t - B t * dl_fn t| ≤ |rhs t| + M_B * S :=
          (abs_sub _ _).trans (add_le_add le_rfl hBdl)
        exact (mul_le_mul (inv_anti₀ hcW (hW_low t ht_Icc)) htri (abs_nonneg _)
          (inv_nonneg.mpr hcW.le)).trans_eq (by ring))
    rw [hconstS_norm] at hdom
    have h_rhs_le : c_W⁻¹ * ‖rhs‖ ≤ c_W⁻¹ * (|dl₀| + ‖rhs‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (inv_nonneg.mpr hcW.le)
    calc ‖TauCeti.W1p.gradient dl‖ ≤ c_W⁻¹ * ‖rhs‖ + c_W⁻¹ * (√L * (M_B * S)) := hdom
      _ ≤ c_W⁻¹ * (|dl₀| + ‖rhs‖) + c_W⁻¹ * (√L * M_B * (C_sup * (|dl₀| + ‖rhs‖))) := by
          dsimp only [S]; linarith
      _ = C_grad * (|dl₀| + ‖rhs‖) := by dsimp only [C_grad]; ring
  have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq dl
  have hsum : ‖dl‖ ≤ ‖TauCeti.W1p.value dl‖ + ‖TauCeti.W1p.gradient dl‖ := by
    nlinarith [norm_nonneg dl, norm_nonneg (TauCeti.W1p.value dl),
      norm_nonneg (TauCeti.W1p.gradient dl)]
  calc ‖dl‖ ≤ √L * (C_sup * (|dl₀| + ‖rhs‖)) + C_grad * (|dl₀| + ‖rhs‖) :=
        hsum.trans (add_le_add h_val_norm h_grad_norm)
    _ ≤ C_W * (|dl₀| + ‖rhs‖) := by
        dsimp only [C_W]; nlinarith [show 0 ≤ |dl₀| + ‖rhs‖ by positivity]

/-- Explicit `α`-independent `H¹(0, L) × L²(0, L)` stability estimate for the coupled Wronskian
DAE system (`fracCauchy.tex:1230–1255`) assuming uniform nonvanishing of the Wronskian
`c_W ≤ |W|` and of the `dγ̃` coefficient vector `c_D ≤ U₁² + U₂²`. -/
theorem wronskianDAE_H1L2_uniform_bound {L c_W c_D M_U M_d : ℝ} (hL : 0 < L) (hcW : 0 < c_W)
    (hcD : 0 < c_D) (hMU : 0 ≤ M_U) (hMd : 0 ≤ M_d) :
    ∃ C > 0, ∀ (U₁ U₂ Ux₁ Ux₂ W : ℝ → ℝ) (d₁ d₂ : ℝ → ℝ) (dl : IntervalH1 L)
      (dgam b₁ b₂ : IntervalL2 L),
      ContinuousOn U₁ (Icc 0 L) → ContinuousOn U₂ (Icc 0 L) →
      ContinuousOn Ux₁ (Icc 0 L) → ContinuousOn Ux₂ (Icc 0 L) →
      (∀ x ∈ Icc 0 L, |U₁ x| ≤ M_U ∧ |U₂ x| ≤ M_U ∧ |Ux₁ x| ≤ M_U ∧ |Ux₂ x| ≤ M_U) →
      (∀ x ∈ Icc 0 L, W x = Ux₁ x * U₂ x - Ux₂ x * U₁ x ∧ c_W ≤ |W x| ∧
        c_D ≤ U₁ x ^ 2 + U₂ x ^ 2) →
      MemLp d₁ 2 (volume.restrict (Ioo 0 L)) →
      MemLp d₂ 2 (volume.restrict (Ioo 0 L)) →
      (∀ᵐ x ∂volume.restrict (Ioo 0 L), |d₁ x| ≤ M_d ∧ |d₂ x| ≤ M_d) →
      (∀ᵐ x ∂volume.restrict (Ioo 0 L),
        -Ux₁ x * TauCeti.W1p.gradient dl x +
          d₁ x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) +
          U₁ x * dgam x = b₁ x) →
      (∀ᵐ x ∂volume.restrict (Ioo 0 L),
        -Ux₂ x * TauCeti.W1p.gradient dl x +
          d₂ x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) +
          U₂ x * dgam x = b₂ x) →
      ‖dl‖ + ‖dgam‖ ≤ C *
        (|TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩| +
          ‖b₁‖ + ‖b₂‖) := by
  have hW_bd := wronskianWeakL2_uniform_bound hL hcW (by positivity : 0 ≤ 2 * M_U * M_d)
  let M_E := Real.exp (L * (2 * M_U * M_d / c_W))
  let C_sup := M_E * max 1 (M_E * c_W⁻¹ * √L)
  let C_grad := c_W⁻¹ * (1 + √L * (2 * M_U * M_d) * C_sup)
  let C_W := 1 + √L * C_sup + C_grad
  have hCW_pos : 0 < C_W := hW_bd.1
  let K_dl : ℝ := C_W * max 1 M_U
  let K_gam : ℝ := c_D⁻¹ * (M_U + (2 * M_U ^ 2 + 2 * M_U * M_d) * K_dl)
  let C : ℝ := K_dl + K_gam
  refine ⟨C, by positivity, ?_⟩
  intro U₁ U₂ Ux₁ Ux₂ W d₁ d₂ dl dgam b₁ b₂ hU₁ hU₂ hUx₁ hUx₂ hU_bd hW_prop hd₁ hd₂ hd_le heq₁
    heq₂
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure_est
  let B : ℝ → ℝ := fun x ↦ U₁ x * d₂ x - U₂ x * d₁ x
  let rhs_fn : ℝ → ℝ := fun x ↦ U₁ x * b₂ x - U₂ x * b₁ x
  have hB_mem : MemLp B 2 (volume.restrict (Ioo 0 L)) :=
    (memLp_contOn_mul hU₁ hMU (fun x hx ↦ (hU_bd x hx).1) hd₂).sub
      (memLp_contOn_mul hU₂ hMU (fun x hx ↦ (hU_bd x hx).2.1) hd₁)
  have hrhs_mem : MemLp rhs_fn 2 (volume.restrict (Ioo 0 L)) :=
    (memLp_contOn_mul hU₁ hMU (fun x hx ↦ (hU_bd x hx).1) (Lp.memLp b₂)).sub
      (memLp_contOn_mul hU₂ hMU (fun x hx ↦ (hU_bd x hx).2.1) (Lp.memLp b₁))
  let rhs : IntervalL2 L := hrhs_mem.toLp _
  have hWc : ContinuousOn W (Icc 0 L) :=
    ((hUx₁.mul hU₂).sub (hUx₂.mul hU₁)).congr fun x hx ↦ (hW_prop x hx).1
  have hW_low : ∀ x ∈ Icc 0 L, c_W ≤ |W x| := fun x hx ↦ (hW_prop x hx).2.1
  have hB_le : ∀ᵐ x ∂volume.restrict (Ioo 0 L), |B x| ≤ 2 * M_U * M_d := by
    filter_upwards [hd_le, ae_restrict_mem measurableSet_Ioo] with x hdx hx
    have hxU := hU_bd x (Ioo_subset_Icc_self hx)
    dsimp only [B]
    have h1 : |U₁ x * d₂ x| ≤ M_U * M_d := by
      rw [abs_mul]; exact mul_le_mul hxU.1 hdx.2 (abs_nonneg _) hMU
    have h2 : |U₂ x * d₁ x| ≤ M_U * M_d := by
      rw [abs_mul]; exact mul_le_mul hxU.2.1 hdx.1 (abs_nonneg _) hMU
    exact (abs_sub _ _).trans (by linarith)
  have hode : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      W x * TauCeti.W1p.gradient dl x +
        B x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) = rhs x := by
    filter_upwards [heq₁, heq₂, hrhs_mem.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 hr hx
    rw [hr, (hW_prop x (Ioo_subset_Icc_self hx)).1]
    dsimp only [B, rhs_fn]
    linear_combination U₁ x * h2 - U₂ x * h1
  have hrhs_norm : ‖rhs‖ ≤ M_U * (‖b₁‖ + ‖b₂‖) := by
    have hdom := Lp.norm_le_add_of_ae_norm_le (f := rhs) (g := b₁) (h := b₂)
      hMU hMU (by
        filter_upwards [hrhs_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hr hx
        have hxU := hU_bd x (Ioo_subset_Icc_self hx)
        rw [hr, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        dsimp only [rhs_fn]
        have h1 : |U₁ x * b₂ x| ≤ M_U * |b₂ x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.1 (abs_nonneg _)
        have h2 : |U₂ x * b₁ x| ≤ M_U * |b₁ x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.2.1 (abs_nonneg _)
        exact (abs_sub _ _).trans (by linarith))
    linarith
  let dl₀ : ℝ := TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩
  let N_rhs : ℝ := |dl₀| + ‖b₁‖ + ‖b₂‖
  have hN_nn : 0 ≤ N_rhs := by positivity
  have hdl_le : ‖dl‖ ≤ K_dl * N_rhs := by
    have hraw := hW_bd.2 hWc hW_low hB_mem hB_le dl rhs hode
    have h1 : |dl₀| ≤ max 1 M_U * |dl₀| := le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
    have h2 : ‖rhs‖ ≤ max 1 M_U * (‖b₁‖ + ‖b₂‖) :=
      hrhs_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    calc ‖dl‖ ≤ C_W * (|dl₀| + ‖rhs‖) := hraw
      _ ≤ C_W * (max 1 M_U * N_rhs) := by
          refine mul_le_mul_of_nonneg_left ?_ hCW_pos.le
          dsimp only [N_rhs]; linarith
      _ = K_dl * N_rhs := by dsimp only [K_dl]; ring
  let absL2 : IntervalL2 L → IntervalL2 L := fun f ↦ (Lp.memLp f).abs.toLp _
  have habs_norm : ∀ f : IntervalL2 L, ‖absL2 f‖ ≤ ‖f‖ := fun f ↦ by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(Lp.memLp f).abs.coeFn_toLp] with x hx
    change ‖((Lp.memLp f).abs.toLp _ : ℝ → ℝ) x‖ ≤ ‖f x‖
    rw [hx, Pi.abs_apply, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
  let g_b : IntervalL2 L := absL2 b₁ + absL2 b₂
  let g_u : IntervalL2 L :=
    (2 * M_U ^ 2) • absL2 (TauCeti.W1p.gradient dl) + (2 * M_U * M_d) • absL2 (TauCeti.W1p.value dl)
  have hdgam_le : ‖dgam‖ ≤ K_gam * N_rhs := by
    have hdom := Lp.norm_le_add_of_ae_norm_le (f := dgam) (g := g_b) (h := g_u)
      (a := c_D⁻¹ * M_U) (b := c_D⁻¹) (by positivity) (by positivity) (by
        filter_upwards [heq₁, heq₂, hd_le, TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL dl,
          Lp.coeFn_add (absL2 b₁) (absL2 b₂),
          Lp.coeFn_add ((2 * M_U ^ 2) • absL2 (TauCeti.W1p.gradient dl))
            ((2 * M_U * M_d) • absL2 (TauCeti.W1p.value dl)),
          Lp.coeFn_smul (2 * M_U ^ 2) (absL2 (TauCeti.W1p.gradient dl)),
          Lp.coeFn_smul (2 * M_U * M_d) (absL2 (TauCeti.W1p.value dl)),
          (Lp.memLp b₁).abs.coeFn_toLp, (Lp.memLp b₂).abs.coeFn_toLp,
          (Lp.memLp (TauCeti.W1p.gradient dl)).abs.coeFn_toLp,
          (Lp.memLp (TauCeti.W1p.value dl)).abs.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x h1 h2 hdx hval hgb hgu hsm1 hsm2 hb1a hb2a
            hga hva hx
        have hxU := hU_bd x (Ioo_subset_Icc_self hx)
        have hD := (hW_prop x (Ioo_subset_Icc_self hx)).2.2
        have hD_pos : 0 < U₁ x ^ 2 + U₂ x ^ 2 := hcD.trans_le hD
        have hcomb : (U₁ x ^ 2 + U₂ x ^ 2) * dgam x =
            U₁ x * b₁ x + U₂ x * b₂ x + (U₁ x * Ux₁ x + U₂ x * Ux₂ x) *
              TauCeti.W1p.gradient dl x -
            (U₁ x * d₁ x + U₂ x * d₂ x) *
              TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) := by
          linear_combination U₁ x * h1 + U₂ x * h2
        let num_x : ℝ :=
          U₁ x * b₁ x + U₂ x * b₂ x +
            (U₁ x * Ux₁ x + U₂ x * Ux₂ x) * TauCeti.W1p.gradient dl x -
            (U₁ x * d₁ x + U₂ x * d₂ x) *
              TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)
        have hdgam_eq : dgam x = (U₁ x ^ 2 + U₂ x ^ 2)⁻¹ * num_x := by
          dsimp only [num_x]; rw [← hcomb]; field_simp [hD_pos.ne']
        have hgb_eq : g_b x = |b₁ x| + |b₂ x| := by
          dsimp only [g_b, absL2] at hgb hb1a hb2a ⊢; rw [hgb, Pi.add_apply, hb1a, hb2a]; rfl
        have hgu_eq : g_u x =
            (2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| +
              (2 * M_U * M_d) * |TauCeti.W1p.value dl x| := by
          dsimp only [g_u, absL2] at hgu hsm1 hsm2 hga hva ⊢
          rw [hgu, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul, hga, hva]; rfl
        have hnn_b : 0 ≤ |b₁ x| + |b₂ x| := by positivity
        have hnn_u : 0 ≤ (2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| +
            (2 * M_U * M_d) * |TauCeti.W1p.value dl x| := by positivity
        rw [Real.norm_eq_abs, hdgam_eq, abs_mul, abs_inv,
          Real.norm_of_nonneg (by rw [hgb_eq]; exact hnn_b),
          Real.norm_of_nonneg (by rw [hgu_eq]; exact hnn_u), hgb_eq, hgu_eq,
          abs_of_pos hD_pos, hval]
        have ht1 : |U₁ x * b₁ x + U₂ x * b₂ x| ≤ M_U * (|b₁ x| + |b₂ x|) := by
          have p1 : |U₁ x * b₁ x| ≤ M_U * |b₁ x| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.1 (abs_nonneg _)
          have p2 : |U₂ x * b₂ x| ≤ M_U * |b₂ x| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.2.1 (abs_nonneg _)
          exact (abs_add_le _ _).trans (by linarith)
        have ht2 : |(U₁ x * Ux₁ x + U₂ x * Ux₂ x) * TauCeti.W1p.gradient dl x| ≤
            (2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have q1 : |U₁ x * Ux₁ x| ≤ M_U ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul hxU.1 hxU.2.2.1 (abs_nonneg _) hMU
          have q2 : |U₂ x * Ux₂ x| ≤ M_U ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul hxU.2.1 hxU.2.2.2 (abs_nonneg _) hMU
          exact (abs_add_le _ _).trans (by linarith)
        have ht3 : |(U₁ x * d₁ x + U₂ x * d₂ x) *
            TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)| ≤
            (2 * M_U * M_d) *
              |TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have r1 : |U₁ x * d₁ x| ≤ M_U * M_d := by
            rw [abs_mul]; exact mul_le_mul hxU.1 hdx.1 (abs_nonneg _) hMU
          have r2 : |U₂ x * d₂ x| ≤ M_U * M_d := by
            rw [abs_mul]; exact mul_le_mul hxU.2.1 hdx.2 (abs_nonneg _) hMU
          exact (abs_add_le _ _).trans (by linarith)
        have hsum_abs : |num_x| ≤ M_U * (|b₁ x| + |b₂ x|) +
              ((2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| +
                (2 * M_U * M_d) *
                  |TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)|) := by
          have hsub := abs_sub (U₁ x * b₁ x + U₂ x * b₂ x + (U₁ x * Ux₁ x + U₂ x * Ux₂ x) *
              TauCeti.W1p.gradient dl x) ((U₁ x * d₁ x + U₂ x * d₂ x) *
              TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x))
          have hadd := abs_add_le (U₁ x * b₁ x + U₂ x * b₂ x)
            ((U₁ x * Ux₁ x + U₂ x * Ux₂ x) * TauCeti.W1p.gradient dl x)
          dsimp only [num_x]; linarith
        calc (U₁ x ^ 2 + U₂ x ^ 2)⁻¹ * |num_x| ≤ c_D⁻¹ * |num_x| :=
              mul_le_mul_of_nonneg_right (inv_anti₀ hcD hD) (abs_nonneg _)
          _ ≤ c_D⁻¹ * (M_U * (|b₁ x| + |b₂ x|) + ((2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| +
                (2 * M_U * M_d) *
                  |TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)|)) :=
              mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hcD.le)
          _ = c_D⁻¹ * M_U * (|b₁ x| + |b₂ x|) + c_D⁻¹ * ((2 * M_U ^ 2) *
                |TauCeti.W1p.gradient dl x| + (2 * M_U * M_d) *
                  |TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)|) := by ring)
    have hgb_norm : ‖g_b‖ ≤ N_rhs := by
      calc ‖g_b‖ ≤ ‖absL2 b₁‖ + ‖absL2 b₂‖ := norm_add_le _ _
        _ ≤ ‖b₁‖ + ‖b₂‖ := add_le_add (habs_norm b₁) (habs_norm b₂)
        _ ≤ N_rhs := by dsimp only [N_rhs]; linarith [abs_nonneg dl₀]
    have hdl_sq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq dl
    have hval_le_dl : ‖TauCeti.W1p.value dl‖ ≤ ‖dl‖ := by
      have : ‖TauCeti.W1p.value dl‖ ^ 2 ≤ ‖dl‖ ^ 2 := by
        linarith [sq_nonneg ‖TauCeti.W1p.gradient dl‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have hgrad_le_dl : ‖TauCeti.W1p.gradient dl‖ ≤ ‖dl‖ := by
      have : ‖TauCeti.W1p.gradient dl‖ ^ 2 ≤ ‖dl‖ ^ 2 := by
        linarith [sq_nonneg ‖TauCeti.W1p.value dl‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have hgu_norm : ‖g_u‖ ≤ (2 * M_U ^ 2 + 2 * M_U * M_d) * ‖dl‖ := by
      calc ‖g_u‖ ≤ ‖(2 * M_U ^ 2) • absL2 (TauCeti.W1p.gradient dl)‖ +
            ‖(2 * M_U * M_d) • absL2 (TauCeti.W1p.value dl)‖ := norm_add_le _ _
        _ = (2 * M_U ^ 2) * ‖absL2 (TauCeti.W1p.gradient dl)‖ +
            (2 * M_U * M_d) * ‖absL2 (TauCeti.W1p.value dl)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity)]
        _ ≤ (2 * M_U ^ 2) * ‖TauCeti.W1p.gradient dl‖ +
            (2 * M_U * M_d) * ‖TauCeti.W1p.value dl‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (habs_norm _) (by positivity))
              (mul_le_mul_of_nonneg_left (habs_norm _) (by positivity))
        _ ≤ (2 * M_U ^ 2) * ‖dl‖ + (2 * M_U * M_d) * ‖dl‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hgrad_le_dl (by positivity))
              (mul_le_mul_of_nonneg_left hval_le_dl (by positivity))
        _ = (2 * M_U ^ 2 + 2 * M_U * M_d) * ‖dl‖ := by ring
    calc ‖dgam‖ ≤ c_D⁻¹ * M_U * ‖g_b‖ + c_D⁻¹ * ‖g_u‖ := hdom
      _ ≤ c_D⁻¹ * M_U * N_rhs + c_D⁻¹ * ((2 * M_U ^ 2 + 2 * M_U * M_d) * (K_dl * N_rhs)) :=
          add_le_add (mul_le_mul_of_nonneg_left hgb_norm (by positivity))
            (mul_le_mul_of_nonneg_left (hgu_norm.trans
              (mul_le_mul_of_nonneg_left hdl_le (by positivity))) (inv_nonneg.mpr hcD.le))
      _ = K_gam * N_rhs := by dsimp only [K_gam]; ring
  exact (add_le_add hdl_le hdgam_le).trans_eq (by dsimp only [C, N_rhs]; ring)

/-- Uniform `C¹([0, L]) × C([0, L])` pointwise stability estimate for classical solutions of
the Wronskian DAE system (`fracCauchy.tex:1252–1255`). -/
theorem wronskianDAE_C1C0_uniform_bound {L c_W c_D M_U M_d : ℝ} (_hL : 0 < L) (hcW : 0 < c_W)
    (hcD : 0 < c_D) (hMU : 0 ≤ M_U) (hMd : 0 ≤ M_d) :
    ∃ C > 0, ∀ (U₁ U₂ Ux₁ Ux₂ W d₁ d₂ dl dl' dgam b₁ b₂ : ℝ → ℝ) (B_rhs : ℝ),
      0 ≤ B_rhs →
      ContinuousOn U₁ (Icc 0 L) → ContinuousOn U₂ (Icc 0 L) →
      ContinuousOn Ux₁ (Icc 0 L) → ContinuousOn Ux₂ (Icc 0 L) →
      ContinuousOn d₁ (Icc 0 L) → ContinuousOn d₂ (Icc 0 L) →
      ContinuousOn dl (Icc 0 L) → ContinuousOn dl' (Icc 0 L) →
      ContinuousOn b₁ (Icc 0 L) → ContinuousOn b₂ (Icc 0 L) →
      (∀ x ∈ Ioo 0 L, HasDerivAt dl (dl' x) x) →
      (∀ x ∈ Icc 0 L, |U₁ x| ≤ M_U ∧ |U₂ x| ≤ M_U ∧ |Ux₁ x| ≤ M_U ∧ |Ux₂ x| ≤ M_U) →
      (∀ x ∈ Icc 0 L, W x = Ux₁ x * U₂ x - Ux₂ x * U₁ x ∧ c_W ≤ |W x| ∧
        c_D ≤ U₁ x ^ 2 + U₂ x ^ 2) →
      (∀ x ∈ Icc 0 L, |d₁ x| ≤ M_d ∧ |d₂ x| ≤ M_d) →
      (∀ x ∈ Icc 0 L, |b₁ x| ≤ B_rhs ∧ |b₂ x| ≤ B_rhs) →
      (∀ x ∈ Icc 0 L, -Ux₁ x * dl' x + d₁ x * dl x + U₁ x * dgam x = b₁ x) →
      (∀ x ∈ Icc 0 L, -Ux₂ x * dl' x + d₂ x * dl x + U₂ x * dgam x = b₂ x) →
      ∀ x ∈ Icc 0 L, |dl x| + |dl' x| + |dgam x| ≤ C * (|dl 0| + B_rhs) := by
  let M_B : ℝ := 2 * M_U * M_d
  let M_E : ℝ := Real.exp (L * (M_B / c_W))
  let C_sup : ℝ := M_E * max 1 (M_E * c_W⁻¹ * 2 * M_U * L)
  let C_der : ℝ := c_W⁻¹ * (2 * M_U + M_B * C_sup)
  let C_gam : ℝ := c_D⁻¹ * (2 * M_U + 2 * M_U ^ 2 * C_der + 2 * M_U * M_d * C_sup)
  let C : ℝ := C_sup + C_der + C_gam
  have hME_pos : 0 < M_E := Real.exp_pos _
  have hCsup_pos : 0 < C_sup := mul_pos hME_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨C, by positivity, ?_⟩
  intro U₁ U₂ Ux₁ Ux₂ W d₁ d₂ dl dl' dgam b₁ b₂ B_rhs hBrhs hU₁ hU₂ hUx₁ hUx₂ hd₁ hd₂ hdl hdl'
    hb₁ hb₂ hderiv hU_bd hW_prop hd_bd hb_bd heq₁ heq₂
  have hWc : ContinuousOn W (Icc 0 L) :=
    ((hUx₁.mul hU₂).sub (hUx₂.mul hU₁)).congr fun x hx ↦ (hW_prop x hx).1
  have hW_ne : ∀ x ∈ Icc 0 L, W x ≠ 0 := fun x hx h0 ↦ by
    have := (hW_prop x hx).2.1; rw [h0, abs_zero] at this; linarith
  let B : ℝ → ℝ := fun x ↦ U₁ x * d₂ x - U₂ x * d₁ x
  let rhs : ℝ → ℝ := fun x ↦ U₁ x * b₂ x - U₂ x * b₁ x
  have hBc : ContinuousOn B (Icc 0 L) := (hU₁.mul hd₂).sub (hU₂.mul hd₁)
  have hrhsc : ContinuousOn rhs (Icc 0 L) := (hU₁.mul hb₂).sub (hU₂.mul hb₁)
  have hBWc : ContinuousOn (fun t ↦ B t / W t) (Icc 0 L) := hBc.div hWc hW_ne
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, B t / W t
  have hP_der : ∀ s ∈ Icc 0 L, HasDerivWithinAt P (B s / W s) (Icc 0 L) s := fun s hs ↦ by
    have : Fact (s ∈ Icc 0 L) := ⟨hs⟩
    have hint : IntervalIntegrable (fun t ↦ B t / W t) volume 0 s :=
      (hBWc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hsm : StronglyMeasurableAtFilter (fun t ↦ B t / W t) (nhdsWithin s (Icc 0 L)) volume :=
      hBWc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hsm (hBWc s hs)
  have hP_cont : ContinuousOn P (Icc 0 L) := fun s hs ↦ (hP_der s hs).continuousWithinAt
  have hP_der_Ioo : ∀ s ∈ Ioo 0 L, HasDerivAt P (B s / W s) s := fun s hs ↦
    (hP_der s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  let q : ℝ → ℝ := fun s ↦ Real.exp (P s) * dl s
  let q' : ℝ → ℝ := fun s ↦ Real.exp (P s) * (rhs s / W s)
  have hq_cont : ContinuousOn q (Icc 0 L) :=
    (Real.continuous_exp.comp_continuousOn hP_cont).mul hdl
  have hq'_cont : ContinuousOn q' (Icc 0 L) :=
    (Real.continuous_exp.comp_continuousOn hP_cont).mul (hrhsc.div hWc hW_ne)
  have hftc : ∀ s ∈ Icc 0 L, q s - q 0 = ∫ t in (0 : ℝ)..s, q' t := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 L := Icc_subset_Icc_right hs.2
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hq_cont.mono hsub) ?_
      ((hq'_cont.mono hsub).intervalIntegrable_of_Icc hs.1)).symm
    intro t ht
    have ht_Icc : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.le.trans hs.2⟩
    have ht_Ioo : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans_le hs.2⟩
    refine ((hP_der_Ioo t ht_Ioo).exp.mul (hderiv t ht_Ioo)).congr_deriv ?_
    have h1 := heq₁ t ht_Icc
    have h2 := heq₂ t ht_Icc
    have hW_ode : W t * dl' t + B t * dl t = rhs t := by
      rw [(hW_prop t ht_Icc).1]; dsimp only [B, rhs]; linear_combination U₁ t * h2 - U₂ t * h1
    have hdl'_eq : dl' t = (rhs t - B t * dl t) / W t := by
      field_simp [hW_ne t ht_Icc]; linarith
    dsimp only [q']
    rw [hdl'_eq]; ring
  have hB_bd : ∀ t ∈ Icc 0 L, |B t| ≤ M_B := fun t ht ↦ by
    have htU := hU_bd t ht; have htd := hd_bd t ht
    dsimp only [B, M_B]
    have p1 : |U₁ t * d₂ t| ≤ M_U * M_d := by
      rw [abs_mul]; exact mul_le_mul htU.1 htd.2 (abs_nonneg _) hMU
    have p2 : |U₂ t * d₁ t| ≤ M_U * M_d := by
      rw [abs_mul]; exact mul_le_mul htU.2.1 htd.1 (abs_nonneg _) hMU
    exact (abs_sub _ _).trans (by linarith)
  have hrhs_bd : ∀ t ∈ Icc 0 L, |rhs t| ≤ 2 * M_U * B_rhs := fun t ht ↦ by
    have htU := hU_bd t ht; have htb := hb_bd t ht
    dsimp only [rhs]
    have p1 : |U₁ t * b₂ t| ≤ M_U * B_rhs := by
      rw [abs_mul]; exact mul_le_mul htU.1 htb.2 (abs_nonneg _) hMU
    have p2 : |U₂ t * b₁ t| ≤ M_U * B_rhs := by
      rw [abs_mul]; exact mul_le_mul htU.2.1 htb.1 (abs_nonneg _) hMU
    exact (abs_sub _ _).trans (by linarith)
  have hP_bd : ∀ s ∈ Icc 0 L, |P s| ≤ L * (M_B / c_W) := fun s hs ↦ by
    have h1 := intervalIntegral.norm_integral_le_integral_norm hs.1 (f := fun t ↦ B t / W t)
      (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have h2 := intervalIntegral.integral_mono_on hs.1
      ((hBWc.mono (Icc_subset_Icc_right hs.2)).norm.intervalIntegrable_of_Icc hs.1)
      (intervalIntegrable_const (μ := volume) (c := M_B / c_W)) fun t ht ↦ by
        have ht_Icc : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hs.2⟩
        rw [Real.norm_eq_abs, abs_div]
        exact (div_le_div_of_nonneg_right (hB_bd t ht_Icc) (abs_nonneg (W t))).trans
          (div_le_div_of_nonneg_left (by positivity) hcW (hW_prop t ht_Icc).2.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hs.2 (div_nonneg (by positivity) hcW.le)))
  have hdl_sup : ∀ s ∈ Icc 0 L, |dl s| ≤ C_sup * (|dl 0| + B_rhs) := fun s hs ↦ by
    have hq0 : q 0 = dl 0 := by
      simp only [q, P, intervalIntegral.integral_same, Real.exp_zero, one_mul]
    have hq_int : |∫ t in (0 : ℝ)..s, q' t| ≤ M_E * c_W⁻¹ * 2 * M_U * L * B_rhs := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm hs.1 (f := q') (μ := volume)
      rw [Real.norm_eq_abs] at h1
      have h2 := intervalIntegral.integral_mono_on hs.1
        ((hq'_cont.mono (Icc_subset_Icc_right hs.2)).norm.intervalIntegrable_of_Icc hs.1)
        (intervalIntegrable_const (μ := volume) (c := M_E * c_W⁻¹ * 2 * M_U * B_rhs)) fun t ht ↦ by
          have ht_Icc : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hs.2⟩
          dsimp only [q']
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
          have hE : Real.exp (P t) ≤ M_E :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hP_bd t ht_Icc))
          have hd : |rhs t| / |W t| ≤ 2 * M_U * B_rhs / c_W :=
            (div_le_div_of_nonneg_right (hrhs_bd t ht_Icc) (abs_nonneg (W t))).trans
              (div_le_div_of_nonneg_left (by positivity) hcW (hW_prop t ht_Icc).2.1)
          exact (mul_le_mul hE hd (by positivity) hME_pos.le).trans_eq (by ring)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
      exact h1.trans (h2.trans (by
        calc s * (M_E * c_W⁻¹ * 2 * M_U * B_rhs)
            ≤ L * (M_E * c_W⁻¹ * 2 * M_U * B_rhs) :=
              mul_le_mul_of_nonneg_right hs.2 (by positivity)
          _ = M_E * c_W⁻¹ * 2 * M_U * L * B_rhs := by ring))
    have hdl_eq : dl s = Real.exp (-P s) * (dl 0 + ∫ t in (0 : ℝ)..s, q' t) := by
      have hqs : q s = dl 0 + ∫ t in (0 : ℝ)..s, q' t := by linarith [hftc s hs, hq0]
      calc dl s = Real.exp (-P s) * q s := by
            dsimp only [q]
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-P s) * (dl 0 + ∫ t in (0 : ℝ)..s, q' t) := by rw [hqs]
    rw [hdl_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hE : Real.exp (-P s) ≤ M_E :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans (hP_bd s hs))
    have hsum : |dl 0 + ∫ t in (0 : ℝ)..s, q' t| ≤
        max 1 (M_E * c_W⁻¹ * 2 * M_U * L) * (|dl 0| + B_rhs) := by
      have p1 : |dl 0| ≤ max 1 (M_E * c_W⁻¹ * 2 * M_U * L) * |dl 0| :=
        le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
      have p2 : M_E * c_W⁻¹ * 2 * M_U * L * B_rhs ≤
          max 1 (M_E * c_W⁻¹ * 2 * M_U * L) * B_rhs :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hBrhs
      exact (abs_add_le _ _).trans (by linarith)
    exact (mul_le_mul hE hsum (abs_nonneg _) hME_pos.le).trans_eq (by dsimp only [C_sup]; ring)
  intro x hx
  have hxU := hU_bd x hx
  have h1 := heq₁ x hx
  have h2 := heq₂ x hx
  have hdl_x := hdl_sup x hx
  have hW_ode : W x * dl' x + B x * dl x = rhs x := by
    rw [(hW_prop x hx).1]; dsimp only [B, rhs]; linear_combination U₁ x * h2 - U₂ x * h1
  have hdl'_eq : dl' x = (W x)⁻¹ * (rhs x - B x * dl x) := by
    field_simp [hW_ne x hx]; linarith
  have hdl'_x : |dl' x| ≤ C_der * (|dl 0| + B_rhs) := by
    rw [hdl'_eq, abs_mul, abs_inv]
    have hBdl : |B x * dl x| ≤ M_B * (C_sup * (|dl 0| + B_rhs)) := by
      rw [abs_mul]; exact mul_le_mul (hB_bd x hx) hdl_x (abs_nonneg _) (by positivity)
    have hrhs_le : |rhs x| ≤ 2 * M_U * (|dl 0| + B_rhs) :=
      (hrhs_bd x hx).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
        (by positivity))
    have htri : |rhs x - B x * dl x| ≤ (2 * M_U + M_B * C_sup) * (|dl 0| + B_rhs) :=
      (abs_sub _ _).trans (by linarith)
    exact (mul_le_mul (inv_anti₀ hcW (hW_prop x hx).2.1) htri (abs_nonneg _)
      (inv_nonneg.mpr hcW.le)).trans_eq (by dsimp only [C_der]; ring)
  have hD := (hW_prop x hx).2.2
  have hD_pos : 0 < U₁ x ^ 2 + U₂ x ^ 2 := hcD.trans_le hD
  have hcomb : (U₁ x ^ 2 + U₂ x ^ 2) * dgam x =
      U₁ x * b₁ x + U₂ x * b₂ x + (U₁ x * Ux₁ x + U₂ x * Ux₂ x) * dl' x -
        (U₁ x * d₁ x + U₂ x * d₂ x) * dl x := by
    linear_combination U₁ x * h1 + U₂ x * h2
  have hdgam_eq : dgam x = (U₁ x ^ 2 + U₂ x ^ 2)⁻¹ *
      (U₁ x * b₁ x + U₂ x * b₂ x + (U₁ x * Ux₁ x + U₂ x * Ux₂ x) * dl' x -
        (U₁ x * d₁ x + U₂ x * d₂ x) * dl x) := by
    rw [← hcomb]; field_simp [hD_pos.ne']
  have hdgam_x : |dgam x| ≤ C_gam * (|dl 0| + B_rhs) := by
    rw [hdgam_eq, abs_mul, abs_inv, abs_of_pos hD_pos]
    have htb := hb_bd x hx; have htd := hd_bd x hx
    have p1 : |U₁ x * b₁ x + U₂ x * b₂ x| ≤ 2 * M_U * B_rhs := by
      have q1 : |U₁ x * b₁ x| ≤ M_U * B_rhs := by
        rw [abs_mul]; exact mul_le_mul hxU.1 htb.1 (abs_nonneg _) hMU
      have q2 : |U₂ x * b₂ x| ≤ M_U * B_rhs := by
        rw [abs_mul]; exact mul_le_mul hxU.2.1 htb.2 (abs_nonneg _) hMU
      exact (abs_add_le _ _).trans (by linarith)
    have p2 : |(U₁ x * Ux₁ x + U₂ x * Ux₂ x) * dl' x| ≤ 2 * M_U ^ 2 * |dl' x| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have q1 : |U₁ x * Ux₁ x| ≤ M_U ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hxU.1 hxU.2.2.1 (abs_nonneg _) hMU
      have q2 : |U₂ x * Ux₂ x| ≤ M_U ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hxU.2.1 hxU.2.2.2 (abs_nonneg _) hMU
      exact (abs_add_le _ _).trans (by linarith)
    have p3 : |(U₁ x * d₁ x + U₂ x * d₂ x) * dl x| ≤ 2 * M_U * M_d * |dl x| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have q1 : |U₁ x * d₁ x| ≤ M_U * M_d := by
        rw [abs_mul]; exact mul_le_mul hxU.1 htd.1 (abs_nonneg _) hMU
      have q2 : |U₂ x * d₂ x| ≤ M_U * M_d := by
        rw [abs_mul]; exact mul_le_mul hxU.2.1 htd.2 (abs_nonneg _) hMU
      exact (abs_add_le _ _).trans (by linarith)
    have htri : |U₁ x * b₁ x + U₂ x * b₂ x + (U₁ x * Ux₁ x + U₂ x * Ux₂ x) * dl' x -
          (U₁ x * d₁ x + U₂ x * d₂ x) * dl x| ≤
        (2 * M_U + 2 * M_U ^ 2 * C_der + 2 * M_U * M_d * C_sup) * (|dl 0| + B_rhs) := by
      have ha1 := abs_sub (U₁ x * b₁ x + U₂ x * b₂ x + (U₁ x * Ux₁ x + U₂ x * Ux₂ x) * dl' x)
        ((U₁ x * d₁ x + U₂ x * d₂ x) * dl x)
      have ha2 := abs_add_le (U₁ x * b₁ x + U₂ x * b₂ x) ((U₁ x * Ux₁ x + U₂ x * Ux₂ x) * dl' x)
      have hb_le : 2 * M_U * B_rhs ≤ 2 * M_U * (|dl 0| + B_rhs) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
      have hdl'_m := mul_le_mul_of_nonneg_left hdl'_x (by positivity : 0 ≤ 2 * M_U ^ 2)
      have hdl_m := mul_le_mul_of_nonneg_left hdl_x (by positivity : 0 ≤ 2 * M_U * M_d)
      linarith
    exact (mul_le_mul (inv_anti₀ hcD hD) htri (abs_nonneg _) (inv_nonneg.mpr hcD.le)).trans_eq
      (by dsimp only [C_gam]; ring)
  exact (add_le_add (add_le_add hdl_x hdl'_x) hdgam_x).trans_eq (by dsimp only [C]; ring)

end Papers.arxiv_2309_13617
