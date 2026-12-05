module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs
public import Papers.arxiv_2309_13617.Cauchy3Operators
public import Papers.arxiv_2309_13617.Cauchy3Forward

import PaperLib.Analysis.Complex.GraphBoundaryUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Problem 3a (Linearised Uniqueness & Weak `L²` Wronskian Solver): `ker F̃' ∩ ker P₀ = {0}`

Formalizes the weak `L²`-coefficient Wronskian ODE uniqueness and solver (`wronskianWeakL2_unique`,
`existsUnique_wronskianWeakL2`), the continuous linear elimination inverse `wronskianSystemCLM` for
`(dl, dgam) ∈ H¹(0, L) × L²(0, L)` with `dl(0) = 0`, and the full linearised uniqueness theorem
`ker_ftilLinCLM_inf_ker_penaltyOp3_eq_bot` (`fracCauchy.tex`, Section 3, `1134–1140`) for
Kaltenbacher and Rundell (`arXiv:2309.13617v1`).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Weak `L²`-Coefficient Wronskian ODE Uniqueness and Bounded Solver -/

private lemma intervalIoo_finiteMeasure {a b : ℝ} : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_of_memLp_Ioo {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 L))) : IntervalIntegrable f volume 0 L := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le, IntegrableOn,
    ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  exact hf.integrable one_le_two

private lemma intervalIntegral_abs_le_sqrt_mul_norm {L : ℝ} (hL : 0 < L) (f : IntervalL2 L) :
    ∫ t in (0 : ℝ)..L, |f t| ≤ √L * ‖f‖ := by
  have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm f
  have hpow : ((ENNReal.ofReal (L - 0)) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = √L := by
    rw [sub_zero, show (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow]
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, hpow] at hL1
  rw [intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simpa only [Real.norm_eq_abs] using hL1

private lemma norm_toLp_const_Ioo {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C) :
    ‖(memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).toLp (fun _ ↦ C)‖ =
      √(b - a) * C := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := intervalIoo_finiteMeasure
  have hne0 : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
  rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.eLpNorm_const _ (by norm_num) hne0,
    Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg hC, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
  ring

private lemma norm_toLp_le_sqrt_mul_bound {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ t ∈ Ioo a b, |f t| ≤ C) :
    ‖hf.toLp f‖ ≤ √(b - a) * C := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := intervalIoo_finiteMeasure
  calc ‖hf.toLp f‖ ≤ ‖(memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).toLp _‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hf.coeFn_toLp,
          (memLp_const C (μ := volume.restrict (Ioo a b)) (p := 2)).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t ht hc ht_mem
        rw [ht, hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
        exact hle t ht_mem
    _ = √(b - a) * C := norm_toLp_const_Ioo hab hC

private lemma memLp_cont_mul {L : ℝ} (hL : 0 < L) {g f : ℝ → ℝ} (hg : Continuous g)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun x ↦ g x * f x) 2 (volume.restrict (Ioo 0 L)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hL.le))
  refine (hf.norm.const_mul M).of_le_mul (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (c := 1) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [one_mul, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg _)),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using hM x (Ioo_subset_Icc_self hx)) (abs_nonneg _)

private lemma memLp_div_continuous {L c_W : ℝ} (_hL : 0 < L) (hcW : 0 < c_W) {W B : ℝ → ℝ}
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

/-- Weak `H¹(0, L) × L²(0, L)` uniqueness for `W(t) dl'(t) + B(t) dl(t) = 0` a.e. on `(0, L)`
when `W` is continuous and nonvanishing on `[0, L]` and `B ∈ L²(0, L)`. -/
theorem wronskianWeakL2_unique {L : ℝ} (hL : 0 < L) {W B : ℝ → ℝ}
    (hWc : ContinuousOn W (Icc 0 L)) (hW_ne : ∀ t ∈ Icc 0 L, W t ≠ 0)
    (hB : MemLp B 2 (volume.restrict (Ioo 0 L))) {dl : IntervalH1 L}
    (hdl0 : TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = 0)
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
      W t * TauCeti.W1p.gradient dl t +
        B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = 0) :
    dl = 0 := by
  have hW_ne_zero : ∀ t ∈ Icc 0 L, 0 < |W t| := fun t ht ↦ abs_pos.mpr (hW_ne t ht)
  obtain ⟨t_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩ hWc.abs
  let c_W : ℝ := |W t_min|
  have hcW : 0 < c_W := hW_ne_zero t_min ‹_›
  have hW_low : ∀ t ∈ Icc 0 L, c_W ≤ |W t| := fun t ht ↦ hmin ht
  have ha_mem := memLp_div_continuous hL hcW hWc hW_low hB
  have ha_int := intervalIntegrable_of_memLp_Ioo hL ha_mem
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, B t / W t
  let dl_fn : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t)
  have hE_ac :=
    (ha_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hq_ac := hE_ac.mul (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL dl)
  have hq_ae_zero : ∀ᵐ t, t ∈ uIcc 0 L → HasDerivAt (fun s ↦ Real.exp (P s) * dl_fn s) 0 t := by
    have h_ode_ae : ∀ᵐ t, t ∈ Ioo 0 L → W t * TauCeti.W1p.gradient dl t + B t * dl_fn t = 0 := by
      simpa only [ae_restrict_iff' measurableSet_Ioo] using hode
    filter_upwards [ha_int.ae_hasDerivAt_integral,
      TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL dl, h_ode_ae,
      volume.ae_ne 0, volume.ae_ne L] with t hP_t hdl_t hode_t ht0 htL ht_uIcc
    rw [uIcc_of_le hL.le] at ht_uIcc
    have ht_Ioo : t ∈ Ioo 0 L := ⟨lt_of_le_of_ne ht_uIcc.1 ht0.symm, lt_of_le_of_ne ht_uIcc.2 htL⟩
    have hP_at : HasDerivAt P (B t / W t) t := hP_t (uIcc_of_le hL.le ▸ ht_uIcc) 0 left_mem_uIcc
    have hdl_at := hdl_t (uIoc_of_le hL.le ▸ Ioo_subset_Ioc_self ht_Ioo)
    refine (hP_at.exp.fun_mul hdl_at).congr_deriv ?_
    have hode' := hode_t ht_Ioo
    have hWt := hW_ne t ht_uIcc
    have hgrad : TauCeti.W1p.gradient dl t = -(B t / W t) * dl_fn t := by
      have : W t * TauCeti.W1p.gradient dl t = -(B t * dl_fn t) := eq_neg_of_add_eq_zero_left hode'
      calc TauCeti.W1p.gradient dl t = (W t)⁻¹ * (W t * TauCeti.W1p.gradient dl t) := by
            field_simp [hWt]
        _ = (W t)⁻¹ * (-(B t * dl_fn t)) := by rw [this]
        _ = -(B t / W t) * dl_fn t := by ring
    rw [hgrad]; ring
  obtain ⟨C, hC⟩ := hq_ac.const_of_ae_hasDerivAt_zero hq_ae_zero
  have hC0 : C = 0 := by
    have hdl_fn0 : dl_fn 0 = 0 := by simpa only [dl_fn, projIcc_left hL.le] using hdl0
    have h0 := (hC 0 left_mem_uIcc).symm
    change C = Real.exp (P 0) * dl_fn 0 at h0
    simpa only [hdl_fn0, mul_zero] using h0
  have hrep0 : TauCeti.W1p.intervalRepresentativeL hL dl = 0 := by
    ext ⟨t, ht⟩
    have hqt := (hC t (uIcc_of_le hL.le ▸ ht)).trans hC0
    have hdl_t : dl_fn t = 0 := (mul_eq_zero.mp hqt).resolve_left (Real.exp_ne_zero _)
    simpa only [ContinuousMap.coe_zero, Pi.zero_apply, dl_fn, projIcc_of_mem hL.le ht] using hdl_t
  exact TauCeti.W1p.intervalRepresentativeL_injective hL (hrep0.trans (map_zero _).symm)

private lemma existsUnique_wronskianWeakL2_of_bound {L c_W M_B : ℝ} (hL : 0 < L) (hcW : 0 < c_W)
    (_hMB : 0 ≤ M_B) {W B : ℝ → ℝ} (hWc : ContinuousOn W (Icc 0 L))
    (hW_low : ∀ t ∈ Icc 0 L, c_W ≤ |W t|) (hB : MemLp B 2 (volume.restrict (Ioo 0 L)))
    (hB_le : ‖hB.toLp B‖ ≤ M_B) :
    let M_E : ℝ := Real.exp (√L * (c_W⁻¹ * M_B))
    let C_sup : ℝ := M_E * max 1 (M_E * c_W⁻¹ * √L)
    let C_grad : ℝ := c_W⁻¹ * (1 + M_B * C_sup)
    let C : ℝ := 1 + √L * C_sup + C_grad
    ∀ (dl₀ : ℝ) (rhs : IntervalL2 L),
      ∃! dl : IntervalH1 L,
        TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = dl₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 L),
          W t * TauCeti.W1p.gradient dl t +
            B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = rhs t) ∧
        ‖dl‖ ≤ C * (|dl₀| + ‖rhs‖) := by
  intro M_E C_sup C_grad C dl₀ rhs
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure
  have hW_ne : ∀ t ∈ Icc 0 L, W t ≠ 0 := fun t ht h0 ↦ by
    have := hW_low t ht; rw [h0, abs_zero] at this; linarith
  have ha_mem := memLp_div_continuous hL hcW hWc hW_low hB
  have ha_int := intervalIntegrable_of_memLp_Ioo hL ha_mem
  let a_lp : IntervalL2 L := ha_mem.toLp _
  let B_lp : IntervalL2 L := hB.toLp B
  have ha_norm : ‖a_lp‖ ≤ c_W⁻¹ * ‖B_lp‖ := by
    refine Lp.norm_le_add_of_ae_norm_le (f := a_lp) (g := B_lp) (h := (0 : IntervalL2 L))
      (inv_nonneg.mpr hcW.le) zero_le_one (by
        filter_upwards [ha_mem.coeFn_toLp, hB.coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)), ae_restrict_mem measurableSet_Ioo] with
          t ha hb hz ht
        rw [ha, hb, hz, Pi.zero_apply, norm_zero, mul_zero, add_zero, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_div]
        exact (div_le_div₀ (abs_nonneg _) le_rfl hcW (hW_low t (Ioo_subset_Icc_self ht))).trans_eq
          (div_eq_inv_mul _ _)) |>.trans_eq
      (by simp)
  have ha_norm_MB : ‖a_lp‖ ≤ c_W⁻¹ * M_B :=
    ha_norm.trans (mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr hcW.le))
  have hME_pos : 0 < M_E := Real.exp_pos _
  have hCsup_pos : 0 < C_sup := mul_pos hME_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, B t / W t
  let E_pos : ℝ → ℝ := fun s ↦ Real.exp (P s)
  let E_neg : ℝ → ℝ := fun s ↦ Real.exp (-P s)
  have hP_ac := ha_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_pos_ac := hP_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hE_neg_ac := hP_ac.comp_of_contDiffAt (φ := fun x ↦ Real.exp (-x))
    fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  have hE_pos_cont : ContinuousOn E_pos (Icc 0 L) := uIcc_of_le hL.le ▸ hE_pos_ac.continuousOn'
  have hf_mem : MemLp (fun t ↦ (rhs t : ℝ) / W t) 2 (volume.restrict (Ioo 0 L)) :=
    memLp_div_continuous hL hcW hWc hW_low (Lp.memLp rhs)
  have hf_int := intervalIntegrable_of_memLp_Ioo hL hf_mem
  have h_prod_int := hf_int.mul_continuousOn (uIcc_of_le hL.le ▸ hE_pos_cont)
  let Q : ℝ → ℝ := fun s ↦ dl₀ + ∫ t in (0 : ℝ)..s, (rhs t / W t) * E_pos t
  have hQ_ac :=
    ((LipschitzWith.const dl₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (h_prod_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  let dl_raw : ℝ → ℝ := fun s ↦ E_neg s * Q s
  let dl_fn : ℝ → ℝ := fun s ↦ dl_raw (projIcc 0 L hL.le s)
  have hdl_raw_ac : AbsolutelyContinuousOnInterval dl_raw 0 L := hE_neg_ac.mul hQ_ac
  have hdl_ac : AbsolutelyContinuousOnInterval dl_fn 0 L :=
    hdl_raw_ac.congr fun t ht ↦ by
      rw [uIcc_of_le hL.le] at ht
      change E_neg t * Q t = dl_fn t
      simp only [dl_fn, projIcc_of_mem hL.le ht, dl_raw]
  have hP_abs : ∀ t ∈ Icc 0 L, |P t| ≤ √L * (c_W⁻¹ * M_B) := fun t ht ↦ by
    have h1 := intervalIntegral.norm_integral_le_integral_norm ht.1 (f := fun s ↦ B s / W s)
      (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have hsub : uIcc 0 t ⊆ uIcc 0 L := by
      rw [uIcc_of_le hL.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have h2 : ∫ s in (0 : ℝ)..t, ‖B s / W s‖ ≤ ∫ s in (0 : ℝ)..L, |a_lp s| := by
      have ha_int_abs : IntervalIntegrable (fun s ↦ |a_lp s|) volume 0 L :=
        intervalIntegrable_of_memLp_Ioo hL (Lp.memLp a_lp).abs
      have h_ae : ∀ᵐ s ∂volume.restrict (uIcc 0 t), ‖B s / W s‖ = |a_lp s| := by
        have h_eq : (fun s ↦ B s / W s) =ᵐ[volume.restrict (Ioo 0 L)] a_lp := ha_mem.coeFn_toLp.symm
        have h_sub_vol : volume.restrict (uIcc 0 t) ≤ volume.restrict (Ioo 0 L) := by
          have : uIcc 0 t ⊆ Icc 0 L := by
            rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
          exact (Measure.restrict_mono this le_rfl).trans_eq
            (Measure.restrict_congr_set Ioo_ae_eq_Icc.symm)
        exact (h_eq.filter_mono
          (Measure.ae_mono' (Measure.absolutelyContinuous_of_le h_sub_vol))).mono fun s hs ↦ by
          dsimp only at hs; rw [hs, Real.norm_eq_abs]
      have h_eq_int := intervalIntegral.integral_congr_ae (by
        filter_upwards [ae_restrict_iff' measurableSet_uIcc |>.mp h_ae] with s hs hs_mem
        exact hs (uIoc_subset_uIcc hs_mem))
      rw [h_eq_int]
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ha_int_abs
    exact h1.trans (h2.trans ((intervalIntegral_abs_le_sqrt_mul_norm hL a_lp).trans
      (mul_le_mul_of_nonneg_left ha_norm_MB (Real.sqrt_nonneg _))))
  have hE_pos_le : ∀ t ∈ Icc 0 L, E_pos t ≤ M_E :=
    fun t ht ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hP_abs t ht))
  have hE_neg_le : ∀ t ∈ Icc 0 L, E_neg t ≤ M_E :=
    fun t ht ↦ Real.exp_le_exp.mpr ((neg_le_abs _).trans (hP_abs t ht))
  have hdl_sup : ∀ t ∈ Icc 0 L, |dl_fn t| ≤ C_sup * (|dl₀| + ‖rhs‖) := fun t ht ↦ by
    have hint_abs : |∫ s in (0 : ℝ)..t, (rhs s / W s) * E_pos s| ≤ M_E * c_W⁻¹ * √L * ‖rhs‖ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm ht.1
        (f := fun s ↦ (rhs s / W s) * E_pos s) (μ := volume)
      rw [Real.norm_eq_abs] at h1
      have hr_int := intervalIntegrable_of_memLp_Ioo hL (Lp.memLp rhs)
      have hsub : uIcc 0 t ⊆ uIcc 0 L := by
        rw [uIcc_of_le hL.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      have h2 := intervalIntegral.integral_mono_on ht.1 (h_prod_int.mono_set hsub).norm
        ((hr_int.mono_set hsub).abs.const_mul (M_E * c_W⁻¹)) fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
          have hs_Icc : s ∈ Icc 0 L := ⟨hs.1, hs.2.trans ht.2⟩
          calc |rhs s| / |W s| * E_pos s
              ≤ (|rhs s| / c_W) * M_E := mul_le_mul
                  (div_le_div_of_nonneg_left (abs_nonneg _) hcW (hW_low s hs_Icc))
                  (hE_pos_le s hs_Icc) (Real.exp_pos _).le (div_nonneg (abs_nonneg _) hcW.le)
            _ = (M_E * c_W⁻¹) * |rhs s| := by ring
      have h3 := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
        (hr_int.abs.const_mul (M_E * c_W⁻¹))
      rw [intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := L)] at h3
      exact h1.trans (h2.trans (h3.trans ((mul_le_mul_of_nonneg_left
        (intervalIntegral_abs_le_sqrt_mul_norm hL rhs) (by positivity)).trans_eq (by ring))))
    have hQ_t : |Q t| ≤ |dl₀| + M_E * c_W⁻¹ * √L * ‖rhs‖ := (abs_add_le _ _).trans (by linarith)
    have hQ_le : |Q t| ≤ max 1 (M_E * c_W⁻¹ * √L) * (|dl₀| + ‖rhs‖) := by
      have h1 : |dl₀| ≤ max 1 (M_E * c_W⁻¹ * √L) * |dl₀| :=
        le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
      have h2 : M_E * c_W⁻¹ * √L * ‖rhs‖ ≤ max 1 (M_E * c_W⁻¹ * √L) * ‖rhs‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      linarith
    have hdl_eq : dl_fn t = E_neg t * Q t := by
      simp only [dl_fn, projIcc_of_mem hL.le ht, dl_raw]
    rw [hdl_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hE_neg_le t ht) hQ_le (abs_nonneg _) hME_pos.le).trans_eq
      (by dsimp only [C_sup]; ring)
  have hdl_fn_cont : Continuous dl_fn :=
    (uIcc_of_le hL.le ▸ hdl_raw_ac.continuousOn').comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc 0 L hL.le t).property
  have hQ_ae : ∀ᵐ t, t ∈ uIcc 0 L → HasDerivAt Q ((rhs t / W t) * E_pos t) t :=
    h_prod_int.ae_hasDerivAt_integral.mono fun t ht ht_mem ↦ (ht ht_mem 0 left_mem_uIcc).const_add _
  have hdl_ae_der : ∀ᵐ t, t ∈ Ioo 0 L →
      HasDerivAt dl_fn ((W t)⁻¹ * (rhs t - B t * dl_fn t)) t := by
    filter_upwards [ha_int.ae_hasDerivAt_integral, hQ_ae] with t hP_t hQ_t ht
    have ht_Icc := Ioo_subset_Icc_self ht
    have hev : dl_raw =ᶠ[𝓝 t] dl_fn :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        simp only [dl_fn, projIcc_of_mem hL.le (Ioo_subset_Icc_self hs)]
    have hP_at : HasDerivAt P (B t / W t) t := hP_t (uIcc_of_le hL.le ▸ ht_Icc) 0 left_mem_uIcc
    refine (((hP_at.neg.exp.fun_mul (hQ_t (uIcc_of_le hL.le ▸ ht_Icc))).congr_of_eventuallyEq
      hev.symm)).congr_deriv ?_
    have hEprod : E_neg t * E_pos t = 1 := by
      dsimp only [E_neg, E_pos]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hdl_eq : dl_fn t = E_neg t * Q t := by
      simp only [dl_fn, projIcc_of_mem hL.le ht_Icc, dl_raw]
    rw [hdl_eq]; have hWt := hW_ne t ht_Icc
    calc Real.exp (-P t) * -(B t / W t) * Q t + E_neg t * ((rhs t / W t) * E_pos t)
        = -(B t / W t) * (E_neg t * Q t) + (E_neg t * E_pos t) * (rhs t / W t) := by
          dsimp only [E_neg]; ring
      _ = (W t)⁻¹ * (rhs t - B t * (E_neg t * Q t)) := by
          rw [hEprod, one_mul]; field_simp [hWt]; ring
  have hdl_deriv_ae : deriv dl_fn =ᵐ[volume.restrict (Ioo 0 L)]
      fun t ↦ (W t)⁻¹ * (rhs t - B t * dl_fn t) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hdl_ae_der.mono fun _ ht hm ↦ (ht hm).deriv
  let S : ℝ := C_sup * (|dl₀| + ‖rhs‖)
  have hS_nn : 0 ≤ S := mul_nonneg hCsup_pos.le (by positivity)
  have h_pt_bound : ∀ t ∈ Ioo 0 L, ‖(W t)⁻¹ * (rhs t - B t * dl_fn t)‖ ≤
      c_W⁻¹ * ‖(rhs : ℝ → ℝ) t‖ + (c_W⁻¹ * S) * ‖B t‖ := fun t ht ↦ by
    have ht_Icc := Ioo_subset_Icc_self ht
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    have hBdl : |B t * dl_fn t| ≤ S * |B t| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hdl_sup t ht_Icc) (abs_nonneg _)
    have htri : |rhs t - B t * dl_fn t| ≤ |rhs t| + S * |B t| :=
      (abs_sub _ _).trans (add_le_add le_rfl hBdl)
    exact (mul_le_mul (inv_anti₀ hcW (hW_low t ht_Icc)) htri (abs_nonneg _)
      (inv_nonneg.mpr hcW.le)).trans_eq (by ring)
  have hW_inv_cont : ContinuousOn (fun t ↦ (W t)⁻¹) (Ioo 0 L) :=
    (hWc.mono Ioo_subset_Icc_self).inv₀ fun t ht ↦ hW_ne t (Ioo_subset_Icc_self ht)
  have haes : AEStronglyMeasurable
      (fun t ↦ (W t)⁻¹ * (rhs t - B t * dl_fn t)) (volume.restrict (Ioo 0 L)) :=
    (hW_inv_cont.aestronglyMeasurable measurableSet_Ioo).mul
      ((Lp.memLp rhs).aestronglyMeasurable.sub
        (hB.aestronglyMeasurable.mul hdl_fn_cont.aestronglyMeasurable))
  have h_deriv_mem : MemLp (deriv dl_fn) 2 (volume.restrict (Ioo 0 L)) :=
    ((((Lp.memLp rhs).norm.const_mul c_W⁻¹).add
      (hB.norm.const_mul (c_W⁻¹ * S))).of_le_mul haes (c := 1) (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun t ht ↦ ?_
        have hnn_rhs : 0 ≤ c_W⁻¹ * ‖(rhs : ℝ → ℝ) t‖ + (c_W⁻¹ * S) * ‖B t‖ :=
          add_nonneg (mul_nonneg (inv_nonneg.mpr hcW.le) (norm_nonneg _))
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr hcW.le) hS_nn) (norm_nonneg _))
        rw [one_mul, Pi.add_apply, Real.norm_of_nonneg hnn_rhs]
        exact h_pt_bound t ht)).ae_eq hdl_deriv_ae.symm
  obtain ⟨dl, hdl_val, hdl_grad⟩ := hdl_ac.exists_w1p_value_gradient_ae_eq h_deriv_mem
  have hdl_rep : TauCeti.W1p.intervalRepresentativeL hL dl =
      ⟨fun t : Icc (0 : ℝ) L ↦ dl_fn t.val, hdl_fn_cont.comp continuous_subtype_val⟩ := by
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hL dl _).mpr ?_
    filter_upwards [hdl_val, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    have hproj : (projIcc 0 L hL.le t).val = t :=
      congrArg Subtype.val (projIcc_of_mem hL.le (Ioo_subset_Icc_self ht_mem))
    simpa only [ContinuousMap.coe_mk, hproj] using ht
  have hdl_0 : TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = dl₀ := by
    rw [hdl_rep]
    simp only [ContinuousMap.coe_mk, dl_fn, projIcc_of_mem hL.le (left_mem_Icc.mpr hL.le),
      dl_raw, P, Q, E_pos, E_neg, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
      one_mul, add_zero]
  have hdl_ode : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
      W t * TauCeti.W1p.gradient dl t +
        B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = rhs t := by
    filter_upwards [hdl_grad, hdl_deriv_ae, ae_restrict_mem measurableSet_Ioo] with
      t hgr hder ht_mem
    rw [hdl_rep]
    have hproj : (projIcc 0 L hL.le t).val = t :=
      congrArg Subtype.val (projIcc_of_mem hL.le (Ioo_subset_Icc_self ht_mem))
    simp only [ContinuousMap.coe_mk, hproj]; rw [hgr, hder]
    field_simp [hW_ne t (Ioo_subset_Icc_self ht_mem)]; ring
  have h_val_norm : ‖TauCeti.W1p.value dl‖ ≤ √L * S := by
    have hdl_fn_mem : MemLp dl_fn 2 (volume.restrict (Ioo 0 L)) :=
      MemLp.of_bound hdl_fn_cont.aestronglyMeasurable S (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; simpa only [dl_fn, projIcc_val] using
          hdl_sup (projIcc 0 L hL.le t).val (projIcc 0 L hL.le t).property)
    calc ‖TauCeti.W1p.value dl‖ ≤ ‖hdl_fn_mem.toLp dl_fn‖ := Lp.norm_le_norm_of_ae_le (by
          filter_upwards [hdl_val, hdl_fn_mem.coeFn_toLp] with t htv htl; rw [htv, htl])
      _ ≤ √L * S := by
          simpa only [sub_zero] using norm_toLp_le_sqrt_mul_bound hL hdl_fn_mem hS_nn fun t _ ↦ by
            simpa only [dl_fn, projIcc_val] using
              hdl_sup (projIcc 0 L hL.le t).val (projIcc 0 L hL.le t).property
  have h_grad_norm : ‖TauCeti.W1p.gradient dl‖ ≤ C_grad * (|dl₀| + ‖rhs‖) := by
    have h_dom := Lp.norm_le_add_of_ae_norm_le (f := TauCeti.W1p.gradient dl) (g := rhs)
      (h := B_lp) (a := c_W⁻¹) (b := c_W⁻¹ * S) (inv_nonneg.mpr hcW.le) (by positivity) (by
        filter_upwards [hdl_grad, hdl_deriv_ae, hB.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hgr hder hBt ht_mem
        dsimp only [B_lp]
        rw [hgr, hder, hBt]
        exact h_pt_bound t ht_mem)
    have h_rhs_le : c_W⁻¹ * ‖rhs‖ ≤ c_W⁻¹ * (|dl₀| + ‖rhs‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (inv_nonneg.mpr hcW.le)
    have h_grad_le : c_W⁻¹ * S * ‖B_lp‖ ≤ c_W⁻¹ * S * M_B :=
      mul_le_mul_of_nonneg_left hB_le (mul_nonneg (inv_nonneg.mpr hcW.le) hS_nn)
    calc ‖TauCeti.W1p.gradient dl‖ ≤ c_W⁻¹ * ‖rhs‖ + c_W⁻¹ * S * ‖B_lp‖ := h_dom
      _ ≤ c_W⁻¹ * (|dl₀| + ‖rhs‖) + c_W⁻¹ * S * M_B := add_le_add h_rhs_le h_grad_le
      _ = C_grad * (|dl₀| + ‖rhs‖) := by dsimp only [S, C_grad]; ring
  have hdl_norm : ‖dl‖ ≤ C * (|dl₀| + ‖rhs‖) := by
    have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq dl
    have hsum : ‖dl‖ ≤ ‖TauCeti.W1p.value dl‖ + ‖TauCeti.W1p.gradient dl‖ := by
      nlinarith [norm_nonneg dl, norm_nonneg (TauCeti.W1p.value dl),
        norm_nonneg (TauCeti.W1p.gradient dl)]
    have hnn : 0 ≤ |dl₀| + ‖rhs‖ := by positivity
    calc ‖dl‖ ≤ √L * (C_sup * (|dl₀| + ‖rhs‖)) + C_grad * (|dl₀| + ‖rhs‖) :=
          hsum.trans (add_le_add h_val_norm h_grad_norm)
      _ ≤ C * (|dl₀| + ‖rhs‖) := by dsimp only [C]; nlinarith
  refine ⟨dl, ⟨hdl_0, hdl_ode, hdl_norm⟩, fun dl' ⟨hdl'0, hdl'ode, _⟩ ↦ sub_eq_zero.mp ?_⟩
  refine wronskianWeakL2_unique hL hWc hW_ne hB ?_ ?_
  · rw [map_sub, ContinuousMap.coe_sub, Pi.sub_apply, hdl'0, hdl_0, sub_self]
  · filter_upwards [hdl'ode, hdl_ode,
      Lp.coeFn_sub (TauCeti.W1p.gradient dl') (TauCeti.W1p.gradient dl)] with t h1 h2 hgrad
    rw [map_sub, TauCeti.W1p.gradient_sub, hgrad]
    simp only [ContinuousMap.coe_sub, Pi.sub_apply]; linear_combination h1 - h2

/-- Weak `H¹(0, L) × L²(0, L)` existence, uniqueness, and `H¹` norm estimate for
`W(t) dl'(t) + B(t) dl(t) = rhs(t)` a.e. on `(0, L)` with `dl(0) = dl₀`. -/
theorem existsUnique_wronskianWeakL2 {L c_W : ℝ} (hL : 0 < L) (hcW : 0 < c_W)
    {W B : ℝ → ℝ} (hWc : ContinuousOn W (Icc 0 L)) (hW_low : ∀ t ∈ Icc 0 L, c_W ≤ |W t|)
    (hB : MemLp B 2 (volume.restrict (Ioo 0 L))) :
    ∃ C > 0, ∀ (dl₀ : ℝ) (rhs : IntervalL2 L),
      ∃! dl : IntervalH1 L,
        TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = dl₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 L),
          W t * TauCeti.W1p.gradient dl t +
            B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = rhs t) ∧
        ‖dl‖ ≤ C * (|dl₀| + ‖rhs‖) := by
  let M_B : ℝ := ‖hB.toLp B‖
  let M_E : ℝ := Real.exp (√L * (c_W⁻¹ * M_B))
  let C_sup : ℝ := M_E * max 1 (M_E * c_W⁻¹ * √L)
  have hCs : 0 ≤ C_sup := mul_nonneg (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
  have h1 : 0 ≤ √L * C_sup := mul_nonneg (Real.sqrt_nonneg L) hCs
  have h2 : 0 ≤ c_W⁻¹ * (1 + M_B * C_sup) :=
    mul_nonneg (inv_nonneg.mpr hcW.le) (add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) hCs))
  exact ⟨1 + √L * C_sup + c_W⁻¹ * (1 + M_B * C_sup), by linarith,
    existsUnique_wronskianWeakL2_of_bound (M_B := M_B) hL hcW (norm_nonneg _) hWc hW_low hB le_rfl⟩

/-! ### 2. Bounded Elimination Solver `wronskianSystemCLM` for `G(u₀, ℓ₀, γ̃₀)(dl, dγ̃) = r` -/

/-- Graph Wronskian determinant `α̃[ℓ₀, u₀](x) = u₀₁_x u₀₂ - u₀₂_x u₀₁` along `ℓ₀` (`eqn:W`). -/
def stripWronskianA {L l_lo l_hi s : ℝ} (hL : 0 < L)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (x : ℝ) : ℝ :=
  wronskianCoeffA
    (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁))
    (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂))
    (fun t ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le t)) x

theorem stripWronskianA_def {L l_lo l_hi s : ℝ} (hL : 0 < L)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (x : ℝ) :
    stripWronskianA hL u₀₁ u₀₂ ℓ₀ x =
      wronskianCoeffA
        (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁))
        (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂))
        (fun t ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le t)) x := by rfl

theorem continuous_stripWronskianA {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) :
    Continuous (stripWronskianA hL u₀₁ u₀₂ ℓ₀) := by
  have heq : stripWronskianA hL u₀₁ u₀₂ ℓ₀ = fun x ↦
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane *
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) -
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane *
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) := by
    ext x
    simp only [stripWronskianA, wronskianCoeffA_def, partialX_toProd_c2Ext_eq_fderiv hs,
      toProdFun_apply]
  rw [heq]
  have hpt := continuous_graph_pt2 hL ℓ₀
  exact (((c2Ext_fderiv_continuous hs _ u₀₁ e1Plane).comp hpt).mul
    ((FractionalSobolev.continuous_c2Ext _ u₀₂).comp hpt)).sub
    (((c2Ext_fderiv_continuous hs _ u₀₂ e1Plane).comp hpt).mul
      ((FractionalSobolev.continuous_c2Ext _ u₀₁).comp hpt))

private lemma c2Ext_ne_zero_or_of_stripWronskianA_ne {L l_lo l_hi s : ℝ} (hL : 0 < L)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₀₁ u₀₂ : StripSobolev L l_lo l_hi s} {ℓ₀ : IntervalH1 L} {x : ℝ}
    (hW : stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0) :
    FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) ≠ 0 ∨
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) ≠ 0 := by
  by_contra! hboth
  dsimp only [stripWronskianA] at hW
  rw [wronskianCoeffA_def, toProdFun_apply, toProdFun_apply, hboth.1, hboth.2] at hW
  simp only [mul_zero, sub_zero] at hW
  exact hW rfl

private def graphCoeffA {L l_lo l_hi s : ℝ} (hL : 0 < L)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) (x : ℝ) : ℝ :=
  partialYY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
      (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) -
    TauCeti.W1p.gradient ℓ₀ x *
      partialXY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
        (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) +
    gam₀ x *
      partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
        (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))

private lemma memLp_graph_uyy {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) :
    MemLp (fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) q e2Plane)
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e2Plane)
      2 (volume.restrict (Ioo 0 L)) :=
  ((c2Ext_fderiv2_continuous hs _ u₀ e2Plane e2Plane).comp
    (continuous_graph_pt2 hL ℓ₀)).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma memLp_graph_uxy_mul {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (w : IntervalL2 L) :
    MemLp (fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) q e2Plane)
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane * w x)
      2 (volume.restrict (Ioo 0 L)) :=
  memLp_cont_mul hL ((c2Ext_fderiv2_continuous hs _ u₀ e2Plane e1Plane).comp
    (continuous_graph_pt2 hL ℓ₀)) (Lp.memLp w)

private lemma memLp_graph_uy_mul {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (w : IntervalL2 L) :
    MemLp (fun x ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀)
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e2Plane * w x)
      2 (volume.restrict (Ioo 0 L)) :=
  memLp_cont_mul hL ((c2Ext_fderiv_continuous hs _ u₀ e2Plane).comp
    (continuous_graph_pt2 hL ℓ₀)) (Lp.memLp w)

private lemma memLp_graphCoeffA {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) :
    MemLp (graphCoeffA hL u₀ ℓ₀ gam₀) 2 (volume.restrict (Ioo 0 L)) := by
  refine (((memLp_graph_uyy hL hs u₀ ℓ₀).sub
    (memLp_graph_uxy_mul hL hs u₀ ℓ₀ (TauCeti.W1p.gradient ℓ₀))).add
    (memLp_graph_uy_mul hL hs u₀ ℓ₀ gam₀)).ae_eq (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, graphCoeffA, partialYY_toProd_c2Ext_eq_fderiv2 hs,
    partialXY_toProd_c2Ext_eq_fderiv2 hs, partialY_toProd_c2Ext_eq_fderiv hs]
  ring

private lemma norm_toLp_graphCoeffA_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) :
    ‖(memLp_graphCoeffA hL hs u₀ ℓ₀ gam₀).toLp _‖ ≤
      c2ExtSobolevConst hs * ‖u₀‖ * (√L + ‖TauCeti.W1p.gradient ℓ₀‖ + ‖gam₀‖) := by
  let p₀ : ℝ → Plane2 := fun x ↦
    pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
  let c0 := c2ExtSobolevConst hs * ‖u₀‖
  have hc0 : 0 ≤ c0 := mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg _)
  have h1 := memLp_graph_uyy hL hs u₀ ℓ₀
  have h2 := memLp_graph_uxy_mul hL hs u₀ ℓ₀ (TauCeti.W1p.gradient ℓ₀)
  have h3 := memLp_graph_uy_mul hL hs u₀ ℓ₀ gam₀
  have hb1 : ‖h1.toLp _‖ ≤ √L * c0 := by
    simpa only [sub_zero] using norm_toLp_le_sqrt_mul_bound hL h1 hc0 fun x _ ↦ by
      simpa only [norm_e2Plane, mul_one] using
        (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ (p₀ x) e2Plane e2Plane).2.2
  have hb2 : ‖h2.toLp _‖ ≤ c0 * ‖TauCeti.W1p.gradient ℓ₀‖ :=
    norm_toLp_mul_le (TauCeti.W1p.gradient ℓ₀) h2 hc0 fun x _ ↦ by
      simpa only [norm_e1Plane, norm_e2Plane, mul_one] using
        (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ (p₀ x) e2Plane e1Plane).2.2
  have hb3 : ‖h3.toLp _‖ ≤ c0 * ‖gam₀‖ :=
    norm_toLp_mul_le gam₀ h3 hc0 fun x _ ↦ by
      simpa only [norm_e2Plane, mul_one] using
        (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ (p₀ x) e2Plane e2Plane).2.1
  have heq : (memLp_graphCoeffA hL hs u₀ ℓ₀ gam₀).toLp _ = h1.toLp _ - h2.toLp _ + h3.toLp _ :=
    Lp.ext (by
      filter_upwards [(memLp_graphCoeffA hL hs u₀ ℓ₀ gam₀).coeFn_toLp,
        Lp.coeFn_add (h1.toLp _ - h2.toLp _) (h3.toLp _),
        Lp.coeFn_sub (h1.toLp _) (h2.toLp _),
        h1.coeFn_toLp, h2.coeFn_toLp, h3.coeFn_toLp] with x ha hb hc h1x h2x h3x
      rw [ha, hb, Pi.add_apply, hc, Pi.sub_apply, h1x, h2x, h3x]
      simp only [graphCoeffA, partialYY_toProd_c2Ext_eq_fderiv2 hs,
        partialXY_toProd_c2Ext_eq_fderiv2 hs, partialY_toProd_c2Ext_eq_fderiv hs]
      ring)
  rw [heq]
  calc ‖h1.toLp _ - h2.toLp _ + h3.toLp _‖
      ≤ (‖h1.toLp _‖ + ‖h2.toLp _‖) + ‖h3.toLp _‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (√L * c0 + c0 * ‖TauCeti.W1p.gradient ℓ₀‖) + c0 * ‖gam₀‖ :=
          add_le_add (add_le_add hb1 hb2) hb3
    _ = c2ExtSobolevConst hs * ‖u₀‖ * (√L + ‖TauCeti.W1p.gradient ℓ₀‖ + ‖gam₀‖) := by
          dsimp only [c0]; ring

private lemma wronskianSystem_zero_unique {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    (dl : IntervalH1 L) (dgam : IntervalL2 L)
    (hdl0 : TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = 0)
    (h1 : shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁ (WithLp.toLp 2 (dl, dgam)) = 0)
    (h2 : shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂ (WithLp.toLp 2 (dl, dgam)) = 0) :
    dl = 0 ∧ dgam = 0 := by
  let U₁ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
  let U₂ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
  let p₀ : ℝ → Plane2 := fun x ↦
    pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
  let W := stripWronskianA hL u₀₁ u₀₂ ℓ₀
  let B := fun x ↦ U₁ (p₀ x) * graphCoeffA hL u₀₂ ℓ₀ gam₀₂ x -
    U₂ (p₀ x) * graphCoeffA hL u₀₁ ℓ₀ gam₀₁ x
  have hB : MemLp B 2 (volume.restrict (Ioo 0 L)) :=
    (memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₁).comp
        (continuous_graph_pt2 hL ℓ₀)) (memLp_graphCoeffA hL hs u₀₂ ℓ₀ gam₀₂)).sub
      (memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₂).comp
        (continuous_graph_pt2 hL ℓ₀)) (memLp_graphCoeffA hL hs u₀₁ ℓ₀ gam₀₁))
  have hdl_eq0 : dl = 0 := by
    refine wronskianWeakL2_unique hL (continuous_stripWronskianA hL hs u₀₁ u₀₂ ℓ₀).continuousOn
      hW_ne hB hdl0 ?_
    have hG₁ : (shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁ (WithLp.toLp 2 (dl, dgam)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 L)] 0 := by rw [h1]; exact Lp.coeFn_zero ℝ 2 _
    have hG₂ : (shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂ (WithLp.toLp 2 (dl, dgam)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 L)] 0 := by rw [h2]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [shapeImpedanceLinCLM_ae_eq_gradient hL hs u₀₁ ℓ₀ gam₀₁ dl dgam,
      shapeImpedanceLinCLM_ae_eq_gradient hL hs u₀₂ ℓ₀ gam₀₂ dl dgam, hG₁, hG₂] with
      x ha₁ ha₂ hz₁ hz₂
    have he₁ : -(graphCoeffA hL u₀₁ ℓ₀ gam₀₁ x) *
        TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) +
        TauCeti.W1p.gradient dl x * partialX (toProdFun U₁)
          (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) -
        dgam x * U₁ (p₀ x) = 0 := ha₁.symm.trans hz₁
    have he₂ : -(graphCoeffA hL u₀₂ ℓ₀ gam₀₂ x) *
        TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) +
        TauCeti.W1p.gradient dl x * partialX (toProdFun U₂)
          (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) -
        dgam x * U₂ (p₀ x) = 0 := ha₂.symm.trans hz₂
    change W x * TauCeti.W1p.gradient dl x +
      B x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) = 0
    dsimp only [W, stripWronskianA, B, U₁, U₂, p₀] at he₁ he₂ ⊢
    rw [wronskianCoeffA_def, toProdFun_apply, toProdFun_apply,
      partialX_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs]
    rw [partialX_toProd_c2Ext_eq_fderiv hs] at he₁ he₂
    linear_combination
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) * he₁ -
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) * he₂
  refine ⟨hdl_eq0, ?_⟩
  rw [hdl_eq0] at h1 h2
  have hG₁ : (shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁ (WithLp.toLp 2 (0, dgam)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 L)] 0 := by rw [h1]; exact Lp.coeFn_zero ℝ 2 _
  have hG₂ : (shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂ (WithLp.toLp 2 (0, dgam)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 L)] 0 := by rw [h2]; exact Lp.coeFn_zero ℝ 2 _
  refine Lp.ext ?_
  have hzg : TauCeti.W1p.gradient (0 : IntervalH1 L) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  filter_upwards [shapeImpedanceLinCLM_ae_eq_gradient hL hs u₀₁ ℓ₀ gam₀₁ 0 dgam,
    shapeImpedanceLinCLM_ae_eq_gradient hL hs u₀₂ ℓ₀ gam₀₂ 0 dgam, hG₁, hG₂,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)),
    ae_restrict_mem measurableSet_Ioo] with x ha₁ ha₂ hz₁ hz₂ hz0 hx
  have hzero_g : TauCeti.W1p.gradient (0 : IntervalH1 L) x = 0 := by
    rw [hzg]; exact hz0
  have he₁ : -(dgam x * U₁ (p₀ x)) = 0 := by
    have := ha₁.symm.trans hz₁
    simpa only [map_zero, ContinuousMap.coe_zero, Pi.zero_apply, mul_zero, hzero_g, zero_mul,
      neg_zero, add_zero, zero_sub] using this
  have he₂ : -(dgam x * U₂ (p₀ x)) = 0 := by
    have := ha₂.symm.trans hz₂
    simpa only [map_zero, ContinuousMap.coe_zero, Pi.zero_apply, mul_zero, hzero_g, zero_mul,
      neg_zero, add_zero, zero_sub] using this
  rcases c2Ext_ne_zero_or_of_stripWronskianA_ne hL (hW_ne x (Ioo_subset_Icc_self hx)) with
    hne₁ | hne₂
  · rw [hz0, Pi.zero_apply]; exact (mul_eq_zero.mp (neg_eq_zero.mp he₁)).resolve_right hne₁
  · rw [hz0, Pi.zero_apply]; exact (mul_eq_zero.mp (neg_eq_zero.mp he₂)).resolve_right hne₂

private lemma norm_toLp_bd_mul_le {L : ℝ} {c S : ℝ → ℝ}
    (hcs : MemLp (fun x ↦ c x * S x) 2 (volume.restrict (Ioo 0 L)))
    (hS : MemLp S 2 (volume.restrict (Ioo 0 L))) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ x ∈ Ioo 0 L, |c x| ≤ M) :
    ‖hcs.toLp (fun x ↦ c x * S x)‖ ≤ M * ‖hS.toLp S‖ := by
  have h1 := Lp.norm_le_add_of_ae_norm_le (f := hcs.toLp _) (g := hS.toLp S)
    (h := (0 : IntervalL2 L)) hM zero_le_one (by
      filter_upwards [hcs.coeFn_toLp, hS.coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)), ae_restrict_mem measurableSet_Ioo] with
        x hx hxs hz hxm
      rw [hx, hxs, hz, Pi.zero_apply, norm_zero, mul_zero, add_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hle x hxm) (abs_nonneg _))
  simpa only [norm_zero, mul_zero, add_zero] using h1

private lemma norm_toLp_pair_le_add {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simp [WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ^ 2 = y ^ 2 + z ^ 2 → x ≤ y + z :=
    fun x y z hx hy hz h ↦ by nlinarith
  exact h1 _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hsq

private lemma wronskianSystem_rhs_norm {L l_lo l_hi s : ℝ} (hL : 0 < L)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) {M_U : ℝ} (hMU : 0 ≤ M_U)
    (hU₁ : ∀ x, |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)))| ≤ M_U)
    (hU₂ : ∀ x, |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)))| ≤ M_U)
    (r₁ r₂ : IntervalL2 L)
    (hrhs_mem : MemLp (fun x ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) * r₁ x -
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) * r₂ x) 2
      (volume.restrict (Ioo 0 L))) :
    ‖hrhs_mem.toLp _‖ ≤ M_U * ‖r₁‖ + M_U * ‖r₂‖ := by
  let U₁ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
  let U₂ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
  let p₀ : ℝ → Plane2 := fun x ↦
    pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
  have hpt := continuous_graph_pt2 hL ℓ₀
  have hm₁ := memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₂).comp hpt)
    (Lp.memLp r₁)
  have hm₂ := memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₁).comp hpt)
    (Lp.memLp r₂)
  have h1 : ‖hm₁.toLp _‖ ≤ M_U * ‖r₁‖ := norm_toLp_mul_le r₁ hm₁ hMU fun x _ ↦ hU₂ x
  have h2 : ‖hm₂.toLp _‖ ≤ M_U * ‖r₂‖ := norm_toLp_mul_le r₂ hm₂ hMU fun x _ ↦ hU₁ x
  have heq : hrhs_mem.toLp _ = hm₁.toLp _ - hm₂.toLp _ := Lp.ext (by
    filter_upwards [hrhs_mem.coeFn_toLp, Lp.coeFn_sub (hm₁.toLp _) (hm₂.toLp _),
      hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x ha hb hc hd
    rw [ha, hb, Pi.sub_apply, hc, hd]; dsimp only [Function.comp_def, U₁, U₂, p₀])
  exact heq ▸ (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma wronskianSystem_S_norm {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dl : IntervalH1 L) (rj : IntervalL2 L)
    (hAj : MemLp (graphCoeffA hL u₀ ℓ₀ gam₀) 2 (volume.restrict (Ioo 0 L)))
    {M_U : ℝ} (hMU : 0 ≤ M_U)
    (hux : ∀ x, |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀)
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane| ≤ M_U)
    (hSj : MemLp (fun x ↦
      -(TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) *
          graphCoeffA hL u₀ ℓ₀ gam₀ x) +
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane *
          TauCeti.W1p.gradient dl x - rj x) 2 (volume.restrict (Ioo 0 L))) :
    ‖hSj.toLp _‖ ≤ TauCeti.sobolevIntervalConst L * ‖dl‖ * ‖hAj.toLp _‖ +
      M_U * ‖dl‖ + ‖rj‖ := by
  let p₀ : ℝ → Plane2 := fun x ↦
    pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
  have hpt := continuous_graph_pt2 hL ℓ₀
  have hdl_rep_cont : Continuous
      (fun x ↦ TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)) :=
    (TauCeti.W1p.intervalRepresentativeL hL dl).continuous.comp continuous_projIcc
  have hdl_rep_bd : ∀ x, |TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)| ≤
      TauCeti.sobolevIntervalConst L * ‖dl‖ := fun x ↦ by
    simpa only [sub_zero] using
      TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hL dl (projIcc 0 L hL.le x)
  have hm₁ := memLp_cont_mul hL hdl_rep_cont hAj
  have hm₂ := memLp_cont_mul hL ((c2Ext_fderiv_continuous hs _ u₀ e1Plane).comp hpt)
    (Lp.memLp (TauCeti.W1p.gradient dl))
  have h1 : ‖hm₁.toLp _‖ ≤ TauCeti.sobolevIntervalConst L * ‖dl‖ * ‖hAj.toLp _‖ :=
    norm_toLp_bd_mul_le hm₁ hAj
      (mul_nonneg (TauCeti.sobolevIntervalConst_pos hL).le (norm_nonneg _))
      fun x _ ↦ hdl_rep_bd x
  have hgrad_le : ‖TauCeti.W1p.gradient dl‖ ≤ ‖dl‖ := by
    have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq dl
    nlinarith [norm_nonneg dl, norm_nonneg (TauCeti.W1p.value dl),
      norm_nonneg (TauCeti.W1p.gradient dl)]
  have h2 : ‖hm₂.toLp _‖ ≤ M_U * ‖dl‖ :=
    (norm_toLp_mul_le (TauCeti.W1p.gradient dl) hm₂ hMU fun x _ ↦ hux x).trans
      (mul_le_mul_of_nonneg_left hgrad_le hMU)
  have heq : hSj.toLp _ = -(hm₁.toLp _) + hm₂.toLp _ - rj := Lp.ext (by
    filter_upwards [hSj.coeFn_toLp, Lp.coeFn_sub (-(hm₁.toLp _) + hm₂.toLp _) rj,
      Lp.coeFn_add (-(hm₁.toLp _)) (hm₂.toLp _), Lp.coeFn_neg (hm₁.toLp _),
      hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x ha hb hc hd he hf
    rw [ha, hb, Pi.sub_apply, hc, Pi.add_apply, hd, Pi.neg_apply, he, hf]
    dsimp only [Function.comp_def, p₀])
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add h1 h2)) le_rfl)

/-- Explicit uniform operator norm bound constant for `wronskianSystemCLM` in terms of
`(L, c_W, c_D, M_U, M_A)`. -/
def wronskianSystemUnifConst (L c_W c_D M_U M_A : ℝ) : ℝ :=
  let B_max := 2 * M_U * M_A
  let M_E := Real.exp (√L * (c_W⁻¹ * B_max))
  let C_sup := M_E * max 1 (M_E * c_W⁻¹ * √L)
  let C_grad := c_W⁻¹ * (1 + B_max * C_sup)
  let C_ode := 1 + √L * C_sup + C_grad
  let C_dl := C_ode * (2 * M_U)
  let C_S := TauCeti.sobolevIntervalConst L * C_dl * (2 * M_A) + M_U * C_dl + 1
  let C_gam := 2 * (M_U / c_D) * C_S
  C_dl + C_gam

/-- Positivity of `wronskianSystemUnifConst` for positive `(L, c_W, c_D, M_U)` and `0 ≤ M_A`. -/
theorem wronskianSystemUnifConst_pos {L c_W c_D M_U M_A : ℝ} (hL : 0 < L) (hcW : 0 < c_W)
    (hcD : 0 < c_D) (hMU : 0 < M_U) (hMA : 0 ≤ M_A) :
    0 < wronskianSystemUnifConst L c_W c_D M_U M_A := by
  let B_max := 2 * M_U * M_A
  let M_E := Real.exp (√L * (c_W⁻¹ * B_max))
  let C_sup := M_E * max 1 (M_E * c_W⁻¹ * √L)
  let C_grad := c_W⁻¹ * (1 + B_max * C_sup)
  let C_ode := 1 + √L * C_sup + C_grad
  let C_dl := C_ode * (2 * M_U)
  let C_S := TauCeti.sobolevIntervalConst L * C_dl * (2 * M_A) + M_U * C_dl + 1
  change 0 < C_dl + 2 * (M_U / c_D) * C_S
  have hCsup : 0 < C_sup := mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hCode : 0 < C_ode := by
    have h1 : 0 ≤ √L * C_sup := mul_nonneg (Real.sqrt_nonneg L) hCsup.le
    have h2 : 0 ≤ C_grad := mul_nonneg (inv_nonneg.mpr hcW.le)
      (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hMU.le) hMA) hCsup.le)).le
    dsimp only [C_ode]; linarith
  have hCdl : 0 < C_dl := mul_pos hCode (mul_pos two_pos hMU)
  have hCS : 0 < C_S := by
    have h1 : 0 ≤ TauCeti.sobolevIntervalConst L * C_dl * (2 * M_A) :=
      mul_nonneg (mul_nonneg (TauCeti.sobolevIntervalConst_pos hL).le hCdl.le)
        (mul_nonneg two_pos.le hMA)
    have h2 : 0 ≤ M_U * C_dl := mul_nonneg hMU.le hCdl.le
    dsimp only [C_S]; linarith
  exact add_pos hCdl (mul_pos (mul_pos two_pos (div_pos hMU hcD)) hCS)

private lemma c2Ext_graph_bounds_of_sum {L l_lo l_hi s M_U : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L)
    (hU_bd : c2ExtSobolevConst hs * (‖u₀₁‖ + ‖u₀₂‖) ≤ M_U) :
    let p₀ : ℝ → Plane2 := fun x ↦
      pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
    (∀ x, |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁ (p₀ x)| ≤ M_U) ∧
    (∀ x, |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂ (p₀ x)| ≤ M_U) ∧
    (∀ x, |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁)
      (p₀ x) e1Plane| ≤ M_U) ∧
    (∀ x, |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂)
      (p₀ x) e1Plane| ≤ M_U) := by
  intro p₀
  have hC := (c2ExtSobolevConst_pos hs).le
  have h1 : c2ExtSobolevConst hs * ‖u₀₁‖ ≤ M_U :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg u₀₂)) hC).trans hU_bd
  have h2 : c2ExtSobolevConst hs * ‖u₀₂‖ ≤ M_U :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg u₀₁)) hC).trans hU_bd
  refine ⟨
    fun x ↦ (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀₁ (p₀ x) e1Plane e1Plane).1.trans h1,
    fun x ↦ (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀₂ (p₀ x) e1Plane e1Plane).1.trans h2,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀₁ (p₀ x) e1Plane e1Plane).2.1
    rw [norm_e1Plane, mul_one] at hb; exact hb.trans h1
  · have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀₂ (p₀ x) e1Plane e1Plane).2.1
    rw [norm_e1Plane, mul_one] at hb; exact hb.trans h2

private lemma wronskianSystem_exists_of_bounds {L l_lo l_hi s c_W c_D M_U M_A : ℝ}
    (hL : 0 < L) (hs : 3 < s) (hcW : 0 < c_W) (hcD : 0 < c_D)
    (hMU : 0 < M_U) (hMA : 0 ≤ M_A)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_low : ∀ x ∈ Icc 0 L, c_W ≤ |stripWronskianA hL u₀₁ u₀₂ ℓ₀ x|)
    (hD_low : ∀ x ∈ Icc 0 L,
      c_D ≤ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) ^ 2 +
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) ^ 2)
    (hU₁_bd : ∀ x, |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)))| ≤ M_U)
    (hU₂_bd : ∀ x, |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)))| ≤ M_U)
    (hUx₁_bd : ∀ x, |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁)
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane| ≤ M_U)
    (hUx₂_bd : ∀ x, |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂)
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane| ≤ M_U)
    (hA₁_bd : ‖(memLp_graphCoeffA hL hs u₀₁ ℓ₀ gam₀₁).toLp _‖ ≤ M_A)
    (hA₂_bd : ‖(memLp_graphCoeffA hL hs u₀₂ ℓ₀ gam₀₂).toLp _‖ ≤ M_A) :
    ∀ r : WithLp 2 (IntervalL2 L × IntervalL2 L),
      ∃ (dl : IntervalH1 L) (dgam : IntervalL2 L),
        TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = 0 ∧
        shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁ (WithLp.toLp 2 (dl, dgam)) = r.fst ∧
        shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂ (WithLp.toLp 2 (dl, dgam)) = r.snd ∧
        ‖WithLp.toLp 2 (dl, dgam)‖ ≤ wronskianSystemUnifConst L c_W c_D M_U M_A * ‖r‖ := by
  let U₁ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
  let U₂ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
  let p₀ : ℝ → Plane2 := fun x ↦
    pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
  let W := stripWronskianA hL u₀₁ u₀₂ ℓ₀
  have hWc := continuous_stripWronskianA hL hs u₀₁ u₀₂ ℓ₀
  let D : ℝ → ℝ := fun x ↦ U₁ (p₀ x) ^ 2 + U₂ (p₀ x) ^ 2
  have hpt := continuous_graph_pt2 hL ℓ₀
  have hDc : Continuous D :=
    (((FractionalSobolev.continuous_c2Ext _ u₀₁).comp hpt).pow 2).add
      (((FractionalSobolev.continuous_c2Ext _ u₀₂).comp hpt).pow 2)
  have hD_pos : ∀ x ∈ Icc 0 L, 0 < D x := fun x hx ↦ hcD.trans_le (hD_low x hx)
  have hA₁ := memLp_graphCoeffA hL hs u₀₁ ℓ₀ gam₀₁
  have hA₂ := memLp_graphCoeffA hL hs u₀₂ ℓ₀ gam₀₂
  let B : ℝ → ℝ := fun x ↦ U₁ (p₀ x) * graphCoeffA hL u₀₂ ℓ₀ gam₀₂ x -
    U₂ (p₀ x) * graphCoeffA hL u₀₁ ℓ₀ gam₀₁ x
  have hmB₁ := memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₁).comp hpt) hA₂
  have hmB₂ := memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₂).comp hpt) hA₁
  have hB : MemLp B 2 (volume.restrict (Ioo 0 L)) := hmB₁.sub hmB₂
  let B_max : ℝ := 2 * M_U * M_A
  have hBmax_nn : 0 ≤ B_max := mul_nonneg (mul_nonneg two_pos.le hMU.le) hMA
  have hB_le : ‖hB.toLp B‖ ≤ B_max := by
    have hmB₁_bd : ‖hmB₁.toLp _‖ ≤ M_U * M_A :=
      (norm_toLp_bd_mul_le hmB₁ hA₂ hMU.le fun x _ ↦ hU₁_bd x).trans
        (mul_le_mul_of_nonneg_left hA₂_bd hMU.le)
    have hmB₂_bd : ‖hmB₂.toLp _‖ ≤ M_U * M_A :=
      (norm_toLp_bd_mul_le hmB₂ hA₁ hMU.le fun x _ ↦ hU₂_bd x).trans
        (mul_le_mul_of_nonneg_left hA₁_bd hMU.le)
    have hB_eq : hB.toLp B = hmB₁.toLp _ - hmB₂.toLp _ := Lp.ext (by
      filter_upwards [hB.coeFn_toLp, Lp.coeFn_sub (hmB₁.toLp _) (hmB₂.toLp _),
        hmB₁.coeFn_toLp, hmB₂.coeFn_toLp] with x ha hb hc hd
      rw [ha, hb, Pi.sub_apply, hc, hd]; dsimp only [Function.comp_def, B, U₁, U₂, p₀])
    rw [hB_eq]
    exact (norm_sub_le _ _).trans
      ((add_le_add hmB₁_bd hmB₂_bd).trans_eq (by dsimp only [B_max]; ring))
  let M_E : ℝ := Real.exp (√L * (c_W⁻¹ * B_max))
  let C_sup : ℝ := M_E * max 1 (M_E * c_W⁻¹ * √L)
  let C_grad : ℝ := c_W⁻¹ * (1 + B_max * C_sup)
  let C_ode : ℝ := 1 + √L * C_sup + C_grad
  let C_dl : ℝ := C_ode * (2 * M_U)
  let C_S : ℝ := TauCeti.sobolevIntervalConst L * C_dl * (2 * M_A) + M_U * C_dl + 1
  let C_gam : ℝ := 2 * (M_U / c_D) * C_S
  have hME_pos : 0 < M_E := Real.exp_pos _
  have hCsup_pos : 0 < C_sup := mul_pos hME_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hC_ode : 0 < C_ode := by
    have h1 : 0 ≤ √L * C_sup := mul_nonneg (Real.sqrt_nonneg L) hCsup_pos.le
    have h2 : 0 ≤ C_grad :=
      mul_nonneg (inv_nonneg.mpr hcW.le) (add_nonneg zero_le_one (mul_nonneg hBmax_nn hCsup_pos.le))
    dsimp only [C_ode]; linarith
  have hCdl_pos : 0 < C_dl := mul_pos hC_ode (mul_pos two_pos hMU)
  have hex_ode := existsUnique_wronskianWeakL2_of_bound (M_B := B_max) hL hcW hBmax_nn
    hWc.continuousOn hW_low hB hB_le
  intro r
  let r₁ := r.fst
  let r₂ := r.snd
  obtain ⟨hr₁_le, hr₂_le⟩ : ‖r₁‖ ≤ ‖r‖ ∧ ‖r₂‖ ≤ ‖r‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 r
    constructor <;> nlinarith [norm_nonneg r, norm_nonneg r₁, norm_nonneg r₂]
  have hrhs_mem : MemLp (fun x ↦ U₂ (p₀ x) * r₁ x - U₁ (p₀ x) * r₂ x) 2
      (volume.restrict (Ioo 0 L)) :=
    (memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₂).comp hpt) (Lp.memLp r₁)).sub
      (memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₁).comp hpt) (Lp.memLp r₂))
  let rhs_lp : IntervalL2 L := hrhs_mem.toLp _
  have hrhs_norm : ‖rhs_lp‖ ≤ 2 * M_U * ‖r‖ :=
    (wronskianSystem_rhs_norm hL u₀₁ u₀₂ ℓ₀ hMU.le hU₁_bd hU₂_bd r₁ r₂ hrhs_mem).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hr₁_le hMU.le)
        (mul_le_mul_of_nonneg_left hr₂_le hMU.le)).trans_eq (by ring))
  obtain ⟨dl, ⟨hdl0, hdl_ode, hdl_norm_raw⟩, _⟩ := hex_ode 0 rhs_lp
  have hdl_norm : ‖dl‖ ≤ C_dl * ‖r‖ := by
    rw [abs_zero, zero_add] at hdl_norm_raw
    change ‖dl‖ ≤ C_ode * ‖rhs_lp‖ at hdl_norm_raw
    exact hdl_norm_raw.trans (by
      simpa only [C_dl, mul_assoc] using mul_le_mul_of_nonneg_left hrhs_norm hC_ode.le)
  let dl_rep : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)
  have hdl_rep_cont : Continuous dl_rep :=
    (TauCeti.W1p.intervalRepresentativeL hL dl).continuous.comp continuous_projIcc
  let S₁ : ℝ → ℝ := fun x ↦ -(dl_rep x * graphCoeffA hL u₀₁ ℓ₀ gam₀₁ x) +
    fderiv ℝ U₁ (p₀ x) e1Plane * TauCeti.W1p.gradient dl x - r₁ x
  let S₂ : ℝ → ℝ := fun x ↦ -(dl_rep x * graphCoeffA hL u₀₂ ℓ₀ gam₀₂ x) +
    fderiv ℝ U₂ (p₀ x) e1Plane * TauCeti.W1p.gradient dl x - r₂ x
  have hS₁ : MemLp S₁ 2 (volume.restrict (Ioo 0 L)) :=
    ((memLp_cont_mul hL hdl_rep_cont hA₁).neg.add
      (memLp_cont_mul hL ((c2Ext_fderiv_continuous hs _ u₀₁ e1Plane).comp hpt)
        (Lp.memLp (TauCeti.W1p.gradient dl)))).sub (Lp.memLp r₁)
  have hS₂ : MemLp S₂ 2 (volume.restrict (Ioo 0 L)) :=
    ((memLp_cont_mul hL hdl_rep_cont hA₂).neg.add
      (memLp_cont_mul hL ((c2Ext_fderiv_continuous hs _ u₀₂ e1Plane).comp hpt)
        (Lp.memLp (TauCeti.W1p.gradient dl)))).sub (Lp.memLp r₂)
  have h_sic_nn : 0 ≤ TauCeti.sobolevIntervalConst L := (TauCeti.sobolevIntervalConst_pos hL).le
  have hS_bd : ∀ {u₀ : StripSobolev L l_lo l_hi s} {gam₀ rj : IntervalL2 L}
      (hAj : MemLp (graphCoeffA hL u₀ ℓ₀ gam₀) 2 (volume.restrict (Ioo 0 L)))
      (hAj_bd : ‖hAj.toLp _‖ ≤ M_A) (hrj_le : ‖rj‖ ≤ ‖r‖)
      (hux : ∀ x, |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀)
        (p₀ x) e1Plane| ≤ M_U)
      (hSj : MemLp (fun x ↦ -(dl_rep x * graphCoeffA hL u₀ ℓ₀ gam₀ x) +
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (p₀ x) e1Plane *
          TauCeti.W1p.gradient dl x - rj x) 2 (volume.restrict (Ioo 0 L))),
      ‖hSj.toLp _‖ ≤ C_S * ‖r‖ := fun {u₀ gam₀ rj} hAj hAj_bd hrj_le hux hSj ↦ by
    have h0 := wronskianSystem_S_norm hL hs u₀ ℓ₀ gam₀ dl rj hAj hMU.le hux hSj
    have h_t1 : TauCeti.sobolevIntervalConst L * ‖dl‖ * ‖hAj.toLp _‖ ≤
        TauCeti.sobolevIntervalConst L * (C_dl * ‖r‖) * (2 * M_A) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdl_norm h_sic_nn) (hAj_bd.trans (by linarith))
        (norm_nonneg _) (mul_nonneg h_sic_nn (mul_nonneg hCdl_pos.le (norm_nonneg r)))
    have h_t2 : M_U * ‖dl‖ ≤ M_U * (C_dl * ‖r‖) := mul_le_mul_of_nonneg_left hdl_norm hMU.le
    have h_eq : C_S * ‖r‖ = TauCeti.sobolevIntervalConst L * (C_dl * ‖r‖) * (2 * M_A) +
        M_U * (C_dl * ‖r‖) + ‖r‖ := by dsimp only [C_S]; ring
    linarith
  have hS₁_norm : ‖hS₁.toLp S₁‖ ≤ C_S * ‖r‖ := hS_bd hA₁ hA₁_bd hr₁_le hUx₁_bd hS₁
  have hS₂_norm : ‖hS₂.toLp S₂‖ ≤ C_S * ‖r‖ := hS_bd hA₂ hA₂_bd hr₂_le hUx₂_bd hS₂
  have hD_low_abs : ∀ t ∈ Icc 0 L, c_D ≤ |D t| := fun t ht ↦ (hD_low t ht).trans (le_abs_self _)
  have hcU₁ : MemLp (fun x ↦ (U₁ (p₀ x) / D x) * S₁ x) 2 (volume.restrict (Ioo 0 L)) :=
    memLp_div_continuous hL hcD hDc.continuousOn hD_low_abs
      (memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₁).comp hpt) hS₁)
      |>.ae_eq (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_def, U₁, p₀]; ring)
  have hcU₂ : MemLp (fun x ↦ (U₂ (p₀ x) / D x) * S₂ x) 2 (volume.restrict (Ioo 0 L)) :=
    memLp_div_continuous hL hcD hDc.continuousOn hD_low_abs
      (memLp_cont_mul hL ((FractionalSobolev.continuous_c2Ext _ u₀₂).comp hpt) hS₂)
      |>.ae_eq (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_def, U₂, p₀]; ring)
  let dgam : IntervalL2 L := (hcU₁.add hcU₂).toLp _
  have hdgam_ae : (dgam : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ (U₁ (p₀ x) / D x) * S₁ x + (U₂ (p₀ x) / D x) * S₂ x :=
    (hcU₁.add hcU₂).coeFn_toLp
  have h_rhs_ae : (rhs_lp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ U₂ (p₀ x) * r₁ x - U₁ (p₀ x) * r₂ x := hrhs_mem.coeFn_toLp
  have hW_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), U₂ (p₀ x) * S₁ x - U₁ (p₀ x) * S₂ x = 0 := by
    filter_upwards [hdl_ode, h_rhs_ae] with x hode hrhs
    have hode' : W x * TauCeti.W1p.gradient dl x + B x * dl_rep x =
        U₂ (p₀ x) * r₁ x - U₁ (p₀ x) * r₂ x := hode.trans hrhs
    dsimp only [W, stripWronskianA, B, S₁, S₂, U₁, U₂, p₀, dl_rep] at hode' ⊢
    rw [wronskianCoeffA_def, toProdFun_apply, toProdFun_apply,
      partialX_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs] at hode'
    linear_combination hode'
  have hdg1 : ‖hcU₁.toLp _‖ ≤ (M_U / c_D) * ‖hS₁.toLp S₁‖ :=
    norm_toLp_bd_mul_le hcU₁ hS₁ (div_nonneg hMU.le hcD.le) fun x hx ↦ by
      rw [abs_div, abs_of_pos (hD_pos x (Ioo_subset_Icc_self hx))]
      exact div_le_div₀ hMU.le (hU₁_bd x) hcD (hD_low x (Ioo_subset_Icc_self hx))
  have hdg2 : ‖hcU₂.toLp _‖ ≤ (M_U / c_D) * ‖hS₂.toLp S₂‖ :=
    norm_toLp_bd_mul_le hcU₂ hS₂ (div_nonneg hMU.le hcD.le) fun x hx ↦ by
      rw [abs_div, abs_of_pos (hD_pos x (Ioo_subset_Icc_self hx))]
      exact div_le_div₀ hMU.le (hU₂_bd x) hcD (hD_low x (Ioo_subset_Icc_self hx))
  have h_dgam_eq : dgam = hcU₁.toLp _ + hcU₂.toLp _ := Lp.ext (by
    filter_upwards [(hcU₁.add hcU₂).coeFn_toLp, Lp.coeFn_add (hcU₁.toLp _) (hcU₂.toLp _),
      hcU₁.coeFn_toLp, hcU₂.coeFn_toLp] with x ha hb hc hd
    rw [ha, hb]; dsimp only [Pi.add_apply]; rw [hc, hd])
  have h_dgam_norm : ‖dgam‖ ≤ C_gam * ‖r‖ := by
    rw [h_dgam_eq]
    calc ‖hcU₁.toLp _ + hcU₂.toLp _‖ ≤ ‖hcU₁.toLp _‖ + ‖hcU₂.toLp _‖ := norm_add_le _ _
      _ ≤ (M_U / c_D) * (C_S * ‖r‖) + (M_U / c_D) * (C_S * ‖r‖) :=
          add_le_add
            (hdg1.trans (mul_le_mul_of_nonneg_left hS₁_norm (div_nonneg hMU.le hcD.le)))
            (hdg2.trans (mul_le_mul_of_nonneg_left hS₂_norm (div_nonneg hMU.le hcD.le)))
      _ = C_gam * ‖r‖ := by dsimp only [C_gam]; ring
  have h_pair_norm : ‖WithLp.toLp 2 (dl, dgam)‖ ≤
      wronskianSystemUnifConst L c_W c_D M_U M_A * ‖r‖ := by
    change ‖WithLp.toLp 2 (dl, dgam)‖ ≤ (C_dl + C_gam) * ‖r‖
    exact (norm_toLp_pair_le_add dl dgam).trans
      ((add_le_add hdl_norm h_dgam_norm).trans_eq (add_mul C_dl C_gam ‖r‖).symm)
  have h_imp : ∀ {u₀ : StripSobolev L l_lo l_hi s} {gam₀ rj : IntervalL2 L} (Uj Sj : ℝ → ℝ),
      (∀ x, Uj x = FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀ (p₀ x)) →
      (∀ x, Sj x = -(graphCoeffA hL u₀ ℓ₀ gam₀ x) * dl_rep x +
        TauCeti.W1p.gradient dl x * fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (p₀ x) e1Plane - rj x) →
      (∀ᵐ x ∂volume.restrict (Ioo 0 L),
        ((U₁ (p₀ x) / D x) * S₁ x + (U₂ (p₀ x) / D x) * S₂ x) * Uj x = Sj x) →
      shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) = rj := by
    intro u₀ gam₀ rj Uj Sj hUj hSj h_alg
    rw [Lp.ext_iff]
    filter_upwards [shapeImpedanceLinCLM_ae_eq_gradient hL hs u₀ ℓ₀ gam₀ dl dgam,
      hdgam_ae, h_alg] with x ha hdgam h_algx
    rw [ha, partialX_toProd_c2Ext_eq_fderiv hs, hdgam]
    change -(graphCoeffA hL u₀ ℓ₀ gam₀ x) * dl_rep x +
      TauCeti.W1p.gradient dl x * fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (p₀ x) e1Plane -
      ((U₁ (p₀ x) / D x) * S₁ x + (U₂ (p₀ x) / D x) * S₂ x) *
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀ (p₀ x) = rj x
    rw [← hUj x, h_algx, hSj x]; ring
  refine ⟨dl, dgam, hdl0, ?_, ?_, h_pair_norm⟩
  · refine h_imp (fun x ↦ U₁ (p₀ x)) S₁ (fun _ ↦ rfl) (fun _ ↦ by dsimp only [S₁, U₁]; ring) ?_
    filter_upwards [hW_ae, ae_restrict_mem measurableSet_Ioo] with x hW_eq hx
    have hD_ne : D x ≠ 0 := (hD_pos x (Ioo_subset_Icc_self hx)).ne'
    dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; linear_combination -U₂ (p₀ x) * hW_eq
  · refine h_imp (fun x ↦ U₂ (p₀ x)) S₂ (fun _ ↦ rfl) (fun _ ↦ by dsimp only [S₂, U₂]; ring) ?_
    filter_upwards [hW_ae, ae_restrict_mem measurableSet_Ioo] with x hW_eq hx
    have hD_ne : D x ≠ 0 := (hD_pos x (Ioo_subset_Icc_self hx)).ne'
    dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; linear_combination U₁ (p₀ x) * hW_eq

private lemma wronskianSystem_exists {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0) :
    ∃ C > 0, ∀ r : WithLp 2 (IntervalL2 L × IntervalL2 L),
      ∃ (dl : IntervalH1 L) (dgam : IntervalL2 L),
        TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = 0 ∧
        shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁ (WithLp.toLp 2 (dl, dgam)) = r.fst ∧
        shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂ (WithLp.toLp 2 (dl, dgam)) = r.snd ∧
        ‖WithLp.toLp 2 (dl, dgam)‖ ≤ C * ‖r‖ := by
  let p₀ : ℝ → Plane2 := fun x ↦
    pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
  have hWc := continuous_stripWronskianA hL hs u₀₁ u₀₂ ℓ₀
  obtain ⟨t_min, ht_min, hW_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩ hWc.abs.continuousOn
  let c_W : ℝ := |stripWronskianA hL u₀₁ u₀₂ ℓ₀ t_min|
  have hcW : 0 < c_W := abs_pos.mpr (hW_ne t_min ht_min)
  let D : ℝ → ℝ := fun x ↦
    FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁ (p₀ x) ^ 2 +
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂ (p₀ x) ^ 2
  have hDc : Continuous D :=
    (((FractionalSobolev.continuous_c2Ext _ u₀₁).comp (continuous_graph_pt2 hL ℓ₀)).pow 2).add
      (((FractionalSobolev.continuous_c2Ext _ u₀₂).comp (continuous_graph_pt2 hL ℓ₀)).pow 2)
  obtain ⟨x_min, hx_min, hD_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩ hDc.continuousOn
  let c_D : ℝ := D x_min
  have hcD : 0 < c_D := by
    rcases c2Ext_ne_zero_or_of_stripWronskianA_ne hL (hW_ne x_min hx_min) with hne | hne
    · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hne) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hne)
  let M_U : ℝ := c2ExtSobolevConst hs * (‖u₀₁‖ + ‖u₀₂‖) + 1
  have hMU_pos : 0 < M_U := by have := c2ExtSobolevConst_pos hs; positivity
  obtain ⟨hU₁, hU₂, hUx₁, hUx₂⟩ :=
    c2Ext_graph_bounds_of_sum hL hs u₀₁ u₀₂ ℓ₀ (le_add_of_nonneg_right zero_le_one)
  let M_A : ℝ := ‖(memLp_graphCoeffA hL hs u₀₁ ℓ₀ gam₀₁).toLp _‖ +
    ‖(memLp_graphCoeffA hL hs u₀₂ ℓ₀ gam₀₂).toLp _‖
  have hMA_nn : 0 ≤ M_A := add_nonneg (norm_nonneg _) (norm_nonneg _)
  exact ⟨wronskianSystemUnifConst L c_W c_D M_U M_A,
    wronskianSystemUnifConst_pos hL hcW hcD hMU_pos hMA_nn,
    wronskianSystem_exists_of_bounds hL hs hcW hcD hMU_pos hMA_nn u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂
      (fun _ ht ↦ hW_min ht) (fun _ ht ↦ hD_min ht) hU₁ hU₂ hUx₁ hUx₂
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))⟩

private lemma wronskianSystem_pair_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    {r₁ r₂ : WithLp 2 (IntervalH1 L × IntervalL2 L)}
    (h0 : TauCeti.W1p.intervalRepresentativeL hL (r₁.fst - r₂.fst)
      ⟨0, left_mem_Icc.mpr hL.le⟩ = 0)
    (hf1 : shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁ r₁ =
      shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁ r₂)
    (hf2 : shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂ r₁ =
      shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂ r₂) :
    r₁ = r₂ := by
  have heq : WithLp.toLp 2 (r₁.fst - r₂.fst, r₁.snd - r₂.snd) = r₁ - r₂ := rfl
  have hdiff := wronskianSystem_zero_unique hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne
    (r₁.fst - r₂.fst) (r₁.snd - r₂.snd) h0
    (by rw [heq, map_sub, hf1, sub_self]) (by rw [heq, map_sub, hf2, sub_self])
  exact WithLp.ofLp_injective 2 (Prod.ext
    (by rw [WithLp.ofLp_fst, WithLp.ofLp_fst]; exact sub_eq_zero.mp hdiff.1)
    (by rw [WithLp.ofLp_snd, WithLp.ofLp_snd]; exact sub_eq_zero.mp hdiff.2))

private def wronskianSystemBound {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0) : ℝ :=
  Classical.choose (wronskianSystem_exists hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne)

private lemma wronskianSystem_spec {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    (r : WithLp 2 (IntervalL2 L × IntervalL2 L)) :
    ∃ (dl : IntervalH1 L) (dgam : IntervalL2 L),
      TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩ = 0 ∧
      shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁ (WithLp.toLp 2 (dl, dgam)) = r.fst ∧
      shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂ (WithLp.toLp 2 (dl, dgam)) = r.snd ∧
      ‖WithLp.toLp 2 (dl, dgam)‖ ≤
        wronskianSystemBound hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne * ‖r‖ :=
  (Classical.choose_spec (wronskianSystem_exists hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne)).2 r

private def wronskianSystemSol {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    (r : WithLp 2 (IntervalL2 L × IntervalL2 L)) : WithLp 2 (IntervalH1 L × IntervalL2 L) :=
  let hs_r := wronskianSystem_spec hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r
  WithLp.toLp 2 (Classical.choose hs_r, Classical.choose (Classical.choose_spec hs_r))

private lemma wronskianSystemSol_spec {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    (r : WithLp 2 (IntervalL2 L × IntervalL2 L)) :
    TauCeti.W1p.intervalRepresentativeL hL
        (wronskianSystemSol hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r).fst
        ⟨0, left_mem_Icc.mpr hL.le⟩ = 0 ∧
      shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁
        (wronskianSystemSol hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r) = r.fst ∧
      shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂
        (wronskianSystemSol hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r) = r.snd ∧
      ‖wronskianSystemSol hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r‖ ≤
        wronskianSystemBound hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne * ‖r‖ :=
  Classical.choose_spec (Classical.choose_spec
    (wronskianSystem_spec hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r))

/-- Continuous linear solver `(r₁, r₂) ↦ (dl, dγ̃)` for `G(u₀j, ℓ₀, γ̃₀j)(dl, dγ̃) = r_j`
(`j = 1, 2`) with `dl(0) = 0`, assuming nonvanishing Wronskian `stripWronskianA ≠ 0` on `[0, L]`.
-/
def wronskianSystemCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0) :
    WithLp 2 (IntervalL2 L × IntervalL2 L) →L[ℝ] WithLp 2 (IntervalH1 L × IntervalL2 L) :=
  let sol := wronskianSystemSol hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne
  let spec := wronskianSystemSol_spec hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne
  LinearMap.mkContinuous
    { toFun := sol
      map_add' := fun a b ↦ by
        refine wronskianSystem_pair_eq hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne ?_ ?_ ?_
        · have h1 : (sol a + sol b).fst = (sol a).fst + (sol b).fst := rfl
          rw [h1, map_sub, map_add, ContinuousMap.coe_sub, ContinuousMap.coe_add, Pi.sub_apply,
            Pi.add_apply, (spec (a + b)).1, (spec a).1, (spec b).1]
          ring
        · have h1 : (a + b).fst = a.fst + b.fst := rfl
          rw [map_add, (spec (a + b)).2.1, (spec a).2.1, (spec b).2.1, h1]
        · have h1 : (a + b).snd = a.snd + b.snd := rfl
          rw [map_add, (spec (a + b)).2.2.1, (spec a).2.2.1, (spec b).2.2.1, h1]
      map_smul' := fun c a ↦ by
        dsimp only [RingHom.id_apply]
        refine wronskianSystem_pair_eq hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne ?_ ?_ ?_
        · have h1 : (c • sol a).fst = c • (sol a).fst := rfl
          rw [h1, map_sub, map_smul, ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, (spec (c • a)).1, (spec a).1]
          ring
        · have h1 : (c • a).fst = c • a.fst := rfl
          rw [map_smul, (spec (c • a)).2.1, (spec a).2.1, h1]
        · have h1 : (c • a).snd = c • a.snd := rfl
          rw [map_smul, (spec (c • a)).2.2.1, (spec a).2.2.1, h1] }
    (wronskianSystemBound hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne)
    (fun r ↦ (spec r).2.2.2)

theorem wronskianSystemCLM_dl0 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    (r : WithLp 2 (IntervalL2 L × IntervalL2 L)) :
    TauCeti.W1p.intervalRepresentativeL hL
      (wronskianSystemCLM hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r).fst
      ⟨0, left_mem_Icc.mpr hL.le⟩ = 0 :=
  (wronskianSystemSol_spec hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r).1

theorem wronskianSystemCLM_fst_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    (r : WithLp 2 (IntervalL2 L × IntervalL2 L)) :
    shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁
      (wronskianSystemCLM hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r) = r.fst :=
  (wronskianSystemSol_spec hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r).2.1

theorem wronskianSystemCLM_snd_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    (r : WithLp 2 (IntervalL2 L × IntervalL2 L)) :
    shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂
      (wronskianSystemCLM hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r) = r.snd :=
  (wronskianSystemSol_spec hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r).2.2.1

/-- Uniform operator norm bound for `wronskianSystemCLM` in terms of explicit bounds
`(c_W, c_D, M_U, M_A)`. -/
theorem wronskianSystemCLM_opNorm_le_of_bounds {L l_lo l_hi s c_W c_D M_U M_A : ℝ}
    (hL : 0 < L) (hs : 3 < s) (hcW : 0 < c_W) (hcD : 0 < c_D)
    (hMU : 0 < M_U) (hMA : 0 ≤ M_A)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0)
    (hW_low : ∀ x ∈ Icc 0 L, c_W ≤ |stripWronskianA hL u₀₁ u₀₂ ℓ₀ x|)
    (hD_low : ∀ x ∈ Icc 0 L,
      c_D ≤ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₁
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) ^ 2 +
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀₂
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) ^ 2)
    (hU_bd : c2ExtSobolevConst hs * (‖u₀₁‖ + ‖u₀₂‖) ≤ M_U)
    (hA_bd : c2ExtSobolevConst hs * (‖u₀₁‖ + ‖u₀₂‖) *
      (√L + ‖TauCeti.W1p.gradient ℓ₀‖ + ‖gam₀₁‖ + ‖gam₀₂‖) ≤ M_A) :
    ‖wronskianSystemCLM hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne‖ ≤
      wronskianSystemUnifConst L c_W c_D M_U M_A := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (wronskianSystemUnifConst_pos hL hcW hcD hMU hMA).le fun r ↦ ?_
  obtain ⟨hU₁_bd, hU₂_bd, hUx₁_bd, hUx₂_bd⟩ := c2Ext_graph_bounds_of_sum hL hs u₀₁ u₀₂ ℓ₀ hU_bd
  have hC_nn : 0 ≤ c2ExtSobolevConst hs := (c2ExtSobolevConst_pos hs).le
  have hA_bound (u₀ : StripSobolev L l_lo l_hi s) (gam₀ : IntervalL2 L)
      (hu : ‖u₀‖ ≤ ‖u₀₁‖ + ‖u₀₂‖) (hg : ‖gam₀‖ ≤ ‖gam₀₁‖ + ‖gam₀₂‖) :
      ‖(memLp_graphCoeffA hL hs u₀ ℓ₀ gam₀).toLp _‖ ≤ M_A :=
    (norm_toLp_graphCoeffA_le hL hs u₀ ℓ₀ gam₀).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hu hC_nn) (add_le_add le_rfl hg)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg L) (norm_nonneg _)) (norm_nonneg _))
      (mul_nonneg hC_nn (add_nonneg (norm_nonneg u₀₁) (norm_nonneg u₀₂)))).trans
        (by rw [← add_assoc]; exact hA_bd))
  have hA₁_bd := hA_bound u₀₁ gam₀₁ (le_add_of_nonneg_right (norm_nonneg u₀₂))
    (le_add_of_nonneg_right (norm_nonneg gam₀₂))
  have hA₂_bd := hA_bound u₀₂ gam₀₂ (le_add_of_nonneg_left (norm_nonneg u₀₁))
    (le_add_of_nonneg_left (norm_nonneg gam₀₁))
  obtain ⟨dl, dgam, hdl0, hfst, hsnd, hnorm⟩ :=
    wronskianSystem_exists_of_bounds hL hs hcW hcD hMU hMA u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂
      hW_low hD_low hU₁_bd hU₂_bd hUx₁_bd hUx₂_bd hA₁_bd hA₂_bd r
  have heq : wronskianSystemCLM hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r =
      WithLp.toLp 2 (dl, dgam) := by
    refine wronskianSystem_pair_eq hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne ?_ ?_ ?_
    · rw [map_sub, ContinuousMap.coe_sub, Pi.sub_apply,
        wronskianSystemCLM_dl0 hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r,
        WithLp.toLp_fst, hdl0, sub_zero]
    · rw [wronskianSystemCLM_fst_eq hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r, hfst]
    · rw [wronskianSystemCLM_snd_eq hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne r, hsnd]
  rw [heq]; exact hnorm

/-! ### 3. Linearised Uniqueness `ker F̃'(ξ₀) ⊓ ker P₀ = ⊥` (`fracCauchy.tex`, `1134–1140`) -/

private lemma eqOn_zero_of_isOpen_of_ae_eq_zero {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf_cont : ContinuousOn f U) (hf_ae : f =ᵐ[μ.restrict U] 0) : Set.EqOn f 0 U := by
  intro x hx
  by_contra hfx
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨r₂, hr₂, hsub₂⟩ :=
    Metric.mem_nhds_iff.mp ((hf_cont.continuousAt (hU.mem_nhds hx)).eventually_ne hfx)
  have hr_pos : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hball_pos : 0 < μ (Metric.ball x (min r₁ r₂)) := Metric.measure_ball_pos μ x hr_pos
  have h_ae_zero : ∀ᵐ y ∂μ, y ∈ U → f y = 0 := (ae_restrict_iff' hU.measurableSet).mp hf_ae
  have hsub_null : Metric.ball x (min r₁ r₂) ⊆ {y | ¬ (y ∈ U → f y = 0)} := fun y hy hy_imp ↦
    hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
      (hy_imp (hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hy)))
  have h_ball_zero : μ (Metric.ball x (min r₁ r₂)) = 0 :=
    measure_mono_null hsub_null h_ae_zero
  exact hball_pos.ne' h_ball_zero

/-- Homogeneous Cauchy uniqueness on `StripSobolev` for `l_lo ≤ 0 < l_hi` via
`Complex.harmonic_eqOn_zero_of_cauchy_zero_on_segment` (`fracCauchy.tex`, L1139). -/
theorem stripSobolev_eq_zero_of_cauchy_zero {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl_lo : l_lo ≤ 0) (hl_hi : 0 < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (du : StripSobolev L l_lo l_hi s)
    (hlap : negLapStripCLM hL (hl_lo.trans_lt hl_hi) hs du = 0)
    (hb0 : horizTraceValCLM hL hs 0 du = 0) (hb1 : horizTraceDerivYCLM hL hs 0 du = 0) :
    du = 0 := by
  let U := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) du
  let u : ℝ × ℝ → ℝ := toProdFun U
  let D : Set (ℝ × ℝ) := Ioo 0 L ×ˢ Ioo l_lo l_hi
  have hD_open : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have hD_conn : IsPreconnected D := (convex_Ioo 0 L |>.prod (convex_Ioo l_lo l_hi)).isPreconnected
  have hsub : Ioo 0 L ×ˢ Ioo 0 l_hi ⊆ D := by
    intro p hp; exact ⟨hp.1, ⟨hl_lo.trans_lt hp.2.1, hp.2.2⟩⟩
  have hU_c2 : ContDiff ℝ 2 U :=
    FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) _ du
  have hu_eq : u = fun p : ℝ × ℝ ↦ U (pt2 p.1 p.2) :=
    funext fun p ↦ toProdFun_apply U p.1 p.2
  have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) = fun p ↦ p.1 • e1Plane + p.2 • e2Plane :=
      funext fun p ↦ pt2_eq_add_smul p.1 p.2
    rw [heq]
    exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hu_c2_exact : ContDiffOn ℝ 2 u D := by
    rw [hu_eq]
    exact (hU_c2.comp hlin).contDiffOn
  have hlap_all : ∀ p ∈ stripRect L l_lo l_hi, planarLaplacian u (p 0, p 1) = 0 := by
    have h_ae : (fun p : Plane2 ↦ -planarLaplacian u (p 0, p 1))
        =ᵐ[volume.restrict (stripRect L l_lo l_hi)] 0 := by
      have h0 : (negLapStripCLM hL (hl_lo.trans_lt hl_hi) hs du : Plane2 → ℝ)
          =ᵐ[volume.restrict (stripRect L l_lo l_hi)] 0 := by
        rw [hlap]; exact Lp.coeFn_zero ℝ 2 _
      exact (negLapStripCLM_ae_eq hL (hl_lo.trans_lt hl_hi) hs du).symm.trans h0
    have hcont : Continuous (fun p : Plane2 ↦ -planarLaplacian u (p 0, p 1)) := by
      have heq : (fun p : Plane2 ↦ -planarLaplacian u (p 0, p 1)) = fun p ↦
          -(fderiv ℝ (fun q ↦ fderiv ℝ U q e1Plane) p e1Plane +
            fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) p e2Plane) := by
        ext p; dsimp only [u, U]
        rw [planarLaplacian_def, partialXX_toProd_c2Ext_eq_fderiv2 hs,
          partialYY_toProd_c2Ext_eq_fderiv2 hs, pt2_self]
      rw [heq]
      exact ((c2Ext_fderiv2_continuous hs _ du e1Plane e1Plane).add
        (c2Ext_fderiv2_continuous hs _ du e2Plane e2Plane)).neg
    intro p hp
    exact neg_eq_zero.mp (eqOn_zero_of_isOpen_of_ae_eq_zero
      (isOpen_stripRect L l_lo l_hi) hcont.continuousOn h_ae hp)
  have hlap_D : ∀ p ∈ D,
      deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 = 0 := fun p hp ↦ by
    have hp_strip : pt2 p.1 p.2 ∈ stripRect L l_lo l_hi := by
      simp [mem_stripRect_iff, hp.1, hp.2]
    simpa only [planarLaplacian_def, partialXX_def, partialYY_def, partialX_def, partialY_def,
      pt2_zero, pt2_one] using hlap_all (pt2 p.1 p.2) hp_strip
  have hu0_on : ∀ x ∈ Ioo 0 L, u (x, 0) = 0 := by
    have h_ae : (fun x ↦ u (x, 0)) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
      have h0 : (horizTraceValCLM hL hs 0 du : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
        rw [hb0]; exact Lp.coeFn_zero ℝ 2 _
      refine ((horizTraceValCLM_ae_eq hL hs 0 du).symm.trans h0).mono fun x hx ↦ ?_
      simpa only [u, toProdFun_apply] using hx
    have hcont : Continuous (fun x ↦ u (x, 0)) := by
      rw [hu_eq]
      exact (FractionalSobolev.continuous_c2Ext _ du).comp (continuous_pt2_left 0)
    exact eqOn_zero_of_isOpen_of_ae_eq_zero isOpen_Ioo hcont.continuousOn h_ae
  have hu0_tend : ∀ x ∈ Ioo 0 L,
      Tendsto u (nhdsWithin (x, 0) (Ioo 0 L ×ˢ Ioo 0 l_hi)) (nhds 0) := fun x hx ↦ by
    have hc : ContinuousAt u (x, 0) := by
      rw [hu_eq]
      exact ((FractionalSobolev.continuous_c2Ext _ du).comp hlin.continuous).continuousAt
    have ht := hc.continuousWithinAt (s := Ioo 0 L ×ˢ Ioo 0 l_hi) |>.tendsto
    rwa [hu0_on x hx] at ht
  have huy_on : ∀ x ∈ Ioo 0 L, partialY u (x, 0) = 0 := by
    have h_ae : (fun x ↦ partialY u (x, 0)) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
      have h0 : (horizTraceDerivYCLM hL hs 0 du : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
        rw [hb1]; exact Lp.coeFn_zero ℝ 2 _
      exact (horizTraceDerivYCLM_ae_eq hL hs 0 du).symm.trans h0
    have hcont : Continuous (fun x ↦ partialY u (x, 0)) := by
      have heq : (fun x ↦ partialY u (x, 0)) =
          fun x ↦ fderiv ℝ U (pt2 x 0) e2Plane := funext fun x ↦ by
        dsimp only [u, U]; exact partialY_toProd_c2Ext_eq_fderiv hs du x 0
      rw [heq]
      exact (c2Ext_fderiv_continuous hs _ du e2Plane).comp (continuous_pt2_left 0)
    exact eqOn_zero_of_isOpen_of_ae_eq_zero isOpen_Ioo hcont.continuousOn h_ae
  have hux_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (t, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (t, p.2)) p.1) =
        fun p ↦ fderiv ℝ U (pt2 p.1 p.2) e1Plane :=
      funext fun p ↦ by
        dsimp only [u, U]; rw [← partialX_def]; exact partialX_toProd_c2Ext_eq_fderiv hs du p.1 p.2
    rw [heq]
    exact (c2Ext_fderiv_continuous hs _ du e1Plane).comp hlin.continuous
  have huy_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (p.1, t)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (p.1, t)) p.2) =
        fun p ↦ fderiv ℝ U (pt2 p.1 p.2) e2Plane :=
      funext fun p ↦ by
        dsimp only [u, U]; rw [← partialY_def]; exact partialY_toProd_c2Ext_eq_fderiv hs du p.1 p.2
    rw [heq]
    exact (c2Ext_fderiv_continuous hs _ du e2Plane).comp hlin.continuous
  have hu_zero := Complex.harmonic_eqOn_zero_of_cauchy_zero_on_segment hL hl_hi hD_open hD_conn
    hsub hu_c2_exact hlap_D hu0_tend
    (fun x _ ↦ hux_cont.continuousAt.continuousWithinAt.tendsto)
    (fun x hx ↦ by
      have ht := huy_cont.continuousAt
        (x := (x, 0)) |>.continuousWithinAt (s := Ioo 0 L ×ˢ Ioo 0 l_hi) |>.tendsto
      have hy0 : deriv (fun t ↦ u (x, t)) 0 = 0 := (partialY_def u (x, 0)).symm.trans (huy_on x hx)
      rwa [hy0] at ht)
  ext ⟨p, hp⟩
  have hpD : (p 0, p 1) ∈ D := mem_stripRect_iff.mp hp
  have h0 := hu_zero hpD
  dsimp only [Pi.zero_apply] at h0
  rw [hu_eq] at h0
  dsimp only [U] at h0
  rw [pt2_self] at h0
  rw [← FractionalSobolev.c2Ext_eq_on (stripRect L l_lo l_hi) du ⟨p, hp⟩, h0,
    ← FractionalSobolev.c2Ext_eq_on (stripRect L l_lo l_hi) 0 ⟨p, hp⟩,
    FractionalSobolev.c2Ext_zero, Pi.zero_apply]

/-- Linearised uniqueness `ker F̃'(ξ₀) ⊓ ker P₀ = ⊥` (`fracCauchy.tex`, `1134–1140`): if
`F̃'(ξ₀) dξ = 0` and `P₀ dξ = 0` with `stripWronskianA hL u₀₁ u₀₂ ℓ₀ ≠ 0` on `[0, L]`,
then `dξ = 0`. -/
theorem ker_ftilLinCLM_inf_ker_penaltyOp3_eq_bot {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl_lo : l_lo ≤ 0) (hl_hi : 0 < l_hi) (hs : 3 < s) (α₀ β₀ α_L β_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (hW_ne : ∀ x ∈ Icc 0 L, stripWronskianA hL u₀₁ u₀₂ ℓ₀ x ≠ 0) :
    LinearMap.ker (ftilLinCLM hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ :
        StripState3 L l_lo l_hi s →ₗ[ℝ]
          WithLp 2 (ObsSingle3 L l_lo l_hi × ObsSingle3 L l_lo l_hi)) ⊓
      LinearMap.ker (penaltyOp3 hL l_lo l_hi s :
        StripState3 L l_lo l_hi s →ₗ[ℝ] PenaltySpace3 L) = ⊥ := by
  rw [Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff]
  intro dξ hF hP
  have h_gam_eq : stripState3Gam1 dξ = stripState3Gam2 dξ := by
    have hf := congrArg Prod.fst (congrArg WithLp.ofLp hP)
    simpa only [WithLp.ofLp_fst, fst_penaltyOp3_apply, WithLp.ofLp_zero, Prod.fst_zero,
      sub_eq_zero] using hf
  have hdl0 : TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell dξ)
      ⟨0, left_mem_Icc.mpr hL.le⟩ = 0 := by
    have hsnd := congrArg Prod.snd (congrArg WithLp.ofLp hP)
    simpa only [WithLp.ofLp_snd, snd_penaltyOp3_apply, WithLp.ofLp_zero, Prod.snd_zero] using hsnd
  have hF1 : (ftilLinCLM hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L
      u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ dξ).fst = 0 := by
    rw [← WithLp.ofLp_fst, hF, WithLp.ofLp_zero, Prod.fst_zero]
  have hF2 : (ftilLinCLM hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L
      u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ dξ).snd = 0 := by
    rw [← WithLp.ofLp_snd, hF, WithLp.ofLp_zero, Prod.snd_zero]
  rw [ftilLinCLM_fst_apply] at hF1
  rw [ftilLinCLM_snd_apply] at hF2
  have hdu_zero : ∀ {u₀' : StripSobolev L l_lo l_hi s} {gam₀' : IntervalL2 L}
      {du : StripSobolev L l_lo l_hi s} {dl : IntervalH1 L} {dgam : IntervalL2 L},
      ftilSingleLinCLM hL (hl_lo.trans_lt hl_hi) hs α₀ β₀ α_L β_L u₀' ℓ₀ gam₀'
        (WithLp.toLp 2 (du, WithLp.toLp 2 (dl, dgam))) = 0 → du = 0 := by
    intro u₀' gam₀' du dl dgam hz
    refine stripSobolev_eq_zero_of_cauchy_zero hL hl_lo hl_hi hs du ?_ ?_ ?_
    · have := congrArg (fun z : ObsSingle3 L l_lo l_hi ↦ z.ofLp.1) hz
      rw [WithLp.ofLp_fst, ftilSingleLinCLM_pde, WithLp.ofLp_zero, Prod.fst_zero] at this
      exact this
    · have := congrArg (fun z : ObsSingle3 L l_lo l_hi ↦ z.ofLp.2.ofLp.1.ofLp.1) hz
      rw [WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, ftilSingleLinCLM_b0] at this
      simpa only [WithLp.ofLp_zero, Prod.snd_zero, Prod.fst_zero] using this
    · have := congrArg (fun z : ObsSingle3 L l_lo l_hi ↦ z.ofLp.2.ofLp.1.ofLp.2) hz
      rw [WithLp.ofLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd, ftilSingleLinCLM_b1] at this
      simpa only [WithLp.ofLp_zero, Prod.snd_zero, Prod.fst_zero] using this
  have hdu₁ : stripState3U1 dξ = 0 := hdu_zero hF1
  have hdu₂ : stripState3U2 dξ = 0 := hdu_zero hF2
  have htop₁ : shapeImpedanceLinCLM hL hs u₀₁ ℓ₀ gam₀₁
      (WithLp.toLp 2 (stripState3Ell dξ, stripState3Gam1 dξ)) = 0 := by
    have := congrArg (fun z : ObsSingle3 L l_lo l_hi ↦ z.ofLp.2.ofLp.2.ofLp.2) hF1
    rw [WithLp.ofLp_snd, WithLp.ofLp_snd, WithLp.ofLp_snd, ftilSingleLinCLM_top, hdu₁, map_zero,
      zero_sub] at this
    simpa only [WithLp.ofLp_zero, Prod.snd_zero, neg_eq_zero] using this
  have htop₂ : shapeImpedanceLinCLM hL hs u₀₂ ℓ₀ gam₀₂
      (WithLp.toLp 2 (stripState3Ell dξ, stripState3Gam1 dξ)) = 0 := by
    have := congrArg (fun z : ObsSingle3 L l_lo l_hi ↦ z.ofLp.2.ofLp.2.ofLp.2) hF2
    rw [WithLp.ofLp_snd, WithLp.ofLp_snd, WithLp.ofLp_snd, ftilSingleLinCLM_top, hdu₂, map_zero,
      zero_sub] at this
    rw [h_gam_eq]
    simpa only [WithLp.ofLp_zero, Prod.snd_zero, neg_eq_zero] using this
  obtain ⟨hdl, hdgam₁⟩ := wronskianSystem_zero_unique hL hs u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ hW_ne
    (stripState3Ell dξ) (stripState3Gam1 dξ) hdl0 htop₁ htop₂
  have hdgam₂ : stripState3Gam2 dξ = 0 := h_gam_eq.symm.trans hdgam₁
  calc dξ = mkStripState3 (stripState3U1 dξ) (stripState3U2 dξ) (stripState3Ell dξ)
        (stripState3Gam1 dξ) (stripState3Gam2 dξ) := (mkStripState3_eta dξ).symm
    _ = 0 := by rw [hdu₁, hdu₂, hdl, hdgam₁, hdgam₂, mkStripState3_zero]

end Papers.arxiv_2309_13617
