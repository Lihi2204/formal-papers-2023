module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.CriticalAsymptoticsLaplace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Critical-Temperature Denominator Lower Bounds & Analytic Continuation (`arXiv:2305.18155v1`)

Uniform strip lower bounds on $1 - 2 T_c(d) \mathcal{L}\{f\}(\sigma + i\omega)$ and right half-plane
analytic continuation of $\mathcal{L}\{g\}(z)$:

- `algebraicAmpF_neg`, `one_sub_two_tc_laplace_auxF_ne_zero`
- `one_sub_two_tc_laplace_auxF_small_z_lower`, `one_sub_two_tc_laplace_auxF_large_z_lower`
- `one_sub_two_tc_laplace_auxF_band_lower`, `one_sub_two_tc_laplace_auxF_strip_small_lower`
- `one_sub_two_tc_laplace_auxF_strip_large_lower`, `laplaceTransform_volterra_of_le_criticalTemp`
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

private lemma two_tc_mul_momentF {d : ℝ} (hd2 : 2 < d) :
    2 * criticalTemp d * momentF d 0 = 1 := by
  rw [criticalTemp_def]
  field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']

private lemma integrableOn_auxF_zero' {d : ℝ} (hd2 : 2 < d) :
    IntegrableOn (auxF d) (Set.Ioi 0) := by
  simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)

private lemma norm_laplace_auxF_le_real {d : ℝ} (hd2 : 2 < d) {z : ℂ} (hz : 0 < z.re) :
    ‖LaplaceTransform.laplaceTransform (auxF d) z‖ ≤
      LaplaceTransform.realLaplaceTransform (auxF d) z.re := by
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on
    (integrableOn_cexp_neg_mul_of_integrableOn hz.le (integrableOn_auxF_zero' hd2)).norm
    (integrableOn_exp_neg_mul_auxF (by linarith) hz) measurableSet_Ioi fun t _ => ?_
  rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (auxF_pos d t).le]

/-- Negativity of the algebraic amplitude $f_d < 0$ for $2 < d < 4$. -/
theorem algebraicAmpF_neg {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4) : algebraicAmpF d < 0 := by
  rw [algebraicAmpF_def]
  have hs1 : 1 - d / 2 < 0 := by linarith
  have hs2 : 0 < (1 - d / 2) + 1 := by linarith
  have hgam_eq : Real.Gamma (1 - d / 2) = Real.Gamma ((1 - d / 2) + 1) / (1 - d / 2) := by
    rw [Real.Gamma_add_one hs1.ne, mul_div_cancel_left₀ _ hs1.ne]
  have hgam_neg : Real.Gamma (1 - d / 2) < 0 := by
    rw [hgam_eq]; exact div_neg_of_pos_of_neg (Real.Gamma_pos_of_pos hs2) hs1
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by positivity) _) hgam_neg

/-- Non-vanishing of the critical Volterra denominator $1 - 2 T_c(d) \mathcal{L}\{f\}(z)$
throughout the open right half-plane $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$ for $d > 2$. -/
theorem one_sub_two_tc_laplace_auxF_ne_zero {d : ℝ} (hd2 : 2 < d) {z : ℂ} (hz : 0 < z.re) :
    1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z ≠ 0 := by
  have hlt : ‖2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (criticalTemp_pos hd2).le]
    calc 2 * criticalTemp d * ‖LaplaceTransform.laplaceTransform (auxF d) z‖
        ≤ 2 * criticalTemp d * LaplaceTransform.realLaplaceTransform (auxF d) z.re :=
          mul_le_mul_of_nonneg_left (norm_laplace_auxF_le_real hd2 hz)
            (mul_pos two_pos (criticalTemp_pos hd2)).le
      _ < 2 * criticalTemp d * momentF d 0 :=
          mul_lt_mul_of_pos_left (realLaplaceTransform_auxF_lt_momentF hd2 hz)
            (mul_pos two_pos (criticalTemp_pos hd2))
      _ = 1 := two_tc_mul_momentF hd2
  intro h0
  have heq : 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z = 1 :=
    (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Small-`z` lower bound on $1 - 2 T_c(d) \mathcal{L}\{f\}(z)$ for $2 < d < 4$. -/
theorem one_sub_two_tc_laplace_auxF_small_z_lower {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4) :
    ∃ c₀ > 0, ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₀ →
      c₀ * ‖z‖ ^ (d / 2 - 1) ≤
        ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ := by
  obtain ⟨C, hC, hasymp⟩ := laplaceTransform_auxF_small_z_asymp hd2 hd4
  let hTc := criticalTemp_pos hd2
  let hamp := algebraicAmpF_neg hd2 hd4
  let κ : ℝ := -(2 * criticalTemp d * algebraicAmpF d)
  have hκ : 0 < κ := by dsimp only [κ]; nlinarith
  let q : ℝ := d / 2 - 1
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : 0 < 1 - q := by dsimp only [q]; linarith
  let r₀ : ℝ := min (1 / 2) ((κ / (4 * criticalTemp d * C)) ^ (1 / (1 - q)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨κ / 2, by positivity, r₀, ⟨hr₀_pos, hr₀_lt1⟩, fun z hz hzr => ?_⟩
  have hznz : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by
    rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hE := (hasymp z hz).1
  set E := LaplaceTransform.laplaceTransform (auxF d) z -
    ((momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ (q : ℂ))
  have hden : 1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z =
      (κ : ℂ) * z ^ (q : ℂ) - 2 * (criticalTemp d : ℂ) * E := by
    have hL : LaplaceTransform.laplaceTransform (auxF d) z =
        (momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ (q : ℂ) + E := by
      dsimp only [E, q]; ring
    have h1 : (2 * criticalTemp d * momentF d 0 : ℂ) = 1 := by
      exact_mod_cast two_tc_mul_momentF hd2
    rw [hL]
    dsimp only [κ]
    push_cast
    linear_combination -h1
  have hpow_le : ‖z‖ ≤ (κ / (4 * criticalTemp d * C)) * ‖z‖ ^ q := by
    have hr1 : ‖z‖ ^ (1 - q) ≤ κ / (4 * criticalTemp d * C) := by
      calc ‖z‖ ^ (1 - q)
          ≤ ((κ / (4 * criticalTemp d * C)) ^ (1 / (1 - q))) ^ (1 - q) :=
            Real.rpow_le_rpow (norm_nonneg _) (hzr.trans (min_le_right _ _)) hq1.le
        _ = κ / (4 * criticalTemp d * C) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq1.ne', Real.rpow_one]
    calc ‖z‖ = ‖z‖ ^ ((1 - q) + q) := by rw [sub_add_cancel, Real.rpow_one]
      _ = ‖z‖ ^ (1 - q) * ‖z‖ ^ q := Real.rpow_add hznz _ _
      _ ≤ (κ / (4 * criticalTemp d * C)) * ‖z‖ ^ q :=
          mul_le_mul_of_nonneg_right hr1 (Real.rpow_nonneg hznz.le _)
  have hE_le : ‖2 * (criticalTemp d : ℂ) * E‖ ≤ (κ / 2) * ‖z‖ ^ q := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hTc.le]
    calc 2 * criticalTemp d * ‖E‖
        ≤ 2 * criticalTemp d * (C * ‖z‖) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ 2 * criticalTemp d * (C * ((κ / (4 * criticalTemp d * C)) * ‖z‖ ^ q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC.le) (by positivity)
      _ = (κ / 2) * ‖z‖ ^ q := by
        have h4 : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h4]; field_simp [hTc.ne', hC.ne']
  have hlead : ‖(κ : ℂ) * z ^ (q : ℂ)‖ = κ * ‖z‖ ^ q := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le, Complex.norm_cpow_real]
  rw [hden]
  calc κ / 2 * ‖z‖ ^ q
      = κ * ‖z‖ ^ q - (κ / 2) * ‖z‖ ^ q := by ring
    _ ≤ ‖(κ : ℂ) * z ^ (q : ℂ)‖ - ‖2 * (criticalTemp d : ℂ) * E‖ := by
        rw [hlead]; exact sub_le_sub_left hE_le _
    _ ≤ ‖(κ : ℂ) * z ^ (q : ℂ) - 2 * (criticalTemp d : ℂ) * E‖ := norm_sub_norm_le _ _

/-- Large-`z` lower bound $1/2 \le \|1 - 2 T_c(d) \mathcal{L}\{f\}(z)\|$ for $d > 2$. -/
theorem one_sub_two_tc_laplace_auxF_large_z_lower {d : ℝ} (hd2 : 2 < d) :
    ∃ M ≥ 1, ∀ z : ℂ, 0 < z.re → M ≤ ‖z‖ →
      (1 / 2 : ℝ) ≤
        ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ := by
  obtain ⟨C, hC, hbd⟩ := laplaceTransform_auxF_large_z_bounds hd2
  have hTc := criticalTemp_pos hd2
  let M : ℝ := max 1 (4 * criticalTemp d * C)
  refine ⟨M, le_max_left _ _, fun z hz hMz => ?_⟩
  have hznz : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hMz
  have hterm : ‖2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ ≤
      1 / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hTc.le]
    calc 2 * criticalTemp d * ‖LaplaceTransform.laplaceTransform (auxF d) z‖
        ≤ 2 * criticalTemp d * (C / ‖z‖) :=
          mul_le_mul_of_nonneg_left (hbd z hz).1 (by positivity)
      _ ≤ 2 * criticalTemp d * (C / (4 * criticalTemp d * C)) := by
          gcongr; exact le_trans (le_max_right _ _) hMz
      _ = 1 / 2 := by
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4]; field_simp [hTc.ne', hC.ne']
  calc (1 / 2 : ℝ) = ‖(1 : ℂ)‖ - 1 / 2 := by rw [norm_one]; norm_num
    _ ≤ ‖(1 : ℂ)‖ - ‖2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ :=
        sub_le_sub_left hterm _
    _ ≤ ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ :=
        norm_sub_norm_le _ _

/-- Intermediate frequency band lower bound on
$1 - 2 T_c(d) \mathcal{L}\{f\}(\sigma + i\omega)$ for $0 < r_0 \le |\omega| \le M$ and small
$\sigma > 0$. -/
theorem one_sub_two_tc_laplace_auxF_band_lower {d : ℝ} (hd2 : 2 < d) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : r₀ ≤ M) :
    ∃ c_band > 0, ∃ δ₀ > 0, ∀ σ ∈ Set.Ioc (0 : ℝ) δ₀, ∀ ω : ℝ,
      r₀ ≤ |ω| → |ω| ≤ M →
        c_band ≤ ‖1 - 2 * (criticalTemp d : ℂ) *
          LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ))‖ := by
  have hTc := criticalTemp_pos hd2
  have hf0 : IntegrableOn (auxF d) (Set.Ioi 0) := integrableOn_auxF_zero' hd2
  let Φ : ℝ → ℝ := fun ω => ‖1 - 2 * (criticalTemp d : ℂ) *
    LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))‖
  have hL_cont : Continuous (fun ω : ℝ =>
      LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))) := by
    simp_rw [LaplaceTransform.laplaceTransform_def]
    refine MeasureTheory.continuous_of_dominated
      (F := fun (ω : ℝ) (t : ℝ) =>
        Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) * (auxF d t : ℂ))
      (fun ω => (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)))).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf0.aestronglyMeasurable))
      (fun ω => ae_restrict_of_forall_mem measurableSet_Ioi fun (t : ℝ) (ht : 0 < t) => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (auxF_pos d t).le]
        exact mul_le_of_le_one_left (auxF_pos d t).le
          (norm_cexp_neg_mul_le_one (z := Complex.I * (ω : ℂ)) (by simp) ht.le))
      hf0 (ae_restrict_of_forall_mem measurableSet_Ioi fun (t : ℝ) _ => by fun_prop)
  have hΦ_cont : Continuous Φ :=
    (continuous_const.sub (continuous_const.mul hL_cont)).norm
  have hΦ_pos : ∀ ω : ℝ, ω ≠ 0 → 0 < Φ ω := fun ω hω => by
    have hre_cos : (LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))).re =
        ∫ t in Set.Ioi (0 : ℝ), auxF d t * Real.cos (ω * t) := by
      have h := LaplaceTransform.re_laplaceTransform_eq_integral_cos
        (f := auxF d) (σ := 0) (by simpa using hf0) ω
      simpa using h
    have hcos_int : IntegrableOn (fun t : ℝ => auxF d t * Real.cos (ω * t)) (Set.Ioi 0) :=
      hf0.mono' (((continuous_auxF d).mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousOn.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (auxF_pos d t)]
          exact mul_le_of_le_one_right (auxF_pos d t).le (Real.abs_cos_le_one _))
    have hdiff_int : IntegrableOn (fun t : ℝ => auxF d t * (1 - Real.cos (ω * t))) (Set.Ioi 0) :=
      (hf0.sub hcos_int).congr_fun (fun _ _ => by simp only [Pi.sub_apply]; ring)
        measurableSet_Ioi
    have hre_pos : 0 < (1 - 2 * (criticalTemp d : ℂ) *
        LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))).re := by
      have hre_id : (1 - 2 * (criticalTemp d : ℂ) *
          LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))).re =
          2 * criticalTemp d * ∫ t in Set.Ioi (0 : ℝ), auxF d t * (1 - Real.cos (ω * t)) := by
        have hm0 : momentF d 0 = ∫ t in Set.Ioi (0 : ℝ), auxF d t := by rw [momentF_def]; simp
        have h1 : (1 : ℝ) = 2 * criticalTemp d * ∫ t in Set.Ioi (0 : ℝ), auxF d t := by
          rw [← hm0]; exact (two_tc_mul_momentF hd2).symm
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
          Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
          sub_zero]
        rw [hre_cos]
        conv_lhs => lhs; rw [h1]
        rw [← mul_sub, ← integral_sub hf0 hcos_int]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
      rw [hre_id]
      refine mul_pos (by positivity) ((setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
          mul_nonneg (auxF_pos d t).le (sub_nonneg.mpr (Real.cos_le_one _))) hdiff_int).mpr ?_)
      let U : Set ℝ := {t : ℝ | 0 < t ∧ 0 < auxF d t * (1 - Real.cos (ω * t))}
      have hU_open : IsOpen U := isOpen_Ioi.inter (isOpen_lt continuous_const
        ((continuous_auxF d).mul (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))))
      have hU_ne : U.Nonempty := by
        let t₀ : ℝ := Real.pi / |ω|
        have ht₀ : 0 < t₀ := div_pos Real.pi_pos (abs_pos.mpr hω)
        refine ⟨t₀, ht₀, mul_pos (auxF_pos d t₀) ?_⟩
        have hcos : Real.cos (ω * t₀) = -1 := by
          rcases lt_or_gt_of_ne hω with hneg | hpos
          · rw [show ω * t₀ = -Real.pi by
              dsimp only [t₀]; rw [abs_of_neg hneg]; field_simp [hneg.ne]]
            simp [Real.cos_neg, Real.cos_pi]
          · rw [show ω * t₀ = Real.pi by
              dsimp only [t₀]; rw [abs_of_pos hpos]; field_simp [hpos.ne']]
            exact Real.cos_pi
        linarith
      exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne)
        (measure_mono fun t ht => ⟨ne_of_gt ht.2, ht.1⟩)
    exact lt_of_lt_of_le hre_pos (Complex.re_le_norm _)
  let K : Set ℝ := Set.Icc (-M) (-r₀) ∪ Set.Icc r₀ M
  have hK_compact : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_ne : K.Nonempty := ⟨r₀, Or.inr ⟨le_rfl, hM⟩⟩
  obtain ⟨ω₀, hω₀, hmin⟩ := hK_compact.exists_isMinOn hK_ne hΦ_cont.continuousOn
  have hω₀_ne : ω₀ ≠ 0 := by
    rcases hω₀ with ⟨_, hle⟩ | ⟨hle, _⟩ <;> linarith
  have hm_pos : 0 < Φ ω₀ := hΦ_pos ω₀ hω₀_ne
  let c_band : ℝ := Φ ω₀ / 2
  have hc_band : 0 < c_band := by positivity
  have h_dct : Tendsto (fun σ : ℝ => ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-σ * t)) * auxF d t)
      (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun σ t => (1 - Real.exp (-σ * t)) * auxF d t) (auxF d)
      (Eventually.mono self_mem_nhdsWithin fun σ _ =>
        ((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).mul
            (continuous_auxF d)).continuousOn.aestronglyMeasurable measurableSet_Ioi)
      (by
        filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hexp : Real.exp (-σ * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) ht.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith),
          abs_of_pos (auxF_pos d t)]
        exact mul_le_of_le_one_left (auxF_pos d t).le (by linarith [Real.exp_pos (-σ * t)]))
      hf0 (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
        have hlim : Tendsto (fun σ : ℝ => (1 - Real.exp (-σ * t)) * auxF d t) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun σ : ℝ => (1 - Real.exp (-σ * t)) * auxF d t) := by fun_prop
          simpa using hc.tendsto 0
        exact hlim.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      2 * criticalTemp d * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-σ * t)) * auxF d t ≤ c_band :=
    (h_dct.const_mul (2 * criticalTemp d)).eventually (ge_mem_nhds (by
      rw [mul_zero]; exact hc_band))
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ₀, hδ₀, hsub⟩
  refine ⟨c_band, hc_band, δ₀ / 2, half_pos hδ₀, fun σ hσ ω hlo hhi => ?_⟩
  have hω_mem : ω ∈ K := by
    rcases le_or_gt 0 ω with hnn | hneg
    · exact Or.inr ⟨by rwa [abs_of_nonneg hnn] at hlo, by rwa [abs_of_nonneg hnn] at hhi⟩
    · exact Or.inl ⟨by linarith [abs_of_neg hneg], by linarith [abs_of_neg hneg]⟩
  have hdiff : ‖LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ)) -
      LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-σ * t)) * auxF d t := by
    rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
      ← integral_sub
        (integrableOn_cexp_neg_mul_of_integrableOn (by simp [hσ.1.le]) hf0)
        (integrableOn_cexp_neg_mul_of_integrableOn (by simp) hf0)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdiff_int : IntegrableOn (fun t : ℝ =>
        Complex.exp (-((σ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * (auxF d t : ℂ) -
          Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) * (auxF d t : ℂ)) (Set.Ioi 0) :=
      (integrableOn_cexp_neg_mul_of_integrableOn (by simp [hσ.1.le]) hf0).sub
        (integrableOn_cexp_neg_mul_of_integrableOn (by simp) hf0)
    have hbd_int : IntegrableOn (fun t : ℝ => (1 - Real.exp (-σ * t)) * auxF d t) (Set.Ioi 0) := by
      have hsub_int : IntegrableOn (fun t : ℝ => auxF d t - Real.exp (-σ * t) * auxF d t)
          (Set.Ioi 0) :=
        hf0.sub (integrableOn_exp_neg_mul_auxF (by linarith) hσ.1)
      refine hsub_int.congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only
      ring
    refine setIntegral_mono_on hdiff_int.norm hbd_int measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hfac : Complex.exp (-((σ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * (auxF d t : ℂ) -
        Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) * (auxF d t : ℂ) =
        ((Real.exp (-σ * t) - 1 : ℝ) : ℂ) *
          (Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) * (auxF d t : ℂ)) := by
      have hexp : -((σ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ) =
          ((-σ * t : ℝ) : ℂ) + -(Complex.I * (ω : ℂ)) * (t : ℂ) := by push_cast; ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]; push_cast; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (auxF_pos d t).le]
    have hexp_le : Real.exp (-σ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.1.le) ht.le)
    have hunit : ‖Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, show (-(Complex.I * (ω : ℂ)) * (t : ℂ)).re = 0 by simp, Real.exp_zero]
    rw [hunit, one_mul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub]
  have hsub_bd : ‖(1 - 2 * (criticalTemp d : ℂ) *
      LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))) -
      (1 - 2 * (criticalTemp d : ℂ) *
        LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ)))‖ ≤ c_band := by
    rw [show (1 - 2 * (criticalTemp d : ℂ) *
        LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))) -
        (1 - 2 * (criticalTemp d : ℂ) *
          LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ))) =
        2 * (criticalTemp d : ℂ) *
          (LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ)) -
            LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))) by ring,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hTc.le]
    have hσ_mem : σ ∈ Metric.ball 0 δ₀ ∩ Set.Ioi 0 :=
      ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hσ.1]; linarith [hσ.2]), hσ.1⟩
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans (hsub hσ_mem)
  calc c_band = Φ ω₀ - c_band := by dsimp only [c_band]; ring
    _ ≤ Φ ω - c_band := sub_le_sub_right (hmin hω_mem) _
    _ ≤ Φ ω - ‖(1 - 2 * (criticalTemp d : ℂ) *
          LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))) -
          (1 - 2 * (criticalTemp d : ℂ) *
            LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ)))‖ :=
        sub_le_sub_left hsub_bd _
    _ ≤ ‖1 - 2 * (criticalTemp d : ℂ) *
          LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ))‖ := by
        simpa only [Φ, sub_sub_cancel] using norm_sub_norm_le
          (1 - 2 * (criticalTemp d : ℂ) *
            LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ)))
          ((1 - 2 * (criticalTemp d : ℂ) *
              LaplaceTransform.laplaceTransform (auxF d) (Complex.I * (ω : ℂ))) -
            (1 - 2 * (criticalTemp d : ℂ) *
              LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ))))

/-- Uniform small-frequency strip lower bound
$c_{\mathrm{low}} \|\sigma + i\omega\|^{d/2 - 1} \le
\|1 - 2 T_c \mathcal{L}\{f\}(\sigma + i\omega)\|$ for $0 < \sigma \le \delta_0$,
$|\omega| \le 1$, and $2 < d < 4$. -/
theorem one_sub_two_tc_laplace_auxF_strip_small_lower {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4) :
    ∃ c_low > 0, ∃ δ₀ > 0, ∀ σ ∈ Set.Ioc (0 : ℝ) δ₀, ∀ ω : ℝ, |ω| ≤ 1 →
      c_low * ‖(σ : ℂ) + Complex.I * (ω : ℂ)‖ ^ (d / 2 - 1) ≤
        ‖1 - 2 * (criticalTemp d : ℂ) *
          LaplaceTransform.laplaceTransform (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ))‖ := by
  obtain ⟨c₀, hc₀, r₀, ⟨hr₀_pos, hr₀_lt1⟩, hsmall⟩ :=
    one_sub_two_tc_laplace_auxF_small_z_lower hd2 hd4
  obtain ⟨c_band, hc_band, δ₁, hδ₁, hband⟩ :=
    one_sub_two_tc_laplace_auxF_band_lower hd2 (r₀ := r₀ / 2) (M := 1)
      (by positivity) (by linarith)
  let δ₀ : ℝ := min δ₁ (r₀ / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (by positivity)
  let c_low : ℝ := min c₀ (c_band / (2 : ℝ) ^ (d / 2 - 1))
  have hc_low : 0 < c_low := lt_min hc₀ (div_pos hc_band (Real.rpow_pos_of_pos (by norm_num) _))
  refine ⟨c_low, hc_low, δ₀, hδ₀, fun σ hσ ω hω => ?_⟩
  let z : ℂ := (σ : ℂ) + Complex.I * (ω : ℂ)
  have hz_re : 0 < z.re := by simp [z, hσ.1]
  by_cases hzr : ‖z‖ ≤ r₀
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _)).trans (hsmall z hz_re hzr)
  · push Not at hzr
    have hσ_le : σ ≤ r₀ / 2 := hσ.2.trans (min_le_right _ _)
    have hz_le2 : ‖z‖ ≤ 2 := calc
      ‖z‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (ω : ℂ)‖ := norm_add_le _ _
      _ = σ + |ω| := by rw [Complex.norm_real, Real.norm_of_nonneg hσ.1.le,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + 1 := add_le_add (by linarith) hω
      _ = 2 := by norm_num
    have hω_lo : r₀ / 2 ≤ |ω| := by
      have htri : ‖z‖ ≤ σ + |ω| := (norm_add_le _ _).trans_eq (by
        rw [Complex.norm_real, Real.norm_of_nonneg hσ.1.le, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs])
      linarith
    have hpow2 : ‖z‖ ^ (d / 2 - 1) ≤ (2 : ℝ) ^ (d / 2 - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) hz_le2 (by linarith)
    have hb := hband σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩ ω hω_lo hω
    calc c_low * ‖z‖ ^ (d / 2 - 1)
        ≤ (c_band / (2 : ℝ) ^ (d / 2 - 1)) * ‖z‖ ^ (d / 2 - 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ (c_band / (2 : ℝ) ^ (d / 2 - 1)) * (2 : ℝ) ^ (d / 2 - 1) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = c_band := div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne'
      _ ≤ ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ := hb

/-- Uniform large-frequency strip lower bound
$c_{\mathrm{hi}} \le \|1 - 2 T_c \mathcal{L}\{f\}(\sigma + i\omega)\|$
for $0 < \sigma \le \delta_0$, $|\omega| \ge 1$, and $d > 2$. -/
theorem one_sub_two_tc_laplace_auxF_strip_large_lower {d : ℝ} (hd2 : 2 < d) :
    ∃ c_hi > 0, ∃ δ₀ > 0, ∀ σ ∈ Set.Ioc (0 : ℝ) δ₀, ∀ ω : ℝ, 1 ≤ |ω| →
      c_hi ≤ ‖1 - 2 * (criticalTemp d : ℂ) *
        LaplaceTransform.laplaceTransform
          (auxF d) ((σ : ℂ) + Complex.I * (ω : ℂ))‖ := by
  obtain ⟨M, hM1, hlarge⟩ := one_sub_two_tc_laplace_auxF_large_z_lower hd2
  obtain ⟨c_band, hc_band, δ₀, hδ₀, hband⟩ :=
    one_sub_two_tc_laplace_auxF_band_lower hd2 (r₀ := 1) (M := M) one_pos hM1
  refine ⟨min c_band (1 / 2), lt_min hc_band (by norm_num), δ₀, hδ₀, fun σ hσ ω hω1 => ?_⟩
  by_cases hωM : |ω| ≤ M
  · exact (min_le_left _ _).trans (hband σ hσ ω hω1 hωM)
  · push Not at hωM
    have hnorm : M ≤ ‖(σ : ℂ) + Complex.I * (ω : ℂ)‖ := by
      have him : |ω| ≤ ‖(σ : ℂ) + Complex.I * (ω : ℂ)‖ := by
        simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re] using Complex.abs_im_le_norm ((σ : ℂ) + Complex.I * (ω : ℂ))
      linarith
    exact (min_le_right _ _).trans (hlarge _ (by simp [hσ.1]) hnorm)

/-- Analytic continuation of $\mathcal{L}\{g\}(z) = \mathcal{L}\{A\}(z) /
(1 - 2 T \mathcal{L}\{f\}(z))$ throughout $\{\mathrm{Re}(z) > 0\}$ for $0 \le T \le T_c(d)$
and $d > 2$. -/
theorem laplaceTransform_volterra_of_le_criticalTemp {d α T : ℝ} {g : ℝ → ℝ} (hd : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hT0 : 0 ≤ T) (hTc : T ≤ criticalTemp d)
    (hg : IsVolterraSol d α T g) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) (Set.Ioi 0) ∧
    LaplaceTransform.laplaceTransform g z =
      LaplaceTransform.laplaceTransform (auxA d α) z /
        (1 - 2 * (T : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) := by
  have hg_real_int : ∀ p : ℝ, 0 < p →
      IntegrableOn (fun t : ℝ => Real.exp (-p * t) * g t) (Set.Ioi 0) := fun p hp => by
    have hnn : 0 ≤ LaplaceTransform.realLaplaceTransform (auxF d) p :=
      setIntegral_nonneg measurableSet_Ioi fun t _ =>
        mul_nonneg (Real.exp_pos _).le (auxF_pos d t).le
    have hθ : 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p < 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) hnn).trans_lt <|
        (mul_lt_mul_of_pos_left (realLaplaceTransform_auxF_lt_momentF hd hp)
          (mul_pos two_pos (criticalTemp_pos hd))).trans_eq (two_tc_mul_momentF hd)
    exact integrableOn_exp_neg_mul_of_volterraSol (by linarith) hα1 hα0 hT0 hg hp hθ
  have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht =>
    (auxA_pos d hα1 hα0 t).le.trans (volterraSol_bounds (by linarith) hα1 hα0 hT0 hg ht).1
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
    (((isVolterraSol_def d α T g).mp hg).1.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have hz_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (g t : ℂ))
      (Set.Ioi 0) :=
    (hg_real_int z.re hz).mono'
      (((Continuous.cexp (continuous_const.mul
        Complex.continuous_ofReal)).continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg
          (hg_nn t ht.le)])
  have hg_exp_int : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |g t|) (Set.Ioi 0) := fun δ hδ =>
    ((hg_real_int (δ / 2) (by positivity)).const_mul (1 + 2 / δ)).mono'
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add continuous_id)).continuousOn.aestronglyMeasurable
          measurableSet_Ioi).mul hg_meas.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        have hlin : (δ / 2) * t ≤ Real.exp ((δ / 2) * t) := by
          linarith [Real.add_one_le_exp ((δ / 2) * t)]
        have hte : t * Real.exp (-(δ / 2) * t) ≤ 2 / δ := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          calc t = (2 / δ) * ((δ / 2) * t) := by field_simp [hδ.ne']
            _ ≤ (2 / δ) * Real.exp ((δ / 2) * t) := mul_le_mul_of_nonneg_left hlin (by positivity)
        have h1te : (1 + t) * Real.exp (-(δ / 2) * t) ≤ 1 + 2 / δ := by
          rw [add_mul, one_mul]
          exact add_le_add (Real.exp_le_one_iff.mpr (by nlinarith)) hte
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by linarith : 0 < 1 + t), abs_abs, abs_of_nonneg (hg_nn t ht.le)]
        calc Real.exp (-δ * t) * (1 + t) * g t
            = ((1 + t) * Real.exp (-(δ / 2) * t)) * (Real.exp (-(δ / 2) * t) * g t) := by
              rw [show -δ * t = -(δ / 2) * t + -(δ / 2) * t by ring, Real.exp_add]; ring
          _ ≤ (1 + 2 / δ) * (Real.exp (-(δ / 2) * t) * g t) :=
              mul_le_mul_of_nonneg_right h1te (mul_nonneg (Real.exp_pos _).le (hg_nn t ht.le)))
  have hden_ne : ∀ w : ℂ, 0 < w.re →
      1 - 2 * (T : ℂ) * LaplaceTransform.laplaceTransform (auxF d) w ≠ 0 := fun w hw => by
    have hbd : ‖2 * (T : ℂ) * LaplaceTransform.laplaceTransform (auxF d) w‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hT0]
      have hnn : 0 ≤ LaplaceTransform.realLaplaceTransform (auxF d) w.re :=
        setIntegral_nonneg measurableSet_Ioi fun t _ =>
          mul_nonneg (Real.exp_pos _).le (auxF_pos d t).le
      calc 2 * T * ‖LaplaceTransform.laplaceTransform (auxF d) w‖
          ≤ 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) w.re :=
            mul_le_mul_of_nonneg_left (norm_laplace_auxF_le_real hd hw) (by positivity)
        _ ≤ 2 * criticalTemp d * LaplaceTransform.realLaplaceTransform (auxF d) w.re :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ < 2 * criticalTemp d * momentF d 0 :=
            mul_lt_mul_of_pos_left (realLaplaceTransform_auxF_lt_momentF hd hw)
              (mul_pos two_pos (criticalTemp_pos hd))
        _ = 1 := two_tc_mul_momentF hd
    intro h0
    have heq : 2 * (T : ℂ) * LaplaceTransform.laplaceTransform (auxF d) w = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hbd; exact lt_irrefl 1 hbd
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hlhs_diff : DifferentiableOn ℂ (LaplaceTransform.laplaceTransform g) U := fun w hw =>
    ((hasDerivAt_integral_cexp_neg_mul hg_meas hg_exp_int hw).congr_of_eventuallyEq
      (Eventually.of_forall fun u =>
        (LaplaceTransform.laplaceTransform_def g u).symm)).differentiableAt.differentiableWithinAt
  have hrhs_diff : DifferentiableOn ℂ (fun w : ℂ =>
      LaplaceTransform.laplaceTransform (auxA d α) w /
        (1 - 2 * (T : ℂ) * LaplaceTransform.laplaceTransform (auxF d) w)) U :=
    (differentiableOn_laplaceTransform_auxA (by linarith) hα1 hα0).div
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const _).mul (differentiableOn_laplaceTransform_auxF (by linarith))))
      (fun w hw => hden_ne w hw)
  have heq_real : ∀ x : ℝ, 0 < x →
      LaplaceTransform.laplaceTransform g (x : ℂ) =
        LaplaceTransform.laplaceTransform (auxA d α) (x : ℂ) /
          (1 - 2 * (T : ℂ) * LaplaceTransform.laplaceTransform (auxF d) (x : ℂ)) := fun x hx => by
    rw [LaplaceTransform.laplaceTransform_ofReal, LaplaceTransform.laplaceTransform_ofReal,
      LaplaceTransform.laplaceTransform_ofReal,
      realLaplaceTransform_volterra_of_le_criticalTemp hd hα1 hα0 hT0 hTc hg hx]
    push_cast; rfl
  have heqOn := ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr
      hlhs_diff).eqOn_of_preconnected_of_frequently_eq
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr hrhs_diff)
    isPreconnected_rightHalfPlane (by simp)
    (mem_rightHalfPlane_frequently_ofReal.mono fun w ⟨x, hx, hwx⟩ => hwx ▸ heq_real x hx)
  exact ⟨hz_int, heqOn hz⟩

end Papers.arxiv_2305_18155

end
