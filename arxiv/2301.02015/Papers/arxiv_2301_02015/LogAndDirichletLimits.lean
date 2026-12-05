module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.DirichletKernel
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Logarithmic and Riemann–Lebesgue Dirichlet Oscillatory Limits

Logarithmic oscillatory limits (`\eqref{Jsub6}`), radial projection limits (`\eqref{R3lim}`–
`\eqref{R4lim}`), and Riemann–Lebesgue Dirichlet limits (`\eqref{Jsub2}`) for `arXiv:2301.02015`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{R3lim}`–`\eqref{R4lim}`,
  `\eqref{Jsub2}`, `\eqref{Jsub6}`.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped Topology

/-! ### 1. Shared Integral & Asymptotic Helpers -/

private lemma integrableOn_Icc_of_bound {f : ℝ → ℝ} {R M : ℝ} (hf : Measurable f)
    (hM : ∀ u ∈ Set.Icc (-R) R, |f u| ≤ M) : IntegrableOn f (Set.Icc (-R) R) volume :=
  (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M)).mono'
    hf.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs]; exact hM u hu)

private lemma integrableOn_Icc_abs_add_inv {a : ℝ} (ha : 0 < a) (R : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (|u| + a)⁻¹) (Set.Icc (-R) R) volume :=
  ((continuous_abs.add continuous_const).inv₀
    fun u ↦ (add_pos_of_nonneg_of_pos (abs_nonneg u) ha).ne').continuousOn.integrableOn_Icc

private lemma integral_Icc_even {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntegrableOn f (Set.Icc (-R) R) volume) (heven : ∀ u, f (-u) = f u) :
    ∫ u in Set.Icc (-R) R, f u = 2 * ∫ u in Set.Icc 0 R, f u := by
  have hi (a b : ℝ) (ha : -R ≤ a) (hb : b ≤ R) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)))
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-R) 0 le_rfl hR (by linarith))
      (hi 0 R (by linarith) le_rfl hR)]
  have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := f)
  rw [neg_zero] at hc
  have hl : ∫ u in (-R)..0, f u = ∫ u in (0 : ℝ)..R, f u := by
    rw [← hc]; exact intervalIntegral.integral_congr fun u _ ↦ heven u
  rw [hl, ← two_mul, intervalIntegral.integral_of_le hR, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma floor_toNat_cast {a : ℝ} (ha : 0 ≤ a) : (⌊a⌋.toNat : ℝ) = (⌊a⌋ : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha)

private lemma floor_mul_div_bounds {x lam : ℝ} (hx : 0 < x) (hlam : 0 < lam) :
    0 ≤ (⌊lam * x⌋.toNat : ℝ) / lam ∧ (⌊lam * x⌋.toNat : ℝ) / lam ≤ x :=
  ⟨by positivity, by
    rw [floor_toNat_cast (mul_nonneg hlam.le hx.le), div_le_iff₀ hlam]
    linarith [Int.floor_le (lam * x), mul_comm x lam]⟩

private lemma tendsto_floor_mul_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun lam : ℝ ↦ (⌊lam * x⌋.toNat : ℝ) / lam) atTop (𝓝 x) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := x)).sub tendsto_inv_atTop_zero) tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        rw [floor_toNat_cast (mul_nonneg hlam.le hx.le), le_div_iff₀ hlam]
        nlinarith [Int.sub_one_lt_floor (lam * x), mul_inv_cancel₀ hlam.ne'])
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        exact (floor_mul_div_bounds hx hlam).2)

private lemma tendsto_div_log_one_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * Real.log (1 + lam ^ b * a)) atTop (𝓝 b) := by
  have hsc {c lam : ℝ} (hl : 1 < lam) (hc : 0 < c) :
      (Real.log lam)⁻¹ * Real.log (lam ^ b * c) = b + (Real.log lam)⁻¹ * Real.log c := by
    rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) b).ne' hc.ne', Real.log_rpow (by linarith),
      mul_add, ← mul_assoc, mul_comm (Real.log lam)⁻¹ b, mul_assoc,
      inv_mul_cancel₀ (Real.log_pos hl).ne', mul_one]
  have ht (c : ℝ) : Tendsto (fun lam : ℝ ↦ b + (Real.log lam)⁻¹ * c) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht (Real.log a)) (ht (Real.log (2 * a))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    simpa [hsc hlam ha] using mul_le_mul_of_nonneg_left (Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos (by linarith) b) ha) (by linarith : lam ^ b * a ≤ 1 + _))
      (inv_nonneg.mpr (Real.log_pos hlam).le)
  · filter_upwards [eventually_gt_atTop (max 1 (a⁻¹ ^ (1 / b)))] with lam hlam
    have h1l : 1 < lam := (max_lt_iff.mp hlam).1
    have hp := Real.rpow_lt_rpow (by positivity) (max_lt_iff.mp hlam).2 hb
    rw [← Real.rpow_mul (inv_pos.mpr ha).le, one_div_mul_cancel hb.ne', Real.rpow_one] at hp
    have hge1 : 1 ≤ lam ^ b * a := ((inv_lt_iff_one_lt_mul₀ ha).mp hp).le
    simpa [hsc h1l (by positivity : 0 < 2 * a)] using mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith : 1 + lam ^ b * a ≤ lam ^ b * (2 * a)))
      (inv_nonneg.mpr (Real.log_pos h1l).le)

private lemma one_sub_cos_eq_two_sin_sq (t : ℝ) : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have := Real.sin_sq_eq_half_sub (t / 2); rw [show 2 * (t / 2) = t by ring] at this; linarith

private lemma re_one_sub_exp_pair (x y u : ℝ) :
    ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
      (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))).re =
      (1 - Real.cos (x * u)) + (1 - Real.cos (y * u)) - (1 - Real.cos ((x - y) * u)) := by
  have h1 : Complex.I * (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : -Complex.I * (y : ℂ) * (u : ℂ) = ((-(y * u) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hexp : (1 - Complex.exp (((x * u : ℝ) : ℂ) * Complex.I)) *
      (1 - Complex.exp (((-(y * u) : ℝ) : ℂ) * Complex.I)) =
      1 - Complex.exp (((-(y * u) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((x * u : ℝ) : ℂ) * Complex.I) +
        Complex.exp ((((x - y) * u : ℝ) : ℂ) * Complex.I) := by
    rw [show (((x - y) * u : ℝ) : ℂ) * Complex.I =
      ((x * u : ℝ) : ℂ) * Complex.I + ((-(y * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    ring
  rw [h1, h2, hexp]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg]
  ring

private lemma normSq_one_sub_exp_I_mul_eq (v : ℝ) :
    Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) = 4 * Real.sin (v / 2) ^ 2 := by
  rw [mul_comm, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_I_im, zero_sub]
  nlinarith [Real.sin_sq_add_cos_sq v, one_sub_cos_eq_two_sin_sq v]

/-! ### 2. Logarithmic Oscillatory Integrals (`\eqref{Jsub6}`) -/

private lemma integrableOn_one_sub_cos_div_Icc (a b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.cos (a * u)) / u) (Set.Icc 0 b) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine (by fun_prop : Continuous (fun u : ℝ ↦
    a * Real.sin (a * u / 2) * Real.sinc (a * u / 2))).continuousOn.intervalIntegrable.congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with u hu
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero ha hu) two_ne_zero),
      one_sub_cos_eq_two_sin_sq]; field_simp [hu]

private lemma abs_integral_one_sub_cos_div_sub_log_le {M : ℝ} (hM : 1 ≤ M) :
    |(∫ t in (0 : ℝ)..M, (1 - Real.cos t) / t) - Real.log M| ≤
      |∫ t in (0 : ℝ)..1, (1 - Real.cos t) / t| + 3 := by
  have hp : ∀ t ∈ Set.uIcc (1 : ℝ) M, t ≠ 0 := fun t ht ↦ by
    rw [Set.uIcc_of_le hM] at ht; linarith [ht.1]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hasDerivAt_inv (hp t ht)) (fun t _ ↦ Real.hasDerivAt_sin t)
    (ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_pow 2)
      fun t ht ↦ pow_ne_zero 2 (hp t ht))).intervalIntegrable
    Real.continuous_cos.continuousOn.intervalIntegrable
  have hcos_bd : |∫ t in (1 : ℝ)..M, t⁻¹ * Real.cos t| ≤ 3 := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le hM
      (f := fun t : ℝ ↦ -(t ^ 2)⁻¹ * Real.sin t) (g := fun t : ℝ ↦ t ^ (-2 : ℝ)) (by
        filter_upwards with t ht; have htp : 0 < t := lt_trans zero_lt_one ht.1
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos htp),
          Real.rpow_neg htp.le, Real.rpow_two]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg t)) (Real.abs_sin_le_one t))
      ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hp t ht)).intervalIntegrable
        (μ := volume))
    have hpow := integral_rpow (r := (-2 : ℝ)) (a := 1) (b := M)
      (Or.inr ⟨by norm_num, fun h ↦ hp 0 h rfl⟩)
    rw [show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one, Real.one_rpow, Real.norm_eq_abs] at *
    rw [hpow] at hn
    have h_bd : |∫ t in (1 : ℝ)..M, -(t ^ 2)⁻¹ * Real.sin t| ≤ 1 := by
      have : 0 ≤ M⁻¹ := by positivity
      linarith [show (M⁻¹ - 1) / -1 = 1 - M⁻¹ by ring]
    have hb1 : |M⁻¹ * Real.sin M| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [Real.abs_sin_le_one M, inv_le_one_of_one_le₀ hM, abs_nonneg (Real.sin M)]
    have hb2 : |(1 : ℝ)⁻¹ * Real.sin 1| ≤ 1 := by simpa using Real.abs_sin_le_one 1
    rw [hibp]; linarith [abs_sub (M⁻¹ * Real.sin M - 1⁻¹ * Real.sin 1)
      (∫ t in (1 : ℝ)..M, -(t ^ 2)⁻¹ * Real.sin t), abs_sub (M⁻¹ * Real.sin M) (1⁻¹ * Real.sin 1)]
  have h_01 : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.cos t) / t) volume 0 1 := by
    simpa using (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_one_sub_cos_div_Icc 1 1 zero_le_one).mono_set Set.Ioc_subset_Icc_self)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 M :=
    (ContinuousOn.inv₀ continuousOn_id hp).intervalIntegrable
  have h2 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ * Real.cos t) volume 1 M :=
    ((ContinuousOn.inv₀ continuousOn_id hp).mul
      Real.continuous_cos.continuousOn).intervalIntegrable
  have h_split : ∫ t in (0 : ℝ)..M, (1 - Real.cos t) / t =
      (∫ t in (0 : ℝ)..1, (1 - Real.cos t) / t) +
        (Real.log M - ∫ t in (1 : ℝ)..M, t⁻¹ * Real.cos t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h_01 ((ContinuousOn.div
      (continuous_const.sub Real.continuous_cos).continuousOn
      continuousOn_id hp).intervalIntegrable)]
    congr 1; rw [show ∫ t in (1 : ℝ)..M, (1 - Real.cos t) / t =
      (∫ t in (1 : ℝ)..M, t⁻¹) - ∫ t in (1 : ℝ)..M, t⁻¹ * Real.cos t by
        rw [← intervalIntegral.integral_sub h1 h2]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring,
      integral_inv_of_pos zero_lt_one (by linarith), div_one]
  rw [h_split, show (∫ t in (0 : ℝ)..1, (1 - Real.cos t) / t) +
      (Real.log M - ∫ t in (1 : ℝ)..M, t⁻¹ * Real.cos t) - Real.log M =
      (∫ t in (0 : ℝ)..1, (1 - Real.cos t) / t) - ∫ t in (1 : ℝ)..M, t⁻¹ * Real.cos t by ring]
  exact (abs_sub _ _).trans (add_le_add le_rfl hcos_bd)

private lemma tendsto_log_one_sub_cos_div_of_tendsto {a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u in Set.Icc (0 : ℝ) (lam * Real.pi), (1 - Real.cos (a lam * u)) / u) atTop (𝓝 1) := by
  let C₀ : ℝ := ∫ t in (0 : ℝ)..1, (1 - Real.cos t) / t
  have ha_pos : ∀ᶠ lam : ℝ in atTop, a₀ / 2 < a lam :=
    ha.eventually (eventually_gt_nhds (by linarith))
  have h_log_t : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * Real.log (a lam * lam * Real.pi))
      atTop (𝓝 1) := by
    have h1 := ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul
      ((Real.continuousAt_log (mul_pos ha₀ Real.pi_pos).ne').tendsto.comp
        (ha.mul_const Real.pi))).add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_mul, zero_add] at h1; refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), ha_pos] with lam hlam ha_lo
    have ha_lam : 0 < a lam := lt_trans (by positivity) ha_lo
    simp only [Function.comp_apply]
    rw [show a lam * lam * Real.pi = (a lam * Real.pi) * lam by ring,
      Real.log_mul (mul_pos ha_lam Real.pi_pos).ne' (by linarith), mul_add,
      inv_mul_cancel₀ (Real.log_pos hlam).ne', add_comm]
  have h_err : Tendsto (fun lam : ℝ ↦ ((Real.log lam)⁻¹ *
      ∫ u in Set.Icc (0 : ℝ) (lam * Real.pi), (1 - Real.cos (a lam * u)) / u) -
      (Real.log lam)⁻¹ * Real.log (a lam * lam * Real.pi)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (|C₀| + 3))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (max 1 ((a₀ / 2 * Real.pi)⁻¹)), ha_pos] with
      lam hlam ha_lo
    have hlog := Real.log_pos (max_lt_iff.mp hlam).1
    have ha_lam : 0 < a lam := lt_trans (by positivity) ha_lo
    have hR1 : 1 ≤ a lam * lam * Real.pi := by
      have hgt := (inv_lt_iff_one_lt_mul₀ (by positivity)).mp (max_lt_iff.mp hlam).2
      nlinarith [Real.pi_pos]
    have h_subst : ∫ u in Set.Icc (0 : ℝ) (lam * Real.pi), (1 - Real.cos (a lam * u)) / u =
        ∫ t in (0 : ℝ)..(a lam * lam * Real.pi), (1 - Real.cos t) / t := by
      have hc := intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ (1 - Real.cos t) / t)
        ha_lam.ne' (a := (0 : ℝ)) (b := lam * Real.pi)
      have heq : ∫ u in (0 : ℝ)..(lam * Real.pi), (1 - Real.cos (a lam * u)) / (a lam * u) =
          (a lam)⁻¹ * ∫ u in (0 : ℝ)..(lam * Real.pi), (1 - Real.cos (a lam * u)) / u := by
        simp_rw [div_mul_eq_div_div, div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (mul_nonneg (by linarith [(max_lt_iff.mp hlam).1])
          Real.pi_pos.le)]
      rw [heq, mul_zero, smul_eq_mul, ← mul_assoc] at hc
      exact mul_left_cancel₀ (inv_ne_zero ha_lam.ne') hc
    rw [h_subst, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hlog), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_integral_one_sub_cos_div_sub_log_le hR1)
      (inv_nonneg.mpr hlog.le)
  simpa using h_err.add h_log_t

private lemma tendsto_log_oscillatory_of_tendsto {xFun yFun : ℝ → ℝ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hx_t : Tendsto xFun atTop (𝓝 x)) (hy_t : Tendsto yFun atTop (𝓝 y))
    (h_eq_zero : x = y → ∀ᶠ lam : ℝ in atTop, xFun lam = yFun lam) :
    Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u in Set.Icc (0 : ℝ) (lam * Real.pi),
        (((1 - Complex.exp (Complex.I * (xFun lam : ℂ) * (u : ℂ))) *
          (1 - Complex.exp (-Complex.I * (yFun lam : ℂ) * (u : ℂ)))).re / u))
      atTop (𝓝 (if x = y then 2 else 1)) := by
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    have hlim := (tendsto_log_one_sub_cos_div_of_tendsto hx hx_t).const_mul 2
    rw [mul_one] at hlim; refine hlim.congr' ?_
    filter_upwards [h_eq_zero rfl] with lam heq
    rw [← mul_assoc, mul_comm 2 (Real.log lam)⁻¹, mul_assoc, ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [heq, re_one_sub_exp_pair, sub_self, zero_mul, Real.cos_zero, sub_self, sub_zero]; ring
  · simp only [hxy, ↓reduceIte]
    have hlim := ((tendsto_log_one_sub_cos_div_of_tendsto hx hx_t).add
      (tendsto_log_one_sub_cos_div_of_tendsto hy hy_t)).sub
      (tendsto_log_one_sub_cos_div_of_tendsto (abs_pos.mpr (sub_ne_zero.mpr hxy))
        ((continuous_abs.tendsto _).comp (hx_t.sub hy_t)))
    norm_num at hlim; refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hb : 0 ≤ lam * Real.pi := mul_nonneg hlam.le Real.pi_pos.le
    have hx_i := integrableOn_one_sub_cos_div_Icc (xFun lam) (lam * Real.pi) hb
    have hy_i := integrableOn_one_sub_cos_div_Icc (yFun lam) (lam * Real.pi) hb
    have hxy_i := integrableOn_one_sub_cos_div_Icc |xFun lam - yFun lam| (lam * Real.pi) hb
    have h1 := integral_add hx_i hy_i; have h2 := integral_sub (hx_i.add hy_i) hxy_i
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2; rw [← mul_add, ← mul_sub, ← h1, ← h2]
    congr 1; refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    have hca : Real.cos (|xFun lam - yFun lam| * u) = Real.cos ((xFun lam - yFun lam) * u) := by
      rcases le_total 0 (xFun lam - yFun lam) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
    rw [re_one_sub_exp_pair, hca]; ring

/-- Logarithmic oscillatory integral limit `\eqref{Jsub6}`: for $x, y > 0$,
$(\log \lambda)^{-1} \int_0^{\lambda \pi}
  \mathrm{Re}((1 - e^{\mathrm{i} x u})(1 - e^{-\mathrm{i} y u})) u^{-1} \, \mathrm{d}u
  \to 1 + \mathbf{1}_{\{x = y\}}$. -/
theorem tendsto_log_oscillatory_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u in Set.Icc (0 : ℝ) (lam * Real.pi),
        (((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
          (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))).re / u))
      atTop (𝓝 (if x = y then 2 else 1)) :=
  tendsto_log_oscillatory_of_tendsto hx hy tendsto_const_nhds tendsto_const_nhds
    (fun h ↦ Eventually.of_forall fun _ ↦ h)

/-! ### 3. Riemann–Lebesgue and Dirichlet Pair Limits (`\eqref{Jsub2}`) -/

private lemma tendsto_cocompact_int_of_norm_gt {f : ℝ → ℤ}
    (hf : ∀ R : ℝ, ∀ᶠ lam : ℝ in atTop, R < |(f lam : ℝ)|) : Tendsto f atTop (cocompact ℤ) := by
  rw [tendsto_def]; intro S hS; rcases mem_cocompact.mp hS with ⟨K, hK, hKS⟩
  rcases hK.isBounded.exists_pos_norm_le with ⟨R, _, hR⟩
  filter_upwards [hf R] with lam hlam
  exact hKS fun hm ↦ by
    have hnorm : |(f lam : ℝ)| ≤ R := by simpa [Int.norm_eq_abs] using hR _ hm
    linarith

/-- Riemann–Lebesgue lemma on $[-\pi, \pi]$ for cosine Fourier coefficients (`\eqref{Jsub2}`). -/
theorem tendsto_riemann_lebesgue_Icc_pi {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume) :
    Tendsto (fun k : ℤ ↦ ∫ v in Set.Icc (-Real.pi) Real.pi, g v * Real.cos ((k : ℝ) * v))
      (cocompact ℤ) (𝓝 0) := by
  let G : ℝ → ℂ := (Set.Icc (-Real.pi) Real.pi).indicator (fun v ↦ (g v : ℂ))
  have hw_t : Tendsto (fun k : ℤ ↦ -(k : ℝ) / (2 * Real.pi)) (cocompact ℤ) (cocompact ℝ) := by
    rw [tendsto_def]; intro S hS; rcases mem_cocompact.mp hS with ⟨K, hK, hKS⟩
    rcases hK.isBounded.exists_pos_norm_le with ⟨R, _, hR⟩; let M : ℤ := ⌈R * (2 * Real.pi)⌉
    filter_upwards [(Set.finite_Icc (-M) M).isCompact.compl_mem_cocompact] with k hk
    refine hKS fun hkK ↦ hk ?_; have hnorm := hR _ hkK
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      div_le_iff₀ (by positivity : 0 < 2 * Real.pi)] at hnorm
    have hp := abs_le.mp (le_trans hnorm (Int.le_ceil _))
    exact ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hre : Tendsto (fun k : ℤ ↦
      (∫ v : ℝ, Real.fourierChar (-(v * (-(k : ℝ) / (2 * Real.pi)))) • G v).re)
      (cocompact ℤ) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.reCLM.continuous.tendsto 0).comp
      ((Real.tendsto_integral_exp_smul_cocompact G).comp hw_t)
  refine hre.congr fun k ↦ ?_
  have hcongr : ∀ v : ℝ, Real.fourierChar (-(v * (-(k : ℝ) / (2 * Real.pi)))) • G v =
      (Set.Icc (-Real.pi) Real.pi).indicator
        (fun w : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (w : ℂ)) * (g w : ℂ)) v := fun v ↦ by
    by_cases hv : v ∈ Set.Icc (-Real.pi) Real.pi
    · simp only [G, Set.indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply']
      congr 1; push_cast
      field_simp [mul_ne_zero (two_ne_zero' ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    · simp [G, hv]
  have h_int : IntegrableOn (fun v : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * (g v : ℂ))
      (Set.Icc (-Real.pi) Real.pi) volume :=
    hg.norm.mono' ((Complex.continuous_exp.comp (by fun_prop :
      Continuous fun v : ℝ ↦ Complex.I * (k : ℂ) * (v : ℂ))).aestronglyMeasurable.mul
      hg.ofReal.aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ by simp [Complex.norm_exp, Complex.norm_real])
  rw [show (fun v : ℝ ↦ Real.fourierChar (-(v * (-(k : ℝ) / (2 * Real.pi)))) • G v) = _ from
      funext hcongr,
    integral_indicator measurableSet_Icc, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm h_int]
  refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
  rw [Complex.reCLM_apply, Complex.mul_re,
    show Complex.I * (k : ℂ) * (v : ℂ) = (((k : ℝ) * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; simp [mul_comm]

private lemma integrableOn_mul_cos_Icc {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Icc (-Real.pi) Real.pi) volume) (r : ℝ) :
    IntegrableOn (fun v : ℝ ↦ h v * Real.cos (r * v)) (Set.Icc (-Real.pi) Real.pi) volume :=
  hh.norm.mono' (hh.aestronglyMeasurable.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

/-- Weighted Dirichlet oscillatory limit `\eqref{Jsub2}`: for $h \in L^1([-\pi, \pi])$,
$\gamma > 0$, and $x, y > 0$,
$\int_{-\pi}^\pi h(v) \mathrm{Re}((1 - e^{\mathrm{i} \lfloor \lambda^\gamma x \rfloor v})
  (1 - e^{-\mathrm{i} \lfloor \lambda^\gamma y \rfloor v})) \, \mathrm{d}v
  \to (1 + \mathbf{1}_{\{x = y\}}) \int_{-\pi}^\pi h(v) \, \mathrm{d}v$. -/
theorem tendsto_dirichlet_weighted_integral {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Icc (-Real.pi) Real.pi) volume)
    {gamma x y : ℝ} (hgamma : 0 < gamma) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun lam : ℝ ↦ ∫ v in Set.Icc (-Real.pi) Real.pi,
      h v * ((1 - Complex.exp (Complex.I * (⌊lam ^ gamma * x⌋.toNat : ℂ) * (v : ℂ))) *
        (1 - Complex.exp (-Complex.I * (⌊lam ^ gamma * y⌋.toNat : ℂ) * (v : ℂ)))).re)
      atTop (𝓝 ((if x = y then 2 else 1) * ∫ v in Set.Icc (-Real.pi) Real.pi, h v)) := by
  have h_nat {z : ℝ} (hz : 0 < z) :
      Tendsto (fun lam : ℝ ↦ (⌊lam ^ gamma * z⌋.toNat : ℤ)) atTop (cocompact ℤ) := by
    refine tendsto_cocompact_int_of_norm_gt fun R ↦ ?_
    filter_upwards [((tendsto_rpow_atTop hgamma).atTop_mul_const hz).eventually
      (eventually_gt_atTop (max R 0 + 1)), eventually_gt_atTop (0 : ℝ)] with lam hlam hlp
    have hnn : 0 ≤ lam ^ gamma * z := mul_nonneg (Real.rpow_nonneg hlp.le gamma) hz.le
    have hc : ((⌊lam ^ gamma * z⌋.toNat : ℤ) : ℝ) = (⌊lam ^ gamma * z⌋ : ℝ) := by
      rw [Int.cast_natCast, floor_toNat_cast hnn]
    rw [hc, abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hnn)]
    linarith [Int.sub_one_lt_floor (lam ^ gamma * z), le_max_left R 0]
  have h_diff : Tendsto (fun lam : ℝ ↦ ∫ v in Set.Icc (-Real.pi) Real.pi, h v * Real.cos
        (((⌊lam ^ gamma * x⌋.toNat : ℤ) - (⌊lam ^ gamma * y⌋.toNat : ℤ) : ℤ) * v))
      atTop (𝓝 (if x = y then ∫ v in Set.Icc (-Real.pi) Real.pi, h v else 0)) := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      refine (tendsto_riemann_lebesgue_Icc_pi hh).comp (tendsto_cocompact_int_of_norm_gt fun R ↦ ?_)
      filter_upwards [((tendsto_rpow_atTop hgamma).atTop_mul_const
        (abs_pos.mpr (sub_ne_zero.mpr hxy))).eventually (eventually_gt_atTop (R + 2)),
        eventually_gt_atTop (0 : ℝ)] with lam hlam hlp
      have hc (z : ℝ) (hz : 0 < z) :
          ((⌊lam ^ gamma * z⌋.toNat : ℤ) : ℝ) = (⌊lam ^ gamma * z⌋ : ℝ) := by
        rw [Int.cast_natCast, floor_toNat_cast (mul_nonneg (Real.rpow_nonneg hlp.le gamma) hz.le)]
      rw [Int.cast_sub, hc x hx, hc y hy]
      have hlo : -(|(⌊lam ^ gamma * x⌋ : ℝ) - ⌊lam ^ gamma * y⌋| + 2) ≤ lam ^ gamma * (x - y) := by
        linarith [Int.sub_one_lt_floor (lam ^ gamma * y), Int.floor_le (lam ^ gamma * x),
          neg_le_abs ((⌊lam ^ gamma * x⌋ : ℝ) - ⌊lam ^ gamma * y⌋)]
      have hhi : lam ^ gamma * (x - y) ≤ |(⌊lam ^ gamma * x⌋ : ℝ) - ⌊lam ^ gamma * y⌋| + 2 := by
        linarith [Int.sub_one_lt_floor (lam ^ gamma * x), Int.floor_le (lam ^ gamma * y),
          le_abs_self ((⌊lam ^ gamma * x⌋ : ℝ) - ⌊lam ^ gamma * y⌋)]
      have htri : lam ^ gamma * |x - y| ≤ |(⌊lam ^ gamma * x⌋ : ℝ) - ⌊lam ^ gamma * y⌋| + 2 := by
        conv_lhs => rw [← abs_of_pos (Real.rpow_pos_of_pos hlp gamma), ← abs_mul]
        exact abs_le.mpr ⟨hlo, hhi⟩
      linarith
  have hcomb := ((tendsto_const_nhds (x := ∫ v in Set.Icc (-Real.pi) Real.pi, h v)).sub
    ((tendsto_riemann_lebesgue_Icc_pi hh).comp (h_nat hx))).sub
    ((tendsto_riemann_lebesgue_Icc_pi hh).comp (h_nat hy)) |>.add h_diff
  rw [show ((∫ v in Set.Icc (-Real.pi) Real.pi, h v) - 0 - 0 +
      if x = y then ∫ v in Set.Icc (-Real.pi) Real.pi, h v else 0) =
      (if x = y then 2 else 1) * ∫ v in Set.Icc (-Real.pi) Real.pi, h v by
    by_cases hxy : x = y <;> simp [hxy]; ring] at hcomb
  refine hcomb.congr' ?_; filter_upwards with lam
  simp only [Function.comp_def, Int.cast_sub, Int.cast_natCast]
  have h1 := integrableOn_mul_cos_Icc hh (⌊lam ^ gamma * x⌋.toNat : ℝ)
  have h2 := integrableOn_mul_cos_Icc hh (⌊lam ^ gamma * y⌋.toNat : ℝ)
  have h3 := integrableOn_mul_cos_Icc hh
    ((⌊lam ^ gamma * x⌋.toNat : ℝ) - (⌊lam ^ gamma * y⌋.toNat : ℝ))
  have hs1 := integral_sub hh h1; have hs2 := integral_sub (hh.sub h1) h2
  have ha3 := integral_add ((hh.sub h1).sub h2) h3
  dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 ha3; rw [← hs1, ← hs2, ← ha3]
  refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
  simp_rw [← Complex.ofReal_natCast]; rw [re_one_sub_exp_pair]; ring

private lemma dirichletSum_mul_conj_eq {n m : ℕ} {v : ℝ} (hv : v ∈ Set.Icc (-Real.pi) Real.pi)
    (hv0 : v ≠ 0) :
    (dirichletSum n v * starRingEnd ℂ (dirichletSum m v)).re =
      ((1 - Complex.exp (Complex.I * (n : ℂ) * (v : ℂ))) *
        (1 - Complex.exp (-Complex.I * (m : ℂ) * (v : ℂ)))).re /
        Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) := by
  have hfac (k : ℕ) : Complex.exp (Complex.I * (v : ℂ)) -
      Complex.exp (Complex.I * ((k : ℂ) + 1) * (v : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ)) * (1 - Complex.exp (Complex.I * (k : ℂ) * (v : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  have hce : starRingEnd ℂ (Complex.exp (Complex.I * (v : ℂ))) =
      Complex.exp (-Complex.I * (v : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hcm : starRingEnd ℂ (1 - Complex.exp (Complex.I * (m : ℂ) * (v : ℂ))) =
      1 - Complex.exp (-Complex.I * (m : ℂ) * (v : ℂ)) := by
    rw [map_sub, map_one, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, map_natCast,
      Complex.conj_ofReal, neg_mul]
  rw [dirichletSum_eq_div n hv hv0, dirichletSum_eq_div m hv hv0, hfac n, hfac m, map_div₀, map_mul,
    hce, hcm, div_mul_div_comm, mul_mul_mul_comm, ← Complex.exp_add,
    show Complex.I * (v : ℂ) + -Complex.I * (v : ℂ) = 0 by ring, Complex.exp_zero, one_mul,
    Complex.mul_conj, Complex.div_ofReal_re]

/-- Weighted Dirichlet-sum Riemann–Lebesgue limit (`\eqref{Jsub2}`): for $h$ such that
$h(v) / |1 - e^{\mathrm{i} v}|^2 \in L^1([-\pi, \pi])$, $\gamma > 0$, and $x, y > 0$,
$\int_{-\pi}^\pi h(v) \mathrm{Re}(D_{\lfloor \lambda^\gamma x \rfloor}(v)
  \overline{D_{\lfloor \lambda^\gamma y \rfloor}(v)}) \, \mathrm{d}v
  \to (1 + \mathbf{1}_{\{x = y\}}) \int_{-\pi}^\pi h(v) |1 - e^{\mathrm{i} v}|^{-2} \,
  \mathrm{d}v$. -/
theorem tendsto_dirichlet_pair_riemann_lebesgue {h : ℝ → ℝ}
    (hh_div : IntegrableOn
      (fun v : ℝ ↦ h v / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))))
      (Set.Icc (-Real.pi) Real.pi) volume)
    {gamma x y : ℝ} (hgamma : 0 < gamma) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun lam : ℝ ↦ ∫ v in Set.Icc (-Real.pi) Real.pi,
      h v * (dirichletSum ⌊lam ^ gamma * x⌋.toNat v *
        starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y⌋.toNat v)).re)
      atTop (𝓝 ((if x = y then 2 else 1) * ∫ v in Set.Icc (-Real.pi) Real.pi,
        h v / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))))) := by
  refine (tendsto_dirichlet_weighted_integral hh_div hgamma hx hy).congr fun lam ↦ ?_
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with v hv0 hv
  rw [dirichletSum_mul_conj_eq hv hv0]; ring

/-! ### 4. Radial Projection and Logarithmic Axis Limits (`\eqref{R3lim}`, `\eqref{R4lim}`) -/

/-- Closed-form logarithmic integral for $(|u| + a)^{-1}$ on $[-R, R]$:
$\int_{-R}^R (|u| + a)^{-1} \, \mathrm{d}u = 2 \log(1 + R / a)$ for $a > 0$, $R \ge 0$. -/
theorem integral_Icc_abs_add_inv {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ∫ u in Set.Icc (-R) R, (|u| + a)⁻¹ = 2 * Real.log (1 + R / a) := by
  rw [integral_Icc_even hR (integrableOn_Icc_abs_add_inv ha R) (fun u ↦ by simp),
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hR]
  have h1 : ∫ u in (0 : ℝ)..R, (|u| + a)⁻¹ = ∫ u in (0 : ℝ)..R, (u + a)⁻¹ :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hR, Set.mem_Icc] at hu; rw [abs_of_nonneg hu.1]
  rw [h1, intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t⁻¹) a, zero_add, add_comm R a,
    integral_inv_of_pos ha (by linarith), show (a + R) / a = 1 + R / a by field_simp [ha.ne']]

private lemma abs_integral_Icc_le_log_add {f : ℝ → ℝ} {R a c₁ c₂ R₀ : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hc₂ : 0 ≤ c₂)
    (hbd : ∀ᵐ u ∂volume.restrict (Set.Icc (-R) R),
      |f u| ≤ c₁ * (|u| + a)⁻¹ + c₂ * (Set.Icc (-R₀) R₀).indicator (fun _ ↦ (1 : ℝ)) u) :
    |∫ u in Set.Icc (-R) R, f u| ≤ c₁ * (2 * Real.log (1 + R / a)) + 2 * c₂ * max R₀ 0 := by
  have hi1 : IntegrableOn (fun u : ℝ ↦ c₁ * (|u| + a)⁻¹) (Set.Icc (-R) R) volume :=
    (integrableOn_Icc_abs_add_inv ha R).const_mul c₁
  have hi2 : Integrable (fun u : ℝ ↦ c₂ * (Set.Icc (-max R₀ 0) (max R₀ 0)).indicator
      (fun _ ↦ (1 : ℝ)) u) volume :=
    ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc).const_mul c₂
  have hn := norm_integral_le_of_norm_le (hi1.add hi2.integrableOn) (by
    filter_upwards [hbd] with u hu; rw [Real.norm_eq_abs]
    exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Set.indicator_le_indicator_of_subset (Set.Icc_subset_Icc (neg_le_neg (le_max_left _ _))
        (le_max_left _ _)) (fun _ ↦ zero_le_one) u) hc₂)))
  have hi2_le : ∫ u in Set.Icc (-R) R,
      c₂ * (Set.Icc (-max R₀ 0) (max R₀ 0)).indicator (fun _ ↦ (1 : ℝ)) u ≤ 2 * c₂ * max R₀ 0 :=
    (setIntegral_le_integral hi2 (Eventually.of_forall fun u ↦ mul_nonneg hc₂
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u))).trans_eq (by
      rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith [le_max_right R₀ 0])]; ring)
  have hadd := integral_add hi1 hi2.integrableOn; dsimp only [Pi.add_apply] at hn
  rw [Real.norm_eq_abs, hadd, integral_const_mul, integral_Icc_abs_add_inv ha hR] at hn; linarith

/-- A continuous generalized-invariant function on $\mathbb{R}^2 \setminus \{0\}$ is globally
bounded by its maximum on $|x_1|^{\upsilon_1} + |x_2|^{\upsilon_2} = 1$. -/
theorem abs_le_of_isGeneralizedInvariant {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {L : ℝ × ℝ → ℝ} (hcont : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)})
    (hinv : IsGeneralizedInvariant v₁ v₂ L) :
    ∃ M > 0, ∀ x : ℝ × ℝ, x ≠ (0, 0) → |L x| ≤ M := by
  let ρ : ℝ × ℝ → ℝ := fun x ↦ |x.1| ^ v₁ + |x.2| ^ v₂
  let S₁ : Set (ℝ × ℝ) := {x : ℝ × ℝ | ρ x = 1}
  have hS₁ : IsCompact S₁ := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_singleton.preimage (by fun_prop)) fun x hx ↦
    ⟨abs_le.mp (not_lt.mp fun h ↦ by
      have := Real.one_lt_rpow h hv₁; have : ρ x = 1 := hx
      linarith [Real.rpow_nonneg (abs_nonneg x.2) v₂]),
     abs_le.mp (not_lt.mp fun h ↦ by
      have := Real.one_lt_rpow h hv₂; have : ρ x = 1 := hx
      linarith [Real.rpow_nonneg (abs_nonneg x.1) v₁])⟩
  have hS₁_sub : S₁ ⊆ {x : ℝ × ℝ | x ≠ (0, 0)} := fun x hx h0 ↦ by
    have hρ0 : ρ x = 0 := by rw [h0]; simp [ρ, Real.zero_rpow hv₁.ne', Real.zero_rpow hv₂.ne']
    have hρ1 : ρ x = 1 := hx; linarith
  obtain ⟨C, hC⟩ := hS₁.bddAbove_image (hcont.mono hS₁_sub).abs
  refine ⟨max C 1, by positivity, fun x hx ↦ ?_⟩
  have hρ_pos : 0 < ρ x := by
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := fun h ↦ hx (Prod.ext hx1 h)
      linarith [Real.rpow_pos_of_pos (abs_pos.mpr hx2) v₂, Real.rpow_nonneg (abs_nonneg x.1) v₁]
    · linarith [Real.rpow_pos_of_pos (abs_pos.mpr hx1) v₁, Real.rpow_nonneg (abs_nonneg x.2) v₂]
  set μ : ℝ := (ρ x)⁻¹; have hμ : 0 < μ := inv_pos.mpr hρ_pos
  have hsc (t v : ℝ) (hv : 0 < v) : |μ ^ (1 / v) * t| ^ v = μ * |t| ^ v := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hμ _), Real.mul_rpow (by positivity)
      (abs_nonneg _), ← Real.rpow_mul hμ.le, one_div_mul_cancel hv.ne', Real.rpow_one]
  have hy_mem : (μ ^ (1 / v₁) * x.1, μ ^ (1 / v₂) * x.2) ∈ S₁ := by
    change ρ _ = 1; simp only [ρ, hsc x.1 v₁ hv₁, hsc x.2 v₂ hv₂, ← mul_add]
    exact inv_mul_cancel₀ hρ_pos.ne'
  rw [← hinv μ hμ x hx]; exact le_trans (hC ⟨_, hy_mem, rfl⟩) (le_max_left C 1)

/-- Uniform logarithmic projection bound (TeX line 941): for $\beta > 0$, $\upsilon_2 > 0$,
continuous $(1, \upsilon_2)$-generalized-invariant $L$, $\lambda \ge 2$, and $u_2 \ne 0$,
$(\log \lambda)^{-1} |\int_{-\lambda^\beta \pi}^{\lambda^\beta \pi} L(u_1, u_2)
  (|u_1| + |u_2|^{\upsilon_2})^{-1} \, \mathrm{d}u_1| \le C (1 + |\log |u_2| |)$. -/
theorem abs_log_inv_mul_integral_proj_le {beta v₂ : ℝ} (hbeta : 0 < beta) (hv₂ : 0 < v₂)
    {L : ℝ × ℝ → ℝ} (hcont : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)})
    (hinv : IsGeneralizedInvariant 1 v₂ L) :
    ∃ C > 0, ∀ {lam u₂ : ℝ}, 2 ≤ lam → u₂ ≠ 0 →
      |(Real.log lam)⁻¹ *
        ∫ u₁ in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
          L (u₁, u₂) / (|u₁| + |u₂| ^ v₂)| ≤ C * (1 + |Real.log (|u₂|)|) := by
  obtain ⟨M, hM, hL_bd⟩ := abs_le_of_isGeneralizedInvariant zero_lt_one hv₂ hcont hinv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := max 1 (max (Real.log (2 * Real.pi) / Real.log 2 + beta) (v₂ / Real.log 2))
  refine ⟨2 * M * K, by positivity, fun {lam u₂} hlam hu₂ ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log lam := Real.log_le_log (by norm_num) hlam
  have hlog := lt_of_lt_of_le hlog2 hlog_ge
  set R : ℝ := lam ^ beta * Real.pi; set a : ℝ := |u₂| ^ v₂
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
  have hnorm_le := abs_integral_Icc_le_log_add ha_pos
    (mul_nonneg (Real.rpow_nonneg hlam_pos.le beta) Real.pi_pos.le) le_rfl
    (f := fun u₁ ↦ L (u₁, u₂) / (|u₁| + a)) (R₀ := 0) (c₁ := M) (by
      filter_upwards with u₁; have hden : 0 < |u₁| + a := by linarith [abs_nonneg u₁]
      rw [abs_div, abs_of_pos hden, div_eq_mul_inv, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (hL_bd _ (fun h0 ↦ hu₂ (congrArg Prod.snd h0)))
        (inv_nonneg.mpr hden.le))
  rw [max_self, mul_zero, add_zero] at hnorm_le
  have hlog_ratio : (Real.log lam)⁻¹ * Real.log (1 + R / a) ≤ K * (1 + |Real.log (|u₂|)|) := by
    rcases le_or_gt (R / a) 1 with hRa | hRa
    · have hd : (Real.log lam)⁻¹ * Real.log (1 + R / a) ≤ 1 := by
        rw [inv_mul_le_iff₀ hlog, mul_one]
        exact le_trans (Real.log_le_log (by positivity) (by linarith)) hlog_ge
      nlinarith [show (1 : ℝ) ≤ K by exact le_max_left _ _, abs_nonneg (Real.log |u₂|)]
    · have h1 := Real.log_le_log (by positivity) (show 1 + R / a ≤ (2 * Real.pi) * lam ^ beta * a⁻¹
        by have : R / a = lam ^ beta * Real.pi * a⁻¹ := div_eq_mul_inv _ _; linarith)
      rw [Real.log_mul (mul_pos (by positivity) (Real.rpow_pos_of_pos hlam_pos beta)).ne'
          (inv_ne_zero ha_pos.ne'), Real.log_mul (by positivity)
          (Real.rpow_pos_of_pos hlam_pos beta).ne', Real.log_inv, Real.log_rpow hlam_pos,
        show a = |u₂| ^ v₂ from rfl, Real.log_rpow (abs_pos.mpr hu₂)] at h1
      have hlog_le : Real.log (1 + R / a) ≤
          Real.log (2 * Real.pi) + beta * Real.log lam + v₂ * |Real.log (|u₂|)| := by
        linarith [mul_le_mul_of_nonneg_left (neg_le_abs (Real.log |u₂|)) hv₂.le]
      have hk1 : Real.log (2 * Real.pi) / Real.log 2 + beta ≤ K :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : v₂ / Real.log 2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
      have hdiv1 : (Real.log lam)⁻¹ * Real.log (2 * Real.pi) ≤
          Real.log (2 * Real.pi) / Real.log 2 := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hlog2 hlog_ge)
          (Real.log_nonneg (by linarith [Real.two_le_pi]))
      have hdiv2 : (Real.log lam)⁻¹ * v₂ ≤ v₂ / Real.log 2 := by
        rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (inv_anti₀ hlog2 hlog_ge) hv₂.le
      have hlin := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlog.le)
      rw [mul_add, mul_add, ← mul_assoc, mul_comm (Real.log lam)⁻¹ beta, mul_assoc,
        inv_mul_cancel₀ hlog.ne', mul_one, ← mul_assoc (Real.log lam)⁻¹ v₂] at hlin
      have := hbeta.le; nlinarith [abs_nonneg (Real.log |u₂|)]
  rw [show -lam ^ beta * Real.pi = -R by simp only [R]; ring, abs_mul,
    abs_of_pos (inv_pos.mpr hlog)]
  nlinarith [mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hlog.le), hlog_ratio, hM]

/-- Logarithmic projection limit (`\eqref{R3lim}`–`\eqref{R4lim}`): for $\beta > 0$,
$\upsilon_2 > 0$, continuous even $(1, \upsilon_2)$-generalized-invariant $L$, fixed $u_2 \ne 0$,
$(\log \lambda)^{-1} \int_{-\lambda^\beta \pi}^{\lambda^\beta \pi} L(u_1, u_2)
  (|u_1| + |u_2|^{\upsilon_2})^{-1} \, \mathrm{d}u_1 \to 2 \beta L(1, 0)$. -/
theorem tendsto_log_inv_mul_integral_proj {beta v₂ : ℝ} (hbeta : 0 < beta) (hv₂ : 0 < v₂)
    {L : ℝ × ℝ → ℝ} (hcont : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)})
    (heven : IsEven2D L) (hinv : IsGeneralizedInvariant 1 v₂ L) {u₂ : ℝ} (hu₂ : u₂ ≠ 0) :
    Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u₁ in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
        L (u₁, u₂) / (|u₁| + |u₂| ^ v₂)) atTop (𝓝 (2 * beta * L (1, 0))) := by
  set a : ℝ := |u₂| ^ v₂; have ha : 0 < a := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
  obtain ⟨M, hM, hL_bd⟩ := abs_le_of_isGeneralizedInvariant zero_lt_one hv₂ hcont hinv
  have hlog_lim : Tendsto (fun lam : ℝ ↦
      (Real.log lam)⁻¹ * Real.log (1 + lam ^ beta * Real.pi / a)) atTop (𝓝 beta) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      tendsto_div_log_one_add_mul (div_pos Real.pi_pos ha) hbeta
  have hmain : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u₁ in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
        L (1, 0) * (|u₁| + a)⁻¹) atTop (𝓝 (2 * beta * L (1, 0))) := by
    have h1 := hlog_lim.const_mul (2 * L (1, 0))
    rw [show 2 * L (1, 0) * beta = 2 * beta * L (1, 0) by ring] at h1
    refine h1.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [integral_const_mul, show -lam ^ beta * Real.pi = -(lam ^ beta * Real.pi) by ring,
      integral_Icc_abs_add_inv ha (mul_nonneg (Real.rpow_nonneg hlam.le beta) Real.pi_pos.le)]; ring
  have hL_cc : Tendsto (fun u₁ : ℝ ↦ L (u₁, u₂)) (cocompact ℝ) (𝓝 (L (1, 0))) := by
    have h2_lim : Tendsto (fun u₁ : ℝ ↦ u₂ / (|u₁| + a) ^ (1 / v₂)) (cocompact ℝ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (one_div_pos.mpr hv₂)).comp
        (((tendsto_norm_cocompact_atTop (E := ℝ)).congr fun u₁ ↦ Real.norm_eq_abs u₁).atTop_add
          tendsto_const_nhds))
    have hinv_rw (u₁ : ℝ) : L (u₁, u₂) = L (u₁ / (|u₁| + a), u₂ / (|u₁| + a) ^ (1 / v₂)) := by
      have hden : 0 < |u₁| + a := by positivity
      have heq := hinv (|u₁| + a)⁻¹ (inv_pos.mpr hden) (u₁, u₂)
        (fun h0 ↦ hu₂ (congrArg Prod.snd h0))
      rw [div_one, Real.rpow_one, inv_mul_eq_div, Real.inv_rpow hden.le, inv_mul_eq_div] at heq
      exact heq.symm
    have hpos : Tendsto (fun u₁ : ℝ ↦ L (u₁, u₂)) atTop (𝓝 (L (1, 0))) := by
      have h10 : Tendsto (fun u₁ : ℝ ↦ (1 + a * u₁⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.const_mul a)).inv₀ (by norm_num)
      have h1 : Tendsto (fun u₁ : ℝ ↦ u₁ / (|u₁| + a)) atTop (𝓝 1) := by
        refine h10.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with u₁ hu₁
        rw [abs_of_pos hu₁]; field_simp [hu₁.ne']
      have hpair := h1.prodMk (h2_lim.mono_left atTop_le_cocompact); rw [← nhds_prod_eq] at hpair
      exact (((hcont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
        (by simp : ((1 : ℝ), (0 : ℝ)) ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ))))).tendsto).comp hpair).congr
        fun u₁ ↦ (hinv_rw u₁).symm
    have hneg : Tendsto (fun u₁ : ℝ ↦ L (u₁, u₂)) atBot (𝓝 (L (1, 0))) := by
      have h10 : Tendsto (fun u₁ : ℝ ↦ (-1 + a * u₁⁻¹)⁻¹) atBot (𝓝 (-1)) := by
        simpa using ((tendsto_const_nhds (x := (-1 : ℝ))).add
          (tendsto_inv_atBot_zero.const_mul a)).inv₀ (by norm_num)
      have h1 : Tendsto (fun u₁ : ℝ ↦ u₁ / (|u₁| + a)) atBot (𝓝 (-1)) := by
        refine h10.congr' ?_; filter_upwards [eventually_lt_atBot (0 : ℝ)] with u₁ hu₁
        have hneg1 : (-1 + a * u₁⁻¹) = (-u₁ + a) / u₁ := (eq_div_iff hu₁.ne).mpr
          (by rw [add_mul, neg_one_mul, mul_assoc, inv_mul_cancel₀ hu₁.ne, mul_one])
        rw [abs_of_neg hu₁, hneg1, inv_div]
      have hev10 : L (-1, 0) = L (1, 0) := by simpa using heven (1, 0)
      have hpair := h1.prodMk (h2_lim.mono_left atBot_le_cocompact); rw [← nhds_prod_eq] at hpair
      exact (hev10 ▸ ((hcont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
        (by simp : ((-1 : ℝ), (0 : ℝ)) ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ))))).tendsto).comp hpair).congr
        fun u₁ ↦ (hinv_rw u₁).symm
    rw [cocompact_eq_atBot_atTop]; exact hneg.sup hpos
  have herr : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u₁ in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
        (L (u₁, u₂) - L (1, 0)) / (|u₁| + a)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases mem_cocompact.mp (hL_cc.eventually
      (Metric.ball_mem_nhds (L (1, 0)) (by positivity : 0 < ε / (4 * (beta + 1))))) with
      ⟨K, hK, hK_sub⟩
    rcases hK.isBounded.exists_pos_norm_le with ⟨R₀, hR₀_pos, hR₀_bd⟩
    have ht1 : Tendsto (fun lam : ℝ ↦
        (Real.log lam)⁻¹ * (2 * ((M + |L (1, 0)|) * a⁻¹) * R₀)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const _
    obtain ⟨lam₀, hlam₀⟩ := ((eventually_gt_atTop (1 : ℝ)).and
      ((ht1.eventually (eventually_lt_nhds (by linarith : 0 < ε / 2))).and
        ((hlog_lim.const_mul 2).eventually
          (eventually_lt_nhds (by linarith : 2 * beta < 2 * (beta + 1)))))).exists_forall_of_atTop
    refine ⟨lam₀, fun lam hlam ↦ ?_⟩
    have hlam1 : 1 < lam := lt_of_lt_of_le (hlam₀ lam₀ le_rfl).1 hlam
    have hlog := Real.log_pos hlam1
    set B : ℝ := lam ^ beta * Real.pi
    have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (by linarith) beta) Real.pi_pos.le
    have hbd := abs_integral_Icc_le_log_add ha hB_nn (by positivity : 0 ≤ (M + |L (1, 0)|) * a⁻¹)
      (f := fun u₁ ↦ (L (u₁, u₂) - L (1, 0)) / (|u₁| + a)) (R₀ := R₀) (c₁ := ε / (4 * (beta + 1)))
      (by
        filter_upwards with u₁; have hden : 0 < |u₁| + a := by linarith [abs_nonneg u₁]
        rw [abs_div, abs_of_pos hden]
        by_cases huK : u₁ ∈ K
        · have huR : u₁ ∈ Set.Icc (-R₀) R₀ := abs_le.mp (by
            simpa [Real.norm_eq_abs] using hR₀_bd u₁ huK)
          have := hL_bd (u₁, u₂) (fun h0 ↦ hu₂ (congrArg Prod.snd h0))
          refine le_add_of_nonneg_of_le (by positivity) ?_
          simp only [Set.indicator_of_mem huR, mul_one, div_eq_mul_inv]
          exact mul_le_mul (by linarith [abs_sub (L (u₁, u₂)) (L (1, 0))])
            (inv_anti₀ ha (by linarith [abs_nonneg u₁])) (inv_nonneg.mpr hden.le) (by positivity)
        · have hk : |L (u₁, u₂) - L (1, 0)| ≤ ε / (4 * (beta + 1)) := by
            simpa [Real.dist_eq] using (hK_sub huK).le
          refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u₁))
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hden.le))
    rw [max_eq_left hR₀_pos.le] at hbd; rcases (hlam₀ lam hlam).2 with ⟨h_t1, h_t2⟩
    have h_t2' : 2 * ((Real.log lam)⁻¹ * Real.log (1 + B / a)) < 2 * (beta + 1) := h_t2
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hlog),
      show -lam ^ beta * Real.pi = -B by simp only [B]; ring]
    calc (Real.log lam)⁻¹ * |∫ u₁ in Set.Icc (-B) B, (L (u₁, u₂) - L (1, 0)) / (|u₁| + a)|
      _ ≤ (Real.log lam)⁻¹ * (ε / (4 * (beta + 1)) * (2 * Real.log (1 + B / a)) +
            2 * ((M + |L (1, 0)|) * a⁻¹) * R₀) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hlog.le)
      _ = (ε / (4 * (beta + 1))) * (2 * ((Real.log lam)⁻¹ * Real.log (1 + B / a))) +
            (Real.log lam)⁻¹ * (2 * ((M + |L (1, 0)|) * a⁻¹) * R₀) := by ring
      _ < (ε / (4 * (beta + 1))) * (2 * (beta + 1)) + ε / 2 :=
          add_lt_add (mul_lt_mul_of_pos_left h_t2' (by positivity)) h_t1
      _ = ε := by field_simp [(by positivity : 0 < beta + 1)]; ring
  refine ((hmain.add herr).congr' ?_).trans_eq (by rw [add_zero])
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set B : ℝ := lam ^ beta * Real.pi
  have h1 := (integrableOn_Icc_abs_add_inv ha B).const_mul (L (1, 0))
  have h2 : IntegrableOn (fun u₁ : ℝ ↦ (L (u₁, u₂) - L (1, 0)) / (|u₁| + a))
      (Set.Icc (-B) B) volume :=
    (((hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun u₁ _ h0 ↦ hu₂ (congrArg Prod.snd h0)).sub continuousOn_const).div
      (continuous_abs.add continuous_const).continuousOn
      fun u₁ _ ↦ (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha).ne').integrableOn_Icc
  have hadd := integral_add h1 h2
  rw [← mul_add, show -lam ^ beta * Real.pi = -B by simp only [B]; ring, ← hadd]
  congr 1; refine setIntegral_congr_fun measurableSet_Icc fun u₁ _ ↦ ?_
  field_simp [(by linarith [abs_nonneg u₁] : |u₁| + a ≠ 0)]; ring

/-! ### 5. Logarithmic Axis Dirichlet Limit (`\eqref{Jsub6}`) -/

private lemma two_div_pi_le_sinc {t : ℝ} (ht : |t| ≤ Real.pi / 2) : 2 / Real.pi ≤ Real.sinc t := by
  by_cases ht0 : t = 0
  · subst ht0; rw [Real.sinc_zero, div_le_one Real.pi_pos]; exact Real.two_le_pi
  · have h_eq : Real.sinc t = Real.sin |t| / |t| := by
      rcases lt_or_gt_of_ne ht0 with h | h
      · rw [abs_of_neg h, Real.sin_neg, Real.sinc_of_ne_zero ht0, neg_div_neg_eq]
      · rw [abs_of_pos h, Real.sinc_of_ne_zero ht0]
    rw [h_eq, le_div_iff₀ (abs_pos.mpr ht0)]; exact Real.mul_le_sin (abs_nonneg t) ht

private lemma abs_re_one_sub_exp_pair_div_le {x y x₁ y₁ u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ x) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ y) (hu : u ≠ 0) :
    |((1 - Complex.exp (Complex.I * (x₁ : ℂ) * (u : ℂ))) *
      (1 - Complex.exp (-Complex.I * (y₁ : ℂ) * (u : ℂ)))).re| / |u| ≤
      max (2 * x * y) 8 / (1 + |u|) := by
  have hnorm_bnd (z w t : ℝ) (hz0 : 0 ≤ z) (hzw : z ≤ w) :
      ‖1 - Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))‖ ≤ w * |t| := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (le_trans hz0 hzw) (abs_nonneg t))
    rw [← Complex.normSq_eq_norm_sq, show Complex.I * (z : ℂ) * (t : ℂ) =
      Complex.I * ((z * t : ℝ) : ℂ) by push_cast; ring, normSq_one_sub_exp_I_mul_eq]
    have h1 := Real.sin_sq_le_sq (x := z * t / 2)
    have h2 : 4 * (z * t / 2) ^ 2 = (z * |t|) ^ 2 := by
      calc 4 * (z * t / 2) ^ 2 = z ^ 2 * t ^ 2 := by ring
        _ = z ^ 2 * |t| ^ 2 := by rw [sq_abs]
        _ = (z * |t|) ^ 2 := by ring
    have h3 : (z * |t|) ^ 2 ≤ (w * |t|) ^ 2 := pow_le_pow_left₀
      (mul_nonneg hz0 (abs_nonneg t)) (mul_le_mul_of_nonneg_right hzw (abs_nonneg t)) 2
    linarith
  have hnorm_two (t : ℝ) : ‖1 - Complex.exp (Complex.I * (t : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by
      rw [norm_one, Complex.norm_exp, show (Complex.I * (t : ℂ)).re = 0 by simp, Real.exp_zero]
      norm_num)
  have hre_le (a b : ℂ) : |(a * b).re| ≤ ‖a‖ * ‖b‖ :=
    le_trans (Complex.abs_re_le_norm _) (norm_mul_le _ _)
  rcases le_or_gt |u| 1 with hu1 | hu1
  · have h2 : ‖1 - Complex.exp (-Complex.I * (y₁ : ℂ) * (u : ℂ))‖ ≤ y * |u| := by
      simpa [show Complex.I * (y₁ : ℂ) * ((-u : ℝ) : ℂ) =
        -Complex.I * (y₁ : ℂ) * (u : ℂ) by push_cast; ring, abs_neg] using
        hnorm_bnd y₁ y (-u) hy₁.1 hy₁.2
    have hnum : |((1 - Complex.exp (Complex.I * (x₁ : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y₁ : ℂ) * (u : ℂ)))).re| / |u| ≤ x * y * |u| := by
      rw [div_le_iff₀ (abs_pos.mpr hu), show x * y * |u| * |u| = (x * |u|) * (y * |u|) by ring]
      exact le_trans (hre_le _ _) (mul_le_mul (hnorm_bnd x₁ x u hx₁.1 hx₁.2) h2
        (norm_nonneg _) (by positivity))
    have hu1' : |u| * (1 + |u|) ≤ 2 := by nlinarith [abs_nonneg u]
    have hxy_le : x * y * |u| ≤ 2 * x * y / (1 + |u|) := by
      rw [le_div_iff₀ (by positivity), show x * y * |u| * (1 + |u|) = x * y * (|u| * (1 + |u|)) by
        ring, show 2 * x * y = x * y * 2 by ring]
      exact mul_le_mul_of_nonneg_left hu1' (mul_nonneg hx.le hy.le)
    exact hnum.trans (hxy_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hnum : |((1 - Complex.exp (Complex.I * (x₁ : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y₁ : ℂ) * (u : ℂ)))).re| ≤ 4 := by
      have h1 := hnorm_two (x₁ * u); have h2 := hnorm_two (-(y₁ * u))
      rw [show Complex.I * ((x₁ * u : ℝ) : ℂ) = Complex.I * (x₁ : ℂ) * (u : ℂ) by
        push_cast; ring] at h1
      rw [show Complex.I * ((-(y₁ * u) : ℝ) : ℂ) = -Complex.I * (y₁ : ℂ) * (u : ℂ) by
        push_cast; ring] at h2
      linarith [le_trans (hre_le _ _) (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num))]
    exact (div_le_div_of_nonneg_right hnum (abs_nonneg u)).trans
      ((show 4 / |u| ≤ 8 / (1 + |u|) by
        rw [div_le_div_iff₀ (abs_pos.mpr hu) (by positivity)]; linarith).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

private lemma scaled_dirichlet_pair_re_mul_abs {lam u : ℝ} {n m : ℕ} (hlam : 0 < lam)
    (hu0 : u ≠ 0) (hu : u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi)) :
    ((lam : ℂ)⁻¹ * dirichletSum n (u / lam) *
      starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum m (u / lam))).re * |u| =
      (((1 - Complex.exp (Complex.I * (((n : ℝ) / lam : ℝ) : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (((m : ℝ) / lam : ℝ) : ℂ) * (u : ℂ)))).re / |u|) *
        (Real.sinc (u / lam / 2)) ^ (-2 : ℤ) := by
  have huv : u / lam ∈ Set.Icc (-Real.pi) Real.pi := abs_le.mp (by
    rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
    exact abs_le.mpr (by simpa [mul_comm lam Real.pi] using hu))
  have huv0 : u / lam ≠ 0 := div_ne_zero hu0 hlam.ne'
  have hsinc_ne : Real.sinc (u / lam / 2) ≠ 0 := by
    have hv2 : |u / lam / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_le.mpr huv]
    linarith [two_div_pi_le_sinc hv2, div_pos two_pos Real.pi_pos]
  have hprod : ((lam : ℂ)⁻¹ * dirichletSum n (u / lam) *
      starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum m (u / lam))).re =
      (lam ^ 2)⁻¹ * (dirichletSum n (u / lam) * starRingEnd ℂ (dirichletSum m (u / lam))).re := by
    have hlamC : (lam : ℂ)⁻¹ * (lam : ℂ)⁻¹ = (((lam ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [map_mul, map_inv₀, Complex.conj_ofReal, show (lam : ℂ)⁻¹ * dirichletSum n (u / lam) *
      ((lam : ℂ)⁻¹ * starRingEnd ℂ (dirichletSum m (u / lam))) = (((lam ^ 2)⁻¹ : ℝ) : ℂ) *
      (dirichletSum n (u / lam) * starRingEnd ℂ (dirichletSum m (u / lam))) by rw [← hlamC]; ring,
      Complex.re_ofReal_mul]
  rw [hprod, dirichletSum_mul_conj_eq huv huv0, show (lam ^ 2)⁻¹ *
      (((1 - Complex.exp (Complex.I * (n : ℂ) * ((u / lam : ℝ) : ℂ))) *
        (1 - Complex.exp (-Complex.I * (m : ℂ) * ((u / lam : ℝ) : ℂ)))).re /
      Complex.normSq (1 - Complex.exp (Complex.I * ((u / lam : ℝ) : ℂ)))) =
      ((1 - Complex.exp (Complex.I * (n : ℂ) * ((u / lam : ℝ) : ℂ))) *
        (1 - Complex.exp (-Complex.I * (m : ℂ) * ((u / lam : ℝ) : ℂ)))).re /
        (lam ^ 2 * Complex.normSq (1 - Complex.exp (Complex.I * ((u / lam : ℝ) : ℂ)))) by ring,
    show lam ^ 2 * Complex.normSq (1 - Complex.exp (Complex.I * ((u / lam : ℝ) : ℂ))) =
      u ^ 2 * Real.sinc (u / lam / 2) ^ 2 by
      rw [normSq_one_sub_exp_I_mul_eq, Real.sinc_of_ne_zero (div_ne_zero huv0 two_ne_zero)]
      field_simp [hlam.ne', huv0]; ring,
    show Complex.I * (n : ℂ) * ((u / lam : ℝ) : ℂ) =
      Complex.I * (((n : ℝ) / lam : ℝ) : ℂ) * (u : ℂ) by push_cast; ring,
    show -Complex.I * (m : ℂ) * ((u / lam : ℝ) : ℂ) =
      -Complex.I * (((m : ℝ) / lam : ℝ) : ℂ) * (u : ℂ) by push_cast; ring,
    show (Real.sinc (u / lam / 2)) ^ (-2 : ℤ) = (Real.sinc (u / lam / 2) ^ 2)⁻¹ by
      rw [zpow_neg]; rfl, ← sq_abs u]
  field_simp [abs_ne_zero.mpr hu0, hsinc_ne]

/-- Logarithmic oscillatory Dirichlet-sum axis limit (`\eqref{Jsub6}`): for $x, y > 0$ and
measurable $g : \mathbb{R} \to \mathbb{R}$ bounded on $[-\pi, \pi]$ with
$g(v) \to c$ as $v \to 0$ ($v \ne 0$),
$(\log \lambda)^{-1} \int_{-\lambda \pi}^{\lambda \pi}
  \mathrm{Re}(\lambda^{-1} D_{\lfloor \lambda x \rfloor}(u/\lambda)
    \overline{\lambda^{-1} D_{\lfloor \lambda y \rfloor}(u/\lambda)}) |u| g(u/\lambda) \,
  \mathrm{d}u \to 2 c (1 + \mathbf{1}_{\{x = y\}})$. -/
theorem tendsto_log_dirichlet_nd_axis {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ v ∈ Set.Icc (-Real.pi) Real.pi, |g v| ≤ M)
    (hg_lim : Tendsto g (nhdsWithin 0 {0}ᶜ) (𝓝 c)) :
    Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi),
        ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam) *
          starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y⌋.toNat (u / lam))).re *
          |u| * g (u / lam))
      atTop (𝓝 (2 * c * (if x = y then 2 else 1))) := by
  rcases hg_bdd with ⟨Mg, hg_bdd⟩
  let h : ℝ → ℝ := fun v ↦ g v * (Real.sinc (v / 2)) ^ (-2 : ℤ)
  have hh_lim : Tendsto h (nhdsWithin 0 {0}ᶜ) (𝓝 c) := by
    have hc : ContinuousAt (fun v : ℝ ↦ (Real.sinc (v / 2)) ^ (-2 : ℤ)) 0 :=
      ContinuousAt.zpow₀ (Real.continuous_sinc.comp (continuous_id.div_const 2)).continuousAt
        (-2 : ℤ) (Or.inl (by simp [Real.sinc_zero]))
    simpa [h, Real.sinc_zero] using hg_lim.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  set Mh : ℝ := max Mg 1 * (Real.pi / 2) ^ 2
  have hh_bdd : ∀ v ∈ Set.Icc (-Real.pi) Real.pi, |h v| ≤ Mh := fun v hv ↦ by
    have hv2 : |v / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_le.mpr hv]
    have hs_ge := two_div_pi_le_sinc hv2
    have hpow_le : (Real.sinc (v / 2)) ^ (-2 : ℤ) ≤ (Real.pi / 2) ^ 2 := by
      rw [show (Real.sinc (v / 2)) ^ (-2 : ℤ) = (Real.sinc (v / 2) ^ 2)⁻¹ by rw [zpow_neg]; rfl,
        inv_le_comm₀ (pow_pos (by linarith [div_pos two_pos Real.pi_pos]) 2) (by positivity)]
      simpa [div_pow, inv_div] using pow_le_pow_left₀ (by positivity) hs_ge 2
    have hpow_nn : 0 ≤ (Real.sinc (v / 2)) ^ (-2 : ℤ) :=
      zpow_nonneg (le_trans (by positivity) hs_ge) _
    rw [show h v = g v * (Real.sinc (v / 2)) ^ (-2 : ℤ) by rfl, abs_mul, abs_of_nonneg hpow_nn]
    exact mul_le_mul (le_trans (hg_bdd v hv) (le_max_left Mg 1)) hpow_le hpow_nn (by positivity)
  let x_lam : ℝ → ℝ := fun lam ↦ (⌊lam * x⌋.toNat : ℝ) / lam
  let y_lam : ℝ → ℝ := fun lam ↦ (⌊lam * y⌋.toNat : ℝ) / lam
  let A : ℝ → ℝ → ℝ := fun lam u ↦
    ((1 - Complex.exp (Complex.I * (x_lam lam : ℂ) * (u : ℂ))) *
      (1 - Complex.exp (-Complex.I * (y_lam lam : ℂ) * (u : ℂ)))).re / |u|
  set K : ℝ := max (2 * x * y) 8; have hK : 0 < K := by positivity
  have hA_bd : ∀ {lam : ℝ} (u : ℝ), 0 < lam → u ≠ 0 → |A lam u| ≤ K / (1 + |u|) :=
    fun {lam} u hlam hu ↦ by
      simpa only [A, abs_div, abs_abs] using abs_re_one_sub_exp_pair_div_le hx hy
        (floor_mul_div_bounds hx hlam) (floor_mul_div_bounds hy hlam) hu
  have hA_unif : ∀ {lam : ℝ} (u : ℝ), 0 < lam → |A lam u| ≤ K := fun u hlam ↦ by
    by_cases hu0 : u = 0
    · subst hu0; simp only [A, abs_zero, div_zero]; exact hK.le
    · exact le_trans (hA_bd u hlam hu0) (div_le_self hK.le (by linarith [abs_nonneg u]))
  have hA_meas : ∀ lam : ℝ, Measurable (A lam) := fun lam ↦
    (Complex.continuous_re.comp ((continuous_const.sub (Complex.continuous_exp.comp
      (by fun_prop))).mul (continuous_const.sub (Complex.continuous_exp.comp
        (by fun_prop))))).measurable.div continuous_abs.measurable
  have hA_lim : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi), A lam u)
      atTop (𝓝 (2 * (if x = y then 2 else 1))) := by
    have h_half : Tendsto (fun lam : ℝ ↦ 2 * ((Real.log lam)⁻¹ *
        ∫ u in Set.Icc (0 : ℝ) (lam * Real.pi), A lam u))
        atTop (𝓝 (2 * (if x = y then 2 else 1))) :=
      ((tendsto_log_oscillatory_of_tendsto hx hy (tendsto_floor_mul_div hx)
        (tendsto_floor_mul_div hy)
        (fun h ↦ by subst h; exact Eventually.of_forall fun _ ↦ rfl)).const_mul 2).congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _; congr 2
          refine setIntegral_congr_ae measurableSet_Icc ?_
          filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u _ hu
          dsimp only [A]; rw [abs_of_nonneg hu.1])
    refine h_half.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    set R : ℝ := lam * Real.pi
    have hA_int := integrableOn_Icc_of_bound (hA_meas lam) (R := R) (M := K) fun u _ ↦
      hA_unif u hlam
    rw [show -lam * Real.pi = -R by simp only [R]; ring,
      integral_Icc_even (mul_nonneg hlam.le Real.pi_pos.le) hA_int
        (fun u ↦ by simp only [A, abs_neg, re_one_sub_exp_pair, mul_neg, Real.cos_neg])]
    ring
  have herr_lim : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi), A lam u * (h (u / lam) - c))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases (Metric.tendsto_nhdsWithin_nhds.mp hh_lim) (ε / (8 * K + 1)) (by positivity) with
      ⟨δ₀, hδ₀, hδ_prop⟩
    set δ : ℝ := min δ₀ Real.pi; have hδ : 0 < δ := lt_min hδ₀ Real.pi_pos
    have ht1 : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * Real.log (1 + lam * Real.pi))
        atTop (𝓝 1) := by
      simpa [Real.rpow_one] using tendsto_div_log_one_add_mul Real.pi_pos zero_lt_one
    have ht2 : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * (2 * Real.pi * K * (Mh + |c|) / δ))
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const _
    obtain ⟨lam₀, hlam₀⟩ := ((eventually_gt_atTop (1 : ℝ)).and
      ((ht1.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))).and
        (ht2.eventually (eventually_lt_nhds (by linarith : 0 < ε / 2))))).exists_forall_of_atTop
    refine ⟨lam₀, fun lam hlam ↦ ?_⟩
    have hlam1 : 1 < lam := lt_of_lt_of_le (hlam₀ lam₀ le_rfl).1 hlam
    have hlam_pos : 0 < lam := by linarith
    have hlog := Real.log_pos hlam1
    set R : ℝ := lam * Real.pi; have hR : 0 ≤ R := mul_nonneg hlam_pos.le Real.pi_pos.le
    have hbd := abs_integral_Icc_le_log_add zero_lt_one hR
      (by positivity : 0 ≤ K * (Mh + |c|) * (lam * δ)⁻¹)
      (f := fun u ↦ A lam u * (h (u / lam) - c)) (R₀ := R) (c₁ := K * (ε / (8 * K + 1))) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with u hu hu0
        have huv : u / lam ∈ Set.Icc (-Real.pi) Real.pi := abs_le.mp (by
          rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
          exact abs_le.mpr (by simpa [R, mul_comm lam Real.pi] using hu))
        have hA_u := hA_bd u hlam_pos hu0; rw [add_comm 1 |u|] at hA_u; rw [abs_mul]
        by_cases hdist : |u| < lam * δ
        · have hdist_v : dist (u / lam) 0 < δ₀ := by
            rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlam_pos, div_lt_iff₀ hlam_pos]
            exact lt_of_lt_of_le hdist (by nlinarith [min_le_left δ₀ Real.pi, hlam_pos])
          refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u))
          rw [show K * (ε / (8 * K + 1)) * (|u| + 1)⁻¹ =
            (K / (|u| + 1)) * (ε / (8 * K + 1)) by ring]
          exact mul_le_mul hA_u (by simpa [Real.dist_eq] using
            (hδ_prop (div_ne_zero hu0 hlam_pos.ne') hdist_v).le) (abs_nonneg _) (by positivity)
        · have hA_tail : |A lam u| ≤ K * (lam * δ)⁻¹ := by
            rw [div_eq_mul_inv] at hA_u
            exact hA_u.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hlam_pos hδ)
              (by linarith [not_lt.mp hdist])) hK.le)
          refine le_add_of_nonneg_of_le (by positivity) ?_
          simp only [Set.indicator_of_mem hu, mul_one]
          rw [show K * (Mh + |c|) * (lam * δ)⁻¹ = K * (lam * δ)⁻¹ * (Mh + |c|) by ring]
          exact mul_le_mul hA_tail (by have := hh_bdd _ huv; linarith [abs_sub (h (u / lam)) c])
            (abs_nonneg _) (by positivity))
    rw [div_one, max_eq_left hR] at hbd; rcases (hlam₀ lam hlam).2 with ⟨ht1', ht2'⟩
    have h4K : 2 * K * (ε / (8 * K + 1)) * 2 < ε / 2 := by
      have : 8 * K * ε < ε * (8 * K + 1) := by linarith
      rw [show 2 * K * (ε / (8 * K + 1)) * 2 = 4 * K * ε / (8 * K + 1) by ring,
        div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hlog),
      show -lam * Real.pi = -R by simp only [R]; ring]
    calc (Real.log lam)⁻¹ * |∫ u in Set.Icc (-R) R, A lam u * (h (u / lam) - c)|
      _ ≤ (Real.log lam)⁻¹ * (K * (ε / (8 * K + 1)) * (2 * Real.log (1 + R)) +
            2 * (K * (Mh + |c|) * (lam * δ)⁻¹) * R) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hlog.le)
      _ = 2 * K * (ε / (8 * K + 1)) * ((Real.log lam)⁻¹ * Real.log (1 + lam * Real.pi)) +
            (Real.log lam)⁻¹ * (2 * Real.pi * K * (Mh + |c|) / δ) := by
          simp only [R]; field_simp [hlam_pos.ne', hδ.ne']
      _ < 2 * K * (ε / (8 * K + 1)) * 2 + ε / 2 :=
          add_lt_add (mul_lt_mul_of_pos_left ht1' (by positivity)) ht2'
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  refine (((hA_lim.const_mul c).add herr_lim).congr' ?_).trans_eq (congrArg 𝓝 (by ring))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set R : ℝ := lam * Real.pi
  have hcA_int := (integrableOn_Icc_of_bound (hA_meas lam) (R := R) (M := K) fun u _ ↦
    hA_unif u hlam).const_mul c
  have herr_int : IntegrableOn (fun u : ℝ ↦ A lam u * (h (u / lam) - c))
      (Set.Icc (-R) R) volume := by
    have hs_m : Measurable (fun v : ℝ ↦ (Real.sinc (v / 2)) ^ (-2 : ℤ)) := by
      simp_rw [zpow_neg]
      exact ((Real.continuous_sinc.comp (continuous_id.div_const 2)).measurable.pow_const 2).inv
    have hmh : Measurable (fun u : ℝ ↦ h (u / lam) - c) :=
      ((hg_meas.mul hs_m).comp (continuous_id.div_const lam).measurable).sub measurable_const
    exact integrableOn_Icc_of_bound ((hA_meas lam).mul hmh) fun u hu ↦ by
      have huv : u / lam ∈ Set.Icc (-Real.pi) Real.pi := abs_le.mp (by
        rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
        exact abs_le.mpr (by simpa [R, mul_comm lam Real.pi] using hu))
      rw [abs_mul]
      exact mul_le_mul (hA_unif u hlam) (show |h (u / lam) - c| ≤ Mh + |c| from by
        have := hh_bdd _ huv; linarith [abs_sub (h (u / lam)) c]) (abs_nonneg _) hK.le
  have hadd := integral_add hcA_int herr_int
  rw [mul_left_comm c (Real.log lam)⁻¹ _, ← integral_const_mul c, ← mul_add,
    show -lam * Real.pi = -R by simp only [R]; ring, ← hadd]
  congr 1; refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu0 hu
  rw [show -R = -lam * Real.pi by simp only [R]; ring, show R = lam * Real.pi by rfl] at hu
  have hmul := scaled_dirichlet_pair_re_mul_abs (n := ⌊lam * x⌋.toNat) (m := ⌊lam * y⌋.toNat)
    hlam hu0 hu
  calc c * A lam u + A lam u * (h (u / lam) - c)
    _ = (A lam u * (Real.sinc (u / lam / 2)) ^ (-2 : ℤ)) * g (u / lam) := by dsimp only [h]; ring
    _ = ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam) *
          starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y⌋.toNat (u / lam))).re *
          |u| * g (u / lam) := by dsimp only [A, x_lam, y_lam]; rw [← hmul]

end Papers.arxiv_2301_02015
