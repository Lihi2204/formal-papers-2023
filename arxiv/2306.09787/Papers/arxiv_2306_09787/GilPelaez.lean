module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Nikolaos Pappas, Tony Q. S.
   Quek, Martin Haenggi, "Analysis of the Age of Information in Age-Threshold Slotted ALOHA",
   arXiv:2306.09787 (v1), https://arxiv.org/abs/2306.09787. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Gil-Pelaez Inversion Theorem for Real and Positive Random Variables

Proves the Gil-Pelaez inversion theorem (Gil-Pelaez 1951) required for Appendix C and Theorem 1 of
Howard H. Yang, Nikolaos Pappas, Tony Q. S. Quek, and Martin Haenggi, *Analysis of the Age of
Information in Age-Threshold Slotted ALOHA*, `arXiv:2306.09787v1`, using only standard Lean
axioms: uniform boundedness and change of variables for the sine integral, Fubini representation
of truncated characteristic-function integrals, inner/outer and unconditional symmetric-truncation
limits, `Ioi 0` integrable inversion formulas (midpoint and continuity-point forms), and positive
random-variable Mellin-transform forms (`E[Z^{j ω}]`).

## Main declarations

- `Papers.arxiv_2306_09787.exists_bound_sineIntegral`,
  `Papers.arxiv_2306_09787.integral_sin_mul_div_eq_sign_sub`,
  `Papers.arxiv_2306_09787.integral_sin_mul_div_zero_eq_sign`,
  `Papers.arxiv_2306_09787.tendsto_integral_sin_mul_div_nhdsWithin_zero`,
  `Papers.arxiv_2306_09787.tendsto_integral_sin_mul_div_atTop_real`,
  `Papers.arxiv_2306_09787.tendsto_integral_sin_mul_div_symm_atTop`,
  `Papers.arxiv_2306_09787.gilPelaez_truncated_integral_eq`,
  `Papers.arxiv_2306_09787.tendsto_gilPelaez_of_probMeasure_inner`,
  `Papers.arxiv_2306_09787.tendsto_gilPelaez_of_probMeasure_outer`,
  `Papers.arxiv_2306_09787.tendsto_gilPelaez_symm_of_probMeasure`,
  `Papers.arxiv_2306_09787.gilPelaez_probMeasure_eq_midpoint`,
  `Papers.arxiv_2306_09787.gilPelaez_probMeasure_eq_Iio`,
  `Papers.arxiv_2306_09787.charFun_map_log_eq_integral_cpow`,
  `Papers.arxiv_2306_09787.tendsto_gilPelaez_symm_posRV`,
  `Papers.arxiv_2306_09787.gilPelaez_posRV_eq_midpoint`,
  `Papers.arxiv_2306_09787.gilPelaez_posRV_eq_lt`.

## Source correspondence

- `WiOpt.2023-v1.tex` (`arXiv:2306.09787v1`):
  - Appendix C, Eq. (46): Gil-Pelaez CDF inversion formula for a positive random variable via
    imaginary moments `E[Z^{j ω}]`.
-/

public section

namespace Papers.arxiv_2306_09787

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Sine Integral Bounds and Gil-Pelaez Inversion Theorem -/

private theorem ae_ne_zero_volume : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

private theorem intervalIntegral_sin_div_eq_sinc (a b : ℝ) :
    ∫ x in a..b, Real.sin x / x = ∫ x in a..b, Real.sinc x :=
  intervalIntegral.integral_congr_ae <| ae_ne_zero_volume.mono fun _ hx _ ↦
    (Real.sinc_of_ne_zero hx).symm

private theorem continuous_sineIntegral :
    Continuous (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.sin x / x) := by
  have hEq : (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.sin x / x) =
      fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.sinc x :=
    funext fun T ↦ intervalIntegral_sin_div_eq_sinc 0 T
  rw [hEq]
  exact intervalIntegral.continuous_primitive
    (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0

private theorem intervalIntegrable_sin_div (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin x / x) volume a b :=
  (Real.continuous_sinc.intervalIntegrable a b).congr_ae <|
    ae_restrict_of_ae (ae_ne_zero_volume.mono fun _ hx ↦ Real.sinc_of_ne_zero hx)

/-- The sine integral `T ↦ ∫ x in 0..T, sin x / x` is uniformly bounded on `[0, ∞)`. -/
theorem exists_bound_sineIntegral :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 ≤ T → |∫ x in (0 : ℝ)..T, Real.sin x / x| ≤ M := by
  have hlim := TauCeti.Contour.tendsto_integral_sin_div_atTop
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨R₀, hR₀⟩ := hlim 1 zero_lt_one
  let R₁ := max R₀ 0
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_sineIntegral.abs.continuousOn (s := Icc 0 R₁))
  refine ⟨max (max M₁ (Real.pi / 2 + 1)) 0, le_max_right _ _, fun T hT ↦ ?_⟩
  by_cases hTR : T ≤ R₁
  · have h1 := hM₁ T ⟨hT, hTR⟩
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hdist : dist (∫ x in (0 : ℝ)..T, Real.sin x / x) (Real.pi / 2) < 1 :=
      hR₀ T ((le_max_left R₀ 0).trans (le_of_not_ge hTR))
    rw [Real.dist_eq] at hdist
    have h1 := abs_sub_abs_le_abs_sub (∫ x in (0 : ℝ)..T, Real.sin x / x) (Real.pi / 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at h1
    exact (by linarith : |∫ x in (0 : ℝ)..T, Real.sin x / x| ≤ Real.pi / 2 + 1).trans
      ((le_max_right _ _).trans (le_max_left _ _))

private theorem integral_sin_mul_div_pos {a : ℝ} (ha : 0 < a) (ε R : ℝ) :
    ∫ ω in ε..R, Real.sin (a * ω) / ω =
      (∫ x in (0 : ℝ)..(a * R), Real.sin x / x) - ∫ x in (0 : ℝ)..(a * ε), Real.sin x / x := by
  have ha0 : a ≠ 0 := ha.ne'
  have hscale :
      ∫ ω in ε..R, Real.sin (a * ω) / ω = ∫ u in (a * ε)..(a * R), Real.sin u / u := by
    have h1 : (fun ω : ℝ ↦ Real.sin (a * ω) / ω) =
        fun ω : ℝ ↦ a * (Real.sin (a * ω) / (a * ω)) := by
      ext ω; field_simp [ha0]
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.sin u / u) ha0]
    simp [smul_eq_mul, mul_inv_cancel_left₀ ha0]
  rw [hscale]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_div 0 (a * ε)) (intervalIntegrable_sin_div (a * ε) (a * R))
  linarith

/-- Change-of-variables representation of `∫ ω in ε..R, sin (a * ω) / ω` via the sine integral. -/
theorem integral_sin_mul_div_eq_sign_sub (a ε R : ℝ) :
    ∫ ω in ε..R, Real.sin (a * ω) / ω =
      (if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0) *
        ((∫ x in (0 : ℝ)..(|a| * R), Real.sin x / x) -
          ∫ x in (0 : ℝ)..(|a| * ε), Real.sin x / x) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hnot : ¬ (0 < a) := not_lt.mpr ha.le
    have hneg : (fun ω : ℝ ↦ Real.sin (a * ω) / ω) =
        fun ω : ℝ ↦ -(Real.sin ((-a) * ω) / ω) := by
      ext ω; rw [neg_mul, Real.sin_neg, neg_div, neg_neg]
    rw [hneg, intervalIntegral.integral_neg, integral_sin_mul_div_pos (neg_pos.mpr ha) ε R,
      abs_of_neg ha]
    simp only [hnot, ha, ↓reduceIte]
    ring
  · simp
  · rw [abs_of_pos ha]
    simp only [ha, ↓reduceIte, one_mul]
    exact integral_sin_mul_div_pos ha ε R

/-- Change-of-variables representation of `∫ ω in 0..R, sin (a * ω) / ω`. -/
theorem integral_sin_mul_div_zero_eq_sign (a R : ℝ) :
    ∫ ω in (0 : ℝ)..R, Real.sin (a * ω) / ω =
      (if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0) *
        ∫ x in (0 : ℝ)..(|a| * R), Real.sin x / x := by
  rw [integral_sin_mul_div_eq_sign_sub a 0 R]
  simp

private theorem abs_ite_sign_le_one (a : ℝ) :
    |if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0| ≤ 1 := by
  split_ifs <;> norm_num

private theorem ite_sign_mul_pi_div_two (a : ℝ) :
    (if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0) * (Real.pi / 2) =
      if 0 < a then Real.pi / 2 else if a < 0 then -(Real.pi / 2) else 0 := by
  split_ifs <;> ring

/-- For fixed `R` and `a`, the lower-truncated Dirichlet integral converges to the integral from
`0` to `R` as `ε → 0⁺`. -/
theorem tendsto_integral_sin_mul_div_nhdsWithin_zero (a R : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ ω in ε..R, Real.sin (a * ω) / ω) (𝓝[>] 0)
      (𝓝 (∫ ω in (0 : ℝ)..R, Real.sin (a * ω) / ω)) := by
  simp_rw [integral_sin_mul_div_eq_sign_sub a _ R]
  simp only [mul_zero, intervalIntegral.integral_same, sub_zero]
  have hmul : Tendsto (fun ε : ℝ ↦ |a| * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ |a| * ε) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..(|a| * ε), Real.sin x / x) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using continuous_sineIntegral.continuousAt.tendsto.comp hmul
  simpa using (tendsto_const_nhds.sub h0).const_mul
    (if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0)

/-- As `R → ∞`, `∫ ω in 0..R, sin (a * ω) / ω` converges to `(π / 2) * sgn(a)`. -/
theorem tendsto_integral_sin_mul_div_atTop_real (a : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ ω in (0 : ℝ)..R, Real.sin (a * ω) / ω) atTop
      (𝓝 (if 0 < a then Real.pi / 2 else if a < 0 then -(Real.pi / 2) else 0)) := by
  rw [← ite_sign_mul_pi_div_two]
  simp_rw [integral_sin_mul_div_zero_eq_sign a]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (TauCeti.Contour.tendsto_integral_sin_div_atTop.comp
      (Tendsto.const_mul_atTop (abs_pos.mpr ha) tendsto_id)).const_mul _

/-- As `R → ∞`, the symmetric truncation `∫ ω in (1/R)..R, sin (a * ω) / ω` converges to
`(π / 2) * sgn(a)`. -/
theorem tendsto_integral_sin_mul_div_symm_atTop (a : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ ω in (1 / R)..R, Real.sin (a * ω) / ω) atTop
      (𝓝 (if 0 < a then Real.pi / 2 else if a < 0 then -(Real.pi / 2) else 0)) := by
  rw [← ite_sign_mul_pi_div_two]
  simp_rw [integral_sin_mul_div_eq_sign_sub a]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have htop := TauCeti.Contour.tendsto_integral_sin_div_atTop.comp
      (Tendsto.const_mul_atTop (abs_pos.mpr ha) tendsto_id)
    have hinv : Tendsto (fun R : ℝ ↦ |a| * (1 / R)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_mul |a|
    have hbot : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..(|a| * (1 / R)), Real.sin x / x)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using continuous_sineIntegral.continuousAt.tendsto.comp hinv
    have hsub :
        Tendsto (fun R : ℝ ↦ (∫ x in (0 : ℝ)..(|a| * R), Real.sin x / x) -
            ∫ x in (0 : ℝ)..(|a| * (1 / R)), Real.sin x / x) atTop (𝓝 (Real.pi / 2)) := by
      simpa [sub_zero] using htop.sub hbot
    exact hsub.const_mul (if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0)

private theorem im_exp_neg_I_mul_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν] (x ω : ℝ) :
    (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im =
      ∫ y, Real.sin ((y - x) * ω) ∂ν := by
  rw [charFun_apply_real, ← integral_const_mul]
  have hEq :
      (fun y : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
          Complex.exp ((ω : ℂ) * (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ Complex.exp ((((y - x) * ω : ℝ) : ℂ) * Complex.I) := by
    ext y; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hEq]
  have hcont : Continuous fun y : ℝ ↦ Complex.exp ((((y - x) * ω : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).mul continuous_const))
        |>.mul continuous_const)
  have hint : Integrable (fun y : ℝ ↦ Complex.exp ((((y - x) * ω : ℝ) : ℂ) * Complex.I)) ν :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  change Complex.imCLM (∫ y, Complex.exp ((((y - x) * ω : ℝ) : ℂ) * Complex.I) ∂ν) = _
  rw [← Complex.imCLM.integral_comp_comm hint]
  congr 1; ext y; exact Complex.exp_ofReal_mul_I_im ((y - x) * ω)

/-- Fubini representation of the truncated Gil-Pelaez integral on `(ε, R)`. -/
theorem gilPelaez_truncated_integral_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ∫ ω in Ioo ε R,
        (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω =
      ∫ y, (∫ ω in ε..R, Real.sin ((y - x) * ω) / ω) ∂ν := by
  have hstep1 :
      ∫ ω in Ioo ε R,
          (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω =
        ∫ ω in Ioo ε R, ∫ y, Real.sin ((y - x) * ω) / ω ∂ν :=
    setIntegral_congr_fun measurableSet_Ioo fun ω _ ↦ by
      rw [im_exp_neg_I_mul_charFun ν x ω, ← integral_div]
  rw [hstep1]
  have : IsFiniteMeasure (volume.restrict (Ioo ε R)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hprod :
      Integrable (Function.uncurry fun ω y : ℝ ↦ Real.sin ((y - x) * ω) / ω)
        ((volume.restrict (Ioo ε R)).prod ν) := by
    refine Integrable.of_bound (by fun_prop : Measurable
      fun p : ℝ × ℝ ↦ Real.sin ((p.2 - x) * p.1) / p.1).aestronglyMeasurable (1 / ε) ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo ε R)).prod ν), p.1 ∈ Ioo ε R :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hmem] with p hp
    change ‖Real.sin ((p.2 - x) * p.1) / p.1‖ ≤ 1 / ε
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε.trans hp.1)]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hε hp.1.le
  rw [MeasureTheory.integral_integral_swap hprod]
  congr 1; ext y
  rw [intervalIntegral.integral_of_le hεR.le]
  exact MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc

private theorem continuous_integral_sin_mul_div_zero (R : ℝ) :
    Continuous (fun y : ℝ ↦ ∫ ω in (0 : ℝ)..R, Real.sin (y * ω) / ω) := by
  have hEq : (fun y : ℝ ↦ ∫ ω in (0 : ℝ)..R, Real.sin (y * ω) / ω) =
      fun y : ℝ ↦ ∫ ω in (0 : ℝ)..R, y * Real.sinc (y * ω) := by
    ext y
    refine intervalIntegral.integral_congr_ae <| ae_ne_zero_volume.mono fun ω hω _ ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hy hω)]; field_simp [hy]
  rw [hEq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y ω ↦ y * Real.sinc (y * ω))
    (continuous_fst.mul (Real.continuous_sinc.comp (continuous_fst.mul continuous_snd))) 0 R

private theorem continuous_integral_sin_mul_div (ε R : ℝ) :
    Continuous (fun y : ℝ ↦ ∫ ω in ε..R, Real.sin (y * ω) / ω) := by
  have hEq : (fun y : ℝ ↦ ∫ ω in ε..R, Real.sin (y * ω) / ω) =
      fun y : ℝ ↦ (∫ ω in (0 : ℝ)..R, Real.sin (y * ω) / ω) -
        ∫ ω in (0 : ℝ)..ε, Real.sin (y * ω) / ω := by
    ext y
    rw [integral_sin_mul_div_eq_sign_sub, integral_sin_mul_div_zero_eq_sign,
      integral_sin_mul_div_zero_eq_sign]
    ring
  rw [hEq]
  exact (continuous_integral_sin_mul_div_zero R).sub (continuous_integral_sin_mul_div_zero ε)

private theorem abs_integral_sin_mul_div_le {M : ℝ}
    (hM : ∀ T : ℝ, 0 ≤ T → |∫ x in (0 : ℝ)..T, Real.sin x / x| ≤ M)
    {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) (a : ℝ) :
    |∫ ω in ε..R, Real.sin (a * ω) / ω| ≤ 2 * M := by
  rw [integral_sin_mul_div_eq_sign_sub, abs_mul]
  calc
    |if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0| *
        |(∫ u in (0 : ℝ)..(|a| * R), Real.sin u / u) -
          ∫ u in (0 : ℝ)..(|a| * ε), Real.sin u / u|
        ≤ 1 * (|∫ u in (0 : ℝ)..(|a| * R), Real.sin u / u| +
          |∫ u in (0 : ℝ)..(|a| * ε), Real.sin u / u|) := by
        gcongr; exacts [abs_ite_sign_le_one a, abs_sub _ _]
    _ ≤ 1 * (M + M) := by
        gcongr
        · exact hM _ (mul_nonneg (abs_nonneg _) hR)
        · exact hM _ (mul_nonneg (abs_nonneg _) hε)
    _ = 2 * M := by ring

/-- Inner limit of the Gil-Pelaez integral as `ε → 0⁺` for fixed `R > 0`. -/
theorem tendsto_gilPelaez_of_probMeasure_inner (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ ω in Ioo ε R,
          (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω)
      (𝓝[>] 0)
      (𝓝 (∫ y, (∫ ω in (0 : ℝ)..R, Real.sin ((y - x) * ω) / ω) ∂ν)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_sineIntegral
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ ω in Ioo ε R,
          (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω =
        ∫ y, (∫ ω in ε..R, Real.sin ((y - x) * ω) / ω) ∂ν := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact gilPelaez_truncated_integral_eq ν x hε.1 hε.2
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ 2 * M)
    (Eventually.of_forall fun ε ↦ ((continuous_integral_sin_mul_div ε R).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable)
    ?_ (integrable_const (2 * M))
    (Eventually.of_forall fun y ↦ tendsto_integral_sin_mul_div_nhdsWithin_zero (y - x) R)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact Eventually.of_forall fun y ↦ abs_integral_sin_mul_div_le hM (le_of_lt hε) hR.le (y - x)

private theorem integral_sign_sub_pi_div_two (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ∫ y, (if 0 < y - x then Real.pi / 2 else if y - x < 0 then -(Real.pi / 2) else 0) ∂ν =
      (Real.pi / 2) * (ν.real (Ioi x) - ν.real (Iio x)) := by
  have hEq :
      (fun y : ℝ ↦ if 0 < y - x then Real.pi / 2 else if y - x < 0 then -(Real.pi / 2) else 0) =
        fun y : ℝ ↦ (Ioi x).indicator (fun _ ↦ Real.pi / 2) y +
            (Iio x).indicator (fun _ ↦ -(Real.pi / 2)) y := by
    ext y
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · simp [sub_pos.mpr hxy, hxy, not_lt.mpr hxy.le]
    · simp
    · simp [not_lt.mpr (sub_neg.mpr hxy).le, sub_neg.mpr hxy, not_lt.mpr hxy.le, hxy]
  rw [hEq, integral_add ((integrable_const _).indicator measurableSet_Ioi)
      ((integrable_const _).indicator measurableSet_Iio),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  ring

private theorem midpoint_algebra (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    1 / 2 - (1 / Real.pi) * ((Real.pi / 2) * (ν.real (Ioi x) - ν.real (Iio x))) =
      (ν.real (Iio x) + ν.real (Iic x)) / 2 := by
  have hcompl : ν.real (Ioi x) + ν.real (Iic x) = 1 := by
    have hdisj : Disjoint (Ioi x) (Iic x) :=
      Set.disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt.mpr hy2 hy1
    have hunion : Ioi x ∪ Iic x = univ := by
      ext y; simp only [mem_union, mem_Ioi, mem_Iic, mem_univ, iff_true]; exact lt_or_ge x y
    rw [← measureReal_union hdisj measurableSet_Iic, hunion, probReal_univ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  linarith

/-- Outer limit of the Gil-Pelaez integral as `R → ∞`. -/
theorem tendsto_gilPelaez_of_probMeasure_outer (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    Tendsto
      (fun R : ℝ ↦
        1 / 2 - (1 / Real.pi) * ∫ y, (∫ ω in (0 : ℝ)..R, Real.sin ((y - x) * ω) / ω) ∂ν)
      atTop
      (𝓝 ((ν.real (Iio x) + ν.real (Iic x)) / 2)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_sineIntegral
  have hlim :
      Tendsto (fun R : ℝ ↦ ∫ y, (∫ ω in (0 : ℝ)..R, Real.sin ((y - x) * ω) / ω) ∂ν) atTop
        (𝓝 (∫ y, (if 0 < y - x then Real.pi / 2 else
          if y - x < 0 then -(Real.pi / 2) else 0) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ M)
      (Eventually.of_forall fun R ↦ ((continuous_integral_sin_mul_div_zero R).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable)
      ?_ (integrable_const M)
      (Eventually.of_forall fun y ↦ tendsto_integral_sin_mul_div_atTop_real (y - x))
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, integral_sin_mul_div_zero_eq_sign, abs_mul]
    calc
      |if 0 < y - x then (1 : ℝ) else if y - x < 0 then -1 else 0| *
          |∫ u in (0 : ℝ)..(|y - x| * R), Real.sin u / u|
          ≤ 1 * M := by
            gcongr; exacts [abs_ite_sign_le_one _, hM _ (mul_nonneg (abs_nonneg _) hR)]
      _ = M := one_mul M
  rw [integral_sign_sub_pi_div_two] at hlim
  rw [← midpoint_algebra ν x]
  exact tendsto_const_nhds.sub (hlim.const_mul (1 / Real.pi))

/-- Unconditional symmetric-truncation Gil-Pelaez inversion theorem for any probability measure
on `ℝ` (requiring no integrability hypothesis). -/
theorem tendsto_gilPelaez_symm_of_probMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    Tendsto
      (fun R : ℝ ↦
        1 / 2 - (1 / Real.pi) *
          ∫ ω in Ioo (1 / R) R,
            (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω)
      atTop
      (𝓝 ((ν.real (Iio x) + ν.real (Iic x)) / 2)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_sineIntegral
  have hev : ∀ᶠ R : ℝ in atTop,
      ∫ ω in Ioo (1 / R) R,
          (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω =
        ∫ y, (∫ ω in (1 / R)..R, Real.sin ((y - x) * ω) / ω) ∂ν := by
    filter_upwards [Ioi_mem_atTop (1 : ℝ)] with R hR
    have hR1 : 1 < R := hR
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hlt : 1 / R < R := by rw [div_lt_iff₀ hR0]; nlinarith
    exact gilPelaez_truncated_integral_eq ν x (one_div_pos.mpr hR0) hlt
  have hlim :
      Tendsto
        (fun R : ℝ ↦
          ∫ ω in Ioo (1 / R) R,
            (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω)
        atTop
        (𝓝 (∫ y, (if 0 < y - x then Real.pi / 2 else
          if y - x < 0 then -(Real.pi / 2) else 0) ∂ν)) := by
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ 2 * M)
      (Eventually.of_forall fun R ↦ ((continuous_integral_sin_mul_div (1 / R) R).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable)
      ?_ (integrable_const (2 * M))
      (Eventually.of_forall fun y ↦ tendsto_integral_sin_mul_div_symm_atTop (y - x))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    have hR0 : 0 < R := hR
    exact Eventually.of_forall fun y ↦
      abs_integral_sin_mul_div_le hM (one_div_nonneg.mpr hR0.le) hR0.le (y - x)
  rw [integral_sign_sub_pi_div_two] at hlim
  rw [← midpoint_algebra ν x]
  exact tendsto_const_nhds.sub (hlim.const_mul (1 / Real.pi))

private theorem tendsto_setIntegral_Ioo_symm_Ioi {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    Tendsto (fun R : ℝ ↦ ∫ ω in Ioo (1 / R) R, f ω) atTop (𝓝 (∫ ω in Ioi (0 : ℝ), f ω)) := by
  have hev : ∀ᶠ R : ℝ in atTop,
      ∫ ω in Ioo (1 / R) R, f ω = ∫ ω in Ioi (0 : ℝ), (Ioo (1 / R) R).indicator f ω := by
    filter_upwards [Ioi_mem_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := zero_lt_one.trans hR
    have hsub : Ioo (1 / R) R ⊆ Ioi (0 : ℝ) := fun ω hω ↦ (one_div_pos.mpr hR0).trans hω.1
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖f ω‖)
    (Eventually.of_forall fun R ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioo)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self f ω)
    hf.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioi_mem_atTop (max ω (1 / ω))] with R hR
  have hωR : ω < R := (le_max_left _ _).trans_lt hR
  have h1Rω : 1 / R < ω := by
    have h1 : 1 / ω < R := (le_max_right _ _).trans_lt hR
    have hR0 : 0 < R := (one_div_pos.mpr hω).trans h1
    rw [div_lt_iff₀ hR0]
    rw [div_lt_iff₀ hω] at h1
    linarith
  have hmem : ω ∈ Ioo (1 / R) R := ⟨h1Rω, hωR⟩
  exact (indicator_of_mem hmem f).symm

/-- Gil-Pelaez inversion theorem (midpoint form) under integrability on `(0, ∞)`. -/
theorem gilPelaez_probMeasure_eq_midpoint (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ)
    (hInt : IntegrableOn
      (fun ω : ℝ ↦
        (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω)
      (Ioi (0 : ℝ)) volume) :
    1 / 2 - (1 / Real.pi) *
        ∫ ω in Ioi (0 : ℝ),
          (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω =
      (ν.real (Iio x) + ν.real (Iic x)) / 2 :=
  tendsto_nhds_unique
    (tendsto_const_nhds.sub ((tendsto_setIntegral_Ioo_symm_Ioi hInt).const_mul (1 / Real.pi)))
    (tendsto_gilPelaez_symm_of_probMeasure ν x)

/-- Gil-Pelaez inversion theorem at a continuity point `ν {x} = 0`. -/
theorem gilPelaez_probMeasure_eq_Iio (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ)
    (hInt : IntegrableOn
      (fun ω : ℝ ↦
        (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω)
      (Ioi (0 : ℝ)) volume)
    (hzero : ν {x} = 0) :
    1 / 2 - (1 / Real.pi) *
        ∫ ω in Ioi (0 : ℝ),
          (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun ν ω).im / ω =
      ν.real (Iio x) := by
  rw [gilPelaez_probMeasure_eq_midpoint ν x hInt]
  have hIic : ν.real (Iic x) = ν.real (Iio x) := by
    have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
    rw [← Iio_union_right, measureReal_union hdisj (measurableSet_singleton x),
      measureReal_def, measureReal_def, hzero]
    simp
  rw [hIic]; ring

/-- The characteristic function of `log Z` for an a.s. positive random variable `Z` equals the
imaginary moment `E[Z^{i ω}]`. -/
theorem charFun_map_log_eq_integral_cpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_pos : ∀ᵐ ω' ∂P, 0 < Z ω') (ω : ℝ) :
    charFun (P.map (fun ω' ↦ Real.log (Z ω'))) ω =
      ∫ ω', ((Z ω' : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) ∂P := by
  rw [charFun_apply_real]
  have hcont : Continuous fun y : ℝ ↦ Complex.exp ((ω : ℂ) * (y : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hm : Measurable (fun ω' ↦ Real.log (Z ω')) := Real.measurable_log.comp hZ
  rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hZ_pos] with ω' hpos
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le]
  congr 1; ring

private theorem posRV_integrand_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_pos : ∀ᵐ ω' ∂P, 0 < Z ω') {u : ℝ} (hu : 0 < u) (ω : ℝ) :
    ((u : ℂ) ^ (-Complex.I * (ω : ℂ)) *
        ∫ ω', ((Z ω' : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) ∂P).im / ω =
      (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
        charFun (P.map (fun ω' ↦ Real.log (Z ω'))) ω).im / ω := by
  rw [charFun_map_log_eq_integral_cpow hZ hZ_pos ω,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le]
  congr 4; ring

private theorem map_log_measureReal_Iio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_pos : ∀ᵐ ω' ∂P, 0 < Z ω') {u : ℝ} (hu : 0 < u) :
    (P.map (fun ω' ↦ Real.log (Z ω'))).real (Iio (Real.log u)) =
      P.real {ω' | Z ω' < u} := by
  have hm : Measurable (fun ω' ↦ Real.log (Z ω')) := Real.measurable_log.comp hZ
  rw [measureReal_def, Measure.map_apply hm measurableSet_Iio, measureReal_def]
  congr 1
  refine measure_congr (μ := P) ?_
  filter_upwards [hZ_pos] with ω' hpos
  exact Real.log_lt_log_iff hpos hu

private theorem map_log_measureReal_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_pos : ∀ᵐ ω' ∂P, 0 < Z ω') {u : ℝ} (hu : 0 < u) :
    (P.map (fun ω' ↦ Real.log (Z ω'))).real (Iic (Real.log u)) =
      P.real {ω' | Z ω' ≤ u} := by
  have hm : Measurable (fun ω' ↦ Real.log (Z ω')) := Real.measurable_log.comp hZ
  rw [measureReal_def, Measure.map_apply hm measurableSet_Iic, measureReal_def]
  congr 1
  refine measure_congr (μ := P) ?_
  filter_upwards [hZ_pos] with ω' hpos
  exact Real.log_le_log_iff hpos hu

/-- Unconditional symmetric-truncation Gil-Pelaez inversion theorem for an a.s. positive random
variable `Z`. -/
theorem tendsto_gilPelaez_symm_posRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_pos : ∀ᵐ ω' ∂P, 0 < Z ω') {u : ℝ} (hu : 0 < u) :
    Tendsto
      (fun R : ℝ ↦
        1 / 2 - (1 / Real.pi) *
          ∫ ω in Ioo (1 / R) R,
            ((u : ℂ) ^ (-Complex.I * (ω : ℂ)) *
              ∫ ω', ((Z ω' : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) ∂P).im / ω)
      atTop
      (𝓝 ((P.real {ω' | Z ω' < u} + P.real {ω' | Z ω' ≤ u}) / 2)) := by
  have hm : Measurable (fun ω' ↦ Real.log (Z ω')) := Real.measurable_log.comp hZ
  have : IsProbabilityMeasure (P.map (fun ω' ↦ Real.log (Z ω'))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h := tendsto_gilPelaez_symm_of_probMeasure
    (P.map (fun ω' ↦ Real.log (Z ω'))) (Real.log u)
  rw [map_log_measureReal_Iio hZ hZ_pos hu, map_log_measureReal_Iic hZ hZ_pos hu] at h
  simpa only [posRV_integrand_eq hZ hZ_pos hu] using h

/-- Integrable Gil-Pelaez inversion theorem (midpoint form) for an a.s. positive random variable
`Z`. -/
theorem gilPelaez_posRV_eq_midpoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_pos : ∀ᵐ ω' ∂P, 0 < Z ω') {u : ℝ} (hu : 0 < u)
    (hInt : IntegrableOn
      (fun ω : ℝ ↦
        ((u : ℂ) ^ (-Complex.I * (ω : ℂ)) *
          ∫ ω', ((Z ω' : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) ∂P).im / ω)
      (Ioi (0 : ℝ)) volume) :
    1 / 2 - (1 / Real.pi) *
        ∫ ω in Ioi (0 : ℝ),
          ((u : ℂ) ^ (-Complex.I * (ω : ℂ)) *
            ∫ ω', ((Z ω' : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) ∂P).im / ω =
      (P.real {ω' | Z ω' < u} + P.real {ω' | Z ω' ≤ u}) / 2 := by
  have hm : Measurable (fun ω' ↦ Real.log (Z ω')) := Real.measurable_log.comp hZ
  have : IsProbabilityMeasure (P.map (fun ω' ↦ Real.log (Z ω'))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hInt' : IntegrableOn
      (fun ω : ℝ ↦
        (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
          charFun (P.map (fun ω' ↦ Real.log (Z ω'))) ω).im / ω)
      (Ioi (0 : ℝ)) volume := by
    simpa only [posRV_integrand_eq hZ hZ_pos hu] using hInt
  have h := gilPelaez_probMeasure_eq_midpoint
    (P.map (fun ω' ↦ Real.log (Z ω'))) (Real.log u) hInt'
  rw [map_log_measureReal_Iio hZ hZ_pos hu, map_log_measureReal_Iic hZ hZ_pos hu] at h
  simpa only [posRV_integrand_eq hZ hZ_pos hu] using h

/-- Integrable Gil-Pelaez inversion theorem for an a.s. positive random variable `Z` at a
continuity point `P {ω' | Z ω' = u} = 0`. -/
theorem gilPelaez_posRV_eq_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_pos : ∀ᵐ ω' ∂P, 0 < Z ω') {u : ℝ} (hu : 0 < u)
    (hInt : IntegrableOn
      (fun ω : ℝ ↦
        ((u : ℂ) ^ (-Complex.I * (ω : ℂ)) *
          ∫ ω', ((Z ω' : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) ∂P).im / ω)
      (Ioi (0 : ℝ)) volume)
    (hzero : P {ω' | Z ω' = u} = 0) :
    1 / 2 - (1 / Real.pi) *
        ∫ ω in Ioi (0 : ℝ),
          ((u : ℂ) ^ (-Complex.I * (ω : ℂ)) *
            ∫ ω', ((Z ω' : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) ∂P).im / ω =
      P.real {ω' | Z ω' < u} := by
  have hm : Measurable (fun ω' ↦ Real.log (Z ω')) := Real.measurable_log.comp hZ
  have : IsProbabilityMeasure (P.map (fun ω' ↦ Real.log (Z ω'))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hInt' : IntegrableOn
      (fun ω : ℝ ↦
        (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
          charFun (P.map (fun ω' ↦ Real.log (Z ω'))) ω).im / ω)
      (Ioi (0 : ℝ)) volume := by
    simpa only [posRV_integrand_eq hZ hZ_pos hu] using hInt
  have hzero' : (P.map (fun ω' ↦ Real.log (Z ω'))) {Real.log u} = 0 := by
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    have heq : P ((fun ω' ↦ Real.log (Z ω')) ⁻¹' {Real.log u}) = P {ω' | Z ω' = u} := by
      refine measure_congr ?_
      filter_upwards [hZ_pos] with ω' hpos
      exact ⟨fun h ↦ Real.log_injOn_pos hpos hu h, fun h ↦ by simp [h]⟩
    rw [heq, hzero]
  have h := gilPelaez_probMeasure_eq_Iio
    (P.map (fun ω' ↦ Real.log (Z ω'))) (Real.log u) hInt' hzero'
  rw [map_log_measureReal_Iio hZ hZ_pos hu] at h
  simpa only [posRV_integrand_eq hZ hZ_pos hu] using h

end Papers.arxiv_2306_09787
