module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, Yoshiki Otobe, "Power means
   of random variables and characterizations of distributions via fractional calculus",
   arXiv:2312.02698v2, https://arxiv.org/abs/2312.02698v2, DOI:
   https://doi.org/10.37190/0208-4147.00175. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02698.CharacterizationNeg
public import Papers.arxiv_2312_02698.PositiveOrder

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Distribution Characterizations via Positive-Order Fractional Moments

Formalization of the second half of Section 4 (`sec:char`, `main.tex:653-750`) of *Power means
of random variables and characterizations of distributions via fractional calculus*
(`arXiv:2312.02698`), covering analyticity of positive-order complex moments in the exponent and
in the shift parameter, and uniqueness of Borel probability measures on `\mathbb{R}` with finite
`M`-th absolute moment from positive-order fractional moments on determining sets.

## Main declarations

- `differentiableOn_expect_cpow_rightHalfStrip`, `deriv_expect_cpow_rightHalfStrip`: holomorphicity
  and derivative formula `\frac{d}{d\lambda} E[Z^\lambda] = E[Z^\lambda \log Z]` on `V_M` when
  `E[|Z|^M] < \infty` (Lemma 4.5).
- `differentiableOn_expect_add_cpow_pos`, `deriv_expect_add_cpow_pos`: holomorphicity and
  derivative formula `\frac{d}{d\alpha} E[(Z + \alpha)^\lambda] = \lambda E[(Z + \alpha)^{\lambda
  - 1}]` on `\mathbb{H}` for `\lambda \in V` and `\overline{\mathbb{H}}`-valued `Z` with
  `E[|Z|^{\mathrm{Re}(\lambda)}] < \infty` (Lemma 4.6).
- `ProbabilityMeasure.eq_of_fracMomentTransform_pos_shift`,
  `ProbabilityMeasure.eq_of_fracMomentTransform_pos_exp`: characterization of probability measures
  on `\mathbb{R}` with finite `M`-th absolute moment from positive-order fractional moments on
  determining sets (Theorem 4.7).

## Source correspondence

- Lemma 4.5 (`main.tex:660-665`, `\label{lem:hol-frac-power-posi}`):
  `differentiableOn_expect_cpow_rightHalfStrip`, `deriv_expect_cpow_rightHalfStrip`.
- Lemma 4.6 (`main.tex:672-679`, `\label{lem:hol-frac-auxiliary-posi}`):
  `differentiableOn_expect_add_cpow_pos`, `deriv_expect_add_cpow_pos`.
- Theorem 4.7 (`main.tex:685-739`, `\label{thm:char-R-posi}`):
  `ProbabilityMeasure.eq_of_fracMomentTransform_pos_shift`,
  `ProbabilityMeasure.eq_of_fracMomentTransform_pos_exp`.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### Lemma 4.5: Holomorphicity of `λ ↦ E[Z^λ]` on `V_M` -/

private lemma measurable_cpow_const_pos {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℂ}
    (hf : Measurable f) (c : ℂ) : Measurable (fun ω ↦ f ω ^ c) := by
  have heq : (fun ω ↦ f ω ^ c) = fun ω ↦ if f ω = 0 then (if c = 0 then (1 : ℂ) else 0) else
      Complex.exp (Complex.log (f ω) * c) := by
    ext ω; by_cases h : f ω = 0 <;> simp [Complex.cpow_def, h]
  rw [heq]
  exact Measurable.ite (hf (measurableSet_singleton 0)) measurable_const
    (Complex.measurable_exp.comp ((Complex.measurable_log.comp hf).mul_const c))

private lemma abs_log_norm_le_inv_mul_rpow_pos {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    |Real.log x| ≤ ε⁻¹ * x ^ ε := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [abs_of_nonneg (Real.log_nonneg hx)]
  have h1 : ε * Real.log x ≤ Real.exp (ε * Real.log x) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) ε]
  calc
    Real.log x = ε⁻¹ * (ε * Real.log x) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * Real.exp (ε * Real.log x) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)

private lemma norm_cpow_mul_log_le_pos {z lam : ℂ} {M σ₁ σ₂ B : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : σ₂ < M)
    (hre₁ : σ₁ ≤ lam.re) (hre₂ : lam.re ≤ σ₂) (himB : |lam.im| ≤ B) :
    ‖z ^ lam * Complex.log z‖ ≤
      Real.exp (π * B) * ((2 / σ₁ + π) + (2 / (M - σ₂) + π) * ‖z‖ ^ M) := by
  have hlam_pos : 0 < lam.re := hσ₁.trans_le hre₁
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam_pos
  by_cases hz0 : z = 0
  · subst hz0
    rw [Complex.zero_cpow hlam_ne, zero_mul, norm_zero]
    have hM_pos : 0 < M := hσ₁.trans (lt_of_le_of_lt (hre₁.trans hre₂) hσ₂)
    have : 0 < M - σ₂ := by linarith
    positivity
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlog_norm : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + π := by
      calc
        ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
          Complex.norm_le_abs_re_add_abs_im _
        _ = |Real.log ‖z‖| + |z.arg| := by simp [Complex.log_re, Complex.log_im]
        _ ≤ |Real.log ‖z‖| + π := add_le_add_right (Complex.abs_arg_le_pi z) _
    have hcpow_norm : ‖z ^ lam‖ ≤ ‖z‖ ^ lam.re * Real.exp (π * B) := by
      calc
        ‖z ^ lam‖ ≤ ‖z‖ ^ lam.re * Real.exp (π * |lam.im|) := norm_cpow_le_norm_rpow_mul_exp hz0
        _ ≤ ‖z‖ ^ lam.re * Real.exp (π * B) := by gcongr
    rw [norm_mul]
    rcases le_or_gt ‖z‖ 1 with hle1 | hgt1
    · let ε : ℝ := σ₁ / 2
      have hε : 0 < ε := half_pos hσ₁
      have hinv_ge1 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hnorm_pos).mpr hle1
      have hlog_le : |Real.log ‖z‖| ≤ ε⁻¹ * ‖z‖ ^ (-ε) := by
        rw [← abs_neg, ← Real.log_inv, Real.rpow_neg hnorm_pos.le, ← Real.inv_rpow hnorm_pos.le]
        exact abs_log_norm_le_inv_mul_rpow_pos hinv_ge1 hε
      have hexp_nonneg : 0 ≤ lam.re - ε := by dsimp [ε]; linarith
      have hpow1 : ‖z‖ ^ lam.re * |Real.log ‖z‖| ≤ 2 / σ₁ := by
        calc
          ‖z‖ ^ lam.re * |Real.log ‖z‖| ≤ ‖z‖ ^ lam.re * (ε⁻¹ * ‖z‖ ^ (-ε)) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hnorm_pos.le _)
          _ = ε⁻¹ * (‖z‖ ^ lam.re * ‖z‖ ^ (-ε)) := by ring
          _ = ε⁻¹ * ‖z‖ ^ (lam.re - ε) := by rw [← Real.rpow_add hnorm_pos, sub_eq_add_neg]
          _ ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left
              (Real.rpow_le_one hnorm_pos.le hle1 hexp_nonneg) (inv_nonneg.mpr hε.le)
          _ = 2 / σ₁ := by dsimp [ε]; field_simp [hσ₁.ne']
      have hpow2 : ‖z‖ ^ lam.re ≤ 1 := Real.rpow_le_one hnorm_pos.le hle1 hlam_pos.le
      have hsub : ‖z‖ ^ lam.re * ‖Complex.log z‖ ≤ 2 / σ₁ + π := by
        calc
          ‖z‖ ^ lam.re * ‖Complex.log z‖ ≤ ‖z‖ ^ lam.re * (|Real.log ‖z‖| + π) :=
            mul_le_mul_of_nonneg_left hlog_norm (Real.rpow_nonneg hnorm_pos.le _)
          _ = ‖z‖ ^ lam.re * |Real.log ‖z‖| + ‖z‖ ^ lam.re * π := by ring
          _ ≤ 2 / σ₁ + 1 * π := add_le_add hpow1 (mul_le_mul_of_nonneg_right hpow2 Real.pi_pos.le)
          _ = 2 / σ₁ + π := by ring
      calc
        ‖z ^ lam‖ * ‖Complex.log z‖ ≤ (‖z‖ ^ lam.re * Real.exp (π * B)) * ‖Complex.log z‖ :=
          mul_le_mul_of_nonneg_right hcpow_norm (norm_nonneg _)
        _ = Real.exp (π * B) * (‖z‖ ^ lam.re * ‖Complex.log z‖) := by ring
        _ ≤ Real.exp (π * B) * (2 / σ₁ + π) :=
          mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
        _ ≤ Real.exp (π * B) * ((2 / σ₁ + π) + (2 / (M - σ₂) + π) * ‖z‖ ^ M) := by
          refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (Real.exp_pos _).le
          have : 0 < M - σ₂ := by linarith
          positivity
    · let ε : ℝ := (M - σ₂) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hlog_le : |Real.log ‖z‖| ≤ ε⁻¹ * ‖z‖ ^ ε := abs_log_norm_le_inv_mul_rpow_pos hgt1.le hε
      have hexp_le : lam.re + ε ≤ M := by dsimp [ε]; linarith
      have hpow1 : ‖z‖ ^ lam.re * |Real.log ‖z‖| ≤ (2 / (M - σ₂)) * ‖z‖ ^ M := by
        calc
          ‖z‖ ^ lam.re * |Real.log ‖z‖| ≤ ‖z‖ ^ lam.re * (ε⁻¹ * ‖z‖ ^ ε) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hnorm_pos.le _)
          _ = ε⁻¹ * (‖z‖ ^ lam.re * ‖z‖ ^ ε) := by ring
          _ = ε⁻¹ * ‖z‖ ^ (lam.re + ε) := by rw [← Real.rpow_add hnorm_pos]
          _ ≤ ε⁻¹ * ‖z‖ ^ M := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hgt1.le hexp_le) (inv_nonneg.mpr hε.le)
          _ = (2 / (M - σ₂)) * ‖z‖ ^ M := by dsimp [ε]; field_simp [(by linarith : M - σ₂ ≠ 0)]
      have hpow2 : ‖z‖ ^ lam.re ≤ ‖z‖ ^ M :=
        Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
      have hsub : ‖z‖ ^ lam.re * ‖Complex.log z‖ ≤ (2 / (M - σ₂) + π) * ‖z‖ ^ M := by
        calc
          ‖z‖ ^ lam.re * ‖Complex.log z‖ ≤ ‖z‖ ^ lam.re * (|Real.log ‖z‖| + π) :=
            mul_le_mul_of_nonneg_left hlog_norm (Real.rpow_nonneg hnorm_pos.le _)
          _ = ‖z‖ ^ lam.re * |Real.log ‖z‖| + ‖z‖ ^ lam.re * π := by ring
          _ ≤ (2 / (M - σ₂)) * ‖z‖ ^ M + ‖z‖ ^ M * π :=
            add_le_add hpow1 (mul_le_mul_of_nonneg_right hpow2 Real.pi_pos.le)
          _ = (2 / (M - σ₂) + π) * ‖z‖ ^ M := by ring
      calc
        ‖z ^ lam‖ * ‖Complex.log z‖ ≤ (‖z‖ ^ lam.re * Real.exp (π * B)) * ‖Complex.log z‖ :=
          mul_le_mul_of_nonneg_right hcpow_norm (norm_nonneg _)
        _ = Real.exp (π * B) * (‖z‖ ^ lam.re * ‖Complex.log z‖) := by ring
        _ ≤ Real.exp (π * B) * ((2 / (M - σ₂) + π) * ‖z‖ ^ M) :=
          mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
        _ ≤ Real.exp (π * B) * ((2 / σ₁ + π) + (2 / (M - σ₂) + π) * ‖z‖ ^ M) := by
          refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (Real.exp_pos _).le
          positivity

private lemma hasDerivAt_expect_cpow_rightHalfStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ} (_hM : 0 < M)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ M) P)
    {lam₀ : ℂ} (hlam₀ : lam₀ ∈ rightHalfStrip M) :
    HasDerivAt (fun lam ↦ ∫ ω, Z ω ^ lam ∂P) (∫ ω, Z ω ^ lam₀ * Complex.log (Z ω) ∂P) lam₀ := by
  obtain ⟨hlo, hhi⟩ := mem_rightHalfStrip_iff.mp hlam₀
  let r : ℝ := min lam₀.re (M - lam₀.re) / 2
  have hr : 0 < r := half_pos (lt_min hlo (by linarith))
  let σ₁ : ℝ := lam₀.re - r
  let σ₂ : ℝ := lam₀.re + r
  let B : ℝ := |lam₀.im| + r
  have hσ₁ : 0 < σ₁ := by
    have : r ≤ lam₀.re / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    dsimp [σ₁]; linarith
  have hσ₂ : σ₂ < M := by
    have : r ≤ (M - lam₀.re) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    dsimp [σ₂]; linarith
  let bound : Ω → ℝ := fun ω ↦
    Real.exp (π * B) * ((2 / σ₁ + π) + (2 / (M - σ₂) + π) * ‖Z ω‖ ^ M)
  have hbound_int : Integrable bound P :=
    ((integrable_const _).add (hZ_int.const_mul _)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun lam ω ↦ Z ω ^ lam) (F' := fun lam ω ↦ Z ω ^ lam * Complex.log (Z ω))
    (ball_mem_nhds lam₀ hr)
    (Eventually.of_forall fun lam ↦ (measurable_cpow_const_pos hZ_meas lam).aestronglyMeasurable)
    ?_
    ((measurable_cpow_const_pos hZ_meas lam₀).mul
      (Complex.measurable_log.comp hZ_meas)).aestronglyMeasurable
    ?_ hbound_int ?_).2
  · refine (((integrable_const (1 : ℝ)).add hZ_int).const_mul (Real.exp (π * |lam₀.im|))).mono'
      (measurable_cpow_const_pos hZ_meas lam₀).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hlam₀_ne : lam₀ ≠ 0 := fun h ↦ by simp [h] at hlo
    simp only [Pi.add_apply]
    by_cases hZ0 : Z ω = 0
    · rw [hZ0, Complex.zero_cpow hlam₀_ne, norm_zero]
      positivity
    · refine (norm_cpow_le_norm_rpow_mul_exp hZ0).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rcases le_or_gt ‖Z ω‖ 1 with h1 | h1
      · linarith [Real.rpow_le_one (norm_nonneg _) h1 hlo.le,
          Real.rpow_nonneg (norm_nonneg (Z ω)) M]
      · linarith [Real.rpow_le_rpow_of_exponent_le h1.le hhi.le]
  · refine Eventually.of_forall fun ω lam hlam ↦ ?_
    have hdist : ‖lam - lam₀‖ < r := by simpa [dist_eq_norm] using hlam
    have hre_abs : |lam.re - lam₀.re| ≤ r :=
      (Complex.abs_re_le_norm (lam - lam₀)).trans hdist.le
    have him_abs : |lam.im - lam₀.im| ≤ r :=
      (Complex.abs_im_le_norm (lam - lam₀)).trans hdist.le
    exact norm_cpow_mul_log_le_pos hσ₁ hσ₂
      (by linarith [(abs_le.mp hre_abs).1]) (by linarith [(abs_le.mp hre_abs).2])
      (by linarith [(abs_le.mp him_abs).2, abs_sub_abs_le_abs_sub lam.im lam₀.im])
  · refine Eventually.of_forall fun ω lam hlam ↦ ?_
    have hdist : ‖lam - lam₀‖ < r := by simpa [dist_eq_norm] using hlam
    have hre_abs : |lam.re - lam₀.re| ≤ r :=
      (Complex.abs_re_le_norm (lam - lam₀)).trans hdist.le
    have hlam_pos : 0 < lam.re := by linarith [(abs_le.mp hre_abs).1, hσ₁]
    by_cases hZ0 : Z ω = 0
    · simp only [hZ0, Complex.log_zero, mul_zero]
      have hcongr : (fun s : ℂ ↦ (0 : ℂ) ^ s) =ᶠ[𝓝 lam] fun _ ↦ (0 : ℂ) := by
        have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
        filter_upwards [hopen.mem_nhds hlam_pos] with s (hs : 0 < s.re)
        exact Complex.zero_cpow (fun h ↦ by simp [h] at hs)
      exact (hasDerivAt_const lam (0 : ℂ)).congr_of_eventuallyEq hcongr
    · simpa using (hasDerivAt_id lam).const_cpow (Or.inl hZ0)

/-- Lemma 4.5 (`main.tex:660-665`, `lem:hol-frac-power-posi`): for `M > 0` and a complex-valued
random variable `Z` with `E[|Z|^M] < \infty`, `\lambda \mapsto E[Z^\lambda]` is holomorphic on
`V_M = \{0 < \mathrm{Re}(\lambda) < M\}`. -/
theorem differentiableOn_expect_cpow_rightHalfStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ} (hM : 0 < M)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ M) P) :
    DifferentiableOn ℂ (fun lam ↦ ∫ ω, Z ω ^ lam ∂P) (rightHalfStrip M) := fun _ hlam ↦
  (hasDerivAt_expect_cpow_rightHalfStrip hM hZ_meas hZ_int
    hlam).differentiableAt.differentiableWithinAt

/-- Derivative formula in Lemma 4.5 (`main.tex:664`, `lem:hol-frac-power-posi`):
`\frac{d}{d\lambda} E[Z^\lambda] = E[Z^\lambda \log Z]` for `\lambda \in V_M` (with the
convention `0^\lambda \log 0 = 0`). -/
theorem deriv_expect_cpow_rightHalfStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ} (hM : 0 < M)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ M) P)
    {lam : ℂ} (hlam : lam ∈ rightHalfStrip M) :
    deriv (fun lam ↦ ∫ ω, Z ω ^ lam ∂P) lam = ∫ ω, Z ω ^ lam * Complex.log (Z ω) ∂P :=
  (hasDerivAt_expect_cpow_rightHalfStrip hM hZ_meas hZ_int hlam).deriv

/-! ### Lemma 4.6: Holomorphicity of `α ↦ E[(Z + α)^λ]` on `ℍ` for `λ ∈ V` -/

private lemma integrable_norm_add_rpow_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ_meas : Measurable Z) {p : ℝ} (hp : 0 ≤ p)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) P) (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun ω ↦ (‖Z ω‖ + R) ^ p) P := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  · refine ((hZ_int.add (integrable_const (R ^ p))).const_mul ((2 : ℝ) ^ p)).mono'
      (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    simp only [Pi.add_apply]
    have hle : ‖Z ω‖ + R ≤ 2 * max ‖Z ω‖ R := by
      linarith [le_max_left ‖Z ω‖ R, le_max_right ‖Z ω‖ R]
    calc
      (‖Z ω‖ + R) ^ p ≤ (2 * max ‖Z ω‖ R) ^ p := Real.rpow_le_rpow (by positivity) hle hp_pos.le
      _ = 2 ^ p * (max ‖Z ω‖ R) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
      _ ≤ 2 ^ p * (‖Z ω‖ ^ p + R ^ p) := by
        gcongr
        rcases le_total ‖Z ω‖ R with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hR _)

private lemma hasDerivAt_expect_add_cpow_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ rightHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P)
    {α₀ : ℂ} (hα₀ : α₀ ∈ upperHalfPlane) :
    HasDerivAt (fun α ↦ ∫ ω, (Z ω + α) ^ lam ∂P) (lam * ∫ ω, (Z ω + α₀) ^ (lam - 1) ∂P) α₀ := by
  have hlam_pos : 0 < lam.re := mem_rightHalfPlane_iff.mp hlam
  have hα₀_pos : 0 < α₀.im := mem_upperHalfPlane_iff.mp hα₀
  let r : ℝ := α₀.im / 2
  have hr : 0 < r := half_pos hα₀_pos
  let R : ℝ := ‖α₀‖ + r
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let bound : Ω → ℝ := fun ω ↦
    ‖lam‖ * Real.exp (π * |lam.im|) * (r ^ (lam.re - 1) + (1 + (‖Z ω‖ + R) ^ lam.re))
  have hbound_int : Integrable bound P :=
    ((integrable_const _).add
      ((integrable_const (1 : ℝ)).add
        (integrable_norm_add_rpow_of_nonneg hZ_meas hlam_pos.le hZ_int R hR))).const_mul _
  have hderiv :
      HasDerivAt (fun α ↦ ∫ ω, (Z ω + α) ^ lam ∂P)
        (∫ ω, lam * (Z ω + α₀) ^ (lam - 1) ∂P) α₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun α ω ↦ (Z ω + α) ^ lam)
      (F' := fun α ω ↦ lam * (Z ω + α) ^ (lam - 1))
      (ball_mem_nhds α₀ hr)
      (Eventually.of_forall fun α ↦
        (measurable_cpow_const_pos (hZ_meas.add_const α) lam).aestronglyMeasurable)
      ?_
      (measurable_const.mul
        (measurable_cpow_const_pos (hZ_meas.add_const α₀) (lam - 1))).aestronglyMeasurable
      ?_ hbound_int ?_).2
    · refine ((integrable_norm_add_rpow_of_nonneg hZ_meas hlam_pos.le hZ_int
          ‖α₀‖ (norm_nonneg _)).const_mul (Real.exp (π * |lam.im|))).mono'
        (measurable_cpow_const_pos (hZ_meas.add_const α₀) lam).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have him_pos : 0 < (Z ω + α₀).im := by
        simp; linarith [mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)]
      have hne : Z ω + α₀ ≠ 0 := fun h ↦ by simp [h] at him_pos
      refine (norm_cpow_le_norm_rpow_mul_exp hne).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (Z ω) α₀) hlam_pos.le)
        (Real.exp_pos _).le
    · refine Eventually.of_forall fun ω α hα ↦ ?_
      have hdist : ‖α - α₀‖ < r := by simpa [dist_eq_norm] using hα
      have him_abs : |α.im - α₀.im| ≤ r :=
        (Complex.abs_im_le_norm (α - α₀)).trans hdist.le
      have him : r ≤ (Z ω + α).im := by
        simp [r] at him_abs ⊢
        linarith [(abs_le.mp him_abs).1, mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)]
      have him_pos : 0 < (Z ω + α).im := hr.trans_le him
      have hne : Z ω + α ≠ 0 := fun h ↦ by simp [h] at him_pos
      have hnorm_ge : r ≤ ‖Z ω + α‖ := by
        have := Complex.abs_im_le_norm (Z ω + α)
        rw [abs_of_pos him_pos] at this
        exact him.trans this
      have hnorm_le : ‖Z ω + α‖ ≤ ‖Z ω‖ + R := by
        calc
          ‖Z ω + α‖ ≤ ‖Z ω‖ + ‖α‖ := norm_add_le _ _
          _ ≤ ‖Z ω‖ + (‖α₀‖ + r) := by
            have := norm_sub_norm_le α α₀
            linarith
      have hre1 : (lam - 1).re = lam.re - 1 := by simp
      have him1 : (lam - 1).im = lam.im := by simp
      rw [norm_mul]
      have hcpow_le : ‖(Z ω + α) ^ (lam - 1)‖ ≤
          Real.exp (π * |lam.im|) * (r ^ (lam.re - 1) + (1 + (‖Z ω‖ + R) ^ lam.re)) := by
        refine (norm_cpow_le_norm_rpow_mul_exp hne).trans ?_
        rw [hre1, him1, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rcases le_or_gt (lam.re - 1) 0 with hle0 | hgt0
        · refine le_add_of_le_of_nonneg
            (Real.rpow_le_rpow_of_nonpos hr hnorm_ge hle0) (by positivity)
        · refine le_add_of_nonneg_of_le (Real.rpow_nonneg hr.le _) ?_
          calc
            ‖Z ω + α‖ ^ (lam.re - 1) ≤ (‖Z ω‖ + R) ^ (lam.re - 1) :=
              Real.rpow_le_rpow (norm_nonneg _) hnorm_le hgt0.le
            _ ≤ 1 + (‖Z ω‖ + R) ^ lam.re := by
              rcases le_or_gt (‖Z ω‖ + R) 1 with h1 | h1
              · linarith [Real.rpow_le_one (by positivity) h1 hgt0.le,
                  Real.rpow_nonneg (by positivity : 0 ≤ ‖Z ω‖ + R) lam.re]
              · linarith
                  [Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : lam.re - 1 ≤ lam.re)]
      calc
        ‖lam‖ * ‖(Z ω + α) ^ (lam - 1)‖
            ≤ ‖lam‖ * (Real.exp (π * |lam.im|) * (r ^ (lam.re - 1) + (1 + (‖Z ω‖ + R) ^ lam.re))) :=
          mul_le_mul_of_nonneg_left hcpow_le (norm_nonneg _)
        _ = bound ω := by dsimp [bound]; ring
    · refine Eventually.of_forall fun ω α hα ↦ ?_
      have hdist : ‖α - α₀‖ < r := by simpa [dist_eq_norm] using hα
      have him_abs : |α.im - α₀.im| ≤ r :=
        (Complex.abs_im_le_norm (α - α₀)).trans hdist.le
      have him : r ≤ (Z ω + α).im := by
        simp [r] at him_abs ⊢
        linarith [(abs_le.mp him_abs).1, mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)]
      have hslit : Z ω + α ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (hr.trans_le him).ne')
      have h1 : HasDerivAt (fun β : ℂ ↦ Z ω + β) 1 α := by
        simpa using (hasDerivAt_id α).const_add (Z ω)
      simpa [mul_comm] using (h1.cpow_const hslit)
  rwa [integral_const_mul] at hderiv

/-- Lemma 4.6 (`main.tex:672-679`, `lem:hol-frac-auxiliary-posi`): for `\lambda \in V` and a
`\overline{\mathbb{H}}`-valued random variable `Z` with `E[|Z|^{\mathrm{Re}(\lambda)}] < \infty`,
`\alpha \mapsto E[(Z + \alpha)^\lambda]` is holomorphic on `\mathbb{H}`. -/
theorem differentiableOn_expect_add_cpow_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ rightHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P) :
    DifferentiableOn ℂ (fun α ↦ ∫ ω, (Z ω + α) ^ lam ∂P) upperHalfPlane := fun _ hα ↦
  (hasDerivAt_expect_add_cpow_pos hlam hZ_meas hZ_mem
    hZ_int hα).differentiableAt.differentiableWithinAt

/-- Derivative formula in Lemma 4.6 (`main.tex:677`, `lem:hol-frac-auxiliary-posi`):
`\frac{d}{d\alpha} E[(Z + \alpha)^\lambda] = \lambda E[(Z + \alpha)^{\lambda - 1}]` for
`\alpha \in \mathbb{H}` and `\lambda \in V`. -/
theorem deriv_expect_add_cpow_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ rightHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P)
    {α : ℂ} (hα : α ∈ upperHalfPlane) :
    deriv (fun α ↦ ∫ ω, (Z ω + α) ^ lam ∂P) α = lam * ∫ ω, (Z ω + α) ^ (lam - 1) ∂P :=
  (hasDerivAt_expect_add_cpow_pos hlam hZ_meas hZ_mem hZ_int hα).deriv

/-! ### Theorem 4.7: Characterization of distributions on `ℝ` via positive-order moments -/

private lemma integrable_abs_rpow_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M r : ℝ} (hr0 : 0 ≤ r) (hrM : r ≤ M)
    (hμ_int : Integrable (fun x : ℝ ↦ |x| ^ M) μ) :
    Integrable (fun x : ℝ ↦ |x| ^ r) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ_int).mono'
    (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r)]
  simp only [Pi.add_apply]
  rcases le_or_gt |x| 1 with h1 | h1
  · linarith [Real.rpow_le_one (abs_nonneg x) h1 hr0, Real.rpow_nonneg (abs_nonneg x) M]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1.le hrM]

private lemma norm_one_sub_exp_le_of_re_nonpos_pos {w : ℂ} (hw : w.re ≤ 0) :
    ‖1 - Complex.exp w‖ ≤ ‖w‖ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := by
    intro t _
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).cexp
  have hftc : ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) = Complex.exp w - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [norm_sub_rev, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ ↦ w * Complex.exp ((t : ℂ) * w)) (a := (0 : ℝ)) (b := 1)
    (C := ‖w‖) fun t ht ↦ ?_).trans_eq (by norm_num)
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_mul, Complex.norm_exp]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by simpa using mul_nonpos_of_nonneg_of_nonpos ht.1.le hw))

private lemma norm_one_sub_exp_le_two_mul_norm_rpow {w : ℂ} (hw : w.re ≤ 0)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ‖1 - Complex.exp w‖ ≤ 2 * ‖w‖ ^ c := by
  rcases le_or_gt ‖w‖ 1 with h1 | h1
  · calc
      ‖1 - Complex.exp w‖ ≤ ‖w‖ := norm_one_sub_exp_le_of_re_nonpos_pos hw
      _ ≤ ‖w‖ ^ c := by
        by_cases hw0 : w = 0
        · simp [hw0, Real.zero_rpow hc0.ne']
        · have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          simpa using Real.rpow_le_rpow_of_exponent_ge hp h1 hc1
      _ ≤ 2 * ‖w‖ ^ c := by linarith [Real.rpow_nonneg (norm_nonneg w) c]
  · calc
      ‖1 - Complex.exp w‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_one, Complex.norm_exp]
        exact add_le_add_right (Real.exp_le_one_iff.mpr hw) 1
      _ = 2 * 1 := by ring
      _ ≤ 2 * ‖w‖ ^ c :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow h1.le hc0.le) zero_le_two

private lemma norm_one_sub_charFun_mul_exp_le (η : MeasureTheory.ProbabilityMeasure ℝ)
    {α : ℂ} (hα : α ∈ closedUpperHalfPlane)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hη_c : Integrable (fun x : ℝ ↦ |x| ^ c) (η : Measure ℝ))
    {u : ℝ} (hu : 0 < u) :
    ‖1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)‖ ≤
      4 * ((∫ x : ℝ, |x| ^ c ∂(η : Measure ℝ)) + ‖α‖ ^ c) * u ^ c := by
  have heq :
      1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α) =
        ∫ x : ℝ, (1 - Complex.exp (I * (u : ℂ) * ((x : ℂ) + α))) ∂(η : Measure ℝ) := by
    rw [MeasureTheory.charFun_apply]
    have hprob : (1 : ℂ) = ∫ _x : ℝ, (1 : ℂ) ∂(η : Measure ℝ) := by simp
    have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp (I * (u : ℂ) * ((x : ℂ) + α)))
        (η : Measure ℝ) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (I * (u : ℂ) * ((x : ℂ) + α)).re = -u * α.im := by simp [Complex.mul_re]
      rw [hre]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hu.le) (mem_closedUpperHalfPlane_iff.mp hα)
    rw [integral_sub (integrable_const _) hint_exp, ← hprob]
    have hmul :
        (∫ x : ℝ, Complex.exp ((inner ℝ x u : ℂ) * I) ∂(η : Measure ℝ)) *
          Complex.exp (I * (u : ℂ) * α) =
        ∫ x : ℝ, Complex.exp (I * (u : ℂ) * ((x : ℂ) + α)) ∂(η : Measure ℝ) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]; congr 1; simp [inner]; ring
    rw [hmul]
  rw [heq]
  calc
    ‖∫ x : ℝ, (1 - Complex.exp (I * (u : ℂ) * ((x : ℂ) + α))) ∂(η : Measure ℝ)‖
        ≤ ∫ x : ℝ, ‖1 - Complex.exp (I * (u : ℂ) * ((x : ℂ) + α))‖ ∂(η : Measure ℝ) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, 4 * u ^ c * (|x| ^ c + ‖α‖ ^ c) ∂(η : Measure ℝ) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hη_c.add (integrable_const _)).const_mul _) (Eventually.of_forall fun x ↦ ?_)
      have hre : (I * (u : ℂ) * ((x : ℂ) + α)).re ≤ 0 := by
        have : (I * (u : ℂ) * ((x : ℂ) + α)).re = -u * α.im := by simp [Complex.mul_re]
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le)
          (mem_closedUpperHalfPlane_iff.mp hα)
      refine (norm_one_sub_exp_le_two_mul_norm_rpow hre hc0 hc1).trans ?_
      have hnorm_w : ‖I * (u : ℂ) * ((x : ℂ) + α)‖ ≤ u * (|x| + ‖α‖) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hu.le]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le (x : ℂ) α) hu.le
      calc
        2 * ‖I * (u : ℂ) * ((x : ℂ) + α)‖ ^ c ≤ 2 * (u * (|x| + ‖α‖)) ^ c :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hnorm_w hc0.le) zero_le_two
        _ = (2 * u ^ c) * (|x| + ‖α‖) ^ c := by
          rw [Real.mul_rpow hu.le (by positivity)]; ring
        _ ≤ (2 * u ^ c) * (2 * (|x| ^ c + ‖α‖ ^ c)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hmax : |x| + ‖α‖ ≤ 2 * max |x| ‖α‖ := by
            linarith [le_max_left |x| ‖α‖, le_max_right |x| ‖α‖]
          have h2c : (2 : ℝ) ^ c ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hc1
          calc
            (|x| + ‖α‖) ^ c ≤ (2 * max |x| ‖α‖) ^ c :=
              Real.rpow_le_rpow (by positivity) hmax hc0.le
            _ = 2 ^ c * (max |x| ‖α‖) ^ c :=
              Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))
            _ ≤ 2 * (|x| ^ c + ‖α‖ ^ c) := by
              refine mul_le_mul h2c ?_ (Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _)
                zero_le_two
              rcases le_total |x| ‖α‖ with h | h
              · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
              · rw [max_eq_left h]
                exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
        _ = 4 * u ^ c * (|x| ^ c + ‖α‖ ^ c) := by ring
    _ = 4 * ((∫ x : ℝ, |x| ^ c ∂(η : Measure ℝ)) + ‖α‖ ^ c) * u ^ c := by
      rw [integral_const_mul, integral_add hη_c (integrable_const _)]
      simp; ring

private lemma iteratedDeriv_fracMomentTransform_shift
    {M : ℝ} (_hM : 0 < M) (η : MeasureTheory.ProbabilityMeasure ℝ)
    (hη_int : Integrable (fun x : ℝ ↦ |x| ^ M) (η : Measure ℝ))
    {lam : ℂ} (hlam : lam ∈ rightHalfStrip M)
    (j : ℕ) (hj : (j : ℝ) < lam.re) :
    EqOn (iteratedDeriv j (fun α ↦ fracMomentTransform η α lam))
      (fun α ↦ (∏ m ∈ Finset.range j, (lam - (m : ℂ))) *
        fracMomentTransform η α (lam - (j : ℂ))) upperHalfPlane := by
  obtain ⟨_, hlam_lt_M⟩ := mem_rightHalfStrip_iff.mp hlam
  induction j with
  | zero =>
    intro α _
    simp
  | succ j ih =>
    have hj' : (j : ℝ) < lam.re := by
      have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      linarith
    intro α hα
    rw [iteratedDeriv_succ]
    have hcongr : deriv (iteratedDeriv j (fun β ↦ fracMomentTransform η β lam)) α =
        deriv (fun β ↦ (∏ m ∈ Finset.range j, (lam - (m : ℂ))) *
          fracMomentTransform η β (lam - (j : ℂ))) α :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨upperHalfPlane, isOpen_upperHalfPlane.mem_nhds hα, ih hj'⟩)
    rw [hcongr]
    have hlam_j_mem : lam - (j : ℂ) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff]; simp; linarith
    have hint_j : Integrable (fun x : ℝ ↦ ‖(x : ℂ)‖ ^ (lam - (j : ℂ)).re) (η : Measure ℝ) := by
      have hre : (lam - (j : ℂ)).re = lam.re - (j : ℝ) := by simp
      rw [hre]
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        integrable_abs_rpow_of_le (by linarith) (by linarith) hη_int
    have hdiff_j : DifferentiableAt ℂ
        (fun β ↦ fracMomentTransform η β (lam - (j : ℂ))) α :=
      (differentiableOn_expect_add_cpow_pos (P := (η : Measure ℝ)) hlam_j_mem
        (Z := Complex.ofReal) Complex.measurable_ofReal
        (fun x ↦ by simp [mem_closedUpperHalfPlane_iff]) hint_j).differentiableAt
        (isOpen_upperHalfPlane.mem_nhds hα)
    rw [deriv_const_mul _ hdiff_j]
    simp only [fracMomentTransform_def]
    rw [deriv_expect_add_cpow_pos (P := (η : Measure ℝ)) hlam_j_mem
        (Z := Complex.ofReal) Complex.measurable_ofReal
        (fun x ↦ by simp [mem_closedUpperHalfPlane_iff]) hint_j hα,
      Finset.prod_range_succ]
    have hsub : lam - (j : ℂ) - 1 = lam - ((j + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hsub]
    ring

private lemma hasDerivAt_integral_one_sub_charFun_exp_neg
    {M : ℝ} (η : MeasureTheory.ProbabilityMeasure ℝ)
    (hη_int : Integrable (fun x : ℝ ↦ |x| ^ M) (η : Measure ℝ))
    {delta : ℂ} (hdelta0 : 0 < delta.re) (hdelta1 : delta.re < 1) (hdeltaM : delta.re < M)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ u : ℝ in Ioi (0 : ℝ),
        (1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((s * u : ℝ) : ℂ))) /
          (u : ℂ) ^ (1 + delta))
      (∫ u : ℝ in Ioi (0 : ℝ),
        (u : ℂ) ^ (-delta) * MeasureTheory.charFun (η : Measure ℝ) u *
          Complex.exp (-((s₀ * u : ℝ) : ℂ)))
      s₀ := by
  let r : ℝ := s₀ / 2
  have hr : 0 < r := half_pos hs₀
  have h1delta_pos : 0 < 1 - delta.re := by linarith
  let μ_ioi : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℂ := fun s u ↦
    (1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((s * u : ℝ) : ℂ))) /
      (u : ℂ) ^ (1 + delta)
  let F' : ℝ → ℝ → ℂ := fun s u ↦
    (u : ℂ) ^ (-delta) * MeasureTheory.charFun (η : Measure ℝ) u *
      Complex.exp (-((s * u : ℝ) : ℂ))
  let bound : ℝ → ℝ := fun u ↦ u ^ (-delta.re) * Real.exp (-(r * u))
  have hbound_int : Integrable bound μ_ioi := by
    change IntegrableOn (fun u ↦ u ^ (-delta.re) * Real.exp (-(r * u))) (Ioi 0)
    simpa [sub_sub_cancel_left] using
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1delta_pos hr)
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) μ_ioi := fun s ↦
    ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦
      (ContinuousAt.div
        (continuousAt_const.sub
          ((MeasureTheory.continuous_charFun (μ := (η : Measure ℝ))).continuousAt.mul
            (by fun_prop)))
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne'))
        (Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')))).continuousWithinAt)
      measurableSet_Ioi
  have hF_int : Integrable (F s₀) μ_ioi := by
    let c : ℝ := (delta.re + min 1 M) / 2
    have hc_gt : delta.re < c := by
      have : delta.re < min 1 M := lt_min hdelta1 hdeltaM
      dsimp [c]; linarith
    have hc0 : 0 < c := hdelta0.trans hc_gt
    have hc1 : c ≤ 1 := by
      have : min 1 M ≤ 1 := min_le_left _ _
      dsimp [c]; linarith
    have hcM : c ≤ M := by
      have : min 1 M ≤ M := min_le_right _ _
      dsimp [c]; linarith
    have hη_c : Integrable (fun x : ℝ ↦ |x| ^ c) (η : Measure ℝ) :=
      integrable_abs_rpow_of_le hc0.le hcM hη_int
    let C₀ : ℝ := 4 * ((∫ x : ℝ, |x| ^ c ∂(η : Measure ℝ)) + ‖((s₀ : ℝ) : ℂ) * I‖ ^ c)
    have hC₀ : 0 ≤ C₀ := by
      dsimp [C₀]
      have : 0 ≤ ∫ x : ℝ, |x| ^ c ∂(η : Measure ℝ) :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) c
      positivity
    have h_small : IntegrableOn (F s₀) (Ioc 0 1) := by
      refine (((intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < c - delta.re - 1)).1.congr_fun
        (fun _ _ ↦ rfl) measurableSet_Ioc).const_mul C₀).mono'
        ((hF_meas s₀).mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      have hu0 : 0 < u := hu.1
      dsimp only [F]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre1 : (1 + delta).re = 1 + delta.re := by simp
      rw [hre1]
      have hα_mem : ((s₀ : ℝ) : ℂ) * I ∈ closedUpperHalfPlane := by
        rw [mem_closedUpperHalfPlane_iff]; simp [hs₀.le]
      have hnum_eq :
          1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((s₀ * u : ℝ) : ℂ)) =
          1 - MeasureTheory.charFun (η : Measure ℝ) u *
            Complex.exp (I * (u : ℂ) * (((s₀ : ℝ) : ℂ) * I)) := by
        refine congrArg
          (fun z ↦ 1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp z) ?_
        calc
          (-((s₀ * u : ℝ) : ℂ)) = -(s₀ : ℂ) * (u : ℂ) := by push_cast; ring
          _ = I * (u : ℂ) * (((s₀ : ℝ) : ℂ) * I) := by
            have hI2 : I ^ 2 = -1 := Complex.I_sq
            linear_combination -(s₀ : ℂ) * (u : ℂ) * hI2
      have hnum := norm_one_sub_charFun_mul_exp_le η hα_mem hc0 hc1 hη_c hu0
      rw [← hnum_eq] at hnum
      rw [div_eq_mul_inv, ← Real.rpow_neg hu0.le]
      calc
        ‖1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((s₀ * u : ℝ) : ℂ))‖ *
            u ^ (-(1 + delta.re))
            ≤ (C₀ * u ^ c) * u ^ (-(1 + delta.re)) :=
          mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hu0.le _)
        _ = C₀ * (u ^ c * u ^ (-(1 + delta.re))) := by ring
        _ = C₀ * u ^ (c - delta.re - 1) := by
          rw [← Real.rpow_add hu0]; congr 2; ring
    have h_large : IntegrableOn (F s₀) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt
        (by linarith : -delta.re - 1 < -1) zero_lt_one).const_mul 2).mono'
        ((hF_meas s₀).mono_set (Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_)
      have hu0 : 0 < u := zero_lt_one.trans hu
      dsimp only [F]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre1 : (1 + delta).re = 1 + delta.re := by simp
      rw [hre1, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
      have hnum :
          ‖1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((s₀ * u : ℝ) : ℂ))‖ ≤
            2 := by
        calc
          ‖1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((s₀ * u : ℝ) : ℂ))‖
              ≤ ‖(1 : ℂ)‖ +
                  ‖MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((s₀ * u : ℝ) : ℂ))‖ :=
                norm_sub_le _ _
          _ ≤ 1 + 1 * 1 := by
            rw [norm_one, norm_mul, Complex.norm_exp]
            have hre_exp : (-((s₀ * u : ℝ) : ℂ)).re = -(s₀ * u) := by simp
            rw [hre_exp]
            exact add_le_add_right
              (mul_le_mul (MeasureTheory.norm_charFun_le_one u)
                (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_pos _).le zero_le_one) 1
          _ = 2 := by norm_num
      have hneg : -(1 + delta.re) = -delta.re - 1 := by ring
      rw [hneg]
      exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hu0.le _)
    have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    change IntegrableOn (F s₀) (Ioi 0)
    rw [← hunion]
    exact h_small.union h_large
  have hc1 : ContinuousOn (fun v : ℝ ↦ (v : ℂ) ^ (-delta)) (Ioi 0) :=
    fun v (hv : 0 < v) ↦
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hv.ne')).continuousWithinAt
  have hF'_cont : ContinuousOn (F' s₀) (Ioi 0) :=
    (hc1.mul (MeasureTheory.continuous_charFun (μ := (η : Measure ℝ))).continuousOn).mul
      (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (ball_mem_nhds s₀ hr)
    (Eventually.of_forall hF_meas) hF_int
    (hF'_cont.aestronglyMeasurable measurableSet_Ioi)
    ?_ hbound_int ?_).2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) s hs ↦ ?_
    have hdist : |s - s₀| < r := by simpa [Real.dist_eq] using hs
    have hs_ge : r ≤ s := by dsimp [r] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
    have hre : (-delta).re = -delta.re := by simp
    have hre_exp : (-((s * u : ℝ) : ℂ)).re = -(s * u) := by simp
    rw [hre, hre_exp]
    calc
      u ^ (-delta.re) * ‖MeasureTheory.charFun (η : Measure ℝ) u‖ * Real.exp (-(s * u))
          ≤ u ^ (-delta.re) * 1 * Real.exp (-(r * u)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (MeasureTheory.norm_charFun_le_one u)
          (Real.rpow_nonneg hu.le _))
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs_ge hu.le)))
          (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg hu.le _) zero_le_one)
      _ = u ^ (-delta.re) * Real.exp (-(r * u)) := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) s _ ↦ ?_
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hpow_ne : (u : ℂ) ^ (1 + delta) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hu_ne)
    have h1 : HasDerivAt (fun t : ℝ ↦ -((t * u : ℝ) : ℂ)) (-(u : ℂ)) s := by
      have : (fun t : ℝ ↦ -((t * u : ℝ) : ℂ)) = fun t : ℝ ↦ (t : ℂ) * (-(u : ℂ)) := by
        ext t; push_cast; ring
      rw [this]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (-(u : ℂ))
    have h2 : HasDerivAt
        (fun t : ℝ ↦ 1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((t * u : ℝ) : ℂ)))
        (MeasureTheory.charFun (η : Measure ℝ) u *
          (Complex.exp (-((s * u : ℝ) : ℂ)) * (u : ℂ))) s := by
      have h2' := ((h1.cexp).const_mul (MeasureTheory.charFun (η : Measure ℝ) u)).const_sub (1 : ℂ)
      convert h2' using 1
      ring
    have h3 := h2.div_const ((u : ℂ) ^ (1 + delta))
    convert h3 using 1
    dsimp only [F']
    have hpow_split : (u : ℂ) ^ (1 + delta) = (u : ℂ) * (u : ℂ) ^ delta := by
      rw [Complex.cpow_add _ _ hu_ne, Complex.cpow_one]
    have hpow_neg : (u : ℂ) ^ (-delta) = ((u : ℂ) ^ delta)⁻¹ := Complex.cpow_neg _ _
    rw [hpow_split, hpow_neg]
    field_simp [hu_ne, Complex.cpow_ne_zero_iff.mpr (Or.inl hu_ne)]

private lemma iteratedDeriv_eqOn_of_eqOn {f g : ℂ → ℂ} {s : Set ℂ}
    (hfg : EqOn f g s) (hs : IsOpen s) (n : ℕ) :
    EqOn (iteratedDeriv n f) (iteratedDeriv n g) s := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, ih⟩)

/-- Theorem 4.7 (i) (`main.tex:685-691`, `thm:char-R-posi`): let `M > 0` and
`\mu, \nu \in \mathcal{P}(\mathbb{R})` satisfy `\int |x|^M \, \mu(dx) + \int |x|^M \, \nu(dx) <
\infty`. If there exist `\lambda \in V_M` with `\mathrm{Re}(\lambda) \notin \mathbb{N}` and a
determining set `D_\lambda` of `(\mathbb{H}, \mathcal{F}_{(\cdot, \lambda)})` such that
`F_\mu(\alpha, \lambda) = F_\nu(\alpha, \lambda)` for all `\alpha \in D_\lambda`, then
`\mu = \nu`. -/
theorem ProbabilityMeasure.eq_of_fracMomentTransform_pos_shift
    {M : ℝ} (hM : 0 < M)
    {μ ν : MeasureTheory.ProbabilityMeasure ℝ}
    (hμ_int : Integrable (fun x : ℝ ↦ |x| ^ M) (μ : Measure ℝ))
    (hν_int : Integrable (fun x : ℝ ↦ |x| ^ M) (ν : Measure ℝ))
    {lam : ℂ} (hlam : lam ∈ rightHalfStrip M) (hlam_nat : ∀ m : ℕ, lam.re ≠ (m : ℝ))
    {D : Set ℂ} (hD : IsDeterminingSet upperHalfPlane (fracMomentFamilyByShift lam) D)
    (heq : ∀ α ∈ D, fracMomentTransform μ α lam = fracMomentTransform ν α lam) :
    μ = ν := by
  obtain ⟨hlam_pos, hlam_lt_M⟩ := mem_rightHalfStrip_iff.mp hlam
  have h_uhp : EqOn (fun α ↦ fracMomentTransform μ α lam) (fun α ↦ fracMomentTransform ν α lam)
      upperHalfPlane :=
    hD.2 _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ heq
  let k : ℕ := Nat.floor lam.re
  let delta : ℂ := lam - (k : ℂ)
  have hk_le : (k : ℝ) ≤ lam.re := Nat.floor_le hlam_pos.le
  have hk_lt : (k : ℝ) < lam.re := lt_of_le_of_ne hk_le (fun h ↦ hlam_nat k h.symm)
  have hdelta0 : 0 < delta.re := by simp [delta]; linarith
  have hdelta1 : delta.re < 1 := by
    have : lam.re < (k : ℝ) + 1 := Nat.lt_floor_add_one lam.re
    simp [delta]; linarith
  have hdeltaM : delta.re < M := by
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    simp [delta]; linarith
  have hdelta_mem : delta ∈ rightHalfPlane := mem_rightHalfPlane_iff.mpr hdelta0
  have hdelta_nat : ∀ m : ℕ, delta.re ≠ (m : ℝ) := by
    intro m hm
    rcases m with _ | m
    · simp at hm; linarith
    · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
  have h_delta_uhp : ∀ α ∈ upperHalfPlane,
      fracMomentTransform μ α delta = fracMomentTransform ν α delta := by
    intro α hα
    have hiter_eq : iteratedDeriv k (fun β ↦ fracMomentTransform μ β lam) α =
        iteratedDeriv k (fun β ↦ fracMomentTransform ν β lam) α :=
      iteratedDeriv_eqOn_of_eqOn h_uhp isOpen_upperHalfPlane k hα
    rw [iteratedDeriv_fracMomentTransform_shift hM μ hμ_int hlam k hk_lt hα,
      iteratedDeriv_fracMomentTransform_shift hM ν hν_int hlam k hk_lt hα] at hiter_eq
    have hprod_ne : (∏ m ∈ Finset.range k, (lam - (m : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
      have hm_lt : (m : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hm)
      intro h0
      have hre := congrArg Complex.re h0; simp at hre; linarith
    exact mul_left_cancel₀ hprod_ne hiter_eq
  have hGamma_ne : Complex.Gamma (1 - delta) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hdelta_ne : delta ≠ 0 := fun h ↦ by simp [h] at hdelta0
  have hpref_ne : (I : ℂ) ^ delta * delta / Complex.Gamma (1 - delta) ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl I_ne_zero)) hdelta_ne)
      hGamma_ne
  have h_sub_int : ∀ s : ℝ, 0 < s →
      (∫ u : ℝ in Ioi (0 : ℝ),
        (1 - MeasureTheory.charFun (μ : Measure ℝ) u * Complex.exp (-((s * u : ℝ) : ℂ))) /
          (u : ℂ) ^ (1 + delta)) =
      ∫ u : ℝ in Ioi (0 : ℝ),
        (1 - MeasureTheory.charFun (ν : Measure ℝ) u * Complex.exp (-((s * u : ℝ) : ℂ))) /
          (u : ℂ) ^ (1 + delta) := by
    intro s hs
    have hα_mem : ((s : ℝ) : ℂ) * I ∈ upperHalfPlane := by rw [mem_upperHalfPlane_iff]; simp [hs]
    have hα_cl : ((s : ℝ) : ℂ) * I ∈ closedUpperHalfPlane :=
      mem_closedUpperHalfPlane_iff.mpr (le_of_lt (mem_upperHalfPlane_iff.mp hα_mem))
    have h1 := h_delta_uhp _ hα_mem
    have hμ_d : Integrable (fun x : ℝ ↦ |x| ^ delta.re) (μ : Measure ℝ) :=
      integrable_abs_rpow_of_le hdelta0.le hdeltaM.le hμ_int
    have hν_d : Integrable (fun x : ℝ ↦ |x| ^ delta.re) (ν : Measure ℝ) :=
      integrable_abs_rpow_of_le hdelta0.le hdeltaM.le hν_int
    rw [fracMomentTransform_def, fracMomentTransform_def] at h1
    change (∫ x : ℝ, (((id x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * I) ^ delta ∂(μ : Measure ℝ)) =
      ∫ x : ℝ, (((id x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * I) ^ delta ∂(ν : Measure ℝ) at h1
    rw [expect_add_cpow_eq_integral_charFun_pos hα_cl hdelta_mem hdelta_nat measurable_id hμ_d,
      expect_add_cpow_eq_integral_charFun_pos hα_cl hdelta_mem hdelta_nat measurable_id hν_d] at h1
    have hk0 : Nat.floor delta.re = 0 := Nat.floor_eq_zero.mpr hdelta1
    simp only [hk0, Nat.cast_zero, sub_zero, pow_zero, one_mul] at h1
    have h2 := mul_left_cancel₀ hpref_ne h1
    simp only [id_eq] at h2
    have hrew : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        (∫ u : ℝ in Ioi (0 : ℝ),
          (∫ x : ℝ, (1 - Complex.exp (I * (u : ℂ) * ((x : ℂ) + ((s : ℝ) : ℂ) * I)))
            ∂(η : Measure ℝ)) / (u : ℂ) ^ (1 + delta)) =
        ∫ u : ℝ in Ioi (0 : ℝ),
          (1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (-((s * u : ℝ) : ℂ))) /
            (u : ℂ) ^ (1 + delta) := by
      intro η
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      congr 1
      have hprob : (1 : ℂ) = ∫ _x : ℝ, (1 : ℂ) ∂(η : Measure ℝ) := by simp
      have hint_exp : Integrable
          (fun x : ℝ ↦ Complex.exp (I * (u : ℂ) * ((x : ℂ) + ((s : ℝ) : ℂ) * I)))
          (η : Measure ℝ) := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : (I * (u : ℂ) * ((x : ℂ) + ((s : ℝ) : ℂ) * I)).re = -u * s := by
          simp [Complex.mul_re]
        rw [hre]; nlinarith
      rw [integral_sub (integrable_const _) hint_exp, ← hprob, MeasureTheory.charFun_apply]
      congr 1
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]; congr 1
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      rw [real_inner_comm]; simp only [RCLike.inner_apply, conj_trivial]; push_cast
      linear_combination (s : ℂ) * (u : ℂ) * hI2
    rwa [hrew μ, hrew ν] at h2
  have hcpow_cont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-delta)) (Ioi 0) :=
    fun u (hu : 0 < u) ↦
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne')).continuousWithinAt
  have hlap_complex : ∀ s : ℝ, 0 < s →
      (∫ u : ℝ in Ioi (0 : ℝ),
        Real.exp (-(s * u)) •
          ((u : ℂ) ^ (-delta) *
            (MeasureTheory.charFun (μ : Measure ℝ) u -
              MeasureTheory.charFun (ν : Measure ℝ) u))) = 0 := by
    intro s hs
    have hdμ :=
      (hasDerivAt_integral_one_sub_charFun_exp_neg μ hμ_int hdelta0 hdelta1 hdeltaM hs).deriv
    have hdν :=
      (hasDerivAt_integral_one_sub_charFun_exp_neg ν hν_int hdelta0 hdelta1 hdeltaM hs).deriv
    have hcongr : deriv
        (fun t : ℝ ↦ ∫ u : ℝ in Ioi (0 : ℝ),
          (1 - MeasureTheory.charFun (μ : Measure ℝ) u * Complex.exp (-((t * u : ℝ) : ℂ))) /
            (u : ℂ) ^ (1 + delta)) s =
        deriv
        (fun t : ℝ ↦ ∫ u : ℝ in Ioi (0 : ℝ),
          (1 - MeasureTheory.charFun (ν : Measure ℝ) u * Complex.exp (-((t * u : ℝ) : ℂ))) /
            (u : ℂ) ^ (1 + delta)) s :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, isOpen_Ioi.mem_nhds hs, fun t ht ↦ h_sub_int t ht⟩)
    rw [hdμ, hdν] at hcongr
    have h1delta_pos : 0 < 1 - delta.re := by linarith
    have hint_η : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        IntegrableOn
          (fun u : ℝ ↦ Real.exp (-(s * u)) •
            ((u : ℂ) ^ (-delta) * MeasureTheory.charFun (η : Measure ℝ) u)) (Ioi 0) := by
      intro η
      have hexp_s : ContinuousOn (fun u : ℝ ↦ Real.exp (-(s * u))) (Ioi 0) :=
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(s * u))).continuousOn
      have hsmul_cont : ContinuousOn
          (fun u : ℝ ↦ Real.exp (-(s * u)) •
            ((u : ℂ) ^ (-delta) * MeasureTheory.charFun (η : Measure ℝ) u)) (Ioi 0) :=
        hexp_s.smul
          (hcpow_cont.mul (MeasureTheory.continuous_charFun (μ := (η : Measure ℝ))).continuousOn)
      refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1delta_pos hs).const_mul 1).mono'
        (hsmul_cont.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
      rw [Complex.real_smul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hu]
      have hre : (-delta).re = -delta.re := by simp
      rw [hre, one_mul]
      calc
        Real.exp (-(s * u)) * (u ^ (-delta.re) * ‖MeasureTheory.charFun (η : Measure ℝ) u‖)
            ≤ Real.exp (-(s * u)) * (u ^ (-delta.re) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (MeasureTheory.norm_charFun_le_one u)
              (Real.rpow_nonneg hu.le _)) (Real.exp_pos _).le
        _ = u ^ (-delta.re) * Real.exp (-(s * u)) := by ring
        _ = u ^ (1 - delta.re - 1) * Real.exp (-(s * u)) := by rw [sub_sub_cancel_left]
    have hrew_side : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        (∫ u : ℝ in Ioi (0 : ℝ),
          (u : ℂ) ^ (-delta) * MeasureTheory.charFun (η : Measure ℝ) u *
            Complex.exp (-((s * u : ℝ) : ℂ))) =
        ∫ u : ℝ in Ioi (0 : ℝ),
          Real.exp (-(s * u)) •
            ((u : ℂ) ^ (-delta) * MeasureTheory.charFun (η : Measure ℝ) u) := by
      intro η
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.real_smul]; ring
    rw [hrew_side μ, hrew_side ν, ← sub_eq_zero, ← integral_sub (hint_η μ) (hint_η ν)] at hcongr
    refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).symm.trans hcongr
    rw [← smul_sub, ← mul_sub]
  let h : ℝ → ℂ := fun u ↦
    (u : ℂ) ^ (-delta) *
      (MeasureTheory.charFun (μ : Measure ℝ) u - MeasureTheory.charFun (ν : Measure ℝ) u)
  have h_cont : ContinuousOn h (Ioi 0) :=
    hcpow_cont.mul
      ((MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ))).sub
        (MeasureTheory.continuous_charFun (μ := (ν : Measure ℝ)))).continuousOn
  have h1delta_pos : 0 < 1 - delta.re := by linarith
  have h_int1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 * u)) • h u) (Ioi 0) := by
    have hexp1 : ContinuousOn (fun u : ℝ ↦ Real.exp (-(1 * u))) (Ioi 0) :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(1 * u))).continuousOn
    have hsmul1 : ContinuousOn (fun u : ℝ ↦ Real.exp (-(1 * u)) • h u) (Ioi 0) :=
      hexp1.smul h_cont
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      h1delta_pos zero_lt_one).const_mul 2).mono'
      (hsmul1.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
    dsimp only [h]
    rw [Complex.real_smul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hu]
    have hre : (-delta).re = -delta.re := by simp
    rw [hre]
    have hdiff_le :
        ‖MeasureTheory.charFun (μ : Measure ℝ) u - MeasureTheory.charFun (ν : Measure ℝ) u‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [MeasureTheory.norm_charFun_le_one (μ := (μ : Measure ℝ)) u,
          MeasureTheory.norm_charFun_le_one (μ := (ν : Measure ℝ)) u])
    calc
      Real.exp (-(1 * u)) * (u ^ (-delta.re) *
          ‖MeasureTheory.charFun (μ : Measure ℝ) u - MeasureTheory.charFun (ν : Measure ℝ) u‖)
          ≤ Real.exp (-(1 * u)) * (u ^ (-delta.re) * 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdiff_le (Real.rpow_nonneg hu.le _)) (Real.exp_pos _).le
      _ = 2 * (u ^ (-delta.re) * Real.exp (-(1 * u))) := by ring
      _ = 2 * (u ^ (1 - delta.re - 1) * Real.exp (-(1 * u))) := by rw [sub_sub_cancel_left]
  refine measure_eq_of_charFun_eqOn_Ioi fun u hu ↦ ?_
  have hre0 : (h u).re = 0 := by
    refine eq_zero_of_laplace_eq_zero_of_continuousOn (s₀ := 1)
      (Complex.continuous_re.comp_continuousOn h_cont) ?_ ?_ u hu
    · have heq : (fun v : ℝ ↦ Real.exp (-(1 * v)) * (Complex.re ∘ h) v) =
          fun v : ℝ ↦ (Real.exp (-(1 * v)) • h v).re := by
        ext v
        simp only [Function.comp_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [heq]; exact Complex.reCLM.integrable_comp h_int1
    · intro s hs
      have hs_pos : 0 < s := by linarith
      have hint_s : IntegrableOn (fun v : ℝ ↦ Real.exp (-(s * v)) • h v) (Ioi 0) := by
        have hexps : ContinuousOn (fun v : ℝ ↦ Real.exp (-(s * v))) (Ioi 0) :=
          (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(s * v))).continuousOn
        have hsmuls : ContinuousOn (fun v : ℝ ↦ Real.exp (-(s * v)) • h v) (Ioi 0) :=
          hexps.smul h_cont
        refine (h_int1.norm.mono'
          (hsmuls.aestronglyMeasurable measurableSet_Ioi)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_))
        simp only [Complex.real_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs hv.le))) (norm_nonneg _)
      have heq : (fun v : ℝ ↦ Real.exp (-(s * v)) * (Complex.re ∘ h) v) =
          fun v : ℝ ↦ RCLike.re (Real.exp (-(s * v)) • h v) := by
        ext v
        simp only [Function.comp_apply, RCLike.re_eq_complex_re, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [heq, integral_re hint_s, hlap_complex s hs_pos]; rfl
  have him0 : (h u).im = 0 := by
    refine eq_zero_of_laplace_eq_zero_of_continuousOn (s₀ := 1)
      (Complex.continuous_im.comp_continuousOn h_cont) ?_ ?_ u hu
    · have heq : (fun v : ℝ ↦ Real.exp (-(1 * v)) * (Complex.im ∘ h) v) =
          fun v : ℝ ↦ (Real.exp (-(1 * v)) • h v).im := by
        ext v
        simp only [Function.comp_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      rw [heq]; exact Complex.imCLM.integrable_comp h_int1
    · intro s hs
      have hs_pos : 0 < s := by linarith
      have hint_s : IntegrableOn (fun v : ℝ ↦ Real.exp (-(s * v)) • h v) (Ioi 0) := by
        have hexps : ContinuousOn (fun v : ℝ ↦ Real.exp (-(s * v))) (Ioi 0) :=
          (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(s * v))).continuousOn
        have hsmuls : ContinuousOn (fun v : ℝ ↦ Real.exp (-(s * v)) • h v) (Ioi 0) :=
          hexps.smul h_cont
        refine (h_int1.norm.mono'
          (hsmuls.aestronglyMeasurable measurableSet_Ioi)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_))
        simp only [Complex.real_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs hv.le))) (norm_nonneg _)
      have heq : (fun v : ℝ ↦ Real.exp (-(s * v)) * (Complex.im ∘ h) v) =
          fun v : ℝ ↦ RCLike.im (Real.exp (-(s * v)) • h v) := by
        ext v
        simp only [Function.comp_apply, RCLike.im_eq_complex_im, Complex.real_smul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [heq, integral_im hint_s, hlap_complex s hs_pos]; rfl
  have hu0 : h u = 0 := Complex.ext hre0 him0
  dsimp [h] at hu0
  have hpow_ne : (u : ℂ) ^ (-delta) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left hpow_ne)

/-- Theorem 4.7 (ii) (`main.tex:685-692`, `thm:char-R-posi`): let `M > 0` and
`\mu, \nu \in \mathcal{P}(\mathbb{R})` satisfy `\int |x|^M \, \mu(dx) + \int |x|^M \, \nu(dx) <
\infty`. If there exist `\alpha \in \overline{\mathbb{H}}` and a determining set `D_\alpha` of
`(V_M, \mathcal{F}_{(\alpha, \cdot)})` such that `F_\mu(\alpha, \lambda) = F_\nu(\alpha, \lambda)`
for all `\lambda \in D_\alpha`, then `\mu = \nu`. -/
theorem ProbabilityMeasure.eq_of_fracMomentTransform_pos_exp
    {M : ℝ} (hM : 0 < M)
    {μ ν : MeasureTheory.ProbabilityMeasure ℝ}
    (hμ_int : Integrable (fun x : ℝ ↦ |x| ^ M) (μ : Measure ℝ))
    (hν_int : Integrable (fun x : ℝ ↦ |x| ^ M) (ν : Measure ℝ))
    {α : ℂ} (hα : α ∈ closedUpperHalfPlane)
    {D : Set ℂ} (hD : IsDeterminingSet (rightHalfStrip M) (fracMomentFamilyByExp α) D)
    (heq : ∀ lam ∈ D, fracMomentTransform μ α lam = fracMomentTransform ν α lam) :
    μ = ν := by
  have h_vm : EqOn (fun lam ↦ fracMomentTransform μ α lam) (fun lam ↦ fracMomentTransform ν α lam)
      (rightHalfStrip M) :=
    hD.2 _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ heq
  let m₀ : ℝ := min 1 M
  have hm₀_pos : 0 < m₀ := lt_min zero_lt_one hM
  have hm₀_le1 : m₀ ≤ 1 := min_le_left _ _
  have hm₀_leM : m₀ ≤ M := min_le_right _ _
  let c : ℝ := m₀ / 2
  have hc_pos : 0 < c := half_pos hm₀_pos
  have hc_lt_m₀ : c < m₀ := half_lt_self hm₀_pos
  have hc_lt1 : c < 1 := hc_lt_m₀.trans_le hm₀_le1
  have hc_ltM : c < M := hc_lt_m₀.trans_le hm₀_leM
  let c' : ℝ := 3 * m₀ / 4
  have hc'_gt : c < c' := by dsimp [c, c']; linarith
  have hc'_lt1 : c' ≤ 1 := by dsimp [c']; linarith
  have hc'_ltM : c' ≤ M := by dsimp [c']; linarith
  let g : ℝ → ℂ := fun u ↦
    (MeasureTheory.charFun (ν : Measure ℝ) u - MeasureTheory.charFun (μ : Measure ℝ) u) *
      Complex.exp (I * (u : ℂ) * α)
  have hmellin_zero : ∀ s : ℂ, 0 < s.re → s.re < m₀ → mellin g (-s) = 0 := by
    intro s hs0 hsm
    have hs_vm : s ∈ rightHalfStrip M := by
      rw [mem_rightHalfStrip_iff]; exact ⟨hs0, hsm.trans_le hm₀_leM⟩
    have hs_mem : s ∈ rightHalfPlane := mem_rightHalfPlane_iff.mpr hs0
    have hs_nat : ∀ m : ℕ, s.re ≠ (m : ℝ) := by
      intro m hm
      rcases m with _ | m
      · simp at hm; linarith
      · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith [hsm.trans_le hm₀_le1]
    have h1 := h_vm hs_vm
    have hμ_s : Integrable (fun x : ℝ ↦ |x| ^ s.re) (μ : Measure ℝ) :=
      integrable_abs_rpow_of_le hs0.le (hsm.trans_le hm₀_leM).le hμ_int
    have hν_s : Integrable (fun x : ℝ ↦ |x| ^ s.re) (ν : Measure ℝ) :=
      integrable_abs_rpow_of_le hs0.le (hsm.trans_le hm₀_leM).le hν_int
    dsimp only at h1
    rw [fracMomentTransform_def, fracMomentTransform_def] at h1
    change (∫ x : ℝ, (((id x : ℝ) : ℂ) + α) ^ s ∂(μ : Measure ℝ)) =
      ∫ x : ℝ, (((id x : ℝ) : ℂ) + α) ^ s ∂(ν : Measure ℝ) at h1
    rw [expect_add_cpow_eq_integral_charFun_pos hα hs_mem hs_nat measurable_id hμ_s,
      expect_add_cpow_eq_integral_charFun_pos hα hs_mem hs_nat measurable_id hν_s] at h1
    have hk0 : Nat.floor s.re = 0 := Nat.floor_eq_zero.mpr (hsm.trans_le hm₀_le1)
    simp only [hk0, Nat.cast_zero, sub_zero, pow_zero, one_mul] at h1
    have hGamma_ne : Complex.Gamma (1 - s) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [hsm.trans_le hm₀_le1])
    have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs0
    have hpref_ne : (I : ℂ) ^ s * s / Complex.Gamma (1 - s) ≠ 0 :=
      div_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl I_ne_zero)) hs_ne) hGamma_ne
    have h2 := mul_left_cancel₀ hpref_ne h1
    simp only [id_eq] at h2
    have hrew : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        (∫ u : ℝ in Ioi (0 : ℝ),
          (∫ x : ℝ, (1 - Complex.exp (I * (u : ℂ) * ((x : ℂ) + α))) ∂(η : Measure ℝ)) /
            (u : ℂ) ^ (1 + s)) =
        ∫ u : ℝ in Ioi (0 : ℝ),
          (1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) /
            (u : ℂ) ^ (1 + s) := by
      intro η
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      congr 1
      have hprob : (1 : ℂ) = ∫ _x : ℝ, (1 : ℂ) ∂(η : Measure ℝ) := by simp
      have hint_exp : Integrable
          (fun x : ℝ ↦ Complex.exp (I * (u : ℂ) * ((x : ℂ) + α))) (η : Measure ℝ) := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : (I * (u : ℂ) * ((x : ℂ) + α)).re = -u * α.im := by simp [Complex.mul_re]
        rw [hre]
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hu.le) (mem_closedUpperHalfPlane_iff.mp hα)
      rw [integral_sub (integrable_const _) hint_exp, ← hprob, MeasureTheory.charFun_apply]
      congr 1
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]; congr 1
      rw [real_inner_comm]; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [hrew μ, hrew ν] at h2
    have hμ_c' : Integrable (fun x : ℝ ↦ |x| ^ c') (μ : Measure ℝ) :=
      integrable_abs_rpow_of_le (hc_pos.trans hc'_gt).le hc'_ltM hμ_int
    have hν_c' : Integrable (fun x : ℝ ↦ |x| ^ c') (ν : Measure ℝ) :=
      integrable_abs_rpow_of_le (hc_pos.trans hc'_gt).le hc'_ltM hν_int
    have h_int_s : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        Integrable (fun x : ℝ ↦ |x| ^ c') (η : Measure ℝ) →
        Integrable (fun x : ℝ ↦ |x| ^ M) (η : Measure ℝ) →
        IntegrableOn
          (fun u : ℝ ↦
            (1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) /
              (u : ℂ) ^ (1 + s)) (Ioi 0) := by
      intro η hη_c' hη_M
      let C₀ : ℝ := 4 * ((∫ x : ℝ, |x| ^ c' ∂(η : Measure ℝ)) + ‖α‖ ^ c')
      have hC₀ : 0 ≤ C₀ := by
        dsimp [C₀]
        have : 0 ≤ ∫ x : ℝ, |x| ^ c' ∂(η : Measure ℝ) :=
          integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) c'
        positivity
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ ↦
            (1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) /
              (u : ℂ) ^ (1 + s)) (volume.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦
          (ContinuousAt.div
            (continuousAt_const.sub
              ((MeasureTheory.continuous_charFun (μ := (η : Measure ℝ))).continuousAt.mul
                (by fun_prop)))
            (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne'))
            (Complex.cpow_ne_zero_iff.mpr
              (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')))).continuousWithinAt)
          measurableSet_Ioi
      have h_sm : IntegrableOn
          (fun u : ℝ ↦
            (1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) /
              (u : ℂ) ^ (1 + s)) (Ioc 0 1) := by
        by_cases hsc : s.re < c'
        · refine (((intervalIntegral.intervalIntegrable_rpow'
              (by linarith : -1 < c' - s.re - 1)).1.congr_fun
              (fun _ _ ↦ rfl) measurableSet_Ioc).const_mul C₀).mono'
            (hmeas.mono_set Ioc_subset_Ioi_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
          have hu0 : 0 < u := hu.1
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
          have hre1 : (1 + s).re = 1 + s.re := by simp
          rw [hre1, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
          have hnum := norm_one_sub_charFun_mul_exp_le η hα (hc_pos.trans hc'_gt) hc'_lt1 hη_c' hu0
          calc
            ‖1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)‖ *
                u ^ (-(1 + s.re))
                ≤ (C₀ * u ^ c') * u ^ (-(1 + s.re)) :=
              mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hu0.le _)
            _ = C₀ * (u ^ c' * u ^ (-(1 + s.re))) := by ring
            _ = C₀ * u ^ (c' - s.re - 1) := by
              rw [← Real.rpow_add hu0]; congr 2; ring
        · push Not at hsc
          let d : ℝ := (s.re + m₀) / 2
          have hd_gt : s.re < d := by dsimp [d]; linarith
          have hd0 : 0 < d := hs0.trans hd_gt
          have hd1 : d ≤ 1 := by dsimp [d]; linarith
          have hdM : d ≤ M := by dsimp [d]; linarith
          have hη_d : Integrable (fun x : ℝ ↦ |x| ^ d) (η : Measure ℝ) :=
            integrable_abs_rpow_of_le hd0.le hdM hη_M
          let Cd : ℝ := 4 * ((∫ x : ℝ, |x| ^ d ∂(η : Measure ℝ)) + ‖α‖ ^ d)
          have hCd : 0 ≤ Cd := by
            dsimp [Cd]
            have : 0 ≤ ∫ x : ℝ, |x| ^ d ∂(η : Measure ℝ) :=
              integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) d
            positivity
          refine (((intervalIntegral.intervalIntegrable_rpow'
              (by linarith : -1 < d - s.re - 1)).1.congr_fun
              (fun _ _ ↦ rfl) measurableSet_Ioc).const_mul Cd).mono'
            (hmeas.mono_set Ioc_subset_Ioi_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
          have hu0 : 0 < u := hu.1
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
          have hre1 : (1 + s).re = 1 + s.re := by simp
          rw [hre1, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
          have hnum := norm_one_sub_charFun_mul_exp_le η hα hd0 hd1 hη_d hu0
          calc
            ‖1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)‖ *
                u ^ (-(1 + s.re))
                ≤ (Cd * u ^ d) * u ^ (-(1 + s.re)) :=
              mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hu0.le _)
            _ = Cd * (u ^ d * u ^ (-(1 + s.re))) := by ring
            _ = Cd * u ^ (d - s.re - 1) := by
              rw [← Real.rpow_add hu0]; congr 2; ring
      have h_lg : IntegrableOn
          (fun u : ℝ ↦
            (1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) /
              (u : ℂ) ^ (1 + s)) (Ioi 1) := by
        refine ((integrableOn_Ioi_rpow_of_lt
          (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul 2).mono'
          (hmeas.mono_set (Ioi_subset_Ioi zero_le_one))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_)
        have hu0 : 0 < u := zero_lt_one.trans hu
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hre1 : (1 + s).re = 1 + s.re := by simp
        rw [hre1, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
        have hnum :
            ‖1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)‖ ≤ 2 := by
          calc
            ‖1 - MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)‖
                ≤ ‖(1 : ℂ)‖ +
                    ‖MeasureTheory.charFun (η : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)‖ :=
                  norm_sub_le _ _
            _ ≤ 1 + 1 * 1 := by
              rw [norm_one, norm_mul, Complex.norm_exp]
              have hre_exp : (I * (u : ℂ) * α).re = -u * α.im := by simp [Complex.mul_re]
              rw [hre_exp]
              exact add_le_add_right
                (mul_le_mul (MeasureTheory.norm_charFun_le_one u)
                  (Real.exp_le_one_iff.mpr
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0.le)
                      (mem_closedUpperHalfPlane_iff.mp hα)))
                  (Real.exp_pos _).le zero_le_one) 1
            _ = 2 := by norm_num
        have hneg : -(1 + s.re) = -s.re - 1 := by ring
        rw [hneg]
        exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hu0.le _)
      have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
      rw [← hunion]
      exact h_sm.union h_lg
    rw [mellin]
    have hcongr : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1) • g u)
        (fun u : ℝ ↦
          (1 - MeasureTheory.charFun (μ : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) /
              (u : ℂ) ^ (1 + s) -
            (1 - MeasureTheory.charFun (ν : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) /
              (u : ℂ) ^ (1 + s))
        (Ioi 0) := by
      intro u (hu : 0 < u)
      dsimp only [g]
      have hpow_eq : (u : ℂ) ^ (s + 1) = (u : ℂ) ^ (1 + s) := by ring_nf
      have hsub_eq : -s - 1 = -(s + 1) := by ring
      rw [smul_eq_mul, hsub_eq, Complex.cpow_neg, ← div_eq_inv_mul, hpow_eq]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (h_int_s μ hμ_c' hμ_int) (h_int_s ν hν_c' hν_int), h2, sub_self]
  have hg_cont : Continuous g :=
    ((MeasureTheory.continuous_charFun (μ := (ν : Measure ℝ))).sub
      (MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ)))).mul (by fun_prop)
  have hg_conv : MellinConvergent g ((-c : ℝ) : ℂ) := by
    have hμ_c' : Integrable (fun x : ℝ ↦ |x| ^ c') (μ : Measure ℝ) :=
      integrable_abs_rpow_of_le (hc_pos.trans hc'_gt).le hc'_ltM hμ_int
    have hν_c' : Integrable (fun x : ℝ ↦ |x| ^ c') (ν : Measure ℝ) :=
      integrable_abs_rpow_of_le (hc_pos.trans hc'_gt).le hc'_ltM hν_int
    let C₀ : ℝ :=
      4 * ((∫ x : ℝ, |x| ^ c' ∂(μ : Measure ℝ)) + ‖α‖ ^ c') +
        4 * ((∫ x : ℝ, |x| ^ c' ∂(ν : Measure ℝ)) + ‖α‖ ^ c')
    have hC₀ : 0 ≤ C₀ := by
      dsimp [C₀]
      have h1 : 0 ≤ ∫ x : ℝ, |x| ^ c' ∂(μ : Measure ℝ) :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) c'
      have h2 : 0 ≤ ∫ x : ℝ, |x| ^ c' ∂(ν : Measure ℝ) :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) c'
      positivity
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ ↦ (u : ℂ) ^ (((-c : ℝ) : ℂ) - 1) • g u) (volume.restrict (Ioi 0)) :=
      ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦
        ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne')).smul
          hg_cont.continuousAt).continuousWithinAt) measurableSet_Ioi
    have h_sm : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (((-c : ℝ) : ℂ) - 1) • g u) (Ioc 0 1) := by
      refine (((intervalIntegral.intervalIntegrable_rpow'
          (by linarith : -1 < c' - c - 1)).1.congr_fun
          (fun _ _ ↦ rfl) measurableSet_Ioc).const_mul C₀).mono'
        (hmeas.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      have hu0 : 0 < u := hu.1
      rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (((-c : ℝ) : ℂ) - 1).re = -c - 1 := by simp
      rw [hre]
      have hg_eq : g u =
          (1 - MeasureTheory.charFun (μ : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) -
            (1 - MeasureTheory.charFun (ν : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) := by
        dsimp [g]; ring
      have hg_le : ‖g u‖ ≤ C₀ * u ^ c' := by
        rw [hg_eq]
        calc
          ‖(1 - MeasureTheory.charFun (μ : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)) -
              (1 - MeasureTheory.charFun (ν : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α))‖
              ≤ ‖1 - MeasureTheory.charFun (μ : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)‖ +
                  ‖1 - MeasureTheory.charFun (ν : Measure ℝ) u * Complex.exp (I * (u : ℂ) * α)‖ :=
                norm_sub_le _ _
          _ ≤ 4 * ((∫ x : ℝ, |x| ^ c' ∂(μ : Measure ℝ)) + ‖α‖ ^ c') * u ^ c' +
                4 * ((∫ x : ℝ, |x| ^ c' ∂(ν : Measure ℝ)) + ‖α‖ ^ c') * u ^ c' :=
            add_le_add
              (norm_one_sub_charFun_mul_exp_le μ hα (hc_pos.trans hc'_gt) hc'_lt1 hμ_c' hu0)
              (norm_one_sub_charFun_mul_exp_le ν hα (hc_pos.trans hc'_gt) hc'_lt1 hν_c' hu0)
          _ = C₀ * u ^ c' := by dsimp [C₀]; ring
      calc
        u ^ (-c - 1) * ‖g u‖ ≤ u ^ (-c - 1) * (C₀ * u ^ c') :=
          mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg hu0.le _)
        _ = C₀ * (u ^ (-c - 1) * u ^ c') := by ring
        _ = C₀ * u ^ (c' - c - 1) := by rw [← Real.rpow_add hu0]; congr 2; ring
    have h_lg : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (((-c : ℝ) : ℂ) - 1) • g u) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt
        (by linarith : -c - 1 < -1) zero_lt_one).const_mul 2).mono'
        (hmeas.mono_set (Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_)
      have hu0 : 0 < u := zero_lt_one.trans hu
      rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (((-c : ℝ) : ℂ) - 1).re = -c - 1 := by simp
      rw [hre]
      have hg_le : ‖g u‖ ≤ 2 := by
        dsimp [g]
        rw [norm_mul, Complex.norm_exp]
        have hre_exp : (I * (u : ℂ) * α).re = -u * α.im := by simp [Complex.mul_re]
        rw [hre_exp]
        have hdiff_le :
            ‖MeasureTheory.charFun (ν : Measure ℝ) u -
              MeasureTheory.charFun (μ : Measure ℝ) u‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by
            linarith [MeasureTheory.norm_charFun_le_one (μ := (ν : Measure ℝ)) u,
              MeasureTheory.norm_charFun_le_one (μ := (μ : Measure ℝ)) u])
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0.le)
              (mem_closedUpperHalfPlane_iff.mp hα))) |>.trans hdiff_le
      calc
        u ^ (-c - 1) * ‖g u‖ ≤ u ^ (-c - 1) * 2 :=
          mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg hu0.le _)
        _ = 2 * u ^ (-c - 1) := by ring
    have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    change IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (((-c : ℝ) : ℂ) - 1) • g u) (Ioi 0)
    rw [← hunion]
    exact h_sm.union h_lg
  have hg_vert : Complex.VerticalIntegrable (mellin g) (-c) := by
    rw [Complex.VerticalIntegrable]
    have heq0 : (fun y : ℝ ↦ mellin g (((-c : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
      ext y
      have hneg : ((-c : ℝ) : ℂ) + (y : ℂ) * I = -((c : ℂ) - (y : ℂ) * I) := by
        rw [Complex.ofReal_neg]; ring
      rw [hneg]
      exact hmellin_zero _ (by simp [hc_pos]) (by simp [hc_lt_m₀])
    rw [heq0]; exact integrable_zero _ _ _
  refine measure_eq_of_charFun_eqOn_Ioi fun t ht ↦ ?_
  have hinv := mellinInv_mellin_eq (-c) g ht hg_conv hg_vert hg_cont.continuousAt
  have hinv0 : mellinInv (-c) (mellin g) t = 0 := by
    rw [mellinInv]
    have hfn :
        (fun y : ℝ ↦ (t : ℂ) ^ (-(((-c : ℝ) : ℂ) + (y : ℂ) * I)) •
          mellin g (((-c : ℝ) : ℂ) + (y : ℂ) * I)) = fun _ ↦ (0 : ℂ) := by
      ext y
      have hneg : ((-c : ℝ) : ℂ) + (y : ℂ) * I = -((c : ℂ) - (y : ℂ) * I) := by
        rw [Complex.ofReal_neg]; ring
      rw [hneg, hmellin_zero _ (by simp [hc_pos]) (by simp [hc_lt_m₀]), smul_zero]
    rw [hfn, integral_zero, smul_zero]
  rw [hinv0] at hinv
  dsimp [g] at hinv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hinv.symm).resolve_right (Complex.exp_ne_zero _))).symm

end Papers.arxiv_2312_02698
