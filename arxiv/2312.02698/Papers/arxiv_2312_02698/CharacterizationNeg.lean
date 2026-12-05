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

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2312_02698.Basic
public import Papers.arxiv_2312_02698.NegativeOrder

import PaperLib.Analysis.CoronaCauchyBeltrami.StolzBlaschkeDivisor
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fractional Moment Transforms and Distribution Characterizations (Negative Order)

Formalization of the first half of Section 4 (`sec:char`, `main.tex:512-650`) of *Power means
of random variables and characterizations of distributions via fractional calculus*
(`arXiv:2312.02698`), covering analyticity of negative-order complex moments in the exponent and
in the shift parameter, the fractional moment transform, determining sets (identity theorem,
Cayley-transformed non-Blaschke sequences, and Müntz–Szász sequences), and uniqueness of Borel
probability measures on `\mathbb{R}` from negative-order fractional moments.

## Main declarations

- `differentiableOn_expect_cpow_leftHalfStrip`, `deriv_expect_cpow_leftHalfStrip`: holomorphicity
  and derivative formula `\frac{d}{d\lambda} E[Z^\lambda] = E[Z^\lambda \log Z]` on `U_M`
  (Lemma 4.1).
- `differentiableOn_expect_add_cpow_neg`, `deriv_expect_add_cpow_neg`: holomorphicity and
  derivative formula `\frac{d}{d\alpha} E[(Z + \alpha)^\lambda] = \lambda E[(Z + \alpha)^{\lambda
  - 1}]` on `\mathbb{H}` for `\lambda \in U` and `\overline{\mathbb{H}}`-valued `Z` (Lemma 4.2).
- `fracMomentTransform`, `fracMomentFamilyByShift`, `fracMomentFamilyByExp`, `IsDeterminingSet`:
  two-variable fractional moment transform `F_\eta(\alpha, \lambda)`, one-variable slice families,
  and determining sets (`main.tex:556-578`).
- `isDeterminingSet_of_accPt`, `cayleyUpperHalfPlaneShift`, `isDeterminingSet_cayley_nonBlaschke`,
  `cayleyHalfStripToDisk`, `isDeterminingSet_muntzSzasz`: determining-set criteria via accumulation
  points, Cayley-transformed non-Blaschke sequences in `\mathbb{H}_a`, and strip non-Blaschke
  Müntz–Szász exponent sequences in `U` (Example 4.3).
- `ProbabilityMeasure.eq_of_fracMomentTransform_neg_shift`,
  `ProbabilityMeasure.eq_of_fracMomentTransform_neg_exp`: characterization of probability measures
  on `\mathbb{R}` from negative-order fractional moments on determining sets (Theorem 4.4).

## Source correspondence

- Lemma 4.1 (`main.tex:522-527`, `\label{lem:hol-fractional-power}`):
  `differentiableOn_expect_cpow_leftHalfStrip`, `deriv_expect_cpow_leftHalfStrip`.
- Lemma 4.2 (`main.tex:548-553`, `\label{lem:hol-fractional-auxiliary}`):
  `differentiableOn_expect_add_cpow_neg`, `deriv_expect_add_cpow_neg`.
- Definitions (`main.tex:556-578`): `fracMomentTransform`, `fracMomentFamilyByShift`,
  `fracMomentFamilyByExp`, `IsDeterminingSet`.
- Example 4.3 (`main.tex:580-600`, `\label{exa:determine}`): `isDeterminingSet_of_accPt`,
  `cayleyUpperHalfPlaneShift`, `isDeterminingSet_cayley_nonBlaschke`, `cayleyHalfStripToDisk`,
  `isDeterminingSet_muntzSzasz`.
- Theorem 4.4 (`main.tex:607-643`, `\label{thm:char-R-nega}`):
  `ProbabilityMeasure.eq_of_fracMomentTransform_neg_shift`,
  `ProbabilityMeasure.eq_of_fracMomentTransform_neg_exp`.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### Lemma 4.1: Holomorphicity of `λ ↦ E[Z^λ]` on `U_M` -/

private lemma negOrderPowerConst_nonneg {lam : ℂ} (hlam : lam ∈ leftHalfPlane) :
    0 ≤ negOrderPowerConst lam := by
  have hI := norm_cpow_le_im_rpow hlam (show I.im ≠ 0 by simp)
  simp only [I_im, abs_one, Real.one_rpow, mul_one] at hI
  exact (norm_nonneg _).trans hI

private lemma measurable_cpow_const_char {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℂ}
    (hf : Measurable f) (c : ℂ) : Measurable (fun ω ↦ f ω ^ c) := by
  have heq : (fun ω ↦ f ω ^ c) = fun ω ↦ if f ω = 0 then (if c = 0 then (1 : ℂ) else 0) else
      Complex.exp (Complex.log (f ω) * c) := by
    ext ω; by_cases h : f ω = 0 <;> simp [Complex.cpow_def, h]
  rw [heq]
  exact Measurable.ite (hf (measurableSet_singleton 0)) measurable_const
    (Complex.measurable_exp.comp ((Complex.measurable_log.comp hf).mul_const c))

private lemma abs_log_norm_le_inv_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    |Real.log x| ≤ ε⁻¹ * x ^ ε := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [abs_of_nonneg (Real.log_nonneg hx)]
  have h1 : ε * Real.log x ≤ Real.exp (ε * Real.log x) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) ε]
  calc
    Real.log x = ε⁻¹ * (ε * Real.log x) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * Real.exp (ε * Real.log x) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)

private lemma norm_cpow_mul_log_le_neg {z lam : ℂ} {M σ₁ σ₂ B : ℝ}
    (hz_im : z.im ≠ 0) (hσ₁ : -M < σ₁) (hσ₂ : σ₂ < 0)
    (hre₁ : σ₁ ≤ lam.re) (hre₂ : lam.re ≤ σ₂) (himB : |lam.im| ≤ B) :
    ‖z ^ lam * Complex.log z‖ ≤
      Real.exp (π * B) * ((2 / (-σ₂) + π) + (2 / (σ₁ + M) + π) * |z.im| ^ (-M)) := by
  have hz0 : z ≠ 0 := fun h ↦ hz_im (by simp [h])
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have him_pos : 0 < |z.im| := abs_pos.mpr hz_im
  have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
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
  rcases le_or_gt 1 ‖z‖ with hge1 | hlt1
  · let ε : ℝ := -σ₂ / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlog_le : |Real.log ‖z‖| ≤ ε⁻¹ * ‖z‖ ^ ε := abs_log_norm_le_inv_mul_rpow hge1 hε
    have hexp_le : lam.re + ε ≤ 0 := by dsimp [ε]; linarith
    have hpow1 : ‖z‖ ^ lam.re * |Real.log ‖z‖| ≤ 2 / (-σ₂) := by
      calc
        ‖z‖ ^ lam.re * |Real.log ‖z‖| ≤ ‖z‖ ^ lam.re * (ε⁻¹ * ‖z‖ ^ ε) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hnorm_pos.le _)
        _ = ε⁻¹ * (‖z‖ ^ lam.re * ‖z‖ ^ ε) := by ring
        _ = ε⁻¹ * ‖z‖ ^ (lam.re + ε) := by rw [← Real.rpow_add hnorm_pos]
        _ ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hge1 hexp_le) (inv_nonneg.mpr hε.le)
        _ = 2 / (-σ₂) := by dsimp [ε]; field_simp [hσ₂.ne]
    have hpow2 : ‖z‖ ^ lam.re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
    have hsub : ‖z‖ ^ lam.re * ‖Complex.log z‖ ≤ 2 / (-σ₂) + π := by
      calc
        ‖z‖ ^ lam.re * ‖Complex.log z‖ ≤ ‖z‖ ^ lam.re * (|Real.log ‖z‖| + π) :=
          mul_le_mul_of_nonneg_left hlog_norm (Real.rpow_nonneg hnorm_pos.le _)
        _ = ‖z‖ ^ lam.re * |Real.log ‖z‖| + ‖z‖ ^ lam.re * π := by ring
        _ ≤ 2 / (-σ₂) + 1 * π := add_le_add hpow1 (mul_le_mul_of_nonneg_right hpow2 Real.pi_pos.le)
        _ = 2 / (-σ₂) + π := by ring
    calc
      ‖z ^ lam‖ * ‖Complex.log z‖ ≤ (‖z‖ ^ lam.re * Real.exp (π * B)) * ‖Complex.log z‖ :=
        mul_le_mul_of_nonneg_right hcpow_norm (norm_nonneg _)
      _ = Real.exp (π * B) * (‖z‖ ^ lam.re * ‖Complex.log z‖) := by ring
      _ ≤ Real.exp (π * B) * (2 / (-σ₂) + π) := mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
      _ ≤ Real.exp (π * B) * ((2 / (-σ₂) + π) + (2 / (σ₁ + M) + π) * |z.im| ^ (-M)) := by
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (Real.exp_pos _).le
        have : 0 < σ₁ + M := by linarith
        positivity
  · let ε : ℝ := (σ₁ + M) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hinv_ge1 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hnorm_pos).mpr hlt1.le
    have hlog_le : |Real.log ‖z‖| ≤ ε⁻¹ * ‖z‖ ^ (-ε) := by
      rw [← abs_neg, ← Real.log_inv, Real.rpow_neg hnorm_pos.le, ← Real.inv_rpow hnorm_pos.le]
      exact abs_log_norm_le_inv_mul_rpow hinv_ge1 hε
    have hexp_ge : -M ≤ lam.re - ε := by dsimp [ε]; linarith
    have hpow1 : ‖z‖ ^ lam.re * |Real.log ‖z‖| ≤ (2 / (σ₁ + M)) * |z.im| ^ (-M) := by
      calc
        ‖z‖ ^ lam.re * |Real.log ‖z‖| ≤ ‖z‖ ^ lam.re * (ε⁻¹ * ‖z‖ ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hnorm_pos.le _)
        _ = ε⁻¹ * (‖z‖ ^ lam.re * ‖z‖ ^ (-ε)) := by ring
        _ = ε⁻¹ * ‖z‖ ^ (lam.re - ε) := by rw [← Real.rpow_add hnorm_pos, sub_eq_add_neg]
        _ ≤ ε⁻¹ * ‖z‖ ^ (-M) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hnorm_pos hlt1.le hexp_ge) (inv_nonneg.mpr hε.le)
        _ ≤ ε⁻¹ * |z.im| ^ (-M) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos him_pos him_le (by linarith)) (inv_nonneg.mpr hε.le)
        _ = (2 / (σ₁ + M)) * |z.im| ^ (-M) := by dsimp [ε]; field_simp [(by linarith : σ₁ + M ≠ 0)]
    have hpow2 : ‖z‖ ^ lam.re ≤ |z.im| ^ (-M) :=
      (Real.rpow_le_rpow_of_exponent_ge hnorm_pos hlt1.le (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos him_pos him_le (by linarith))
    have hsub : ‖z‖ ^ lam.re * ‖Complex.log z‖ ≤ (2 / (σ₁ + M) + π) * |z.im| ^ (-M) := by
      calc
        ‖z‖ ^ lam.re * ‖Complex.log z‖ ≤ ‖z‖ ^ lam.re * (|Real.log ‖z‖| + π) :=
          mul_le_mul_of_nonneg_left hlog_norm (Real.rpow_nonneg hnorm_pos.le _)
        _ = ‖z‖ ^ lam.re * |Real.log ‖z‖| + ‖z‖ ^ lam.re * π := by ring
        _ ≤ (2 / (σ₁ + M)) * |z.im| ^ (-M) + |z.im| ^ (-M) * π :=
          add_le_add hpow1 (mul_le_mul_of_nonneg_right hpow2 Real.pi_pos.le)
        _ = (2 / (σ₁ + M) + π) * |z.im| ^ (-M) := by ring
    calc
      ‖z ^ lam‖ * ‖Complex.log z‖ ≤ (‖z‖ ^ lam.re * Real.exp (π * B)) * ‖Complex.log z‖ :=
        mul_le_mul_of_nonneg_right hcpow_norm (norm_nonneg _)
      _ = Real.exp (π * B) * (‖z‖ ^ lam.re * ‖Complex.log z‖) := by ring
      _ ≤ Real.exp (π * B) * ((2 / (σ₁ + M) + π) * |z.im| ^ (-M)) :=
        mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
      _ ≤ Real.exp (π * B) * ((2 / (-σ₂) + π) + (2 / (σ₁ + M) + π) * |z.im| ^ (-M)) := by
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (Real.exp_pos _).le
        have : 0 < -σ₂ := by linarith
        positivity

private lemma hasDerivAt_expect_cpow_leftHalfStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ}
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_im : ∀ᵐ ω ∂P, (Z ω).im ≠ 0)
    (hZ_int : Integrable (fun ω ↦ |(Z ω).im| ^ (-M)) P)
    {lam₀ : ℂ} (hlam₀ : lam₀ ∈ leftHalfStrip M) :
    HasDerivAt (fun lam ↦ ∫ ω, Z ω ^ lam ∂P) (∫ ω, Z ω ^ lam₀ * Complex.log (Z ω) ∂P) lam₀ := by
  obtain ⟨hlo, hhi⟩ := mem_leftHalfStrip_iff.mp hlam₀
  let r : ℝ := min (lam₀.re + M) (-lam₀.re) / 2
  have hr : 0 < r := half_pos (lt_min (by linarith) (by linarith))
  let σ₁ : ℝ := lam₀.re - r
  let σ₂ : ℝ := lam₀.re + r
  let B : ℝ := |lam₀.im| + r
  have hσ₁ : -M < σ₁ := by
    have : r ≤ (lam₀.re + M) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    dsimp [σ₁]; linarith
  have hσ₂ : σ₂ < 0 := by
    have : r ≤ (-lam₀.re) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    dsimp [σ₂]; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun lam ω ↦ Z ω ^ lam) (F' := fun lam ω ↦ Z ω ^ lam * Complex.log (Z ω))
    (ball_mem_nhds lam₀ hr)
    (Eventually.of_forall fun lam ↦ (measurable_cpow_const_char hZ_meas lam).aestronglyMeasurable)
    ?_
    ((measurable_cpow_const_char hZ_meas lam₀).mul
      (Complex.measurable_log.comp hZ_meas)).aestronglyMeasurable
    ?_
    (((integrable_const (2 / (-σ₂) + π)).add
      (hZ_int.const_mul (2 / (σ₁ + M) + π))).const_mul (Real.exp (π * B)))
    ?_).2
  · refine ((integrable_const (1 : ℝ)).add hZ_int).const_mul (negOrderPowerConst lam₀) |>.mono'
      (measurable_cpow_const_char hZ_meas lam₀).aestronglyMeasurable ?_
    filter_upwards [hZ_im] with ω hω
    have him_pos : 0 < |(Z ω).im| := abs_pos.mpr hω
    refine (norm_cpow_le_im_rpow (mem_leftHalfPlane_iff.mpr hhi) hω).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (negOrderPowerConst_nonneg (mem_leftHalfPlane_iff.mpr hhi))
    simp only [Pi.add_apply]
    rcases le_or_gt 1 |(Z ω).im| with h1 | h1
    · linarith [Real.rpow_le_one_of_one_le_of_nonpos h1 hhi.le,
        Real.rpow_nonneg him_pos.le (-M)]
    · linarith [Real.rpow_le_rpow_of_exponent_ge him_pos h1.le hlo.le]
  · filter_upwards [hZ_im] with ω hω lam hlam
    have hdist : ‖lam - lam₀‖ < r := by simpa [dist_eq_norm] using hlam
    have hre_abs : |lam.re - lam₀.re| ≤ r := (Complex.abs_re_le_norm (lam - lam₀)).trans hdist.le
    have him_abs : |lam.im - lam₀.im| ≤ r := (Complex.abs_im_le_norm (lam - lam₀)).trans hdist.le
    exact norm_cpow_mul_log_le_neg hω hσ₁ hσ₂
      (by linarith [(abs_le.mp hre_abs).1]) (by linarith [(abs_le.mp hre_abs).2])
      (by linarith [(abs_le.mp him_abs).2, abs_sub_abs_le_abs_sub lam.im lam₀.im])
  · filter_upwards [hZ_im] with ω hω _ _
    have hZ0 : Z ω ≠ 0 := fun h ↦ hω (by simp [h])
    simpa using (hasDerivAt_id _).const_cpow (Or.inl hZ0)

/-- Lemma 4.1 (`main.tex:522-527`, `lem:hol-fractional-power`): for `M > 0` and a complex-valued
random variable `Z` with `E[|\mathrm{Im}(Z)|^{-M}] < \infty` and `P(Z \in \mathbb{R}) = 0`, the
function `\lambda \mapsto E[Z^\lambda]` is holomorphic on `U_M = \{-M < \mathrm{Re}(\lambda) < 0\}`.
-/
theorem differentiableOn_expect_cpow_leftHalfStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ} (hM : 0 < M)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_im : ∀ᵐ ω ∂P, (Z ω).im ≠ 0)
    (hZ_int : Integrable (fun ω ↦ |(Z ω).im| ^ (-M)) P) :
    DifferentiableOn ℂ (fun lam ↦ ∫ ω, Z ω ^ lam ∂P) (leftHalfStrip M) := fun _ hlam ↦ by
  have _ := hM
  exact (hasDerivAt_expect_cpow_leftHalfStrip hZ_meas hZ_im hZ_int
    hlam).differentiableAt.differentiableWithinAt

/-- Derivative formula in Lemma 4.1 (`main.tex:526`, `lem:hol-fractional-power`):
`\frac{d}{d\lambda} E[Z^\lambda] = E[Z^\lambda \log Z]` for `\lambda \in U_M`. -/
theorem deriv_expect_cpow_leftHalfStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ} (hM : 0 < M)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_im : ∀ᵐ ω ∂P, (Z ω).im ≠ 0)
    (hZ_int : Integrable (fun ω ↦ |(Z ω).im| ^ (-M)) P)
    {lam : ℂ} (hlam : lam ∈ leftHalfStrip M) :
    deriv (fun lam ↦ ∫ ω, Z ω ^ lam ∂P) lam = ∫ ω, Z ω ^ lam * Complex.log (Z ω) ∂P := by
  have _ := hM
  exact (hasDerivAt_expect_cpow_leftHalfStrip hZ_meas hZ_im hZ_int hlam).deriv

/-! ### Lemma 4.2: Holomorphicity of `α ↦ E[(Z + α)^λ]` on `ℍ` for `λ ∈ U` -/

private lemma hasDerivAt_expect_add_cpow_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane)
    {α₀ : ℂ} (hα₀ : α₀ ∈ upperHalfPlane) :
    HasDerivAt (fun α ↦ ∫ ω, (Z ω + α) ^ lam ∂P) (lam * ∫ ω, (Z ω + α₀) ^ (lam - 1) ∂P) α₀ := by
  have hlam_re : lam.re < 0 := mem_leftHalfPlane_iff.mp hlam
  have hlam1_mem : lam - 1 ∈ leftHalfPlane := by rw [mem_leftHalfPlane_iff]; simp; linarith
  have hα₀_pos : 0 < α₀.im := mem_upperHalfPlane_iff.mp hα₀
  let r : ℝ := α₀.im / 2
  have hr : 0 < r := half_pos hα₀_pos
  let C : ℝ := ‖lam‖ * (negOrderPowerConst (lam - 1) * r ^ (lam.re - 1))
  have hderiv :
      HasDerivAt (fun α ↦ ∫ ω, (Z ω + α) ^ lam ∂P)
        (∫ ω, lam * (Z ω + α₀) ^ (lam - 1) ∂P) α₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun α ω ↦ (Z ω + α) ^ lam)
      (F' := fun α ω ↦ lam * (Z ω + α) ^ (lam - 1))
      (ball_mem_nhds α₀ hr)
      (Eventually.of_forall fun α ↦
        (measurable_cpow_const_char (hZ_meas.add_const α) lam).aestronglyMeasurable)
      ?_
      (measurable_const.mul
        (measurable_cpow_const_char (hZ_meas.add_const α₀) (lam - 1))).aestronglyMeasurable
      ?_ (integrable_const (μ := P) C) ?_).2
    · refine (integrable_const (negOrderPowerConst lam * α₀.im ^ lam.re)).mono'
        (measurable_cpow_const_char (hZ_meas.add_const α₀) lam).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have him : r ≤ (Z ω + α₀).im := by
        simp [r]; linarith [mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)]
      have him_pos : 0 < (Z ω + α₀).im := hr.trans_le him
      refine (norm_cpow_le_im_rpow hlam him_pos.ne').trans ?_
      rw [abs_of_pos him_pos]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hα₀_pos
          (by simp; linarith [mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)]) hlam_re.le)
        (negOrderPowerConst_nonneg hlam)
    · refine Eventually.of_forall fun ω α hα ↦ ?_
      have hdist : ‖α - α₀‖ < r := by simpa [dist_eq_norm] using hα
      have him_abs : |α.im - α₀.im| ≤ r := (Complex.abs_im_le_norm (α - α₀)).trans hdist.le
      have him : r ≤ (Z ω + α).im := by
        simp [r] at him_abs ⊢
        linarith [(abs_le.mp him_abs).1, mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)]
      have him_pos : 0 < (Z ω + α).im := hr.trans_le him
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_cpow_le_im_rpow hlam1_mem him_pos.ne').trans ?_
      rw [abs_of_pos him_pos]
      have hre1 : (lam - 1).re = lam.re - 1 := by simp
      rw [hre1]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr him (by linarith))
        (negOrderPowerConst_nonneg hlam1_mem)
    · refine Eventually.of_forall fun ω α hα ↦ ?_
      have hdist : ‖α - α₀‖ < r := by simpa [dist_eq_norm] using hα
      have him_abs : |α.im - α₀.im| ≤ r := (Complex.abs_im_le_norm (α - α₀)).trans hdist.le
      have him : r ≤ (Z ω + α).im := by
        simp [r] at him_abs ⊢
        linarith [(abs_le.mp him_abs).1, mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)]
      have hslit : Z ω + α ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (hr.trans_le him).ne')
      have h1 : HasDerivAt (fun β : ℂ ↦ Z ω + β) 1 α := by
        simpa using (hasDerivAt_id α).const_add (Z ω)
      simpa [mul_comm] using (h1.cpow_const hslit)
  rwa [integral_const_mul] at hderiv

/-- Lemma 4.2 (`main.tex:548-553`, `lem:hol-fractional-auxiliary`): for `\lambda \in U` and a
`\overline{\mathbb{H}}`-valued random variable `Z`, `\alpha \mapsto E[(Z + \alpha)^\lambda]` is
holomorphic on `\mathbb{H}`. -/
theorem differentiableOn_expect_add_cpow_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane) :
    DifferentiableOn ℂ (fun α ↦ ∫ ω, (Z ω + α) ^ lam ∂P) upperHalfPlane := fun _ hα ↦
  (hasDerivAt_expect_add_cpow_neg hlam hZ_meas hZ_mem hα).differentiableAt.differentiableWithinAt

/-- Derivative formula in Lemma 4.2 (`main.tex:552`, `lem:hol-fractional-auxiliary`):
`\frac{d}{d\alpha} E[(Z + \alpha)^\lambda] = \lambda E[(Z + \alpha)^{\lambda - 1}]` for
`\alpha \in \mathbb{H}` and `\lambda \in U`. -/
theorem deriv_expect_add_cpow_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane)
    {α : ℂ} (hα : α ∈ upperHalfPlane) :
    deriv (fun α ↦ ∫ ω, (Z ω + α) ^ lam ∂P) α = lam * ∫ ω, (Z ω + α) ^ (lam - 1) ∂P :=
  (hasDerivAt_expect_add_cpow_neg hlam hZ_meas hZ_mem hα).deriv

/-! ### Fractional moment transform, determining sets, and Example 4.3 -/

/-- Two-variable fractional moment transform `F_\eta(\alpha, \lambda) = \int_{\mathbb{R}}
(x + \alpha)^\lambda \, \eta(dx)` (`main.tex:558`). -/
@[expose] noncomputable def fracMomentTransform
    (η : MeasureTheory.ProbabilityMeasure ℝ) (α lam : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) + α) ^ lam ∂(η : Measure ℝ)

/-- Unfolding formula for `fracMomentTransform`. -/
theorem fracMomentTransform_def (η : MeasureTheory.ProbabilityMeasure ℝ) (α lam : ℂ) :
    fracMomentTransform η α lam = ∫ x : ℝ, ((x : ℂ) + α) ^ lam ∂(η : Measure ℝ) :=
  rfl

/-- Slice family `\mathcal{F}_{(\cdot, \lambda)} = \{F_\eta(\cdot, \lambda) : \eta \in
\mathcal{P}(\mathbb{R})\}` (`main.tex:563`). -/
@[expose] noncomputable def fracMomentFamilyByShift (lam : ℂ) : Set (ℂ → ℂ) :=
  Set.range (fun η : MeasureTheory.ProbabilityMeasure ℝ ↦ fun α ↦ fracMomentTransform η α lam)

/-- Membership characterization for `fracMomentFamilyByShift`. -/
@[simp, grind =]
theorem mem_fracMomentFamilyByShift_iff {lam : ℂ} {f : ℂ → ℂ} :
    f ∈ fracMomentFamilyByShift lam ↔
      ∃ η : MeasureTheory.ProbabilityMeasure ℝ, (fun α ↦ fracMomentTransform η α lam) = f :=
  Iff.rfl

/-- Slice family `\mathcal{F}_{(\alpha, \cdot)} = \{F_\eta(\alpha, \cdot) : \eta \in
\mathcal{P}(\mathbb{R})\}` (`main.tex:565`). -/
@[expose] noncomputable def fracMomentFamilyByExp (α : ℂ) : Set (ℂ → ℂ) :=
  Set.range (fun η : MeasureTheory.ProbabilityMeasure ℝ ↦ fun lam ↦ fracMomentTransform η α lam)

/-- Membership characterization for `fracMomentFamilyByExp`. -/
@[simp, grind =]
theorem mem_fracMomentFamilyByExp_iff {α : ℂ} {f : ℂ → ℂ} :
    f ∈ fracMomentFamilyByExp α ↔
      ∃ η : MeasureTheory.ProbabilityMeasure ℝ, (fun lam ↦ fracMomentTransform η α lam) = f :=
  Iff.rfl

/-- `S` is a *determining set* of `(D, \mathcal{F})` if `S \subseteq D` and any two functions in
`\mathcal{F}` agreeing on `S` agree everywhere on `D` (`main.tex:576-578`). -/
@[expose] def IsDeterminingSet (D : Set ℂ) (F : Set (ℂ → ℂ)) (S : Set ℂ) : Prop :=
  S ⊆ D ∧ ∀ f ∈ F, ∀ g ∈ F, Set.EqOn f g S → Set.EqOn f g D

/-- Unfolding formula for `IsDeterminingSet`. -/
theorem isDeterminingSet_def (D : Set ℂ) (F : Set (ℂ → ℂ)) (S : Set ℂ) :
    IsDeterminingSet D F S =
      (S ⊆ D ∧ ∀ f ∈ F, ∀ g ∈ F, Set.EqOn f g S → Set.EqOn f g D) :=
  rfl

/-- Definitional equivalence for `IsDeterminingSet`. -/
@[simp, grind =]
theorem isDeterminingSet_iff {D : Set ℂ} {F : Set (ℂ → ℂ)} {S : Set ℂ} :
    IsDeterminingSet D F S ↔ S ⊆ D ∧ ∀ f ∈ F, ∀ g ∈ F, Set.EqOn f g S → Set.EqOn f g D :=
  Iff.rfl

/-- Monotonicity of `IsDeterminingSet` in the function family `F`. -/
theorem IsDeterminingSet.mono_family {D S : Set ℂ} {F₁ F₂ : Set (ℂ → ℂ)}
    (h : IsDeterminingSet D F₂ S) (hF : F₁ ⊆ F₂) : IsDeterminingSet D F₁ S :=
  ⟨h.1, fun f hf g hg hfg ↦ h.2 f (hF hf) g (hF hg) hfg⟩

/-- Example 4.3 (i) (`main.tex:581-582`, `exa:determine`): any subset `S \subseteq D` of an open
connected domain `D \subseteq \mathbb{C}` having an accumulation point in `D` is a determining set
for the family of holomorphic functions on `D`. -/
theorem isDeterminingSet_of_accPt {D S : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hSD : S ⊆ D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hacc : AccPt z₀ (Filter.principal S)) :
    IsDeterminingSet D {f : ℂ → ℂ | DifferentiableOn ℂ f D} S := by
  refine ⟨hSD, fun f hf g hg hfg ↦ ?_⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = g z :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ hz ↦ hfg hz
  exact (hf.analyticOnNhd hD_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hD_open) hD_conn.isPreconnected hz₀ hfreq

private lemma eqOn_ball_of_isBoundedHolomorphicOn_of_nonBlaschke
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g)
    {w : ℕ → ℂ} (hw_mem : ∀ n, w n ∈ ball (0 : ℂ) 1)
    (hw_inj : Function.Injective w)
    (hnonBlaschke : ¬ Complex.IsBlaschkeSeq w)
    (hg_zero : ∀ n, g (w n) = 0) :
    EqOn g 0 (ball (0 : ℂ) 1) := by
  intro z hz
  by_contra hgz
  rcases hg with ⟨hg_hol, M, hM0, hM⟩
  let M₁ : ℝ := M + 1
  have hM₁ : 0 < M₁ := by linarith
  have hf_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun u ↦ ((M₁ : ℂ)⁻¹) * g u) := by
    refine ⟨(differentiableOn_const _).mul hg_hol, 1, zero_le_one, fun u hu ↦ ?_⟩
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM₁.le]
    calc
      M₁⁻¹ * ‖g u‖ ≤ M₁⁻¹ * M := mul_le_mul_of_nonneg_left (hM u hu) (inv_nonneg.mpr hM₁.le)
      _ ≤ M₁⁻¹ * M₁ := mul_le_mul_of_nonneg_left (by dsimp [M₁]; linarith) (inv_nonneg.mpr hM₁.le)
      _ = 1 := inv_mul_cancel₀ hM₁.ne'
  let f : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hf_hol
  have hf_norm : ‖f‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun u ↦ by
    change ‖((M₁ : ℂ)⁻¹) * g u.1‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM₁.le]
    calc
      M₁⁻¹ * ‖g u.1‖ ≤ M₁⁻¹ * M := mul_le_mul_of_nonneg_left (hM u.1 u.2) (inv_nonneg.mpr hM₁.le)
      _ ≤ M₁⁻¹ * M₁ := mul_le_mul_of_nonneg_left (by dsimp [M₁]; linarith) (inv_nonneg.mpr hM₁.le)
      _ = 1 := inv_mul_cancel₀ hM₁.ne'
  have hf_ne : f.1 ⟨z, hz⟩ ≠ 0 := by
    change ((M₁ : ℂ)⁻¹) * g z ≠ 0
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM₁.ne')) hgz
  have hF_an : AnalyticOnNhd ℂ (bcfZeroExtend f.1) (ball (0 : ℂ) 1) :=
    f.2.analyticOnNhd isOpen_ball
  have hF_wn : ∀ n : ℕ, bcfZeroExtend f.1 (w n) = 0 := fun n ↦ by
    rw [bcfZeroExtend_of_mem f.1 (hw_mem n)]
    change ((M₁ : ℂ)⁻¹) * g (w n) = 0
    rw [hg_zero n, mul_zero]
  have hdiv_pos :
      ∀ n : ℕ, 0 < MeromorphicOn.divisor (bcfZeroExtend f.1) (ball (0 : ℂ) 1) (w n) := by
    intro n
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hF_an.meromorphicOn
      (hF_an _ (hw_mem n)) (hw_mem n)]
    have hord_ne : meromorphicOrderAt (bcfZeroExtend f.1) (w n) ≠ ⊤ :=
      AnalyticOnNhd.meromorphicOrderAt_ne_top_of_exists_ne_zero hF_an
        ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
        ⟨z, hz, by rwa [bcfZeroExtend_of_mem f.1 hz]⟩ (hw_mem n)
    have htop : analyticOrderAt (bcfZeroExtend f.1) (w n) ≠ ⊤ := fun ht ↦ hord_ne (by
      rw [(hF_an _ (hw_mem n)).meromorphicOrderAt_eq, ht]; rfl)
    have hne0 : analyticOrderAt (bcfZeroExtend f.1) (w n) ≠ 0 :=
      (hF_an _ (hw_mem n)).analyticOrderAt_eq_zero.not.mpr (not_not.mpr (hF_wn n))
    have hnat_ne : analyticOrderNatAt (bcfZeroExtend f.1) (w n) ≠ 0 := by
      intro h0
      rw [analyticOrderNatAt] at h0
      cases h : analyticOrderAt (bcfZeroExtend f.1) (w n) with
      | top => exact htop h
      | coe k => rw [h, ENat.toNat_natCast] at h0; subst h0; exact hne0 h
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hnat_ne)
  rcases Complex.exists_blaschke_divisor_eq hf_norm ⟨⟨z, hz⟩, hf_ne⟩ with
    ⟨A, hA, hdiv⟩ | ⟨z', hz', hdiv⟩
  · have hsub : Set.range w ⊆ (A.toFinset : Set ℂ) := by
      rintro _ ⟨n, rfl⟩
      have hpos := hdiv_pos n; rw [hdiv] at hpos
      have hC_an : AnalyticOnNhd ℂ (blaschkeProduct 1 A) (ball (0 : ℂ) 1) :=
        (isBoundedHolomorphicOn_blaschkeProduct 1 hA).1.analyticOnNhd isOpen_ball
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hC_an.meromorphicOn
        (hC_an _ (hw_mem n)) (hw_mem n)] at hpos
      have hbp0 : blaschkeProduct 1 A (w n) = 0 :=
        not_not.mp ((hC_an _ (hw_mem n)).analyticOrderAt_eq_zero.not.mp fun h0 ↦ by
          rw [analyticOrderNatAt, h0] at hpos; simp at hpos)
      rw [blaschkeProduct_def, mul_eq_zero, or_iff_right (Circle.coe_ne_zero 1),
        Multiset.prod_eq_zero_iff, Multiset.mem_map] at hbp0
      obtain ⟨a, haA, hfa0⟩ := hbp0
      have hden : 1 - starRingEnd ℂ a * w n ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp (hw_mem n)).le (hA a haA)
      rw [blaschkeFactor_def, div_eq_zero_iff] at hfa0
      rcases hfa0 with hnum | hden0
      · rw [sub_eq_zero.mp hnum]; exact Multiset.mem_toFinset.mpr haA
      · exact False.elim (hden hden0)
    exact (Set.infinite_range_of_injective hw_inj).not_finite (A.toFinset.finite_toSet.subset hsub)
  · have hex : ∀ n : ℕ, ∃ k : ℕ, w n = z' k := by
      intro n
      have hpos := hdiv_pos n; rw [hdiv] at hpos
      have hC_an : AnalyticOnNhd ℂ (blaschkeSeqMap 1 z') (ball (0 : ℂ) 1) :=
        (isBoundedHolomorphicOn_blaschkeSeqMap 1 hz').1.analyticOnNhd isOpen_ball
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hC_an.meromorphicOn
        (hC_an _ (hw_mem n)) (hw_mem n)] at hpos
      have hbs0 : (blaschkeSeqHInfty 1 hz').1 ⟨w n, hw_mem n⟩ = 0 := by
        change blaschkeSeqMap 1 z' (w n) = 0
        exact not_not.mp ((hC_an _ (hw_mem n)).analyticOrderAt_eq_zero.not.mp fun h0 ↦ by
          rw [analyticOrderNatAt, h0] at hpos; simp at hpos)
      exact (coe_blaschkeSeqHInfty_eq_zero_iff 1 hz' ⟨w n, hw_mem n⟩).mp hbs0
    choose ι hι using hex
    have hι_inj : Function.Injective ι := fun m n hmn ↦ hw_inj (by rw [hι m, hι n, hmn])
    have hsum : Summable (fun n : ℕ ↦ 1 - ‖w n‖) := by
      have heq : (fun n : ℕ ↦ 1 - ‖w n‖) = (fun k : ℕ ↦ 1 - ‖z' k‖) ∘ ι := by ext n; simp [hι n]
      rw [heq]; exact hz'.2.comp_injective hι_inj
    exact hnonBlaschke ⟨hw_mem, hsum⟩

/-- Cayley transform `\varphi_a(z) = \frac{z - (a + 1)i}{z - (a - 1)i}` mapping
`\mathbb{H}_a = \{z \in \mathbb{C} : \mathrm{Im}(z) > a\}` biholomorphically onto the open unit
disk `B(0, 1)` (`main.tex:584-585`). -/
noncomputable def cayleyUpperHalfPlaneShift (a : ℝ) (z : ℂ) : ℂ :=
  (z - ((a + 1 : ℝ) : ℂ) * I) / (z - ((a - 1 : ℝ) : ℂ) * I)

private noncomputable def cayleyUpperHalfPlaneShiftInv (a : ℝ) (w : ℂ) : ℂ :=
  ((a : ℝ) : ℂ) * I + I * ((1 + w) / (1 - w))

private lemma cayleyUpperHalfPlaneShift_denom_ne_zero {a : ℝ} {z : ℂ} (hz : a < z.im) :
    z - ((a - 1 : ℝ) : ℂ) * I ≠ 0 := by
  intro h; have him := congrArg Complex.im h; simp at him; linarith

private lemma cayleyUpperHalfPlaneShift_mem_ball {a : ℝ} {z : ℂ} (hz : a < z.im) :
    cayleyUpperHalfPlaneShift a z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, cayleyUpperHalfPlaneShift, norm_div]
  have hden_ne := cayleyUpperHalfPlaneShift_denom_ne_zero hz
  rw [div_lt_one (norm_pos_iff.mpr hden_ne)]
  have hsq : ‖z - ((a + 1 : ℝ) : ℂ) * I‖ ^ 2 < ‖z - ((a - 1 : ℝ) : ℂ) * I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, sub_im, mul_im, add_zero]
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma cayleyUpperHalfPlaneShiftInv_im_gt {a : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    a < (cayleyUpperHalfPlaneShiftInv a w).im := by
  rw [mem_ball_zero_iff] at hw
  have h1w : 1 - w ≠ 0 := by
    intro h; have : w = 1 := (sub_eq_zero.mp h).symm; subst this; norm_num at hw
  have hnsq : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hre : 0 < ((1 + w) / (1 - w)).re := by
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr h1w)
    simp only [add_re, one_re, sub_re, add_im, one_im, zero_add, sub_im, zero_sub, mul_neg]
    have hnsq' : w.re * w.re + w.im * w.im < 1 := by simpa [Complex.normSq_apply] using hnsq
    linarith
  dsimp [cayleyUpperHalfPlaneShiftInv]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, one_mul,
    zero_mul]
  linarith

private lemma cayleyUpperHalfPlaneShift_leftInv {a : ℝ} {z : ℂ} (hz : a < z.im) :
    cayleyUpperHalfPlaneShiftInv a (cayleyUpperHalfPlaneShift a z) = z := by
  have hden := cayleyUpperHalfPlaneShift_denom_ne_zero hz
  dsimp [cayleyUpperHalfPlaneShiftInv, cayleyUpperHalfPlaneShift]
  rw [one_add_div hden, one_sub_div hden, div_div_div_cancel_right₀ hden]
  push_cast
  have hdiff_ne' : (z - I * ((a : ℂ) - 1)) - (z - I * ((a : ℂ) + 1)) ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp at him
  field_simp [hdiff_ne']
  ring

/-- Example 4.3 (ii) (`main.tex:583-596`, `exa:determine`): for `a > 0`, `\lambda < 0`, and an
injective sequence `(z_n)_{n \in \mathbb{N}}` in `\mathbb{H}_a = \{z : \mathrm{Im}(z) > a\}`
whose Cayley image `\varphi_a(z_n)` violates the Blaschke condition, `\{z_n\}_n` is a determining
set of `(\mathbb{H}, \mathcal{F}_{(\cdot, \lambda)})`. -/
theorem isDeterminingSet_cayley_nonBlaschke {a : ℝ} (ha : 0 < a) {lam : ℝ} (hlam : lam < 0)
    {z : ℕ → ℂ} (hz : ∀ n, a < (z n).im) (hz_inj : Function.Injective z)
    (hnonBlaschke : ¬ Complex.IsBlaschkeSeq (fun n ↦ cayleyUpperHalfPlaneShift a (z n))) :
    IsDeterminingSet upperHalfPlane (fracMomentFamilyByShift (lam : ℂ)) (Set.range z) := by
  have hlam_mem : (lam : ℂ) ∈ leftHalfPlane := by rw [mem_leftHalfPlane_iff]; simp [hlam]
  have hconst_nonneg : 0 ≤ negOrderPowerConst (lam : ℂ) := negOrderPowerConst_nonneg hlam_mem
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; rw [mem_upperHalfPlane_iff]; linarith [hz n]
  · rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ hEqOn
    let g : ℂ → ℂ := fun w ↦
      fracMomentTransform μ (cayleyUpperHalfPlaneShiftInv a w) (lam : ℂ) -
        fracMomentTransform ν (cayleyUpperHalfPlaneShiftInv a w) (lam : ℂ)
    have hinv_diff : DifferentiableOn ℂ (cayleyUpperHalfPlaneShiftInv a) (ball (0 : ℂ) 1) := by
      intro w hw; rw [mem_ball_zero_iff] at hw
      have h1w : 1 - w ≠ 0 := by
        intro h; have : w = 1 := (sub_eq_zero.mp h).symm; subst this; norm_num at hw
      refine ((differentiableAt_const _).add ((differentiableAt_const _).mul
        (((differentiableAt_const _).add differentiableAt_id).div
          ((differentiableAt_const _).sub differentiableAt_id) h1w))).differentiableWithinAt
    have hF_diff : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        DifferentiableOn ℂ (fun α ↦ fracMomentTransform η α (lam : ℂ)) upperHalfPlane :=
      fun η ↦ differentiableOn_expect_add_cpow_neg hlam_mem measurable_ofReal
        (fun x ↦ by simp [mem_closedUpperHalfPlane_iff])
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      ((hF_diff μ).comp hinv_diff fun w hw ↦
          mem_upperHalfPlane_iff.mpr (ha.trans (cayleyUpperHalfPlaneShiftInv_im_gt hw))).sub
        ((hF_diff ν).comp hinv_diff fun w hw ↦
          mem_upperHalfPlane_iff.mpr (ha.trans (cayleyUpperHalfPlaneShiftInv_im_gt hw)))
    have hF_bdd : ∀ (η : MeasureTheory.ProbabilityMeasure ℝ) (w : ℂ), w ∈ ball (0 : ℂ) 1 →
        ‖fracMomentTransform η (cayleyUpperHalfPlaneShiftInv a w) (lam : ℂ)‖ ≤
          negOrderPowerConst (lam : ℂ) * a ^ lam := by
      intro η w hw
      let α : ℂ := cayleyUpperHalfPlaneShiftInv a w
      have hα_im : a < α.im := cayleyUpperHalfPlaneShiftInv_im_gt hw
      have hα_pos : 0 < α.im := ha.trans hα_im
      calc
        ‖∫ x : ℝ, ((x : ℂ) + α) ^ (lam : ℂ) ∂(η : Measure ℝ)‖
            ≤ ∫ x : ℝ, ‖((x : ℂ) + α) ^ (lam : ℂ)‖ ∂(η : Measure ℝ) :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _x : ℝ, negOrderPowerConst (lam : ℂ) * a ^ lam ∂(η : Measure ℝ) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          have him : ((x : ℂ) + α).im = α.im := by simp
          refine (norm_cpow_le_im_rpow hlam_mem (by rw [him]; exact hα_pos.ne')).trans ?_
          rw [him, abs_of_pos hα_pos]; simp only [Complex.ofReal_re]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos ha hα_im.le hlam.le) hconst_nonneg
        _ = negOrderPowerConst (lam : ℂ) * a ^ lam := by simp
    have hg_bdd : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g := by
      refine ⟨hg_diff, 2 * (negOrderPowerConst (lam : ℂ) * a ^ lam), ?_, fun w hw ↦ ?_⟩
      · linarith [(norm_nonneg _).trans (hF_bdd μ 0 (mem_ball_self zero_lt_one))]
      · calc
          ‖g w‖ ≤ ‖fracMomentTransform μ (cayleyUpperHalfPlaneShiftInv a w) (lam : ℂ)‖ +
              ‖fracMomentTransform ν (cayleyUpperHalfPlaneShiftInv a w) (lam : ℂ)‖ :=
            norm_sub_le _ _
          _ ≤ negOrderPowerConst (lam : ℂ) * a ^ lam + negOrderPowerConst (lam : ℂ) * a ^ lam :=
            add_le_add (hF_bdd μ w hw) (hF_bdd ν w hw)
          _ = 2 * (negOrderPowerConst (lam : ℂ) * a ^ lam) := by ring
    let w : ℕ → ℂ := fun n ↦ cayleyUpperHalfPlaneShift a (z n)
    have hw_inj : Function.Injective w := fun m n hmn ↦ hz_inj (by
      have h1 := congrArg (cayleyUpperHalfPlaneShiftInv a) hmn
      simpa [w, cayleyUpperHalfPlaneShift_leftInv (hz m),
        cayleyUpperHalfPlaneShift_leftInv (hz n)] using h1)
    have hg_ball : EqOn g 0 (ball (0 : ℂ) 1) :=
      eqOn_ball_of_isBoundedHolomorphicOn_of_nonBlaschke hg_bdd
        (fun n ↦ cayleyUpperHalfPlaneShift_mem_ball (hz n)) hw_inj hnonBlaschke fun n ↦ by
          dsimp [g, w]; rw [cayleyUpperHalfPlaneShift_leftInv (hz n)]
          have hEq_n : fracMomentTransform μ (z n) (lam : ℂ) =
              fracMomentTransform ν (z n) (lam : ℂ) := hEqOn (Set.mem_range_self n)
          rw [hEq_n, sub_self]
    have h_eq_Ha : EqOn (fun α ↦ fracMomentTransform μ α (lam : ℂ))
        (fun α ↦ fracMomentTransform ν α (lam : ℂ)) {α : ℂ | a < α.im} := by
      intro α hα
      have h0 := hg_ball (cayleyUpperHalfPlaneShift_mem_ball hα)
      dsimp [g] at h0; rw [cayleyUpperHalfPlaneShift_leftInv hα] at h0
      exact sub_eq_zero.mp h0
    let α₀ : ℂ := ((a + 1 : ℝ) : ℂ) * I
    have hα₀_mem : α₀ ∈ upperHalfPlane := by rw [mem_upperHalfPlane_iff]; simp [α₀]; linarith
    have hfreq : ∃ᶠ α in 𝓝[≠] α₀,
        fracMomentTransform μ α (lam : ℂ) = fracMomentTransform ν α (lam : ℂ) :=
      Filter.Eventually.frequently (Filter.mem_of_superset
        (nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_im).mem_nhds
          (show α₀ ∈ {α : ℂ | a < α.im} by simp [α₀]))) h_eq_Ha)
    exact ((hF_diff μ).analyticOnNhd isOpen_upperHalfPlane).eqOn_of_preconnected_of_frequently_eq
      ((hF_diff ν).analyticOnNhd isOpen_upperHalfPlane)
      isConnected_upperHalfPlane.isPreconnected hα₀_mem hfreq

/-- Conformal map from the horizontal half-strip `\{\lambda \in U : |\mathrm{Im}(\lambda)| < B\}`
(`B > 0`) onto the open unit disk `B(0, 1)` used in the Müntz–Szász criterion (Example 4.3 (iii),
`main.tex:597-599`). -/
noncomputable def cayleyHalfStripToDisk (B : ℝ) (lam : ℂ) : ℂ :=
  let w : ℂ := Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * lam)
  let ζ : ℂ := (1 + I * w) / (1 - I * w)
  let ξ : ℂ := ζ ^ 2
  (ξ - I) / (ξ + I)

private noncomputable def cayleyHalfStripFromDisk (B : ℝ) (u : ℂ) : ℂ :=
  let ξ : ℂ := I * ((1 + u) / (1 - u))
  let ζ : ℂ := ξ ^ ((1 / 2 : ℝ) : ℂ)
  let w : ℂ := -I * ((ζ - 1) / (ζ + 1))
  ((2 * B / Real.pi : ℝ) : ℂ) * Complex.log w

private lemma halfStrip_exp_re_pos_and_norm_lt {B : ℝ} (hB : 0 < B) {s : ℂ}
    (hs : s ∈ leftHalfPlane) (him : |s.im| < B) :
    0 < (Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * s)).re ∧
      ‖Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * s)‖ < 1 := by
  have hre : (((Real.pi / (2 * B) : ℝ) : ℂ) * s).re = (Real.pi / (2 * B)) * s.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him' : (((Real.pi / (2 * B) : ℝ) : ℂ) * s).im = (Real.pi / (2 * B)) * s.im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  refine ⟨?_, ?_⟩
  · rw [Complex.exp_re, him']
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have habs := abs_lt.mp him
    constructor
    · calc -(Real.pi / 2) = (Real.pi / (2 * B)) * (-B) := by field_simp [hB.ne']
        _ < (Real.pi / (2 * B)) * s.im := mul_lt_mul_of_pos_left habs.1 (by positivity)
    · calc (Real.pi / (2 * B)) * s.im < (Real.pi / (2 * B)) * B :=
          mul_lt_mul_of_pos_left habs.2 (by positivity)
        _ = Real.pi / 2 := by field_simp [hB.ne']
  · rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by positivity) (mem_leftHalfPlane_iff.mp hs)

private lemma cayleyHalfStripFromDisk_mapsTo {B : ℝ} (hB : 0 < B) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) :
    let lam := cayleyHalfStripFromDisk B u
    lam ∈ leftHalfPlane ∧ |lam.im| < B ∧
      0 < (Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * lam)).re ∧
      ‖Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * lam)‖ < 1 ∧
      cayleyHalfStripToDisk B lam = u := by
  rw [mem_ball_zero_iff] at hu
  have h1u : 1 - u ≠ 0 := by
    intro h; have : u = 1 := (sub_eq_zero.mp h).symm; subst this; norm_num at hu
  have hnsq_u : Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  let ξ : ℂ := I * ((1 + u) / (1 - u))
  have hξ_im : 0 < ξ.im := by
    dsimp [ξ]
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, zero_add, Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr h1u)
    simp only [add_re, one_re, sub_re, add_im, one_im, zero_add, sub_im, zero_sub, mul_neg]
    have : u.re * u.re + u.im * u.im < 1 := by simpa [Complex.normSq_apply] using hnsq_u
    linarith
  have hξ_mem : ξ ∈ upperHalfPlane := mem_upperHalfPlane_iff.mpr hξ_im
  have hξ0 : ξ ≠ 0 := ne_zero_of_mem_upperHalfPlane hξ_mem
  obtain ⟨hξ_arg0, hξ_argpi⟩ := arg_pos_and_lt_pi_of_mem_upperHalfPlane hξ_mem
  let ζ : ℂ := ξ ^ ((1 / 2 : ℝ) : ℂ)
  have hζ_sq : ζ ^ 2 = ξ := by dsimp [ζ]; rw [← cpow_ofReal_mul_nat]; norm_num
  have hζ_arg : ζ.arg = ξ.arg / 2 := by
    dsimp [ζ]; rw [Complex.cpow_def_of_ne_zero hξ0]
    have him : (Complex.log ξ * ((1 / 2 : ℝ) : ℂ)).im = ξ.arg / 2 := by
      simp [Complex.mul_im, Complex.log_im]; ring
    rw [Complex.arg_exp, him, toIocMod_eq_self Real.two_pi_pos]
    constructor <;> linarith [Real.pi_pos]
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hζ_sq; exact hξ0 hζ_sq.symm
  have hζ_re : 0 < ζ.re := by
    rw [← Complex.norm_mul_cos_arg]
    refine mul_pos (norm_pos_iff.mpr hζ0) (Real.cos_pos_of_mem_Ioo ?_)
    rw [hζ_arg]; constructor <;> linarith
  have hζ_im : 0 < ζ.im := by
    rw [← Complex.norm_mul_sin_arg]
    refine mul_pos (norm_pos_iff.mpr hζ0) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · rw [hζ_arg]; linarith
    · rw [hζ_arg]; linarith
  have hζ_add1 : ζ + 1 ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  let w : ℂ := -I * ((ζ - 1) / (ζ + 1))
  have hw_re : 0 < w.re := by
    dsimp [w]; simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg,
      Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr hζ_add1)
    simp only [sub_im, one_im, sub_zero, add_re, one_re, sub_re, add_im, add_zero]
    nlinarith
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hw_norm_lt : ‖w‖ < 1 := by
    dsimp [w]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
      div_lt_one (norm_pos_iff.mpr hζ_add1)]
    have hsq : ‖ζ - 1‖ ^ 2 < ‖ζ + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let lam := cayleyHalfStripFromDisk B u
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hB_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hexp_w : Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * lam) = w := by
    dsimp [lam, cayleyHalfStripFromDisk]
    have hcancel :
        (((Real.pi / (2 * B) : ℝ) : ℂ) * (((2 * B / Real.pi : ℝ) : ℂ) * Complex.log w)) =
          Complex.log w := by push_cast; field_simp [hpi_ne, hB_ne]
    rw [hcancel, Complex.exp_log hw0]
  have hlam_re : lam.re < 0 := by
    dsimp [lam, cayleyHalfStripFromDisk]
    simp only [mul_re, ofReal_re, ofReal_im, Complex.log_re, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg (norm_pos_iff.mpr hw0) hw_norm_lt)
  have hlam_im : |lam.im| < B := by
    dsimp [lam, cayleyHalfStripFromDisk]
    simp only [mul_im, ofReal_re, ofReal_im, Complex.log_im, zero_mul, add_zero]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * B / Real.pi)]
    calc (2 * B / Real.pi) * |w.arg| < (2 * B / Real.pi) * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left
            (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)) (by positivity)
      _ = B := by field_simp [Real.pi_ne_zero]
  have h1iw : 1 - I * w ≠ 0 := by
    intro h; have : I * w = 1 := (sub_eq_zero.mp h).symm
    have := congrArg norm this; rw [norm_mul, Complex.norm_I, one_mul, norm_one] at this; linarith
  have hζ_recover : (1 + I * w) / (1 - I * w) = ζ := by
    dsimp [w]; field_simp [hζ_add1, h1iw]; ring_nf; simp [Complex.I_sq]; ring
  have hξ_addI : ξ + I ≠ 0 := by intro h; have him := congrArg Complex.im h; simp at him; linarith
  have hu_recover : (ξ - I) / (ξ + I) = u := by
    dsimp [ξ]; field_simp [h1u, hξ_addI]; ring
  refine ⟨mem_leftHalfPlane_iff.mpr hlam_re, hlam_im, ?_, ?_, ?_⟩
  · rwa [hexp_w]
  · rwa [hexp_w]
  · dsimp [cayleyHalfStripToDisk]; rw [hexp_w, hζ_recover, hζ_sq, hu_recover]

private lemma cayleyHalfStripToDisk_mem_ball {B : ℝ} (hB : 0 < B) {lam : ℂ}
    (hlam : lam ∈ leftHalfPlane) (him : |lam.im| < B) :
    cayleyHalfStripToDisk B lam ∈ ball (0 : ℂ) 1 := by
  obtain ⟨hw_re, hw_norm⟩ := halfStrip_exp_re_pos_and_norm_lt hB hlam him
  let w : ℂ := Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * lam)
  have h1iw : 1 - I * w ≠ 0 := by
    intro h; have : I * w = 1 := (sub_eq_zero.mp h).symm
    have := congrArg norm this; rw [norm_mul, Complex.norm_I, one_mul, norm_one] at this; linarith
  have hnsq_w : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  let ζ : ℂ := (1 + I * w) / (1 - I * w)
  have hζ_re : 0 < ζ.re := by
    dsimp [ζ]; rw [Complex.div_re, ← add_div]; refine div_pos ?_ (Complex.normSq_pos.mpr h1iw)
    simp only [add_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, sub_re, add_im,
      one_im, mul_im, zero_add, sub_im, zero_sub, mul_neg]
    have : w.re * w.re + w.im * w.im < 1 := by simpa [Complex.normSq_apply] using hnsq_w
    linarith
  have hζ_im : 0 < ζ.im := by
    dsimp [ζ]; rw [Complex.div_im, ← sub_div]; refine div_pos ?_ (Complex.normSq_pos.mpr h1iw)
    simp only [add_im, one_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add, sub_re,
      one_re, mul_re, zero_sub, add_re, sub_im, zero_sub]
    linarith
  let ξ : ℂ := ζ ^ 2
  have hξ_im : 0 < ξ.im := by dsimp [ξ]; rw [sq, Complex.mul_im]; nlinarith
  have hξ_addI : ξ + I ≠ 0 := by intro h; have him0 := congrArg Complex.im h; simp at him0; linarith
  rw [mem_ball_zero_iff, cayleyHalfStripToDisk, norm_div, div_lt_one (norm_pos_iff.mpr hξ_addI)]
  have hsq : ‖ξ - I‖ ^ 2 < ‖ξ + I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, I_re, sub_zero, sub_im, I_im, add_re, add_zero, add_im]
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma cayleyHalfStrip_leftInv {B : ℝ} (hB : 0 < B) {s : ℂ}
    (hs : s ∈ leftHalfPlane) (him : |s.im| < B) :
    cayleyHalfStripFromDisk B (cayleyHalfStripToDisk B s) = s := by
  set s₁ := cayleyHalfStripFromDisk B (cayleyHalfStripToDisk B s)
  have hmaps := cayleyHalfStripFromDisk_mapsTo hB (cayleyHalfStripToDisk_mem_ball hB hs him)
  have h1 : cayleyHalfStripToDisk B s₁ = cayleyHalfStripToDisk B s := hmaps.2.2.2.2
  have h_same_exp :
      Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * s₁) =
        Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * s) := by
    obtain ⟨hw₂_re, hw₂_lt⟩ := halfStrip_exp_re_pos_and_norm_lt hB hs him
    let w₁ := Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * s₁)
    let w₂ := Complex.exp (((Real.pi / (2 * B) : ℝ) : ℂ) * s)
    have h1iw₁ : 1 - I * w₁ ≠ 0 := by
      intro h; have : I * w₁ = 1 := (sub_eq_zero.mp h).symm
      have := congrArg norm this; rw [norm_mul, Complex.norm_I, one_mul, norm_one] at this
      linarith [hmaps.2.2.2.1]
    have h1iw₂ : 1 - I * w₂ ≠ 0 := by
      intro h; have : I * w₂ = 1 := (sub_eq_zero.mp h).symm
      have := congrArg norm this; rw [norm_mul, Complex.norm_I, one_mul, norm_one] at this; linarith
    let ζ₁ := (1 + I * w₁) / (1 - I * w₁)
    let ζ₂ := (1 + I * w₂) / (1 - I * w₂)
    have hζ₁_re : 0 < ζ₁.re := by
      dsimp [ζ₁]; rw [Complex.div_re, ← add_div]; refine div_pos ?_ (Complex.normSq_pos.mpr h1iw₁)
      simp only [add_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, sub_re,
        add_im, one_im, mul_im, zero_add, sub_im, zero_sub, mul_neg]
      have : w₁.re * w₁.re + w₁.im * w₁.im < 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        nlinarith [hmaps.2.2.2.1, norm_nonneg w₁]
      linarith
    have hζ₂_re : 0 < ζ₂.re := by
      dsimp [ζ₂]; rw [Complex.div_re, ← add_div]; refine div_pos ?_ (Complex.normSq_pos.mpr h1iw₂)
      simp only [add_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, sub_re,
        add_im, one_im, mul_im, zero_add, sub_im, zero_sub, mul_neg]
      have : w₂.re * w₂.re + w₂.im * w₂.im < 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w₂]
      linarith
    have hξ_add₁ : ζ₁ ^ 2 + I ≠ 0 := by
      intro h; have him0 := congrArg Complex.im h
      have hζ₁_im : 0 < ζ₁.im := by
        dsimp [ζ₁]; rw [Complex.div_im, ← sub_div]; refine div_pos ?_ (Complex.normSq_pos.mpr h1iw₁)
        simp only [add_im, one_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
          sub_re, one_re, mul_re, zero_sub, add_re, sub_im, zero_sub]; linarith [hmaps.2.2.1]
      have hsq_im : 0 < (ζ₁ ^ 2).im := by rw [sq, Complex.mul_im]; nlinarith
      simp at him0; linarith
    have hξ_add₂ : ζ₂ ^ 2 + I ≠ 0 := by
      intro h; have him0 := congrArg Complex.im h
      have hζ₂_im : 0 < ζ₂.im := by
        dsimp [ζ₂]; rw [Complex.div_im, ← sub_div]; refine div_pos ?_ (Complex.normSq_pos.mpr h1iw₂)
        simp only [add_im, one_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
          sub_re, one_re, mul_re, zero_sub, add_re, sub_im, zero_sub]; linarith
      have hsq_im : 0 < (ζ₂ ^ 2).im := by rw [sq, Complex.mul_im]; nlinarith
      simp at him0; linarith
    have hξ_eq : ζ₁ ^ 2 = ζ₂ ^ 2 := by
      have h1' := (div_eq_div_iff hξ_add₁ hξ_add₂).mp h1
      have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      have hdiff : (2 : ℂ) * I * (ζ₁ ^ 2 - ζ₂ ^ 2) = 0 := by linear_combination h1'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2I)
    have hζ_eq : ζ₁ = ζ₂ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hξ_eq with hpos | hneg
      · exact hpos
      · have hre := congrArg Complex.re hneg; simp at hre; linarith
    have hnum : (1 + I * w₁) * (1 - I * w₂) = (1 + I * w₂) * (1 - I * w₁) :=
      (div_eq_div_iff h1iw₁ h1iw₂).mp hζ_eq
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have hwdiff : (2 : ℂ) * I * (w₁ - w₂) = 0 := by linear_combination hnum
    exact sub_eq_zero.mp ((mul_eq_zero.mp hwdiff).resolve_left h2I)
  have h_im_diff :
      |(((Real.pi / (2 * B) : ℝ) : ℂ) * s₁).im -
        (((Real.pi / (2 * B) : ℝ) : ℂ) * s).im| < 2 * Real.pi := by
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have h1 : |(Real.pi / (2 * B)) * s₁.im| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (2 * B))]
      calc (Real.pi / (2 * B)) * |s₁.im| < (Real.pi / (2 * B)) * B :=
            mul_lt_mul_of_pos_left hmaps.2.1 (by positivity)
        _ = Real.pi / 2 := by field_simp [hB.ne']
    have h2 : |(Real.pi / (2 * B)) * s.im| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (2 * B))]
      calc (Real.pi / (2 * B)) * |s.im| < (Real.pi / (2 * B)) * B :=
            mul_lt_mul_of_pos_left him (by positivity)
        _ = Real.pi / 2 := by field_simp [hB.ne']
    calc |(Real.pi / (2 * B)) * s₁.im - (Real.pi / (2 * B)) * s.im|
          ≤ |(Real.pi / (2 * B)) * s₁.im| + |(Real.pi / (2 * B)) * s.im| := abs_sub _ _
      _ < Real.pi / 2 + Real.pi / 2 := add_lt_add h1 h2
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp h_same_exp)
  have hk0 : k = 0 := by
    by_contra hkne
    have him_k := congrArg Complex.im hk
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, intCast_im,
      intCast_re, I_re, I_im, mul_one, mul_zero, re_ofNat, im_ofNat, mul_re, sub_zero] at him_k
    have habs_k : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      have hpos2pi : 0 < 2 * Real.pi := by positivity
      calc |(k : ℝ)| * (2 * Real.pi) = |(k : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos hpos2pi]
        _ < 2 * Real.pi := by
            have heq_im : ((k : ℝ) * (2 * Real.pi)) =
                (((Real.pi / (2 * B) : ℝ) : ℂ) * s₁).im -
                  (((Real.pi / (2 * B) : ℝ) : ℂ) * s).im := by
              simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
              linarith
            rw [heq_im]; exact h_im_diff
    have h1le : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    nlinarith [Real.pi_pos]
  subst hk0; simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)) hk

private lemma differentiableOn_cayleyHalfStripFromDisk (B : ℝ) :
    DifferentiableOn ℂ (cayleyHalfStripFromDisk B) (ball (0 : ℂ) 1) := by
  intro u hu
  rw [mem_ball_zero_iff] at hu
  have h1u : 1 - u ≠ 0 := by
    intro h; have : u = 1 := (sub_eq_zero.mp h).symm; subst this; norm_num at hu
  let ξ : ℂ := I * ((1 + u) / (1 - u))
  have hnsq_u : Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  have hξ_im : 0 < ξ.im := by
    dsimp [ξ]
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, zero_add, Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr h1u)
    simp only [add_re, one_re, sub_re, add_im, one_im, zero_add, sub_im, zero_sub, mul_neg]
    have : u.re * u.re + u.im * u.im < 1 := by simpa [Complex.normSq_apply] using hnsq_u
    linarith
  have hξ_slit : ξ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hξ_im.ne')
  let ζ : ℂ := ξ ^ ((1 / 2 : ℝ) : ℂ)
  have hζ_sq : ζ ^ 2 = ξ := by dsimp [ζ]; rw [← cpow_ofReal_mul_nat]; norm_num
  have hξ0 : ξ ≠ 0 := Complex.slitPlane_ne_zero hξ_slit
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hζ_sq; exact hξ0 hζ_sq.symm
  have hζ_arg : ζ.arg = ξ.arg / 2 := by
    dsimp [ζ]; rw [Complex.cpow_def_of_ne_zero hξ0]
    have him : (Complex.log ξ * ((1 / 2 : ℝ) : ℂ)).im = ξ.arg / 2 := by
      simp [Complex.mul_im, Complex.log_im]; ring
    obtain ⟨h1, h2⟩ :=
      arg_pos_and_lt_pi_of_mem_upperHalfPlane (mem_upperHalfPlane_iff.mpr hξ_im)
    rw [Complex.arg_exp, him, toIocMod_eq_self Real.two_pi_pos]
    constructor <;> linarith [Real.pi_pos]
  have hζ_re : 0 < ζ.re := by
    rw [← Complex.norm_mul_cos_arg]
    refine mul_pos (norm_pos_iff.mpr hζ0) (Real.cos_pos_of_mem_Ioo ?_)
    obtain ⟨h1, h2⟩ :=
      arg_pos_and_lt_pi_of_mem_upperHalfPlane (mem_upperHalfPlane_iff.mpr hξ_im)
    rw [hζ_arg]; constructor <;> linarith
  have hζ_add1 : ζ + 1 ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hw_re : 0 < (-I * ((ζ - 1) / (ζ + 1))).re := by
    simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg,
      Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr hζ_add1)
    have hζ_im : 0 < ζ.im := by
      rw [← Complex.norm_mul_sin_arg]
      refine mul_pos (norm_pos_iff.mpr hζ0) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · obtain ⟨h1, _⟩ := arg_pos_and_lt_pi_of_mem_upperHalfPlane (mem_upperHalfPlane_iff.mpr hξ_im)
        rw [hζ_arg]; linarith
      · obtain ⟨_, h2⟩ := arg_pos_and_lt_pi_of_mem_upperHalfPlane (mem_upperHalfPlane_iff.mpr hξ_im)
        rw [hζ_arg]; linarith
    simp only [sub_im, one_im, sub_zero, add_re, one_re, sub_re, add_im, add_zero]
    nlinarith
  have hw_slit : (-I * ((ζ - 1) / (ζ + 1))) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  have hξ_diff : DifferentiableAt ℂ (fun v : ℂ ↦ I * ((1 + v) / (1 - v))) u :=
    (differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) h1u)
  have hζ_diff : DifferentiableAt ℂ (fun v : ℂ ↦ (I * ((1 + v) / (1 - v))) ^ ((1 / 2 : ℝ) : ℂ)) u :=
    hξ_diff.cpow_const hξ_slit
  have hw_diff : DifferentiableAt ℂ
      (fun v : ℂ ↦ -I * (((I * ((1 + v) / (1 - v))) ^ ((1 / 2 : ℝ) : ℂ) - 1) /
        ((I * ((1 + v) / (1 - v))) ^ ((1 / 2 : ℝ) : ℂ) + 1))) u :=
    (differentiableAt_const _).mul
      ((hζ_diff.sub (differentiableAt_const _)).div
        (hζ_diff.add (differentiableAt_const _)) hζ_add1)
  exact ((differentiableAt_const _).mul (hw_diff.clog hw_slit)).differentiableWithinAt

/-- Example 4.3 (iii) (`main.tex:597-599`, `exa:determine`): for `\alpha \in \mathbb{H}`, `B > 0`,
and an injective sequence `(\lambda_n)_{n \in \mathbb{N}}` in the horizontal half-strip
`\{\lambda \in U : |\mathrm{Im}(\lambda)| < B\}` whose conformal disk image fails the Blaschke
condition, `\{\lambda_n\}_n` is a determining set of `(U, \mathcal{F}_{(\alpha, \cdot)})`. -/
theorem isDeterminingSet_muntzSzasz {α : ℂ} (hα : α ∈ upperHalfPlane)
    {B : ℝ} (hB_pos : 0 < B)
    {lam : ℕ → ℂ} (hlam_mem : ∀ n, lam n ∈ leftHalfPlane)
    (hlam_im : ∀ n, |(lam n).im| < B)
    (hlam_inj : Function.Injective lam)
    (hnonBlaschke : ¬ Complex.IsBlaschkeSeq (fun n ↦ cayleyHalfStripToDisk B (lam n))) :
    IsDeterminingSet leftHalfPlane (fracMomentFamilyByExp α) (Set.range lam) := by
  have hα_pos : 0 < α.im := mem_upperHalfPlane_iff.mp hα
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact hlam_mem n
  · rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ hEqOn
    let g : ℂ → ℂ := fun u ↦
      let s := cayleyHalfStripFromDisk B u
      ((α.im : ℝ) : ℂ) ^ (-s) *
        (fracMomentTransform μ α s - fracMomentTransform ν α s)
    have hα_ofReal_ne : ((α.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    have hF_diff : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        DifferentiableOn ℂ (fun s ↦ fracMomentTransform η α s) leftHalfPlane := by
      intro η s hs
      have hre : s.re < 0 := mem_leftHalfPlane_iff.mp hs
      let M : ℝ := -s.re + 1
      have hM : 0 < M := by dsimp [M]; linarith
      have hs_strip : s ∈ leftHalfStrip M := by
        rw [mem_leftHalfStrip_iff]; dsimp [M]; constructor <;> linarith
      have hdiff := differentiableOn_expect_cpow_leftHalfStrip (P := (η : Measure ℝ)) hM
        (Z := fun x : ℝ ↦ (x : ℂ) + α)
        (Complex.measurable_ofReal.add_const α)
        (Eventually.of_forall fun x ↦ by simp [hα_pos.ne'])
        (by
          have heq : (fun x : ℝ ↦ |((x : ℂ) + α).im| ^ (-M)) = fun _ ↦ α.im ^ (-M) := by
            ext x; simp [abs_of_pos hα_pos]
          rw [heq]; exact integrable_const _)
      exact (hdiff.differentiableAt
        ((isOpen_leftHalfStrip M).mem_nhds hs_strip)).differentiableWithinAt
    have hmaps : MapsTo (cayleyHalfStripFromDisk B) (ball (0 : ℂ) 1) leftHalfPlane :=
      fun u hu ↦ (cayleyHalfStripFromDisk_mapsTo hB_pos hu).1
    have hstrip_diff := differentiableOn_cayleyHalfStripFromDisk B
    have hpow_diff :
        DifferentiableOn ℂ (fun u ↦ ((α.im : ℝ) : ℂ) ^ (-cayleyHalfStripFromDisk B u))
          (ball (0 : ℂ) 1) :=
      fun u hu ↦ ((hstrip_diff u hu).neg.const_cpow (Or.inl hα_ofReal_ne))
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      hpow_diff.mul
        (((hF_diff μ).comp hstrip_diff hmaps).sub ((hF_diff ν).comp hstrip_diff hmaps))
    have hF_bdd : ∀ (η : MeasureTheory.ProbabilityMeasure ℝ) (u : ℂ), u ∈ ball (0 : ℂ) 1 →
        ‖((α.im : ℝ) : ℂ) ^ (-cayleyHalfStripFromDisk B u) *
          fracMomentTransform η α (cayleyHalfStripFromDisk B u)‖ ≤ Real.exp (π * B) := by
      intro η u hu
      obtain ⟨h_lhp, h_imB, _, _, _⟩ := cayleyHalfStripFromDisk_mapsTo hB_pos hu
      let s := cayleyHalfStripFromDisk B u
      have hs_re : s.re < 0 := mem_leftHalfPlane_iff.mp h_lhp
      have hpre_norm : ‖((α.im : ℝ) : ℂ) ^ (-s)‖ = α.im ^ (-s.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hα_pos]; simp
      rw [norm_mul, hpre_norm]
      calc
        α.im ^ (-s.re) * ‖∫ x : ℝ, ((x : ℂ) + α) ^ s ∂(η : Measure ℝ)‖
            ≤ α.im ^ (-s.re) * ∫ x : ℝ, ‖((x : ℂ) + α) ^ s‖ ∂(η : Measure ℝ) :=
          mul_le_mul_of_nonneg_left
            (norm_integral_le_integral_norm _) (Real.rpow_nonneg hα_pos.le _)
        _ = ∫ x : ℝ, α.im ^ (-s.re) * ‖((x : ℂ) + α) ^ s‖ ∂(η : Measure ℝ) := by
          rw [integral_const_mul]
        _ ≤ ∫ _x : ℝ, Real.exp (π * B) ∂(η : Measure ℝ) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦
              mul_nonneg (Real.rpow_nonneg hα_pos.le _) (norm_nonneg _))
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          have hx_im : ((x : ℂ) + α).im = α.im := by simp
          have hx_ne : (x : ℂ) + α ≠ 0 := fun h ↦ by
            have := congrArg Complex.im h; simp at this; linarith
          have hnorm_pos : 0 < ‖(x : ℂ) + α‖ := norm_pos_iff.mpr hx_ne
          have hnorm_ge : α.im ≤ ‖(x : ℂ) + α‖ := by
            simpa [hx_im, abs_of_pos hα_pos] using Complex.abs_im_le_norm ((x : ℂ) + α)
          have hcpow_le : ‖((x : ℂ) + α) ^ s‖ ≤ ‖(x : ℂ) + α‖ ^ s.re * Real.exp (π * B) := by
            calc
              ‖((x : ℂ) + α) ^ s‖ ≤ ‖(x : ℂ) + α‖ ^ s.re * Real.exp (π * |s.im|) :=
                norm_cpow_le_norm_rpow_mul_exp hx_ne
              _ ≤ ‖(x : ℂ) + α‖ ^ s.re * Real.exp (π * B) := by gcongr
          have hratio_le : α.im ^ (-s.re) * ‖(x : ℂ) + α‖ ^ s.re ≤ 1 := by
            have h1 : ‖(x : ℂ) + α‖ ^ s.re = (‖(x : ℂ) + α‖⁻¹) ^ (-s.re) := by
              rw [Real.inv_rpow hnorm_pos.le, ← Real.rpow_neg hnorm_pos.le, neg_neg]
            rw [h1, ← Real.mul_rpow hα_pos.le (inv_nonneg.mpr hnorm_pos.le)]
            refine Real.rpow_le_one (mul_nonneg hα_pos.le (inv_nonneg.mpr hnorm_pos.le)) ?_
              (by linarith)
            rw [← div_eq_mul_inv, div_le_one hnorm_pos]
            exact hnorm_ge
          calc
            α.im ^ (-s.re) * ‖((x : ℂ) + α) ^ s‖
                ≤ α.im ^ (-s.re) * (‖(x : ℂ) + α‖ ^ s.re * Real.exp (π * B)) :=
              mul_le_mul_of_nonneg_left hcpow_le (Real.rpow_nonneg hα_pos.le _)
            _ = (α.im ^ (-s.re) * ‖(x : ℂ) + α‖ ^ s.re) * Real.exp (π * B) := by ring
            _ ≤ 1 * Real.exp (π * B) :=
              mul_le_mul_of_nonneg_right hratio_le (Real.exp_pos _).le
            _ = Real.exp (π * B) := one_mul _
        _ = Real.exp (π * B) := by simp
    have hg_bdd : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g := by
      refine ⟨hg_diff, 2 * Real.exp (π * B), by positivity, fun u hu ↦ ?_⟩
      let s := cayleyHalfStripFromDisk B u
      have hrewrite : g u =
          ((α.im : ℝ) : ℂ) ^ (-s) * fracMomentTransform μ α s -
            ((α.im : ℝ) : ℂ) ^ (-s) * fracMomentTransform ν α s := by
        dsimp [g, s]; ring
      rw [hrewrite]
      calc
        ‖((α.im : ℝ) : ℂ) ^ (-s) * fracMomentTransform μ α s -
            ((α.im : ℝ) : ℂ) ^ (-s) * fracMomentTransform ν α s‖
            ≤ ‖((α.im : ℝ) : ℂ) ^ (-s) * fracMomentTransform μ α s‖ +
              ‖((α.im : ℝ) : ℂ) ^ (-s) * fracMomentTransform ν α s‖ :=
          norm_sub_le _ _
        _ ≤ Real.exp (π * B) + Real.exp (π * B) :=
          add_le_add (hF_bdd μ u hu) (hF_bdd ν u hu)
        _ = 2 * Real.exp (π * B) := by ring
    let u : ℕ → ℂ := fun n ↦ cayleyHalfStripToDisk B (lam n)
    have hu_inj : Function.Injective u := fun m n hmn ↦ hlam_inj (by
      have h1 := congrArg (cayleyHalfStripFromDisk B) hmn
      simpa [u, cayleyHalfStrip_leftInv hB_pos (hlam_mem m) (hlam_im m),
        cayleyHalfStrip_leftInv hB_pos (hlam_mem n) (hlam_im n)] using h1)
    have hg_ball : EqOn g 0 (ball (0 : ℂ) 1) :=
      eqOn_ball_of_isBoundedHolomorphicOn_of_nonBlaschke hg_bdd
        (fun n ↦ cayleyHalfStripToDisk_mem_ball hB_pos (hlam_mem n) (hlam_im n))
        hu_inj hnonBlaschke fun n ↦ by
          dsimp [g, u]
          rw [cayleyHalfStrip_leftInv hB_pos (hlam_mem n) (hlam_im n)]
          have hEq_n : fracMomentTransform μ α (lam n) =
              fracMomentTransform ν α (lam n) := hEqOn (Set.mem_range_self n)
          rw [hEq_n, sub_self, mul_zero]
    have h_eq_strip : EqOn (fun s ↦ fracMomentTransform μ α s)
        (fun s ↦ fracMomentTransform ν α s) {s : ℂ | s ∈ leftHalfPlane ∧ |s.im| < B} := by
      rintro s ⟨hs_lhp, hs_im⟩
      have h0 := hg_ball (cayleyHalfStripToDisk_mem_ball hB_pos hs_lhp hs_im)
      dsimp [g] at h0
      rw [cayleyHalfStrip_leftInv hB_pos hs_lhp hs_im, mul_eq_zero] at h0
      have hpow_ne : ((α.im : ℝ) : ℂ) ^ (-s) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hα_ofReal_ne]
        exact Complex.exp_ne_zero _
      exact sub_eq_zero.mp (h0.resolve_left hpow_ne)
    let s₀ : ℂ := -1
    have hs₀_mem : s₀ ∈ leftHalfPlane := by rw [mem_leftHalfPlane_iff]; simp [s₀]
    have hopen_strip : IsOpen {s : ℂ | s ∈ leftHalfPlane ∧ |s.im| < B} :=
      isOpen_leftHalfPlane.inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    have hs₀_strip : s₀ ∈ {s : ℂ | s ∈ leftHalfPlane ∧ |s.im| < B} := by
      refine ⟨hs₀_mem, ?_⟩
      simpa [s₀] using hB_pos
    have hfreq : ∃ᶠ s in 𝓝[≠] s₀,
        fracMomentTransform μ α s = fracMomentTransform ν α s :=
      Filter.Eventually.frequently (Filter.mem_of_superset
        (nhdsWithin_le_nhds (hopen_strip.mem_nhds hs₀_strip)) h_eq_strip)
    exact ((hF_diff μ).analyticOnNhd isOpen_leftHalfPlane).eqOn_of_preconnected_of_frequently_eq
      ((hF_diff ν).analyticOnNhd isOpen_leftHalfPlane)
      isConnected_leftHalfPlane.isPreconnected hs₀_mem hfreq

/-! ### Theorem 4.4: Characterization of distributions on `ℝ` via negative-order moments -/

/-- Equality of Borel probability measures on `ℝ` from agreement of characteristic functions on
`(0, ∞)`. -/
theorem measure_eq_of_charFun_eqOn_Ioi
    {μ ν : MeasureTheory.ProbabilityMeasure ℝ}
    (hpos : ∀ t : ℝ, 0 < t →
      MeasureTheory.charFun (μ : Measure ℝ) t = MeasureTheory.charFun (ν : Measure ℝ) t) :
    μ = ν := by
  have hall : MeasureTheory.charFun (μ : Measure ℝ) = MeasureTheory.charFun (ν : Measure ℝ) := by
    ext t
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have h1 := hpos (-t) (neg_pos.mpr ht_neg)
      have hc := congrArg (starRingEnd ℂ) h1
      simpa [MeasureTheory.charFun_neg] using hc
    · simp [MeasureTheory.charFun_zero]
    · exact hpos t ht_pos
  apply Subtype.ext
  rw [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.val_eq_to_measure]
  exact MeasureTheory.Measure.ext_of_charFun hall

/-- Uniqueness of probability measures on `ℝ` from Laplace transforms of `(t : ℂ) ^ (-gamma) *
\varphi_\eta(t)` on `(0, ∞)` for `gamma.re < 1`. -/
theorem measure_eq_of_laplace_cpow_charFun_eq
    {μ ν : MeasureTheory.ProbabilityMeasure ℝ}
    {gamma : ℂ} (hgamma : gamma.re < 1)
    (hlap : ∀ s : ℝ, 0 < s →
      (∫ t : ℝ in Ioi (0 : ℝ),
        (t : ℂ) ^ (-gamma) * MeasureTheory.charFun (μ : Measure ℝ) t *
          Complex.exp (-((s * t : ℝ) : ℂ))) =
      ∫ t : ℝ in Ioi (0 : ℝ),
        (t : ℂ) ^ (-gamma) * MeasureTheory.charFun (ν : Measure ℝ) t *
          Complex.exp (-((s * t : ℝ) : ℂ))) :
    μ = ν := by
  have h1g_pos : 0 < 1 - gamma.re := by linarith
  have h_cont_pow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-gamma)) (Ioi 0) :=
    fun t (ht : 0 < t) ↦
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')).continuousWithinAt
  have h_cont_cf : Continuous
      (fun t : ℝ ↦ MeasureTheory.charFun (μ : Measure ℝ) t -
        MeasureTheory.charFun (ν : Measure ℝ) t) :=
    (MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ))).sub
      (MeasureTheory.continuous_charFun (μ := (ν : Measure ℝ)))
  let h : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (-gamma) *
      (MeasureTheory.charFun (μ : Measure ℝ) t - MeasureTheory.charFun (ν : Measure ℝ) t)
  have h_cont : ContinuousOn h (Ioi 0) := h_cont_pow.mul h_cont_cf.continuousOn
  have hint_η : ∀ (η : MeasureTheory.ProbabilityMeasure ℝ) (s : ℝ), 0 < s →
      IntegrableOn
        (fun t : ℝ ↦ Real.exp (-(s * t)) •
          ((t : ℂ) ^ (-gamma) * MeasureTheory.charFun (η : Measure ℝ) t)) (Ioi 0) := by
    intro η s hs
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1g_pos hs).const_mul 1).mono'
      (((Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(s * t)))).smul
        (h_cont_pow.mul
          (MeasureTheory.continuous_charFun
            (μ := (η : Measure ℝ))).continuousOn)).aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [Complex.real_smul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hre : (-gamma).re = -gamma.re := by simp
    rw [hre, one_mul]
    calc
      Real.exp (-(s * t)) * (t ^ (-gamma.re) * ‖MeasureTheory.charFun (η : Measure ℝ) t‖)
          ≤ Real.exp (-(s * t)) * (t ^ (-gamma.re) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (MeasureTheory.norm_charFun_le_one t)
            (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le
      _ = t ^ (1 - gamma.re - 1) * Real.exp (-(s * t)) := by
        have hsub : -gamma.re = 1 - gamma.re - 1 := by ring
        rw [hsub]; ring
  have hlap_complex : ∀ s : ℝ, 0 < s →
      (∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-(s * t)) • h t) = 0 := by
    intro s hs
    have h1 := hlap s hs
    have hrew : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        (∫ t : ℝ in Ioi (0 : ℝ),
          (t : ℂ) ^ (-gamma) * MeasureTheory.charFun (η : Measure ℝ) t *
            Complex.exp (-((s * t : ℝ) : ℂ))) =
        ∫ t : ℝ in Ioi (0 : ℝ),
          Real.exp (-(s * t)) •
            ((t : ℂ) ^ (-gamma) * MeasureTheory.charFun (η : Measure ℝ) t) := by
      intro η
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.real_smul]; ring
    rw [hrew μ, hrew ν, ← sub_eq_zero, ← integral_sub (hint_η μ s hs) (hint_η ν s hs)] at h1
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).symm.trans h1
    dsimp only [h]; rw [← smul_sub, ← mul_sub]
  have h_int1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 * t)) • h t) (Ioi 0) := by
    have hsub := (hint_η μ 1 zero_lt_one).sub (hint_η ν 1 zero_lt_one)
    refine hsub.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [h, Pi.sub_apply]; rw [← smul_sub, ← mul_sub]
  refine measure_eq_of_charFun_eqOn_Ioi fun t ht ↦ ?_
  have hre0 : (h t).re = 0 := by
    refine eq_zero_of_laplace_eq_zero_of_continuousOn (s₀ := 1)
      (Complex.continuous_re.comp_continuousOn h_cont) ?_ ?_ t ht
    · have heq : (fun u : ℝ ↦ Real.exp (-(1 * u)) * (Complex.re ∘ h) u) =
          fun u : ℝ ↦ (Real.exp (-(1 * u)) • h u).re := by
        ext u
        simp only [Function.comp_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [heq]; exact Complex.reCLM.integrable_comp h_int1
    · intro s hs
      have hs_pos : 0 < s := by linarith
      have hint_s : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s * u)) • h u) (Ioi 0) := by
        have hsub := (hint_η μ s hs_pos).sub (hint_η ν s hs_pos)
        refine hsub.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        dsimp only [h, Pi.sub_apply]; rw [← smul_sub, ← mul_sub]
      have heq : (fun u : ℝ ↦ Real.exp (-(s * u)) * (Complex.re ∘ h) u) =
          fun u : ℝ ↦ RCLike.re (Real.exp (-(s * u)) • h u) := by
        ext u
        simp only [Function.comp_apply, RCLike.re_eq_complex_re, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [heq, integral_re hint_s, hlap_complex s hs_pos]; rfl
  have him0 : (h t).im = 0 := by
    refine eq_zero_of_laplace_eq_zero_of_continuousOn (s₀ := 1)
      (Complex.continuous_im.comp_continuousOn h_cont) ?_ ?_ t ht
    · have heq : (fun u : ℝ ↦ Real.exp (-(1 * u)) * (Complex.im ∘ h) u) =
          fun u : ℝ ↦ (Real.exp (-(1 * u)) • h u).im := by
        ext u
        simp only [Function.comp_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      rw [heq]; exact Complex.imCLM.integrable_comp h_int1
    · intro s hs
      have hs_pos : 0 < s := by linarith
      have hint_s : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s * u)) • h u) (Ioi 0) := by
        have hsub := (hint_η μ s hs_pos).sub (hint_η ν s hs_pos)
        refine hsub.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        dsimp only [h, Pi.sub_apply]; rw [← smul_sub, ← mul_sub]
      have heq : (fun u : ℝ ↦ Real.exp (-(s * u)) * (Complex.im ∘ h) u) =
          fun u : ℝ ↦ RCLike.im (Real.exp (-(s * u)) • h u) := by
        ext u
        simp only [Function.comp_apply, RCLike.im_eq_complex_im, Complex.real_smul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [heq, integral_im hint_s, hlap_complex s hs_pos]; rfl
  have ht0 : h t = 0 := Complex.ext hre0 him0
  dsimp [h] at ht0
  have hpow_ne : (t : ℂ) ^ (-gamma) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht0).resolve_left hpow_ne)

/-- Theorem 4.4 (i) (`main.tex:607-611`, `thm:char-R-nega`): if
`\mu, \nu \in \mathcal{P}(\mathbb{R})` have equal fractional moment transforms
`F_\mu(\alpha, \lambda) = F_\nu(\alpha, \lambda)` for a fixed `\lambda \in U` and all `\alpha` in
a determining set `D_\lambda` of `(\mathbb{H}, \mathcal{F}_{(\cdot, \lambda)})`, then `\mu = \nu`.
-/
theorem ProbabilityMeasure.eq_of_fracMomentTransform_neg_shift
    {μ ν : MeasureTheory.ProbabilityMeasure ℝ}
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {D : Set ℂ} (hD : IsDeterminingSet upperHalfPlane (fracMomentFamilyByShift lam) D)
    (heq : ∀ α ∈ D, fracMomentTransform μ α lam = fracMomentTransform ν α lam) :
    μ = ν := by
  have h_uhp : EqOn (fun α ↦ fracMomentTransform μ α lam) (fun α ↦ fracMomentTransform ν α lam)
      upperHalfPlane :=
    hD.2 _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ heq
  have hGamma_ne : Complex.Gamma (-lam) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos
      (by simp only [neg_re, Left.neg_pos_iff]; exact mem_leftHalfPlane_iff.mp hlam)
  have hpref_ne : (I : ℂ) ^ lam * (Complex.Gamma (-lam))⁻¹ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl I_ne_zero)) (inv_ne_zero hGamma_ne)
  have hre : (lam + 1).re < 1 := by
    simp only [add_re, one_re, add_lt_iff_neg_right]; exact mem_leftHalfPlane_iff.mp hlam
  refine measure_eq_of_laplace_cpow_charFun_eq hre fun s hs ↦ ?_
  have hα_mem : ((s : ℂ) * I) ∈ upperHalfPlane := by rw [mem_upperHalfPlane_iff]; simp [hs]
  have h1 : fracMomentTransform μ ((s : ℂ) * I) lam = fracMomentTransform ν ((s : ℂ) * I) lam :=
    h_uhp hα_mem
  rw [fracMomentTransform_def, fracMomentTransform_def] at h1
  change (∫ x : ℝ, (((id x : ℝ) : ℂ) + ((s : ℂ) * I)) ^ lam ∂(μ : Measure ℝ)) =
    ∫ x : ℝ, (((id x : ℝ) : ℂ) + ((s : ℂ) * I)) ^ lam ∂(ν : Measure ℝ) at h1
  rw [expect_add_cpow_eq_integral_charFun_neg measurable_id.aemeasurable hlam hα_mem,
    expect_add_cpow_eq_integral_charFun_neg measurable_id.aemeasurable hlam hα_mem] at h1
  simp only [Measure.map_id] at h1
  have h_int_eq := mul_left_cancel₀ hpref_ne h1
  have hrew : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
      (∫ t : ℝ in Ioi (0 : ℝ),
        (t : ℂ) ^ (-lam - 1) * MeasureTheory.charFun (η : Measure ℝ) t *
          Complex.exp (I * ((s : ℂ) * I) * (t : ℂ))) =
      ∫ t : ℝ in Ioi (0 : ℝ),
        (t : ℂ) ^ (-(lam + 1)) * MeasureTheory.charFun (η : Measure ℝ) t *
          Complex.exp (-((s * t : ℝ) : ℂ)) := by
    intro η
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp : I * ((s : ℂ) * I) * (t : ℂ) = -((s * t : ℝ) : ℂ) := by
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      push_cast; linear_combination (s : ℂ) * (t : ℂ) * hI2
    rw [hexp, show (-lam - 1 : ℂ) = -(lam + 1) by ring]
  rwa [hrew μ, hrew ν] at h_int_eq

/-- Theorem 4.4 (ii) (`main.tex:607-612`, `thm:char-R-nega`): if `\mu, \nu \in
\mathcal{P}(\mathbb{R})` have equal fractional moment transforms `F_\mu(\alpha, \lambda) =
F_\nu(\alpha, \lambda)` for a fixed `\alpha \in \mathbb{H}` and all `\lambda` in a determining
set `D_\alpha` of `(U, \mathcal{F}_{(\alpha, \cdot)})`, then `\mu = \nu`. -/
theorem ProbabilityMeasure.eq_of_fracMomentTransform_neg_exp
    {μ ν : MeasureTheory.ProbabilityMeasure ℝ}
    {α : ℂ} (hα : α ∈ upperHalfPlane)
    {D : Set ℂ} (hD : IsDeterminingSet leftHalfPlane (fracMomentFamilyByExp α) D)
    (heq : ∀ lam ∈ D, fracMomentTransform μ α lam = fracMomentTransform ν α lam) :
    μ = ν := by
  have h_lhp : EqOn (fun lam ↦ fracMomentTransform μ α lam) (fun lam ↦ fracMomentTransform ν α lam)
      leftHalfPlane :=
    hD.2 _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ heq
  have hα_pos : 0 < α.im := mem_upperHalfPlane_iff.mp hα
  let g : ℝ → ℂ := fun t ↦
    (MeasureTheory.charFun (μ : Measure ℝ) t - MeasureTheory.charFun (ν : Measure ℝ) t) *
      Complex.exp (I * α * (t : ℂ))
  have hmellin_zero : ∀ s : ℂ, 0 < s.re → mellin g s = 0 := by
    intro s hs
    have hlam : -s ∈ leftHalfPlane := by rw [mem_leftHalfPlane_iff]; simp [hs]
    have h1 : fracMomentTransform μ α (-s) = fracMomentTransform ν α (-s) := h_lhp hlam
    rw [fracMomentTransform_def, fracMomentTransform_def] at h1
    change (∫ x : ℝ, (((id x : ℝ) : ℂ) + α) ^ (-s) ∂(μ : Measure ℝ)) =
      ∫ x : ℝ, (((id x : ℝ) : ℂ) + α) ^ (-s) ∂(ν : Measure ℝ) at h1
    rw [expect_add_cpow_eq_integral_charFun_neg measurable_id.aemeasurable hlam hα,
      expect_add_cpow_eq_integral_charFun_neg measurable_id.aemeasurable hlam hα] at h1
    simp only [Measure.map_id] at h1
    have hGamma_ne : Complex.Gamma (-(-s)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [hs])
    have hpref_ne : (I : ℂ) ^ (-s) * (Complex.Gamma (-(-s)))⁻¹ ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl I_ne_zero)) (inv_ne_zero hGamma_ne)
    have hint_eq := mul_left_cancel₀ hpref_ne h1
    have hint_η : ∀ η : MeasureTheory.ProbabilityMeasure ℝ,
        IntegrableOn
          (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) *
            (MeasureTheory.charFun (η : Measure ℝ) t * Complex.exp (I * α * (t : ℂ)))) (Ioi 0) := by
      intro η
      refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hα_pos).const_mul 1).mono'
        (ContinuousOn.aestronglyMeasurable
          (fun t (ht : 0 < t) ↦
            ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')).mul
              ((MeasureTheory.continuous_charFun (μ := (η : Measure ℝ))).continuousAt.mul
                (by fun_prop))).continuousWithinAt)
          measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
      have hre1 : (s - 1).re = s.re - 1 := by simp
      have hre2 : (I * α * (t : ℂ)).re = -α.im * t := by simp [Complex.mul_re]
      rw [hre1, hre2, one_mul]
      calc
        t ^ (s.re - 1) * (‖MeasureTheory.charFun (η : Measure ℝ) t‖ * Real.exp (-α.im * t))
            ≤ t ^ (s.re - 1) * (1 * Real.exp (-α.im * t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (MeasureTheory.norm_charFun_le_one t) (Real.exp_pos _).le)
            (Real.rpow_nonneg ht.le _)
        _ = t ^ (s.re - 1) * Real.exp (-(α.im * t)) := by rw [one_mul, neg_mul]
    rw [mellin]
    have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • g t)
        (fun t : ℝ ↦
          (t : ℂ) ^ (s - 1) *
              (MeasureTheory.charFun (μ : Measure ℝ) t * Complex.exp (I * α * (t : ℂ))) -
            (t : ℂ) ^ (s - 1) *
              (MeasureTheory.charFun (ν : Measure ℝ) t * Complex.exp (I * α * (t : ℂ))))
        (Ioi 0) := fun t _ ↦ by dsimp only [g]; rw [smul_eq_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub (hint_η μ) (hint_η ν),
      sub_eq_zero]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans
      (hint_eq.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_))
    · rw [neg_neg]; ring
    · rw [neg_neg]; ring
  have hg_cont : Continuous g :=
    ((MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ))).sub
      (MeasureTheory.continuous_charFun (μ := (ν : Measure ℝ)))).mul (by fun_prop)
  have hg_conv : MellinConvergent g 1 := by
    rw [MellinConvergent]
    have hcongr1 : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (((1 : ℝ) : ℂ) - 1) • g t) g (Ioi 0) :=
      fun _ _ ↦ by simp
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) 0).const_mul 2).mono'
      (hg_cont.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hcongr1 ht).symm))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    have h1eq : (t : ℂ) ^ ((1 : ℂ) - 1) • g t = g t := by simp
    rw [h1eq]
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, show (I * α * (t : ℂ)).re = -α.im * t by simp [Complex.mul_re]]
    have hdiff_le :
        ‖MeasureTheory.charFun (μ : Measure ℝ) t - MeasureTheory.charFun (ν : Measure ℝ) t‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [MeasureTheory.norm_charFun_le_one (μ := (μ : Measure ℝ)) t,
          MeasureTheory.norm_charFun_le_one (μ := (ν : Measure ℝ)) t])
    exact mul_le_mul_of_nonneg_right hdiff_le (Real.exp_pos _).le
  have hg_vert : Complex.VerticalIntegrable (mellin g) 1 := by
    rw [Complex.VerticalIntegrable]
    have heq0 : (fun y : ℝ ↦ mellin g (((1 : ℝ) : ℂ) + (y : ℂ) * I)) = 0 :=
      funext fun _ ↦ hmellin_zero _ (by simp)
    rw [heq0]; exact integrable_zero _ _ _
  refine measure_eq_of_charFun_eqOn_Ioi fun t ht ↦ ?_
  have hinv := mellinInv_mellin_eq 1 g ht hg_conv hg_vert hg_cont.continuousAt
  have hinv0 : mellinInv 1 (mellin g) t = 0 := by
    rw [mellinInv]
    have hfn : (fun y : ℝ ↦ (t : ℂ) ^ (-(((1 : ℝ) : ℂ) + (y : ℂ) * I)) •
        mellin g (((1 : ℝ) : ℂ) + (y : ℂ) * I)) = fun _ ↦ (0 : ℂ) :=
      funext fun _ ↦ by rw [hmellin_zero _ (by simp), smul_zero]
    rw [hfn, integral_zero, smul_zero]
  rw [hinv0] at hinv
  dsimp [g] at hinv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hinv.symm).resolve_right (Complex.exp_ne_zero _))

end Papers.arxiv_2312_02698
