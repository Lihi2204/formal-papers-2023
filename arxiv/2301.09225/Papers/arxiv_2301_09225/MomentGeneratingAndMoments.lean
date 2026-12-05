module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2301_09225.TimeVaryingSkew

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Moment-Generating Function and Moments of Time-Varying Skew-Normal Diffusions

This module formalizes Section 4.1 (Corollary 3, Eqs. (30)–(31)) and Appendix C
(unnumbered MGF display, lines 991–1009) of Max-Olivier Hongler and Daniele Rinaldo,
*Skew-Normal Diffusions* (`arXiv:2301.09225` v4, `skn_new_version_final.tex`), under standard Lean
axioms.

## Main definitions

- `Papers.arxiv_2301_09225.timeVarMGF`: exact increment moment-generating function
  $\exp(k^2 t / 2)\,\Phi(\mathrm{sgn}(x_0 + kt)/\sqrt{T}) / \Phi(\mathrm{sgn}\,x_0 / \sqrt{T})$
  of the time-varying skew-normal diffusion `timeVarTPD`.
- `Papers.arxiv_2301_09225.literalMomentsG`: literal printed formula Eq. (30) from
  v4 Section 4.1 and Appendix C (carrying the missing `exp (k^2 * t / 2)` factor on `Erf` and
  the `x₀ - k * t` sign inversion).

## Main results

- `Papers.arxiv_2301_09225.mgf_extendedSkewNormalMeasure`: moment-generating function of
  `extendedSkewNormalMeasure ξ ω α τ` for $\omega > 0$.
- `Papers.arxiv_2301_09225.timeVarMGF_eq_erf`, `mgf_timeVarTPD`, `mgf_id_sub_timeVarTPD`,
  `mgf_timeVarDoobMeasure`: moment-generating function of `timeVarTPD` and `timeVarDoobMeasure`.
- `Papers.arxiv_2301_09225.hasDerivAt_timeVarMGF_zero`, `hasDerivAt_deriv_timeVarMGF_zero`,
  `integral_sub_mul_timeVarTPD`, `integral_sub_sq_mul_timeVarTPD`: repaired Corollary 3
  Eq. (31) for the first two increment moments.
- `Papers.arxiv_2301_09225.timeVarTPD_secondMoment_lt_diffusion`, `timeVarTPD_variance_pos`:
  strict sub-diffusivity for $x_0 > 0$ ($\mathrm{sgn} = 1$) and global positivity of variance via
  Sampford's inequality `inverseMillsRatio_mul_add_lt_one`.
- `Papers.arxiv_2301_09225.literalMomentsG_ne_timeVarMGF`, `literalOnetwo_mean_ne`,
  `literalOnetwo_secondMoment_ne`: verified counterexamples to the literal printed v4 formulas
  Eqs. (30) and (31).

## Source correspondence

- `skn_new_version_final.tex` (v4):
  - Section 4.1 (lines 543–579): Corollary 3, Eqs. (30) and (31), and sub-diffusive behavior
    remark.
  - Appendix C (lines 987–1013): derivation of the moment-generating function.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2301_09225

/-! ### Private Gaussian-CDF integral and exponential integrability helpers -/

private lemma integral_stdGaussianPDF_mul_stdGaussianCDF_affine (a b : ℝ) :
    ∫ z : ℝ, stdGaussianPDF z * stdGaussianCDF (a * z + b) =
      stdGaussianCDF (b / Real.sqrt (1 + a ^ 2)) := by
  let τ : ℝ := b / Real.sqrt (1 + a ^ 2)
  have hτ : τ * Real.sqrt (1 + a ^ 2) = b :=
    div_mul_cancel₀ b (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 := integral_extendedSkewNormalPDF_eq_one (ξ := 0) (ω := 1) (α := a) (τ := τ) one_pos
  have hpt : ∀ z : ℝ, extendedSkewNormalPDF 0 1 a τ z =
      (stdGaussianCDF τ)⁻¹ * (stdGaussianPDF z * stdGaussianCDF (a * z + b)) := fun z ↦ by
    rw [extendedSkewNormalPDF_of_pos one_pos, sub_zero, div_one, div_one, one_mul, hτ]
    ring
  simp_rw [hpt, integral_const_mul] at h1
  exact ((inv_mul_eq_one₀ (stdGaussianCDF_ne_zero τ)).mp h1).symm

private lemma integrable_gaussianPDFReal_mul_exp (ξ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℝ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal ξ v x * Real.exp (k * x)) volume := by
  have hgauss : Integrable (fun x : ℝ ↦ Real.exp (k * x)) (gaussianReal ξ v) :=
    integrable_exp_mul_gaussianReal k
  rw [gaussianReal_of_var_ne_zero ξ hv,
    integrable_withDensity_iff (measurable_gaussianPDF ξ v)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hgauss
  exact hgauss.congr (ae_of_all _ fun x ↦ by simp only [toReal_gaussianPDF, mul_comm])

private lemma integrable_exp_mul_sub_timeVarTPD
    (sgn T x₀ : ℝ) {t : ℝ} (ht0 : 0 < t) (k : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (k * (x - x₀)))
      (volume.withDensity fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ t x)) := by
  have ht_ne : t.toNNReal ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal t ht0.le]
    exact ht0.ne'
  have hdom : Integrable (fun x : ℝ ↦ ((timeVarDoobH sgn T 0 x₀)⁻¹ * Real.exp (-k * x₀)) *
      (gaussianPDFReal x₀ t.toNNReal x * Real.exp (k * x))) volume :=
    (integrable_gaussianPDFReal_mul_exp x₀ ht_ne k).const_mul _
  have hvol : Integrable (fun x : ℝ ↦ Real.exp (k * (x - x₀)) *
      timeVarTPD sgn T x₀ t x) volume := by
    refine hdom.mono'
      ((by fun_prop : Measurable fun x : ℝ ↦ Real.exp (k * (x - x₀))).mul
        (measurable_timeVarTPD sgn T x₀ t)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ Real.exp (k * (x - x₀)) * timeVarTPD sgn T x₀ t x :=
      mul_nonneg (Real.exp_pos _).le (timeVarTPD_nonneg _ _ _ _ _)
    rw [Real.norm_of_nonneg hnn, timeVarTPD_def]
    have hratio : timeVarDoobH sgn T t x / timeVarDoobH sgn T 0 x₀ ≤
        (timeVarDoobH sgn T 0 x₀)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (timeVarDoobH_nonneg _ _ _ _))
        (timeVarDoobH_lt_one _ _ _ _).le
    have hexp_eq : Real.exp (k * (x - x₀)) = Real.exp (-k * x₀) * Real.exp (k * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (k * (x - x₀)) *
          (gaussianPDFReal x₀ t.toNNReal x * (timeVarDoobH sgn T t x / timeVarDoobH sgn T 0 x₀))
        ≤ Real.exp (k * (x - x₀)) *
            (gaussianPDFReal x₀ t.toNNReal x * (timeVarDoobH sgn T 0 x₀)⁻¹) := by
          gcongr
          exact gaussianPDFReal_nonneg _ _ _
      _ = ((timeVarDoobH sgn T 0 x₀)⁻¹ * Real.exp (-k * x₀)) *
            (gaussianPDFReal x₀ t.toNNReal x * Real.exp (k * x)) := by
          rw [hexp_eq]
          ring
  rw [integrable_withDensity_iff (measurable_timeVarTPD sgn T x₀ t).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hvol.congr (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (timeVarTPD_nonneg sgn T x₀ t x)]

private lemma zero_mem_interior_integrableExpSet_timeVarTPD
    (sgn T x₀ : ℝ) {t : ℝ} (ht0 : 0 < t) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ ↦ x - x₀)
      (volume.withDensity fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ t x))) := by
  have hexp_set : integrableExpSet (fun x : ℝ ↦ x - x₀)
      (volume.withDensity fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ t x)) = Set.univ := by
    ext k
    simpa only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true] using
      integrable_exp_mul_sub_timeVarTPD sgn T x₀ ht0 k
  rw [hexp_set, interior_univ]
  exact Set.mem_univ 0

/-! ### Moment-generating function of the extended skew-normal distribution -/

section ExtendedSkewNormalMGF

/-- **Moment-generating function of Azzalini's extended skew-normal law** for $\omega > 0$:
$$M_{\mathrm{ESN}(\xi,\omega,\alpha,\tau)}(k) =
  \exp\Bigl(\xi k + \frac{\omega^2 k^2}{2}\Bigr)\,
  \frac{\Phi\bigl(\tau + \omega \alpha k / \sqrt{1 + \alpha^2}\bigr)}{\Phi(\tau)}.$$ -/
theorem mgf_extendedSkewNormalMeasure {ξ ω α τ : ℝ} (hω : 0 < ω) (k : ℝ) :
    ProbabilityTheory.mgf id (extendedSkewNormalMeasure ξ ω α τ) k =
      Real.exp (ξ * k + ω ^ 2 * k ^ 2 / 2) *
        (stdGaussianCDF (τ + ω * α * k / Real.sqrt (1 + α ^ 2)) / stdGaussianCDF τ) := by
  rw [ProbabilityTheory.mgf, extendedSkewNormalMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_extendedSkewNormalPDF ξ ω α τ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have htoReal : (∫ x : ℝ, (ENNReal.ofReal (extendedSkewNormalPDF ξ ω α τ x)).toReal •
        Real.exp (k * id x)) =
      ∫ x : ℝ, extendedSkewNormalPDF ξ ω α τ x * Real.exp (k * x) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal (extendedSkewNormalPDF_nonneg _ _ _ _ _)]
  rw [htoReal]
  let g : ℝ → ℝ := fun y ↦ stdGaussianPDF y * Real.exp (k * ω * y) *
    stdGaussianCDF (α * y + τ * Real.sqrt (1 + α ^ 2))
  have hfun : (fun x : ℝ ↦ extendedSkewNormalPDF ξ ω α τ x * Real.exp (k * x)) =
      fun x ↦ ((1 / ω) * (stdGaussianCDF τ)⁻¹ * Real.exp (ξ * k)) * g (ω⁻¹ * (x - ξ)) := by
    ext x
    rw [extendedSkewNormalPDF_of_pos hω]
    have hkx : k * x = ξ * k + k * ω * (ω⁻¹ * (x - ξ)) := by field_simp [hω.ne']; ring
    simp only [g]
    rw [hkx, Real.exp_add, show (x - ξ) / ω = ω⁻¹ * (x - ξ) by ring]
    ring
  have hg_int : ∫ y : ℝ, g y = Real.exp (ω ^ 2 * k ^ 2 / 2) *
      stdGaussianCDF (τ + ω * α * k / Real.sqrt (1 + α ^ 2)) := by
    have hshift : g = fun y ↦ Real.exp (ω ^ 2 * k ^ 2 / 2) *
        (stdGaussianPDF (y - ω * k) *
          stdGaussianCDF (α * (y - ω * k) + (τ * Real.sqrt (1 + α ^ 2) + α * ω * k))) := by
      ext y
      simp only [g]
      have hexp_gauss : stdGaussianPDF y * Real.exp (k * ω * y) =
          Real.exp (ω ^ 2 * k ^ 2 / 2) * stdGaussianPDF (y - ω * k) := by
        rw [stdGaussianPDF_eq, stdGaussianPDF_eq]
        have hsq : -(y ^ 2) / 2 + k * ω * y = ω ^ 2 * k ^ 2 / 2 + -(y - ω * k) ^ 2 / 2 := by
          ring
        rw [mul_assoc, ← Real.exp_add,
          show -y ^ 2 / 2 + k * ω * y = -(y ^ 2) / 2 + k * ω * y by ring, hsq, Real.exp_add]
        ring
      have harg : α * y + τ * Real.sqrt (1 + α ^ 2) =
          α * (y - ω * k) + (τ * Real.sqrt (1 + α ^ 2) + α * ω * k) := by ring
      rw [harg, ← mul_assoc, hexp_gauss]
    rw [hshift, integral_const_mul,
      integral_sub_right_eq_self (fun z ↦ stdGaussianPDF z *
        stdGaussianCDF (α * z + (τ * Real.sqrt (1 + α ^ 2) + α * ω * k))) (ω * k),
      integral_stdGaussianPDF_mul_stdGaussianCDF_affine]
    have hrad_ne : Real.sqrt (1 + α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    congr 2
    field_simp [hrad_ne]
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun z ↦ g (ω⁻¹ * z)) ξ,
    Measure.integral_comp_mul_left g ω⁻¹, smul_eq_mul, inv_inv, abs_of_pos hω, hg_int,
    Real.exp_add]
  field_simp [hω.ne']

end ExtendedSkewNormalMGF

/-! ### Moment-generating function of the time-varying skew-normal diffusion (Appendix C) -/

section TimeVarMGF

/-- Exact moment-generating function of the increment $X_t^\pm - x_0$ of the time-varying
skew-normal diffusion on $[0, T)$:
$$M^\pm(k, t) = e^{k^2 t / 2}\,
  \frac{\Phi\bigl(\mathrm{sgn}\,(x_0 + k t) / \sqrt{T}\bigr)}
       {\Phi\bigl(\mathrm{sgn}\,x_0 / \sqrt{T}\bigr)}.$$ -/
@[expose] def timeVarMGF (sgn T x₀ t k : ℝ) : ℝ :=
  Real.exp (k ^ 2 * t / 2) *
    (stdGaussianCDF (sgn * (x₀ + k * t) / Real.sqrt T) /
      stdGaussianCDF (sgn * x₀ / Real.sqrt T))

/-- At $k = 0$, `timeVarMGF` normalizes to $1$. -/
@[simp] theorem timeVarMGF_zero (sgn T x₀ t : ℝ) : timeVarMGF sgn T x₀ t 0 = 1 := by
  simp only [timeVarMGF, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_div, Real.exp_zero, add_zero, one_mul]
  exact div_self (stdGaussianCDF_ne_zero _)

/-- Strict positivity of `timeVarMGF`. -/
theorem timeVarMGF_pos (sgn T x₀ t k : ℝ) : 0 < timeVarMGF sgn T x₀ t k := by
  rw [timeVarMGF]
  exact mul_pos (Real.exp_pos _) (div_pos (stdGaussianCDF_pos _) (stdGaussianCDF_pos _))

/-- Error-function representation of `timeVarMGF` (repaired Eq. (30)):
$$M^\pm(k, t) = e^{k^2 t / 2}\,
  \frac{1 \pm \mathrm{Erf}\bigl(\frac{x_0 + kt}{\sqrt{2T}}\bigr)}
       {1 \pm \mathrm{Erf}\bigl(\frac{x_0}{\sqrt{2T}}\bigr)}.$$ -/
theorem timeVarMGF_eq_erf {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hT : 0 < T) (x₀ t k : ℝ) :
    timeVarMGF sgn T x₀ t k =
      Real.exp (k ^ 2 * t / 2) *
        ((1 + sgn * TauCeti.Real.erf ((x₀ + k * t) / Real.sqrt (2 * T))) /
          (1 + sgn * TauCeti.Real.erf (x₀ / Real.sqrt (2 * T)))) := by
  have hcdf (u : ℝ) :
      stdGaussianCDF (sgn * u / Real.sqrt T) =
        (1 + sgn * TauCeti.Real.erf (u / Real.sqrt (2 * T))) / 2 := by
    rw [stdGaussianCDF_eq_one_add_erf_div_two]
    have hsqrt : Real.sqrt (2 * T) = Real.sqrt T * Real.sqrt 2 := by
      rw [mul_comm, Real.sqrt_mul hT.le]
    rw [show sgn * u / Real.sqrt T / Real.sqrt 2 = sgn * (u / Real.sqrt (2 * T)) by
      rw [hsqrt]; ring]
    rcases hsgn with rfl | rfl
    · simp only [one_mul]
    · simp only [neg_mul, one_mul, TauCeti.Real.erf_neg]
  rw [timeVarMGF, hcdf (x₀ + k * t), hcdf x₀, div_div_div_cancel_right₀ two_ne_zero]

/-- Increment moment-generating function of the density `timeVarTPD` in `ProbabilityTheory.mgf`
form for $0 < t < T$. -/
theorem mgf_id_sub_timeVarTPD {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x₀ k : ℝ) :
    ProbabilityTheory.mgf (fun x ↦ x - x₀)
        (volume.withDensity fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ t x)) k =
      timeVarMGF sgn T x₀ t k := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hTt : 0 < T - t := sub_pos.mpr htT
  have hT : 0 < T := lt_trans ht0 htT
  let α : ℝ := sgn * Real.sqrt (t / (T - t))
  let τ : ℝ := sgn * x₀ / Real.sqrt T
  have hmeas : (volume.withDensity fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ t x)) =
      extendedSkewNormalMeasure x₀ (Real.sqrt t) α τ := by
    rw [extendedSkewNormalMeasure_def]
    congr 1
    ext x
    exact congrArg ENNReal.ofReal (timeVarTPD_eq_extendedSkewNormalPDF hsgn ht0 htT x)
  have hsub : (fun x : ℝ ↦ x - x₀) = fun x ↦ x + (-x₀) := funext fun x ↦ sub_eq_add_neg x x₀
  rw [hmeas, hsub, ProbabilityTheory.mgf_add_const (-x₀),
    show (fun x : ℝ ↦ x) = id from rfl, mgf_extendedSkewNormalMeasure (Real.sqrt_pos.mpr ht0) k]
  have hrad : Real.sqrt (1 + α ^ 2) = Real.sqrt T / Real.sqrt (T - t) := by
    have h1α : 1 + α ^ 2 = T / (T - t) := by
      dsimp only [α]
      rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (div_nonneg ht0.le hTt.le)]
      field_simp [hTt.ne']; ring
    rw [h1α, Real.sqrt_div hT.le]
  have harg : τ + Real.sqrt t * α * k / Real.sqrt (1 + α ^ 2) =
      sgn * (x₀ + k * t) / Real.sqrt T := by
    dsimp only [α, τ]
    rw [hrad, Real.sqrt_div ht0.le]
    field_simp [(Real.sqrt_pos.mpr hT).ne', (Real.sqrt_pos.mpr hTt).ne']
    rw [Real.sq_sqrt ht0.le]
  have hexp : Real.exp (x₀ * k + Real.sqrt t ^ 2 * k ^ 2 / 2) * Real.exp (k * -x₀) =
      Real.exp (k ^ 2 * t / 2) := by
    rw [← Real.exp_add, Real.sq_sqrt ht0.le]; congr 1; ring
  rw [harg, timeVarMGF, mul_right_comm, hexp]

/-- Integral form of the moment-generating function of `timeVarTPD` (Appendix C, lines 991–1009)
for $0 < t < T$:
$$\int_{\mathbb{R}} e^{k(x - x_0)}\, Q^\pm(x, t \mid x_0, 0)\,dx = M^\pm(k, t).$$ -/
theorem mgf_timeVarTPD {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x₀ k : ℝ) :
    ∫ x : ℝ, Real.exp (k * (x - x₀)) * timeVarTPD sgn T x₀ t x =
      timeVarMGF sgn T x₀ t k := by
  have hmgf := mgf_id_sub_timeVarTPD hsgn ht0 htT x₀ k
  rw [ProbabilityTheory.mgf,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_timeVarTPD sgn T x₀ t).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hmgf
  rw [← hmgf]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (timeVarTPD_nonneg sgn T x₀ t x), mul_comm]

/-- Moment-generating function of the Brownian coordinate $W_t$ under the Doob-tilted probability
measure `timeVarDoobMeasure P sgn T x₀ W t` for $0 < t < T$. -/
theorem mgf_timeVarDoobMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x₀ : ℝ) {t : ℝ≥0} (ht0 : 0 < t) (htT : (t : ℝ) < T) (hWt : Measurable (W t)) (k : ℝ) :
    ProbabilityTheory.mgf (fun ω ↦ W t ω) (timeVarDoobMeasure P sgn T x₀ W t) k =
      timeVarMGF sgn T x₀ (t : ℝ) k := by
  have hcomp : (fun x : ℝ ↦ x - x₀) ∘ (fun ω : Ω ↦ x₀ + W t ω) = fun ω ↦ W t ω := by
    ext ω; simp only [Function.comp_apply, add_sub_cancel_left]
  have hmap_mgf : ProbabilityTheory.mgf (fun x ↦ x - x₀)
      ((timeVarDoobMeasure P sgn T x₀ W t).map (fun ω ↦ x₀ + W t ω)) k =
      ProbabilityTheory.mgf (fun ω ↦ W t ω) (timeVarDoobMeasure P sgn T x₀ W t) k := by
    rw [ProbabilityTheory.mgf_map (hWt.const_add x₀).aemeasurable
      (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (k * (x - x₀))).aestronglyMeasurable,
      hcomp]
  rw [← hmap_mgf, (map_timeVarDoobMeasure_eq hW hsgn x₀ ht0 htT hWt).1]
  exact mgf_id_sub_timeVarTPD hsgn (NNReal.coe_pos.mpr ht0) htT x₀ k

end TimeVarMGF

/-! ### Repaired Corollary 3 (`ONETWO`): MGF derivatives, moments, and sub-diffusivity -/

section MomentsAndSubdiffusivity

private lemma hasDerivAt_exp_half_sq (t k : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2 * t / 2)) (k * t * Real.exp (k ^ 2 * t / 2)) k := by
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * k) k := by simpa using hasDerivAt_pow 2 k
  simpa [mul_comm] using (((hsq.mul_const t).div_const 2).congr_deriv (by ring)).exp

private lemma hasDerivAt_affine_div_sqrt (sgn T x₀ t k : ℝ) :
    HasDerivAt (fun r : ℝ ↦ sgn * (x₀ + r * t) / Real.sqrt T) (sgn * t / Real.sqrt T) k := by
  have h1 : HasDerivAt (fun r : ℝ ↦ x₀ + r * t) t k := by
    simpa using ((hasDerivAt_id k).mul_const t).const_add x₀
  exact (h1.const_mul sgn).div_const (Real.sqrt T)

private lemma hasDerivAt_timeVarMGF (sgn T x₀ t k : ℝ) :
    HasDerivAt (timeVarMGF sgn T x₀ t)
      ((k * t * Real.exp (k ^ 2 * t / 2)) *
          (stdGaussianCDF (sgn * (x₀ + k * t) / Real.sqrt T) /
            stdGaussianCDF (sgn * x₀ / Real.sqrt T)) +
        Real.exp (k ^ 2 * t / 2) *
          ((sgn * t / Real.sqrt T) *
            stdGaussianPDF (sgn * (x₀ + k * t) / Real.sqrt T) /
            stdGaussianCDF (sgn * x₀ / Real.sqrt T)))
      k := by
  have hΦ : HasDerivAt (fun r : ℝ ↦ stdGaussianCDF (sgn * (x₀ + r * t) / Real.sqrt T) /
        stdGaussianCDF (sgn * x₀ / Real.sqrt T))
      (stdGaussianPDF (sgn * (x₀ + k * t) / Real.sqrt T) * (sgn * t / Real.sqrt T) /
        stdGaussianCDF (sgn * x₀ / Real.sqrt T)) k :=
    ((hasDerivAt_stdGaussianCDF _).comp k (hasDerivAt_affine_div_sqrt sgn T x₀ t k)).div_const _
  refine ((hasDerivAt_exp_half_sq t k).mul hΦ).congr_deriv ?_
  ring

/-- First derivative of `timeVarMGF` at $k = 0$:
$$\left.\frac{d}{dk} M^\pm(k, t)\right|_{k=0} = t\,f_\pm(x_0, 0).$$ -/
theorem hasDerivAt_timeVarMGF_zero {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hT : 0 < T)
    (x₀ t : ℝ) :
    HasDerivAt (timeVarMGF sgn T x₀ t) (t * timeVarDrift sgn T 0 x₀) 0 := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsqrt_2T : Real.sqrt (2 * T) = Real.sqrt T * Real.sqrt 2 := by
    rw [mul_comm, Real.sqrt_mul hT.le]
  have hden_eq : 1 + sgn * TauCeti.Real.erf (x₀ / Real.sqrt (2 * T)) =
      2 * stdGaussianCDF (sgn * x₀ / Real.sqrt T) := by
    rw [stdGaussianCDF_eq_one_add_erf_div_two,
      show sgn * x₀ / Real.sqrt T / Real.sqrt 2 = sgn * (x₀ / Real.sqrt (2 * T)) by
        rw [hsqrt_2T]; ring]
    rcases hsgn with rfl | rfl <;> simp [TauCeti.Real.erf_neg] <;> ring
  have hu : HasDerivAt (fun r : ℝ ↦ (x₀ + r * t) / Real.sqrt (2 * T))
      (t / Real.sqrt (2 * T)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ x₀ + r * t) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add x₀
    exact h1.div_const (Real.sqrt (2 * T))
  have herf : HasDerivAt (fun r : ℝ ↦
        (1 + sgn * TauCeti.Real.erf ((x₀ + r * t) / Real.sqrt (2 * T))) /
          (1 + sgn * TauCeti.Real.erf (x₀ / Real.sqrt (2 * T))))
      ((sgn * (2 / Real.sqrt Real.pi * Real.exp (-(x₀ / Real.sqrt (2 * T)) ^ 2)) *
          (t / Real.sqrt (2 * T))) /
        (1 + sgn * TauCeti.Real.erf (x₀ / Real.sqrt (2 * T)))) 0 := by
    have hcomp := (TauCeti.Real.hasDerivAt_erf ((x₀ + (0 : ℝ) * t) / Real.sqrt (2 * T))).comp 0 hu
    refine (((hcomp.const_mul sgn).const_add 1).div_const
      (1 + sgn * TauCeti.Real.erf (x₀ / Real.sqrt (2 * T)))).congr_deriv ?_
    rw [zero_mul, add_zero]; ring
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2 * t / 2)) 0 0 := by
    simpa using hasDerivAt_exp_half_sq t 0
  rw [funext (timeVarMGF_eq_erf hsgn hT x₀ t)]
  refine (hexp.fun_mul herf).congr_deriv ?_
  simp only [zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, one_mul, zero_add]
  rw [hden_eq, timeVarDrift_def, timeVarSkewness_def,
    sub_zero, inverseMillsRatio_def, stdGaussianPDF_eq]
  have hexp_eq : Real.exp (-(x₀ / Real.sqrt (2 * T)) ^ 2) =
      Real.exp (-(sgn * (1 / Real.sqrt T) * x₀) ^ 2 / 2) := by
    congr 1
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, one_div, inv_pow,
      Real.sq_sqrt hT.le, hsgn2, one_mul]
    ring
  rw [hexp_eq, show sgn * x₀ / Real.sqrt T = sgn * (1 / Real.sqrt T) * x₀ by ring,
    hsqrt_2T, Real.sqrt_mul zero_le_two Real.pi]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne',
    (Real.sqrt_pos.mpr hT).ne', stdGaussianCDF_ne_zero (sgn * (1 / Real.sqrt T) * x₀)]

/-- Second derivative of `timeVarMGF` at $k = 0$ (repaired Eq. (31)):
$$\left.\frac{d^2}{dk^2} M^\pm(k, t)\right|_{k=0} =
  t\Bigl[1 - \frac{t}{T}\,x_0\,f_\pm(x_0, 0)\Bigr].$$ -/
theorem hasDerivAt_deriv_timeVarMGF_zero {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hT : 0 < T) (x₀ t : ℝ) :
    HasDerivAt (deriv (timeVarMGF sgn T x₀ t))
      (t * (1 - (t / T) * x₀ * timeVarDrift sgn T 0 x₀)) 0 := by
  have hsgn3 : sgn ^ 3 = sgn := by rcases hsgn with rfl | rfl <;> norm_num
  have hd_eq : deriv (timeVarMGF sgn T x₀ t) = fun k ↦
      (k * t * Real.exp (k ^ 2 * t / 2)) *
          (stdGaussianCDF (sgn * (x₀ + k * t) / Real.sqrt T) /
            stdGaussianCDF (sgn * x₀ / Real.sqrt T)) +
        Real.exp (k ^ 2 * t / 2) *
          ((sgn * t / Real.sqrt T) *
            stdGaussianPDF (sgn * (x₀ + k * t) / Real.sqrt T) /
            stdGaussianCDF (sgn * x₀ / Real.sqrt T)) :=
    funext fun k ↦ (hasDerivAt_timeVarMGF sgn T x₀ t k).deriv
  rw [hd_eq]
  have hu := hasDerivAt_affine_div_sqrt sgn T x₀ t 0
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2 * t / 2)) 0 0 := by
    simpa using hasDerivAt_exp_half_sq t 0
  have hkt_exp : HasDerivAt (fun r : ℝ ↦ r * t * Real.exp (r ^ 2 * t / 2)) t 0 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ r * t) t 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const t
    simpa using hlin.fun_mul hexp
  have hΦ : HasDerivAt (fun r : ℝ ↦ stdGaussianCDF (sgn * (x₀ + r * t) / Real.sqrt T) /
        stdGaussianCDF (sgn * x₀ / Real.sqrt T))
      (stdGaussianPDF (sgn * x₀ / Real.sqrt T) * (sgn * t / Real.sqrt T) /
        stdGaussianCDF (sgn * x₀ / Real.sqrt T)) 0 := by
    simpa [zero_mul, add_zero] using ((hasDerivAt_stdGaussianCDF _).comp 0 hu).div_const _
  have hterm1 : HasDerivAt (fun r : ℝ ↦ (r * t * Real.exp (r ^ 2 * t / 2)) *
        (stdGaussianCDF (sgn * (x₀ + r * t) / Real.sqrt T) /
          stdGaussianCDF (sgn * x₀ / Real.sqrt T))) t 0 := by
    refine (hkt_exp.fun_mul hΦ).congr_deriv ?_
    simp [div_self (stdGaussianCDF_ne_zero _)]
  have hφ : HasDerivAt (fun r : ℝ ↦ (sgn * t / Real.sqrt T) *
        stdGaussianPDF (sgn * (x₀ + r * t) / Real.sqrt T) /
        stdGaussianCDF (sgn * x₀ / Real.sqrt T))
      ((sgn * t / Real.sqrt T) *
        (-(sgn * x₀ / Real.sqrt T) * stdGaussianPDF (sgn * x₀ / Real.sqrt T) *
          (sgn * t / Real.sqrt T)) /
        stdGaussianCDF (sgn * x₀ / Real.sqrt T)) 0 := by
    have hcomp := (hasDerivAt_stdGaussianPDF (sgn * (x₀ + 0 * t) / Real.sqrt T)).comp 0 hu
    simpa [zero_mul, add_zero] using (hcomp.const_mul (sgn * t / Real.sqrt T)).div_const _
  have hterm2 : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2 * t / 2) *
        ((sgn * t / Real.sqrt T) *
          stdGaussianPDF (sgn * (x₀ + r * t) / Real.sqrt T) /
          stdGaussianCDF (sgn * x₀ / Real.sqrt T)))
      ((sgn * t / Real.sqrt T) *
        (-(sgn * x₀ / Real.sqrt T) * stdGaussianPDF (sgn * x₀ / Real.sqrt T) *
          (sgn * t / Real.sqrt T)) /
        stdGaussianCDF (sgn * x₀ / Real.sqrt T)) 0 := by
    simpa using hexp.fun_mul hφ
  refine (hterm1.fun_add hterm2).congr_deriv ?_
  rw [timeVarDrift_def, timeVarSkewness_def, sub_zero, inverseMillsRatio_def]
  have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  rw [show sgn * x₀ / Real.sqrt T = sgn * (1 / Real.sqrt T) * x₀ by ring]
  field_simp [hT.ne', (Real.sqrt_pos.mpr hT).ne',
    stdGaussianCDF_ne_zero (sgn * (1 / Real.sqrt T) * x₀)]
  rw [hsgn3, show Real.sqrt T ^ 3 = Real.sqrt T ^ 2 * Real.sqrt T by ring, hsqT]
  ring

/-- First increment moment of `timeVarTPD` (repaired Eq. (31)) for $0 < t < T$:
$$\int_{\mathbb{R}} (x - x_0)\, Q^\pm(x, t \mid x_0, 0)\,dx = t\,f_\pm(x_0, 0).$$ -/
theorem integral_sub_mul_timeVarTPD {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x₀ : ℝ) :
    ∫ x : ℝ, (x - x₀) * timeVarTPD sgn T x₀ t x = t * timeVarDrift sgn T 0 x₀ := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ t x)
  have hmgf_eq : ProbabilityTheory.mgf (fun x : ℝ ↦ x - x₀) μ = timeVarMGF sgn T x₀ t :=
    funext (mgf_id_sub_timeVarTPD hsgn ht0 htT x₀)
  have hderiv := deriv_mgf_zero (zero_mem_interior_integrableExpSet_timeVarTPD sgn T x₀ ht0)
  rw [hmgf_eq, (hasDerivAt_timeVarMGF_zero hsgn (lt_trans ht0 htT) x₀ t).deriv] at hderiv
  rw [hderiv, integral_withDensity_eq_integral_toReal_smul
    (measurable_timeVarTPD sgn T x₀ t).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (timeVarTPD_nonneg sgn T x₀ t x), mul_comm]

/-- Second increment moment of `timeVarTPD` (repaired Eq. (31)) for $0 < t < T$:
$$\int_{\mathbb{R}} (x - x_0)^2\, Q^\pm(x, t \mid x_0, 0)\,dx =
  t\Bigl[1 - \frac{t}{T}\,x_0\,f_\pm(x_0, 0)\Bigr].$$ -/
theorem integral_sub_sq_mul_timeVarTPD {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x₀ : ℝ) :
    ∫ x : ℝ, (x - x₀) ^ 2 * timeVarTPD sgn T x₀ t x =
      t * (1 - (t / T) * x₀ * timeVarDrift sgn T 0 x₀) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ t x)
  have hmgf_eq : ProbabilityTheory.mgf (fun x : ℝ ↦ x - x₀) μ = timeVarMGF sgn T x₀ t :=
    funext (mgf_id_sub_timeVarTPD hsgn ht0 htT x₀)
  have hderiv2 := iteratedDeriv_mgf_zero
    (zero_mem_interior_integrableExpSet_timeVarTPD sgn T x₀ ht0) 2
  rw [iteratedDeriv_succ, iteratedDeriv_one, hmgf_eq,
    (hasDerivAt_deriv_timeVarMGF_zero hsgn (lt_trans ht0 htT) x₀ t).deriv] at hderiv2
  rw [hderiv2, integral_withDensity_eq_integral_toReal_smul
    (measurable_timeVarTPD sgn T x₀ t).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.pow_apply, smul_eq_mul, ENNReal.toReal_ofReal (timeVarTPD_nonneg sgn T x₀ t x),
    mul_comm]

/-- Diffusive second moment at $x_0 = 0$: $\int_{\mathbb{R}} x^2\, Q^\pm(x, t \mid 0, 0)\,dx = t$
for all $0 < t < T$. -/
theorem timeVarTPD_secondMoment_zero {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) :
    ∫ x : ℝ, (x - 0) ^ 2 * timeVarTPD sgn T 0 t x = t := by
  rw [integral_sub_sq_mul_timeVarTPD hsgn ht0 htT 0, mul_zero, zero_mul, sub_zero, mul_one]

private lemma timeVarDrift_pos_gt_zero {T : ℝ} (hT : 0 < T) (x₀ : ℝ) :
    0 < timeVarDrift 1 T 0 x₀ := by
  rw [timeVarDrift_def, timeVarSkewness_def, sub_zero]
  exact mul_pos (mul_pos one_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hT)))
    (inverseMillsRatio_pos _)

private lemma timeVarDrift_neg_lt_zero {T : ℝ} (hT : 0 < T) (x₀ : ℝ) :
    timeVarDrift (-1) T 0 x₀ < 0 := by
  rw [timeVarDrift_def, timeVarSkewness_def, sub_zero]
  have hsk : 0 < 1 / Real.sqrt T := one_div_pos.mpr (Real.sqrt_pos.mpr hT)
  have hr := inverseMillsRatio_pos (-1 * (1 / Real.sqrt T) * x₀)
  nlinarith

/-- **Sub-diffusivity** of the right-skewed diffusion ($\mathrm{sgn} = 1$) for $x_0 > 0$:
$$\int_{\mathbb{R}} (x - x_0)^2\, Q^+(x, t \mid x_0, 0)\,dx < t.$$ -/
theorem timeVarTPD_secondMoment_lt_diffusion {T x₀ t : ℝ}
    (ht0 : 0 < t) (htT : t < T) (hx₀ : 0 < x₀) :
    ∫ x : ℝ, (x - x₀) ^ 2 * timeVarTPD 1 T x₀ t x < t := by
  have hT : 0 < T := lt_trans ht0 htT
  rw [integral_sub_sq_mul_timeVarTPD (Or.inl rfl) ht0 htT x₀]
  have hpos : 0 < (t / T) * x₀ * timeVarDrift 1 T 0 x₀ :=
    mul_pos (mul_pos (div_pos ht0 hT) hx₀) (timeVarDrift_pos_gt_zero hT x₀)
  nlinarith

/-- **Strict positivity of the increment variance** of `timeVarTPD` for all $0 < t < T$ and
$x_0 \in \mathbb{R}$, proved via Sampford's inequality `inverseMillsRatio_mul_add_lt_one`. -/
theorem timeVarTPD_variance_pos {sgn T x₀ t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) :
    0 < (∫ x : ℝ, (x - x₀) ^ 2 * timeVarTPD sgn T x₀ t x) -
      (∫ x : ℝ, (x - x₀) * timeVarTPD sgn T x₀ t x) ^ 2 := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hT : 0 < T := lt_trans ht0 htT
  rw [integral_sub_sq_mul_timeVarTPD hsgn ht0 htT x₀, integral_sub_mul_timeVarTPD hsgn ht0 htT x₀]
  let u : ℝ := sgn * x₀ / Real.sqrt T
  let r : ℝ := inverseMillsRatio u
  have hdrift : timeVarDrift sgn T 0 x₀ = (sgn / Real.sqrt T) * r := by
    rw [timeVarDrift_def, timeVarSkewness_def, sub_zero]; simp only [u, r]; ring
  have hvar_eq : t * (1 - (t / T) * x₀ * timeVarDrift sgn T 0 x₀) -
      (t * timeVarDrift sgn T 0 x₀) ^ 2 =
      t * (1 - (t / T) * (r * (u + r))) := by
    rw [hdrift]
    have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
    dsimp only [u]
    field_simp [hT.ne', (Real.sqrt_pos.mpr hT).ne']
    rw [hsgn2]
    linear_combination t * r ^ 2 * hsqT
  rw [hvar_eq]
  have hprod_lt : (t / T) * (r * (u + r)) < 1 := by
    calc
      (t / T) * (r * (u + r)) < (t / T) * 1 :=
        mul_lt_mul_of_pos_left (inverseMillsRatio_mul_add_lt_one u) (div_pos ht0 hT)
      _ = t / T := mul_one _
      _ < 1 := (div_lt_one hT).mpr htT
  exact mul_pos ht0 (sub_pos.mpr hprod_lt)

end MomentsAndSubdiffusivity

/-! ### Verified v4 source counterexamples for literal `MOMENTSG` (L551) and `ONETWO` (L571–573) -/

section Counterexamples

/-- Literal printed generating-function formula `G_±(k, t)` from v4 Eq. (30) (line
551) and Appendix C (unnumbered display, line 1007): omits the `exp (k^2 * t / 2)` factor on the
`Erf` term and uses `x₀ - k * t` instead of `x₀ + k * t`. -/
@[expose] def literalMomentsG (sgn T x₀ t k : ℝ) : ℝ :=
  (Real.exp (k ^ 2 * t / 2) + sgn * TauCeti.Real.erf ((x₀ - k * t) / Real.sqrt (2 * T))) /
    (1 + sgn * TauCeti.Real.erf (x₀ / Real.sqrt (2 * T)))

/-- **v4 Eq. (30) counterexample at `(sgn, T, x₀, t, k) = (1, 2, 0, 1, 1)`**:
the literal printed expression `literalMomentsG 1 2 0 1 1 = exp (1 / 2) - erf (1 / 2)` is strictly
less than `timeVarMGF 1 2 0 1 1 = exp (1 / 2) * (1 + erf (1 / 2))`. -/
theorem literalMomentsG_ne_timeVarMGF :
    literalMomentsG 1 2 0 1 1 ≠ timeVarMGF 1 2 0 1 1 := by
  have hlit : literalMomentsG 1 2 0 1 1 = Real.exp (1 / 2) - TauCeti.Real.erf (1 / 2) := by
    rw [literalMomentsG, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num [TauCeti.Real.erf_neg]; ring
  have htrue : timeVarMGF 1 2 0 1 1 =
      Real.exp (1 / 2) * (1 + TauCeti.Real.erf (1 / 2)) := by
    rw [timeVarMGF_eq_erf (Or.inl rfl) two_pos 0 1 1,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have herf_pos : 0 < TauCeti.Real.erf (1 / 2) := TauCeti.Real.erf_pos (by norm_num)
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hlt : literalMomentsG 1 2 0 1 1 < timeVarMGF 1 2 0 1 1 := by
    rw [hlit, htrue]; nlinarith
  exact hlt.ne

/-- **v4 Eq. (30) integral counterexample**: `literalMomentsG 1 2 0 1 1` differs
from the actual moment-generating integral of `timeVarTPD 1 2 0 1`. -/
theorem literalMomentsG_ne_integral :
    literalMomentsG 1 2 0 1 1 ≠
      ∫ x : ℝ, Real.exp (1 * (x - 0)) * timeVarTPD 1 2 0 1 x := by
  rw [mgf_timeVarTPD (Or.inl rfl) one_pos (by norm_num : (1 : ℝ) < 2) 0 1]
  exact literalMomentsG_ne_timeVarMGF

/-- **v4 Eq. (30) counterexample at nonzero start `(sgn, T, x₀, t, k) = (1, 2, 1, 1,
1)`**: even at $x_0 = 1$ where the `x₀ - k * t` term vanishes, omitting `exp (1 / 2)` on `Erf`
leaves `literalMomentsG 1 2 1 1 1 < timeVarMGF 1 2 1 1 1`. -/
theorem literalMomentsG_ne_timeVarMGF_at_one :
    literalMomentsG 1 2 1 1 1 ≠ timeVarMGF 1 2 1 1 1 := by
  have hlit : literalMomentsG 1 2 1 1 1 =
      Real.exp (1 / 2) / (1 + TauCeti.Real.erf (1 / 2)) := by
    rw [literalMomentsG, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  have htrue : timeVarMGF 1 2 1 1 1 =
      Real.exp (1 / 2) * ((1 + TauCeti.Real.erf 1) / (1 + TauCeti.Real.erf (1 / 2))) := by
    rw [timeVarMGF_eq_erf (Or.inl rfl) two_pos 1 1 1,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have hden_pos : 0 < 1 + TauCeti.Real.erf (1 / 2) := by
    linarith [TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have herf1_pos : 0 < TauCeti.Real.erf 1 := TauCeti.Real.erf_pos one_pos
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hlt : literalMomentsG 1 2 1 1 1 < timeVarMGF 1 2 1 1 1 := by
    rw [hlit, htrue, mul_div_assoc', div_lt_div_iff_of_pos_right hden_pos]; nlinarith
  exact hlt.ne

/-- **v4 Eq. (31) first-moment counterexample** (line 571): the literal formula pairs
the `+` process (`timeVarTPD 1`) with `f_-` (`timeVarDrift (-1)`), which is strictly negative,
whereas the actual first increment moment `t * timeVarDrift 1 T 0 x₀` is strictly positive for
every $0 < t < T$ and $x_0 \in \mathbb{R}$. -/
theorem literalOnetwo_mean_ne {T t : ℝ} (ht0 : 0 < t) (htT : t < T) (x₀ : ℝ) :
    t * timeVarDrift (-1) T 0 x₀ ≠ ∫ x : ℝ, (x - x₀) * timeVarTPD 1 T x₀ t x := by
  have hT : 0 < T := lt_trans ht0 htT
  rw [integral_sub_mul_timeVarTPD (Or.inl rfl) ht0 htT x₀]
  have hneg := timeVarDrift_neg_lt_zero hT x₀
  have hpos := timeVarDrift_pos_gt_zero hT x₀
  nlinarith

/-- **v4 Eq. (31) second-moment counterexample** (line 573): pairing `timeVarTPD 1`
with `timeVarDrift (-1)` fails the actual second increment moment for every $0 < t < T$ and
$x_0 \ne 0$. -/
theorem literalOnetwo_secondMoment_ne {T t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    t * (1 - (t / T) * x₀ * timeVarDrift (-1) T 0 x₀) ≠
      ∫ x : ℝ, (x - x₀) ^ 2 * timeVarTPD 1 T x₀ t x := by
  have hT : 0 < T := lt_trans ht0 htT
  rw [integral_sub_sq_mul_timeVarTPD (Or.inl rfl) ht0 htT x₀]
  have hdiff : 0 < timeVarDrift 1 T 0 x₀ - timeVarDrift (-1) T 0 x₀ := by
    linarith [timeVarDrift_neg_lt_zero hT x₀, timeVarDrift_pos_gt_zero hT x₀]
  have hsub_ne : t * (1 - (t / T) * x₀ * timeVarDrift (-1) T 0 x₀) -
      t * (1 - (t / T) * x₀ * timeVarDrift 1 T 0 x₀) ≠ 0 := by
    rw [show t * (1 - (t / T) * x₀ * timeVarDrift (-1) T 0 x₀) -
        t * (1 - (t / T) * x₀ * timeVarDrift 1 T 0 x₀) =
        t * (t / T) * x₀ * (timeVarDrift 1 T 0 x₀ - timeVarDrift (-1) T 0 x₀) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht0.ne' (div_pos ht0 hT).ne') hx₀) hdiff.ne'
  exact sub_ne_zero.mp hsub_ne

end Counterexamples

end Papers.arxiv_2301_09225

end
