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

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_02698.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Riemann–Liouville Fractional Derivatives of Negative Order and Complex Power Means

Formalization of Section 2 (`sec:neg`) of *Power means of random variables and characterizations
of distributions via fractional calculus* (`arXiv:2312.02698`).

## Main declarations

- `leftFracDerivNeg`: Riemann–Liouville left fractional derivative of negative order `\lambda \in U`
  at `t = 0`.
- `integrable_cpow_of_upperHalfPlane`, `leftFracDerivNeg_charFun_upperHalfPlane`,
  `integrable_cpow_of_lowerHalfPlane`, `leftFracDerivNeg_charFun_lowerHalfPlane`: fractional-order
  derivative representation of complex moments `E[Z^\lambda]` on `\mathbb{H}` and `-\mathbb{H}`.
- `memLp_add_cpow_top`, `expect_add_cpow_eq_integral_charFun_neg`: `L^\infty` boundedness and
  characteristic-function integral formula for `E[(X + \alpha)^\lambda]` when `X` is real-valued
  and `\alpha \in \mathbb{H}`.
- `leftFracDerivNeg_powerMean_upperHalfPlane`: fractional derivative representation of the expected
  complex power mean `E[(\frac{1}{n}\sum_{j=1}^n Z_j^p)^{1/p}]` for i.i.d. `\mathbb{H}`-valued
  random variables and `-1 \le p < 0`.
- `continuousAt_expect_complexPowerMean_neg`: continuity of the expected complex power mean with
  respect to `p \in (-1, 0)`.
- `leftFracDerivNeg_powerMean_real_shift`, `continuousOn_expect_complexPowerMean_real_shift`:
  specialization to shifted i.i.d. real-valued random variables `X_j + \alpha`.

## Source correspondence

- Definition 2.1 (`main.tex:176-181`): `leftFracDerivNeg`.
- Lemma 2.2 (`main.tex:189-231`, `\label{lem:negative-basic-1}`):
  `integrable_cpow_of_upperHalfPlane`, `leftFracDerivNeg_charFun_upperHalfPlane`,
  `integrable_cpow_of_lowerHalfPlane`, `leftFracDerivNeg_charFun_lowerHalfPlane`.
- Proposition 2.3 (`main.tex:244-258`, `\label{prop:integral-neg-fractional}`):
  `memLp_add_cpow_top`, `expect_add_cpow_eq_integral_charFun_neg`.
- Theorem 2.5 (`main.tex:277-305`, `\label{thm:QAM-nega-upper}`):
  `leftFracDerivNeg_powerMean_upperHalfPlane`.
- Proposition 2.6 (`main.tex:309-333`, `\label{prop:neg-conti-parameter}`):
  `continuousAt_expect_complexPowerMean_neg`.
- Corollary 2.7 (`main.tex:337-361`, `\label{cor:neg-gen-real}`):
  `leftFracDerivNeg_powerMean_real_shift`, `continuousOn_expect_complexPowerMean_real_shift`.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Real

/-! ### Riemann–Liouville left fractional derivative of negative order -/

/-- Riemann–Liouville left fractional derivative of order `\lambda` (`\mathrm{Re}(\lambda) < 0`)
at `t = 0`:
`\left.\frac{\partial^\lambda}{\partial t^\lambda} f(t)\right|_{t=0} =
\frac{1}{\Gamma(-\lambda)} \int_0^\infty u^{-\lambda - 1} f(-u)\,du`. -/
@[expose] noncomputable def leftFracDerivNeg (lam : ℂ) (f : ℝ → ℂ) : ℂ :=
  (Complex.Gamma (-lam))⁻¹ * ∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ (-lam - 1) * f (-u)

/-- Unfolding formula for `leftFracDerivNeg`. -/
theorem leftFracDerivNeg_def (lam : ℂ) (f : ℝ → ℂ) :
    leftFracDerivNeg lam f =
      (Complex.Gamma (-lam))⁻¹ * ∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ (-lam - 1) * f (-u) :=
  rfl

/-! ### Fractional derivatives of characteristic functions on half-planes -/

private lemma measurable_cpow_const_local (c : ℂ) : Measurable (fun z : ℂ ↦ z ^ c) := by
  by_cases hc : c = 0
  · subst hc; simp [measurable_const]
  · have heq :
        (fun z : ℂ ↦ z ^ c) = fun z : ℂ ↦ if z = 0 then 0 else Complex.exp (Complex.log z * c) := by
      ext z; by_cases hz : z = 0 <;> simp [hz, hc, Complex.cpow_def_of_ne_zero]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.measurable_exp.comp (Complex.measurable_log.mul_const c))

private lemma integrable_cpow_mul_exp_I_prod_upperHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P) (hZ : ∀ ω, Z ω ∈ upperHalfPlane)
    (hint : Integrable (fun ω ↦ (Z ω).im ^ lam.re) P) :
    Integrable
      (fun p : ℝ × Ω ↦ (p.1 : ℂ) ^ (-lam - 1) * Complex.exp (I * (p.1 : ℂ) * Z p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
  have hlam_pos : 0 < (-lam.re) := neg_pos.mpr (mem_leftHalfPlane_iff.mp hlam)
  have hmeas_prod :
      AEStronglyMeasurable
        (fun p : ℝ × Ω ↦ (p.1 : ℂ) ^ (-lam - 1) * Complex.exp (I * (p.1 : ℂ) * Z p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    have hm1 : AEMeasurable (fun p : ℝ × Ω ↦ (p.1 : ℂ) ^ (-lam - 1))
        ((volume.restrict (Ioi (0 : ℝ))).prod P) :=
      ((measurable_cpow_const_local (-lam - 1)).comp
        (Complex.measurable_ofReal.comp measurable_fst)).aemeasurable
    have hm2 : AEMeasurable (fun p : ℝ × Ω ↦ Complex.exp (I * (p.1 : ℂ) * Z p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod P) :=
      Complex.measurable_exp.comp_aemeasurable
        (((Complex.measurable_ofReal.comp measurable_fst).aemeasurable.const_mul I).mul
          (hZ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    exact (hm1.mul hm2).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas_prod]
  refine ⟨?_, ?_⟩
  · filter_upwards [hmeas_prod.prodMk_right] with ω hω_meas
    have him : 0 < (Z ω).im := mem_upperHalfPlane_iff.mp (hZ ω)
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hlam_pos him).mono' hω_meas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
    have hre : (I * (u : ℂ) * Z ω).re = -(Z ω).im * u := by simp [Complex.mul_re]; ring
    rw [hre]; simp
  · refine (hint.const_mul (Real.Gamma (-lam.re))).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have him : 0 < (Z ω).im := mem_upperHalfPlane_iff.mp (hZ ω)
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hlam_pos him
    have h1r : (1 / (Z ω).im) ^ (-lam.re) = (Z ω).im ^ lam.re := by
      rw [one_div, Real.inv_rpow him.le, ← Real.rpow_neg him.le, neg_neg]
    rw [h1r] at h1
    have hcongr :
        (∫ u : ℝ in Ioi (0 : ℝ),
          ‖(u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * Z ω)‖) =
        ∫ u : ℝ in Ioi (0 : ℝ), u ^ (-lam.re - 1) * Real.exp (-(Z ω).im * u) := by
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
      have hre : (I * (u : ℂ) * Z ω).re = -(Z ω).im * u := by simp [Complex.mul_re]; ring
      rw [hre]; simp
    have h1' :
        (∫ u : ℝ in Ioi (0 : ℝ), u ^ (-lam.re - 1) * Real.exp (-(Z ω).im * u)) =
          (Z ω).im ^ lam.re * Real.Gamma (-lam.re) := by
      refine (integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)).trans h1
      ring_nf
    rw [hcongr, h1', mul_comm]

private lemma integrable_cpow_mul_exp_neg_I_prod_lowerHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P) (hZ : ∀ ω, Z ω ∈ lowerHalfPlane)
    (hint : Integrable (fun ω ↦ (-(Z ω).im) ^ lam.re) P) :
    Integrable
      (fun p : ℝ × Ω ↦ (p.1 : ℂ) ^ (-lam - 1) * Complex.exp (-I * (p.1 : ℂ) * Z p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
  have hneg_mem : ∀ ω, -Z ω ∈ upperHalfPlane := fun ω ↦ by
    simpa [mem_upperHalfPlane_iff] using mem_lowerHalfPlane_iff.mp (hZ ω)
  have h1 := integrable_cpow_mul_exp_I_prod_upperHalfPlane hlam hZ_meas.neg hneg_mem
    (by simpa using hint)
  refine h1.congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only; simp only [Pi.neg_apply]; congr 2; ring

/-- Integrability of `Z^\lambda` for an `\mathbb{H}`-valued random variable `Z` with
`E[\mathrm{Im}(Z)^{\mathrm{Re}(\lambda)}] < \infty` and `\lambda \in U`. -/
theorem integrable_cpow_of_upperHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P) (hZ : ∀ ω, Z ω ∈ upperHalfPlane)
    (hint : Integrable (fun ω ↦ (Z ω).im ^ lam.re) P) :
    Integrable (fun ω ↦ Z ω ^ lam) P := by
  refine (hint.const_mul (negOrderPowerConst lam)).mono'
    ((measurable_cpow_const_local lam).comp_aemeasurable hZ_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have him : 0 < (Z ω).im := mem_upperHalfPlane_iff.mp (hZ ω)
  simpa [abs_of_pos him] using norm_cpow_le_im_rpow hlam him.ne'

/-- Left fractional derivative formula on `\mathbb{H}`: for `\lambda \in U` and an
`\mathbb{H}`-valued random variable `Z` with `E[\mathrm{Im}(Z)^{\mathrm{Re}(\lambda)}] < \infty`,
`\left.\frac{\partial^\lambda}{\partial t^\lambda} E[\exp(-i t Z)]\right|_{t=0} =
i^{-\lambda} E[Z^\lambda]`. -/
theorem leftFracDerivNeg_charFun_upperHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P) (hZ : ∀ ω, Z ω ∈ upperHalfPlane)
    (hint : Integrable (fun ω ↦ (Z ω).im ^ lam.re) P) :
    leftFracDerivNeg lam (fun t : ℝ ↦ ∫ ω, Complex.exp (-I * (t : ℂ) * Z ω) ∂P) =
      (I : ℂ) ^ (-lam) * ∫ ω, Z ω ^ lam ∂P := by
  have hswap := integral_integral_swap
    (f := fun (u : ℝ) (ω : Ω) ↦ (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * Z ω))
    (integrable_cpow_mul_exp_I_prod_upperHalfPlane hlam hZ_meas hZ hint)
  have houter :
      (∫ u : ℝ in Ioi (0 : ℝ),
        (u : ℂ) ^ (-lam - 1) * ∫ ω, Complex.exp (-I * ((-u : ℝ) : ℂ) * Z ω) ∂P) =
      ∫ u : ℝ in Ioi (0 : ℝ),
        ∫ ω, (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * Z ω) ∂P := by
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    push_cast; ring_nf
  have hGamma_ne : Complex.Gamma (-lam) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [mem_leftHalfPlane_iff.mp hlam]
  rw [leftFracDerivNeg_def, houter, hswap]
  have hinner :
      (∫ ω, (∫ u : ℝ in Ioi (0 : ℝ),
        (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * Z ω)) ∂P) =
      ∫ ω, Z ω ^ lam * (I : ℂ) ^ (-lam) * Complex.Gamma (-lam) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      integral_cpow_mul_exp_I_mul_upperHalfPlane hlam (hZ ω))
  rw [hinner, integral_mul_const, integral_mul_const]
  calc
    (Complex.Gamma (-lam))⁻¹ * ((∫ ω, Z ω ^ lam ∂P) * (I : ℂ) ^ (-lam) * Complex.Gamma (-lam))
        = ((Complex.Gamma (-lam))⁻¹ * Complex.Gamma (-lam)) *
            ((I : ℂ) ^ (-lam) * ∫ ω, Z ω ^ lam ∂P) := by ring
    _ = (I : ℂ) ^ (-lam) * ∫ ω, Z ω ^ lam ∂P := by rw [inv_mul_cancel₀ hGamma_ne, one_mul]

/-- Integrability of `Z^\lambda` for a `(-\mathbb{H})`-valued random variable `Z` with
`E[(-\mathrm{Im}(Z))^{\mathrm{Re}(\lambda)}] < \infty` and `\lambda \in U`. -/
theorem integrable_cpow_of_lowerHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P) (hZ : ∀ ω, Z ω ∈ lowerHalfPlane)
    (hint : Integrable (fun ω ↦ (-(Z ω).im) ^ lam.re) P) :
    Integrable (fun ω ↦ Z ω ^ lam) P := by
  refine (hint.const_mul (negOrderPowerConst lam)).mono'
    ((measurable_cpow_const_local lam).comp_aemeasurable hZ_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have him : (Z ω).im < 0 := mem_lowerHalfPlane_iff.mp (hZ ω)
  simpa [abs_of_neg him] using norm_cpow_le_im_rpow hlam him.ne

/-- Left fractional derivative formula on `-\mathbb{H}`: for `\lambda \in U` and a
`(-\mathbb{H})`-valued random variable `Z` with
`E[(-\mathrm{Im}(Z))^{\mathrm{Re}(\lambda)}] < \infty`,
`\left.\frac{\partial^\lambda}{\partial t^\lambda} E[\exp(i t Z)]\right|_{t=0} =
(-i)^{-\lambda} E[Z^\lambda]`. -/
theorem leftFracDerivNeg_charFun_lowerHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P) (hZ : ∀ ω, Z ω ∈ lowerHalfPlane)
    (hint : Integrable (fun ω ↦ (-(Z ω).im) ^ lam.re) P) :
    leftFracDerivNeg lam (fun t : ℝ ↦ ∫ ω, Complex.exp (I * (t : ℂ) * Z ω) ∂P) =
      (-I : ℂ) ^ (-lam) * ∫ ω, Z ω ^ lam ∂P := by
  have hswap := integral_integral_swap
    (f := fun (u : ℝ) (ω : Ω) ↦ (u : ℂ) ^ (-lam - 1) * Complex.exp (-I * (u : ℂ) * Z ω))
    (integrable_cpow_mul_exp_neg_I_prod_lowerHalfPlane hlam hZ_meas hZ hint)
  have houter :
      (∫ u : ℝ in Ioi (0 : ℝ),
        (u : ℂ) ^ (-lam - 1) * ∫ ω, Complex.exp (I * ((-u : ℝ) : ℂ) * Z ω) ∂P) =
      ∫ u : ℝ in Ioi (0 : ℝ),
        ∫ ω, (u : ℂ) ^ (-lam - 1) * Complex.exp (-I * (u : ℂ) * Z ω) ∂P := by
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    push_cast; ring_nf
  have hGamma_ne : Complex.Gamma (-lam) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [mem_leftHalfPlane_iff.mp hlam]
  rw [leftFracDerivNeg_def, houter, hswap]
  have hinner :
      (∫ ω, (∫ u : ℝ in Ioi (0 : ℝ),
        (u : ℂ) ^ (-lam - 1) * Complex.exp (-I * (u : ℂ) * Z ω)) ∂P) =
      ∫ ω, Z ω ^ lam * (-I : ℂ) ^ (-lam) * Complex.Gamma (-lam) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      integral_cpow_mul_exp_neg_I_mul_lowerHalfPlane hlam (hZ ω))
  rw [hinner, integral_mul_const, integral_mul_const]
  calc
    (Complex.Gamma (-lam))⁻¹ * ((∫ ω, Z ω ^ lam ∂P) * (-I : ℂ) ^ (-lam) * Complex.Gamma (-lam))
        = ((Complex.Gamma (-lam))⁻¹ * Complex.Gamma (-lam)) *
            ((-I : ℂ) ^ (-lam) * ∫ ω, Z ω ^ lam ∂P) := by ring
    _ = (-I : ℂ) ^ (-lam) * ∫ ω, Z ω ^ lam ∂P := by rw [inv_mul_cancel₀ hGamma_ne, one_mul]

/-! ### Fractional moments of shifted real random variables -/

/-- For a real-valued random variable `X`, `\alpha \in \mathbb{H}`, and `\lambda \in U`,
`(X + \alpha)^\lambda \in L^\infty(P)`. -/
theorem memLp_add_cpow_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {α : ℂ} (hα : α ∈ upperHalfPlane) :
    MemLp (fun ω ↦ ((X ω : ℂ) + α) ^ lam) ⊤ P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ((X ω : ℂ) + α) ^ lam) P :=
    ((measurable_cpow_const_local lam).comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable hX).add_const α)).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (negOrderPowerConst lam * α.im ^ lam.re)
    (Eventually.of_forall fun ω ↦ ?_)
  have him : ((X ω : ℂ) + α).im = α.im := by simp
  have hα_pos : 0 < α.im := mem_upperHalfPlane_iff.mp hα
  simpa [him, abs_of_pos hα_pos] using
    norm_cpow_le_im_rpow hlam (z := (X ω : ℂ) + α) (by rw [him]; exact hα_pos.ne')

/-- Characteristic-function integral formula for negative-order fractional moments of a shifted
real random variable `X + \alpha` (`\alpha \in \mathbb{H}`, `\lambda \in U`):
`E[(X + \alpha)^\lambda] = \frac{i^\lambda}{\Gamma(-\lambda)}
\int_0^\infty t^{-\lambda - 1} \varphi_X(t) \exp(i \alpha t)\,dt`. -/
theorem expect_add_cpow_eq_integral_charFun_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {lam : ℂ} (hlam : lam ∈ leftHalfPlane)
    {α : ℂ} (hα : α ∈ upperHalfPlane) :
    ∫ ω, ((X ω : ℂ) + α) ^ lam ∂P =
      (I : ℂ) ^ lam * (Complex.Gamma (-lam))⁻¹ *
        ∫ t : ℝ in Ioi (0 : ℝ),
          (t : ℂ) ^ (-lam - 1) * MeasureTheory.charFun (P.map X) t *
            Complex.exp (I * α * (t : ℂ)) := by
  let Z : Ω → ℂ := fun ω ↦ (X ω : ℂ) + α
  have hZ_meas : AEMeasurable Z P :=
    (Complex.measurable_ofReal.comp_aemeasurable hX).add_const α
  have hZ_mem : ∀ ω, Z ω ∈ upperHalfPlane := fun ω ↦ by
    simpa [Z, mem_upperHalfPlane_iff] using mem_upperHalfPlane_iff.mp hα
  have hZ_int : Integrable (fun ω ↦ (Z ω).im ^ lam.re) P := by
    have heq : (fun ω ↦ (Z ω).im ^ lam.re) = fun _ ↦ α.im ^ lam.re := by ext ω; simp [Z]
    rw [heq]; exact integrable_const _
  have h1 := leftFracDerivNeg_charFun_upperHalfPlane hlam hZ_meas hZ_mem hZ_int
  have h_I_cancel : (I : ℂ) ^ lam * (I : ℂ) ^ (-lam) = 1 := by
    rw [← Complex.cpow_add _ _ I_ne_zero, add_neg_cancel, Complex.cpow_zero]
  have h2 : ∫ ω, Z ω ^ lam ∂P =
      (I : ℂ) ^ lam *
        leftFracDerivNeg lam (fun t : ℝ ↦ ∫ ω, Complex.exp (-I * (t : ℂ) * Z ω) ∂P) := by
    rw [h1, ← mul_assoc, h_I_cancel, one_mul]
  rw [h2, leftFracDerivNeg_def, ← mul_assoc]
  congr 1
  refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  dsimp only
  have h_exp_split :
      (∫ ω, Complex.exp (-I * ((-t : ℝ) : ℂ) * Z ω) ∂P) =
        MeasureTheory.charFun (P.map X) t * Complex.exp (I * α * (t : ℂ)) := by
    have h_integrand :
        (fun ω ↦ Complex.exp (-I * ((-t : ℝ) : ℂ) * Z ω)) =
          fun ω ↦ Complex.exp (((X ω * t : ℝ) : ℂ) * I) * Complex.exp (I * α * (t : ℂ)) := by
      ext ω; rw [← Complex.exp_add]; congr 1; dsimp [Z]; push_cast; ring
    rw [h_integrand, integral_mul_const]
    congr 1
    rw [MeasureTheory.charFun_apply, MeasureTheory.integral_map hX (by fun_prop)]
    simp [mul_comm]
  rw [h_exp_split]; ring

/-! ### Fractional derivatives of complex power means on the upper half-plane -/

private lemma mul_sin_le_sin_mul {q θ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π) :
    q * Real.sin θ ≤ Real.sin (q * θ) := by
  let f : ℝ → ℝ := fun x ↦ Real.sin (q * x) - q * Real.sin x
  have hf_deriv : ∀ x ∈ Ioo (0 : ℝ) π, 0 ≤ deriv f x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.sin (q * y)) (Real.cos (q * x) * q) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (q * x)).comp x ((hasDerivAt_id x).const_mul q)
    have h2 : HasDerivAt (fun y : ℝ ↦ q * Real.sin y) (q * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul q
    have hdiff : HasDerivAt f (Real.cos (q * x) * q - q * Real.cos x) x := h1.sub h2
    rw [hdiff.deriv]
    have hcos : Real.cos x ≤ Real.cos (q * x) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hq0.le hx.1.le) hx.2.le
        (mul_le_of_le_one_left hx.1.le hq1)
    nlinarith
  have hmono : MonotoneOn f (Icc 0 π) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 π) (by fun_prop)
      (fun x _ ↦ (by fun_prop : Differentiable ℝ f).differentiableAt.differentiableWithinAt)
      (by simpa [interior_Icc] using hf_deriv)
  have hle := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0, hθpi⟩ hθ0
  dsimp [f] at hle
  simp only [mul_zero, Real.sin_zero, sub_self, sub_nonneg] at hle
  exact hle

private lemma neg_cpow_im_rpow_le {z : ℂ} (hz : z ∈ upperHalfPlane)
    {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) :
    (-(z ^ (p : ℂ)).im) ^ (1 / p) ≤
      (-p) ^ (1 / p) * (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_upperHalfPlane hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨harg0, hargpi⟩ := arg_pos_and_lt_pi_of_mem_upperHalfPlane hz
  have hq0 : 0 < -p := neg_pos.mpr hp0
  have hq1 : -p ≤ 1 := by linarith
  have h_im_cpow : -(z ^ (p : ℂ)).im = ‖z‖ ^ p * Real.sin (-p * z.arg) := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_im]
    have hre : (Complex.log z * (p : ℂ)).re = Real.log ‖z‖ * p := by
      simp [Complex.mul_re, Complex.log_re]
    have him : (Complex.log z * (p : ℂ)).im = z.arg * p := by
      simp [Complex.mul_im, Complex.log_im]
    have hsin_eq : Real.sin (z.arg * p) = -Real.sin (-p * z.arg) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hre, him, hsin_eq, Real.rpow_def_of_pos hnorm_pos]
    ring
  have hsin_pos : 0 < Real.sin (-p * z.arg) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hq0 harg0) (by nlinarith)
  have hlhs_eq : (-(z ^ (p : ℂ)).im) ^ (1 / p) = ‖z‖ * (Real.sin (-p * z.arg)) ^ (1 / p) := by
    rw [h_im_cpow, Real.mul_rpow (Real.rpow_nonneg hnorm_pos.le _) hsin_pos.le,
      ← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hp0.ne, Real.rpow_one]
  have hrhs_eq :
      (-p) ^ (1 / p) * (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) =
        ‖z‖ * ((-p) * Real.sin z.arg) ^ (1 / p) := by
    have hsin0 := Real.sin_pos_of_pos_of_lt_pi harg0 hargpi
    rw [← Complex.norm_mul_sin_arg z, Real.mul_rpow hnorm_pos.le hsin0.le,
      Real.mul_rpow hq0.le hsin0.le]
    calc
      (-p) ^ (1 / p) * (‖z‖ ^ (1 / p) * Real.sin z.arg ^ (1 / p) * ‖z‖ ^ (1 - 1 / p))
          = (‖z‖ ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) * ((-p) ^ (1 / p) * Real.sin z.arg ^ (1 / p)) := by
            ring
      _ = ‖z‖ * ((-p) ^ (1 / p) * Real.sin z.arg ^ (1 / p)) := by
            rw [← Real.rpow_add hnorm_pos, add_sub_cancel, Real.rpow_one]
  rw [hlhs_eq, hrhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ hnorm_pos.le
  exact Real.rpow_le_rpow_of_nonpos
    (mul_pos hq0 (Real.sin_pos_of_pos_of_lt_pi harg0 hargpi))
    (mul_sin_le_sin_mul hq0 hq1 harg0.le hargpi.le) (one_div_nonpos.mpr hp0.le)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma neg_powerMean_im_rpow_le
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0)
    {z : Fin n → ℂ} (hz : ∀ j, z j ∈ upperHalfPlane) :
    (-(((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)).im) ^ (1 / p) ≤
      (-p) ^ (1 / p) *
        ∏ j : Fin n, ((z j).im ^ (1 / p) * ‖z j‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1p_neg : 1 / p < 0 := one_div_neg.mpr hp0
  have h1n_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have ha_pos : ∀ j : Fin n, 0 < -(z j ^ (p : ℂ)).im := fun j ↦
    neg_pos.mpr (mem_lowerHalfPlane_iff.mp
      (cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane (hz j) hp1 hp0))
  have hw_sum : ∑ j : Fin n, (1 / (n : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hamgm :
      ∏ j : Fin n, (-(z j ^ (p : ℂ)).im) ^ (1 / (n : ℝ)) ≤
        -(((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)).im := by
    have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n ↦ (1 / (n : ℝ))) (fun j ↦ -(z j ^ (p : ℂ)).im)
      (fun _ _ ↦ h1n_pos.le) hw_sum (fun j _ ↦ (ha_pos j).le)
    have h2 :
        ∑ j : Fin n, (1 / (n : ℝ)) * (-(z j ^ (p : ℂ)).im) =
          -(((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)).im := by
      simp [Complex.mul_im, Finset.mul_sum]
    rwa [h2] at h1
  have hprod_pos : 0 < ∏ j : Fin n, (-(z j ^ (p : ℂ)).im) ^ (1 / (n : ℝ)) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (ha_pos j) _
  calc
    (-(((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)).im) ^ (1 / p)
        ≤ (∏ j : Fin n, (-(z j ^ (p : ℂ)).im) ^ (1 / (n : ℝ))) ^ (1 / p) :=
          Real.rpow_le_rpow_of_nonpos hprod_pos hamgm h1p_neg.le
    _ = ∏ j : Fin n, ((-(z j ^ (p : ℂ)).im) ^ (1 / (n : ℝ))) ^ (1 / p) :=
          finset_prod_rpow_nonneg _ (fun j _ ↦ Real.rpow_nonneg (ha_pos j).le _) _
    _ = ∏ j : Fin n, ((-(z j ^ (p : ℂ)).im) ^ (1 / p)) ^ (1 / (n : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Real.rpow_mul (ha_pos j).le, ← Real.rpow_mul (ha_pos j).le, mul_comm]
    _ ≤ ∏ j : Fin n,
          ((-p) ^ (1 / p) * ((z j).im ^ (1 / p) * ‖z j‖ ^ (1 - 1 / p))) ^ (1 / (n : ℝ)) := by
          refine finset_prod_le_prod_nonneg _
            (fun j _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (ha_pos j).le _) _) fun j _ ↦ ?_
          exact Real.rpow_le_rpow (Real.rpow_nonneg (ha_pos j).le _)
            (neg_cpow_im_rpow_le (hz j) hp1 hp0) h1n_pos.le
    _ = (-p) ^ (1 / p) *
          ∏ j : Fin n, ((z j).im ^ (1 / p) * ‖z j‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) := by
          have h_split :
              (∏ j : Fin n,
                ((-p) ^ (1 / p) * ((z j).im ^ (1 / p) * ‖z j‖ ^ (1 - 1 / p))) ^ (1 / (n : ℝ))) =
              ∏ j : Fin n,
                ((-p) ^ (1 / p)) ^ (1 / (n : ℝ)) *
                  ((z j).im ^ (1 / p) * ‖z j‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hzim : 0 < (z j).im := mem_upperHalfPlane_iff.mp (hz j)
            exact Real.mul_rpow (Real.rpow_nonneg (neg_pos.mpr hp0).le _) (by positivity)
          rw [h_split, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul
              (Real.rpow_nonneg (neg_pos.mpr hp0).le _), one_div_mul_cancel hn_pos.ne',
            Real.rpow_one]

private lemma integrable_prod_comp_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℂ} (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_meas : ∀ j, AEMeasurable (Z j) P)
    {g : ℂ → ℝ} (hg_meas : Measurable g)
    (hg_int : ∀ j, Integrable (fun ω ↦ g (Z j ω)) P) :
    Integrable (fun ω ↦ ∏ j : Fin n, g (Z j ω)) P := by
  let Z' : Fin n → Ω → ℂ := fun j ↦ (hZ_meas j).mk (Z j)
  have hZ'_meas : ∀ j, Measurable (Z' j) := fun j ↦ (hZ_meas j).measurable_mk
  have hZ'_ae : ∀ j, Z j =ᵐ[P] Z' j := fun j ↦ (hZ_meas j).ae_eq_mk
  have hZ'_indep : ProbabilityTheory.iIndepFun Z' P := hZ_indep.congr hZ'_ae
  let Y' : Fin n → Ω → ℝ := fun j ω ↦ g (Z' j ω)
  have hY'_meas : ∀ j, Measurable (Y' j) := fun j ↦ hg_meas.comp (hZ'_meas j)
  have hY'_indep : ProbabilityTheory.iIndepFun Y' P :=
    hZ'_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hY'_int : ∀ j, Integrable (Y' j) P := fun j ↦
    (hg_int j).congr ((hZ'_ae j).fun_comp g)
  have hprod' : Integrable (fun ω ↦ ∏ j : Fin n, Y' j ω) P := by
    refine ⟨(Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
      (hY'_meas j).aestronglyMeasurable), ?_⟩
    have h_enorm :
        (∫⁻ ω, ‖∏ j : Fin n, Y' j ω‖ₑ ∂P) = ∏ j : Fin n, ∫⁻ ω, ‖Y' j ω‖ₑ ∂P := by
      have h_eq : (fun ω ↦ ‖∏ j : Fin n, Y' j ω‖ₑ) = fun ω ↦ ∏ j : Fin n, ‖Y' j ω‖ₑ := by
        ext ω
        simp only [Real.eNorm_eq_ofReal_abs, Finset.abs_prod]
        exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦ abs_nonneg _
      rw [h_eq]
      exact ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
        (fun j ω ↦ ‖Y' j ω‖ₑ)
        (hY'_indep.comp (fun _ x ↦ ‖x‖ₑ) (fun _ ↦ measurable_eNorm))
        (fun j ↦ (hY'_meas j).eNorm)
    rw [HasFiniteIntegral, h_enorm]
    exact ENNReal.prod_lt_top fun j _ ↦ (hY'_int j).2
  refine hprod'.congr ?_
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, Z' j ω = Z j ω :=
    ae_all_iff.mpr fun j ↦ (hZ'_ae j).symm
  filter_upwards [hall] with ω hω
  dsimp [Y']
  refine Finset.prod_congr rfl fun j _ ↦ by rw [hω j]

/-- Fractional derivative representation for the expected complex power mean on the upper
half-plane: for `-1 \le p < 0`, `n \ge 2`, and i.i.d. `\mathbb{H}`-valued random variables
`Z_1, \dots, Z_n` with `E[(\mathrm{Im}(Z_1)^{1/p} |Z_1|^{1 - 1/p})^{1/n}] < \infty`,
`\left.\frac{\partial^{1/p}}{\partial t^{1/p}}
E[\exp(i \frac{t}{n} Z_1^p)]^n\right|_{t=0} =
(-i)^{-1/p} E[(\frac{1}{n}\sum_{j=1}^n Z_j^p)^{1/p}]`. -/
theorem leftFracDerivNeg_powerMean_upperHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0)
    {Z : Fin n → Ω → ℂ} (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (Z j) (Z ⟨0, by omega⟩) P P)
    (hZ_mem : ∀ j ω, Z j ω ∈ upperHalfPlane)
    (hZ_int : Integrable (fun ω ↦
      ((Z ⟨0, by omega⟩ ω).im ^ (1 / p) * ‖Z ⟨0, by omega⟩ ω‖ ^ (1 - 1 / p)) ^
        (1 / (n : ℝ))) P) :
    leftFracDerivNeg ((1 / p : ℝ) : ℂ)
      (fun t : ℝ ↦
        (∫ ω, Complex.exp
          (I * ((t / (n : ℝ) : ℝ) : ℂ) * Z ⟨0, by omega⟩ ω ^ (p : ℂ)) ∂P) ^ n) =
      (-I : ℂ) ^ (-(1 / (p : ℂ))) *
        ∫ ω, complexPowerMean p (fun j ↦ Z j ω) ∂P := by
  have hn_pos : 0 < n := by omega
  have hlam : ((1 / p : ℝ) : ℂ) ∈ leftHalfPlane := by
    simpa [mem_leftHalfPlane_iff] using one_div_neg.mpr hp0
  let W : Ω → ℂ := fun ω ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Z j ω ^ (p : ℂ)
  have hW_meas : AEMeasurable W P := by
    have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin n, Z j ω ^ (p : ℂ)) P := by
      convert Finset.aemeasurable_sum Finset.univ fun j _ ↦
        (measurable_cpow_const_local (p : ℂ)).comp_aemeasurable (hZ_ident j).aemeasurable_fst
      simp [Finset.sum_apply]
    exact hsum.const_mul _
  have hW_mem : ∀ ω, W ω ∈ lowerHalfPlane := fun ω ↦
    complexPowerMean_mem_lowerHalfPlane hn_pos hp1 hp0 fun j ↦ hZ_mem j ω
  let g : ℂ → ℝ := fun z ↦ (z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ))
  have hg_meas : Measurable g := by fun_prop
  have hprod_int : Integrable (fun ω ↦ ∏ j : Fin n, g (Z j ω)) P :=
    integrable_prod_comp_of_iIndepFun hZ_indep (fun j ↦ (hZ_ident j).aemeasurable_fst) hg_meas
      (fun j ↦ ((hZ_ident j).comp hg_meas).symm.integrable_snd hZ_int)
  have hW_int : Integrable (fun ω ↦ (-(W ω).im) ^ ((1 / p : ℝ) : ℂ).re) P := by
    simp only [Complex.ofReal_re]
    refine (hprod_int.const_mul ((-p) ^ (1 / p))).mono'
      ((Complex.measurable_im.comp_aemeasurable hW_meas).neg.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hw_neg : (W ω).im < 0 := mem_lowerHalfPlane_iff.mp (hW_mem ω)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hw_neg).le _)]
    exact neg_powerMean_im_rpow_le hn_pos hp1 hp0 fun j ↦ hZ_mem j ω
  have h_char_eq :
      (fun t : ℝ ↦
        (∫ ω, Complex.exp
          (I * ((t / (n : ℝ) : ℝ) : ℂ) * Z ⟨0, by omega⟩ ω ^ (p : ℂ)) ∂P) ^ n) =
      fun t : ℝ ↦ ∫ ω, Complex.exp (I * (t : ℂ) * W ω) ∂P := by
    ext t
    let f : ℂ → ℂ := fun z ↦ Complex.exp (I * ((t / (n : ℝ) : ℝ) : ℂ) * z ^ (p : ℂ))
    have hf_meas : Measurable f :=
      Complex.measurable_exp.comp
        ((measurable_cpow_const_local (p : ℂ)).const_mul (I * ((t / (n : ℝ) : ℝ) : ℂ)))
    have h_exp_prod :
        (fun ω ↦ Complex.exp (I * (t : ℂ) * W ω)) = fun ω ↦ ∏ j : Fin n, f (Z j ω) := by
      ext ω
      dsimp [W, f]
      rw [← Complex.exp_sum]
      congr 1
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [h_exp_prod, hZ_indep.integral_fun_prod_comp (fun j ↦ (hZ_ident j).aemeasurable_fst)
      (fun _ ↦ hf_meas.aestronglyMeasurable)]
    have h_ident_int : ∀ j : Fin n,
        ∫ ω, f (Z j ω) ∂P = ∫ ω, f (Z ⟨0, by omega⟩ ω) ∂P := fun j ↦
      ((hZ_ident j).comp hf_meas).integral_eq
    simp_rw [h_ident_int]
    simp [f]
  have h_mean_eq :
      (∫ ω, W ω ^ ((1 / p : ℝ) : ℂ) ∂P) = ∫ ω, complexPowerMean p (fun j ↦ Z j ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ (complexPowerMean_of_ne_zero hp0.ne _).symm)
  have hcast : -((1 / p : ℝ) : ℂ) = -(1 / (p : ℂ)) := by push_cast; rfl
  rw [h_char_eq, leftFracDerivNeg_charFun_lowerHalfPlane hlam hW_meas hW_mem hW_int,
    h_mean_eq, hcast]

/-! ### Continuity of the expected complex power mean with respect to `p` -/

private lemma im_rpow_mul_norm_rpow_mono {z : ℂ} (hz : z ∈ upperHalfPlane)
    {p b : ℝ} (hpb : p ≤ b) (hb0 : b < 0) :
    z.im ^ (1 / p) * ‖z‖ ^ (1 - 1 / p) ≤ z.im ^ (1 / b) * ‖z‖ ^ (1 - 1 / b) := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_upperHalfPlane hz
  have him_pos : 0 < z.im := mem_upperHalfPlane_iff.mp hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have him_le : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
  have hp0 : p < 0 := lt_of_le_of_lt hpb hb0
  have hinv_le : 1 / b ≤ 1 / p := by
    have hpos_b : 0 < -b := neg_pos.mpr hb0
    have hpos_p : 0 < -p := neg_pos.mpr hp0
    have h1 : 1 / (-p) ≤ 1 / (-b) := by
      rw [div_le_div_iff₀ hpos_p hpos_b]
      nlinarith
    linarith [show 1 / b = -(1 / (-b)) by ring, show 1 / p = -(1 / (-p)) by ring]
  have h_rewrite : ∀ q : ℝ, z.im ^ q * ‖z‖ ^ (1 - q) = ‖z‖ * (z.im / ‖z‖) ^ q := by
    intro q
    rw [Real.div_rpow him_pos.le hnorm_pos.le, Real.rpow_sub hnorm_pos, Real.rpow_one]
    ring
  rw [h_rewrite (1 / p), h_rewrite (1 / b)]
  refine mul_le_mul_of_nonneg_left ?_ hnorm_pos.le
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos him_pos hnorm_pos)
    ((div_le_one hnorm_pos).mpr him_le) hinv_le

private lemma continuousAt_complexPowerMean_of_mem_upperHalfPlane
    {n : ℕ} (hn : 0 < n) {p₀ : ℝ} (hp₀1 : -1 < p₀) (hp₀0 : p₀ < 0)
    {z : Fin n → ℂ} (hz : ∀ j, z j ∈ upperHalfPlane) :
    ContinuousAt (fun p : ℝ ↦ complexPowerMean p z) p₀ := by
  have hev : (fun p : ℝ ↦ complexPowerMean p z) =ᶠ[𝓝 p₀]
      fun p : ℝ ↦ (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) := by
    filter_upwards [Iio_mem_nhds hp₀0] with p (hp : p < 0)
    exact complexPowerMean_of_ne_zero hp.ne z
  refine ContinuousAt.congr ?_ hev.symm
  have hterm : ∀ j : Fin n, ContinuousAt (fun p : ℝ ↦ z j ^ (p : ℂ)) p₀ := fun j ↦
    (Continuous.const_cpow continuous_ofReal
      (Or.inl (ne_zero_of_mem_upperHalfPlane (hz j)))).continuousAt
  have hsum : ContinuousAt (fun p : ℝ ↦ ∑ j : Fin n, z j ^ (p : ℂ)) p₀ := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
  have hsum_cont : ContinuousAt
      (fun p : ℝ ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)) p₀ :=
    continuousAt_const.mul hsum
  have hslit :
      (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p₀ : ℂ)) ∈ slitPlane := by
    have hlow := mem_lowerHalfPlane_iff.mp
      (complexPowerMean_mem_lowerHalfPlane hn hp₀1.le hp₀0 hz)
    exact Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_lt hlow))
  have hinv_cont : ContinuousAt (fun p : ℝ ↦ ((1 / p : ℝ) : ℂ)) p₀ :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div continuousAt_id hp₀0.ne)
  exact ContinuousAt.cpow hsum_cont hinv_cont hslit

/-- Continuity of the expected complex power mean
`p \mapsto E[(\frac{1}{n}\sum_{j=1}^n Z_j^p)^{1/p}]` at `p_0 \in (-1, 0)` under uniform
`(1/n + \varepsilon_0)`-integrability in a neighborhood of `p_0`. -/
theorem continuousAt_expect_complexPowerMean_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {p₀ : ℝ} (hp₀1 : -1 < p₀) (hp₀0 : p₀ < 0)
    {Z : Fin n → Ω → ℂ} (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (Z j) (Z ⟨0, by omega⟩) P P)
    (hZ_mem : ∀ j ω, Z j ω ∈ upperHalfPlane)
    (hZ_unif : ∃ ε₀ > 0, ∃ C : ℝ, ∀ p ∈ Ioo (p₀ - ε₀) (p₀ + ε₀),
      Integrable (fun ω ↦
        ((Z ⟨0, by omega⟩ ω).im ^ (1 / p) * ‖Z ⟨0, by omega⟩ ω‖ ^ (1 - 1 / p)) ^
          (1 / (n : ℝ) + ε₀)) P ∧
      ∫ ω,
        ((Z ⟨0, by omega⟩ ω).im ^ (1 / p) * ‖Z ⟨0, by omega⟩ ω‖ ^ (1 - 1 / p)) ^
          (1 / (n : ℝ) + ε₀) ∂P ≤ C) :
    ContinuousAt (fun p : ℝ ↦ ∫ ω, complexPowerMean p (fun j ↦ Z j ω) ∂P) p₀ := by
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  obtain ⟨ε₀, hε₀, _, hC⟩ := hZ_unif
  let δ : ℝ := min (ε₀ / 2) (min ((p₀ + 1) / 2) (-p₀ / 2))
  have hδ_pos : 0 < δ := by
    have : 0 < (p₀ + 1) / 2 := by linarith
    have : 0 < -p₀ / 2 := by linarith
    dsimp [δ]; positivity
  let a : ℝ := p₀ - δ
  let b : ℝ := p₀ + δ
  have ha_gt : -1 < a := by
    have : δ ≤ (p₀ + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [a]; linarith
  have hb_lt : b < 0 := by
    have : δ ≤ -p₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [b]; linarith
  have hb_mem : b ∈ Ioo (p₀ - ε₀) (p₀ + ε₀) := by
    have : δ ≤ ε₀ / 2 := min_le_left _ _
    dsimp [b]; constructor <;> linarith
  obtain ⟨hb_int, _⟩ := hC b hb_mem
  have h_coeff_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc a b, (-p) ^ (1 / p) ≤ M := by
    have hcont : ContinuousOn (fun p : ℝ ↦ (-p) ^ (1 / p)) (Icc a b) := by
      intro p hp
      have hp_neg : p < 0 := lt_of_le_of_lt hp.2 hb_lt
      exact (ContinuousAt.rpow continuousAt_id.neg
        (continuousAt_const.div continuousAt_id hp_neg.ne)
        (Or.inl (neg_pos.mpr hp_neg).ne')).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max M 0, le_max_right _ _, fun p hp ↦ (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M, hM_nonneg, hM_bound⟩ := h_coeff_bdd
  let g_b : ℂ → ℝ := fun z ↦
    1 + (z.im ^ (1 / b) * ‖z‖ ^ (1 - 1 / b)) ^ (1 / (n : ℝ) + ε₀)
  have hgb_meas : Measurable g_b := by fun_prop
  have hbound_int : Integrable (fun ω ↦ M * ∏ j : Fin n, g_b (Z j ω)) P :=
    (integrable_prod_comp_of_iIndepFun hZ_indep (fun j ↦ (hZ_ident j).aemeasurable_fst) hgb_meas
      (fun j ↦ ((hZ_ident j).comp hgb_meas).symm.integrable_snd
        ((integrable_const (1 : ℝ)).add hb_int))).const_mul M
  refine continuousAt_of_dominated ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhds (show a < p₀ by dsimp [a]; linarith)
      (show p₀ < b by dsimp [b]; linarith)] with p ⟨_, hp_lt⟩
    have hp0 : p < 0 := lt_trans hp_lt hb_lt
    have h_meas_p : Measurable (fun z : Fin n → ℂ ↦ complexPowerMean p z) := by
      have heq : (fun z : Fin n → ℂ ↦ complexPowerMean p z) =
          fun z : Fin n → ℂ ↦
            (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) := by
        ext z; exact complexPowerMean_of_ne_zero hp0.ne z
      rw [heq]
      exact (measurable_cpow_const_local _).comp
        ((Finset.measurable_fun_sum Finset.univ fun j _ ↦
          (measurable_cpow_const_local (p : ℂ)).comp (measurable_pi_apply j)).const_mul _)
    exact (h_meas_p.comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (hZ_ident j).aemeasurable_fst)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show a < p₀ by dsimp [a]; linarith)
      (show p₀ < b by dsimp [b]; linarith)] with p hp
    refine Eventually.of_forall fun ω ↦ ?_
    have hp1 : -1 ≤ p := le_of_lt (lt_of_lt_of_le ha_gt hp.1)
    have hp0 : p < 0 := lt_of_le_of_lt hp.2 hb_lt
    let w : ℂ := ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Z j ω ^ (p : ℂ)
    have hw_neg : w.im < 0 := mem_lowerHalfPlane_iff.mp
      (complexPowerMean_mem_lowerHalfPlane hn_pos hp1 hp0 fun j ↦ hZ_mem j ω)
    have hw_im_le : -w.im ≤ ‖w‖ := (neg_le_abs w.im).trans (Complex.abs_im_le_norm w)
    rw [complexPowerMean_of_ne_zero hp0.ne, norm_cpow_ofReal (one_div_ne_zero hp0.ne)]
    calc
      ‖w‖ ^ (1 / p) ≤ (-w.im) ^ (1 / p) :=
        Real.rpow_le_rpow_of_nonpos (neg_pos.mpr hw_neg) hw_im_le (one_div_nonpos.mpr hp0.le)
      _ ≤ (-p) ^ (1 / p) *
            ∏ j : Fin n, ((Z j ω).im ^ (1 / p) * ‖Z j ω‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) :=
        neg_powerMean_im_rpow_le hn_pos hp1 hp0 fun j ↦ hZ_mem j ω
      _ ≤ M * ∏ j : Fin n, g_b (Z j ω) := by
        have hzim_nonneg : ∀ j : Fin n,
            0 ≤ ((Z j ω).im ^ (1 / p) * ‖Z j ω‖ ^ (1 - 1 / p)) ^ (1 / (n : ℝ)) := fun j ↦ by
          have hzim : 0 < (Z j ω).im := mem_upperHalfPlane_iff.mp (hZ_mem j ω)
          positivity
        refine mul_le_mul (hM_bound p hp) ?_ (Finset.prod_nonneg fun j _ ↦ hzim_nonneg j) hM_nonneg
        refine finset_prod_le_prod_nonneg _ (fun j _ ↦ hzim_nonneg j) fun j _ ↦ ?_
        have hzim : 0 < (Z j ω).im := mem_upperHalfPlane_iff.mp (hZ_mem j ω)
        have hmono := im_rpow_mul_norm_rpow_mono (hZ_mem j ω) hp.2 hb_lt
        let x : ℝ := (Z j ω).im ^ (1 / b) * ‖Z j ω‖ ^ (1 - 1 / b)
        have hx_nonneg : 0 ≤ x := by positivity
        have hpow_le : x ^ (1 / (n : ℝ)) ≤ 1 + x ^ (1 / (n : ℝ) + ε₀) := by
          rcases le_or_gt x 1 with hx1 | hx1
          · calc
              x ^ (1 / (n : ℝ)) ≤ (1 : ℝ) ^ (1 / (n : ℝ)) :=
                Real.rpow_le_rpow hx_nonneg hx1 (by positivity)
              _ = 1 := Real.one_rpow _
              _ ≤ 1 + x ^ (1 / (n : ℝ) + ε₀) := le_add_of_nonneg_right (by positivity)
          · calc
              x ^ (1 / (n : ℝ)) ≤ x ^ (1 / (n : ℝ) + ε₀) :=
                Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
              _ ≤ 1 + x ^ (1 / (n : ℝ) + ε₀) := le_add_of_nonneg_left zero_le_one
        exact (Real.rpow_le_rpow (by positivity) hmono (by positivity)).trans hpow_le
  · exact Eventually.of_forall fun ω ↦
      continuousAt_complexPowerMean_of_mem_upperHalfPlane hn_pos hp₀1 hp₀0 fun j ↦ hZ_mem j ω

/-! ### Specialization to shifted real-valued random variables -/

private lemma memLp_ofReal_add_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {q : ℝ} (hX : MemLp X (ENNReal.ofReal q) P) (α : ℂ) :
    MemLp (fun ω ↦ (X ω : ℂ) + α) (ENNReal.ofReal q) P := by
  have hX_complex : MemLp (fun ω ↦ (X ω : ℂ)) (ENNReal.ofReal q) P :=
    hX.mono
      (Complex.measurable_ofReal.comp_aemeasurable
        hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simp)
  exact hX_complex.add (memLp_const α)

/-- Fractional derivative representation for the expected complex power mean of shifted i.i.d.
real-valued random variables `X_j + \alpha` (`\alpha \in \mathbb{H}`, `-1 \le p < 0`,
`X_1 \in L^{(p-1)/(np)}`). Note: the source preprint (`\label{cor:neg-gen-real}`) has a sign typo
`(-i)^{1/p}` in the prefactor; the true factor from `\label{thm:QAM-nega-upper}` is
`(-i)^{-1/p}`. -/
theorem leftFracDerivNeg_powerMean_real_shift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0)
    {α : ℂ} (hα : α ∈ upperHalfPlane)
    {X : Fin n → Ω → ℝ} (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (X j) (X ⟨0, by omega⟩) P P)
    (hX_memLp : MemLp (X ⟨0, by omega⟩) (ENNReal.ofReal ((p - 1) / ((n : ℝ) * p))) P) :
    leftFracDerivNeg ((1 / p : ℝ) : ℂ)
      (fun t : ℝ ↦
        (∫ ω, Complex.exp
          (I * ((t / (n : ℝ) : ℝ) : ℂ) * ((X ⟨0, by omega⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P) ^ n) =
      (-I : ℂ) ^ (-(1 / (p : ℂ))) *
        ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P := by
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hshift_meas : Measurable (fun x : ℝ ↦ (x : ℂ) + α) :=
    Complex.measurable_ofReal.add_const α
  let Z : Fin n → Ω → ℂ := fun j ω ↦ (X j ω : ℂ) + α
  have hZ_indep : ProbabilityTheory.iIndepFun Z P :=
    hX_indep.comp (fun _ (x : ℝ) ↦ (x : ℂ) + α) (fun _ ↦ hshift_meas)
  have hZ_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (Z j) (Z ⟨0, by omega⟩) P P :=
    fun j ↦ (hX_ident j).comp hshift_meas
  have hZ_mem : ∀ j ω, Z j ω ∈ upperHalfPlane := fun j ω ↦ by
    simpa [Z, mem_upperHalfPlane_iff] using mem_upperHalfPlane_iff.mp hα
  have hq_pos : 0 < (p - 1) / ((n : ℝ) * p) :=
    div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hn_rpos hp0)
  have hZ0_memLp : MemLp (Z ⟨0, by omega⟩) (ENNReal.ofReal ((p - 1) / ((n : ℝ) * p))) P :=
    memLp_ofReal_add_const hX_memLp α
  have hnorm_int :
      Integrable (fun ω ↦ ‖Z ⟨0, by omega⟩ ω‖ ^ ((p - 1) / ((n : ℝ) * p))) P := by
    have h1 := hZ0_memLp.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq_pos.le] using h1
  have hZ_int : Integrable (fun ω ↦
      ((Z ⟨0, by omega⟩ ω).im ^ (1 / p) * ‖Z ⟨0, by omega⟩ ω‖ ^ (1 - 1 / p)) ^
        (1 / (n : ℝ))) P := by
    have h_eq :
        (fun ω ↦ ((Z ⟨0, by omega⟩ ω).im ^ (1 / p) * ‖Z ⟨0, by omega⟩ ω‖ ^ (1 - 1 / p)) ^
          (1 / (n : ℝ))) =
        fun ω ↦ (α.im ^ (1 / p)) ^ (1 / (n : ℝ)) *
          ‖Z ⟨0, by omega⟩ ω‖ ^ ((p - 1) / ((n : ℝ) * p)) := by
      ext ω
      have him : (Z ⟨0, by omega⟩ ω).im = α.im := by simp [Z]
      have hα_pos : 0 < α.im := mem_upperHalfPlane_iff.mp hα
      have hexp : (1 - 1 / p) * (1 / (n : ℝ)) = (p - 1) / ((n : ℝ) * p) := by
        field_simp [hp0.ne, hn_rpos.ne']
      rw [him, Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), hexp]
    rw [h_eq]
    exact hnorm_int.const_mul _
  exact leftFracDerivNeg_powerMean_upperHalfPlane hn hp1 hp0 hZ_indep hZ_ident hZ_mem hZ_int

/-- Continuity of the expected complex power mean `p \mapsto E[(\frac{1}{n}\sum_{j=1}^n
(X_j + \alpha)^p)^{1/p}]` on `(-1, -1/(nr - 1))` when `r > 2/n`, `\alpha \in \mathbb{H}`, and
`X_1, \dots, X_n` are i.i.d. real-valued random variables in `L^r`. -/
theorem continuousOn_expect_complexPowerMean_real_shift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 2 / (n : ℝ) < r)
    {α : ℂ} (hα : α ∈ upperHalfPlane)
    {X : Fin n → Ω → ℝ} (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (X j) (X ⟨0, by omega⟩) P P)
    (hX_memLp : MemLp (X ⟨0, by omega⟩) (ENNReal.ofReal r) P) :
    ContinuousOn (fun p : ℝ ↦ ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P)
      (Ioo (-1 : ℝ) (-1 / ((n : ℝ) * r - 1))) := by
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hr_pos : 0 < r := lt_trans (div_pos two_pos hn_rpos) hr
  have hnr_gt2 : 2 < (n : ℝ) * r := by linarith [(div_lt_iff₀ hn_rpos).mp hr]
  have hnr_sub_pos : 0 < (n : ℝ) * r - 1 := by linarith
  have hshift_meas : Measurable (fun x : ℝ ↦ (x : ℂ) + α) :=
    Complex.measurable_ofReal.add_const α
  let Z : Fin n → Ω → ℂ := fun j ω ↦ (X j ω : ℂ) + α
  have hZ_indep : ProbabilityTheory.iIndepFun Z P :=
    hX_indep.comp (fun _ (x : ℝ) ↦ (x : ℂ) + α) (fun _ ↦ hshift_meas)
  have hZ_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (Z j) (Z ⟨0, by omega⟩) P P :=
    fun j ↦ (hX_ident j).comp hshift_meas
  have hZ_mem : ∀ j ω, Z j ω ∈ upperHalfPlane := fun j ω ↦ by
    simpa [Z, mem_upperHalfPlane_iff] using mem_upperHalfPlane_iff.mp hα
  have hZ0_memLp : MemLp (Z ⟨0, by omega⟩) (ENNReal.ofReal r) P :=
    memLp_ofReal_add_const hX_memLp α
  have hZ0_r_int : Integrable (fun ω ↦ ‖Z ⟨0, by omega⟩ ω‖ ^ r) P := by
    have h1 := hZ0_memLp.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hr_pos.le] using h1
  intro p₀ hp₀
  have hp₀_neg : p₀ < 0 := lt_trans hp₀.2 (div_neg_of_neg_of_pos (by norm_num) hnr_sub_pos)
  have h_strict : (1 - 1 / p₀) * (1 / (n : ℝ)) < r := by
    have h1 : p₀ * ((n : ℝ) * r - 1) < -1 := by
      have := (lt_div_iff₀ hnr_sub_pos).mp hp₀.2
      linarith
    rw [mul_one_div, div_lt_iff₀ hn_rpos]
    have h2 : p₀ * (1 - 1 / p₀) = p₀ - 1 := by field_simp [hp₀_neg.ne]
    nlinarith
  have h_cont_exp : ContinuousAt
      (fun q : ℝ × ℝ ↦ (1 - 1 / q.1) * (1 / (n : ℝ) + q.2)) (p₀, 0) :=
    (continuousAt_const.sub (continuousAt_const.div continuousAt_fst hp₀_neg.ne)).mul
      (continuousAt_const.add continuousAt_snd)
  have h_ev_le : ∀ᶠ q : ℝ × ℝ in 𝓝 (p₀, 0),
      (1 - 1 / q.1) * (1 / (n : ℝ) + q.2) < r :=
    h_cont_exp.eventually (gt_mem_nhds (by simpa using h_strict))
  rw [Metric.eventually_nhds_iff] at h_ev_le
  obtain ⟨δ₁, hδ₁, h_ball⟩ := h_ev_le
  let ε₀ : ℝ := min (δ₁ / 2) (min ((p₀ + 1) / 2) (-p₀ / 2))
  have hε₀_pos : 0 < ε₀ := by
    have : 0 < (p₀ + 1) / 2 := by linarith [hp₀.1]
    have : 0 < -p₀ / 2 := by linarith
    dsimp [ε₀]; positivity
  refine (continuousAt_expect_complexPowerMean_neg hn hp₀.1 hp₀_neg hZ_indep hZ_ident hZ_mem
    ?_).continuousWithinAt
  have h_coeff_bdd : ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ Icc (p₀ - ε₀) (p₀ + ε₀), (α.im ^ (1 / p)) ^ (1 / (n : ℝ) + ε₀) ≤ M := by
    have hcont : ContinuousOn
        (fun p : ℝ ↦ (α.im ^ (1 / p)) ^ (1 / (n : ℝ) + ε₀)) (Icc (p₀ - ε₀) (p₀ + ε₀)) := by
      intro p hp
      have hp_neg : p < 0 := by
        have : ε₀ ≤ -p₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith [hp.2]
      have hα_pos : 0 < α.im := mem_upperHalfPlane_iff.mp hα
      exact (ContinuousAt.rpow
        (continuousAt_const.rpow (continuousAt_const.div continuousAt_id hp_neg.ne)
          (Or.inl hα_pos.ne'))
        continuousAt_const (Or.inr (show 0 < 1 / (n : ℝ) + ε₀ by positivity))).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max M 0, le_max_right _ _, fun p hp ↦ (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M, hM_nonneg, hM_bound⟩ := h_coeff_bdd
  refine ⟨ε₀, hε₀_pos, M * (1 + ∫ ω, ‖Z ⟨0, by omega⟩ ω‖ ^ r ∂P), fun p hp ↦ ?_⟩
  have hp_neg : p < 0 := by
    have : ε₀ ≤ -p₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hp.2]
  have hdist : dist (p, ε₀) (p₀, 0) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    have h1 : |p - p₀| < ε₀ := abs_sub_lt_iff.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have h2 : ε₀ ≤ δ₁ / 2 := min_le_left _ _
    simp only [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]
    exact ⟨by linarith, by linarith⟩
  have hqp_lt : (1 - 1 / p) * (1 / (n : ℝ) + ε₀) < r := h_ball hdist
  have hqp_pos : 0 < (1 - 1 / p) * (1 / (n : ℝ) + ε₀) := by
    have : 0 < 1 - 1 / p := by linarith [one_div_neg.mpr hp_neg]
    positivity
  have h_eq :
      (fun ω ↦ ((Z ⟨0, by omega⟩ ω).im ^ (1 / p) * ‖Z ⟨0, by omega⟩ ω‖ ^ (1 - 1 / p)) ^
        (1 / (n : ℝ) + ε₀)) =
      fun ω ↦ (α.im ^ (1 / p)) ^ (1 / (n : ℝ) + ε₀) *
        ‖Z ⟨0, by omega⟩ ω‖ ^ ((1 - 1 / p) * (1 / (n : ℝ) + ε₀)) := by
    ext ω
    have him : (Z ⟨0, by omega⟩ ω).im = α.im := by simp [Z]
    have hα_pos : 0 < α.im := mem_upperHalfPlane_iff.mp hα
    rw [him, Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _)]
  have hqp_int :
      Integrable (fun ω ↦ ‖Z ⟨0, by omega⟩ ω‖ ^ ((1 - 1 / p) * (1 / (n : ℝ) + ε₀))) P :=
    integrable_norm_rpow_of_le hZ0_memLp.aestronglyMeasurable hqp_pos.le hr_pos.le hqp_lt.le
      hZ0_r_int
  rw [h_eq]
  refine ⟨hqp_int.const_mul _, ?_⟩
  rw [integral_const_mul]
  have h_int_le :
      ∫ ω, ‖Z ⟨0, by omega⟩ ω‖ ^ ((1 - 1 / p) * (1 / (n : ℝ) + ε₀)) ∂P ≤
        1 + ∫ ω, ‖Z ⟨0, by omega⟩ ω‖ ^ r ∂P := by
    have h_dom_int : Integrable (fun ω ↦ 1 + ‖Z ⟨0, by omega⟩ ω‖ ^ r) P :=
      (integrable_const (1 : ℝ)).add hZ0_r_int
    have h_le_sum :
        ∫ ω, ‖Z ⟨0, by omega⟩ ω‖ ^ ((1 - 1 / p) * (1 / (n : ℝ) + ε₀)) ∂P ≤
          ∫ ω, (1 + ‖Z ⟨0, by omega⟩ ω‖ ^ r) ∂P := by
      refine integral_mono hqp_int h_dom_int fun ω ↦ ?_
      rcases le_or_gt ‖Z ⟨0, by omega⟩ ω‖ 1 with hx1 | hx1
      · calc
          ‖Z ⟨0, by omega⟩ ω‖ ^ ((1 - 1 / p) * (1 / (n : ℝ) + ε₀))
              ≤ (1 : ℝ) ^ ((1 - 1 / p) * (1 / (n : ℝ) + ε₀)) :=
                Real.rpow_le_rpow (norm_nonneg _) hx1 hqp_pos.le
          _ = 1 := Real.one_rpow _
          _ ≤ 1 + ‖Z ⟨0, by omega⟩ ω‖ ^ r := le_add_of_nonneg_right (by positivity)
      · calc
          ‖Z ⟨0, by omega⟩ ω‖ ^ ((1 - 1 / p) * (1 / (n : ℝ) + ε₀))
              ≤ ‖Z ⟨0, by omega⟩ ω‖ ^ r :=
                Real.rpow_le_rpow_of_exponent_le hx1.le hqp_lt.le
          _ ≤ 1 + ‖Z ⟨0, by omega⟩ ω‖ ^ r := le_add_of_nonneg_left zero_le_one
    have h_eval :
        (∫ ω, (1 + ‖Z ⟨0, by omega⟩ ω‖ ^ r) ∂P) = 1 + ∫ ω, ‖Z ⟨0, by omega⟩ ω‖ ^ r ∂P := by
      rw [integral_add (integrable_const (1 : ℝ)) hZ0_r_int]
      simp
    linarith
  exact mul_le_mul (hM_bound p ⟨hp.1.le, hp.2.le⟩) h_int_le
    (integral_nonneg fun _ ↦ by positivity) hM_nonneg

end Papers.arxiv_2312_02698
