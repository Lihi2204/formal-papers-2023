module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2309_11893.OPSSNRStatistics
public import Papers.arxiv_2309_11893.SystemModel
public import Mathlib.Probability.CDF
import PaperLib.Analysis.Bochner.LevyInversion
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Gil-Pelaez CDF Inversion for Optimal Phase Shifting (Eq. (9))

This module formalizes the Gil-Pelaez characteristic-function inversion theorem and applies it to
the end-to-end SNR $\gamma_C$ under Optimal Phase Shifting (OPS) from Section III
(`RISCOMMLsubmitted.tex:146-152`, Eq. (9)) of Selimis, Peppas,
Alexandropoulos, and Lazarakis, *On the Performance Analysis of RIS-Empowered Communications Over
Nakagami-$m$ Fading* (`arXiv:2309.11893v1`), under standard Lean axioms.

## Main declarations

- `opsGilPelaezCDF`, `opsGilPelaezCDF_def`: Gil-Pelaez integral expression
  $F_{\gamma_C}(\gamma) = \frac{1}{2} - \frac{1}{\pi}\int_0^\infty t^{-1}
  \mathrm{Im}\{\exp(-\jmath t\sqrt{\gamma/\rho})\Psi(t)\}\,\mathrm{d}t$ (Eq. (9)).
- `gilPelaez_truncated_eq_integral_sinc`, `tendsto_gilPelaez_truncated`,
  `measureReal_Iio_add_half_singleton_eq_gilPelaez`, `cdf_eq_gilPelaez`,
  `cdf_eq_gilPelaez_of_integrable_charFun`: General Gil-Pelaez inversion theorem for probability
  measures on `ℝ` with finite first moment.
- `measureReal_opsSNR_le_eq_opsGilPelaezCDF`, `cdf_opsSNR_eq_opsGilPelaezCDF`,
  `cdf_opsSNR_eq_opsGilPelaezCDF_of_integrable`,
  `measureReal_opsSNR_noDirect_le_eq_opsGilPelaezCDF`, `cdf_opsSNR_noDirect_eq_opsGilPelaezCDF`:
  Exact Eq. (9) CDF inversion for the OPS end-to-end SNR with and without a direct link.
- `integrable_nakagamiCharFun_one`, `integrable_opsJointCharFun_rayleighDirect`,
  `cdf_opsSNR_rayleighDirect_eq_opsGilPelaezCDF`, `exists_opsSNR_gilPelaez_witness`:
  $O(t^{-2})$ decay and integrability for Rayleigh direct links ($m_{h_d} = 1$), unconditional
  OPS Eq. (9) inversion with a Rayleigh direct link, and a concrete non-vacuous witness.

## Source correspondence

- Section III (`RISCOMMLsubmitted.tex:146-152`), Eq. (9):
  `opsGilPelaezCDF`, `cdf_opsSNR_eq_opsGilPelaezCDF`, `cdf_opsSNR_noDirect_eq_opsGilPelaezCDF`.

## Formalization Notes

None in Eq. (9); note that the sentence immediately preceding Eq. (9) in
`RISCOMMLsubmitted.tex:146-147` prints $\gamma_R$ in place of $\gamma_C$, while Eq. (9) itself
correctly writes $F_{\gamma_C}(\gamma)$ and $\Psi_{\gamma_C}(t)$.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped NNReal Topology

public section

/-! ### Gil-Pelaez Inversion Integral Definition (Eq. (9)) -/

/-- Gil-Pelaez inversion integral formula for the CDF $F_{\gamma_C}(\gamma)$ of the OPS
end-to-end SNR $\gamma_C = \rho Z^2$ in terms of the amplitude characteristic function
$\Psi(t) = \mathbb{E}[e^{\jmath t Z}]$ (Section III, Eq. (9)):
$F_{\gamma_C}(\gamma) = \frac{1}{2} - \frac{1}{\pi}\int_0^\infty t^{-1}
\mathrm{Im}\!\left\{\exp\!\left(-\jmath t\sqrt{\frac{\gamma}{\rho}}\right)\Psi(t)\right\}
\,\mathrm{d}t$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def opsGilPelaezCDF (Ψ : ℝ → ℂ) (ρ γ : ℝ) : ℝ :=
  1 / 2 - Real.pi⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ),
      t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (Real.sqrt (γ / ρ) : ℂ))) * Ψ t).im

/-- Unfolding lemma for `opsGilPelaezCDF`. -/
theorem opsGilPelaezCDF_def (Ψ : ℝ → ℂ) (ρ γ : ℝ) :
    opsGilPelaezCDF Ψ ρ γ =
      1 / 2 - Real.pi⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (Real.sqrt (γ / ρ) : ℂ))) * Ψ t).im :=
  rfl

/-! ### General Gil-Pelaez Inversion Theorem -/

private lemma im_exp_neg_mul_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (x t : ℝ) :
    (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im =
      ∫ y : ℝ, Real.sin (t * (y - x)) ∂μ := by
  have hint : Integrable (fun y : ℝ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
        Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ by
      rw [← Complex.exp_add, show -(Complex.I * (t : ℂ) * (x : ℂ)) +
          (t : ℂ) * (y : ℂ) * Complex.I = ((t * (y - x) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, ← integral_const_mul]
  have him := Complex.imCLM.integral_comp_comm hint
  change (∫ y : ℝ, (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
      Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)).im ∂μ) =
    (∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
      Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂μ).im at him
  rw [← him]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← Complex.exp_add, show -(Complex.I * (t : ℂ) * (x : ℂ)) +
      (t : ℂ) * (y : ℂ) * Complex.I = ((t * (y - x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

private lemma inv_mul_sin_eq_sub_mul_sinc {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    t⁻¹ * Real.sin (t * (y - x)) = (y - x) * Real.sinc (t * (y - x)) := by
  by_cases hyx : y - x = 0
  · simp [hyx]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hyx)]
    field_simp [ht, hyx]

private lemma inv_mul_im_charFun_eq_integral_sinc (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im =
      ∫ y : ℝ, (y - x) * Real.sinc (t * (y - x)) ∂μ := by
  rw [im_exp_neg_mul_charFun μ x t, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ inv_mul_sin_eq_sub_mul_sinc ht x y)

/-- Truncated Gil-Pelaez identity on `(0, T]` via Fubini's theorem: for any probability measure
`μ` on `ℝ` with finite first moment and any `T > 0`,
$\frac{1}{2} - \frac{1}{\pi}\int_0^T t^{-1}\mathrm{Im}\{e^{-\jmath t x}\varphi_\mu(t)\}\,\mathrm{d}t
= \frac{1}{2} - \frac{1}{\pi}\int_{\mathbb{R}} \left(\int_0^{T(y-x)}
\mathrm{sinc}(v)\,\mathrm{d}v\right)\mathrm{d}\mu(y)$. -/
theorem gilPelaez_truncated_eq_integral_sinc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (x : ℝ) {T : ℝ} (hT : 0 < T) :
    1 / 2 - Real.pi⁻¹ * ∫ t in (0 : ℝ)..T,
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im =
      1 / 2 - Real.pi⁻¹ * ∫ y : ℝ, (∫ v in (0 : ℝ)..(T * (y - x)), Real.sinc v) ∂μ := by
  congr 2
  rw [intervalIntegral.integral_of_le hT.le]
  have hcongr : ∫ t in Ioc (0 : ℝ) T,
      t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im =
    ∫ t in Ioc (0 : ℝ) T, ∫ y : ℝ, (y - x) * Real.sinc (t * (y - x)) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      inv_mul_im_charFun_eq_integral_sinc μ x ht.1.ne'
  rw [hcongr]
  let F : ℝ × ℝ → ℝ := fun p ↦ (p.2 - x) * Real.sinc (p.1 * (p.2 - x))
  have hbound : Integrable (fun y : ℝ ↦ |y - x|) μ := (hμ.sub (integrable_const x)).abs
  have hF_int : Integrable F ((volume.restrict (Ioc (0 : ℝ) T)).prod μ) := by
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) T)) :=
      integrableOn_const (by simp)
    refine (hconst.mul_prod hbound).mono'
      ((continuous_snd.sub continuous_const).mul
        (Real.continuous_sinc.comp (continuous_fst.mul (continuous_snd.sub continuous_const)))
        |>.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
  rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [F]
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_right, zero_mul]

/-- Limit of the truncated Gil-Pelaez inversion formula as $T \to \infty$: for any probability
measure `μ` on `ℝ` with finite first moment and any $x \in \mathbb{R}$,
$\frac{1}{2} - \frac{1}{\pi}\int_0^T t^{-1}\mathrm{Im}\{e^{-\jmath t x}\varphi_\mu(t)\}\,\mathrm{d}t
\to \mu((-\infty, x)) + \frac{1}{2}\mu(\{x\})$. -/
theorem tendsto_gilPelaez_truncated (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (x : ℝ) :
    Tendsto (fun T : ℝ ↦ 1 / 2 - Real.pi⁻¹ * ∫ t in (0 : ℝ)..T,
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im)
      atTop (𝓝 (μ.real (Iio x) + 2⁻¹ * μ.real {x})) := by
  have hEq : (fun T : ℝ ↦ 1 / 2 - Real.pi⁻¹ * ∫ t in (0 : ℝ)..T,
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im) =ᶠ[atTop]
      fun T : ℝ ↦ 1 / 2 - Real.pi⁻¹ * ∫ y : ℝ, (∫ v in (0 : ℝ)..(T * (y - x)), Real.sinc v) ∂μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact gilPelaez_truncated_eq_integral_sinc μ hμ x hT
  rw [tendsto_congr' hEq]
  let L : ℝ → ℝ := fun y ↦
    (Ioi x).indicator (fun _ ↦ Real.pi / 2) y + (Iio x).indicator (fun _ ↦ -(Real.pi / 2)) y
  have hmeas : ∀ T : ℝ,
      AEStronglyMeasurable (fun y : ℝ ↦ ∫ v in (0 : ℝ)..(T * (y - x)), Real.sinc v) μ := fun T ↦
    ((intervalIntegral.continuous_primitive
      (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0).comp
      (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hlim_int : Tendsto
      (fun T : ℝ ↦ ∫ y : ℝ, (∫ v in (0 : ℝ)..(T * (y - x)), Real.sinc v) ∂μ)
      atTop (𝓝 (∫ y : ℝ, L y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (4 : ℝ))
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun T ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact MeasureTheory.abs_integral_sinc_zero_le_four _)
      (integrable_const _) (ae_of_all _ fun y ↦ ?_)
    dsimp only [L]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · rw [Set.indicator_of_notMem (not_lt.mpr hyx.le), Set.indicator_of_mem hyx, zero_add]
      exact MeasureTheory.tendsto_integral_sinc_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hyx))
    · simp only [sub_self, mul_zero, intervalIntegral.integral_same, Set.mem_Ioi, Set.mem_Iio,
        lt_irrefl, not_false_eq_true, Set.indicator_of_notMem, add_zero]
      exact tendsto_const_nhds
    · rw [Set.indicator_of_mem hxy, Set.indicator_of_notMem (not_lt.mpr hxy.le), add_zero]
      exact TauCeti.Contour.tendsto_integral_sinc_atTop.comp
        (tendsto_id.atTop_mul_const (sub_pos.mpr hxy))
  have hL_eval : ∫ y : ℝ, L y ∂μ =
      (Real.pi / 2) * μ.real (Ioi x) - (Real.pi / 2) * μ.real (Iio x) := by
    dsimp only [L]
    rw [integral_add
        ((integrable_const (Real.pi / 2)).indicator measurableSet_Ioi)
        ((integrable_const (-(Real.pi / 2))).indicator measurableSet_Iio),
      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    ring
  have hpart : μ.real (Iio x) + μ.real {x} + μ.real (Ioi x) = 1 := by
    have hunion1 : Iio x ∪ {x} = Iic x := Iio_union_right
    have hunion2 : Iic x ∪ Ioi x = univ := Iic_union_Ioi
    have hdisj1 : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
    have hdisj2 : Disjoint (Iic x) (Ioi x) := Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ not_lt.mpr h1 h2
    rw [← measureReal_union hdisj1 (measurableSet_singleton x), hunion1,
      ← measureReal_union hdisj2 measurableSet_Ioi, hunion2, probReal_univ]
  have halg : 1 / 2 - Real.pi⁻¹ * ∫ y : ℝ, L y ∂μ = μ.real (Iio x) + 2⁻¹ * μ.real {x} := by
    rw [hL_eval]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1 : 1 / 2 - Real.pi⁻¹ * ((Real.pi / 2) * μ.real (Ioi x) -
        (Real.pi / 2) * μ.real (Iio x)) =
        1 / 2 - 2⁻¹ * μ.real (Ioi x) + 2⁻¹ * μ.real (Iio x) := by
      field_simp [hpi]; ring
    linarith [hpart]
  rw [← halg]
  exact tendsto_const_nhds.sub (hlim_int.const_mul Real.pi⁻¹)

/-- Improper-integral Gil-Pelaez inversion identity: when the Gil-Pelaez integrand is integrable
on `(0, ∞)`, $\mu((-\infty, x)) + \frac{1}{2}\mu(\{x\}) = \frac{1}{2} - \frac{1}{\pi}
\int_0^\infty t^{-1}\mathrm{Im}\{e^{-\jmath t x}\varphi_\mu(t)\}\,\mathrm{d}t$. -/
theorem measureReal_Iio_add_half_singleton_eq_gilPelaez (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (x : ℝ)
    (hint : IntegrableOn (fun t : ℝ ↦
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im) (Ioi 0)) :
    μ.real (Iio x) + 2⁻¹ * μ.real {x} =
      1 / 2 - Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ),
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im := by
  have hIoi := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id)
  have hlim2 : Tendsto (fun T : ℝ ↦ 1 / 2 - Real.pi⁻¹ * ∫ t in (0 : ℝ)..T,
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im)
      atTop (𝓝 (1 / 2 - Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ),
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im)) :=
    tendsto_const_nhds.sub (hIoi.const_mul Real.pi⁻¹)
  exact tendsto_nhds_unique (tendsto_gilPelaez_truncated μ hμ x) hlim2

/-- General Gil-Pelaez CDF inversion theorem at a continuity point `μ {x} = 0`:
$F_\mu(x) = \frac{1}{2} - \frac{1}{\pi}\int_0^\infty
t^{-1}\mathrm{Im}\{e^{-\jmath t x}\varphi_\mu(t)\}\,\mathrm{d}t$. -/
theorem cdf_eq_gilPelaez (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (x : ℝ) (hnull : μ {x} = 0)
    (hint : IntegrableOn (fun t : ℝ ↦
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im) (Ioi 0)) :
    cdf μ x =
      1 / 2 - Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ),
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im := by
  have hreal0 : μ.real {x} = 0 := by simp [Measure.real, hnull]
  have hIic : μ.real (Iic x) = μ.real (Iio x) + 2⁻¹ * μ.real {x} := by
    have hunion : Iio x ∪ {x} = Iic x := Iio_union_right
    have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
    rw [← hunion, measureReal_union hdisj (measurableSet_singleton x), hreal0]; ring
  rw [ProbabilityTheory.cdf_eq_real, hIic]
  exact measureReal_Iio_add_half_singleton_eq_gilPelaez μ hμ x hint

/-- Automatic integrability of the Gil-Pelaez integrand on `(0, ∞)` whenever `μ` has finite first
moment and integrable characteristic function `Integrable (charFun μ)`. -/
theorem integrableOn_gilPelaez_of_integrable_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hcf : Integrable (charFun μ)) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im) (Ioi 0) := by
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hmeas_all : AEStronglyMeasurable (fun t : ℝ ↦
      t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im) volume := by
    have hexp : Measurable fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) := by
      fun_prop
    exact (measurable_id.inv.aemeasurable.mul
      (Complex.continuous_im.measurable.comp_aemeasurable
        (hexp.aemeasurable.mul hcf.aemeasurable))).aestronglyMeasurable
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hC : Integrable (fun y : ℝ ↦ |y - x|) μ := (hμ.sub (integrable_const x)).abs
    refine (integrableOn_const (C := ∫ y : ℝ, |y - x| ∂μ) (by simp)).mono'
      hmeas_all.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [inv_mul_im_charFun_eq_integral_sinc μ x ht.1.ne']
    refine norm_integral_le_of_norm_le hC (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
  · refine hcf.norm.integrableOn.mono' hmeas_all.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (zero_lt_one.trans ht)]
    have him : |(Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im| ≤
        ‖charFun μ t‖ := by
      calc |(Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im|
          ≤ ‖Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t‖ :=
            Complex.abs_im_le_norm _
        _ = ‖charFun μ t‖ := by
            rw [norm_mul, show -(Complex.I * (t : ℂ) * (x : ℂ)) =
              ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
    calc t⁻¹ * |(Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im|
        ≤ 1 * ‖charFun μ t‖ :=
          mul_le_mul (inv_le_one_of_one_le₀ ht.le) him (abs_nonneg _) zero_le_one
      _ = ‖charFun μ t‖ := one_mul _

/-- Gil-Pelaez CDF inversion requiring only finite first moment and `Integrable (charFun μ)`:
both continuity (`μ {x} = 0`) and integrability of the Gil-Pelaez integrand are derived
automatically via `MeasureTheory.nullSingletonClass_of_integrable_charFun`. -/
theorem cdf_eq_gilPelaez_of_integrable_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hcf : Integrable (charFun μ)) (x : ℝ) :
    cdf μ x =
      1 / 2 - Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ),
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun μ t).im := by
  have : NullSingletonClass μ := MeasureTheory.nullSingletonClass_of_integrable_charFun μ hcf
  exact cdf_eq_gilPelaez μ hμ x (measure_singleton x)
    (integrableOn_gilPelaez_of_integrable_charFun μ hμ hcf x)

/-! ### Application to OPS End-to-End SNR (Section III, Eq. (9)) -/

private lemma integrable_of_hasLaw_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : Ω₀ → ℝ} {m Ω : ℝ} (hX : HasLaw X (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    Integrable X P := by
  have h1 := TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω 1
  simp only [pow_one] at h1
  rw [← hX.map_eq] at h1
  exact (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp h1

private lemma ae_pos_of_hasLaw_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : Ω₀ → ℝ} {m Ω : ℝ} (hX : HasLaw X (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have h := TauCeti.Probability.ae_pos_nakagamiMeasure m Ω
  rw [← hX.map_eq] at h
  exact ae_of_ae_map hX.aemeasurable h

private lemma integrable_opsAmplitude_noDirect {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} (s : Finset ι) {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ}
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P) :
    Integrable (fun ω ↦ ∑ n ∈ s, H n ω * G n ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((hindepHG a (mem_insert_self a t)).integrable_mul
        (integrable_of_hasLaw_nakagami (hH a (mem_insert_self a t)))
        (integrable_of_hasLaw_nakagami (hG a (mem_insert_self a t)))).add
      (ih (fun n hn ↦ hH n (mem_insert_of_mem hn)) (fun n hn ↦ hG n (mem_insert_of_mem hn))
        (fun n hn ↦ hindepHG n (mem_insert_of_mem hn)))

private lemma ae_nonneg_opsAmplitude_noDirect {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} (s : Finset ι) {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ}
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P) :
    ∀ᵐ ω ∂P, 0 ≤ ∑ n ∈ s, H n ω * G n ω := by
  have hall : ∀ n ∈ s, ∀ᵐ ω ∂P, 0 ≤ H n ω * G n ω := fun n hn ↦ by
    filter_upwards [ae_pos_of_hasLaw_nakagami (hH n hn), ae_pos_of_hasLaw_nakagami (hG n hn)]
      with ω h1 h2 using (mul_pos h1 h2).le
  have hfin : ∀ᵐ ω ∂P, ∀ n ∈ s, 0 ≤ H n ω * G n ω :=
    (ae_ball_iff s.countable_toSet).mpr hall
  filter_upwards [hfin] with ω hω using Finset.sum_nonneg hω

private lemma measureReal_mul_sq_le_eq_cdf {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {Z : Ω₀ → ℝ} (hZm : AEMeasurable Z P)
    (hZnn : ∀ᵐ ω ∂P, 0 ≤ Z ω) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) :
    P.real {ω | ρ * (Z ω) ^ 2 ≤ γ} = cdf (P.map Z) (Real.sqrt (γ / ρ)) := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZm).mpr inferInstance
  have hset : ({ω | ρ * (Z ω) ^ 2 ≤ γ} : Set Ω₀) =ᵐ[P] {ω | Z ω ≤ Real.sqrt (γ / ρ)} := by
    filter_upwards [hZnn] with ω hω
    constructor
    · intro h
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hρ).mpr h)
    · intro h
      have hsq : (Z ω) ^ 2 ≤ (Real.sqrt (γ / ρ)) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg (γ / ρ)]) h
      rw [Real.sq_sqrt (div_nonneg hγ hρ.le)] at hsq
      exact (le_div_iff₀' hρ).mp hsq
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, Measure.real_def,
    measure_congr hset, Measure.map_apply_of_aemeasurable hZm measurableSet_Iic]
  rfl

/-- Exact Eq. (9) Gil-Pelaez inversion for the OPS end-to-end SNR with an independent
Nakagami-$m$ direct link, under integrability of the Gil-Pelaez integrand and continuity at
$\sqrt{\gamma/\rho}$ (Section III). -/
theorem measureReal_opsSNR_le_eq_opsGilPelaezCDF {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ} {Hd : Ω₀ → ℝ} {mHd ΩHd : ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    (hindep_Hd : IndepFun (fun ω ↦ ∑ n ∈ s, H n ω * G n ω) Hd P)
    (hnull : (P.map (fun ω ↦ (∑ n ∈ s, H n ω * G n ω) + Hd ω)) {Real.sqrt (γ / ρ)} = 0)
    (hint : IntegrableOn (fun t : ℝ ↦
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (Real.sqrt (γ / ρ) : ℂ))) *
          opsJointCharFun s mH mG ΩH ΩG mHd ΩHd t).im) (Ioi 0)) :
    P.real {ω | opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (Hd ω) ≤ γ} =
      opsGilPelaezCDF (opsJointCharFun s mH mG ΩH ΩG mHd ΩHd) ρ γ := by
  let Z : Ω₀ → ℝ := fun ω ↦ (∑ n ∈ s, H n ω * G n ω) + Hd ω
  have hZint : Integrable Z P :=
    (integrable_opsAmplitude_noDirect s hH hG hindepHG).add (integrable_of_hasLaw_nakagami hHd)
  have hZm : AEMeasurable Z P := hZint.aemeasurable
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZm).mpr inferInstance
  have hZnn : ∀ᵐ ω ∂P, 0 ≤ Z ω := by
    filter_upwards [ae_nonneg_opsAmplitude_noDirect s hH hG, ae_pos_of_hasLaw_nakagami hHd]
      with ω h1 h2 using add_nonneg h1 h2.le
  have hcf : charFun (P.map Z) = opsJointCharFun s mH mG ΩH ΩG mHd ΩHd :=
    funext fun t ↦ charFun_opsAmplitude_eq_opsJointCharFun s hmH hmG hΩH hΩG hmHd hΩHd hH hG hHd
      hindepHG hindep_elem hindep_Hd t
  have hid : Integrable (id : ℝ → ℝ) (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZm).mpr hZint
  simp_rw [opsSNR_def]
  rw [measureReal_mul_sq_le_eq_cdf hZm hZnn hρ hγ,
    cdf_eq_gilPelaez (P.map Z) hid (Real.sqrt (γ / ρ)) hnull (by simpa [hcf] using hint),
    hcf, opsGilPelaezCDF_def]

/-- CDF form of Eq. (9) for `P.map (fun ω ↦ opsSNR ...)`. -/
theorem cdf_opsSNR_eq_opsGilPelaezCDF {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ} {Hd : Ω₀ → ℝ} {mHd ΩHd : ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    (hindep_Hd : IndepFun (fun ω ↦ ∑ n ∈ s, H n ω * G n ω) Hd P)
    (hnull : (P.map (fun ω ↦ (∑ n ∈ s, H n ω * G n ω) + Hd ω)) {Real.sqrt (γ / ρ)} = 0)
    (hint : IntegrableOn (fun t : ℝ ↦
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (Real.sqrt (γ / ρ) : ℂ))) *
          opsJointCharFun s mH mG ΩH ΩG mHd ΩHd t).im) (Ioi 0)) :
    cdf (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (Hd ω))) γ =
      opsGilPelaezCDF (opsJointCharFun s mH mG ΩH ΩG mHd ΩHd) ρ γ := by
  have hmZ : AEMeasurable (fun ω ↦ (∑ n ∈ s, H n ω * G n ω) + Hd ω) P :=
    (Finset.aemeasurable_fun_sum s fun n hn ↦
      (hH n hn).aemeasurable.mul (hG n hn).aemeasurable).add hHd.aemeasurable
  have hmSNR : AEMeasurable (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (Hd ω)) P := by
    simp_rw [opsSNR_def]
    exact aemeasurable_const.mul (hmZ.pow_const 2)
  have : IsProbabilityMeasure
      (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (Hd ω))) :=
    (Measure.isProbabilityMeasure_map_iff hmSNR).mpr inferInstance
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def,
    Measure.map_apply_of_aemeasurable hmSNR measurableSet_Iic, ← Measure.real_def]
  exact measureReal_opsSNR_le_eq_opsGilPelaezCDF s hρ hγ hmH hmG hΩH hΩG hmHd hΩHd hH hG hHd
    hindepHG hindep_elem hindep_Hd hnull hint

/-- Eq. (9) Gil-Pelaez CDF inversion for the OPS end-to-end SNR with direct link whenever the
joint characteristic function `opsJointCharFun` is integrable on `ℝ` (automatically discharging
both the continuity-point condition and integrability of the Gil-Pelaez integrand). -/
theorem cdf_opsSNR_eq_opsGilPelaezCDF_of_integrable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ} {Hd : Ω₀ → ℝ} {mHd ΩHd : ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    (hindep_Hd : IndepFun (fun ω ↦ ∑ n ∈ s, H n ω * G n ω) Hd P)
    (hcf_int : Integrable (opsJointCharFun s mH mG ΩH ΩG mHd ΩHd)) :
    cdf (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (Hd ω))) γ =
      opsGilPelaezCDF (opsJointCharFun s mH mG ΩH ΩG mHd ΩHd) ρ γ := by
  let Z : Ω₀ → ℝ := fun ω ↦ (∑ n ∈ s, H n ω * G n ω) + Hd ω
  have hZint : Integrable Z P :=
    (integrable_opsAmplitude_noDirect s hH hG hindepHG).add (integrable_of_hasLaw_nakagami hHd)
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZint.aemeasurable).mpr inferInstance
  have hcf : charFun (P.map Z) = opsJointCharFun s mH mG ΩH ΩG mHd ΩHd :=
    funext fun t ↦ charFun_opsAmplitude_eq_opsJointCharFun s hmH hmG hΩH hΩG hmHd hΩHd hH hG hHd
      hindepHG hindep_elem hindep_Hd t
  have hid : Integrable (id : ℝ → ℝ) (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZint.aemeasurable).mpr hZint
  have hcfZ : Integrable (charFun (P.map Z)) := hcf.symm ▸ hcf_int
  have : NullSingletonClass (P.map Z) :=
    MeasureTheory.nullSingletonClass_of_integrable_charFun (P.map Z) hcfZ
  have hgp := integrableOn_gilPelaez_of_integrable_charFun (P.map Z) hid hcfZ (Real.sqrt (γ / ρ))
  exact cdf_opsSNR_eq_opsGilPelaezCDF s hρ hγ hmH hmG hΩH hΩG hmHd hΩHd hH hG hHd hindepHG
    hindep_elem hindep_Hd (measure_singleton _) (by simpa [hcf] using hgp)

/-- Exact Eq. (9) Gil-Pelaez inversion for the no-direct-link OPS end-to-end SNR
$\gamma_C = \rho\left(\sum_{n \in s} H_n G_n\right)^2$. -/
theorem measureReal_opsSNR_noDirect_le_eq_opsGilPelaezCDF {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    (hnull : (P.map (fun ω ↦ ∑ n ∈ s, H n ω * G n ω)) {Real.sqrt (γ / ρ)} = 0)
    (hint : IntegrableOn (fun t : ℝ ↦
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (Real.sqrt (γ / ρ) : ℂ))) *
          opsJointCharFunNoDirect s mH mG ΩH ΩG t).im) (Ioi 0)) :
    P.real {ω | opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0 ≤ γ} =
      opsGilPelaezCDF (opsJointCharFunNoDirect s mH mG ΩH ΩG) ρ γ := by
  let Z : Ω₀ → ℝ := fun ω ↦ ∑ n ∈ s, H n ω * G n ω
  have hZint : Integrable Z P := integrable_opsAmplitude_noDirect s hH hG hindepHG
  have hZm : AEMeasurable Z P := hZint.aemeasurable
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZm).mpr inferInstance
  have hZnn : ∀ᵐ ω ∂P, 0 ≤ Z ω := ae_nonneg_opsAmplitude_noDirect s hH hG
  have hcf : charFun (P.map Z) = opsJointCharFunNoDirect s mH mG ΩH ΩG :=
    funext fun t ↦ charFun_opsAmplitude_noDirect_eq_opsJointCharFun s hmH hmG hΩH hΩG hH hG
      hindepHG hindep_elem t
  have hid : Integrable (id : ℝ → ℝ) (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZm).mpr hZint
  simp_rw [opsSNR_def, add_zero]
  rw [measureReal_mul_sq_le_eq_cdf hZm hZnn hρ hγ,
    cdf_eq_gilPelaez (P.map Z) hid (Real.sqrt (γ / ρ)) hnull (by simpa [hcf] using hint),
    hcf, opsGilPelaezCDF_def]

/-- CDF form of Eq. (9) for the no-direct-link OPS end-to-end SNR. -/
theorem cdf_opsSNR_noDirect_eq_opsGilPelaezCDF {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    (hnull : (P.map (fun ω ↦ ∑ n ∈ s, H n ω * G n ω)) {Real.sqrt (γ / ρ)} = 0)
    (hint : IntegrableOn (fun t : ℝ ↦
        t⁻¹ * (Complex.exp (-(Complex.I * (t : ℂ) * (Real.sqrt (γ / ρ) : ℂ))) *
          opsJointCharFunNoDirect s mH mG ΩH ΩG t).im) (Ioi 0)) :
    cdf (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0)) γ =
      opsGilPelaezCDF (opsJointCharFunNoDirect s mH mG ΩH ΩG) ρ γ := by
  have hmZ : AEMeasurable (fun ω ↦ ∑ n ∈ s, H n ω * G n ω) P :=
    Finset.aemeasurable_fun_sum s fun n hn ↦ (hH n hn).aemeasurable.mul (hG n hn).aemeasurable
  have hmSNR : AEMeasurable (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) P := by
    simp_rw [opsSNR_def, add_zero]
    exact aemeasurable_const.mul (hmZ.pow_const 2)
  have : IsProbabilityMeasure
      (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0)) :=
    (Measure.isProbabilityMeasure_map_iff hmSNR).mpr inferInstance
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def,
    Measure.map_apply_of_aemeasurable hmSNR measurableSet_Iic, ← Measure.real_def]
  exact measureReal_opsSNR_noDirect_le_eq_opsGilPelaezCDF s hρ hγ hmH hmG hΩH hΩG hH hG
    hindepHG hindep_elem hnull hint

/-! ### Rayleigh Direct-Link Decay, Integrability, and Non-Vacuous Witness -/

private lemma tendsto_pow_mul_exp_neg_sq_div {Ω : ℝ} (hΩ : 0 < Ω) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-(x ^ 2 / Ω))) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun x : ℝ ↦ x ^ 2 / Ω) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hΩ)
  have hcomp := (h1.comp h2).const_mul (Ω ^ k)
  rw [mul_zero] at hcomp
  refine squeeze_zero_norm' ?_ hcomp
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x (hx : 1 ≤ x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hx) k)
    (Real.exp_pos _).le)]
  dsimp only [Function.comp_def]
  have hpow : x ^ k ≤ Ω ^ k * (x ^ 2 / Ω) ^ k := by
    rw [← mul_pow, mul_div_cancel₀ _ hΩ.ne']
    exact pow_le_pow_left₀ (zero_le_one.trans hx) (by nlinarith) k
  calc x ^ k * Real.exp (-(x ^ 2 / Ω))
      ≤ Ω ^ k * (x ^ 2 / Ω) ^ k * Real.exp (-(x ^ 2 / Ω)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Ω ^ k * ((x ^ 2 / Ω) ^ k * Real.exp (-(x ^ 2 / Ω))) := by ring

/-- Quadratic $O(t^{-2})$ decay of the Rayleigh ($m = 1$) Nakagami characteristic function
`nakagamiCharFun 1 Ω t` for `t ≠ 0`, proved via two integrations by parts on `(0, ∞)`. -/
theorem norm_nakagamiCharFun_one_le_div_sq {Ω : ℝ} (hΩ : 0 < Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → ‖nakagamiCharFun 1 Ω t‖ ≤ C / t ^ 2 := by
  let f₀ : ℝ → ℝ := fun x ↦ (2 / Ω) * x * Real.exp (-(x ^ 2 / Ω))
  let f₁ : ℝ → ℝ := fun x ↦ (2 / Ω) * (1 - 2 * x ^ 2 / Ω) * Real.exp (-(x ^ 2 / Ω))
  let f₂ : ℝ → ℝ := fun x ↦ (2 / Ω) * (-6 * x / Ω + 4 * x ^ 3 / Ω ^ 2) * Real.exp (-(x ^ 2 / Ω))
  have hf₀_int : IntegrableOn f₀ (Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ ↦ (2 / Ω) * (x ^ (1 : ℝ) * Real.exp (-Ω⁻¹ * x ^ 2)))
        (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := Ω⁻¹) (inv_pos.mpr hΩ)
        (by norm_num : (-1 : ℝ) < 1)).const_mul (2 / Ω)
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [f₀]
    rw [Real.rpow_one, show -Ω⁻¹ * x ^ 2 = -(x ^ 2 / Ω) by ring]; ring
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := by
    have h1 : IntegrableOn
        (fun x : ℝ ↦ -(12 / Ω ^ 2) * (x ^ (1 : ℝ) * Real.exp (-Ω⁻¹ * x ^ 2))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := Ω⁻¹) (inv_pos.mpr hΩ)
        (by norm_num : (-1 : ℝ) < 1)).const_mul (-(12 / Ω ^ 2))
    have h3 : IntegrableOn
        (fun x : ℝ ↦ (8 / Ω ^ 3) * (x ^ (3 : ℝ) * Real.exp (-Ω⁻¹ * x ^ 2))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := Ω⁻¹) (inv_pos.mpr hΩ)
        (by norm_num : (-1 : ℝ) < 3)).const_mul (8 / Ω ^ 3)
    have hsum : IntegrableOn (fun x : ℝ ↦
        -(12 / Ω ^ 2) * (x ^ (1 : ℝ) * Real.exp (-Ω⁻¹ * x ^ 2)) +
        (8 / Ω ^ 3) * (x ^ (3 : ℝ) * Real.exp (-Ω⁻¹ * x ^ 2))) (Ioi 0) := h1.add h3
    refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [f₂]
    rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show -Ω⁻¹ * x ^ 2 = -(x ^ 2 / Ω) by ring]
    field_simp [hΩ.ne']; ring
  refine ⟨2 / Ω + ∫ x in Ioi (0 : ℝ), ‖f₂ x‖,
    add_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _), fun t ht ↦ ?_⟩
  let c : ℂ := Complex.I * (t : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hc2 : c ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]; rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hnorm_c2 : ‖c ^ 2‖ = t ^ 2 := by
    rw [hc2, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
  have hderiv_exp : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2 / Ω)))
        (-(2 * x / Ω) * Real.exp (-(x ^ 2 / Ω))) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / Ω)) (-(2 * x / Ω)) x := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
        simpa [pow_one] using hasDerivAt_pow 2 x
      exact (hsq.div_const Ω).fun_neg
    simpa [mul_comm] using h1.exp
  have hf₀_deriv : ∀ x : ℝ, HasDerivAt f₀ (f₁ x) x := fun x ↦ by
    have h := ((hasDerivAt_id x).const_mul (2 / Ω)).mul (hderiv_exp x)
    refine h.congr_deriv ?_
    dsimp only [f₁, id_eq]; field_simp [hΩ.ne']; ring
  have hf₁_deriv : ∀ x : ℝ, HasDerivAt f₁ (f₂ x) x := fun x ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
      simpa [pow_one] using hasDerivAt_pow 2 x
    have hpoly : HasDerivAt (fun u : ℝ ↦ (2 / Ω) * (1 - 2 * u ^ 2 / Ω))
        ((2 / Ω) * (-(2 * (2 * x) / Ω))) x := by
      have h1 := ((hsq.const_mul 2).div_const Ω).const_sub 1
      simpa using h1.const_mul (2 / Ω)
    refine (hpoly.mul (hderiv_exp x)).congr_deriv ?_
    dsimp only [f₂]; field_simp [hΩ.ne']; ring
  let F : ℝ → ℂ := fun x ↦
    Complex.exp (c * (x : ℂ)) * (((f₀ x : ℝ) : ℂ) / c - ((f₁ x : ℝ) : ℂ) / c ^ 2)
  let F' : ℝ → ℂ := fun x ↦
    Complex.exp (c * (x : ℂ)) * (((f₀ x : ℝ) : ℂ) - ((f₂ x : ℝ) : ℂ) / c ^ 2)
  have hF_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (F' x) x := fun x _ ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
        (c * Complex.exp (c * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_comm] using hlin.cexp
    have h0C : HasDerivAt (fun u : ℝ ↦ ((f₀ u : ℝ) : ℂ) / c) (((f₁ x : ℝ) : ℂ) / c) x :=
      ((hf₀_deriv x).ofReal_comp).div_const c
    have h1C : HasDerivAt (fun u : ℝ ↦ ((f₁ u : ℝ) : ℂ) / c ^ 2) (((f₂ x : ℝ) : ℂ) / c ^ 2) x :=
      ((hf₁_deriv x).ofReal_comp).div_const (c ^ 2)
    refine (hexp.mul (h0C.sub h1C)).congr_deriv ?_
    dsimp only [F', Pi.sub_apply]; field_simp [hc]; ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hf₀_lim : Tendsto f₀ atTop (𝓝 0) := by
      simpa [f₀, mul_assoc] using (tendsto_pow_mul_exp_neg_sq_div hΩ 1).const_mul (2 / Ω)
    have hf₁_lim : Tendsto f₁ atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / Ω))) atTop (𝓝 0) := by
        simpa using tendsto_pow_mul_exp_neg_sq_div hΩ 0
      have h2 := (tendsto_pow_mul_exp_neg_sq_div hΩ 2).const_mul (2 / Ω)
      have hsub := (h0.sub h2).const_mul (2 / Ω)
      simp only [sub_zero, mul_zero] at hsub
      exact hsub.congr fun x ↦ by dsimp only [f₁]; ring
    have hcoeff : Tendsto (fun x : ℝ ↦ ((f₀ x : ℝ) : ℂ) / c - ((f₁ x : ℝ) : ℂ) / c ^ 2)
        atTop (𝓝 0) := by
      have h1 := ((Complex.continuous_ofReal.tendsto 0).comp hf₀_lim).div_const c
      have h2 := ((Complex.continuous_ofReal.tendsto 0).comp hf₁_lim).div_const (c ^ 2)
      simpa using h1.sub h2
    refine squeeze_zero_norm (fun x ↦ ?_) (by simpa using hcoeff.norm)
    dsimp only [F]
    rw [norm_mul, show c * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
      dsimp only [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint_e0 :
      IntegrableOn (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) * ((f₀ x : ℝ) : ℂ)) (Ioi 0) := by
    refine hf₀_int.norm.mono'
      (((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ))).mul
        (Complex.continuous_ofReal.comp (by fun_prop : Continuous f₀))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, show c * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
      dsimp only [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hint_e2 :
      IntegrableOn (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) * ((f₂ x : ℝ) : ℂ)) (Ioi 0) := by
    refine hf₂_int.norm.mono'
      (((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ))).mul
        (Complex.continuous_ofReal.comp (by fun_prop : Continuous f₂))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, show c * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
      dsimp only [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hF'_int : IntegrableOn F' (Ioi 0) := by
    have hsub : IntegrableOn (fun x : ℝ ↦
        Complex.exp (c * (x : ℂ)) * ((f₀ x : ℝ) : ℂ) -
        (Complex.exp (c * (x : ℂ)) * ((f₂ x : ℝ) : ℂ)) / c ^ 2) (Ioi 0) :=
      hint_e0.sub (hint_e2.div_const (c ^ 2))
    refine hsub.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [F']; ring
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF'_int hF_lim
  have hF0 : F 0 = -(((2 / Ω : ℝ) : ℂ) / c ^ 2) := by
    dsimp only [F, f₀, f₁]; simp
  have hsplit : ∫ x in Ioi (0 : ℝ), F' x =
      (∫ x in Ioi (0 : ℝ), Complex.exp (c * (x : ℂ)) * ((f₀ x : ℝ) : ℂ)) -
      (∫ x in Ioi (0 : ℝ), Complex.exp (c * (x : ℂ)) * ((f₂ x : ℝ) : ℂ)) / c ^ 2 := by
    have hcongr : ∫ x in Ioi (0 : ℝ), F' x =
        ∫ x in Ioi (0 : ℝ), (Complex.exp (c * (x : ℂ)) * ((f₀ x : ℝ) : ℂ) -
          (Complex.exp (c * (x : ℂ)) * ((f₂ x : ℝ) : ℂ)) / c ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [F']; ring
    rw [hcongr, integral_sub hint_e0 (hint_e2.div_const _), integral_div]
  have hcf_eq : nakagamiCharFun 1 Ω t =
      ∫ x in Ioi (0 : ℝ), Complex.exp (c * (x : ℂ)) * ((f₀ x : ℝ) : ℂ) := by
    rw [← charFun_nakagamiMeasure_eq_kummerM one_pos hΩ t, charFun_apply_real,
      TauCeti.Probability.nakagamiMeasure_eq_withDensity 1 Ω,
      integral_withDensity_eq_integral_toReal_smul (TauCeti.Probability.measurable_nakagamiPDF 1 Ω)
        (ae_of_all _ fun x ↦ by simp [TauCeti.Probability.nakagamiPDF_eq_ofReal]),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.toReal_nakagamiPDF, Complex.real_smul]
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, TauCeti.Probability.nakagamiPDFReal_of_pos one_pos hΩ hx]
      dsimp only [f₀, c]
      have hpow : x ^ (2 * (1 : ℝ) - 1) = x := by norm_num
      have h1 : (1 / Ω) ^ (1 : ℝ) = 1 / Ω := Real.rpow_one _
      rw [Real.Gamma_one, hpow, h1]
      have harg1 : (t : ℂ) * (x : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) := by ring
      have harg2 : -(1 / Ω * x ^ 2) = -(x ^ 2 / Ω) := by ring
      rw [harg1, harg2]; push_cast; ring
    · rw [Set.indicator_of_notMem hx,
        TauCeti.Probability.nakagamiPDFReal_of_nonpos (not_lt.mp hx),
        Complex.ofReal_zero, zero_mul]
  have heq : nakagamiCharFun 1 Ω t =
      (((2 / Ω : ℝ) : ℂ) + ∫ x in Ioi (0 : ℝ), Complex.exp (c * (x : ℂ)) * ((f₂ x : ℝ) : ℂ)) /
        c ^ 2 := by
    rw [hcf_eq]
    rw [hsplit, hF0, zero_sub, neg_neg] at hibp
    have := eq_add_of_sub_eq hibp
    rw [this, add_div]
  rw [heq, norm_div, hnorm_c2]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
  calc ‖((2 / Ω : ℝ) : ℂ) + ∫ x in Ioi (0 : ℝ), Complex.exp (c * (x : ℂ)) * ((f₂ x : ℝ) : ℂ)‖
      ≤ ‖((2 / Ω : ℝ) : ℂ)‖ +
          ‖∫ x in Ioi (0 : ℝ), Complex.exp (c * (x : ℂ)) * ((f₂ x : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 2 / Ω + ∫ x in Ioi (0 : ℝ), ‖f₂ x‖ := by
        gcongr
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · refine norm_integral_le_of_norm_le hf₂_int.norm (ae_of_all _ fun x ↦ ?_)
          rw [norm_mul, show c * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
            dsimp only [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real]

/-- Global Lebesgue integrability of the Rayleigh ($m = 1$) characteristic function
`nakagamiCharFun 1 Ω` on `ℝ` for every $\Omega > 0$. -/
theorem integrable_nakagamiCharFun_one {Ω : ℝ} (hΩ : 0 < Ω) :
    Integrable (nakagamiCharFun 1 Ω) := by
  obtain ⟨C, hC, hdecay⟩ := norm_nakagamiCharFun_one_le_div_sq hΩ
  have hIoi : IntegrableOn (nakagamiCharFun 1 Ω) (Ioi 1) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul C
    refine hrpow.mono' (continuous_nakagamiCharFun 1 Ω).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hpos : 0 < t := zero_lt_one.trans ht
    rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv]
    exact hdecay t hpos.ne'
  have hIio : IntegrableOn (nakagamiCharFun 1 Ω) (Set.Iio (-1)) := by
    have hneg : IntegrableOn (fun t : ℝ ↦ C * (-t) ^ (-2 : ℝ)) (Set.Iio (-1)) := by
      have h1 : IntegrableOn (fun u : ℝ ↦ C * u ^ (-2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul C
      have hpre : (Neg.neg ⁻¹' Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
        ext t; simp [lt_neg]
      simpa [hpre] using h1.comp_neg
    refine hneg.mono' (continuous_nakagamiCharFun 1 Ω).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t (ht : t < -1)
    have hneg_pos : 0 < -t := by linarith
    have ht_ne : t ≠ 0 := by linarith
    rw [Real.rpow_neg hneg_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      neg_sq, ← div_eq_mul_inv]
    exact hdecay t ht_ne
  have hIcc : IntegrableOn (nakagamiCharFun 1 Ω) (Icc (-1) 1) :=
    (continuous_nakagamiCharFun 1 Ω).continuousOn.integrableOn_compact isCompact_Icc
  have huniv : (univ : Set ℝ) = (Set.Iio (-1) ∪ Set.Icc (-1) 1) ∪ Set.Ioi 1 := by
    ext t; simp only [mem_univ, mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : t < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ 1
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [← integrableOn_univ, huniv]
  exact (hIio.union hIcc).union hIoi

/-- Global Lebesgue integrability of `opsJointCharFun` for ANY finite RIS `s` and any positive
fading parameters whenever the direct link is Rayleigh ($m_{h_d} = 1$). -/
theorem integrable_opsJointCharFun_rayleighDirect {ι : Type*} (s : Finset ι)
    {mH mG ΩH ΩG : ι → ℝ} {ΩHd : ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n) (hΩHd : 0 < ΩHd) :
    Integrable (opsJointCharFun s mH mG ΩH ΩG 1 ΩHd) := by
  have hprod_cont : Continuous fun t : ℝ ↦
      ∏ n ∈ s, doubleNakagamiCharFun (mH n) (mG n) (ΩH n) (ΩG n) t := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (continuous_doubleNakagamiCharFun (hmH a (mem_insert_self a t))
          (hmG a (mem_insert_self a t)) (hΩH a (mem_insert_self a t))
          (hΩG a (mem_insert_self a t))).mul
        (ih (fun n hn ↦ hmH n (mem_insert_of_mem hn)) (fun n hn ↦ hmG n (mem_insert_of_mem hn))
          (fun n hn ↦ hΩH n (mem_insert_of_mem hn)) (fun n hn ↦ hΩG n (mem_insert_of_mem hn)))
  have hcont : Continuous (opsJointCharFun s mH mG ΩH ΩG 1 ΩHd) := by
    rw [show opsJointCharFun s mH mG ΩH ΩG 1 ΩHd = fun t ↦ nakagamiCharFun 1 ΩHd t *
        ∏ n ∈ s, doubleNakagamiCharFun (mH n) (mG n) (ΩH n) (ΩG n) t from
      funext (opsJointCharFun_def s mH mG ΩH ΩG 1 ΩHd)]
    exact (continuous_nakagamiCharFun 1 ΩHd).mul hprod_cont
  refine (integrable_nakagamiCharFun_one hΩHd).norm.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [opsJointCharFun_def, norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun n _ ↦ norm_nonneg _) fun n hn ↦
    norm_doubleNakagamiCharFun_le_one (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn) t

/-- Unconditional Eq. (9) Gil-Pelaez CDF inversion for any RIS with a Rayleigh ($m_{h_d} = 1$)
direct link: requires zero external integrability or continuity-point hypotheses. -/
theorem cdf_opsSNR_rayleighDirect_eq_opsGilPelaezCDF {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ} {Hd : Ω₀ → ℝ} {ΩHd : ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure 1 ΩHd) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    (hindep_Hd : IndepFun (fun ω ↦ ∑ n ∈ s, H n ω * G n ω) Hd P) :
    cdf (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (Hd ω))) γ =
      opsGilPelaezCDF (opsJointCharFun s mH mG ΩH ΩG 1 ΩHd) ρ γ :=
  cdf_opsSNR_eq_opsGilPelaezCDF_of_integrable s hρ hγ hmH hmG hΩH hΩG one_pos hΩHd hH hG hHd
    hindepHG hindep_elem hindep_Hd
    (integrable_opsJointCharFun_rayleighDirect s hmH hmG hΩH hΩG hΩHd)

/-- Concrete non-vacuous witness on a 2-element RIS (`s = Finset.univ : Finset (Fin 2)`,
$m_{h_n} = 1, m_{g_n} = 2, \Omega_{h_n} = \Omega_{g_n} = 1$, Rayleigh direct link
$m_{h_d} = 1, \Omega_{h_d} = 1$, $\rho = 1$): the product probability space satisfies all Nakagami
law, independence, integrability, and Eq. (9) Gil-Pelaez inversion conclusions for every
$\gamma \ge 0$. -/
theorem exists_opsSNR_gilPelaez_witness :
    ∃ (P : Measure (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ)) (_ : IsProbabilityMeasure P)
      (H G : Fin 2 → (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ)
      (Hd : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ),
      (∀ n : Fin 2, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure 1 1) P) ∧
      (∀ n : Fin 2, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure 2 1) P) ∧
      HasLaw Hd (TauCeti.Probability.nakagamiMeasure 1 1) P ∧
      (∀ n : Fin 2, IndepFun (H n) (G n) P) ∧
      iIndepFun (fun n ω ↦ H n ω * G n ω) P ∧
      IndepFun (fun ω ↦ ∑ n ∈ (Finset.univ : Finset (Fin 2)), H n ω * G n ω) Hd P ∧
      ∀ γ : ℝ, 0 ≤ γ →
        cdf (P.map (fun ω ↦ opsSNR (Finset.univ : Finset (Fin 2)) 1
            (fun n ↦ H n ω) (fun n ↦ G n ω) (Hd ω))) γ =
          opsGilPelaezCDF (opsJointCharFun (Finset.univ : Finset (Fin 2))
            (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 1) 1 γ := by
  let μ1 := TauCeti.Probability.nakagamiMeasure 1 1
  let μ2 := TauCeti.Probability.nakagamiMeasure 2 1
  have : IsProbabilityMeasure μ1 :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure one_pos one_pos
  have : IsProbabilityMeasure μ2 :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure two_pos one_pos
  let μ12 : Measure (ℝ × ℝ) := μ1.prod μ2
  let μ12sq : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := μ12.prod μ12
  let P : Measure (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) := μ12sq.prod μ1
  let H : Fin 2 → (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ := fun n p ↦ if n = 0 then p.1.1.1 else p.1.2.1
  let G : Fin 2 → (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ := fun n p ↦ if n = 0 then p.1.1.2 else p.1.2.2
  let Hd : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ := fun p ↦ p.2
  have hfst : MeasurePreserving
      (Prod.fst : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) P μ12sq :=
    MeasureTheory.measurePreserving_fst
  have hfst1 : MeasurePreserving (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) μ12sq μ12 :=
    MeasureTheory.measurePreserving_fst
  have hsnd1 : MeasurePreserving (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) μ12sq μ12 :=
    MeasureTheory.measurePreserving_snd
  have hp0 : MeasurePreserving (fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) ↦ p.1.1) P μ12 :=
    hfst1.comp hfst
  have hp1 : MeasurePreserving (fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) ↦ p.1.2) P μ12 :=
    hsnd1.comp hfst
  have hH0 : HasLaw (H 0) μ1 P := (MeasureTheory.measurePreserving_fst.comp hp0).hasLaw
  have hH1 : HasLaw (H 1) μ1 P := (MeasureTheory.measurePreserving_fst.comp hp1).hasLaw
  have hG0 : HasLaw (G 0) μ2 P := (MeasureTheory.measurePreserving_snd.comp hp0).hasLaw
  have hG1 : HasLaw (G 1) μ2 P := (MeasureTheory.measurePreserving_snd.comp hp1).hasLaw
  have hH : ∀ n : Fin 2, HasLaw (H n) μ1 P := fun n ↦ by fin_cases n <;> assumption
  have hG : ∀ n : Fin 2, HasLaw (G n) μ2 P := fun n ↦ by fin_cases n <;> assumption
  have hHd : HasLaw Hd μ1 P := MeasureTheory.measurePreserving_snd.hasLaw
  have hind0 : IndepFun (H 0) (G 0) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hH0.aemeasurable hG0.aemeasurable,
      hH0.map_eq, hG0.map_eq]
    simpa [H, G] using hp0.map_eq
  have hind1 : IndepFun (H 1) (G 1) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hH1.aemeasurable hG1.aemeasurable,
      hH1.map_eq, hG1.map_eq]
    simpa [H, G] using hp1.map_eq
  have hindHG : ∀ n : Fin 2, IndepFun (H n) (G n) P := fun n ↦ by fin_cases n <;> assumption
  have hind01 : IndepFun (fun ω ↦ H 0 ω * G 0 ω) (fun ω ↦ H 1 ω * G 1 ω) P := by
    let f0 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦ x.1.1 * x.1.2
    let f1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦ x.2.1 * x.2.2
    have hf0 : Measurable f0 :=
      (measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst)
    have hf1 : Measurable f1 :=
      (measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd)
    have h_sq : IndepFun f0 f1 μ12sq :=
      ProbabilityTheory.indepFun_prod (μ := μ12) (ν := μ12)
        (measurable_fst.mul measurable_snd) (measurable_fst.mul measurable_snd)
    rw [indepFun_iff_map_prod_eq_prod_map_map hf0.aemeasurable hf1.aemeasurable] at h_sq
    have hm0 : Measurable (fun ω ↦ H 0 ω * G 0 ω) :=
      hf0.comp measurable_fst
    have hm1 : Measurable (fun ω ↦ H 1 ω * G 1 ω) :=
      hf1.comp measurable_fst
    rw [indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable]
    have hL : Measure.map (fun ω ↦ (H 0 ω * G 0 ω, H 1 ω * G 1 ω)) P =
        Measure.map (fun x ↦ (f0 x, f1 x)) μ12sq := by
      rw [← hfst.map_eq, Measure.map_map (hf0.prodMk hf1) measurable_fst]
      rfl
    have hR0 : Measure.map (fun ω ↦ H 0 ω * G 0 ω) P = Measure.map f0 μ12sq := by
      rw [← hfst.map_eq, Measure.map_map hf0 measurable_fst]
      rfl
    have hR1 : Measure.map (fun ω ↦ H 1 ω * G 1 ω) P = Measure.map f1 μ12sq := by
      rw [← hfst.map_eq, Measure.map_map hf1 measurable_fst]
      rfl
    rw [hL, hR0, hR1, h_sq]
  have hiIndep : iIndepFun (fun n ω ↦ H n ω * G n ω) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let X : Fin 2 → (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) → ℝ := fun n ω ↦ H n ω * G n ω
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1]
      rw [hS, show (⋂ i ∈ ({0, 1} : Finset (Fin 2)), X i ⁻¹' sets i) =
          X 0 ⁻¹' sets 0 ∩ X 1 ⁻¹' sets 1 by ext ω; simp, Finset.prod_pair (by decide)]
      exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind01)
        (sets 0) (sets 1) (hsets 0 h0) (hsets 1 h1)
    · rw [show S = {0} from Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1]]; simp
    · rw [show S = {1} from Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1]]; simp
    · rw [show S = ∅ from Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1]]
      simp [measure_univ]
  have hindHd : IndepFun (fun ω ↦ ∑ n ∈ (Finset.univ : Finset (Fin 2)), H n ω * G n ω) Hd P := by
    have hsum_eq : (fun ω ↦ ∑ n ∈ (Finset.univ : Finset (Fin 2)), H n ω * G n ω) =
        (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.1 * x.1.2 + x.2.1 * x.2.2) ∘ Prod.fst := by
      ext ω; simp [Fin.sum_univ_two, H, G]
    rw [hsum_eq]
    exact ProbabilityTheory.indepFun_prod
      ((measurable_fst.comp measurable_fst |>.mul (measurable_snd.comp measurable_fst)).add
        (measurable_fst.comp measurable_snd |>.mul (measurable_snd.comp measurable_snd)))
      measurable_id
  refine ⟨P, inferInstance, H, G, Hd, hH, hG, hHd, hindHG, hiIndep, hindHd, fun γ hγ ↦ ?_⟩
  exact cdf_opsSNR_rayleighDirect_eq_opsGilPelaezCDF Finset.univ one_pos hγ
    (fun _ _ ↦ one_pos) (fun _ _ ↦ two_pos) (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos) one_pos
    (fun n _ ↦ hH n) (fun n _ ↦ hG n) hHd
    (fun n _ ↦ hindHG n) hiIndep hindHd

end

end Papers.arxiv_2309_11893
