module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kryzhniy,
   "Exponential relaxation data analysis by parametrized regularization of
   severely ill-posed Fredholm integral equations of the first kind",
   arXiv:2307.05878 (v3), https://arxiv.org/abs/2307.05878v3.
   Original paper copyright (c) 2023 Vladimir V. Kryzhniy, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2307_05878.FredholmOperators
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Distributions.LogNormal.Continuity

/-!
# Analytical Laplace Inversion Pair and Multi-Peak Log-Normal Relaxation Examples

Continuous analytical test models and benchmark relaxation distributions from Section 4 of
Vladimir V. Kryzhniy, *Exponential relaxation data analysis by parametrized regularization of
severely ill-posed Fredholm integral equations of the first kind* (`arXiv:2307.05878v3`):

1. **Analytical Lévy Laplace transform pair** (`kryzhniyLevyPreimage`): the exact pre-image
   $f(t) = \frac{1}{2t\sqrt{2\pi t}} \exp(-1/(8t))$ on $(0, \infty)$, its identification with
   `TauCeti.Probability.levyPDFReal 0 (1 / 4)`, unit total mass, and exact Laplace transform
   $\int_0^\infty e^{-st} f(t)\,\mathrm{d}t = \exp(-\sqrt{s/2})$ for $s \ge 0$.
2. **Literal printed formula in Eq. (12)** (`literalLogNormalEq13`): algebraic power-law
   reduction $f_{\mathrm{lit}}(t; S, \theta) = \frac{\theta^{-1/(2S)}}{\sqrt{2\pi S}}\,
   t^{1/(2S)-1}$ on $(0, \infty)$ and refutation of the stated unimodal, probability-density, and
   Dirac-limit properties under $S > 1$ and $\theta > 0$.
3. **Precision-parametrized log-normal density and multi-peak mixtures** (`logNormalPrecisionPDF`,
   `logNormalMode`, `logNormalMixture`): bridge to `TauCeti.Probability.logNormalPDFReal` at
   log-mean $\log \theta$ and log-variance $S^{-1}$, unique global mode
   $t_{\max} = \theta e^{-1/S} \to \theta$, weak convergence to $\delta_\theta$ as $S \to \infty$,
   linearity and strict positivity under `laplaceRelaxationOp` and `nmrRelaxationOp`, and the four
   concrete benchmark mixtures (`fig2LaplaceMixture`, `fig3LaplaceMixture`, `fig4NmrMixture`,
   `fig5NmrMixture`).

## Main declarations

* `kryzhniyLevyPreimage`,
  `kryzhniyLevyPreimage_eq_levyPDFReal`,
  `integrableOn_kryzhniyLevyPreimage`,
  `integral_kryzhniyLevyPreimage_eq_one`,
  `laplaceRelaxationOp_kryzhniyLevyPreimage`: analytical Lévy pre-image and its
  closed-form Laplace transform $\exp(-\sqrt{s/2})$ on $[0, \infty)$.
* `literalLogNormalEq13`, `literalLogNormalEq13_eq_rpow`,
  `strictAntiOn_literalLogNormalEq13`,
  `not_exists_isMaxOn_literalLogNormalEq13`,
  `not_integrableOn_literalLogNormalEq13`,
  `dirac_real_Ioo_eq_one`,
  `tendsto_integral_literalLogNormalEq13_Ioo_zero`: analysis of the literal
  printed expression in Eq. (12) for $S > 1$ and $\theta > 0$.
* `logNormalPrecisionPDF`,
  `logNormalPrecisionPDF_eq_logNormalPDFReal`,
  `integrableOn_logNormalPrecisionPDF`,
  `integral_logNormalPrecisionPDF_eq_one`,
  `logNormalMode`, `logNormalPrecisionPDF_lt_mode_of_ne`,
  `isMaxOn_logNormalPrecisionPDF_mode`,
  `logNormalMode_mem_Ioo_of_one_lt`,
  `abs_logNormalMode_sub_lt`, `tendsto_logNormalMode_atTop`,
  `tendsto_logNormalPrecisionMeasure_atTop_dirac`,
  `tendsto_integral_logNormalPrecisionPDF_mul_bcf`: precision-parametrized
  log-normal density, unique mode near $\theta$, and weak Dirac concentration as $S \to \infty$.
* `logNormalMixture`, `integrableOn_logNormalMixture`,
  `integral_logNormalMixture_eq_sum`,
  `laplaceRelaxationOp_logNormalMixture`,
  `nmrRelaxationOp_logNormalMixture`,
  `laplaceRelaxationOp_logNormalMixture_pos`,
  `nmrRelaxationOp_logNormalMixture_pos`,
  `fig2LaplaceMixture`, `fig3LaplaceMixture`,
  `fig4NmrMixture`, `fig5NmrMixture`: multi-peak log-normal
  mixtures and benchmark parameter configurations.

## Source correspondence

* Section 4, Figure 1 (`kryzhniy_ArXiv_v3.tex`, lines 148--155):
  `kryzhniyLevyPreimage`,
  `kryzhniyLevyPreimage_eq_levyPDFReal`,
  `kryzhniyLevyPreimage_pos`, `kryzhniyLevyPreimage_nonneg`,
  `integrableOn_kryzhniyLevyPreimage`,
  `integral_kryzhniyLevyPreimage_eq_one`,
  `laplaceRelaxationOp_kryzhniyLevyPreimage`.
* Section 4, Eq. (12) literal printed formula (`kryzhniy_ArXiv_v3.tex`, lines 166--171):
  `literalLogNormalEq13`, `literalLogNormalEq13_eq_rpow`,
  `strictAntiOn_literalLogNormalEq13`,
  `not_exists_isMaxOn_literalLogNormalEq13`,
  `not_integrableOn_literalLogNormalEq13`,
  `dirac_real_Ioo_eq_one`,
  `tendsto_integral_literalLogNormalEq13_Ioo_zero`.
* Section 4, Eqs. (11)--(12) precision-parametrized log-normal model
  (`kryzhniy_ArXiv_v3.tex`, lines 157--171): `logNormalPrecisionPDF`,
  `logNormalPrecisionPDF_eq_logNormalPDFReal`,
  `integrableOn_logNormalPrecisionPDF`,
  `integral_logNormalPrecisionPDF_eq_one`, `logNormalMode`,
  `logNormalPrecisionPDF_lt_mode_of_ne`,
  `isMaxOn_logNormalPrecisionPDF_mode`,
  `isMaxOn_logNormalPrecisionPDF_univ`,
  `logNormalMode_mem_Ioo_of_one_lt`,
  `abs_logNormalMode_sub_lt`, `tendsto_logNormalMode_atTop`,
  `tendsto_logNormalPrecisionMeasure_atTop_dirac`,
  `tendsto_integral_logNormalPrecisionPDF_mul_bcf`,
  `logNormalMixture`, `integrableOn_logNormalMixture`,
  `integral_logNormalMixture_eq_sum`,
  `laplaceRelaxationOp_logNormalMixture`,
  `nmrRelaxationOp_logNormalMixture`,
  `laplaceRelaxationOp_logNormalMixture_pos`,
  `nmrRelaxationOp_logNormalMixture_pos`.
* Section 4, Figures 2--5
  (`kryzhniy_ArXiv_v3.tex`, lines 175--212): `fig2LaplaceMixture`,
  `fig3LaplaceMixture`, `fig4NmrMixture`,
  `fig5NmrMixture` and their positivity, total-mass, and transform lemmas.

## Formalization Notes

* Section 4, Equation (12) (`kryzhniy_ArXiv_v3.tex`, lines 166--171): the printed
  formula $f(t; S, \theta) = \frac{1}{t\sqrt{2\pi S}}
  \exp\bigl(\frac{\log t - \log \theta}{2S}\bigr)$
  contains a typographical discrepancy relative to the precision-parametrized log-normal density
  with precision $S = \sigma^{-2} > 0$ and median scale $\theta > 0$. For every $S > 1$ and
  $\theta > 0$, the literal formula simplifies on $(0, \infty)$ to the power law
  $\frac{\theta^{-1/(2S)}}{\sqrt{2\pi S}}\, t^{1/(2S)-1}$, which is strictly decreasing on
  $(0, \infty)$ (hence has no maximum near $\theta$), is non-integrable on $(0, \infty)$, and has
  integral tending to $0$ on every bounded open interval $(a, b) \ni \theta$ as $S \to \infty$
  (`strictAntiOn_literalLogNormalEq13`, `not_exists_isMaxOn_literalLogNormalEq13`,
  `not_integrableOn_literalLogNormalEq13`, `tendsto_integral_literalLogNormalEq13_Ioo_zero`).
  Restoring the precision-parametrized log-normal density
  $f(t; S, \theta) = \frac{\sqrt{S/(2\pi)}}{t} \exp\bigl(-\frac{S}{2}(\log t - \log \theta)^2\bigr)$
  (`logNormalPrecisionPDF`, matching `TauCeti.Probability.logNormalPDFReal (log θ) S⁻¹`) recovers a
  normalized density on $(0, \infty)$ with unique global mode
  $t_{\max} = \theta e^{-1/S} \approx \theta$ and weak convergence to $\delta(t - \theta)$ as
  $S \to \infty$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_05878

/-! ### 1. Analytical Lévy Laplace Transform Pair -/

section LevyLaplacePair

/-- Analytical pre-image density
$f(t) = \frac{1}{2t\sqrt{2\pi t}}\exp(-1/(8t))$ for $t > 0$ (and $0$ for $t \le 0$) whose Laplace
transform on $[0, \infty)$ is $\exp(-\sqrt{s/2})$. -/
@[expose] noncomputable def kryzhniyLevyPreimage (t : ℝ) : ℝ :=
  if 0 < t then 1 / (2 * t * Real.sqrt (2 * Real.pi * t)) * Real.exp (-1 / (8 * t)) else 0
theorem kryzhniyLevyPreimage_def (t : ℝ) :
    kryzhniyLevyPreimage t =
      if 0 < t then 1 / (2 * t * Real.sqrt (2 * Real.pi * t)) * Real.exp (-1 / (8 * t)) else 0 :=
  rfl
@[simp, grind =] theorem kryzhniyLevyPreimage_of_pos {t : ℝ} (ht : 0 < t) :
    kryzhniyLevyPreimage t =
      1 / (2 * t * Real.sqrt (2 * Real.pi * t)) * Real.exp (-1 / (8 * t)) := by
  simp [kryzhniyLevyPreimage_def, ht]
@[simp, grind =] theorem kryzhniyLevyPreimage_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    kryzhniyLevyPreimage t = 0 := by simp [kryzhniyLevyPreimage_def, not_lt.mpr ht]

/-- Pointwise identification of `kryzhniyLevyPreimage` with the Lévy probability density
`TauCeti.Probability.levyPDFReal 0 (1 / 4)` of location $0$ and scale $1/4$. -/
theorem kryzhniyLevyPreimage_eq_levyPDFReal (t : ℝ) :
    kryzhniyLevyPreimage t = TauCeti.Probability.levyPDFReal 0 (1 / 4) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [kryzhniyLevyPreimage_of_nonpos ht, TauCeti.Probability.levyPDFReal_of_le ht]
  · rw [kryzhniyLevyPreimage_of_pos ht, TauCeti.Probability.levyPDFReal_of_lt ht, sub_zero]
    have hsqrt_c : Real.sqrt ((1 / 4 : ℝ) / (2 * Real.pi)) = 1 / (2 * Real.sqrt (2 * Real.pi)) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1 / 4),
        show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    have hrpow : t ^ (-(3 / 2 : ℝ)) = 1 / (t * Real.sqrt t) := by
      rw [Real.rpow_neg ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    have hsqrt_mul : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t :=
      Real.sqrt_mul (by positivity) t
    have hexp : -(1 / 4 : ℝ) / (2 * t) = -1 / (8 * t) := by ring
    rw [hsqrt_c, hrpow, hsqrt_mul, hexp]
    ring

/-- Strict positivity of `kryzhniyLevyPreimage` on $(0, \infty)$. -/
theorem kryzhniyLevyPreimage_pos {t : ℝ} (ht : 0 < t) : 0 < kryzhniyLevyPreimage t := by
  rw [kryzhniyLevyPreimage_of_pos ht]
  positivity

/-- Nonnegativity of `kryzhniyLevyPreimage` on $\mathbb{R}$. -/
theorem kryzhniyLevyPreimage_nonneg (t : ℝ) : 0 ≤ kryzhniyLevyPreimage t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [kryzhniyLevyPreimage_of_nonpos ht]
  · exact (kryzhniyLevyPreimage_pos ht).le

private lemma integrable_kryzhniyLevyPreimage : Integrable kryzhniyLevyPreimage volume := by
  have hint : Integrable (fun x ↦ (TauCeti.Probability.levyPDF 0 (1 / 4) x).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top
      (TauCeti.Probability.measurable_levyPDF 0 (1 / 4)).aemeasurable
      (by
        rw [TauCeti.Probability.lintegral_levyPDF_eq_one (by norm_num : (0 : ℝ) < 1 / 4) 0]
        exact ENNReal.one_ne_top)
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_levyPDF, ← kryzhniyLevyPreimage_eq_levyPDFReal]

/-- Integrability of `kryzhniyLevyPreimage` on $(0, \infty)$. -/
theorem integrableOn_kryzhniyLevyPreimage :
    IntegrableOn kryzhniyLevyPreimage (Set.Ioi 0) volume :=
  integrable_kryzhniyLevyPreimage.integrableOn

/-- Total mass identity $\int_0^\infty \mathrm{kryzhniyLevyPreimage}(t)\,\mathrm{d}t = 1$. -/
theorem integral_kryzhniyLevyPreimage_eq_one :
    ∫ t in Set.Ioi (0 : ℝ), kryzhniyLevyPreimage t = 1 := by
  rw [← integral_indicator measurableSet_Ioi]
  have hind : (Set.Ioi (0 : ℝ)).indicator kryzhniyLevyPreimage =
      TauCeti.Probability.levyPDFReal 0 (1 / 4) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · rw [Set.indicator_of_notMem (not_lt.mpr ht), TauCeti.Probability.levyPDFReal_of_le ht]
    · rw [Set.indicator_of_mem ht, kryzhniyLevyPreimage_eq_levyPDFReal]
  rw [hind]
  exact TauCeti.Probability.integral_levyPDFReal_eq_one (by norm_num : (0 : ℝ) < 1 / 4) 0

/-- Exact Laplace transform pair: for every $s \ge 0$,
$\int_0^\infty e^{-st}\, \mathrm{kryzhniyLevyPreimage}(t)\,\mathrm{d}t = \exp(-\sqrt{s/2})$. -/
theorem laplaceRelaxationOp_kryzhniyLevyPreimage {s : ℝ} (hs : 0 ≤ s) :
    laplaceRelaxationOp kryzhniyLevyPreimage s = Real.exp (-Real.sqrt (s / 2)) := by
  have hmgf := TauCeti.Probability.mgf_id_levyMeasure
    (by norm_num : (0 : ℝ) < 1 / 4) 0 (neg_nonpos.mpr hs)
  have harg : (0 : ℝ) * (-s) - Real.sqrt (-2 * (1 / 4 : ℝ) * (-s)) = -Real.sqrt (s / 2) := by
    rw [zero_mul, zero_sub]
    congr 2
    ring
  rw [harg] at hmgf
  rw [← hmgf, ProbabilityTheory.mgf, TauCeti.Probability.levyMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_levyPDF 0 (1 / 4))
      (ae_of_all _ fun _ ↦ by
        rw [TauCeti.Probability.levyPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top),
    laplaceRelaxationOp_def, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  simp only [TauCeti.Probability.toReal_levyPDF, id_eq, smul_eq_mul]
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.indicator_of_notMem (not_lt.mpr ht), TauCeti.Probability.levyPDFReal_of_le ht, zero_mul]
  · rw [Set.indicator_of_mem ht, ← kryzhniyLevyPreimage_eq_levyPDFReal, mul_comm]

end LevyLaplacePair

/-! ### 2. Literal Printed Formula in Eq. (12) and Counterexample Properties -/

section LiteralLogNormalEq13

/-- The literal printed expression
$f_{\mathrm{lit}}(t; S, \theta) = \frac{1}{t\sqrt{2\pi S}}
\exp\bigl(\frac{\log t - \log\theta}{2S}\bigr)$. -/
@[expose] noncomputable def literalLogNormalEq13 (S θ t : ℝ) : ℝ :=
  1 / (t * Real.sqrt (2 * Real.pi * S)) * Real.exp ((Real.log t - Real.log θ) / (2 * S))

theorem literalLogNormalEq13_def (S θ t : ℝ) :
    literalLogNormalEq13 S θ t =
      1 / (t * Real.sqrt (2 * Real.pi * S)) * Real.exp ((Real.log t - Real.log θ) / (2 * S)) :=
  rfl

/-- Power-law simplification of `literalLogNormalEq13` on $(0, \infty)$ for $\theta > 0$:
$f_{\mathrm{lit}}(t; S, \theta) = \frac{\theta^{-1/(2S)}}{\sqrt{2\pi S}}\, t^{1/(2S) - 1}$. -/
theorem literalLogNormalEq13_eq_rpow (S : ℝ) {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    literalLogNormalEq13 S θ t =
      (θ ^ (-(1 / (2 * S))) / Real.sqrt (2 * Real.pi * S)) * t ^ (1 / (2 * S) - 1) := by
  rw [literalLogNormalEq13_def]
  have hexp_split : (Real.log t - Real.log θ) / (2 * S) =
      Real.log t * (1 / (2 * S)) + Real.log θ * (-(1 / (2 * S))) := by ring
  rw [hexp_split, Real.exp_add, ← Real.rpow_def_of_pos ht, ← Real.rpow_def_of_pos hθ,
    sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  ring

/-- For $S > 1$ and $\theta > 0$, `literalLogNormalEq13 S θ` is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_literalLogNormalEq13 {S θ : ℝ} (hS : 1 < S) (hθ : 0 < θ) :
    StrictAntiOn (literalLogNormalEq13 S θ) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁_pos : 0 < t₁ := Set.mem_Ioi.mp ht₁
  have ht₂_pos : 0 < t₂ := Set.mem_Ioi.mp ht₂
  have hS_pos : 0 < S := zero_lt_one.trans hS
  rw [literalLogNormalEq13_eq_rpow S hθ ht₁_pos, literalLogNormalEq13_eq_rpow S hθ ht₂_pos]
  have hc_pos : 0 < θ ^ (-(1 / (2 * S))) / Real.sqrt (2 * Real.pi * S) :=
    div_pos (Real.rpow_pos_of_pos hθ _) (Real.sqrt_pos.mpr (by positivity))
  have hexp_neg : 1 / (2 * S) - 1 < 0 := by
    have hdiv_lt : 1 / (2 * S) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ht₁_pos hlt hexp_neg) hc_pos

/-- For $S > 1$ and $\theta > 0$, `literalLogNormalEq13 S θ` attains no maximum anywhere on
$(0, \infty)$. -/
theorem not_exists_isMaxOn_literalLogNormalEq13 {S θ : ℝ} (hS : 1 < S) (hθ : 0 < θ) :
    ¬ ∃ t₀ ∈ Set.Ioi (0 : ℝ), IsMaxOn (literalLogNormalEq13 S θ) (Set.Ioi 0) t₀ := by
  rintro ⟨t₀, ht₀, hmax⟩
  have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
  have hhalf_mem : t₀ / 2 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (half_pos ht₀_pos)
  have hlt := strictAntiOn_literalLogNormalEq13 hS hθ hhalf_mem ht₀ (half_lt_self ht₀_pos)
  exact not_le_of_gt hlt (hmax hhalf_mem)

/-- For $S > 1$ and $\theta > 0$, `literalLogNormalEq13 S θ` is not integrable with respect to
Lebesgue measure on $(0, \infty)$. -/
theorem not_integrableOn_literalLogNormalEq13 {S θ : ℝ} (hS : 1 < S) (hθ : 0 < θ) :
    ¬ IntegrableOn (literalLogNormalEq13 S θ) (Set.Ioi 0) volume := by
  intro hint
  have hS_pos : 0 < S := zero_lt_one.trans hS
  let c : ℝ := θ ^ (-(1 / (2 * S))) / Real.sqrt (2 * Real.pi * S)
  have hc_ne : c ≠ 0 := (div_pos (Real.rpow_pos_of_pos hθ _)
    (Real.sqrt_pos.mpr (by positivity))).ne'
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (2 * S) - 1)) (Set.Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hint.const_mul c⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
    rw [literalLogNormalEq13_eq_rpow S hθ (Set.mem_Ioi.mp ht), inv_mul_cancel_left₀ hc_ne]
  exact not_integrableOn_Ioi_rpow (1 / (2 * S) - 1) hrpow

/-- The Dirac measure at $\theta$ assigns unit real mass to every open interval $(a, b)$ containing
$\theta$. -/
theorem dirac_real_Ioo_eq_one {a θ b : ℝ} (ha : a < θ) (hb : θ < b) :
    (Measure.dirac θ).real (Set.Ioo a b) = 1 := by
  rw [Measure.real, Measure.dirac_apply' θ measurableSet_Ioo,
    Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ha, hb⟩), Pi.one_apply, ENNReal.toReal_one]

/-- Failure of Dirac concentration for `literalLogNormalEq13`: for every open interval
$(a, b) \subset (0, \infty)$ containing $\theta$, the integral
$\int_a^b \mathrm{literalLogNormalEq13}(S, \theta, t)\,\mathrm{d}t$ converges to $0$ as
$S \to \infty$ (rather than to $(\delta_\theta)(a, b) = 1$). -/
theorem tendsto_integral_literalLogNormalEq13_Ioo_zero {a θ b : ℝ}
    (ha_pos : 0 < a) (ha : a < θ) (hb : θ < b) :
    Tendsto (fun S : ℝ ↦ ∫ t in Set.Ioo a b, literalLogNormalEq13 S θ t) atTop (𝓝 0) := by
  have hθ_pos : 0 < θ := ha_pos.trans ha
  have hab : a < b := ha.trans hb
  let C : ℝ := a⁻¹ * Real.exp ((Real.log b - Real.log θ) / 2)
  have hupper_tendsto :
      Tendsto (fun S : ℝ ↦ (b - a) * (C / Real.sqrt (2 * Real.pi * S))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun S : ℝ ↦ Real.sqrt (2 * Real.pi * S)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop Real.two_pi_pos tendsto_id)
    have hdiv : Tendsto (fun S : ℝ ↦ C / Real.sqrt (2 * Real.pi * S)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsqrt).const_mul C
    simpa only [mul_zero] using hdiv.const_mul (b - a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with S hS
    have hS_pos : 0 < S := zero_lt_one.trans_le (Set.mem_Ici.mp hS)
    refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := ha_pos.trans ht.1
    rw [literalLogNormalEq13_def]
    positivity
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with S hS
    have hS1 : 1 ≤ S := Set.mem_Ici.mp hS
    have hS_pos : 0 < S := zero_lt_one.trans_le hS1
    have hcont : ContinuousOn (literalLogNormalEq13 S θ) (Set.Icc a b) := fun t ht ↦ by
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      rw [funext (literalLogNormalEq13_def S θ)]
      exact (((continuousAt_const.div (continuousAt_id.mul continuousAt_const)
        (mul_ne_zero ht_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne')).mul
        (Real.continuous_exp.continuousAt.comp
          (((Real.continuousAt_log ht_pos.ne').sub continuousAt_const).div_const
            (2 * S)))).continuousWithinAt)
    have hint : IntegrableOn (literalLogNormalEq13 S θ) (Set.Ioo a b) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ C / Real.sqrt (2 * Real.pi * S))
        (Set.Ioo a b) volume := by
      simp only [IntegrableOn]
      exact integrable_const _
    have hmono := setIntegral_mono_on hint hconst_int measurableSet_Ioo fun t ht ↦ by
      have ht_pos : 0 < t := ha_pos.trans ht.1
      have hlog_le : Real.log t - Real.log θ ≤ Real.log b - Real.log θ :=
        sub_le_sub_right (Real.log_le_log ht_pos ht.2.le) _
      have hlog_nonneg : 0 ≤ Real.log b - Real.log θ :=
        sub_nonneg.mpr (Real.log_le_log hθ_pos hb.le)
      have hdiv_le : (Real.log t - Real.log θ) / (2 * S) ≤ (Real.log b - Real.log θ) / 2 := by
        calc (Real.log t - Real.log θ) / (2 * S)
            ≤ (Real.log b - Real.log θ) / (2 * S) :=
              div_le_div_of_nonneg_right hlog_le (by positivity)
          _ ≤ (Real.log b - Real.log θ) / 2 :=
              div_le_div_of_nonneg_left hlog_nonneg (by norm_num) (by linarith)
      rw [literalLogNormalEq13_def]
      calc 1 / (t * Real.sqrt (2 * Real.pi * S)) * Real.exp ((Real.log t - Real.log θ) / (2 * S))
          = (t⁻¹ / Real.sqrt (2 * Real.pi * S)) * Real.exp ((Real.log t - Real.log θ) / (2 * S)) :=
            by ring
        _ ≤ (a⁻¹ / Real.sqrt (2 * Real.pi * S)) * Real.exp ((Real.log b - Real.log θ) / 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (inv_anti₀ ha_pos ht.1.le) (by positivity))
              (Real.exp_le_exp.mpr hdiv_le) (Real.exp_pos _).le (by positivity)
        _ = C / Real.sqrt (2 * Real.pi * S) := by simp only [C]; ring
    simpa only [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab.le),
      smul_eq_mul] using hmono

end LiteralLogNormalEq13

/-! ### 3. Precision-Parametrized Log-Normal Density, Mode, and Dirac Limit -/

section LogNormalPrecision

/-- Precision-parametrized log-normal probability density
$f(t; S, \theta) = \frac{\sqrt{S/(2\pi)}}{t}\exp\bigl(-\frac{S}{2}(\log t - \log\theta)^2\bigr)$
for precision $S > 0$, median scale $\theta > 0$, and $t > 0$ (and $0$ outside that domain). -/
@[expose] noncomputable def logNormalPrecisionPDF (S θ t : ℝ) : ℝ :=
  if 0 < S ∧ 0 < θ ∧ 0 < t then
    Real.sqrt (S / (2 * Real.pi)) / t * Real.exp (-S * (Real.log t - Real.log θ) ^ 2 / 2)
  else 0

theorem logNormalPrecisionPDF_def (S θ t : ℝ) :
    logNormalPrecisionPDF S θ t =
      if 0 < S ∧ 0 < θ ∧ 0 < t then
        Real.sqrt (S / (2 * Real.pi)) / t * Real.exp (-S * (Real.log t - Real.log θ) ^ 2 / 2)
      else 0 :=
  rfl

@[simp, grind =]
theorem logNormalPrecisionPDF_of_pos {S θ t : ℝ} (hS : 0 < S) (hθ : 0 < θ) (ht : 0 < t) :
    logNormalPrecisionPDF S θ t =
      Real.sqrt (S / (2 * Real.pi)) / t * Real.exp (-S * (Real.log t - Real.log θ) ^ 2 / 2) := by
  simp [logNormalPrecisionPDF_def, hS, hθ, ht]

@[simp, grind =]
theorem logNormalPrecisionPDF_of_nonpos_right (S θ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    logNormalPrecisionPDF S θ t = 0 := by
  simp [logNormalPrecisionPDF_def, not_lt.mpr ht]

/-- Nonnegativity of `logNormalPrecisionPDF` for all parameters and evaluation points. -/
theorem logNormalPrecisionPDF_nonneg (S θ t : ℝ) : 0 ≤ logNormalPrecisionPDF S θ t := by
  rw [logNormalPrecisionPDF_def]
  split_ifs with h
  · rcases h with ⟨hS, _, ht⟩
    positivity
  · exact le_rfl

/-- Strict positivity of `logNormalPrecisionPDF` on $(0, \infty)$ for $S > 0$ and $\theta > 0$. -/
theorem logNormalPrecisionPDF_pos {S θ t : ℝ} (hS : 0 < S) (hθ : 0 < θ) (ht : 0 < t) :
    0 < logNormalPrecisionPDF S θ t := by
  rw [logNormalPrecisionPDF_of_pos hS hθ ht]
  positivity

/-- Exact bridge to `TauCeti.Probability.logNormalPDFReal`: for $S > 0$ and $\theta > 0$,
`logNormalPrecisionPDF S θ` coincides everywhere on $\mathbb{R}$ with the log-normal density of
log-mean $\log\theta$ and log-variance $S^{-1}$. -/
theorem logNormalPrecisionPDF_eq_logNormalPDFReal {S θ : ℝ} (hS : 0 < S) (hθ : 0 < θ) (t : ℝ) :
    logNormalPrecisionPDF S θ t =
      TauCeti.Probability.logNormalPDFReal (Real.log θ)
        (NNReal.mk S⁻¹ (inv_nonneg.mpr hS.le)) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [logNormalPrecisionPDF_of_nonpos_right S θ ht,
      TauCeti.Probability.logNormalPDFReal_of_nonpos ht]
  · rw [logNormalPrecisionPDF_of_pos hS hθ ht, TauCeti.Probability.logNormalPDFReal_of_pos ht]
    simp only [NNReal.coe_mk]
    have hsqrt_num : Real.sqrt (S / (2 * Real.pi)) = Real.sqrt S / Real.sqrt (2 * Real.pi) :=
      Real.sqrt_div hS.le _
    have hsqrt_den : Real.sqrt (2 * Real.pi * S⁻¹) = Real.sqrt (2 * Real.pi) / Real.sqrt S := by
      rw [← div_eq_mul_inv, Real.sqrt_div Real.two_pi_pos.le]
    have hs_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
    have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
    rw [hsqrt_num, hsqrt_den]
    congr 1
    · field_simp [ht.ne', hs_pos.ne', hpi_pos.ne']
    · congr 1
      field_simp [hS.ne']

private lemma lintegral_logNormalPDF_eq_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ t, TauCeti.Probability.logNormalPDF m v t = 1 := by
  have hprob : TauCeti.Probability.logNormalMeasure m v Set.univ = 1 := measure_univ
  rwa [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob

private lemma integrable_logNormalPrecisionPDF_of_pos {S θ : ℝ} (hS : 0 < S) (hθ : 0 < θ) :
    Integrable (logNormalPrecisionPDF S θ) volume := by
  let v : ℝ≥0 := NNReal.mk S⁻¹ (inv_nonneg.mpr hS.le)
  have hv : v ≠ 0 := fun h0 ↦ inv_ne_zero hS.ne' (congrArg NNReal.toReal h0)
  have hint : Integrable
      (fun t ↦ (TauCeti.Probability.logNormalPDF (Real.log θ) v t).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top
      (TauCeti.Probability.measurable_logNormalPDF (Real.log θ) v).aemeasurable
      (by
        rw [lintegral_logNormalPDF_eq_one (Real.log θ) hv]
        exact ENNReal.one_ne_top)
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_logNormalPDF, ← logNormalPrecisionPDF_eq_logNormalPDFReal hS hθ]

/-- Integrability of `logNormalPrecisionPDF S θ` on $(0, \infty)$ for all
$S, \theta \in \mathbb{R}$. -/
theorem integrableOn_logNormalPrecisionPDF (S θ : ℝ) :
    IntegrableOn (logNormalPrecisionPDF S θ) (Set.Ioi 0) volume := by
  by_cases h : 0 < S ∧ 0 < θ
  · exact (integrable_logNormalPrecisionPDF_of_pos h.1 h.2).integrableOn
  · have hzero : logNormalPrecisionPDF S θ = 0 := by
      ext t
      rw [logNormalPrecisionPDF_def, Pi.zero_apply, ite_eq_right_iff]
      exact fun ⟨hS, hθ, _⟩ ↦ False.elim (h ⟨hS, hθ⟩)
    rw [hzero]
    exact integrableOn_zero

/-- Normalization identity $\int_0^\infty f(t; S, \theta)\,\mathrm{d}t = 1$ for $S > 0$ and
$\theta > 0$. -/
theorem integral_logNormalPrecisionPDF_eq_one {S θ : ℝ} (hS : 0 < S) (hθ : 0 < θ) :
    ∫ t in Set.Ioi (0 : ℝ), logNormalPrecisionPDF S θ t = 1 := by
  let v : ℝ≥0 := NNReal.mk S⁻¹ (inv_nonneg.mpr hS.le)
  have hv : v ≠ 0 := fun h0 ↦ inv_ne_zero hS.ne' (congrArg NNReal.toReal h0)
  rw [← integral_indicator measurableSet_Ioi]
  have hind : (Set.Ioi (0 : ℝ)).indicator (logNormalPrecisionPDF S θ) =
      fun t ↦ (TauCeti.Probability.logNormalPDF (Real.log θ) v t).toReal := by
    ext t
    rw [TauCeti.Probability.toReal_logNormalPDF]
    rcases le_or_gt t 0 with ht | ht
    · rw [Set.indicator_of_notMem (not_lt.mpr ht),
        TauCeti.Probability.logNormalPDFReal_of_nonpos ht]
    · rw [Set.indicator_of_mem ht, logNormalPrecisionPDF_eq_logNormalPDFReal hS hθ]
  rw [hind, integral_toReal
    (TauCeti.Probability.measurable_logNormalPDF (Real.log θ) v).aemeasurable
    (ae_of_all _ fun _ ↦ by
      rw [TauCeti.Probability.logNormalPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top),
    lintegral_logNormalPDF_eq_one (Real.log θ) hv, ENNReal.toReal_one]

/-- Unique global mode $t_{\max}(S, \theta) = \theta \exp(-1/S)$ of `logNormalPrecisionPDF S θ`. -/
@[expose] noncomputable def logNormalMode (S θ : ℝ) : ℝ :=
  θ * Real.exp (-1 / S)

theorem logNormalMode_def (S θ : ℝ) :
    logNormalMode S θ = θ * Real.exp (-1 / S) :=
  rfl

/-- For $\theta > 0$, the mode `logNormalMode S θ` is strictly positive. -/
theorem logNormalMode_pos (S : ℝ) {θ : ℝ} (hθ : 0 < θ) : 0 < logNormalMode S θ := by
  rw [logNormalMode_def]
  positivity

private lemma logNormalPrecisionPDF_eq_completed_sq {S θ t : ℝ}
    (hS : 0 < S) (hθ : 0 < θ) (ht : 0 < t) :
    logNormalPrecisionPDF S θ t =
      (Real.sqrt (S / (2 * Real.pi)) / θ) *
        Real.exp (1 / (2 * S) - S / 2 * (Real.log t - Real.log θ + 1 / S) ^ 2) := by
  rw [logNormalPrecisionPDF_of_pos hS hθ ht]
  have hinv_t : 1 / t = (1 / θ) * Real.exp (-(Real.log t - Real.log θ)) := by
    have hsub : -(Real.log t - Real.log θ) = Real.log (θ / t) := by
      rw [neg_sub, Real.log_div hθ.ne' ht.ne']
    rw [hsub, Real.exp_log (div_pos hθ ht)]
    field_simp [hθ.ne']
  calc Real.sqrt (S / (2 * Real.pi)) / t * Real.exp (-S * (Real.log t - Real.log θ) ^ 2 / 2)
      = Real.sqrt (S / (2 * Real.pi)) * (1 / t) *
          Real.exp (-S * (Real.log t - Real.log θ) ^ 2 / 2) := by ring
    _ = (Real.sqrt (S / (2 * Real.pi)) / θ) *
          (Real.exp (-(Real.log t - Real.log θ)) *
            Real.exp (-S * (Real.log t - Real.log θ) ^ 2 / 2)) := by rw [hinv_t]; ring
    _ = (Real.sqrt (S / (2 * Real.pi)) / θ) *
          Real.exp (-(Real.log t - Real.log θ) + -S * (Real.log t - Real.log θ) ^ 2 / 2) := by
        rw [← Real.exp_add]
    _ = (Real.sqrt (S / (2 * Real.pi)) / θ) *
          Real.exp (1 / (2 * S) - S / 2 * (Real.log t - Real.log θ + 1 / S) ^ 2) := by
        congr 2
        field_simp [hS.ne']
        ring

/-- Strict global maximality of `logNormalMode S θ`: for $S > 0$, $\theta > 0$, and every
$t \ne \mathrm{logNormalMode}\, S\, \theta$,
`logNormalPrecisionPDF S θ t < logNormalPrecisionPDF S θ (logNormalMode S θ)`. -/
theorem logNormalPrecisionPDF_lt_mode_of_ne {S θ t : ℝ}
    (hS : 0 < S) (hθ : 0 < θ) (hne : t ≠ logNormalMode S θ) :
    logNormalPrecisionPDF S θ t < logNormalPrecisionPDF S θ (logNormalMode S θ) := by
  have hm_pos : 0 < logNormalMode S θ := logNormalMode_pos S hθ
  rcases le_or_gt t 0 with ht | ht
  · rw [logNormalPrecisionPDF_of_nonpos_right S θ ht]
    exact logNormalPrecisionPDF_pos hS hθ hm_pos
  · rw [logNormalPrecisionPDF_eq_completed_sq hS hθ ht,
      logNormalPrecisionPDF_eq_completed_sq hS hθ hm_pos]
    have hlog_mode : Real.log (logNormalMode S θ) - Real.log θ + 1 / S = 0 := by
      rw [logNormalMode_def, Real.log_mul hθ.ne' (Real.exp_ne_zero _), Real.log_exp]
      ring
    have hu_ne : Real.log t - Real.log θ + 1 / S ≠ 0 := by
      intro hu0
      apply hne
      apply Real.log_injOn_pos ht hm_pos
      rw [logNormalMode_def, Real.log_mul hθ.ne' (Real.exp_ne_zero _), Real.log_exp, neg_div]
      linarith
    rw [hlog_mode, zero_pow two_ne_zero, mul_zero, sub_zero]
    have hsq_pos : 0 < S / 2 * (Real.log t - Real.log θ + 1 / S) ^ 2 :=
      mul_pos (half_pos hS) (sq_pos_of_ne_zero hu_ne)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)

/-- `logNormalPrecisionPDF S θ` attains its maximum on $(0, \infty)$ at `logNormalMode S θ`. -/
theorem isMaxOn_logNormalPrecisionPDF_mode {S θ : ℝ} (hS : 0 < S) (hθ : 0 < θ) :
    IsMaxOn (logNormalPrecisionPDF S θ) (Set.Ioi 0) (logNormalMode S θ) := fun t _ ↦ by
  rcases eq_or_ne t (logNormalMode S θ) with rfl | hne
  · exact le_rfl
  · exact (logNormalPrecisionPDF_lt_mode_of_ne hS hθ hne).le

/-- `logNormalPrecisionPDF S θ` attains its global maximum on $\mathbb{R}$ at
`logNormalMode S θ`. -/
theorem isMaxOn_logNormalPrecisionPDF_univ {S θ : ℝ} (hS : 0 < S) (hθ : 0 < θ) :
    IsMaxOn (logNormalPrecisionPDF S θ) Set.univ (logNormalMode S θ) := fun t _ ↦ by
  rcases eq_or_ne t (logNormalMode S θ) with rfl | hne
  · exact le_rfl
  · exact (logNormalPrecisionPDF_lt_mode_of_ne hS hθ hne).le

/-- For $S > 1$ and $\theta > 0$, the mode lies strictly between $\theta e^{-1}$ and $\theta$. -/
theorem logNormalMode_mem_Ioo_of_one_lt {S θ : ℝ} (hS : 1 < S) (hθ : 0 < θ) :
    θ * Real.exp (-1) < logNormalMode S θ ∧ logNormalMode S θ < θ := by
  have hS_pos : 0 < S := zero_lt_one.trans hS
  have hinv_lt : 1 / S < 1 := (div_lt_one hS_pos).mpr hS
  have hinv_pos : 0 < 1 / S := one_div_pos.mpr hS_pos
  rw [logNormalMode_def, neg_div]
  exact ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hθ,
    (mul_lt_iff_lt_one_right hθ).mpr (Real.exp_lt_one_iff.mpr (by linarith))⟩

/-- Quantitative proximity $t_{\max} \approx \theta$: for $S > 1$ and $\theta > 0$,
$|\mathrm{logNormalMode}\, S\, \theta - \theta| < \theta / S$. -/
theorem abs_logNormalMode_sub_lt {S θ : ℝ} (hS : 1 < S) (hθ : 0 < θ) :
    |logNormalMode S θ - θ| < θ / S := by
  have hS_pos : 0 < S := zero_lt_one.trans hS
  have hlt_θ : logNormalMode S θ < θ := (logNormalMode_mem_Ioo_of_one_lt hS hθ).2
  have hexp_gt : -(1 / S) + 1 < Real.exp (-(1 / S)) :=
    Real.add_one_lt_exp (neg_ne_zero.mpr (one_div_ne_zero hS_pos.ne'))
  rw [abs_of_neg (sub_neg.mpr hlt_θ), neg_sub, logNormalMode_def, neg_div,
    show θ - θ * Real.exp (-(1 / S)) = θ * (1 - Real.exp (-(1 / S))) by ring,
    show θ / S = θ * (1 / S) by ring]
  exact mul_lt_mul_of_pos_left (by linarith) hθ

/-- As $S \to \infty$, the mode `logNormalMode S θ` converges to $\theta$. -/
theorem tendsto_logNormalMode_atTop (θ : ℝ) :
    Tendsto (fun S : ℝ ↦ logNormalMode S θ) atTop (𝓝 θ) := by
  have hinv : Tendsto (fun S : ℝ ↦ -1 / S) atTop (𝓝 0) := by
    simpa only [neg_div, one_div, neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  simpa only [Function.comp_def, logNormalMode_def, Real.exp_zero, mul_one] using
    (Real.continuous_exp.tendsto 0).comp hinv |>.const_mul θ

/-- Weak convergence of the precision-parametrized log-normal probability measure to the Dirac
measure at $\theta$ as $S \to \infty$ ($\theta > 0$). -/
theorem tendsto_logNormalPrecisionMeasure_atTop_dirac {θ : ℝ} (hθ : 0 < θ) :
    Tendsto
      (fun S : ℝ ↦
        (TauCeti.Probability.logNormalMeasure (Real.log θ)
          (NNReal.mk (max S⁻¹ 0) (le_max_right _ _))).toProbabilityMeasure)
      atTop (𝓝 (Measure.dirac θ).toProbabilityMeasure) := by
  have hdirac : (Measure.dirac (Real.exp (Real.log θ))).toProbabilityMeasure =
      (Measure.dirac θ).toProbabilityMeasure := by
    congr 1
    rw [Real.exp_log hθ]
  rw [← hdirac]
  have hv : Tendsto (fun S : ℝ ↦ NNReal.mk (max S⁻¹ 0) (le_max_right _ _)) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa only [NNReal.coe_mk, NNReal.coe_zero, max_self] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).max (tendsto_const_nhds (x := (0 : ℝ)))
  exact (TauCeti.Probability.tendsto_logNormalMeasure_nhds_zero_dirac (Real.log θ)).comp hv

/-- Distributional Dirac concentration of `logNormalPrecisionPDF`: for $\theta > 0$ and every
bounded continuous test function $\varphi : \mathbb{R} \to_b \mathbb{R}$,
$\lim_{S \to \infty} \int_0^\infty f(t; S, \theta)\, \varphi(t)\,\mathrm{d}t = \varphi(\theta)$. -/
theorem tendsto_integral_logNormalPrecisionPDF_mul_bcf {θ : ℝ} (hθ : 0 < θ)
    (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun S : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), logNormalPrecisionPDF S θ t * φ t)
      atTop (𝓝 (φ θ)) := by
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_logNormalPrecisionMeasure_atTop_dirac hθ)) φ
  have hlim : (∫ t, φ t ∂((Measure.dirac θ).toProbabilityMeasure : Measure ℝ)) = φ θ := by
    simp only [Measure.coe_toProbabilityMeasure, integral_dirac]
  rw [hlim] at hweak
  refine hweak.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with S hS
  have hS_pos : 0 < S := Set.mem_Ioi.mp hS
  let v : ℝ≥0 := NNReal.mk S⁻¹ (inv_nonneg.mpr hS_pos.le)
  have hv_eq : NNReal.mk (max S⁻¹ 0) (le_max_right _ _) = v :=
    Subtype.ext (max_eq_left (inv_nonneg.mpr hS_pos.le))
  have hv_ne : v ≠ 0 := fun h0 ↦ inv_ne_zero hS_pos.ne' (congrArg NNReal.toReal h0)
  rw [hv_eq, Measure.coe_toProbabilityMeasure,
    TauCeti.Probability.logNormalMeasure_eq_withDensity (Real.log θ) hv_ne,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_logNormalPDF (Real.log θ) v)
      (ae_of_all _ fun _ ↦ by
        rw [TauCeti.Probability.logNormalPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  simp only [TauCeti.Probability.toReal_logNormalPDF, smul_eq_mul]
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.indicator_of_notMem (not_lt.mpr ht),
      TauCeti.Probability.logNormalPDFReal_of_nonpos ht, zero_mul]
  · rw [Set.indicator_of_mem ht, ← logNormalPrecisionPDF_eq_logNormalPDFReal hS_pos hθ]

end LogNormalPrecision

/-! ### 4. Multi-Peak Log-Normal Mixtures and Benchmark Examples -/

section LogNormalMixtureAndBenchmarks

/-- Finite linear combination of precision-parametrized log-normal densities
$f(t) = \sum_{i=1}^k a_i f(t; S_i, \theta_i)$. -/
@[expose] noncomputable def logNormalMixture {k : ℕ} (a S θ : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin k, a i * logNormalPrecisionPDF (S i) (θ i) t

theorem logNormalMixture_def {k : ℕ} (a S θ : Fin k → ℝ) (t : ℝ) :
    logNormalMixture a S θ t = ∑ i : Fin k, a i * logNormalPrecisionPDF (S i) (θ i) t :=
  rfl

/-- Nonnegativity of `logNormalMixture` for nonnegative weights $a_i \ge 0$. -/
theorem logNormalMixture_nonneg {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i)
    (S θ : Fin k → ℝ) (t : ℝ) : 0 ≤ logNormalMixture a S θ t :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (logNormalPrecisionPDF_nonneg _ _ _)

/-- Strict positivity of a nonempty `logNormalMixture` on $(0, \infty)$ when $a_i > 0$, $S_i > 0$,
and $\theta_i > 0$ for all $i$. -/
theorem logNormalMixture_pos {k : ℕ} [Nonempty (Fin k)] {a S θ : Fin k → ℝ}
    (h : ∀ i, 0 < a i ∧ 0 < S i ∧ 0 < θ i) {t : ℝ} (ht : 0 < t) :
    0 < logNormalMixture a S θ t :=
  Finset.sum_pos (fun i _ ↦ mul_pos (h i).1 (logNormalPrecisionPDF_pos (h i).2.1 (h i).2.2 ht))
    Finset.univ_nonempty

/-- Integrability of `logNormalMixture` on $(0, \infty)$. -/
theorem integrableOn_logNormalMixture {k : ℕ} (a S θ : Fin k → ℝ) :
    IntegrableOn (logNormalMixture a S θ) (Set.Ioi 0) volume := by
  rw [funext (logNormalMixture_def a S θ)]
  exact integrable_finsetSum _ fun i _ ↦
    (integrableOn_logNormalPrecisionPDF (S i) (θ i)).const_mul (a i)

/-- Total mass identity $\int_0^\infty \mathrm{logNormalMixture}\, a\, S\, \theta\, (t)\,\mathrm{d}t
= \sum_i a_i$ when $S_i > 0$ and $\theta_i > 0$ for all $i$. -/
theorem integral_logNormalMixture_eq_sum {k : ℕ} (a : Fin k → ℝ) {S θ : Fin k → ℝ}
    (hSθ : ∀ i, 0 < S i ∧ 0 < θ i) :
    ∫ t in Set.Ioi (0 : ℝ), logNormalMixture a S θ t = ∑ i : Fin k, a i := by
  rw [funext (logNormalMixture_def a S θ), integral_finsetSum _ fun i _ ↦
    (integrableOn_logNormalPrecisionPDF (S i) (θ i)).const_mul (a i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_logNormalPrecisionPDF_eq_one (hSθ i).1 (hSθ i).2, mul_one]

/-- Linearity of `laplaceRelaxationOp` across `logNormalMixture` for $s \ge 0$. -/
theorem laplaceRelaxationOp_logNormalMixture {k : ℕ} (a S θ : Fin k → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    laplaceRelaxationOp (logNormalMixture a S θ) s =
      ∑ i : Fin k, a i * laplaceRelaxationOp (logNormalPrecisionPDF (S i) (θ i)) s := by
  rw [laplaceRelaxationOp_def]
  have hrew : (fun t : ℝ ↦ Real.exp (-s * t) * logNormalMixture a S θ t) =
      fun t ↦ ∑ i : Fin k, a i * (Real.exp (-s * t) * logNormalPrecisionPDF (S i) (θ i) t) := by
    ext t
    rw [logNormalMixture_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun i _ ↦
    (integrableOn_laplaceKernel_of_integrableOn hs
      (integrableOn_logNormalPrecisionPDF (S i) (θ i))).const_mul (a i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, ← laplaceRelaxationOp_def]

/-- Linearity of `nmrRelaxationOp` across `logNormalMixture` for $s \ge 0$. -/
theorem nmrRelaxationOp_logNormalMixture {k : ℕ} (a S θ : Fin k → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    nmrRelaxationOp (logNormalMixture a S θ) s =
      ∑ i : Fin k, a i * nmrRelaxationOp (logNormalPrecisionPDF (S i) (θ i)) s := by
  rw [nmrRelaxationOp_def]
  have hrew : (fun t : ℝ ↦ Real.exp (-s / t) * logNormalMixture a S θ t) =
      fun t ↦ ∑ i : Fin k, a i * (Real.exp (-s / t) * logNormalPrecisionPDF (S i) (θ i) t) := by
    ext t
    rw [logNormalMixture_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun i _ ↦
    (integrableOn_nmrKernel_of_integrableOn hs
      (integrableOn_logNormalPrecisionPDF (S i) (θ i))).const_mul (a i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, ← nmrRelaxationOp_def]

private lemma setIntegral_Ioi_pos_of_pos {g : ℝ → ℝ}
    (hint : IntegrableOn g (Set.Ioi 0) volume) (hpos : ∀ t > 0, 0 < g t) :
    0 < ∫ t in Set.Ioi (0 : ℝ), g t := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support g ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.inter_eq_self_of_subset_right fun t ht ↦ (hpos t ht).ne'
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Strict positivity of `laplaceRelaxationOp (logNormalMixture a S θ) s` for $s \ge 0$ when
`Fin k` is nonempty and $a_i > 0$, $S_i > 0$, $\theta_i > 0$ for all $i$. -/
theorem laplaceRelaxationOp_logNormalMixture_pos {k : ℕ} [Nonempty (Fin k)] {a S θ : Fin k → ℝ}
    (h : ∀ i, 0 < a i ∧ 0 < S i ∧ 0 < θ i) {s : ℝ} (hs : 0 ≤ s) :
    0 < laplaceRelaxationOp (logNormalMixture a S θ) s := by
  rw [laplaceRelaxationOp_def]
  exact setIntegral_Ioi_pos_of_pos
    (integrableOn_laplaceKernel_of_integrableOn hs (integrableOn_logNormalMixture a S θ))
    fun t ht ↦ mul_pos (Real.exp_pos _) (logNormalMixture_pos h ht)

/-- Strict positivity of `nmrRelaxationOp (logNormalMixture a S θ) s` for $s \ge 0$ when
`Fin k` is nonempty and $a_i > 0$, $S_i > 0$, $\theta_i > 0$ for all $i$. -/
theorem nmrRelaxationOp_logNormalMixture_pos {k : ℕ} [Nonempty (Fin k)] {a S θ : Fin k → ℝ}
    (h : ∀ i, 0 < a i ∧ 0 < S i ∧ 0 < θ i) {s : ℝ} (hs : 0 ≤ s) :
    0 < nmrRelaxationOp (logNormalMixture a S θ) s := by
  rw [nmrRelaxationOp_def]
  exact setIntegral_Ioi_pos_of_pos
    (integrableOn_nmrKernel_of_integrableOn hs (integrableOn_logNormalMixture a S θ))
    fun t ht ↦ mul_pos (Real.exp_pos _) (logNormalMixture_pos h ht)

/-- Three-peak Laplace benchmark distribution with weights $a = [1, 2, 6]$, precisions
$S = [10, 13, 15]$, and scales $\theta = [0.1, 1, 10]$. -/
@[expose] noncomputable def fig2LaplaceMixture (t : ℝ) : ℝ :=
  logNormalMixture ![1, 2, 6] ![10, 13, 15] ![0.1, 1, 10] t
theorem fig2LaplaceMixture_def (t : ℝ) :
    fig2LaplaceMixture t = logNormalMixture ![1, 2, 6] ![10, 13, 15] ![0.1, 1, 10] t := rfl

/-- Two-peak Laplace benchmark distribution with weights $a = [1, 6]$, precisions $S = [10, 5]$,
and scales $\theta = [0.2, 1]$. -/
@[expose] noncomputable def fig3LaplaceMixture (t : ℝ) : ℝ :=
  logNormalMixture ![1, 6] ![10, 5] ![0.2, 1] t
theorem fig3LaplaceMixture_def (t : ℝ) :
    fig3LaplaceMixture t = logNormalMixture ![1, 6] ![10, 5] ![0.2, 1] t := rfl

/-- Three-peak NMR relaxometry benchmark distribution with weights $a = [1, 4, 10]$, precisions
$S = [10, 13, 15]$, and scales $\theta = [0.1, 3, 10]$. -/
@[expose] noncomputable def fig4NmrMixture (t : ℝ) : ℝ :=
  logNormalMixture ![1, 4, 10] ![10, 13, 15] ![0.1, 3, 10] t
theorem fig4NmrMixture_def (t : ℝ) :
    fig4NmrMixture t = logNormalMixture ![1, 4, 10] ![10, 13, 15] ![0.1, 3, 10] t := rfl

/-- Overlapping three-peak NMR relaxometry benchmark distribution with weights $a = [2, 15, 50]$,
precisions $S = [3, 3, 3]$, and scales $\theta = [0.1, 0.4, 1.5]$. -/
@[expose] noncomputable def fig5NmrMixture (t : ℝ) : ℝ :=
  logNormalMixture ![2, 15, 50] ![3, 3, 3] ![0.1, 0.4, 1.5] t
theorem fig5NmrMixture_def (t : ℝ) :
    fig5NmrMixture t = logNormalMixture ![2, 15, 50] ![3, 3, 3] ![0.1, 0.4, 1.5] t := rfl

private lemma fig2_params_pos :
    ∀ i : Fin 3, 0 < (![(1 : ℝ), 2, 6] i) ∧ 0 < (![(10 : ℝ), 13, 15] i) ∧
      0 < (![(0.1 : ℝ), 1, 10] i) := fun i ↦ by fin_cases i <;> norm_num

private lemma fig3_params_pos :
    ∀ i : Fin 2, 0 < (![(1 : ℝ), 6] i) ∧ 0 < (![(10 : ℝ), 5] i) ∧
      0 < (![(0.2 : ℝ), 1] i) := fun i ↦ by fin_cases i <;> norm_num

private lemma fig4_params_pos :
    ∀ i : Fin 3, 0 < (![(1 : ℝ), 4, 10] i) ∧ 0 < (![(10 : ℝ), 13, 15] i) ∧
      0 < (![(0.1 : ℝ), 3, 10] i) := fun i ↦ by fin_cases i <;> norm_num

private lemma fig5_params_pos :
    ∀ i : Fin 3, 0 < (![(2 : ℝ), 15, 50] i) ∧ 0 < (![(3 : ℝ), 3, 3] i) ∧
      0 < (![(0.1 : ℝ), 0.4, 1.5] i) := fun i ↦ by fin_cases i <;> norm_num

/-- Positivity, total mass $9$, and Laplace-transform integrability and positivity on $[0, \infty)$
for `fig2LaplaceMixture`. -/
theorem fig2LaplaceMixture_properties :
    (∀ t > 0, 0 < fig2LaplaceMixture t) ∧
      ∫ t in Set.Ioi (0 : ℝ), fig2LaplaceMixture t = 9 ∧
      ∀ s ≥ 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * fig2LaplaceMixture t) (Set.Ioi 0) volume ∧
        0 < laplaceRelaxationOp fig2LaplaceMixture s := by
  refine ⟨fun t ht ↦ logNormalMixture_pos fig2_params_pos ht, ?_, fun s hs ↦
    ⟨integrableOn_laplaceKernel_of_integrableOn hs (integrableOn_logNormalMixture _ _ _),
      laplaceRelaxationOp_logNormalMixture_pos fig2_params_pos hs⟩⟩
  rw [funext fig2LaplaceMixture_def,
    integral_logNormalMixture_eq_sum _ fun i ↦ (fig2_params_pos i).2, Fin.sum_univ_three]
  norm_num

/-- Positivity, total mass $7$, and Laplace-transform integrability and positivity on $[0, \infty)$
for `fig3LaplaceMixture`. -/
theorem fig3LaplaceMixture_properties :
    (∀ t > 0, 0 < fig3LaplaceMixture t) ∧
      ∫ t in Set.Ioi (0 : ℝ), fig3LaplaceMixture t = 7 ∧
      ∀ s ≥ 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * fig3LaplaceMixture t) (Set.Ioi 0) volume ∧
        0 < laplaceRelaxationOp fig3LaplaceMixture s := by
  refine ⟨fun t ht ↦ logNormalMixture_pos fig3_params_pos ht, ?_, fun s hs ↦
    ⟨integrableOn_laplaceKernel_of_integrableOn hs (integrableOn_logNormalMixture _ _ _),
      laplaceRelaxationOp_logNormalMixture_pos fig3_params_pos hs⟩⟩
  rw [funext fig3LaplaceMixture_def,
    integral_logNormalMixture_eq_sum _ fun i ↦ (fig3_params_pos i).2, Fin.sum_univ_two]
  norm_num

/-- Positivity, total mass $15$, and NMR-transform integrability and positivity on $[0, \infty)$
for `fig4NmrMixture`. -/
theorem fig4NmrMixture_properties :
    (∀ t > 0, 0 < fig4NmrMixture t) ∧
      ∫ t in Set.Ioi (0 : ℝ), fig4NmrMixture t = 15 ∧
      ∀ s ≥ 0, IntegrableOn (fun t ↦ Real.exp (-s / t) * fig4NmrMixture t) (Set.Ioi 0) volume ∧
        0 < nmrRelaxationOp fig4NmrMixture s := by
  refine ⟨fun t ht ↦ logNormalMixture_pos fig4_params_pos ht, ?_, fun s hs ↦
    ⟨integrableOn_nmrKernel_of_integrableOn hs (integrableOn_logNormalMixture _ _ _),
      nmrRelaxationOp_logNormalMixture_pos fig4_params_pos hs⟩⟩
  rw [funext fig4NmrMixture_def,
    integral_logNormalMixture_eq_sum _ fun i ↦ (fig4_params_pos i).2, Fin.sum_univ_three]
  norm_num

/-- Positivity, total mass $67$, and NMR-transform integrability and positivity on $[0, \infty)$
for `fig5NmrMixture`. -/
theorem fig5NmrMixture_properties :
    (∀ t > 0, 0 < fig5NmrMixture t) ∧
      ∫ t in Set.Ioi (0 : ℝ), fig5NmrMixture t = 67 ∧
      ∀ s ≥ 0, IntegrableOn (fun t ↦ Real.exp (-s / t) * fig5NmrMixture t) (Set.Ioi 0) volume ∧
        0 < nmrRelaxationOp fig5NmrMixture s := by
  refine ⟨fun t ht ↦ logNormalMixture_pos fig5_params_pos ht, ?_, fun s hs ↦
    ⟨integrableOn_nmrKernel_of_integrableOn hs (integrableOn_logNormalMixture _ _ _),
      nmrRelaxationOp_logNormalMixture_pos fig5_params_pos hs⟩⟩
  rw [funext fig5NmrMixture_def,
    integral_logNormalMixture_eq_sum _ fun i ↦ (fig5_params_pos i).2, Fin.sum_univ_three]
  norm_num

end LogNormalMixtureAndBenchmarks

end Papers.arxiv_2307_05878
