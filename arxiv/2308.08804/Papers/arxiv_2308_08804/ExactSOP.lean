module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sapna Thapar, Deepak Mishra, Derrick Wing
   Kwan Ng, Ravikant Saini, "Secrecy Outage Probability Analysis for Downlink Untrusted NOMA
   Under Practical SIC Error", arXiv:2308.08804 (v1), https://arxiv.org/abs/2308.08804. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08804.ThresholdMonotonicity

import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exact and Imperfect-SIC Secrecy Outage Probabilities

Formalizes Section 4.1 (`\label{SOP_1}`, `\label{SOP_1i}`, `\label{SOP_2}`, `\label{SOP_2i}`) of
`arXiv:2308.08804v1`: measure-theoretic first-stage SIC failure probabilities on
`rayleighChannelLaw`, exact proposed-model secrecy outage probabilities $S_1, S_2$ and their Fubini
integral evaluations, and unclipped imperfect-SIC SINR ratio probabilities with denominator-pole
splits when $Z_1 \zeta > \alpha$ or $Z_2 \zeta > 1 - \alpha$.

## Main declarations

* `Papers.«arxiv-2308.08804».sicFailProb1`, `Papers.«arxiv-2308.08804».sicFailProb2`: first-stage
  SIC failure probabilities $\mathbb{P}\{\gamma_{mn} < \gamma_{\mathrm{th}}\}$ and their closed
  forms (`sicFailProb1_eq`, `sicFailProb2_eq`).
* `Papers.«arxiv-2308.08804».exactSOP1`, `Papers.«arxiv-2308.08804».exactSOP2`: exact
  proposed-model secrecy outage probabilities $S_1, S_2$ on `rayleighChannelLaw` and their Fubini
  evaluations (`exactSOP1_eq_integral`, `exactSOP2_eq_integral`).
* `Papers.«arxiv-2308.08804».imperfectRatioSOP1`, `Papers.«arxiv-2308.08804».imperfectRatioSOP2`,
  `Papers.«arxiv-2308.08804».imperfectIntegralSOP1`,
  `Papers.«arxiv-2308.08804».imperfectIntegralSOP2`: unclipped imperfect-SIC ratio outage
  probabilities and Equations `\label{SOP_1i}`/`\label{SOP_2i}` integral expressions, agreeing
  when $Z_1 \zeta \le \alpha$ (resp. $Z_2 \zeta \le 1 - \alpha$) and differing by the pole tail
  $\exp(-x_{\mathrm{pole},n} / \lambda_n)$ otherwise (`imperfectRatioSOP1_eq_integral_add_pole`,
  `imperfectRatioSOP2_eq_integral_add_pole`).

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Section `\label{section5}`):

* Equations `\label{SOP_1}`, `\label{SOP_2}`: `sicFailProb1`, `sicFailProb2`, `exactSOP1`,
  `exactSOP2`.
* Equations `\label{SOP_1i}`, `\label{SOP_2i}`: `imperfectRatioSOP1`, `imperfectRatioSOP2`,
  `imperfectIntegralSOP1`, `imperfectIntegralSOP2`, and pole-split theorems.

## Formalization notes

Equations `\label{SOP_1i}` and `\label{SOP_2i}` clear the imperfect-SIC denominator globally on
$[0, \infty)$; when $Z_1 \zeta > \alpha$ (resp. $Z_2 \zeta > 1 - \alpha$), the integral misses
the pole tail $\exp(-x_{\mathrm{pole},n} / \lambda_n)$
(`imperfectRatioSOP1_eq_integral_add_pole`, `imperfectRatioSOP2_eq_integral_add_pole`). See also
`Papers.arxiv-2308.08804.WeightedVsExactSOP` for Equations `\label{SOP_1}` and `\label{SOP_2}`.
-/

public section

namespace Papers.arxiv_2308_08804

open MeasureTheory ProbabilityTheory Set

section MeasureHelpers

/-- Lower-tail measure `expMeasure r (Iio b)` in `ENNReal`. -/
theorem expMeasure_Iio {r : ℝ} (hr : 0 < r) (b : ℝ) :
    expMeasure r (Iio b) = ENNReal.ofReal (if 0 ≤ b then 1 - Real.exp (-(r * b)) else 0) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hdisj : Disjoint (Ioi b) (Iio b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (hx2.trans hx1).false
  have hunion : Ioi b ∪ Iio b = ({b} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff, ne_iff_lt_or_gt]
    exact or_comm
  have hsing : (expMeasure r).real {b} = 0 := by simp [measureReal_def]
  have huniv : (expMeasure r).real univ = 1 := by simp [measureReal_def]
  have hcompl : (expMeasure r).real ({b} : Set ℝ)ᶜ = 1 := by
    rw [measureReal_compl (measurableSet_singleton b), huniv, hsing, sub_zero]
  have hsum : (expMeasure r).real (Ioi b) + (expMeasure r).real (Iio b) = 1 := by
    rw [← measureReal_union hdisj measurableSet_Iio, hunion, hcompl]
  have hreal : (expMeasure r).real (Iio b) =
      if 0 ≤ b then 1 - Real.exp (-(r * b)) else 0 := by
    have hIoi := TauCeti.Probability.measureReal_Ioi_expMeasure hr b
    split_ifs at hIoi ⊢ <;> linarith
  rw [← hreal]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Expresses `rayleighChannelLaw` event probability as a product `expMeasure` probability. -/
theorem rayleigh_real_eq_prod {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    {p : ℝ × ℝ → Prop} (hp : MeasurableSet {q : ℝ × ℝ | p q}) :
    (rayleighChannelLaw lam₁ lam₂).real {z | p (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)} =
      ((expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)).real {q : ℝ × ℝ | p q} := by
  have hlaw := hasLaw_prod_norm_sq_rayleighChannelLaw h₁ h₂
  have hm : Measurable (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) := by fun_prop
  rw [measureReal_def, measureReal_def, ← hlaw.map_eq, Measure.map_apply hm hp]
  rfl

/-- Channel-swap symmetry on `rayleighChannelLaw` exchanging user 1 and user 2 power gains. -/
theorem rayleigh_real_swap {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    {p : ℝ × ℝ → Prop} (hp : MeasurableSet {q : ℝ × ℝ | p q}) :
    (rayleighChannelLaw lam₁ lam₂).real {z | p (‖z 1‖ ^ 2, ‖z 0‖ ^ 2)} =
      (rayleighChannelLaw lam₂ lam₁).real {z | p (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)} := by
  have : IsProbabilityMeasure (expMeasure lam₁⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₁)
  have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  have h1 : (rayleighChannelLaw lam₁ lam₂).real {z | p (‖z 1‖ ^ 2, ‖z 0‖ ^ 2)} =
      ((expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)).real {q : ℝ × ℝ | p q.swap} :=
    rayleigh_real_eq_prod h₁ h₂ (hp.preimage measurable_swap)
  have h2 : ((expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)).real {q : ℝ × ℝ | p q.swap} =
      ((expMeasure lam₂⁻¹).prod (expMeasure lam₁⁻¹)).real {q : ℝ × ℝ | p q} := by
    rw [measureReal_def, measureReal_def,
      ← Measure.prod_swap (μ := expMeasure lam₁⁻¹) (ν := expMeasure lam₂⁻¹),
      Measure.map_apply measurable_swap hp]
    rfl
  rw [h1, h2, ← rayleigh_real_eq_prod h₂ h₁ hp]

/-- Rewrites an `expMeasure lam⁻¹` expectation as a scaled Lebesgue integral on `Ioi 0`. -/
theorem expMeasure_integral_eq_Ioi {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} :
    ∫ y, g y ∂expMeasure lam⁻¹ =
      lam⁻¹ * ∫ y in Ioi 0, g y * Real.exp (-y / lam) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr hlam)]
  have hcongr : Set.EqOn
      (fun y ↦ (lam⁻¹ * Real.exp (-(lam⁻¹ * y))) • g y)
      (fun y ↦ lam⁻¹ * (g y * Real.exp (-y / lam))) (Ioi 0) := by
    intro y _
    dsimp only
    rw [smul_eq_mul]
    have hexp : -(lam⁻¹ * y) = -y / lam := by ring
    rw [hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-- Exponential outage probability integrand
$y \mapsto \mathbf{1}_{y > 0}(1 - e^{-f(y)/\lambda_1})$ used in Fubini integral evaluations on
`expMeasure lam₂⁻¹`. -/
noncomputable def posOutageIntegrand (lam₁ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then 1 - Real.exp (-f y / lam₁) else 0

theorem posOutageIntegrand_def (lam₁ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    posOutageIntegrand lam₁ f y = if 0 < y then 1 - Real.exp (-f y / lam₁) else 0 := by rfl

/-- Measurability of `posOutageIntegrand` whenever the threshold map `f` is measurable. -/
theorem measurable_posOutageIntegrand {lam₁ : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (posOutageIntegrand lam₁ f) := by
  have h1 : Measurable fun y ↦ 1 - Real.exp (-f y / lam₁) := by fun_prop
  exact h1.ite measurableSet_Ioi measurable_const

/-- Nonnegativity of `posOutageIntegrand` when `lam₁ > 0` and `f y ≥ 0` on `y > 0`. -/
theorem posOutageIntegrand_nonneg {lam₁ : ℝ} (h₁ : 0 < lam₁) {f : ℝ → ℝ}
    (hf_nn : ∀ y, 0 < y → 0 ≤ f y) (y : ℝ) :
    0 ≤ posOutageIntegrand lam₁ f y := by
  rw [posOutageIntegrand]
  split_ifs with hy
  · have harg : -f y / lam₁ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf_nn y hy)) h₁.le
    linarith [Real.exp_le_one_iff.mpr harg]
  · exact le_rfl

/-- Upper bound `posOutageIntegrand ≤ 1`. -/
theorem posOutageIntegrand_le_one {lam₁ : ℝ} {f : ℝ → ℝ} (y : ℝ) :
    posOutageIntegrand lam₁ f y ≤ 1 := by
  rw [posOutageIntegrand]
  split_ifs
  · linarith [Real.exp_pos (-f y / lam₁)]
  · exact zero_le_one

/-- `expMeasure lam₂⁻¹`-integrability of `posOutageIntegrand` for measurable nonnegative `f`. -/
theorem integrable_posOutageIntegrand {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 < y → 0 ≤ f y) :
    Integrable (posOutageIntegrand lam₁ f) (expMeasure lam₂⁻¹) := by
  have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  refine Integrable.of_bound (measurable_posOutageIntegrand hf).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (posOutageIntegrand_nonneg h₁ hf_nn y)]
  exact posOutageIntegrand_le_one y

/-- Fubini evaluation of `((expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)).real {q | q.1 < f q.2}`
as an `expMeasure lam₂⁻¹` integral. -/
theorem prod_expMeasure_real_lt_eq_integral_expMeasure {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_nn : ∀ y, 0 < y → 0 ≤ f y) :
    ((expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)).real {q : ℝ × ℝ | q.1 < f q.2} =
      ∫ y, posOutageIntegrand lam₁ f y ∂expMeasure lam₂⁻¹ := by
  have : IsProbabilityMeasure (expMeasure lam₁⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₁)
  have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  have hs : MeasurableSet {q : ℝ × ℝ | q.1 < f q.2} :=
    measurableSet_lt measurable_fst (hf.comp measurable_snd)
  have hprod : ((expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)) {q : ℝ × ℝ | q.1 < f q.2} =
      ∫⁻ y, expMeasure lam₁⁻¹ (Iio (f y)) ∂expMeasure lam₂⁻¹ :=
    Measure.prod_apply_symm hs
  have hae : (fun y ↦ expMeasure lam₁⁻¹ (Iio (f y))) =ᵐ[expMeasure lam₂⁻¹]
      fun y ↦ ENNReal.ofReal (posOutageIntegrand lam₁ f y) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₂⁻¹] with y hy
    rw [expMeasure_Iio (inv_pos.mpr h₁) (f y), posOutageIntegrand]
    simp only [hy, hf_nn y hy, ↓reduceIte]
    have harg : -(lam₁⁻¹ * f y) = -f y / lam₁ := by ring
    rw [harg]
  have hint := integrable_posOutageIntegrand h₁ h₂ hf hf_nn
  have hnn : 0 ≤ᵐ[expMeasure lam₂⁻¹] posOutageIntegrand lam₁ f :=
    ae_of_all _ (posOutageIntegrand_nonneg h₁ hf_nn)
  rw [measureReal_def, hprod, lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg (posOutageIntegrand_nonneg h₁ hf_nn))]

/-- Rewrites the `expMeasure lam₂⁻¹` integral of `posOutageIntegrand` as a Lebesgue integral over
`Ioi 0`. -/
theorem integral_posOutageIntegrand_eq_Ioi {lam₁ lam₂ : ℝ} (h₂ : 0 < lam₂)
    (f : ℝ → ℝ) :
    ∫ y, posOutageIntegrand lam₁ f y ∂expMeasure lam₂⁻¹ =
      lam₂⁻¹ * ∫ y in Ioi 0, (1 - Real.exp (-f y / lam₁)) * Real.exp (-y / lam₂) := by
  rw [expMeasure_integral_eq_Ioi h₂]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  simp only [posOutageIntegrand, mem_Ioi.mp hy, ↓reduceIte]

/-- Lebesgue `IntegrableOn` on `Ioi 0` for the exponential-weighted outage integrand. -/
theorem integrable_posOutageIntegrand_Ioi {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 < y → 0 ≤ f y) :
    IntegrableOn (fun y ↦ (1 - Real.exp (-f y / lam₁)) * Real.exp (-y / lam₂))
      (Ioi 0) volume := by
  have hint := integrable_posOutageIntegrand h₁ h₂ hf hf_nn
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi (inv_pos.mpr h₂)] at hint
  have hcongr : Set.EqOn
      (fun y ↦ (lam₂⁻¹ * Real.exp (-(lam₂⁻¹ * y))) • posOutageIntegrand lam₁ f y)
      (fun y ↦ lam₂⁻¹ * ((1 - Real.exp (-f y / lam₁)) * Real.exp (-y / lam₂))) (Ioi 0) := by
    intro y hy
    dsimp only
    simp only [posOutageIntegrand, mem_Ioi.mp hy, ↓reduceIte, smul_eq_mul]
    have harg : -(lam₂⁻¹ * y) = -y / lam₂ := by ring
    rw [harg]
    ring
  have hint' := (hint.congr_fun hcongr measurableSet_Ioi).const_mul lam₂
  have hfun : (fun y ↦ lam₂ * (lam₂⁻¹ * ((1 - Real.exp (-f y / lam₁)) * Real.exp (-y / lam₂)))) =
      fun y ↦ (1 - Real.exp (-f y / lam₁)) * Real.exp (-y / lam₂) := by
    funext y
    field_simp [h₂.ne']
  rwa [← hfun]

/-- Evaluates a `rayleighChannelLaw` event probability as an `expMeasure lam₂⁻¹` integral when it
agrees a.e. on `(0, ∞) × (0, ∞)` with `q.1 < f q.2`. -/
theorem rayleigh_real_eq_integral_of_ae_lt {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    {p : ℝ × ℝ → Prop} (hp : MeasurableSet {q : ℝ × ℝ | p q})
    {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 < y → 0 ≤ f y)
    (hiff : ∀ x y : ℝ, 0 < x → 0 < y → (p (x, y) ↔ x < f y)) :
    (rayleighChannelLaw lam₁ lam₂).real {z : Fin 2 → ℂ | p (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)} =
      ∫ y, posOutageIntegrand lam₁ f y ∂expMeasure lam₂⁻¹ := by
  rw [rayleigh_real_eq_prod h₁ h₂ hp]
  have hae : {q : ℝ × ℝ | p q} =ᵐ[(expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)]
      {q : ℝ × ℝ | q.1 < f q.2} := by
    have : IsProbabilityMeasure (expMeasure lam₁⁻¹) :=
      isProbabilityMeasure_expMeasure (inv_pos.mpr h₁)
    have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
      isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
    have hae1 : ∀ᵐ q ∂((expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)), 0 < q.1 :=
      Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_pos_expMeasure lam₁⁻¹)
    have hae2 : ∀ᵐ q ∂((expMeasure lam₁⁻¹).prod (expMeasure lam₂⁻¹)), 0 < q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_expMeasure lam₂⁻¹)
    filter_upwards [hae1, hae2] with q hq1 hq2
    exact hiff q.1 q.2 hq1 hq2
  rw [measureReal_congr hae]
  exact prod_expMeasure_real_lt_eq_integral_expMeasure h₁ h₂ hf hf_nn

end MeasureHelpers

section FirstStageSICProbabilities

/-- First-stage SIC failure probability $\mathbb{P}\{\gamma_{21} < \gamma_{\mathrm{th}}\}$
at strong user $U_1$ under `rayleighChannelLaw lam₁ lam₂`. -/
noncomputable def sicFailProb1 (α ρ_t γ_th lam₁ lam₂ : ℝ) : ℝ :=
  (rayleighChannelLaw lam₁ lam₂).real {z : Fin 2 → ℂ | sinr21 α ρ_t (‖z 0‖ ^ 2) < γ_th}

theorem sicFailProb1_def (α ρ_t γ_th lam₁ lam₂ : ℝ) :
    sicFailProb1 α ρ_t γ_th lam₁ lam₂ =
      (rayleighChannelLaw lam₁ lam₂).real {z : Fin 2 → ℂ | sinr21 α ρ_t (‖z 0‖ ^ 2) < γ_th} := by
  rfl

/-- First-stage SIC failure probability $\mathbb{P}\{\gamma_{12} < \gamma_{\mathrm{th}}\}$
at weak user $U_2$ under `rayleighChannelLaw lam₁ lam₂`. -/
noncomputable def sicFailProb2 (α ρ_t γ_th lam₁ lam₂ : ℝ) : ℝ :=
  (rayleighChannelLaw lam₁ lam₂).real {z : Fin 2 → ℂ | sinr12 α ρ_t (‖z 1‖ ^ 2) < γ_th}

theorem sicFailProb2_def (α ρ_t γ_th lam₁ lam₂ : ℝ) :
    sicFailProb2 α ρ_t γ_th lam₁ lam₂ =
      (rayleighChannelLaw lam₁ lam₂).real {z : Fin 2 → ℂ | sinr12 α ρ_t (‖z 1‖ ^ 2) < γ_th} := by
  rfl

/-- Exchange symmetry `sicFailProb2 α = sicFailProb1 (1 - α)` with swapped channel means. -/
theorem sicFailProb2_eq_sicFailProb1 {α ρ_t γ_th lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sicFailProb2 α ρ_t γ_th lam₁ lam₂ = sicFailProb1 (1 - α) ρ_t γ_th lam₂ lam₁ := by
  rw [sicFailProb2_def, sicFailProb1_def]
  have hp : MeasurableSet {q : ℝ × ℝ | sinr12 α ρ_t q.1 < γ_th} :=
    measurableSet_lt ((measurable_sinr12 α ρ_t).comp measurable_fst) measurable_const
  rw [rayleigh_real_swap h₁ h₂ hp]
  simp only [sinr12_eq_sinr21]

/-- Nonnegativity `0 ≤ sicFailProb1` of strong-user first-stage SIC failure probability. -/
theorem sicFailProb1_nonneg (α ρ_t γ_th lam₁ lam₂ : ℝ) :
    0 ≤ sicFailProb1 α ρ_t γ_th lam₁ lam₂ := by
  rw [sicFailProb1_def]
  exact measureReal_nonneg

/-- Upper bound `sicFailProb1 ≤ 1` on strong-user first-stage SIC failure probability. -/
theorem sicFailProb1_le_one (α ρ_t γ_th lam₁ lam₂ : ℝ) :
    sicFailProb1 α ρ_t γ_th lam₁ lam₂ ≤ 1 := by
  rw [sicFailProb1_def]
  exact measureReal_le_one

/-- Nonnegativity `0 ≤ sicFailProb2` of weak-user first-stage SIC failure probability. -/
theorem sicFailProb2_nonneg (α ρ_t γ_th lam₁ lam₂ : ℝ) :
    0 ≤ sicFailProb2 α ρ_t γ_th lam₁ lam₂ := by
  rw [sicFailProb2_def]
  exact measureReal_nonneg

/-- Upper bound `sicFailProb2 ≤ 1` on weak-user first-stage SIC failure probability. -/
theorem sicFailProb2_le_one (α ρ_t γ_th lam₁ lam₂ : ℝ) :
    sicFailProb2 α ρ_t γ_th lam₁ lam₂ ≤ 1 := by
  rw [sicFailProb2_def]
  exact measureReal_le_one

/-- Exact closed-form evaluation of $\mathbb{P}\{\gamma_{21} < \gamma_{\mathrm{th}}\}$:
$1 - \exp\!\left(-\frac{\gamma_{\mathrm{th}}}{Z_1 \lambda_1}\right)$ for
$\alpha < \frac{1}{1 + \gamma_{\mathrm{th}}}$ ($Z_1 > 0$) and $1$ otherwise ($Z_1 \le 0$). -/
theorem sicFailProb1_eq {α ρ_t γ_th lam₁ lam₂ : ℝ} (hα₀ : 0 ≤ α) (hρ : 0 < ρ_t)
    (hγ : 0 < γ_th) (h₁ : 0 < lam₁) (h₂ : 0 ≤ lam₂) :
    sicFailProb1 α ρ_t γ_th lam₁ lam₂ =
      if α < 1 / (1 + γ_th) then 1 - Real.exp (-γ_th / (Z1 α γ_th ρ_t * lam₁)) else 1 := by
  rw [sicFailProb1_def]
  have hlaw := hasLaw_norm_sq_rayleighChannelLaw_zero h₁ h₂
  have hm : Measurable (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2) := by fun_prop
  have hs : MeasurableSet {x : ℝ | sinr21 α ρ_t x < γ_th} :=
    measurableSet_lt (measurable_sinr21 α ρ_t) measurable_const
  have hmap : (rayleighChannelLaw lam₁ lam₂).real {z | sinr21 α ρ_t (‖z 0‖ ^ 2) < γ_th} =
      (expMeasure lam₁⁻¹).real {x : ℝ | sinr21 α ρ_t x < γ_th} := by
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq, Measure.map_apply hm hs]
    rfl
  rw [hmap]
  split_ifs with hlt
  · have hZ : 0 < Z1 α γ_th ρ_t := (Z1_pos_iff hρ hγ).2 hlt
    have hae : {x : ℝ | sinr21 α ρ_t x < γ_th} =ᵐ[expMeasure lam₁⁻¹]
        Iio (γ_th / Z1 α γ_th ρ_t) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₁⁻¹] with x hx0
      exact sinr21_lt_iff_lt_div_Z1 hα₀ hρ hx0.le hZ
    rw [measureReal_congr hae, measureReal_def, expMeasure_Iio (inv_pos.mpr h₁)]
    simp only [(div_pos hγ hZ).le, ↓reduceIte]
    rw [ENNReal.toReal_ofReal]
    · congr 2; field_simp [hZ.ne', h₁.ne']
    · have hle : -(lam₁⁻¹ * (γ_th / Z1 α γ_th ρ_t)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr h₁.le) (div_pos hγ hZ).le)
      linarith [Real.exp_le_one_iff.mpr hle]
  · have hZ : Z1 α γ_th ρ_t ≤ 0 := (Z1_nonpos_iff hρ hγ).2 (not_lt.1 hlt)
    have hae : {x : ℝ | sinr21 α ρ_t x < γ_th} =ᵐ[expMeasure lam₁⁻¹] univ := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₁⁻¹] with x hx0
      exact iff_true_intro (sinr21_lt_of_Z1_nonpos hα₀ hρ hγ hx0.le hZ)
    have : IsProbabilityMeasure (expMeasure lam₁⁻¹) :=
      isProbabilityMeasure_expMeasure (inv_pos.mpr h₁)
    rw [measureReal_congr hae]
    simp [measureReal_def]

/-- Exact closed-form evaluation of $\mathbb{P}\{\gamma_{12} < \gamma_{\mathrm{th}}\}$:
$1 - \exp\!\left(-\frac{\gamma_{\mathrm{th}}}{Z_2 \lambda_2}\right)$ for
$\frac{\gamma_{\mathrm{th}}}{1 + \gamma_{\mathrm{th}}} < \alpha$ ($Z_2 > 0$) and $1$ otherwise. -/
theorem sicFailProb2_eq {α ρ_t γ_th lam₁ lam₂ : ℝ} (hα₁ : α ≤ 1) (hρ : 0 < ρ_t)
    (hγ : 0 < γ_th) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sicFailProb2 α ρ_t γ_th lam₁ lam₂ =
      if γ_th / (1 + γ_th) < α then
        1 - Real.exp (-γ_th / (Z2 α γ_th ρ_t * lam₂))
      else 1 := by
  rw [sicFailProb2_eq_sicFailProb1 h₁ h₂,
    sicFailProb1_eq (sub_nonneg.mpr hα₁) hρ hγ h₂ h₁.le, Z2_eq_Z1]
  have hiff : 1 - α < 1 / (1 + γ_th) ↔ γ_th / (1 + γ_th) < α := by
    have hne : 1 + γ_th ≠ 0 := by linarith
    have h1 : 1 - 1 / (1 + γ_th) = γ_th / (1 + γ_th) := by
      field_simp [hne]
      ring
    constructor <;> intro h <;> linarith
  simp only [hiff]

end FirstStageSICProbabilities

section SecrecyOutageProbabilities

/-- Exact proposed-model secrecy outage probability
$S_1 = \mathbb{P}\{R_{s1} < R_{s1}^{\mathrm{th}}\}$ for strong user $U_1$ under
`rayleighChannelLaw lam₁ lam₂`. -/
noncomputable def exactSOP1 (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) : ℝ :=
  (rayleighChannelLaw lam₁ lam₂).real
    {z : Fin 2 → ℂ |
      secrecyRate (sinr11Proposed α ρ_t γ_th ζ (‖z 0‖ ^ 2)) (sinr12 α ρ_t (‖z 1‖ ^ 2)) < Rth1}

theorem exactSOP1_def (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      (rayleighChannelLaw lam₁ lam₂).real
        {z : Fin 2 → ℂ |
          secrecyRate (sinr11Proposed α ρ_t γ_th ζ (‖z 0‖ ^ 2))
            (sinr12 α ρ_t (‖z 1‖ ^ 2)) < Rth1} := by rfl

/-- Exact proposed-model secrecy outage probability
$S_2 = \mathbb{P}\{R_{s2} < R_{s2}^{\mathrm{th}}\}$ for weak user $U_2$ under
`rayleighChannelLaw lam₁ lam₂`. -/
noncomputable def exactSOP2 (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) : ℝ :=
  (rayleighChannelLaw lam₁ lam₂).real
    {z : Fin 2 → ℂ |
      secrecyRate (sinr22Proposed α ρ_t γ_th ζ (‖z 1‖ ^ 2)) (sinr21 α ρ_t (‖z 0‖ ^ 2)) < Rth2}

theorem exactSOP2_def (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      (rayleighChannelLaw lam₁ lam₂).real
        {z : Fin 2 → ℂ |
          secrecyRate (sinr22Proposed α ρ_t γ_th ζ (‖z 1‖ ^ 2))
            (sinr21 α ρ_t (‖z 0‖ ^ 2)) < Rth2} := by rfl

/-- Unclipped imperfect-SIC SINR ratio outage probability
$\mathbb{P}\!\left\{\frac{1 + \gamma_{11[P]}^i}{1 + \gamma_{12}} < \Pi_1\right\}$ from Equation
`\label{SOP_1i}` (before clearing denominators). -/
noncomputable def imperfectRatioSOP1 (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) : ℝ :=
  (rayleighChannelLaw lam₁ lam₂).real
    {z : Fin 2 → ℂ |
      (1 + sinr11Imperfect α ρ_t γ_th ζ (‖z 0‖ ^ 2)) /
        (1 + sinr12 α ρ_t (‖z 1‖ ^ 2)) < (2 : ℝ) ^ Rth1}

theorem imperfectRatioSOP1_def (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) :
    imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      (rayleighChannelLaw lam₁ lam₂).real
        {z : Fin 2 → ℂ |
          (1 + sinr11Imperfect α ρ_t γ_th ζ (‖z 0‖ ^ 2)) /
            (1 + sinr12 α ρ_t (‖z 1‖ ^ 2)) < (2 : ℝ) ^ Rth1} := by rfl

/-- Unclipped imperfect-SIC SINR ratio outage probability for $U_2$ from Equation `\label{SOP_2i}`.
-/
noncomputable def imperfectRatioSOP2 (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) : ℝ :=
  (rayleighChannelLaw lam₁ lam₂).real
    {z : Fin 2 → ℂ |
      (1 + sinr22Imperfect α ρ_t γ_th ζ (‖z 1‖ ^ 2)) /
        (1 + sinr21 α ρ_t (‖z 0‖ ^ 2)) < (2 : ℝ) ^ Rth2}

theorem imperfectRatioSOP2_def (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      (rayleighChannelLaw lam₁ lam₂).real
        {z : Fin 2 → ℂ |
          (1 + sinr22Imperfect α ρ_t γ_th ζ (‖z 1‖ ^ 2)) /
            (1 + sinr21 α ρ_t (‖z 0‖ ^ 2)) < (2 : ℝ) ^ Rth2} := by rfl

/-- Equation `\label{SOP_1i}` closed-form integral
$S_1^i = \frac{1}{\lambda_2} \int_0^\infty (1 - e^{-W_1(y)/\lambda_1}) e^{-y/\lambda_2}\,dy$. -/
noncomputable def imperfectIntegralSOP1 (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) : ℝ :=
  lam₂⁻¹ * ∫ y in Ioi 0,
    (1 - Real.exp (-quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y / lam₁)) * Real.exp (-y / lam₂)

theorem imperfectIntegralSOP1_def (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) :
    imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      lam₂⁻¹ * ∫ y in Ioi 0,
        (1 - Real.exp (-quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y / lam₁)) *
          Real.exp (-y / lam₂) := by rfl

/-- Equation `\label{SOP_2i}` closed-form integral
$S_2^i = \frac{1}{\lambda_1} \int_0^\infty (1 - e^{-W_2(y)/\lambda_2}) e^{-y/\lambda_1}\,dy$. -/
noncomputable def imperfectIntegralSOP2 (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) : ℝ :=
  lam₁⁻¹ * ∫ y in Ioi 0,
    (1 - Real.exp (-quadW2 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth2) y / lam₂)) * Real.exp (-y / lam₁)

theorem imperfectIntegralSOP2_def (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      lam₁⁻¹ * ∫ y in Ioi 0,
        (1 - Real.exp (-quadW2 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth2) y / lam₂)) *
          Real.exp (-y / lam₁) := by rfl

/-- Exchange symmetry `exactSOP2 α = exactSOP1 (1 - α)` with swapped channel means. -/
theorem exactSOP2_eq_exactSOP1 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      exactSOP1 (1 - α) ρ_t γ_th ζ Rth2 lam₂ lam₁ := by
  rw [exactSOP2_def, exactSOP1_def]
  have hp : MeasurableSet {q : ℝ × ℝ |
      secrecyRate (sinr22Proposed α ρ_t γ_th ζ q.1) (sinr21 α ρ_t q.2) < Rth2} :=
    measurableSet_lt (measurable_secrecyRate.comp
      ((measurable_sinr22Proposed α ρ_t γ_th ζ).prodMap (measurable_sinr21 α ρ_t)))
      measurable_const
  rw [rayleigh_real_swap h₁ h₂ hp]
  simp only [sinr22Proposed_eq_sinr11Proposed, sinr21_eq_sinr12]

/-- Exchange symmetry `imperfectRatioSOP2 α = imperfectRatioSOP1 (1 - α)`. -/
theorem imperfectRatioSOP2_eq_imperfectRatioSOP1 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      imperfectRatioSOP1 (1 - α) ρ_t γ_th ζ Rth2 lam₂ lam₁ := by
  rw [imperfectRatioSOP2_def, imperfectRatioSOP1_def]
  have hp : MeasurableSet {q : ℝ × ℝ |
      (1 + sinr22Imperfect α ρ_t γ_th ζ q.1) / (1 + sinr21 α ρ_t q.2) < (2 : ℝ) ^ Rth2} := by
    have hm1 : Measurable fun q : ℝ × ℝ ↦
        (1 + sinr22Imperfect α ρ_t γ_th ζ q.1) / (1 + sinr21 α ρ_t q.2) :=
      (measurable_const.add ((measurable_sinr22Imperfect α ρ_t γ_th ζ).comp measurable_fst)).div
        (measurable_const.add ((measurable_sinr21 α ρ_t).comp measurable_snd))
    exact measurableSet_lt hm1 measurable_const
  rw [rayleigh_real_swap h₁ h₂ hp]
  simp only [sinr22Imperfect_eq_sinr11Imperfect, sinr21_eq_sinr12]

/-- Exchange symmetry `imperfectIntegralSOP2 α = imperfectIntegralSOP1 (1 - α)`. -/
theorem imperfectIntegralSOP2_eq_imperfectIntegralSOP1 (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      imperfectIntegralSOP1 (1 - α) ρ_t γ_th ζ Rth2 lam₂ lam₁ := by
  rw [imperfectIntegralSOP2_def, imperfectIntegralSOP1_def]
  simp only [quadW2_eq_quadW1]

/-- Nonnegativity `0 ≤ exactSOP1` of strong-user exact secrecy outage probability. -/
theorem exactSOP1_nonneg (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) :
    0 ≤ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := measureReal_nonneg

/-- Upper bound `exactSOP1 ≤ 1` on strong-user exact secrecy outage probability. -/
theorem exactSOP1_le_one (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ ≤ 1 := measureReal_le_one

/-- Nonnegativity `0 ≤ exactSOP2` of weak-user exact secrecy outage probability. -/
theorem exactSOP2_nonneg (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    0 ≤ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := measureReal_nonneg

/-- Upper bound `exactSOP2 ≤ 1` on weak-user exact secrecy outage probability. -/
theorem exactSOP2_le_one (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ ≤ 1 := measureReal_le_one

/-- Exact `expMeasure` integral representation of `exactSOP1`. -/
theorem exactSOP1_eq_integral_expMeasure {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      ∫ y, (if 0 < y then
        1 - Real.exp (-max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y)
          (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) / lam₁) else 0) ∂expMeasure lam₂⁻¹ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  rw [exactSOP1_def]
  refine rayleigh_real_eq_integral_of_ae_lt h₁ h₂
    (measurableSet_lt (measurable_secrecyRate.comp
      ((measurable_sinr11Proposed α ρ_t γ_th ζ).prodMap (measurable_sinr12 α ρ_t)))
      measurable_const)
    (measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le).trans (le_max_right _ _))
    fun x y hx hy ↦ ?_
  have hnn1 : -1 < sinr11Proposed α ρ_t γ_th ζ x := by
    linarith [sinr11Proposed_nonneg hα₀.le hρ.le hζ hx.le (γ_th := γ_th)]
  have hnm1 : -1 < sinr12 α ρ_t y := by
    linarith [sinr12_nonneg hα₀.le hα₁.le hρ.le hy.le]
  dsimp only [Function.comp_apply, Prod.map_apply]
  rw [secrecyRate_lt_iff_ratio_lt hnm1 hnn1,
    ratio11Proposed_lt_iff_lt_max hα₀ hα₁ hρ hγ hζ hPi hx.le hy]

/-- Exact Fubini integral formula for the proposed-model strong-user SOP $S_1$. -/
theorem exactSOP1_eq_integral {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      lam₂⁻¹ * ∫ y in Ioi 0,
        (1 - Real.exp (-max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y)
          (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) / lam₁)) * Real.exp (-y / lam₂) := by
  rw [exactSOP1_eq_integral_expMeasure hα₀ hα₁ hρ hγ hζ hR h₁ h₂]
  exact integral_posOutageIntegrand_eq_Ioi h₂ _

/-- Exact `expMeasure` integral representation of `exactSOP2`. -/
theorem exactSOP2_eq_integral_expMeasure {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      ∫ y, (if 0 < y then
        1 - Real.exp (-max (quadW2 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth2) y)
          (perfectW2 α ρ_t ((2 : ℝ) ^ Rth2) y) / lam₂) else 0) ∂expMeasure lam₁⁻¹ := by
  rw [exactSOP2_eq_exactSOP1 h₁ h₂,
    exactSOP1_eq_integral_expMeasure (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ h₁]
  simp only [quadW2_eq_quadW1, perfectW2_eq_perfectW1]

/-- Exact Fubini integral formula for the proposed-model weak-user SOP $S_2$. -/
theorem exactSOP2_eq_integral {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      lam₁⁻¹ * ∫ y in Ioi 0,
        (1 - Real.exp (-max (quadW2 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth2) y)
          (perfectW2 α ρ_t ((2 : ℝ) ^ Rth2) y) / lam₂)) * Real.exp (-y / lam₁) := by
  rw [exactSOP2_eq_exactSOP1 h₁ h₂,
    exactSOP1_eq_integral (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ h₁]
  simp only [quadW2_eq_quadW1, perfectW2_eq_perfectW1]

/-- Equation `\label{SOP_1i}` holds exactly when $Z_1 \zeta \le \alpha$. -/
theorem imperfectRatioSOP1_eq_integral_expMeasure {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (hZ : Z1 α γ_th ρ_t * ζ ≤ α) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      ∫ y, (if 0 < y then
        1 - Real.exp (-quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y / lam₁) else 0)
        ∂expMeasure lam₂⁻¹ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  rw [imperfectRatioSOP1_def]
  have hm : Measurable fun q : ℝ × ℝ ↦
      (1 + sinr11Imperfect α ρ_t γ_th ζ q.1) / (1 + sinr12 α ρ_t q.2) :=
    (measurable_const.add ((measurable_sinr11Imperfect α ρ_t γ_th ζ).comp measurable_fst)).div
      (measurable_const.add ((measurable_sinr12 α ρ_t).comp measurable_snd))
  refine rayleigh_real_eq_integral_of_ae_lt h₁ h₂ (measurableSet_lt hm measurable_const)
    (measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁.le hρ hγ.le hζ hPi hy).le) fun x y hx hy ↦
      ratio11Imperfect_lt_iff_lt_quadW1 hα₀ hα₁ hρ hγ hζ hPi hZ hx.le hy

/-- Equation `\label{SOP_1i}` holds exactly when $Z_1 \zeta \le \alpha$. -/
theorem imperfectRatioSOP1_eq_integral {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (hZ : Z1 α γ_th ρ_t * ζ ≤ α) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  rw [imperfectRatioSOP1_eq_integral_expMeasure hα₀ hα₁ hρ hγ hζ hR hZ h₁ h₂,
    imperfectIntegralSOP1_def]
  exact integral_posOutageIntegrand_eq_Ioi h₂ _

/-- Equation `\label{SOP_2i}` holds exactly when $Z_2 \zeta \le 1 - \alpha$. -/
theorem imperfectRatioSOP2_eq_integral {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (hZ : Z2 α γ_th ρ_t * ζ ≤ 1 - α) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [imperfectRatioSOP2_eq_imperfectRatioSOP1 h₁ h₂,
    imperfectIntegralSOP2_eq_imperfectIntegralSOP1]
  rw [Z2_eq_Z1] at hZ
  exact imperfectRatioSOP1_eq_integral (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR hZ h₂ h₁

/-- Pole-tail correction for Equation `\label{SOP_1i}` when $Z_1 \zeta > \alpha$:
the unclipped SINR-ratio probability exceeds the quadratic-root integral by the exact pole
exponential tail $\exp(-x_{\mathrm{pole},1} / \lambda_1)$. -/
theorem imperfectRatioSOP1_eq_integral_add_pole {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (hZ : α < Z1 α γ_th ρ_t * ζ) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ +
        Real.exp (-imperfectPole1 α ρ_t γ_th ζ / lam₁) := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  set xp := imperfectPole1 α ρ_t γ_th ζ
  have hxp : 0 < xp := imperfectPole1_pos hρ hγ hζ hZ
  let μ := expMeasure lam₁⁻¹
  let ν := expMeasure lam₂⁻¹
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure (inv_pos.mpr h₁)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  rw [imperfectRatioSOP1_def]
  have hp : MeasurableSet {q : ℝ × ℝ |
      (1 + sinr11Imperfect α ρ_t γ_th ζ q.1) / (1 + sinr12 α ρ_t q.2) < (2 : ℝ) ^ Rth1} := by
    have hm : Measurable fun q : ℝ × ℝ ↦
        (1 + sinr11Imperfect α ρ_t γ_th ζ q.1) / (1 + sinr12 α ρ_t q.2) :=
      (measurable_const.add ((measurable_sinr11Imperfect α ρ_t γ_th ζ).comp measurable_fst)).div
        (measurable_const.add ((measurable_sinr12 α ρ_t).comp measurable_snd))
    exact measurableSet_lt hm measurable_const
  rw [rayleigh_real_eq_prod h₁ h₂ hp]
  let s₁ : Set (ℝ × ℝ) := {q | q.1 < quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) q.2}
  let s₂ : Set (ℝ × ℝ) := {q | xp < q.1}
  have hs₁ : MeasurableSet s₁ :=
    measurableSet_lt measurable_fst
      ((measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1)).comp measurable_snd)
  have hs₂ : MeasurableSet s₂ := measurableSet_lt measurable_const measurable_fst
  have hae1 : ∀ᵐ q ∂(μ.prod ν), 0 < q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_pos_expMeasure lam₁⁻¹)
  have hae2 : ∀ᵐ q ∂(μ.prod ν), 0 < q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_expMeasure lam₂⁻¹)
  have hae_ne : ∀ᵐ q ∂(μ.prod ν), q.1 ≠ xp := by
    have hne : ∀ᵐ x ∂μ, x ≠ xp := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬a ≠ xp} = {xp} := by ext a; simp
      rw [hset, measure_singleton]
    exact Measure.quasiMeasurePreserving_fst.ae hne
  have hae_union : {q : ℝ × ℝ |
      (1 + sinr11Imperfect α ρ_t γ_th ζ q.1) / (1 + sinr12 α ρ_t q.2) < (2 : ℝ) ^ Rth1}
      =ᵐ[μ.prod ν] (s₁ ∪ s₂) := by
    filter_upwards [hae1, hae2, hae_ne] with q hq1 hq2 hqne
    exact ratio11Imperfect_lt_iff_of_mul_gt hα₀ hα₁ hρ hγ hζ hPi hZ hq1.le hq2 hqne
  have hdisj : Disjoint (s₁ ∩ {q : ℝ × ℝ | 0 < q.2}) (s₂ ∩ {q : ℝ × ℝ | 0 < q.2}) := by
    rw [Set.disjoint_left]
    rintro q ⟨hq1, hq2⟩ ⟨hqx, _⟩
    have hlt := quadW1_lt_imperfectPole1 hα₀ hα₁ hρ hγ hζ hPi hq2 hZ
    linarith [show q.1 < quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) q.2 from hq1,
      show xp < q.1 from hqx]
  have hae_pos : (s₁ ∪ s₂) =ᵐ[μ.prod ν]
      ((s₁ ∩ {q : ℝ × ℝ | 0 < q.2}) ∪ (s₂ ∩ {q : ℝ × ℝ | 0 < q.2})) := by
    filter_upwards [hae2] with q hq2
    simp [hq2]
  have hs_pos : MeasurableSet {q : ℝ × ℝ | 0 < q.2} :=
    measurableSet_lt measurable_const measurable_snd
  rw [measureReal_congr hae_union, measureReal_congr hae_pos,
    measureReal_union hdisj (hs₂.inter hs_pos)]
  have hs₁_ae : (s₁ ∩ {q : ℝ × ℝ | 0 < q.2}) =ᵐ[μ.prod ν] s₁ := by
    filter_upwards [hae2] with q hq2
    simp [hq2]
  have hs₂_ae : (s₂ ∩ {q : ℝ × ℝ | 0 < q.2}) =ᵐ[μ.prod ν] (Ioi xp ×ˢ univ) := by
    filter_upwards [hae2] with q hq2
    simp [s₂, hq2]
  have huniv : ν.real univ = 1 := by simp [measureReal_def]
  rw [measureReal_congr hs₁_ae, measureReal_congr hs₂_ae,
    prod_expMeasure_real_lt_eq_integral_expMeasure h₁ h₂
      (measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
      (fun y hy ↦ (quadW1_pos hα₀ hα₁ hρ hγ hζ hPi hy).le),
    integral_posOutageIntegrand_eq_Ioi h₂ _, ← imperfectIntegralSOP1_def]
  congr 1
  rw [measureReal_prod_prod, huniv, mul_one,
    TauCeti.Probability.measureReal_Ioi_expMeasure (inv_pos.mpr h₁)]
  simp only [hxp.le, ↓reduceIte]
  congr 1
  ring

/-- Pole-tail correction for Equation `\label{SOP_2i}` when $Z_2 \zeta > 1 - \alpha$. -/
theorem imperfectRatioSOP2_eq_integral_add_pole {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (hZ : 1 - α < Z2 α γ_th ρ_t * ζ) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ +
        Real.exp (-imperfectPole2 α ρ_t γ_th ζ / lam₂) := by
  rw [imperfectRatioSOP2_eq_imperfectRatioSOP1 h₁ h₂,
    imperfectIntegralSOP2_eq_imperfectIntegralSOP1, imperfectPole2_eq_imperfectPole1]
  rw [Z2_eq_Z1] at hZ
  exact imperfectRatioSOP1_eq_integral_add_pole (sub_pos.mpr hα₁) (sub_le_self 1 hα₀)
    hρ hγ hζ hR hZ h₂ h₁

end SecrecyOutageProbabilities

end Papers.arxiv_2308_08804

end
