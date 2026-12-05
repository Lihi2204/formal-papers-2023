module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13116.Gaussian

import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Single-Letter Gaussian Converse, Witness, and Zero-Rate Regime

This module formalizes the single-letter and zero-rate ingredients for the bivariate standard
Gaussian source `bivariateGaussianLaw η` with squared-error distortion `sqDist` from Section VI
(`\label{sec:gaussian}`, `\label{theorem:gaussian}`) of `arXiv:2305.13116v1`:

1. **Gaussian rate formulas**: `gaussianRateFormula`, `gaussianInfRate`, nonnegativity on
   `(0, 2 - 2|η|]`, threshold vanishing, and left-continuity
   `tendsto_gaussianRateFormula_nhdsWithin`.
2. **Single-letter E-D converse**: `condMutualInfoRV_ge_of_inSingleLetterDomainED_gaussian` via
   the mutual-information chain rule, data processing on $X - (Z, V) - Y$, and the
   Donsker–Varadhan variational bound against `(gaussianReal 0 1).prod (gaussianReal 0 1)`.
3. **Single-letter D achievability witness**: `exists_gaussian_singleLetter_witness` for
   `η ∈ Set.Ioo (-1) 1`, `0 < Δ < 2 - 2 * |η|` using a 3-dimensional Gaussian linear map and
   `toReal_mutualInfoRV_block_multivariateGaussian`.
4. **Zero-rate perfect-realism regime**: `zero_mem_achievableSetDInfPerfect_of_ge` for
   `2 - 2 * |η| ≤ Δ` via deterministic $Y_t = \mathrm{sgn}(\eta) Z_t$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2305_13116

section RateFormulas

/-- Gaussian rate formula
$R_G(\eta, \Delta) = \frac{1}{2} \log_2 \frac{1 - \eta^2}{1 - (1 - \Delta / 2)^2}$ (in bits). -/
def gaussianRateFormula (η Δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2)) / Real.log 2

theorem gaussianRateFormula_def :
    gaussianRateFormula = fun η Δ ↦
      (1 / 2 : ℝ) * Real.log ((1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2)) / Real.log 2 := (rfl)

@[simp] theorem gaussianRateFormula_apply (η Δ : ℝ) :
    gaussianRateFormula η Δ =
      (1 / 2 : ℝ) * Real.log ((1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2)) / Real.log 2 := (rfl)

/-- Infimal Gaussian rate function with infinite common randomness: `gaussianRateFormula η Δ` for
`Δ < 2 - 2 * |η|`, and `0` for `2 - 2 * |η| ≤ Δ`. -/
def gaussianInfRate (η Δ : ℝ) : ℝ :=
  if Δ < 2 - 2 * |η| then gaussianRateFormula η Δ else 0

theorem gaussianInfRate_def :
    gaussianInfRate = fun η Δ ↦ if Δ < 2 - 2 * |η| then gaussianRateFormula η Δ else 0 := (rfl)

@[simp] theorem gaussianInfRate_apply (η Δ : ℝ) :
    gaussianInfRate η Δ = if Δ < 2 - 2 * |η| then gaussianRateFormula η Δ else 0 := (rfl)

/-- At the threshold $\Delta = 2 - 2|\eta|$, `gaussianRateFormula` evaluates to `0`. -/
theorem gaussianRateFormula_at_threshold (η : ℝ) :
    gaussianRateFormula η (2 - 2 * |η|) = 0 := by
  rw [gaussianRateFormula_apply]
  have h1 : (1 - (2 - 2 * |η|) / 2) ^ 2 = η ^ 2 := by
    have : 1 - (2 - 2 * |η|) / 2 = |η| := by ring
    rw [this, sq_abs]
  rw [h1]
  by_cases h0 : 1 - η ^ 2 = 0
  · simp [h0]
  · rw [div_self h0, Real.log_one, mul_zero, zero_div]

/-- Nonnegativity of `gaussianRateFormula η Δ` on `η ∈ (-1, 1)` and `0 < Δ ≤ 2 - 2 * |η|`. -/
theorem gaussianRateFormula_nonneg {η Δ : ℝ} (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ 2 - 2 * |η|) : 0 ≤ gaussianRateFormula η Δ := by
  have habs_lt : |η| < 1 := abs_lt.mpr hη
  have hρ_ge : |η| ≤ 1 - Δ / 2 := by linarith
  have hρ_lt : 1 - Δ / 2 < 1 := by linarith
  have hη2_le_ρ2 : η ^ 2 ≤ (1 - Δ / 2) ^ 2 := by
    have : |η| ^ 2 ≤ (1 - Δ / 2) ^ 2 := sq_le_sq' (by linarith [abs_nonneg η]) hρ_ge
    simpa [sq_abs] using this
  have hden_pos : 0 < 1 - (1 - Δ / 2) ^ 2 := by
    have h0 : 0 ≤ 1 - Δ / 2 := le_trans (abs_nonneg η) hρ_ge
    nlinarith
  have hle : 1 ≤ (1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2) := by
    rw [one_le_div hden_pos]; linarith
  rw [gaussianRateFormula_apply]
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hle)) (Real.log_pos one_lt_two).le

/-- Nonnegativity of `gaussianInfRate η Δ` for `η ∈ (-1, 1)` and `0 < Δ`. -/
theorem gaussianInfRate_nonneg {η Δ : ℝ} (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ) :
    0 ≤ gaussianInfRate η Δ := by
  rw [gaussianInfRate_apply]
  split_ifs with h
  · exact gaussianRateFormula_nonneg hη hΔ0 h.le
  · exact le_rfl

/-- Above threshold `2 - 2 * |η| ≤ Δ`, `gaussianInfRate η Δ = 0`. -/
theorem gaussianInfRate_eq_zero_of_ge {η Δ : ℝ} (hΔ : 2 - 2 * |η| ≤ Δ) :
    gaussianInfRate η Δ = 0 := by
  rw [gaussianInfRate_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hΔ)

/-- Continuity of `Δ ↦ gaussianRateFormula η Δ` at every `Δ ∈ (0, 2 - 2 * |η|]`. -/
theorem continuousAt_gaussianRateFormula {η Δ : ℝ} (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ 2 - 2 * |η|) : ContinuousAt (gaussianRateFormula η) Δ := by
  have habs_lt : |η| < 1 := abs_lt.mpr hη
  have hη_pos : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  have hρ_nonneg : 0 ≤ 1 - Δ / 2 := by linarith [abs_nonneg η]
  have hρ_lt : 1 - Δ / 2 < 1 := by linarith
  have hden_pos : 0 < 1 - (1 - Δ / 2) ^ 2 := by nlinarith
  have hratio_ne : (1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2) ≠ 0 := (div_pos hη_pos hden_pos).ne'
  have hden_cont : ContinuousAt (fun t : ℝ ↦ 1 - (1 - t / 2) ^ 2) Δ := by fun_prop
  have hdiv_cont : ContinuousAt (fun t : ℝ ↦ (1 - η ^ 2) / (1 - (1 - t / 2) ^ 2)) Δ :=
    continuousAt_const.div hden_cont hden_pos.ne'
  have hlog_cont :
      ContinuousAt (fun t : ℝ ↦ Real.log ((1 - η ^ 2) / (1 - (1 - t / 2) ^ 2))) Δ :=
    ContinuousAt.comp (g := Real.log)
      (f := fun t : ℝ ↦ (1 - η ^ 2) / (1 - (1 - t / 2) ^ 2))
      (Real.continuousAt_log hratio_ne) hdiv_cont
  rw [gaussianRateFormula_def]
  exact ((continuousAt_const.mul hlog_cont).div_const (Real.log 2))

/-- Left-limit continuity of `Δ' ↦ gaussianRateFormula η Δ'` as `Δ' → Δ` within `Set.Ioo 0 Δ`. -/
theorem tendsto_gaussianRateFormula_nhdsWithin {η Δ : ℝ} (hη : η ∈ Set.Ioo (-1) 1)
    (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 2 - 2 * |η|) :
    Tendsto (gaussianRateFormula η) (𝓝[Set.Ioo 0 Δ] Δ) (𝓝 (gaussianRateFormula η Δ)) :=
  (continuousAt_gaussianRateFormula hη hΔ0 hΔ).tendsto.mono_left nhdsWithin_le_nhds

end RateFormulas

section SharedHelpers

private lemma mutualInfoRV_prod_swap_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P = mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P :=
  le_antisymm
    (mutualInfoRV_comp_le (X := X) (Y := fun ω ↦ (Z ω, Y ω)) (f := id) (g := Prod.swap)
      hX (hZ.prodMk hY) measurable_id measurable_swap)
    (mutualInfoRV_comp_le (X := X) (Y := fun ω ↦ (Y ω, Z ω)) (f := id) (g := Prod.swap)
      hX (hY.prodMk hZ) measurable_id measurable_swap)

private lemma mutualInfo_bivariateGaussianLaw {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) :
    mutualInfo (bivariateGaussianLaw η) = ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) := by
  have h : (bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ (p.1, p.2)) = bivariateGaussianLaw η := by
    rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id from funext fun ⟨_, _⟩ ↦ rfl, Measure.map_id]
  simpa only [mutualInfoRV_def, h] using mutualInfoRV_bivariateGaussianLaw hη

private lemma condMutualInfoRV_map {Ω Ω' α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ψ : Ω → Ω'} (hψ : Measurable ψ)
    {X : Ω' → α} {Y : Ω' → β} {Z : Ω' → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    have : IsFiniteMeasure (μ.map ψ) := Measure.isFiniteMeasure_map μ ψ
    condMutualInfoRV X Y Z (μ.map ψ) = condMutualInfoRV (X ∘ ψ) (Y ∘ ψ) (Z ∘ ψ) μ := by
  dsimp only
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  dsimp only
  have hmap : (μ.map ψ).map (fun ω ↦ (Z ω, (X ω, Y ω))) =
      μ.map (fun ω ↦ ((Z ∘ ψ) ω, ((X ∘ ψ) ω, (Y ∘ ψ) ω))) :=
    Measure.map_map (hZ.prodMk (hX.prodMk hY)) hψ
  simp only [hmap]

private lemma memLp_two_fst_snd_bivariateGaussianLaw {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (bivariateGaussianLaw η) ∧
      MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (bivariateGaussianLaw η) := by
  have h1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (bivariateGaussianLaw η) := by
    rw [show (Prod.fst : ℝ × ℝ → ℝ) = id ∘ Prod.fst from rfl,
      ← memLp_map_measure_iff (μ := bivariateGaussianLaw η) (f := Prod.fst)
        aestronglyMeasurable_id measurable_fst.aemeasurable]
    change MemLp id 2 (bivariateGaussianLaw η).fst
    rw [fst_bivariateGaussianLaw hη]
    exact memLp_id_gaussianReal 2
  have h2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (bivariateGaussianLaw η) := by
    rw [show (Prod.snd : ℝ × ℝ → ℝ) = id ∘ Prod.snd from rfl,
      ← memLp_map_measure_iff (μ := bivariateGaussianLaw η) (f := Prod.snd)
        aestronglyMeasurable_id measurable_snd.aemeasurable]
    change MemLp id 2 (bivariateGaussianLaw η).snd
    rw [snd_bivariateGaussianLaw hη]
    exact memLp_id_gaussianReal 2
  exact ⟨h1, h2⟩

end SharedHelpers

section GaussianConverse

private def donskerTestFun (ρ : ℝ) (xy : ℝ × ℝ) : ℝ :=
  -2⁻¹ * Real.log (1 - ρ ^ 2) -
    (ρ ^ 2 * (xy.1 ^ 2 + xy.2 ^ 2) - 2 * ρ * xy.1 * xy.2) / (2 * (1 - ρ ^ 2))

private lemma gaussianPDFReal_mul_exp_donsker {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) (x y : ℝ) :
    let v : ℝ≥0 := ⟨1 - ρ ^ 2, by nlinarith [hρ.1, hρ.2]⟩
    gaussianPDFReal 0 1 y * Real.exp (donskerTestFun ρ (x, y)) =
      gaussianPDFReal (ρ * x) v y := by
  intro v
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hv_coe : (v : ℝ) = 1 - ρ ^ 2 := rfl
  rw [gaussianPDFReal, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, hv_coe]
  have hexp_log : Real.exp (-2⁻¹ * Real.log (1 - ρ ^ 2)) = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
    congr 1; ring
  have hsqrt : Real.sqrt (2 * Real.pi * (1 - ρ ^ 2)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ ^ 2) :=
    Real.sqrt_mul (by positivity) (1 - ρ ^ 2)
  have hquad : -(y ^ 2 / (2 * 1)) +
      -((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))) =
      -(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2)) := by
    field_simp [hpos.ne']; ring
  dsimp only [donskerTestFun]
  rw [sub_eq_add_neg, Real.exp_add]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / (2 * 1)) *
        (Real.exp (-2⁻¹ * Real.log (1 - ρ ^ 2)) *
          Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2)))))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2⁻¹ * Real.log (1 - ρ ^ 2))) *
          (Real.exp (-(y ^ 2) / (2 * 1)) *
            Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))) := by
        ring
    _ = (Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ ^ 2))⁻¹ *
          Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) := by
        rw [hexp_log, mul_inv, neg_div, ← Real.exp_add, hquad]
    _ = (Real.sqrt (2 * Real.pi * (1 - ρ ^ 2)))⁻¹ *
          Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) := by rw [hsqrt]

private lemma integrable_and_integral_exp_donsker {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    Integrable (fun xy ↦ Real.exp (donskerTestFun ρ xy)) ν ∧
      ∫ xy, Real.exp (donskerTestFun ρ xy) ∂ν = 1 := by
  intro ν
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let v : ℝ≥0 := ⟨1 - ρ ^ 2, hpos.le⟩
  have hv : v ≠ 0 := fun h0 ↦ hpos.ne' (congrArg NNReal.toReal h0)
  have hm_f : Measurable (donskerTestFun ρ) := by unfold donskerTestFun; fun_prop
  have hm_exp : Measurable fun xy : ℝ × ℝ ↦ Real.exp (donskerTestFun ρ xy) :=
    Real.measurable_exp.comp hm_f
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (donskerTestFun ρ (x, y))) ∂(gaussianReal 0 1) = 1 := by
    intro x
    have hm_y : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (donskerTestFun ρ (x, y))) :=
      ENNReal.measurable_ofReal.comp (hm_exp.comp (measurable_const.prodMk measurable_id))
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) hm_y]
    have hcongr : (gaussianPDF 0 1 * fun y ↦ ENNReal.ofReal (Real.exp (donskerTestFun ρ (x, y)))) =
        fun y : ℝ ↦ ENNReal.ofReal (gaussianPDFReal (ρ * x) v y) := by
      funext y
      rw [Pi.mul_apply, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y),
        gaussianPDFReal_mul_exp_donsker hρ x y]
    rw [hcongr, lintegral_gaussianPDFReal_eq_one (ρ * x) hv]
  have hlint : ∫⁻ xy : ℝ × ℝ, ENNReal.ofReal (Real.exp (donskerTestFun ρ xy)) ∂ν = 1 := by
    dsimp only [ν]
    rw [lintegral_prod (f := fun xy : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (donskerTestFun ρ xy)))
      (ENNReal.measurable_ofReal.comp hm_exp :
        Measurable fun xy : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (donskerTestFun ρ xy))).aemeasurable]
    simp_rw [hinner, lintegral_const, measure_univ, one_mul]
  have hint : Integrable (fun xy : ℝ × ℝ ↦ Real.exp (donskerTestFun ρ xy)) ν := by
    refine ⟨hm_exp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr_norm : (fun xy : ℝ × ℝ ↦ ‖Real.exp (donskerTestFun ρ xy)‖ₑ) =
        fun xy : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (donskerTestFun ρ xy)) := by
      funext xy; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [hcongr_norm, hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ xy, Real.exp (donskerTestFun ρ xy) ∂ν) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
      hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    zero_le_one).mp hof

/-- **Single-letter Gaussian E-D converse** (`\label{sec:gaussian}`): for `η ∈ (-1, 1)`,
`0 < Δ < 2 - 2 * |η|`, and any `p ∈ InSingleLetterDomainED (bivariateGaussianLaw η) 𝒱 p` with
expected squared-error distortion `≤ Δ`,
`ENNReal.ofReal (2⁻¹ * Real.log ((1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2))) ≤
condMutualInfoRV slX slV slZ p`. -/
theorem condMutualInfoRV_ge_of_inSingleLetterDomainED_gaussian {η Δ : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ) (hΔ : Δ < 2 - 2 * |η|)
    {𝒱 : Type*} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    {p : Measure (ℝ × ℝ × 𝒱 × ℝ)} (hp : InSingleLetterDomainED (bivariateGaussianLaw η) 𝒱 p)
    (hdist : ∫⁻ q, ENNReal.ofReal (sqDist (slX q) (slY q)) ∂p ≤ ENNReal.ofReal Δ) :
    have : IsProbabilityMeasure p := hp.isProbabilityMeasure
    have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
    ENNReal.ofReal (2⁻¹ * Real.log ((1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2))) ≤
      condMutualInfoRV slX slV slZ p := by
  have : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  let ρ : ℝ := 1 - Δ / 2
  have habs_lt : |η| < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (abs_nonneg η) habs_lt
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hρ_mem : ρ ∈ Set.Ioo (-1) 1 := ⟨by linarith, hρ_lt⟩
  have hη2_lt_ρ2 : η ^ 2 < ρ ^ 2 := by
    have : |η| ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg η]) habs_lt
    simpa [sq_abs] using this
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ_mem.1, hρ_mem.2]
  have h1η2_pos : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  let μ : Measure (ℝ × ℝ) := p.map fun q ↦ (slX q, slY q)
  let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (measurable_slX.prodMk measurable_slY) .univ,
      preimage_univ, measure_univ]⟩
  have hμ_fst : μ.fst = gaussianReal 0 1 := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_slX.prodMk measurable_slY)]
    have hcomp : Prod.fst ∘ (fun q : ℝ × ℝ × 𝒱 × ℝ ↦ (slX q, slY q)) =
        Prod.fst ∘ (fun q ↦ (slX q, slZ q)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_slX.prodMk measurable_slZ),
      hp.map_XZ, ← Measure.fst, fst_bivariateGaussianLaw hη]
  have hμ_snd : μ.snd = gaussianReal 0 1 := by
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_slX.prodMk measurable_slY)]
    exact hp.map_Y.trans (fst_bivariateGaussianLaw hη)
  have hmem_fst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ := by
    rw [show (Prod.fst : ℝ × ℝ → ℝ) = id ∘ Prod.fst from rfl,
      ← memLp_map_measure_iff (μ := μ) (f := Prod.fst) aestronglyMeasurable_id
        measurable_fst.aemeasurable]
    change MemLp id 2 μ.fst; rw [hμ_fst]; exact memLp_id_gaussianReal 2
  have hmem_snd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ := by
    rw [show (Prod.snd : ℝ × ℝ → ℝ) = id ∘ Prod.snd from rfl,
      ← memLp_map_measure_iff (μ := μ) (f := Prod.snd) aestronglyMeasurable_id
        measurable_snd.aemeasurable]
    change MemLp id 2 μ.snd; rw [hμ_snd]; exact memLp_id_gaussianReal 2
  have hint_sq1 : Integrable (fun xy : ℝ × ℝ ↦ xy.1 ^ 2) μ := hmem_fst.integrable_sq
  have hint_sq2 : Integrable (fun xy : ℝ × ℝ ↦ xy.2 ^ 2) μ := hmem_snd.integrable_sq
  have hint_mul : Integrable (fun xy : ℝ × ℝ ↦ xy.1 * xy.2) μ := hmem_fst.integrable_mul hmem_snd
  have hint_sq1_val : ∫ xy : ℝ × ℝ, xy.1 ^ 2 ∂μ = 1 := by
    rw [← integral_map (φ := Prod.fst) (f := fun x : ℝ ↦ x ^ 2)
      measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable]
    change ∫ x, x ^ 2 ∂μ.fst = 1; rw [hμ_fst, integral_sq_gaussianReal]; norm_num
  have hint_sq2_val : ∫ xy : ℝ × ℝ, xy.2 ^ 2 ∂μ = 1 := by
    rw [← integral_map (φ := Prod.snd) (f := fun y : ℝ ↦ y ^ 2)
      measurable_snd.aemeasurable (continuous_pow 2).aestronglyMeasurable]
    change ∫ y, y ^ 2 ∂μ.snd = 1; rw [hμ_snd, integral_sq_gaussianReal]; norm_num
  have hdist_μ : ∫ xy : ℝ × ℝ, (xy.1 - xy.2) ^ 2 ∂μ ≤ Δ := by
    have hlint_eq : ∫⁻ xy : ℝ × ℝ, ENNReal.ofReal ((xy.1 - xy.2) ^ 2) ∂μ =
        ∫⁻ q, ENNReal.ofReal (sqDist (slX q) (slY q)) ∂p := by
      rw [lintegral_map (by fun_prop) (measurable_slX.prodMk measurable_slY)]
      simp only [sqDist_apply]
    have hint_diff : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 - xy.2) ^ 2) μ := by
      have heq : (fun xy : ℝ × ℝ ↦ (xy.1 - xy.2) ^ 2) =
          fun xy ↦ (xy.1 ^ 2 + xy.2 ^ 2) - 2 * (xy.1 * xy.2) := by funext xy; ring
      rw [heq]; exact (hint_sq1.add hint_sq2).sub (hint_mul.const_mul 2)
    have hof_le : ENNReal.ofReal (∫ xy : ℝ × ℝ, (xy.1 - xy.2) ^ 2 ∂μ) ≤ ENNReal.ofReal Δ := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ sq_nonneg _),
        hlint_eq]
      exact hdist
    exact (ENNReal.ofReal_le_ofReal_iff hΔ0.le).mp hof_le
  have hγ_ge : ρ ≤ ∫ xy : ℝ × ℝ, xy.1 * xy.2 ∂μ := by
    have hexp : (fun xy : ℝ × ℝ ↦ (xy.1 - xy.2) ^ 2) =
        fun xy ↦ (xy.1 ^ 2 + xy.2 ^ 2) - 2 * (xy.1 * xy.2) := by funext xy; ring
    have hsum_int : Integrable (fun xy : ℝ × ℝ ↦ xy.1 ^ 2 + xy.2 ^ 2) μ :=
      hint_sq1.add hint_sq2
    have hmul_int : Integrable (fun xy : ℝ × ℝ ↦ 2 * (xy.1 * xy.2)) μ :=
      hint_mul.const_mul 2
    have hval : ∫ xy : ℝ × ℝ, (xy.1 - xy.2) ^ 2 ∂μ =
        2 - 2 * ∫ xy : ℝ × ℝ, xy.1 * xy.2 ∂μ := by
      rw [hexp, integral_sub hsum_int hmul_int, integral_add hint_sq1 hint_sq2,
        integral_const_mul, hint_sq1_val, hint_sq2_val]
      ring
    dsimp [ρ]; linarith
  have hint_f : Integrable (donskerTestFun ρ) μ := by
    have hf_eq : donskerTestFun ρ = fun xy : ℝ × ℝ ↦
        -2⁻¹ * Real.log (1 - ρ ^ 2) -
          (ρ ^ 2 / (2 * (1 - ρ ^ 2))) * (xy.1 ^ 2 + xy.2 ^ 2) +
          (ρ / (1 - ρ ^ 2)) * (xy.1 * xy.2) := by
      funext xy; dsimp [donskerTestFun]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hf_eq]
    exact ((integrable_const _).sub ((hint_sq1.add hint_sq2).const_mul _)).add
      (hint_mul.const_mul _)
  have hint_f_ge : -2⁻¹ * Real.log (1 - ρ ^ 2) ≤ ∫ xy, donskerTestFun ρ xy ∂μ := by
    have hf_eq : donskerTestFun ρ = fun xy : ℝ × ℝ ↦
        (-2⁻¹ * Real.log (1 - ρ ^ 2) -
          (ρ ^ 2 / (2 * (1 - ρ ^ 2))) * (xy.1 ^ 2 + xy.2 ^ 2)) +
          (ρ / (1 - ρ ^ 2)) * (xy.1 * xy.2) := by
      funext xy; dsimp [donskerTestFun]; simp only [div_eq_mul_inv, mul_inv]; ring
    have h1a : Integrable (fun _ : ℝ × ℝ ↦ -2⁻¹ * Real.log (1 - ρ ^ 2)) μ :=
      integrable_const _
    have h1b : Integrable (fun xy : ℝ × ℝ ↦
        (ρ ^ 2 / (2 * (1 - ρ ^ 2))) * (xy.1 ^ 2 + xy.2 ^ 2)) μ :=
      (hint_sq1.add hint_sq2).const_mul _
    have h1 : Integrable (fun xy : ℝ × ℝ ↦
        -2⁻¹ * Real.log (1 - ρ ^ 2) -
          (ρ ^ 2 / (2 * (1 - ρ ^ 2))) * (xy.1 ^ 2 + xy.2 ^ 2)) μ :=
      h1a.sub h1b
    have h2 : Integrable (fun xy : ℝ × ℝ ↦ (ρ / (1 - ρ ^ 2)) * (xy.1 * xy.2)) μ :=
      hint_mul.const_mul _
    rw [hf_eq, integral_add h1 h2, integral_sub h1a h1b,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_add hint_sq1 hint_sq2, hint_sq1_val, hint_sq2_val, integral_const_mul]
    have hgap : 0 ≤ (ρ / (1 - ρ ^ 2)) * (∫ xy : ℝ × ℝ, xy.1 * xy.2 ∂μ - ρ) :=
      mul_nonneg (div_nonneg hρ_pos.le h1ρ2_pos.le) (sub_nonneg.mpr hγ_ge)
    have hid : -2⁻¹ * Real.log (1 - ρ ^ 2) - ρ ^ 2 / (2 * (1 - ρ ^ 2)) * (1 + 1) +
        ρ / (1 - ρ ^ 2) * ∫ xy : ℝ × ℝ, xy.1 * xy.2 ∂μ =
        -2⁻¹ * Real.log (1 - ρ ^ 2) +
          (ρ / (1 - ρ ^ 2)) * (∫ xy : ℝ × ℝ, xy.1 * xy.2 ∂μ - ρ) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    linarith
  obtain ⟨hexp_int, hexp_val⟩ := integrable_and_integral_exp_donsker hρ_mem
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hint_f hexp_int
  rw [hexp_val, Real.log_one, sub_zero] at hdv
  have hmi_XY_ge : ENNReal.ofReal (-2⁻¹ * Real.log (1 - ρ ^ 2)) ≤ mutualInfoRV slX slY p := by
    have hnu_eq : μ.fst.prod μ.snd = ν := by rw [hμ_fst, hμ_snd]
    rw [mutualInfoRV_def, mutualInfo_def]
    change ENNReal.ofReal (-2⁻¹ * Real.log (1 - ρ ^ 2)) ≤ klDiv μ (μ.fst.prod μ.snd)
    rw [hnu_eq]
    exact (ENNReal.ofReal_le_ofReal hint_f_ge).trans hdv
  have hchain_XZV : mutualInfoRV slX (fun q ↦ (slZ q, slV q)) p =
      ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) + condMutualInfoRV slX slV slZ p := by
    have hXZ : mutualInfoRV slX slZ p = ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) := by
      rw [mutualInfoRV_def, hp.map_XZ, mutualInfo_bivariateGaussianLaw hη]
    rw [mutualInfoRV_prod_swap_right measurable_slX.aemeasurable measurable_slZ.aemeasurable
        measurable_slV.aemeasurable,
      mutualInfoRV_prod_right_eq_add measurable_slX.aemeasurable measurable_slV.aemeasurable
        measurable_slZ.aemeasurable, hXZ]
  have hdpi : mutualInfoRV slX slY p ≤ mutualInfoRV slX (fun q ↦ (slZ q, slV q)) p := by
    have h0 : condMutualInfoRV slX slY (fun q ↦ (slZ q, slV q)) p = 0 :=
      (condIndepFun_slX_slY_slZV_iff_condMutualInfoRV_eq_zero p).mp hp.markov_XZVY
    have hchain := mutualInfoRV_prod_right_eq_add measurable_slX.aemeasurable
      measurable_slY.aemeasurable (measurable_slZ.prodMk measurable_slV).aemeasurable (P := p)
    rw [h0, add_zero] at hchain
    have hle := mutualInfoRV_comp_le (P := p) (f := id) (g := Prod.fst)
      measurable_slX.aemeasurable
      (measurable_slY.prodMk (measurable_slZ.prodMk measurable_slV)).aemeasurable
      measurable_id measurable_fst
    exact hle.trans hchain.le
  have hsum_le : ENNReal.ofReal (-2⁻¹ * Real.log (1 - ρ ^ 2)) ≤
      ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) + condMutualInfoRV slX slV slZ p :=
    le_trans hmi_XY_ge (le_trans hdpi hchain_XZV.le)
  have ha_nonneg : 0 ≤ -2⁻¹ * Real.log (1 - η ^ 2) := by
    have hlog_le : Real.log (1 - η ^ 2) ≤ 0 :=
      Real.log_nonpos h1η2_pos.le (by nlinarith [sq_nonneg η])
    nlinarith
  have hb_nonneg : 0 ≤ 2⁻¹ * Real.log ((1 - η ^ 2) / (1 - ρ ^ 2)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div h1ρ2_pos).mpr (by linarith [hη2_lt_ρ2])))
  have hadd_eq : -2⁻¹ * Real.log (1 - ρ ^ 2) =
      -2⁻¹ * Real.log (1 - η ^ 2) + 2⁻¹ * Real.log ((1 - η ^ 2) / (1 - ρ ^ 2)) := by
    rw [Real.log_div h1η2_pos.ne' h1ρ2_pos.ne']; ring
  rw [hadd_eq, ENNReal.ofReal_add ha_nonneg hb_nonneg] at hsum_le
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum_le

/-- Bit-rate `toReal` form of `condMutualInfoRV_ge_of_inSingleLetterDomainED_gaussian` when
`condMutualInfoRV slX slV slZ p ≠ ∞`. -/
theorem gaussianRateFormula_mul_log_le_toReal_condMutualInfoRV {η Δ : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ) (hΔ : Δ < 2 - 2 * |η|)
    {𝒱 : Type*} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    {p : Measure (ℝ × ℝ × 𝒱 × ℝ)} (hp : InSingleLetterDomainED (bivariateGaussianLaw η) 𝒱 p)
    (hdist : ∫⁻ q, ENNReal.ofReal (sqDist (slX q) (slY q)) ∂p ≤ ENNReal.ofReal Δ)
    (hfin : have : IsProbabilityMeasure p := hp.isProbabilityMeasure
      have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
      condMutualInfoRV slX slV slZ p ≠ ∞) :
    have : IsProbabilityMeasure p := hp.isProbabilityMeasure
    have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
    gaussianRateFormula η Δ * Real.log 2 ≤ (condMutualInfoRV slX slV slZ p).toReal := by
  have : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  have hle := condMutualInfoRV_ge_of_inSingleLetterDomainED_gaussian hη hΔ0 hΔ hp hdist
  have hle_real := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  have heq : gaussianRateFormula η Δ * Real.log 2 =
      2⁻¹ * Real.log ((1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2)) := by
    rw [gaussianRateFormula_apply, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']; ring
  simpa only [heq] using hle_real

/-- Any `(R, Δ) ∈ singleLetterRegionEDInf (bivariateGaussianLaw η) sqDist` with
`0 < Δ < 2 - 2 * |η|` satisfies `gaussianRateFormula η Δ ≤ R`. -/
theorem gaussianRateFormula_le_of_mem_singleLetterRegionEDInf {η R Δ : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ) (hΔ : Δ < 2 - 2 * |η|)
    (hr : (R, Δ) ∈ singleLetterRegionEDInf (bivariateGaussianLaw η) sqDist) :
    gaussianRateFormula η Δ ≤ R := by
  rcases (mem_singleLetterRegionEDInf_iff).mp hr with
    ⟨hR, _, 𝒱, _, _, _, _, p, hp, hI, hdist⟩
  have hle := (condMutualInfoRV_ge_of_inSingleLetterDomainED_gaussian hη hΔ0 hΔ hp hdist).trans hI
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle_r : 2⁻¹ * Real.log ((1 - η ^ 2) / (1 - (1 - Δ / 2) ^ 2)) ≤ R * Real.log 2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR hlog2.le)).mp hle
  rw [gaussianRateFormula_apply, div_le_iff₀ hlog2]
  linarith

end GaussianConverse

section GaussianSingleLetterWitness

private lemma map_toLp_fin_three_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : Matrix κ (Fin 3) ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1).map
        (fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, L i j * x j) =
      multivariateGaussian 0 (L * L.transpose) := by
  have hlin : (fun x : EuclideanSpace ℝ (Fin 3) ↦ L.toEuclideanLin x + 0) =
      fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, L i j * x j := by
    funext x; ext i
    have hmul : (L.toEuclideanLin x).ofLp = L.mulVec x.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L x
    rw [add_zero]
    change (L.toEuclideanLin x).ofLp i = _
    rw [hmul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change _ = ∑ j : Fin 3, L i j * x j
    rw [Fin.sum_univ_three]
  have hL0 : L.toEuclideanLin 0 + 0 = 0 := by simp
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3))
    Matrix.PosSemidef.one L 0
  rw [hlin, hL0, Matrix.mul_one] at haff
  exact haff

private lemma gaussianWitness_mi_XZV {η b ρ : ℝ}
    (h1η2_pos : 0 < 1 - η ^ 2) (h1b2_pos : 0 < 1 - b ^ 2)
    (h1eb_eq : (1 - η ^ 2 * b ^ 2) / ((1 - η ^ 2) * (1 - b ^ 2)) = (1 - ρ ^ 2)⁻¹) :
    let sη := Real.sqrt (1 - η ^ 2)
    let sb := Real.sqrt (1 - b ^ 2)
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    mutualInfoRV (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0)
        (fun x ↦ (η * x 0 + sη * x 1, b * x 0 + sb * x 2)) μ =
      ENNReal.ofReal (-2⁻¹ * Real.log (1 - ρ ^ 2)) := by
  intro sη sb μ
  have hsη_pos : 0 < sη := Real.sqrt_pos.mpr h1η2_pos
  have hsb_pos : 0 < sb := Real.sqrt_pos.mpr h1b2_pos
  have hsη2 : sη ^ 2 = 1 - η ^ 2 := Real.sq_sqrt h1η2_pos.le
  have hsb2 : sb ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1b2_pos.le
  let L : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![η, sη, 0], ![b, 0, sb]]
  let S : Matrix (Fin 3) (Fin 3) ℝ := L * L.transpose
  have hL_det : L.det = sη * sb := by rw [Matrix.det_fin_three]; simp [L]
  have hL_det_ne : L.det ≠ 0 := by rw [hL_det]; exact (mul_pos hsη_pos hsb_pos).ne'
  have hLT_unit : IsUnit L.transpose := (Matrix.isUnit_iff_isUnit_det L.transpose).mpr
    (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hL_det_ne))
  have hS_pd : S.PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hLT_unit
      (x := (1 : Matrix (Fin 3) (Fin 3) ℝ))).mpr Matrix.PosDef.one
    simpa only [S, Matrix.mul_one, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h
  have hS_det : S.det = (1 - η ^ 2) * (1 - b ^ 2) := by
    rw [show S = L * L.transpose from rfl, Matrix.det_mul, Matrix.det_transpose, hL_det]
    calc (sη * sb) * (sη * sb) = sη ^ 2 * sb ^ 2 := by ring
      _ = (1 - η ^ 2) * (1 - b ^ 2) := by rw [hsη2, hsb2]
  let U : Finset (Fin 3) := Finset.univ
  let eU : ↥U ≃ Fin 3 :=
    ⟨fun x ↦ x.1, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let S_U : Matrix ↥U ↥U ℝ := S.submatrix eU eU
  have hS_U : S_U.PosDef := hS_pd.submatrix eU.injective
  let μU : Measure (EuclideanSpace ℝ ↥U) := multivariateGaussian 0 S_U
  let φU : EuclideanSpace ℝ ↥U → ℝ × (ℝ × ℝ) :=
    fun x ↦ (x ⟨0, Finset.mem_univ 0⟩, (x ⟨1, Finset.mem_univ 1⟩, x ⟨2, Finset.mem_univ 2⟩))
  have hmap_XZV :
      μ.map (fun x ↦ (x 0, (η * x 0 + sη * x 1, b * x 0 + sb * x 2))) = μU.map φU := by
    have haffine : μ.map (fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, L i j * x j) =
        multivariateGaussian 0 S := map_toLp_fin_three_mul L
    have hcomp := map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ↥U) hS_U.posSemidef eU.symm
    have hsub : S_U.submatrix eU.symm eU.symm = S := by ext i j; rfl
    have hm0 : (WithLp.toLp 2 fun k : Fin 3 ↦ (0 : EuclideanSpace ℝ ↥U) (eU.symm k)) = 0 := by
      ext k; rfl
    rw [hsub, hm0] at hcomp
    let proj : EuclideanSpace ℝ (Fin 3) → ℝ × (ℝ × ℝ) := fun y ↦ (y 0, (y 1, y 2))
    have hl : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (x 0, (η * x 0 + sη * x 1, b * x 0 + sb * x 2))) =
        proj ∘ fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, L i j * x j := by
      funext x; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [proj, L, Fin.sum_univ_three]
    have hr : φU = proj ∘ fun x : EuclideanSpace ℝ ↥U ↦ WithLp.toLp 2 fun k ↦ x (eU.symm k) :=
      rfl
    rw [hl, ← Measure.map_map (by fun_prop) (by fun_prop), haffine, ← hcomp,
      Measure.map_map (by fun_prop) (by fun_prop), ← hr]
  let s : Finset (Fin 3) := {0}
  let X_s : EuclideanSpace ℝ ↥U → EuclideanSpace ℝ ↥s :=
    EuclideanSpace.restrict₂ (Finset.subset_univ s)
  let X_sc : EuclideanSpace ℝ ↥U → EuclideanSpace ℝ ↥sᶜ :=
    EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ)
  let e₁ : EuclideanSpace ℝ ↥s ≃ᵐ ℝ :=
    { toFun := fun u ↦ u ⟨0, Finset.mem_singleton_self 0⟩
      invFun := fun r ↦ WithLp.toLp 2 fun _ ↦ r
      left_inv := fun u ↦ by
        ext ⟨i, hi⟩; obtain rfl : i = 0 := Finset.mem_singleton.mp hi; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun :=
        (PiLp.continuous_apply 2 (fun _ : ↥s ↦ ℝ) ⟨0, Finset.mem_singleton_self 0⟩).measurable
      measurable_invFun := by
        have heq : (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : ↥s ↦ r)) =
            fun r ↦ r • WithLp.toLp 2 (fun _ : ↥s ↦ (1 : ℝ)) := by funext r; ext i; simp
        change Measurable (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : ↥s ↦ r))
        rw [heq]; fun_prop }
  have h1mem : (1 : Fin 3) ∈ sᶜ := by decide
  have h2mem : (2 : Fin 3) ∈ sᶜ := by decide
  let e₂ : EuclideanSpace ℝ ↥sᶜ ≃ᵐ ℝ × ℝ :=
    { toFun := fun v ↦ (v ⟨1, h1mem⟩, v ⟨2, h2mem⟩)
      invFun := fun q ↦ WithLp.toLp 2 fun i ↦ if i.1 = 1 then q.1 else q.2
      left_inv := fun v ↦ by
        ext ⟨i, hi⟩; fin_cases i
        · exact absurd (Finset.mem_singleton_self 0) (Finset.mem_compl.mp hi)
        · rfl
        · rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      measurable_toFun :=
        (PiLp.continuous_apply 2 (fun _ : ↥sᶜ ↦ ℝ) ⟨1, h1mem⟩).measurable.prodMk
          (PiLp.continuous_apply 2 (fun _ : ↥sᶜ ↦ ℝ) ⟨2, h2mem⟩).measurable
      measurable_invFun := by
        have heq : (fun q : ℝ × ℝ ↦
              WithLp.toLp 2 fun i : ↥sᶜ ↦ if i.1 = 1 then q.1 else q.2) =
            fun q ↦ q.1 • WithLp.toLp 2 (fun i : ↥sᶜ ↦ if i.1 = 1 then (1 : ℝ) else 0) +
              q.2 • WithLp.toLp 2 (fun i : ↥sᶜ ↦ if i.1 = 1 then (0 : ℝ) else 1) := by
          funext q; ext ⟨i, hi⟩
          fin_cases i
          · exact absurd (Finset.mem_singleton_self 0) (Finset.mem_compl.mp hi)
          · simp
          · simp
        change Measurable fun q : ℝ × ℝ ↦
          WithLp.toLp 2 fun i : ↥sᶜ ↦ if i.1 = 1 then q.1 else q.2
        rw [heq]; fun_prop }
  have hmi_XZV_eq : mutualInfoRV (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0)
      (fun x ↦ (η * x 0 + sη * x 1, b * x 0 + sb * x 2)) μ = mutualInfoRV X_s X_sc μU := by
    rw [mutualInfoRV_def, hmap_XZV]
    have hcomp_eq : φU = fun x ↦ (e₁ (X_s x), e₂ (X_sc x)) := by
      funext x; ext <;> simp [φU, e₁, e₂, X_s, X_sc, EuclideanSpace.restrict₂_apply]
    rw [hcomp_eq, ← mutualInfoRV_def]
    refine le_antisymm
      (mutualInfoRV_comp_le (by fun_prop) (by fun_prop) e₁.measurable e₂.measurable) ?_
    have hinv := mutualInfoRV_comp_le (P := μU) (X := e₁ ∘ X_s) (Y := e₂ ∘ X_sc)
      (f := e₁.symm) (g := e₂.symm)
      (e₁.measurable.comp (by fun_prop)).aemeasurable
      (e₂.measurable.comp (by fun_prop)).aemeasurable
      e₁.symm.measurable e₂.symm.measurable
    simpa [Function.comp_def] using hinv
  have hblk_det : (Matrix.blockDiagOfPartition
      (fun i : ↥U ↦ decide (i.1 ∈ s)) S_U).det = 1 - η ^ 2 * b ^ 2 := by
    have hsub := Matrix.det_submatrix_equiv_self eU.symm
      (Matrix.blockDiagOfPartition (fun i : ↥U ↦ decide (i.1 ∈ s)) S_U)
    rw [← hsub, Matrix.det_fin_three]
    have hS00 : S 0 0 = 1 := by
      dsimp only [S]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [Matrix.transpose_apply]
      simp [L]
    have hS11 : S 1 1 = 1 := by
      dsimp only [S]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [Matrix.transpose_apply]
      simp [L]; nlinarith [hsη2]
    have hS22 : S 2 2 = 1 := by
      dsimp only [S]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [Matrix.transpose_apply]
      simp [L]; nlinarith [hsb2]
    have hS12 : S 1 2 = η * b := by
      dsimp only [S]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [Matrix.transpose_apply]
      simp [L]
    have hS21 : S 2 1 = η * b := by
      dsimp only [S]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [Matrix.transpose_apply]
      simp [L]; ring
    simp only [Matrix.submatrix_apply, Matrix.blockDiagOfPartition_apply, eU, S_U, s,
      Finset.mem_singleton, Equiv.coe_fn_symm_mk]
    norm_num [hS00, hS11, hS22, hS12, hS21]; ring
  have hS_U_det : S_U.det = (1 - η ^ 2) * (1 - b ^ 2) := by
    rw [Matrix.det_submatrix_equiv_self eU S, hS_det]
  have hne_top : mutualInfoRV (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0)
      (fun x ↦ (η * x 0 + sη * x 1, b * x 0 + sb * x 2)) μ ≠ ∞ := by
    rw [hmi_XZV_eq, mutualInfoRV_block_multivariateGaussian 0 hS_U.posSemidef s]
    exact klDiv_multivariateGaussian_ne_top hS_U (hS_U.blockDiagOfPartition _)
  rw [← ENNReal.ofReal_toReal hne_top, hmi_XZV_eq,
    toReal_mutualInfoRV_block_multivariateGaussian 0 hS_U s, hblk_det, hS_U_det, h1eb_eq,
    Real.log_inv]
  ring_nf

private lemma gaussianWitness_algebra {η Δ : ℝ} (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ < 2 - 2 * |η|) :
    ∃ b α β : ℝ, 0 < b ∧ b < 1 ∧ η * b ∈ Set.Ioo (-1) 1 ∧
      α * η + β * b = 1 - Δ / 2 ∧ α ^ 2 + 2 * η * b * α * β + β ^ 2 = 1 ∧
      (1 - η ^ 2 * b ^ 2) / ((1 - η ^ 2) * (1 - b ^ 2)) = (1 - (1 - Δ / 2) ^ 2)⁻¹ := by
  let ρ : ℝ := 1 - Δ / 2
  have habs_lt : |η| < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (abs_nonneg η) habs_lt
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have h1η2_pos : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hη2_lt_ρ2 : η ^ 2 < ρ ^ 2 := by
    have : |η| ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg η]) habs_lt
    simpa [sq_abs] using this
  have hden_pos : 0 < 1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2 := by
    have heq : 1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2 = (1 - η ^ 2) * (1 - ρ ^ 2) + (ρ ^ 2 - η ^ 2) := by
      ring
    linarith [mul_pos h1η2_pos h1ρ2_pos, sub_pos.mpr hη2_lt_ρ2]
  let b : ℝ := Real.sqrt ((ρ ^ 2 - η ^ 2) / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hη2_lt_ρ2) hden_pos)
  have hb2 : b ^ 2 = (ρ ^ 2 - η ^ 2) / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2) :=
    Real.sq_sqrt (div_pos (sub_pos.mpr hη2_lt_ρ2) hden_pos).le
  have h1b2_eq : 1 - b ^ 2 = (1 - η ^ 2) * (1 - ρ ^ 2) / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2) := by
    rw [hb2, eq_div_iff hden_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']; ring
  have h1b2_pos : 0 < 1 - b ^ 2 := by
    rw [h1b2_eq]; exact div_pos (mul_pos h1η2_pos h1ρ2_pos) hden_pos
  have hb_lt : b < 1 := by nlinarith
  have hηb_mem : η * b ∈ Set.Ioo (-1) 1 := by
    have h_abs : |η * b| < 1 := by
      rw [abs_mul, abs_of_pos hb_pos]; nlinarith [abs_lt.mpr hη, abs_nonneg η]
    exact abs_lt.mp h_abs
  have h1eb_eq : 1 - η ^ 2 * b ^ 2 = (1 - η ^ 2) ^ 2 / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2) := by
    rw [hb2, eq_div_iff hden_pos.ne', sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
    ring
  have h1eb_pos : 0 < 1 - η ^ 2 * b ^ 2 := by
    rw [h1eb_eq]; exact div_pos (sq_pos_of_pos h1η2_pos) hden_pos
  let c₁ : ℝ := (η - η * b ^ 2) / (1 - η ^ 2 * b ^ 2)
  let c₂ : ℝ := (b - η ^ 2 * b) / (1 - η ^ 2 * b ^ 2)
  let α : ℝ := c₁ / ρ
  let β : ℝ := c₂ / ρ
  have hc_norm1 : c₁ + η * b * c₂ = η := by dsimp [c₁, c₂]; field_simp [h1eb_pos.ne']; ring
  have hc_norm2 : η * b * c₁ + c₂ = b := by dsimp [c₁, c₂]; field_simp [h1eb_pos.ne']; ring
  have hc_quad : c₁ * η + c₂ * b = ρ ^ 2 := by
    dsimp [c₁, c₂]
    have hnum : (η - η * b ^ 2) * η + (b - η ^ 2 * b) * b =
        η ^ 2 + (1 - 2 * η ^ 2) * b ^ 2 := by ring
    have h1eb_rhs_ne : (1 - η ^ 2) ^ 2 / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 h1η2_pos.ne') hden_pos.ne'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hnum, h1eb_eq, hb2,
      div_eq_iff h1eb_rhs_ne]
    apply mul_right_cancel₀ hden_pos.ne'
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden_pos.ne',
      mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
    ring
  have hαβ_dot : α * η + β * b = ρ := by
    dsimp only [α, β]
    calc (c₁ / ρ) * η + (c₂ / ρ) * b = (c₁ * η + c₂ * b) / ρ := by ring
      _ = ρ ^ 2 / ρ := by rw [hc_quad]
      _ = ρ := by rw [sq, mul_div_cancel_right₀ _ hρ_pos.ne']
  have hαβ_norm : α ^ 2 + 2 * η * b * α * β + β ^ 2 = 1 := by
    have hcsq : c₁ ^ 2 + 2 * (η * b) * c₁ * c₂ + c₂ ^ 2 = ρ ^ 2 := by
      calc c₁ ^ 2 + 2 * (η * b) * c₁ * c₂ + c₂ ^ 2
          = c₁ * (c₁ + η * b * c₂) + c₂ * (η * b * c₁ + c₂) := by ring
        _ = c₁ * η + c₂ * b := by rw [hc_norm1, hc_norm2]
        _ = ρ ^ 2 := hc_quad
    dsimp only [α, β]
    calc (c₁ / ρ) ^ 2 + 2 * η * b * (c₁ / ρ) * (c₂ / ρ) + (c₂ / ρ) ^ 2
        = (c₁ ^ 2 + 2 * (η * b) * c₁ * c₂ + c₂ ^ 2) / ρ ^ 2 := by
          field_simp [hρ_pos.ne']
      _ = ρ ^ 2 / ρ ^ 2 := by rw [hcsq]
      _ = 1 := div_self (pow_ne_zero 2 hρ_pos.ne')
  have hratio : (1 - η ^ 2 * b ^ 2) / ((1 - η ^ 2) * (1 - b ^ 2)) = (1 - ρ ^ 2)⁻¹ := by
    rw [h1eb_eq, h1b2_eq]
    calc ((1 - η ^ 2) ^ 2 / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2)) /
          ((1 - η ^ 2) * ((1 - η ^ 2) * (1 - ρ ^ 2) / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2)))
        = ((1 - η ^ 2) ^ 2 / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2)) /
            (((1 - η ^ 2) ^ 2 * (1 - ρ ^ 2)) / (1 + η ^ 2 * ρ ^ 2 - 2 * η ^ 2)) := by
          congr 1; ring
      _ = (1 - η ^ 2) ^ 2 / ((1 - η ^ 2) ^ 2 * (1 - ρ ^ 2)) :=
          div_div_div_cancel_right₀ hden_pos.ne' _ _
      _ = (1 - ρ ^ 2)⁻¹ := div_mul_cancel_left₀ (pow_ne_zero 2 h1η2_pos.ne') _
  exact ⟨b, α, β, hb_pos, hb_lt, hηb_mem, hαβ_dot, hαβ_norm, hratio⟩

private lemma gaussianWitness_map_Y {η b ρ α β : ℝ} (hη : η ∈ Set.Ioo (-1) 1)
    (h1η2_pos : 0 < 1 - η ^ 2) (h1b2_pos : 0 < 1 - b ^ 2)
    (hαβ_dot : α * η + β * b = ρ) (hαβ_norm : α ^ 2 + 2 * η * b * α * β + β ^ 2 = 1) :
    let sη := Real.sqrt (1 - η ^ 2)
    let sb := Real.sqrt (1 - b ^ 2)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1).map
        (fun x ↦ α * (η * x 0 + sη * x 1) + β * (b * x 0 + sb * x 2)) =
      (bivariateGaussianLaw η).fst := by
  intro sη sb
  have hsη_sq : sη * sη = 1 - η ^ 2 := Real.mul_self_sqrt h1η2_pos.le
  have hsb_sq : sb * sb = 1 - b ^ 2 := Real.mul_self_sqrt h1b2_pos.le
  let wY : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![ρ, α * sη, β * sb]
  have hinnerY : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪wY, x⟫) =
      fun x ↦ α * (η * x 0 + sη * x 1) + β * (b * x 0 + sb * x 2) := by
    funext x; rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, wY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← hαβ_dot]; ring
  have hwY_sq : ⟪wY, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin wY⟫ = 1 := by
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin wY = wY by simp,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, wY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    calc _ = ρ ^ 2 + α ^ 2 * (sη * sη) + β ^ 2 * (sb * sb) := by ring
      _ = (α * η + β * b) ^ 2 + α ^ 2 * (1 - η ^ 2) + β ^ 2 * (1 - b ^ 2) := by
          rw [← hαβ_dot, hsη_sq, hsb_sq]
      _ = α ^ 2 + 2 * η * b * α * β + β ^ 2 := by ring
      _ = 1 := hαβ_norm
  rw [← hinnerY, map_inner_multivariateGaussian 0 wY Matrix.PosSemidef.one, inner_zero_right,
    hwY_sq, Real.toNNReal_one, fst_bivariateGaussianLaw hη]

private lemma gaussianWitness_map_diff {η b Δ α β : ℝ}
    (h1η2_pos : 0 < 1 - η ^ 2) (h1b2_pos : 0 < 1 - b ^ 2)
    (hαβ_dot : α * η + β * b = 1 - Δ / 2)
    (hαβ_norm : α ^ 2 + 2 * η * b * α * β + β ^ 2 = 1) :
    let sη := Real.sqrt (1 - η ^ 2)
    let sb := Real.sqrt (1 - b ^ 2)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1).map
        (fun x ↦ x 0 - (α * (η * x 0 + sη * x 1) + β * (b * x 0 + sb * x 2))) =
      gaussianReal 0 Δ.toNNReal := by
  intro sη sb
  let ρ : ℝ := 1 - Δ / 2
  have hsη_sq : sη * sη = 1 - η ^ 2 := Real.mul_self_sqrt h1η2_pos.le
  have hsb_sq : sb * sb = 1 - b ^ 2 := Real.mul_self_sqrt h1b2_pos.le
  let wDiff : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 - ρ, -(α * sη), -(β * sb)]
  have hinnerDiff : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪wDiff, x⟫) =
      fun x ↦ x 0 - (α * (η * x 0 + sη * x 1) + β * (b * x 0 + sb * x 2)) := by
    funext x; rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, wDiff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show ρ = α * η + β * b from hαβ_dot.symm]; ring
  have hwDiff_sq : ⟪wDiff, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin wDiff⟫ = Δ := by
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin wDiff = wDiff by simp,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, wDiff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    calc _ = (1 - ρ) ^ 2 + α ^ 2 * (sη * sη) + β ^ 2 * (sb * sb) := by ring
      _ = (1 - ρ) ^ 2 + α ^ 2 * (1 - η ^ 2) + β ^ 2 * (1 - b ^ 2) := by rw [hsη_sq, hsb_sq]
      _ = (1 - 2 * ρ) + ((α * η + β * b) ^ 2 + α ^ 2 * (1 - η ^ 2) + β ^ 2 * (1 - b ^ 2)) := by
          rw [hαβ_dot]; ring
      _ = (1 - 2 * ρ) + (α ^ 2 + 2 * η * b * α * β + β ^ 2) := by ring
      _ = (1 - 2 * ρ) + 1 := by rw [hαβ_norm]
      _ = Δ := by dsimp [ρ]; ring
  rw [← hinnerDiff, map_inner_multivariateGaussian 0 wDiff Matrix.PosSemidef.one,
    inner_zero_right, hwDiff_sq]

/-- **Single-letter Gaussian D achievability witness**: for `η ∈ (-1, 1)` and
`0 < Δ < 2 - 2 * |η|`,
`(gaussianRateFormula η Δ, Δ) ∈ singleLetterRegionDInf (bivariateGaussianLaw η) sqDist`. -/
theorem exists_gaussian_singleLetter_witness {η Δ : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ) (hΔ : Δ < 2 - 2 * |η|) :
    (gaussianRateFormula η Δ, Δ) ∈ singleLetterRegionDInf (bivariateGaussianLaw η) sqDist := by
  obtain ⟨b, α, β, hb_pos, hb_lt, hηb_mem, hαβ_dot, hαβ_norm, hratio⟩ :=
    gaussianWitness_algebra hη hΔ0 hΔ
  let ρ : ℝ := 1 - Δ / 2
  have habs_lt : |η| < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have h1η2_pos : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  have h1b2_pos : 0 < 1 - b ^ 2 := by nlinarith
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by
    have : 0 ≤ ρ := le_trans (abs_nonneg η) habs_lt.le
    nlinarith
  let sη : ℝ := Real.sqrt (1 - η ^ 2)
  let sb : ℝ := Real.sqrt (1 - b ^ 2)
  have hsη2 : sη ^ 2 = 1 - η ^ 2 := Real.sq_sqrt h1η2_pos.le
  have hsb2 : sb ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1b2_pos.le
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Xfn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
  let Zfn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ η * x 0 + sη * x 1
  let Vfn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ b * x 0 + sb * x 2
  let Yfn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ α * Zfn x + β * Vfn x
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ × ℝ := fun x ↦ (Xfn x, Zfn x, Vfn x, Yfn x)
  have hψ : Measurable ψ := by fun_prop
  let p : Measure (ℝ × ℝ × ℝ × ℝ) := μ.map ψ
  have hp_prob : IsProbabilityMeasure p :=
    ⟨by rw [Measure.map_apply hψ .univ, preimage_univ, measure_univ]⟩
  have hmap_XZ : p.map (fun q ↦ (slX q, slZ q)) = bivariateGaussianLaw η := by
    let L : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 0, 0], ![η, sη, 0]]
    have hLL : L * L.transpose = Matrix.equicorr (Fin 2) η := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [L, Matrix.equicorr_apply]
      nlinarith [hsη2]
    have haff := map_toLp_fin_three_mul L
    rw [hLL] at haff
    have hcomp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Xfn x, Zfn x)) =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0, y 1)) ∘
          fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, L i j * x j := by
      funext x; ext <;> simp [L, Fin.sum_univ_three, Xfn, Zfn]
    rw [Measure.map_map (measurable_slX.prodMk measurable_slZ) hψ]
    simp only [Function.comp_def, slX_apply, slZ_apply, ψ]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), haff, bivariateGaussianLaw_def]
  have hmap_ZV : p.map (fun q ↦ (slZ q, slV q)) = bivariateGaussianLaw (η * b) := by
    let L : Matrix (Fin 2) (Fin 3) ℝ := ![![η, sη, 0], ![b, 0, sb]]
    have hLL : L * L.transpose = Matrix.equicorr (Fin 2) (η * b) := by
      have h00 : η * η + sη * sη = 1 := by rw [← sq, ← sq, hsη2]; ring
      have h11 : b * b + sb * sb = 1 := by rw [← sq, ← sq, hsb2]; ring
      have h10 : b * η = η * b := mul_comm b η
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j
      · simpa [L, Matrix.equicorr_apply] using h00
      · simp [L, Matrix.equicorr_apply]
      · simp [L, Matrix.equicorr_apply, h10]
      · simpa [L, Matrix.equicorr_apply] using h11
    have haff := map_toLp_fin_three_mul L
    rw [hLL] at haff
    have hcomp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Zfn x, Vfn x)) =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0, y 1)) ∘
          fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, L i j * x j := by
      funext x; ext <;> simp [L, Fin.sum_univ_three, Zfn, Vfn]
    rw [Measure.map_map (measurable_slZ.prodMk measurable_slV) hψ]
    simp only [Function.comp_def, slZ_apply, slV_apply, ψ]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), haff, bivariateGaussianLaw_def]
  have hmap_Y : p.map slY = (bivariateGaussianLaw η).fst := by
    rw [Measure.map_map measurable_slY hψ]
    simp only [Function.comp_def, slY_apply, ψ]
    exact gaussianWitness_map_Y hη h1η2_pos h1b2_pos hαβ_dot hαβ_norm
  have hmarkov_ZXV : slZ ⟂ᵢ[slX, measurable_slX; p] slV := by
    refine (condIndepFun_slZ_slV_slX_iff_condMutualInfoRV_eq_zero p).mpr ?_
    dsimp only [p]
    rw [condMutualInfoRV_map hψ measurable_slZ measurable_slV measurable_slX]
    simp only [Function.comp_def, slZ_apply, slV_apply, slX_apply, ψ]
    have hind_rest := (indepFun_eval_rest_multivariateGaussian_iff (0 : EuclideanSpace ℝ (Fin 3))
      Matrix.PosSemidef.one (2 : Fin 3)).mpr (fun i hi ↦ Matrix.one_apply_ne hi)
    let g₁ : ({i : Fin 3 // i ≠ 2} → ℝ) → ℝ × ℝ := fun u ↦
      (η * u ⟨0, by decide⟩ + sη * u ⟨1, by decide⟩, u ⟨0, by decide⟩)
    have hind_V : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ⟂ᵢ[μ]
        (fun x ↦ (Zfn x, Xfn x)) := by
      dsimp only [μ]
      simpa only [Function.comp_def, id_eq, g₁, Zfn, Xfn] using
        hind_rest.comp measurable_id (by fun_prop : Measurable g₁)
    let decV : ℝ × ℝ → ℝ := fun q ↦ b * q.1 + sb * q.2
    have hV_eq : Vfn = fun x ↦ decV (Xfn x, x 2) := funext fun _ ↦ rfl
    rw [hV_eq]
    exact condMutualInfoRV_eq_zero_of_indepFun_of_comp (by fun_prop) (by fun_prop)
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2).aemeasurable
      (by fun_prop : Measurable decV) hind_V
  have hmarkov_XZVY :
      slX ⟂ᵢ[(fun q ↦ (slZ q, slV q)), (measurable_slZ.prodMk measurable_slV); p] slY := by
    refine (condIndepFun_slX_slY_slZV_iff_condMutualInfoRV_eq_zero p).mpr ?_
    dsimp only [p]
    rw [condMutualInfoRV_map hψ measurable_slX measurable_slY
      (measurable_slZ.prodMk measurable_slV)]
    simp only [Function.comp_def, slX_apply, slY_apply, slZ_apply, slV_apply, ψ]
    let gY : (ℝ × ℝ) × Unit → ℝ := fun q ↦ α * q.1.1 + β * q.1.2
    have hY_eq : Yfn = fun x ↦ gY ((Zfn x, Vfn x), ()) := funext fun _ ↦ rfl
    rw [hY_eq]
    exact condMutualInfoRV_eq_zero_of_indepFun_of_comp (by fun_prop) (by fun_prop)
      aemeasurable_const (by fun_prop : Measurable gY) (indepFun_const_left _ _)
  have hmi_ZV : mutualInfoRV slZ slV p ≠ ∞ := by
    rw [mutualInfoRV_def, hmap_ZV, mutualInfo_bivariateGaussianLaw hηb_mem]
    exact ENNReal.ofReal_ne_top
  have hdom : InSingleLetterDomainD (bivariateGaussianLaw η) ℝ p :=
    inSingleLetterDomainD_iff.mpr
      ⟨hp_prob, hmap_XZ, hmap_Y, hmarkov_ZXV, hmarkov_XZVY, hmi_ZV⟩
  have hrate : condMutualInfoRV slX slV slZ p ≤
      ENNReal.ofReal (gaussianRateFormula η Δ * Real.log 2) := by
    have hmi_XZV_val : mutualInfoRV slX (fun q ↦ (slZ q, slV q)) p =
        ENNReal.ofReal (-2⁻¹ * Real.log (1 - ρ ^ 2)) := by
      have hmap_eq : p.map (fun q ↦ (slX q, (slZ q, slV q))) =
          μ.map (fun x ↦ (Xfn x, (Zfn x, Vfn x))) := by
        dsimp only [p]
        rw [Measure.map_map (measurable_slX.prodMk (measurable_slZ.prodMk measurable_slV)) hψ]
        simp only [Function.comp_def, slX_apply, slZ_apply, slV_apply, ψ]
      rw [mutualInfoRV_def, hmap_eq, ← mutualInfoRV_def]
      exact gaussianWitness_mi_XZV h1η2_pos h1b2_pos hratio
    have hXZ : mutualInfoRV slX slZ p = ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) := by
      rw [mutualInfoRV_def, hmap_XZ, mutualInfo_bivariateGaussianLaw hη]
    have hchain_XZV : mutualInfoRV slX (fun q ↦ (slZ q, slV q)) p =
        ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) + condMutualInfoRV slX slV slZ p := by
      rw [mutualInfoRV_prod_swap_right measurable_slX.aemeasurable measurable_slZ.aemeasurable
          measurable_slV.aemeasurable,
        mutualInfoRV_prod_right_eq_add measurable_slX.aemeasurable measurable_slV.aemeasurable
          measurable_slZ.aemeasurable, hXZ]
    have ha_nonneg : 0 ≤ -2⁻¹ * Real.log (1 - η ^ 2) := by
      have hlog_le : Real.log (1 - η ^ 2) ≤ 0 :=
        Real.log_nonpos h1η2_pos.le (by nlinarith [sq_nonneg η])
      nlinarith
    have hb_nonneg : 0 ≤ gaussianRateFormula η Δ * Real.log 2 :=
      mul_nonneg (gaussianRateFormula_nonneg hη hΔ0 hΔ.le) (Real.log_pos one_lt_two).le
    have hadd_eq : -2⁻¹ * Real.log (1 - η ^ 2) + gaussianRateFormula η Δ * Real.log 2 =
        -2⁻¹ * Real.log (1 - ρ ^ 2) := by
      rw [gaussianRateFormula_apply, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
        Real.log_div h1η2_pos.ne' h1ρ2_pos.ne']
      dsimp [ρ]; ring
    have hsum_eq : ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) +
        condMutualInfoRV slX slV slZ p =
        ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) +
          ENNReal.ofReal (gaussianRateFormula η Δ * Real.log 2) := by
      rw [← ENNReal.ofReal_add ha_nonneg hb_nonneg, hadd_eq, ← hmi_XZV_val, hchain_XZV]
    exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum_eq).le
  have hdist_p : ∫⁻ q, ENNReal.ofReal (sqDist (slX q) (slY q)) ∂p ≤ ENNReal.ofReal Δ := by
    have hlaw_diff : μ.map (fun x ↦ Xfn x - Yfn x) = gaussianReal 0 Δ.toNNReal :=
      gaussianWitness_map_diff h1η2_pos h1b2_pos hαβ_dot hαβ_norm
    have hfn_eq : (fun q : ℝ × ℝ × ℝ × ℝ ↦ sqDist (slX q) (slY q)) =
        (fun r : ℝ ↦ r ^ 2) ∘ (fun q ↦ slX q - slY q) := by
      funext q; rw [Function.comp_apply, sqDist_apply, slX_apply, slY_apply]
    have hint_diff : Integrable (fun q ↦ sqDist (slX q) (slY q)) p := by
      rw [hfn_eq]
      refine (integrable_map_measure (μ := p) (f := fun q ↦ slX q - slY q)
        (g := fun r : ℝ ↦ r ^ 2) (continuous_pow 2).aestronglyMeasurable
        (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ slX q - slY q).aemeasurable).mp ?_
      dsimp only [p]
      rw [Measure.map_map (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ slX q - slY q) hψ]
      simp only [Function.comp_def, slX_apply, slY_apply, ψ]
      rw [hlaw_diff]; simpa only [id_eq] using (memLp_id_gaussianReal 2).integrable_sq
    have hint_val : ∫ q, sqDist (slX q) (slY q) ∂p = Δ := by
      have hfn_eq' : (fun q : ℝ × ℝ × ℝ × ℝ ↦ sqDist (slX q) (slY q)) =
          fun q ↦ (slX q - slY q) ^ 2 := by funext q; rw [sqDist_apply]
      rw [hfn_eq', ← integral_map (φ := fun q ↦ slX q - slY q) (f := fun r : ℝ ↦ r ^ 2)
          (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ slX q - slY q).aemeasurable
          (continuous_pow 2).aestronglyMeasurable]
      dsimp only [p]
      rw [Measure.map_map (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ slX q - slY q) hψ]
      simp only [Function.comp_def, slX_apply, slY_apply, ψ]
      change ∫ r : ℝ, r ^ 2 ∂(μ.map fun x ↦ Xfn x - Yfn x) = Δ
      rw [hlaw_diff, integral_sq_gaussianReal, Real.coe_toNNReal Δ hΔ0.le]
      norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff
        (.of_forall fun q ↦ isDistortionMeasure_sqDist.nonneg (slX q) (slY q)),
      hint_val]
  rw [mem_singleLetterRegionDInf_iff]
  exact ⟨gaussianRateFormula_nonneg hη hΔ0 hΔ.le, hΔ0.le, ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, p, hdom, hrate, hdist_p⟩

end GaussianSingleLetterWitness

section GaussianZeroRate

/-- **Zero-rate Gaussian perfect-realism achievability** (`2 - 2 * |η| ≤ Δ`): using zero rate
$R = 0$ and deterministic decoder $Y_t = \mathrm{sgn}(\eta) Z_t$, `(0, Δ)` belongs to
`achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist`. -/
theorem zero_mem_achievableSetDInfPerfect_of_ge {η Δ : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) (hΔ : 2 - 2 * |η| ≤ Δ) :
    (0, Δ) ∈ achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist := by
  have hη_abs : |η| < 1 := abs_lt.mpr hη
  have hΔ_nonneg : 0 ≤ Δ := by linarith
  let s : ℝ := if 0 ≤ η then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  let c : ∀ n : ℕ, DCodeInf ℝ ℝ n 0 := fun n ↦
    { 𝓙 := Unit
      pJ := Measure.dirac ()
      enc := Kernel.const _ (Measure.dirac ⟨0, pos_msgCard n le_rfl⟩)
      dec := Kernel.deterministic
        (fun q : (Fin n → ℝ) × Unit × Fin (msgCard n 0) ↦ fun t : Fin n ↦ s * q.1 t)
        (measurable_pi_iff.mpr fun t ↦ measurable_const.mul ((measurable_pi_apply t).comp
          measurable_fst))
      isMarkov_enc := inferInstance
      isMarkov_dec := inferInstance }
  have hmap_XY : ∀ n : ℕ,
      (dCodeInfLaw (bivariateGaussianLaw η) (c n)).map (fun ω ↦ (codeX ω, codeY ω)) =
        (srcProdLaw (bivariateGaussianLaw η) n).map (fun p ↦ (p.1, fun t ↦ s * p.2 t)) := by
    intro n
    let decDet : Kernel ((((Fin n → ℝ) × (Fin n → ℝ)) × Unit) × Fin (msgCard n 0))
        (Fin n → ℝ) :=
      Kernel.deterministic (fun q ↦ fun t : Fin n ↦ s * q.1.1.2 t)
        (measurable_pi_iff.mpr fun t ↦ measurable_const.mul ((measurable_pi_apply t).comp
          measurable_fst.fst.snd))
    have hdec_eq : ((c n).dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
        (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))) =
        decDet := by
      ext q
      rw [Kernel.comap_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]
    have hlaw_det : dCodeInfLaw (bivariateGaussianLaw η) (c n) =
        ((((srcProdLaw (bivariateGaussianLaw η) n).prod (c n).pJ) ⊗ₘ
          (((c n).enc.comap (fun p ↦ (p.1, p.2.2))
              (measurable_fst.prodMk measurable_snd.snd)).comap
            (fun p ↦ (p.1.1, p.1.2, p.2))
            (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))).map
          fun q ↦ (q, fun t : Fin n ↦ s * q.1.1.2 t) := by
      rw [dCodeInfLaw_eq_codeJointLaw, codeJointLaw_def, hdec_eq, Measure.compProd_deterministic]
    rw [hlaw_det, Measure.map_map (measurable_codeX.prodMk measurable_codeY) (by fun_prop)]
    simp only [Function.comp_def, codeX_apply, codeY_apply]
    have h1 : (fun q : (((Fin n → ℝ) × (Fin n → ℝ)) × (c n).𝓙) × Fin (msgCard n 0) ↦
          (q.1.1.1, fun t : Fin n ↦ s * q.1.1.2 t)) =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1, fun t : Fin n ↦ s * p.2 t)) ∘
          (Prod.fst ∘ Prod.fst) := rfl
    change Measure.map
        (fun q : (((Fin n → ℝ) × (Fin n → ℝ)) × (c n).𝓙) × Fin (msgCard n 0) ↦
          (q.1.1.1, fun t ↦ s * q.1.1.2 t)) _ = _
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, ← Measure.fst,
      Measure.fst_compProd, Measure.fst_prod]
  have hperf : ∀ n : ℕ,
      (dCodeInfLaw (bivariateGaussianLaw η) (c n)).map codeY =
        Measure.pi fun _ : Fin n ↦ (bivariateGaussianLaw η).fst := by
    intro n
    have hcompY : (codeY : CodeSample ℝ ℝ Unit n (Fin (msgCard n 0)) → Fin n → ℝ) =
        Prod.snd ∘ fun ω ↦ (codeX ω, codeY ω) := rfl
    rw [hcompY, ← Measure.map_map measurable_snd (measurable_codeX.prodMk measurable_codeY),
      hmap_XY n, Measure.map_map measurable_snd (by fun_prop), srcProdLaw_def,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hcoord : ((Measure.pi fun _ : Fin n ↦ bivariateGaussianLaw η).map
          (fun w t ↦ s * (w t).2)) =
        Measure.pi fun _ : Fin n ↦ (bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ s * p.2) :=
      Measure.pi_map_pi fun _ ↦ (measurable_const.mul measurable_snd).aemeasurable
    have hs_law : (bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ s * p.2) =
        (bivariateGaussianLaw η).fst := by
      rw [show (fun p : ℝ × ℝ ↦ s * p.2) = (fun z : ℝ ↦ s * z) ∘ Prod.snd from rfl,
        ← Measure.map_map (by fun_prop) measurable_snd, ← Measure.snd,
        snd_bivariateGaussianLaw hη, gaussianReal_map_const_mul, mul_zero,
        fst_bivariateGaussianLaw hη]
      congr 2; ext; rcases hs with hs1 | hs1 <;> simp [hs1]
    change (Measure.pi fun _ : Fin n ↦ bivariateGaussianLaw η).map
        (fun w t ↦ s * (w t).2) = _
    rw [hcoord]; simp_rw [hs_law]
  have hint_sq_mul : Integrable (fun p : ℝ × ℝ ↦ sqDist p.1 (s * p.2))
      (bivariateGaussianLaw η) := by
    obtain ⟨hmem1, hmem2⟩ := memLp_two_fst_snd_bivariateGaussianLaw hη
    have hsub : MemLp (fun p : ℝ × ℝ ↦ p.1 - s * p.2) 2 (bivariateGaussianLaw η) :=
      hmem1.sub (hmem2.const_mul s)
    have hcongr : (fun p : ℝ × ℝ ↦ sqDist p.1 (s * p.2)) =
        fun p : ℝ × ℝ ↦ (p.1 - s * p.2) ^ 2 := by funext p; rw [sqDist_apply]
    rw [hcongr]
    exact hsub.integrable_sq
  have hdist_lim : Filter.limsup (fun n ↦
        ∫⁻ ω, ENNReal.ofReal (seqDistortion sqDist n (codeX ω) (codeY ω))
          ∂(dCodeInfLaw (bivariateGaussianLaw η) (c n))) Filter.atTop ≤ ENNReal.ofReal Δ := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hcoord_law : ∀ t : Fin n,
        (dCodeInfLaw (bivariateGaussianLaw η) (c n)).map (fun ω ↦ (codeX ω t, codeY ω t)) =
          (bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ (p.1, s * p.2)) := fun t ↦ by
      rw [show (fun ω ↦ (codeX ω t, codeY ω t)) =
          (fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ (xy.1 t, xy.2 t)) ∘
            fun ω ↦ (codeX ω, codeY ω) from rfl,
        ← Measure.map_map (by fun_prop) (measurable_codeX.prodMk measurable_codeY), hmap_XY n,
        Measure.map_map (by fun_prop) (by fun_prop),
        show ((fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ (xy.1 t, xy.2 t)) ∘
            fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1, fun i ↦ s * p.2 i)) =
          (fun p : ℝ × ℝ ↦ (p.1, s * p.2)) ∘ (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
            (p.1 t, p.2 t)) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), srcProdLaw_map_eval]
    have hterm : ∀ t : Fin n,
        ∫⁻ ω, ENNReal.ofReal (sqDist (codeX ω t) (codeY ω t))
            ∂(dCodeInfLaw (bivariateGaussianLaw η) (c n)) =
          ENNReal.ofReal (2 - 2 * |η|) := fun t ↦ by
      have hm_sq : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (sqDist p.1 p.2) :=
        ENNReal.measurable_ofReal.comp isDistortionMeasure_sqDist.measurable
      have h1 : ∫⁻ ω, ENNReal.ofReal (sqDist (codeX ω t) (codeY ω t))
            ∂(dCodeInfLaw (bivariateGaussianLaw η) (c n)) =
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (sqDist p.1 p.2)
            ∂((bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ (p.1, s * p.2))) := by
        have hm_coord : Measurable fun ω : CodeSample ℝ ℝ (c n).𝓙 n (Fin (msgCard n 0)) ↦
            (codeX ω t, codeY ω t) :=
          ((measurable_pi_apply t).comp measurable_codeX).prodMk
            ((measurable_pi_apply t).comp measurable_codeY)
        rw [← hcoord_law t, lintegral_map hm_sq hm_coord]
      have hint_sq : Integrable (fun p : ℝ × ℝ ↦ sqDist p.1 p.2)
          ((bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ (p.1, s * p.2))) :=
        (integrable_map_measure (f := fun p : ℝ × ℝ ↦ (p.1, s * p.2))
          (g := fun p : ℝ × ℝ ↦ sqDist p.1 p.2)
          (isDistortionMeasure_sqDist.measurable :
            Measurable fun p : ℝ × ℝ ↦ sqDist p.1 p.2).aestronglyMeasurable
          (by fun_prop)).mpr hint_sq_mul
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_sq
          (.of_forall fun q ↦ isDistortionMeasure_sqDist.nonneg q.1 q.2),
        integral_sqDist_bivariateGaussianLaw_map_sign hη]
    have hm_t : ∀ t : Fin n, Measurable fun ω : CodeSample ℝ ℝ (c n).𝓙 n (Fin (msgCard n 0)) ↦
        ENNReal.ofReal (sqDist (codeX ω t) (codeY ω t)) := fun t ↦
      ENNReal.measurable_ofReal.comp (isDistortionMeasure_sqDist.measurable.comp
        (((measurable_pi_apply t).comp measurable_codeX).prodMk
          ((measurable_pi_apply t).comp measurable_codeY)))
    have hseq : (fun ω : CodeSample ℝ ℝ (c n).𝓙 n (Fin (msgCard n 0)) ↦
          ENNReal.ofReal (seqDistortion sqDist n (codeX ω) (codeY ω))) =
        fun ω ↦ ENNReal.ofReal (n : ℝ)⁻¹ *
          ∑ t : Fin n, ENNReal.ofReal (sqDist (codeX ω t) (codeY ω t)) := by
      funext ω
      rw [seqDistortion_apply, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
        ENNReal.ofReal_sum_of_nonneg fun t _ ↦
          isDistortionMeasure_sqDist.nonneg (codeX ω t) (codeY ω t)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hseq, lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun t _ ↦ hm_t t),
      lintegral_finsetSum Finset.univ fun t _ ↦ hm_t t,
      Finset.sum_congr rfl fun t _ ↦ hterm t,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
      inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one, one_mul]
    exact ENNReal.ofReal_le_ofReal hΔ
  rw [mem_achievableSetDInfPerfect_iff, isDInfAchievablePerfect_iff]
  exact ⟨le_rfl, hΔ_nonneg, c, hdist_lim, 0, fun n _ ↦ hperf n⟩

end GaussianZeroRate

end Papers.arxiv_2305_13116
