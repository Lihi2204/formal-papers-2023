module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Danil V. Davydov,
   Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, Mikhail E. Smorkalov, "About
   optimal loss function for training physics-informed neural networks under respecting
   causality", arXiv:2304.02282, https://arxiv.org/abs/2304.02282, DOI:
   https://doi.org/10.1134/S106456242460194X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution

import PaperLib.Analysis.Distribution.Leibniz
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Symmetric Heaviside Step Function, Classical Distributions, and Smooth Mollifiers

Lean 4 formalization (under standard Lean axioms) of the generalized-function primitives and
smooth mollifier approximations in Vasiliy A. Es'kin, Danil V. Davydov, Ekaterina D. Egorova,
Alexey O. Malkhanov, Mikhail A. Akhukov, and Mikhail E. Smorkalov, *About optimal loss function
for training physics-informed neural networks under respecting causality* (`arXiv:2304.02282v1`).

## Main declarations

* **Symmetric Heaviside & distributions**:
  `Papers.arxiv_2304_02282.heavisideStep`, `Papers.arxiv_2304_02282.heavisideStep_def`,
  `Papers.arxiv_2304_02282.heavisideStep_of_neg`, `Papers.arxiv_2304_02282.heavisideStep_zero`,
  `Papers.arxiv_2304_02282.heavisideStep_of_pos`,
  `Papers.arxiv_2304_02282.heavisideStep_neg_eq_one_sub`,
  `Papers.arxiv_2304_02282.heavisideStep_ae_eq_indicator_Ioi`,
  `Papers.arxiv_2304_02282.heavisideDist`,
  `Papers.arxiv_2304_02282.mapCLM_ofRealCLM_heavisideDist`,
  `Papers.arxiv_2304_02282.lineDerivOp_heavisideDist`,
  `Papers.arxiv_2304_02282.deltaDeriv_succ_apply`.
* **Logistic, Cauchy–Lorentz, and Gaussian mollifiers**:
  `Papers.arxiv_2304_02282.logisticHeaviside`,
  `Papers.arxiv_2304_02282.tendsto_logisticHeaviside_atTop`,
  `Papers.arxiv_2304_02282.cauchyKernelUnnorm`, `Papers.arxiv_2304_02282.cauchyKernel`,
  `Papers.arxiv_2304_02282.integral_cauchyKernelUnnorm`,
  `Papers.arxiv_2304_02282.integral_cauchyKernel`,
  `Papers.arxiv_2304_02282.tendsto_integral_cauchyKernel_mul`,
  `Papers.arxiv_2304_02282.tendsto_integral_cauchyKernelUnnorm_mul`,
  `Papers.arxiv_2304_02282.gaussianKernel`,
  `Papers.arxiv_2304_02282.integral_gaussianKernel`,
  `Papers.arxiv_2304_02282.tendsto_integral_gaussianKernel_mul`.

## Source correspondence

* `Eskin_PINN_2023.tex`:
  * `\label{eq14}`, `\label{eq20}`: `heavisideStep`, `heavisideStep_neg_eq_one_sub`,
    `heavisideDist`, `lineDerivOp_heavisideDist`.
  * `\label{eq22}`: `cauchyKernelUnnorm`, `cauchyKernel`, `integral_cauchyKernelUnnorm`,
    `integral_cauchyKernel`, `tendsto_integral_cauchyKernel_mul`,
    `tendsto_integral_cauchyKernelUnnorm_mul`.
  * `\label{eq43}`: `logisticHeaviside`, `logisticHeaviside_neg`,
    `tendsto_logisticHeaviside_atTop`.
  * `\label{eq47}`: `gaussianKernel`, `integral_gaussianKernel`,
    `tendsto_integral_gaussianKernel_mul`.
  * `\label{eq69}`: `deltaDeriv_succ_apply`.

## Formalization Notes

* **Eq. (22) normalization discrepancy (`\label{eq22}`, line 278)**: the printed kernel
  `cauchyKernelUnnorm σ x = σ / (x^2 + σ^2)` integrates over `ℝ` to `π` rather than `1`
  (`integral_cauchyKernelUnnorm`), so pairing against bounded continuous test functions converges
  to `π * f a` (`tendsto_integral_cauchyKernelUnnorm_mul`); `cauchyKernel` includes the `1 / π`
  normalization factor so that the total mass is `1` (`integral_cauchyKernel`) and approximate
  identities converge to `f a` (`tendsto_integral_cauchyKernel_mul`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_02282

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ### 1. Symmetric Heaviside Step Function and Classical Distributional Calculus -/

section Heaviside

/-- Symmetric pointwise Heaviside step function equal to `0` on `(-∞, 0)`, `1 / 2` at `0`, and
`1` on `(0, ∞)`. -/
def heavisideStep (t : ℝ) : ℝ := if t < 0 then 0 else if t = 0 then 1 / 2 else 1

/-- Definitional expansion of `heavisideStep`. -/
theorem heavisideStep_def (t : ℝ) :
    heavisideStep t = if t < 0 then 0 else if t = 0 then 1 / 2 else 1 := by rfl

/-- Value of `heavisideStep` on negative inputs. -/
@[simp, grind =]
theorem heavisideStep_of_neg {t : ℝ} (ht : t < 0) : heavisideStep t = 0 := by
  simp [heavisideStep_def, ht]

/-- Value of `heavisideStep` at `0`. -/
@[simp, grind =]
theorem heavisideStep_zero : heavisideStep 0 = 1 / 2 := by simp [heavisideStep_def]

/-- Value of `heavisideStep` on positive inputs. -/
@[simp, grind =]
theorem heavisideStep_of_pos {t : ℝ} (ht : 0 < t) : heavisideStep t = 1 := by
  simp [heavisideStep_def, ht.not_gt, ht.ne']

/-- Nonnegativity of `heavisideStep` on `ℝ`. -/
theorem heavisideStep_nonneg (t : ℝ) : 0 ≤ heavisideStep t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [heavisideStep_of_neg ht]
  · rw [heavisideStep_zero]; norm_num
  · rw [heavisideStep_of_pos ht]; norm_num

/-- Upper bound `heavisideStep t ≤ 1` on `ℝ`. -/
theorem heavisideStep_le_one (t : ℝ) : heavisideStep t ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [heavisideStep_of_neg ht]; norm_num
  · rw [heavisideStep_zero]; norm_num
  · rw [heavisideStep_of_pos ht]

/-- Measurability of `heavisideStep` on `ℝ`. -/
theorem measurable_heavisideStep : Measurable heavisideStep :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

/-- Reflection symmetry `heavisideStep (-x) = 1 - heavisideStep x` for all `x : ℝ`. -/
theorem heavisideStep_neg_eq_one_sub (x : ℝ) : heavisideStep (-x) = 1 - heavisideStep x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [heavisideStep_of_pos (neg_pos.mpr hx), heavisideStep_of_neg hx, sub_zero]
  · rw [neg_zero, heavisideStep_zero]; norm_num
  · rw [heavisideStep_of_neg (neg_lt_zero.mpr hx), heavisideStep_of_pos hx, sub_self]

/-- Partition-of-unity identity `heavisideStep x + heavisideStep (-x) = 1` for all `x : ℝ`. -/
theorem heavisideStep_add_neg_eq_one (x : ℝ) : heavisideStep x + heavisideStep (-x) = 1 := by
  rw [heavisideStep_neg_eq_one_sub]; ring

/-- Almost-everywhere equality between `heavisideStep` and `Set.indicator (Set.Ioi 0) 1` with
respect to Lebesgue measure. -/
theorem heavisideStep_ae_eq_indicator_Ioi :
    heavisideStep =ᵐ[volume] Set.indicator (Set.Ioi (0 : ℝ)) 1 := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff]
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with ht' | ht'
  · rw [heavisideStep_of_neg ht', Set.indicator_of_notMem (not_lt.mpr ht'.le)]
  · rw [heavisideStep_of_pos ht', Set.indicator_of_mem ht', Pi.one_apply]

/-- Local Lebesgue integrability of `t ↦ heavisideStep (-t) * a t + heavisideStep t * b t` for
continuous `a, b : ℝ → ℝ`. -/
theorem locallyIntegrableOn_heaviside_comb {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    LocallyIntegrableOn (fun t ↦ heavisideStep (-t) * a t + heavisideStep t * b t)
      (⊤ : Opens ℝ) volume := by
  rw [Opens.coe_top, locallyIntegrableOn_univ]
  have hmeas : AEStronglyMeasurable
      (fun t ↦ heavisideStep (-t) * a t + heavisideStep t * b t) volume :=
    ((measurable_heavisideStep.comp measurable_neg).mul ha.measurable |>.add
      (measurable_heavisideStep.mul hb.measurable)).aestronglyMeasurable
  refine (ha.norm.add hb.norm).locallyIntegrable.mono hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  have h1 : |heavisideStep (-t)| ≤ 1 :=
    (abs_of_nonneg (heavisideStep_nonneg _)).symm ▸ heavisideStep_le_one _
  have h2 : |heavisideStep t| ≤ 1 :=
    (abs_of_nonneg (heavisideStep_nonneg _)).symm ▸ heavisideStep_le_one _
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖heavisideStep (-t) * a t + heavisideStep t * b t‖
      ≤ |heavisideStep (-t)| * ‖a t‖ + |heavisideStep t| * ‖b t‖ := by
        simpa [Real.norm_eq_abs] using
          norm_add_le (heavisideStep (-t) * a t) (heavisideStep t * b t)
    _ ≤ 1 * ‖a t‖ + 1 * ‖b t‖ := by gcongr
    _ = ‖a t‖ + ‖b t‖ := by ring

/-- Local integrability of `heavisideStep` on `(⊤ : Opens ℝ)` with respect to Lebesgue measure. -/
theorem locallyIntegrableOn_heavisideStep :
    LocallyIntegrableOn heavisideStep (⊤ : Opens ℝ) volume := by
  simpa using locallyIntegrableOn_heaviside_comb continuous_zero continuous_one

/-- Classical real distribution on `ℝ` induced by `heavisideStep` via `Distribution.ofFun`. -/
def heavisideDist : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ) heavisideStep volume ⊤

/-- Definitional expansion of `heavisideDist`. -/
theorem heavisideDist_def :
    heavisideDist = Distribution.ofFun (⊤ : Opens ℝ) heavisideStep volume ⊤ := by rfl

/-- Pairing `heavisideDist φ` with a test function equals `∫ t in Ioi 0, φ t`. -/
@[simp, grind =]
theorem heavisideDist_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    heavisideDist φ = ∫ t in Set.Ioi (0 : ℝ), φ t := by
  rw [heavisideDist_def, Distribution.ofFun_apply locallyIntegrableOn_heavisideStep]
  have hcongr : (fun t : ℝ ↦ φ t • heavisideStep t) =ᵐ[volume]
      Set.indicator (Set.Ioi (0 : ℝ)) (φ : ℝ → ℝ) := by
    filter_upwards [heavisideStep_ae_eq_indicator_Ioi] with t ht
    by_cases h : t ∈ Set.Ioi (0 : ℝ) <;> simp [smul_eq_mul, ht, h]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioi]

/-- Complexifying `heavisideDist` yields the restriction of `TemperedDistribution.heavisideReal`
to `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
theorem mapCLM_ofRealCLM_heavisideDist :
    Distribution.mapCLM Complex.ofRealCLM heavisideDist =
      TemperedDistribution.toDistributionLM TemperedDistribution.heavisideReal := by
  ext φ
  rw [Distribution.mapCLM_apply, heavisideDist_apply, TemperedDistribution.toDistributionLM_apply,
    TemperedDistribution.heavisideReal_apply]
  have hint : IntegrableOn (φ : ℝ → ℝ) (Set.Ioi (0 : ℝ)) volume :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  simpa [TestFunction.toSchwartzCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint).symm

/-- Distributional derivative of `heavisideDist`: `∂_{1} heavisideDist = Distribution.delta 0`. -/
@[simp]
theorem lineDerivOp_heavisideDist :
    ∂_{(1 : ℝ)} heavisideDist = Distribution.delta (0 : ℝ) := by
  have hC : Distribution.mapCLM Complex.ofRealCLM (∂_{(1 : ℝ)} heavisideDist) =
      Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (0 : ℝ)) := by
    rw [← Distribution.lineDerivOp_mapCLM, mapCLM_ofRealCLM_heavisideDist,
      ← TemperedDistribution.toDistributionLM_lineDerivOp,
      TemperedDistribution.lineDerivOp_heavisideReal, TemperedDistribution.toDistributionLM_delta]
  ext φ; exact Complex.ofReal_injective (DFunLike.congr_fun hC φ)

/-- Integration-by-parts recursion for Dirac delta derivatives:
`δ_a^{(n+1)}(φ) = - δ_a^{(n)}(∂_1 φ)`. -/
theorem deltaDeriv_succ_apply (Ω : Opens ℝ) (a : ℝ) (n : ℕ) (φ : 𝓓(Ω, ℝ)) :
    (Distribution.deltaDeriv a (n + 1) : 𝓓'(Ω, ℝ)) φ =
      - (Distribution.deltaDeriv a n : 𝓓'(Ω, ℝ)) (∂_{(1 : ℝ)} φ) := by
  rw [Distribution.deltaDeriv_succ, Distribution.lineDerivOp_apply_apply, map_neg]

end Heaviside

/-! ### 2. Smooth Mollifiers (Logistic, Cauchy–Lorentz, and Gaussian) -/

section Mollifiers

/-- Logistic sigmoid approximation `(1 + exp (-2 * ε * x))⁻¹` to the Heaviside step function. -/
def logisticHeaviside (ε x : ℝ) : ℝ := (1 + Real.exp (-2 * ε * x))⁻¹

/-- Definitional expansion of `logisticHeaviside`. -/
theorem logisticHeaviside_def (ε x : ℝ) :
    logisticHeaviside ε x = (1 + Real.exp (-2 * ε * x))⁻¹ := by rfl

/-- Every value of `logisticHeaviside ε x` lies strictly in `(0, 1)`. -/
theorem logisticHeaviside_mem_Ioo (ε x : ℝ) : logisticHeaviside ε x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hexp : 0 < Real.exp (-2 * ε * x) := Real.exp_pos _
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [logisticHeaviside_def, inv_lt_one_iff₀]; exact Or.inr (by linarith)

/-- At `x = 0`, `logisticHeaviside ε 0 = 1 / 2`. -/
@[simp, grind =]
theorem logisticHeaviside_zero (ε : ℝ) : logisticHeaviside ε 0 = 1 / 2 := by
  rw [logisticHeaviside_def, mul_zero, Real.exp_zero]; norm_num

/-- Reflection symmetry `logisticHeaviside ε (-x) = 1 - logisticHeaviside ε x`. -/
theorem logisticHeaviside_neg (ε x : ℝ) :
    logisticHeaviside ε (-x) = 1 - logisticHeaviside ε x := by
  rw [logisticHeaviside_def, logisticHeaviside_def, show -2 * ε * -x = 2 * ε * x by ring,
    show -2 * ε * x = -(2 * ε * x) by ring, Real.exp_neg]
  have h1 : 1 + Real.exp (2 * ε * x) ≠ 0 := by positivity
  have h2 : 1 + (Real.exp (2 * ε * x))⁻¹ ≠ 0 := by positivity
  field_simp [h1, h2]; ring

/-- Pointwise convergence `logisticHeaviside ε x → heavisideStep x` as `ε → +∞` for all `x : ℝ`. -/
theorem tendsto_logisticHeaviside_atTop (x : ℝ) :
    Tendsto (fun ε ↦ logisticHeaviside ε x) atTop (𝓝 (heavisideStep x)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [heavisideStep_of_neg hx]
    have hexp : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (-2 * ε * x)) atTop atTop :=
      (tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (show (0 : ℝ) < -2 * x by linarith) tendsto_id))).congr
          fun ε ↦ by change 1 + Real.exp (-2 * x * ε) = 1 + Real.exp (-2 * ε * x); ring_nf
    simpa only [Function.comp_def, logisticHeaviside_def] using tendsto_inv_atTop_zero.comp hexp
  · simp [logisticHeaviside_zero, heavisideStep_zero]
  · rw [heavisideStep_of_pos hx]
    have hexp : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (-2 * ε * x)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (show -2 * x < (0 : ℝ) by linarith) tendsto_id))).congr
          fun ε ↦ by change 1 + Real.exp (-2 * x * ε) = 1 + Real.exp (-2 * ε * x); ring_nf
    simpa only [logisticHeaviside_def, inv_one] using hexp.inv₀ one_ne_zero

/-- Unnormalized Cauchy–Lorentz kernel `σ / (x^2 + σ^2)`. -/
def cauchyKernelUnnorm (σ x : ℝ) : ℝ := σ / (x ^ 2 + σ ^ 2)

/-- Definitional expansion of `cauchyKernelUnnorm`. -/
theorem cauchyKernelUnnorm_def (σ x : ℝ) : cauchyKernelUnnorm σ x = σ / (x ^ 2 + σ ^ 2) := by rfl

/-- Unit-mass normalized Cauchy–Lorentz kernel `(1 / π) * (σ / (x^2 + σ^2))`. -/
def cauchyKernel (σ x : ℝ) : ℝ := (1 / Real.pi) * (σ / (x ^ 2 + σ ^ 2))

/-- Definitional expansion of `cauchyKernel`. -/
theorem cauchyKernel_def (σ x : ℝ) :
    cauchyKernel σ x = (1 / Real.pi) * (σ / (x ^ 2 + σ ^ 2)) := by rfl

/-- Scaling identity `cauchyKernelUnnorm σ x = π * cauchyKernel σ x`. -/
theorem cauchyKernelUnnorm_eq_pi_mul_cauchyKernel (σ x : ℝ) :
    cauchyKernelUnnorm σ x = Real.pi * cauchyKernel σ x := by
  rw [cauchyKernelUnnorm_def, cauchyKernel_def]; field_simp [Real.pi_ne_zero]

/-- Positivity of `cauchyKernelUnnorm σ x` when `0 < σ`. -/
theorem cauchyKernelUnnorm_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < cauchyKernelUnnorm σ x :=
  div_pos hσ (by positivity)

/-- Positivity of `cauchyKernel σ x` when `0 < σ`. -/
theorem cauchyKernel_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < cauchyKernel σ x :=
  mul_pos (one_div_pos.mpr Real.pi_pos) (cauchyKernelUnnorm_pos hσ x)

/-- Peak value `cauchyKernelUnnorm σ 0 = σ⁻¹` for `σ ≠ 0`. -/
@[simp]
theorem cauchyKernelUnnorm_zero {σ : ℝ} (hσ : σ ≠ 0) : cauchyKernelUnnorm σ 0 = σ⁻¹ := by
  rw [cauchyKernelUnnorm_def, zero_pow two_ne_zero, zero_add, sq, ← div_div, div_self hσ, one_div]

/-- Pointwise vanishing `cauchyKernelUnnorm σ x → 0` as `σ → 0` whenever `x ≠ 0`. -/
theorem tendsto_cauchyKernelUnnorm_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun σ ↦ cauchyKernelUnnorm σ x) (𝓝 0) (𝓝 0) := by
  have hden : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousAt (fun σ : ℝ ↦ σ / (x ^ 2 + σ ^ 2)) 0 :=
    continuousAt_id.div (continuousAt_const.add (continuousAt_id.pow 2)) hden
  simpa [cauchyKernelUnnorm_def] using hcont.tendsto

private lemma cauchyKernel_eq_rescaled {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cauchyKernel σ x = σ⁻¹ * cauchyKernel 1 (σ⁻¹ * x) := by
  rw [cauchyKernel_def, cauchyKernel_def]; field_simp [hσ.ne', Real.pi_ne_zero]

private lemma integrable_cauchyKernel_one : Integrable (cauchyKernel 1) := by
  refine (integrable_inv_one_add_sq.const_mul (1 / Real.pi)).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [cauchyKernel_def]; simp only [one_pow, one_div]; ring_nf

/-- Total Lebesgue mass of `cauchyKernelUnnorm`: `∫ x : ℝ, cauchyKernelUnnorm σ x = π` for
`0 < σ`. -/
theorem integral_cauchyKernelUnnorm {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, cauchyKernelUnnorm σ x = Real.pi := by
  have hfun : (fun x : ℝ ↦ cauchyKernelUnnorm σ x) = fun x : ℝ ↦ σ⁻¹ * (1 + (σ⁻¹ * x) ^ 2)⁻¹ := by
    ext x; rw [cauchyKernelUnnorm_def]; field_simp [hσ.ne']; ring
  rw [hfun, integral_const_mul, integral_univ_inv_one_add_mul_sq σ⁻¹, abs_of_pos (inv_pos.mpr hσ)]
  field_simp [hσ.ne']

/-- Total Lebesgue mass of `cauchyKernel`: `∫ x : ℝ, cauchyKernel σ x = 1` for `0 < σ`. -/
theorem integral_cauchyKernel {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, cauchyKernel σ x = 1 := by
  have hfun : (fun x : ℝ ↦ cauchyKernel σ x) =
      fun x : ℝ ↦ (1 / Real.pi) * cauchyKernelUnnorm σ x := by ext x; rfl
  rw [hfun, integral_const_mul, integral_cauchyKernelUnnorm hσ, one_div_mul_cancel Real.pi_ne_zero]

/-- Unit-mass Gaussian kernel `(σ * √(2 * π))⁻¹ * exp (-x^2 / (2 * σ^2))` approximating the Dirac
delta distribution. -/
def gaussianKernel (σ x : ℝ) : ℝ :=
  (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2))

/-- Definitional expansion of `gaussianKernel`. -/
theorem gaussianKernel_def (σ x : ℝ) :
    gaussianKernel σ x = (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Strict positivity of `gaussianKernel σ x` for `0 < σ`. -/
theorem gaussianKernel_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < gaussianKernel σ x :=
  mul_pos (inv_pos.mpr (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))) (Real.exp_pos _)

/-- Total Lebesgue mass of `gaussianKernel`: `∫ x : ℝ, gaussianKernel σ x = 1` for `0 < σ`. -/
theorem integral_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, gaussianKernel σ x = 1 := by
  have hfun : (fun x : ℝ ↦ gaussianKernel σ x) =
      fun x : ℝ ↦ (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2) := by
    ext x; rw [gaussianKernel_def]; ring_nf
  rw [hfun, integral_const_mul, integral_gaussian (2 * σ ^ 2)⁻¹]
  have hsq : Real.sqrt (Real.pi / (2 * σ ^ 2)⁻¹) = σ * Real.sqrt (2 * Real.pi) := by
    rw [div_inv_eq_mul, show Real.pi * (2 * σ ^ 2) = σ ^ 2 * (2 * Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hsq]; exact inv_mul_cancel₀ (mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma gaussianKernel_eq_rescaled {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianKernel σ x = σ⁻¹ * gaussianKernel 1 (σ⁻¹ * x) := by
  rw [gaussianKernel_def, gaussianKernel_def]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma integrable_gaussianKernel_one : Integrable (gaussianKernel 1) := by
  refine ((integrable_exp_neg_mul_sq (b := (2 : ℝ)⁻¹) (by norm_num)).const_mul
    ((1 * Real.sqrt (2 * Real.pi))⁻¹)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [gaussianKernel_def]; ring_nf

private lemma tendsto_integral_rescaled_kernel {K : ℝ → ℝ}
    (hK_nonneg : ∀ y, 0 ≤ K y) (hK_int : Integrable K) (hK_mass : ∫ y, K y = 1)
    {f : ℝ → ℝ} (hf : Continuous f) (hbdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (a : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ x : ℝ, f x * (σ⁻¹ * K (σ⁻¹ * (x - a)))) (𝓝[>] 0) (𝓝 (f a)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hconv : ∀ {σ : ℝ}, 0 < σ →
      ∫ x : ℝ, f x * (σ⁻¹ * K (σ⁻¹ * (x - a))) = ∫ y : ℝ, f (σ * y + a) * K y := by
    intro σ hσ
    rw [← integral_add_right_eq_self (fun x ↦ f x * (σ⁻¹ * K (σ⁻¹ * (x - a)))) a]
    simp only [add_sub_cancel_right]
    have hcomp := Measure.integral_comp_mul_left (fun u : ℝ ↦ f (u + a) * (σ⁻¹ * K (σ⁻¹ * u))) σ
    rw [abs_of_pos (inv_pos.mpr hσ), smul_eq_mul] at hcomp
    have hsimp : (fun x : ℝ ↦ f (σ * x + a) * (σ⁻¹ * K (σ⁻¹ * (σ * x)))) =
        fun x : ℝ ↦ σ⁻¹ * (f (σ * x + a) * K x) := by
      ext x; rw [inv_mul_cancel_left₀ hσ.ne']; ring
    rw [hsimp, integral_const_mul] at hcomp
    exact (mul_left_cancel₀ (inv_ne_zero hσ.ne') hcomp).symm
  have hlim : Tendsto (fun σ : ℝ ↦ ∫ y : ℝ, f (σ * y + a) * K y) (𝓝[>] 0) (𝓝 (f a)) := by
    have hmeas : ∀ σ : ℝ, AEStronglyMeasurable (fun y ↦ f (σ * y + a) * K y) volume := fun σ ↦
      (hf.comp ((continuous_const.mul continuous_id).add continuous_const)).aestronglyMeasurable.mul
        hK_int.aestronglyMeasurable
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (F := fun σ y ↦ f (σ * y + a) * K y) (f := fun y ↦ f a * K y)
      (bound := fun y ↦ max C 0 * K y) (μ := volume) (l := 𝓝[>] 0)
      (Filter.Eventually.of_forall hmeas)
      (Filter.Eventually.of_forall fun σ ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg y)]
        exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (hK_nonneg y))
      (hK_int.const_mul (max C 0))
      (Filter.Eventually.of_forall fun y ↦ by
        have harg : Tendsto (fun σ : ℝ ↦ σ * y + a) (𝓝[>] 0) (𝓝 a) := by
          simpa using (((continuous_id.mul_const y).add_const a).tendsto 0).mono_left
            nhdsWithin_le_nhds
        exact (hf.continuousAt.tendsto.comp harg).mul_const (K y))
    simpa only [integral_const_mul, hK_mass, mul_one] using hdom
  exact hlim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ hσ ↦ (hconv hσ).symm)

/-- Approximate-identity limit for `cauchyKernel`: for continuous bounded `f` and `a : ℝ`,
`∫ f(x) cauchyKernel σ (x - a) dx → f(a)` as `σ → 0⁺`. -/
theorem tendsto_integral_cauchyKernel_mul {f : ℝ → ℝ} (hf : Continuous f)
    (hbdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (a : ℝ) :
    Tendsto (fun σ ↦ ∫ x : ℝ, f x * cauchyKernel σ (x - a)) (𝓝[>] 0) (𝓝 (f a)) := by
  have hbase := tendsto_integral_rescaled_kernel (fun y ↦ (cauchyKernel_pos one_pos y).le)
    integrable_cauchyKernel_one (integral_cauchyKernel one_pos) hf hbdd a
  refine hbase.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 0 < σ) ↦ ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [← cauchyKernel_eq_rescaled hσ])

/-- Approximate-identity limit for `cauchyKernelUnnorm`: for continuous bounded `f` and `a : ℝ`,
`∫ f(x) cauchyKernelUnnorm σ (x - a) dx → π * f(a)` as `σ → 0⁺`. -/
theorem tendsto_integral_cauchyKernelUnnorm_mul {f : ℝ → ℝ} (hf : Continuous f)
    (hbdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (a : ℝ) :
    Tendsto (fun σ ↦ ∫ x : ℝ, f x * cauchyKernelUnnorm σ (x - a))
      (𝓝[>] 0) (𝓝 (Real.pi * f a)) := by
  refine ((tendsto_integral_cauchyKernel_mul hf hbdd a).const_mul Real.pi).congr fun σ ↦ ?_
  simp only [cauchyKernelUnnorm_eq_pi_mul_cauchyKernel]
  rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Approximate-identity limit for `gaussianKernel`: for continuous bounded `f` and `a : ℝ`,
`∫ f(x) gaussianKernel σ (x - a) dx → f(a)` as `σ → 0⁺`. -/
theorem tendsto_integral_gaussianKernel_mul {f : ℝ → ℝ} (hf : Continuous f)
    (hbdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (a : ℝ) :
    Tendsto (fun σ ↦ ∫ x : ℝ, f x * gaussianKernel σ (x - a)) (𝓝[>] 0) (𝓝 (f a)) := by
  have hbase := tendsto_integral_rescaled_kernel (fun y ↦ (gaussianKernel_pos one_pos y).le)
    integrable_gaussianKernel_one (integral_gaussianKernel one_pos) hf hbdd a
  refine hbase.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 0 < σ) ↦ ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [← gaussianKernel_eq_rescaled hσ])

end Mollifiers

end Papers.arxiv_2304_02282

end

end
