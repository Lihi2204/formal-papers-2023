module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Liu, Zhihai Zhang, "Solving
   Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect", arXiv:2304.13924
   (v1), https://arxiv.org/abs/2304.13924. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import PaperLib.Statistics.Nonparametric.Regression
public import Papers.arxiv_2304_13924.NewsvendorModel
public import Papers.arxiv_2304_13924.WassersteinSensitivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence and Bias Analysis of the Approximate Gradient

Formalizes Propositions `prop::grad-converge` (`model.tex:163-169`, `appendix.tex:57-61`) and
`prop::fail-converge-grad` (`model.tex:173-176`, `appendix.tex:63-83`) of `arXiv:2304.13924v1`:
1. Leibniz separation (`expected_grad_ne_grad_expected_of_leibniz`) and smooth newsvendor
   counterexample (`counterexampleDemandPdf`, `newsvendor_expected_grad_ne_grad_expected`).
2. Kernel scaling invariance, `gaussianKernelD`, and `polyBandwidth_props` (`h N = (N + 1) ^ (-α)`).
3. General uniform a.s. consistency of Nadaraya--Watson regression (`kernelAvg_uniform_ae_tendsto`,
   `nadarayaWatsonDenom_eventually_pos_ae`, `nadarayaWatson_uniform_ae_tendsto`, `_sSup`).
4. Newsvendor approximate gradient (`def::appr-grad`): Lipschitz `p`-component, Glivenko--Cantelli
   bracketing for the discontinuous `q`-component (`newsvendorCondCDF_uniform_ae_tendsto`, noting
   the appendix equicontinuity issue in `README.md`), and the Gaussian/polynomial corollary.
-/

public section

open MeasureTheory Set Filter Finset BigOperators ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology ProbabilityTheory

namespace Papers.arxiv_2304_13924

/-! ### 1. Failure of Convergence to the True Objective Gradient (`prop::fail-converge-grad`) -/

section FailConvergeGrad

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace V] {ν : Measure V} {l pdf : E → V → ℝ} {gradL gradPdf : E → V → E}
  {bound : V → ℝ} {x₀ : E} {δ : ℝ} (hδ : 0 < δ)
  (hprod_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ l x v * pdf x v) ν)
  (hprod_int : Integrable (fun v ↦ l x₀ v * pdf x₀ v) ν)
  (hterm1_int : Integrable (fun v ↦ pdf x₀ v • gradL x₀ v) ν)
  (hterm2_int : Integrable (fun v ↦ l x₀ v • gradPdf x₀ v) ν)
  (hbound : ∀ᵐ v ∂ν, ∀ x ∈ Metric.ball x₀ δ, ‖pdf x v • gradL x v + l x v • gradPdf x v‖ ≤ bound v)
  (hbound_int : Integrable bound ν)
  (hl_diff : ∀ᵐ v ∂ν, ∀ x ∈ Metric.ball x₀ δ, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL x v)) x)
  (hpdf_diff : ∀ᵐ v ∂ν, ∀ x ∈ Metric.ball x₀ δ,
    HasFDerivAt (fun y ↦ pdf y v) (innerSL ℝ (gradPdf x v)) x)
  (hnonzero : ∫ v, l x₀ v • gradPdf x₀ v ∂ν ≠ 0)

include hδ hprod_meas hprod_int hterm1_int hterm2_int hbound hbound_int hl_diff hpdf_diff hnonzero

/-- **Proposition `prop::fail-converge-grad` (Leibniz separation)**: under the product-rule
differentiate--integrate hypotheses of `hasFDerivAt_integral_mul_pdf`, if the decision-dependent
density-derivative term `∫ v, l x₀ v • gradPdf x₀ v ∂ν` is nonzero, then the true Fréchet
derivative of `x ↦ ∫ v, l x v * pdf x v ∂ν` at `x₀` differs from `innerSL ℝ` of the expected
integrand gradient `∫ v, pdf x₀ v • gradL x₀ v ∂ν`. -/
theorem expected_grad_ne_grad_expected_of_leibniz :
    fderiv ℝ (fun x ↦ ∫ v, l x v * pdf x v ∂ν) x₀ ≠ innerSL ℝ (∫ v, pdf x₀ v • gradL x₀ v ∂ν) := by
  rw [(hasFDerivAt_integral_mul_pdf hδ hprod_meas hprod_int hterm1_int hterm2_int
    hbound hbound_int hl_diff hpdf_diff).fderiv]
  intro heq; have hinj := (InnerProductSpace.toDual ℝ E).injective heq
  exact hnonzero (by rwa [add_eq_left] at hinj)

/-- Consequently, any sequence `G` converging to the expected integrand gradient
`∫ v, pdf x₀ v • gradL x₀ v ∂ν` fails to converge to the true objective gradient at `x₀`. -/
theorem not_tendsto_true_grad_of_tendsto_expected_grad {G : ℕ → E}
    (hG : Tendsto G atTop (𝓝 (∫ v, pdf x₀ v • gradL x₀ v ∂ν))) :
    ¬ Tendsto G atTop (𝓝 ((InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun x ↦ ∫ v, l x v * pdf x v ∂ν) x₀))) := by
  intro htrue
  have h2 := congrArg (InnerProductSpace.toDual ℝ E) (tendsto_nhds_unique hG htrue).symm
  simp only [LinearIsometryEquiv.apply_symm_apply] at h2
  exact expected_grad_ne_grad_expected_of_leibniz hδ hprod_meas hprod_int hterm1_int
    hterm2_int hbound hbound_int hl_diff hpdf_diff hnonzero h2

end FailConvergeGrad

/-- Smooth decision-dependent demand density `f(p, d) = 1 + (1/2) * (p - 1) * (2 * d - 1)` on
`[0, 1]`, strictly positive for `p ∈ (0, 2)` and integrating to `1` for every `p : ℝ`. -/
noncomputable def counterexampleDemandPdf (p d : ℝ) : ℝ := 1 + (1 / 2 : ℝ) * (p - 1) * (2 * d - 1)

/-- Definitional unfolding of `counterexampleDemandPdf`. -/
lemma counterexampleDemandPdf_def :
    counterexampleDemandPdf = fun p d ↦ 1 + (1 / 2 : ℝ) * (p - 1) * (2 * d - 1) := by rfl

@[simp] lemma counterexampleDemandPdf_apply (p d : ℝ) :
    counterexampleDemandPdf p d = 1 + (1 / 2 : ℝ) * (p - 1) * (2 * d - 1) := by rfl

/-- For `p ∈ (0, 2)` and `d ∈ [0, 1]`, `counterexampleDemandPdf p d` is strictly positive. -/
theorem counterexampleDemandPdf_pos {p d : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 2)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) : 0 < counterexampleDemandPdf p d := by
  rw [counterexampleDemandPdf_apply]
  have h1 : |p - 1| < 1 := abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h2 : |2 * d - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hmul : |(1 / 2 : ℝ) * (p - 1) * (2 * d - 1)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [abs_nonneg (p - 1), abs_nonneg (2 * d - 1)]
  linarith [(abs_le.mp hmul).1]

private lemma intervalIntegral_quad (a b c u v : ℝ) :
    ∫ d in u..v, (a * d ^ 2 + b * d + c) =
      (a / 3 * v ^ 3 + b / 2 * v ^ 2 + c * v) - (a / 3 * u ^ 3 + b / 2 * u ^ 2 + c * u) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun d : ℝ ↦ a / 3 * d ^ 3 + b / 2 * d ^ 2 + c * d) (fun x _ ↦ ?_)
    ((by fun_prop : Continuous fun d : ℝ ↦ a * d ^ 2 + b * d + c).intervalIntegrable u v)
  have h1 : HasDerivAt (fun d : ℝ ↦ a / 3 * d ^ 3) (a / 3 * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (a / 3)
  have h2 : HasDerivAt (fun d : ℝ ↦ b / 2 * d ^ 2) (b / 2 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (b / 2)
  have h3 : HasDerivAt (fun d : ℝ ↦ a / 3 * d ^ 3 + b / 2 * d ^ 2 + c * d)
      (a / 3 * (3 * x ^ 2) + b / 2 * (2 * x) + c * 1) x :=
    (h1.add h2).add ((hasDerivAt_id' x).const_mul c)
  convert h3 using 1; ring

private lemma integral_Icc_split_half {f : ℝ → ℝ} (hf : Continuous f) {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hL : ∀ d ∈ Set.Icc (0 : ℝ) (1 / 2), f d = a₁ * d ^ 2 + b₁ * d + c₁)
    (hR : ∀ d ∈ Set.Icc (1 / 2 : ℝ) 1, f d = a₂ * d ^ 2 + b₂ * d + c₂) :
    ∫ d in Set.Icc (0 : ℝ) 1, f d =
      (a₁ / 24 + b₁ / 8 + c₁ / 2) + (7 * a₂ / 24 + 3 * b₂ / 8 + c₂ / 2) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (1 / 2)) (hf.intervalIntegrable (1 / 2) 1),
    intervalIntegral.integral_congr fun d h ↦
      hL d (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ h),
    intervalIntegral.integral_congr fun d h ↦
      hR d (Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ h),
    intervalIntegral_quad, intervalIntegral_quad]; ring

/-- For every `p : ℝ`, `counterexampleDemandPdf p` integrates to `1` over `[0, 1]`. -/
theorem integral_counterexampleDemandPdf_eq_one (p : ℝ) :
    ∫ d in Set.Icc (0 : ℝ) 1, counterexampleDemandPdf p d = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    show (fun d : ℝ ↦ counterexampleDemandPdf p d) =
      fun d : ℝ ↦ (0 : ℝ) * d ^ 2 + (p - 1) * d + (1 - (1 / 2 : ℝ) * (p - 1)) by
      ext d; rw [counterexampleDemandPdf_apply]; ring, intervalIntegral_quad]; ring

private lemma integral_min_half_Icc : ∫ d in Set.Icc (0 : ℝ) 1, min d (1 / 2 : ℝ) = 3 / 8 := by
  rw [integral_Icc_split_half (by fun_prop) (a₁ := 0) (b₁ := 1) (c₁ := 0) (a₂ := 0) (b₂ := 0)
    (c₂ := 1 / 2) (fun _ h ↦ by rw [min_eq_left h.2]; ring)
    (fun _ h ↦ by rw [min_eq_right h.1]; ring)]; norm_num

private lemma integral_min_half_mul_Icc :
    ∫ d in Set.Icc (0 : ℝ) 1, min d (1 / 2 : ℝ) * (2 * d - 1) = 1 / 12 := by
  rw [integral_Icc_split_half (by fun_prop) (a₁ := 2) (b₁ := -1) (c₁ := 0) (a₂ := 0) (b₂ := 1)
    (c₂ := -(1 / 2)) (fun _ h ↦ by rw [min_eq_left h.2]; ring)
    (fun _ h ↦ by rw [min_eq_right h.1]; ring)]; norm_num

private lemma integral_newsvendor_counterexample_eq (p : ℝ) :
    ∫ d in Set.Icc (0 : ℝ) 1,
        newsvendorProfit (1 / 2) 0 p (1 / 2) d * counterexampleDemandPdf p d =
      3 / 8 * p - 1 / 4 + 1 / 24 * p * (p - 1) := by
  have h1 : IntegrableOn (fun d : ℝ ↦ p * min d (1 / 2 : ℝ)) (Set.Icc 0 1) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc
  have h2 : IntegrableOn (fun d : ℝ ↦
      ((1 / 2 : ℝ) * p * (p - 1)) * (min d (1 / 2 : ℝ) * (2 * d - 1))) (Set.Icc 0 1) volume :=
    (by fun_prop : Continuous _).integrableOn_Icc
  have h12 : IntegrableOn (fun d : ℝ ↦ p * min d (1 / 2 : ℝ) + ((1 / 2 : ℝ) * p * (p - 1)) *
      (min d (1 / 2 : ℝ) * (2 * d - 1))) (Set.Icc 0 1) volume := h1.add h2
  have h3 : IntegrableOn (fun d : ℝ ↦ -(1 / 4 : ℝ) * counterexampleDemandPdf p d) (Set.Icc 0 1)
      volume := (by rw [counterexampleDemandPdf_def]; fun_prop : Continuous _).integrableOn_Icc
  rw [show (fun d : ℝ ↦ newsvendorProfit (1 / 2) 0 p (1 / 2) d * counterexampleDemandPdf p d) =
      fun d : ℝ ↦ (p * min d (1 / 2 : ℝ) + ((1 / 2 : ℝ) * p * (p - 1)) *
        (min d (1 / 2 : ℝ) * (2 * d - 1))) + (-(1 / 4 : ℝ) * counterexampleDemandPdf p d) by
      ext d; simp only [newsvendorProfit_apply, counterexampleDemandPdf_apply]; ring,
    integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_min_half_Icc, integral_min_half_mul_Icc,
    integral_counterexampleDemandPdf_eq_one]; ring

/-- **Proposition `prop::fail-converge-grad` (explicit newsvendor counterexample)**: for
`c = 1/2`, `s = 0`, `p = 1`, `q = 1/2` and the smooth demand density `counterexampleDemandPdf`
on `[0, 1]`, the true price derivative of expected profit is `5 / 12`, whereas the expected profit
price derivative is `3 / 8`, so they are strictly unequal. -/
theorem newsvendor_expected_grad_ne_grad_expected :
    deriv (fun p ↦ ∫ d in Set.Icc (0 : ℝ) 1,
        newsvendorProfit (1 / 2) 0 p (1 / 2) d * counterexampleDemandPdf p d) 1 ≠
      ∫ d in Set.Icc (0 : ℝ) 1, min d (1 / 2) * counterexampleDemandPdf 1 d := by
  have hderiv : HasDerivAt (fun p : ℝ ↦ 3 / 8 * p - 1 / 4 + 1 / 24 * p * (p - 1)) (5 / 12) 1 := by
    convert (((hasDerivAt_id' (1 : ℝ)).const_mul (3 / 8 : ℝ)).sub_const (1 / 4 : ℝ)).add
      (((hasDerivAt_id' (1 : ℝ)).const_mul (1 / 24 : ℝ)).mul
        ((hasDerivAt_id' (1 : ℝ)).sub_const 1)) using 1; norm_num
  rw [funext integral_newsvendor_counterexample_eq, hderiv.deriv,
    show (fun d : ℝ ↦ min d (1 / 2) * counterexampleDemandPdf 1 d) = fun d : ℝ ↦ min d (1 / 2 : ℝ)
      by ext d; rw [counterexampleDemandPdf_apply]; ring, integral_min_half_Icc]; norm_num

/-- Any sequence `G` converging to the expected profit price derivative in the concrete newsvendor
counterexample fails to converge to the true expected-profit price derivative at `p = 1`. -/
theorem newsvendor_not_tendsto_true_deriv {G : ℕ → ℝ}
    (hG : Tendsto G atTop
      (𝓝 (∫ d in Set.Icc (0 : ℝ) 1, min d (1 / 2) * counterexampleDemandPdf 1 d))) :
    ¬ Tendsto G atTop (𝓝 (deriv (fun p ↦ ∫ d in Set.Icc (0 : ℝ) 1,
        newsvendorProfit (1 / 2) 0 p (1 / 2) d * counterexampleDemandPdf p d) 1)) :=
  fun htrue ↦ newsvendor_expected_grad_ne_grad_expected (tendsto_nhds_unique htrue hG)

/-! ### 2. Kernel Scaling, `d`-Dimensional Gaussian Normalization, and Polynomial Bandwidth -/

/-- Scaling a kernel `K` by any nonzero constant leaves `nadarayaWatsonWeight` unchanged. -/
theorem nadarayaWatsonWeight_const_mul {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    {K : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (h : ℝ) (x : κ → α) (z : α) :
    nadarayaWatsonWeight (fun t ↦ a * K t) h x z = nadarayaWatsonWeight K h x z := by
  ext i
  have hden : nadarayaWatsonDenom (fun t ↦ a * K t) h x z = a * nadarayaWatsonDenom K h x z := by
    simp only [nadarayaWatsonDenom_apply, Finset.mul_sum]
  by_cases h0 : nadarayaWatsonDenom K h x z = 0
  · rw [nadarayaWatsonWeight_of_eq_zero (by rw [hden, h0, mul_zero]),
      nadarayaWatsonWeight_of_eq_zero h0]
  · rw [nadarayaWatsonWeight_of_ne_zero (by rw [hden]; exact mul_ne_zero ha h0),
      nadarayaWatsonWeight_of_ne_zero h0, hden, mul_div_mul_left _ _ ha]

/-- Normalized `d`-dimensional radial Gaussian kernel `K_d(t) = (2π)^{-d/2} exp(-t² / 2)`. -/
noncomputable def gaussianKernelD (d : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(t ^ 2) / 2)

/-- Definitional unfolding of `gaussianKernelD`. -/
lemma gaussianKernelD_def (d : ℕ) :
    gaussianKernelD d = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(t ^ 2) / 2) := by rfl

@[simp] lemma gaussianKernelD_apply (d : ℕ) (t : ℝ) :
    gaussianKernelD d t = (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(t ^ 2) / 2) := by rfl

/-- `gaussianKernelD` is nonnegative everywhere. -/
theorem gaussianKernelD_nonneg (d : ℕ) (t : ℝ) : 0 ≤ gaussianKernelD d t := by
  rw [gaussianKernelD_apply]; positivity

/-- `gaussianKernelD d` is bounded above by `(2π)^{-d/2}`. -/
theorem gaussianKernelD_le (d : ℕ) (t : ℝ) :
    gaussianKernelD d t ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ d := by
  rw [gaussianKernelD_apply]; simpa using mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (by positivity)

/-- The `d`-dimensional normalized Gaussian kernel produces the exact same Nadaraya--Watson
weights as the one-dimensional `gaussianKernel` from `NewsvendorModel.lean`. -/
theorem nadarayaWatsonWeight_gaussianKernelD_eq {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (d : ℕ) (h : ℝ) (x : κ → α) (z : α) :
    nadarayaWatsonWeight (gaussianKernelD d) h x z = nadarayaWatsonWeight gaussianKernel h x z := by
  set a : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.sqrt (2 * Real.pi)
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [show gaussianKernelD d = fun t ↦ a * gaussianKernel t by
    ext t; rw [gaussianKernelD_apply, gaussianKernel_apply]; dsimp only [a]; field_simp [hpi.ne']]
  exact nadarayaWatsonWeight_const_mul (by positivity) h x z

/-- `gaussianKernelD d ‖u‖` integrates to `1` over `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_gaussianKernelD_eq_one (d : ℕ) :
    ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernelD d ‖u‖ = 1 := by
  simp only [gaussianKernelD_apply, integral_const_mul]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hchange : ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-(‖u‖ ^ 2) / 2) =
      ∫ x : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) := by
    rw [← hmp.integral_comp' (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖u‖ ^ 2) / 2))]
    congr 1 with x; simp only [MeasurableEquiv.symm_symm]
    rw [show ‖(MeasurableEquiv.toLp 2 (Fin d → ℝ)) x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 by
      simp [EuclideanSpace.norm_sq_eq], ← Real.exp_sum]
    congr 1; rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [hchange, integral_fintype_prod_volume_eq_pow (f := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)),
    show ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) by
      simpa [div_eq_mul_inv, mul_comm] using integral_gaussian (1 / 2 : ℝ),
    Fintype.card_fin, inv_pow, inv_mul_cancel₀ (pow_ne_zero d hpi.ne')]

/-- `gaussianKernelD d` is globally Lipschitz with constant `(2π)^{-d/2}`. -/
theorem abs_gaussianKernelD_sub_le (d : ℕ) (t₁ t₂ : ℝ) :
    |gaussianKernelD d t₁ - gaussianKernelD d t₂| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ ^ d * |t₁ - t₂| := by
  have hexp_lip : LipschitzWith 1 (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (((differentiableAt_id.pow 2).neg).div_const 2).exp) fun t ↦ ?_
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2))
        (-t * Real.exp (-(t ^ 2) / 2)) t := by
      convert (by convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring :
        HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-t) t).exp using 1; ring
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, hd.deriv, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_pos (Real.exp_pos _), show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have hsq : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _; rw [sub_sq, sq_abs] at hsq
    linarith [Real.add_one_le_exp (t ^ 2 / 2)]
  have h1 := hexp_lip.dist_le_mul t₁ t₂
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
  rw [gaussianKernelD_apply, gaussianKernelD_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Concrete polynomial bandwidth verification: for `d ≥ 1` and `0 < α < 1 / (2 * d)`, the
bandwidth sequence `h N = (N + 1) ^ (-α)` is strictly positive, converges to `0`, and satisfies the
union-bound exponential summability condition for every `c > 0` and `p : ℕ`. -/
theorem polyBandwidth_props {d : ℕ} (hd : 0 < d) {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : α < 1 / (2 * (d : ℝ))) :
    let h : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1) ^ (-α)
    (∀ N, 0 < h N) ∧ Tendsto h atTop (𝓝 0) ∧
    (∀ c > 0, ∀ p : ℕ,
      Summable (fun N : ℕ ↦ (h N)⁻¹ ^ p * Real.exp (-c * (N : ℝ) * (h N) ^ (2 * d)))) := by
  intro h; refine ⟨fun N ↦ Real.rpow_pos_of_pos (by positivity) (-α),
    (tendsto_rpow_neg_atTop hα_pos).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop), fun c hc p ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; set β : ℝ := 1 - 2 * (d : ℝ) * α
  have hβ_pos : 0 < β := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hα_lt; dsimp [β]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((α * (p : ℝ) + 2) / β)
  have hm_ineq : α * (p : ℝ) + 2 < (m : ℝ) * β := (div_lt_iff₀ hβ_pos).mp hm
  set C : ℝ := (m.factorial : ℝ) / ((c / 2) ^ m)
  have hdom : Summable (fun N : ℕ ↦ C / ((N : ℝ) + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C).congr
      fun N ↦ by simp only [Nat.cast_add, Nat.cast_one]; ring
  rw [← summable_nat_add_iff 1] at hdom ⊢
  refine Summable.of_nonneg_of_le (fun N ↦ by positivity) (fun N ↦ ?_) hdom
  set x : ℝ := ((N + 1 : ℕ) : ℝ) + 1
  have hx_ge1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) (N + 1)]
  have hx_pos : 0 < x := by positivity
  have hh_inv : (h (N + 1))⁻¹ ^ p = x ^ (α * (p : ℝ)) := by
    dsimp [h, x]
    rw [← Real.rpow_neg hx_pos.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
  set u : ℝ := (c / 2) * x ^ β; have hu_pos : 0 < u := by positivity
  have hexp_le : Real.exp (-c * ((N + 1 : ℕ) : ℝ) * (h (N + 1)) ^ (2 * d)) ≤ Real.exp (-u) := by
    refine Real.exp_le_exp.mpr ?_
    have hpow : (h (N + 1)) ^ (2 * d) = x ^ (-(2 * (d : ℝ) * α)) := by
      dsimp [h, x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    have hpow_eq : x * x ^ (-(2 * (d : ℝ) * α)) = x ^ β := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; congr 1
    have hge : u ≤ c * ((N + 1 : ℕ) : ℝ) * (h (N + 1)) ^ (2 * d) := by
      rw [hpow, show u = c * (x / 2) * x ^ (-(2 * (d : ℝ) * α)) by dsimp [u]; rw [← hpow_eq]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
        dsimp [x]; linarith [show (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos N])
        hc.le) (Real.rpow_nonneg hx_pos.le _)
    linarith
  have hpoly : Real.exp (-u) ≤ C * x ^ (-(m : ℝ) * β) := by
    rw [Real.exp_neg]; refine ((inv_le_iff_one_le_mul₀' (Real.exp_pos u)).mpr (by
      rw [mul_div_assoc', one_le_div (pow_pos hu_pos m)]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
        (Real.pow_div_factorial_le_exp u hu_pos.le m)]) :
        (Real.exp u)⁻¹ ≤ (m.factorial : ℝ) / u ^ m).trans_eq ?_
    rw [show u ^ m = (c / 2) ^ m * x ^ ((m : ℝ) * β) by
          dsimp [u]
          rw [mul_pow, ← Real.rpow_natCast (x ^ β), ← Real.rpow_mul hx_pos.le, mul_comm β (m : ℝ)],
      show -(m : ℝ) * β = -((m : ℝ) * β) by ring, Real.rpow_neg hx_pos.le]
    dsimp [C]; rw [div_mul_eq_div_div, div_eq_mul_inv]
  calc (h (N + 1))⁻¹ ^ p * Real.exp (-c * ((N + 1 : ℕ) : ℝ) * (h (N + 1)) ^ (2 * d))
      ≤ x ^ (α * (p : ℝ)) * (C * x ^ (-(m : ℝ) * β)) := by
        rw [hh_inv]
        exact mul_le_mul_of_nonneg_left (hexp_le.trans hpoly) (Real.rpow_nonneg hx_pos.le _)
    _ = C * x ^ (α * (p : ℝ) + -(m : ℝ) * β) := by
        rw [← mul_assoc, mul_comm _ C, mul_assoc, ← Real.rpow_add hx_pos]
    _ ≤ C * x ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)) (by positivity)
    _ = C / x ^ 2 := by rw [Real.rpow_neg hx_pos.le, div_eq_mul_inv]; norm_cast

/-! ### 3. Uniform Almost-Sure Consistency of Nadaraya--Watson Regression (`prop::grad-converge`) -/

private lemma tendsto_sSup_image_zero_of_uniform {α : Type*} {K : Set α} (hK : K.Nonempty)
    {f : ℕ → α → ℝ} (hf_nn : ∀ N x, 0 ≤ f N x)
    (h : ∀ ε > 0, ∀ᶠ N in atTop, ∀ x ∈ K, f N x < ε) :
    Tendsto (fun N ↦ sSup (f N '' K)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h (ε / 2) (by positivity))
  obtain ⟨x₀, hx₀⟩ := hK; refine ⟨N₀, fun N hN ↦ ?_⟩
  have hbdd : BddAbove (f N '' K) := ⟨ε / 2, by rintro _ ⟨x, hx, rfl⟩; exact (hN₀ N hN x hx).le⟩
  have hs_nn : 0 ≤ sSup (f N '' K) := (hf_nn N x₀).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  have hs_le : sSup (f N '' K) ≤ ε / 2 :=
    csSup_le ⟨f N x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (hN₀ N hN x hx).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn]; linarith

private lemma exists_finset_cover_of_isBounded_euclideanSpace {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin k))} (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      ∃ S : Finset (EuclideanSpace ℝ (Fin k)),
        (∀ y ∈ S, y ∈ K) ∧ (∀ x ∈ K, ∃ y ∈ S, dist x y ≤ ρ) ∧ (S.card : ℝ) ≤ C * ρ⁻¹ ^ k := by
  classical
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : EuclideanSpace ℝ (Fin k)); set R' : ℝ := max R 0
  have hR'_mem : ∀ x ∈ K, ∀ j : Fin k, |x j| ≤ R' := fun x hx j ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x j).trans
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : ‖x‖ ≤ R).trans
        (le_max_left _ _))
  refine ⟨(2 * R' * ((k : ℝ) + 1) + 1) ^ k, by positivity, fun ρ ⟨hρ_pos, hρ_le1⟩ ↦ ?_⟩
  set δ : ℝ := ρ / ((k : ℝ) + 1); have hδ_pos : 0 < δ := by positivity
  set m : ℕ := Nat.floor (2 * R' / δ) + 1
  let idx : EuclideanSpace ℝ (Fin k) → (Fin k → Fin m) :=
    fun x j ↦ ⟨min (Nat.floor ((x j + R') / δ)) (m - 1), by omega⟩
  let I : Finset (Fin k → Fin m) := Finset.univ.filter fun α ↦ ∃ x ∈ K, idx x = α
  let rep : (Fin k → Fin m) → EuclideanSpace ℝ (Fin k) :=
    fun α ↦ if h : ∃ x ∈ K, idx x = α then Classical.choose h else 0
  refine ⟨I.image rep, fun y hy ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hy
    have hex := (Finset.mem_filter.mp hα).2; simpa [rep, hex] using (Classical.choose_spec hex).1
  · refine ⟨rep (idx x), Finset.mem_image.mpr
      ⟨idx x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, rfl⟩⟩, rfl⟩, ?_⟩
    set y := rep (idx x); have hex : ∃ x' ∈ K, idx x' = idx x := ⟨x, hx, rfl⟩
    have hy_spec : y ∈ K ∧ idx y = idx x := by simpa [y, rep, hex] using Classical.choose_spec hex
    have hfl_le : ∀ z ∈ K, ∀ j : Fin k, Nat.floor ((z j + R') / δ) ≤ m - 1 := fun z hz j ↦ by
      have := Nat.floor_mono (div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (hR'_mem z hz j)).2] : z j + R' ≤ 2 * R') hδ_pos.le)
      dsimp [m]; omega
    have hcoord : ∀ j : Fin k, |x j - y j| ≤ δ := fun j ↦ by
      have hxj := abs_le.mp (hR'_mem x hx j); have hyj := abs_le.mp (hR'_mem y hy_spec.1 j)
      have hfl_eq : Nat.floor ((y j + R') / δ) = Nat.floor ((x j + R') / δ) := by
        simpa [idx, min_eq_left (hfl_le x hx j), min_eq_left (hfl_le y hy_spec.1 j)] using
          congrArg (fun f : Fin k → Fin m ↦ (f j).val) hy_spec.2
      have hdiv : |(x j + R') / δ - (y j + R') / δ| ≤ 1 := abs_le.mpr
        ⟨by linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ x j + R') hδ_pos.le),
              hfl_eq ▸ Nat.lt_floor_add_one ((y j + R') / δ)],
         by linarith [Nat.lt_floor_add_one ((x j + R') / δ),
              hfl_eq ▸ Nat.floor_le (div_nonneg (by linarith : 0 ≤ y j + R') hδ_pos.le)]⟩
      rw [← sub_div, abs_div, abs_of_pos hδ_pos, div_le_one hδ_pos] at hdiv; simpa using hdiv
    have hsq : dist x y ^ 2 ≤ ρ ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_le_sum (g := fun _ ↦ δ ^ 2) fun j _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k] :
              (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2) (sq_nonneg δ)).trans_eq
              (by dsimp [δ]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]))
    nlinarith [dist_nonneg (x := x) (y := y)]
  · have hcard : (I.image rep).card ≤ m ^ k := Finset.card_image_le.trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp))
    have hm_le : (m : ℝ) ≤ (2 * R' * ((k : ℝ) + 1) + 1) * ρ⁻¹ := by
      have hfl := Nat.floor_le (div_nonneg (by positivity : 0 ≤ 2 * R') hδ_pos.le)
      have hinv1 : (1 : ℝ) ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_le1
      have hdiv_eq : 2 * R' / δ = 2 * R' * ((k : ℝ) + 1) * ρ⁻¹ := by dsimp [δ]; field_simp
      simp only [m, Nat.cast_add, Nat.cast_one]; linarith
    exact ((Nat.cast_le.mpr hcard).trans_eq (by push_cast; rfl)).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le k).trans_eq (mul_pow _ _ k))

private lemma measure_abs_sum_sub_integral_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {Y : Fin N → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_meas : ∀ i, Measurable (Y i))
    {B : ℝ} (hB : 0 < B) (h_bdd : ∀ i ω, |Y i ω| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t ≤ |∑ i : Fin N, (Y i ω - ∫ ω', Y i ω' ∂P)|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (N : ℝ) * B ^ 2))) := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ Y i ω - ∫ ω', Y i ω' ∂P
  set c : ℝ≥0 := ⟨B ^ 2, sq_nonneg B⟩
  have hS : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin N, Z i ω) (∑ _i : Fin N, c) P := by
    refine HasSubgaussianMGF.sum_of_iIndepFun
      (h_indep.comp (fun i y ↦ y - ∫ ω', Y i ω' ∂P) (fun _ ↦ measurable_id.sub_const _))
      fun i _ ↦ ?_
    have hc_eq : (‖B - -B‖₊ / 2 : ℝ≥0) ^ 2 = c := by
      apply NNReal.eq; push_cast
      rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_pos (by linarith : 0 < B + B)]
      change ((B + B) / 2) ^ 2 = B ^ 2; ring
    exact hc_eq ▸ hasSubgaussianMGF_of_mem_Icc (h_meas i).aemeasurable
      (ae_of_all P fun ω ↦ abs_le.mp (h_bdd i ω))
  have hsum_c : 2 * ((∑ _i : Fin N, c : ℝ≥0) : ℝ) = 2 * (N : ℝ) * B ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast]; change 2 * ((N : ℝ) * B ^ 2) = _; ring
  have hup : P.real {ω | t ≤ ∑ i : Fin N, Z i ω} ≤ Real.exp (-t ^ 2 / (2 * (N : ℝ) * B ^ 2)) :=
    hsum_c ▸ hS.measure_ge_le ht
  have hlo : P.real {ω | t ≤ -(∑ i : Fin N, Z i ω)} ≤
      Real.exp (-t ^ 2 / (2 * (N : ℝ) * B ^ 2)) := hsum_c ▸ hS.neg.measure_ge_le ht
  have hsub : {ω | t ≤ |∑ i : Fin N, Z i ω|} ⊆
      {ω | t ≤ ∑ i : Fin N, Z i ω} ∪ {ω | t ≤ -(∑ i : Fin N, Z i ω)} :=
    fun _ (hω : t ≤ |∑ i : Fin N, Z i _|) ↦ le_abs.mp hω
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (by
    rw [← ofReal_measureReal, ← ofReal_measureReal,
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith))

private lemma uniform_modulus_of_compact_lipschitz_continuousAt {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {K : Set α} (hK : IsCompact K)
    {cov : α → β} {m : α → β → ℝ} {Lc Lg : ℝ} (hLc : 0 ≤ Lc) (hLg : 0 ≤ Lg)
    (hcov : ∀ x₁ ∈ K, ∀ x₂ ∈ K, dist (cov x₁) (cov x₂) ≤ Lc * dist x₁ x₂)
    (hm_lip : ∀ x₁ ∈ K, ∀ x₂ ∈ K, ∀ u, |m x₁ u - m x₂ u| ≤ Lg * dist x₁ x₂)
    (hm_cont : ∀ x ∈ K, ContinuousAt (m x) (cov x)) :
    ∀ η > 0, ∃ δ > 0, ∀ x ∈ K, ∀ u : β, dist u (cov x) < δ → |m x u - m x (cov x)| < η := by
  classical
  intro η hη
  have hex : ∀ x ∈ K, ∃ r > 0, ∀ u : β, dist u (cov x) < 2 * r → |m x u - m x (cov x)| < η / 4 :=
    fun x hx ↦ by
      obtain ⟨δx, hδx_pos, hδx⟩ := Metric.continuousAt_iff.mp (hm_cont x hx) (η / 4) (by positivity)
      exact ⟨δx / 2, by positivity, fun u hu ↦ by simpa [Real.dist_eq] using hδx (by linarith)⟩
  choose r hr_pos hr_bound using hex
  let rad : α → ℝ := fun x ↦ if hx : x ∈ K then min (r x hx / (Lc + 1)) (η / (4 * (Lg + 1))) else 1
  obtain ⟨tSet, htK, htFin, ht_cov⟩ := hK.elim_finite_subcover_image
    (c := fun x ↦ Metric.ball x (rad x)) (fun _ _ ↦ Metric.isOpen_ball) (fun x hx ↦
      Set.mem_biUnion hx (Metric.mem_ball_self (by
        simp only [rad, hx, ↓reduceDIte]
        exact lt_min (div_pos (hr_pos x hx) (by positivity)) (by positivity))))
  let t : Finset α := htFin.toFinset
  by_cases hte : t.Nonempty
  · set δ := t.inf' hte (fun x ↦ if hx : x ∈ K then r x hx else 1)
    refine ⟨δ, (Finset.lt_inf'_iff hte).mpr fun x hx ↦ by
      have hxK : x ∈ K := htK (htFin.mem_toFinset.mp hx)
      simp only [hxK, ↓reduceDIte]; exact hr_pos x hxK, fun x hx u hu ↦ ?_⟩
    obtain ⟨x₀, hx₀t, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hx); have hx₀K : x₀ ∈ K := htK hx₀t
    have hdist_x : dist x x₀ < min (r x₀ hx₀K / (Lc + 1)) (η / (4 * (Lg + 1))) := by
      simpa [rad, hx₀K] using Metric.mem_ball.mp hx_ball
    have hcov_d : dist (cov x) (cov x₀) < r x₀ hx₀K := by
      have h1 := (lt_div_iff₀' (by positivity : 0 < Lc + 1)).mp
        (lt_of_lt_of_le hdist_x (min_le_left _ _))
      nlinarith [hcov x hx x₀ hx₀K, dist_nonneg (x := x) (y := x₀)]
    have hδ_le : δ ≤ r x₀ hx₀K := by
      simpa [hx₀K] using Finset.inf'_le (f := fun x ↦ if hx : x ∈ K then r x hx else 1)
        (htFin.mem_toFinset.mpr hx₀t)
    have hlip_le : Lg * dist x x₀ < η / 4 := by
      have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * (Lg + 1))).mp
        (lt_of_lt_of_le hdist_x (min_le_right _ _))
      nlinarith [dist_nonneg (x := x) (y := x₀)]
    linarith [hr_bound x₀ hx₀K u ((dist_triangle u (cov x) (cov x₀)).trans_lt (by linarith)),
      hr_bound x₀ hx₀K (cov x) (by linarith [hr_pos x₀ hx₀K]),
      (hm_lip x hx x₀ hx₀K u).trans_lt hlip_le, (hm_lip x hx x₀ hx₀K (cov x)).trans_lt hlip_le,
      abs_sub_le (m x u) (m x₀ u) (m x (cov x)),
      abs_sub_le (m x₀ u) (m x₀ (cov x₀)) (m x (cov x)),
      abs_sub_le (m x₀ (cov x₀)) (m x₀ (cov x)) (m x (cov x)),
      abs_sub_comm (m x₀ (cov x₀)) (m x₀ (cov x)), abs_sub_comm (m x₀ (cov x)) (m x (cov x))]
  · exact ⟨1, zero_lt_one, fun x hx _ _ ↦ by
      obtain ⟨x₀, hx₀tSet, _⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
      exact absurd ⟨x₀, htFin.mem_toFinset.mpr hx₀tSet⟩ hte⟩

private lemma exists_tail_radius_lt {d : ℕ} {K : ℝ → ℝ}
    (hK_nonneg : ∀ t, 0 ≤ K t) (hK_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ K ‖w‖))
    {η : ℝ} (hη : 0 < η) : ∃ R > 0, ∫ w : EuclideanSpace ℝ (Fin d),
      Set.indicator {w : EuclideanSpace ℝ (Fin d) | R ≤ ‖w‖} (fun w ↦ K ‖w‖) w < η := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n w ↦ Set.indicator {w : EuclideanSpace ℝ (Fin d) | (n : ℝ) + 1 ≤ ‖w‖} (fun w ↦ K ‖w‖) w
  have htend := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ ↦ (0 : ℝ))
    (fun w ↦ K ‖w‖) (fun n ↦ hK_int.aestronglyMeasurable.indicator
      (measurableSet_le measurable_const continuous_norm.measurable)) hK_int
    (fun n ↦ ae_of_all _ fun w ↦ by
      dsimp only [f]; rw [Real.norm_eq_abs]; by_cases hw : (n : ℝ) + 1 ≤ ‖w‖
      · rw [Set.indicator_of_mem hw, abs_of_nonneg (hK_nonneg _)]
      · rw [Set.indicator_of_notMem hw, abs_zero]; exact hK_nonneg _)
    (ae_of_all _ fun w ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [f, not_le.mpr (by linarith [Nat.cast_le (α := ℝ).mpr hn] : ‖w‖ < (n : ℝ) + 1)])
  rw [integral_zero] at htend
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hη))
  exact ⟨(N : ℝ) + 1, by positivity, hN N le_rfl⟩

section KernelAvgMain

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
  {P : Measure Ω} [IsProbabilityMeasure P] {d k : ℕ}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {D : ℕ → Ω → V}
  {pdf : EuclideanSpace ℝ (Fin d) → ℝ} {κ : Kernel (EuclideanSpace ℝ (Fin d)) V} [IsMarkovKernel κ]
  {K : ℝ → ℝ} {h : ℕ → ℝ} {K_dec : Set (EuclideanSpace ℝ (Fin k))}
  {cov : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} {M_p M_K L_K L_cov : ℝ}
  (h_meas : ∀ i, Measurable (fun ω ↦ (X i ω, D i ω)))
  (h_indep : iIndepFun (fun i ω ↦ (X i ω, D i ω)) P)
  (h_law : ∀ i, Measure.map (fun ω ↦ (X i ω, D i ω)) P =
    (volume.withDensity (fun u ↦ ENNReal.ofReal (pdf u))) ⊗ₘ κ)
  (hpdf_meas : Measurable pdf) (hpdf_nonneg : ∀ u, 0 ≤ pdf u) (hpdf_bdd : ∀ u, pdf u ≤ M_p)
  (hpdf_int : Integrable pdf volume) (hpdf_cont : ∀ x ∈ K_dec, ContinuousAt pdf (cov x))
  (hK_nonneg : ∀ t, 0 ≤ K t) (hK_bdd : ∀ t, K t ≤ M_K)
  (hK_lip : ∀ t₁ t₂, |K t₁ - K t₂| ≤ L_K * |t₁ - t₂|)
  (hK_one : ∫ u : EuclideanSpace ℝ (Fin d), K ‖u‖ = 1) (hK_dec : IsCompact K_dec)
  (hcov_lip : ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, ‖cov x₁ - cov x₂‖ ≤ L_cov * dist x₁ x₂)
  (hh_pos : ∀ N, 0 < h N) (hh_zero : Tendsto h atTop (𝓝 0))
  (hh_sum : ∀ c > 0, ∀ p : ℕ,
    Summable (fun N : ℕ ↦ (h N)⁻¹ ^ p * Real.exp (-c * (N : ℝ) * (h N) ^ (2 * d))))

private lemma continuous_of_lip {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ t₁ t₂, |f t₁ - f t₂| ≤ L * |t₁ - t₂|) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, (abs_nonneg _).trans (by simpa using hf 0 1)⟩)
    fun t₁ t₂ ↦ by rw [Real.dist_eq, Real.dist_eq]; exact hf t₁ t₂).continuous

omit [IsProbabilityMeasure P] in
include h_meas h_law hpdf_meas hpdf_nonneg hpdf_int hK_nonneg hK_bdd in
private lemma kernelAvg_integral_term_eq {g : EuclideanSpace ℝ (Fin k) → V → ℝ} {M_g : ℝ}
    (hK_cont : Continuous K) {x : EuclideanSpace ℝ (Fin k)} (hg_meas : Measurable (g x))
    (hg_bdd : ∀ v, |g x v| ≤ M_g) {hn : ℝ} (hhn : 0 < hn) (i : ℕ) :
    ∫ ω, (hn ^ d)⁻¹ * (K (dist (cov x) (X i ω) / hn) * g x (D i ω)) ∂P =
      ∫ w : EuclideanSpace ℝ (Fin d),
        K ‖w‖ * (pdf (cov x + hn • w) * ∫ v, g x v ∂(κ (cov x + hn • w))) := by
  set μX := volume.withDensity (fun u : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (pdf u))
  have hμX_fin := isFiniteMeasure_withDensity_ofReal hpdf_int.2
  let φ : EuclideanSpace ℝ (Fin d) × V → ℝ := fun p ↦ K (dist (cov x) p.1 / hn) * g x p.2
  have hφ_meas : Measurable φ := (hK_cont.measurable.comp
    (((continuous_const.dist continuous_id).div_const hn).measurable.comp measurable_fst)).mul
    (hg_meas.comp measurable_snd)
  have hφ_int : Integrable φ (μX ⊗ₘ κ) := Integrable.of_bound hφ_meas.aestronglyMeasurable
    (M_K * max M_g 0) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg _)]
      exact mul_le_mul (hK_bdd _) ((hg_bdd p.2).trans (le_max_left _ _)) (abs_nonneg _)
        ((hK_nonneg 0).trans (hK_bdd 0)))
  rw [integral_const_mul]; change (hn ^ d)⁻¹ * ∫ ω, φ (X i ω, D i ω) ∂P = _
  rw [show ∫ ω, φ (X i ω, D i ω) ∂P = ∫ p, φ p ∂(μX ⊗ₘ κ) by
      rw [← h_law i]
      exact (integral_map (h_meas i).aemeasurable hφ_meas.aestronglyMeasurable).symm,
    Measure.integral_compProd hφ_int,
    show (fun u ↦ ∫ v, φ (u, v) ∂(κ u)) = fun u ↦ K (dist (cov x) u / hn) * ∫ v, g x v ∂(κ u) by
      ext u; dsimp [φ]; exact integral_const_mul _ _,
    integral_withDensity_eq_integral_toReal_smul hpdf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun u ↦ (ENNReal.ofReal (pdf u)).toReal •
        (K (dist (cov x) u / hn) * ∫ v, g x v ∂(κ u))) =
      fun u ↦ K (dist (cov x) u / hn) * (pdf u * ∫ v, g x v ∂(κ u)) by
      ext u; rw [ENNReal.toReal_ofReal (hpdf_nonneg u), smul_eq_mul]; ring,
    ← integral_add_left_eq_self
      (fun u ↦ K (dist (cov x) u / hn) * (pdf u * ∫ v, g x v ∂(κ u))) (cov x)]
  have hscale := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (fun z ↦ K (dist (cov x) (cov x + z) / hn)
      * (pdf (cov x + z) * ∫ v, g x v ∂(κ (cov x + z)))) hn (hR := hhn.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale; rw [← hscale]; congr 1 with w
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hhn.le,
    mul_div_cancel_left₀ _ hhn.ne']

include h_meas hK_nonneg hK_bdd in
private lemma integrable_kernelTerm {g : EuclideanSpace ℝ (Fin k) → V → ℝ} {M_g : ℝ}
    (hK_cont : Continuous K) {x : EuclideanSpace ℝ (Fin k)} (hg_meas : Measurable (g x))
    (hg_bdd : ∀ v, |g x v| ≤ M_g) {hn : ℝ} (hhn : 0 < hn) (i : ℕ) :
    Integrable (fun ω ↦ (hn ^ d)⁻¹ * (K (dist (cov x) (X i ω) / hn) * g x (D i ω))) P :=
  Integrable.of_bound (measurable_const.mul ((hK_cont.measurable.comp
    (((continuous_const.dist continuous_id).div_const hn).measurable.comp
      (measurable_fst.comp (h_meas i)))).mul
    (hg_meas.comp (measurable_snd.comp (h_meas i))))).aestronglyMeasurable
    ((hn ^ d)⁻¹ * (M_K * max M_g 0)) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul,
        abs_of_nonneg (hK_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hK_bdd _) ((hg_bdd _).trans (le_max_left _ _))
        (abs_nonneg _) ((hK_nonneg 0).trans (hK_bdd 0))) (by positivity))

include hpdf_meas hpdf_nonneg hpdf_bdd hpdf_cont hK_nonneg hK_one hK_dec hcov_lip hh_pos hh_zero in
private lemma kernelAvg_bias_uniform {g : EuclideanSpace ℝ (Fin k) → V → ℝ} {M_g L_g : ℝ}
    (hK_cont : Continuous K) (hg_meas : ∀ x ∈ K_dec, Measurable (g x))
    (hg_bdd : ∀ x ∈ K_dec, ∀ v, |g x v| ≤ M_g)
    (hg_lip : ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, ∀ v, |g x₁ v - g x₂ v| ≤ L_g * dist x₁ x₂)
    (hm_cont : ∀ x ∈ K_dec, ContinuousAt (fun u ↦ ∫ v, g x v ∂(κ u)) (cov x)) :
    ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ x ∈ K_dec,
      |(∫ w : EuclideanSpace ℝ (Fin d),
          K ‖w‖ * (pdf (cov x + h N • w) * ∫ v, g x v ∂(κ (cov x + h N • w)))) -
        pdf (cov x) * ∫ v, g x v ∂(κ (cov x))| < ε := by
  have hMp_nn : 0 ≤ M_p := (hpdf_nonneg 0).trans (hpdf_bdd 0)
  set Lc : ℝ := max L_cov 0; set Mg : ℝ := max M_g 0; set Lg : ℝ := max L_g 0
  have hcov' : ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, dist (cov x₁) (cov x₂) ≤ Lc * dist x₁ x₂ :=
    fun x₁ hx₁ x₂ hx₂ ↦ (dist_eq_norm (cov x₁) (cov x₂)).trans_le
      ((hcov_lip x₁ hx₁ x₂ hx₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
  have hK_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ K ‖w‖) volume := by
    by_contra hni; rw [integral_undef hni] at hK_one; norm_num at hK_one
  let m : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) → ℝ := fun x u ↦ ∫ v, g x v ∂(κ u)
  let F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) → ℝ := fun x u ↦ pdf u * m x u
  have hg_int : ∀ x ∈ K_dec, ∀ u, Integrable (g x) (κ u) := fun x hx u ↦
    Integrable.of_bound (hg_meas x hx).aestronglyMeasurable Mg (ae_of_all _ fun v ↦
      (Real.norm_eq_abs _).trans_le ((hg_bdd x hx v).trans (le_max_left _ _)))
  have hm_bdd : ∀ x ∈ K_dec, ∀ u, |m x u| ≤ Mg := fun x hx u ↦ by
    simpa [m, Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const (μ := κ u)
      (f := g x) (C := Mg) (ae_of_all _ fun v ↦
        (Real.norm_eq_abs _).trans_le ((hg_bdd x hx v).trans (le_max_left _ _)))
  have hm_lip : ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, ∀ u, |m x₁ u - m x₂ u| ≤ Lg * dist x₁ x₂ :=
    fun x₁ hx₁ x₂ hx₂ u ↦ by
      dsimp [m]; rw [← integral_sub (hg_int x₁ hx₁ u) (hg_int x₂ hx₂ u)]
      simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const (μ := κ u)
        (C := Lg * dist x₁ x₂) (ae_of_all _ fun v ↦ (Real.norm_eq_abs _).trans_le
          ((hg_lip x₁ hx₁ x₂ hx₂ v).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)))
  have hF_bdd : ∀ x ∈ K_dec, ∀ u, |F x u| ≤ M_p * Mg := fun x hx u ↦ by
    dsimp [F]; rw [abs_mul, abs_of_nonneg (hpdf_nonneg u)]
    exact mul_le_mul (hpdf_bdd u) (hm_bdd x hx u) (abs_nonneg _) hMp_nn
  intro ε hε
  obtain ⟨δp, hδp_pos, hδp⟩ := uniform_modulus_of_compact_lipschitz_continuousAt hK_dec
    (le_max_right _ _) le_rfl hcov' (m := fun _ u ↦ pdf u) (fun _ _ _ _ _ ↦ by simp) hpdf_cont
    (ε / (4 * (Mg + 1))) (by positivity)
  obtain ⟨δm, hδm_pos, hδm⟩ := uniform_modulus_of_compact_lipschitz_continuousAt hK_dec
    (le_max_right _ _) (le_max_right _ _) hcov' hm_lip hm_cont (ε / (4 * (M_p + 1))) (by positivity)
  obtain ⟨R, hR_pos, hR_tail⟩ := exists_tail_radius_lt hK_nonneg hK_int
    (η := ε / (4 * (M_p * Mg + 1))) (by positivity)
  filter_upwards [(by simpa using hh_zero.mul_const R : Tendsto (fun N ↦ h N * R) atTop (𝓝 0))
    |>.eventually (gt_mem_nhds (lt_min hδp_pos hδm_pos))] with N hNR x hx
  have hprod_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ K ‖w‖ * F x (cov x + h N • w)) :=
    (hK_int.const_mul (M_p * Mg)).mono'
      ((hK_cont.measurable.comp continuous_norm.measurable).mul
        ((hpdf_meas.mul (hg_meas x hx).stronglyMeasurable.integral_kernel.measurable).comp
          (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg _), mul_comm (M_p * Mg)]
        exact mul_le_mul_of_nonneg_left (hF_bdd x hx _) (hK_nonneg _))
  change |(∫ w : EuclideanSpace ℝ (Fin d), K ‖w‖ * F x (cov x + h N • w)) - F x (cov x)| < ε
  rw [(by rw [integral_mul_const, hK_one, one_mul] :
      (∫ w, K ‖w‖ * F x (cov x + h N • w)) - F x (cov x) =
      (∫ w, K ‖w‖ * F x (cov x + h N • w)) - ∫ w, K ‖w‖ * F x (cov x)),
    ← integral_sub hprod_int (hK_int.mul_const _),
    show (fun w : EuclideanSpace ℝ (Fin d) ↦
        K ‖w‖ * F x (cov x + h N • w) - K ‖w‖ * F x (cov x)) =
      fun w ↦ K ‖w‖ * (F x (cov x + h N • w) - F x (cov x)) by ext w; ring]
  have hset_meas : MeasurableSet {w : EuclideanSpace ℝ (Fin d) | R ≤ ‖w‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hdiff_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      K ‖w‖ * (F x (cov x + h N • w) - F x (cov x))) :=
    (hprod_int.sub (hK_int.mul_const (F x (cov x)))).congr (ae_of_all _ fun w ↦ by
      simp only [Pi.sub_apply]; ring)
  have hnorm_le := (norm_integral_le_integral_norm _).trans (integral_mono hdiff_int.norm
    ((hK_int.const_mul (ε / 2)).add ((hK_int.indicator hset_meas).const_mul (2 * (M_p * Mg))))
    fun w ↦ by
      set u := cov x + h N • w; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg _)]
      by_cases hw : R ≤ ‖w‖
      · rw [Pi.add_apply, Set.indicator_of_mem hw]
        nlinarith [abs_sub (F x u) (F x (cov x)), hF_bdd x hx u, hF_bdd x hx (cov x), hK_nonneg ‖w‖]
      · rw [Pi.add_apply, Set.indicator_of_notMem hw, mul_zero, add_zero]
        have hdist_u : dist u (cov x) < min δp δm := by
          dsimp [u]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hh_pos N).le]
          exact (mul_lt_mul_of_pos_left (not_le.mp hw) (hh_pos N)).trans hNR
        have h1 : |(pdf u - pdf (cov x)) * m x u| ≤ ε / 4 := (abs_mul _ _).trans_le
          ((mul_le_mul (hδp x hx u (lt_of_lt_of_le hdist_u (min_le_left _ _))).le
            (hm_bdd x hx u) (abs_nonneg _) (by positivity)).trans (by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith))
        have h2 : |pdf (cov x) * (m x u - m x (cov x))| ≤ ε / 4 := by
          rw [abs_mul, abs_of_nonneg (hpdf_nonneg _)]
          exact (mul_le_mul (hpdf_bdd _) (hδm x hx u (lt_of_lt_of_le hdist_u (min_le_right _ _))).le
            (abs_nonneg _) hMp_nn).trans (by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
        have hF_lt : |F x u - F x (cov x)| ≤ ε / 2 := by
          rw [show F x u - F x (cov x) = (pdf u - pdf (cov x)) * m x u +
              pdf (cov x) * (m x u - m x (cov x)) by dsimp [F]; ring]
          linarith [abs_add_le ((pdf u - pdf (cov x)) * m x u)
            (pdf (cov x) * (m x u - m x (cov x)))]
        nlinarith [hK_nonneg ‖w‖])
  simp only [Real.norm_eq_abs, Pi.add_apply] at hnorm_le
  rw [integral_add (hK_int.const_mul _) ((hK_int.indicator hset_meas).const_mul _),
    integral_const_mul, integral_const_mul, hK_one, mul_one] at hnorm_le
  have htail_lt : (2 * (M_p * Mg)) * (ε / (4 * (M_p * Mg + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith [mul_le_mul_of_nonneg_left hR_tail.le (by positivity : 0 ≤ 2 * (M_p * Mg))]

include h_meas h_indep hK_nonneg hK_bdd hK_lip hK_dec hcov_lip hh_pos hh_zero hh_sum in
private lemma kernelAvg_var_uniform_ae {g : EuclideanSpace ℝ (Fin k) → V → ℝ} {M_g L_g : ℝ}
    (hg_meas : ∀ x ∈ K_dec, Measurable (g x)) (hg_bdd : ∀ x ∈ K_dec, ∀ v, |g x v| ≤ M_g)
    (hg_lip : ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, ∀ v, |g x₁ v - g x₂ v| ≤ L_g * dist x₁ x₂)
    {ε : ℝ} (hε : 0 < ε) :
    let rHat : ℕ → EuclideanSpace ℝ (Fin k) → Ω → ℝ := fun N x ω ↦
      ((N : ℝ) * (h N) ^ d)⁻¹ * ∑ i : Fin N, K (dist (cov x) (X i ω) / h N) * g x (D i ω)
    ∀ᵐ ω ∂P, ∀ᶠ (N : ℕ) in atTop, ∀ x ∈ K_dec, |rHat N x ω - ∫ ω', rHat N x ω' ∂P| < ε := by
  intro rHat
  have hMK_nn : 0 ≤ M_K := (hK_nonneg 0).trans (hK_bdd 0)
  have hLK_nn : 0 ≤ L_K := (abs_nonneg _).trans (by simpa using hK_lip 0 1)
  set Lc : ℝ := max L_cov 0; set Mg : ℝ := max M_g 0; set Lg : ℝ := max L_g 0
  have hK_cont : Continuous K := continuous_of_lip hK_lip
  let C_lip : ℕ → ℝ := fun N ↦ (L_K * Lc * Mg) / (h N) ^ (d + 1) + (M_K * Lg) / (h N) ^ d
  have hClip_nn : ∀ N, 0 ≤ C_lip N := fun N ↦ by have := hh_pos N; dsimp [C_lip]; positivity
  have hrHat_lip : ∀ (N : ℕ), 0 < N → ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, ∀ ω : Ω,
      |rHat N x₁ ω - rHat N x₂ ω| ≤ C_lip N * dist x₁ x₂ := fun N hN x₁ hx₁ x₂ hx₂ ω ↦ by
    have hhn := hh_pos N; dsimp [rHat]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ ↦ ((L_K * Lc * Mg) / h N + M_K * Lg) * dist x₁ x₂)
        fun i _ ↦ ?_)) (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [C_lip]; rw [pow_succ]; field_simp [Nat.cast_ne_zero.mpr hN.ne', hhn.ne'])
    set k₁ := K (dist (cov x₁) (X i ω) / h N); set k₂ := K (dist (cov x₂) (X i ω) / h N)
    set g₁ := g x₁ (D i ω); set g₂ := g x₂ (D i ω)
    have hKd : |k₁ - k₂| ≤ L_K * (Lc * dist x₁ x₂ / h N) := (hK_lip _ _).trans
      (mul_le_mul_of_nonneg_left (by
        rw [← sub_div, abs_div, abs_of_pos hhn]
        refine div_le_div_of_nonneg_right ((abs_dist_sub_le _ _ _).trans ?_) hhn.le
        rw [dist_eq_norm]; exact (hcov_lip x₁ hx₁ x₂ hx₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)) hLK_nn)
    have ht1 : |(k₁ - k₂) * g₁| ≤ ((L_K * Lc * Mg) / h N) * dist x₁ x₂ := (abs_mul _ _).trans_le
      ((mul_le_mul hKd ((hg_bdd x₁ hx₁ _).trans (le_max_left _ _)) (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
    have ht2 : |k₂ * (g₁ - g₂)| ≤ (M_K * Lg) * dist x₁ x₂ := by
      rw [abs_mul, abs_of_nonneg (hK_nonneg _)]
      exact (mul_le_mul (hK_bdd _) ((hg_lip x₁ hx₁ x₂ hx₂ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)) (abs_nonneg _) hMK_nn).trans_eq
        (by ring)
    rw [show k₁ * g₁ - k₂ * g₂ = (k₁ - k₂) * g₁ + k₂ * (g₁ - g₂) by ring]
    linarith [abs_add_le ((k₁ - k₂) * g₁) (k₂ * (g₁ - g₂))]
  have hrHat_int : ∀ N x, x ∈ K_dec → Integrable (rHat N x) P := fun N x hx ↦ by
    rw [show rHat N x = fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ((h N) ^ d)⁻¹ * (K (dist (cov x) (X i ω) / h N) * g x (D i ω)) by
      ext ω; dsimp [rHat]; rw [← Finset.mul_sum, mul_inv, mul_assoc]]
    exact (integrable_finsetSum Finset.univ fun (i : Fin N) _ ↦ integrable_kernelTerm h_meas
      hK_nonneg hK_bdd hK_cont (hg_meas x hx) (hg_bdd x hx) (hh_pos N) i.val).const_mul _
  obtain ⟨C_net, hC_net_nn, hcover_net⟩ :=
    exists_finset_cover_of_isBounded_euclideanSpace hK_dec.isBounded
  set B : ℝ := max (M_K * Mg) 1; have hB_pos : 0 < B := by positivity
  set c_ε : ℝ := ε ^ 2 / (8 * B ^ 2); have hc_ε_pos : 0 < c_ε := by positivity
  let A : ℕ → Set Ω := fun N ↦ {ω | ∃ x ∈ K_dec, ε ≤ |rHat N x ω - ∫ ω', rHat N x ω' ∂P|}
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hh_zero.eventually (gt_mem_nhds zero_lt_one))
  set N₀ : ℕ := max N₁ 1; set D_ε : ℝ := 1 + 4 * (L_K * Lc * Mg + M_K * Lg + 1) / ε
  set C_tot : ℝ := 2 * C_net * D_ε ^ k
  have hP_le : ∀ N ≥ N₀, P (A N) ≤ ENNReal.ofReal
      (C_tot * ((h N)⁻¹ ^ (k * (d + 1)) * Real.exp (-c_ε * (N : ℝ) * (h N) ^ (2 * d)))) := by
    intro N hN
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₁ 1).trans hN)
    have hh_lt1 : h N < 1 := hN₁ N ((le_max_left N₁ 1).trans hN); have hhn : 0 < h N := hh_pos N
    set ρ : ℝ := min 1 (ε / (4 * (C_lip N + 1)))
    have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos hε (by linarith [hClip_nn N]))
    obtain ⟨S, hSK, hScov, hScard⟩ := hcover_net ρ ⟨hρ_pos, min_le_left _ _⟩
    have hA_sub : A N ⊆ ⋃ y ∈ S, {ω | ε / 2 ≤ |rHat N y ω - ∫ ω', rHat N y ω' ∂P|} := by
      intro ω ⟨x, hx, hge⟩; obtain ⟨y, hyS, hdist⟩ := hScov x hx
      refine Set.mem_iUnion₂.mpr ⟨y, hyS, ?_⟩
      have hexp_lip : |∫ ω', rHat N x ω' ∂P - ∫ ω', rHat N y ω' ∂P| ≤ C_lip N * dist x y := by
        rw [← integral_sub (hrHat_int N x hx) (hrHat_int N y (hSK y hyS))]
        simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const (μ := P)
          (C := C_lip N * dist x y) (ae_of_all P fun ω' ↦
            (Real.norm_eq_abs _).trans_le (hrHat_lip N hN_pos x hx y (hSK y hyS) ω'))
      have hZ : |(rHat N x ω - ∫ ω', rHat N x ω' ∂P) - (rHat N y ω - ∫ ω', rHat N y ω' ∂P)| ≤
          2 * C_lip N * dist x y := by
        rw [show (rHat N x ω - ∫ ω', rHat N x ω' ∂P) - (rHat N y ω - ∫ ω', rHat N y ω' ∂P) =
            (rHat N x ω - rHat N y ω) - (∫ ω', rHat N x ω' ∂P - ∫ ω', rHat N y ω' ∂P) by ring]
        linarith [abs_sub (rHat N x ω - rHat N y ω)
          (∫ ω', rHat N x ω' ∂P - ∫ ω', rHat N y ω' ∂P), hrHat_lip N hN_pos x hx y (hSK y hyS) ω]
      have hstep : 2 * C_lip N * dist x y ≤ ε / 2 := (mul_le_mul_of_nonneg_left
        (hdist.trans (min_le_right _ _)) (by linarith [hClip_nn N])).trans (by
          rw [mul_div_assoc', div_le_div_iff₀ (by linarith [hClip_nn N]) (by norm_num)]
          nlinarith [hClip_nn N])
      change ε / 2 ≤ _; linarith [abs_sub_abs_le_abs_sub (rHat N x ω - ∫ ω', rHat N x ω' ∂P)
        (rHat N y ω - ∫ ω', rHat N y ω' ∂P)]
    have hpt : ∀ y ∈ S, P {ω | ε / 2 ≤ |rHat N y ω - ∫ ω', rHat N y ω' ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-c_ε * (N : ℝ) * (h N) ^ (2 * d))) := by
      intro y hyS; have hyK := hSK y hyS
      let ψ : EuclideanSpace ℝ (Fin d) × V → ℝ :=
        fun p ↦ ((h N) ^ d)⁻¹ * (K (dist (cov y) p.1 / h N) * g y p.2)
      have hψ : Measurable ψ := measurable_const.mul ((hK_cont.measurable.comp
        (((continuous_const.dist continuous_id).div_const (h N)).measurable.comp
          measurable_fst)).mul ((hg_meas y hyK).comp measurable_snd))
      let Y : Fin N → Ω → ℝ := fun i ω ↦ ψ (X i ω, D i ω)
      rw [show {ω | ε / 2 ≤ |rHat N y ω - ∫ ω', rHat N y ω' ∂P|} =
          {ω | (N : ℝ) * (ε / 2) ≤ |∑ i : Fin N, (Y i ω - ∫ ω', Y i ω' ∂P)|} by
        ext ω; simp only [Set.mem_ofPred_eq]
        rw [show rHat N y ω - ∫ ω', rHat N y ω' ∂P =
            (N : ℝ)⁻¹ * ∑ i : Fin N, (Y i ω - ∫ ω', Y i ω' ∂P) by
          rw [show rHat N y = fun ω' ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Y i ω' by
              ext ω'; dsimp [rHat, Y, ψ]; rw [← Finset.mul_sum, mul_inv, mul_assoc],
            integral_const_mul, integral_finsetSum Finset.univ (fun (i : Fin N) _ ↦
              integrable_kernelTerm h_meas hK_nonneg hK_bdd hK_cont (hg_meas y hyK) (hg_bdd y hyK)
                hhn i.val), ← mul_sub, ← Finset.sum_sub_distrib],
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹), ← div_eq_inv_mul,
          le_div_iff₀' (Nat.cast_pos.mpr hN_pos)]]
      refine (measure_abs_sum_sub_integral_ge_le
        ((h_indep.precomp (g := Fin.val) Fin.val_injective).comp (fun _ ↦ ψ) (fun _ ↦ hψ))
        (fun i ↦ hψ.comp (h_meas i)) (B := B / (h N) ^ d) (by positivity) (fun i ω ↦ by
          dsimp [Y, ψ]; rw [abs_mul, abs_of_nonneg (by positivity), abs_mul,
            abs_of_nonneg (hK_nonneg _), show B / (h N) ^ d = ((h N) ^ d)⁻¹ * B by ring]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul (hK_bdd _) ((hg_bdd y hyK _).trans
            (le_max_left M_g 0)) (abs_nonneg _) hMK_nn).trans (le_max_left _ 1)) (by positivity))
        (by positivity)).trans_eq ?_
      congr 3; dsimp [c_ε]
      rw [div_pow, show ((h N) ^ d) ^ 2 = (h N) ^ (2 * d) by rw [← pow_mul, mul_comm d 2]]
      field_simp [Nat.cast_ne_zero.mpr hN_pos.ne', pow_ne_zero (2 * d) hhn.ne', hB_pos.ne']; ring
    have hρ_inv_le : ρ⁻¹ ≤ D_ε * (h N)⁻¹ ^ (d + 1) := by
      have h1 : 1 ≤ (h N)⁻¹ := (one_le_inv₀ hhn).mpr hh_lt1.le
      have hClip_le : C_lip N ≤ (L_K * Lc * Mg + M_K * Lg) * (h N)⁻¹ ^ (d + 1) := by
        dsimp [C_lip]; rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1 (Nat.le_succ d)) (by positivity))
      have hmax_le : ρ⁻¹ ≤ 1 + 4 * (C_lip N + 1) / ε := by
        rcases le_total 1 (ε / (4 * (C_lip N + 1))) with hle | hle
        · rw [show ρ = 1 from min_eq_left hle, inv_one]
          linarith [div_nonneg (by linarith [hClip_nn N] : 0 ≤ 4 * (C_lip N + 1)) hε.le]
        · rw [show ρ = ε / (4 * (C_lip N + 1)) from min_eq_right hle, inv_div]; linarith
      have hdiv := div_le_div_of_nonneg_right (by linarith [one_le_pow₀ h1 (n := d + 1)] :
        4 * (C_lip N + 1) ≤ 4 * ((L_K * Lc * Mg + M_K * Lg + 1) * (h N)⁻¹ ^ (d + 1))) hε.le
      have : 1 * (h N)⁻¹ ^ (d + 1) + 4 * ((L_K * Lc * Mg + M_K * Lg + 1) * (h N)⁻¹ ^ (d + 1)) / ε =
          D_ε * (h N)⁻¹ ^ (d + 1) := by dsimp [D_ε]; ring
      linarith [one_le_pow₀ h1 (n := d + 1)]
    have hcard_le : (S.card : ℝ) ≤ C_net * D_ε ^ k * (h N)⁻¹ ^ (k * (d + 1)) :=
      hScard.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ_inv_le k)
        hC_net_nn).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm (d + 1) k, mul_assoc]))
    refine (((measure_mono hA_sub).trans (measure_biUnion_finset_le S _)).trans
      (Finset.sum_le_sum hpt)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_right hcard_le
        (by positivity : 0 ≤ 2 * Real.exp (-c_ε * (N : ℝ) * (h N) ^ (2 * d)))
      dsimp [C_tot]; linarith)
  let fMaj : ℕ → ℝ := fun N ↦ if N < N₀ then 1
    else C_tot * ((h N)⁻¹ ^ (k * (d + 1)) * Real.exp (-c_ε * (N : ℝ) * (h N) ^ (2 * d)))
  have hfMaj_sum : Summable fMaj := by
    have htail := (hh_sum c_ε hc_ε_pos (k * (d + 1))).mul_left C_tot
    rw [← summable_nat_add_iff N₀] at htail ⊢
    exact htail.congr fun N ↦ by dsimp [fMaj]; simp [show ¬ N + N₀ < N₀ by omega]
  have htsum_ne : ∑' N, P (A N) ≠ ∞ := ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by
        dsimp [fMaj]; split_ifs <;> [exact zero_le_one; (have := hh_pos N; positivity)]) hfMaj_sum]
      exact ENNReal.ofReal_ne_top)
    (tsum_le_tsum fun N ↦ by
      dsimp [fMaj]; split_ifs with hlt <;>
        [exact (ENNReal.ofReal_one.symm ▸ prob_le_one); exact hP_le N (not_lt.mp hlt)])
  filter_upwards [ae_eventually_notMem htsum_ne] with ω hω
  filter_upwards [hω] with N hN x hx; by_contra hge; exact hN ⟨x, hx, not_lt.mp hge⟩

include h_meas h_indep h_law hpdf_meas hpdf_nonneg hpdf_bdd hpdf_int hpdf_cont
  hK_nonneg hK_bdd hK_lip hK_one hK_dec hcov_lip hh_pos hh_zero hh_sum

/-- Uniform almost-sure convergence of the unnormalized kernel regression average
`(N * h_N^d)⁻¹ * ∑ i, K(dist (cov x) (X_i ω) / h_N) * g x (D_i ω)` to
`pdf (cov x) * ∫ v, g x v ∂(κ (cov x))` on a compact Euclidean decision set `K_dec`. -/
theorem kernelAvg_uniform_ae_tendsto {g : EuclideanSpace ℝ (Fin k) → V → ℝ} {M_g L_g : ℝ}
    (hg_meas : ∀ x ∈ K_dec, Measurable (g x)) (hg_bdd : ∀ x ∈ K_dec, ∀ v, |g x v| ≤ M_g)
    (hg_lip : ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, ∀ v, |g x₁ v - g x₂ v| ≤ L_g * dist x₁ x₂)
    (hm_cont : ∀ x ∈ K_dec, ContinuousAt (fun u ↦ ∫ v, g x v ∂(κ u)) (cov x)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ x ∈ K_dec,
      |(((N : ℝ) * (h N) ^ d)⁻¹ * ∑ i : Fin N, K (dist (cov x) (X i ω) / h N) * g x (D i ω)) -
        pdf (cov x) * ∫ v, g x v ∂(κ (cov x))| < ε := by
  have hK_cont : Continuous K := continuous_of_lip hK_lip
  let rHat : ℕ → EuclideanSpace ℝ (Fin k) → Ω → ℝ := fun N x ω ↦
    ((N : ℝ) * (h N) ^ d)⁻¹ * ∑ i : Fin N, K (dist (cov x) (X i ω) / h N) * g x (D i ω)
  have hexp_rHat : ∀ N > 0, ∀ x ∈ K_dec, ∫ ω, rHat N x ω ∂P =
      ∫ w : EuclideanSpace ℝ (Fin d),
        K ‖w‖ * (pdf (cov x + h N • w) * ∫ v, g x v ∂(κ (cov x + h N • w))) := fun N hN x hx ↦ by
    rw [show rHat N x = fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ((h N) ^ d)⁻¹ * (K (dist (cov x) (X i ω) / h N) * g x (D i ω)) by
        ext ω; dsimp [rHat]; rw [← Finset.mul_sum, mul_inv, mul_assoc],
      integral_const_mul, integral_finsetSum Finset.univ fun (i : Fin N) _ ↦
        integrable_kernelTerm h_meas hK_nonneg hK_bdd hK_cont (hg_meas x hx) (hg_bdd x hx)
          (hh_pos N) i.val]
    simp_rw [kernelAvg_integral_term_eq h_meas h_law hpdf_meas hpdf_nonneg hpdf_int hK_nonneg
      hK_bdd hK_cont (hg_meas x hx) (hg_bdd x hx) (hh_pos N)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  have hbias := kernelAvg_bias_uniform hpdf_meas hpdf_nonneg hpdf_bdd hpdf_cont hK_nonneg hK_one
    hK_dec hcov_lip hh_pos hh_zero hK_cont hg_meas hg_bdd hg_lip hm_cont
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ kernelAvg_var_uniform_ae h_meas h_indep hK_nonneg
    hK_bdd hK_lip hK_dec hcov_lip hh_pos hh_zero hh_sum hg_meas hg_bdd hg_lip
    (ε := 1 / (2 * ((m : ℝ) + 1))) (by positivity)] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hεm : 1 / ((m : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr
    (by have := (div_lt_iff₀ hε).mp (by linarith : 1 / ε < (m : ℝ) + 1); linarith)
  filter_upwards [eventually_ge_atTop 1, hω m,
    hbias (1 / (2 * ((m : ℝ) + 1))) (by positivity)] with N hN1 hNv hNb x hx
  have h2 : |∫ ω', rHat N x ω' ∂P - pdf (cov x) * ∫ v, g x v ∂(κ (cov x))| <
      1 / (2 * ((m : ℝ) + 1)) := by rw [hexp_rHat N (by omega) x hx]; exact hNb x hx
  have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
    field_simp; ring
  linarith [hNv x hx, abs_sub_le (rHat N x ω) (∫ ω', rHat N x ω' ∂P)
    (pdf (cov x) * ∫ v, g x v ∂(κ (cov x)))]

private lemma kernelAvg_one_uniform_ae_tendsto :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ x ∈ K_dec,
      |((N : ℝ) * (h N) ^ d)⁻¹ * ∑ i : Fin N, K (dist (cov x) (X i ω) / h N) - pdf (cov x)| <
        ε := by
  filter_upwards [kernelAvg_uniform_ae_tendsto (g := fun _ _ ↦ (1 : ℝ)) (M_g := 1) (L_g := 0)
    h_meas h_indep h_law hpdf_meas hpdf_nonneg hpdf_bdd hpdf_int hpdf_cont hK_nonneg hK_bdd hK_lip
    hK_one hK_dec hcov_lip hh_pos hh_zero hh_sum (fun _ _ ↦ measurable_const) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ ↦ by
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; exact continuousAt_const)]
    with ω hω ε hε
  filter_upwards [hω ε hε] with N hN x hx
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using hN x hx

variable {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hpdf_low : ∀ x ∈ K_dec, c₀ ≤ pdf (cov x))
include hc₀_pos hpdf_low

/-- Uniform almost-sure strict positivity of the Nadaraya--Watson denominator on a compact
decision set `K_dec` where the covariate density is bounded below by `c₀ > 0`. -/
theorem nadarayaWatsonDenom_eventually_pos_ae : ∀ᵐ ω ∂P, ∀ᶠ (N : ℕ) in atTop, ∀ x ∈ K_dec,
    0 < nadarayaWatsonDenom K (h N) (fun j : Fin N ↦ X j ω) (cov x) := by
  filter_upwards [kernelAvg_one_uniform_ae_tendsto h_meas h_indep h_law hpdf_meas hpdf_nonneg
    hpdf_bdd hpdf_int hpdf_cont hK_nonneg hK_bdd hK_lip hK_one hK_dec hcov_lip hh_pos hh_zero
    hh_sum] with ω hω
  filter_upwards [eventually_ge_atTop 1, hω (c₀ / 2) (by positivity)] with N hN1 hN x hx
  have hpos_avg : 0 < ((N : ℝ) * (h N) ^ d)⁻¹ * ∑ i : Fin N, K (dist (cov x) (X i ω) / h N) := by
    linarith [(abs_lt.mp (hN x hx)).1, hpdf_low x hx]
  have hfac : 0 < (N : ℝ) * (h N) ^ d := by have := hh_pos N; positivity
  rw [nadarayaWatsonDenom_apply, show ∑ i : Fin N, K (dist (cov x) (X i ω) / h N) =
    ((N : ℝ) * (h N) ^ d) * (((N : ℝ) * (h N) ^ d)⁻¹ * ∑ i : Fin N, K (dist (cov x) (X i ω) / h N))
    by rw [← mul_assoc, mul_inv_cancel₀ hfac.ne', one_mul]]
  exact mul_pos hfac hpos_avg

/-- **Proposition `prop::grad-converge` (general Nadaraya--Watson uniform a.s. consistency)**:
for i.i.d. observations `(X_i, D_i)` with joint law `(volume.withDensity pdf) ⊗ₘ κ`, compact
Euclidean parameter set `K_dec` on which `pdf ∘ cov ≥ c₀ > 0`, bounded Lipschitz nonnegative
radial kernel `K` integrating to `1`, bounded Lipschitz integrand `g`, and summable bandwidth
`h N → 0`, the Nadaraya--Watson estimator converges uniformly over `K_dec` almost surely. -/
theorem nadarayaWatson_uniform_ae_tendsto {g : EuclideanSpace ℝ (Fin k) → V → ℝ} {M_g L_g : ℝ}
    (hg_meas : ∀ x ∈ K_dec, Measurable (g x)) (hg_bdd : ∀ x ∈ K_dec, ∀ v, |g x v| ≤ M_g)
    (hg_lip : ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, ∀ v, |g x₁ v - g x₂ v| ≤ L_g * dist x₁ x₂)
    (hm_cont : ∀ x ∈ K_dec, ContinuousAt (fun u ↦ ∫ v, g x v ∂(κ u)) (cov x)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ x ∈ K_dec,
      |∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω) (cov x) i * g x (D i ω) -
        ∫ v, g x v ∂(κ (cov x))| < ε := by
  set Mg : ℝ := max M_g 0; have hMg_nn : 0 ≤ Mg := le_max_right _ _
  filter_upwards [kernelAvg_uniform_ae_tendsto h_meas h_indep h_law hpdf_meas hpdf_nonneg hpdf_bdd
      hpdf_int hpdf_cont hK_nonneg hK_bdd hK_lip hK_one hK_dec hcov_lip hh_pos hh_zero hh_sum
      hg_meas hg_bdd hg_lip hm_cont,
    kernelAvg_one_uniform_ae_tendsto h_meas h_indep h_law hpdf_meas hpdf_nonneg hpdf_bdd hpdf_int
      hpdf_cont hK_nonneg hK_bdd hK_lip hK_one hK_dec hcov_lip hh_pos hh_zero hh_sum] with
    ω hωn hωd ε hε
  set η : ℝ := min (c₀ / 2) (c₀ * ε / (2 * (1 + Mg)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 1, hωn η hη_pos, hωd η hη_pos] with N hN1 hNn hNd x hx
  have hr := hNn x hx; have hp := hNd x hx
  set pHat : ℝ := ((N : ℝ) * (h N) ^ d)⁻¹ * ∑ i : Fin N, K (dist (cov x) (X i ω) / h N)
  set rHat : ℝ := ((N : ℝ) * (h N) ^ d)⁻¹ *
    ∑ i : Fin N, K (dist (cov x) (X i ω) / h N) * g x (D i ω)
  set mVal : ℝ := ∫ v, g x v ∂(κ (cov x))
  have hm_le : |mVal| ≤ Mg := by
    simpa [mVal, Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const
      (μ := κ (cov x)) (f := g x) (C := Mg) (ae_of_all _ fun v ↦
        (Real.norm_eq_abs _).trans_le ((hg_bdd x hx v).trans (le_max_left _ _)))
  have hp_low : c₀ / 2 < pHat := by
    linarith [hpdf_low x hx, (abs_lt.mp hp).1, min_le_left (c₀ / 2) (c₀ * ε / (2 * (1 + Mg)))]
  have hp_pos : 0 < pHat := lt_trans (by positivity) hp_low
  have hfac : 0 < (N : ℝ) * (h N) ^ d := by have := hh_pos N; positivity
  have hden_ne : nadarayaWatsonDenom K (h N) (fun j : Fin N ↦ X j ω) (cov x) ≠ 0 := by
    rw [nadarayaWatsonDenom_apply, show ∑ i : Fin N, K (dist (cov x) (X i ω) / h N) =
      ((N : ℝ) * (h N) ^ d) * pHat by
      dsimp [pHat]; rw [← mul_assoc, mul_inv_cancel₀ hfac.ne', one_mul]]
    exact (mul_pos hfac hp_pos).ne'
  have hnw_eq : ∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω) (cov x) i *
      g x (D i ω) = rHat / pHat := by
    have h1 := nadarayaWatsonEstimator_of_denom_ne_zero (K := K) (h := h N)
      (x := fun j : Fin N ↦ X j ω) (z := cov x) (fun i ↦ g x (D i ω)) hden_ne
    rw [nadarayaWatsonEstimator_apply, linearSmoother_apply] at h1
    rw [h1, nadarayaWatsonDenom_apply]; dsimp [rHat, pHat]
    rw [mul_div_mul_left _ _ (inv_ne_zero hfac.ne')]
  rw [hnw_eq, show rHat / pHat - mVal =
      ((rHat - pdf (cov x) * mVal) + (pdf (cov x) - pHat) * mVal) / pHat by
      field_simp [hp_pos.ne']; ring, abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
  have h2 : |(pdf (cov x) - pHat) * mVal| ≤ η * Mg := by
    rw [abs_mul, abs_sub_comm]; exact mul_le_mul hp.le hm_le (abs_nonneg _) hη_pos.le
  have hη2 : η * (1 + Mg) ≤ (c₀ / 2) * ε :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [(by positivity : 1 + Mg ≠ 0)])
  nlinarith [abs_add_le (rHat - pdf (cov x) * mVal) ((pdf (cov x) - pHat) * mVal)]

/-- Supremum-norm formulation of `nadarayaWatson_uniform_ae_tendsto` on nonempty compact `K_dec`. -/
theorem nadarayaWatson_sSup_ae_tendsto {g : EuclideanSpace ℝ (Fin k) → V → ℝ} {M_g L_g : ℝ}
    (hK_ne : K_dec.Nonempty) (hg_meas : ∀ x ∈ K_dec, Measurable (g x))
    (hg_bdd : ∀ x ∈ K_dec, ∀ v, |g x v| ≤ M_g)
    (hg_lip : ∀ x₁ ∈ K_dec, ∀ x₂ ∈ K_dec, ∀ v, |g x₁ v - g x₂ v| ≤ L_g * dist x₁ x₂)
    (hm_cont : ∀ x ∈ K_dec, ContinuousAt (fun u ↦ ∫ v, g x v ∂(κ u)) (cov x)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sSup ((fun x ↦
      |∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω) (cov x) i * g x (D i ω) -
        ∫ v, g x v ∂(κ (cov x))|) '' K_dec)) atTop (𝓝 0) := by
  filter_upwards [nadarayaWatson_uniform_ae_tendsto h_meas h_indep h_law hpdf_meas hpdf_nonneg
    hpdf_bdd hpdf_int hpdf_cont hK_nonneg hK_bdd hK_lip hK_one hK_dec hcov_lip hh_pos hh_zero
    hh_sum hc₀_pos hpdf_low hg_meas hg_bdd hg_lip hm_cont] with ω hω
  exact tendsto_sSup_image_zero_of_uniform hK_ne (fun _ _ ↦ abs_nonneg _) hω

end KernelAvgMain

/-! ### 4. Specialization to the Newsvendor Approximate Gradient (`def::appr-grad`) -/

/-- Embeds a selling price `p : ℝ` and a feature vector `z : EuclideanSpace ℝ (Fin m)` into the
joint covariate vector `(p, z) ∈ EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def embedPriceFeature {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (p : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) := (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons p z)

/-- Definitional unfolding of `embedPriceFeature`. -/
lemma embedPriceFeature_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : embedPriceFeature z =
    fun p ↦ (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons p z) := by rfl

@[simp] lemma embedPriceFeature_zero {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (p : ℝ) :
    embedPriceFeature z p 0 = p := by rfl

@[simp] lemma embedPriceFeature_succ {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (p : ℝ) (j : Fin m) :
    embedPriceFeature z p j.succ = z j := by rfl

/-- Exact Euclidean distance between two embedded `(p, z)` covariate vectors at fixed `z`. -/
theorem norm_embedPriceFeature_sub {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (p₁ p₂ : ℝ) :
    ‖embedPriceFeature z p₁ - embedPriceFeature z p₂‖ = |p₁ - p₂| := by
  have hsq : ‖embedPriceFeature z p₁ - embedPriceFeature z p₂‖ ^ 2 = |p₁ - p₂| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (embedPriceFeature z p₁ - embedPriceFeature z p₂), abs_nonneg (p₁ - p₂)]

private lemma norm_embedPriceFeature_proj_le {m k : ℕ} (z : EuclideanSpace ℝ (Fin m)) (j : Fin k)
    (x₁ x₂ : EuclideanSpace ℝ (Fin k)) :
    ‖embedPriceFeature z (x₁ j) - embedPriceFeature z (x₂ j)‖ ≤ 1 * dist x₁ x₂ := by
  rw [one_mul, norm_embedPriceFeature_sub, dist_eq_norm]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) j

private lemma isCompact_priceBox {pMin pMax : ℝ} :
    IsCompact {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc pMin pMax} :=
  (show {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc pMin pMax} =
      (fun p : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ p)) '' Set.Icc pMin pMax by
    ext u; exact ⟨fun hu ↦ ⟨u 0, hu, by ext i; fin_cases i; rfl⟩, fun ⟨_, hp, h⟩ ↦ h ▸ hp⟩) ▸
    isCompact_Icc.image ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id))

private lemma isCompact_pqBox {pMin pMax qMin qMax : ℝ} :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc pMin pMax ∧ x 1 ∈ Set.Icc qMin qMax} :=
  (show {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc pMin pMax ∧ x 1 ∈ Set.Icc qMin qMax} =
      (fun pq : ℝ × ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![pq.1, pq.2]) ''
        (Set.Icc pMin pMax ×ˢ Set.Icc qMin qMax) by
    ext x; exact ⟨fun hx ↦ ⟨(x 0, x 1), hx, by ext i; fin_cases i <;> rfl⟩,
      fun ⟨⟨_, _⟩, hpq, h⟩ ↦ h ▸ hpq⟩) ▸
    (isCompact_Icc.prod isCompact_Icc).image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))

private lemma ae_demand_nonneg_of_compProd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {D : ℕ → Ω → ℝ} {pdf : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) ℝ} [IsMarkovKernel κ]
    (h_meas : ∀ i, Measurable (fun ω ↦ (X i ω, D i ω)))
    (h_law : ∀ i, Measure.map (fun ω ↦ (X i ω, D i ω)) P =
      (volume.withDensity (fun u ↦ ENNReal.ofReal (pdf u))) ⊗ₘ κ)
    (hpdf_int : Integrable pdf volume) (hD_nn : ∀ u, ∀ᵐ v ∂(κ u), 0 ≤ v) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, 0 ≤ D i ω := by
  have hfin := isFiniteMeasure_withDensity_ofReal hpdf_int.2
  have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | ¬ 0 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_snd).compl
  refine ae_all_iff.mpr fun i ↦ ?_; rw [ae_iff]
  change P ((fun ω ↦ (X i ω, D i ω)) ⁻¹' {p | ¬ 0 ≤ p.2}) = 0
  rw [← Measure.map_apply (h_meas i) hset, h_law i, Measure.compProd_apply hset]
  simp_rw [show ∀ u, κ u (Prod.mk u ⁻¹' {p : EuclideanSpace ℝ (Fin d) × ℝ | ¬ 0 ≤ p.2}) = 0 from
    fun u ↦ by simpa [ae_iff] using hD_nn u]; simp

private lemma integral_ite_le_eq_measureReal (μ : Measure ℝ) (q : ℝ) :
    ∫ d, (if d ≤ q then (1 : ℝ) else 0) ∂μ = μ.real (Set.Iic q) := by
  rw [show (fun d : ℝ ↦ if d ≤ q then (1 : ℝ) else 0) = Set.indicator (Set.Iic q) (fun _ ↦ 1) by
      ext d; simp [Set.indicator],
    integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]

private lemma exists_grid_bracket {qMin qMax q : ℝ} (hbox : qMin ≤ qMax)
    (hq : q ∈ Set.Icc qMin qMax) (M : ℕ) :
    let qGrid : Fin (M + 2) → ℝ := fun j ↦ qMin + ((j : ℕ) : ℝ) / ((M : ℝ) + 1) * (qMax - qMin)
    ∃ j₀ j₁ : Fin (M + 2),
      qGrid j₀ ≤ q ∧ q ≤ qGrid j₁ ∧ qGrid j₁ - qGrid j₀ ≤ (qMax - qMin) / ((M : ℝ) + 1) := by
  intro qGrid; by_cases hEq : qMin = qMax
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      by simp only [qGrid, hEq, sub_self, mul_zero, add_zero]; exact hEq ▸ hq.1,
      by simp only [qGrid, hEq, sub_self, mul_zero, add_zero]; exact hq.2, by simp [qGrid, hEq]⟩
  · set step : ℝ := (qMax - qMin) / ((M : ℝ) + 1)
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr (lt_of_le_of_ne hbox hEq)) (by positivity)
    set k₀ : ℕ := min (Nat.floor ((q - qMin) / step)) M
    refine ⟨⟨k₀, by omega⟩, ⟨k₀ + 1, by omega⟩, ?_, ?_, (by dsimp [qGrid]; push_cast; ring :
        qGrid ⟨k₀ + 1, by omega⟩ - qGrid ⟨k₀, by omega⟩ = (qMax - qMin) / ((M : ℝ) + 1)).le⟩
    · have h2 := (le_div_iff₀ hstep_pos).mp ((Nat.cast_le.mpr (min_le_left _ M)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hq.1) hstep_pos.le)))
      dsimp [qGrid]; rw [show (k₀ : ℝ) / ((M : ℝ) + 1) * (qMax - qMin) = (k₀ : ℝ) * step by
        dsimp [step]; ring]; linarith
    · dsimp [qGrid]; by_cases htop : M ≤ Nat.floor ((q - qMin) / step)
      · rw [show k₀ = M from min_eq_right htop, show ((M + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) = 1 by
          push_cast; exact div_self (by positivity), one_mul]; linarith [hq.2]
      · have h2 : q - qMin < ((k₀ : ℝ) + 1) * step := by
          rw [show k₀ = Nat.floor ((q - qMin) / step) from min_eq_left (le_of_not_ge htop)]
          exact (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
        rw [show ((k₀ + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) * (qMax - qMin) = ((k₀ : ℝ) + 1) * step by
          dsimp [step]; push_cast; ring]; linarith

section NewsvendorKernelMain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin (m + 1))} {D : ℕ → Ω → ℝ}
  {pdf : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {κ : Kernel (EuclideanSpace ℝ (Fin (m + 1))) ℝ} [IsMarkovKernel κ]
  {z : EuclideanSpace ℝ (Fin m)} {pMin pMax qMin qMax M_p c₀ : ℝ}
  (h_meas : ∀ i, Measurable (fun ω ↦ (X i ω, D i ω)))
  (h_indep : iIndepFun (fun i ω ↦ (X i ω, D i ω)) P)
  (h_law : ∀ i, Measure.map (fun ω ↦ (X i ω, D i ω)) P =
    (volume.withDensity (fun u ↦ ENNReal.ofReal (pdf u))) ⊗ₘ κ)
  (hpdf_meas : Measurable pdf) (hpdf_nonneg : ∀ u, 0 ≤ pdf u) (hpdf_bdd : ∀ u, pdf u ≤ M_p)
  (hpdf_int : Integrable pdf volume)
  (hpdf_cont : ∀ p ∈ Set.Icc pMin pMax, ContinuousAt pdf (embedPriceFeature z p))
  (hc₀_pos : 0 < c₀) (hpdf_low : ∀ p ∈ Set.Icc pMin pMax, c₀ ≤ pdf (embedPriceFeature z p))

section GeneralKernel

variable {K : ℝ → ℝ} {h : ℕ → ℝ} {M_K L_K : ℝ}
  (hK_nonneg : ∀ t, 0 ≤ K t) (hK_bdd : ∀ t, K t ≤ M_K)
  (hK_lip : ∀ t₁ t₂, |K t₁ - K t₂| ≤ L_K * |t₁ - t₂|)
  (hK_one : ∫ u : EuclideanSpace ℝ (Fin (m + 1)), K ‖u‖ = 1)
  (hh_pos : ∀ N, 0 < h N) (hh_zero : Tendsto h atTop (𝓝 0))
  (hh_sum : ∀ c > 0, ∀ p : ℕ,
    Summable (fun N : ℕ ↦ (h N)⁻¹ ^ p * Real.exp (-c * (N : ℝ) * (h N) ^ (2 * (m + 1)))))

include h_meas h_indep h_law hpdf_meas hpdf_nonneg hpdf_bdd hpdf_int hpdf_cont
  hc₀_pos hpdf_low hK_nonneg hK_bdd hK_lip hK_one hh_pos hh_zero hh_sum

/-- **Newsvendor `p`-component uniform a.s. consistency**: uniform almost-sure convergence of
`∑ i, w_i(p, z) * min (D_i) q` to `∫ d, min d q ∂(κ (embedPriceFeature z p))` over any compact
box `[pMin, pMax] × [qMin, qMax]` with `0 ≤ qMin` and almost surely nonnegative demand. -/
theorem newsvendorPriceComp_uniform_ae_tendsto (hqMin : 0 ≤ qMin) (hD_nn : ∀ u, ∀ᵐ d ∂(κ u), 0 ≤ d)
    (hmin_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun u ↦ ∫ d, min d q ∂(κ u)) (embedPriceFeature z p)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      |∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω)
            (embedPriceFeature z p) i * min (D i ω) q -
        ∫ d, min d q ∂(κ (embedPriceFeature z p))| < ε := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x d ↦ min (max d 0) (x 1)
  have hg_int_eq : ∀ x u, ∫ d, g x d ∂(κ u) = ∫ d, min d (x 1) ∂(κ u) := fun x u ↦
    integral_congr_ae (by filter_upwards [hD_nn u] with d hd; simp [g, max_eq_left hd])
  filter_upwards [nadarayaWatson_uniform_ae_tendsto
      (K_dec := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc pMin pMax ∧ x 1 ∈ Set.Icc qMin qMax})
      (cov := fun x ↦ embedPriceFeature z (x 0)) (g := g) (L_cov := 1) (M_g := max qMax 0)
      (L_g := 1) h_meas h_indep h_law hpdf_meas hpdf_nonneg hpdf_bdd hpdf_int
      (fun x hx ↦ hpdf_cont (x 0) hx.1) hK_nonneg hK_bdd hK_lip hK_one isCompact_pqBox
      (fun x₁ _ x₂ _ ↦ norm_embedPriceFeature_proj_le z 0 x₁ x₂) hh_pos hh_zero hh_sum hc₀_pos
      (fun x hx ↦ hpdf_low (x 0) hx.1)
      (fun _ _ ↦ ((continuous_id.max continuous_const).min continuous_const).measurable)
      (fun x hx d ↦ by
        rw [abs_of_nonneg (le_min (le_max_right d 0) (hqMin.trans hx.2.1))]
        exact (min_le_right _ _).trans (hx.2.2.trans (le_max_left _ _)))
      (fun x₁ _ x₂ _ d ↦ by
        rw [one_mul, dist_eq_norm]
        refine (abs_le.mpr ⟨?_, ?_⟩ : |min (max d 0) (x₁ 1) - min (max d 0) (x₂ 1)| ≤ _).trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 1)
        · rcases min_cases (max d 0) (x₁ 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            linarith [min_le_left (max d 0) (x₂ 1), min_le_right (max d 0) (x₂ 1),
              abs_nonneg (x₁ 1 - x₂ 1), neg_abs_le (x₁ 1 - x₂ 1)]
        · rcases min_cases (max d 0) (x₂ 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
            linarith [min_le_left (max d 0) (x₁ 1), min_le_right (max d 0) (x₁ 1),
              abs_nonneg (x₁ 1 - x₂ 1), le_abs_self (x₁ 1 - x₂ 1)])
      (fun x hx ↦ (funext fun u ↦ hg_int_eq x u).symm ▸ hmin_cont (x 0) hx.1 (x 1) hx.2),
    ae_demand_nonneg_of_compProd h_meas h_law hpdf_int hD_nn] with ω hω hωD ε hε
  filter_upwards [hω ε hε] with N hN p hp q hq
  let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p, q]
  have h1 := hN x ⟨hp, hq⟩
  rw [show ∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω)
        (embedPriceFeature z (x 0)) i * g x (D i ω) =
      ∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω)
        (embedPriceFeature z p) i * min (D i ω) q from
      Finset.sum_congr rfl fun i _ ↦ by simp [g, x, max_eq_left (hωD i)], hg_int_eq] at h1
  simpa [x] using h1

/-- **Glivenko--Cantelli uniform a.s. consistency for the conditional demand CDF**:
under joint continuity of `(u, q) ↦ (κ u).real (Set.Iic q)` along the compact box
`(embedPriceFeature z '' [pMin, pMax]) × [qMin, qMax]`, the Nadaraya--Watson empirical conditional
CDF `∑ i, w_i(p, z) * 𝟙{D_i ≤ q}` converges uniformly in `(p, q)` almost surely. -/
theorem newsvendorCondCDF_uniform_ae_tendsto
    (hcdf_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun uq : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ (κ uq.1).real (Set.Iic uq.2))
        (embedPriceFeature z p, q)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      |∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω) (embedPriceFeature z p) i *
            (if D i ω ≤ q then (1 : ℝ) else 0) -
        (κ (embedPriceFeature z p)).real (Set.Iic q)| < ε := by
  by_cases hbox : qMin ≤ qMax
  · have hfixed_q : ∀ q ∈ Set.Icc qMin qMax,
        ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ p ∈ Set.Icc pMin pMax,
          |∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω)
                (embedPriceFeature z p) i * (if D i ω ≤ q then (1 : ℝ) else 0) -
            (κ (embedPriceFeature z p)).real (Set.Iic q)| < ε := fun q hq ↦ by
      filter_upwards [nadarayaWatson_uniform_ae_tendsto
        (K_dec := {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc pMin pMax})
        (cov := fun u ↦ embedPriceFeature z (u 0))
        (g := fun _ d ↦ if d ≤ q then (1 : ℝ) else 0) (L_cov := 1) (M_g := 1) (L_g := 0)
        h_meas h_indep h_law hpdf_meas hpdf_nonneg hpdf_bdd hpdf_int (fun u hu ↦ hpdf_cont (u 0) hu)
        hK_nonneg hK_bdd hK_lip hK_one isCompact_priceBox
        (fun u₁ _ u₂ _ ↦ norm_embedPriceFeature_proj_le z 0 u₁ u₂) hh_pos hh_zero hh_sum hc₀_pos
        (fun u hu ↦ hpdf_low (u 0) hu)
        (fun _ _ ↦ measurable_const.ite measurableSet_Iic measurable_const)
        (fun _ _ d ↦ by split_ifs <;> norm_num) (fun _ _ _ _ _ ↦ by simp) (fun u hu ↦ by
          rw [show (fun v ↦ ∫ d, (if d ≤ q then (1 : ℝ) else 0) ∂(κ v)) =
              fun v ↦ (κ v).real (Set.Iic q) from
            funext fun v ↦ integral_ite_le_eq_measureReal (κ v) q]
          exact ContinuousAt.comp
            (g := fun uq : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ (κ uq.1).real (Set.Iic uq.2))
            (f := fun v ↦ (v, q)) (hcdf_cont (u 0) hu q hq)
            (continuousAt_id.prodMk continuousAt_const))] with ω hω ε hε
      filter_upwards [hω ε hε] with N hN p hp
      let u : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ p)
      simpa [u, integral_ite_le_eq_measureReal] using hN u hp
    let qGrid : (M : ℕ) → Fin (M + 2) → ℝ :=
      fun M j ↦ qMin + ((j : ℕ) : ℝ) / ((M : ℝ) + 1) * (qMax - qMin)
    have hqGrid_mem : ∀ (M : ℕ) (j : Fin (M + 2)), qGrid M j ∈ Set.Icc qMin qMax := fun M j ↦ by
      have hdiv1 : ((j : ℕ) : ℝ) / ((M : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      dsimp [qGrid]
      constructor <;> nlinarith [show 0 ≤ ((j : ℕ) : ℝ) / ((M : ℝ) + 1) by positivity]
    have hF_unif : UniformContinuousOn
        (fun pq : ℝ × ℝ ↦ (κ (embedPriceFeature z pq.1)).real (Set.Iic pq.2))
        (Set.Icc pMin pMax ×ˢ Set.Icc qMin qMax) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous fun pq hpq ↦
        (ContinuousAt.comp
          (g := fun uq : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ (κ uq.1).real (Set.Iic uq.2))
          (f := fun r : ℝ × ℝ ↦ (embedPriceFeature z r.1, r.2)) (hcdf_cont pq.1 hpq.1 pq.2 hpq.2)
          (((Metric.continuous_iff.mpr fun p η hη ↦ ⟨η, hη, fun p' hp' ↦ by
            rw [dist_eq_norm, norm_embedPriceFeature_sub]; simpa [Real.dist_eq] using hp'⟩
            : Continuous (fun p : ℝ ↦ embedPriceFeature z p)).continuousAt.comp
              continuousAt_fst).prodMk continuousAt_snd)).continuousWithinAt
    filter_upwards [ae_all_iff.mpr fun M ↦ ae_all_iff.mpr fun j ↦
      hfixed_q (qGrid M j) (hqGrid_mem M j)] with ω hω ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_unif (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt ((qMax - qMin) / δ)
    have hstep_lt : (qMax - qMin) / ((M : ℝ) + 1) < δ :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mpr (by
        have := (div_lt_iff₀ hδ_pos).mp (by linarith : (qMax - qMin) / δ < (M : ℝ) + 1); linarith)
    filter_upwards [Filter.eventually_all.mpr fun j : Fin (M + 2) ↦
      hω M j (ε / 2) (by positivity)] with N hN p hp q hq
    obtain ⟨j₀, j₁, hqj₀, hqj₁, hqdiff⟩ := exists_grid_bracket hbox hq M
    set Fhat : ℝ → ℝ := fun q' ↦ ∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j' : Fin N ↦ X j' ω)
      (embedPriceFeature z p) i * (if D i ω ≤ q' then (1 : ℝ) else 0)
    set Ftrue : ℝ → ℝ := fun q' ↦ (κ (embedPriceFeature z p)).real (Set.Iic q')
    have hFhat_mono : ∀ {a b : ℝ}, a ≤ b → Fhat a ≤ Fhat b := fun hab ↦
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (h1.trans hab) h2;
          exact zero_le_one; exact le_rfl]) (nadarayaWatsonWeight_nonneg hK_nonneg _ _ _ _)
    have hF_osc : Ftrue (qGrid M j₁) - Ftrue (qGrid M j₀) < ε / 2 := by
      have hlt := hδ (p, qGrid M j₁) ⟨hp, hqGrid_mem M j₁⟩ (p, qGrid M j₀) ⟨hp, hqGrid_mem M j₀⟩
        (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
              abs_of_nonneg (by linarith)]; exact hqdiff.trans_lt hstep_lt)
      rw [Real.dist_eq] at hlt; exact (abs_lt.mp hlt).2
    have hm3 : Ftrue (qGrid M j₀) ≤ Ftrue q := measureReal_mono (Set.Iic_subset_Iic.mpr hqj₀)
    have hm4 : Ftrue q ≤ Ftrue (qGrid M j₁) := measureReal_mono (Set.Iic_subset_Iic.mpr hqj₁)
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp (hN j₀ p hp)).1, hFhat_mono hqj₀],
      by linarith [(abs_lt.mp (hN j₁ p hp)).2, hFhat_mono hqj₁]⟩
  · exact ae_of_all P fun _ _ _ ↦ Filter.Eventually.of_forall fun _ _ _ q hq ↦
      absurd (hq.1.trans hq.2) hbox

/-- **Newsvendor `q`-component uniform a.s. consistency**: uniform almost-sure convergence of
the discontinuous quantity subgradient estimate
`∑ i, w_i(p, z) * ((p - c) - (p - s) * 𝟙{D_i ≤ q})` to
`∫ d, ((p - c) - (p - s) * 𝟙{d ≤ q}) ∂(κ (embedPriceFeature z p))` on
`[pMin, pMax] × [qMin, qMax]`. -/
theorem newsvendorQtyComp_uniform_ae_tendsto {c s : ℝ}
    (hcdf_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun uq : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ (κ uq.1).real (Set.Iic uq.2))
        (embedPriceFeature z p, q)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      |∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω) (embedPriceFeature z p) i *
            ((p - c) - (p - s) * (if D i ω ≤ q then (1 : ℝ) else 0)) -
        ∫ d, ((p - c) - (p - s) * (if d ≤ q then (1 : ℝ) else 0))
          ∂(κ (embedPriceFeature z p))| < ε := by
  set M_ps : ℝ := max |pMin - s| |pMax - s| + 1; have hM_ps_pos : 0 < M_ps := by positivity
  filter_upwards [newsvendorCondCDF_uniform_ae_tendsto h_meas h_indep h_law hpdf_meas hpdf_nonneg
      hpdf_bdd hpdf_int hpdf_cont hc₀_pos hpdf_low hK_nonneg hK_bdd hK_lip hK_one hh_pos hh_zero
      hh_sum hcdf_cont,
    nadarayaWatsonDenom_eventually_pos_ae
      (K_dec := {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc pMin pMax})
      (cov := fun u ↦ embedPriceFeature z (u 0)) (L_cov := 1) h_meas h_indep h_law hpdf_meas
      hpdf_nonneg hpdf_bdd hpdf_int (fun u hu ↦ hpdf_cont (u 0) hu) hK_nonneg hK_bdd hK_lip hK_one
      isCompact_priceBox (fun u₁ _ u₂ _ ↦ norm_embedPriceFeature_proj_le z 0 u₁ u₂) hh_pos hh_zero
      hh_sum hc₀_pos (fun u hu ↦ hpdf_low (u 0) hu)] with ω hωc hωd ε hε
  filter_upwards [hωc (ε / M_ps) (by positivity), hωd] with N hNc hNd p hp q hq
  let u : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ p)
  set Fhat : ℝ := ∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω)
    (embedPriceFeature z p) i * (if D i ω ≤ q then (1 : ℝ) else 0)
  set Ftrue : ℝ := (κ (embedPriceFeature z p)).real (Set.Iic q)
  have hw_sum : ∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω)
      (embedPriceFeature z p) i = 1 := sum_nadarayaWatsonWeight_eq_one (hNd u hp).ne'
  have hlhs : ∑ i : Fin N, nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω)
        (embedPriceFeature z p) i * ((p - c) - (p - s) * (if D i ω ≤ q then (1 : ℝ) else 0)) =
      (p - c) - (p - s) * Fhat := by
    dsimp [Fhat]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
      Finset.mul_sum, mul_left_comm]
  have hrhs : ∫ d, ((p - c) - (p - s) * (if d ≤ q then (1 : ℝ) else 0))
        ∂(κ (embedPriceFeature z p)) = (p - c) - (p - s) * Ftrue := by
    rw [integral_sub (integrable_const _) ((Integrable.of_bound
        (measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun d ↦ by split_ifs <;> simp)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_ite_le_eq_measureReal]
  rw [hlhs, hrhs, show ((p - c) - (p - s) * Fhat) - ((p - c) - (p - s) * Ftrue) =
      -(p - s) * (Fhat - Ftrue) by ring, abs_mul, abs_neg]
  have hps_le : |p - s| ≤ M_ps := abs_le.mpr
    ⟨by dsimp [M_ps]; linarith [neg_abs_le (pMin - s), hp.1, le_max_left |pMin - s| |pMax - s|],
     by dsimp [M_ps]; linarith [le_abs_self (pMax - s), hp.2, le_max_right |pMin - s| |pMax - s|]⟩
  exact ((mul_le_mul_of_nonneg_right hps_le (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left (hNc p hp q hq) hM_ps_pos)).trans_eq (mul_div_cancel₀ ε hM_ps_pos.ne')

/-- **Proposition `prop::grad-converge` (full newsvendor approximate subgradient consistency)**:
uniform almost-sure convergence in `EuclideanSpace ℝ (Fin 2)` of the Nadaraya--Watson
approximate gradient `approxGrad w (fun i ↦ profitSubgradSelector c s p q (D i ω))` to the
expected profit subgradient `∫ d, profitSubgradSelector c s p q d ∂(κ (embedPriceFeature z p))`
over `[pMin, pMax] × [qMin, qMax]`. -/
theorem newsvendor_approxGrad_uniform_ae_tendsto {c s : ℝ} (hqMin : 0 ≤ qMin)
    (hD_nn : ∀ u, ∀ᵐ d ∂(κ u), 0 ≤ d)
    (hmin_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun u ↦ ∫ d, min d q ∂(κ u)) (embedPriceFeature z p))
    (hcdf_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun uq : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ (κ uq.1).real (Set.Iic uq.2))
        (embedPriceFeature z p, q)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ‖approxGrad (nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω) (embedPriceFeature z p))
          (fun i : Fin N ↦ profitSubgradSelector c s p q (D i ω)) -
        ∫ d, profitSubgradSelector c s p q d ∂(κ (embedPriceFeature z p))‖ < ε := by
  filter_upwards [newsvendorPriceComp_uniform_ae_tendsto h_meas h_indep h_law hpdf_meas hpdf_nonneg
      hpdf_bdd hpdf_int hpdf_cont hc₀_pos hpdf_low hK_nonneg hK_bdd hK_lip hK_one hh_pos hh_zero
      hh_sum hqMin hD_nn hmin_cont,
    newsvendorQtyComp_uniform_ae_tendsto (c := c) (s := s) h_meas h_indep h_law hpdf_meas
      hpdf_nonneg hpdf_bdd hpdf_int hpdf_cont hc₀_pos hpdf_low hK_nonneg hK_bdd hK_lip hK_one
      hh_pos hh_zero hh_sum hcdf_cont] with ω hωp hωq ε hε
  filter_upwards [hωp (ε / 2) (by positivity), hωq (ε / 2) (by positivity)] with N hNp hNq p hp q hq
  have hsel_int : Integrable (fun d ↦ profitSubgradSelector c s p q d)
      (κ (embedPriceFeature z p)) := by
    refine Integrable.of_bound
      (((show (fun d ↦ profitSubgradSelector c s p q d) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
          fun d ↦ ![min d q, (p - c) - (p - s) * (if d ≤ q then (1 : ℝ) else 0)] by
        ext d i; simp only [Function.comp_apply, profitSubgradSelector_def]) ▸
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp (measurable_pi_iff.mpr
          fun i ↦ by fin_cases i
                     · exact (continuous_id.min continuous_const).measurable
                     · exact measurable_const.sub (measurable_const.mul
                         (measurable_const.ite measurableSet_Iic measurable_const)))
        : Measurable _).aestronglyMeasurable) (q + |p - c| + |p - s|) ?_
    filter_upwards [hD_nn (embedPriceFeature z p)] with d hd
    have hq_nn : 0 ≤ q := hqMin.trans hq.1
    have hc0 : |profitSubgradSelector c s p q d 0| ≤ q := by
      rw [profitSubgradSelector_zero, abs_of_nonneg (le_min hd hq_nn)]; exact min_le_right d q
    have hc1 : |profitSubgradSelector c s p q d 1| ≤ |p - c| + |p - s| := by
      rw [profitSubgradSelector_one]; split_ifs
      · rw [mul_one]; exact abs_sub (p - c) (p - s)
      · rw [mul_zero, sub_zero]; linarith [abs_nonneg (p - s)]
    have hsq : ‖profitSubgradSelector c s p q d‖ ^ 2 ≤ (q + |p - c| + |p - s|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hc0 2, pow_le_pow_left₀ (abs_nonneg _) hc1 2,
        hq_nn, abs_nonneg (p - c), abs_nonneg (p - s)]
    nlinarith [norm_nonneg (profitSubgradSelector c s p q d), hq_nn, abs_nonneg (p - c),
      abs_nonneg (p - s)]
  have hproj0 : (∫ d, profitSubgradSelector c s p q d ∂(κ (embedPriceFeature z p))) 0 =
      ∫ d, min d q ∂(κ (embedPriceFeature z p)) := by
    simpa [profitSubgradSelector_zero] using ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hsel_int).symm
  have hproj1 : (∫ d, profitSubgradSelector c s p q d ∂(κ (embedPriceFeature z p))) 1 =
      ∫ d, ((p - c) - (p - s) * (if d ≤ q then (1 : ℝ) else 0)) ∂(κ (embedPriceFeature z p)) := by
    simpa [profitSubgradSelector_one] using ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hsel_int).symm
  set diff : EuclideanSpace ℝ (Fin 2) :=
    approxGrad (nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω) (embedPriceFeature z p))
        (fun i : Fin N ↦ profitSubgradSelector c s p q (D i ω)) -
      ∫ d, profitSubgradSelector c s p q d ∂(κ (embedPriceFeature z p))
  have hd0 : |diff 0| < ε / 2 := by simpa [diff, approxGrad_apply, hproj0] using hNp p hp q hq
  have hd1 : |diff 1| < ε / 2 := by simpa [diff, approxGrad_apply, hproj1] using hNq p hp q hq
  have hsq : ‖diff‖ ^ 2 ≤ (|diff 0| + |diff 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (diff 0), abs_nonneg (diff 1)]
  nlinarith [norm_nonneg diff, abs_nonneg (diff 0), abs_nonneg (diff 1)]

/-- Supremum-norm formulation of `newsvendor_approxGrad_uniform_ae_tendsto` matching
`model.tex:166-168` (`lim_{N → ∞} sup_{p, q} ‖G^N(p, q; z) - E[∂π(p, q, D)]‖ = 0` a.s.). -/
theorem newsvendor_approxGrad_sSup_ae_tendsto {c s : ℝ} (hpBox : pMin ≤ pMax) (hqBox : qMin ≤ qMax)
    (hqMin : 0 ≤ qMin) (hD_nn : ∀ u, ∀ᵐ d ∂(κ u), 0 ≤ d)
    (hmin_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun u ↦ ∫ d, min d q ∂(κ u)) (embedPriceFeature z p))
    (hcdf_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun uq : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ (κ uq.1).real (Set.Iic uq.2))
        (embedPriceFeature z p, q)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sSup ((fun pq : ℝ × ℝ ↦
      ‖approxGrad (nadarayaWatsonWeight K (h N) (fun j : Fin N ↦ X j ω) (embedPriceFeature z pq.1))
          (fun i : Fin N ↦ profitSubgradSelector c s pq.1 pq.2 (D i ω)) -
        ∫ d, profitSubgradSelector c s pq.1 pq.2 d ∂(κ (embedPriceFeature z pq.1))‖) ''
      (Set.Icc pMin pMax ×ˢ Set.Icc qMin qMax))) atTop (𝓝 0) := by
  filter_upwards [newsvendor_approxGrad_uniform_ae_tendsto (c := c) (s := s) h_meas h_indep h_law
    hpdf_meas hpdf_nonneg hpdf_bdd hpdf_int hpdf_cont hc₀_pos hpdf_low hK_nonneg hK_bdd hK_lip
    hK_one hh_pos hh_zero hh_sum hqMin hD_nn hmin_cont hcdf_cont] with ω hω
  exact tendsto_sSup_image_zero_of_uniform (K := Set.Icc pMin pMax ×ˢ Set.Icc qMin qMax)
    ⟨(pMin, qMin), ⟨le_rfl, hpBox⟩, ⟨le_rfl, hqBox⟩⟩ (fun _ _ ↦ norm_nonneg _) fun ε hε ↦ by
      filter_upwards [hω ε hε] with N hN pq hpq; exact hN pq.1 hpq.1 pq.2 hpq.2

end GeneralKernel

include h_meas h_indep h_law hpdf_meas hpdf_nonneg hpdf_bdd hpdf_int hpdf_cont hc₀_pos hpdf_low

/-- Concrete Gaussian-kernel and polynomial-bandwidth instantiation of Proposition
`prop::grad-converge`, stated directly on `gaussianKernel` from `NewsvendorModel.lean` and
`h N = (N + 1) ^ (-α)` with `0 < α < 1 / (2 * (m + 1))`. -/
theorem newsvendor_approxGrad_gaussian_poly_sSup_ae_tendsto {c s α : ℝ} (hpBox : pMin ≤ pMax)
    (hqBox : qMin ≤ qMax) (hqMin : 0 ≤ qMin) (hα_pos : 0 < α)
    (hα_lt : α < 1 / (2 * ((m + 1 : ℕ) : ℝ))) (hD_nn : ∀ u, ∀ᵐ d ∂(κ u), 0 ≤ d)
    (hmin_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun u ↦ ∫ d, min d q ∂(κ u)) (embedPriceFeature z p))
    (hcdf_cont : ∀ p ∈ Set.Icc pMin pMax, ∀ q ∈ Set.Icc qMin qMax,
      ContinuousAt (fun uq : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ (κ uq.1).real (Set.Iic uq.2))
        (embedPriceFeature z p, q)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sSup ((fun pq : ℝ × ℝ ↦
      ‖approxGrad (nadarayaWatsonWeight gaussianKernel (((N : ℝ) + 1) ^ (-α))
            (fun j : Fin N ↦ X j ω) (embedPriceFeature z pq.1))
          (fun i : Fin N ↦ profitSubgradSelector c s pq.1 pq.2 (D i ω)) -
        ∫ d, profitSubgradSelector c s pq.1 pq.2 d ∂(κ (embedPriceFeature z pq.1))‖) ''
      (Set.Icc pMin pMax ×ˢ Set.Icc qMin qMax))) atTop (𝓝 0) := by
  obtain ⟨hh_pos, hh_zero, hh_sum⟩ := polyBandwidth_props (d := m + 1) (Nat.succ_pos m) hα_pos hα_lt
  filter_upwards [newsvendor_approxGrad_sSup_ae_tendsto (K := gaussianKernelD (m + 1))
    (h := fun N ↦ ((N : ℝ) + 1) ^ (-α)) (c := c) (s := s) h_meas h_indep h_law hpdf_meas
    hpdf_nonneg hpdf_bdd hpdf_int hpdf_cont hc₀_pos hpdf_low (gaussianKernelD_nonneg (m + 1))
    (gaussianKernelD_le (m + 1)) (abs_gaussianKernelD_sub_le (m + 1))
    (integral_gaussianKernelD_eq_one (m + 1)) hh_pos hh_zero hh_sum hpBox hqBox hqMin hD_nn
    hmin_cont hcdf_cont] with ω hω
  simpa only [nadarayaWatsonWeight_gaussianKernelD_eq] using hω

end NewsvendorKernelMain

end Papers.arxiv_2304_13924
