module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Deterministic Kernel Analysis for Smoothed Monotone Regression

Deterministic kernel, integrated kernel, asymptotic bias, second-derivative kernel approximation,
density-weighted kernel integral limits, and MSE-optimal bandwidth constant theory for the Smoothed
Least Squares Estimator (SLSE) of Groeneboom and Jongbloed (arXiv:2303.17988v1).

## Main declarations

- `Papers.arxiv_2303_17988.IsSmoothSymmKernel`: smooth ($C^2$), symmetric, nonnegative
  kernels supported on $[-1, 1]$ with unit integral, together with integrability, moment
  positivity, uniform bounds, and Lipschitz properties (`IsSmoothSymmKernel.isDensityKernel`,
  `IsSmoothSymmKernel.isSecondOrderKernel`, `IsSmoothSymmKernel.integral_sq_pos`,
  `IsSmoothSymmKernel.integral_sq_mul_pos`, `IsSmoothSymmKernel.scaledKernel_lipschitz`).
- `Papers.arxiv_2303_17988.triweightKernel`: the triweight kernel
  $K(u) = \frac{35}{32} (1 - u^2)^3 \mathbf{1}_{[-1, 1]}(u)$ with smoothness, exact moments
  ($\int K = 1$, $\int u^2 K(u) = 1/9$, $\int K(u)^2 = 350/429$), and Lipschitz second derivative.
- `Papers.arxiv_2303_17988.integratedKernel`,
  `Papers.arxiv_2303_17988.scaledIntegratedKernel`: integrated kernel
  $\mathbb{I}K_h(y) = \int_{-\infty}^y K_h(u)\,\mathrm{d}u = \mathbb{I}K(y / h)$,
  derivatives of $K_h$, $K_h'$, and $\mathbb{I}K_h$, and the exact indicator convolution identity.
- `Papers.arxiv_2303_17988.tendsto_inv_sq_mul_conv_sub`,
  `Papers.arxiv_2303_17988.tendsto_rpow_two_fifths_mul_conv_sub`,
  `Papers.arxiv_2303_17988.tendsto_inv_sq_mul_conv_sub_seq`: second-order asymptotic
  bias expansions for a fixed regression function $f_0$ and for a sequence $f_n$.
- `Papers.arxiv_2303_17988.integral_deriv_deriv_scaledKernel_mul_eq`,
  `Papers.arxiv_2303_17988.tendsto_second_deriv_kernel_approx`: integration-by-parts
  identity and convergence $h^{-3} \int K''((t - x)/h) f_0(x)\,\mathrm{d}x \to f_0''(t)$.
- `Papers.arxiv_2303_17988.asympBias`,
  `Papers.arxiv_2303_17988.asympVar`,
  `Papers.arxiv_2303_17988.asympMSE`,
  `Papers.arxiv_2303_17988.optBandwidthConst`,
  `Papers.arxiv_2303_17988.asympMSE_optBandwidthConst_le`,
  `Papers.arxiv_2303_17988.optBandwidthConst_example1`: asymptotic bias, variance,
  MSE, strict minimality of the optimal constant, and Example 1 evaluation.
- `Papers.arxiv_2303_17988.tendsto_integral_scaledKernel_mul_density`,
  `Papers.arxiv_2303_17988.tendsto_mul_integral_scaledKernel_sq_mul_density`,
  `Papers.arxiv_2303_17988.tendsto_mul_integral_scaledKernel_sq_div_density`:
  density-weighted kernel integral limits on $[0, 1]$.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:smoot_est}`, eq. `\label{def_K_h}`, triweight kernel:
  `IsSmoothSymmKernel`, `triweightKernel`, `isSmoothSymmKernel_triweightKernel`,
  `integral_triweightKernel`, `integral_sq_mul_triweightKernel`, `integral_triweightKernel_sq`.
- Eq. `\label{SLSE_as_sum}`, `\label{def_IK}`: `integratedKernel`, `scaledIntegratedKernel`,
  `scaledIntegratedKernel_eq_integratedKernel_div`, `integral_scaledKernel_mul_indicator_Ici`.
- Theorem `\label{th:limit_SLSE}`, eq. `\label{asymp_bias_var}`, `\label{eq:biascent}`:
  `tendsto_inv_sq_mul_conv_sub`, `tendsto_rpow_two_fifths_mul_conv_sub`, `asympBias`, `asympVar`,
  `asympMSE`, `optBandwidthConst`, `asympMSE_optBandwidthConst_le`.
- Example `\label{example1}` and Remark 1: `optBandwidthConst_example1`.
- Proof of Theorem `\label{th:bootstrap_SLSE}` (bootstrap bias): `tendsto_inv_sq_mul_conv_sub_seq`.
- Lemma `\label{lemma:bias_term}` (deterministic second-derivative approximation):
  `exists_lipschitzWith_deriv_deriv_triweightKernel`, `integral_deriv_deriv_scaledKernel_mul_eq`,
  `tendsto_second_deriv_kernel_approx`.
- Section `\ref{section:smoot_boot}` & Appendix variance limits:
  `tendsto_integral_scaledKernel_mul_density`,
  `tendsto_mul_integral_scaledKernel_sq_mul_density`,
  `tendsto_mul_integral_scaledKernel_sq_div_density`.

## Formalization Notes

In Remark 1 (Section `\ref{section:smoot_est}` of `arXiv:2303.17988v1`), the asymptotically MSE
optimal bandwidth constant for Example 1 ($f_0(x) = x^2 + x/5$, $g = \mathbf{1}_{[0, 1]}$,
$\sigma_0^2 = 0.01$) with the triweight kernel is stated to be approximately $0.5$; the exact
value from the formula in Theorem 1 is
$\bigl((0.01 \cdot 350/429) / (2 / 9)^2\bigr)^{1/5} = (189 / 1144)^{1/5} \approx 0.6974$, proved
in `optBandwidthConst_example1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace Papers.arxiv_2303_17988

open ProbabilityTheory


/-! ### Smooth compactly supported symmetric kernels -/

/-- A twice continuously differentiable, nonnegative, even kernel $K : \mathbb{R} \to \mathbb{R}$
supported on $[-1, 1]$ with $\int_{\mathbb{R}} K(u)\,\mathrm{d}u = 1$. -/
structure IsSmoothSymmKernel (K : ℝ → ℝ) : Prop where
  /-- Twice continuous differentiability of $K$ on $\mathbb{R}$. -/
  contDiff : ContDiff ℝ 2 K
  /-- Pointwise nonnegativity of $K$. -/
  nonneg : ∀ u, 0 ≤ K u
  /-- Evenness $K(-u) = K(u)$. -/
  symm : ∀ u, K (-u) = K u
  /-- Vanishing outside $[-1, 1]$: $K(u) = 0$ whenever $|u| > 1$. -/
  support_subset : ∀ u, 1 < |u| → K u = 0
  /-- Unit total integral $\int_{\mathbb{R}} K(u)\,\mathrm{d}u = 1$. -/
  integral_eq_one : ∫ u, K u = 1

/-- Equivalence characterization of `IsSmoothSymmKernel`. -/
@[simp, grind =]
theorem isSmoothSymmKernel_iff {K : ℝ → ℝ} :
    IsSmoothSymmKernel K ↔
      ContDiff ℝ 2 K ∧ (∀ u, 0 ≤ K u) ∧ (∀ u, K (-u) = K u) ∧
        (∀ u, 1 < |u| → K u = 0) ∧ ∫ u, K u = 1 where
  mp h := ⟨h.contDiff, h.nonneg, h.symm, h.support_subset, h.integral_eq_one⟩
  mpr h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma integrable_of_continuous_support_Icc {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ u, 1 < |u| → g u = 0) : Integrable g volume := by
  have h_eq : g = (Set.Icc (-1 : ℝ) 1).indicator g := by
    ext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      exact hsupp u (lt_of_not_ge fun hle ↦ hu (abs_le.mp hle))
  rw [h_eq]; exact hg.integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma eq_zero_of_one_le_abs_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ u, 1 < |u| → g u = 0) {u : ℝ} (hu : 1 ≤ |u|) : g u = 0 := by
  rcases eq_or_lt_of_le hu with heq | hlt
  · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
    · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have h0 : Tendsto (fun n : ℕ ↦ g (1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
        refine tendsto_const_nhds.congr fun n ↦ (hsupp _ ?_).symm
        have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [abs_of_pos (by linarith)]; linarith
      exact tendsto_nhds_unique (hg.continuousAt.tendsto.comp htend) h0
    · have htend : Tendsto (fun n : ℕ ↦ (-1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (-1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub hinv
      have h0 : Tendsto (fun n : ℕ ↦ g (-1 - ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
        refine tendsto_const_nhds.congr fun n ↦ (hsupp _ ?_).symm
        have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [abs_of_neg (by linarith)]; linarith
      exact tendsto_nhds_unique (hg.continuousAt.tendsto.comp htend) h0
  · exact hsupp u hlt

private lemma deriv_eq_zero_of_one_lt_abs {g : ℝ → ℝ} (hsupp : ∀ u, 1 < |u| → g u = 0)
    {u : ℝ} (hu : 1 < |u|) : deriv g u = 0 := by
  have hev : g =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with x hx
    exact hsupp x hx
  rw [hev.deriv_eq, deriv_const]

private lemma exists_bound_of_continuous_support_Icc {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ u, 1 < |u| → g u = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, |g u| ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨(0 : ℝ), by norm_num⟩ (continuous_abs.comp hg).continuousOn
  refine ⟨|g x₀|, abs_nonneg _, fun u ↦ ?_⟩
  by_cases hu : |u| ≤ 1
  · exact hx₀ (abs_le.mp hu)
  · rw [hsupp u (lt_of_not_ge hu), abs_zero]; exact abs_nonneg _

private lemma integral_sub_div_mul_eq (G f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    h⁻¹ * ∫ x, G ((t - x) / h) * f x = ∫ u, G u * f (t - h * u) := by
  have h1 : ∫ x, G ((t - x) / h) * f x = ∫ v, G (v / h) * f (t - v) := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun x ↦ G ((t - x) / h) * f x) volume t).symm
  have h2 : (fun v ↦ G (v / h) * f (t - v)) = fun v ↦ (fun u ↦ G u * f (t - h * u)) (v / h) :=
    funext fun v ↦ by dsimp only; rw [mul_div_cancel₀ _ hh.ne']
  rw [h1, h2, Measure.integral_comp_div (fun u ↦ G u * f (t - h * u)) h, abs_of_pos hh,
    smul_eq_mul, inv_mul_cancel_left₀ hh.ne']

/-- Any smooth symmetric kernel is continuous on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.continuous {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) : Continuous K :=
  hK.contDiff.continuous

/-- Any smooth symmetric kernel is differentiable on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.differentiable {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Differentiable ℝ K :=
  (hK.contDiff.of_le (by norm_num)).differentiable one_ne_zero

/-- The first derivative of a smooth symmetric kernel is continuous on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.continuous_deriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Continuous (deriv K) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hK.contDiff).2.2.continuous

/-- The first derivative of a smooth symmetric kernel is differentiable on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.differentiable_deriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Differentiable ℝ (deriv K) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hK.contDiff).2.2.differentiable one_ne_zero

/-- The second derivative of a smooth symmetric kernel is continuous on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.continuous_deriv_deriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Continuous (deriv (deriv K)) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp
    ((contDiff_succ_iff_deriv (n := 1)).mp hK.contDiff).2.2).2.2.continuous

/-- A smooth symmetric kernel vanishes at every $u$ with $|u| \ge 1$ (including $\pm 1$). -/
lemma IsSmoothSymmKernel.eq_zero_of_one_le_abs {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {u : ℝ} (hu : 1 ≤ |u|) : K u = 0 :=
  eq_zero_of_one_le_abs_of_continuous hK.continuous hK.support_subset hu

/-- The first derivative of a smooth symmetric kernel vanishes whenever $|u| \ge 1$. -/
lemma IsSmoothSymmKernel.deriv_eq_zero_of_one_le_abs {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {u : ℝ} (hu : 1 ≤ |u|) : deriv K u = 0 :=
  eq_zero_of_one_le_abs_of_continuous hK.continuous_deriv
    (fun _ hx ↦ deriv_eq_zero_of_one_lt_abs hK.support_subset hx) hu

/-- The second derivative of a smooth symmetric kernel vanishes whenever $|u| \ge 1$. -/
lemma IsSmoothSymmKernel.deriv_deriv_eq_zero_of_one_le_abs {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {u : ℝ} (hu : 1 ≤ |u|) : deriv (deriv K) u = 0 :=
  eq_zero_of_one_le_abs_of_continuous hK.continuous_deriv_deriv
    (fun _ hx ↦ deriv_eq_zero_of_one_lt_abs
      (fun _ hy ↦ deriv_eq_zero_of_one_lt_abs hK.support_subset hy) hx) hu

/-- Every smooth symmetric kernel is Lebesgue integrable on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.integrable {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Integrable K volume :=
  integrable_of_continuous_support_Icc hK.continuous hK.support_subset

/-- Every smooth symmetric kernel is square-integrable on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.integrable_sq {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Integrable (fun u ↦ K u ^ 2) volume :=
  integrable_of_continuous_support_Icc (hK.continuous.pow 2)
    fun u hu ↦ by rw [hK.support_subset u hu, zero_pow two_ne_zero]

/-- For every smooth symmetric kernel, $u \mapsto u^2 K(u)$ is Lebesgue integrable. -/
lemma IsSmoothSymmKernel.integrable_sq_mul {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Integrable (fun u ↦ u ^ 2 * K u) volume :=
  integrable_of_continuous_support_Icc ((continuous_pow 2).mul hK.continuous)
    fun u hu ↦ by rw [hK.support_subset u hu, mul_zero]

/-- For every smooth symmetric kernel, $K'$ is Lebesgue integrable on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.integrable_deriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Integrable (deriv K) volume :=
  integrable_of_continuous_support_Icc hK.continuous_deriv
    fun _ hu ↦ hK.deriv_eq_zero_of_one_le_abs hu.le

/-- For every smooth symmetric kernel, $K''$ is Lebesgue integrable on $\mathbb{R}$. -/
lemma IsSmoothSymmKernel.integrable_deriv_deriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Integrable (deriv (deriv K)) volume :=
  integrable_of_continuous_support_Icc hK.continuous_deriv_deriv
    fun _ hu ↦ hK.deriv_deriv_eq_zero_of_one_le_abs hu.le

/-- Every smooth symmetric kernel is a probability density kernel (`IsDensityKernel`). -/
theorem IsSmoothSymmKernel.isDensityKernel {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    IsDensityKernel K :=
  ⟨hK.integrable, hK.nonneg, hK.integral_eq_one⟩

/-- Every smooth symmetric kernel is a second-order smoothing kernel (`IsSecondOrderKernel`). -/
theorem IsSmoothSymmKernel.isSecondOrderKernel {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    IsSecondOrderKernel K :=
  isSecondOrderKernel_of_even hK.symm hK.integrable hK.integral_eq_one
    (integrable_of_continuous_support_Icc (continuous_id.mul hK.continuous)
      fun u hu ↦ by rw [hK.support_subset u hu, mul_zero])
    hK.integrable_sq_mul

/-- Every smooth symmetric kernel satisfies $\int_{\mathbb{R}} K(u)^2\,\mathrm{d}u > 0$. -/
theorem IsSmoothSymmKernel.integral_sq_pos {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    0 < ∫ u, K u ^ 2 := by
  refine lt_of_le_of_ne (integral_nonneg fun u ↦ sq_nonneg (K u)) fun h0 ↦ ?_
  have hae : (fun u ↦ K u ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u ↦ sq_nonneg (K u)) hK.integrable_sq).mp h0.symm
  have hK0 : K =ᵐ[volume] 0 := hae.mono fun _ hu ↦ sq_eq_zero_iff.mp hu
  have hint0 : ∫ u, K u = 0 := by rw [integral_congr_ae hK0]; simp
  linarith [hK.integral_eq_one]

/-- Every smooth symmetric kernel satisfies $\int_{\mathbb{R}} u^2 K(u)\,\mathrm{d}u > 0$. -/
theorem IsSmoothSymmKernel.integral_sq_mul_pos {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    0 < ∫ u, u ^ 2 * K u :=
  hK.isDensityKernel.integral_sq_mul_pos hK.integrable_sq_mul

/-- Every smooth symmetric kernel is uniformly bounded on $\mathbb{R}$. -/
theorem IsSmoothSymmKernel.exists_bound {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    ∃ M : ℝ, ∀ u, |K u| ≤ M :=
  let ⟨M, _, hM⟩ := exists_bound_of_continuous_support_Icc hK.continuous hK.support_subset
  ⟨M, hM⟩

/-- The first derivative of a smooth symmetric kernel is uniformly bounded on $\mathbb{R}$. -/
theorem IsSmoothSymmKernel.exists_bound_deriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    ∃ M : ℝ, ∀ u, |deriv K u| ≤ M :=
  let ⟨M, _, hM⟩ := exists_bound_of_continuous_support_Icc hK.continuous_deriv
    fun _ hu ↦ hK.deriv_eq_zero_of_one_le_abs hu.le
  ⟨M, hM⟩

/-- The second derivative of a smooth symmetric kernel is uniformly bounded on $\mathbb{R}$. -/
theorem IsSmoothSymmKernel.exists_bound_deriv_deriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    ∃ M : ℝ, ∀ u, |deriv (deriv K) u| ≤ M :=
  let ⟨M, _, hM⟩ := exists_bound_of_continuous_support_Icc hK.continuous_deriv_deriv
    fun _ hu ↦ hK.deriv_deriv_eq_zero_of_one_le_abs hu.le
  ⟨M, hM⟩

/-- Every smooth symmetric kernel is globally Lipschitz on $\mathbb{R}$. -/
theorem IsSmoothSymmKernel.exists_lipschitzWith {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    ∃ L : ℝ≥0, LipschitzWith L K := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_of_continuous_support_Icc hK.continuous_deriv
    fun _ hu ↦ hK.deriv_eq_zero_of_one_le_abs hu.le
  exact ⟨⟨M, hM_nn⟩, lipschitzWith_of_nnNorm_deriv_le hK.differentiable fun x ↦ by
    exact_mod_cast hM x⟩

/-- The first derivative of a smooth symmetric kernel is globally Lipschitz on $\mathbb{R}$. -/
theorem IsSmoothSymmKernel.exists_lipschitzWith_deriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    ∃ L : ℝ≥0, LipschitzWith L (deriv K) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_of_continuous_support_Icc hK.continuous_deriv_deriv
    fun _ hu ↦ hK.deriv_deriv_eq_zero_of_one_le_abs hu.le
  exact ⟨⟨M, hM_nn⟩, lipschitzWith_of_nnNorm_deriv_le hK.differentiable_deriv fun x ↦ by
    exact_mod_cast hM x⟩

/-- For a smooth symmetric kernel $K$ with uniform bound $M$ and Lipschitz constant $L$, and any
bandwidth $h > 0$, the rescaled kernel $K_h$ is bounded by $M / h$ and Lipschitz with constant
$L / h^2$. -/
theorem IsSmoothSymmKernel.scaledKernel_lipschitz {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    ∃ (M : ℝ) (L : ℝ≥0), (∀ h > 0, ∀ u, |scaledKernel K h u| ≤ M / h) ∧
      (∀ h > 0, LipschitzWith (L / (Real.toNNReal (h ^ 2))) (scaledKernel K h)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_support_Icc hK.continuous hK.support_subset
  obtain ⟨L, hL⟩ := hK.exists_lipschitzWith
  refine ⟨M, L, fun h hh u ↦ ?_, fun h hh ↦ ?_⟩
  · rw [scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hh, div_eq_inv_mul M h]
    exact mul_le_mul_of_nonneg_left (hM (u / h)) (inv_nonneg.mpr hh.le)
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Real.dist_eq, scaledKernel_apply, ← mul_sub, abs_mul, abs_inv, abs_of_pos hh]
    have hdist : |K (x / h) - K (y / h)| ≤ (L : ℝ) * |x / h - y / h| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul (x / h) (y / h)
    have hsub : |x / h - y / h| = h⁻¹ * |x - y| := by
      rw [← sub_div, abs_div, abs_of_pos hh, div_eq_inv_mul]
    have hcoe : ((L / Real.toNNReal (h ^ 2) : ℝ≥0) : ℝ) = (L : ℝ) / h ^ 2 := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ (sq_nonneg h)]
    calc h⁻¹ * |K (x / h) - K (y / h)|
        ≤ h⁻¹ * ((L : ℝ) * (h⁻¹ * |x - y|)) :=
          mul_le_mul_of_nonneg_left (hsub ▸ hdist) (inv_nonneg.mpr hh.le)
      _ = ((L / Real.toNNReal (h ^ 2) : ℝ≥0) : ℝ) * |x - y| := by
          rw [hcoe]; field_simp [hh.ne']

/-! ### The triweight kernel -/

/-- The triweight kernel $K(u) = \frac{35}{32} (1 - u^2)^3 \mathbf{1}_{[-1, 1]}(u)$. -/
def triweightKernel (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (35 / 32 : ℝ) * (1 - u ^ 2) ^ 3 else 0

/-- Unfolding lemma for `triweightKernel`. -/
lemma triweightKernel_def :
    triweightKernel = fun u ↦ if |u| ≤ 1 then (35 / 32 : ℝ) * (1 - u ^ 2) ^ 3 else 0 := rfl

/-- Pointwise evaluation of `triweightKernel`. -/
@[simp, grind =] lemma triweightKernel_apply (u : ℝ) :
    triweightKernel u = if |u| ≤ 1 then (35 / 32 : ℝ) * (1 - u ^ 2) ^ 3 else 0 := rfl

private def triweightDeriv (u : ℝ) : ℝ :=
  if |u| ≤ 1 then -(105 / 16 : ℝ) * u * (1 - u ^ 2) ^ 2 else 0

private def triweightDeriv2 (u : ℝ) : ℝ :=
  if |u| ≤ 1 then -(105 / 16 : ℝ) * (1 - u ^ 2) * (1 - 5 * u ^ 2) else 0

private lemma hasDerivAt_piecewise_Icc {f f' p p' : ℝ → ℝ}
    (hf : ∀ u, f u = if |u| ≤ 1 then p u else 0)
    (hf' : ∀ u, f' u = if |u| ≤ 1 then p' u else 0)
    (hp : ∀ u, HasDerivAt p (p' u) u)
    (hp1 : p 1 = 0) (hp_neg1 : p (-1) = 0) (hp'1 : p' 1 = 0) (hp'_neg1 : p' (-1) = 0) :
    ∀ u, HasDerivAt f (f' u) u := by
  intro u
  rcases lt_trichotomy |u| 1 with hlt | heq | hgt
  · have hev : f =ᶠ[𝓝 u] p := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with x hx
      rw [hf x, ite_eq_left_iff]; exact fun hnot ↦ absurd hx.le hnot
    rw [hf' u, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt.le hnot]
    exact (hp u).congr_of_eventuallyEq hev
  · have hcases : u = 1 ∨ u = -1 := eq_or_eq_neg_of_abs_eq heq
    have hfp : f u = 0 := by
      rw [hf u, ite_eq_left_iff.mpr fun hnot ↦ absurd heq.le hnot]
      rcases hcases with rfl | rfl <;> assumption
    have hfp' : f' u = 0 := by
      rw [hf' u, ite_eq_left_iff.mpr fun hnot ↦ absurd heq.le hnot]
      rcases hcases with rfl | rfl <;> assumption
    have hpu : p u = 0 := by rcases hcases with rfl | rfl <;> assumption
    have hp'u : p' u = 0 := by rcases hcases with rfl | rfl <;> assumption
    rw [hfp', hasDerivAt_iff_tendsto_slope_zero]
    have hptend : Tendsto (fun t : ℝ ↦ t⁻¹ • (p (u + t) - p u)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [hp'u] using (hasDerivAt_iff_tendsto_slope_zero.mp (hp u))
    rw [Metric.tendsto_nhds] at hptend ⊢
    intro ε hε
    filter_upwards [hptend ε hε] with t ht
    simp only [Real.dist_eq, sub_zero, smul_eq_mul, hfp, hpu] at ht ⊢
    rw [hf (u + t)]; split_ifs
    · exact ht
    · simpa using hε
  · have hev : f =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
      rw [hf x, ite_eq_right_iff]; exact fun hle ↦ absurd hle (not_le.mpr hx)
    rw [hf' u, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_triweightKernel (u : ℝ) :
    HasDerivAt triweightKernel (triweightDeriv u) u := by
  refine hasDerivAt_piecewise_Icc
    (p := fun x : ℝ ↦ (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3)
    (p' := fun x : ℝ ↦ -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ ?_)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u
  have hd := (((hasDerivAt_pow 2 x).const_sub 1).pow 3).const_mul (35 / 32 : ℝ)
  have heq : (35 / 32 : ℝ) * (↑3 * (1 - x ^ 2) ^ (3 - 1) * -(↑2 * x ^ (2 - 1))) =
      -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2 := by norm_num; ring
  exact heq ▸ hd

private lemma hasDerivAt_triweightDeriv (u : ℝ) :
    HasDerivAt triweightDeriv (triweightDeriv2 u) u := by
  refine hasDerivAt_piecewise_Icc
    (p := fun x : ℝ ↦ -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2)
    (p' := fun x : ℝ ↦ -(105 / 16 : ℝ) * (1 - x ^ 2) * (1 - 5 * x ^ 2))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ ?_)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u
  have hd := (((hasDerivAt_id x).const_mul (-(105 / 16 : ℝ))).mul
    (((hasDerivAt_pow 2 x).const_sub 1).pow 2))
  have heq : (-(105 / 16 : ℝ) * 1) * (1 - x ^ 2) ^ 2 +
      (-(105 / 16 : ℝ) * x) * (↑2 * (1 - x ^ 2) ^ (2 - 1) * -(↑2 * x ^ (2 - 1))) =
      -(105 / 16 : ℝ) * (1 - x ^ 2) * (1 - 5 * x ^ 2) := by norm_num; ring
  exact heq ▸ hd

private lemma continuous_triweightDeriv2 : Continuous triweightDeriv2 := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy |u| 1 with hlt | heq | hgt
  · have hev : triweightDeriv2 =ᶠ[𝓝 u] fun x ↦ -(105 / 16 : ℝ) * (1 - x ^ 2) * (1 - 5 * x ^ 2) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with x hx
      rw [triweightDeriv2, ite_eq_left_iff]; exact fun hnot ↦ absurd hx.le hnot
    exact ContinuousAt.congr (by fun_prop) hev.symm
  · have hcases : u = 1 ∨ u = -1 := eq_or_eq_neg_of_abs_eq heq
    have hval : triweightDeriv2 u = 0 := by
      rw [triweightDeriv2, ite_eq_left_iff.mpr fun hnot ↦ absurd heq.le hnot]
      rcases hcases with rfl | rfl <;> norm_num
    have hp : ContinuousAt (fun x : ℝ ↦ -(105 / 16 : ℝ) * (1 - x ^ 2) * (1 - 5 * x ^ 2)) u := by
      fun_prop
    have hp0 : -(105 / 16 : ℝ) * (1 - u ^ 2) * (1 - 5 * u ^ 2) = 0 := by
      rcases hcases with rfl | rfl <;> norm_num
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hp.tendsto ε hε] with x hx
    simp only [Real.dist_eq, sub_zero, hp0] at hx ⊢
    rw [triweightDeriv2]; split_ifs
    · exact hx
    · simpa using hε
  · have hev : triweightDeriv2 =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
      rw [triweightDeriv2, ite_eq_right_iff]; exact fun hle ↦ absurd hle (not_le.mpr hx)
    exact continuousAt_const.congr hev.symm

private lemma integral_triweight_poly_eq {p : ℝ → ℝ} :
    ∫ u, (if |u| ≤ 1 then p u else 0) = ∫ u in (-1 : ℝ)..1, p u := by
  have h_eq : (fun u : ℝ ↦ if |u| ≤ 1 then p u else 0) = (Set.Icc (-1 : ℝ) 1).indicator p := by
    ext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu, ite_eq_left_iff]; exact fun hnot ↦ absurd (abs_le.mpr hu) hnot
    · rw [Set.indicator_of_notMem hu, ite_eq_right_iff]; exact fun hle ↦ absurd (abs_le.mp hle) hu
  rw [h_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- The triweight kernel integrates to $1$: $\int_{\mathbb{R}} K(u)\,\mathrm{d}u = 1$. -/
theorem integral_triweightKernel : ∫ u, triweightKernel u = 1 := by
  simp only [triweightKernel_apply]
  rw [integral_triweight_poly_eq]
  have hF : ∀ x : ℝ, HasDerivAt
      (fun u : ℝ ↦ (35 / 32 : ℝ) * (u - u ^ 3 + (3 / 5 : ℝ) * u ^ 5 - (1 / 7 : ℝ) * u ^ 7))
      ((35 / 32 : ℝ) * (1 - x ^ 2) ^ 3) x := fun x ↦ by
    have hd := ((((hasDerivAt_id x).sub (hasDerivAt_pow 3 x)).add
      ((hasDerivAt_pow 5 x).const_mul (3 / 5 : ℝ))).sub
      ((hasDerivAt_pow 7 x).const_mul (1 / 7 : ℝ))).const_mul (35 / 32 : ℝ)
    have heq : (35 / 32 : ℝ) * (1 - ↑3 * x ^ (3 - 1) + 3 / 5 * (↑5 * x ^ (5 - 1)) -
        1 / 7 * (↑7 * x ^ (7 - 1))) = (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 := by norm_num; ring
    exact heq ▸ hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

/-- The triweight kernel satisfies `IsSmoothSymmKernel`. -/
theorem isSmoothSymmKernel_triweightKernel : IsSmoothSymmKernel triweightKernel := by
  have hderiv : deriv triweightKernel = triweightDeriv :=
    funext fun u ↦ (hasDerivAt_triweightKernel u).deriv
  have hderiv2 : deriv triweightDeriv = triweightDeriv2 :=
    funext fun u ↦ (hasDerivAt_triweightDeriv u).deriv
  have hC1_deriv : ContDiff ℝ 1 triweightDeriv :=
    (contDiff_succ_iff_deriv (n := 0)).mpr
      ⟨fun u ↦ (hasDerivAt_triweightDeriv u).differentiableAt,
        by simp, by rw [hderiv2]; exact contDiff_zero.mpr continuous_triweightDeriv2⟩
  have hC2 : ContDiff ℝ 2 triweightKernel :=
    (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun u ↦ (hasDerivAt_triweightKernel u).differentiableAt,
        by simp, by rw [hderiv]; exact hC1_deriv⟩
  refine ⟨hC2, fun u ↦ ?_, fun u ↦ ?_, fun u hu ↦ ?_, integral_triweightKernel⟩
  · rw [triweightKernel_apply]; split_ifs with h
    · have h1 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
      positivity
    · exact le_rfl
  · simp [triweightKernel_apply]
  · rw [triweightKernel_apply, ite_eq_right_iff]; exact fun hle ↦ absurd hle (not_le.mpr hu)

/-- The second moment of the triweight kernel is $\int_{\mathbb{R}} u^2 K(u)\,\mathrm{d}u =
1 / 9$. -/
theorem integral_sq_mul_triweightKernel : ∫ u, u ^ 2 * triweightKernel u = 1 / 9 := by
  have h_eq : (fun u : ℝ ↦ u ^ 2 * triweightKernel u) =
      fun u ↦ if |u| ≤ 1 then (35 / 32 : ℝ) * (u ^ 2 * (1 - u ^ 2) ^ 3) else 0 := by
    ext u; rw [triweightKernel_apply]; split_ifs <;> ring
  rw [h_eq, integral_triweight_poly_eq]
  have hF : ∀ x : ℝ, HasDerivAt
      (fun u : ℝ ↦ (35 / 32 : ℝ) * ((1 / 3 : ℝ) * u ^ 3 - (3 / 5 : ℝ) * u ^ 5 +
        (3 / 7 : ℝ) * u ^ 7 - (1 / 9 : ℝ) * u ^ 9))
      ((35 / 32 : ℝ) * (x ^ 2 * (1 - x ^ 2) ^ 3)) x := fun x ↦ by
    have hd := (((((hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ)).sub
      ((hasDerivAt_pow 5 x).const_mul (3 / 5 : ℝ))).add
      ((hasDerivAt_pow 7 x).const_mul (3 / 7 : ℝ))).sub
      ((hasDerivAt_pow 9 x).const_mul (1 / 9 : ℝ))).const_mul (35 / 32 : ℝ)
    have heq : (35 / 32 : ℝ) * (1 / 3 * (↑3 * x ^ (3 - 1)) - 3 / 5 * (↑5 * x ^ (5 - 1)) +
        3 / 7 * (↑7 * x ^ (7 - 1)) - 1 / 9 * (↑9 * x ^ (9 - 1))) =
        (35 / 32 : ℝ) * (x ^ 2 * (1 - x ^ 2) ^ 3) := by norm_num; ring
    exact heq ▸ hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

/-- The squared $L^2$ norm of the triweight kernel is $\int_{\mathbb{R}} K(u)^2\,\mathrm{d}u =
350 / 429$. -/
theorem integral_triweightKernel_sq : ∫ u, triweightKernel u ^ 2 = 350 / 429 := by
  have h_eq : (fun u : ℝ ↦ triweightKernel u ^ 2) =
      fun u ↦ if |u| ≤ 1 then (35 / 32 : ℝ) ^ 2 * (1 - u ^ 2) ^ 6 else 0 := by
    ext u; rw [triweightKernel_apply]; split_ifs <;> ring
  rw [h_eq, integral_triweight_poly_eq, intervalIntegral.integral_const_mul]
  have hF : ∀ x : ℝ, HasDerivAt
      (fun u : ℝ ↦ u - 2 * u ^ 3 + 3 * u ^ 5 - (20 / 7 : ℝ) * u ^ 7 +
        (5 / 3 : ℝ) * u ^ 9 - (6 / 11 : ℝ) * u ^ 11 + (1 / 13 : ℝ) * u ^ 13)
      ((1 - x ^ 2) ^ 6) x := fun x ↦ by
    have hd := ((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
      ((hasDerivAt_pow 5 x).const_mul 3)).sub
      ((hasDerivAt_pow 7 x).const_mul (20 / 7 : ℝ))).add
      ((hasDerivAt_pow 9 x).const_mul (5 / 3 : ℝ))).sub
      ((hasDerivAt_pow 11 x).const_mul (6 / 11 : ℝ))).add
      ((hasDerivAt_pow 13 x).const_mul (1 / 13 : ℝ))
    have heq : 1 - 2 * (↑3 * x ^ (3 - 1)) + 3 * (↑5 * x ^ (5 - 1)) -
        20 / 7 * (↑7 * x ^ (7 - 1)) + 5 / 3 * (↑9 * x ^ (9 - 1)) -
        6 / 11 * (↑11 * x ^ (11 - 1)) + 1 / 13 * (↑13 * x ^ (13 - 1)) =
        (1 - x ^ 2) ^ 6 := by norm_num; ring
    exact heq ▸ hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

private lemma abs_triweightDeriv2_poly_sub_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(-(105 / 16 : ℝ) * (1 - a ^ 2) * (1 - 5 * a ^ 2)) -
      (-(105 / 16 : ℝ) * (1 - b ^ 2) * (1 - 5 * b ^ 2))| ≤ 210 * |a - b| := by
  have hfac : (-(105 / 16 : ℝ) * (1 - a ^ 2) * (1 - 5 * a ^ 2)) -
      (-(105 / 16 : ℝ) * (1 - b ^ 2) * (1 - 5 * b ^ 2)) =
      (a - b) * ((105 / 16 : ℝ) * (a + b) * (6 - 5 * (a ^ 2 + b ^ 2))) := by ring
  rw [hfac, abs_mul, mul_comm |a - b|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hab : |a + b| ≤ 2 := (abs_add_le a b).trans (by linarith)
  have ha2 : 0 ≤ a ^ 2 ∧ a ^ 2 ≤ 1 := ⟨sq_nonneg a, by nlinarith [abs_le.mp ha]⟩
  have hb2 : 0 ≤ b ^ 2 ∧ b ^ 2 ≤ 1 := ⟨sq_nonneg b, by nlinarith [abs_le.mp hb]⟩
  have h2 : |6 - 5 * (a ^ 2 + b ^ 2)| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16)]
  calc (105 / 16 : ℝ) * |a + b| * |6 - 5 * (a ^ 2 + b ^ 2)|
      ≤ (105 / 16 : ℝ) * 2 * 6 := by gcongr
    _ ≤ 210 := by norm_num

/-- The second derivative of the triweight kernel is globally Lipschitz on $\mathbb{R}$. -/
theorem exists_lipschitzWith_deriv_deriv_triweightKernel :
    ∃ L : ℝ≥0, LipschitzWith L (deriv (deriv triweightKernel)) := by
  have hderiv2 : deriv (deriv triweightKernel) = triweightDeriv2 := by
    rw [show deriv triweightKernel = triweightDeriv from
      funext fun u ↦ (hasDerivAt_triweightKernel u).deriv]
    exact funext fun u ↦ (hasDerivAt_triweightDeriv u).deriv
  rw [hderiv2]
  refine ⟨⟨210, by norm_num⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [Real.dist_eq]
  let clamp : ℝ → ℝ := fun z ↦ max (-1) (min 1 z)
  have hclamp_abs : ∀ z, |clamp z| ≤ 1 := fun z ↦ abs_le.mpr ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ z, triweightDeriv2 z =
      -(105 / 16 : ℝ) * (1 - clamp z ^ 2) * (1 - 5 * clamp z ^ 2) := fun z ↦ by
    rw [triweightDeriv2]
    by_cases hz : |z| ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
      simp only [clamp, min_eq_right (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      have hgt : 1 < |z| := lt_of_not_ge hz
      rcases le_or_gt 0 z with h0 | h0
      · have hz1 : 1 ≤ z := by rw [abs_of_nonneg h0] at hgt; linarith
        have hc : clamp z = 1 := by simp only [clamp, min_eq_left hz1]; norm_num
        rw [hc]; norm_num
      · have hz1 : z ≤ -1 := by rw [abs_of_neg h0] at hgt; linarith
        have hc : clamp z = -1 := by
          simp only [clamp, min_eq_right (by linarith : z ≤ 1), max_eq_left hz1]
        rw [hc]; norm_num
  have hclamp_dist : |clamp x - clamp y| ≤ |x - y| := by
    dsimp only [clamp]
    rw [max_comm (-1 : ℝ) (min 1 x), max_comm (-1 : ℝ) (min 1 y)]
    refine (abs_max_sub_max_le_abs (min (1 : ℝ) x) (min 1 y) (-1)).trans ?_
    rcases le_total x 1 with hx1 | h1x <;> rcases le_total y 1 with hy1 | h1y
    · rw [min_eq_right hx1, min_eq_right hy1]
    · rw [min_eq_right hx1, min_eq_left h1y, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left h1x, min_eq_right hy1, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left h1x, min_eq_left h1y, sub_self, abs_zero]; exact abs_nonneg _
  rw [hclamp_eq x, hclamp_eq y]
  exact (abs_triweightDeriv2_poly_sub_le (hclamp_abs x) (hclamp_abs y)).trans
    (mul_le_mul_of_nonneg_left hclamp_dist (by norm_num))

/-! ### Integrated kernel and derivatives of scaled kernels -/

/-- The integrated kernel $\mathbb{I}K(y) = \int_{-\infty}^y K(u)\,\mathrm{d}u$. -/
def integratedKernel (K : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u in Set.Iic y, K u

/-- Unfolding lemma for `integratedKernel`. -/
lemma integratedKernel_def (K : ℝ → ℝ) :
    integratedKernel K = fun y ↦ ∫ u in Set.Iic y, K u := rfl

/-- Pointwise evaluation of `integratedKernel`. -/
@[simp, grind =] lemma integratedKernel_apply (K : ℝ → ℝ) (y : ℝ) :
    integratedKernel K y = ∫ u in Set.Iic y, K u := rfl

/-- The bandwidth-rescaled integrated kernel $\mathbb{I}K_h(y) = \int_{-\infty}^y K_h(u)\,
\mathrm{d}u$. -/
def scaledIntegratedKernel (K : ℝ → ℝ) (h y : ℝ) : ℝ :=
  ∫ u in Set.Iic y, scaledKernel K h u

/-- Unfolding lemma for `scaledIntegratedKernel`. -/
lemma scaledIntegratedKernel_def (K : ℝ → ℝ) (h : ℝ) :
    scaledIntegratedKernel K h = fun y ↦ ∫ u in Set.Iic y, scaledKernel K h u := rfl

/-- Pointwise evaluation of `scaledIntegratedKernel`. -/
@[simp, grind =] lemma scaledIntegratedKernel_apply (K : ℝ → ℝ) (h y : ℝ) :
    scaledIntegratedKernel K h y = ∫ u in Set.Iic y, scaledKernel K h u := rfl

/-- Scaling identity $\mathbb{I}K_h(y) = \mathbb{I}K(y / h)$ for $h > 0$. -/
theorem scaledIntegratedKernel_eq_integratedKernel_div (K : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    scaledIntegratedKernel K h y = integratedKernel K (y / h) := by
  simp only [scaledIntegratedKernel_apply, integratedKernel_apply, scaledKernel_apply]
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have h1 : (Set.Iic y).indicator (fun u ↦ h⁻¹ * K (u / h)) =
      fun u ↦ h⁻¹ * (Set.Iic (y / h)).indicator K (u / h) := by
    ext u
    by_cases hu : u ≤ y
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (div_le_div_of_nonneg_right hu hh.le)]
    · rw [Set.indicator_of_notMem hu,
        Set.indicator_of_notMem fun hle ↦ hu ((div_le_div_iff_of_pos_right hh).mp hle), mul_zero]
  rw [h1, integral_const_mul, Measure.integral_comp_div, abs_of_pos hh, smul_eq_mul,
    inv_mul_cancel_left₀ hh.ne']

/-- For a smooth symmetric kernel, $\mathbb{I}K(y) = 0$ whenever $y \le -1$. -/
theorem integratedKernel_eq_zero_of_le_neg_one {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {y : ℝ} (hy : y ≤ -1) : integratedKernel K y = 0 := by
  rw [integratedKernel_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
  have huy : u ≤ -1 := le_trans (Set.mem_Iic.mp hu) hy
  exact hK.eq_zero_of_one_le_abs (by rw [abs_of_neg (by linarith)]; linarith)

/-- For a smooth symmetric kernel, $\mathbb{I}K(y) = 1$ whenever $1 \le y$. -/
theorem integratedKernel_eq_one_of_one_le {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {y : ℝ} (hy : 1 ≤ y) : integratedKernel K y = 1 := by
  rw [integratedKernel_apply, ← hK.integral_eq_one, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ≤ y
  · exact Set.indicator_of_mem hu K
  · rw [Set.indicator_of_notMem hu]
    exact (hK.support_subset u (by rw [abs_of_pos (by linarith)]; linarith)).symm

/-- For a smooth symmetric kernel, $\mathbb{I}K(y) \ge 0$ for all $y \in \mathbb{R}$. -/
theorem integratedKernel_nonneg {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (y : ℝ) :
    0 ≤ integratedKernel K y :=
  setIntegral_nonneg measurableSet_Iic fun u _ ↦ hK.nonneg u

/-- For a smooth symmetric kernel, $\mathbb{I}K(y) \le 1$ for all $y \in \mathbb{R}$. -/
theorem integratedKernel_le_one {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (y : ℝ) :
    integratedKernel K y ≤ 1 := by
  rw [integratedKernel_apply, ← hK.integral_eq_one]
  exact setIntegral_le_integral hK.integrable (ae_of_all _ hK.nonneg)

/-- For a smooth symmetric kernel, $\mathbb{I}K$ is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_integratedKernel {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) :
    Monotone (integratedKernel K) := fun _ _ hab ↦
  setIntegral_mono_set hK.integrable.integrableOn
    (ae_of_all _ hK.nonneg) (Eventually.of_forall fun _ hu ↦ le_trans hu hab)

/-- For a smooth symmetric kernel and $h > 0$, $\mathbb{I}K_h$ is monotone nondecreasing. -/
theorem monotone_scaledIntegratedKernel {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) : Monotone (scaledIntegratedKernel K h) := fun a b hab ↦ by
  rw [scaledIntegratedKernel_eq_integratedKernel_div K hh a,
    scaledIntegratedKernel_eq_integratedKernel_div K hh b]
  exact monotone_integratedKernel hK (div_le_div_of_nonneg_right hab hh.le)

/-- For a smooth symmetric kernel, $\mathbb{I}K$ has derivative $K(y)$ at every
$y \in \mathbb{R}$. -/
theorem hasDerivAt_integratedKernel {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (y : ℝ) :
    HasDerivAt (integratedKernel K) (K y) y := by
  let a : ℝ := min (-2) (y - 1)
  have ha : a ≤ -1 := le_trans (min_le_left _ _) (by norm_num)
  have hay : a < y := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hev : integratedKernel K =ᶠ[𝓝 y] fun z ↦ ∫ u in a..z, K u := by
    filter_upwards [Ioi_mem_nhds hay] with z hz
    have hzero : ∫ u in Set.Iic a, K u = 0 := integratedKernel_eq_zero_of_le_neg_one hK ha
    rw [integratedKernel_apply, intervalIntegral.integral_of_le (le_of_lt hz),
      ← Set.Iic_union_Ioc_eq_Iic (le_of_lt hz),
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hK.integrable.integrableOn hK.integrable.integrableOn, hzero, zero_add]
  exact (intervalIntegral.integral_hasDerivAt_right (hK.continuous.intervalIntegrable a y)
    (hK.continuous.stronglyMeasurableAtFilter volume (𝓝 y))
    hK.continuous.continuousAt).congr_of_eventuallyEq hev

/-- For a smooth symmetric kernel and $h > 0$, $\mathbb{I}K_h$ has derivative $K_h(y)$ at every
$y \in \mathbb{R}$. -/
theorem hasDerivAt_scaledIntegratedKernel {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (y : ℝ) :
    HasDerivAt (scaledIntegratedKernel K h) (scaledKernel K h y) y := by
  have heq : scaledIntegratedKernel K h = fun z ↦ integratedKernel K (z / h) :=
    funext (scaledIntegratedKernel_eq_integratedKernel_div K hh)
  rw [heq, scaledKernel_apply]
  have hd : HasDerivAt (integratedKernel K ∘ fun z : ℝ ↦ z / h) (K (y / h) * (1 / h)) y :=
    HasDerivAt.comp y (hasDerivAt_integratedKernel hK (y / h)) ((hasDerivAt_id y).div_const h)
  have hval : h⁻¹ * K (y / h) = K (y / h) * (1 / h) := by ring
  exact hval ▸ hd

/-- For a smooth symmetric kernel and $h > 0$, $K_h$ has derivative $h^{-2} K'(y / h)$ at every
$y \in \mathbb{R}$. -/
theorem hasDerivAt_scaledKernel {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (y : ℝ) :
    HasDerivAt (scaledKernel K h) (h⁻¹ ^ 2 * deriv K (y / h)) y := by
  rw [scaledKernel_def]
  have hd : HasDerivAt (fun z : ℝ ↦ h⁻¹ * K (z / h)) (h⁻¹ * (deriv K (y / h) * (1 / h))) y :=
    (HasDerivAt.comp y (hK.differentiable (y / h)).hasDerivAt
      ((hasDerivAt_id y).div_const h)).const_mul h⁻¹
  have hval : h⁻¹ ^ 2 * deriv K (y / h) = h⁻¹ * (deriv K (y / h) * (1 / h)) := by
    field_simp [hh.ne']
  exact hval ▸ hd

/-- For a smooth symmetric kernel and $h > 0$, $K_h'$ has derivative $h^{-3} K''(y / h)$ at every
$y \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_scaledKernel {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (y : ℝ) :
    HasDerivAt (deriv (scaledKernel K h)) (h⁻¹ ^ 3 * deriv (deriv K) (y / h)) y := by
  rw [show deriv (scaledKernel K h) = fun z ↦ h⁻¹ ^ 2 * deriv K (z / h) from
    funext fun z ↦ (hasDerivAt_scaledKernel hK hh z).deriv]
  have hd : HasDerivAt (fun z : ℝ ↦ h⁻¹ ^ 2 * deriv K (z / h))
      (h⁻¹ ^ 2 * (deriv (deriv K) (y / h) * (1 / h))) y :=
    (HasDerivAt.comp y (hK.differentiable_deriv (y / h)).hasDerivAt
      ((hasDerivAt_id y).div_const h)).const_mul (h⁻¹ ^ 2)
  have hval : h⁻¹ ^ 3 * deriv (deriv K) (y / h) =
      h⁻¹ ^ 2 * (deriv (deriv K) (y / h) * (1 / h)) := by field_simp [hh.ne']
  exact hval ▸ hd

/-- Exact indicator convolution identity: for any kernel $K : \mathbb{R} \to \mathbb{R}$,
$h \in \mathbb{R}$, and $a, t \in \mathbb{R}$,
$\int_{\mathbb{R}} K_h(t - x) \mathbf{1}_{[a, \infty)}(x)\,\mathrm{d}x = \mathbb{I}K_h(t - a)$. -/
theorem integral_scaledKernel_mul_indicator_Ici (K : ℝ → ℝ) (h a t : ℝ) :
    ∫ x, scaledKernel K h (t - x) * Set.indicator (Set.Ici a) (fun _ ↦ (1 : ℝ)) x =
      scaledIntegratedKernel K h (t - a) := by
  have h1 : (fun x : ℝ ↦ scaledKernel K h (t - x) *
      Set.indicator (Set.Ici a) (fun _ ↦ (1 : ℝ)) x) =
      Set.indicator (Set.Ici a) (fun x ↦ scaledKernel K h (t - x)) := by
    ext x; by_cases hx : a ≤ x <;> simp [hx]
  rw [h1, scaledIntegratedKernel_apply, ← integral_indicator measurableSet_Iic,
    ← integral_sub_left_eq_self
      (Set.indicator (Set.Ici a) (fun x ↦ scaledKernel K h (t - x))) volume t]
  refine congrArg (integral volume) (funext fun u ↦ ?_)
  have hmem : t - u ∈ Set.Ici a ↔ u ∈ Set.Iic (t - a) := by
    simp only [Set.mem_Ici, Set.mem_Iic]; constructor <;> intro hu <;> linarith
  by_cases hu : u ∈ Set.Iic (t - a)
  · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu, sub_sub_cancel]
  · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]

/-! ### Asymptotic bias expansion -/

private lemma second_order_taylor_bound {f f' f'' : ℝ → ℝ} {t δ L ε : ℝ} (hδ : 0 < δ)
    (hf : ∀ z, |z - t| ≤ δ → HasDerivAt f (f' z) z)
    (hf' : ∀ z, |z - t| ≤ δ → HasDerivAt f' (f'' z) z)
    (hbound : ∀ z, |z - t| ≤ δ → |f'' z - L| ≤ ε)
    {x : ℝ} (hx : |x - t| ≤ δ) :
    |f x - f t - (x - t) * f' t - (1 / 2 : ℝ) * (x - t) ^ 2 * L| ≤
      (1 / 2 : ℝ) * ε * (x - t) ^ 2 := by
  let g : ℝ → ℝ := fun z ↦ f z - f t - (z - t) * f' t - (1 / 2 : ℝ) * (z - t) ^ 2 * L
  let g' : ℝ → ℝ := fun z ↦ f' z - f' t - (z - t) * L
  have hg_deriv : ∀ z, |z - t| ≤ δ → HasDerivAt g (g' z) z := fun z hz ↦ by
    have h1 := ((hf z hz).sub_const (f t)).sub (((hasDerivAt_id z).sub_const t).mul_const (f' t))
    have h2 := ((((hasDerivAt_id z).sub_const t).pow 2).const_mul (1 / 2 : ℝ)).mul_const L
    have hv : f' z - 1 * f' t - 1 / 2 * (↑2 * (z - t) ^ (2 - 1) * 1) * L = g' z := by
      dsimp only [g']; ring_nf
    exact hv ▸ h1.sub h2
  have hg'_deriv : ∀ z, |z - t| ≤ δ → HasDerivAt g' (f'' z - L) z := fun z hz ↦ by
    have h1 := (hf' z hz).sub_const (f' t)
    have h2 : HasDerivAt (fun w : ℝ ↦ (w - t) * L) L z := by
      simpa using ((hasDerivAt_id z).sub_const t).mul_const L
    exact h1.sub h2
  have hgt_zero : g t = 0 := by simp [g]
  have hg't_zero : g' t = 0 := by simp [g']
  have hmem_seg : ∀ {a b z : ℝ}, |a - t| ≤ δ → |b - t| ≤ δ → z ∈ Set.Icc a b → |z - t| ≤ δ :=
    fun ha hb hz ↦ abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, hz.1],
      by linarith [(abs_le.mp hb).2, hz.2]⟩
  have h0_mem : |t - t| ≤ δ := by simp [hδ.le]
  have hg'_bound : ∀ z, |z - t| ≤ δ → |g' z| ≤ ε * |z - t| := fun z hz ↦ by
    rcases lt_trichotomy z t with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g' (fun w ↦ f'' w - L) hlt
        (fun w hw ↦ (hg'_deriv w (hmem_seg hz h0_mem hw)).continuousAt.continuousWithinAt)
        (fun w hw ↦ hg'_deriv w (hmem_seg hz h0_mem (Set.Ioo_subset_Icc_self hw)))
      have hg'z : g' z = (z - t) * (f'' ξ - L) := by
        linarith [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope, hg't_zero]
      rw [hg'z, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hbound ξ (hmem_seg hz h0_mem (Set.Ioo_subset_Icc_self hξ))) (abs_nonneg _)
    · simp [hg't_zero]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g' (fun w ↦ f'' w - L) hgt
        (fun w hw ↦ (hg'_deriv w (hmem_seg h0_mem hz hw)).continuousAt.continuousWithinAt)
        (fun w hw ↦ hg'_deriv w (hmem_seg h0_mem hz (Set.Ioo_subset_Icc_self hw)))
      have hg'z : g' z = (z - t) * (f'' ξ - L) := by
        linarith [(eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope, hg't_zero]
      rw [hg'z, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hbound ξ (hmem_seg h0_mem hz (Set.Ioo_subset_Icc_self hξ))) (abs_nonneg _)
  let q : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ε * (z - t) ^ 2
  have hq_deriv : ∀ z, HasDerivAt q (ε * (z - t)) z := fun z ↦ by
    have hd := (((hasDerivAt_id z).sub_const t).pow 2).const_mul ((1 / 2 : ℝ) * ε)
    have hv : (1 / 2 : ℝ) * ε * (↑2 * (z - t) ^ (2 - 1) * 1) = ε * (z - t) := by
      ring_nf
    exact hv ▸ hd
  have hqt : q t = 0 := by simp [q]
  have hmono_lin : ∀ (s : ℝ) {a b : ℝ} (hab : a ≤ b) (ha : |a - t| ≤ δ) (hb : |b - t| ≤ δ)
      (hnn : ∀ z ∈ Set.Ioo a b, 0 ≤ s * g' z + ε * (z - t)),
      s * g a + q a ≤ s * g b + q b := by
    intro s a b hab ha hb hnn
    have hd : ∀ z ∈ Set.Icc a b, HasDerivAt (fun w ↦ s * g w + q w) (s * g' z + ε * (z - t)) z :=
      fun z hz ↦ ((hg_deriv z (hmem_seg ha hb hz)).const_mul s).add (hq_deriv z)
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    rw [interior_Icc] at hz; rw [(hd z (Set.Ioo_subset_Icc_self hz)).deriv]; exact hnn z hz
  have hanti_lin : ∀ (s : ℝ) {a b : ℝ} (hab : a ≤ b) (ha : |a - t| ≤ δ) (hb : |b - t| ≤ δ)
      (hnp : ∀ z ∈ Set.Ioo a b, s * g' z + ε * (z - t) ≤ 0),
      s * g b + q b ≤ s * g a + q a := by
    intro s a b hab ha hb hnp
    have hd : ∀ z ∈ Set.Icc a b, HasDerivAt (fun w ↦ s * g w + q w) (s * g' z + ε * (z - t)) z :=
      fun z hz ↦ ((hg_deriv z (hmem_seg ha hb hz)).const_mul s).add (hq_deriv z)
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    rw [interior_Icc] at hz; rw [(hd z (Set.Ioo_subset_Icc_self hz)).deriv]; exact hnp z hz
  change |g x| ≤ q x
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have h1 := hanti_lin 1 hlt.le hx h0_mem fun z hz ↦ by
      have hb := hg'_bound z (hmem_seg hx h0_mem (Set.Ioo_subset_Icc_self hz))
      rw [abs_of_neg (sub_neg.mpr hz.2)] at hb; linarith [(abs_le.mp hb).2]
    have h2 := hanti_lin (-1) hlt.le hx h0_mem fun z hz ↦ by
      have hb := hg'_bound z (hmem_seg hx h0_mem (Set.Ioo_subset_Icc_self hz))
      rw [abs_of_neg (sub_neg.mpr hz.2)] at hb; linarith [(abs_le.mp hb).1]
    exact abs_le.mpr ⟨by linarith [hgt_zero, hqt], by linarith [hgt_zero, hqt]⟩
  · simp [hgt_zero, hqt]
  · have h1 := hmono_lin 1 hgt.le h0_mem hx fun z hz ↦ by
      have hb := hg'_bound z (hmem_seg h0_mem hx (Set.Ioo_subset_Icc_self hz))
      rw [abs_of_pos (sub_pos.mpr hz.1)] at hb; linarith [(abs_le.mp hb).1]
    have h2 := hmono_lin (-1) hgt.le h0_mem hx fun z hz ↦ by
      have hb := hg'_bound z (hmem_seg h0_mem hx (Set.Ioo_subset_Icc_self hz))
      rw [abs_of_pos (sub_pos.mpr hz.1)] at hb; linarith [(abs_le.mp hb).2]
    exact abs_le.mpr ⟨by linarith [hgt_zero, hqt], by linarith [hgt_zero, hqt]⟩

/-- Uniform-in-function asymptotic bias expansion for a sequence of locally $C^2$ functions $f_n$
whose second derivatives converge uniformly to $L$ on $[t - h_n, t + h_n]$:
$h_n^{-2} \bigl(\int K_{h_n}(t - x) f_n(x)\,\mathrm{d}x - f_n(t)\bigr) \to
\frac{1}{2} L \int u^2 K(u)\,\mathrm{d}u$. -/
theorem tendsto_inv_sq_mul_conv_sub_seq {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t L : ℝ} {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    {f f' f'' : ℕ → ℝ → ℝ}
    (hf_deriv : ∀ᶠ n in atTop, ∀ z, |z - t| ≤ h n → HasDerivAt (f n) (f' n z) z)
    (hf'_deriv : ∀ᶠ n in atTop, ∀ z, |z - t| ≤ h n → HasDerivAt (f' n) (f'' n z) z)
    (hf''_unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, |u| ≤ 1 → |f'' n (t - h n * u) - L| ≤ ε) :
    Tendsto (fun n ↦ (h n)⁻¹ ^ 2 * ((∫ x, scaledKernel K (h n) (t - x) * f n x) - f n t))
      atTop (𝓝 ((1 / 2 : ℝ) * L * ∫ u, u ^ 2 * K u)) := by
  have h2pos : 0 < ∫ u, u ^ 2 * K u := hK.integral_sq_mul_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / ((∫ u, u ^ 2 * K u) + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  filter_upwards [hh_pos, hf_deriv, hf'_deriv, hf''_unif η hη] with n hn hfd hfd' hbound
  have hconv : ∫ x, scaledKernel K (h n) (t - x) * f n x = ∫ u, K u * f n (t - h n * u) := by
    simp only [scaledKernel_apply, mul_assoc, integral_const_mul]
    exact integral_sub_div_mul_eq K (f n) hn t
  rw [Real.dist_eq, hconv]
  have hbound_z : ∀ z, |z - t| ≤ h n → |f'' n z - L| ≤ η := fun z hz ↦ by
    let u : ℝ := (t - z) / h n
    have hu : |u| ≤ 1 := by
      rw [abs_div, abs_of_pos hn, div_le_one hn, abs_sub_comm]; exact hz
    have hzu : t - h n * u = z := by
      dsimp only [u]; rw [mul_div_cancel₀ _ hn.ne']; ring
    simpa [hzu] using hbound u hu
  let R : ℝ → ℝ := fun u ↦
    f n (t - h n * u) - f n t + h n * u * f' n t - (1 / 2 : ℝ) * (h n) ^ 2 * u ^ 2 * L
  have hR_bound : ∀ u, |u| ≤ 1 → |R u| ≤ (1 / 2 : ℝ) * η * (h n) ^ 2 * u ^ 2 := fun u hu ↦ by
    have hx : |(t - h n * u) - t| ≤ h n := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hn]
      exact mul_le_of_le_one_right hn.le hu
    have htb := second_order_taylor_bound hn hfd hfd' hbound_z hx
    have hR_eq : R u = f n (t - h n * u) - f n t - ((t - h n * u) - t) * f' n t -
        (1 / 2 : ℝ) * ((t - h n * u) - t) ^ 2 * L := by dsimp only [R]; ring
    have hrhs : (1 / 2 : ℝ) * η * ((t - h n * u) - t) ^ 2 =
        (1 / 2 : ℝ) * η * (h n) ^ 2 * u ^ 2 := by ring
    rw [hR_eq, ← hrhs]; exact htb
  have hKR_cont : Continuous (fun u ↦ K u * R u) := by
    have hcont_f : Continuous (fun u ↦ K u * f n (t - h n * u)) := by
      rw [continuous_iff_continuousAt]; intro u
      by_cases hu : |u| ≤ 1
      · have hx : |(t - h n * u) - t| ≤ h n := by
          rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hn]
          exact mul_le_of_le_one_right hn.le hu
        have hcomp : ContinuousAt (f n ∘ fun v : ℝ ↦ t - h n * v) u :=
          ContinuousAt.comp (f := fun v : ℝ ↦ t - h n * v) (hfd _ hx).continuousAt (by fun_prop)
        exact hK.continuous.continuousAt.mul hcomp
      · have hev : (fun v ↦ K v * f n (t - h n * v)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
            (lt_of_not_ge hu)] with v hv
          rw [hK.support_subset v hv, zero_mul]
        exact continuousAt_const.congr hev.symm
    have heq_KR : (fun u ↦ K u * R u) = fun u ↦
        K u * f n (t - h n * u) - K u * f n t + (h n * f' n t) * (u * K u) -
        ((1 / 2 : ℝ) * (h n) ^ 2 * L) * (u ^ 2 * K u) := funext fun u ↦ by dsimp only [R]; ring
    rw [heq_KR]
    exact ((hcont_f.sub (hK.continuous.mul continuous_const)).add
      (continuous_const.mul (continuous_id.mul hK.continuous))).sub
      (continuous_const.mul ((continuous_pow 2).mul hK.continuous))
  have hKR_int : Integrable (fun u ↦ K u * R u) volume :=
    integrable_of_continuous_support_Icc hKR_cont fun u hu ↦ by
      rw [hK.support_subset u hu, zero_mul]
  have hK1_int : Integrable (fun u ↦ u * K u) volume := hK.isSecondOrderKernel.integrable_id_mul
  have hK1_zero : ∫ u, u * K u = 0 := hK.isSecondOrderKernel.integral_id_mul_eq_zero
  have hK2_int : Integrable (fun u ↦ u ^ 2 * K u) volume := hK.integrable_sq_mul
  have hKf_eq : (fun u ↦ K u * f n (t - h n * u)) = fun u ↦
      K u * R u + K u * f n t - (h n * f' n t) * (u * K u) +
      ((1 / 2 : ℝ) * (h n) ^ 2 * L) * (u ^ 2 * K u) := funext fun u ↦ by dsimp only [R]; ring
  have h_id : (∫ u, K u * f n (t - h n * u)) - f n t -
      (1 / 2 : ℝ) * (h n) ^ 2 * L * ∫ u, u ^ 2 * K u = ∫ u, K u * R u := by
    have hsplit : ∫ u, K u * f n (t - h n * u) =
        (∫ u, K u * R u) + (∫ u, K u * f n t) -
        (∫ u, (h n * f' n t) * (u * K u)) +
        (∫ u, ((1 / 2 : ℝ) * (h n) ^ 2 * L) * (u ^ 2 * K u)) := by
      have ha1 : Integrable (fun u ↦ K u * R u + K u * f n t) volume :=
        hKR_int.add (hK.integrable.mul_const _)
      have ha2 : Integrable (fun u ↦ K u * R u + K u * f n t -
          (h n * f' n t) * (u * K u)) volume := ha1.sub (hK1_int.const_mul _)
      rw [hKf_eq, integral_add ha2 (hK2_int.const_mul _),
        integral_sub ha1 (hK1_int.const_mul _), integral_add hKR_int (hK.integrable.mul_const _)]
    rw [hsplit, integral_mul_const, hK.integral_eq_one, one_mul,
      integral_const_mul, hK1_zero, mul_zero, integral_const_mul]
    ring
  have hdiff : (h n)⁻¹ ^ 2 * ((∫ u, K u * f n (t - h n * u)) - f n t) -
      (1 / 2 : ℝ) * L * ∫ u, u ^ 2 * K u = (h n)⁻¹ ^ 2 * ∫ u, K u * R u := by
    rw [← h_id]; field_simp [hn.ne']
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (h n)⁻¹ ^ 2)]
  have hnorm_le : |∫ u, K u * R u| ≤ (1 / 2 : ℝ) * η * (h n) ^ 2 * ∫ u, u ^ 2 * K u := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ u, ‖K u * R u‖ ≤ ((1 / 2 : ℝ) * η * (h n) ^ 2) * (u ^ 2 * K u) := fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg u)]
      by_cases hu : |u| ≤ 1
      · calc K u * |R u| ≤ K u * ((1 / 2 : ℝ) * η * (h n) ^ 2 * u ^ 2) :=
              mul_le_mul_of_nonneg_left (hR_bound u hu) (hK.nonneg u)
          _ = ((1 / 2 : ℝ) * η * (h n) ^ 2) * (u ^ 2 * K u) := by ring
      · rw [hK.support_subset u (lt_of_not_ge hu)]; simp
    exact (integral_mono hKR_int.norm (hK2_int.const_mul _) hpt).trans_eq (integral_const_mul _ _)
  calc (h n)⁻¹ ^ 2 * |∫ u, K u * R u|
      ≤ (h n)⁻¹ ^ 2 * ((1 / 2 : ℝ) * η * (h n) ^ 2 * ∫ u, u ^ 2 * K u) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = (1 / 2 : ℝ) * η * ∫ u, u ^ 2 * K u := by field_simp [hn.ne']
    _ < ε := by
        dsimp only [η]
        rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-- Second-order asymptotic bias expansion: for a smooth symmetric kernel $K$, a function $f_0$
twice differentiable on a neighborhood $U \in \mathcal{N}(t)$ with $f_0''$ continuous at $t$, and
any sequence $h_n > 0$ with $h_n \to 0$,
$h_n^{-2} \bigl(\int K_{h_n}(t - x) f_0(x)\,\mathrm{d}x - f_0(t)\bigr) \to
\frac{1}{2} f_0''(t) \int u^2 K(u)\,\mathrm{d}u$. -/
theorem tendsto_inv_sq_mul_conv_sub {K f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousAt f₀'' t)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ (h n)⁻¹ ^ 2 * ((∫ x, scaledKernel K (h n) (t - x) * f₀ x) - f₀ t))
      atTop (𝓝 ((1 / 2 : ℝ) * f₀'' t * ∫ u, u ^ 2 * K u)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsmall : ∀ᶠ n in atTop, h n < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hh_zero δ hδ, hh_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using hn
  refine tendsto_inv_sq_mul_conv_sub_seq hK hh_pos (f := fun _ ↦ f₀) (f' := fun _ ↦ f₀')
    (f'' := fun _ ↦ f₀'') ?_ ?_ ?_
  · filter_upwards [hsmall] with n hn z hz
    exact hf₀ z (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt hz hn))
  · filter_upwards [hsmall] with n hn z hz
    exact hf₀' z (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt hz hn))
  · intro ε hε
    obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.mp hf₀'' ε hε
    have hsmall_η : ∀ᶠ n in atTop, h n < η := by
      filter_upwards [Metric.tendsto_nhds.mp hh_zero η hη, hh_pos] with n hn hpos
      simpa [Real.dist_eq, abs_of_pos hpos] using hn
    filter_upwards [hsmall_η, hh_pos] with n hn hpos u hu
    have hdist : dist (t - h n * u) t < η := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hpos]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hpos.le hu) hn
    exact le_of_lt (by simpa [Real.dist_eq] using hη_bound hdist)

/-- $n^{2/5}$-scaled asymptotic bias expansion for $h_n \sim c n^{-1/5}$ ($c > 0$):
$n^{2/5} \bigl(\int K_{h_n}(t - x) f_0(x)\,\mathrm{d}x - f_0(t)\bigr) \to
\frac{1}{2} c^2 f_0''(t) \int u^2 K(u)\,\mathrm{d}u$. -/
theorem tendsto_rpow_two_fifths_mul_conv_sub {K f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t c : ℝ} (hc : 0 < c) {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousAt f₀'' t)
    {h : ℕ → ℝ}
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 5 : ℝ) *
        ((∫ x, scaledKernel K (h n) (t - x) * f₀ x) - f₀ t))
      atTop (𝓝 ((1 / 2 : ℝ) * c ^ 2 * f₀'' t * ∫ u, u ^ 2 * K u)) := by
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ ↦ (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) *
        (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 (1 * (c * 0))) :=
      hh_asymp.mul (tendsto_const_nhds.mul hrpow_zero)
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hden : c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact div_mul_cancel₀ _ hden
  have hprod := (tendsto_const_nhds (x := c ^ 2).mul (hh_asymp.pow 2)).mul
    (tendsto_inv_sq_mul_conv_sub hK hU hf₀ hf₀' hf₀'' hh_pos hh_zero)
  have hlim : c ^ 2 * 1 ^ 2 * ((1 / 2 : ℝ) * f₀'' t * ∫ u, u ^ 2 * K u) =
      (1 / 2 : ℝ) * c ^ 2 * f₀'' t * ∫ u, u ^ 2 * K u := by ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [hh_pos, eventually_gt_atTop 0] with n hn hn0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hrpow_sq : ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 = ((n : ℝ) ^ (2 / 5 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]; norm_num
  have hfac : c ^ 2 * (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) ^ 2 * (h n)⁻¹ ^ 2 =
      (n : ℝ) ^ (2 / 5 : ℝ) := by
    rw [div_pow, mul_pow, hrpow_sq]
    have hnr : (n : ℝ) ^ (2 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hc.ne', hn.ne', hnr]
  calc c ^ 2 * (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) ^ 2 *
        ((h n)⁻¹ ^ 2 * ((∫ x, scaledKernel K (h n) (t - x) * f₀ x) - f₀ t))
      = (c ^ 2 * (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) ^ 2 * (h n)⁻¹ ^ 2) *
        ((∫ x, scaledKernel K (h n) (t - x) * f₀ x) - f₀ t) := by ring
    _ = (n : ℝ) ^ (2 / 5 : ℝ) * ((∫ x, scaledKernel K (h n) (t - x) * f₀ x) - f₀ t) := by
        rw [hfac]

/-! ### Second-derivative kernel approximation -/

/-- Exact integration-by-parts representation of the second-derivative kernel integral:
for $K$ smooth symmetric, $h > 0$, and $f_0$ twice differentiable on $[t - h, t + h]$ with
continuous second derivative $f_0''$ on $[t - h, t + h]$,
$h^{-3} \int_{\mathbb{R}} K''((t - x) / h) f_0(x)\,\mathrm{d}x =
\int_{\mathbb{R}} K(u) f_0''(t - h u)\,\mathrm{d}u$. -/
theorem integral_deriv_deriv_scaledKernel_mul_eq {K f₀ f₀' f₀'' : ℝ → ℝ}
    (hK : IsSmoothSymmKernel K) {t h : ℝ} (hh : 0 < h)
    (hf₀ : ∀ x ∈ Set.Icc (t - h) (t + h), HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ Set.Icc (t - h) (t + h), HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousOn f₀'' (Set.Icc (t - h) (t + h))) :
    h⁻¹ ^ 3 * ∫ x, deriv (deriv K) ((t - x) / h) * f₀ x = ∫ u, K u * f₀'' (t - h * u) := by
  have hpow : h⁻¹ ^ 3 * ∫ x, deriv (deriv K) ((t - x) / h) * f₀ x =
      h⁻¹ ^ 2 * ∫ u, deriv (deriv K) u * f₀ (t - h * u) := by
    rw [← integral_sub_div_mul_eq (deriv (deriv K)) f₀ hh t]; ring
  rw [hpow]
  have hmem : ∀ u ∈ Set.Icc (-1 : ℝ) 1, t - h * u ∈ Set.Icc (t - h) (t + h) := fun u hu ↦
    ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  have hsupp_eq : ∀ (G g : ℝ → ℝ), (∀ u, 1 < |u| → G u = 0) →
      ∫ u, G u * g u = ∫ u in (-1 : ℝ)..1, G u * g u := fun G g hG ↦ by
    have heq : (fun u ↦ G u * g u) = (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ G u * g u) := by
      ext u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, hG u (lt_of_not_ge fun hle ↦ hu (abs_le.mp hle)), zero_mul]
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    exact (Set.indicator_of_mem hu (fun u ↦ G u * g u)).symm
  rw [hsupp_eq (deriv (deriv K)) (fun u ↦ f₀ (t - h * u))
        (fun _ hu ↦ hK.deriv_deriv_eq_zero_of_one_le_abs hu.le),
      hsupp_eq K (fun u ↦ f₀'' (t - h * u)) hK.support_subset]
  have hf_comp : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun w ↦ f₀ (t - h * w)) (-h * f₀' (t - h * u)) u := fun u hu ↦ by
    have hd : HasDerivAt (fun w : ℝ ↦ t - h * w) (0 - h * 1) u :=
      (hasDerivAt_const u t).sub ((hasDerivAt_id u).const_mul h)
    have hcomp : HasDerivAt (f₀ ∘ fun w : ℝ ↦ t - h * w) (f₀' (t - h * u) * (0 - h * 1)) u :=
      (hf₀ (t - h * u) (hmem u hu)).comp u hd
    have hval : -h * f₀' (t - h * u) = f₀' (t - h * u) * (0 - h * 1) := by ring
    exact hval ▸ hcomp
  have hf'_comp : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun w ↦ f₀' (t - h * w)) (-h * f₀'' (t - h * u)) u := fun u hu ↦ by
    have hd : HasDerivAt (fun w : ℝ ↦ t - h * w) (0 - h * 1) u :=
      (hasDerivAt_const u t).sub ((hasDerivAt_id u).const_mul h)
    have hcomp : HasDerivAt (f₀' ∘ fun w : ℝ ↦ t - h * w) (f₀'' (t - h * u) * (0 - h * 1)) u :=
      (hf₀' (t - h * u) (hmem u hu)).comp u hd
    have hval : -h * f₀'' (t - h * u) = f₀'' (t - h * u) * (0 - h * 1) := by ring
    exact hval ▸ hcomp
  have hcont_f : ContinuousOn (fun w ↦ f₀ (t - h * w)) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact fun u hu ↦ (hf_comp u hu).continuousAt.continuousWithinAt
  have hcont_f' : ContinuousOn (fun w ↦ f₀' (t - h * w)) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact fun u hu ↦ (hf'_comp u hu).continuousAt.continuousWithinAt
  have hcont_f'' : ContinuousOn (fun w ↦ f₀'' (t - h * w)) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hf₀''.comp (by fun_prop : Continuous (fun w : ℝ ↦ t - h * w)).continuousOn hmem
  have hibp1 : ∫ u in (-1 : ℝ)..1, deriv (deriv K) u * f₀ (t - h * u) =
      h * ∫ u in (-1 : ℝ)..1, deriv K u * f₀' (t - h * u) := by
    rw [show (fun u ↦ deriv (deriv K) u * f₀ (t - h * u)) =
      fun u ↦ f₀ (t - h * u) * deriv (deriv K) u from funext fun u ↦ mul_comm _ _]
    have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun w ↦ f₀ (t - h * w)) (v := deriv K)
      (u' := fun w ↦ -h * f₀' (t - h * w)) (v' := deriv (deriv K))
      hcont_f hK.continuous_deriv.continuousOn
      (fun u hu ↦ hf_comp u (by
        rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hu
        exact Set.Ioo_subset_Icc_self hu))
      (fun u _ ↦ (hK.differentiable_deriv u).hasDerivAt)
      ((continuousOn_const.mul hcont_f').intervalIntegrable)
      (hK.continuous_deriv_deriv.intervalIntegrable _ _)
    rw [hstep, hK.deriv_eq_zero_of_one_le_abs (by norm_num),
      hK.deriv_eq_zero_of_one_le_abs (by norm_num),
      show (fun x ↦ -h * f₀' (t - h * x) * deriv K x) =
        fun x ↦ (-h) * (deriv K x * f₀' (t - h * x)) from funext fun x ↦ by ring,
      intervalIntegral.integral_const_mul]
    ring
  have hibp2 : ∫ u in (-1 : ℝ)..1, deriv K u * f₀' (t - h * u) =
      h * ∫ u in (-1 : ℝ)..1, K u * f₀'' (t - h * u) := by
    rw [show (fun u ↦ deriv K u * f₀' (t - h * u)) =
      fun u ↦ f₀' (t - h * u) * deriv K u from funext fun u ↦ mul_comm _ _]
    have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun w ↦ f₀' (t - h * w)) (v := K)
      (u' := fun w ↦ -h * f₀'' (t - h * w)) (v' := deriv K)
      hcont_f' hK.continuous.continuousOn
      (fun u hu ↦ hf'_comp u (by
        rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hu
        exact Set.Ioo_subset_Icc_self hu))
      (fun u _ ↦ (hK.differentiable u).hasDerivAt)
      ((continuousOn_const.mul hcont_f'').intervalIntegrable)
      (hK.continuous_deriv.intervalIntegrable _ _)
    rw [hstep, hK.eq_zero_of_one_le_abs (by norm_num),
      hK.eq_zero_of_one_le_abs (by norm_num),
      show (fun x ↦ -h * f₀'' (t - h * x) * K x) =
        fun x ↦ (-h) * (K x * f₀'' (t - h * x)) from funext fun x ↦ by ring,
      intervalIntegral.integral_const_mul]
    ring
  rw [hibp1, hibp2]; field_simp [hh.ne']

private lemma tendsto_integral_compact_kernel_mul_cont {W g : ℝ → ℝ}
    (hW_cont : Continuous W) (hW_nonneg : ∀ u, 0 ≤ W u) (hW_supp : ∀ u, 1 < |u| → W u = 0)
    {t : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t) (hg : ContinuousOn g U)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ u, W u * g (t - h n * u)) atTop (𝓝 (g t * ∫ u, W u)) := by
  have hW_int : Integrable W volume := integrable_of_continuous_support_Icc hW_cont hW_supp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hcont_t : ContinuousAt g t := hg.continuousAt hU
  rw [Metric.tendsto_nhds]
  intro ε hε
  let I : ℝ := ∫ u, W u
  have hI_nn : 0 ≤ I := integral_nonneg hW_nonneg
  let η : ℝ := ε / (I + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨r, hr, hr_bound⟩ := Metric.continuousAt_iff.mp hcont_t η hη
  have hsmall_r : ∀ᶠ n in atTop, h n < min δ r := by
    filter_upwards [Metric.tendsto_nhds.mp hh_zero (min δ r) (lt_min hδ hr), hh_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using hn
  filter_upwards [hh_pos, hsmall_r] with n hn hlt
  have hmem : ∀ u ∈ Set.Icc (-1 : ℝ) 1, t - h n * u ∈ U := fun u hu ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hn]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hn.le (abs_le.mpr hu))
        (lt_of_lt_of_le hlt (min_le_left _ _)))
  have hdiff_int : Integrable (fun u ↦ W u * (g (t - h n * u) - g t)) volume := by
    have hcont_on : ContinuousOn (fun u ↦ W u * (g (t - h n * u) - g t)) (Set.Icc (-1 : ℝ) 1) :=
      hW_cont.continuousOn.mul
        ((hg.comp (by fun_prop : Continuous (fun u : ℝ ↦ t - h n * u)).continuousOn hmem).sub
          continuousOn_const)
    have h_ind : (fun u ↦ W u * (g (t - h n * u) - g t)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ W u * (g (t - h n * u) - g t)) := by
      ext u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu,
          hW_supp u (lt_of_not_ge fun hle ↦ hu (abs_le.mp hle)), zero_mul]
    rw [h_ind]; exact hcont_on.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hgt_int : Integrable (fun u ↦ W u * g t) volume := hW_int.mul_const _
  have hprod_int : Integrable (fun u ↦ W u * g (t - h n * u)) volume := by
    have heq : (fun u ↦ W u * g (t - h n * u)) =
        fun u ↦ W u * (g (t - h n * u) - g t) + W u * g t := funext fun u ↦ by ring
    exact heq ▸ hdiff_int.add hgt_int
  have hsub_id : (∫ u, W u * g (t - h n * u)) - g t * I =
      ∫ u, W u * (g (t - h n * u) - g t) := by
    have heq : (fun u ↦ W u * (g (t - h n * u) - g t)) =
        fun u ↦ W u * g (t - h n * u) - W u * g t := funext fun u ↦ by ring
    rw [heq, integral_sub hprod_int hgt_int, integral_mul_const]; ring
  rw [Real.dist_eq, hsub_id, ← Real.norm_eq_abs]
  have hpt : ∀ u, ‖W u * (g (t - h n * u) - g t)‖ ≤ η * W u := fun u ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nonneg u)]
    by_cases hu : |u| ≤ 1
    · have hdist : dist (t - h n * u) t < r := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hn]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hn.le hu)
          (lt_of_lt_of_le hlt (min_le_right _ _))
      have hb : |g (t - h n * u) - g t| ≤ η :=
        le_of_lt (by simpa [Real.dist_eq] using hr_bound hdist)
      rw [mul_comm η]; exact mul_le_mul_of_nonneg_left hb (hW_nonneg u)
    · rw [hW_supp u (lt_of_not_ge hu), zero_mul, mul_zero]
  have hle : ‖∫ u, W u * (g (t - h n * u) - g t)‖ ≤ η * I :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hdiff_int.norm (hW_int.const_mul η) hpt).trans_eq (integral_const_mul _ _))
  calc ‖∫ u, W u * (g (t - h n * u) - g t)‖ ≤ η * I := hle
    _ < ε := by
        dsimp only [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < I + 1)]
        nlinarith

/-- Convergence of the second-derivative kernel approximation:
if $f_0$ is twice continuously differentiable on a neighborhood $U \in \mathcal{N}(t)$ and
$h_n > 0$ satisfies $h_n \to 0$, then
$h_n^{-3} \int_{\mathbb{R}} K''((t - x)/h_n) f_0(x)\,\mathrm{d}x \to f_0''(t)$. -/
theorem tendsto_second_deriv_kernel_approx {K f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousOn f₀'' U)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ (h n)⁻¹ ^ 3 * ∫ x, deriv (deriv K) ((t - x) / h n) * f₀ x)
      atTop (𝓝 (f₀'' t)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsmall : ∀ᶠ n in atTop, h n < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hh_zero δ hδ, hh_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using hn
  have hev_eq : ∀ᶠ n in atTop,
      (h n)⁻¹ ^ 3 * ∫ x, deriv (deriv K) ((t - x) / h n) * f₀ x =
        ∫ u, K u * f₀'' (t - h n * u) := by
    filter_upwards [hh_pos, hsmall] with n hn hlt
    have hsub : Set.Icc (t - h n) (t + h n) ⊆ U := fun x hx ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact integral_deriv_deriv_scaledKernel_mul_eq hK hn
      (fun x hx ↦ hf₀ x (hsub hx)) (fun x hx ↦ hf₀' x (hsub hx)) (hf₀''.mono hsub)
  have hlim := tendsto_integral_compact_kernel_mul_cont hK.continuous hK.nonneg hK.support_subset
    hU hf₀'' hh_pos hh_zero
  rw [hK.integral_eq_one, mul_one] at hlim
  exact hlim.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-! ### Asymptotic MSE and optimal bandwidth constant -/

/-- Asymptotic bias of the SLSE at $t$ for bandwidth $h \sim c n^{-1/5}$:
$\beta = \frac{1}{2} c^2 f_0''(t) \int u^2 K(u)\,\mathrm{d}u$. -/
def asympBias (K : ℝ → ℝ) (f''t c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * c ^ 2 * f''t * ∫ u, u ^ 2 * K u

/-- Unfolding lemma for `asympBias`. -/
lemma asympBias_def (K : ℝ → ℝ) (f''t c : ℝ) :
    asympBias K f''t c = (1 / 2 : ℝ) * c ^ 2 * f''t * ∫ u, u ^ 2 * K u := rfl

/-- Evaluation lemma for `asympBias`. -/
@[simp, grind =] lemma asympBias_eq (K : ℝ → ℝ) (f''t c : ℝ) :
    asympBias K f''t c = (1 / 2 : ℝ) * c ^ 2 * f''t * ∫ u, u ^ 2 * K u := rfl

/-- Asymptotic variance of the SLSE at $t$ for bandwidth $h \sim c n^{-1/5}$:
$\sigma^2 = \frac{\sigma_0^2}{c g(t)} \int K(u)^2\,\mathrm{d}u$. -/
def asympVar (K : ℝ → ℝ) (σ₀sq gt c : ℝ) : ℝ :=
  (σ₀sq / (c * gt)) * ∫ u, K u ^ 2

/-- Unfolding lemma for `asympVar`. -/
lemma asympVar_def (K : ℝ → ℝ) (σ₀sq gt c : ℝ) :
    asympVar K σ₀sq gt c = (σ₀sq / (c * gt)) * ∫ u, K u ^ 2 := rfl

/-- Evaluation lemma for `asympVar`. -/
@[simp, grind =] lemma asympVar_eq (K : ℝ → ℝ) (σ₀sq gt c : ℝ) :
    asympVar K σ₀sq gt c = (σ₀sq / (c * gt)) * ∫ u, K u ^ 2 := rfl

/-- Asymptotic mean squared error $\beta^2 + \sigma^2$ as a function of $c$. -/
def asympMSE (K : ℝ → ℝ) (σ₀sq gt f''t c : ℝ) : ℝ :=
  asympBias K f''t c ^ 2 + asympVar K σ₀sq gt c

/-- Unfolding lemma for `asympMSE`. -/
lemma asympMSE_def (K : ℝ → ℝ) (σ₀sq gt f''t c : ℝ) :
    asympMSE K σ₀sq gt f''t c = asympBias K f''t c ^ 2 + asympVar K σ₀sq gt c := rfl

/-- Evaluation lemma for `asympMSE`. -/
@[simp, grind =] lemma asympMSE_eq (K : ℝ → ℝ) (σ₀sq gt f''t c : ℝ) :
    asympMSE K σ₀sq gt f''t c = asympBias K f''t c ^ 2 + asympVar K σ₀sq gt c := rfl

/-- Asymptotically MSE-optimal bandwidth constant:
$c_{\mathrm{opt}} = \left(\frac{(\sigma_0^2 / g(t)) \int K(u)^2\,\mathrm{d}u}
{(f_0''(t) \int u^2 K(u)\,\mathrm{d}u)^2}\right)^{1/5}$. -/
def optBandwidthConst (K : ℝ → ℝ) (σ₀sq gt f''t : ℝ) : ℝ :=
  (((σ₀sq / gt) * ∫ u, K u ^ 2) / (f''t * ∫ u, u ^ 2 * K u) ^ 2) ^ (1 / 5 : ℝ)

/-- Unfolding lemma for `optBandwidthConst`. -/
lemma optBandwidthConst_def (K : ℝ → ℝ) (σ₀sq gt f''t : ℝ) :
    optBandwidthConst K σ₀sq gt f''t =
      (((σ₀sq / gt) * ∫ u, K u ^ 2) / (f''t * ∫ u, u ^ 2 * K u) ^ 2) ^ (1 / 5 : ℝ) := rfl

/-- Evaluation lemma for `optBandwidthConst`. -/
@[simp, grind =] lemma optBandwidthConst_eq (K : ℝ → ℝ) (σ₀sq gt f''t : ℝ) :
    optBandwidthConst K σ₀sq gt f''t =
      (((σ₀sq / gt) * ∫ u, K u ^ 2) / (f''t * ∫ u, u ^ 2 * K u) ^ 2) ^ (1 / 5 : ℝ) := rfl

/-- The MSE-optimal bandwidth constant is strictly positive when $K$ is a smooth symmetric kernel,
$\sigma_0^2 > 0$, $g(t) > 0$, and $f_0''(t) \neq 0$. -/
theorem optBandwidthConst_pos {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {σ₀sq gt f''t : ℝ} (hσ : 0 < σ₀sq) (hg : 0 < gt) (hf'' : f''t ≠ 0) :
    0 < optBandwidthConst K σ₀sq gt f''t := by
  rw [optBandwidthConst_eq]
  have h1 : 0 < (σ₀sq / gt) * ∫ u, K u ^ 2 := mul_pos (div_pos hσ hg) hK.integral_sq_pos
  have h2 : 0 < (f''t * ∫ u, u ^ 2 * K u) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hf'' hK.integral_sq_mul_pos.ne')
  exact Real.rpow_pos_of_pos (div_pos h1 h2) (1 / 5 : ℝ)

/-- Strict global minimality of `optBandwidthConst` for `asympMSE`: for all $c > 0$,
$\mathrm{MSE}(c_{\mathrm{opt}}) \le \mathrm{MSE}(c)$, with strict inequality whenever
$c \neq c_{\mathrm{opt}}$. -/
theorem asympMSE_optBandwidthConst_le {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {σ₀sq gt f''t c : ℝ} (hσ : 0 < σ₀sq) (hg : 0 < gt) (hf'' : f''t ≠ 0) (hc : 0 < c) :
    asympMSE K σ₀sq gt f''t (optBandwidthConst K σ₀sq gt f''t) ≤ asympMSE K σ₀sq gt f''t c ∧
      (c ≠ optBandwidthConst K σ₀sq gt f''t →
        asympMSE K σ₀sq gt f''t (optBandwidthConst K σ₀sq gt f''t) <
          asympMSE K σ₀sq gt f''t c) := by
  let A : ℝ := (f''t * ∫ u, u ^ 2 * K u) ^ 2
  let B : ℝ := (σ₀sq / gt) * ∫ u, K u ^ 2
  have hA : 0 < A := sq_pos_of_ne_zero (mul_ne_zero hf'' hK.integral_sq_mul_pos.ne')
  have hB : 0 < B := mul_pos (div_pos hσ hg) hK.integral_sq_pos
  let c₀ : ℝ := optBandwidthConst K σ₀sq gt f''t
  have hc₀ : 0 < c₀ := optBandwidthConst_pos hK hσ hg hf''
  have hc₀5 : c₀ ^ 5 = B / A := by
    have hdef : c₀ = (B / A) ^ (1 / 5 : ℝ) := rfl
    rw [hdef, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hB hA).le]; norm_num
  have hB_eq : B = A * c₀ ^ 5 := by linarith [(eq_div_iff hA.ne').mp hc₀5]
  have hmse_eq : ∀ x > 0, asympMSE K σ₀sq gt f''t x = (1 / 4 : ℝ) * A * x ^ 4 + B / x :=
    fun x hx ↦ by
      simp only [asympMSE_eq, asympBias_eq, asympVar_eq, A, B]
      field_simp [hg.ne', hx.ne']; ring
  have hdiff : asympMSE K σ₀sq gt f''t c - asympMSE K σ₀sq gt f''t c₀ =
      (A / (4 * c)) * (c - c₀) ^ 2 * (c ^ 3 + 2 * c ^ 2 * c₀ + 3 * c * c₀ ^ 2 + 4 * c₀ ^ 3) := by
    rw [hmse_eq c hc, hmse_eq c₀ hc₀, hB_eq]; field_simp [hc.ne', hc₀.ne']; ring
  have hcubic : 0 < c ^ 3 + 2 * c ^ 2 * c₀ + 3 * c * c₀ ^ 2 + 4 * c₀ ^ 3 := by positivity
  have hcoef : 0 < A / (4 * c) := by positivity
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hnn : 0 ≤ asympMSE K σ₀sq gt f''t c - asympMSE K σ₀sq gt f''t c₀ := by
      rw [hdiff]; positivity
    linarith
  · have hpos : 0 < asympMSE K σ₀sq gt f''t c - asympMSE K σ₀sq gt f''t c₀ := by
      rw [hdiff]; exact mul_pos (mul_pos hcoef (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hcubic
    linarith

/-- Explicit evaluation of `optBandwidthConst` for Example 1 ($f_0(x) = x^2 + x/5$, $f_0''(t) = 2$,
$g(t) = 1$, $\sigma_0^2 = 1/100$, triweight kernel):
$c_{\mathrm{opt}} = (189 / 1144)^{1/5} \in (0.69, 0.70)$. -/
theorem optBandwidthConst_example1 :
    optBandwidthConst triweightKernel (1 / 100) 1 2 = (189 / 1144 : ℝ) ^ (1 / 5 : ℝ) ∧
      (69 / 100 : ℝ) < optBandwidthConst triweightKernel (1 / 100) 1 2 ∧
      optBandwidthConst triweightKernel (1 / 100) 1 2 < (70 / 100 : ℝ) := by
  have heq : optBandwidthConst triweightKernel (1 / 100) 1 2 = (189 / 1144 : ℝ) ^ (1 / 5 : ℝ) := by
    rw [optBandwidthConst_eq, integral_triweightKernel_sq, integral_sq_mul_triweightKernel]
    norm_num
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have h1 := Real.rpow_lt_rpow (by positivity)
      (by norm_num : (69 / 100 : ℝ) ^ (5 : ℕ) < 189 / 1144) (by norm_num : (0 : ℝ) < 1 / 5)
    have h2 : ((69 / 100 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 69 / 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  · rw [heq]
    have h1 := Real.rpow_lt_rpow (by positivity)
      (by norm_num : (189 / 1144 : ℝ) < (70 / 100 : ℝ) ^ (5 : ℕ)) (by norm_num : (0 : ℝ) < 1 / 5)
    have h2 : ((70 / 100 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 70 / 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith

/-! ### Density-weighted kernel integral limits -/

private lemma tendsto_integral_Icc_kernel_mul_cont {W g : ℝ → ℝ}
    (hW_cont : Continuous W) (hW_nonneg : ∀ u, 0 ≤ W u) (hW_supp : ∀ u, 1 < |u| → W u = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hg : ContinuousOn g (Set.Icc 0 1))
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ (h n)⁻¹ * ∫ x in Set.Icc (0 : ℝ) 1, W ((t - x) / h n) * g x)
      atTop (𝓝 (g t * ∫ u, W u)) := by
  have hδ : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
  have hsmall_dom : ∀ᶠ n in atTop, h n < min t (1 - t) := by
    filter_upwards [Metric.tendsto_nhds.mp hh_zero (min t (1 - t)) hδ, hh_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using hn
  have hev_eq : ∀ᶠ n in atTop,
      (h n)⁻¹ * ∫ x in Set.Icc (0 : ℝ) 1, W ((t - x) / h n) * g x =
        ∫ u, W u * g (t - h n * u) := by
    filter_upwards [hh_pos, hsmall_dom] with n hn hlt
    have h_ind : (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ W ((t - x) / h n) * g x) =
        fun x ↦ W ((t - x) / h n) * g x := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hgt : 1 < |(t - x) / h n| := by
          rw [abs_div, abs_of_pos hn, one_lt_div hn]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hx0 | hx1
          · rw [abs_of_pos (by linarith [ht.1])]; linarith [min_le_left t (1 - t)]
          · rw [abs_of_neg (by linarith [ht.2])]; linarith [min_le_right t (1 - t)]
        rw [hW_supp _ hgt, zero_mul]
    rw [← integral_indicator measurableSet_Icc, h_ind]
    exact integral_sub_div_mul_eq W g hn t
  exact (tendsto_integral_compact_kernel_mul_cont hW_cont hW_nonneg hW_supp
    (Icc_mem_nhds ht.1 ht.2) hg hh_pos hh_zero).congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Density-weighted kernel integral limit: for a smooth symmetric kernel $K$, $t \in (0, 1)$,
$g$ continuous on $[0, 1]$, and $h_n > 0$ with $h_n \to 0$,
$\int_0^1 K_{h_n}(t - x) g(x)\,\mathrm{d}x \to g(t)$. -/
theorem tendsto_integral_scaledKernel_mul_density {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hg : ContinuousOn g (Set.Icc 0 1))
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - x) * g x)
      atTop (𝓝 (g t)) := by
  have hlim := tendsto_integral_Icc_kernel_mul_cont hK.continuous hK.nonneg hK.support_subset
    ht hg hh_pos hh_zero
  rw [hK.integral_eq_one, mul_one] at hlim
  refine hlim.congr fun n ↦ ?_
  simp only [scaledKernel_apply, mul_assoc, integral_const_mul]

/-- Density-weighted squared-kernel integral limit: for a smooth symmetric kernel $K$,
$t \in (0, 1)$, $g$ continuous on $[0, 1]$, and $h_n > 0$ with $h_n \to 0$,
$h_n \int_0^1 K_{h_n}(t - x)^2 g(x)\,\mathrm{d}x \to g(t) \int K(u)^2\,\mathrm{d}u$. -/
theorem tendsto_mul_integral_scaledKernel_sq_mul_density {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hg : ContinuousOn g (Set.Icc 0 1))
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ h n * ∫ x in Set.Icc (0 : ℝ) 1, scaledKernel K (h n) (t - x) ^ 2 * g x)
      atTop (𝓝 (g t * ∫ u, K u ^ 2)) := by
  have hlim := tendsto_integral_Icc_kernel_mul_cont (W := fun u ↦ K u ^ 2)
    (hK.continuous.pow 2) (fun u ↦ sq_nonneg (K u))
    (fun u hu ↦ by rw [hK.support_subset u hu, zero_pow two_ne_zero])
    ht hg hh_pos hh_zero
  refine hlim.congr' ?_
  filter_upwards [hh_pos] with n hn
  have hrew : (fun x ↦ scaledKernel K (h n) (t - x) ^ 2 * g x) =
      fun x ↦ (h n)⁻¹ ^ 2 * (K ((t - x) / h n) ^ 2 * g x) := funext fun x ↦ by
    simp only [scaledKernel_apply]; ring
  rw [hrew, integral_const_mul]; field_simp [hn.ne']

/-- Inverse-density-weighted squared-kernel integral limit: for a smooth symmetric kernel $K$,
$t \in (0, 1)$, $g$ continuous and strictly positive on $[0, 1]$, and $h_n > 0$ with $h_n \to 0$,
$h_n \int_0^1 (K_{h_n}(t - x) / g(x))^2 g(x)\,\mathrm{d}x \to g(t)^{-1} \int K^2$. -/
theorem tendsto_mul_integral_scaledKernel_sq_div_density {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hg : ContinuousOn g (Set.Icc 0 1))
    (hg_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ h n * ∫ x in Set.Icc (0 : ℝ) 1,
        (scaledKernel K (h n) (t - x) / g x) ^ 2 * g x)
      atTop (𝓝 ((g t)⁻¹ * ∫ u, K u ^ 2)) := by
  have hinv_cont : ContinuousOn (fun x ↦ (g x)⁻¹) (Set.Icc 0 1) :=
    hg.inv₀ fun x hx ↦ (hg_pos x hx).ne'
  have hlim := tendsto_mul_integral_scaledKernel_sq_mul_density hK ht hinv_cont hh_pos hh_zero
  refine hlim.congr fun n ↦ ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hgx : g x ≠ 0 := (hg_pos x hx).ne'
  field_simp [hgx]

end Papers.arxiv_2303_17988
