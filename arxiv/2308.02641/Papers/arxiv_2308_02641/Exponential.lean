module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.HudsonIdentity.ScaleExponential
public import Papers.arxiv_2308_02641.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Scale-Exponential Shrinkage Estimation (Example 3 and Corollary 3.5)

This module formalizes Example 3 (`\label{delta3,risk3,ineq2}`, `main.tex:419–457`) and
Corollary 3.5 (`main.tex:458–465`) of S. B. Kologrivova and E. A. Pchelintsev, *Improved
parameter estimation for a family of exponential distributions* (`arXiv:2308.02641`, `v1`),
together with the radial integration-by-parts weight `scaleExpRadialWeight`, repaired box
dominance, and the logarithmic-shrinkage risk bound. (See
`Papers.arxiv_2308_02641.ExponentialCounterexamples` for the explicit `Fin 2` erratum
counterexamples to Corollary 3.5(a)–(b), norm-vs.-coordinate bounds, and bounded-box minimaxity.)

## Main declarations

- **Definitions (`Papers.arxiv_2308_02641`)**: `expRadialShrinkageEstimator`,
  `expRadialShrinkageEstimator_def`, `expRadialShrinkageEstimator_apply`,
  `expRadialShrinkageEstimator_eq_shrinkageEstimator`, `expLogShrinkageEstimator`,
  `expLogShrinkageEstimator_def`, `expLogShrinkageEstimator_apply`,
  `expLogShrinkageEstimator_eq_shrinkageEstimator`, `scaleExpRadialWeight`,
  `scaleExpRadialWeight_def`, `scaleExpRadialWeight_apply`, `scaleExpRadialWeight_pos`.
- **Main results (`Papers.arxiv_2308_02641`)**:
  `example_3_mle_risk`, `example_3_inv_norm_lower_bound`, `example_3_radial_weight_lower_bound`,
  `corollary_3_5_a`, `corollary_3_5_b_repaired`, `corollary_3_5_c_repaired`,
  `example_3_log_radial_risk_bound`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`, lines 419–465):
  - `Example 3` & `\eqref{delta3}`, `\eqref{ineq2}`: `expRadialShrinkageEstimator`,
    `example_3_mle_risk`, `example_3_inv_norm_lower_bound`, `example_3_radial_weight_lower_bound`.
  - `Corollary 3.5`: `corollary_3_5_a` (part a), `corollary_3_5_b_repaired` (part b),
    `corollary_3_5_c_repaired` (part c), and `example_3_log_radial_risk_bound` (logarithmic
    shrinkage estimator).

## Formalization Notes

- **Sign and duplicated `c` in Corollary 3.5(a) (`main.tex:461`)**:
  Integrating `(X_i - \theta_i) g_i(X)` by parts for `g_i(x) = -c x_i / \|x\|` gives
  `\Delta(\theta) = c^2 + 2 \sum_{i=1}^d \theta_i \mathbf{E}_\theta[X_i g_i'(X)]`. Line 461
  writes `-2c \sum_{i=1}^d \theta_i \mathbf{E}_\theta[X_i g_i'(X)]`, reversing the sign of the
  cross term and introducing an extra factor of `c` (since `g_i` already carries `-c`). The
  exact identity is `corollary_3_5_a`; see `ExponentialCounterexamples` for the literal `Fin 2`
  refutation at `\theta = (1, 1)`, `c = 1`.
- **Dropped radial factor `X_i / \|X\|` (`main.tex:443, 462`)**:
  Dropping `X_i / \|X\| \in (0, 1)` to replace the weight by `(d - 1)\theta^* \|X\|^{-1}` fails at
  `d = 2`, `\theta = (1, 1)`, `c = 1 < \sqrt{2}` (`ExponentialCounterexamples`). Retaining the
  positive box lower bound `a_{\mathrm{rad}}` for
  `\mathbf{E}_\theta[\mathrm{scaleExpRadialWeight}(\theta, X)]` restores strict dominance for
  `0 < c < 2 a_{\mathrm{rad}}` (`corollary_3_5_b_repaired`, `corollary_3_5_c_repaired`), while
  shrinking along `\ln X` cancels the `X_i` factor in integration by parts
  (`example_3_log_radial_risk_bound`).
- **Norm-vs.-coordinate bound `\theta^* = \inf \|\theta\|` (`main.tex:445, 451, 456`)**:
  Defining `\theta^* := \inf\{\|\theta\| : \theta \in \Theta\}` does not bound individual
  coordinates `\theta_i \ge \theta^*` when `d \ge 2` (`ExponentialCounterexamples`). Repaired
  theorems parameterize coordinate boxes `[\theta_{\min}, \theta_{\max}]^\iota`.
- **Minimaxity claim on bounded `\Theta` (`main.tex:462`)**:
  On a compact box such as `[1, 2]^2`, the linear shrinkage estimator
  `\delta_{\mathrm{half}}(x) = \tfrac{1}{2} x` has worst-case risk `\le 4` vs `8` for `X` and
  `> 4` for `\delta_3(c)` (`ExponentialCounterexamples`), so neither `\delta^0` nor `\delta_3` is
  minimax.
- **Equation reference typo (`main.tex:462`)**: Corollary 3.5(b) cites `\eqref{delex3}`
  (the Gamma logarithmic estimator `\delta_2^*`) instead of `\eqref{delta3}` (`\delta_3`).
- **Jensen inequality symbol (`main.tex:448`, `\eqref{ineq2}`)**: `\mathbf{E}_\theta[\|X\|^{-1}]`
  is written `= (\mathbf{E}_\theta\|X\|)^{-1}` instead of `\ge (\mathbf{E}_\theta\|X\|)^{-1}`;
  the resulting lower bound `(\sqrt{2}\|\theta\|)^{-1} \le \mathbf{E}_\theta[\|X\|^{-1}]` holds
  (`example_3_inv_norm_lower_bound`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_02641

/-! ### Section 3 (Example 3 & Corollary 3.5): Scale-Exponential Shrinkage -/

/-- Radial unit-vector shrinkage estimator `δ_3(x) = x - (c / ‖x‖) x` for independent
scale-parameterized exponential observations (`Example 3`). -/
@[expose] def expRadialShrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    ι → ℝ :=
  shrinkageEstimator id c x

/-- Unfolding formula for `expRadialShrinkageEstimator`. -/
theorem expRadialShrinkageEstimator_def {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    expRadialShrinkageEstimator c x =
      fun i ↦ x i - (c / Real.sqrt (canonNormSq id x)) * x i := rfl

/-- Coordinatewise evaluation of `expRadialShrinkageEstimator`. -/
@[simp, grind =] theorem expRadialShrinkageEstimator_apply {ι : Type*} [Fintype ι] (c : ℝ)
    (x : ι → ℝ) (i : ι) :
    expRadialShrinkageEstimator c x i = x i - (c / Real.sqrt (canonNormSq id x)) * x i := rfl

/-- Identification of `expRadialShrinkageEstimator c` with `shrinkageEstimator id c`. -/
theorem expRadialShrinkageEstimator_eq_shrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ) :
    expRadialShrinkageEstimator (ι := ι) c = shrinkageEstimator id c := rfl

/-- Coordinatewise logarithmic unit-vector shrinkage estimator
`δ_{3,\log}(x) = x - (c / ‖\ln x‖) \ln x` for independent exponential observations. -/
@[expose] def expLogShrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    ι → ℝ :=
  shrinkageEstimator Real.log c x

/-- Unfolding formula for `expLogShrinkageEstimator`. -/
theorem expLogShrinkageEstimator_def {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    expLogShrinkageEstimator c x =
      fun i ↦ x i - (c / Real.sqrt (canonNormSq Real.log x)) * Real.log (x i) := rfl

/-- Coordinatewise evaluation of `expLogShrinkageEstimator`. -/
@[simp, grind =] theorem expLogShrinkageEstimator_apply {ι : Type*} [Fintype ι] (c : ℝ)
    (x : ι → ℝ) (i : ι) :
    expLogShrinkageEstimator c x i =
      x i - (c / Real.sqrt (canonNormSq Real.log x)) * Real.log (x i) := rfl

/-- Identification of `expLogShrinkageEstimator c` with `shrinkageEstimator Real.log c`. -/
theorem expLogShrinkageEstimator_eq_shrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ) :
    expLogShrinkageEstimator (ι := ι) c = shrinkageEstimator Real.log c := rfl

/-- Radial shrinkage divergence weight for independent exponential scale laws:
`∑ i, θ i * (x i / Real.sqrt (∑ j, x j ^ 2)) * (1 - x i ^ 2 / ∑ j, x j ^ 2)`. -/
@[expose] def scaleExpRadialWeight {ι : Type*} [Fintype ι] (θ x : ι → ℝ) : ℝ :=
  ∑ i : ι, θ i * (x i / Real.sqrt (∑ j : ι, x j ^ 2)) * (1 - x i ^ 2 / ∑ j : ι, x j ^ 2)

/-- Unfolding formula for `scaleExpRadialWeight`. -/
theorem scaleExpRadialWeight_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    scaleExpRadialWeight θ = fun x ↦
      ∑ i : ι, θ i * (x i / Real.sqrt (∑ j : ι, x j ^ 2)) * (1 - x i ^ 2 / ∑ j : ι, x j ^ 2) :=
  rfl

/-- Coordinatewise unfolding formula for `scaleExpRadialWeight`. -/
@[simp, grind =] theorem scaleExpRadialWeight_apply {ι : Type*} [Fintype ι] (θ x : ι → ℝ) :
    scaleExpRadialWeight θ x =
      ∑ i : ι, θ i * (x i / Real.sqrt (∑ j : ι, x j ^ 2)) * (1 - x i ^ 2 / ∑ j : ι, x j ^ 2) :=
  rfl

/-- Positivity of `scaleExpRadialWeight θ x` on `(0, ∞)^ι` in dimension `2 ≤ Fintype.card ι`. -/
theorem scaleExpRadialWeight_pos {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {θ x : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hx : ∀ i, 0 < x i) : 0 < scaleExpRadialWeight θ x := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hS : 0 < ∑ j : ι, x j ^ 2 :=
    Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (hx j)) Finset.univ_nonempty
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) i
  have hlt : x i ^ 2 < ∑ k : ι, x k ^ 2 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset ι)) (fun k _ _ ↦ sq_nonneg (x k))
    rw [Finset.sum_insert (by simp [hji.symm]), Finset.sum_singleton] at hsub
    linarith [sq_pos_of_pos (hx j)]
  exact mul_pos (mul_pos (hθ i) (div_pos (hx i) (Real.sqrt_pos.mpr hS)))
    (sub_pos.mpr ((div_lt_one hS).mpr hlt))

private lemma sum_sq_pos_of_sqrt_pos {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hRp : 0 < Real.sqrt (∑ j : ι, v j ^ 2)) : 0 < ∑ j : ι, v j ^ 2 := by
  by_contra! hle
  have h0 : ∑ j : ι, v j ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  simp [h0] at hRp

private lemma ae_pos_pi_expMeasure {ι : Type*} [Fintype ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    ∀ᵐ x ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹), ∀ i : ι, 0 < x i := by
  classical
  have : ∀ i, IsProbabilityMeasure (expMeasure (θ i)⁻¹) :=
    fun i ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hθ i))
  rw [Filter.eventually_all]; intro i
  have heq : (Measure.pi fun j ↦ expMeasure (θ j)⁻¹).map (Function.eval i) =
      expMeasure (θ i)⁻¹ := by simpa using Measure.pi_map_eval (fun j ↦ expMeasure (θ j)⁻¹) i
  have hp : ∀ᵐ t ∂((Measure.pi fun j ↦ expMeasure (θ j)⁻¹).map (Function.eval i)), 0 < t := by
    rw [heq]; exact ae_pos_expMeasure (θ i)⁻¹
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hp

private lemma integrable_eval_pi_expMeasure {ι : Type*} [Fintype ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i)
    (i : ι) {f : ℝ → ℝ} (hf : Integrable f (expMeasure (θ i)⁻¹)) :
    Integrable (fun x : ι → ℝ ↦ f (x i)) (Measure.pi fun j ↦ expMeasure (θ j)⁻¹) := by
  classical
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) :=
    fun j ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hθ j))
  rw [← show (Measure.pi fun j ↦ expMeasure (θ j)⁻¹).map (fun x : ι → ℝ ↦ x i) =
      expMeasure (θ i)⁻¹ by simpa using Measure.pi_map_eval (fun j ↦ expMeasure (θ j)⁻¹) i]
    at hf
  exact hf.comp_measurable (measurable_pi_apply i)

private lemma integrable_sub_sq_expMeasure {r c : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ ↦ (t - c) ^ 2) (expMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [show (fun t : ℝ ↦ (t - c) ^ 2) = fun t ↦ t ^ 2 - 2 * c * t + c ^ 2 from
    funext fun t ↦ by ring]
  exact ((integrable_pow_expMeasure hr 2).sub
    ((by simpa using integrable_pow_expMeasure hr 1 : Integrable (fun t : ℝ ↦ t) _).const_mul
      (2 * c))).add (integrable_const _)

private lemma integral_sum_add_perturbation_sub_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] (X θ : α → ι → ℝ) (g : α → ι → ℝ)
    {c : ℝ} (hgnorm : ∀ᵐ x ∂μ, ∑ i : ι, g x i ^ 2 = c ^ 2)
    (hX : Integrable (fun x ↦ ∑ i : ι, (X x i - θ x i) ^ 2) μ)
    (hcross : Integrable (fun x ↦ ∑ i : ι, (X x i - θ x i) * g x i) μ) :
    ∫ x, ∑ i : ι, (X x i + g x i - θ x i) ^ 2 ∂μ =
      (∫ x, ∑ i : ι, (X x i - θ x i) ^ 2 ∂μ) + c ^ 2 +
        2 * ∫ x, ∑ i : ι, (X x i - θ x i) * g x i ∂μ := by
  have hexp : ∀ᵐ x ∂μ, ∑ i : ι, (X x i + g x i - θ x i) ^ 2 =
      ((∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) + c ^ 2 := by
    filter_upwards [hgnorm] with x hx
    calc ∑ i : ι, (X x i + g x i - θ x i) ^ 2
        = ∑ i : ι, ((X x i - θ x i) ^ 2 + 2 * ((X x i - θ x i) * g x i) + g x i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) +
            ∑ i : ι, g x i ^ 2 := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hx]
  have h12 : Integrable (fun x ↦
      (∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) μ :=
    hX.add (hcross.const_mul 2)
  rw [integral_congr_ae hexp, integral_add h12 (integrable_const (c ^ 2)),
    integral_add hX (hcross.const_mul 2), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]; ring

private lemma tendsto_integral_div_sqrt_sq_add_inv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f R : α → ℝ} (hf_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ f x / Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹)) μ)
    (hR_nonneg : ∀ x, 0 ≤ R x) (hR_pos : ∀ᵐ x ∂μ, 0 < R x)
    {dom : α → ℝ} (hdom_int : Integrable dom μ) (hdom_bound : ∀ᵐ x ∂μ, |f x| ≤ dom x * R x) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x / Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) ∂μ) atTop
      (𝓝 (∫ x, f x / R x ∂μ)) := by
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_integral_of_dominated_convergence dom hf_meas hdom_int (fun n ↦ ?_) ?_
  · filter_upwards [hR_pos, hdom_bound] with x hRp hfb
    have hs_pos : 0 < Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) := Real.sqrt_pos.mpr (by positivity)
    have hden : R x ≤ Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) :=
      (Real.sqrt_sq (hR_nonneg x)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs_pos]
    exact ((div_le_div_of_nonneg_right hfb hs_pos.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hfb) hRp hden)).trans_eq
      (by field_simp [hRp.ne'])
  · filter_upwards [hR_pos] with x hRp
    have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (R x)) := by
      simpa [Real.sqrt_sq (hR_nonneg x)] using
        (tendsto_const_nhds.add heps : Tendsto (fun n : ℕ ↦ R x ^ 2 + ((n : ℝ) + 1)⁻¹) _ _).sqrt
    exact tendsto_const_nhds.div hden hRp.ne'

private lemma abs_div_sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] (v : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (i : ι) : |v i / Real.sqrt ((∑ j : ι, v j ^ 2) + ε)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  calc |v i| = Real.sqrt (v i ^ 2) := (Real.sqrt_sq_eq_abs (v i)).symm
    _ ≤ Real.sqrt ((∑ j : ι, v j ^ 2) + ε) := Real.sqrt_le_sqrt
        ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right hε))

private lemma abs_one_sub_sq_div_sum_sq_add_le {ι : Type*} [Fintype ι] (v : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (i : ι) : |1 - v i ^ 2 / ((∑ j : ι, v j ^ 2) + ε)| ≤ 1 := by
  have hle1 : v i ^ 2 / ((∑ j : ι, v j ^ 2) + ε) ≤ 1 := div_le_one_of_le₀
    ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right hε)) (by positivity)
  have hnn : 0 ≤ v i ^ 2 / ((∑ j : ι, v j ^ 2) + ε) := by positivity
  rw [abs_of_nonneg (by linarith)]; linarith

private lemma tendsto_mul_bounded_exp_neg_nhdsGT_zero {r : ℝ} (φ : ℝ → ℝ)
    (hφ : ∀ t > 0, |φ t| ≤ 1) :
    Tendsto (fun t : ℝ ↦ t * φ t * Real.exp (-r * t)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-r * t)).tendsto 0)))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
  calc t * |φ t| * Real.exp (-r * t) ≤ t * 1 * Real.exp (-r * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ t ht) ht.le) (Real.exp_pos _).le
    _ = t * Real.exp (-(r * t)) := by rw [neg_mul]; ring

private lemma tendsto_mul_bounded_exp_neg_atTop {r : ℝ} (hr : 0 < r) (φ : ℝ → ℝ)
    (hφ : ∀ t > 0, |φ t| ≤ 1) :
    Tendsto (fun t : ℝ ↦ t * φ t * Real.exp (-r * t)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ t * Real.exp (-r * t)) atTop (𝓝 0) := by
    have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hr)).const_mul r⁻¹
    rw [mul_zero] at hmul; refine hmul.congr fun t ↦ ?_
    dsimp [Function.comp_def]; rw [pow_one, neg_mul]; field_simp [hr.ne']
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
  calc t * |φ t| * Real.exp (-r * t) ≤ t * 1 * Real.exp (-r * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ t ht) ht.le) (Real.exp_pos _).le
    _ = t * Real.exp (-r * t) := by ring

private lemma differentiableAt_div_sqrt_sum_sq_add {ι : Type*} [Fintype ι] (u : ℝ → ℝ) (i : ι)
    {ε : ℝ} (hε : 0 < ε) {x : ι → ℝ} (hx : ∀ j, 0 < x j)
    (hu_diff : ∀ t > 0, DifferentiableAt ℝ u t) :
    DifferentiableAt ℝ (fun z : ι → ℝ ↦ u (z i) / Real.sqrt ((∑ j : ι, u (z j) ^ 2) + ε)) x := by
  have hcoord (j : ι) : DifferentiableAt ℝ (fun z : ι → ℝ ↦ u (z j)) x :=
    (hu_diff (x j) (hx j)).comp x ((differentiableAt_pi.mp differentiableAt_id) j)
  have hsum : DifferentiableAt ℝ (fun z : ι → ℝ ↦ (∑ j : ι, u (z j) ^ 2) + ε) x :=
    (DifferentiableAt.fun_sum fun j _ ↦ (hcoord j).fun_pow 2).add_const ε
  simpa only [div_eq_mul_inv] using (hcoord i).fun_mul
    ((hsum.sqrt (by positivity)).fun_inv (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma fderiv_update_div_sqrt_sum_sq_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ℝ → ℝ) (i : ι) {ε : ℝ} (hε : 0 < ε) {x : ι → ℝ} (hx : ∀ j, 0 < x j)
    (hu_diff : ∀ t > 0, DifferentiableAt ℝ u t) {u' : ℝ} (hu : HasDerivAt u u' (x i)) :
    fderiv ℝ (fun z : ι → ℝ ↦ u (z i) / Real.sqrt ((∑ j : ι, u (z j) ^ 2) + ε)) x
        (Pi.single i 1) =
      (u' / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ε)) *
        (1 - u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ε)) := by
  let f : (ι → ℝ) → ℝ := fun z ↦ u (z i) / Real.sqrt ((∑ j : ι, u (z j) ^ 2) + ε)
  have hf_diff : DifferentiableAt ℝ f x := differentiableAt_div_sqrt_sum_sq_add u i hε hx hu_diff
  have hupd_eq : Function.update x i =
      fun t : ℝ ↦ Function.update x i 0 + t • Pi.single i (1 : ℝ) := by
    funext t j; by_cases hji : j = i <;> simp [hji]
  have hcomp : HasDerivAt (f ∘ Function.update x i) (fderiv ℝ f x (Pi.single i 1)) (x i) :=
    (by simpa [Function.update_self] using hf_diff.hasFDerivAt :
      HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i))).comp_hasDerivAt (x i) (by
        rw [hupd_eq]; simpa using
          ((hasDerivAt_id (x i)).smul_const (Pi.single i (1 : ℝ))).const_add
            (Function.update x i 0))
  let C : ℝ := (∑ j ∈ Finset.univ.erase i, u (x j) ^ 2) + ε
  have hC : 0 < C := by positivity
  have hsum_x : (∑ j : ι, u (x j) ^ 2) + ε = u (x i) ^ 2 + C := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_assoc]
  have hfun_eq : f ∘ Function.update x i = fun t : ℝ ↦ u t / Real.sqrt (u t ^ 2 + C) := by
    funext t; dsimp [f, C]
    rw [Function.update_self, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, add_assoc]
    exact congrArg (fun S ↦ u t / Real.sqrt (u t ^ 2 + (S + ε)))
      (Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hd_pos : 0 < u (x i) ^ 2 + C := by positivity
  have hs_pos : 0 < Real.sqrt (u (x i) ^ 2 + C) := Real.sqrt_pos.mpr hd_pos
  have hsq_s : Real.sqrt (u (x i) ^ 2 + C) ^ 2 = u (x i) ^ 2 + C := Real.sq_sqrt hd_pos.le
  have h1d : HasDerivAt (fun t : ℝ ↦ u t / Real.sqrt (u t ^ 2 + C))
      ((u' / Real.sqrt (u (x i) ^ 2 + C)) * (1 - u (x i) ^ 2 / (u (x i) ^ 2 + C))) (x i) := by
    have hsq : HasDerivAt (fun t : ℝ ↦ u t ^ 2 + C) (2 * u (x i) * u') (x i) := by
      simpa [mul_comm, mul_assoc] using (hu.pow 2).add_const C
    refine (hu.div (HasDerivAt.sqrt hsq hd_pos.ne') hs_pos.ne').congr_deriv ?_
    field_simp [hs_pos.ne', hd_pos.ne']; rw [hsq_s]
  rw [hfun_eq] at hcomp; rw [hcomp.unique h1d, hsum_x]

private lemma aestronglyMeasurable_scaleExp_reg_term {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)} (θ : ι → ℝ) {u u' : ℝ → ℝ} (hu_meas : Measurable u) (i : ι)
    (hw_int : Integrable (fun x : ι → ℝ ↦ x i * u' (x i)) μ) {ε : ℝ} :
    AEStronglyMeasurable (fun x : ι → ℝ ↦
      θ i * (x i * u' (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ε)) *
        (1 - u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ε))) μ := by
  have hm1 : Measurable fun x : ι → ℝ ↦ (Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ε))⁻¹ := by
    measurability
  have hm2 : Measurable fun x : ι → ℝ ↦ 1 - u (x i) ^ 2 * ((∑ j : ι, u (x j) ^ 2) + ε)⁻¹ := by
    measurability
  exact (((hw_int.aestronglyMeasurable.mul hm1.aestronglyMeasurable).const_mul (θ i)).mul
    hm2.aestronglyMeasurable).congr
    (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])

private lemma integral_sum_sub_mul_div_sqrt_sum_sq_u {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (c : ℝ)
    (u u' : ℝ → ℝ) (hu_meas : Measurable u)
    (hu_diff : ∀ t > 0, DifferentiableAt ℝ u t) (hu_deriv : ∀ t > 0, HasDerivAt u (u' t) t)
    (hae_R : ∀ᵐ x ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹), 0 < Real.sqrt (∑ j : ι, u (x j) ^ 2))
    (hw_int : ∀ i, Integrable (fun x : ι → ℝ ↦ x i * u' (x i))
      (Measure.pi fun j ↦ expMeasure (θ j)⁻¹))
    {domR : (ι → ℝ) → ℝ} (hdomR_int : Integrable domR (Measure.pi fun i ↦ expMeasure (θ i)⁻¹))
    (hdomR : ∀ᵐ x ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹),
      ∀ i, |x i * u' (x i)| / Real.sqrt (∑ j : ι, u (x j) ^ 2) ≤ domR x) :
    ∫ x : ι → ℝ, ∑ i : ι, (x i + (-c * u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) - θ i) ^ 2
        ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) =
      (∑ i : ι, θ i ^ 2) + c ^ 2 - 2 * c * ∫ x : ι → ℝ,
          ∑ i : ι, θ i * (x i * u' (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) *
            (1 - u (x i) ^ 2 / ∑ j : ι, u (x j) ^ 2)
          ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : ∀ i, IsProbabilityMeasure (expMeasure (θ i)⁻¹) :=
    fun i ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hθ i))
  let μ := Measure.pi fun i ↦ expMeasure (θ i)⁻¹
  have : IsProbabilityMeasure μ := inferInstance
  have hae_pos : ∀ᵐ x ∂μ, ∀ i : ι, 0 < x i := ae_pos_pi_expMeasure hθ
  have heq_n (n : ℕ) : (∫ x, ∑ i : ι, (x i - θ i) *
        (u (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹)) ∂μ) =
      ∫ x, ∑ i : ι, θ i *
        (x i * u' (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹)) *
        (1 - u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹)) ∂μ := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
    have hFi (i : ι) : Integrable (fun x : ι → ℝ ↦
        (x i - θ i) * (u (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ε))) μ := by
      have hcoord : Integrable (fun x : ι → ℝ ↦ |x i - θ i|) μ := by
        simpa [μ] using ((integrable_eval_pi_expMeasure hθ i
          (integrable_pow_expMeasure (inv_pos.mpr (hθ i)) 1)).sub (integrable_const (θ i))).abs
      refine hcoord.mono' (by measurability : Measurable _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_div_sqrt_sum_sq_add_le (fun j ↦ u (x j)) hε.le i)
    have hdg_le (i : ι) (x : ι → ℝ) :
        |(x i * u' (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ε)) *
          (1 - u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ε))| ≤
          1 / Real.sqrt ε * |x i * u' (x i)| := by
      have hs_ge : Real.sqrt ε ≤ Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ε) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
      rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      calc (|x i * u' (x i)| / Real.sqrt _) * |1 - u (x i) ^ 2 / _|
          ≤ (|x i * u' (x i)| / Real.sqrt ε) * 1 := mul_le_mul
            (div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hε) hs_ge)
            (abs_one_sub_sq_div_sum_sq_add_le (fun j ↦ u (x j)) hε.le i)
            (abs_nonneg _) (by positivity)
        _ = 1 / Real.sqrt ε * |x i * u' (x i)| := by ring
    have hGi (i : ι) : Integrable (fun x : ι → ℝ ↦
        θ i * (x i * u' (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ε)) *
          (1 - u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ε))) μ := by
      refine ((hw_int i).abs.const_mul (θ i / Real.sqrt ε)).mono'
        (aestronglyMeasurable_scaleExp_reg_term θ hu_meas i (hw_int i)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (hθ i)]
      exact (mul_le_mul_of_nonneg_left (hdg_le i x) (hθ i).le).trans_eq (by ring)
    have hsumL := integral_finsetSum Finset.univ (fun i _ ↦ hFi i)
    have hsumR := integral_finsetSum Finset.univ (fun i _ ↦ hGi i)
    dsimp only [ε] at hsumL hsumR; rw [hsumL, hsumR]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let g_i : (ι → ℝ) → ℝ := fun z ↦ u (z i) / Real.sqrt ((∑ j : ι, u (z j) ^ 2) + ε)
    have hdg_eq : ∀ᵐ x ∂μ, x i * fderiv ℝ g_i x (Pi.single i 1) =
        (x i * u' (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ε)) *
          (1 - u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ε)) := by
      filter_upwards [hae_pos] with x hx; dsimp only [g_i]
      rw [fderiv_update_div_sqrt_sum_sq_add u i hε hx hu_diff (hu_deriv (x i) (hx i))]; ring
    have hdg_int : Integrable (fun x ↦ x i * fderiv ℝ g_i x (Pi.single i 1)) μ := by
      refine ((hw_int i).abs.const_mul (1 / Real.sqrt ε)).mono' ((measurable_pi_apply i).mul
          (measurable_fderiv_apply_const ℝ g_i (Pi.single i 1))).aestronglyMeasurable ?_
      filter_upwards [hdg_eq] with x hxd; rw [hxd, Real.norm_eq_abs]; exact hdg_le i x
    have hibp := integral_sub_mul_eq_mul_integral_fderiv_pi_expMeasure hθ i g_i
      (fun _ hx ↦ differentiableAt_div_sqrt_sum_sq_add u i hε hx hu_diff)
      (fun x _ ↦ tendsto_mul_bounded_exp_neg_nhdsGT_zero (fun t ↦ g_i (Function.update x i t))
        (fun t _ ↦ abs_div_sqrt_sum_sq_add_le (fun j ↦ u (Function.update x i t j)) hε.le i))
      (fun x _ ↦ tendsto_mul_bounded_exp_neg_atTop (inv_pos.mpr (hθ i))
        (fun t ↦ g_i (Function.update x i t))
        (fun t _ ↦ abs_div_sqrt_sum_sq_add_le (fun j ↦ u (Function.update x i t j)) hε.le i))
      (hFi i) hdg_int
    rw [hibp, ← integral_const_mul]
    exact integral_congr_ae (by filter_upwards [hdg_eq] with x hxd; rw [hxd]; ring)
  have hdom_lhs : Integrable (fun x : ι → ℝ ↦ ∑ i : ι, |x i - θ i|) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ by
      simpa [μ] using ((integrable_eval_pi_expMeasure hθ i
        (integrable_pow_expMeasure (inv_pos.mpr (hθ i)) 1)).sub (integrable_const (θ i))).abs
  have htendL : Tendsto (fun n : ℕ ↦ ∫ x, ∑ i : ι, (x i - θ i) *
        (u (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹)) ∂μ)
      atTop (𝓝 (∫ x, ∑ i : ι, (x i - θ i) *
        (u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) ∂μ)) := by
    have h := tendsto_integral_div_sqrt_sq_add_inv μ
      (f := fun x : ι → ℝ ↦ ∑ i : ι, (x i - θ i) * u (x i))
      (R := fun x : ι → ℝ ↦ Real.sqrt (∑ j : ι, u (x j) ^ 2))
      (fun n ↦ (by measurability : Measurable _).aestronglyMeasurable)
      (fun _ ↦ Real.sqrt_nonneg _) hae_R hdom_lhs (ae_of_all _ fun x ↦ ?_)
    · simpa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (_ : ℝ)), Finset.sum_div,
        mul_div_assoc] using h
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |u (x i)| = Real.sqrt (u (x i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∑ j : ι, u (x j) ^ 2) := Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u (x j))) (Finset.mem_univ i))
  have htendR : Tendsto (fun n : ℕ ↦ ∫ x, ∑ i : ι, θ i *
        (x i * u' (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹)) *
        (1 - u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹)) ∂μ)
      atTop (𝓝 (∫ x, ∑ i : ι, θ i * (x i * u' (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) *
        (1 - u (x i) ^ 2 / ∑ j : ι, u (x j) ^ 2) ∂μ)) := by
    have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (x : ι → ℝ) ↦ ∑ i : ι, θ i *
        (x i * u' (x i) / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹)) *
        (1 - u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹)))
      (f := fun (x : ι → ℝ) ↦ ∑ i : ι, θ i * (x i * u' (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) *
        (1 - u (x i) ^ 2 / ∑ j : ι, u (x j) ^ 2))
      (fun x ↦ (∑ i : ι, θ i) * domR x)
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        aestronglyMeasurable_scaleExp_reg_term θ hu_meas i (hw_int i))
      (hdomR_int.const_mul _) (fun n ↦ ?_) ?_
    · filter_upwards [hae_R, hdomR] with x hRp hdR
      have hden : Real.sqrt (∑ j : ι, u (x j) ^ 2) ≤
          Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
      rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (hθ i),
        abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      have hdiv_le : |x i * u' (x i)| / Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹) ≤
          domR x := (div_le_div_of_nonneg_left (abs_nonneg _) hRp hden).trans (hdR i)
      exact (mul_le_of_le_one_right (mul_nonneg (hθ i).le (by positivity))
        (abs_one_sub_sq_div_sum_sq_add_le (fun j ↦ u (x j)) (by positivity) i)).trans
        (mul_le_mul_of_nonneg_left hdiv_le (hθ i).le)
    · filter_upwards [hae_R] with x hRp
      have hS_pos : 0 < ∑ j : ι, u (x j) ^ 2 := sum_sq_pos_of_sqrt_pos hRp
      have hden : Tendsto (fun n : ℕ ↦ Real.sqrt ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (Real.sqrt (∑ j : ι, u (x j) ^ 2))) := by
        have h := ((tendsto_const_nhds (x := ∑ j : ι, u (x j) ^ 2)).add heps).sqrt
        rwa [add_zero] at h
      have hsum_tend : ∀ {s : Finset ι} {f : ℕ → ι → ℝ} {l : ι → ℝ},
          (∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (l i))) →
          Tendsto (fun n ↦ ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, l i)) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _ _ _; simp
        | insert a s ha ih =>
          intro f l hf
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine hsum_tend fun i _ ↦ ?_
      have hdiv2 : Tendsto (fun n : ℕ ↦ u (x i) ^ 2 / ((∑ j : ι, u (x j) ^ 2) + ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (u (x i) ^ 2 / ∑ j : ι, u (x j) ^ 2)) := by
        have h := (tendsto_const_nhds (x := u (x i) ^ 2)).div
          ((tendsto_const_nhds (x := ∑ j : ι, u (x j) ^ 2)).add heps) (by simpa using hS_pos.ne')
        rwa [add_zero] at h
      exact ((tendsto_const_nhds.div hden hRp.ne').const_mul (θ i)).mul
        (tendsto_const_nhds.sub hdiv2)
  have hcross_eq := tendsto_nhds_unique htendL (htendR.congr fun n ↦ (heq_n n).symm)
  have hcross_int : Integrable (fun x : ι → ℝ ↦
      ∑ i : ι, (x i - θ i) * (-c * u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2))) μ := by
    refine (hdom_lhs.const_mul |c|).mono' (by measurability : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (x i - θ i) * (-c * u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) =
        (-c) * (x i - θ i) * (u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) by ring,
      abs_mul, abs_mul, abs_neg]
    have hxi : |u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)| ≤ 1 := by
      simpa using abs_div_sqrt_sum_sq_add_le (fun j ↦ u (x j)) le_rfl i
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg c) (abs_nonneg _)) hxi
  have hX_int : Integrable (fun x : ι → ℝ ↦ ∑ i : ι, (x i - θ i) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi_expMeasure hθ i (integrable_sub_sq_expMeasure (inv_pos.mpr (hθ i)))
  have hexp := integral_sum_add_perturbation_sub_sq μ (fun x ↦ x) (fun _ ↦ θ)
    (fun x i ↦ -c * u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) (c := c)
    (by
      filter_upwards [hae_R] with x hRp
      have hS_pos : 0 < ∑ j : ι, u (x j) ^ 2 := sum_sq_pos_of_sqrt_pos hRp
      simp_rw [div_pow, mul_pow, neg_sq, ← Finset.sum_div, ← Finset.mul_sum]
      rw [Real.sq_sqrt hS_pos.le]; field_simp [hS_pos.ne'])
    hX_int hcross_int
  have hcross_neg :
      (∫ x, ∑ i : ι, (x i - θ i) * (-c * u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) ∂μ) =
        -c * ∫ x, ∑ i : ι, (x i - θ i) * (u (x i) / Real.sqrt (∑ j : ι, u (x j) ^ 2)) ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hexp, integral_sum_sub_sq_pi_expMeasure hθ, hcross_neg, hcross_eq]; ring

/-- **Example 3 MLE quadratic risk (`main.tex:427`)**: for
`X ~ \bigotimes_{i=1}^d \mathrm{Exp}(\theta_i^{-1})` with mean `\theta_i > 0`,
`\mathcal{R}(\theta, \delta^0) = \sum_{i=1}^d \theta_i^2`. -/
theorem example_3_mle_risk {ι : Type*} [Fintype ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    quadRisk (Measure.pi fun i ↦ expMeasure (θ i)⁻¹) θ mleEstimator = ∑ i : ι, θ i ^ 2 := by
  rw [quadRisk_def]
  simpa [mleEstimator_apply] using integral_sum_sub_sq_pi_expMeasure hθ

/-- **Example 3 inverse-norm bound (`\eqref{ineq2}`, `main.tex:448–450`)**: in dimension
`2 ≤ |\iota|`, `\mathbf{E}_\theta[\|X\|^{-1}] \ge (\sqrt{2}\|\theta\|)^{-1}`. -/
theorem example_3_inv_norm_lower_bound {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    (Real.sqrt 2 * Real.sqrt (∑ i : ι, θ i ^ 2))⁻¹ ≤
      ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) := by
  simpa only [canonNormSq_apply, id_eq] using
    integral_sum_sq_rpow_neg_half_ge_pi_expMeasure hcard hθ

/-- **Example 3 radial weight lower bound**: for `2 ≤ |\iota|` and
`\theta \in [\theta_{\min}, \theta_{\max}]^\iota` (`0 < \theta_{\min}`),
`\mathbf{E}_\theta[\mathrm{scaleExpRadialWeight}(\theta, X)]` is bounded below by a strictly
positive constant depending only on `|\iota|`, `\theta_{\min}`, and `\theta_{\max}`. -/
theorem example_3_radial_weight_lower_bound {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {θ : ι → ℝ} {θ_min θ_max : ℝ} (hθ_min : 0 < θ_min)
    (hθ_box : ∀ i, θ i ∈ Icc θ_min θ_max) :
    let d : ℝ := Fintype.card ι
    let a_rad : ℝ := (d * θ_min * (θ_min / (Real.sqrt d * (2 * θ_max))) *
      (((d - 1) * θ_min ^ 2) / (d * (2 * θ_max) ^ 2))) *
        (Real.exp (-1) - Real.exp (-2)) ^ Fintype.card ι
    0 < a_rad ∧
      a_rad ≤ ∫ x : ι → ℝ, scaleExpRadialWeight θ x
        ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) := by
  classical
  dsimp only
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  inhabit ι
  have hθ : ∀ i, 0 < θ i := fun i ↦ lt_of_lt_of_le hθ_min (hθ_box i).1
  have hmin_le : θ_min ≤ θ_max := (hθ_box default).1.trans (hθ_box default).2
  have hθ_max : 0 < θ_max := hθ_min.trans_le hmin_le
  have hd : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard
  have hd_pos : (0 : ℝ) < Fintype.card ι := by linarith
  have hd1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hexp_pos : 0 < Real.exp (-1) - Real.exp (-2) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) :=
    fun j ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hθ j))
  let μ := Measure.pi fun i ↦ expMeasure (θ i)⁻¹
  let d : ℝ := Fintype.card ι
  let M : ℝ := d * θ_min * (θ_min / (Real.sqrt d * (2 * θ_max))) *
    (((d - 1) * θ_min ^ 2) / (d * (2 * θ_max) ^ 2))
  let E : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι ↦ Icc θ_min (2 * θ_max))
  have hint_w : Integrable (scaleExpRadialWeight θ) μ := by
    refine Integrable.of_bound
      (by unfold scaleExpRadialWeight; measurability : Measurable _).aestronglyMeasurable
      (∑ i : ι, θ i) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, scaleExpRadialWeight_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_pos (hθ i)]
    exact (mul_le_of_le_one_right (mul_nonneg (hθ i).le (abs_nonneg _))
      (by simpa using abs_one_sub_sq_div_sum_sq_add_le x le_rfl i)).trans
      (mul_le_of_le_one_right (hθ i).le (by simpa using abs_div_sqrt_sum_sq_add_le x le_rfl i))
  have hE_le : M * μ.real E ≤ ∫ x, scaleExpRadialWeight θ x ∂μ := by
    have hconst : ∫ _ in E, M ∂μ = M * μ.real E := by simp [Measure.real, smul_eq_mul, mul_comm]
    refine (hconst.symm.trans_le (integral_mono_ae (integrableOn_const (hs := measure_ne_top μ E))
      hint_w.integrableOn ?_)).trans (setIntegral_le_integral hint_w ?_)
    · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)] with x hxE
      have hx := Set.mem_univ_pi.mp hxE
      have hx_pos (i : ι) : 0 < x i := lt_of_lt_of_le hθ_min (hx i).1
      have hS_pos : 0 < ∑ j : ι, x j ^ 2 :=
        Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (hx_pos j)) Finset.univ_nonempty
      have hsq_j (j : ι) : x j ^ 2 ≤ (2 * θ_max) ^ 2 := by
        rw [sq_le_sq, abs_of_pos (hx_pos j), abs_of_pos (by positivity : 0 < 2 * θ_max)]
        exact (hx j).2
      have hS_le : ∑ j : ι, x j ^ 2 ≤ d * (2 * θ_max) ^ 2 := by
        calc ∑ j : ι, x j ^ 2 ≤ ∑ _ : ι, (2 * θ_max) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hsq_j j
          _ = d * (2 * θ_max) ^ 2 := by simp [d]
      have hR_le : Real.sqrt (∑ j : ι, x j ^ 2) ≤ Real.sqrt d * (2 * θ_max) :=
        (Real.sqrt_le_sqrt hS_le).trans_eq
          (by rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq (by positivity)])
      rw [scaleExpRadialWeight_apply, show M = ∑ _ : ι, θ_min *
          (θ_min / (Real.sqrt d * (2 * θ_max))) * (((d - 1) * θ_min ^ 2) / (d * (2 * θ_max) ^ 2))
          by simp [M, d]; ring]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have ht1 : θ_min / (Real.sqrt d * (2 * θ_max)) ≤ x i / Real.sqrt (∑ j : ι, x j ^ 2) :=
        div_le_div₀ (hx_pos i).le (hx i).1 (by positivity) hR_le
      have herase_ge : (d - 1) * θ_min ^ 2 ≤ ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
        calc (d - 1) * θ_min ^ 2 = ∑ _ ∈ Finset.univ.erase i, θ_min ^ 2 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i),
                Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), d]
          _ ≤ ∑ j ∈ Finset.univ.erase i, x j ^ 2 := Finset.sum_le_sum fun j _ ↦ sq_le_sq.mpr (by
              rw [abs_of_pos hθ_min, abs_of_pos (hx_pos j)]; exact (hx j).1)
      have ht2 : ((d - 1) * θ_min ^ 2) / (d * (2 * θ_max) ^ 2) ≤
          1 - x i ^ 2 / ∑ j : ι, x j ^ 2 := by
        rw [show 1 - x i ^ 2 / ∑ j : ι, x j ^ 2 =
            (∑ j ∈ Finset.univ.erase i, x j ^ 2) / ∑ j : ι, x j ^ 2 by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          field_simp [hS_pos.ne']; ring]
        exact div_le_div₀ (by positivity) herase_ge hS_pos hS_le
      exact mul_le_mul (mul_le_mul (hθ_box i).1 ht1 (by positivity) (hθ i).le) ht2
        (div_nonneg (mul_nonneg hd1_pos.le (sq_nonneg _)) (mul_nonneg hd_pos.le (sq_nonneg _)))
        (mul_nonneg (hθ i).le (div_nonneg (hx_pos i).le (Real.sqrt_nonneg _)))
    · filter_upwards [ae_pos_pi_expMeasure hθ] with x hx
      exact (scaleExpRadialWeight_pos hcard hθ hx).le
  have hterm (i : ι) :
      Real.exp (-1) - Real.exp (-2) ≤ (expMeasure (θ i)⁻¹).real (Icc θ_min (2 * θ_max)) := by
    have : NullSingletonClass (expMeasure (θ i)⁻¹) := nullSingletonClass_expMeasure (θ i)⁻¹
    rw [Measure.real, measure_congr Ioc_ae_eq_Icc.symm,
      show Ioc θ_min (2 * θ_max) = Ioi θ_min \ Ioi (2 * θ_max) by ext t; simp,
      measure_sdiff (Set.Ioi_subset_Ioi (by linarith)) measurableSet_Ioi.nullMeasurableSet
        (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (Set.Ioi_subset_Ioi (by linarith)))
        (measure_ne_top _ _),
      ← Measure.real, ← Measure.real,
      measureReal_Ioi_expMeasure (inv_pos.mpr (hθ i)) θ_min,
      measureReal_Ioi_expMeasure (inv_pos.mpr (hθ i)) (2 * θ_max),
      ite_eq_left_iff.mpr fun h ↦ absurd hθ_min.le h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by positivity : 0 ≤ 2 * θ_max) h]
    have h1 : (-1 : ℝ) ≤ -((θ i)⁻¹ * θ_min) := by
      have := (mul_le_mul_of_nonneg_right (inv_anti₀ hθ_min (hθ_box i).1) hθ_min.le).trans_eq
        (inv_mul_cancel₀ hθ_min.ne'); linarith
    have h2 : -((θ i)⁻¹ * (2 * θ_max)) ≤ -2 := by
      have := (show (2 : ℝ) = θ_max⁻¹ * (2 * θ_max) by field_simp [hθ_max.ne']).trans_le
        (mul_le_mul_of_nonneg_right (inv_anti₀ (hθ i) (hθ_box i).2) (by positivity)); linarith
    exact sub_le_sub (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr h2)
  have hvol_E : (Real.exp (-1) - Real.exp (-2)) ^ Fintype.card ι ≤ μ.real E := by
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀
      (fun _ _ ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))) (fun i _ ↦ hterm i)
  have hM_nn : 0 ≤ M := by positivity
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left hvol_E hM_nn).trans hE_le⟩

/-- **Corollary 3.5 (a) (`main.tex:461`, `\eqref{risk3}`)**: in dimension `2 ≤ |\iota|` with
`\theta_i > 0`, the exact quadratic risk of `expRadialShrinkageEstimator c` is
`\mathcal{R}(\theta, \delta_3) = \|\theta\|^2 + c^2 - 2 c \mathbf{E}_\theta[W(\theta, X)]`,
where `W(\theta, X) = \mathrm{scaleExpRadialWeight}(\theta, X)`. -/
theorem corollary_3_5_a {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (c : ℝ) :
    quadRisk (Measure.pi fun i ↦ expMeasure (θ i)⁻¹) θ (expRadialShrinkageEstimator c) =
      (∑ i : ι, θ i ^ 2) + c ^ 2 - 2 * c *
        ∫ x : ι → ℝ, scaleExpRadialWeight θ x ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : ∀ i, IsProbabilityMeasure (expMeasure (θ i)⁻¹) :=
    fun i ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hθ i))
  have hae_R : ∀ᵐ x ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹),
      0 < Real.sqrt (∑ j : ι, x j ^ 2) := by
    filter_upwards [ae_pos_pi_expMeasure hθ] with x hx
    exact Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hx i)) Finset.univ_nonempty)
  rw [quadRisk_def]
  have hrew : (fun x : ι → ℝ ↦ ∑ i : ι, (expRadialShrinkageEstimator c x i - θ i) ^ 2) =
      fun x ↦ ∑ i : ι, (x i + (-c * x i / Real.sqrt (∑ j : ι, x j ^ 2)) - θ i) ^ 2 := by
    ext x; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [expRadialShrinkageEstimator_apply, canonNormSq_apply, id_eq]; ring
  rw [hrew]
  simpa [scaleExpRadialWeight] using integral_sum_sub_mul_div_sqrt_sum_sq_u hcard hθ c
    id (fun _ ↦ 1) measurable_id (fun _ _ ↦ differentiableAt_id) (fun t _ ↦ hasDerivAt_id t)
    hae_R
    (fun i ↦ by
      simpa [id_eq] using integrable_eval_pi_expMeasure hθ i
        (integrable_pow_expMeasure (inv_pos.mpr (hθ i)) 1))
    (integrable_const (1 : ℝ))
    (by
      filter_upwards [hae_R] with x hRp i; simp only [id_eq]; rw [mul_one, div_le_one hRp]
      calc |x i| = Real.sqrt (x i ^ 2) := (Real.sqrt_sq_eq_abs (x i)).symm
        _ ≤ Real.sqrt (∑ j : ι, x j ^ 2) := Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)))

/-- **Repaired Corollary 3.5 (b)**: on any nonempty positive coordinate box
`[\theta_{\min}, \theta_{\max}]^\iota` (`0 < \theta_{\min} \le \theta_{\max}`, `2 ≤ |\iota|`),
letting `a_{\mathrm{rad}} > 0` be the box lower bound on
`\mathbf{E}_\theta[\mathrm{scaleExpRadialWeight}(\theta, X)]`, `expRadialShrinkageEstimator c`
strictly dominates `mleEstimator` for every `0 < c < 2 a_{\mathrm{rad}}`. -/
theorem corollary_3_5_b_repaired {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {θ_min θ_max c : ℝ} (hθ_min : 0 < θ_min) (hθ_le : θ_min ≤ θ_max) (hc_pos : 0 < c)
    (hc_hi : let d : ℝ := Fintype.card ι
      c < 2 * ((d * θ_min * (θ_min / (Real.sqrt d * (2 * θ_max))) *
        (((d - 1) * θ_min ^ 2) / (d * (2 * θ_max) ^ 2))) *
          (Real.exp (-1) - Real.exp (-2)) ^ Fintype.card ι)) :
    (Set.Icc θ_min θ_max).Nonempty ∧
    DominatesUnderQuadRisk (fun θ ↦ Measure.pi fun i ↦ expMeasure (θ i)⁻¹)
      {θ : ι → ℝ | ∀ i, θ i ∈ Icc θ_min θ_max}
      (expRadialShrinkageEstimator c) mleEstimator := by
  dsimp only at hc_hi
  refine ⟨⟨θ_min, le_rfl, hθ_le⟩, ?_⟩
  rw [dominatesUnderQuadRisk_iff]
  intro θ hθ_box
  have hθ : ∀ i, 0 < θ i := fun i ↦ hθ_min.trans_le (hθ_box i).1
  rw [example_3_mle_risk hθ, corollary_3_5_a hcard hθ c]
  obtain ⟨_, hbox⟩ := example_3_radial_weight_lower_bound hcard hθ_min hθ_box
  nlinarith

/-- **Repaired Corollary 3.5 (c)**: on `[\theta_{\min}, \theta_{\max}]^\iota` (`0 < \theta_{\min}`,
`2 ≤ |\iota|`), `c_* = a_{\mathrm{rad}}` uniquely minimizes `c \mapsto c^2 - 2 c a_{\mathrm{rad}}`
and reduces quadratic risk below `\sum_{i \in \iota} \theta_i^2` by at least
`a_{\mathrm{rad}}^2`. -/
theorem corollary_3_5_c_repaired {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {θ_min θ_max : ℝ} (hθ_min : 0 < θ_min) (hθ_le : θ_min ≤ θ_max) :
    let d : ℝ := Fintype.card ι
    let a_rad : ℝ := (d * θ_min * (θ_min / (Real.sqrt d * (2 * θ_max))) *
      (((d - 1) * θ_min ^ 2) / (d * (2 * θ_max) ^ 2))) *
        (Real.exp (-1) - Real.exp (-2)) ^ Fintype.card ι
    (∀ c : ℝ, c ≠ a_rad → a_rad ^ 2 - 2 * a_rad * a_rad < c ^ 2 - 2 * c * a_rad) ∧
    ∀ θ : ι → ℝ, (∀ i, θ i ∈ Icc θ_min θ_max) →
      quadRisk (Measure.pi fun i ↦ expMeasure (θ i)⁻¹) θ (expRadialShrinkageEstimator a_rad) ≤
        (∑ i : ι, θ i ^ 2) - a_rad ^ 2 := by
  dsimp only
  have hθ_const : ∀ _ : ι, θ_min ∈ Icc θ_min θ_max := fun _ ↦ ⟨le_rfl, hθ_le⟩
  obtain ⟨_, _⟩ := example_3_radial_weight_lower_bound hcard hθ_min hθ_const
  set d : ℝ := (Fintype.card ι : ℝ)
  set a_rad : ℝ := (d * θ_min * (θ_min / (Real.sqrt d * (2 * θ_max))) *
    (((d - 1) * θ_min ^ 2) / (d * (2 * θ_max) ^ 2))) *
      (Real.exp (-1) - Real.exp (-2)) ^ Fintype.card ι
  refine ⟨fun c hc ↦ ?_, fun θ hθ_box ↦ ?_⟩
  · have hne_sub : c - a_rad ≠ 0 := sub_ne_zero.mpr hc
    have hsq : 0 < (c - a_rad) ^ 2 := sq_pos_of_ne_zero hne_sub
    linarith [show c ^ 2 - 2 * c * a_rad - (a_rad ^ 2 - 2 * a_rad * a_rad) =
      (c - a_rad) ^ 2 by ring]
  · have hθ : ∀ i, 0 < θ i := fun i ↦ hθ_min.trans_le (hθ_box i).1
    obtain ⟨_, ha_le⟩ := example_3_radial_weight_lower_bound hcard hθ_min hθ_box
    rw [corollary_3_5_a hcard hθ a_rad]
    nlinarith

/-- **Logarithmic shrinkage risk bound for scale-exponential observations**: when
`2 ≤ |\iota|`, `0 ≤ c`, and `\theta_{\min} \le \theta_i` (`0 < \theta_i`), shrinking along
`b(x) = \ln x` yields
`\mathcal{R}(\theta, \delta_{3,\log}) \le \|\theta\|^2 + c^2 - 2 c (|\iota| - 1) \theta_{\min}`
`\cdot \mathbf{E}_\theta[\|\ln X\|^{-1}]`. -/
theorem example_3_log_radial_risk_bound {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {θ_min : ℝ} (hθ_min : ∀ i, θ_min ≤ θ i)
    {c : ℝ} (hc : 0 ≤ c) :
    quadRisk (Measure.pi fun i ↦ expMeasure (θ i)⁻¹) θ (expLogShrinkageEstimator c) ≤
      (∑ i : ι, θ i ^ 2) + c ^ 2 - 2 * c * (((Fintype.card ι : ℝ) - 1) * θ_min) *
        ∫ x : ι → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
          ∂(Measure.pi fun i ↦ expMeasure (θ i)⁻¹) := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : ∀ j, IsProbabilityMeasure (expMeasure (θ j)⁻¹) :=
    fun j ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hθ j))
  let μ := Measure.pi fun i ↦ expMeasure (θ i)⁻¹
  have hae_pos : ∀ᵐ x ∂μ, ∀ i : ι, 0 < x i := ae_pos_pi_expMeasure hθ
  have hae_ne1 : ∀ᵐ x ∂μ, ∀ i : ι, x i ≠ 1 := by
    rw [Filter.eventually_all]; intro i
    have : NullSingletonClass (expMeasure (θ i)⁻¹) := nullSingletonClass_expMeasure (θ i)⁻¹
    exact (Measure.tendsto_eval_ae_ae (μ := fun j ↦ expMeasure (θ j)⁻¹)).eventually
      (compl_mem_ae_iff.mpr (measure_singleton 1))
  have hae_R : ∀ᵐ x ∂μ, 0 < Real.sqrt (∑ j : ι, Real.log (x j) ^ 2) := by
    filter_upwards [hae_pos, hae_ne1] with x hx h1
    exact Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ ↦
      sq_pos_of_ne_zero (Real.log_ne_zero_of_pos_of_ne_one (hx i) (h1 i))) Finset.univ_nonempty)
  have hinv_int :
      Integrable (fun x : ι → ℝ ↦ (∑ i : ι, Real.log (x i) ^ 2) ^ (-(1 / 2 : ℝ))) μ := by
    simpa [canonNormSq_apply] using
      integrable_rpow_neg_half_canonNormSq_pi_log_expMeasure hcard fun i ↦ inv_pos.mpr (hθ i)
  have hid_log := integral_sum_sub_mul_div_sqrt_sum_sq_u hcard hθ c
    Real.log Inv.inv Real.measurable_log (fun _ ht ↦ Real.differentiableAt_log ht.ne')
    (fun t ht ↦ Real.hasDerivAt_log ht.ne') hae_R
    (fun i ↦ (integrable_const (1 : ℝ)).congr (by
      filter_upwards [hae_pos] with x hx; exact (mul_inv_cancel₀ (hx i).ne').symm))
    hinv_int
    (by
      filter_upwards [hae_pos, hae_R] with x hx hRp i
      rw [mul_inv_cancel₀ (hx i).ne', abs_one, one_div, Real.sqrt_eq_rpow,
        ← Real.rpow_neg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)])
  let W_log : (ι → ℝ) → ℝ := fun x ↦
    (∑ i : ι, θ i * (1 - Real.log (x i) ^ 2 / ∑ j : ι, Real.log (x j) ^ 2)) *
      (∑ j : ι, Real.log (x j) ^ 2) ^ (-(1 / 2 : ℝ))
  have hW_eq : (∫ x, ∑ i : ι, θ i * (x i * (x i)⁻¹ / Real.sqrt (∑ j : ι, Real.log (x j) ^ 2)) *
        (1 - Real.log (x i) ^ 2 / ∑ j : ι, Real.log (x j) ^ 2) ∂μ) =
      ∫ x, W_log x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_pos, hae_R] with x hx hRp; dsimp only [W_log]
    rw [Real.rpow_neg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _), ← Real.sqrt_eq_rpow,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_inv_cancel₀ (hx i).ne']; ring
  have hW_int : Integrable W_log μ := (hinv_int.const_mul (∑ i : ι, θ i)).mono'
      (by unfold W_log; measurability : Measurable _).aestronglyMeasurable (by
        filter_upwards [hae_R] with x hRp; dsimp only [W_log]
        have hrp_nn : 0 ≤ (∑ j : ι, Real.log (x j) ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrp_nn]
        refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs
          (f := fun i : ι ↦ θ i * (1 - Real.log (x i) ^ 2 / ∑ j : ι, Real.log (x j) ^ 2))
          Finset.univ).trans (Finset.sum_le_sum fun i _ ↦ ?_)) hrp_nn
        rw [abs_mul, abs_of_pos (hθ i)]
        exact mul_le_of_le_one_right (hθ i).le
          (by simpa using abs_one_sub_sq_div_sum_sq_add_le (fun j ↦ Real.log (x j)) le_rfl i))
  have hW_ge : (((Fintype.card ι : ℝ) - 1) * θ_min) *
          ∫ x, (∑ i : ι, Real.log (x i) ^ 2) ^ (-(1 / 2 : ℝ)) ∂μ ≤
        ∫ x, W_log x ∂μ := by
    rw [← integral_const_mul]; refine integral_mono_ae (hinv_int.const_mul _) hW_int ?_
    filter_upwards [hae_R] with x hRp
    have hS_pos : 0 < ∑ j : ι, Real.log (x j) ^ 2 := sum_sq_pos_of_sqrt_pos hRp
    dsimp only [W_log]
    refine mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) _)
    have hsum_w : (∑ i : ι, (1 - Real.log (x i) ^ 2 / ∑ j : ι, Real.log (x j) ^ 2)) =
        (Fintype.card ι : ℝ) - 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, div_self hS_pos.ne']
    calc ((Fintype.card ι : ℝ) - 1) * θ_min
        = ∑ i : ι, θ_min * (1 - Real.log (x i) ^ 2 / ∑ j : ι, Real.log (x j) ^ 2) := by
          rw [← Finset.mul_sum, hsum_w]; ring
      _ ≤ ∑ i : ι, θ i * (1 - Real.log (x i) ^ 2 / ∑ j : ι, Real.log (x j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hθ_min i)
            (sub_nonneg.mpr (div_le_one_of_le₀
              (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Real.log (x j))) (Finset.mem_univ i))
              hS_pos.le))
  rw [quadRisk_def]
  have hrew : (fun x : ι → ℝ ↦ ∑ i : ι, (expLogShrinkageEstimator c x i - θ i) ^ 2) =
      fun x ↦ ∑ i : ι,
        (x i + (-c * Real.log (x i) / Real.sqrt (∑ j : ι, Real.log (x j) ^ 2)) - θ i) ^ 2 := by
    ext x; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [expLogShrinkageEstimator_apply, canonNormSq_apply]; ring
  rw [hrew, hid_log, hW_eq]; simp only [canonNormSq_apply]; nlinarith

end Papers.arxiv_2308_02641
