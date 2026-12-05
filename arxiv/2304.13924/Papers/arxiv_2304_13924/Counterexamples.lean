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

public import Papers.arxiv_2304_13924.NewsvendorModel
public import Papers.arxiv_2304_13924.WassersteinSensitivity
public import Papers.arxiv_2304_13924.NonconvexConvergence
public import Papers.arxiv_2304_13924.ConvexConvergence
public import Papers.arxiv_2304_13924.StronglyConvexConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Source Formalization-Note Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module provides:
1. Compiling counterexamples on genuine mathematical carriers satisfying all standing assumptions
   of `arXiv:2304.13924v1` for every item recorded under `## Formalization Notes` in
   `Papers/arxiv_2304_13924/README.md`.
2. Concrete intended-domain non-vacuity witnesses showing that the full hypothesis bundles of
   the main convergence theorems and newsvendor corollaries are jointly inhabited on
   non-degenerate decision-dependent problems.

## Main declarations

- `counterexample_profitSubgradQ_not_continuousAt`: discontinuity of the order-quantity subgradient
  at `q = d` whenever `s < p` (disproving equicontinuity claimed in `appendix.tex:60`).
- `counterexample_prop_converge_stationary_limit_cycle`,
  `counterexample_prop_converge_stationary_scale_invariant`: 2D limit-cycle counterexample for
  every `δ ∈ (0, 1/8]` refuting `prop::converge-stationary` (`analysis.tex:70-77`), plus scale
  invariance of `L₅ * S_Ω`.
- `counterexample_armijo_sigma_zero_oscillates`,
  `counterexample_armijo_x_lipschitz_only_insufficient`: counterexamples for
  `prop::converge-stationary-armijo` at `σ = 0` and under `x`-Lipschitzness without
  `v`-Lipschitzness.
- `counterexample_coro_price_only_missing_margin_factor`: counterexample to
  `coro::price-only-converge` without the factor `pStar - s`.
- `counterexample_strconv_hypotheses_unsatisfiable`, `counterexample_strconv_case2_impossible`,
  `counterexample_strconv_sqrt_step_false`: unsatisfiability of `A ≥ 2 B` with
  `4 B² η² - 2 A η + 1 = 0`, impossibility of Case 2, and falsity of the square-root step in
  `theo::strconv-dist-stable`.
- `counterexample_price_adj_grad_lip_formula_false`, `counterexample_price_adj_demand_lip_not_one`:
  constant discrepancies in `coro::price-adj-converge`.
- `witness_necessary_condition_optimality`, `witness_price_only_convergence`,
  `witness_price_adj_convergence`: intended-domain non-vacuity witnesses.

## Source correspondence

Corresponds to `## Formalization Notes` in `Papers/arxiv_2304_13924/README.md` and verifies joint
satisfiability of `theo::nece-cond`, `prop::converge-stationary-armijo`,
`coro::price-only-converge`, `theo::strconv-dist-stable`, `lem::stable-opt-distance`, and
`coro::price-adj-converge` in `arXiv:2304.13924v1`.

## Formalization notes

Documents and disproves the six compiled-source discrepancies catalogued in
`Papers/arxiv_2304_13924/README.md`.
-/

public section

open MeasureTheory Set Filter Finset BigOperators
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2304_13924

/-! ### 1. Discontinuity of `∂_q π(p, q, d)` at `q = d` (`appendix.tex:60`) -/

/-- Any selector `g_q : ℝ → ℝ` from the `q`-component of `profitSubgradSet c s p · d` is
discontinuous at `q = d` whenever `s < p`, refuting the equicontinuity claim in the proof of
Proposition `prop::grad-converge` (`appendix.tex:60`). -/
theorem counterexample_profitSubgradQ_not_continuousAt {c s p d : ℝ} (hsp : s < p)
    {g_q : ℝ → ℝ}
    (hsel : ∀ q, ∃ e ∈ Set.Icc (if d < q then (1 : ℝ) else 0) (if d ≤ q then (1 : ℝ) else 0),
      g_q q = (p - c) - (p - s) * e) :
    ¬ ContinuousAt g_q d := by
  intro hcont
  have hps : 0 < p - s := sub_pos.mpr hsp
  have hmem : Metric.ball (g_q d) ((p - s) / 2) ∈ 𝓝 (g_q d) :=
    Metric.ball_mem_nhds _ (by linarith)
  have hpre : g_q ⁻¹' Metric.ball (g_q d) ((p - s) / 2) ∈ 𝓝 d := hcont.preimage_mem_nhds hmem
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨r, hr_pos, hr⟩ := hpre
  have hlt_val : g_q (d - r / 2) = p - c := by
    obtain ⟨e, ⟨he0, he1⟩, hge⟩ := hsel (d - r / 2)
    have h1 : ¬ d < d - r / 2 := by linarith
    have h2 : ¬ d ≤ d - r / 2 := by linarith
    simp only [h1, h2, ↓reduceIte] at he0 he1
    have he : e = 0 := le_antisymm he1 he0
    rw [hge, he, mul_zero, sub_zero]
  have hgt_val : g_q (d + r / 2) = s - c := by
    obtain ⟨e, ⟨he0, he1⟩, hge⟩ := hsel (d + r / 2)
    have h1 : d < d + r / 2 := by linarith
    have h2 : d ≤ d + r / 2 := by linarith
    simp only [h1, h2, ↓reduceIte] at he0 he1
    have he : e = 1 := le_antisymm he1 he0
    rw [hge, he, mul_one]; ring
  have hball1 : d - r / 2 ∈ Metric.ball d r := by
    rw [Metric.mem_ball, Real.dist_eq, show (d - r / 2) - d = -(r / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  have hball2 : d + r / 2 ∈ Metric.ball d r := by
    rw [Metric.mem_ball, Real.dist_eq, show (d + r / 2) - d = r / 2 by ring,
      abs_of_pos (by linarith)]
    linarith
  have hd1 : |g_q (d - r / 2) - g_q d| < (p - s) / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hr hball1
  have hd2 : |g_q (d + r / 2) - g_q d| < (p - s) / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hr hball2
  rw [hlt_val] at hd1
  rw [hgt_val] at hd2
  have htri : |((p - c) - g_q d) - ((s - c) - g_q d)| ≤
      |(p - c) - g_q d| + |(s - c) - g_q d| := abs_sub _ _
  have hdiff : ((p - c) - g_q d) - ((s - c) - g_q d) = p - s := by ring
  rw [hdiff, abs_of_pos hps] at htri
  linarith

/-! ### 2. 2D Limit-Cycle Counterexample to `prop::converge-stationary` -/

/-- Scale invariance of `L₅ * S_Ω` under linear rescaling `v ↦ α * v` (`α > 0`): scaling the
domain `[0, δ]` by `α` multiplies the volume `S_Ω` by `α` and divides the transformed density
(and its `x`-gradient) by `α`, leaving the product `L₅ * S_Ω` unchanged. -/
theorem counterexample_prop_converge_stationary_scale_invariant {α δ L₅ : ℝ} (hα : 0 < α) :
    (α⁻¹ * L₅) * (α * δ) = L₅ * δ := by
  field_simp [ne_of_gt hα]

private noncomputable def lcPdf (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (v : ℝ) : ℝ :=
  δ⁻¹ - x 1 * Real.cos (2 * Real.pi * v / δ) + x 0 * Real.sin (2 * Real.pi * v / δ)

private noncomputable def lcLoss (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (v : ℝ) : ℝ :=
  (‖x‖ ^ 2 - 1) ^ 2 / 4 +
    x 0 * Real.cos (2 * Real.pi * v / δ) + x 1 * Real.sin (2 * Real.pi * v / δ)

private noncomputable def lcGradL (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (‖x‖ ^ 2 - 1) • x +
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * v / δ), Real.sin (2 * Real.pi * v / δ)]

private noncomputable def lcGradPdf (δ : ℝ) (v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (2 * Real.pi * v / δ), -Real.cos (2 * Real.pi * v / δ)]

private noncomputable def lcExpGrad (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (‖x‖ ^ 2 - 1) • x + (δ / 2) • WithLp.toLp 2 ![-x 1, x 0]

private lemma intervalIntegral_cos_two_pi_div {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in (0 : ℝ)..δ, Real.cos (2 * Real.pi * v / δ) = 0 := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) δ,
      HasDerivAt (fun t : ℝ ↦ (δ / (2 * Real.pi)) * Real.sin (2 * Real.pi * t / δ))
        (Real.cos (2 * Real.pi * v / δ)) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi / δ) * t) (2 * Real.pi / δ) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * Real.pi / δ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((2 * Real.pi / δ) * t))
        (Real.cos ((2 * Real.pi / δ) * v) * (2 * Real.pi / δ)) v := h1.sin
    have h3 := h2.const_mul (δ / (2 * Real.pi))
    convert h3 using 1
    · ext t; ring_nf
    · field_simp [ne_of_gt hδ, Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp [mul_div_cancel_right₀ _ (ne_of_gt hδ), Real.sin_two_pi]
  · exact (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 δ

private lemma intervalIntegral_sin_two_pi_div {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in (0 : ℝ)..δ, Real.sin (2 * Real.pi * v / δ) = 0 := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) δ,
      HasDerivAt (fun t : ℝ ↦ -(δ / (2 * Real.pi)) * Real.cos (2 * Real.pi * t / δ))
        (Real.sin (2 * Real.pi * v / δ)) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi / δ) * t) (2 * Real.pi / δ) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * Real.pi / δ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos ((2 * Real.pi / δ) * t))
        (-Real.sin ((2 * Real.pi / δ) * v) * (2 * Real.pi / δ)) v := h1.cos
    have h3 := h2.const_mul (-(δ / (2 * Real.pi)))
    convert h3 using 1
    · ext t; ring_nf
    · field_simp [ne_of_gt hδ, Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp [mul_div_cancel_right₀ _ (ne_of_gt hδ), Real.cos_two_pi]
  · exact (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable 0 δ

private lemma intervalIntegral_cos_sq_two_pi_div {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in (0 : ℝ)..δ, Real.cos (2 * Real.pi * v / δ) ^ 2 = δ / 2 := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) δ,
      HasDerivAt (fun t : ℝ ↦ t / 2 + (δ / (8 * Real.pi)) * Real.sin (4 * Real.pi * t / δ))
        (Real.cos (2 * Real.pi * v / δ) ^ 2) v := by
    intro v _
    have hlin : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) v := by
      simpa using (hasDerivAt_id v).div_const 2
    have harg : HasDerivAt (fun t : ℝ ↦ (4 * Real.pi / δ) * t) (4 * Real.pi / δ) v := by
      simpa using (hasDerivAt_id v).const_mul (4 * Real.pi / δ)
    have hsin := (harg.sin).const_mul (δ / (8 * Real.pi))
    have hadd := hlin.add hsin
    convert hadd using 1
    · ext t; simp only [Pi.add_apply]; ring_nf
    · have hcos2 : Real.cos (2 * Real.pi * v / δ) ^ 2 =
          (1 + Real.cos (2 * (2 * Real.pi * v / δ))) / 2 := by
        rw [Real.cos_two_mul]; ring
      rw [hcos2]
      have harg_eq : 4 * Real.pi / δ * v = 2 * (2 * Real.pi * v / δ) := by ring
      rw [harg_eq]
      field_simp [ne_of_gt hδ, Real.pi_ne_zero]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have h4pi : 4 * Real.pi * δ / δ = 2 * (2 * Real.pi) := by
      field_simp [ne_of_gt hδ]; ring
    simp [h4pi, Real.sin_two_mul]
  · exact ((Real.continuous_cos.comp (by fun_prop)).pow 2).intervalIntegrable 0 δ

private lemma intervalIntegral_sin_sq_two_pi_div {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in (0 : ℝ)..δ, Real.sin (2 * Real.pi * v / δ) ^ 2 = δ / 2 := by
  have hsum : ∫ v in (0 : ℝ)..δ, (Real.cos (2 * Real.pi * v / δ) ^ 2 +
      Real.sin (2 * Real.pi * v / δ) ^ 2) = δ := by
    have h1 : ∀ v, Real.cos (2 * Real.pi * v / δ) ^ 2 +
        Real.sin (2 * Real.pi * v / δ) ^ 2 = 1 := fun v ↦ by
      rw [add_comm, Real.sin_sq_add_cos_sq]
    simp [h1]
  have hcos_int : IntervalIntegrable (fun v : ℝ ↦ Real.cos (2 * Real.pi * v / δ) ^ 2)
      volume 0 δ :=
    ((Real.continuous_cos.comp (by fun_prop : Continuous fun v : ℝ ↦ 2 * Real.pi * v / δ)).pow 2)
      |>.intervalIntegrable 0 δ
  have hsin_int : IntervalIntegrable (fun v : ℝ ↦ Real.sin (2 * Real.pi * v / δ) ^ 2)
      volume 0 δ :=
    ((Real.continuous_sin.comp (by fun_prop : Continuous fun v : ℝ ↦ 2 * Real.pi * v / δ)).pow 2)
      |>.intervalIntegrable 0 δ
  have hadd := intervalIntegral.integral_add hcos_int hsin_int
  rw [intervalIntegral_cos_sq_two_pi_div hδ] at hadd
  linarith

private lemma intervalIntegral_cos_mul_sin_two_pi_div {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in (0 : ℝ)..δ, Real.cos (2 * Real.pi * v / δ) * Real.sin (2 * Real.pi * v / δ) = 0 := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) δ,
      HasDerivAt (fun t : ℝ ↦ (δ / (4 * Real.pi)) * Real.sin (2 * Real.pi * t / δ) ^ 2)
        (Real.cos (2 * Real.pi * v / δ) * Real.sin (2 * Real.pi * v / δ)) v := by
    intro v _
    have harg : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi / δ) * t) (2 * Real.pi / δ) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * Real.pi / δ)
    have hpow := (harg.sin).pow 2
    have hmul := hpow.const_mul (δ / (4 * Real.pi))
    convert hmul using 1
    · ext t; simp only [Pi.pow_apply]; ring_nf
    · field_simp [ne_of_gt hδ, Real.pi_ne_zero]; ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp [mul_div_cancel_right₀ _ (ne_of_gt hδ), Real.sin_two_pi]
  · exact ((Real.continuous_cos.comp (by fun_prop)).mul
      (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable 0 δ

private lemma lcPdf_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 8)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 2) (v : ℝ) :
    0 < lcPdf δ x v := by
  have hx0 : |x 0| ≤ 2 := (PiLp.norm_apply_le x 0).trans hx
  have hx1 : |x 1| ≤ 2 := (PiLp.norm_apply_le x 1).trans hx
  have hcos : |Real.cos (2 * Real.pi * v / δ)| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin (2 * Real.pi * v / δ)| ≤ 1 := Real.abs_sin_le_one _
  have h1 : |x 1 * Real.cos (2 * Real.pi * v / δ)| ≤ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 1), abs_nonneg (Real.cos (2 * Real.pi * v / δ))]
  have h2 : |x 0 * Real.sin (2 * Real.pi * v / δ)| ≤ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (Real.sin (2 * Real.pi * v / δ))]
  have hinv : (8 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ₀]; linarith
  simp only [lcPdf]
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

private lemma lcPdf_integral_one {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ v in (0 : ℝ)..δ, lcPdf δ x v = 1 := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ δ⁻¹) volume 0 δ := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun v : ℝ ↦ x 1 * Real.cos (2 * Real.pi * v / δ)) volume 0 δ :=
    (continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable 0 δ
  have h3 : IntervalIntegrable (fun v : ℝ ↦ x 0 * Real.sin (2 * Real.pi * v / δ)) volume 0 δ :=
    (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable 0 δ
  change ∫ v in (0 : ℝ)..δ, ((δ⁻¹ - x 1 * Real.cos (2 * Real.pi * v / δ)) +
      x 0 * Real.sin (2 * Real.pi * v / δ)) = 1
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_inv_cancel₀ (ne_of_gt hδ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_two_pi_div hδ, intervalIntegral_sin_two_pi_div hδ]
  ring

private lemma lcExpGrad_eq_integral {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ v in Set.Ioc (0 : ℝ) δ, lcPdf δ x v • lcGradL δ x v = lcExpGrad δ x := by
  have hIoc : ∀ f : ℝ → ℝ, ∫ v in Set.Ioc (0 : ℝ) δ, f v = ∫ v in (0 : ℝ)..δ, f v := fun f ↦ by
    rw [intervalIntegral.integral_of_le (le_of_lt hδ)]
  have hint : IntegrableOn (fun v ↦ lcPdf δ x v • lcGradL δ x v) (Set.Ioc 0 δ) volume := by
    have hcont : Continuous (fun v ↦ lcPdf δ x v • lcGradL δ x v) := by
      unfold lcPdf lcGradL
      fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  ext i
  change (EuclideanSpace.proj (𝕜 := ℝ) i)
      (∫ v in Set.Ioc (0 : ℝ) δ, lcPdf δ x v • lcGradL δ x v) = (lcExpGrad δ x).ofLp i
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint]
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
  rw [hIoc]
  fin_cases i
  · change ∫ v in (0 : ℝ)..δ, lcPdf δ x v * (lcGradL δ x v) 0 = (lcExpGrad δ x) 0
    have hrew : ∀ v, lcPdf δ x v * (lcGradL δ x v) 0 =
        lcPdf δ x v * ((‖x‖ ^ 2 - 1) * x 0) +
          (δ⁻¹ * Real.cos (2 * Real.pi * v / δ) -
            x 1 * Real.cos (2 * Real.pi * v / δ) ^ 2 +
            x 0 * (Real.cos (2 * Real.pi * v / δ) * Real.sin (2 * Real.pi * v / δ))) := fun v ↦ by
      simp only [lcGradL, lcPdf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      ring
    simp_rw [hrew]
    have ha : IntervalIntegrable (fun v ↦ lcPdf δ x v * ((‖x‖ ^ 2 - 1) * x 0)) volume 0 δ :=
      ((by unfold lcPdf; fun_prop : Continuous _).intervalIntegrable 0 δ)
    have hb1 : IntervalIntegrable (fun v ↦ δ⁻¹ * Real.cos (2 * Real.pi * v / δ)) volume 0 δ :=
      (continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable 0 δ
    have hb2 : IntervalIntegrable (fun v ↦ x 1 * Real.cos (2 * Real.pi * v / δ) ^ 2) volume 0 δ :=
      (continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).pow 2)).intervalIntegrable 0 δ
    have hb3 : IntervalIntegrable (fun v ↦ x 0 * (Real.cos (2 * Real.pi * v / δ) *
        Real.sin (2 * Real.pi * v / δ))) volume 0 δ :=
      (continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_sin.comp (by fun_prop)))).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_add ha ((hb1.sub hb2).add hb3),
      intervalIntegral.integral_add (hb1.sub hb2) hb3,
      intervalIntegral.integral_sub hb1 hb2,
      intervalIntegral.integral_mul_const, lcPdf_integral_one hδ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral_cos_two_pi_div hδ, intervalIntegral_cos_sq_two_pi_div hδ,
      intervalIntegral_cos_mul_sin_two_pi_div hδ]
    simp only [lcExpGrad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  · change ∫ v in (0 : ℝ)..δ, lcPdf δ x v * (lcGradL δ x v) 1 = (lcExpGrad δ x) 1
    have hrew : ∀ v, lcPdf δ x v * (lcGradL δ x v) 1 =
        lcPdf δ x v * ((‖x‖ ^ 2 - 1) * x 1) +
          (δ⁻¹ * Real.sin (2 * Real.pi * v / δ) -
            x 1 * (Real.cos (2 * Real.pi * v / δ) * Real.sin (2 * Real.pi * v / δ)) +
            x 0 * Real.sin (2 * Real.pi * v / δ) ^ 2) := fun v ↦ by
      simp only [lcGradL, lcPdf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    simp_rw [hrew]
    have ha : IntervalIntegrable (fun v ↦ lcPdf δ x v * ((‖x‖ ^ 2 - 1) * x 1)) volume 0 δ :=
      ((by unfold lcPdf; fun_prop : Continuous _).intervalIntegrable 0 δ)
    have hb1 : IntervalIntegrable (fun v ↦ δ⁻¹ * Real.sin (2 * Real.pi * v / δ)) volume 0 δ :=
      (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable 0 δ
    have hb2 : IntervalIntegrable (fun v ↦ x 1 * (Real.cos (2 * Real.pi * v / δ) *
        Real.sin (2 * Real.pi * v / δ))) volume 0 δ :=
      (continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_sin.comp (by fun_prop)))).intervalIntegrable 0 δ
    have hb3 : IntervalIntegrable (fun v ↦ x 0 * Real.sin (2 * Real.pi * v / δ) ^ 2) volume 0 δ :=
      (continuous_const.mul ((Real.continuous_sin.comp (by fun_prop)).pow 2)).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_add ha ((hb1.sub hb2).add hb3),
      intervalIntegral.integral_add (hb1.sub hb2) hb3,
      intervalIntegral.integral_sub hb1 hb2,
      intervalIntegral.integral_mul_const, lcPdf_integral_one hδ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral_sin_two_pi_div hδ, intervalIntegral_cos_mul_sin_two_pi_div hδ,
      intervalIntegral_sin_sq_two_pi_div hδ]
    simp only [lcExpGrad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

private lemma lc_step_norm_sq {δ η : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - η • lcExpGrad δ x‖ ^ 2 =
      ((1 - η * (‖x‖ ^ 2 - 1)) ^ 2 + (η * δ / 2) ^ 2) * ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, lcExpGrad,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma lc_annulus_step {δ η : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 8)
    (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 8)
    {x : EuclideanSpace ℝ (Fin 2)} (hlo : 1 ≤ ‖x‖ ^ 2) (hhi : ‖x‖ ^ 2 ≤ 2) :
    1 ≤ ‖x - η • lcExpGrad δ x‖ ^ 2 ∧ ‖x - η • lcExpGrad δ x‖ ^ 2 ≤ 2 := by
  rw [lc_step_norm_sq]
  set u := ‖x‖ ^ 2
  constructor
  · have hpoly : 1 ≤ (1 - η * (u - 1)) ^ 2 * u := by
      have hfactor : (1 - η * (u - 1)) ^ 2 * u - 1 =
          (u - 1) * (1 - 2 * η * u + η ^ 2 * u * (u - 1)) := by ring
      have hpos : 0 ≤ 1 - 2 * η * u + η ^ 2 * u * (u - 1) := by
        have : 2 * η * u ≤ 1 / 2 := by nlinarith
        nlinarith [sq_nonneg η]
      nlinarith
    have hsq : 0 ≤ (η * δ / 2) ^ 2 * u := by positivity
    nlinarith
  · rcases le_or_gt u (3 / 2) with hu | hu
    · have h1 : (1 - η * (u - 1)) ^ 2 ≤ 1 := by
        have ha : 0 ≤ η * (u - 1) := mul_nonneg (le_of_lt hη₀) (by linarith)
        have hb : η * (u - 1) ≤ 1 := by nlinarith
        nlinarith
      have hprod : η * δ / 2 ≤ 1 / 2 := by nlinarith
      have hprod0 : 0 ≤ η * δ / 2 := by positivity
      have h2 : (η * δ / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    · have h1 : 1 - η * (u - 1) ≤ 1 - η / 2 := by nlinarith
      have h1pos : 0 ≤ 1 - η * (u - 1) := by nlinarith
      have hsq1 : (1 - η * (u - 1)) ^ 2 ≤ (1 - η / 2) ^ 2 := by nlinarith
      have hprod : η * δ / 2 ≤ η / 2 := by nlinarith
      have hprod0 : 0 ≤ η * δ / 2 := by positivity
      have hsq2 : (η * δ / 2) ^ 2 ≤ η ^ 2 / 4 := by nlinarith
      have hlt : (1 - η / 2) ^ 2 + η ^ 2 / 4 ≤ 1 := by nlinarith
      nlinarith

private lemma lcLoss_hasFDerivAt (δ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    HasFDerivAt (fun y ↦ lcLoss δ y v) (innerSL ℝ (lcGradL δ u v)) u := by
  have hnorm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • u)) u := by
    have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
    convert h using 1
    · ext y; exact (real_inner_self_eq_norm_sq y).symm
    · ext w
      simp [real_inner_comm]
      ring
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1)
      (innerSL ℝ ((2 : ℝ) • u)) u := hnorm_sq.sub_const 1
  have hquart : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 - 1) ^ 2 / 4)
      (innerSL ℝ ((‖u‖ ^ 2 - 1) • u)) u := by
    have hp := (hsub.pow 2).mul_const (4 : ℝ)⁻¹
    convert hp using 1
    · ext y; rw [div_eq_mul_inv]
    · ext w
      simp
      ring
  have hlin0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      y 0 * Real.cos (2 * Real.pi * v / δ))
      (Real.cos (2 * Real.pi * v / δ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) u := by
    simpa [smul_eq_mul, mul_comm] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).mul_const
        (Real.cos (2 * Real.pi * v / δ))
  have hlin1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      y 1 * Real.sin (2 * Real.pi * v / δ))
      (Real.sin (2 * Real.pi * v / δ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
    simpa [smul_eq_mul, mul_comm] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)).mul_const
        (Real.sin (2 * Real.pi * v / δ))
  have hsum := (hquart.add hlin0).add hlin1
  convert hsum using 1
  · ext y
    simp only [lcLoss, Pi.add_apply]
  · ext w
    simp [lcGradL, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    ring

private lemma lcPdf_hasFDerivAt (δ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    HasFDerivAt (fun y ↦ lcPdf δ y v) (innerSL ℝ (lcGradPdf δ v)) u := by
  have hlin1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      δ⁻¹ - y 1 * Real.cos (2 * Real.pi * v / δ))
      (-(Real.cos (2 * Real.pi * v / δ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) u := by
    have h := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)).mul_const
      (Real.cos (2 * Real.pi * v / δ))).const_sub δ⁻¹
    convert h using 1
    ext w; simp [mul_comm]
  have hlin0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      y 0 * Real.sin (2 * Real.pi * v / δ))
      (Real.sin (2 * Real.pi * v / δ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) u := by
    simpa [smul_eq_mul, mul_comm] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).mul_const
        (Real.sin (2 * Real.pi * v / δ))
  have hsum := hlin1.add hlin0
  convert hsum using 1
  · ext y
    simp only [lcPdf, Pi.add_apply]
  · ext w
    simp [lcGradPdf, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    ring

private lemma lcLoss_contDiff (δ v : ℝ) :
    ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ lcLoss δ u v) := by
  have hnorm_sq : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2) := by
    have h : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, u⟫_ℝ) :=
      contDiff_id.inner ℝ contDiff_id
    simpa [real_inner_self_eq_norm_sq] using h
  have hq : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (‖u‖ ^ 2 - 1) ^ 2 / 4) :=
    ((hnorm_sq.sub contDiff_const).pow 2).div_const 4
  have h0 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦
      u 0 * Real.cos (2 * Real.pi * v / δ)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul contDiff_const
  have h1 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦
      u 1 * Real.sin (2 * Real.pi * v / δ)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).mul contDiff_const
  exact (hq.add h0).add h1

private lemma lcLoss_lip_x {δ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    (hu₂ : u₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) (v : ℝ) :
    |lcLoss δ u₁ v - lcLoss δ u₂ v| ≤ 7 * ‖u₁ - u₂‖ := by
  have hgrad_bd : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      ‖innerSL ℝ (lcGradL δ u v)‖ ≤ (7 : ℝ) := by
    intro u hu
    rw [innerSL_apply_norm]
    have hu2 : ‖u‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hq : |‖u‖ ^ 2 - 1| ≤ 3 := by
      have hsq : ‖u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u]
      exact abs_le.mpr ⟨by linarith [sq_nonneg ‖u‖], by linarith⟩
    have htrig : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * v / δ),
        Real.sin (2 * Real.pi * v / δ)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * v / δ),
          Real.sin (2 * Real.pi * v / δ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Real.cos_sq_add_sin_sq _
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * v / δ),
        Real.sin (2 * Real.pi * v / δ)] : EuclideanSpace ℝ (Fin 2))]
    have h1 : ‖(‖u‖ ^ 2 - 1) • u‖ ≤ 6 := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg (‖u‖ ^ 2 - 1), norm_nonneg u]
    calc ‖lcGradL δ u v‖
        ≤ ‖(‖u‖ ^ 2 - 1) • u‖ + ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * v / δ),
            Real.sin (2 * Real.pi * v / δ)] : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
      _ ≤ 7 := by linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ ↦ (lcLoss_hasFDerivAt δ u v).hasFDerivWithinAt) hgrad_bd
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) hu₂ hu₁
  simpa [Real.norm_eq_abs, norm_sub_rev] using hmvt

private lemma lcGradL_lip_x {δ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    (hu₂ : u₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) (v : ℝ) :
    ‖lcGradL δ u₁ v - lcGradL δ u₂ v‖ ≤ 11 * ‖u₁ - u₂‖ := by
  have h1 : ‖u₁‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
  have h2 : ‖u₂‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₂
  have hdiff : lcGradL δ u₁ v - lcGradL δ u₂ v =
      (‖u₁‖ ^ 2 - 1) • (u₁ - u₂) + (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) • u₂ := by
    simp only [lcGradL]
    ext i
    simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdiff]
  have hA : |‖u₁‖ ^ 2 - 1| ≤ 3 := by
    have hsq : ‖u₁‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u₁]
    exact abs_le.mpr ⟨by linarith [sq_nonneg ‖u₁‖], by linarith⟩
  have hB : |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2| ≤ 4 * ‖u₁ - u₂‖ := by
    rw [show ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2 = (‖u₁‖ + ‖u₂‖) * (‖u₁‖ - ‖u₂‖) by ring, abs_mul]
    have hsum : |‖u₁‖ + ‖u₂‖| ≤ 4 := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg u₁) (norm_nonneg u₂))]
      linarith
    have hsub : |‖u₁‖ - ‖u₂‖| ≤ ‖u₁ - u₂‖ := abs_norm_sub_norm_le u₁ u₂
    exact mul_le_mul hsum hsub (abs_nonneg _) (by positivity)
  have ht1 : ‖(‖u₁‖ ^ 2 - 1) • (u₁ - u₂)‖ ≤ 3 * ‖u₁ - u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have ht2 : ‖(‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) • u₂‖ ≤ 8 * ‖u₁ - u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2| * ‖u₂‖
        ≤ (4 * ‖u₁ - u₂‖) * 2 := mul_le_mul hB h2 (norm_nonneg u₂) (by positivity)
      _ = 8 * ‖u₁ - u₂‖ := by ring
  exact (norm_add_le _ _).trans (by linarith)

private lemma lc_switch_int {δ : ℝ} (hδ₀ : 0 < δ) (u : EuclideanSpace ℝ (Fin 2)) :
    let ν : Measure ℝ := volume.restrict (Set.Ioc 0 δ)
    HasFDerivAt (fun z ↦ ∫ v, lcLoss δ z v * lcPdf δ z v ∂ν)
      (innerSL ℝ ((∫ v, lcPdf δ u v • lcGradL δ u v ∂ν) +
        (∫ v, lcLoss δ u v • lcGradPdf δ v ∂ν))) u := by
  intro ν
  let R : ℝ := ‖u‖ + 1
  let B : ℝ := (δ⁻¹ + 2 * R) * ((R ^ 2 + 1) * R + 1) + ((R ^ 2 + 1) ^ 2 / 4 + 2 * R) * 1
  have hfin : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hcont_prod : ∀ z, Continuous (fun v ↦ lcLoss δ z v * lcPdf δ z v) := fun z ↦ by
    unfold lcLoss lcPdf; fun_prop
  have hcont_term1 : Continuous (fun v ↦ lcPdf δ u v • lcGradL δ u v) := by
    unfold lcPdf lcGradL; fun_prop
  have hcont_term2 : Continuous (fun v ↦ lcLoss δ u v • lcGradPdf δ v) := by
    unfold lcLoss lcGradPdf; fun_prop
  refine hasFDerivAt_integral_mul_pdf
    (ν := ν) (l := lcLoss δ) (pdf := lcPdf δ) (gradL := lcGradL δ)
    (gradPdf := fun _ v ↦ lcGradPdf δ v) (bound := fun _ ↦ B) (x₀ := u) (δ := 1) one_pos ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun z ↦ (hcont_prod z).aestronglyMeasurable
  · exact (hcont_prod u).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · exact hcont_term1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · exact hcont_term2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · refine Eventually.of_forall fun v z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ R := by
      have hsub := (Metric.mem_ball.mp hz).le
      calc ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by simpa [sub_add_cancel] using norm_add_le (z - u) u
        _ ≤ 1 + ‖u‖ := by linarith [dist_eq_norm z u]
        _ = R := by ring
    have hz0 : |z 0| ≤ R := (PiLp.norm_apply_le z 0).trans hz_norm
    have hz1 : |z 1| ≤ R := (PiLp.norm_apply_le z 1).trans hz_norm
    have hzsq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
    have hpdf_b : |lcPdf δ z v| ≤ δ⁻¹ + 2 * R := by
      have h1 : |z 1 * Real.cos (2 * Real.pi * v / δ)| ≤ R := by
        rw [abs_mul]
        nlinarith [abs_nonneg (z 1), Real.abs_cos_le_one (2 * Real.pi * v / δ),
          abs_nonneg (Real.cos (2 * Real.pi * v / δ))]
      have h2 : |z 0 * Real.sin (2 * Real.pi * v / δ)| ≤ R := by
        rw [abs_mul]
        nlinarith [abs_nonneg (z 0), Real.abs_sin_le_one (2 * Real.pi * v / δ),
          abs_nonneg (Real.sin (2 * Real.pi * v / δ))]
      have h3 := abs_add_le (δ⁻¹ - z 1 * Real.cos (2 * Real.pi * v / δ))
        (z 0 * Real.sin (2 * Real.pi * v / δ))
      have h4 := abs_sub δ⁻¹ (z 1 * Real.cos (2 * Real.pi * v / δ))
      rw [abs_of_pos (inv_pos.mpr hδ₀)] at h4
      simp only [lcPdf]
      linarith
    have hgradL_b : ‖lcGradL δ z v‖ ≤ (R ^ 2 + 1) * R + 1 := by
      have hq : |‖z‖ ^ 2 - 1| ≤ R ^ 2 + 1 :=
        abs_le.mpr ⟨by linarith [sq_nonneg ‖z‖, sq_nonneg R], by linarith⟩
      have htrig : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * v / δ),
          Real.sin (2 * Real.pi * v / δ)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * v / δ),
            Real.sin (2 * Real.pi * v / δ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact Real.cos_sq_add_sin_sq _
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * v / δ),
          Real.sin (2 * Real.pi * v / δ)] : EuclideanSpace ℝ (Fin 2))]
      have ht1 : ‖(‖z‖ ^ 2 - 1) • z‖ ≤ (R ^ 2 + 1) * R := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hq hz_norm (norm_nonneg z) (by positivity)
      exact (norm_add_le _ _).trans (by linarith)
    have hloss_b : |lcLoss δ z v| ≤ (R ^ 2 + 1) ^ 2 / 4 + 2 * R := by
      have h1 : |z 0 * Real.cos (2 * Real.pi * v / δ)| ≤ R := by
        rw [abs_mul]
        nlinarith [abs_nonneg (z 0), Real.abs_cos_le_one (2 * Real.pi * v / δ),
          abs_nonneg (Real.cos (2 * Real.pi * v / δ))]
      have h2 : |z 1 * Real.sin (2 * Real.pi * v / δ)| ≤ R := by
        rw [abs_mul]
        nlinarith [abs_nonneg (z 1), Real.abs_sin_le_one (2 * Real.pi * v / δ),
          abs_nonneg (Real.sin (2 * Real.pi * v / δ))]
      have hq : |(‖z‖ ^ 2 - 1) ^ 2 / 4| ≤ (R ^ 2 + 1) ^ 2 / 4 := by
        rw [abs_of_nonneg (by positivity)]
        have hle : |‖z‖ ^ 2 - 1| ≤ R ^ 2 + 1 :=
          abs_le.mpr ⟨by linarith [sq_nonneg ‖z‖, sq_nonneg R], by linarith⟩
        have hsq' : (‖z‖ ^ 2 - 1) ^ 2 ≤ (R ^ 2 + 1) ^ 2 := by
          rw [← sq_abs (‖z‖ ^ 2 - 1)]
          exact sq_le_sq' (by linarith [abs_nonneg (‖z‖ ^ 2 - 1)]) hle
        linarith
      have h3 := abs_add_le ((‖z‖ ^ 2 - 1) ^ 2 / 4 + z 0 * Real.cos (2 * Real.pi * v / δ))
        (z 1 * Real.sin (2 * Real.pi * v / δ))
      have h4 := abs_add_le ((‖z‖ ^ 2 - 1) ^ 2 / 4) (z 0 * Real.cos (2 * Real.pi * v / δ))
      simp only [lcLoss]
      linarith
    have hgradP_b : ‖lcGradPdf δ v‖ = 1 := by
      have hsq : ‖lcGradPdf δ v‖ ^ 2 = 1 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          lcGradPdf, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
        exact Real.sin_sq_add_cos_sq _
      nlinarith [norm_nonneg (lcGradPdf δ v)]
    calc ‖lcPdf δ z v • lcGradL δ z v + lcLoss δ z v • lcGradPdf δ v‖
        ≤ ‖lcPdf δ z v • lcGradL δ z v‖ + ‖lcLoss δ z v • lcGradPdf δ v‖ := norm_add_le _ _
      _ = |lcPdf δ z v| * ‖lcGradL δ z v‖ + |lcLoss δ z v| * ‖lcGradPdf δ v‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ B := by
          have hA : |lcPdf δ z v| * ‖lcGradL δ z v‖ ≤
              (δ⁻¹ + 2 * R) * ((R ^ 2 + 1) * R + 1) :=
            mul_le_mul hpdf_b hgradL_b (norm_nonneg _) (by positivity)
          have hB : |lcLoss δ z v| * ‖lcGradPdf δ v‖ ≤
              ((R ^ 2 + 1) ^ 2 / 4 + 2 * R) * 1 :=
            mul_le_mul hloss_b (by rw [hgradP_b]) (norm_nonneg _) (by positivity)
          exact add_le_add hA hB
  · exact integrable_const B
  · exact Eventually.of_forall fun v z _ ↦ lcLoss_hasFDerivAt δ z v
  · exact Eventually.of_forall fun v z _ ↦ lcPdf_hasFDerivAt δ z v

private lemma lcPdf_wasserstein_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 8)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    (hu₂ : u₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    let ν : Measure ℝ := volume.restrict (Set.Ioc 0 δ)
    let μ₁ : Measure ℝ := ν.withDensity (fun v ↦ ENNReal.ofReal (lcPdf δ u₁ v))
    let μ₂ : Measure ℝ := ν.withDensity (fun v ↦ ENNReal.ofReal (lcPdf δ u₂ v))
    IsProbabilityMeasure μ₁ ∧
      TauCeti.wassersteinEDist 1 μ₁ μ₂ ≤ ENNReal.ofReal (1 * dist u₁ u₂) := by
  intro ν μ₁ μ₂
  have hfin : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hprob : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      IsProbabilityMeasure (ν.withDensity (fun v ↦ ENNReal.ofReal (lcPdf δ u v))) := by
    intro u hu
    refine ⟨?_⟩
    have hcont : Continuous (lcPdf δ u) := by unfold lcPdf; fun_prop
    have hint : Integrable (lcPdf δ u) ν :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[ν] lcPdf δ u := Eventually.of_forall fun v ↦
      (lcPdf_pos hδ₀ hδ₁ (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) v).le
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn]
    have h1 : ∫ v, lcPdf δ u v ∂ν = 1 := by
      change ∫ v in Set.Ioc 0 δ, lcPdf δ u v = 1
      rw [← intervalIntegral.integral_of_le (le_of_lt hδ₀)]
      exact lcPdf_integral_one hδ₀ u
    rw [h1, ENNReal.ofReal_one]
  have hprob₁ : IsProbabilityMeasure μ₁ := hprob u₁ hu₁
  have hprob₂ : IsProbabilityMeasure μ₂ := hprob u₂ hu₂
  refine ⟨hprob₁, ?_⟩
  have hmom : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      TauCeti.HasFiniteMoment 1
        (ν.withDensity (fun v ↦ ENNReal.ofReal (lcPdf δ u v))) := fun u hu ↦ by
    have := hprob u hu
    have hsupp : ∀ᵐ v ∂(ν.withDensity (fun v ↦ ENNReal.ofReal (lcPdf δ u v))),
        v ∈ Set.Icc (0 : ℝ) δ := by
      have hae : ∀ᵐ v ∂ν, v ∈ Set.Icc (0 : ℝ) δ :=
        (ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ Set.Ioc_subset_Icc_self hv
      exact (withDensity_absolutelyContinuous ν _) hae
    exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Metric.isBounded_Icc 0 δ) hsupp
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero (hmom u₁ hu₁) (hmom u₂ hu₂) 0]
  refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
  have hint_eq : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      ∫ v, f v ∂(ν.withDensity (fun v ↦ ENNReal.ofReal (lcPdf δ u v))) =
        ∫ v, lcPdf δ u v * f v ∂ν := fun u hu ↦ by
    have hcont : Continuous (lcPdf δ u) := by unfold lcPdf; fun_prop
    have hae_nn : ∀ v, 0 ≤ lcPdf δ u v := fun v ↦
      (lcPdf_pos hδ₀ hδ₁ (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) v).le
    have hmeas : AEMeasurable (fun v ↦ ENNReal.ofReal (lcPdf δ u v)) ν :=
      (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hae_nn v), smul_eq_mul]
  have hint_f : ∀ u, Integrable (fun v ↦ lcPdf δ u v * f v) ν := fun u ↦ by
    have hcont : Continuous (fun v ↦ lcPdf δ u v * f v) :=
      (by unfold lcPdf; fun_prop : Continuous _).mul hf.continuous
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hint_eq u₁ hu₁, hint_eq u₂ hu₂, ← integral_sub (hint_f u₁) (hint_f u₂)]
  have hsub_int : ∫ v, (lcPdf δ u₁ v * f v - lcPdf δ u₂ v * f v) ∂ν ≤
      ∫ _v, (2 * δ * dist u₁ u₂) ∂ν := by
    refine integral_mono_ae ((hint_f u₁).sub (hint_f u₂)) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hfv : |f v| ≤ δ := by
      have hd := hf.dist_le_mul v 0
      rw [hf0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, NNReal.coe_one, one_mul,
        abs_of_pos hv.1] at hd
      exact hd.trans hv.2
    have hpdf_diff : |lcPdf δ u₁ v - lcPdf δ u₂ v| ≤ 2 * dist u₁ u₂ := by
      have hrew : lcPdf δ u₁ v - lcPdf δ u₂ v =
          -(u₁ 1 - u₂ 1) * Real.cos (2 * Real.pi * v / δ) +
            (u₁ 0 - u₂ 0) * Real.sin (2 * Real.pi * v / δ) := by
        simp only [lcPdf]; ring
      have hc0 : |u₁ 0 - u₂ 0| ≤ dist u₁ u₂ := by
        rw [dist_eq_norm]
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u₁ - u₂) 0
      have hc1 : |u₁ 1 - u₂ 1| ≤ dist u₁ u₂ := by
        rw [dist_eq_norm]
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u₁ - u₂) 1
      have h1 : |-(u₁ 1 - u₂ 1) * Real.cos (2 * Real.pi * v / δ)| ≤ dist u₁ u₂ := by
        rw [abs_mul, abs_neg]
        nlinarith [hc1, abs_nonneg (u₁ 1 - u₂ 1), Real.abs_cos_le_one (2 * Real.pi * v / δ),
          abs_nonneg (Real.cos (2 * Real.pi * v / δ))]
      have h2 : |(u₁ 0 - u₂ 0) * Real.sin (2 * Real.pi * v / δ)| ≤ dist u₁ u₂ := by
        rw [abs_mul]
        nlinarith [hc0, abs_nonneg (u₁ 0 - u₂ 0), Real.abs_sin_le_one (2 * Real.pi * v / δ),
          abs_nonneg (Real.sin (2 * Real.pi * v / δ))]
      have htri := abs_add_le (-(u₁ 1 - u₂ 1) * Real.cos (2 * Real.pi * v / δ))
        ((u₁ 0 - u₂ 0) * Real.sin (2 * Real.pi * v / δ))
      rw [← hrew] at htri
      linarith
    have hprod : |(lcPdf δ u₁ v - lcPdf δ u₂ v) * f v| ≤ 2 * δ * dist u₁ u₂ := by
      rw [abs_mul]
      calc |lcPdf δ u₁ v - lcPdf δ u₂ v| * |f v|
          ≤ (2 * dist u₁ u₂) * δ := mul_le_mul hpdf_diff hfv (abs_nonneg _) (by positivity)
        _ = 2 * δ * dist u₁ u₂ := by ring
    have hle := (abs_le.mp hprod).2
    linarith
  have hconst : ∫ _v, (2 * δ * dist u₁ u₂) ∂ν = 2 * δ ^ 2 * dist u₁ u₂ := by
    rw [integral_const, smul_eq_mul, Measure.real_def]
    have hvol : (ν Set.univ).toReal = δ := by
      simp [ν, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_of_lt hδ₀)]
    rw [hvol]
    ring
  rw [hconst] at hsub_int
  have hcoef : 2 * δ ^ 2 ≤ 1 := by nlinarith
  have hfin_le : 2 * δ ^ 2 * dist u₁ u₂ ≤ 1 * dist u₁ u₂ :=
    mul_le_mul_of_nonneg_right hcoef dist_nonneg
  exact hsub_int.trans hfin_le

/-- **Counterexample to Proposition `prop::converge-stationary`** (`analysis.tex:70-77`):
for EVERY arbitrarily small domain volume `δ ∈ (0, 1/8]`, there exist a smooth bounded profit
function `l(x, v)` (`ContDiff ℝ 2`) and smooth bounded probability density `pdf(x, v)` on
`Ω = (0, δ]` satisfying `assum::switch-int`, `assum::eps-sensitive` (`ε = 1`), `assum::lip`
(`L₁ = 7`, `L₂ = 11`, `L₃ = 0`), and `assum::bound` (`L₄ = 7`, `L₅ = 1`) on `X = closedBall 0 2`
with bounds completely independent of `δ`, such that the exact diminishing-step AGD sequence
(`η r = 1 / (8 * (r + 1))`, `∑ η r = ∞`) stays strictly inside `closedBall 0 2`, admits a
convergent subsequence `x (φ n) → xBar`, and yet every limit point satisfies
`‖𝔼_{v ∼ pdf(xBar, ·)}[∇_x l(xBar, v)]‖ ≥ δ / 2 > 0` (refuting `𝔼[∇_x l(xBar, v)] = 0`). -/
theorem counterexample_prop_converge_stationary_limit_cycle {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤
    1 / 8) :
    let ν : Measure ℝ := volume.restrict (Set.Ioc 0 δ)
    ∃ (l pdf : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (gradL gradPdf : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (η : ℕ → ℝ),
      (ν Set.univ).toReal = δ ∧
      (∀ v, ContDiff ℝ 2 (fun u ↦ l u v)) ∧
      (∀ u v, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u) ∧
      (∀ u v, HasFDerivAt (fun y ↦ pdf y v) (innerSL ℝ (gradPdf u v)) u) ∧
      (∀ u, HasFDerivAt (fun z ↦ ∫ v, l z v * pdf z v ∂ν)
        (innerSL ℝ ((∫ v, pdf u v • gradL u v ∂ν) + (∫ v, l u v • gradPdf u v ∂ν))) u) ∧
      (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, ∀ v, 0 < pdf u v) ∧
      (∀ u, ∫ v, pdf u v ∂ν = 1) ∧
      (∀ u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        IsProbabilityMeasure (ν.withDensity (fun v ↦ ENNReal.ofReal (pdf u₁ v))) ∧
        ∀ u₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
          TauCeti.wassersteinEDist 1
            (ν.withDensity (fun v ↦ ENNReal.ofReal (pdf u₁ v)))
            (ν.withDensity (fun v ↦ ENNReal.ofReal (pdf u₂ v))) ≤
              ENNReal.ofReal (1 * dist u₁ u₂)) ∧
      (∀ u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ∀ u₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
          ∀ v, |l u₁ v - l u₂ v| ≤ 7 * ‖u₁ - u₂‖) ∧
      (∀ u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ∀ u₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
          ∀ v, ‖gradL u₁ v - gradL u₂ v‖ ≤ 11 * ‖u₁ - u₂‖) ∧
      (∀ u₁ u₂ v, ‖gradPdf u₁ v - gradPdf u₂ v‖ = 0) ∧
      (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, ∀ v, |l u v| ≤ 7) ∧
      (∀ u v, ‖gradPdf u v‖ = 1) ∧
      (∀ r, 0 < η r) ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∑ r ∈ Finset.range N, η r) atTop atTop ∧
      (∀ r, x (r + 1) = agdDescentStep (η r) (∫ v, pdf (x r) v • gradL (x r) v ∂ν) (x r)) ∧
      (∀ r, x r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
      (∃ (φ : ℕ → ℕ) (xBar : EuclideanSpace ℝ (Fin 2)),
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xBar) ∧
        δ / 2 ≤ ‖∫ v, pdf xBar v • gradL xBar v ∂ν‖ ∧
        ∫ v, pdf xBar v • gradL xBar v ∂ν ≠ 0) := by
  intro ν
  let η : ℕ → ℝ := fun r ↦ 1 / (8 * ((r : ℝ) + 1))
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![1, 0])
      (fun r xr ↦ agdDescentStep (η r) (∫ v, lcPdf δ xr v • lcGradL δ xr v ∂ν) xr)
  have hvol : (ν Set.univ).toReal = δ := by
    simp [ν, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_of_lt hδ₀)]
  have hpdf_int : ∀ u, ∫ v, lcPdf δ u v ∂ν = 1 := fun u ↦ by
    change ∫ v in Set.Ioc 0 δ, lcPdf δ u v = 1
    rw [← intervalIntegral.integral_of_le (le_of_lt hδ₀)]
    exact lcPdf_integral_one hδ₀ u
  have hloss_bdd : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, ∀ v,
      |lcLoss δ u v| ≤ 7 := by
    intro u hu v
    have hu2 : ‖u‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hu0 : |u 0| ≤ 2 := (PiLp.norm_apply_le u 0).trans hu2
    have hu1 : |u 1| ≤ 2 := (PiLp.norm_apply_le u 1).trans hu2
    have hnorm2 : ‖u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u]
    have hq : |(‖u‖ ^ 2 - 1) ^ 2 / 4| ≤ 9 / 4 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (‖u‖ ^ 2 - 1), norm_nonneg u]
    have h1 : |u 0 * Real.cos (2 * Real.pi * v / δ)| ≤ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (u 0), Real.abs_cos_le_one (2 * Real.pi * v / δ),
        abs_nonneg (Real.cos (2 * Real.pi * v / δ))]
    have h2 : |u 1 * Real.sin (2 * Real.pi * v / δ)| ≤ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (u 1), Real.abs_sin_le_one (2 * Real.pi * v / δ),
        abs_nonneg (Real.sin (2 * Real.pi * v / δ))]
    have hab1 := abs_add_le ((‖u‖ ^ 2 - 1) ^ 2 / 4 + u 0 * Real.cos (2 * Real.pi * v / δ))
      (u 1 * Real.sin (2 * Real.pi * v / δ))
    have hab2 := abs_add_le ((‖u‖ ^ 2 - 1) ^ 2 / 4) (u 0 * Real.cos (2 * Real.pi * v / δ))
    simp only [lcLoss]
    linarith
  have hgradPdf_norm : ∀ v, ‖lcGradPdf δ v‖ = 1 := fun v ↦ by
    have hsq : ‖lcGradPdf δ v‖ ^ 2 = 1 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        lcGradPdf, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
      exact Real.sin_sq_add_cos_sq _
    nlinarith [norm_nonneg (lcGradPdf δ v)]
  have hη_pos : ∀ r, 0 < η r := fun r ↦ by dsimp only [η]; positivity
  have hη_le : ∀ r, η r ≤ 1 / 8 := fun r ↦ by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun r : ℕ ↦ (1 / 8 : ℝ) * ((r : ℝ) + 1)⁻¹) atTop (𝓝 ((1 / 8 : ℝ) * 0)) :=
      h1.const_mul (1 / 8)
    simpa [η, mul_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
  have hη_sum : Tendsto (fun N ↦ ∑ r ∈ Finset.range N, η r) atTop atTop := by
    have hnot : ¬ Summable (fun r : ℕ ↦ (1 / 8 : ℝ) * ((r : ℝ) + 1)⁻¹) := by
      intro hs
      have hs' := hs.mul_left (8 : ℝ)
      have heq : (fun r : ℕ ↦ (8 : ℝ) * ((1 / 8 : ℝ) * ((r : ℝ) + 1)⁻¹)) =
          fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹ := by ext r; ring
      rw [heq] at hs'
      have hharm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.cast_add, Nat.cast_one] using hs'
      exact Real.not_summable_natCast_inv hharm
    have hrew : (fun N ↦ ∑ r ∈ Finset.range N, η r) =
        fun N ↦ ∑ r ∈ Finset.range N, (1 / 8 : ℝ) * ((r : ℝ) + 1)⁻¹ := by
      ext N; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [η]; field_simp
    rw [hrew]
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun r ↦ by positivity).mp hnot
  have hann : ∀ r, 1 ≤ ‖x r‖ ^ 2 ∧ ‖x r‖ ^ 2 ≤ 2 := by
    intro r
    induction r with
    | zero =>
      have h0 : ‖x 0‖ ^ 2 = 1 := by
        simp [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      exact ⟨by linarith, by linarith⟩
    | succ r ih =>
      have hstep : x (r + 1) = x r - η r • lcExpGrad δ (x r) := by
        change agdDescentStep (η r)
            (∫ v in Set.Ioc 0 δ, lcPdf δ (x r) v • lcGradL δ (x r) v) (x r) =
          x r - η r • lcExpGrad δ (x r)
        rw [agdDescentStep_apply, lcExpGrad_eq_integral hδ₀]
      rw [hstep]
      exact lc_annulus_step hδ₀ hδ₁ (hη_pos r) (hη_le r) ih.1 ih.2
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    isCompact_closedBall 0 2
  have hx_mem : ∀ r, x r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun r ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [(hann r).2, norm_nonneg (x r)]
  obtain ⟨xBar, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hx_mem
  have hxBar_norm_sq : 1 ≤ ‖xBar‖ ^ 2 := by
    have hsq_lim : Tendsto (fun n ↦ ‖x (φ n)‖ ^ 2) atTop (𝓝 (‖xBar‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hφ_lim
    exact ge_of_tendsto hsq_lim (Eventually.of_forall fun n ↦ (hann (φ n)).1)
  have hg_norm : δ / 2 ≤ ‖lcExpGrad δ xBar‖ := by
    have hsq : ‖lcExpGrad δ xBar‖ ^ 2 =
        ((‖xBar‖ ^ 2 - 1) ^ 2 + (δ / 2) ^ 2) * ‖xBar‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        lcExpGrad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hge : (δ / 2) ^ 2 ≤ ‖lcExpGrad δ xBar‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (‖xBar‖ ^ 2 - 1), sq_nonneg (δ / 2)]
    nlinarith [norm_nonneg (lcExpGrad δ xBar)]
  refine ⟨lcLoss δ, lcPdf δ, lcGradL δ, fun _ v ↦ lcGradPdf δ v, x, η, hvol,
    fun v ↦ lcLoss_contDiff δ v, lcLoss_hasFDerivAt δ, lcPdf_hasFDerivAt δ,
    fun u ↦ lc_switch_int hδ₀ u,
    fun u hu v ↦ lcPdf_pos hδ₀ hδ₁ (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) v,
    hpdf_int,
    fun u₁ hu₁ ↦ ⟨(lcPdf_wasserstein_le hδ₀ hδ₁ hu₁ hu₁).1,
      fun u₂ hu₂ ↦ (lcPdf_wasserstein_le hδ₀ hδ₁ hu₁ hu₂).2⟩,
    fun u₁ hu₁ u₂ hu₂ v ↦ lcLoss_lip_x hu₁ hu₂ v,
    fun u₁ hu₁ u₂ hu₂ v ↦ lcGradL_lip_x hu₁ hu₂ v,
    fun _ _ _ ↦ by simp,
    hloss_bdd, fun _ v ↦ hgradPdf_norm v,
    hη_pos, hη_lim, hη_sum, fun _ ↦ rfl, hx_mem, φ, xBar, hφ_mono, hφ_lim, ?_, ?_⟩
  · simpa [ν, lcExpGrad_eq_integral hδ₀] using hg_norm
  · rw [show ∫ v, lcPdf δ xBar v • lcGradL δ xBar v ∂ν = lcExpGrad δ xBar from
      lcExpGrad_eq_integral hδ₀ xBar]
    intro h0
    rw [h0, norm_zero] at hg_norm
    linarith

/-! ### 3. Armijo Counterexamples (`σ = 0` and `x`-Lipschitz without `v`-Lipschitz) -/

/-- **Counterexample to Proposition `prop::converge-stationary-armijo` at `σ = 0`**
(`analysis.tex:81-89, 99`, `appendix.tex:39`): for decision-independent (`ε = 0`) smooth convex
objective `f(x) = x²` with initial step `α₀ = 1`, `β = 1/2`, and `σ = 0`, the Armijo condition
accepts `η^r = 1` at every step, producing the oscillating trajectory `x^r = (-1)^r` whose limit
point `xBar = 1` has `‖∇f(1)‖ = 2 > 0 = ε * L₁ / (1 - 0)`. -/
theorem counterexample_armijo_sigma_zero_oscillates :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let g : ℝ → ℝ := fun x ↦ 2 * x
    let x : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r
    (∀ r, IsArmijoBacktrackingStep f g 1 (1 / 2) 0 (x r) 1) ∧
    (∀ r, x (r + 1) = agdDescentStep 1 (g (x r)) (x r)) ∧
    Tendsto (fun n ↦ x (2 * n)) atTop (𝓝 (1 : ℝ)) ∧
    (0 : ℝ) < ‖g 1‖ := by
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_, ?_⟩
  · rw [isArmijoBacktrackingStep_iff]
    refine ⟨0, by simp, ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    have hsq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hstep : (-1 : ℝ) ^ r - (1 : ℝ) • (2 * (-1 : ℝ) ^ r) = -((-1 : ℝ) ^ r) := by
      simp only [one_smul]; ring
    rw [hstep, neg_sq]
    simp
  · simp only [agdDescentStep_apply, one_smul, pow_succ]
    ring
  · have heven : ∀ n : ℕ, (-1 : ℝ) ^ (2 * n) = 1 := fun n ↦ by
      rw [pow_mul]; norm_num
    simp_rw [heven]
    exact tendsto_const_nhds
  · norm_num

/-- **Counterexample showing `x`-Lipschitzness (`assum::lip`(a)) alone does not imply
`theo::nece-cond` or `prop::converge-stationary-armijo` without `v`-Lipschitzness**:
taking `l(x, v) = -√(1 + (x - 1)²) + 10 v` (`1`-Lipschitz in `x` everywhere) and
`D(x) = δ_{T(x)}` where `T(x) = (1/10)(√(1 + (x - 1)²) - √(1 + x²))` (`(1/5)`-sensitive in `W₁`),
the expected objective simplifies identically to `f(x) = -√(1 + x²)`, whose global maximizer is
`xStar = 0`, yet `|𝔼_{D(0)}[∂_x l(0, v)]| = 1 / √2 > 1 / 5 = L₁ * ε`. -/
theorem counterexample_armijo_x_lipschitz_only_insufficient :
    let l : ℝ → ℝ → ℝ := fun x v ↦ -Real.sqrt (1 + (x - 1) ^ 2) + 10 * v
    let T : ℝ → ℝ := fun x ↦ (1 / 10 : ℝ) * (Real.sqrt (1 + (x - 1) ^ 2) - Real.sqrt (1 + x ^ 2))
    let D : ℝ → Measure ℝ := fun x ↦ Measure.dirac (T x)
    let gradL : ℝ → ℝ → ℝ := fun x _ ↦ -(x - 1) / Real.sqrt (1 + (x - 1) ^ 2)
    (∀ x₁ x₂ v, |l x₁ v - l x₂ v| ≤ 1 * |x₁ - x₂|) ∧
    IsEpsSensitive D (1 / 5) ∧
    (∀ x v, HasDerivAt (fun y ↦ l y v) (gradL x v) x) ∧
    (∀ x, ∫ v, l x v ∂(D x) ≤ ∫ v, l 0 v ∂(D 0)) ∧
    (1 : ℝ) * (1 / 5) < ‖∫ v, gradL 0 v ∂(D 0)‖ := by
  intro l T D gradL
  have hsqrt_lip : ∀ a b : ℝ, |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
    intro a b
    have hpos : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by positivity
    have hmul : (Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)) *
        (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = (a - b) * (a + b) := by
      have ha : 0 ≤ 1 + a ^ 2 := by positivity
      have hb : 0 ≤ 1 + b ^ 2 := by positivity
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hbound : |a + b| ≤ Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by
      have ha : |a| ≤ Real.sqrt (1 + a ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      have hb : |b| ≤ Real.sqrt (1 + b ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      exact (abs_add_le a b).trans (add_le_add ha hb)
    have habs : |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| *
        (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = |a - b| * |a + b| := by
      rw [← abs_of_pos hpos, ← abs_mul, hmul, abs_mul]
    nlinarith [abs_nonneg (a - b)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ v
    have hsub : l x₁ v - l x₂ v =
        -(Real.sqrt (1 + (x₁ - 1) ^ 2) - Real.sqrt (1 + (x₂ - 1) ^ 2)) := by
      simp only [l]; ring
    rw [hsub, abs_neg, one_mul]
    simpa [sub_sub_sub_cancel_right] using hsqrt_lip (x₁ - 1) (x₂ - 1)
  · refine isEpsSensitive_dirac (by norm_num) fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : T x₁ - T x₂ = (1 / 10 : ℝ) * ((Real.sqrt (1 + (x₁ - 1) ^ 2) -
        Real.sqrt (1 + (x₂ - 1) ^ 2)) - (Real.sqrt (1 + x₁ ^ 2) - Real.sqrt (1 + x₂ ^ 2))) := by
      simp only [T]; ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have h1 := hsqrt_lip (x₁ - 1) (x₂ - 1)
    rw [sub_sub_sub_cancel_right] at h1
    have h2 := hsqrt_lip x₁ x₂
    have htri := abs_sub (Real.sqrt (1 + (x₁ - 1) ^ 2) - Real.sqrt (1 + (x₂ - 1) ^ 2))
      (Real.sqrt (1 + x₁ ^ 2) - Real.sqrt (1 + x₂ ^ 2))
    linarith
  · intro x v
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 + (y - 1) ^ 2) (2 * (x - 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x :=
        ((hasDerivAt_id x).sub_const 1).pow 2
      simpa using h1.const_add 1
    have hne : (1 + (x - 1) ^ 2 : ℝ) ≠ 0 := by positivity
    have hsq := ((Real.hasDerivAt_sqrt hne).comp x hinner).neg.add_const (10 * v)
    convert hsq using 1
    · ext y; rfl
    · dsimp only [gradL]
      field_simp [Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 1 + (x - 1) ^ 2)]
  · intro x
    simp only [D, integral_dirac, l, T]
    have hx : -Real.sqrt (1 + (x - 1) ^ 2) +
        10 * ((1 / 10 : ℝ) * (Real.sqrt (1 + (x - 1) ^ 2) - Real.sqrt (1 + x ^ 2))) =
        -Real.sqrt (1 + x ^ 2) := by ring
    have h0 : -Real.sqrt (1 + ((0 : ℝ) - 1) ^ 2) +
        10 * ((1 / 10 : ℝ) * (Real.sqrt (1 + ((0 : ℝ) - 1) ^ 2) - Real.sqrt (1 + 0 ^ 2))) =
        -1 := by
      have hsq : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by norm_num
      rw [hsq]; ring
    rw [hx, h0]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + x ^ 2) := by
      have hle : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt hle
    linarith
  · simp only [D, integral_dirac, gradL, Real.norm_eq_abs]
    have hval : -((0 : ℝ) - 1) / Real.sqrt (1 + (0 - 1) ^ 2) = (Real.sqrt 2)⁻¹ := by
      norm_num
    rw [hval, abs_of_pos (by positivity)]
    have hlt : Real.sqrt 2 < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpos : 0 < Real.sqrt 2 := by positivity
    rw [one_mul, inv_eq_one_div, lt_div_iff₀ hpos]
    linarith

/-! ### 4. Missing Margin Factor `(p* - s)` in `coro::price-only-converge` -/

/-- **Counterexample to Corollary `coro::price-only-converge`** (`analysis.tex:222-231`):
taking `s = 0`, `c = 1`, `q = 1`, `D_m = 1`, `ε = 1`, `p 0 = 1000`, `pStar = 1001`, `η 0 = 1`,
`k = 0`, and `D(p) = δ_{max 0 (min 1 (1 - |p - 1001|))}` (supported on `[0, 1]`, `1`-sensitive,
with global maximizer `pStar = 1001`), the optimality gap is `f_p(pStar) - f_p(p 0) = 1001`,
strictly exceeding the unscaled RHS `2` of `coro::price-only-converge`, whereas the repaired bound
with factor `pStar - s = 1001` evaluates to `1002 ≥ 1001`. -/
theorem counterexample_coro_price_only_missing_margin_factor :
    let T : ℝ → ℝ := fun p ↦ max 0 (min 1 (1 - |p - 1001|))
    let D : ℝ → Measure ℝ := fun p ↦ Measure.dirac (T p)
    let p : ℕ → ℝ := fun _ ↦ 1000
    let η : ℕ → ℝ := fun _ ↦ 1
    IsEpsSensitive D 1 ∧
    (∀ p', IsProbabilityMeasure (D p')) ∧
    (∀ p', ∀ᵐ d ∂(D p'), d ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ r, p (r + 1) = agdAscentStep (η r) (∫ d, min d 1 ∂(D (p r))) (p r)) ∧
    (∀ p', trueNewsvendorObj 1 0 D p' 1 ≤ trueNewsvendorObj 1 0 D 1001 1) ∧
    ((1 : ℝ) * (∑ r ∈ Finset.range 1, η r * |(1001 : ℝ) - p r|) /
        (∑ r ∈ Finset.range 1, η r) +
      ((p 0 - 1001) ^ 2 + (min (1 : ℝ) 1) ^ 2 * ∑ r ∈ Finset.range 1, (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range 1, η r) <
      trueNewsvendorObj 1 0 D 1001 1 - trueNewsvendorObj 1 0 D (p 0) 1) ∧
    (trueNewsvendorObj 1 0 D 1001 1 - trueNewsvendorObj 1 0 D (p 0) 1 ≤
      (1 : ℝ) * (1001 - 0) * (∑ r ∈ Finset.range 1, η r * |(1001 : ℝ) - p r|) /
        (∑ r ∈ Finset.range 1, η r) +
      ((p 0 - 1001) ^ 2 + (min (1 : ℝ) 1) ^ 2 * ∑ r ∈ Finset.range 1, (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range 1, η r)) := by
  intro T D p η
  have hT_mem : ∀ p', T p' ∈ Set.Icc (0 : ℝ) 1 := fun p' ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hT_lip : ∀ p₁ p₂, |T p₁ - T p₂| ≤ 1 * |p₁ - p₂| := by
    intro p₁ p₂
    rw [one_mul]
    have h1 : |(1 - |p₁ - 1001|) - (1 - |p₂ - 1001|)| ≤ |p₁ - p₂| := by
      rw [show (1 - |p₁ - 1001|) - (1 - |p₂ - 1001|) = |p₂ - 1001| - |p₁ - 1001| by ring]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        rw [sub_sub_sub_cancel_right, abs_sub_comm])
    have hmin : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_right hb]
    have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [max_eq_left ha, max_eq_left hb]
    exact (hmax _ _).trans ((hmin _ _).trans h1)
  have hobj : ∀ p', trueNewsvendorObj 1 0 D p' 1 = p' * T p' - 1 := fun p' ↦ by
    simp only [trueNewsvendorObj_apply, D, integral_dirac, newsvendorProfit_apply,
      min_eq_left (hT_mem p').2, mul_one, zero_mul, add_zero]
  have hobj1001 : trueNewsvendorObj 1 0 D 1001 1 = 1000 := by
    rw [hobj]; norm_num [T]
  have hobj1000 : trueNewsvendorObj 1 0 D 1000 1 = -1 := by
    rw [hobj]; norm_num [T]
  refine ⟨?_, fun _ ↦ inferInstance, ?_, fun _ ↦ ?_, ?_, ?_, ?_⟩
  · exact isEpsSensitive_dirac (by norm_num) fun p₁ p₂ ↦ by
      simpa [Real.dist_eq] using hT_lip p₁ p₂
  · intro p'
    exact (ae_dirac_iff measurableSet_Icc).mpr (hT_mem p')
  · simp only [agdAscentStep_apply, p, η, D, integral_dirac, smul_eq_mul]
    norm_num [T]
  · intro p'
    rw [hobj, hobj1001]
    have h0 := (hT_mem p').1
    have h1 := (hT_mem p').2
    rcases le_total p' 1001 with hle | hge
    · nlinarith
    · rcases le_total p' 1002 with hle2 | hgt2
      · have hTval : T p' = 1002 - p' := by
          simp only [T, abs_of_nonneg (by linarith : 0 ≤ p' - 1001)]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          ring
        rw [hTval]
        nlinarith
      · have hTval : T p' = 0 := by
          simp only [T, abs_of_nonneg (by linarith : 0 ≤ p' - 1001)]
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hTval]
        linarith
  · simp only [Finset.range_one, Finset.sum_singleton, p, η, hobj1001, hobj1000]
    norm_num
  · simp only [Finset.range_one, Finset.sum_singleton, p, η, hobj1001, hobj1000]
    norm_num

/-! ### 5. Unsatisfiability & Proof Gaps in `theo::strconv-dist-stable` -/

/-- **Unsatisfiability of original Theorem `theo::strconv-dist-stable` hypotheses**
(`analysis.tex:237-241`): on any nontrivial real inner-product space `E`, if `f` is `γ`-strongly
convex and has `L₁`-Lipschitz gradient (`TauCeti.HasLipschitzGrad L₁ f g`), then `γ ≤ L₁`, so
`A = γ - ε * L₁ ≤ L₁ ≤ L₁ * √(1 + ε²) = B`. Consequently, `A ≥ 2 * B` and
`4 * B² * η² - 2 * A * η + 1 = 0` cannot hold simultaneously for any `η : ℝ`. -/
theorem counterexample_strconv_hypotheses_unsatisfiable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {f : E → ℝ} {g : E → E} {γ L₁ ε : ℝ}
    (hstrong : StrongConvexOn Set.univ γ f)
    (hsmooth : TauCeti.HasLipschitzGrad L₁ f g) (hε : 0 ≤ ε) :
    let A := γ - ε * L₁
    let B := L₁ * Real.sqrt (1 + ε ^ 2)
    ¬ (2 * B ≤ A ∧ ∃ η : ℝ, 4 * B ^ 2 * η ^ 2 - 2 * A * η + 1 = 0) := by
  intro A B ⟨hAB, η, hquad⟩
  have hγL : γ ≤ L₁ := StrongConvexOn.le_of_hasLipschitzGrad hstrong hsmooth
  have hL₁ : 0 ≤ L₁ := hsmooth.nonneg
  have hsqrt : 1 ≤ Real.sqrt (1 + ε ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hLB : L₁ ≤ B := by
    dsimp only [B]; nlinarith
  have hA_le_L : A ≤ L₁ := by
    dsimp only [A]; nlinarith
  have hB_nonneg : 0 ≤ B := mul_nonneg hL₁ (Real.sqrt_nonneg _)
  have hB0 : B = 0 := by linarith
  have hA0 : A ≤ 0 := by linarith
  have hA_nonneg : 0 ≤ A := by linarith
  have hAeq : A = 0 := le_antisymm hA0 hA_nonneg
  rw [hB0, hAeq] at hquad
  norm_num at hquad

/-- **Impossibility of Case 2 in Theorem `theo::strconv-dist-stable`** (`analysis.tex:253`):
whenever `0 ≤ γ`, `γ ≤ L₁` (automatic from strong convexity and `L₁`-smoothness), `0 < L₁`, and
`0 ≤ ε`, we have `A² ≤ B²`, so `1 - 2 * η * A + 2 * η² * B² ≥ 1/2 > 0` for ALL `η : ℝ`, and
Case 2 (`1 - 2 * η * A + 2 * η² * B² ≤ 0`) is vacuously empty. -/
theorem counterexample_strconv_case2_impossible
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {f : E → ℝ} {g : E → E} {γ L₁ ε : ℝ}
    (hγ : 0 ≤ γ) (hstrong : StrongConvexOn Set.univ γ f)
    (hsmooth : TauCeti.HasLipschitzGrad L₁ f g) (hL₁ : 0 < L₁) (hε : 0 ≤ ε) (η : ℝ) :
    let A := γ - ε * L₁
    let B := L₁ * Real.sqrt (1 + ε ^ 2)
    0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 := by
  intro A B
  have hγL : γ ≤ L₁ := StrongConvexOn.le_of_hasLipschitzGrad hstrong hsmooth
  have hsqrt : 1 ≤ Real.sqrt (1 + ε ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hB_pos : 0 < B := mul_pos hL₁ (by linarith)
  have hB_sq : B ^ 2 = L₁ ^ 2 * (1 + ε ^ 2) := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hA2_le_B2 : A ^ 2 ≤ B ^ 2 := by
    rw [hB_sq]
    dsimp only [A]
    have hγ2 : γ ^ 2 ≤ L₁ ^ 2 := by nlinarith
    have hcross : 0 ≤ 2 * γ * ε * L₁ := by positivity
    nlinarith
  have hexp : 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 =
      (1 - A ^ 2 / (2 * B ^ 2)) + 2 * B ^ 2 * (η - A / (2 * B ^ 2)) ^ 2 := by
    field_simp [ne_of_gt hB_pos]; ring
  rw [hexp]
  have hnonneg : 0 ≤ 2 * B ^ 2 * (η - A / (2 * B ^ 2)) ^ 2 := by positivity
  have hfrac : A ^ 2 / (2 * B ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- **Falsity of the square-root step in Appendix proof of `theo::strconv-dist-stable`**
(`appendix.tex:511`): for any `a ∈ (0, 1)`, `r > 0`, and `δ > 0`,
`√a * r + δ < √(a * r² + 2 * δ * r + δ²)`, so taking square roots of inequality
`app::eq::strconvex1` goes in the opposite direction. -/
theorem counterexample_strconv_sqrt_step_false {a r δ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hr : 0 < r) (hδ : 0 < δ) :
    Real.sqrt a * r + δ < Real.sqrt (a * r ^ 2 + 2 * δ * r + δ ^ 2) := by
  have hsqrt_lt : Real.sqrt a < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hsq : (Real.sqrt a * r + δ) ^ 2 < a * r ^ 2 + 2 * δ * r + δ ^ 2 := by
    have hmul : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha₀)
    have hcross : 2 * Real.sqrt a * r * δ < 2 * r * δ := by
      have hpos : 0 < 2 * r * δ := by positivity
      nlinarith
    nlinarith [hmul, hcross]
  have hlhs_nonneg : 0 ≤ Real.sqrt a * r + δ := by positivity
  rw [← Real.sqrt_sq hlhs_nonneg]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-! ### 6. Constant Discrepancies in `coro::price-adj-converge` -/

/-- At `p = pRef`, the formula `L₁ = 2 * γ * (p - pRef)` stated in `analysis.tex:296` vanishes,
whereas the actual price-gradient `p ↦ -(min d q) + 2 * γ * (p - pRef)` of `-π_a` is NOT
`0`-Lipschitz in `p` whenever `γ > 0`. -/
theorem counterexample_price_adj_grad_lip_formula_false {γ pRef q d : ℝ} (hγ : 0 < γ) :
    2 * γ * (pRef - pRef) = 0 ∧
    ¬ ∀ p₁ p₂, |(-(min d q) + 2 * γ * (p₁ - pRef)) - (-(min d q) + 2 * γ * (p₂ - pRef))| ≤
        (2 * γ * (pRef - pRef)) * |p₁ - p₂| := by
  refine ⟨by ring, fun h ↦ ?_⟩
  have h0 := h (pRef + 1) pRef
  rw [abs_deriv_neg_priceAdjProfit_p_sub_p, abs_of_pos hγ] at h0
  simp only [sub_self, mul_zero, zero_mul] at h0
  have h1 : |(pRef + 1) - pRef| = 1 := by norm_num
  rw [h1, mul_one] at h0
  linarith

/-- Whenever `1 < p - s` and `0 < q`, `d ↦ priceAdjProfit c s γ pRef p q d` is NOT `1`-Lipschitz
in demand `d`, refuting `L_v = 1` in `appendix.tex:545`. -/
theorem counterexample_price_adj_demand_lip_not_one {c s γ pRef p q : ℝ}
    (hmargin : 1 < p - s) (hq : 0 < q) :
    ¬ ∀ d₁ d₂, |priceAdjProfit c s γ pRef p q d₁ - priceAdjProfit c s γ pRef p q d₂| ≤
        1 * |d₁ - d₂| := by
  intro h
  have hq0 := h q 0
  have heq : priceAdjProfit c s γ pRef p q q - priceAdjProfit c s γ pRef p q 0 =
      newsvendorProfit c s p q q - newsvendorProfit c s p q 0 := by
    simp only [priceAdjProfit_apply]; ring
  rw [heq, abs_newsvendorProfit_sub_eq_demand (by linarith) (le_of_lt hq), sub_zero,
    abs_of_pos hq, one_mul] at hq0
  nlinarith

/-! ### 7. Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for `necessary_condition_optimality_max` (`theo::nece-cond`):
a concrete non-degenerate decision-dependent problem (`ε = 1/4 > 0`, `L₁ = 2 > 0`, `D(x) = δ_{x/4}`,
`l(x, v) = -x² / 2 + 2 v`, expected objective `f(x) = -x² / 2 + x / 2` maximized at `xStar = 1/2`),
verifying that all hypotheses hold simultaneously and the bound `‖g(xStar)‖ ≤ L₁ * ε` is attained
with equality (`1/2 = 2 * (1/4)`). -/
theorem witness_necessary_condition_optimality :
    let l : ℝ → ℝ → ℝ := fun x v ↦ -(x ^ 2) / 2 + 2 * v
    let gradL : ℝ → ℝ → ℝ := fun x _ ↦ -x
    let D : ℝ → Measure ℝ := fun x ↦ Measure.dirac (x / 4)
    IsEpsSensitive D (1 / 4) ∧
    (∀ x v₁ v₂, |l x v₁ - l x v₂| ≤ 2 * dist v₁ v₂) ∧
    IsLocalMax (fun x ↦ ∫ v, l x v ∂(D x)) (1 / 2) ∧
    ‖∫ v, gradL (1 / 2) v ∂(D (1 / 2))‖ = 2 * (1 / 4) := by
  intro l gradL D
  have hD : IsEpsSensitive D (1 / 4) := isEpsSensitive_dirac (by norm_num) fun x₁ x₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, show x₁ / 4 - x₂ / 4 = (1 / 4 : ℝ) * (x₁ - x₂) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hlip : ∀ x v₁ v₂, |l x v₁ - l x v₂| ≤ 2 * dist v₁ v₂ := fun x v₁ v₂ ↦ by
    rw [Real.dist_eq, show l x v₁ - l x v₂ = 2 * (v₁ - v₂) by simp only [l]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmax : IsLocalMax (fun x ↦ ∫ v, l x v ∂(D x)) (1 / 2) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [D, integral_dirac, l]
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hdiff : HasFDerivAt (fun x ↦ ∫ v, l x v ∂(D (1 / 2)))
      (innerSL ℝ (∫ v, gradL (1 / 2) v ∂(D (1 / 2)))) (1 / 2) := by
    have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2 + 2 * ((1 / 2 : ℝ) / 4))
        (-(1 / 2 : ℝ)) (1 / 2) := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-(1 / 2 : ℝ)) (1 / 2) := by
        have hp := (((hasDerivAt_id (1 / 2 : ℝ)).pow 2).neg).div_const 2
        convert hp using 1
        · ext x; rfl
        · simp; norm_num
      simpa using h1.add_const (2 * ((1 / 2 : ℝ) / 4))
    have hfd := hd.hasFDerivAt
    convert hfd using 1
    · ext x; simp [D, integral_dirac, l]
    · ext
      simp [D, gradL, RCLike.inner_apply, conj_trivial]
  have hbound := necessary_condition_optimality_max hD (by norm_num) hlip
    (Filter.Eventually.of_forall fun _ ↦ integrable_dirac (by simp))
    (Filter.Eventually.of_forall fun _ ↦ integrable_dirac (by simp)) hdiff hmax
  refine ⟨hD, hlip, hmax, ?_⟩
  simp only [D, integral_dirac, gradL, Real.norm_eq_abs] at hbound ⊢
  norm_num

/-- Joint non-vacuity witness for repaired Corollary `coro::price-only-converge`
(`price_only_convergence`): concrete decision-dependent newsvendor problem (`s = 1`, `c = 2`,
`q = 10`, `D_m = 10`, `ε = 1/2`, shifted Dirac demand `D(p) = δ_{max 0 (min 10 (10 - p/2))}`),
verifying every hypothesis of `price_only_convergence` simultaneously. -/
theorem witness_price_only_convergence :
    let D : ℝ → Measure ℝ := fun p ↦ Measure.dirac (max 0 (min 10 (10 - p / 2)))
    let η : ℕ → ℝ := fun _ ↦ 1 / 2
    let p : ℕ → ℝ := Nat.rec 4 (fun r pr ↦ agdAscentStep (η r) (∫ d, min d 10 ∂(D pr)) pr)
    IsEpsSensitive D (1 / 2) ∧
    (∀ p', IsProbabilityMeasure (D p')) ∧
    (∀ p', ∀ᵐ d ∂(D p'), d ∈ Set.Icc (0 : ℝ) 10) ∧
    ((Finset.range 3).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero 2))
      (fun r ↦ trueNewsvendorObj 2 1 D 10 10 - trueNewsvendorObj 2 1 D (p r) 10) ≤
      ((1 / 2 : ℝ) * (10 - 1) * ∑ r ∈ Finset.range 3, η r * |(10 : ℝ) - p r|) /
        (∑ r ∈ Finset.range 3, η r) +
      ((p 0 - 10) ^ 2 + (min (10 : ℝ) 10) ^ 2 * ∑ r ∈ Finset.range 3, (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range 3, η r)) := by
  intro D η p
  have hD : IsEpsSensitive D (1 / 2) := isEpsSensitive_dirac (by norm_num) fun p₁ p₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    have h1 : |(10 - p₁ / 2) - (10 - p₂ / 2)| = (1 / 2 : ℝ) * |p₁ - p₂| := by
      rw [show (10 - p₁ / 2) - (10 - p₂ / 2) = (1 / 2 : ℝ) * (p₂ - p₁) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
    have hmin : ∀ a b : ℝ, |min (10 : ℝ) a - min 10 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 10 a with ha | ha <;> rcases le_total 10 b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_right hb]
    have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [max_eq_left ha, max_eq_left hb]
    exact (hmax _ _).trans ((hmin _ _).trans (le_of_eq h1))
  have hprob : ∀ p', IsProbabilityMeasure (D p') := fun _ ↦ inferInstance
  have hsupp : ∀ p', ∀ᵐ d ∂(D p'), d ∈ Set.Icc (0 : ℝ) 10 := fun p' ↦
    (ae_dirac_iff measurableSet_Icc).mpr
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hbound := price_only_convergence (c := 2) (s := 1) (q := 10) (D_m := 10) (ε := 1 / 2)
    (pStar := 10) (p := p) (η := η) (k := 2) (by norm_num) (by norm_num) (by norm_num)
    hD hprob hsupp (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (by simp [η])
  exact ⟨hD, hprob, hsupp, hbound⟩

/-- Joint non-vacuity witness for repaired Corollary `coro::price-adj-converge`
(`price_adj_convergence`) and Lemma `lem::stable-opt-distance`: concrete decision-dependent
price-adjustment newsvendor model (`s = 1`, `c = 2`, `γ = 1`, `pRef = 5`, `q = 100`, `ε = 1/2`,
`D(p) = δ_{10 - p / 2}`), giving explicit distinct global maximizer `pStar = 41 / 6` and global
stable point `pPS = 8`, `A = 3 / 2 > 0`, `B = √(17 / 4)`, step `η = 1 / 8 < A / B²`, gradient
approximation error `ξ = 1 / 10`, and contraction factor `C ∈ (0, 1)`. -/
theorem witness_price_adj_convergence :
    let D : ℝ → Measure ℝ := fun p ↦ Measure.dirac (10 - p / 2)
    let pPS : ℝ := 8
    let pStar : ℝ := 41 / 6
    let G : ℝ → ℝ := fun p ↦ (min (10 - p / 2) 100 - 2 * (p - 5)) + 1 / 10
    let p : ℕ → ℝ := Nat.rec 4 (fun _ pr ↦ agdAscentStep (1 / 8) (G pr) pr)
    let A : ℝ := 2 * 1 - 1 / 2
    let B : ℝ := Real.sqrt ((2 * 1) ^ 2 + (1 / 2) ^ 2)
    let C : ℝ := Real.sqrt (1 - 2 * (1 / 8) * A + 2 * (1 / 8) ^ 2 * B ^ 2)
    pPS ≠ pStar ∧
    IsEpsSensitive D (1 / 2) ∧
    (0 < A ∧ 0 < B ∧ (1 / 8 : ℝ) < A / B ^ 2 ∧ C < 1) ∧
    ∀ k : ℕ, |p (k + 1) - pStar| ≤
      (pStar - 1) * (1 / 2) / 1 + C ^ (k + 1) * |p 0 - pPS| +
        (1 / 10) * (1 / 8) * (1 - C ^ (k + 1)) / (1 - C) := by
  intro D pPS pStar G p A B C
  have hD : IsEpsSensitive D (1 / 2) := isEpsSensitive_dirac (by norm_num) fun p₁ p₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq,
      show (10 - p₁ / 2) - (10 - p₂ / 2) = (1 / 2 : ℝ) * (p₂ - p₁) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
  have hprob : ∀ p', IsProbabilityMeasure (D p') := fun _ ↦ inferInstance
  have hmom : ∀ p', TauCeti.HasFiniteMoment 1 (D p') := fun p' ↦ TauCeti.hasFiniteMoment_dirac 1 _
  have hB_sq : B ^ 2 = 17 / 4 := by
    dsimp only [B]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hA_pos : 0 < A := by dsimp only [A]; norm_num
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by norm_num)
  have hη_lt : (1 / 8 : ℝ) < A / B ^ 2 := by
    rw [hB_sq]; dsimp only [A]; norm_num
  have hC_lt : C < 1 := by
    have hmul : (1 / 8 : ℝ) * B ^ 2 < A := (lt_div_iff₀ (sq_pos_of_pos hB_pos)).mp hη_lt
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hmax : IsMaxOn (fun p' ↦ truePriceAdjObj 2 1 1 5 D p' 100) Set.univ pStar := by
    intro p' _
    change truePriceAdjObj 2 1 1 5 D p' 100 ≤ truePriceAdjObj 2 1 1 5 D pStar 100
    simp only [truePriceAdjObj_apply, D, integral_dirac, priceAdjProfit_apply,
      newsvendorProfit_eq_sub_posPart, pStar]
    rcases le_total (100 - (10 - p' / 2)) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by norm_num : (0 : ℝ) ≤ 100 - (10 - (41 / 6) / 2))]
      nlinarith
    · rw [max_eq_left hge, max_eq_left (by norm_num : (0 : ℝ) ≤ 100 - (10 - (41 / 6) / 2))]
      nlinarith [sq_nonneg (p' - 41 / 6)]
  have hPS : IsMaxOn (fun p' ↦ ∫ d, priceAdjProfit 2 1 1 5 p' 100 d ∂(D pPS)) Set.univ pPS := by
    intro p' _
    change (∫ d, priceAdjProfit 2 1 1 5 p' 100 d ∂(D pPS)) ≤
      ∫ d, priceAdjProfit 2 1 1 5 pPS 100 d ∂(D pPS)
    simp only [D, integral_dirac, priceAdjProfit_apply, newsvendorProfit_apply, pPS]
    rw [min_eq_left (by norm_num : (10 - (8 : ℝ) / 2) ≤ 100),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 100 - (10 - (8 : ℝ) / 2))]
    nlinarith [sq_nonneg (p' - 8)]
  have herr : ∀ p', |G p' - ∫ d, (min d 100 - 2 * 1 * (p' - 5)) ∂(D p')| ≤ 1 / 10 := fun p' ↦ by
    simp only [G, D, integral_dirac]
    norm_num
  refine ⟨by norm_num [pPS, pStar], hD, ⟨hA_pos, hB_pos, hη_lt, hC_lt⟩, fun k ↦ ?_⟩
  exact (price_adj_convergence (c := 2) (s := 1) (γ := 1) (pRef := 5) (q := 100) (ε := 1 / 2)
    (η := 1 / 8) (ξ := 1 / 10) (pStar := pStar) (pPS := pPS) (G := G) (p := p) (k := k)
    (by norm_num) (by norm_num [pStar]) hD hprob hmom hA_pos (by norm_num) hη_lt herr
    (fun _ _ ↦ rfl) hmax hPS).2.2

end Papers.arxiv_2304_13924
