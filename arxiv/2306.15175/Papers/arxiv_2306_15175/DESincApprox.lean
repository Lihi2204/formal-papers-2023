module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15175.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncation Error and Explicit Constant Analysis for DE-Sinc Approximation

This module formalizes the analytical propositions, truncation error estimates, and explicit
error-constant reductions from Section 5 of Okayama, Hara, and Goto (`arXiv:2306.15175`,
DOI `10.1587/nolta.15.630`) under standard Lean axioms:

* Real logarithmic DE transform bound at $y = 0$ (`log_one_add_exp_pi_sinh_le`,
  `\label{lem:log-bound}` at $y = 0$), antitone monotonicity and improper integral bound for
  $x \mapsto (\cosh x)^\mu e^{-\pi \mu \sinh x}$ (`deTruncIntegrand_antitone`,
  `deTruncIntegrand_integrableOn_Ioi`, `integral_Ioi_deTruncIntegrand_le`), and finite and
  infinite truncation error bounds for DE-Sinc approximation (`deSinc_truncation_finset_bound`,
  `deSinc_truncation_tsum_bound`, `deSinc_truncation_bound_of_mem_deDomain`,
  `\label{lem:truncation}`).
* Monotonicity of the auxiliary functions $\tilde{q}(x) = x / \mathrm{arsinh}\, x$
  (`strictMonoOn_tildeQ`, `\label{prop:OkayamaKawai}`, Okayama & Kawai 2023, Prop. 7),
  $\tilde{p}(x) = (\mathrm{arsinh}\, x / x)\sqrt{1 + x^2}$ (`strictMonoOn_tildeP`,
  `\label{prop:p}`, together with the concrete witness `erratum_tildeP_not_antitone` for the
  statement-text misprint "decreases"), and
  $w(x) = (1 + x^2)\exp(-2\pi x(1 - 1 / \mathrm{arsinh}\, x))$
  (`strictAntiOn_deTruncWeight`, `\label{prop:w}`).
* Explicit constant reduction combining the discretization and truncation error terms
  (`deSinc_const_reduction_exact`, `deSinc_const_reduction`, `\label{thm:DE-Sinc-with-constant}`,
  `\label{eq:Cast}`, and `deSincBoundaryApprox_error_reduction`), including the exact-constant
  comparison `erratum_deSincConst_eq_Cast_lt` when $d / \mu < \sinh 1$.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2306_15175

/-! ### 1. Real Logarithmic Bound and DE Tail-Integrand Estimates (`\label{lem:truncation}`) -/

/-- Real logarithmic bound for the Double-Exponential transformation at `y = 0`
(`\label{lem:log-bound}` at $y = 0$, Okayama 2018, Lemma 4.15):
$\log(1 + e^{\pi \sinh x}) \le \pi \cosh x / (1 + e^{-\pi \sinh x})$ for all $x \in \mathbb{R}$. -/
theorem log_one_add_exp_pi_sinh_le (x : ℝ) :
    Real.log (1 + Real.exp (Real.pi * Real.sinh x)) ≤
      Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosh_ge1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hc_pos : 0 < Real.pi * Real.cosh x := by positivity
  have hE_pos : 0 < Real.exp (-Real.pi * Real.sinh x) := Real.exp_pos _
  have hden_pos : 0 < 1 + Real.exp (-Real.pi * Real.sinh x) := by positivity
  rw [le_div_iff₀ hden_pos]
  rcases le_or_gt (Real.pi * Real.sinh x) 0 with hs_le | hs_gt
  · have hlog_le : Real.log (1 + Real.exp (Real.pi * Real.sinh x)) ≤
        Real.exp (Real.pi * Real.sinh x) := by
      linarith [Real.log_le_sub_one_of_pos
        (by positivity : 0 < 1 + Real.exp (Real.pi * Real.sinh x))]
    have hexp_mul : Real.exp (Real.pi * Real.sinh x) * Real.exp (-Real.pi * Real.sinh x) = 1 := by
      rw [← Real.exp_add, show Real.pi * Real.sinh x + -Real.pi * Real.sinh x = 0 by ring,
        Real.exp_zero]
    have hexp_le1 : Real.exp (Real.pi * Real.sinh x) ≤ 1 := Real.exp_le_one_iff.mpr hs_le
    have hprod : Real.log (1 + Real.exp (Real.pi * Real.sinh x)) *
        (1 + Real.exp (-Real.pi * Real.sinh x)) ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hlog_le hden_pos.le
      nlinarith only [h1, hexp_mul, hexp_le1]
    nlinarith only [hprod, hpi, hcosh_ge1, Real.pi_gt_three]
  · have hexp_mul : Real.exp (Real.pi * Real.sinh x) * Real.exp (-Real.pi * Real.sinh x) = 1 := by
      rw [← Real.exp_add, show Real.pi * Real.sinh x + -Real.pi * Real.sinh x = 0 by ring,
        Real.exp_zero]
    have hlog_eq : Real.log (1 + Real.exp (Real.pi * Real.sinh x)) =
        Real.pi * Real.sinh x + Real.log (1 + Real.exp (-Real.pi * Real.sinh x)) := by
      have h1 : 1 + Real.exp (Real.pi * Real.sinh x) =
          Real.exp (Real.pi * Real.sinh x) * (1 + Real.exp (-Real.pi * Real.sinh x)) := by
        nlinarith only [hexp_mul]
      rw [h1, Real.log_mul (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp]
    have hlog_le : Real.log (1 + Real.exp (Real.pi * Real.sinh x)) ≤
        Real.pi * Real.sinh x + Real.exp (-Real.pi * Real.sinh x) := by
      linarith [hlog_eq, Real.log_le_sub_one_of_pos hden_pos]
    have hE_lt1 : Real.exp (-Real.pi * Real.sinh x) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hE_taylor3 : Real.exp (-Real.pi * Real.sinh x) *
        (1 + Real.pi * Real.sinh x + (Real.pi * Real.sinh x) ^ 2 / 2 +
          (Real.pi * Real.sinh x) ^ 3 / 6) ≤ 1 := by
      have hsum := Real.sum_le_exp_of_nonneg hs_gt.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith only [hsum, hexp_mul, hE_pos]
    have hc_sq : (Real.pi * Real.cosh x) ^ 2 = (Real.pi * Real.sinh x) ^ 2 + Real.pi ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq x
      nlinarith only [h, sq_nonneg Real.pi]
    generalize hs_def : Real.pi * Real.sinh x = s
    generalize hE_def : Real.exp (-Real.pi * Real.sinh x) = E
    rw [hs_def] at hs_gt hlog_le hE_taylor3 hc_sq
    rw [hE_def] at hE_pos hE_lt1 hlog_le hE_taylor3 hden_pos
    have hEs : E * s ≤ 1 / 2 := by
      nlinarith only [hE_taylor3, hs_gt, hE_pos, sq_nonneg (s - 1)]
    have hEs2 : E * s ^ 2 ≤ 1 := by
      nlinarith only [hE_taylor3, hs_gt, hE_pos, sq_nonneg (s - 3 / 2)]
    have hEs1 : E * (s + 1) ≤ 1 := by
      nlinarith only [hE_taylor3, hE_pos, sq_nonneg s, pow_nonneg hs_gt.le 3]
    have hE_sum : E * (s + 1) + E ^ 2 ≤ 2 := by
      nlinarith only [hEs1, hE_pos, hE_lt1]
    have hsq : ((s + E) * (1 + E)) ^ 2 ≤ (Real.pi * Real.cosh x) ^ 2 := by
      rw [hc_sq]
      have hrew : ((s + E) * (1 + E)) ^ 2 =
          s ^ 2 + 2 * (E * s ^ 2 + E * s + E * (E * s)) + (E * (s + 1) + E ^ 2) ^ 2 := by ring
      rw [hrew]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
      nlinarith only [hEs, hEs2, hE_sum, hE_pos, hE_lt1, hpi2, sq_nonneg (E * (s + 1) + E ^ 2)]
    have hmul_le : (s + E) * (1 + E) ≤ Real.pi * Real.cosh x := by
      nlinarith only [hsq, hc_pos, hs_gt, hE_pos]
    exact (mul_le_mul_of_nonneg_right hlog_le hden_pos.le).trans hmul_le

private theorem hasDerivAt_deTruncIntegrand (μ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ μ * Real.exp (-Real.pi * μ * Real.sinh t))
      (μ * Real.cosh x ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh x) *
        (Real.sinh x - Real.pi * Real.cosh x ^ 2)) x := by
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ μ)
      (μ * Real.cosh x ^ (μ - 1) * Real.sinh x) x := by
    refine ((Real.hasDerivAt_cosh x).rpow_const (Or.inl hcosh_pos.ne')).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * μ * Real.sinh t))
      (Real.exp (-Real.pi * μ * Real.sinh x) * (-Real.pi * μ * Real.cosh x)) x :=
    ((Real.hasDerivAt_sinh x).const_mul (-Real.pi * μ)).exp
  convert h1.mul h2 using 1
  have hrpow : Real.cosh x ^ μ = Real.cosh x ^ (μ - 1) * Real.cosh x := by
    rw [Real.rpow_sub_one hcosh_pos.ne', div_mul_cancel₀ _ hcosh_pos.ne']
  rw [hrpow]
  ring

/-- For $\mu > 0$, the function $x \mapsto (\cosh x)^\mu e^{-\pi \mu \sinh x}$ is
antitone on $\mathbb{R}$. -/
theorem deTruncIntegrand_antitone {μ : ℝ} (hμ0 : 0 < μ) :
    Antitone (fun x : ℝ ↦ Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x)) := by
  refine antitone_of_deriv_nonpos (fun x ↦ (hasDerivAt_deTruncIntegrand μ x).differentiableAt) ?_
  intro x
  rw [(hasDerivAt_deTruncIntegrand μ x).deriv]
  have h1 : 0 < μ * Real.cosh x ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh x) := by
    have := Real.cosh_pos x
    positivity
  have hsinh_lt_cosh : Real.sinh x < Real.cosh x := by
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith
  have hcosh_ge1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hneg : Real.sinh x - Real.pi * Real.cosh x ^ 2 ≤ 0 := by
    nlinarith only [hsinh_lt_cosh, hcosh_ge1, Real.pi_gt_three]
  exact mul_nonpos_of_nonneg_of_nonpos h1.le hneg

private theorem hasDerivAt_neg_exp_pi_sinh (μ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(Real.exp (-Real.pi * μ * Real.sinh t) / (Real.pi * μ)))
      ((Real.pi * μ / (Real.pi * μ)) *
        (Real.cosh x * Real.exp (-Real.pi * μ * Real.sinh x))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * μ * Real.sinh t))
      (Real.exp (-Real.pi * μ * Real.sinh x) * (-Real.pi * μ * Real.cosh x)) x :=
    ((Real.hasDerivAt_sinh x).const_mul (-Real.pi * μ)).exp
  convert (h1.div_const (Real.pi * μ)).neg using 1
  ring

private theorem tendsto_neg_exp_pi_sinh_atTop {μ : ℝ} (hμ0 : 0 < μ) :
    Tendsto (fun t : ℝ ↦ -(Real.exp (-Real.pi * μ * Real.sinh t) / (Real.pi * μ)))
      atTop (𝓝 0) := by
  have hpiμ : 0 < Real.pi * μ := mul_pos Real.pi_pos hμ0
  have hsinh : Tendsto Real.sinh atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (max 0 (2 * b + 1))] with x hx
    have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
    have hxb : 2 * b + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hexp1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hexp2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.sinh_eq]
    linarith
  have harg : Tendsto (fun t : ℝ ↦ -Real.pi * μ * Real.sinh t) atTop atBot := by
    have h1 := hsinh.const_mul_atTop hpiμ
    have h2 : (fun t : ℝ ↦ -Real.pi * μ * Real.sinh t) = fun t ↦ -(Real.pi * μ * Real.sinh t) := by
      ext t; ring
    rw [h2]
    exact tendsto_neg_atTop_atBot.comp h1
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-Real.pi * μ * Real.sinh t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  simpa using (hexp0.div_const (Real.pi * μ)).neg

private theorem integrableOn_Ioi_cosh_mul_exp {μ : ℝ} (hμ0 : 0 < μ) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.cosh x * Real.exp (-Real.pi * μ * Real.sinh x))
      (Set.Ioi a) := by
  have hpiμ : Real.pi * μ ≠ 0 := (mul_pos Real.pi_pos hμ0).ne'
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ ↦ -(Real.exp (-Real.pi * μ * Real.sinh t) / (Real.pi * μ)))
        (Real.cosh x * Real.exp (-Real.pi * μ * Real.sinh x)) x := by
    intro x _
    simpa [div_self hpiμ] using hasDerivAt_neg_exp_pi_sinh μ x
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun x _ ↦ by positivity) (tendsto_neg_exp_pi_sinh_atTop hμ0)

private theorem integral_Ioi_cosh_mul_exp {μ : ℝ} (hμ0 : 0 < μ) (a : ℝ) :
    ∫ x in Set.Ioi a, Real.cosh x * Real.exp (-Real.pi * μ * Real.sinh x) =
      Real.exp (-Real.pi * μ * Real.sinh a) / (Real.pi * μ) := by
  have hpiμ : Real.pi * μ ≠ 0 := (mul_pos Real.pi_pos hμ0).ne'
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ ↦ -(Real.exp (-Real.pi * μ * Real.sinh t) / (Real.pi * μ)))
        (Real.cosh x * Real.exp (-Real.pi * μ * Real.sinh x)) x := by
    intro x _
    simpa [div_self hpiμ] using hasDerivAt_neg_exp_pi_sinh μ x
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_cosh_mul_exp hμ0 a) (tendsto_neg_exp_pi_sinh_atTop hμ0)
  linarith

/-- For $0 < \mu \le 1$ and any $a \in \mathbb{R}$, the tail integrand
$x \mapsto (\cosh x)^\mu e^{-\pi \mu \sinh x}$ is integrable on `Set.Ioi a`. -/
theorem deTruncIntegrand_integrableOn_Ioi {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x))
      (Set.Ioi a) := by
  refine (integrableOn_Ioi_cosh_mul_exp hμ0 a).mono' ?_ ?_
  · exact ((Real.continuous_cosh.rpow_const (fun _ ↦ Or.inl (Real.cosh_pos _).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_sinh))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : Real.cosh x ^ μ ≤ Real.cosh x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh x) hμ1
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Improper integral upper bound (`\label{lem:truncation}`): for $0 < \mu \le 1$ and $a \ge 0$,
$\int_a^\infty (\cosh x)^\mu e^{-\pi \mu \sinh x} \, dx \le
e^{-\pi \mu \sinh a} / (\pi \mu (\cosh a)^{1 - \mu})$. -/
theorem integral_Ioi_deTruncIntegrand_le {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Set.Ioi a, Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x) ≤
      Real.exp (-Real.pi * μ * Real.sinh a) / (Real.pi * μ * Real.cosh a ^ (1 - μ)) := by
  have hcosha : 0 < Real.cosh a := Real.cosh_pos a
  have hcosha_pow : 0 < Real.cosh a ^ (1 - μ) := Real.rpow_pos_of_pos hcosha _
  have hmono_cosh : MonotoneOn Real.cosh (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
      (fun x _ ↦ Real.differentiable_cosh.differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [Real.deriv_cosh]
    exact (Real.sinh_pos_iff.mpr hx).le
  have hpt : ∀ x ∈ Set.Ioi a,
      Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x) ≤
        (Real.cosh a ^ (1 - μ))⁻¹ *
          (Real.cosh x * Real.exp (-Real.pi * μ * Real.sinh x)) := by
    intro x hx
    have hax : a ≤ x := hx.out.le
    have hcosh_le : Real.cosh a ≤ Real.cosh x := hmono_cosh ha (ha.trans hax) hax
    have hpow_le : Real.cosh a ^ (1 - μ) ≤ Real.cosh x ^ (1 - μ) :=
      Real.rpow_le_rpow hcosha.le hcosh_le (by linarith)
    have hcoshx : 0 < Real.cosh x := Real.cosh_pos x
    have hsplit : Real.cosh x ^ μ = (Real.cosh x ^ (1 - μ))⁻¹ * Real.cosh x := by
      have h1 : Real.cosh x ^ (1 - μ) * Real.cosh x ^ μ = Real.cosh x := by
        rw [← Real.rpow_add hcoshx, sub_add_cancel, Real.rpow_one]
      have hne : Real.cosh x ^ (1 - μ) ≠ 0 := (Real.rpow_pos_of_pos hcoshx _).ne'
      calc Real.cosh x ^ μ
          = (Real.cosh x ^ (1 - μ))⁻¹ * (Real.cosh x ^ (1 - μ) * Real.cosh x ^ μ) := by
            rw [inv_mul_cancel_left₀ hne]
        _ = (Real.cosh x ^ (1 - μ))⁻¹ * Real.cosh x := by rw [h1]
    rw [hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hcosha_pow hpow_le) (by positivity)
  have hint := setIntegral_mono_on (deTruncIntegrand_integrableOn_Ioi hμ0 hμ1 a)
    ((integrableOn_Ioi_cosh_mul_exp hμ0 a).const_mul (Real.cosh a ^ (1 - μ))⁻¹)
    measurableSet_Ioi hpt
  rw [MeasureTheory.integral_const_mul, integral_Ioi_cosh_mul_exp hμ0 a] at hint
  calc ∫ x in Set.Ioi a, Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x)
      ≤ (Real.cosh a ^ (1 - μ))⁻¹ * (Real.exp (-Real.pi * μ * Real.sinh a) / (Real.pi * μ)) := hint
    _ = Real.exp (-Real.pi * μ * Real.sinh a) / (Real.pi * μ * Real.cosh a ^ (1 - μ)) := by
        field_simp [hcosha_pow.ne', Real.pi_ne_zero, hμ0.ne']

/-- Discrete-to-integral comparison for the antitone tail integrand over
$j \in \{n + 1, \dots, N\}$. -/
theorem sum_Icc_deTruncIntegrand_le {μ h : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hh : 0 < h) (n N : ℕ) :
    ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ),
        Real.cosh ((j : ℝ) * h) ^ μ * Real.exp (-Real.pi * μ * Real.sinh ((j : ℝ) * h)) ≤
      Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h)) /
        (Real.pi * μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
  let g : ℝ → ℝ := fun x ↦ Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x)
  have hg_anti : Antitone g := deTruncIntegrand_antitone hμ0
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by dsimp [g]; positivity
  have hg_int : IntegrableOn g (Set.Ioi ((n : ℝ) * h)) :=
    deTruncIntegrand_integrableOn_Ioi hμ0 hμ1 ((n : ℝ) * h)
  have hreindex : ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ), g ((j : ℝ) * h) =
      ∑ k ∈ Finset.range (N - n), g (((n + 1 + k : ℕ) : ℝ) * h) := by
    rcases le_total N n with hNn | hNn
    · have hemp : Finset.Icc ((n : ℤ) + 1) (N : ℤ) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]; omega
      rw [hemp, Finset.sum_empty, Nat.sub_eq_zero_of_le hNn, Finset.range_zero, Finset.sum_empty]
    · refine Finset.sum_bij (fun (j : ℤ) _ ↦ (j - ((n : ℤ) + 1)).toNat) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨(n : ℤ) + 1 + (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · intro j hj; rw [Finset.mem_Icc] at hj; congr 1
        have hcast : ((n + 1 + (j - ((n : ℤ) + 1)).toNat : ℕ) : ℝ) = (j : ℝ) := by
          exact_mod_cast (show ((n + 1 + (j - ((n : ℤ) + 1)).toNat : ℕ) : ℤ) = j by omega)
        rw [hcast]
  have hstep : ∀ M : ℕ, h * ∑ k ∈ Finset.range M, g (((n + 1 + k : ℕ) : ℝ) * h) ≤
      ∫ x in Set.Ioc ((n : ℝ) * h) (((n + M : ℕ) : ℝ) * h), g x := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.add_zero, Set.Ioc_self,
        Measure.restrict_empty, integral_zero_measure, le_rfl]
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      let a0 : ℝ := (n : ℝ) * h
      let a1 : ℝ := ((n + M : ℕ) : ℝ) * h
      let a2 : ℝ := ((n + (M + 1) : ℕ) : ℝ) * h
      have ha01 : a0 ≤ a1 := by
        dsimp [a0, a1]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right n M) hh.le
      have ha12 : a1 ≤ a2 := by
        dsimp [a1, a2]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + M)) hh.le
      have ha2_eq : ((n + 1 + M : ℕ) : ℝ) * h = a2 := by
        dsimp [a2]; push_cast; ring
      have hterm : h * g (((n + 1 + M : ℕ) : ℝ) * h) ≤ ∫ x in Set.Ioc a1 a2, g x := by
        rw [ha2_eq, ← intervalIntegral.integral_of_le ha12]
        have hconst : ∫ _ in a1..a2, g a2 = h * g a2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hsub : a2 - a1 = h := by dsimp [a2, a1]; push_cast; ring
          rw [hsub]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on ha12
          intervalIntegrable_const
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha12).mpr
            ((hg_int.mono_set Set.Ioc_subset_Ioi_self).mono_set
              (Set.Ioc_subset_Ioc_left (b := a2) ha01)))
          (fun x hx ↦ hg_anti hx.2)
      have hunion : Set.Ioc a0 a1 ∪ Set.Ioc a1 a2 = Set.Ioc a0 a2 :=
        Set.Ioc_union_Ioc_eq_Ioc ha01 ha12
      have hdisj : Disjoint (Set.Ioc a0 a1) (Set.Ioc a1 a2) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
      rw [show ∫ x in Set.Ioc a0 a2, g x =
          (∫ x in Set.Ioc a0 a1, g x) + (∫ x in Set.Ioc a1 a2, g x) by
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
          (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set ?_)]
        intro x hx; exact Set.mem_Ioi.mpr (lt_of_le_of_lt ha01 hx.1)]
      exact add_le_add ih hterm
  have hsum_le_int : ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ), g ((j : ℝ) * h) ≤
      (∫ x in Set.Ioi ((n : ℝ) * h), g x) / h := by
    rw [hreindex, le_div_iff₀ hh, mul_comm]
    refine (hstep (N - n)).trans ?_
    exact setIntegral_mono_set hg_int (Eventually.of_forall hg_nonneg)
      (Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Ioi_self hx)
  have hint_le := integral_Ioi_deTruncIntegrand_le hμ0 hμ1 (mul_nonneg (Nat.cast_nonneg n) hh.le)
  calc ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ), g ((j : ℝ) * h)
      ≤ (∫ x in Set.Ioi ((n : ℝ) * h), g x) / h := hsum_le_int
    _ ≤ (Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h)) /
          (Real.pi * μ * Real.cosh ((n : ℝ) * h) ^ (1 - μ))) / h :=
        div_le_div_of_nonneg_right hint_le hh.le
    _ = Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h)) /
          (Real.pi * μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
        field_simp [Real.pi_ne_zero, hμ0.ne', hh.ne',
          (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne']

/-- Pointwise bound on `‖f (deTransform x)‖` from the DE strip growth condition
(`\label{lem:truncation}`). -/
theorem norm_deTransform_decay_le {f : ℂ → ℂ} {cDagger μ : ℝ}
    (hc : 0 < cDagger) (hμ0 : 0 < μ) (x : ℝ)
    (hf : ‖f (deTransform x)‖ ≤ cDagger * |deTransform x| ^ μ * |Real.exp (-deTransform x)| ^ μ) :
    ‖f (deTransform x)‖ ≤
      cDagger * Real.pi ^ μ * Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x) := by
  have hphi_pos : 0 < deTransform x := deTransform_pos x
  have h1 : |deTransform x| ^ μ ≤
      (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x))) ^ μ := by
    rw [abs_of_pos hphi_pos]
    exact Real.rpow_le_rpow hphi_pos.le (log_one_add_exp_pi_sinh_le x) hμ0.le
  have h2 : |Real.exp (-deTransform x)| ^ μ =
      (1 / (1 + Real.exp (Real.pi * Real.sinh x))) ^ μ := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_neg, deTransform_def,
      Real.exp_log (by positivity : 0 < 1 + Real.exp (Real.pi * Real.sinh x)), one_div]
  have hprod : (1 + Real.exp (-Real.pi * Real.sinh x)) *
      (1 + Real.exp (Real.pi * Real.sinh x)) ≥ Real.exp (Real.pi * Real.sinh x) := by
    have hexp_mul : Real.exp (Real.pi * Real.sinh x) * Real.exp (-Real.pi * Real.sinh x) = 1 := by
      rw [← Real.exp_add, show Real.pi * Real.sinh x + -Real.pi * Real.sinh x = 0 by ring,
        Real.exp_zero]
    have hE1 : 0 < Real.exp (-Real.pi * Real.sinh x) := Real.exp_pos _
    have hE2 : 0 < Real.exp (Real.pi * Real.sinh x) := Real.exp_pos _
    nlinarith only [hexp_mul, hE1, hE2]
  have hpow_ge : Real.exp (Real.pi * μ * Real.sinh x) ≤
      ((1 + Real.exp (-Real.pi * Real.sinh x)) *
        (1 + Real.exp (Real.pi * Real.sinh x))) ^ μ := by
    have h1' := Real.rpow_le_rpow (Real.exp_pos _).le hprod hμ0.le
    rw [← Real.exp_mul] at h1'
    convert h1' using 2
    ring
  calc ‖f (deTransform x)‖
      ≤ cDagger * |deTransform x| ^ μ * |Real.exp (-deTransform x)| ^ μ := hf
    _ ≤ cDagger * (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x))) ^ μ *
          (1 / (1 + Real.exp (Real.pi * Real.sinh x))) ^ μ := by
        rw [h2]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hc.le) (by positivity)
    _ = cDagger * ((Real.pi * Real.cosh x) ^ μ /
          ((1 + Real.exp (-Real.pi * Real.sinh x)) *
            (1 + Real.exp (Real.pi * Real.sinh x))) ^ μ) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        ring
    _ ≤ cDagger * ((Real.pi * Real.cosh x) ^ μ / Real.exp (Real.pi * μ * Real.sinh x)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hpow_ge
    _ = cDagger * Real.pi ^ μ * Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x) := by
        rw [Real.mul_rpow Real.pi_pos.le (Real.cosh_pos x).le, div_eq_mul_inv, ← Real.exp_neg]
        ring

/-- Symmetric reflection bound: `‖f (deTransform (-x))‖` obeys the exact same decay estimate as
`‖f (deTransform x)‖`. -/
theorem norm_deTransform_neg_decay_le {f : ℂ → ℂ} {cDagger μ : ℝ}
    (hc : 0 < cDagger) (hμ0 : 0 < μ) (x : ℝ)
    (hf : ‖f (deTransform (-x))‖ ≤
      cDagger * |deTransform (-x)| ^ μ * |Real.exp (-deTransform (-x))| ^ μ) :
    ‖f (deTransform (-x))‖ ≤
      cDagger * Real.pi ^ μ * Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x) := by
  have hphi_pos : 0 < deTransform (-x) := deTransform_pos (-x)
  have h1 : |deTransform (-x)| ^ μ ≤
      (Real.pi * Real.cosh x / (1 + Real.exp (Real.pi * Real.sinh x))) ^ μ := by
    rw [abs_of_pos hphi_pos]
    have hlog := log_one_add_exp_pi_sinh_le (-x)
    simp only [Real.cosh_neg, Real.sinh_neg, mul_neg, neg_mul, neg_neg] at hlog
    rw [deTransform_def, Real.sinh_neg, mul_neg] at hphi_pos ⊢
    exact Real.rpow_le_rpow hphi_pos.le hlog hμ0.le
  have h2 : |Real.exp (-deTransform (-x))| ^ μ =
      (1 / (1 + Real.exp (-Real.pi * Real.sinh x))) ^ μ := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_neg, deTransform_def, Real.sinh_neg, mul_neg,
      Real.exp_log (by positivity : 0 < 1 + Real.exp (-(Real.pi * Real.sinh x))), one_div, neg_mul]
  have hprod : (1 + Real.exp (Real.pi * Real.sinh x)) *
      (1 + Real.exp (-Real.pi * Real.sinh x)) ≥ Real.exp (Real.pi * Real.sinh x) := by
    have hexp_mul : Real.exp (Real.pi * Real.sinh x) * Real.exp (-Real.pi * Real.sinh x) = 1 := by
      rw [← Real.exp_add, show Real.pi * Real.sinh x + -Real.pi * Real.sinh x = 0 by ring,
        Real.exp_zero]
    have hE1 : 0 < Real.exp (-Real.pi * Real.sinh x) := Real.exp_pos _
    have hE2 : 0 < Real.exp (Real.pi * Real.sinh x) := Real.exp_pos _
    nlinarith only [hexp_mul, hE1, hE2]
  have hpow_ge : Real.exp (Real.pi * μ * Real.sinh x) ≤
      ((1 + Real.exp (Real.pi * Real.sinh x)) *
        (1 + Real.exp (-Real.pi * Real.sinh x))) ^ μ := by
    have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hprod hμ0.le
    rw [← Real.exp_mul] at hpow
    convert hpow using 2
    ring
  have hpow_alg :
      (Real.pi * Real.cosh x / (1 + Real.exp (Real.pi * Real.sinh x))) ^ μ *
        (1 / (1 + Real.exp (-Real.pi * Real.sinh x))) ^ μ =
      (Real.pi * Real.cosh x) ^ μ /
        ((1 + Real.exp (Real.pi * Real.sinh x)) *
          (1 + Real.exp (-Real.pi * Real.sinh x))) ^ μ := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  calc ‖f (deTransform (-x))‖
      ≤ cDagger * |deTransform (-x)| ^ μ * |Real.exp (-deTransform (-x))| ^ μ := hf
    _ ≤ cDagger * (Real.pi * Real.cosh x / (1 + Real.exp (Real.pi * Real.sinh x))) ^ μ *
          (1 / (1 + Real.exp (-Real.pi * Real.sinh x))) ^ μ := by
        rw [h2]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hc.le) (by positivity)
    _ = cDagger * ((Real.pi * Real.cosh x) ^ μ /
          ((1 + Real.exp (Real.pi * Real.sinh x)) *
            (1 + Real.exp (-Real.pi * Real.sinh x))) ^ μ) := by
        rw [mul_assoc, hpow_alg]
    _ ≤ cDagger * ((Real.pi * Real.cosh x) ^ μ / Real.exp (Real.pi * μ * Real.sinh x)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hpow_ge
    _ = cDagger * Real.pi ^ μ * Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x) := by
        rw [Real.mul_rpow Real.pi_pos.le (Real.cosh_pos x).le, div_eq_mul_inv, ← Real.exp_neg]
        ring

/-- Symmetric finite-tail truncation error bound (`\label{lem:truncation}`): for any $N \ge n + 1$
and $t \in \mathbb{R}$, the truncated DE-Sinc tails over $\{-N, \dots, -n-1\}$ and
$\{n+1, \dots, N\}$ are bounded uniformly in $N$ and $t$. -/
theorem deSinc_truncation_finset_bound {f : ℂ → ℂ} {cDagger μ h : ℝ}
    (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hh : 0 < h) (n N : ℕ) (t : ℝ)
    (hf : ∀ x : ℝ, ‖f (deTransform x)‖ ≤
      cDagger * |deTransform x| ^ μ * |Real.exp (-deTransform x)| ^ μ) :
    ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (-(n : ℤ) - 1),
        f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ) +
      ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ),
        f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ)‖ ≤
      (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
  let g : ℝ → ℝ := fun x ↦ Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x)
  have hterm_le : ∀ j : ℤ,
      ‖f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ)‖ ≤
        ‖f (deTransform ((j : ℝ) * h))‖ := by
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sincBasis_le_one j h (deInv t))
  have hneg_sum : ∑ j ∈ Finset.Icc (-(N : ℤ)) (-(n : ℤ) - 1),
      ‖f (deTransform ((j : ℝ) * h))‖ ≤
      cDagger * Real.pi ^ μ * ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ), g ((j : ℝ) * h) := by
    have hbij : ∑ j ∈ Finset.Icc (-(N : ℤ)) (-(n : ℤ) - 1),
        ‖f (deTransform ((j : ℝ) * h))‖ =
        ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ), ‖f (deTransform (-((j : ℝ) * h)))‖ := by
      refine Finset.sum_bij (fun (j : ℤ) _ ↦ -j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ heq; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨-j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; congr 2; push_cast; ring
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdec := norm_deTransform_neg_decay_le hc hμ0 ((j : ℝ) * h) (hf _)
    dsimp [g]; linarith
  have hpos_sum : ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ),
      ‖f (deTransform ((j : ℝ) * h))‖ ≤
      cDagger * Real.pi ^ μ * ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ), g ((j : ℝ) * h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdec := norm_deTransform_decay_le hc hμ0 ((j : ℝ) * h) (hf _)
    dsimp [g]; linarith
  have htail := sum_Icc_deTruncIntegrand_le hμ0 hμ1 hh n N
  have hpi_sub : Real.pi ^ μ / Real.pi = Real.pi ^ (μ - 1) := by
    rw [Real.rpow_sub_one Real.pi_ne_zero]
  calc ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (-(n : ℤ) - 1),
          f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ) +
        ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ),
          f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ)‖
      ≤ ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (-(n : ℤ) - 1),
            f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ)‖ +
        ‖∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ),
            f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ)‖ := norm_add_le _ _
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (-(n : ℤ) - 1),
          ‖f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ)‖ +
        ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ),
          ‖f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ)‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (-(n : ℤ) - 1), ‖f (deTransform ((j : ℝ) * h))‖ +
        ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ), ‖f (deTransform ((j : ℝ) * h))‖ :=
        add_le_add (Finset.sum_le_sum fun j _ ↦ hterm_le j)
          (Finset.sum_le_sum fun j _ ↦ hterm_le j)
    _ ≤ 2 * (cDagger * Real.pi ^ μ) *
          ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (N : ℤ), g ((j : ℝ) * h) := by
        linarith
    _ ≤ 2 * (cDagger * Real.pi ^ μ) *
          (Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h)) /
            (Real.pi * μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
          (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
        rw [← hpi_sub]
        field_simp [Real.pi_ne_zero, hμ0.ne', hh.ne',
          (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne']

/-- Infinite `tsum` truncation error bound (`\label{lem:truncation}`) under real-axis DE growth. -/
theorem deSinc_truncation_tsum_bound {f : ℂ → ℂ} {cDagger μ h : ℝ}
    (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hh : 0 < h) (n : ℕ) (t : ℝ)
    (hf : ∀ x : ℝ, ‖f (deTransform x)‖ ≤
      cDagger * |deTransform x| ^ μ * |Real.exp (-deTransform x)| ^ μ) :
    ‖(∑' k : ℕ, f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)) +
      (∑' k : ℕ, f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ))‖ ≤
      (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
  let g : ℝ → ℝ := fun x ↦ Real.cosh x ^ μ * Real.exp (-Real.pi * μ * Real.sinh x)
  let b : ℕ → ℝ := fun k ↦ cDagger * Real.pi ^ μ * g (((n + 1 + k : ℕ) : ℝ) * h)
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by dsimp [b, g]; positivity
  have hrange_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, b k ≤
      (cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
    intro M
    dsimp [b]
    rw [← Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.range M, g (((n + 1 + k : ℕ) : ℝ) * h) =
        ∑ j ∈ Finset.Icc ((n : ℤ) + 1) ((n + M : ℕ) : ℤ), g ((j : ℝ) * h) := by
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ (n : ℤ) + 1 + (k : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        refine ⟨(j - ((n : ℤ) + 1)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; congr 1
    rw [hsum_eq]
    have hpi_sub : Real.pi ^ μ / Real.pi = Real.pi ^ (μ - 1) := by
      rw [Real.rpow_sub_one Real.pi_ne_zero]
    calc cDagger * Real.pi ^ μ *
          ∑ j ∈ Finset.Icc ((n : ℤ) + 1) ((n + M : ℕ) : ℤ), g ((j : ℝ) * h)
        ≤ cDagger * Real.pi ^ μ *
            (Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h)) /
              (Real.pi * μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ))) :=
          mul_le_mul_of_nonneg_left (sum_Icc_deTruncIntegrand_le hμ0 hμ1 hh n (n + M))
            (by positivity)
      _ = (cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
            (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
          rw [← hpi_sub]
          field_simp [Real.pi_ne_zero, hμ0.ne', hh.ne',
            (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne']
  have hb_sum : Summable b := summable_of_sum_range_le hb_nonneg hrange_le
  have hb_tsum : ∑' k : ℕ, b k ≤
      (cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) :=
    Real.tsum_le_of_sum_range_le hb_nonneg hrange_le
  have hneg_dom : ∀ k : ℕ,
      ‖f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)‖ ≤ b k := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_of_le_one_right (norm_nonneg (f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h))))
      (abs_sincBasis_le_one (-((n + 1 + k : ℕ) : ℤ)) h (deInv t))
    have harg : -((n + 1 + k : ℕ) : ℝ) * h = -(((n + 1 + k : ℕ) : ℝ) * h) := by ring
    rw [harg] at h1 ⊢
    dsimp [b, g]
    rw [← mul_assoc]
    exact h1.trans (norm_deTransform_neg_decay_le hc hμ0 (((n + 1 + k : ℕ) : ℝ) * h) (hf _))
  have hpos_dom : ∀ k : ℕ,
      ‖f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ)‖ ≤ b k := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_of_le_one_right
      (norm_nonneg (f (deTransform (((n + 1 + k : ℕ) : ℝ) * h))))
      (abs_sincBasis_le_one ((n + 1 + k : ℕ) : ℤ) h (deInv t))
    dsimp [b, g]
    rw [← mul_assoc]
    exact h1.trans (norm_deTransform_decay_le hc hμ0 (((n + 1 + k : ℕ) : ℝ) * h) (hf _))
  have hneg_summable : Summable (fun k : ℕ ↦
      ‖f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)‖) :=
    hb_sum.of_norm_bounded (by simpa using hneg_dom)
  have hpos_summable : Summable (fun k : ℕ ↦
      ‖f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ)‖) :=
    hb_sum.of_norm_bounded (by simpa using hpos_dom)
  have hneg_norm := norm_tsum_le_tsum_norm hneg_summable
  have hpos_norm := norm_tsum_le_tsum_norm hpos_summable
  have hneg_le : ∑' k : ℕ, ‖f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
      (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)‖ ≤ ∑' k : ℕ, b k :=
    hneg_summable.tsum_le_tsum hneg_dom hb_sum
  have hpos_le : ∑' k : ℕ, ‖f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
      (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ)‖ ≤ ∑' k : ℕ, b k :=
    hpos_summable.tsum_le_tsum hpos_dom hb_sum
  have htwo_eq :
      (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) =
      2 * ((cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ))) := by ring
  calc ‖(∑' k : ℕ, f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
          (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)) +
        (∑' k : ℕ, f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
          (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ))‖
      ≤ ‖∑' k : ℕ, f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
            (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)‖ +
        ‖∑' k : ℕ, f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
            (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ)‖ := norm_add_le _ _
    _ ≤ (∑' k : ℕ, b k) + (∑' k : ℕ, b k) :=
        add_le_add (hneg_norm.trans hneg_le) (hpos_norm.trans hpos_le)
    _ ≤ (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
          (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
        rw [htwo_eq]; linarith only [hb_tsum]

/-- Truncation error bound (`\label{lem:truncation}`) assuming the growth condition
$|f(z)| \le C_\ddagger |z|^\mu |e^{-z}|^\mu$ holds for all $z \in \phi(\mathscr{D}_d)$
with $0 < d < \pi / 2$. -/
theorem deSinc_truncation_bound_of_mem_deDomain {f : ℂ → ℂ} {d cDagger μ h : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hh : 0 < h) (n : ℕ) (t : ℝ)
    (hf : ∀ z ∈ deDomain d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ) :
    ‖(∑' k : ℕ, f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)) +
      (∑' k : ℕ, f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ))‖ ≤
      (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := by
  refine deSinc_truncation_tsum_bound hc hμ0 hμ1 hh n t fun x ↦ ?_
  have hx_mem : (deTransform x : ℂ) ∈ deDomain d := by
    refine ⟨(x : ℂ), ?_, deTransformC_ofReal x⟩
    rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]
    exact hd0
  have h1 := hf (deTransform x : ℂ) hx_mem
  have hnorm1 : ‖(deTransform x : ℂ)‖ = |deTransform x| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hnorm2 : ‖Complex.exp (-(deTransform x : ℂ))‖ = |Real.exp (-deTransform x)| := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm1, hnorm2] at h1

/-! ### 2. Monotonicity Propositions of Section 5.3 (`\label{prop:OkayamaKawai}`, `\label{prop:p}`,
`\label{prop:w}`) -/

/-- Auxiliary function $\tilde{q}(x) = x / \mathrm{arsinh}\, x$ (`\label{prop:OkayamaKawai}`,
Okayama & Kawai 2023, Proposition 7). -/
noncomputable def tildeQ (x : ℝ) : ℝ :=
  x / Real.arsinh x

/-- Definitional expansion of `tildeQ`. -/
theorem tildeQ_def (x : ℝ) : tildeQ x = x / Real.arsinh x :=
  rfl

private theorem sinh_lt_mul_cosh {t : ℝ} (ht : 0 < t) : Real.sinh t < t * Real.cosh t := by
  let ψ : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
  have hderiv : ∀ u : ℝ, HasDerivAt ψ (u * Real.sinh u) u := by
    intro u
    refine (((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub
      (Real.hasDerivAt_sinh u)).congr_deriv ?_
    simp only [id_eq]; ring
  have hmono : StrictMonoOn ψ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hderiv u).deriv]
    exact mul_pos hu (Real.sinh_pos_iff.mpr hu)
  have h0 : ψ 0 < ψ t := hmono le_rfl ht.le ht
  dsimp [ψ] at h0
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- $\tilde{q}(x) = x / \mathrm{arsinh}\, x$ is strictly increasing on $(0, \infty)$
(`\label{prop:OkayamaKawai}`, Okayama & Kawai 2023, Proposition 7). -/
theorem strictMonoOn_tildeQ : StrictMonoOn tildeQ (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt tildeQ
        ((Real.arsinh x - x * (Real.sqrt (1 + x ^ 2))⁻¹) / Real.arsinh x ^ 2) x := by
    intro x hx
    have hars_pos : 0 < Real.arsinh x := Real.arsinh_pos_iff.mpr hx
    refine ((hasDerivAt_id x).div (Real.hasDerivAt_arsinh x) hars_pos.ne').congr_deriv ?_
    simp only [id_eq, one_mul]
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hderiv x hx).deriv]
  have hars_pos : 0 < Real.arsinh x := Real.arsinh_pos_iff.mpr hx
  have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnum : 0 < Real.arsinh x - x * (Real.sqrt (1 + x ^ 2))⁻¹ := by
    have h1 := sinh_lt_mul_cosh hars_pos
    rw [Real.sinh_arsinh, Real.cosh_arsinh] at h1
    have h2 : x * (Real.sqrt (1 + x ^ 2))⁻¹ < Real.arsinh x := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hsqrt_pos]
      exact h1
    linarith
  exact div_pos hnum (sq_pos_of_pos hars_pos)

/-- $\tilde{q}(x) = x / \mathrm{arsinh}\, x$ is monotone on $(0, \infty)$
(`\label{prop:OkayamaKawai}`). -/
theorem monotoneOn_tildeQ : MonotoneOn tildeQ (Set.Ioi 0) :=
  strictMonoOn_tildeQ.monotoneOn

/-- Auxiliary function $\tilde{p}(x) = (\mathrm{arsinh}\, x / x)\sqrt{1 + x^2}$
(`\label{prop:p}`). -/
noncomputable def tildeP (x : ℝ) : ℝ :=
  (Real.arsinh x / x) * Real.sqrt (1 + x ^ 2)

/-- Definitional expansion of `tildeP`. -/
theorem tildeP_def (x : ℝ) : tildeP x = (Real.arsinh x / x) * Real.sqrt (1 + x ^ 2) :=
  rfl

private theorem id_lt_sinh {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  let ψ : ℝ → ℝ := fun u ↦ Real.sinh u - u
  have hderiv : ∀ u : ℝ, HasDerivAt ψ (Real.cosh u - 1) u := fun u ↦
    (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
  have hmono : StrictMonoOn ψ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hderiv u).deriv]
    linarith [Real.one_lt_cosh.mpr hu.ne']
  have h0 : ψ 0 < ψ t := hmono le_rfl ht.le ht
  dsimp [ψ] at h0
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

/-- $\tilde{p}(x) = (\mathrm{arsinh}\, x / x)\sqrt{1 + x^2}$ is strictly increasing on $(0, \infty)$
(`\label{prop:p}`, matching the derivative proof in Section 5.3). -/
theorem strictMonoOn_tildeP : StrictMonoOn tildeP (Set.Ioi 0) := by
  let r : ℝ → ℝ := fun t ↦ (t * Real.cosh t) / Real.sinh t
  have hr_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt r ((Real.cosh t * Real.sinh t - t) / Real.sinh t ^ 2) t := by
    intro t ht
    have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hnum : HasDerivAt (fun u : ℝ ↦ u * Real.cosh u) (Real.cosh t + t * Real.sinh t) t := by
      refine ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).congr_deriv ?_
      simp only [id_eq, one_mul]
    refine (hnum.div (Real.hasDerivAt_sinh t) hsinh_pos.ne').congr_deriv ?_
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    congr 1
    linear_combination -t * hcs
  have hr_mono : StrictMonoOn r (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ioi] at ht
    rw [(hr_deriv t ht).deriv]
    have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hcosh_gt1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr ht.ne'
    have ht_lt : t < Real.sinh t := id_lt_sinh ht
    have hnum : 0 < Real.cosh t * Real.sinh t - t := by nlinarith only [hsinh_pos, hcosh_gt1, ht_lt]
    exact div_pos hnum (sq_pos_of_pos hsinh_pos)
  have hcomp : StrictMonoOn (r ∘ Real.arsinh) (Set.Ioi 0) :=
    hr_mono.comp (Real.arsinh_strictMono.strictMonoOn (s := Set.Ioi 0))
      (fun _ hx ↦ Set.mem_Ioi.mpr (Real.arsinh_pos_iff.mpr hx))
  intro x hx y hy hxy
  have heq : ∀ z : ℝ, tildeP z = (r ∘ Real.arsinh) z := by
    intro z
    dsimp [tildeP, r]
    rw [Real.cosh_arsinh, Real.sinh_arsinh]
    ring
  rw [heq x, heq y]
  exact hcomp hx hy hxy

/-- $\tilde{p}(x) = (\mathrm{arsinh}\, x / x)\sqrt{1 + x^2}$ is monotone on $(0, \infty)$
(`\label{prop:p}`). -/
theorem monotoneOn_tildeP : MonotoneOn tildeP (Set.Ioi 0) :=
  strictMonoOn_tildeP.monotoneOn

/-- Concrete witness `tildeP 1 < tildeP 2` showing that `tildeP` is strictly increasing rather
than decreasing on $(0, \infty)$ (erratum for the statement text of `\label{prop:p}`). -/
theorem erratum_tildeP_not_antitone : tildeP 1 < tildeP 2 ∧ ¬ AntitoneOn tildeP (Set.Ioi 0) := by
  have hlt : tildeP 1 < tildeP 2 :=
    strictMonoOn_tildeP (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr zero_lt_two) one_lt_two
  refine ⟨hlt, fun hanti ↦ ?_⟩
  exact not_le_of_gt hlt (hanti (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr zero_lt_two) one_le_two)

/-- Auxiliary weight function $w(x) = (1 + x^2)\exp(-2\pi x(1 - 1 / \mathrm{arsinh}\, x))$
(`\label{prop:w}`). -/
noncomputable def deTruncWeight (x : ℝ) : ℝ :=
  (1 + x ^ 2) * Real.exp (-2 * Real.pi * x * (1 - 1 / Real.arsinh x))

/-- Definitional expansion of `deTruncWeight`. -/
theorem deTruncWeight_def (x : ℝ) :
    deTruncWeight x = (1 + x ^ 2) * Real.exp (-2 * Real.pi * x * (1 - 1 / Real.arsinh x)) :=
  rfl

private theorem hasDerivAt_tanh_self (t : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := by
  have heq : Real.tanh = fun u : ℝ ↦ Real.sinh u / Real.cosh u :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
    (Real.cosh_pos t).ne').congr_deriv ?_
  have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  rw [← one_div]
  congr 1
  nlinarith only [hcs]

private theorem auxV_gt_half_sq {t : ℝ} (ht : 0 < t) : t ^ 2 / 2 < t ^ 2 - t + Real.tanh t := by
  have htanh_lt_id : ∀ u : ℝ, 0 < u → Real.tanh u < u := by
    intro u hu
    let ψ : ℝ → ℝ := fun s ↦ s - Real.tanh s
    have hderiv : ∀ s : ℝ, HasDerivAt ψ (1 - (Real.cosh s ^ 2)⁻¹) s := fun s ↦
      (hasDerivAt_id s).sub (hasDerivAt_tanh_self s)
    have hmono : StrictMonoOn ψ (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) ?_
      intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s).deriv]
      have hgt1 : 1 < Real.cosh s ^ 2 := by
        have := Real.one_lt_cosh.mpr hs.ne'
        nlinarith only [this, Real.cosh_pos s]
      have hinv_lt1 : (Real.cosh s ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
      linarith
    have h0 : ψ 0 < ψ u := hmono le_rfl hu.le hu
    dsimp [ψ] at h0
    simp only [Real.tanh_zero, sub_self] at h0
    linarith
  have htanh_lt_one : ∀ u : ℝ, 0 < u → Real.tanh u < 1 := by
    intro u hu
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u)]
    have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
    rw [Real.sinh_eq, Real.cosh_eq]; linarith
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - u + Real.tanh u
  let g' : ℝ → ℝ := fun u ↦ u - 1 + (Real.cosh u ^ 2)⁻¹
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) u u := by
      refine ((hasDerivAt_pow 2 u).div_const 2).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    refine ((hpow2.sub (hasDerivAt_id u)).add (hasDerivAt_tanh_self u)).congr_deriv ?_
    dsimp [g']
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hg_deriv u).deriv]
    dsimp [g']
    have hcs : 1 - (Real.cosh u ^ 2)⁻¹ = Real.tanh u ^ 2 := by
      have h1 := Real.cosh_sq_sub_sinh_sq u
      have hne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp [hne]
      linarith
    have hpos_tanh : 0 < Real.tanh u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
    have h1 := htanh_lt_id u hu
    have h2 := htanh_lt_one u hu
    have hsq_lt : Real.tanh u ^ 2 < u := by nlinarith only [hpos_tanh, h1, h2]
    linarith
  have hg0 : g 0 < g t := hg_mono le_rfl ht.le ht
  dsimp [g] at hg0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self,
    Real.tanh_zero, add_zero] at hg0
  linarith

/-- $w(x) = (1 + x^2)\exp(-2\pi x(1 - 1 / \mathrm{arsinh}\, x))$ is strictly decreasing on
$(0, \infty)$ (`\label{prop:w}`; correcting the sign of the leading `-x` term in the derivative
display of Section 5.3). -/
theorem strictAntiOn_deTruncWeight : StrictAntiOn deTruncWeight (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt deTruncWeight
        (-2 * (-x + Real.pi * (1 + x ^ 2) / Real.arsinh x ^ 2 *
          (Real.arsinh x ^ 2 - Real.arsinh x + Real.tanh (Real.arsinh x))) *
          Real.exp (-2 * Real.pi * x * (1 - 1 / Real.arsinh x))) x := by
    intro x hx
    have hars_pos : 0 < Real.arsinh x := Real.arsinh_pos_iff.mpr hx
    have hars_ne : Real.arsinh x ≠ 0 := hars_pos.ne'
    have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := hsqrt_pos.ne'
    have hinv_ars : HasDerivAt (fun u : ℝ ↦ 1 - 1 / Real.arsinh u)
        ((Real.sqrt (1 + x ^ 2))⁻¹ / Real.arsinh x ^ 2) x := by
      have hfn : (fun u : ℝ ↦ 1 - 1 / Real.arsinh u) = fun u : ℝ ↦ 1 - (Real.arsinh u)⁻¹ := by
        ext u; rw [one_div]
      rw [hfn]
      refine (((Real.hasDerivAt_arsinh x).inv hars_ne).const_sub 1).congr_deriv ?_
      ring
    have hexp_arg : HasDerivAt (fun u : ℝ ↦ -2 * Real.pi * u * (1 - 1 / Real.arsinh u))
        (-2 * Real.pi * (1 - 1 / Real.arsinh x) +
          -2 * Real.pi * x * ((Real.sqrt (1 + x ^ 2))⁻¹ / Real.arsinh x ^ 2)) x := by
      refine (((hasDerivAt_id x).const_mul (-2 * Real.pi)).mul hinv_ars).congr_deriv ?_
      simp only [id_eq, mul_one]
    have hpoly : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * x) x := by
      refine ((hasDerivAt_pow 2 x).const_add 1).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    refine (hpoly.mul hexp_arg.exp).congr_deriv ?_
    have htanh_ars : Real.tanh (Real.arsinh x) = x / Real.sqrt (1 + x ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh]
    rw [htanh_ars]
    field_simp [hars_ne, hsqrt_ne]
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hderiv x hx).deriv]
  have hars_pos : 0 < Real.arsinh x := Real.arsinh_pos_iff.mpr hx
  have hv_gt : Real.arsinh x ^ 2 / 2 <
      Real.arsinh x ^ 2 - Real.arsinh x + Real.tanh (Real.arsinh x) :=
    auxV_gt_half_sq hars_pos
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1x_pos : 0 < 1 + x ^ 2 := by positivity
  have hfac_pos : 0 < Real.pi * (1 + x ^ 2) / Real.arsinh x ^ 2 := by positivity
  have hterm_gt : Real.pi * (1 + x ^ 2) / 2 <
      Real.pi * (1 + x ^ 2) / Real.arsinh x ^ 2 *
        (Real.arsinh x ^ 2 - Real.arsinh x + Real.tanh (Real.arsinh x)) := by
    have h1 := mul_lt_mul_of_pos_left hv_gt hfac_pos
    have h2 : Real.pi * (1 + x ^ 2) / Real.arsinh x ^ 2 * (Real.arsinh x ^ 2 / 2) =
        Real.pi * (1 + x ^ 2) / 2 := by
      field_simp [hars_pos.ne']
    linarith
  have hbracket : 0 < -x + Real.pi * (1 + x ^ 2) / Real.arsinh x ^ 2 *
      (Real.arsinh x ^ 2 - Real.arsinh x + Real.tanh (Real.arsinh x)) := by
    nlinarith only [hterm_gt, hpi, h1x_pos, sq_nonneg (x - 1 / 3)]
  have hexp_pos : 0 < Real.exp (-2 * Real.pi * x * (1 - 1 / Real.arsinh x)) := Real.exp_pos _
  nlinarith only [hbracket, hexp_pos]

/-- $w(x) = (1 + x^2)\exp(-2\pi x(1 - 1 / \mathrm{arsinh}\, x))$ is antitone on $(0, \infty)$
(`\label{prop:w}`). -/
theorem antitoneOn_deTruncWeight : AntitoneOn deTruncWeight (Set.Ioi 0) :=
  strictAntiOn_deTruncWeight.antitoneOn

/-! ### 3. Explicit Constant Assembly (`\label{thm:DE-Sinc-with-constant}`, `\label{eq:Cast}`) -/

/-- Exact explicit error constant obtained from evaluating
$\frac{2 C_\ddagger \pi^{\mu-1}}{d \tilde{p}(d/\mu)} \{w(d/\mu)\}^{\mu/2}$ in Section 5.3
(retaining $(1 + (d/\mu)^2)^{(1-\mu)/2}$ in the denominator, which is bounded below by
$(1 + d/\mu)^{(1-\mu)/2}$ in `\label{eq:Cast}` whenever $d/\mu \ge 1$). -/
noncomputable def deSincConstExact (cDagger d μ : ℝ) : ℝ :=
  (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
    (2 / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ))) *
        Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) +
      Real.exp (-Real.pi * d * (Real.arsinh (d / μ) - 1) / Real.arsinh (d / μ)) /
        (Real.arsinh (d / μ) * (1 + (d / μ) ^ 2) ^ ((1 - μ) / 2)))

/-- Definitional expansion of `deSincConstExact`. -/
theorem deSincConstExact_def (cDagger d μ : ℝ) :
    deSincConstExact cDagger d μ =
      (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
        (2 / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ))) *
            Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) +
          Real.exp (-Real.pi * d * (Real.arsinh (d / μ) - 1) / Real.arsinh (d / μ)) /
            (Real.arsinh (d / μ) * (1 + (d / μ) ^ 2) ^ ((1 - μ) / 2))) :=
  rfl

private theorem cos_pos_and_cos_pi_half_sin_pos {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2) :
    0 < Real.cos d ∧ 0 < Real.cos ((Real.pi / 2) * Real.sin d) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith, hd⟩
  have hsd0 : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsd1 : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (y := Real.pi / 2)
        (by linarith [Real.pi_pos]) le_rfl hd
  have hφ_pos : 0 < (Real.pi / 2) * Real.sin d := by positivity
  have hφ_lt : (Real.pi / 2) * Real.sin d < Real.pi / 2 := by nlinarith only [hpi, hsd1]
  have hcosφ : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt⟩
  exact ⟨hcosd, hcosφ⟩

private theorem truncation_term_eq_tildeP_deTruncWeight {cDagger d μ : ℝ}
    (hd0 : 0 < d) (hμ0 : 0 < μ) {x : ℝ} (hx : 0 < x) :
    (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * x)) /
        (d * (Real.arsinh x / x) * (1 + x ^ 2) ^ ((1 - μ) / 2)) =
      (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
        (μ / (d * tildeP x) * deTruncWeight x ^ (μ / 2)) *
        Real.exp (-Real.pi * μ * x / Real.arsinh x) := by
  have hars_pos : 0 < Real.arsinh x := Real.arsinh_pos_iff.mpr hx
  have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1x_pos : 0 < 1 + x ^ 2 := by positivity
  have hpi_pow : Real.pi ^ (μ - 1) = (Real.pi ^ (1 - μ))⁻¹ := by
    rw [← Real.rpow_neg Real.pi_pos.le, neg_sub]
  have hw_rpow : deTruncWeight x ^ (μ / 2) =
      (1 + x ^ 2) ^ (μ / 2) * Real.exp (-Real.pi * μ * x * (1 - 1 / Real.arsinh x)) := by
    rw [deTruncWeight_def, Real.mul_rpow h1x_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have h1x_split : (1 + x ^ 2) ^ (μ / 2) / Real.sqrt (1 + x ^ 2) =
      ((1 + x ^ 2) ^ ((1 - μ) / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1x_pos.le, ← Real.rpow_sub h1x_pos]
    congr 1
    ring
  have hexp_split : Real.exp (-Real.pi * μ * x) =
      Real.exp (-Real.pi * μ * x * (1 - 1 / Real.arsinh x)) *
        Real.exp (-Real.pi * μ * x / Real.arsinh x) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hars_pos.ne']
    ring
  rw [tildeP_def, hw_rpow, hpi_pow, hexp_split]
  have hp_ne : Real.arsinh x / x * Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  have h1x_ne : (1 + x ^ 2) ^ ((1 - μ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1x_pos _).ne'
  have hpi_ne : Real.pi ^ (1 - μ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  calc (2 * cDagger * (Real.pi ^ (1 - μ))⁻¹ *
        (Real.exp (-Real.pi * μ * x * (1 - 1 / Real.arsinh x)) *
          Real.exp (-Real.pi * μ * x / Real.arsinh x))) /
        (d * (Real.arsinh x / x) * (1 + x ^ 2) ^ ((1 - μ) / 2))
      = (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
          (μ / (d * (Real.arsinh x / x)) *
            (((1 + x ^ 2) ^ ((1 - μ) / 2))⁻¹ *
              Real.exp (-Real.pi * μ * x * (1 - 1 / Real.arsinh x)))) *
          Real.exp (-Real.pi * μ * x / Real.arsinh x) := by
        field_simp [hμ0.ne', hd0.ne', hpi_ne, hars_pos.ne', hx.ne', h1x_ne]
    _ = (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
          (μ / (d * (Real.arsinh x / x * Real.sqrt (1 + x ^ 2))) *
            ((1 + x ^ 2) ^ (μ / 2) * Real.exp (-Real.pi * μ * x * (1 - 1 / Real.arsinh x)))) *
          Real.exp (-Real.pi * μ * x / Real.arsinh x) := by
        rw [← h1x_split]
        field_simp [hd0.ne', hars_pos.ne', hx.ne', hsqrt_pos.ne', hp_ne]

/-- Exact explicit constant assembly from Section 5.3 (`\label{thm:DE-Sinc-with-constant}`):
for all $0 < d < \pi / 2$, $0 < \mu \le 1$, $c_\ddagger > 0$, $n \ge 1$, and
$h = \mathrm{deStep}\, d\, \mu\, n$, the sum of the discretization and truncation error bounds is
at most
`deSincConstExact cDagger d μ *`
`Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))`. -/
theorem deSinc_const_reduction_exact
    {d μ cDagger : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hμ0 : 0 < μ) (_hμ1 : μ ≤ 1)
    (hc : 0 < cDagger) {n : ℕ} (hn : 1 ≤ n) :
    let h := deStep d μ n
    (4 * cDagger * Real.exp (-Real.pi * d / h)) /
      (Real.pi ^ (2 - μ) * d * μ * (1 - Real.exp (-2 * Real.pi * d / h)) *
        Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) +
    (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
      (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) ≤
      deSincConstExact cDagger d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  intro h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x1 : ℝ := d / μ
  let xn : ℝ := d * (n : ℝ) / μ
  have hx1 : 0 < x1 := by dsimp [x1]; positivity
  have hxn : 0 < xn := by dsimp [xn]; positivity
  have hx1_le_xn : x1 ≤ xn := by
    dsimp [x1, xn]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hd0.le hn_ge1) hμ0.le
  have hnh : (n : ℝ) * h = Real.arsinh xn := nat_mul_deStep d μ hn
  have hars1 : 0 < Real.arsinh x1 := Real.arsinh_pos_iff.mpr hx1
  have harsn : 0 < Real.arsinh xn := Real.arsinh_pos_iff.mpr hxn
  obtain ⟨hcosd, hcosφ⟩ := cos_pos_and_cos_pi_half_sin_pos hd0 hd
  have hcos_fac_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) *
      Real.cos d ^ (1 + μ) :=
    mul_pos (Real.rpow_pos_of_pos hcosφ _) (Real.rpow_pos_of_pos hcosd _)
  -- Term 1: monotonicity of tildeQ
  have hq_le : tildeQ x1 ≤ tildeQ xn := monotoneOn_tildeQ hx1 hxn hx1_le_xn
  have hdh_eq : d / h = μ * tildeQ xn := by
    dsimp [h, xn]
    rw [deStep_def, tildeQ_def]
    field_simp [hn_pos.ne', hμ0.ne', harsn.ne']
  have hd1_eq : d / Real.arsinh x1 = μ * tildeQ x1 := by
    rw [tildeQ_def]; dsimp [x1]; field_simp [hμ0.ne', hars1.ne']
  have harg_le : 2 * Real.pi * d / Real.arsinh x1 ≤ 2 * Real.pi * d / h := by
    rw [show 2 * Real.pi * d / Real.arsinh x1 = 2 * Real.pi * (d / Real.arsinh x1) by ring,
      show 2 * Real.pi * d / h = 2 * Real.pi * (d / h) by ring, hd1_eq, hdh_eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq_le hμ0.le) (by positivity)
  have hexp_le : Real.exp (-2 * Real.pi * d / h) ≤
      Real.exp (-2 * Real.pi * d / Real.arsinh x1) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring,
      show -2 * Real.pi * d / Real.arsinh x1 = -(2 * Real.pi * d / Real.arsinh x1) by ring]
    exact neg_le_neg harg_le
  have hden1_pos : 0 < 1 - Real.exp (-2 * Real.pi * d / Real.arsinh x1) := by
    have hlt : Real.exp (-2 * Real.pi * d / Real.arsinh x1) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) hars1)
    linarith
  have hden1_le : 1 - Real.exp (-2 * Real.pi * d / Real.arsinh x1) ≤
      1 - Real.exp (-2 * Real.pi * d / h) := by linarith
  have hexp_num : Real.exp (-Real.pi * d / h) =
      Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh xn) := by
    congr 1
    dsimp [h, xn]
    rw [deStep_def]
    field_simp [hn_pos.ne', harsn.ne']
  have hpi2 : Real.pi ^ (2 - μ) = Real.pi * Real.pi ^ (1 - μ) := by
    have h1 : Real.pi ^ (2 - μ) = Real.pi ^ ((1 : ℝ) + (1 - μ)) := by congr 1; ring
    rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one]
  have hterm1 : (4 * cDagger * Real.exp (-Real.pi * d / h)) /
      (Real.pi ^ (2 - μ) * d * μ * (1 - Real.exp (-2 * Real.pi * d / h)) *
        Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) ≤
      (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
        (2 / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / Real.arsinh x1)) *
          Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ))) *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh xn) := by
    rw [hexp_num, hpi2]
    have hrew_lhs : (4 * cDagger * Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh xn)) /
        (Real.pi * Real.pi ^ (1 - μ) * d * μ * (1 - Real.exp (-2 * Real.pi * d / h)) *
          Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) =
        (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
          (2 / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / h)) *
            Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ))) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh xn) := by
      have h1 : Real.pi ^ (1 - μ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have h2 : 1 - Real.exp (-2 * Real.pi * d / h) ≠ 0 := (lt_of_lt_of_le hden1_pos hden1_le).ne'
      field_simp [Real.pi_ne_zero, h1, hd0.ne', hμ0.ne', h2, hcos_fac_pos.ne']
      ring
    rw [hrew_lhs]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Real.exp_pos _).le
    refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
    have hden_eq1 : Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / Real.arsinh x1)) *
        Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ) =
        (Real.pi * d * (Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ))) *
          (1 - Real.exp (-2 * Real.pi * d / Real.arsinh x1)) := by ring
    have hden_eq2 : Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / h)) *
        Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ) =
        (Real.pi * d * (Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ))) *
          (1 - Real.exp (-2 * Real.pi * d / h)) := by ring
    rw [hden_eq1, hden_eq2]
    exact mul_le_mul_of_nonneg_left hden1_le (by positivity)
  -- Term 2: monotonicity of tildeP and antitone deTruncWeight
  have hterm2_rewrite :
      (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) =
      (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
        (μ / (d * tildeP xn) * deTruncWeight xn ^ (μ / 2)) *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh xn) := by
    rw [hnh, Real.sinh_arsinh, Real.cosh_arsinh, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (1 - μ) = (1 - μ) / 2 by ring]
    have hμh : μ * h = d * (Real.arsinh xn / xn) := by
      dsimp [h, xn]; rw [deStep_def]; field_simp [hn_pos.ne', hμ0.ne']
    have h1 : (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * xn)) /
        (μ * h * (1 + xn ^ 2) ^ ((1 - μ) / 2)) =
        (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * xn)) /
          (d * (Real.arsinh xn / xn) * (1 + xn ^ 2) ^ ((1 - μ) / 2)) := by
      rw [hμh]
    rw [h1, truncation_term_eq_tildeP_deTruncWeight hd0 hμ0 hxn]
    congr 2
    dsimp [xn]; field_simp [hμ0.ne', harsn.ne']
  have hp_pos1 : 0 < tildeP x1 := by
    rw [tildeP_def]; positivity
  have hp_le : tildeP x1 ≤ tildeP xn := monotoneOn_tildeP hx1 hxn hx1_le_xn
  have hw_posn : 0 < deTruncWeight xn := by
    rw [deTruncWeight_def]; positivity
  have hw_le : deTruncWeight xn ≤ deTruncWeight x1 := antitoneOn_deTruncWeight hx1 hxn hx1_le_xn
  have hterm2 :
      (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
        (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) ≤
      (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
        (Real.exp (-Real.pi * d * (Real.arsinh x1 - 1) / Real.arsinh x1) /
          (Real.arsinh x1 * (1 + x1 ^ 2) ^ ((1 - μ) / 2))) *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh xn) := by
    rw [hterm2_rewrite]
    have hmono_fac : μ / (d * tildeP xn) * deTruncWeight xn ^ (μ / 2) ≤
        μ / (d * tildeP x1) * deTruncWeight x1 ^ (μ / 2) := by
      refine mul_le_mul ?_ (Real.rpow_le_rpow hw_posn.le hw_le (by positivity))
        (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left hμ0.le (by positivity)
        (mul_le_mul_of_nonneg_left hp_le hd0.le)
    have hsimp1 : μ / (d * tildeP x1) * deTruncWeight x1 ^ (μ / 2) =
        Real.exp (-Real.pi * d * (Real.arsinh x1 - 1) / Real.arsinh x1) /
          (Real.arsinh x1 * (1 + x1 ^ 2) ^ ((1 - μ) / 2)) := by
      have h1x_pos : 0 < 1 + x1 ^ 2 := by positivity
      have hsqrt_pos : 0 < Real.sqrt (1 + x1 ^ 2) := Real.sqrt_pos.mpr h1x_pos
      rw [tildeP_def, deTruncWeight_def, Real.mul_rpow h1x_pos.le (Real.exp_pos _).le,
        ← Real.exp_mul]
      have h1x_split : (1 + x1 ^ 2) ^ (μ / 2) / Real.sqrt (1 + x1 ^ 2) =
          ((1 + x1 ^ 2) ^ ((1 - μ) / 2))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1x_pos.le, ← Real.rpow_sub h1x_pos]
        congr 1; ring
      have hexp_eq : -2 * Real.pi * x1 * (1 - 1 / Real.arsinh x1) * (μ / 2) =
          -Real.pi * d * (Real.arsinh x1 - 1) / Real.arsinh x1 := by
        dsimp [x1] at hars1 ⊢
        field_simp [hars1.ne', hμ0.ne']
      rw [hexp_eq]
      have h1x_ne : (1 + x1 ^ 2) ^ ((1 - μ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1x_pos _).ne'
      calc μ / (d * (Real.arsinh x1 / x1 * Real.sqrt (1 + x1 ^ 2))) *
            ((1 + x1 ^ 2) ^ (μ / 2) *
              Real.exp (-Real.pi * d * (Real.arsinh x1 - 1) / Real.arsinh x1))
          = (μ * x1 / d) * (((1 + x1 ^ 2) ^ (μ / 2) / Real.sqrt (1 + x1 ^ 2)) *
              Real.exp (-Real.pi * d * (Real.arsinh x1 - 1) / Real.arsinh x1) /
              Real.arsinh x1) := by
            field_simp [hd0.ne', hars1.ne', hx1.ne', hsqrt_pos.ne']
        _ = Real.exp (-Real.pi * d * (Real.arsinh x1 - 1) / Real.arsinh x1) /
              (Real.arsinh x1 * (1 + x1 ^ 2) ^ ((1 - μ) / 2)) := by
            rw [h1x_split]
            have hμx : μ * x1 / d = 1 := by dsimp [x1]; field_simp [hμ0.ne', hd0.ne']
            rw [hμx, one_mul]
            field_simp [hars1.ne', h1x_ne]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmono_fac.trans_eq hsimp1) (by positivity))
      (Real.exp_pos _).le
  rw [deSincConstExact_def]
  dsimp only [x1, xn] at hterm1 hterm2
  linarith only [hterm1, hterm2]

/-- Whenever `1 ≤ d / μ`, `deSincConstExact cDagger d μ ≤ deSincConst cDagger d μ`. -/
theorem deSincConstExact_le_deSincConst {d μ cDagger : ℝ}
    (hd0 : 0 < d) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hc : 0 < cDagger) (hdμ : 1 ≤ d / μ) :
    deSincConstExact cDagger d μ ≤ deSincConst cDagger d μ := by
  have hx1 : 0 < d / μ := by positivity
  have hars_pos : 0 < Real.arsinh (d / μ) := Real.arsinh_pos_iff.mpr hx1
  have hden_ge : Real.arsinh (d / μ) * (1 + d / μ) ^ ((1 - μ) / 2) ≤
      Real.arsinh (d / μ) * (1 + (d / μ) ^ 2) ^ ((1 - μ) / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hars_pos.le
    exact Real.rpow_le_rpow (by positivity) (by nlinarith only [hdμ]) (by linarith)
  have hfrac_le :
      Real.exp (-Real.pi * d * (Real.arsinh (d / μ) - 1) / Real.arsinh (d / μ)) /
        (Real.arsinh (d / μ) * (1 + (d / μ) ^ 2) ^ ((1 - μ) / 2)) ≤
      Real.exp (-Real.pi * d * (Real.arsinh (d / μ) - 1) / Real.arsinh (d / μ)) /
        (Real.arsinh (d / μ) * (1 + d / μ) ^ ((1 - μ) / 2)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge
  rw [deSincConstExact_def, deSincConst_def]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hfrac_le _) (by positivity)

/-- Explicit constant assembly in terms of `deSincConst` (`\label{eq:Cast}`) when
`1 ≤ d / μ`. -/
theorem deSinc_const_reduction {d μ cDagger : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hc : 0 < cDagger) {n : ℕ} (hn : 1 ≤ n) (hdμ : 1 ≤ d / μ) :
    let h := deStep d μ n
    (4 * cDagger * Real.exp (-Real.pi * d / h)) /
      (Real.pi ^ (2 - μ) * d * μ * (1 - Real.exp (-2 * Real.pi * d / h)) *
        Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) +
    (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
      (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) ≤
      deSincConst cDagger d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  intro h
  exact (deSinc_const_reduction_exact hd0 hd hμ0 hμ1 hc hn).trans
    (mul_le_mul_of_nonneg_right
      (deSincConstExact_le_deSincConst hd0 hμ0 hμ1 hc hdμ)
      (Real.exp_pos _).le)

/-- Concrete witness at $d = 1/10$, $\mu = 1/2$, $c_\ddagger = 1$, $n = 1$ (where
$d / \mu = 1/5 < 1$) showing that the printed formula `deSincConst` (`\label{eq:Cast}`)
underestimates `deSincConstExact` and the $n = 1$ sum of the discretization and truncation
bounds because `(1 + (d/μ)^2)^((1-μ)/2)` was replaced by `(1 + d/μ)^((1-μ)/2)`. -/
theorem erratum_deSincConst_eq_Cast_lt :
    deSincConst 1 (1 / 10) (1 / 2) *
      Real.exp (-Real.pi * (1 / 10) * (1 : ℝ) / Real.arsinh ((1 / 10) * (1 : ℝ) / (1 / 2))) <
    (4 * 1 * Real.exp (-Real.pi * (1 / 10) / deStep (1 / 10) (1 / 2) 1)) /
      (Real.pi ^ (2 - (1 / 2 : ℝ)) * (1 / 10) * (1 / 2) *
        (1 - Real.exp (-2 * Real.pi * (1 / 10) / deStep (1 / 10) (1 / 2) 1)) *
        Real.cos ((Real.pi / 2) * Real.sin (1 / 10)) ^ (2 * (1 / 2 : ℝ)) *
        Real.cos (1 / 10) ^ (1 + (1 / 2 : ℝ))) +
    (2 * 1 * Real.pi ^ ((1 / 2 : ℝ) - 1) *
        Real.exp (-Real.pi * (1 / 2) * Real.sinh ((1 : ℝ) * deStep (1 / 10) (1 / 2) 1))) /
      ((1 / 2) * deStep (1 / 10) (1 / 2) 1 *
        Real.cosh ((1 : ℝ) * deStep (1 / 10) (1 / 2) 1) ^ (1 - (1 / 2 : ℝ))) := by
  have hstep : deStep (1 / 10) (1 / 2) 1 = Real.arsinh (1 / 5) := by
    rw [deStep_def]; norm_num
  have hars_pos : 0 < Real.arsinh (1 / 5) := Real.arsinh_pos_iff.mpr (by norm_num)
  have hden_lt : Real.arsinh (1 / 5) * (1 + (1 / 5 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2) <
      Real.arsinh (1 / 5) * (1 + (1 / 5 : ℝ)) ^ ((1 - (1 / 2 : ℝ)) / 2) := by
    refine mul_lt_mul_of_pos_left ?_ hars_pos
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hfrac_lt :
      Real.exp (-Real.pi * (1 / 10) * (Real.arsinh (1 / 5) - 1) / Real.arsinh (1 / 5)) /
        (Real.arsinh (1 / 5) * (1 + (1 / 5 : ℝ)) ^ ((1 - (1 / 2 : ℝ)) / 2)) <
      Real.exp (-Real.pi * (1 / 10) * (Real.arsinh (1 / 5) - 1) / Real.arsinh (1 / 5)) /
        (Real.arsinh (1 / 5) * (1 + (1 / 5 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2)) :=
    div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) hden_lt
  have hrhs_eq :
      (4 * 1 * Real.exp (-Real.pi * (1 / 10) / deStep (1 / 10) (1 / 2) 1)) /
        (Real.pi ^ (2 - (1 / 2 : ℝ)) * (1 / 10) * (1 / 2) *
          (1 - Real.exp (-2 * Real.pi * (1 / 10) / deStep (1 / 10) (1 / 2) 1)) *
          Real.cos ((Real.pi / 2) * Real.sin (1 / 10)) ^ (2 * (1 / 2 : ℝ)) *
          Real.cos (1 / 10) ^ (1 + (1 / 2 : ℝ))) +
      (2 * 1 * Real.pi ^ ((1 / 2 : ℝ) - 1) *
          Real.exp (-Real.pi * (1 / 2) * Real.sinh ((1 : ℝ) * deStep (1 / 10) (1 / 2) 1))) /
        ((1 / 2) * deStep (1 / 10) (1 / 2) 1 *
          Real.cosh ((1 : ℝ) * deStep (1 / 10) (1 / 2) 1) ^ (1 - (1 / 2 : ℝ))) =
      deSincConstExact 1 (1 / 10) (1 / 2) *
        Real.exp (-Real.pi * (1 / 10) * (1 : ℝ) / Real.arsinh ((1 / 10) * (1 : ℝ) / (1 / 2))) := by
    rw [hstep, one_mul, Real.sinh_arsinh, Real.cosh_arsinh, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num),
      show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 - (1 / 2 : ℝ)) / 2 by norm_num]
    have h2 :
        (2 * 1 * Real.pi ^ ((1 / 2 : ℝ) - 1) * Real.exp (-Real.pi * (1 / 2) * (1 / 5))) /
          ((1 / 2) * Real.arsinh (1 / 5) * (1 + (1 / 5 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2)) =
        (2 * 1 / ((1 / 2) * Real.pi ^ (1 - (1 / 2 : ℝ)))) *
          (Real.exp (-Real.pi * (1 / 10) * (Real.arsinh (1 / 5) - 1) / Real.arsinh (1 / 5)) /
            (Real.arsinh (1 / 5) * (1 + (1 / 5 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2))) *
          Real.exp (-Real.pi * (1 / 10) / Real.arsinh (1 / 5)) := by
      have hpi_pow : Real.pi ^ ((1 / 2 : ℝ) - 1) = (Real.pi ^ (1 - (1 / 2 : ℝ)))⁻¹ := by
        rw [← Real.rpow_neg Real.pi_pos.le, neg_sub]
      have hexp_split : Real.exp (-Real.pi * (1 / 2) * (1 / 5)) =
          Real.exp (-Real.pi * (1 / 10) * (Real.arsinh (1 / 5) - 1) / Real.arsinh (1 / 5)) *
            Real.exp (-Real.pi * (1 / 10) / Real.arsinh (1 / 5)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hars_pos.ne']
        ring
      rw [hpi_pow, hexp_split]
      have hpi_ne : Real.pi ^ (1 - (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have h1x_ne : (1 + (1 / 5 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [hpi_ne, hars_pos.ne', h1x_ne]
    have hpi2 : Real.pi ^ (2 - (1 / 2 : ℝ)) = Real.pi * Real.pi ^ (1 - (1 / 2 : ℝ)) := by
      have h1 : Real.pi ^ (2 - (1 / 2 : ℝ)) = Real.pi ^ ((1 : ℝ) + (1 - (1 / 2 : ℝ))) := by
        congr 1; ring
      rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one]
    rw [h2, deSincConstExact_def, hpi2]
    norm_num only [one_div, inv_inv, mul_one]
    have hpi_ne : Real.pi ^ (1 - (2 : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hars_pos' : 0 < Real.arsinh (5 : ℝ)⁻¹ := by
      simpa only [one_div] using hars_pos
    have h1m_ne : 1 - Real.exp (-2 * Real.pi * (10 : ℝ)⁻¹ / Real.arsinh (5 : ℝ)⁻¹) ≠ 0 := by
      have hlt : Real.exp (-2 * Real.pi * (10 : ℝ)⁻¹ / Real.arsinh (5 : ℝ)⁻¹) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hars_pos')
      linarith
    obtain ⟨hcosd, hcosφ⟩ := cos_pos_and_cos_pi_half_sin_pos (by norm_num : (0 : ℝ) < 1 / 10)
      (by linarith [Real.pi_gt_three])
    have hc1 : Real.cos ((Real.pi / 2) * Real.sin (10 : ℝ)⁻¹) ^ (2 * (2 : ℝ)⁻¹) ≠ 0 := by
      simpa using (Real.rpow_pos_of_pos hcosφ (2 * (2 : ℝ)⁻¹)).ne'
    have hc2 : Real.cos (10 : ℝ)⁻¹ ^ (1 + (2 : ℝ)⁻¹) ≠ 0 := by
      simpa using (Real.rpow_pos_of_pos hcosd (1 + (2 : ℝ)⁻¹)).ne'
    field_simp [Real.pi_ne_zero, hpi_ne, h1m_ne, hc1, hc2]
    ring
  rw [hrhs_eq]
  refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
  rw [deSincConst_def, deSincConstExact_def]
  norm_num only [one_div, inv_inv] at hfrac_lt ⊢
  exact mul_lt_mul_of_pos_left (add_lt_add_right hfrac_lt _) (by positivity)

/-- Section 5.4 boundary-approximation error reduction: combining the boundary-subtraction
equivalence (`deSincBoundaryApprox_eq_add_deSincApprox`) with an error bound on
`deSincApprox (boundarySub tildeF p q) n h t` yields the uniform convergence estimate for
`deSincBoundaryApprox` (`\label{thm:DE-Sinc-boundary}`). -/
theorem deSincBoundaryApprox_error_reduction (tildeF : ℂ → ℂ) (p q : ℂ)
    (d H μ : ℝ) (n : ℕ) (t : ℝ)
    (herr : ‖boundarySub tildeF p q (t : ℂ) -
        deSincApprox (boundarySub tildeF p q) n (deStep d μ n) t‖ ≤
      deSincConstExact
        (H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ) *
          ((cD d / Real.log (1 + cD d)) ^ μ + 1)) d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))) :
    ‖tildeF (t : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t‖ ≤
      (H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ)) *
        ((cD d / Real.log (1 + cD d)) ^ μ + 1) *
        deSincConstExact 1 d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  have heq : tildeF (t : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t =
      boundarySub tildeF p q (t : ℂ) -
        deSincApprox (boundarySub tildeF p q) n (deStep d μ n) t := by
    rw [deSincBoundaryApprox_eq_add_deSincApprox, boundarySub_def]
    ring
  have hconst : deSincConstExact
      (H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ) *
        ((cD d / Real.log (1 + cD d)) ^ μ + 1)) d μ =
      (H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ)) *
        ((cD d / Real.log (1 + cD d)) ^ μ + 1) *
        deSincConstExact 1 d μ := by
    simp only [deSincConstExact_def]
    ring
  rw [heq, ← hconst]
  exact herr

end Papers.arxiv_2306_15175
