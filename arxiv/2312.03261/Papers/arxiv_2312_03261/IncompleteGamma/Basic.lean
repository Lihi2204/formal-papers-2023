module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v1, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.MellinTransform
import PaperLib.Analysis.SpecialFunctions.SimplexBeta.Basic

/-!
# Complex and Logarithmic-Sheet Incomplete Gamma Functions: Analyticity and Recurrence

This module defines the complex upper incomplete Gamma function and its regularized form both on
the universal logarithmic covering `u = log x` and on the principal-branch slit plane, and
establishes their joint analyticity, Tricomi identities, parameter recurrences, and real-axis
origin and tail norm bounds in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2312.03261».upperIncompleteGammaLog`,
  `Papers.«arxiv-2312.03261».regularizedUpperGammaLog`: Prym entire decomposition of
  $\Gamma(s, e^u)$ and Tricomi entire representation of $Q(s, e^u)$ on $\mathbb{C}^2$.
* `Papers.«arxiv-2312.03261».upperIncompleteGamma`,
  `Papers.«arxiv-2312.03261».regularizedUpperGamma`: principal-branch complex incomplete Gamma
  functions $\Gamma(s, x)$ and $Q(s, x)$.
* `Papers.«arxiv-2312.03261».differentiable_upperIncompleteGammaLog`,
  `Papers.«arxiv-2312.03261».analyticOnNhd_upperIncompleteGammaLog`,
  `Papers.«arxiv-2312.03261».differentiable_regularizedUpperGammaLog`,
  `Papers.«arxiv-2312.03261».analyticOnNhd_regularizedUpperGammaLog`,
  `Papers.«arxiv-2312.03261».analyticOnNhd_upperIncompleteGamma`,
  `Papers.«arxiv-2312.03261».analyticOnNhd_regularizedUpperGamma`: joint holomorphicity and
  analyticity on $\mathbb{C}^2$ and $\mathbb{C} \times \mathrm{slitPlane}$.
* `Papers.«arxiv-2312.03261».upperIncompleteGammaLog_eq_gamma_mul`,
  `Papers.«arxiv-2312.03261».upperIncompleteGamma_eq_gamma_mul`,
  `Papers.«arxiv-2312.03261».upperIncompleteGammaLog_add_one`,
  `Papers.«arxiv-2312.03261».upperIncompleteGamma_add_one`: fundamental $\Gamma(s) Q(s, x)$ link
  and parameter recurrence.
* `Papers.«arxiv-2312.03261».exists_norm_upperIncompleteGamma_ofReal_tail_le`,
  `Papers.«arxiv-2312.03261».exists_norm_upperIncompleteGamma_ofReal_origin_le`: real-axis origin
  and tail bounds.

## Source correspondence

* Equation (3), Proposition 1, Example 1, and Example 3 of `arXiv:2312.03261v1`:
  complex incomplete Gamma functions $\Gamma(s, x)$ and $Q(s, x) = \Gamma(s, x)/\Gamma(s)$,
  analyticity, and real-axis asymptotic estimates.

## Formalization notes

* None in this core definitions and analyticity module (see
  `Papers/arxiv-2312.03261/IncompleteGamma/BoundsAndMellin.lean` for the Oberhettinger 5.26
  convergence-strip refinement in Example 3).
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Set
open scoped Nat Topology Interval

namespace Papers.arxiv_2312_03261

/-! ### 1. Definitions and Evaluation Lemmas -/

/-- The upper incomplete Gamma function $\Gamma(s, e^u)$ lifted to the universal logarithmic
covering $(s, u) \in \mathbb{C} \times \mathbb{C}$ via Prym's entire decomposition
$\int_1^\infty t^{s-1} e^{-t}\,dt - u \int_0^1 \exp(s u \theta - e^{u \theta})\,d\theta$. -/
def upperIncompleteGammaLog (s u : ℂ) : ℂ :=
  (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t)) -
    u * ∫ θ in Set.Ioo (0 : ℝ) 1,
      Complex.exp (s * u * (θ : ℂ) - Complex.exp (u * (θ : ℂ)))

/-- Unfolding lemma for `upperIncompleteGammaLog`. -/
theorem upperIncompleteGammaLog_def (s u : ℂ) :
    upperIncompleteGammaLog s u =
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t)) -
        u * ∫ θ in Set.Ioo (0 : ℝ) 1,
          Complex.exp (s * u * (θ : ℂ) - Complex.exp (u * (θ : ℂ))) := by rfl

/-- The regularized upper incomplete Gamma function $Q(s, e^u) = 1 - e^{s u} \gamma^*(s, e^u)$
lifted to $(s, u) \in \mathbb{C} \times \mathbb{C}$, entire in both variables. -/
def regularizedUpperGammaLog (s u : ℂ) : ℂ :=
  1 - Complex.exp (s * u) * Complex.tricomiIncompleteGamma s (Complex.exp u)

/-- Unfolding lemma for `regularizedUpperGammaLog`. -/
theorem regularizedUpperGammaLog_def (s u : ℂ) :
    regularizedUpperGammaLog s u =
      1 - Complex.exp (s * u) * Complex.tricomiIncompleteGamma s (Complex.exp u) := by rfl

/-- Principal-branch complex upper incomplete Gamma function $\Gamma(s, x)$ for
$s, x \in \mathbb{C}$, agreeing with `upperIncompleteGammaLog s (Complex.log x)` for $x \neq 0$
and equal to $\Gamma(s)$ at $x = 0$ when $\mathrm{Re}(s) > 0$ (and $0$ otherwise). -/
def upperIncompleteGamma (s x : ℂ) : ℂ :=
  if x = 0 then (if 0 < s.re then Complex.Gamma s else 0)
  else upperIncompleteGammaLog s (Complex.log x)

/-- Unfolding lemma for `upperIncompleteGamma`. -/
theorem upperIncompleteGamma_def (s x : ℂ) :
    upperIncompleteGamma s x =
      if x = 0 then (if 0 < s.re then Complex.Gamma s else 0)
      else upperIncompleteGammaLog s (Complex.log x) := by rfl

/-- Principal-branch complex regularized upper incomplete Gamma function $Q(s, x)$ for
$s, x \in \mathbb{C}$, agreeing with `regularizedUpperGammaLog s (Complex.log x)` for $x \neq 0$
and equal to $1$ at $x = 0$ when $\mathrm{Re}(s) > 0$ (and $0$ otherwise). -/
def regularizedUpperGamma (s x : ℂ) : ℂ :=
  if x = 0 then (if 0 < s.re then 1 else 0)
  else regularizedUpperGammaLog s (Complex.log x)

/-- Unfolding lemma for `regularizedUpperGamma`. -/
theorem regularizedUpperGamma_def (s x : ℂ) :
    regularizedUpperGamma s x =
      if x = 0 then (if 0 < s.re then 1 else 0)
      else regularizedUpperGammaLog s (Complex.log x) := by rfl

/-- Evaluation of `upperIncompleteGamma` away from $x = 0$. -/
@[simp, grind =]
theorem upperIncompleteGamma_of_ne_zero (s : ℂ) {x : ℂ} (hx : x ≠ 0) :
    upperIncompleteGamma s x = upperIncompleteGammaLog s (Complex.log x) := by
  rw [upperIncompleteGamma_def, ite_eq_right hx]

/-- Evaluation of `upperIncompleteGamma` at $x = 0$ for $\mathrm{Re}(s) > 0$. -/
@[simp, grind =]
theorem upperIncompleteGamma_zero_right_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    upperIncompleteGamma s 0 = Complex.Gamma s := by
  simp [upperIncompleteGamma_def, hs]

/-- Evaluation of `upperIncompleteGamma` at $x = 0$ when $\mathrm{Re}(s) \le 0$. -/
@[simp, grind =]
theorem upperIncompleteGamma_zero_right_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    upperIncompleteGamma s 0 = 0 := by
  simp [upperIncompleteGamma_def, not_lt.mpr hs]

/-- Evaluation of `regularizedUpperGamma` away from $x = 0$. -/
@[simp, grind =]
theorem regularizedUpperGamma_of_ne_zero (s : ℂ) {x : ℂ} (hx : x ≠ 0) :
    regularizedUpperGamma s x = regularizedUpperGammaLog s (Complex.log x) := by
  rw [regularizedUpperGamma_def, ite_eq_right hx]

/-- Evaluation of `regularizedUpperGamma` at $x = 0$ for $\mathrm{Re}(s) > 0$. -/
@[simp, grind =]
theorem regularizedUpperGamma_zero_right_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    regularizedUpperGamma s 0 = 1 := by
  simp [regularizedUpperGamma_def, hs]

/-- Evaluation of `regularizedUpperGamma` at $x = 0$ when $\mathrm{Re}(s) \le 0$. -/
@[simp, grind =]
theorem regularizedUpperGamma_zero_right_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    regularizedUpperGamma s 0 = 0 := by
  simp [regularizedUpperGamma_def, not_lt.mpr hs]

/-- Expresses `regularizedUpperGamma s x` via Tricomi's function $\gamma^*(s, x)$ for $x \neq 0$:
$Q(s, x) = 1 - x^s \gamma^*(s, x)$. -/
theorem regularizedUpperGamma_eq_one_sub_cpow_mul_tricomi (s : ℂ) {x : ℂ} (hx : x ≠ 0) :
    regularizedUpperGamma s x = 1 - x ^ s * Complex.tricomiIncompleteGamma s x := by
  rw [regularizedUpperGamma_of_ne_zero s hx, regularizedUpperGammaLog_def, Complex.exp_log hx,
    Complex.cpow_def_of_ne_zero hx, mul_comm s (Complex.log x)]

/-- At $u = 0$ ($x = 1$), `upperIncompleteGammaLog s 0` is the upper tail on $(1, \infty)$. -/
@[simp, grind =]
theorem upperIncompleteGammaLog_zero_right (s : ℂ) :
    upperIncompleteGammaLog s 0 =
      ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  simp [upperIncompleteGammaLog_def]

/-- At nonpositive integer parameters $s = -n$, $Q(-n, e^u) = 0$ identically. -/
@[simp, grind =]
theorem regularizedUpperGammaLog_neg_natCast (n : ℕ) (u : ℂ) :
    regularizedUpperGammaLog (-(n : ℂ)) u = 0 := by
  rw [regularizedUpperGammaLog_def, Complex.tricomiIncompleteGamma_neg_natCast,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  have h : -(n : ℂ) * u + (n : ℂ) * u = 0 := by ring
  rw [h, Complex.exp_zero, sub_self]

/-! ### 2. Agreement with Real Tail Integrals and `Real.upperIncompleteGamma` -/

private lemma continuousOn_cpow_mul_cexp_neg (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Set.Ioi 0) :=
  fun t ht ↦ ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul
    (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.neg)).continuousAt).continuousWithinAt

/-- For every $s \in \mathbb{C}$ and $x > 0$, $t \mapsto t^{s - 1} e^{-t}$ is integrable on
$(x, \infty)$. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi (s : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Set.Ioi x) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s.re) hx).mono'
    (((continuousOn_cpow_mul_cexp_neg s).mono
      (Set.Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hx.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
    ← Complex.ofReal_neg, Complex.norm_exp_ofReal]

/-- For $\mathrm{Re}(s) > 0$ and $x \ge 0$, $t \mapsto t^{s - 1} e^{-t}$ is integrable on
$(x, \infty)$. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi_of_re_pos {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Set.Ioi x) := by
  refine ((Complex.GammaIntegral_convergent hs).mono_set (Set.Ioi_subset_Ioi hx)).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

private lemma prym_lower_integral_ofReal_log (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (Real.log x : ℂ) * (∫ θ in Set.Ioo (0 : ℝ) 1,
        Complex.exp (s * (Real.log x : ℂ) * (θ : ℂ) -
          Complex.exp ((Real.log x : ℂ) * (θ : ℂ)))) =
      ∫ t in (1 : ℝ)..x, (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  let u : ℝ := Real.log x
  let f : ℝ → ℝ := fun θ ↦ Real.exp (u * θ)
  let f' : ℝ → ℝ := fun θ ↦ u * Real.exp (u * θ)
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)
  have hf_cont : ContinuousOn f [[0, 1]] := by unfold f; fun_prop
  have hf_deriv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt f (f' θ) θ := fun θ _ ↦ by
    simpa [f, f', mul_comm] using ((hasDerivAt_id θ).const_mul u).exp
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = x := by simp [f, u, Real.exp_log hx]
  have hcongr : ∀ θ : ℝ,
      (u : ℂ) * Complex.exp (s * (u : ℂ) * (θ : ℂ) - Complex.exp ((u : ℂ) * (θ : ℂ))) =
        f' θ • (g ∘ f) θ := fun θ ↦ by
    have hft : 0 < f θ := Real.exp_pos (u * θ)
    have hft_ne : (f θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hft.ne'
    have hexp_ft : Complex.exp ((u : ℂ) * (θ : ℂ)) = (f θ : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    have hcpow : (f θ : ℂ) ^ (s - 1) =
        Complex.exp (s * (u : ℂ) * (θ : ℂ)) * (f θ : ℂ)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero hft_ne, ← Complex.ofReal_log hft.le,
        Real.log_exp, Complex.ofReal_mul,
        show (u : ℂ) * (θ : ℂ) * (s - 1) = s * (u : ℂ) * (θ : ℂ) - (u : ℂ) * (θ : ℂ) by ring,
        Complex.exp_sub, hexp_ft, div_eq_mul_inv]
    simp only [Function.comp_apply, g, f', Complex.real_smul, Complex.ofReal_mul]
    rw [hcpow, Complex.exp_sub, hexp_ft, div_eq_mul_inv, Complex.exp_neg]
    have hf_def : (Real.exp (u * θ) : ℂ) = (f θ : ℂ) := rfl
    rw [hf_def]
    field_simp [hft_ne]
  have hpull : (u : ℂ) * (∫ θ in Set.Ioo (0 : ℝ) 1,
        Complex.exp (s * (u : ℂ) * (θ : ℂ) - Complex.exp ((u : ℂ) * (θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..1, f' θ • (g ∘ f) θ := by
    rw [← MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_congr fun θ _ ↦ hcongr θ
  change (u : ℂ) * _ = _
  rw [hpull]
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · have hu : u < 0 := Real.log_neg hx hlt
    have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := g)
      hf_cont hf_deriv (fun θ _ ↦ mul_nonpos_of_nonpos_of_nonneg hu.le (Real.exp_pos _).le)
    rwa [hf0, hf1] at hcov
  · have hu : 0 < u := Real.log_pos hgt
    have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
      hf_cont hf_deriv (fun θ _ ↦ mul_nonneg hu.le (Real.exp_pos _).le)
    rwa [hf0, hf1] at hcov

/-- For every $s \in \mathbb{C}$ and $x > 0$, `upperIncompleteGammaLog s (Real.log x)` equals the
real-line upper tail integral $\int_x^\infty t^{s - 1} e^{-t}\,dt$. -/
theorem upperIncompleteGammaLog_ofReal_log (s : ℂ) {x : ℝ} (hx : 0 < x) :
    upperIncompleteGammaLog s (Real.log x) =
      ∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  rw [upperIncompleteGammaLog_def, prym_lower_integral_ofReal_log s hx]
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)
  change (∫ t in Set.Ioi (1 : ℝ), g t) - (∫ t in (1 : ℝ)..x, g t) = ∫ t in Set.Ioi x, g t
  rcases le_or_gt x 1 with hle | hgt
  · rw [intervalIntegral.integral_symm, sub_neg_eq_add, intervalIntegral.integral_of_le hle,
      add_comm]
    have hint := integrableOn_cpow_mul_exp_neg_Ioi s hx
    rw [← Set.Ioc_union_Ioi_eq_Ioi hle,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hle))]
  · rw [intervalIntegral.integral_of_le hgt.le, sub_eq_iff_eq_add, add_comm]
    have hint := integrableOn_cpow_mul_exp_neg_Ioi s zero_lt_one
    rw [← Set.Ioc_union_Ioi_eq_Ioi hgt.le,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hgt.le))]

/-- For every $s \in \mathbb{C}$ and $x > 0$, `upperIncompleteGamma s (x : ℂ)` equals the real-line
upper tail integral $\int_x^\infty t^{s - 1} e^{-t}\,dt$. -/
theorem upperIncompleteGamma_ofReal_eq_integral (s : ℂ) {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma s (x : ℂ) =
      ∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  rw [upperIncompleteGamma_of_ne_zero s (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, upperIncompleteGammaLog_ofReal_log s hx]

/-- Compatibility of `upperIncompleteGamma` with `Real.upperIncompleteGamma` for $s \in \mathbb{R}$
and $x > 0$. -/
theorem upperIncompleteGamma_ofReal (s : ℝ) {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma (s : ℂ) (x : ℂ) = (Real.upperIncompleteGamma s x : ℂ) := by
  rw [upperIncompleteGamma_ofReal_eq_integral (s : ℂ) hx,
    Real.upperIncompleteGamma_eq_integral hx.le, ← integral_complex_ofReal]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := hx.trans ht
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0.le, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg]

/-! ### 3. Joint Analyticity, Tricomi Identity, and Parameter Recurrence -/

private lemma differentiable_prymTail :
    Differentiable ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t)) := by
  intro s₀
  let f : ℝ → ℂ := Set.indicator (Set.Ioi (1 : ℝ)) (fun t ↦ Complex.exp (-t))
  have heq : (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t)) =
      mellin f := by
    ext s
    rw [mellin]
    have hind : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) =
        Set.indicator (Set.Ioi (1 : ℝ)) (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) := by
      ext t
      by_cases ht : (1 : ℝ) < t
      · simp [f, Set.mem_Ioi.mpr ht]
      · simp [f, show t ∉ Set.Ioi (1 : ℝ) from ht]
    rw [hind, ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      Set.indicator_indicator, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  rw [heq]
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) := by
    intro t ht
    refine ⟨Set.Ioo (0 : ℝ) (t + 1),
      Filter.mem_inf_of_left (isOpen_Ioo.mem_nhds ⟨ht, by linarith⟩), ?_⟩
    have hint_all : IntegrableOn (fun y : ℝ ↦ Complex.exp (-y)) (Set.Icc (0 : ℝ) (t + 1)) :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.neg)).continuousOn.integrableOn_Icc
    exact ((hint_all.mono_set Set.Ioo_subset_Icc_self).indicator measurableSet_Ioi)
  have hf_top : f =O[atTop] fun t ↦ Real.exp (-1 * t) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hmem : t ∈ Set.Ioi (1 : ℝ) := ht
    dsimp only [f]
    rw [one_mul, Set.indicator_of_mem hmem, ← Complex.ofReal_neg, Complex.norm_exp_ofReal,
      Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
  have hf_bot : f =O[𝓝[>] 0] (· ^ (-(-|s₀.re| - 1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hnot : t ∉ Set.Ioi (1 : ℝ) := not_lt.mpr ht.2.le
    dsimp only [f]
    rw [Set.indicator_of_notMem hnot, norm_zero, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact Real.rpow_nonneg ht.1.le _
  exact mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hf_loc hf_top hf_bot
    (by linarith [neg_abs_le s₀.re])

private lemma analyticOnNhd_prymLower :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ ↦ ∫ θ in Set.Ioo (0 : ℝ) 1,
        Complex.exp (p.1 * p.2 * (θ : ℂ) - Complex.exp (p.2 * (θ : ℂ))))
      Set.univ := by
  intro p₀ _
  let F : (ℂ × ℂ) × ℂ → ℂ := fun q ↦
    Complex.exp (q.1.1 * q.1.2 * q.2 - Complex.exp (q.1.2 * q.2))
  let clampMap : ℝ → ℂ := fun θ ↦ ((max (0 : ℝ) (min θ 1) : ℝ) : ℂ)
  have hF_diff : Differentiable ℂ F := by unfold F; fun_prop
  have hF_ana : AnalyticOnNhd ℂ F Set.univ :=
    hF_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have hK : IsCompact (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hclamp_cont : Continuous clampMap := by unfold clampMap; fun_prop
  have hclampK : ∀ θ : ℝ, clampMap θ ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := fun θ ↦
    ⟨max 0 (min θ 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rfl⟩
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by simp
  have hana := TauCeti.analyticAt_integral_smul (f := F) (p := p₀) hK hclamp_cont hclampK
    (fun y _ ↦ hF_ana (p₀, y) trivial) hg
  refine hana.congr (Eventually.of_forall fun p ↦ ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hclamp_eq : clampMap θ = (θ : ℂ) := by
    simp only [clampMap, min_eq_left hθ.2.le, max_eq_right hθ.1.le]
  simp [F, hclamp_eq]

/-- `upperIncompleteGammaLog` is jointly complex differentiable on $\mathbb{C}^2$. -/
theorem differentiable_upperIncompleteGammaLog :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ upperIncompleteGammaLog p.1 p.2) := by
  have h1 : Differentiable ℂ
      (fun p : ℂ × ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (p.1 - 1) * Complex.exp (-t)) :=
    differentiable_prymTail.comp differentiable_fst
  have h2 : Differentiable ℂ
      (fun p : ℂ × ℂ ↦ ∫ θ in Set.Ioo (0 : ℝ) 1,
        Complex.exp (p.1 * p.2 * (θ : ℂ) - Complex.exp (p.2 * (θ : ℂ)))) :=
    fun p ↦ (analyticOnNhd_prymLower p trivial).differentiableAt
  exact h1.sub (differentiable_snd.mul h2)

/-- `upperIncompleteGammaLog` is jointly analytic on $\mathbb{C} \times \mathbb{C}$. -/
theorem analyticOnNhd_upperIncompleteGammaLog :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ upperIncompleteGammaLog p.1 p.2) Set.univ :=
  differentiable_upperIncompleteGammaLog.differentiableOn.analyticOnNhd_of_finiteDimensional
    isOpen_univ

private lemma continuousAt_tricomi_of_re_pos {p₀ : ℂ × ℂ} (hp₀ : 0 < p₀.1.re) :
    ContinuousAt (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2) p₀ := by
  have heq : (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2) =
      fun p : ℂ × ℂ ↦ Complex.exp (-p.2) *
        ∑' k : ℕ, (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k := by
    ext p
    rw [Complex.tricomiIncompleteGamma_def,
      ← (Complex.hasSum_regularizedHGFun (a := {1}) (b := {p.1 + 1}) (by simp) p.2).tsum_eq]
    simp [add_comm]
  rw [heq]
  obtain ⟨C, hC⟩ := (isCompact_closedBall p₀.1 p₀.1.re).exists_bound_of_continuousOn
    (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const 1)).continuous.continuousOn
  set R : ℝ := ‖p₀.2‖ + 1
  set U : Set (ℂ × ℂ) := Metric.ball p₀.1 p₀.1.re ×ˢ Metric.ball 0 R
  have hp₀U : p₀ ∈ U := ⟨Metric.mem_ball_self hp₀, by simp [R]⟩
  have hsum : Summable (fun k : ℕ ↦ C * R ^ k / k !) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial R).mul_left C
  have hcont_sum : ContinuousOn
      (fun p : ℂ × ℂ ↦ ∑' k : ℕ, (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k) U := by
    refine continuousOn_tsum (fun k ↦ ?_) hsum (fun k p hp ↦ ?_)
    · exact ((Complex.differentiable_one_div_Gamma.continuous.comp
        ((continuous_fst.add continuous_const).add continuous_const)).mul
        (continuous_snd.pow k)).continuousOn
    · obtain ⟨hp1, hp2⟩ := hp
      rw [Metric.mem_ball, dist_zero_right] at hp2
      have hre : 0 < p.1.re := by
        have h := (Complex.abs_re_le_norm (p.1 - p₀.1)).trans_lt (by rwa [← dist_eq_norm])
        rw [Complex.sub_re, abs_lt] at h
        linarith
      have h1 : 1 ≤ (p.1 + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
      have hCp : ‖(Complex.Gamma (p.1 + 1))⁻¹‖ ≤ C :=
        hC p.1 (Metric.ball_subset_closedBall hp1)
      have hG_le : ‖(Complex.Gamma (p.1 + 1 + k))⁻¹‖ ≤ ‖(Complex.Gamma (p.1 + 1))⁻¹‖ / k ! :=
        Complex.norm_inv_Gamma_add_natCast_le h1 k
      have hpow_le : ‖p.2‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg _) hp2.le k
      rw [norm_mul, norm_pow]
      calc ‖(Complex.Gamma (p.1 + 1 + k))⁻¹‖ * ‖p.2‖ ^ k
          ≤ (‖(Complex.Gamma (p.1 + 1))⁻¹‖ / k !) * R ^ k :=
            mul_le_mul hG_le hpow_le (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ ≤ (C / k !) * R ^ k := by gcongr
        _ = C * R ^ k / k ! := by ring
  exact ((Complex.continuous_exp.comp continuous_snd.neg).continuousAt.mul
    (hcont_sum.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hp₀U)))

private lemma continuous_tricomiIncompleteGamma :
    Continuous (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, z₀⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-a₀.re)
  induction n generalizing a₀ with
  | zero => exact continuousAt_tricomi_of_re_pos (by simpa using hn)
  | succ n ih =>
    have hrec : (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2) =
        fun p : ℂ × ℂ ↦ p.2 * Complex.tricomiIncompleteGamma (p.1 + 1) p.2 +
          Complex.exp (-p.2) * (Complex.Gamma (p.1 + 1))⁻¹ := by
      ext ⟨a, z⟩
      rw [Complex.tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one, div_eq_mul_inv]
    rw [hrec]
    have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma (p.1 + 1) p.2)
        (a₀, z₀) := by
      have hshift : Continuous (fun p : ℂ × ℂ ↦ (p.1 + 1, p.2)) :=
        (continuous_fst.add continuous_const).prodMk continuous_snd
      have hih : ContinuousAt (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2)
          (a₀ + 1, z₀) :=
        ih (a₀ + 1) (by rw [Complex.add_re, Complex.one_re]; push_cast at hn; linarith)
      exact hih.comp_of_eq (f := fun p : ℂ × ℂ ↦ (p.1 + 1, p.2)) hshift.continuousAt rfl
    exact (continuous_snd.continuousAt.mul h1).add
      ((Complex.continuous_exp.comp continuous_snd.neg).continuousAt.mul
        (Complex.differentiable_one_div_Gamma.continuous.comp
          (continuous_fst.add continuous_const)).continuousAt)

private lemma analyticOnNhd_tricomiIncompleteGamma :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2) Set.univ := by
  let L : (Fin 2 → ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).prod
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2))
  let Rmap : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ]
  have hF : AnalyticOnNhd ℂ
      (fun v : Fin 2 → ℂ ↦ Complex.tricomiIncompleteGamma (v 0) (v 1)) Set.univ := by
    refine ContinuousOn.analyticOnNhd_of_differentiableAt_update
      (continuous_tricomiIncompleteGamma.comp L.continuous).continuousOn isOpen_univ ?_
    intro y _ i
    fin_cases i
    · simpa [Function.update] using Complex.differentiable_tricomiIncompleteGamma_left (y 1) (y 0)
    · simpa [Function.update] using Complex.differentiable_tricomiIncompleteGamma (y 0) (y 1)
  intro p _
  have hcomp := (hF (Rmap p) trivial).comp (Rmap.analyticAt p)
  refine hcomp.congr (Eventually.of_forall fun q ↦ ?_)
  simp [Rmap]

/-- `regularizedUpperGammaLog` is jointly complex differentiable on $\mathbb{C}^2$. -/
theorem differentiable_regularizedUpperGammaLog :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ regularizedUpperGammaLog p.1 p.2) := by
  intro p
  have hexp1 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ Complex.exp (q.1 * q.2)) p :=
    (Differentiable.cexp (differentiable_fst.mul differentiable_snd)) p
  have hexp2 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (q.1, Complex.exp q.2)) p :=
    differentiableAt_fst.prodMk ((Differentiable.cexp differentiable_snd) p)
  have htric₀ : DifferentiableAt ℂ (fun r : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma r.1 r.2)
      (p.1, Complex.exp p.2) :=
    (analyticOnNhd_tricomiIncompleteGamma (p.1, Complex.exp p.2) trivial).differentiableAt
  have htric : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma q.1 (Complex.exp q.2)) p := by
    change DifferentiableAt ℂ ((fun r : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma r.1 r.2) ∘
      (fun q : ℂ × ℂ ↦ (q.1, Complex.exp q.2))) p
    exact htric₀.comp p hexp2
  exact (differentiableAt_const 1).sub (hexp1.mul htric)

/-- `regularizedUpperGammaLog` is jointly analytic on $\mathbb{C} \times \mathbb{C}$. -/
theorem analyticOnNhd_regularizedUpperGammaLog :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ regularizedUpperGammaLog p.1 p.2) Set.univ :=
  differentiable_regularizedUpperGammaLog.differentiableOn.analyticOnNhd_of_finiteDimensional
    isOpen_univ

/-- `upperIncompleteGamma` is jointly analytic on $\mathbb{C} \times \mathrm{slitPlane}$. -/
theorem analyticOnNhd_upperIncompleteGamma :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ upperIncompleteGamma p.1 p.2)
      (Set.univ ×ˢ Complex.slitPlane) := by
  have hopen : IsOpen (Set.univ ×ˢ Complex.slitPlane : Set (ℂ × ℂ)) :=
    isOpen_univ.prod Complex.isOpen_slitPlane
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional ?_ hopen
  intro p hp
  have hmap : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (q.1, Complex.log q.2)) p :=
    differentiableAt_fst.prodMk ((Complex.differentiableAt_log hp.2).comp p differentiableAt_snd)
  have hdiff : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ upperIncompleteGammaLog q.1 (Complex.log q.2)) p := by
    change DifferentiableAt ℂ ((fun r : ℂ × ℂ ↦ upperIncompleteGammaLog r.1 r.2) ∘
      (fun q : ℂ × ℂ ↦ (q.1, Complex.log q.2))) p
    exact (differentiable_upperIncompleteGammaLog (p.1, Complex.log p.2)).comp p hmap
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact upperIncompleteGamma_of_ne_zero q.1 (Complex.slitPlane_ne_zero hq.2)

/-- `regularizedUpperGamma` is jointly analytic on $\mathbb{C} \times \mathrm{slitPlane}$. -/
theorem analyticOnNhd_regularizedUpperGamma :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ regularizedUpperGamma p.1 p.2)
      (Set.univ ×ˢ Complex.slitPlane) := by
  have hopen : IsOpen (Set.univ ×ˢ Complex.slitPlane : Set (ℂ × ℂ)) :=
    isOpen_univ.prod Complex.isOpen_slitPlane
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional ?_ hopen
  intro p hp
  have hmap : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (q.1, Complex.log q.2)) p :=
    differentiableAt_fst.prodMk ((Complex.differentiableAt_log hp.2).comp p differentiableAt_snd)
  have hdiff : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ regularizedUpperGammaLog q.1 (Complex.log q.2)) p := by
    change DifferentiableAt ℂ ((fun r : ℂ × ℂ ↦ regularizedUpperGammaLog r.1 r.2) ∘
      (fun q : ℂ × ℂ ↦ (q.1, Complex.log q.2))) p
    exact (differentiable_regularizedUpperGammaLog (p.1, Complex.log p.2)).comp p hmap
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact regularizedUpperGamma_of_ne_zero q.1 (Complex.slitPlane_ne_zero hq.2)

private lemma upperIncompleteGammaLog_eq_gamma_mul_of_re_pos_ofReal {s : ℂ} (hs : 0 < s.re)
    (u : ℝ) :
    upperIncompleteGammaLog s (u : ℂ) =
      Complex.Gamma s * regularizedUpperGammaLog s (u : ℂ) := by
  let x : ℝ := Real.exp u
  have hx : 0 < x := Real.exp_pos u
  have hlogx : Real.log x = u := Real.log_exp u
  have hu_eq : (u : ℂ) = (Real.log x : ℂ) := by rw [hlogx]
  rw [hu_eq, upperIncompleteGammaLog_ofReal_log s hx, regularizedUpperGammaLog_def,
    ← hu_eq, ← Complex.ofReal_exp,
    show (Real.exp u : ℂ) = (x : ℂ) from rfl,
    Complex.tricomiIncompleteGamma_eq_integral hs (x : ℂ), mul_sub, mul_one]
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hcancel : Complex.Gamma s *
      (Complex.exp (s * (u : ℂ)) * ((Complex.Gamma s)⁻¹ *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * Complex.exp (-((x : ℂ) * t)))) =
      Complex.exp (s * (u : ℂ)) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * Complex.exp (-((x : ℂ) * t)) := by
    field_simp [hG_ne]
  rw [hcancel]
  have hlower : Complex.exp (s * (u : ℂ)) *
      (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * Complex.exp (-((x : ℂ) * t))) =
      ∫ v in (0 : ℝ)..x, (v : ℂ) ^ (s - 1) * Complex.exp (-v) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun v : ℝ ↦ (v : ℂ) ^ (s - 1) * Complex.exp (-v)) (a := (0 : ℝ)) (b := 1) hx.ne'
    rw [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hcomp
    have hcomp' : (∫ v in (0 : ℝ)..x, (v : ℂ) ^ (s - 1) * Complex.exp (-v)) =
        (x : ℂ) * ∫ t in (0 : ℝ)..1,
          ((x * t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((x * t : ℝ) : ℂ)) := by
      have hmul := congr_arg ((x : ℂ) * ·) hcomp
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hx_ne, one_mul] at hmul
      exact hmul.symm
    rw [hcomp', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hxt : ((x * t : ℝ) : ℂ) ^ (s - 1) = (x : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le ht0.le]
    have hxpow : (x : ℂ) ^ (s - 1) = Complex.exp (s * (u : ℂ)) * (x : ℂ)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le, hlogx,
        show (u : ℂ) * (s - 1) = s * (u : ℂ) - (u : ℂ) by ring,
        Complex.exp_sub, Complex.ofReal_exp, div_eq_mul_inv]
    rw [hxt, hxpow, Complex.ofReal_mul]
    field_simp [hx_ne]
  rw [hlower, intervalIntegral.integral_of_le hx.le, Complex.Gamma_eq_integral hs,
    eq_sub_iff_add_eq]
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Set.Ioi 0) :=
    integrableOn_cpow_mul_exp_neg_Ioi_of_re_pos hs le_rfl
  rw [add_comm, ← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx.le)),
    Set.Ioc_union_Ioi_eq_Ioi hx.le, Complex.GammaIntegral]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

private lemma upperIncompleteGammaLog_eq_gamma_mul_of_re_pos {s : ℂ} (hs : 0 < s.re) (u : ℂ) :
    upperIncompleteGammaLog s u = Complex.Gamma s * regularizedUpperGammaLog s u := by
  let f : ℂ → ℂ := fun w ↦ upperIncompleteGammaLog s w
  let g : ℂ → ℂ := fun w ↦ Complex.Gamma s * regularizedUpperGammaLog s w
  have hf : AnalyticOnNhd ℂ f Set.univ :=
    (differentiable_upperIncompleteGammaLog.comp
      ((differentiable_const s).prodMk differentiable_id))
      |>.differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    ((differentiable_regularizedUpperGammaLog.comp
      ((differentiable_const s).prodMk differentiable_id)).const_mul (Complex.Gamma s))
      |>.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = g w := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h0W, hWV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    refine ⟨((δ / 2 : ℝ) : ℂ), hWV ⟨hball ?_, ?_⟩,
      upperIncompleteGammaLog_eq_gamma_mul_of_re_pos_ofReal hs (δ / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ)]
      linarith
    · exact Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ trivial hfreq trivial

/-- Entire identity `(Complex.Gamma s)⁻¹ * upperIncompleteGammaLog s u =
regularizedUpperGammaLog s u` valid for all $s, u \in \mathbb{C}$ (including nonpositive integer
poles where $(\Gamma(-n))^{-1} = 0$ and $Q(-n, e^u) = 0$). -/
theorem inv_gamma_mul_upperIncompleteGammaLog (s u : ℂ) :
    (Complex.Gamma s)⁻¹ * upperIncompleteGammaLog s u = regularizedUpperGammaLog s u := by
  let f : ℂ → ℂ := fun z ↦ (Complex.Gamma z)⁻¹ * upperIncompleteGammaLog z u
  let g : ℂ → ℂ := fun z ↦ regularizedUpperGammaLog z u
  have hf : AnalyticOnNhd ℂ f Set.univ :=
    (Complex.differentiable_one_div_Gamma.mul
      (differentiable_upperIncompleteGammaLog.comp
        (differentiable_id.prodMk (differentiable_const u))))
      |>.differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    (differentiable_regularizedUpperGammaLog.comp
      (differentiable_id.prodMk (differentiable_const u)))
      |>.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h1W, hWV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open 1 h1W
    let z₀ : ℂ := 1 + ((min (δ / 2) (1 / 2) : ℝ) : ℂ)
    have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    have hz₀_re : 0 < z₀.re := by simp [z₀]; linarith
    have hz₀_ne : z₀ ≠ 1 := by
      intro h
      have := congr_arg Complex.re h
      simp [z₀] at this
      linarith
    have hz₀_ball : z₀ ∈ Metric.ball (1 : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, show z₀ - 1 = ((min (δ / 2) (1 / 2) : ℝ) : ℂ) by
        simp [z₀], Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    refine ⟨z₀, hWV ⟨hball hz₀_ball, hz₀_ne⟩, ?_⟩
    have hG_ne : Complex.Gamma z₀ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz₀_re
    dsimp [f, g]
    rw [upperIncompleteGammaLog_eq_gamma_mul_of_re_pos hz₀_re u, inv_mul_cancel_left₀ hG_ne]
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ trivial hfreq trivial

/-- For all $s, u \in \mathbb{C}$, $Q(s, e^u) = \Gamma(s, e^u) / \Gamma(s)$ (holding even at
$s = -n \in -\mathbb{N}$ via Mathlib's $\Gamma(-n) = 0$). -/
theorem regularizedUpperGammaLog_eq_div_gamma (s u : ℂ) :
    regularizedUpperGammaLog s u = upperIncompleteGammaLog s u / Complex.Gamma s := by
  rw [← inv_gamma_mul_upperIncompleteGammaLog, div_eq_mul_inv, mul_comm]

/-- Fundamental link between $\Gamma(s, e^u)$ and $Q(s, e^u)$ on the logarithmic covering:
for all $s, u \in \mathbb{C}$ with $s \notin -\mathbb{N}$,
$\Gamma(s, e^u) = \Gamma(s) Q(s, e^u)$. -/
theorem upperIncompleteGammaLog_eq_gamma_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) (u : ℂ) :
    upperIncompleteGammaLog s u = Complex.Gamma s * regularizedUpperGammaLog s u := by
  rw [← inv_gamma_mul_upperIncompleteGammaLog, mul_inv_cancel_left₀ (Complex.Gamma_ne_zero hs)]

/-- Fundamental link between principal-branch $\Gamma(s, x)$ and $Q(s, x)$: for $x \neq 0$ and
$s \notin -\mathbb{N}$, $\Gamma(s, x) = \Gamma(s) Q(s, x)$. -/
theorem upperIncompleteGamma_eq_gamma_mul {s x : ℂ} (hx : x ≠ 0) (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    upperIncompleteGamma s x = Complex.Gamma s * regularizedUpperGamma s x := by
  rw [upperIncompleteGamma_of_ne_zero s hx, regularizedUpperGamma_of_ne_zero s hx,
    upperIncompleteGammaLog_eq_gamma_mul hs]

/-- Quotient representation $Q(s, x) = \Gamma(s, x) / \Gamma(s)$ for all $s \in \mathbb{C}$ and
$x \neq 0$. -/
theorem regularizedUpperGamma_eq_div_gamma (s : ℂ) {x : ℂ} (hx : x ≠ 0) :
    regularizedUpperGamma s x = upperIncompleteGamma s x / Complex.Gamma s := by
  rw [upperIncompleteGamma_of_ne_zero s hx, regularizedUpperGamma_of_ne_zero s hx,
    regularizedUpperGammaLog_eq_div_gamma]

/-- Compatibility of `regularizedUpperGamma` with `Real.regularizedUpperGamma` for $s > 0$ and
$x > 0$. -/
theorem regularizedUpperGamma_ofReal {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    regularizedUpperGamma (s : ℂ) (x : ℂ) = (Real.regularizedUpperGamma s x : ℂ) := by
  rw [regularizedUpperGamma_eq_div_gamma (s : ℂ) (Complex.ofReal_ne_zero.mpr hx.ne'),
    upperIncompleteGamma_ofReal s hx, Real.regularizedUpperGamma_of_pos_left hs,
    Complex.ofReal_div, Complex.Gamma_ofReal]

private lemma upperIncompleteGammaLog_add_one_of_re_pos {s : ℂ} (hs : 0 < s.re) (u : ℂ) :
    upperIncompleteGammaLog (s + 1) u =
      s * upperIncompleteGammaLog s u + Complex.exp (s * u - Complex.exp u) := by
  have hs0 : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
    have := congr_arg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at this
    linarith [n.cast_nonneg (α := ℝ)]
  have hs1 : ∀ n : ℕ, s + 1 ≠ -(n : ℂ) := fun n h ↦ by
    have := congr_arg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
    linarith [n.cast_nonneg (α := ℝ)]
  have hs_ne : s ≠ 0 := fun h ↦ by subst h; simp at hs
  have hG1 : Complex.Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero hs1
  have hG_rec : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs_ne
  rw [upperIncompleteGammaLog_eq_gamma_mul hs1 u, upperIncompleteGammaLog_eq_gamma_mul hs0 u,
    regularizedUpperGammaLog_def, regularizedUpperGammaLog_def,
    Complex.tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one s (Complex.exp u)]
  have hexp_add : Complex.exp ((s + 1) * u) = Complex.exp (s * u) * Complex.exp u := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_sub : Complex.exp (s * u - Complex.exp u) =
      Complex.exp (s * u) * Complex.exp (-Complex.exp u) := by
    rw [sub_eq_add_neg, Complex.exp_add]
  rw [hexp_add, hexp_sub]
  have hrhs_cancel : s * (Complex.Gamma s *
      (1 - Complex.exp (s * u) *
        (Complex.exp u * Complex.tricomiIncompleteGamma (s + 1) (Complex.exp u) +
          Complex.exp (-Complex.exp u) / Complex.Gamma (s + 1)))) =
      Complex.Gamma (s + 1) - Complex.Gamma (s + 1) * Complex.exp (s * u) * Complex.exp u *
        Complex.tricomiIncompleteGamma (s + 1) (Complex.exp u) -
        Complex.exp (s * u) * Complex.exp (-Complex.exp u) := by
    have hmul : s * Complex.Gamma s = Complex.Gamma (s + 1) := hG_rec.symm
    calc s * (Complex.Gamma s *
        (1 - Complex.exp (s * u) *
          (Complex.exp u * Complex.tricomiIncompleteGamma (s + 1) (Complex.exp u) +
            Complex.exp (-Complex.exp u) / Complex.Gamma (s + 1))))
        = (s * Complex.Gamma s) *
          (1 - Complex.exp (s * u) *
            (Complex.exp u * Complex.tricomiIncompleteGamma (s + 1) (Complex.exp u) +
              Complex.exp (-Complex.exp u) / Complex.Gamma (s + 1))) := by ring
      _ = Complex.Gamma (s + 1) *
          (1 - Complex.exp (s * u) *
            (Complex.exp u * Complex.tricomiIncompleteGamma (s + 1) (Complex.exp u) +
              Complex.exp (-Complex.exp u) / Complex.Gamma (s + 1))) := by rw [hmul]
      _ = Complex.Gamma (s + 1) - Complex.Gamma (s + 1) * Complex.exp (s * u) * Complex.exp u *
            Complex.tricomiIncompleteGamma (s + 1) (Complex.exp u) -
            Complex.exp (s * u) * Complex.exp (-Complex.exp u) := by
          field_simp [hG1]
          ring
  rw [hrhs_cancel]
  ring

/-- Parameter recurrence on the logarithmic covering: for all $s, u \in \mathbb{C}$,
$\Gamma(s + 1, e^u) = s \Gamma(s, e^u) + \exp(s u - e^u)$. -/
theorem upperIncompleteGammaLog_add_one (s u : ℂ) :
    upperIncompleteGammaLog (s + 1) u =
      s * upperIncompleteGammaLog s u + Complex.exp (s * u - Complex.exp u) := by
  let f : ℂ → ℂ := fun z ↦ upperIncompleteGammaLog (z + 1) u
  let g : ℂ → ℂ := fun z ↦
    z * upperIncompleteGammaLog z u + Complex.exp (z * u - Complex.exp u)
  have hf : AnalyticOnNhd ℂ f Set.univ :=
    (differentiable_upperIncompleteGammaLog.comp
      ((differentiable_id.add_const 1).prodMk (differentiable_const u)))
      |>.differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    ((differentiable_id.mul
      (differentiable_upperIncompleteGammaLog.comp
        (differentiable_id.prodMk (differentiable_const u)))).add
      (Differentiable.cexp ((differentiable_id.mul_const u).sub_const (Complex.exp u))))
      |>.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h1W, hWV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open 1 h1W
    let z₀ : ℂ := 1 + ((min (δ / 2) (1 / 2) : ℝ) : ℂ)
    have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    have hz₀_re : 0 < z₀.re := by simp [z₀]; linarith
    have hz₀_ne : z₀ ≠ 1 := by
      intro h
      have := congr_arg Complex.re h
      simp [z₀] at this
      linarith
    have hz₀_ball : z₀ ∈ Metric.ball (1 : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, show z₀ - 1 = ((min (δ / 2) (1 / 2) : ℝ) : ℂ) by
        simp [z₀], Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    exact ⟨z₀, hWV ⟨hball hz₀_ball, hz₀_ne⟩, upperIncompleteGammaLog_add_one_of_re_pos hz₀_re u⟩
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ trivial hfreq trivial

/-- Parameter recurrence for principal-branch $\Gamma(s, x)$ ($x \neq 0$):
$\Gamma(s + 1, x) = s \Gamma(s, x) + x^s e^{-x}$. -/
theorem upperIncompleteGamma_add_one (s : ℂ) {x : ℂ} (hx : x ≠ 0) :
    upperIncompleteGamma (s + 1) x =
      s * upperIncompleteGamma s x + x ^ s * Complex.exp (-x) := by
  rw [upperIncompleteGamma_of_ne_zero (s + 1) hx, upperIncompleteGamma_of_ne_zero s hx,
    upperIncompleteGammaLog_add_one, Complex.exp_log hx, sub_eq_add_neg, Complex.exp_add,
    Complex.cpow_def_of_ne_zero hx, mul_comm s (Complex.log x)]

/-! ### 4. Real-Axis Tail and Origin Bounds -/

/-- Real-axis tail bound: for any $s \in \mathbb{C}$, there exists $C > 0$ such that for all
$v \ge 1$, $\|\Gamma(s, v)\| \le C e^{-v/2}$. -/
theorem exists_norm_upperIncompleteGamma_ofReal_tail_le (s : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      ‖upperIncompleteGamma s (v : ℂ)‖ ≤ C * Real.exp (-v / 2) := by
  let σ : ℝ := max s.re 1
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let J : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (σ - 1) * Real.exp (-(2⁻¹ * t))
  have hJ_int0 : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * Real.exp (-(2⁻¹ * t))) (Set.Ioi 0) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hσ_pos (by norm_num) le_rfl
  have hJ_nonneg : 0 ≤ J := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  let C : ℝ := J + 1
  refine ⟨C, by positivity, fun v hv ↦ ?_⟩
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  rw [upperIncompleteGamma_ofReal_eq_integral s hv_pos]
  calc ‖∫ t in Set.Ioi v, (t : ℂ) ^ (s - 1) * Complex.exp (-t)‖
      ≤ ∫ t in Set.Ioi v, ‖(t : ℂ) ^ (s - 1) * Complex.exp (-t)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi v, Real.exp (-v / 2) * (t ^ (σ - 1) * Real.exp (-(2⁻¹ * t))) := by
        refine MeasureTheory.setIntegral_mono_on (integrableOn_cpow_mul_exp_neg_Ioi s hv_pos).norm
          ((hJ_int0.mono_set (Set.Ioi_subset_Ioi hv_pos.le)).const_mul (Real.exp (-v / 2)))
          measurableSet_Ioi (fun t ht ↦ ?_)
        have ht1 : 1 ≤ t := hv.trans ht.le
        have ht0 : 0 < t := hv_pos.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
          ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        have hrpow : t ^ (s.re - 1) ≤ t ^ (σ - 1) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (sub_le_sub_right (le_max_left _ _) 1)
        have hexp : Real.exp (-t) ≤ Real.exp (-v / 2) * Real.exp (-(2⁻¹ * t)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [ht.le])
        calc t ^ (s.re - 1) * Real.exp (-t)
            ≤ t ^ (σ - 1) * (Real.exp (-v / 2) * Real.exp (-(2⁻¹ * t))) :=
              mul_le_mul hrpow hexp (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
          _ = Real.exp (-v / 2) * (t ^ (σ - 1) * Real.exp (-(2⁻¹ * t))) := by ring
    _ = Real.exp (-v / 2) * ∫ t in Set.Ioi v, t ^ (σ - 1) * Real.exp (-(2⁻¹ * t)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ Real.exp (-v / 2) * J := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine MeasureTheory.setIntegral_mono_set hJ_int0 ?_
          (Eventually.of_forall (Set.Ioi_subset_Ioi hv_pos.le))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    _ ≤ C * Real.exp (-v / 2) := by
        have : J ≤ C := by dsimp [C]; linarith
        nlinarith [Real.exp_pos (-v / 2)]

/-- Real-axis origin bound: for any $s \in \mathbb{C}$ and $\varepsilon > 0$, there exists $C > 0$
such that for all $0 < v \le 1$,
$\|\Gamma(s, v)\| \le C v^{\min(0, \mathrm{Re}\,s) - \varepsilon}$. -/
theorem exists_norm_upperIncompleteGamma_ofReal_origin_le (s : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
      ‖upperIncompleteGamma s (v : ℂ)‖ ≤ C * v ^ (min 0 s.re - ε) := by
  let α : ℝ := min 0 s.re - ε
  have hα_neg : α < 0 := by dsimp [α]; linarith [min_le_left (0 : ℝ) s.re]
  have hα_lt : α < s.re := by dsimp [α]; linarith [min_le_right (0 : ℝ) s.re]
  let T : ℝ := ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t)‖
  let C : ℝ := T + (-α)⁻¹ + 1
  have hneg_α_pos : 0 < -α := neg_pos.mpr hα_neg
  refine ⟨C, by positivity, fun v hv0 hv1 ↦ ?_⟩
  rw [upperIncompleteGamma_ofReal_eq_integral s hv0]
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Set.Ioi v) :=
    integrableOn_cpow_mul_exp_neg_Ioi s hv0
  have hsplit : (∫ t in Set.Ioi v, (t : ℂ) ^ (s - 1) * Complex.exp (-t)) =
      (∫ t in Set.Ioc v 1, (t : ℂ) ^ (s - 1) * Complex.exp (-t)) +
        (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hv1,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hv1))]
  rw [hsplit]
  have hv_one : 1 ≤ v ^ α := by
    have hv_pow : v ^ (-α) ≤ 1 := Real.rpow_le_one hv0.le hv1 hneg_α_pos.le
    have hmul : v ^ α * v ^ (-α) = 1 := by
      rw [← Real.rpow_add hv0, add_neg_cancel, Real.rpow_zero]
    have hvα_pos : 0 < v ^ α := Real.rpow_pos_of_pos hv0 α
    nlinarith
  have hlow : ‖∫ t in Set.Ioc v 1, (t : ℂ) ^ (s - 1) * Complex.exp (-t)‖ ≤
      (-α)⁻¹ * v ^ α := by
    calc ‖∫ t in Set.Ioc v 1, (t : ℂ) ^ (s - 1) * Complex.exp (-t)‖
        ≤ ∫ t in Set.Ioc v 1, ‖(t : ℂ) ^ (s - 1) * Complex.exp (-t)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc v 1, t ^ (α - 1) := by
          refine MeasureTheory.setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self).norm
            ?_ measurableSet_Ioc (fun t ht ↦ ?_)
          · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hv1]
            exact intervalIntegral.intervalIntegrable_rpow
              (Or.inr fun h ↦ by rw [Set.uIcc_of_le hv1] at h; linarith [h.1])
          · have ht0 : 0 < t := hv0.trans ht.1
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
              ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
            have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            calc t ^ (s.re - 1) * Real.exp (-t)
                ≤ t ^ (s.re - 1) * 1 :=
                  mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg ht0.le _)
              _ = t ^ (s.re - 1) := mul_one _
              _ ≤ t ^ (α - 1) :=
                  Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)
      _ = ∫ t in v..1, t ^ (α - 1) := (intervalIntegral.integral_of_le hv1).symm
      _ = (1 ^ α - v ^ α) / α := by
          rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
            rw [Set.uIcc_of_le hv1] at h; linarith [h.1]⟩), sub_add_cancel]
      _ = (-α)⁻¹ * (v ^ α - 1) := by
          rw [Real.one_rpow]
          have hα_ne : α ≠ 0 := hα_neg.ne
          field_simp [hα_ne]
          ring
      _ ≤ (-α)⁻¹ * v ^ α := by
          have : v ^ α - 1 ≤ v ^ α := by linarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
  calc ‖(∫ t in Set.Ioc v 1, (t : ℂ) ^ (s - 1) * Complex.exp (-t)) +
          (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t))‖
      ≤ ‖∫ t in Set.Ioc v 1, (t : ℂ) ^ (s - 1) * Complex.exp (-t)‖ + T := norm_add_le _ _
    _ ≤ (-α)⁻¹ * v ^ α + T * v ^ α := by
        have hT_nonneg : 0 ≤ T := norm_nonneg _
        nlinarith
    _ ≤ C * v ^ α := by
        have hvα_pos : 0 < v ^ α := Real.rpow_pos_of_pos hv0 α
        have : (-α)⁻¹ + T ≤ C := by dsimp [C]; linarith
        nlinarith

end Papers.arxiv_2312_03261
