module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v2, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03261.HypergeometricSeries
public import Papers.arxiv_2312_03261.IncompleteGamma.Basic
public import Papers.arxiv_2312_03261.Kernel

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Papers.arxiv_2312_03261.IncompleteGamma.BoundsAndMellin

/-!
# Rational Cosecant Kernels, Example 3, Corollary 1, and Counterexamples

This module formalizes the rational cosecant Kuznetsov kernel family, Example 3, Corollary 1,
and the associated sharpness counterexamples of Alexey Kuznetsov, *Series expansions for the
Riemann zeta function* (`arXiv:2312.03261v2`), working under standard Lean axioms.

## Main declarations

* **Rational cosecant Kuznetsov kernels and counterexample**:
  `isKuznetsovKernel_ratCosec`, `isKuznetsovKernel_cosecHalf`,
  `isKuznetsovKernel_cosecQuarter`, `not_isKuznetsovKernel_ratCosec_two`.
* **Example 3 and Corollary 1**:
  `mellinKernelLog_cosecHalf`, `mellinKernelLog_cosecHalf_eq_regularized`,
  `mellinKernel_cosecHalf`, `mellinKernel_cosecHalf_eq_regularized`,
  `corollary_1_log`, `corollary_1_zeta_log`, `corollary_1`, `corollary_1_zeta`,
  `not_tendstoUniformlyOn_cosecHalf_openStrip`.

## Source correspondence

* Section 2, Example 3, Corollary 1, and the rational cosecant kernel setup of Example 4
  (lines 460–505) of `arXiv:2312.03261v2`.

## Formalization notes

* In `arXiv:2312.03261v2`, Section 2, Theorem 1(ii), uniform convergence holds on compact subsets
  of `1 - a < Re s < a`, not uniformly on the whole open strip
  (`not_tendstoUniformlyOn_cosecHalf_openStrip`).
* In `arXiv:2312.03261v2`, Section 2, Example 4, the kernel `g(z) = π r / sin(π r z)` satisfies
  Theorem 1's condition `a = 1 / r > 1 / 2` only for `0 < r < 2`, and fails at `r = 2`
  (`not_isKuznetsovKernel_ratCosec_two`).
-/

public section

noncomputable section

open Complex Real Filter Finset Set MeasureTheory Topology
open scoped Nat

namespace Papers.arxiv_2312_03261

/-! ### Section 1: Rational Cosecant Kernel as Kuznetsov Kernel & Counterexample at `r = 2` -/

/-- For every `0 < r < 2`, the rational cosecant kernel `ratCosecKernel r` is a Kuznetsov kernel
with strip half-width `a = 1 / r` and vertical growth parameter `b = -2 * π * r`. -/
theorem isKuznetsovKernel_ratCosec {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    IsKuznetsovKernel (1 / r) (-2 * Real.pi * r) (ratCosecKernel r) where
  ha := by
    rw [one_div_lt_one_div (by norm_num : (0 : ℝ) < 2) hr]
    exact hr2
  hb := by
    have h1 : -2 * Real.pi * r < 0 := by nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  odd := fun z _ ↦ ratCosecKernel_neg r z
  differentiableOn := by
    have hset : ({z : ℂ | |z.re| < 1 / r} \ {0} : Set ℂ) =
        {z : ℂ | |z.re| < 1 / r ∧ z ≠ 0} := by
      ext z; simp [Set.mem_singleton_iff]
    rw [hset]
    exact differentiableOn_ratCosecKernel hr
  residue_zero := tendsto_mul_ratCosecKernel_nhdsNE_zero hr
  growth := by
    obtain ⟨C, hC, hbound⟩ := exists_norm_ratCosecKernel_le_exp_of_one_lt_abs_im hr
    exact ⟨C, hC, fun z _ him ↦ hbound z him⟩

/-- Specialization of `isKuznetsovKernel_ratCosec` to Example 3 (`r = 1 / 2`, `a = 2`,
`b = -π`). -/
theorem isKuznetsovKernel_cosecHalf :
    IsKuznetsovKernel 2 (-Real.pi) (ratCosecKernel (1 / 2)) := by
  have h := isKuznetsovKernel_ratCosec (r := 1 / 2) (by norm_num) (by norm_num)
  have ha : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  have hb : -2 * Real.pi * (1 / 2 : ℝ) = -Real.pi := by ring
  rwa [ha, hb] at h

/-- Specialization of `isKuznetsovKernel_ratCosec` to `r = 1 / 4` (`a = 4`, `b = -π / 2`). -/
theorem isKuznetsovKernel_cosecQuarter :
    IsKuznetsovKernel 4 (-(Real.pi / 2)) (ratCosecKernel (1 / 4)) := by
  have h := isKuznetsovKernel_ratCosec (r := 1 / 4) (by norm_num) (by norm_num)
  have ha : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
  have hb : -2 * Real.pi * (1 / 4 : ℝ) = -(Real.pi / 2) := by ring
  rwa [ha, hb] at h

/-- Counterexample refuting Example 4's unguarded `r > 0` claim for Theorem 1: at `r = 2`,
`ratCosecKernel 2` has a simple pole at `z = 1 / 2` inside every strip `|Re z| < a` with
`a > 1 / 2`, so it cannot satisfy `IsKuznetsovKernel a b` for any `a b : ℝ`. -/
theorem not_isKuznetsovKernel_ratCosec_two (a b : ℝ) :
    ¬ IsKuznetsovKernel a b (ratCosecKernel 2) := by
  intro hg
  set z₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hopen : IsOpen ({z : ℂ | |z.re| < a} \ ({0} : Set ℂ)) :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).sdiff
      isClosed_singleton
  have hz₀_mem : z₀ ∈ ({z : ℂ | |z.re| < a} \ ({0} : Set ℂ)) := by
    refine ⟨?_, ?_⟩
    · change |z₀.re| < a
      simp only [z₀, Complex.ofReal_re, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hg.ha
    · simp [z₀]
  have hcont : ContinuousAt (ratCosecKernel 2) z₀ :=
    (hg.differentiableOn.differentiableAt (hopen.mem_nhds hz₀_mem)).continuousAt
  have hcont_re : ContinuousAt (fun t : ℝ ↦ ratCosecKernel 2 (t : ℂ)) (1 / 2 : ℝ) :=
    ContinuousAt.comp (g := ratCosecKernel 2) (f := Complex.ofReal) hcont
      Complex.continuous_ofReal.continuousAt
  have hsin_cont : ContinuousAt
      (fun t : ℝ ↦ Complex.sin (((Real.pi * 2 : ℝ) : ℂ) * (t : ℂ))) (1 / 2 : ℝ) := by
    fun_prop
  have hlim0 : Tendsto (fun t : ℝ ↦
      Complex.sin (((Real.pi * 2 : ℝ) : ℂ) * (t : ℂ)) * ratCosecKernel 2 (t : ℂ))
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦
        Complex.sin (((Real.pi * 2 : ℝ) : ℂ) * (t : ℂ)) * ratCosecKernel 2 (t : ℂ))
        (𝓝[≠] (1 / 2 : ℝ))
        (𝓝 (Complex.sin (((Real.pi * 2 : ℝ) : ℂ) * z₀) * ratCosecKernel 2 z₀)) :=
      (hsin_cont.mul hcont_re).tendsto.mono_left nhdsWithin_le_nhds
    have hval : Complex.sin (((Real.pi * 2 : ℝ) : ℂ) * z₀) = 0 := by
      have : ((Real.pi * 2 : ℝ) : ℂ) * z₀ = (Real.pi : ℂ) := by
        simp only [z₀]; push_cast; ring
      rw [this, Complex.sin_pi]
    simpa only [hval, zero_mul] using hmul
  have hlimc : Tendsto (fun t : ℝ ↦
      Complex.sin (((Real.pi * 2 : ℝ) : ℂ) * (t : ℂ)) * ratCosecKernel 2 (t : ℂ))
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 ((Real.pi * 2 : ℝ) : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    have hIoo : Set.Ioo (1 / 4 : ℝ) (3 / 4) ∈ 𝓝 (1 / 2 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with t ht htne
    have hsin_ne : Complex.sin (((Real.pi * 2 : ℝ) : ℂ) * (t : ℂ)) ≠ 0 := by
      rw [show ((Real.pi * 2 : ℝ) : ℂ) * (t : ℂ) = ((Real.pi * 2 * t : ℝ) : ℂ) by
            push_cast; ring,
        ← Complex.ofReal_sin]
      refine Complex.ofReal_ne_zero.mpr ?_
      have harg_ne : Real.pi * 2 * t - Real.pi ≠ 0 := by
        intro heq
        have h2t : 2 * t = 1 :=
          mul_left_cancel₀ Real.pi_ne_zero (show Real.pi * (2 * t) = Real.pi * 1 by linarith)
        exact htne (show t = 1 / 2 by linarith)
      have habs : |Real.pi * 2 * t - Real.pi| < Real.pi / 2 := by
        rw [abs_lt]
        constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
      have hsin_shift :
          Real.sin (Real.pi * 2 * t) = -Real.sin (Real.pi * 2 * t - Real.pi) := by
        have := Real.sin_sub_pi (Real.pi * 2 * t)
        linarith
      rw [hsin_shift, neg_ne_zero]
      rcases lt_or_gt_of_ne harg_ne with hlt | hgt
      · have : Real.sin (Real.pi * 2 * t - Real.pi) < 0 := by
          rw [show Real.pi * 2 * t - Real.pi = -(-(Real.pi * 2 * t - Real.pi)) by ring,
            Real.sin_neg, neg_lt_zero]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [(abs_lt.mp habs).1, Real.pi_pos])
        exact this.ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt
          (by linarith [(abs_lt.mp habs).2, Real.pi_pos])).ne'
    rw [ratCosecKernel_def, mul_div_cancel₀ _ hsin_ne]
  have heq : ((Real.pi * 2 : ℝ) : ℂ) = 0 := tendsto_nhds_unique hlimc hlim0
  have hre : Real.pi * 2 = 0 := Complex.ofReal_eq_zero.mp heq
  linarith [Real.pi_pos]

/-! ### Section 2: Example 3, Corollary 1, and Open-Strip Uniform Convergence Counterexample -/

private lemma log_pi_mul_pos_sq (n : ℕ) :
    Complex.log ((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2) =
      Complex.log (Real.pi : ℂ) + 2 * Complex.log ((n + 1 : ℕ) : ℂ) := by
  have hpos : (0 : ℝ) < Real.pi * (n + 1 : ℝ) ^ 2 := by positivity
  have hcast : ((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2) =
      ((Real.pi * (n + 1 : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hlogn : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) := by
    simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one] using
      (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))).symm
  rw [hcast, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_log Real.pi_pos.le, hlogn,
    Real.log_mul Real.pi_ne_zero (by positivity), Real.log_pow]
  push_cast; ring

private lemma log_pos_mul_complex {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) :
    Complex.log ((c : ℂ) * z) = (Real.log c : ℂ) + Complex.log z := by
  have harg : Complex.arg ((c : ℂ) * z) = Complex.arg z := Complex.arg_real_mul z hc
  have hnorm : ‖(c : ℂ) * z‖ = c * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  apply Complex.ext
  · simp only [Complex.log_re, Complex.add_re, Complex.ofReal_re, hnorm]
    exact Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hz)
  · simp [Complex.log_im, harg]

private lemma log_pi_mul_tau_mul_sq_aux {τ : ℂ} (hτ : τ ≠ 0) (n : ℕ) :
    Complex.log ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) =
      Complex.log (Real.pi : ℂ) + Complex.log τ + 2 * Complex.log ((n + 1 : ℕ) : ℂ) := by
  have hpos : (0 : ℝ) < Real.pi * (n + 1 : ℝ) ^ 2 := by positivity
  rw [show (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 =
      ((Real.pi * (n + 1 : ℝ) ^ 2 : ℝ) : ℂ) * τ by push_cast; ring,
    log_pos_mul_complex hpos hτ]
  have hlogn : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) := by
    simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one] using
      (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))).symm
  rw [← Complex.ofReal_log Real.pi_pos.le, hlogn,
    Real.log_mul Real.pi_ne_zero (by positivity), Real.log_pow]
  push_cast; ring

/-- **Example 3** kernel identification on the universal logarithmic sheet (`|Im u| < 3π / 2`):
for `g(z) = (π / 2) / sin(π z / 2)` and `Re s > -2`,
`h(s, e^u) = (1 / 2) Γ(1 + s / 2) e^{e^u} Γ(-s / 2, e^u)`. -/
theorem mellinKernelLog_cosecHalf {s u : ℂ} (hs : -2 < s.re) (hu : |u.im| < 3 * Real.pi / 2) :
    mellinKernelLog 2 (ratCosecKernel (1 / 2)) s u =
      (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.exp (Complex.exp u) *
        upperIncompleteGammaLog (-s / 2) u := by
  set F : ℂ → ℂ := fun v ↦
    (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.exp (Complex.exp v) *
      upperIncompleteGammaLog (-s / 2) v
  have hF_an : AnalyticOnNhd ℂ F {v : ℂ | |v.im| < Real.pi / 2 - (-Real.pi)} := by
    intro v _
    have hexp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.exp w)) v :=
      (analyticAt_cexp (z := Complex.exp v)).comp (analyticAt_cexp (z := v))
    have hgam : AnalyticAt ℂ (fun w : ℂ ↦ upperIncompleteGammaLog (-s / 2) w) v :=
      (analyticOnNhd_upperIncompleteGammaLog (-s / 2, v) trivial).comp
        (analyticAt_const.prod analyticAt_id)
    exact (analyticAt_const.mul hexp).mul hgam
  have hγ : canonicalContour 2 s ∈ Set.Ioo (max 0 s.re / 2) ((2 + s.re) / 2) :=
    canonicalContour_mem_Ioo (by norm_num : (0 : ℝ) < 2) hs
  have hF_mel : ∀ y : ℝ, HasMellin (fun x : ℝ ↦ F (Real.log x))
      ((canonicalContour 2 s : ℂ) + (y : ℂ) * Complex.I)
      (Complex.Gamma ((canonicalContour 2 s : ℂ) + (y : ℂ) * Complex.I) *
        ratCosecKernel (1 / 2) (2 * ((canonicalContour 2 s : ℂ) + (y : ℂ) * Complex.I) - s)) := by
    intro y
    set w : ℂ := (canonicalContour 2 s : ℂ) + (y : ℂ) * Complex.I
    have hw_re : w.re = canonicalContour 2 s := by simp [w]
    have hlo : max 0 (-(-s / 2).re) < w.re := by
      rw [hw_re]
      have hre : -(-s / 2).re = s.re / 2 := by simp [neg_div]
      rw [hre]
      have hmax : max (0 : ℝ) (s.re / 2) = max 0 s.re / 2 := by
        rcases le_total 0 s.re with h0 | h0
        · rw [max_eq_right h0, max_eq_right (by linarith)]
        · rw [max_eq_left h0, max_eq_left (by linarith)]; norm_num
      rw [hmax]
      exact hγ.1
    have hhi : w.re < 1 - (-s / 2).re := by
      rw [hw_re]
      have hre : 1 - (-s / 2).re = (2 + s.re) / 2 := by simp [neg_div]; ring
      rw [hre]
      exact hγ.2
    have hbase := hasMellin_exp_mul_upperIncompleteGamma (ν := -s / 2) (z := w) hlo hhi
    set c : ℂ := (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2)
    have hscaled : HasMellin
        (fun x : ℝ ↦ c * (Complex.exp (x : ℂ) * upperIncompleteGamma (-s / 2) (x : ℂ))) w
        (c * (Real.pi * Complex.Gamma w /
          (Complex.Gamma (1 - (-s / 2)) * Complex.sin (Real.pi * (-s / 2 + w))))) := by
      simpa only [smul_eq_mul] using hasMellin_const_smul hbase.1 c |> fun h ↦ by
        rwa [hbase.2] at h
    have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
        F (Real.log x) = c * (Complex.exp (x : ℂ) * upperIncompleteGamma (-s / 2) (x : ℂ)) := by
      intro x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
      simp only [F, c]
      rw [Complex.ofReal_log (Set.mem_Ioi.mp hx).le, Complex.exp_log hx0,
        upperIncompleteGamma_of_ne_zero (-s / 2) hx0]
      ring
    have hval : c * (Real.pi * Complex.Gamma w /
        (Complex.Gamma (1 - (-s / 2)) * Complex.sin (Real.pi * (-s / 2 + w)))) =
        Complex.Gamma w * ratCosecKernel (1 / 2) (2 * w - s) := by
      have h1s : 1 - (-s / 2) = 1 + s / 2 := by ring
      have hGne : Complex.Gamma (1 + s / 2) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      have harg : (Real.pi : ℂ) * (-s / 2 + w) = ((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s) := by
        push_cast; ring
      rw [ratCosecKernel_half_eq, h1s, harg]
      simp only [c]
      have hcancel : Complex.Gamma (1 + s / 2) *
          ((Real.pi : ℂ) * Complex.Gamma w /
            (Complex.Gamma (1 + s / 2) *
              Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s)))) =
          (Real.pi : ℂ) * Complex.Gamma w /
            Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s)) := by
        rw [mul_div_assoc', mul_div_mul_left _ _ hGne]
      calc (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) *
              ((Real.pi : ℂ) * Complex.Gamma w /
                (Complex.Gamma (1 + s / 2) *
                  Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s))))
          = (1 / 2 : ℂ) * (Complex.Gamma (1 + s / 2) *
              ((Real.pi : ℂ) * Complex.Gamma w /
                (Complex.Gamma (1 + s / 2) *
                  Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s))))) := by ring
        _ = (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.Gamma w /
              Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s))) := by rw [hcancel]
        _ = Complex.Gamma w *
              (((Real.pi / 2 : ℝ) : ℂ) /
                Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s))) := by
              push_cast; ring
    refine ⟨?_, ?_⟩
    · exact hscaled.1.congr_fun (fun x hx ↦ by
        simp only [smul_eq_mul]
        rw [hcongr x hx]) measurableSet_Ioi
    · rw [← hval, ← hscaled.2]
      exact setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
        simp only [smul_eq_mul]
        rw [hcongr x hx])
  have heq := eqOn_mellinKernelLog_of_hasMellin isKuznetsovKernel_cosecHalf hs hγ hF_an hF_mel
    u (by linarith)
  exact heq.symm

/-- **Example 3** regularized form on the universal logarithmic sheet (`|Im u| < 3π / 2`):
for `Re s > -2` and `s ∉ 2ℤ`,
`h(s, e^u) = -((π / 2) / sin(π s / 2)) e^{e^u} Q(-s / 2, e^u)`. -/
theorem mellinKernelLog_cosecHalf_eq_regularized {s u : ℂ} (hs : -2 < s.re)
    (hs_even : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (hu : |u.im| < 3 * Real.pi / 2) :
    mellinKernelLog 2 (ratCosecKernel (1 / 2)) s u =
      -((Real.pi / 2 : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2) *
        Complex.exp (Complex.exp u) * regularizedUpperGammaLog (-s / 2) u := by
  rw [mellinKernelLog_cosecHalf hs hu]
  have hne : ∀ n : ℕ, -s / 2 ≠ -(n : ℂ) := by
    intro n h
    apply hs_even (n : ℤ)
    push_cast
    linear_combination -2 * h
  rw [upperIncompleteGammaLog_eq_gamma_mul hne]
  have href := Complex.Gamma_mul_Gamma_one_sub (-s / 2)
  have h1s : 1 - (-s / 2) = 1 + s / 2 := by ring
  have hsin : Complex.sin ((Real.pi : ℂ) * (-s / 2)) = -Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (-s / 2) = -((Real.pi : ℂ) * s / 2) by ring, Complex.sin_neg]
  rw [h1s, hsin] at href
  have hprod : (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.Gamma (-s / 2) =
      -((Real.pi / 2 : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2) := by
    calc (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.Gamma (-s / 2)
        = (1 / 2 : ℂ) * (Complex.Gamma (-s / 2) * Complex.Gamma (1 + s / 2)) := by ring
      _ = (1 / 2 : ℂ) * ((Real.pi : ℂ) / -Complex.sin ((Real.pi : ℂ) * s / 2)) := by rw [href]
      _ = -((Real.pi / 2 : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2) := by push_cast; ring
  calc (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.exp (Complex.exp u) *
        (Complex.Gamma (-s / 2) * regularizedUpperGammaLog (-s / 2) u)
      = ((1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.Gamma (-s / 2)) *
          Complex.exp (Complex.exp u) * regularizedUpperGammaLog (-s / 2) u := by ring
    _ = -((Real.pi / 2 : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2) *
          Complex.exp (Complex.exp u) * regularizedUpperGammaLog (-s / 2) u := by rw [hprod]

/-- Principal-branch **Example 3** kernel identification for all `x ≠ 0` and `Re s > -2`. -/
theorem mellinKernel_cosecHalf {s x : ℂ} (hs : -2 < s.re) (hx : x ≠ 0) :
    mellinKernel 2 (ratCosecKernel (1 / 2)) s x =
      (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.exp x *
        upperIncompleteGamma (-s / 2) x := by
  have hu : |(Complex.log x).im| < 3 * Real.pi / 2 := by
    rw [Complex.log_im]
    linarith [Complex.abs_arg_le_pi x, Real.pi_pos]
  rw [mellinKernel_def, mellinKernelLog_cosecHalf hs hu, Complex.exp_log hx,
    upperIncompleteGamma_of_ne_zero (-s / 2) hx]

/-- Principal-branch **Example 3** regularized kernel identification for all `x ≠ 0`, `Re s > -2`,
and `s ∉ 2ℤ`. -/
theorem mellinKernel_cosecHalf_eq_regularized {s x : ℂ} (hs : -2 < s.re)
    (hs_even : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (hx : x ≠ 0) :
    mellinKernel 2 (ratCosecKernel (1 / 2)) s x =
      -((Real.pi / 2 : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2) *
        Complex.exp x * regularizedUpperGamma (-s / 2) x := by
  have hu : |(Complex.log x).im| < 3 * Real.pi / 2 := by
    rw [Complex.log_im]
    linarith [Complex.abs_arg_le_pi x, Real.pi_pos]
  rw [mellinKernel_def, mellinKernelLog_cosecHalf_eq_regularized hs hs_even hu, Complex.exp_log hx,
    regularizedUpperGamma_of_ne_zero (-s / 2) hx]

private lemma not_even_int_of_mem_strip {s : ℂ} (hs_lo : -1 < s.re) (hs_hi : s.re < 2)
    (hs0 : s ≠ 0) : ∀ k : ℤ, s ≠ 2 * (k : ℂ) := by
  intro k hk
  have hre : s.re = 2 * (k : ℝ) := by
    have := congrArg Complex.re hk
    simpa using this
  have hk_gt : (-1 : ℤ) < k := by
    have : (-1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_lt : k < 1 := by
    have : (k : ℝ) < (1 : ℝ) := by linarith
    exact_mod_cast this
  have hk0 : k = 0 := by omega
  subst hk0
  exact hs0 (by simpa using hk)

private lemma exp_log_pi_add_u_add_two_log (u : ℂ) (n : ℕ) :
    Complex.exp (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)) =
      (Real.pi : ℂ) * Complex.exp u * ((n + 1 : ℕ) : ℂ) ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hpi,
    show 2 * Complex.log ((n + 1 : ℕ) : ℂ) =
      Complex.log ((n + 1 : ℕ) : ℂ) + Complex.log ((n + 1 : ℕ) : ℂ) by ring,
    Complex.exp_add, Complex.exp_log hn, sq]

private lemma im_log_pi_add_u_add_two_log (u : ℂ) (n : ℕ) :
    (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)).im = u.im := by
  have hpi : (Complex.log (Real.pi : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.ofReal_im]
  have hn : (Complex.log ((n + 1 : ℕ) : ℂ)).im = 0 := by
    have : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) := by
      simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one] using
        (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))).symm
    rw [this, Complex.ofReal_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, hpi, hn,
    mul_zero, zero_mul, add_zero, zero_add]

/-- **Corollary 1** of `arXiv:2312.03261v2` on the universal logarithmic sheet (`|Im u| < 3π / 2`)
for `completedRiemannZeta s` and `-1 < Re s < 2`, `s ≠ 0, 1`. -/
theorem corollary_1_log {u s : ℂ} (hu : |u.im| < 3 * Real.pi / 2)
    (hs_lo : -1 < s.re) (hs_hi : s.re < 2) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      -((Real.pi : ℂ) * Complex.exp (s * u / 2) / Complex.sin ((Real.pi : ℂ) * s / 2)) *
        ((1 / 2 : ℂ) + ∑' n : ℕ,
          Complex.exp ((Real.pi : ℂ) * Complex.exp u * ((n + 1 : ℕ) : ℂ) ^ 2) *
            regularizedUpperGammaLog (-s / 2)
              (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) -
      ((Real.pi : ℂ) * Complex.exp ((s - 1) * u / 2) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
        ((1 / 2 : ℂ) + ∑' n : ℕ,
          Complex.exp ((Real.pi : ℂ) * Complex.exp (-u) * ((n + 1 : ℕ) : ℂ) ^ 2) *
            regularizedUpperGammaLog ((s - 1) / 2)
              (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) := by
  have hmain := theorem_1_part_ii_log isKuznetsovKernel_cosecHalf
    (by linarith : |u.im| < Real.pi / 2 - (-Real.pi))
    (by linarith : 1 - 2 < s.re) hs_hi hs0 hs1
  have hs_even : ∀ k : ℤ, s ≠ 2 * (k : ℂ) := not_even_int_of_mem_strip hs_lo hs_hi hs0
  have h1s_even : ∀ k : ℤ, 1 - s ≠ 2 * (k : ℂ) :=
    not_even_int_of_mem_strip (by simp; linarith) (by simp; linarith) (sub_ne_zero.mpr hs1.symm)
  have hsin1s : Complex.sin ((Real.pi : ℂ) * (1 - s) / 2) =
      Complex.cos ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
      Complex.sin_pi_div_two_sub]
  have hg1 : ratCosecKernel (1 / 2) s =
      ((Real.pi / 2 : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [ratCosecKernel_half_eq]; congr 2; push_cast; ring
  have hg2 : ratCosecKernel (1 / 2) (1 - s) =
      ((Real.pi / 2 : ℝ) : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2) := by
    rw [ratCosecKernel_half_eq,
      show ((Real.pi / 2 : ℝ) : ℂ) * (1 - s) = (Real.pi : ℂ) * (1 - s) / 2 by push_cast; ring,
      hsin1s]
  have hterm1 : (fun n : ℕ ↦ mellinKernelLog 2 (ratCosecKernel (1 / 2)) s
      (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) =
      fun n : ℕ ↦ (-((Real.pi / 2 : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2)) *
        (Complex.exp ((Real.pi : ℂ) * Complex.exp u * ((n + 1 : ℕ) : ℂ) ^ 2) *
          regularizedUpperGammaLog (-s / 2)
            (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) := by
    ext n
    have hun : |(Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)).im| <
        3 * Real.pi / 2 := by rwa [im_log_pi_add_u_add_two_log]
    rw [mellinKernelLog_cosecHalf_eq_regularized (by linarith) hs_even hun,
      exp_log_pi_add_u_add_two_log, mul_assoc]
  have hterm2 : (fun n : ℕ ↦ mellinKernelLog 2 (ratCosecKernel (1 / 2)) (1 - s)
      (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) =
      fun n : ℕ ↦ (-((Real.pi / 2 : ℝ) : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
        (Complex.exp ((Real.pi : ℂ) * Complex.exp (-u) * ((n + 1 : ℕ) : ℂ) ^ 2) *
          regularizedUpperGammaLog ((s - 1) / 2)
            (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) := by
    ext n
    have hsub : Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ) =
        Complex.log (Real.pi : ℂ) + (-u) + 2 * Complex.log ((n + 1 : ℕ) : ℂ) := by ring
    have hvn : |(Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)).im| <
        3 * Real.pi / 2 := by
      rw [hsub, im_log_pi_add_u_add_two_log, Complex.neg_im, abs_neg]; exact hu
    rw [mellinKernelLog_cosecHalf_eq_regularized (by simp; linarith) h1s_even hvn,
      hsin1s, show -(1 - s) / 2 = (s - 1) / 2 by ring, hsub, exp_log_pi_add_u_add_two_log,
      ← hsub, mul_assoc]
  rw [hmain, hg1, hg2, hterm1, hterm2, tsum_mul_left, tsum_mul_left]
  push_cast
  ring

/-- **Corollary 1** of `arXiv:2312.03261v2` in explicit `π^{-s/2} Γ(s/2) ζ(s)` form on the
universal logarithmic sheet (`|Im u| < 3π / 2`), for `-1 < Re s < 2` and `s ≠ 0, 1`. -/
theorem corollary_1_zeta_log {u s : ℂ} (hu : |u.im| < 3 * Real.pi / 2)
    (hs_lo : -1 < s.re) (hs_hi : s.re < 2) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s =
      -((Real.pi : ℂ) * Complex.exp (s * u / 2) / Complex.sin ((Real.pi : ℂ) * s / 2)) *
        ((1 / 2 : ℂ) + ∑' n : ℕ,
          Complex.exp ((Real.pi : ℂ) * Complex.exp u * ((n + 1 : ℕ) : ℂ) ^ 2) *
            regularizedUpperGammaLog (-s / 2)
              (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) -
      ((Real.pi : ℂ) * Complex.exp ((s - 1) * u / 2) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
        ((1 / 2 : ℂ) + ∑' n : ℕ,
          Complex.exp ((Real.pi : ℂ) * Complex.exp (-u) * ((n + 1 : ℕ) : ℂ) ^ 2) *
            regularizedUpperGammaLog ((s - 1) / 2)
              (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) := by
  have hs_even : ∀ k : ℕ, s ≠ -2 * (k : ℂ) := by
    intro k hk
    rcases k with _ | k
    · exact hs0 (by simpa using hk)
    · have hre : s.re = -2 * ((k + 1 : ℕ) : ℝ) := by
        have := congrArg Complex.re hk
        simpa using this
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
  have h1 := theorem_1_part_ii_zeta_log isKuznetsovKernel_cosecHalf
    (by linarith : |u.im| < Real.pi / 2 - (-Real.pi))
    (by linarith : 1 - 2 < s.re) hs_hi hs0 hs1 hs_even
  have h2 := theorem_1_part_ii_log isKuznetsovKernel_cosecHalf
    (by linarith : |u.im| < Real.pi / 2 - (-Real.pi))
    (by linarith : 1 - 2 < s.re) hs_hi hs0 hs1
  rw [h1, ← h2]
  exact corollary_1_log hu hs_lo hs_hi hs0 hs1

/-- Principal-branch **Corollary 1** of `arXiv:2312.03261v2` for `τ ∈ Complex.slitPlane` and
`-1 < Re s < 2`, `s ≠ 0, 1`, with `completedRiemannZeta s` on the left-hand side. -/
theorem corollary_1 {τ s : ℂ} (hτ : τ ∈ Complex.slitPlane)
    (hs_lo : -1 < s.re) (hs_hi : s.re < 2) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      -((Real.pi : ℂ) * τ ^ (s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2)) *
        ((1 / 2 : ℂ) + ∑' n : ℕ,
          Complex.exp ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) *
            regularizedUpperGamma (-s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) -
      ((Real.pi : ℂ) * τ ^ ((s - 1) / 2) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
        ((1 / 2 : ℂ) + ∑' n : ℕ,
          Complex.exp ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2) *
            regularizedUpperGamma ((s - 1) / 2)
              ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2)) := by
  have ⟨harg_ne, hτ0⟩ := Complex.mem_slitPlane_iff_arg.mp hτ
  have hu : |(Complex.log τ).im| < 3 * Real.pi / 2 := by
    rw [Complex.log_im]
    linarith [Complex.abs_arg_le_pi τ, Real.pi_pos]
  have hlog := corollary_1_log (u := Complex.log τ) hu hs_lo hs_hi hs0 hs1
  have hpow1 : Complex.exp (s * Complex.log τ / 2) = τ ^ (s / 2) := by
    rw [Complex.cpow_def_of_ne_zero hτ0]; congr 1; ring
  have hpow2 : Complex.exp ((s - 1) * Complex.log τ / 2) = τ ^ ((s - 1) / 2) := by
    rw [Complex.cpow_def_of_ne_zero hτ0]; congr 1; ring
  have hexp1 : Complex.exp (Complex.log τ) = τ := Complex.exp_log hτ0
  have hexp2 : Complex.exp (-Complex.log τ) = τ⁻¹ := by rw [Complex.exp_neg, hexp1]
  have hq1 : ∀ n : ℕ, regularizedUpperGammaLog (-s / 2)
      (Complex.log (Real.pi : ℂ) + Complex.log τ + 2 * Complex.log ((n + 1 : ℕ) : ℂ)) =
      regularizedUpperGamma (-s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) := by
    intro n
    have hx0 : (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hτ0)
        (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    rw [regularizedUpperGamma_of_ne_zero _ hx0, log_pi_mul_tau_mul_sq_aux hτ0 n]
  have hq2 : ∀ n : ℕ, regularizedUpperGammaLog ((s - 1) / 2)
      (Complex.log (Real.pi : ℂ) - Complex.log τ + 2 * Complex.log ((n + 1 : ℕ) : ℂ)) =
      regularizedUpperGamma ((s - 1) / 2) ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2) := by
    intro n
    have hx0 : (Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (inv_ne_zero hτ0)) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    rw [regularizedUpperGamma_of_ne_zero _ hx0, log_pi_mul_tau_mul_sq_aux (inv_ne_zero hτ0) n,
      Complex.log_inv τ harg_ne,
      show Complex.log (Real.pi : ℂ) + -Complex.log τ =
        Complex.log (Real.pi : ℂ) - Complex.log τ by ring]
  simpa only [hpow1, hpow2, hexp1, hexp2, hq1, hq2] using hlog

/-- Principal-branch **Corollary 1** of `arXiv:2312.03261v2` in explicit
`π^{-s/2} Γ(s/2) ζ(s)` form for `τ ∈ Complex.slitPlane` and `-1 < Re s < 2`, `s ≠ 0, 1`. -/
theorem corollary_1_zeta {τ s : ℂ} (hτ : τ ∈ Complex.slitPlane)
    (hs_lo : -1 < s.re) (hs_hi : s.re < 2) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s =
      -((Real.pi : ℂ) * τ ^ (s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2)) *
        ((1 / 2 : ℂ) + ∑' n : ℕ,
          Complex.exp ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) *
            regularizedUpperGamma (-s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) -
      ((Real.pi : ℂ) * τ ^ ((s - 1) / 2) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
        ((1 / 2 : ℂ) + ∑' n : ℕ,
          Complex.exp ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2) *
            regularizedUpperGamma ((s - 1) / 2)
              ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2)) := by
  have ⟨_, hτ0⟩ := Complex.mem_slitPlane_iff_arg.mp hτ
  have hu : |(Complex.log τ).im| < 3 * Real.pi / 2 := by
    rw [Complex.log_im]
    linarith [Complex.abs_arg_le_pi τ, Real.pi_pos]
  rw [corollary_1_zeta_log hu hs_lo hs_hi hs0 hs1, ← corollary_1_log hu hs_lo hs_hi hs0 hs1]
  exact corollary_1 hτ hs_lo hs_hi hs0 hs1

/-- Counterexample refuting the open-strip uniform convergence claim of Theorem 1(ii) in
`arXiv:2312.03261v2`: for Example 3 (`g(z) = (π / 2) / sin(π z / 2)`, `a = 2`, `u = 0`), the
series `∑' n, h(1 - s, π (n + 1)^2)` does not converge uniformly on the open strip
`{s : ℂ | -1 < Re s ∧ Re s < 2}`, since its partial sums blow up like the harmonic series as
`s → 2⁻` along the real axis. -/
theorem not_tendstoUniformlyOn_cosecHalf_openStrip :
    ¬ TendstoUniformlyOn
      (fun N : ℕ ↦ fun s : ℂ ↦ ∑ n ∈ Finset.range N,
        mellinKernelLog 2 (ratCosecKernel (1 / 2)) (1 - s)
          (Complex.log (Real.pi : ℂ) + 2 * Complex.log ((n + 1 : ℕ) : ℂ)))
      (fun s : ℂ ↦ ∑' n : ℕ,
        mellinKernelLog 2 (ratCosecKernel (1 / 2)) (1 - s)
          (Complex.log (Real.pi : ℂ) + 2 * Complex.log ((n + 1 : ℕ) : ℂ)))
      atTop {s : ℂ | -1 < s.re ∧ s.re < 2} := by
  intro hunif
  set term : ℂ → ℕ → ℂ := fun s n ↦
    mellinKernelLog 2 (ratCosecKernel (1 / 2)) (1 - s)
      (Complex.log (Real.pi : ℂ) + 2 * Complex.log ((n + 1 : ℕ) : ℂ))
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one).exists_forall_of_atTop
  have hIco_lt : ∀ M : ℕ, N ≤ M → ∀ s : ℂ, -1 < s.re → s.re < 2 →
      ‖∑ n ∈ Finset.Ico N M, term s n‖ < 2 := by
    intro M hNM s hs1 hs2
    have hM := hN M hNM s ⟨hs1, hs2⟩
    have hN0 := hN N le_rfl s ⟨hs1, hs2⟩
    have hsum : ∑ n ∈ Finset.Ico N M, term s n =
        (∑ n ∈ Finset.range M, term s n) - ∑ n ∈ Finset.range N, term s n := by
      have := Finset.sum_range_add_sum_Ico (fun n ↦ term s n) hNM
      linear_combination this
    rw [hsum]
    have htri : ‖(∑ n ∈ Finset.range M, term s n) - ∑ n ∈ Finset.range N, term s n‖ ≤
        dist (∑' n, term s n) (∑ n ∈ Finset.range M, term s n) +
        dist (∑' n, term s n) (∑ n ∈ Finset.range N, term s n) := by
      rw [← dist_eq_norm, dist_comm (∑' n, term s n) (∑ n ∈ Finset.range M, term s n)]
      exact dist_triangle _ _ _
    linarith
  -- Real lower bound for each term at real `σ ∈ (1, 2)`
  set B : ℝ := Real.pi + 1
  have hB1 : 1 ≤ B := by linarith [Real.pi_pos]
  have hBpos : 0 < B := by linarith
  have hterm_real : ∀ σ : ℝ, 1 < σ → σ < 2 → ∀ n : ℕ,
      ∃ r : ℝ, term (σ : ℂ) n = (r : ℂ) ∧
        (1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) * Real.exp (-1) * B⁻¹ *
          ((n + 1 : ℝ) ^ (σ - 3)) ≤ r := by
    intro σ hσ1 hσ2 n
    set x : ℝ := Real.pi * ((n + 1 : ℝ) ^ 2)
    have hx_pos : 0 < x := by positivity
    have hlogx : Complex.log (Real.pi : ℂ) + 2 * Complex.log ((n + 1 : ℕ) : ℂ) =
        ((Real.log x : ℝ) : ℂ) := by
      rw [← log_pi_mul_pos_sq n,
        show (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 = (x : ℂ) by simp only [x]; push_cast; ring,
        ← Complex.ofReal_log hx_pos.le]
    have hker := mellinKernelLog_cosecHalf (s := 1 - (σ : ℂ)) (u := ((Real.log x : ℝ) : ℂ))
      (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
      (by simp only [Complex.ofReal_im, abs_zero]; positivity)
    have h1 : 1 + (1 - (σ : ℂ)) / 2 = (((3 - σ) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : -(1 - (σ : ℂ)) / 2 = (((σ - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((σ - 3) / 2) * Real.exp (-t)) (Set.Ioi x) := by
      have hc := integrableOn_cpow_mul_exp_neg_Ioi (((σ - 1) / 2 : ℝ) : ℂ) hx_pos
      refine hc.re.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := lt_trans hx_pos (Set.mem_Ioi.mp ht)
      dsimp only
      rw [show (((σ - 1) / 2 : ℝ) : ℂ) - 1 = (((σ - 3) / 2 : ℝ) : ℂ) by push_cast; ring,
        show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht_pos.le, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hinc : upperIncompleteGammaLog (((σ - 1) / 2 : ℝ) : ℂ) ((Real.log x : ℝ) : ℂ) =
        ((∫ t in Set.Ioi x, t ^ ((σ - 3) / 2) * Real.exp (-t) : ℝ) : ℂ) := by
      rw [upperIncompleteGammaLog_ofReal_log _ hx_pos]
      have hcongr : (∫ t in Set.Ioi x, (t : ℂ) ^ ((((σ - 1) / 2 : ℝ) : ℂ) - 1) *
          Complex.exp (-(t : ℂ))) =
          ∫ t in Set.Ioi x, Complex.ofRealCLM (t ^ ((σ - 3) / 2) * Real.exp (-t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
        have ht_pos : 0 < t := lt_trans hx_pos (Set.mem_Ioi.mp ht)
        rw [show (((σ - 1) / 2 : ℝ) : ℂ) - 1 = (((σ - 3) / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht_pos.le, Complex.ofRealCLM_apply, Complex.ofReal_mul,
          Complex.ofReal_exp, Complex.ofReal_neg]
      rw [hcongr, Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply]
    refine ⟨(1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) * Real.exp x *
        ∫ t in Set.Ioi x, t ^ ((σ - 3) / 2) * Real.exp (-t), ?_, ?_⟩
    · simp only [term, hlogx, hker, h1, h2, Complex.Gamma_ofReal]
      rw [show Complex.exp (Complex.exp ((Real.log x : ℝ) : ℂ)) = ((Real.exp x : ℝ) : ℂ) by
        rw [← Complex.ofReal_exp, Real.exp_log hx_pos, Complex.ofReal_exp]]
      rw [hinc]
      push_cast; rfl
    · have hsub : Set.Ioo x (x + 1) ⊆ Set.Ioi x := fun t ht ↦ ht.1
      have hnn : ∀ t ∈ Set.Ioi x, 0 ≤ t ^ ((σ - 3) / 2) * Real.exp (-t) := fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (lt_trans hx_pos ht).le _) (Real.exp_pos _).le
      have hmono1 : (∫ t in Set.Ioo x (x + 1), t ^ ((σ - 3) / 2) * Real.exp (-t)) ≤
          ∫ t in Set.Ioi x, t ^ ((σ - 3) / 2) * Real.exp (-t) :=
        setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
          (Eventually.of_forall hsub)
      have hconst_int : IntegrableOn
          (fun _ : ℝ ↦ (x + 1) ^ ((σ - 3) / 2) * Real.exp (-(x + 1))) (Set.Ioo x (x + 1)) :=
        integrableOn_const (by simp [Real.volume_Ioo])
      have hmono2 :
          (∫ _ in Set.Ioo x (x + 1), (x + 1) ^ ((σ - 3) / 2) * Real.exp (-(x + 1))) ≤
          ∫ t in Set.Ioo x (x + 1), t ^ ((σ - 3) / 2) * Real.exp (-t) := by
        refine setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_
        have hpow_le : (x + 1) ^ ((σ - 3) / 2) ≤ t ^ ((σ - 3) / 2) :=
          Real.rpow_le_rpow_of_nonpos (lt_trans hx_pos ht.1) ht.2.le (by linarith)
        have hexp_le : Real.exp (-(x + 1)) ≤ Real.exp (-t) :=
          Real.exp_le_exp.mpr (by linarith [ht.2])
        exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le
          (Real.rpow_nonneg (lt_trans hx_pos ht.1).le _)
      have heval : (∫ _ in Set.Ioo x (x + 1), (x + 1) ^ ((σ - 3) / 2) * Real.exp (-(x + 1))) =
          (x + 1) ^ ((σ - 3) / 2) * Real.exp (-(x + 1)) := by
        simp
      have hx1_le : x + 1 ≤ B * ((n + 1 : ℝ) ^ 2) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        dsimp only [x, B]
        nlinarith
      have hrpow_lb : B⁻¹ * (n + 1 : ℝ) ^ (σ - 3) ≤ (x + 1) ^ ((σ - 3) / 2) := by
        have hstep1 : (B * (n + 1 : ℝ) ^ 2) ^ ((σ - 3) / 2) ≤ (x + 1) ^ ((σ - 3) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hx1_le (by linarith)
        have hstep2 : (B * (n + 1 : ℝ) ^ 2) ^ ((σ - 3) / 2) =
            B ^ ((σ - 3) / 2) * (n + 1 : ℝ) ^ (σ - 3) := by
          rw [Real.mul_rpow hBpos.le (by positivity),
            ← Real.rpow_natCast (n + 1 : ℝ) 2, ← Real.rpow_mul (by positivity)]
          congr 2; push_cast; ring
        have hB : B⁻¹ ≤ B ^ ((σ - 3) / 2) := by
          rw [← Real.rpow_neg_one B]
          exact Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
        calc B⁻¹ * (n + 1 : ℝ) ^ (σ - 3)
            ≤ B ^ ((σ - 3) / 2) * (n + 1 : ℝ) ^ (σ - 3) :=
              mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (by positivity) _)
          _ = (B * (n + 1 : ℝ) ^ 2) ^ ((σ - 3) / 2) := hstep2.symm
          _ ≤ (x + 1) ^ ((σ - 3) / 2) := hstep1
      have hGpos : 0 < Real.Gamma ((3 - σ) / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hexp_mul : Real.exp x * ((x + 1) ^ ((σ - 3) / 2) * Real.exp (-(x + 1))) =
          Real.exp (-1) * (x + 1) ^ ((σ - 3) / 2) := by
        rw [show Real.exp x * ((x + 1) ^ ((σ - 3) / 2) * Real.exp (-(x + 1))) =
            (Real.exp x * Real.exp (-(x + 1))) * (x + 1) ^ ((σ - 3) / 2) by ring,
          ← Real.exp_add, show x + -(x + 1) = -1 by ring]
      calc (1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) * Real.exp (-1) * B⁻¹ *
              (n + 1 : ℝ) ^ (σ - 3)
          = (1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) * Real.exp (-1) *
              (B⁻¹ * (n + 1 : ℝ) ^ (σ - 3)) := by ring
        _ ≤ (1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) * Real.exp (-1) *
              (x + 1) ^ ((σ - 3) / 2) :=
              mul_le_mul_of_nonneg_left hrpow_lb (by positivity)
        _ = (1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) *
              (Real.exp x * ((x + 1) ^ ((σ - 3) / 2) * Real.exp (-(x + 1)))) := by
              rw [hexp_mul]; ring
        _ ≤ (1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) *
              (Real.exp x * ∫ t in Set.Ioi x, t ^ ((σ - 3) / 2) * Real.exp (-t)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (by positivity)
              exact (heval ▸ hmono2).trans hmono1
        _ = (1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) * Real.exp x *
              ∫ t in Set.Ioi x, t ^ ((σ - 3) / 2) * Real.exp (-t) := by ring
  -- Choose `M ≥ N` so the harmonic slice exceeds the threshold at `σ = 2`
  set c₀ : ℝ := (1 / 2 : ℝ) * Real.Gamma (1 / 2) * Real.exp (-1) * B⁻¹
  have hc₀ : 0 < c₀ := by
    have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hnot_sum : ¬ Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) := by
    intro hs
    have hshift : Summable (fun n : ℕ ↦ ((n : ℝ)⁻¹)) := by
      rw [← summable_nat_add_iff 1]
      simpa using hs
    exact Real.not_summable_natCast_inv hshift
  have htail_unb : ∃ M : ℕ, N ≤ M ∧ 4 / c₀ < ∑ n ∈ Finset.Ico N M, ((n + 1 : ℝ)⁻¹) := by
    by_contra hall
    push Not at hall
    have hbdd : ∀ M : ℕ, ∑ n ∈ Finset.range M, ((n + 1 : ℝ)⁻¹) ≤
        (∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹)) + 4 / c₀ := by
      intro M
      rcases le_total M N with hMN | hNM
      · have hle : ∑ n ∈ Finset.range M, ((n + 1 : ℝ)⁻¹) ≤
            ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
            (fun _ _ _ ↦ by positivity)
        have : 0 < 4 / c₀ := by positivity
        linarith
      · rw [← Finset.sum_range_add_sum_Ico _ hNM]
        linarith [hall M hNM]
    have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) :=
      summable_of_sum_range_le (fun n ↦ by positivity) hbdd
    exact hnot_sum hsum
  obtain ⟨M, hNM, hM⟩ := htail_unb
  -- Evaluate the lower bound as `σ → 2⁻` by continuity at `σ = 2`
  set L : ℝ → ℝ := fun σ ↦
    (1 / 2 : ℝ) * Real.Gamma ((3 - σ) / 2) * Real.exp (-1) * B⁻¹ *
      ∑ n ∈ Finset.Ico N M, (n + 1 : ℝ) ^ (σ - 3)
  have hL_cont : ContinuousAt L 2 := by
    have hG_cont : ContinuousAt (fun σ : ℝ ↦ Real.Gamma ((3 - σ) / 2)) 2 := by
      have hd : DifferentiableAt ℝ Real.Gamma ((3 - (2 : ℝ)) / 2) :=
        Real.differentiableAt_Gamma (fun m hm ↦ by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith)
      have harg : ContinuousAt (fun σ : ℝ ↦ (3 - σ) / 2) 2 := by fun_prop
      exact ContinuousAt.comp (g := Real.Gamma) (f := fun σ : ℝ ↦ (3 - σ) / 2)
        hd.continuousAt harg
    have hsum_cont :
        ContinuousAt (fun σ : ℝ ↦ ∑ n ∈ Finset.Ico N M, (n + 1 : ℝ) ^ (σ - 3)) 2 := by
      refine Continuous.continuousAt ?_
      induction (Finset.Ico N M) using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hterm : Continuous (fun σ : ℝ ↦ ((a : ℝ) + 1) ^ (σ - 3)) :=
          continuous_const.rpow (continuous_id.sub continuous_const)
            (fun _ ↦ Or.inl (by positivity))
        have hfun : (fun σ : ℝ ↦ ∑ n ∈ insert a s, (n + 1 : ℝ) ^ (σ - 3)) =
            fun σ : ℝ ↦ ((a : ℝ) + 1) ^ (σ - 3) + ∑ n ∈ s, (n + 1 : ℝ) ^ (σ - 3) := by
          ext σ; exact Finset.sum_insert ha
        rw [hfun]
        exact Continuous.add hterm ih
    exact (((continuousAt_const.mul hG_cont).mul continuousAt_const).mul continuousAt_const).mul
      hsum_cont
  have hL2 : 4 < L 2 := by
    have hval : L 2 = c₀ * ∑ n ∈ Finset.Ico N M, ((n + 1 : ℝ)⁻¹) := by
      simp only [L, c₀]
      have h32 : (3 - (2 : ℝ)) / 2 = 1 / 2 := by norm_num
      rw [h32]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one]
    rw [hval]
    exact (div_lt_iff₀ hc₀).mp hM |> fun h ↦ by linarith
  have hev : ∀ᶠ σ in 𝓝[<] (2 : ℝ), 3 < L σ :=
    (hL_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by linarith))
  have hIoo : ∀ᶠ σ in 𝓝[<] (2 : ℝ), σ ∈ Set.Ioo (1 : ℝ) 2 :=
    Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)
  obtain ⟨σ, hσ_gt, hσ1, hσ2⟩ := (hev.and hIoo).exists
  -- Compare `L σ ≤ ‖∑_{n ∈ Ico N M} term σ n‖ < 2`
  have hlb_sum : L σ ≤ ‖∑ n ∈ Finset.Ico N M, term (σ : ℂ) n‖ := by
    choose r hr_eq hr_le using hterm_real σ hσ1 hσ2
    have hsum_eq : ∑ n ∈ Finset.Ico N M, term (σ : ℂ) n =
        ((∑ n ∈ Finset.Ico N M, r n : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun n _ ↦ hr_eq n
    rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs]
    have hL_le : L σ ≤ ∑ n ∈ Finset.Ico N M, r n := by
      simp only [L, Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦ hr_le n
    exact hL_le.trans (le_abs_self _)
  have hub : ‖∑ n ∈ Finset.Ico N M, term (σ : ℂ) n‖ < 2 :=
    hIco_lt M hNM (σ : ℂ) (by simp; linarith) (by simp; linarith)
  linarith

end Papers.arxiv_2312_03261
