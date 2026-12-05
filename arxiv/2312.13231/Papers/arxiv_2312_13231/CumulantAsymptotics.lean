module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Gluth, Thomas Guhr, Alfred Hucht,
   "Random Matrices and the Free Energy of Ising-Like Models with Disorder", arXiv:2312.13231
   (v1), https://arxiv.org/abs/2312.13231, DOI: https://doi.org/10.21468/SciPostPhys.17.4.122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2312_13231.Cumulants

import PaperLib.NumberTheory.EulerProduct.LogIntegralPV
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Closed-Form First Cumulant and Higher-Order Small-Variance Asymptotics

This module formalizes Sections 4.1–4.2 and Appendices A–B of Nils Gluth, Thomas Guhr, and Alfred
Hucht, *Random Matrices and the Free Energy of Ising-Like Models with Disorder*
(`arXiv:2312.13231v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Closed-form first cumulant via upper incomplete Gamma** (Section 4.1 & Appendix A,
   Eqs. (54)–(56), (96)–(107)):
   - Termwise series expansion of $\mathbf{M}^{(1,0,0)}(0, 1, -x)$ and exact identity
     $\mathrm{Re}\,\mathbf{M}^{(1,0,0)}(0, 1, -x) = -\Gamma(0, x) - \log x - \gamma$ (Eq. (101)).
   - Exact closed-form first cumulants `rescaledCumulant 1 x = Real.upperIncompleteGamma 0 x`
     and `freeEnergyCumulant M 1 σ = (M / 2) * Real.upperIncompleteGamma 0 (1 / (2 * σ ^ 2))`
     (Eq. (56) / Eq. (102)).
   - Small-$x$ logarithmic divergence $\Gamma(0, x) + \log x + \gamma \to 0$ as $x \to 0^+$,
     next-order bound $|\Gamma(0, x) - (-\log x - \gamma + x)| \le x^2 / 4$ (Eqs. (103)–(106)),
     and large-$x$ exponential decay $\Gamma(0, x) < e^{-x}$ for $x \ge 1$ (Eq. (107) / Eq. (68)).
2. **Higher-order cumulants and small-$x$ polygamma limits** (Section 4.2 & Appendix B,
   Eqs. (58)–(61), (79), (108)–(109)):
   - Identification $\partial_t^j \log \Gamma(t + 1)|_{t = 0} = \psi^{(j - 1)}(1)$ for $j \ge 1$
     (Eq. (58)).
   - Logarithmic Leibniz recursion for `rescaledCumulant j x` ($j \ge 2$, Eq. (61)) and explicit
     closed-form expressions for $j = 2, 3, 4$ (including Eq. (79)).
   - Vanishing $\mathbf{M}^{(j,0,0)}(0, 1, -x) \to 0$ as $x \to 0$ for all $j \ge 1$ (Eq. (109)),
     yielding $\tilde{\kappa}_j(x) \to \psi^{(j - 1)}(1)$ as $x \to 0^+$ for all $j \ge 2$ (in
     particular $\tilde{\kappa}_2(x) \to \pi^2 / 6$).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ContDiff Interval Nat Real Topology

namespace Papers.arxiv_2312_13231

private lemma differentiable_eval_ascPochhammer (n : ℕ) :
    Differentiable ℂ (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) := by
  induction n with
  | zero => simp [differentiable_const]
  | succ n ih =>
    rw [show (fun u : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval u) =
      fun u : ℂ ↦ (ascPochhammer ℂ n).eval u * (u + n) from funext (ascPochhammer_succ_eval n)]
    exact ih.mul (differentiable_id.add_const _)

/-! ### 2. Closed-Form First Cumulant via Upper Incomplete Gamma (Section 4.1 & Appendix A) -/

private lemma deriv_eval_ascPochhammer_zero (n : ℕ) :
    deriv (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) 0 =
      if n = 0 then 0 else ((n - 1).factorial : ℂ) := by
  cases n with
  | zero =>
    have h0 : (fun u : ℂ ↦ (ascPochhammer ℂ 0).eval u) = fun _ ↦ 1 := by ext u; simp
    rw [h0]; simp
  | succ m =>
    have hfun : (fun u : ℂ ↦ (ascPochhammer ℂ (m + 1)).eval u) =
        fun u : ℂ ↦ u * (ascPochhammer ℂ m).eval (u + 1) := by
      ext u
      have h1 : (Polynomial.X + 1 : ℂ[X]) = (Polynomial.X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by
        simp
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
        ascPochhammer_eval_comp]; simp
    have hdiff_m : Differentiable ℂ (fun u : ℂ ↦ (ascPochhammer ℂ m).eval (u + 1)) :=
      (differentiable_eval_ascPochhammer m).comp (differentiable_id.add_const 1)
    have hd : HasDerivAt (fun u : ℂ ↦ u * (ascPochhammer ℂ m).eval (u + 1))
        (1 * (ascPochhammer ℂ m).eval (0 + 1) +
          0 * deriv (fun u : ℂ ↦ (ascPochhammer ℂ m).eval (u + 1)) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hdiff_m.differentiableAt.hasDerivAt
    rw [hfun, hd.deriv]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      one_mul, zero_add, zero_mul, add_zero]
    clear * -
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

/-- First parameter derivative of `olverM a 1 z` at `a = 0` (Eqs. (97)–(100)):
`𝐌^{(1,0,0)}(0, 1, z) = ∑' n, z^{n+1} / ((n + 1) (n + 1)!)`. -/
theorem hasSum_olverMParamDeriv_one_zero (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)))
      (olverMParamDeriv 1 0 1 z) := by
  have hs := hasSum_olverMParamDeriv_one 1 0 z
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, iteratedDeriv_one, deriv_eval_ascPochhammer_zero,
    ↓reduceIte, zero_div, zero_mul, sub_zero] at hs
  refine hs.congr_fun fun n ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, sq]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn1, hnf]

/-- Closed-form series for `𝐌^{(1,0,0)}(0, 1, -x)` (Eq. (100)). -/
theorem olverMParamDeriv_one_zero_neg_eq_tsum (x : ℝ) :
    olverMParamDeriv 1 0 1 (-(x : ℂ)) =
      ∑' n : ℕ, ((-(x : ℂ)) ^ (n + 1)) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) :=
  (hasSum_olverMParamDeriv_one_zero (-(x : ℂ))).tsum_eq.symm

private lemma upperIncompleteGamma_zero_eq_integral_div {x : ℝ} (hx : 0 < x) :
    Real.upperIncompleteGamma 0 x = ∫ s in Set.Ioi x, Real.exp (-s) / s := by
  rw [Real.upperIncompleteGamma_eq_integral hx.le]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : x < s) ↦ ?_
  have hs0 : s ≠ 0 := (hx.trans hs).ne'
  rw [zero_sub, Real.rpow_neg_one, div_eq_inv_mul, mul_comm]

/-- Exact exponential-integral / upper incomplete Gamma identity for `𝐌^{(1,0,0)}(0, 1, -x)`
for `0 < x` (Eq. (101)):
`Re 𝐌^{(1,0,0)}(0, 1, -x) = -Γ(0, x) - log x - γ`. -/
theorem re_olverMParamDeriv_one_zero_neg {x : ℝ} (hx : 0 < x) :
    (olverMParamDeriv 1 0 1 (-(x : ℂ))).re =
      -Real.upperIncompleteGamma 0 x - Real.log x - Real.eulerMascheroniConstant := by
  have hs_re := Complex.hasSum_re (hasSum_olverMParamDeriv_one_zero (-(x : ℂ)))
  have hterm : ∀ n : ℕ,
      ((-(x : ℂ)) ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))).re =
        (-x) ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1)) := by
    intro n
    rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    simp only [Nat.cast_add, Nat.cast_one]; ring
  have htsum_re : (olverMParamDeriv 1 0 1 (-(x : ℂ))).re =
      ∑' n : ℕ, (-x) ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1)) :=
    (hs_re.congr_fun fun n ↦ (hterm n).symm).tsum_eq.symm
  have hu_mem : Real.exp (-x) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
  have hpv1 := Real.logIntegralPV_exp_neg hx
  have hpv2 := Real.logIntegralPV_eq_eulerMascheroniConstant_add_log_add_tsum hu_mem
  rw [Real.log_exp, abs_of_neg (neg_lt_zero.mpr hx), neg_neg] at hpv2
  have hupper := upperIncompleteGamma_zero_eq_integral_div hx
  rw [htsum_re]
  linarith

private lemma contDiffAt_log_Gamma_add_one {t : ℝ} (ht : -1 < t) :
    ContDiffAt ℝ ∞ (fun s : ℝ ↦ Real.log (Real.Gamma (s + 1))) t := by
  have ht1 : 0 < t + 1 := by linarith
  have hdiff : DifferentiableOn ℂ Complex.Gamma (Metric.ball ((t + 1 : ℝ) : ℂ) ((t + 1) / 2)) := by
    intro w hw
    refine (Complex.differentiableAt_Gamma w fun m hm ↦ ?_).differentiableWithinAt
    have hdist : ‖w - ((t + 1 : ℝ) : ℂ)‖ < (t + 1) / 2 := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hre : |w.re - (t + 1)| < (t + 1) / 2 := by
      simpa [Complex.sub_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm (w - ((t + 1 : ℝ) : ℂ))).trans_lt hdist
    have hpos : 0 < w.re := by linarith [(abs_lt.mp hre).1]
    have hneg : (-(m : ℂ)).re ≤ 0 := by simp
    rw [hm] at hpos; linarith
  have han : AnalyticAt ℂ Complex.Gamma ((t + 1 : ℝ) : ℂ) :=
    hdiff.analyticOnNhd Metric.isOpen_ball _ (Metric.mem_ball_self (by positivity))
  have hc_c : ContDiffAt ℂ ∞ Complex.Gamma ((t : ℂ) + 1) := by
    simpa [Complex.ofReal_add, Complex.ofReal_one] using han.contDiffAt
  have hc_shift : ContDiffAt ℂ ∞ (fun w : ℂ ↦ Complex.Gamma (w + 1)) (t : ℂ) :=
    hc_c.comp (t : ℂ) (contDiffAt_id.add contDiffAt_const)
  have hg : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Real.Gamma (s + 1)) t := by
    have heq : (fun s : ℝ ↦ Real.Gamma (s + 1)) =
        fun s : ℝ ↦ (Complex.Gamma ((s : ℂ) + 1)).re := by
      ext s
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [heq]; exact hc_shift.real_of_complex
  exact hg.log (Real.Gamma_pos_of_pos ht1).ne'

private lemma analyticOnNhd_olverM_neg_one (x : ℝ) :
    AnalyticOnNhd ℂ (fun ξ : ℂ ↦ olverM (-ξ) 1 (-(x : ℂ))) Set.univ := by
  have h0 : AnalyticOnNhd ℂ (fun u : ℂ ↦ olverM u 1 (-(x : ℂ))) Set.univ := by
    simpa [funext (olverMParamDeriv_zero_order · 1 (-(x : ℂ)))] using
      analyticOnNhd_olverMParamDeriv_one_left 0 (-(x : ℂ))
  exact fun ξ _ ↦ (h0 (-ξ) (Set.mem_univ _)).comp analyticAt_id.neg

/-- Smoothness of `realModeCGF x` on `(-1, ∞)` for `0 < x`. -/
theorem contDiffOn_realModeCGF_Ioi {x : ℝ} (hx : 0 < x) :
    ContDiffOn ℝ ∞ (realModeCGF x) (Set.Ioi (-1 : ℝ)) := by
  intro t (ht : -1 < t)
  have hlin : ContDiffAt ℝ ∞ (fun s : ℝ ↦ -s * Real.log x) t := by fun_prop
  have holv_re : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (olverM (-(s : ℂ)) 1 (-(x : ℂ))).re) t :=
    (analyticOnNhd_olverM_neg_one x (t : ℂ) (Set.mem_univ _)).contDiffAt.real_of_complex
  have holv_log : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Real.log (olverM (-(s : ℂ)) 1 (-(x : ℂ))).re) t :=
    holv_re.log (olverM_neg_one_neg_re_pos ht hx.le).ne'
  exact ((hlin.add (contDiffAt_log_Gamma_add_one ht)).add holv_log).contDiffWithinAt

/-- Closed-form first rescaled cumulant (Eq. (56) / Eq. (102)):
for `0 < x`, `κ̃_1(x) = Γ(0, x)`. -/
theorem rescaledCumulant_one {x : ℝ} (hx : 0 < x) :
    rescaledCumulant 1 x = Real.upperIncompleteGamma 0 x := by
  rw [rescaledCumulant_def, iteratedDeriv_one, funext (realModeCGF_def x)]
  have hd1 : HasDerivAt (fun t : ℝ ↦ -t * Real.log x) (-Real.log x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (Real.log x))
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1)))
      (-Real.eulerMascheroniConstant) 0 := by
    have hg : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma ((0 : ℝ) + 1)) ((0 : ℝ) + 1) := by
      simpa using Real.hasDerivAt_log_Gamma (x := 1) fun m h0 ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa [Function.comp_def, Real.digamma_one] using
      hg.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const 1)
  have holv_c : HasDerivAt (fun ξ : ℂ ↦ olverM (-ξ) 1 (-(x : ℂ)))
      (-olverMParamDeriv 1 0 1 (-(x : ℂ))) 0 := by
    have hdiff := (analyticOnNhd_olverM_neg_one x 0 (Set.mem_univ 0)).differentiableAt.hasDerivAt
    have h1 := iteratedDeriv_olverM_neg_one_zero 1 (-(x : ℂ))
    rw [iteratedDeriv_one, pow_one, neg_one_mul] at h1; rwa [h1] at hdiff
  have holv_re : HasDerivAt (fun t : ℝ ↦ (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re)
      (-(olverMParamDeriv 1 0 1 (-(x : ℂ))).re) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ olverM (-(t : ℂ)) 1 (-(x : ℂ)))
        (-olverMParamDeriv 1 0 1 (-(x : ℂ))) 0 := holv_c.comp_ofReal
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hd3 : HasDerivAt (fun t : ℝ ↦ Real.log (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re)
      (-(olverMParamDeriv 1 0 1 (-(x : ℂ))).re) 0 := by
    simpa using holv_re.log (by simp : (olverM (-(0 : ℂ)) 1 (-(x : ℂ))).re ≠ 0)
  have hsum_d := (hd1.add hd2).add hd3
  change deriv ((fun t : ℝ ↦ -t * Real.log x) + _ + _) 0 = _
  rw [hsum_d.deriv, re_olverMParamDeriv_one_zero_neg hx]; ring

/-- Closed-form first cumulant of the `M`-dimensional free energy (Eq. (56) / Eq. (102)):
for `σ ≠ 0`, `κ_1(M, σ) = (M / 2) Γ(0, 1 / (2 σ²))`. -/
theorem freeEnergyCumulant_one (M : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    freeEnergyCumulant M 1 σ = ((M : ℝ) / 2) * Real.upperIncompleteGamma 0 (1 / (2 * σ ^ 2)) := by
  rw [freeEnergyCumulant_def, rescaledCumulant_one (by positivity)]

/-- Small-`x` logarithmic asymptotics of `Γ(0, x)` (Eq. (103)):
`Γ(0, x) + log x + γ → 0` as `x → 0⁺`. -/
theorem tendsto_upperIncompleteGamma_zero_add_log_add_eulerMascheroni :
    Tendsto (fun x : ℝ ↦ Real.upperIncompleteGamma 0 x + Real.log x + Real.eulerMascheroniConstant)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ x * Real.exp x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ x * Real.exp x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.norm_eq_abs]
  have hu_mem : Real.exp (-x) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
  have hbound := Real.abs_logIntegralPV_sub_eulerMascheroniConstant_sub_log_le hu_mem
  simp only [Real.log_exp, abs_of_neg (neg_lt_zero.mpr hx), neg_neg, Real.logIntegralPV_exp_neg hx,
    ← upperIncompleteGamma_zero_eq_integral_div hx] at hbound
  have habs_eq : |-Real.upperIncompleteGamma 0 x - (Real.eulerMascheroniConstant + Real.log x)| =
      |Real.upperIncompleteGamma 0 x + Real.log x + Real.eulerMascheroniConstant| := by
    rw [← abs_neg]; congr 1; ring
  rwa [habs_eq] at hbound

/-- Large-`x` exponential decay bound for `Γ(0, x)` (Eq. (107) / Eq. (68)):
for `1 ≤ x`, `Γ(0, x) < exp (-x)`. -/
theorem upperIncompleteGamma_zero_lt_exp_neg {x : ℝ} (hx : 1 ≤ x) :
    Real.upperIncompleteGamma 0 x < Real.exp (-x) := by
  have hx0 : 0 < x := by linarith
  rw [← Real.upperIncompleteGamma_one_left hx0.le,
    Real.upperIncompleteGamma_eq_integral hx0.le, Real.upperIncompleteGamma_eq_integral hx0.le,
    ← sub_pos, ← integral_sub (Real.integrableOn_rpow_mul_exp_neg_Ioi hx0)
      (Real.integrableOn_rpow_mul_exp_neg_Ioi hx0)]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    ((Real.integrableOn_rpow_mul_exp_neg_Ioi hx0).sub
      (Real.integrableOn_rpow_mul_exp_neg_Ioi hx0))).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (hx.trans ht.le) (by norm_num)) (Real.exp_pos _).le)
  · have hsub : Ioi x ⊆ Function.support (fun t : ℝ ↦
        t ^ ((1 : ℝ) - 1) * Real.exp (-t) - t ^ ((0 : ℝ) - 1) * Real.exp (-t)) ∩ Ioi x := by
      intro t (ht : x < t); refine ⟨?_, ht⟩
      simp only [Function.mem_support, ne_eq, sub_eq_zero]
      exact (mul_lt_mul_of_pos_right
        (Real.rpow_lt_rpow_of_exponent_lt (hx.trans_lt ht) (by norm_num)) (Real.exp_pos _)).ne'
    calc (0 : ENNReal) < volume (Ioi x) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
      _ ≤ volume (Function.support _ ∩ Ioi x) := measure_mono hsub

/-- Large-`σ⁻¹` exponential suppression of the first free-energy cumulant (Eq. (68)):
for `2 * σ ^ 2 ≤ 1` and `σ ≠ 0`, `κ_1(M, σ) ≤ (M / 2) exp (-1 / (2 σ²))`. -/
theorem freeEnergyCumulant_one_le_exp_neg (M : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (hσ_le : 2 * σ ^ 2 ≤ 1) :
    freeEnergyCumulant M 1 σ ≤ ((M : ℝ) / 2) * Real.exp (-(1 / (2 * σ ^ 2))) := by
  have hx : 1 ≤ 1 / (2 * σ ^ 2) := one_le_one_div (by positivity) hσ_le
  rw [freeEnergyCumulant_one M hσ]; gcongr; exact (upperIncompleteGamma_zero_lt_exp_neg hx).le

/-- Next-order remainder bound for `Γ(0, x)` (Eq. (106)):
`|Γ(0, x) - (-log x - γ + x)| ≤ x ^ 2 / 4` for all `0 < x`. -/
theorem abs_upperIncompleteGamma_zero_sub_linear_le {x : ℝ} (hx : 0 < x) :
    |Real.upperIncompleteGamma 0 x - (-Real.log x - Real.eulerMascheroniConstant + x)| ≤
      x ^ 2 / 4 := by
  by_cases hx4 : x ≤ 4
  · have hu_mem : Real.exp (-x) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
    have hpv1 := Real.logIntegralPV_exp_neg hx
    have hpv2 := Real.logIntegralPV_eq_eulerMascheroniConstant_add_log_add_tsum hu_mem
    rw [Real.log_exp, abs_of_neg (neg_lt_zero.mpr hx), neg_neg] at hpv2
    have hupper := upperIncompleteGamma_zero_eq_integral_div hx
    have hsum := Real.summable_pow_div_factorial_mul (-x)
    rw [hsum.tsum_eq_zero_add] at hpv2
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_zero, Nat.cast_one, one_mul,
      div_one, Nat.add_assoc, Nat.cast_add] at hpv2
    have hdiff : Real.upperIncompleteGamma 0 x - (-Real.log x - Real.eulerMascheroniConstant + x) =
        -∑' n : ℕ, (-x) ^ (n + 2) / (((n + 2).factorial : ℝ) * (n + 2)) := by
      ring_nf at hupper hpv1 hpv2 ⊢; linarith
    rw [hdiff, abs_neg]
    let b : ℕ → ℝ := fun k ↦ x ^ (k + 2) / (((k + 2).factorial : ℝ) * (k + 2))
    have hb_anti : Antitone b := antitone_nat_of_succ_le fun k ↦ by
      dsimp [b]; rw [pow_succ _ (k + 2), Nat.factorial_succ (k + 2)]; push_cast
      have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hquad : x * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2 + 1) * ((k : ℝ) + 2 + 1) := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc x ^ (k + 2) * x * (((k + 2).factorial : ℝ) * ((k : ℝ) + 2))
          = (x ^ (k + 2) * ((k + 2).factorial : ℝ)) * (x * ((k : ℝ) + 2)) := by ring
        _ ≤ (x ^ (k + 2) * ((k + 2).factorial : ℝ)) * (((k : ℝ) + 2 + 1) * ((k : ℝ) + 2 + 1)) := by
            gcongr
        _ = x ^ (k + 2) * (((k : ℝ) + 2 + 1) * ((k + 2).factorial : ℝ) * ((k : ℝ) + 1 + 2)) := by
            ring
    have hterm_b : ∀ k : ℕ,
        (-x) ^ (k + 2) / (((k + 2).factorial : ℝ) * (k + 2)) = (-1 : ℝ) ^ k * b k := fun k ↦ by
      dsimp [b]
      rw [neg_eq_neg_one_mul x, mul_pow, pow_add (-1 : ℝ) k 2, show (-1 : ℝ) ^ 2 = 1 by norm_num]
      ring
    have hsum2 : Summable fun k : ℕ ↦ (-x) ^ (k + 2) / (((k + 2).factorial : ℝ) * (k + 2)) :=
      ((summable_nat_add_iff 1).mpr hsum).congr fun k ↦ by push_cast; ring_nf
    rw [tsum_congr hterm_b]
    have htend := (hsum2.congr hterm_b).hasSum.tendsto_sum_nat
    have halt : ∀ N : ℕ,
        0 ≤ ∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * b k ∧
          ∑ k ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ k * b k ≤ b 0 := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        have h1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        have h3 : (-1 : ℝ) ^ (2 * N + 2) = 1 := by
          rw [show 2 * N + 2 = 2 * (N + 1) by omega, pow_mul]; norm_num
        have hs1 := hb_anti (by omega : 2 * N ≤ 2 * N + 1)
        have hs2 := hb_anti (by omega : 2 * N + 1 ≤ 2 * N + 2)
        have hev' : ∑ k ∈ Finset.range (2 * (N + 1)), (-1 : ℝ) ^ k * b k =
            (∑ k ∈ Finset.range (2 * N), (-1 : ℝ) ^ k * b k) + b (2 * N) - b (2 * N + 1) := by
          rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, h1, h2]; ring
        have hodd' : ∑ k ∈ Finset.range (2 * (N + 1) + 1), (-1 : ℝ) ^ k * b k =
            (∑ k ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ k * b k) -
              b (2 * N + 1) + b (2 * N + 2) := by
          rw [show 2 * (N + 1) + 1 = (2 * N + 2) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, h2, h3]; ring
        exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
    have hsub := htend.comp
      ((Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun n hn ↦ by omega⟩) :
        Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop)
    have hsub_odd := htend.comp
      ((Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun n hn ↦ by omega⟩) :
        Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop)
    rw [abs_of_nonneg (ge_of_tendsto' hsub fun N ↦ (halt N).1)]
    refine (le_of_tendsto' hsub_odd fun N ↦ (halt N).2).trans_eq ?_
    dsimp [b]; norm_num
  · push Not at hx4
    have hgam_pos := Real.upperIncompleteGamma_pos_of_pos_right (s := 0) hx
    have hgam_lt1 : Real.upperIncompleteGamma 0 x < 1 :=
      (upperIncompleteGamma_zero_lt_exp_neg (by linarith)).trans
        (Real.exp_lt_one_iff.mpr (by linarith))
    have hlog_pos := Real.log_pos (by linarith : (1 : ℝ) < x)
    have hγ_pos : 0 < Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    have hγ_lt1 : Real.eulerMascheroniConstant < 1 := by
      linarith [Real.eulerMascheroniConstant_lt_two_thirds]
    have hlog_le := Real.log_le_self hx.le
    have hquad : 4 * x ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
    rw [abs_le]; constructor <;> linarith

/-! ### 3. Higher-Order Cumulants and Small-`x` Polygamma Limits (Section 4.2 & Appendix B) -/

/-- `j`-th derivative of `t ↦ log Γ(t + 1)` at `t = 0` equals `Real.polygamma (j - 1) 1` for
all `1 ≤ j` (Eq. (58)). -/
theorem iteratedDeriv_log_Gamma_add_one_zero {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) 0 = Real.polygamma (j - 1) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hev : deriv (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Real.digamma (t + 1) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t (ht : -1 < t)
    have hg := Real.hasDerivAt_log_Gamma (x := t + 1) fun k h0 ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa [Function.comp_def] using (hg.comp t ((hasDerivAt_id t).add_const 1)).deriv
  have hshift : ∀ k : ℕ, ∀ t : ℝ, -1 < t →
      iteratedDeriv k (fun s : ℝ ↦ Real.digamma (s + 1)) t = Real.polygamma k (t + 1) := by
    intro k; induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t (ht : -1 < t)
      have hev_k : iteratedDeriv k (fun s : ℝ ↦ Real.digamma (s + 1)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ Real.polygamma k (s + 1) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using ih s hs
      have hdiff : DifferentiableAt ℝ (Real.polygamma k) (t + 1) :=
        Real.differentiableAt_polygamma k fun n h0 ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcomp_d : deriv (fun s : ℝ ↦ Real.polygamma k (s + 1)) t =
          deriv (Real.polygamma k) (t + 1) * 1 := by
        simpa [Function.comp_def] using
          (hdiff.hasDerivAt.comp t ((hasDerivAt_id t).add_const 1)).deriv
      rw [iteratedDeriv_succ, hev_k.deriv_eq, hcomp_d, mul_one, ← Real.polygamma_succ]
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, hshift m 0 (by norm_num), zero_add,
    Nat.add_sub_cancel]

/-- Logarithmic contribution of `olverM (-t) 1 (-x)` to the `j`-th rescaled cumulant:
`c_j(x) = ∂_t^j log Re 𝐌(-t, 1, -x)|_{t = 0}` (Eq. (60)). -/
def logOlverCumulant (j : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv j (fun t : ℝ ↦ Real.log (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re) 0

/-- Unfolding identity for `logOlverCumulant`. -/
theorem logOlverCumulant_def (j : ℕ) (x : ℝ) :
    logOlverCumulant j x =
      iteratedDeriv j (fun t : ℝ ↦ Real.log (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re) 0 :=
  rfl

/-- Decomposition of higher-order rescaled cumulants (`2 ≤ j`, Eq. (61)):
`κ̃_j(x) = ψ^{(j - 1)}(1) + ∂_t^j log Re 𝐌(-t, 1, -x)|_{t = 0}`. -/
theorem rescaledCumulant_eq_polygamma_add_logOlver {j : ℕ} (hj : 2 ≤ j) (x : ℝ) :
    rescaledCumulant j x = Real.polygamma (j - 1) 1 + logOlverCumulant j x := by
  have hlin_c : ContDiffAt ℝ ∞ (fun t : ℝ ↦ -t * Real.log x) 0 := by fun_prop
  have holv_c : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re) 0 :=
    ((analyticOnNhd_olverM_neg_one x 0 (Set.mem_univ 0)).contDiffAt.real_of_complex).log (by simp)
  have hlin_zero : iteratedDeriv j (fun t : ℝ ↦ -t * Real.log x) 0 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd2 : deriv (deriv (fun t : ℝ ↦ -t * Real.log x)) = 0 := by
      ext t
      rw [show deriv (fun s : ℝ ↦ -s * Real.log x) = fun _ ↦ -Real.log x by ext s; simp]; simp
    rw [hd2]; simp
  have hgam_c : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) 0 :=
    contDiffAt_log_Gamma_add_one (by norm_num)
  rw [rescaledCumulant_def, funext (realModeCGF_def x),
    iteratedDeriv_fun_add ((hlin_c.add hgam_c).of_le (by simp)) (holv_c.of_le (by simp)),
    iteratedDeriv_fun_add (hlin_c.of_le (by simp)) (hgam_c.of_le (by simp)),
    hlin_zero, zero_add, iteratedDeriv_log_Gamma_add_one_zero (by omega : 1 ≤ j),
    logOlverCumulant]

private lemma iteratedDeriv_re_olverM_neg_zero (l : ℕ) (x : ℝ) :
    iteratedDeriv l (fun t : ℝ ↦ (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re) 0 =
      (-1 : ℝ) ^ l * (olverMParamDeriv l 0 1 (-(x : ℂ))).re := by
  have han := analyticOnNhd_olverM_neg_one x
  have hiter_re : ∀ k : ℕ, ∀ t : ℝ,
      iteratedDeriv k (fun s : ℝ ↦ (olverM (-(s : ℂ)) 1 (-(x : ℂ))).re) t =
        (iteratedDeriv k (fun ξ : ℂ ↦ olverM (-ξ) 1 (-(x : ℂ))) (t : ℂ)).re := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
      have hdiff_c : DifferentiableAt ℂ
          (iteratedDeriv k (fun ξ : ℂ ↦ olverM (-ξ) 1 (-(x : ℂ)))) (t : ℂ) := by
        rw [iteratedDeriv_eq_iterate (𝕜 := ℂ)]
        exact (han.iterated_deriv k (t : ℂ) (Set.mem_univ _)).differentiableAt
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdiff_c.hasDerivAt.comp_ofReal
      simpa [Function.comp_def] using h1.deriv
  rw [hiter_re l 0, Complex.ofReal_zero, iteratedDeriv_olverM_neg_one_zero l (-(x : ℂ))]
  have hpow : ((-1 : ℂ) ^ l) = (((-1 : ℝ) ^ l : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.re_ofReal_mul]

/-- Logarithmic Leibniz recursion for `logOlverCumulant` (Eqs. (60)–(61)): for `0 ≤ x` and
`n : ℕ`, `(-1)^{n + 1} Re 𝐌^{(n + 1, 0, 0)}(0, 1, -x)` equals
`∑_{k = 0}^n (n choose k) (-1)^{n - k} Re 𝐌^{(n - k, 0, 0)}(0, 1, -x) logOlverCumulant (k + 1) x`.
-/
theorem neg_one_pow_mul_re_olverMParamDeriv_succ_eq_sum {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * (olverMParamDeriv (n + 1) 0 1 (-(x : ℂ))).re =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((-1 : ℝ) ^ (n - k) * (olverMParamDeriv (n - k) 0 1 (-(x : ℂ))).re) *
          logOlverCumulant (k + 1) x := by
  let g : ℝ → ℝ := fun t ↦ (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re
  let L : ℝ → ℝ := fun t ↦ Real.log (g t)
  have hg_smooth : ContDiff ℝ ∞ g :=
    ContDiff.real_of_complex (analyticOnNhd_olverM_neg_one x).contDiff
  have hL_smooth : ContDiffAt ℝ ∞ L 0 := hg_smooth.contDiffAt.log (by simp [g])
  have hd : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ g t * deriv L t := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t (ht : -1 < t)
    have hg_pos : g t ≠ 0 := (olverM_neg_one_neg_re_pos ht hx).ne'
    have hlog_d : HasDerivAt L (deriv g t / g t) t :=
      (hg_smooth.differentiable (by simp) t).hasDerivAt.log hg_pos
    rw [hlog_d.deriv, mul_div_cancel₀ _ hg_pos]
  have h1 : iteratedDeriv (n + 1) g 0 = iteratedDeriv n (fun t ↦ g t * deriv L t) 0 := by
    rw [iteratedDeriv_succ']; exact hd.iteratedDeriv_eq n
  rw [← iteratedDeriv_re_olverM_neg_zero (n + 1) x]
  change iteratedDeriv (n + 1) g 0 = _
  rw [h1, iteratedDeriv_fun_mul (hg_smooth.contDiffAt.of_le (by simp))
    (hL_smooth.derivWithin (by simp))]
  symm
  refine Finset.sum_nbij (fun k ↦ n - k)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      dsimp only at h; have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by
      dsimp only; have := Finset.mem_range.mp hj; omega⟩)
    (fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n - (n - k) = k := by omega
  rw [← Nat.choose_symm hkn, hsub, ← iteratedDeriv_re_olverM_neg_zero (n - k) x,
    ← iteratedDeriv_succ', logOlverCumulant_def]

private lemma logOlverCumulant_one {x : ℝ} (hx : 0 ≤ x) :
    logOlverCumulant 1 x = -(olverMParamDeriv 1 0 1 (-(x : ℂ))).re := by
  have h0 := neg_one_pow_mul_re_olverMParamDeriv_succ_eq_sum hx 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.cast_one,
    tsub_zero, pow_zero, olverMParamDeriv_zero_order, olverM_zero_left, Complex.Gamma_one,
    inv_one, Complex.one_re, one_mul, zero_add, pow_one] at h0; linarith

private lemma logOlverCumulant_two {x : ℝ} (hx : 0 ≤ x) :
    logOlverCumulant 2 x =
      (olverMParamDeriv 2 0 1 (-(x : ℂ))).re - ((olverMParamDeriv 1 0 1 (-(x : ℂ))).re) ^ 2 := by
  have h1 := neg_one_pow_mul_re_olverMParamDeriv_succ_eq_sum hx 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.cast_one,
    tsub_zero, Nat.choose_self, tsub_self, pow_zero, pow_one, olverMParamDeriv_zero_order,
    olverM_zero_left, Complex.Gamma_one, inv_one, Complex.one_re, one_mul, zero_add,
    logOlverCumulant_one hx] at h1
  rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at h1; linarith

private lemma logOlverCumulant_three {x : ℝ} (hx : 0 ≤ x) :
    logOlverCumulant 3 x = -(olverMParamDeriv 3 0 1 (-(x : ℂ))).re +
      3 * (olverMParamDeriv 2 0 1 (-(x : ℂ))).re * (olverMParamDeriv 1 0 1 (-(x : ℂ))).re -
      2 * ((olverMParamDeriv 1 0 1 (-(x : ℂ))).re) ^ 3 := by
  have h2 := neg_one_pow_mul_re_olverMParamDeriv_succ_eq_sum hx 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.cast_one,
    tsub_zero, Nat.choose_one_right, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, Nat.choose_self,
    tsub_self, pow_zero, pow_one, olverMParamDeriv_zero_order, olverM_zero_left,
    Complex.Gamma_one, inv_one, Complex.one_re, one_mul, zero_add,
    logOlverCumulant_one hx, logOlverCumulant_two hx] at h2
  rw [show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num] at h2; linarith

/-- Explicit closed form of the rescaled second cumulant `κ̃_2(x)` (Eq. (79)):
`κ̃_2(x) = ψ^{(1)}(1) - (Re 𝐌^{(1,0,0)}(0, 1, -x))^2 + Re 𝐌^{(2,0,0)}(0, 1, -x)`. -/
theorem rescaledCumulant_two {x : ℝ} (hx : 0 < x) :
    rescaledCumulant 2 x = Real.polygamma 1 1 -
      ((olverMParamDeriv 1 0 1 (-(x : ℂ))).re) ^ 2 + (olverMParamDeriv 2 0 1 (-(x : ℂ))).re := by
  rw [rescaledCumulant_eq_polygamma_add_logOlver (by decide) x, logOlverCumulant_two hx.le]
  norm_num; ring

/-- Explicit closed form of the rescaled third cumulant `κ̃_3(x)` (Eqs. (60)–(61)). -/
theorem rescaledCumulant_three {x : ℝ} (hx : 0 < x) :
    rescaledCumulant 3 x = Real.polygamma 2 1 - (olverMParamDeriv 3 0 1 (-(x : ℂ))).re +
      3 * (olverMParamDeriv 2 0 1 (-(x : ℂ))).re * (olverMParamDeriv 1 0 1 (-(x : ℂ))).re -
      2 * ((olverMParamDeriv 1 0 1 (-(x : ℂ))).re) ^ 3 := by
  rw [rescaledCumulant_eq_polygamma_add_logOlver (by decide) x, logOlverCumulant_three hx.le]
  norm_num; ring

/-- Explicit closed form of the rescaled fourth cumulant `κ̃_4(x)` (Eqs. (60)–(61)). -/
theorem rescaledCumulant_four {x : ℝ} (hx : 0 < x) :
    rescaledCumulant 4 x = Real.polygamma 3 1 + (olverMParamDeriv 4 0 1 (-(x : ℂ))).re -
      4 * (olverMParamDeriv 3 0 1 (-(x : ℂ))).re * (olverMParamDeriv 1 0 1 (-(x : ℂ))).re -
      3 * ((olverMParamDeriv 2 0 1 (-(x : ℂ))).re) ^ 2 +
      12 * (olverMParamDeriv 2 0 1 (-(x : ℂ))).re * ((olverMParamDeriv 1 0 1 (-(x : ℂ))).re) ^ 2 -
      6 * ((olverMParamDeriv 1 0 1 (-(x : ℂ))).re) ^ 4 := by
  have h3 := neg_one_pow_mul_re_olverMParamDeriv_succ_eq_sum hx.le 3
  have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.cast_one,
    tsub_zero, Nat.choose_one_right, Nat.cast_ofNat, show 3 - 1 = 2 from rfl,
    show 3 - 2 = 1 from rfl, hc32, Nat.choose_self, tsub_self, pow_zero, pow_one,
    olverMParamDeriv_zero_order, olverM_zero_left, Complex.Gamma_one, inv_one, Complex.one_re,
    one_mul, zero_add, logOlverCumulant_one hx.le, logOlverCumulant_two hx.le,
    logOlverCumulant_three hx.le] at h3
  rw [show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, one_mul] at h3
  rw [rescaledCumulant_eq_polygamma_add_logOlver (by decide) x]; norm_num; linarith

/-- Small-`x` vanishing of positive-order parameter derivatives of `olverM` (Appendix B, Eq. (109)):
for every `1 ≤ j`, `𝐌^{(j,0,0)}(0, 1, -x) → 0` as `x → 0`. -/
theorem tendsto_olverMParamDeriv_zero_neg {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun x : ℝ ↦ olverMParamDeriv j 0 1 (-(x : ℂ))) (𝓝 0) (𝓝 0) := by
  have hcomp : Continuous (fun x : ℝ ↦ olverMParamDeriv j 0 1 (-(x : ℂ))) :=
    (continuous_iff_continuousAt.mpr fun z ↦
      (analyticOnNhd_olverMParamDeriv_one j 0 z (Set.mem_univ z)).continuousAt).comp
      (continuous_neg.comp Complex.continuous_ofReal)
  have h0 : olverMParamDeriv j 0 1 0 = 0 := olverMParamDeriv_zero_right hj 0 1
  simpa [h0] using (hcomp.continuousAt (x := 0)).tendsto

private theorem tendsto_logOlverCumulant_nhdsGT_zero {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun x : ℝ ↦ logOlverCumulant j x) (𝓝[>] 0) (𝓝 0) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hev : (fun x : ℝ ↦ logOlverCumulant (n + 1) x) =ᶠ[𝓝[>] 0]
        fun x : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (olverMParamDeriv (n + 1) 0 1 (-(x : ℂ))).re -
          ∑ k ∈ Finset.range n,
            (n.choose k : ℝ) *
              ((-1 : ℝ) ^ (n - k) * (olverMParamDeriv (n - k) 0 1 (-(x : ℂ))).re) *
              logOlverCumulant (k + 1) x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hrec := neg_one_pow_mul_re_olverMParamDeriv_succ_eq_sum hx.le n
      rw [Finset.sum_range_succ] at hrec
      simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, olverMParamDeriv_zero_order,
        olverM_zero_left, Complex.Gamma_one, inv_one, Complex.one_re, one_mul] at hrec
      linarith
    have hcoeff : ∀ m : ℕ, 1 ≤ m → Tendsto (fun x : ℝ ↦
        (-1 : ℝ) ^ m * (olverMParamDeriv m 0 1 (-(x : ℂ))).re) (𝓝[>] 0) (𝓝 0) := fun m hm ↦ by
      have h1 := ((Complex.continuous_re.continuousAt.tendsto).comp
        (tendsto_olverMParamDeriv_zero_neg hm)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h1.const_mul ((-1 : ℝ) ^ m)
    have htail : ∀ m ≤ n, Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range m,
        (n.choose k : ℝ) *
          ((-1 : ℝ) ^ (n - k) * (olverMParamDeriv (n - k) 0 1 (-(x : ℂ))).re) *
          logOlverCumulant (k + 1) x) (𝓝[>] 0) (𝓝 0) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hmn
        simp_rw [Finset.sum_range_succ]
        have hterm := ((hcoeff (n - m) (by omega)).const_mul (n.choose m : ℝ)).mul
          (ih (m + 1) (by omega) (by omega))
        simpa using (ihm (by omega)).add hterm
    rw [tendsto_congr' hev]
    simpa using (hcoeff (n + 1) (by omega)).sub (htail n le_rfl)

/-- Small-`x` polygamma limit of higher-order rescaled cumulants (Appendix B, Section 4.2):
for every `2 ≤ j`, `κ̃_j(x) → ψ^{(j - 1)}(1)` as `x → 0⁺`. -/
theorem tendsto_rescaledCumulant_nhdsGT_zero {j : ℕ} (hj : 2 ≤ j) :
    Tendsto (fun x : ℝ ↦ rescaledCumulant j x) (𝓝[>] 0) (𝓝 (Real.polygamma (j - 1) 1)) := by
  rw [show (fun x : ℝ ↦ rescaledCumulant j x) =
      fun x : ℝ ↦ Real.polygamma (j - 1) 1 + logOlverCumulant j x from
    funext (rescaledCumulant_eq_polygamma_add_logOlver hj)]
  simpa using tendsto_const_nhds.add (tendsto_logOlverCumulant_nhdsGT_zero (by omega : 1 ≤ j))

/-- Small-`x` limit of the rescaled variance `κ̃_2(x) → π² / 6` as `x → 0⁺` (Section 5.2.1). -/
theorem tendsto_rescaledCumulant_two_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ rescaledCumulant 2 x) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  simpa [Real.polygamma_one_one] using tendsto_rescaledCumulant_nhdsGT_zero (by decide : 2 ≤ 2)

end Papers.arxiv_2312_13231

end
