module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Broadhurst, Stephan Ohlmeyer,
   "Dickman multiple polylogarithms and the Lindemann-Furry letters", arXiv:2305.00563,
   https://arxiv.org/abs/2305.00563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.PolylogIdentities
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.ZetaValues

/-!
# Dickman Generating Function, Constants $D_k$, and Laplace Transform of $Q_k$

This module formalizes the Dickman generating function $D(z) = e^{-\gamma z} / \Gamma(1 + z)$,
its Maclaurin coefficients $D_k$ (the Dickman constants), and the logarithmic asymptotic
polynomials $Q_k(u) = \sum_{j=0}^k D_{k-j} (\log u)^j / j!$ appearing in Broadhurst--Ohlmeyer,
*Dickman multiple polylogarithms and the Lindemann--Furry letters* (`arXiv:2305.00563`).

## Main declarations
- `Papers.arxiv_2305_00563.dickmanGenFun`, `Papers.arxiv_2305_00563.dickmanGenFun_def`:
  generating function $D(z) = e^{-\gamma z} / \Gamma(1 + z)$
- `Papers.arxiv_2305_00563.dickmanConst`, `Papers.arxiv_2305_00563.dickmanConst_def`,
  `Papers.arxiv_2305_00563.hasSum_dickmanConst_mul_pow`,
  `Papers.arxiv_2305_00563.mul_dickmanConst_succ`: Maclaurin coefficients $D_k$, power series
  expansion on $(-1, 1)$, and polygamma recurrence
- `Papers.arxiv_2305_00563.dickmanConst_zero` through `dickmanConst_seven` and
  `Papers.arxiv_2305_00563.dickmanConst_nine`: closed-form evaluations of $D_0, \dots, D_7, D_9$
- `Papers.arxiv_2305_00563.dickmanAsympPoly`, `Papers.arxiv_2305_00563.dickmanAsympPoly_def`,
  `Papers.arxiv_2305_00563.hasDerivAt_dickmanAsympPoly`,
  `Papers.arxiv_2305_00563.integral_dickmanAsympPoly_mul_exp_neg`: asymptotic polynomials $Q_k$,
  derivative recurrence, and exact Laplace transform

## Source correspondence (`arXiv:2305.00563`, `whf19.tex`)
- Section 2.1, Eq.  (lines 189--192) and Section 2.5 (lines 402--409):
  `dickmanGenFun`, `dickmanConst`, `dickmanAsympPoly`, `hasSum_dickmanConst_mul_pow`,
  `mul_dickmanConst_succ`, `hasDerivAt_dickmanAsympPoly`, `integral_dickmanAsympPoly_mul_exp_neg`
- Section 2.4, Eq.  (lines 312--315): `dickmanConst_zero`--`dickmanConst_seven`,
  `dickmanConst_nine`

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00563

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

/-! ### Dickman Generating Function, Coefficients, and Asymptotic Polynomials -/

/-- The Dickman generating function $D(z) = e^{-\gamma z} / \Gamma(1 + z)$. -/
noncomputable def dickmanGenFun (z : ℝ) : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma (1 + z)

/-- Explicit definition of `dickmanGenFun`. -/
theorem dickmanGenFun_def (z : ℝ) :
    dickmanGenFun z = Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma (1 + z) :=
  rfl

/-- The $k$-th Dickman constant $D_k = D^{(k)}(0) / k!$, the coefficient of $z^k$ in the Maclaurin
expansion of $D(z) = e^{-\gamma z} / \Gamma(1 + z)$. -/
noncomputable def dickmanConst (k : ℕ) : ℝ :=
  iteratedDeriv k dickmanGenFun 0 / (Nat.factorial k : ℝ)

/-- Explicit definition of `dickmanConst`. -/
theorem dickmanConst_def (k : ℕ) :
    dickmanConst k = iteratedDeriv k dickmanGenFun 0 / (Nat.factorial k : ℝ) :=
  rfl

/-- The logarithmic asymptotic polynomial
$Q_k(u) = \sum_{j = 0}^k D_{k - j} (\log u)^j / j!$. -/
noncomputable def dickmanAsympPoly (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    dickmanConst (k - j) * Real.log u ^ j / (Nat.factorial j : ℝ)

/-- Explicit definition of `dickmanAsympPoly`. -/
theorem dickmanAsympPoly_def (k : ℕ) (u : ℝ) :
    dickmanAsympPoly k u =
      ∑ j ∈ Finset.range (k + 1),
        dickmanConst (k - j) * Real.log u ^ j / (Nat.factorial j : ℝ) :=
  rfl

/-! ### Complex Extension, Analyticity, and Maclaurin Expansion -/

private noncomputable def dickmanGenFunC (z : ℂ) : ℂ :=
  Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) / Complex.Gamma (1 + z)

private lemma dickmanGenFunC_ofReal (z : ℝ) :
    dickmanGenFunC (z : ℂ) = (dickmanGenFun z : ℂ) := by
  simp only [dickmanGenFunC, dickmanGenFun, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_neg, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    Complex.ofReal_one]

private lemma one_add_ne_neg_nat {z : ℂ} (hz : -1 < z.re) (m : ℕ) : 1 + z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma isOpen_re_gt_neg_one : IsOpen {z : ℂ | -1 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma differentiableOn_complex_Gamma_one_add :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z)) {z : ℂ | -1 < z.re} := fun z hz ↦
  ((Complex.differentiableAt_Gamma (1 + z) (one_add_ne_neg_nat hz)).comp z
    (by fun_prop)).differentiableWithinAt

private lemma differentiableOn_dickmanGenFunC :
    DifferentiableOn ℂ dickmanGenFunC {z : ℂ | -1 < z.re} := by
  intro z hz
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * w)) z := by fun_prop
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 + w)) z :=
    (differentiableOn_complex_Gamma_one_add z hz).differentiableAt
      (isOpen_re_gt_neg_one.mem_nhds hz)
  exact (hnum.div hden (Complex.Gamma_ne_zero (one_add_ne_neg_nat hz))).differentiableWithinAt

private lemma analyticOnNhd_dickmanGenFunC :
    AnalyticOnNhd ℂ dickmanGenFunC {z : ℂ | -1 < z.re} :=
  differentiableOn_dickmanGenFunC.analyticOnNhd isOpen_re_gt_neg_one

/-- `dickmanGenFun` is real-analytic at every $z > -1$. -/
theorem analyticAt_dickmanGenFun {z : ℝ} (hz : -1 < z) : AnalyticAt ℝ dickmanGenFun z := by
  have hc : AnalyticAt ℂ dickmanGenFunC (z : ℂ) :=
    analyticOnNhd_dickmanGenFunC (z : ℂ) (by simpa using hz)
  have hfun : (fun x : ℝ ↦ (dickmanGenFunC (x : ℂ)).re) = dickmanGenFun := by
    funext x; rw [dickmanGenFunC_ofReal, Complex.ofReal_re]
  simpa only [hfun] using hc.re_ofReal

/-- `dickmanGenFun` is real-analytic at $0$. -/
theorem analyticAt_dickmanGenFun_zero : AnalyticAt ℝ dickmanGenFun 0 :=
  analyticAt_dickmanGenFun (by norm_num)

/-- `dickmanGenFun` is $C^\infty$ at every $z > -1$. -/
theorem contDiffAt_dickmanGenFun {z : ℝ} (hz : -1 < z) : ContDiffAt ℝ ∞ dickmanGenFun z :=
  (analyticAt_dickmanGenFun hz).contDiffAt

/-- `dickmanGenFun` is $C^\infty$ on $(-1, \infty)$. -/
theorem contDiffOn_dickmanGenFun_Ioi : ContDiffOn ℝ ∞ dickmanGenFun (Set.Ioi (-1 : ℝ)) :=
  fun _ hz ↦ (contDiffAt_dickmanGenFun hz).contDiffWithinAt

/-- `dickmanGenFun` is $C^\infty$ at $0$. -/
theorem contDiffAt_dickmanGenFun_zero : ContDiffAt ℝ ∞ dickmanGenFun 0 :=
  contDiffAt_dickmanGenFun (by norm_num)

private lemma iteratedDeriv_dickmanGenFunC_ofReal (n : ℕ) {z : ℝ} (hz : -1 < z) :
    iteratedDeriv n dickmanGenFunC (z : ℂ) = ((iteratedDeriv n dickmanGenFun z : ℝ) : ℂ) := by
  induction n generalizing z with
  | zero => simpa using dickmanGenFunC_ofReal z
  | succ n ih =>
    have hc_an : AnalyticOnNhd ℂ (iteratedDeriv n dickmanGenFunC) {w : ℂ | -1 < w.re} := by
      clear ih hz z
      induction n with
      | zero => simpa using analyticOnNhd_dickmanGenFunC
      | succ m ihm =>
        rw [iteratedDeriv_succ]
        exact ihm.deriv
    have hc_deriv : HasDerivAt (fun x : ℝ ↦ iteratedDeriv n dickmanGenFunC (x : ℂ))
        (iteratedDeriv (n + 1) dickmanGenFunC (z : ℂ)) z := by
      rw [iteratedDeriv_succ]
      exact (hc_an (z : ℂ) (by simpa using hz)).differentiableAt.hasDerivAt.comp_ofReal
    have hev_re : (fun x : ℝ ↦ (iteratedDeriv n dickmanGenFunC (x : ℂ)).re) =ᶠ[𝓝 z]
        iteratedDeriv n dickmanGenFun := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
      rw [ih hx, Complex.ofReal_re]
    have hr_diff : DifferentiableAt ℝ (iteratedDeriv n dickmanGenFun) z :=
      (hc_an (z : ℂ) (by simpa using hz)).re_ofReal.differentiableAt.congr_of_eventuallyEq
        hev_re.symm
    have hr_deriv : HasDerivAt (fun x : ℝ ↦ ((iteratedDeriv n dickmanGenFun x : ℝ) : ℂ))
        ((iteratedDeriv (n + 1) dickmanGenFun z : ℝ) : ℂ) z := by
      rw [iteratedDeriv_succ]
      exact hr_diff.hasDerivAt.ofReal_comp
    have hev : (fun x : ℝ ↦ iteratedDeriv n dickmanGenFunC (x : ℂ)) =ᶠ[𝓝 z]
        fun x : ℝ ↦ ((iteratedDeriv n dickmanGenFun x : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
      exact ih hx
    exact (hc_deriv.congr_of_eventuallyEq hev.symm).unique hr_deriv

/-- Maclaurin expansion of the Dickman generating function: for every real $z$ with $|z| < 1$,
$\sum_{k=0}^\infty D_k z^k = D(z)$. -/
theorem hasSum_dickmanConst_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ dickmanConst k * z ^ k) (dickmanGenFun z) := by
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ {w : ℂ | -1 < w.re} := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    change -1 < w.re
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have hz_ball : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hsumR := Complex.hasSum_re
    (Complex.hasSum_taylorSeries_on_ball (differentiableOn_dickmanGenFunC.mono hsub) hz_ball)
  rw [dickmanGenFunC_ofReal, Complex.ofReal_re] at hsumR
  refine hsumR.congr_fun fun k ↦ ?_
  rw [sub_zero, ← Complex.ofReal_zero, iteratedDeriv_dickmanGenFunC_ofReal k (by norm_num)]
  simp only [smul_eq_mul, dickmanConst]
  have hcast :
      ((Nat.factorial k : ℂ)⁻¹ * ((z : ℂ) ^ k * ((iteratedDeriv k dickmanGenFun 0 : ℝ) : ℂ))) =
        ((iteratedDeriv k dickmanGenFun 0 / (Nat.factorial k : ℝ) * z ^ k : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- First derivative of the Dickman generating function on $(-1, \infty)$:
$D'(z) = D(z)(-\gamma - \psi(1 + z))$. -/
theorem dickmanGenFun_deriv {z : ℝ} (hz : -1 < z) :
    HasDerivAt dickmanGenFun
      (dickmanGenFun z * (-Real.eulerMascheroniConstant - Real.digamma (1 + z))) z := by
  have hnonpole : ∀ m : ℕ, 1 + z ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓne : Real.Gamma (1 + z) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-Real.eulerMascheroniConstant * w))
      (-Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-Real.eulerMascheroniConstant)).exp
  have hΓ : HasDerivAt (fun w : ℝ ↦ Real.Gamma (1 + w)) (deriv Real.Gamma (1 + z)) z := by
    have h := (Real.differentiableAt_Gamma hnonpole).hasDerivAt.comp z
      ((hasDerivAt_id z).const_add (1 : ℝ))
    simpa only [Function.comp_def, id_eq, mul_one] using h
  have hdig : deriv Real.Gamma (1 + z) = Real.digamma (1 + z) * Real.Gamma (1 + z) := by
    rw [Real.digamma_def, logDeriv_apply, div_mul_cancel₀ _ hΓne]
  refine (hexp.div hΓ hΓne).congr_deriv ?_
  rw [dickmanGenFun, hdig]
  field_simp [hΓne]

/-! ### Polygamma Recurrence and Exact Evaluations of $D_k$ -/

/-- Value of the zeroth Dickman constant: $D_0 = 1$. -/
theorem dickmanConst_zero : dickmanConst 0 = 1 := by
  simp [dickmanConst, dickmanGenFun]

/-- Value of the first Dickman constant: $D_1 = 0$. -/
theorem dickmanConst_one : dickmanConst 1 = 0 := by
  rw [dickmanConst, iteratedDeriv_one, (dickmanGenFun_deriv (by norm_num)).deriv]
  simp [Real.digamma_one]

private lemma polygamma_one_eq_polylog {m : ℕ} (hm : 1 ≤ m) :
    Real.polygamma m 1 =
      (-1 : ℝ) ^ (m + 1) * (Nat.factorial m : ℝ) * MultipleZeta.polylog (m + 1) 1 := by
  have h1 := Real.hasSum_polygamma_of_pos hm one_pos
  have h2 := (MultipleZeta.hasSum_polylog_of_abs_le_one (k := m + 1) (by omega)
    (z := 1) (by norm_num)).mul_left ((-1 : ℝ) ^ (m + 1) * (Nat.factorial m : ℝ))
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  simp only [one_pow]
  rw [add_comm (1 : ℝ) (k : ℝ)]
  ring

private lemma iteratedDeriv_neg_gamma_sub_digamma_zero {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (fun z : ℝ ↦ -Real.eulerMascheroniConstant - Real.digamma (1 + z)) 0 =
      (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) * MultipleZeta.polylog (m + 1) 1 := by
  have hshift : iteratedDeriv m (fun z : ℝ ↦ Real.digamma (1 + z)) 0 = Real.polygamma m 1 := by
    simpa [Real.polygamma_def] using congrFun (iteratedDeriv_comp_const_add m Real.digamma 1) 0
  have hsub :
      iteratedDeriv m (fun z : ℝ ↦ -Real.eulerMascheroniConstant - Real.digamma (1 + z)) 0 =
        -iteratedDeriv m (fun z : ℝ ↦ Real.digamma (1 + z)) 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hd : deriv (fun z : ℝ ↦ -Real.eulerMascheroniConstant - Real.digamma (1 + z)) =
        -deriv (fun w : ℝ ↦ Real.digamma (1 + w)) := funext fun z ↦ deriv_const_sub _
    rw [iteratedDeriv_succ', hd, iteratedDeriv_neg, ← iteratedDeriv_succ']
  rw [hsub, hshift, polygamma_one_eq_polylog hm, pow_succ]
  ring

/-- Exact polygamma recurrence for the Dickman constants $D_k$: for every $k \in \mathbb{N}$,
$(k + 1) D_{k + 1} = \sum_{m = 2}^{k + 1} (-1)^{m - 1} \zeta_m D_{k + 1 - m}$. -/
theorem mul_dickmanConst_succ (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * dickmanConst (k + 1) =
      ∑ m ∈ Finset.Icc 2 (k + 1),
        (-1 : ℝ) ^ (m - 1) * MultipleZeta.polylog m 1 * dickmanConst (k + 1 - m) := by
  let g : ℝ → ℝ := fun z ↦ -Real.eulerMascheroniConstant - Real.digamma (1 + z)
  have hcd_g : ContDiffAt ℝ k g 0 := by
    have hd : ContDiffAt ℝ ∞ Real.digamma (1 + 0) := by
      simpa [funext Real.polygamma_zero] using
        Real.contDiffAt_polygamma 0 (x := 1) fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (contDiffAt_const.sub (hd.comp 0 (contDiffAt_const.add contDiffAt_id))).of_le (by simp)
  have hcd_D : ContDiffAt ℝ k dickmanGenFun 0 := contDiffAt_dickmanGenFun_zero.of_le (by simp)
  have hev : deriv dickmanGenFun =ᶠ[𝓝 (0 : ℝ)] fun z ↦ dickmanGenFun z * g z := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with z hz
    exact (dickmanGenFun_deriv hz).deriv
  have hleib :
      iteratedDeriv (k + 1) dickmanGenFun 0 =
        ∑ i ∈ Finset.range k,
          (k.choose i : ℝ) * iteratedDeriv i dickmanGenFun 0 * iteratedDeriv (k - i) g 0 := by
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k]
    have hmul : iteratedDeriv k (fun z ↦ dickmanGenFun z * g z) 0 =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i dickmanGenFun 0 * iteratedDeriv (k - i) g 0 := by
      simpa [Pi.mul_def] using iteratedDeriv_mul hcd_D hcd_g
    rw [hmul, Finset.sum_range_succ, Nat.sub_self, iteratedDeriv_zero]
    simp [g, Real.digamma_one]
  have hterm :
      ∑ i ∈ Finset.range k,
          (k.choose i : ℝ) * iteratedDeriv i dickmanGenFun 0 * iteratedDeriv (k - i) g 0 =
        (Nat.factorial k : ℝ) *
          ∑ i ∈ Finset.range k,
            (-1 : ℝ) ^ (k - i) * MultipleZeta.polylog (k - i + 1) 1 * dickmanConst i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [iteratedDeriv_neg_gamma_sub_digamma_zero (by omega)]
    have hch : (k.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (k - i) : ℝ) =
        (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik.le
    have hfi : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hD : iteratedDeriv i dickmanGenFun 0 = dickmanConst i * (Nat.factorial i : ℝ) := by
      rw [dickmanConst, div_mul_cancel₀ _ hfi]
    rw [hD]
    linear_combination
      ((-1 : ℝ) ^ (k - i) * MultipleZeta.polylog (k - i + 1) 1 * dickmanConst i) * hch
  have hreindex :
      ∑ i ∈ Finset.range k,
          (-1 : ℝ) ^ (k - i) * MultipleZeta.polylog (k - i + 1) 1 * dickmanConst i =
        ∑ m ∈ Finset.Icc 2 (k + 1),
          (-1 : ℝ) ^ (m - 1) * MultipleZeta.polylog m 1 * dickmanConst (k + 1 - m) := by
    refine Finset.sum_bij (fun i _ ↦ k + 1 - i)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun m hm ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨k + 1 - m, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun i hi ↦ by
        have hik : i < k := Finset.mem_range.mp hi
        rw [show k + 1 - (k + 1 - i) = i by omega, show k + 1 - i - 1 = k - i by omega,
          show k + 1 - i = k - i + 1 by omega])
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [dickmanConst, Nat.factorial_succ, Nat.cast_mul, hleib, hterm, hreindex]
  field_simp [hfk, hk1]

private lemma bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have hb5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  have hc2 : Nat.choose 6 2 = 15 := by decide
  have hc3 : Nat.choose 6 3 = 20 := by decide
  have hc4 : Nat.choose 6 4 = 15 := by decide
  have hc5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, hb5, hc2, hc3, hc4, hc5]

/-- Exact evaluation of $\zeta(6) = \mathrm{Li}_6(1) = \pi^6 / 945$. -/
theorem polylog_six_one : MultipleZeta.polylog 6 1 = Real.pi ^ 6 / 945 := by
  have hzeta6 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 6) (Real.pi ^ 6 / 945) := by
    convert hasSum_zeta_nat (k := 3) (by decide) using 1
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_one_sub_one]
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1), bernoulli'_six]
    norm_num [Nat.factorial]; ring
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 6) 1).mpr hzeta6
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  rw [MultipleZeta.polylog_def]
  simpa only [one_pow] using h.tsum_eq

private lemma polylog_two_mul_polylog_four :
    MultipleZeta.polylog 2 1 * MultipleZeta.polylog 4 1 = (7 / 4 : ℝ) * MultipleZeta.polylog 6 1 :=
  by rw [MultipleZeta.polylog_two_one, MultipleZeta.polylog_four_one, polylog_six_one]; ring

/-- Exact evaluation of $D_2$: $D_2 = -\frac{1}{2}\zeta_2$. -/
theorem dickmanConst_two : dickmanConst 2 = -(1 / 2 : ℝ) * MultipleZeta.polylog 2 1 := by
  have h := mul_dickmanConst_succ 1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd, Nat.reduceSub,
    dickmanConst_zero] at h
  norm_num at h; linarith

/-- Exact evaluation of $D_3$: $D_3 = \frac{1}{3}\zeta_3$. -/
theorem dickmanConst_three : dickmanConst 3 = (1 / 3 : ℝ) * MultipleZeta.polylog 3 1 := by
  have h := mul_dickmanConst_succ 2
  rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, dickmanConst_zero, dickmanConst_one] at h
  norm_num at h; linarith

/-- Exact evaluation of $D_4$: $D_4 = \frac{1}{16}\zeta_4$. -/
theorem dickmanConst_four : dickmanConst 4 = (1 / 16 : ℝ) * MultipleZeta.polylog 4 1 := by
  have h := mul_dickmanConst_succ 3
  simp only [Finset.sum_Icc_succ_top (by decide : 2 ≤ 4),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 3), Finset.Icc_self, Finset.sum_singleton,
    Nat.reduceAdd, Nat.reduceSub, dickmanConst_zero, dickmanConst_one, dickmanConst_two] at h
  norm_num at h
  linear_combination (h + (1 / 2 : ℝ) * MultipleZeta.polylog_two_one_sq) / 4

/-- Exact evaluation of $D_5$: $D_5 = \frac{1}{5}\zeta_5 - \frac{1}{6}\zeta_2\zeta_3$. -/
theorem dickmanConst_five :
    dickmanConst 5 =
      (1 / 5 : ℝ) * MultipleZeta.polylog 5 1
        - (1 / 6 : ℝ) * MultipleZeta.polylog 2 1 * MultipleZeta.polylog 3 1 := by
  have h := mul_dickmanConst_succ 4
  simp only [Finset.sum_Icc_succ_top (by decide : 2 ≤ 5),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 4), Finset.sum_Icc_succ_top (by decide : 2 ≤ 3),
    Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd, Nat.reduceSub,
    dickmanConst_zero, dickmanConst_one, dickmanConst_two, dickmanConst_three] at h
  norm_num at h; linarith

/-- Exact evaluation of $D_6$: $D_6 = -\frac{5}{128}\zeta_6 + \frac{1}{18}\zeta_3^2$. -/
theorem dickmanConst_six :
    dickmanConst 6 =
      -(5 / 128 : ℝ) * MultipleZeta.polylog 6 1
        + (1 / 18 : ℝ) * MultipleZeta.polylog 3 1 ^ 2 := by
  have h := mul_dickmanConst_succ 5
  simp only [Finset.sum_Icc_succ_top (by decide : 2 ≤ 6),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 5), Finset.sum_Icc_succ_top (by decide : 2 ≤ 4),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 3), Finset.Icc_self, Finset.sum_singleton,
    Nat.reduceAdd, Nat.reduceSub, dickmanConst_zero, dickmanConst_one, dickmanConst_two,
    dickmanConst_three, dickmanConst_four] at h
  norm_num at h
  linear_combination (h + (7 / 16 : ℝ) * polylog_two_mul_polylog_four) / 6

/-- Exact evaluation of $D_7$:
$D_7 = \frac{1}{7}\zeta_7 - \frac{1}{10}\zeta_2\zeta_5 + \frac{1}{48}\zeta_3\zeta_4$. -/
theorem dickmanConst_seven :
    dickmanConst 7 =
      (1 / 7 : ℝ) * MultipleZeta.polylog 7 1
        - (1 / 10 : ℝ) * MultipleZeta.polylog 2 1 * MultipleZeta.polylog 5 1
        + (1 / 48 : ℝ) * MultipleZeta.polylog 3 1 * MultipleZeta.polylog 4 1 := by
  have h := mul_dickmanConst_succ 6
  simp only [Finset.sum_Icc_succ_top (by decide : 2 ≤ 7),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 6), Finset.sum_Icc_succ_top (by decide : 2 ≤ 5),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 4), Finset.sum_Icc_succ_top (by decide : 2 ≤ 3),
    Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd, Nat.reduceSub,
    dickmanConst_zero, dickmanConst_one, dickmanConst_two, dickmanConst_three,
    dickmanConst_four, dickmanConst_five] at h
  norm_num at h
  linear_combination
    (h + (1 / 6 : ℝ) * MultipleZeta.polylog 3 1 * MultipleZeta.polylog_two_one_sq) / 7

/-- Exact zeta-value evaluation of the ninth Dickman constant:
$D_9 = \frac{1}{9}\zeta_9 - \frac{1}{14}\zeta_7\zeta_2 + \frac{1}{80}\zeta_5\zeta_4
  - \frac{5}{384}\zeta_3\zeta_6 + \frac{1}{162}\zeta_3^3$. -/
theorem dickmanConst_nine :
    dickmanConst 9 =
      (1 / 9 : ℝ) * MultipleZeta.polylog 9 1
        - (1 / 14 : ℝ) * MultipleZeta.polylog 7 1 * MultipleZeta.polylog 2 1
        + (1 / 80 : ℝ) * MultipleZeta.polylog 5 1 * MultipleZeta.polylog 4 1
        - (5 / 384 : ℝ) * MultipleZeta.polylog 3 1 * MultipleZeta.polylog 6 1
        + (1 / 162 : ℝ) * MultipleZeta.polylog 3 1 ^ 3 := by
  have h := mul_dickmanConst_succ 8
  simp only [Finset.sum_Icc_succ_top (by decide : 2 ≤ 9),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 8), Finset.sum_Icc_succ_top (by decide : 2 ≤ 7),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 6), Finset.sum_Icc_succ_top (by decide : 2 ≤ 5),
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 4), Finset.sum_Icc_succ_top (by decide : 2 ≤ 3),
    Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd, Nat.reduceSub,
    dickmanConst_zero, dickmanConst_one, dickmanConst_two, dickmanConst_three,
    dickmanConst_four, dickmanConst_five, dickmanConst_six, dickmanConst_seven] at h
  norm_num at h
  linear_combination
    (h + (1 / 10 : ℝ) * MultipleZeta.polylog 5 1 * MultipleZeta.polylog_two_one_sq
      + (7 / 48 : ℝ) * MultipleZeta.polylog 3 1 * polylog_two_mul_polylog_four) / 9

/-! ### Derivative and Exact Laplace Transform of $Q_k(u)$ -/

/-- Differentiation recurrence for the asymptotic polynomials: for every $k \in \mathbb{N}$ and
$u > 0$, $Q_{k + 1}'(u) = Q_k(u) / u$. -/
theorem hasDerivAt_dickmanAsympPoly {k : ℕ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (dickmanAsympPoly (k + 1)) (dickmanAsympPoly k u / u) u := by
  have hfun : dickmanAsympPoly (k + 1) =
      fun x : ℝ ↦
        (∑ j ∈ Finset.range (k + 1),
            dickmanConst (k - j) * Real.log x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) +
          dickmanConst (k + 1) := by
    funext x
    rw [dickmanAsympPoly_def, Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.succ_sub_succ_eq_sub]
  rw [hfun]
  have hsum :
      HasDerivAt
        (fun x : ℝ ↦
          ∑ j ∈ Finset.range (k + 1),
            dickmanConst (k - j) * Real.log x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
        (∑ j ∈ Finset.range (k + 1),
          dickmanConst (k - j) * Real.log u ^ j / (Nat.factorial j : ℝ) / u) u := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hpow : HasDerivAt (fun x : ℝ ↦ Real.log x ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * Real.log u ^ j * u⁻¹) u :=
      (Real.hasDerivAt_log hu.ne').pow (j + 1)
    refine ((hpow.const_mul (dickmanConst (k - j))).div_const
      (Nat.factorial (j + 1) : ℝ)).congr_deriv ?_
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hj1, hfj, hu.ne']
  simpa only [dickmanAsympPoly, Finset.sum_div] using hsum.add_const (dickmanConst (k + 1))

private lemma rpow_mul_abs_log_pow_le_of_one_le (m : ℕ) {z u : ℝ} (hz : z ≤ 1 / 2) (hu1 : 1 ≤ u) :
    u ^ z * |Real.log u| ^ m ≤ (4 * ((m : ℝ) + 1)) ^ m * u ^ (3 / 4 : ℝ) := by
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  set α : ℝ := (4 * ((m : ℝ) + 1))⁻¹
  have hmα : (m : ℝ) * α ≤ 1 / 4 := by
    dsimp [α]; rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((m : ℝ) + 1))]; linarith
  have hlog : |Real.log u| ≤ (4 * ((m : ℝ) + 1)) * u ^ α := by
    rw [abs_of_nonneg (Real.log_nonneg hu1)]
    have h1 : Real.log (u ^ α) ≤ u ^ α :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)).trans (by linarith)
    rw [Real.log_rpow hu] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * ((m : ℝ) + 1))
    rwa [show 4 * ((m : ℝ) + 1) * (α * Real.log u) = Real.log u by
      dsimp [α]; field_simp [show (4 * ((m : ℝ) + 1)) ≠ 0 by positivity]] at hmul
  have hpow : |Real.log u| ^ m ≤ (4 * ((m : ℝ) + 1)) ^ m * u ^ (1 / 4 : ℝ) :=
    calc
      |Real.log u| ^ m ≤ ((4 * ((m : ℝ) + 1)) * u ^ α) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) hlog m
      _ = (4 * ((m : ℝ) + 1)) ^ m * u ^ ((m : ℝ) * α) := by
        rw [mul_pow, ← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.le, mul_comm α (m : ℝ)]
      _ ≤ (4 * ((m : ℝ) + 1)) ^ m * u ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 hmα) (by positivity)
  calc
    u ^ z * |Real.log u| ^ m
      ≤ u ^ (1 / 2 : ℝ) * ((4 * ((m : ℝ) + 1)) ^ m * u ^ (1 / 4 : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu1 hz) hpow
          (pow_nonneg (abs_nonneg _) m) (Real.rpow_pos_of_pos hu _).le
    _ = (4 * ((m : ℝ) + 1)) ^ m * (u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
    _ = (4 * ((m : ℝ) + 1)) ^ m * u ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hu]; norm_num

private lemma rpow_mul_abs_log_pow_le (m : ℕ) {z u : ℝ} (hz : z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hu : 0 < u) :
    u ^ z * |Real.log u| ^ m ≤
      (4 * ((m : ℝ) + 1)) ^ m * (u ^ (-3 / 4 : ℝ) + u ^ (3 / 4 : ℝ)) := by
  have hC : 0 ≤ (4 * ((m : ℝ) + 1)) ^ m := by positivity
  rcases le_total u 1 with hu1 | hu1
  · have hinv : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hu1
    have h := rpow_mul_abs_log_pow_le_of_one_le m (z := -z) (by linarith [hz.1]) hinv
    rw [Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv, Real.log_inv, abs_neg,
      Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at h
    have hnonneg : 0 ≤ u ^ (3 / 4 : ℝ) := (Real.rpow_pos_of_pos hu _).le
    nlinarith
  · have h := rpow_mul_abs_log_pow_le_of_one_le m hz.2.le hu1
    have hnonneg : 0 ≤ u ^ (-3 / 4 : ℝ) := (Real.rpow_pos_of_pos hu _).le
    nlinarith

private lemma integrableOn_dom_bound (m : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun u : ℝ ↦ (4 * ((m : ℝ) + 1)) ^ m *
        (u ^ (-3 / 4 : ℝ) + u ^ (3 / 4 : ℝ)) * Real.exp (-s * u))
      (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-3 / 4 : ℝ) * Real.exp (-s * u)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (-3 / 4 : ℝ))
        (by norm_num) one_pos hs
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (3 / 4 : ℝ) * Real.exp (-s * u)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (3 / 4 : ℝ))
        (by norm_num) one_pos hs
  have hsum : IntegrableOn
      (fun u : ℝ ↦ (4 * ((m : ℝ) + 1)) ^ m *
        (u ^ (-3 / 4 : ℝ) * Real.exp (-s * u) + u ^ (3 / 4 : ℝ) * Real.exp (-s * u)))
      (Set.Ioi 0) :=
    (h1.add h2).const_mul _
  exact hsum.congr_fun (fun u _ ↦ by ring) measurableSet_Ioi

private lemma integrableOn_rpow_log_pow_exp (m : ℕ) {s z : ℝ} (hs : 0 < s)
    (hz : z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    IntegrableOn (fun u : ℝ ↦ u ^ z * Real.log u ^ m * Real.exp (-s * u)) (Set.Ioi 0) := by
  refine (integrableOn_dom_bound m hs).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hu z),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (rpow_mul_abs_log_pow_le m hz hu) (Real.exp_pos _).le

/-- Integrability of $(\log u)^j e^{-su}$ on $(0, \infty)$ for every $j \in \mathbb{N}$ and
$s > 0$. -/
theorem integrableOn_log_pow_mul_exp_neg (j : ℕ) {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ Real.log u ^ j * Real.exp (-s * u)) (Set.Ioi 0) :=
  (integrableOn_rpow_log_pow_exp j hs (z := 0) (by norm_num)).congr_fun
    (fun u _ ↦ by simp) measurableSet_Ioi

private lemma integral_rpow_mul_exp_neg_eq {s z : ℝ} (hs : 0 < s) (hz : -1 < z) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ z * Real.exp (-s * u) =
      Real.Gamma (1 + z) * Real.exp (-z * Real.log s) / s := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 + z) (r := s) (by linarith) hs
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ), u ^ z * Real.exp (-s * u)) =
        ∫ u in Set.Ioi (0 : ℝ), u ^ (1 + z - 1) * Real.exp (-(s * u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [add_sub_cancel_left, neg_mul]
  rw [hcongr, h, one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, Real.rpow_def_of_pos hs]
  have hexp : Real.exp (Real.log s * -(1 + z)) = s⁻¹ * Real.exp (-z * Real.log s) := by
    rw [show Real.log s * -(1 + z) = -Real.log s + -z * Real.log s by ring, Real.exp_add,
      Real.exp_neg, Real.exp_log hs]
  rw [hexp]; ring

private lemma iteratedDeriv_gamma_exp_eq_integral (j : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      iteratedDeriv j (fun w : ℝ ↦ Real.Gamma (1 + w) * Real.exp (-w * Real.log s) / s) z =
        ∫ u in Set.Ioi (0 : ℝ), u ^ z * Real.log u ^ j * Real.exp (-s * u) := by
  induction j with
  | zero =>
    intro z hz
    simp only [iteratedDeriv_zero, pow_zero, mul_one]
    exact (integral_rpow_mul_exp_neg_eq hs (by linarith [hz.1])).symm
  | succ j ih =>
    intro z hz
    let F : ℝ → ℝ → ℝ := fun w u ↦ u ^ w * Real.log u ^ j * Real.exp (-s * u)
    let F' : ℝ → ℝ → ℝ := fun w u ↦ u ^ w * Real.log u ^ (j + 1) * Real.exp (-s * u)
    let bound : ℝ → ℝ := fun u ↦
      (4 * (((j + 1 : ℕ) : ℝ) + 1)) ^ (j + 1) *
        (u ^ (-3 / 4 : ℝ) + u ^ (3 / 4 : ℝ)) * Real.exp (-s * u)
    have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (s := Set.Ioo (-1 / 2 : ℝ) (1 / 2))
      (x₀ := z) (F := F) (F' := F') (bound := bound)
      (isOpen_Ioo.mem_nhds hz)
      (Eventually.of_forall fun w ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (integrableOn_rpow_log_pow_exp j hs hz)
      (Measurable.aestronglyMeasurable (by fun_prop))
      ?_
      (integrableOn_dom_bound (j + 1) hs)
      ?_
    · have hev :
          iteratedDeriv j (fun w : ℝ ↦ Real.Gamma (1 + w) * Real.exp (-w * Real.log s) / s) =ᶠ[𝓝 z]
            fun w : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), F w u := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
        exact ih w hw
      rw [iteratedDeriv_succ, hev.deriv_eq, hdiff_int.2.deriv]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w hw
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hu w),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (rpow_mul_abs_log_pow_le (j + 1) hw hu) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w _
      dsimp only [F, F']
      have hpow : HasDerivAt (fun t : ℝ ↦ u ^ t) (u ^ w * Real.log u) w := by
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log u * t))
            (Real.exp (Real.log u * w) * Real.log u) w := by
          simpa [mul_comm] using ((hasDerivAt_id w).const_mul (Real.log u)).exp
        refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · exact Real.rpow_def_of_pos hu t
        · rw [Real.rpow_def_of_pos hu w]
      refine ((hpow.mul_const (Real.log u ^ j)).mul_const (Real.exp (-s * u))).congr_deriv ?_
      rw [pow_succ]; ring

/-- Exact Laplace transform of $(\log u)^j$ on $(0, \infty)$: for every $j \in \mathbb{N}$ and
$s > 0$,
$\int_0^\infty (\log u)^j e^{-su}\,du =
  \frac{1}{s}\left.\frac{d^j}{dz^j}\left(\Gamma(1 + z) e^{-z \log s}\right)\right|_{z=0}$. -/
theorem integral_log_pow_mul_exp_neg (j : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi (0 : ℝ), Real.log u ^ j * Real.exp (-s * u) =
      iteratedDeriv j (fun z : ℝ ↦ Real.Gamma (1 + z) * Real.exp (-z * Real.log s)) 0 / s := by
  have h := iteratedDeriv_gamma_exp_eq_integral j hs 0 (by norm_num)
  rw [iteratedDeriv_div_const] at h
  simpa only [Real.rpow_zero, one_mul] using h.symm

/-- Integrability of $Q_k(u) e^{-su}$ on $(0, \infty)$ for every $k \in \mathbb{N}$ and
$s > 0$. -/
theorem integrableOn_dickmanAsympPoly_mul_exp_neg (k : ℕ) {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ dickmanAsympPoly k u * Real.exp (-s * u)) (Set.Ioi 0) := by
  have hsum :
      IntegrableOn
        (fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          (dickmanConst (k - j) / (Nat.factorial j : ℝ)) *
            (Real.log u ^ j * Real.exp (-s * u)))
        (Set.Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦
      (integrableOn_log_pow_mul_exp_neg j hs).const_mul _
  refine hsum.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  rw [dickmanAsympPoly, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma contDiffAt_real_Gamma_one_add_zero :
    ContDiffAt ℝ ∞ (fun z : ℝ ↦ Real.Gamma (1 + z)) 0 := by
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z)) (0 : ℂ) :=
    (differentiableOn_complex_Gamma_one_add.analyticOnNhd isOpen_re_gt_neg_one) 0 (by norm_num)
  have hfun : (fun x : ℝ ↦ (Complex.Gamma (1 + (x : ℂ))).re) = fun x : ℝ ↦ Real.Gamma (1 + x) := by
    funext x
    rw [show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Complex.ofReal_re]
  simpa only [hfun] using hc.re_ofReal.contDiffAt

/-- Exact Laplace transform of the asymptotic polynomial $Q_k(u)$ on $(0, \infty)$: for every
$k \in \mathbb{N}$ and $s > 0$,
$\int_0^\infty Q_k(u) e^{-su}\,du = (-\gamma - \log s)^k / (k!\,s)$. -/
theorem integral_dickmanAsympPoly_mul_exp_neg (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ u in Set.Ioi (0 : ℝ), dickmanAsympPoly k u * Real.exp (-s * u) =
      (-Real.eulerMascheroniConstant - Real.log s) ^ k / ((Nat.factorial k : ℝ) * s) := by
  let h : ℝ → ℝ := fun z ↦ Real.Gamma (1 + z) * Real.exp (-z * Real.log s)
  have hint_expand :
      ∫ u in Set.Ioi (0 : ℝ), dickmanAsympPoly k u * Real.exp (-s * u) =
        (∑ j ∈ Finset.range (k + 1),
          (dickmanConst (k - j) / (Nat.factorial j : ℝ)) * iteratedDeriv j h 0) / s := by
    have hfun : (fun u : ℝ ↦ dickmanAsympPoly k u * Real.exp (-s * u)) =
        fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          (dickmanConst (k - j) / (Nat.factorial j : ℝ)) *
            (Real.log u ^ j * Real.exp (-s * u)) := by
      funext u; rw [dickmanAsympPoly, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, integral_finsetSum _ fun j _ ↦
      (integrableOn_log_pow_mul_exp_neg j hs).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_log_pow_mul_exp_neg j hs]
    dsimp only [h]; ring
  have hprod_eq : (fun z : ℝ ↦ dickmanGenFun z * h z) =ᶠ[𝓝 (0 : ℝ)]
      fun z : ℝ ↦ Real.exp ((-Real.eulerMascheroniConstant - Real.log s) * z) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with z (hz : -1 < z)
    have hΓne : Real.Gamma (1 + z) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    dsimp only [dickmanGenFun, h]
    field_simp [hΓne]
    rw [← Real.exp_add]; congr 1; ring
  have hcd_h : ContDiffAt ℝ k h 0 := by
    have hexp : ContDiffAt ℝ ∞ (fun z : ℝ ↦ Real.exp (-z * Real.log s)) 0 := by fun_prop
    exact (contDiffAt_real_Gamma_one_add_zero.mul hexp).of_le (by simp)
  have hleib :
      (-Real.eulerMascheroniConstant - Real.log s) ^ k =
        (Nat.factorial k : ℝ) *
          ∑ j ∈ Finset.range (k + 1),
            (dickmanConst (k - j) / (Nat.factorial j : ℝ)) * iteratedDeriv j h 0 := by
    have h1 : iteratedDeriv k (fun z : ℝ ↦ dickmanGenFun z * h z) 0 =
        (-Real.eulerMascheroniConstant - Real.log s) ^ k := by
      rw [hprod_eq.iteratedDeriv_eq k, iteratedDeriv_exp_const_mul]; simp
    have h2 : iteratedDeriv k (fun z : ℝ ↦ dickmanGenFun z * h z) 0 =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i dickmanGenFun 0 * iteratedDeriv (k - i) h 0 := by
      simpa [Pi.mul_def] using
        iteratedDeriv_mul (contDiffAt_dickmanGenFun_zero.of_le (by simp)) hcd_h
    rw [← h1, h2, ← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (k.choose (k - j) : ℝ) * (Nat.factorial (k - j) : ℝ) * (Nat.factorial j : ℝ) =
        (Nat.factorial k : ℝ) := by
      rw [Nat.choose_symm hjk, mul_right_comm]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfkj : (Nat.factorial (k - j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hD : iteratedDeriv (k - j) dickmanGenFun 0 =
        dickmanConst (k - j) * (Nat.factorial (k - j) : ℝ) := by
      rw [dickmanConst, div_mul_cancel₀ _ hfkj]
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self hjk, hD]
    have halg :
        (k.choose (k - j) : ℝ) * (dickmanConst (k - j) * (Nat.factorial (k - j) : ℝ)) =
          (Nat.factorial k : ℝ) * (dickmanConst (k - j) / (Nat.factorial j : ℝ)) := by
      field_simp [hfj]
      linear_combination dickmanConst (k - j) * hch
    rw [halg, mul_assoc]
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hint_expand, hleib]
  field_simp [hfk, hs.ne']

end Papers.arxiv_2305_00563
