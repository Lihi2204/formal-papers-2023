module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yan-Fang Li, Dongkyu Lim, and Feng Qi, "Closed-form formulas, determinantal expressions, recursive
relations, power series, and special values of several functions used in Clark--Ismail's two
conjectures", arXiv:2310.12697 (v1), https://arxiv.org/abs/2310.12697 (DOI:
10.30546/1683-6154.22.4.2023.443). Original paper copyright (c) 2023 Yan-Fang Li, Dongkyu Lim,
and Feng Qi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Core Functions and Power Series for Clark--Ismail's Two Conjectures

This module defines the auxiliary analytic functions introduced in
`main.tex` (`arXiv:2310.12697v1`) for studying Clark--Ismail's two
conjectures, and establishes their regularity, complete monotonicity of $F_1$, Bernoulli generating
series representations, Maclaurin expansions on $|v| < 2\pi$, and special derivative values at
$v = 0$.

## Main declarations

- `Papers.arxiv_2310_12697.F1`: the function $F_1(v) = \int_0^1 e^{-v u} \, \mathrm{d}u$,
  matching $\frac{1 - e^{-v}}{v}$ away from $v = 0$, together with positivity, global power series,
  analyticity, smoothness, iterated derivatives, and complete monotonicity
  (`Papers.arxiv_2310_12697.isCompletelyMonotone_F1`)
- `Papers.arxiv_2310_12697.F`: the family $F_j(v) = \frac{1 - e^{-v}}{v^j}$
- `Papers.arxiv_2310_12697.G`: the reciprocal family $G_j(v) = \frac{v^{j-1}}{F_1(v)}$ for
  $j \ge 1$ (and $(1 - e^{-v})^{-1}$ at $j = 0$), its bridge to `Bernoulli.bernoulliGenKernel`,
  convergent Bernoulli series on $|v| < 2\pi$, and iterated derivatives at $0$
- `Papers.arxiv_2310_12697.f`: $f_j(v) = G_j^{(j)}(v)$, its smoothness, analyticity, and
  Maclaurin series on $|v| < 2\pi$
- `Papers.arxiv_2310_12697.g`, `Papers.arxiv_2310_12697.gammaCoeff`:
  $g_j(v) = F_1(v)^{j+1} e^{j v} f_j(v)$ and its Maclaurin coefficients $\gamma(j, k)$
- `Papers.arxiv_2310_12697.frakG`: $\mathfrak{g}_j(v) = (e^v - 1)^{j+1} f_j(v)$ and its
  relation to $g_j$ and Maclaurin series on $|v| < 2\pi$
- `Papers.arxiv_2310_12697.iteratedDeriv_G_pred_zero`, `Papers.arxiv_2310_12697.f_zero`,
  `Papers.arxiv_2310_12697.deriv_f_zero`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_add_two_zero`: low-order special values at $v = 0$

## Source correspondence

- `main.tex` (`arXiv:2310.12697v1`), Section 1: `Papers.arxiv_2310_12697.F1`,
  `Papers.arxiv_2310_12697.F1_def`, `Papers.arxiv_2310_12697.F1_of_ne_zero`,
  `Papers.arxiv_2310_12697.F`, `Papers.arxiv_2310_12697.F_def`,
  `Papers.arxiv_2310_12697.F_one_of_ne_zero`,
  `Papers.arxiv_2310_12697.F_eq_inv_pow_mul_F1`, `Papers.arxiv_2310_12697.G`,
  `Papers.arxiv_2310_12697.G_def`, `Papers.arxiv_2310_12697.G_eq_div_F1`,
  `Papers.arxiv_2310_12697.G_of_ne_zero`, `Papers.arxiv_2310_12697.G_one_zero`,
  `Papers.arxiv_2310_12697.G_zero_of_one_lt`, `Papers.arxiv_2310_12697.f`,
  `Papers.arxiv_2310_12697.f_def`, `Papers.arxiv_2310_12697.f_eq_iteratedDeriv_div`,
  `Papers.arxiv_2310_12697.g`, `Papers.arxiv_2310_12697.g_def`,
  `Papers.arxiv_2310_12697.g_of_ne_zero`, `Papers.arxiv_2310_12697.gammaCoeff`,
  `Papers.arxiv_2310_12697.gammaCoeff_def`, `Papers.arxiv_2310_12697.frakG`,
  `Papers.arxiv_2310_12697.frakG_def`,
  `Papers.arxiv_2310_12697.frakG_eq_pow_mul_exp_mul_g`
- `main.tex` (`arXiv:2310.12697v1`), Theorem, Equations: `Papers.arxiv_2310_12697.iteratedDeriv_F1`,
  `Papers.arxiv_2310_12697.iteratedDeriv_F1_zero`,
  `Papers.arxiv_2310_12697.isCompletelyMonotone_F1`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_pred_zero`, `Papers.arxiv_2310_12697.f_zero`,
  `Papers.arxiv_2310_12697.deriv_f_zero`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_add_two_zero`
- `main.tex` (`arXiv:2310.12697v1`), Theorem, Equation:
  `Papers.arxiv_2310_12697.hasSum_G_one`, `Papers.arxiv_2310_12697.hasSum_G`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_eq_bernoulli`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_12697

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Nat NNReal

section F1Section

/-- The entire real-analytic function $F_1(v) = \int_0^1 e^{-v u} \, \mathrm{d}u$, extending
$\frac{1 - e^{-v}}{v}$ smoothly across $v = 0$. -/
noncomputable def F1 (v : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.exp (-v * u)

/-- Definitional formula for `Papers.arxiv_2310_12697.F1`. -/
theorem F1_def (v : ℝ) : F1 v = ∫ u in (0 : ℝ)..1, Real.exp (-v * u) := rfl

/-- At $v = 0$, `Papers.arxiv_2310_12697.F1` evaluates to $1$. -/
@[simp, grind =]
theorem F1_zero : F1 0 = 1 := by
  simp [F1]

/-- Away from $v = 0$, `Papers.arxiv_2310_12697.F1 v` equals $\frac{1 - e^{-v}}{v}$. -/
theorem F1_of_ne_zero {v : ℝ} (hv : v ≠ 0) : F1 v = (1 - Real.exp (-v)) / v := by
  rw [F1]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-v * t) / v) (Real.exp (-v * u)) u := fun u _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ -v * t) (-v) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (-v)
    have hexp : HasDerivAt (fun t : ℝ ↦ -Real.exp (-v * t) / v)
        (-(Real.exp (-v * u) * (-v)) / v) u :=
      (hmul.exp.neg).div_const v
    refine hexp.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

/-- For every $v \in \mathbb{R}$, $F_1(v) > 0$. -/
theorem F1_pos (v : ℝ) : 0 < F1 v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [F1_of_ne_zero hv.ne]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hv))) hv
  · simp
  · rw [F1_of_ne_zero hv.ne']
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv))) hv

/-- For every $v \in \mathbb{R}$, $F_1(v) \ne 0$. -/
theorem F1_ne_zero (v : ℝ) : F1 v ≠ 0 :=
  (F1_pos v).ne'

/-- Global convergent Maclaurin series of `Papers.arxiv_2310_12697.F1`: for every
$v \in \mathbb{R}$, $\sum_{k=0}^{\infty} \frac{(-1)^k v^k}{(k + 1)!} = F_1(v)$. -/
theorem hasSum_F1 (v : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * v ^ k / ((k + 1).factorial : ℝ)) (F1 v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [F1_zero]
    have h0 : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    refine h0.congr_fun fun k ↦ ?_
    rcases k with _ | k <;> simp
  · have hexp : HasSum (fun k : ℕ ↦ (-v) ^ k / (k.factorial : ℝ)) (Real.exp (-v)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (-v)
    have hshift :
        HasSum (fun k : ℕ ↦ (-v) ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp (-v) - 1) := by
      have hsub := (hasSum_nat_add_iff' 1).mpr hexp
      simpa using hsub
    have hdiv := (hshift.neg).div_const v
    rw [show -(Real.exp (-v) - 1) / v = F1 v from by rw [F1_of_ne_zero hv]; ring] at hdiv
    refine hdiv.congr_fun fun k ↦ ?_
    have hpow : (-v) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * v ^ (k + 1) := by rw [← mul_pow]; simp
    rw [hpow, pow_succ (-1 : ℝ) k, pow_succ v k]
    field_simp

private lemma hasFPowerSeriesOnBall_F1 :
    HasFPowerSeriesOnBall F1
      (FormalMultilinearSeries.ofScalars ℝ fun k : ℕ ↦ (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))
      0 ⊤ := by
  set c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)
  have hrad : (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    have hbound : ∀ k : ℕ, ‖FormalMultilinearSeries.ofScalars ℝ c k‖ * (r : ℝ) ^ k ≤
        (r : ℝ) ^ k / (k.factorial : ℝ) := fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hc : ‖c k‖ ≤ (k.factorial : ℝ)⁻¹ := by
        have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        simp only [c, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast, one_div]
        exact inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
      calc ‖c k‖ * (r : ℝ) ^ k ≤ (k.factorial : ℝ)⁻¹ * (r : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hc (pow_nonneg r.2 k)
        _ = (r : ℝ) ^ k / (k.factorial : ℝ) := by rw [inv_mul_eq_div]
    exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.2 k))
      hbound (Real.summable_pow_div_factorial (r : ℝ))
  refine ⟨by rw [hrad], by simp, fun {y} _ ↦ ?_⟩
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c,
    div_mul_eq_mul_div] using hasSum_F1 y

/-- For every $v \in \mathbb{R}$, `Papers.arxiv_2310_12697.F1` is real-analytic at $v$. -/
theorem analyticAt_F1 (v : ℝ) : AnalyticAt ℝ F1 v :=
  hasFPowerSeriesOnBall_F1.analyticOnNhd v (by simp)

/-- `Papers.arxiv_2310_12697.F1` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_F1 : ContDiff ℝ ∞ F1 :=
  (contDiff_iff_contDiffAt).mpr fun v ↦ (analyticAt_F1 v).contDiffAt

/-- For every $k \in \mathbb{N}$ and $v \in \mathbb{R}$, the $k$-th iterated derivative of
`Papers.arxiv_2310_12697.F1` at $v$ equals $(-1)^k \int_0^1 u^k e^{-v u} \, \mathrm{d}u$. -/
theorem iteratedDeriv_F1 (k : ℕ) (v : ℝ) :
    iteratedDeriv k F1 v = (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..1, u ^ k * Real.exp (-v * u) := by
  induction k generalizing v with
  | zero => simp [F1_def]
  | succ k ih =>
    have hfun : iteratedDeriv k F1 =
        fun t ↦ (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..1, u ^ k * Real.exp (-t * u) :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    let Fint : ℝ → ℝ → ℝ := fun t u ↦ u ^ k * Real.exp (-t * u)
    let Fint' : ℝ → ℝ → ℝ := fun t u ↦ -(u ^ (k + 1) * Real.exp (-t * u))
    have hcont : Continuous (Function.uncurry Fint) :=
      (continuous_snd.pow k).mul (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd))
    have hcont' : Continuous (Function.uncurry Fint') :=
      ((continuous_snd.pow (k + 1)).mul
        (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd))).neg
    have hderiv_int :
        HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, Fint t u)
          (∫ u in (0 : ℝ)..1, Fint' v u) v := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball v 1) (bound := fun _ ↦ Real.exp (|v| + 1))
        (Metric.ball_mem_nhds v one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
      · exact Filter.Eventually.of_forall fun t ↦
          (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      · exact (hcont'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun u hu x hx ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hu0 : 0 ≤ u := hu.1.le
        have hu1 : u ≤ 1 := hu.2
        have hxabs : |x| ≤ |v| + 1 := by
          have hdist : |x - v| < 1 := by simpa [Real.dist_eq] using hx
          linarith [abs_sub_abs_le_abs_sub x v]
        have hexp_le : Real.exp (-x * u) ≤ Real.exp (|v| + 1) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : -x * u ≤ |x| * u := by
            nlinarith [neg_le_abs x, hu0]
          have h2 : |x| * u ≤ |x| * 1 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg x)
          linarith
        have hupow_le : u ^ (k + 1) ≤ 1 := pow_le_one₀ hu0 hu1
        have hnonneg : 0 ≤ u ^ (k + 1) * Real.exp (-x * u) :=
          mul_nonneg (pow_nonneg hu0 _) (Real.exp_nonneg _)
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnonneg]
        calc u ^ (k + 1) * Real.exp (-x * u)
          _ ≤ 1 * Real.exp (|v| + 1) :=
              mul_le_mul hupow_le hexp_le (Real.exp_nonneg _) zero_le_one
          _ = Real.exp (|v| + 1) := one_mul _
      · refine Filter.Eventually.of_forall fun u _ x _ ↦ ?_
        have hmul : HasDerivAt (fun t : ℝ ↦ -t * u) (-u) x := by
          simpa using ((hasDerivAt_id x).neg.mul_const u)
        have hd : HasDerivAt (fun t : ℝ ↦ Fint t u)
            (u ^ k * (Real.exp (-x * u) * (-u))) x :=
          (hmul.exp).const_mul (u ^ k)
        refine hd.congr_deriv ?_
        dsimp [Fint']
        rw [pow_succ]
        ring
    have hscaled := (hderiv_int.const_mul ((-1 : ℝ) ^ k)).deriv
    rw [hscaled]
    simp only [Fint', intervalIntegral.integral_neg, mul_neg, neg_mul, pow_succ]
    ring

/-- For every $k \in \mathbb{N}$, $F_1^{(k)}(0) = \frac{(-1)^k}{k + 1}$. -/
theorem iteratedDeriv_F1_zero (k : ℕ) :
    iteratedDeriv k F1 0 = (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
  rw [iteratedDeriv_F1]
  simp [integral_pow, div_eq_mul_inv]

/-- For every $k \in \mathbb{N}$ and $v \in \mathbb{R}$, $(-1)^k F_1^{(k)}(v) \ge 0$. -/
theorem neg_one_pow_mul_iteratedDeriv_F1_nonneg (k : ℕ) (v : ℝ) :
    0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k F1 v := by
  rw [iteratedDeriv_F1, ← mul_assoc, ← mul_pow]
  simp only [neg_one_mul, neg_neg, one_pow, one_mul]
  exact intervalIntegral.integral_nonneg zero_le_one fun u hu ↦
    mul_nonneg (pow_nonneg hu.1 k) (Real.exp_nonneg _)

/-- `Papers.arxiv_2310_12697.F1` is completely monotone on $[0, \infty)$. -/
theorem isCompletelyMonotone_F1 : TauCeti.IsCompletelyMonotone F1 :=
  TauCeti.isCompletelyMonotone_iff_completelyMonotoneOn.mpr
    (TauCeti.CompletelyMonotoneOn.of_contDiff contDiff_F1 fun k v _ ↦
      neg_one_pow_mul_iteratedDeriv_F1_nonneg k v)

end F1Section

section FSection

/-- The function $F_j(v) = \frac{1 - e^{-v}}{v^j}$ for $j \in \mathbb{N}$ and
$v \in \mathbb{R}$ (with Lean's totalized division returning $0$ at $v = 0$ for $j \ge 1$). -/
noncomputable def F (j : ℕ) (v : ℝ) : ℝ :=
  (1 - Real.exp (-v)) / v ^ j

/-- Definitional formula for `Papers.arxiv_2310_12697.F`. -/
theorem F_def (j : ℕ) (v : ℝ) : F j v = (1 - Real.exp (-v)) / v ^ j := rfl

/-- For $v \ne 0$, `Papers.arxiv_2310_12697.F 1 v` agrees with
`Papers.arxiv_2310_12697.F1 v`. -/
theorem F_one_of_ne_zero {v : ℝ} (hv : v ≠ 0) : F 1 v = F1 v := by
  rw [F_def, pow_one, F1_of_ne_zero hv]

/-- For $j \ge 1$ and $v \ne 0$, $F_j(v) = v^{-(j - 1)} F_1(v)$. -/
theorem F_eq_inv_pow_mul_F1 {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : v ≠ 0) :
    F j v = (v ^ (j - 1))⁻¹ * F1 v := by
  rw [F_def, F1_of_ne_zero hv]
  have hpow : v ^ j = v ^ (j - 1) * v := by
    conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
  rw [hpow]
  field_simp

end FSection

section GAndBernoulliSection

/-- The reciprocal family $G_j(v)$, defined as $(1 - e^{-v})^{-1}$ when $j = 0$ and as the
smooth extension $\frac{v^{j-1}}{F_1(v)}$ (equal to $\frac{v^j}{1 - e^{-v}}$ for $v \ne 0$) when
$j \ge 1$. -/
noncomputable def G (j : ℕ) (v : ℝ) : ℝ :=
  if j = 0 then (1 - Real.exp (-v))⁻¹ else v ^ (j - 1) / F1 v

/-- Definitional formula for `Papers.arxiv_2310_12697.G`. -/
theorem G_def (j : ℕ) (v : ℝ) :
    G j v = if j = 0 then (1 - Real.exp (-v))⁻¹ else v ^ (j - 1) / F1 v := rfl

/-- For $j \ge 1$ and all $v \in \mathbb{R}$, $G_j(v) = \frac{v^{j-1}}{F_1(v)}$. -/
theorem G_eq_div_F1 {j : ℕ} (hj : 1 ≤ j) (v : ℝ) : G j v = v ^ (j - 1) / F1 v := by
  simp [G, show j ≠ 0 by omega]

/-- For $j \ge 1$ and $v \ne 0$, $G_j(v) = \frac{v^j}{1 - e^{-v}}$. -/
theorem G_of_ne_zero {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : v ≠ 0) :
    G j v = v ^ j / (1 - Real.exp (-v)) := by
  rw [G_eq_div_F1 hj, F1_of_ne_zero hv, div_div_eq_mul_div, ← pow_succ, Nat.sub_add_cancel hj]

/-- At $j = 1$ and $v = 0$, $G_1(0) = 1$. -/
@[simp, grind =]
theorem G_one_zero : G 1 0 = 1 := by
  simp [G]

/-- For $j > 1$, $G_j(0) = 0$. -/
theorem G_zero_of_one_lt {j : ℕ} (hj : 1 < j) : G j 0 = 0 := by
  rw [G_eq_div_F1 (by omega), zero_pow (by omega), zero_div]

/-- For every $j \ge 1$, `Papers.arxiv_2310_12697.G j` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_G {j : ℕ} (hj : 1 ≤ j) : ContDiff ℝ ∞ (G j) := by
  have heq : G j = fun v : ℝ ↦ v ^ (j - 1) / F1 v := funext (G_eq_div_F1 hj)
  rw [heq]
  exact (contDiff_id.pow (j - 1)).div contDiff_F1 F1_ne_zero

private lemma bernoulliGenKernel_neg_ofReal (v : ℝ) :
    Bernoulli.bernoulliGenKernel 0 (-v : ℂ) = (G 1 v : ℂ) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : (-v : ℂ) ≠ 0 := by simpa using hv
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 hnv, zero_mul, Complex.exp_zero, mul_one,
      G_of_ne_zero le_rfl hv, pow_one]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
      Complex.ofReal_neg]
    rw [← neg_div_neg_eq, neg_sub, neg_neg]

private lemma G_one_eq_re_bernoulliGenKernel (v : ℝ) :
    G 1 v = (Bernoulli.bernoulliGenKernel 0 (-v : ℂ)).re := by
  rw [bernoulliGenKernel_neg_ofReal, Complex.ofReal_re]

private lemma aeval_zero_bernoulli (l : ℕ) :
    Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli l) = (bernoulli l : ℂ) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.bernoulli_eval_zero]
  rfl

/-- Convergent Bernoulli power series for $G_1$ on $|v| < 2\pi$:
$\sum_{l=0}^{\infty} \frac{(-1)^l B_l}{l!} v^l = G_1(v)$. -/
theorem hasSum_G_one {v : ℝ} (hv : |v| < 2 * Real.pi) :
    HasSum (fun l : ℕ ↦ (-1 : ℝ) ^ l * (bernoulli l : ℝ) / (l.factorial : ℝ) * v ^ l)
      (G 1 v) := by
  have hnorm : ‖(-v : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hv
  have hC := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (0 : ℂ) hnorm
  have hre := Complex.reCLM.hasSum hC
  rw [show Complex.reCLM (Bernoulli.bernoulliGenKernel 0 (-v : ℂ)) = G 1 v from
    (G_one_eq_re_bernoulliGenKernel v).symm] at hre
  refine hre.congr_fun fun l ↦ ?_
  simp only [Complex.reCLM_apply, aeval_zero_bernoulli]
  have hcast : ((bernoulli l : ℂ) * (-v : ℂ) ^ l / (l.factorial : ℂ)) =
      (((bernoulli l : ℝ) * (-v) ^ l / (l.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re, show (-v : ℝ) ^ l = (-1 : ℝ) ^ l * v ^ l from by
    rw [← mul_pow]; simp]
  ring

/-- Convergent Bernoulli power series for $G_j$ ($j \ge 1$) on $|v| < 2\pi$:
$\sum_{l=0}^{\infty} \frac{(-1)^l B_l}{l!} v^{j - 1 + l} = G_j(v)$. -/
theorem hasSum_G {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : |v| < 2 * Real.pi) :
    HasSum (fun l : ℕ ↦ (-1 : ℝ) ^ l * (bernoulli l : ℝ) / (l.factorial : ℝ) * v ^ (j - 1 + l))
      (G j v) := by
  have hmul : G j v = v ^ (j - 1) * G 1 v := by
    rw [G_eq_div_F1 hj, G_eq_div_F1 le_rfl, Nat.sub_self, pow_zero, one_div, div_eq_mul_inv]
  rw [hmul]
  refine ((hasSum_G_one hv).mul_left (v ^ (j - 1))).congr_fun fun l ↦ ?_
  rw [pow_add]
  ring

/-- For $j \ge 1$ and $|v| < 2\pi$, `Papers.arxiv_2310_12697.G j` is real-analytic at $v$. -/
theorem analyticAt_G {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : |v| < 2 * Real.pi) :
    AnalyticAt ℝ (G j) v := by
  have hnorm : ‖(-v : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hv
  have hker : AnalyticAt ℂ (Bernoulli.bernoulliGenKernel 0) (-v : ℂ) :=
    Bernoulli.analyticAt_bernoulliGenKernel 0 hnorm
  have hre : AnalyticAt ℝ (fun t : ℝ ↦ (Bernoulli.bernoulliGenKernel 0 (-t : ℂ)).re) v := by
    have h1 : AnalyticAt ℝ (Bernoulli.bernoulliGenKernel 0) (-v : ℂ) := hker.restrictScalars
    have hneg : AnalyticAt ℝ (fun t : ℝ ↦ (-t : ℂ)) v :=
      (Complex.ofRealCLM.analyticAt v).neg
    have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ Bernoulli.bernoulliGenKernel 0 (-t : ℂ)) v :=
      by simpa only [Function.comp_def] using h1.comp_of_eq hneg rfl
    exact (Complex.reCLM.analyticAt _).comp hcomp
  have hG1 : AnalyticAt ℝ (G 1) v :=
    hre.congr (Filter.Eventually.of_forall fun t ↦ (G_one_eq_re_bernoulliGenKernel t).symm)
  have heq : G j = fun t : ℝ ↦ t ^ (j - 1) * G 1 t := by
    ext t
    rw [G_eq_div_F1 hj, G_eq_div_F1 le_rfl, Nat.sub_self, pow_zero, one_div, div_eq_mul_inv]
  rw [heq]
  exact (analyticAt_id.pow (j - 1)).mul hG1

private lemma analyticAt_G_all {j : ℕ} (hj : 1 ≤ j) (v : ℝ) : AnalyticAt ℝ (G j) v :=
  ((analyticAt_id.pow (j - 1)).div (analyticAt_F1 v) (F1_ne_zero v)).congr
    (Filter.Eventually.of_forall fun t ↦ (G_eq_div_F1 hj t).symm)

/-- Explicit formula for the $k$-th derivative of $G_j$ ($j \ge 1$) at $v = 0$ in terms of the
Bernoulli numbers. -/
theorem iteratedDeriv_G_zero_eq_bernoulli {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    iteratedDeriv k (G j) 0 =
      if k < j - 1 then 0
      else (k.factorial : ℝ) * ((-1 : ℝ) ^ (k - (j - 1)) * (bernoulli (k - (j - 1)) : ℝ) /
        ((k - (j - 1)).factorial : ℝ)) := by
  let c : ℕ → ℝ := fun m ↦
    if m < j - 1 then 0
    else (-1 : ℝ) ^ (m - (j - 1)) * (bernoulli (m - (j - 1)) : ℝ) / ((m - (j - 1)).factorial : ℝ)
  have h1 : |(1 : ℝ)| < 2 * Real.pi := by
    rw [abs_one]
    linarith [Real.pi_gt_three]
  have hs1 : Summable (fun l : ℕ ↦ c (l + (j - 1))) := by
    have hsum := (hasSum_G hj h1).summable
    refine hsum.congr fun l ↦ ?_
    have hge : ¬ (l + (j - 1) < j - 1) := by omega
    simp only [c, ite_eq_right (fun h ↦ absurd h hge), Nat.add_sub_cancel, one_pow, mul_one]
  have hs : Summable c := (summable_nat_add_iff (j - 1)).mp hs1
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    have h1le : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
      refine (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_tendsto (r := (1 : ℝ≥0))
        (l := 0) ?_
      simpa only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
        Real.norm_eq_abs, abs_zero] using hs.tendsto_atTop_zero.abs
    exact lt_of_lt_of_le one_pos h1le
  have heq : G j =ᶠ[𝓝 (0 : ℝ)] FormalMultilinearSeries.ofScalarsSum c := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
    refine Filter.eventually_of_mem hball fun y hy ↦ ?_
    have hy1 : |y| < 1 := by simpa [Real.dist_eq] using hy
    have hy2 : |y| < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hG := hasSum_G hj hy2
    have hshift : HasSum (fun l : ℕ ↦ c (l + (j - 1)) * y ^ (l + (j - 1))) (G j y) := by
      refine hG.congr_fun fun l ↦ ?_
      have hge : ¬ (l + (j - 1) < j - 1) := by omega
      rw [add_comm (j - 1) l]
      simp only [c, ite_eq_right (fun h ↦ absurd h hge), Nat.add_sub_cancel]
    have hfull : HasSum (fun m : ℕ ↦ c m * y ^ m) (G j y) := by
      refine (hasSum_nat_add_iff' (j - 1)).mp ?_
      have hzero : (∑ m ∈ Finset.range (j - 1), c m * y ^ m) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          simp [c, Finset.mem_range.mp hm]
      simpa [hzero] using hshift
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    exact hfull.tsum_eq.symm
  rw [heq.iteratedDeriv_eq k, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hrad_pos k]
  dsimp only [c]
  split_ifs <;> simp

end GAndBernoulliSection

section ComplexMaclaurinHelper

private lemma deriv_comp_ofReal_eq {g₀ : ℝ → ℝ} {G₀ : ℂ → ℂ} {t : ℝ}
    (hd : HasDerivAt (fun x : ℝ ↦ G₀ (x : ℂ)) (deriv G₀ (t : ℂ)) t)
    (heq : (fun x : ℝ ↦ G₀ (x : ℂ)) =ᶠ[𝓝 t] fun x : ℝ ↦ (g₀ x : ℂ)) :
    deriv G₀ (t : ℂ) = Complex.ofReal (deriv g₀ t) := by
  have hd' : HasDerivAt (fun x : ℝ ↦ (g₀ x : ℂ)) (deriv G₀ (t : ℂ)) t :=
    hd.congr_of_eventuallyEq heq.symm
  have hre : HasDerivAt g₀ (deriv G₀ (t : ℂ)).re t := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd'
  have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv G₀ (t : ℂ)).im t := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd'
  have him0 : (deriv G₀ (t : ℂ)).im = 0 :=
    ((hasDerivAt_const t (0 : ℝ)).unique him).symm
  exact Complex.ext hre.deriv.symm him0

private lemma iteratedDeriv_comp_ofReal_eq {f₀ : ℝ → ℝ} {F₀ : ℂ → ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F₀ (Metric.ball 0 r))
    (hagree : ∀ t : ℝ, |t| < r → F₀ (t : ℂ) = (f₀ t : ℂ)) :
    ∀ (n : ℕ) {t : ℝ}, |t| < r → iteratedDeriv n F₀ (t : ℂ) = Complex.ofReal (iteratedDeriv n f₀ t)
  | 0, t, ht => by simp [hagree t ht]
  | n + 1, t, ht => by
    have hopen : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
    have hanal : AnalyticOnNhd ℂ F₀ (Metric.ball 0 r) := hF.analyticOnNhd hopen
    have han_n : AnalyticOnNhd ℂ (iteratedDeriv n F₀) (Metric.ball 0 r) := by
      simpa only [iteratedDeriv_eq_iterate] using hanal.iterated_deriv n
    have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
    have hd_C : HasDerivAt (iteratedDeriv n F₀) (deriv (iteratedDeriv n F₀) (t : ℂ)) (t : ℂ) :=
      (han_n (t : ℂ) ht_mem).differentiableAt.hasDerivAt
    have hd_R : HasDerivAt (fun x : ℝ ↦ iteratedDeriv n F₀ (x : ℂ))
        (deriv (iteratedDeriv n F₀) (t : ℂ)) t := by
      simpa using hd_C.comp_ofReal
    have hnhds : {x : ℝ | |x| < r} ∈ 𝓝 t :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds ht
    have hev_n : (fun x : ℝ ↦ iteratedDeriv n F₀ (x : ℂ)) =ᶠ[𝓝 t]
        fun x : ℝ ↦ Complex.ofReal (iteratedDeriv n f₀ x) :=
      Filter.eventually_of_mem hnhds fun x hx ↦
        iteratedDeriv_comp_ofReal_eq hF hagree n hx
    have hderiv_eq := deriv_comp_ofReal_eq hd_R hev_n
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact hderiv_eq

private lemma hasSum_maclaurin_of_complex {f₀ : ℝ → ℝ} {F₀ : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hF : DifferentiableOn ℂ F₀ (Metric.ball 0 r))
    (hagree : ∀ t : ℝ, |t| < r → F₀ (t : ℂ) = (f₀ t : ℂ))
    {v : ℝ} (hv : |v| < r) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k f₀ 0 / (k.factorial : ℝ) * v ^ k) (f₀ v) := by
  have hv_mem : (v : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hv
  have hC := Complex.hasSum_taylorSeries_on_ball hF hv_mem
  have hre := Complex.reCLM.hasSum hC
  rw [Complex.reCLM_apply, hagree v hv, Complex.ofReal_re] at hre
  refine hre.congr_fun fun k ↦ ?_
  have h0 : iteratedDeriv k F₀ 0 = Complex.ofReal (iteratedDeriv k f₀ 0) := by
    have h0' := iteratedDeriv_comp_ofReal_eq hF hagree k (t := (0 : ℝ)) (by simpa using hr)
    rwa [Complex.ofReal_zero] at h0'
  simp only [Complex.reCLM_apply, sub_zero, smul_eq_mul, h0]
  have hcast : ((k.factorial : ℂ)⁻¹ * ((v : ℂ) ^ k * Complex.ofReal (iteratedDeriv k f₀ 0))) =
      (((k.factorial : ℝ)⁻¹ * (v ^ k * iteratedDeriv k f₀ 0) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  ring

private noncomputable def GComplex (j : ℕ) (z : ℂ) : ℂ :=
  z ^ (j - 1) * Bernoulli.bernoulliGenKernel 0 (-z)

private lemma differentiableOn_GComplex (j : ℕ) :
    DifferentiableOn ℂ (GComplex j) (Metric.ball 0 (2 * Real.pi)) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (j - 1)) (Metric.ball 0 (2 * Real.pi)) :=
    (differentiable_id.pow (j - 1)).differentiableOn
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 (-z))
      (Metric.ball 0 (2 * Real.pi)) := by
    intro z hz
    have hnorm : ‖-z‖ < 2 * Real.pi := by
      simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hz
    exact ((Bernoulli.differentiableAt_bernoulliGenKernel 0 hnorm).comp z
      differentiableAt_id.neg).differentiableWithinAt
  exact h1.mul h2

private lemma GComplex_ofReal {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    GComplex j (t : ℂ) = (G j t : ℂ) := by
  rw [GComplex, bernoulliGenKernel_neg_ofReal, G_eq_div_F1 hj, G_eq_div_F1 le_rfl,
    Nat.sub_self, pow_zero, one_div, div_eq_mul_inv]
  push_cast
  rfl

end ComplexMaclaurinHelper

section fSection

/-- The function $f_j(v) = G_j^{(j)}(v)$, equal away from $v = 0$ to
$\frac{\mathrm{d}^j}{\mathrm{d}v^j}\left(\frac{v^j}{1 - e^{-v}}\right)$ for $j \ge 1$. -/
noncomputable def f (j : ℕ) (v : ℝ) : ℝ :=
  iteratedDeriv j (G j) v

/-- Definitional formula for `Papers.arxiv_2310_12697.f`. -/
theorem f_def (j : ℕ) (v : ℝ) : f j v = iteratedDeriv j (G j) v := rfl

/-- For every $j \ge 1$, `Papers.arxiv_2310_12697.f j` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_f {j : ℕ} (hj : 1 ≤ j) : ContDiff ℝ ∞ (f j) := by
  have heq : f j = deriv^[j] (G j) := by
    ext v
    rw [f_def, iteratedDeriv_eq_iterate]
  rw [heq]
  exact (contDiff_G hj).iterate_deriv j

/-- For $j \ge 1$, the $k$-th iterated derivative of $f_j$ at $v$ equals
$G_j^{(j + k)}(v)$. -/
theorem iteratedDeriv_f {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (v : ℝ) :
    iteratedDeriv k (f j) v = iteratedDeriv (j + k) (G j) v := by
  have hG : G j = fun t : ℝ ↦ t ^ (j - 1) / F1 t := funext (G_eq_div_F1 hj)
  have hf : f j = deriv^[j] (fun t : ℝ ↦ t ^ (j - 1) / F1 t) := by
    ext t
    rw [f_def, hG, iteratedDeriv_eq_iterate]
  rw [iteratedDeriv_eq_iterate, hf, ← Function.iterate_add_apply, Nat.add_comm k j,
    ← iteratedDeriv_eq_iterate, hG]

/-- For $j \ge 1$ and $v \ne 0$, $f_j(v) = \frac{\mathrm{d}^j}{\mathrm{d}v^j}
\left(\frac{v^j}{1 - e^{-v}}\right)$. -/
theorem f_eq_iteratedDeriv_div {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : v ≠ 0) :
    f j v = iteratedDeriv j (fun t : ℝ ↦ t ^ j / (1 - Real.exp (-t))) v := by
  have hev : G j =ᶠ[𝓝 v] fun t : ℝ ↦ t ^ j / (1 - Real.exp (-t)) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hv) fun _ ht ↦ G_of_ne_zero hj ht
  rw [f_def]
  exact hev.iteratedDeriv_eq j

/-- For $j \ge 1$ and $|v| < 2\pi$, `Papers.arxiv_2310_12697.f j` is real-analytic at
$v$. -/
theorem analyticAt_f {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : |v| < 2 * Real.pi) :
    AnalyticAt ℝ (f j) v := by
  have heq : f j = deriv^[j] (G j) := by
    ext t
    rw [f_def, iteratedDeriv_eq_iterate]
  rw [heq]
  exact (analyticAt_G hj hv).iterated_deriv j

private lemma analyticAt_f_all {j : ℕ} (hj : 1 ≤ j) (v : ℝ) : AnalyticAt ℝ (f j) v := by
  have heq : f j = deriv^[j] (G j) := by
    ext t
    rw [f_def, iteratedDeriv_eq_iterate]
  rw [heq]
  exact (analyticAt_G_all hj v).iterated_deriv j

private noncomputable def fComplex (j : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv j (GComplex j) z

private lemma differentiableOn_fComplex (j : ℕ) :
    DifferentiableOn ℂ (fComplex j) (Metric.ball 0 (2 * Real.pi)) := by
  have hanal : AnalyticOnNhd ℂ (GComplex j) (Metric.ball 0 (2 * Real.pi)) :=
    (differentiableOn_GComplex j).analyticOnNhd Metric.isOpen_ball
  have hiter : AnalyticOnNhd ℂ (deriv^[j] (GComplex j)) (Metric.ball 0 (2 * Real.pi)) :=
    hanal.iterated_deriv j
  have heq : fComplex j = deriv^[j] (GComplex j) := by
    ext z
    rw [fComplex, iteratedDeriv_eq_iterate]
  rw [heq]
  exact hiter.differentiableOn

private lemma fComplex_ofReal {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    fComplex j (t : ℂ) = (f j t : ℂ) := by
  rw [fComplex, f_def]
  exact iteratedDeriv_comp_ofReal_eq (differentiableOn_GComplex j)
    (fun s _ ↦ GComplex_ofReal hj s) j ht

/-- General Maclaurin series of `Papers.arxiv_2310_12697.f j` ($j \ge 1$) on $|v| < 2\pi$:
$\sum_{i=0}^{\infty} \frac{f_j^{(i)}(0)}{i!} v^i = f_j(v)$. -/
theorem hasSum_f_bernoulli_raw {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : |v| < 2 * Real.pi) :
    HasSum (fun i : ℕ ↦ iteratedDeriv i (f j) 0 / (i.factorial : ℝ) * v ^ i) (f j v) :=
  hasSum_maclaurin_of_complex (by positivity) (differentiableOn_fComplex j)
    (fun _ ht ↦ fComplex_ofReal hj ht) hv

end fSection

section gSection

/-- The function $g_j(v) = F_1(v)^{j+1} e^{j v} f_j(v)$, extending
$\left(\frac{1 - e^{-v}}{v}\right)^{j+1} e^{j v} f_j(v)$ across $v = 0$. -/
noncomputable def g (j : ℕ) (v : ℝ) : ℝ :=
  F1 v ^ (j + 1) * Real.exp ((j : ℝ) * v) * f j v

/-- Definitional formula for `Papers.arxiv_2310_12697.g`. -/
theorem g_def (j : ℕ) (v : ℝ) : g j v = F1 v ^ (j + 1) * Real.exp ((j : ℝ) * v) * f j v := rfl

/-- Away from $v = 0$, $g_j(v) = \left(\frac{1 - e^{-v}}{v}\right)^{j+1} e^{j v} f_j(v)$. -/
theorem g_of_ne_zero (j : ℕ) {v : ℝ} (hv : v ≠ 0) :
    g j v = ((1 - Real.exp (-v)) / v) ^ (j + 1) * Real.exp ((j : ℝ) * v) * f j v := by
  rw [g_def, F1_of_ne_zero hv]

/-- For every $j \ge 1$, `Papers.arxiv_2310_12697.g j` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_g {j : ℕ} (hj : 1 ≤ j) : ContDiff ℝ ∞ (g j) := by
  have heq : g j = fun v : ℝ ↦ F1 v ^ (j + 1) * Real.exp ((j : ℝ) * v) * f j v := rfl
  rw [heq]
  exact (((contDiff_F1.pow (j + 1)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).mul (contDiff_f hj)

/-- For every $j \ge 1$ and $v \in \mathbb{R}$, `Papers.arxiv_2310_12697.g j` is
real-analytic at $v$. -/
theorem analyticAt_g {j : ℕ} (hj : 1 ≤ j) (v : ℝ) : AnalyticAt ℝ (g j) v := by
  have heq : g j = fun t : ℝ ↦ F1 t ^ (j + 1) * Real.exp ((j : ℝ) * t) * f j t := rfl
  rw [heq]
  have hexp : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp ((j : ℝ) * t)) v :=
    analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  exact (((analyticAt_F1 v).pow (j + 1)).mul hexp).mul (analyticAt_f_all hj v)

/-- The Maclaurin series coefficients $\gamma(j, k) = \frac{g_j^{(k)}(0)}{k!}$ appearing in
Clark--Ismail's second conjecture. -/
noncomputable def gammaCoeff (j k : ℕ) : ℝ :=
  iteratedDeriv k (g j) 0 / (k.factorial : ℝ)

/-- Definitional formula for `Papers.arxiv_2310_12697.gammaCoeff`. -/
theorem gammaCoeff_def (j k : ℕ) :
    gammaCoeff j k = iteratedDeriv k (g j) 0 / (k.factorial : ℝ) := rfl

private noncomputable def gComplex (j : ℕ) (z : ℂ) : ℂ :=
  (dslope Complex.exp 0 (-z)) ^ (j + 1) * Complex.exp ((j : ℂ) * z) * fComplex j z

private lemma differentiableOn_gComplex (j : ℕ) :
    DifferentiableOn ℂ (gComplex j) (Metric.ball 0 (2 * Real.pi)) := by
  have hds : Differentiable ℂ (fun z : ℂ ↦ dslope Complex.exp 0 (-z)) := by
    have hd : Differentiable ℂ (dslope Complex.exp 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_exp.differentiableOn)
    exact hd.comp differentiable_id.neg
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (dslope Complex.exp 0 (-z)) ^ (j + 1))
      (Metric.ball 0 (2 * Real.pi)) :=
    (hds.pow (j + 1)).differentiableOn
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp ((j : ℂ) * z))
      (Metric.ball 0 (2 * Real.pi)) :=
    ((differentiable_id.const_mul (j : ℂ)).cexp).differentiableOn
  exact (h1.mul h2).mul (differentiableOn_fComplex j)

private lemma dslope_exp_neg_ofReal (t : ℝ) :
    dslope Complex.exp 0 (-t : ℂ) = (F1 t : ℂ) := by
  by_cases ht : t = 0
  · subst ht; simp [dslope_same, Complex.deriv_exp]
  · have hnt : (-t : ℂ) ≠ 0 := by simpa using ht
    rw [dslope_of_ne _ hnt, slope_def_field, sub_zero, Complex.exp_zero, F1_of_ne_zero ht]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
      Complex.ofReal_neg]
    rw [← neg_div_neg_eq, neg_sub, neg_neg]

private lemma gComplex_ofReal {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    gComplex j (t : ℂ) = (g j t : ℂ) := by
  rw [gComplex, g_def, dslope_exp_neg_ofReal, fComplex_ofReal hj ht,
    show ((j : ℂ) * (t : ℂ)) = (((j : ℝ) * t : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp]
  push_cast
  rfl

/-- Convergent Maclaurin series of `Papers.arxiv_2310_12697.g j` ($j \ge 1$) on
$|v| < 2\pi$: $\sum_{k=0}^{\infty} \gamma(j, k) v^k = g_j(v)$. -/
theorem hasSum_g {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : |v| < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ gammaCoeff j k * v ^ k) (g j v) := by
  simpa only [gammaCoeff_def] using
    hasSum_maclaurin_of_complex (by positivity) (differentiableOn_gComplex j)
      (fun _ ht ↦ gComplex_ofReal hj ht) hv

end gSection

section frakGSection

/-- The auxiliary function $\mathfrak{g}_j(v) = (e^v - 1)^{j+1} f_j(v)$. -/
noncomputable def frakG (j : ℕ) (v : ℝ) : ℝ :=
  (Real.exp v - 1) ^ (j + 1) * f j v

/-- Definitional formula for `Papers.arxiv_2310_12697.frakG`. -/
theorem frakG_def (j : ℕ) (v : ℝ) :
    frakG j v = (Real.exp v - 1) ^ (j + 1) * f j v := rfl

/-- For every $j \ge 1$, `Papers.arxiv_2310_12697.frakG j` is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_frakG {j : ℕ} (hj : 1 ≤ j) : ContDiff ℝ ∞ (frakG j) := by
  have heq : frakG j = fun v : ℝ ↦ (Real.exp v - 1) ^ (j + 1) * f j v := rfl
  rw [heq]
  exact ((Real.contDiff_exp.sub contDiff_const).pow (j + 1)).mul (contDiff_f hj)

/-- For every $j \ge 1$ and $v \in \mathbb{R}$, `Papers.arxiv_2310_12697.frakG j` is
real-analytic at $v$. -/
theorem analyticAt_frakG {j : ℕ} (hj : 1 ≤ j) (v : ℝ) : AnalyticAt ℝ (frakG j) v := by
  have heq : frakG j = fun t : ℝ ↦ (Real.exp t - 1) ^ (j + 1) * f j t := rfl
  rw [heq]
  exact ((analyticAt_rexp.sub analyticAt_const).pow (j + 1)).mul (analyticAt_f_all hj v)

/-- For every $j \ge 1$ and $v \in \mathbb{R}$, $\mathfrak{g}_j(v) = v^{j+1} e^v g_j(v)$. -/
theorem frakG_eq_pow_mul_exp_mul_g {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    frakG j v = v ^ (j + 1) * Real.exp v * g j v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [frakG_def, g_def, zero_pow (Nat.succ_ne_zero j)]
  · rw [frakG_def, g_of_ne_zero j hv, f_eq_iteratedDeriv_div hj hv]
    have hexp_mul : Real.exp v * Real.exp ((j : ℝ) * v) = Real.exp v ^ (j + 1) := by
      rw [← Real.exp_add, show v + (j : ℝ) * v = ((j + 1 : ℕ) : ℝ) * v by push_cast; ring,
        Real.exp_nat_mul]
    have hfactor : Real.exp v * (1 - Real.exp (-v)) = Real.exp v - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    set fjv : ℝ := iteratedDeriv j (fun t : ℝ ↦ t ^ j / (1 - Real.exp (-t))) v
    calc (Real.exp v - 1) ^ (j + 1) * fjv
      _ = (Real.exp v * (1 - Real.exp (-v))) ^ (j + 1) * fjv := by rw [hfactor]
      _ = Real.exp v ^ (j + 1) * (v ^ (j + 1) * ((1 - Real.exp (-v)) / v) ^ (j + 1)) * fjv := by
          rw [mul_pow, div_pow, mul_div_cancel₀ _ (pow_ne_zero (j + 1) hv)]
      _ = v ^ (j + 1) * (Real.exp v * Real.exp ((j : ℝ) * v)) *
            ((1 - Real.exp (-v)) / v) ^ (j + 1) * fjv := by
          rw [hexp_mul]; ring
      _ = v ^ (j + 1) * Real.exp v *
            (((1 - Real.exp (-v)) / v) ^ (j + 1) * Real.exp ((j : ℝ) * v) * fjv) := by
          ring

private noncomputable def frakGComplex (j : ℕ) (z : ℂ) : ℂ :=
  (Complex.exp z - 1) ^ (j + 1) * fComplex j z

private lemma differentiableOn_frakGComplex (j : ℕ) :
    DifferentiableOn ℂ (frakGComplex j) (Metric.ball 0 (2 * Real.pi)) :=
  (((Complex.differentiable_exp.sub (differentiable_const 1)).pow (j + 1)).differentiableOn).mul
    (differentiableOn_fComplex j)

private lemma frakGComplex_ofReal {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    frakGComplex j (t : ℂ) = (frakG j t : ℂ) := by
  rw [frakGComplex, frakG_def, fComplex_ofReal hj ht, ← Complex.ofReal_exp]
  push_cast
  rfl

/-- Convergent Maclaurin series of `Papers.arxiv_2310_12697.frakG j` ($j \ge 1$) on
$|v| < 2\pi$: $\sum_{k=0}^{\infty} \frac{\mathfrak{g}_j^{(k)}(0)}{k!} v^k = \mathfrak{g}_j(v)$. -/
theorem hasSum_frakG_maclaurin {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : |v| < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k (frakG j) 0 / (k.factorial : ℝ) * v ^ k)
      (frakG j v) :=
  hasSum_maclaurin_of_complex (by positivity) (differentiableOn_frakGComplex j)
    (fun _ ht ↦ frakGComplex_ofReal hj ht) hv

end frakGSection

section SpecialValuesSection

/-- For every $j \ge 1$, $G_j^{(j - 1)}(0) = (j - 1)!$. -/
theorem iteratedDeriv_G_pred_zero {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv (j - 1) (G j) 0 = ((j - 1).factorial : ℝ) := by
  rw [iteratedDeriv_G_zero_eq_bernoulli hj (j - 1)]
  simp [bernoulli_zero]

/-- For every $j \ge 1$, $f_j(0) = \frac{j!}{2}$. -/
theorem f_zero {j : ℕ} (hj : 1 ≤ j) : f j 0 = (j.factorial : ℝ) / 2 := by
  rw [f_def, iteratedDeriv_G_zero_eq_bernoulli hj j]
  have hnot : ¬ (j < j - 1) := by omega
  have hsub : j - (j - 1) = 1 := by omega
  rw [ite_eq_right (fun h ↦ absurd h hnot), hsub, pow_one, Nat.factorial_one, bernoulli_one]
  norm_num
  ring

/-- For every $j \ge 1$, $f_j'(0) = \frac{(j + 1)!}{12}$. -/
theorem deriv_f_zero {j : ℕ} (hj : 1 ≤ j) :
    deriv (f j) 0 = ((j + 1).factorial : ℝ) / 12 := by
  rw [← iteratedDeriv_one, iteratedDeriv_f hj 1 0, iteratedDeriv_G_zero_eq_bernoulli hj (j + 1)]
  have hnot : ¬ (j + 1 < j - 1) := by omega
  have hsub : j + 1 - (j - 1) = 2 := by omega
  rw [ite_eq_right (fun h ↦ absurd h hnot), hsub, Nat.factorial_two, bernoulli_two]
  norm_num
  ring

/-- For every $j \ge 1$, $G_j^{(j + 2)}(0) = 0$. -/
theorem iteratedDeriv_G_add_two_zero {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv (j + 2) (G j) 0 = 0 := by
  rw [iteratedDeriv_G_zero_eq_bernoulli hj (j + 2)]
  have hnot : ¬ (j + 2 < j - 1) := by omega
  have hsub : j + 2 - (j - 1) = 3 := by omega
  rw [ite_eq_right (fun h ↦ absurd h hnot), hsub,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)]
  norm_num

end SpecialValuesSection

end Papers.arxiv_2310_12697
