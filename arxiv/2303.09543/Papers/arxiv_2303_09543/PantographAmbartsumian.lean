module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Rajmane, Jayvant Patade, M. T.
   Gophane, "Existence and Uniqueness Theorems for Differential Equations with Proportional
   Delay", arXiv:2303.09543, https://arxiv.org/abs/2303.09543. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Series Solutions and Asymptotic Stability for the Pantograph and Ambartsumian Equations

This module formalizes the power-series solutions, successive-approximation recurrences,
exponential comparison bounds, and asymptotic stability theory for the scalar pantograph
equation and the Ambartsumian delay differential equation.

## Main declarations

- `pantographCoeff`, `pantographPartialSum`, `pantographSeries`: product coefficients,
  Picard partial sums, and power-series solution for $y'(t) = a y(t) + b y(q t)$, $y(0) = 1$.
- `pantographPartialSum_eq_approx`: exact identity between the partial sums and Picard
  iterates $\phi_k(t) = 1 + \int_0^t (a \phi_{k-1}(x) + b \phi_{k-1}(q x))\,dx$.
- `summable_norm_pantographTerm`, `summable_pantographSeries`,
  `tendstoUniformlyOn_pantographPartialSum`, `hasDerivAt_pantographSeries`,
  `pantographSeries_integral_eq`: entire absolute convergence, uniform convergence on compact
  intervals, and exact differential and Volterra integral equation verification for `0 < q < 1`.
- `exp_le_pantographSeries_le_exp`, `pantographSeries_le_exp_add_three`,
  `counterexample_pantographSeries_upper_neg_c`: exponential sandwich
  $e^{a t} \le y(t) \le e^{(a + b) t}$ for $a, b, t \ge 0$, the corrected upper bound
  $e^{(a + b + c) t}$ for $c \ge 0$, and a counterexample for $c < 0$.
- `counterexample_pantograph_asymp_of_add_neg`, `pantograph_norm_le_init_of_add_abs_lt_zero`,
  `pantograph_tendsto_zero_of_add_abs_lt_zero`, `pantograph_asympStable_of_add_abs_lt_zero`:
  counterexample showing $a + b < 0$ is insufficient for stability, together with the corrected
  bound $|y(t)| \le |y(0)|$, asymptotic decay $\lim_{t \to \infty} y(t) = 0$, and explicit
  Lyapunov-plus-attractivity stability under $a + |b| < 0$.
- `ambartsumianCoeff`, `ambartsumianPartialSum`, `ambartsumianSeries`,
  `ambartsumianPartialSum_eq_approx`, `summable_norm_ambartsumianTerm`,
  `summable_ambartsumianSeries`, `tendstoUniformlyOn_ambartsumianPartialSum`,
  `hasDerivAt_ambartsumianSeries`, `ambartsumianSeries_integral_eq`,
  `ambartsumian_norm_le_init_of_one_lt`, `ambartsumian_tendsto_zero_of_one_lt`,
  `ambartsumian_asympStable_of_one_lt`: Picard approximations, entire and locally uniform
  convergence, exact differential and Volterra integral solution property, and global asymptotic
  stability for $y'(t) = -y(t) + \frac{1}{q} y(t / q)$ with $q > 1$.

## Source correspondence

Formalizes Section 6 and Subsection 6.1 of `Manuscript.tex`
(`arXiv:2303.09543v1`):
- Equations `(14)`–`(17)`: `pantographCoeff`, `pantographPartialSum`, `pantographSeries`,
  `pantographSeries_integral_eq`, `pantographPartialSum_eq_approx`.
- Theorem 6 and Corollary 7: `summable_norm_pantographTerm`, `summable_pantographSeries`,
  `tendstoUniformlyOn_pantographPartialSum`, `hasDerivAt_pantographSeries`.
- Theorem 8: `exp_le_pantographSeries_le_exp`, `pantographSeries_le_exp_add_three`,
  `counterexample_pantographSeries_upper_neg_c`.
- Theorem 9: `counterexample_pantograph_asymp_of_add_neg`,
  `pantograph_norm_le_init_of_add_abs_lt_zero`, `pantograph_tendsto_zero_of_add_abs_lt_zero`,
  `pantograph_asympStable_of_add_abs_lt_zero`.
- Subsection 6.1, Equations `(a1)`–`(a5)`, Theorem 10, Corollary 11, and Theorem 12:
  `ambartsumianCoeff`, `ambartsumianPartialSum`, `ambartsumianSeries`,
  `ambartsumianPartialSum_eq_approx`, `summable_norm_ambartsumianTerm`,
  `summable_ambartsumianSeries`, `tendstoUniformlyOn_ambartsumianPartialSum`,
  `hasDerivAt_ambartsumianSeries`, `ambartsumianSeries_integral_eq`,
  `ambartsumian_norm_le_init_of_one_lt`, `ambartsumian_tendsto_zero_of_one_lt`,
  `ambartsumian_asympStable_of_one_lt`.

## Formalization Notes

1. In Section 6 (Theorem 8), the upper bound $y(t) \le e^{(a + b + c) t}$ for $0 \le t < \infty$
omits
   the nonnegativity condition $c \ge 0$. For $a = 1, b = 0, q = 1/2, t = 1, c = -1$, we have
   $y(1) = e > 1 = e^{(a + b + c) t}$ (`counterexample_pantographSeries_upper_neg_c`). The sharp
   bound without auxiliary parameters is $e^{a t} \le y(t) \le e^{(a + b) t}$
   (`exp_le_pantographSeries_le_exp`), and $y(t) \le e^{(a + b + c) t}$ holds whenever $c \ge 0$
   (`pantographSeries_le_exp_add_three`).
2. In Section 6 (Theorem 9), the asymptotic stability condition $a + b < 0$ is too weak when $a
> 0$ and
   $b < -a$, because differentiating $u(t) = \max_{0 \le x \le t} y^2(x)$ does not yield
   $\frac{1}{2} u'(t) = y(t) y'(t)$ at interior maxima and $b y(t) y(q t)$ need not be bounded
   above by $b u(t)$ when $b < 0$. For $a = 1, b = -2, q = 1/2$, we have $a + b = -1 < 0$,
   yet $y(t) = \delta(1 - t)$ is an exact solution with $|y(t)| \to \infty$ for every
   $\delta \ne 0$ (`counterexample_pantograph_asymp_of_add_neg`). Under the sharp condition
   $a + |b| < 0$, every solution satisfies $|y(t)| \le |y(0)|$ and $\lim_{t \to \infty} y(t) = 0$
   (`pantograph_norm_le_init_of_add_abs_lt_zero`, `pantograph_tendsto_zero_of_add_abs_lt_zero`).
-/

namespace Papers.arxiv_2303_09543

public section

open scoped Topology Interval
open Filter Set

/-! ### 1. Pantograph Power Series and Successive Approximations -/

/-- The $m$-th product coefficient $\prod_{j=0}^{m-1} (a + b q^j)$ of the pantograph series. -/
@[nolint defsWithUnderscore]
def pantographCoeff (a b q : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (a + b * q ^ j)

@[simp]
lemma pantographCoeff_zero (a b q : ℝ) : pantographCoeff a b q 0 = 1 := by
  simp [pantographCoeff]

@[simp]
lemma pantographCoeff_succ (a b q : ℝ) (m : ℕ) :
    pantographCoeff a b q (m + 1) = pantographCoeff a b q m * (a + b * q ^ m) := by
  simp [pantographCoeff, Finset.prod_range_succ]

/-- The $k$-th partial sum $\sum_{m=0}^{k} \frac{t^m}{m!} \prod_{j=0}^{m-1} (a + b q^j)$ of the
pantograph power series. -/
@[nolint defsWithUnderscore]
noncomputable def pantographPartialSum (a b q : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), pantographCoeff a b q m * t ^ m / (m.factorial : ℝ)

@[simp]
lemma pantographPartialSum_zero (a b q t : ℝ) : pantographPartialSum a b q 0 t = 1 := by
  simp [pantographPartialSum]

/-- The power-series solution $\sum_{m=0}^{\infty} \frac{t^m}{m!} \prod_{j=0}^{m-1} (a + b q^j)$
of the scalar pantograph equation $y'(t) = a y(t) + b y(q t)$ with $y(0) = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def pantographSeries (a b q t : ℝ) : ℝ :=
  ∑' m : ℕ, pantographCoeff a b q m * t ^ m / (m.factorial : ℝ)

private lemma pantographTerm_zero_at_zero (a b q : ℝ) (m : ℕ) (hm : m ≠ 0) :
    pantographCoeff a b q m * (0 : ℝ) ^ m / (m.factorial : ℝ) = 0 := by
  simp [zero_pow hm]

/-- Evaluating the pantograph power series at $t = 0$ yields $1$. -/
@[simp]
lemma pantographSeries_zero (a b q : ℝ) : pantographSeries a b q 0 = 1 := by
  unfold pantographSeries
  rw [tsum_eq_single 0 (pantographTerm_zero_at_zero a b q)]
  simp

private lemma integral_pow_zero_right (m : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, x ^ m = t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ x ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
    (fun x _ ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
        simpa using (hasDerivAt_id x).fun_pow (m + 1)
      convert hp.div_const ((m + 1 : ℕ) : ℝ) using 1
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp)
    ((continuous_pow m).intervalIntegrable 0 t)
  have hzero : (0 : ℝ) ^ (m + 1) = 0 := zero_pow (Nat.succ_ne_zero m)
  rw [hftc, hzero, zero_div, sub_zero]

private lemma integral_pantographTerm (a b q t : ℝ) (m : ℕ) :
    ∫ x in (0 : ℝ)..t,
      (a * (pantographCoeff a b q m * x ^ m / (m.factorial : ℝ)) +
        b * (pantographCoeff a b q m * (q * x) ^ m / (m.factorial : ℝ))) =
    pantographCoeff a b q (m + 1) * t ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hintegrand :
      (fun x : ℝ ↦
        a * (pantographCoeff a b q m * x ^ m / (m.factorial : ℝ)) +
          b * (pantographCoeff a b q m * (q * x) ^ m / (m.factorial : ℝ))) =
      fun x : ℝ ↦
        (pantographCoeff a b q (m + 1) / (m.factorial : ℝ)) * x ^ m := by
    ext x
    rw [pantographCoeff_succ, mul_pow]
    ring
  rw [hintegrand, intervalIntegral.integral_const_mul, integral_pow_zero_right,
    Nat.factorial_succ, Nat.cast_mul]
  field_simp

private lemma integral_sum_range_continuous (f : ℕ → ℝ → ℝ)
    (hf : ∀ m : ℕ, Continuous (f m)) (n : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, ∑ m ∈ Finset.range n, f m x =
      ∑ m ∈ Finset.range n, ∫ x in (0 : ℝ)..t, f m x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
      ((hf n).intervalIntegrable 0 t), ih]

/-- The partial sums `pantographPartialSum a b q k` coincide with the Picard successive
approximations starting at $\phi_0(t) = 1$ and iterating
$\phi_{k+1}(t) = 1 + \int_0^t (a \phi_k(x) + b \phi_k(q x))\,dx$. -/
theorem pantographPartialSum_eq_approx (a b q : ℝ) (k : ℕ) (t : ℝ) :
    pantographPartialSum a b q (k + 1) t =
      1 + ∫ x in (0 : ℝ)..t,
        (a * pantographPartialSum a b q k x + b * pantographPartialSum a b q k (q * x)) := by
  have hsum :
      (fun x : ℝ ↦
        a * pantographPartialSum a b q k x + b * pantographPartialSum a b q k (q * x)) =
      fun x : ℝ ↦
        ∑ m ∈ Finset.range (k + 1),
          (a * (pantographCoeff a b q m * x ^ m / (m.factorial : ℝ)) +
            b * (pantographCoeff a b q m * (q * x) ^ m / (m.factorial : ℝ))) := by
    ext x
    simp only [pantographPartialSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum, integral_sum_range_continuous _ (fun m ↦ by fun_prop) (k + 1) t]
  simp_rw [integral_pantographTerm]
  unfold pantographPartialSum
  rw [Finset.sum_range_succ', pantographCoeff_zero]
  simp [add_comm]

/-! ### 2. Entire Convergence, Uniform Convergence, and Exact Pantograph Solution -/

private lemma abs_pantographCoeff_le {a b q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    |pantographCoeff a b q m| ≤ (|a| + |b|) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pantographCoeff_succ, abs_mul, pow_succ]
    refine mul_le_mul ih ?_ (abs_nonneg _) (pow_nonneg (by positivity) m)
    have hqpow : |q ^ m| ≤ 1 := by
      rw [abs_of_pos (pow_pos hq0 m)]
      exact pow_le_one₀ hq0.le hq1.le
    calc
      |a + b * q ^ m| ≤ |a| + |b * q ^ m| := abs_add_le a (b * q ^ m)
      _ = |a| + |b| * |q ^ m| := by rw [abs_mul]
      _ ≤ |a| + |b| * 1 := by gcongr
      _ = |a| + |b| := by rw [mul_one |b|]

private lemma norm_pantographTerm_le {a b q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {R t : ℝ} (ht : |t| ≤ R) (m : ℕ) :
    ‖pantographCoeff a b q m * t ^ m / (m.factorial : ℝ)‖ ≤
      ((|a| + |b|) * R) ^ m / (m.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have h1 : |pantographCoeff a b q m| * |t| ^ m ≤ (|a| + |b|) ^ m * R ^ m :=
    mul_le_mul (abs_pantographCoeff_le hq0 hq1 m)
      (pow_le_pow_left₀ (abs_nonneg t) ht m) (pow_nonneg (abs_nonneg t) m)
      (pow_nonneg (by positivity) m)
  rw [mul_pow]
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)

/-- For $0 < q < 1$, the pantograph power series is absolutely convergent at every
$t \in \mathbb{R}$. -/
theorem summable_norm_pantographTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b t : ℝ) :
    Summable fun m : ℕ ↦ ‖pantographCoeff a b q m * t ^ m / (m.factorial : ℝ)‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_pantographTerm_le hq0 hq1 le_rfl m) ?_
  exact Real.summable_pow_div_factorial ((|a| + |b|) * |t|)

/-- For $0 < q < 1$, the pantograph power series converges for all $t \in \mathbb{R}$. -/
theorem summable_pantographSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b t : ℝ) :
    Summable fun m : ℕ ↦ pantographCoeff a b q m * t ^ m / (m.factorial : ℝ) :=
  (summable_norm_pantographTerm hq0 hq1 a b t).of_norm

/-- For $0 < q < 1$, the partial sums of the pantograph power series converge uniformly on every
compact interval $[A, B] \subset \mathbb{R}$. -/
theorem tendstoUniformlyOn_pantographPartialSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a b A B : ℝ) :
    TendstoUniformlyOn (fun k t ↦ pantographPartialSum a b q k t)
      (pantographSeries a b q) atTop (Icc A B) := by
  let R : ℝ := max |A| |B|
  have hbound : ∀ (m : ℕ) (t : ℝ), t ∈ Icc A B →
      ‖pantographCoeff a b q m * t ^ m / (m.factorial : ℝ)‖ ≤
        ((|a| + |b|) * R) ^ m / (m.factorial : ℝ) := by
    intro m t ht
    refine norm_pantographTerm_le hq0 hq1 ?_ m
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -R ≤ -|A| := neg_le_neg (le_max_left _ _)
      have h2 : -|A| ≤ A := neg_abs_le A
      linarith [ht.1]
    · exact ht.2.trans ((le_abs_self B).trans (le_max_right _ _))
  have hunif := tendstoUniformlyOn_tsum_nat
    (Real.summable_pow_div_factorial ((|a| + |b|) * R)) hbound
  intro u hu
  exact (tendsto_add_atTop_nat 1).eventually (hunif u hu)

private noncomputable def pantographDerivTerm (a b q : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, t => pantographCoeff a b q (m + 1) * t ^ m / (m.factorial : ℝ)

private lemma hasDerivAt_pantographTerm (a b q : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ pantographCoeff a b q n * z ^ n / (n.factorial : ℝ))
      (pantographDerivTerm a b q n t) t := by
  cases n with
  | zero =>
    simpa [pantographDerivTerm] using hasDerivAt_const t (1 : ℝ)
  | succ m =>
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
      simpa using (hasDerivAt_id t).fun_pow (m + 1)
    have hmul := (hpow.const_mul (pantographCoeff a b q (m + 1))).div_const
      (((m + 1).factorial : ℝ))
    convert hmul using 1
    simp only [pantographDerivTerm, Nat.factorial_succ, Nat.cast_mul]
    field_simp

/-- For $0 < q < 1$, the pantograph power series is differentiable everywhere on $\mathbb{R}$ and
solves $y'(t) = a y(t) + b y(q t)$ with $y(0) = 1$. -/
theorem hasDerivAt_pantographSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b t : ℝ) :
    HasDerivAt (pantographSeries a b q)
      (a * pantographSeries a b q t + b * pantographSeries a b q (q * t)) t := by
  let R : ℝ := |t| + 1
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => (|a| + |b|) * (((|a| + |b|) * R) ^ m / (m.factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial ((|a| + |b|) * R)).mul_left (|a| + |b|)
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      ‖pantographDerivTerm a b q n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [pantographDerivTerm, u]
    | succ m =>
      have hyR : |y| ≤ R := by
        simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
      simp only [pantographDerivTerm, u, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
        Nat.abs_cast, pantographCoeff_succ]
      have hqpow : |q ^ m| ≤ 1 := by
        rw [abs_of_pos (pow_pos hq0 m)]
        exact pow_le_one₀ hq0.le hq1.le
      have habm : |a + b * q ^ m| ≤ |a| + |b| := by
        calc
          |a + b * q ^ m| ≤ |a| + |b * q ^ m| := abs_add_le a (b * q ^ m)
          _ = |a| + |b| * |q ^ m| := by rw [abs_mul]
          _ ≤ |a| + |b| * 1 := by gcongr
          _ = |a| + |b| := by rw [mul_one |b|]
      have hnum : |pantographCoeff a b q m| * |a + b * q ^ m| * |y| ^ m ≤
          (|a| + |b|) * ((|a| + |b|) * R) ^ m := by
        rw [mul_pow]
        calc
          |pantographCoeff a b q m| * |a + b * q ^ m| * |y| ^ m
            ≤ (|a| + |b|) ^ m * (|a| + |b|) * R ^ m := by
              refine mul_le_mul (mul_le_mul (abs_pantographCoeff_le hq0 hq1 m) habm
                (abs_nonneg _) (pow_nonneg (by positivity) m))
                (pow_le_pow_left₀ (abs_nonneg y) hyR m) (pow_nonneg (abs_nonneg y) m)
                (by positivity)
          _ = (|a| + |b|) * ((|a| + |b|) ^ m * R ^ m) := by ring
      calc
        |pantographCoeff a b q m| * |a + b * q ^ m| * |y| ^ m / (m.factorial : ℝ)
          ≤ (|a| + |b|) * ((|a| + |b|) * R) ^ m / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
        _ = (|a| + |b|) * (((|a| + |b|) * R) ^ m / (m.factorial : ℝ)) := by ring
  have hRpos : 0 < R := by positivity
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun n y _ ↦ hasDerivAt_pantographTerm a b q n y) hg'
    (Metric.mem_ball_self hRpos)
    (summable_pantographSeries hq0 hq1 a b 0)
    (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      linarith)
  unfold pantographSeries
  convert hderiv using 1
  have hsum_deriv : Summable (fun n : ℕ ↦ pantographDerivTerm a b q n t) :=
    Summable.of_norm_bounded hu fun n ↦ hg' n t (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      linarith)
  rw [hsum_deriv.tsum_eq_zero_add]
  simp only [pantographDerivTerm, zero_add]
  have hsplit :
      (fun m : ℕ ↦ pantographCoeff a b q (m + 1) * t ^ m / (m.factorial : ℝ)) =
      fun m : ℕ ↦
        a * (pantographCoeff a b q m * t ^ m / (m.factorial : ℝ)) +
          b * (pantographCoeff a b q m * (q * t) ^ m / (m.factorial : ℝ)) := by
    ext m
    rw [pantographCoeff_succ, mul_pow]
    ring
  rw [hsplit, Summable.tsum_add
    ((summable_pantographSeries hq0 hq1 a b t).mul_left a)
    ((summable_pantographSeries hq0 hq1 a b (q * t)).mul_left b),
    tsum_mul_left, tsum_mul_left]

/-- For $0 < q < 1$, the pantograph power series satisfies the Volterra integral equation
$y(t) = 1 + \int_0^t (a y(x) + b y(q x))\,dx$ for all $t \in \mathbb{R}$. -/
theorem pantographSeries_integral_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b t : ℝ) :
    pantographSeries a b q t =
      1 + ∫ x in (0 : ℝ)..t,
        (a * pantographSeries a b q x + b * pantographSeries a b q (q * x)) := by
  have hcont : Continuous (pantographSeries a b q) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_pantographSeries hq0 hq1 a b x).continuousAt
  have hint :
      IntervalIntegrable
        (fun x : ℝ ↦ a * pantographSeries a b q x + b * pantographSeries a b q (q * x))
        MeasureTheory.volume 0 t :=
    ((continuous_const.mul hcont).add
      (continuous_const.mul (hcont.comp (continuous_const.mul continuous_id)))).intervalIntegrable
      0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := pantographSeries a b q)
    (fun x _ ↦ hasDerivAt_pantographSeries hq0 hq1 a b x)
    hint
  rw [pantographSeries_zero] at hftc
  linarith

/-! ### 3. Exponential Sandwich and Upper-Bound Counterexample -/

private lemma pantographCoeff_bounds_of_nonneg {a b q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    a ^ m ≤ pantographCoeff a b q m ∧ pantographCoeff a b q m ≤ (a + b) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pantographCoeff_succ, pow_succ, pow_succ]
    refine ⟨mul_le_mul ih.1 (by linarith [mul_nonneg hb (pow_nonneg hq0.le m)])
        ha ((pow_nonneg ha m).trans ih.1),
      mul_le_mul ih.2 ?_ (by positivity) (by positivity)⟩
    have : b * q ^ m ≤ b * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) hb
    linarith

/-- For $0 < q < 1$, $a, b \ge 0$, and $t \ge 0$, the pantograph series satisfies the exponential
sandwich $e^{a t} \le y(t) \le e^{(a + b) t}$. -/
theorem exp_le_pantographSeries_le_exp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Real.exp (a * t) ≤ pantographSeries a b q t ∧
      pantographSeries a b q t ≤ Real.exp ((a + b) * t) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  refine ⟨Summable.tsum_le_tsum (fun m ↦ ?_)
      (Real.summable_pow_div_factorial (a * t))
      (summable_pantographSeries hq0 hq1 a b t),
    Summable.tsum_le_tsum (fun m ↦ ?_)
      (summable_pantographSeries hq0 hq1 a b t)
      (Real.summable_pow_div_factorial ((a + b) * t))⟩
  · rw [mul_pow]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (pantographCoeff_bounds_of_nonneg hq0 hq1 ha hb m).1
      (pow_nonneg ht m)
  · rw [mul_pow]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (pantographCoeff_bounds_of_nonneg hq0 hq1 ha hb m).2
      (pow_nonneg ht m)

/-- For $0 < q < 1$ and $a, b, c, t \ge 0$, the pantograph series satisfies
$y(t) \le e^{(a + b + c) t}$. -/
theorem pantographSeries_le_exp_add_three {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    pantographSeries a b q t ≤ Real.exp ((a + b + c) * t) := by
  refine (exp_le_pantographSeries_le_exp hq0 hq1 ha hb ht).2.trans ?_
  rw [Real.exp_le_exp]
  nlinarith

/-- Counterexample showing that $y(t) \le e^{(a + b + c) t}$ fails when $c < 0$: for
$a = 1, b = 0, q = 1/2, t = 1, c = -1$, we have $y(1) = e > 1 = e^{(a + b + c) t}$. -/
theorem counterexample_pantographSeries_upper_neg_c :
    ¬ (pantographSeries 1 0 (1 / 2) 1 ≤ Real.exp ((1 + 0 + (-1)) * 1)) := by
  have hcoeff : ∀ m : ℕ, pantographCoeff 1 0 (1 / 2) m = 1 := by
    intro m
    simp [pantographCoeff]
  have hval : pantographSeries 1 0 (1 / 2) 1 = Real.exp 1 := by
    unfold pantographSeries
    simp_rw [hcoeff, one_mul, one_pow]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp
  rw [hval]
  have hexp0 : Real.exp ((1 + 0 + (-1 : ℝ)) * 1) = 1 := by norm_num
  rw [hexp0, not_le]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

/-! ### 4. Counterexample and Repaired Asymptotic Stability for the Pantograph Equation -/

/-- Counterexample showing that $a + b < 0$ is not sufficient for asymptotic stability of the
pantograph equation: for $a = 1, b = -2, q = 1/2$, we have $a + b = -1 < 0$, yet for every
$\delta \ne 0$ the linear function $y(t) = \delta (1 - t)$ is an exact solution with
$|y(t)| \to \infty$ as $t \to \infty$. -/
theorem counterexample_pantograph_asymp_of_add_neg :
    let a : ℝ := 1
    let b : ℝ := -2
    let q : ℝ := 1 / 2
    0 < q ∧ q < 1 ∧ a + b < 0 ∧
      ∀ δ : ℝ, δ ≠ 0 →
        let y : ℝ → ℝ := fun t ↦ δ * (1 - t)
        y 0 = δ ∧
          (∀ t : ℝ, HasDerivAt y (a * y t + b * y (q * t)) t) ∧
          Tendsto (fun t ↦ |y t|) atTop atTop := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun δ hδ ↦ ?_⟩
  refine ⟨by ring, fun t ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ δ * (1 - s)) (-δ) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul δ
    convert hd using 1
    ring
  · have hlim : Tendsto (fun t : ℝ ↦ |1 - t|) atTop atTop := by
      have hsub' : Tendsto (fun t : ℝ ↦ 1 - t) atTop atBot :=
        Filter.tendsto_atBot.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨1 - B, fun t ht ↦ by linarith⟩
      exact tendsto_abs_atBot_atTop.comp hsub'
    have habs : (fun t : ℝ ↦ |δ * (1 - t)|) = fun t : ℝ ↦ |δ| * |1 - t| := by
      ext t
      exact abs_mul δ (1 - t)
    rw [habs]
    exact hlim.const_mul_atTop (abs_pos.mpr hδ)

private lemma continuousOn_of_hasDerivAt_nonneg {a b q : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (a * y t + b * y (q * t)) t) {t : ℝ} :
    ContinuousOn y (Icc 0 t) := fun s hs ↦
  (hy s hs.1).continuousAt.continuousWithinAt

/-- Under the sharp condition $a + |b| < 0$ (with $0 < q < 1$), every solution $y$ of
$y'(t) = a y(t) + b y(q t)$ on $[0, \infty)$ satisfies $|y(t)| \le |y(0)|$ for all $t \ge 0$. -/
theorem pantograph_norm_le_init_of_add_abs_lt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℝ} (hab : a + |b| < 0) {y : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (a * y t + b * y (q * t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    |y t| ≤ |y 0| := by
  by_contra! hgt
  have htpos : 0 < t := lt_of_le_of_ne ht (by rintro rfl; exact lt_irrefl _ hgt)
  have hcont : ContinuousOn (fun s ↦ |y s|) (Icc 0 t) :=
    continuous_abs.comp_continuousOn (continuousOn_of_hasDerivAt_nonneg hy)
  obtain ⟨t₁, ht₁mem, ht₁max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hcont
  have hM0 : |y 0| < |y t₁| := hgt.trans_le (ht₁max ⟨ht, le_rfl⟩)
  have ht₁pos : 0 < t₁ := lt_of_le_of_ne ht₁mem.1 (by rintro rfl; exact lt_irrefl _ hM0)
  have hMpos : 0 < |y t₁| := (abs_nonneg (y 0)).trans_lt hM0
  have hqt₁mem : q * t₁ ∈ Icc 0 t :=
    ⟨mul_nonneg hq0.le ht₁pos.le,
      (mul_le_of_le_one_left ht₁pos.le hq1.le).trans ht₁mem.2⟩
  have hqt₁le : |y (q * t₁)| ≤ |y t₁| := ht₁max hqt₁mem
  have hderiv_sq :
      HasDerivAt (fun s ↦ (y s) ^ 2)
        (2 * y t₁ * (a * y t₁ + b * y (q * t₁))) t₁ := by
    simpa [pow_two, mul_assoc] using (hy t₁ ht₁pos.le).fun_pow 2
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv_sq).mono_left
    (nhdsLT_le_nhdsNE t₁)
  have hnonneg : 0 ≤ 2 * y t₁ * (a * y t₁ + b * y (q * t₁)) := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁pos] with s hs
    have hsmem : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le.trans ht₁mem.2⟩
    have hsq_le : (y s) ^ 2 ≤ (y t₁) ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (ht₁max hsmem)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hsq_le) (sub_nonpos.mpr hs.2.le)
  have hquad_nonneg : 0 ≤ y t₁ * (a * y t₁ + b * y (q * t₁)) := by linarith
  have hquad_neg : y t₁ * (a * y t₁ + b * y (q * t₁)) < 0 := by
    have h1 : y t₁ * (a * y t₁ + b * y (q * t₁)) =
        a * |y t₁| ^ 2 + b * y t₁ * y (q * t₁) := by
      rw [sq_abs]
      ring
    have h2 : b * y t₁ * y (q * t₁) ≤ |b| * |y t₁| ^ 2 := by
      calc
        b * y t₁ * y (q * t₁) ≤ |b * y t₁ * y (q * t₁)| := le_abs_self _
        _ = |b| * |y t₁| * |y (q * t₁)| := by rw [abs_mul, abs_mul]
        _ ≤ |b| * |y t₁| * |y t₁| :=
            mul_le_mul_of_nonneg_left hqt₁le (mul_nonneg (abs_nonneg b) hMpos.le)
        _ = |b| * |y t₁| ^ 2 := by ring
    have h3 : (a + |b|) * |y t₁| ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hab (sq_pos_of_pos hMpos)
    linarith
  linarith

private lemma pantograph_step_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℝ} (ha : a < 0) {y : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (a * y t + b * y (q * t)) t)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hbound : ∀ u ≥ T, |y u| ≤ M)
    {t : ℝ} (ht : T / q ^ 2 ≤ t) :
    |y t| ≤ M * Real.exp (a * (1 - q) * t) + (|b| / (-a)) * M := by
  have hq2pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have ht0 : 0 ≤ t := (div_nonneg hT hq2pos.le).trans ht
  have hq2t : T ≤ q ^ 2 * t := (div_le_iff₀' hq2pos).mp ht
  have hqt : T ≤ q * t := by
    have : q ^ 2 * t ≤ q * t := by nlinarith [sq_nonneg q]
    exact hq2t.trans this
  have hqt_le_t : q * t ≤ t := mul_le_of_le_one_left ht0 hq1.le
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-a * s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id : Continuous fun s : ℝ ↦ s))
  have hftc :
      ∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s) =
        y t * Real.exp (-a * t) - y (q * t) * Real.exp (-a * (q * t)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ y s * Real.exp (-a * s)) (a := q * t) (b := t)
      (fun s hs ↦ ?_) ?_
    · rw [uIcc_of_le hqt_le_t] at hs
      have hs0 : 0 ≤ s := (mul_nonneg hq0.le ht0).trans hs.1
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u))
          (Real.exp (-a * s) * (-a)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-a)).exp
      convert (hy s hs0).mul hexp using 1
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hqt_le_t]
      have hcont_qy : ContinuousOn (fun s : ℝ ↦ y (q * s)) (Icc (q * t) t) := fun s hs ↦ by
        have hqs0 : 0 ≤ q * s := mul_nonneg hq0.le ((mul_nonneg hq0.le ht0).trans hs.1)
        exact ((hy (q * s) hqs0).continuousAt.comp
          (continuous_const.mul (continuous_id : Continuous fun u : ℝ ↦ u)).continuousAt
          ).continuousWithinAt
      exact (continuousOn_const.mul hcont_qy).mul hcont_exp.continuousOn
  have hyt_eq :
      y t = y (q * t) * Real.exp (a * (1 - q) * t) +
        Real.exp (a * t) * ∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s) := by
    have h1 : y t * Real.exp (-a * t) =
        y (q * t) * Real.exp (-a * (q * t)) +
          ∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s) := by linarith
    calc
      y t = (y t * Real.exp (-a * t)) * Real.exp (a * t) := by
        rw [mul_assoc, ← Real.exp_add]
        have : -a * t + a * t = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      _ = y (q * t) * (Real.exp (-a * (q * t)) * Real.exp (a * t)) +
          Real.exp (a * t) * ∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s) := by
        rw [h1]
        ring
      _ = y (q * t) * Real.exp (a * (1 - q) * t) +
          Real.exp (a * t) * ∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s) := by
        rw [← Real.exp_add]
        have : -a * (q * t) + a * t = a * (1 - q) * t := by ring
        rw [this]
  have hint_norm :
      ‖∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s)‖ ≤
        (|b| / (-a)) * M * Real.exp (-a * t) := by
    have hint_majorant :
        ∫ s in (q * t)..t, (|b| * M) * Real.exp (-a * s) =
          (|b| / (-a)) * M * (Real.exp (-a * t) - Real.exp (-a * (q * t))) := by
      rw [intervalIntegral.integral_const_mul]
      have hftc2 :
          ∫ s in (q * t)..t, Real.exp (-a * s) =
            (Real.exp (-a * t) - Real.exp (-a * (q * t))) / (-a) := by
        rw [sub_div]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q * t) (b := t)
          (f := fun s : ℝ ↦ Real.exp (-a * s) / (-a))
          (fun s _ ↦ ?_) (hcont_exp.intervalIntegrable _ _)
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u))
            (Real.exp (-a * s) * (-a)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-a)).exp
        convert hexp.div_const (-a) using 1
        have hne : -a ≠ 0 := neg_ne_zero.mpr ha.ne
        field_simp
        simp [ha.ne]
      rw [hftc2]
      ring
    have hnorm_le :
        ‖∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s)‖ ≤
          ∫ s in (q * t)..t, (|b| * M) * Real.exp (-a * s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hqt_le_t
        (Filter.Eventually.of_forall fun s hs ↦ ?_)
        ((continuous_const.mul hcont_exp).intervalIntegrable _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hqs : T ≤ q * s := hq2t.trans (by nlinarith [hs.1])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound (q * s) hqs) (abs_nonneg b))
        (Real.exp_pos _).le
    have hpos_rM : 0 ≤ (|b| / (-a)) * M :=
      mul_nonneg (div_nonneg (abs_nonneg b) (neg_pos.mpr ha).le) hM
    calc
      ‖∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s)‖
        ≤ (|b| / (-a)) * M * (Real.exp (-a * t) - Real.exp (-a * (q * t))) :=
          hnorm_le.trans_eq hint_majorant
      _ ≤ (|b| / (-a)) * M * Real.exp (-a * t) := by
          nlinarith [Real.exp_pos (-a * (q * t))]
  rw [hyt_eq]
  calc
    |y (q * t) * Real.exp (a * (1 - q) * t) +
        Real.exp (a * t) * ∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s)|
      ≤ |y (q * t) * Real.exp (a * (1 - q) * t)| +
          |Real.exp (a * t) * ∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s)| :=
        abs_add_le _ _
    _ = |y (q * t)| * Real.exp (a * (1 - q) * t) +
          Real.exp (a * t) * ‖∫ s in (q * t)..t, b * y (q * s) * Real.exp (-a * s)‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          Real.norm_eq_abs]
    _ ≤ M * Real.exp (a * (1 - q) * t) +
          Real.exp (a * t) * ((|b| / (-a)) * M * Real.exp (-a * t)) :=
        add_le_add (mul_le_mul_of_nonneg_right (hbound (q * t) hqt) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left hint_norm (Real.exp_pos _).le)
    _ = M * Real.exp (a * (1 - q) * t) + (|b| / (-a)) * M := by
        have hexp1 : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
          rw [← Real.exp_add]
          have : a * t + -a * t = 0 := by ring
          rw [this, Real.exp_zero]
        calc
          M * Real.exp (a * (1 - q) * t) +
              Real.exp (a * t) * ((|b| / (-a)) * M * Real.exp (-a * t))
            = M * Real.exp (a * (1 - q) * t) +
                (|b| / (-a)) * M * (Real.exp (a * t) * Real.exp (-a * t)) := by ring
          _ = M * Real.exp (a * (1 - q) * t) + (|b| / (-a)) * M := by rw [hexp1, mul_one]

/-- Under the sharp condition $a + |b| < 0$ (with $0 < q < 1$), every solution $y$ of
$y'(t) = a y(t) + b y(q t)$ on $[0, \infty)$ is globally asymptotically stable:
$\lim_{t \to \infty} y(t) = 0$. -/
theorem pantograph_tendsto_zero_of_add_abs_lt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℝ} (hab : a + |b| < 0) {y : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (a * y t + b * y (q * t)) t) :
    Tendsto y atTop (nhds 0) := by
  have ha : a < 0 := by linarith [abs_nonneg b]
  let r : ℝ := |b| / (-a)
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg b) (neg_pos.mpr ha).le
  have hr1 : r < 1 := (div_lt_one (neg_pos.mpr ha)).mpr (by linarith)
  let ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hiter : ∀ n : ℕ, ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, |y t| ≤ ρ ^ n * |y 0| := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, le_rfl, fun t ht ↦ by
        simpa using pantograph_norm_le_init_of_add_abs_lt_zero hq0 hq1 hab hy ht⟩
    | succ n ih =>
      rcases ih with ⟨T, hT, hbound⟩
      have hlim : Tendsto (fun t : ℝ ↦ Real.exp (a * (1 - q) * t)) atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hslope : a * (1 - q) < 0 := mul_neg_of_neg_of_pos ha (sub_pos.mpr hq1)
        exact Tendsto.const_mul_atTop_of_neg hslope tendsto_id
      have hev := (tendsto_order.1 hlim).2 ((1 - r) / 2) (by linarith)
      rw [eventually_atTop] at hev
      rcases hev with ⟨S₀, hS₀⟩
      let S : ℝ := max (T / q ^ 2) S₀
      have hS0 : 0 ≤ S := (div_nonneg hT (sq_pos_of_pos hq0).le).trans (le_max_left _ _)
      refine ⟨S, hS0, fun t ht ↦ ?_⟩
      have hstep := pantograph_step_bound hq0 hq1 ha hy hT
        (mul_nonneg (pow_nonneg hρ0 n) (abs_nonneg (y 0))) hbound
        ((le_max_left _ _).trans ht)
      have hexp_le : Real.exp (a * (1 - q) * t) ≤ (1 - r) / 2 :=
        (hS₀ t ((le_max_right _ _).trans ht)).le
      have hMn : 0 ≤ ρ ^ n * |y 0| := mul_nonneg (pow_nonneg hρ0 n) (abs_nonneg (y 0))
      calc
        |y t| ≤ ρ ^ n * |y 0| * Real.exp (a * (1 - q) * t) + r * (ρ ^ n * |y 0|) := hstep
        _ ≤ ρ ^ n * |y 0| * ((1 - r) / 2) + r * (ρ ^ n * |y 0|) := by gcongr
        _ = ρ ^ (n + 1) * |y 0| := by
          dsimp [ρ]
          rw [pow_succ]
          ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ ρ ^ n * |y 0|) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |y 0|
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hpow).2 ε hε).exists
  rcases hiter N with ⟨T, _, hT⟩
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hT t ht).trans_lt hN

/-- Under the sharp condition $a + |b| < 0$ (with $0 < q < 1$), the zero solution of
$y'(t) = a y(t) + b y(q t)$ is globally asymptotically stable in the sense of both Lyapunov
stability and global attractivity. -/
theorem pantograph_asympStable_of_add_abs_lt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℝ} (hab : a + |b| < 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt y (a * y t + b * y (q * t)) t) →
      |y 0| < δ → ∀ t ≥ 0, |y t| < ε) ∧
    (∀ y : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt y (a * y t + b * y (q * t)) t) →
      Tendsto y atTop (nhds 0)) := by
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun y hy hy0 t ht ↦ ?_⟩,
    fun y hy ↦ pantograph_tendsto_zero_of_add_abs_lt_zero hq0 hq1 hab hy⟩
  exact (pantograph_norm_le_init_of_add_abs_lt_zero hq0 hq1 hab hy ht).trans_lt hy0

/-! ### 5. Ambartsumian Equation: Series Solution, Convergence, and Stability -/

/-- The $m$-th product coefficient $\prod_{j=1}^{m} \left(\frac{1}{q^j} - 1\right)$ of the
Ambartsumian power series. -/
@[nolint defsWithUnderscore]
noncomputable def ambartsumianCoeff (q : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (1 / q ^ (j + 1) - 1)

@[simp]
lemma ambartsumianCoeff_zero (q : ℝ) : ambartsumianCoeff q 0 = 1 := by
  simp [ambartsumianCoeff]

@[simp]
lemma ambartsumianCoeff_succ (q : ℝ) (m : ℕ) :
    ambartsumianCoeff q (m + 1) = ambartsumianCoeff q m * (1 / q ^ (m + 1) - 1) := by
  simp [ambartsumianCoeff, Finset.prod_range_succ]

private lemma ambartsumianCoeff_eq_pantographCoeff (q : ℝ) (m : ℕ) :
    ambartsumianCoeff q m = pantographCoeff (-1) (1 / q) (1 / q) m := by
  unfold ambartsumianCoeff pantographCoeff
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [one_div_pow, pow_succ']
  ring

/-- The $k$-th partial sum
$\lambda \sum_{m=0}^{k} \frac{t^m}{m!} \prod_{j=1}^{m} \left(\frac{1}{q^j} - 1\right)$ of the
Ambartsumian power series. -/
@[nolint defsWithUnderscore]
noncomputable def ambartsumianPartialSum (q lam : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  lam * ∑ m ∈ Finset.range (k + 1), ambartsumianCoeff q m * t ^ m / (m.factorial : ℝ)

@[simp]
lemma ambartsumianPartialSum_zero (q lam t : ℝ) : ambartsumianPartialSum q lam 0 t = lam := by
  simp [ambartsumianPartialSum]

/-- The power-series solution
$\lambda \sum_{m=0}^{\infty} \frac{t^m}{m!} \prod_{j=1}^{m} \left(\frac{1}{q^j} - 1\right)$ of
the Ambartsumian equation $y'(t) = -y(t) + \frac{1}{q} y(t / q)$ with $y(0) = \lambda$. -/
@[nolint defsWithUnderscore]
noncomputable def ambartsumianSeries (q lam t : ℝ) : ℝ :=
  lam * ∑' m : ℕ, ambartsumianCoeff q m * t ^ m / (m.factorial : ℝ)

private lemma ambartsumianPartialSum_eq_mul_pantograph (q lam : ℝ) (k : ℕ) (t : ℝ) :
    ambartsumianPartialSum q lam k t = lam * pantographPartialSum (-1) (1 / q) (1 / q) k t := by
  simp only [ambartsumianPartialSum, pantographPartialSum, ambartsumianCoeff_eq_pantographCoeff]

private lemma ambartsumianSeries_eq_mul_pantograph (q lam t : ℝ) :
    ambartsumianSeries q lam t = lam * pantographSeries (-1) (1 / q) (1 / q) t := by
  simp only [ambartsumianSeries, pantographSeries, ambartsumianCoeff_eq_pantographCoeff]

/-- Evaluating the Ambartsumian power series at $t = 0$ yields $\lambda$. -/
@[simp]
lemma ambartsumianSeries_zero (q lam : ℝ) : ambartsumianSeries q lam 0 = lam := by
  rw [ambartsumianSeries_eq_mul_pantograph, pantographSeries_zero, mul_one]

/-- The partial sums `ambartsumianPartialSum q lam k` coincide with the Picard successive
approximations starting at $\phi_0(t) = \lambda$ and iterating
$\phi_{k+1}(t) = \lambda + \int_0^t \left(\frac{1}{q} \phi_k(x / q) - \phi_k(x)\right)\,dx$. -/
theorem ambartsumianPartialSum_eq_approx (q lam : ℝ) (k : ℕ) (t : ℝ) :
    ambartsumianPartialSum q lam (k + 1) t =
      lam + ∫ x in (0 : ℝ)..t,
        ((1 / q) * ambartsumianPartialSum q lam k (x / q) - ambartsumianPartialSum q lam k x) := by
  simp_rw [ambartsumianPartialSum_eq_mul_pantograph]
  rw [pantographPartialSum_eq_approx, mul_add, mul_one, ← intervalIntegral.integral_const_mul]
  congr 2
  ext x
  simp only [one_div]
  ring_nf

private lemma one_div_lt_one_of_one_lt {q : ℝ} (hq : 1 < q) : 1 / q < 1 := by
  rw [div_lt_one (zero_lt_one.trans hq)]
  exact hq

/-- For $q > 1$, the Ambartsumian power series is absolutely convergent for all
$t \in \mathbb{R}$. -/
theorem summable_norm_ambartsumianTerm {q : ℝ} (hq : 1 < q) (lam t : ℝ) :
    Summable fun m : ℕ ↦ ‖lam * (ambartsumianCoeff q m * t ^ m / (m.factorial : ℝ))‖ := by
  have hq0 : 0 < 1 / q := one_div_pos.mpr (zero_lt_one.trans hq)
  have hq1 : 1 / q < 1 := one_div_lt_one_of_one_lt hq
  have hsum := (summable_norm_pantographTerm hq0 hq1 (-1) (1 / q) t).mul_left ‖lam‖
  convert hsum using 1
  ext m
  rw [norm_mul, ambartsumianCoeff_eq_pantographCoeff]

/-- For $q > 1$, the Ambartsumian power series converges for all $t \in \mathbb{R}$. -/
theorem summable_ambartsumianSeries {q : ℝ} (hq : 1 < q) (lam t : ℝ) :
    Summable fun m : ℕ ↦ lam * (ambartsumianCoeff q m * t ^ m / (m.factorial : ℝ)) :=
  (summable_norm_ambartsumianTerm hq lam t).of_norm

/-- For $q > 1$, the partial sums of the Ambartsumian power series converge uniformly on every
compact interval $[A, B] \subset \mathbb{R}$. -/
theorem tendstoUniformlyOn_ambartsumianPartialSum {q : ℝ} (hq : 1 < q) (lam A B : ℝ) :
    TendstoUniformlyOn (fun k t ↦ ambartsumianPartialSum q lam k t)
      (ambartsumianSeries q lam) atTop (Icc A B) := by
  have hq0 : 0 < 1 / q := one_div_pos.mpr (zero_lt_one.trans hq)
  have hq1 : 1 / q < 1 := one_div_lt_one_of_one_lt hq
  have hunif := tendstoUniformlyOn_pantographPartialSum hq0 hq1 (-1) (1 / q) A B
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  by_cases hlam : lam = 0
  · filter_upwards with k t _
    simp [hlam, ambartsumianPartialSum, ambartsumianSeries, hε]
  · have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
    filter_upwards [hunif (ε / |lam|) (div_pos hε hlam_pos)] with k hk
    intro t ht
    rw [ambartsumianPartialSum_eq_mul_pantograph, ambartsumianSeries_eq_mul_pantograph,
      Real.dist_eq, ← mul_sub, abs_mul]
    calc
      |lam| * |pantographSeries (-1) (1 / q) (1 / q) t -
          pantographPartialSum (-1) (1 / q) (1 / q) k t|
        < |lam| * (ε / |lam|) :=
          mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hk t ht) hlam_pos
      _ = ε := mul_div_cancel₀ ε (abs_ne_zero.mpr hlam)

/-- For $q > 1$, the Ambartsumian power series is differentiable everywhere on $\mathbb{R}$ and
solves $y'(t) = -y(t) + \frac{1}{q} y(t / q)$ with $y(0) = \lambda$. -/
theorem hasDerivAt_ambartsumianSeries {q : ℝ} (hq : 1 < q) (lam t : ℝ) :
    HasDerivAt (ambartsumianSeries q lam)
      (-ambartsumianSeries q lam t + (1 / q) * ambartsumianSeries q lam (t / q)) t := by
  have hq0 : 0 < 1 / q := one_div_pos.mpr (zero_lt_one.trans hq)
  have hq1 : 1 / q < 1 := one_div_lt_one_of_one_lt hq
  have hd := (hasDerivAt_pantographSeries hq0 hq1 (-1) (1 / q) t).const_mul lam
  have hfun : ambartsumianSeries q lam =
      fun s : ℝ ↦ lam * pantographSeries (-1) (1 / q) (1 / q) s := by
    ext s
    exact ambartsumianSeries_eq_mul_pantograph q lam s
  rw [hfun]
  convert hd using 1
  simp only [one_div]
  ring_nf

/-- For $q > 1$, the Ambartsumian power series satisfies the Volterra integral equation
$y(t) = \lambda + \int_0^t \left(\frac{1}{q} y(x / q) - y(x)\right)\,dx$ for all
$t \in \mathbb{R}$. -/
theorem ambartsumianSeries_integral_eq {q : ℝ} (hq : 1 < q) (lam t : ℝ) :
    ambartsumianSeries q lam t =
      lam + ∫ x in (0 : ℝ)..t,
        ((1 / q) * ambartsumianSeries q lam (x / q) - ambartsumianSeries q lam x) := by
  have hcont : Continuous (ambartsumianSeries q lam) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_ambartsumianSeries hq lam x).continuousAt
  have hint :
      IntervalIntegrable
        (fun x : ℝ ↦ (1 / q) * ambartsumianSeries q lam (x / q) - ambartsumianSeries q lam x)
        MeasureTheory.volume 0 t :=
    ((continuous_const.mul (hcont.comp (continuous_id.div_const q))).sub hcont).intervalIntegrable
      0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := ambartsumianSeries q lam)
    (fun x _ ↦ by
      convert hasDerivAt_ambartsumianSeries hq lam x using 1
      ring)
    hint
  rw [ambartsumianSeries_zero] at hftc
  linarith

/-- For $q > 1$, every solution $y$ of $y'(t) = -y(t) + \frac{1}{q} y(t / q)$ on $[0, \infty)$
satisfies $|y(t)| \le |y(0)|$ for all $t \ge 0$. -/
theorem ambartsumian_norm_le_init_of_one_lt {q : ℝ} (hq : 1 < q) {y : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (-y t + (1 / q) * y (t / q)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    |y t| ≤ |y 0| := by
  have hq0 : 0 < 1 / q := one_div_pos.mpr (zero_lt_one.trans hq)
  have hq1 : 1 / q < 1 := one_div_lt_one_of_one_lt hq
  have hab : (-1 : ℝ) + |1 / q| < 0 := by
    rw [abs_of_pos hq0]
    linarith
  refine pantograph_norm_le_init_of_add_abs_lt_zero hq0 hq1 hab (fun s hs ↦ ?_) ht
  convert hy s hs using 1
  simp only [one_div]
  ring_nf

/-- For $q > 1$, the zero solution of $y'(t) = -y(t) + \frac{1}{q} y(t / q)$ is globally
asymptotically stable: $\lim_{t \to \infty} y(t) = 0$. -/
theorem ambartsumian_tendsto_zero_of_one_lt {q : ℝ} (hq : 1 < q) {y : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (-y t + (1 / q) * y (t / q)) t) :
    Tendsto y atTop (nhds 0) := by
  have hq0 : 0 < 1 / q := one_div_pos.mpr (zero_lt_one.trans hq)
  have hq1 : 1 / q < 1 := one_div_lt_one_of_one_lt hq
  have hab : (-1 : ℝ) + |1 / q| < 0 := by
    rw [abs_of_pos hq0]
    linarith
  refine pantograph_tendsto_zero_of_add_abs_lt_zero hq0 hq1 hab fun s hs ↦ ?_
  convert hy s hs using 1
  simp only [one_div]
  ring_nf

/-- For $q > 1$, the zero solution of $y'(t) = -y(t) + \frac{1}{q} y(t / q)$ is globally
asymptotically stable in the sense of both Lyapunov stability and global attractivity. -/
theorem ambartsumian_asympStable_of_one_lt {q : ℝ} (hq : 1 < q) :
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt y (-y t + (1 / q) * y (t / q)) t) →
      |y 0| < δ → ∀ t ≥ 0, |y t| < ε) ∧
    (∀ y : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt y (-y t + (1 / q) * y (t / q)) t) →
      Tendsto y atTop (nhds 0)) := by
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun y hy hy0 t ht ↦ ?_⟩,
    fun y hy ↦ ambartsumian_tendsto_zero_of_one_lt hq hy⟩
  exact (ambartsumian_norm_le_init_of_one_lt hq hy ht).trans_lt hy0

end

end Papers.arxiv_2303_09543
