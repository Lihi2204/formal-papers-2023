module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.Probability.Moments.Cumulant
public import Papers.arxiv_2303_05942.StochasticRepresentations

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Probability.Distributions.DiscreteGaussian.Moments

/-!
# Cumulants of Discrete Gaussian Theta Distributions: Lambert and Eulerian Series

Formalization of the cumulant-generating functions, Lambert-series cumulants, odd-cumulant
symmetry, and Eulerian series in Section 7.1 (`main.tex:1055-1099`) and Remark 7.8
(`main.tex:1234-1255`) of Salminen and Vignat (`arXiv:2303.05942v1`):

1. Logarithmic infinite-series representations of the cumulant-generating functions `cgf` of
   `discreteGaussianTheta3Measure c` and `discreteGaussianTheta2Measure c`, together with Taylor
   derivative extraction `iteratedDeriv_of_hasSum_pow`.
2. Lambert-series representations (`cumulants_theta_2` with repaired Euler-polynomial index
   $E_{2n-1}(0)$ and `cumulants_theta_3`), odd cumulants (`cumulant_odd_theta3` and
   `cumulant_odd_theta2` with repaired $\kappa_1(\theta_2) = -1/2$ plus counterexample refuting
   $+1/2$), and Remark `oddcumulant` deducing $\kappa_{2n+1}(\theta_2) = 0$ ($n \ge 1$) from
   translation semi-invariance and distributional symmetry of $X_{\theta_2} + 1/2$.
3. Remark 7.8: analytic Eulerian generating identity $\sum_{k=1}^\infty k^m x^k =
   x A_m(x) / (1 - x)^{m+1}$ (`tsum_pow_mul_geometric_eq_eulerian`) for $|x| < 1$, sign-repaired
   Eulerian cumulant formula `repaired_remark_7_8_eulerian_cumulant`, and counterexample
   `erratum_remark_7_8_eulerian_sign_counterexample` refuting the opposite sign printed at
   `main.tex:1242` and the first equality of `main.tex:1251`.

The Eisenstein double-series representations (`main.tex:1073-1079`) and weight-2 convergence audit
are formalized in `Papers.«arxiv-2303.05942».DiscreteGaussianEisenstein`.

## Source correspondence and errata

* Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 7.1,
  lines 1055–1099, and Section 7.2 Remark 7.8, lines 1234–1255).
* **Erratum 1 (`main.tex:1063`)**: prints unbound index $E_{2k-1}(0)$ instead of $E_{2n-1}(0)$;
  repaired in `cumulants_theta_2`.
* **Erratum 2 (`main.tex:1085`)**: prints $\kappa_1(\theta_2) = +1/2$, contradicting
  $\mathbb{E}[X_{\theta_2}] = -1/2$ (`main.tex:917`); refuted by
  `erratum_cumulant_one_theta2_counterexample` and repaired in `cumulant_odd_theta2`.
* **Erratum 3 (`main.tex:1242, 1251`)**: Remark 7.8 prints $(-q^{2n-1})$ instead of $+q^{2n-1}$
  at line 1242 and $(-1)^n$ instead of $(-1)^{n-1}$ in the first equality of line 1251, making the
  printed expression strictly negative at $m = 1$ whereas $\kappa_2(\theta_3(c)) > 0$; refuted in
  `erratum_remark_7_8_eulerian_sign_counterexample` and repaired in
  `repaired_remark_7_8_eulerian_cumulant`.
-/

public section

noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set Finset
open scoped Real ENNReal NNReal Polynomial PowerSeries

namespace Papers.arxiv_2303_05942

/-! ### 1. Power-Series Taylor Extraction and CGF Infinite-Series Representations -/

/-- Row-wise outer summability `Summable (fun i ↦ ∑' j, f i j)` from unconditional product norm
summability. -/
theorem summable_tsum_fst_of_summable_norm {α β E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : α → β → E}
    (hdom : Summable fun p : α × β ↦ ‖f p.1 p.2‖) :
    Summable fun i : α ↦ ∑' j : β, f i j := by
  obtain ⟨hrow, houter⟩ :=
    (summable_prod_of_nonneg (f := fun p : α × β ↦ ‖f p.1 p.2‖) (fun _ ↦ norm_nonneg _)).mp hdom
  exact houter.of_norm_bounded fun i ↦ norm_tsum_le_tsum_norm (hrow i)

/-- Column-wise outer summability `Summable (fun j ↦ ∑' i, f i j)` from unconditional product norm
summability. -/
theorem summable_tsum_snd_of_summable_norm {α β E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : α → β → E}
    (hdom : Summable fun p : α × β ↦ ‖f p.1 p.2‖) :
    Summable fun j : β ↦ ∑' i : α, f i j := by
  refine summable_tsum_fst_of_summable_norm (f := fun j i ↦ f i j) ?_
  exact (Equiv.prodComm α β).summable_iff.mp hdom

/-- Extraction of the $j$-th iterated derivative of $f$ at $x_0$ from a convergent power-series
expansion $\sum_{k=0}^\infty a_k y^k = f(x_0 + y)$ on $(-R, R)$ ($R > 0$). -/
theorem iteratedDeriv_of_hasSum_pow {f : ℝ → ℝ} {a : ℕ → ℝ} {x₀ R : ℝ} (hR : 0 < R)
    (hsum : ∀ y : ℝ, |y| < R → HasSum (fun k : ℕ ↦ a k * y ^ k) (f (x₀ + y))) (j : ℕ) :
    iteratedDeriv j f x₀ = (j.factorial : ℝ) * a j := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hr
    have hnorm :=
      (hsum (r : ℝ) (by rwa [abs_of_nonneg r.coe_nonneg])).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg r.coe_nonneg]
  have hfp : HasFPowerSeriesOnBall f p x₀ (ENNReal.ofReal R) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
    have hy_lt : |y| < R := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_lt_ofReal_iff hR] at hy
    exact (hsum y hy_lt).congr_fun fun k ↦ by
      dsimp only [p]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hfac := hfp.factorial_smul 1 j
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
    at hfac
  exact hfac.symm

private lemma cosh_add_mul_cosh_sub_div_sq_cum (a b : ℝ) :
    (Real.cosh (a + b) * Real.cosh (a - b)) / Real.cosh a ^ 2 =
      1 + Real.sinh b ^ 2 / Real.cosh a ^ 2 := by
  rw [Real.cosh_add, Real.cosh_sub]
  field_simp [(Real.cosh_pos a).ne']
  linear_combination Real.sinh b ^ 2 * Real.cosh_sq_sub_sinh_sq a +
    Real.cosh a ^ 2 * Real.cosh_sq_sub_sinh_sq b

private lemma tprod_cosh_eq_ofReal_exp_tsum_log_cum {a : ℕ → ℝ}
    (hu : Summable fun n : ℕ ↦ 1 / Real.cosh (a n) ^ 2) (t : ℝ) :
    (∏' n : ℕ, (Complex.cosh ((a n : ℂ) + (t : ℂ) / 2) *
        Complex.cosh ((a n : ℂ) - (t : ℂ) / 2)) / Complex.cosh (a n : ℂ) ^ 2) =
      (Real.exp (∑' n : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a n) ^ 2)) : ℂ) := by
  have hs : Summable fun n : ℕ ↦ Real.sinh (t / 2) ^ 2 / Real.cosh (a n) ^ 2 := by
    simpa [div_eq_mul_inv] using hu.mul_left (Real.sinh (t / 2) ^ 2)
  have hp := Real.hasProd_of_hasSum_log (fun _ ↦ by positivity)
    (Real.summable_log_one_add_of_summable hs).hasSum
  refine Eq.trans (tprod_congr fun n ↦ ?_)
    ((hp.map (Complex.ofRealHom : ℝ →+* ℂ) Complex.continuous_ofReal).tprod_eq)
  simpa [Complex.ofReal_cosh] using
    congrArg Complex.ofReal (cosh_add_mul_cosh_sub_div_sq_cum (a n) (t / 2))

private lemma summable_inv_cosh_sq_of_geom {a : ℕ → ℝ} {R₀ q₀ : ℝ} (_hR0 : 0 < R₀)
    (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (ha : ∀ n : ℕ, Real.exp (-2 * a n) = R₀ * q₀ ^ n) :
    Summable fun n : ℕ ↦ 1 / Real.cosh (a n) ^ 2 := by
  refine ((summable_geometric_of_lt_one hq0 hq1).mul_left (4 * R₀)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hle : Real.exp (a n) ≤ 2 * Real.cosh (a n) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-a n)]
  have hsq : Real.exp (2 * a n) ≤ 4 * Real.cosh (a n) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos (a n)).le hle 2
    rw [← Real.exp_nat_mul, show (2 : ℕ) * a n = 2 * a n by push_cast; ring] at h1
    nlinarith
  have hinv : 1 / Real.cosh (a n) ^ 2 ≤ 4 * Real.exp (-2 * a n) := by
    rw [show -2 * a n = -(2 * a n) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (Real.exp_pos _)).mpr (by linarith)
  exact hinv.trans_eq (by rw [ha n]; ring)

/-- Logarithmic infinite-series representation of the cumulant-generating function of
`discreteGaussianTheta3Measure c` for `c > 0`. -/
theorem cgf_discreteGaussianTheta3Measure_eq_tsum_log {c : ℝ} (hc : 0 < c) (t : ℝ) :
    cgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) t =
      ∑' n : ℕ,
        Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (((n : ℝ) + 1 / 2) * Real.pi * c) ^ 2) := by
  set a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2) * Real.pi * c
  have hq0 : 0 < Real.exp (-Real.pi * c) := Real.exp_pos _
  have hq1 : Real.exp (-Real.pi * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hu : Summable fun n : ℕ ↦ 1 / Real.cosh (a n) ^ 2 :=
    summable_inv_cosh_sq_of_geom hq0 (sq_nonneg _)
      (pow_lt_one₀ hq0.le hq1 two_ne_zero) fun n ↦ by
      dsimp only [a]
      rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
  have heq_c : (mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) t : ℂ) =
      (Real.exp (∑' n : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a n) ^ 2)) : ℂ) := by
    rw [mgf_discreteGaussianTheta3Measure hc t, theta3_div_theta3_zero_eq_tprod_cosh (t : ℂ) hc,
      ← tprod_cosh_eq_ofReal_exp_tsum_log_cum hu t]
    exact tprod_congr fun _ ↦ by dsimp only [a]; push_cast; rfl
  rw [cgf, Complex.ofReal_injective heq_c, Real.log_exp]

/-- Logarithmic infinite-series representation of the cumulant-generating function of
`discreteGaussianTheta2Measure c` for `c > 0`. -/
theorem cgf_discreteGaussianTheta2Measure_eq_tsum_log {c : ℝ} (hc : 0 < c) (t : ℝ) :
    cgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) t =
      (-t / 2 + Real.log (Real.cosh (t / 2))) +
        ∑' n : ℕ,
          Real.log (1 + Real.sinh (t / 2) ^ 2 /
            Real.cosh (((n + 1 : ℕ) : ℝ) * Real.pi * c) ^ 2) := by
  set a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * Real.pi * c
  have hq2_pos : 0 < Real.exp (-Real.pi * c) ^ 2 := by positivity
  have hq2_lt : Real.exp (-Real.pi * c) ^ 2 < 1 :=
    pow_lt_one₀ (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])) two_ne_zero
  have hu : Summable fun n : ℕ ↦ 1 / Real.cosh (a n) ^ 2 :=
    summable_inv_cosh_sq_of_geom hq2_pos hq2_pos.le hq2_lt fun n ↦ by
      dsimp only [a]
      rw [← pow_succ', ← pow_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
  set F : ℝ → ℝ := fun s ↦ ∑' n : ℕ, Real.log (1 + Real.sinh (s / 2) ^ 2 / Real.cosh (a n) ^ 2)
  have htprod : (∏' n : ℕ, (Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c + (t : ℂ) / 2) *
      Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c - (t : ℂ) / 2)) /
      Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c) ^ 2) = (Real.exp (F t) : ℂ) :=
    (tprod_congr fun _ ↦ by dsimp only [a]; push_cast; rfl).trans
      (tprod_cosh_eq_ofReal_exp_tsum_log_cum hu t)
  have heq_c : (mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) t : ℂ) =
      ((Real.exp (-t / 2) * Real.cosh (t / 2) * Real.exp (F t) : ℝ) : ℂ) := by
    rw [mgf_discreteGaussianTheta2Measure hc t, theta2_div_theta2_zero_eq_tprod_cosh (t : ℂ) hc,
      htprod]
    push_cast [Complex.ofReal_exp, Complex.ofReal_cosh]
    ring_nf
  rw [cgf, Complex.ofReal_injective heq_c, Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_mul (Real.exp_ne_zero _) (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]

/-! ### 2. Mercator Expansion and Lambert-Series Cumulants of $\theta_2$ and $\theta_3$ -/

private lemma one_add_sinh_sq_div_cosh_sq (u t : ℝ) :
    1 + Real.sinh (t / 2) ^ 2 / Real.cosh u ^ 2 =
      (1 + Real.exp t * Real.exp (-2 * u)) * (1 + Real.exp (-t) * Real.exp (-2 * u)) /
        (1 + Real.exp (-2 * u)) ^ 2 := by
  have hc : 2 * Real.cosh u * Real.exp (-u) = 1 + Real.exp (-2 * u) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination h1 + h2
  have hc2 : 4 * Real.cosh u ^ 2 * Real.exp (-2 * u) = (1 + Real.exp (-2 * u)) ^ 2 := by
    have h2 : Real.exp (-u) ^ 2 = Real.exp (-2 * u) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc 4 * Real.cosh u ^ 2 * Real.exp (-2 * u)
        = (2 * Real.cosh u * Real.exp (-u)) ^ 2 := by rw [mul_pow, mul_pow, h2]; ring
      _ = (1 + Real.exp (-2 * u)) ^ 2 := by rw [hc]
  have hnum : 4 * (Real.cosh u ^ 2 + Real.sinh (t / 2) ^ 2) * Real.exp (-2 * u) =
      (1 + Real.exp t * Real.exp (-2 * u)) * (1 + Real.exp (-t) * Real.exp (-2 * u)) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have he_u0 : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he_u2 : Real.exp u * Real.exp u * Real.exp (-2 * u) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show u + u + -2 * u = 0 by ring, Real.exp_zero]
    have he_uneg : Real.exp (-u) * Real.exp (-u) * Real.exp (-2 * u) =
        Real.exp (-2 * u) * Real.exp (-2 * u) := by
      rw [← Real.exp_add, show -u + -u = -2 * u by ring]
    have he_t1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have he_t2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have he_t0 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he_t12 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination he_u2 + he_uneg + 2 * Real.exp (-2 * u) * he_u0 -
      2 * Real.exp (-2 * u) * he_t0 + Real.exp (-2 * u) * he_t1 +
      Real.exp (-2 * u) * he_t2 - Real.exp (-2 * u) ^ 2 * he_t12
  have hcosh_ne : Real.cosh u ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos u).ne'
  have hden_ne : (1 + Real.exp (-2 * u)) ^ 2 ≠ 0 := by positivity
  rw [one_add_div hcosh_ne, div_eq_div_iff hcosh_ne hden_ne]
  calc (Real.cosh u ^ 2 + Real.sinh (t / 2) ^ 2) * (1 + Real.exp (-2 * u)) ^ 2
      = (Real.cosh u ^ 2 + Real.sinh (t / 2) ^ 2) * (4 * Real.cosh u ^ 2 * Real.exp (-2 * u)) := by
          rw [← hc2]
    _ = (4 * (Real.cosh u ^ 2 + Real.sinh (t / 2) ^ 2) * Real.exp (-2 * u)) * Real.cosh u ^ 2 := by
          ring
    _ = (1 + Real.exp t * Real.exp (-2 * u)) * (1 + Real.exp (-t) * Real.exp (-2 * u)) *
          Real.cosh u ^ 2 := by rw [hnum]

private lemma hasSum_log_one_add {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (Real.log (1 + x)) := by
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by simpa using hx)).neg
  rw [neg_neg, sub_neg_eq_add] at h1
  refine h1.congr_fun fun m ↦ ?_
  rw [neg_pow x (m + 1), pow_succ (-1 : ℝ) m]
  push_cast
  ring

private lemma log_one_add_sinh_sq_div_cosh_sq_eq_tsum {u t : ℝ} (hu : 0 < u) (ht : |t| < 2 * u) :
    Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh u ^ 2) =
      ∑' m : ℕ, ((-1 : ℝ) ^ m * Real.exp (-2 * u) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2) := by
  set r : ℝ := Real.exp (-2 * u)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : |r| < 1 := by
    rw [abs_of_pos hr_pos, Real.exp_lt_one_iff]; linarith
  have h1_lt : |Real.exp t * r| < 1 := by
    rw [abs_of_pos (by positivity), show Real.exp t * r = Real.exp (t - 2 * u) by
      dsimp [r]; rw [← Real.exp_add]; congr 1; ring, Real.exp_lt_one_iff]
    linarith [(abs_lt.mp ht).2]
  have h2_lt : |Real.exp (-t) * r| < 1 := by
    rw [abs_of_pos (by positivity), show Real.exp (-t) * r = Real.exp (-t - 2 * u) by
      dsimp [r]; rw [← Real.exp_add]; congr 1; ring, Real.exp_lt_one_iff]
    linarith [(abs_lt.mp ht).1]
  have hs1 := hasSum_log_one_add h1_lt
  have hs2 := hasSum_log_one_add h2_lt
  have hs0 := (hasSum_log_one_add hr_lt).mul_left (2 : ℝ)
  have hcomb := (hs1.add hs2).sub hs0
  have hlog : Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh u ^ 2) =
      Real.log (1 + Real.exp t * r) + Real.log (1 + Real.exp (-t) * r) -
        2 * Real.log (1 + r) := by
    rw [one_add_sinh_sq_div_cosh_sq u t, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  rw [hlog, ← hcomb.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul t (m + 1), ← Real.exp_nat_mul (-t) (m + 1)]
  have hneg : ((m + 1 : ℕ) : ℝ) * (-t) = -(((m + 1 : ℕ) : ℝ) * t) := by ring
  rw [hneg]
  ring

private lemma hasSum_exp_pair_sub_two (a : ℝ) :
    HasSum (fun j : ℕ ↦
      (if j = 0 then (0 : ℝ) else if Even j then 2 * a ^ j / (j.factorial : ℝ) else 0))
      (Real.exp a + Real.exp (-a) - 2) := by
  have he1 : HasSum (fun j : ℕ ↦ a ^ j / (j.factorial : ℝ)) (Real.exp a) := by
    simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul, smul_eq_mul, mul_comm] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a
  have he2 : HasSum (fun j : ℕ ↦ (-a) ^ j / (j.factorial : ℝ)) (Real.exp (-a)) := by
    simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul, smul_eq_mul, mul_comm] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-a)
  have hc0 : HasSum (fun j : ℕ ↦ if j = 0 then (2 : ℝ) else 0) 2 := hasSum_ite_eq 0 2
  refine ((he1.add he2).sub hc0).congr_fun fun j ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp; norm_num
  · simp only [hj0, ↓reduceIte, sub_zero]
    rcases Nat.even_or_odd j with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hev : Even (n + n) := ⟨n, rfl⟩
      simp only [hev, ↓reduceIte]
      rw [show n + n = 2 * n by omega, pow_mul (-a), neg_sq, ← pow_mul]
      ring
    · have hodd : ¬ Even (2 * n + 1) := by intro ⟨k, hk⟩; omega
      simp only [hodd, ↓reduceIte]
      rw [pow_add (-a), pow_mul (-a), neg_sq, ← pow_mul, pow_one]
      ring

private lemma hasSum_pow_of_cosh_sub_one_series {c : ℕ → ℝ} {M ρ : ℝ}
    (hM : 0 ≤ M) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1)
    (hc_bd : ∀ m : ℕ, |c m| ≤ M * ρ ^ (m + 1))
    {t : ℝ} (ht : |t| < -Real.log ρ) :
    HasSum (fun j : ℕ ↦
      (if j = 0 then (0 : ℝ)
       else if Even j then
         (2 / (j.factorial : ℝ)) * ∑' m : ℕ, c m * ((m + 1 : ℕ) : ℝ) ^ (j - 1)
       else 0) * t ^ j)
      (∑' m : ℕ, (c m / ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2)) := by
  let term : ℕ → ℕ → ℝ := fun m j ↦
    (c m / ((m + 1 : ℕ) : ℝ)) *
      (if j = 0 then 0
       else if Even j then 2 * (((m + 1 : ℕ) : ℝ) * t) ^ j / (j.factorial : ℝ) else 0)
  have hρt : ρ * Real.exp |t| < 1 := by
    have hlt : |t| + Real.log ρ < 0 := by linarith
    have hexp := Real.exp_lt_one_iff.mpr hlt
    rwa [Real.exp_add, Real.exp_log hρ0, mul_comm] at hexp
  have hdom : Summable fun p : ℕ × ℕ ↦ ‖term p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hrow_bd : ∀ m j : ℕ, ‖term m j‖ ≤
        2 * M * ρ ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * |t|) ^ j / (j.factorial : ℝ) := fun m j ↦ by
      dsimp only [term]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [↓reduceIte, mul_zero, norm_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, mul_one]
        positivity
      · by_cases hev : Even j
        · simp only [hj0, ↓reduceIte, hev]
          rw [Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos (by positivity : 0 < ((m + 1 : ℕ) : ℝ)), abs_div,
            abs_of_pos (by positivity : 0 < (j.factorial : ℝ)), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_mul,
            abs_of_pos (by positivity : 0 < ((m + 1 : ℕ) : ℝ))]
          have h1 : |c m| / ((m + 1 : ℕ) : ℝ) ≤ |c m| :=
            div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_pos m)
          have h2 : |c m| / ((m + 1 : ℕ) : ℝ) ≤ M * ρ ^ (m + 1) := h1.trans (hc_bd m)
          calc (|c m| / ((m + 1 : ℕ) : ℝ)) *
                (2 * (((m + 1 : ℕ) : ℝ) * |t|) ^ j / (j.factorial : ℝ))
              ≤ (M * ρ ^ (m + 1)) *
                (2 * (((m + 1 : ℕ) : ℝ) * |t|) ^ j / (j.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = 2 * M * ρ ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * |t|) ^ j / (j.factorial : ℝ) := by
                ring
        · simp only [hj0, hev, ↓reduceIte, mul_zero, norm_zero]
          positivity
    have hrow_exp : ∀ m : ℕ, HasSum
        (fun j : ℕ ↦ 2 * M * ρ ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * |t|) ^ j / (j.factorial : ℝ))
        (2 * M * (ρ * Real.exp |t|) ^ (m + 1)) := fun m ↦ by
      have hexp : HasSum
          (fun j : ℕ ↦ (((m + 1 : ℕ) : ℝ) * |t|) ^ j / (j.factorial : ℝ))
          (Real.exp (((m + 1 : ℕ) : ℝ) * |t|)) := by
        simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul, smul_eq_mul, mul_comm] using
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (((m + 1 : ℕ) : ℝ) * |t|)
      have hmul := hexp.mul_left (2 * M * ρ ^ (m + 1))
      have hrhs : 2 * M * ρ ^ (m + 1) * Real.exp (((m + 1 : ℕ) : ℝ) * |t|) =
          2 * M * (ρ * Real.exp |t|) ^ (m + 1) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring
      rw [hrhs] at hmul
      exact hmul.congr_fun fun j ↦ by ring
    refine ⟨fun m ↦ (hrow_exp m).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hrow_bd m), ?_⟩
    refine (((summable_geometric_of_lt_one (by positivity) hρt).mul_right
      (ρ * Real.exp |t|)).mul_left (2 * M)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    calc (∑' j : ℕ, ‖term m j‖)
        ≤ ∑' j : ℕ, 2 * M * ρ ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * |t|) ^ j / (j.factorial : ℝ) :=
          Summable.tsum_le_tsum (hrow_bd m)
            ((hrow_exp m).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hrow_bd m))
            (hrow_exp m).summable
      _ = 2 * M * ((ρ * Real.exp |t|) ^ m * (ρ * Real.exp |t|)) := by
          rw [(hrow_exp m).tsum_eq, pow_succ]
  have hprod : Summable (Function.uncurry term) := Summable.of_norm hdom
  have hrow_eq : ∀ m : ℕ, (∑' j : ℕ, term m j) =
      (c m / ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2) := fun m ↦ by
    exact ((hasSum_exp_pair_sub_two (((m + 1 : ℕ) : ℝ) * t)).mul_left
      (c m / ((m + 1 : ℕ) : ℝ))).tsum_eq
  have hcol_sum : Summable fun j : ℕ ↦ ∑' m : ℕ, term m j :=
    summable_tsum_snd_of_summable_norm hdom
  have hswap : (∑' j : ℕ, ∑' m : ℕ, term m j) =
      ∑' m : ℕ, (c m / ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2) := by
    rw [hprod.tsum_comm]
    exact tsum_congr hrow_eq
  rw [← hswap]
  refine hcol_sum.hasSum.congr_fun fun j ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [term]
  · by_cases hev : Even j
    · simp only [term, hj0, hev, ↓reduceIte]
      have hsub1 : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
      have hterm_eq : ∀ m : ℕ,
          (c m / ((m + 1 : ℕ) : ℝ)) * (2 * (((m + 1 : ℕ) : ℝ) * t) ^ j / (j.factorial : ℝ)) =
            ((2 / (j.factorial : ℝ)) * t ^ j) * (c m * ((m + 1 : ℕ) : ℝ) ^ (j - 1)) := fun m ↦ by
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_pow, ← hsub1, pow_succ ((m + 1 : ℕ) : ℝ) (j - 1), hsub1]
        field_simp [hm_ne]
      simp_rw [hterm_eq, tsum_mul_left]
      ring
    · simp [term, hj0, hev]

private lemma tsum_logCoshFactor_eq_lambert {a : ℕ → ℝ} {R₀ q₀ : ℝ}
    (hR0 : 0 < R₀) (hR1 : R₀ < 1) (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (ha_pos : ∀ l : ℕ, 0 < a l)
    (ha_eq : ∀ l : ℕ, Real.exp (-2 * a l) = R₀ * q₀ ^ l)
    {t : ℝ} (ht : |t| < -Real.log R₀) :
    (∑' l : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a l) ^ 2)) =
      ∑' m : ℕ,
        (((-1 : ℝ) ^ m * R₀ ^ (m + 1) / (1 - q₀ ^ (m + 1))) / ((m + 1 : ℕ) : ℝ)) *
          (Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2) := by
  have ht_l : ∀ l : ℕ, |t| < 2 * a l := fun l ↦ by
    have hle : R₀ * q₀ ^ l ≤ R₀ :=
      mul_le_of_le_one_right hR0.le (pow_le_one₀ hq0 hq1.le)
    have hlog := Real.log_le_log (by rw [← ha_eq l]; exact Real.exp_pos _) hle
    rw [← ha_eq l, Real.log_exp] at hlog
    linarith
  have hrow : ∀ l : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a l) ^ 2) =
      ∑' m : ℕ, ((-1 : ℝ) ^ m * (R₀ * q₀ ^ l) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2) :=
    fun l ↦ by rw [log_one_add_sinh_sq_div_cosh_sq_eq_tsum (ha_pos l) (ht_l l), ha_eq l]
  simp_rw [hrow]
  let g : ℕ → ℕ → ℝ := fun l m ↦
    ((-1 : ℝ) ^ m * (R₀ * q₀ ^ l) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
      (Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2)
  have hRt : R₀ * Real.exp |t| < 1 := by
    have hlt : |t| + Real.log R₀ < 0 := by linarith
    have hexp := Real.exp_lt_one_iff.mpr hlt
    rwa [Real.exp_add, Real.exp_log hR0, mul_comm] at hexp
  have hdom : Summable (Function.uncurry fun l m : ℕ ↦ ‖g l m‖) := by
    have hprod_bound : Summable fun p : ℕ × ℕ ↦
        (4 * R₀ * Real.exp |t|) * (q₀ ^ p.1 * (R₀ * Real.exp |t|) ^ p.2) := by
      refine Summable.mul_left _ ?_
      exact (summable_mul_of_summable_norm (f := fun l : ℕ ↦ q₀ ^ l)
        (g := fun m : ℕ ↦ (R₀ * Real.exp |t|) ^ m)
        (by simpa [Real.norm_of_nonneg (pow_nonneg hq0 _)] using
          summable_geometric_of_lt_one hq0 hq1)
        (by simpa [Real.norm_of_nonneg (pow_nonneg (by positivity) _)] using
          summable_geometric_of_lt_one (by positivity) hRt))
    refine hprod_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨l, m⟩ ↦ ?_
    dsimp only [Function.uncurry_apply_pair, g]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (mul_nonneg hR0.le (pow_nonneg hq0 l)) (m + 1)),
      abs_of_pos (by positivity : 0 < ((m + 1 : ℕ) : ℝ))]
    have h1 : (R₀ * q₀ ^ l) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ R₀ ^ (m + 1) * q₀ ^ l := by
      have hdiv : (R₀ * q₀ ^ l) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ (R₀ * q₀ ^ l) ^ (m + 1) :=
        div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
      refine hdiv.trans ?_
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq0 hq1.le (Nat.le_mul_of_pos_right l (Nat.succ_pos m)))
        (by positivity)
    have h2 : |Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2| ≤
        4 * Real.exp |t| ^ (m + 1) := by
      have he1 : Real.exp (((m + 1 : ℕ) : ℝ) * t) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * |t|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self t) (by positivity))
      have he2 : Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * |t|) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left (neg_le_abs t) (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))
          linarith)
      have hge1 : 1 ≤ Real.exp (((m + 1 : ℕ) : ℝ) * |t|) :=
        Real.one_le_exp (by positivity)
      rw [ ← Real.exp_nat_mul]
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos (((m + 1 : ℕ) : ℝ) * t),
        Real.exp_pos (-(((m + 1 : ℕ) : ℝ) * t))]
    calc ((R₀ * q₀ ^ l) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          |Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2|
        ≤ (R₀ ^ (m + 1) * q₀ ^ l) * (4 * Real.exp |t| ^ (m + 1)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * R₀ * Real.exp |t|) * (q₀ ^ l * (R₀ * Real.exp |t|) ^ m) := by
          rw [pow_succ R₀ m, pow_succ (Real.exp |t|) m, mul_pow]
          ring
  have hprod : Summable (Function.uncurry g) := Summable.of_norm hdom
  change (∑' l : ℕ, ∑' m : ℕ, g l m) = _
  rw [← hprod.tsum_comm]
  refine tsum_congr fun m ↦ ?_
  have hcol : (∑' l : ℕ, g l m) =
      ((-1 : ℝ) ^ m * R₀ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) *
        (Real.exp (((m + 1 : ℕ) : ℝ) * t) + Real.exp (-(((m + 1 : ℕ) : ℝ) * t)) - 2)) *
        ∑' l : ℕ, (q₀ ^ (m + 1)) ^ l := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    dsimp only [g]
    rw [mul_pow, ← pow_mul, mul_comm l (m + 1), pow_mul]
    ring
  rw [hcol, tsum_geometric_of_lt_one (pow_nonneg hq0 _)
    (pow_lt_one₀ hq0 hq1 (by omega : m + 1 ≠ 0)), ← div_eq_mul_inv]
  ring

/-- Hyperbolic Lambert-denominator identity
$q^{m+1} / (1 - q^{2(m+1)}) = 1 / (2 \sinh(c (m + 1) \pi))$ for $q = e^{-\pi c}$ ($c > 0$). -/
theorem q_div_one_sub_q_sq_eq_inv_two_sinh {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Real.exp (-Real.pi * c) ^ (m + 1) / (1 - (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1)) =
      1 / (2 * Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi)) := by
  set x : ℝ := c * ((m + 1 : ℕ) : ℝ) * Real.pi
  have h1 : Real.exp (-Real.pi * c) ^ (m + 1) = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
  have h2 : (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1) = Real.exp (-2 * x) := by
    rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; dsimp [x]; push_cast; ring
  rw [h1, h2, Real.sinh_eq]
  have h2sh : 2 * ((Real.exp x - Real.exp (-x)) / 2) = Real.exp x - Real.exp (-x) := by ring
  rw [h2sh]
  have hsh_ne : Real.exp x - Real.exp (-x) ≠ 0 := by
    intro h
    have heq : Real.exp x = Real.exp (-x) := sub_eq_zero.mp h
    have hx0 : x = 0 := by linarith [Real.exp_injective heq]
    have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hne : x ≠ 0 := by
      dsimp [x]
      exact mul_ne_zero (mul_ne_zero hc.ne' hm.ne') Real.pi_ne_zero
    exact hne hx0
  have hden_ne : 1 - Real.exp (-2 * x) ≠ 0 := by
    have hx_pos : 0 < x := by dsimp [x]; positivity
    exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith : -2 * x < 0)).ne'
  rw [div_eq_div_iff hden_ne hsh_ne]
  have he1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination he1 - he2

/-- Hyperbolic Lambert-denominator identity
$q^{2(m+1)} / (1 - q^{2(m+1)}) = e^{-c(m+1)\pi} / (2 \sinh(c(m+1)\pi))$ for $q = e^{-\pi c}$
($c > 0$). -/
theorem q_sq_div_one_sub_q_sq_eq_exp_div_two_sinh {c : ℝ} (hc : 0 < c) (m : ℕ) :
    (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1) / (1 - (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1)) =
      Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) /
        (2 * Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi)) := by
  have hbase := q_div_one_sub_q_sq_eq_inv_two_sinh hc m
  have h1 : (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1) =
      Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) * Real.exp (-Real.pi * c) ^ (m + 1) := by
    rw [pow_two, mul_pow, ← Real.exp_nat_mul]
    congr 1; congr 1; ring
  nth_rw 1 [h1]
  rw [mul_div_assoc, hbase, mul_one_div]

private lemma hasSum_pow_tsum_logCoshFactor {a : ℕ → ℝ} {R₀ q₀ : ℝ}
    (hR0 : 0 < R₀) (hR1 : R₀ < 1) (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (ha_pos : ∀ l : ℕ, 0 < a l)
    (ha_eq : ∀ l : ℕ, Real.exp (-2 * a l) = R₀ * q₀ ^ l)
    {y : ℝ} (hy : |y| < -Real.log R₀) :
    HasSum (fun j : ℕ ↦
      (if j = 0 then (0 : ℝ)
       else if Even j then
         (2 / (j.factorial : ℝ)) * ∑' m : ℕ,
           ((-1 : ℝ) ^ m * R₀ ^ (m + 1) / (1 - q₀ ^ (m + 1))) *
             ((m + 1 : ℕ) : ℝ) ^ (j - 1)
       else 0) * y ^ j)
      ((fun t : ℝ ↦ ∑' l : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a l) ^ 2))
        (0 + y)) := by
  dsimp only
  rw [zero_add, tsum_logCoshFactor_eq_lambert hR0 hR1 hq0 hq1 ha_pos ha_eq hy]
  have hcm_bd : ∀ m : ℕ,
      |(-1 : ℝ) ^ m * R₀ ^ (m + 1) / (1 - q₀ ^ (m + 1))| ≤
        (1 / (1 - q₀)) * R₀ ^ (m + 1) := fun m ↦ by
    have hle : q₀ ^ (m + 1) ≤ q₀ := pow_le_of_le_one hq0 hq1.le (Nat.succ_ne_zero m)
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hR0 _), abs_of_pos (by linarith), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  exact hasSum_pow_of_cosh_sub_one_series (div_nonneg zero_le_one (sub_nonneg.mpr hq1.le))
    hR0 hR1 hcm_bd hy

private lemma analyticAt_tsum_logCoshFactor {a : ℕ → ℝ} {R₀ q₀ : ℝ}
    (hR0 : 0 < R₀) (hR1 : R₀ < 1) (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (ha_pos : ∀ l : ℕ, 0 < a l)
    (ha_eq : ∀ l : ℕ, Real.exp (-2 * a l) = R₀ * q₀ ^ l) :
    AnalyticAt ℝ
      (fun t : ℝ ↦ ∑' l : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a l) ^ 2)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun j ↦
    if j = 0 then (0 : ℝ)
    else if Even j then
      (2 / (j.factorial : ℝ)) * ∑' m : ℕ,
        ((-1 : ℝ) ^ m * R₀ ^ (m + 1) / (1 - q₀ ^ (m + 1))) * ((m + 1 : ℕ) : ℝ) ^ (j - 1)
    else 0
  have hlog_pos : 0 < -Real.log R₀ := neg_pos.mpr (Real.log_neg hR0 hR1)
  have hrad : ENNReal.ofReal (-Real.log R₀) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < -Real.log R₀ := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff hlog_pos).mp hr
    have hnorm := (hasSum_pow_tsum_logCoshFactor hR0 hR1 hq0 hq1 ha_pos ha_eq
      (by rwa [abs_of_nonneg r.coe_nonneg])).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun j ↦ ?_)
    dsimp only [p]
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg r.coe_nonneg]
  exact HasFPowerSeriesOnBall.analyticAt ⟨hrad, ENNReal.ofReal_pos.mpr hlog_pos, fun {y} hy ↦ by
    have hy_lt : |y| < -Real.log R₀ := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_lt_ofReal_iff hlog_pos] at hy
    exact (hasSum_pow_tsum_logCoshFactor hR0 hR1 hq0 hq1 ha_pos ha_eq hy_lt).congr_fun fun j ↦ by
      dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]⟩

private lemma iteratedDeriv_tsum_logCoshFactor {a : ℕ → ℝ} {R₀ q₀ : ℝ}
    (hR0 : 0 < R₀) (hR1 : R₀ < 1) (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (ha_pos : ∀ l : ℕ, 0 < a l)
    (ha_eq : ∀ l : ℕ, Real.exp (-2 * a l) = R₀ * q₀ ^ l) (k : ℕ) :
    iteratedDeriv k
      (fun t : ℝ ↦ ∑' l : ℕ, Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (a l) ^ 2)) 0 =
      if k = 0 then (0 : ℝ)
      else if Even k then
        2 * ∑' m : ℕ,
          ((-1 : ℝ) ^ m * R₀ ^ (m + 1) / (1 - q₀ ^ (m + 1))) * ((m + 1 : ℕ) : ℝ) ^ (k - 1)
      else 0 := by
  rw [iteratedDeriv_of_hasSum_pow (neg_pos.mpr (Real.log_neg hR0 hR1))
    (fun _ hy ↦ hasSum_pow_tsum_logCoshFactor hR0 hR1 hq0 hq1 ha_pos ha_eq hy) k]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · by_cases hev : Even k
    · simp only [hk0, hev, ↓reduceIte]
      rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    · simp [hk0, hev]

private lemma iteratedDeriv_cgf_theta3 {c : ℝ} (hc : 0 < c) (k : ℕ) :
    iteratedDeriv k (cgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c)) 0 =
      if k = 0 then 0
      else if Even k then
        2 * ∑' m : ℕ,
          ((-1 : ℝ) ^ m * Real.exp (-Real.pi * c) ^ (m + 1) /
            (1 - (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1))) * ((m + 1 : ℕ) : ℝ) ^ (k - 1)
      else 0 := by
  set q : ℝ := Real.exp (-Real.pi * c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  rw [funext (cgf_discreteGaussianTheta3Measure_eq_tsum_log hc)]
  exact iteratedDeriv_tsum_logCoshFactor hq0 hq1 (sq_nonneg q)
    (pow_lt_one₀ hq0.le hq1 two_ne_zero) (fun l ↦ by positivity)
    (fun l ↦ by
      dsimp [q]; rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring) k

/-- Even-order Lambert series representation of the cumulants of `discreteGaussianTheta3Measure c`:
for every $c > 0$ and $n \ge 1$,
$\kappa_{2n}(\theta_3(c)) = \sum_{m=1}^\infty \frac{(-1)^{m+1} m^{2n-1}}{\sinh(c m \pi)}$. -/
theorem cumulants_theta_3 {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta3Measure c) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) /
        Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi) := by
  have h2n_ne : 2 * n ≠ 0 := by omega
  have h2n_ev : Even (2 * n) := ⟨n, by omega⟩
  rw [cumulant_def, iteratedDeriv_cgf_theta3 hc (2 * n)]
  simp only [h2n_ne, h2n_ev, ↓reduceIte, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [mul_div_assoc, q_div_one_sub_q_sq_eq_inv_two_sinh hc m]
  ring

/-- Vanishing of all odd cumulants of `discreteGaussianTheta3Measure c` for `c > 0` and `n ≥ 0`. -/
theorem cumulant_odd_theta3 {c : ℝ} (hc : 0 < c) (n : ℕ) :
    cumulant (Int.cast : ℤ → ℝ) (2 * n + 1) (discreteGaussianTheta3Measure c) = 0 := by
  have hodd : ¬ Even (2 * n + 1) := by intro ⟨k, hk⟩; omega
  rw [cumulant_def, iteratedDeriv_cgf_theta3 hc (2 * n + 1)]
  simp [hodd]

private lemma eulerFun_even_zero {n : ℕ} (hn : 1 ≤ n) : eulerFun (2 * n) 0 = 0 := by
  have h1 := eulerFun_one_sub (2 * n) 0
  rw [sub_zero, pow_mul, neg_one_sq, one_pow, one_mul] at h1
  have h2 := eulerFun_add_one_add (2 * n) 0
  rw [zero_add, zero_pow (by omega), mul_zero, h1] at h2
  linarith

private lemma iteratedDeriv_headCgf_succ (k : ℕ) :
    iteratedDeriv (k + 1) (fun t : ℝ ↦ -t / 2 + Real.log (Real.cosh (t / 2))) 0 =
      -(1 / 2) * eulerFun k 0 := by
  let H : ℝ → ℝ := fun t ↦ -t / 2 + Real.log (Real.cosh (t / 2))
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (-(1 / 2) * (2 / (Real.exp t + 1))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x / 2) (-1 / 2) t := by
      simpa [neg_div] using ((hasDerivAt_id' t).neg).div_const 2
    have h2 := (Real.hasDerivAt_cosh (t / 2)).comp (h₂ := Real.cosh) (h := fun x : ℝ ↦ x / 2) t
      ((hasDerivAt_id' t).div_const 2)
    refine (h1.add (h2.log (Real.cosh_pos _).ne')).congr_deriv ?_
    dsimp only [Function.comp_def]
    rw [Real.sinh_eq, Real.cosh_eq]
    have hc_ne : Real.exp (t / 2) + Real.exp (-(t / 2)) ≠ 0 := by positivity
    have he_ne : Real.exp t + 1 ≠ 0 := by positivity
    have he_sq : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have he_one : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hc_ne, he_ne]
    linear_combination 2 * Real.exp (-(t / 2)) * he_sq - 2 * Real.exp (t / 2) * he_one
  have hderiv_eq : deriv H = fun t : ℝ ↦ -(1 / 2) * (2 / (Real.exp t + 1)) :=
    funext fun t ↦ (hH_deriv t).deriv
  have hpow : ∀ y : ℝ, |y| < Real.pi →
      HasSum (fun j : ℕ ↦ (-(1 / 2) * eulerFun j 0 / (j.factorial : ℝ)) * y ^ j)
        (deriv H (0 + y)) := fun y hy ↦ by
    rw [hderiv_eq, zero_add]
    have hs := (hasSum_eulerFun_mul_pow_div_factorial 0 hy).mul_left (-(1 / 2 : ℝ))
    simp only [zero_mul, Real.exp_zero, mul_one] at hs
    exact hs.congr_fun fun j ↦ by ring
  change iteratedDeriv (k + 1) H 0 = _
  rw [iteratedDeriv_succ', iteratedDeriv_of_hasSum_pow Real.pi_pos hpow k]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma contDiffAt_headCgf (k : ℕ) :
    ContDiffAt ℝ k (fun t : ℝ ↦ -t / 2 + Real.log (Real.cosh (t / 2))) 0 := by
  have hch : ContDiffAt ℝ k (fun t : ℝ ↦ Real.cosh (t / 2)) 0 := by fun_prop
  exact (by fun_prop : ContDiffAt ℝ k (fun t : ℝ ↦ -t / 2) 0).add
    (hch.log (Real.cosh_pos _).ne')

private lemma tailCgf_theta2_spec {c : ℝ} (hc : 0 < c) :
    AnalyticAt ℝ (fun t : ℝ ↦ ∑' l : ℕ,
      Real.log (1 + Real.sinh (t / 2) ^ 2 /
        Real.cosh (((l + 1 : ℕ) : ℝ) * Real.pi * c) ^ 2)) 0 ∧
    ∀ k : ℕ,
      iteratedDeriv k (fun t : ℝ ↦ ∑' l : ℕ,
        Real.log (1 + Real.sinh (t / 2) ^ 2 /
          Real.cosh (((l + 1 : ℕ) : ℝ) * Real.pi * c) ^ 2)) 0 =
        if k = 0 then 0
        else if Even k then
          2 * ∑' m : ℕ,
            ((-1 : ℝ) ^ m * (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1) /
              (1 - (Real.exp (-Real.pi * c) ^ 2) ^ (m + 1))) * ((m + 1 : ℕ) : ℝ) ^ (k - 1)
        else 0 := by
  set q2 : ℝ := Real.exp (-Real.pi * c) ^ 2
  have hq2_lt : q2 < 1 := pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])) two_ne_zero
  have ha_eq : ∀ l : ℕ, Real.exp (-2 * (((l + 1 : ℕ) : ℝ) * Real.pi * c)) = q2 * q2 ^ l := by
    intro l
    dsimp [q2]; rw [← pow_succ', ← pow_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  exact ⟨analyticAt_tsum_logCoshFactor (by positivity) hq2_lt (by positivity) hq2_lt
      (fun l ↦ by positivity) ha_eq,
    iteratedDeriv_tsum_logCoshFactor (by positivity) hq2_lt (by positivity) hq2_lt
      (fun l ↦ by positivity) ha_eq⟩

/-- Even-order Lambert series representation of the cumulants of `discreteGaussianTheta2Measure c`:
for every $c > 0$ and $n \ge 1$,
$\kappa_{2n}(\theta_2(c)) = -\frac{1}{2} E_{2n-1}(0) + \sum_{m=1}^\infty (-1)^{m+1} m^{2n-1}
\frac{e^{-c m \pi}}{\sinh(c m \pi)}$. -/
theorem cumulants_theta_2 {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta2Measure c) =
      -(1 / 2) * eulerFun (2 * n - 1) 0 +
        ∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
          (Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) /
            Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi)) := by
  obtain ⟨hF_analytic, hF_deriv⟩ := tailCgf_theta2_spec hc
  rw [cumulant_def, funext (cgf_discreteGaussianTheta2Measure_eq_tsum_log hc),
    iteratedDeriv_fun_add (contDiffAt_headCgf (2 * n)) hF_analytic.contDiffAt]
  have h2n_succ : 2 * n = (2 * n - 1) + 1 := by omega
  have hhead : iteratedDeriv (2 * n) (fun t : ℝ ↦ -t / 2 + Real.log (Real.cosh (t / 2))) 0 =
      -(1 / 2) * eulerFun (2 * n - 1) 0 := by
    conv_lhs => rw [h2n_succ]
    exact iteratedDeriv_headCgf_succ (2 * n - 1)
  have htail : iteratedDeriv (2 * n) (fun t : ℝ ↦ ∑' l : ℕ,
      Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh (((l + 1 : ℕ) : ℝ) * Real.pi * c) ^ 2)) 0 =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) *
        (Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) /
          Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi)) := by
    have h2n_ne : 2 * n ≠ 0 := by omega
    have h2n_ev : Even (2 * n) := ⟨n, by omega⟩
    rw [hF_deriv (2 * n)]
    simp only [h2n_ne, h2n_ev, ↓reduceIte, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [mul_div_assoc, q_sq_div_one_sub_q_sq_eq_exp_div_two_sinh hc m]
    ring
  rw [hhead, htail]

/-- Repaired odd-cumulant formula for `discreteGaussianTheta2Measure c` ($c > 0$):
$\kappa_1(\theta_2(c)) = -1/2$ and $\kappa_{2n+1}(\theta_2(c)) = 0$ for all $n \ge 1$. -/
theorem cumulant_odd_theta2 {c : ℝ} (hc : 0 < c) (n : ℕ) :
    cumulant (Int.cast : ℤ → ℝ) (2 * n + 1) (discreteGaussianTheta2Measure c) =
      if n = 0 then -1 / 2 else 0 := by
  have := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet (Int.cast : ℤ → ℝ)
      (discreteGaussianTheta2Measure c)) := by
    rw [discreteGaussianTheta2Measure_apply]; simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte, mul_zero, zero_add]
    rw [cumulant_one_eq_integral h0_int]
    exact integral_discreteGaussianTheta2Measure hc
  · simp only [hn0, ↓reduceIte]
    obtain ⟨hF_analytic, hF_deriv⟩ := tailCgf_theta2_spec hc
    have hodd : ¬ Even (2 * n + 1) := by intro ⟨k, hk⟩; omega
    rw [cumulant_def, funext (cgf_discreteGaussianTheta2Measure_eq_tsum_log hc),
      iteratedDeriv_fun_add (contDiffAt_headCgf (2 * n + 1)) hF_analytic.contDiffAt,
      iteratedDeriv_headCgf_succ (2 * n), eulerFun_even_zero (Nat.pos_of_ne_zero hn0),
      mul_zero, zero_add, hF_deriv (2 * n + 1)]
    simp [hodd]

/-- Counterexample refuting the sign $+1/2$ for $\kappa_1(\theta_2(c))$: for every $c > 0$,
$\kappa_1(\theta_2(c)) = -1/2 \neq 1/2$. -/
theorem erratum_cumulant_one_theta2_counterexample {c : ℝ} (hc : 0 < c) :
    cumulant (Int.cast : ℤ → ℝ) 1 (discreteGaussianTheta2Measure c) ≠ 1 / 2 := by
  have h := cumulant_odd_theta2 hc 0
  simp only [mul_zero, zero_add, ↓reduceIte] at h
  rw [h]; norm_num

/-- Symmetry and translation semi-invariance proof of $\kappa_{2n+1}(\theta_2(c)) = 0$ for
$n \ge 1$: the shifted random variable $X_{\theta_2(c)} + 1/2$ has symmetric distribution under
negation, and cumulants of order $\ge 2$ are translation-invariant. -/
theorem cumulant_odd_theta2_via_symmetry {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    IdentDistrib (fun k : ℤ ↦ -((k : ℝ) + 1 / 2)) (fun k : ℤ ↦ (k : ℝ) + 1 / 2)
      (discreteGaussianTheta2Measure c) (discreteGaussianTheta2Measure c) ∧
      cumulant (Int.cast : ℤ → ℝ) (2 * n + 1) (discreteGaussianTheta2Measure c) = 0 := by
  have := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  have hident : IdentDistrib (fun k : ℤ ↦ -((k : ℝ) + 1 / 2)) (fun k : ℤ ↦ (k : ℝ) + 1 / 2)
      (discreteGaussianTheta2Measure c) (discreteGaussianTheta2Measure c) := by
    refine ⟨by fun_prop, by fun_prop, ?_⟩
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop),
      integral_countable (by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]),
      integral_countable (by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])]
    let e : ℤ ≃ ℤ :=
      { toFun := fun k ↦ -k - 1
        invFun := fun k ↦ -k - 1
        left_inv := fun k ↦ by dsimp; omega
        right_inv := fun k ↦ by dsimp; omega }
    rw [← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    have hpmf : (discreteGaussianTheta2Measure c).real {-k - 1} =
        (discreteGaussianTheta2Measure c).real {k} := by
      rw [discreteGaussianTheta2Measure_singleton hc (-k - 1),
        discreteGaussianTheta2Measure_singleton hc k]
      congr 2; push_cast; ring
    rw [hpmf]
    congr 1; congr 1; push_cast; ring
  refine ⟨hident, ?_⟩
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet (Int.cast : ℤ → ℝ)
      (discreteGaussianTheta2Measure c)) := by
    rw [discreteGaussianTheta2Measure_apply]; simp
  have hshift_int : (0 : ℝ) ∈ interior (integrableExpSet (fun k : ℤ ↦ (k : ℝ) + 1 / 2)
      (discreteGaussianTheta2Measure c)) :=
    zero_mem_interior_integrableExpSet_add_const h0_int (1 / 2)
  have htr := cumulant_add_const_of_two_le h0_int (1 / 2) (n := 2 * n + 1) (by omega)
  have heq := cumulant_congr_identDistrib hident (2 * n + 1)
  have hneg := cumulant_neg (X := fun k : ℤ ↦ (k : ℝ) + 1 / 2) hshift_int (2 * n + 1)
  have hfn : (-(fun k : ℤ ↦ (k : ℝ) + 1 / 2)) = fun k : ℤ ↦ -((k : ℝ) + 1 / 2) := rfl
  rw [hfn, heq, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul] at hneg
  linarith

/-! ### 3. Eulerian Generating Identity and Remark 7.8 Sign Audit -/

/-- Analytic Eulerian polynomial generating identity on $(-1, 1)$: for every $m \ge 1$ and
$|x| < 1$, $\sum_{k=0}^\infty (k + 1)^m x^{k+1} = \frac{x A_m(x)}{(1 - x)^{m+1}}$, where
$A_m = \mathrm{hirzebruchEulerianPoly}\,\mathbb{R}\,m$. -/
theorem tsum_pow_mul_geometric_eq_eulerian {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * x ^ (k + 1)) =
      x * (Polynomial.hirzebruchEulerianPoly ℝ m).eval x / (1 - x) ^ (m + 1) := by
  let P : ℝ[X] := (1 - Polynomial.X : ℝ[X]) ^ (m + 1)
  let Q : ℝ⟦X⟧ := PowerSeries.mk fun r : ℕ ↦ (r : ℝ) ^ m
  let R : ℝ[X] := Polynomial.X * Polynomial.hirzebruchEulerianPoly ℝ m
  have hPQ : (P : ℝ⟦X⟧) * Q = (R : ℝ⟦X⟧) := by
    dsimp only [P, Q, R]
    simpa [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_mul] using PowerSeries.one_sub_X_pow_mul_sum_pow ℝ hm
  have hP_norm : Summable fun i : ℕ ↦ ‖(P : ℝ⟦X⟧).coeff i * x ^ i‖ := by
    refine summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun i hi ↦ ?_
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi),
      zero_mul, norm_zero]
  have hQ_norm : Summable fun j : ℕ ↦ ‖Q.coeff j * x ^ j‖ := by
    have h1 := (hasSum_pow_mul_geometric_of_norm_lt_one m
      (by rw [Real.norm_eq_abs, abs_abs]; exact hx : ‖(|x| : ℝ)‖ < 1)).summable
    refine h1.congr fun j ↦ ?_
    symm
    dsimp only [Q]
    rw [PowerSeries.coeff_mk, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg j) m), abs_pow]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP_norm hQ_norm
  have hprod_coeff : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        ((P : ℝ⟦X⟧).coeff kl.1 * x ^ kl.1) * (Q.coeff kl.2 * x ^ kl.2)) =
        (R : ℝ⟦X⟧).coeff n * x ^ n := fun n ↦ by
    rw [← hPQ, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl]
    ring
  simp_rw [hprod_coeff] at hcauchy
  have hpoly_tsum : ∀ S : ℝ[X], (∑' n : ℕ, (S : ℝ⟦X⟧).coeff n * x ^ n) = S.eval x := fun S ↦ by
    rw [tsum_eq_sum (s := Finset.range (S.natDegree + 1)) fun n hn ↦ by
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn),
        zero_mul]]
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_coe]
  rw [hpoly_tsum P, hpoly_tsum R] at hcauchy
  have hP_eval : P.eval x = (1 - x) ^ (m + 1) := by simp [P]
  have hR_eval : R.eval x = x * (Polynomial.hirzebruchEulerianPoly ℝ m).eval x := by simp [R]
  have hQ_tsum : (∑' j : ℕ, Q.coeff j * x ^ j) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * x ^ (k + 1) := by
    have hQ_sum : Summable fun j : ℕ ↦ Q.coeff j * x ^ j := Summable.of_norm hQ_norm
    rw [hQ_sum.tsum_eq_zero_add]
    have h0 : Q.coeff 0 * x ^ 0 = 0 := by simp [Q, zero_pow (by omega : m ≠ 0)]
    rw [h0, zero_add]
    exact tsum_congr fun k ↦ by dsimp [Q]; rw [PowerSeries.coeff_mk]
  rw [hP_eval, hR_eval, hQ_tsum] at hcauchy
  have h1x_ne : (1 - x) ^ (m + 1) ≠ 0 :=
    pow_ne_zero (m + 1) (by linarith [(abs_lt.mp hx).2])
  exact eq_div_iff h1x_ne |>.mpr (by linarith)

/-- Even cumulant of the $l$-th asymmetric Bernoulli pair $Z_l^+ + Z_l^-$ under
`theta3BernoulliMeasure c` in terms of `Polynomial.hirzebruchEulerianPoly`:
$\kappa_{2m}(Z_l^+ + Z_l^-) = 2 q^{2l+1} \frac{A_{2m-1}(-q^{2l+1})}{(1 + q^{2l+1})^{2m}}$. -/
theorem cumulant_theta3Pair_even {c : ℝ} (hc : 0 < c) (l : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    cumulant (fun ω ↦ theta3ZPlus l ω + theta3ZMinus l ω) (2 * m) (theta3BernoulliMeasure c) =
      2 * Real.exp (-Real.pi * c) ^ (2 * l + 1) *
        (Polynomial.hirzebruchEulerianPoly ℝ (2 * m - 1)).eval
          (-Real.exp (-Real.pi * c) ^ (2 * l + 1)) /
        (1 + Real.exp (-Real.pi * c) ^ (2 * l + 1)) ^ (2 * m) := by
  have := isProbabilityMeasure_theta3BernoulliMeasure c
  set u : ℝ := ((l : ℝ) + 1 / 2) * Real.pi * c
  have hu : 0 < u := by dsimp [u]; positivity
  set r : ℝ := Real.exp (-Real.pi * c) ^ (2 * l + 1)
  have hr_eq : Real.exp (-2 * u) = r := by
    dsimp [u, r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hr0 : 0 < r := by rw [← hr_eq]; exact Real.exp_pos _
  have hr1 : r < 1 := by
    rw [← hr_eq, Real.exp_lt_one_iff]; linarith
  have hcgf : ∀ t : ℝ,
      cgf (fun ω ↦ theta3ZPlus l ω + theta3ZMinus l ω) (theta3BernoulliMeasure c) t =
        Real.log (1 + Real.sinh (t / 2) ^ 2 / Real.cosh u ^ 2) := fun t ↦ by
    have hmgf_gen : ∀ v : ℝ, mgf id (bernoulliHalfMeasure (bernoulliBiasProb v)) t =
        Real.cosh (v + t / 2) / Real.cosh v := fun v ↦ by
      have hp0 := (bernoulliBiasProb_pos v).le
      have hq0 := sub_nonneg.mpr (bernoulliBiasProb_lt_one v).le
      rw [mgf, bernoulliHalfMeasure_apply, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0, smul_eq_mul, smul_eq_mul,
        one_sub_bernoulliBiasProb, bernoulliBiasProb_apply, id_eq, id_eq, Real.cosh_eq (v + t / 2)]
      have hc_ne : Real.cosh v ≠ 0 := (Real.cosh_pos v).ne'
      field_simp [hc_ne]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1 <;> (congr 1; ring)
    have hmgf1 : mgf id (bernoulliHalfMeasure (bernoulliBiasProb u)) t =
        Real.cosh (u + t / 2) / Real.cosh u := hmgf_gen u
    have hmgf2 : mgf id (bernoulliHalfMeasure (1 - bernoulliBiasProb u)) t =
        Real.cosh (u - t / 2) / Real.cosh u := by
      rw [one_sub_bernoulliBiasProb_eq_neg, hmgf_gen (-u), Real.cosh_neg,
        show -u + t / 2 = -(u - t / 2) by ring, Real.cosh_neg]
    have hind : IndepFun (theta3ZPlus l) (theta3ZMinus l) (theta3BernoulliMeasure c) := by
      have hi := iIndepFun_theta3Z c
      exact hi.indepFun (show (Sum.inl l : ℕ ⊕ ℕ) ≠ Sum.inr l by simp)
    have hlaw1 := hasLaw_fst_bernoulliPairMeasure
      (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) l
    have hlaw2 := hasLaw_snd_bernoulliPairMeasure
      (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) l
    rw [← theta3BernoulliMeasure_apply] at hlaw1 hlaw2
    have hm1 : mgf (theta3ZPlus l) (theta3BernoulliMeasure c) t =
        Real.cosh (u + t / 2) / Real.cosh u := by
      rw [theta3ZPlus_def, ← mgf_id_map hlaw1.aemeasurable, hlaw1.map_eq]; exact hmgf1
    have hm2 : mgf (theta3ZMinus l) (theta3BernoulliMeasure c) t =
        Real.cosh (u - t / 2) / Real.cosh u := by
      rw [theta3ZMinus_def, ← mgf_id_map hlaw2.aemeasurable, hlaw2.map_eq]; exact hmgf2
    have hadd : (fun ω ↦ theta3ZPlus l ω + theta3ZMinus l ω) = theta3ZPlus l + theta3ZMinus l := rfl
    rw [hadd, cgf, hind.mgf_add' (by fun_prop) (by fun_prop), hm1, hm2, div_mul_div_comm, ← sq,
      cosh_add_mul_cosh_sub_div_sq_cum]
  let cm : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * r ^ (k + 1)
  have hcm_bd : ∀ k : ℕ, |cm k| ≤ 1 * r ^ (k + 1) := fun k ↦ by
    dsimp only [cm]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (pow_pos hr0 _)]
  have hlog_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hpow : ∀ y : ℝ, |y| < -Real.log r →
      HasSum (fun j : ℕ ↦
        (if j = 0 then (0 : ℝ)
         else if Even j then
           (2 / (j.factorial : ℝ)) * ∑' k : ℕ, cm k * ((k + 1 : ℕ) : ℝ) ^ (j - 1)
         else 0) * y ^ j)
        (cgf (fun ω ↦ theta3ZPlus l ω + theta3ZMinus l ω) (theta3BernoulliMeasure c) (0 + y)) :=
    fun y hy ↦ by
      have hy_u : |y| < 2 * u := by
        rw [← hr_eq, Real.log_exp] at hy; linarith
      rw [zero_add, hcgf y, log_one_add_sinh_sq_div_cosh_sq_eq_tsum hu hy_u, hr_eq]
      exact hasSum_pow_of_cosh_sub_one_series zero_le_one hr0 hr1 hcm_bd hy
  rw [cumulant_def, iteratedDeriv_of_hasSum_pow hlog_pos hpow (2 * m)]
  have h2m_ne : 2 * m ≠ 0 := by omega
  have h2m_ev : Even (2 * m) := ⟨m, by omega⟩
  simp only [h2m_ne, h2m_ev, ↓reduceIte]
  rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m)))]
  have heul := tsum_pow_mul_geometric_eq_eulerian (m := 2 * m - 1) (by omega)
    (x := -r) (by rwa [abs_neg, abs_of_pos hr0])
  have htsum_eq : (∑' k : ℕ, cm k * ((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) =
      -(∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (2 * m - 1) * (-r) ^ (k + 1)) := by
    rw [← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    dsimp only [cm]
    rw [neg_pow r (k + 1), pow_succ (-1 : ℝ) k]
    ring
  have h1m : 2 * m - 1 + 1 = 2 * m := by omega
  rw [htsum_eq, heul, h1m, sub_neg_eq_add]
  ring

/-- Sign-repaired Eulerian series for the even cumulants of `discreteGaussianTheta3Measure c`
($c > 0$, $m \ge 1$):
$\kappa_{2m}(\theta_3(c)) = \sum_{l=0}^\infty \kappa_{2m}(Z_l^+ + Z_l^-) =
2 \sum_{l=0}^\infty q^{2l+1} \frac{A_{2m-1}(-q^{2l+1})}{(1 + q^{2l+1})^{2m}} =
2 \sum_{k=0}^\infty (-1)^k (k+1)^{2m-1} \frac{q^{k+1}}{1 - q^{2(k+1)}}$. -/
theorem repaired_remark_7_8_eulerian_cumulant {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    cumulant (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure c) =
      (∑' l : ℕ, cumulant (fun ω ↦ theta3ZPlus l ω + theta3ZMinus l ω) (2 * m)
        (theta3BernoulliMeasure c)) ∧
    cumulant (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure c) =
      2 * (∑' l : ℕ, Real.exp (-Real.pi * c) ^ (2 * l + 1) *
        (Polynomial.hirzebruchEulerianPoly ℝ (2 * m - 1)).eval
          (-Real.exp (-Real.pi * c) ^ (2 * l + 1)) /
        (1 + Real.exp (-Real.pi * c) ^ (2 * l + 1)) ^ (2 * m)) ∧
    cumulant (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure c) =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) *
        Real.exp (-Real.pi * c) ^ (k + 1) /
        (1 - Real.exp (-Real.pi * c) ^ (2 * (k + 1))) := by
  set q : ℝ := Real.exp (-Real.pi * c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have heul_row : ∀ l : ℕ,
      q ^ (2 * l + 1) * (Polynomial.hirzebruchEulerianPoly ℝ (2 * m - 1)).eval (-q ^ (2 * l + 1)) /
        (1 + q ^ (2 * l + 1)) ^ (2 * m) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) *
        (q ^ (2 * l + 1)) ^ (k + 1) := fun l ↦ by
    have hrl : q ^ (2 * l + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have h := tsum_pow_mul_geometric_eq_eulerian (m := 2 * m - 1) (by omega)
      (x := -q ^ (2 * l + 1)) (by rwa [abs_neg, abs_of_pos (pow_pos hq0 _)])
    have h1m : 2 * m - 1 + 1 = 2 * m := by omega
    rw [h1m, sub_neg_eq_add] at h
    have hneg : -(∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * (-q ^ (2 * l + 1)) ^ (k + 1)) =
        q ^ (2 * l + 1) *
          (Polynomial.hirzebruchEulerianPoly ℝ (2 * m - 1)).eval (-q ^ (2 * l + 1)) /
          (1 + q ^ (2 * l + 1)) ^ (2 * m) := by
      have h2 := congrArg Neg.neg h
      simpa only [neg_div, neg_mul, neg_neg] using h2
    rw [← hneg, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [neg_pow (q ^ (2 * l + 1)) (k + 1), pow_succ (-1 : ℝ) k]; ring
  have hdom : Summable (Function.uncurry fun l k : ℕ ↦
      ‖(-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * (q ^ (2 * l + 1)) ^ (k + 1)‖) := by
    have hk_sum : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * q ^ (k + 1) := by
      have h1 := (hasSum_pow_mul_geometric_of_norm_lt_one (2 * m - 1)
        (by rwa [Real.norm_eq_abs, abs_of_pos hq0] : ‖q‖ < 1)).summable
      rwa [← summable_nat_add_iff 1] at h1
    have hl_sum : Summable fun l : ℕ ↦ (q ^ 2) ^ l :=
      summable_geometric_of_lt_one (sq_nonneg q) (pow_lt_one₀ hq0.le hq1 two_ne_zero)
    refine (summable_mul_of_summable_norm (f := fun l : ℕ ↦ (q ^ 2) ^ l)
      (g := fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * q ^ (k + 1))
      (by simpa [Real.norm_of_nonneg (pow_nonneg (sq_nonneg q) _)] using hl_sum)
      (hk_sum.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨l, k⟩ ↦ ?_
    dsimp only [Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (by positivity), ← pow_mul,
      show (2 * l + 1) * (k + 1) = 2 * (l * (k + 1)) + (k + 1) by ring, pow_add, pow_mul q 2]
    have hle : (q ^ 2) ^ (l * (k + 1)) ≤ (q ^ 2) ^ l :=
      pow_le_pow_of_le_one (sq_nonneg q) (pow_lt_one₀ hq0.le hq1 two_ne_zero).le
        (Nat.le_mul_of_pos_right l (Nat.succ_pos k))
    calc (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * ((q ^ 2) ^ (l * (k + 1)) * q ^ (k + 1))
        = (q ^ 2) ^ (l * (k + 1)) * ((((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * q ^ (k + 1)) := by ring
      _ ≤ (q ^ 2) ^ l * ((((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * q ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  have hprod := Summable.of_norm hdom
  have hswap : 2 * (∑' l : ℕ, q ^ (2 * l + 1) *
        (Polynomial.hirzebruchEulerianPoly ℝ (2 * m - 1)).eval (-q ^ (2 * l + 1)) /
        (1 + q ^ (2 * l + 1)) ^ (2 * m)) =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) *
        q ^ (k + 1) / (1 - q ^ (2 * (k + 1))) := by
    congr 1
    simp_rw [heul_row]
    rw [← hprod.tsum_comm]
    refine tsum_congr fun k ↦ ?_
    have hcol : (∑' l : ℕ, (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) *
          (q ^ (2 * l + 1)) ^ (k + 1)) =
        ((-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * q ^ (k + 1)) *
          ∑' l : ℕ, ((q ^ 2) ^ (k + 1)) ^ l := by
      rw [← tsum_mul_left]
      refine tsum_congr fun l ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc 2 (k + 1) l]
      calc (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * q ^ ((2 * l + 1) * (k + 1))
          = (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) *
              (q ^ (k + 1) * q ^ (2 * (k + 1) * l)) := by
                rw [← pow_add]; congr 2; ring
        _ = ((-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * q ^ (k + 1)) *
              q ^ (2 * (k + 1) * l) := by ring
    rw [hcol, tsum_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ (sq_nonneg q) (pow_lt_one₀ hq0.le hq1 two_ne_zero) (Nat.succ_ne_zero k)),
      ← pow_mul q 2 (k + 1), ← div_eq_mul_inv]
  have hmain : cumulant (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure c) =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) *
        q ^ (k + 1) / (1 - q ^ (2 * (k + 1))) := by
    rw [cumulants_theta_3 hc hm, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hsh := q_div_one_sub_q_sq_eq_inv_two_sinh hc k
    rw [← pow_mul] at hsh
    dsimp only [q]
    linear_combination 2 * (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ (2 * m - 1)) * hsh.symm
  have h1 : (∑' l : ℕ, cumulant (fun ω ↦ theta3ZPlus l ω + theta3ZMinus l ω) (2 * m)
      (theta3BernoulliMeasure c)) =
      2 * ∑' l : ℕ, q ^ (2 * l + 1) *
        (Polynomial.hirzebruchEulerianPoly ℝ (2 * m - 1)).eval (-q ^ (2 * l + 1)) /
        (1 + q ^ (2 * l + 1)) ^ (2 * m) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l ↦ by rw [cumulant_theta3Pair_even hc l hm]; dsimp [q]; ring
  exact ⟨by rw [h1, hswap, hmain], by rw [hswap, hmain], hmain⟩

/-- Counterexample refuting the opposite sign printed in the Eulerian cumulant expression at
$m = 1$: for every $c > 0$, $\kappa_2(\theta_3(c)) > 0$, whereas
$2 \sum_{l=0}^\infty (-q^{2l+1}) \frac{A_1(-q^{2l+1})}{(1 + q^{2l+1})^2} < 0$. -/
theorem erratum_remark_7_8_eulerian_sign_counterexample {c : ℝ} (hc : 0 < c) :
    0 < cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianTheta3Measure c) ∧
      2 * (∑' l : ℕ, (-Real.exp (-Real.pi * c) ^ (2 * l + 1)) *
        (Polynomial.hirzebruchEulerianPoly ℝ 1).eval
          (-Real.exp (-Real.pi * c) ^ (2 * l + 1)) /
        (1 + Real.exp (-Real.pi * c) ^ (2 * l + 1)) ^ 2) < 0 ∧
      cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianTheta3Measure c) ≠
        2 * (∑' l : ℕ, (-Real.exp (-Real.pi * c) ^ (2 * l + 1)) *
          (Polynomial.hirzebruchEulerianPoly ℝ 1).eval
            (-Real.exp (-Real.pi * c) ^ (2 * l + 1)) /
          (1 + Real.exp (-Real.pi * c) ^ (2 * l + 1)) ^ 2) := by
  have hrep := (repaired_remark_7_8_eulerian_cumulant hc le_rfl).2.1
  rw [show 2 * 1 = 2 by rfl, show 2 - 1 = 1 by rfl] at hrep
  simp only [Polynomial.hirzebruchEulerianPoly_one, Polynomial.eval_one, mul_one] at hrep ⊢
  set q : ℝ := Real.exp (-Real.pi * c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hs : Summable fun l : ℕ ↦ q ^ (2 * l + 1) / (1 + q ^ (2 * l + 1)) ^ 2 := by
    refine ((summable_geometric_of_lt_one (sq_nonneg q)
      (pow_lt_one₀ hq0.le hq1 two_ne_zero)).mul_left q).of_nonneg_of_le
      (fun _ ↦ by positivity) fun l ↦ ?_
    have hd : 1 ≤ (1 + q ^ (2 * l + 1)) ^ 2 := by nlinarith [pow_pos hq0 (2 * l + 1)]
    calc q ^ (2 * l + 1) / (1 + q ^ (2 * l + 1)) ^ 2
        ≤ q ^ (2 * l + 1) := div_le_self (by positivity) hd
      _ = q * (q ^ 2) ^ l := by rw [← pow_mul, mul_comm 2 l, pow_succ']
  have hpos : 0 < ∑' l : ℕ, q ^ (2 * l + 1) / (1 + q ^ (2 * l + 1)) ^ 2 :=
    hs.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  have hneg_tsum : (∑' l : ℕ, -q ^ (2 * l + 1) / (1 + q ^ (2 * l + 1)) ^ 2) =
      -(∑' l : ℕ, q ^ (2 * l + 1) / (1 + q ^ (2 * l + 1)) ^ 2) := by
    rw [← tsum_neg]; exact tsum_congr fun _ ↦ neg_div _ _
  rw [hrep, hneg_tsum]
  exact ⟨by linarith, by linarith, by linarith⟩

end Papers.arxiv_2303_05942

end

end
